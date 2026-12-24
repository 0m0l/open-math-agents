import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2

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

private def cellTable : Nat := 0x10007780072400086000347b9ed800771ec7acf7bd50007c3d2f41f079e000da799e580032c001b8f1bc4791e180028c00320efbbd0006a3baee40033600075000ed8006e9d875e001f4759d53b2ea1da74e0015c749d13b6e81e073e000ad0004939ae6400328e5b95000f28001b9c871e001cc719c58005c1c470e000c6709c1392e04001f6000e46f9bd800379bc6ecdfb74739b98005940033a0008c6d9b536eda4001560003300007800899b06be002186b9ad800891ac6ae0020b00010352d41aa69cd8b4d0000e800001a468e0003a689a18007f1a067cd2b3d0003533ace4000520004c669998007199865ccdb2d0002a32aca1b264e000f664991366c84002d6000ae6398d8004fc00308c5b146318931ec440038a00078619858006fc000d0c1b046118180046c000ce0006300025800884003fcbdaf45f1792fabc4003c4bbaec5f9758001f9745ccbfae4601718003ac00382001ae5b96d8001840041a000485a9698001496859cb5acd000892cab216c58cb7ac45c1618002f400148afabd0009180065c00274adab4571592baac16055cc3aac6e15580051c0017ca9aa5000668006c40036ca7a9d000e88007394c52e000645294929aa415051ca8a8d000a98002e94450e000c5000c9282a01424fca2a7d000718005e93c4ee000f3000cc800221384de001784d9352729a13a4ce000b5000a7262984001fe000b04b92d8005f12c4ac97a544c92927a9440034a00015000088000bc0002491a44491218008b12047e002230010b23a8e11e46c92a35000fb2328c4003be002044591522e8a4000e089a25000ac2228840035487a1c4990d8005bc002cc85a14431098005b40029883a0d000ad800174003d20021d000152028040004e0020700004800018fc3ee0022a3e8f91fa7c0fe3dc7f9ed000f31ea7a1023cc819e50003d1e278400120779dc410ed20a761083ae000cf0004e80074c003d8739cd000841ca720e838c749c5000508003b0e037c709bd0009780027c00372001ac368d91b66c0dc35e0008b000d91aa6a4002e8699a4358d11ba680ea33c9399c550cd800114000720020900107800090c831c6498c328c5800178c430c65985000f0800728c02fc6097d000d017a5e40031a001a62e8b91765c4001a45b96d0007380063c00294599642d0b116a584002ee000870003b15a564000f855955000c4152540ae29e0015f0008f80070c0042a001f0288a1800100a027c5193d0003613a4e4003784d9342909914a4c0a625c5792d0005b8002cc002c0499242509180055c0014e001382388d11e4609022e000c3000c311244400352001a22188580015c0028a0021b0000b1024040006c3f8fd001010fa3e4004203d8f5000fd8000c0781dc3c8ec208751063a400278398e5000cf0e2380841be00143000540da3606e1ac438d42286912a34400172000941986580060c00130318c4190618005240007a0005b000f50ba2e4004002d8b4178598007505815e00132158550be2a400190298a4180518005fc0021c2789d0004b8004d84c12c26895000da8002384811e000f0118458006004410c24884140418003040010a001d9000168007e03c0ec1e8750002c80007c004501b86d0001f06a1a4003e4198640e031800758300bc1c85d000398004302c0ac168540f82907e144002d20010b0004d04a1202608c13845000b98003a4003140f83c0801d80020c0009e001ef000110320c40001a000040581502e0a01a04e00019000230220801203e000500380d036064001000581500068012044002c40380c070050420204000c3380433001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x31000140000000000000000000000000000000, 0x48400e04000000000000000000000000000000) ∧
    ClosedState 279 (0x4031000100000000000000000000000000000000, 0x48400e44000000000000000000000000000000) ∧
    ClosedState 279 (0x31004100000000000000000000000000000000, 0x4048400e44000000000000000000000000000000) ∧
    ClosedState 279 (0x40031000100400000000000000000000000000000, 0x4048404e44000000000000000000000000000000) :=
⟨(br 132
(br 158
(br 133
(pk 8 30 0x11cf7eeb123fb8d53acf5cba5261f6d815ef0d85c6503bde663bf4eaab6c0734bb7b1e02dead186fddef0bbd3c9bdd667a5d3c28abb28e48b3d9bd430b8f0fb6dd2f7afdb73dab2aa8c2fa9f0a12bb19498b5a61f1dc0a6b77985c9aaa8516edb0fb4e8cde3cf64dcf3cad4fc256f782f465b58826053d80c771c9e916392074ea6990cfb946ec3f4d55d71e3d8beadc4aabf717bf5999349f96238ff682497a2d30187c2e51a5fdd961f8113f6db73db8b6b3de7d4f72ae53d8d4037ba7442dfe19d6335b63928f0adb9ef7a2dcde4f25fa9e5c5b59665f5ad7e42f13e8bdcaf9f61)
(br 121
(br 155
(pk 7 20 0x167540d6a353da4c5a498fa8807f35dc7b6a5ceb9d2ed2e1d018ddde2a8180fc4b100e3c5cfb0332dabea5c3a7b511a8b5ff45b83b3c9de23a71be037131be8c2e213c8cc1892b79bfe376dd2b843bd4f99168c4958487874869c6a94ffbc791730f24de51919521eaa643bd39e776f47b2385e256aa974a5c03aefac6a759b9d762b3cb)
(pk 9 36 0x51fb7b50c218bd9f53e030cedbd78afc900eccac8f7288f7e61336dca7fde59a2ce3ff2eff3953543fe8e22e887ee13779843327fde8b758dfc332e1dc3ef791613d6077eb3d7b59debd667fcc8bdb6335516e565f3b4d4fdd8b96b995f406a188f3a2d3d5dc218f08e93a2aa56577758784319b6c5a1f69d88bb9777532bf0db2b7110d52acb956cc1937cf9265eeb00deb4c47f3145eaef68676e499684b9971bbffd9d86e6adb19fb879da01c07542187723e10d65c5a6ddb01e83168bc25ffaadbb0b6984dc1d885b7eedf1ff1ec98bc97db88407445b8dcf2eb1725cf24624dedc54319a9f5505c7b6c5aeb20f7e5f9a9de2387bff2e1f3d027ad7c826c19ea3177c41e5325434a93b0b485d6dbafdc497ffa9cef6df7024ef4a87fcc2eaaffbc8e8645999a74bbdcf71f0f7f2f2175d807ff6f2ec8b7821d1185e371feaed432bbdcb0b3f730552a19fab9169deb5651d17a15d43e179d7fefe033cbad96dbcf))
(br 102
(pk 6 26 0x97a251857bc3a7a64f7458b72b4cb773dec456e1ff9ffea7fdbc46295a9e57e17f5b6ea33d8f67ecb)
(br 92
(pk 7 27 0x7fca21e07428538535ee50cb5ea0ecde9d2a53ad844e9cbc2bbad3ffc1f260f51bbf94c2ffdf87fc0e211b8a56b4e33752272865fffc74f750f6e64a1afd3ac2d73bdb719bfef62ddc40ede9e442ffd3cfb7fece6dfacebcb)
(br 118
(pk 6 14 0x551bef5622540c175ad8993a84d197efedafb5f91db7c2aa336ba74ef7b00fd60e9fececb)
(br 90
(pk 0 0 0x0)
(br 74
(pk 4 10 0x77e2cf0ea8c5e337fd37aa9433f)
(br 109
(pk 9 36 0x678dcd687cb6eb5d403b4dc50dbcfa37fd1cab733f899450d3cdaf5fd9ba554ea2171406f63dfd954b10fa43095155f74d7d8bc51589b99277a5dff5434d22c2258ffe9cc23a557b3ff673fe3729f6c04c354bf1d3d895ffd9cdbcf3ff3403fce4d61f73cdff35e068d4fd67885c550e5d1cc83acf3ecdde8aae9599ba5c3a01a396e4bb3d7e3951ba5b602d37baaace36f09b81a617e9eb7985ffb18c224fde5dff75a953f554a3fb28d3686091d2c794c88ef62d7522c1412108d5275ce03a0e6f95fe42d9a9f3a76d3adebea5cfba2f5e564fbf9c1947f32ae9808947c61010fb796e44cdc2fb38ea8ef61d758db4725cf4d713f0c99e64ffdd405c4f72f090f8ffa3ac4b72c4dc062e517fc855759c853dc7f3dd67bca85c333402f63d92e6e7392e5a4b8e833ff4aaa45a7bfb03a8e7bbf6d8bf4a8b5e68e7e1fbed2aef9de172b9ede8c26eb6b19ff1b826b181555a271ce2d6d96d52957dd887659c45cb80ebf3eeab3c1da78ca9729c7d9a8526ed944a3ff4abc1086dbfb26bfe3a64a21daa17adba90a374d51df926f56a53bd8f)
(pk 9 36 0xeb473db74f7d80e2f182f4f389f54fff59ee775f8156aa91fa8c2bffc7ea301cfbe2bf02d389f67199b62514884b9db63ec4b1b507c29b73ade0ed9f7ce0ff9b4cfd442903078b9ec51a397aee51f700fff49874850b80cd00f943dfffa7c22293795d6a7bc985de86f36e8e3cf60ec22ca9a1d5dfecffbaa6bed431bcb801c2aeec9cdfff2b8fa9758d50dadb4e83b36e8e6e6de5d355452113f650191644def84aa17238bd95f658bd88e1dbdc06ef3dc74b780cdcf43b7e7fece0fbbed30167c6a4580cef50cebb67a2f5a807e9498743cc2f37bcd00fff49af661111354349aa4ebdd21d2567c062f3d64bab0847fe54e526dc9621bb0b28780e113da387e3effbaaeff6757dcb8071876c06570fc7d26f3121d00e888f95a601cd0ddb427dc2f7789bee1d64e57617dffd2f4f807309ba6b2dfd399)))))))))
(br 176
(br 155
(pk 9 28 0xaa09db05b54461601bfeae170b4642e232b40e12701eade43d6ae265b5ce39c5a0b086eb179e8b875b77537b6d4f80f3c113ea7ba70adb70cbd378bc323de6c2aadb16aee6c2337a5c33d544df798e08b4c11ceaaab0e8ee0b5dddc039d4ac9ed6a1b11d38463d73b6e37498e70e8b5d7626ddf460e6dd5b71ce10d4fac4f2be94ef45af350c7765b3f1c0b3053c7b0f7f70e2d5cb5d624b4d49b6c5e3f0e95ab5555f4464f5580e9b0f5f2b96d7702bde7b179e9de1592db6b5370562daa75aa80accef3d815ef5db0f50bf563cbbffcaa067fe6c339e368df84868456a37ed95a0307665d62f3d7135e79798e716d39e65880e9f1c7fc0e1ea18b5d203556dbad8e465157fa13e6f1ce6e60535e0ed7617558b4f2eb25624a201c03d597cf615f9848c9555c86b3d8e770a76f7450eb6c976201c7aa8dc2e6b1dc5e21c0eb30f3d808bcef616d89dd53d1dd6a9b5f3f29f0b1f)
(br 159
(br 165
(pk 4 10 0x63ef0ef61199b3c5fbf8f7fd858e9afb)
(br 118
(pk 4 10 0x5fbadff0baa80ec73fa343c77)
(br 134
(pk 6 29 0x1e48ec2f75f4f6326e3b8df45ee3befdbfd430bb2c133ee1c6b6cd6a462a9571ed2ac43376951e4130f6135f4364b526e6c4edfe7bd8aefad7c7beac7a6c57cf4d46b1d4e4f)
(br 94
(pk 6 28 0x1370e039af5dd2a2f7db92bed386d52dba44cf6986daefb54b6e910ec1596fbd844ae4a2d04de08bc959bef5fe79ebf0ac42855dd6a9aea6bd36fe7bdd9e596a24f)
(br 185
(pk 7 33 0x4afb8ccf7da15ad6ac6c18142b874d37c5923b8d3a9fea7bdfb3e67a1c22419edaeeada6e2d34ce729f4d97bde791be2f15afebe5dd0ee959dae1b19aa5f2474d6dd9e0ecee196bcf072cf7bb093857ee7b198bf771dcf76f7565bfecf7bcf26beac2da27fd7ebb7565815b2d77e6b542aee6bd44de9b67c3bef9265a78fe9b3f3aa9d7effbe4f77b279bdc97bcf26bd447f7d)
(pk 9 32 0x58f55f87ace43bed9f4dda5fa1e445e53ffc7fdbeec1e6e190c81c73b898073f17e7807eb28badc94d16ba9d4039b93a7d1790f7725170c95d8239c3fbb7f0566fd1dc54ebb2addff562377fc3b07d3e792fcfe4ada17e7a788e2f0f086bbaeeac23df98ee75a275dd762d0866fbe8ee0dc664f4a8da45b41e5e3b9ecc506efeef00e77d5bac7f19e2bf53ba84db926fa540a15f5a748aac5a2dd4f8bc91bf0763b9e7d658badc41da6c6edbfcc39d777ee69906beafdee7b7527ad4054f1a3de1c3ad8885f3a66f9774536451ab38eeeb7fcf6ab21d1cf24faa3bd553afb01d623ba548eea8d4d279ef2c24e33ea437dceafe79013eb3f9afbb9c6fa6deccebdf0ffee221bd53ae7536b52a6fcab223255598c977f3724d788536912bafcaafef63ac66f6038b7ab0cd227f576555f8a98aba6cbc9b3f87114a913b9d1ecb45ed7a22ef44792335f68d5f))))))
(br 163
(br 175
(pk 6 23 0x4981b8ae7086957bc3adb83a01d3ffc0356562791dc5a02e9d3d76018f3d7d11f87ba71374f943126e1d965f)
(br 174
(pk 8 21 0xa225776c71953ac4032308dfdeddf517bd76e2eb3d1dd945e7e37d3e3ad2af319ab793d1e61c57e225efaa4dc21f92aaac6623399fccf84cf9c715f5d7c5de9e6cab538f0febb63d89b5722167c46ca7f1fd3bca35651193f4aafa6c0e17ea878e8770e8de642b2b22101ffc325f6d639bd62b388c95b88bcf41dff8f54eea79de4071a31c51383361d323b8918fc50b)
(pk 9 30 0x1a6c60d17f0f2f94e3da7bde01d59ef1e0f5f3e5bd7643cdbd00d1a1e23413e0b086f607440ab179c5fcb1ec0286e1c0cf5b70f5880fd659c3bac0d114ac8addb57cf4b3799279d31c6cc72f238bedeaa03956240ba7028112fa8819e737bfac47a3cdc28d5a86b3a9cd78dc36128d0f2560b0328845d6ad4316eb3a9c6e4ac46f7a343c1606739820558d769b29f1d637721c9ef788cc77a771d4f6acf6c71ee9d36b38061b8bfdc9586d101c0b1e618d3df7700c8d626411fcc845fe33659f8c9fc259ddcd68a628c58377c5739aed960b1643637acc3def6581576cf8876feb1682ea80b379e8b2dbd7d6304c95815ecdc613c86c57aabb6f086cb653f4d80a379fd394f8eb10fc0e198d0fd3c3129c6544de471ce2577701c03238b5b536bbc2791dd63ff29cb596127b89e8454eba5c54319c7659fd67758bfc7e65bbd0eab1d)))
(br 95
(pk 6 27 0x1194546affc21bcd7705ecddf1f47f4b1197caa66b10fb09dec702e4aaadbb8a8b06bb3bcbecc6e1b3634747e377543a45ae2f6d)
(br 91
(pk 7 27 0x2e3255371dd77198f27edbb2d6a5cc6996de02c20f07c8aadb4f287610d7afb09ef157de77455587fafe71aadbbd79e85a9602f7a4e37e787a34dca3ff1f3ddff0bb3d1a16073ff348d268f19a750fb61b66f842ecf25b2a1d45343c312ae99b694062f)
(br 157
(pk 8 22 0x552abd558217a1f0868946ef4489ae5c4d6239b598bf1fc285ffad46d55ffc914bcf0f76a176e33c7dae23059999fd633ccc4f0b6b9f80817cf7b92d45c4167a7927864fc8363aac474e87658194bf77bcb6cb2adeafcf25f6dc7e42acf0a88f2da2acf3ab96265ef63aa9fe1cf5ff0f36a59f39e3e2596d8ec21bde2d6d7fdc405d6793fbdc337ecb5590ef45caa7bbfb2c2cdcc250c588fd3b6c6659fba68088ccaeca3223dbe98e9e0ddeaf83107c2c37cb8d)
(pk 8 29 0x122e1ece8331a315288d543e693d283e688c9a2eeb256fc73614edc97377237a435a0affee2a2fe8d27bac95bf11aa8314b2e5445a3b82dd2f367ca74b1f2f866ac74558ddb4397e7ecb19fb66e0c8e89f9576d72faa9fc968748e384b1d0f0bb6ea287658fc3637b32342e46cd5c87c96d748a1ccc37576d178b537269c6a9de5f53e06b1d6a2f9ba8b06eb0d818fea2287ff67cd6b9454f949b2f0cc8866ac466de3e9847ffdf491655dd72dac2c76bafa234ea6998f7336d9a9def3bdd6b9d630e4d30ed67edc1e471bbfee2792fafa4f08c0d4f1a0f3b8deab096dd3acab3aed9ed311a693dd7964391a4dd1438df4d224f4b0e8876f6d90e8e2392d62d37f0dde4d39b07c886fc96dd964f653f85)))))))
(br 180
(br 159
(br 134
(pk 7 33 0x77cab56335496b95ab6e857d8f17cbceb1a498b9d6fc9586fc41e3a2fd88f70e3a83af6a7cc150ddf015f8bc3fdd626feb58def1ec6593b92f35dd62db9563a2f35e7eb0afd2aea2146dd8fb5d8bdec422d42a340546f26ba75d4ef4395ca4eb7d875572c61196dcdcfcabbea6d341737aaf3c1fa67bd39ef8e4f)
(pk 9 31 0x7591b2687725b4669ab3aee0f7d6bf5dc5ecf911967db71edfc41da96b86b93318dc4b74b1572b50388375998beb99ab31fc070a67466375de1cbba548361a1c663a2e3fe1428f68719aa3081d3346335f8af03acda6ea2ee4aed55b50b560b8b59ec249f01cfd2bd72da9ad7428f63ac355178dc09220bf4927d66c3468b5776155aed0a037d3a584e9aae9aad74a8dd7d254ebdae598db4bb93d4f0e7af0d699bbb6ecb13b1d1b6ef98c7b0ef25be127776dde61d1965a0d7ef951834bbb251a7fc3a2b157928d195f43b1d6e49aa856879b1be15833545e7f0adb70349e9bbbc883f3c3a6ad9ea77af32ffa1c5a10dc95f4d6b96d4a8dde6b3610390e62cd056e3dae5759a54949d90f3567617246e2e0f62b79a6e1d67468dc2fcf7fce9a729f13862c88f21eec1724e64cc766438ea5847a75db6ecb17bad9e8d1b97664951d03ee3f9d30ec319aaa4cf5ed39adb94ef73279e5ace7bddcd365aee9319d994e3a7bdd8a4a1c69e4be13bf701373cefb8e556d03fdc7f7b7131dcd7d58dd632ae59c9473ca9c9e3da6d675f3ac08fc013f54aadee4f759ee441e07244cdb7678a5e6b35f42edefb))
(br 157
(br 174
(pk 8 28 0x19f137ffaaf36d086acf7b375a6cfeeb5a909ef26be82c95d5e9d76e871f864fd79d3e1ffda68cc332adee7f3d5386c941f55b6eefb6f0218f6bc1bc27fd93b0a1c7efbd71ff70d156f36de13edb30d3e6de4eaa10c87ab7583b35ef329052eb45a9dff7bbde4ab948b3e7ba582d345c22e447bff2b5ef1dd0eab3058e5a1fff37aa77592d223f793318cc1ff6f7259e58ea19fcb6bf75b8b6e9a778af0ebe0f5e6ad8e7f0ff4d75777cf3bedb7045fce8bd4e2f777df2ea77f58ef63916f97a3ce967c8f3ac5688a4ebf3dc95bb995f0ee2dbc9f8640edff3c638c9e57dc69f37116bf33c75323cf44b4edafb1bcceee489ff5b36d3afc9b7a4dfd9c69f3c8d87738d182c8b2d1b977c78d)
(pk 9 51 0x7a951cc83254ea8cd66286d6616b974bc1613bdd4f2b577d432b96d9e74a5c8b1cfe0db0e9c17eb32704b32c31e0dc884b912d358669c5d8f1a05c79ad7eeb53a86ea79ab0cc33173f9e556eedb91b96da13c7fd85a7a557da8dc42ffe8714e7fcaf260b19ae45df6bb8b54f9e576eb2af2d8e4f293a82dd2d761aacd24c7eea8714b6817667abbf989f7d156bb8b56a3dd6d73fb6ecb439ae529aa1af8c919e579ac42366fb3e2d20d4e3f2bba96d7e5f476dc5f2b948bf7d759e45f7aa7d960bd9b68cd72c28755b1d7732ea9b99eb317f0d1a3714b6a6ae56abea1db763b2aad857710c553f57f5f3b5c366292190aee16de498142b6c9b6d86f843575456f52bf77dc41f765b0cd385cef8ddc4b6c7750ccda457ebb2fa5554ae9625a7bac374d85d4eab67bd1e842df0b9879fff1287bff0c8fab9f17c7afe5a193d2f8df6864f493e5ae46fb6eccd6679eaccd6c7652555b69bde7ae35d2dff62867a5840403f0caeb310b6d1a29913165a59ad8416d77480bff1a191d6e9b7af9326c4ae978212d56f991e909ffdaef96d8e377593cd6176153b3c118dbb9b661f242fb732d5526e93d9a87f7))
(br 161
(pk 8 32 0xabdb4d019f38c4fe336dfb1367bf752192476dc5b41ff6b38dd8e4faa2447cd0cdd27fe6aef7e13ba94d873cfac5dcddd6ffa446c335b0326b6931ac4b6bb0daccdedb639ffc3b7136a8cc5e249a109cc66b30f4daed62917fc270c79d5acd62b3aed357e4f63a472c488f3f0c83c7f36bbbccc1659e49efb639e6d3a76b91c6f1a2fdff4681df4128ce6c4aeec71be7934730f61bcc331a37556d4b006a7091cf0db5ae4f3d5f5d6cf25810123d86794dafdb76f3d0ca79fb4a9dea1b6b5c36aadf1a02cb639c961fb6daadf2551e4ec24a35b1fc0b783b53bde54e58433d713cb1de66e5558e99f69e5ff5a1c0fdb55e78f3cf552fb1b341e0fdb2db5db5b76193d4ef346a6bad0e61cf032aa1d4e8d3d26ccddc097f2fa58621d)
(br 155
(pk 8 36 0x896a2d0c5bdc961b1c0755df462216dcc717f13aa585dc1462cb7a559857f6d7d0ab9d55370facc8f461fadb681eed9b91d93ef36d5a819ec5ee95987e9ce487c49966f1be9f2dacde091cbe3fea55a9cfb030b1b63e2f9b3097c8edbad48b6d74b0d7d6dacc5f76550243cd00de69b59a6b1c7ec36dc98191d7fc86cf5d5b6daca548b5d8bebadd93ec9c42bb86f47a30f8b6ac6fb54d4dd51e3c8312566fa1c6d9de954d168fd38fc8ecb4ed889b17b6f0e9a7d81ae4f526b52daed7d5729cf53c1d249c7d5eee16e16a0c0d0964fb6c95d53a8f00c2cbb9d28efa02a7eb0487ceb03cf1f756a7059568e01c98b535d64f5f7fe0ab7ff928ea779a75770b3ee6d8e4f30af8e8aa3e0c8fe3a58f4c3a72b93daeeb2f95616b9c66021f16ae5350e6f17)
(br 163
(pk 9 33 0x286f40c4fe3c0df4990ce276d798198a0ac2d938062f2f307a2dc47e329b573cfa403778b77ce4f05ddcf90580d071fcc8f63a9b13b59d3c7e7a0ebaf1bc64f49e9b056188f09f64f55623f8c9fa71e9062b55627033259662b29d2beb38cc18aef1ca9064b33f7c9fa18a6cf6333e45677afeb9882b51a6cf7e6e4b79e93c9d4edb5621d30eef086556e93f82baa9a7abb0e977b563ff00615b6cc579aee9ad7caaa77b6e1d713256a1ba929ad67638116a494f2435c47f95eb6bfe1b6165ba6341ee9d623f255d8743eee058563f27aed774d86ea87b41d9c1f1a19ffb0a7593c9875fbdc92bb1d3c36d86aec0fcaabf9d4e7f1fa8c64d7f337892593636d8e458e662961a2b7589b3fc94d95e0baaf341cab559e992d7599fded938ab792b456e3ba87546b553777d8e758e8cafbde2b9f8b73aecea73e79b3ce0e0ef563cabf5e1de8eee725e7ff3e70f7fc49e627c7b1fbcc650e377597d2c7fcc9964e343f567558bfd721582c27926643aacbb896f1f)
(br 186
(pk 0 0 0x0)
(br 202
(pk 0 0 0x0)
(br 169
(pk 6 34 0x1e19e4a6dcc42b33d1a3ab3012db8866ec56f869a49f550796865f26ec75f93cf5b765a1cbe91085545ab3ab1297bafdc9bd30bcff671fefad7)
(br 143
(pk 7 36 0x17243eeb9cc9315860e0257e53f535672d9ec93e3320e369d14e3bcdcd6838cd370c93e0bf559cf7538bc3392e7ae750caf79b4ce62a5ba441f2ddc1dcf97376655cdf86fae32bbe2183ffcf9dc967f4cca3e25c9866f461c3aada915f5b7)
(br 106
(pk 6 27 0x373faec73aae0e4ed661ce4ef27db404963ac2c76b93dd5b749a6a44f7dc5e871f95d7eeb5f42d1f)
(br 133
(pk 1 0 0x1)
(br 94
(pk 6 34 0x1db3be47fa11462020ef7dd6b064edc4b62f7550cae679bb4d72936d010a6cce1b3e9a4f3152c18aef4e41c2c6632b0ba8310db4dfea9a77d3cb6ecb4387d7ebb3d)
(pk 9 37 0x16cd3a428dfc245d43725e649f26acfde0e321b5dc83d58f7ab1be64f24fdbff13b56660974e12d4653f7cb59718396cfff53a81f72e768ccf70f019ab505c2ccb6e7b90777d2fdc7335b8d937770842c1de9256cc95b56ba692b9412fbc1f8809edb72d9efd4a77fe4dfc95079564b749ad2a9ad759fbc1db466ea25812ac3128e4cf2e2dbfc9467381e25b684fba527ff724d65b24cc99655d495aeb35a80b6e9bef7606fab6a4df283a7b2c021ebba4cff0c3205b0d770f42df2ffc7abadcffdf994f686657b5ab27dd64ace2eb085ed7eb53c1f93c1956d0cf706afdc3dffa78e8ffd4f23f43b2ea9ef7d1921fc426bd9392b1f8cff7471b22d7d09a3557bdf239cf2cb370043c6ef37fda2720cf73abb4d6d72597a627420dff0c07dc18ba42ebf19aae10dc334e3f65bfe5e0d9c4b6e27ee9a1158c7eb17f7cb067929e6c37d350c325e1d3daa8b653e7a5554f2f7b069a2f3dffcc54b3df0b2c9e02d3cfe262c193b50d554f943f3ddf576dba1d56bf3d7587dde57)))))))))))))
(br 174
(br 157
(br 155
(pk 8 31 0x1aedb67c21815ef7c9593767bad4effb920fab51916eaf5e586858af826057bcb465f29b3ce45a8dc4c5c7593f09f2f9e71dc6624ac9a2961a53f8edcc442f36f57fa55dfd01b558f114967a3dff837a2db496a1b6cf4c89f2861d8435dbac497d0ebfabe8ee79d5febcf270485daf118cf07d93227ff6baabbe953279dd1473b6c3cffdce6d8ff3e589b8430c9dde658d58b4ab7926daf75bf459bf71c758afaeeac21bd99f3467c8f11a6f98bf5feb3dff53ac443babcb0b13809e92d669a1e7e45977872760277ae777c7d10b7bc1324a7f96bad4229555558b3ab1e21a575af241ea70ec460bbd0fc4963ff57fa645dd7c7d7af22c05c93f425af17f1f8a0b)
(pk 9 33 0x122eb753f95e1bab88a93177a78d7fdbdb7086c71187d7abb5f8cd2236c8ddb4e332b8fd23366d17e6e7e235f3fe7eb6c21906bb09ab7b9d45b114ebdb72b9b906230cecaab7fc56e6b255fabc377fc20b9afe71fc456674da4d952293e16d5d66bf75a19d8e2355a867f49927ff5aeb9b4ff95c89b1c7d3750ddf325d6be724fe7c8d2d05a6e9602e7d1afe28cffdee57ba80b6e570e65a5f488be7f347a066c42e3cebef7a53f1e612bac5ee191e9f47ebcbdcaf0dd3b5c5a2521548782e1b4b0fccc57259eb2c88f6add60f7f6387e04324da57a32b52a0eccb5caf16bdef93c94f8e6f9e17c64fd6a937bd50f69c6e2ee6ebe839bc66ab7ffec0ecbe2d5dcab7598aea057bc8b2d9dd545f79c66a31bcca9c1996fb8e2d8bdc22af86cd78b45c5ceb65f0678a10c0bd42554f4fef7867c45a5786484ebcfe1c55f70b))
(br 155
(pk 7 27 0xbe7fd4ef5b6539fbccdb9ebb24cae3c2b16953d69a6388ed66398cafbbeae19a717cbc5b80eee01d198e0dd3bd5d9779b17f6c4596b3d270e1717c176d84fbe77d8bd761e372f994b26c8cfb1d3ae10f3792f8bf682c3d4359927dd2f9cded701947f62dab0560191be4be1ba8665763dd88326e7e3af573acbe5725f52ad263ceb0affec74d4dd5)
(br 169
(pk 5 14 0x1e9415c3d50130ff78e77a6afce98d0b7dcf7cf49b4c8d4b61)
(pk 9 32 0xf5eeab71522cf6b9de578bb8ebf5d4aec71785789e6fd9acd683b05e558e03be6bf1585c8c9afe4de91789b46fb1cd9f17afdd6960e9dcebcf04f5268159aae9c1f51ab38eba4de7c8197c171f7dc4dfddddd69155ba934feabe25397b3c173359d48191239aeee93bcbe3ac729e35563b8cc05b759a45aeea2f1b0fd1279fded0d78bff603e291378792ea91af3850c67f7360f6f6dc79cf552f8bdd4fe46827ed2c5feb236fd227e3785d2b36eab6a3fe1714f88f2bcd8edb85d7f3604fff68579916fb91aef1d3feaab37f147ff6d4b1f71a3dd5af97ef735e2309f28c5c12aa7fd16236d4b1dcf71184faae9f3fef2f328f1cf7332facf3e2fab89597845d701a464c215fd24e3374a4d7d589bcc5af7b7f95e7e94fb1f8a67daf64e3f3785c2c0cd88aee9799592bc5a77af92d5615b1d285a066e1af07a17c52bc5af795a0c5d4fd0ac4633030e74faec0b258ccbc51b5ef22b73276f1eec4213f0ccd8429bf30c88dc48b0efbcc533bd8ae6552649160ddfa45bcea187fb2abef7955de2fe38575fea2f818f25e1bde68c2f2dc3b98fe6f7a8c5663cd8f226eff6175fbde1cffb6e1))))
(br 163
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 186
(pk 6 19 0x19ec3a72a9376bd250343619b5b36d5dde64a5774ae5aef7c3986fc7b963321fae143c5a93d3)
(br 198
(pk 6 26 0xe20c57ebb69a597c36df74aac2e37638feb2c39ac2443a5816dc7f33c93b6ae43696abc306f6d77f71bef4d7861e985c665f4888daee946cd0d84e13c8fc16158b285)
(br 178
(br 157
(pk 8 31 0x29cca61e10f9ae96bbd7bbe6125932d849d43f6ca77fde81fd32c7062cfb0e79ebfedabb5fb6e4f6597d22ab49a546cea044a6fa9c0d0bbfe571996c323db405b74ab2dd6975f97cdd4e17758b57f5d52837cf0f6f952f41f9f29fcc4f2fb2aecc95fe565b4a95ca71b96d8e955dafcbee98d7fc6625da6544c95b6ecb5a9d72e03c907b58259fcb59465aebb2d9e9ac243603d61c373abfb8aecf4429b6527a443dffaa20eaa02c393614d7242c1e0de1c9f54af79ac4be25c2b36dd9f77)
(br 145
(pk 8 34 0x6dfacfef34aa76554f77d833584bb13f9c6ad7ec1982a977c33814313627eac712eee65781adadb9bc568c40a1b51aee12dff89d4cd6b223f9902205e26f9bccb5f6d1339319ed6a326e559b67936cb191227225bf82b16aadf389d36363fab9237e48a6d9e9ef32f1bee2e4b4d9671055a9ec96cf304cf4f70d021bed32d190dd98c79b486e260a86f96d5f8cbaca32fa7313bbee94db6e0ec7779b2cbe75bdafeb1da4301bb1fca7da3a1693da660b2df25f638c875e6bb6d20d53365c477842594f526db)
(br 169
(pk 6 32 0x1f34ed36563993b598fc35db3e9a59e5256e2aa5b19934df1cddf256475d80927ea53e38fe6eb548967560daf93c5ecb75b6e7a9361)
(br 123
(pk 5 27 0x25b3d9f37caf0919062b31b5dc42171274a62bfae5b477d3ad57eeb50db7659ed565f61)
(br 159
(pk 8 29 0x1ad2f2d9a4acfa86e977c4bff95db749a9cfface83e15abf8c2ff761071b7f77c789bffb9198ff5671eb26ed65854d5e15f1ff1cc95cf615aafd4efeab27bad96c70fe83538831e4f75856f60fa18976e3ded0c998feb39ac36c2dbae5076d6393cc94d845435fa55d64b5f36cd01468e87f37f3d57ae53805fc44e1b77d6a8d75aafa86997bcd832519a86a92b98adb343dd72201aa6f)
(br 171
(pk 6 29 0x1b5ec423dd1bad4a8427b1f56c1844abbf314fff59de9b4d2ee9bca49da8b430c57563309f192bd7725f10df32be4f1ea4d3536bf3fd9d9661c68eb1dd5222f)
(br 173
(pk 7 32 0x3bcfe122d03cc1eb4659478fa262db5237d3b1685ba755bfb88e704dd85677e18323cdf5d9065b3bf86bf3bd2db707a6957b5eb2cffb0d969e6dc71ed7cdbd636d5d9c4b1a19dd5a0c9da6cc165b27d8eb393db4cc759580b4cae2f)
(br 143
(pk 7 32 0x5e5dc5653694c310d4b7f0dd140496c275af6659f5dc5a4da0e9eccf4e5b07d255dd831765ca895073bcb64ed85ff1b14f96fc33c5765393de83dd680b0aedc4f6bf3d7fe7453dc92d965b3da6d6a1b3da194e7b0ad3695256fc36b39eaef1c1fb7198e97dd5b5ae91)
(pk 9 32 0x4d8cffcabb3b09debf27b1cbe7f169b567b326cfa03ea4c94f94326622672765b2a5fcef0cca88306827ca92590d3b3619bb841bf86cb66b5cbad4eaac5654f102eec4a17c21ee9d670adb755ed0ca8edf169270db6eff99e9ba74f1674eb96ddc576a1b0e383cf60ded08a86c727afe1864fe5f0daedb70207afaec9eeb304fe61c1d341e0da9cf91ee1a6b05e54042415dde18e6eba306c954f6d715da9cbeef0ff2b8e6d1fd36cadb8f76771257fe7cdd83d7c83d395264b5b9c1757e18e6eb4a37ecc845cd386dff7f2763a30cefb3ea5fe0e0c8bbad1dd4323ca87d5b19e3fe4ffbbc0fc39a51df9ffbb005e8dfd4e5b4affc74773bf8b6b5c128d8e677ace65ae4192b2398bd41b315435d8771cbe4f33ded223a522bb46239845df24efe041beb59a594eae1ed95d4169a3d6a1e08dbbe9a55c1c3382c93b2866e47accb6eabb5a95d674763afd85c5b4cc32b39783d96c7fa4adc41649d46c71d75096980a6d76cb879603b28cb72af924ad367f0b947357e4fffad47d1997cef63bd)))))))))
(pk 9 40 0x6bae5e6578b489aa40ce18c9fb4ce4180a15c45ada77a5215fca7c75d87e5e39a5aeebf3bfff61659b1191bb72cf6c0fd2b1d2db66677dec2152d434eb0b2b6d2b4edbaed7e30c973639a0e336d75253f3d82edb03341b5c8088dbe07c2b1ea8f69583ed49167baf2c17931fc6f0e2680bcebe7ffa9dfc17bf11b2c734b61016dd22ab6503576eb5a864fcfd6d6b8cd26bbaab1db65902fc2cf753f438fed72fcfe022f6d46a743d57b6c36ddd4dcf6ff85de6de0ff9ce6e692c27d1a05926c2cd8de773d77021bfe104326e6f519853cd67cd811ff6b4f6e9aa2abfb6fc904aeb26e449d879fd53f42ea77cb6ef367b79527b61aceaa8d1359e573dbcfe77fd53e7effb0b68dcc3a77175aedf21d97eebcb03e691854ceb6cd85b850a331fea87f96659d6af5aee1626bfa9225b5464b9c8c2f3359bcd3ac2a76f1fcde1c02aec9d85d872dc919a1566ff9fcbfb11fd0ef9d9e3332f35387d58eafec30db5c66029311ace913f51abbaa8b49153dfb92bb1be397e17086bb65aac6602916dcffe132dff0f5cb5c970ac761bcd269adf9704bff53a1d9eca3f6d8cdd6ab01853ff1aea7b1b9bc3d26177a0b))))))))))
(br 157
(br 178
(br 145
(br 173
(pk 5 17 0x16d53fb3b5ce75eaea960d36efba5357e32ca02ab)
(br 123
(pk 8 36 0x5f577114a0f7382650ead7de0b33867304b644cc96273af60c130281a1b0949cf930473d59e4bca86b55ecc6d37360c24363e098148b59a0fff1431f07ccb8dd0cf5af78e23efe6b8a52aab51b694512e5956426d149d795bff32eeb3d07113acff8e67b8b2d1c7c848cc7cfef4c7238a46ad337c5b3224ef47a50d7c99c32e25f7f15dc5f23e2fb5ecceac5aa2cc7dc4a2b4d073d37dae37cb810fe5b638fe13462d1f3d5d0123a55d74e5559bae845f4f)
(br 119
(pk 8 24 0x6d4d084527f750ce1750afd4ecac9f6612d337d75d21b12a3385fea110bd3aacd4ed3373109ea5788bfb3ca28a768336abc7a39bacae75f4ae4421f09ba0ce529667cd99cf10ca9d7936c955afabf0972fd497cce5dcadc57d73d2572848a42a9a0b3517f2ee9133b2885ae9b8302f9bc95ddd83654d570c8bb08fbacdb7398a1b2cf5d7572d3748d5ac3264e57b3b486f36983f855d8309035959c46c9e6d7abaa137dd2653551459836579924fb3192e5a16af8368367885752c64e5abb3795e1b6764f32493886fa53892cf29455dcd770ab5cd707)
(br 175
(pk 4 10 0x3f8f945ea6b0ab2cbecabf5525)
(br 177
(pk 6 27 0xb9e43e96636f0dae49d8e610d7e37a4eef8def5765f676d7656d0676fa857d41d842e51566a7)
(br 183
(pk 6 30 0x25f5a70fb4c8e28f8ba4a52d771cbccdf3a9a82c97a1197f15c444b5b1d69f694f0712eedb75a82925bfca86daecb1bd3c77fad58cd7eca5f55)
(br 115
(pk 9 39 0x5717387dd64f3f97d8eae1164ecc6a941cdf5ddc6a841ab8cc243ea22d2fb79aea82d52cc63fab96110afac9f70d656eb28395ea1b3b710dca8224f1cd8acf0cf555f4d56a6b316e7386844d6aac18a39b7a0ce6efd8e379ad7d572fca99e7317fac67abddccfe20cebea54379d90d2af8215f3dfc725776f37ce5732e1684839e92a6700d37cdf4be5c4be3fd950e527782ab058fe732e7331a62a69ddde61b54bd3ccbee9091fef587f956f8ae3e1bfd307aa942ef73bccaf05a8d56636675f47337db42ed36175ca2543ec75727b2d72c20b0d86743676eb20ff13156c3d2db2b059acdf41eab899dddd2a62b3ca41f67d38bbb5a8a55064317597c93afd954542c9cdf41fcc57b1d6d7d1ed3a5fe9547dc341ee72e49ce5546caa2dc2e7a64fb5c358e1cdd32e0de4f8363e2be7c5b74f451992f724be78f60f3608aa4f5075dccaf2b96c2db90fa9dfc0c42e24393f81884593cababa40acce65c1b3c64f2b4e60ce606e57c1327d5c16862171f2aba53ee61b2fb8bcd96ee0aa5421170d6b70672b2e1fd960ea135b87fa29a6062c18ddc8579bfe612beb3b16b2f5a5128e635214b)
(pk 7 29 0xea13fa2bc11d16faa30acbaa8e7d4bb8fab8aeb6be5495eac57eb7ac973a87c9e64855df5f31dea54b7f2111091cc701797ebea355cbbe5b4a885848efe749fd2a3fa591dff5b765bbec4ec19e8858f767cd086c7b7e9b19678bfa7b9b93d22d20cd6c2bb8542bbfaec3999759273d54a5593e4edc34836135aee3529559450dd3ae765))))))))
(br 115
(br 109
(pk 8 36 0x2b4053aab84bd166dd69378e3919a91547b731ab64058534df7af75abe1251ca82dd57e5b50b1d9e32054d87ed4036e56e08ae2b65d3472cfe1a0ae39e1a65d143390d58afdb7752d96b8e4f4ac25b3cae1eb53d509369e3ce56f454d9763e3b06c9586e91be6ad9614d058b8dcf88a35dc3cae45af9e8840a4d551cc8b9b2d92b50b1dc5b6026c9c8f3916c7711cda87c2416130e46f2a73c94f47a3c1371974d05ad4e20de3b730e45f4caa5492d161ad572c204c0b4c4b172e47e503ecf653db50c454b28952d349a3e3dcdbd2b46192ff5883127818da92fd14b164878954b2bc18848d44a2e2906761815c83fa44b2e4be19ba7)
(br 91
(br 117
(pk 7 29 0x51814c93acd896d7eb5062ab31de873d152a3e6553cb91e195493cb605ca1d66a562ab35a19d8332099460a6487d3e3d570d9cde6cacae2d20c9d85577698fa83a6867749adb52a35678b94bb22bc7c1f020129610313f3b500b0cbcd83e0fab4b616e1f329702f1)
(pk 9 31 0x36f223e31258663b60254e5996f0546b63922d5736390625b0960c7718356831325a6648b1adeac5f4d95e8ce0814a9cf2a952d7ff4a95fe184465d458608e785b95e8c33a552b14335a65ff4a8656d9e1edb814ad3fd2a40f972d8eed91c85c453cc774208823471c0c7ac977837e062a17a2baac972bcd96cf768c1a347da9429b07faf89525b75afc6f813d50ad4b51e07a59b2d5c5364f1732c96aba65171f9f2861d95899eaae5ad49a3fd2aea56a94eb3de244db627e50b47c25b548844b644d9542ab1e3cd2a6da64c6173787c3c36c32d8d42489a58c79760c22952dbc11cad4254250a5b4db6ca056f9c554a40ff14ac2601b541fd93688afc3c2e555dcee69faf27a88584ae549a7a56bad2cc73912b5715c7b3ca29732ca7828989b2e188c77aeb3dcc1d97cafb40b17d5acf654a8e53ca90317aca1e05b52693f88f5c4e3d63dcacf268f0e5365cbeb7041e372b9ea5eac3d1f550ce5702aa52e0cc7c95b63c1ec51c8964439eb07cf6ac391a93d5788f71ce39e0bdf89e17ca9d9543eca0f55a92b8af0c59e024b9bf9))
(br 100
(br 92
(pk 8 20 0xf46d2d7eab6528a0ce3edb51268bedf25688f72a0e0b1451faa55086bd9b05cee554acdb8c457b5b13891ea5ce62abd0233e5c3b2d4c9108e52a57678c1e1adb65386bd25ead43cb026a4af865a95ec4db0f92c0b1b70d61a8ad952468f92a54aea1b3cdc4b99da52bde9920bbdcdb62dc1a25750d9ec32d83f5619c89833e51e06c7c79e6c6a972b9455883f563ce027a37dba7)
(pk 9 29 0xaf2fa65abce19cd692a25d2b57c18dc04f54eca2b829b60bb2b073c36b8260e9889d133d96d4a23f3675955a9d16a32b821e9b43402d3f8e3064ace4a7b56d51a8890513d3e60c1a2a6c0ade3b990d62730d676d90682e679188155cb61fa6a30ec574bb13bac90d1c86db46ec702aa4b657f85d4e772d472be53d893655aa786e58ae1a8297cbfc2a43ed9658e56a025714888d47d7a4ec55ab86c57120eda7546e1bed46a9a06aa57e4ba706cd34b2e5584b88b7bd09514d276b112effac952ab128232ef416a74d6d8f0354b6f2ad1048b90d28e1825b6aba794b732a5d4fc4572563280d151916cf328f4ae0ca2b70413d648d168601bf32b8ad85710755b235c196d43468feda9c4dcab562bb88df69b6b9618e4b6c2ab30605e0913306aecec6ad9111acae306d4c5513670993e05ebcc1cd25cb99e3567c7337d3594a292db64bd5386f11b8096c274c44db20fdf87b6c962bad57fd2615aa6ca4db259b62545d25cb59940a5f0cca0fda95eac9b0f651ca9f71076a1b269c5aa553b86878073c6e5b5fb897737e892f846d5a2b8aaaf2a0da5b6d857e4b8d4364bcf2a4ae9a3e3dca3726d6c2b55cf57c31))
(pk 8 33 0x553bdab6e11782572a62ffa5b82d316670ef465143e8760dc683163a9c73f203133143425c7d331c52ffac29af0486a9c1369a2de89ae9f91985de092d2a116cb2bbf34e9f00ab4745a256b44e2d656bb95e350d52192f45e6514b518af0c5bdb25381b4d14e0e98f9a2c2b6086d3434148fb647a962f360a4941fb6d93cd452da612b7d18059e33cd8ee54a5c3b12d6c1b0bb3c9596d472cdbbf068c7ccebf062cf2b7ac33067c97fc5a7c9ff75e03ebc7c6ad9715dccba6035d6c534cc560b3b67817198f8f0b03db52596c72cb41fcb1c27df3a6c7058ec9706b692b652d449ebf895b422882ffa3f25b26d0d60c958a9a37e515682d4f8ad068e08ee4b84c0161a24d8b92b5706a2928ac2ced83014d6d95296f490f3cb68b41867a0d834edab51c80dc77101b958ec21129e5f))))
(br 125
(br 109
(pk 8 30 0xabe2168fab9bc25df12e88963654ed8ae9e9a12c6c6b7be3fa0698a1724eeaffaad85d64adb26f4dc315e8437eb44af47ff895e5c61abda8d9574d0f8df46547fe5e6c8c41ccdf7d569512beb4eff55a9e92b2e4f2ce687c79adc3e2364f05bfe25a4ea1ba497950b916a14d9bc644bd497258f31d92ca4f3251cd85e952242a711f078dcf52eab31572e2c251688ebb229b534caf108b4deb50f4dba4642ebe9be0b0a849a89648786cc6418a495bfe32ab5cba4f52ee1a0b615ac1c1f021951db1112e5)
(pk 9 28 0x12a279b646a19c66ffa558536ccf4a2877d3ed8142a7ce3e7c93c2d5794ff8d808dcff95d8637015aa5b28fa1bbd3ff1ac29ab575a1f5452baee0df497761b082c2ecfbfe2dd628c59586f6477ee46e5728ad95ddd6f0d365951acad35435a95eccd975a8e1b81037666a30677b2ad70cf46a47dba74a826acc84a6535434ab0c6e19ffafa53816dd6659a8788c3a7db79aa49e521e6962352897646daff28e99cae354a8a4e9629f26e64e5396edb8a4c1db06fb6a72ba0c35a8f567a646623cd27ad5523c31556111fd7fd0706f6928227bb277e847be0a8b092b431ecd0115cf69cc9576aa92adf245b2d520523ad5c4d36157796a7b8e0fdb93e5c4f63b8f58ae3dea32c2238da540f8d9711d2e220fdb9b297ab1eed5ab8b1c4b3e47a78daab51b361e525c09d7ac7aea3991dd29acaeb61bbc47010b91))
(br 155
(pk 9 39 0xb35c896b6e283b3b5cbfeeb5aefea195d666b611f466bbb6e356c8647cdce2dbaa51811ff017f17fe5d5b6353fa27cd8db36ee4c93d776637519a6c78568e489aff58d6713709806810b91c24dea1aa5f2b915ffe3fa586e75ebad86f833e5b74f753acc9251e9b6da4e1bd0865c4a21eff7660c1fa91b9ffe2024aa1278fe3dd671952bbabd0e296fe392fe39467a3eaa4169acfb6e3d32175cb0c984a965730ffc45bd1fcaf8e3fcd93d76c1a541df4ac3db32cfa68ebdac77462e8abb226ccecc6952b9063c0ce4abb32cce4f713be772b8666afa2db58c97a067db116f4efa31af08d7ff4af512d987f499c85a6f095ce49c6e3e05d74e0db5b21676d91a8cd7d427ae3962cc8ec327bad7695343cb3e8a7a3511e541fc1da857a72589695e6a193daeb35cbad9695da29fa94e1f19377fdf27feec6adb286f5961bf59ff9305f197bd96c77265db7ccad5a5ad38dff920d29bc243ebe9432d0b82ee531934abe8fe49c5cc5d72af4879c964d433d4a9995586db21095e723d99666a36e8aaaa52a357553e0c47373aec8fab)
(br 151
(pk 7 33 0x8e0db6da6471ca84243e34db9adbad4836d19ae5d6a50972906b9573cd95ec896b651b9ccad65f61366ad2a71ff9b604c32e25aa49953853496d350dd4b6a1cb0592ea10fd70f734aaa8d013f84425df55b1446e50d906ab3159db080c8836ff3df61a2ab1c9fc2ebbb4dd4ae976cbfea15382cdcc93dd66f)
(br 105
(pk 8 35 0xe3568d43ff63ba9283121a331bb2c9faec9f0b0285f393b1f3e39a0ef3aacb04d8436163e49e76eb488da12d364f9be3636858988fa1ea18dc36e241a535c681b9324e2e36d4b79268db9d6a1969aed2a0b9770dc9859868620dbdd4ff4e750a8dc09453aa365cf32575dff67d4eca6f94535287b60976ba95c5a35689d8593ef5e27eb8580895e6c9f970f677b24b12b25454f45177c729263cdf3e52b24d2c2b8852ba181d97d56ca0b16e0d0b7256de4dbafaa6bff93cab05c8bac25d49b9b69c48aac7a9f6c37ea24cb4551e957d3246fed0135b0cbad453c9b09b6ac1b4b75014bb6e3688c90f1ac3d7eb506283cab2c96331ae44331a4a0225aac7255fcffcbbacd)
(pk 8 31 0x585c78e2db847d1cc2496511ba55fa5cffa9cd7b22ff48251b4b28a971e02ee9a2f325afcbf1a2311f2e83a85b64c1e4b4bc88a774a5d961ba22130b58add7e83944dd2a615f0dcfb56254bb28faab0fbf86e040d9ba5fe8989ad954e6abb3792c7324ec25168b1da4365683ba47d29f3b01698afb297091ad982e97330c3ff1f468ccb13ab48be725c79e0a5b673e1ba5c9d87fa2e91b1cc7d41c46d392d286f42023328adf129447c05b21623688d5771f76c3ad3b31b6a31499f4ae07cfadbffc8315ddea2e916c3edb856a0f97019a4b9939e09b95d34959286f5675e5dd46372dafc4c493e9aff8f1dec930736c7147572e3af4d6d7492c93e5b7827786e445b1bedd136d080ad6a9908e3cae9eeb)))))))
(br 158
(br 123
(br 121
(pk 7 27 0x3e47c6adb190fabf2cef5f6c84aaab92b77d3a62b5c33511e14a388e738bedb08aa92b315df23b5d3af22b69c79c57326b721a75e2bb5a6e64ac73982113d3f3e7aca719c0f5f07c4587a183c0bfcbdf78ae0fbbd47bccbf8be07e89fa9d76fc1f1875c7987570db6452db1a746aa748e62f12fc87699fd5c7256ba9ae8e098a5f2193fb8d38bef27c8fb3)
(pk 9 33 0x10afe7e2da1c9685d4f27ff8813e356b85e1dd691d958b5c4df2bc19fcd107cfc6b9aa1e1447aa438a4e5b2be2b8475b77d0ebe3fcb365969e01733df19fd87c836c9beaa77dfc79ae1e45264893ad95e029d6cbbeaa659faf982439cab81fbed5d4527ea75e19c56be7fe1f8feb3e467cfc7fa2baf95a2293f0867324d7ff87df9432876b1db3e10c5ad9759e49f9e60dff3048683b556b878672566bbc9d7babd438e5df226779e758de095ef9c7e3520c8ea341d3afb256dcfb0cc4f2c3e86f41f54febe2557ffe2fb2d837fdf2838e49edaaa9d5087f502eeabedac212d32dec8ff7e71cf1106a520277bab3da6cf93dd6c2bf3fb887cf5b76c6d9fcae856cbed831fd88951dc5d67abf3c93d2b4e16d5df6b9cf211065f30e856d80afaa9be045b257afa56dc33865fc332a1f2c922bd314cb0be7afcdb1e32fe4f95f3159e1f442b5b7573d5f9fc7396c0a06b4cc5e205c7dc5f2790ff3d7f4e7167afd3ee86f1bf96bec1b6c72cf550f23afc25a613))
(br 155
(pk 9 27 0x728ecb588f48c0f963d5d27f50dbdf3aa83b4a9eb2ca747559929fe4eaa17cac645b8ad956cb71358096c944695bb04797d6ab67a69fa3bb33dceb57988db61a87dbc4afe53fcbac33965763b0865b169e8f3e44611d3a548b24badb72dbc94e22f3d3c0f0fe0d637127b6e9d253595df607c17cb577577d57ac87a959b6c6b5b3fb6405357c79cde0fc1aa47f0446f55568e57c3d5c6f090bb2b6dc72f20f230cad83cc911a39b48e1f42162647e9c53ab88fb39e36e12f785df23e1e5b22d85aecf7a3e55a9fff05b5f2d4cab93cf95ab27d84724342ebb9af7fd355545e9fc575cb6cf95f1e19b9c3f9fe76256c56788c5507c7da83eab45ff1e914aa5a678b75150db71e448e73f07a26220be2bdddac7c49cd5d6809fc7d74c38f5e3e2ffcb8985df619dd68c9fc9e62808140d119ef10ca68b5d2b1a88df9e1e2dd2af33d1fb8a9f27d3dd)
(br 119
(pk 8 32 0x1343e5128d54d2a5ea157c15e8a68fd890aaa46a13a542a90daee2e193d555b24d45669e37a390a47509be1b11d6d5584f26f27eb864f247a707cbbd3a57ed4ebf0bd98fa0b91589cebc3272cac3610a6bb5e8d7832cf4d074e9943f345dcbeae839be852bc248ead278354edd43f449ac502fb5348c17c7cf2a26285c9e83ddd3a9b523782fc503576123ea0e9d6991d0b938afd217ecde64f23b06a32609a1870475f4d555484316927a2ea3ea854f9bc9e3ca2b129ecdd5835488cca354f2c5fcda363eae9347e783d760fd49e90d1457e1ca30a4ac6fb102a859ea77bcb6f349)
(br 111
(pk 8 33 0x693c95553461a17ea4772d814e7108befe7ca1a194aeeb4def5d97eab13f2bde05195d9f886ea6bd9db6577090f8b593bbebe8fa6f92ae4fe234eb5fcc4ade2eafa688ed485470bf45244f5faec926f37c65fa3d2ef56b96762d698fad94d2e9fed4df6b91c5c4906749c6c5499bcdf7262389524fd274667ed107f3386fab570fde893a29e2395e62ae4d6e91568a595129f44a10ba4ccfa70a57b31b3b0f86b4ac50a30a8f961ce7d0ff8992b3a3af7adb12c9cd333a891cde112b95af337c72a165b67a955347f743325179104b94fcfb49eb28d34938b4df5091c9a7e6f24d381732ab37b2d54a24a92cce5ce66db93ecca2724f66b6d961126d386d6a7fcf)
(pk 8 23 0x1aa862341cdf6cb0b6c95775aa15a602f46b0cc6f6b3ff137b69fa7f517af2d1f0de7e49028cb8e51ae15a643a888a419fa0487cf0451f1cd6c1f1af9b655c38ab96ccdb2f36d31447d21274a358f98a4a392d5be210fe5ba9f2f2eb1a75394ca327e5f0c9a822462dda0f83e64b6fd1c925cb655ddf3827ccfe7ed13e471529faf9508ff1aa1ce3d6f7c95e12e91f4b6d36c808b857aa0204a57abe85ccf356db6457f94f38924fe3256ac5f2bf1193dd34e1d55dd265bde28aff933c069c4a9eaa359a821aa4f2574d112aab3cfef37ce7ea9f4ccb2bd9da14fe7a3535aa9e45b97cad2791cd)))))
(br 174
(br 106
(br 102
(pk 7 23 0x7fcab573fef5358e459ff6cd1afc24ca7feeff59ffe49ff6f2d9c6543bd9dbd2db6635b73672ca28db51e857a9ab2da49ff614d5fa54b6eb44cc1f529fffd98ab949b0afc29b36588cfe9508668cc96254a7ac94a355df2d8b67f61ca2579101)
(br 92
(pk 9 28 0x1361eaea5d119873b5b66d8a7a96cdb547fe8b6ae9080ae5665c8f28a260dd46a4c8666b6d1950eac0868d4855d6b941cd649f38a7d0119aaa50eb7d6d378cd15ff3d22c5ca4643f5d66337db2908dfff5d086e2808fa13e0e62a6dcdc04291b19afdf6ba3e8b8c962aa8b3ff8ae779bb1c57baa1b28f76e6a5d3d6dd54c56519a50ff5ffea5551254b288947d211bccdf63d4b55eb28a6d4633e30e2e87a2e49cb6333738a354b872acae0bdd59a86caeba90331172c68c3b89aa8cffc689e8a6c188cf5c39aa47839c2f0ee49287be7076338ec3b85f8a1a21d275996d95835f9ea0e1577c7d0dafad70f0a7ada83d1cffe3375179307a8abc57599d5ae07d6f331ac858f0eff9ae3e86dd68cab0c57e2bdd37089dd0214b8ad5e86eafc24985bc36a44dc562641be70f7dc683c5b172bda276bcd)
(br 145
(pk 9 34 0x28605ccda27198b1daee4c603738e704de088a39dd0a56dd4ef6dc297f6b8ab57f66b5df1161f92ad6a8ab4c977cfec7116f27135ba8b4c4c939c60ccba8568c6f39375725afc3a988eec4ebeafd6ac92d857b9e56e813ea0216f447e7f6b8dde835b916e239c869ad6dcdbf827f3f1c9926e1fcde558e782eab64b4dad57f66ca9a05f8ac24958aa5721bab41709a4c7d0b765498d47d04c93f610cd25856b7b1dbb820988ef28e6cce8c5524ad59247db3386813210baa48331572c23ea4c969a9b7f0dccc42bfde0d7e1b026e2bf5151926fbca377bff1567a3550fed84ef5cb5c365b6dd6aea1aca52728ca92446cabf3fbbee2b3011d55a39638e738a64be750d2bc456a2da62085bc5b46a22b88a7a7f58b4c4dcd2abb9162e1c9161df2da627fa1fc73c4c34dc14a4cef56852459b925830e5e97e7a1315c1dd722dc9c2f77498de6a09fd82e6fa30dcf68ffc2ded5577d2c44e2b69e754babfe0e61702e95bde796ff87adc61ac9d7d1bc13950398ef7df3379c5b151ab55d946565abd1eb)
(br 212
(pk 9 31 0xeaf2649b9afcb69b63b9887f4657f90d15d1312e7c11e21be12fe6b681edec9caff77dab76ff437057f536c7589b98eea39505c189915c1145b6ac4641f4766215c3c86ac5367ef31971ae0873a6c621ce92c4e7123256d45f9dc3d4360cfeeb7fc868c3ffe29b0163e56596a35e46dae157fa57f97e2add59865b4dc93ab9d6963fbd6273f06cb5176162711e7c3f15d7dd76c8d73f77dad66eb2bcc50fc6c78ae8983e4c95ff81f889b98efe195add089fac044fcdfad7511bfe93290945e68b5cb2ac45d6ff946f4feba9a57f8ee23e249b92da7da44fd244a235224356a947b69b9b8b3efb3bc46eb3faa87b57849251ffc058f94b705c77715fd05f6a8d964347ada494d550f0b64d9f21a5dc735c4c49393e9161f305f92126afbe1279893456f098577589557b51a1e7e4d148996c573af6f13147345257fd1a911296e362b9fd15c08295d57b50b453262fa91f3098ae09a48360ded1f4131ab679214abfc1bcfc7a549a280b89de7f757ff296a1ad1dcdc92917114bbeae19ba59bf95e71ffb2a4f09b4573f9aad)
(pk 9 33 0xae4a3a8e6fb3fb3ebf0f79d3657929f8c8739cb27658d7d18525a5869b5f6295d7fd24372564e2dc5acb1ca8c6c042bad573e6cfa45ff5d6d6101d911a3db729460c4a336f31dcaff5704f2079b177de6f39decb32d1d137364ead0f431194d9e498c462e553ad965b08ddaadbb3b613f9ded757015fbbe7ab31967b4332cad28efcf25b3bc642e170477ab5df51e0c56862ae06e8a58a294739e4f4a4dc9b327577d86de63575a77d5744789644c2ab8d23729f8c2ae722b8fe7e54ed6587f947f3980a49e6e622bb29245214cd9f892dcc945a653930d0e61b83cd6291bab96ddf48d17982261a7ff28e42b908a525842902898ae0d6a92a36e864ae522a8f14ebba9de46812af2bad236ade1cc2d4b2614bfe3f2ebbf8593f12ebff3435153ff0f3babaca4777adbb2c051a0efc473ba14a54d32c173ba4f6444c7fa949077a901c4e59b09ad7d4c624d27be7992453c91fd85bc3d3515c7613)))))
(br 98
(br 143
(pk 8 25 0x22bddaea476751ed70bb06ba335fb6a572bfea1b6ecf1fa322ff462eb4a96f2b4cf69d3dd32e3996cc321e75e44d72cb24a86db8673d8eae698cc6a937d95fe4ffbbc1338f086a1b6db4d6babf63ad7a9667b226d7fc3dd6edaf447a4611f1010c8a9a723667508f5523b985d44b54763f33132277444d5c832cfa977fe0feea9d46a2bbe26395d99c7e9afbe476ea41f9b5f080f3fcacb3bd4202a1b0b3c36e265387dca77b0b6ad4a77a9550c046b5732390fc93b70f4ce383f0dc8a0ca70d918d3a731552157ce476714b20cb51e304b4b920ccc170d927db7113a9fec7acbe087a3e931c2358540dd0cade7e4911b883ed75d284ac90474ea122dd6a8799ca76b1f9131ad5c137efb7fc65d46b5b17eaf661f4462e022bebcd)
(br 94
(pk 7 23 0xcaa70d7b5552221b45e994e65b29cc925b8a435b413570d85783da8a72db5bb224812d583a1dd134d3a2aa4bba1b77d661925d388d13498d7a865b814caae35be99552c4b9515e9d72b52d87f42775df75119a6fe77bde5d02bf870a7875750d667fcf)
(br 115
(br 177
(pk 5 11 0xfa245a872bc439ab7ae494574d173aad8ae2a6d1b)
(br 96
(pk 6 16 0x2fe99ef9f32ba8df398a45985af1c5da351157e45d394f9f99ef9f5e5b513faad3edb997d68e4877a5b36faf29d1653e98dff7c997c4c2fa6570472ad)
(pk 9 29 0x438db04729f8bfdc51e099f69a1b51d3841ae47a0e0c6d5f27f0fc7d60a685c93b64d6b9c450f6d8fe36bbd39d76837f6c23319221ea5952d074d48b6eab6e0263c22f95385d076cb6daa51294fb61b43b08ce2d5f26d8f4ab961a1bfe7d849d95c35bc6f95257fe8677dbff546b7ea656485a35b92e52a3f1e1ae8a2c9a51ca2183fcbe09c3437c62b9b9de0a0e291cdd4938788a223076e912e5f6838a44b4a9ab5a707ee98ce1dc348b1a90d0b87a9c8715087f25cb2a6e79d70ab98336d9e9175a7f08887a9326a8cd856a0fa19b735284b4e33b6fc4caa0912e0e9c39dabfe4651a86ff916570ce391f57e950887730b92c6a2d07a6be4c95143cad48c9652a913afee725454ca849fd0af55f63388b3988d0d2a5f2cb4ab5fe1eeb5846c43fd809fded7456d8cc52c2cc4c6f3a2abbad5f9ff42645aa4e088b6d1495e1fd2d5dc6adb3586c1bfb61a71e70d4791d92708a876a369cc3667d1db0afd54aa942f0712ab56dd969ad6ec8ae327ec8bd065f5ede7b44ffb34fe3921a098af6a3d0673d0b8feab95eb9870fe919f3c4d85b2a75b)))
(pk 9 26 0x33e45a2724e10ceaca55498cccaedf26544daf4457cd3fad41b291efb0782b8f7d996539a547a21d3995b4ef14a6b0a8e6ab991c8b5b4367796c5210d433987342bb6dc79c647245bd29ca745bf8f4476529adb925836798aeab9a9ff9546602660bda93fe5744d6a3f944c8676d38c528b7bbecb6d50d52ea10fec191716b836f798b421b6ebb75292ff0a71eb35523b2db6a456af9245e73219a94a9dea1afdb75d8a3a77fe266d614d249136dddf5abab2d9e46616d856f952617599523f4b67a5572330d995ec89d4431d55323df1ad65a732fdb5ccf14bf8f0523d72aa91b507a691847b5283233b5de94e7d60c49ffb099ea48ed9e3d2935f6e19ebff2e52c7b7e7f29cfe49c45248455244d7ea1b5d72c2cf358d8cca7b31fbbe29faa52daac38daf50e295daff8875e3ed381))))
(br 119
(pk 9 29 0x14c4d7f37a5dd1db6e23b295088de4b132495f83fd8b7b2b8d9966170ec17435d6476db9def9dc941d834d259bd765736c39d652b32488de48a0e78aea85b7755f8c9fd6644d4f8d832173fab8e2f2f95dbd4ac3cdea8b6e23bcaf2eabf3f924664c286eaafcc8b7249588d7e9a493f8cd5157777f410b59c4e2f4eff333c6c8992542714adef22cabea37ada4c7a460f3b7e5266bd72a21b25a35f60ecb6cf02bab888c5c79b30d635ddb1320bbf9cc22f8be562571c9debfa49196dc19570bf52ead86c7138d197549ae4ef67b6e5b298956aa49eb5facc467fa90c85c64bcb3383363d4337f4321d86dd6bfa717362cf3d1e1fc7f43bec96297cb1d84316b3e95a76f0763b9af7bc220b517587afcf5c4321495d0eeacf4ad3844d782d45d61ebf3d711737)
(br 90
(br 143
(pk 8 33 0x4ed42e77c44daebd836d94744ef50d22a16b91656bad24aadd4ae3f0577ad91abad3243388ddfabbb2eeccb5c735ca19f5d69de6b811c8d4c963be5f632a111aee5036f64c67aba263e78bc449bd512ecd24acd5657bf0456a09b28fc7b769359ad8a24ada6932bbd7d9deefb3c647e677763dcad72eeac57569245b2ed5d2a35b30def5b52644c8fcc1fd9d482efbec15a8e675a42bf2db6e952b92b58ae9fbe4ba46db28992ea262bd487f9e2505248f369f34422717a3f37)
(br 133
(pk 6 21 0x23548574726de698a1fa5b643f171e326cc991331c6526ae55dac1ad417e22d43c835fdd098ae04ef)
(pk 9 34 0xe7943332fb0c94b6e65ea491e4ad52156eb53f0dbe59e291e7a77a0f56516b0cca83d92da16d983fec95a54d07a5b06e287012d83f09226a9198676995a32ebab38abacc96db817323cb66e099c5a78e15c3c96eb639bdf83c6ebf75826f9a107aa48c0ce227a08ac1c3b240a793ad2315d6244c4622cab644ac38dd99c898cd467904c57745f94aca3d47ab649027422be78c9db816f0e22d36796db704f1c7dbd2ba0eb9012de50846aab6163b3b0b808b594f2b914855d16d4b50ce796392d729567aac57c196c1321c8a699bb6ed9a1883d52da545b37a9154577b0e37b4e88ae33a84f38134ac333abbdf912b027cad55687172d91350c6fd62a92d0749c66a16104d6a49bf1e85c52d975192496aaea96dae47a96fb3ecb71bafc782d446c9612d733baa8bd67b2ed58bec8b314ca898b509e3907a95fcd03ca7caac1611f68c2394b92bd480a8637328856cfc377ca863f511f3574c6ac186d7e0985a355163b0e7e5e87ad37c95d73a6708433e7cf96b73e685527c9bb3c7ebff303bbd09ec887aa7960d5a1681e3740053f5aa51e236124a1d833d6dabbb)))
(br 123
(pk 8 32 0x7929fab0bbbaf755f95ecec364b438e46b4e02ed54ab8236f46ad1fc898bfc7d0dba96e0bac815b76ce79590df47e762e4878bf2db79859e2925029e6c5d67176e7f6b8b5bc61ab311ce19ea0c5d14dcd7eae34db73fba9b9a545ade382ab3e7127951afd6620b171e516175e48b193f843e2f11e43b3f077122fff797e79111869c959eefb6e6bed08bac3c61af78e73cd0855f1797a32439750ce8d1ed13ae1ba5d291d7c39de54a2c8dc1814c188bde56956aeefa54795b6dd9e0b88d60dd60cc8afb315c66857e1ea1fc9f28dc7)
(br 87
(pk 9 35 0x149fd267a7307f7595e463bd33245631a0cd92b1489fcb1053d5e49da5ae7226ef94eb18d2e9bc8994fd4b18dceca62259aefe8398a54e6a8d05c8a047fb31eb292cb58d2e9faec29253214bf92614a35e5227f1759a4f8f41902b9d9f51bcd073f544924a2d3bddf75b29e8f5f2bb194b6f1ec6accfe8ecda02e492afe8fd437994be7086b9c96476db853d4662d5dbacb762791d56c95d67525bc927c5b25d39fcf4e3f374bbc72e92645ee61d5bd7576f91abade492873f8cac6ac0bdd9a14693eabb12b2e49e5f3bcd9d9742f946f43b3e9af3256dc524ac0ab12d7bdc41329fe4bb424963aec11d9edd63be5df1aa9de7ad6658bffd879e2f7b1df2ab77d763cc69fc643b045fcbd0b8a8df7e0d71a6f0b9f8d692bfa9a87017cb1d425b5f9e9ff5c2e6ee5ce7d42955d489fdd5f25c8bb3b7992c6f3516d8924169a295a96d7e0edd6ca7a3c10fc551bedbcc17fd04c720cc65b5bd9f25050cf0d53ef910a0e53f56eb4d05916ca75d083b3af89f2f6eb1d76493fafc3c790f5dc8d5)
(br 83
(pk 6 26 0x11adee29fa1d22296dc6f5d45844ba131c815d6655b7bde562bf122f37658bf829bb71231177f58e1ef919)
(br 75
(pk 9 29 0x1157554a2fb1276b65726b2bc792d0aa5ad479cf03c8ab95d9983ca5ae584d619c661f7425f549949b5773d274a5b17762fb0f493d63f5a9fc642e04f8b06bf2dafe844258fa1ad57908b08ce3450c4cfba7027221f74bb0b9e4a4ee61d4a59e94f46f1ebe4ad11b2b8afc64feb94b0fba8ec8387731753e495fd1943afcfe910f9a0f2523e8545acf714a148bb1cb6cabfb3079e894797a915f87b3c529625d50c958bad7f7452718755aafd9f2eb7953e19c9245b1cfe32bf1f81b25bc8bb0611488626b95387dd5d8a48a0462f7668b11f6625dfd2988797a5b114d623325d436c71ea48f94a4763922c0a23712d91358dd59845aedc40af7ad5661779588f2459e702ba2bdee217289d9d855189f88cbb4932ddab0954fdf7d88a64ba86d347a923e46dc4b644c2ab1bab31764585de562b559976ca7e7cdd119ef49ab29896264b11e1cdfd5fc6896e2c746b4c131c95a5d1102bde9111924e27ea7cebbb5fd5f9fc3c3b)
(pk 8 28 0xb5c1dd4d598eb768660c152275ab2b55576a17bdb718321a6535b77bc78ad5da4d0ee2b6e11f30a7338bb6a0a5bd1bd40af79f8a277bde45a84469a873991b4eb6099d53556b3469834d1e0969fac383e8555e643adb33fc977d65da680bf8221f9fc7bade72edfb1ec475717cc6a6815830ceaa87016dcb61d5963535b72d4e45beb422f47a24ad12810965b46bd17588cbf275e1316dc7062b68605ba53ae8efe3422ed0d24f377e4446046f5b75a8fc0433ddeb14ee204e8de8132348b291bdf551d6135b59a871c6396bf26b77452b433b06b1bacf2aca566db97684a7a188cb54977cebef0291646adb241e9df95d6347aca3575aa350c880a6925b763a1dd623bb79)))))))))
(br 134
(br 155
(pk 0 0 0x0)
(br 156
(pk 7 28 0x97aa850bcb5d8fc3f62b0cb57f23a9c2e1f9b86f9b4b2ec1756553926cf73ccf63a6db48e665fd9954967bae61bab1db770d2e85e503f0bbb9f11a1637c21fa357ea725c989b3fdd279fabb23a4d959e4bd392d2334ba6f27ddcc730d1efadb2f97552c748a9c6e953148ebbafa7f4d2ee7b286e974b33c5cda9aaa136153eeba5d42e470b35)
(br 182
(pk 8 31 0x1850e2d3f5c432973f42e6e55c36d8e59f565b25b1c33d28940ba55635555f8378edba3aed0e937f7cb28c3eb9130e6a6c37a725c87aa5b0592ec32dda8dc3204970edb61be4b4b8cf2d85b60bda12f2de67e9a65df9faa73f994de5b173aaa419ca3dfedb906e1a4a612d12cd1e7b93f65c06c29d160eca126b2d70c4b33106c3199fd0e4a05b64a80acb54ab86d8619d2e08c62131628c78709afc08cabf809b7814e4db34c757fb6df354db555b9bba65895aa4a211ccd6338712e59b3cf2cfd2761254e7ddc10137d8416db4dba9d1b918eb896b6bb62767bd0a74a0466bf55ba8f4d4cbdb4d0362d2bb2bd2daed4e9600a6e58588b559bcb6bf1980ba4366b7cb8a5dd46e32916d8d5b7638e51cabd78d)
(pk 8 29 0x4b015f412325f3f85cddae9d748675fda4f75a9c9da5496be8cd93ee96f06de6be99f229bef78b9de619d23aedaf2e4db5998cd6be873e92bcbb2d9eeb9d7a9d771ae5497dfe6b99ae53a7f0584b3fa8d75dd2257972590b9f6625e51436f74eda4c022339e4af0cedd9fcb50aedbc16bb976546feb25ce6a73f92d9445fb10ee9114df026573c975e88a9d37cbb2e089fbac8b2f95f967daad424ad6a913f8dc7e7a3337c24b69dea47196f04feea3374832bd2d76b36f27d52e8482e68910b04d5afc2e26c054e5b05b7a5425b7757d59b5cd64b4d8d))))
(br 182
(br 98
(br 115
(br 225
(pk 8 25 0x95b22512893734e9aa25f8d83e14b65153bd2a4950625e2964d7f26bf44b359994e7e85c6a61b78129c36538161db083a21e4b2bcd6714a8388c6292cdaa25847639bcc0582c1d3986c1d51292c66cb6dd578985bca45b3d2aa316e85667017cc5b9a3ceb4308beaae552519a681f54b657ca5cd380b099634f9d63c33261aabf9f954578e63e86dff4b10ae61c2bc5b0f54ab442f2a911acb822b735a468b8437a54b1e7cc643bf44b14ce3d330788e690ec26b19811fce6c3006573c2579ee44b1a4dd997)
(br 69
(pk 8 27 0x26235bf48882755ff091084ac3ad7cdac6b7c25fe7cb6557a4b8266b248f127e9c21ca758d5c9576c97c32ac1c35d90ab2f4446c217655cb6d0761a34082e8779aa9f46b748884c54b81b6f952bd9e399ad2aa1e0e176146ae529d495b66b16e1c72e26c7712488c57976785ccc4bc39445a39ae492325b227250f05a837a3ce7d2ff3e3aa5a73a55492af3cf6487e2c33ae7973972cf3996d5586839ad5ca2258724e528eda587a3cc202e90975cf6d8c5ca514a7556497230b5d2a2025b65091712a5cd)
(br 212
(pk 8 33 0x378947e0555c4a3fa6be5d43663870a6771315527cad8c51f541f95721fe1e0e1affd1a7fcfa7aeacb24b295edaca310573ef3994f3a1acce571fd3a727c8739895aca93f090f24c4cb90da5d82ea235ce42ca8542498ccfe63a71e767c579fd0fdbc5a25151244b5e2553f11ac2d7a1b1f42a12549fb883798d99c49578396d2c952b9fd435ab8bfe4ec663983643bc15dc5a3e9acbb6f9e652a9fa311fd0ce571996cfd4be19c95aa14fd5cba4b6a72e7cf64aa4ad92da14099f073cfa4573a5c05295e7e9bc5a2e4b80b295d95ae716d3b7985d7283849ac958784a73f4ae174b931984050b9e1ccfd1e42bd0e7948500cbb5a589a5fe4133d3a5cd)
(br 56
(pk 9 25 0x6ba2da32da918e99ada3561a8ac69551b6c4adef325d3945356344ceb789e72e54a88d792fc97ce4be14d09a70344909b886a6b096caaf9a68a2e52d0a39ad4c92db092aa873ca6519c6602a1c39461999f0a9a1e4b6de884f99f8e493ceae013cd3496094ad9a77129d530e469d6a5b6ea1a4887a92dd50e63fa51e6ff3f5365cb102a8c15aadeb13011d6b050fc91ac963f38434d16d2c41d195496227358e6356b771a237fa1e8a2c6f13e79cdba4ab839f986ff37e8d426f731b79e4a5779a9f54a86dbb09fc54d8f29f860abd959b795f3b6460b0c05946b23315898262613effae26cac0b44cad684a87966630f6792ab524b6e4bf5a46ca57f8920d29f68fe832631167e248ff8992b533985d78decb96575644da2c312826cf9ac8375a83b0d3572967e937644b25ca6ce117)
(pk 8 26 0x6ea7cd44fe476cce64aa473a71cb28ccb91cd2d350adb12b318e691aa1cd246b72ca297553fa687e94792e956bfd5599c0896872565c73249fa910f4d6d87fca705e804cb450eb6798ff52eaa275f96dcb67c82f10d7f250d1e70e4933e8bad6672d84ffce967c21a21e2bd2d9e5ca529e348d06e1c8ee5c5cbe7a3b6118b80764dbc2438de10dd68a342487cfb09fdb68b30cb697679e7616cb6d1a25d38795cfca2c2476a7119925b0f7fc24d6b967db6e91066b8d06265b35b1d2354d41d3565d9f1f598dbccf488f6125929560e4761fdc92f4e5ce1986b625c6897b3e651750ba5c7d41c0424476854a4b9a0272e01cf28edb647b9f1bea92e9667c1a5512c33b6f45855c514b551ac07a475f9e19d0711b2bff0e55327e5c464b9a9a2f45)))))
(br 143
(pk 8 39 0x166324da60f2e18d572b30ced16d4a74f52c1a2bad713462238a8e4dbff1f599c4b2b4e24cc84b66720dff5296de62273f4a9131c8979e8c56a3512c28f2ce861fe5b6e67918899e8b47ea1b6e924a926fc0c31e9693598facb4a657eff96dc4237aa18d8960cd11ee3d40ce7c95d147277b5def50dd52c6ad608c657ea3525b1f46664a869575c707f9497087e5b6dd864592465263341c086a4a3dda83afdd46602d90795de6d75fbaa5b1c5aa1cb8034e612323b5d436ddd492ffdd9d47316d276c957c844ae3de0fbdf4b4a850fe55d46ad90cf6c79de390ff6e190fa7a7eeb5b46acf3bd2a7eb6404af94eabba196c74998faca026f41efc4b9a2bda813c76191)
(br 133
(pk 7 26 0x3a9df473f42acc7f595aa9132b9fa04ac185667475ca7688d5b211d2c9873db0fc952734470d9c88e30dad5cbe466574acb1ce51172e304a99d11686b44e13ef9de8171fba4fd7bdad6795335b2db2a4956795a54471b2a65cc3111169af49a6a571f3e50e70a3528edbdec365d53203b1e7ca609f913333eda31ea3d6ac761)
(pk 9 42 0x23b0d2d6adb36e6b6b8a0e5124cfd669a7e9fc137c815188fa126bcae2645b3ee38664bc160c7212d9f8670d9a3051335889a6d9987d6ad4ea4bb26cc28d4a3b609fda5167b799a70670c73656395b13526cc752cf490963f1a8f6da6d0cea040d8f0c92ba280b922dea49972892986a754cd712b809ac965b950970f09864a7eb6b8aa492029a973333c33343ea484466460f61dd92fb707e5864922dbf0b4661c458e6337aaa3d678f64d86c2b315d859e64ba4bbd13665d352674c1c3c1f5475ff3896ca1eeb219c7d3bdb2934aa260f5b07e19928a686d63679dee29741d850edac516e861f4f6fcda87bb24ca2cf35a5afcdef048e875da5dc557a9f3a1f5ccbb721d34eb73de608744a38635e5a59e51cc8753f528d57f19f52db8c8f7b2bd872391ffc3225ba9fd99c22c2972db6e6b550111b5d4365c3c7))))
(br 90
(br 115
(pk 8 30 0x128f4c2de60d8844f52373d61848f66ab96c04c3ca378b85797cf25f64abb608b142b88aa594c91ba68cd2ecf4b32257d47a08daaa52e4635acacf5a8f044474607a696d9e876d957066b5b275570108b6f9421ae0a5cfc5a96b54961eb19930446257d68672b6e015b51a48b55728d830da56a78873378f7cc2287650bb6dd2cf549242632abad43385df3a5db2024188c09bd6d9ad2a7a46e5b02a860b61aac7fd66cb6d550a7a248f198eaf451b994cd36fc2bcbad5f3a8aac515abacd50b9ad01258672bcab352d42fc536cd3211392b4b92f0edb75a5785db7e8a2da8fac3d60a6df885b56dd457e9713e0bf106ea2659e1f431820a1c879eb8e50f496c171650e42c04b5db50c43f9)
(pk 8 29 0x14332d9e7afcd6f9198d618151b4598d7ee95ce6f3256a37e198a211c8cbe52a46eca148d3530c8cc3cf2376eaca95b6392ecf3deb0f706051971372449582c159c8844ae46b14fc93f91e9924d06b91087f431ab6c3385329ad2dac489aa422ea39196d95ea8163de8a391b26bab0cc9226bf16826117ccb89457bb6d9069d6568d197bd2a11244d6df9732e5b0c996445af4324abbeb44d92b8e4d69768beb010a53d2bd549b4ce7ef92aa4ccb6c3fd91cd5995b6d9469ad20d2a5b5f8e5b73d713b512828d6be4dcef9ea1556f96d8ddef7554ad73c463c2549aa893ca2deac7d1e2ad1a931e473f6786d2eb1b060f232adb776da025b63a4956371987))
(br 105
(pk 0 0 0x0)
(br 82
(br 218
(pk 8 31 0x91073fadc25fbc5d2a64814a185bb66444417573219db8f0c85c7e4b7f2143e9caa53a5b3ffe6dd9f6a55aa4ed99de0aad2a0b3f4ae7e1f9a94e921cf6db2c21fcd3f864f06affc8ddb87f9f94aa332affd767f0da9d856caa331ab99bf154947a0edb19ad42e5b6d6ca9d85b74d079b6aa4524ffdfe5620f1a04234fc93232e1573185ccafc0a5b7827eb6b0dd143352ffb0b6ecce0297f904a669f1ca767b6b20ed56aac29715b525b058e5e0b6ebf6c9fdff63f52fccc62bd5bbe3d85b71cb6a9c2e0261bf9b75b7563a5c1967db68a592a9425b6d431cf441602aa4ac2976d7563b6ff23fe671fc44dcb5679190acf1baa873ca2387)
(br 194
(pk 8 27 0x51ffa6b680928cd951ab5752e74b374a98a783d5b257614d0101a4bca65dab519b3f9e1fdf8ebdac4b5b0e1a94ae9d2da546eeab90da5afc16c2199701a7186969a359135cfec3ab04b1b4e336bb6e61bfbff2637b071ad719a866c9905b1a7308ad52abf3f4427e7bf3dff12a659f5649b6eb619353be6e25b2bf8bf48f7d72ff8b56aeb2e390ccd1e258665e1c75a6b5ebd52f04fd2db319910aad6a0b6dd26c202335fa6baa1dc7e4c323)
(pk 9 26 0x8d55a5cab2ad2d3a448dbf1569112a952cfc6a659aff96df2a2cf1e489ff07b5a4b94ef5587eaef9714bad57f54ff9ff576dd2aaa48adbe5c7ad2a47e3069f695556a75fafeb6ec24acf4b8e5ff71ea5399f2f0e25a5d55b5b775370c8df1c0f53e51ba5db754b1dfe15552aca53baf1ab6c044c66e97093fff0466b52556a355fbff564a1a92cfd2d8b5b60b5fc6895ffc224a5f6e25064dc96885b37aa027f1ff6c97db955247f4be13f255ae6b255a96c66aa3f1680873570e6da34377f6ddffea08a3472654b07f50fe55b449976dcb61fdf9d6d4ae02c32225d833f439822d117ff55b68ca7f4e49250cdaaa466913acf5cf0783f3d94330e911cedbb092ba80fcb786f492db8b6a557effa1c8c4b08d4b0fa708b5d2a32168c9b8946e9742b65275630557227e0fcf805278433b707cd717bd8e0da5db2798cd3bde458cd56db0fcf0da6595352eea099ad55b737f9ffc46f9c3)))
(pk 9 27 0x10e5d9fc4b373f60c3c8b35db3560c17136f2d5fc215753e7e0de7e7eac4dd427e884353ed5bf259f6125ba43918afef0fe68e59e5f87ae8fd45345b95e570952d9f4b95912d761c4675a2d915e6fce350ae6a2bd53fa1c923912ebafc4607ae9527e19d5c4ace457cace2b2593afc46494b2150fff215af84bb6a37c3fa95450e5dcd439b56b83f3c6dc786e14eb1a24813ae1110223f6c4596c8d57129b857a287256b70fb2ec22d8108d773536ed4a351ffd3b788d4a4391b3d4e55377bdff61945755cc92561b276f059ea75f99f371c9fdbd76ffbde234b6ca6f24c90eaa37982a32592b5d22dba9f55ba9fb3c72146a86767856e0d0e79dd52eeb29642abdb710e96cf0f4a5592b6f766633712eb86f85bc4b2315e2bb3ebaa7cba0a5b4b5a88d76c3a73267cd17e4726d9f3124bb236784c5753b3c86993be88dc0ab524ffe5b5f99f0ed74a9867267bff84916dedc67ba28092864723dbd2b745daaf041da8c27d0e9553b3d7f5603d2d6a9753b6e125784fb086ff14d5e09fad721a6473954e527e610d35d7f2c7b1)))))
(br 190
(br 156
(pk 8 30 0x134da953d35431fa3cb639c379a8cfe41d9bee928dfb1c9ada47544fc304eeaec5dae9ed5119b70d7f56511abf8925fdd6d3d5ac8956cccb9e5d8d234854f1067edba74853359974c59a25ead71e91b1cb57f5d9b7ac3fc3678133cabaac3470da9e5754c6b3cdeb33fa861f4e2a9bd3c7f876dcf59e6e00a45eb0ca79adba1dd59e55c7792a88cc513e1d9ebf0f753f97f77fe17)
(br 164
(pk 9 37 0x59e5afe8e6cac13e94fd6d32e4cb6d13a9c3630d7987e4a9a6b156a767baa55294f349ad646fde5236fc1b559482ecfff93644a1da1f42ef9f3e6bfbd1c71251709934e2eb86e9498da270dbc8bf9aac82ecfe49d461e5cf1196d26cfafc1f22daeb7dbfe2933deae9674e714dc361eeb83437629c56ba45a270d81ad69e59e101ad70a727cae9a9d469a8fd32f5d9e65bd61268e6fb11c981e6bc9157aed614a75077daeb0b149314a6aea52553e955fe550a75072796c7d11586c29a9114bacfeffae87e6acf35895eb1c72bbb927ef984625cf6ba4d6662ed3ccc74f37128a57492a311cfc4b6627e112c989e3655baef4e15cf40b95c541dc96131552490dbecb6c753ae88cd7931abac52559bbc89095aee9076bbb923ba8610c3fc31a86d9588c78a492c2da5b08ffee214bc9ebacfe1ab5db586ff95eacabb3bb04974a7cf4f20fc9749c9da1b1b83eec4f6b03439335ad8a4b7d)
(br 180
(br 161
(pk 8 26 0x6a677576dfe57b2b67dc3436ff98a8d359fd864ab33f4421a8cdbfc924a1ee58d8de93e65f49fc25471a9f6663c35e6f9e2398bff0cf0c094affae9e9d20668948792d707acc0d1084894cfe70dc0c9ba44cdb7052ac77d9fc6fbada210df2535661affc06f48bb034f574792b5ecaea835249fcdec518bb59ed761b2b59aaf98efdd9164943b0c6ebae29167b1eee1f9af7db3daf9386e329fa6879ca1139d9ee2639c97abff9ba877587e5fcd9133df74e2567d8eda1fe5471958ff6628f40a6b5e34038616f2b3cf5661fff4f)
(pk 9 27 0x32c871af6f04235e93f22c9c7993f986e35edef265e4f9945a3fbc91bc8e75e8764ec9f64d5108f63aee6cad74455dc5d1ed74f599c949e5a7421ae4d65272597b4276dedb82cadad7193ff3cc8a9d1bc846ea75c843359a842d79a1c9ab7fd750e2961a69e5af5dd4fd22e9c92390d56bb6acc06e19c9d86842f20f3b99f3b5e2789f51956ee10b79766a50a5aec507acc9634ca7eb0dbd775495297524e65ad64bb22724dc37474eba47272d0e91653559a346591d944b62665a7665c9f2d6486926aba46a3ce4969acc4f93a69986f4399bd7afc8e373fa74366bc2ff3553a8d1a9ae96b98a04caf92cd22bf0107d3929fdff7ca38cd771732bcd8e495d9fdff7486f4f1adc5eeec9c8e555dc5ad70763f1aaec9e3ce96baede6e1a4ecd66f252e5ae6a128c9faf95dbcc7c9a69d2922eedef6340b51cd7cacf8bae924f25d2d65bd8ed1392776120bddd4f82ecb64fe74614c598d72b335a1ccc2ac7a3be49eca355d9e59649d358bf6cf))
(pk 8 34 0x127368de7e4f4ed55083e44bac23f372a899c98c8348bc110998e96f079cdbfd98cebd8e91b532d569d07daba5846793e3d6d2327446bf3fb2a561c1fae21c8c8fff32f89c91695d3a4e9b8106e346bcaa47347adb9d9425d14a78fc1d8dc3d77a71e642c513dad7d1b1fafdc3593ececc5616bae5d622b1cfffdaecff87d5b89b5ac4f9d07c89f74e5d322eed35f1a5dbe91a041e0f2be5b89b8951b9fa39f623652a9cc42be955ae1c65ff8ddfc6587b1cdd949e09ee3955ee88d3a6646aa89e875dffb2e6c286d4f7aa71339fdb7238fdd2874d315ae539480c99b5743dc4ff9e0117))))
(br 212
(pk 8 25 0xb3e23227c5af9c13e2ff3b991c2390d9f0b7dfe28c5fe3b96ecfb3c796c0f68c8c4f8fc485b91c7733bb12f83b4866e61dc3b9a3bce23ffa3f48b3e954d7fd1696e468c89473016197fbe716a39e4f47fd1d3d74219948f13859f14db3c8e33167c9e62b5c0d90d89c2611c730d8dd77e71684304c6e65f238c92b131bcecec73328110636239689f16e168349b21e58c3ae14cd6781a748be2925d7473eee877609966425770fd364c471ae6522bacfb98e275dc5abe97f9ff5774de3b677e67ce3d1a028e7f0767aba2d63b08621a3bb139b992b3c9e75f83bffab117f56e7ce712f89f3045af3cec2dc2ff474f1e76270988cc3417f89827e7917cee098f3a397713e35bac4bea3ffd0ee77e4d6488cf31f84b3c1d9e68c14814d25f3d524ab10f2a6cc473f17779c4f219cfb2f9378ccdf)
(br 164
(br 220
(pk 7 25 0x23aac79ac1a4f716571a67ffcf5f7ee4967524da72af696ccfc7619a2a535a6aa5c92932bff9f35de9ebc0d086cf8d93708d774c26e6799e0d11aebd7b3e0b6eb0dae3f71118c83ffef5e919a3da7971cc79e7a5cf33255948d79f5d01af414d98d8526ececd57d2e81a27c6b92b365afcbb2e2f9b81)
(pk 9 25 0xd713e2db3f34a675f5077db6b3e9332b0cd2d97d021e8e068137a29c7bfe7ad775aac46d6375d1af192fb3e6b72498d7717f81a2308d61abe84309a2d9995b5e2ff0864c6be9e8fa375dc4f87d7eb7f94806b0a392d669a375d086959d87cecaf78146e0227ce589c7cfff4390147034cff33d0e70ae993e7586b89833340421bf4339d847a16dc6e10dd6ba7a773c865398f6b84f961acec0d5f9e99f5610cfec219375d4d9fa7e33b3f4f24447cf5d16e6b84c0d758219f8dc3fabcb1ea845394bec0d25474e8dc25473f3f4397bd9609a75c4de4839fa74b31b0c6aa79a9d0346e7f79a789baecfdf8c54eae8a59f7ce39927d86c2bb97f8436bc790f26ee93c4af2d524723121dccb26353aee27c133f9857dc4c218941a1f9487b961b2d82ff3f54a4c4aacfe10df3b8992ec2be06a9daf029349b745fe396ff7cebbb3c218a5ef0ee7e0696c5f39e8c39cb5cb230a32313eff9fd222ff1dcdff45b95cf38432f81b3621acb077cb67ad5c4c5fe5b83b1868fcc87a65cd53aeeb56799684087746a13ebb8bfe6d5607afaaca4260860d269eb5cd64c612b55dc95a9d9d8bfd89ecc40a28c49f8cf9e3b))
(br 177
(pk 6 26 0x13b77a53b6d48b795e712d33f27d7d0f73871b0dfde37c93eb9a8e488a6b9d92a51cf3f58a511fb79ab88cafd729d3f4af23be5aea7c191b663911cbb2848a58495866bcd)
(br 176
(br 159
(pk 8 27 0x1fee93522ba6fb5d9f782779af6aefbfe86ceb628c919a5976ac1be27f26d068f559deefa454eeb67d8ed630d815ef3157ee2b1259fd42069ce3f066eaab0cfe54ee1a629fe8a74af0dba5b5aeced66de0f46a9dff753fa44961b473e477b6ba47fb36f32d1def1ff5fd70df7566ebc5aebd5956d7571bf3b25574e75392a211cd74bb425d53dce7549ca9cc6cb7599275334b8729c7f373899bc36db9fd36e8fe3c1f221fbe6acba9e43be426eb0df569b48bd1bcbbc4dd63f59a433bc09bfaac43079ea9d423f758b5520993db73b94e7f04d7788e7cf1766cfe5f7bccfbd017fef5e04dbd349b470f751923)
(pk 9 35 0x9b0799bbff6e1ae26286d367a7f2dbfea70fb1f377237a4eb5a2cec1af1ff7d236e3c9ebab94896dc46f1a216d06e523ea353ae919b6eb996148f27b86a456b666f8f6683c5246378455d379271311ecec463e885b4b66fb5dc343367946b70d6e6eab573fafcb67aa73ee6cfb5dca288dc7b6e7d6a3d9a21509be7e5997cb69b5fbad94b3ffa5446e1ad74d8767afa6b3bed71f4decfbcc27d7eeb0f0dde99f94f3b3386dd0e6af21de44633deaeae48a1967a1c23ba1cde4327e7f498d9265a5f0739fdf4f043ff3e2799fc6e62ae9e794365f16a78df9120c9b1f2dfbad63bca72ea78a5d2cf48a344b891c8316d8a3d1f34911e8365b91d626a626b4181a7fce759b7f9bfc78fe339dfca01b374e2f9d4bf3666218a6e27c161ab590354eb31692b086de9e27437bfd9f6b99ede10c938f219c5ba466c73890e77fd6597d5f48ae8cc421f108574831066e5dcf329ce5d1e191b9e843dfee25d91f9245ff9301b39eff0ce4f0b753898b2c95bd0347b26487c52239e368a583d4b1faea3688fa49892fb725de924e9cd64ed999faeda8715))
(br 180
(br 167
(pk 9 29 0x51ac6f54ecf19ef4fc5287256f783b2d28fe721f5c0a0d81b257749dbd3bfd4ef6b823ff0f057ac1b8d26d661eeb02b2f3c0d92dd75bfe058709b1bba61a2a4b61eff8d991eaec88af8646bfe052d878c33f2f9cefb438cb5f2845bab98a863b8fc9e579295c0d4e96eb32d641b4398a49c9daccb43d8616f969c32051b9fd0e974c6de53962217f116a1aeb279b31596778970cf9f29ffd71e4dc5d19115f899cc9751bb5d8662accb7073e1a0abd1bab977ac1b873e791122ee4e62a1fa46b0b5ef135c7abe3d9eb19de4c610c83658a45312dafc7bff711de22cc9b93ceb374c517f5c6ca7e917f77ac538d98a216b96c9d9775afc1b7a5d130e3d31644d7ca759987b2275dd3ae52e8965b5cc51535efbf20c38d1e6b716b89d7f7cbea34a8b6ef19a6c41df93d432fc37ff079d79ee6e2bf50c93b31bfea34a836efa72b9dfea9a26e9e1c327bdae57b3ee1a5acbccd6e608cd524f16bab8f7f3cbf1fe591a37e1986339effbec2d8719e50661bf0f86acf29d2c59147)
(pk 9 24 0x61a1c7f75114beb9cc5758965d4ec37fc4a4d12128967d722d8d17c8e4ad7e4f5ab2fe412523c1d6e4a4c6bb8f33933d7dd1b9bcab25c6650dd57daf96ff86f89d364f3f9ff3febe4f5fca9c597d632dbdaedba3175a4f23a6e34bf43d387a9b325ff756f197108bf2255711a37969b742917d2e945ffff49f24beb9d796c5174f4fdc536e97c9761cd732cfbaf0f4661bab1ee63314b1bbafc33964f1effd365591c9e39c21ba899c5b1a12bd2bc5a7f748ae669b7419aba70d7b5c45314cc596f9a2b31a34677214affac78b48ab9cd797d964743899c5317fd7249d35849ac532ecdc4b3d72ea57ce5fb066e7314cfa515fad867f438a5ff234973ddfe22c5a9d2565b56e323cbbd2748289db145f65eb8ba3fccb9cba052779624472f8ff13fd82f993a38b47b2c472537899d96a7ec972dcbae9109291586156bc335b1ae8e6b8971371d2d5b8b7fb25627713142ac3a70694ec3cf))
(pk 0 0 0x0))))))))))))
(br 117
(br 121
(br 202
(br 58
(pk 8 34 0x2882771aa67ebb8b4d6870192446e93694a7574422916916daa2f305814188f852ad16594f50a5152a4911aca0b51028fbc8263beec95232351d3a1fe1fb14e5c1f64e6f945165864711aed0a9d0946d9856611508d32a64bed0b28b3d9b5e9add251576230b70b3e0b2ee1a1c2abbacf4cbac3ee07fb975ee3e7a6f8b22d42a742a5365052668856795d9770ca33f0491b4cd300c7deebab3a86cb845143ef7b307e3e2cbdd3ad337cf2c1a43513d37db)
(br 118
(pk 4 10 0x146db0faccef07ca4498d4a879a78603)
(br 66
(pk 8 31 0x177a22ef907374fd849d37417b383ffb3d90a574b3b755fb27168bcacdfd38be63eda0fddafacfa5c9d6f9c98528e187ec1a8a29a147d1bba47bc32bc5abbafdb59f28a87d30a8fbbf0a9be7f179167ddd9514fdc530fe103ff6527d878ac2107c5c9a283f7f59f613facc0a795aa5495b0cf3bcc8e4584f9be15855a685390bf8d324c524e970adb56626f8c884f2d35dd7d0a8a577452429ed1687ba5219275dc2a29090acaf599641f0c2527b1f0a44b2b37d3a6429a257afa7959b4cc2a2946142a7254c1f860fb33dd8643cf67e28ad35d8ca49a6595f9ee2bdb)
(pk 8 32 0x74994e856353595e419eb6a8a1ca651cb8fe2a4bc6b0c4a35598fb3f3dba992b57c80c8d0d7c12b8fa21528adb36fdc5e5691a7bc2197f236fcd3393bc151582b87146348b28a870db06150f17bdcff2a25079a96451a31735b9272bcc560f31b6b92e2b27089bee91910992975a856390195a15698b261eda49ee1e0cfba8bec2eeb460b24a7584f7354bb6acd2a3f164a51c3960cebdf63df48f51619d432991cea7e75bb28f283e359080ca3c29d37c2b23ba4014ffed84d4a28555cbb1cc28167d9844217ca1fa2bb37cebc223cef6b51a80ccbf21166a2b1ac3e925689272158d0fdf6db60f0c3f5d97073bda348dbbb379))))
(br 187
(pk 9 27 0xca652c95c7592cbda31929dcec148fdabfe97444cab317bd8661d44ca92718d1ea9f5128a2c95a0559b66547b028266fa1d630e7a350d2ad3469187e7dd1756d8bd46491bbfe856b34b88c52871ee54d91d49a38fa1c7722c92377c95959b27062beb4c217af74b98b2b8be48ee483169edb0c2b37cbb0ab1612bd2e150e9c87935067ec7c853f24b088c399732a3ac4c3761b91c483f3d5d91fed5e0fd107d46cd86510f8e8ae1d28a1f16566159307753e497a3f11aec2ffb123b0d66a297291abc807263eafa83b277495ec3510ad9f37cfbc20ec92d30a8f30ab34b91c6637cc3c96595669d49b08cac4470fc7f65866188a4769d50d663a3d0e8a9955e759728a38af2098dd6657be48f2a1ae981ffb23b698dc09931165d29d37cc5676c34b8745eb1248ca98532c8bc951f1cb29240cb10923918b81c80c7ca50e15298323b8637076e8643b2e4b85595e866741d95f7)
(br 182
(pk 7 26 0xdf42afcf4d7b8a556324b28569324d2f843246bb079f894b249e7c9324d982b372342c538724d63441643b352cc7ca2b3db2343f5349854bb977cb8afc977b178fa5689709b292ea498ac7223439b3ee9528a37364b2db47)
(br 192
(pk 9 32 0x126359854c7d67d442b1e6744aaf0a4b22e07fec0c1f01f250a193751ab950c5a6a51ed853ee0adc575149e6cc3e8731ab3ca1f8c3f6a2158facf9455e9d1a8745c79e4bdc29b301f17b16150cfeb38d9f21f468ff8a0b018bfd147f6db29b2b3cace197bc680fa4459450f80db6e263bafc6594a6920a7dcfbca2cdd82b05c7a15b27ba9bcc1f76167f7b1e4977941603c30c9e8f3864629db05ad4469d04cef0add7f99fb4e8e705827468558d2194cdf6195c29f701f295ab0caee965039324fcc23b30e946f40f94dd852b351d1468bb7b79078c3032322c722c8742b3ec7d768d725452445ca9776228a7f4f8d90358854a2a1caf619eed91dd637c85ca50a6b3decc6aa2511fbc8f6f746bd7987f2a3c8ad7e6e02d44ccfee3f1fd28f247de0e343249033eecca33edec2b35ab5753255cf71d0fcb47b0afd6758c5da50f30d2543599e4c1fc8fa02e342abe94550db6b33f5f856ea6197986b18ee500c2d352c859370c874e41f887ed0a0c57d28abf3142a1587406d91166af71bca9c90bbaa8d661528a57afc6a872347)
(pk 8 24 0x7d8642b84c291e0ba7df2061d1ed102f283c6ea25779e184a3f1a51053c47c1f9536c8dfc296146a750a1db32bc4a1e6abb61aedf264667bb7f4ea86c2778e5c42959b082d3aa1844dc2b4383eae43bd9ea54bb951bee1c40b323b80646f9fb67d847c6a1ac28753ac35d95fc508c051e45b060673dfbdda75722ca0e51e56107fd8f7431a9aff7dab9de1c8a63e3432b5f94a8dd1c9d274effc8f7295fec7a46db0d51c8d375174acd86f21a874ad714a28b2d911fecd9b32bc523c94ff10f22cf632bb1f0d41adb3f)))))
(br 118
(br 114
(pk 9 37 0x135624ace202c762d034cf6083b639d4267a3cf756a3d6c9ca995a6f06b5fbd7ecf59076249a2b2692b6c3475b95ae49e42b618a52e4b499bd771509a17b24b076568266f094388f8ef3b31fa091cec8162a56b1d81a6f5d5dc1338261011684b654514f6c1c10b8583b7104cad11d8223d49e9e4d4079350ba558e2d53ba29f04b8bd426ef96d8e44c3b498bcc7c32b56629f31f66a852db0d9e9ad5b95960dc5016dacc0c2a873dbac8562ddb3364d5d7d9fab15f416c30885dd43b598b296d6ae22f018e09e401cdbce7b1ce6f73164e32e7a3a9acc525142b0ca8e7f3d198ad6680a6dc4d7e0696c1dac58fb212b36035add05ca594b6ef9eb139b99456381db045bbac82dab74b8bcf27b239ac862a45e030904d666f089de3549a157e7b1a4d0e92b4b43977ba67b1ce42b31ca4a2b7c37de71a8e095a295d439e9e4618b9e5af0776308e2e77)
(br 98
(br 166
(br 120
(pk 7 27 0xb8316e569ad617d87c13ba75abafb1eb52d8b5c1d4842ba6b27a08df811a7d6bb4fb1b00a9f9500a1306ec57e1e9632e1bbc75b74b9b567db5f66f3243d8677cb96ac11dec715a01120a952f1ad4700527861f616d166394b7349697549827ac705d1c47955fd192ec3bb)
(pk 9 35 0xc2d96781cc0538ad6a74429b2eca6b0954cfa79f5cae70db988e5836ff486ced847d359fa97cc0413ab70f3bf42acfb3b6adc25bc2173188a09846c599efe89af3b8a12c1a436bce2b678804c1f981813799680feaa90ecd4e2b6186e392181335b50fdd12a8735a1f2596dab717913baca60b3ec723aa43aefdfaec0e656eb1cc112b75a6720d3afb3245a60a6b3e7b5a8e6345ef5b63d8122ef9d7f4969700dbd21b8b9881a26b0f49e6de3cb067f64804d698c1ea92d9312c5ad12f3e130b6138705c7eebbe1d07d42992eb42375352e953dbd11b7458f1425d68673ae1877cd9f43b0a4332cd4ba54c13de79d40377270274df3a4dcc5b49584d7ed8f38b50e8e7530776fcc369dd9a61206bbec9cbb9ee286e087d76bfbb34616b36ebbe973d6c9e72d9662f630d699c748964e110ebeb70dbbea961828365b986898ba7d8d3077e4b1531ade4bc38c305fb0150d3be5db501ba9852eda87392d9847c3a936b4d316eb1c72cc4ad068f3ad4f630d46f14c3609341205d3a30940d261f1ab6b09bc3a51cddb02264a8ee91367cc13dbbebf0e8f096d68c35a65d46ab4c12dad4f3b8a2ddd7299))
(br 156
(pk 6 18 0x268bd2e8714b0f3c3e02873735ab0a158325e6dd0eb6c33191fcf4ce4dbbb9e60a61891aa43)
(br 220
(pk 5 12 0x8d0302195d14993cfa81983d90e0ddc1b06cc91c5ab9dbcfbca1d714d586bb)
(br 176
(pk 7 24 0x7a352e1db50145c3cfe7a088143f8e02f59ba02e537304552704b60cd8bd80bdf1797f2a12eebec3c52ca129a1759c07d4f24700d2e0692c527aefa1d9ec18745a0d8b84c383c4293dbb)
(br 60
(pk 7 29 0x1a01ed2140d713db062ca5750ddd0123bbe46e559975370cc191caf6d3da32ea26136ec2e126aa422e8a44c8eef9adbf30f6cefaee7c0df2be61b23a58bd7ecfb28cb0acd836dbbea93580c392f264d67ae986ad01b6c6bc3b3a66dfb0928e526db4eee1d)
(pk 9 29 0x13a2d12806dddb036111e683b5d934971341496a960cb7744bcfbbe2df51ec97e635e1324d932690b87b64d8712d34bd2a4d028f15338b59bd2c9cd69bd9fba4ae577db6258d80277cbc39b68e4bdda4d25e68754aed7e128d59c36966c8ccd3be09f323aa5778625a26c2cf896fe08811ba3967cac291ad92d3aa14899649a3d2625b0f6c3bd31b656896d25acc5ba5dc4f5ebcacbe71c17242183b5fd5d8968e9bf601b0a695966754a55d5c50867509609a53bd0760c1f86d93673e6ca15b7342ca5d95adba3da925e557612e6bcd2accea935aefa4cc749613d26cbbde9892db47134e97b4691375a609affca83e9b33bbe7aa9754a91f3c475da6fd8978587a336c94d78faf3429acde87612bd668d0bddc9a2e9652c1b6d91aba929bf62ea54d6dbbef4d96d9bd2b9e7b0ae0ecaee3e80ee9b203327e9fdc5e6db49e989376c2713da561cbafb2f1f0ad03249fa41bed7f53402e965adb6164eceee8c9fad91f00f0c039d2905204a536de85c263b98bcba2d2b2da293fa1db6ef8128dec647c0d4b95a471d))))))
(br 50
(pk 7 23 0x17652590aca28d587ecc96c8f635ed6330665867a171cbdb89769275ecf5c992872cc4cbadef9de8775ab3fb58a68e4c17ceb93af1ecf52eb978285a19de10c5b2a3dad813f677dfb6ccf14becf58e09ac6e2a7cd9472b546bfea3c87fac171f7c5b202f9d86db0958b92f677bf9d5763c07e0cbf51f52db33a5dc51cf6230d63b3d549fc0d16e56a9f04d2ab1b8dd)
(br 82
(pk 8 27 0x1fd94082d7e1d6d090daa4220ad2cbc2e2bfc158b8757e578d5a63f6b51ece0b060ffb2daca03e2d36da1cc12bc925ba33efa8f71a3b81669c68f0fe0aad096db7f07818eef36d0a949e41fdee8d45124c70e7490b089a568dd3124457e257a62125ede424e9a86d7893526187a368db63d84a8a17c39b2a32934c4ef7628cfb217496c5256ad5d50acb84c2ef6187a357edecf)
(br 74
(pk 7 30 0x14d3b76b9f3248dea346a4cc1bb532866a1116e476b381595fd90ac93bcb6249786fa35143b9de52125ee5c1bded83011785e9a9251453761acbca8f7a83e931a80992e48c350eeaca6397f5b64639efda34a30996dd4deb32b52e382065d8770c2d71c7ca6ca46d18095e2dc6a514ad1dcdf7477bade70de5ed94696d462e299c8df63)
(br 143
(pk 7 21 0x31c0251e385e22bb8d47735f75df215df37e50289224bacbff4ad0b87bc1a4cd6b31ded52e1d7155256a1405fb2cc7bec7b1323d950bc7b320b65018f0222e1f168c34738263ba543aefdf8a68563b896ebb)
(br 151
(pk 8 28 0x6382e6b5836cd188aca5b54abfc7750d6335e3d7d1ab566c76bb8a68566377c962164ed909656dd6ce7aefa66cac45fe830dd3c714c2cc8e704c6382d36e924aff2b43a297f0458fff4c7eb37ecbaa5df66b25b6a4c3a29043b2970e856f9cd64bbab379a68c3475b9af2680a5cf3acc5d7d2c4263d8327bb12b68d3a970ad26db428db9a06c75ddb26cac73f4c32cfffa3b966166c8bdd21585c773ce975f4960b01186ad4b6f37fd0e826e2ea2969f5829a776124c8a442cf04cfe2d5f4770add6463c54377d94c90f5d96e15)
(pk 9 35 0x7d889b6ddf0e7cce648f78bd9de3f8107d4da67df51459a298a7f675011faa665941f7a1085a4337c679339be9701614242b1aff7a1324e715adf6959a663034059e0b07dada7b374ca2f4869575eb0855ab2dd4a17ad66865be108582651b5a3cf5e798f8e09de2c827f64f3b3d21924df69a4d2e0bbb8f3869b7bce3c60ee8de7541ddfadd9f0f8ba1c9744db6bb848bd26b36cbde9aa4baad3ad17bbc6debdf2311e5d2e82bbeb5110f6a294c421f6cb8a05fb09775f65b9901652dbdb2f37b7dacefe15a9ab30f32b60992e2f5aa1eec3cef6bb3bc1e5f2aeb16a67dbeeb6c92873d84552efa54137d8743c2b17df80458dfc3ec1bad2ef660ca289583d3799365cba97569831f6cace64c1f141f4b87dd8a29dc13a363d88642eed802ad3d82f652ef3599463e07e8c652e56ac7c50b23d2628b340e9f3645607f8b1c261514535145bb5f41f1729))))))))
(br 115
(br 114
(br 177
(pk 9 27 0x9d8521688e43dc4e18d6c49db6c791627294f6cf30cd60c3ea58131e5628b2d06c27c8a25e18590d41db4fd4392c2ea23bac63f2563e553331818b13f5142b1ef628d6da0cdb0ac720b27652e209616addc91fd3046a22937292c8d428e4066f82f0ce2ab405e1fb987b6058ac4b2926be5d2a2ad81761058a53b2c82ca98d4a28e42b7ccb8f3a43d91ee4dbccd20c36059a99e4a45611927d1067ea1e0e75e4d9e96cfe75ebf091ace97ef667f48454abe45629ed0d65c52717ba58f220f3d2e4b710ae88174a1338596d470cf91ddc53c8d5635698e759f94d9cb64ca4aa28e9c4d36db09f25b28b42b095894c73b060452a4b05fc856cb4417fc90d391c153e215c4c2c39c4fac5360914e6d62158b8e0a2ca23cf366f1cfb879d86a61d1ce574ba16430a68b618e73f106c33d8fcee1ce53c710adead33d4515)
(br 167
(pk 8 33 0xdec9df395adb1f810d4c42c1956ec76bcc71f8e5bec76099d437fe709f22d4f8ee3f2b495d15f4b59125643fcec126ff14bf5f4ff7211744ded67df259589d1ecd884c5651831b4ee1a6d10760a9dc0686cc36f3f1c8b9341b4d8e59d855c50b863b4f90df151530db1c0d0a8e6e62e4b88de1b174b945ac591c9a3b6c76b97483b6d1bd2b5f5c537c720995a5a6d1d3e544c153e113e544704c1790278ecacdf168fce285e6db4ad398b7f987c92b7d17141307604596ed79be369d0ebcec726fcc2188b3c9dc9bbf14c2f7d3ec4ade7e29f118e136ff7f2b4d44bb785c5628e18d42b0bafe98636251d28f131cee0ec381df96f8df29388765fdc4de256849ad8e356d6dac63fd9)
(br 202
(pk 8 19 0x1eecf1ba2c2da4a74a9a34d6971dcc24b2a328378688565682495ac6dfe09e0dd221fb03615b3db7461437d4cd6177d9c80afeca747cc09fb3dafde65b0aafa1602c1bdb6102fee8993e296b74a5cad3f024370a7b3bcfeeae93086c2decc4424aa5257f6970fd5a4aad8adf30310585dd215b06568a8b1a149b977fd7996d94ad3dca9be29f9307b66d748a5b63bb2e79a82af364fb7f86cc94e80cb659)
(br 153
(pk 6 23 0x1558aee974db880cb601a0c4c4367eed14b653adb269ce074d52e9bf6da3f5363b113b8aee2d0b8e72d8adc7fa418a40d0ac06d960c3622df49aad)
(br 192
(pk 7 33 0xeb2ea79a2b130ae55dde6c4ec195a2928a177d8f39d816f49b2a724e44af64064df73dc52396cb1445a14567ced82f7ee745942b53edf28df9440b390b85656bf83a5353e6e6855dcad9b3921302a9b9a79e787632fc885e2658cde788bc1aee79116dccca132b42b35145653820d79a8bbdd447392b18683b2b4f2bf3b8cec2ab319a3714b6c6a4a9b28ad97d95a953f)
(pk 9 36 0x3e5c5536cb1d3a9b0bb56eb92da1573b3c2ddfdbfcc19a02737ff5d2297d9af6766ce101a2b4b88d02dde159ed3ae91d4d9fd7383b0a377d9350ac205fda56c883678ef2e26c7d95428d9a81329e0c1df954ce70ee9b5684bf69d67a5dee53031342c2e459354c367e074df7dbe728ff6c04e69f216569f29bf73901dfcb8ae960dee56a8a678327de7285fcba46623760d84525152eb16d9286e89e65326e14a28942bfb6c9363a7d9dcdf3ec2c2a0ce11616c904d635a9978995290a2b62712d889474515fa4282c3b8f347bfcad894c97b8563604dec5322c3a06bed0a1b598ac6a27e6551034130b8a52e0ba9b658efb610d844e703ac926e78a41d976c9f3ee150d978d942e52553641baa74d4361d3e456713c4ea2b1b1c73bd03bee7cb7d0a1b7db64e4ea75cf0e86c2b1ceded))))))
(br 98
(br 182
(br 159
(pk 9 28 0x144113c32a392b9ec2b2589da528bd10aebd243e749d117ccd339139a0835139ac27d8f7380924c73591317cea32593b353d109adb56a262eb5464ae90f7ce85a2517eb0c0235f702a44f3c591cdf22b79ac12894c96d9306fd2b2e9b9060cd5c94c79353a9db868df858e37ac4fcccf7993114cc1f9cfd26a4856468a97c5269294d99c2b7ce2c889c6251dfb0dd26782b34942be29340bb229a6a489da296715faef2699e679290d95f361b56eeb2799de1db8afc5e7b2c71c1339af79ed545f23ceb10ac137160c1e5ec73dd197fc4c14f08f3b07ccb1a235f4615b898b4144ab05c40ae267e1a93674ef150c74b4d3bd2a4eff4f95a8092c5958cb92e68abbad1f46b70c33962ef21709134d30bd822c3229e977bf3261164a3344a3c5339078a92b722631585902d925f5172967ab5612543d854c4b56573b646a5af5309ca31288ac39cd30965fc49f2578a613cce2a5916a27248e70a259c9c53e99f837c8b94e972a7c5e95dcf3144e72f9564e9015bca67e8b69f33cc22b729ca8e6b93bd77a27c8ef49a312a4b85c9f0d4e9cf15129b7cc560a94fdc2bd2d7215df857b10d4557215f507d5371258187)
(br 143
(pk 8 28 0x49b9445325457e251b5333c98945bc022a609243c1bbfa2f67534337260b2b2da3112e51e9681b4a05c42d57934618da577944f3c73533c7798665296d959f4619ece8a93a92965cafd9f1cd95854b614f0c09259e1eebc4a6181e90086c6a3ebddac259dc260d9ec37e93ab56676564ecc1114d615749fa2620361da3dc0a0c3fa7e8954b3a3f32ae495bcc29265a22a4ca952cc8ca963e1463a51f)
(br 174
(pk 5 13 0x6de7f3c36419282fd2bbb08fa153f50ea203)
(br 151
(pk 8 23 0x2d15bcccf57dc9bd28ef3fe7d2c4ba25cedb88a3723eb318181b53037452d99c72e2b612c2baa3167dc6e71296c0625b7810170352d2ab2bb853cf2316b73f45acfb6cf377ec972cf2e7cd9f3f43132e76f0612cc75ba22a0117059f6d8aeb61519c6bfcef4aa2c9f2763e895ac276efcfad4cbb219c070712c62f9baae74fb9867263378b42b5fd64f87896364ecb61535b6fdc4a057f296f3175bd12e73cfd20c4b0a3f6fe87f55905c97b20901db01cd)
(pk 9 27 0x55bf4f15fca3d4a242a77eb716546057f3892add3197e9214c080d95a8a4c4cae950ac95de253228aadcef750ac4c659f36d2317485406428623e8d45a1678a10bc919c095e4ac1bab041cd2bd79edd64b136ff1f418a558307d12519c421678b695e419fab9c2b67914ea7f4eab25f80ec8cfd9333a982a04aff7024080cf700e7a57c9257e6bc5951171f3965e63046de752d9367276561590d1d7c39528ec5349f146a63c1f341b0ac1492519bc92608c92cbe72d06de66a43f4a5049c5873e9355e29ae5ac43abc493a4acffd1cd62126f15f3c0a1e7452f4a6675b21cffb2a5b12967ac9f5b8b2feb9c2b29d4a165fdc342b091b19f3ad61cc0c28cae68a86f0e637ce9834ea5638dfe616dceda6dca15bc29af7fa9845153e7250ad9580cd277ac894485c39ed96e882d06f75ec9536cb3c3b98f05f273de1c2b3ccd453e91f4af4a0b4b3959ac068d668ae70ae7c54c4779fe31014b2515b42f14b)))))
(br 202
(br 42
(pk 9 35 0x1a271f0f663656069ac70577309f4a9e45a90d47f6649e767c041ff72bc2e4a8d0d65dbfc1f155133f0c6ff04f87837bfcaeb1b6afe8fc131c9acbfda27b312bd93b8a795487d2c64ea22958db62cfdb08fac3010a9bfc2ae2a581e53ee97308b21515e969725cfdc50b2293c8fa1504d847cd41e71fb76a2bce556e06e8aee2cad52ac21f6da4839b2b27d7716fdae4062967879732e25c1ccfabcfb212e7a403c27d9c16d8065913a2e3502396bcfb1ab0a1c8d0f1b851c960c3e229ae88d5b602f70ccb833a49fc01217243cb5964e62b8ae90bbdf0cfb7ea74327237fa5e8b6dee1fc2616d01b8a8385dd2c9d9e1ef761f53a4176ff4b15bb08d5ee330e7ba4341d83616d9fa6b011680d4593edfe117c51f1c17310fd44ea575a993252a33dd6c4b591f879fdc79928b28d98962704cc69df2479c5c79ca296d78c199b18eb516f20d516a2dcc350983e1b2d65241735e727144bea957313732435893b325165685a9209878e69f03649a2f72347e8d2a98874b6da7572eb22ba888a171ced7482625fb9e70195e304d4a31ac221c7c080f944e5acacafa3037528c496b9e8947d64ea6213255e729f1a8f1cb0fd8608f04d9eb193b46a142d65672704155125bde5c31)
(br 62
(pk 8 19 0x1f7d23381ba2d7f8f5ce2e7ea06ab86aaf324e902c37b98609fa24935e3f4b07c7e5930679c542b8f92cf3f1451fb0ac69726120cd6e90aae407de5dee9577367c3e06cf2966a0306e887dda7db287c7d5fe130964a3b651079acb897bfcf7c9cf70868e183574575e4ac9f799e793975b9d239cb80c97c3d4243194a6a1f53e7912db584051a7e2d61f154c0dd10d8ce2cb2992572d87aee6bf091f48304a59a827eee1595e1585)
(pk 9 29 0x534b95e4b12af38afb11e2981984330a5785c2b750fbb6fb14cb24b64e360b24af380b3e579adab70ac2a17e2825a9d105c564b819eec106ca7f6857168ce294da623cefb3c8db277590afcc3dc5ca6e2660d19c8f3bdc7d149f78595ac4d602052db7f85287358d45453850fa966d85727cfb9725deecacfd58b0cd6eb2a3258561529f98f39c92426fb2585e8ba593b2b12df6176dac345ad1395e565770ac97f728e346a516dba92c04131826a945cf444a6adfe5b0d856152587add93bde4333f09ee72309a9c107d35611c1517b94fccdb51d3e36e8a5ca47e189f20374a349599c51fbbfa152eb7057272c546b82c2195328c67cc3204f3382a7c3078a9251e0c7e3e1ad61edbdc3e151a8b5b9cf3443d6ed5b889daff3de260da26ca28b8987e8ca3b17fd196bfca357018a3e27ab75aa2c0a09fc8643eb19cbcca271c13731fb06a7c45a489195f746b9c05350ff095e03175f44698d12bfd99cf427dd5d646102ccfc4d630f655fd1cbfefc8f739f3048563f851823820609611f62919cd5771c12bc72db01a9f304c96251e26b1bfecb8c15184ca2095349b31)))
(br 192
(pk 9 35 0x4862b194e83b739ebe4779cdd3eebb9b6b7fa59af1a9376c4b6d948fcfd060f0fdd2fa9b618802356ff756d1fa5ac6291b3c9243dc6d7381ab9359b99e56335e9b86f306235328ed1610b5840c1d25964750866ae96d90d10bcd8e2d0d46d869a513a8c73f6072ebc94b5782530f6d9f4d6d510db1d2c64e9477dc1cc4b296567cd67bcd3f47386dfebb99e5e7ebc158a82aa25766746ae711453d20eabc25f99869b618b08b2fba7c7d9ab6cadbba144a29589ae75dc03cc66b0e9352cac8adf3263612753408fd93ec865b2a7caf5dc3556f143239252bfd627d84c49568e08ada21922d341db27517a22c73cce011e8d83b667f90adfb6125062f70762c8186bc3286fca88e09254f9fd83a3097f6ae1869f813d91f1446ac2c182613e41e696b2d7b6973b0ab8f34beea7cf32bb0e4e7bae753e0d0d5e993bdc6ca32d64367e8fa13ef5e09a9f611c8e0bc9e7b2026c88584fd6d0312d8312cd0ce0f810eb08d6f2099fc5acce83e362e4d01d90d9a32191ff93733cc267ce9d79009fb08d78a268b9e82e6b3235035477f8e2a51aafc3a215135a75e1f2486db2170d7a593b6b09ad8603fb53)
(br 92
(pk 9 24 0x13406a6579acc13a4064a3e1585435ff5b92ab13a201ab5d644bc72892fdccfc331c562c8a2c11e513d01b8f98c11f007f5ba8be733f0ca3ee3cfd64590f6387f898e442bd75921a030158b0c3c19de767ac62cafc02b664c91b07c74a3474a296c301a15f62c9921e360da98953affadf1cb1564e3e689899452d4d84837152e29f98d7f593f4af1c85612d8fb857323e2594b0c25a9ed8a61f1aa5caf2c46c5204a932a52b8f0045de6354d7b8561f1cb1c547dd4a5c3c0fa82a0cc443589d17b9f635eaf6ff062191764e298ab0805c475b62dc1a2291f14ce414c0daf0bc8663b2ba9deee085d6279c79c069d714d795ed338e516fdccd6b7fa053c8ae8c0d85d0a970f25ac6c33290cced21fb8590f0a47c0c2b0045cfd1c826a67d6e868f39820a0b8a8f76092184d8e25ab844e4a72435c40be635e1d61a5c0562685258542b04e8c3b)
(br 72
(pk 8 23 0x60a9f1af98744bdb12f1d9ebffe83a8bf700b4fb56ea60ac09ee726bd8e29f4b6d84f80c0477335ec2c76fb6ffa331d91497cacfd08b35e2802a37ba9aee158d4541f585c529bed2edadfebcea37981db045c4b0b982bbb2b7142b6d492e7750d9b4045925806fbd1d3e12fd7e39d334f7ffa0152a980641a4b08a9f7012db6c921e3551e3b0b2487b6ee46253cf2efc512deef3678bfc5cc739d9093f64b3040eb8b4f92585077fd086d9f31e6d697f9c545977db0436bc53fb2e2b0a35b6353f54c41f06ea60e35b40325baf20e494a0ad5c5921a6d7e8e71c75251c1a30bb92f771438433f4098487a3cf1f)
(pk 9 29 0xbe7cec39995324831519fa578ee66bc06259fa6174a49b26bc875317f92e8d9e1f4a62e299f934a99cd6fdb67e70afa3248c844cf459fabfafb1d29f75a64b92c2d9299fa0ec06bfa17e23e31feeee14c1ffdfce3eb19fa79cdcd95831c9c79c540f819a9b26d36c0fec596142b0d1a0fcd4b9c91fbb2045315656018f3a2c64d4217255e17f94de65790fd44f8a77383edb64e10d95a432bd2c289fcdb6015b5486c3c974b1ae432512f0c1b2106f0622d0d0a973b89ba916a7ee07b288b1d0a83bf72488a2487a5d44ae296ff4a272d65d40c45ed2dddc645fe1eb7226648c34a27713598b7fafdcc7ea7cdcc32060ec925b77bcd520870c521d4b95e35511eea98dce4b3253aa90c8652caf4ba770653ff60a1440dee574588b779ad79aa4b670425b0cb9cd4b7ee5ce5fe7bed8fc926c9ac88a25f530c08540efbd13dc6d821b69452cf03517af2985679c8b3df2710c3363068a6019fa3e1fbcf887e966e60179cdfeabd95856150c9e720c42021595e06ac67937371086031e7e26609a9fb9ddf8aad))))))
(br 178
(br 94
(pk 8 28 0x253310f52e9ac4d3c37fd5a9ec725adc4a86a9f903b16e1cfce99f2aff1704d3a333ed42dd56e64d30c4c32c7e416ced467b168641d2dcbfd79621b0eb0612af34c247719dc454ce96fe16e392243b1f0434e43b02916a2a317b88ac12579c7060ea0efc5728caed33fbfe8314acf2d9525e51857062bbd8670755e077c4cfb55f9e63f8ec2563ba8c5e13ebf512bdc52d6a69e7834e49fc161f0adff42634d2b3eee07c26bbb6946960ec7fd334cc8bd9f4f8d36fad42a1d2bd775fd3d81a0b2fcc3546e290d447714be654f9469ecf910e1a548dbf15c48f6967cffd43e5)
(br 100
(br 70
(pk 7 20 0xf37c6a976f536d8338e9d21e832bdc44bc33d79bc33b895e7afdb289d836564225cb72bff1dbab1db7c3e3317fd086c1a882caf79b2b30d0961d276568d5b63add2ff20d1bc4aa616e0d3dd3e30d5b7725d451ad2e1e12fa43a3e5228a569f252972594dc5867b02b06a7e69b628aa7d353a0b4a14a0caf2a70cc1e50e9e89)
(pk 9 27 0x43529ac0629cd3c169e18087d771b65e4b291178312efd2e0f1d0a48479dfc1fe20f8a52eae2b9d4143d1a1bb0d6de08dff91287d0c41df9a64be21d80ae2c19166f30c37f2bbffd537c95ebba86572d92e8992e6b7a99e9dc33c11e33b0a67532bda6bbb2bdb0dd3a243e010f9f296526787a8a5188b2b9de9aea092956e0c4be79354c4208b09ac0a5275c18ef8d5dccf517a28974eefc02971db10447f14efc9bd4af620312e0d46435c5923c16b5ec5760cb6a92562f045a6cf010902992fdccaffea61a0b146939ac08ab4ceca5bd5c11bea44bd36271832dec44b06874a30fb06035d73c143fab48435bf56b4f4db3ae781497d362735ac1874e414b4ce3954807189ac3a572dd2e3c627a3612560b60c362dfc128cae0fa4eea9a3e92b0e890ad1f0f30d0ef5687c685e2b74f884b110470cae295dc11515b29a1d71649a6f74f9b205009638315b8ed296cd91f2bc1f58a8a0dead1f109480af32d834298f8933e5c41c0b685b83474575887c2e0b28bf27bb503cb734d1a69b64438654fc83a02a21f53e354b30d478326b255a4dbf34d453d94fffd0be5))
(pk 8 24 0x67f99c87cd746a2bfa0e87dd640a0ed43e26458ad649472182c79c1fa32584cc765fe25ceb06028bdec0b2b50d2d5ebfea542defc7f5b143bf3bf50fa692de0aa52a0995ceb94973bc8dca83108e44a871167525cdeb29518277ad97fe617b7c87392b896391311b8a51a1fd1443621824a18a8fce3a51a970fbf3b82f877b07ce83e4b3aca86c72f419ca626f43d431138e43b32afc2c3bc72ad0b77bc42f0a80dd26b0114a886c9725c7bc15a8ef621d7fd1096dc53af9c160ef0c024b29ba406f9d533a1c2a1586dc5c4db425a6eeb77d6e5b3dac50df9)))
(br 186
(br 58
(pk 8 23 0x388871c1b9495916fb3c884220a468d91884ccb523f892a7063062b7a63a8d4524fb24a6b2ca9c59e7234c486de6590e6e9165859e24ed9fce9057b6426c810f27a160c54c12490514d5a1674c2910f98f8a6de1094c78b91e113bcc13c83b5169ac6cf5aba85e0a17f993545a6eadacf3d992b53c81418808fa6bca0f9bde9bea28129b95b59e4d5145234e68dc7c0f94b79dc12c805c32e678785b9a6247c1f2b598d7264b0f8aca618276d4c1f2e0f043d35c9453283688df3bd07095cbee69a69ae21b8f95e59a302b427a43fec7cfba2c25153429470c4ba607a9cb8ef6f99e04441f07cc34caa2a8845d3618df2e115a7b20683c61bc524bd99)
(pk 9 27 0xfbe49a3c56ad992e2853fb3d99c2b0f00c8629df4d375e1156be705d1a54164cb27dec0cc287c1662a54c912d30621583e6e60df946b1814167f71290d4109a82b19714d1ffb26e78261471850fe99c42219f685942fc864a71c538d1522ca15436d9537e1105718e3918ca83e65dc131ca5e84dd3749ecc1358844525029907856fefb01c3027cca55450bce91f04cf6087e6352abb8e2fd85f35949b0a4d90d95857464d0f965863d2902d5e299bf6c2f1cb7c5307e35f61d8f942859be1590a594a9ecd40fa98d495b28e758c61ab607e8c14057154982f382594dea288b382f2299a62cb3c137c8bc15f6564d3e299fb4d31e579bc0ec08b722e5c3d31dd18b7059d3c5034eb8328f3ccf7b5a9d32a09e382d99250ad2a39548e70ecf41679c9dd8d9416f465e1e0880ae2a639cc12bfc5b86789992779aff08bfaa4cfa1bfe9856c529517fad5945ead0577fb21a8f9a933fcc94bc6b25732f5011bd6cca0a7b10b069571a21465ff67f11652c342a5c07606e38acd9b198e642f5798e1f5328a5fab42f6f510f6549))
(br 210
(br 182
(pk 7 35 0x258d5b4970cf9e3e92fd21ecacb94acfd3695e36616b6f1fb626259ad3f4e44b1237d13242c6873861ccd18681ca5978ae370679720c4aaf4686ad612a237ebfcc8df7e29cdf90e534540473cca8d45626382a28a64b4904c182df1c9457fd7597497f4d4d6155120c3f578a69209b0dbc6ff94d724145708a15463950cc20a4195e955aa35874f856378fd882db2e2c7)
(br 100
(pk 7 24 0x1f6970255a1aad7e42ccd4ba507c6a1b07fa77f90ed6b905ccec4a0c351d36c29d2974d516c42ccb9ad95b7f9fab96f7d8e41d849f335943b8577716183eaf05d2e53429455dd86cac6e7ae2ca06d163b641630d)
(pk 9 37 0x9a60a88a4a34b63b37a75f69771594ca299650ea7c730a1c8dbad04d8305377a77e4fd1830a87648a6fb51a5faa860b2f3ab83e220b2739f63e4ea5d1a392bb2fc8444b1bc705a4c7652af208b95d2382c1acc54fa8a027a86c72a328ae2575a9b994d83791f2f2869c43b14c2c7cbcf1421acc4130345cad2d9ec173ce9a569450fb060625179dd64731b84b354a7597288928eff43975c72da867c88872f6511737312d2b6c94560c3e7692fac8f98edf795a829a5b6944e3067a96cf6550cb619d95a5e6b4c4f39b9ac5d4fb569bdd695de409792bce56634602fe42a7da342a1d7fd0bb0ad5771f2b4a2b640d6082594a273069f1e7e26d3825e1d7e4f9cab310f2b5d6a8675b12f3041d81a098e58e0a0ef389cd1a5dd69971c7fac2324d4e68affa25992eb5c489c64c390a5960d4310a9622f256ac52a3cab864bdb52d9ec0a423787efcfe0352b4f66fb795e1d514d14cc35bfd304147054fd892b7158ed95c45711a0ac34d50d6c77f50bf33ab821bca8b27b1ef063ad39ffe94437dcd2c593db06a96ff43e61acac2597cb8b67056a42e5057d1ba9ce7b5a8c34705e71e74bd3e4acae09c553e237b05e40d5989f9f62f0949)))
(br 94
(pk 0 0 0x0)
(br 120
(pk 7 28 0xb15314b6d774692b7db78b258bd8d34b6a30d6c82c3e0e94da67d94cb317f5a96a6453699fd6a5b8e5b65f9dc7bbe82c4b1f06db6f5bc54a6857da695edb5134cc8437ce5f96e6bc3e0bbd2142c772addc4ffe896533f906c314bec3ead2c43e511ea28fe1e868f21f08d3e8b059bf51856a2573f8e718682616473ab56ac4e396c82ca2a54f4f3632d83b65)
(br 190
(pk 7 27 0x37bec5dd23ea92d83e3a259a1595e7c9a81fe29bc04b2c1a54299cba4898e77b618fb6fa267c299e0a14c4dee28b2ea12fb1bf0cc38502e5268019a0ffdf14b74681436c351091944c2804246a9ab6712c9f6521130c5ecfc298d66a54f65b226ea1b7486a52c35dd1a057d8fcc3460a1436c1a542b75aa1a9f0926a2c261fecbc81ad319)
(br 182
(pk 8 30 0x12c419ec37d3ab92bc539a13133f497eb5b43d95993922d7e3f25339533a5ccffd0da1b393f5ff4c90657afc42591686ffd5ba98b4219a821d10fc543b9a8a5c8f90a0cdca743df3ae710b27c9d9ed2ba59f6128a19c3e8f4a1f41b2274b1159f612b21fca945fac9c9519c75972c8a34ba3459324c6ffbc51edf2973913b6b036940a98a65a4394567cdfedf57906bb99e46c29b4b267f4b065152a42a59a8a64b150f8854bdb0155c1256b18f61ff2c1e1b78f61139447e942b4a8afea9625b5983026de4f99e9d885331a67a8a258b2b5438454a056101970a8647ca3c304e9fb171)
(br 194
(br 72
(pk 4 7 0x1e77151818b7d95b27f0f)
(br 222
(pk 0 0 0x0)
(br 69
(pk 7 25 0x1132fcae2410ed4af61991ce5152f622bad6a42a5a8f21c73b653404595a8e5dc10cc62150f7b4a85719b1050d6f463950d52779594ab65635f876234f6b575a2f193f30d02b9faee2d6ff4f3623e21076950f2bc2b0ab64f61239f8a1dd6a227c76d3132c4e64a541db7fa7b095988f2959e70cb0473855b20620a0637e15878e58efa889e53d71)
(br 96
(pk 4 12 0xed4616e7bbfd536c9e72d8565784ff148b51)
(br 74
(pk 8 27 0xa624de22754928d4bef523175eb116c7c86a5ce72a5e75a92b6ff40ace77823732372fd9fa29cd0ff8a7c8e99f2e1f94d4538bb228d4c7cdf2f26821534b7fd06e89beb57a4d2d8846ab514c4ba2cc6b51a884b65141dfcf13019d92515c4d6acce97f93ce1b6272b9dc9a973e52df657b64b61b2c83056c5bea73b89ad65435e2997d19c88d39d46397b3ac9e72313f4e8531a875c4c59458dc2b4ab2b6c8e56cf63cef4f96f83bae086767737fe4109ddf38e4a2b671db8a3afca998685bc2fb37316552eb43e955a916648b53fd7b1ff4bd63e26396505)
(pk 8 26 0x252dc6d379ad783cc4c22b53868f6943adb66229bf47d7214d21f14f73419e5cdaa287b13441f2a4225b9fa90d352e514f3a8f5926e18a2f6af0eb295893504ce96a38be0a5ba28a637094cb0d2cda52154be7802c1434b52c8973a51bd989cb52cb5a2434bbf0bdf6da57a430c425b3e88ac2f0cad4af12729525cae3cc31a86c73b6908211b0ac05867d9a9465caf3a5450a99e02a6b56f0bc969d15c78678a197b009c85333842a166fcaf28adff902fea3ba58b21e3907bdb6884c342c8afd584c17af3e73c37fe46d467c8b260b08e72bc3615679456f05661a518fa54727f22c1404dea6fb0e85544af1aaa419e86110f114424b57045d6e2f745571bd2b0b71bcc876c64d95090dd3a0a3af7b15eb62d81495afa434188787c771ecd6eea0c55dc5015e7236fce73f))))))
(br 188
(pk 1 0 0x1773)
(br 158
(pk 7 25 0x1fb3cb6534a9927b2b4f460c4a291b982c2647c450fc7916fb32db6761e020f9dcdb9e229f6d6cac3fb907cb4f3a8c2abedfd4860f8533d4c0f7b3fafc8b950a5bfc2ab91695edfb10cf35b174a8d726b616ff53e159765)
(br 156
(pk 3 3 0x7e89468c77)
(br 184
(pk 6 29 0x1295d2a458ef627b41d957e6b1baee7c908312ef463e7a8561fb3e43f447d1fb7d011659f37d8697)
(pk 9 29 0x2e44ec6fd14a213ef27c4bdb1f593843ebc5a3fae7517d8b50764e25d26b3ec24e6e33821fb1683793b6b8a6b084d70e7b5aa51f03fb5d6a8cb6bf169640fb987d2dc564ecec36b51f442d86ba50bbfc25350ceda49c72458ee7268a35219aefa0b55dd252164a3122672b239a8b3d6a8d419d2306640a5728d16955ffd87739cdb2c8277714c9d0d5594860f895f52956e2920c087bf901c312b139ad46092156e8ac4571b673ad8f9d6d45b0fad4ebdd6583588dc104ac61f2f09673bce4ac532d8ae3ec18b20a0ce22d6c959e766717d704caa3328fac56a5b8857a3a8d7fdb6d3b45c5329094495afaf3994ee9675cf00f487725b7cfbc3289483e724e964518fadfc946130873f013cec33259e73b28e5466f8b23b826f6f213b1723c5afba2c192cd6da053d752b21902a72e6ff2145946ba4874e810dd6cb1dfec9f1defb5f8bcf42fcf651c9fffea99d27f3f4451f1486e29f4a15f7b66ff970a6ad42afdf67aca6bd2ebe8b70622ff70855bd1a8d77515a9fac22ca35431f37cfc33b60f8cbf9451616a57276bb91664d69827f3732dd43327920f9c86479c9b311695fe9528c483e53791e546f622d5a0504cf69f)))))))))))))))
(br 109
(br 192
(br 114
(pk 6 11 0x6f94bc1618fd16fb28aeb5b2f64d994fc75e8b751be72961c9b86e226532a1868e704eb360ec26256a47ead1ab7a22b)
(br 98
(pk 7 19 0x8999d63ea394abc10ebec56d9c45bd017a2b28cbed675ac95ebbae73af11c5c2f390a80652610c4098f947a67da8c13e2bd9533866880d291dfd150a4624b1d12cf7624d3e8a6356ca8e128c57fe7fc7fd294ba80c53cceb387ca9569ff22711c647256ba8ce57b2acc22715f71ec59d2e51c8bc29d8c7599cad0397b5181293640f0ca319062154292df66bd21ac43aa2f7548f)
(br 82
(pk 8 25 0x5203c72f50cc9782c302ad451fbbedec160dfdc1be3e98a4f30b008876738eef818f76afb4a0583169964d324e502fd3cac4e7d9c8b21b1b831e4bfe698f14d5a5142e29b78ae6d8f610e80ac6b3893874b269b92fb2681b6e141e439c8898636148b26e21c045f460f0d15c50d837ff02ef7a33728e156308a586e29b53bea2852e4b272635177dee6f5a8587ba7c0d14868b789c3ac3467242d6b94c94659d63062f657113f50b6d311abbeae1c87bd8af533b6c1cfbd3e1b0260d17a8536a076a28fbd7fb3382c04a3eb94d9618faef95eb542945b3839ea0c71e844965062b516429a361ba87dd8fb372e70b94c65434b4d12ca29486e8b5d81892dec69a5ed9f6a350e53f)
(pk 9 36 0xa71c39159ad2540da62853244b1cbad5495d2b462b8dcc8b2fb24a86ff87864570c9d7a56ca0517ba8aef60c42b22c186a552bc72edefbb6546490c916197b1649622c7394759033d978ae0ad25460a21ce7cdd6cc69f00d1c91587c3a0ac4ecaeb2d5bbfe82c27cfdc7429926e63901fa342e395cf6648345517fd6274acd7aee5149228abb4590d12b0c4e714c958e43704164595d5c17d88b492589273b78a7d24df5aa8c0c7dde6e26ffa5b7550d76950e7fe018f1edbc6e130bca28e296c0dc9325738e2abd3e2be528c0b6729f1b30ed48b321d0be54b3ddbaab451992caefb6c5e7b3211149bca28d56a09856950578f63022076f6b1e3b2a8658cbdff0f28deead32b7827420ad37a5bacbddb6e1a289fa2986cea7cf6de3549b4c05b29a3ef9d6314569a99903e9496cceb38dcf6bee60a52d4f8dca78e2db0a8b1d6ac31b1ee97e695199f1c740ed4232acb8aea3a810facf7621a2b30964855aba8bc3abb7823c029362116259b2531649a3e014b0d917662565c53226991e1b8de52b63da2695b104c61a5139dee7acaea2e4a8b52ee320b62de0ec95512bdd45adb1c16994529a9fb1839c6e2d3d6fa32ceec8b653f))))
(br 167
(br 164
(pk 7 19 0x2019b30cc8a46ab35d9eb1db63d3d78ade346711749b9214f9b29d78e52a5b59b3b1a8e8473959a54a4ad9b1ebcbdff0b8dc5267dc16b2b0c5d6210d4faecad3f07e8ef72b5c54f0045cad25d1c0d04deea60e9ee5202db29873019af64d87e2d1367eb909f0f5d8b4acbeb7639edef4615a5d30caed42215ce90c9387404179a3d8bd4df6b361804a5b61f49)
(br 174
(pk 5 15 0x288ac5a51f328b79779d8adc762b8f2ed5e37056f7eed3714923f)
(br 120
(pk 5 13 0x3dd8b4c1da5d8ebb3247e852b46674ae63f24528e2f)
(br 165
(pk 7 23 0xb8a46b45c2b599ed0eb9254d1a93cbccf8fa5261d0c2f7a15a22726723b08cb81b4b2a6184ddf0d6b0d76216559f137cb67b195c8946d2a51cb913ff816d18a528ff70971e54e18bd47dca256e853be6a7bdf4c70c5d2af7141715)
(pk 9 31 0x6b4fc6f3a61b1cde93530ebd7d9d1792b9251b125651829e731d166f9bcc7a11cee23f7b145a73a6b5d14b6efb2b0c3664a86021e4e9ba5c7eb3179914d8e39db6b95980d8bac42b4db2b6c21a533b44e3312b68d766fa3219d44be9bd9a93c257ff36f471a202150ac6abeb4c7e7a1f9b8bc3118e6fa2c359808d4a42a66c18afaa171638bd968c7b2a3f778328525cfc85873d278dc2c948070e755c32256d986a12f5f5df3ac3a7611044c34a77bc177caf93e4d61f99877643ca8cc69526c3ff9b661ed9bdded7fa7526f044249f1fd67de63eba9affefa52b9c4e95b5da6d9dba2a4d738447d75022762de27257554bcd18bd895188bc6aa97452daee1c4ec3ca9df1795d0f93e521276388fc59f28fccde524f29ba845ff373a2867515d96d2a3c79f5131745097aa76290a73e8c46e1e77a4c7d970977fd4c56e9d656030f721767d17977b6cfa1d352b895e8c52e02f4a2171a9be215f4044ce937fd86374aae59f4e8fa364b9c4bde6cecf38d4f66b4ae9504ff4549898539f0d7319d55e49f10a8614a89ec2e214a8dcdf2bee70525abb1aa5443ff0d58a3217dcacea9650db6c7db3f7)))))
(br 177
(pk 7 19 0x1b63e1d4a8ad2e579be32a3ee4bb7acc3f47c165792e6a930ea14a7846982c2a1b4d9bfdf0c1fcbc8605c74de85248ff28168ffb9be65efdc16bb486515c51a8e94caeb942a6a518656749ad30aa1595b6591ee3e4aca2cec8527ba8a532ba5db2b94e8b211364fd446f950fd3c977ac337)
(br 197
(pk 8 29 0x7da6826a26de273793d2a9adbfb4ebdcfb5143edf49a8ecdb155107c942b1d1bd921491dd98dbfb1fb6a6281ae2a31e97b03ff65b815b0bda872e25d33ed360e1b5d935f6e295569b2c20b1142a839f63a1acb8a7a64b8743f45d2329164c4af1ce6934fa007672b3a1ee2777c2a870e98a6ff707c7bb253ff147b60ffd8515f63f661ca2c1622e89e8fcb3953ee143f4f4b9b8737dbfe1b42a5cae14d98fdc515d0714cd3ddbd76148a889c5756a74af32e99ee6ea3861ec294bb6151a94d52b959946db5c8ff7649bc50d8db4d2929bad51bb26ca82c7bfb429465c05eca852432b37d9ee744bec9466cd4aeef3bb1ce05653d8c3f779d99cb6b91f445ca924a39d7d8e8f)
(pk 9 33 0x254e94a8b2239ab27ff92aa3370f89d598d5b21f227ff3d1666c1f164e66cddcc2a2832d9611ba5f726c984ecd1a87d777bcd8a90a75bc599d673d75bb3df1c1f613ded8a2b646a936d94d2aca15aa42a7abb24a6cf65e3f0c82e1e5e7b26f51ee6c9b7a25528b4fc9a1e350acfa255cfee1d5772bf0acc35f764e3985694399a9d873dcde5c9a32970d98a854e9b67e37c300fc3b2fdabaeda65b1ba6d767781acac4a7343a869d2bc2b61aceb3db654a86dff5cfb829db15164351665cf74f15e141642f776983e6a9b28adb3f07cf7db7a58b4cae922744a9d87970d8b2353d24a43274671cdb62bfdb282c9dc30fa982e21d0ba6a677854a282caf0ac64523e86429572545e4ae9bfeb524ea11ce15d89a945d43626774ae716aee227148e7059450ac2ab31f4afa32146b4c831518565b3713a39cf42b193be5cb91f489a9a8baf0d7dc7b14a8c92156ff2bd679f0cbdce45147c1f86e523fb608e06dfef35d8fc9e158310bfd94c16be88a2c855a6357b87f2e16f)))))
(br 97
(br 143
(br 163
(pk 8 18 0x2e2e3e9b27a15720c4af05c2c176f1e63e6fda43344a6c9624fed0acb910abc830f618970a940b229f2934d03126179583c532d64e612cf92f2418a58df7242a7896ee0300c560f92e4c094703432def04f5344ce0317a2276255301a4f088b4d82e649432190ba90cdf97ef9c4e60ca22ee2c77c8315dc060b05284647c6f2f0def38f288a277cbd3ce0c496bf238f97bc1944f4ee9e3fd1e5429a321ebf714ddd9a89ec2b9251fa8c93e9a933bee1a3e22893e44ec30b71ebf1d)
(br 151
(pk 8 26 0x28c1cc51285c49f204743c02af714de108752be57d0ba8d73b0603ee0f278b4de5acae701a2962899da1580ca24da5c29eeb942d989602b3d301da925b6b1c83014f1503c963bb2930a6650a172585359cccbfd0581627c1301afac775aff8673c7b8c42aa1cd095ec55b995dd26851add90a847a3a64db04df7626e692c323a4dbb0f3e80ba89bd2ae4a6329b52eb41a282d188962a3d814996cd9b30a7529b69c2816171d3688eb34d5da85c4d6a5a183a153e8ae386e99fa0b6ca5656b3498f3f09404fdc472b1bfe7922c3f1e3242a4b2b4f28c4b6a18e702ddb1d4202c77e47cfbf820f3e4cb8ad31f85c3f51115b239b895d1ccac54536cc2d18960b4f15c96de032f)
(br 175
(pk 8 32 0x53e64853f01a6c9b4630acfb0884ef20c25e91d85623a5936644f44c137e25f0d094cfb89f959b64c4f1708e9fb24db647c4f0336833b616cc4dbdd444cebf531a8e842bd838fc56a43992ffcb3e79433e86e767324c50e9524ce476c249f1927d226157b1d78c93eacea2a314f688ebb3baa444df2f62276987c4f0faf70acdb8877bb7a3d59d8e44d72da7ce7d4b7d6e3d7c8729f0a16e4727df88b238eb7016d69aecad58cf3a9f13ca3a2bb9b6271ce3b83a155109016cebfdc4fe54e6225090c9e9aa98a6022e030e8029fab714c54023e6bfcc99311c152674b12d2700dab785182a31f883b3b4d76a913dea144b32258aeff2f)
(pk 8 30 0x4d94d264b184943e5f812a52d4caf599fbdc32b18d52a4a9092a4a8e7e906e29463f0254f5a01123a0307584053c59a0e7e51979bc967e9822a191f80b4f641d074fa1f01b8a6f698d41338e8100ec82f131474b00a0ceb4e8ac93229d9f3c02e0f7e549564818bd81256cef32867310b3e51a95c9c7ad533decc032623e849aae76ff64f93b3142b2502aed66a350d7d2880814b64ed76a6262d92bc96d338b370a27bdd661f0b8a82502a6a11f8fab94a93d662d59c06150954c2c131a941c130aafa036c92735a030a8e3d1918a954b77805d143f844f7b9ed9ed9419b26f8547d59de60327bf43e95c4ce3f6c8d6aedee9b518c80d667eb644b53df0fece29a5c9ed))))
(br 151
(pk 9 28 0x1be242bad54c5cde24e671240d7d725d41f42c712bb05856094280d5ecf47043459ef20b928e8b704853eb35b6b30e85312f679d3c123dcd59b6c3a2f248a8643e4495e68268896054c3a4f04ba80d679e09150acaf5dcd9f66f42b3db7772ecae778b193689fa57b2b598085acd1852c79e0b018908bb662b6991ec545bb1dd7a65d84a8e3bbda432add8edaffae2eb4a363d3e23d08bc5b9f3b04ef2b8961ad4a7825e3a0e80f6c5dd19084b6dd1779362385ff2a62164f927093978e827ad0bcf7b6bb9a37d7249d9385e059580d4576db663935dc9bd3323dba8a9d536177c885a612b30b7eb73ccf0ef59d5722626280cd64192aa42a02b3393b6bb9ff1d498bd8e9e05c15faf5dc3cef1d67921890195da617ee429f9d44deaf7cf50cf3bc1548cf32ae751e4e77b639eed69d6a4934cf4aa96de99ff24937d60e3ddd827ac9aea7eaeda6120b35af5e3c79c2e06b880cad7bb6da6a35d925d62dd07be80a0bbdc0664bc0bed54a0eb377cd686b4a8559b8e99b64c35cd2b5c53db67e1792627fbed3ddde4d22896e1b431ad839ee3c1f6627896d8e9b693fbd9)
(br 119
(br 163
(pk 8 29 0x6f2ef44248f8909bc22f253d24e565d6dade47092bc0c0ba48bd07e282b851e42cbf514494dd3e097093ba22ca9f50b8aa60f1d0947874bfc215aee791ade86688fb2615febba2c73bcdb4de42514629e4d91c1d4f0f8fa21b310b0fcba9895fea99c5973135b92c4ee24c6cac5a26226d42245cae4f59856a21d2bc7328b344f1e884733591db6927444acc2b36a8abc130a960c8492ca62c929d5dfb30f87aee6dc42b75a54f24d9de57a10ef9b7a4dbd8f53c3a6a499d78d4399459a4d8f88fc41f4d7a3d4fd9)
(pk 9 28 0x251efb2a2eb726ca8a6f25484d983896d683e4390b3ea615364af0a6c83a96d64185ab35dc85d32bc9b3537d0e1551042be933aceeeb91d268a7b2391d9b2063529907ee59a8c2a514fd656493ce354289fb2eb58c716b4ca2642a6deeef93cc10a9eca29fa41bad0eae1943a152cb926f64a29ec53112d8abb133bacfd20c2a0b43f500625bdc7c6b668723b3d39ed36572758777892590ebc29bd77c8e2f3af649ec8edd61e42d8a5142bb496cce4187baa8c98da3be1c2a262967d0352294524e6b0195f0aa27e87dee9336f7cebc41a5214989decce133f51fab93e9b73e13183a1f086a2be993c6ff2512a7a6c48422a62a98f4129e5b71018b9d68843c34617953ea23e3a896b0cbadb304c98092f854d9cc3bc2e32ea7ce9956e931ce3d5705d3c21e1aa629978e61f59fb999cdaeaaee2a8a058573224923c7a3bfad2c9b50a2670a8e88e29c39e924ea641d2d2263e8b215428e67b8750a39ed1314b0148e05a789e3336bb0b4789e23993d3542eccd015f514e6caf710a8a70e5150a1d9a6f249adbf))
(br 163
(pk 9 28 0x255359e8dd63e81a3149b3b3d88f4253e188472fe4856299082b1f07cefabddca296059a8128eef2ce51416e2a124fbbe3517022759cc13f2f238af6304c72113acff29502aec7afa361ef8747b44cc3c5e4215bf087c5744d672596e091869ad1cb08fa09aed9d927e6ca328ded2aef8f6efa1576f94abade5664aa58923bab8b70568e4d0c447a1027378e084099dd66bb8165310818730a9bc728a3daba78b332e20fcd6ea96db6ac66b4f4bc72f92efc4ef0290fd63bbcaec2f4f28d1d2a9bea0fc3f9a79c0a32397b6d8252444e1a8847e47164aeb96d80d131e7beb36631ec9e29a687d29b5244964e176dacd1c176da260ff7d2c173c925938f6a2bbedb1240c64af4306598cd6dbd7083fa1c2ec8a14f0f9243a051922c50a38d48b15a8d76bbb1efc759a20b11399f7827325884949219c572cc922b40abb699c482679c530fa5df8252825adcffa0c5ee6c74562701df9ce02816bb80d43759433f57a7c3c1c1a38561f029ec6417a30580c5e39d90e8f)
(pk 8 38 0x13c0abb11442cfb6db43cae526b132b4df6d1c8d43c0aa6961d653d2dff7e4eb23fa15db641e87378d5b7ccbc1f663b9244b4c4c4833f4163229f875d9eb6a4db2b327874830590d1dc5187a9b3b59c6affa77ad4c9450afb8240cc4e28d2c92b50ef9a649e2bd9b3cbca284da30e8f7127ad4ef0afb81e963138f01b3e8f64877bed0792f3f43aec9fd451cd67a1cc93bdb52aa98a388ef701765ec36ecbc1712f02be41e652aa187e7d1442b2bc2e1f69a4c4bcc5bd19ec5137d42a66ce790d1dcaf49aec871d7827bf71316b412db6c4e8e3b956eeb24867a90edf9b62fe68e418ad4d94995c868adc9d8b219d663e99306a47e9cdd4d954b5a2ba88d7dc576c8b275eeb5ec9a3b363bdc93dfc15490ef5b2b3b56e29a79271d7761)))))
(br 100
(br 98
(br 151
(pk 8 30 0x2f44ad5129ea49cd696fb79b3eda9ab35c96d6ad7fac65742874492ed79d4b30dae56af71716fb212cada236d2dd2d97b894b9b60d097364c12724d173144b3f128ea98214a12c4948111c25894286d2e3f0153e2810d1536635aa31315d2b34d1f5b60277b6bf41b0742e121cf6dcc7dd5e7b934526b1ea2060f07fbddc4a05c494675b5e64d57837938b94ada1b3580a74d6f152d2ebb827dcfd0969a9764a2573bd6b9fd312a5db2258505c157da1d3bc96ff98312c179ad358caea3b103763df36c79b7666dadf505c96032936d2e6d949edff21cf)
(pk 9 24 0x7fcb2ae4ab501808a4f57396bc56d2da8e68db14bbcaf5dd9e1177d1335a64a5cbf1e6f31decff9ff4d79b2b516395e96b19ef664d03364fd84257ba885b8f4e83696d9db3ceb32b9484b8a96397450d9ad20ddf5ab08963caf51034de2e1ad30d7b4b853314f7d9778531f5df85df28b0cb92e5938b8e4bda9b3b67bda1b624a585263e86494cd2d9ed3ab95112a6a4d2ca62272bc0f51ff1b2e4063c1e05dde520901cd2bccec7406a52feee7b117844b8d639a82c9aed889909d76889853b69bb2393fe60d169a1d15ca4eb528add96397f1a0b2afb56708b77bd31cc7eb76cefbd8f81f4a2fd16590fd350a7afadde66b5d1406338ef1d11784720eed215d344570f7fd2cefb0874061f0f93116efbda9fd97e26b0534b267a595ebb9365cc398ffe4d1e798892e7e36a5d112f1d6bd44bffa63bd946bfdb3fe29cd3a8f3d3dfb9ff1f73e7fc9492a97fd67dad07e350ba667873304067ebee1b2925f1d7e57a5aeeeb439a912fed0a1d183fb7b8f889cc1aa444e6486c3ed7faee05238673ad29ab977297d8af3a67c2874c1bd2ee22fed0b7e2b87f0ffc614dea4b23925a6051eea4b6b342874a67abfdb87))
(br 82
(br 125
(pk 7 21 0x2f28c9d2c6258686d9db3ad5736d2c1b5194bfe8d30b5a4695dde3bc6f4f8fadc5708c2d8983f70bf1cef1f4b325bff4626ffc44cdc6a4ba5bd8c19ba8fa44b9bf7c5728a03290dc5eb60bd2db6370e3bdc9392f92dd6a4294cdca35b28651abb06d6e1ba867f44bb386eb9ff96af786c79a6b4d6356d5aa35ee0f1d1f4592dacc9a5261bd8dd8404de2f0b)
(pk 9 24 0x12894a19a627d93585d2f8657937dc6a75a979328abf51b65669375af36274d2262426756812d7b0d4c35e240c67fbf73fd8424be18e816e2386fbdb0dbd916ea3c31f8752ed69b657519490a1b3ef6c921d0bdf27b5a9c91988e9af2489af777e99a6d683bdf61364a4e8ba6736412a7b661ffd4a7233e1a9fb6c92b3fb1b8a4bf5152ed361013bdeedade69c38f6253f128ea5cc3d92861d1edb3dd0e62a15a60334a1a1cde92799370c13f67b6d9bc2e5cfb8898da1c052ea6439ee3a64924db49c859a1ded69bc06349bf65e3715ce8a44cae5e2bffc85873885fec5b60dfff04c343b246b462735b871a7e0bdaf112a7be1b9f71b7e7d80a1d76f62bafd1a50fecc344cc54b8fa261bfee490f4fb06efb1c938dc3cae6f05cad034d6838fcd7acdc95cebb4d0fe97146a1b5093765f652960ae6a112551afc7ba180683710845c35b3fb048e86a3714b652c855abadda7dabd26020a40f6c6d9ba659))
(br 178
(br 42
(pk 8 18 0x6f1f1bea68d07484c77863530c3a3c4b260f2ee3fb2069b21edbd3166721cb7cb83e69d9b0809a6c363bdb36be56252751e06f6c3edade0fc39661eb550c77e1cb836028d4b8a41a0f1dcf0bf2b0ba76570f7505f3cf99a25c76973ad999d8f83d5e19ea672467eabb10bc16f1f38d98adb3d54aec0567a67c86cf4df77c74da3a8da5d29a27b30f9df1d1294b8b2b0755f0e0ce9ae293bf4b)
(br 58
(pk 8 22 0x63b3670bad2980e9e78ad3ae7bbccf2934d35453ac98ebb23e2b5bc4dcf0fc387474a4d72c9d454ea34df69acd861d121dec356b4d626188884f76c4b9ba1dff4695dd41a77d8e9a12a9710292722c42324039ec34d24eae37469ea59d5a6db1e30ab8796ac7efb6dd5777b072ada13064dea782ad0f509eb891677ed44bc746dd837113e21fea1e5738c39820ffadc8ba3)
(br 66
(pk 8 23 0x5665c6ef051a70dc3549b784119d4d256935fb0cbccf377fd771aa34bbb0ca56629e130d732643a1a618aff539a50d9f2e1d0459e4376db261b6c84ea0208c3b3edb36f0a74112be0c8692b5fad5529a93d356986b52569321c6ec34a1ad535a857cf975dca3292d4144b1b2d4b0dd90e8ae375b0dc1d123ead1ada13db0672782ea2904ed8f0a42e7799bad54526a61bae52fa99e295fad4b6b32268d0fcd36c78de4b970cf971b8a528969d4b86e727b19c371f3a28dc38526d8961d2c89ceaaf128e89aa229120941896362135accc1893a581172972667faf04e9842af06c74ef00cbe183c3e948dd45f90a5e0b6425e0ca2b4dff0f9a4dc25dc961c2f1d598d6031ada36a5cb83f67bb)
(pk 8 23 0x610af9e61e38c32ba5b6ca2907d4c36b44ac6eb30ddedff2ba502f0ef5ea1b6d3545c90e9451f077a39307634f3fc872509277243a2928a24c7609e721a35b1a1f2943adb3bb0db2e39e1b8e74cc34f04d68f1a79e253b87fad0756f0c6b7e219cc916fac9c684cf38c3877fe75e8a10848186e28bff1a8d85326eb4a18afff4a67896238316c7275db7fd61bc13bd8a6196e3460f6c786f7e148a2ab96c36931b9ebd4d1a1d6cbcdc47c1ebf2e75b21d5db7e55a07ca429ffa5da6213a8f3af5a8dbb))))
(br 66
(br 202
(pk 8 29 0xe1a7e9d384d6f31f5992c2e577fc3d720f859519fbb66b30812b8854cdb7fc2e2276ff5dd662b8f9d30c286b2e0babc926d8a688a6c24bcf986fd1ae4a5c2ae507753da768a8d42c9cf05277157774accf916eb9db4a651418b82efd234841b2907cb25df6c127214a8a49288d4a2abc4b87eccf059536d808870aeecf9d689251ba61b6522bbda8624e1b9dfbfa4b77fb30d99840825923e094b6993aa6a114e144b9715d853a0bf6cbae41f0ce9dff92edb2db3e2f5310aae5322716c9d574bcf03ff697bf87)
(pk 9 26 0x3ec0e1ae7a2b96d1652e7dec8e4fd1dccbd6e4584f8fb0e886c20245b0d35725eb7cecd9d5b8a189578247c10d452263062ff3f59dd98a5cbd6e9d2bc219455cb0d44ee0ef34cef8a3a4b75ce3e6da183e27c1fdfe7dbac989216f9f864d1e3b987d161a7728d9e27c2255ba8672313891ad2c8bdf693189c4a591644d434a671dcc51e19c879ff0b7870f5cbec89bcc7c6e09e09431222c247c1b210f1cd704a1a1df61f355316a53129a1f165ebc0f89875c8e489fce189e861f7ce39123b91354ceb96dffa74944084f927d6abf3a9f436c21f61c6a113934485b4b7561108e49389c37873157e6116ea335a263e712496d94ce37cd4fd0e4793a614a028d2b21e77322d4c2533fcf8613e5b3dafd844287ffa254d1cb0821dcb6897ff5f3924046acaf64ffa6c84aff13a8a3a9373d4c8b1a88436b97fd67cb27ce3fa63fea64d971347ca42ff5144ba21d1ff6117ad54573d73c4b1bacd45a625ceb09450ebec25e78f9d67318cfa987ce429e7913946af7af083572107efccfa1873ec4e8d8254d352d2e57e19df7515c48ff9))
(pk 9 25 0x1a6679b98ff27a2277e438447cb183f83714b8d6e199e597b2cc521f28d6337307ad04b24017a9b47f1d0a21325ff4927a947b5190ff2c325324ef3d434b18dc7bd35f8d6a386f951ab9b2e2c23d4a44c59ff8571f275b2c32bb0bb824afaafdff2dc3da33d992a15fbfe19df3430f164ae629fae4944e3fd3f73ea4ef1676a26bc6a7ee7218aff27cf14f0566384b31bf30c6e1f0f7cf133e5d4aeb1927062199e04f59aa27587286eb84930df0d6ca2cfdf9b4eb87b6a616c43306aebf353104390c0bff55a0b91170eaff63e29cd6980a89f615d5ad345a8a29ce88b8503ff6ef3ec05ad34f1c67a26bbbee5cfbd93ec16eae750214bbd6aad1d47dd7b1c1f2c9d74d3a85116fb74c99f6a6975104cdda226699d18f51e17b65d4b57783ff67a9d07cb26cbdb1d34fb1fb66983c85c50595eda0fa257498966b1c070e9f03)))))
(pk 8 27 0xf428c6af7ec9b4b36a3b24f98a44dd2f6a13cf891c06fdc6fa6d4da6967b3dd5316addf64901b0aee518f82cbc6d2f1e7ee549bb312b2e28fdcbd527aeb44beabbb8b3bbb1d4ea3660999eee1222b08faa9429e5f6473aca7bcc924b819f63e090b2f1e9dd28e6eb2f5ddb612c2eb5524a9d74accf6a128cd4d87d430be8c920b0763be785e977585e960772a67abac53647027dc164b4f05e18dd936421e8adee51bdc7d36f6092a47c54a4fb35bae4d6c2852b88ada108f768fb4dd2b3017167a549502a9f9707c5497530e42ff7a114ec46794c94bd3ce4a39b8977b94c24a347610625e25bdaee0b2cc0c9b1f07c7b4bfbbf)))))))
(br 167
(br 102
(br 133
(pk 8 30 0x43d70e6f1cd548b25545fd9f190d6af86156883132debdfd59f37cb65fbdb2bad467e019a1f04aab13b924ac0abea388e60a2c6af7afc64af0764dd3eb132f53f2b8542b2fdec6b895535e5cf39d3fba9c4de9374f90757589e66f6d99a226ea95eb9194d1f065c337caf67d3ae96b9ade8a5dedd6b90f995ea4d663355f714dd6b10893a39bd9161f09f2bc53c304c1f935f0599af7216a8eb0c4c123b6d0a306fc32aaf7cb447bcb8287f2c782555d69265a7453144b73da9a3bcd966b59a5288fb3aead730fdc2b329ab6ca399cae29bd28c98f2d87f7e150fc7c53794d14d36847a925f8d)
(br 119
(pk 9 31 0x24a3ce93b44cb7e555f11efa0ce9ed48626f4c47a2cad675f445bd6d12092917f6493191d06db5a7c52e1ff4c85bf87187463ab91a9ef2997695d67755f99494aecad7e77ace1f59ba7647d256a94e9c975513bd8a0ef7c9d19297581d9aa2f40a57def5ce4e3567cf5b3ae0e8d85f1d871bea21d6cb31a865c0e92c99d67a26de8ed124f646564d158744361d852b90e86d66be9bdd4c589caf970a4d5d251bdedf28f244d959251d210fb34bf28f2710c383ab314885721b74b929a351ec3997f21c65b3a7ee7990fa6329d0a8a4a3d94863baa91946f228d24e4a2d72d704236b932fb08668abeee48b26b3d91f286b7aa75b995ee3799d328c64f47eed37a619966bc8a3948b39293362fdf8f25112099b850bebd4c64ac8e21712749891ba9ee24897cef977cacaa9bd93b8b42094db299f1c921f72fba52afcd34d8ff465cf71f870421d989f92f708cbefb091ddebaa84add953)
(pk 9 37 0x517567d36d9ef83138e730518889def6bfe8c5bb2d1d363f2afa698ccfef7b8aaa57288e7fc31ddd6b6b6d3a3068ec332941e3aa18efbff5183967e23b06977b1863db62ad129a5477cacb016d714bfb83c60ddf1e65b5f6dacbaac596d92b8fc4423a6cbcc910856d750cdf7b83b2ee29d77995c57cb60ebec3047a57a0e9eeff7e61e38c31da1439e446290c715bee50f2cbc2f234e9729db9c2fda3b8a3f7291273a57d6d782d7724d6ef6a192a14361d5f87d7c2f5b0bce91dfdd1610afdd695ed36387c948b097b0e1e596292fc3fd89452fb2f9eb8b4f6c5fc321cfc2f14d96fb1bfdda6db226d7656186c296d7f0e5f1ddc587943fac1fd9cbe9d6ca54ae262e935a936388dc4d3c36d0ebe544773cb2cf4527b50a366865871134b8a71db67f7df585690d7d3d4eb64a632474d97d1ac349)))
(br 87
(br 166
(br 145
(pk 9 30 0x1cd0ab14baa442f93bd727c8bee2f71142e47664b28f20fafbdeadd07cfdae17b1c4f590bf65d4f146eb4aa14726e6e2b4c4a669d04a888554859733fef5375263f6bbd05af44abeb94d74a75ae125d1720c338fc8e934901273eb64f927c834d198c72f1f12fd752fb3d49b5d36c1f505e6b897bbede9fc852eb4fcc9244dd536d797ff8e3d6228cbe5ff379e5363f23828fe0b9e6eb5c423323a6c9e75e32ca5dffbedeccc674dce5d21085fdc433977edee4192f720629bea936b8892ea3ef8eb97bf37f9eed31fd39dc8924b5ff6241b1d949ea2ee09adcee09e70a49eb74bfecc677a53a2cd1316b8cd3a7b3a63154e78beca933fac59f02a3133cbc93b5d7ee9639247e9d3d8fe7319aa88a9d8e9114e6b616ccf7b8e65b1f17f893c5b14ce5c85ef224957a714db2777dd4bbbe0f96cf71c1f2577dd4f69ad72fe51ea4aee60fb89add3a7b4baaaee6c9f24814b6fe4ec830bc6749afc09c4fe1cc94f73a68d55f4df0b89614e2041f21008d6e45cf9e9854c5c40ad9c5fceb4d82873a4dd26d2af402f63f8ce1ce244fbf3aa76ca9391)
(br 125
(pk 9 28 0x13bea44d9f61992f9e3483d9d18b69d5e9365ba13d895ac7bff13fdc4a75b8623e57b9b5ffb9ccb4f8f5ff19c6bd730f06779864af707cfcf5ae028d23467ea50f13275cce12a68fcf6dad7462caa264d6b3a752e85013314387523e70ceb426e0f93c1ff7239424a2af913d169b089ec4bc7a3311cfc3d24150954b3e6b3d9ded7eb0338742463d64958e386ee23dcc93ecc6e9429de2622c8938e167fe94262421b8ce1ce69ec9d9e9439725dd7441c6e5290719cbd44f604eb4d7fa51b9ec786fae0c8f0a809ec9e759bb89252ea99d3af0dfc3cb1c6b324f3af23b6bfc08f52add0ada333ca8528225f7244c851a8bc5a1f35bb0644db544dc5bcc6a99c6fb8894ca9f3da89597782efe250b87c12da4aeb36113d4b1cf65b1fc7afa5cb582a9e27f126bc83e739641b87c29ae311ac66f36d9716cf66b1e78a858fd617973d65b3bd2e1e33ee2c4c9fd4ebda27468a359cd9f61a9f7bb5fe8c58e7fca1d562949e17133ba45b7244cb1319278b66854117f03748d079ecd88bba253d3afa32ee383d6c4a85c32498fd65d7b2989aebf89233804859b27b69064ec8e5b61a3788c1d712e591)
(br 175
(pk 8 34 0x2ed1a3f6d704d830cec3089fa995de2f304ebe6d631ddc4b1d09630ec7e359eb5c0545e4cb8e1cd45fc5d7a2eb13febe16498d1c1e4c4175c8e603d204f810e63c4520d8eda62c97dae54bf8fe132ebd239ad1311993b5b12b3fe3949a84f660bd3af63b5dd43d83f900bec5e2142b68cc645f9bb3856516e2c7715ff04b25d4660c4f542519b117f23fef4705957c8e9e26efeace4f42bdc730119df8a11e952dae9dec72b2e279186057df224cd93cd6bf116f4ebcc107e0cb9262b9daedb228d)
(br 180
(pk 9 31 0x1afa9e86f7a6651c2982977117cdac41ce4a5691371bac3655f1d6ebe52a60a5c3c4cfee3d1aceb8be8e42e393ad73d91d3c4935dec886ff2d8f3af7548d1888087f649e1acc619cf956e2626091d22d71797c229dc1922fbbf3ec64a34e8c9ac93fbe1ef2bbcaa65853f12baa149d972fb9aabf9861acc8b29e49ef91fb4cde779ecc11923afd2e2f6b8107f529ee42262eabe8b59f6ba452eda2f6380c69950afb4eb869eb0633b39867f7bb1d75e0aa59f6d0cfecf66e7dbcd7d062f9d364f0866fb925f73698e67c8f42892f9279ed836d917b9bd0619427ed9f30493b5ba5ee5b554e99409d444716b4eba93b1fd1cf69ff2f6b8ebe5c2fdd3732f7d7e419af221bbfe8e1af29ae04fc918d1273d7dd9ee738854b61ea183b5880c4f33cea6750b7586d713be7f61ebe053e71c63dd1237b8bf9c4bf946f48a780a793dafc776520dae65b3b897cfda65d49eb)
(pk 9 33 0xfc7531bafe5b48d8b1ceb749be1e7b1cb1c0d04cb6bf519eace917fc0f247a80806a804735cbf9d66694b62496f0c1f1cf8dd2aebaf8135f8137b58dc474892fee2068cc497abe758b2e94287924ad39a5028ad3f0969876023d55339ea538811bc844a1f9f12fce64fd264eeff7508370357c2cb6a140572c18cc851dc0a8c583589de29fd32c9ef720244e58a495a53130be50ef86e930d6cdffc6ea3567322546a44434c9a673f015c9de60b5fe382114ea520ccb1aa17fc898bea675fa4dd249c33b896d679b08d1acbab6a532e264a6d42eb6ba8d677fcf619ca7a46a85bebf63bdd23df0ffbfa5c5942e7cebcacb069d5f9bee2a163b0c5f1e32b3b8a3346859376bbabddad0ebda67c7aef1cc0493eee0ce8fe8bf72050f4ab10898f2244c9be24dfd96c2fc3f904aeb6f589898be47d9ab6f99c5f73a0e63ee25b5f08dd277be8d59ccc7ff0f3e3d7425d7d8ce6ce38e17d287df3c89f38429a9533b74db547335a154a7d9980bbe8d59ca99120dea4cc16bbc848e9a754fa4bedb521b5cdf5ce32357b80b8a33468fe6e4697b8ba9dec72dacebf470b31458fcfe0ecb6f31c81de3a6c7fe3749bf949b5c8e8d4f)))))
(br 134
(br 145
(pk 7 37 0xeea377cf649f55f7428859f1c45fe6734eb7fcb95e17e7a6d9464d326c7f59fd31a8ce15d49e79a5ccb3b74d4ac5739ecbe27df42b0b89141fb8975feb34ee458cd9ccf32f9685ad3229d625948c4bee9754fb1cf612471dd9464142fcb8b43fa24fc477f33cf7aa521c8a56c5129027baa8bc25359f250cee2cc6936d1f1fdee9163d99d61ffb)
(br 125
(pk 7 28 0x6a85126b323fb7acc8b2d809de7a4f75afa7b07e2c99372147397aa4b91fe8bae4433b479a174d18a692725602790ad7d00906beba8b67e77d129feb16f6dd09e12d6b31cc04f4fe44c8edb94ba521fd7257b68b27ef904991f16d9649c8eb3028eef9cf5d78e54acc3fc4eb3ac79e85a07dc9141d9f6d77c593d14b8b1c5eeb97)
(pk 9 37 0x378042ddd3bdd5227f096f32a7867bf4432aa6891cfe77e1a437992767ddf1703f19a2c7486f367d2285c30f3bdd5533a2c8bf7215842e516544fc5a6a6535acc59fb30cfba2912fc68fbbab91955091ba4404591f2144ad2bec8e9d61a345917ed231ead64acfcef4e9827f04d6222aa90d0901bad30f1cb3e2f5096c0af7a449ec7eb2eaa5b47f44c3fdc5f03ebe7fc45f651d79fc35ddfb0967cfd5275bbc4b2239328fdeeba44c95a74783d1896cef17a3923df0bd576b8894dc938b2f630cba3e8bec41d73862e512f28bbcbad6dae22ca36691a619fc99d417f68cac6c7699464b4415a7d36e1a22d495f74f248c68fc593d974bdee42a1af45f28fa9d4150f7abde8b4de0a3141b7f93b3611108e622d5a32cf8e562053bee625951985621168e71e4ec2b063d037489b882a7e75f7c32f6473adde7597923728d971b44af4df6159e43eb960caf1df9406e913041bd65ba12ea6532c34d87d52fb6397e89a68e9371009f8f4bc5d1ff5548bd261257ae45942879ed86cf8f3bbcc1657db8f58f7be653d6d698fd345f1a3afed86d308b1c64df2c159742a041e68d83bb45df67df65d7149dc83e5929)))
(br 174
(pk 9 26 0x1edd24fbbe7f59b899fba121a8e6dff610cf52947fe1ae79b239899c93eb9652d9ace2b3f9fb477fed24db221bc252abc5d09353d77c9dbe71338adcf622c387e567eeeb3c2e7d92e7c4ce6db936b79b448833e71344f391010252acc93e44dd2efc3b4cb43f43b685f3b1fc0117e93d63bfeda12917ca8a1e6887ffb8b2d223301178defca21fe7c6867d07b6a8250e49658fd8e3effe4a5a518d5548c98da13f75dea3f192ea4f99244dee7f1ec38c75d8735886ab06438896c7f5dcf2ebec8a1d70f573e7ffbeb33ec7974bbf66e20c5b679744f9254275eb2d191bb658e1219d77324e93250241ca25a7490b3eda16b5cd293ec74bfbedc345ccff5b6a4d9f670793f7170d60c93eb9759e927bafb2f9f7ff4d0fdfcebd2ca719132f1c7fb387f7eaa932c8f49b653f2f9eccf2f05c78be6e75ff9771d7e4d8d36c89b47b3f63afd2b0b47efe658aa957f52c1368ce2ea69766f4c73a34fe5f26dbe885f8d54bc9b5ff9315)
(br 182
(br 115
(pk 9 34 0x4bbe5aff0f2d8b4050e42c8f3e2b869ac0a4ae14661f8f2aad8af02643f39ccf4d14328b2168d88b5bc242a0e73fc3016f0ab31325b30586a2799ce390adf3621edbf5fe7ba2cd64341d81ae3f3865245ce1ba4c9759d6b901cf3d65165b2678a8b445a49af71170d45ad5b96d878e1de5e33118b5b990ca314a95f8e2dc5a2e61c490a32922bdec87ca65a91ad5233c44397844f6854e9de7e178fdc70c7aca3f2c8ec5e111a9bc64704b62ca8c86f9a0e228b4eb99c259f589921e7a1ccb62faa024890aea630e4bf0d33d433f32487ca0fd5e58c38285e243cf5287510cdeffa05638cea4a3437e42df9973c341f9f44c74c39bc5a518abe77b8cc5c4aca5b12c3a482e1fdcf9a724a94b9690b36887f50a25b964ed33b3e44db4ef63925e69736d119f2e49011964f8e677c39c358f948719265e913860ad87ea29ac7ca8517e190e21e9f2516b0d5338b2cfaa992c1d4a696d4405f22f02f19b)
(pk 8 28 0xf34da88bdb5d47fc64f677de65efec32dbe536192ccfd0aa2d97ca5d523db73c6b8b8bdd4f78fc2a6b3da6f3d26a96d61e561a14b6a9cf7fd44218b5c433d4852f6d6cbe4f66e3f8dc9219ffb796237bf10b46a8c33f1bbfe657b67d9c2e72b5d671b85f866f1372aaace833f42a5d260fa261fc83dedc57e498d26cca3de83f7142bff58feeadaeb65c700260b69ec6e7b067b7c92b7117aaa7526975fb1ccb44923775e58a264f5342b5fa1596f94da4d06ca7f751974b5c73ae4af117862c8d4a30a6f89222511652f9ed93adf478f6cbd67575e38ebc2bd28f67c6954f7c4ebdb220f6ba6b0d9f6d5fa4fdc3fb8fb8c8cc9217125eafd0a9b7fc979d2a8933cfcebca7bbff665b0187))
(br 178
(br 155
(pk 8 22 0x3affe77c4a63cbf59d66a75bbc37a925e4d54d7083d72b2339e04f6fe3fb4ce418f008c90604faf0cb3a185fd720d52f4a2ffcd33f6893ae54442e916eda099bc3fbb82cff597c6489d36171b8b660810f07bd22613743bcdbff970e725ebffba422e8a32e1acb7ca6cf6c7b32cddf67eb9d2c75d59a79d671d7c9f0c890fe75e4fba49456a33bc64c94d84acea92ef4c719ccade6123326193f585ce649c2535aeda7abe927d72b63fae8187)
(pk 9 34 0x2b6ea559c7f58e0ec8fe665be5be2671bfc344abe3f91dedaebf4d927d9f2760445e7b3a7ad63e67cba66cf3d711fb821738fbc7f4ecebbf0df6763bf9a7894f3e967afdafff0cdff67d9e9b3257e77d4c39d26fb3dae838cdb42ea93bcefa564fa84c87f4ec0b0d262445f4ed8e324dbaee9e6fef5e2b47382cb8977f30eea35965f27811aff8702a389db0ddf4a16bcd361733d770cf905196f1fece37a2095f5bf8924478e91bf7d6d41d9e2ff37bc25ae350ba4c046f722533debfac0764cf05dfdb334398aa8dc3a97bd42356b9868d476d17946ce49c7fe251935fbadff0bf3d0f9428abc942b676be944b42e54c3a0c099aececd76f06be50eb9c66ebcf8738ce5146c9895977c9bfb8207cb897a91fc7a0c3390e739f3dc133f5d266a211cc1cf46ce9a0212f41b87e18423adc6a09a68cd721edb74c3cf499273d43ad87f28ffd0719acecb50cb99f4be78dc3c67c3b642184a5b3))
(br 164
(pk 8 23 0x124bfc7e6bcef3fa5c522c80b8a8e239fd82331306cf8fe52eeb7026a2775931ba7fe88e942ffba2cf28c8785a924c6beba4cfc338a944729197c5ba396767728c6bde6b3251d6ebea3aebde27d989ce35c051c6ef35d11fec64793b9bfe749b265d2933e94e9da4d6dc31232a69d6e9b32cc8fcf2f37fd32d3187e5216f74239dc75b84c1ac9d6ec359b3b4a676ffa7399f4d2520c04521fdd12cb93495d326d78d7b0d26418cc5bfde62102ac6565ff465d6e2b3b2637fc761975cca9398d3a9112a0ccbc34cf2c8777a2394ae82b2ff0a408341df2dc47e3230d4d9827f1ce219ff0f178fcfe67e5cf2eb1b92f745938d9974d4474abe927861d6f9dace263e95f)
(pk 9 31 0xb70e7a335cbad424d2c8f6befb2cccf2cffd949b670fe25726e07cec883c7cba7cd2a315f47e873ac199dde9fce95f43cb9d5632bc96c43b8283de63f5b15ebea630121dbc4d2c9d4a50e6b011374eb19df857df8a4033a01263c32775c6e1ce3c354ab306f0fba28e748b15bb3cc1716bc0af7a6cb5cc42df9c2d0ec2b21f5c5f0bcb7bf2ee5974d41a378defeff8cd9c5f35ecfe916dd6cb0f7dbfe3ba8616fad7c643317a4bf7c57c39873487bf0f7397d70decff20defc9d028e11c53174e1a4dff3bd98d0ed77d975ac6a43d98dc9d4881153752232f47fb389a2936188453150c6a12e1ab9dd4b6b3359de9ad759d7e4967a5e885609a846e5f20c0634ba0f6e87bdcd3ee63fa228dcfe5d5ce257a336ff3530cf22435939d00e52eed32ffc5936f5837a8d260d6190d256ffab13c815ef75b2b2d37447e476d599699f4b9adb5669379a43b912204d65c9beb8f5942fffdf94435cf3d6d1b92c68a8cb1a29095d087c5)))))))
(br 97
(br 166
(br 145
(pk 8 27 0x114945e4779f315b6778e61ecdd128f983375aba63785c847453bdbd540b89f20fb99920f8ebeb8bfe81577326379a6c66b9fdc117ba6c047e9e3899a8be424d6e116ff698048d99d0a62bdd6cf700beee1aa2854ad312998738c4795b7d924425feb1923240806a936fe856670ce015b00f52ee3becbe472772ad777c0477599c8ef74f5b85e940826254f8cc3e6b7758252433a6d52213bf3c7c9e7ae865d7b4890a0b93c134536f47beed702ffc7bd5bf)
(br 125
(pk 8 28 0xc9d7d75a26748b3e7ada36ece831e91847df5cd48cc6907022539a844a3a9e76bc6b8b684a79164691a94150202ef34624fc4ff729f1face64b3b8919793625797bbe48ed76196e86025f245d197f583e54a79e5c94d8ee7ac30091e392446a7a3119b6bdd8e150fa8c924188dd663bd7b18e4183980d193c4cf725e7aeb128ce8c4f63da1a6dfc29f3f11b338c89df57bd9d427f758546638d6bae7be39bbc16e3bf56385feeb1b5fe43599d4f8ca3104c4675a94d9d79df74237c8fdf3a9f325433d89b5ba33058e778c91d9f41db49d92ace7ad720dac251f3a57ca1a2f7a8c5d4a1b936ad8b774857f0cfff)
(br 175
(pk 8 36 0x365e8f2094f33ff69b196da8b6bcc09a95d6ef4fbc1b5fe94053d398d68e647740986479ad6bfc73f7215d79c52ebd0fbe8f7434f9a14620954c5b239889cc902844e649db5dd586ef28f1ca9288d65b61727959751cdaef4129dbf824ef51b654464ebdac7f1181175e4bb362f2e8f63bdd6c7fd3d3695548c87a4be625430ff7a9365d1763d197479645d9b07a79deb19e44f2c809acebd8e09afa3fd7b0f205e6d93587aa5131c53e6c4c4605ba32568267f63b4c1ff701e20f7ba39c517af975a651122f5f4df3f9362e47492a45edb513593c7b1e027e58c06fcd37bb5cc76634289364732f5fd9c04b5a95d6b44eda6b6b8cc595f9d7b1cef019108edf39f3a78cd437a3bf06053ece67b009fb868557d689d189d7982252791ba8672d906d72397c9dafd678d)
(br 180
(pk 8 26 0x3d8f60c25359419bebe8f642952d9575c35949359deda518a3d73fbd28d2ba9ad0bff03deef47ec1ad65738832399849c1f583c73bf1afec04492a5f6f69b198d77e7b673fe7a51c297d49c188ccbcfb6991cf71c4a0ccde0c91aa5b04eb83fa8b758cf413f6c75f5c4fbbf169e405b5678d20e2167cf4041e4a28c7cdb8b924fdb2d8f74bd67b9ac9d49266d333e5b6b1bcf65a2ddce12cd93cf3b4096b2537813938f24fddd)
(pk 9 40 0x470679b0ea6b47cd9e5ee4d873178d1479dbc7fa3b8134633f7116ad26cfd63717fc0a024dd5358aa357fd89c0b1a2b89646dcda487eabe6657d013a6f48d1ebe924d61f33e660f3fa4ddc9f2596dfce69ffd6385cd4f50bbc80fed090f35fb29f3c9f68b05fe71e6c63cf11e4fd7d63b64925f74ffaa50633ef9d7d1abdc7b6db5f68e9417d718ed5b9e74aba8e08c96ddf019b71239182dfdc33a3177cb669bcc590a8857d550f9ec837dbd4987fa046a4df15d5c5ae471fbf976fc10669a384a53f8f4ab6460c6946d97b6b9def971639e5eebf911eed95563897ccbcd60b965188672d87a47ac06faa663569a5477b81a778b2025b58cba5ed75f975fc85ff9e826eb0288c3f791e7e4bb8edf0253f1f546fb5ffe175f405d6bf3bc331a3563bdd7c7f01055ee1ef39addf638c16fb891c1f2246c98834d93b11becccabd60552ffcb6d74f34d86d71245e057cb4daec7eb3d7ba357f67)))))
(br 174
(pk 9 29 0x5e8874b4590f45c54ef04e3947be0ee763d3e8fe97764359aa51f75f97c124dc6b1d55ee7910db95fba8bdb726235b3532205ee8fa91553dbbf962e43e9ac95443a51d550ddf757bbd0772ea4be0effc5e258dda69a345f49398553a8bdd2fb1c3d2bffd60d7f7443a099a8984a476a21bc2f52056596927d9dbdee9b6a8fb1666cbef74357eeb1cd261d49c0bdfea526da49b38b91d36de85465ff1cf3c04c19b4678a3fc9be711893f53dd7634d9714f2cec6af9c6427c5cda172c997a665bafe4ba4de2acff6a3c4e282dcf094fedd63b4985b45b6befce0a8d52627c156cf98c34a32eb05457d16b8aaa53fa27589afc3dd6ffaad29f791f3dd123bff3991443eefd8cf8d5faeb89b990d7bcf2322e0b9ce05f1b3459555fa55b67b7dd9c569dca28d6f26dfc7dc6af8cfd9913f01a8e85d8e0c4ad19afebcc8eda6db752f37f584a2557927c7466e217893962104da7e66f1967d32716b255466fb75062f4b77409815f9fc158b7dc2bc5a8685c469afb511fb1d9bddf50deed3759b0ba3a733d7b2facd22cf87)
(br 134
(pk 8 30 0x1b411c3d4f9ad3d125ea12f9fd364f850b856cec5a4393d42931fb69a854f7addde95751e8fa3f054788a0aa260a8128a79450d28a4e1d041d48fc546a2e1adf40b9f7dc7a1d7bc38a22ebe95e3569a14e700875f3b68562d7579ba43bd8b216cbe8f012fd104929af4ca9f777cba5da26b017142ab91d03e893dee7305fac022fc70751dc5b52786511fb5c157f5f5d6a11a93ca3ee957163b6a1d9f223794479318adcd64ecef77c5959fd839e98d5ee1f8ca8dd34f4d74efb79d78b7a20ba4fdd959ef1c9787e2a7922d97832e45eeb636b88eb61f810fe685b9e6fa1bdef44f602bea6ac7f2c71747f442b04d2635014f12d992665dd598fe84191f8eaf83af4a2c36bbdcbea1014d916d718d)
(br 182
(pk 9 29 0x557f3d8920b88d4b228e93757c88dc3a2259a289be8f338f7107342a3d9cd709235bfd6654d9c731aa145b5980ec9acfc4adef93de79471c32e6c8ace49bf0d699f1a1e3904df232c7cb7a24918aacf33f0dc57f97d624c785db2cf759effc364593795a7e6e60512688e41328fc953c4a264850a81472d9a7c1f925450651325b0fce651aa7c81713d9fd2a48f2d8e436e955f25902a893b35924eb234991d86c750ddf0bce6d7cb59ccb7a953dacccf8d2ce45ffda1f374dea18b753eefb3d5e6fafa916d88a9ab33fafd2affb5e1c215e894b23e80dd1cc47ffa44ba05c4cd1e3d165440522ef0b2d923a15aecf4908fb425a277ce36959156c809770cd7b3e5a579b4c9fdaf54aae2a6b3cef01239fdb2a1b5f1c0f16506227010cf7e1edd5ff151664cc35149a15b6340f553fa54d6dbbe3980a4dff22601cf2305c3e8558695b6cf2e8107a36a83c2b44a3df29f3068628b647df8d9917a256196dfc6b5b2927e0fb1acfa4db4927aa2ab670e624d56391d45d154367a44338fcfebf0288aef96d670f3604e18cb2b715f48e5b2e8157fa39b3eb30357f555e6876df7)
(br 178
(pk 9 34 0x23574bed9bcd26091fc137fc4a93e24f979de12c77c93c4cebf87087ad7204cfa128bbfeb977cc84a83da1cd364aa31dcdf096d1cc3bd79137126cd443749b32f78faa1bff5420f6e78c19284d53ad3cf4647d2265f49cff8839b13392767a6d10bddf24fb6afd2aaa8e1a9298edabf20c7d3dab263f8f61deca2b905ea4787d2e45d75554634741cc56a4f9ed7f75d526075273ea3522aa0405dfd42daf96addaff4d9ec135f97d26eb1db388fae07a389a3c3b260f4a950c97aa409b3820e8c240d5cea7c4cf671d550f49bf945ff4f2ce1209be40d66775aaac196c5ea149babbc3fba817fe4bc58e49ca2331a31408cceb9628a3528cd2a4f7155019117d42abb41d3bfac53f52eada27cd8cd4351814eab6ff9c7acff9e3868e95aeacad723998354d50116c3bc4aa13bb8604fb5e8acebeaa84a9ebebfeba7fcf6d6f)
(pk 9 30 0x2e8b58ecd6029177d73be5d4de3797546669351badfffb1e115e96ce2d6027d9efe4471d2ecda2ced663a9a974474d3fd11e7a875980874491aba7d076e44bb46bd733c7e19c688c6477bf874f5b6ce0e84775631ceeab39231a0ee76439f4decad7d18a25df6b86b66037e16879ec6f89199af6616f98fa16e7d26305246a779e874a90edf9661db9234fc1295b45430fe77d925cc44c48367cf43ccfd716a1cd791a2ff8455980df809f1df912b79f3895f447748dc76af3cf8a077379319131ceeb89f6257d1bc8cbaf61cd3ddf3f87a4c8e6ab3a44b2094df23a36a59e2351c74d49224c98de7ee2c343bec7dc38840586cf95e1166897ce23564468ea8af86a127a159fc9b7216816d0e77b278bc9a3c13f388c9abeb326eba4c9b127349b1d44c44e84424d84b5de93d77fe0740ed4cdbadad759e346d9b2204c9e2ff3ca6c24bbf396625e50dafff5ff3d88f3c014f077fe2cace1f5fcb3d49ff9511a0ce2526ffb88b40d1cfcc0459eac191ab3b0dff4a1cc9eea3f61a345ff626a5598fc6a278e8f236fc9a8d9147d9))))))
(br 82
(br 166
(br 125
(pk 8 28 0x2ceea7b947a8492f521bcc975ba14c14a4acc9089a87c954c5622554bafc8e70914be0b5d7d512476d189134b86c59a31ad6c917b0e65e3db6851657d0da74d69aea54c5ae39d465b245ec78670cf3421ef652477e34dceb4f7ff287c45b1fbbcea1e9e871e65e4627e385489048f1cdb67b0148826f33ce952e17b6f1ca9779a78603bc73705b99278ddc4eaf6a17fc4d8d8dcf63c1e35af3ab20f1ee5db6121781a31ec37863dbbfdc4da3163964323c5e4ba2691618976c79c0d3bf2fee259ad72681d97f)
(pk 9 29 0xc543165df3c8141b3239d59515ce1b60c66ea7908b5a4d6fb8be44a777da7419bf2fdfcf2e2c3753717c3662d502cd9d2f52aa1b5ca15e080b0648add186e15b67129b2f37f87ec9df50dd5224a60f6cef58d72aa02b3b8c68fe791653c377da8c3774551979d78a3b3f560c7fef946b61ba146697094d9ec2f39efcdb9a13a6ebebbe7b3afa38608529452719b7c3c4bbec94cc6a8612c69166f93c1eb62cba9ed63136965c4b86027797f54be4bbfc88ef8bcbed7b3a5d1a1fb27e618b3bbe6b896c4a59ddee259e143c6ebea5c12597f27b6572eaefffc4d1ebf7d8f7ff1bd08b3e1b33889cebc135508b8b066f96c6e9577d434b944bd1a4fc717db285638e602976bb6cc3912cff66caa8f60c913f19813460b8cec86c66b3b1e6c5e923f9248cff8fe7fd37d45e33f73d93d54ea731f89e049212fb4e96d2a2387))
(br 134
(pk 8 35 0x1d17a540b73df06a91e668c73aa916556d9fbabec01295c8c85eab0ab196ddf0dcb2fb33c2dd498a09bcda66ff71f823550a12b1a862f33fbe55154de19ef34f71d3d879c64a93cea209d18d73cbe51953dcbcb60dd51ce7b5f47a4dfc2dd567a78a33750def62678b6cf60c5ba5d967e0d8bdc509290bd927977def3d8b7f29b05e528b1fd3df6950ea869aef03e89ec7d255c9d69a856be8545af76b9de75ee2a19164f752a43d6e343342145b71a9a37a8982e2c293a5965afa39d621512bdbde67fb8f27b885abe7b8ac6a77832f71e35165fc251f5477d0c89df42b6c6b9eeb5556602e48b219c135896d2a1ee6f44a5637f4885f35e0853d42afb4d875433db6a4d2e8d65e3851cf7f87)
(br 94
(pk 7 39 0x17e5169a75ee4a368c4b139bad2bc6a4ad660232764f79480527cf58cef8640ae50a227259750afc51f79536c37d4eb36930be1cb3f043392acf912a45ef614bce687453e1d6cbafbbedc493a5ece4ba486e597f6587bca43a9704cc16fa8be5c40d4a9526ebeace9e4bb0cdf65919431a79)
(br 194
(br 133
(pk 6 15 0x4aa774c78b3b28d191be679e31448d495eea23d9fc08599a315de4b8cce599b7e3bef6cf87)
(br 156
(pk 4 11 0x33e75f2cb60cb6bf1abbe3fafddeda8d)
(pk 9 33 0xde1e08bbe24e1efc59109add7c2cadb8a4389ff83c5177fd9b8bfff87534b61e12b380979eeffa79469a9b438bcfc921d447febf2d9de023fd9306375cb649e7b2559cef16b3e356d5f897ed35d6344926dfa1cef19ace46618fc668d289be986ca8c6a57acd1a1c9efe1f5a8c4b65c9bb4ce41a5c799325522f715087eef2e7686668b27b012861c9eeb9e0e952189e8809b875356749ce8bc2939889dc477e7a3133cb24a918e57346cac3f5f9be49e297ec32740bbeaf074d47fd259e2f1a8a5592fc5651095257268e18b2211f5424f49944fc92350e8dafd3451c302678dc591594669e1bed6377c7d57987c51214afcbf2cdce0fd9fa690cbe158d49702efb0c53d4a2bf8733c3a0ce1a509f1311783a7d59b5d73a4367c529a678dee477afc3c6e29972e4970e9de953d7d12783abe9d1b3feb6bf17ae7418659ebf0ea6b5c0986518ed9c2f7b28c13e951b5fc390e2ddc8086d7e7b4d61ace37ebee1641b2925698568c5eed74be799fd40ab19526563ff06d9e67a51e14bbca3bf2d93cf5ebe492e4bcc53a814a9ecea7bb38cfe7a4d729b3f1245e35fb04bff34ef98acfc3d97f)))
(br 145
(pk 7 35 0xf609f137a6c733d8a493e3550d89ddf19fc5d2cadad7fff9de79d99c7f4f02b2c4bb8c1efcea04664de0c111fd465193c56e336d7fc6f3d7e5e3fca9425f6673bcd6be5b46466ef93d96c1b5d2acf912dfb9247e2301553550afb)
(br 178
(pk 8 31 0x17c17af8cf226d94da5542f923b094cffdaff0ca2c9ebe8d8bda6714a4c79df629ef0c5f02025470cc8bc52e24f17c3639279ecdf6c1bf7fa8a1cf9a7fefc1efa26e023ebe8dc91aae7325ff444fc4a4aca543651cd987676cafc9702b1b5fbbfe099277808e92b431b629324f4d874bc1d77d44326e3cb9ea6dcd36deda65c89720eb961b6528f462050d4d6f11b0741bdb4b97972525c946366e5cef7a853c111160ed92a106fbe9b020ce2f1314d6db0c0252b11bf506d2e41bbc976cbde7bf8251d6cb31996b9de952da89826f5f42b1680ace36936d713de1a857ea1a69969eea978d28b3ccf9791)
(pk 9 30 0x3920cadb2579bdafd69b343cf42acc593239a696c79ff952364cf6aa7fefd2e77b8ba8a2640b2942c847679f7bc8b276856b85424ef37a8a0e6f8dac66c9fb0f3c044dcea55d5726fb5d54932e67bd9364c15dfbf943da5ccb9b744a3f26fa69fc2478671ceb17bca2aa0f3fa493fbde6407ae445974acf9be5b56475ab94a39c2544b6db4de492fd451a346e19d72c3f6dbd90a2cb6daeb967dd44e8f0958d2a51ea7b6273f0cecb2d947e4f9cc9f27383dbe0d3be9701931fdde4dd910a0f9a7e7f7cb3e7b20efca942ae5d6aaa55ae490ce51c326fe43f7b49afccae692e0f85618cbe535d459554be6e261ed91137866f517bdaecfb6c8b50cf6259728dfbe5c51a936d65b3ece1e79ea26f55c31bc273e1feba5c5ada37db459db3adf933f8b2dd57e7b37)))))))
(br 115
(br 166
(br 145
(pk 8 26 0x12d48df82cce3bb6ccc4f047dc34731153aaa6f83e35e366f81b44972673d37f8171ce3b9179d8d899d54d79c85897d49ee997e3921bd20dff3b53a62f2a8bc75e3e8bc72f528952a2f4899946f217dc947d336713139eb3d7e36e969811ee33514abd58d627b50c842f4b8d7dfb882873b8ba8bc64f4df34ce4f7218c4cf0114a5e7a569c9e4cf6bc39434797824ce3dc6a45a8a521046863d954887aa28550dd2aa952a06f5955ecb1bf124e8e728bcae47737c727822464a92f5b)
(br 163
(pk 6 19 0xf9d66a2cbc15cba52b6a6c6a3fab94a8c4792cac66f029ecd6b127890f5af0627b194d2fa6e89521b1bdf94479c533)
(pk 9 36 0x1365f33e36eb43bb24591932a110ef46c71c92b0761cd8c5e64e2bcbd2ac891367c8b51809de39323bb5fe971fe83b5dccad638454304c0a2f37c95bdc89ac4f29122702f11b1639ec4c4ebd99d430bde77fd18ac60996d3644d5279cf0cdf97e7a738d61b8097c9ba90899553d8b76673cecf9287e1947d6094bc13f04d67783b58c59488dd547701044dfc74b9634b898aabcd73b6d14d462639e6f20c5ebfe518bdf38eec7eb116f71ce7be3ba28fe8e59e110f9f3de562568e5637453c1114625effbacff4db7b5f8cf178b2b187c2fb17fd2991e4b13b17ba261e84c7829466a4df4623d1e2ca6af8bf87d40bf1426c5d2a8afa390b2f602fba6f55f96f889ba22ca68cce51111cd89ba42ef9c05af5f9367ceb937daf38f5967cbe391b5e46a9b0bf9bbd3c9a278df7f87389a2545c92fbe65f5bd28de79d7d4f17de6df04b680895ee69eb77fc5c799ad29af0969f592a477fffdde8df023ee9b51133885e815732e2b21cd19bc7751724f3bccef793dc4a39791e4dc2a278f1fd7fc0ab1193da566ff44c089debc1226a19deb14aafea40ac73df58f2ffad9527a1b286b63fa3afeb289e913ff8e788b78607f51dde66f9e50a0277a5cb616e65d67bcf9d)))
(br 178
(pk 8 27 0x4dbd1b5c80afc41d180ac6d2a8c065c20c5eb91b6d80e78f54c4dbe0da261ea5971c9be36cec7fae948b3cf6bf2d84c38720ac21afaf9c1885c27c05e937e8d5e4d86e884d8ae8f882e71a374936b592900f1b1d095574a9899c8ceea46a133644cdf510e55ff5b89b158d4350ac6cdf09250f2bc6ee92106caf0873541cd883210a341cdba46e8da243f1b9c20c399725e1cc96d37dc439e1af489bc106fe0e797d915cb6ccc13ce41e7b22020597515f889cdb3dc4a93b98f6fa37ea5154b6cd0b7c4022d8dd116d2b19844a92f0bc79c7ae185264e7a1f2d856551d71394861237d103a662af10927084d439c3eb)
(br 174
(pk 8 30 0x1522905ccb799ad37a37085bd7e6dcf31c7af27b3a2e5d111637b13aa55f38146e2f0745d62094dfb1e4447b961e7b1931f3d29442c8b9bdb6fb755ccd8aa1ba91b9e50d0dc955e5116513135de1afd827c5c5ee4a6c4d3eb6d72cb7486c27d523767ce2a53daa875432daf84302fc5f9c29057f7c341d57836fba2d3e20e92b246649f4a875c4cc4dd147faeb572f047da5110a62f04a42f4dd0c2f54ed8d9ec3a28d97f50c94a8e8bdb6b97827d226cf26efc77bad9da86fb7456d9edd4def059e115fae7338af17bec8ae91723ab658995ef9de09beac3895c493982ea326f4d2bc522c81)
(br 134
(pk 8 26 0xd306cd37a6b551ecbcd9a77d1dfd14050adb26c2e5b3cc38846b1227b44650a2fa92880856cf97215a70ede15fe2f2dd19ed10358fa621278e72f842f20dc86cec6f159a62e0ac4afbb4170ace43ce1f4ee454d167cd34c87510f1ccd88a795cebe8debeea172a70d5e30e8b4caf799e490d5424f24f874340d1425a68726993d8543df3b1db275f58e565d472ced62e2a56fb)
(br 212
(pk 7 39 0x2c499c13e959e3e9adcd690e5eff88ab3135ed1381a435c4251b190f359821767c86887462b3f5b9c7a96c05566c9b71367cb20be1c2ff38d784acfb7cdbe71521d9f8ec336cdd302e118aa68c65f5b80ac66c430a96c60e89d34338e71f32b417ffba639c3b0eb2c85c36133a5f2c86e99af0762ff7ce8710b92c363b7c6bcf9f1d86e245afea43159e77d1dc0a8b892797cf2fb)
(br 198
(pk 6 17 0xa92fd3dd67a66a18e4420257a6af82b2bda61d1c8865c51170d53c42db1b34c1da5658f999ededa2ff12758ede45f5104bc855b6da0bd88e4de37fceebcc1)
(br 95
(pk 5 10 0x6b76d2f9e544779a7ffeb27409b553128fdb6c2f10b6d3afb87)
(br 4
(pk 7 21 0x392d139e78e33389b790f9f618cb3b0ecd885f6dfe578eea337c6d2bea473a8cdf7d91327964e1a9d15b0c5cd39a122fe1460cdb44ec34d0d84e586f63d48de976bd345490cdf2bc248b02982a358c9e6bc90e6cbfc9b434d34acd32ff1)
(pk 9 25 0x13e25a2ff982da2c90e9d3217ba287b86b6afd0e1f52359d2d953632899152b1d1dfe4e964048744c07ced10ac86b92350872e5fac6cf43f512891522dc3d1a7486ae719a6be7095795387361c8bd2b2745961b7c4a254e86d732e9a157cec3090ec9d1af1134e4e1d12bdb4a251a967c732dac658f0c2f4b3658d3a374df9c9751069e93a9584192b97390c836dfe39799ecda865b092570e15f3ae8a590e78e5986579d7f6b963b6763eb68662f3011310863fd3786df6150905fef46ecf96c6610f68a412a9cf3ee89a8af510915815b9aabc17f9aed970ca1a15e6afb3d0eb690d1cc381cfcc98c66cf8b202af2b2e2625154d5109d30046bc6dbfc98c3acb087cc257e78265422ff1218d8096c3a124c675e9179ae79b3537d354633034a91ab68af97439be334dd31e09b83654fdbd65b3dff01b7b5257928a599c730150d9e44dd66c351d74b0cf9c36e95b06c79f390a6d19d15208bae5d226b0f35091641d5b149d61e2f2264a125b153acb61e2fa2698ffced1c32a6690eb910a68cc9e9b35878b3f63ca567590a8e70761c6e2c92b69dff4517)))))))))
(br 133
(pk 8 32 0xa71af59f2bd264a3b85da6a31aef42e8b25612f041dba2913a26b889be28c6a8d37d5ef1dc7ac47a5ff7712d8277d5b466cfa209dfbd1093d1090d58cb66b011154c597fd3af3c916f617fac383d364f2f9c8a66789fd6054dcba1459779529d4a9d61def062d34de3944c56990e7b1dcebcadf05469b35a45a15d145946df89e851efac05570c87cb2a459016d7161b2d8e873dbdc1f7f3422c7d0cbf3d4687a6b2e841af2f4479ea85c257eb91e69c2b68f61c85013d9a2c99)
(pk 9 36 0xa1eb6f97a6c297ab3010621f58df614c89e7a1c5c8976cf47bde290e92b3dacdb4b9ffa5c04293d35b0ea9f7142a321a57895e196d6350cf73fbe1ef7a5bffa5ddf6192b17bbc7a1e02970ea86ea33bf2159f67550c18bd633fd21a7aa3cf7daaafd452e6e0f0bf3f2c4bfbe3993dc51f7826f3eb7dafd360ed3cf2e27b875ffd36148ebe6c86bd64fa4fdc6664946f63d94ea8a6aa3eb34280c39d14dc2cf5a1be38ebf70ef7a7b532262ced9ff1e9920c537ee77b1c44375b0d7d6976db5c6596e2112db1e8642a6caf6d9d4dc59bf274c75f9b93d62b3167ec14adbaf0c6be18ca86db5cbec79523d74854831aa6d98d0bff226eb4eb291e99555f4189ee3e1e5b639de3a0e87db4f5eedb3fe66ce5f93aa2a6352bc3e3bfdc64ebd0a0c4f352d732451927c3d188a6257a15d6ffd67952757ed77b7a59e86da332ffa97f4a5f64348991d8a67365b88093d86c72dcd5f1e66d86c6ed33b3d0b459f58ccb2cf72f28d49e5263933d286474f52eda77a86c719f37429a4f718d)))))))
(br 177
(br 155
(pk 8 35 0x1edc52a0b5cacd86552287c2e2fcb9c76e9b5d83ec7a11784b6a6ba9462f4866f88a320cf96418d54572325d212e21a807d2f7109efc4e9371fdb0836faa19a1f6bdd46ea39c6a5b7175aaa8a3faa20b5cab83ee259268fe8a29acb92e20c7c567126da85922a5c17b736cfd058c98b877433ef2e84a69293c9b2ec777d44360b0d437540305e1aef09d29a15514864f06243fbbac199b2eb32b934e67a0bcff90cb1d427b77c5b77b6e1b890dc9e6ab32acbb0b6a6dd4ae9a8e015da83e642f4be7dd60d8eef883dbaec710beb01775efc91c74923f49b64467f)
(br 102
(pk 8 29 0x656aeb5349b6caf0acaed3c34e8bef67928e6d9683b68a66f4e95eeb3cb2cf67ea1598cdb2bf3d46ba8fe125df092fb7a6dd45f518a6a2cee158e1215192f49a5c2bc33adf8c36f0aa1425375cc32482f2db624aaa8a1792e7ef605f2669f845df6b92b09655c97b8a4cf617a9b6c2b1a855d4af1a43fb8f742248f9452e123e86d5466b9499eca6c72b95ec30ac6a1f6d854a2bdd0f830a6978d14e85b775a32255bd2e4bd58e5f28adb3fbd19786659fb294537cbef731de87fac9a5991)
(br 92
(br 115
(br 159
(pk 8 29 0x54eb41839c547e962cba26fc62370ce32d067e8faea75e331b715b53cbd1becb4ac35b47ac157b5f9725edee27b8546a2b1960c50675e5682b6a77baa5338e73d8bcaf32c4f8e42b15f7e53718732db726cd36fab93ececa2ae57d0b997ee758a97e418d83b60b1cfd0aca989ec738eee25375053a907344e86c6ac528a33748bc7d6d5c95e5343821baca7c95f4fd1d03c8da9b6c3a7419d3b5aafe93bb70bf1dd6e27b115342f1d15e356d0e85495f74d3da0f3c462462f748796b137d45bd6a1d2d52aa626dac99898dde0ba56219c22853d93bcf6199eae6413e37d4d7d304a3030ac6f9a95e59)
(br 166
(pk 9 24 0x30bd2dafdd64a8b29b17affa8acb08e93637e1a2255295c6e9ac35f8bdde251644f8955312d45e097abf3ac5e7a45274595b08a3aebc4a5fce87427cefb131b7a24a164361f529373a4ac2cf15f8bf0824e4c23a4ed8985913ef731d2334a7b8727656450eae9acce327aac61c8ce5aab43722a51286ef2596186fd621cfd0b8e52bab0e6ca35a97afc518ef12dc12af96e5536055f8bdc4f20e836055fa6c3b90c90d44060997d8613e792bacc4df1ce2f79c2ce38f51639e49351a0899244c27d0e395197b8873d6dba773c2785c6a947592f1c90d0763baaa7586e385ebc5b0ef2427ca914150270cd2c89756e25c70bd0ef627dfb4c2c0b02dc51a97de4229311e44fba435fc5093f7a9d4160ee3562628cce1c1995dd2125f7946afcad6f21ec5ee469fb363e4682dc7b1bee174383ebeb121caf9e940322867189131e8bdde0cf630671126d6354b1c32d4b2bf06735a9aaa6295feb52f8b2dab6643d21a9e3e89ea26f7e8cdc40ae489e778eb1c3d8d75e37d502a9e1dc3049adab72b5219bedbaab0dd56307e8d440a064d092c8eb29e0990d6dcdf2b4775b00a4f79b134d9633d320c97fb8597b0f69b5571019bc93b3199848152af72dc3e5)
(br 145
(pk 6 28 0x74d10b64ee28d4061767639c2b109be90c219fa838fa7909f0f4453f4641892a8bb46d5145ef6e21aabd723257e4a2df48e8a2928339bed8def705b3b3dafc2e1d0cd45619d20e7bcacf)
(pk 9 26 0x18b783a1216198aa8dd61b26856a97dee0ebdba83b3a170190a13e03378cdd59f1a75a8a0473c4f1822b2ad3018830568b089545cb368cba2163928ab97bba89f09f44e702c397af23085edca24bb6058f9343c97e7928e81d9500cbc721f7e8667513e4a6f0d82c5c1d4e85e2bd60f83b9e956ddd51af61ef45bf4ac578a2fb83b45a60fa142e1627606513f76c0b653500e347ea746c15d50bcf7af11c4838536f48fa7b6995e37ce90d1142ef715e7e8fb6e15b3d72db13c54dc182eb4da30a7b676113149495bdc2e058e97ce2037b85c8b6385536ab94e33a3f4e4e3b6ea338602c3e95a742ed32c88537c2e9e1b69e59d93c6a158c15f9a632bf710acfd853c85ae4158e9c969cd2f944bf7d1d17a4df19062c2d3f70f734a2e0aba49b8dcf1eec1db0e7a8e91d715182deec2ea75e6f24e172b8dc1dda331f0568d725340c1ac85fecd128e28fcdda6db7944cc4dda37c22bbaf04854dadf554534c1569c29646d16ec371753f43edb28a5e3bb1c0af54f4de5b5))))
(pk 9 36 0x3a9bd096217d4da6158d4ad658442fcf378733d3c5fa229a86a8a62561e5cf6db2b92b097a43b0b2ca2848bc958f8642ca19a1ef9e950182d449ea71a33c533273c2b7ad72b4ebcef8d33e1cc7390763d4bf5782cb6dd3c6566db28a5f02c88974f930be1433e5d26db4aa14ae9a8d336a279af0e1b8ad83519572ccb1f05a685f9e578a291e850a935b1e837f74e96e1c87aa8d5082d0a9acf02f1284718d255190d2397e466c97613ac382ca18d63b077e6787cf526e2aa0559a6daebf27a6a44b6856982c2a590c3372db7234ce18f60d65d26db428e494f7cf91eb33d0a9a4f75d9c1823cf5cf2dbdc86a54ad6392b363b91c337b535ab2c0ab30fb88f64ceb54155f6dd8646c28c8b25150ebfca0efa7c6aceb37b8c8fa83a4cd6a6f28ccf42ec2da9d3bdb75fa5d0e5f1d))
(br 183
(pk 6 27 0x4a8e8fd6b9be35488b87dd4de0369a0e0bcf0ab08feb0e34cb4d7548ed19a4c59366157e5149287)
(br 143
(br 106
(pk 2 1 0x7a2f)
(br 84
(pk 5 21 0x26ab5ee171d16f6db5b2852578ba8e738bc83a135fdd5577cae9359c8e91)
(pk 9 33 0x12d72ce5138aded0ff5c6fa516fdc644adb42a66b84a630169ec91142f83849fda09f7658f83ce93e3f58cfd0343f51349cf7313397a3177cb60bc5dee09a6c670ffad3af1d134253c8c4d4f59c3af62987c536b47ef44f3309387d4662978c86714cfcf44222bad6b96db2dbb637d4d17b5635dcc656c4ce2e082644d6ae257a8a0ed3378d53638a98346f91ae42dc7c66cbea41c17268bcfcf613dad45bddb713e843fa3284c119a8d73364a992ea3385f6a098754c53232d9e88a2a1789b118aded19c49f4ab93abf41f27f16dc124f0f918c9267531c5609441657bddde75e3235131118e883a6baa2615699bc949380db4f5060c8648d4c3ecb6c8a6b63fdbba0238b9287dc9cf6dc8b3da99e81a7ea235325ef7163a6c06f70a87a3f5304a1a7513b0b61419ae94d7e29e17e58cc8942659fd505e7e32a2d99326c1d4f659832287c064d156b83b2a477559d54af7e1165a8bd3d8e32098b736cb14f88460629d11626b6b925118c998c5db0c51d212bcc71582ba7748eefa4db554aeb3e1864a23bcfc1369b1c72a3018efb5509fa29cd8de649b231fbc6eb06470ff5ddf5f95d6785)))
(br 125
(pk 7 23 0x10a123c9633f6dcc7e8a2263f14cc9fd5c35a93faff1131fca8942375ee08ff6d419cfa26cfc834289e46b62555c2604cb7c66a1dc56c651a2a1c7341d739821f5c8fa4dea3049de67113092debfcd9db75ed048fd712f196481f0ab1e6b65969b0507d01cd0a9146d3061453150fbaf14c8ec0ad97b12a5b659ecf2099b1ce60826239ab51d)
(br 179
(pk 8 31 0x3f16aae2b9928ed276151f6148ec0c771ce098e58ea13257d27bf432a2b882bd4c3c185c4a27b782b4f8ebe6c5b32276c327c68a1971b1315d92a60a93c53035c96c2e2dbc9452f1a67e2d5cb3b0b80cb52785d5d8238928854caf872e71cdd61728ab921a5b4907ede4bb612c385da65782c7edae24ec0a44cde3cad9063eafc2b2282f6996c9f86352315ce48581524abbab6e23759e54db6f62c4cd6db8267eed1184929069b0f29bb9e1c53151f4b6bf698f92a0673cc395ee2851cc7d64b6de9b649d0a59083c3913192b47e9522839b243f3651123da78bd0a5b1dba24d9c555391)
(br 91
(pk 7 28 0x1455cb0c9f34c35b0acc92ba6c5a1fa6d87b64a6f87e5914515379345d44f63505962615a074fae728ab196c2e7179378f27e24e9e2de4e4d2bcd936f6a6306f649c3f7bc1c7fa4ec9a338a65e3da267a1feab87f861ff58ae6f5b0b25b61ca92bc40ad270ce955f9bc49f0cf6cb05ab742ba84e3863f4d936b775267b2fbbe7afe3fa38961d67)
(br 151
(pk 8 26 0x262dd845da60a9f97cde49caf429964f4d9fcba926fafa1cc958e189edee4d8e8c85cbed7a20bf126819ee8e146b77409a50598fd6e275bc974b69ea129f16333365b3c9060b512ea7a84742780b363249713074fad42b745b4ec494a4624f7c1df3b64eef9369e5b6dcd6aaa8cde4dbad244b7d50ab8735cbac06a24ae488d42ef9bc9e496dc2e5e4d974fe41929edbdc5df074de9e7e75af9551d4c3fda23d1bfa98c25f542b3595e157bd24776dcf679127ac03434127493de13c992ef8149d8b8ffee9b1ee849e1fe594665c644511d2698a419fc95df0e853fef74de4f2fb7c8ea7b6248e6123f5593)
(pk 8 27 0x49512be9a0e0a91442db1643ee63d896d7af2b249e6cdf0ac6a2d72c2caf26f6405f2614cb69a8a2b9456d853495090d2285657a15b20628a7b1ee1c17ee1454a5f9ed3660ad45439792d4bd89cf4590548c570324e9e3ca543f4f70d10baca2ad83a248a7d8e734d8c5d30300f6e4aa6458c13f02f2c159bed9da2b4a63f514cb14d45171dcdb82c3ee603299450e9e57d0bd10942c04a2c3abf37c2d6267eb1d36a6095b6ff42b0547e832b4067154512d10264660a781d1f42b6a2893ec4d4c2fef340847c5abe93b6c8560b9a6bc7e38aa28746a7ba98fcfdf5e7be143a89c94a7af790262e14556a789e7381f0bbde6e981a27adf1))))))))))
(br 102
(br 182
(br 119
(pk 8 28 0x1568b2b3f4af28a65aeda15a5467eaa4a1caacf9187d863f853494dca1b49accab2e4b8f755581ede355f8e6f36634e84a4e884aab17b2737a9a5d52eb832ac131cc6efaad4df3b92ea594390ea28da9245a75674aeb59f50cb823822cd572e27549bd863781fee0d295f28d7ae9758993075624b2aacb2bf2a8f853cd2ef05b26d6f23215b22b1461599d67714b957852aa949b65342b7511c6a3861d50f3279b2710ae70f61bfb6baa1c87230ecf4ca22da6292429e94e1cca8e2f54846f665d912754a6bf58ba5b2b37f0434d9726e190fd66c12cd1aa99ec8b5f40d5986dae9330c33365cde46f51365d3657b27656129317b2c3954a6122a4ba1cc959a3552c355ab0545643a685945f7)
(br 143
(pk 9 32 0x12b30c9725ded43ab14e4436955ddd26b598a66a79c985632cf6ad262ada1bd8664fd79afc2b1ceaa95489dea1b6c29d66c7a7bdb0fd125f0b65c5340b5ab0bab96191cc852a5cdf0949a9bde8ecb14cf660b0ea92fd56a3c57da32ea8cca62985845b16196dd5efd708e42e5b0eaf08ccf237e304178738c4954d9651c377cc1b05bfd476bfd95a4cb6b3ca3794f6c17e5cd712143db6577549bd14c22d2983227b6567a7eb6db42f778a7b74e8a7266be10bfa9b6689788166c4728b2e5b0a15b534738a9363e064c1f36671e56a9f656b34ba543e0152e5b8afcf5b5b69bb27e6b8d5264a4584acfd4dc950d861f0adb767215ae333f59f2b855df2d9ea6d729d0fefdb71fb3526db59ccbd90ac6524094f5f6233b4d7b3e06d59be7e82eaa75724beca4d7ecadb42b0ca6e22f4da6918977beec7)
(br 141
(pk 6 31 0x1852a10a8c0a608bccb36fe6cd8997a9ad3acb3f19a4cebb6c1848578664997d6a1995ed9f37d7ec724bdcab7a23)
(br 105
(pk 7 31 0xa29ad93068bdeeb23521a713304fc7fa4ac1dbccbbe508ba2cba7d7edb93b562bf52adbe2b858cb64738f6d614388c9222fad8e75b65b6ca39d56f60a734ae06afdd6d735ad4363db6aad9f7)
(br 120
(pk 7 29 0x8c8bab48c3845ef129f9970ab374ae4cb6f96b842b512ff0611b08435160dec3fbbb6e11aace954b547950bf6465a8d5856955721f1cda64530ad44648efe309187648c985f342f9b)
(pk 9 32 0x7eaeb34a936daeee215b060a34a7f550a65c994cea3351964a1ecaee15cb885cb0b093f83f97164b60eb953f970ac3eca6b1cccbab2acb25b2bb6b2e26fb3f5644c39b173237e9a4d80d7da9fa6a15d722dad7fbbe95e08e6159ed8f2e1f096c978166aaab2b6d3ae4a3916434ad305b59256f783bc19f84d473f75b10853f65a3859366f12e5153a1529ba92b65470ff6ea956e42b2849ce4ee5935555e88609ad1554e6ccb96db16478355d5df970de8eeb627e572dc79a74ff338276e36d1dec1fd5165665145eb550c3edb6189585b9189832be7ea83b12b044bd4eb99df5b8c153e112b2b16dd49f8bc4aa3ef0ac6f6492f6a8e15ccedcf9154af467edbcb2a8ae14579d5473f0fb6ca642e1b6e24322a65c590ab33a39450fb5db6eaf75621556dbb1091642a0bbb8f657034d61b164de53550ff288e2b72bb2db79750cff7e12e52b9b660946c6afaccce97d91e2306ad74e88f2c1338dfb5457210d3b9623ab2a87615eac868858e8e23a75fc39cd1fe6e1c758bc57ab194da6cbb2fb8c3cb315ae398cb8b061f1965ebb8857ea350c8c37d50a95d272225c46439787dc6adecabf7094fe6c3f9a2ce1))))))
(br 121
(br 118
(pk 7 20 0xa40f8ef1178970c4aa63dd88f2c3cb1ecc9ff2dc7b6f1644bd51a757fece2aa56cad4af2b42af5e29045672dca2a4999f2b0d6d4a99453bdd6b646bfb791499444958a62f8a71af743438d69451aa1c5290c8695ea7f8849eff24a9609876e32cb757a3c9facacde495195e87148561d97)
(pk 9 33 0xa315cc9276690c42068e69d1142a6fb086d95c392b644a525de5d0a08a98df57fe7d83e529215cbf925dcd77ff0c692e7bffcfd656be8495e356d9e5d6fbb39d4ae1f54bd7bad0ae4854af6c9f9ff158ff97a863ac3155ec7bbdaba4d0adb3dc7493399d73a2be1191820b2bd24dbd0c422b8f7d6838cd0a93676628c9270c75aa55ddf1f03a16caf6402bd9f85f670189a95eb3928143e0bea6c851527ac7edb9b34310ba949444bb7d56b97c66efa4c2b196d8d5eeb3b66372cf7a8d0adb49875f60b28d2b1457b1830e1f6c842d975b437b9d4a5e8c2ae7a026f42a5169f7456c8655211f7598d68e83bd687effb047ac907ec10ed0c793d7b15f339241d7bf587b47967fcf6098cd99cf51abe5542b645f7a35ad63dc24966719eb82ad97ffa833ff2f1be724fece7fcf64917bac53239f874a2be55095148d0c40c708bfb3f79465b8a8ca61dfb2aa3a8657afa9d0a997b2b10a57c79490496eb38a72e59))
(br 153
(pk 1 0 0x31)
(br 143
(pk 7 29 0x136378b3aa96c450da99ae16646ba991817df35e8994470a11a4c1647fb256a42a9775ac3ff84692c7255c7fef96d86d0a9d49bd77c46bb956ecce9708829ffd0aa97afb4be12b41fb3b5c1896d7c97b53fe9ab34bb6df615510ac46be8313c91d360bea1e54cfcebb714dec97cb)
(br 110
(pk 5 18 0x534d8495e5682cbeab2b887e453aeac2fb59db229)
(br 90
(pk 6 21 0x2948cba4d0adb058bff6c21d238cadec8cb6320ee54da6855fb2f14b08ca6cbe9275e1aced975)
(br 119
(pk 9 32 0x759253aaa1d3d615f0f97cc10addc1f45afad339bee961428be5eeb017ab8fba4df1aa430aa8d7c088ffb8750b2a35d459d0bd2a1d121de3ef30e2fbac3aa62f81a2bc39e7ad125d786b3807ddeeb57ca291317cab0e69d2b3b0b653433543adac867627710264ac868677bdea9f255e4f6efd0c2a4ca5df6353c889d89c9dddcc9513d86b462a974855852a1b56bbe972767b627876ca6a87a8de2a4de9a9556b8f5429eb0d6cfb1df2a7a2b30858b677a3a6c10fefdf1d6c8bcf7a49e5363dcbc19d1cd6cacc9ecf76155145611458732bea8db29a238cc29842c85150ca8a99ae7b21e8de45141660a1ca69230453499b570a69aaeb60e8d69de57937d9f70e305ee6b4d22cd57d514285405e1095317c05bce10922db2aff3ed55bcf71e5ad3dfccde7b50a8a49a9ff78e2f2f73df24aa0ec394fa290ef70ea166dee53cd368575bbe5f179e4de778c853a3b3879a34d8747304c775dc2b14784243a3e292bc2a71514e3d681fe3b210b78efa9256f4a3873092b6569577c8e293dbad0f621ee19723)
(pk 6 26 0xf25f4883117afa244efbb95e335148beb6bb08af8f0e28beeb31e41886c738724a15545fd6c2c75f43a15b64a72e32a10bf2a69d7867bd9d364775))))))))
(br 98
(br 115
(pk 9 27 0x64a15b2b0a9eaa59e1216ce694e478545aa2d13ac4cfd1fb3db753215599a5c92e1886fb87fb20e666f76cb58eb359580cef3af08982c7118568537bdd9ecfa2616f0db384d93ddb2a7b4019f3b668b68ed8ec9c9aae75e4d490f5f8ff842e6b035b2591e9adb2bf7b90b87ff0b6a70e1e92a9b6d9ea2d9439acd47a3e2fcbf2d359bc7d095336d9f65ed36c28a666f714d28a60d0ad58d8ea6a3198561f37b2c968853570170641ea4b6609adb4af7bb6c2b65ba87e1c533786fa3249690eb53de4e1e764b09ec2b41c44dbe884c4c5c321d8221ce66f564399bfdca343e38deb563ed3692b4506168299e894ccc7237918a9b6f9cfd799921e2b337646d60ad5350e3afc7f918a60d4513379594292983ffaa6c8229961afc0a3f118fd0314a3d4c3e155aba9138d)
(pk 9 35 0x7b6bbbe6f19305267e7e85c06398def6578d4ab349119129821cea91d87d321566735d5cfca2ab70348d030fdac72a651bb8a7ee25551fd5a9fa5350dee6b018e473d91e298846683ac4d66262caf6c25d9b3954aaf6ef35db6d94dcb6d6dc23582357b9d789aa68d6b4c907bf453953bc3e9314d5c8d7b911d6644546472da38253fb68559deb1c462c3251ccfc5b3043e055494c7232db6d67cf4066bd9198550ac77b9ef3cdb07a4ca722dba54d6eab3df9b48c20ea69adb656399ed54fc159160d26da235f9ee14390a71406a8d7e6b7b8f99aa181a477c5aa0fb9c3d437ad531f2f6543d4a7047b56444c5432a3d44bb73de1c87da3dcfff84d53250ab67fe590a323540cd4755ae3db753129652a29bd83ecd770f9dec23fe33539307ecb6a1d9ec711acedb49))
(br 90
(br 153
(pk 5 20 0x3f856db0605ba397cb1c9a64461736c7c8ee26dec9eacc57c8ace93)
(pk 9 36 0x4951288a9d752dbaaa19ed7e4748894645a3d9eb90b8150f7511885c6a9b5452880cca44ba2e0aa38a2bd469b76e687bda154d01bdc8ecf4885db784145da0b2bdf391def541a46eb8aa156ee76a44dd6a91295bdd6107c6b68a6344b6c1bbe7ad711b3e14a330416b98d938a9ec435425ab0b75726b4124aa322cf6b86b4d7250ae27aa7cf45c95c87d9eba1fd9b1a519ad3db67688ddab92313fa2f77d836b9e92b790a7bb64d172688b47305453f0fc94fe96c5eeb7c8e48e9119108b5af54baa29ec061752856471687cf57f4668a2f11187317638de31326e7945ae0d28ed83fa7f1af76d3300b49639e8a843656565e6f904cde3e8cc4d785c1fd5da8398a392bdeec2210196c6adb42c38af6cb6e5b248435cb685c453d710ab3d844987156e8fa8b59355485516119a68609fdfb6c2e323501b8c688d9ef763a1ecc2501b5563373759167eda1fd58cd0a03379569a8d5ca4585f255b84d160cd9e2ef9476c9b9e2eecb3dac17f73671ccf320b91e186bc68e677acdb4fca2b0dd67b488e406f7193de691b85c58e490588d0edb9311ab36d81a03359ed8eaa7571ab02afc93b367))
(br 82
(pk 9 39 0x327aa8c4254377c258d852dacd2a6b234cd7e5156316e519ed8722936d0b82437a44781cec13c1c18a6d6ad478542c6f9555b04d6e9364e6b4733bd99c338438324615b2154a8b294f36189614bca1df9c356cabb19eea9862eb386fa91b27d462e48855229b27314af1fd19f54ec83546a8946f57331e23139a761834aa3e6fadd222dcdcc8b1cc662437c78bb6839a5935f453db1b23efc255cba2e0d52efb6ea18bdb50a2a35d0a3c42daa95b366cc530b96db36318253b3c6853b3bf9f8a23d636d59885095ce936563cf67798abf468541eb6d723b58cae7e468b8b2db59e68bf1e530304b54e70a6a229d1d50ab0657599fa06a4e442e4dd91e7dfe81485320a7546722592aeda4bdc8d48b067f6d59b2b196d8d50a5157e5598bb239bdc069a2ce107aa85c22e6a168d0712a1484537b1ad39bdca384aa590ac2997063449930cedc5358e548551485bf756dff825c18e60335a6491d70a68d3386299642a3cfb62a81d59ff2dd99deedbfc85bfff1638aa92461e735071cdae22c48bc2ae49661554a53f02b89af561fd11adbc06f78af0a332376c6af92488deeff9eca2b1f3c7f87)
(pk 8 32 0x7aa7750e6da3da6f9181ab9c704d6c3bae4934a2b65df0a777dfcd22b38d79e459742def1e775b3dfa87a7d260566fb64855516527466cfb848569f1c40ffe8f3f738202d8ce287f79160b057e7fe1aee8a2d57bc9b0b445309aaaf4943e44d26299640ac3ff87bd5da3f669ad6c8d6859d7fbcc6a4c611536ff0f9c5acee09ff8c43ef406e18ada25cf0f769f2d9914c6f8c9fa2942b6b8a70ecf6ff0c8fb1d22b3d3e5b31c54591ec282ccc359fdb6b3aeed7611aa147bf9bfe4c6dfe2cb082d46a87cfff58569f61be5bc3f50f4fd998f7e0e612c2b6d552671a2c4eea0b14ccbdef4ae6f59c3eb30ad3f1a4d2e993fb9ec53c314c1a917fe9f598a2c98b27ebde8d6c88d6a0b7c8f0545c923f)))))))))),
(br 132
(br 118
(br 155
(pk 8 25 0x9d0d4749562b335b1c06939c50665859963679499aea8097651bdeb0d6686a0a972d8fce251f549bcc06d26b9d6adef018e6c28e1df565e4d552af17bcdba3ffc7aeaffa78611dab174a1b67d433da8dd67e88a83b2b749be3316b285c06fb4987407160fde5341dbd793cc9076ae9c6f067ae063b8e65658b4d0d7cd2eb90d7ecf7876b10e83547539fa56442935cb5d376c03bfe9e559bc7762d739595cbec3adb4d7fd4b83b79d1807bb85c218f07932b102b7bcd463f4d0d762e91e0fdfbc5ef1fa067501b89683503c71f)
(br 135
(br 206
(pk 6 18 0xe3656162cfe034a845ff00cf32abd8bdff41f6f524ee4bb0b1578d6a971a8ee1f651975fbc66278f1ff0f4f1d168499af68b6ceb14eba82c071771)
(br 141
(pk 8 23 0x6d699ac77f19ebd78d4c5e6365753f8facf8cc28c4ba5b4b5a611c4e4e09f5e16a4fb6308f8111c75dbcb3c93cde0b0b8d674c5b4dc5d67f5687b847168df3e9ad416f33243f68a19908ef0d4b4672e0b4485b858e3a718ea2d7a6582aed271f475dbcc65dcea54dad66db24eb4f33f071c4fd46fe7bc0536f1da82dd30fa43715764709a363b3c9437a719dcc76226d64a5484ad19d52e527ff)
(pk 9 43 0xb5de039becb7ce7a37d3cd6ffa6812f4de757f657fd343eebaa713cab4cbc75a2849d3d6a6f38e5bcc7fb45010e9564c49d6a3fda281c2c6f71d332cd3b45a30f6aa6acde65b0fa4d4e1b06d5709c4f4d65b0d87dd6f349dff0303100c6a09c5ea762d9572b450fb6c05a7d4ef32465d1a0e933c82962ab84ca0fe637a0383fe6fff7c3f74d96bb759ac0a3b9e80e9af3210843bc60393180b9290d95b6b9892b3b2cc0c323e4f1ad55c89ee31201dd632057151b5a6946eb3e87a7cfa755071b13cb471da2b929adb80e1d8b45e31be064ab941c73094869a3bb6f625b610e49a18ad4b655ca3d5181d85de3d791c649d9418a8cd680e4f088d6d316b6c64d680e56415d477a86cae29371bd4dab963d1902e39c51c20f68a099f3eeadfee484b2b6d1ae9d5239965af0534fc65ad14063ef183135b0ae40741cb64f6dd37a4e3c58c9ff8bfdec9c71059e8ee5a2b4cfd0f9942c15775403c73c91c9e2f379ad72dac5a69985c9d69849f6c3f78cb41d806fe34f6ed14350f8d849f6c3e7f541b0fa73ad42c2d9362c0b1d5ca6968a070940e2df31c6038b4f6e2b5aacbc902db62d3ce3379a780710c03168b8f)))
(pk 9 30 0x559de7eafc13b0b4c2cab719b6a6d15961b0b179b53cb9d2d53cbd6ddd2215c47750d7ea971b4de8e371aac92b47b68bff5991cbb9725e9c5f9ab2b37cfd08bff8b1e8b86480efb2d16ad4ebf327ffaee0c42c121eb45f3286b9cccbf1763b3c8f78f40da6b562dcc6d14b9ecd2e0f4a00c79134b9dec765d3eb13cbe70b811cb2f3207368af30bbd19880d96f9c7d4bae44cec76d7261f3bfe164faa65e3afccba18ccde171dcf2852d064f56ca16550187fd954b40b4f3cbd30d38e3841479aec2c8e4f67d7eeb251ab8c13b585c0faba6e92d8bd6649cbb16ffbd98b02db162ff9902bdebf062333fb1dc546aa3e7bc71aaa30964e3c1e42da955fa1567274a70f132e53e7ca77de107bed4eb363979f796699e82779b1c075f88effc6172fcccfc1e1ec7929596562d6109da61f62cbf1903638082ef409c21927358cc7767c0552fb9d317b713de44f9703d27ff8644bff8504279179edc43f4e7e0781afd460c4421f4bb8ea87a973555cb9a04f187bad46db9de276cf68adb3f968b56b93eecc2dbf2d170968af36b0165ce30fa7011ac7d0a0f42ed15773ca5c9e05330cc5c09d5668bf112fe6e2c1f3d6dd7fff1d)))
(br 114
(br 133
(pk 9 37 0x6a7e1a858959eed6445b5a473ad48fd9d0d9280ccc22c79087e5ecf8ceccce73dfd21fb7cad3ada94616a8471e568ce68a93fda648941fd6c4a7d5c41f71167228cd1fe7895efb7217fe779371c1e3f97ae4a2048b4d71a4db77fd777bad142e579725c7a97091824aea5624bd17b99b3e77ac609be58e7f25fabcc9adf6dd6a390195d772b4c97fefc5f85a5d4424067b966dc235edb07690d960b24e6b4aea2c2c9d8e8380e1ac98cc35024ec4263b8cb563b89f538ec4fe5ad103b39658d6eeb238b82d317cb29fea4eb65648c9ff9d4ea82ad0e41c81ca27b51feb8d94226564883331d6ee03093d9d07e99a742c0df98e20f8c86a8072b8662f4bb080ec9efe314d0cc17bfc35f31277e3e5fc8e3fe55fbde3ea6d52afb8422fdb972aaebdb649884fc3fea08339c8216228b52a6b5ee1110aec5edb9fdd4076d8d48eb14d698f18f38c1adcd6ad4dfabc61b01c7abf3245e33930b2b8b130b4a0df54b837b4bfbeae41fb605813e765fb85d18b7fda2b49ee9a9377d6a77b1d8405978b)
(br 127
(pk 7 20 0x51c7678748208e14e969d7dc33bde59c1dcfff8cc0568a49ad59596ead77d8cc060e0395cf70e8cc33a4df63cc21e49dc51140719b2710b5c3a0f614e9fa4ac72174b9167f3db1f3c06689ac26afb0ea4d9f29)
(br 109
(pk 8 24 0xf69a8b5a88b4df91caecb3f04b5b456dbedb71eef8f7a967a761178c9971f85e16cbc2936fc63fda4c058562575fba5669742a68e8f73ccfeb2a83c0c11117d64b5d68487f45a94ca72970310200e36029753872459edf2a74bf595af55a28221e3a7ced88eeaf93501888f7fd5775abac43fb98a3d7be26e5226db22cb51eef92b759c1045d54d08be47bd0b4cf458763d41d68a350ed9cbf3f69)
(pk 9 32 0x4daa5b37de6952b88b2d7bbbef785af4a939610e8b51e2d356d7d9ef2f1fbac435d460b27fe03d4ff6a94d1c8fdd5ec287b0bb71ee5801fffd416f746202b456d874ab75490a727bcf26a15e65b548759609ceb9eef2ae3813df8cc7587bda9c5edacf5fd9ca25fd5067340c25df2a81cabb61fa0ecbb500def173a9c954a77bb41dfb6affcaaea20dd76ddcdb68a5a2aa9eef6ced2751d78f6bbdd2edbb2c5104bd6d9e70f6dc7ff6cbb3aa8d6aed5239c1313a8b752aed8227222de8fa3c22c319a755aaee5545845766083b1f886c4ef658071c4cb439dacbb7a471adf2ad16a956686a5c1f79ef3a9ad96113bed53a2167ece753d573a8e71c9a22ad14240c5064d10c658627d046ee54a4cd6b9c5c164ebb87843038239f26e563dfb48d22cecb7a410daeea8e75880e975fbcfac3d9ed9c77fbd7fff2fc77bd33e3))))
(br 206
(br 190
(pk 6 43 0xe3567f35f556261d6d75885566fafda62c4e39c0f4acd4350562eecdcd68a5bbfea4330455bba3168e5c4c915694f8fee4c6564ea0663e7b6e7b14bec64de1758def)
(br 162
(pk 0 0 0x0)
(br 86
(pk 1 0 0x3)
(br 194
(pk 2 2 0xd3621d)
(br 78
(pk 3 3 0x6ab509bb)
(br 218
(pk 7 25 0x176645a3acf0f354722d1ab483167606fb80cc30a1afd8c77933176c7757bacfb57e0387be70ffed0f3f9287f60e0f21bb03406c7aa6d7e954b458680cd688ff990f373aa6b6162c6e714159cb3e3fb8fa51fb7595cb1d8d5bfc25938f945e70860d3164e60816feb9899909f20b138b74b92b1ce45a43bb16b3c0d6f)
(pk 9 32 0x14e655556eb0f7fd467b34a440cd13fef67fe5ceb0c4a3662f59c1383e6e054892891ff83169f3639ffc263e7987164587bbb55a0832352bae7cdd2eb518148b20b3c3a28e3c2aae9dc4de421820f8c93b16519e2c7250310f1d162fe7a1e6e1a866af680ad71a8caadd46b1deb7fcb38513edaa1ffda6bcfe6d69aa2676dde6c5accd744bfa6a55972dbff1d32b0e9ac84348ee1bb06961b12a96f76c71b84e190ddff0fa24894479a4c941ca2759cfeffb1c73995a2cf2609237e3c889e816effe8c2d62d71b2a44fe030e73a4a291aa719dec594ea6a5dab9e406d2db9e8c94f8e820ef916386bff599ad07168dc18d50385dd5358845e4a15de4dcfe3de2d4eb39b0d1e62d5fe15ccffd22d465dedd8f44c58b47466107543b96ace5121196d3c80da4c7c763e0f88305088843a7f51916696562cab3220fa9471c077fc06b3e781bee1ea5db704f766962cf6b55195c57eb178144239748b59e03f30623771322c65e555c6a70f29095bdcaa250b76e627e86134904739820516e57fafc27c95dfd1ddef76185eebfbfb7645b27091b1e5e8f85889bb42878d65d9ea71681a036f)))))))
(br 134
(br 121
(pk 8 30 0xa4a355268e03afcf267f585d4ec2428e83d9bb6d2635091795c66aaf7bcbd00d16a7ccec3f55b6e919b6e1d17a5cfeea568f762bb01f8a9f1c83a8e4592f9e6f86f858bf737944f43b9607de878777b0ea147afe39f906beecb3dc2fd642b79967a0665bdc3e0b01d7e9321474f7cc8579b6d1c29c21bbf991de2911cb301bd6a87db771307cee3549d101cf7f9cde11dde6447bf3ce14cb7a5fbdee2642d8b3c0c556b1d41)
(pk 9 28 0x32caa0a12d3d671bbe323bec9584aad775f50eb28a40fa5f8e79467a3daac9caef75dac63bb3caa759a80e575f8143a296113bd79ec9f891cc9d59f071a48edb4983b3d875f645aec64f444ebf2c5a5c3e4aa224f8c3ed3ee7b0e84aa83e65ef1aeed4fbecf70ee52b21dc169d6dc241f32f4519efbbf81f55093d9eb2a8a9f04ef94bfb8c81afb717a9f69d5cbccd6dbb287db61d678c814f7922387c5abb6f3dd2eca12bf0e8b8a3c452a31c85bef7cb1612c76ca063c71651448a10d8b9d53e210d43ee2cf3e40d95944b7dcdbcbb8a3296a436b813f48b8833dc27aa3cf2cb9a2c60f6799048eeb10f2b9bfacdc379707cd7cb6ebb22c3acb0a551e80da4fd74bcdf67b0ea4c13a6b178e186c6687db6fb4bbac5e23ae52efb2b8f11db986b9e3da4f164d047dc11bf03f8e0e5697f8b75977cd682239ee6a410518ee3ee12c2772fc741b51e68743ee4a0e6f0bb480f2ac663a2c7103f953e0ec29e4797a29a7))
(br 110
(br 133
(pk 8 34 0xd30ebb14ad31aafdbd9f37c167313dfa6cfafc67762bf699af70d4862d58cf59f6f37c5e19f1317a8d533fbcd6b068c4f5d43f4426e63b8d657e2f331bf463d630ca8f8b4c42c34da282dc76a0cda2b89beb505f24c112b88bcd2114ab92b55fbbe3205d4b3eda6f9bd63307280afe1fa3db45ecb0b54554adba4316ac6cfd3e03c0f639e3c1aad72a931afa25059aad15d159f33016d33d68b2e7f47079fa6b6dd9f5cb68084d11bde4bf715a29a72c0f6bc9f98b11e7b7bdc4f22f559a28e6ba405d133678bd2ed30fba99e2596795a80ad15b473171c94eac59fd6dadb16884070937a15b725fa85dae7b23a6bbc69c761)
(br 109
(pk 8 27 0x1d51c7d749a4834ea8d0769b88086bc96d87c123558d46b3716987df3959aa6e5509d670dc57ea3fd3af3ab4a864281cb3c1cb45b308b8b4e9c69cf1d51dd6f6717a9a2a968d43a935980ae53ad7519ae3e86b6ab94ea8c3a93f34d67b4dc5d610e5c4638437aa11c64dcea5effaeb65012269d852a8f8943b1095405b6b317a74dbc3675a282c1af53bd9f5ab28c87d46dbcf1d38572953da7507178c290c0d01cdf6b968d6a83b5a282d4301656ddfb792e2d1b8b8ea05b11a82cea8e75db088759e10d433d4de3)
(br 161
(pk 7 34 0xf35eacfa8ec422b5238cc5bfdb717bacaecb575226114ab1c5e791dd3be6f78cf37844d5729d7480f25c4fd6561b91e89574d94c86f68a048fb386568adb8bd2ec7bf0ea6afa2d3284811329a652f4a9a87afc3c9a98a9541d7d16ba405340ed35a28769cf43c9a80ba52ea30c895f45aa2bf0eb6fd6cb)
(br 117
(pk 5 15 0x13f6b15cb6ece2f0d65c074d3a948dcb3f48ca071e2681d845cb3da2967bf)
(br 94
(pk 5 12 0x5f96d27b74b4cb1e31b6cb373dea09d54dbbf289dc4c33ef)
(pk 9 24 0xf259ccb56d142e5a29a4eb79d9fa8f07a8ee03848d877211071f0eb6d2e3984e7812fb6be92ab3cd49700e3e68a7f3f2c352d409e8c661ad9d9e3dc4cef1547d899f3a8e678a413edc1e0faa172f39882d44039b6a8d53a57ea47370fadc22cce60b4d5379575db779a683f3c6a12cb59f4ccf69a8d68a1b41c6bb3b2c2e1b9ec93885077d8cc53aee96769a09f0822ea690279a2f4bb2efc1487f59a534221dcde8e3073d857e5a0536283b3e6fb7acc43bda2bde9a2ab7afdef19e98564d7899aeb38b9a74641e431ac2cb3a386a6f0b891a6fd59887c16dfec9d5c10f5ba8f88294f80ef4698f6d16abccca289682c5da66d8ded15ae28c277315aa5df6376987ce9b45f31545a575f8fb4cdf2382dbc795568b9636e8c42577dd9c0f8285c2180aa3963b81a5bee2d5f9d2eda6b5f8cde768a7d84e90cb3f53decb7a58eb80fd61a442dcc22f04aff47759289c86853c4d963f54633eaf7969596985cf4cb09c1d89024ede248362b3aec1396609540fab68ab3848e70b4dcec1f00eb3edad1405373c36d9f2c3456e8e9de496a211ce03affcc4719c11cdf923b984f845a69a7a39d67aa564fb01c1f092d0dea86ef5bc3e8eac179e5afc27fac479335e3))))))
(br 102
(br 86
(pk 5 16 0x73aaffdd72711cb76d9ff853ff8b11e44f405a679029ff7ac3fc9)
(pk 9 31 0x13491cad561bfcc7fed76ff64ee29fa1b6ce2b20b598cc4355b6c29bee6bcf3e29e7bfcf3c9dae63bf47e8f946cafa789d796851623d7ea337c138beab6e7bf735bcc3a1f3cbec337d891f7aa793dc745e2394d58b95566317a4375731f79a34992da334d7d8a4f61df8de83d07c59d26d74fb9e7fe3dc83cd0a64cdbf6c761179f6f7cd7eabae156651cf5d658ffe149142e5d11d7e77d053f95d535e59fcdc935311ac81a4c6e96bb16ff887dd874c719a47df6856f090d234d53cf8aadae5a8cc830bf710b2c12aff034fd38bca157dcec5ab16215535e6f83b5f84595f3b9249c55f72fd5a3391691a6896bd584becd3cdf6eb7b3c83ca44714885a61dab1552ed319b482db4f241b0aadbc3247ad5b4ef14a89e7f671f5afd8ef4a27ae279238f6affe3cf4c5346f79bbe573d4d649dec23d33021f31279a23b7c7baaad2e126f61698bffee379a628e6081403bcaceea35b567fde9d6ef16242fe572ff255c74c69127f314baa6b0a8ab49738b4da5f6297195d85d48f6ac73203a3d84deb38dfd447ab7cad4a3d6d3326d7b0a7b814e31eeade8452aea2f1ec5e82c5ac493695fa148ec74dcb35))
(br 111
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 86
(pk 7 27 0x535682a342b2afcf66941c1d81dab7a9a34a6b1722208eeb45b130a745ccb791220565715fb4b8d47acd680efb42b0a68dd6e5271e795f2c5e7b16bd6a27e9041db8a5dc61f5a285cdc69f5e2cf23b997ce47)
(br 78
(pk 2 2 0xcb1971)
(br 101
(pk 6 31 0x3ac5aaa6b014eae46acad2b45049c9fa972b99a0eeadbb0844ab855a8a3d66e48a3a8c5e5a8ca169cf73dda5fc5591c2e020edee1fa2327f7153bd80a851d3d4d)
(pk 9 37 0x7b8eef324e4a6fba483486cedafeea22d3dbe4067ba08efabeb38d67558655682b36d6469f1d17da0e09ea956241d5ae1067542b7af5949d65e554b889d41471ab208bdd51892738c48273496d6af4568cdad12ea9324ad6117d586775208455c970e369aa13d6db2561913acab1af5c5877105526999f59563a1141cb691029e80b2198bc23d9cc5eb338b5a0212eadb1480f9e0c97c28b13dcff416b57114be4cb6eaa2d349ec7569a8b882c72951a992881db709ab28f18bcf4eab6052b9b8e3d6f309429ad77d85d422cf1496d667b62f28ca3a44d436167954a4d2375991e8d347191dc552db9b8c99e1d9fa55db2ce1437b10dfcc7bd50dcd65c853d679a7be238e92f3444fed8b499ed670d20b7dd9c775106dd9f8f3d264bee2f53e39b095ab53c8b1eadb17a5de0becf61636af257076f04427ad3022f3c589c0ec1486879eaf6ffa6a1aece8e1b76207f275a33262c6504efb88a7287569a308a89677a1d7f288067f1f4efa38ee2d37014d26cb8073c3af9d9614850ca1482f2f703d390adb557182df69104e716962d343a7b49ace724b92e7bc4f38574a458b7da682759cf7aecbc7))))))))))))
(br 162
(br 118
(br 119
(pk 8 31 0x19415054470badb2a9559bef05ae3d1a5b42e4cd6d70d97cc5aac5aadd48eb31ceb1782b964803b4edc151f0b95e1d49cf606f644eddb89b5a4335755b71c7645de0ae4bb7783c0e77dbc470312bd701604eec3b54aa077a0baf80decac64d2ea9198ba4931735acde09ed7f406aa33ef2bcc219f31fa10f43a0184d621fa123babde3b9bf7e5099374bba61ad56ef8b72e83bde7f3d798fe2567d736474073493c2abb9e0e9b5e8ff78202dd5cbad4bb6e476795ed785)
(br 161
(pk 7 32 0xe9743a3c730db3ef7a86e94e88ac2078778db4925f208fd847358f186751ba95a8c4868fc74f18f07a5078eb0a8665058fab62d93e742f44ee8cb031b6ee501c95bde098340aae8596def1f83a3c0d72495cc58ed87886ca33fc1debaabb0751c7a1d2e47d9dae5d57956cc32495d71cb9769c97cf)
(br 105
(pk 9 32 0x651f9ec92ab28cd7caba3c7ebf0dba9bcbe3fc270223f8ce36d9740e3f2567b77ed40384c10dd7f3ce840b3336dae3e04e3a54aef59425f5fb8e7ce3763fd9c7b508fc32d0c2c3a32db1ca85ad20845e6950cfa9bebfabaac228ece0b36c0c939ad6d03ecfc65a9778c3cc549bad04d77540775077ace309d8424c2eabd80355123d81d857fae0e9983dc65fd5abfb156e80b4dae09bac6622aacbcaba7679469d0116a64bad039d6a4e01f8dd5753a10b5b89597f29a6e34669810268f0822a32630302c7f9d09cd3368addd536bbd93b3c65cf82bb472dbae8795e0ace86cccd304bcd93a0fb451899d36c06664e8b946af3cc7c11c210bf827b3954f7a0da6e2cec043ebbd91547c35a49f2bd070a8906d542af31fda79ce85ca1b6b095e1616ec9c1b110271998b665d5035da1369b62b4ed204f9b8acac21b3ef9d7e1b6cb3b013785c06cf5d4e976af97)
(br 189
(pk 7 24 0xb1ccee248859580d8ec27157542494742cdaefbaa1d1ebf4a888331fd4067563a12a3aa951cda6ea05bb00e9e49e10133f2e5b03fee9c0baafd02c09574d859384b557ec9f012de560fd902dbe0ab797d42726743312b90b95e36d54e95e0601ba58467f6a74bdd2ab2b0d9ce3cf)
(br 182
(pk 8 27 0xa3e364f9080db0d25059c4cc24df08497df55a45ea738eacb3e12cf8b12e937e2a8478afd56e33f0ccd3d40319dd066693590d653a75ba97aa19d580c359496d842df1e7525179ec075d19a5c424906dfad959e4e4b8cc075dcf124166a6212b382206cf37fe179eb81e1acd56ca9cf380d67e2cb51b2715e9201e16ff678493adf051c509d26b96bba46fbf43655ab64e57866abc5a9cc5a9debdbfc42c9dc6cd670cffbea93a063fc6fbcc9dae711406937eae4f3e936c7dd4e2e4e0ce6674abda59e0581a7eb3f6410c672ff380216cf972665d06976749dc76f337c0b62dd2b35389498679395768d2425ae16b8d39e1f15)
(pk 8 23 0xaa0b5395edab3199278b15fd22502db6e9616d71dd71018a8ef62ce60a813675cba69cf4b825b466fb1a675b6018f55b3954b3aa849661603957a406a52a8ab4afc51d0a5daedb2f855557f8449d957e648ce5d9c0e3e2f59a7572eb04ea70b8d2550b1f4e3da348fb2bacb9b3c9aad7e51b080ebfc59b526a737ace5cc5824ff5fcc090ab6cda2e3e9bc3e7eb652e02d2d7c9c3fd5817671c80fecc2096101d55a5b657afcbf6d0a859edbe62d7e66711780d676daacf6d96be79c424071fb68bd725b37c088beab29ed3a7b9e10b954097f8b5395e55db67b2719a5eef5))))))
(br 114
(br 133
(pk 9 37 0x35f68cc0742807741bd96d8126fa5607e53f4c161508e445935d01b2d3abf3f83c6df39b57c89baad41fc5ee3fc8f54c21537d3a7f2fb8afd0aaa04c5e7c650b6580e1164c366b8132ffc05a4ceb2b5f42edb8bfb4c562db6f71adb5bfc67b80cd270da2d964a3898f933bd7e1671b7c8ec95da71b26aae83efa7c8b976d44a5ec262b3de9c91ad183ca2673f4f4cc7885630886c13bac60979d7b5907f7ccbb512614359cfc46b654fe11c738fea116fea821339d3bc2d7255db37c5fe50225175f574e3dacf613f33e25aa6b6cbbee2a162dff754a977ba5d1e2499b3c1feebe993b7c6d37eac280cb8a13a891f9252bfe4762d74fe252f71b8afcf7a91973a3aea9068c4eb331141b83858f9aaf43d9354a55c5699db28c4fd1147d1081db65549016367e256f96f8d6dc8677d0cc5d7478a15fe5b7faec49aa041108a5ea15c80ee2c2c4e8c4be5717d240596dff8317605bc13d75658fc79de4907dfd52aec9eebe6285d73947f0fcf69)
(br 161
(pk 7 29 0xda3f65afc2ce303754aa7421b6d8494bee245b6eca1d3d0f1fe4e8ca5b3d49c730c4c5701b5ba4bf37107085b6c371173133b0681e7e2412e561613b4aadf0839d92b8cda924ecb66f8109768edd0dfac3632b691c7f9e99844366f9de7f3273ccb086c2db22db72f80d943b6625a700c05b8dd2c20391eabaedff84adab9cc5758fd7d59b0ceb5cbeb997)
(br 119
(pk 7 25 0x2ee8482b387afcaaa7d7f942b767bd16033c9057d4ba483b3e5bee24718a1e6d418c59d5c8eaa4a90e9bebebdd7c3d53e5f71ca6f809bdf2610c82a93ca4a548b23e17512a3b8b049ca477541d669d60d2a970f0d9af677541f261d508bfb7693dd84f572bfba6d35db43ab386d2e2ff70f5dcf)
(pk 9 24 0x1964733553167f86cca3fcfe6f809fa4d4ebb2afd9e706f68c377a53a3df3db43662b6d7e35a5ed9552f87d9b8cc32e07d9c7faa5a81c64faf4eb6ba4ab42327f76d4a905957eb3b140b6d611bafeee59e7b48abf61fe6e65cb086cf9f784069738d25ee1d1920a82a83d4243f088f71afee86e3fc13badee71a4b3d8a315aefb498ccaa95eecab3bac3abed63481f56756a71ed9740e20e1737c36930361fb209f6c56bbac5db53484e3e59d85bbea15f97d76628fccfb486daeeb3fc5d4bb4eb34bdcff2e65a707f99e796714207696db2d94c3f6a7208491ebf7d85cdf5ced310eb0b69a6e8829565025d611505deeda59dfc17ae22ee85bde5f0902b9d87573b3e2e49659047e934bbed421b6d6b9afc6eb330ff4be7a0c027f7916fe4bdd208f617db3eda34f502cffaa65dfbac6fafafa17679c63fe854e6caa8c56519b4816fec2be97c2ebfb3954cb74822b93bd))))
(br 110
(br 161
(pk 9 28 0x2c095749cb6238da25a649ce9cbc202558ff0b15f73b3b2cd8a01c44c2822ba56e9a60141a704524332a4b6778490622abacc227fcf370bb4a3881eac6eb3ac47e998b3c75a4e45ace35e7b1d807b9cbee6206afd5c22e98074ec912fa486ccc78662b8f1fe915ce3e8448ebf04b2ebaec377a486c510977a5670df1803b882396eb5a64ecdc5ecad702aec3690cf4273ef3186cd22b9d7d679acfd67c455c82d76416995c47da1ecadf056e1eb31f4c1719de476109331d0058fab25249990567016d37cc56bce82556bf248ddc61e62884fe4108975bea7598dfd379a765c35f966b3facc64f7b6b89bd424a49107acf464fe951873b11dbeac7f8585cfef0b2fb7c415ce4597d3b831eb697c648e4125753facc5f94379278e440b37dd98a19928ff3d559ad959bdcc522fd55ac466255ab8b7749d924d6f9d2735e068fde4977a4360d667563a1179b6cc5109be3c6d1bdce9d02eac6f81cb9fde6522d25b66525cf9f3b144b84ca7e80edb1f47fb7f91db492cfb088a4c6e337def9109d333b5097cf4ff673dee2125f37cbd5)
(br 133
(pk 9 37 0x66d735bcd9f4b83d2b897c7355873496d364bc6908a691e216cb682e74df615d005a55fac5b7769396c7f839c2ccd7e83a775cdebfa068272b12f9b6402d2bfeac6ec3f26344e16d63d6a0efdda51e7af32f96da62b5952ecbc92970ef336935f3eba02da05aee1045421ee358b98b8bcc3e5fcb0042c1ed20592fbdcc4be8e5192b7c0b65669589c4fe95d43e2f616dad59f6d042956a492636d37e5cf9c3f8c45e5aee9d503ed2c24b8bf5d773c0f88a5494c50337aab3498abfa1650889bc7d5f42ed90faeb6d72578f67957681c4a1247bc777a3c33a903f2bbfa50e675f892f39ef02013d19c7abbcf805a4f79cd630b1ef980b7f9db98f3df9db98a84ef38681d959fc0528f48b54bcdb23bb3b38c48e6b19a47c38a3c2d9f65aecfe496ff72442d86931bcdb2cac274ce3950cdef2f12b7c49f6d51554616198902e8679d631780e3995e62ae404ef5faadb7a821a3c8c4b75a9fc5ecbaacfafa175c95ecf1ccf2ab6d4af103f5d7c0bc3940dcea57e21276d8685b6c25624c6497312f9facec0a3cde091f5a9a60b6d9bdbe02c2139b2c2e37b)
(br 105
(pk 8 29 0x3a6d69e33faac04ab30743ae4bb6daf9e0584b0a5c5e3992b3cd21b331a5777e34b3c82953c8d7ae07079a52e7f9f67daf84e59e9c572ac0e77a9d9e39b6412d25f61ca3f8ff719ada60b0e8d2c21d6d9fe75562bebafc5e022a17f6bedd5c4caf1fea76d809a4666e5d8753a75e0537bad752bb2f8ccdc57e3de41055165cfa66f65babcc3e6fd58f3f83ed4221ff4634bdecb09a107aad7fc4cd709ca104e1ffb07cb8bc7f7565b38d3d60e9d694d2ced857c0fe31c622e21e695f5a9fc829519b6dd47f9bd5)
(br 189
(pk 9 26 0x94b382cb855f1a5c673143e4a039bc13d57da9c4b8271eb961012daaee809c67de3fd4ecf37057336787ee95eb3558739bbec67897c58f3116d7cc264dc1f567dd9db76d4aa5c8b5725e312ac3eec5f6b728d561b09239174e2d57cff15755efca17d243cdf5d82f8c71aa55b52dafcdec9d4e74f31ba55378ff7483ebebae302d25958fa1b3ef2acebb0eb084998942bd2927010ba5d6735961092e8598a6f9bc844becb8ae4823fc7353b2b0aee780b1e5d87d55cace09dd29d59a9c54eea1093ae021ec26f9282722c7f8caa52aa730d9d9526ba74fd9f6361d0de41ab1098a5f0dc7c95743ac255b7c6f1be563db8c3c49a61f458b5370f77c3602e2d6e5d32950badc792728f65f2565b38076b97c27aa51ae8a888598f65d597c5cf565f3336bed5528fb1b8feb00385d509ccb4e650972ea9825b4a845f6dac2a72bee8c26e0457128b95e1bf832e6524c7a5d8332bf52adf364fd74b5c2a6297c330897d29be8232735cdd295edafb53867670dba5663e6baee7942cf02cdcab670f97c13f1f5)
(br 182
(pk 8 23 0x19370f2ac03ae33e26ba524c16fe6ddb651fe01f3ee3599c4073fafda44b746500e05ddd86b2c1f216b86b21aceadd621f322e9acf133f811d86d5995e1e2ffa1247aa6f83c1bda85b3d2ebae9049988edccf7e58fdb106dbe4b97fbcd3189d02d46df33e3fc84cf8f833acf6ea8832e554e95e959e4a476b1367debdc6cc649aa05df80ef7b1db7f814af6cb3f5c10d508767a425aa6f86d2e83afa693dcd7237eceab01fc9d66839beb9e2dab6cfd2bdd2f5fd45f52ace691a5742d9eab33f9c096e87f75e8c1f6a6fbd786ebbb4ba371fedba6210843b6ac375464e3d3b26b90943131f42c4b7225d70df3eda41349984a66139e1f3a5d7616d2ae89dbfc8b1f15)
(pk 8 23 0x29dd2aa7f04e6938d259e551538ed01f57088aafcaa13ba4afba19a5596bb2ba9dc4e953dd19458667ce674c45db4b3c13bed2e7f2bcff013afcaf5f17385b742b536cff0ff0b4b9420b07d1f19c66da4edf07e538fec690f4bbee9c3750a9dfc74b4a4c3edb6bfaf155671e694b8dcf9ec40be3017c5fc0b9fd7de21f0afaf196d3424a8dcfff31c42acb0b0fa5cdfab0be8ebf05bedd69debb65719983266691feca1555b673c042d959be123e97d7d0b9fab92aed80e55fb2d5945fe7b2fed0de9c3cdb57a5c1cd5ccc0bab15f3eef5))))))
(br 106
(br 135
(pk 8 23 0x1069d6d12bf956e96a071fcbb8684a3f9198187c36b3a4db577107545541fb8418fbb1541fcc6b3a0d777793abb19b6a87273e6fcba718fab8af1287caf612bb8fb81caa1f95e93a0fab8ca5ce3bb15ed543eb2492e4759b8a6d90cb9032ef74eb267f64e127a9492eb2bce4860711d66037487598c5df72dd85b594456f92742be8641f93172855fff047a15a8d8bd835f449196b919b6d3b6f3fb064c65b0a670d91cc5032a9bebedd8fe7f807ff2e4c9fdb940de7657afa173f47c3312d5498ff51ae4af5f42e3c711fe94453f47eaeed4e843078bb8a037c84394036f8077d1591)
(br 165
(pk 7 30 0x38eee228add842e10c2a9d2531595ae5ee7d841ddd853abb5602156d995fbbd3dcd6223d557dc1cf76f91cbbb27f0fdab115b2cac2ea10a9b998a4ab94e9d7f582fd27dd9c5e578d61387d8cddcab172ad4ace3e7f367a449cec17c26bd21b2b1fe472eeabee9d2eedf3dd5fff1aefa7b8cd56cce385)
(br 120
(pk 8 30 0x5aa51ba86dbafcf62f0dae4130df4a578ccc5008bcb8aefeb312c9b6c93d72d47c35ddfb0af57e335cd62131436e90fae5f68519b6d66372d53aaf1e55ab00ce2b5ec8115781d7648e5091aa3eb65b6b90174aced4b56b09c4aaa43ebf65110ad9757226857180ebb5095fff079526eb34e86daf7d1ac6e3d1bcb95e1b285f7ff32f898837fd55b43ebea0fae4bbfefe4bda8271b356449785c22475cde6fafa5787ddf0cd943ef5076d893947b53a77ae7251cdd250e0e933d86d2e2f147ae5d032eeda74f6f4977f37ea92e6d9bf5614e3b301ce32ac7d0aa937c2edb370af56ecbae9fb04f9f)
(pk 8 27 0xa9275723c7f445179983fed2b688503719acfd19b65b5c6a8090a6bc242827f085c66ced6c85cf90a3367d9617dfe2501b8c54db33b7b9980e2d888fdfb718fdd12976a9fa1b238ff7184eb359c3587c85570add0b8958768ab740e5deb4c1edc28785f664afc443de8fe0fe119acc7f33070cec6bdfbc417e342dd079938d96d7598cedf938d13038cc829d3fbedb2cfb3b315ee1f215d294850ce1e22bfad25cff070787de8f78d66429fbb7524b84c174ba38ff3715c9749b2bed54d9d75985e2e6b7322434bd0bd2ab24df4287ffc2b8dd99cc95080c22ea94dcc5e676c9df63e808270aacdd2b5498bc17ba5d975559cca1fff9ff09ee331ef625c0dbfc2e1567db2db0f8f725dbf74c96c87dff719fa3feaaec8eca933d984ccaa36d791))))
(br 90
(br 120
(pk 8 22 0x3de155d012ea0e9aedd6fb24ea8af565a9b83d2715c2a03c6128e633a6bafb676068dfcc946ec5bedaeab0d9bc1793b65218495e02e63b4ab2ea639702ff05839bdef6d5a85556e260b2b81a84e32086e03d30a9aecab50d9164a3c37cf38c232e1bd09c7761b84e0538d9408d56c8495e05da9701827ba02fdb58baae0f1baef18fe8832eb95f9cc40e2eabce80be335e9d79aff5c030861e4c7a67130686e2597110482c224a3a1bedaec370a0d794f6a30aafd77262519e2cb60201da01aa8bcca3db6dabbe31a5c76a6512e2ce65085ee8abc6baa1128f07df81aae34aee0ce620360cab27560f850cd75b20fd33675c041f26eb0bdec576bf1826ec2512af9791)
(br 116
(pk 9 29 0xcf3486db593bcbd76bfc59b4dd54691bcb9e726e2fb0f759accf60eaccaf7d56affa2c66b4b1b897f52add6a4341f2f743a286d2570b8ccb5dba74ef17bedd697613d807d405d50f37b3b0bba9f65b7597ba5d1d2e8ab5c59da73c554bdd370ae2f3277ba9edd72615fed2ecfab7a287d45e03bac86ad5d6aac2ff25eeaac2aeaf45d7b9382275b745e3ca94be2c33c4c584f89869110ea393a1e9ad6ddc53b85566b75ae708a16b398acfdabf5d99e3ce3662752b3e5c579742c09741a5dca551b0ec283217499de95ae3355b3eeb04cf6bf652d81fc42e6296cae1b196d0b33f16bb1eb1784c27b4715dd5f2172c65ceb76e6f314b611679d78b25cc5a95d06b59e62b75b99033e5767d25cc5678fa6e61762f898651d9d977883693553d0bae8f07bd8b11b4998a97bf24c8e2597c1976f90f95d748ebf156991)
(br 115
(pk 8 31 0x3dce5a624e9d9ec3133240d3d094adfefb1fd0e96ce23e6f0ab6a83bcdb66f875a6694b8672d87cf7e4d6bec78143b877fc875e16d385e23245b65046ff55ab18cf5016f7aa033787dd27af9da0cabb8c06692d9ec5e42a0806f441e79626c90cdb63c0a1dfaf31097e5467b613d0f9c76814336a69a0872c1034b18cf528da4abf63e81caa1f09017bb4d6a71d584e018330aab58caf69a8de64c602cf970f9576a0f434dcc85cec441ccbb8846fccec3bc8be29d3ace4770f7310f9c7a9c78cf55dc4c226d3fa5509cc11507c154a036cb273e413991082b9ececde111738854c15f9b58593e90dbfcf40a5b715b21f69845f2bf115c61e6f2630a9be135433177d954640a5b37b8c0cf794338b)
(pk 9 28 0xbb0ebd0337a24f0b56ea4a713910b87a931cacc2d52475face64e24c5b72d906e268c645df3d1ad0b0f466d6995f84c4bc4a0a6dda9c69d4128fab48f10af768cad7557a1f0901814db83b3e4bf6348f64d7e4ef1ba4d3b31947889ec692f146d3d403b585d22fb09c7bc200396c21bed277a85753bd46bf2b4ae1123aa59f0b6d61370d21a6edd599c0641f71c95c79de03a8c2e916d3d8dd87163de7abb589eeae5cd91ae6fb6d5625032cda43a23c861fb112e65ad08e0624792e1325c5c73429c4d2072ade9c66e2380f4619bbc4b84407411f708ab32850861b81d72cfa44abc58545e6957316b380fb5973c246a8f7cb8afda63556704db722d4671ca570288bbb388938cc2c54329151854ef22c0a8c789b48b38f5f8bcafae1d2a875676dd95ad0a7bb6425d15189ec5ea1b2e78f7f92b9ea08d642d53af5db5d2356194b9b869d374a5c6ee62cedae03c587a3bf6026e37a32c5f5eb))))
(br 135
(pk 9 31 0xf7e283a45843e5b3db1641dfc508f9ffa988950fb69dec205e9a707868a0fd7f83f138e602eb4bac6575f866f4922447ffd941feb9d22608fa3300f942c8ec4a04513b7b0a430e98ab107f81dbf8ca44c51e025765486b175a5fdc3ff3e4aed83dbeda6d3aabb2ac63f54557fdd56a3353edab1e3a607ac5fdb7711dd950432ffc1d94f8f193ff2b54db0cb3b65aa4175f138ddea162cc12d6fc55323e20a5524cae28fef3ac911edb5398b932b47383dbe1d59b694f849203e44f733b16da609fd868c731b4da7fd553875b795623d0eacd85d59f5c9befcdaea3fd5c7f62cffaba09a63fc53e3cee7e91c83c433b189546dfeea7e923ff69b8ab18f8a83c45a89da6538a9d5053adbb88078c977f6d67ca7db0cde9b4a783e50788997ac0fbfffc7b4367)
(br 165
(pk 8 30 0x3daaeaa8db6b92bc79c7423fc47152b49d8fae93152a4915755d24edb5f3b3b7bd42950af5929f61f6707c1c1efe613da715ee924eda3fd847faa0a2c7ed046bb32ac4187f6877def135424f96ac7fafd66c257fd95674ca159507d49b572e94ebad4abde92599f63fc60f7dbf8c9410cae3b5df314369daa7f7b8571fab0eec1076f05523fd93ab7fe2c6acef36d0b2736bda86db5aa8dc6db9fcbc55b38536e7a3dfb2bcc11ad32c277afc7a3eb39968ce34907e4fa54945e8386702999832559c169d59ba42a5de54838b)
(pk 9 36 0x538d7256476763fc70685c477699ed7d2bffe37967d72fc1e558450bc57e1ff6a64b4c4bfffa90eabad4e589b8ed15415d44271e4e42e7635fdad7de7d956dab51ff557f4238916558da457e35a7f9fff7babad6a09cf7546be0ea7c18ab6daa956f7a35b810b254fb2148b325a62cfb69bd6aa107fd98b55e95edb012b6a4eb1ef917dad5c47a9e8c56983a104ea191cfea751979afd2156931943eaf8d7efb698afa0fa10b5a86c57da2ac79fed5b955bc551fd675ca87fa57a6649d99aef750c957aa3379ed4f2e2adb5ae62a752ad307c2ba9569f2843b1adc0b083ccc2c7fc2dbe55bf38e8d9f151f60cc2ecef76e25116f6a95c48c9afc52fdfa1b37cd7971dcde55b30942cdfb27ffadd2d3429262ab51422bc6be95edb02c09af830bccccb561afffa1fb04e7dd3a4954924592b6e5ce3cdeb35f40466db7bb3ec25dded94da49151ce4717a08a3d7329afff37dd2d355a48ee95128a9ef410287e2c126f5dc25697d72d5f3d092afea749757187805be6bdf5ee41b10495eb35514ebfffa495592f9d9d9239f284bc4250da824afb1124cc7f7a55e351997ecabef0cf10f1f))))))))
(br 137
(br 134
(br 133
(pk 8 40 0x2c075465d5965f358b48f4433771566f11ce55bf02c6caf1ccbb08892a6c49d7e85c49a535eca5f676475898a3e85fdc9d19c59d4bea63c9a3edb09dce9af8c535b1458b7bd99dd68fe90c9780b69bd9f610174a061142f8f14d3a0dab45725cea2d651c229979bc4a9a2f61f714cd624af01a6a4e9bf68be53022fa68f934a78b1bc0e75dbba1136b826ca573143f44f49ee2cfb6dc6da53eb16abecb6b91d26e35626dddb9d30e2752ae83dfd8374bad549bd77718e6da021203b6d85d5df2d8bd561f7b)
(br 175
(pk 9 27 0xe293ca7e2392ffd95cd6ca021d2b5b719659e92abf7c9c54c23aa59af874ae050d69c5f554a11815eb48071f1ebe473ac67ccaaa4f33254a0b294cbf2092a79d4e4bf352a49e575681427dfd38be477411a8d2a413d7f538cad37e1f1a57c26657ddd8baaaf4a4e3ae07fae2c6d3f9b9928eed2ea053d13f16292aeb87fde2a77f80caf11a74cbbf2264765623a514ed576058bf443e032bdd2be8d4fd65e22751c42bbc6274f484af01b2afc955c25bacac7d2bdc4461f16a436b91c5c4bee3faed3a4dd46b2abf84371afc0627d1452e1a6b73cd4c4344af37c6a935382ecadac6bc761df712a8d5527b62563b114ae1dc58c52eefc94f629ca551f2a94ee737c9e3b8145b92b24f95d6a57806d7ae71c9fa1df917d29f27d7ceaacad4e35ba01afa7e85f5d063160eba3eba40c42018581773ae40b14c0f5c77314d1d8645c176b6560bdf56629ce9fa651d38ad52806b56babc41d273f47c6aa7e28f)
(br 105
(pk 8 28 0x21cfe61d77586e9413026461e123e9d1aafd2613392805b42cbeb520c132614c7eb9f236e2298a616b577dbcf60597953844f099740e0cf106c79493af7798ee791ff5c27db43ee25aaf8833f84d4316d1aa12b1a8caa4dec260b1c8b75b6d5bbdaba55791aaecaf1829e555f0b8be322df7275bc453890823dad62a91e13ae5b0620e54f35d1f06c086a1f0bd4e1cf3298b483db84f9311aeaef8d94aa23750bb8caf0fae8ddc5840e01854a60d97aeb29ad7f9f274a5a451aa2304d767e95e1b3d8bd9f6dc5315656d1d)
(br 91
(pk 9 27 0x5d104dc2da214af85a36748f01c2935eb86ba2170da75b7dc74edb68a53a12576123bdc2e1b5fa89ada4167484b69e72bac60b0dbed4c539687be77b86c06d73500f8b1b6d2fb2da9e1c640194d048ea2ef96c472d4a77596d70b5ed7c46bb32cbe6452513f80729e207968d4c922d4320dd22f7db68d8066b37d46ac20f1db69b5bd778411a98cf5d517c877f0bb5c82bb1a72c5ef761196555bad8b7dc9944076d94cc9912c7603826e29ae530683dbc5fcb276fc72bb3dc6c33c48e06c7ae91d5096ebf807e30df685ff6716dd38538b15e4ca787046252a1163b8dc537bbe7795d0e49ce873bada6b2a81c52cac201cdc1fa72adfb4c1ca720bdc6aba23239a53ac70ee1b028d5f2c723b0849eca6375fb683c6e0b0184be45f4423ba20b78dfee0f34dd9e45351ebaa3bef63711b6e572529ee8bc3629fb00391b687da482a751bdcf2bb07d16dd965de2c5ec2caab75bee4c29becdd45aee3177ed0fd65b1a48c3cc1c9996aee2bb7c99f3)
(pk 9 30 0x6d29253f8e546e305dc6da533fb13b785bf14290ecb6b13c9748d4e459ecbb8e638923974a616079fc06b5971afcaeba1265858d64f21bd1d10bf6e5128890db8ab3238e48b4f0bc9eba298707b2c8236dfeaae94e2a556f5f9eec76e2848fb497e7ba38f347a21253e065758c5e17107ac9e705c8e641d9077922c1e4151e58ca82cb2b9e5460efaca729e383c1f962a71b24657b8b47826fb1b83b3cb1dd7ef051048e157bddf519e72ee59e7e41e04446952ba3b6dae1f5dcbfe2b1db6e5b17b2c4a3c47349b8d2072d01ae291c16db22de6a763b29fcd72301278794801889fc163b9e48ee91ab08ff2605bd96806c2a6da5f3ccbe565b4167927b2cd20375d1aa32238e826f9e27baeee247bb039531a88d4e57b09bc3e3771996e20494065f6917c1f748b5d88c364753b6b89be0b011f572874eb1c649e5229aef58be0736d58110a97d6a299f43380f7585c5ae6dab14d50523dae6be501c6a0fd98dcbb565d5317c6e041b1b975a58452d7aa07dae6e2305a1c57691a4d48fc6770bfc657936b)))))
(br 89
(br 197
(br 133
(pk 5 22 0xaa411f93dc775566bdc6aab23be57ca6ca2fb7ae70abdebb0cedb6b86ddf2d9ed8b)
(br 105
(pk 8 34 0x3a2c83eb9fb542e6b659548c7808fcaa3a4760f3505ee70189b075d304f2a60cfef033b5fe5780c260e3f639ac073257d468a39ae7010ea4e04b547c1c463fd8301d1a29926b72da9d8eb9d2aebcabd68fef624fedd9f43849f897fecba2fcaed07837f7c65cea77caa5d691da0fdf0787e458f6bf5402aa8ec6bf18d9c7d6b6e2ee3cafba018724303117c49b7d2eed77c658f84bdc054e39dce168e8bff65243b8c54414aa0eda1e1db3974a1b2c2f2a0f75eef982f78a4abd6b6e0fe326c3b3e31d7f680c9a042ab3b48e374cb3f37)
(pk 9 30 0x46472082e11969ed3c6a3c1e925325492322d76651d05d96d2cce5985ca44a9d8f2b95455df59c1cc0ec5b6e8775bef6d26f18ce1a78b19f1cc7388ce7f82e1f05d24f9e8afa565ee532b57c3ad9a573c9de4f19e9c0fe3552e7255540e5719d4e77b1c7fa1cbed662eace28797c5f39c725685def74c5879b9ae5d1fd7d2194c9e11a3b5d94ba54e52aaf8f38d3bd7b1daee68dd562d87433f19f85fe2170f93d8b71acc33a9fec64352eb79241ed25d172ea9855ef7bb1c69bb0d407599283c073f4047de90aaac6eb38deba2eedcb00f98cd95f2e97ca5ef546f536b05d574efb03f885abe79eb85b219c4be3fc7e47aa79078b8be47537bcd9e30bf7408af25f717ec6a79a4d2681d776d34c47b2291bb1d75f679c59dca36cac6032baeca60faa11aaa39ac5523039f6db9b98bba238a849ca62c8dc6778c9e42ab3b6f967bc2f34ba71b68a54f905b719bb3ca9fdc69919e5761a81f105)))
(br 215
(br 133
(pk 5 21 0x9aa2db3047d0cea955bde64ba8732f5ce579576a4cf65b0db2b5c4b8b)
(br 105
(pk 8 27 0x1242f12fdb8c7d761d5f04def093d83e9af93780c33848aff72b9d79fc83a506ee700eb63987526a91e31c7da46e35cf246f95d9bd45c5ee412797c3d4c1f5d0f3dcdc5449119adb4a3e30fb383e03d70592b58f8a22c26eb5833c9059601c8cebf2c7190de3c1692753fc53131071e9596831cc7f94dd4d6a1992027971ba0f1fe237b1783c7e6e3a9186e64dd6b9d78bf681898f5d9a37d3545f2f7a4dae1d1f93c1315cbc6e1bfb1ee16291f9247f8cb1c24f2dafb3d83f2dd482c1ddd5)
(br 175
(pk 8 34 0x9e38baebab9d961f20ca4d619c57e3118232dd95f5442ef7aed8ec3e79c8e57bddac2ddb2a80fd25541966065dcceb94984d16a853b24769374ae44ce90d99f5c0fa0d18bdc5316675f521b2b838f0797cba46609d79951df265bb6583d9232876dce3d68ae04b7831c46701d661749bad0171bd8170ce3c1f07276476b93d9fd6349b8c07a88335a4313c724763e9fd21e567d72cecab66411963bdc09bdbde5d572a81d76e9012dd4955077158eeb57d0100dd5338c83fb1b355c5d202fb1d07e2cd9a76d)
(br 91
(pk 8 26 0xb5d156758dc5aedb773f7b9dae871ae3e8f2935ee4d7db54ac605016d23b5b84633967fb0fcff03cfeac0b8faee02d97bd383c52f7bb007556d69178c8fe4ce2a7c71ac04f3bef8cb3e2c6b28d537154fd76051fd4d5255979590f849d2f2e255375dd4e55030de3f742317099cd7fb8e339f64373de9d778fe6193481bd71e3f1a71c37a19ae95d147e1b0894d5617c07d15e7588f7158d8359c646e690163d535ee4b95592c9852730a61c6c94d5279c780acea26dab5dc59c7b65581df707)
(pk 8 31 0xb341d525d41c7cf60f692ef18541f020f376d0decea70caed59aea6148e9ebcbb859a49575b4043e60977dea9547d930f11b27c95d1a1db759cb61d549a4820b3cbcc7fb16375393c713e22b5f774ab37126838b0b73168e461dcb05bd1f19477d17f1c231cb11c2dc8d7c7b16a71fee3638dcee7128c7bf8132393d93edaba2f8fbde1269a2073d57985f64e5b8ff14576f36a98a78ed448e30482fd3deb38900e2e7e15c46693f593ecf9ae3e41a1db5d14bb01b291c136562327f183eb66b815492948dc0fd7531eece32567565980e5335c2cd241bdcc163b68c8e1a3eac71ab37aa1d53a4dac440fc5847c6da51a9aabec234938cfcfb7f2b8f71ec5b2cc9bb2a9ac543f3fc3923aa9b8ff4e08c7ac47efb58cf2f9ba5df105)))))
(br 233
(br 155
(pk 8 25 0x1ebbbdc940f675d4407724d60b48cd4bb6f94e7f5df7010ebecbb01eab6e0a0f39078fd77ef0571c2b8f9a4f2ea68e6578d404d27f279280c5ee49bebe6c86bdfa876d5fd019abb84855b725e29c538a3cf669178dd4e3995af5ec76e4aeebb7c9ebc35f33bf1558731e7db823f6da68d97b8f1f84aacfebaa1dce0fcceb183f89351db1c04c93bcf6c58fe5f20ed6d201f1befa846099c50fcb7c9bc694a4d6d6f9b376a21201abc43a5f7388a9c7b7364ded715fec06f70137c3aaa9a6a553e57dc42ac19a5e46b8f847b4258ec18541e22f5ea9553c3a23bfbbbbd)
(br 95
(pk 8 31 0x75511920859064a477547d0280b3edb0ea1cde1ac7a1da44fdaa7015d5fc5e1bf1839cdcef67cde02cb74692cc7dd85abab394d76038b0141f39ba9bc070e807cf96755419d557aee35db17f60458f963f5f64fbb438d29205098c7fb2b80e50ea809acb6cb0f178dcbee37a2cc7b3e0fbae362d2734aa4714e06c7a7d567a2f26dd8fcc73771ae9662e6baa81cde59d56a7f72ac3d546ebb97a691)
(br 203
(pk 8 40 0x3f6e0a5419c51d63b9a1064b34efd306506aecf87c9bae8735c03e8b431e83424070fa730d853397f409ac4abb0507dc9b7660f5980dfd672ed5a9cde36cfc9e16dd3d3717543c4e11a980ace37b9c0ad1ebe0323b8d5589e58e03bdeb71943ae404efea0fc7aac3a37439e979550e8eccfa6f181fb3da15f73aee6eaa18744180e686c7353fd89b564401cd55ace4d530f80efbc5804716681ace54d99b25a4d1d3582353da2f14c546e12dd0f8788cd6b35cea1d500bdc9a830d9fd4eda6b5c87f52fd7381c530f07d51bacec1bd69)
(br 71
(pk 8 19 0x7de52fdb552fb231a405bd8309264be7a945e348d7b4dc9a3d37d71ee66b1e0f13cdce3fb2ba4c5ebbd9dce3eb6a6b5dd696cef1fefb278bc6eeabb54ab2259ae92b699fdb0e8876993078b4fa3497b8cb30778fecaa4a37ea49bef16913dd7469bf01d73bedc6d70f9adf4bfd07875741e7a230b43c36ab963d4f12afb4be42d7912acfecfb0df19278b17c4a3d544b75c6fb9a555d7d87d563708d1faa45af)
(br 59
(pk 9 26 0x6b1e1daa169b90ef4552324b287daeab1fed076e8fa71acfec0f11b4aef52cd0f8b36555af34ded202d75c9ad7d50c6bda41846da7147cd2b8ae5ec71f41e6e25fb06c3ccbf7c66dc58d601e6d98aa3c72baca77c959194e64ba7d12e38f5753423965c108d966f16b88ff5f46ea73ce7a0a1b955a5c6ca4dba254d751e7e6a15314ac587b5c7d4d12a6d5079b807741fee01d74066ccd6d1348eabdf2f4cc5c883ca6e4a89e9c7f63eae72bdee02d735d666e6b7507ae8d6a602d701e68cb2d2cfcc0a57e2cab2993cae7ed557fa4d556dae4d74d2d0159bab5e1680bf66b3d38a0394e683ea9af62d5fea4f956441e65b32cece1529aacb31bd50dcab1e1771896e9bcff4c6da555b5c4af453dacab362c7d317f65134f19b5ad222501b5e6c9cbfd)
(pk 8 21 0xbad287558fad701d430155602dd359eb5ea89df1973a0cbbd5b4493480e2c2375fb488e2a4dd405af12e9b164938a461f6b82d6be4301e68ba6afb4d20cded7016d599ad93bbd6e1ba680ee326c86a7c9bd4ac8076f1bee8735d7926e59b535e8f53c59b7aadaecaa7df63bb8a7a4f12913f1d43aa93d1eda5d9ae30deccb36f26fd8fe3f2ef1accf4ab3447570ffbb0cfb90e6e0a26d59126a7894f534055d49a8755a5be7fa17))))))
(br 224
(br 82
(pk 8 28 0x28946cd8e1d017dafa176d38ad35c94d634985d7d67db406683c5a9acfae5b42e83ac4c0e6b2aa0ee2883661b7d84f1e3abea431181fa6ab58d72beb16db7d8a40e55b39eeabb441037389ef9d7d7579906e4bdc076d0108f4f6453dba88f35ae47f039be16ec8bc05b566d30da1c658e3fc4611d9c6e1bfd966524d49bae2c93174a7b80a0e17698a816f9debc5241fcc4625936dd7d2c358e28a781c396588c5c9a64f301c1493144a52707f738a9338fdf649a1f8dd2e99b24a3787d71ad54db3deab48cb6e8729954dc466ce2c2efb2feb2b71365acc057e16de91)
(br 114
(pk 8 26 0x1959f92b02ca7765d9c137c2ef72ef138e5c6295d1fbd37de66bed226f7656dc48cec2e5d125bbce41cf688458f6eec7651f895dd704c4e9ae38ecca091e0bcd0feedb405ee382395139c638935cf71eca3ea2c517a662bbbd7b1d9be078955baedaf0704490e65cedb54fb139f9c672c766f9681faecac4ec583429dd9c5d7168a62776f5b7952097612e2919c6ca0fba9a5fcb01a55a235a6fb84aec7055a5d26d591)
(br 90
(pk 7 17 0x14576b82f75f9c6ea6b5f4cba2ed92ebd1c55ac581774783e5685dee6f1907e7624c75de33f49bec6e779a44de374ba8209c5882f5c64984e3977dcb72eedce295a0f2b4f52b6e91515f17d54526bb16654a3c7f763ec4824d3b2c737d742ed323)
(br 106
(pk 8 24 0xbe827c92379f893c9498f9591bfdcdf388b8debea99d7ec6cf14a6b111b6e4a93656f737e680ba4f145d4908b78bc7faaec60f069e97435845663dc6b180b6ca446fb1b325435c85cfe3fc46da02fb43f52986b5d1f715b40567119554da434ed656295f42e4a02b36f83eab3407c7f147f88d958b4d76bd5671744e331e20f7da6bdcdf9303dbf644d5324bec52b35f5b293f5e5b946d935e90c5e7eb2b7526df5ee3fa2c64923fd57761ce7f2efaafdc649cd5980b68fc7faac1f726e8d7ebdf617a226d591)
(pk 8 31 0xb7539ec3a873d1bae9fc29ab3ab16871b9fd745fe88b3fc162d7133731c81efeaad70cec58e5746eab1ff4669abfcf3976642fee4907cfc9b632ef6e1f919940391a0ebbf11befb07ea6458ff0d9a6ab3e1f9486953db1573b0a8f8a63aa262d56db94fa7ee1a6ec776d1cac61d02ec9c61e7f11b6df61d0baeac7772a87d7632fb096c94c3bc50fe599185dae57128f87e524ad958ff7bb647245b79694e6b8bcd03c461d29a0ececff89564453c7b118bbb519045a6b5548b6e7a1d1feab2763eb8db472495984665c53403a69f847f601ec6c7931e97e1e2e41cf464fe3fc2adae239209240391b487a3dd158320b68747fa2f3daaea9eec9134922eaff6383cdc13f7ef)))))
(br 133
(pk 6 33 0xba5f519287c2ea264a8632f05b743b2d9f5cb6867549e8d7348ef7baaec9a7e25db49bbed72d9ec36e3)
(br 206
(pk 9 30 0x3b8f55a9c3bdd0cbaf1bb59fc9e27aec063e9e7de1189f13efa5dd8c2907729515da1c7fb6b8df6224f5fb6e2f0b41f4679d6371ba55692accaf8233bfc6d6be96375e3381ada6ce588f7bc03e2460ee3fdc79a2be9e758c1451038435cb594c3a35b4ac4163d9f6ddb6871955bcdb4f27f538be570f5385c1653512aa7ae75cb6ee8bcb1c58d376374917cba3bbddae3237539b9867096b5d93f1c3baad7ee35d0e081b33999e8c5e58f10a45c36e9c8dae3922dc546e37912191fbd630bc51a53de431e32be552f9bdbe03e4abe3d56791fea7710b82fe65a118a4f7f67b9b5a4df2984726a317ac78b0ee518cd3b5d8b71e383d6777d63179a54e3dca6ec2c71291be69baf383cfe5f5df5f09a21ff0e209bf5023aa20e5baf87429ba3db77558cf27b17b1c4ec37c68767c35f1ed08cdbc64167d434987a3b08c6b03956e8ff7b8db9184d633bebe1e01dfc23095d4f1aca79f14e1c230f1169e32e2098671f8ad2119c69e7b1ee9c5e2bddfb1540eb9d26c75f424af0eb3e0a6aebbedb47f69208bea323193be9559def0abddd5832bbc8d34e49bb049bbd)
(br 105
(pk 7 27 0x59e686cd6a25bb3e871935e9f3f8e47f925b76d7db1d7cf71f20ac6f78be7e6ddbc692f9a7343a290580e698b9247e3b826bf63b8c8ca18da4774823f6b8a56338abef91934e1c5e7b08f8c2dfec6e5ddb95c236384f2c5f02c77658f63afacfa9c7f8fc92fbbb2a88bd714b6bed2a2f918ff65895dd027b736ff2414f)
(br 91
(pk 8 25 0x387d6353ace2f1b80afa15195d80c559ad0f01a39e717b88dea8b9eeab27988c3207b2667711fd19637bd55de0fda6fc3f872e7120a48c3d4e37439fc6911dfcfd35c563083540c3ff78d3f3093784721916f91712191ec8bf77bed6771aad0e2f1b904c935e7b10771e7f0dfb8822dca7323fc72e87d36e0e399ac7e3caa36da1deec0567364bdf68758c7faf9769303d7eaa69ac3e0fe9d1)
(br 77
(pk 9 22 0x777bcbe2087aeaa855b7960f966aed73f07e89b4af67c7e7f59a8b5db6030dd183d66d701b8a292aeab895492070e7f71ae3d73ae95757641f57b583e34919fd9431335ea9ae3e4c693a5aef71e3a4b6a83c98b2b2aadaa4ef2d659f7dacc5fda939a550f86caf5113c2c57b78083fb543ed76c87436832a8199624f30532fdc736bc348f2add2aa9b6c050e0fd9b16a27bb6acd76685cf54043fa161223a980deedb3df37a59a298e1bd56d62cf79a0f7167d8b039961ce2b75ee60159a68b806f716b22e9b27a65aaa7f0f17b8d5690cae564d76de981411818469e1f078b963966762a24efaacac8179883c93bbf7075c6a22f11af89e5762cd22f88c781596e62f7ba0f59c465f57973bef89ee2327b1cd7e2fb62d4edaba0334573497c0e01d8b2afdc6e11897d86f546b0b75cd2c58f24309cecf714dad547348603d898473f2f9dccb0bbdc14aa1f37df07)
(pk 8 24 0x10769276093701db21f86ed3541e41a2551a9c5658f13d550703a4c4f0fd92a812ae994ff66b8b82daafb62d7d69a980355f6a735b4d66cf8a5c6061071e5503b1c053d4e8edb34bb208fff707c3dae0255c38254c60b2ea92441a25580e2938dd1971807f7b1cbe026d1d1c51b299fad337b8db459e58c91c5f646f122e944fc4de025f59c8c53dd97fdc6f2fabc2bd571c9b5becba0b8f6d07f4a0e71d729a4324302564cbaaa707b64468e2fb5ec60ff79a771544aa91b6e039163fd2acad2c5ae8ae471e01d56ecb11c9483e687f630ab887fef26aab88b759c7f8182e37d1877f7a1c2ab395c5e1d1bac6a2473cf4f87e59c8c9b8b01c65772c1dcd776baa7f705))))))))))
(br 197
(br 53
(br 133
(pk 7 30 0xf06e8fd769ab15193bee05a7635efe058d8ae642e3cf335c520d7724e031066a0686caf2efdd9f4385c8e95b207bd6283ee73ddbd7209ff3b65e7557737947dc06579439d0b8169db33ba75caae24b845f659bc065d068950616a763f8dae57385d9f6174a1c7c278f3bcfd4ebdddf7486c1f561f6c8ff0b91c0e2fed07f1b6c04bb8b)
(br 105
(pk 7 21 0x1fca4783f89ac6ac2da016909fae9d03078a8523ab394c3fd94ca52dad7aa14d4b3e1c7ae1529090eaa4a70e2bb6b26b949254e9a1d1cc958557ec4107db2aadbd19b83ed71c7ae529d0d48c2365e211d49c62a0fd9cfb9a410a528af55a78e2562fbe4aef7aa192becf818bea6c4e3cd49bc9255118f092aa545279617da7dd)
(pk 9 26 0x349c51ed729aa82fef017bf49a4e9024596d94452ecd15b8d294ab950feccfe1b8f07fb9c5e415bb1dfcb07e51fe4df758aa4cb95239fdf25b599e6a8ce078ce476b9493c16e7eb18ff2491d7c695124a8db46ec723ae854c7531a4fccbf7803f586db5665b00eaa3c2aa7012e8a5ef4a9e5ee6f0af19741f5f74aa544050e6eb39c6a6d61ad5597ac8eb32d8a47f88c2aa755b5ce2f31e3c9f90e0fca5b6f59cb4aaf5e5317ee9e47f91dee497bd630153cd07c292d0a668549a3a53173b8944ecd3aae319ce219ee9c7672e8f0672b72a8decd5207db987be576a7295732b7c92826470b8fabb3facdae2953bdff621fdcd29a233733de2e3726a380d74c72d3c93f161186e7e3fc23c70569c641ed75314fec3fe21ba48def707e591c06dbb3e349bb1d8492154386e8753d31a446fb7baa8cd9c05da48c8ec77f078a5670fc7fd5717d91eecb394c231d14becf38b11c0563248e58e230b8f71fef65cd05)))
(br 62
(pk 8 30 0x7987d5a8bde1b29a69fad762c0a94d340566efe9c3be4b601a48ff2ee9c497f7d8a45b538f1972dbd632ad1c47349c47aec8cf2338c86b34f5b16fb083963249ba65cd32cd63c460f4732fde7707fb07eeb3b6e5df58b4b663e583d047bb4d39240246b198b79087eb6914a9dac1f35c4e2a763818291e691fe79db758cb6e279018c90492a75715feccb7bcdc5311dd32a38287bd143b8bbedb93728fdab28f59df412add61e57d0cf20f9bede1b81ad7533b8ff7db92033faf9c5ef4ab68ff2d9c6eb6e5f3e5fd4e9e5d0fe3c0a32a31dd633c87e8a862aaa40d6c87db63f2ce376c72ebf4328e7102f786db7057165d4d7b9e48e5b53558bfdf1fe876d91)
(br 71
(br 133
(pk 6 22 0x38bdf94f6ff6551893ef58ccb473c8ffaae303e6b583d8a02b9db4dec72a878f9ecbb8b)
(pk 9 27 0x1c66c97c7faab2b5b1dd60be0743b5b1c7fb49fb9878154eeb3721d9525560fc59d65fc5f029965f01f129aac5fc7ba550157404076db49754e1e6e5d9fd8e921fda43ca665a4b8c531723fbc00f55a469876d90f66cf83cddc6338070675d0faa4962c042e1662c6e69a3a665fd93d6646c19e7657182e1e5b95486a23fc133c9c4fe16c79edb74f0bb5cae33925631909e3f2c0fd70796a1cacaa8d5b5633c8ff37c923272550fa3196460a07a78091d76fb62d4c1efb07e2d467103aa9a4ffef095547fb9c574a18f3b8fef7b178e60cb6517f438ff0ef957601e35f9a35c3cbe7faacf9b30e5d4a4397dec03b583fe4d7ca11b2d0e3fd5279639ec33cd078ea9c0f9bc60f32df3753c1d6d65d649539bcf24f5cecf8ff43982dbb1c9db6dd8fed7572e8113c46133a6f19bc95521a8d8a6e3d726ca8f6aa7fbe4535708dfc278ed9c533726a49f25fbbf6712e8f0ff0daf8480c3e87758dc030211d9d9f53855a471d94d2bd3a1257539a5ee399a629574d7f9fca3a6354d310231555c41f35ac2e71fd7be977687fd76d6dc543a6bfd94bd))
(br 80
(pk 9 25 0x1dcaa3bdd977771c9540c65f21dfde6b86e23ab8e7b8e9b2be1de88bba6041fd5db01e7e552371b6e9a9bec20c2a1bd5aceaa359f87b8bd7b5cac9dcf3032adfdf63e55149c6ea1dae492388b1e0f532b26be2df7945dddca734d0fd62a7f5d24886918127fc72d2aacefb5314d6700ccd3eb19d6232487fbc7b1bcc878ffb108f8824fc14e365638ca0634f13d916c5e9b8a6f2380a7ebb3afdcc5aab298f762a63dd2fbe72ca187b06571fef95d639247af299dc8e38a3fe71192576be0eebfee0eebebbf79ae1f9629e2cf7828a74f34d70dd7c1c96e3eb1bde3de99fcc74917f29f64595c953452155575acb96a70bed3aa53ba6394d4eba2426537c8ee6b01bcdeef782da612ef92b5490d248c814785bb8ca6aa653fc95aa54e051969b78f7aa691497dc4f2cfb6eda873cfed4e49bb0d2e3328f1bb8bcccb960f125bbdebb699f8d2aa1ed74d2ee554e0f5329dec57b78bff383faa1fa671ba46f407c1cfccbe2f77bc1e44d99d2a77b6e3fd7c7fa7165f4bbe1fad8be05b4f6c5b1cc59d2d6ef855564ecdeda1be391)
(pk 9 29 0x2ec7b288f1f8572c2d0a8b94feedb415dbac6ea724ac6231474ec4a2737341c2380eefa0968b1d8aec648b256a7cac8d64fcb3b047f86ef2538b7dc1eaa41153dd56ee1687854462e77175f6c59dc3b9ba983277391de32fb2bb6e1ba9a9d634a9b7bb2af587efe873af166dd2477e55d1ae3da603b6d85f67787f54b15311d04f28380918467b23a0e45826412bac61509391676bf90511c19f2b259a003e0d4377c5a3cf7eb3c9244737550a756adf63d8d3f3746b3fcee7f0ef9f7248b5f05c69154d20be46472d90fe7f9d7c63f5f0decfed641302ace462ffb8bee30fbecdc1e571c63c47b5959c234ac2b966597d56ebd0ae137cb8c898dd74127b20be417ba1b38eec127edb1e2515067b13bcbb39c22c7a9ace474f0a6b6efb1613d165f7ab1b2aec8edb8be64aa53e93c9ed0eda3de30df5494258b58da7747f81f57ac9a1f16baca67f6bb2a86db9ecf202dae3613bcfc54ddab91)))))
(br 80
(br 215
(br 106
(br 133
(pk 6 29 0x3f658a62490db2b23b1ccbba50866f8f7142ab935b6cbaa67ac202d92bd7d2edce7b6d7198a6f)
(pk 9 27 0xfe458f1aead179747e3d676d616dc75ff62bcd658d797a8e41f8324aec5750d55443f1e2b788fd723d5652dbb09060fbd943ca358bf8c2971b0ba9067b65fb0e82d1f0f1fb65eea2aa44ca6391ce56dd38aebf8a194dd87eeb8e14c7aeaed2429a4c35d0f88d6f831f34373fc442971046ac1f6cb89b83fad6d07fa90e29eb0df8ccb340689f2efec6bc3e13e39276156dda62d3398a02b18e7bac70363d5906febece2b2f20f4906cff2ed29dc2a889591e2501a528e2b4eecb26ddbe7758adba60fedc64614dfc0a7a8f111ff138a67217edceb94460f3bb4ce1bbc822f38ff07d5783022972c1eea8358d76496f1188f1fe79c0599d635d2b8ddc67529b59d47c72cb07f6ed22aa9bac6e8701dae6129b3eba3fa2e31288e4d7d14f643f492bc57a88ff71fd9c524ed0b457b7a89fd8ebeb09247e7ce7d942f099431e231f0fd0749b13a31276da02fb118ff24cd3edc5118bc650e3a29f0a5d464b492874b71e322f6d24997ed89cea7fa0ff94385bb07747ce0cdcca7f83c52cacdf24bde6e6461fe537c9cd988f679638afd6c187ddbd))
(br 178
(pk 7 31 0x54a658991e912d9ecdea73050ee36d17b33b13b6ec73af750523d22b33deb8caeef28aa5b9c8534f9229acac0406da1175c5955e44b74babb7cbae59f3854a66971b162f3f80cde2d1cbabe58e8e37558ff)
(br 186
(pk 8 25 0x348f7de04f2d74ba0ab343b5ce3c58fe7adaf7b16697194918dc233d5d49388aac63d3d9a58bb3b8854262dc23ea39c4975ebe84622371552ba9d44dd3ac57f1568227f47c735cfe8715e6be5f123ac56362ca6b3bde4937978463daa499a3f88cde374d5d71d39d6bac2a2b3158cf639c24de4753924eaff564994f814ea9aa1a751cde09b2d8b091c7aacc86aeb2da49a9250dac11598bd2316e712f38e0c7823e2d731c2a0ec0d1c9bde9fe753d1fe6ff908cc73cac55a41dbc797ae2be4eae21db6d35632399)
(pk 8 26 0x2eaac926fafaa213942dc7c2f1e5a6e8ed95d2ac4a69d61308f431ec59272c1249568241fae96b64fea7c7249bf8ec7aa75dbb98ec25569a1e1f71391567e6bbca983f1e153fbe75dca612569241a6dc5ee279b102a1f035621e2ffcb248288e533cfc83fd7314ff08e7e641e534e9e9fc52dafb095dc3e14f595a0fc59259617d5944f762e7059af9362dae9a29a38aa17c436491488eab6655ab167136265acf84aab3a526849eaac749adf0b43c7c8fcc7a2d9e91db62f6b8abd54c04ab7f029fb06718e7299161fa38f07c885af9cff04990cab41e92119e8b748b25f2bb078a8ea477708ce5bdef))))
(br 233
(br 106
(pk 8 33 0x7f4388afa021ba4864a45daafba2692b22b845b3ee2a88a9921aa818d22929b6c059608d51aeeaef4ce0fc6e22fb149a576564dedf157ac7edb016d638ff41d7ee31183ee95494d3d14feb3853f63fae9783ed7510f370795c6e47d90b4cad30fd46b0e8082344acbdc0635ec8ffb300ed7276d92bc06db5cb1c7d6d67d0efb3f8ff249f7572624c2daa4a4627f47b8c05b41e57297dafc1e5363bba60cff00d45766b9dd2669c61f1e49cd016d7dac6d6b1cf2c19fc7201919bddc1627248fc6b5335cbc7f01c040323691347c627bbafe4c4e7f9f3743a7b88cdf24a4c94a6870da6dd9c7671a4541f1ca8b5c3df26e5ddb41e06f9db2699c7c1f3f7b997e6abd0945a5147299fc78c9eabeae75cb8ad9268f974bcaf0126ab2e3314f6da6f91)
(br 90
(pk 7 22 0x47559e5ff58b28dd02873d7e651493cc72db5d43b68146b2125648def1e82b743c6923287a6202c8c458b07bad5a7511d59bcba1e925f9a745b66846e308efd1c1e9359c2a875f82818b55d1c0d0db61a6ff311e88d64574c6798905559029eb89ac5ef249f873f22eaac2be64962def6d911290f77dc7a056cac47e57fa6b1c46f3bb)
(pk 9 32 0x55136a8e603aeed60fd762c922f5d1b8a5f608f26d7aa155dc9ac569859ae4eb161541c2c49264dd309b31374c25aed78ea91472b927d0737c62e987535771a44ae8ff24be41dd1268b44734c9875f649894a07a9bac92a7d908d56911f3d7873d307d13884c154a568e5b21f029d44be6c40f9f88eb31e32d95d87fddc1d83eb1b669f1c855f25300d6902def78223fc6e7aa190f21afa08e529fda652f3add71a9c8ecb6627da4a1c363fd8b124e714aea9c72dbb89378a4e84cefbaf1cc7b38c57149a86c7ea026f492a759b16114d1edddad313ad590e02890b74df39f3f15df24d89c4f77e550f05b3b34eb7ec19c622b38234e0f4ad1c8c6d536f069cd1e5b699ddf2c5a556b3944eea256f40543456f163918943b10df923993298ea6392b574295104fa99789d66be4ea8eab790c4f4fe50fd8c0ce2b4caf5fd5f4396fa434d5390769b8ac738bd35e4d792312e0c05068c8f5bd22559348ceb8e1569f9807f21187cfc032982d074d1dc1daec3aa27a91798f564c70f0d23dfc64069d60c06a8eb90753057681f7603807936d0191ea853f2ea3d91559ae1d14aaf16331346272539fe9a752fdeddf7)))
(br 92
(pk 0 0 0x0)
(br 206
(br 106
(pk 9 29 0x227a56562645857a0f8a2b3c47a6b24aeb64df715635f446a60fbdd3a1d58acd5649d338ac8a443a0f8a2f327cb5b998ecbfc7a6bf9c1d0745257afae358980c64d23c6b4901b747234918f7efd78eb118792426d91ef1469531e89f01bf38d2fb5d0264611aa86ca562616dcedbebd1d8f35944a50e4edc63e9d7b45e43a57dae8f406e2878f8e406918f46be2ac5b9846495d1c9831f4527f178f1ac7c7bee00ca7c53fd255ac8d25fe0262d6298ec7c1123251ca3b00d2d35fcf6621ce2dc9c22c8eca6323c11bd6917847f61ce1f760e08b1f552917ae4df49b6c64a60f716525511795da46975ed3afed8439ee9761fa892439e9ac06c21e1b2495e3ed9226aa07d5034899590db8d4dbc32d501db2db00efe1d50c95263d7eab045d6eb68d30e6f05b54bdf63d788a4ab407dadb2aa5243b49defb1e87c8cfe49558beec1e0f5dd1911c50690fee09aa8f4ad2cc27c4d9c761ce09f180dfb05a0d7baa8e76f07ed9b8ad3d254dd831cb29bc5a5708a44ff)
(pk 8 26 0x7d3a8f54f1de453f7713014a61ead31db5846ea6f3fcc71114ec4c7612868e08de35ba8a60a5644b6dee654405068d62ce46f4222916ebf3f8bcb11ec5aaeecab220f3ca4562bb491ee11bb45e0c4662aadb61d6ff5f59394db22d1cac5225695e39c2205035f3a8f11e4de0957bd767650f5f8a42ac58f646ec75bcab2a7ceb8702a3e4abf75190fa710d372ef8aac55e3747f8de927729f2ed4fbdb181e5baac927a23092b2b163b1dd222d2c427ef))
(br 106
(pk 8 23 0x1486f168a95dee5b95a22a23e51473df6ce2813ddbe7be12ab49464df63891ce2a4d07876159c4493b22e88a99b43fb79488ed91fe39fdc698702bef84df1a64c690f71b6b8ad743a982a6fa889f1bfec1f0de1526335ebf147fa4323b2b37deea3f3f503ec57d6d2537d96e2afc7fae9678ec05633e74ec3e499a14a6b4ce6f9a449530df65734d3445f764d29afae28a7b5661b55aceac9c62d35e1c7fa4d3af5e16a9995cd37c49a241d35742ddad9f1c88c7fb2b4e9bed9f9c6b0ef77ee37fd86f53c2f49a4a7a491ce8767cdf0d977f3809595c8435f5c56cb09747cdee36d91)
(pk 9 32 0x60d4c7bad754e06b2b1bbbeeaa7c7f928541cd1caa6e0688f95936fadb8a4374a250b3f2488e4675121f3d02f98d2e31a4f5d48c233f14f29285269d88f1befb6d0d92acd9584ec34aac1a1cf4ae3fdb20694cb4537d85ac6168f8aa8e7ababf0fb672c491272c55bc23390a28ed9f30a874923922c64df090f814f45b6732cf3156d9d755345a12d753e1f1b9e80ac78e32dae1d14d6775a9cf49256b166935e3fe4db711b67cc2531853bb37cd4c5670fd76f9c5544169a4ad868d6498c73ab21fc60ad3383c45a6b324f160aa50cedb83dfcdaaa7f059ec65ae1943b5f59a75662e441f34f5977657fa9f1354d160f4c6e266e639168c521d4e94eb296bacd55348f8e63a9cdc43b8c5b8e53ba3cdebbe5b53bd79ffee02396b384fbe7086b310d8eeab11c8c231d7d9978e530b7239a7262a65d8977b234df4d33f15a3fe7c4c591c05ae32e33fb0acd45350e1b6d1bbedc47f9241787b2dc6c90346eb3115b95afb58f58fc47ef))))))
(br 71
(br 215
(br 113
(pk 7 26 0x32cdc6446053d84b58266f178a90117dd38e3a9db6534988c1b1987ea651ee318fd4a6ab6bb6b275ecac19243a230b6cff61b8d7876b24878d6d223f78d70e3fc05c6ba04fae3b6b22281a3cf142ecb01dc5670f1a55cbade6ba1df63fdc6bea77a2ab48bc79fbbb31cd29e0f29e2c49279edd58e02bae36d67d0edb91)
(br 77
(pk 9 27 0x524958c8e5d691fea715c783d3cebf671aad9cc711fbcf70500e2f0f2ba1d7562490ae5aacaa6e6baedef5f599ae01925c5e66f82cdc4a493f5d26f95e9d1e6bd15394e2a1bd59a56706fb5754c3a2d8dcdb74075486e8ef7aa936b62c01de9ae710fd55c9576526534ebdc789ff60e9fe0f4938f68be322363809259774235deaa762e6846b32b858bd543d34e2477b1a71c1e3a7aba9e550ff701c1f6223af846cedbe55c760928f596760d13c4f1e038ff6dd56ba59f8dee0f715f5107ebb06278135f024b7c753815e876076de511f13c468717b6e692a6e916ca2fe380693db59c5feac5976af2c0f2d8750e2dcf493cb558136f9c7757ce082ef36595d747f8e424dea722d8ef73b969549212321749a1db72396d52cae30158def639ecc53786db47faadd58b91)
(pk 8 23 0x1fd54a775832bac6f4aa7fb16ab538ae9e2f8f078280a35ddcb00e2e558eb6cebf623b6d55a9df6c5c99743c19ea8f4ee0f057563b16a79a2b955ea865b656d17b1dc6dba1dd47faad8b91199c1e03aa5d6abd178fe52e303de9b8c8ff24aace3079249ef437239dc03b483ea8875b39c05b121d5ce344cca63bda1807a932b1faaadac1e119563db72b2775d9fecce3c589e5359dc57632c5b28ff0292446abfb0677180c05ee9d00deba874a600e3eabec03e2e685ea91feab3f91c0d014398aeadac5c8fbc7f3aaf8bd94f4920e57c26a7195acf7e42d3d1e7cba91f2cf335a75ee027f71415121ee311a78a7dac9c922f27aadc6fbbb0b7165d315261d1f4d65b54803d575a535d498f3efa8ffc6a7016d62e698b917b)))
(br 92
(pk 0 0 0x0)
(br 133
(pk 6 23 0x174a6a2d33d5f01866eaa43e931dcf2b19bc8ecb1ff541fc64dc707bdba8bcabb4360263e2c5fe9)
(br 84
(pk 7 22 0x316cb316f2172386bbb918dc2ddfcf7ba0f9a1feec53231105bb2c6eaaba17c9cf623f5e2eefb327f04c8e372b8545e45d88bb994936e3fdddfac63af2c698b91977ee792bfbcc9d74b401c8cff3cc47c4c9cbaeb96bf711fece530df5c463fc9209e380d378183b)
(br 224
(br 105
(pk 8 25 0x1aee339f78557e6d6959c3c5225542a574f7187a68a5b71ba5627d4a9c4f71a68a46eba1729b1da1a0b74f068469207a79269f09f97c51fe3df96644fd311e7b197e1529aabdd636f12b4f93d89c776ddd5b58eeb5388c7fac6495deec43427e5b8a1ee62f9cde7bdf94d770ba54b7486a2b1acc47f8ee496e62abaf2c3def1fea73f88c075df105b8dcd2538771a4df62d555988d79b98e42fc4647f8a745ef5f)
(pk 9 24 0xbf17b8cfea751192b4a632dbc9ee485ca6315d7dc4f1d0c56df5e0d89a2513fc6fb32893eee12a7aab8ad70bbe77b80e3b8586ff7516f968d9b30b75c048ca7bb0f63db50eb334ac634e385a7f954ee1f195daac11230cd3bac932622c9ecb37c95b89efde6cb3e2f9bcb57d048be75e5b78f82688bea604b2eab7c1e23471d4dfde2feafaceab0ce3fc16121ea7512383f7653f717d45eecb1714cbb542e3a4f28975a43d76dfee32788efc7e8a6df18ea6bb55a9d243a657ee288f9fa3dcd4c4f1dbb85f1fe2973928b8524636949a43a530155d9111a64dac7b0ab7623e5a5692ad9cdbb202db36a98d23ed7125bd565d87e2cbf175383c248c1e5dab3ae32a8788d56a3661943aad66110f1ce6f58c8ea71fe6dba6fa601d7422bb19a29df9dc92d7bd76953480a51ae076dd3a0252f72edfb6bed8e3fc3fc3e31496883f4c0396db545f35d3d778c5d4fc584faa8749a487e8f656b35fb4d52e4bccdf6385caca74072db680919545fbbd54e05a8847b4ae025da436fa4c022e51d37ba9cd))
(pk 9 24 0x632ca3904cf212147a834e260c269e0b71409f98e4e24627e3b0e2223fd7c2e770134f22dfb9b1dafa3823b8ce2fbc89e3be3945ae377bd7eab75a9c3d2a1f118a5623b8e0892d08eec513725550f53bcc1b43a782c6574aa29ea1bbac9e1ed216e5f08fcc678a35d3d9f6d5f492c763901d4fac67919c6936a48c80eebc73a8a43cbf768b71ae8dd7d0ffe21e706fbd634ab1c3e3928a484327624b8f99e6465dd88162e7717df3b926e63eafe9bec711864d416790d7cdae4f35d4c37278ce03499146bf9a8a4d72038fa11bc89f9f0e82e377bcee6f87c4b58f2e21107ba9914bdceb0fbb0caee55630b98e9e27df83dd6bf67c6e495d5f275d61e4ec69dae367c099bfbc7c721ef7557985c869e5c4d4f8a4dcd74463bb8a1df88ff3043be39681f2484d76a70f0f3cae309b1c3d3c5f237b7a2eca6d604524a6be0bf55adbe0ff0fb5aecc17a13e6bd2182cb181801d7d245fe56427cd782dd4e43b8a6164909f4866bc8b796f))))))
(br 182
(pk 0 0 0x0)
(br 62
(br 206
(pk 9 34 0x21d567f29f1ef362c6ba75d249e429255514f58441f3717d0469bf0deac7f9774e51490bfd2effeb58696b1bf9bed8b3dee9443b7d1c4647faec95ade4ee35d7c0d7b89f078ff175acc55f3cbed73a0e7bd2f246b126caa9e54e062fd8ccad762c52495d0f5da9c7f8d2291fe39cf3925637990574f2bb6bd14f0d2874f0e6e8ee1deedf67962c8c3313dcdbafb882d7472c701ac6493c88916dcc695583d7d8b17c8c06ba5de3d8834a987c7e819ee0d6b6dc5f4597633977631fede07e9db47fa54f37f62c6e031c9e5c44b747f4104576ef8263916e7f5f87b89048c4583377625da087ca9036f03e03c764e45a8bdfac6b511fe031b9e76dc77f7846f72d20f6316cd26d8ba719506badefaad91e1dc2265ab18ff4f3b6e5792b8ba688fac4e255a37637fa98b5bc251f261b9fefb5fea097dd4ee376eb0a40c79570ce38d6370f2ba0b6e757120dd1748d246fb12eefc7979c12bb1dfde1dcb563053de715d5dac65da53143e793584d1616d639bc49531fe5d876dc5f5b91)
(br 77
(br 191
(pk 7 24 0xdd26e8675997dc5ad831e5d691fe2fa3bed8b177ae385f1e460f4f1ae9ca73a8f5b07829743c4b6e717f0432f2c5bc712303b20e38fe290f5f17cd2b63f8931cfe5e0ff5f6f17d75b47f4cc4c8e5b0905b1d57965a3f878de521d6d7d81493765d0adc5baa3d8b9a49b89bcc56b95edb8ff012394d0edb6d4d91)
(br 56
(pk 7 21 0x304f80f64b4af51059b2ebe61dce713c2623ac34511695ebe835ac871e5f1af296dd043a693c9753cfe393afbc7fb61bee516c96b7faca2fcb539fdc46bc0cd90988cf3961a0bd13846245f491772c145f288f9114e68a7127fc7)
(pk 9 30 0x18e091633b3b9ebe8af9691c64f3925632eaacc53ccde3ec21d2480e585a46bb21caaa6da02c2b37b9564d4e1d6b0c8a577ec6b658294eb3878de460f3955997c56331d1c290f5f2ce045f6b04a7869bbb45f5d88d2191c1a553481e0e168eef76590e6e3fc1f5632490797d56d6658283c483cae7fbb03c5ec76962c2afb6ddae1d65925674ff795414bcd1572b341c3a22807eb5b23c29c58d7d44f02fb6d07dd2da9e694534de12b96d95ec58545501bcd145a154eba2bad9329866ec7faad8ec251baeadba1db4b60322555f1929b3ebb63a1d858a29abb6d72b36b85a875b30e553955fdb4db2f36d9675eb9512bb5cdb29ea0217caea75996fd85afbc5944d6c23a2996cfec5acdf6a76bcd0df56442f2e47b2aa80d2319559254ebb0323d2c88d2e1ab3875954e22b16189a0c69262209276892be55b585ff69b2628c88ff2bc46cfb0b1d0eb324dfd56d76d1eeb19363e2c6e2f8f86e04579a55db0ebec2fd56dbed5774373481e0ef73)))
(br 114
(pk 5 14 0x71576532867f0668f2d8bdb71257cc5dd9e6dcc0d092a8abad67)
(br 113
(pk 7 16 0xc84b0fd5c449f521b8ec920920926c7c7649cb177a918cbea230a5443a497bcd2fb12df0bd97f232c141d7abe5f57bc1a01c57cb6f1a43eeccb0f21ca6d67ddd190eb89a46b931febea9495d1780b6b6db7378ff29a1def3158e5f91)
(pk 9 24 0x1ef0ec78ff1bac48e5b0507cfe2f80a646e5b1ec5b6e2f91f50796963e65dd59254e125ff1c05cb0738f741e2bfcbec299ae2db83c6e39c257d22cc102968ff62c9253dd31fccf94acf7a388cee2c3593a69fdb9892ab1ce5b2991db7754385ff07e4fe3fdb4cbbac791162fe4887afa9dbc5c1316ba3baec8e4d493069a05cb5383eaccbfb12b238754e49192f2eb6b168701653f91c575f9118eeeaecb6a7c729ceabea192433aacdda596ab438ca9c9255b8ee1df6b2baa18ebc55cbbb7268ce550f710532ce3764491b1892f72f8673732ec8e38a3620ae5dd97042b8e743f524893354e373aaaeeac65588d1c3be383d7556d65d0f307357c7bd76ac89fe8f73b9b71183cee2fa3aafa86705924ba0a7543b78eb56054dcb58ccb11a6ac7de7c95c8fe65d4d6d259112292a7c70788bf7892a62371bbf0504ba5f3ab788d76a706fd43a4958c8e2f2fd585ef95dc8846ba322f15cd22f5f3a9b85f4ecb727c12e8979)))))
(pk 9 27 0xeb28b7af63b1fe068e40a22a2f045eb137dd63bb1c82172c4b31324add81a037dc8b20f50c357c29af8e4f271828bcae3fc8b6f037e3113f8a5561dcb6be1bf59551c108c7845a7b4963e09e5d61358c0f5f7127bafbceb0071e521dc8ce2a203351fe11bad38be23876138eb8be921f54cbb0f931247f9c5b72d558ce353e390e6bf1a781e235388ada4ab911045a6e801919e42e1527bdcdec252b3b5ca60f6bd515f292ca8de098dfc6b1bde056149b5d8ea75da081ed7bb638ff27b2926cc1f0a71cf70b37d44a60457d240a32126ed617878d6930a61c8367c24a67b9b5dad35c523fdb45ecb543a01bc7f634f827da74d96979613ece3296dc1efef375029a47f9e71924a9d5c1e6e1c88d8317879a557ac22cbe3c1fd5c4f3742fae9dc643bb8facba938e278d37682f410d54aecdf543e257ad917dac228ba74aa89b88f1240e796db3ec7616d0787cbe4137dd6dd0ee391))))))))
(br 127
(br 134
(br 133
(pk 7 25 0x1b44f5714452f2bae854417bc8b6577d280e9d2ef4a7b8c39bbefe29d0b2c67a780a7334f6bf0bc7c65ad9913c3f765c87c03934e9ee29dd5fcd0d867df1e67a1cf6a163aeb693c4f53eb06a9e4d5dcf028c50d8f2edf916a116cd71e646f5fbbd466be3867ac7bc3dd83f2ca19397)
(br 175
(pk 8 31 0x22e9d0406caa934ac65725679e42ee2b2cea2320dd1044602576580e9d63b17b3f8c03a267563b32715853a03a79627553a9fc841533731697e6a571a53c97a4417b916c71958c0a4acb31da7b3d3a03b244727b1d9c8c29e4a29fba8d96c76c7195f817de5fbf8e294e2f3cedbb2d623bad7e40b7437dd7e495041311bde714477e7931d1d4623ab802833ae30677f3a80acbbb9e2a3dd047c4acb01c2abfbb2c4316e927cc9748ee7b5a8c543df9752e583b3add9951cca9e5191d6ab1844072563d385e472ba5d62692792aefdc4adcc2f23a130a75764a02038eecacfeb9757e118e3bfcb07fdc0ce658895c66f71a8b4dceead5ef4fca5d414e975961736eb56502a4d4ff20f968264bdf87747077dee4e2dd8f)
(pk 9 33 0x93348248c691f2ccdc93f70bc7aacab293db3cdb745d1ff613c8a1f6d09a24588e797bdc901ac6efbef1cbf638a8c7a1e285e5b5165639059e951bae99fb442e29bcf65dfb532e8795df6b185d46f707d3e23a9f320f0ec7af3cea301fcd96eb09b13c94603afc2bdf08c5af90572fde0df7e82f77bcae79076f9cd4237bc2aeb1c82653c9e388ef7bb0500316f695da49e13d8ebb2b898753bac3e4c6af9dc91666ade20e53873310ea7c516c3f3cf616b09482949abacdaebf43ac47c1f0ccd5723147907419a54e1764e57dd11c06cb25cd42ebb0f49d1172248385a3e4c37149af1f0b75d6635f715c3e3707e9c957d0384b4aedaeca50df8cac4f6293c85dee1b37aac87a724d04bf0b7dc7d9e2d86ad2a9679434e0714e3e6e36ba4d43fd608cd482f91cb28e701d42294f07d263c6bd9b27d73b3b149faab53bacc9f23652087928c906390d858f7124f0fa26bb6a7416cf1480fc510e6fb2b5f76a74fd7582c2ea2a10953b2afc95f283ba43d7203dd09323126f08ee8dc3c87d735ec4824f35f8a7b07e7883454c1f251b8a682a775879679e4bb2dd6ca8392ba43f744a0757f3ea1d)))
(br 118
(br 119
(pk 7 24 0x6450b4eaec5830d92995d9be2d6512859783b3ca74eaa1ba5d2ef64742f77832bbc2f791c3ab30b82dc69d77ece50df9e6508b86cad5f854b16cafc16062c7084aec73a54176733fbeeb652ebc92eef308c87416290d6e9e6738adbf6cddd6cb38a5923be870ad8ba8a416ca9a77dd765753c07)
(br 175
(pk 8 22 0x23e548606ca1dbf2c55907650aff2cf2171efca9e3ef2908bf2d2527aec3cf6eb3a01339e510c53818ccbf9d27928849d77f4502ecacfa9d762dcf3959bf3c87cee2fe5c033550e12fc53c29d021dc0e00f7616e1d761dbf2b2e302c1e1d2992a9e431700e0aa7c03bc80ef1d3ca1c27f80615169e4acb4dc64127a8c6380ce6e292546e31937d4cd30e7d5ebdc50a992e9350bed08f627153ca15fb3f7610c77d90cb35d30a90d1dc61a2dc0aa31fa820cd89e72565b24a8d7e1d1090d53033d3ea956551afd5a6565a5c05f0461a02ab478ad00f4c3a4affa649a482a353e6597b0b28b7c70a62e1d8f356bc8ada127dd)
(br 182
(pk 8 28 0xc258b3e9c6620c3a9a4c3effa3b963ef2c4b729facb161350a8a7337e14ec71cf9ca6db77b5ae3354a4c22e93d8487d663593731c809766a2d0abdec70ec2ef64a70ecf9be932519a3853bb12c98c8593a02ca33094bd9c3c0185f09b2059f058daa7e66634ae90f9b3665a907c3269d368b595d2b349d1966531e5980908cc5319815761f0778e0f0398e2ad233ebf33ebfc23bd8ba407598066613e01b676854058ec21b287d24019076d251788a2d63b3dd2212498e2a1e33b10354c5b8062137cd4770897e3e03dd2ecc755892552f7e5fe108ba8add9e0fdd07e9897424cc1e939d07c0ea3cb)
(br 91
(pk 8 28 0xc7e30f019ec833ab55dc65661f679661fd9143e784d90693adaf5ecf508b4df2bc16de7195b9abbcb903276efa55d25d82c4b7387cc7d4e986ccc93db2963b257b5d9e1f125984b09067b0aaadae7eb64de9718fe63e339392e0187b8d76efb2b4b5cd76f0bf3c697b24d76053cea33dbadb7208ff6577927b2a66382ccccbbf03b96b6b27035c50cd06a15185d96eb5c95f2f74045dc9b3d6601e3806052e17239c746cb748541fa107ca4b3ce92e0bd0ec8b5936b8f5f85f742f253304b8a97011feba334f195df16e2d7bcef23e0c414f066ea85e771acec75f943d25f876f3059c6037657f2653d19439736dd99ea3d70f538385ff988607)
(pk 8 34 0x71c1d4c17930e9e7050f9ec6ad901d94719287d8ec82238e2ce5aa33ce8e168a80b74b3aead58f4fbac2ce2466cf87c7244ec482bad7186990146a27b7ce3b38e0a9f3ce327b75fbcb1bf00ec2bacaa7c354175bdebf6c9dc875f87623d0aac1d7bcb50524983e50bfbe9d2d86cd9e3758283b27afc071e1859e1db395a09098d2f3b65ae493d9672f0a8d48e0ac76eb7140763ae93d56f258c9df9ada1549e52ad31286d44264823ef50c2fca7b23bbeab0aa75463bbacbf1eba0f4f19b8cb450b3cc91081a5785d430f9cd3ae337a8c3d7e32331dece00e4c6ac232fb97012ee0bde22ba5e1555bac65c61e03afc675c101cb054a353bb)))))
(br 114
(br 133
(pk 8 24 0xed937c42ef8cc7b080809934b8ff73aaeb8db25b549263cd435cad725c9466f792e3f3c938712aec5e9520b0b5c6ad97baea8cd28534b62f4eaead585df3bd8e03965d7bb6b1ddf2775c1e1633c0c163992ae99f45d5df6b81126ee17128925c97dabb1fee36549b5cd4871b1504519a84c96cb8d6310a6a4892d732a5198bc737b9e545d6046ba4cb953f235e1c4b95e717693b71efef6c9efd5040aa0dd1f374ae3cf78722bbd7e502019a613315c66b1cbbacf5e82092125c82b64bbbc47d95d008738052b06f728eb8923ad574495b25f1d8043b75bae39723c4ac70f0d8cd773bd778b9e36e517a489f7aeed95ab8a970cdd71f3c33c180466720964996693444cbd6ba3bf9efe65f93de84cef8cf71e0f936953)
(br 119
(pk 8 21 0x5487ea29e1df6e308b491d1076e29bbd92b39672cec9d92ee6a59c6d59dc50964ef94ac9a91aea6b3bd9ee7be5248e48efb6cb8aad613ceb3ca77ac436394bace2b8e83b24aa5632d849f79dea90eb1d9b2940d3d97b8a14e1d7b43e5589de356d641daa6ee8453148d6a5cbc12725682606802d4fde5e56ae453b707585160755d062bf53de683bc5055348a9d0f3d0ace3cea6f7d9037d56705bd78898aa0935df9e2ee2a972b6e88207)
(br 175
(pk 9 31 0x1422a5ee4b42bb95c62f31ce42ea2e97bc0a998928e53a3c1e820f0b5b91ee95110dd1938e4ed0bde7cfb962c74732ed610781c4416fbb1d9433a74e17af6384c7e8da2a4a2288b3d7d0b8fa098dcc9544b4b715c3d85c62f652840fae3ccb42e0f0b676970dcd17c501286fbb21b9b69778acf156b9f2f76ff51498f04674473288ec81d1529d2a5dde4e9b9a84da4a5bef36e101cd4e29a5c6cedaeb160c5e953cac6c7208e492ba42f760cd26b5d27b4e9de8720def0855c5e2d47f15b2c27cd09438e7ba39d3b44779e517af714f3a84260f0ecc7692d71111c0a9aec199795c7220dd800e792fbfdc6669ca3dfee6a1f708067403ae0af189764072778a67dd21e9c64bf8b602ca4092a5c6be158bacb655265f731d259edbb8a5e15f28e6c921c49cbc66902d7602e280eeb58317ad5f2292bac669a733dfe8439bdcba065d15508b4a6496793b589a5aeb338bb29d1e33804d26094d6aa11cef7a9c72b1916b125f8a5df918ed5d1c6d6df1db3bb307fa39f375280b4adbb2289eea796ec65a77b2e8b79f8e20f18cbca3c35d70a79e1eba2d089ec03c73a3e4cf53208159b5f0897e2a74ccd70f03f5)
(pk 9 30 0xc2f72b80e51c76b96ccf3fbd99e62bbc1db95a85115c723b0a85ef1a8781a63fb9de31e8b4e5143b46e7bcbcf66ce7c380f0691d8567a282326e80d7bacebae2b1c72df09409d1c76b92f9e63e17bd3a7bfdcae3bd043c0700eee58d77f16eba09b2dc61d8690f3bfcc1679c5ecb74b2accf62856b0edb96d45c5759ec87ca2920c2de30a47c99ee666d2ba9c3c73349ed3af7b8b9e21cb3ebafa5a713b37b827090679cb8a4f3ec8722dba799c7aebb039e6295d1986b2e533cf3cf5e1624f9629e4e8202499ee2beeaedf3bc8779ccad2d97982d3ae95dc2f34c985f2e6d331fea635ad934bccef58e846bc9a2c04a9b5db61d3bf222cae9d6766f8cdaef967f147161f8c931e20805d656367e52907608acf966d67b2f1c5087c98d2a60f9519b5eec486058598d633e454c108b3d772b45ae9658a58f740783f5))))
(br 102
(br 178
(pk 9 27 0x49a51e539292a698385e3db466a632bd3cb0843c5ef5e6a01a2d735ceb0fd332208cd4e1f561f07b64a5422579a9d95927830114e5415798f88b782521ab5d2e95d90a52f5607e852bc6509fe4b8dfae1b2760b0d40eb3198f25c3c3ee96b86a65625319b8d56797bdf2875714c3f4433a636cbb4d076117a896c04ae6941ea1aba8150e57191fecad836baad42295117acc3ef61d078fedaa737d93a533a51271d1a63cb67fb15fa88f34a79e9a986b2e298100e76cac01038321d0b989e526bf63b3fe56c5016a321a569b3b150547e6946246a5374b6b2aeec24ecaed9379865c5302e3109a66653bfb4b5d96ab50876ce2cc7cd74a0bcdb4e94da3367942b8e8d44894de1395966f337e5cab51a910e599a87466ef2a35caf1a9920b093367097d7874eba594af05a88af26782f60fddca1b30ca0ca11d0ca1a3793392fb29b830162aab0ea89d5ed7e820f81c87d3ff997d695970f91dd5c6ca588f1a72b079fe4ec42c18bc3550eb80e32128f298d668b1322f299a6896c36ae57f2ed3094eba43e93874d65ff8a1697b14ce99a4d1f179047fa55ae0493008fe1078a6154a957f91)
(br 202
(pk 7 25 0x3cfa28d5a653aee82a32bdb7718a7d62387dd6ab3c8ce29da5b7518295616349054f8eeebd907f2cb145819d8dfc88b3d3b64a664973fc471b72da5b34220b2bf9676c8f3a4a76b8ff759fcebd2ab07c6fcc4258ddc2a5780a8c665224482a660aeea122d943ea7d969225097652a6ba9cb8bc58ab52b853a2b6ce29a4afdd25780e2c61c6b66d3ff94229fb)
(pk 9 35 0x3312c1cd3973ca8522cec07092bdb2fb15e0adfb1ca6c203b64f334f5e60c67268f0966aadd7960f9102dd6ab5684d474a6648bcb3b355df921964af2f1c075f4a6d9a1eae37c8ff514a924feeb2086acb01c7bec3aa31b395d23fd9f368af95c69531e9c076c9a8c5cac82f9c927f9a50942a650b2f551b2bbf04934d73b26879adc35eaef95aa34aafdd6413f924366fafad3516765391289c489aacdd21dd221a9ff34cf8e997b4d3ef83fa97ff675d93aa9d89d5e41051d95e999742570f7d8759dd588e65eb672ce1e250f4dc135ef9c7fb5cff6aced2a56944eeb51b2c14050d4a7d6efe612b7c826382d7a11a9047775aee053fa9c351e1deac1205f3ac63487a85f39ec3a49b38274c2a3e12750e50c93675d1c57bb80ebf59c575faee3be623bd8f26480f4faa59d88ebf01d042dd0bde1559d9d874f649c3b093a38e083b1dec40b569c51f2ee93ff)))
(br 119
(pk 0 0 0x0)
(br 90
(br 116
(pk 8 29 0x31ce418e5b9cb89890bb8a069c4d5a5e382b18ee691cc995c647054fb6b26b58e970485bf99a85bc51dcd704c9df84ac7ee9ec17ab7283e3c870390e97679ad03d40fa4c2e2d3d84f516e75bf4183ff617f27d43a8e2d8790719bec3d9d87efc47434ebb4bf61ba29f7bb2716e3b05f898c94f85f8a0bb732f0bdec020321aa9438b68eb5256b8ee12b2fca1fc714f97ba4830ab5c92210f01ccb74c4f8e4a1f2de68060b7bb2b0b86d6a0684934677ecaa19d64c19934d1e7b9103e5e328723b78037146a472d8783ed413e3e2deb8d21f225f8e4173baa493a1f3b2450d9a23bda87f25f8db225b93eb)
(br 120
(pk 7 19 0xab0a8d312038f34c73486216101c1682e49a6de0f69922de3065dc9330410324f5efdb493910507856e8870a8f81144dba0b8c54f3c760a84c3e578cc3e749397dcd4427c8739b092e49d7e1fbada064992f74d301f187caf731390c87fbc1e263ba2e2b73b9a1a73b261e69df8df8521d9c2d75efc735d61034de1225e90d8df6777d57f61d)
(pk 9 26 0x1345af737a68fa3dae0f5b3d855b45e1d056e83ee700774273b378dccecd4e4969992206594d50e122dc47a9e42a472efc8dc5a7b0c8780bec3a573dbdfd6938d29a2d41d7522427582a3e2f1bbedf21d4de3015341f154bbed661b088bddf256bbde1f6a12bbf71d1856990d83e5c1fd6a915b941fc61a8916e098b43a7b23e78ebd3ab25c25936496a4cd3f736fbc8695c5e9141ccc070939ae1126d2d3511b8bfa566498d40922ba37b5017ec051d3aa8b4e683e1d210045535efcf2389d4d3324c3afbeb24e4acf268cc07ee33dbd269b2e26e9e99ccce75abbad2115cd3bf54bed43b528936d6e9ef2d5d6ae0728acd2e6e3c1e078fa88a7dd35f62e66df9d4dc0415c716e1d875cb11d73b1f05a88426afb0de5ab1acd074981d3a1bdfb3c3b56820f49be4d202fb0ebdc0aa30756b7f67)))
(br 178
(pk 7 23 0x105a60a7f198b4dd84f60d7add05ac32e7fbf49acd343a07535048ed27504c6e3e0b70ef5e534ca3ebe31fe2f1a65e5b0fa68ff12dd0291f3ccf135271b96e4c6565623b91d220bf3c655c193f8bd3473e275b0bc7d9684cf19b38ea2be873c94569921a19ddf167cf052c7e41326bf8a6b3ca9d52ae3d300dd38c3fd677c77ca179f3c6cec5402d32383e26fcd341a7)
(pk 9 28 0xda110f316f9f424b22e93de5e9520afc2a20d9c4119ca1d71fe089bac633dfc9324daea64136d159808ff087ac491f19e999e6a65ba17d0944c5238ff676cabba86fca11c9043ed771afc1d8dcc6e6ad43947a6b504d241120e797e495d5b0ff428e3fc719f42fbfa79a299d6efed2fe84c9c6d7573dafcb17f63b7c81dadd08a663ba1f78d40ec54d76f82d44e36bca89282248569f2fdae5e0ae516d1c4a58d6aef92d0a86bb8c9beca47286aedb9046aa2ba2fcf1fe49f5c881851197f298cdb40cfdf0faefc656896447f8d3d70580a4497ac1303bf9127291c0cdbb292e7ae828ee718392c6b559f3c6ec7665ae33f139f21d87e84cf50c88266996e53f18b45335e5d260239d99c132b8b7488b7ac5308b8e54eb54a081fba2d0dc3bbf2fcff38d1c0c77ea71826a359df3be56235298483b7248e320199e091f323ba55c6098ff0ab5c8e41ea798b7bef7922a7eb79))))))))
(br 157
(br 171
(br 135
(br 178
(pk 8 29 0xcb25a13d1471dc774cbc4f24115a3c796f2842dc7b2a3bff97fefe215fbbe915a83fa46acecdf3ca4ce3775d32e85341f8ec5a8f9c35bd5c577abe3140df9c20cfe3cae4a9ba847f1273994ca5b4d3d1befea29177d7d6a2fd0b1c24260f0356aced777133af2bb8cf46e6feff9beba45a840a60bccff3895210a395c05df06be71989add427ac4eb52a5de79d8acc256db2bfe7ab53bec4c48568f7f16b4442b13bd44e60a781efeca375d718caee41716d0b11d95b46e3fd740d3fe9864c74a5f2ea0a55c49e188d612da649bcca5717de93c166de20da0ffe3d4a0c5c62151b2c7a3d1fa11fc64bd2a67459b67a647b21b2d423faf8f7a8fe3261a197b28fa29c58a7fec4e26f84a395253e470b4f2886af668fbb)
(br 114
(pk 7 18 0x2c461e83bfe6b3285a3683836465f1fedab9ecc2ddb36b140c507022ed89ed5e907063340b6d16908792b5ce12830db280842c501ad6e10ae7cc62087df8433456ffcff8f4f9ef8fe2637a2250942c7d080f21ca5179ddd9d893e59ead4bba085a415dba84ced60216752d5e919456aea5ae635fcd1d48d34f4aebb0c4911fedb5dcae77b8d9f6d2fd08d6fff35)
(pk 9 28 0xf284b71bc1aa91a8f4ab2b1ca388e11cd47928ef0b2d40995fc8cae11da63cff0d59447ef34d24eb74a160ffe34c78f9426e1f91ec65088f1cf43fc1b808d4fd1dc9324165683b5087c33aee9363bdf7e238d43e7abaf311e84310d6f746ecae30126ab34df31e65bf0d74c5724efc3ea449609b450ed6f6761283a4c35d359a68f86e6f0596bde191adc64741c8d946e752b5f374920cf7e7192a457ecadd23c41c0ba5e6cac3c426f8b5ef4180b1e48d0cd3de351692b6e9f272cbb905ef3debb7a49ffc6e3f32c847f925e432c78c5652333b0b3f4bbff9e86af205a532cb7cd7720f10a3bb471e68e7e1fa20f2e73df3a16a567c9ac5a251da839b7fe3d0796c9977e283dac720fced9637c8c5dce45bc1ab86fcf666d0afb5bc4b45f3a6836da5a16f131b806e0ddf233fbe5663e5d815f)))
(br 133
(pk 9 25 0xde304f5d45a33961addbdc1d88362f7b8962f7a25fcd2757c8e3047e474f1fe0fcf73b37ac4beea47a13a4a20b6996aec716bccac4212e706b1dbd78f3cb6bcb9f4f2b0cbe433357c2d2fe4f927c53f445aac2256815463b85b96395891c49444f0b350f42d770919a4c6a4aea068ff3f73b1e82da2bedf121aac8b2fbdf78b12fb8a6b7bcc8fa55111dfa111fa5ae8aa301a86bcc27bf64c9d842937ced79f3b5896689ecbb108e166a32d2bcdc4f74ccb6f8a28ebe1f3f129fa25bb127471fede126163f4f37ccbf337b4df3ac54464be1f3f524793492f78245f491f27ffc5f257c904923fa75112786bcc411eb5f390620e7637f18fc05a78fda63c5771b8905d68d4e3ee0d079282c6bc9448d79ce35febc2dd3a20cab87b8d35d68f89e1e6f7e857cb60dd)
(br 123
(pk 9 31 0xba32c83745b84faee39cef3fbbeeaffa8d7e11e31e4e3ab2565bbe257f3d5f8cc64fce3f7997426599695e383c32951cbbee05abf9be73f4c50d80b6d431c9deb1bbef79ebe43fab3f8e70624719e25d718163d3c1fdd6b9134e992ffacd95aeef77cb8d7c3f106ac4b75d40c5be02eee9b1cbabe4711ccbfef632f8ccb1bd04791f3f0d9e929fd74658e6d5f32d5a9224b9881a7eb691c9e5f0987e7f802756be5acf84957e67932fdde086c05d6518c56b9ff538f1c947f9fc2f9de5a7f4f15dd6e9e7f211f4cc8413f756d5986cef5898988c929fc4bf671250b3cdfa65e7c65f9d1c281e7f2571470872cc7f70503f39cb425a63e0949388fd8ef958def25026bef40991fff444728836b63f253f4161241841e212f7b93560959bf8b7961cf992404440aa1143110ff8cb68c5b66b3f8f014c95774efab8640a1ff23f47fd61dcff3e5ee0f098136b81293fcf19c42689fa0f3fd188fde8d6ebff805df4f29)
(br 121
(pk 9 23 0x721ebb82de33c9f8ca84da9293cb2ec3c3b38fe70b58c0bf7831369eba892f21e069fa3fee976490343c3cbd7b6991832cad77e63cdde271b2da63e0570f4912dfb11aef4ced74786c0d1ffee58d428e5d5f0ae5f852b543ff049a556a1ffbfd1c79e4fdc4cb719c6edec7bf70f6088f2d5f17ec608b7b50dd4162ddef090cfbddcafff0482cbf7419dd821bb5f3cfe5633f42dd37504dd3dd045f857fde999cf526885a0b57c2d28fb88977e7c4f208e3cb5076673981fee7ea74467be0fa82fa09fa2374f14767516f240b6f0ebc7e1cf5e39616865f53dd7cb30c4ef2d7fc67c4fd37be5763e7fdee24c1816a3ee65dce5db7b5fecce3311e567fce396f9062212fbce3af1b18bb6db29c72cfd11f18e61b24c8a10ca8460b113a5473650ce87d4db24de674cb199aae841cb1e3dcb48364e117cae8e622aec366fa74211e355f32cf7bb19993af9fa0b20d17fde8f3214929)
(br 81
(pk 0 0 0x0)
(br 115
(pk 8 25 0xeb4b96f7e23fdc63d3932d6a3ccb4113ec67175209f8fe1e738ada13a86200be38e3fdebc67cd8ec7e069257e1e0341675ab4c12d4cba83f92bf15b44f63fcb1ceb197e2b890f2fd25eeff92bc4f53cb563d0e51b47cb5a27f7b8caf850e5ac55cda355f3fafc3c7f16eca793f124fe8df7e8ff1248dbc651e6551e265df8e47babb938e6587b8996c1a6587665b7ac67f11be716ec47f9fba6245aa320ac60c58edc5034c9013cc3cde6a5f12716f68f893422fa84adcb1b4957c17526d2ffb8fdd316a1fdbd4febf0b60d69ae7208129e5f1e493d3cd10b79607b2d066080a55e0b2a79fc39efc0523518b6be757932e84fc4450fcc33e6bc5ee1ab8d16d32d047edfa7b8c5f859dcbf0f322dd0944ff13cf38e27d8c856d6f368625ff9)
(pk 8 26 0x6b77cbaaa534e349b6fb858c9a2a975b3e628cec2e9f1ea0ac6ec12ad1ede563289af771f593993fbb3ebe2fb6c283c9e75e628a7de9e5a66bc5af9ca3d952855a852eec55239f306cf6a179a0e6b091f13c79f32304ac657549d7904f60b6b88d1c5f016bbdda8b6bd2d9443d1c7b5241118467be67b6f9bc85caf5ee285b926bcc57cee263b83b53ea902a866f87c82326f2ec3ebeb13fb4d24d702d95aa5f24720a0e6f8b7ddc94ebccca494f17dbce2f4649a86a3d0b16d084f353d2338d45e619396affb8f8462d0f9be22a0ed73fa758a751dc75fc677924835487cfeeb2b4353227ac61f3f53a7b44489e7a5f1b29)))))))
(br 161
(br 163
(pk 8 27 0x33b0dc4ffc6e5f035c9710fd36e727b3e65f31cb6e599910fff95114166a0cdbc6ef47a1b276c239b8918b93f1e2cccd246f1b8cd855e1bb141b99b0eb9289466da09c25f65774ced77712493c3c5a668a189b5cd7dac2b9dcc47f81a5f6b3cc659b93cfe65af9e56ae241655d9f8afd671ace1db74d15c1ebe4fff8be4f04b14829227bcd96658dcbe4fd77a0f2783eacaff5acf235b869fc669adba1dd6fff1f24928719acf8db5721b5aafcbe7f782dbaa59f61750ddeaedd29565ef8ffdcef0493b08ddc6c73d24d386e0372dd2b13ca9c1e9ed7655da552837cb20841cb3e42239b2b4f1dcacbe717ec478924f35b1fcc4af220d39f2f6ed1)
(br 123
(pk 9 36 0x659661209185e6cd7720caf0357d356f67ccff31bc2c2481628cb5dc8e19d7d6f2bd9f05d0c356b00b356f67cdb9e10c7fbccbe2d7ce419fa872491437c3aee6fafcfec9c423fadfe0267ddda275899a8e47d3f4426fb27314f425ef1fd0d48a79a3b5f7695ec249d707e7af4159ed7cec186b9e1f8ca863fcfe10d759ff33dce887f8738e78cbe8738eea78be3cb7bd785a257735cc8671d93c7f9455e4905b5e5895e2d05be727e763688e6f3f7249e19cf65967c659914045feb5f9a9667f2bc9ee48b4457ce419fa367a79dd67c19b3028ffe659a780a0da249b9cbe8ff9e3c3598a6ae493188ff387b5f4c6dc307308fe136662878e6210dafaba4f67f6c7156605ae5d120b3d1145af9c3d45e6d34a308116826beacce34701605422bdd5dc5a41a1c7f966be1177f9fa4ec736f00b6dce37b5b4cb9e88b9cd53d9f04ed9664f2fa882cf402c94a2e85924786f350b689fa496992fce2fabe098ffd73317cdfff)
(pk 9 32 0x1a93f68b492870dabe6ac3ae59b7cfd1079f1753cd76b010b0d55e33fff3a8392ba4656da4711a0ecec7e871f5435cb3e2d4e88ab348999c9ab315ae6bc21e58ffd167a74df43a9fe710e1e3e81acb1f809aa9c02dabb9ae723b58a1dc349d9be6bbacf92b7807a4d64188a7f35e212bcc56bb86aecba3d9ea27ea9c2d3a49599be1aafa1c6fcf872363dea83f18236fd313b15c9fb4da7d2cf3c6b3fce8647831638fd97e633c783c463eb6a0ecad632b2726ed8f4e3fba8311f57ea91fa1d4e9e6d5f0163c54d17c96dff07e547248cf1eae6982fcd6abf1a8fa83b69e644cf7fd6326351b6e877154925ebcaca0e7959a45b55e1e68bd1b6cf8c198a51a82d9e236767e8b5959e7c563b2bee84a16ea5f020978b74192453c7b8c06892711c95b73cbad31fd5fb8ae36df343acf2e68cf5d712dabcab5f276cfb6b093c450db8c24528f1235db)))
(br 176
(br 174
(pk 8 31 0xb43f093f159a9cad1cc3e38cb0826f91989bca7bb053762d1bd5966189df23f37bde42d1e06cd6f2a10f691a429ab10aeb8b1c6e1ef7831a7c3f20e786fa6a20d906fb037b4cf2d6bbac4567d4526216155f99f2192bf9849b8de37055f8085a2b7cc21b288c735d10ae4d2db358f1565a8761515d9590ddacd2f9b306e67ecd7e1fe7a7961ee5b0acc3a96b79b999567988c04f437961fb787997b614abcdbf6b90df4f923cc88bfade0f323c919e75167bdfff07bde6bd15f421b3e936d8fa21010dae4575787ed251da35e5946cc1b6bc2ff323b8af21c3f373496b781ce7ecb2d713ce32a2e489f2b235e13699f64ae574d25ac8bfcbbb58b4de37aee6437a161ff985ff915f)
(br 163
(pk 7 17 0x2386e0d7c8cd7619bcde8f6d41e659263d9f0ce883ee96a1d765db2ffdc937de621cb611fad5561b43bfef4377fd95ef77c461bab86c9ef2253409f33d5088a2d1fb1c460c534b9d069c1e3df5676d7118c90f34190f7ce8ec2bc3b6b21b16b6ebe327cd37fe0b5bdff05044a187cb3cce257bcc459d88d4e2989d478c85b45ffabb3)
(br 179
(pk 5 8 0x511eced525b43cd0905b588cde12cf1b80dd)
(br 123
(pk 7 21 0x2db30137848fd847b42216dbe5a604504f4de02b379ed32f3c8e7b82afc2d798fa598da746b0b20da6cedf24737afa6f80f51bc8271e5992a15f8312fb49666b034feba418cbe442d3751fe6fa748e3dff51)
(pk 9 27 0x2d059ff6967665eaa73d3cd66323652599310a53b079eace7471ea4651e90a7dc65eab3da7190e43d0ffd7e7ab5105a59670d5f4c95a8f0a6a4ffad49f442fed47f8ff59545a731a466859a3b5fd4d3594b681a4f5f5ee22baf5c2318a3d9e86c8f686213b0c43e54420795e0b6d114df724c52911d674ef77fcd2c27b9e1fc208634e3f3d8a469a1659c75c4275cf4886bca3e6bbe0686c24fa02ce2ad55a5f6b30463b62f507bae767f0b7658fa462f9ced367dd378691a6844fffed79997d2215c8d32614eb9d2f31e0fab5f89aced2726c3a843137fc3606817b469c9f5dcdb3a7ba6a75ffea02f6b2d6a3f4aeb80bcaba5dcb15cb6cbd72f8c532439fbbe21e85e9955a2393c7f4e6bb3e2db5127411777723296b2689f3a0b7ff5abadac5f1b2943a4c5b1ad3f6813b4e634d8c1374fa3e76b1ac2c457fcd7936e74eaee1fb7b3efa278839e2788f94acb4aee7953b4c218fecbeef78d39635e5cfb992e53b0cb4ef994d59371cf7da2326b093deecb3d8fd7c38a8e9eab1197d265acdf9ecf646c94b88fae9239ada66ced5facc69ba0c4be046f1af122622b75dc42f72bd7d0b7a45253a0c3489ba20f0b4d9f4ddb)))))
(br 121
(br 163
(pk 8 24 0x37bd7ce05b5b5cac8666f0cf5c5c35ccde55e19c226f8f3e679d39938d8122e16da9f2bb1e1f9274705d92952096bc91ae7ce5daa9cc5e964e3d335de8974337b0715ffe11cd7be5947b76cb208d77bffa2ba3e9250ec205a6f458a026bb7c9af35a7923bc12efaf4423ba3ff209dc46cecde83af8e3e6ba49724de1be120c466bbd2fa0e16b58e6cad4fb22ccdaf4792bcc535ebbea9320ca4ae14998f33bb5852647a170cb59af79be441bb1072c3dec5f2cfa9f4b9c93ac63d77d1d93b3deb87e6f2fbdecb5f8cba9b55c6679fc9acdc7a57818b58cc3d95f374148da48477c70738d0e7b60d660fe26b2baeffcc9c776b757fd2649f0867e8e6377254e0d7c82e93ac4bb795980d65ed177773305fd784d11f)
(br 164
(pk 8 30 0x2cdc55dcfd37a7424120b6cd9e6f7fc322445949db0eb8f48c8e3dbb1edf4d67fd5c120c5725776b2388c5283aed2754bbf0e0fe7d21acd859fb449c364edc359ec221119bd958e6bea74d62efdd22e49595f45bb42c3705aed24a3109c7aef367d76475aa759fa61b8a4fad72d23b2c3ff31905aec1b06836c53f4de71212bb2b3d35c493b48b4c923eafa6b4e8f053d5df3f40d43aa59f20d0748b6b0b4d95afa1b35f4852f73d699259f2382dd34e1ac7dd375b693)
(pk 9 37 0x2d6bb2708dae2e62b0b3eda4ec4532b0d8905eee6d56441abcb316c1dff292b83dae665106c5a3d22dabe3ec9853c90cdbd7d3a9b837eeba6b19744b3d749ad45f5f112d799fdf2327ac26e19edc154bad0ffa84549f0c4c4c418aee2304e1d7632ce25f2d49da609b3e2bdd9776516d1118513babb3e661be1da3896a54b3bbb8686ed7bcd95779d9520feccfe6eb51b1e422f7bdc08abaf9e823b47295118daf72ca3776504d77c607787573d30585ff75aa1208c99622610c5b6f9ba65ae9f4daff866b357838cb2bb4c663e9bb2826bb4935cfd1e19b6e78613f377b9ed45075dc92e35d88c3e9cd7658930f5f0b82fb4c9f921216b5dbccb2f90837b62575f869ffc21de5a66f45dcc6d0e0c467df0b42d1f661e5e95ea2c21b5fda7146cb39a8b5df213ee16aee497fd76ced8377c477ae1ea253879fecd62f7f32ec4524bbe12399fa629bd9f2e72108a6683b6ca1ed5381ebfff7b83441e556aefa4d527e8435d79b3e2d7b8e6a76db0acd3b19665d98e62288bde56a88c84b09aff2336d9b8ffeb9f4a47c118b97c77f5ecc39abb926f35f4d7d358de74a2ba29e9)))
(br 181
(br 173
(pk 6 20 0x2bca584f6d309476bfbff0b81a491b4f5071f5c7ff4f167ff5b17c3e876d74a6b4d3b21cff8f91596f777c6650a5)
(br 177
(pk 6 17 0xf826e7c1db2ae52049b89f076520f9e9a0be31153a19f0729b324e3f191fe052788ab323906f9377b0dd8a6fba5a6bf)
(br 163
(pk 8 25 0x1c6a271827c7df515f3be7f943ff1e858f4c94376470be1f7137778f6fc05509143b814feeb663cf82b91faa2476226c541dc6da6f86724f956a07d18ff197524e7b698a84fe7e195ca8cf6e910927719fcbf359bca37366419beefad58ecb114947eae3d3328bfe5f5da846784a10ddbde63f5a9fd24f90dc2ed64a063e66f5ab8ce396109f86fd51886ef41779b7ca394161264fdd927ac32b58f2bcd)
(br 179
(pk 6 33 0x35857ea93ae71f442be05870920da6b93e5ea0e7eafd4237a4b3c2fc39064513117f86b0a688c7c1ef0e3e53945feb414b784ce376471ac3707d7d071fe9416f74862e4f)
(br 191
(pk 2 2 0x15dff6d)
(br 101
(pk 2 1 0x3fe37)
(br 81
(pk 7 25 0x36418a7b2d0423f0e6e3ff986f075d91c8b118ff19115ab28afd61b25737b33f88dd69d5df50ff43bd0440d3dbde099bb2c7ef31fe4909509164f3f91d76caea53c621d7e888e0a2ccddf2bb118fa149f8ff23a74df651ed3)
(pk 9 33 0x6fc5c71917749ca4426286c116bc218c4ef6d1ae88fa419e9bafb3c6b7c8f1ec3c2659b687a48a1afc1d7643e521c8ceb2287a6f4243e16983e6a74caeb3d0dbf87bf11f4aa744538d9bdeda0f8b8468eb18dc2ef6624e628fa2ba4c38f977eb18a5a0bed5ca749b0702ebb16c3b79bec24d229c4fedac236699debd783f42be14a0e9ecfff86e57095c87ae77c88a0f7f0e2abbcca48ed739fc4510f5acda69a2f84c463fc1f948e1bbdaec9e942baefd60b23b285d7392708a6ba879fccb66d341cb3278de7a9d6991ddd9678324a68fa19655b11c8c5cf1759ecf47864bd43b6a765c8874eb5a43bba6924167aa1e1ac2cfff92ada27bd61252290e368f82e6f4e9e8b4bfbee37a56b5f17cc8b6162fe1028adf31c52bf81f5f7bd96450fc7b4d666e5ce37ed07c2e1341d3a24e941e9e27f996b660b02eecda8ef73fb4c6c876d3d0a4fc4536d999f6a67b698ac2f7a1d1cf207f98b89d9))))))))
(br 116
(pk 9 29 0x927f1b9ad849d1479deefae43be5b3dc8b6b488bb65d29367ccefa6c38ea126fcb115b77e1156a871cd7e0257359983c16572d8095eb9c451981296464c129126b5f19e7d604b5fd8d74e1187bcecc1ef7488f67bacdebf0fcfa24eb0727667bdd23b20ff93572d88a6ded33cccbeca14f19969c0b6b17cdcdb1adbee812ca67f63481e9644fe8732f1bec520fba6ce7cd08ef3c3c6d8f4f308b8cd96872f9b66e6f29feecccab17af79848454efb04c34d18e493b7b3c931fe585db45f9a7e8f968cb7390f34f4fbcecbe65cf3787ffe7b86fc65f0883e5f7b9effce3cf0df2cda7f829ff919fdd27bc382e49afbccdeb12782c1ff72399690c7edb4359926ad0e5965a5d91f8c1fbf044dceb4e753dcf07ef5933a888844c49d88a6b47d749ac7825ee1fff097a87cf5d219cb3add9b48c9307f082fcccf0fa77fcf3169fc47660f8dc46d638d3c27b2169d6cc4c4fd1146e9d6d1bc7c7a770af62f144659e4ee48fe2d215ddd203b6d20265f5d845f25682dd265c983f7ee37fc3dfaa740d7c85c161f3d4a3e88a3c0fe5b5b4c88461e4a47658450ec20bfb1b)
(br 163
(pk 7 22 0x166cecc511a4cde8386cfe9a32ae47e2b49f44df17e6bde317be75eb04c8ea72d07d4e36514a64ea7b3026b12782de61702aec3777288ccd78f47c920b0c4c7f4b949f2e53b253ad1ba495c8842d3328cd0c4cba9d9e928febde8359947ac376a1687e2f260fa69f4290a5ef5dae4363377ff8f)
(pk 9 31 0x24e3f8171cd00ed88abb0dbbe249f375a47fa4cba4649d9807acb96d99e1482cfe71acfdc4aaf0f8931f3d7ed8e442bed25a093a52796bcc167b87c4dd36e744a4f3275d2db8d26d37afdb3d66324e3f73c59af8f85b96a711aee686593ecc424ed7d09539685a4a2ff2762621241b4fdc3f2fb2d3a26214a0cf4463249db1b0a46523969ecd3d7f49a6d5d493e4acacdf66364e49d9e9d114c541b86acc4ae959dc87ef7094a8cbe596a75d8dd102c695cb2acc5fdb67f52489ef47f1b1928dd0288eee32fab86904ca520592bd3aa0cbe3fcf5fd2bb32d3853723ccb6ee718d88c653aefb4dac49d3f581b2bda47ab9759061b1eee94996aee22ae4923f3f57d1084edaa529d47c2a4fb35ace94dba4dd9911e3f9a7b6cb3726a8ed0b967b2a453a25db599697c6e32254d4708bf27491e8946ee09bb12a6c988c780999663a654660fba62cd0141c18aee121b26c99bdb623750f8defcb324da41eaf96a68dc46eb0a764787db59fff))))))))
(br 117
(br 114
(br 119
(pk 7 20 0xae358516e680bda3a293af0a86bee6adfcf3ce245056b8a12c21662ed7cd086b4873dabed0af8215d4dbe15f6b48aef49afb78269778d6875f6e288a9bd646cd0b887493ea1542bce7ddfe5)
(br 177
(pk 8 29 0x67b8bdcb5f91518264adac6c7616c993dfac44120ea4e282b95b2c73fafd2a5ee304c8ee95dcd25c1d816f3918cecca189973d4dc43ae96919f071b14d2e6a10a0e3dcf0622f24ec9d280b9b664d02f2bdd95afa8385c243a9377c13b60a88937a4c737c8c7bb2751b09a0c4558442c54995db2efbdc9b070d84b3b031ea5293647e659a9734d099e7587209b995b6e32088a2f749eece195b4556375c6a9055eb1d76bf2091cfe22ba47e1297129be46b385)
(pk 9 31 0x118fcad60cae3de51251e308c7453873244bc4c536505ee1f7f295b6a90ebdcc52266488a2320dd0954f8a048b48c41e535904450eb8b4805a09fc8575d4dc12ca2a3ecd794a43bf6dc4d65717a5c6e875d42e7883b8c0eb73ba1aa5cfa0ea99e7f65d3fe2853d9a1faec324170ef19ab37d8a6f65a9486b771a442e229ef85f0b94ca47034390bc61b0ff117fd196146a459637504855de90eabba1729fac75aaa4237562573bccb0e971bb8c556718e852da543b0e8adb331f6d340ed0ecbc40edde4d6481338209eb30da9d5e4bbd641c1c28e4104bce0d7883b3ce4af648c6a64b2b5f5b6033cac645f14b65d569ec1323874243632a9b48376643cbbac8229f7c97852e9b8a6857ab3e7ed0d69373db252779fdc50d5ee24dbc18b4b1bd428446e97348afc74275748476669bf)))
(br 134
(pk 9 30 0x8edb1e1f9a0363a144731c9a53ee6b42e507dc8fed69ee4d1f2a32b4f536d26c21d59a0e9514a17a4a114b3c3e53872158ff61498ed2f22f26b6c2a12cac6935048183d4cc79342bef8c690682452bb9c612690f8a7cf8a0f377e22950a143c8a0887aedd4d65720d59c61e9ac24750905572e4b9d64db62f59a144555bece3e29a290f2307df8d66dbd2394d2e857db3dd4dc36c49187741ba510fa680dbbafdc522d754f8b994b34d3df8c5265874af133ee80679c8e53e47a3712091882375d11d58f2f75d091f184aeef5184774cb8e1f5d8a956230a848b806175cec4e2b84f99ee968768a671f71bae98e1d85c871b53e7bbc94fbd18ab1146c6fcb3ceccef3ddf0f81aecb13500c469785017368408d241d968434d08f904ab970dd4d0a43fd963032ad5cf7ba05c4aebccaf1aacc3c8eab076bf236f)
(br 118
(br 186
(pk 9 29 0x10e69f19a4737982d945ebb9ebac1e7ea75569edc7699fd363b6d9d5eb29950d32191e38fee143aa98087df7c68d9e779b6e36a5ad4d89d59295149b98b9eadb6d42888c3473854f6e9621307aaffe96ada5b8eb2efb0f92497a3057be24d9db271a98debae32ddc4ba1f4ba4c922d51acc166d8b5660b123c43892384c120d056f75b45a6fe982837c32667d3eb6269d0c869ebdac45388a8e724f741323cd0ad6929b6c8e953f8a60aca3542a1c5359fec497b33cbc69152c4b71250a050abd7acc2c39cd1e4f67f3d16ea3ba2934c8e153d5dd745bf1c72c4696c8caac0ba679149c70702cb4d3779c4bcc30a7a9a71ba821254cd63fbd4380729a67bb469b350d2a0542becfb2f239f69559aee2fe234b08f986698e2a50cef3d92504b5648324282857a8f33f45aa6157db98b1db2b2bc059d82f89043f7471fbab04b2edb1788b98c0d24e0b43927f66b0facf64c2c702a8c641fd929085db69a69c6556b7416b349826471f4f837ed8ff1ce0991d070fd8b88b7359774c040366216ea48ba239f05879622e983a6971147f826a1b28b615f6873dcd3dbf)
(br 194
(pk 8 26 0x29e10f7d9a72690c1657963661d5ddff458c99b5f6a61e6f5d2bd66d31204c25f3b3b1cee290d0f5dcda5ca980513f7262d2bc98cde068d23e0f57047395e1dba5594d3e14cfc0f13268e34d854cac9273241348734369dcc1f36c43a49d773c8f286aacd3b334c6c0d2631f7563fb22e877e36abbbfe8b3a38cd18277e298bb350e10c1dcd4f6d8967434bbd2b30d81a2902479acacd60687436b34987cef518ee1dc7e3dd6e338bd14c2602b3afcde25d2602b32563bafd47a66449809fc8e434137da9890cbcba43b)
(pk 9 35 0x25cd2e206b8a0ec16298eafb357f338e3bb2daaac49d4d2662f5e1a94c2c0d214d3c504915a6206a64fe41c2ad0d73cc92c42f751dd95d633135e7a24922dbbf9977035bbb27f39767bbc6391caca4d5624c9e338c4b9eace69931295753f9268c3490b8e6a423ef0ed8255e1c5695cddcfd168e62f1f0099753748d7cc532142b3dc6dbd31a7649732a9b6c69e3022ade61547293edd546e3bf2cc6ad35cba8bcaf6d8a526bff9c58896c8f2d465b595770b76c691689359df7a0b76c7cb3d9963462da5c2bc68528fec2f0bd1c166b0767aa319bf2d52f5632a5552ab7da987c69152aeccfbbf7b2aca44ba8cfcfb1aec9b2524bbd0b3d8bff9946df28d3b14dfae305b3cda2d799be839ad2e3eacc7a9d8efb39af36dfa67a8ee4c22ad26cdff51a7b2b31aafc7b78024a792bc21fbb105b6485350847c1e5b2c65da5b4c907949040f828a81a3c87812d367cfe6aa341c0d3d05078f992029488ac705b6854824bdf877cdc6e9e62151f1db2213ab24ef11e8c90f8df619ba23b67e734efcd91e4c61f38aaccd)))
(br 110
(br 194
(pk 8 18 0xb6ce3e53190d2a69acec52abca216980b899e4169bb2536adf88b34dca9410a3aac783e4d4d621b1f566a257ba49387d5624470915268791e84c20212b31ba5ccb670cc3e7ae50f622b7d36d9a29c860f94b641e3a75c24bbeeac9aaf034eb44531238a3e0ec16c2a21249ca62a748cfb1710aae5d2a6cc649c42041f4d79ba2e9a4052f629a8722cb5ca3223d083bbf)
(pk 9 34 0x753ef138bd62695445b854c5054a5a7e634fce69a7f38d7f13effe8ae7ba12cf0b952e370764286a29f5cf315d267ca90a5a63f13afce75d931c54b1d0bfea8e1c79a53ab7377d42fe627251916a861559d42e2bb3fa6e0d88373fb108bc7d148d5a66b72a6b923c6d98a25d6fc0b51e9767c4b4d43f33bd7ec2da3747ab0cf183b226e5a328cf6651cace277150aac571f4fb56e06afe778a411c74d178efbfdaa14d9ab2d6fc3d63472b2821a99448fae933d2dd2ee76035c72dd3473f15847c1f572a347095a76c7bfb0dead66bf28d9ebf8536c6abf60c820295699edd27f2f0092b6bedd5cc425662d214fefb3d16e12ea6acecaf4acb8046a85ba5585b7464d23e4a8a7562279e1d8feab0faccd67a020fd1948f329a11b3f6d35f8f082645ada297da432cf2a1cf7439c7873afd6bd4321e39f64329590a213b8b5eb632ea4e7916734a0b06bf0f14baa387feab387c92ef90a3c6448bf016ff35dd2ea9b3edab32eed9747db2873c96e0fd192a33760f8a46e0fedacc3eac7fa11d4833521d4db62916acea1cfb16f))
(br 194
(pk 0 0 0x0)
(br 94
(br 178
(pk 8 20 0x1df2b913285ed3469e37c8bd7e47ca37190b56601ace428719015f832d2cb4259dc9f9327f30b577347c0f89cecbf713d7cdba6d0845a3e0866f81756761247c7628c2b95ebdd5620ec65260a908df4c691b8c8954cbf9a7a821adda6832e21e5dd43e0936a9815d6d9022d21f3e01b90e9a669db05bd6696602cb9787913df38a081794871b7a9add3a847ea3589a1290cb8bdcf)
(pk 9 28 0x6e71e349817cbc3a8d1c4ba8d1eceb933f6ce39a59c6de7ad576b9254743a6ba4fed20ca3fd8bb59cfe948223f1ca8e3f63e5a8c949c6857c91d84f6b551849e9fc542ced914bc8bc2a3cf134814db35a6d5b927cf29461f5a8cc5832da88cdd2ed9e748fb641fa29360c79e7a3b3b0abd7be7ea5187ff13ab89bb4d2e22a68d41222652a34eef19c5a49a5271e7659bd86a6d85eb0a5ee7853cf1af7cba69caffa15af369991f38b8d7518acc3ebba68a3c5b69b0a8234a487f568696d867ae7ed67dd2c27a1941511ad24db720ffd9f72e71b3e544951cb670b4348fad76b4d350a0fdd2e80f53aca9964311f084a5c540c0fb4bedd2975ce41676bb9630b7e60d46e20881d9b51f8d6314bac5f9ebb6270cf32066e62917aec5a3fdf67f5699e12c762f3fbed243f8f96e17d3e6d564eb190fbcfa88ff388f9477a1))
(pk 9 24 0x268f0cedec8eea7d56c2cfb6aee56b3b3bcac9b47cd350856816dd9c3d463d1536d4d0a12b0ca8ef879708efeda8550d3e3cd5b79a6853d0588b07a3bfa0afc695f82d45e0a15ff4d3d879e8e67f847534d11c54a3d911f892b7e327fe8d929a1558db47b38df66852fc78d2c9c93885422394956eb355a143e9fca32b7aafe72688415096761f1d3db09059f3d34ffe098729b8c6acc626249c835aafd671f59f97190f656f12ed86f95023250ecab15991cca64ca93aa43a2f3dad4822151ed0d6b6d35959376478086fedca92b0e1fe2a00b5bf18e2b577e534d6a23ffc22e310ac4f693da74a08357175cb7e5483c2ae39464d688e879507889d6a54367f22de80b7f461ff42d236c541d1eede560cdbb2b1749263c21cf8ef6d019a588c9dd6fe8e6c76cec54247c933676be70110b6d282ad941293a5521b59b6a85463d1f05885c61d6535d5fb8ef558de7955b2a6f52ad04471e8536c930ff98d65368c49b388fc4c223b6dbe84caea7ae2cecad0faee85bf127e7fb)))))))
(br 177
(br 97
(br 135
(pk 9 29 0x36eca68ac9beedeeda6d12039169a0edb4d04888e5df26b4c8cc77151bd2a4a2247ea3ea7ba8a8c14dfeb5bf388fc6abf3d69a8cbe5db7b7f80cff13d967a83a6b8815466ff2101dd26b4d7e1dd7d24c9f244249595e766f41da667545fcdb30e8463f639bdee5f1f13d2b6aa886aefadc90b931b8d7ee26f1fc8946be19f075d9fd4f97f2256a8c48c97dc7a886998667f8063ff4c02d3d764a13223653fa8dcc25d5e4eb6f23864c8844647d37b658ee4b8dd6dbcf31f4f7f812e217eb3b95460b24de393bf9ecceeae2f46296a7a3fc7769ddcd0f7dec7358fa1cfd44fbb5c807469a27ae78976be460df4f825e60edb8ff192b80d35a623717b9e8ee56b1c660c6e8f78931dafb6e4a6f119d6d627df839e44be0d13c95466f6c84ad5c9bb122be7769a497ef75d1d3aceabb7bc5b91afdc57d58c7fbe47fc723924154c5dae498d631cb887c924f6580cbe29fbb5ba9eefe5cdf8f7b90fe9b64abb767)
(br 141
(pk 0 0 0x0)
(br 183
(pk 5 12 0xa11febee1201bdcc9b93a55c6a977c3a47635)
(br 109
(pk 7 32 0x2ebac0ad35c9ec7d1fb8931b0afd42535ca0e63b7ee89eac87f7d10a17636c87d44af2e91b5c156120b1d5238232a31187d42d70c4152496df20c5440c03d313dec132ea85d40a1f2db5c5d0ef7cd26a3aecbe91)
(br 106
(pk 5 23 0x1beab6a3177c3e1d549de11125fa475f928cdb285179e8c88c736175)
(br 82
(pk 5 19 0x16d75771fb91dae7269788aefa44240abb253d8cd7e3fc6b23)
(br 58
(pk 8 31 0x92ae9a1c50b724fd656a206937dda62a32e172c7e57a8b4dbfd3f54632b1cd1dc9af7889ef26f0a62a2e093e9ec9378f7891d8fad92bc6af70b948e298277cd11b4cde06128aa69fa326f1f0fce2a7927d9d8fa0360d6a85378d466870b94cf2232e6a7a8570e66bdc06b9a9149bd2731dd414aa1fa4e240b1c88c2e87299bc9384a48f4e285406c71ce239a6f1f84d0dd183aa6f1dc135481472d33d19b3ded76f7bbe91)
(pk 9 32 0x124c9cee86a904ef1cdb2bf4ab0a799dc295edb5c9d685dad328c1cc50f955bc3f24cd32dd6f209f55378d7fee321711ba8f783ae5c64f32cf3b205f5e686a4577f3c22b5d286769eb131311dca641bac3aa337f185cef191195e39b0afdb6b97543999ec6b06242b895a11029bc95d50e5b3d6dbe5739671324938e4ef439fa20fa87222db5cbe53c1bc0d85330ab6c72768e9bebe8e34f536c92ae43e24e07073a956844f152a8d6e729054524f172e720e7796cc5108c98ff357dccb5143b643edb0b80d7253d334c3e6b0e95e355c94c22389bcb6f4a4f20522858ce38ea32a8e690f2c2c3ebf062a16cf14775118e459e7508eea358992b922df8aa616eac8a62e75f72157ea12985dd456b2c7203719e95ea10b94ea41d7932ec63071dbfd1ddee75051e8f8394f5bf91b43fdf9cb0fa8afc2eb19fab311869900c2e7e94c7f8e74ce22f3c9272d8d3eb9ea34287cc119509f865ed278ee5b19519c55bc51ce7e9537e3f1fe27a985c0a1d239a18364cd75198ee6f1ca840acb69bddd))))))))
(br 125
(pk 0 0 0x0)
(br 174
(pk 8 34 0xaff4be9388452b5199b86f42f784857ddc2c76b1aefc3227d762f10771ed192ea35c39eca5b6efafc36d7617bf21d02975d23371b6d721d6bf5acd671197483ed32de8d57e00c6bb57eb911af9b7dc2ffcc3b6da4f97f03b907f3c56b849c619bb6b84fd09f2fe5f42fd40a236cd18d2285d56734fcc1caed749a1ca1b96bccb75b8a1daee3c9cb97595e1559daec3a65d5f593b64fececfd0a9af17d2715e52e217c2bb552115f85cd64a215f5a67f04dea1dae239a9124524693f)
(br 195
(pk 9 38 0x1046ed30288b521caa58e27a08311156a17751b90d7a058826fd3749563992ea0e75a21b0bb6e1ecacd0dd045f32d302bfa4cea1fea7c8d13fb921b67613e1d1abdcaf0bb8adba8c179558c1882da7c49def976844f214dcde32a169978bfef1426f0e08a60dd1bc1682912445c36ef8487472a10ee640a216e97bdec769998be7f8b1379ea7441a909028bc2f75ef0ef58bae2a91f5d6efad768cdd24d6984bdeefd130436dadd6dd22d33237c749a2e1b4983b0f962983a9a4fba4d7f48bd9ef66439480c54d6a648fae95095a17e472d622f06e0e65dd0bf88be6aea0524d074159997a66b4d690a391298f6849260922ad43b492a5e17c1cebd34d13cff1ef53f8d26f0a94cf62f4142dd848a7a84a63759b4b4cd69a57428a51c326969d9c0d5a5d617299040a1d0d85576e2b92f8ff324ae7b42bdfe5669a3f24acebb830a50e356d88a9d0bacdb2854d48eb836bd531ab4a6b2759c5e34c1d0ad323)
(br 92
(pk 9 29 0xd74285c8b75127f79bcd70d5a46e8388422ea1bcaa15a673cad57caa1632c17d6720c534916d91c0be5cd2bbddd4697b1bb8e842fda6453c3da38e6d598cd4234d56dd9ccb4d5fe10e835d741c7d02baa6b6ae4a46b9acddb43a0a66faf2e418cd66c1a5435694d02b4e1ca131d8544dc37874d0e9a4ff21cf5843a7b25e45671e949a535fc22a441892ef5c6330ce1c0c6a8f4a47f9e705b4cd20558c12bf41c6f30cec28a56a790265c93e2f6762957ae5eedb05f53c65569710b90b447a3a17c0c22d17b8bfdc4cd33401b78bf4c0d4cdfb05c78d48cc52dfe1d348d33542d68849ba6243472714ef4f3c94224c12bad45e5b827b7f685d44851d26e76163d3a6442b0e05cb7563dd0d29ecb3da1d6a0c4be34997b9fd8e2909dbf42281ae46b6f9af5f442b518a3acec1529a442c1d0a9dc156f13ec627874a60b7b9bc772fde8bc3118ba62d5ee3962db9a5631ce53713c82dd0fdba03086ceda67af0b639c78ca9eb2eb79d67713c748e5d327f8526eb9a767144df05ad5efd575d67f3df4c9d3794cd403db1771dd6f40add0c4cb0517c0327816eb4c8e536765d7f6b88ab3853741)
(pk 8 30 0x658be3cb2c74c86bede75fbdc5a491c249c3aa21922cfc690b1a58234f59edd6a0e95612d84566335cafc5e3f6de5d9cdb29393348eea489ad2e9a4ba6d51a71cae156762f428d567a125c48f5e5e0c9e3ab49ec9282349fe3dfac6ab3814f50ab31fe2f7193cbe9a297f1d5b5b627bd51badb23b98f42cb28d7dc46f579b4d49a5e51e9b4afc8cf75fa75a66f059246f04f9ed3def5446b3d7066a634d097c7e152bb5c9149611a466cec0a3f60db623bf046d33469f708cff0d6cc5f1a8545efe2987))))))
(br 102
(br 182
(br 178
(pk 7 22 0x29ba46b223d96dab35ce6f054f78cb6ee219ca6d0b3fb5fed917922a39749f58a6968debc5593c9dc6e27a04a99906cd42f0b1927f8fe3fc176aea3c251e66d2d712b5db52633656b34d870543d546682191ea98a70ee2d70485ac567ff9b47ff695ee3656121b749b75e1c3db6094399aceac0d504f6adff10e1)
(pk 9 27 0x1844610b4afcfe912a9a916cf9552957665567ffe11c28a6eaab719c6470e611f32bdb08b1971b5c7730ed977fdb0dd92a8f1d6aafd56d86b8ccc34a5c46ffb654c6a21599b37d07edb2b21c39da4573be1441c9db70d4ca8d938850a42c3a445edb9ceea324c73464edbc64d6a3f0a91f3a39b5d0ecf8cfb27feb390fb497ab0d70d881de381624355aec8422bd5b0b8b6e234d3244ab5692ae142387192aa60b890494f64d6d34ceb0ffce33f87d9d4c1e2a91b2a8aac3caffe27ff987ea5d4ccdef1fcc219da9abf66311825a5b3ff6dc33c611d9cf658da8a64211d59567e3303f1cf22e2ff9927baa3fec8992ff84ae4f74491bf6dd67161ad232765b61fda8f2aca3ff0f6d8cc05d59fb1d0792058fede331068b5c7f9678549a68aa38195858ad5a8929a446c7588cb5d67aab379a4db27bd31b6c71a5eac317921e6f8559c1e9477e128d983cae7784367657bd7eead26a07c54cc1f3405a5d850e93514d15199c70ad759c98c658ef349cb))
(br 135
(pk 9 30 0x15644ff955b6972fc8ab42f8f97a68be927b9a86be6472788fc46433673d94dc61985fab226f799133248eef84507754d58982c833acf53aca491cb1f45aa2f75a1ce8255d91137b37ae7598a43bff1478e382aabc60ab3390425b2c71abacfffb8f67771bcc188f805ebb380cdde83eb32465df238468f2833ff0a9bd0edbb8cffaf86d67639ad51b8babade9544f7a3dab88466b57bc8e7fd7d8eb9dc67f8826f753d19acee30f86dd215589f85f150f9d65f0fd51d75728f5921dcd407ddfef0541c7e1179a68bcca7a4141c7ef79c60a476db6e2f08d9dd72cffbbeb19b74d21a57226a92f9b70b26da9bd620cbd871de5f5a8cc8a8f2c58ffe7ab63bdeccbc7304ff9793c8e3fdc74220fc66484ade7aa68c955107a9fadb4d0f95e3337885e877d965883bbc5412b77bd77cb6a93d8443d6e578faeac2c7a1710849a5af537d08cc9e8e2cede37f536e8ed927bbe5b3d8e6e2c24b62552aa0c929abe50a69780977ae5c58598d93b67a994550e276be55473ab8d0993cdff995b2cbeb123844b3abc7a33ba453054d71a323)
(br 119
(br 161
(pk 7 20 0xaef4ca2fbd1c5ca2392abfaeae6143a5c8cf323a08951dcc150c3d89a83d33ae6290688779c535517a9e43bbf6655bf55229b5d243a9a049ea7a5caeadac89e4625a219c9f02dbceb265495f1267477d59c51c926b50cdf1a9e9bd3a958489baaad455c5f50a74e70ef22d4894756255a0d5)
(br 116
(pk 8 28 0x15deee498a1b09f3bc5e872face5b3de4d7d6132cd552995e2c48dee12b574dca646f65bfa654397c740914875f6ef8b756ac6e371254d651f32b0a5d0e2f6270ea687d637b1626230da3ac6870b195ec3ba5643552e25b7cbdeb182de994a91f79a49d4e3945e9a14d49bd0eb1ace38bcf28cbe5e92433634f818294f5c62959a1c137dae73143a9a150b6c97c56fbafa531a9efc4ee3948ea94f)
(br 206
(pk 9 24 0x5b97d4f9f70febc77bcd25526b949d64b6222f9fe80bcab3b7874668a94f71f1187fa23790a52b6214debf2bcc9e7fd0b06abef73d6d6562e98714c7553264388e745f077deac492b9bd6229af88db2d5b92be28e26c9c47eafdc713287ca65152c43ede250ea8a9956f3a9099cc23e7e82dd7671555d2e1529c88de923fceb2af5c6f7be524ca50ebeb64577147755925263e2ad0eae5314ac6e3522ac7c7419d7b3af984a6579c61c8c54c390e15494f56877873d8ab49e575532bd11a09ec5f128e96c33e63de505ace11b653c82366c61c5f38e50588d0ef30902ece1504b78ef4155bd0d416e9799d16894d545f1d12b933c14f3cdec82b38be608c81482f55c1f75935f645f351ed54982a251f2959c97ab3295deca24ec87ab2af6504ca4a55c38e86a4ab9de6a2150bf76b7)
(pk 8 31 0x14fe52faab939555a6f03a93c38938469e2449fccab1f5e4873bd1c7a820caad5b77d0fc49e6f7189e5e5597082e3938c16b5e8ad4ed67082b394db393d4fb8be715eace4f0eac6546b17c87930ffb84e577c35f05d6dac83b2dae5922fd5893d124c552e5374aceaa0f9279a4eca8770f8d5ef59d633c83b7c814be2eb732f4870bead49c74193ee58d7c9eeb3cbbf952a15748d544705adcf05049524e41a9571e657326f077dcf7a94d2d8549f845f0fb5cd90a84a166f316a97d1f2bd926bf9893d8ba45fb3904f2927b))))
(br 175
(pk 2 1 0x7e49)
(br 141
(pk 6 22 0xcf892cbeb7246a4f7b83eab496583ebf5449120a8d5bd42c9cebf727bd2e70d5be14ca49112ad99778383b2eeadbf18f708f4cc3f2f25)
(pk 9 36 0x36596e4947de7786c44e6b422eb4abd6dc3158f972ec4e5694646a7d623fc82b350956718ae519708d588ea82c822de515fec732a88de9df0fcaac6924719617dcef95abbea950c31374b27eaac41f553b8e6e2b1a5d6647113b1395a411d0f3236cb298ab195cde4ba4b92799ad1ac64f9996be77fdafa519707764256469251e4e7da0bd48d583a91eb178a72af605fcb4ad16535d5208ff2ac2cdfee12771d720a79632465dc6a30cbfb6b0e944eb1570af570a157bdc4f053caa5e953f2744153194a079f3fb588bded9388ae92386d0725e15eea19287c9e95c21ae5c7de1510ebd2d8671be14852f4eb1dee2ee9dabeb27a54cc570f4d5b2f7cb96c7d3dc743515748f065cbc362ba50bdf76617ca9d72255bed8e571fe492792874b65686dd2954288a0ecb0e1968320a0e2eef7942a1aebb6b217c6b96bb8d9b27375b1cd6f4b624fb8ab8f528f65566e917948a35432fbf1871fa0e85244bca66f325f6471fe0a32b71658b72b5d2648b3d9292a954f743a76277850464cb7d861af2f4ad33130ff64d929509ef6b4327b6591cb8a282fd1c4a47d6332c7eaf5608c7ef72bb8d5f1928a7dea1d3c7f88235a965455abca71aff5))))))
(br 90
(pk 8 31 0x1704bddb2458e645f23242b5a554187f7e06b6c9b34bddfc4063216e72058848aab02efcde5b2e724ae5f23cabb600e883fc5b6f7379983c5e7e29fa30bcfc0a5b19ea03cb77cb669f197b8436d9241a2500e68b9b4ad1fa8b088ad774198beb95624d1a6c98f55613078c11248ab9def0f1f9de6d05ddaa6ff7e4f703e5bdd9bc60aa7e937b95db322055a8f471747e115f88a2a4fccdef2ef5a313596e79d26a185d8377cb67a472303e2b0e751a9af3c4915c7b3eccab2fc7d9c838f4137c91c65d6719c7ac7ac95ad53dee3b3b423909ab3cda6630cd8718b7e798f36555ef665d2cc06c3345da459cc76909878d4af079fa1dd4f575f2237b)
(pk 9 37 0xb916b64a69a936b83ee80ac50b4858439c3b1db5c0d9383e14417bcbc37c0d5967aad671a5acab6601807e7c96ff2e8a9543d9e3f611f07c3ccc85799b5deb30f34ffc695cae76b928cc3e2d558546a93058fc48b313e17725345bec9185a694d3d77def59d89d85b29359b5d5def4fbe5c61558bd6411fc0be2875f9bf74697b3ccbc53b3b5c2df3c06798facc37da48c7ffdcdc938d11fe382a8f237fc136ff0aacc82b39a4771c95c8b7cbdc051fa7dbc925b1c90d3c92329be70682491cc62167cef439fc6939a9b3d6771accaadcc7f156d3f2bf99b28245be464349f9fe15d57cc43841e06397fc7f36c7aceffa14d685f9fc4237ce3140c16871967a6b0bfe57263f799ed9be80572b3f1eb31a6ce32f9209fd0e957501826057fdc6fc8738e7e38a23fc648b7cb6ebe80dff1ee356f721a8e14c5d5482033d19afc9263dd55bff63)))))))))),
(br 166
(br 137
(br 115
(br 118
(pk 8 31 0xeb35b5533898b2737a74eb627b7dcd86c45358e6e31c8f29bc726a08169c96335529f34a740a4b627719e4bfc77a75193cebe286be3a4d5ab6ee32f82d94f64acf2b1a7879e6c4368c72357592b21f37cad1f8f69ae3195a8e57c9595239028fc95ad4b71eec49541dc6c4e6b4735a9be0273466212e6be4aca7d360a060f80cdf0b92b0ada34a8457dbc2dc2c2e6eb66c5a6f9ec16ca4ad3c78df2c664f3ac482393d9474e0b1fb1c0a041d05bf550d6a1abc996dc130ce3f638e563a1)
(br 206
(pk 8 27 0x20d537c5f10454f29ede1cdaf04d62f305a08b5c530f9b7f81a056766f927d3a0a9985d4e69b9c838e8d5ee37e98de370aed879a7d53d71a9cd2cac5173058d466ca6ffb0ca55ee09b4c2a5fb2cd835b7a08265cd3c6f5f1ef9876899448d63ae12f22c575cbaa0e6b39937633dc2635babdd55e70e8239f25769d7285e72348260a19e2c2f7b88572da6bc7e7b62dc66b410fcbeea6e41f6ce3a703a1783887c1d38dfec2fd1a44133d096558cf34250b69a58472b97bf98f83e1ae89a57ca3b6f9c09f983fc507ee40a16e5a6d8928e98d4692e6350969ba5bc099b95562f30e8c815423f0969b7ce969fb9ee4d8e9bf8b1a45c411bfdc6a3599b162f653da796ae90b858f)
(br 228
(pk 8 34 0x4d2ae956d05c3debeca37907ff730b7395f5383e2d0969be74863ed7c89ad4d2a7068aa960ca276f07617a7ca26e29fa29eb1853ff23c3e6bc2ef319ca36e63a4b719d19be1e370760f84c9ebe55b90d3732b46fd883ef2120f9ab4cfb1758ce7009fc946f4eb8327af95a51bcaa4a3390ce6e6d358fac83c2c0f57315b54e9a69013f0fd560a7555afc7e5f7c95a2fe27306868bd631c9914f8f799b9a8dd4ad58c7e7cdfaac720b9926bcbef28642275f1a848be3f9d9c6ca022f3d4860699243562f910d3295278e5465f4586fa37cac63937c644372d0834af8fbcdf212a958c3a1ccdb29953c0a1b1b9d46e7fb7638ae2b876519fa6947f20526de808dc1abc990f3438e7791e66fab13916cfb6ede4f26c86ac4a7d3c6e568e478042e1fa14b)
(br 239
(br 63
(pk 7 30 0xa2382eb05a86957fd3cec189e1d8b73e455b751916179369e6c4f69652fc744f068a72fea755713dd422fb699b82a9b0ee3e7e1a6fc9ef47b7c814abd49d333f439a89a7a57393a7f3fa5cc7ca7c8973e2c910b3a474694e80dac78ef0799a45a6db4d7d875d46ac90e599de433b41030ae39540ec0c8b51b295d0e0b0e9e6ac1dfe563076c7a1)
(pk 9 28 0x1e857b11eedcad3a6d4bcf6e350be47a9141d938b74d2e789c2f391f0aaf81fea7ac1854244be33dafd6ad33707d163cd4ac60b56369c7146a534c86f09f316e4ac1f69638c916629d60e1d1bea5634d48b4cfc60de56a11679df2f25ed31c83ef42abf9b1c93275c7050326ef25717deaa57e1555ca8696d90d326e6cce44d8e155f8fd569bca0e97ef504db8bebff332cd41d229e1e088ae0f0fd56da741e6e6e60f88b69d7ed7c17ea8cc6ecaf950db63ef20d63d722d51b6e395f28fc84b2a587460d7c2fbcaffab2b4b4c5f9a01d48dcec63483e66a317d2db5341f3ae260edf3b282d637a0fd7d1607fc9bc6f2e6da0308a092272c2fb309e9696b341ef620edc1f94f2b18361e2dc8984854964acf27e05a2cdcd3c25b8d627e03051e4c4ebf8e17da43af7a9a3960cd69164e3516826bf2b437bf45abeb18f8f728974f87d09ce639d5441621616d4d41c6e036273d8e5c67af2663648832a1d0a97e394f0fa7))
(br 85
(pk 7 20 0x17b53cce453a00c8f4ac6059b9d496d23dcf85e7b85b63d9a0e52c147aea60c7c1f9a056d9d52cb193cf5a40269568372a0b7a9bcf5b92a3d41d30dcbea24f3fa6f9896259bfd8c907d8e9b6962c9eea799bbec9daad5d94412f8f7ccd22f1d1f23e6f82d8536259ba445a1bca886a6bd1e8cd340c1f19c0a0dbed350450cd1d1a7289f)
(pk 9 30 0xc7a11225e1f916c7ea0ce1db53584338bf220b09f63bd0fdf371303231322f9c8a17a50b272832f4ae4587d8f6355bc8f32a3d410f0fe3c72c26b0112d7dd41e5e7560c7c2fb1827d5c24791d0acd8f233b031a9f344df1697a54a7c78962445e9d887aad1f9a45b9afaaad18b138749eb7b53d8d3f2f2caa90aafc1ef9bc80d6a0993d6e7a94ce9135afeb271a8b5831fabe098fa9fa11f21b64ed335855831c9ed7e0edbec62fa2d2a55a08063c4df3c739c3f3de6c2a021f170399b1cec1b7faa319c771fb899163c87ba8bda469324b639e828719ac7c65ee1dc27d7c6a25bd019d65433299c952d09796396282cf8f3790b0f02cdedf00f4cfb173700c2549639bc86cd6d3eb36a7cc90aaac6f169be1b058f7591ed36c2d34d0e9ac042abf20879f8f24b39c9b171e71e9c799bea2a7c363bae5b5f6b185495aa0227c5a3f24516573592c953cfe57c3a12b54f))))))
(br 135
(br 118
(pk 8 26 0xc3c58e2dd4f9bdc746f377c66c79b3c9c799d832c6c647029c4eb20ada04efa6cfd94b180dc5ac79a1014f3d6758e806c1ac6a7d95d664472a5c5770d874d633378b5663363c19e526f69e47902f54a85de8e302dc7ef77a79e60d9e63c0c3a9b5f1ebccb5029b0187bdebfa95034163e50cd35ce3dd6418661d6a3d7b226050934d6c9b2f9d479689b698f3acd61db26f1c1e6dbce01af8be699695bc4e8adb112c73395204dbb18035f4dbd1eb8e3a6bf8fe5f4f35c069b4d27b8ed0fd52a15a8beb6329535b6bbeea0577d5)
(br 111
(pk 8 30 0x5f26c66c187473a87dc1cf6c722d17b5ceb072c35ebdc65643e6f93b6d85d9d899324e84e339ca316ebe71998193a6d81834a33dc0c0ac18a39b127b19cc761d13e20d425f49bad1312763e9fcc5750cdd78d5e8ac9e9f8222f4d849fd3cea33dfe34fdc33a21d0349b124fbb8472fd10192be226d26067ba6de9ee77226287463d75ebe19c18745f3f1fcbe8e6d9d3345b7f0c9f7ad1c55f676c181403f92e6126fbde3fb117c7d358ee4dd74f0def79d6d656aeab11bfb61b1dc66b9c166b399b673d53dcbe337cb8844f379400f8998673a12f7089c7d25092bc6688e5e67ce64d178e952e3945cf34243a71f98bd72d74f26bf8a1cd6bd53dbf)
(pk 9 32 0x2fba28fdeec58bf7e6e60d5684450cf580942248b6dc727b7196219052fb8dace36dc671d60e32173da55540a23ae2fbdf29d6f701e9994b5345f0be645f3da8df3e6eaa171276156ddc613ae28d7c22f9759d6558cc19fb3e9adaf5365f9acdf35eb9d7262ba43602c29d62d268c5e662f5cbe4d84d88ca4716b3edb97d73a31017bdfcd037eef5543a9e26e0e02152db6c5a9d4d5487355d5fc50813eadbbdd4546beb1088485cd4209a8cfebe9a0589f7a543fbdf9093aaf43395a122f3ff5ac67ce2c6bc7e19d2a393f844770584ac609be516ca054d8f87a4d17fa8e47e22808d6f7332fdeb0742950ccdc9b547d943762df34f8bf624722da60519714d86fca9eae3e57c1562dc74269f5ac6a92d95cd3952c4145a9a19b2bd35d1ccafe75f25378e07f9b83916569073f2763ecec456d1b8fa4760c799d63d398ea1278ae0250bd0347f4f3bec7ca54cd85e7e22ec47bd41f5fe9c49423e4d8a86439f7279b88fc4588e7d4d6ca4f3dd0e17711f9adea6c2abe3f8afd6d716f6ba5a61bb5d54b)))
(br 127
(pk 7 21 0x5b659a218f28fb96d633cb6809c7ac46c711d36417b81709938a6a6c2c88a7804f65e1adef846c321f563295c8e3919a7bdc9b411b53d8ea15b5fbaca1a302877ab00aceccc78bc740f9afb48bf9227ba75ada60575844331d30bde689eae27c1cca9b2f3acafd457ab87105d67bdf87b6e7958b4d8e75a137)
(br 165
(pk 6 19 0x5ba43bb58487d9d0346b06abb88fa120b3daa67ce604d520fd233db279ee04a781b0755aeee2bf1cf28f2d9565ec27dd3907dac7)
(br 123
(pk 8 28 0x11895d421b326b088e471ea821f0f6db3e6e619cea0a239682d3cbdef9712f9ad4ec185a3d071addba2dbd583ccc3be9916554ee141c5eeb5fad43c8b67f5cc24737d5c33b901059a1b3e2122d57b435d519cc3b6db8dffb1d6556bb86722c3e6f41090f2d0c9074cd70fba9e42c23ebb3b717cee48495c2e321eb10f829f85a6f41dc34450d9fa10d9f35b4c25b6dac9b6d6bed2cdb25aacab3f0cabac48b3730ce11a91622c7af99fe3816c263afc7e1fd59f36edde81f0cd3c96127e20fd8a27ebb80b4c075225edc3f3274fb9e9476ac58e39e3)
(br 111
(pk 9 28 0x13d7386cd67b757487d72cf9fc25c6550365039d1cfd94253a7f3ddfd88840a3dd18ee3f7b3d1688a7f1aaf8ff430cda6db13e48eff03f4f6b81adff551c7be967d72278917eac7f55ab8bfc6ca6be36f6b6991d430ce9eb76ff54907aaf93f9bfc7e24e3e91789ef620f5c13b6ca13e962aa75ae7f7e11cbedb60d7e44e031786b4d8348680ccc24bfa39fb99a21eb6dc92782c06212bd105a7b3a10ed92c3683a86335ce9119676e28fb542eb91f8bed651d7e25523048b204a43035c91d8446a2151952f89891cbf04655ac7b4f38d5c3e3f0b4d62b8960fa85f031143de59129d1098af456e279f8063e09b175838337e359f999c69c23018f67aeabe2f9dc33b63d3f067472787f23540ce031fdea44d62daa33f79a20e065f0962c97c56eb9d62093f23cd57538fa150f86c5e1f80ea8e6f79315c099736989e24aee355b28c8dfee0b749ae885d722fa6c9db3b6db5c5ee2910286d639f06fe3a37e35e8bdc9ee35385572db67c3647693164d73b77)
(pk 8 25 0x6ba9c4b0597b694f342a12ca5517a7577092c94e7b97d940a5eea216985fd691a2025fe1cae5f74b680e842c82cbdae7a7c25136d38fcbe2f325b70dd59542feb3d3269a9d6ca21cd08112cccd65106d3c46244d13eef33a86df27b442a7b8f8f5ac7bd628de9148702f14b07efc75c380c9ee225abb6dd57e2365359ccf701db89611bd4d99134480cd615c73a8fab61f73b46f7da28a58bd9446c71ecd6d5f9f8a2c74d4b7b998a34f7706c2ca2dfe3)))))))
(br 127
(br 115
(br 116
(pk 6 23 0x736d4de099def9518cc2fca0232f5a7db73dbac322e6e63b95cfebf29f1e2d969952e518b4787404d6030c8f9c4c27ee91)
(br 111
(pk 8 30 0x12ca79abb8ce6df67f2b8ff4394f2ff6e3227a561792a54ae7f6dd224ac7fb4669a54d6ffb95dc738fe725c9988c6e58a19c91c19924dd0c898eb725e4ad481425f9a70fe9fb73aab8913b93672b64d4ddf89695230572d9b2e6f7179adc2299aa68cf706d9f36644d9bfbf045c9731fd3b87c5a06a8639714244f6f3ce033f8bcb617698b72a42dcb9fd9c59a25691ccd8824d90668e46bd41dec41404e6c8d476a1d28c4f21a4b5ab4d46a9f92d8261914fab84cb64d030265b8e40319c2b9dd3c0eab99cd8a7e6c060a250264d96e0a4ac8c5aa8cee23c181df756e5)
(br 151
(pk 8 28 0x2c65c72b91cf3e6cde58d8c04775b12f36953dbe7a98ac189567cda528a59462fc716c5f94cf570a9ea5e0ec797983b7b92d6cc98e2dcdbf8b134ce66cae1cbf98e95968320a1d648fe57eb0c336b60b511dcd295698c9bc0af9bf26cb54dd8a0804b1011ca57d9e46bf93dcfe962517379b8061bfb9a6f75cb588d366f2e6c185c9b337dc1c750df988a90d93ba5f2a20d95d05f62bae64dc1c6b336560c11e11997360da45cd2e39373ab249638b9e648e5f2c18e93604417b08c72f95b26cbc1d7f077412d4f)
(br 100
(pk 7 23 0xb9f735b693b51610186b79330171fab272a74c03a7c69170f34b69f535899cfd109dc35bcbcdf2089787404e403c4e434ca791b94f9cbec3af0406c63acb88c0ab50ce2277d80875524a838b721b36256ae03b056480a2f3a9fe90d2269725ea44535992390761d014dcd)
(br 109
(pk 4 12 0x29cd2bf6992e696c3a2ac75dd36fb)
(pk 9 33 0x118d3252e76208f089128da1c95a2bb889e9ccf19c8336334f35b15137d2a79cf25681a5cca225a636e23f30da592b0468d63972c71c1a4febcc7395a3978279c7737d86c467f21139b57231eb218b4e9748a34af52c1952044e5282d4424b97704c57480c44eb561cf19f21998238329d1892a5cc7dbad5d64958ccdf58c8ca7c1bb11c134e6d04bc4a510e4eeb195d3df5b8445ec1936d6eb2279185e8233ca08db75a9a44ba71de6c7cb5372c58e0a097f3c2e907c0579d2f350e118e84605f237d1256c6339b37c1639c1f3ba8cad60c03715f222bfe81ab180874776dcdebba080323c700a1d9bca07c16a26f014137bf0339ad189de3ce79d48d6a228b4bfc20b643339b1452d89d6b8e5ab1c08f3bcc7ccf4ac4ddf828f24fca4ba8f6e118ebe56c775b9a52e1af97090f872064a2dcae2fea754861fd5b9f3c4c66a7ca729d94ae6f58fa8e5b725153d4bc86d18166cdf1b8b896fb198088d83028745e875a95cb679bddb70ebaa0bd8b62a6c42e792b9ecdfac13d4e8209b922fa2230885eb193fac89f2e27bd96c2fc7107ac03382bf3ce3b89ec7650f8efe619bac3b13d77756f0e8026bd3d2c4f2dceb22ea315))))))
(br 135
(br 98
(pk 8 24 0x2e4d3a95f9d7dc0c8e5a9dfa34a50c06e35a8341cfdc97338f129dca3e29758c748d4c5255125ae5e716b8bbe9e871073d8e5bfc273c661f028133f68754f17adf737fd19a86470bc9ed69edaff7452de7e103e8c972879c137cb0c5e953abbe87077de33cae2dba7b8c72a30296c3ebf778031ea92a68cc9c62f3bef39af16b4c8edba8c0a5b50d94643c8c7457fc713c3e64b88799e0504c3e3ce1d1e71baf07d192fb9c7b4467be101377c04f264be43a9ea35dc972984e43be3907257f12a3e0ee50f7149dfd3962eaf792a3117b4c0a5b6391c3ee350c4fe2bf57)
(pk 9 35 0x518dcc77b91f882e2a576508c338f2a0ca39c94ff25a88c79f2de53d8cb163df995ef3de474f328f5195264b127f58a9ca75f1195707f4513ce41e0fca71eb61d33cc7e9e67e894f2b2172d8e4f3715ef09b1610fac6bf2d19dfb8b71ceefe355ce873782d440622a756a7b6d612b86f86230bd3cb6e34a87ce3970ddad4e64afd946b3217b8bad4aa75947874c2ca236d27eb88864f7e8a6f1bbc11c95ab11c43a4bf7238f17e64c13bc72e4827ef58c3cd191b08d323f157072669f2fdd6b1c77c82805b8c3ee5f7a7a8c12a36392992fef90f897423f9c82542770ee64656488814cf650fd385e2a21e9cf77f9d6b8e3f765714e8f286fe682225d0aeeb50f8e585f227ed2261b6c4bd8e4609052856c23a707e544aa788635d3cee17bbe5bcf35c966e27ab9e786a182be0c56e38e4474264e37b3cd52b1b0c222f0a87c0a5b5ddaf94278dfc6b1f777df2231938e513eee3cef87a6bc12795d726b9916f09ee7447638cdff5))
(br 145
(pk 9 26 0xeb710de67ee4bdc8840501b2e1388bce61f16c48d63323498a1759775973c544421f4b20e4badce88223276951f4f74b4e84348b2897d62149d484605023df8a850755f489671518448e68e2b0b281bc5a671f9209d6133cdac01f58291c2e6f0bec665232840a50b62f0ee5abfa1238269f012fe459eab6981563df1c4ee651181668e92e5b20cd86b4b87467d69a02a7c2e6f23be536324ec5eae010452fb1359ed363de5fabacc77c6230bd35d449ef831de720dae5ae5b757ca6c8275eb3d9e75fd1f4669607d4b77e51ef2e13773dc77adf48c3533a3ab8b853694231d184bc97ea932310b3d8ee7b9986783173396273ad48039eb64d7b8eaba7871a5fb88bee12032795bd59d945bc89827287bf1b8a5ba95c257203ef9c6d612bdf4b6791397388f9948cc7392680ba9ac0742bb952a113fa87f0962c74da550d561192d527b65eb1ac744d8f93646a17cb1d95d6fc971ecbcb65fca816721f0d99e94d61d25a9f27aa497ab41a7)
(br 125
(br 178
(pk 8 21 0x4a5e03753595cabda7be6cdf193892fd7a669ad936de3faac494637e0cb9629439dacdb0639ca3e22fef984e980c758eab84b6080cb42133b2d33313b7cdb8acdacd0b121f5e58e99bc86a08f12f560ef5bbc2501b0885fc3bab9ef125b75c73273ce049593795d222175a543aff44b6cec65b477209be047b15deeb55213e56a9f1dcc13db0b2992efb1cf977fa8cbb5d7acdaf969a09a77738de69cf78d13d8fc9e5ef2f19ba9bc2e6b4711d6cf67cd3e7befe83ce72a728b4f93cd1cf69588e1e7732a9dd4b635b36eb0f608de823f73f93c8cc653b9052e02a7d1c3ac7612ae07968a3cc4dab77595dfcd9df14f)
(br 185
(pk 8 31 0x74c621d5ce1f2f1ce0ed6adbb2aa4035705f129dde5b2c48c0ec5c6523c31ffad3793677867ef8cc2fea79003ea594b80874eb36a72d82ca8f52e69a0219e44ebdf15f29d518bbe6629faf5a54bf9ef2a5b723849bde6d708d12db29622cc8979341b91750b0746619baada5cff8617963eab9cd78cd772dbbe6b3cc6bc0c77d12ee266c03f79c5f2c37bd593ab0dbde74f094b99d76a9d2e838266b5c04972b99883d68e53d8ef93b9b436c4eca1f1ffde6b199dea961994742f3bc8ceb4e58a6e5c2fc76b450fa5e65cc243a44d3a577cba2bad4d00fde6f26f1d8746252bba876ac9aea232d99)
(pk 9 39 0x14eb180da66fa6bde1f058b495a6a5c65d6aee9525e865cc3ad719928f718396b7be77c1ccd826b123b5bb8c5ba62db8595b0cb8d82c19ec9753bbeda5e143719b1ff2d3396209b0def3249bea3366754937c64df7db70cd6db4e265ec1f82b19e404ef3aa9c8e8c4fb5075729ad70125178ce50a3c4133043aa950ddf3da9f9d7bdc948b29bc9e715beb12e1eef9ee74645e330ed587bd2bbedbac625ae0144d86bb9347594e2649efe3aa78718f4701badc958c9f3aa7d622f39c820e8771e199d43c4f333b9badc5cff7316e6e736c18d61775eb0cdd5bc20c5a9a114f7b027632c5041439b90c26b9014d699824add6fdcd637bc2f4f8ea1d0154cd907e44f390594f2f32905d5222c80b4df29a166adc0cf7bc93641471c69dd7c61aa88cdc56980bac3cb1e3089e5be6add4fbf9fb983a02eb3b8444f17019d47b8d627958cfe24e3286595a9efeb653f8be8ca185920ed198c17782f721d01275ecf336a1a7b4700f19c5fc3b26c24b6917cb6ea1b8cf2da7b1780cfef3866b51640595b56317990de661d2e6a21f50c061dfad94fe2f0ce6e67908d5ab8fe1fc0cbc2f5b3acd83b2c69ca3773def23b8c85b61ed25874660297ebc7)))
(br 165
(pk 8 21 0xcaf0593aa5d2ef9e624b925f71e714bdb758c05b5c4f94f1fdec823d87d397329c2bae77b4f2dafc7b23638f26423a30b24a472e6efaac78a213da24d1def5482d9daee10df39e585365cdc99d2e76df701a4f4b892fdc58e4110414f2327106973eb6b32b6ef70f1783c4ab19bf958ee8c125938e383dee026e6791dc9e65db8e45958e8427e5748969f6862e5bf199b71f0c54e8f05cdf028b2dbef045e58e9b07dfac64108664a34684b691cd)
(pk 9 27 0xf736e77c2220bde2af9ca9e71a18dc721dddf19ad46fc608ada8d8e15277e36dc59a113cbcfb4d19b5efc19f7c3e5b17b4d8e4771472a313f8cd94e4665046a153e12c8cfa8a76bbdd04592b8beacab2ad94b24d4f058096dfcea75c7eb15343224d656153eb52baac9459179441d9a633ab1654f9d64bc3e8265eb0b8aede5b28e6c143710d0d797286c67ee7ddce51a54775288fbac937de11f28b824b9f74ea5c94592dc79a685d1cde167b81aee3cbfc2b1b1c12d84dc3c37f74dd330d0d95ef7f03bcda7d631b9ebc518f12effbb881a7bb794f859343d1e844636b3076d16405c4d6c72e6d3eb06eb5359d7282dc523d0aac8688fc58e8c40aeb7934c6e116d751bfac46795b134ca06f708a5cf3810e6dc92e6a2b96479358a1b5a9dfe346b1c8202c2dab1cd99))))))
(br 117
(br 115
(br 121
(pk 5 15 0x7bdceda5cec546eb2e2dd942efb1a88b1f0e88b0768de46d41db)
(br 111
(pk 8 22 0xfd0ae32d9bc770d9e716eeaca3a97815e65b2b8844b968c050147b03b121a568d5ff4136516e5cc1d91847b65a9d78cb370605e6bce1f4b9dc93475f6269e66ad6e5cc0a1716cb963b64de4813067d34c653e97713a22e668142e6dbcf4d9d90419e88e08e442fb16246b9819345cfed5c4a775ba8f9b6df6bbb784608fcfed72121d3fa74d2db25956f45a6e484c8232d3e0a0ceb9834a30e806b995c36415ab6d5c1199c2672122b828f8133a4ffb2a3579c1d96272ca07d2a6bce8c1ff4a9fb52260fab9e63a5bcd84dbf8bcd61d63b4a9712fabac9a66f19c0312569360bee34d46943afb3ed2e1ddbe8897b626fedaff37d89cf3ba8679a5cc9b09f712a895de65cf7f96273bac95a0bf9)
(br 101
(pk 8 22 0x671e7230f8e088272bb8ee45d89773c70239a061c826031f511dc9aeaf38d68fe746906877b1873bb8461dfb0fc09d1b3eb5971a73b9b1353a879b71aa4366bd32b4d690589c3a4d8b91bed9d87fcc4b8068ae59f9b0e7295a4d919166f82c9bc2db20b78b998426b50eb296d45631dc72db01676f90e77f9be39c1604d63588d777118e405040e741011696dd4dcc24ee9b3f4f25cdb6f0109f7)
(br 91
(br 110
(pk 7 19 0xf20de525a1c952a253c39ea4458a824c34269ce25b6ae096c16ac95c1d32b4b1a6cb70f388c5df3b92254f2b4e4ae67915a73d887751d105d94f6795fd1bb9251cd8fac54646dfefb1b95d8351278d59d9bd943e568e7f3638f34b2d88db6e4b0b069ad308c5d8e1f05)
(pk 9 28 0x7c8bdd7a68d45a3b9ef8e96047eb7cf31f4ce63ed8ffdc11e55a7786f4b6a3acfc8d42e6f95c70477ca67d1994372f1521cf2d61bad8c74b7a3d65c18f65c7de57b1e826f95896d46f73cca946461f2c40a9c9a64b9c92ec4b62272b833e3a55968c67d196d94736360c3cfc9dd5c13e56316e61a2c65dcd2d1acc5bfd4860685bab9633bbcd83d3101ac74ab065b0958dbfd186b898eef36e61c889c3b1cc7e53c279dc39a30fa2c1dfecef656d83e1f52cd0ef2e0fe9dd2c3f52e770ab56e5cce58e2f0670a8e58e5b5dd539e37b924c61f08ac6b10b96d7f4d7bcc724aa2f7f92a2270ef9e1f65a33c84cb31194ee0cf2acc6fadc265b79813a32584495971af30d1175c137328c9e72511dc8b37351ac544eb1853e3f468c52e0ec79f328c672dce082316b7c1a51f5ba5bb99d78962ff4ef0b79506ec6792a7b8267ad98573048ce6d8abce48679cdd6e5cc90c24bbbce4a7040d16e5c4da6a7c3e2e6076c21f69b3cdd6e79fcec454e9fee62a5e7d5b894736acadb12a111ac9e5835dc2437e63ced7ad595b6d23ce0379a5c90da4946acab56db73638132e63cf8464d4b28b68c8e6c4abd5a916f905))
(pk 8 26 0xd33cc6c1b6f653564e7e9625a5cc062083b6f8411b564ae3fd1af458834fbe4f913d05343af32b5a6053c859a646397cb25bfc3ec26f82c0b71584b992c226e6459e74f04613f313ce084b4f7982627a0817ac95a07c1dcd813e33845049b90cdcc486f3828e0917623b9f27a3b945a736de117a61b169e87db77708c1d846723b9ce2a6677c96af3d8c397c87da62e2c40609f13a44e7c9c917bfd9439bb872ef15091fc26efb988e6dd6494739e4ad58c0b4664e6f8e77ca8c5aeb202565c905806f2db1a8265cf1c7ef7)))))
(br 121
(pk 7 28 0xf320afcbfea1f58c8b11c469569b6db495d643ede7ee24a95e1d422be504bf88fc643d181f3f4b83e596561498b80a5e2861c0cfb1d3887f464b918f25da7ee3af118bd832fd04f65771b2a55e85cfde6350765686cfebf71a85f2e2c18787d2a3741d6249818cadf443f97217ec2dd7e8e3d410d5f6f651f78d)
(br 118
(pk 9 29 0x254b3f0f97301018947f71e39f77e024f9a00746e30127cd43890bdde32546f47a3f20dff59489b3e6f992e3b487bb84ffb6d1d073afe1df6d36d0045de6da0e6e3f3125181a6c39d3e6847ea4da34d80d0e2f0f4a3d8ffa29a6cfa272e0ffabec3ecfe5cf49e7790608e7d377e3dd4a15d26093cde11f313c4884e99b2088a021f1f436a9da75ef8e42f4281546e977df70e4ba2637bf8f794fb1dc20768d0ec7616d1fed809e31fcb9e7d572db65612531cbddfcf077adb6cdbc7718267a0bd18e40663bf80b943f23b7f5758779f9fc0a7aa39b1de9e1f92eb6953d89b2de30fda7b601d198e738ff9f1ff2bac83ba9de51cabd0b53fbe1f83b5dde69b1a8b725b29d543653dc24fe23cea364806ca6b5ddc5261d0fba9731ed238d7e3de217f5aa191cbf128513c75d334b123becfc3f3d4da50fc3a12e374505a55fc4a518e809e769a0e050ffecf67dce844cac91cee33eea7be1fbec1d7f44cfb3fb8ce4429f8f12c0494f5359f6d09f627f650a874f537c552718f698d)
(br 109
(pk 9 32 0x4212ca1f3afb9732b48245ac64f9a2f71a0e1b5ca1404d6b1d0e6ff3d82ddd54f8fa9bf70a9c5ea84bc2f7509c728c4ff771d4946ca3c7a874ace897ed2c23ce93c2c13265cddc2f09509f87e25d0bbc38aa2fb2e6b19ed1b8809dec79a3a3d25495ee839929d4989da2964771a87df15f8847e25e77c7f89c4a9fd884f63f7c2ce2c71fd092a4b01a8ac48349a0ecf913324a1a185535c5c6ebc4b717b1427ead1ea082a723d8f8d10a9b3f1731d3bef43e0e6366aa47bea8716708f5c41363ad52af9209923901bdcdc570f3af20c9eb95dd9f4e8276d263eac675030ab138e4d33cc4b1e03759588dfd327907eee29d6c685a244ed5cc7c4e941175a4504d48ebde97326d1ac75dd5394d365c2091d07d4b324f6e35abe48b710eb28106702fe4dc46a52e60212377c95aa11f69)
(br 97
(pk 9 30 0x3d2f42ae71f59f7bd0b929558cf94f9a936985db62135ae52c829b1dc3de1c5e10cd0bb3efb4b11412733ed5d266b01f1946ee756f8fb7ba5ed04becfcc70b3ecbb9f8f3ec5cda6db017bbf17315e68b9a7ac6e28535ada027a793bd8ef71d0e5ee9b77c773de7887955c88ada6b4d758fc12fb829ef91ff50739a7b8e62eb91a8e7bf2a4783c2a5b63f103c4a433cb1c9dac6e2da6f8e90eeb776933c04b60518a6f8713f6d430e9ec6ffb63983150555cea946f6b4f5c4cf3d4d13f8ed3a97a850b841e3893e697351378df7eef879f851f7cfc93bf1ccdbdc061f4c3f64af67d9f2f60a379ecc9da4d9923901bdd522f26dfb6e9816c1f19c417026f88a1d1f82d8483250f9a9790bbdc5b9ecae4fa177de8037241a0e3905afdc6cf8c518a3eca92cd611731d0f698d)
(pk 9 32 0x975f9c5a7ee6f4bc3f531d44e65767c87fb3dc5ca2d62f0aa59be276713de5e1c06053ce68af0a5b17855042ba581536a24dc71225cd301870da0df84b20c380c7cdb371c5370efb5dc2e90d440a7ba6fe4f7c73afcc062a68bedbcdfa3e30724b2f4a1ed2c24fc28fdcced5c0612c7486bf1af6980d078c7e2c9bc6e4a8b38bab3fb4031a1e1061fe3015fbccd64a87e6b3e26f8c1f0279d9f07e695d63a94b9b726b91bb695a008fbc6bb8d4df238ddd4d69367d2e9ab96d2e672a18de8b71251f92c4beb27b4843a095c2d4d4f50b1f8d463f1a52a4c5911c7858838471753e49bd337c6e1bff234e74dcc8b1081e38e72e647388bd8837eb5226e5eee0bf88ee8223e2736c0482eb150b5926da15521b3aa58f0f89675cba1ca3d4da062d8134c044f9443d8201d49447c2dbb83dbfdc54b1fa9921f13c64f1fb0bbf9e251d1edd4469d78dfee5ce6c60fe4ee0f892b877608e77505824066f5dc2e71f7a138e79c5164dba85bee06b3c078e4aa7f18b2415fbd))))))
(br 167
(br 87
(br 135
(pk 7 19 0x1df3befe9ac71ddc5365b35dce78bec77a75e1af04f79bd36e2b9cf6b102bbecf024d90dd617bac3fea7a053ca6cbf9422c49dfea75dc83b6274f0fe1f5163b869063f22735d5b4ef9b80b2c68957b54eaaad32d8153632c73abd870ef5f19753254275b58e6110b9e270a9d7bd5487e64e517c9408171f1adfac3dd)
(br 145
(pk 7 23 0x31de7543e4ec9534229b3f9eb28825f27978d3eba31fc09c4be4a7b88a937bd3d352a0274adb29fd9e215cc885ef679c64090ba4d552b8d2e5f2788a0244cf6e27e3d4b91324fa146456e024a7f2773a3acc94a17be4fd2e6721fde917e755251094f16ccc451d528f884790200baf20b288a3302b7fb4c4285097b747452fef873fb)
(br 125
(pk 8 35 0x67e684b1dae722c5a1f5893505523320b92459bd62f916a0ee9782779733585466a33aa9c3078df88940b69ecb697024fcffc677cbc0fe37a16b0d3c60b8fac1173786170f8b202da7b75a5dc72277cc3197f04dc47758cf5d78e1e73f791d49e9b3d9ac48270f28eb4fe6f243413053aa927a55122c9da3107bd718fe24b6779c604e3971ff1ceb010951370496c3f94ea67dc32751169e33e0a313bcf271a8afe9acdc2e4d8ff923ac2978d794a313cfc5e2a0f1acdc942ef763a442a21a9045889ac6e83f56bfcc93f9de8c47cc71ff589bea5cc7232b627cb9340dd)
(br 175
(pk 7 32 0xf30fb8a2d22dd2da4ec2a4a75efb639066dee45e0232be12cab18fb30cc8f639de41ae404dcc8997db77be6cdbd88850f5f5cbde4150b4c25c6fe2447864feea2670ce937a77b6e4ec83f70f645ec8e013d28ae61e4a60ba9d5fc4bf60fe33e4bc8e9e1793e345f75328f30c8a419e6ad4283f4c2f779d79957317f1c1ed69d3d239f91bc459)
(pk 9 29 0x17dc8cb740a3cc11c91c8b7bdf25dc720c699ac834e844cb44799718649b906d324e83a6def0219368cd7c5a19d8b288a399921eb6fb3297906f7d123a7614b9190fc4f7c0f164830cf44b6e36391d041265bb427196c3ea87e1f8ee4151a746f16d7e8815a617ba1ee3eb28839f5afb2982e30177c648e41fb882b91cd55ee12b19062f011f8b2caf7a6ddf239165de375a78cc6d320d94cc745522c87f534c7f0a930cee32147e75477b978855fa307a14c9d2b67b7f368fe809ec2e6b0923bdcfe1ab4c05377290c85cf83e8c5cf8d8eaa418b2efb2bad432217cea32059d0faa91cdc9ea16571a6d46f7e269866f33930ad32d844feb9e8a4cef5c916c72f8bd2eaa026193c3cbe6eea0fe36d50a46346d4e8c9c37a90d277cd7388475e5cc82ca73836a0a53989f0c9a275e32e1b9f12b2673ab1f7f93a5cde4f37585ba7ca8c95982ca05193fbaf8cea8377cf60ee194a41ba4f758e77520d26608f7bc75e33420f198d1fbd)))))
(br 97
(br 153
(pk 0 0 0x0)
(br 143
(pk 8 27 0x114845afb753f815ae2f77c5b9e5eeb1b6a885c7bec3e2333e2f77ccc4dd14f4982e7f3513ee42f77db983fde279c9e41f27fbb68668330d52eb422793af6d4aa8645ac6c720b6e053737be441ebe947d8434479e5b5ee44cbeebe619bdc6a9377c8f425d3d1781145ff88f5ebcc2a399052a45a6c86ac63253ee918fbc8e17af8976e3de27b17cfc39e30fb2244dae05759a663306791a93ee552f70253e88cc4f19028fd2a4ddd05d367e8ccf7a791c787d3fa2e5ffbe94357ba88f93475a3d2a0c13b6090beb9c57769740b49ae02198f5b)
(pk 9 28 0x1365bb0626e45d5ed1808a21247694d85e3e5139c8b7c86409ad1fcd2418ccd71fbac634bc83c8fcbe8cb609ac639c7fe2779ad867bcf208f7097f4daa44550d2a050a9ad86413c8ee91719df3f58f1c1efef13d6179696c450158c8eefbe4793f10bec82e33da6cf61c004c95a06bdeeb3f8264ad225c61e1fdd47ec375890f26c3e5bcceb1d183d1dc48c128f4d1f96e441e968f11b4af87a4df7910f97c2a5b19358bd8f421ef9e333fa56888572176271dc4535afe96d864aeb1fbec2ae34887a785bd4b0635bbd75b1395a952a45ac6411ce07a558dbfdf2c4e4ac829e3d6e6c713c77bd22c82c7150e71953e27f592b58e22758ce44f2e7b7089d6c150cd3e3f2d95ac7231bfc49e87c6b5b7190d62746222bc8f90fe8c6b7325b1e45b1d633733c9e79e64e194423c3027544c231c3478e6dad35161993ca311def48b359d78096c95be482c7051f23c25279cd52335c87873f72df53dc136396de6a3a67505333c2895e91328c64e4321f02278a9794f85ef71c8d5d43c5a6b04d4f854b70347a869ef99c252df0601c72dd0dd)))
(br 82
(br 125
(pk 8 27 0x38d13ce098c7a3a61208f7c7742b065b1c4dfa9462a01f91e74677b0cf7369116c8ce311b58f358fb9bc0d1f8dcf712230aa74f66b48a531cc779979647991848de5c7f434ef8e63f009b8677c9ac774d81a4590d3d854ef2db48efbfb890d1fcc95fd21a6b377bcc8369b1ad0a1242a55c8be8da674627bed9a6f70aa890be69735c893617f19f9ee649bef936591e25639de231f809e6ea3b9bc1321a6e823bec634a4441eabfa3b96c7e234f)
(pk 9 31 0x1a4db9fcbeea02dd2f7c5ca5f05fdae6984ed8117f4f35b49ef3a1fce64a0693dd4bf8651fb3be46ac5a5ec6939c78fe79c3382d698d1ce3b8c9ae84ef094b9e88cd838d0fe75b5ae3484ed8b752fb00edc73b3e0934905545a3f779b76b0fc255414753f2f888bef60b5457c67dcdc2f2e555ae5f1a8ccd60290c13b6dad24602d191ee2d72e6a2feccec1b4ced2851f9de12bf918b297012e4be8c7b88b0ced893bc122a0fa2fb4aaa412050a9d165fcf734588b7179bbde6b0ffa945593dbe76674bb06390c8761fa0b8a8c7fa11ffdce334134dac605c714482b928b04590b354fe77ded34fdef22df25f3cfdd63010fe84ef6383f8c893c643639dc93f8375404ebc231a373259f6dc0a41079791bf21bbbcef8ce3bdee2199b0dd7caaf61bfb89f34034223e33a44f12dba5dd442b90b8231217a11984fe3f77d92b1d2a2f3bc0a9d87))
(br 180
(pk 9 26 0xeb422a7bdee32c54f84a861bc7d1e789ef6e23afb84a8d4307edc5e7391a7711ac309f724669737a9f1795aeb23cc9b612d275790431093cfd4e9ad7ceb8e087ddde9d752563bdef45e2ff48befd3cc43208f7086c77b4f84895d2123c7f8d31dad0ab19553c0a6e33c1fe737a63484879efe914b0e3d439defb009e8ddee9d6d028544f6b7dedce9ea759b0c4ebfe6f2589e69e564dfbfc0f43a75af7b814363fa1c8afb0147c6f7ea513dee41dbdf7860287804cf9b84589c898c8f5e4f379cb6be4deff0c937d7689454eb208a1b863f43c04f3d89d5b4aca9f01250ffb808afd8b1c3b9cd8dcf4de21f24b1bcd8e3f756e5695920e992217f51dd2e373abd35a14b621a7be4e3c4f4dd896626ff61b7b3e44cf261bf4427bd8ac354f8f71dcdaf326dfccf322b4c4dd)
(br 100
(pk 8 28 0x6ff0fbdd4f95a7942dd6985bcda53bcf6970cec188c57def63b4d36c1aa5a48983f8c3cf74bcdb3ff7c69db8227b0e095b14379d46793bf3c378fbdcb6d367bdf89c79d085ddf679fc3c1f7bafa9f17a8d8e34c6a431e75ccfd1e757f8df3705a698c7a090b9e46e334aaa397bd8644dc6a19edb70cec1bbe5b1e4bb365f690ee6b98d3a61bfba1cbb9e868de095edd6dcb9bbe5f07dfc89cd95aa13cfac9430ec4ef7b1c5e0d0bcf363)
(pk 8 29 0x275f605429e7c535b270ab6cb6024864a26e9ecef3dc261c4dfb93f3ccec5d3fd4da4c05ff4487cdecf9071b1b9373d8326bcc3dc6cf20c6ecfba5f66097f8a00dd77b5daf1bc24f39ae360dd5b466d78d07c20efef7b5e240a8720d1ad204c86486deb9b4cf7dd488cc3cc174906aafb4a3960d4322c75ba77a776ed3718ef9a3d4df70dec469e23bd75ef0eb181434dd42b4d3a8d097b9163748b8d6c25baeab1b062dcc13cbde3743e78de8277285ef8e3fbdca1982aac1bdddf6b9759e44cbe67d88ff4ad7f7d921a684f98aefb4d552e565736dcf63fc6886b5db760c7fad23d633c87ab99fcbccf8719fd5df2f9730ae381d789c7ba0a5d0f5b3dc1fa7c40897879ba913fba982b18b2f5c43cc9e9fa1a3))))))
(br 97
(br 177
(pk 8 24 0x9b29f6ff04c722563904c777e8deb9a78c917ab82afe27a6c8c234a321dea319395ce127aa7e140a17bc90ab632593a88fc2dde405c67428588b531309429dcebc2f7f11a6ca93f4f0cad8726490d1119223d30e4170c3927affdee8062536b55487489b0c8cf208c5c069bba77e34418cfbb8c3782f59377e3fa39ae1ac4aa42c0bc32ed1199077bc5adf26c663b84ba98b5efc9b394f1e91a947319b6b0d745e7e0e9e40bc5a47a0fe46d2db843af76393b0a96d7c197bb272d8ee2d3f88c2e4d3f1eab82775df2f91dc49f4202245a6df928c8ef178d5748c723f2fb49423a1f712d9ed9f0e16c50b14959dd48f5d79df158d51b5cf65cdd6db87d8ef73f8150ecf6191)
(br 153
(pk 0 0 0x0)
(br 96
(pk 5 15 0xd2e36b0f5fa35c65b64eab0b0d4a67dc821c1233d58c7e03)
(br 182
(pk 8 31 0xc93be0a80eae35aeea8748b3dc6f706292ac4e8a6848ee4df3029bc7221a666deeeb22526e696e568bb3646936b82c16ef3173f1e175eb0dd6d75ce0b1f8943c161504c72eb7c9162e0f912c756cf43d3e61f99787eb602f619f8e6944283b5d35b6333cc1acce3cef5fb1deec24112bfac68767a3823b39aee6612daab05a4c8e3f71a1dee9175b0b5dac034ee178cdee9affa099be0b66726b5c86d18392ddff4ee21aad1468e7e39c06df8f0bf1cc75731c7e9b7196f3c39eb20f7fd1c81805ba3244d7ed777c5e7a4d9fd8c4702bac9131795ab18fc471e4679f599a6b0cd6dac244dd5df589b139bc2ff42ed717936aecf7592b42dc8c704ba77759939ac6bee08d759f8edf058a31e8e0f0ab5d8e60aa4d65139f823035dc726f1fd8e9f69)
(pk 8 35 0x9ea29e350ba4351bac8b762725639c0643464783c2cad638b6f2754d5f9ee1ba5d61879f8674f91ddf0aeda9a334f0fb1cf4079e5f0fc3cf48c518f7f2e9e8c904b6da913fb1c16931fb5d845bac69b1aeb02c1ea2030ce113dae5ae937d9157eba514761b3cd756079fae97974b70e1169b2e9ad84ee936df0ca2fea19df7b5fa9f638ca8df38fdc90fa344605c4935ac3344acb8a0b7bceb69f498f30d1ac7612f2c66b470e57e35516153ef79fc8eef907f646ad839857bf697dd68704d58e80b1ddaf34deb180c3e5b13dea8c7a6552335dc2a3f07c7ebeefb1c4eefc5f468f0d7acbf0fba04d630ee6231c80d3c3c4fba616f468d483a34730a82c6ab9bbf569)))))
(br 210
(pk 0 0 0x0)
(br 196
(pk 0 0 0x0)
(br 84
(pk 2 1 0x19241)
(br 172
(br 118
(pk 0 0 0x0)
(br 92
(br 111
(pk 8 33 0x42ae56aef96d7ec4ea7f89b6e5720cfe0fb6e3a9309f7526f4f6510b9bd523750d9edbb04cf13e1dcc109dce89ce37a8f59010f274f01a095a51f78bbb70b8dcf6cf49ba8cdc5378b7553f9234fb921f01a3546d350cad0b2eb49ef1bfc2d6374e41fff73a20e9ede74719e5add3d9b6bc3d678672ee195e6ccf9c974e775949b6e697bc17c65887d4498c0d75916e564ee2d489bab5885a3d2b909f1b9af48944cc3ee280c2ed7552e8d76ac19fd218e6aa919aef8d63afdbbd2e522831ea6bd8e4d11d498d31abe0bf93d105848bfd9ed30bd582e2baf98775a60ea8a6907360766c4844ea7f139468e0b7c35dab2ae4c478d2e97cba338f88e5fdb8035151aaaff590f3dd1bdf99)
(pk 8 35 0x650a01bd04d5279cd7a45c6ba1de6fa2323e099ba1d219fc3a9a854e8072a6283f1a911e7ba2e84f7fa54ab472415f15664f4bcab79060deba50a2104d7cad5a8e5aedbbac9b98a4121affa7969a443a12a7d633b86f62156a28d0921a0358e55ae9369b0bda30f75d771c7d8cd34bd2a4366c7a613fa34ad1f60d46c342a44c50e86749a1cf2392091d6c174d8ba8d191f07c89c0fb5a146bce737208773ce8d3fa1522fdccab748637434ba3a1dc82b64acd8d386be0fd8a4cf2c7571856304cf222dd23a1cd27f01848d2f3a781cdd17a0874f67a099e76c345ba8da656a34d2e35589efe2b9901b1cf23b8588e1b98641e1015cb5db4d6179990a82113d8d7341b694f35e870bc6e64374d91f1c69a300c8963c627ad9472e27bd0beac77cf))
(br 121
(pk 6 30 0xf8f4075444ec26b61badb75cba5b5f744ad60c5e851d23301a0e9d08d5358c889db761bed2e853730fba458430e51375f09308b82d9e0f4717c0b1e4ad8cf2cf3f1ac745fb1)
(br 94
(pk 3 5 0x82035d2ecd8ee5f)
(br 125
(pk 7 26 0x33a2138645884f2173bc3edab916ee88e6eb50ff08829b03178643e3a4bc383e44048561bf844e7e8cc834ba743a210f883b97535b319de8761019a19a69ecef4a8fdd5df0ce2f22cf2da917a53e321fa39e406d207679eb0139b3d5898771eef8fe8e76271f81f75047afe791fce45b87e3ba3bde4bb0441874f)
(pk 9 46 0x6b0fbbb884667b77d3a325d7a3f01bdea7c8e418f03ee97c82f791cc14f2e97d1214e4fb20858ba9fb439973771f07895f9f784c244d636f7148b486322107a0dd309338cc91030907d0cef325a66b2d8e4b9f6b3180906f7bbebf078de3e4191d7ef7f183c741f3a278ccd60337b4c8322c72f7bbebf17ca89e1607cf6ef537ffd83dec0f27da9fd50797df6b94280b6e9371bf87e428e83cfea7cc150dd5ef23b8cd7d12ebbc17dbc243a21d6b69aa8fba6bd26473d9fd98c05b6d4ba5e419362fc232bf77f0c1ec2ba4587222b5215048eb11053db708b5f0593c3c8e955d589f97405b77b3713d4f8ee6bdc93c85cbb363f7523bde327f05643cfd1f514284301aee617a08d786429e90945e41e9f7526355f0c87a3ebe7f7bd52fbc25d19278937fceafe681716c4567c2180cfd5c8d442171138ccf57da64ac286709ba1d7da6c389ba20f851fc748348816f4b9c08bc729a60f0c68f4096b2ef53d77c7da6f791c5f4f6905cea0fbd1b9630a915f304a33905d0ad3097bc0c8b05872411fa78be3a2f8feb))))))
(pk 8 26 0x38c5e395faa5621b699fd452a5b1648285308dfdb1a465fc1635d0a143fa5c33df8c328236f4585ed624f374d84abd8d91162d2950f8d37f0e1d05e377fcf02c322fcaa6bfa8d42690f90a4d5f3b89ef64ab141fe3192059ca0ee4b4cd36f0f8c8eef72fa09ee1f27905625e1c9629e333617c38d3411782d469bbf0fe9e514aa13c849e71dd47221bd7d63589e585a656ad9364f19214dd52f75887f3c098ca8c8b2d4ee7f21b2abef720afc3380d6305b1c2b2be9e20edc1f725efc4c75f99c3be54ff0a0fe13ca85edd))))))))))
(br 174
(br 157
(br 156
(pk 9 40 0xc2a70b4f66edb96dc4c5fee4badef50afdf241488f3371691af57c1fbc858bf9f0fea9e641814d6d34b118bf35760b66b095e6c7c94f37346e1b01598cc2ed32daecbeabc635aedc6aa2d5fb3eb34d2d92c13baf2c29c5cdc66b3cf017b4febfa172fad573b8d961bd523b115664b6f32cf38b2a417b521a44c164acad02ac66d41119fa0ef4e3d1721ada3365cd85ce6d88967e058045d6aa779adb1626edaa12d89b42ebe6e5395d56a11f85cb65fe326f3ee95d7cef3f5ae75ec1bad21a28cfc272eedcb55b0ce7b77cdccc150a4c95844f915e8566dad34d5d089d7f18262ffbd4e3958c397f02916bb2085b305d4ee75a3209fc435e734cfddf1eafaedef3bdae799b29c839e3d0b68cef2e6d73fb139132b495b8cc11c815b71c105d16797cbde5f20aef28f38b29c9b7a77cfcbeb1918759b572fb5cef3fbde7b5fac6ef9e4eaef9ecfe5f5fd1c815ef22cad7c9bb3d764105e858b11d88ef013da953ceef90d1f91360d632f918b7d4efe5209ed26bb26df8478b15ea43fe3328b5b750c8b2b482c5826f9379edc79f963d798944a46bb5fb16a971e5a0e5d716fe9962e799b8b40d0b69)
(br 121
(br 125
(pk 4 11 0x38df2f41362cfea7c3188a52bab1)
(br 145
(pk 8 29 0x7e933bbd59849e7ddf255f31195c573f2c793c63cdac59d50b5663187e1af9b5822425cf8cb364823433e75d7d5f3cdee33ac63dc319bf8c14f93dcb17cf750d9398a93ab763dd96e48cd7d0b5bf8d43ea59aecfa1ad3b085db423b2af9a4de8f69c3daa18c211b2ce9d965a036f6aa0c59969df18c0d6dc11f4f6a43355229487ebbd30b4c94a539285c46936bb2ce266ef8a716358cda66492b69addd5d619d847e7b7ddd)
(pk 9 33 0x1286b350cda777067967a5a108de6a2d5dfcdb62efb5431ae10f6f2353f9730d4cd9895c45af77c9045cf2ec40d9dd7cdcbb193ddef08c5cf9a13dde7265df1b2cca7e7bf11e54375e87e3753d994f9af7b8e5a6f34aab9c5ec2bddec425197aba5cc6e7f06dad7c05c88cd4e71b59c4dda6b33517cf25b1a089e8f72d66b1198d6be09b28f7dc3387f83308c6bb49ad75c0e7e637a0d938b425072e6938f76afe8f41aeff192863226b5197c67ebb9858193f6f388ff2ce3ee5d7b8acdda66b9e6ebd93c98cb37a7c5d2b9ba3b5ce1bd9976c4babf543702dac49ea8672ee350ac1405cfc2cb433b3fb38a9c1738d38fc83d4f318cbe5aba9ec726f22caa31bdeb19fc564de82ca19d4e1f82bdc25425a1c57cfea10dcfcb4e3ea09a9cab7732e74a8307e0a59f1cb0f07ccffd4bf7617c2ef32d11be542717f49aec648a3da9d94bee3ba0892a2d3bc6ed7046abd997071ec671e527197b833f51064cc90578ad7c18cb49da5573bf7335d16320c726cb7241b1709058423749fb9543199997b5978c05bd9c449fdf8e9c1153b2a9f6158de6172088a5fbaf4a40886e0abb293595da78b)))
(br 171
(br 133
(pk 4 12 0xcdd2f8fc729b77cb6b349bdee269cd)
(br 123
(pk 7 22 0x3cf18de09c45e59e8633f53ef7b88e26f42d7b71eb9c69398adb1cbc1022f7be6bad95ca4159ac112da55a675fa86360adaf2b9135cc4b7cf51af198a42b10a5173cfbec09dc6fbba3495c2b108b59f71bef6af996715f321f95d62fe1ea84bfc6b33495c0aebf7)
(pk 9 43 0xeb0ef0eda2d51b2df390632609d790495a0eb57a44d62b186720e1636d27148fdd6b5ea509c8b7a656864144125e7dd6dd2e82b872310f96413af1911a6d2a838fd269414c3bfbbef7acc7b7e5d759a26eebd821c8b195f50c33a695f06dac4e569822f918d5620b3af32483e586a959130e672d312fa90f6320dd029c77e2ec3a85ec7b7569b8daeb310a850767d3494fcbafe937bddf110ea7f42b18f4c99262b6d434a84636b17b89584c0a9b226871caa482458135f96b070ce5aca92b3247241cf7a85b1b0d5bd93b138e48ec3133aa567e1c1dfaed16f6ee846d320b2722c664c7af63d0655e85a60565baf19c6508fc8b71bdef871888264657f794f8aebe7bbd4dac60b7f6938c5b0ee75ee37a568bf962fd8a68670466c5b39ba4126dfda65af538f0604e898b6eb523d9302bbe2baedfbdeb192bf93ac35c3848842b7c92b6d916a1aa5b49be364ebf7a9a2d209fd637b95c34af9f9af058c61eb2d6a0b1ebd8fd99dd47358d83a15f9fc6b87bb1e6f735e32bf6984543756d0d92a6a6c7e7f87e2028275dfb)))
(br 176
(pk 8 25 0x2085b58b5a69b1ec16f56a36bd01915d9d4271ade6a977f296acaefe7cca3369a6d263f67dc4b6461bbfa9c33666d1699a2bdea748bbfd61975c594e19375dcf1bdb52c754b02cdc72e1af7b3e33195dbbe8d3692deae97f8cba613f2e6cefc3d95d847b6b798e77576e3389ac058572b9d9f20d9446410baeafe9c59e2f4c4b09ce39e5d7f29cfc335deb12f6c39c650ae8c8e76a4c1b5f6cc7b7e5f9367ebaa1059685fe23058c849bc5c1fb7d3ef7896375a9e632cfb080a6f6afdc6cabb59af816059f92d5feafeb084c4dffb7cca13908fde469f4a7bf05ecc4b2ef5f9c174c6d62e76a34eafe1f7be2367ccfd9e9b483f9b0888ac5bdea1658dcbe0c6e20b0888adb82746b16cb191bae97fcc83fb)
(br 117
(pk 4 7 0x18b16babcac584d27f)
(br 113
(pk 4 9 0xd6d30171eb9e8adba87259af8b)
(pk 9 42 0x38cc188fcc5a7c997bdc42e96e32eaf72c32ad75a5d573d8f97a3db506d9623ea75568362232cff0a4d7c32cfdb5a5851ae2eb4f60b71aee571708cb5ba1304b8c94fd2b5f7762e9fa8d7b941a4dcaebe1f85df9d56afe5d92b19a4df6eb5c5773d9f3746eca7d0c9f3f1c585d7a02db8d92b8ad4f6cfb2b8c664b62e445f119fdc6f7b89c67714826f95dd88738a62bfafb62c72f795ab3257158c0427cfd0bcd0dcf78ef98320f8c631f5e9043de35b3152a56bad699c1ba19c5ed660b81296d0fd282fd46bdc708d6899b8260de0e4a9550cc9598cc718fcdc5a4137916b165826c1928d6f6eada5214fd84e71cd851b4f1e51a4f9297dbf9df1bc6813daa4d7c349fc7d50d94fc454aa4d6ae29b3d19beefccb0b1a66894670e118df3c79f1c5aec931b9ef2f8e78c0566b1b8ad4b67b0f2d2222f8b95a09aecbb8dd76b53d99046c40b9bdf8525f33027fb469e78b1a668f728beff43ae7512613992f4898fef6ca2d4d04d6a875dd3e02937e30584eb92d1a4a719fd2b611f5756a57549f2a1e21cc89c413aebb8b029ae5cc82bb2fddc7150904d79282f5c256aa949ae96a1d34eb9e9bf7)))))))
(br 156
(br 171
(pk 8 26 0x1452cbef4c577d85d63ead436ab7cb6c15d0775853557b4dbae4885896fe3d28aac7a1e3bf1aa563cb5d5fd3f9751ac29b362bfc79a2be37835b57305f572ddd7ce79758af37e61457309f1c16121a4a2d5f371bc694ba105a97c42d931076d79dd1baecf23495d7c5fe21e4acab7f07c89d46f725521685adadf365cee9de2fd58f42c91bb12eb9752b0adf34df117316d8974bfd67901a6f2e60b559bd1079a64c270d3f9dae5681a798ad418ee6f9c6aced56c26b09f4daf84e5dcf8fa7176dc94d392b98b9f18ba138594537767e23)
(br 143
(pk 8 24 0x5f2b9bd66d703436d31bb48665d4b6ba6d128c98be516f6d710de112c08071626d126da40d1baee350add2698128d99af498df8427e9ca2da23749bc2d939688404662069af714831f4fd6d0b9a3a277fd04def08b16e266bc057324e2ff7ce6f30afb5c6b0b508b985356abacb516d379262e0b5dd28b9a6a9cde573d62c946abb8567e8b40ca72512e98d42e0374883da1b7505f1653b68d6ae3f9b8be9b2d71ba406d226da5bc3fc21e8dd2d743d567f5c8b4df45ae0bf3)
(br 115
(br 167
(pk 8 33 0x7131e751366ce67590f3f1b80ac6754d35b2cb669209fc5e09c3c3995cfd7c458773f434576d75e94188bcce21ac906cd2023f1bedc410132ce6e26cceb1a5662df2ca570138d8fda563268135a2607a3735a0bd4a0fe5833d8afb71790d5f04c8b17c3b2b40ab19ce183c6564e4014763eba9730d8e6549b9058bb1269357cf9e3a1135d2dab9358df7f9e95a051dc8213f4e3d00d39180eebfd446ca7ecb3d3a8ba53e47a0f39dd67f5ccebcd20995cef5f17814b60ed06cce0ba517fa8977f95ab1841afd88e35fa10af45c6822fd3e71bae50945cd67ea680927c363eb33878bf42bb99040a3fcdb7f96cfcb14ac3f12a565f2b9ebe5f39825b3bdc603960f50e2c7a1b3ceb1808fc8c23a72b7)
(pk 8 34 0x30b4a0e7a9a02c08177488abe0b089c0a0cf91b5dcc038302dad62b180c1e4dbd7ce9ae909f05afa0319c333f008066867114d60b1fab8739a3c455cb6d85d2da1b012b4c1256098e48b17ac416b19ce16a2ef4fd5cba57d1143f6e07d16164ebe845d5220305ad8d6110cde80796db690f4ffa3e6f28d37711ae605ca2f5f38bfd9ec9cd2228a5770584405d2b99b8b9afe88c05463f7ceb91b8b4d62e734060ba77982e3de10adfa5b5226b79b79978b1bfe88dd7f57d4dd3))
(pk 7 23 0x3dbf88deae7aebb4d82c5adad253f1bac2353dc846cf39a4542ab28e2c5cefccae35da9dd2233fa45e6d737b160b348f0d38668c5df808d2ef588faa94a8bdb494539669a0e6e02eb9be70a6d22bb16badc69aab0f5f29c590d88ae941dc40d1cd9e034a87fc26e4ab3488b4c33405c61fb64b))))
(br 155
(br 171
(br 116
(pk 5 17 0x558d8ae7e23190277f54b6c7d67d625d6b11dcd027bb01bdcbbc693)
(br 137
(pk 8 32 0x6dd6b815ee793bc16476f7ac6cb3acd9045923b09018840baeb1b2dd69820b3bc8b2b8363bc213991dae765a0eeda996ba4675bb28b496cbaa1bd28a562ad6a5a6e750ef960f756177d457cf2559baec0a9b2d95c8b3abd846f4efe2712bb6b20b164d27a7158f5d7383f6cb6037f2c596572d8bcf203799e9c66ea4e2d607c1cf9c85739ac1611969edd69de12ba45cd08c0895faa0dc5e66b3a84cd1c57c24f64bae4ad520558cba5e0b0457552053af30563253d84b069b96795d8bed27515c7bd75a5d372d86ed734a6bbc8b38bf936573bfbe65814e2f15dbad59f86bba8d14ebd623f3f8626a9663599de3922ddf751787f5618d35765b87)
(pk 8 36 0x6718c6a2558bc6e1dd457317a0d623965a8dbfcdef706d5e795980dd3c6be0e72bdbfd841619dd4c93cbd58c5e5b1cac445ba5d9b2c5fce336c63515d1201a6c8c2f8ef56a35882d37c441aae4c9b41cfc1731595ee9091cdd4b063cf838eeae60b498e536f7b8a0cd218d5c25a0c33ab0c70e0c6db5d0501e7e55ab23951afba9a4461af1f360b26c0d964d897b95a7f21ee968a20ade8480eecd06302fdde8ad5630357302856120b676b165d5b8a4c7e5767c969b43a6dd896695dbdd260b4d4396c46d6513a61c36e23d37f3)))
(br 121
(pk 7 19 0x2eae6373bc830bc3d95d3f6dab31647936fde9dc5265d1d0b5d4b989129dee37665b2877cc1dc59d56637173a7c23cf08c629c1ecab9a1fdc7912779846301b2c79f90773b3df5c1ee3538d9b64c7bf3049683cf2b188aa76579a845aa1b0876ebd)
(pk 9 32 0x3d5cd349b57751f8b477114d774132d9771d7143a4cbbb61b8d6b696693ef5cba1d235f650c6bb62d9ea709041fb82dafd2b5656d883834660b24e7eb16171236fdcfa56456e33e139cc2218be91f4260e228dd731af07033a4597b80e69ae3635c111b82c2b198d22feea91f92c734d11573717a5a9e9fa0b118fa1b6bb2b5a4c79cd86c2e7ea8b5d347e9371431831fd9efc49b127be2c16cb2088cb4127f1d017e962c210d81da88a1fe51c340cbe0d1f3cd97de0ddccac57b94ee96f090b5ee03db0b5956aeaf91cac596b9d9f7193b0d95c0613806665a8e85a6e194db2df25f018dd7d1f5ee12d660dd2cf62cb6dbbc1538feae2bcd0b4fa289f2a59b6f6e8f0d66e1cd2cbb9917fbe2fbfbaa1cf91b92d34fef7826930e81119a5943718d76c5b3d4e12ef004ae4a0b19aecfef43cd209bb897ee7baec247eca7e82c374e5d3706c0cb35d658dd761bfb0732fba42576697153a582c7d01bddac13265ddef8b2e8e9b784f709d7a1)))
(br 181
(pk 6 30 0x11a9b3f35baa54d599decf9e416eb18c0617658dd7e2f946ab8d3613fd9438b09439a59e7ad301617b973)
(br 186
(pk 7 27 0x21d7e6e1d474e215085bc456e0565f542d0b2aae653b58a74a9b558380bae74f34412f9b8a9bacbc58a705dfaad425f77d56342f3346178b4d6d8e63ebbe4acbedb82b0bae63205f18fdbbb8a4d5478159afaa9a9b62d4e370f468c7f6913d6784bdcd2c2d3)
(br 165
(pk 9 33 0x5c18c0c62e02e2de679616bab078892ccb694697d35367d97329ee827fb5d808be963346bbef7b3c1e0fbafe0fe2dba1c57c5cd974673ec149bdb05f682c5717304e0b1fd67ae44ce62b6ec192d8b1ebf9a05c473416f9c732fd090726c461645e6a4d0e45b6db54477124de11745e8d5f53bc857b5d5f485ddb42175f82d4e8d654395cf65cdb69b4d7a7151a09aec318cd7711a318cd775133fd26b5d259dfb9019b2345c330b05c5f25c6aade8668d1225c213e2e52626a7715e62675117fa0d9e53bd56418c276cd40d9b52e85340a0b2b9ed93a897334a6c15956050b857b4b9848e6024a2f3fae9a51a4b64e9b8bf73ac5cc108cb4bf92541c7e835f3e5922e793afc722e6dad67ccd0584816e9ef42e2bb2edc4ef50c8b4d24dec688c1f561ee22d5a8c2416eb50db6b11e051fd466c963f9f8d6a3f67936da5b4ab4dc387f93a68c63d43815eebb86c427f1f44ad0ff283907693e63416ab1efec469be65108cef51db253586c162f22d0e2fda43f10744d6f3034af1e2fc38947e160fdb0fe86e8d67bd6349eed05f7b74b984b2777dc4d61e964dfd80b5613d5)
(br 178
(pk 0 0 0x0)
(br 185
(pk 0 0 0x0)
(br 192
(pk 4 11 0xcf1f363751a59472d8b5085c16ab)
(br 116
(pk 6 23 0xb5d294163a5285b96e5996ca32cff24ba6a259fbac86826b377df2b54a6b5daf87ea7715da36eff616dfa4db62ec6e3510fd8de5ae27b1935a4dc6cf92eaa44f405e669)
(br 163
(br 171
(pk 7 21 0xbe6b7cef95f9fe1d9632e4a0e0b5d4d883f481774a336b9816421be8c6975f2bb9a0df4463029b8de21fa4eb443622acc35050ad365a74f25262105819d46ec1d342712af997d258828e42f873f8a9ba2b174fe0e55c9aec270dfe5c62fcd8c9ac429a230ff3)
(pk 9 26 0x7ce83bd79f95eb319896deeb063370ac5f1762c4226eeb160b92dc9a2174d6b9d138c4b36b309d1abb5f06eaea76e619c8d1082f4894591bbc87e1bcfde42b1637772427c5fee26f3717cbde41a20fcb988afd58a375f24b078dd9f7ce6fe92e6bb7bdc72c25469bc31f48db56ba7f7146ab8b99e40ada4b5584595767e659d91a792ee591b442c9b55b2dc67f2e618c9397cfa4d9361f74ea2d25af9d4141d974bf4f974bf620f8d5d92de6b12f1ddff47f4f38be299ddf7bc2b34ef78f0b4e65dca32c5863715d85f1e4bdef4db165b774a15cea13dd5588c7b39a6d9f1962d76e39629ee8b42cd471379374f44a2b9b8a5f06f2da283a9d9f4d84f7e12ff6e9c77e2f9b190c6ab0725a4588df25df3197915c65c6f9cb3addbde55f7cbbe4e5dd37c40d4b4dccef3d88c27114423bbad52f9749735d8635f02775a9e8cbabf2760517f9063eaedd61b6591db275188a56e2e8f7563982c2e3f676aeda237cb29769c0a9b658fa1b6b870e6262cb42e629d3723c9d9295958ee86346cd))
(pk 5 16 0x5bd4ae15a6d0710b4d9f48aad34ff44175577))))))))))))
(br 156
(br 182
(br 98
(br 115
(pk 9 37 0x1be9cb6228e4338d5d32ecf5a9e9ad846ff3079f8df1acb2086d9f1acea656c54e9ac362d37d3b090596307cd9f8525eee53ed0dab9cd751fac605659447b065b35e50ca228f5cccccbb70db369c666b1e73f0d918b611cb883a2043152e13f3863d01158dec3549729c8cc90f65b6ecfb0c66d217a51b46ff318334045ab997324028d8519883e5a44fe85014daa0acd24a7f20de81c9a16e031e75c253f981dd731f2a65cb6d26a09a46faa459d71cea073a9bd92159552986055c3f87d135be70d973098e1079fd32ee71f5e6b94e80d03955133d01650bb8d4ecf84e0ac8df3a122d227a2113b4b680d2328cfe053cecac868ef62b1944b9a696db72c1b0fc328edca7cf1542fe67232d8e2ddd668b3cd26dd5c41d8ccb2ba1ab153b0f3e6388cfc911f8c97a946d0d8af4489c461181acb79cb9168af34fc69db8af86548e694a32dd8fa8a34e03b86a746b1e5cc4b7254bd01974b)
(pk 9 30 0x9d12c3cf71a3f91aee3350d86bb3f3d50c6a9adae9378e405f294c3258fe2591a9e35d2d20fd2c4b6911c77231cd77753dbbc34a6d3cb8898ef91c6826bb6b90586a192d88a73f24da6fc5cc6b8cd2a1ab8e33fa75b4f52cae61ddd50f42369e36538cfc8244d86a1935fc97bf36a503994958d17b3ea18cdb55496140fca07d16561b4b80eaa235fbd329fa86c35cc3f11e59d5527f50caecb1c7aa6aa54361ba4ae3eb2cde4ad73d8bd7e7ad2ab849ae345877db895b71aa5425d4cfc28bcae4e8f07d0c4bc302478f5a586fe11999449dcfae62173f7725cd3849a7f4583f693f88d87944de3039e2e77991370d1f5724a6be515d3ad73784fb1da58f5893ab9aa8b9df9deda03b6ec2458084e258693f2317be5b73f9447e7f50db4777a572504eb1e3813e3047b4f844245e3bd1752382e4ecd68adc7d6b8b2bb8bcf52ef604a5e7afc786db5b76191))
(br 90
(pk 9 31 0x3a9344b1ac582667a35d68c824dbf3daa9265dcb882ae79c0617559111a7ef478173f11d2db43697556915fe4ca705623b8e43f3482767a743f4b4b9e82d547056203f11462416852e67a4137bfeb8b8d7ecf3cc0fd60ff3d160f379a58212aa92cb98ee117554b49e9272203a751a9b8ec2655aa68452639019edd632b492f68c7eb37c9416113d8bd1b8b1ad1ebf32e11c72e5b67c5aa182625893d17b2e791a88fc9d4a2e72e122cae566d737c5cf08d42aa53f2e66ff9eec331ff584af768e49733f6137a55b614331711b9472aa2c8eee3932aa5c3f4a93038f7e5e62e66f5149bcd7effa3b82dc63da3be43d047b2f018f597883c07cf0459e46288f09ccfc5d58414b3af24de2081cea4611e510a4606653913504898e6e935b6ae7198080ea375b29927b0e52f16ab31603df8232fe30e40617ae63371a8a14963625aa84e3d30e9f55fc9d1406ab53e3fa09ca2963928dab8c254660b295fe3c1e86962652f015f89595c78aecb8e0512ae709c0b51a1a459f85cc978eca0e65c8df2b60ae974f8bdd)
(br 171
(pk 7 27 0x259fc94076d2d8eebb304df54b08270f620dd8823d2a7e5cd635a982a917d5882def9003a095df2bb7f6d69078b552bb1dd8413aaf886e8b00755b8f9b92465582f3f30b4bf8b48ba30ae6e67dff1d1d3522eb3d5d)
(br 102
(pk 5 14 0x4fb69c3fab1a68d2265616348764d0380944d43f7f28b7d0a9347)
(br 202
(pk 5 19 0x3c6e834e7f2d8bcf3ac79ebf0465cdae1e824b6946a38d2739e883742ebb916a3)
(br 82
(pk 9 35 0x834e0705897d22292a8862f10b8b22581e744bdab31b80ecafeb53142b255cb5db4b66b3dacf0cc3345e044de347f75121defc234fd45432e69a9d67a5813f1afc7846e52db69de2c86d3a963712c2701ccce3678284687f98ff3a1209f174bf90f3e34b186a3e6fe2f12c79e71a41615f9a817468f9133c3d4f2e0ddfc5919b2b924137c695705a342716678fc5cc7d587e1ceb9a2c1ba59df3f05b0a471c6101d56c587cb9e6899286a9ab30d9fc5e1f863316b3eca33d8e7e7f06f88ee67f196c3f1e960b37c8c02f8f983d2e7ec2f95984bf3371fd058e25ca915593634cad730bd46caa709f37c82bf63a341608e9e69737cfce4dda274fcb6666799f35f2e34614ca4d97392a2a74b209bec7023f87803b488ab93fb282748a345f9f978463fd76dc7d1af6f99c50d08dcada03f9be5c5452294a731da70996ad6393)
(pk 8 31 0xe2a15845adb9ed8af9410ac662081165ae5da304eca759fe4cb98f78818a718bc7253d71a8df2b16bbac994f740d94b992c0ad234bce1e269369c66cfae5ae064b09612b4b10b84fc80eca2ff2e79e1c1349187b07b4b3c419705aac9bd6ec2bfab317fd689d8b5dde69d713a279df3872a73823268c4175a143c0a7aba1d8198b09c076f916719dc3b986ff034b72e616e3c86ac4566ac226fa5e8cf6bb4fa6e097ea7ffe85bf1858c0d1668d75d64a2717b13eadc7758b8cf3b73329c116f8984bffbc4e261d916053f28bcc82054d428e48be487730b)))))))
(br 186
(br 172
(br 56
(pk 7 33 0xca9ac2b317bab0d2e6bdc6db8df748b7131c8725208b90dbde7389877361b2b4cb6308b160b07fbcd2eb2e882deebcb3ac3c271347b17ae589b83932526eadbb15961b84ec34bb163fd5ab8dd65734e383dd24354f9fcf4162977d9e692b479fdec2a73c9deb132f1d631c904fd23)
(pk 9 26 0x4ac8c1d8e4eb5f1d794d26598f948ca31e65b7eff41e2f91ad8dcc5e79948d231bfbc374585ecb6396d0a37613d410dfe8cbc283498e5357cd6797bc86b3d62b1998b1d5c291a4dfe9aed6cac2395f62cd7c73315984e0244d6091721998e59977f43077fb44f382d3ca263eff49f4e0c14fdfe9757cf209cf3ac6f79160b917c8c111774a337f1328e12e9494672613ae79fe9f4d0d88adb016d22db71c96ee8a4a2717afd8562be65c71071e4f63eb81f45227f59b5cc2f634a90ec5de8a69739ee32ee7220d279f63b53ec2411bd723eb3d748b1cacda624372b6db4cb8f4e5d0f09c2ecd67de7639048e6d373daf4d2965b16ca8d08f091b4460876569e49bb126fbeb1bde5732cdf7eeb0a4a7e8a08dc106837536394988cf3b2cbb35957c370b28c162977dd657c70a4831072e53f7729e4dd67967996a72329c478e0fd71aec2835dcdc1e13bd1bc4e9bde946eb2bacfe9abecf11a9da4b7))
(br 169
(pk 8 26 0x5388ae34e852249596930f2d5119b0c51bae2a11bbac15b7dd3d916931ce20c49ea85c58e79a71bc8da42d29eeed1ec6ec304c24086fb498a15b0b8a21659bc9e1202235684e84e33256b9058e215fd65a85a40424df6d1bb0fe416ebab33da765aad85c4e2479e0f16acefc2114e52c218995a6f7c8a741cdce92694056634808d577dabf618885a349e998139494f857e34d9b0f299f0a1fd143758ec2197dd212b94e8120a4c41ed17c8ccb9663965c5667c8f243c2c31af69259a5d91)
(pk 9 41 0x2fc733d509fdc6e2a95198a41046265d7d1becf0fe98ea3516582c399fb3522da831feee665bcb8937b78533dec4f4d9bd9ee2efa5c868e096d527b23618a40aee172140bba1b3bc7d67de6ab7535afa7f74a6849ed9e399a8465d0984f843168c1db8e612bb991db1593e05c46bf8cda0b6f50cae75cf5dc8dc223769a9fdd6ab48b3e6bca1de03345a7e84a0e1700b7e2c33c4c2b163c0209c5a35774eba5440d378ac59024be2b7120d770d85c56ec760682d46cacf16544de356db92eae52885359a5e64ac398c2b724735c9fd867e8b2838a45aca13f1662e9d364192fc653d0b0cba4bd3919c6d65f317c4d23176928b27f0f659a0b2290a0588dd4bec35187a3485a7149fe688a1726ed34d984638ca439a3a70e6825f278d25f1e6393f2cc588efdd6ab489971a14e126afddf55a5c2b1fbf22d7a29ca40934529b752f9ed1933e5267e9a4be17059fc52a27a4f75aad9e779bd0a3741c031adac3ae0a5b4d2bb80c9a893d1a5f758dd56c27b67aea7416e29ea6c6a64fc2998de8519b5c84d729f68b58427)))
(br 190
(br 161
(pk 8 32 0xfc3d229b966587be4fe9a9149d9e3ce7b74e49aefe8bb1f442e71af27e87e0f47a7713cf2b33d1a0d0235cf920369fa4943d5ccbcba233fa9dd6cf0217367a39b9c766538b24af96baaed1c65d41cb65539fc79230f6781a7eb5c6e4759b786e6dcf4cbe365064ed03344bd4e337173089f87f7f743f1e7f33d1ca907f1c8b8975c636ba021b16aeeaa4aef88af79e8bc3f923f3c905c48e7278de66f10b68d4d7d10dfacbbd98d788335c6ca1138e8e75dd3a797123884fe7a2c88d674e71dd821a76d1c8bbf21102228bd42ef995dee33c9f28b2b97645d5ef23aecba7e3d4a5388afe5dd984a826e01aad70f8d4f)
(br 165
(pk 8 26 0x9f2cfd6dc36211ed59ec45468f45c95d233598a7ba04f23dda695cb0d8b36a389e14889c5e2bfa5d7a4a3d7eaa85cf2d862c8d995e4114729c8d8e5dab5d9960a279efce209e92ed5f5ac290d7d785c9df974856da06b0b0dc51ed5f31060f8d7f0123993392e2c42c3086ba02715740212f422e23f0f61aaa794e5119c0aa184361b1eec4f5cc5cd8b32a38eef3711c88c8b639a5439662c1cdd4f09da2e613f3cd)
(pk 9 30 0x1f220dfbbe394f32e85ef71638df765dd580393debad8e7b7900eba7e5d55978a127b1c0a7bbb8d06ca41dd963fba4638c880e8e0feebf878f48e7f6137a88a574dc2840f96c722c72f7aa41db8be482a7c0d511fbe708d1c839e8b7bebf1b9fdc90f6175b48cbb9d7449c7e038bd74241fd49ea25a5d6906dbcebb4cbc70796d76e2216b09e2b1ab098209a8c8b50b1d7edb224889e4aee8dcd2e2f43f7909cea39b8debd7d516d2bacfa93f937393450c4ce491aecc529dbd7f4d7b2b03467f24521124fd10d9d4e486b6c1c0d88b6908773cddc7731a8663fabfacac3621037e709f2b22e70859ecaccc076b748ddb45224f813f95935e6f0345c5481d7466aa0db92e28feb298a8399e66a2c217cb06620abdd4f1b97584ae10d9442171980949959f7f15cc5daf4eb4caee710aa976314799e9e65c585fea37461b165bbc975948f9265635e5feb9c27cf3f381e7eba2321ac7656a76e609fbe8f95fd658429fc919ae84f843656ac89393cd4bfa353b82483f176cd1bd3423f25772aeecba9f44020d598f46c1eba6a2bed06f0be730c5e4573)))
(br 198
(br 106
(pk 8 31 0x6f6d81a0d46c0d79d723342904413f0fecc940e4dc9c79a69a9a5c53f40d7cb6c9453ae01f2aec2e90d46a26d83e8bde6b6b9e5eb2b9d3d8bdc48e7f1f88c7303e89144ea0ef361b5debe88fcae229bbac525109c9a076526c68b935514d115a44da3c94b0334dbb3a7eacc46475fb0b0d95762146ae4d2eb55b6c742f06fa97c928e647a2e22304e3f17b8a374b655d9e6070bed0574b04ef9378aed26e348f0b76b707b59e44604e5e42e7ca3b70db8fdfe8be696d760fca7b0441fd1e5b827559a45e361b0b44740f691bfbc5dea5206c7b9b296ee4a69acd7afd56b541842de1e3519807d701f4603a6b925b9f88c79f6e7922de90a451b4b73fbdecae91ab5c455586cd6b3915cc5d2ba75e6e48cd7f4594076bb0a15c54d63b2d)
(pk 9 27 0xec373f02b886a2eb3486a329c2f4423f9ca3f206aec9175928dd8b1abcc5acf7131c916236f30c7e0ec27d0a22a45f3916f91cacc535ebc219597bc822363ae61e5735dd7ebaf9d9388c070e8fc0a4a9d169bef30ad853792753309d05734072867f2e916525e15f2b93f4de30d226a1d2514ae5c965328564b34fd4b12cb44bda2584e17f3486659ab9428485d9f22daeb19f8dcaca44de0ed8e2ff1a8a5b57305ecc1b972d27b5cd8e09d8b5592b08a43a2ff029bea1168566626faf6d04f9a827559ebc753a7c8967e7e8d4481a1e73f3daad9ef7be45fcd415cc5cc524b3dbe40ade234dfc92d12d9eda856163957e72217a237a692b2b64e6facdc57cebb35b08cd422d0bd1a3944614d5fbbc661592c97926bc910ec516be8ca25fe10c46f9d770fc0e5f9a9bec75ddb))
(br 175
(pk 0 0 0x0)
(br 202
(br 172
(br 180
(pk 8 28 0x13628c4a5c06dcaad8b759a60e8d67c364bf55520e04f963add1aab08b959e1bc2611e8beb93a0bb5e5d5482c27b46b144de10b94e414f55b1697bb89b5595ca5d67b731bb15652971595f67ce33adcf68d0a72b0d8b1b97dcda27211873cd36630e0e2f9862e22927e75ae35f545f1b20acd2ccaa341cbeeb04ea70432ec1f3e7e80ae57ebb6bb164ecd28d59a7461f251b85566292a42d667cc51d6e121ee7f922135e71ed95506d725ee44585094ee752d7e22b6c5e0902850db5d727f5dd5584578d13c845fab61acc0f573cbe5eccb209efacbb8b653aa387983aad9404bbf5b6ed723ba86d7e12b35cb0a145f7625b0d776562c36b30b7a3cf91)
(pk 8 27 0x7e9592d5e9a70a5c0d01b9f00d69a31af989aecb59b0b8a522b3ebdc91a85c9ec5cba9c364b2762f9094f85367e9272d4eb720e4fd75dc65b493d7774a6c8f7615cee79c4551948d6519486d2e7bb3098deab230e18e0a9d36793f4938a446dfebb91cac9065b8241a3590c22824173d5d827c2059ec5878dc96cadd5aeaa41da467f5e5ccf9a93669b36bcaa30f092d2e0693b5dc367aaab91e987a8794a0d666913e2e73cd6ab0133e9cfd4eaaad4a78d8513d846b61ba17a39ec9d96d54aaf4bebb91))
(br 176
(pk 8 34 0x174246eab46a9c8f3ac35db16e905655118dc455dcf6896dadb88c079d62c15e79570caa1be912d2f9954b225813cc2bd72a5be107544f71aadb6eba4df67d6a4765619973c4a04362c80ed79101fd233d9e46e2f67bada48e41879049ee3f35589722110e6df25106d723b4dd12e810e48e0e4ae9f238b12b6baeec7492e6c8b5d80d3cb84ead48de09be7b2b9049e07baaa398bd763dab9725164419b91c09f976900f9eb131313cf5caa04feca09d2384cf25d99237200d12513746eb09470c6ea734ed93a5392d6ae32765737cea9d97ba4b9798484596bae43ca7259b9873e229e66fb0e7807aa25a39b69d4a4ed99567fbb85)
(br 180
(pk 9 32 0xf108f1fca4948ed6317b5c1eba9e228f2f6db55c6278a5df1091d84083ead9eeb38c1393c5fea6e09f07aa71c8dd85b665dc315247718f77c5bb3c6ef33cbacf50769359f2dad7798b5d65c4785024a3838b5b50bb64f1bbc116543208859f5c8d2fec2ab5faccd6f34bd390a031a36a747f2dba8d275772e2c89478dd9e75ab53ae4fd57004f563252e84edb36eb2ea7aac825f5fb0d1a57ca1762cdb0794fabe798a5b6d2085f1e138fe5f37078dea8ae9109f57ab6d436dcf97f25660b921bbbd9e48a0bd29f0b53f28ca3c1fe8c89b5e15845b644aee4b0c5e29bb274aeda2d6567e9c17fad50b8bcebcc153b6e7e8ef4f653ff58eb4f1687907166d75a9c0a6b29e6d95a448cda5c09cc11e6482b0b89f3a96e3fd089f8c9b58f6e39ca936bbc2dd5d965196937c4ce37509c57e8a6d7e952febe7ce194617ca65be4f31febce609fd8304ee3650da794f8ee64e2c6d0beffa71590d9052bba1ec8aeb167f1b85d36a72b9365a5dc4e0fea5d4da264d8f43e74fe3753b5c133490b76d79745bc98d4b)
(pk 7 26 0xd62d79b6a74d28d0969179b5fe40711b6aeef4469d618b52ff40394c4df08d8a2101a24fea10f758231b75ed691b5a6ecf9c234b684f54139f00e039e2aa5a757e8d6d01d1c3496954a6cccfb6d382d20c79c6da5948e838a4967eb3ebf67b0acc2d20e9c5392eeaa56a5d7b5cee96d59b0d548eeb5d827678dc070291db))))
(br 212
(pk 7 31 0xfc37fdd71b164ed2dac073146bc2173e134b5e78967a27c628136a751a37014d81baec4e158615cd06ab35f8ccbea03b16660eb3c8eead76155b172e1dd06663e8bc6e9d00e361f88896b5919891d8bfd938b9ed1fd30c8a0fae95cc747fc2628b234b0eb822ae72f9f0c2b99fa6b7a90daec367d729d7129251aec39f22b31688efccca24df)
(br 172
(pk 9 32 0x26f5cd7a31374427cef982cadd427d3d2c4b65ffa517fd9b821cc4da274b9b6165035d648b21af793c8f219366b7fd71320c2dc9e7e9b82eb24342ff9bba3727b3ef9c27cf610dd6a18bec4b1e362c4184cc344c224591d5664bdf9e0737199b275c98a356b9ae6c4528dff4fd3705d648e435ef1e30cd80f3b9cdd1651149d9ec9391def22db6441f2d13b5d361e5b9af56e4c6471a49ec2ab1bd89167735f10d3a54e376561296514890d1e6569b0109d704fd8cc9c5fe80721a9b53b0ac61d852c3cf7ce2ff0861dffeb5e58c5d4b17a340767cd245995a8ebafc1c1af3ec36de315d9490d82dfe2f4b5cd1731309f1363622b28ae67cd88a2f1e663532a76da023fba179e994276780ae5b474ebd619df80ec2650861eb94ebc17580ecf885447e09d8a26c780e478d33d846619d3ada936dc771edd12c7be5a4bf71878270863d5f75b3e039a4ea6ad78c17501f1635e62d599e6946b16292f993ce80ec3ae5167be5949dbac8e67c0e936b809456d567b25cbcbb1ac5b6c8e593609fcf3db163755bac656cf4192c661f74e6269e619133cd41efd359c87a518f23afc07656bec235faeb18e44fca3dcb1c1679b986708e27)
(pk 9 33 0xe81380ea7936510b089603eb8fa7eb683a1580e5380e0ec9556c58fa7f51486a35dc7e382514f13e6259262b01d1ca2f30751c140fc4aeaac27d4f4653389f7310db4fd02b3199741ba222b3b25748cfe471d109d21be79d0274e3d499a51a45884a23afe53d58fa7e9b70813e50f52e5c3d9d0228cde1897ae09c59ae9303a0c934ddc804ee3a2514b0db0c958fa97011ea8c36c4e6bf2724304e22f981556470254ecf5c8cc4197fd14a91db2723f562e748dda0380589d8b3cc56bf35e03ebb3b7ce0d0a26633a03a13ce91602baca10dc9114bfd7712f0c514b1bbac7e9767aea9c2ff1d5591d8b313e1a9f086cec1a3ebe73f5b57203c1c25a3faf0a251f923ceb2b0949a5b92f788a2f1f4fd7af650dae446a5ae81599be03b6807c3220fd1b4574ae262398435faeec23ebe73f40749b6b58d702ff9d036884f8433588acbe667c0e911f494bbb52cdf3698b01d2cd7123e94f36757f7ce099d691b449be4aab2a7165f2a7d78d3ef11e44a97bc8e0d3e7229f3b5d3691cf94408da45a7973cc963ab9350fc2f9ce798ac8b6760d1aff5e0aeee01efc05ba9b612d)))))))))
(br 172
(br 161
(br 186
(pk 9 33 0x1746f079f89b793d96c18ccd83d7c6fa7d8f445fadc389d945bcb7090cb62892093cb6164e8645b74aee41017db5e7961dd75afd56bec729fcf46d131c2c4597c169e2f1fa0b12098eae7de9d587b4a36225d6cda261d5c871bb5d3afb2778428eee7a748b6dce36bc82eac251d48248a5d092f2fc98b1cbe17bfbec62d56d18acf7a0212ec5bada02129dad5ae27c3a36688c26c793e897c24460b71e167f115b5d6d71ed591b2251c261e7a1f28230584ef2c6dd4b8879b6f588dc589bb2a6d2f9e2da08d7fd8a31c4d62e4827768b0736a7c868e755b28b750c16231f4e07cba54bebbb2c951cd861c16121be38173a8386fcf84b4d856b863eeee21725a6c741ccfc3a27a74b4d7761ed02d776d92736e8b0d3ac5118d8615f30ead1ac7a24ac9ecf4d26d3a1c63)
(br 202
(pk 9 28 0x24ff2c0f09aa8ee29a993f7f4423d56479beb2b6ff0d9fc1e23ab95484fe2ff64e9e17637357aaca210d944e7e7f7c959191975574421b5dde93d7df9c350dd861ef90b25e78cf352bc662c9dbfd771159593b6c347f4e54e0167236d67e97caa1b017db0c0c6ca57cb5f558e4fd5d8269c4c6d7841e4895666ab0837865501b77066d649d86b1ae5318ae044c69d83c495fe1b71326f2dd0c11ebb1a6dd385670aeeaa54dd2e8f71358c9e7af94684a9cdc1f9e0fd30d698d2e88d66c34bbb924465aec36dc66375d55863bbb3d7da22fa3be457390164ee2923a6a71acb8bb46b0c6ea711595b6330d6a325906b92bcf24b9dc3b86d36792b22ffbba470c6cabb5dd7d9f4497394e9475dd235fce0235e6219e59078c21b5db6b9c12cf933a0e2fbf4e3e910a6c7217ad8429e27aee444f094b2aba442229ad569d956fe758db292f4e539c6ababf63a8901f3d8467c17f257b081acad7d0e55c98c972daf839d7de8aff63d1cb2735e215f53b3eeee7c97973e525e9c35afb292e8954d4a96535be43356242daba0e1b208bd95f2a72782f13dd87)
(br 182
(pk 6 22 0x57973143618e8a8d4e0f6792daeb1320f0d11cd9c9394eb61abfabe9ad964c60b4d017f0dab0e2ee5859fa9a35df49b1abbfce35e1)
(pk 9 43 0x33c06f92be876799e46d790cdfe8b6a90ebbe370f655f097629d010c65f58d761253a780e0ec68dd1cfc90fac8872df8a0262b8e9e75f238dc3b1c83a875d1bd185f3531dfeb1c25ebcac9a935ef6bb3ecf1c17af3cb98ac6395d959639af076a3bfa23827f2552bbb12c4f3aec83ff4319af22c2188d633f6addd65c5076395fd51f75b8f25fe04fbd6a875d1f9058eaa5646a025ce913274d748cdb42181abeb2b16f743590d3a1220f93d51591aeff53cf9c9f4f97436125dcf539dc39107de56761a27f14f9d9ebfa06959016bc27b61a27b14770e9af193f9a99437ef53a1d1c7153dc97905dcf182123d6a1bf9f2c8202dcc07397753c8c2cc319a1cbb2e79d21bec72350f3cbb5d951a1e375f04fab2199dcd7aa8c95f7713c470ae7a9679cdcf92bbdd1fd1786327bd798a415fd115aebb6523818c7fc9bf38d0fef5f11fbadc167271c251a2eddcbfefa2f876a7c6620969e7aeb558ddef20a9c31b5cc76ff0eb29eaea8d4f773fe97fa34241673147be96e0576563a5dd16db98482c5febb5dc8f7d5595631a3522a76bbc8ee0fc9c640e7bbabae9058e4c79ecba230eeebfacac27c04d65d1d65b61a3595d9afc29b))))
(br 155
(br 175
(pk 6 23 0x31479fc0c4ec0dd05afa031e1763a7407238633bdb7e900f28c57af7acc5f09dae03c0eeac5663fac2977bea92f525f61c01cd88c7e39d394f7661ba52ea73d01cf)
(br 105
(pk 8 24 0x2f824a7eaeee6bb6cb977aa558e8d6e04bb97756163bcaef9d4ef7932aeff25c8c03611fa5cde1e378277c8df76f79440ea83c5cab5201c985faa5503614e926252e4bddd5977185bdf3d500e2e024fdfe00cbeca3731297ab27b1cae09d759e37d39b7188ee9b791ef01b28ce3e85ca907d567ddd841f26daa718b2e023c89f71ee3c760e2ec12778270ac42bfbafee4b82e24f79da32ef080ebac72b82b2ee034563c4b6b8d9bfd5e25eee74278f0b3a8913cbe451befeb08299cab4ecaf096ff2634bac60686d9623f7d5144735f5d4e8252eabbbdf45daf82c0895a4d9e2f7cad41e36976392cae09c7583615f1f90446eaf7a5c9653e3cab0e3c859fc6f05ba85db633616d090ad0e024bf704ecf049b9b6fa9b6395c9f5283)
(pk 8 21 0x2aac5ef0b83657974af44ba241bcf115947a9cab2ebb0130c2e61bfb2aec138e84fc36104e9753b2b35906f5c4f5d1785e13a5d4e15f065ae79968d720c7b674a8c27076e74b8f07e0309caeef863aa55039865d1eaa362a8fd75da1c936198775630ac96973bd8e9d7b80ebb6d616b80e2c0349a6cbd052e7f11aed4e559f9778b2ef5d9e572797406bbafa972ee4db612576b8c5b3651e64f8e6a76162c24367eb69af669d01d2e57639ded20d9c9ef9063f033b4e54eb1caefb616d9de0c61e460dddc32893c6ff9dc6397bcbbeeb107819576655cb87fabbb2ed761c158dd5eb07)))
(br 157
(br 151
(pk 8 23 0xff4cfd2781a49c9d8e622b8c830bae85d5b07e6e35a923e10feacc2aeb35d9ed8b6b3087fa79e5d1ab3e6ccf2dc88b683df40faf759adb7f84aed948ec227f0d8dc6b8522eb022b99e62dd9a05b0c98cf4f37b16ab75aecb6eaf769afb2e13c7e16ab2ccdd62f77bcbe9baa751b651ab98b160afddac1fd9bf8de7f4eafd499522436b11f562c27cd783185b3cfe2e1afacb808176b15bb6c1fc6d7e392bc1fa6fa3dc47d444e31b86d526f49a5c4fc5b3cfedb0175a9389ebf3fb6d93aeeef842ef9bd50de2fc8619d5fea8d958ebeba9948c6f3f190fc6ab119416b02b1baa1a85b6c06e985746ba61f436262db0c4c56e4ec8367bbe77eaa0ebbcf8e32320acc09174f5f418d5cb3cf5dcd69)
(br 125
(pk 3 5 0x18b559a46e9701)
(br 121
(pk 7 18 0x1744605632930b7c905aef77ab1329a66a4c6e6262ac42ed73588cfd2e33c6d3759047bf18d88a71bd8fd7d5985cf7105eb2c318e65c7b4e0bfd997761caa0d6aaeabfd468dcaf1fb5afabe05976c2beb284bd91)
(br 171
(pk 8 25 0x109d3775984395849eb2cd61cf7f4af5f1a8e5bc7b46bb638876b3c86b96bb23b8cc8f4ea4f877f025eb5e1090ef9db7d46a7e15cf46e391a95e2169ef8692bdac4262e7c13c56b367d95aec4f6b6925fbc692ee0acd5e8f77a3197f9f35858b12ff2eeb3e06a5d763fba6013bd1a8e57422476cfb7bde05b5b4c8c87718d697094f02c255909e161aafb92bb834ba7e51d88bf7605e99d7ec6fd6243158357593d2fada316f7bc15ddc5b57977edc6d71fb4d66bb9b0fd76444f11cd)
(pk 9 32 0x13cf7ea32936962c46eb3f9d2eb11ae8d737b495dd6e1a36ebf3da790f75d6cbd5df1bb58d2d780aeceb38dd4dc0466b51fb2827119fdeaf98b2a4bea7a5cf57e69952e7a8d64f81adfe5b2baec13bae4319bed7c8ec938e6228bfdc34ea835dbb9953448396b2f9fc4641e6888ba379f1bcf49ea767d8b9b0ea1deef4a6bed76ca7abebb8cd1a12c5a9c6f84166513c270fabe8d37e315742dd6d6359140bb4ad9d4166e4d3165c1f7aafa4787612fa27c175f4c55643bb081194d62e228b72e8c59f54884f2bebd05fbe4d16c62d4a1dac3e8acfe37714af0177d857c1b9fa3b5d8a74ba1dad87dc05e9c488abb3d77def034be57b8a033605ddc1b8905bedbc36e48646bb995ed2dfe228d39f7157f57d4eb582df6c202364db33513dd56674afb2ddf25cbecb77cfcc237222ccdebe94ebaeb873565643b5b3e0bd3)))))
(br 159
(br 145
(pk 8 34 0x177224b65a7ae47d0d8d64f7a75df45e2f92f5c2474bad5bf108de6a1aa445cbfeb41dd5d1ceb83a69474c35b781807362fa44fc48ab888838ebe3aabf4f6dcb62f69a6d346a318e925b2e47e49127e2c0918dee557abf62c069a9b48bad0891df257322faab1618df24708a6a6f1c2440cfd6561b113af8961266c9c3380796dfe553e8de8210dc55f5771085c5f056d619c2e41a558301bad961dda5d6f4822777b14cbbf16d7fa6c5952419ad96d335ba0ad7d3784b7fb6e48ddc4217359ecf406c5f7cd335b6a680ec56064ba767841d8375a11bbeacb3f42e0b979c374d7e391bfe574db819ef65ac6ef9e4061708e2c6f3d571069d9e658ac7b38c635fab)
(br 135
(pk 8 26 0x38e69beeaee372a8d975af77c7cadbde124f7a1df1c3dba64e34715ee71064fd70b94f5f77c63156fc4418cfc6b557ba869626bd1fddb3c3df56ed7d5f85d72e901877bbd60c6aa460ae9ceb8b0b62436f1b104458b104c89faed67b5f8bd340577668116a319f9745e465ae798bbb77dd7862ede8170df0d09057d62b81b8a02bfabeb5aee6f35006234ec6af70db5c23a9d3)
(br 171
(pk 7 24 0x1082b51d3358098ad755bac1eaeddc85bc83a47dc5f4b46810a6da6cb6f9155897eef7856f9c6b76159198bc8ecf6cb2635fb5cc5096f7492c4bf7559af3ede4f5d7565ac5566b6d74849273158ed709f7ce4b2f9f9a63182103371bd1c461b)
(br 165
(pk 6 28 0x1f63d7dc36db5178098abf25ba4c30d7e18ba6cdbdebb86323ae5df3d55aec4ed5ae49efb5fa6c1c1755ba69c6beb3a6347af7c7268d431918d661fbaac9dbec5ebbafb8b)
(pk 9 27 0x38d43f05b7208fc8e571ebb93af9f793d4ec5a0e17f7cf762848fe88c1b17a74836d718fd756b22228ba66ac4f1bbbc83977ab7ac7245759e107a60e95090b8cc429b0fc49b5ebebdf72dbb27ce9eb17791ab245ecbb9e5cd9936427a331e26d227a331e62b1c8e51ad907c5acc2577963a479d293209fa2dd38848ec5639277e5f5984aedac912f9ad752c5f5f5b4bbd58c6b9c170781b79b43d7bfbd7737178c191114069b278fd9e7bd1cf7e2f5c15e6d7e062bffe4018f55f130cec34033592636ff598fd7600eee2ff5c8fec58e3bb691d73e99f62f817bd072473d7d3bc0337753a442da9d097533c25ad07638bdae47191b99e31aed2283244f6cf1b8bcdcdef2db1c772baef58179159ba4666fab1bcb301e7ae7d3c3a20b8f44acccb04905f6a90882b7c8f13d0774a735316baae20c89736606bb13c6ab35d84ae47f7d2449135f785d5719a0e931e62a8c7d1f91cef638bd66bb077354f11afd7c0b8fd72e8269d22bebde3f10aec7d021a63d7f55223ba1580b1cc500774772388c319ed3f0c5fdf56ab948bde7303f0d3ad71cd8e77b3198ab3011e81e7cd)))))
(br 163
(pk 9 34 0xda552fe88d88cbe577bc3caa0aefdc6b9ee98ac592c318dbbe20d5b0cbed7f974e6156063664baae3f02dbc15816060dcd8f83874cdae73798ac3558c5378dd105b08b9ef1962e09e6c16a73bb1390e0b9554f0ea22ff9b1dc7f620f551770b97e8be737c1c98c1f4f938ba06f9c036f64e352f8fc1f548a53972933f40ad46c9f61059e58e4f2a48eed3aaa1c4f18c0e689a16268f3ad50dd111595eff1b81bc86aff40d3d8ad86b9c647ea2dfe4b314de0b006ab75b2b16a706ce5f3b78bf0e9a0b0458a7312305d2d1b5226a8baae725ba5df1cd0f4e3261eff8c43737d52c50e318b5ba3f5ce1b2ff0cc57ceeb17dbc0308858eadf563eaa8f6b2a93d8b75a687bde35bb06b26c215a0e795dc2bf498b1ab15843641937289b41d1ac5c31366a2b171fc13d575aac74539ab16da7ea886d863f37ba43d5610e077e476a2e90db0cfd2faacdf84c393944dd77b3)
(br 186
(pk 0 0 0x0)
(br 121
(pk 1 0 0xf7)
(br 91
(pk 5 15 0x64dcbfeebb4896d951acb379626b5d8d4fc9b745eaad31efef1a89)
(br 169
(pk 5 16 0xe744742b67cdeb1afad328d543b09a4054e373d)
(br 202
(pk 3 3 0x51f9baca39)
(br 171
(pk 5 15 0x271b2692d370e5f92eea68f74b0d11a5770c4b7bf68d6158347435231bb8da691)
(br 182
(pk 0 0 0x0)
(br 133
(pk 2 1 0x1d6c56b)
(br 206
(pk 6 19 0x1ec6ae5b50ee2bac13a9c360b30fdd7d62cd2b37490786dacc6c2115cae70db8a877582753aec16be8bcd307)
(pk 9 30 0x13342b2bc4ceefa4c9b98dee9d6d1d17478d96c4b2f05766c26d731020695f6785644fce9d7b976345c5f1b13cbd85b4757d41b163160d8f46c1c0bab9634b32fb93c776101ba7312fed33d74cdaccac27dd0f62c1ed62ebe81d177187a0e336d6134b5e6acce42f8b9bbaf0c0c6173296b748e239b5db3e2f014d13da5c63f05d7cfeebc377c3dc171595e122298a3fba2f4ebadaf86931aecc9d8f19afa93e32b1369bc342b663195ac258a258d9538b1af3eb52d8c5c2616bc18da45c0f1dbeacdd63701c33e9e89a2e06badee045099a1ef2a3d2c323164349a74455a8e602ebc323534bc0227c5c80baeeb0daf17097362431334172764c6d625dfd15acc41aeabdc513a9a7e4fbe8eb09a8d6372e9fab1a35f2c5b3c46a75d93ccfc330c04e3c6bd5c04318264c62e1b3e6b164d8d03e68ce2e279ab08120bc87860bafa9cba3cba139b7eb0fb853a876b1d1343f07bacffef469867246af8e6da3a0f9d04f91da1cd4b1ba2e0aeb52d47b6bad0ec58b8d66a3af735fd727d78ef41b5defd21a40d13c5dbfdc55f427cac9ab27724221afceb317ba4f9c2fc5fdf86549a86b741f4e3fa873ccd6d0b)))))))))))))))
(br 176
(br 157
(br 159
(br 178
(pk 8 28 0xc5832de754162c41c3743192c37d73bc6f9177cba20aedaef431d59c67aba3dab7bf3cf318a751b3dbde114da3138fbe3ce248b1bb0a79e61daec5feb92c2684ea4fc596aefa08bedf3ab0ad69c4f25b09d7904c17acf284cb4c1cac4c6cf4647f41bc375a4da19ba18c9392dc34f3d749aed54d7d6716bf59afa86def5fb08cd6612169c7cc66245bde0ac73c1a102d4ed557e195f0917c27d62fbd9048ee35b1aeecab7a105429dd38c11aea5efda7597de27abb23862626277f1674d38adcf6d78aa15b5d8552b3ab6d110d7574ca76bb6b497d698b466a73d6135856137469833aee792631cafd4e7a056f35906e977164357675efb6ef7b8cd831afe69a641cf87)
(br 182
(pk 8 19 0x4eeac42c7348e53423ad91a4437ed4d22d8e37a7759eaef9aeafd345a19db777cba7991aad0e5d9b7397fd655bad745a59b78bffa9773399864f2c6f23a59863eaee7986911910934a920c39e8dcd2c23fcbe206d5446573d43873696f4da7cea3ccfb4e77d3b209e88386911ee12fdd2dfe2d109ac25359f749a6d8777c8ebb48b8d59b21c3f6fb7f9bfc8d5634e78cbcfe23dcd5334628917)
(br 194
(pk 7 19 0x61e7baccf26d4897af1ce5f1239e8e322d0492cfcab069bccf5d6f9e6cf359b996b671aac632691fec75a9378dec15f8be5aef8f6acaba1238b78b1e918de2d9b4d679364d969163f11d3bee1c3e81596eb86ed612cf83ec3cd3a4adc87ba36fc6372baea854fb42d6d11da823098d7ef1ce2d67bd0dc08d71b6f69)
(pk 9 35 0x4ecdc7d6388fcc93b3e11829369c835a80bad56169c66baff53cef7b3f0e21fcc460fcdd7c56f8416906ab1c904dc449a6b6f9d6664d119d4b6e8839e2788d7ef7a55c48b37c236bb8cae2d0ac7e6e6f5ef79e70348b5f20b3de8bebd0564c4c174be7babe95c0abb2795242eb1bb16323f4e84b5c9b305738ddd67bb408c56d2d753ba5d7df08c8a2f82b5debb7177d426acdadf29ecc1bba575b555a70cba83f33ad7422aa1b5db164f1b88a9d19b5c43f63d559be3fb9f2ac9bf36d23aed4e18daebe8565591b1662f0ddf2fa298849c43cc6da0526c6c132ff4df5dba7a898c98acc29c7e32b32faefa9775637198887cd8b02fd824cf090e0461d051a2d904af7487693cc266c413484bcf1602baaae9c0ad8b691cd3ceaab7a13b0520844d7ac63922c665b2630927df4c5b2eccb44f3cee8ddd65d05538fc65dfcf6f2e9bcbe9b91))))
(br 171
(pk 9 30 0x25d2b6123321ea4425f8d8967d0b7e36f17cfcd6749e69657d3ba3d358c6285ef0ed377f3e69f1238f73bb0ae313b7f19adcc13b828e16bdc63117770f5609c9591618dad6e6ef793c5ce577bacdbc3191dc46e7787e18dfccb4f35ac4c3b9314e8c805c76bb4abd0d91dc639b27c72efba9c69ea960d7f40a3721cb5866fb79ad77f30cc41f61c427b98497e36db743f7f1bea4f34b5db8e9871a3f15097c04d6b193c7f574304225b6f7a461bfbda462856871fcd32c8a71bcdebd8e459fc7a6974b4de7ee1a7cc8c1381b7af3371a6852211cd6180d69849afba5d1b86cd2bba7c1cc7a47e63979187e66bd754faec732b2413f1e68e34c586dd3c1cf9cc6b75672d5208ce7b43d15c8b0c25bcf32fdc60d215bca97a5de29ecb61ccfc6918d342367cf63f2d8b4de7f61a85d637489162413ee0c64104eeb3d9167fbb4f0b21c2a5be14ba5a168c562b35d9e7c485cf91d9069a9bfb)
(br 169
(pk 5 16 0x19e4ba7d30db4b0c3f349b86e6602240689f731710df13b4db2649cd3bb8d3846f5f)
(br 163
(pk 4 7 0x16f5871cccb854d93dbd8b)
(br 161
(pk 8 39 0x1746e9ecb7af19679eae4426faee4ec667eda95752a6e8df4c666326201be8adc7d10ae457b9cc28ecf5430ff8685a9d85f3764f9e81a4ec8abb6f4d87ff3b3e61f980e7e6dfec9f7595c1a335d85bd7ae7612fa6dac6f2776a2f8df88d7cc405619fd0070c274d3a33ccfbb95edaf9c4c5aee626ed36548ad5df0c4cda331f5c67f6cc1e6cde6ded337d72cf9e9ac46418082d229d1b09e6ecfa7009af67d777988a3e8367f3771276dfe3988572be975ac23c9f69803746e95b9c6b18d66d78d0db66d74ef99ea588db31166856eba0b4d87)
(pk 9 39 0x3a89abbd59572cfacdc69def2fbbe11936c73153572a11fb6b8d3c38a71f97c467fb35b269152d8635c68f5be5c9b8732fa49db7ab58566dba2b724fba4629fd2bd722167d2c6b3711e857f40bb5fbc5f52fdc7275ef9d6744ef0c7abe1ef99f426a5927d86be8b914d76f07e0ed2cbecf0fcdddf7bd429b35e3b8fa49fbb0db445659bd3a6f968a75daa422f793d429567c0a32230e2fe3bb2c82f78c9e7eb0e1be1f165cafa59b5adc6375aa682213d9826fda46b418d7221a44a44dfbb8751f9b6cce247e6391af3e2d3adfd32cd4b1a70cf3ba75bf105be6f55e9890c3c8df3637691f817cd967be9ac4c10c8c2db970d284c8270dd1d87d50c388fef3580bc39bc21f5e31a462667ed0fe4f1191daec13a86e3b34ab6b6e115f2767acf83f2d358921cd774834b37c6c7a7bd529db286c2c6d4ecc54ea862621b618add8b1f445c20b7681))))))
(br 159
(br 132
(br 182
(pk 7 21 0x1bfdc6451fd256143aec82539f879c79f366fa9f0798b170791aec82646e3168723cb077bfa5fd6f368bb5facb1658242e468d5161378e2c2dbcd81a6fbac467753e5a5f8dd9e4d9fe385a19575561106fc1dd58eb2aa6b3c94de77bfa2f2fea09e7105bebb191ad21a7b2baed4f56349b976c10c9c6321b55afb7f5d47f4c15d8f1319be5a55e1f7)
(pk 9 31 0x1ae237af7ce9a4153b16eb0fcf6ae08a5a129d7ce6b4d0f62efc20b8d39a9884aecc246eb691d5a46dda669ed3c79510ae8319accdf250f1caf9a40a21bb89e238d09eaf9e208158b7589f863904f9a7412832fc3cf55fc21e2097d7f563177e050f230dc471a3bd36c5bacbe55baee1e575f9914eae5f55a52ac9b57cf0bf565591b0ac6bf23b3493d1a349ba887e3c25763354370825b562e7abb4ae9b27a743d4e8d61b3e15bd623ad490e759697d86ab570b5bc12222ee2b8296a1c3aea126fbf2759f8d0366fc6aee676275c4ed3cd17082e30efc4784b0f4ebf1bba92fccc12c4e08e54355b3d7d37a9f17affac1ef3954a7ab7b1061fb731662d051d8deeb2d9d74e56e20e13ada487bb162cfc5afd3c1e697c48eefafcd30e098e4f3acd762f610f278dd36be26c6ec3d7683c746d4d92c226962d66575dc3875846e1e1721acf325dc4ada3743f99e7d4c2be7995b98220c4ce9b0b8ee664d2d61dfb58669361b75afd56875d9a5d4d69a27dc3cd3bdc3ac587b67f19dd52dba34cf398d1374daec4632cbc7))
(br 127
(br 115
(pk 8 32 0x82bff72c56c6f75612567ac66c098eec18bbad52a7cf73700b2af2570978ecf2fec4bc9b067bf5abac6e2f0acad208b7d14ea131f49bdac7109d40d9f0e7372c32a7254955b6defc95afa0526d048c13f62cbdabbbe70b9b52c662111404d64c6cc60bafe742b3684c1ba7c7395a79037b40c6fdf4ebbfc3a1173e69cd3929c069bf6027e665991c8ef422d936d4b5fb1e0d9ac915a879dbca709cd86f525a8f1b98915b97d4b1790c356ccb4580a785f97ad4d69d01308466615aa52a6b5b3166cc3ee3726f7f9165fa6f1c5acd96cf3cf6ff1695a9eeb00cde8213ccd3b0e97e2f6ff0ebad8ff6a134dee644dfb8fc3)
(br 135
(pk 7 24 0x30fbf9b7f93b0ea6aed0e023b814d6d34e96cefe785ac241a70bce734f8c3bc36c237ea4d538bd3d9e2461dd905c64f3cb2fac6425fbd08d3eb13efa251738c8212a1f767c65f59044cf0e6f4d19570dd349d9d60a1699953108a6cc132cc936858401d0f5017de2fbf)
(pk 9 35 0x7b5c7d3cb3eeb1180d76fb186fda6410f71a9d3b34d3616bb3e111ddc6bb23a85369b8e5ffce53ec3770eeef1169ef7269eed6e28ef41aac0584bffb1d2fc57c2de17c8824b46bbe8aedac3314938759f22d219be6bde09dfdc13275ee0639378ae09a783d1c57ef9efef0795cc9d796127169bde0523b2dc6cf84425de0f36fbd58e29ecb2f07cd03c6db53494b6b15165808cb8a628b24153e77cd847b11cef7849bda6327789f878419a09187787f58b26280bbe12c34e36ac41397d6f7a9f23a6845d6aa45e9b11e3e78f052271ebf767d3a7120969850d358e44275e98645c3b918bf639a7b7cf2c5b6d7b81942c77b8477f345f91badbc2f2ff8cd9ee0ed45df67d348e329b0b80cde2f5dab8ebab7141332472b16596dc6470b9bd35844611094dbbf9e276022137c22753b97f34bf41509d529efd60b6547f59ef058556a19d30983b49bbba787)))
(br 163
(pk 6 22 0x11f98dd84825f71aa5b765a8ed1f91cab08efc3dd22cbbeb343cdb8c8c57e9eeb22c47415dd3b6ecb29c84bede1d4d19)
(br 117
(pk 9 34 0xf5a79e233040d35ee1ae292c42228d2ae8d0766f0908fe70a6480935e8f59f449a02f63de57be756ff1874173791ddf3f36e13add5d688c6e3f3d516163876fc5f9b8bc94df9f0f1e6565bda674d5dc948b639adbfd7d018bc5a8b722d6336b193195adfe1bd624f3d929062671dfccad58c8b37ce45b119f85e0a4b3deacf985d21735856cf8b406fcbe8fd9f4d9bd9e4b107b5a6172d7dc20c940a56f59d125f8e87e4298a21378063f9d782c1cd9047823d30e9bc048b754207cebdc72ba09037ce230ed5962c713be3091366bdd2159acdf63afa17019ec8b17bdcd272c19e8fee86f6101bfb7e259365b2b40ac717dd2578d835f9e8f738531cfa5f8acd613d4c39f2fa0afa85f7f57e179a38c4b0eba6ece8431797497ee7bf538ae81abb8853a6f11a5509ef56cf9fd11cbf9b22cf2c2f71f97de215bd59c7d4ab4ada4d8e4f482c4eb15fbdd5774bfa12d87)
(pk 9 36 0x73ebc5bfd2a12da213dc3916113ad050a0ec2d3f3aa89ded35b4d8272c2dcbc55a905ade6b2fb4c4b3a41ea378288a608f7dc89b7f8f39cdd2453b9f468e3e2649827a9127e7975ee3a43b48be9132095f59171718f596333275eb468b23c1d305ee69a1096e87fd65dcf46bdd9f0e9a47996c388a2e07aac88cb2c5edb93d8e33c793f8cc7235098fae2b8b8e3cf8738c9fee8d0dda43a8e065a41fd7ad75f38da722122f34def87d643e387fd51abf368657e305b61cd6e8d54986937790dcb15de59f35e0bda276f2c9b7dca2be15b061fd5feb859bed585f34b1d966ba28769a6c08e34b01658bd0a7a6b57e574688a71b4d085112c8e9ceb5d1a5f67dee3c3b7605d5c2df763a35766fa8404463755874bb69f786feb2fa6ca29e8d255a5ef0ea85832ac7ddc3051d7d196397dee879a2fcaec317e99e5835ddae20fba84d38d0aede24a1326bc7a2b5f535362cb1c42024fc203)))))
(br 161
(br 132
(pk 8 46 0xc8ae033d4eafd7d71ab0dbe76388ebeefa5424665f55dcc5430d8beef75921a06aa95ab1982053f17f6a9f28d587e3debc2180d777bc47e22d8c80d1af223e3806dad7617a2bfce6e3c91e9da6b1066366c3f231f74e9e0295634f0efcdd95767a12b16388d1a9d2593f2c1bcdcfd96ab5f8ef329deb1f757b7388967f3475c25f4e2065b19b69bbe73d258e6cb0cddc2d9af0d3dd6191e190f9d07d5a9f3c3a1fdbd4e3f119e86cef4d63b4ddf5fafacf0987)
(br 117
(pk 8 27 0x907309f3c737c0637ddca31a019e542ea870b234067fc267a34dc02aedb70f7e02f8c8991c8358ae5b6b31bbed85353c375fbbe23559e487c721df7629b4e9f89b8d4e8e8ab3f1e4d136399a23031f4ebb4513a581d9e7f9c8b1b8720341289affb13a61f31f6065113e5758cb72d93193b01093241f7e2bed1f444f4e6cad6f3fe9636f5f808dd777d9f8069b7d2cc55dc6411c8e60ee731ab910b7a6afa0dd8c6bb9d89c3a5b0276216ec90de135138ae7e04cc34ad4f05e7e759b04c6b2b9debde62371936065657726c149be280639c779027c95a7a88fd8ee281ad35f878582f791b81a09b8a02d3782213f9eb8d1a64a699f8e799c88b4f0f3fd55dd)
(br 206
(pk 6 23 0x235ac6b8cd6cf598b21d43b88cdf79555280d3aaae1acf9e77992b1c9045b88cdf05b3dc4363ca2beb1278dd7d)
(pk 9 31 0x26d8f4482e37ce3f1226465bd7183cfc595fd5864bca1b303cff0c3f7f5887f365fbb2348c9e55eb288191b746626db5831656795cc562e2797ce473e7912f9275093e6874cb7d1bc07742feb5f4c977d7e5fcab51f43ae23f11b4c8e22b5d3a7f5984fa22375a84be578fc3ad74e91dc5b4c32386aa048d24478d873cf30fd857d3871b82f1cc4fa209cf1ce5f23e53de6eaa79a887f5e64c6719271279ed2e4b26d09cf88a4ec04b9b307f6ed56f570976dd6376b9576bd2e92976ac884ade3dda3fb3a5107dd9a5d1d712a8d855092dabb7bbef7bed3a75f188d66913f9757c2f470db8c387cfe62ff572f826b133ce886caf1184fd885786d663715e836bf984fbe70340ec488e738e1fa8867f3d72ae9d6f6387e3ae21b438867593cebab7623975aec72ea78ddc5ef0ed14d8d024ac88b9e5d79d15f5c512b7974fe9c57f0ae3e44f3dae26d9d0b776a99f3d4d6d8d0c8d8ba95661b1c9fcf61c2f61ae9bd543d1a46378644bf3e59e9b8ba568dc721b3ce1c1332a762ce5f59368dbbd34b))))
(br 163
(br 175
(pk 7 21 0x15c0b914758ec8387599deb55cb28fc2e39d3884beea63a513e343dd38fd964f7bc3a5f62c632fdc50c659167c563b1fba93def5f91cbebb108b3847142285dfaec797e036504ea2e32fdd21d1b549d254b)
(br 165
(pk 3 3 0x330db069d)
(br 100
(pk 6 19 0x32f2c2716441571f844054b0762ea35bde4ab0c6ba5717cbc46110317f28318f59aee9b2aeefcc8e37e2c6f17)
(br 196
(pk 8 28 0x3784e4e84fe79663ffd1bfd78cb6fa21fb1d592b72d8b198ac6576ff64fed1bfe7076a7c37316f6871dd1c4215c056f871b9e7446f1b469e4630631e0c621ac418d1a575f0782743e52aa1c31d9811792f81a05bb86fba18d95b562eb0f10a34bb8b4f03e8cd8caa12fdd62c3d632395c7d77cba98c9dacd2ccb1beea6d8b712cded3aca1e8d43b1d885b45c2dc874715de40a3fd058bb9fa788e8d9d3bc116054a3987f55fdd11f1c3fb1a70417b1f8b3ab0d84e23045fd428d3a6eb787e42209dc0a17e5710631ca34429e2782282c761588f0e235086371638856210e9c27b0d1a77aeb6b7bceee5d9b13d771784bb85d3659)
(pk 9 27 0x1823ee8948d964f3bd631c8e6c9f2fd5d865f1f4594698795bd8eaa275769d66aabf7158e05d753a138fa5d4a6f813998b5d661fa6d967b5157ba406b35f9beb55f7184361b786fbb946f5501e3b1527ea7716bacf8a1284ee38e8dea3a56609e9d96172f8569cd2d561cb1bb94e45f30798f4f76751baedef27b0cf64de387aabad568d18c01a53bd8e2caecde18d54843ab8a061d3d69c5ea1b6eefbb82cb6197d56370fd4e13b13813aaeecea59157d6cdbfcc0c609ddf164f6aa8d1b80d9f7163b0fcd770510e12e936374a0b61655daac0302c7737d9f5491c9e6f4e9046ebb6112d5f9a869c0de12cb8c451becd1a1baec062371863aa0c59d37ceadec28d0ee2ffbb9d70fce8ed03d943639dd324ef638077e3929f0b6e18c8ef7bbebb16566e38b)))))
(br 186
(pk 1 0 0xcf)
(br 206
(pk 7 25 0x5e51657397d9f6dbdc842779e3ecdcaa6f16dfe564ccc3aa112518c4d98fee31b6c1410fb9592fdd83c6b17538bdb60b657a58821652518c1ef7dcacac6a7ce721d8b6d8bcc5828d7dd09ead550e2f62d4eba691078635a567db6b915e45c762e858f3e62420ee41a35bdc437d31c17c51d37baa45b45ad3)
(br 165
(br 175
(pk 8 23 0x17349c69c349f6fca79d2feec1290c27678173e8f08eefccb1a138b1831746aed73a1d294424e650998c2509c4afa62856b9171a69c09af87f78b747ae262e34d2cf17f747d1643ec862be7d7384e39b8a49c17875d9989e18c18d1a09c4ed5e74a2731097e24125e438270bd083d283189f12e18c5a785c8b3c8e587742c5fe2cf68d0178ba15d618bf8d18def2fa6f1c3d3c1e1387d69190be13b3452869db60be78475f52c988953b0bc7df5e04e47330141f4ec75097d9f74124b2636ddd8a74acf19b51595f462a519059bebfaf35db6c8412499f4669385e73097cd7d0585f898b13cfa172636d8e6656d9ee7927198c662ca12f87f701613aed5)
(pk 9 31 0xf7b9ee8d18d0e2f03584471289584fe9d0da0d54632341a3f15ed279a748a870da0d73b3e335ab1d5446a23f34a740d439090ef44bbb3619ae8af1a7395a198a99b0d8ca31c6b1fdcd2eb5d03544c34b1fa855687124382e1f3a1391a7be2c62c5c970ee40c6f5560fc5ddb8a5d553f8fdd6cf55a1c2c64f9e98b578b813cd447e09d0eab058cefa3483cf3e38b08c3dd24a4bbaa19367f5171cabe93641c38d785ae542aba712b86872793ac36930d7c69a9086058b831bd0882f3619df5d243d990f4e198d31d7e4ed1acacf9442f74f9ccc1dd0e10a4ecf86d77cdef05a4c2e4c6bebd7aec654f120274a23ee2efbe104928b37279f140b03586f9d8ec8b086335cae9319e4ba6512c28d5da7ac48a13b9d0f5fb3eb9256128ae5f3afdc5bb9633fdc9e3de54632fedcb3ea206b8a22cd90ea757e2cf70d8633d9decfb8a5489614da34c387540bdd09554b6b1868df7db))
(pk 8 35 0x31855653fb7dd64fa44938635f52193b4eacd7609cfd29ea34241fb0db69769d62ca6d22aa79c6a431d7745965029766c9daccc312bb1904e5d1bc6b78fe377a378b237cde2e88be9f8d8cb751a326be30127fd46e79e19ea4337b8dd6718f2e6eb2bdf9e67ae8ae7eda2b9eea8037572939379f164918d30dac225d9a7a1b4f195b52931b4cb6bb5f427dc2c8599b2605e7e7b3d279bfaa843e9c13c2dcddd5f523446e3227e786f014e8de8f7d9f3157219eb15f8e191a465d5f508de9b01f747d3170f4c9393be64e8c66b488273f2e8c31e18c9dab82762dc51b341f4e2bbd26fbacc362e6943a586f7ec20b))))))))
(br 180
(br 161
(br 182
(pk 7 22 0x59edb0c1f1aa729e68318dd62914d4382dc647aa36d867e9ae2dbac522833f4d6e95f5626db1ba9cfe9a3c650ecf1bfac7f3594b00aab47551fd2d0e18c494eca468a2feab2833f466b1305ae79aaa03737d43c39f9265e39fa96abba058cdd806aa4bf31bd95754ecf95c16f30c777)
(br 186
(pk 7 20 0x52fd35861cccd9e4b752194f84a327fd8369a3181b469bed8f9bb62015d211758f4ee6203b49e413f8adc836571b6e06814beeb1bfd88a21bb97e873d6d4ba345f812fdd5dd6c63fd8ddd6dbb2c0d679d6e865ad861b4b887cc18c168755bac0b541fde8436dcfd6bb0d77db027f69a71320b658f)
(br 202
(pk 9 32 0x2fc573f86e4b3754b084895f24b6fe27c8826c6052bfdebcaabe3f97d5c37da8e5ff59be7e38c25d55f37cc13f05a372ceb027f2507316aa596c38258f3fb6eda39b0caebf02906c25f658ccb50f944bf921eee2476dd831b0a3518ad5769b6512c78149ba3063cb6ddb5f2bffb0fb2bc3bcd86a318c247f5615c7daf87afeacabd6d743848bf2edb18c5fca9136a5a35c664c28d096d2bb8dd627c8aa922c30286cc94b7c9eaec083fa5bd787aee412d558cbe4ef731cf392da1f9363053db99524f39c57413aabfdc4c3679897e45eaa2d6d263012fa36873585b2ebe3f894b5dc565d6dfba3097a557388a415fb8c65e35d25092dbbe370297504c376229d687773e5c71a9705fd5cc482fb27a352c1bf55fb244dfd83b5f5c4d763c1fc6a1eac4b7acf01a7)
(pk 8 25 0x468e3f65dc480d3bdeaa326d712369eecd8687627904f43d557465b0d5d97777a7ce3f20b42eeec4cfd3738d55a8d7e791fa3189fc4a35f3f7bc8d1d1c91fb71fd9418cbe977bd7eeb6b9ff1de9666786f0d77847314b87186be333ce685a964f46875b5632180eb98ba96c1adfe4c61b02ac6794b305e6b171305a9ee80f2d259fad7558750e8e4f5dac4c318ee6f937c483a27d3b5eef7d1865b969b))))
(br 159
(br 167
(pk 8 28 0x6e319b9fa2f35e0685d962b7d77c85b8b23852220535a6c3dfd7ee5f1ecb42d2c8f0b5bc2cbaf3c2ce9858c8b3cd22f37f5ab8451b8b5e85f38fa4eb914dfb9d41fee5a16b7961a564e3489cd3ce25f2b9f98b0b28ef7b319e8919f8ba73e43c1ef90902df5a61162d4f740fcb47b228c598c95c59f5d1f1a3a8634884f59c776f9238a4f62f7bc6e488f21f1cda64031a21d7da4092d1bfe6e936e497c98c1a5d9bc31b1cd2375d6581bcc437ed74b3e3fa12213044511cb7ccef83ee9f815ce7966f4d845262c8088a628dc3196e9869f70f10d374d8fc0d10ebd5)
(pk 9 32 0x1aedbfd7dcc50779bdeef8d3d68d2eb7f928cd86eb91aa71f52451c032135efa5dbaf885cbb932ae98b66e3f679369c10d38f1c4bf77562ee18e922eadba1cbe2c8dd9e335d5f43797eeeacfd6b85d2603bb9b448d3ab26df9697e2d2785df2dbb2c8eb17bdc464bee961b5d558e9bf629cba3c0c66475d81a398cbd361ae968ddd661fd93c2796b7bde7dd589b31557f7770ca4f09a77d2af5c4c6d31224cb7dcfbda34c7909754e044f2082478ee2c37fa85faa05b557c7aec16d54f30f6e3ad519cfb3275f72aeb82dc29df36f0dfeb62211a66d8b63bde17137aec305ead8eeb9301e523f937df101f55c58e5f278adddf2dafdb71bb3c41b4a9fddb443d27b9bc0afa6baaacc2498dcc5c4f6cf0b47a9e693586726aaacdee9d31ac3d347463))
(br 163
(br 202
(pk 8 28 0xa2727b598b2d083750fc4d7e00c14c91a7e052330dae406cb2eabfc7e2c595991c7e879b0dc22572780cab8384e70dba06c9f6ff599746ddf09f8b029691cc5e14e98be33fbadae8d00c270feac4f876e608ed79fc59c290debcc5829e406e62f941c649e9b006df1e15f983735d595631ed08203ab27a6d7465c61ef96d0aea804e825a8c4f3826328765063ab4e83774fec4ef90f41dd630ecc3dad7c0b78cdd3a17b98a5577ba7f05b54630b6ccd6c30f15c139ac2e2941d66bf43aeaf83f2818d7d63f94d8bee34fea3c8bb560571a357ee265af9018b92579b69ac5a7b46927183840d66479b1ed3e9c27e2c13bcd0e2fd5bad4f760f1d7864ac3774c39b2c343f90d66bb02b5c379d4b)
(pk 8 26 0x2a86b24517479522fa597478ae9eca4ab371ea2fb589e2788e2c645c09c0dbb85a229ad5a034d6319d63f27aaae9d427da0b8d69616427556df9096c58bbe4140697ebb8b7168704f3617fa5af349d096bfe241aee09c5db54f9e6f2c2ba16cd9058e4fa7026758c6f9308db1c75419baee4769d20d0755b0b13b8c9436139ad7cfe0c69e0c6451af1675829c4e6cc5cd2fcbe2d7982baa2b76dba209fdb6cabaf5e06aa57e790293c160c74fb1e9c650c6b902a9c9be0badb6e265f2292b77c5a198633d97e6dd47818e4b2f61a4f4dbb))
(br 165
(pk 8 28 0x2edf5e94e3caeb30270c63f8f3757712fd7b1dd646dd977050739bdb3ac4813d5857d59b6876923b4684b6b1dd631fbd517c6609c5d8b2e74d9fa57b682d8e5fe92fb2d76da4f3d7109d0e10db7114247e7f010b83d2c5ec767a9c4fbea358b659a05bdc3ccfdac283b1d34968d14aeb59c49d3ddc48479adb72799eca96056397c959a5dc7f56657b2b6392ea8bd56da6deb5d3dcf79ee3cfeb12bc967e948bc9bdaab75e2cda5ddef5c86c63759fd742c2595e2eab799b9aaaeb1dd6f7122ecd2752c08969a037dc3)
(br 101
(pk 2 1 0x7d5)
(br 167
(br 151
(pk 8 32 0x33c0d04c40436378d486051af5f521eb95c8375bdc4fcf62ce494b780d9d28c487e3fe7e38296e6cfcb3cc9e4dfbb1c9b27835624dbdd047939ee80ff724e22890d84fb44e10c0d7259641c9cc592bbe91276eb3f88a37c691cbb547f373f49b2d8fe6e829dd32e974789f8b679acef9b80a90c47a31b13fdcbbd62e63aab8c9b20b1cb66bcf1fd8b1bc68c65a0781e8f9fee10c0d7c8631785af6bb2fbb73c8cb2c9d7ba34946e7780be5d62e0b9deeb5571a6c6e9e9a46b5fbcf93cc63f77ca6b4cf6796593b36324f2bbbe1bc6271ad8feefcf5db162f65489ac37022da45953634cf06d1a3c9ecb4127576327e2bbdc73f581ccdf3cd69a0565aec7f8e69bacf75788e1aef8f0fcdd545e638d97605349e9b16ee89d6f6b5f)
(pk 8 28 0x13aaa0377fd704feeda0686dc9195d378430b8fc37638b5b70277f6d6da1c6fbae93a6682ed620cdaf94b2a352227e2c7f79e797deb538256f506d13bcfdca5431a7284335d5e35fdcfe97ddb35a4534fd67c5f53617f5eba4a331659e93cb45f1e8bce8322ea771bddd6ca7baa885b73dbabb48ab8630be21d71cd7536e485cae4ac59ad9f48a742b6f0525ae97bb5c6c1af62cfd3f9694aec4994af5f45db294a0cd67e8b5359f4897d9d08608e5a4ef495b4615b2cfd086eb197184fb293dc96dbcdae0d05dee22b29cc115548b2bdd5c31f1468f2a93acb552dd3))
(pk 9 36 0xde03011bd4e47096efddc42d96af93c6f6bcd936715d71b3cfe4ec5bb2d631b96be585762ca75067bbd13cbadfb4ba3677b1cc718c1f860261cd17d86168f1986cb59610ad77030dc7a17c7eeade5af7b88bf771902f923780d2d872743c0cab5880c7e9d276f95dd764f192fe189f360f7564f86c8327a1f6d8e31841d7716b78bd62b31f8c637115bfcb68eccb27e4e7f016ab18c48145fba9a02fe7dde65d750dcb21b7bcbadd93fae5dc9890d5d8ac977afee6b8b6fe22ed9d414117a5a80e685af7f7c2fdd3d6db27091088a434ff4b565859969585f8380734c8fe0b5d8ca38f1ea6c41dd6d8ee5b77c8eeb53c3d7f2780ea44f238de74bb0e0e76f5885b746b24ec25410307ddcf7dd9d5fc1ebf56268f7513175a77906874e91d562ac0f898ee4fe2156be5a7a571bd36bb9e6e9fd35c5624f3f09ea9aca58b2a8dc07a60105bcdef2617)))))))
(br 163
(pk 0 0 0x0)
(br 182
(br 161
(br 186
(pk 7 31 0x194976f8988626c501276399fd2ff0884d64de95deeaa51a2c89db7acc6fb888a977b4e653201d729c631b8a7bac261e961a376d9667a9f4dba41a1bf94cccb9f13a04f7316572f31b1d51a56431cdda5394f9e942f8755)
(br 98
(pk 8 33 0x5d30c5ebb0ee9619bcfe12bfa5d439de44cb67f3f6dc978d15fc34a7ef898b8c4b23f3a584b2bee9c94f95974c9e6bbbb9e66b253f12fc5a98c915dcf8471e25dd330b53afd21deb5db653e11963295d2ae9fafe9bdb45b875980ef5ee1ad72d152ca24d6e26e49bc36db598e46e6b158c5efd71418e5c0f4a9770d2d0b52f0e12d381c97d7f9d2a17ae89478c96c3180e6625fcc943dc94a8bd0fc57761cf07f657d4f44acc53fce9157fa7ae2bfabf09f599fa3cb3c30e71a59ed2ed525438e3256e974e6f9a71dc666b59618e5ca7638738701d1abae936a5553938cccd3280e1c9fb35c4ca942dc36b85aa77f194881)
(pk 8 26 0xf4e67cdd228d29cbfcd761e71e48ee2d0f51e7dc4cdee1a03aaa35860bcb46e115d88a16e18b237f9a56567e961b879e73bae71326fb08070b097e3f31f9c63c1f2243ddb092e644afe03aab0ca78d9a43d59550e1be7aedc40ddb477188c076559bc177c430e7abf6d82cdf6161a68e25ec31cb686cdb2e1f8c66f617c80edbcf38cae41190db8aaafc784a3e346d9fbacdc609168d63849bf7638e1d1a253f5d87b5d959f579615cea0fc1a9743fce1e390da593b00f345bca2fd9792ad36abfc87f92aed82796a7ba5885b96d748bac3fcf0bc2c3fe33d5d8c91a91e216faf4d2c465fa5dcb83f47a725dbe0577)))
(br 186
(pk 6 24 0x697780b6eb51be24ba462c94e942ce107e2707c893b9e62f5cf97ac39a37317d6ab5537b6c3182765)
(br 157
(br 151
(pk 8 36 0xd974fc3f37658a62be91d81acfbcd636566576a36bf691fd3f5b4bb2e1f9042552056d4a7b651901bab76ee9162c3feb2e725ab610df3c2d7cf35261c558d1da48c4b91928e46e2e01bb5016dee9fac2bf7c92e2325199a473db29fc2edad29346a459ec5cd87e79d8358caecacfd49815c3596910935b3eba17718e46b24c6ca9b119ec65352cabbb07f3a5adda45b91b0afc6602db7c95db71fd16b28c8479655c6a459e4b62c47375d9040dbfb6d27ee67f5f1)
(pk 9 32 0x15d223fa7be209eaafcebc58f792a7c69659b86f61438cbcc72cabb71477f0df3c37cb8df0e216d2567c16359ba0df7495b5760b49b16cfb8acf2cf9c8d9e66498e387129166e4b8e5b4dee3bb54a3a7c2d477c88e6576c2cff70df11b49bf6c5d2ee5bac160691c7f48245a45b40be3aa379f8b441714a71cf8f776c5b0b3fa44b82bba58b49e9bc4a65ae58a090d5f47b77eec293656788c7f7730afc5d4e1052e75f9b5d9f2511aeea8f4fccb8d02bcbe490ede61251712e2d936f8388aea905978cd623314de170b2cc4a8e6e32d06e91a3fa762cbbb6cfab0db7402776eed2ea4b4eaccd688c3b3e4ae25ffc91c5b573bc82ef9edc7551a9167b29fd857611e2d4edb9b06f9365b7e0b6ba4495d623aae967b0b6c087e711feab1646e4bdcaebb539b6ecd))
(br 169
(pk 3 3 0x136bf5501)
(br 173
(pk 7 21 0x83a5d873464786262624ec663e9e86db4df2452b08bb3fab1a54eabbb8912dcb84ae32f8b758df171642dbb987eebf6104eca166acfe0ba6deeb922e33fbac5904e57b6b3ef73ad7ed3541687)
(pk 9 38 0x3f7828d095d4ac77f1fd0596b962c641b05b1a2362c64fe49f0d831fb87f744712719a94323f371e3163dee7b758dc65c4bccfe30efbffba4594465746ae9c8d64cf4c67e96c0f53bdd2906e46e5b719ecef77cb4a76fb1c9bc59eeb3d11c6c64d28779935d66f658c6f95dcb87e7e9298ae30ba3595acba0792b3ea7f9c835ce78c99e72e2398274d34a1c1633e92e58639df8468dda23bc2368dc64f58edf3f98adc7ee28989a4cb9bc4c13f4df096185e5c7b7e0f3d4a2dc23c24d0b96b2896228dd3a664ea5dd6175fd6b30dbd1a7fd709ab91e62ba46e876197b302dbac596d76bf488ddd66937c25870c16044eb5c2ef374cd67cd6b31b9f3890db68ccdf250105b096577558471e6124adaae8c46402d5ddbbe5b15de977d682675998b1c65f1910891e1c91bf612447cba6cab8d10eab7504cf5e72ec246cf9624b7bb8cdfc33f88e6e1bbac0a682ce237efc6e9aea9b3d3f87aeda4ea87ba1bf743d9f7ce7a125782d840d43b6aafe4e213d5))))))
(br 165
(pk 9 26 0x1395d060c642b5238f178677980b2e29ab2589618f6b1cfec9d35367f3d498f605ab1e89236d5431ec9c522f24d3d42eb36d6a15a757e4767b35b8c645b1cef2bcdb4ae8ba7a9625f5c389bbbb4d643cd2e975ad56290f0d7d5b1cef17c98f68697fa17e1d2c41a3957e0899c6b216d1f2be1f369adb09ea865b729b497066d63c6c22ba5b1793d7e7f259bec9d37160283682f922dd6bb3fb2a6827090893d8e9b5f92e9c4b0262c79a8c639b2d8bc1b0cb2b16b95d82e8ef3057b6b52be6db712a42a914b5815e2e5c18c159be19120b563c095a8f359578b6dc5e5569930b6d6049df2a799e3fcaaab1c5ebb54afd1a979a0423d9d83dacdf18cf5e22b51783fe58ed769755af8827b37d8e5b178564b2fa6d3768ca4ed34725b5cebf469a44a2b6b25d0bac2872d495af3359372f7434cd2086323aedc493a34364d4f62c16936d7581c3)
(br 159
(br 125
(pk 6 30 0x31671e32575adbb27699c652283a598beb7498a3d6ac2ab3bcae7a25dd35f69ae07539be03015dd8ec3)
(br 167
(pk 8 27 0xe9378b4242bdd13455faa2f9789e31aecba6434a7c1cab9f1e948e48e5c8c8bc827a5728528a5768388bbe3d4393c8ef914fbc34bd3cfaeb80c6d758bd78a4f62f5f5991df2bb50c3847897634026b9725c3452a96d690d25ae49ed66a974f98ca0e9d67df2beeb3cee9b879d56bc3acc36c4e12f97bddf2daec659f1b825ea878c2f279a58e295d195d8fa26720bace29de2c5d5753e1b1dcdd684562dbb3e29748dd7d77d0704c0b75e1c6323be5760a552534b5c13656293d848bd1ae30c64777def62d77361eafa84278cd8e571df8c2bafdd209ae57eb26e8c24640a2bbd8716ded9f2add8fb221c4b61e9c148b78b0c6a748969d7a542efa74c5a9c835de31910754367b758f)
(pk 9 37 0x6f9553b016118cae2f0292accb6f33d508d774ab278e9ab411b8e3ab18c0c65acade6be92ae42e4f4ecab864da15986f5dd430eb61b8141dc6571bb274d2db2b2761dcb5e75483518c82b6f91d7d2aa5056f44b4202b90bb488ef081cc70c62418c3bc8e9d2fb06d3c6020563a8c9465f25b3d93049050e37d851aa3014da6a840f7643904a12081d56939103aa7631b1d745e9d870636b5186c94e3e6257b014caec040569aa0c625227a03eb0be2d8acdf1acdc9dd5197c8fa2b720c87bb67c66c2eb3ac14c2945e1b8b5e612194ec064f7a9b2aaec9dbad179be129b79906023718d2229d73cd661d6eb782b74b146b18d1a43f5a1ac0e6e4d890d6071b9e95c0406322227a3823226193fe4f95d9b540cdd5ea345d7481def69aaef9edc42e9d2380c5e9437d71be01e1eec532a1769a9b4a80a8cf732f9772193e1d223213547d2446d8603509efd771a344d1bdf22b1f466177481c5eabba372aaed071985c5e158dc25d6d24d18c52c3b41221dc607369ca71e6bb8698a4a0fb915ba9c64ef01c030f20cad7131405773584d7415dc36eb24c630beadb4df8b)))
(br 157
(br 171
(pk 9 28 0x750280b1d4293192632766f094a95cb641ee86320f765d0dc0b7c9fcebd43c64ec96ba9395d6a937a55893bd6b1742decba9e0d84e2bb8c96c33daef68daa1b516c25ef2fa5567c62f8c604cf5fc7af13262b8fe129f622f8e5465b6b9de60bde45b1db465131e863434209d4634af182627bf95e6fb1c64ae8e7191c139d5fd8e32576da913c930c6a3462eb23257ea7a7b2df7c27bff109e5a6b4623be364f04ec463a3f98fe24c1d084264e3da71bd5d373a92cad37c827fbb38d860ad22d4be7b0c6779eb48a526efbded704e2bdf84f2bfda5cc5189edf232a37f23b8aee6cbb379292c8e9320c8974d2e218e6896370c64c64f5da4fac27856573582b18c358c6bbe9056de5db7c9474f19bd26bb4169148ca540a379665996f15dae75f9270ce57193dbcdae5f2989b59c6845f5dbdea90acae417a4b560ac5a7f9b15c3d7127be68546bb54a54ae329b71bfa597f8e256c765f7c85f957a04c5bab93b06d0441057af5889e0245ac40b117cdf98e3224e3ab044f686e8410b7053aaf9e78d1880b62f7976f6c706312754f09d8c67225f995a098f56fac20ed27b59a7cd87)
(pk 8 27 0x4b6c134209d6650b06944f8748836f464c3468ce5329d529bcae18d0e7bab063c5926c593c045a9a49e1a0bac16b49b8c393198defc7b2a27613da52eb8fe3770d37d9f61198a593a4535d6027a49f3c5083786cf025aa5558dee9ae712bb493dfcf6cabba104e53e2c823b9d439a7e31905bd4dc5df541bac3709ba251697de9af360548815fa44d0b8681552be9ecd11f3c24ea12f8ca56d2d8946535d6bbe786966b))
(pk 9 39 0x14e1d7869b1753a5aea8429020f14cd3a5be1752907e967abfd34b3e96012549c48cf75a50191027694df4e5f4d24312618b949be5a0b05a1681a17164fb3d74ae5b08815370e25bd29c0f49d0e5a1898feb3d75867a24e6fe62504a3b8c9ebe96d746c2d0917e1c0c6f01ddc678cbbea14aba4f7596dc6db3329f08370902a1dd5e624e3d42bb0188309c94a75d42c58ee9a052b83f2b27c137caec658641905c6e1a4ec9e3ea44be873d4b75aeee904e021b01c9afca73d29c0eac3d0bc96410126f8cbf747a9e4ec7fbb109a48e029b86fc526498f20f56529113e686ea8e20dd1a52785cf33241639de7b2ba696c5eaa02932f8c625da29c2e71a9c95c50ecf2d21ee416a58901a758616d085a04d755376d5594896a70963a758b256d0143aac157737c360b6148a6b6eccba4149b891c421ee36b)))))))))))),
(br 165
(br 161
(br 171
(pk 7 18 0x392af6fe10b53ebb24822361eb37f4e8d7a4ed91feda15835f1a8f28b73a713256afcfe18ce3418d7a3ffce48e66dbb1315ce9535e4ab2e75b26b1987863eb0bc7bdad1cf94cb23f12d6ecb5323d5da87ff0cb2c63ab33e15879ea0e4f20e4b74f19b2d667ccd8410f199f4b610dba769b27d13dbe61e1a16f8c0b3a13c567fdd)
(pk 9 25 0xfd1bf3a3fc21bdcd849d8d31475b85604d28ff7bc2cbf579e883db93b072348ecf5070acaf7bc339ff8c9388adaeb59d9e32dd14ccbc70c56e9d74b92b9530de124e67914726e81784d79f400d15dde27e8fd84a69d83192b1bef0166b77bc938adc45e23dff0f6342b0db92cf9fabe9785e125d278bd77ff0c7b45f63454618ac15c6aeb08fc21af8bad6ab08b722f1fa586aad9fe92986cac8adc939ffc23e8fcffed087cc4ba5d8d236faeb7bc4559d9eda0479c687d74dd23456628792717abd730ef0fa6dc2627eff1ae36d7fcb132a8e8536568e5c49b65712dd397eeabd21b274b03f123fd4e9639b8d73b3d86ab64ec29d0ac17664d825c52c72efb6e6094c457bc3c1e16b107dfaec8ec29d59d56661fb0708a7d178e24f3d67dd21105b5bfe1bba0aee4bb8421df5cc422ccea77131c94fd6712f373559c5eac65642182d776867f1be95908762057945e1b5d23aecac8e66bd857c059d82b124ab3d9))
(br 119
(br 171
(pk 9 28 0xac2190d3a3de0d7e86c64d648624217985875b9fd32b92518efc618c8e5fe1eead951332946d2ad286a39bda07c5fec3b55e0d8ac8ec9df10f8adc93e5784b2b114423592637317498a6bd730369d5591c569b045af7bcd63235fb21f5f30885c90d95917fbe7253144c47f5361f2e60b35e7ea98c5838739ad1ec42a105bd0fbd63b4210ecd9c760c6e332579c6952d9d7ce9946436c76899ef3b9ef23af9a51a1bf968c26239844242b60c8e5b51afca64c69d27ab4c213f3612b96adaf418a3e2eb4a93c36a94dac4be9d5fdd1eaed670f2d9af75afca69d3fcab518be220b0c6bacafe1c99d798ff57e1127484068fe9d6e4c60d8f996e8ac3fdfccae4bcce48d9972b5d256b99e7f39b4c84ef6b7c20dbe10ed5309b15be7f3186ba2b9899e785cc4df579072b5747367632537bcd6163d759284b2a0ec213e613fca3530949e2595c8608c98533fc2ccb7566d7fd80af6b988fe88bc926335e839c9cac798adb2124c6629ae8ca62d65bef9c77c56e1a37f09ad0735e7f0b016418ac4502d4dc358341cc52e60d1dfdb3a0bc15f1ab4db8698a532b51a83bf4518acff1fc2b1ddc671b593c3c5e41aac6ce25305747d67171ddc3)
(br 172
(pk 8 28 0x3145fcc16e62749140d1cc21b2b24f9fabe8a62e12bb0c610cf53acafec93ae5acc9c255a2f8d98454534684f246bcf32aa5728d24e5f0aa545e3c0baea9b29771629f24fd1f11dabd6632bba6b28c6c53127eafa107c3c4b0d2da54f737af194693c3c5e6bc2a068592b9ee375e18536b14f091a2e6914fa4fd0dae82ebe152bd66425c841f0f313591dba59e7e81a9532dd2556ceb46313ba91e72fc3308588dc31e0c67dae906dbf13d348da4c564ab8d876701bc249f49ba5768cfd109ac71baefbde4192708436c249d373abe9dfcc6a66194d67256579fa6be625189589b9215da6d2e8d6b135fa75d2c5a86cc6ef9770999c45526bcda8ef887f111b1ecbc5f35ee49ed362fbbc320e3c5fb93dd90477b257861b62c6566bf15bf6e6212b394c2a21ab)
(pk 8 24 0xbb04ce3f8b1774362e3417468863d4d9b78c3dda4a1f7ddd8d2fe6d10e8c3b9fc7927563a4441fe362d2aeb42188542c217486cac945fb6ace9f9cc5a4fec8fe2a17821fddf8a19324db2eb0aed4b17e9bcec130adb27eb8ee8e9da09bedc4938d1b5ece921ab41f5307db4d79a47ffbc2ab5d4daf8b3b69fd5726fb6108659e346330895b792a336b7c2e3dba0b35eab57861115fc996d524ed072feed74ff0c1fdbbe6dcbd524b14f68ff36d9cdbc69b769937828e0171a0fae424949ee3f67ea9927c7311ddd3ed07bf04aeed2c6d2ab0adb24b2bf29857366c3)))
(br 105
(br 143
(pk 8 25 0xfe5ce21158fd07419282c6fe7d4333fe693aa1f54db712a2f4d8e5c5b6579ec7f56a1b3e847082ecf8fe8c442a908abd85276707d7f155849728584367cf30f67e4c0b3b8c9c226fbfb1d97e841eaf06c42832ce57edfd8cf88728562a41cb9854a6db04493fb7f9d17c49e857e5cc1fc42a50f09854c13377661650add03f267ca12cc659eec56e419b695aa4a578a73ac25d8d8162a6daeb9a293a96660d854097431a4cef07fdb585cf64a2127b8cfa6fafa7e927c2a619d0a7431b5f90610c7767ce36b0ac962ece812be9c7f0251f530aa9cdccf6e32bcfaa9ca33cf)
(pk 9 30 0x24fec36d52ac9afa170d906048fe7db60d8855fc64a26fecb9b6e4e9341db5637822124f9de3e9fcdaafa325099cff55b73b6704a75b61f2a6b0114d55b6da6b3bcccdbdfb658433014221e37dac954db657808ff518bad6d0e72e723bb51b9ce9c742bf1735319b0b6d50ee93e5a85cb9b8cfa04684ff2ab6a583c08c1ea927db496b19052b9495657da74d6eeb2fafcd69968415b2f19c7b6b5287189576f1ba07a0eca417150ea9ad5f98a21014992702203757e96c2eb150ca19b5b6abfdf619c65f792b1cc33b65adcf79f92be6d3150ac671d0cca6596bbaac9c82c2bfab0ca4ed5fda861fe73058cd9f087693c1f1bed6a87c755b20c6ef1f6da8c42355ac19818f692b092e6738e597551d9c79395556029335863509dea1df83c54fbeb6d9fc96f616b5543ba77afc0526c249cf633758d6d59787b7187fec93856b5612bc05b6d93bc5f4e6dcf))
(br 98
(br 217
(pk 9 32 0x29f9249de6cfb275ca74361fd49ae67e81a2e7b2c582769b4247caa3c62f926bece65604e4afd5e1deaf6527a4c0572b3b0c2a90db2cad93a5836151acac4c3ea3248fac5b3edfe586bd79fa90d3afb71676e622bc1a5f330f348262f2aa4927cba36036a937bdc4695ab8ada7411dbaec3193abafe1a6ee136e7f046e927cbebbd9045c496578cf3cc2d94732a84b9b09de34ed84e03c2765aa198a983c33fa4c3191d762fbf3ec95b5b21269612bd274e0d8cc33bf61c582141eab3b6db27d93924665fd6967a9c25847c62fed55865649425b4838bc0526d25fe13fb3ece798b9835261f1995ecadb2ba1feceba09c3d9492f7b2baa13462b1af7daab892b3e1b5ca740d7af7317240466daa664e1f10c17e1927f6838a6943fda4c2cc7b45cdb4499efb62cfa61b593a9629b0943b47c2f34928d2d6bec7704ee35f30ca6618d8f14eb567c4283bec96ca1b358fa4a13861f61ba679954cfd331770f64af17)
(pk 9 29 0xc3551592b2a853ac28d04e1173d7223573cadb46ce567d0a995891faa61f977edbfc90e54628946b2b0c67eae4534aa1498ff5992cfb336d1703d43c95782e1b092488604e392feba9d25a433a73edb5526b93a6cc93c9d86550d8d6593ae60925ba5b45415211739273a768fe9fadfec9c43c92e6a30c6b38f83fcc46d1b5fb3e24ece1bb903f42af308275f9fea9f766c32aae41bbabf67c257324c54560bd7323b53aec3dbfd9dafeb61aaff5ebdcc5c9035c5676d5333d770d72b386b31a61c9f49ae65643d42e90fb3e61bf59589d9fa2b32b3f5287d35893167f926d259c51ae6a6c32fb8c0d35ed36a58fea1539a43c0d1cdc6e93f424973a04ea157897662fe65c87df64c6e625f35e93256d259a542b3b0d9d91a5cd864b34a4dc6cfa74fd30f6b643c4f6b120a8101bfb3f49475b893338d9e71b2ba29fb75721cece1cd2d2afb3ec79547cfba717f93a55c359c96dacfa9c5e35ed25d026d998c4cba2add173fb09d4e1f0cf3e2e7e6cf25b69b5a4da0467158d78d7c86cedcc40466696d530d7e19576db6cc2186b8d48613e10d9e158254f8609d4293057672597409591fe5cb480352121e3fafb59e74b55ced0fd536559ccd662f07))
(br 189
(pk 8 21 0x2e9c78b5094e3c2a0fba52c77a50b98f5f0797d5eb32d507757695717bc4c44ce9d6d77cb677d53efc117478547f92749acdb728e9ba4a5daa5309c5374e7806c8629ce853c1b8b682defaa558d613160b15056c60fae58b6d0bb082c63678262e310d53bc7eda9d698ba4ad64e1762d9f56127bd3a55abd9051df5cd1acadd2262c24ec7d1835cd95dd5c81756cf598c9f11da1314a4b27e195655af8435f59f2591a3e331f416b9656d16a3310d5848facf9737db682c1fb20420df5ee62da3fc662633fba8daa2e61f095f416db9391ad96104eb3258d65219fa41b282d72da46af8b8b9bedb7164e8a9f7b16bab181b65fb6115aa32fa7e17ba651e62fdfc45d06d52fd7d73056bed9837b5720aeacf789398b7c97867bcf7b7c7e2a77)
(pk 8 23 0x7c6616b9096d8f5d04ebeb6d9e79cdf3f4253bd24b03e167174a74e3df718eb7231c1bde2b0cd4c6993aa712ea9e136c15d5b32eed389f718bdecf398138fd69235be045d0b0adb5729d2aedaec0ba732c08a974e2a63925849becf0ad8c1fbf9be1a6a9be9de3650bb0b68c61721671ce8ac2e1532a98a30b9311b94cc04e3cf258348977885f7b586ce28c1ed249758cae94ea8fcaa08dd59c93acf0b3d4e6ddf42e4b6dc3))))))
(br 135
(br 119
(br 157
(pk 7 20 0x50893da75b98f5c9383accaf3aae6cce950bf26952bc7d10da6498faa493613d368fa0e2a498f121bcf692b713af2275424e55b97cafe27142baad30b8787f297dbcef0dacd7d2395ed32c62a1774bc16dc22b96175aa93fce2a975a32eacaf05b774ae5b25f0fdd)
(br 115
(pk 5 18 0x15f575905d26f27ac436a154a6eaa7572172fa5cca4f53)
(br 109
(pk 8 30 0xbfd6a9a75938fe9fab341d738ff03443ae71d974a54b95e5ccdf02bbb5c904df0637b2f96ddf2e60b27641c98952cca51e11ccd7d928d2d2e5b3bf268c4938dea59a74adca302bca7fa8589c7374aa674626fa341ffae9737c168d3af0c639ba552112e64354d7535dbde4adc494df63b54ce7e86da62a1548428e50b7d52aaec47ea257d2ad88fd1fee95c8485cef39986e72cd847fb8973748e60beb4539d1e72fb9764cac23186153aa44c831fe88a215ceb97487e34e221894efd5971e706d568cd7532587d630e6f4ef37c533f5d47f91eecab2ebe7d)
(pk 9 28 0xff975092a0dd2398ff53a4bf5b722b711442a187c15a586359845b2aa2f9dfbb36e22d967bacf42795a6f91d8df799dfc939336ef93e4339a2b98904f69b37982110abdee8a2b0b82114d8f583a61c4565c10fb4c06126f29aadea897d68bf296608d501bac6cd967a8db724eeb61e9309de3c190eed465f759ed9cbb17639faf7c645ef04ef3da11e92d261f17acc632a82384367aeb9dda2514cefda08f10c3b7ad0ac965b0f59e534c989219affda9d8eb76a261adc30728c770f7104d3a113fd2e25019de5b5987a0e4c6b977c96eb933ad61b10499709051ceb6525a0e6b733893bb299af05a43092e6b92587b062275093c644ad429b7797d9e27e5ea6d3bd94bc4713cf52ab92d93b758ee9b2fbbd976e6d41c9eeaca31943243213bce237e9882e0854ff6294c9587fa5896ef084ef94a1b5a75b13286c2b1112c63136cbdf1064c769436d26c2bca7e8ebef908421610e27d3085b4ca2b4faa12b6b3b2b5bfdd5365cc3ecac24de8380f28e2b61e476b341d27508db97be3beb3783d46c59b0f138d08b9976e717a6deb3ad84f5b79328495bbcbb97d9d7))))
(br 182
(br 156
(pk 9 28 0x37ee84d99dd41cc549dc843097e7ae4db3d75aeb56ff5773656c9cba6610d2975af865d63b77cb6d312b421b0cdf748ef330367453105e3fe7bbdd4f47b94cfceae93b4f844b1bec9254eb5d26cfb9cd71f751cb2c9db0dd268ae8a473dafe92ad4a6c324b5d269d0184337f6acc420fc6b5d4ef26d72d9fdc6a712b0ed36d49270737cda89b0c4b947f3dccff3add4a92772e90399e652db2cf472126616299766622b3cc55c9fc22ba37f299f5d4a5df49d6cd4e26d437f327ba10d963bb69b5e92a13256ed264d8d997d40da988a58947d843d1ceb554acd72a7936d1eb6835d27f03866e32133eba62ae422c203a9c366d3f0b8d0efebbf8840b6fa4c6bbfa999448fe823d3bf94783d94ee23ce87346ed1e9fc560ef9464edba4688e076de911c3f7bf29b4564763db533e3d79e356265e3c60581b03ab2c22b27bb471e57866d9338956fae2b37731fd8a1240e3c3e0adbfcef90ce96aa63de16cb6577e3444b5619923fdb4eff1995d49135887817c43ee4926ec657b4c558f5d5)
(br 166
(br 192
(pk 8 24 0x2e713b1c924fe83e63a313b1f573dab0d72cfa4d72e29fa7aea2fb3946eb939674764919db167aa16324dba339ba4e9c2616b992b93cf0e5cc27b74314a3b163b3733f49d8e6ba49cc60662762c735aa511dbcccf92eceba499cd8586616bcbae4cf99fabb6463d23f40c3e873cc6966ce316d2e7e539936d24fe254ab0a5db609bd17e79c6014faf32f498aa7d7a659577d5271f51fe0e6dce98496bbb97480cefaa9e8c87b6ee920d73a752a9cc32e0192dd8d)
(br 212
(pk 8 22 0x71331b0e1b6ec4ab735e2aa0e61ef9b6739b30b3f74c37274501a57fcd92b9d2ce3fc67155766dd6dcce8adfa314365aac24eed8e75d7a08906cfd8ae526db1ccab723826aff4c204ef35f3625566d467c796d36c58b71a28c87ef5766616cfd4e7a6dd4e798408e7f12dae90767f994edf28c7a4cc9058e73d5d95971aaf507d1170be70f30eb906399e73f40cf773e610b3d2757444ba66198fa0b316ef2726c3fba3323b3cf4bca70f75654d8df111769d9f699cef4626d8f58ddf5ab29ee8c9b7a238589d7f107b625ca33136ee5d37632f153bce4d93b7ee6564d7998d)
(pk 8 25 0xc5aa97016536ee9945d8b2aba70dae36dd636e4066d00f8cdac27abb9a0eb90125b5c2b95a9fa32657b38fa89d9c952da39757184c22a3a5447753f1821e33844071a32c6897b4045cc27b9e36f318ff870c22927b4bb4b6180e4e0f58cdb069d40928e603badf0e6c35d6d5cba59e4a56406e499926518f54ebaabb649a561234f55768f79f56264a47604cc786df28c92c585db51a661273181b921985ce8bb620e6e813d5f3652c76c065d499b19fe95c8223f8b8b785b40507d19fbac61a3bb36f1b7c3f0f1beb6e3ba5caaf11fdb494db6bceb75e6e261bb1acbadfb9bd30b69c346dd6e97ce4a6bc4a0d1988df51f9b892593aeac346bd4606e4a6cace3b)))
(br 226
(pk 9 24 0x24126f813dd65330ce352e127eb7c7f9778afe8a627a18c126fc682b1bf863e8adc1a936bed87d46aeb5fa9aeaf1879f251edd75039868d0b00fe66b80e18c7c2b74b1cccf8714cc968c833a4b006df4b8481a4710a9c9596348d7e93a6fabcdb6b889b66db7cadc17ed9cc49894ef9895e639884067f74b3e0288bb641b924c938d0b128739f1fb384ee630f80ed76ff1cc7d06bcc853ab18e5c482bb249af1cdd2e2ad456e48df6d9b99ce586b7f96d07068d7ad47d0393b79866f39d2480c0f6f8adfa3f55e173dfd1acac4c7f835c5bfcb0d714d79247257858ebc7e94b3aecdf0592892c4c3e089bf9f092db8b44e3306ff0d18c1612e2bcc825b01ea413ae91d7667d1bc9392731fe363d16b9fe33bdd60887e8604e6603056fe8d75932d4951a18e5ea883d5548e4c51158b086c9c07598480d3a56786aa12bfa013ed993ce12839e87ccc683eb80eb325856fdcf83315f46daf389cc6d8d819874eea97d9)
(br 186
(pk 8 19 0x1232d5d72741a41f8a555b35c6d74cf8cc7d01c335c562c765947346aeaa8731295666561bda4eb7c218d8566fb1dba566199ccc77b228ee9fe314434eb5c3fd98c2b0959d51bf2659ba53abe8435fd1790464dfc22b3b76ce36c9fd549d55d762d75949ba70ba5d85b5240c616a2b0ff7961ac76cf8ee632df23893af559e8d715d7e842c2bfa7e8568385d2eda9d256b96793b9)
(pk 9 31 0x66b56115b856e23b683a55d42e4a1985a4c250bced1a5c7eacf7200e181c974987d1b02f0cbbd26285d7d3cc84453a6cd8b021714d67cdd4af7493b361a2b4bacc21aeb279d26cab6210cb3abdd2cf64ef04424ed66951a49e15c80b0d144c59ee37130e695974d86e18ff4a3f6cc7ef480b0506995aae5816d1b0db9d435d1156762d86cab964e3cacd51ee6af0bb92f7b288acad8606eaa538b66be8367d5cb09078d6788575938562fcf83def2ef2594731145b65b397635b4cc2d42c2b4fb9ac4ea8fd67db6fe99fe29b0d6d4a361b56cda272af24455f42e9761086c9c07d936aaaea599411479870c6333e7e0dab405b3994ff0784e0f3f42b5f47f88ab3a545e223f6ecb60dba47fd997696a76c35264edb76f88838663170deca4d2e3fcc9c0e94af3f4c3e6f5e71950fc3754162555feaaf315f96422580e7271be81b114459f1f456d3101584631c68db27e8bfde655cb2bc2b9d0fc0ac7993c4963eb16f32f1b2bef13f555e63f4e4425795456dff626ce7832aaca5b05afbc4ccd675c24df)))))
(br 105
(br 217
(br 171
(pk 9 29 0x11a7bc4f92b0a8eecce71ca9d68f2e64f610f7ef0f1831a30769c6eb6ce4f26cff0dcf2c958ff053de2a0afa8f3f1ca3ad2e6cc6e2036b87f130531e36d150572a2e0b6496c2cb6b458ed5d641519de214a92a724b1f584be3fdd52ee3740aa8d36cb1160c24b6eb1feb33927ce23fe55d682374e3b5257a84c37eb92b0ce1e15b091a49dec7767cea3ff69ad36dd7bad0da4d2eb55d8c44ae745aed9ad12bf78f854c5724b9a8d36e257b2b5db2214624b61cfb339956a15f5aba3fcbeea5b7f14c8d3f5a621d90d3f91a4235f46b530aadc1f36719824acb630445c953ecb58c7fb09b3d537425fbb243077e3114e82b83b5d265f67c7fbad1f92b04928f84ce1602d2b214b890ed4bed31715076b92b4b8fc16cfae637cb9abc0e3af17cfdd6955aa34137bdc932f135a71baa11ca74cc243e315b0885947e4c67bce4f7d9cc2be754b28c7eb56f83e8683e958d7c9817c40634cfef3db892b753f97dc5044fe867926d9f8cc7bca0ac7dd71e3199574955f7113175a4cfe3980a7f92a3bb2ad8072d4ee2f92dfdad03ed53c27)
(pk 8 25 0x228ff87ad5d848df18ff613fd081df5287de50a4f879773a1fed91dc2736424db1ff42397bcfa0d87819b6c2da3193a18d7d4e2d8be3fd53bbc25b2024bca019cca1198bde6a71ddb4be1f5dc68be82e34fe0323444eb44baa5c7f46384139b4cc6946601c1cc2d698499c11e2609c0dd70cdd4043eed12894ba4cdf1cd3a09c5c7f4b1968c7202c6d3a98042f87d27cc4d76e2476e32deb84879bedb05b3e0716aa11105cff04ed92e60f3371657507cfac24b02a5d4f74032549994ccba3c77859263e03866eb84038cc4ccdb75c8d4b150276c3eeb82c030f1152ae1a7f15b8e64aeb45ef302a4305885be5d92753827c20d6baed8d35dde4b0e6166d18986c22931931d70b2c3d6a956546c1cd7cf84549b082775b3a5d92d272f67))
(br 224
(br 141
(pk 7 26 0x259b9da3a197d90c2e0b28dfc952b728d2ad78cc6667d41cc2736670f324112f3af1fc224b37d6a5b1782c73eb475bae4b05947b577d46bf6e2ef6f19b64b24c665cdb771ed25109fc5ce9e3433ca25646a516eec5e9541c7d3fba9ae138cc15ca0ad39ef5cc98d9d94c49071f0b6f789eb)
(pk 9 25 0x3645ceeccae757d308b87e139844a35adbda931792f5c9d024d999ae139b23f425d8b83946cf150b29ae661fae6cec3e3c3d78584afa4bd7012e61f199af847d156e13a9ce45190d256e4b3b1deec82051c8fc2e6c84ea7eb35ca1e33f9de30ebf1758fa4a84ecbef17609cd94a25a1389793f5daf2743f6cebb69c6ece2ef38a87ad0e46353f532b0f80c68d6878dbd6aed99e846cebf54a973ae66fb6c5c10f81c24d970eb93a3dd66f8e68d5d87d7c03b58536a1b6e97714fe519f43c09ccc6264b67cd786b21bdb04551b6e1d72ec6bdbc8c45c8d1eb991a3e3fbf47bf689b189aee8c3db71ae313ea7f67c83ce907f9a28225e25c69af2e1f1de16241f01058bc67d6a62876dd6b8c071f54ee2eb4bbcc965b198785c11f2e60f5fba1ef2986d07119305eeb278403f5a2535936a59b7957d0f97d0ad26bb9927cc56dc15ce2623ea7442eb493b86928db2624961fd703b1b785be3bdd8249b8d32ee9aed687c7266eb15))
(br 203
(br 113
(pk 4 10 0xf7863e3aada5dec84ad4ebd4eba2f)
(br 204
(pk 7 20 0xaa0777e51fe4b057b454150332aed7c6bd50172467426bd9c09da5e287761382abb36f24720304ea3ea71236abac82c2239676f78bd4203725fc1501ee8d7115daea4c13b0acf3a5da79ae19cea357595263c6b5463187fb3d399e2e69eb3aa8542631)
(br 100
(pk 6 15 0xbbc4175f287facb18a74d74acda072edaa5c11932eb6b5cf3f19ae29e501d425f462ba3e5550c2fd76518cca46213f519622ea5f4aad6ec035da7)
(pk 9 30 0x2e784e3332585c05266501ed24305ec8a6e282c2e36550392633150ccaf0280a4c82df03f8cb9b27d3abe80ec24c6f35dbd794c664f67854afd70d69bd3ab3805260afeda1f78c1f425561d70560b08655cfec9ef4aa353c9d04ee35388a335db6892add3a81cb3e79b26bd50be34d6956eb3c244f03c6271b5cd7aa2a15f547d388deb73f5f75c978d3ace8be0729ce601d3a2a6b8b955854c4de5333082e73ba4a8cd75670af191a7503e78af00e942fc92ce0ed3cd64ba116b86314c1e66228e693314968d842ddbe6b8aa9d2e020aed032e082fb22b7378540d636ff0d9fa019081576068a8c5bfc2a5cd21859267337c33f542a1624aaa6be9426bd549cea34ea4a2988ac1588436e484abca7973ab297d98d67018a65cdb2e29304c2abb11442113157dd74ba74249303e1137ae5e4eb0ca8ab8442578786cc22b250ba9ee9aeaa530935c56965529a31018a7d436a106d7c2181084a63f6c8a6f3c2263e23f9cc55d74b0fa03ba29a78ff6aa70ff37262593726259e9704aecc9039d4ac98a9d5392d74542280fc65db27c09705af))))
(pk 8 23 0x12e35a3bb684ba807c2616d2b7719d496cf266d2f4ab283f74ba426d4b12d5e01c785dc54ae31142b35a6d9d75b2b2bcc50c69736c9827131109b4c54b0964c0e611f3097eb8ba2b378484ed5d97c77e536aadc218d04dd1b456dff84165cf2b32b613f0fb66218b959c67fc518792ca647f10928e4fd4d98a5784bd7b31b8dae6634b731cfa746f243cac36dacfa74b98fc98c1657acc4643e070d643667c2d85b4dbc61f1993094c2feaf084565cc62cbad425158440e0ac3662f19af262e73a37a9b5e0acd338acf255e2add7ca6df2ceda15b9262f5d5))))
(br 203
(br 98
(br 63
(pk 8 25 0xff55d22b70963b1cd8b00e056610c06748080d5e3e8af4b199554db44b1a0fd91fad70863e899c2ee905683298cdb70ce20adc7ae6bd09afb464aa66cad67469671215369bd2c2194e430275531404af0184353806a73a1dd676d65193749da706c54d767aea9d469d6d29e1946bac36d468c9ad67ad686938c5749552ca6d750cb5da335dcf87f3f298485614f5c6cbbb4ea2a971d40d3e1)
(br 243
(pk 8 35 0x55e94e8852181ada023f0dbc0732f98272af0d2d46c426bd987357a9d2e2f74ae4cc6154a5d4ba595448ff3adacf8ac5dab840684a74cc75ab1a2af48eb70ab0c27d21b989b6b0808cc0d5868aa7198b861e2f53b16ba35eaf6565f67c56e2ba51ab96de626b8492d85e7939866dd7d930b0db24b19b6f24b3b3ed94eb0983d70da35188afbaa712408540cced93a4379a7573264e88620d2602d71997adc96dac9de6a650c36031ccaf1dcbe8d19849b386a700a98fe1e713a79d0bd6e06e91b6717008bfae267610ad6714ee46f59f6843285d2af0afaa038c629891f)
(pk 8 19 0x6c8df557496152a8f8a62421038c3d9da550901f48de6bd3af308603c251dc9b4a612033faac68ea04ea7fb2a9c56551dd9e1b01ad4299dc610dd2af38d56bc5c135c0dd2170cc48078d08604e033a51a871609c235ec2138601ed35dd208607b3660ceeb2855553a1f598c0d7f6782b4e6db332a74331265b305754c3d9106af32d540f192657acd2c3312d5eaa7f01d3b1a7338c035d890ae5672402069276b8f9c57e897010c7c5578d7aa4b6bc1f3f54c03b206ca6b949cb38facdae6df32bdd2d90345c77ece496b9aea6ba03b0b9206b647d5590cd90f299bd3c1b3675c6bd5ef35de56658aeff)))
(br 84
(pk 9 24 0x8943ebaa128d611d526473251bc5fd6ac5e0dc4d7aa75cebc177cfe55718c63fc251a3c1f72557503b6807cf12e9c55e20899ba552af18cc735d37d7d37b92a73a8b9c70b6ae4170384a3728d71e5e0d7dce49026f8fd435cc5e60b5193b2625129724d86ab5c3f3307cfde4a989daa710b1f9bd7465939bee4afa820cc33cac58592ca655d701d267bc7e3e29ae7925d8bdc62454e3e30ae2cdf5cb31b3c7d4e9bcfd10b3e159fc158138abc9397652e4cca3d738d94727e87cde0b20845c95ab4c4ad19992657faa4866fba5e653090592a9cd6878bc7d67d84fe29dc8952d54671b67044efad5d754aac51faebd2e65c2e937c75e6671b102dae474eaccdff35c8ad0ab792e3359db2240af8c64df01de6a7378c609da710932dd598b86fd52aec9f83dc69775be8bb3353c3)
(pk 8 24 0x64e0387d74b38c36aa604a37989253085ae4c2cb59e5caf0fe07b330986cf0c12062cdfdc7ae27ba6a83e9661993b22ced526d75c8f29cb3ca0253e1027aa0382374a76b47f9ef4f15b7660d7c65babb412e97813f194ea329c0ed9555d61daa4e71076c327b2d8b17aea9c5cc79be0f4b00d9cd91f2e8a87f0ec65e1f19c67f97d9576a8be0db28456ae26a7cef0af13be82f78bc5f51ed1fd865c4fa7568ace222390935ae4bfae43eda77aea3117847b5c59c4f06e84e6caa95a1ec3765d81cc209c8e326b43f465afbcbe2fe5d09b5ae1fe100bf8ff9424cb1f06d2cf3413a29793f3c1f2febdec2ca1f678105807153f8e97fb30f3a4055e656d5ad9ca1d93681804ff2e77d18b0d58d)))
(br 78
(pk 0 0 0x0)
(br 210
(br 98
(pk 8 30 0xafe9710f03848af08dd66319898a88aa182b9f77dcc57e76cac5ae42eb382a77a7708bc719437faa9d0b88a0f554a2f33bc583d5e9565d72a86cab67043c2b13231a71d283151dede71abf68da1b24ec290c56cfb31a348e9d3e82b33b3176909aeb9653795ecec376667dd2da1ec586d7209d759863236ce961787f4ae3ae6f4ba9c13c64b2fa3417dabaa638a3bd4624425785603ebe78cef5c2b714beca2292cfd5980e2ef8dae1f54af32cd7b399e2a1e5f38aa62f2c6aa524d542ac1accaf01c8da15644a6f64e677d22f61ba1c53f4ab3d19676b8c63e3be7f44b94d69de0aab24edc3477bbec567cbb84a632b34eae5d217c3)
(pk 9 24 0x53e47aab91be15c25787ccb32518a71a4694e75c9655992c3e53e10781c57dd0bc9572e95d59b0e19c4af67a4dc6334228e7407095d61a84a6c22f196bc4b2e61f2fbac9be58a98dfcceb3a5d74112f6762e7867590b7f1733ce4bb2cf4e1ef0552cce50a38260f2dcbb3fcfe2b03495a54c91ddb58b678ff4328665e092c7f8d15f75833a409c563f88f6e8abacfcb1dfaa824eaa9fde08738320a378cbb25d97c6baef0ec3901c6115e2d9e07c9ae64b173ba2d8723ea88d4ecb55355bb07947d157ca733d4f29c4bea130dd77d9fe08be2a8585c19325afa53e2076e399cccedf3a463309875ecefead186076112701d87a2967cf24d2f1a57accb313bd71f19f1a5f4b12707f4507fafaa3f554e29da5ee8cbae1f01c16da6b92f3d74df59b0f8265b3cb6783c45e97a1143551a17a5b3c536baaae60c63e35a8d9333cff2c43b7f3f))
(br 185
(pk 8 24 0x243e0c694ef6dd75cb063991d85f6720a9d1a1fcc6277c47f00ca718810bc536bb3e038c64c6bcdfd261998ea5dc3115c9ed2e335d84c61386038b027c52618c13b2e59961f579743b9ae7f82f878b1f9c5745530c609cea5b6b87d75fc5d77e500ce96ddba735d5e7d16c7e90d6aa3715d24b28275f0270dd6ae43f486fe3349b687c547f04e1f54d26d74ab69d72d86336633dd5)
(br 215
(pk 8 22 0x3659e210a92ca66c8adae1f2bc24d709c036a750f81c01fa8f0423b8ffb52d9ef09db24b46354d9ca01db403f5b92d40cf4e1e1508dce4b663067dbb2a538db738f299716b967999b6c32f05f15816c9836db640c3e4a01ed04e1208b0609ea89403f4b695ed6a5c1f618b9725b332aa5b2dd24cb3ed75a17462b50a8492a740709897ae59f286eaa8b5111e49d38135f2e8062f94176dd98d)
(pk 9 26 0x97413b2a74ccaf175dfb61ad1581c7bd725877a5d5234525f4ae7109c586f7854a6d70896a038f59d943fcf2cf4e62d77a4aa962f9516701e53faa80f1a2575d542192c0436bb2487d1bb200eaa2b15b98a47254cca10a9cc7e59c7c03d92cf4e97317b4a60f5de9008cc0d1705f5ce487d674e80daa5307abc8c45596e725995b634673e8cd3a2ff2c35cc593bd78adc5c8ac6c93e2171526b38a9331d9cbfdef17adc1a1cdd79753a02925cb6b5d1a03aa4fa2ee4815a51f4425dcec25af2ea580d04e1ecab5724040f06b79ae420ae3104ed04c98de975433151b45d726b81db29d7272b0bfc7f62c3cb7ae04e06ce837040b9899aed79b39e097e80d19b65bcda2ab9030cd726f4c619a2b6b28185c4a629f56260692c93b56180afea9c867194d46628e62f53b6e170ac1b5ac992c4bca6565aec96150f856ba665dc583fb24981c939d276ce0ced70c77aa86dd2c58cc3f5c03725b2cc6d72eccc964e80e2b59c03a7298318f8ef034c51092c66cc6942b7096c9782b2bd54e63fc9ed86601a07b6d759c96534984f9f)))))))))
(br 125
(br 143
(br 117
(pk 6 19 0x712e52ae66d4c05159bcd65ce1994f602e629bda6d57ba4150b3d14e5ce32cfb5726b75aba7b05b6586b574e7c6f81805732cedb84c5d98d302c25ccf5b24ada07)
(pk 9 26 0x4b8ef979679f1fd9dc5851888546b3db0101d565cb5937b4154900ace771c767c30fc2aeae24a8c5662f0ceefe58a9e3428e3259cd62f4f1665347ff8ab3bbd0088381da7559d2a7b6d01b2c9ecf85e7b7123b70d014abddb059b67a031cc4569bcdff3db3ea1c20db580454699795ec2cf82de6a302b2db4d774ba947a509bfb60ed464f029242ab54aae87c165cd85fc30f544fbe50db6db6638c54f5b6ba3dda07033b6f494cbb3ab2ce4bc3110f76806e59657972d36d25b38a721895272e6751e810b00ae40cb3914da4b36abdb2b9019fc144f038a7840546249c42da839b99924ec9ecb710fb0ed859cfcf64101b8ccc3ec20fa501c6483ab02406f43ee24ec2a5301c7ada048f421993f0c7a5320e19edb39a787367534c56ccc329aac16ea5cc0759f9807ffe50df20e364d9bea6d32e65e151be82dae30085844777fc41b3055ff59a6d3d9f12ddf2bdd2c203b6973f338c14e2d6c35581dc0f19d66c83a0b8a861df3e41cc8823e65f31ad730be85ffb385e938b))
(br 157
(pk 7 24 0xd33da4324e39acd2a0b1995e173c3c222b68672e4b93c22da578fa1b4a4dec8bb4e4f0277c7c69cbb0eb8a73fbdeeb42295c38518767e659b16e3ab25e845cffe2e61f1ccdf67db6028575256519bd)
(br 115
(pk 9 29 0x6b7659de95090a9c473d7a2ac664a8677a8d2b071cd189a6b60ab2cb69e2289b5b6bc585e0a653b845b6f342952023a6a63915f428c5d61fc2856330e7b453ca01e30448a5e0f80b2b58c8374855ac5b428af03c4e3299edd6337141c85cb9f2a53d2c0d97a84c90580cb9b085cf2b5ffc02cdf2541c83336672265cc7f59f32716338a66b7fc7702b4e5c6b19814ea851143338e5c2e95c9be35e9bad25adb6f0c2f1996cb98b6d6c34bb3e9b7fcfff9b6d870642895b6155f5959d53625393d854153cee57d3df11ef3edb6569637c940c6f90e98b6939f3b8abc851cb8cf6e9619bc831f4062b76b12cb8f0728541b4abbcb9e926c5649d9f37906b501e2c75255342906034b812e790c69e1ec8c3856dae6650b25f0984df79b4ce624ac2026fb3b850580f68e253254b1fa7)
(pk 9 30 0xdac36ba5ba40b334a895334f1ebd8ca9f8b1ebcd731eb16a977c064b96258f9539f30d247bb63f8cdd6051f8c9eace5b970c869e529b5a140bc6490187db67b2165d9f4d997ac94fe25089071bfb4952db69575199fd2ef68c6df1a5ecc5e3ae2fad9d6c9d9250717815b73d9ae945b330bfad77d0a6b8ce5c2f4ba3a0b292e2fa1518974f6b441b32cdfdb629966b67f4b92fb4c3d725fad0284266493f316cf8cc7edb10acc923e0475c72a920d9f559fdb683ba8bdee110742ed4a8ff279eacd94fe04ef8c3db049975ada195ccf43e0209b330cb91c7f4636f0d8b6d05b095e5cdd6b988265d9d80dde59f88534b1530acc2b2a4b978015301e2ca3c325c874e02f6ba4feb95585e23bc5b0f5c3e38a7925963238ebad8d7869524e6ba14bd6a059f9c78d8312d48d6b983f3650e1b3316c342a6d855210d830fa0cc3cf8164a74d9e98d34dbacf6e27ae068facb719f3d0cc30a10cd742bbf9f749ac47a138ea485b39734d2e6f2dbfec34b21496b554baa5cda36f469a5ed877613d2e61101b8db6044b42b090a021f69a5a7d9))))
(br 120
(br 205
(br 105
(pk 8 27 0x17594034994d437bc15b5ae7b38eac5efb0569c13fbdb76501c4249a575ac23f0b99496a6589b09cc558eb6d6e8557e225dcaefd989368da191af65a978ca0511156f6ae4b4c820ec7eefbdeab7f00c2b4ed729d7e03fd822fd86d849406ba13b5e00daf9734d1a661522ad797eec1e1702a86eb4962f5d71b5cbaa6b577cab3353bec1e13a5d76646dd2cf7b2877b54ebad0ff40a83a748277867ba3faabf0bdecba077d9f74e334b8a3aa054457e4b1a174997db55648666fb12f2a5c2655dd8ca66a601d742728dc7ae832d43ca3a7eb)
(br 161
(pk 7 29 0xfe2211033f92c688af7bc16bb0c963375a25edce3ab00f7e4ac64baa63f38e5c7974664fca79c559f5bbfb8cebd1c60aab8ee8ef8c57ecadb8ccbc1ec346b8d070de0c2aa3992c30da35363f25afcbce625eaeece301faddf)
(br 98
(pk 8 26 0x289d4ea9031980ee35d84595431dcbb4601c1d83fb35accdb4a1f19866a769a4c8ea64b29e5c0750c19df9f775b29d01f163ccb5d84546ca7325f6e60de71b7f601e2fbe4b92e67ae36cf61eb90d9ac0c2ec297468cc96d7c30e64b928146546eb5863c82caef9e73d94d83f79757c333060349c68e6ef92d6279c545f81814c50d8076535aa34a5a8ab0def3db09de79c732d4bd76ef91ea8e2601dfb6dd0abde0f8d6bb0ca69e0ccc593d4f7ea36c80e4b1e3997cf3bec27)
(pk 9 34 0x7d263c53a319a75d609dae399e73bc076129f0c820f4bd51831e7f17bac837419bac7ef7a36acaa2dd8b7bc478d364271e00f8d1a73037040ee9b74e17478192a99b616f5403bac591a2a7482b831f07eb85ba980696ecac5b270acf639a9eac0196ed7da60fbe2264e960288e176d60da673733d94c65d7ef79ca7550cc695673258954c0355e31040b748d62d4edb2092d75461529868a79c336baadf98b5394f1a4b3ce2b6e94ea6ab069748dab04ee3538362a4b62c2df27a9306333cfdf19f4c05107a72fc2ae31ecef060faa79c39a634b97cee4f0cccc8ecb20aecef7bd9706530a97d7e9d096c83456d2bc57a5b5fec3611ec972e037830686694a64b61d32e6745d712f6aca5f5f9ec55c6bed85d6ca6f32dd035dd50cca7c1f7cefb0c66d3553995647651982775aeb8cbef78a72edbbce53d98965daad74f2ad558b07eb9770d62b31ccf38475f20bd78e5cc4218cafd74ab6be2d772ed312878a83fbe6bacc27758734e776b))))
(br 185
(pk 8 35 0x4bd5548969e34b664e5e1f6cd72176db826eb45ef42b5602e9da09532ac284753d5b6e1fae6025395234cd7e42eb8f54e3d3fbdfd885aa4aa7db2152aaafb838531eead5b693c04b683e1853aa936d2d93c0507699fcab7b943825554a868d21769e8899d80c2aa1b6cb6a329d3822c317006165ca7cb745b1104d724aee09ead433b4db6e8bc072bc3e936bb6df6aa3314f2b6e3d5ac6aec0aa1acc8eef962a727b5da67af6f7cd8a64edd5384e5382e2197f2eb9c4bbed52e91cbbe110302928be8617eb8ee35a6f0ca729d04218bd86da3377eacc32e6da1ad7353549e72bde61f1dc53d325ba30d4eec3bf87369f8b)
(br 195
(pk 9 36 0x24de8fc2e3923acd62db75a8c1e8197ce7abe29be210adad3adb35e0ecb0b7b132c29953d363da3aab90ccd63aea9e726139a68e5519c3bf4973c2937d69738dae5b6070f40ff655d985ceb0dec8f086022fcb9542b7bc7eb323ad5a7b4abdb9f63d1e02e959a0eefaedd6854abf835b96a8436d905b566bba19941e07a71061ef35f42e535c84a8cfeeb41d36b30031f4e9519aa907a3db016be1954978514f690b66db19b0d3683844f5f65e4ba9c070135845b6ca3b9ea15de28c7b0c5eaa9626c7aec3653651df86667655dad58301a300d04534f03fde7b039a62b8b36d9572557b0fadb79a6da6a608ad408222e20c2e33e916abfb41b7481c09b2fd8038f05e66036afb6dc58b51fa071e19e14328f530117e183e0ff495ecec06194db6d870a1c813d30d05b69cd32bc6609cbdd1e9527a4187b54c8430476ee93fbad7db0603857d59736d994333065eaf88f2b566dc5f5ad59fc0ad375a3cd32f1fe0e01b4e9c6b5385e3f0c61ba47aa9ec5e5f3d3bdb750db66c3308dd2e42f7f61ad5b2ab8514edba8cf493e5a84cf617bac323bdeaa04ab0574d86038b8d)
(br 98
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 200
(br 210
(pk 6 22 0x17de8fea9f726c188421ae42e06b162feaf815f3f49f7cc57d096d0a8f38e74c1bced8651a149386d7d10aac2e5f5fae5f6e929cd3ba62aac93c59bdad86a6b3)
(pk 9 28 0x29ca1ae8f0a78307ec6edaeaa85db4ca114cd4c8d62bdea70cf1619a3554aca9d26f7b162b0306d2f4cbf0a80e49f01accbf8d2630863ebac13b3b19ba5b58b7bc09554ec1acc13bad9dba43dcc556770cd5599f0cbe4f07e55e34aae7258c96c14038b5d3077ebb04eb31565dc3057dace9cab0d149d69926063c2a5f278e62a765c3279957c24f858a8495e0aea94f56d33b9751ab11cacdb47e411cc057e15619d2be698ce5b94e029a6642acb2fc06beb57317497eaf16b547dd498a702c3daf7907c59b40e6db31efab5622d638988904053a5f1b5d6dc659526174a91d8e60222a7427328454c41c27fb3be159921df8c66acbbd60f7d905df324ef5fa7472a197c1e13bd853ba5f7bc3d2c2119bef272aed082962a71dd8bcda0380d769c113d96b4e55dd977b7519567e0a97872a7331af471bd2ac95655fd51eb377cb60f2f7823d7f36e187f46d4e5307a58b6ca7329fac7a9e46a54091a4ef6e1fd61b4c1329904966b72d6aafeb6e1519bad7e9565015957e03a9c79956ccb46089b72e58116b75f044829f741fef85))
(pk 8 20 0x1fb54b6a71e71b748b717b4ce6d71a7540ad74ea9df6da12a635c66b3d3cce60cc3a746c2926535f845b2e9086ba2dd1a473dedcc7833c1b4c5471d50f6d6b94f3b30dad266f5cdae15214494df610a0e93aae92bd9d9fa4994febf8a330329db42fc30150a30594bc2a65e98cdd29dfcc9c0abb1780f1662fde5d09c08c9d0bef07a1576eb5d5685d3c038fc5e42d391b75d60bd3e53e6406656d7dfbc0f49b8f2a86eb0b999ef3fbec2180732415d09cf7a782a55bddbd)))))))
(br 115
(br 195
(br 117
(pk 7 34 0x1e7c5d42e83aa59f328f07d4cec586d8641a433f595b272e4ee4f34fa4de656e927690cfd37cd3536b195c5e70aaf00858af5caa49d86d1a1290c162b12f65cc4023e010387341c249db2720ce91fdb06db6c329fd9a653da21425d54d2efbc211aca06143f3b0d7fe63549de6d835f613866df48fa7aa1a34d3c2da839ad8b0ba5d2182caf03)
(br 159
(pk 4 12 0x6b15bcd7d7484dff69a14af6c92c0653)
(br 111
(pk 8 29 0x90eab279b35b9adb2150adb74293c33a55728d619f6061736d4c647f8890be0bad13d2c9b330c1d3e0a199b0ccfc96cb054a63e0f9fac18c94cad04c75aa60a5bbcc5a8a9dc6f851acd6a856bc44de19ad0b9393642f14f2e51baffca0194c29888ffaa4b5f4538d106cac9c360b4eb6ccc0fa98bbd14c3be526c0e3f3a76e01ed417c9db21f2e7aba60d7945e1b41ccd426bc065acd95ee90fb653aa908866a66dfec1b038a667162e7aa016d46b7117827b20f9598cfc2e3eb5fe5aca91d9a606c592c1bb95f427)
(pk 9 26 0x3895ed6b50da9ad413c3aaa19ed46052a992d5574c4f3958a84be2a72f59d4fce393843b71a76a32eb41c2a5d6e6b21af04c94ab2baa85478b32f992193d85425f58a6c7f4363fdb4efffa145362df619618237262c2c7e95f0af37dda9f7b48d42becf69633fd27b20ea83995f8b42b893fc11b7a11902a867e0f82ea94b619d56ba642edce20b9406e170cf6daa188ae23341c57a5823b7db2a5c7fe3f5d6b65ff0b867325863f60cd3b5eb2f0457d1fac472a169bccbe1fb2b6e3fd014e5d67b12f8979543ef30281dff7f0e2f6391f52a3fd9490d9275a15a86d3a4b09aa1708afa1390a3240a6da34de50dbac4111044e46515715ce49df6f37580c3386cff0b8538d1b7964de54b552bfe844a8ace89da109c0ba552c83d4cba19a6956dd36c9f095486c2a9d2785c067153ff82285c0e236a4457c1f01557ddabd))))
(br 185
(br 117
(pk 7 25 0x5f8d7d7aa8c0c53e3f6b98ee056766f95a158851a2982c54fb7a1badd062e7c61490c04fa04fd80ed0a7c5e6dfecacdf0964fbab6aff4cdae20709df35f54cde60931b98b3e159a606cadf72e3cc547ccec06dac5ec8d6ea6fafd5e09db)
(pk 9 35 0x4501b989271bf0b867183a6d7e0aa79b675e1dce6d367d95b288a41aa6735a5ef316eab06b9107b78617bd90a2fa18d34191d95edb67d7205a906e34530dc1cc1ce9b69e2275429995595b6332762b710906e3f6045ed436dc66e24dc6a7768ca5ff12786eaffcca6565514c49cfd6cdf970d4365987d21b4eb6ecfbec114f46b58220e6d6cacd79ee62b723b044d653058adc8ec2fcb0d811affe9d00f4c6bd91f45b3327e185b0adac3ecfae57e57f17db68b8e355b6eb5430d8e5d4bea91fed42e6d02113ceafc66f40b9b5814e216855cb4db639c3279eadb3b2fbfe653d42c69ffda6d0b987f88939993b0993db62a7b0086d72b9d1a39676f341d428523b2bda6db0f913028fcf444127c35b70d7310db69c635b21f3dbfe4efad7d81cda7ac37497e3bdac898147274503a850a7f652bc8ecf6224f6dbec66a19fe010dcb8039711490c97c37d94db212d601a76e90d97346afada476838539ba9208b64be59be411905b297820e6c0a5cee61f9907112a7fe578052e657c4976b40608df8eecb6d6ce98d626dad6cc3ff8a70708a78578100a980e3f8b2fc127b16995e0b3d2867e7b6564eca18df169880aebc23549e9d0162c27))
(br 159
(pk 0 0 0x0)
(br 200
(br 117
(pk 7 21 0x37865b20f467b1ecee02f25946b61f50fe8c81632d6724ebd02f3009ad72259cc5b998d0a15982838ff6c32063b8722a6529aa4066b6d9ec4bea0ba6014692702e140e0846b159af084b76763fa028bdc520c28179f489603da34c0833990cf508e2c1cd2c0552cac5abc1fed8f0ee9efb)
(pk 9 35 0x110047b5446d41d95fe588761590d04d46b61523b276ee0b338675aa55f6a96dc82cbe30722215051422dd2adb9078cbe96724cc19daad2d7161971a26104457d61afc3baf848cc069e2f9d261815562ed4e3d317d2c55069576f69a6aff06cccf65e751799742bfca3f8bc64fb5bcd072c444cb0a64116498bbf508725182bd2c6be029eaadc022dc2617ac41321a052add04116d010ec9ea61c13d07660853c379c0758cea61b68a70a22eb3d320296c77ca1ec82223bb247a2f15006b615bf00d3c03b412d93ce4262980cd64f58cf57dfa19836e92d81408eb9611c58ca67862fa7986777fde662d94f47771b6e9807f674b0c0e2e2da844535854f643482608ee2d8a7a612152f8b6af0c1aa2f35a59043b97d938bec665c1c559ddafb11029f96a015362cf6db4e8537b55c6c4e05588fdd2139540b034e95e56996e311393940515055fa7b0fdcb83046841b16a2209d519af8110ecc8be09d2c35b4d42cb74999a6f45caab1676c325b2d0a15699f8e3030ce1a63460ac4f950a0980a69ed86dab77dae48ec2e4b0762225e671fa986601a9844072bf163299a78f))
(pk 9 27 0x1d4f4450953994793b02fd8fac30e70a108ff88a49d733ae1814b6a6c582e98d1af9c1342cacfd6b215af06dc5d3037d2af368562a190d3caa6a13d099d52532762ad609c7142673d94c5ac228a87dcda67ce536585c1a61e56277423d9d8ca3e14ca5e15ba4cc0dfd8ad6b030e30aa746b5b68d606f9c0a2f69ec8453a4a6cb1cc15dfe9866054ea431514e6b3a727f88e5a62be8fe9dc6b1132854d353089ece99d24e15f5327da32b6588ba71a751ae35e8158d1b1fa6f1c8feaa4c3170d856e94c60ab059d8d6060b9ed09188cc1310ba57f53a1132599c49c66034e844c90d82b681b2f8d0b77a0e5824696e2b0a298c9d4de86c7c090a7f58c42e90f263509ac720569b2c0fb57fd21a3f658ee153f9966f5fbd0efc629b68e40ae35b1b27ee2d08b6a13730a9fc8990d04d52cb0f0ec44da3bb4cfaff884e66b429eafd9664a5422dad969931aa43ce2d948611057690d3ad1e4c6771a7c43cff07da986a6324a96da308a556a05208fca643543c63580996ecb1eb1a9f79bfe7ade1fbde50f7d7b89a6e280ac66f6270938d4b2cfcc4e2271d909c099c56a5b088e4256356a7d5)))))
(br 110
(br 185
(pk 8 34 0x14c065c5e6b37d98c7b3ed39de1b23b6405213d51bde5f6b85555429b618f4a64292b959f2e632027b2540e0cd5d4d38f72e1075354e285aaf3226b32f8d6f15cb0f2b89885a7b51281d2e4eda6702b6efe5384fd90a657f29fed552e020393b83995f6efa8573855d21b5894eb3589edd2a9cfb0d83208cae4dcdb76d8fe0a5e7da86d602805f66b50db6ab2a2f2fcd804abc7a865eaef963c349855fd52ab1736b3de95836d80a851e342fbf0bcdb015561bc1109ad568f670bd4eb63edee5986db6d59b29e8712f0fbfac5b7618eedadb1d78e5659ae34c3fb5f92efb3d46d4986f6d73737bc6314e7af69b17808632da0e8559c44107563566b3b0c0a854b99827)
(br 190
(pk 9 28 0x1ead41a7efabc7674aae41fd4041de37ecf67784297a3bfacc71fd8e8a3dc773b2c270273edc6d3aaeb0285409f3e85a19efd90550aaaeb039739968e853dab07a275da6532ce3bfd83c0ee2ab2d854046bd564158d2a55b5ba83dbe55f59ef55b8e98d7f6b3d52ad98b38f853bc19c930f8211f6735e55e99ef509ad4992746837a28478aae4198f55ea3d038126f8e63e9fba683bbeb92e6c9e1485b3018d012468fab41cb75764236147becbc2fd375aabf01c7bf656ae5aeb534e14c10be84823da35485f6602eb2db8bfe5157c67184ecb4a92ba96ad950c73afd46a142a0ef04a309c79aeb60207d5d99a6fbe9178887bdec68cc65d5665b7da853a120abf4ab6b49d8145e778636ca8c8ee3b424d4c3e023b88e2a67c1410b4d4cfd19da02a173b8d07f12fcb6db3aea3ed4c1502f6d9a7005853a9ac6ba902252fa74a9a62fb3173eb2cfedc6cb14c78b9d59d5070f34d67ab75d507b4c4203b2742a34db4fb23dace399de19d2a83ba8bc1ecb1ae32d8b7d6662cfa64699b3b2e6318ffaf86167fb02a14425b2bda633a33bd9da542ada02b33daa9fcff)
(pk 9 31 0x2a842ab03da97c7f9ad5cb6c7a84ab3a3da1a1403ed41da69b2ae18936bd5ec86304d1acc0b81c08c3a7970738f65b8ac526055c8e69d7829733021aa038ee60bbeb5238f1919b2b6e127aeb0c67f6d6536a30454ef6979507b652e9661bbcc32f12e31b28c4f95d23c65a3a72aca9543d4ecb867db0c5eaa2255abb38f46bf9b273ded66bc1c9b13ebe973a6f4c138ec6b49f24cfab386cd335bcd7d41fa4d790c199de746f807335f06d3b72758b807cf972963c0566a73bc270ffa66f7d8b92f029ed5e0a8f955367732a99f68509298ee931cef47f9d08557acf294d261bab2e4e953c330dac49e5038de4194d832bc9b10796e4be9d7480b56779976e410cee22bc074da75e8f6862f3301329e986fe9724ead7d65690cfd6c84b98b3b32c2994095766c9cd3e914dbc9503beccfabc29bd358f92aa938a5a4cf677a70a6cec53b54990aa3a190a669def4d94e072ad1db714f56f6cb1feed8d)))
(br 82
(pk 0 0 0x0)
(br 105
(br 167
(pk 0 0 0x0)
(br 179
(pk 7 27 0x15483beda6935ce6b4aad5d5678d38e35c52a171cd842dd65b0da146338d1b3a554abf3d9de6b81d8ec7f97db6da1de54e532542174e885b585f6161de6b4c9e3757d81cca1efb9500e948239c1e54b0d9ce3aa4ae980b534a93327718fa22aa8263bb6855fa3311c883030d9ebdac0b03c685dbdb2a85b584ef0b7d8e720f5a05dfd58bc077772e9b)
(br 169
(pk 5 22 0x83d573165632c9c8342bedb6356708b3a33f1b5229f51fd32749d6a038631fe4aa7)
(br 137
(pk 6 25 0x14677dc469e532a99bc771e498d943b563baa09e32ce2198554af7d8595e1588ae62c9cd786d6750f9b92be91d85d07699fe5f1af479f0b9fdce8c356fdb26b01)
(br 190
(br 117
(pk 6 19 0xf6299ed73b69af53930cda926dcd99d7e958d38c0db21c81c2a254ea0e6b6c80d7e57c28070251f11efa88dfb2f)
(br 177
(pk 0 0 0x0)
(br 124
(pk 4 6 0xcb27b6add95258f2d193d96eb)
(br 143
(pk 9 23 0x9e1e6ffdaa9af095d541b2d9395ec215ca3fddfbdd56777d0711442c22671ac8556ba604343cf8fb69bde7dc1f2b6e95751e0f0ec93cb19e309e3efdf94785de61f1965b0baafd4318c1e37301bcfec4338c3c9386c132e6c22f6dc947d85023273a7bdac8503b682a1953a185445667115d963a1046ce1e2abbe4aa6fe718c605f2a1a0ad4893cb7380621b6e9d027ed64e1e31335e39e571c2afc5e03ffc2141cef1f5436dd842e4a1f59c03ed7524e75f6bb3b822658437632d901ed1dcaa132ab5e54973f1affde54ca8720310afca6454e82271d5850d7d5ea5571a4cfa00623262185cda5cd267f019affb3681c4129b695e1f1f59655f79552b00db26bc772ff34fa96b269f9926d94afb24f2701caa5ce3131cc94af8532d0d28610d9c5c4ac3e9379855c6bb58d96b9e5ab)
(pk 8 28 0x27493898ae777c731dc29b5a7406c210c730dffdd61deac533646c89d706f0a74071fa4569854123e01d4fff6967bf38f3e7af10aeb6fad40abf45639c8695603909b68d07e324c85b9c7801fafab51a778a6566f0db8a215dcc5e9dd92cefe6ba4c71d5ec9bd6e69a4c0e931335d4c9efb7180f524f15b8451f616ff37927daefb6524e9325669b7c24cc6a60af3bda02b68c6215b7de4f0321a09099d4dfffe38e510755f1835b947f14eaffdeb1994637daeca3933fea1a71a7b2c150ed5265b3bac36b56bc358df096d6171615b590fde310ec9057f5639da62839922f51ad43186fedebcfd5)))))
(br 119
(pk 8 27 0x38d52ee85a677e8d670dbc14db6fb4d33fcaf5ce83815fbc2e4b97688ef4c4dacb2665b9cca2292c1c156283f7d2a9ad115738893c6b76e5518caa0ae4eaf5ca13af08aac31bf8d9e277979ae536de7417075c2acafad284a3e250b8dd8bce22b28e6ccbef02fe6088daf82bab37f8c7f6033b4df1ceae55ce1b4eb6ed71735385127b5d68431fe5b41caf4ea6d461feff525d8636ca6d18b6e2f54badbf2ac7d8deb81c536d2e62120cde5787cd622a0e19d67143bb254efcdb4def2792bca3f8d95e5f37d52a8c6698b9ed1fd2bc939c6a86e14850464e741b038e8a429d35e7f3fd00c436ad4994be34531feaa4c21b6e5f97)
(pk 8 23 0xa3285ae7f2d95f2e178108415cbd52f94f6712755ef01a6cfea3ca36b2844d6e214ad584c45368a1bfe995e6bd9397353a5cd7565daff7ccb2a4db96ab7839aa55fb2e6770847d4db6e7f1f07cfb6dab0394e112f80610bfd51dce64f02217538154c29ed36e5ab2aca1d3fd8bbab65ce841c9a5cde26767d076d551cad6a453bfcd80aaf2a5263e0d81dad0fada676531063e030e74e579acb9b4eac53970d77657b06a34e8e52e6e6ef17756be55aee849303bdef6255fc57fbddf4d83ebeb3b06cb196dcbcab1339b40e03ea01c0c6994bed742aac63)))))))
(pk 9 34 0x77dd8cb54d6f16b94eed7eb629a52c52b5485d3ab975bff16c0edb3280f6632d5fb6dd6a7542c694e0a35a17be6d556b95f2e01c08dafbffb5c05559f7bc7bc0ab1907fe5f3bf2a5d6a558550c53c369bbedb2f6592ec32f8c617b4ce8c47fcb62f49cf73ea17caa1596f79ff18c0a6b5abbedbb6ece59cc1a85ff285ecd629889ffb3dd85ebe415f8f6319ff0392f4e4b872a75db59af75a3da9f4d0a59fff1a3dbbea738c6b2d0ac1acedb9097f2a07c0ab559b2d2a216d3dd577cd32097def0ba16354f96ac6b1afa9d463333ed552a5f750c6f7a86cb50acebf9b3a96b62952d9ecd646ffdc4868ee038448d6bc5b392d40cb5725c764ffd19fff785ccb16cc3e32e01530c62ddab3e1177d96fc4ec824adfe996a608637fd951aa335a382a921a053dcd93644c5ee201055a9acced567714f4db21defdff453a1b3e4da860677d57969c6ff40c9db64339319bdd257bbe74eb87d7683927670f399f24e3662ddef35e16e045b0735bb19ba1c594295317d4662141da6aa7ddfa9c27)))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2.result
