import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2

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

private def cellTable : Nat := 0x1000518006e40035cf3bcc7a1e58005a1e478e001a9000dd80077c0045200224779dd80084c00404edbb4771d93beec400394ebbad000fa3aaea1e074cf0ba5000993a2e8400280e7b9c789cd8007040039e00215000fb392e440009ce3b8c729c58000c4000860020b0001180083c0002cdfb7c701bd382de1c26ee001da6e9b9386dc1c46dce5b6d0007836ada4002d4d9b65000638003a9b06bcd8b5c731ad8005cc00180d5b55000978006c4000f8d3b4d0005634ad21a868cd4b45000a68003e9a067e001630007433ace19e66cd0b346b1998001b400358cbb2d0004a32aca40028cc9b25000628002ac0013cc7b1c6418d322c64001de00063000128000540004e0022d0001030ac218660cc3b0462181312c0400398bfafd000e42fabe4002fcbdaf4629798004fc002f8bbaec5e175316ba400112001d900108800799705be000505b96d2e2b61725ae0008f000e88006d16859cb4acc5a9658002a16458e000ff000c68006516057cb0abc5895d800674001d8adab5000642b2ac40012200076559558006495454e0018b000418001e15053ca8a9c5494d2aea615c52cb9a946614980066400124a3a8d0006a28aa24002de0004b000f98007f9404fca0a7d0001a27a9e4000520001d001028000a9384dc9ca6c4e935800199344cc9da6500039262981424be000de4b92d28696400322000b24a9298006f40022093a4d0008924a924002ac91a444a121256904001b6001ed0002a23a8e4000d08da350005c2328c4002f48ba2c479158005dc002f200160449118006191043c89a1c4510d23e8640014a000f2429098006ac0034483a0d000208000640003e0001a409018000f9003fc819fd001061fa7e1043ee000443e8f9800170f83dc829ed000a71ea7a1083ce000e3000cf800620f03bc789dd000c7800608ec3ac769d43c8e98002dc002cc739cd0005d800194000d4719c50003d1c2704003406f9bc390dd800564003006d9b4370d91ca6c0e835c859ac520d58005740017a001b7000df1a2680d233e0009d0004c19a660ce32c69995000b88002d0c831e0014a318c51926240010e0013c308c18002c0c02fe000ce2f8bd8003840009a000462e8b98000bc000220022b0011316a5a400436000042c8b1166580b62bc5b95d001048007e8ac2ac569550001c152544003f05394c2e0a58001c0a428e0011e288a18003e0a027c5d93c2f09d1864e4001ca001c5000f48000f40005a0000d000048000089424e0003a2489112a484004404791c2588d12e4609822c4c914268898002b88821e001522188580046400262001b220881106404002ea0019a1f87d0fe3e0841ee00085000e1800158781de00049000ee0ea3a0761cc3c8e5000500e2384001a2001961b86d0de364001ee0015f000308001b86819e001e5001008007c06418c328c5000eb8001d06017c308bc1985d0d22e06a16c358b41e8591362c4002da000cb000d20aa2a05614e000d30004d8002985013c2889c1484d80043c0017c258950002f8007884811e0007e11845800164003c20012410841086200440fe001840f83d8003083c0ec2487413039800524001b81b86d000a2800200340ce001380c83106a1840022e0008b000ea8000dc0006415855000f7800004004301384c0a0258008702408e00207000f50421002207c1483d000e303a0e02c06c168350004b0320c02e05c1782d000668005081404e0008d000d38007f4000b40781d0002901a064003a40581404009022044002b40380c0480502a0203800c2b80435001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x30200140000000000000000000000000000000, 0x400000149401e04200000000000000000000000000000) ∧
    ClosedState 279 (0x34200100000000000000000000000000000000, 0x400000049401e44000000000000000000000000000000) ∧
    ClosedState 279 (0x4030200100000000000000000000000000000000, 0x40000004d401e44000000000000000000000000000000) ∧
    ClosedState 279 (0x40030200100400000000000000000000000000000, 0x40000404d401e44000000000000000000000000000000) ∧
    ClosedState 279 (0x40030200100040000000000000000000000000000, 0x40000404d401e44400000000000000000000000000000) ∧
    ClosedState 279 (0x40030200100004000000000000000000000000000, 0x40000404d401e44440000000000000000000000000000) :=
⟨(br 162
(br 112
(br 135
(br 109
(pk 8 26 0x3faf8db075c886138184c6d467dc7fe39477c4843999fabcbf072137f7b4f3653a19995a945e6f246173cdd449b258e4cc252b95cf1e2347ae43c4731d1ec1482be97fde1b1d53d7fd8c237520a2a07bec03c15deb93e9b594d41b4f4ca7d8904d7b88036549bbf16351182d533668f172f9fc872484c04bdc66538b1f7f2b97ce710317c16653a88201f98d5f4bebf0cc48815417bc714fd78cb260dae7231944bdf7cec601c2eef4fb1c8a0b293fcf17c369f31d8d73a82b906ccc5e82b26f6abcbfcfe5cfa1bb8e83a4c743628745738bf6a21ebd1ec59f709f1)
(br 125
(pk 8 23 0x15e23882b8ba8062537350240d430bf751223aa297e33c6389d11c255628675522388d5eea55b1f98db7b94b22faabf3c329eff59e71fdc6a711799de679c0e5592e6e35c615fc9535f25ba8d57e06fb0eaa4e212b2c141246758c9667d99ed1e1ac530e3ecb955ea4a18278c1a8dd8ca1a3bea997fe58c6d6bd25afc4bc6ea2fd5ea985ebd50739222e3470b9d51e3a4663677117c5cad6cf78a2bfd6fd24510580c038a7b8557dc4fb85c2474d38f7d62d67c452d35044b2e4523918eb8733a6ec8bcce28c3721de2f2c5a0e0b0b8aa127b77846e2c3b1e18d43c170cdf612a4528a2a2961ba81f652e8d)
(br 123
(pk 8 23 0xd0de60dcf281bc4ca7799436c8fd26eea2881f0ea41e17fe779bf7514f5560dde7324cd78a4bfc23ec3f990c94ddf5963f9d17ec89d4c383c7dd12348d5ee27fc754ba24155e4607cdd84a2746bd9a647e7d19235330d7168d478d7c67d1e45abbd8cc8e0a512bb1677e78e91a3503df632d141c6c635f0db6d6235333bfc49951933e79b8be35a2f1af1f68ffc516a1323658e6ffbc2646334142b3f31923fc30fc46cf293286ce2f15fd3)
(pk 9 31 0x329b482a7af6863b2e7ae7248fe7d86d4926f1299728aaca297c63e7c6041f8dc3c2cc467b32f99627d973e3504f331dce7dbea726598cc773a0a043968cea991f90399855f526f1778dcdb511b2e7cf25cb91a0f62ee4179470ae4260f1d7b4a2ab33b1837f328a904f221fbccce04f694cba386a3ed9343a21330eaf4c38fe7197ccc8e79665c8d78cf9f3ba9edfba31c95c972b29a1ae7009f8073e07ae78e2ffcd828ea070ff7fc79e65cdcefb3e74fb3c7eb9c1ec5a5c4cd4036163b18bfe20df0c028d296466e2fc994f4b10dae42f5922fb69f65178db2482131d59cca23c8a7c9f3aff9871b052341ee250cc6019a97cfa8f3c4fe7a3496469c4be2a32afc5f838e27bb1a7dd446c3c77899f7259354cb229fa23889836ce06f3ce94312af0432872d014a47998e8cf9fe8be667f098ea5c6e00d26bf911184858fbaf47dae509118fd9867a35f1b10509f11941b67615ce414ea01cfb050906d8e06e5fc45f71af0ff5e0df94fbe8f6c2973fb055ce71294fb22ecc2451837e22b9f6028f61c097b8e33e02977ce50cab3d9c9799877fd65264a4bb9d3))))
(br 123
(br 110
(pk 8 27 0xfa0582e7b8de449202df722792b8e4174b2f9ab6606644bb3ef6610df78e3519f940b8aebeaff11dce817862bb7b704f69e9952c46749f724828f2175e29153a180cf763405356eb447b91b3c84d51ea9abd7f92466930be40af2909181866b11386679c33fe2e2b93ee49d53748261578fa5b79a236333aab31f601919efea3d2de42f8283a07978063ab3d1a3de49247b2ed82e751d4687372745ff199868d7d7f0153696d37c2f22e019eef152619601b54f5acf6bf2597e7dc88576a1b11b9857588e66ab646b5abfbcaf7fc2f9ab28cb2c5e91ac8932f92c8fb4962e4630ef579b8fb64503bc5ff19a8be80ceb8c469d439cca4657c369854f72bc8d3f8aef69e7d16c967f54deff79c7f2933ee45fb27a8baabdb64f9d3536f3c65333f)
(pk 9 23 0xfefaea414e3a4e586456dff0c65c616fbf3c7519956cf61cf8c34f945d4f63aa861cc9beaef7f52238ebf49045fe0a3fc98eaf63a91f3c3266e294bf281bc98434f4ea0658bea9bb0533fbcbf57a7b0c9f3288cf58566b784134b28c994335198d4ee467dc7b61fad64b099aa4d5ed744933324e3d94933577b2258bef9496c8e79d0fe3ffd1ffcd913eeca79bdcc3820f0e92657e11fec6192a2ca32c0e61eb5bfa5b79a3cc393353b8cb739ab4c8ea2057db9b3e7f29f43e6e69e7877753f726a497f53f075fa7ef8601c533700cbb1960727dec75ef19520947053eeb7f61c2aee1c862bcecb2f875051f7f519bf6361fe8f4dddfe23f8266a7379c899139a94b3da341b8ea778dd1aa65f9092cea3c0efc9119768f52d41be78d7da15d8697373ef6670eee23998fe6b5e2c9471e79fe5c601b191e8eaf46855e19967a234ff97efdd039874dc6e23457513bb22fa7f5277b2bd93945f47f11dceaf1d34f))
(br 125
(pk 9 26 0x18eca69e9bbc0d5e95629c335077c874b1d4b12d86ee63a93d61f7e30b7dee28c7529330eab62446f605860ae2fde30dd7d73b1675507c474ef5e79bed6443b6c2e55c26f37ab3edff57a3979212db0c52b6d7ccf77fc3effea1a7a81ded6511c66ea4df8ea8714986b6c8b8779286674f4f71b852ea5b731f3ba8fb5b963f95617dd56cee7dd90302e5b031211dd5e650cb78d1e23865528f3dc75253d093390eb2fbe218d86128ced75789dcd4752fbc532fa01cccfb478e8aee2329c5ee885261a33ba7a589de21d1a3d7848557b1d51e5f237bbebeab27de79e278d7cb8f684a5d9ef305bbcab31f95c388eb6fa9ed1837c308d8c75c8a38ce3ae189058cf12370a85df7b30ce5de1ed6d7281bbd95d98ddebc12773a236308e8c07b263239d566e71ec8e131e338bb3cb51d00d5e95ead84c7f8388e7519f63533e442a8e91fbc33b996dd41335633bb873efca3563cf16cc6479f642b199c88f0c471e3bcba92c9dca4251e1e8d)
(br 121
(pk 9 31 0xfb30cb867974760b4d32710ba0e105006f7129cec14fb059873d9abbb586e6863fcfbbc32477093a3adcea4fd9f8008920aa539cf6f362dd4d4163ac6932c91b4be382e3be21fc7f8b23048fce2f10ffbc36ea1568e53739e2d0cc7af0fd2d5ee39a92f3e4625dc46cef030b8ead86a29c1579b4fef2b22e2e1d3d7fcfb1ab127b2ac3719ee74fb1600e2cfe1b9ecab2d849ab3a9616ee730548ebe51aaf9071b4f8375ed6c6128e31b8d91649f396df56497d4ba90e6489053c686eb20b1d4611c09fd11fb8468288ddcccd4675b176138cf8b0db922a4f6b21566cce486c2762d2e6a1e75229177653d2414b3d96dee1d5ffca23ac58c2bb46c1392b9d5e0b7364704aa6d99f69904f20b165b4dd2c26ce7b3eef17970570e2bd1d32f2152ac162ef2257a1c3222e23c6db24135712de131f78462ec266d4f5ed21d2d917f1b9658e8d)
(br 143
(pk 0 0 0x0)
(br 185
(pk 6 21 0x27d6c94244fb1febdc7078bb41de2423a6a4fc78c7af5410eb2e8cbf27c649f4ae4790561caf1b)
(br 113
(pk 8 20 0x12cbf3e3f3325c987f82c8c4d826b1b1d71c25db59160a3a3f5ce7d1fbdaca679f498ea97d638e13db049f037175c886e3ac981b8540ccc9f3aab30cec802746497e7d7ee974fae4fc656702fc1432758037d858cf8c0236a5dc650ea7f5267a7d72bfc829d70ec6eeecc7196389f9432d8925fc49f794f6c2e48a5ac9339208a46e12710be7e0324c06ee678975149d1d406f2e302ca503854274791bc9d4befd8d9e7c4c7af)
(pk 9 25 0x3fe5baa31d4ebb1d777c16f24ba992c6cda3abb8fe4b3b97a0b177c36e4972d4635f39d1d67c967f36c98b78c5f16c03bf77f095214ba994367ab9d61330ca2b3b97ff2875964b1bbec3be21dafe520b02a122cc5c8705a31da0bc630f722f9efc4b11db3e0b9d7116ce2fa7e1f99ebfcfb98b471fec8ca7e80a522f438bfb531df2a9d4cd1e5f0bf59c726058aadcaf32147b9b499a96c431b71c7f1d3ccfd853d3dc2f21cea29711fe5c71838fed0c6869f21c904e29341df64f878a5829c406838166612cf471c471d209f86d265f98e0c99765770e2979ff1118a4486c12745f47bb34b90e81c748e7e6861fc4bb9273702c378298f5e1956c5b3f0ea131d64d72faa97fd3d05a0723e7c3ac9a385b650cdd51e7e292de37f23fc41fb29ee425b3ec26c824d582594656d795039f60af88da84570cf1866533e49858675e41c667e789d05c535efac23a9f098f7102bee53663b97a7925f217116ebcda8f62c6e8eb))))))))
(br 97
(br 143
(br 165
(pk 7 23 0x19c326e518ed48390cd984c7f82c3ee507ea37879a895dca089fd18eb611bfe19a086ce8213fa117135507590882ccadd31c4a179519e10fea0f4613e6fea6a25679e480dba173ed64b106f3d4268391dfc6a5539b8f118867b63dba9507bbf0585c55db0d5febc669e0215)
(br 101
(pk 4 10 0x18e59b44cea1950413e489496cdac28c37)
(br 99
(pk 6 19 0x44061243c6e5bf333fb883c7f9b3118a8ae5044dcd86e7d639b7efb51c9b7866dc7a79b4cec2af)
(br 116
(pk 5 17 0x77dd3b9180ccc572bf728f279b366134aa82f1195a8c7059dc6e0dd1c11528f)
(pk 9 34 0x6a8cde19290582355c8faf532f1a7babd3f6668f54d86d411b9c8f19119aa91b308fab4f5fa8abbb330da9b354dc4f26a208af332a86cdc4e46a67a083261e77c1c772a35d76173c9154d984105a8239291512ad4a0a331dbaf21040c78d045e4f1a638aa6a97b63913017ff89fd0aa338445501befd4957b8ff12a7abb341c208d6bc104cc6b4116dd408a3198a94976128eccea8e5aa6390c82cdf647ff0cea8e578117b46374f213e9c46c042c49e816226d098bbe49ab2236e32029628c6440775713790146e3887a524328ef8bcd55598d912c4b67dc372afe871ffb874f475c896c37b71577d5babd796381b9626358b960bbee25e9f6826341471a9854710b1c4e4fad41b90cf608b1cdf642cdb965b4b7f300560a7aed4bfe63823c38b9a9bcf784c27d39b465056dc4f68e0374633fa59033fe8e1bf162ab06e95578ae1df1cbf99dcc1efebdc06177cfa8cfa03b201a9806eaaf712ac7b1c965bddfadde6f9217632ecc7338decf089c52c16578927f462a99aa62b941191fe7a9f44fea59473f738e130e44b2391b84962cfabfbcb753c2f5b98e0b0ba6ec14f665238e591369c79b77)))))
(br 135
(br 101
(pk 8 22 0x824b8efa309dc47dd10c8414a905368d8194617bfcbfc4c80bf40ba4f1c1b030dda08da8b66679f49280a4a131d2444dfca3531984a1946745ca725e5f4137f1d2d9f6c6a99b3198dc0ba3202eebea64da2aafc3ed6e26ab08dff7d0d80cde12977fea6d613eabf7ab9d4b61bcb06c25133eb2cab7d8f1f5d247588d56179b4553928f3a8828c86d2deae4b1e697a0780ace11cb118a8643606e59fe67fabaa65f8cc2f3923711e474c1b0af44f255335998412fd1e3fdf50dda695f1)
(br 164
(pk 7 22 0x176e9ab4f84bc83ee85d8bd6e414ca6e3fc32dec22b3195e614db8beb1d99d4f0ed79bb1e2fb527a8f2f9fee23ec06df7cd80d2a1778d2fc32fac29f5b63bee243d594c6ae73dd8d8263be3d35a385e67610bee2430b59ad89fc39ad8c22b2fa802dba6e593fcbb1bbac9e9f35afa3dd432b88be951d492d81b2ed8baf087874c2f9a9c9d65b3a9574dd6eb24f1fe37)
(pk 9 28 0x34cca616984f5bfc79c5b35888ddd4036acdab717d56086ebb663bede6b2ff3669987cdb898e8cd6745f6d8e416a2c6af2dbb31da088c5cac6c5a8eb3317c96163b9e1d2f854fe1305b57d402e825b57840a6d5ce63b51fce86e061997e5f250ed13db1becfa0ff1f7ac2d44ea250d5c518e2b9e58196212bb3fad94788cea839bc2ab9dd986e7da3ca4d9a0e6f2321937e5f1f70386e2ec6620b7382ec59180c179e5ce332e7cf3a8af86388cb0397bac750dcff4b0e96ce2fa031c4bd1fe97f51c9196827d9d4d6be638222a3fc94517d8823884efa9da6f1919c5f3edf54bcf30b2985c425f9ec730c375cfacfa99fe343ee5bd598e00edd12b28559244208892c657566d70ec8abccec21045d827f331c5ead97f8a3be3ce80ae2964053fdcdba896b62a8bd3abd5841044fb6397c6482a2357bc697dbf4c6cc22828c6cccd9e19cb037d3750cd5619fd433db1a68ebd3711d8e5b3591a59d030cb86d51f3e3eb884a176e2c33799cab69a7c8e7d474cc3391df3ced8e3648cfa46352ec66b2f323a7d8e1d7d4550aabca4d5b4c20f66699566f1b88dd40d1e7b4f)))
(br 139
(pk 9 36 0x593a00e3dd1925e420f5c230e431d7c4f1f69dc478d1a5aff10c27679dc2a6af28f15883d53ced09884ca4f0bf6c47a785e7cbd5b477f7c1df714dc468eaf2bce2657f058c6773ed6e38b6b164fb2c89678707aea55bfe179433fbcccec202472d995496492965b3fbccce03369bc8e9f3289eebc71c4af4f7b04df52b9e773ae4088cdc9154c4775372854f7210300ecbf8575b0d8618fb331b26fdc732aff01be925f24fe2e131fc92fa653dc9782e857fb8e25099ddd41baf7115e2e0dd4f3cc38f0c3af1c9529f7c93edc4fea9ae70b0711b15c167ddca6e5af70e6cc8ec597e4295174784fc452957d14859bdf24920ca3478957381552774366623e382efe54ee48f132a61b773bac1d45d649241677b2f10ee2e6316d87f36d89ed92b760b0bab8874115961d6215c16b33706fd651cf11c519aa78f62db8bfae77320700beb5f1cfcc637)
(br 151
(pk 8 29 0xc337a7ccccec22196cbe2ec26fab166a951fe3563db28b7410aa610b6197c6cceb89b67f83ba65d832414ca0b9fecf1d2ad8b331b67658d821a8236964fee8186669a97f0f1114fb9b717534cd6a4ea1e6392cea2f5f1a6add984cd4715246af4fec89566701a7cc76988cb785cc71cb67f06fc5c4ac6cc29058de99242608bf9cc9f559bcc7079d46e3c436725738116a5f2333a93b83cefe0186dd7595627dfc6e63a38334796d85c70cc2d3d5b608ba9fcfb711598e47c638cdcfa8a57cfe63b75e496773c4cca74c8cf11b83cc6f1753c466dd792331c1e75112395e9d5c53cb73f)
(pk 9 38 0x361d38b0e0df208066cc4e2f51e0abc9354657115ce4f663fd62a9d4d6be3fcab010ae67a9879c372a773972667bb875915d87a15ceab9c333e71ce27b92f6d0ceca2f0cd73cdf8b1f8d0da06d58a5871b3fa81711b705703ddf1d4bdd60eaca070bf5b22fab78ff02bdca90bcb7712862a6063229750cdbc2beef93df6559738667109a0e671763f5cbeab7d647c654c74222b8bb378d8678405dcd65f1df13586c3a3adc8cd8ddd7fb0d85ec7f1c4ab33b546d0a86e1fd1aad2a060b1c46c750dbdae706ff08a40615ee478d713ab20a74756f7717c573f0ab9fec5a0e3f71c570c9131e4fb19abd7d232d9d4f3fa81a79cdf66f1d31bdacb2e237b4d721c4456e5f06e9efa3acfa4bba3c6ea4b085ec8a3c017c45f2e5df9b011dda61bb6cd46c7e5b0f07b8661edb4f30e6d61036a9d5f54dc6d99b88fd64f72c1b6388ed31d0b73d86cdeea6d389d59b32ac5311df077cb7a0b1bdc537391c2975d333bb877c411c8962611b98e5b16b373)))))
(br 102
(br 121
(pk 9 32 0xc88f2102cb67a344741fa93366026aa982dc4cf6475ca0b1c8aa0d782b6ba3a2916bd6e59897eb1fb63a2fce11a751052d8b4dcc595cbf78752fb8abc05ad2c5c61c2a04682b7441569b919c4ebde970bd15443db1cd52add7b514eab6d6174779db1d74d7386e230dbcaf6920bc4e2c6752f9a1ae70118eee97b200cf2539c2ae2d315c4714f6f686e6af16b9ab5cef2afc02b232459a246821e073c9170c92fc9798ed76b789f7350df19ab7955e0bc5698da3577ff045757add6573baa7ccccf0a2ea2e51f110cf16a357730523335bb88bfd31aa34173ee045fcb8fbebbbc02324f6a4527882e4778aff7fd2aa58b5b9f667ebd15ce6b96d3ecfd63ece29045b4f8cd2f27f227d9b95fde38e993ec71f6d73b8cde29bbbc0573d900bbc649d10152c0805f5e4971b8afbd0725ee71f65cae62e820117037ef67bcaa55e38b3c222053c9522a0aa60b29766af8a19e83f9ef12279953b32fdfe7d797725ee8d702f267a24b3a456a333f)
(br 109
(br 159
(pk 7 20 0x77fd27ee4fc177f51d7f855af15ec6f685f88163aafabd176838a9dfb6a09dc474fa317c5762c083dff572750a8268c1377d50fcccf9c839014cc554dcc73ae3933bd5ed31b3186c12e3ef3ad93a84d1b18bf9ea2b8371b16fe77661d7bf3ccfdb505727789117ea61c46fda67998198dd7d5fe21d4aeecdba7e0910dc9e9)
(br 166
(pk 8 24 0xca03a443261de52f86de93302eb165a2d53d9a97c3719f48ea063afee1febb19a7164fdf19d5e6a19634fa29dd65a4c3ca8ea05818e9fbd909a3c653f0cbee47a54661762c5fd22192fbdc6db5453df5f633dcfb98e3d070b6bf62dd483bdf3f022c74623ebc67f2132f8cf78716777e7be467147bb30cbacf5316466af6a3cef9f0c8fd077667732a88cfe9266d1164e3c85de467b62cd237019a7e9dc6d710fdadc867f24799cf70dd3d5d98ba5458f782d8b3df16e89d0eb6decd4a458e086e3f4a453d5f51ca27d6d353bd91b)
(br 201
(pk 8 27 0x4f9f8e8bb09d73bb34980d46bdb6110dde2c63a8fd7d7279f96b9ab54064a33e355e222b895b6ca2bd197fbc93a98d75c5b8f5ce9f6311dc88cf36bc7147cdd4f3f13f6f10dc25ed40c223f00d8edb1c837172e51ef127da845b63ff3f382e05b66513a8f23db58cb9756fd2282b1fa08c0d8bd2a22b81617f23f47abc8f3adb7d331266675693ec6549a378866c9e63aee3a9a8b75e49b056528c05023a57e4056d27db32bc658c75579e4ccd4751e4bdf7c4a2770b8ccd9b1a3cd6e4333f17c274057662f48f177880c2a2ed26c67515d72db7d2ffbc1f8bb4d971)
(pk 8 29 0x330cb0cfb5576f2bc62a73b19f73da6e9bf2d8f245173523715eae27929b8489a91bb371d2f23e4c27044cc2ecd7191f8b4a80d7398f5e578dcfa136eeb821bc4b71467aa0ddae10f56e46acddaf9f16c5b5663667c69b331df7be67bfcf67dd94655897fafcacc5f9b347f89bbf4a2e29f2182a0cab7ba0e5f17cef7c566fb8b7f4dd1397285b1b1d31d1ee1fcc26635f21af3f945fe4828ae48b5c37795738223dfb57386eb69f218bb7db053ea5e0a9982a4bcf773a4d70c76a46bce257d0dac979573e90324bf212f85c74866508ad86471c66d3b8cec8be951991e336edcbea7cfc150d8265f8ae1b4796dff715cb6cfb8b6f6d50ff8ab88c82e661b88f713f1c5a52f0fca2e3656493708b68377d192eaef))))
(br 139
(br 99
(pk 4 11 0x12081beca0adbc42e3f5c84487017fcc7)
(pk 9 33 0x691a559864599dc8eaf7946df3793222e2826ab2f925f90e252fa4d6d6e478c0de35232cddc40ab688629aae70dc2f724b1b894eef2838bb4cbda3774adcaccd296c38d92d32f26adb7fccc6f7d92fe8379e63be2267ac4a9d9211e796dbbe51f4b6066f2c5ba746eb2c98c33bf6f1bbe72da4ee4b271d9798aeaf5cec71148fa4a4325ff0dd65d45b8b772e27e1d4a4b23ff4ae5c48762c433ee5899d2a2f9aa5962b9c37fa389f98b389de380b8ff71097b88cebe2bcc873ee1b87b1986ec5a562a3ce855ff59f101264c3b242f5dbda2530da190e13012fc5d836a465597d8cf044ca7cf7390e1b74f2d9475b8aecce0623b0dbc011d47f31954313236f6c88dbff0365f2c4a18167987265bfbe8380436f6bea54ebe498bf37ce3fe67e9c35cede67639ba5f7d20e3a36322c58b7edba675b8e43710cc718edee8631c44d3e61d53723284737cb25dc937edd17af9ec9497c046386f4943578b8025884c221723bcc4826df9c32467a5ff3790ba9e4f2b133bf6173dc93dd25fd2e4ea54f33eda9f83ab2c8909e60386753ed8b05e828eb97ffc425ec5c98cc7fa5507579e602be0b6e807c4de1f80da8fb01471a8de3d7))
(br 101
(pk 6 25 0x31858be9f9958e8f0d972adda8aa9347809f675739185899cfccc6ada150c9d49767a96a91a089962875bc2e5b04749166e71)
(br 163
(pk 6 15 0xd62864daff915bc04c8eaa94f91dd9b198ef6174ca6eb2468c6750b8ea826f67c55903)
(br 118
(pk 8 28 0x336f592fadd239efe7af943377d5eab25ac95b1d4c84619659b855d37b25b593e500ee77980bb311a3446ac44dccacf6d8fcb63723b506f06fdad96d8fc8e4bd825b7b46e50de67bf5e029be1806260fd6f18474bbcbefa678da0fa4c6059133ffe81cce01b717c6461986c380723894576d6c8f7f192fbfe730c7ee37238db78d58fccd257016058dc0c7de30c998fdcb7be2df4e3173be5c3ecd41b02566f92fdc326f49e92c5e60b469dedd0220326cfc333864fc2c51d9f5e3ec7e9757fb47bec599d03bda6f7fd657cfbd30f7f0c0b65e95ef15d8bd0991a256a775c2640740e58943795ba2b199097c3633bfeb708f79ec323efccf317d74b84b47d73547d79a7da353a5b4dc379f)
(br 105
(pk 5 16 0x693292bf39a19a519bc8e7683c1b8c9012daf8325a91a7163)
(br 106
(pk 8 28 0x1ae77b4d7a651e02fad39e6f6ea3c05f44a33290cb5c22996d91ddeea40ed2012fa54bf6444cfd7944fbcd0dba3357e3319d4673e12fef6a3aad8974bd5fe224cccd4e8fb0e85f4b65193ad7895d323d5088722723bbdb6992c95bfc62ffd0774ccc7dcf8fb6a362bc6e3fc33184bd1c437b4ca0b1dfa8d4dc3ef48a436838cc8c8d4f943c66981c7d8fe4da6692fd799efadd2947046643f4c90cdd3a651f667a3886932fdc763286659b86ebde58d6917ce21bf676bdf3f7e7cc96291b8ca32d76f2bc8f9178c5)
(pk 8 31 0x1ae18443be586e42af6a678866abe78d006d225fde192fb9f26590403e23f703f697e77abc64028d25a0775d72665c0febe7dc49678cbb6cd98ac04361905e50196fb4bcd761172447dc0e01c337a4d9ef1ef064a55039bde2d42fc1d7e3eebc1b330b9e53ab167e7106e641192306cd5e2022b0bb6c8d1e9f49abc668dc627a86c05b617328bd5045749a2843f8d79099047467ae00eba342a7133dae446866523432422ec19c6c8b38d2975e71fe81c436e85c747eef1973c362fd781eaccc66ade75d718dab88be3254821afbeb166f1c57e1fa5e31af91a5579c9bf7ce40a558659e1bad87e1f88d962fd7f7bc45b1bcddff)))))))))
(br 77
(br 121
(pk 8 27 0x2792c32330d965bd37d7065ae6f29468336e1566f391bc0de6371b422b100c224f4b90e1330e76a55dd911bc5c089daf293f5c5db228e3b8ee59d778b542e9b9d52df73b437f44f0dad80bbec0c22769d4d4367b6dd113de6bc1bc65dced3d92c6693d71ae5ecb8175e192c88067ba23aadbf96ea25b4ba5458888ccefaf3f0eaff1582b199de22e36037db74b0a45e886aaf3fdb90e7f9e561ded4b845c77fcc917c9644f125eefc62dc2eceffbbd2ef5730ec8845a198f6ced0ea97c52c4a26714d7a2804ce6a22058190e45fa29b75b31a7944ed0bb6c8777bc52f65c403779ed3784d8d1ac7)
(br 139
(pk 9 35 0x7502c667f30d9482b22134dcf763379092f6d0f5e530cb6f7263acf8aee23ab1bec71fab9cc59646c05e66f3dc372dae7521d15d374fa4c5e558e2297bfa8e36e1c4fcfffd4f1a558ae423a64549bd6eb9c37b933805b8a5a4cde5b3f90d93a8aef35cef286e655c8e4ce55add5e9f031b474f1a8f3517a52b268647d78d0d8fea55ae74dcce59b74f86fa42f4ca6f4abfeb738e7e2e2fd1c1bc8399b6cb6253929b99f534aa4ce81ba7ddba5ffb22bae76309abd8e3a863fd2fb6d2acf00effbda113fd979a6efa9eeaf79291d71a29ed1e9e630bf5e5f96c3642fa8f20a3315c74e499cc68e7531cdc09a7cfb88749eaf3ecd56e176979b1a913ec8f7721b80f899e35098fda45ca4ddbec8c75f964325b48a725a437499b5052e70d829262f33b28f66a6d4bc19dce32e5561ec116d619561b80ca1b056525e197998ef57632fe0e33cde6385ced3dcf6192fd92ce94563011b2cbec1b3db0cfb31cda6f4dc7bb3f53fe6ab27f4b4dcd998e9e2cb68de26ea126c865ff290bb49f61b80bcdf53ff8c7e7f0fb03008db68f6c7338c7c36867d6e7d7)
(br 110
(pk 7 26 0xf1478e8f14fc379af3ca3f61a6e11750f4336512f1b644b631d796d1c7d19bea58987c6c30da0a725720315e9e5fd21ef8d37930eb15721b7761d7bb3013ec277d1f97e415917fc227b3499987129c94dcee930db526f2e097c5c6b76d22a959)
(br 151
(pk 7 23 0x8bde5f78a4cda1b21c12f5fef1d7f357661caf8cd828ea78fe3235468a46c1b170eb688ec71eccfef3fd73a96c333f97cd48d329b43652d7c31de1b4b0f4ea1b96d1c0c4dcec781f6ed267)
(pk 9 32 0x8a8d794c63717623444746a874f06efe5b25ea91dec638a1672573914cc3b26030cdd446b688a5f4f499572fd82844ce4380c840474da6b3725dca5c36d230d374f235e67db22524fad84c05261b0f1ed4f9a7c44f4692fbc7e2ed723a1b6a75047754bcfaca2feaa077fded31e78ff9fdc9abe26867d4689f974f31a1cfea99bc8e76a7994daff9f6b97d2fbc416d4c6ffa912c9ed4e9415f87423261ff9675237bc22b9176525fc525998befa36f62073ec266af64380d8299cbf5c8dd87ae1a87db84dcf682a0e650c961eb8c3d74dd6efdc6e695f85fd7750c81e8d3c56c1b8f423eb8648d970d75d2e9e4dfea0f54d93da77cf9566767bcc06e1fa42e50cce114ddbc4dc3edc1b5b17c6407b5b92cae7ea2549e25eb85d91d21e1b82de436428f67bccce197d4b6b9468b9962627e331ffc4f7b1f4059e67d7279f86b653e1b0cae4cc4b3e929720484fb328aee6e0b5b96d86a093c3630f5d3e6da34ce3747bda19199d6380ed93579a3466219da52969527fc97d2e7f454f6317f721d93369c7753390e1b77)))))
(br 87
(br 121
(br 110
(pk 8 25 0x16e5935e8f44c8c511c79ced7fcf711b78be0abba2b6647ca16d6484705e4fe6ade7aa1febf58b65f013b87bf45fc3cee489ab2fdaa5b05c7b6495f6ea43bdba8b69471801bf92487154522719c5cccf2fd4e71be58677faf3236e235b468c8bfa896dcd86c8d7b0bef2c54bc57a4380c5cfe3fbd83df2847479e29f23d811fe583ceda09de50197e9b9fcdbacc8e325fb61f3b6a35f4beff8db4482b1823ad39c468a8fb179f48d7b11af1ab7b2368ce5c468beb66f089fc8713d5f6b36b2f0bb6d266f405460bd93ee3338375e7db70117e5fbcaf2585c24d780dd9be73b3a22ed1da68cbf11e5cf3f2113ec7be7bc433fa5f28e328d94f1dd9e15fd453f)
(pk 9 25 0xecd3e88edd70349bc5de1b14db809e508addf4bf21e5c962e5b9d6eee293f3f71b9fb80d072b362c8e977ce110f5b4192ddb4acd3704718f2a3472410071e88e829486e8d148c5f7bea38867d235f17cb6976d9c88df5ddcd9f46e17f2f64775138f2d65f48c08f1adb2fcbf26293dc3777b6f54c8b54cc4bb77ca111b0af7f1f9c9c783919c7111fc55b6bfcf7d0e37a5e1e9565d917c40cea9df9e3dccdba13453ba35ec16d1dec3311dedfdf3b871edbc4719d78f7f4d56ac9f1b852fbc73f1dc8e6ec617ea43217ae7b22c90319052f6dd624b6c3259ee1d8de7cab9cfdd56c10bcf2b696df38f6de110c9d5356dcd54b5b8afe9de01facf3f2bc5cd63f234365f78f36778193ebd0cd5ea2773ca7e6d70ec6ce25e558bb7999c662978d592b9cb955e57a79aa3727db48bc76bb6ce3882eabd81ebdeb1f548bde271e5c5b3fd3))
(br 125
(pk 7 25 0x3ce61de4fe9f0f5f51eb712d5ee344668f7d25cddde4699c32c78625e350c0f31f7908667caff111484bf1767d8cccf2d44af5f1530d628e57a92adae33d1ec88c270b84cb68a1179479fd9e00ac17dc81d6e414ab4fa3dff6ac0f479dec6b29771736db795fe333f01f2c9714bf211991a7f63513784d5e1133b3c6ed3)
(br 139
(pk 9 24 0x8f8be62ab3cff810099f157e0089888bf439ff47cf87ecf3fd934b78e3a3a15ce5b33926d5da38b6f63dafd19c7fa6d4f9f63f9c77b1304ddc6dafe6e3f10e6620af28b6f66d57b1e71d08f76796c7f646ff11ed1e37acf3157471627e02c14b0dd8c5e4a8f7ffb716c2afad3e8eb9636086e962e1d5b69f6c638e469ba7a52fff390adcb61e9650ec36317a477f2fc26428f4e738f5e05d1a3f6c777bd61078f93199f827e2578d98dac04a4bf1fc4c7f720a9f3d923b1abd1e81cb62dbb47f3e23de5931997c32c78e45dbebf8b7c717fc4d0c366e9b509e5038a0d8542623e0b6c3fb94b4dd7f80d6e7b0fcb73e6d3b453646fc5b23be719db4faf9d722fafde201998abce73b31b17a23d79f60dc7926edd65c97e6deb2fbe7198d0e073ed5e1347a0a0992d7e031875f7886c667963e28051f3e36dbe9712e564931122fee1b9437ce1b5b99c47030a96d3eab)
(br 109
(br 110
(pk 8 22 0xe3bd89ff9c4717bc7bbfc8abf0ce4741f8eef0f755b63b8b8bfcf3bd724384c1e83b6cfc4154312eef4643b3d72da8f054ccfed5772d92f216794357a415ba256dbbc8c9cf140c5f19f88668f06714548cf619bfbfe23ef33a5c87930866d2d92f49b6d9ee6cb9971b0472fe2fd095b420bde2fa5edb5feeccbf5c80d1a3c7d4bc3d7922f8d81eb9789fcf2819993e2cbda3cd59bc1e76d4145ff696c46bf61cf29b68b861593d22307e5ea4d056917d8734c1c36330f45fbbe308c36be7947a2ec21d7db61bef11cdc224f9f9a6ee619fc55cff3c1b089987fd98c38ccc355c97a5c3611f1af)
(pk 9 24 0x30e4bc630880533959b6801594f779861f4a90bbed59f43d422fd3ff5e42112fe6e2950cff8bcb67db926e5b15c6e3689926bf17ba52e2a854f92be9f17ea4efaf2155c71e7d5e7e15d2fae57bfe2b998ef0beaecbecf1b06cffa866d190cc1bae4dba44bf3ded0bd1b06f3e456b9f7190db2e17a7d48375b13e3723e28cd242f4867d479f89d1c6941497f0e02f09a394bf887d53557e0dec86ddc19748fc661929377fe8c39dc3745798f5fbf9432bc5aa770ab02a5e0da9001ec9f34757b97ee7b87a5d98c6523e93ee7bf759268652d5216d05da932d907ad52f8fca436195b0fcfd94e94df0cd56f12eca9e94330e7ffccfb3f6327b949be7ccf3e97d9477b921699496c8cb93bc99726636d73e51916f0cdefe34a37d3ea48ccd2a48564fdf5433f124c6cee795f48466fe22f6235787a05422237dc73a5b6e1d5eb32e4f45c113f6b88cbf5c8fb8c91f90a5c574785df565ae3343892de795f5a67c97770f))
(pk 9 33 0x6bbda07328fbae2280f948bf51e4246291e97e415ec6b87b875b94e19ae2e22f790a3c8ca5fc97f11ed1b37349097e2b91adb0b80b2293198650e2af4c5f69ea8f6064ebcdda65bb24579be70c85e559432c56e9b90e17079e57d4990efe9f771ae1e8a192425f86c661940ec8854b6d30db91522234c5f3917f0c46268fd23f238bbe0cf78ab878f73e3db785fd2870b8f6229badebc2c8075d1e7f79b3e5cdc7b62b5decb6c3b90e3af9eef8d089e5559bdf248d2dec93e4a0a20ba66bea9870d3f5ba1ba3c871986d7df1ad59f35ee5e23b5151c3dcfda6ff1e36e1b77a29ddaab9c896e65238457243a49a786b2f65886487b8c6bb4878e57fbfe155c8cc2e524537cfb3db65f865916ab04b6af633f81808b1a3c8c36438a7eb55a573a6f177bdb0c8d4f94301a6eefc600ff5ed286f572417ee23cdd9118fcb03864a4d51efe86ddc9bb0ecbcfb394ef7fdfcff87391f31dc55d8f6de60a5818f72ec52223cb3f720f3b690822c8b4e988f865b8a69b2e267)))))
(br 82
(br 109
(br 171
(pk 8 29 0x1cdf91d6ea54270880ca45cca9ce2f5ed089ed153d9b321a20a976b90065ff2a2eec587133d1177d8d72655b0a5c42e114fa558b67a383d85d12b88f7397f87ade0e8c8e386c6c5ae4c35b70efa9be28d98dc2ef5d2e290eb291d2eb947f786f3a324c70e6ceee85d5e4bf92fb3d1e1bb166f332ff1c7da71d7cde7b74c5b6392b2eb917c06d31920c9f5d8bfdabec716799907ef1496cdb1e4b87e9)
(br 164
(pk 8 28 0x5111c662fa94fd795e222fce727d86f297a03353f72e5f85edc7235652dfda2fab317d4317e4c33b9d075c91c5f1b8a7ea57cb96f497f80cf2d52e7fc5d86496f1243c6983883a1cdeecc075e1b97e7bed411971c4e5738a4665f0f2bcd56f7426791a8cf4ea8f93a4d2c3b75e5739485cb62515daea2973384c32739517dba2feabd9089710475d8bb504d9ae4bf54fbd8b032d785a8b164dfbdf10c84872dee89426ef3a4f81666c586474d2a426ef8f)
(br 101
(pk 8 25 0xe3262a69a90371547197e483739057487f6dcf3743771d8b36b5c5c331911afc0abf8988c272a3890b160a85def86ec5949997fe4c15e7542bb176f93de126da664995dde132a8663b39cd7f6897c78edfa83a661b68b74ca5b2124f8efe198c97ed53eb9e45698f25c3215098e8aad7177def60dd8e2dccc20886c596df57edc74a915fb2e79f6334d4927aed2973b30c9136ebf92fde1964e3cfc00c458b279c9208a1ccd1eaf446743f2b892dca4391afc904c777b5)
(br 159
(pk 6 22 0x26c6370488826757a9f39a4c553ec7e0ddeff91cf7823ed1fddd3d4cfe6c13e38cad5a8234b5e0e122197d4de9ea7da7dc754dcda82777b57c7133)
(br 185
(pk 7 21 0xfe24aa68d9e52154528c83888aec659f630ae0c97f2ec1542df667c5388d47a67afc938fd204519874e723c4e80a173985526a99f69f0c8fc5743941e48a8261d3ec609d19aa4c0616f5d89dff2fc9065f3845fb4fb1b8e7e6cc1ff97161f8dc83af9a58e41c110663cde1d8397cf9d1858958c8f9f6518f49497608b3c193a9bbd762ecd983dc5b4986f29fc5af)
(pk 9 27 0x3da05ebae73b88688f77b0cebd828fb198ee8f67a77f1df592a2a437babe1c1ba1c1933709df3ade3f47b874de28ee51520f0bd6e8f57ecb13ab5930f528b881e9486e226397d1e192724de87ae3316351de3d04da3f90ef25f479b41edd38a77cb14dd8fcaf9cb63797ffecfdbdc47ba19c52be3caf1fd11aff278e1b33363696a97e1ba3d24756521b97a51588a7e7c304171c2e42838599572dadc41d57470c933a8bf9da6383ca3be0f0998ea09dc166a740c97f515798e3f9678b3557fca8371fdaaff45515790bca63f90d42cf2c5054cc197f0ba8a0ee225f2add3ac623e0ac3092ff8b2abb1170e5577e50b8c83aa19d220f5aaa36e4ffec1d5a3bbadc3fb5699b3af2dcc82f7103d7d16ba57f70bf8a2187a3dc37774dc32e1d8d6ed751f696d9e2fc1b8c95125e1e8ded588ebc6f0ea31c96f74a0f95f3bdfd26a9fd82939c37edd305d292a25b1a9ba8e74af790cbca173fe783719235e1ec90eb1c952f8ccc75b8bc6ea54be9be9618dfed62cb652770b879a42a1ab339f716527c6fd225e62d951df530dc4650c933a93df33beb9e3fb3dfbf2823ebb6d03))))))
(br 116
(pk 7 32 0xd40c324bf3499a3c8de24380e1a77d739154a5c9bfb4e264135d1a8e22eb8ea599048ded6f7fc0c96a63dc972715bb0cfc9bb0e00eb13dc45d2b67716c69356b91a92438aecd59871fe18379df4780714cb807ff1170dae9df00e9eabcc33a975ce333568f15d98723658fb6bdb8376f3b8453da6e1df5)
(br 106
(br 165
(pk 7 25 0x289fc4cc77ffe521b9ee0b789abbd3e6861b23433ae5b619c47d51a71691fb75866f7fc32961b98e7f19bbd3c61a7bec7f6b8ff3738d78dd0cb293e3d6192f1c76a9e5ce45df92d1a0e33194d68972296a951b8a3ed375cbb93e0c86f2243a0e96375ee8c497f27df632456dcc2184c574b54d860586f75ff2d91a2a3cfe1fdc986c9106eff69d3)
(pk 9 25 0x137d75f864c71f93c8d17f976a246a43ff6a0e5c8d9c47f6536adc46bdde26b9ee1b78b984f1f9ffda2b003dccb32448e1b98f3e4ba58cc8cca796bcee46a880b497135d8e27fd49f6bc51cdaeef2ec3ea9ed552a24fb8a6e2a6ba8dc9725f84c1b6aef2fabf49de9f3faf42311bf54f2f89ffb198bb15b486cd3728f34b1cd24f7131678a7b05690b1f9fc1b3feee3003a793ee63f5b25cafd7199e57f4b3b91aa2d2652bf198ee4b93f1cdc43fdc9df3e24f7e6506f193fa4712171c8ec5f59822f72e4fe29aa113f82da48bd66de3fad8e6dd6395e134504fbdc735cb6dd3dcdea29732b49dd9e8f4560abe7f4f391485222374b8fe089fb54378c7bbede27957cd7735798d3da74cf13165fa7c325f3dced69357bcaff11fd3c6646eb91872d76389e63ad8fcb93dc7bbbe7dc4ef13e7daa3338b9822d769d34387bf78cc8d36bea6f0d86e57a93495e697d9fb1b3fa6e3dcefd273d074995f1fde1fd1dc87bfcf8c7f6f0f76f305192909c97bc9c4aba55261ea36288d69e1c1b38b574cd338f887ec7c3))
(pk 9 37 0x369868cd55ee3987fb1af7844af41503bfe57cdc9f724ff999872679677c5b0fdf6a51cd5861a3e44d9bfe1995c269df0c94a5a7d37b91d59b3588a0f5366c3c53dc7dfd4c72acde97062d8e111fee390b4cbb90d97d070c9fdaaaf2923eb8ca372bf4c295ca399ddc45b938eb97141c8cb95255bbdaaff9bc11d3c613e695b778651dd9b8e7959cb13dcacca1944547e11356ff987714dd2eb9cdeaf2ac37296bbea9e13c9bb0daa4c26115cb89872cc3bdf13e9ece7741d2afdcb12acde27fd44fd73dc8ada52c61ba34513a6d23279ee5f3babc8d293496d1edc11c8d2fd7fbf6e3894576a330d808addef27bbfe172fabd26130aa6e52e2d3f105f1b01233bae738a4c67aa1c48cd4f1a93198e2da17b558700346e2d56adfba7c46ab1f7073f77f06f5cb6b9d48cf6e38ffc463702cb7d5c69b804dd3a4bd73addae9f6a97ced12716950dfc4c68bde0881e80ccd9cc9109a6e6a194b77ef9243b182227453692f2c591468a2ce78d088653d45470c6ced52d9fdde19a35376997e4bdc42f7abbf770eb9c3211644b14b6b9b4ab0079f0dfca34ebd3cc773))))
(br 121
(pk 8 26 0x354e8d9ae9e7715cdec899c3745579aa4fd306d874ba6e25eba5fbc7f2ceb80c32474cec894369d927786ed51987d8f3b540e7c115163931bdbafa972fb1a7c7bef46511edf6c61927b228a2babca51c7b4bc1b6aad9af73836efb71f4c10bc65ae3dc7a39b2c14978f6d72c472fa2a8cd5309bdaaf294f13c32b674316fea3819b36e1bb22674687ceb68d11ebcb15ce9e99d44c380d8d3ec7)
(br 140
(pk 6 23 0x6315da808ccfe5fd7248871c8096c8d4791f7964e892a436c336f4c1b7716ee5ecb133be80d6e9f45)
(br 139
(pk 7 21 0x1376ac7eb35b9bc84da5f9dee503864b9c30a82cfae334bf9f60773f5c1b192e7043aa401eba49fba1c6536beafe0c8f4d79b9071d10c3d24a6eb732bec7fc649b7d92d8b97b3e94bf97e8387a1ba6efdc16f28f67f49a3d2ce9bcfb3296c07141db28b3e4f)
(br 118
(pk 7 22 0x7ef439a98ce48df582af3b5917b13c64469d3386d86690c8474c7fdedf4ed1d0db0df54dd6c63d31d1cb6cd5de9b91a062352ded6196c3d2786f3e0169ba1995370f15ef69da3a4f2f8675d3be9ebfe9f47060b53baec63947854666f4f91dc88d6377)
(pk 9 36 0x453225ca3ebcdc9be189bbda791a055d2f249013797c4ac882cfe651a4574b0149ae70fbded647d8a9e9bced3699dff3e9d2f80d8610c9f64bfd76a4dc4ffaa31c3bead77b5c943010c8d96c33c6c5754c04fe9b86572932335c6e5cc7a0ef67d54335fda033ea8d59521a55e97da93c720b7b0c8e99869235ee6e939709e27eb8a52d1e9330e61a35a4372fbcad7ef11c6d2e27a1cb6f66701d7835ccdfb88ae5aa5c1ed7917228f232e5f251e02ff94320a977ee1bad8035b29f6972367b57c7dd91d27a46a7959879ed13c370f4557cf84310f265f79572115927e98293a474b41c3249d919bd86eaf5ce675baff0191a9f0788e9eee11ff6588650c6bf5609f6438e4fe4934af855fbebcee9e7ce324b5fa5cd2db330fff52ec7bbbd2a439bc04fe972fe6e17d3c7b9997e775210746c54b21c6637082e93752f2364c7960f9118292f11471ab0e36d1ab6089bc6c525f91cb77208a5cbe933bae43764b9d37b2c53e6701e3)))))))))))
(br 167
(br 146
(br 171
(pk 7 31 0xea0e7921b9b4e6c273662af2b737ca532db4b9d5fd26a097d2c125fd331c1ec24bcd08fa2fed37ec2777edd2eb55a4c75048e96c26b5f4d07f988e3a792e1c1e9ce99593aeb96e3fd164bfa6bafcd314045f3fe3)
(pk 9 28 0x3594cd457e59e74f55ea9923b2f6e873956fab6c75fca26a9224fd125dc699d2fcee46b7f2c3f83cfc0814dfc24ea82962161d7356ed488dff2c610e5342a59f7610788bddb6c2e7e1f887459588dbbdd349ffa26a047f2498e6b1e014b5f90bf42b127b377b91723f47924173bac1e5ccb70e07cc956fa9e734bf14e6116ee655048a42a8b55ddbc6f6f8efe534f29ce873cc4e7314c3554bb9beb7e0f510231e58d61769894d799b37368a29805cdae43a59d02fbd6988769b7addf55eab214d19bd8ab7e734c94556d74b7f00bcb557cd27dc3fe152d6fcffba0482aecdb67dae689e4bea55b4daefe4384e8ad54e73ee96a098e9a774206239ff5cbe9fc87595675592f9ce5c1ae8818ada6ee0f31d348e089d39b5c467765020eaf3624b7c75429622cb6b3f2a654ca46f6509cead5f32e8a5be0b23d19ae156e5f0dd8d2cd4e6992ad65f57f14b4c7409aca534b94fb0dc8b31df569ae45629110790e026f8e8ae5f4b9793))
(br 166
(br 82
(br 151
(pk 8 32 0x8d39250921c5ec1c712b34c53ecc2448c7196fe69adc8e7b3dc56a0a7aa59c553498e7056a49e6cc253ea9b09ece3e4d671172dc8d1382e163df7fe410a6d40c17b3f7f7afe46c9cd6d7790bc28d5feaa4492399e5c7c451730235a2add848e7b10e270149c39e4c926fa7c2539d0b1e27855aa12442e6a026aea447f82d0a493291b8b0cf3b8c537bafbf2142a34ce60ef26a4395324fd456c584e4710f6e6cc498f13caec69c291d1f849b329609c0818df2a7ade45766d14cd2adae993df58b0b16a45df98bf13dd3e37c4e1136647db98e8a6b41cf146a4e4bc2aecc8c2737c677f1ceddc429715b9be46c6c3736f7dbd47b16d7d51fd8b69a29c4277b05de20345fa8d8163668ad323da6ca1cf2649958ff2ddfb16d742beaf1013f)
(br 123
(pk 8 31 0x49eb35e99e57172091e164d3ad226a35492fc939278cde3cb164969b9d655b09ad7e0bbfc3febd717ee638fd4299070b34dbd8b2ae1579a9e6b2141d8b27fd46fb9031d99abe4fe4772734d3926b617b9efb59cd82c361292397c2ec5819f50b2489c493ddec4638bfbbf11a96f5f579343006a7df11e914e2c47d55ce5f8d9ab35248aae6d52147bca439b497a6416fdd916927864ab0896296b9618fefdd1d84de7b7ea24bd8d77a8d)
(br 179
(pk 7 20 0x3366f5fd1e39d2e639cc1b6f9956ed5202803d2251522ce12e239a3829a4c73a5f9b3fbb362cbec68382c8eb7499cd446c1b652e5aeb302a142e472ac16138e7dfa4871d66a0b3b91a7332948169e116abd7a23614c305a498f347b86d85efbf737dcdae5ec716b608f77f737f5)
(br 125
(pk 0 0 0x0)
(br 207
(pk 8 28 0xe40649d23fd13da23cfafe9b16c30dabd6178841697be12d51f91d075b9be711cded4806d5d998b38dc8e4c9945e2699a70a6b847b7f06e3666c7f3db992f34d098bfaeb8d37338cb841c7f650587a9fd309dff1271642bd8ff72f7c857157ab752639a6df14a3b548751771ae3923a8b0c877f248da2e05bb385144df7f771a66721dfe7c1b4ba8beaff90e6a45a7fc41b3caa5c4d75fe9f2fbc55e82cfcd74fea83fe7c1680a299321e3c0ddbe50c4a3fd6eecc2e37dfc243937d6e477fddca44a66d09c520b41dc4150e6145336bfee6fdd48540e6bf5214fe6cc2e63d1031b42fde42edcd9a4ef7c8b4babd3ab02806871fe255130c787fa2d522cbf766b9d0b725fd3ac02ea585c5efa65ff24992225733b9ed1e63b7afab0cd53e8d)
(pk 9 32 0x5fa3dff35da9dd8c25343faaeecde28f0d9e4848871fd6fc54be2ae7f9168f0412917fc542c6d3feabd10e67382a9228216d748ecf4a88fe2ec597cfcd21b971fc7e3201bb8062140d736ef7d2722c7f97d261b0fc538f17f014b96f5fcee08cba0ec5e31a45379522f12497cece5c2e8555c858b1aa386e7c24b28190e20bdf0b864eea21b3a8defe08ef873bca32dce49a136a0ec584e5bf9734c79a6bedf23c937fd5d619572992d577e75789e272f293873a9106508123fd6e42067f338fd2697124a66d55f5a0e46b8837afe03127bf1e505bdf3a5c55e4e37b6e9386d1ebf09f5b4cb742a481cf6fdfbb5dbe2df5c925f4b806ee991fee46b3e8f04d221275b7ccd8268b4d94d734d65fe2ca0b891a1560ea4522ce32e17be6f96266c8d065c26f873dbff1249056ab9846e162dcd9fdec00c415cdbf62c0342de9a524bff5))))))
(br 112
(br 114
(pk 6 16 0x42bef7a9e525df121b7dd209460aafb49c522a7c25dc2fe2a7f1916bc6dc33392ee47b7484a7d8d153dd67c927b7a7e14eb97)
(br 106
(pk 6 19 0x499681c4fd3596942a5f7a9f09399a6e48a43bb87eca23de5f677c261a282d1a23446c55f31a4cd3865f6170e3637b14d4e6c2d3f4c2efdf471ac32fb1649f1)
(br 160
(pk 5 12 0x93c5e1094fbdcecee41678b2b2f6f46f4e5fc67c33ab)
(pk 9 27 0x2bbfad9c83b8a7ac27dd823547336992acea35c69334cb2f806937be477723471af0fece6d612ad815dfb1646a917be7ddcc0dce296fba78716713d1e29729941d85827327b870dda6b9cea55bdf23b9041bfab106cb138d90e4d60b33aae3ac50e6911f7b231a3cef9cc35786e529ec2e1cdbe4d67735d79adcd72d309e8e27cf4ead38a27b5e77229ca7d56e1c48269c2b393eca27e2caf6389f2e1940cf15f3ff2d8b011ac78adf4527134f5c535c2e9491a4360da8606b9cab919ad9b00e9300c84ffa310ba98d0e6d10f65c507185d4d5c16439b548a347dc0399c8d15560182e8d02f82e119f597eb9d075223c24d5c0d3c0587faf88d6ba4e6522c58b8a1aac6df953ebd20eb2526708b66d1966e72ad824ffa0c6772efa945579a59ce66deb3a1fce6daccf40c55c6503f28cf2e456b43866e7ca446e0a4f27a25c44690e2e316cdfd3a1bcbbd4917c6daf93d4bc2affe9234d6712fb9985a45c46c28ce1b8eae2ffa02a7ab2438adf5bd2ad8caba5bb88d1ddfc97b49332e28c6771580a961af17c8d4b8ff5e43a2a78d238ebc6673ab7a154295632a934dce32b9bfe29b33e72f7))))
(br 97
(br 114
(pk 8 29 0x369dfb363ab3dd0740edafb60a656e9e8b77d9bd8269d31e9a444ce0601526b28b8f5996e0667f5b0e36620bd66c5a59a5f629a7df714b563560b3f99b465b8d362cc3bb36d59526f33adf91bb8069ff106cff5e1491bfaac34b691f453e4263abc0c8e14112ada636a9339bd5fbd25a34045481806d58636c0e587ddf69f15858daaf1b54ef40361af8be6f8f37a8f461aa5a34def8d6f7ebc53c046dcab1c947a4ee02639bc848d35669d3b91ffd2b2de9099b19b46f10d988916415277fdbd2aec667d6af3ea3431ed81be9eee8601d780778a7f0e147872b3567f3f)
(br 106
(pk 6 12 0xaf4f9bec68de4f31e5f8defaffac24ebb9279e2e63eed6a99fc8d5e5fbb9a48de5cdb2f3faa6495f34bea7d8e1dd197c531e8d)
(br 125
(pk 5 13 0x11e736998e46f76f466d5638b68b2e263db96edf788075e47)
(br 101
(pk 4 11 0x358574918fcea02482f68acdf11b7)
(br 143
(pk 6 20 0x1c52c46c22ed9e149cffbf8e4ffa0a0b2dd4b88f76f2acc2c73228ee6de8073eaf6199c228f)
(pk 9 28 0x3093d997cfe673c4db64271192f06d73b53668f81c9e8599c90449fddff6f6dc49a4748d36e7eecd92f471eeebacde558925599cde1b6f47fa61b5ee62d57b6596b1c56e962b23b3609db636939872ddadd5efbc5bdc25938b989242837a5f4d9916ff9a63eddf24de5bbc406c6db11b29082e698f2316feae14d99bf58ac29c9dc45246e63f3fd1013e99848dc564de657ba15e26bde8fc8f3e19bd360a898d4f4de1e99dbd238d36e8514cfe93833bd6997cb30727c2ceac6516f27f544fa8925ee69104feff845070c8cb6466d090721751fca6e23fd60abe916938b7d62b4780d12fb0a92ac15745eee6157a64fbb3713f80b37b0a1397c0f596ecd9af55dce4388dbe9d471d337b04d5bc4f1d507a92731eefe69852ac69e9de8e2ee1c5a5ee2afa18e3f4d26acabdebfec2a4de9f8fb696d8e53e55b0a38691bb72dc4e5597fe2c39237321b239c0e22ef147b480d1006e6debbdbb7cb710b6e1152139bdd537a7d84d99cc29bc5c47f3f2ddbe0d959575e3bf1fe69aca487208ebb7065a62712556599fd26f9dd5e3f239ccdec7))))))
(br 102
(pk 9 32 0xd478bdc33b886f6e2fac4ea1bd625ea2ca6ac5e9aebd2d8228dba64fb9433557b0514cedb5ce165ee2e993eed6d735c609fca55a7dcc32eb25ec35c9dd2e6757a7c17c6a219eddf74b05b68aa45b400a6f428b1c32ad72b26dd31d0c2e8f52f8bd00e965bb29c7491ac6771b5cd0a0e76ac166cd6af4b6bef4d77fcce6ad32e26a50dfb9d4372fcfb3435ce6562de5abb7245aeb7734fae5a6dea91cc71d68e3161766d821ba0ef296935794a291c561b6f5916bea9265bf8948574413c5164af5dd996edad36f48e7e3583765aaf75b9661469acbdce6d6ca693f70349fbe09da9a4f746ae477eb715bb3b2c5ae5327742b55ac066bf4d300f4ef4b73f354375e47638192961bc5a6ddaeb923b5b7adf1eed532f1fef5df9e404de725f9b6c58d8e68d0eacae14f26f7f76f861d0be4dff10f7852f885d76bde9d0fdf11b8c1b63964a5e2175f547b9f9be47f8c9cf17661bf1ca591ad68a80a8f0aed1fd036bff4bc8fc166f91a277b)
(br 92
(pk 8 26 0x733e7d0e54bfbf736d25f4eacf2a4d188fa18f7231b7369d90f4376942887de81e79f6baa68536b3627b1c49475c9e5279bd537f6dbcbfe5f47809bd6fc838d9c8e64fd569077cda49a1c8df5d9926c73e9e5d542a344fc37b00c8cc76adb8f67f4799c069faf17fb6c968d3f9d4f2bb88d5f0dbd8bea28e47bc97cd5f5866f6bae524f35e3db999d3ed501c50fbdb03652566ff9248f6dbdb2b93566f57801dabb0df44993bd89323b23de7cdeaf3dbf8ff86cf717d1a42f67257b1c476ff5)
(pk 9 25 0x979a524de1b8ff58a53c493dc06e631b0deec12bdbcd73e1ce0ff592f278f4496b4b4728802f9710971387fe57123b876724ea452e83be837e8d3386c4f4bcbe476d59494cbc8e4045525ee8650d5e6533a3ce67121619bdbe2c51bdf4f92472e667089654b0cffe30475c4f971f8736d1b965be3bf7db191ebcd7d2dedb87d24a86e227e0addc39ab338276d7361b827d76f59b08e4937eb37dae23d9b9007e53dc468fcfebd439c8ceac0f7589c43a78ab9b6928e797c9264bdb485c47bef6282704efe5f42a073564f4b60ba18273693dcc373cadf3cb723f59d303646bdc7bd22f13c78735a3df7428fbbf8d7aad2b73fef493b6c725939b5c8edbc0adf1871e6f8be565fa48d60383ff958b0e7522039b55ed921e9bc360f77a2945f136dbe42a4914c6db861cbb8cbc3f914bbffa5fe490f5655ed5088d5930e74bdcb9e1cbffdf2e5be24fd1f9a51a277b))))))
(br 174
(br 159
(pk 7 27 0x9ae2299ac1369bcc7239c4f6b7733ab2d337da5bd087d6b26fb4b4c8dd49e04ecd84882c7541d70e41546dd617d56e5d1b1344e7b31d8df55bf0e69dc8c275a658e68d1a718e6cdaac9a1e296399)
(br 153
(pk 7 19 0x452dca4f173f15c83c83c5158ae6fbb8a6153226fdab882e035041e462993cd4cd9be873577ad7215560c84b0a66ce61b8a600c3f5c8d1415ecc6b3292092ea688ded6e0f7d472b21cb89bcee737672c6a04399745cf6b70791a821b8442404df1b)
(br 163
(pk 8 26 0x215aa59398eb156e38bee638abfa8e6ca06234f0064735673baeb228abce7239567ddf55b974f61ff015f64288a068e1e07a2e2c521fc0339df737c9e4737ae4920f3281a58a20601a3a3405122362c8f842b24a79c490ab14e4d67fb7e279c1e50c921921ceac6395cb091c393a83c8d8df39aa691d6fc875cb0eb09fd9b56280b4f7a3297573b161ce4713faedc92de9edf507853adbe7670a2af722915703308b91cf62b70ef209c5d97ce5bf6a811be71d330853d58a294f08a2ec2b2e2856b217ca7b2786e1cefacdf13f958aeecd0701353660b4b11b8a148e299a43a8a02adf975aa9931c9f11a97302f0ae59b00ffa92dc53e462539c0e74f38a390e10e8c563fc552ad2c05d4733916fceae26ac598f84c2b7edf1cded728d)
(br 169
(pk 0 0 0x0)
(br 202
(pk 0 0 0x0)
(br 114
(pk 7 19 0x1ad2579c9bf40527b871c74865aef9d328a439ec530ff4403379fc489f34037137a2e107a2246c175ea414167b37b4d48de7b492e2439345f58854d9f5e726fdc3be74c90fe24b8ad713d1a746f38a5b3627c4e3136881)
(pk 9 33 0x1fb8ba896fcba8f25ef69d9e12028be13662f42a29a4e43bb3059168f0095c8e2b4e7793928e089fd6477b1ce649e0f710e710ad20bb8eb0114d24c3f38df0575b04a53e299bd12475c9875c9ed3265edff30810e43cb20f4914aeb784bca6f20b01b5628f6173691d39c97bda458ae031cedc157bf316cd86c0650d145d739622b99b5bd52237bd94c39b1cf62983da6c35c844096e29737111d24694f82c5762c1ec23ffc4ab31cf1d34b1c40c089557a98e3c9d2dca6cc9bf1b25b36514bb91bc6f96e60ab0aa19a5492d440877ee27b31c22923fd1a24a2638f65301927e702e4dff899b0db09cc1fec583c17e266e1406438221739a3c570d90e23e890e9f71b76ba2bcaf9f5805e88969015cb095420b72a076ba28ae6cd1e4382e64e8855599b1552dfc2ed10cef7d64bc04d314a29e1b865c2b2156b505e50dd3ee613ca6f638fce0127c41ce549256424548d1766036f5867efa6b914a79ec12f10d80da7a44f19bd3595ce59530a691ee8fa3f39f39f3bdcba12439cc6e28647366f1766038a6f4cd86c0f795c759d0e79a216592ce229b364befc04639cc37e473885c576e50e6ab0b02ef52ccc9b30e758d822d7bd3f8251a03dd)))))))
(br 182
(br 82
(br 151
(pk 8 30 0x14a7ba9945d9f66a81d442243b5c24defeb71a6d70dbf9d55ebbf7b454783613ac39bfa5b190e63a29bd6e114784a34b16e8a266c2a52c388f588e7c75670ae7383beaf43285aae3a86fbf2df99b2991f6e3fa34337fb24d222ae6761eeb881ca9513edff059b347a2a7c46891ff5b89bcd6226bd731c5c3cba6d69f236190e8ab7235aeffbd1c4731b4fb5d35a7e227a82efdbade82c22a44ab97527356b78c28a4167a673354fa482c4ac59575bf0e715b5cdab71263cc70b80a29b321c2206388416f52773643b029bc047121dcd8b91ab9daef7d8b01e121584eaffb0d7384918f7ba676f4068a0e737eb38bc478b9a349faa2dd0e9f31d85ff19e3d2cf17101093f)
(br 123
(pk 6 19 0x1fd4586c6e6d7243b5844ca438abe9ef42761522dd3f30897c98ff7239710cbad7e633bae658c3af5cde38b987f931fbd884f636399c4d49edd2fa59df548d)
(br 179
(pk 7 23 0x389bd0332addbb2fc276aeb336eec22fe690ba4697f9614b481d119b7b1aa9a7b525fa3e4c51711b0bf490db1c7b4690e2fcb8d6fed36e9262e0b42a8a3f18fe935bf50496be66d443643854169773)
(pk 9 30 0x37cd7d2123d5e916ffc453352fa4cd30b6e10ebf6f90a9f422ae7e6924b5cdf0146a930186c2aa25ccd379ec926fbf8feb7e1397c92788afbe324717acc596fcffaf54091fe7cdf4993e84bf05eb6a9bc052d8b770ca2fa1cdf6ab1605aff590cb9748f24849edaa37aee7b6f8ffa436f162cd72e1f8cbefe996fe899b0415bf9a4bb882081524bb1a7d6e5125f5b89fdcc9e5121cb1339565d0c80cbe6f6978b7a0b4f99b35d8e9a27e99c402244f771dc9ee66997248dd89206e27f369a6e46afbd108d86e6f6ba4cd2bf04eb73f1bda484fedf1fd26d70c937eaaeda6a45dfbe4b099226f25e1b0590fbe3fdce2169971bdbb8b317aa788551e4f3b558b09c84fe930ca1f590ab9c53619e499b3d8643613a14f6b2e9bfb551e6aa24980cd4d7aa150db98922e6bd7359f8ca6ba40c8f265c415f9d98240daadd379d5ae9719b5fa3d3cd36b97cd53ea2d2e6daa3f6b5cb17e200dbb1feb19dfce6036e3b9cf08cef171535306d739a7b6913da97d728d))))
(br 106
(pk 9 29 0x6a9ba71a6f897c2af45296f4292dc4de8924d5e92249ba36d0c9732a5e3aa14bff0f88def142e2c9e27b4a34e1dba126db7ec937ad23ff9c654bcb99487578f3be725e7cfac6fef46fcc8ebfb8eed56f36f4c77426da48bf8510b8836b9336dbd23b9cedc8d278107c4ee96f7d5e6ed3c8d211fb1639e111a0401c8ddb1237c539071a6f4f00c28dfa5f38732e2990bb62152787558592721b82d8b617ee03bc6695e3bf4e73ab28a63f62c8d4293fc4db66c24ab0732e4ff7cfdcfddd65964dc9e23732435eba891adf4c91bffb86abfd24bb55bdc15f39baab11adea786fedbbf37873a7ab164fe1cd5697125c8ce6753ba655eb9234e24bb7d24dd3e7de9f92cdf232789e855ed5011c76c7e279b1b584d4c705add86b9593b849191aaf1ab2face1d48df5d24ccdbc572392356e9f4c9082dc473026ba2d3452bd3c23d3d9b2352405a7ceae3344d5f91b0a036bf2e6a854bd3fb3f72ad3422016ecf2cd61ef4776ed242ed875e0a6cd8cdcdf566f46cde9956ed76b62c8e4c9a2ae4d0e76646df172eeaf379b7f621c85ef8a64c53125ddbd35e1945be290221b96ecde9f8d39397757f)
(br 98
(pk 8 33 0x2978eb2e7d24f6d6622964690e993982a8921172aec601c290e9609db4f14f1fa6689fc1639b5d78da1df13f2236b395ea9a34d6757a4d7ff710df72436937fc904da46a655e43f0e124fee1d3243a5ac9bfa6e452670f4a199b61b876f58c0972de39eb9af2e01558dadea65ad467cd6c728b497d266d579aa14376b9a658fca404b2d6c71943f117bedca025d2931d4324e5c02715794b9058b4b98e3f730e345ae09f16fe1)
(pk 9 25 0x21d6af32b89f61b9b52e9602368fe4f714f8fdcd8625ec945255615faccedd05b874b5ca293cdf47bd259fda49ed733b7a02990ddc39b59b31c49fcfadfcc35233d14a7ac913d567ce9779238afc7f7ecd48db2e1c527b5c4723fa3450d3c4fc31868c8df9cc74911a0429672fd5ea917be02469f705b68ce7e236b1fe905fe25ea1e7fdcd69733a7574b2ae03bd35b2cd0ea24ebb202963f699c475b9355786e9f4c98e223167e210b234c735ea9af48e2cd9a4e70f943687e717364586851cf4dbd28642cfe10893c716f34d85be31ee4d334ee4cef11ff7a7373e639e29e38811c5e364490a4f1cecaacaf3995fe2a25993163722ccb255b1d2430e2370b8c50d5dfc2eb27721148a4e35e9f214686c3babdfc8757a4b9761792286176981691d514fc589146d7e5927c283546c50b94acb4defa149eb9d8b610e7f127d5e1b234ea8af1decd5d))))
(br 194
(br 164
(br 125
(pk 8 30 0x8547bcc2a5f4d3ed15261d4397effb8915a9dccdb7a1bbe722bd9174ce6d71ef182474877fcea7369a2d78ea9f6ecee7b6377f641d7b38adcaffaacb4ccd875cc937dc0f7710f8d15bd2e79a3c1635f6b9b77eff80624bf2ae7302ce63a12a08aef4c734d6ac7bd71ce7d643bb4fccf6dda3dedfa8d3f30939a8c0504e328ba8e72e7dd1548167fe690e50cf6f9cdf6b9cda6059debc129a74fba5da53257e35bac9d517871ba752e5fb4c16c59edbb03ddd2666d8d1456af11)
(br 123
(pk 5 18 0x14c165f9ed263a2b579cc9a0bdd9ddc48b6eb9b62dc38e22e696f)
(br 151
(pk 6 24 0x2fad8b2ebb37d4576f6894f69a029307e9a881655c2eb757a2549b2f49c25cc12220bf0e3665737424e61165fb94d72a90e6b37c79c2e983c22d721c6fb535e2df390a040d322b)
(pk 9 27 0xfa81e0f39f62b05e9ac9d48fa4a19499b3db5e143a04a69d478a73e0aeea0297cbf6ec259700da615bb286153d90e2b9d3433761e2073783cf625f726b0ec583b3e325fa0a4ca0adc8b59078eeb8429567dae0ed04412fd015bb2de3d9790a175b865bb70ed77dd2e43a4c2f58de6cc8707b7a122fc87473369a4f8b97413648d011f322ccda02a5f58bdd21be24644bf9c993ebe33ba8dc1bba6828f49a7d2facbf8c713ccdf0248eec8b4797c1fa58b1a40daeb9c39d357f845978aa3fd8b49a02b19f785d6b92342a6f680d6e5fd69ac89774a7d8b2357209b2a5a80b4fd4c57089f77fd8c9a852feb2fc876ec6ccfb80a0e1521c562e17f5b76c5b02808adbe07c05235dc9ad72f9de647d86e85c0707082dcac765a43a176cc2a2512ffa7c572cb500f5dfb21c0b8907876738bd04b7c6cc66fcdd83875e4b04873d8a6d735dd8abaf9ae048569294051542eea215c47535e6f9cbf1f44290c82b3ed7128ae74a3bb6311c573eeb245eb4c8e28d1577535158df5f73))))
(br 180
(br 151
(br 143
(pk 6 20 0x6371398a61505846cea6684e39890c84474478a01c29ffb714b7cde79a6fd439b8a679b3eb1e9f)
(pk 9 31 0x83ebf35134e6a64ab0b3473aeebe73ee1382bbd0ff8527d7c6aeec6992ac4d52773cc2f4cd302060a7595639b7fcdbcdebfe1909110650c818aae6c25a617128bb357acea9909d8d44e6fb11c03136e7b53547ea6b7b268e65f21c8e3eed5ba06e6c273ec226f93448c627eab73da79ad3e7309d274cb4df53dc50d7bd7fd3213b19bd6e9f39f9bea7bd72884bd98aa80a733d85c038a744f6b1ab0c273b849e5674f9ccf2bacd34dbc658ab7088eadf6b9eeff27da6ba711be47512e9a6f6715b8f69e79b98a4e3ed1ee647b38d02ce4b58e9cc87279c3eeca8ea988f14c37b202bcae230d4b5661b7a1b80c2a27a939956c3cd28f361d698ab7b4c9c5f66b388884e378e2f63da6a91551e3de34526b38e36e27a380c9eeb08ba991698cbaf5c2adedafeb2610b8d07236f4c77d9d91737a6253ec7561bd844326f19cde719f3e75d26d1194e238cd124d61b55b907d734d26f69a844e243add37ea8f1a9c5aeff8486422b251e9f4737a473ed1e197fc5dbea6f5bb9b088a449ece265d63898d0eff864251eb74fcc8e25243a7c22d6671c575f55ba64258b6b89d9b))
(pk 9 33 0x53c14f313ad32559edbd4d7d50a62de681d34271675848e34d41bf9afaa15e6096fa335a39bd35686b9c0ca3734c9e6aba249ae9bd4f376faae48766c465d279f4c04fd40d65e54f872f3090580cd13fb337a9b8dbb37adc12df04e9addbd88c25c48f814067122cce9eb1b76fd84eb91ca074d3d9f70cb829f613b763929b2f1c6c8d5ba8656e37c4f3ef5358b7be24572feb0ca29826e4bfad44272a67de4c6555a65b31c4245584bee80a299ec8dcc751ece7038730ab766d489e750e2a5ab93e8e7dc6f298e357223ae93ea18877b13d37b37ee3f79bbd26fd4b91a82ce27b40f829d75c5172d252194feb1164cddb26b8f26beccbf9b0945c26887d5ab14a2cd0b88168927e65324c6e2a736144f5969927add9a64b9137f8a515cc6991dea45b77dae3ec7365a22b895148713628956e992393033a1c405f3bea6f79a908865f25914051290e0b63451cd0a2dc3bed4df3aa36dae5a51a0544b265f27d1a1be5341d8d18e95669f66b997))
(pk 8 33 0x35b36cbd015b64616c0a439d471a13a1534474fdee997e47016b4b09dd99a6168a38b5366439cddc47d721718fb6b1d61749e56bb5ed82a0b634b7663ed3d14d99c872b2c705415855f1dd0a46db6b66c0c66f7642c9d1e13d9b05cb8d5a61225f3a9ccd3854b512df5a0289f148c876da4ec36ba3e4c7b44b768f2cb1b9a3434c55dcd48749d1eddbfe976b235ae8b724b3b8b8fb04b4ca52ed7b94e70ab3e40fcd864a242a3030a714930b11f7446129fecc8ae609469d)))
(br 160
(pk 8 26 0x1e2a8a679a1dace21554d0777e77e17e67dc22af2ddc5a64f6b62d5345fd873270a643a2c2b5f30b16f7c9ed6a9a0e9382c873570bc8b523cd9fbe1c02af931bb712e40a2a7cee12455f4df8d6872f84908e2e678a7b4cff1c77443c79ae115782c53ac4e5922d1658ba799ee6f84e72710d66d5c13a7addfc79c9adddf84ee1d32639dce6125f4b1ce268ff47ccf3994b3697dbb0131b1dfba7d656e1d13f5)
(br 164
(br 114
(pk 5 18 0x3fe5fb163887a175937eb9c8d1c53c75a669d7b161d0257f0e2534f36ed0ed745)
(pk 9 28 0x533577cd81fad7c0d723a736a9f757b8a2b5d64d666c876ada77a9ade68ad7591149b1617fadbd6986c8eb212de79f0e458f301bffacba2b77eb23a39c21ce61201b8b05ffa455e472f9bb2b2dd1622e4f08be49c25c6680971f31bf84fb9ab01ee87439c570a091844a16c8c381adc483c129e7dc5317edc6abc0df93c1e7f854ce29adc6e08ae60acd83d1e4d4d75d9575bf3eeaf20f0a2b0597e66c815c42fcde7fb4d0abfd740815c5141e29eed0e137e035f99203743e0577eb20b2fc74fb80c3612fdc2215f7c1209fbb2f50e7dc06afd77c438e70fb8ad9e726fc29cf3bdf15ddde7079eefdf454c9578450f8b16473985df8df2bfbf12d77c577162f7479873add0eefc5359090597e031d0d8ba4f56b04f98a7bb0ee08ad142baf3eee23df43e2c77ed6d769ba19b32922f7d8b61f36bbe7dc07bbcd85cede3b81416875703dc41b6bb4d14ee0b7c683f9b3cd7e078189e39c8d5ba2ce4838b9c8d278eabd0eb285006652357c9e8522dc46f1ce72177cd347b8814375790ef7dcd974e6f5f9cf30c2a48d14d78eb8b9b7a336f7f4ca23a9f0191cd5cd268796fa4f33570bd86e43eee2af69b7aa25fb0c22b94283cc7a5f1ad7c1075f73bb4b5ec81))
(br 180
(br 112
(pk 7 13 0xf3031ee27fd6a6ee2a8a7053eec3017bfe651de9f77d4856ae79fee00bee8b1745e7d7e73a428abbbacbf6dd91ff541d8b05a33cc52a182c84f3299b42709d679bf67ddbb15453011d7ee3971)
(br 105
(pk 5 15 0x28ac4dae2469cc713a61addbe01a388fbd5c8e32651f9c52043ade5d)
(pk 9 27 0x22ce477fabe72f5656a9b95a68f4f3eb723668e438247d6bd72f690e6cc8fada6d2270ee294ffaaff0dae4c5e90dc75475102420d799b4f9948e756ff9b36969a8affd693e6cd60906fea46ae67da6474257b4d746732b163a9f05614e26ed794d4c1b082f244222c63894b24464884dc885620c8e5943fc2aa989427429c4877ed7f595faa40eba4281b1542eb1552f481b6997afd84e960b6314eff0a4428e13ae4e2faa881bb944a239af36b548e5d5bc98dad3295fe1bb1abd3c23af3bb7ab73664243a37cc1d4b12770dd8cffd7cc8391c473f986ec69f7ec01b889c03f7cfb9fb1d33db8eab730ed520a578eb0520adda9631433ab19b5ff4f4ceca1df699b09f595f32e613ebc0bc0d721028774206af27bf61d9371073b5627e3329a6656f359c4d68f7f8e68df33ee3df348e7635c93ca4534bf3de9e6ba34eb3c9234dbf53eb33142dfeb62c25efb9b7506c393580c73d79c58b0e594af4f5fe46f9adc0ebe66ccd5a937b8b16de8275bdf2dc7393c71a2ee6980d2646974e9af489f323668eb96f8dd7beb7328721ce13abc530362cf3933ceff3efac82a7ccdae59127a65f5d7)))
(pk 8 26 0x45ff0f27baa645e8e3266b66c376f48731cd7349f0af9966e688274cd36b8525b690a69bcc0dbcf3c2374727dcd9975bd4d1582c87154b3cd3e290bae1c544e6b7f3238731b120dae9ba7dc24c70dce4b9e1c13321cdfe5166c719a21853cf7a748d1bc71528a7304d12a64dfcd2ca4d6e7dd0e1c866fdcdbfe9655dd49ea8e46bb893771ce891ad2044596735b98e7dd64a48a01e93363b99c4e4f2c5c453bd35adcc76f02c090baedd228dbeabf)))))))))
(br 112
(br 177
(br 101
(pk 6 18 0x42a490e1380a31d2341e6cc27961923cf9be85cff49e6fe31fd6b7162c243663bda6a5b)
(br 123
(pk 9 33 0xd5de064eb1fcd62dbee4dbb4b25fda23bfe7f289bc9bb451036a743b5e35f22e5387d676bfe81d861ce4f29239e6f65d25efa8e3427175bd239ed86c2dd94f79afca5ceef12b16bfca55ef24b9de4326bd10ff4fc51492eb08a7bd488ff238f7d600a7d4861cfe26b512e97cf35e414d6fe7b278ed477891948864916c0dd43664f3a8d1fc6c15c5c061b7978864afc963a6b3f420db7b05a35bd2d85da95ced37fd3c35523a67614fa5a6573b4f4aa61f93d2f3a98d853ed3de2581fd08efa3fcb14f69505268c499fbc4be46925f6633dbcbeaf12f9f6676141c84b6d35f8978d8b75e2d905d79e2889c76cb20293c8ed62184e96d27278c99fc2e09db55e1b25a302775426b499d1eefa0678a346913d1b8cb67d9f1efac7bb9231afd492d26eadd0c7eafcf17e3f7ecba3a65234847bbdf98f65d7d512fc7ef16a0ffca087f28e7ebccbf25bdb487f5e53de3fdfe2fc6dfb1fda9f40c75423dd1a39cf67dc2c7250c4aa98ff5fe2f5e5e675608fbc98a69b90509cf57136dbbc2e464ddfc6aed4b0e71ef9e78974cf03fad6af4971)
(pk 9 31 0x17dfc62d0aff475abd5045712b7646a448efa9ba58e212a48e326ef4b79e93b4e9ec05e4271c496af2fb0bfe21a14f9c8c9f50cd55e6d290deb0253e929e86c8edebab00ccdfbe09c73e935abfcc63c99a44adeb225b4998e9646850b91f18fb7b34fd46defcf06d74711445712b494c99de273cae2c5eb1fe020e257a912c9ebcf35c29adda961fefacfbe849f8cf1ffad448cf6021b5f8b9c4e844979873be9f544b9c48a6c58ff49e6b638a8b160f9f348050d820bdf62c8750439df386de7a667fd4ed2e809efc412a2ef2d8c9234f30b6a45b7f064bc70e88ff4dc479e04a94c97cf6cdc828a6e757a8d3c48d3c5ab0e05d04871e7e2ea3da463aef499873de796d45e6c5beb772ccf28a582c39cf66addb0c4b89ed234940e73c1303d2235c48cf2a2c3dbdca5a806246f73e14db2ef99c7dfeb7667ad8274718a5bb5bf078eaa62b8a70ce2968509779f80b52715f88f4c84ed4f)))
(br 187
(br 123
(pk 9 33 0xfa7f2188717522415a60c9d2a9a4dbb7958d5e7d773a97de48b0eefe6f7eb7630cdd16933f1dc4e696a421f93fa5bdcf1a5deecd44561933e030db0473874651cfd3a97d24d3635f9a7ea7d6f4748c5b6a3b46cfe775d2786569bebf38ae76b04ab21354ddbb6126e1fbfb77860dc7ea18ded7a21a0efdc572369e93bfcc1b9bd993a3eb2cf89fcf75125e5745f2e8dbd80ff32866f4ba211fa91498ea6e376323352b33ab09c2bfd0056ecf3751da92af5b12fe867d24aac3f1d0db17e5092b6af0d855a4ef73c3b8e9cbeb2a382ff4895f6f923ed3e3bde76908fcee7369aa6415372d85d9f61619ab794ae79776796bc22cbb859e42617719f189f686fdd9f3733ccf3ff29e54733d24f3c3690fcf757a7ba8ea24cf882bbabcbf21238fd94f2a7c9ffa73176dda4c7475d26d698fbc37b7104f01af9ef3d5e8d)
(br 135
(pk 9 32 0x62deeecc8d079733e5ca612bb7b58ef7fa17bc8b97ca42dc972fe3dc09727e6723a7fe489f7b06f73f38f7fb8f7712866137b72599f197fe992878c67bde182738b51f4cdcbae9e4bff308fefd438e7b191d3ec32fbcc5c458cb9e23fa2a9ff134936c1ecf1b3eac5b3c92ef7fce9721377be87397e50c921b353e8fc05070e72fd267b9c97b4ea459a86c3ff3f3d10b9b9ceac69fcf2e94312af1f4fccd85c061b4b83761639c4cf1f83c8b38919fcf7e671d7e13885f2fa5f85c8b5d116467f7d5fe5d0db8e0dcfc057c1967c03b7a1b392e1deec25fae58675389744e98b9f25f779188d161fef4e380a0e172fbda75632fdfbfd2865c8190a36126a324097f0eccecf43bff30ef29ff9b97e7fd1c5fba807643a8cf299424da13e1e78dbb20f5fe13766671d0923bea1927e3dcc3490c90b83c8b3aae7f31ec7b42e786488df0c24a1ae72ff4c1cd961bcaaf0bc748e00a1ce5d0daaf7b848ebdb4dfb99dc442d9974f)
(br 121
(pk 8 24 0xc5f784bccd4be936ed7386e638eb650722de49e6780dbb010d9dcf6c2af354689e5b3dde42e55db2218ac169f41dbb0d9da12f33be309f64925d4f8b9649f3dcacc9048d338f77d3b53ca1be77513facdfb89fe679486839fbaf1d2bdedfcb2af33f1a5c4f4704a5e7b22c5bfa0b1d712bc9f770dcc70bb76c67e7d0e9172e931920ebe809c4c2eaed3da4c25738adbb0e8baea7b4f2e7f2c58f749ce2b245886f2466a139edfc76d782c2e2386eb9d3d4fe887ebf)
(pk 8 25 0x138eabf3929f32808d4fc3ffa3a0ed92fcbe7d84e50df39cbccef49126e73f886ea139c74935059bb1b9bb3a0dfbf498fb3f06f4d73bb41bc61d38e78923aabc75c565825d2bfcc9f590b8e9f9ed26ee3fe5a48baadbca7cf3efdcca8e9b91a3b47beec8d372adbd42bca1c9d2fc84717711e798ebc3ff44fb2fa6e6a5fe1b3c494695677f330d5e2ba147e5f909437b4fb4dcee77e791af6591968dce16cc3ae85de4014ea3f3d9dc8d2bc5d8ee7908918f3cee3ba69e6f48dfa88e2def4a1a6e02c2937786d8c64876908e9f63f7b093448472c58ffcacf63002bbbcc25f50c94dee4b216d5eba4221acb770a771f6161537a74b93f0373e244dee102d7cb326474dccdbbc8d97))))
(br 197
(br 123
(pk 8 33 0x1d2dd11757c16c59dfa2d2709c2b8b837266ac8d79548a4be2186493dd4d9bfe49ef473d30367d94cfb9d7187d5f7f7b06fc8748e871188e363b9e24b8e13864bfed33abe9edbb15de4be266785d329d7faf11c3aba756357864bc997098647059b5855ec6f25f679d758a417f36b0c9d23e48ee7a8a65bb392af366736123bda79e36b2e994ea43bb8debbafc491d6ec5d937ee1d7bbe714c437d426297757b587385a4f7e23f8ea117478ae85d9305bb4fbb769ed111ffda63ae18e7ed0bbe38cef138f76ac73cf28b699e618d8e99eb75e67afc84470bd736ec979e6bac65893ded57bb9e2653566d3ecebac4bc76d1305dc741b5d36b491a2371abcaf01f8e1322f102ddc8d0dbdaaf2668908e8a70c9eb99914f7f77b71)
(br 121
(pk 8 38 0x13d648c1704f90da34770da2cb16ec38bb93de27dcb1644870b6b05f6cf1af2bc8fbc7723b9c755b0beeec2db0dae722d65da19cbe479efe3dabde65f1b8264676acb5fd0ce46e38862ebf2c9579fcfc57e7be9f65d788fdde7f3a3f9d53d49a82f68b37ba4e6771ce48aee22b058eb161722cead738861eff524f1f9c4f1381b1d3dbdcc723b6c164580c2e8c5b27a7b613ea485dc48ebe61f23dc6575369daf2ee0dd78242f23995c399d8439de7a18fec24950c23b886e1d78886c5a9f29f57e376270e7c4fc50c3a05bf8aef276b18bd1584c8cbe3dd7e770dd490e7b5263a6382cb7bb578b77389e46dd86e58ae711ad90e7b2397ec23f579ddd574f11ecee363367475368ea2c497db198d7fe7443f16ce8c9)
(br 143
(pk 6 30 0x15ecf04c955315ddea083c1652af5648b158e874242a5f09a31b84c2a6d7b43a250156fcab83d5e1ce7b232fb8e6cd532e99de213bcbf62b38bb846ef2e9e1b21)
(br 125
(pk 9 27 0x72bfcd5d8b5ce9250c7f8f703338fc3938cc7a678eec8cbf0e8980189cf69b22092ecbafadd9ff9711afddc4786a4dda1c33c2ebcc68dfc66c94c606e3f52ee1dc34f424324ba8e036f4f1fa2b3d770a122f280a55c2bb460f3db53172eec52e48641971db9ddcfe439625b12bbec861f8eecee7f23b88c3cf1580cba5fbc5bb0c922df5d40b12be9c4d3972fc467748372e9fbef5c3beac6c8a97c92392fff07bcc49e78997e7d44bbb0c872d9c5de7f15d894eafb3762efd1ed0b8904886ddadbe71ff0c497b04fcc7dd93a0b9f846375ce870f625c4b25207ad9fc876d9b48dd4136ef184e1d0919204efe21927c8f30f5f00c3a5b0904eed2456475e14d261549c271282de58c7f7dbc4fabe2b24c7776459bb1fe8724cfc23725c55e377f5def10199c325e6c329498ad5eeaed071dd82d915ce1bb7b8ca45dacbbd1)
(br 113
(pk 8 25 0x5d8559701b0c6dfc5d1b4995663ecc932ec314e780e14c764904fa97b598e5f8a7da420f15f9722f1b162531bf92eea5f84e422b15dc73f06ce8c67eb238b3994da757fc7e3fdfbbe73fe3715e441b5d6f55e2ef99e4161b428ecbb597ea5dcb23f2e9245c3fa3788ba15dafbe98e3fc433c6c8aa156b1d61bda171b38e91c442bb95ec25d713394352c63f1dacf217f1242b58c9)
(pk 9 33 0x37496f4561b2ade52fc858cdaf2138648fc8b231b5ddabb1d05e5b524f5f66ec8d0a1b1ee7485fe8874858e2342cbb3c70e66de38c6799bc6c71ed17a410ca538cdbbd064ab33ec4ba977064ba897f16780cfe3a472b3241233a926bc364290a723abb9255e1b15e17b896d03a7a357647fe22d99ce827420fce436459dc21fe89cb140ec6492170e9e87f6475da2d8c91d42e3a5b00521597d0c9471d5f7440fdef8d2fd61e585a2db3f85c493a1b8fe57f9e90fe193ac39cfc22cfc4e5f8ea859f861c92969977fc97b224ba86f9cfb2ad32c13f8f6fcf44cff3fa85b3f987267dc64827df13c44abe3aa131bbd11c4bebf3ed9e977b0ed3aad85c49853d9f66d47ab18873f2fc7ba11c97731c5b3a3dc37510bbeadee95d25c3361397789485ced1d40ea231cb66997219f6ff9450e1b0ed79b331949d4d99160b16dda7d9186dff09d652efe31ca73cc34bf590976e71ee9e8e3ed3ec8c7bba908fae7bb9a5208ca373ea29cf07dce7d56c7b9d4495224bf9a7ea3b6bc768e77909c7f3f213b887448e6b1dd48fced7905ffb9467a3df18fb58b3cddb36218f71f92474cd97dfdbd0dd73beb643de8bd86489))))))
(br 192
(br 146
(pk 6 19 0xdada2a4d8b0b876d92786d16db092fb442e8b45bb91bbc4aa98121c9ce392b85310c8e29e63ba31b8b78b6ec4f372fd69c28042e367401856d86fc88503a4bf21)
(br 114
(pk 8 28 0x2ee41fa494297d82c58a5430d9ab0c978d66ec629768a55646945a6e55efe24fee12f122ad908247214bf9dcf92d382f2bbc53bd14f434909c7f219f396fe8feed2121d3c3fa7895376b392db77bbf2f9da1b7c962c876ec857398e4684b1b4bc6c8c6db591fbe9743248ac5d8961a7adebfe423a768ffa9af3227c9c6af771f64a9ea988d9f0d8a9b53babe291477bdc7bed66639e971af34f54c4fc88b73e2e13f4b1caf2deb3edce78f9e881)
(br 82
(br 194
(pk 8 24 0x8675bb23336de876c0efe02af688fffb98ced7532290471f21df128a2bcf78773c8a3a8d0ee942861dff1ac53c41e372ae138fb76e1854ee35619474bbddf9fff23bbf98b4605e79ff768b944e0bb6b1548eff17528948e8ef148f7a289f6a48d3c5d4e29eb98e38d3c11a908d4e90a5ad11abc54f09c67bc544fe55b7a9ebe7b517221f6a514aa237713f1a7f050175e77630dd8b14c534cf8905155ef2cf6938809cea7a6646e4c70ea14570599225cadd9161391a29dc373567eb)
(pk 8 27 0x3574f293904e48760854da5f777f1da3678cf513c50c8ac35c91e09b5dae2d20e46e16daf05f14f57ecda2e7be21fc5a8a3e4ed420d85ce87f9a50e7f05e7abf6459ab887c70a2ed3cf88865f22ce5ef90e6a432702f44083bb1a938a789e169f5c837c229b5e787716c6e0f39286299b445a1c84e86d48c057e0bf9e4f15c1e7233ce53ea3e24602426d21c42ff7a82ff3ce4cf171d5ea6ae6ce6d16439091d226938b3cd2f13293d7c7687376f8bf68e79b90e57e1cdea9784f1cef149cca0f613dd82ef1d23e2c63c2a299234e69bae48760909dced63899471a882b5bcace7f678575939125ee2b96991aaf31c779179fa47bb0d3c67c5bf627))
(br 163
(pk 8 25 0x1f493f3a15d0c2cff73b42e3f99f91094957af10e6142e1b892ebfbbe725e6397e3f89c75c629468265276be88d7f5799dbd4f148a5bd610bfcf444ffeef9f58cf4f8a590143bdcc10b92f31a00a138e70e9f3925fc4902f142849da174718cf70929491251cc1930b8873c4914d9e4bce4473dc0294492ed0726725ec2cf2fcda39314a5ee67f94d758fe0b469448de863fe248e674f7971)
(br 161
(pk 4 8 0xb9dab253723bf65b6ec8d)
(br 218
(pk 5 16 0x3dc496a1b62d5e924f3b4d767561b6aed327c48ed2e6c43794fef217)
(br 58
(pk 6 26 0x6c1d3577f7884e0bb8bdc1e65f0a0e8ba2e88e68d1c749c92f05d8ec597ee6c877d353c6f5578864779)
(br 139
(pk 8 31 0x84e52d285592795638bee63b7af71ee2a38f43052ed6f5eefe1d1b9cb16faf9c02392dba1bf762de2d247429fd599f5d582c9f1710a8a66ae2e93bdf77ea444a2bb6c8c8b3ab16f9cfe76e050e3e37a8acd0ee6d5e6a218ab0e615e53fbe71ff04564645ba187f55994d4e2746ac14731c23a90234ba1bf80b5763fa38f7af22b28f7757bd2bc862d9491b491d86e8602715f0089d246abf79)
(pk 9 30 0x2789e131cb7714fe46234eb5a7c537125e63892730279af01bb169ed314bf7de99d3e735cb59a58efa927f09514be0b7d4bcd2e235b1df5948a4f42bda251271a7dc3ac98e656136956b925e8dcf0ebc49eabe8b9e7fadf915b377eecd27359a53e1446929e29ebc72156c78afa2cd2c762cd64f6b0b62d5ea82ef3fe9e8515e79fc4a6927c513d65afe71d564cdb588d5f5b33dad3ebfd82c74907749ffe9a50e0e9c55e9d50a1bf2adacfb8499b4931cae0ee90260a35493f98fbb34c9e69cf1d5044a66c12c761214fe3bac498b5e578af6acf4f769a55e35c2a7c4693ebc6b14128b15e7b6ccfc5b76788b95eeda4471124d70a1ca151a2860474da0593ebcd256c5e7875fc63af21ce65b15a4ded1d368a62b91a4a24c53bf1717f8e3c432a4a4dadd99fde2c5e79c5861455c26be3fc50bc9c6f71eec851973cfff6f50c70af4e0711a9e27c517c05d462f4eb0b8aeddbe89c389aa915ea45a2be8727fbf707b8ef9c2fa5bb5f8d4ed2342eaf46f7229a91a47736bd55e3a62c0a89429a5157c8b535795777e638e9bdb2a45ee38afdf46da5fefe7bc872af2371c0437ea44c709596b7699e431b)))))))))
(br 146
(pk 7 28 0xf31f85acb6c4ac613616ed3ed642a362dcda4efd9261ce2d6408dbf65c871dd160fdddf78e35bfe734980b084c8b14e5fbc02ed34b5004fe88699cf2eef1b1dea40585bd69b0dc70dae4971fb5d9094f85d6c97422dc5)
(br 106
(pk 9 27 0x611b90efa0b237b564ca5d3a9a1e9be494311f98cafb2a6af67e2dbb5263c325e4251210d8ac5731d795f2643b76c32157cd56c0de98916e645b9f1b4ca85794576ec26467dbcd2effb221fd7b8a6e3ce7d9eb24929920b33fc4b6291fbc689e528a9711ff053c787732c9456c4f5ccfd9e6a9b8a47f5e2ed8c97b8e852161f78be328d9abeb76d30dd8b2aca5c39183f77369a90a7a5d49b3ccf7dcd5dfc50d9fbd3bdbb7ee1bb6dbd67a4c5145f5fcd5dedd84c212fc925bf9e14d302cf79a5c2537b902d1a187b93fe1667d93533e28d582c6c0dcbfd5125e7c55be738a153d32bfe66dde9bb1a7c24d6bcd0dc717fa7c277afdc97bcd8b3f23748fe6a2902f4e798dc4c7f4d2a190ab62dafc3bbcda6167321c535e9e9b5377796c8c4b2e33c6e8d1e332fae1caf9723428491a235c55369dd9de71678a1ef4dee98e3e246c54f)
(br 90
(pk 8 27 0x10b3e735161bbcddc5212322ef42167e5c8d2617b0c739567f18bf12d85cfe4bef4d47fef5137714af46a50b5e6d7be81c2a76b9b0b8ea04e6466ccbf77a89aa2908d87f5227194e6faecddea2c33545491cd1a24836463f40e2b2ac9252dd84ebc470af6a8a6ec66aef23533a406fa709481ba92d8f39da153524c7f3f2fe894508fe8c2e5d21b350269b691a54ddec8ee4bbb309c2a072fca1bbdf452d48f560a677683db5e2985cb9a9d544a1a2a6fe269439f70c853c7f1fd3cbf3bacb489009a9643f3578ab6125977428cba65f8a65c934216f4caf4d5e2a5e7c1b0b9dd0a24baa2a32c95f869e57e9114c3af5b3ab4b18534f350930b9ac8cea487c4756ecfbb0da53e6d2be29aa1405652e428d71)
(pk 9 27 0x4bbf9f710c27d7bb9a8ce2a38a1c7f020bcb2b14efb871fdb479c2ba5dde5ffd0fee2afdb13ce497578be36fa15d21c7e80b167e316fe638ab3938ac9869ee1d84da5fe789763850fe4a7b76fddf392eca151869ee20227a5fe9a9f475776b7f1e2e265a293e50d5a4dac5cf9945db7673279bb38eb06c9213a159da681dacfb4c9c5ff2fc36ee3bbab3c15f104f3e24bb4caa41b351ff3dbd4289fe25fe182a67323fbc233dd4fe7e6445f8375fac3c67c1681dbb2fd4759163fa5d73b4a9014c9f8af5b16f3cee658a69638b632cf956b9d2f07eee71358e35fe203c7215c70da67161c54b991a25ebc4a8a771f8de995dea544ed4b894eafe55a79c9447201696ed37e396c7f4685328789c9fe2cd223482373df299a722493531d3246dc8ee4235cf058d5e2bf145c549245fcb8d5fce391a97b90eda35e69b1d8b1dc9f6f65c03bbc875c9c4ef3b9c78e241427e4514c5c9fbbcee9f19d49d442e28bac8d0fd0525ebca1b224931c57370bf3f3b4366d57a5c84d5e3323397ee619dfceaef2f96c46af970ffc4978525d7e3fb51e539cf1db863fb8a78e7f309))))))))
(br 177
(br 102
(br 173
(pk 5 19 0x33603af4f95e360f04b8b6c7e5f91c4a0b77b76f1235415163)
(br 123
(pk 8 27 0x5125e1391c513fcf7886c1fad91fbca084cd4be5f8aeddbeea9aaf709bad9f8ebe9a8c3ef48c85a60184f73937b916fc43f7b93775438955b0186cd497bc5f4f73b59417fe4fcda93ac9cf22e4ddeb9d0762cbe7935033bfe86c679f97ef7d8b2f887e267bb41b35579e27efddd0cbef9d2fd3aca4ba0696b8d5f443a8c9aebcf36b74cf171afd3295eed2178945bb297ce6d5c9084cd4fc8d2eb88952eb51c9d42e0fd74433a84e9f28699a213578edf325e1e2d8f3713aa5479b8cf8d574368e99369088f9e46b1ae5a72c76bcc8ede2394b49958ced0651a937ecbf352f974a1bcc50cca52de9f908ed778d9df8b3f66fdd3bfc469cf37f97b0691045ec984c4aa09fb0406dd2fc85f4ed2fb76521b634b078c9)
(br 116
(pk 2 2 0x7fa4ed)
(br 143
(pk 2 1 0x94b)
(br 95
(pk 5 24 0x76d787dd7e9cf6e826748b7d42a0297dbb125f8fde2ef043af930ff6f354dd8d3e4751)
(br 135
(pk 9 34 0xe212f109a4c3258b231fbe7339bdbd4dcea60a93a27b9a1b16dd504166d1fe2f4ed5b0909c6860b6a635f0992b0a2dba87f5e49bc4d57e5b9ab88ed6f2e45c769c5e23f2ffd1bd19e245ae5417d3a22d2aaf2e51b1c4c725e133e0bf45de13650da7cd0c39c5ce24f19577dbae4132ff18b9e882494bf6dfbe02cff30e93350da88fd5e50c4e36826251813657d633be7df3bd81f85f96d9166a50c4a6d3d8e38cc72a177de3ed0e3fcc7411ec7e43a8b433a9e6bc3646b79e2891a7c06873542be9a1bbd8c36125f8c9d6259d05a4de57fd72de9d42e1357bc9afea145b254da6727fcc472d0a24576f2a4c97ff5c9cdba8271cfd3ebde790ac39f7164f8ff5f1bc459d3ee5f6f58b6ebcbe8c904abd7412bf1ac2c253e7e41cca21cfcb6b9de52ef8e98f61231dbd33c26c5ca97e3f37be267af8c7139b4324ba06f3dec7bb3dc74c138caf4391d375119)
(pk 8 34 0x33c438f3f27bb6c2e49db8a32bde138649f9163c777f4ed350f7fbc9509dbda093ce76b1b4de6bd5e99b788946f91cca3a50da681daaef35937b73cb9c75bf5877995c3bf6c69b9be768bb159bc26bc65ec26fe6dca6f238f7db33613ae70c9e35ed632d917ac25aa2bba9e433d6c394057cecac5a55872bd9b16caec6192b7a26ad3851fe67cb10e779df9e5b4b3375edb10150c28ae7d44f75bbcbdadb1fe2561a4d4117ac898f9e192c58480cbf1d7d6e916133b4d58d3e968cba7792af16f9ac869f60974c76e91641f54ed217363fd2cd58c6caf1f95ef37edba2b8fc8464d48b7d4b1de7fbb7b4ef51214b359f288901827c4e6edc3eeb709788fcd75c295e51cf2be146c7bed8acbae2b9)))))))
(br 101
(pk 7 25 0x319be4f4ed0cae7faa58cfc6e246809f3f5a58da828eae677fdbac77df24de458ffd7e25054e907891ed87053fa093ac586480bcdde2f4bf210db1a30fa468937f3c570d80948fdbb779a70a0f4dde242ea38cca4ded350f7f4ed30eb9ccac586499da60f379096e2a7cc7)
(br 97
(br 189
(pk 6 23 0x19e2181aff3398f3e6f86c03850279e3236a557c71c60ca3836a40397e3f032bec69ff119b7b517fc841eaf)
(br 125
(pk 8 31 0xdebc4e48bb30e7cbe710b916f280bb63cfeaffae92a3be22ed1a79067c68216217db736f133be9b354cd4828bb61c034713e0b797991ce39e5d78a82f627a8130361ed84b41cf54cba2bcb33c4fe7ed974829872f9c954c46f8a559b2586ba4e8ae13461e373de25d048b37a62377620a638e8429d4056ed5333e55e2fa8d1915d894d4ba61cdb099a9054b31d86039f3299b23dce6d82601fd4bba48c854bc333b4c95dde304ccedd91975f5d419b3a5d797115d53236ece6fc52ade9edffa27d55e8751a1446e32158705e8994ea47522140c7566d08b16f5ed3db448edf1c4953684edd99ee249255a99df45d974ea4766cdf78beaed1d5b61732b7a2539b4698e5f4b3b43c713f)
(br 143
(pk 0 0 0x0)
(br 90
(pk 2 2 0x727f1b)
(br 136
(pk 8 26 0xa2513a4979809a9dacf288db05aa639a7c3a827d76ce84e1b2497ef236bb400f3fe6f10a69dffa1efad3ec14cbf736995bd2acdef367238d378d2fc576725c5bb1cde9bc5b61b359c73cf6e091cab329daad665ced3e86753ea7d84dbb12972be498e11fd74dff3a95647799767b4b76e69be86ceaf7a44efe917676b764247349d0ed78c9e22d99f3d82639f56f0b809fc26769ede6f920da0a9f3aa59191cd35f8d37)
(pk 9 27 0x366db4a82f24a806d9bca0e713cdbe467524e7d796f4c9ceddb30ea98ed75128ae4158b0791cb0ff131c3e91fe05a937e14329c48ceac1df20b9f8c1b782e784e71082c583cc39186c0e7d5e82edaa9df81dbd0bb85c33542e7162dba7f0206e584d16507e8c385c962b9db41128ff058cad33e10d1916742505a826da8a4e1381692f7cea633fc107c8db63a213a0e191fe6975253189e78ae12a305ed145b76098afd39eed34943799bcea2b9a4df3fa15f534df661cea5f1b3a249c327541ce29e703216639b32fb1a147fe194125cf6e916360d84d86256ec2509b0c75bb76b52bc3fc5f650ce79a9e46c13468562c1ea269d57d0833faca09bd12a88ff42a5a55bafaa0e9015f8fc1b376150883894725305924489a4fd3d4e41dd376f24fb6797394d4c2d666a7f9bb61c33ac52f6290f3a9ad7c1fe65a0a549241484b67b079c93a9acf8926afa769ed2a3fcbe6b3f2b941131bb3b682dd351fe61c3295078b9f5d4cea5f09a6e208a2a9b1e90c9d426529f1fe7b07c283ebae836fced14cd4d6be753db550a9f54c1ec31b01f1))))))
(pk 8 34 0x14b7a4fef42a81d137b8cbe13b16192950e7eb57ea5b30e5d619077d8bb5e63d33785fd36506f3de7b1e95ce45b0d458e099c96ed37619bcfac56a3bded7e7d6dc1e079f407151c42bdbbc8eea1cb4d5e192af56e5d6e9163627ebc081e8436c873796c8cc7de0b32b54746b879e425d26eea7d615ec367db16035791c1edd22c04fef2639f468cf57e9b360fe03afd36edf5866a3a9b88fde359f34b36ed))))
(br 102
(br 182
(br 119
(br 106
(pk 8 21 0x2598e2b2f8e1cc737cffe77797e6af88bf1fc98def109ca5152a0b6db49e2df1b31a345fede378a82d2adb6a8ff160fd097e524686f9b06ebc696a428702afc7fa852fc1662da1bf737cfc08727aed942b0fd95f61cea44954232b795efb9f39bcdbacd23f21e6cde90bcac14defbe55a3ab9b4acd57032be8d27cab3694d9241f18fbe2cc62731f3ced6f67ae4ab6f4caecc3f1974fd6d9411b172b1f7972a4c599faa1b0ffbcc7af2bc3f37f8e0419b26367cb38ec5a7d039bcda50d0731cb9c6b241136eb3a8f9d563230e55d98519fdee63c532b9c68d2146d366df4fa19725e5dfb290cb0537a4c87011bda1ea8bf6a62f3c7514f8b3dbe4bfbe593de67e93b432e7bb33c615bb35016d66e39b5f38d0dbee1dde7e54cc9178a11be8df3)
(br 139
(pk 8 23 0x1a458dbba190994cf7ecd26fdb88ac85cb7731b7f70ff599ec72dc73b7a439eecc061558b6a1b286e397cc721ce1f4bbdfb7d348137a0267b6b7e54c66f54d78cf42ed1cd2a1ce8500e6fa65e56bf10946710d93297cc76937e58738085fe70560b4c9cbf67349c1503579b4cf951d9cacb6ecd2423631c2b5072cae1dbafd80c366d3b4df0237d072105bbc4e691b4fd8c0707facc739db82208b7dace643e2c026a2ba1426a98555e76a9f33cc39399f8c9)
(pk 8 28 0x5b90abc7e19f552ab725485ef8acfde506c4eb39e76be82683909561977b3d39da65f6962c8d32bfeb2af0dcbb505a4ef13b48b71d8b6ec5721378cf5fa55278500df3c2f4a8237c2b1db8d36e97803cf4abfe768ae3221c85e2cf8afa3cb9e363786c21a1192357d1faddb4b70ffcc4e1fd79e51eff98aeecc270c95b90aea7eb25410febcdeb68c6afcf7def2bd6ec22ecd160884ee44e76f8dcbeb071e5444ca1926a5bd79f9bdcc733175e779f8d6e4351f82dbb2341df5786ced639b7187eea6f8104ce6b91eff9b179eaf0cbbc7c6b1feadcded918ed4dea10f36537a00511679624bc32c332ade558ef2b16f7dfb89f63b3b7449bdf49dba2b00ec7196e464bbc273a9f87eda31dda6fcb07d9fcba9)))
(br 113
(br 135
(pk 8 34 0xa46ff3f95195ec225fefba7d538562d07338adefb75fb21c4b05e7a7d7cc597cf68cd68b08bcf139bdaf0adbca44d98adef8197497f4e22ebb4af020b12ecb38a4dda190ace5b3dbade917e6022c5fb3897c064b676eb7b5e8571d8b1b16201ef4badd7df2845b1dac265f62c06fa5f808c93167d036f7bafdcb1f29ae739bd3ef958e42bee0de7809267bc77c1b459c4759f35926c70c93efb337a753f1d41f70ac71b237d2fb16ff88f3ccf9322d3f2c52195ce09badccb843389ad144a7dabc253e6f62c39c8b5f795f4ba97f1)
(pk 8 26 0x8b7d3362b01bc4b62ea1cde2154e79099e8c52360fb2873ef1499cd74a98af93ad9c3b991a96b9700ccf1580ddc5c9f1e35fe6645497e0335cb9e27e42b36e20a65c7dcfb3c85e2032fe14b13363d8884e3e7af25e7df59cd14dbe505f6f5261baf0fdddacfb7d36bda7d2c2e0875e247766c6b4fbda66ce5c4af731cc8e298eca4f82548c91278522cda969f33619213962f69198e12176b25dc76c42bda97d8d994ea939725cfc52048b7d1dd7e645bc87388f79e3ab681602f6a54bf0ce379eecdf4480ccf0fdecce5d4f9c487343f125de2152fc064bfd22cb9cf37847581f6a58725bab59e3ffaf0c94f84eeccab31c5222035b33c8e28de967114e7a4e952d92f237d2fd9bd531df39b7c6ab3c2e11429ab5cedd2d8dc8b38864d9))
(br 109
(br 159
(pk 8 26 0xcf0f6d77c4cdd13e7b1a7ded3a8cbb33c79b27ee4c15c4fd411c4b6653ec329f3eb1f547eef7b6099ed5f2bb76424fb768b0bf3e09e3772bd1816363055ce33ecbeb70cabc84ea71851a198e79466c80efc057beff82dde1b389d57e631fa4cca63770bfecdde7d9d4329bc2ac8b6370d8c937cfa17fd9c2a0e2bac8aa5f5042f257c485b70ae8b2dfbc2aa0e46766bf176f7ced5cbfe138ae755b0d88511630dc988c369faf38e9)
(pk 9 26 0x228439ac53f2337c15c7ea99e5653b4244871245bbe13add1bbda8f1a8be24ad044a17cfc2d722fd7e92134d10af5b795bb12b165fd217211b08cbf6a1921288d846c8956aecd7217457791909173e5121c8b4df9a47e51693ab552a1b50427bb4ffd075a3e635f925cf89f725e120bfe8f1136e453f0f360a72366a3bda439c7fe6ed25e4643d7b89e2b70a2b9286a0f895ebefa72bd4da1cee27b31c324bf4a8fa70f2778a0ea98c3eec8b0c921bd760b0875e7e219f0e7051c5f59b09547a47ed45fb7c28151c614166df35b9aae70dc1baf072b7097b8d71e6cf2d904edf3d8273f62c3252aee513df5bd7a9131cbec587397edb37c6fdced57c90dd14123778c297297de57b8d30e2fa8609a27dcb7af16e5df7837f92162374bcf30ddce38b562cb747a4d27e2bcce3627037a5ec3d97e6d4f9dc321ce711b09d65aa3f7505fb2b16b7a269c66adb17f1432b9d3ea086e0b41d5e46870dec297c4ba53709bbc7e058c5c297cceca130ce3be839093f5e1f7d28cc31b11b4c515faada1a19ef49d0dd572df35420abdb33bcd50ab9230da826db71bee611a8b6d07779adfe1b895739d432c61b3666db2597795cf))
(br 146
(pk 5 19 0xd23f4bbebf737b197f6484eeb92c4eaf34b294f9b47573)
(br 121
(pk 8 24 0xa2005765df65d64fbb3ca7c454f3da80301a2db5f805dadf090172e5b3a895bb4b3f33667bb9f391ab1144ff18eb91288b99cc6faf115ca1919be150b84836fa0b798257d536d8b1f28271535294692ebf3ca7e2935789da77f94ba7d2c5edf9267ed8d5858fcddfc6163e7bba2e22c6e71dc5b96f684cbe4645b742adb352fced4cb3c2e5599d8c7ec705bf154d8b517b3acf8a401710b9484c3f2c4ac8cd688d51a956457386e9f31c075e0bb2246ae70586e9f19d496de233e780d2a55b8737c5)
(pk 8 32 0x973f3b74b1c5116c6e250cae58f2c1ba1788515d63895a8c7cf017ee6f37a6f8899e26c8376d16c6e19d2d56f4dec2819d2bf01286512fcd44a7dfb5917eec337964490a859e5cbe9fbc5ec2dcb8fcd59f8c0cb73a574da42cf4bb88d2fd90be80bc5fb9a5c47e0ddb49bcbd904e333db92a428dddc7b59e3f6184ea3a4b36e838c7a984bf72866f088ae972ce30c84d266d3bdce0c6da12427dbf7712db7a7b01a26737a5dd47d63b7a6fbc4cf128d0777b0b84eb72e9c5be66cb646b229b80a5ccea45bf3578873cc3fc6af5ce1ba6eded106f2ccf79b7a4bc63dafd03ae4ce9922de3a4deb787e2e0bcba655b6ac51e714a58b6f59e464591a4277014b85c36035bb550a6399b099f))))))
(br 158
(br 135
(pk 8 29 0x24cc30309f8efb1c9d5ef8d44c63ffca3de4cb5cf73ad941c8c7bb2abc039b947cccd8ca515b4dd745b036b66f6a651ca6e11799aeea4bd5e9f0f08f73b692a1399dba9f236ec8b679b30a21e8f51f6b94c8246c68e936a3ee6e7b995331431e548b7d6309d3ed73f1a91607fd019d40507233296d3719207dc87bbcb44cab928b36e22d9ee24df04322c497455058effe86480cca2efbe3679e3e98e66de6b66ccdacf9571c01f1cda66d9f24883c6cfbba9706e4c7e2e81d32552edb6e91bcd531f80bbcd58c223a938b6657d3792f54d8c8edd9a8912fd74fae4ef69c52573cdf7b)
(pk 8 34 0x1df9cde6ff91a6eb93431b8651404956eeecce594ae1a7e8a4c571ede7ae713a752f915ae6adc71c8aa5f3dd727b3367d6395df3882fba86ea9d10c97305a3d5e61d76592da38e81fe61926b98f3e66cfae20625ea204a2d72e9ed07db1cc1e2fc5938ba71459b609c0f3cdd93ef1afde930c83c16b93886eb32e2c9d0dc48e3a624f4d2e734dceab2ee6ba64e600a4598e179c51d0767a4fbcc3962469b99de67b96c32972e84b76b9d2a775cace300ebc421e5d713fd679489d4a87b8acadd926e21ef5ee424b9c1ec72e74c7d8ab949bbabcfc61a38277309592dae59edf))
(br 166
(br 106
(pk 8 19 0x235eefa459969809dfdc86f8e77dc2fe4c8dc0a77e360d8df957009f73904ef4db3f37d5773638d57a9929b90e6dcb8fdde0b77ecbcbf7d5f06c5fe98be8a6bbd25d187f8cb2c70eb998e1483b16a05232ae5f863f7f0a6a429fbdfa44ef1d62c8d42b4fd06c39fa7354c750a97964b7c6ac6fbc9c4bc6bbae922fbeb916dcda63efaa073d92df3e9f9df4889c6f5f5c821391fbf04ed9be3f3eed52195)
(pk 9 31 0x3bfca6a42ff9c42eb9139dfb17e6654dccd871637b9160336dd53ec59e68efdc2ee61d0e74fa6eb9190674cc6d339b16deafc47d5288fb4dcbf5ce97693bb4c32c6f7b209cfae67e1eee22b238fc75a669bccb6f7d8b4c91a65d21b3388d8091d796689a741736b912798beb211099086497986853a13b54e4a2b63de6e2fda9dcd334d96bcd7693f35d1a2ffd715da64bf41f19a6f341d3277632344875b63f09dcc4288abd6aed1ea01c7f3e47194b1b9638062c9f289dbe186cbae45beb55370171d0d9c80c27195184b1ec9f7904b21ced76f8b1713ee23526da5966c138c654f50e71be2715fef8188d458fdcc63807aefb8bb71bd23efd32ffb0d64da5b66d266a9b86f4a89bddb41d8cee47578efe0fae2e75daa5f468361defdcc03e60cbdf96d2666ecb56dcd57d6f908f73a19efa48d5b9cd7f9be3a062117f904fcd2d51fc595))
(br 174
(pk 9 29 0x7cfae712c4d741e55a43253e5d35d078a0ddec450f239aef663946c9c4aeff7863eb9f67105962472e8aeb204246985d31de6f4f5a2d773037b2190115da60dd8b5d66ceb765f633a84e3fe13839166ccd77a5f7975d3e638a5d5b84e512eac84f72a44472e98eb3de451aebb762b97dec3db53a8acb9a23a9b9740848c74c9d4d51424d76f9ecbfa463a174cef1d6051c97d73adc571d40b9813bbdd5c4fc77fa5de55837eccd41beba029574a877dadd8d4ae6b8ca7c7b172b56edae17366d38a45824089f1b96d324738b76e61397ceac6363ab540bbac5059ec639bc8e3737d65dc0f3163675766ef1a74d7d373898cc586fdee64f86ed3720dddc6398dcc32cdcb81bb997c266f83ca0eb9c40875d22c45ccbeb66b8d8739795011fe2c45d72c317448650a8a6a8d)
(pk 8 35 0x1bd517786c3253e1f97c426f431df70a5c86e6bd99d99d9dcd11aa865ceb9c622e5c4add9f964116ed8e3aecdcd8ad0712b75464c85191162ba5daa43956ffa4dd4deaf80b42372a22c3627017787ec62fae66cd2248c1f8e39f8ff0583c048cab952862578e24d742178509c3f5f4999bd306bbd23e93360293779a62ea219210d9bebf388c70305c8b25dde6edceb9de36033367bc58d70269c2d787eef336930191a4e1923ae61f79523a3400f4d16c13c69ed37239c55e3a6f91a236cbb8deedaff2ea4c8b38ecadd6a251fe839ae858dd985d5e3dbb92f3a9a57f2ad50c8d57c8d7780da6731cc6d8b2338864c5)))))
(br 135
(pk 9 29 0x6396d739bcfe69f99074595df1284c8c5b7196dd1fbb43f52ffb7a9f592f92d7e116715211637660dcb5b8953e6380723403ff9da37ee452bf1c6ce79a61b59f13f7233eedd3384df48b6db76f12adbd4f97e3f4abfe53444625ca86cc71fe9bccdeb938c28e2cf3e8fdda6fb519e962bb15d3ee3e9837e21384cce493661118bf15f2ea6eb71599e8dbb35af1c38d99cdf09b7a3fc28b985b71ffe8ed38b5086de9d57e5f3746a8cf257ab7a839ecbe7f22d5e755ca48faf6b766c7d8d5dade5babd0dabced7fc63b53a96e8cde7109cce5bcf5047e60b0bef4726ccfb9c427a440b082a9836fe7509d72f65c8fb81e2cecfdf017d9a48d48c4c035f9ff3509d7c3df1b235c8e6dd9bcf12a5d85e0333f0df4b7490e25dc28b785ecc2ab7a6cdd99aab598f324bc6e98bebf16c1b6bbb2dded293aa7e77c24f9b7c7110c93aef9bd2492ad98fdf4df54cbf6eee47670a6eda82cf92be209bb33c6d0a45aa6798580290549df253e3717e67a4b7f8eb)
(br 139
(pk 9 35 0x4f2820383616c3125d5ed711c47258f360dcb1872ec4f6d1dcd52cda0b2373695cf0f6e66d27962fe7d2bfc4fcf3851c722db1ec6e78949fd0a96e392b6461dc4f36d09ee22ec8b6c08ca9d426b12ca54577db7cf35b86ee1c736fad88c033dbeb3d6471b74f1edfc4f397fd5edb0b86e9566cf31799c29b2ff9b4110bb225bcf79943de8379f5c87f37c10572f6a5f416db0df7b950ae3ba93b5e21be6c6f8bb76f7ddcfb97e0b2161b6cdec29bef92efd8d48b75e25b09df4fc7f178c6b64923938d980522ccf9f254ddb6deec9bd14f9a14530056ec272db39e6da5cdb99e678bbc4855f412dce6caeddf32919da0dd7820926140830ab72fc2a7705eec2ecfcdd376750bc7b9ec29b4f1ab754d0394dc90ae6d087e49db71d65cb7a0ff7afe324af3769ec3338a5be265871b7c6836fb1cdfdff4b6f5729f5d0fccf1737cce9f058117eab)
(br 101
(pk 6 24 0x32889b7599c8c8d526be1d917fcea1787275be96242ff994dae255864adc675d0ac7e0411c69ba59bcc777)
(br 143
(pk 6 18 0xcf58bf8e55e1c8dacb6dc4c70dc5d9f1f5dc2a9386c3ba79c80b7af6c333b767b4af716ed53350af88ba33bbc2871cf6ec04fe7742b22dea921)
(pk 9 30 0x1cde6e6fdbbe852371ccd9d4de55a64058c46952e82c2ee386f99b0453ded529271c56da3f14bdf27bda7b4a8ad0a7ddf4264633f1c063a80efe36eef9e6de1edfdda3de3d313edc31ab70aefe1b14362d814fbe6d739bd5ce01c36659e96fc387aa4282f1a1ea9190bb1796eda0ffcda7a802886a42f752dc6e4fbd8f78dbbe01b7eb34d8e037a6732b82e58df328ff2a46ffadc22139b45642aac492309d8bd537b19ecc76ef8a53d3739e78b7a086b526cdf68276bdaff9b40ccd93beca3c6bab19742ba79cdc41f77afe13a54da7b0da3ab82de2f9271d66fa822b2e9bd4f4df761ecb69e9d5e35862b6d8bb716a9ab9e36024906cf58db2217b0dc386e7562cbfe2377e30a9b8f6f16e9f8c6f6c5b7873f16ecd53c19672acd51fef4de9bcc3713c68ad372acea679f3761b3fb363c7556e066a8fce603638e6715d037e695428cfe27b1dd9e4f6f06c3a898aaeefe17fc70cc39f6d88cfeed1dc048c924f5d3c5860dbb5c4522f1953fd3af13be31a5deb0dc32c77cea2b2ddbe17b190aa99d58ce2f6192558325bc4f3eef9752c04c739d9)))))))))),
(br 171
(br 117
(br 135
(br 158
(pk 7 25 0x1a6830bad40e5b7fd738b6fb6b6bf97799e208fb991fe8f05f8e16d8e9382adea509dbd15dac163fdc77d5a9ad1c5e8d75ce4bd1e65470c94bc8d997294317a1760b76a09486569ff838c7fa849c7b911e7f9bd6c8baf183cd88208aaefcd60de404162d838b48ef7d739fc073c5d17b200c78aa8a1b983a6608477dee34c383dae5606567078aad25)
(pk 9 28 0x4f90349d014abac8868f77e10b843833fa2be80b164bfaad2dae73bc41cbe3ae73296ca51443c6504d9ac8aa120b479e64f589797a02bccab23855bd37965fd1e6f4dff2fad412d6174053fa3c2f4cc05de60a935b72e77667dadf9a65709c6634e54658347ad1ee4add12ba6839316b1cf29ab7db26dcc8b59c6cc99ef33adcb6d3478e565261badfffc5920e25e5834c98ef2b7c10dfdea58ad70492d75267533adfade68032cc1096cc2e55d068a50cdb41d2af5655e3c370c8947d8aa8a02122b709fbd67196e5967bbcce33058aefadd0b8ab19e357396d49143708949d4b641cc3f7964958c2512d75ba3f595e847d51ee13b04de58bdf1960d6e1795bae6cce9388efa994168fcf31cc6121eb053d79b8e52b2dd7be55a94dfe429930abbc57d615c155ffe416cf33b176e41fd18b673b3c7ae2e99c7d886c784b94f1a2e5b245afa01c162ef1df5bcd6bb10f574bff948a5922a08d884e9941ec8dd682aa18bb40e59d36096c96b259930aba6477d85577eb97258391535194def35a619a00bb11296e5d4f45cd8eb837336f5822b0f))
(br 123
(pk 6 21 0x619915c666413ebed73ad1c99d9e0685b772f5438e65ef6ea4d73eab5dbb3385c1e33152fced4f5bd40e776b)
(br 140
(pk 8 26 0x16fd8f2c3d79bdafa36df5bb848b472ae15093f85cea35f3cc717a52153504afc860cc3ff30a5df5bb2fe541a35a992706c2f7dbafda4ea99aabd9667ed990564ce156ec7f6f97483fd22de4cf3ebeb06662103493b66226081be111d304449f7bc83b24a90555c9303be55cf77eee6d732a256a1e7269387ac5a1ea7b91e5574378de2f06c149c73ff157cf33d91499749727323e5dfa542e75dbd8985bb01b752a96641b7e0a9b34b6c497e4c16f92fe9b79ed3219712a5be1d8b740d35f22558b79ec5ba5cf9e38c5d96522cb73319e2bff254571269816ed4ad)
(br 187
(pk 8 26 0x20db6cbc03a7a6f2da7c1e0916be154cf1a022ed424707be8aad72d9d4d7b72fdbe6bef42f718ccd737d8df52e6dc835d20cccbf3cfcbf81ce2f4ce9eb768e37a5d4f51cd580bb584b6d88c6d75a5b17bde6363a697e7f8226aee5bbc9741e20ef7c7fb7ee73435ae39941e55bcddadea68bad98ccd79f6c4b65f8a834f2796d888222eb73c6a6b1891da4156e0f223be846e344276a79c5e8ed191765f96da678d3badfbfe2d95087bd8c6f2e81c3fe354ded3b9be162b)
(br 120
(pk 8 26 0x2cbbcd5bbeefc56c2d620af367154ab80bbdc76dadf2fa6cd2727bae4aa3b74fe54dae1931c5e98467f23cd963add6813ad49dabee785a49ca73dacc8373b895dfae54117ab73509d327b98efa5d0791d7e3e48933dae3bd96ef91dbb779e45cfefa6cccf93850fdbac55325fc1c086b49bff283a133e3c5267b094809eedd5a0f3318e293796a4d6e5b31cee2b15799704ba985ae6f23be8070c7156dbbd2735678ad1e5ca477d0580bb4777b8ed7f2da7a1eeb6dc3b454ef2e3badcb65d6d879d4156796ccea53dd8b1fe0b0b91cea7f5bff3c1)
(br 97
(pk 6 25 0x5d9f49d698eca78d592b76e9f7626c4cc1e4715158f76cc77d63bafc15bba105caa22cbbb23be33561)
(br 105
(pk 9 29 0x77082c99b3795276efb76fa5d6e82c558477d8aa613a0d39c660ce2e779f7cb6e4f695b7ad85721bfbd1c6bbd19e4df5d731c198a8686c239cf6e916471f6b72385c07626c654db768ab9a1c9f67f88b06cb8159df6f1ab62bbde0b9276bf405f626a976507ae73bf3c846602371de2bbb00b16b707a55069922dbb21931e4854843945bbad0cabade8b4c76f506fa1b94b52a6ef3e03cca679c9742e67fd5b87fee83573ad2122c046db5c58e5dfb9b57a9701bf6b41a9eb7aa9b3df527366f7c992501a082bbb359ab33158dda954d2625011590a65dc082a42cbd1740d777506562c68684fb6a775a9f0141cb62b5ce2d49e4cc913a82d2e330df182a6788e6f31d6ede8a817db0d215ad71bdae5d1b9b1331db2e168afd26878fb29c22d750551732449bfc61db06d8916cf16fd57ad4150bc10d5eb375acdea52a795d4f4cf6bd716ba8a582e33eb062d1b8a5ad061b9753d2f4fa86ebf1760a9569511175da0dd1d3e11f5dab7641dacd5e4ed4b80b1fd16a17f)
(pk 8 32 0x33eb1e4bf6a837d01b4f5c722d76b7405bb06e95418867fef3639e6f22c576f4a5f5bb6ad30ae7d1562d534a916de9209fdb66120f6295769bd682bba2d931fd7e2b471691c5c5bafdbd1fea9841699982b98ffec5a82db6f51e1769a4c3719a397a20d2ac2d508472dd7e5b0dc54fb05a6b1a832e35f96317681d1ec58ccbf4b8c9d41f6615acf49df420865ab5bea975bf78adbd47bc84f762105b6d32fd9e396b47478ae0c953f858b45c77a3c169ea38ad6ec65e80c673e19c8b67b7506c635fdb7ab56e111596c72b900e356f6ed3d639bd0e7eadd822d434b74b85d0396da68f210697e75058cd26ba77))))))))
(br 135
(br 162
(br 103
(br 116
(pk 6 15 0x1ee7b23962834bc2f301b94b29eeb7c33475173ce64fdb79e5dd16f84bbe30f0b22ff96d32956e84565a823f5)
(pk 9 29 0x83bc98e39479aaa564b130f856c1798e3d3eada33e183d31dbcd547529073e74c962a5339eeb7e53c9aac35b55986fa8b784db8cc2ba71d64c3071e7e77d5f43d645865d5b70ef631cd316c30e75de9eabc9f563e11ee3c36fd71b5d8ab3eab7ac83b54c32ea0c756dad8fcc3efeaf36b25ccc5065e4ce25722515ee131cb66df94cb1b8e619534e0e33eb794f2a392ee4d47b8a187d57cee38ff645c3a3cfb36c49ee192d97573f54bc1b91cfab561ab2ade674b352987cab92eac9577905f59eedc8a3dea8ff339c7a50c9e49545648e995b8f78dd4339560de65f38ceb69df795ba6f094244ce61ec92cff1e5f2b1254c26715cedbb1cf661fa59c6f7cba7bb559406e7fe0ec88baf7c82d7a75832b336d627798649f0ed8affb18ecf6731df2bb65175b6a57d5c3b2f33a3c2749c2ec5b68ca53727edef8ff3ab1df2bbeb91f4ae152edb9f68eaea215caec2abbd442aa42a8b87fc1ce8b95b68f25194a5671964ebac994b1deebf25ae2883e412ae1ba95f533857db0b805ee5be2cdb2509dad20b4c993a9e4eac3db2ea29071eb71fbdb41e2df53385da6c3cd))
(br 139
(pk 8 28 0x62c1ab69e7348fae7b41df50be8e9a93bff0ae45765d37822725ce83954ab62f4c5cf352a1399448d6dc5ecb1bcfb1b31bb6d79c2e4dfb9b28665082dca9926ffc7314d719479d4a5acf2c15045e8417365d0c9b4ca475e726fcea5299378ff5ca2ad8436be305b6384885cbe6af7dae4319b9b1acc9d425f54db225e2cea931c85c250142a33063edb3f94197cab92cea3cc5a3cb6f314c5fd3ea3cf18e4736bea6734e6b181)
(br 173
(pk 4 12 0xd9e9937edcaef12a651e5b2862abeab9)
(br 109
(pk 8 24 0x1a6ecd1486798cded8dae671284a222d8679f410aaef50c339a6785425d34d2ecd3590566b69411549a7bf68cccff3239b7cdb767385ff697a596350437e114d7985c27367072c90734de490c5e9b64cb2286da0f08823a6ea24f3c21b66679769bf0a0bd97caa2fbfe2adcad330e0e4ab0c8dae25ef971eccf1e3791e23eccfaae4973d86f30bf9fa67512619f4d75be13dbfe9e9565b0bb6731df5cf089bde6f5d8bd47b5)
(pk 8 25 0x37d37d41e8f32bbc7dfb514f23ce98cc482c120b7d51b6c4ab76be7949a7732c662b89507148cb3fcd3639f390d4a99290cadcca7cf72556e85d33e9a294a641e638956ed71ff1365bc839b311259ee199bcce120b6e9da46452ae7691f911fbc6eb706ea57225f326b5c1efaa5a2ae4228fa0883e9acc9934c33ed6e753430c894ed4ab728abae479ec6fef77e95645b95f52695458a97cd731401c59333d483d2f90cecc49ff20fde76b1d67181f5c5eaa0e2b897923a4cc72c4d0d32ef6183d6f2d156c950c899c255ec845e62f42083c7be472fcb259d4aac90511d6e1e50d4a796f3de185d91d35f517a0f524cad9860ff6a3c61a3766b77d6ea54d98544b503da6c58ae190651bdaa08ab97a76adfbb303fbca1895b6fa9375c550a96cefb997)))))
(br 158
(pk 9 31 0x6f6396f3528ff17a7b7d4c24a8ae3ad3687b8fd630432b46ef331dfb3ec8e7b2d0195df96104cadda3df56b1fee3918944837b7aa52ac3796c6eff2ea25e1295cee39d4da1ba2cc8d32e4cf85f53dcb36e64a514ac960aba6934a80d9f858c83fd4ead74439791736cde96d40ba839bcc2cb82a55a17af52916b9209b91c9b9c2e33eb048826b4630b599f26d238571e7961751fb37ad6b29930ebac94998adf34c3c33c23a6b9966f079f48b4998e196a97132d4de81c567525f780c5536841c6797b6bd71f569b76c33dd140c616981eb91cf61523f597faae9e9746bbea43fa6bbf984433db6c270aa4fc92c5d1cf95a305c7961bb5d4532471fe69b1cc21e3dc51bf5863e1456b635a3ab5dfff625ebb5830fab76f2b4c2de7f3ebae0cb9c4a642d83753c89d8c592b9d9e7da658c5e849eea56b7952b85f56381fae3f6f255237bed705a4ecf6a418bd9)
(br 159
(pk 8 29 0x71fbd72778fab7bb63fd6e06d66daae62d498b45bf60f2df808ae47fa2d6b6dc1cbb3445f988b80a176686e81ddeab6e8b56c83a32eb6d82dca45bd76992862ed03b7affa69b32ae31eca9485015ce373bf597cb252f5f0824549ad5602446f34df5ca3f26d8b6686e796396ff748e3efccf2ab17a3ed164bfa0f3ec1c19078ff7ab80bc90aaa183de1db7ed4a139bedd239bdf57d79956be524e73debd33f803db17f58545e9a6fe45be98e5ae41e662d1bed33ddba2b5b52bea0f6f5deb252d6b96b9b42a4795)
(br 173
(pk 5 21 0x288df079b3158ae0b405fafa84e6ce6a3e5957236323d49268b1bfe4b9334aac9fdba5f)
(br 166
(br 167
(pk 7 20 0x698ce13efcd57bb669fd48e6f7d37cc73c99e88c77dc66986ed0c65b7eb717d1935f57d3f98454256713ce7fb27d6dde4f646ecc17ac755bbcc374dd720c83a25bfd737d1e6cc4a0b00f4c41358ff12b5532c66fb5cd31feda0acd28ee53433dc5)
(pk 9 38 0x12c25e110e6bdaa3be61e6ffdf0587f882e1c97df9862807c74f4cf3b7cb62176caefad2d8b70d724726fd325f736ecc064d12616cc162df9574df658b714c375d893eaf7f8b316a4c597f59f45c71e58411596cdfef06ab44d5a2f5d99c97b573a28e56efa5501bfe5b6985659b64a37d1c4336637d9780c726cc4a859318bfab4d2615173a127b72c43129348e9e8ad15321e886baed6e6fe2c4e0c584109dac0cc5b3edbe8949bde47c29eb873eb7dd46fae72dbbf57ac62b36ccd6028ea8549cd99b7deab869fd432639a191cf67d56c3fc85f7c32efca70a4c9af24d45b5bb631e642d93a4cdae1c8e7b63294f5c826aee6c03d6a45949aa458dc3a7a670bba8a2d6c137dab862ade3c9be6195df2d1eab08ac66f98b6391de62b965fc280a21b7a392ae521712b5b78b2515ac1521b16366ab9d51e157ac481a0281bb3ce6fbcb84deb1cea9eed9627b354bf21bfe52d8b5ba02bbd65ae3a8afe3fa4ed515ac97df5728ce3b6cfddf516ec9f5ef26cc8238de617aab0cb34da12f32ada6de9ab87ab47bba9264e751105e7ae38e72de518a4e7d61c84b8e430326aae9e86f3fdfc7f588fa86e71f081b4c24729617fa7defc9377f92383))
(pk 8 36 0x1aa1fef25e4edb17a62d1934f0c17707559489624abb920e20916dd9f4ae2dcc883c2ee57ec6da64f265b7741387255b9709ecfefda7a6f4c8dcd53570f98551f7a61e62c219fe15b61048efda65b95d469a156e4c5ba30642b7dae34e0ffe41b5fbcd9830cabcc8e6d6f4f6c309d52eb6e0d0a939fda8956bc1c515649e99aa7bac4767359982aad36a557ab7a7b71c8e930bbccde7f6bb7129063a996581feb4fba72cb91531f09ab2737a2e18df92f2ae9f5162d936b0c58bd0ab5e55ce93671b4ef259fff5cd88645b5d73fd496f6894a41332b9d15ae81d43145de96b48bff9b30833e90d26db96b5a806f7d4ade99c2fe66999cd))))))
(br 123
(br 140
(pk 9 37 0x77adcd2933a55f4ab30daeff834cadd949b3c67f37a7c0570ec40bf0f79ff415bb3bf0cc2a4ab37a94ce30e0bbc905d0cde1e9b3619052ebfe0dfa82aec4a64cfa60e1378412ac37529875d26520d6199df6b4ff9980d6ce073cb3e3c9a6c44156cb1c99d86dd3fa130ef47d5f4de5b96bf05f3fccef2bcba48b9bff920b2adbd49a64aa2f5ed3c6b76291bad9f5b42a869f5869452d99ab87a1fe7db220d6ede536a6482ba8ea5da073ebea0d5f985f73c84deee7d5e772103e106eba3ba99a9f47987da7d5f8a5ed75635c99c036f1f6ab3fbea4d679ff7a6343a624c755a83cb6e508246dd8b5166ae1e9a637369bcd886935e4a54fe309865b0de59a3949c4a9e99cab37b7a467fcf25834bb34d2e07135072cfea5426cc0e57df78cdae74f31dfc920b0c6642df)
(pk 8 38 0x2e268bb05e6677958655987615a99368cd72de9bc9a1e41bd945fc4f8aab9c3255b0c2f2c0735f4ea3915d73956952e92aed135f5cde10bcd58e5bb4ac1855176f569b16f5c82bac427d5a4df8542d97b16bd720c8ccc337f1fb8349d358b7d3ddec4dfa55a54fececa3d8860d34a2b70385ceb4aa21c985a55770b42a2b9dcde3383498bb6cc329fc5c9422d8b236edde5d3c936734da7b339fc6681d48b79e3c929d33a8f79132799d5a01df7dcb6b94af519bcdacda252fc27c269c984bd776af8c1f2ee087e4b66726fd79c7f82a3afe1709cbe933bd106784bf12bbcf3611fe46c596f59df3cf26710ba9499f39d2e3dbe1f55add8b956335c9bd3d3385edea54a3ae7f0ee7867acbe8f0d05386895855bde3))
(br 119
(br 112
(pk 9 26 0xd6671ff30daad0dca2039d539c4ad36b499d36803eaec4f6150d55a15699da45a4cea778727e5cd58503ab472faa0a4ceaa2c6d6a53dcf7b19386d513ddbd792fcfb3ab1a4d9ed6ca1542a5c0c33de6d5260f0bb4cea9cfb14b9eede854f6a46c4cf832115f7b9b2fc66769f4ed2199e1613b6c8b28b767d0bcd58f576562d913dec59e6d01ad1aeb40e4bd33b48b3a1f65a39a7fb0180e087b13a8cc56dd916f2032f86b9ed3079ee154864894b59168f2f0a963a932f85741b554d9e7329b1e1c7235db38eabbc9161d4b030b4efecd89690cff99806fd8558cbf2e7d5fea8b5b59ba18070a95991d0382d0a0b10df98e677bfb10e77378b6ed2e852149cb3573c273b4528bf31b1792936655cbf4999f53d5078cd44b5ade63a426a6a8b4e9ee976b6522ced35477ec9f08b9d692f634297eb721355ed038d73ced339b7ea1d510d)
(br 102
(br 140
(pk 8 28 0x54e5bdfcfd89fb218acdf7d4d5c2ae6c97276ec573763aa3b4dbccffa0c9d36e5c83851aca99fbd33d8edd25a2cdb67a0d2a1542f925d7e4b0312f1999e48323dce4bc2a9fecf32083fca7e49df33b133d2e1bbecb28337da67bbe723d9207fd4c226fce76ea152e0671c904be930aa143beae5cefb4a8aae863ed8722c7fb4c9547183df2e69bfedf967ce19fe6ca0e64a18953ec30436794312affc9644997d9f24fb964e7678e4df62ffeca15d2cf67d998cf9ce6cd4137a5cdebdb04a1b1a5845913edff1b7b14a8e916793de67a5e14b9d911502bff3383ad)
(pk 9 26 0x11e0d97a4ec6d79e087e54cbea9f23b7597bea4f0abce6791c15853fc16e6c855932e0bfd95270ff49f6d82a26f35723c2d90542db48b12f769ebb3e73f6372c9ec59a7d8d6af844a76237b3c49f3d97bebf695079b16f3b48443ef0b6a70667b6c2c93a6fdcdb504f3ae51c84ebaed53428dc6a88b956bb30b94e50aaf413ad8f577fde45a55cd8ac97d36ee58cc4b4cc1b623d5c7ee5e9ad3a86e2a920b22994712ffe9bf17681c95b2522d6d35771c72bce2b886e6e0e2aa65d99d4de151282fdda5ae64c23bdfc31332c99d8addf256a7c83522d50c832da9a0713ea986eb77c95a2effeb90bbd615c95a92a8b08696d8a4c553312c5adbc367add5349daa0e752591d09ffc8ae40b1b60d2ade937f6439ddb58cfd8a4ed6b94b931aa908762197b0a92cce892c954259112c4c72ca6fca483908958b26fc860ceb11fcdb6015b2069601edc1e783750c956a7dcbccf938728b853a0573ca23ed26115a2b1b74d72ecdbb0df9e3719886efc5f77ae586757690cb10ca98bf317f5b74210b38508653b6b54a0550eb7d25d7e1b843018728958b3d8b309c566a96ef0595752e799e5b4497951bcf696edf20ad2ac58646642f3166db6e84f2d9e8edf))
(pk 8 30 0x37bf9e63d85449ebf21b9b33ce5cd3cf5bb6c1edf19fe6be5bb7a671762ab599548df5f8c337bcafecf1ca39f6662d9917fbc5f51fa1be6608bf8bf0d214bd9106ebaa32cf8836abae31fe55f5350ed4700e25edeb24d0cf72907b547675cb742e30dbff7644dd6a886af57d03a4c53ff058dfa601d3d1deb697cd6e2d1d0ddec9f2fbcd433d77ac25f0fccbb2c9dfac75d49e9325a8f8c52ea909f6db591ff593af64b878b6dceac7c3825443c59575ce1d0f6a5f990bb1b5b1c596b5f088bb3525e965a6b353a1a05faa7b5920f3682c2e2def5c98ff514a4b4ca4eb59ed66cc961629931b4160370ea57d1fe6b646dfa9e62e741a7db4e8ec441df49ce079e969570e37a185)))
(br 113
(br 139
(pk 8 27 0x1353239b337d86a65a1bb72a11fefa1fdbe13a4d9e45beaae2b11d6fc071fc7f916fa2215ca9e6c3060f1be01c2eec60378549c679f646f9fb1bf274f9c7529eef25ab39e36bb99d06e6f09c922d8f6c6f824ce07126b9d3ed79e4221808ff15df42c428dbe58d079eb23307a9009fc8e836f48b63591fd8ce482cde0f2922c1b0afaba33e14a48e0f558c247859a04acc1bb5b1)
(br 103
(br 140
(pk 8 31 0x7d4f90bf5ddb6f30ecb0149c60cbcf31c8ea0807262ef88680a55f099eab2f9348ba99f7ea173f8a4ab04cf8572140d2c2afc9498e709c3ba9f54597c967dc5ae9f45de600d64be174bfb360cfadf30ee89f019bc72f31536956939fdf439b7ef0bbae6df9d4225ce250a83f220f0ae58b3f9e4835273aca8b27bf2cf37cf74b7d5f4972a641293fcb9e63fe0a598e472ea5c7fdd0bbf66737d27423ee0982477c69d4f784020ff7dc1cd989444aba0288f2a01c9c613b9e6df910a4e9608b0e104d9c985c12a4965e8d0cfb2a87b549430961d2ea62d9f6be7fc1222521e8862f4550a98b5f1b655cdbc85cead58ba49cda03238861be11abfa9f64217b22a6c1c58da223a9380c2afa62e0cf3950b85d4823fc5e9b308cb6413ebeb73b1)
(pk 9 31 0x378aefaa5bce0ca5fc24fa4abcd96e8a9b4e1cf281e09ed649169fc26710ae88f2c1a7aed079720cda2f4de96172106b3cceea08a5c07e623e5e2ac7542fe6ea5b059f27045e52ce48bbe0f7b406cf122cb874b8331fea3eb0623e18f851f42b64a41e1229f33305c4b8dbcf22c43b20683a3d061bf2c4ba96426391c45b3e119bf7342fc1a3ca5352dda089b76242a59b10ba75c598ecf5053e17357342203187b21905ccc5d023ba93d76639be14fef24334b8312883c29ec4fcd06fdb123a196392ea2ec9bda6acd8a901894577ec9261a3da59414266fb3089f966ffa2ebfa4e4580df51167f3ebbf7edc76dc1ba48b63643632d0834fe532a2e8b8e3a11745d0a45894ffe62a07dcdfaa9b6cce7685752c2ba0245b3c4a21d89fcc2063336624473db3face8966413ddfb10c2715c4addc112e4a889d5ffc27692d904fdf3d1e6f52f91da2e0209213fc641fa7b58d0c7db0dcbace42bf884e8fef23390889d4427f98d2f83df4cc112396cea857246719a90daf2f917a638e9ee7f0b9f61e91cde67b2df))
(pk 8 35 0x354833a29012079f0a02fdbd5c124742ec5fb3aa14571ba95ba8336916de807e8058e7bd521c242ca82f0ebd943429da45bcbd5cab01b7a42892131dbc04cfa398e1d6acd17075aaa4f6ff99c3d6f44a4229b9cc7fa99e854abea032131d827b1914b57183a8ac373ecf7092deaec534346c4f6a475ebb1480bec226f0c98e473621af571d719062f64c26306852745c24f6476db7762853f706ba13a0e4d0dca19561211355d5bbec62b21962a6be022b8377b154da2b7d22d26b7edd17a954b0069f65e0f9a5bffadd22c226f7d52b0a192c86956f572571985658e7d62d2cab6e9164ac2a384e087b183cb8f2fac2eb12e7ccc11e7ccc521a12857f21585be8f)))
(br 187
(pk 0 0 0x0)
(br 109
(pk 9 32 0x3cab5e69f77844f61d6f269c89a764e85168ccc3b73a9ede50bf467c66c4cf2db2c716ca8c79e8cf852c96c03b1cd0c92f2ac1616d99f77964be6683a0737a3fea2c8bb3dbfe9e82d8c2ec3d88485a17cd4f497bca81d07faa3c223379965d4343fe6ab9cd5b633439fa94326b68d44467f2b45d84b9b09f197db3467197795361c22fa88ed4dab4245d8d5ba9d478b4cc03a0705e118e50c9a112ade6471b9b45d88eea954f4de594d0f3eb63f514bd93434672e0681ac31d1c9b35ba9156b484248e6a8579a0d1efe0e999b4a18ff17a797f2cbcbbe5cf1a3cfcb92216345fb3927851bda9863cf667896f86d33f26762c574abea3cf716a3f75be5f108b82dde0979850ccbd33dddbd3b442758d6e79c188312235c8ae857f7792f47fd467d9429bd561bfe58e1abb3b10e8b62b3442acb7d1c6f9dced3ee78abfa8eb62b707bdd1)
(pk 8 30 0x498faa6569a91b7413ca8375b7d20fb10abcde1108a8ba243fc46a5bb1714bf8fe1fc5cea4cca6d22cbeddb7437331f5d8bd9de561d0b19f87c824cff30a528fb7f3549dbb7ecc2b4f66381261fae7b767f333dc5bba42b766d5b0872a613fc743bf5be1fcccb6fac27ba54cf7705ceba88377a4efa0b6c7084a14fede024e84e469e98edb779ded4ed7366d0b89ceb5d4bafa8ce0c3c19ec4fe4598ef21a3f9550a0f211fcefd4435b8a77a676c4ca5d2399ede8699f39d8452f6dd379d4b65a41e09a85416f2ab016157ce4377b762b09ced22de5532fa4de57d4660bc5cce24fe484c9dc26a1784ed8a0f0661c665f1f7bdda45bc82afa122e1fff53621ab483318b83574f20341c2cd))))))))
(br 101
(br 220
(br 102
(br 160
(pk 9 27 0x1531d40863ef843332757939e5f737b828e8b13c9d9ddff0f9a804430ca4fb11d455b21c69029643c78caa56f43b59082d309ddecf9e69456fac4273cea6953ee1e707d575e735f3d979c73937c02ee4ac2804671e33928cfde218e90f6e6d8d655bd6984d2e253b809fe33a9c5b5898e52a5a298a6b9053d5bd4588b2db6d14ee2dec52e1f4dfa8850196a2516a8a33bb8e92a858f03e2dcbf955cf2665b9cb050d6cace7dc747faf390e2184fb13624acbcbc6a8465fd46db38e35324abadc7f8b1e3a91354bb9b1d42b2f5290ede91613e78d7f23333d644ad74531dae95be529c7a29653a8a29da251d47b6fdf3294a7fbea67bef27b9c24e765a9de42619dd9a822b07d623389941a98110daf623b3f2d4856c7bdcd9e654faa2cd263948ed5342c79f57dc5887da6b2d7452b33dbcad6dfc592ff618b45a731d62771d35512b35919a69edbd0f)
(br 135
(pk 9 27 0x106f63db3cb60309b7aa533bca58cdd7a90a6216fe6a95a61f07b5dbd96ef3563b6796fcc61d0a8b2641906676d84ee6d9790e391d7ed8b25c0cfb6c6687c6e42add164b62cb78c8549cdf16e6eda95044cf96a08552a1318b6269c191f356e3b0efccd88f86fe78c90a5f8656ccf4b2e579a3120efcacb5c1eed3c9e46e7b3560c6dc64191a2c9f1965e69373d9da5b08b19bd4b1e00f3ccc850188c5427098cc4eb318fbcae4891fe63208dcdfb122c62635b429ff419989073c25190644a132e519a3cec973e037028f19a68fef460c1a149bb10f23d9e678a0fb7c6af58193b6d3f60f8137d27778cd1f4a37d2e93454ab6245b3cdae398d62651d903b3b583dda199dad88ec4d39e50ab2130dc8cf3b1003f5d8cb12da6b3b1fd96e463ce015d007d9bea3fdc707b9b10dfbdb34db94d9b9b7ec7f84c43a989bb14b1ca1cf2b66bf79b1953c8b70a236f3111a6c9c67c290a12ef834d3a6c48bfb49ce6c0d2a0f69bbd9ed73b58cdec28d3036717697cc41994270ab7453d83d348d4ef2952b1f6ff84a4e0267e9a6914ff230799d1)
(pk 8 24 0xc1a76bb7dad44265d00ddc62f34b94a546fb50111c1a7c8b1a87d6881e7a4e515b18ede31cd4a9ee5cdf17fad1e37e9c62c0a5574a70de7c53b7e5c29e4d58cce9a8379809168f4fbb485146cb5c765d42c19268d9788b3349c6fa0e58d63d14e83b5924c3bc5cd678e43b256994a588397aeef3a8f45538cd2e2b79d892e121119974769f45633b854a47c036981670f90edb00dbeef49d1e31cef0a5f8ce8b362752a01b3ced30fb053242f79be71c6949be0c41a6bbb5bbd2a8f1287cf6c697f56b9f50fb50d8d3b3a4e22feaf7c5ba51d9712c5b77f2953db5b6d276ba3c77f61960daed6efcdecbc43356da159e939168f00d9cdf7ede4cc156336c50550354c876da3c663af7cfbb2f3571d9fbdd5)))
(br 114
(pk 8 28 0xd43a5bb1b5b6c2e5d609db44ee2cccb1dded5d89ae148a63adcdf6a97432173b5a68360b7ac71e517b126ab9677914ead16b3dac2a7b1578ccf2985cbaef0749b6ded26cdcd85e4281bf6c5b191faab7832e72523026c5e9517f214c6ee5f919fd2d162337aee6fbfe5f8128a114b52889483c12d14c32c6961398876967e1db1c25769aa2ddb8ff1d83c11d67b63291dcacd2ed2131f62241dd8a0c2d3a52b73b1df542713eeeb61dc0d9188621dec434d31e6c4fcb9c835b2e68f696cd16b7b3c9b475c7b2d4d6b33d18ea148b6f65c679da2bd28306827545b2e9a9f290a9dc0364d4d55941b4eb906c71f)
(br 120
(pk 8 34 0x17893ade9cd4679e6b4507bda1e72d3691fd66fd818ead4b320bceae73827e349380c730f54a96ee39f982d587ccf52b59d5a558efd9ab9b1ca4e3f4a9fd324237fb4ea7624ffc7fcf11b38c7974b1aa2f393ad65a413a66bd718eb4ffd28b1528a1ff230cb1b74ca294a6e0f3cb9b6bb045ed63eeda0305ece566a52cc0bda4494a5dae295ff37949b7c994d5ac9a72947d14c40bc01d4b4e1110fce756d66162259fc968ce060f369ab0f8e5aeb2477685bb044e96ba6515ec6d18f6fdf8025b999dc776a85230b352bd5320b4b30f39be9ded69b6f90fe6e00a698bcf6475d)
(br 156
(pk 8 24 0x25e4a9ca4ed14f57f301a7664d6b46f6d096f259cb73433cd53a975d8c67213f698641f3291ca8b4f9864b4f6893b1374d387cf287881c3c6df217886110c9f9e61fa50fc3e0f8a3294ef275c0eae3fef683517c94d8f049b6400e673b4d4dc9bae0f0f80da366dc0bc952d3e1f87d6e6a9b9683de481f834e7dadd2696332d0bd13c83ab96483e0c6da50342475ff2981b657ab1b4ddfae9a56b5c54dd5e83ea53e4b80d38948cda6f2dc843c0fa24f9a5bcb5e4ce29c281e754a3390e98b54fae7941b341fb3bd36217a6848e5065d3ab0e514d55d959a95cd9f76f5ec9f03bd89d0fe7d8d2daea79bb0c3eb2c703e1205b122db66a1747bbcb68ad7211d25d83343fef594f28780726959bd8d48ec98eed)
(br 162
(br 84
(pk 8 22 0x36b9b353b4b2dcf579bbbc6a352b9c84bd42e3b6534cdca246c68e6997119ab18cbe7bc0bced6e6825ae154bcf4f9acd66d539da584b78028e52771e37547e6d5923313571ac7738863d2ba61faac1ba5a64247e53bfe2f36a6ed50b807b7134ecdeb71c994b5ac34d725e6d916a6ec612c1538da8eba3feba5b40e7571d6e3bca8f9a62e87dfda4ca17b5c06f22eb559118a956ed)
(pk 9 34 0x3a0d35693876c73f919aea5814fbe0b496d640d5d2c8050639df175d5d5d276da55c779fce7b4b6ff9751dac3ada7991c1ad5cf0ba4382c15569a207f9c3c4efb0f1ea609e48f3be5988f59639483c5d00a35cacc258e8ee3982eade5151ea2ccda9aca1c8243ed28a2e93ac4521deb6bb18b34ca9dff35c5699b4ab4d59178d76f3a87c7e9f6961aca683c598ed1ea17bcdb865f2f60b8766df27b0374c8e0fb249f0fa9dac6d8a3daac1ffdb4cb79a1665b7ce5587da69a13a41f5883cde3da3974248b6f73be5d06914e8f76555d875bc0d5cfae35c3536dc559afe6b11b5aeacf044b9f37a4c3e172335fbd2ea23dd9638c71780e124b6f6129a24ed85c3e63bbc7b5d3681e5d31d6200e2f769fb2de68baeb3166b259e708457c76bb5567f66bac4ab01bd5937c8fd8cc59fc7435b606b687458fec1b6e01bf6fbe081a1f23a9147ab6ca4acd15a649cf1fb5b96611379d758d58d5ac48e4d997cecf1fe9da6110fb96335d5653eff9565d5b96cde01d14da2f078f2661d021f0aa0c97ef16eca88751b1c3cd1def9a9b4fb9565d42c6b2d20fb1de5dbe5))
(br 112
(pk 0 0 0x0)
(br 118
(pk 4 12 0x75278552a5d452daeef7ec3ea779)
(br 106
(pk 3 2 0x19b7a59337)
(br 90
(pk 8 32 0x852e768fcecd5dea2d3e48e5f8e88569f31e3b658874c1562ff224a5832545c691fde8edcbcde9c92f6582331834a79fb422a23952c2a55152cfb632d096d663f0d5b8768e5bf368f50f8428e5587f15da07e2ef4a21fff8467676a7d14b52ea50f85e0fc19c953995481fa7634535510ee0c752e3c918699982bf0ec2fb725ef4b30eec8753ea22117bda46a745756fe29cde83528343e0351a97f6d92fde87a8feeac431495d24aea83f64769ffec1d9da132bdf8ed0f)
(pk 9 30 0x33d762cb65fb0d0a53b8e766529cb76e696d176d329c8c76a4b73b48bbd559a77570869481f7a3e14ef56e1a249e569aaced5171ce9aed30fbab07ec83e355bbb9e63c65db0ee1475aab217950fcdeb4d32d72dc7dfcda1393d5d59dac152e5e19e27353d599a3c23e66f69133edcf338d07d4e76adcee3bcda73b6d97aca38d5a5516b2363249a9ae8e772dccc768b8e83407fb1ffa723a2b5d65a62f29c3a3f4a85ef2bf9e61f3296d65ae8eb701834ab750ed6e3f9da3e0fd2890debc6948f9dd0ab2a23a11f15fcee850dd3e0dd6c1698ecea756fd84ea5239c80bd1e74d224d7aa766d6f4d2de84b17a61aa666d62fcf5cd53575d3815d66d4c86ec59e6ab53a938e1de7865a6d66bef51c723fa9edc22b2096c56ff8bd8212296a9db4cbf6f43564cf0562adc266a5942973b8fb78de9d0f))))))))))
(br 213
(br 127
(br 135
(pk 7 27 0x545663f6ec26458c4b6952a8ff366ff84c7dcb90e3e32a3966ec3f5e98e82636d12c09360c3c0161c8c946ee6ad08f6344f5d8546f7dcf934134d31851187e94236dd66c43f1461dff67b5a2b7c40e6b8a8710f6e4b466d37c2bba5079493d67ffd8c8edca662328ee561a8245894662bb09a7d326ccec2537c3e5a96d889)
(br 140
(pk 7 25 0x5ce81d5315d84d3e7ddee120a4fed9bd6d4a8fed8c1a95148adda1055ef5a33c663e1a01be8cc270a4510b69d83ea427fecb9165ce7e3341eb91585be1fa4e6f8ca6645a0db6421fbc80a0e5406c726a2eb2142adb1c995ff3661327c0cffa28e533e3d480bc700fec848a7f8fde6520d3f6fb349ac2674f4ba8a397dd88a56f916c777)
(pk 9 32 0xdd8971336a3809dc7997851fc85476bcf0fea4c46633b6a552edeb76312d1dcb7daa56301c2b5cc74d0fb0a2a7d9e844bf7b59ddb3084ec85199dd494cd70787d0397534eec29f45961b4fe8e3b2b59a28a6d60786ad885473b9870f8577dec2f6a2a7d5999e7f0f9ddab1354a580a5c66baec20bbc85f63fffc250edb52d0e10676ee6ec8e7742d6525acf7fced6c5852d4a1f6331c48c39eaec179258fe14fa2b187a5581e1a6107ec4791fb7362b476a2d28ce5d950ed1c453b4a85ced7f2dc8ec2c6c1068c5ff45845cba17bcff84a93728aa427f25c2eb81ec25229855b9db34439ddff7791f58ddc2f2953b48b4f8c4c386c71b1db429adfced0145cf3f0fc5d175874f43d5888dda6f4c8b75cf2848e16db46d9e8ffdacf1da46ce11b0e2f529482f36eb16c3ea57794bdad64bd7c2320a144bc2f903c7c5bff81f038767d1f76b3c1fc2368bcc34a36a96b7716be918dfacb10bc46b652e7b0c516ced3872332e10f53d00e67ffcf6a48ead1d86216f0aee958edf)))
(br 162
(pk 9 26 0x7b56b0672c45b64059712f5cff1aad772974af549aa84336ee9a0c7f4b8127cacd64bcb133c9fc523eaf5534b62d2a83211584c5429150f8620fcbcb2101418aaa0f79e5ac556e554d06a0b6c2aef0cd6c50b88a33354a96c856eb5f4053584eaa094a7dac26746ab54a84c56964722e780d06fa023fc2e3aee03e0f336b644feb2946234b121ae75ec7bc24659fa92e688ddcc1171f6b38c3a2a45b9c248a9bac093335597d56e7d5ac6a4b8b0ce69f96e8a6ba29fad2ca7a2d6f6b4704a9dd709c1b75e48d738558e7d574d65d0f4269610c7f9fe992a06881f295f57fd697e8a0f6bcb50483d626cb153bd2c4dba3aa335999e5060f4433dbea529913537fff32adc0a2b5c83134ab749a8d8cb675a23eaf26cced9600ee4b75410fb59496b199e96134f48e953f9bd6ef32da31221ece9)
(br 167
(br 161
(pk 6 16 0x59c27f1fcac7b5b5be3fffc1e189fdb7063ba1ca2c6128cf23e3fa3907aa1577d68c504afe3f94da8397f3a018ee6ff3bb)
(pk 9 28 0x88c60e589a6fd3444fa9694b0e49614d62fe15dc3eb454b59fcfc52db4d79b5a39ff614b6f90652d69bed214d36ef90f2dbb366743a6b6423c2a0daaff9b3592bbe971d20a5ad6d2d3a98faee6e5257ec876edae97238c4f6d96330b767e2a70ad70fbf8a08890e741fbba14ac3b2c116b4b3661521f49adae674f4df3e614d3a834c7a2ca34e15264b121ff4dba638eb72b590f44d4d3643e9713e029315b76f5725369d822751d9f66a1f5a0f9ae8a5dbf28d4c6b21c0c3eee1ff487659dd0a5a699a2c75b741a3291d8e1f0adbe616b3b4bcff0c4967efacf3cce91c3b5d30d4d64f37f37c676d1bede970683a535a1f84b49be5a7f1f1fc0343987c855d247d76e34dadbba4d66bc9a5a6582fe6b0d6328ae94beb54936f9ad2674eedca6b695f8ca5fbdb766bff8551d37d6c549a4e036161beb0aff8acfb3dadd359e96439dc1dafdbe971e70ba5643fd9a237d8e429d1c92157e3a9f49bfec359dca3fe30eb4c5461dc291c875b87cd99ddadae47f492b29309c53737e1dc921f2ffe959bd42e911ed9a9f7761be1557288e8103fe17eee8758e24fba313f0f))
(br 172
(pk 8 25 0x778b4eb3c853e856b6a90a766b4623bec79fa1d80c29535a47215752c3b1417fd8ac3eee1dd91aa3b958c4857d54b5bda47377dfcd990bf676802ee7485dd9a9db4d8c3e9624853eb68fb824973643e78ea79975b5fc7f1fde6da117690a723a9b48fb62d173bd0b34a99c39baba772d9d96b5bfe24b2d52c154da6b5308877b946afed61d98e8e5d0ecba24ef9f3bd8b96027689f5678068a64eef5488daab9af9b4f4a2112b28cabf6473f8a2750aea3abb467d14654f764b7b2157e1d1265bcca48b23792148dfcbf7edbb3b448fa9d3aad0ea1574fab7685594a975ac05371984ea61d70a9858dec6dd62d724a27651122412d9a26ad02622d0c448fe9)
(br 117
(pk 7 30 0x32ad1885361771dd172a2abbf16dbe3bfec5a873f49cbf15a5c93fd37697d51dec8972fde779aedf2512a52dca3fd65aa2577b5a99aab2063ba10fc42c2a56f534fb2fdde3909f97d46243895271580f6c458b98d2e257f00cee5b9e4b359f169de28522abb8101edd90e136796e584e9)
(br 112
(pk 8 27 0xcf7d52de6650696e15ff7b5f4d2743b466f6881b7612d19d7d22cc41885f4a4efabbcfc04e583d53230696ded7d855f8a3af5c31426a01918d5a5a7f4b7622c0beb04c6b47e63cb845e94f97ed301978c25e661cf2dbfe5a42db293554c76d7aa4b9188bcf015121351383b46c83bfa87765aac64b9f30f7e5afd84e3f770ca4610ec8c5e697699d6bbb4fa6990530e9854b608a6ef9732bda43afdbb0696c7642a30914ad00d13ea2d645fb53bdda59424fe7853f5bb7fc565ad57718757f617f247)
(pk 8 31 0xab4497d72fd261170ba67535db40224d3bb7d28a302189d2df3ccd563b50ec8535cc4ed2147ed5f7090522c49d63489cf35cb9a6b43f4bbf6036ecb54462c70770afe3eec8c72ea30ec128c5511b1c59bd5cd41c946d25d3b52a0ab2d33ec3d4b49985ecda9735eb96b7c3b23679bc37c85d174df24b3c857f37b09da132de8890fd569f3b2db7a7b265e6933da7cb54bbd65ae31d26037d35ce9d4253e4580b3cbf3927f232acba5b2d2e42ebf68d596724bf36a54ed7d3501909565b67a892fa49202b27f3291974a4b41ad3c622df628ed17a961428a66a4ab6bd5c49f69f568a7cc12ab5292a1a76976f58d3ea2034932a96029f4b8acfcd6952ac066f5163a2f930bd8ff5907bea3aee47)))))))
(br 206
(br 127
(br 135
(pk 8 26 0x9adb1fcf019a15c20f8907d6c01c22737b2a61a516db4b5e6ff83e1ce1768ed4726eb11a14536ea0c3c527949c25ff6b07b3f0a54fc1da1dacfb4b7fcd9bf83bcf062b60f02de25abd5047c1ffa6f52b5a6f78fe838a07e7a230ff08104eed456f8048df5325a0f36bf6956eedc6da33cc8ca481db39a62fbcde4b1f2d07dda12ff84a13d68a4d0f3f9360f6237c134bfa9300e3f255fc2a6d15a14250f09519bd33a1cef020c9bf4a239f11eb97)
(pk 9 30 0x1f17290bed5bbccf3fdb5909b1db0b8ec213b05762cf4bb184a3e96fe095fc651dc3824c58465616e5248a6db0a85c562a92fded6a218c291c97fb6e90afe76a292e54013b0f897fc95791591c9b84efe8a84a2a4fc3f693a54b66e76bfe7ec7184c22bb479e9527ad6fe23f699efb99e92a0bf6237ec0c724ffba79dd897034a96c24d98e45307fbf159fdb945579292e57ffe86ad9c845577e36fb42776856467f0216ca9fd9e1390b2e7e234f4f2c767b0a94fa3e23b0eb33ffe41442ed2919186158b7ec377d368e4196f4990f57d7915214fc927f0b885ff329b4029f7da4f7ca6bb0526173b5e6bd3594c273130c56f83b12439b36ebf676bfe42136ed9e46833780df5dc42a5bbd5309dfb3f91cef1d91f3cb4c34ad661decb90a5637b9e873d275bf4f80c5696d6db49925530bbd5bdf09cb4fe529506a6ec442950825a4391dbd7d0dc6ec586d69f6bc18ffe63ef92d6daa6030b84edea6bcca5ba833feeccf8a41a144962fe8729877fca45bdebccb5fb06827addc2d7ffc9f8d5d9e49cfcb5ff23bf6c7d5))
(br 162
(br 135
(pk 8 20 0x4b9a128a1908f34973249b6e67f96d8de1eb21dbfa2a304cc825ac96263fa5d1615bbebbc43a684bde8ce87c969377aa6990f865413589cb92e2fe5beb8c24cb317356e950cb1bc917bc97fab50fc91d32d8444beabb5bb1937bc515bcd1325b0f945a3e698766b66794d9b6abbef9c226f779684896d6e43a7a611f291b8c3d4d2e09a3133445d9d9353e834987ac81)
(pk 9 29 0x1fe0e584b5864567b09854b73f115175d68ebb7b42ea9be91cb6b0aa827d88c6e47259685c267db588b4c24ebc9488e1d75d156e74e486e7d8ade41a529ac6104bf6987c8bac2726356cc6b90735f48e75a612c65b5b97e43aa0202b067d130104ce5b6418be2d8ccff23da2cb3ea2aa6561a98274273b3d96c1adb634b2d456b3f0e8965443a3354729ab74a808fc8e6a467f9263fc7ddc098f83eee0f61bea9b8b4ecf69f1f65ebb09f5d6472e4d29354a85cb63bcf43e0d5ba7dae7f77d908c873661501b585c5696d349a2835fc6d3f6dbea52130fddd5300fe6193ed413ba9472db49c06172141876269f09231a9b6ca592c27ea62c06130bb9b10d2e68fef61ed0c53a1d67a5b4d35aeb26dc19bc725221fc8af08ee093aa8243a5e2d2701bc84c722bfa1293d0ed677f37b08ce740d173096edd327629faa59ec0d1))
(br 159
(pk 7 26 0x93ad6ed65b642439b456131f8ea6ef354dacfb0a46933df7d0990ea09b315908dfcf7fc3f774b232df20f8109c96034abfe5a13809abbf6fa9da311df0ad6ff8a6c580925ba5a777ecfc748cdf6383f320d1ed968e0edcf963f15b769f017f)
(br 117
(pk 6 28 0x29add738ff09cb3549a54cf422b0ae941a4efa9bec27789add267501bc80eecf349989866b5564f3693f31a90c9bb8a355a869bb5fa7c6a7601b76fac2ee1fb1c133b89)
(br 112
(pk 8 34 0x96f9e173cd9bcc1a5b00d53135921ca5ed3e93ea99da5bba4c776790e1d96c68ccf7d7d4b60d49eb2584a14b69361b4ca99dad3e770e67e106a4de7ae69137d735e1659a7194a4d648fbcc630bb9e7a41eff9181bbc97ae56dd9a4db96523b4990e34818179834b6d525fd5bb235f9ae49b76c5e925bbfecd283237ed4a23cbdae2e35e116bee90bac8ae88fb2cbf3ee7b53eacf169d6ed4508f9ccb9e930691bcca56544b4b649216ec76e1e4e35da40c4e14e790ba5450696215dfea4e420d0b96f90e1ce9da7df427794b30803c28ee9698eb64f21ad731164b29745aedb031585d06138c5da25d10c75c6767b1613e92485dacee7e47)
(pk 9 34 0x5b6a438a73c05fb357e92747842e7f4504addbb11b552948fcd6c77d5969a4cf6d76f8a30afa4642621af477a351d639f80ceadd368d754d7c65f84e135dbced4dc3bbb23017d339aba64fbbbea1735dbe0d3fcb1b5699e678f6a98e99cddf34c86e7d792ce588de63b6ec497e6f52a25617cbf67f84851720a4b01c667eb2dd22554709dc62cbdf5018074a289c8e0c704ffbd83dfb52bea6f2577ba42fae7f28eb1d7763da48cfc1026f7c9c93eb8c8ccf615f9aeed355b985090aee0c70b59d81dd6777fcd5bb4bc3aa37b4ad294faf635d71dbeadef0e13f2f54b6026f6e52fc76fd8c48d8e3770a4661d23b31f9b59c96a96a913d6f5f53ae6c85397ecd3f462155fcd983277d53ebf6313f80afc0df4cb34e9462f4dec77c63f97f6e76909a8f3a776691d9df59a545d5ff12ddd8e6efadc84c74b462fc3c4822c669236ec748710cd68945ddaa3bbd85c927fb227afeffb7ab779807356b50432c646d331cb4b779b4b76193b3bbf64f7ca954783))))))
(br 199
(br 127
(br 139
(pk 6 19 0x12f62ddbfe2f4530a834314214ec4fc3fef11a2c0f1fa0d8dac85da22d0a8e4299a29a40d3f2923a2a58adff77b7ac6337f22a1456960dcf085bf5cc7)
(pk 9 27 0x1981f0a62c1bdeb7e6cc3e1f816793737ffe428a804033723de405bed2ef22d063edb6832d6aa4f9edd92a639a43d066f26ea80f8f21c8f2a84a85ae01efc237c03bfe0f03c348b5d61c26fc1df8f3663aec55213244ff25c9e716c18a8ff8f8fc1ad73c6a952aff2c47f361db1d9ec16bb7a8e07cb1f657663925b95a5e63c63813fb623b4d23b5d06a08548b768df4b8d5e137eb207069f6ffa3c844c178f21c536e50abb5de0f79b59bc8e8310988de7f41c28f284ccefb724e29b598e85cf05bd277b103c346c65a4e032d8342a2f5ed14cda33213b5bb428c669168c021352478cc2e4396dde7690b9e836c4d8a3916d252a0d7a362f68c47e3e0e76200fc39de423e58880a3fa56fcddf69a44c9b9f7824aadd743f6ec2e13f8bab4533b4857b75c8cc27db6834a71b7cde03098b7b16f4bac116c7c6e3573b77cd9973cb0fd94d58307fad9da468b107e4c46ab099dbdd6dcaa50f8ca3fd4a6f9c97fded81c8ccc9bb09bcdf25e6d32442a46641099da833b0ccad326f719efa0cd984cde25dd88f16521587c5))
(br 117
(pk 7 24 0xd881fbd3f0bb3cfa9bd3d2e8c44a15fd89456033f8ff00e3b504ebb6c66635a98ff06133dbaa36e5cba0711ec86ef5f1a90fd6e42131fe9a638a47fff0787e04ded967b1a0ddc6da543f0f18a0d410dcc3854c7bb25cbad09e907700f346bded7c6525d37f08ef12af31edd9dd6867ae3ecac553f1160f62c63a5067b73c2611eba153786a9427aa9eb0c5)
(br 112
(br 113
(pk 4 12 0x5124b3da50a9722dad8d1e960d2d)
(pk 9 29 0x96a21b92f54978c061722d1e513342919475a6e47292480a5c6d1b1f367e10928f5985fb3f392c894787631e65cb92f0ab3a4d6ee35b070ad99e5fb542e2b22ca226dd944091f0a971c3b09d0bdb6613f39252472fcb130ea9b1a542bb879e1654291cb76e7669018067442b9c963bb5c7ec79eca0bbb4a2b63bcbec469d8a5bf6bced7f30edf32db5d1dbd00c2b39ae7c9d23b429dc45dbac876b661a2723aac87b6ba8a5f62363fb4b9097e6567962f7d0a3ff2769178467ec42e93e5e5921eec9d8987f63b7fcc36efb8b16c48b3b42eff99ce4d27dc2f68ac8daa2f9de70a7ed53151b1d796769e62e06515b9ed8dae96ff9d461c374dcfb1daca15ffd276f0e363ac06652351594b23956ffb1c920389251132fc4357a250111cdcd4d38cd5c7212cb9e6c72c51d3ff28a5ecb5cc4724d5e54bb62670dc5febbbdaa7dbfec670ef6b74b6b0d349a762939da97792d8fc851e6addb591d411d5dc667abfb4d78d0a52d56bad359a91e1af9cb4773fc5a8442474a2d61c53413d8776e237d89b94bbb3b7a6ba2ff91e81cbf70e7da6719329767a3c7f91e90bfc7ae289d35211997e772306a5e591e5ab7f5))
(br 102
(pk 8 25 0xeec6a0948e846eaddb04da7b5b4ca3c3b33085479feb0ee6e33ea9ad8f4875dc63b7cd28c78d521fec596c8e28c749cdb4a6b3def73c7fe4761babd18b6276b16a9876eeb22b77b5cc7282666946dd94197438872319b55644a856f4a51e42e7b1b53588c6e3b5dc3ad5aa8a6d296f31a14741edd8cd417798b3ed8feacbc6263d89be62d49a919a5d4dadea3c09ae330798e79c5355a918e974d2df3eaee6f4bb4e58673f6ebf613018c4c61d9f81232da544274f3bb0e84d532ec28b73309dfb3b46243b623f231d4ab75bbb26c53252dbccfef0fb8fb96db56e06638c4f2d796950efec02ba609a6dbb12df5807194c1d1)
(br 162
(pk 9 23 0x4544d73315da5cee52a4e1a3f35f496c8cd61e37db9a71822c704d1e12a12d2d808ed1dd32fc3f970dc1ff9216a1d6ebcbb9d8ed7b1ec62d62ff5c764b199d2956cc68c961f142fd2f5c830f6a8084c371d85d3b31c8e4bddd8c239ef543b3a956e53fb74d71635ccc554a9efc196a59f6034458bccb5373d834fe96c76e45ef1dcbf07bfe7d84d2add3fa2b5cb5de8f419a8822d07a8e90bf3b9716a1990668467771dcadaa6b1787637289dedc47b6d7ad74b1b54a5dd31dfaef63ba363358fe3f77bd969bcda0f8a1dbc87574b6d6a5079194adc340f069eda6d763b2eaf3f27b6349d6496df5128bafa9ec2cf59f86685647fd31f53f4bc5b60a4faa0fdaab2765d4b633ddb8f3369dcf469a1179e53fb5b55bab27b4b6300e8e5b878843b793f23638871def3c822a38c76470dcb4c5e985eb20fd2ab)
(pk 9 31 0x3f944eb55647f851c9426ae30c47b8abf35c779e2d7735e99ad451c6f2e5d61b80969abda37b28acee762d6f9e755bd16bd8ca5a7b4f5bde1cd6e48fe6aebc6097a29fef694bf9bfa61edbe6b31422d3b9ec8f323dd934c9e9bccf153344316383b310f6f3754b4514dbd2e92f3f0f1096875d54528b3b19c96f5ffd637e98dec71cac9be0679903a15a67dac9e73d339a9bfef90b1eb877504d4ecfed64696a2c76e664f46d5d957d41134a30753f677ab8ad323b37b76c12ec53496a17197e42a136897e983c6ef4bd84676621f915ed9ed569909acb1fd1c4708b1c6aad45357ea79d6855b91909a8565aee69b218ae8ba8e0edb4de87b4cbafad13558f06970874c34c45739dc7e960347ea63a5cfa9f56bf69aac74f4ce5ab23bae9b49ea384a6276207b9cd5d6f2527b232417fda65fc50ec74fbb7aff9743b0d3d91d64c7650fc833a1e66ab))))))
(br 192
(br 135
(br 139
(pk 8 33 0x33e0c59a28945317abd4da21b0d64ca991d8fbd70b919d442b3eb2d9843c5bb72d1afea839a37bf53e79a828d787c9f5c609a71af9ed32d8ec8d274a83c92fda6f99a619fcdb63962e68236ecf4525eb8cede493f8b42bf5d888f746ec8ddefa9cf0633ec58c4764c74e5b14cdef934f3dda0790b4e3322c53793f9ae296b1ac8ebae09d335c5549077e69cec58e4d5cd31)
(pk 9 26 0x3e77c996639719cfb67c2179f5f9cfab794b746f768ec481fc58c83e19636531cf98c1385a7e63b5842f6f83e97378752e6f133a8aa61d3e0ff98271db8d884fd26b3b74766f9bc32da19573a69b448db6e52af5ae61d3e14f9e3dea28fa89461c957ad8fd476dd91ad9061e2fc1bb5dbd964617adc1e2330ff396cde110c81d414485eb0b7a02b707c28cdb11667db5c8d2e76fd4176fac853c627e14550c9da2cdc6f07addf56f4243ef21d8f02451e971d2e597ff6eca4ed0ce310ce2fff36cb3b494cf1d41a6b6297a091f142dc5c6b449224a466986e233b4b6245336a2d0433fd437414357155620a5530ba8b95873bd68665ea68d31b8ed6d6a8aa759f04d1f8c54c6e333f8aa8f0cdb59e12b1918985d6194a9cb09496047cb755b76198c84e13f83e8f09b77ff3e4e188b9533dbe6d309d83eb4cf520ef628c129767eb3099e67143ee17d88780fde8e5e50a1303caa6f66b5918ceea2d8bcd8e2c673b0ed39fcc832301154b6298e5e7f621d3524c407e10fee8b68a5cf2dbb0bcdf3691984ecb41eeda7))
(br 140
(pk 8 29 0x269074e419dabd05c9483fa24e77624922833fbeabd023feec855f916f245376dd6f534c754d4142831d1074f0a42ba9f61d8f2175d64298545504257e660cd3eaf486154114d2a4fc1916f2d8bbf5804a7c12dc348474271981585459f774222569cfb84765a7c3fcb6b22d0a3704d2de74135a9cffb1282798563cb8b66f83453b4d044b7847f822871bdd4104c7f9c3237a904e5cdf7fcd8856c882b3a7c6cd537fd6bcd8dbd1728252e27ac3b790d4b12e5ca02853b79b7a3fd3e1deb292d06a2856df1bb068affcc28363d38fad887a0d79e2d8cb42e42f91cbdf6e9858e1cef4abd336df51ca177)
(br 120
(pk 8 25 0x15456ffa4e6ae9e9d404de4f5b4fe428ed36d39ab8efbb1f45d1a5c6d3302f1bb5ba9d92a368931edd2c8539bb70f0e4893a538ed481b9dccac8ce63826dc7c1b99ec7079d5ac74da9959c219d852c4e999e61d61f3b4775c3b1541e78d7ec534b69b0532111d6b9add6283bb698f6eff8cdaed33ef790a3d9edb3e9d49c3afe528a496eb59dab4233ebbb0bfe24ed4b0cb5aca5d15aff5)
(br 187
(pk 6 28 0x9bf9aa6769569a677d4322565e93bed126a167dbb3f8348a31e6edd9d50ab48d2e6b999f606ca90bdfa3c04ee12d3)
(pk 9 27 0x85121dcd0ddbd1f5189fc3785171fe7c490f3eb8c55b7b76a08cf854a8c5bd0d1e6fac2c337b58cd27854f90b9e6cdffa2237694629a6b44d7726afcd9cb90bae4d27f083cde3bfd4628fc58f2defab5f6204fd4facd07969da61976c76c2744139a8f08849fc8f25195c921408caffcf9f612a698e725f53ecb6ff9b35a099b312be96c22cbdff773e96a3d0e4dd31415a371ac3359284baed322c04cc10a624a133b5954165eff9df764fb5a14ff2e6b4f94a3d1862c4d2a438653e122a0b6cfe42f572d919d9535a504cc7925a7dd2a9fd769ec446d8a3c26dd9de28d7335104bb865eae9721518277640e5d8256cfb7fc851285ea1f59bbeffa141adca939fdbb4b898536bc518e5ad6b7234d19c7cdce8099da25a0d504619a97d68a7f6c5e51fde30e14c39e76b626beb7fc269c331f1dc6ecdd851bb1cfb14cc39b4ce46559d49bad8761ac6dea7dde18f06f29a494cb1935567514c5b6d10ac76f21434fa8b8c7698ad3763443da770b2e0ea0e88a64153e174dc1ad8eb817aad2ed73aaddbd7f008fd9)))))
(br 127
(pk 9 35 0xf91c92c5994fba6e5d355fe3c7d9cedf1be8c7dc6c47c8e586ea536e91b1966fb1c25dcad631c5446dca267defc67987ecb02d712d094c466fee8d890abbfe48b36262c088efe6d0aa829b975dfb72a2b5b5e0c37d1a695985ae4979974b4df6b2acc7368541a030a1bcb53777fb179a4edd0131dbd61608a6837b514df0f04bb1954e7d532aa6f2efdb613b748b429bc69938fbfd7ed0391e107dab827373f9749a8e3fad11d298e52b7c4bc3ae0df58df2990a29ca99e1a4f8131613239a7621e357bf22dbd52bc8353447d8b6cb9a688047d3683e5e17766906a8a287dbb07a92739a7c9566d2d0f83dbd2ebcdbb4a91683016c5f4150f9ab70ec255a55e64580b62ce376843e8e3fa54dac2a545237dc6524fa8eb8a69aed282095f74d52834925a37e82678545197b7e5855c7bf93689bb4b9fd8b4591e97215beba2e9bb843c048f6e8aad6153fa8a5ff640521cfe8a97793ee957ab2ae105ac2bb13f)
(pk 9 33 0x4a3fc8b09154de43711c8b963f4f986155e8aa157d3f87c374dc4162c7f83c2707f0a6a62cc46a7fbcced0fd08877f97ae3b5b14ad047f392ddf21d912fc569554dab062d6f88b015d1fb8377e971acf8412137cddfc235a9984bb22cfe74ab30d84851b974df0690554cb5d432c2a916b19416a905239bcc70b8d60c84048b1f4ddd245532af76057e916327d3d9163dc1b7a4befccf138cbf624a083e4d5a985413526fb0c528285b2054614f8820df27f1d239be2f65d06a0eb06f652e87d0b081a5b8c3f6715bcb54df298f11d19ae62e14c5a5d6e8f6c47f897f9cd308f87fef4b69531a6a394bfe6f92e29143e9ab70c84137d2a52855a6b8270629a4edd2fd2a2509d1ed88790bbb3ea9a8ced12e2607c79b146299164d8517a151b60f587d9565b30eb4325b87a7d15848c9653258dcdf6b84d2edd9dd23ec97a45663906044180e92d8acaa9390684ddca854536e875166a1387bd39e6efc862970a459b9340fc293a541a5b0c777646afe1dd64b795d259fcf6cf31cba8e7930eb9fd1)))))))
(br 94
(br 192
(br 140
(br 159
(pk 8 27 0x29cbe1369ac9345f2d9ff139ce0ce9e130dbf0f43b97df70aac756411f6739ad6ddf80fd4a76f17cccd769a9e58dfccd4b736773aadc9e4246558738e9905f516c84f7a719f20821b18eefa94cbf35821b98e965a2da779b1a35b4fca5c99f7ca3eebb4cc76b674f41de6fd4b2d4f4def2d34914fae52f32783565a663f1c45985f76da822b6ed2dc77793dae615f143fa934a6423b9d0692edf84d3d391f731d53099193c1ad7ba6b7f)
(pk 9 36 0x6b1bd35f4529638f073497f70bb92fbc0ec52fd86139a8c9a2e6716f92696bea664d8f0cfa69b6477dd906fa9e27dace48c265f4e74d79beadfa3cb65a2483617d33a73bca6adfa3d2e1430d04670a3915bbc5309a4dbb47a682dbe9d7fcb60de50eb7bcc8d374577e939619b3b185cbef2b3a47dcd3618347bc99cd0c5a7708b0cbec6134bc2edd84132adc8cbf19be814f427fd434d6f6b4cc6a69f6655221eb22fdde56ec66c312f9f0475e93929bac9c3b4ddca08dd5e91c19f5c66735f90b97e9eb1c2d09777ee6387a674793c920d6901dd12d0a29be8cdbb49a6e52468a741a177901590dcbec65afe169fe284d261ba5b4c530444a3c1add34d8e41d927df51733a7a4f6ed08f34d29c2113a99c92b72d6b27835a5867f37d38854bc2170efd069afcb74337f3ed8cbea7d7))
(br 135
(br 156
(pk 8 25 0x359697ca51492255b879475dcdac9fc7fd325519a7e47ddd0c93346f1241b1c3e2d7681f7fe5a4de506134dc16465f29e1479a74f8e4a1cd07d6d6e7f69ac98e0442c1acbe709137e3e42a30f5829da7f36b8733bced90a3914c4a5f793387c5c6bcb35e8894ce0bcd230114d6e74d30066bcd94ff8b8878a5bfe1de525f6d8220e25ac87235bbf81fae538f9ae1fb221460c180dbf4b7dcbf8441e0ce733)
(br 158
(pk 7 23 0x14fe8c627ad966d8f0a84dd582195ce5b6e9b42a9b84dbc1ea2287ada6358ff926448b77651b26ef5c0ba5eb9c9ed663bea83b3965e41e8c7d56810568f8bb3ce98cb3d479c2de69958561eb20463b59d)
(br 159
(pk 7 20 0x18c46fbe13796895ad41f2154b3688e6b4dc72de131dba2f42a7b83cda96fac29848cbe13148f88e9da65b16c3dac098fa9dfcc3d0fe8d7f65430c2f9db35cb4c74b36bea3fb5db8feb6308f98f1ea2dc107f4c5f3fcfa9d9a7d9669b69f9e34dacb7e9d)
(br 186
(pk 4 5 0xc2930afa7256e0917)
(br 184
(pk 3 2 0x796f7f7d)
(br 166
(pk 9 29 0x1793251d731a17b1bcd342dc23e9f5387be1b21eb2986284dc22d96f25c6a9d9179b1b287cc6f1c099a611f1956b5d926b6ba0dab8ce61c1d3135ae63bec7456b3694314fce55a5cd57a7d8e9b4ab4c894c763088177f85c39ae7c0b42d979dce0cb5d2d3eefc652df7c3ed66d53b1a2b4eff15635e5b1d3e7cfade67514cd312618a32d39ae69ac7c1531d68396387d4e9fc163d4026bb9c5c3a0af4f0ad9ae7cf354e1f0ff4bd64c76b3396a7cf37ff946703eceb9f4dae5b7f26a782e090fb2b5d373fae72d875d70feb4f9e612c22df9d33a1b5db4b9daf82090f958f2ca31f5d8c2e7f36bfe9f2d8dc15506c6c70fbcad36b36ae71944d907dae9cb29e31eb0f93e2b78033425e4666d54d3e63b5c65d67d5b6e636bac8cc531fe67368c6e0946dc8f50936add82677d9a6b2caff78938f6b1f055a75b304b7845b94cd2d9d31953c21341a5b4d3e3a50cc2da04332947aaac02129ac1475b66ae6da86f9cc29a1ea5ac92e717b5cff2d0f956efe860a849e536ee70adbcc6ac9339c87dc38756cc1bfc83e395693f5)
(pk 8 25 0x269df844a46fa05c92bf7d46cc4beb72ac97ccc3a8720d68ced37f4b5b890aab4d6ea33c52fa9c56c669cd07932c726e18f264844b4992d331a391fe8ad663b9b21daec706db9ce33a6c981e613ab269bf810662ec3e61d01b924ea0276148dbb795327f4530ad7d4d3c18305c26932d0125596315a9dbc850c9bda6639f52991a28e4eb5b18e752370e9aa761f21f)))))))
(br 125
(pk 9 32 0x20ca7834786ede6397c59bdadb079da5b5a2d120b2927f4cab34cedfa21ddadc8ca364bf34d644a2b79b3de4c75ba6e55949190a141f2e3768f24114c22931f33a6e465fc52ca5c9732a97942668599a0ffad34b8fb3f8952ed7596f31ce92e07d0b4d2ed7231d7fcbf59674183e54b25a0fe780ede868b0b8fca9b48c7582ce69c19f6883ec705dc833e8a21128acffe7a8bea28ae930697c168509918e9b4b674351099b45d8ea2e9b783ddc1f29e7e7a678ea156e28958ee265b21d0777a3cbe935b8ae24a30a98eddc1870eee8347a97b5530f8eff44a46c39a099626a9048f96d1eed0ee2573a0c64de0931a1f9f055a945bebbc8d0a287068f4b37a7cff8cb9d3e1f422173f5c0b4290a0e2bb76a08adde5f14fd4a9da55918952cc7379fc22194fcb9b642916c609d10aee69b616935202e6fb5d0d2a6d0799e6788c188bddaa64641a1376b77f19c67f9cb61f76824a2b94da11230416ae47abbcf845bbbe95ccf088352f053a1b6e5c831444a0ed7357ff83d2ec6df4e0f96cfe6f8bf5)
(br 105
(pk 8 27 0x18df50677294ba54334d9f27fea5b1ffca7a6f085d370eee5f8accac60b4dc21d4d0d0890a831760b08b870685d8e992d45b75efbc9da5b214f4eafa311b32de3013f8ad3e5f9acfb0dd268390858065c551f1fc9a5346429f39bd0a3a42c2ee7541c8d32112d1219eec1f08b9f15ef18759053ec638dc5360bfe2b02a4afedd8eb870cc5c330d4ca0cbe754dd3fae0905932834217636b26eea6147ab05ee1d50f9290cfafc73eb6e31a8c7fc4a48c7f50d30a0f4cd6ca5b182ffadaa66715a7c66f281a2d9d319a0cf5c75de173f96c1ade0dd341bb7a7c1a1763d1)
(pk 9 35 0xccbf18b591809fcb70aa24797f856f820f6e994cf9f3eada7f03df59ce07cf409c2a7d8444fab38bd24bcc41adccf0a2a2fcda1100879fccef323332153fae3bad10b829a9f2def3b44dfa9696f586f4e3ebacb4b60f9719cfac2a7d5667adc669507919dc340a74e5598d044eea0a3c665ac39e672863fb9206924b5f43db7f53b5e534ca5f891688c4ffc1357eaf5467c8c268f3c6ae785079ab088bb74333f05ff2d84835d405e7d837381f85ff1367da19859ced069696cc197288cdc96b8658f4c4b8b94ccedd65b47b6d82a9a0c04aefbfedd86e0d69849684c7ce39196da7147f08b154791b0fcd0a6bb1cdee1d3242e160834331bb7624dae2ad023ad9e0d0dd91619bd8503a64b6ddb05c3b4e822a84c4d651ff834d479f6fa83c372d9af1709051be0765e6bcdcc28aab1375f0452fe452d0d169846e152ac537d41acbd3ec7a2619362a076084d85bb0dc1aa9addc3a7c52d7856996ba953429df9e1170ec17fcfe93099bc1a1b96cb9f53ee9895ff0c92f3ea250c05e669aad3d07a556e639bc1a112d7735cdec154cc72d195ff60a3cfb40e9b845a22770b8639796c9ffa9fda72c9e9c94b60b8734f0a7c49d)))))
(br 213
(br 156
(br 135
(pk 8 27 0x25a55c729b5a822b61266fc5472e39ad2e14032be4d67f8f30ab6254089a8a63f921e5886fbbbc96a70575cb885f2b7e394a8576c6bf7c043929b9047fb76975bf7796d2ae3a48b47e1e29c0a303e0492520f6b6da552f264d613ddff07a287dcda549307214d77f4d3a017689be52add91bfe7694a29243e262d779ed82db31c7e9ad42e634d31cc7ae12231878511f78ff1dd64d6d03decf69d0d7389d31ed35a90a393a6653db04721f6ecd4a47fad04845ae7b699582536c8ea61d74c8db65e6c6c12d35da887a74da24d69b5b76ef26a335db4ddbd8e96c583)
(pk 8 30 0x3fb0e8a658213549d8a6a30a9d722f922ba9bd038831d4cf5cde24eb0b8b58ec60b237d44999a5585de6ab75ce756ec16656b558096c1a068ae6d971ccf590540ec1155dffd4261725ee1de6c2a9a0ef29a752d98e0f12b4c48a65c0cd344a6d54c7584170ba69ea4dbb237b41e026a69fd52e115d01e013f835b95e54a684e15ff37b1b0c034a17453b52ed714ad31c85d64203d7515aed6cb4e10617d7b23e1474c0f12110cd69ac285cc771dde4dd75b91a2cb26a5cdca6b884cb1565fcfb90a56a09148bcbc43bb331d4f3865879a3352a1707beaba791099a58ca3310df514c92173f91675d7a9843999084c922a9fdc70bb5a5c7c0f4b025135e5b8ed42198ea984cd4041ed69a9645b76170f893f))
(br 174
(pk 9 33 0x28cbd710b2e4f2d9ae775229cf019a25e69875dec63973b4774c60b35567f047c72c57059ab25f042e11156fe2985515e4a47c0fcba8a14c2eeb45b0f9e50a52b4522bbb4059ed52fcfe241f16f9b2510465c3fac7697ed49a9f3eab2e6fcf721cb6e3d13eb8c5314133d3a93f848ea53eac3acd6de7d569150a2b96bd89fbb26484337bb878a545de8aed1651b761ca249d7f2174c2398d6a7a7d9ed67f1f1adfc3ed569aca7cfb0a924b50bae13dddad0a9927f77bcafc493bb5831bc86462b2fd0a0f71c9255e0ba188b5d736dd613f9bb830b847634accb584fe8b9e67a5f7299e531fd489a9fe52aefc835287cb5852ed5b5935b40f678911c08bad7612977e8a8309d51345d0f3ce0a5d3c85e8609670b7f56f0a44e79d5848e0fad528bbaa4cc53575bbd387fd31d093ba5dac2ba935cd05907b7eb71fc7f3bae1f6976305e9ae847b7a70e91d4e42d97dc8565157678f99e851d37bca5a30ea6c50538ad74d014b9afbacf5b91ea92d0a390fb762b6e9bcbf0f33)
(br 114
(pk 9 28 0x27925071fee389585dfb5cc3a44f6deec5315c7e38d33cccce3bb5cb54ed6174581f774382b53a2c41d16ee021601ef02bdb8307916efc6619b39bd2ded6b85066a72b423ba159e1f53a583ced9702ea74faae2989416856d99ddea9b0a5a2b5c8542efc0477597688b466bb510776e99510b06d71270615a499c1a1f30cb2e857aa422b92e5c8719f2fbc9609836b1721654e45de1cdebf3764b0ac269224bb9492f4ebd439c495f8ee2eefd166a42e381a22cdb852addf9993d074b077c87cf0d4fc9790e67cb94ca76959010b975864255ddf9bb1f9520ecf4bbb72f35d6e252114db60b805de5ac1582993066761377b63394c837fe0e249993e8b26a2ae8433bb5a2b5d3e332488bd567b7871b2a22dda7241f0ea99d25a284812ab81155d56358f915ad56ce2ad0edd99866cf39da5b25e43872a54ab27809160448d2ba61433527365d8b575bb13d0d3892b722dce422ae658149f4bc8ce9aaa7c301364e83985335bb5496bf0ae843976b5cd714a7c6465390addaed5c30adaa5faddaec68a42e1f04a74392c7c76eec55b3dec5fb5837f)
(pk 9 30 0x6ef5d4a25594f8aa2b6b2ad3d3f1e5166a963fc7ceadd2adac4ab4a41eeeefcbf0bbbd44048da4d3853591e9c6742b0c872307a2b748e841e53c8d4a175ce5b3aa7a8b6b0583d8ddd15ded3070abbb91c85a60c33d3e0a699d1e5aed3338ff855115b9b77ed64387c04c6b26710e97ae45b52fd0607daa12341d154e07fcb590e6d454b41bb9067ddc72341db94848e02218e44a76b2f33bbf1f9dc279144ba3a25264fba945c752d563058eb174dbb0850ab390994cf5c5b99a967a2e8eb44336708b182c8cd32d8add84d3de1c42d4126a99a29a91844cab79642b5d07645219e2eb08b76a555833d7474b8f334ec998688399cc9ae836ad3867d1d3234f52e9e106a7393b53ef2a9a56585425e50ce40484454a2995717568667e53a1c5f8cda88629154e6f2786907647b776248a453f0909a9c336aa9a0f580bd62d23e3590921c2259dd9cdb529d08096e35252154d2ccc25fac7276a0290ef6a5455093db2d4f3e1f90c5671f1ae3ab242ea852e808fcd52ea20a58aea7246453a29cf1743bec320f766619b3dc71c8693cab7b7f4d))))
(br 199
(br 156
(pk 9 34 0x665b866ca0f158b75dc740e132d8aa7e638f9ec8b340db1eca5b22d2a5f8a5fbbcd54141d03eb3b43342020fc18ab3a2160bbd0384c4a5f41d2be5b6cbc567edd9da21b8e6a6ba2cb6024583c26b94c28fede428ab333535e0cbe19eb634db22d96aca5b0a073922ab8e6f0141a6a14a5d40cf5cebc8d67f4ac56eca48f13211d01354b3f15a14bf599b88b4620f583cf9c9b88a17ea638ea50c333eb1e5f3b5c71fe8510c56a5ad0734d6b483a0c85f52d7ff5c2d3a479f887843ec7f655b2c651ff8b37cc83616fa203fad53af52d4112cb85ba23a7b3780a54fea9a0df52fa3c26f35ce110dd2cd537079652cb6b5743f7f245a5422f33f83d1e49069685cd9a2a97fdaced31dae1ba5a5c84de1fa701fc25ab71c9484d2ad7e507369edb60f0b9841e5d608acf65207d3a692c7e0c63bb45274dd97cbf42eb8c731cd2d96add0a29804fda896d4f6d6fe30eba0ed69a52a7268787cb67699c4a298fc3a8e2e9)
(br 114
(br 216
(pk 8 22 0xed305592d35117074beec41f76564bd397e42333f8b2b4b33497d6b7429aa3c8cbf2153935da4b9ff0294fc767358ceb51ea7ceab59950fe3d0384dde026a4589456e393cb629b72ad647d4e4acb9094eed111191ea4ce5b9f8cfacf633cd0a753acb5a696e6ddf90d4c4f8383f649ad6d753adc3e4246679e59258a373b4e3cd50aefc870154c459988bb24a90cfdc725507d269a76ae1)
(pk 9 33 0x19fa5bb2f9165f8ad6e5bcdc8c29a5b56093cbad5590354809852e7539c7f8521116ee2d6b6183125ec67615b8866199016d90b8ec10b974ee619744678feb82ed65a9725ec14e7418b6bac2034e25f09064fa7768ab21c752ec0adb6b85cb56e29a725e66efd346377158ffbbeed395644d45d12fbbc979e85011dccfa2956ed2cb51f061fb77ae7fc8b6e528cd3fea51e26d155c5314e96e3a252fb8edd83c576d8c63e7e2ad2f07e0e67e126487e57491e7741cce992950f8ae96ddafc1f69299709e834bcf2fcb7d2173389e8b6ecba956ba73596a29bb7b00a0e9cb345fcd516c29533a0b4b9562987f1edda126b5a9da4b5064b7f27acbb4671579a5581feb2d2ef36fe5bd387fdf81fa176c570a8eb3e13054e9ac2c160ccf427b07999c8c3a44f1f6f))
(pk 9 31 0x1de0cc76bb5956116ee3b854ea3b9aadd8c26104ba7e9ea95afc82c56a729fbc844a0fc16a0b5d70b82b066b8a0a6dda94fc4a6a838f0ff497e3e33bb4349dd0a21cc93562d6d264cb835fe55c4a5f2310c797e264ae35ab6d9787ccedd063e9046283e571ea9b4cda6dafb5c2a21ac9dc74d50a7e0eeb9953705a8bbda48ca564436b7692e5c04748855bae10e5a073f25f43169284243ef38edad34182c31dabb4bf2322ce6c3eee69971a4fe292f371687d48852aaef91db4f84750cb7395997ea991a0ed555b39bc11d253ac9bf0e34b3e9855e9f29a9a6d63f352352a3a5c33635d22cc83a661ab7051753337b4c1c8ec9677669a78ed0142add82f291c370693dc3b765d4ba5d39e46bc66f013dca7ca45f370e6b0b117bb02da866dda58fda514d78d65c3bfe5a022213dff32895c7354bad16edadc8e952fcde0213095a52e686558fca51e45822a77b42d17586f97a6ce23b4d64b60c7cd2d646c65f6ec9ebb50a026a3f514b8345d6ba2949956e664f7b7f4d)))
(br 167
(pk 0 0 0x0)
(br 206
(br 127
(pk 9 30 0x73636f9b3bd1c3e3914810893cbf7f4e74d6ec6bb76ff0617e9e97339ad1e0e41ee8a455dfdeac8edd6ee1476f7e2ffc99f8452f32a7d4574f5e6f6bf9b45365e1315a798e469aaf4ce856eb76f2952d52b5b0a135ea8f2a94189f2a43b55dcc225d1c474f4fae56e8a633feafe2dad0911f5c972315c6d853b43fb943b56beac68971f950fff59b83765e76f7e67c51db4ad626b048ec2a515844fe673796e790709a0d2f5d1427549a37c1a6efab48b7874abbf23c7a8c25aa54702217053447aaee3bda70a0c3cd5609fc16298acce020fad8aaa452cb9823fe48a52d61f08a1ea7b92405e5bb15c1f7737affe826377064f87d86f39ad663e9338b71b5c4a792b2165413492542cfa533065c83768052c53065fbf8a5b94162b4b14c3952a7684f6c9685172131)
(br 172
(pk 9 25 0xb8d6ae3eb850a76995ba725f91987762af3525de21b7404beddbc918ae1f2fcd4ed70ee6ccba430e0a725f86e7d7762bb8732b9b23439a4aba3984d255c8f3d64dd8f9dc9a9e60c57d4634ee9f64457792fd0acf6e570e9b91b7cfb4bbc20a82b75945102a7a9dddf886492ae37f0e742af9e962d679dcbedd9197e13e1dba49d506f76e1678e9243b0747a93705b95f5a20ae5b41ddc3e4bd23bafc85f2cf3ea8cd2ed13f44770fe6db04f83890ecb248ae43bbc05bb2f9ab188dda4b5f947ccddeb8b62bcafe6942a687c22bdcb69b5a1437ebd1012487dfd2a3b4df85b947fe6c1d852490e1f55c779d4a90b9edd85db75e824269527e1535e455010fb765f2b895d76941d73addc3b593c1e9aaf516a633e6a3136157e3fa59bcbf4d6987d5e84c8cb51508de476083d35536d85c3eeeea6bb9b0abea55e50721c26390b92404a2eaf331da66084b8732854d5e6c6fe9a3fc514709696c256e02756ec2663b4e5915187c2d852fd370124b18ae6a156edc390b65e613377148c7fd64b1f11eba69f32a6564498e450f80cd1e4814929ca03d58d643ec14de099e8be931)
(br 180
(pk 5 18 0x35c4a396ec622b8fad3697d44479514c29ec1fd6fa67c501231d)
(pk 9 38 0x63ae6d8ae2b85512fc85dd9a40a5c241fe1772fa6e8a46faca9f54f14cfae0b5658313addb752a926f0ca472d0fcb4a8adbb16a68ef792e1504d341e9eb55f5774f2f9a9166e2db227a34289545964dd35905afb5298d15df474509a55a72c7ce6c03341e9ec7a92fea4bd533d7c0fb18864f459623cd7d5c3a3d463dfe926b4ccab2efd32f669d6526307d697e4ba78e9a61462dd91a7cee9bac94984a62b5ba92e1db85de5a23cbbfe1db8cd42a3e9b8c334b4e897a7a3d49bf51325f09e1d53bf159951585cda6e851d6f30b561de1c69c2f63196d7ae1ae6add9dfbb74a2bea29a6f2c9a62d6524f593bd12552dad3e2a937bf012913f412863aefa84924d23ed37797e973b8ed4f45965f2959231d14d9e0fe09bdab531f54618c297c7edd172c87de6838ac269dfd20b77b056b2f8e34cf857f9d5df8e41a4f6edf4850fda8e5dc8c04779a14969f848ae6d26fcbf21db60d6ec8df5ac3e624d13ddf044b0f93dbb4f48706bbf1c9d4632bae2ce12792e14bf21c560b231cb05350885bc97aa7d8a07fa58e6d3db0439dd2935c4c3e4bd54dcbe0e7eeb2107c7ed663bb8349e472e1767f9))))
(br 156
(pk 7 28 0x194b4ed792ae469ceefd97aff1ecabc1354b80e979843086836b31d3405e6bff4aa68f577f84d26a1331ce9856475af2a2988b1d5660f6ca29addbc854be4596a14841a63bea4db22e35f4bf89675150b3710715ae7f05834049b2ea43aa0de697441eba6b924138541d2a219fcd4042e7e26d1041523fcc32dbb0ea331cba858f00564535a6a528ad68f1f)
(br 174
(pk 8 33 0xb64b4929a76b8ea29576b77f9e6523cd33fca9e8e87f555844b496cfc21b5185472d735cac85a25aa721c38d4c927d0f2c576ee0c495d1f38bb380de7c56dd9741eb306de0e60dfc0b05d19fd64576ed1620ceb50d658f8740a55ba6ba6b5a291655d4e7f3095dbb2335cd99fc949b9784ace4b8f4a92cabdd119590765da4b5387d85978951e6d6b3ee45a2afcdd906208436a45b74162ba5a0e8f42bbf5bf910ad645cd4b096cf476bc61529591f2cae8ff0dc8c1e9b8963e3a953a83cbeb4f23a469f41d3cefc7211f0bc88edee1c8607d2574ab9851623d54a8ce1bbcee96e4f6a9bc8dab35759aa5d6da712c7c1bf97f97)
(pk 9 29 0x45b54cf96c14ce23f58ae5a1507bbf09aa696d5cbaf5660916efe9c8547a9ca41e462b30e9108ed872af50e733dda428fc968ced098083d243fdd8d31e5a2b92f0123cfced08b765f8b9a835cba2c5265f6f9e42b1b6d06b64e56ae6b0c9255d3732f6ad324ba839a1125e71a41fce22ca51e832af39c6acdb678a734f60defc3d35a5c7c5bac87d07cf2d92fdacc1e4b4183c049a9796d39dda65e8429cf4fac80b58f6d64587ab65d25e5976944e83cdda1c149ab2ce15713f2f4c93383fa1909da9f2ca2d562e83e2ede7214eba28b7a4d2ed1db4e55cd47f8416eba284d07c21f65e55cce0d22c16492f85d41fc87e5ca31ed2217694e8c5942f9478108b9747a0c8d7e216a693b2add3496e4fd3eb94ede3f279a90621e9cb483f313fc8a6529514eb25c5496d483a59f88e15dd87e4314471dba4a4b6947c7967a95b64f3ad4796d86b74f47547870fd1e558e9184cbea245a70d12e0ca5aa9524808fc114bc831ca6a5bb571d61b766aadfa8854e3f010997c748d44d48eba20f3ec875ae023f6ec2a6a97515927835f57b7f))))))))
(br 87
(br 199
(br 139
(br 162
(pk 8 25 0xff328e5d3edff4e7291a19dce62b1997d39ec96c3fbdeb21795b8337fd7074ece623b24bd6e93868f23b6e67a399c47179a18e6fb0f5e65666aca1b58774a2e011885bb2b723809db3db67b1582faefb884f6dd3fbc97c04661d475a16c01c582e8dcc66618f175b417a516f59682f647dd1dae7456f25f9a30809edcc8658774e2303492559365a95acb59e2508a55373f9d7fcf6c71481c75e5bab710c927bf64b761333ec7f0d4571c7f8fb5b2dd0ec5a5843c7cd0cddc3a524dcaa137fcfb027e6b3e73b452e8adbc7362d02834b1d21c658ab2503cd0875fd726a3592de9)
(br 102
(pk 7 20 0x3f6cf0ce4ea5b57483ff91808db2a47e79068a032ccfcbcb3270c5ec6675ba54c5d857eddcb202567ed1cff8adf3808cceedd8570a1d19989e6b26554892e94f725ee975be418e80bb41f7359e7b49d2ab77fce87614beb276b749a045be7b5b1a6a163f484a85bacf07b599d6e2b63298f33e14ee079be661db279d7127f2339a47fec6f813f)
(pk 9 39 0x6091cca49235b93c1e310bcff87f64f6c6b71975c461a0c434f693b9973811237f7eef6a52eadfc8621e660b8fcdf7dc31ef62c8a52669917ac13dd8c6fbd96bf9bc5615eb96c7f0d1edcc6f3b1ef6c3aee5adc9ed2ef1dcf0ff1fba0351e96a984c537f5f3b36b9c93ec1e0d40ef3697796c265d279bc770a1feecb2b705c34de5a3b030b48fcfd65b632e93d647684cf022c81a290e45bf65d6d8fdddc73b52a1696c6df3c12ad2af2a5678b5f76b87759ac5e3fcf45b2cd6e62e8b7051e0c30516418bc06c59273f0fc342a8cfc817d96ac3a3571e833b0ed661429974ca520be7a919252c5c8a3a1dc28cde601c43a2c4314c72f292417c1aae4b2d2342a4fa479e920d4acf1cc6683fa52acbe45b76d21dc29948582c67ce8e2b18e957405061dbb4672f809199426832adff609da4752368eedc064f068bfae731f38acfced0f24ed602ddadc06f36f4d10a9bc79166f2ea0c9e41e920d49da7331a7)))
(br 123
(br 125
(pk 5 19 0xc60cf7791f87dae3b09a077fcbf233fb3d8cde6fa7ad3)
(br 140
(pk 8 30 0xd887c376ba0c8fc645b763a1d5a5f698cc01a76a7621de787d649952dbb69b982f0325afc7f1bce8e52701972b19ab2d2ad34dbac3b6b05f4ace295c7159bd5eec5e4661105e7639eb3cf4c7243b75bb22cceee3ee178eca86652736f9fba6974fc3b179dc72d8bd5d03a5b4d329b8e975bd3be2ef0eb24b1376da831b75cce69b7c5ae6035bcabc66b1f1fa552f1078f37c9bb04ecbec6d79e806336ed1e2fec4d79e529940ec14b23c2dcb25f7ec4561ddd8fba5998da8b17c0c9652ef81e692cb5e6d6c1c621f5c3efb152b76fdbb9e5be0ddaf4cf325adafca51b75b7e1)
(br 135
(pk 8 29 0xc635d7e55a94574a845df84de4bdba7fdfd1e3db29be1f09939d8bca94874a8a66f9de62b447ec43cd89be9ea0703f086e2aa94267e67a92d8c39fa641d160bc1ea53d9be6f3684886e61c905039fca5a6136b894e8f6ed2303ade4979be752ebbca0e651f6b4ab34dc90eb38be1ff1e7e1fe2ff5f18cf5f35ceb74cef3c726987465b14c3fac7de6a7a5d12b23b10dcda43a54ab1884503a94b61f379fc1fc62d9911a2cce2b14c33c7a958c565281dff0f83cfcd6ed19d4adfa7)
(pk 9 37 0x1276ec33f25f6e8f3ba299f722c92e1ca63cbf71c96c5e7985187492cf2370eed30ed8dd3ffda0d2ce61cea79a6d09cf725e131295693b3c222b037cb1b165fb74be23cfda6731fe105072f83ccc65461d778aed30fa9d888d068f22c22cf4c9276bcdd97b87068a6558183fc2d72a069496cab39a9dac06725ae1f9e89a561f30aacbf67b387b3f3c822ab2d79999180dbb41b5cce293a5b7f1ad9e3363418e86e0afaf0b8e465a234a0c66949fc52ce269e6a4fe7f4e52e3171ac53b13ac6a5128bc478cc767b155a6130afbca47beec8f0f62cfc8c2d4b9a746c4ea9cbe46c633830457eba32f7668385cba5a29cd4b698e42090e23fda7a67155bb54dff2fc3edd22d2ac63315bcbb8d73ac2a72d796b1585ede1ee64b63b5286ea70fcaedd866ee3da32959c77f97245fd30cf58ce74d7aedf))))
(br 163
(pk 9 27 0x7c05cb604ebcaa56b26a314dba6af909c66154fc731d6722c1df239b13627e3e0feec06d95b96faa0635f96f9e5254e9169b91cbf52a670a914a6c29aa9af2cf3d8cc1e16762769dc26500dbe37d1cd5d631bcbc95bf41dd993cea9b72909f9b11f363ba6c43ff32e1d953552a5b9fa2d37309072a7b255bf0a091ddad0743a066d79b3d2e2b35afc8f84ed70e170eca8fcf684734b22446e3ee2488ac5500928d6fb999abe467ea8e8740bcda6da794e72c8bad1aae65b79633575a861d3c84307b8f3db2130d2cae83cca670d798e703a0d4ac885eada6ed6235f81ba6135200eaa0c438ea0c5ce45d7967808e426792b27ac5c19e4cdc3bd87654f223cdc56c61b96a0e2b9437abb729b944cb6d6953f07e461bbbb105b0189466c7b179dca495fe390bb7645b7426426afeda62ead11916f21ade1f70bd6e6aad4f5370315b871d4d14c7e473d976143e4283fe47e1980c08e9dadf3b)
(br 179
(pk 8 31 0x5ebf8a6027b11ecfa720a299b97e7b06f03ac8a7aa5f07809811adf7cf00fecd8b3982afccf7b22e69ad64c4de1894d2a7f3b4b7a4a74f17e3dbf91da52754d2a4f8514e9eec56e5d6dbbc9e9a0f010c61434d56c59eef27aca120c1d9e48106b77dd9b6f62298947f7683dac266c51c9eef0c7dc69f645b3d85cc3b3ccba31298093cd7a48ec1593d9cdbe4d2917a024f5921c9ae642dd9d1eae171ff59bde66aadf91e147fdb5fb3cdf478eb229b998a56484ab1bf0b626a8690521cba81c9ebccbb3739a0eb75f9dacf123be2451e29811cce84cec83dd83dee34b94fb37c9e223ee580bc617bd5d65d40e45a9c06afe149b8123d1c039edd93c02686ed174bf4223b6226b73b77e3)
(br 95
(pk 0 0 0x0)
(br 187
(pk 9 30 0x5a6b9160799bc94191d32ff9052d87fa1398aa11f5c1e6ff78f2408c29ad55a4274343d79b9069e5fa3c611b9da311d5b9be5b11d3c179b64941dba29bc92a8b0e81393c941c2e3fdb6954d3f9574cd38f286b727a64cf5b8f8fb49cfe5b27aa63bde6176899c21741b752e769bc2229878bef68a6252e5328443e9930e6200c09fcc3e51edf0aecbe257c979ff83eda1bfe8f9a035bf154f67693ccf8d6861e3c90456b7e47955ed40e1b91e6e1a637439f62a91ddec7ae615fe909e428f43eec8f012fd2ecf1fbfe6d2ad5eb766749c063137c9e179da176dca187a7323834cea57967bacc2f2d9a1bcc7376e4f0f265b5ff5a008863de4c82a99745b6fbfe735a37c1ea997e7dbff821b99c9b0645a0723b5573a97083ede39eb96e0fc5e1b9da470f93e69b73bedd3773d339b52a3ef5c1a6f52e3a7)
(br 91
(pk 9 26 0x6b4a9ae154eef40e4bb984da618b793cc3ae4290be51e8497d2613981164edaed3239cdab06428e6079e35ffe73359990826766ad3b4f620c3fabacc2b6217e7637b0e661994a7737033b2f57539d90a2e478999e84b2c826f392d0dde6a99e335feb8c332ba59016c43499594f29cb47cc2a77d867ff8f6c49e70822a84c8b1880addae953f8acc39357eb2a735d3cdb6b1f1b1d77bd22e87e66d8e9865331fe1141c265f77a9c335ae6244732147ac9eda4739769bb4856d883e91597c264bd73b7709cdac2b099cc3e014707f49ff5d3ceea148593cb876ed21508766d3d8349e1f49c76bfeec5f42bb339b4dfb159dadd87c06a7d71844d1ea739b6ced6c43ed77fcc4393ac67b0ebd89860e7dcdb310f9bc852139a5e795d2c8fee735ffcf36e47330bb0a5287d869db19525)
(pk 8 27 0xe6851d332cad2eb226bffcd684be6b9a4142639cb9afde4ba16e70ce0706685aeffbbce7371cdc926eec9b984fee65f645deffb6204314f0ec855fb7681e3cd72413c690577a0721278e974de8f017d81e2413b214fb2ff5b62024de0713cfaedd99ee74e011f0b4cc5b674c3afbd2b72119a6e81d32b250c1a0cd6a5c039620276698cf5bbcc217acb2281cfb4cadcab2e9ee0f69afc6b6d07b04ed1f8ebbd6405a4fb40e8e2ceb696f9b12ef9844cb2104ca2badc8e5d7797e134dd2e483ed3c85feb7f1f8c4ed1d4abbc85d22bd71691f764f358f9cc99690efd5c3e5a2fc1a2ef86e347c9ef6a411209f83f039be0161733ec7fd7a711))))))))
(br 206
(br 102
(br 162
(pk 9 30 0x6bb196865ac7d125aef4b5297de65ba73b91d3721dfb2fb0cc3c12d16cec2413ae699c8a11d34a94a9577a5a6a0c4e3bbd92d4fafaa0eddec9ae774f84ce6a544427d2b842476ac1add37964b1ac8e530745abae7ee556421ce6b2d7355307a3291234dd6e6752ac90ed6cfef3a2c9f495768e6bb8575a1397c9996d318a9d8de45604fa3baf83c26522b6da547746032e26e12d6b73a1385723be8957d44ed6d81dfb2d64277ec677ed7f161d95258db67cff22397e5c6d539436096cce47631767b0b48ec7346e1054ab204c32e74397e1217f375aca94f68c3ee5bcc8efa1384c229937a5cb6b76b87e9115192d4ed26acd833bc7f894572a98dabf42dfae54acb21dab8cf46a22720f6ccf973bd49f48c4c46b11324d5c7456ef792d963358c76044dd1b994e0297211db5c570e515837d54aa3ac85667f922bcaff1591d454e52f2a7d644a8c7f84d2ce6950780bbbee003fec56050777be74f52c54a1d84ccfc5b3886cbdaca555c733107826fba29fb3a62d9eef079688697488cfb617f165729113a4e953f)
(br 127
(pk 8 24 0x95771fb76438afcbe84e295f64e03cf268fe6e1310a7e84049f67c1935aa956ec24054884b4a52ed695096e8fffe0fd2e143ccf609b4255309db6dd211fa552ed60c9db5d1c9aed0b62d9db5e14c4d57d41c50cf7dcd09b0cb66d52a28fd2a42eb30e5ced09d2374fdf5e527018c5fbb6dccc160a865883dbb4bb0c8d6c3740e522db75284c312d12426aeb19075c42c9db431733b42b7dffb7c1b83d822536a958c2212d6196b9cc76dda5c8514eebf)
(br 172
(pk 8 25 0xd301fd9a7b078ece6ee10785230301b21c6f36952a696d76790ee6c26a28403ff807a473ef21776bfdfb069d397aa696b907b7e0215d6dab8c38c84b9a956ae41f4c1ec17733cec09b57513ba0edda9629efdfe74dda59197d6484a45dd8dae5f9fbea872bca176c771dfea55573e9f476fd9d355094aff6f288659b3e9e8656e42dd91949a7658c5b1402e61dd7214ecc4ef7941c87296a9dc3bfd2dd9bdaed59667bdfa99d1d9bf70325cfa0ea56eb6cb10e53dc2991429539074e7f535fb6784e55c76428e03d368b4c768a2b9dc428eed)
(pk 9 33 0x25d246db291db16f32db76a30a310f7a42d970cc286e129a025233f49626d0dc56d39f15dbb2324e52768a0ef3c8cbf4421b3d450965cfc85a255101853a129b7a42b6fa2a8ee84323148abd6de7a7dbb089ec1e9b9ad2e9f5fc28adfb772151c9acf10cd36bcb8bd3d92edf33e4e951d21d51f486ed288a99896d44570a69cf15d3e42cbcee95457ec74fc1337d2a77138376983d1d5debb029736935ec2621e6e2dc34f84b74edd2c6470f7f59e93b75e58dcc5603feeb8fb2faadb0e9f97e2d09d8ced39a8a9456f2fdb6c8e67b7d2afad55f0eeec84fa5a3a2d97159aef337a5cf7a626e9988b54509a4cf3df9bbdbb28642a29a475b2fd3709851532fd179636da30d53a67fa2b632fccf01b6ce6a55f18a5485bb6ebc84e3f8a67be91a2a6422d33eeab6dbb2fa55baf2c6471fbbcb))))
(br 98
(br 112
(pk 9 31 0x10acfd50aea447867b9eccaddb1b5cb4cfd21d8133c7c8331e1fea1eabfc8e17211f93e2ef89f86233b238fc5d8b4e906015a621d0c60f5c0dc61d88f48fc0688763a3f2fbc91c5dbbec4428e84e96efe1cfac1d22ecfa62471f855cec3eef17631173eaf80484ee850ff91c3fee533f79f6ed873be3bb54777d3a2dd23b8c614d8839fdff30687fd583b90994ec3fc392cc4fdde73046fc5ba47ec618bc983c38a63f429eea5f30691e913e863fbf3661be3545822783fa5aec66287ab76720089ed70909b1bce93135c76fb8d5d29833942dc1fac305d82731db76fa03906771f30c363d43280982b6649430dfaff1698872c11f362038f7f3d4afdea8a1a38fb9ee7e6c437ca36bccb118a8953d2eb307aff52833cef875ea3918fd690b9ec5aa196de627b48fa957ffc69ee1e74f552218be9eff633f627e7ee3187a9f7ca8f523bab)
(pk 9 30 0xa2a365cdcd8daca70ef62ef6233c28f30ab2fa1751313b7783b85cef3dde7d8aedd97de7aa6a8dd98c29ec557f0a6ccb82d84d1a5dcd3c7ba54dc04ea8e8fc9e7f6ed0a01ced1c215dde67f797b6f20d0add8c4ffae6c49e30e24e6ff9ef8ce6cee10eef067f3d9e349e7bbfe975a0c403c29ee972f94a6e9906f449f860dc7b6f964b8775d0aa33e4f4564198a5d2c834f6b8b5bc3c00e88e47e02971889457d8bbcb1799ec26c6a54b3f9475cde850d01ff4cef3378fcfea9a554a3a466ba796808ad0ba439cba58a42eee4bef3eeecfed7418f82b46ef2fa545d8c48ed76ed2e4afd07d0a2ec37592f91c08eb7c6a90a5641a79d90bed0981321679db7cf1a960d6b87ef71fd4b49067b8fbfe1b48487090985e9a1ea82614ecd5774ddde52d2960d464a88fb1217eb9b2fd061e158da1f3e07ada7))
(br 106
(pk 9 28 0x3874d25ecbe69197d444ad7cf6e91cf7e7a6e9c9a57e3b97cbffd80b762b54c2721795fe976d845965cad30caa6254feb8a58ad754c972ed30935ca998b979ebe5b0780992ebebd21da26ba89cdcb7fcb612db470ea12681268e91d18038342242836d80b5d2e3b64133b14a891b985726f2cb204222525e474f4de4d46ee2bd8896833795733f2fe1df1a4bdba3906f3d5fea9bca5c85b6478501df92f9b951bbac80712907c65a13b0dde9a96d29f25f5cd723b9ec5badda1754133b83c74979399f2ccf99209f7b5c5f8a2ba884e07e5edb3f0748c372480d14b4bb1874e6a33ec36ec00ec68892d25e934e9842db831f8ac75ae970a25a30d20c876e8ae4914c56a9b591b765237ad16b9c525c299f75e58aca5b64b4b95d44050add84afbf99edf)
(br 78
(pk 9 32 0xd67f833b9f67ab9eafae77c69b97d0a46c30935d3c743252a227848fe7e52b285144e89824acec6577bfe5f42b5f58a99625fd893db4b237214321b8ea5b7d1c3bf25b3dc1a6c4474e7d96d6421d8a9c3a3f014aa4e1fd3b43799435ce5ba251298febe23cb0d67e769632ff83f0dc563b117fd64a47c3f16cea9d0a15f54537fd2ddc13363adaedda5a8a14345147128650a5b230669f48fed224126056d90be8ac132a970dd2cfaed3de9c75bf4a0eca564323a46fa124f32a0d2ca76f897d8eba39ee5b0dc1ae6148cfa7d5692f9e6dfa528835bb3387f5ccac14dce6c714a7259dc039ee523e5f7fd8d64241f4f1d12f7323693634515ae7ccf0303fa21337d2e961daf36f949b69c04021a37c844d2b049e6c6c994e649634f988d277264ff62d71d2cc1bcc3f7d3b9ef0a53e08df298d8817d1f0f)
(pk 9 29 0x3b4f29d829f2bfa39627bb58ef2142bfa59f99f27699bbe437e4e12da339bff607c25bff5991eaed3de9cdb9e5fb76176ebf74a6abb8e9823b7ca52f36d583076c1be35bdaa6fa4ef233d38ce7b87d271fac92c73c67477560e9db5d2c061da78dfa60081b547ce7fb87f671d3cc2a0d27951dd4a1a42a0c3d346d53944845a058c3b6fc103c49cc496f8a76f7f0b64e9783e8a4f093f9b4e73e2681d36b3494a291d289a3ffdc5c7f34c1bb485099cd44b6d6ff9fbcfa4ea525e127f37cc16f3a62232791cee52d25f34b39a7aa2b7792e3e69b5eb86ac1b79ad18c5649ef39c2b0f9f8b6041bf91bcb4d3f7d147e655923b3ddb44733cfcda6bc50ff19086fd7aa2d90808947568699623a6699dc4d2832d57301cb7701ea8ae5f619aab5ac2ba96316a789476a70ed1259899c3aa7279cd45acc14746329487d4e0420fbc74bf09b0c8f2c97448f48376a8c67388e4e0073a47119899dda4b01f2007fdccea53b5e5b4131dbbdae7fd4be58dad143b44ab9fcd119bd821f795aed31da4e2fbf868768fd8b7966a5a4e25159bc248e1fb1)))))
(br 192
(br 102
(br 70
(pk 8 28 0xa9848ec4576ed0aee092b57a2549cbf3b368b6a23feeeb426c877e63e89025dc0b74436a9bd2e9ba93cf49aabe19ceca5ff6919087d528c29bdb6973b52709c265f69464abb2d6903e8bec0dc5a0fd33684a8e97aedb72cf283d739e689dc565f844a5ebb37944eda71446965b9bb52468aa33466e6793fea279e95a1db2df215444a7ddbb6d8fb6d7aece65297379bed5d73ccdf45014b9bc09dbeb47d6fb5c3c9bebb0894548a66e37f5422ce94b98b50625b3de428b52de44a8ab9da5e5519a125fea9a4e763544b0d9e373699e855b86e2b216f8259c257fd2f5cc8b9d39ae9bb4e3)
(br 88
(pk 8 26 0x6e5359dbd5651abd1284cfb4551635397fdf2cf78bd6cb39ef8ea91db3df7de6cd66bfd4d6984e934b78b7ffb8c45b64fdf4b6d3d6ae37a5c77ba5fe6596348ec22f28ab9fdf69b5c32ddf319e1bf42b2be7d5d80399fb66aed5d89c651974a15272bd7be2d67d123099072cf5d8eda6dcb77753fee2d3f76acd204cf9b84eef35b5d2d1555dfaec77566694bd8d4f649677442eb7fc87636ef935dbdf719fad5e9da5aa7233574b348b7fde88051abd4534cb358990aee5be37dc67b2bab1f7f26b5908a9cbf35e91d8ad8daee86f24b2519614d72769fd195a5dfba592d3e66eadc4e3ce478fbcf199a65d4e15bb84e53bb5e6df)
(pk 9 31 0xeb62f2db2115b5527539aabf1276965f3ecd5d2ffb0d3e34dab0ca77aab515de5b87a6485d73fed38c422ac231d8a37d506fae631bdf7d26a8913fa74d9fac1d670ef55b69f3dd8d6e994b77b48b43e6e42949f3d109daac6ff9f65f77b4b4daf6420ea62ba5cdb77231989465967456f29963731eef9cf2813ae57bac9659c0719e686c6f7595bb9b5925a50de50bdf3b56287e6596979be71b8357a57f8c5ee67b39a59f038cf3708c4a9003cbf3e863cc03fefabb19fe8d655e0db14eae048c1d3876a79b8fbf9215ab1e72f3cf32a92dcc7dccfd6a7131699f2d7cd624ed037a364f35397d4857217b37fcb94d5aff790df9dadb7765319f4f785194ed1eeb4b6f9dff293eca364e8fb8b4ee75de5f2c9f7dab799e72c2724e172eb4cbee4bc65217be9f6c1503848364a869cad5d964fec67bdc07097ce743f3d234d11954ed617a5d9e5f34a340e3757a253b9b67de58b23b9f372071235b2a9d913b9f66adb612795ef0a0bd48d88dfccb203fee3ce3da03fb1acdeac83a4437ef9cd5a145f419907eb16e6c7ba2c854b7b53ec601db121eaf77dde75668777dc7aed95673c973d37bca42ee833fb273e77b99fe6139dadf)))
(br 98
(br 116
(pk 7 18 0x3718944eeb4661f398cdbe87a84e46558e5e52fa0c7712a8bd767be0d93f79e8343ecc4fba5bcc24073cd2d371c9b4de138353dd8837a72892f0dde7ee6c7e97e9762f498217853f7bfceade51a403fee72774de69352abfc72d8bf79f)
(br 112
(pk 8 23 0x75ab84ef32d04d7c1d8333c0799269a98fbc7a9828cf2fecd21f1720cfb97c4f4fb4fd25d47bd530e8df9e65b463e91ea2fa7fe05f4b6982d348f0e1d70e1b8481e7f8d3cbfbe9522bd4272dbcd821bf7b9ef8fb4ba9d0609bbfd22c50f3de61f5213fa763e4691d01eff3cbca72304fa7dff76184fc397ca7d2695a0f38df9f47cfdc86f29eff9b9bd50a6acc0e45577e4212b244af22e791bb76299d5fede57366d3104cd5c30d12cc35be1ccaff8345e3552ea712a8a596a7dae0f3e93ec7a9f5efc386dfbe554c7202f37be0d85)
(pk 8 35 0x165cd4762dd867d9237333798c5e5866f33c6646df2f509bf86737083fa177361d99bb9fcde9bbcf5437c08a66d098948b678c485e4fe3a55057463c1bee67d8c45daa951f778269e2d199de5c19a0d46caf84bb692e67653727b54a186f3e004cc376090eaf44a1f2d32b98bb16dd916f24f4b8f5db998d977a3cfe1784d866f79b54343bfdc60cc7e5964ccbf214a84c5d8c45560b54de219f7024cca722764f0c60c12b62d1b852771d5c83559463cbe7da6e7dc696973dd3e0d850860c6d774b89fed77886141a1f7fcf74dca53ecfa712ab748cf19847628518a54262bb76973f833b24a51f3696357a6f9bd2c3ea7d7)))
(br 99
(pk 7 24 0x1a61f6bb741ba7b54a41e71e9729e6a19f73692c830fb79ddda7abbab8e432e906e9ed7399f70f4a18cada0bd2ffdcd74dcd76d6b790925e81ce669d3293ee197cc6e6a8f9e69fb10deda1bb5453e4273ee7bf94d25307a7ab2957d05eab)
(br 82
(pk 8 25 0x1ae6f8df44ee35dbf4e1d9596c626be30f8769e7308689dce6ef2fb4874dae48aa2f56a7a6b28ad37da4ee9eb0c3f4c374b864ee37d14182e6f9d8dbaec64f1beb52a790b98a7a0b87c283876d6fe996d9c3b9b86ffdd4ed739a29be099e87ced0bd486f5a1f29cec5ad349c2edf03e6e28b79ddae6f9d4f4099da7ad70f9dd4eed03dcc6f968bca7047b87da6f7c6f428dccfa71bfa46fad8cf6fb3a7a698bce6c62b6bcb0cc1e771d0e70b84ee6d9e5b631ff0d2ab248b7ee76bf61f1894cd71da152c5313fc85e6bd39b19e8fe3e125b1bda65b60b9207b6b186927062b27f62e76bc8a66d14bdca21acf3b8fdca7ac290d3dc4b0a33f62d3129dd2ce65b2d67258f8a40dceec4b4ecd38e69aee6c6f6f853521f25b074c6f120bc18ea553dd5)
(br 116
(pk 3 4 0xd7442f64170d4b)
(br 62
(pk 6 20 0x5a76c8b7b4b5c8ade06c2972a54eef287a9e8bc53d61bb1a89cc414de5b3567db4a896b7d370f9ee6d)
(pk 9 33 0x2689b2f4a9c47ac327726c535888b442eb0ead618776c2f5fd954e767ed37543bd72739acecfbbf7017fd917dd57ee9add8aedd66ffbda1912d769a652c029cc138c093999fe93da5154e686d6d708865bb3fa90e6ce3b44b5a0cfbbfe5bb269eea7a2f4a8a61e9b46f1cd65a6c10dd44de66293da73592cf2db4dfc326770e69e934c7a6ac22a2b26d1209965adf03bea97ed3214eb7a7a4f6317a6eb2956c4da1a1f35846d6fe3a134b429dd86a745165fd826d539dcec3a7259d527b7572d7599f706ed6de1a41e99dad29a4d2dfa0be555635c5358cfa7a45b2e6b1126a914c3d06f82c619a686850c372d17b1894ed0c844534b09a71bd56a2318bf5ce637948cca19cd440453091d3b0f82fb29b9b4c4d34d3b8b69cfb845912db5dac0145a9aab1bf546b7dd4b1a8a6e731aade55868a66b514a8a67fb2358bdbe1e9adb16d0ff946d9ab96dd9195633590c9dc12a45b4e60948050b658ac26a76d9de28e4b28a53acfe1116a2ac949fccec169eaa6ea209733287a299b4256c9dd4ec13eed34d2d5589ede1a1975e194fae19b7c3ef7)))))))
(br 139
(pk 8 34 0x115e4be462b398e44905e3d14f61d93a1417eb25e9e91f84c404de4d0b89e433a4140375d91c8b9610e299caba0294b5b74265f635915b76857923fa04bf5e5bb0b8a63f9aed0623b2f5c9647bc9889cd79537617a2e0ecb2facfd37b18ade463314237a31cd35f48db94a5a404567ddda6d84eda0c6a7aca9a95ae54314b858322b4ac9675c9e0d79cf047a5831f8f7adfcfacf33f5d6493eb2f809cdbe0277f42b056ed70dcd7f4cf2b4ab7ced35b991e1e02dd834851094b15bb636d9956e8393d3e0f8f0dc56020d376e64bd722cfc477d1c93da5c3cda7)
(br 127
(br 162
(pk 9 30 0xc200a1e85e9e99cead3432670bd9ef39f4708b0ccf6312a5586dc6361a861b93e8514568c9a468ae6214d56615db60f6acde3083dff6abcb6d14e72d6837d600cd07be7089bd1432da61a6ed6b708bcc9e5feb8f25fcc36125c53b4f73566d6b0c9fdae11a5259375ce68a6f279ff047922d9fe7dba488fb80a736b11e9e5520f3c0f27a55b67f6789135c50f25433ed2ad64a3e11c7c7be785d273ee6d37b09cdac328a0239a3791316c1e4195754db62a84cda07dbbca2eccef39a0f8dc9abe79c522e1915bc3ee2915ff619436a9b5a199c325bc227b06bd07e9425d64d6b47a4d54530d1868daaf48cbec30983422192662a918baf5cdf9cd4887d2a4967a4e7f3ee2b6bb5b75e4be7e03dae2dcd62c376afd0acfb2112b742661dacbe1960a307dfc43e40f4a8be8d3c4725b92133edcc1a0235e13f97)
(pk 9 47 0x96fe6db7d0754ddf916f2c34f9491beee1cab238ad4a493384c102b54a66bca55c468b62cc3df957f42b1b8299b6e9e42eb798a66b9e9adbcd696fe23e58f8fb8af5f3cda2ba54fa4d961f54c57368979eff06608ff2d7c5be923924fe12eb0fa2a54575f8f2df20c7d74461a2373027a4083c3ef07fb10a499515a287c87017ec5e9b6af659df9bf9e4aa2c96fe7ed7cfc8524835343e8a459cc7202fd9bc8cbf3fbea0c27bb07f2d42105078f69295184d06524f3983d32458a64b0223953cfd10eec1fc67dd711d859f343fb09bf2d2767948fc536e554d2a54caebeed0d587b8b6373edffc334c82415038a61e9aeda1193a6e4dd1c93b99564de95979fcc27b9b4531cb3834d76f27985be2337cda6714dc3b2f37834ab239ff04fa466106fadbe7327cf4239a5b6e0667a9f6b1f0267691bf94b87cc5a76b6cc32736a947ea991bccde29803bf83574464b85368a6dd95ef92790af72eb750934df024b2f91bcc273f8347e2990fecfa5d22c053e36ad3987cd66f87c8453db1586f2a4faddc390e496db749f9e9bcefdbb85bb3eaf92d18acfa045320f2af354ced210f97))
(br 135
(pk 9 37 0xffbcd8c92676d916a53d8645309dba5b27ad021c196e5a94da1122c32c629b6c8cc4c60fb22b17d7e524b08bcc7fe5c238f5c836f25c9746252d8a60fd64d15e28fb2edd5b9167dd73789914c28ab58cbf4f4c3ac836f15aac9645a39072a237f214c28530cbcb3fbc99dacdf9e35c1cfb08864aef9ae83c58be2ffd8a9f0944131db9492cbe8e52d4c3ee679ef77f5a32d8be9e06e835f3ee1e63279245e83ec8be571ecfdb2f62c2ef2259a7f6b592da55b6a99f5f75bb112cfba0cab83c579a6f03df58b14cc4872fc567f4a94a5c2618c28104d6ac9fb15a5f96d4a46522989a464721cbf96f6d71e33c065a3c8c2652d6d723a95badf1344f2d8c4fe7f9ecdf30e415e72c8b4792c5cfb0705767b0d9117a2ed03a94b6a99feaf48ef6b9bf294c98708c191e531365a3cfe299be7b17a474f9284bae1224b1565c324674967b76897ff1f6c71e1b899962bb02af4d6c391e221916c540e5b591f)
(pk 9 38 0x1862fe170effa4ed52784f5f9a3f54cfe6fa7ca51fb74df49cf6c29e7189067db98e4f6645b7667f90c9b6c23faf8a6dd9298c343ed61f4aa458745ced08b74df2d9e29a54fe1392cb54a7f83338adae4192594839baf53ee177ce81e684cdea5088941acf20f5c7edd3f8af6232e32fc3ecd6ef99e5a30fd07d6a98ff9cdae5d9a5b15c2295069fd536194ab4ded7aa3e8274643887348b4199cbf4f9bd2a7f36257079ec6276af89ae6a43ecb33ad478a66d634a9fd3d6b84d3e6f234f35c85be7d0826c59e7f0f5ff2fc4a8f4f5aec66f4f84d3fc8bf278e78c7c39cdddc55905d96c6b49613a38347fdb36a549eeb07c4cf65211e684f5c2ff937cfc222e8c9acf622dcc262eb7c7f83f08be13024241d18e639a6ed734e83fc4dfb21ddfbc94b55647f14fd54cb5649f9ef32304f5880b8d2aa99da0f2ff9646be23193e9f44cb564943ecb472e9f6c86e42f2522b1f837740f54cfbabd098940ec65c4b9279624a4fad6e4f70e9b98c4b375cba5235fea551c61d8b41adc8564574a83cb64f9f2ac96b48c1a8f85)))))))
(br 185
(br 66
(br 127
(br 160
(pk 8 34 0x1f294f9cdacb5ae256ef9f54bcf30a2b93ccae3a7a5d0791e05a3e4cd724e3f7621e822ec283f3d127842721ca8870ff856f9ac349524f1e534b309c797dd25495069274392be63d08956ab05b629836f3fecaf48b5f1161089f0956e398e8e2eb6c569247b745302e54432484ee3bf88b33b0b8e3f94db649792f863beb276da948e675b9bef32f9e089ae2af9e857d7093cba0f2491edf5b91c13eef7e0ff216ee4e459256e8383c9e67b297cba4733cd1fcb7f2c2045f2aedb2394a3c271fefd83efe2b984ab9fc09ae545f4f23c3dbbb1)
(br 159
(pk 9 32 0x7dfbf41cab167f4373398668ad537d57f826852faff4ddf554f045f031351d1a4edb3e8161edd0997c8d74faed2ddfc962712cfba39c7136e918ad7f9bbdfb6d270184e95d885d4594c6c4fe8d9431f6295424b9311c47957d019fc1a29812554ad89fdacc737b0f90e86c76b0e56085e76850f0c9c53499f58ee34faca927a0545994c3e476bcb39b73d00aeb74fabf8970a551fd1c393592ec4950f27ac100ee1cba6711a2c067f3bf1f1ff77ee93626b8928fe96d266711d28263e22f741f6f4a83efe17a04532794a1a63ea89625f26397c84373dc1efabf6470f91b582cfedf27c130ddf526a863fde7848c9fd50898e9b9cc469e363851cdb01b7c2dffb5dfcc2ed24eb7237d3f9dfa3985bc7fd88264f031dac2df966da694c6187f55e48b42be91cce6dec5f53f969db4a128aa9f37bea29b57589e5beb0dcf)
(br 158
(pk 7 27 0x169b1631f1c83d5ecb230942dbb31fd362e6c34a9be8e6c46e39a54dfc20df5985ab1beda41b0a4e950197dbb22df45443f53eeb8276ba910f90d7471f7d4fb96cd59b4370783eba6bd149b767d519bec329794f14c7d92a63808a1fd7192f086ef215369f529805bed623a307e9)
(br 114
(pk 7 21 0x47b6c395c731a1349a14ab52b5b0a4e5a5b068a62ae0334852722cdc701c3ef0adf184e407b637c9543143461bf6e16fa3480744dfb702c83850cada0e09ca69a420ab6e05d14f36d1e09b65be0aa6136b7ce6b6fbf8460cfe9bbe740549d53452318c074d4de7cb75adb37d4a5ba0e4642d76da6e9a93c32c1b9e951fc54836d)
(br 161
(pk 7 26 0x61fdcb2799d4a395b907aa9ebcc96c720c4d79c03138fbaeec441e115c8cabb8e03dd10c51839520dfc4f938b7c85eb7c1a29b767907a6a94cebce29835bb4aa4f0a4f85ca9eedcb6bb588c6e5f934ad48886efd0a6fbc857446f37d840cd8b3945fc6fa94a6450dcf)
(pk 9 32 0x3e691b8b6a1a6f85e69e956496199c0f9bf84cede37e9506305bf14a5d522b4fd295cc1f4f34cf9df916834700d8e5287dfc1b9af82853fd118e6fa318e93a29bc0fe9e3806df796a9cc837f1fd18f74f04f5e5837634dcf74f907608f7d56d8d0e911f7179070336d3eca0fd2e13392d3de7349ac10f9bd2adb18f3e5b344a1288a55ba8e192d805f4249cb6c0706dd2fa95c7c60e67fe3931073e374e4bb8db68a192f447a39544d96419072d1d825720c16a4b76ac25e4f13edce4e68a3711cfabe1f1511db6ce11e0d9e563924f52b0cb68c9be471c47b67dfd80e59346ef2615f3799f8624a581118aea9395341eda6a93db633f1c4ffa1049796c8f2db547c5ba507edc31e0c3c027dcaa7d25357bf3bff279dd268a8f39a8c0f3edb7482f51e3e0fcb237fcda17bcbf9e455d7daa2d7fd7d886d35df747118a886dd01bc816bf22c8f05f9e1f079b748d7d8bf9361417b7f5804db2df5e7868392d77e55a6b04c7077d5e90e7dd3e856a9ee8a71e4f4ad253))))))
(br 139
(pk 8 32 0x3dbc2da3929704dbe1ccf2127b799e432480885fc55ccfd4830f3090c50a5fae794cba6b6f86e1524e67e13f0dfc28e0db068b84c41a0aa43646293b742ac711c8a03847f2cc2591b8c4577330b53eeb82b3694a7c552d4b8330e36b186ca120e293cce2514daeed03ef3c7efb97d8c9e72ae6391f6490e73419aa7a9da938c48ffdb752df40708d59e7f2147b496fac37f0d96b96d293fc84ddad8c5786299fae459a98ed20276984e98549aede7f2ea0c8f0f30a39167c9e4b23b99241a67f30c15a8a1b9940183c2d739a7ce85263e6f201293f0fd087ff3862f2ce850c75a9e6b4706906c23f453dcfb80ae81290eb5ae7309916d6527407e984c7210aa4e4914c8cbe6a21f2477ce857d1f8bb7b6ccd)
(br 135
(br 112
(pk 9 27 0x1f57d895ae477b457290dc8c27f4d45b2731cce3545ac97d0ac61f0f9f6c9e1fc601ad1fe2dc10e6dcab16a159c8c3fd8b5beb0b45bedc229b2987540b30cb09c8d266387c9e371273adb2aed462f09575bb3ce21a0d1f3cff97fe5e63eb55d1266bcbc66b2fe788be1cc70aa99f6611b9b655d0a83ad1ed5a244fa31fd61c9425023a0078f3cfafb52caecd60ae14b466123808e841591fe0f328bff48c536b0de7cface006fbe1f2264fd62d765c1b8fb9e4fba5c6f8465490e5ab25d1f7f9560bdb40b2309e081646d40bf0cc59160e64fb23079564f96a52ff673f7126d6bd232fc7df5a9141c968713c8de5254a11e7a5cbed9b69716e2cbf40eba377c55af5e4270982c4a5f8100c938bfe70bb8c2ab2f69f61b8bbfba07456b1f19c835a7b75b5c741e4607cf9878483a56398c1f1333f598e932f9a962bce55d7fa96dc8371d9e5d617949ccea5f3d894a0142a0fc92f612e98d20d258b3dc55cf6c1975dffd116fa00eff679f63270a6961f392913db82c731)
(br 118
(pk 8 22 0xc65cab3656f1b621f6b72c562fea966ddff0b71928372c444c7ac6fa39416b428663f091e5be66b350b14c6a105c716818ac321ffbb41c5be34ac781615d606719965cb735312de94974b23f18656c7cf235192d362315285e67965be314f0c769e762ffbda971be3c74265f79bea854f1ab62356c7199c8e9521c9261cf3b5f51dd723db1461884f965f5b807d88cf6af6eb98e0c564b85798b4544f1bacb5b54539f)
(pk 9 32 0x3edbef932c32af455929baba179051ae3453391d6a0d64536193c6a6737d65075ba54cf33c946788d058c930204b3385ff41b3cc3cb33e3d1568fa7c2ad6bea972361a7d658e940ffd3b5ba0b454f91a0d1e2b14c3c0fb5d701f3567a3fc96d3e8a3a47635a0ff33e956efd4a8327919bccef3619be0f1316a5d06be612d6d1ae2afb52d8650c95296badd1e97c6635583e4a6b87add2aaf458f97c913df2494accb7fdc482c39ff2f47d06c333bd5cb617acad0efedd855ea0e952b32863e262d1516f98725ad71b82a3246359f1692baec6832333af8b694d76d45d88df05b6fe14b2499cf715e786efa9579a94d462132fc8d869f27883c21ed7850727eb9e97351d1899dae1b79f852edd2d248e4ce15d88f76b8dc6a6ff25230e5b2d41a3cdeca41bf8c3956c3e66c4aba535c2a6d47db9ed471daf342878a635366111ae330e8a252868f1f214be7f23338a60fb56feb)))
(br 159
(br 117
(pk 8 21 0x53117b676cb27957fa0d14314f593e7e33e7c6e631ff3cb7e42d4598f58adfb54e4c7f42499f5f77993c7e5d11dda63ec445ca83c7d9f521fc5ee30b12feac9484ed8bca4c531f90bcc1a638977416613a38a6fa9f759741a63b74df13117bb0d513c629834133f54ced07ac96c2453e046c777c0bcf49c627f30a54fe50e7dba63dd8245685307994bac592854cffa7d294a84c255aaf40cdb961f95d99edf73)
(pk 9 33 0x18e7dd27e472fd80cb622d0b653d3389ac1d7fa6f35fd4d54d960f31b5e6e4d1b9be1acd7670a4c53f224f865a6eb4fa868d79a8e5d16a7934c61feb85499be4f23a91348e673798594df14dc759290793d374f41baf327f3193d073f9bcba6f844328c8526b547e839975b054a0d2e8a5683c8e9661c22195589b8d6452f39e3127a54f2df6ec7e7f733e92c8e63aa6b2d65267818a6319a951fa4dbb22cfe193a26f9634f8135a6b54926706974a4ab4a9cc8efd809fc9fe66b2ddcd822afae237dcd6270dc322791a90bff66987e6f21335f546b9a4d7309cb5e5e78c7309bcb8e96c3379684e4f7f0688ec71f9357f9351935573ced9abf4b3c381606236bbf88ede4d0d17e5a5b0c86e9b8356eb21ea7ca66437bee9f9e6b35d993318b7da799f03b1))
(br 121
(pk 6 30 0x75abe9c90dc5f2a88e7231018a6d54dcd718a0e3901becd33a0c325b17d86949e5583cbb2c83dd87553679da9b83ca5199e3ff2b27f305be1f01)
(pk 9 29 0x18cb42d96a5239be52b714f911f0855c58c7956a8380dba6c4d5dfbcb542ddacb9a525f8c407f40f0186852d59e6c56e2b94a3a55fc953fa7cde390197e4f357d3b4628b374fb99d2afa9be3901a7a2b2fdf46fbebea9315b1e79bde61273fc29e99cbf158e52a6f6392d1c920d851f614a52a769fc11f6335f4ab9da99294a9fda9bdbb37e6e16844de357fe7c829b1f330b1c370ded5c93629e26b554f0c5ac3cb18569245310c1683bea6e327d2b9b10d258980c5afe52459d1e59e311ff8758f3420f018e4fd8a726c5cb8f797d0d8e0b229f2dbea6acdab60c20e68a6746e3eb263f0d24f548c3a421d6c453d5d6499413a1626e7da0f34843d10d68b67c325b0efd4dea53621a1f96d52a8848c54461f15c4c8f1fbc2f2faea83ea621d70359e29b75e48b7d406fa3f1ab84065b619bcb4627683e5af82ff9aa63de3c9043e79a0cf74ab3d0ad2da7c1e4a0e952dadd88bc9ada4d934f4260b237d53ccf49a7d4ad73783c3e3aa479210fa82037d13e0d6eec4b6ee3dbf1407f764a4148b1d154bed60b67a6e9f0cd9))))))
(br 80
(br 127
(pk 9 26 0x1c185d6fa3d2c97c28315c2a4e05e734997c7384cf348e4601a55da52238852c9edd80e0c929761addc3bccc7338a60d2ffec4fa12d4ba4efe3cb7c6f9747cf27df0a0d3476cfb16047fe54ba1f7ec959f3fa29cc6d9a54d7c9a9604fc5228323012af84ed1c8a61723f7534df01835ac3c4d6b9741afc033f9ee1749cbf2499c1a6f80bc92e0f37e15bcd633addbe9a23215f7290963cbe28764ad0f86ed642e931d340c0196de1f787a9c85e592ce7eee784c29ab112d82de2b4d4921ea7e1627e739f259bf3d14cd61a3581b6de6832adfc8f9e3740f839f07c9fd55926d4df085ed26115da58e4a85932a586ed4a9482c265d01a7c37619b50617e325406c30dc8e67b7309858fe4e1c3f6aa4f841f674fe781e835f084de4b5f83d735c3e020f9701f1e1a17e8e0d1586e6d5bbf9ab145d4641a5cfe1fc7834da9f30c5691087eb1dab74198d49198d1c47d633b0e7edae5f33b6d0687a83746d2c3291fe120c2f30eab5bcc5184ba0ffdd06b259e00a1fbdc8e492c4acde62ee30dced9f9bb1)
(br 139
(pk 8 36 0x78ed63ac91cf65d14de4b44a9521c7f84cba7db76468f33a6e9f29455b85e989d2fb74ed34f903d6d0a254e8950a6fb7537793b4b69f18b50da42fa499d8318975ac2aff9ecdf35b273c2793cb9812c9a975241a1cdaed65d834798408342e49f323cfc7d3870072dfb3533e1356db0ba4d68a64675e5bb159f5741b80d06936ecbadb7954c2e298adda850533a2d87b97ab45b6a2b0be0c5bf441fdd2f227c7a14c4965d8621f6b6dda2b4968b6caeb580cc742a49c39dafa046af27e7d1d0ebefede48e2985c923ff9c2959019885ef21b341f66d2da6e85036b1bf64e6419f73a5885e4bfa8fc29f278373c7b7f)
(br 135
(br 112
(pk 8 27 0x1fb355ea81df3b5ceb0d1e391598edd91a15e60c5b2ec5acb5e118b7ec6bb8310e58548dae52b21caf84c7dfc97ec61dd60aab5a821ad35023571ff403f3358f8ce059ae395bcb4fb1819068c610355cc5c9c971e4bdb187840730ac492f229e78ab98c3e268a70efb0620d68aa4c3e9fb81969f5b842dc2ce67ed98c1ec597e83a073ea7949b5911769f8f20c8a9ec8974a532f69d2ca302fc20df0cc6ce3a9f36eb1f65802b96bd0fb3dd98c82936b31bfb9b6166efa33f72724ed78b25b3e071f65b3edc09cbf2d7620125afa5c8c750a6a036c44314c29ac4979ee79939c7c596e5d148983d148fe883fac13900beb39fb014b9c75eb266ae8549d79c832180c5a021fc5e131)
(pk 9 29 0x8add1ed9f848e5f30b3be9b411993f974bf1880948043c7b9f03ec8d5836a18b6397dba6ab50693a15e4ba7f7d189b4830f3da8e2d9f961d07a78fb9e6a314aeb83acfc27b49c62768a6dd0d70b5d9fe4d6fe5df30c485cf01599733cc76afa3933c4c7b6d792d90e7f06e051e1650c220c95d2e1a84f5e581eab57a46251e432559f66a1b87ac74a8cf6e7b9856de64bc3066c8c77b18975aa9f5a6bc514154cd7f6e130c51b65c82956466b87a7f5ec46f6b2e96c1e6d3da0e686dd99ec733c6416465f8e8070bcd71e768f2b70ca4568ad76f914d6de31d3c5b9637ad619629935b3a55f4da17a7a6bdba5c8e5d59c66796298ac3705a4db601c1b1a283c5da077fcb652fa19c44320b4507bdaf30b5ab796c56d723e1096c8d67a33ae92a2dc36e50454939b3dd86efa39da29b513055636a6ac2a29a2be88e828d5dbac795a3efeb184c065c6a83504d994a2b1854325b49c53596ec262d97311f))
(br 175
(pk 6 24 0x1be6d3dc95bab5064b63b54bf6b2917e52dd351fbea55c3d048e7b66e12bddca0c959aa1f63cf867d8f5cb29e0c66aacba8f)
(br 169
(pk 6 16 0xa0f97d238e82c62c260f8ddaa3f27ea6670ff6c63b19f71c623fc71af320dfbc21ff9e40eddf419f75ff8b0c486091b714ce9321f7f0f418ad6fcb)
(br 159
(pk 8 26 0x31968b77f6aeb3d91d2d370b586e12280a95790444d2c1e27a3e734725ae99ea4736b0584d2a9b94b7fe8fe530cefe474b93134e66ffd2392796a9a54febedd927f3134c7099ec22295a4fe123b9812c9fd0804627e25b3fe87c7e4293399fcab08aa69f07a55e69e41d2d1806357eb58fe69f716bfcfe04f5c3e20893b62b07c6e5d2a764fa132f8a8b42bba6b9aef61e2fa5aff62c7e7f54db69579a78d73e8cd7266b4f5c3b5dc707a643e2b2e86806c591b1c07621540553230860799daf8526639bc7e31967f0c9d)
(pk 9 34 0x20c05f0785e61b9d54dbb2d4140e6c719f61d9f294a9f5be2f85932fe2ec2a4b137959096b472b219249ede53d290aa82c706fa7f2f9887c6116b0a7f62a99b11f969e99dba391589f2720cc416154a9beb26c5fd097ed63f106844a55a7a5f7d96154982c265dd8948ac5311e5fbdf917db4ce0fdf0f62399625796442a9300eff9746c56fd098be3a21a91767c96173401897fb974fdac406fb06255052ab7089734437937b0dba299b52a8f2fc260b2af54f30b78e76956f65d338ac06f2299b4168f6abf85afef25f0d0f6bec2d51590a3d18ba296bbda7a0d6ae30a568f91e3adf374533385bb13a15154165f0ec99ecdfd60c4fe7de0f763c92796d8c7b584cbe7f14456ecba6b8aff462743146993b52add37de42baf9fc3e3f7301)))))))
(br 127
(br 160
(pk 8 30 0x22d3770e3aed0147fa7acbc1df7d49e7f6c4aa43827152d37c97a99afba05929b1968a6ba252fda822b88724e208943fcaa297ea22f0adc3f2c0d21d573f64b93b7c3fd49b10ba4e7dc979bedb27d0a0f9e21e54b74052ad070f83be43a4dfc3fc6fa94abb598e8586523343e08d042bcdc8294b1bcad1be52c5504ab24f853e2d0f15927371be5533f18df520786953962ecda31e21cc5ec4df3c9154d8e1b08df0af87f654e598b9730d9ced3f812684b1e21b5ce4bb34f5531bfac1e2976e54efccf8f10d53fa9ae5d9df9591f86478a6dd79a086fc7d125df55d3eaa29a927d52a2af2ece54c0893e17924cb85)
(br 158
(pk 6 19 0xff797d432178061b8865b7d373f9cc8dacc64280a4a37db46f8a94853f5529a5694cc21e7d21d71753cd8cd)
(br 162
(pk 8 25 0x25b5c3e0f2e54f128ae11214bdb92eb4374f9b5ad268f01610272e8f36c1e4561fb2c964bf3260f3b698f744b9a4d0f30c4ca4da9518e5533bc813e8d0df70dd32c64f31c5524b75e5c7a09e5fcc2619a2bc19f4831b8a92d1e90574f2dd2ff4ce46029f6b6136a3d2701415a5009868c342e9ae7d1b48ae425a97012798620a5caa1bf715de680a8ac14ddff31a618bcc34f4984946e66130dbad30d14e6ffa7f5cd30b79062dda1bee55d15b65bc0540e40e37069072a67f1c7df58549e3e4bd7d5)
(br 159
(pk 8 23 0x616b39919aea637d69f5458adff49c25795d1b69f34f25a55b6d348b6b7fc7c9b8c96f2c33e37d9efe058127d8c854d963fcded60b54c271b775264679027d5fc531bbec384893e8d865caf684432936305a2c62f084891a7cdf00e95638961be1116db1f31d34ab83e267f7b4533dbac4d968f3f48cf33feb7c73d69fa51e52c8d4b85fb4a9be5bbfb8e9e9aed663466b136195637e94c31b9bccbc8b1f1bfba4b230fae83f3d13c3f2bf4464b6ebfe6343d0985efbb1c84fb0742bd5aff0414784abb2f2783cfae4907dbdb66399c96df1ee27793f8a60dcfd5)
(pk 8 29 0x2545bf507a2b5dad2737c530a6fe045353dae1f52b083e5a851176e468af23045f343d6bd227bec0516e9e6f9b8ce5bbee43b6dad3d49cfae19cc3e8a63a7de642d294c3ec2a82937df54c25114cca4eb5e6798a1a9a52dec90fb585360b9b7c4fcd456b9823e2993ee61e9fde652cf46fb398e4f5ca6fad79bfe7b97284457661d8d370991914df54dff4dd4a4384ff8c9567d58e7c5ac3b72947c112d4f398dfd71193f6e1ce12da4e9ba96688d3584b48f217fd5979e295fdb46fb0cab7fd8c2f1bf6e031bede45a880a7cc70fb4a6a546f855cb0325fd10d040b2b0ad1b7403066ae6bd100b9bf69536e1278ae5d078dc42939493cbf7edba95010d3550a7f15)))))
(br 139
(pk 8 26 0x14a6b2963fab046ee963835071fd3c8e733eaba2ef90b437cf4b3b40dd2d3736db9d2301f150b5914e6961bb5c1e7e6336c291ef21b8112f5c95f2d709f533d32423a01b69ccba93e13eb51a98926fe2d3f248a60db22392c048ab46ae458860281f4918b80ded4791b167354c2693256b10eda7d4a6745bae01a1158bbe685793f68f3f3ea1a1d05a7c83d2d41c9d399dac652f20b15c4a2b14c920d2320fe908fc836a27eba3dad0a6241906748c564181beb4a16ccd)
(br 135
(br 112
(pk 8 27 0x67fab5865972a0709bcc8b3a46d64b1c8a64584c0c560b2fa158c270f84b4517e2c34303527245aec6867564853d72ac037d4bcd7b73ea7d6584e9e7d5276a35f08f964ac968f3c3ef9fe41e4ad22d039d5d05b2f1685737e02d654cb4050ae6fcabb5abbe3a2d4fb1b164a2dfebdae6fdae55a4edb3394f90aa152f882296b1220a9fe7d5f51cb8d0d3281c3ec21567d8d0a5fbcc782ea79b43e1db76bb6cb94265be340f2ca45b3eb2972a60265ed5b68f0b16a7c161f41b6d67165b9693c961e81c94f28f8a63048cb5f84f0591c2488728e35412ad6e81ded12b0d7d18d0cd4d769f71cab59252b72860fd7b10fde292d877b53eb5ac16024b4f9c93ea193e038b6b874956450f19063e4b42b59258df4ab8ecb92e4ba7a331)
(pk 9 30 0xc715ec83638f7f520cb4bb0a0267afc6b83c59f56a23b214d0a1e07db9ad1d2e2d238b7cf06e5d7ec8e686db97356ebe99e272c7eccec7f231d7e4b79637686276bc8aecf6b616ef9d6cb18f324708894d0c16df00adc3c476d2dd481697148c31f3d0b1e0a9b507acb70bd326707918948e6d3d920864261551faca4e96e6d3f68ece12ccb7b4be9541972b229ebfe0b08aca7c93791bb1c2a52136a9b463bdb592de6d67bd72335c1f14967d6bf5229bf184afd5a1879c5bd652471b52f5c1bcc99cd76bf235fd792262ec92c3cc16bb70df6e0f0e67cb13396c5bd6f2c7355ed4b4784b71ee29f5d6b200d3faa8c8e05a58948d143d57b10d0d1d2720d68adb6d718b96f32e93e652a71ddaa096c1e07bc99cfe1341b5d2aa99be939da63b509407bb4d569896e5a4f07ffc5594c5a133521d537950453078adae3709f8cc3d90df18916d58527379f7286559686e254beb016d464c5c519e4a961145151f))
(br 175
(pk 7 27 0x52cf3db872ff5456a99074b5be2cb75384319b98b5bc19876498508a53f5cab3559c4f0f2e9bc96df19e6ffd41cb6026a423f2d7244e49bcbaa9a551c21d708d90dbafac45a5a30ad3ed6176a924df239bcbbe68f)
(br 159
(pk 9 28 0x20b58af0b6d649daa9a54fa2618cdf5cde5b4997445975c77d4b1fee659026139894de03e67f0fb2f0a383eadc276cb2d8ff091066c82cc58ff188a67f599f06e472da0e933eeaeb3191ced4055beb81696768ff41c621949d4d2a058552d015bacbdfb0c5fcfcc58fc092c7e7f31de4ba1b9566f39a944c7c933b5536d844be5b1f9fd2ad7799b416d602df134735ba685f95216cb67bcd2695368441655a6e2fa94f26b1a330a135ca9afb54c69f08255fd0ddacc23239bfb0c73638343ffa9bc7d476131c1a191fbcb58f84aba1cf3ec919ae4aafa789f5f30cb6d94a5569ae1f2107d3d6456db1f98fba279af3d536d92dccc725ee9184c542fd4cf2161162c4a7dc1f130261398ae43b5816a64f621ce69748e6f8c52af3618fc5322d07590dc9e93010989ea4fe110c9d)
(pk 8 35 0x20c8cdacf3fa0e15f553e29af85de31f8e9bf140e7766c29ba7e0cf93fb9d018c5ba6c5fc1e9333886b4531efc8fc8b04ff3b13f8a6be3877b7d47f8c3a1a3ccd8adcd4f4ce1d5d737e9b886cbcfe4d559bc322b97e9f3627e43aa7d6f8219be45ada992754de67f213b43527ac2845f43a380c30b547fa2d8a61feefa9b641afea88e63dbec45adf3626107b167684da909167e37cc40329eb8081bcd472c0b5748b678074f58b018344331cce7bd52396c276add53290d5838a572793e8e7ecfc624b6f80b986fb169396299569bb1aa6836a8c3cd292bbe1046ae3f4aa073f9be257c925aacbf505aa522b54cff41c16471e0dcd7f6be491a0e9f54cdf2394eb047fa0f03ddaff86475d8e487018c659be0d2acde5b2e98e736b011058f1f59))))))))
(br 80
(br 192
(br 102
(br 135
(br 118
(pk 8 29 0x2b35396abd08848722fab3a097e0996250cf5859fdab3461f797d52ccd5b92cacf5c838f1acce1476bdc332f80adf3c76848b4b954ed796c10aa5c26ddb75e43246ce11a8cd5b92f3c2a4d7dd2ad56b8d79f0a74d8843ad47b6e590b4104a16a667d7a28d4d7c7dc64a0eecd6cf478acbedd9b309149d4143d5ee39366a0cb5bf2922153ee12f56e6c561971dbb47b6ff647b165733d0a59736042c8f6db168579a4e196bacb5b05bb7ecf70444929b14b5f90b071efb6d460c437ed6fcd5d7aa4e8f3ee08ec4ccd8ee94eb28c3392c092826cb62dd76866467dc3e2b6eb5c750a2d76cb8e3bee393b657f7)
(pk 9 29 0x3b215e4834b1bad09a4cf31d04dbe8f6787f58b4243e9ba5db8931f4b23d6aca0d3715bca857b8b42496b6da3e3553d633368ae283e0fcb990ec267c3b3ec50cd5eb67362975f23de61e1ee167be371da7cb425120c772c19ed4f812860597f04028c3e47a7dff0997e81c8f5ca6d61a145a2573cb0435b14d6152d4fa3cbf36f9cd02a85e7b752afa8315b760dce8c4cfc10f8232e194b4feb874d6b64df5db6243886316ea584c836bff8b5f637b3ec906be4b8a4d3302ac5b5a58ff71cabb0c1612a9b6c4af7f3d0a8a336f8dad66fd716c9b0685016b8ccdf47b3dbbe62ce0bb47da7cab2da6e7687d1003b15b7959e854f87da5e0b3d0a3dd7e1547cd30448b7d5cfdbfe5f2fcacc2a12dda551e85b726eb258ae83b7646f7d1ef2b79ea60b692d9e83339a2b2689843cf41a5a0e957fdbb16c28b71e7fc76c333269efaa60890aa129a333dde341ba7d7e16ec419cdcf4a9bc236e51f57362cf18eb7dc3b0dc25ad0a154b6719c2a1b82d2dbb2598a549706d54d1f19e3ec34f8550a6d4acb8b6ff97e6d4dd86b73dd2ad56f862468f8a1696dff6198b629b8b7fb4aa7c3ccf09a585514da8307b5bb4f3dda7))
(br 140
(pk 8 26 0x4dd62fad094772d7dc09bc8717f2e939dbcaf36bf91dd483bafdc398e3fcec48379f1dcbf6f8438a27ddcea3c4d331f03b5b7fec936633090a90e8f49de5a712ff6548419ad2953844f74d7d4539b21d1787316564645f329dbcc5aca6bdf4a8e817fc3ed6a9c267c2ba4c2671e823ed7831687c434e851dd8e93a5daf2ca70bd4616c66fc83015a97372eb1dc57a74a9d883a354c16254a8ae33213dcbf8a41becb338c580d38f83b77b2d71568a1f4b6b899e5272824616ec945a73ba5c1f966f7dc156725ebc99866e5d6d71be2a58499d7c46a4506133b95710d152abd45a5ffdbc9fb12f57e7b1)
(br 120
(pk 8 35 0x429e5857dd26251cbf681c229715c566d010de9d6e0b4c94a89cd65ae6d998662a35d6ffba15657c03bb452316a5dac048c2a8516cffad21de61f2915dbb2f97e2d97064cc7dc49cc21b3c870f9ce9ced29e3c4a460267837d7291985fee3ba3c07f60ab1fc83ee15f364ca92ce843429dc16466d0bf859721c7fa5a3c0774966e55a334b8ea3c333b8ffd0b43e0bfa3342b58e4851bf53a55e642f7)
(pk 9 29 0xecbb3dcfb51479f4486dd61233c559d2ab2404b61b844775a67a1198f204b66d1dd6b571bcc447271ddae5bf4d72d8858e1267e1cd77b8c709232b16a933c24da67b7b5a6d1b20c9372df9539cce134e969f20ceea2f316c516a2b5d27dca1cc4b8b49f3c045b0a49e3c775126ebeb25beb729981999f47fe4391d2202854ad920daba290ec5b6c044a46d6d77bfb948f10b444a0b4b98fc3e7aff79bf69511fb958b3126bb4ecc259c7241999d802ee219ab8e4576edfb0c83d2ed6336b9c770e3918ba2dd98be1dc715d4121df77fc05fb0eee72e0cd7939192ddb5323d062da68762614256e549de6573ce54854641989e66641c50e59e2aa3c665a42850799e5907ae76cf8fa7671c242af7deac87086f7f3c9b0693e2cce424184aee43948565483133df0f0ecae1da6b57316431493d70aed72396013911ed92ccf62744bd92d3ca117e5aeea22b47a5a7d4fba1f))))
(br 118
(br 74
(pk 2 1 0xcec3)
(br 162
(pk 8 27 0x1646e74eaa605864215654a2be010d077062a7ee49db0c5bbc1eb57a510b2cee8944ff27ecb20824392b0c84e8ff0dfb6c9e8c5aa23200d9b9cb3ae232b80b9bd68553d15b6cacdba5b8323093bcb10f5b38c474e211f4b83a4764b3ac161f53a59988d0636612ffb182454325abe231333867e515c15232d97093e5f73cca8e8accce46b7591281008bf065e82d839a02472c3907eee9)
(pk 9 30 0x37848a6b2670c93dc396c3e992ac1e41b4c28e9cd258637ce76a8554f6c8925e8245e19db9ed8f049e5bece37c7416195b9cf041d13fb14c19eb1f3b067ac772e10567c60ad56d744d7ae960935c139e2cd25c70b867fb1adc76f4293bfe35fee3e09673f7db19e8f42ed9bcabf219cb86fd63aacd690634e7a4bf617add3d6ab6ccef2474e0643aeef29be4f6f214b00959a151e0ca14b695ac627d11561f6d82daa8f11a142b1807795c3b4e2d2ed70bc434e93bee3f75a93b48ac4beb332b31be76f2b553d07ecee8971e7314d262bb75bb025bc09097d861da31dc542b559fbc18271802df2ea2132ff8559c482ab74e04e797c574b6ef6c6fb4b1a5d454e469e15f987675da2ceb0d005da42fdc1a4f4297ed73ccbbcdaad23a55b741e83954d)))
(br 98
(br 112
(pk 8 21 0x750f3c04eea44c34ffdcfde77cb5e63cbfb8f89ebe2d313dcd899e5a74d8f987d3d548cf9c3b0cb243a6b98f1c9ef201daff71648bbdcb8dfd92e4f8084ec4763b8f96a93f62f304c593d070e9de787402af50b8e1ce9f66d4b7fcbe04e1d69c38f8749ef7fa3872d07ff7fa97799e6ffe0b585ef2ea862cf695febd437e0c7f7f27dc72d556614f92f8091b5a3cb417d50d33c7466a9a8b4b5c72a452d4e5ad6f37be7b80909530d85)
(pk 9 27 0x1dc66835a0beaa3df45224627f4b82c5ba4d573098f8e6038f7c61ba883f3e5979807176d3ae6b8bc4ba920f54da736b833a7172f8636f53e66aaac248cb2ee59315135e140d6b9d1aa379f07f4eb3b8f80290a6422a719e3e33676b8b65c62460b428e9561ba8b62c61ab5ba5e60fcff0e0f9adcd8c13d753a58539f9e8d7f351697d60a5ac9795c3a653e4f2af0ca2356cf33df4b360ad6ba3ccf333ab3f7e67b94efe199d0991b7c7dd61433a83189fc377b5ac3e24195a05bebb77f8d9904ae3499179ad9f4e53bf7b2408933fba92adb1538cecfd69705ed8fb4b2de067f73f9dc7c028a7592fdeb0be1ea3f752d6f6cf46c60ded29dcc3e5230e1bbf712d7c114704d5e31cc0fdeacf07f62176707ff65ca0ad39e5c13ee331b067a0b80e7dc5adf2cc37c97a7fdcfe953d77f58dad06f29af62da2e50c5aff73bb1a8a9dc73c85e24f383d43b2a3bb69fb0bec40bff70f51fbb7fe3431e1c18967821dcf3f76f3ccf5f33b))
(br 99
(pk 7 27 0xebece485e6cc2e7f631d8ac87cc419db3658377329339f719c48a607666deb25c39f75399ca4533dd2b0a4f258f80df5b5ce6e6c5324956956ef98b333eabe83c133d3df3fbeb68739ed9)
(br 82
(pk 9 28 0xa5b114c0466cf214b63378443206bca5b2781f4ed89d8a23b53143b0edbdb10c62ad3992e09c2eb82e241ba5b16dda3d488966201d9ee1e6a1497270c862d8a93699eab35bdc9a6ed6c526a49b10147868a5cc5326eb9d20d352e0d0923cc47c4e708bca311be78c4ed1d41b627d8a865143ee1d1e5b15a8a643b12095a16cefe34b14cd8b698217b1a3d4eacb5e567b8724b227ba3e6e906e0bbca6cc5347eb3f79a491663a7efc3b0564849cdbbaa087621f2a0ae14ccd7e991bd0a89f615d6cd764f0cdcc26c13f733c6d6aeb51f252252c131e291f3f749d9eb417c505f2a3a0f3ddbe25eb8c4922f41f7d96cab0e9ee450d7ee19b7c8ab40d465b0370c32c7acd70cf5d10352d825b630f956cf3b5169c1f37c48167d97e5b235147b042549af91057873988511a884db1216053a832903705bc496f8b367885dab24ec531e7df3dd45c73570bc2ee6da4ead9ec6d7794ed41ac94500ed8927dd6d7f)
(br 116
(pk 4 6 0x74efd069676253a787cdf)
(br 86
(pk 9 30 0x1a5ac04260d41b2246f2cd1de9d8c4cfb45a25ed429a1b7b8716619e6ad807774ab221e57d9aefac9a3432df6b0e3f733eaa652a76b7457637a7d38cf775ca35b785b189bb7869d83bd622322d6267a2dff99f2cd6d20d590926b19d85761611c30d5b3b04e4b2250cfb04a7842cd320a3ce49dfb53703b5b774b97ca19f7c388f4b19fdba39b9a1a69ff8a1e19ad6813093b519de9d3d08a911a9c57637fb4162cd2e4f08a6e9970e077756c17b5a4fe01497892dacb0de416e1d32111667696df06f8dccf4e5a4f1d0f4d58cf35bac89354937e9f718fe1a339356c8d067f6ea541b2e28cf9ac30c658373b6e91664521a7f4f42216d3b7aceb8fde9c29f284cd4c826c8b2df77454b03197fbad068458db4265be250a8eb5daa956b450584506c60d593b73)
(pk 8 34 0xf6827598719ddce87c12c1b27620b373437fc55a90c9af19ee973ed2c4999bfb542e02e1cb959109a64559d3b00e7da6e7b86623d88ea4e01d373ecd8cbb8e172da97fccf4b8e97c2611017333c263cd786960992fac7cd6734dc24643b157b1a2db4a932621a16e0cda76bfe7b8487e9c1ebb53b6a5474015ed3b126ebf7d6493dc12993b59c9b8c9654ea52e2cc3e96e1dbe594dd441f12a74f076ab5387c6f9b5c397daa2a967327c514a0d82c60d0fac8e8a67d94f869673d7))))))))
(br 162
(br 135
(br 112
(pk 8 27 0xa4474d4622aa655e895fb63c5924638ed852e1357ac605f3a0ef32d15c3b2cc5aced8e6d24db7dd277ed075ff1e011dd105e97249f75d30eb8021640fb63e47c530918ae18cb3f7179745bb65899f3241a95d6a0e7b09918b54b5cc70fb18ed67f64c9c5c18b2a9a65a9aba0eb757a137982cffd39843f55d324877ef582b44cfd723cd56e21959bf715c04f2bee43b0ad318b758f8af54cb9859e0201cf6970fb5c9446c65a6205f844a2a9756ea2a700e83a072fcab3db5e592e2f9)
(pk 9 33 0xf2b0519b31c8ff09adf092f15d2e0820474d4c31e33928aa47256642c7c84af6b396df3b6cc3ac86eb49dfc66db0d3944311fa7a952e9bc1646b70986fe425d61536ac826d4f6afc3f35012d9186e6d1120cba6d23ac8c3b5c61545b8f1c981cbf0ad391e35b73a764dcff8e9742ab4fe8323099bd642f57c46d45f1b9ffa73df870767b46e61cda7fea62ad91bf192f2cf0e63251d08822b59131a7baddec3b1da350aa882c7e31c255f9369edba37e32e9ee47f32548c4a1e31f9aca6544be7dbfea70ef096a903acfcd86e355b53b6d8cf6312ecb0f78e28114510f84b7ad2e023de32fbd5cba0ddf6c8b872394aca64d52cb75479ca97db6265aa8f96e81df2b8e894d7143fb52a9338d074bd70bb84de830999c5b4e47eb1fe33b5e329308d4a5ff116dbcd1c1e2d4b631c9abb71f7ae6b9891e6a81d8cec99616a94b1b5c1e576644ce025b29078d60dac0216131ca9dae81ebd1865cb80217646d974620ef937e105b95d9a0e2a99c056b583c76b2152535c51f))
(br 140
(pk 8 26 0x29cb64202c8b874c974372916c663e6a455a0897cfe9b96cb9acde1f352522a0c66f28452e7f24aa60d4a9bcd4db2c6124a58cd82fb4b51cc14a7379fc920d7952e2a330a291bb89277013f91d3296333a0681b6e17e303eb6c984b59c47a3ac8cd167a3099bf67f3dd270997c569a4962d2a8307c7de14596c60b06a7a19d3eb8f30d419ee9a492e91b19dd2e55bd8f6a3793f6593ae3b58cf07369c3c19b951bbb5cf31435949188261c5535610cfec9b5158ccc493bafc77450b1197e267bec2562d9b5ac8c1a2e953595c23c2134ba1358fe3c336b7f1accc7c40fed3665d5b8447246ec61a1fb5084ab953211ad9fc562b84c66483147f6d2da73b)
(br 160
(pk 8 25 0x22297fcf38503b3cc7a71d3bb74f631cccdab25394b61118b874ca0e2b01f2dd06d93f84c253b648705a5ca503b18155be46d4b8115c5636845dd2a3bee9e5ad410976c2e30f95bad05b199e5eb7480a3bbbe93a563c15408b42b9bc7a5d8e9c309fe3e89dc4cec16e11d99a070b8ac1af328bfb162ba558c27ae6bb1a5cd70b5f254c2f315c776ef844edae0832721fc8771e12af9fc770b6a6b83c04eeb7ea98e8345563961f736d6fded15c6aee02ce2d31f27f159ff1305c3c0a845de546cf74f20b4d20a81c5652ffc7822c6b7614ad398cdb5a953f9acb254a58f5c7cff9ec3b0ff53937e5b6b113683f842bbf83e3c26967fddc747debc5)
(pk 8 28 0xa226688563315c16d70dcec330680cb804163e67b5062ab0eeca37f169b5addc5a0d6393d0f0628c0403cd13d359931d2e7b8c71f57a391893d7bdb03b172db26a0f2c4bec89f69779bfe1f5d610042454106d910f8b6dfbe0b0bbfe0ba949d196c47b946dd12a89472249ad1c787641e3dff1319c8e546791894ab49cf68362cec8f41b1dd983c261ba120cae23f59983d9b5b951e81c048709855e744ecd6661bbf8cf2f4c5aa6ee953fb5033ccd17f4050910ee5481d0e9aaf49a261b8ae6a0bd73a044ce08b54d0fbc82dba5f3ef5e58da238abc9752dae460da7146684a122965f3519a89eed64623aacb45228e46d76e4f6c92f3b4991788fccb2bafe63abdc6377e6b166cc1a3b23d19567b098cc4a6f4a8a4b52cbea76b7f0fc5))))
(br 156
(br 112
(pk 9 34 0x12ff70760c7568ac8cab8ba0e81cbf0361483d25662f3f7bd45bac3f75a2ef7c39497a17cce6ca6a440fcee3c0bad832102c0802a41af570be479521783cda7df042d5d4b399252aec9799cabb5d376b7b86d8541a58fc2d4f17b716948f82ef2962b6b4bbb4795d23069ee1f7376414b4f939aea6eb28a7badfca7ec864b0ec3f6e55c05ed25e76b5894525b60a5b5dac2d3759453920c92dd8ad325070b9d59b473b725e390fa5a299dff59e385ca3f52e3a0c76ac4978666a3f5a697ba0710c1fd6230fdb8e40f3837ca072d9c915b4886396b3dd6e17c2e316e52ff9cd8dac3fe582f3736b267455e7059d22490fdf7593ab338e4a64bc74f710d5614f97fc03a5a0ce6d74e50e510d3be5667ba2b05cd9d58e4ed7b0766fb9d6ec567b7923830ed32ff87ce6331fe040fc18a9a6c8f29bf1fccb69709614ffbf64396c2cd37a92cfce3b3885c7219db84525d2484cbf3996c76b24f696ec8c2e231fc29fbde77ec3e769a887270ced50a7be7dd48b72909cc9ed72d7ec2a254bf2218047c9242c1d442e8b8b)
(pk 9 27 0x3ccd637ca5ae9c331f4b450df6927a5f99cd18e607c88be65b8f9760c0d6d1abd71fb830f07dee34a2c1e081a6fcf41fb48223fe4f736a89cc1eab0deb58ce64286a4e0f3dd06fb87f0b35597497a14536d8e4c17dcdf7edafe4f762d3d7b3ca9c56676d82c2e42733527a3c74df76837b7e9c5e9aa59b58d06b71f81af63a4f33b5cba2f067e4bec5a55bb2341c3769631ee0ca0f1c2ed75134bb42fb26b9fb3f1ffdcdeb252c0306d77dcbe4619b7fc8fb90cd46feb0ac87164791b5a8c288379d2856b21316d407ccfc8a9b4bab2394f23b41a2885f28310dcde91fbd8f7d7fbf669d67b36f910cf7f31aefba5a29b4a5cda9cce7ba880f510cd5c70b316db0141dcc6ba896e5b58ec668f058948d14ce3f3a16c290b53007cb5d14fc6b3736ff87da4d474f710dfbbd40fcfb42937fef87ce6c59575969f23b270a742d72336bee3f42b3cee41522b7166b283bf7072f991e3ef0be43ace7b9ce54c110f976e1))
(br 120
(pk 9 34 0xd560f99251e67511be9cb6395b84d65534b2d71d0a023ba142a938edaeff97d2c531dc96bf6a3ee26a26d452308dbc229b85e2b90ef7c7229eb45592ff9b57ea2c25a66590f9ccac5fc79fb6706dd65a55c8733add65533daf551337f2152e0233452329a70cc5afe920f9a816668a19d3ccf905d273a066bf42a3cffe43e2fc85a9648ad1ef63f6ee5f4b918cccee3a178712f4e5307c5c923bb60582aee2fdaa4e172124a0e3a85c5829334b265b548959b8ec5b6caba4e9e8e5ff2d96f4fef96ea7673cdbc5a9796f3d43bc383ba77dcfdec96f648d65a4bcb0a9b5eac7de9121fc80be6c09aa146ac10fc791f272323ce9e557c27b36d273c770f9b4673ef4897cc28c9283a3c7654f705661977987c266d21fc8f2677a8ee92368b9e78e83b765f478bf93885848771d074b6959539dd181f970295dd1ec354bf96e85d273ba551e8a3ab4fe0f1d9e508efac56b2ed)
(br 180
(pk 8 29 0x1f1a0c91b23a768f1ed3b33db877327d9af5d379e83fa49ebdc590d5d33dfbad25eb7732f93de521c223a853dc374dd1ed2d72d2ef0e596b6d07e29e7cc55d14b07e0ced1567699d1c2f0ec795fa2aadc7679da971d696b6b8e5bb2b33ddec4b97f91afcfb25e7bb877fd32631f331d0bf4706472787631e78f844775c0f92ad4b02bafccc333b1e2af4a88762876d6ed6f2f516c1deb54c3fe5cf6d8172ef32fc1b8fe1ea954c9affe526d70e9633dbd690a335d0fe28534b451acde6f2e63681066dfae4533cee0ceda7)
(pk 9 32 0x7b0a9a90e968f214cd146f76f93dc01c8f8a256ecf72d42886966ac59f9f70cc35c3866921282dc74b0f8358c92c591e792ce85c53063e126fc63a9c348710fc9e4eefb83cc28cbe4707e850e56723694536a4e5f924b77dc538f1f7971d23c7443693ee0f5b91cb0759d64432495629bb43f14e7f84bf4b919dd67742e4c9795fee1d8bf39529c29d9e3cfe0e70e429a821ee53a2fc7ce1d3274b16fb8e7e6dd832c9641f3392f611d0f527694bb747eb5e72a45bd4f317035b43f0f16d1199bcb25ec55a5c66e61d9cc72db0b8a6c66741bb435c5cd5d25c1b8e770a9a89497b646025f20db69b8949e721dd9068f84ce2b2fd2ea70fa4ec5b74021858e9baf3b5d38ec87013db9b068cf15363cd4ee7e35b24b8e4ccc585804553c90ab72b8e839f65f6b6b9cd148d1e6a5ff903ba739b5d2ea28a5f231d23caa7896f2835b948ac16d70fc37059da2a6e130eb6ef90530c9c83839075f03d748c957b4f64731c26d6a2024f1d845ae255ba4e3f2d9199ceb1850f08f8d7166eb1646f283a72fd2fa4f25301b2a2ffb))))))
(br 135
(br 118
(pk 9 28 0xbe16ff68f4624ed1d374aec62b014b90e0b49918cdae1f1ca8211635bf2d84883ced15808dc7704cf1d25048c3468f0169b1a4f8245bca3a2649ad07fc796c565519e922bae762cdf79492246956e91631124870a0e8cc4b540487159c94c827829a2a8253ebe5a63936ba8620c647d73c2c133e429590e058985c576e9af62950c65c0b0919af8165f0919addf545809a0c29d3b4540b2337c75b74453bb46633a2d6ef7de548ba1b3c46df3f72add0794c1f232792f65f52d9068731a8676a3da60df596f3e5a298aef9244804aa20ccc138515119d0568c743177e668f62cd7e4f2264bc29b1b7a09b1236ea4eb29f0dd534c9ee1e8ac8b378cc46623a85478a7444bf95bb7df71d9ad3ddf52496f9e30d68b614535b9d0c5e48267c4aa77fcc589b5d2e1894f351b74ed29d063123097fced2497d1630e1895ae661f26e27e9c1df1d418ad340ef8faa65519866fdff022d3550ab61267cd0e87adc2693b16471e611d3eac306314d316cf670097f62dd0adda4febe98c163c21217924ce6f7b48cdf5fcb)
(br 114
(pk 9 29 0x6fe145721c05262b14c1274ffcb8bf14334626891333d069514d148cfbc78d8d1026051f4e36c291fa61f2c879dcd8923c257c6ad2f02f28dbe7998323330e529b84d3e15689d16a9e5e68448c2e124dc870995d972a65457390b4e1e9bcda4f15a5c3e3396592cad4d15a145f1249bf9363c3a8b1b4b2b7129b926b5373cd661b6dd6413343ed54beb38e9a70e3338eda1f0f73ca7fbb18548371d7a8a61949d2ec61380299ce3bf98cc2256e091f37cb5acb79a1d30c1f1c2633ede7a54b22b71c5549808545309bdf07bf67dd2a2e7ee3d025d0f3d56479860c2ec61f4bce42ffd05796748bad6e8f058268cd7375153935b46d024be326999266db204c1a692d680b19b45ba719acc282e723879aa70787d2a126d29fe34570cd2f2987544da968b0a64f4b4516e2cacc36e1a25b1f7a76b2a696131263ca4664ba2242d8569adc6aeca6ed62987c54a76fe7fb46f33a7cc78412536b2311d907cadda34f3ca413974f90e1f199da7fd7)
(br 102
(pk 9 26 0x1b5efeb05a911d06e26937dcf62c8c12b6516b6f1b4b947bd12d97ff9bb349956fad70a21d9e4306d9b39cb72e9b8d312df0f79cf8cc6d32417b44aa29f5b96dba9b9be043209b52f350a126fd38df516b5921d699e02331f1165ce668562c9a190912d2cdf82dc82fb9e22ce90ab64d04e982d2ea74f9b5ae6f9f47de7ed25dda2a0ab62768cc3cd3079a66096d69b4134e9b918445a1ffb825599a6df33c1fc1fa21c4e6acf8b70cc38ac64fa1515f5aa5a6f919f6dfda34f047b99d6e129eb9e2b99e8b20c3cdf19a54e5ba15bb44384de676bfed8a5c67ae22cd5fcb35d4e25f5db1307ecd3570d66df16656626407c335c860fa6b5f8713723795ba41558f75ba7cb65580737c1bfd6a2a710c59bf613ed1814968b7436d9aba545762ccf836c5ee219be724b8ae0233dd2dc3c3ee2dc72361886b79a5b37c1e12bf3549df795ab2af9b33da60f6b7ecc1d8b7801482b2f707f5ded3576d989f4d5cd76fb6859b6c373574c8b4197ed88c4662b058070f98225ad64d36d35eba7c8c1e294dcc1ffbca0f00a37b460aa689ff4bcb9c49b42f0fcdfddf7)
(pk 8 26 0x67095a6f5cec652192d8440bd6b5a286e79a95ce299ee5bc329c1517b7c290acd9f1c79f9a3fd1e33f327864221ebe99d8b2d86d6f8902497854dbe609513effb9e782d570edfa66b1f05e9a4df6959ac90fbe983865b70eab1bda7ba39268dbad8f5c2b4d12fd88793586d7b267b62126f8e8cd866d07c665f42a891b0c37368e86203eb3ecf8661f0bd822b18a152dc3acebb18c3d8808c4dac88e93dad8cab0bc24963e70faa7997357ca3ee726ba8848aef041f67bdcb66db8d312a2fa3a0233ad591c8a6a737daec6ed))))
(br 140
(pk 9 30 0x5f8b5bdf51525ad8b73ea08a69ec5358dc33c33623e21c66fa3c17d927927a67d6b4549b4c2f59733087d8ede42d8b874cbcdc70bb4de5865a4f0fac98eb739a7a021a1365fd4bf059fc3e6fb4c1a2b6ebc916d68f2a8e69aa406c52fda6be6c52c4cd602ae73e6f2121c49d18981be5d89413750ad175da30108834de1505884cd2a459fdba67966b55a7a2d63a3c5337e9c4fb1c2d4296663a5f279bed32fc48c77d6144fcd10eb41887fe4b5f82fe619b3987c849153cf2df16d4e566b7d6c9ade582969a5f01795c770eb22b0d1bfba4d730ac7b52f0cf855cfba07fa13b58029cc1a176ee5ec7a616eb7d2490e590d1265509fa9ad354853f54f10e042866fc260896b0f42ef32f9c82ab30f96306e9965ccc29a73b10367aee1992b2d4e45a141bae60bea2983406aad84cc5a3ec61d969ea6e4b6bd717c96b5ac4a4202a084c8d0a3add638c76f8ef320fa7877059f548ab04c23769a596e3e429a6d7973e6b05ea5562dfe94c3df0f982f0d9a259dd6c1f136b7b5e4968c536ea5441f0eb93c130d0b6cbd16c73eb7c15ff826fe06a1a797)
(br 125
(pk 9 35 0xdfb107adcdf17d64924398e6f32f42bbb6293aa62b15e9d64fe42313b421a74294a3149d0a50b9e15745fcde2bc18a7da5f120330b474c12a7c302e7f37916257d7663b955df84aece14560ba71dd56f696d2643b4e5829cbbe7247feefac97c744894a7c36c42995cb659529314bbf2bbe932fb0ea66705b4ee714cdc46850268b629ce97065f2d825b17729c371fd442d9f24b31cdff329e5c28aad2f65cc1160d41b6d26d3faacbb8f94e85510dc1a732fcbe52f34ceb9b114c28df9720f4c6fb2f77068eea7736b90a6c60c3c6fa5ced07887f31f1dc83d89d5a379befac50f2ec5ff1c916831d099da423106b3d73b6dd0f0df39f38345e25632ac927b9f5698ddc17b1a8d919eee50dff1161a994dc4315d4e29465589450f19fbd140e8396ca74b826ef6e9643908436ea249d70ffd40fad671459e2bfd4486255bca3a6c54a14cfe63b9b62cd)
(br 120
(pk 8 33 0xb785a23be7b5b6dcd90e73158ae5f16cbb7527f26dfd5fb3dd2a4bfacbcd6bf4525bebfe527776919458e42811a79e8b1e5167a3c4e133c5cc2db4ab75f5328f6b8f8dafe5b85b855b86e7be17fc7bb3b6c157682c43ae462d970bcfe6d0129784fe29e78ffff33c2ded392970a9ee6d14997e1fa214609ca986284a17854a5aec2edfa8b629cf1904a709cdba974ddaef27d454ac7bafc5b020859fedc7c6d31a19d6c5b635276f4b9dac2f573927bb5cd7c30dc6d299f5615a42a9d62dd0a46021bb0a9149cbf47a2fd059087d391e773faca29d)
(br 105
(pk 8 27 0xc67f297f18a3d582ab1b762db1fd9c129260b790e0b0686e2de14ce55a5db10dcde0dd61798219c2f20963946689b8405b170e0f06a642582b4212ad3e6f3f8c4b96144a1eb19b41661a29719d8e29b620dd3318f9b1234fb1953a2db3b506e61f75cf0a00a8314d3e1ea89b41e9b9cc1a9931db1d70662d15db98e5f129a179b4046d2d73699371833dbbba686e111f133442c12994d9f13e3fae5b9b4e617a14fe6f462e1cd68482f9a29a7c166d135682506a49b3e29e78b43c3341b62c72328b788b6c43429a6810a556d6170dcde6b12fe05e55897092602a42e7fd31ed9a99230c9fd3f2e3b88c6376267c2932c739d119cab0bd73a159f349ba66c4ee1619cbe09d)
(pk 8 31 0x2d3fa284d2e529f2861ba588435322ad848ac2a4ceff8ef3ea980a5c775a19cb0de69d6335b18ac15f20f61d33acc61968358cdb15fb97ea53d5b8517f52df82149141a97679dd2c2e368a4ce7e68a67a4f4949a53339fc9f55864ebc968ad8d32e66b63126323edd325fd38b47d5169da655b0a90799ce6224d3687a68e924c33ed6194dcc687a69b68c5327f0bc2adb945bd8cc8b58c56e7f34fea93b196dbbeb4339e9370c5bbbbc99f35065a6dc78166601613119f1f3e7d5242a8a8c3fb9b5329e8c5ac8d8c929ca558933dfe9dba34d6e9f9b2e5b96ec33e53b79fc37634b84afd499d2e149f4b865ad8e0fb9f353e7f08b5c29360ccfa706fe69e85dff25fea0d510796e6676a2b63ae1f)))))))))))),
(br 114
(br 164
(br 112
(pk 8 21 0x20e8a4f8fdde5b1d97d9e97a71f60edd8f824773f5d24c93e784c4335093d86c39c931e0ac171f773577e3a97b2831ef9d4e77361ce21aff71f6253a0d5329fe845887070b8532b71cf6837720eaf8a41e78e9dfa0e5cd44b85ec4cf8f4f0acda0e475169e154185e279434bb628a9f6457c570dabcd73d9d3c75376ed72178096c9225578ae9f2d12354bc799b53d37614f96b5d7217c7aa3c294fef7d03)
(br 127
(pk 8 24 0x1eb2f168ece259a729f597fce0f5d0df3b1a4f96d2611619483d9cef707b1ea505f398d9e8033884527f37560b3117a40db4174bc2cdbde1c713f7e67e26c553c6f36019b5f677c112ec157e97dde191f92f678ed8714c142e7d9b43fe1d97d28e6c0cfa504170727b892f00500e5ff85c38154a677e6ddec2cf0871e7e0914dc3fce504e88394dde3ac300ec3145f77aa601c7ec23add8b9a762ce33e3d1ec397620be97d5ed8bfee205a96f5269b8be01d2932a8e2ffb6634eed3c26177de04f767781478bb23c04bf41292ccdd8cfafd314458bf9e1f10c9217013edef9411209298165524f5e017def23c71248a7bb579767e6977cbe33fee383e974f2d737ae529deb4128f3896c979ee17a9539ddfb0b7a4a8adf)
(pk 8 27 0x24f485d95ee2b905caf6263e1cba388f8af5b39cd2a40fb6ef4d6d457ec5bb3509816eea9a6e698f078916b48a88f6912091754d39dde15055413bad4997d37391f748170a97748909bbd532986ba6645577b13a5782aaf5a130ba4dad3e578da297cee9b0d89de383056d2d34da5d1584b5be1d7b6ec48ad537ee43b4d4a5d38b18163e1e96c5f5a931b762ef20c53971ddec760d9d35049f4b5b141a945527a6c8be71c760b79b484c2ec6b9db135c3ae2d358e424d74814d6c1c253e3be3778084c7c121e6bb26eebcf6d73f20c17a562187c39458a609fa15cabbb4a7c036a3aef2fa5db149a3d1476d74f)))
(br 171
(br 135
(br 119
(pk 6 19 0x963ff8d8e19155dedc9be585e50ca4d4b306d895536d06bd527654ada59156fb6865cdce190f4c71ae3a21f)
(pk 9 31 0x1bb120f95d7975b141e32bc7a5665ceb945aa186419a504b926d05a82fa091ed12ff96c8f61caef9552bb62b4c77398fb3027195df7d8c3ae6bc158926cf1af92f29875cef698e7dabcab6c5c92642e58b9128352bea912f1abe295509d63e95abd6b7b1329608b872ad5e8fe06537daa98e1727ac6af4f252e0c9981d2614ffe1e624bb55725ed0b5bb3d94e28537ff5b63440f98f5eb92ea29ec56932656864afa526df495a6150e4acded67b567d96dc3a3c8cdf00e24c82f2987166136277a23d2dbb12c0a1cebd5e6712b04a3c948b00c5d266795e03a58e43d6b232d9be4d82e5322d8e1c85d7429825fdc3a4cab26c8b08c4dc9c4bb4a05e12ef156fb5cbdad66d35b89e5bd46b71debcc138c03d542e5d22e88567fd8c3d3977915f6bd4c345ac9b12fd2bf62ce0e60cd987a5d0c3975687a63956c25544826e752cb16848b92ca637ac67ba6569b4fb0796d4a3e31e4c1e8fb12c263eb03cc2d0cf6299efa312709059abb9b65f9e218a6614b952333853dd975067f38e7ffa794e49629a0e122b5538e47b1a22e712a50cbea6c1fb9b214c14d6ca373cb0aa061049783db14791b5))
(br 120
(pk 7 20 0x3e97d9dad86aab247893b82cb26aa442f63d9bd129b0959efd9dd26153fa5bda1745af17e64966410c9e377a81d3d590bd8652be42cbc4bc327d7b3fd54b7eda61f923ec2d4a1eeb8aa8ded94aa943d08abd1e6f33e984ad26d32c7)
(br 110
(pk 7 22 0x2d2100c6f96dd83d16892fe9b1ef28e791633c78944b80f62b3acfe29944a65f2cab30a6599752c3900a28e3f317494f3425163997f15914b5af3c2b59c2698488e28ae973f825b42c13b10029657fe829ad3b55024fe51032e9dfda25283f484562d47f9916394c8e85d177a0930d78ffbb4fbcd55079b32eaa62ba95bd2133a5dde4b8ca2a647c9b)
(br 105
(pk 9 34 0xb4aaf7f85f6b4a9cc905ebd20a2dc31af37eddfa257aba0beec0badde8247d4a2d6cc172f4aab9b28ae9bd52d6d5c5a7d87c27187baadc806b9083e520e10c419a8a6a4f2aa6b6aa96d88c71f01ef1fe6eedfa7a5b0921db1470caa96c047fb62a9f7956e49550fcf8c2acca2b964c1fb9c25b1cbab74c3d8a7552d80a587c329f0b0bfae5c1f6b5bd3c914c5c3fae20eba0f232db5b0b5fe83e778c2868cb14dac16e6c6b17499b37d2fa8cd6daaa559c861de5d62f52fd55066ed3ce31ab45b2d9f4415366d63bfd5282c047ca32601aaa397d558d6771f699ee5c71cf7475dfc30e7ce167aeb65975353d2adbb1a18114cd45b9e9f233f94548c7aabda5b16eb28bb9553edf53e559dc829fca7ca6bdcae712eaadee99d0122e839ecc82a57954a4d72f5731dac326869b)
(pk 8 32 0x20f35bb37a8c50aa4d57b72aa62f5265f18c7c5b839541f8f40e47becf62da3cafc69f4b969f7adfc8387d1eaf17f02b76efd062e26dcf442bc7f1e98bea09ed5e8f512acd7bc2e94da1944329347a955300e5d699a97d183e07db126f60de53ed7201d912ea7cf6ad28fc954dff0ce53d3504430c8e98e5fe4c12168f0a60b1f679ad540d9bfffca67da0d1e555ecd426642ae4ddf8ae45b765f60a19366170fa95de83d73ee100beec41abecea82de97c5e9b5ed77abc17d6d34da91f64a05d6aaa930914cc7422b)))))
(br 101
(br 152
(pk 8 26 0x934b10cb2e2832bc6bfd5adf35ca6cf28b5da873ac29a3342d6facbcca472a0a89d882a82154b6ed327135211251638556784d65bd4d31cd68d2e012cfd14d2a7f3891864ba8b2cfb28224e85b8c5577eaf0f8939f75ea158bde47eb0980b7a6384807b325cd5900eb91e03bb33e88fe921477692d4a2ddfd3f056298ecfa7e1f54d3e0541003965d63035e0ecadf63f1caad7d1d9473d3726c875051e338a6ecc87155f4fc333215318985308656252ed8896fe0274cf15c1896075ccf47804ff44750671fe849bef6017d3be3c67897d39418ec32d77247d24cff1eb0ad198d46ce9)
(pk 9 29 0x215b18a72cd6774d856df28b63ae1f1f49b6b9d7669ea3e69ad323b894d833621dcd26cdf31e4c25fb17d4b864fe45b3c761a4d762b4c76b3d9d05029d7f3501251216bee929944ac9933a90765226f5bbabcd796ef9a1db5ca58d8479c6acf016bb7c6f8f7a60c4bc7f8e34e787cfc693f7d49b622cdacaf011587e3df48b3f01a0db104d2a7cc72dc63b3509be309709fa9629a5743b7716b9b6f874a60fcb812752ed8a5b1cd5b2943ef6974763f6f584af12e23b8ed376951354b9eec8678f3ba4cd514c63bb177a0cf647eb289ad931c65ea40eae77f49aa6a4d4eca3655ea5cd006a22bbfbbf0a85ca68cb241abc3e7debbf49bd3f1d2322dc39c4b6887cb72d9114cc687a184765d15798d14c3d59032e9c947b623b096b0f1de7f3f28d92e91a6424a23f3b3ba5cd8c525c247c1f7133ebd28c19452e3a3d0ff5876df0b65c7a1))
(br 94
(br 213
(pk 9 31 0x26feefe3e127eeeef5241e0714f7e27cb9bc52f627889080a7d2da63dc514eb8a52daf84963f0896cfecf1ff580bbc84528d27641fd4b5d869f21c84066936cd102985c92efaf526f392a9a29083c05a6a2ba07c0a884e93bc3f69c2af6b296db505cd65111ebb2d326d7a5cfb14ddceaefe81cb3ae1e83cb64bc511560ef5749abc1fc69f1bbe3d910d0387a976ba79d0d8e0f863356574a38461c6b2d6af0f49e7b2644974d527d26ba18308d451548ae256b9ab58bb3e01559099e4fbf9aa592097406ca0708a5da6d274d76b6f83f02833777f95ed77f37caf6a1f9afd35d8e57a8ae965aed2afd31f776d74f1aa0d08248ce9ae5eaa7d11b5011d212ab5e45b1a5c42ee8ae233a69bb04a2c4a2a624087a1dfa9377d9699a628ad3613ce393e044f6ac038cfbbb22ca73227d789fff13f0c415b4f9f5c2a27b3ba18a2e283230ab5c9ea43fb6a8b5c55636ecba842e9d0fb52fecf4bbcc3e5b63176bd8697344ceaed8e29c2296f87f4f4b15c163fa3339ffcf2e9c55e3b9bee48fe5510b3cce4a6ed44fb098aeaaed4be8fe670f55325e559beaa8b7df91810ee961418926844df11b8eba7)
(br 185
(pk 9 31 0x7d0cad1599cfe414e4bcc16c69f0fac8fcc727e6949271e839366b97537dd9c47b4f1be71d6aa8711f07b64041fd727cb9649674a19c49e75551897f4d5d8b949366d0a9beb2299c44d8f5912eaaa19318989b6a35d731a78af489eaa9aa3c0506a9a587a638e4569f0fe2b5cde45c23fe90b93e675d1aeaab4e2694d9556fd79064d7f012863fa7bcc9a2e293a41c50c84fd5dcf9bcc3370226fe8642d5deb12fa1ad0a669f8a574e24d20ec8fcc25514c566a030ff90485266d97f3cfb2a0355a22d012da6ec30a6996d7d41a6934e2a44d0797d0645bea3dff2396524f0acf9be065b75c6d0ff374aa5c5731d1e46cbd06159f2db5a110e163095cf29903a54087fa32c721d08b440d552ad86fe032aec4fdd87102463d11e0a25b5d11727c71cf4bb0d848d7c60a75d0d852f2587b1e743830e4e3f4256bb7c37d6b1c67156acc6524f61b5cdfafa7)
(br 199
(pk 8 27 0x3f478be937f3d271aed654b28b41c8d2e775787b07aa6d73f22d0701b4d8714b33735d7f09a55e2ad9f58ab5231c6163593952225eab96d2723d2596ccbe3120af38328b5c8c74cefe1dc89ac7a4f2e8b66a3f15c52be1fc1cc76190744e4a0719ebc3f9f98ecfd60245961d01eb8a54532af61bfe81daf842dc55d28b3c9053731cbe6a5d014bb241cbcd19f2c2d4b022ba29a93a0e954bb765d1fceb59af06426b4601abda84a959d5bdf77e6ae938aadd97439cfd86f697cc705b4c8c85363eaa0b6b58e0b291597d5e9b0169b13e8b892c366af4ab7646bacf4b97ca6d614cffeba22db49284b845d63a0c8342c31096dbed70db445331d8d5e965b61b597e68e2834fa7)
(br 90
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 192
(br 120
(pk 6 24 0x134e7f3531e9c9e3ba17d1d28646096ecc7aa9f454b66a4a2659cb310cb99f5e8325a5c178455749592c17a61597e29ad4e8a9b61ac8af12a40ca9d375f45590f49e0bd7)
(br 110
(pk 7 23 0x146aa15c794758ce8c67c66bdd85de65f2aa9e1f2896bb9084faacba292d168492efc5ea0e4b14ceb4a82512b8d5a3282aba5c1321dd8ee2da1251179781284e4c7838d3a77356a44927dc2aaaa0eefda4015bb2336a3c2c3bb3af9337e9ce47f40f0fbe96db6460414fe91f9e0246aa89ec9151210ce3a7)
(pk 9 26 0x258a6256ee9c568f3925ad24fe310c5348169b59bd843bae53848f88a534d8c704a7cd3055f29c243283a5d86420bda2748cde3ce8cd4cdfaaa4bda4136fd1e5914c24ee4bd554b5f2dfa9cb7f37e93e4cb5ca69ca73bb4892aafa164fa411a44889bd3cfa27d1554c6aacb89f1491df1b4c691b1b874d4fa72aa4f6f05312d6b2a2d7d22145698536d6b15b5cb58c64f2aac5568944e8766927ccd2067577f269a4c79e5f3ba7a9ce4d396b937abbaf28966ca9c533689bc2f6443296d325eaabf8b50955d77d264b5276989485aeb222cfe9b8a66d10f40245865348c254ec73923f4e96419532e35ec9368dbf0b5fe2816771f28824b335483e534e110cb22439474d8d2e8a6f4f148253e3c091c99aa2a4de256bb0d787f973b399f5531a2b765667a7b5d652e6d80a8c1853839068c1e14fee9e8613e6a3cb484d5d3d07b5)))
(pk 8 36 0x18853aa8bd3eebd42a173b97cebb4f53577fcd77b1333ab89188ad15a65a21b584f978c4f00d38f86fd2cf699ecd3c6d7070542b27d5497448d9e0277189c389b2fe1d4a8ac13a7bf0e9ae8a7243ea74fb58c5fd66687f1ff3aefde509d39c915827ae09beca738d0495413a564035535d5da94e71a69f08d5d85eb7ed32d8647d9ea438ebb18fce23522cfce728ac67d27b8713cbb61cd25eb9f381ea5bf4bcdca437f31d829be0c2074f35720c48449757c1cb416d64db267808eaab442b63d221bf8d6695614e7db339ae42638b54fa4aab535e0cd32e41cdca741a783386090b04a902caa89af04b8737b0cb683969c3e1697b1af84274c428c43ac42d78a2db2df0aab3b7d34569b)))))))
(br 73
(br 192
(br 125
(pk 8 33 0xff4ed3e61e96c92cf5912aabbdf4d4a4be2b2ca9e0c128bd671b4c598a73a4615778acd413065f29ddc13a6591161e7a769aab5321d9eda116842a776999c56ef7d2faaa6ae2c349a6e025ff52724d5e6ee256191a8a7a6721d03a58b9546ccd19cacd9f5e599731ac92d9c853761a4c3d4d4ba8b1c12d23e0f7c624d55349a6ec314ca43e6c5c4852ede20f36292e2fd9d7)
(pk 9 30 0x353484c5521e9c32af3529a4cd31e38bb9a7594f2e1609d329e295e5653f7824e987370a7124adf07ab4230b15bbc0506932db23799c695a599b47f2cbee24b23d0a6b7e3ce2d01c1f2d711a87a69138c6b7f0f4e26fa6e2b454ba64028e27dd1e3a834e709472d3fd12c2d32a9a4d5e5a9719c71c67fa7419c8251508a5675c597d21ddd03b19183969d15ae4553802bcc72db0bbbc3ed7c8cd35d8d5537cda0baccd0ae24774d8dfaf5f106843e931be02b41f5582e5334cb8b4df41d552d9091b7b0c2b9f169bec3370aa6933646face988d1facbe615558f5cd2db6a0948f48e4d2565faf63809b2cf1c8a6ef354dcb54b5a2a587a6385de6a70269ce95ece4b2fabc7202fb84c62cd55b5ac2e59122b8cf84c60771a84b5f48cc784cf4ee22333c480a59aabc570bbcd8484b5154f066c4b2ffae096300d55f5b136365065ceaacc92f0e87965a8d5675f48596d7f0ba596bccce9eb5e6d1))
(pk 9 25 0xc29b14be83a0c216bad6f9b45bac1655b621fd92ccb87e971f0b62b620b0fa7d64dae23547b5dad49adaec726e9e499492eb718938a8f09a5a7ce498e59d68c6392c3ec6b4166a2998cab0feb93f485333b5a6a6cd8852f75531cc3ae27c18d77b559b5ac5326ebc019a21aa8b5aa7c574dd2a1e857e65558ed235830ff58b5432a6ecc7426256443243a5b0a7c5735e9016d349c6bc8307eb9fb8a6aa969b87a6f694fa20ba41dab31f1cb295b425a252634a92e5cc70ba73a0e530a8c738b6283af0fecbd2a4bdf42e29a64948f6d85c92048b4e73f078a5851939da4e9be0a74a254f0533f05efdc50d4ad948d54172187f6153c7097581697071f4ea30533acbd8e0b98d18953c4f979a4bb62cf03c0eb84b1284cfb8a79f273f6bd548b192e6bf8fe721d9331daecbc3f956b0fcfe5732f466bb7d5530cbb624f41a1a7))
(pk 9 26 0x3cc7c45b6c3f42219531a792455a4e9f2998c85fc71a7140fe66d4ddbb618feb5b62af49bee4873f69c3f24e3d5e6ccbe29a9f59855ed229bd9e69b1fc0fd68e27fa5a77d0053cf5ba19c69be4f673e8fc858e2d1c693656008f937645296b09a93d094b18ad6688a4527ed24fcdc9e639ef5c3e73938a8238edb08b64b4e53c52ad6457b434d98d2f078ac0fd71c4fec6b20b6ed087485189b6a14c7f19351f258df63c78fff4618e2533ee6d31eb92fa5bb237d0aabccf4e9e06516b0993cbe61a715ca7422ad1965ecdf13cf714b22a6a61159575f067d248a66d6182d3e4f591c9a6598df4564c81a251131856af99e6a8301af1ab76845f4d85b65038fcdf2db0cafc6c70a5ecc7462d97348f8a2717984102a0804bb7fc3e972798e01dd97c5bf47f4255a291a0d874f55))))))
(br 106
(br 162
(br 185
(pk 9 30 0x37aae832db6194dc96857295472911e4c93aef7c56f29a4f32b0cba71230d4ae8339be91c16c61fef341b752a93bdf37895c761499fde57c9e169aa118b8eddf2498706fa5f0dae55315cf3d71d295f492db18a0e69069b262076a421bf273962f83def8eb74d5ae4f15a90d0cb92547a5432a0e3211d126bea4d4529e2b47141935d85861e974b665631b2791d9056369b1ff58fa469549de4ca719f6b099745527d6774d7c21f7ac2d86af4b4320c93eb5869e09928b2876bae5e69a425f5fedb96618bee6fdb6c6c78be89a591a0e5b32ac94974b535878d272e1592af2f141a78164f7f0656d7237eb8d743a3843cccf916aa37aac18a4bc6694aea16d829e279eee29f5c91f0c63affc239a6c714fb09d75d78c21ae12d6389433659131a7ba9514968f590c9ef8c639a9eea509db6cbd2ad636637518e6b3e6bb9062c783098db6ab9592975eb8d53c79c649c7d7e9)
(br 125
(pk 6 20 0x2ee0f9be86e9db5af4b8aa711c69dfcc97ce38b79f637a396c97b2cbd7c2caf58cacaf128a20a75068f)
(br 164
(pk 6 18 0x3ea3c01e547ba64f2b68a8395f3216974f86d262b92ae4b5ace60f4d3a855c4515f4ab5c8e05eea0c0456934bd9)
(br 171
(pk 8 28 0x95fd809184e2bb5cf3f44aebbdf6379968f00b63b0abdfdbbf3cb509cfbefb22d60f30629e75c96f70547fd29e4942a9dd21af665a4cb6652ebbf12a0e4d9cd14277be8f15d8de664839c669642ab57cbca265f2aaabd72efdc76b07b2f3547b1a2e938fae462538bdf09c169b7f85547fa5d27d20234d9961547bca99fd9d59dc8e593a138d7d34ae3b053457db258c7b3064a83fe8fec4aefd2715c8d8dacd4277be8f794204307a9fabe292b)
(br 101
(pk 7 22 0x655154d4a2b229757a3478e8ffc59f1fc4916942b4bce38ea6dac4ef87a194f4acdb62b9aba5c251efbe565af484e0e94afaa0e94184e2b1fe5f8e5aaf38ed57feb96cc71a6fe8f31c7f8a84d74559694d1584e125d0f)
(pk 9 34 0x2f964ee831c6c92936681c8e438e84cd51e2fac94efcd3b078378a2d592ffa4e837be5f6138e448af726c3a9ba612a16ee8f49d06c2151de283d34f72f87a639584d92eb0ea12c9248b2615c37e76db11ca8aa8f126461bad9c74ca0e5f733ab09bfe4d83b4677517ff18de2438c9a1d3e515a2498b0c514615acd6ddec8b3ef9bd3e15098aeaf478aa7145d6128acbf2e4559ecc591dbb8c586964bd9109145766d6af092ea974cf3594f969c452f714b874dd3e8a5bf5550c5752f342a8262dff84b11df9add0df9d28a17f25514552d35717a30e4d14baecdfb5792621fdf45579d886954b217f0c84a4e8f2f95f06239709db77fba8c7c70111ce9083d175c93155d982d5e9704ad3751d82c57478125fd0a98e0c757d849a89604d41683b75f6c84a126a8f4850c3b7557a7aaff0a89426d62a9ce8a296816ee922b8a1b5715a58777de5c1dd929611158ae5a974ca28eaeffb1ddb37f213591c783947a5123a525d8e47eeb5cd460add1afec557782757108b2b5b188f3b0ec0a5cd4a587648cb154ad7d21daf86559d27f39a7a97daea57df9))))))
(br 137
(pk 9 28 0x3f1d0ee5b343229f263fd16cdd2ad63b8ff187f736b1db8843cd268dcf8363affb0c4a9f4dcc74ca5b7616938c48e6fbbc5633dfc4a29b09bcba6f1d98778b7a9f5cb2cc82c6fbbbcc5299713c9c66e39a5e09eaa8f06f2c712ead155ef6a351ddfc4a978c25555fb15cfa533f8ad9e15e3c3b6f9f9858d1c6f38ff46274292d169dfa38ef585c725e3b2073bbaccfcddb0976aa1ff8cd8a1f8cadf3c9d91fb94f10b1d718fe6215267bd370ac76de3fe19deb4c88ff4c6fb1d3e3fcd0df2b7931ccd86dbd69855dec14dc269dc8e3acc6ff86ce2b96b6098dfda68f5e3ca499d5a3bcd15a4e3134c3683ae5fc2d77dd81b7890541a91feb93ab77cf706caa2b129a1b8e9ba5b7c1bd6299f77aab6414b2cf72bbee6fccb15e4c389404338cea151ee41cca9b80f9159c4b6195a6f972750d9a809c5e66f4a9a1a0e81dff4dcb6c32d79af20e5b22e35c9d4366fa902d37131be1b122d3ee3639df3e7dd60d96d26cf6b1d8653e755cb7a15b25947be8eb5b8e4795e9e9)
(br 152
(br 120
(pk 9 31 0x36561b61c7e3a3fe64ef193ceec49af4dcba2d9d7484569a70c1646022d236b4489bfd613ef9b91e5d20b08ae49e552bcfba77a5792e3639ad521d7495ecb94ae48f225789732b475297306cfb32b91d7da3c1b6a39a3856558a697d1f9ed4f06d8e4709982be69126a4671e288ebc9425058e714ecacc6a75498ecb684fa09df426dd98e4f1f97c9302476f4b6979913d0b0da5ee18e6f1b3f91cfb12a6e492782c6505a6e25044372c73752321d865c1b6a77eedff766b92dd906c76f2a0bb37fda51526b9d6351adc968a499fa36c8836fb3d1aa5e4ef933bd9b8b94576be3b06377b373564df875fe5cd96443d1d9bd526f7b32df68f6cdd1c527b77bac932644436476b6f17c8badd49930672aff2396b223af0e326f411b92937a327b9add59167e1d7)
(br 174
(pk 9 29 0x6afc796616ee89f9a455d0c279e5b762b91ce6c32d6a4d6507f7314761bba22a84a7ca4263b693ee2b9ce7afe516ed7d1e6b9d564e918732f84cb6d37f1dbdf7430197507b77c55e3a396594d385e5365cb7ec14d79ea3c2c7347015eadca2ba5cf76b69b7a5b2d093ed076328a9098aaf2b2fede2d31ebb4a541ee863f4f26b889a2a8d71c522a78e697649f63d6523c3916542f4e1d6b764f7c8ae389fe6d120c7e5630c507b0749a49cb1597b8727be43f9a319fb070534becb49b2e60fec4fde06ed32d3227cb98eb26a125f2283d6a9a025fa2d31dae87f7345504253ec62cd1094cb188efe59ef3bf9a77b9cb6b1a6167f5f20cff7a894dd895ac161c71c56a05eb90715ce8c7a5af2a3616e993c6e9fbf7cbecbec82627ee95893e469f0e43a23041f451ca3345ad22d9b2e77eb27ca3a4eca20dfa4a5664973a70e496ed2a5f7bedd2b34d15a7a60a7b2f1da7f5d9b)
(pk 9 34 0xab80749a46de92eb068848e874ec8c3b2f43ac73742c3b5798f7ffecd247eecf5075772f35c85dfbd2c9472f93ce228b5c5502422663d8e54be299f8b204758d15aeb24dea1230d91e7a69f7cfb83a73994d24c931df1dafba05b67367e83bc85426cbdc3947f696ea49ca964b7518a3bb723ee8a9b1e69b5daf7a1ce69a3c748e5f27a6b2fbfcecdc74234f7a3a5add845a5acd3ae73238d9c7797ede6936325c78093d9a5fef5eafe24e916e9fc63fec8c8b1e017dc1ca39c3f8fd7aaffa4439db6cbc3975df37a7dd8d14d829af7194d73fcf0089c1af3d3ad28a46fe9277b50ec3ca7fec85ae799e91c987764cd88f721b083c540e752339b5bf9486cbebd567bcc709cc3a60cdd6089e6f4a28aea25dd28b05e677c837b9af64993a4c97dde51b3070ed0944bfac023b1e5222eef5fb1b7f75987acf6f)))
(br 112
(br 156
(pk 7 22 0x24b29ccf317ea94531f69ed7ef6ec04ef25fd5d213bda9f63c3bd953e0c3abef14c169701bfc0957c8daef3f5271cc4d532bd3d8314c859e8f09e8b067167c9bfd9388aa75528eda6e1d373dde68f57a5dae42021dc1b362e8ffa6d7de8a3a77251ddb28ae967dc99754b07105de82c253777e6a4b976bae4cd80a3ce8431d7bebfde68f41e1)
(pk 9 25 0xe9f88a74055eea1b2c8dd2e6f4c7654a5bdd9470ca2774f5cb5cb232c1cedfe7aefc1cfe21f89cef2795e7e13c79075924b871fe3ddf8a601d9e3b5921387fe2eac2bdfd7a89f535c9cc7e299dd2e9f6b8ec8f499e9166e41fbf3ee1394e5e0fc24f91263e4c038c2a57cb210d92efb24c7eaf24df7216301a52f8298d8fc7387632a49e490e3aeefe66d64967c4275d0494dce86c84eeea61c04d58a51f85537216d9f7931029abf20b07f41d1eefc436d9db4d164d959e24f1c49b92784e66f9b017a765f3664f61c98b7bd3361b5d10dc7592f13dc3b9e84f063522e192ec9d43fe3abd931bdc271f994d5ae424e6b66195ca40451964f61bcad1372d4f099ce5c7fd713796652cb996cb427459f0fcfe023a52ad3b319141b78d9a20dcb4f8ae592d90c8afb2cb36735ca5dc49f387b24f1da2c18290dc2d7cd425bb08eafe2a4e68aee3bcba7cea512ae7650cef5a5d5d915231ea23aba5c2c778c7502e8a5cb4539613d209070b66c27f7948cb9b8a0bbb1a7cea1b4577c19440ae87e736ef5a3a336b2c65f96459b8de9fae92aeddf81288e725cba0f09147e05f8c7fd))
(br 172
(br 97
(pk 6 27 0x4f2c94bc25d63a7a6f49c9ede856df098c46fdcb8fa4b9af13da7b660b8efe699f13da78c1e59d637ceee63fae53ec60f9935a1165fc567637ce6d3f1)
(br 125
(pk 0 0 0x0)
(br 87
(pk 8 31 0xd735f77cd3b27941cbe766b989651bf9de5f1db5dfb49cac0db0c04209488bb6be1fe5571c1e5b995c84cf7591fe5dac7f46398a965dc2b3ed372da5e94ef2fd785602c0aff92e1e13593430c8ede75dbe0ddddb6c35fe1224bc32e3b7a965f0dae53e37c57f228a8fffb22d296877ac1ed30ff3e2b1fcff594b8ef5fdf06eb964564b98aa56bc60ae7623358447fc577acb7d09f4fdb9b76134780bcd265b57a0dcb9176c8a629f2336ebc76776321139aedb06fb72fd1b0147aa646afef35e4eb2456b988e6d6f7d666e6ba9211da7f0846ef2fd952a283c732d8e676df16d1c5f5937e30dfa54216b7c4eba37c6fa2856b2e3fd5a61469f25cdcc19309a958dac961b1bf1ebe9)
(pk 8 27 0x37ba62b1dbf98e0f168ee2983b61dfab9d5914c584b3fb4f88e3b618ff653efda7a639771bdf18fe8153cadb19f4ffc171ddede83d727be14f861a6e7db1d77eb1c1e2f48287a36b48d8c7620763aa6f6a4e414ba1e8edab7a9fb230d9d66325b1e18a60cf41886d8edda4e9f5ca2b4cacc56f29de5ea7a49f3076d5dbcfe698ec8f4ba465452e84cbe6098e1923766f17784cacee975ea52af6b39b7c7d18867bc2b8a93b8e0f2eb0de6457f5ca5d8def8ed3e771ceccc98d12f0ac1f6b52f6fbdf01788dfb9645e47d965ad2cfef3eb4a91de14dc1e866cbccffae06f0a1))))
(br 119
(pk 7 22 0x12f7b81ed23a5bf4323149d9e11fbd489f9f6e42d11778738e9a71ef4952fb8f8144bdde0b7d3ab7c6397cdf016da4e7b9bc323f6f59f65e6584137c7e93be34b5a6ff8c44fa387ae565a57fcb3cef526a9b6ce3e7fbe12f7a7e1b422e5c754d646ba4b5e6582c5cf1dbd6f81387f78764c9684bfbaf1)
(br 177
(pk 8 33 0x1dff4de8ac7f15fb0bcc3bc974a476c896f1856ca35fa77cf8cbe24a8d8768c3df1a3ae709725a1e2bf0e98d3a67d3b7883c493d1fb1a34fd71007d790eb90ae59eff9c2ddbea0e5b2acc73f3886e6462349da297c8a7eef0d9c53d7f1d0d256b4fbb6cf752bebc4fe79992931a4657dc92476df14b153ef230c518e3420d9fcd315f4c68ae4637d7948e91ce27dd3319883cdfd67d4f)
(pk 9 33 0xdaeaa64f37bfe15564eef16f8df596389f3e0fd6ba96fd7f96db67566c6faf13ee33d09ecd98810dbfa486e42bb4cdfd60d8a5153fad1fa7d3d189183745cc086eff5bb736bfcd497908091b6d9e7f693b229cc7e3f657ba06563956527d84fa57382731b69959b2f189ee2d6f4770da7d478ed3692933697fa0d8de86f04091a7ccd97cff117ca8b4b4f6cdb797998e7329cf1eefb2a10e7e93a57c469f92306e0e0f094f894df0b1277d2f9f99b3b05b8a972eccbfe3f6442f6fa6e0b2915c6feec32c30fac75bd3e44ab4f9af20f44fb3e3ce2dc8ff71c8c1fde115a9fa10ff58d4a4f23f1fe0b6eca526d7448d9e7bb7af1698ec5a7d37d116da8fcf7091f38dcf7094dc5ca9516cd5379681dff3ec1b127bb2864de3f638c7d631f3f4825badf07ff5dec85b1dbdf794267d9d53e796adeb8e8a7bb3d73a43b41cee8ae3b4b2f70efdae5bd3f0dde9253fc3b593ac6a848f1856172fd3e7953ec0537632f8443297b212771d5267e07cca7c3f426f9cd9e8e21128fdbaa9b3cd4fb82b9012315d3e2d8a6f9cceedda5da4ee1))))))))
(br 118
(br 162
(br 171
(pk 9 29 0x792732da7d8d3572a52f854aab5c838f855eb87d1caf70cb61ce0ed71935d67190701cb9ab3f7722c8fa5d7407ebaf8b5aeb34a3791d8d97bc2f4485cebfeebc966bb50b26c3ca0eb65a0d4ba6195687ddcd70ba5c27588de5071cc5689dfbf651379cc1f219f61ac83c5c05e5e061dcaff457cbef1ada6ce990939ad711b72cd984a95534f8615b2a1baaaf30caa62b8bd3794360849c4ba6cd08b32c5cbcf34174aa7c08942541febbc10fe9665553129b7de59176bd7233a2db4c218ac9aca73bbf7ec3e13e4c0ad49bf4bbd5af3b2f1fe0b8db6b642d90fcca8095ed7de054c39c89c3fc04567fb79036b82b8ff41ff6a509c2e0ef8eabd338e43fef394a5e767c6ddf1aeb9fb81cb09565def3f43f6dfde577d73b5886c0aefd1e9341c5701bd5c1821f93c8abea0cd518c2551cb4cba255787e9)
(br 101
(pk 7 21 0x4237518769274c3f49b2e3e9dd737535c4172b29471aaef1846ee01d7b206f66a6ddf15c43d3855ad183b46e299636b8e5f689efa5b5c2090ed9de2baf1dd8cbaaf15bb32d12579b34ba9dacd5daea2389882bf52be4af2308a6e9f3b8ed2e0f68be84886d6d78300f6ae74d988624d1236da3c249b0fb5b1abcee15792138b5)
(br 185
(pk 9 32 0xb447972590b6c2515a77927315bc94ebeaf4978860dc389fe62871e79af9f3cd32de233cd3e189947d716a6c0f214ce11e48072e3e3eb0cbaa60b4980a0ec88eb2db01b75e57abea4d1ec27126ce70717e54afd611f5cc696cbaf22b864e2110fabd23594ab51aa58949e09719fedd1e4d94aa9c972eaf04e971e38eb41c63579cc19b7ae350f2ca3d20dc2df35e5f07f04a0fd0a93cc601d7b54195e5641a123078afc73433e9214d236b5ff84f242a74d96692f82d0635c6476594d7087d7fadd24aca542e696a9a7461539410231962b87cde1ea55076b2d994ba15388be4b731ce7cdda74ab5b5c7de4e5c26cb6e93dc5825597d2a7dc373791ce683b08ad26d6b28c8320f0d3e953799c4af2d75e278d5f5d2a0b4989f655e87c8c9b6a3cb8b763cf7c633fcca8f961bb584125d7855644bf2d46aaf4f2cc187feb9653e1e53a3d2233eefa1341d2a025b26ce6d66a253afb)
(pk 8 28 0x1d5392dc4d46ad32d4b0a8487d3c6b5e21634fbf70638a8fd1c43c5b2e1329f65a6d6c655a7c075cf223a3017e4082494b27201c633cb8cf978d567744b0295d73d5b75af0623fa356b878ee906b17463915b6c22769547b198ebca32c42979855e95a72ca9d685446d52e0f5fb5fe0f5923e5af54a8546a0410fca323cbd125f74bbbf0bddd1dd233af8b3a42aa7593064a812ab4dad86a0b77def93dba5117aaf61461ad923d24ae31aa103da5f71c8ac4f4b0d5ec8151578b82f338168fc88c56f2390aaf8b3863b03f4c181e07e92649d7915a8fd3491a9dc435f23e795654ec179630bcab1e8511b87c4a5f15d93cd3c2582996314307b88ae0e9dbba59ba47a40f35af796f0365))))
(br 186
(br 137
(pk 7 24 0x2f9742e63c735e54ddcbe7e6a47fd29ccedf30ca671c3faf1f14edfdd85d17792fb3ccdbed90b5742efd949b0dbb37c57059d075734e176302cad64ec3f00402078c7e2dfd5cef26a01b2b7601b384ef72465091f91653cca4d740377c1c74dd9e665bfa4c65b7d4e752845eaea094332e13cb5499c9093b3d6c31c9d3d2193cb7c74ee671b)
(br 127
(pk 8 23 0xe1152e33eb39e42a9ceaf6139b0dbe3ee6e791b9bd126f574f227d9fca7ece5d2adbd4c9eef30ab09dc5a055e1b9184b29f4a62e879c7613b0fc4665f3726f5de157d7598fc2539ddf97477e3c213956b9473e91a59d27c8d97b18ec6fe796c3a25e6478f81372ecd75b943a2a01a3c8dd9a4c2a0f09528c53c2e8af78a61bf4a47eebbcfd088e672785c6218ef4fbd7)
(br 119
(pk 6 16 0x1a4fb3fd9ed4b4d3a671c227e730fffe023a46c565f67c98d5083fb9de5693cb44e7646f74f98b4ab0071567e3779864ce9f6340ec383b32ff956b21e59b996ef)
(br 117
(pk 9 27 0x215d2b79594e72c8ddbe558ca6f8925d2b5885a92f9eb58c25fa36298decb158fb66d3de637dcc263f0ba9e7d1be3937a2ef73eb209749f6f48e55a95f45df26a996314c5636f35a41c7f95ce398569f8221559b908ff65ddc27a5dac0457590dcf8583f45809aa3d726f86c4f4c9565b616b5c82c944f298ef3f5e11c4a394f8ad0779592eb76d6730e5e4b609d0b1a946efa362993d1e0b1f84fbc0967239e4fcec1b8fd99e7ec5e67084c25a618665bd1b5d1dd7925ba248778da8b4d48ec691635fa7667e19568494cafa51a1957ac2a6f44cb55d00ea5238e456253ddba0cc1c8b0bb3c7e31b2637b472ff975ee34acd5ecf47962633cb53ed6cc67db1a612e956b4c7e6616f406b26a01cc6a3966945dd3308c373d9120d59b5d4f966f4f2b285c8ef3678077246a0fd6bb31d86406ef99096fe9)
(pk 9 35 0x12692c8ec49e53d74d26218818045c5bfb862f72391eeccfb3dd26e3a5d448e1b6b671d778e48ed5eb2e3bb301b7c3b47a950bca1f81fef44bcd0f1cc9375b0f71a9f9e5659764974a3dd642de33fd607e6b64fbf2894262b79abc2c5aaf19065bd6b1f8ac26af41d1e0145b558b58cca3eadf2136b0c91e19bd33cb664480d8a866fc7e45cb77a645ad40422461357a3c25740780f3fa40dcb15d73b754af32acb69b91a7d5ee63ce90a8fc1600ac3092e8648d2ed6af6f87e6fbbae42e737c1bbdc7e0f96b40f975cb0c161123d323cecd759ca45de6f8aedda9416469f4dd1e6a4b3f422db4bc8bbe0b0cbe48aac34c8ae36469b9a87fcdef946cd5e4bf641e9bad4f9cd732cee251bdd2a5cf06d0887bcd59431771ae7579e7cc0688b634ef5a6971bdd3ff0fee73b8443365eae42597ecfdbdceea447edd17578b2f747b221b80282f18acc7ece698931cf87ee606e6565beef4707fe4ee4669c60b67a5c8e42673b006c9e7a2975addbb3128090d90961ae6587fa3f4c57066645a5142374fb72b2f233bb5b48ecee1)))))
(br 90
(br 156
(pk 7 28 0x338cdbbe68a677e10f6c9453c66da473947b3fa6f81e04840f89da85c9669351f37c66e6c18cda311616e9c3265137b19c47238cd9919b0fd79de9ac21e8a61749f9812c1c7c877a2db934b7a424602251e015ca3de534df059d8cd9aa4db645bcaac5c82df4e42710b0b8741b7c9f4e308b9d)
(pk 9 34 0x6cad68fb0d26f269a6449e69cca79b93cabdbdaa839a70d9bb97a11242cee4ec0e6ca64b23e81c3def26cc66e8a613514cc1f48e21f6f2acd2241f5169b4cf845cd3bc7dfb09471f62af4a5d2409f4a653efdc8d061cd125e6a784f3938b28cbd2e9f07bdf23693efde29907c0ae1d4887aaa90693bd0e492744f554ab778ae77b9a07350f93613d983607f7a3b3e5a4dbb8dd8363e99ef3b8b6e1d0650c532e59aef5ade9bc5d844324b8f83f3e55719bb9906e8d3c32c1c48b23ee68f26cab20e419075b2dfba883f829909a7d1e0fd227ca6dd3a1df46aa3d66c4ddc95526c24deb9766df0d7487ddfbca475937d5505bc955797126d34ec4f0fd88bf2adf28370e472ad55232919acbc1fde4d1b8ec47b932f3a12387de94e9c25f7b1d3aaad238d41c767ff5e6630ad166a65766de9fb065fb2c26af39539abf7aaa22fbf522935fe07965de3bec87d6fc3601ce4275920df94ef47fd9ee17b79d72de917062ab672f167bf74337a48edebb30d916dd35765e167d3a6ebf61b3e84ecbfbd551d49aff77e4a3f73941cd375be4237dbbb669f2079f8138cd91c180fec3bb93f6ab9fbcbcee426505a3c0f471f8e9abb7a838738be1))
(br 171
(br 204
(pk 7 26 0xf37d861e8df69592cf94cd854e579d3ecbf08b63c6fd55ee17bccfae20cd9cbdd3e71605170272be1c7423a0da4e42e0f54dc39f44fae1c8ad5e1737c1e2483dea7d37ce66a774d817c2ef479abe92871cad8c0daebd43d6f183e61394c183a4d20382c9bf736f9d2e7308c1ccad78555235229921eb6c530b9c4df01f9)
(pk 9 36 0x419ca64fd2bd64739752b6dc3b0c9b6b09698e496d06422be3a3c0399b0f5978b755ef6186f7ca2f5979cb199bdb37a82997a2d4a179561ce7b874d095a23a6cf8875c5937c0da615090b1177a8a6f716b88272d27d738a73403b8761329de390357b0c7bb7dae8f26cab096716c1f6fb0500ec3634f8458739e2bb76af337848fbdc385e0df390361a7d9c53095ea71529362ef3378f2b59ee795be339bebc99651645313b51f01073c8b078184e9576a57ab5231e7de1dae22cf290672671386fdacca18ebd390c994f25815ae9935710d828387399b11ccace6f5bc8c1e4f50821ce126a2b45be8195e172537be4974a38ef76fe10e5f42b6fe5e19c53f2bcef50c6839c52606d6a541b4dee41fe85625e5e6298276a37df7028f7104cfbd5c39bd3619c8399b00ff735c21ce2cc2f2379bdd4a122187ad6c36baf514de4deabd200b37b2b6d727308b5ce565e54f9164710d7ab2fc24d9be743083ee3a53e11557ca00ac15d0dc386fdfb8436f3570722525ea547937a51d7f8eb2f32b6f9b))
(br 194
(pk 9 33 0xf207dc40c01534cd9def27214f0c9a247101ef4005655583e3a18fe90ec77e55b47a8abcf2e907fa18b732e271e6e0fdce460f25c3da014e3a4b4ee06ca34b88934b5daaa7782efad578fa3dae1bf4f84a7856ab6f0abd3260050e2ce06aa9d3ca1fb913632e9794ab1d6b93c79c69195c572460f4dcab6f3ca740f9d5d5535d95993c397b87334b938f430e64c0715507ddf062534f5993e9e0dce8b30637e0050dfb38af1f26d45fb992cb19c5fb6ebbf4193c4b784e38e06f76b87734ab475fedb0b8f2f79f871d8d4189f3df7aa7693f1d8cb72679d9b60bca8f50f387e9a55d06031d8bc03ba183c3d0028fd79c2f0780d566ffa0bff6e6d7fb6f870b6f2d3034188f578fbb32b23918b5dc672db5b2b0c2b69890493782097b5ba5f3b865372d2db0dd0de4ec4d8659eddbe91a6e8f07fcdc85603aa97223d68ece21217b043761b2f5cba181d38b4a7f2aaaa63a7741b2f933ca53ad61ae4f35eb2f16d7bea591f78566f56a9dad557b8418f8097c765cd4eeecdb6935c8bb090ee3edb38be4a4c3d7ba649bb2df34bca8b5a7d550dfb199daeb9f3)
(br 156
(pk 8 27 0x9e3520c04c3de1229b02b76cf0b919ae911b8f983f489df1e00a3d3e4272830bc1f4e7789e7326796100b377a863ef05b48083d86e29b97c24de9d5df506697efd0dafbd16c83a76f85b00e047bc1916fa9f00f5cd4d5f084e919c01d3f4c1f3374a0f3eb19be862792fbc5c767941b7c3d13c5e778789c1ef3e7212c10bc66d3d863b6f668cdbccde9c83c8d56538f39a6b9b89424c395666de5088a63b396bb49bd84df3a60804a537d867d8e5ed33896a3e5618cf7a0d26dd8c3a57384664c2cd9861e1e85e274f8733425ae3b23b21ae27f2a9d3e566716f48c2e1d9db9)
(br 226
(pk 6 20 0x4e41de5715915d745f94433571c5313fd77e9354d550d456421767f7b7c6be5cdbccde137f5bae6d5337ce8df591d37bedc822dee73bd)
(br 204
(pk 8 35 0xe395bdc47d7632b359093ee218ae0f389dcde8f1d0aa8272298fb6a06b92f38a6f313827463f139f08c2d7ef018a627fa01f9164df3ba7daefa8154a8f079bc03592b396050bc2b13ae47bebbc959bec186127c0d4addbdce45e855ba7735479e5831bfeac242f79b2f078a6f23480e1752b05bc7eeac61139f474f71fbc9c965be6500a09e6f5233257ff94df3dc75a4ca3fe1cc2796aebfc74530ac74de7704e06299c873488745db679bcb2984273ba9114c2efa3bc3b5c39b27166c319bdb6d63b5935d2cd8eb2f6b83c6f4f0f42f1f9c413a381e7bd2237b288f721cb7fa183966c2e32bb854751e6a46af0e770e20e57e637fcaaa866cace6d6dcac0aa9aaa4f6f19f6cc34e3f04fba1feb872139bcee975549e715953a9101f914cf3b993)
(br 101
(pk 4 8 0xe1c5fcd4a475930fd65e3f)
(br 102
(pk 9 36 0x5119e729ea4591873b774a0ef708bdf1eff431d224195b5c8534ab4bb764d97dc820655c55d16a533c8b671f6d598da5872ccdc217b8434c960a3f1de48b057e59ca795ab0877572330e6bb7430dfb5b5fe9a5d58028bceb6f7d0721339c9ac47f2bdfcf35713f784233bfe83aaa72f7930e41cecfe638e08f64a1e7bca23e91ef829666a739a6bc24d588606d5d957339cef408f3e21a7516baaabfdee3b69393a08e4bb2af474857ff94abef7eede878f3d2395ffcd834307e93567201c2b7db043bbade26e030824bc84d5dfb84507554e46b9cd96ee5e264b6c07f98d341cadee72467d1ca0ec10e76d92bc9aace93cf9b1aef2f3b9ada673591d9d66c2ca1cf014cb3ce218f11ef73a5f7209a5bcd3ef899d21efa66de594f2ac8b27752c19c82f4efaaf65ef26f6f8bfd8201c8ccd959873b74d47749a5954891d65f4dfc0a35fea687d551dabd4ebfc26dda3c4307b3db6f2173f)
(pk 9 37 0x7ef3f20f96bccdfb0d1e0f2ae29aff6db3fca9f41aaa25e8ef313b054d2ac37ee87de6f7eedebd58de37b8e0b51636baaa3b2f95ac8fc1e216bb1ac91cb1522a56de78a6f245856f24583c8ea53ee3f6090a915fe3b53c794e2719e2714c8b0b9dc7e38d09670ce3ecd9563a0bce45f7cb17a6f8fc5371c71a12ce6f2adbdfa0fa9cf741aaa55b6c7f3e9a720d31741956aa87a9b83c76d66aee87e63af56dd522066fe051e4cdaca94f72cef4ab394d9303add66dbc272cb7c1e038c3ac807cbcc11d6d9c5fbf365923936156c63ef76f4563debcfa3de9f0cde2d08b4fcc79a7931df2e2b47b7a3adb0b8fd5f3e57b360c6d7739360666c9e12ce55a0d4edea4d979be5661be66dac57fafdd2609cdf6dbbf25e931fb3c7495bd79bddd0c1fa47957f85dacab6757acb2f4d0adbe8c13a69aaa6f283555d0e8b5df60af493ce2566f2bc8fc8effa6a9d64766fb28be4701b5766ae1e77436d9c5978fc038f7696f9e7eacfbcd827bfc6f9ef2679b28ec3dd9d7fb6c2e715966c028560bc0de6c36bb5879c0385c747e566d300559743555267b83c764da6a7c24ab65e66ccade9bf87)))))))))))
(br 110
(br 162
(br 164
(pk 9 31 0xa37a9cc3e579d84e974d2c858e8ac5e817f51e09007175e5a62f794deef455f4b8247fb02a5d262bbbc062b02d28f1e61612f7b51aefb7e0945a7643b4521925dfbf6390a9bd7aa4edd21da75e9735dfc13547813e7480857de20914afa22b228d87d2e59d30723ce93966944bff5943cb071ed92bce1eacce2b01af8f4af2fdea2fe0983f51e023ab23c9da28aac21f6a1db68ea253421d79d645c4a126d7ed2e0581837de938ce920580fe9eae3c3b6a47817e492fba4a2743a172b82b251d9cd7a9146c1bd27ec27090215269d357d07a6db27f93487794da12c100da93454343a7673cc37e13f3647849ae905ce8dad76441178e60fd784b498f5975e5264b335b384b4474c6d565bd6c57b4307a68673b2566058eda45e1269252c9d31a7cd9d922cf2f17c2b6d350b736bc25ac76b2d21e17c5abd6bce7e52eef02f04438e515d9bf613a4edd16673778acb4220353a838c1e3acd02f2f2bf482b6415fa3a8f4f)
(br 171
(pk 9 28 0x6f00e2cde61361df1eec36fa532f83909691ddf9941ef3392e8f7bfcc165f5e8b98c85e4ca9391f0516f78cbc5d2f6c1760b07bbdbc2f6d95e83c276da4eb2ba6cd97fec3ce94bcffb04878bd2972f1755c2b7ab34ec89485fb933fb4f4d337fbe2b3d2b24cbc7c420f6c87818fdcacdeaca18d660663efc43692ea4edb1577ee958213f9452f797499608b8482e8eb243045cade6f72ce96b1ee0305c5edbc616705bcda43978ba1f84b259a274733190825cc73b23574ad25d34af51f17619fbf2ac405c0e9abc2a502b2f838ae12d68ba13664ba312b58f3d2170197dfb60a59bfcbbcd4759c0b27288667173beaa38d00e610350283aa141dac727926d00ad8b82ebe8f779831420e2eefb3273669711b557b9bcbc9e9625d0f9a25e099789d073bec8359afac91dead2c1e061201d177e219dc45087357c4a1632f9a5708613e90ae560182fcfd)
(br 101
(pk 8 31 0x2028e44315c062b073d392a02f7aff01cb15af513b6c962e7d6ae9319df5dc96fb39c43aca77dcbc77fd9a04e4a2b4daf1372f1c863f79b1df2cefe4fa040c8a894e83f84e771d37fd960f2165e40a7984eda7f159331dfecd7a84edb118b8aa394cd396b4c56c60acd3cb185c84722b924411d3f6637e696d0dafeee1dfa4b03349029e4567f21d97813caff01be9b6739a75f444605d1abc5780a8f01be9c917f3796b48911fe4f28c46560b8107be8e909d8da4baa9275ed6478925e68aea24b773eaff1526a89d1621e53a16cc367decbdf5848d3267294d3b84a88ec1ed44ba23a5d0c8087a9b9ab4c414ed2e0f77b4d9)
(br 185
(br 73
(pk 8 31 0x30cfa160d3924a4e6fa9a7d7f0552f9782b264d2a92e6452b2f9a036e9364f3f8aaf2af934e413d1cb26d265f6b3687d9c972b92eb48a564bf90588de7480941dfdd21d7fa6cb6db2f1544e5385a4dae3c6ef942f96996ba70cb19bd916194b04d5c8e9335b69361f793f8db979cc265f27a8613e682c84e98213b2f0597c20968ac1e9f024b97ce603649a476b15c9a8d0149b3387d3242023fc93b2d44f3c9fc9e5f8a4627928ace60faf)
(pk 8 34 0x29432133929733854de09cf9170ca752ddf28612a38c6529f14d3c0551dffa2052f52f58ab453e08557a9c89e504a7c60f18cb0ae0f65ea19878f1588b349e472d12d795e5a9f6cc27a9e5b74265261ce81e04da2d4d80227adc6fa4615d21881e15751f3e80c9281da89a82a94475e7d653666a1eeb0175e9657aaafd87da8974e041f9737f911e0f54b4e257565ed613498552e1ff754f166fc4e1ce0365e93460b793542457927a5d8cf7d18ad5ee6009ce5cd5264bebb221054be52c3189bf043e763452503fc4f4e751555e8e509fb4f2faff24b6ef38b301305bc030f18cb10eb10dea7325f90ae424b251764d82c1e81c3e21472333b5a65a8e65603f75e4f2d6bc022d97b3e5))
(br 192
(pk 9 24 0x1d8adb64f15dba15d1454bb4804eac92cbca8c177ba7a671ab1ab176f11927041af98f42f0b80a682f6d4b9dd83e46f10cacdfc965f0a8e484567f06fd18eb5fee4aceefc571cb05637ec3d2115965198d4fe535dbc8e50ac76c2f3e61869d18b88e2849f30bbdcc453a301fe5e8ac5ec9a180d1183444c36d115d2e1240a28a301963ff913544f7154b47243a7d2c5cfe8abe0784a58aeee1449f477cc43b3a0ff32885e9fe58ae77011d8febef2db7abf280e5f2bf93c55d434346772f89c2515c8ceea7505148e6ad477cd995987a593af28adeada41e0bfa0969127643fd92c93d4f2da5188fcc79240a4b0218f968945dc0ba31388fc9e48c2c2d77095f4526915fc161eb494e1ef57f4210b16d16927bcb6da8b2d48e7318a685d4e2b4b2f8eefefacbc54f282afe972efb)
(pk 8 25 0xaa3699dd86b23ba92d11c53ce7391e475e1dcb967482718cb19d8d5ed23a0f4d4b4910f9197c1cb287398bdf7c9a858c768c7313055dc2f408c6b682b7a84e2b054da43ba0b8daffb611882132149cf24dbe4dd1be5ce72c9b4761384d39d7aa0a1dd781347a6885e9b57c05e8ef30f41e61cda76c88c4c8b7a5a29758653cd590ed913bad2ceb12cc38aa79a3b795eacda9ceaf359dc0b6d5396f9165ff6cafc60bcac231d8ba105d7a8aa992135715b052c179ddd0f4af216f0f7c1034496f249372a8a2eefa4e46155f6534a6b5))))))
(br 90
(br 218
(pk 9 31 0x4591e23e58a697a70c5160b04e8cbeaf11744df2679bf92ff4979a731c9121365c7527d99be29bccb94a19d9c51f9bcfb4537695797ca78f3cadde972d2936a25d1f4e1f9f6919a4da4d847f0ab7492394422e7d5f3e89c1cac23f2869bf947dc2e5f461089cd66538e524b752796133e9c94ec74539d0765ef287a6f2d0ba4cdf286d24def4e413ab26c272982999d163f189cc3df325d1e6f18d783e9adeb500294ec3e677bc130b8a62515c163b6d94f264b9711672c0a22cfcf3fda73a4e6fa0e124d9abbf09d5561bfc0917267f3a737dfc3d1d13fe9bc1e7defc5a9b3ec1c273ee14d49bb86dc21cda61f595bf214e8b18c3e5f518eac3cce51420914d687a0fe8b65eb623c3078b7f47faf0ff45158cee9381c00bb67db24cbd081e16522fb5ecd1bd2fbf8ff45fb0053509d85f51e394986feaa0a6ea4283853af5109c166ae33a2d5e83c2145f90f7cc6c3742a6efefea69abaff0aa8b13909a837e63598b30e56f4fbbbf6d9f4e924aa9c9556f14c458b9f4c59b)
(br 82
(pk 8 29 0x1de3f926a1abd1e126da71d46c2485668eb4e9ce72f7c8c27e350eaf2c7e11703a6cf2d5414ff1a1242ef3a4d1b7f0e63c1695767743ab8fe0e6f7bf02c4f1d4fca658aaa5f2341c36a57368f213522fc88b578542e6d3514ebd29c458859ce343612e6de5557be9ead5c519a02fcf6637e2be9cf8d458f4458924586c535fee6dfd5523479a8ac3d1fbcc9c40e04eeefdd0784e04fe507994cef384f202770d8fc095fc9e771fd387e9b79230d82ca6a26a138cb84da214fb4a893c16139c91f87a31123fc9c0fddfd81fe26e8728b31a724ee02424f1d36b029ab7a299259b)
(br 210
(br 151
(pk 6 19 0x9eb926f7a3c8b14c6ca2051e4f1ab916eef2bf853c0a17617ede2e6c66c8b139fb248a61e3c5d587ade4cb7c0bbfb6d2e9a1386fccda4f55)
(pk 9 33 0x3ee1de779bf77a31ab5e5399621ca06334537bec35cb1a8f50fbcd5a73795814fb7f22cdc0da8cb0a6a202fe27cdc7622dcc9fbce9ce3fe5e5af283c49cd312f897262dfd07bca31a736b3b926f7e796fae51bfcdb084c9458a6432ceff2ecd26cbc4e136623d0748393c4e3fe8b482654e7399f6724f706fe77c1380e9eb3532658c5ef907cbc314d8f7c3f4c3fb29e3c3d4dddf9bc859b00b66c4231458ea6e5f26cee6f01966f8df1e8fe154a602319a6f63c5c9a0729d01610f4de66c53fc69626fa6fd961bf3ec7bcd549be23f6cd81516a7cd1540496014768a1b31e97662b1d32fd2499cde0b989be3eb367d8bb693287d44e6c6aa9256229d17e429bf88b195fde4be0bc7809bcdf930cb35373a924dec64d170f394e6266d84728cda9c7a5106c75f66ef42d14e6f88a2b53e13b1a0e28f7fd61b7a3fc50a7e20f7dcc27f37ddd430a6f109e276f59b65efd97c3e3b0b83d4e8f213c7c98ee4756c3a43d28bcb79e2df3ca4f7f89bd9bf802bfee6aa0fe531554c274f9164d966f26d1e1f4c8ef8cd342b9693cb7c3d3ed541e878df5f1b145d5b4a69889))
(pk 9 30 0xcafbe4fb079af29f747ae47f79a7ef20e9b1d5e05007123f9dc5383abd53796daff53b904fa6334b4156c890cf03dc8ef314baf39f76dbca3f1d07b7572bfe4e8fde8facbdfb49c59b747fd9f7e778f42aa5da42a963f6e83165f34755369579689629cd4f69c9bef0c6ff04c787f7ed5e7dfb300eee1f8f5d4634abbdf7ee739e537c40ebbd128f512fbbdd5b785cf92d1dabc9b47bfbbc5c538e48555e7bd17f26c1653c9d2ec65153f92f94e5a93c79732c3d23fbf3789b773578a73c989a4d7ddfde57ce6737bf60f49f9b0defd65ef19acd97229f7a58bab6f8ead6424b41e41de52c9b3cb988b81cfb79c241f846727a6eef630f93646c3886e40bc496ba8fb86882f13fc997a1078a74e0ad187c1e6e8165308c2cac1e5b0afd1ccc63f645ca29b924eae4b81cee46af508a71710c794e47a5f3b6dd429aca6d9b1b5e5be539665395736a4d815efb193c8c84363d3c40594c29f886a8b2ae97decbc6341e299dd829f8cde05fa78f9116ce22de64db6162167b8b8cbfef37344e2aefd9be0f15d5e132f91bbf3bc6cce09cbd34ef3f3bdbb1d84ae5a9ba9b4ef2db5fe429314c2f55))))
(br 194
(br 116
(pk 5 20 0x114c5bd00a1f2781a3dfb1d9dde2938011f6f2b056791031d84f987a3f37bf42704b7c53)
(br 66
(pk 9 27 0x66cd6d59cc531fae4df238ce2e406fe33fd6ac15eb3a737a7d6acac034625f5abc7f02df5e278ef59c3f78b7e9c727d0aa597c8e4e6a4bcf13dbccd9b5999b53819f4cecf41c8c7a1fe9df4d63fc88f4f059623f3eeb539be5a14c7a0aa31591fbf0137c5747a4c266ce9c469e9914c2ab977b767f00af8eb9b3519b348547cd44347bbffa27959887eefdb6dd2fa5aff478a65e729ca655c873547aa7e277a30a7fb67a4c020666c56270a997b4e013f4b9b305864beef336efc0693a593d1e5382f3c7f3a4f8f4d5e213f99911d9d572c0ae6d07691d779be17c76157d036702c04ac5ff30b7e6fa7e12807f44e5c8b67e5f0182ca7de9f47faccdbbfca6c6b973367dd29b9687a3b5123b223ca26277fd35b7bc4b2df3ef7eeacf2f30328b58fee5864765)
(br 120
(pk 4 4 0xa739b432300a0fd979)
(br 192
(pk 8 26 0x62d29b2799e3e005fa002be8fb047c252d3e1577b9b5b1d001718674bdf1a44bab22cc9f65c6b353abc6d0c1f450f4d53c8ad64d9af4351236f07d9c6cc0169c96733bb3cd4be461e99cb544eac77640593e65a2b947a9c05bd317893f2e189661392ff4457b8bcfaee6f59b9a1ddeac2ccd83f9e7929ceef020b78a82b81415d26be40076cd4e5ccf4c4cfd9bf1b31b37fd77cddfab25d1df27af5640a33f364d66c7f278f8e6cc4b30247f9aa7736629eb576656344f2b29c7a04e7f90bc27f3)
(pk 9 32 0x3c42985cac5656c78ce529ba193cea091e853c12e5182f4dfd33cf441dd5f9826c5ea897c3e124f7eefafe533c45e2cf9b3b32e56fea3f2f5ea83a6ec6470927972af093ec5e0bfc447e863fb3aff1360b2fa3e4d86f359201c7b966cf9a79fec2e7eaa63b090f58d7bec0a9ce964f1ff9b77efdbcb3ce4090e345e9cb3d00e8f002fd788b30f59efdb2b7a66c294516d363b5923514bfd33a647f8f6f0e4f29f22cd9ea91048f5f38d58bcef04cf5ee4ff3614da99c931d77945de4fcf25b513e3cef1f27d1ea3b399aae594d624e6c26fff3002b7944cfbd039f326fd5a913537a5d4ee6d359b049e5fd97a585dde1f743025ee1f9a6735fdc2185309bf82dd0c9e6aefc5b4d9fbad02f9b1db4a3c240b3374ff4c47b8de17fcc252e698a9d1ef16e8fc9bf49ece7307f7736f327)))))
(br 202
(br 58
(pk 8 30 0xb60ed6f1ac87c5331bab16dd4c745ad373564720ef729c0c6af2f29c494ef2a30fc21bf7f456f3e5213ce3fbdcd8864d7f835fb7a908d9fbf11e7f6f121d77cfb073ebdc00f79e77ff93cbf5cd908ff3c8a9e5255966db611f9b045c150305f97885e5e68b29c477be7982a71f848784b095b1dbf60f3762a0658a95e4c7f40f01e91cec81f5e59216083d5e174784b6d97b3c8b839ce129cf74f136b2df179cdf01cf4dafd85de59ef3aa91477fd1ef44ffc1c03f109793c45db6779f96243849e2ccc683c53116fba95cda729d5cd)
(br 204
(pk 8 35 0x579b4ce2f4fba4d48aa6990b766bfc2a755c8045c7facaaa29d9b426a3360b9848fea0f2c2a7dd5e8a6bde04ada0e46aa9aacdea7953cf2b7c598fb645642f2c694e6fbe349ea9b4908ad1e9349d488499b7985c7a24ef53f0ad1e426b9796487847a5a136b043e38d6ef8aad297766078159351eff4cf843b95b7d553e8afcee8028f2b59352bfcf882e0b6977808ede26a07d9278563d7d338194e3f0194c03ed227198f22b92d69919ccd345320f0af041ce33b4e50f3c642cd8f7966ff940b6a07d9c2336a73cb1e3b356e936aa80c5e21cbcf3f49e1e99c66c43bab2f1bd407)
(br 82
(pk 8 23 0xcf090c845cf526e7bca6acdaf7ca21e4d078adf3a67c40c03e6cc1d233c0cede4dd1594fe266c036eae5e53df66ca7f11ce64f1353b9381327679ba326a459183f48434fde33e5bc41f44036b69723cf3e95ebe40f9a0387b955de366c2bcf356ed6cddf20cb4302d160391c6bef426ecaf09f1390ac06da0f4d73671a479fa94393bf78854a7ef5b350d0fc52c2be5f38b734cf399bb249ac1794622f743756cd719169a06778d51615426e917cd95e7f828f7f3c8b1ad29272524e56b241f3243b5167)
(br 66
(pk 9 29 0x5a007a719578034ba7c1fe22b1c919d572b242f9cec69036b78a9e88d4e655dac2b4a21db0cfa758be739a89f8abe30f4c6a95aca69cd59cc2f479d48eaa8460e6f3d3f783ed4ef1503e7fe2ce2e5376b3a9ab5b5548f8283e23ef2b0a7672f94fe7c4a60f83ece96731b2f3bbf1f8b6e53610c070ff3ee1f0318c7c77adcfa8a6ec32d0b7bd36473bee406468b1ccd3321e18e3c05bbe3fc872f8ae686971cf79de1ed2efc0f2afe2631b25a2c219575cbdf690db5be700fe479c1463cf7a6e2b948ec8e3fda80c2b840f0f9dc2b96f2399760feb3bd36f9d736422c7f80e58a61e98c2c0f658a65a03d277fce39b1ab21505461c6aaa896a9ce72cd25302d36b959bfa0ce360b4dd2e03012f986973c9e6a467b857270bdaefb58fdbae6c9693b76f3837e21fabca4763fc9e461e85ef31e47878a47c3fece1ea9555cf5e70785e3f2378b75cda4e52c34edf)
(pk 8 23 0x29d9b1e2b14b1f36e3398bb6187315642d8fa2c2af8d0765e1b1f94e66e64a6779ae7cb37a91c24032997a99b0b554bd45e0bcfe685e765fde47aa883ad4d9c834e099c9b33bec9ac55032ca2c1782fbd6683fc6c9e53094db3be4d0f8a64ff16704bde78d6ecead0c72f16d87285c4b34965661c170738d162b6d8d8b61b9ca539168c5b4d23779978aa648b66cef69b246a4d11672f1158909465326cc0c24e8b3759b5b5921029598187f79c205cbcaa4d07e0e9cad2478234326a326eb76415adaca5cbea506ebd1ab032588b2f9fe021516fbc641105b641dd5a54a72082ce61c96cd8055732f0da3cfc25391544d66893cb15e3c1bdda5c3e40e6cd9b05a128a94723ed097d073366a6dcb9306dada58632f3afd1cc09f6f55a8f16d394e3e65fe2c2df)))))
(br 210
(br 82
(pk 9 28 0x1bdcf25c9ae5fb4785c8f0fa103c089fde213a014797c5e818065f2985ceefd84d26c6dd8ed1015787d1e0b921605a56f482b226cd9e9dac065e99ed5c9b61803a777a3c36be3cb4eaf54de49b47aa0e939d94e3215f2e9ceecf47a7995fc20ece0312d5eff720ba763618851ce652a7ac900c7ca24787e95e4d997c9e51034e7ef0bd1b3360f9e83ffbef2174f514c36b24f7d9bf01806736a53122d9c40a593bd3366507cd0fd808e9fcc4075122dbb3b8634adeb483e36240ea7b3a8d55e218cf753a6d13df5f7ab0357bc836248b1d8b24cbe4ce3b16f1a681bcfa2aff106dab93d562bcea513d7191652b5d80c8f22fc4f1dd8cf5f9af32724e45dea1cdac572724ea18be0344f28493cb1d0565e81f940fb19d53e5aaf4ca68d908be8b099dc0326ceeaa90a3da52cf779cf116f13acde1)
(pk 8 24 0x182a71be1bebea709b0b693a8ad64c40c7a756190f95e960c8544a96b207845f058c4538f1aee0669efcea650098be700ccdede30c6ca6449a5de37fc673a9584d985532de9d43629bca06ef4b99d140b1f379bea54200c6dbb0122c53a221510fbf8357bd78b4f7eef47b0437e7dccff403259dd2eaf538f8c4be6f7e9be9e22ceac14671159d16b2755b678cf67a51163e8ae4709876f4faca7d59634bd4f129b2f01abd4a163babc16a229beb7a244f50903528a6cd829125a97035104c9dfb98d14ec907d5e8a9e27a893da50fa7c0425f40366dbd319a3a848bd5fcce36229d4f336f293d7081207fb06c2c4b20525b5c7a9d5e171d21338de053579c39ddfb6c53cf37c9aefd41fb55))
(pk 8 22 0x6277c78c284e94e3eaf3ce92595a5c5f7739b01a2c6a533c91e79e456777bedd2ae422e4f519b45bbf13fdf7ec97f28f14cd46ea3d09d23c0e4f332d9b5544a424747af3bbf736219573f6f2960615a2cbfc3cbe5ff9e9a671b1fb7a0b929af3b7b4e01a2c7374e7e14fbc21ecce821f7e783e365e722e3c5f4d874630767090feaa6780c45b723ba7f2aaa534d736ce7bb3ce795dffb4f50b86e55d807277f))))))
(br 102
(br 162
(br 135
(pk 8 21 0x313295652f34abca77ae9b5648e096547dd912097b5bc13351915fe4678f794f38ca364173a6a7707328ecb3e2312cf1c3bc633a900eaa17837933cd8d6c5b258fd383735792e8c4dfde351d0deb5a478b16a12830ba94fb5cbbc752e1b097e396af993a9e6c80de22bb7406884cf326591705f97bcc032ab90937824c5af4c52e35391d327969fd8a4c8751b50efb0378cc68ed4f7d53499bf4ca463e3ffc137fceacd136d73eb4b8130d89526bfdb69385c5ebc8071d16e8ed54d602c11d6ebc8e58d2f7271dafbca26a32353bd7264372d962f32d0f)
(br 101
(pk 5 22 0x3cfc5466a7cce0dd4a6442de0f26d93a1b2ccb05eaa50575a6ef57a29675d8d2e1f)
(br 165
(pk 8 24 0x529de550049a8e8a28320605d94ec17f117bcc0246394a20105d68bc0b8bcbb14a5ef00daa3cbd7e807e7ef82e464597821dbe9c8ce8f77be86cea8af16f11658084c7d3b4b51774f876b4d5de8f991a90e96623ba5f94399ad9953e877477477454b26b98780617789f659bbe5709a551eddd30ec3b05e2d14784d0af5fa0b30e7d994325201ef45009d85442fa3b464d5a12c105cc443eea54219378c7bca23d64988d3895a258a9c26f104c08bd64457288b94804a7513fdc821912b1df70e61ca5afe9e3ba6ccfa0f21ef0ffa51a9d9f5abd7)
(pk 9 33 0x2e1e48b9ae5417d75ce2dc63652cb8e6a5f292ad41b122d773c4ec425f1de755db204e2fd74182ffa2f9ae444355da8848ef1b399184a29aa0df454765fe218e353243cef9c39cacd066505f059a093bcef1b0135957d7940c1c6a54cfde77d02bd59b37d51091d805471cc3b78d99b9ae6b8bfcc597353b5f04fa7217dad072d8544a65234ba288e23b7457138fa955e9ba6f7a8848eef50fafdd2f7ef5c3eb27316e688f5525ed85b66587c7fb223646a701088ae77579b37ec5cef25e2a1d53951cb69ad6c62f6888c4906762325d1091cbca977d350ab069451b3372682b377517ce9a2e1f4bbed9795945ff378f1c5f09798c7d1cd48d5e8a839675a6a94ba019511e6e2bb29fffded325d1093c4ec2a1671cba0d837446d3b232f9a886f2a5ecc98baa200a0aa352b7425ae3b60939c082df5e277cbc35cea425b3ec37ef06c7d1c8d5e653ba6ed67b44a9544a5d31d9ab79b78ef7360a0b4d05555a250c329f26c9ba66ad143fdaa9d5e123b6ba90768da61f6b9a8098914b4849a16af0917cec96ee21a704bdfb4a85c2f78b751d2ea708f7962526ade69a9ceafd70f))))
(br 186
(br 105
(pk 8 35 0x1e484344a51b9b4ba66d722e0d96b9b766bfd17cfdba0da2de41fad05ad809e5192e6e144dac3947e48db5f4c8b05b056ecb4dd4a250cae77ce3f6ec8f482e8bad08b3dc74dc0582a9416eec652699725d47bc0ab443266de5726596465b2eb5120eb06416064856cb4dce65277230056f8b9ca5cc7d5cee60aae7073380fa1b1bfe7b8416f5c72321696b1225891a6191b328bb744832e026f96ca417297777ae58ce39fa942ab8ed41b77b1a1033c71f91c4743ae0b948fcd573b98f835d344c38443a25739cc0b8d44f2ddeb4be513f4b825481f5aee05dd5de5f5cbc52e03ae1e336cf3b34c97bd6b83c7673636b37ddebd4be779f8045c6d1a75c277a731d9e4ff3eaa3b99b4ddac1f4b0cb76b4769b)
(br 119
(pk 8 23 0x6f4d52eaf40ea2d60b1bd37a75bb968e1daa92fbf1ad4cfabe22c5c4703538933fcf7880896e66a6aecbcd985d4ad6360186add84d9e3ea27e1b1a81578ef785f7d0cb3cd472a4e698d94ed6523e52a117d3d29213a9f4cf3f15dad6b24f4e25fc3897e0a4ba5de92c47fa3a9fae4014a403910f06e5aaf7ec3a7e0b5cd55be1f8d9855058dbde7e0342fdbc4055fe463134b789161b7985d9e930489d471cdba6133a1dccb34c7faff00f9e1550ef11d6eddf44b93b5299e7ea984796d4473abc476e38fd4aa2976789c743966a09bbca187d868e3b0f358ffce9)
(br 161
(pk 7 18 0x2d1a888f9e6ec8e3caae99dc471b37416499fcb35228a327a7e44623479dbbd9e6af33722a8cc9039e5bbde94fde970d8f815889f876ba12e387c0fa8c5ef4c86e943e24967edd0c9d4f1a1349a946cc8f9309855169c93cf29e5c8c3f7705a65be1c78aa53f3a8ed729301a5c8c369be3)
(br 113
(pk 5 12 0x24ebfc8eebe66c77470eed85c048c36a297)
(pk 9 34 0x2ab721b82d7385e1b1a4014dbe4d2d47e77121ce69f57231fe0b3aae5c39b5baa5f32f8cb4e2d0fc4ae87ea45cc9ccdcdc773a1faaa037ee66cea65d676554543b170ed1cf3de96358b74e5a33f79f80d550d8d4b65d5282c77a42e3fdc71f06ba4047e9bad0fb7ca56ecdf0116236771d99b79b983c3caaf0057999b369754ba4a57d1f09836e73209e5d3e5f233b9a62b729a4e637e948b3bed8ed441f0b0ecee969367916b90ae3e22c9c7877a43becce6a27e295cc3efaa20fef0fc54ac0d8916c3f470d9ab3367ec499cab16ee4b255ea4065380e726919094778380f92bc8e71cfcb9130104b50e65cb4337387ee384fb634eec4a0c8da5c04d42c66c7d865f46d2e772b3e9ab3c2e3fef0fc253eaf450d96d546a39045370e4ff7fc9b4faaae3a0e0b7d3509a89f9b424be774b86759e20b7c9ab9485c04eaf4879c22b60ba5ee39a19a4cd92f390258f3f09a64ac9517d3ba5dc72f80bf60315416336d41f39f294e313439b9fbdb127a4cd959bb5534848ad1cea760f8361b31dcc9b59b3a8fde2b9cb109a4d3fa4bef2a2125a238c9e22f455388fdeb9529aae85a1f3c7767e5f0149a5c3696aa9ab991e3)))))
(br 90
(br 218
(pk 8 27 0xc6e65a1da71d936aa8ac4bad1f108eae5bd3987d4a7569922d8d278a04f676c0b3be9874c45a1d96dd33bc4229f65ef326d1e7753a2aaa3363eaf238b874ef1f55549dfe43905c3c3e0fb36314b9466e120fd7907ba8f1d351a61f2b459643f32a72891e28129b95c0e6f5de93f23eb361b0b8e9a85ece419a9d95e9319b9920e89a8499fc4de99b7ede46297590bd4a6b8f4a0dbafa00ade8ebc51e2561a6f155ea50fbc865a49706c4e132339bea94165f57de765e52a75c83f3212528bdbe22c6204ecda4e3157f7949b72ee6de6aacd)
(br 120
(pk 6 26 0x5889d1cfb0bbe82c261f3757d5f79c97be73dd4a1929cc58607a110dc9b40f7303fd58579795e52c56186485a572decc81e242f)
(pk 9 24 0x12c3e567e9abfc8f7d93bc8b7e4165f3c96ed2e46c7f5160547c459fd91e27e839335725d4e428349de6cbd5e459abb363bde4bc57f824548d44a5a6c66ae97b920cc477a584c9703fd1f9f409a83f0677f920746179e3a641d1622e28f1470fd241bf622f4b5df1cef3973039ded5c45c53f7a60f90bc43cb3978d9f47e835391625008fcda47e445859ccf23f232383d4e8a73157f69a435e9271fefa212f3cd5296abfbcfbcd8effb979e51fe23ba92c8d88b59d269314b99b7507c1fef1ded82b3b39a6b4c1b28b36d2dd8eec9d0e0e59f9c23a0d4e66cd5de3fb0f3f603979de431e693120cee028f23bc46fc78fecfcf11ff99162e51779694ae597c50bf66884c2445bb9146fcefdefd3ca459d8361f172c86de252f34fa3c3e07c522a2e4e789175e4b971274598fbd0652f2ded388bdb07cf2ad52932762aa1f4466c4bca9c45897a3a7d4eb2b952aab8c7ede2efface29fec5d228fd11d26f20b2fb7a01d3424ce36973babc0ffde98477ed5fdef211c37ff5f3b2f22de527736273285acd91c5c13cb9dfb6f3733925bbd26676ec0b77a2c2e33c7bca47a1016d9d)))
(br 160
(pk 9 30 0x87e28b01166fe729ddb6670050e565efa1bf5ea6b8efe23e256b26cefa7116d5e42187c8b4ddad6507bd7caf3212f3ae5ad355e42971e49f9b0771f47a9d340152741fe9162df979abc2e72673ee5e4787de50765eb9dd885affb09955c8b2390a699d97c79dc064cf2b5c2b4da5a6b6c5b177991f2725e4ca4d35ae1e4277b510dcbc9e2157ea2c5e14e1e97f5b6bce177970e6765efd85697075c90a4c4889c79c9f7a1cdfe147c5fb4b3edca4cfbbbe51dff5e6f76f4cadb0ba4e424b78b55543bf95bb54c574b555a4ca936f5b37ea057abf3d98a45a71ea514bdf14af45b7a122d2bfdd9bc565aea2bd4bf9e0aa377ca969a6bb3b873cbde270ac3cd71de932983722ae45ef4f2b4c1fe9ef8f83e2a8eceea2d2d5557990b6d9efd85f8e5eafd85ccbe4e15cce8b3cbbb3e805079d05df54e776ed1e11fe200afd8495b76ef5ea6acbc2ee3be89d7242df)
(br 202
(br 192
(pk 9 31 0x6be9a4d5e6ac151e66d3225632d6b26d4e6331dce5ca3e1584a395cbf6676b7d5b6b9a9d871f5dbb77bc59799b2d1dd14c99c9b47a9c3e6bb2f396862a773bbdb941cb4fcd6ca3aebfd3233a46a1ce9579dc247beb698f2a8f785ed619e399de28347189b401582cbc2fae1c9d8f775623b5fa19aba5e07d4748ecd5c7fa9d7f82c1dad9c9cd48d32b463bd475c01582f340e23a92db22f13361f05a3c5a76a72f848782523c8cf74b854ce57a4d3ace7370ef961ecf2d9480b1a4cee6abfc2a6bbdc0f7334c2c7beb34d36291f1189b204bcfef0587dff7d230bd73bddd0ca21e8e3b07c4cd1c733d2f4b0534d7671d7df3b3ce0cd9349ab897b8edefed8247bd103d4ecf33a6b5c32d30fa392f0879157a81d37498ed085fe3802ae5814209dc8c2f3cacfd735d9079cd97bebf612df)
(br 135
(pk 8 28 0x49cce2ae5fecff200a9ca458c4f34af28f837441f51b2513fca3c72ca31eefda5e8a990ac8e1e3c98eb08e5fecd85727f36d9a9d99e93916f135733affe6cef59cbc9767a3d2c8e676db740494ef77958aa6a256194a7d151e130c8487cf2e37ed1d4e673ab0050946fc67d633676f3f452f9412cd8ec3bf32966493b21deb03fe58a59d316a5abc979161753802bf61e0fe787face5e7d791d916ce7235bdde60123b5d17ec7667f930c3f5c0cbdd4ed6df)
(pk 8 31 0x6b3dce6a7096f99c091b07a6eddfd9b7e48b05ff4174701fe5790bf89aef21718858fbe51be7bc19e5dd0dfb6c0b7d45a7c796fa6a3c1e3622dab8c65b8d354bebb76a9bfeb2a21b3060d7ff948535b64599c326fa3862a22e295bf9e7ecfaf7f123c3ecf4dcbfbc36cf098ae5f012aeefd7fa4ef541de4cef15e71e39eb2538245a7380bcf5951766bfddf9172ceffd90b2f0fa36f12dbfe934dd1e8315a38ed643cf2d785c24e479078d8ace612990b6cbc4da2a82c8b03f5c20b748d3e2b26d15e51eaf53f788b6ae9a5910c1919ab78b76992dd22d1e2e11bdd4e5aa46bf965c590f538ed9f379385678ebf984bb26d06f8d4126d3ea7216d8c5acceaf0ca6f7bcd9b1834ec666d34761217b9)))
(br 210
(br 82
(pk 8 28 0x2bc69baa7d15a60683994b5825b35d9f4b1bc4e6a76b1966a6e3481526bf912f5d552660cb607a16339bcfee891660a2c7cb1bfeb94f96a8be723945bdac6f673b99f4e734dd32420f122127d9cd31bff667c79e2fdab349cf166ccf12339dd24198c0a7d1ecf4b9dd48cf1d8f41a5e7a88ac71e4795bc9454139a9d358c1ef212052e2a6742fdf3b05a1e8e52ffae53e4db0512a9de273634d259d3f6059e8f7949c8b1bca4054ecf22de75c01c1b3c160245bca3c9b367910ff780d87cd286f2bfed6a7338657c478965ca2571c4b58d9fbc60deb94e8b05d9cd3971d01d2cf21a5)
(pk 9 28 0x3e9aefa2fb7b7dfb372bbf1926d1057829aca9b9de6fb5c96aacf5037d636b176734da364f1305bca3651e9b979556ba5d3e8ad6a74dc14cf56637cfd855266f8dfca5166c7d60f7a2cf28bea24e717b9ef56e41037eccd917b63cb458ca74d211bd2945354e8a1f52b5cdf526e539807343e424d8ac197940bad6f2d909cdbe2fc51bf370326faaa66d1d3515598e74a21770654a8a8635fbc842fad5147936d34dcef82a553e446bf1dff555072dbc5fb6b006fa835575cb6df2964416a26733633734ca9b8be8b5ca4b1dfe994326b9bba364a284a08654bfb3a0c83aed326d143ed673e3b90443e57891666cce9a1d7d52c6d59ac71de2be776ec051edf2da0e654dcce1f28cd7ed8c83a5af2882dcf9aa26f4fb7a06a547b592febf60b10e987d5ea7127ed9799b34e0de245b6d1406cf0ba4d649657ade98dd5fbeb96d3e7db2838ea2855ade3441bb1d2a6e33d783ec74e4796b1895648fd6ddbe84c45c18cb4e3a99127d2d6fe9))
(pk 8 25 0x5554e77788ac03832ae429af2cf23d9e339d3ba690a5cab9d4567679151b58d154ed30790b7ad61d1715a6859ac0bf5daef9c3fbc754ed660a8d55a28f0f8ecef0e9d92b3cc145a7a9e3351c28958ecd5aca3afa46f1df93c5e6ff34bcf7a6972864e4d5f106734f82c9b22d1e6ccffafaaacf6987d1c473bc88286833566c74676fd20baaecf07f1983373ceb0bd3273079a684488e8323c8dba6ba3bc8ac0d3d469794d6af272ff36307c90ecf4c8ed1e97339324ad34abd2906ef22c37ef279bfcbe8f354d2131)))))))
(br 90
(br 162
(br 164
(pk 7 23 0x13c991d5cd26bec6a2254d13ce62e6982c5e8ac4a83fa124b81350fa3c52ad69a4c24ca0f05a8a5c6c0f86d1e29353cb4e6bea0a739f709a29b425f51e026a9312a7d44ecef06c5ce98273698ecca121b517941c2e57126b4550a9a95f73a896c9e2df21216f9d331c507e9)
(br 171
(pk 7 21 0xeaaa96bed1297bcc388694defaaa92fef094d1f32857b9268583c59972e4dabc2b4d8a2d1d0905bea5d5e95d3006c9aabdde5a1f79514ab2cfd52a0d2ea46f07a946fd3d20fb4f9)
(br 185
(pk 8 27 0x259d5978f83e9c56f22551cbef2c39708739f95e56be34428f0cb0ca496ce2b37a2a784af24216087a70f46087472da74b94cd12d3c1ec388ed49f2908bc9bcb427a9736199ebc732311a7d90173452b22f26c17c51185e8e1f05654621e883d287c849ede3f865b452d4470f13ebdf69e0f15c04877d088649b0fa28ad2c4a4213c5eb564da55bca1ea558c976f6509685262b4737abc9b234dcd566e423a57d058aa22d2becb36b74db6a2526a3987794ce6f5cac9d2592a83e30999d26af234fe9)
(pk 8 40 0x2521b97662f4be9afa2c401172d3fbfe6cd2a61de56e99c471ec33ecc8c526da7265cf666afa74f2e30eb9bc818dcbc1cd180abd9a6213a7a1fe6d2a5c22b9930554a56ea39f94d4374f848ffa65a676307a91bc847c297cdcb1e926968ad2add7979404d9a952efa5f630dc3a968d0ded2386e6f7f2accf26d2767d9365ce992e3e1da8b988ed426c82c062b658d9a864d6d4babcd4b38c6d5f05a9df7098ae4239352fbca73a0cee97736aabbf49db6fdb75e6d5d5ea070c5563fc526d732606e2f2d1764bc9b2ade66d18e9a7de5090f41b3a73ee4cd4da4db4d8cab4babc16f287afa9f09ecd2ad234e4dbc3eca4f))))
(br 186
(br 120
(pk 8 26 0x23b873208b51d2713b49aa739cc7cc39942b5291f9b392c30ed48772677d385b4526ded4e7250f9b4ca0fb917f86d9d26f100561a739c926ce66d75615ef41d1fad27be9df37387d30997c8da41eecc473b0ee9eaa13ebdd49bf7e14ad5c91a73bbf19eaa36e99d58b69b5fe0f125397d260b1fbc4ee6a6d27919363b1a8bfa63b9fbe8b6aa2d974dc164d9a69e460e53b29e28d31cb26ce5ccc8b425cc6d66034e1048dcd879e941b1f9aa4cea2d122ddc9265f1fd542dfdbb30f8d660b1ffd39846ce7621d2fe2990b3a513f93c92e3c4aa516c53ddba0b0f9183b7fecd2eef002b501ffb63a156cd68da1)
(br 116
(pk 7 26 0x1f6589c925200a17b29f25811fbc4748b2309a4c461b5f3bd2e5c1f55a29a817b2ee7edde934ba8a12cb98ff804eaff058542e557bca677279de8c3a8e931f97cdea2e9ca70ecb8f)
(br 104
(pk 7 27 0xfe21ddc2adb0b82cce0263ef513363a26f4ae499755ce469721278749e93aa68750297c2ec89ee933ec8ca6f2c652750ee282742150ff72c0a1058c9bb392f3ec1cfb3fa70ecb2e436c67323279b5474c1ff8f7a3f9f59cb42edda3c0436b90b45fbc7f2d3365314ecd87f817dd227bcb502fe2deae4f122dde8e7e0fcae774ba586c8f4f421f67ee63e39d9)
(pk 9 26 0x20fa6aaadfa4c97bda255ce19634bb383c7195fe53cdd0b9f8c4fe3e33dc96c1baaa4ddeb4d3750b52cd31dd6f0e520c56f95c96d551f2fa4c8ec812cee483684b20aff2254bf8fc9ec6177897d274416d79f8ac4a2bb76960b3431e2b6e749aaaecccd86dde5b4d8fe4fa72ccc9a49b3a0c86c7fa266dbd78837752653610dcd389bc61fce777e354789cc7a43ad5425e29eef1bdaf1d99b5390b4c77b94bbbf19baa82e3fef6937a3ee977ccae47ef13b909fda66b8c0096c866572ddcb33a7c4a153b9aaaaef1b1f2aaf109d45a49edebbceaa77246ea15594ee63364f77bc5bd499a9dce60d8fd9473cd8cc6f30d52c56af3aadbcd1ede9fa5abcb7721b06f4d7f95fe28e3e632989eb9e1c745aa421f3353b2e5a6eac3393c325b291ff21dd13c5c907dcd3255c5))))
(br 218
(br 120
(pk 8 24 0x2e436b5d9aff0b9fc9b1df906f2f04f8825bce679ef2e5d4cbc7c1269b727cae43e756f59796d28f2b476cbc13e20fba8dfa60bdcc6f72f7949785e635a673e1f04a553ae47e3af147abd9784cc8c134c3e7fde8ffcbbf53b2f5543ce5661ca00a72691bd820dde73eb38f74bcb7f9786e37bcc13b8fad3bebc1276379dd725b2fa4de34a1787578e0b983fc6d5e7f47b4ae5bd4d836ef47aaa966d696f572970fcc958fb720ff78e9885b3b0f0560278378be958fb4f493cbe733b8ee755af68641b9d9e2fa838aa747012dcc9d38ed979193da61ff661f091fd7fbb82c83ef228da1)
(br 156
(pk 7 28 0x11a1ca2fb44b60d0e45ac8ec2624b0c8b594641cba789e845319b0b1650e5f179af29bc2bc76af45708c1a5d4e9f12ba8795653e9118926cef1f1de9ed2d46a1fb9478af21378ae55a5e0c8b4787c9b09538a4edfca73a2dd3)
(br 174
(pk 9 32 0x3c85b1b65e4397d8c5717cd5bd21e2943ef3bd2f9a65f7384a5c3baf390ecbdfcd4b27f838f8fe33706773782de425183963c7f4daaa3b97c3e962baaa7e0927e464d7f632d4bf7987795bd0b7de723364a1ed39060f86ddc16aa95eb523139c27231b21d67bc77cda70f4eff11172e66fb30fc36efb902b87e6a9fbd1e771dfc5dfae49bf24dea307c6c22f9cdeaaa5c3c1b06fc82c1b22e9106c48bbf41c8724a827dc276e84cbe2ff89068d1fa6134ea7eee6f26d554191a3cd54e9719b473b2886cbe96772b29d4a81c6ef684d7384433bd128ac52ee7eec39d58de54f897de3e6f1dec81f77f1350fe83ef26f8b1d155446f12f8918e583eeeb4475915b19bcb4d424eee64d5382ab49b4887cdd09c945fef64483461de6b99551ce32aa56cd88c0bf123aaa8f2dd319b1c9da781395bbc4a630db3615a788ec64fb2462ca3128fdba1145619484d729f4ba3c3ea70f16b5297cbc477a48f699d)
(pk 8 28 0x1139cbad5cac9c83be55d5e83c2e125f1da28ae5cd1238303d550f9cc6c73ef34b534a6c967469e90fbc91a641e4249a7bbe3cf33516cbc2f5551e8326c7e41f79deab0e4458dbbd1c27d3a1c29b2fb908853f2836de14e9a0c7e9f11d0e4d9bc22b97506ca5a68f41936f2ae69483794ba6ec6f9de55c9bc69d114eaa4d84d90fb61a9cde836f7f726d553a93d68ef1d5085cbe393b8c35236831f62f9a6f08ae6297233ae4c6a73af7a2c13cbc39238d9ba7bbc90e35aec67529569a598a4391df7aea1bf29de3bf668710f0640ede3e4b538bb26cb9c9e9a2ecd5e0dcc6985cc36999ca61126c39795cd146c7e1789b97a585e8a463f755391c8741c1caa99ce8dea72ff473b7f))))
(br 210
(br 156
(pk 8 29 0x1e65a0d41634f8946fd383d3452fe2d39d9268592ecd8a7834f09eaa66d114c9725cd2cd8f92f37a820b07b4c761327a0d44dffa07890fdebd5ea829ce154b8320e9c76db6f457079df2e0b3ea5d164d926df1be0425a6be37c5ca71da893c4a2b82dde8496154b25d3a5db66cc764bcc3844577f1282c04df2612b926a6d8144587b4c67d21272d370dca5bd2480936179bde66d39ddf9d137422b33a68e82d48b4d3ec6122fa4f336ef8f)
(br 120
(pk 7 25 0x48814aa81b12563d5fe656f5df8361ea1398ead72aaf9125f51c67f105aeb79c24caa72939936991d9de0d4a4379d72490db055e770117a0b2f979d36750e5736138947ef133bc8ff55f285a1f5cbda3aa39366989c11d5de9bbb349a110cc9727660bcf8982af1d86e015bc0ac230641a484e8e93be9d59cc8fa70f)
(br 76
(pk 5 15 0x1fbbe8489ee600a8ade0e37eef4ce33a3883b3defd9f4e9e4fcdeb4a6cefa7)
(br 174
(pk 9 33 0xfe6f26c240564f30605a79cfe27c783e049b2e4d956259652f7c262df2aabf60fb792cdf061fe5d10ae97cbc41cd0f0be0b9a83016eecf793e7f2992c4af2969bd643fef48becce9de125aca3184efd8bd7bf2c45b2f522f7d3d43ec64bc6f47797f5549b1bc2b061165326ce90612b21e1d0b1b1bddf86f7f1b144a4e9bbfbd2ac221553836165a1224f29907cbcfb84eee14d14a54426f283cfca2a72d4dd32c6af47566e44d2fa7aa73bbf0ebbbca5587536f20b5546d06096f4cab2b90055105b783c7e7dc16bf9172de4eea09f7099cc172e1393f4cf28320c1eb2a5ef7ed9785a3e531f84f49e4ec4f0b6531dc7c43f91da822505c1c4d22ddc4e14e5c4bfca4b8780af3b2f305bc9a8e4def288ed414d4e73bc1979ce6363b8be531db769b04ce87f1e5179d3e214c9a29cb1342c4acbe88e84c57289494f3e19089bcb5cc244fcbc1997d558c564d845c1d2d8c56835cbb8763cef25dbf17a43b2f14cab5545709a3c7c39cb9dcdeb2c64915a8a0cec132ee3dc7e68653cc1b9c976512e5d739c926dfbbe708a6e12b92dde8eede538788f44ef7eeaa55eec5b05aaa970792c7c9b1b11d6493ef54ba59b)
(br 172
(pk 7 23 0x1a4be4f9d86c2b0f9e78cfdcedfc3ff661b4cc511dcdbc7f1dae5fb41c36842d45ae4d999b23a9c04e6fdd28e7dec36d8b579d1dbb0a9dd5e9b926765e70fad7f69182b7c45acda9d14af27b99451627f7f94a21e1381f7f1fde2772b377a4dd87916691b08ede85de28b79dc1f6427171bc79bfb984b4ae57fbc5de7dc275153f94d)
(pk 9 42 0x1550fbc9836474a52bdbb3bbc92c6f4752990f44ea9130ec63b1d5dc83f925cb876a23fa717ff9f5641ca76bb6514e8bbce259303addc9c1d4e4bcfb92548bd593defaf38919a295d53629e4fca698925c75771f24dbc75aa8c735a71e0fa12f391629aaa4d849474d6493774f87c08e416998c936cc37ee6d164dfa5d5ea449b7ab4f59abce2f47d92fbd455e73acb217be0bfe883be8b7ab5e74f532bdf26cd9cdc0a6ae6f79429b989ad98f82e531e0566a29cc3e6ae9ebe49b551b7f0c69464c5326fd48b19b325e512a8d8945614f769706ebc761567a86fc26aac1c7e42024d4d82e3e7737a5b26d554bd38ea251d4f9f72787c26c0aa78f12e1b27cd3b9ab9f753891378fb88b1b55bf8e34c19ce0ff7e13e5e125bc9b538a793a5fd83aa383e4581e958c75d33573ab1d7c9e6a564cbd3659657f5555edc88b2694e631f5cbca2597329e509bc04971e0da6dfcf3fb4e70a6f2d5412292053838264d2990d3853aa86cdeb66f29bdfd724726d1e9cefd9d09c2fde398791e3aa9ac83f0709bcf89dfbcd9b))))))
(br 161
(pk 4 8 0x12d061fef0b84a9d1ed3)
(br 202
(br 100
(pk 7 29 0x5655403b365f3b80a5cb476730d8e34963f64dd6747a9fea4c55d06ab06fbf5fe59f10764a7da64a73a286cea73418fcdf69bbf4bcb267fd92ea2555defd87f4aff288ed64fe64833361e83e97ae42f698ff1821cbe66c36461e9ce83ef9a15ed8cf3cd459062ef3)
(pk 9 30 0x33b3653b19368a75788aeaf5123ef799066a41c2b15de4be8ff153a59188b17f2f2da775154ddb36831f6622bbc7bfe946bc1597fc5325550bc75cbe28e67d77919abaff4f970b24f6ed6cefaab0d4a534515533be9d5ef381c22c4f2985378b36effeaf3bcd553575fecbc2e683ffaeffd84d2ff8a3d2c5712b76c3fafd946c87f4e4d29aff798489a9e9905848ae2f54e8f66c3c5396ac9fdc866d37512d398aa5f3509597947936aaae507f4ec353364d5bdf2622ddfb6578b877d2ae42e3f3ca2d5e3e46aa9368f419f616b3656b293453563789553ab749e9f1f809166af333bcb196a2bc6884e92cb48f4770a96ac82d3d66fd6979936fdaaadd4b7668f57a0cbe9749d7f918ff6d85f4c6997cee834cdfd9398d47cc69e70584adf8d876357942b49c77fa3edd387831ee5f750ad2f39bf68a44ad2aa670cb0d4b3724cc4b94d8768ae622d2cc80507e467528bc01b95e73ba0e9caa936f22cc3e39f9497aff18e98761edf29de6f2ecc0f52a2a3c3d16b999bef6d84ae4cbc1e7ebfcd326ab))
(br 100
(pk 7 22 0x1dbf933f4be7747945df646f92979eff02faab39de1fc608dfc57ef9a20dbe6f51632e5e6c26b993d15cd807178fe3e2ae1e6f8c6fede1e8df257ede63b7526c1c9b062547936aaa64160bf199cdf7f5cb4dbd79907e50f41f2641983cdf899b)
(br 120
(pk 6 20 0x130647d55dfa5936155a0bcb1f97c16467726dd985ed3f226c945b4e7918dfe26d554dceaa73b19c2518ad29698029bc9b930ee6441f79e7c43ee65ca3d550f)
(br 204
(pk 4 11 0x3f8fbeb4c761207f6666d7fb6c7ea7)
(br 164
(pk 5 15 0x7f8142bf41fefd48a7383fe6831de6965f70a7cd837e760f5fe17)
(br 156
(pk 7 41 0x7796d825f3ee6cdfc8757aa084c2a2b8377e2aa6ea715c4add8a6024d9f0efaf158a6dda7ad0926d2c5bde87d9a8c5515a7c5312b7add84936036572578f8a49e73088653e558eddfae52c1f6f53cb82bfb34f396f7ba63f858a2cbf7ba44d5ffde1e796f496a9bbe88b88c165adda5abdf63c4641d442aa77f69a7c252c9b5c9bc1e741fdb137eb5)
(br 87
(pk 8 30 0xed2e8a0f4ca59dd1e4d81e370ed389456d33cad5bf17a6e0359c9a9c562527e0ac9debf34f7c5c51578fdfd14be2b1285c02a4e77cbc0f9f7985217f9fc9f92cdbf608d66fa9ebfac907bbf4faaa964d87ca629579cc3e3b2d49d82d29b8a6ab3ee37943d265f5bc6fb90e89107f59b0a47f3b31f63583d45db1a4e16c75de9729d9078a6293e69bde513d687a7d1dd332f66c23bd)
(pk 9 32 0xfcdecd3e97096d9182c2eb9d5e279e9cb47f3a554e343faf5e50fe4e6f0cef4526f51e3ab269c531fd18ad5ef29bd2e1f85d2c530f8093683b3de337a44d14cbe8f419df7a1fca61576ef03e9641e0feb3665e2f1bf19b730b83fe56d9bd14eff146ca5e0737b3e9e65e7f1dff51ee1d06f29bf7b1425c7dfcb948d27399decd936bd1e3a14f4a9c833ebf85b1f0ba3de6de9e33614e6d7a0ff9439bfa73aff6d9f749d03a655509690ba7c5e26abc7ede9af7aff4c9367cab39a4ef2a078ae6d941038069c8de4a0e20752a73a297321c41d956cd37bfbca66d5ec99a4feb26a55b196ae7b90af3ba8b2c99347729ae77a2b197cdfaaf4e655e99de171f8f41d479075506eab6d936a793357d094fb487a6e8dfaff1fb2f19bb957a760be7e29aaa2b6933697f51e32f66ecbcd06dd0bb9b49aff0f)))))))))))))
(br 186
(br 120
(pk 9 30 0xbb582cbe3f212941d1e0f8ac6351d372fcc9dcd647a54517d1e77ff69d69eef1554ee5b4dc3f52dd6ec161e99f4e77e74030f010d81df8f3c91f4e47a5234502cced71f909d41fd3ac5ad7554fe2b5ff2827d55a5691a2981694ee8f4e736abdf47fa611d2e774f4982c5abef29b8fd4a1feb23b235c3d456b5fe7f7235b4a94368aeffcad315aca6c24120190919ff594a649e5f1aa9d9e8f4997cea8a1bad1f4360942b416472c392b69826c94e9b1f94edd825dd2c123632859362d393a60da104d925c51690eb83f2e0d810490a59c926c323fb923f2282b92177e3e8a5f230c8ac9b4706e3e8183625682d5e4f04abfacd70f06c7cf2d7d99d98982684d633aff79a4fc8f35c6c114f210782e4c4b5b66abd0c07f5a14c83f721b066bddf86ed2520fb59ac0c1f6b77eb9d1c847e4f2feb8be3f1089aa9ae4f0f2bf4c12aa9594ad69b07ec805)
(pk 9 32 0x9e9f75bbf54d0752994d6048fecba1fd3ed29c398dfdc97e64f75d5e3e387d6060904b5cf6e41f5a6b1f55e3f3d2d1d4b6d93d82aff54ddf80fca13d6b57e90d9a908fc787f02ecfe7a3e176b80c7537d65b1447a157b5d8d65b69929cac15dfa7380d1c6b82eb904e92380c7c767b4e0f84a3c3fc7a61ed26e2e754fb4f5c23cf99f453727f9ae4d7d6c88029d0d9417463fd793f1e36d82b3c0621cb14c2a1ebebbc6eaa3cf5c535a2d39a65224b55ee3bfa3d41099aa59d52ed745336756fa1ab05df58d7b51e6a756e3b75b67f5affaca7856b26cd2d2ed74525e6a0144fa72bdf7194f3e14c2e1305a7fbc5044eb09ff7ca29b900cee75293c96b6357884a51fe663c8885a8076572ef4709049ef28ae22e0eee5cc52122c7a5ac91c8fef6b8878eaa9f82455b5cfdf54e0371c3bf43479aa7a7d72e1f2f1f6734b59aaff6db2f0c97de5578f296932db8e12c0aee3bf99afcad2253f348da6eddb5769e9f7bc8e3e9abcb3c534d285d4e9b34c3284b3f4a95de4599c7c0b7f211d38e43ae6b9ba3cb4be35ce9abbd668988b923994568f2d27a7c25551ffd0f))
(br 194
(br 58
(pk 8 25 0x189fc4e93ba5c0ba74cb1a8bbc75ae9b94629443c9f03b168a99a69a6af89ecd0fa3862ea9f789ab3df384d17eeb9dac22f2936670fa5ca5a5af641929f5dd66e1d915c93d2b41b0507f053231b641e07a3b7c4bcd6b9bcc147c6737f4c1e9e3faaa7e1e44e991c354711c05dfcb3b82afe27e98647e3b891f2cd11a706653ab1d14c7e99798a27ba5de3b1e4d867770aed75964582943554a67c77ddbbc3ad74f14a316d3d286655ca72b4c048eaa8aed7a23391e293d33cb88e29dea179aecd85bb2633460cf42e47d3f359dc384d39a63ba9596f89aaaa9dfc52243e69e926c577b5c3389456f9a4df6bb51bfdf83fe507d651f5fd)
(br 82
(pk 6 21 0x34c24ea9ea9d3eb96be9048f97c9e3fa38df32692791d69aea2745575c243c353b34123fa7b39449e33e9b5c1e278c66ab31dd553f0c49e3d)
(pk 9 26 0x1ae593f9d0f4d12d454793651a73ee98ca3e4d07e7a5aa7698927a70ed73fa2fd5274327afe8f26d4e8abe18e44d71934c532868f2d07d3d336a761b3d94b3d0d3c3d608c69e0932d91fe8882c56b2aa74129b6f1ae4fa8cd454b0f7e9f81dc0455db765f2d61b587a19088e91a8a2a3cd7eb78fd4e5582b31f967c79a8e0f80c8fce50549e56656db18b227d1e862beb42b0b32f3f17e3c8d14efa707a6bd54323fd64db7c57b3659c1057068e37b51f4f0d59eaa559361f53d068f2ace7bcd71e8ced73a2aa3f4e3ea3eb35c3e9ca38fa9d279e9826f191be8b8717d061dc9e8e839de263e0ceb2ab44751e0647dae8361bc8a65b4e0a9af46e5fdde3e0349a59b326d5edd80b3d1e6a9ba29ae163ac887a5f313e83e41ad4dc16559dcbe52567d3153aaa3a2987a1e5128bfac93cbe47bfcaab587aa25b0fed8dd011f6ecd32761a7d72b9d2ce3a7a88ce8eaf45079f85f191f81e5b5535f9450ae0c93dc8561ea6c2daa937a626c5b55b2295969bacceacd5a4ee1de4de3c97e583ed42baf3c9283eee3f6ec751e7f5a15c54f017e4c5bfe5)))
(br 72
(pk 4 7 0x3cad3abb4ddae366ce52f1)
(br 96
(pk 7 21 0x212d13fa1a9539c3725e0f89e2545aca315afe6294641d5d8ff940983fa09fa63e8b826b8889e278bd54125ad2ca79422b96b0f3cc83faaf356920dd544325f5c8ebad552aba68e3a988b90f099b88ef2b583ed2245da88c6c81f328642e1ea3d329301abc50d08229eb4165f6b456f86b8e47390f99d3ca2ac97df5de6f9a48e3e9b)
(br 116
(pk 0 0 0x0)
(br 180
(br 50
(pk 6 20 0x7679e629eb19e6a4533ccfc32b928e92d34891367a014213f328a6bd4329ca4bdb6311f03ec66351d86f2125ad341a7b2f28d939305f2906df06307f555)
(pk 9 28 0x1ac8e032908b0c511f9568f158c4e4a668fde4b683a3c2247fb995721f99d91513ab483255a39ac44a4cab98a29e953fccf35a2b3b2aa9e7e507e9f1c997cd14eaf2c0ab2939e7374c13cfde56454a479eb4865865ad34e5a44df0be9a726fac93c3dfd25f10d91635c96b6da64f3937d86b2a7a50be0ca28a77696b9c714da65b0c22d32d4e5794ea31fa039c39a78af282cca3f27f984f9ecd5937d5500a619ee2477692c90899c9ea793d4707e39c53ac36c8a7570c93abd3f94e4626509e9be1b83a501b18dffa5c68a6652c896082564ea6ad8e6aaa9df7b808837f28fcaccd5be8a73d3ecd0199ece729df37c028fb061b47a950725ec739414e9e00a670894a7d72c6c8b04839fac994af69124eaff4c7b73d393ca626fe0a1be9f69293573dcbc163e6927a6379188096a3c24ce4bf48ce9e3a4ca95be27d39c916683f65ba1ffd07f049a3f4527bca9d725ad337cce00acaeac1b83e137f35784bcb066ba79e9684551473573d289d094e53ab299a23a0feb4c1f6f83f641f673906f8146b31ac939d5d35a6724b9882c53f20dd56f5))
(pk 7 33 0x41964be2b6fa8a7e0cecddc831b1bf1f79c9780c1b1bf1d38fe23f07d147ed69b22c53632adf3848d73d179e0dbe4705053f5c367733655e0c564d8bd0aa0ec6f28ff8e4f4a64bcca14c6ffe9e5cf79bdc3b34f456b49dde35d8d8f73b8ac65660c3765ea2036ec16125591629b3c8f3a3f42f2721efb93e487f71f5643efdd82474e5399a67))))))))))))),
(br 143
(br 135
(br 169
(pk 9 28 0x18d2c0661c97de4b9523b1806247084b77c2a438c3b6154615507f42dcde3fe5b6ce29bfbe1f64ef3a33f998d56af4b2c676154244577ac3be823f0a9434dcaa1b84b74052762c264601db2aca095c5beb80ac6af67c80a2219f6c06d6af5f45708a3c74978b1b185186cd7e62eb6dbb3ec635f9a4cfc934f86c8d6cd61b63558db49eb15ffe110ec082ae20c927bca9a56598436c7323381bf94b73b3386d8f098d36c7a152485e6f7d6b159bdb7569653fc8c79eb738924c693e2ed90f282740dfbf58cfdb07bcc05de968c4399c2a3f7d4745e6da5a3c8c6cef04ed854b436c2934b04add3e1b38a33eefd8ae637ccd12a03797d6ee30dc92ef30d04db670990e4ddbca095d83c577c954cf9de611379370f7fe7c6761b23b30855ef418c8244c38c6ca99d31ebd7)
(br 109
(pk 8 31 0x135f71ba363198cf9e4197a778cc6d5324caa790d9e6a57d718c3d96d9c5ec131f1728077d1f90ffb5650641c6c328de3124bd5ce2454c48ed84cef33784e7244bf68dba257ab9b377a6e38d905e55261315cb49b2e4dd3f062ec6706fba392304ee541a6968907bc6c4621fe4a544a74fa99c3eb60cc6e46934dd5357a252d098e8fb9f61c5409a6e61c3effac8496cb42e6cdef854fbb755ef941c571d3f06e7b0b96822439ddf98d24973f3dae25a098ffd)
(pk 8 31 0x7c45b6725329a0b36ec854608886e714d392c28c7dccc5e9739541ba089265873f72bb265a18ba188f9edf5647da1556c46321f78f61c6230cd4c3280765ff12cb4ba6e4f6e80bbc8e5402fb2f24051e2a94b372cad84e587d5e91bdac8b77c2219832cc980b128aecc386537015044cec253a30e1e0ba15e551e5bfd46c8705ea6a524bdf964b9704497842725db85c95825bbee3f3092be454cf9a3236e1e33ee88f0ffa4d4b0896e0c55b0a82fa50c951b418ff18af4fb1e4f9318d985b3478ae57b356e26f6654b21f2c08671b418c84a75698c3389b18090eb74c96cee7c96366364df9246cc263fd2e04ffc192e4d350393db948e2ab224b57addf405505264dfadf8488aafb20de52afb3721c2a8c83d3e3b591dd7)))
(br 125
(br 117
(pk 6 19 0x44b695155de7fc650661cf6cf9f647e7bca82150dd64ac575784a5b75b62a8551357af682cce254a8e2647fe674ff977063073433d6fce47fa55f5ed15e0cb6ffcb9648733)
(br 114
(pk 7 26 0x31c78244c5d2c71a1244395bbef7c2b8f21c12ce15059ff0bc336518eeb35305c163f09acb6e5412b3deaf8d642bde08b51541133ec9a99c87554de5b2ccfa9ce92cee2a80c7e3ee3f9f0afe9a99c7dd92cc3edde563f28615154754e6ad0c0921dde15177c161a892d8ae1505889bc0b7b46195ce3a2ad78afb79ad7)
(pk 9 27 0x8f7b43b06dd2f3a5b2f39257c83155998abfa41cdc26797126a30eaaa7b56dec1b968e48e64895ef631121d16c01da9754e1bdba076efb742db73933fc8cc8c132d96fe60c89555c43d92a38905a18e2573e3d8f28ded31cacfa69573d31f9aaa3bccbbc2f0b98d0f67c77199f93e8e670fe9d8296af6447b730dcab2c7fe7dd71dc8cce3a4396adce25b35a50ee6aa79f16be4eb8b4eec5855baef57fb45aab234b9c4e696f3094d0f12eb5aa5bc8ad4aaf4ee67af19bfe8f098b6dd7d20e81ddf066b8c8377b5cd4b737058b4ce24192d9d0f612f26701cd67c686c8adc319f1d5d1ecd40383338bb25ea71d2cc4cc1bbdff169d53a394e724ee67199aa7c8e13096e8a8c17b0971a30376a7db74169661caf110ae077fcca6ba38230727dc923090f02aef4613088bb55553078eb223c899f716f3d767248384449f6c62bb39895bbea9a7c1216aa90eef06e779de253adb9903c492e0d8da90656970b43d2c87154ffac54a671d54cd58ccc0f03e5cd0b7e661e9a6a5896c626715024cea505a5cb6c65512ca827c8370dd3a151880c1fef86b6fff695055b64a36daf933c745c16247ec442e0f965b0951c562ccd0d1d9)))
(br 160
(br 169
(pk 8 21 0x254ee33498945759125dd3e592f7e4e3acbd4b72bfd0ece8f33b5547fb6cab1d00ea09753295dd04d85ccc5a543c2b9ba4a09f9113ca7c575bf7367dd97bb37edf49261130216537d67315d4149cfb9dfccd13e0ce796d26fa92759948eb2a09743708a649f80bde3bca0ca8ab32a98999fb2632ec2def6ea54373a399d84baf5c0f24e3aef0be849179098224afa9af2a1843be2bb9b766225530d7a43cb)
(br 186
(pk 2 1 0xdbef)
(br 173
(pk 8 23 0x13249aba4d9e81c431dc2acf8ad822e3b3e9b8ec65e2eee9cebfd537ed260b8dcb4c3cd27c56ddf35710c73b627cf241f4e0bef0ec1e01c33bbe110cb71633a4cf6fa77f24dd6f64c3ae056225554c12a7338adb37784daf2c591f16bbcef2c9bf2867d96c37759a074dd3fff26e093b5c9696fae40e43beae44c92b38cc64b08616fdbf715d79cf6b7e2ddf74b09b3fe98dabb2f0be105cb487590f0370f4928233872632c16792199fc3a91159dc573c99fca40e267dcf2fece1d24c39794af66b9ffcffdcb21e17db73)
(pk 9 34 0x173584e25ab91d95e2f2aeb2871244816c6e62180ba9ffcf615777c84dfd7b58aa971feaa924435bbf693bee54d5ec243a9d8b189298e0e33b75bbe12ecc5050e12627349cdd0b10e2e2aaaa494d41f6c12d9b7e6bf56bce1ee0ff46b7757aa720a5708710ecebce2abdaa50bdf5334baa72cb397bbc19d5e43b595e0b20796e1d8db945553b295ee205cf92d8540bff282934bb2664fa82af43e17eff283adfe78871ff6ef958b4c90b98c5efddfb41ef500e310ce632d6fdead79df4b6ef2b0430ef3c2a0b5fe31f20e7fd997ee93e771f3cc9db631a2e33fcf7a655e9ac58ac4c11125bbf4b7132ccb6177b22c5a69f75878c3f4577999c2f248ed3760ac984572183c97a08b7f66147498278b6d85dba9f15eb8cf0aa770996edc437796fac5bae55b77e8aa95f0a4edb26526ef61b2c5a69d))))
(br 165
(pk 9 26 0xd8dff4ff8c8374d9f26a7f164fa32a6170dc62c1ba35caef5282f1ea2ecf92c27be1d373cb66f1aad065bbe2a8e4de032d418a83719c9d90d6c83970cab746aef0a8e4550b84cf6fd6e994b246325b37b72a4dc42abea696cd526b70f4b7ea35197e877279ddd7448275e153d9adb813ed724653d8bab404d0d6c33edfeeb05ceaf166b5bbda3297a8c3b8551ea95128f0b36aaf414c25d1c69dc3d0bb580d2afb3713730bb8eeb495e63bcc87204d0d5f824782e730626ece2dd9c66db7ce835c9a892ad1c47a33da21a3c48cc162393317064789817bb9e49190e8f5b96d822196a4c09828335af0b69bbb8cbed4feb9a7b5c405890a96d370131ea8da8e4175a35635262d952ab341983198959b81b23b84ee9d8161b5045b3e933dfcf1fe2509bbc8747a1037062a90e4281cfb8bd4facbda9bbe847257d077d2a2c954573d5f08d8325db586e6d8916a0d8bb74af0b4980eb8b419121549a65ed3bd2a2ad05f56e80848b5d340dc9bf785e674ac0eff90b16121563cb71126ce723f3cd59075e710a85705eecf839b762df5dc9ba3a7)
(br 111
(pk 7 24 0x799ed9f05c49bcf6dc9e774b5f49ee3012118506b5acee724e22e4225726f2d8aadd066115b263be34c82ee62cec8156b121e162670f8ac8564b6e26368602c13ee9504e179459a0d747b6bc5e817128c46fb99fac1fdd4a80a0cabdb01e4f6bc5cab4fa0d1c77049c41e50c8e2ed7370b37b35)
(br 110
(pk 8 29 0x24b28cb4baa994309bcc1ec13da5abc97bda1120733c1e86c2b988245e772e8b9a8ab2240eb6ff815d6028f1597a79b908810ed5fbfc9dc8c56330dae4d6bc393fc5d1aa10f3bcd5694e13371ad93cdee7c6f236d84d64d5531f51890796b5bcdccd6089763d82477fcf2b661ded129dd4a77e838dd79cc01d3efda95ff129a42b2d653f7972123247dbf11f5e260f7745cd7f4047c46a711f3e2b3bd18f6a3730ad1cee766662d8da944ad75e2e85ef2cd2108caf1f5bc14dc1fb24f87c22634042f322e68f09803db9ad09754e9a249f0f07c2e0965597c996597b0b)
(pk 9 33 0x304b71e9926d78fba3103e3230cb99bc734f9254a5585e7d867acc19378a195f03cc83ded4ddfb9fbaac034fae4991f5e956f5da650395815d7b191b9c1c43907ae84735288742652acf63d092ce5d2acffad84c7c5b6e4b1f6351ff61dcdbdb6953059c4ad6465ca354b0a8c8b66e5baee10bcb661c69f06ec734d77432d87aff85eb724a38372eca0815c22f473db6b2d8da4c047c0dcd18be8652e1101419adccfba54f6c16b8ce2d6bb74a82ce6029e83cba5b4dcd78f0954193d76b4179061bb6c09574a9741b6a61a98d4ce326d97ae60db5c2f0f02d94874f90cca5fec6c7c92dd7d0115da827730fd40fe1094fb398d0ca1125dba077ceb9c7d3e1e97437ff83e6aeb7a51873f8730adae495178620dd9cba01d73341b83e161154e4cff8440382d3e8e67cdc1bc6614b686418c7046ac12f1af20318a311d54310f0cf875c0dd26b6647d1b99c627d0891d19e6dd345533d6f84b795264e4992df0eb8a9e78c43d4a9062f60919fbdbd2985c393d178b6ddfba69743cb70bf5b98bd9)))))))
(br 171
(br 135
(br 59
(pk 9 25 0x6112f0e68e4aac9b9111b79a6f62edb8dfebb15feaf3233857785738445b1b9ed324dfaa7a2d6f3bf0df60573c274ab74be414f60f5bf49957e4ae73664a4b4dff9e4f60de697616c37f6eb02093335912a86799ddf1b732b62d6f4f47c92aae8b445ebb176b9dff6a77a58bbc63666612b5b19a8083d329b0af675a5b169b3c6fa8b668642df2c5bbc7f82da95ee22dd6168445da91951d76578824abbf16797580d3495fabe8fbb7e33b71f10655498cded1c80a897c1e6996a8927b602b7e6af22d1f30e39619708e3fb8ba1f3449f96b7b06aef9c1e9385ccbfbc2f5603795bafaca879c2c3950c97deac7219eb329c42a8786bffe42eb9cbe7d8417787cde3333be8e50661778cf58661e179e668ff151e4be668cd660e325316d6db79082466b792c14dd9264c6616ae48a4d4407b599c3264646667144d70864cec5946df986ebb3430057fc8296365f52dd65ec6f17c6fa6072b53a19ebd7)
(br 52
(br 113
(pk 7 25 0x93afa5e2c221509d79c8d9e23171d389573c81a55062acb3ffdb2bc5584b0eda6a0d2ab43ab3f52897f5cc5beb6486bc58863a96388b98b9731797b3d9d64a56ff35df5296cf7e38a953243942abfc4349d2abceefd48beac14d590bfee0f)
(pk 9 27 0x3a7fa0e4609a4447af6c1e7b5b83ff46333ede12dd32de6bc336d2df75ce6c8d4a5f7d0e5522bce2d7d13eef9adaeaf3ebb61791c9cd63bffa855e51d0bc96544a9269b2a93ce6f12c5f0a69b66a03c30aafa8bc366332ad13bcbfaf646138bcbdfa3c93b79e5b75fe219de06c13ecc8ae9a0cd7f5d2d4899ce4e8652ac959ac97ee96033936f5c5723830af5a632eedc1e7b7d439e6c07a8273ac1f33169666b5b99c6edb05f13ac2e5b67a4c57adad16e095e32637b2504bac5e47a821f2d848cfb6034abea0c9b079acc817ad5b9b63e5cef935e460f9a7433284582c6634bc5a2f09c31ac27394b41a4d9e462dcaa0661fa832d42aa0c73f4399931cd094062fb23662abbcd4834c9559af6c83cc8d5ace8c6ab7bd7c586d2e1ac933984495701a728b331a1ea69aef6179c4d7a44d72e5892ff4156a0296cf034a4557529d9b38bff4066b6421805c52d9fb60910f52cf65665896e5f4ba59bd5e834b12d9a9f270c0dc35ed62bbead194b116d2caf9))
(br 66
(pk 9 29 0x4d9320764eff595ec65d6d99d2c32710416a5ba3a0c7c93835bc6f5bf0e0f936af6db040dc7d0c4d8cf8d2f2ca670c1fd336f5c7d93a543956e1c819ac8fbac1c2338bd94de5d173eb676da6427528e41f50ca54741b745b82339875af89b1b87278d4c8be377db20b341a55f25b6e1c1ab566895e5a0f01b8767cb30bd8b74726c3e5d5ea93a64b6d815a81541b65ff60e14ce18c1b3a6591792ac235b706ebe2cc7e619fff6bdb0e502fdb010aadcb100e5bee053029c8cfc589d27617432336e0caf713e87cd35c35fee14acb17a5ac896c979af4a179c41bfb4c36e0abf5b7c38becef326c39644ce3e2571a860668b5c9785ef3d33e87d4a2a356beb143252debc466bfaaf07be7635921f7eef36135edcbcf4a5b34739b6cf3bda97c2ad75916c7cbab71ab9b1ce2d840adeacfa44672bd21b78dfdf86ab56e4d97c8c5760818cf6498bdd0b775ec6bf410d9d4a936ecb8089b8b9652caf9)
(br 80
(br 182
(pk 8 29 0x30c99a8b36da6bcd649570bc06fa23714bb75843e5896eb08263400e431572e7b4cb6c7a62cde2fa30f975852e9d5c2087b5e81517886597b610f5728de670bedcbd408d77b6ebff2c2506eaf2ff0d2f9ecd71633aae05f7e5fe8c77e1ae23900159c412ff3163977f0f54991a69c5c3db95f2cb799168f4978467b24936dac443cf01a67af03519366342f5925897afd616dc1c1f0370d84511b36aeb25f24fd5eff15cd46cfbcaf457f6010410d03177160b95)
(pk 9 25 0x1ba4d46590f33c0d07419fb9570ffb177e844b66f0d39a2f674c87c83b2268bcbe83d730290c6f390679ab94371c9bcb6d70f9fe33bea6d6482a8444a1ffb833ebd85324ad735e4107a4e7b4bcd7dd1362557b6dacf655b028f4cf2d1d49c1e7b57a25e72d70d31836541cac2b255e7b231d7ab19f3dbbefa963deb99e8e9a39b7c587207ccb9b4aa0d9e0ab6457236bfa095b929bafa7b2da655ec886e7261ea3ed57671c61c9c42eec8d9ad0d6985586986ddb7ae01873f64e6b8352f19e03b712a6582b87616da0d2738dfe356b96b0d05efc2d7430deb7ac95e65d175c4f633b5d91378600e4cbf072c968825901ac977ec60d3dbf6c3092c9d76e6e80c9b36693962b25b7845a1549b090a962c3b72e9d04b843c5fe03b77edbb2a59678cebfa630dabcd2aff864bed697678358f5c1be4fba21854209fbdb41c573a1d9217c1b57))
(pk 8 26 0x16fc57e30af79df0672b9d81496252a1cb1764ef3ac3037c5eb04bad366a5786e938ea3c97a8a5e983e125f3531ac341973eb7b4725b340d594d356987bda5aafb71695db6330bc4a2d4716c4a2de30bd9c741f2d8e8d5d36b9c64192d712ddec1ce3256dc49860d864cbe7316325b99bbc04b4e217d918b26c57b7d659d330cd4b71f6b1d2d9a57834d4d7643caa4b894978489abbce28f5b8649b0896ddfb0d18e2558cfa6b9deae1798d0cb042098b1f4cb195edb5a5d35cd34d72982f633d919d641fcf0bcba976e007c32eb4d8b01ca86f991636eb2d36b237dc3e45999264cf83960d3dadc2f078abd6611226362cbe2507faec325963c0a5bffde651104c3f920799817cbd3d7)))))
(br 165
(br 139
(pk 8 32 0x5a42a50e70bd7236d956ed5f511d277ce78d3ee640bd6eda82b920b2c724bb11db3184d5d6edd49b6d272a998b6db61b870bdec992f4d70d132fb3169bf3925b421fedb2141c6e838cdff5bf54db61bcb67a55ae56b37ab9ecd4d99bcb6320dc3233378a91d9065c2d485f55ba0e978373e488fb4421327d90c3d356b43767836c8376bdc985865ab937595b94c5b6662edc97ff3ec44617fcef645eb3c5da82dd49d727b2d8416e50a82fe9841a2e08a4fda214bc04e425d90aadd72035a17286f691809658d1aa5bda47873411073b7569abe91b8861c5b6d94c36758176d9ed2ab796cf2d9a854d99c48ec880cf8dee66eae4048c3d2d91c655aab30c65d6113ecd53d01237fccefaa7c39ce7e60ab2d355e87a9f073db90a541a0246b95d)
(pk 9 27 0x20a711acd4c226c9843497965a1b222c7e482445696f82f32cae95647015255a736bd32dc8f5e25ad5798d7791b1617adce7340bcba1161b599f4dde2dc32a52d92f799562b8456b99aabc6e6b0e32cde4711f08aa4dfa8219b0e559b3092ead422eac9dc828455f725b9ac3212d541a58b6cd6b2b6179a6ce597790954588deceab34fcc5b7b441eb346f125968655574d32efbe49aad0c3adc310bedcb2a64194c85e7796437930682ab24658b5050c8bb0ab72ca594730dbafde2d3d33865941a2bbfe12445bbbe23b78655ac24755443b26159db086fa5ca4a0dedda92c9bf422653ceaf08202252411bc2f24119608bb3b36a9af32ad917abfaec17fa86ad6cf95e32ac86587eafa6593d775e799bc356577e19762cc9b08aa67ac778df2cf572a8576192ec66ca0bb1980b77d946e0aacb2630e3deb5286508ca43911bdff997d53ea185caf9cb70a68aa9eb585da6c892f0bc32f32adcf5c9b))
(br 110
(pk 8 25 0x575abd07d31fec0aefcd78679f787385dcb8bbb64149ed549b64d41177378c31996f5891deb5ccaf61add1e426f596db5d13be642534ccce6937fd2e127715de5351f33c1a9b3593e128b83e2c67fc836bc179349c39dd15c393bd015d9bd5b2f09ebc232e1aeb0336dccf6bce88ba034620e4247acbea26a99c33187cd5327749d927d2ff412f94d858af9a2db2730f)
(pk 9 30 0x9fc6ff96c5ac335c32c6956ee17d84bff6c655b75f594af5d11b39ba844beaaf681cfd0e68197d956ffb0c4bd95ed2db5d98edc7fc3fe0c259535720edc67a55a5b1f1745e4d985e52adb2c48e5d0bc327b3520c1e1ce00af2730c99d64833b57fdcf5ddb9872a8396ee60c9951cf7875c2ad65b359af0d5467b54b2ec0cb997a265ccd755f68d74b1766b6ef9cb65d3286875da7a8ad2c67732ebe48bb971059a6b9f3db8c636bdb7c90dcfb061136d1c67995ba7d4a5b4ab9bf1327db1ad3fc7c25464d8b7c2ba1797de4de0bcde065b61b1654ce430f842f08cc9f5830d5ff61e0fcf907f6593e5cb349b1f7ac5a1bbb883b73c6bda6f54df3a9532b25070cee70791936d6249fc62f4178b5e41f2cde5b176c3057e84f3ad4f8dd4a61c62d12d58d7a9adfa0c3d0bc8c9bc112de58ef9052dbdad35a4a8f8683f6d5c3d678cd8b1cb0d06b5ed7d963ead93b7467c64d8fdc9f58951f631761ab2594fa4bc2ff8e5df9df8a82a5661d7069b683ca8568c0df2639ad7445ec8460dcef7debd93dabcb45a21adf18322aaf43d3fe3e9735e7c41f7844f60d61aa6460f613929f5ce9319abd746fd3035dc249b6bb9))))
(br 101
(br 160
(pk 9 31 0x5be13290e0f027258c334e973189b58ac9a2a5d25fc9875e5a4bb16db54d4157977ea2af2add2fc2dc947fb1d38172b81279cbf619053925afa845bb1e4b94f2c7c79af4dac861970066e3fdde4787cb0ad38b5361311f4e130ad794fba539d0895fa6fa811af6e80a6e9740ea72fcb61b9d8333b1d57eb59308c784cc74ffcdc76b2134a97faf26010861a1349c23fc86b6c2a2524d7b597e128cb27248095770edb23cff5541e66797dc7909c7b6c925fca99e4965e4383c2ad69384e5c7b522957781df4ae785a1b3be077d5983b55d9206cc94f987df24bd590e39c5bf67ed1ff518b1752564221bbf643865274a96cb199dbfc8f1deb73bce96b9b7947a5444619df853e17969dfffd70914a9c58727c49130b28ebb7d15d84b190f2cba1926c76d42c9d8e4b54f8b634b793db2f6b2fc079dca804b49b0f97ed69561176ebebb9f461f2611d62cab89b4bfd99fe5c3db89b616ae0ff598874e5b9378c26308a995262a9df5867ba4bafcc30fb516e9ac811044fb590bccac5822632d8da97ed6a7d71acaabfb3)
(br 165
(pk 9 31 0x771de7d2a12130b72340fed1bf08342aad96ed4b72cddc6a576ea3c16ddc26397d9a956ea3c5530e11d64999a7c4684ecfa41c9a6c6b776e84fb34b15766c1308dd4a10534769f47bea0cb586230221af472ddf4c84c5513e04376ef9f473efa0c8c9bb0cd2124f742bb651bd68ca469fc3964730932ba09cab22a54f59e9f37936ff8de5dfa46dd77a713e5da77d45716cec9b0cc94ee4bfa6a324fe9985326a2a9f62ec9b4b19d913efb0c8aa4210442041420efadf8dc6b728ec328df69c2a23773ea5899f494337b08e9cee497d44b2a1db524c9af6a357a95155f4b66a2509847b33e8ed685d37a7df6962527e68bb2d810ccb75d12549f8f20e88954e975e4dc379620d976eaf6e9ba8410f24659c9279dbbeaf5e4bda38a6e8c52d3faba54af4d217b4aa4b932d089a895afbcfa510283350914abbcb707aaa12442e0dd95d9b0cd4e4855da54b9413a71aad14b0685a600bfeb73933751b206eca81d4f840b90f3740e41d1352c88aaa337dfacb6b096bc3521961353b0c765724ca20417c1a554e1b9aabd0916b15caec41a566ec258b757f8412adff69b0de6db01766a79fd7)
(pk 9 33 0xc89d9dd26a202ef7598352c5cf3a65199794599440707c067b519f7fcaf0f1a7450a69a8930fbda0326d4a029eb75f50384bbc5f1b8ae70dc3cbea65bacf4180c5d36c370efa87cde96a2d35a971bc4b422377f90c7fe18d78342401c85ba020b898fb895f8d860a9d8c8223ef6ebb31c69ab9dd32335fe02fa4709418b9705743bd6d4a725914cbdaf9c273ef2b185e3b0dd5ee1e68b10d5f7b04b126c1578d3bebdc458bee19869e565090ddc3dba54f5707a068081a8d74bfc49ab23ebc96065b9d98e6b04af1f7170ec381e9c2326c37ab3965ca12110cb1a881e767b35717d66e30ebdedd718669998bfd728e335caa4c8fba31c8aa43895d9b74053e7f9e48062a25ebc9835de2e774a8b335c3c333b0fa5c9b35b226e46069e4c4dedd10b6de44a934b5f893a33b4a9abd1778b88ee7014bb19ecd709e6429ac6db49969aeb)))
(br 185
(br 73
(br 135
(br 119
(pk 6 15 0xb2327b4bd6f8c1f840ff9c6be61115c0f08be77987fa867b9f0656b2c5dac9f3e357a198325b0c99866bf242ed532e5d6594bf69534b97)
(pk 9 28 0xcbf16ce4a01b79612ee936951691f2a31d3a6c743435a221916ee86874c69b505baa9867041282c069c412584a7420fd18e5bd8fb8a81fe3e04bf3d8e8994e3718d0ab6f8604d9f6fac4ad05df848a4efdb6d260b53d789b4ab580d3da5b5ad01250986eaf5f05f95b72ae493eee1dba3eff58d3e634e261996d85f64b72fa781963b715c208449eaf36ffed64b7aee7da89e25b5b2e6fc5757a08d055e1cc7837a7644c35b03758a796b22d1b95635af0c4aed73e5947b925b97d1ed65d6eabc943c78d0f837b2fa85e4ca7c5fc69557a1161df25cdfabdac322bc196ed5ad829431dc2db619ece48453ee1d5e4bc92179c49b2ac9e472da3cefe9d18372645ad0cb70f38cf9c930ec8999f5bb0d728248b0d648e8f129568c61f585a1e3a83235909927afda0bc1e61ad12a9d942dd3386377d59103d691cbf2ac4a9e31a3e5ba0c9e7dc2fc734cf766130a8208191073e820981066bd24d7e3c68642aaf5f3df0dc055ec395efd02464da9ff579aa78106bd26134fb59367ddb6fdb743e028f2523cd55eaf54b8952a312b9ef808c65f9))
(br 151
(pk 7 24 0x41b198cc6fd75c8e4b997b45a3254c2c18e35f35e7a41ffc7b5d35cacce4b05a954e670caa62b97c1eaddbfc81a6afa92a78b75285c56257fd3d4e52b7b88de837d4e69b19f3267265a9a1bcdef96d550f56ef25d53cf8f7f5c9e9f32aa6713f041cac72b59e139c506934d8879f4b8f02c199fd6106b44b6e734f82c9fd6737e398f3a0c4948ec36b39a3)
(pk 9 31 0xe72e2388fae5f54c849b37c26bc99c91875cae7fda985942dea7aeb47970ae84a23e11f19406542fcba79ff3ca54fc869c2ba563c5ca6acbc357c2c3529685e95a72bd1055541c9e61730fd746ae8fb60f8df4ee20a19bafb2e7df560b0d2b4e5591d4a7b6ef97ce62b610dcd5268c7b6a6f9cd5cca5fa0efa2cd2a7b6187cfaf2d693c3e17a65b69ac6469fb200a9d6584b623cfbca1e984c659bc3e5d1c947067d16f2a172f3fd3f61cf9375a62f5dba6518b03ed30c98ba1a130ad396e8e538dc81d7cd761c8423e16a2de7cbae6830be6a0d96734f4ab3d91c4a5b4f27dbc072cf8adc53706b0a311c2fb21e01499187f1e9b20705844c3864b7650e4ae2ea36e93e84ecc32425adb6ea94173f237c932b05c49a9e7316934871c90ba48a02a0c173e473730cca267b64c390d3a2ca7cb4e2472e9ba4c372cf245f243e4da826a83478eeb)))
(br 80
(br 135
(pk 9 34 0xe2505e4939507a0db64dad061d6f9c325968dcb659e4b874cbd762ec55357d3eedb07927865fadc96ce17bfe0d4ba549b7ab848d9153b26a1620fe419a747844756c950f94f1e02967bfb626fe93c741e0b0992803128412d854fba4efdf962c1693098e89b616a5f41a9ebc356db872485e7123d9461a8fdda972ad20af5740e465fabd09b0e2fd6fed6445bff1a8fa9c4b34b2db17e5abd1d6448294312bfe110ceb872d73b3f2f92725f3b6c82822374d59136c3824b0f9efa8f388341ba30b11cb92e11ff9e56ca08f81605fb55626c11c25b0f9569ab24a12add6281434ab9ab169697048d784c032505efba5430f3c26c5abc051e1a6b1fb72c87d415b1a80ac9870bd351e673fc8f4bdd09427f4b3066b26d5e372bcb609ffcaff699d3c23cdd705e97ec5b0e4df52cfa26db7917ef583e3)
(pk 8 33 0x4d95683a08417ce1bbcc1e6f1d4b34311e9d5e8bb0c8d7a08345d8ac208ae4d8091db6559872c7fe9a1fcba7a53aea07058db1d7681d2aaf46a5a0f473cc6af848ee1cce7e16b5104a08bde4cf7db74d4beb8d747c62d5d31a6c870c1febbd94ee2107112eaa6f9210ebcb53ad0595e7b2d6ebea3cce96438cc6afff991f68975f2e1bf5c228f4f4f6472ebda2b7fc4a1e9e0656a68b71bdac27126e6e41b093d5efa0f1d2394f86b6378c3e6bc6be1bcb54795edb0dd68d68238a6c3ff68379ba0f5801c24ac79b7369cde712544c2add7d3eeb26d066a3e0cec237766251542f7fd0730844b123932b95557b5ff3d85e5b35edc3d5a35419bc642a9b8ebb2e87d3658b75b193764a74d1d4baa6933507936c24723f5aca3))
(br 135
(pk 9 33 0x3cb0db974ffb3ad1abdbc3a0c08ed65895eae975b642a0b27c47add685658bb7ab97e81d0705907b3346a9b23118c8c29e749c9e7a9858c5d996ffa9478d5a7b1e35a8b7049a5733a54964ff20c82d362d7113f0506e8e2a6b467c357a2ed914a82caa172d9f5719c9519255f09f2de7cc0eb0a4e835941cab2d2a1564c3235157ab82c2246b6614f97c328340e5fa541ef33cad936112350ca086e5bfb4e20b0c96c7c6a4fcd26c1646828a18c3b50ceb88cd44cd703c17356ee86db2d1a88b872d81ba34d8c38f96e0886a68545e9692eb12c8e69f706f6eefd2a0dfc846be2a1ffba232d8300c95250d20f069c4f3ca4c269a3162edc23ad4d6a83823ac0b62d6e0339282746ac3a597c9f833593d18be4b5e3770924d4e2f319d369a990987f8f8265f35190bc9625af4a8cfacf3d707d067b355785e954f30b758b41c97a55e4497b1f79927931b24fa62c4cababcf6313eeefedc12a6cbcf2cf9ebc62938d6649c4c589a5412d9c2db00eb91facaf19a504ad72de7ac8e4fba5a4ec584c55e3c8faf35daa0e47a78fbee86e3)
(br 151
(pk 7 26 0x305ac8e993799d34e24fe362ca72f42703575d99866f09d3eb41ce2a2dc184ce641dd991d072cf2d49abe29edce26a74d64a4fa9cb625464f8cf6a7347d72658cb65be19208bb4f5ff05813c39a6716f8c32d46a4a352d84d3d7fcba6753a58ffc8394962c1230696104261912bcaf9ff35d730c6ab4e8b40bf2a5954f)
(pk 9 34 0x2de691cde08e14c98b81d076ebc93c84920445855df7b5df8045b819f122c14056d894ba2b3924f57a938be27cb12682cf0732d9e55c47037b4e9551326fe94a322fe303952db83d3d0bcbb2c4fc6af49789eb62b8300d087e418e8f774159513e05b64dc9f422b0dcbac161bdb062549c83956ed4c3ff210f4136f1924ce2b4050690894552ff2f52af2efccf3f03f7413e5cf8fcf25e6a627e09415d8f16e8379110475c3ac39078e4c6781e379af33ce12e53cac4de6ac4397de532d72fe58b79f7330f043f5b27d353cb71916f199c3a4d93e94f23d1cc7c5f950685d380f5fb229f099fae6704694de1796c9e7d17edc7edd1590878263e6ba7d9ec764f27b3c9fcacb8054abb2443d9ea984ce62de7ceb041b4e2d4db0ca71f59710fdbbf01a0c564820f1628e4d7dcdb5b6e88e379f06a5582a561d393f84f7dcc03213a9326d65181b88f098d3eb73e4b8cd1bf5d03cb92f264dcae591f26cd74f8c5410f9688b6d068f1dd630fee7b4f42f3791d0380166e192df1bccfbb5)))))
(br 80
(br 192
(br 135
(pk 9 29 0x374ccbe19e30be0293f56104267124b5abe8b085b72b74e23fd7f8e507339bc26971aaf954107c81bd13508947752e17864ebb0cce8d5414b891056bd0cc94252dd65e55b8d9523b7474263fd274624c8795630988d9c73b657cd06633aca3090a8e22605b50b31e927579c48ff7009d3eededb4a8c77d39ce299632ffd7578aa25009d6f4a8048db626038f2de3949c7775345f36f9049a8c46c586873ba00a9518c8d9cfb843aff3e508d261bf0135388559c46752a7dc5f7a9ac5ea2f1319918eb77e8a3658dfb4efbe98b248eb6c8e82af5360c256bcb31602f0d87644041a472aded2d00b78c3929c4b6618c24d848b0e83b796c8e7136d72b5919ac04e3346b411872516cd5ad07015b64615b0bdae57635110f09307caf6832d24962a17b6c1ccb6bcd8300e13fe4a0b309254136c954884a5cabb389266b702cbff4523ff12898cea3ac09a9adf9efed81059cbed4042697f2059ac4c34c625350cc4b4141848a6ca20b5046713af12c4cd5415ba0ce9ad6404b7fdd5effa5d2c75a62ad6e7647157ae256195cf)
(br 125
(pk 8 29 0x106591be896c598242f618d76de74bef2b4a3a631a162b97a9984c277dbccfe50696559076e9523a7b5e5119abe686fd3ff96e350d2dbfe1ba6e30cfda378cf5f2e0eb7d386a83772fc85bab71de5c16335384c63834711ffe31e7cd16d926a9fda4bfd1f05eb29aaf4ab4dc2bb08b38940dcb60dbc5f0b10ac8c9f71bda4dffe13d71692e884dc4023af86977d0aa6e253bad2db22ec5721128cd86af5039f6fa9ba5dbc331255b4d9130d6c9a99af3891c973d11c2c5f3bd3bfef6879443ade95091be9ded5907a3)
(pk 9 32 0x7be8cb2590d0141964ff632377612d12fbea99aba0d6fd9eaa8ccbd058aa16bba6b04ce42b7e833eec6460b932ccb4a92d0642190597f5c5c09b26bcb21505e48c92c1db0666dcb630055b8491d91da38c38981ed4772b84bd76323aaa0b1d84c5db67233c3ba6ce2b7e425f6cd2720a474b6d84c6ce0c5d2a2a0cf777edf4fa4a2f4cf931ab8590b75064671005156cb5cb38c1bcdc5d2a4145735d630be8860db65ea8c1af29ad979956d69b44d72eaf305ba67058ae9af2db06bfe5a155bb3e9c136b30e5be8ae35251681358ae165b095dd410099848a0dba6c199367715d4123848ab6f4e4a8d5f75089633d726d5e770f388ce4bd757e98677719abd4ea3345a4b30fbe49a27d15699dcd39a0df5947041a28345a9069b259aed8667702356e9c4920b4b1aca8c92eaa12a0e26c926a707a5425a6428c0dcf7da9f70ba36096664b46b17fa35f5624db92666152f52a84c38a3dd282db391acaa9c46254215e0c55969360c7f848a821359498352ac1484c39ae79f48c1af685dad86c16e9842b650602132cc0e2342211b9b6729b44a24ac180b4c322beb824cd83af3b3a20d2a6f5a1ba5d5ea71f)))
(br 135
(br 182
(pk 8 29 0x9b39bff6a41a2f1a5b5ad76a70f90e3b2fcafd309808ada08826380a1f8bc2da3f24a0aacf9382737e1669b18edec122aef8ce3de33ee0d258f10f8b316f7d8736c5ffbf2cc230ad9ed6f25b3dfe5fef3f28db55cdc3b2e5c32ff80a61ff9ac449734c2f324ae876e20a9c50e2bc26c3b58d244b95ed7fdd9a6e1e74da9d180da9b6c26c1420eb984f6c637ffc9221d19c5648bf2c26d7d446bedcb23cf1365a1a5b898b4264da0a040fcb6831e570e57f9bd3244377e02838ae0b2fcb8234b63cff7c122468f490f4fb948dea6dd4c499392a1a3ef324cfefdfb3f6f6438544db7b5)
(pk 8 28 0x16edb317658c61cf5f317489f704cefedccf258f2cd045f1cee85fddfd9ae5c1378bb24738b8724956a708a323c8e4e5bf232f9c949c262b844b2768f6a5f5f8dc24525b6af5bf77e31b5e8411552e83b16a09a8e8b622134798f58c6f37e46c88af0635e7b0b1661023a8389400edb1669223fcbe939632cfb97afec150f3190e2a9f7352fc4349d40af568385ec5abd5056484d1ed7062b8ba00f865591d6e7153b4d18038b41d19a15c5fc5b6d2e8336daca964767b12dfb15f0cfb59c27ee1ed32cfb44912bcc2303adc0bd662c4c969b9d0d73c4a2b8eca85f491557e1ddd17f07d7))
(br 165
(pk 8 24 0x1067685342a0b0cec94448b3c37288157a2480bb91e4a10a3ced86261d95c62c05dd366dade5447d11290e7d83be83983356422ecc3b61dff3595c3b3326d1861dba15a23b30e68fbc184891f2a1babd15c428c7fd688d386f5967d12c4118f017b4b6462d29e8e186e253bcb358eebca9a3d0696af4ab51bab52a19cb4791e9906332d49c5a2ecf0dc244574a8550574a88b541c5b372133e882266032cffd7a136994759875e28c1d38af81cec33254dd7)
(pk 9 34 0x1a151b78c3ea7af5bc7bb330e7beee6186ac8548f5a19dea19a115c5a041e47bd8932e1da9c2677dd71318546e67e2c57c7ac8ff079257c2de3c5c85d99562b894fba6e7b2f867ba973bb0b161b9656a3876d40bd74a82f3c894632b0b8b945bace2b7291c2b7ed7f2938a0b1fbee1d2741e3ce1cce8f0d54f3cf68454ea98bcc6c6999ae2acecbf5bb4d64d75bfd6160ec5e8382c57158778492ee3b8ba1af6133161e034fba0e131582fcb5b5d1f2a6780b8f7fc209a6fbf208d05ae1995bb31562661b0e2b9dcdca4a1d8ad782633cf7e4cd4157a555302cb65d61011f2569cee0f972c82af9eb266a757e323cff33c54efc92cf0b0cff62aed49395d7c3b5bf5052e26e9ca7c2a98661e612dd72fc1159776ef90e130cd7d2bba7e2acf230d673da62a85e010f3f57ac64243eb96c957733c7ccf974dce267d7b751e4a96b087a0f0ad394eba3162ede596bbdcb30bf6b7ea0b1b5a55bac32d90c1804ebcedc44a470895ea18552cfb5ce9ba9ca742e1d34d4ee3cc5ca19ecd4577fc22aaa6facab0dd85188f9902d1ac8558b2676c8e38f662ba6b877fc3bc25a9526c195fad739875cab53d1))))
(br 135
(pk 9 26 0x3398e080a559e9a2ffd5f4d66e860b035c4f7c7fd912b7fbe8ff419540d9924d698943739269e0a642aa7969d17f3c0878ecb26c19a87ffd2ddf566885519091282220b16f34325b0f5eac628c00f6e0f2dca9d991bea549512af0c9288c330592eefee24ac8a88ccf0ff03fbac8b88fbf08d64d507fbb221777e95db127196e5feab31a9af30bc3d10e62e1d8cdeb2c2e869920b608542fe4b7098b65525e4653c1bfe2d57a791cc364ffb894e74469b268aa7126ad08878b6559c56e112de7f5e18059e0f098aa095f3df07b17413ee0b80caa88f7c1e5f8196094bfa00b5613b60cecee803660c793885c343107cb53a3316fa467427cb471e4c6bfda4984d2cfd964340f9a9ce795f7389ab936c6f21e487b165f493caacc081bac5fee8be01130cf5b749ece61078aed6c584edabc6704edce85fb3e5a5d26136d9f70b92f2d956dd83393cae1c315586413cf308ff27b392bf57985e0788ed6dcc255adcce19078dc7968e98b7c3649bfb4952872e592df19ab8725e4f07b169bbcc34f92b2a2f6eb0352ef9c2663422d3637d5e65591c2fc1d7)
(pk 9 30 0x10a78dd4f332d87d2adb2fc049b13f4ca7732ceb16f925af8ff8949ae76e83d85ed794614e95286d3966ace87c267c4f16e5e3143094704c43908545777ed37964564273e4d8344de3017a796128d861caf9a7261f7129c6eadb219679841ff49b6b0993ebe95794182e8d8c6ec5a124895b62b8cc8720d560b792f8089e8c995fbcc265b7fc2798b2f7b4053f345a2d83010991b6c169ac6c30dcb6f6d396ee61bd56134a86e9a5b4f91f4cb2594653b7a7c26e2378efedde5863fd5e8b82de525e05cc943632412acb62bae74f9cd4f85ae88129d4f38b741aefc24884c165146ffb0ae76307855264db5b52c82ebec2f2db4e709a0c0bc1a5416c2f284b2bf25812862c8784c346aedb6a5567c5fd3b5eb8b3063906bbf41c4af25f6309a7c663fd8405ac8e5c1a8b47c570584fc866be96830af2e02c4a320cea79861ed6c29faf))))))),
(br 143
(br 127
(br 119
(pk 4 10 0x758d3281fbd2aff9fc2663af21)
(br 125
(pk 8 30 0x63199dcce8f0a84a13504ee25de3f3b85479c5df338fa25b316f9b1cd8c71d798fdf1d07de70460288d6e5e9f520bf7047da40551df1e91e2dbf8f96e321f91e24d98e9dc2b3e05ce84c110f7b53e5b0a8fc8f2b579dcaa09255b711eb59a939b990247ecf366774b078bb21dde4a6737b9b29171b4a997b5fbf991e2b806ee3aef4b759bc48740e29b74f4d98cd3334133891e552953f8deae81da196e2a959864222d663f5287afa129fc3)
(pk 9 27 0x9a5ac10a99c25ff3ba4e8a934cb0c0233fde3cee10cacb6af413f10ca543bde5ad61d23cab6e6b6cc8f124f4cf84b7507ebfea52c2e7dd0edcac30ba2e550f402220bb3856979343a6382d61570a4e5b87bf477cdcf0e8930dadb33effc127f67a4e6aec30f5ad6e66953f30477b0d48640629673784df4877f3921eb584a30e8fe178d99fa919876dd85ad2e070d98111e1152134b6ef971a5afe57cf848bb878c9362d081e8c9535a2d0fada0716a3cef1fff9c914c507cb7cc7fccdb6f13fb3df405ed40f8c1d3f2debe7c174b05b19c9290a8fc4941d654c2623cc62b0b5a7c2a093aaf5414980de28417aa5e6969f46e2045f5dc81d3e5a7ee21bc4921e99cb63dac3df18904858248e7388c54135e3f714ca68130387a8438a7dfd15841e21f582518aac58ff1e993325)))
(br 112
(br 166
(pk 8 36 0x198da993dbba5c7f3a50cfb578fb131fb04d62f70e7bbcc776d286c13d8bd46a5278ff5e0335899efc98fc46166cd49ed11e36a0927b0cfb0ba4cc36b1e7b6e4afef148258fc6998a4791ed67752551fcee3e3522a347b1cf8fb1544a8f189a80ccec1369dd856eb9090f917db2c77350ee24e810ec052d1e1f5a591644eb1b0ec4f99d1b05320fc789259f8e91eb5828b45d8122b5094161536e5a64a28eb046c13c8bbc129e3f84d2730e032d21d1ec602930ce286c2a478589fdfbbfa4ef2792ebc27ae04c3a360b17a4f8aa3c4b055e579f87f2d141b6a4796cc6243b6ab29ed77780c0e1da1)
(br 86
(pk 9 25 0x13c3b1e09022b1d521761a4c262521d73b198cec05195e770b4b8d65ae4b42d3927dcc38ac0a07789f696ef35b20beb358db5c025ac114ae8e8364a0b31c51efcb46d7a4970130f1824edae015a2d1b3ccb4e8c32e2802258ddc13ade3aa04ded5b8762e50cfb2d15cbaef02d20bcb5793dac4a939f8761d127d874948d8d038153b9ef99d97790876129363d50cf4eb18cec3baa266b50cba0e894f0ec597719eb2d633577784cfc5eaee6901825437ce2e0b2ab8cd6d5c526aeecb682ab4173f1bf12676d28390bbc165aacc4613963b8ee96b705ae4b8a01dfe3b5b0c4e09fbc84d779d40ad41bf38f7a82b3b13a2b5cab1f80ebc4b354f456ba6572c32d14eb1f9f3aafcc96af34895b8ae6333212bce964264250f59afbc04d6ef6a9717568d76af13e584eb96bb54d70df77f)
(pk 8 24 0x6c8c24169f2acee61b682efb82e26671fcb63b812791b0de61ae9168b8799da9771dd3f04f9c0475de262dbd88c3727e39c7bd41f04e09898260ad09ae4ee7b9614f1d4b14353ba95c969f719a586c74ba311ffcc7e6bf7a3ebce39b597eb6311b4b18bada3bbdb3e697bae43e27eb9865b632ad7a85c07147dac988621ddfd3c8ebc59cbc62c5876b6b9d73d322609d88c555e96ef1f8b63b71cdac37b07f8cf764c58952d29184c0384e6aef8d60ba1adc5705f55862b00a9368cc02599a82f1eef1fce52c98e1)))
(br 109
(pk 9 30 0x25450db6c66771d0a8ae7d5b9fd8d687cc33e0f8c82c3fb50da11f25fcdcb8c498c256784c17efb75fedb0a9defe93d206c48ecd6540de349e2cdcaef05b4aa63320a1db38ea306d071667154d2697554263377a908d3e5a196316e4a191707654aa2ec17fb9e11e7f79ab17a7c921c4a46097f1fea633216a1d84bb86d157e8f8c7f45d98caa6aaab8803bd8336afa7e2310518e371ce2170590c98678921a09a8768ce2353df7825dd26353fc267d07e8b80c138a82b8b18909a4cc488e7383d2f4f925d8a5ab3ee4396a5cb600707058cc858487171f179d0715058c4599f71dcbd6321dfc21d54a08751aacaa82a3e7e67be8ffbc3f24bebd81f1985c760b0061f6e5fa2682b9d2e3f2a88c76c327efd92dc7d801cc59d1db0dfcb6245e00a6f166389ab736cbccc123d0a18192f21d2ef8d378b32487bc38c5b5fdc6b26356ab08cb62f37bee7b1864913272c8711925e8d265596c16bce4dfa4e6ad2e171d88c49bf083262daf79de7e35736c590e55a5cb41489d8b6adfc598aa7dc3faacd43d21d431af7857353f1c4874b8d667f3ee50c59bbf8e11bf848acb167dc66a096deac59924557364396bbc5fe9e23f1fd5)
(br 103
(pk 9 28 0x96259385e4ad2eab3de26abf9b52e0b8d8d464844cb0be4b50dd90453e93a543c0ca7da9d644b2763533091aae964d4541b0c8336497e60dcb957788ccfb83c7e36c990e425d0cdfc7c2a87ebc2563357dae2259f974fed51c45fe87e1dd51fe934b4ab18ac8702e1e3adb4aa4d2d8c3b21c0d90ed4335454b6009d2a8243d41c2f645743f3fbecb74cb0b53e8dbb82415b2ef1de4d484a7115a64858c3696ef8f1de3661963f0ba4911c6872bcc5d0d44977558d4a43a738339ec59f39758ec8ec9604db3f9530514ea8085c76f10922153eea614b0ea92c0bff26350daa7bbe590d8ec8778bcc3bc3ef99f2e1a94eabf9b64a633ed8b095bbfe52194f86cb7a9c7822961e7ceb90825d25e83f4a087faac58942afd54cfe8385c051e5bc9837014ee9)
(br 161
(pk 5 15 0xd5961b591f05ccc7fcf5057aa7c2ac66a7d8e89)
(br 97
(br 140
(pk 9 30 0x1f4f73523dedabb354c5741d2a0b9f38bc4c17b8e7dd8df602b0416fe02dfd37e0882cee7f813f9cbd04caaa08828eea4ba7d8a86c0b889f747974ab49d7380c11fa0b54c2f964f47b27a232df42b8bc644f31cb0efd0d82ec582c0693be9fcab4f4924bcba1051ad8334f13c5e78d05e039744f7b3ee7c777d0bd3e6488bbe3bbe70b2d9181083bdc5acf1854d503982430f4c3803bec55fb42f0ca7dbc23ffa3c66c300e018e9abb52ef98954f44d82e39bc6f0f5e22ede67f190a80c66a0948f85276098bc368f0182f3fa0710cc384ff3845867d96c329f65e5d5b9ee6f0f5e601d2cd5c43eca4551f8f6ee9ca1ecf58b7fc043e9386c83a5fd2552c5f64714e50edbcf615590d9abccfb4aa5e1148bb9f6efde6af4270bb080a8201c119518d96521d150eeebb19864367b3563b91f53cde7d94849956a10cfe746a2a71fcce238ed5014fb82cf25b95b6105273882b90c4df51b09f4fe8eaea9a8296c3721253c5c966636e546c524b1bb21ee951d1379bfe15613ed667c132bd9509c1125392a0854a5f4323e249fe9)
(br 203
(pk 9 32 0x49224972474dc898db6477f9259331fcf6d45ea828eae1fbc6abc1361c49f6808fb4da76f8d2dbc5e67da4e6f5d06d2d9ddb9a9bcf74788617bfef33edc4773662a854573f99cd4fb79a3dc904da4fbb162aa4ea0883a37996d8b01a4eeccd98ba652a5d04cfc8f6a35b201cf77ff186d079d8b5984d1eb95ea2196cde7dbcd5e61ded63556e7044f6cf5cefab32dff117ceb22ab5acc11d22b98e3c81d8707b6e73646f1a154bb54cb25df17a233b85d537d966db926dca8262a3791f8cc41333855f539553694b1fa54113a724071c43c474107711018e82d75da82d28cccc64f382ebc3a95b9c46c63f0ab52dc10cccee0efa3c26037378d536dbcdf3a54f9cc4dca136d85e6f17a2ed2af318abffe63353797553798c6643b889d16444ab43d46ac5e61ce4b3bfa786a9e637f4a85c6a2789bb8d4e82c2ad22b9f73e07ab209db889c95042a08b6adf9c4b21e47caabd3e3e691b)
(pk 8 30 0xdca2f4066d3ec7f83c1613a82fab7e3f366efd8404776d9193ce4b022e059d0677746aa9b584063a2a3fd4cdb1b185e4e902c1e52a0aa6c58549636955cb6c7e05e58123e64fa663a7361319ae5413920354db652191d62f48368295400e553ceedb0aa3c74a40436d41dd1abd7b4dbefb0a55721b09a3c27cb6a038c0e5770fcf8a49e3faf1dc3f68c461b3b9cbd03ef817f4086033571762fdf83802b0a54d45acec98702c4cb38d1e0584ebd3e767d046ee767f00d3da527b21341d5fbbef3)))
(pk 8 26 0xd520e12b49f6192949c78bb6123ced2e2633207697bee3b3c5724bccfb15817d254e82c04fe95acaa6f6b54755579ae527678cd2ad27e01d700f786c1b7ee360a95799bccfa5234782c661e97414b8f6c44ba6f778cd5eb5df53cd37211bfefa9eb6631913cac62c3961d8a94a65aa4912aaa41474ba591135ca53ded37bec6ba7f9882bcee44f5b1f786278324fd7f570fbd750c7dc98ecc586c9202faef4789e4a7fe7c665d2dacb0cc27631ada521da300736a4effbeb08bb47d7a61b978e300be91bbb5254db778c52662cfc574a92b09f47f721905e765d4c91e6647959186d86520b0a8ec50adae3faf)))))))
(br 101
(br 105
(pk 8 29 0x1b44ee74fb8446fb086f601dff0783ed19b307fbeaab77c2a512aa91ff5c9a54dec1ed51f95877237b951dd460c359a04ecc7debcb034a4fb5542296e4866174d12854ee7254ad51b0777f0790b05550db5475ef4c4dced8652d30886d4a96416e707d8be11ee6464a29b3e7b4763d0fd34592a55672573aaa978c4d775565c6bde63354f49042aff87af68f8329ab9cb61fa928bd81b8c3d2e7997787c1fa49b)
(br 209
(br 140
(pk 8 31 0x2740e5f90e190685c569377a5477021b0ead1f81313a51e06f4cb168eeb74b13064aa0d85e63a7709ffd3e3ba91dccc7762d26097f297987d414a86456ef4784d3ed21b4d80db3e0b18b695ed35d975e6c3a63b9c70d2546d1f141b3b8b62b52dd0619b51d77a3da424a43a768bac62dae192c6638a4e36129ba5d08d478d97ae34b4dafc71c7619df1734ba5587a6ae7dd277ce337b)
(pk 9 28 0xa2329b3309b1695418083f928ff09a0c06dddc5b73b0c5a2ddc494839979b583586498cd09d876772b05d0d43146b3e3bb5cd10cb11e76bd2e1b14b5e9a3892f781e2a97e8f19a5cd55e1b2d779368a67619c548b5ec12bbc7f8084ca436e26b427b4ba6e31dd26968361bda173d86d5ed7a6388f825778ae1b099d0d4ead5042ec6975787d2f5c8a1d3cf08c5d9a4eef0bb0df75d5e3551479dce4955335ce5aafc66984d535d76ef47be864ee9761abd9c4923e6e6a1a2295ae856aab895e24c7acbfcb5321293b725d5e336b8f83baeef6b61985ec1ea43ba957cd3f004949b54c24668f358d83726993ff2c47b58eedc26bc5aaa848ae7f0971745e67b0b8daab16c8be9c97fc904b4db1b06d3e749f3b3bebca49773cd06cf17bec592080d7a929464cb79b836f6f34bc962668814dcfefa1f2285ccca4775c5aaf6b7987e9))
(br 92
(pk 8 22 0x28cb3a048b1e62e0c3fe861f8bc528c97f43f0fe6f661b0668f4995834742f110a4e91894b8d7ab9eceace48a8a4c715afde05495739f8e8f7aed79e7437dd3439cb9d24c62f13723d45f34def36b87449eeaa635b7f26efa4aeba5e299e800aaf4dcfc9b944442fc681ceff573381bd0c67d784faba1f8ecbb6e62d7f99e1ddb85e6b59e37f15f34072664c065fe251b05e1b27d2084584b60f4a87a995125e757b6617d17f89cf4c8372c1a63499fb3817d1d72aa5f8f8d110bde6aae33ff35ecbba4d68493309664a89915a9dc1b6f0f424133d798b8d17b0cf6d7d5)
(br 222
(br 27
(pk 8 25 0x88fc3f0bf5c33150ff6cd7bfc9ba5e52929aec73d05e3129f33781ac6e226a9c331d7a265e611068952a5afe30e4c1e7ed7002eb4f4de76631b02e8c3684c31d903a17d0dabd5d1bedd55f37bd76b05f04c6a3c8cc5937173ea30059a4f722166326be19356da65d26c6b9a243f0f069ae7b29699f67726dac441d89b72dd4582e2748f350aa5d8c27c496af51049da5cb4e21f4c864b65d08876dc9b1f69a1a7dc62d845e670f8f58b43c57cd269d0896fce57b7e935c764dc67705e79936b65d16feb0c2279dce5ce958f52e7f8d5a6b9ddf3ac9697b1a675094a12e270ed36e38717a4d2e33389ef5812966afab4e2d6de1d354b3f9f72ae950dd5)
(br 14
(pk 8 29 0x4b3df42213306f6c9238908bc468f3797f9d90e562e6a0b815b455154db6135548c9b7b53d6b3db0c85fc17cd06d5e8c5866efa35236eff0a94bb30db0cd5364e12ca8052f02baaa5cff3c555ff5c9b0623305c56e0f4dfe8d78e304ba2efabcf68a4a0f28a0c1733426bd55f5ed266dc9b89175ac6c334d87e6af34a2969ab728ebbebbfe38473549d017333be22d93449e3b3d268c469a9351b711cb82e66678d877274c93487c6171a753658a408ab86fe85335ec45c69beb81b478091888eade542dd92a5379760c5a1fa4d62db8e12d660b7a6a494877ed4abc4570fc0b0d2e425b99866362dbdad69bf4433d6b89b7bd5)
(pk 8 27 0x109aabd8c9eaebfe1516a6db6f68f10362b8a5cfbccaaa26c48255a961b210ca7d8d46dc8af67d3cceeb0f81e3b19f167e0fd2a02fab52d86421b6319adda61f4b91758ec1dfb44875ed3d4fea88c3b0d6aa2804953f6aad4b4f8abe3056bd3e8d9ecac3bcdcd62e46c67b61bfe961b0fa8cd0f1ad426a2af354fd8f5c338c88c49466968b658907e95fe2239316f2d5e9a4db58d812325d875ed14f3d719d5f8f48118bcef35fdd0c7e47ab4cd7f4c802b8749dd0d2e3f5287c1a6f0e5c59752a4b9bc1a673db0de61bd53546abbbc6b5c3afac636938541b8f23c10aa0db3bcd2a6f0aa3c8c2fcf35412550d855e862e3073c9a2f636b82f649360c6be2d06153d91ac92cc1b939aecf09c362ab578e231fa3febc7df0c474267a0f38a9)))
(br 235
(br 14
(pk 9 23 0x2dc170964c5bf4d7027e469b909447e02aa9183d2f7f9262b1500ed87edb7d4190e102e67e2211b15e4b679ab5c56b9fa6e42461bef0d75c565d939aa4e29170c2677233cebc4643ac36f68676e7dc233aaa9b4f9ae5c3e49b0c1e997b56e49ad7d3b711447dd7e1d4a7e1533834242e46d6a43a1ffd6da5a7ae86f14185c6efa35fe963f2d0fbf90ade688c9a3a0d2d098aa127b52f4b4526e6e55719ae2e26edc1e42db15f1c3df986cd732086d2a3bb706e4c8f19e78b58e65b63ed1e933f90579b6d8d9d06939182f25f1c483f48fcf118d92f5e681bb735dfc2084c05358d068f49b6c8c5c24bbf46098f1f9265749d2e5b99808248e592e6471d1a5e00ae3718907e9f5ecb7d72500dbfc245de2fa2315011fa596f262dc9b171b26bd85ff2e6e1048c1fbe6b0fd24fadc935a47a6d3d2de69addc773b352dc761301353b893d94b5d27d5)
(pk 8 27 0x5a33514ab6c266a934bb5b0a0cc6426a1d86975aded4bc61714fbda2b467b0eb58911cd0ec76aa1ab8879edb9c9a13356ef8aab9c2202973d96b5b4c36ef07a91f5453e74d5a6a5835df6e16f32e2c33dae74fa294a6c5a0d1f05ddfb221f6137b0d6e9a1b6db1eb8afb7057163d2e77199aed4ef6bfd2f3b5dedb9cd73d835ad4a0f52619a7e4b35fd1d0e896993631dff1e6b836e7198f706091b027f4b55ef30d824ea0d1e3b9a06878247b9612d7b586d1e91ed3bb4d6a558dde3feb47822267b658846c97648ab86c713ac21a2138e769535e97880b1948961885a8d75c337bd5))
(pk 8 24 0x219732af078fc569ea6e578fcd4ec0dc26f70e63210d89387b7207ef228ed36069deb47c3f0e385559eb6c9b37887cc015c3eb114ff7b2dd5530abcff07eb8f6951e48fcad73b6c2e1b779c5ad495e52bfe68d75277e3b9bb0c2e192d9dcfb2126abf58761a089dc489e9fdb9378a2d7122ae8274c9b3a0ec75fdf5412e702c6c31f90a3cd46f9f77a552e9620d68d93d4ba935908e21a5d0bd3d618a1deb9ef5400a9a2cc1796f59057996e1a57b925e73bc6d1f8c13062e3534fc2d5c6b0a69346df40683c104a75b6957995757a239a037d41cb23d8d064b1207ad9926c980911af6b2d4fbcc1b4d930ce8a65208b667cd7b25cbf40e17674571986da6efd70084b5ae70d8b7eeae9))))))
(br 164
(br 59
(pk 8 30 0x34020d868741b1eb215c516cd9302e95a7c64f00ea82c0699b4b554fac0d00d046fdf421ccfda2515cda5f99d349dc6bbc1dfa3677d38adfbaf3b8e934a8b908352e2a0ef1b4a97ec5aa69be92ccba4c54d34ed74527c19cd837064f03dc4bd7e9072a5d4d19ce705b270ee5d164c9ef6366330af4e0ad90cc2c9e24830b9f425068f1d0ab5e9c4c3b6aacb4d3e0b3da3b45d67b067ab2eef316e385f5c0baa8b22afae3b77cce935fe0b77a2a6c15e28ccf7344fa6dac49141a9e5b8b62e8a9749b193e9c54c9b01a6ad7b41605eb2cdce5cfa60c975493c7669d7a2d4d9f12a4b4e7b718df15afa57cd204b09296e12b4c5f4be7296193d140638a29682c0b73625264d95afa4e15c19dee3cd6b906747133af)
(br 45
(br 140
(pk 7 34 0x77a3df46a5b1ff030d5f7362deb8a1a8d8a8be9b3ee993cc764952d4c936b5e6415039435ce4f631760b21cfb16b43592a7357c21d7c24759af9b1d17cccc31e938bff4a52f85fe3b52796e0c54d7c97485ad40bd3fe2af9c7d66bb7168a90926b612d99b85b151a93f48ce7c150696cbf15908093e0d333b079c4c836b31af93704229f971692ad5675cc66bad7b)
(pk 9 29 0xb23a1d1c4b70af9bd32f349808bd09bb73ac60d17479985f634a82c5cac8f0b62ebe3a9f08a569cd605d3f781dbe8969dc65c8417830c612a5c37f6ef9d82e48d39b30b15cba42261d6a539096bda1147b16ef49b58be8f77e34a8a5de368331b52ec5051df7362ab0d39b33577a073ec875f6b713fe665d06844711b01a4e834ad79326d215935d706d4e157d15a3c17f787ca7d70ee7c1bd65f6302f174f99a5d5f348a6a21924270984456156357b5cbe9771df5ec2b5ba948565aec58ff77974f69f2bc1ae211451d41a4e4f999363df53c9f31735ac660543fe836008f3d38a51b93251b63c8f9ce004ab26a70d0cd2764b27b5b5cd8da662ec1b670b3194c8e6ede9de64ae309553176f9de66f279f6b21b05b1e0964344fd4cc6cd01b362af8fa36c636cd53c18aba6852afa7c0495f43a9a2e95e6d06e488a4354330be74cb1a648ccd5d357abcd820dad456a2d4d631bf593704b6529faf6be9))
(br 52
(br 140
(pk 7 24 0x1acb514069a1721c431d926548705a7a4f26c6b1493690d319d96c922baf836564a86c7408c206153310e03cd99797d826343d4d198871e0dc9c8a9a155bf6b054cfe8570d85f1b1d7787a170aff5ee34d276b75b0617daeb9272fbd98cb4561f19a680bbc95d6fab7f2e0a92e767b4d13)
(pk 9 29 0x4d05274debd664b0c50fb4dac6c2a137d4186aaf36bcc03a7ceeb9534182df40620eff80abe03de2f075ce8890854f4bee2c929708a7c0633b20ee19502fd2f7c85278f158bfc06742725e4917fe0e94babd1ea9eb907bc5f5fe134790a54c1ef158f38be0b7d15c661bf4f52a8f4fa78361f05ff41b52c6662485a0dde5b011686a55c7b22b8bd30936f327c7b568d8a8ccc612a362ba7edd6837641a9ebcd7d0606811875fce6b11d20b4e8da0cbf1d82e4c2615c4a5b09a4c2283348cc240d384a928ee941d798d5e3b1d08bea7926a7504bed2c64f2bf075c53abc1a11418ee927c505e3a5ea365386f8e5f096a61dd70981b149f3409b5d34c7657d152695418095836845c0546cbf37a28b4cd261da70da1e042f78e2e538698d6433250b6a6365bcf90162af9c72822bdb898250d90ea98cdf3a2afd78f3496a65efa0f09c791e59fb272f50ab8ea0866a0af816574b86cb493ef0f24ec22438cd261f49c9f5e5653a171))
(br 105
(pk 6 20 0x334bb09847c332faa65224970b6327b1603058c98d4f41e05f2ad4a09986cce38eb017d25e0cc326359f1c41b8c9ca6317cdd22d35d7)
(pk 9 27 0x2541a2e3ced54d15c4301079e9c1e7132543d24a95a8e21e72b2542fc7079e3c719392b9783cebf29d1e6a0b9d33354d51e71d8362c71695f02baf6ab5d2ea74d1e77b514669e6b8260b8f3894186c12bff4d57b0a8953dabe338117479a949ab82e5fe3b093c85063886cce5623cac366b2707aa727b822b77a293fe88a2f9ad713dec0d27cb6dc7f9053c69492a3a362983b05a64f45214b9c77b6bea8e2692549d2aaf53506422b6b82ad7aa53898253c870443411931c6bc9f08b5348cc0ba7453527abda6427479c2d021569a54d58f0560c1b4f57c71c61312a1b2e7b04cf83a1a5d41be9c6292a336a1d17f4d7897a757a2a7f246028244a0d2f86d8c5615699aabcba8a538ad3c71420a9a8aeaf2f926172fb38ad8d68a49e6ac62b012f976689f2e338dbf449f682f357f82e3b8b498bfc6938765417c78082f831356b8ed6d4b737b8e934eb8243671dab5d141babcd8b47149a0e9da66ac64fe94523d089e972b183342c69a11b2686cce334521d61593ebc49c557bd8f7ae20d27a53763290955f5e70bf087e281a33d663d32782bc59a0cda86e7cd6166b06cbb5c337b09eab43)))))
(br 171
(br 59
(pk 9 36 0x42554930a5ff0f4d0c82bda993b9e5f63308c69d0d2ad55a22af4ec813667cb3de0b958567929e97ded499b31540457479b68b4ccea5551296e66615954d68bfde15f998e7d32e262dde7716928ae13a4d1e3379a656e2b632fce70e8637161e8cc046117ed8acba724de8f7fc198ba3dcd8bbeff897b4da6ccab7982d73d13bb18aeef964f97dad36168b4cc576b173ef78b574855e8f8b65c460f958e36ec377a550603af11eb62984b7213ec82aaab4a1a0724160ac882c3e4bcab79b1eb814d12ad06953a5b28fb43a16c33ec248cbed61d6bcfa5ec8ad8decc3517d234fa5e68b77d33a0d68fab66936d305f7d85d0695a2b9d8c829743d17c2a41adfa2d6320a02465d9312d93ff140bfd30d963d61b31f47936d3512ef934067def26da699c14168fdbb4c1eeb110b494e8069ab7610cabd25bd8ebbf5f49142ebdac87a710ab0cab49d2c33a69f0f8a448cda413f47bd73cc0695644a4d21a1e2c6591c22d86a2854bac307a5d3a07c7bf4b9c74482e0f9676e1d25e2d092dae660f5842efa5f095bacbbadd5)
(br 52
(br 140
(pk 8 29 0xc3640eff6652f71ac8b0563bea517a2534301d214a57098d4cbfe1e85f141f6274fd2cd4c6a8a570352c3d09693a049c7488806e482b892ac2ff317f0c2fe949dff2ad8d26b2c361d334a5bd9167c61120d293db0d26660687e5c20f0e36475c61124a8b8dbc58866ce4e695f12fa9b5c6393d28f66661296562811125293bbc743a950bf16a9b5d644bd055294b178e1d613d9ff957b417b72cadfee6177adc2f0f475a43e3307b145b5fc122b88d4f6129506e18d99919507a2f389a62e2d8f38814d2256466258bed92ac68666cce819a41ec5fa1a5a1b04a42ae488bc17fce7b879c3d699a6245f7b087cd82f6cc8aa5089484823a62b0b87be669b23eccb0b0f5ca51f5bc1ad)
(br 135
(pk 8 25 0x4c8907bbc2f545a193ce26dc9766025a95b20ef9aebd177d828b4e9c3a7a2b80a3d4a0b3b22559cda3d4facf64fae48bbe0aa4741c2167738078b954ccfb8c0b8ae482b52e81d5552877066db8677dbe96e57199dee22efb05343014c91f30e98a4ff8bc501e7b4c1df2da4e558d99d6b0b39e9349c07552d808bcb33d259983cf6154a424b7095e8cc49103dc4978b6949a0917bab4a87bb614a3ab5664cbff582c2a39bd7738cc0f2dfa57a549b455f251b7852c6d0333991519a3a17d72ff1ab6b4c2a1ebda715796c241749eb2d11)
(pk 8 32 0x52be9dd44123ea0a2ebfd84c582ab5ce9572cc5bda6be7592421d3d998759fb61716e0bdb8b392527da6be76b93258a8db3b2a5f05dae1619a331617215b868030dc6aad11324ced8541af696d6b18f46b9da5b24ca6849285217774d80396d620b26a56300ddc7ca51dd3269ac51af654a8a0d5fe2b92f5787bde3876d8b544dcbf40dc7172885a5c5aee4db5cf6560a44858352ef34c90b1b6d5e5a1690d1962ba3c4df792c7caf4b0a8ec505243fa0357a56023647f9a192f0f55349a5a3c1a2ba2d135d798f4cd3299f0ac2b03f30cd08032b1290a299c1fb632f8a578ef987a6342b67736f6986c83cd76eb4fa3ab79904b5a6c116b4504a91f1771)))
(br 140
(pk 8 23 0x1841201cb3086e9265654967e8db12829f5c918b125707c84cc129b16e1a71671c52c440d693a2e75b2fbe86425dc6b8638eeec215d8bd2a559d31a72ce2779706659cf9a62b936334f9ddecd3045ab0f5cd793f672a62f4da187c569ac31a1c55ce33d294ac8ed8327417ae9978902cff73cc5e126d90f164525317070115854ce7132f17e6c1f45779156fe83e4bd8b49c3a3ce3d0ebe9825d1fb718f4c2a84fa17166022b4e741af579886934a825ec1a40a2133032b7c2425d38b0c75f6cad)
(br 135
(pk 8 41 0x1a4e9e82d8b4055d760d71ca5320f5f49b6d6fdd9a56c80b1bbd2cece88243beaf41f5b16c79366a5904e5f17f17417ce4142bc05645cd896cfb61d76665d1aa0fe98b2d5b8352ab9d5f441784aacfa3d2a86b6eef4b3a2fabc40a5df7997380c74a4e86b2673da9b292a8b7b7ac616dd92ebd95f14d65b8281794e125c51d28d5417fd3099f05912e9647c00e6344b225d63b716ea564f6835b340a8aec76e01b519b16db41a4d8223af16b3a8a59ecd0c12ab110552ad9dac2afdd3309eca58c2eef1acdd7)
(pk 8 36 0x1709c266414e4a07176b37b0d328f025c4a1a3d32a53e7929ce55bcc52db44d4d61208ad0a957a6290bbb8b494992179c505c8f252b9ec5b3409175d35dce24e5965af166a026c8371671e592f5cf4459c5bcd34ab1fe0b54c94041987a253d85573d93569a316d340641d4c52c8d56cc87f9dcc6a2b4e549362cae09069674c4a6d6b2ad359c59a2c125e9f2d3057fe14c8412acba9b6e745904a13c9a296b712a7cee455a6ae1cf655a653573e33cd15c39b4ab3daca6a3d32f927252c3aba023fd8c57de454d853df2e2d4aa0d262ba69a8195bde5d451f0bf6e2d2b230ea4fde07dac8da64d8bbe8f579b8760a756f5731a2e725b65d088f39a1b0cab4180d2b5e168b9561fd7)))))
(br 222
(pk 0 0 0x0)
(br 192
(br 105
(pk 8 27 0x742eb4fdcf68e22507118ceb330bc0977523fd8c0d0fa7cda96c72e4c9573411892adff0caaaf92efd8d4a783d933f7356ef9fbea8469ff6eb048c833373b3c620c7ab455810d664a93d216cb85df5fba7da42f610f74cd7864f58d297f678aecbec2b7e9f41b59edffb8e1d775310752313a31a82a5483bfeb4ff84a647fb19c92acfeb8d1abf7db044e4aa78605d19b4ab1e98c838dbfba96ef895861631af68ff2fa0cdbc6990caa6954d4f36c8d844625820d6efa54b58d344a7fdae9a218d5a992ad2a9b80293c1eb9c2fd7)
(br 92
(pk 7 22 0x1eddba373864561126e848cee970bcd35e0c8f8cfa64bcdb694d49c2f36a4d2f8c69d7149a359cf9347275a0726da52ad3525ba6862ff3d066197d4feb2163c20a7dbacd6113562fadbd594c54ca58d5141ac34ca593e6e2dbb8482cfecf9171843ac5ef304e199dd2c1a59add91099a459e8c3a405a64f4f84a5e5754c669b7d7)
(br 53
(pk 9 29 0x35012d0fb5c994d0f88e592092f368ab8ca89bbe2a9d2db714c52d936d30a66b5e7c2b6f26e16b0905ed0be693c1e46aab16176dbdf2d9361369e934daf0731a7d08be77199084c9ad56e57a323feb34e316e985683ad9a409147c7f4619cb8be33454d4a86658fe4d80adf9196c93eb0985d3d05c7da6139165434529e4f98c07da1631bafaa38b5449eaeb1c4adb63fcd707169d0684dfb5a4d4620f67b4cccd5fdc846aeb450b6b8520be9fa9ba5b6e68a0a66dcc72cb77720a7fce865e6d338a2a78b49e5260cd011b75cd77b5b67f38af567e910cad1205f357a5c32112d4dcdaf573394f8dff2d9bd84b8d4f9c451fdcac8490443a653a6c9a3e36827375c0e509cd4fb09bcb4b64db4f493484a758a2a49b0fa690b5c1cc66a3ee1ab7e10526521315908aabaed376b3b85aee9b3da1606c1c83a331e98c6ebead1df)
(pk 9 26 0xbaec2ec41cc9c13bc4a2e18a9c1a933b8ebf8cedcc1779c70ba325a48098267344f293e7d283ed89fe6079373ac68a844ca789fbbe02ef1b8d4b6db0a7cac771d0ae8539c564b3350526ef1ad0b50ac0b8bb8ebfec3296305adf84d375053591351a8f918b464d3ac9b147f799bd153c969b2e7208d53c34133d4981a6a9ea0e964f25a133d529c5b3ad21f0c94ee2504f683e59e9619fd37176082fa9eb4e0cdf94f466db84a2fd053677958a74cb9cd3375ca738a11a7a58c2fbbb0d077b541634aad0b6ee4ab7e1f4f526069fe5c84d28c5b2c9bafaa15936898f487ab9dde4693a9ca796aa827cc12de11cdc329d087ca79726eb82b506dd4f5e2951d311b8a788ad7d520ea4d53f998240a0c3b443fb5d35480cf50244e3799a89ab8d3d59e9ac16ef9b4b73ac1ead5db5f4914b47483a7ef258e1edc2bb7925fc4b4bcdef04ca8cc6189d1a7816ef6ab88971784c8705e59853ad8c7b7489e3915bc09b686fe9c4697b7e3fa68adae6b443b8822b779ded73c9aa2334ba9c56d71aa795d8e249222b2bb96388d5ce9fd2453f1dbbe127141d452d6fd2051e7))))
(br 127
(br 53
(pk 7 24 0x9a9705a580287aa46dc6d22cde69f8550d41948bf8223bdf87518ecedd71a0ac445dff572584836e76643ace81c8435fd33971b79c61bce6742522115fee059d0ac09f6ebb711fd352e1e8355e468bed30520ba4469a9e15480a5627cd305d2157da935794e3)
(pk 9 24 0x1f8394557b5aca5df8fb9ffd4a93c2af2dfc9b8627c18a518efedc7e4f3a478ea130c74fe25799bd5eb0908688fb7af282af290127a0d3d514f241667d7a465fbe958b40d4f0aa7c61f581a5fa9269d0872baf1493f0c713f85df4051e4a4bd70341901c65b8f4c6bccc38247b3a076b93bef361b043d31a17a5e5bcd279f8111ff8c963f57a548d067f0fd2f08bbb73da11526123fdc3f9a1570c192d15c8cc39d32f09d088cfb35b6fdd2a2b4190a7f24602a56dd8c2b9f8aa1547e12279379d2e5bd79f5fcbfe58b6b79a614b579fd343d5c68569a130e771c17efff73ea314e18b77fd711bea7817fa3faf4527d4f832bdf41681c8ce8bf1d42419079e0b0ffe9bbe265b8eb6dfb54dc72a9ae5c27cd465b8fd249a250d26811c721eddfc2547a0daebd2a3f93d06930bb8e52414e2fa6d7ee5f9587e10eff5e03ae09cc69e848142a241554102fd191fe7d4bdb64d9fbe392aba30f8c1e81c2b8adfba90ad1b0c5335ae4b1fa78324f2360a4ce88d089eaf831fbfa4a9fbfc051e7))
(pk 9 29 0x4540526f352d696d858d1e725ae05f2c323ce134aadf5481d564ddb415ad355072fc058b21d77b35ea615c34faa410e2daab4e9abac2b8345b8c561f3694b5b88a43ad56ed6d50b2dca58d3cfdd6e1fb227f5949fcc594a9177ea9eba55f382604cf0d6d8ac03265d3eb88be9f2e14d95058c568f4b1d6a98cd53d181a6a55b0c167b60aa66d099054d98d32415912fc5fe1079c46a321e9bc115248245fdcc2b64a8f9652a46250b97c76dcb73dcf84ad1df4ce14f93ed0df3b6d14ba1121c743bf4937dc4be5964b24821e76ac7a597b30864573571548712879ff710efb347d5d0c902ad1b4d4f6c28a5f1d26cf8989bed2f83c55d9379ed6863526e7cb42250c06afc814da2dbd94eb097bdebe935dc9112856e2c321c2343a94a4c662c34f0f4aadb8e3ac253a2d4d91e950abb0f503bf7799b416d6c14f68a3ba4d65ad7670ad3e5a9646438eb4a2b43af)))))))),
(br 66
(br 166
(br 143
(br 174
(pk 6 14 0x10c0646efcd57f4692268ac10fe95aa2367961f9d25bb91e964939b51fd68d759156ef66b3d96d9)
(br 104
(pk 7 23 0x1142a3d232f476634f04c8641db307ccc7f10c8c2c7f8f269760209b527a757b36cce238fcb2296b55ace6979824baf4522a3241a73bcef1d0109f1cfc736f1e48e4c4466ad6139bc9ca43938ebdf8d5eb3f31d5acc171abde63f264f7e3137e1)
(pk 9 28 0x3dc138d5ee9e1b4780bcbbfca5c9bf17a250aa284c39c71a13a913f379489887fdf8863cacac47a613b0fef27ea464ca44cc7b8586b488183b19bf8fd555e72f52ae83886336050e7db1cabc363567aa3086438439fb076dd9843086a1bf826ea6b5226a553bd489c86607e41ce3f79153c8f42a73d455bd4395824bc1e90c361f8e70ecfed42a4f546395e7cf3a3c9f3b918643e1fb980d4fef8af7f77f20b38effbc169a3f018ec84668f938bcfb6f620e7e7f6940e0b27adc32a98ceaf6dbdf53a2aa6ea1f7987a6f0fee48b8613585621f3a80e7aa39b6f63dc7bd3b4ad2c99def9680d15856c033f972b139b091df1b648b23257bb6473d96aa6310f527e41964d0fadf84c326f00effa5d14db335e70cc8655c6a067b9dc19139e5a51658333f4bba9de9e3b1e54e7518959f7e7bb6cdb670fe6a5894af55717a1384c43af269d1dfdbb544ac6538996a68269e0f5aa5c78eaef33ceb225188584e0a93cce9bef9e6760a9d4b0e92d3daa0b7953eda349)))
(br 171
(pk 9 25 0x252c82c038a2ffd405350a87d532cb3965cfbcd66657a2a0e150e752be99d53964b8f17c86593a3bd7c8a168c141efd6a2fa4703199cc434791db9ef88fe80cac467d4055780c2c74b7ef4b60b345285a69575119f480cd52fc9274bae53e770f91c93b9a5beea8e60eb3b09cc5b8201ddf3d4b152b595e03198f8062a696a8a2591b3cd19c169eac0ae3873a8a945e9ab579052735a6854d4325a8a33b9a8e79c97829ec8e2f48cf6d36302d8715acb481e7c2f55e9b2655e75643beabad294a3a3d1ded782a691abd19bd5acb489c038c12c44696af66d29ee5c6ac85e9cf54357b80e05919b33a2d02f58f496c8a4de48ddf886f7c5ebdcf526555a23996b5a8b8e13876ca6f208f70d5baa648e956545c82513a659df01cc93df4b15995e48ee4134d16a9ed3557db)
(br 101
(pk 8 28 0x97366520fdb3af7660efa2b5f949c7263291dafc9a27510927e661acfd6f54d37b3b94e29d2047715147cb523c340274e380b4a3fe908965399e96b22bdabcd426c6422b4629c3274bf0e868ec6642d62b350324c465ba50c8ec3fc54ca426309f8e1d57fbe09eff28ac4c16cc3309edcd5ac6a265f935ece390872561a6d84cd4bf1099bc9481866967e71febf85b3f25d29626712f338698d9467473d8acd2c33409badb89791e824ba13484e037daa839fa9aa52136674a4a730e2b4a334a28a9154e9b5922a6e15210ca5d68a506d39ec2ab21394936d623cfe2954961fbed38f8ea3f9844e8fa7619bc0d8b5e2d5791b5ef)
(br 185
(br 151
(pk 7 25 0xd0b1fe112d31cb7b8d0346541339b349c758f0f4a53e616304fc9f6ecc209493e9cf29b13d18f34123059ec1a4f2b359281a19366c2529f27dae9c8d37489218f93fb7984fee605817e45e894392b4d71cab93e296e736113e6bcb5)
(pk 9 33 0x750ff0bdf0c92f2327b6cacc85e492c35fe6f0f455c03b090bd5d1d82ea3aad9632c167d52098e8bf7d0b0c93cdbf2a52147826be13f3276d18bf19fe75287db6fe3dfe3b3cea452736c4e60a4a3aa7cce239dfa1547c47935b9b74a4b6da48b6a43afe7e5296c4bdfd381e8fdd57fa95df82de4564279db7b056e6aa8fddf8e406f6bc97e422ab200e280683b6e69b63d22a41329156cc38648b533988b367c0485e43aceb73facad29db6033fb196eb07e71c6af7e8c72be5389e28ac0642b733ac809fcc2161a6db09ac260ffd2f9ccfa1609bfb0cfc7f05a9c34a706a30b495e48e62a092be7efa01cde7f01cf8e6f636ffe577cf65a1f80f0add073791be8bb61accb13e8d3e5cc6d56b2a735a83086afbeeb4c87a1917cff26db896269e455b13de4cab7612c575d99c324554c3568f316ff3184c1b550bf09cd7f22a91d4d6c9f49e930aa5c7c49929648a4abe9b1365b592f366d579af533b22a9a4c32742fc2c4a1933b5ed8f36a9a8c7bb091864c393c3e5258b1aff2db589e1a01b0476aa4d8a45efcd7aaf223edd3e9))
(br 87
(pk 9 27 0x27abfd177e4d6949554061ca6a5dec839f908088cfe260869f8e029a17e074925aa3ebfcbaaa4b9f84e585f2523104463f6abb30fce90c50e893aa3fcb77288548daa938fc9283ed8157138159244f7f4bf7f49cb47e5f1dd249604064d84f8e564524faa421589496325f7f1fddc8abf124fc460449db1ffb3bfc15a351af1fcaf31d10cf4e5a7e01eb39879c5f9bc72493d7b0f5abe48a96a2668f19d5e514b8e4ee33f2a4433edcb294c4d5efca546237b88d5e7bd22965c4c10e964e1d919d258c4f67722d157add34664b8c4be7e23ced18ea49a4d25f4941c27554662b4d1255e134ba0e55cfc49d50d17c263af283909dc563b19818a3071b676959e7188077ab21c2b55d7f8a5a27252206230d28b5406f725afc839987226232fc219997577b32add83e496be157a296333f15771c72ff89dfe4c53fd26ac8aa390836ec6474d49d8210532392d2b0ea485eabcc4bf25a145555df8927e77e262c9d03e38158aa35f1fd4bb6453322ac9f28f4f)
(pk 8 29 0xf25f9a82c2635db2113ddc5a561b627677d7f1fc9f44d6b2c24f0d1a96834093d4db7f059d04cbef32e02c54760e124749e0b390efd797b69c098147964e9aa4e1541c25469a4bfa4f1f862037982d7aa6be77d1caf384dfc036927a5d041cc997d35f4fe4f5e71f998c140d098603aa9c72791af3925552b0076ec1545653e46c35541ea6c93f300e6e5a2d9a2d4d53a583daf4fab33d80761f23b3f41c2696d20b4c90fac923856067b8f7393d8f71d8f437e15dea0ec7a2b4ef85e5fecec34d58a4e33f1c8dc82c27fdb057b64216f1c0c721e70f4f66f61a6488147e3f8347e39214791879c3d3db0c3fef8cf5549c4377e3ff96179bea5eca352b31594352a5))))))
(br 106
(br 137
(pk 7 22 0xb51eb5371f8cdd53edb232e6bc162e53eea6f7dd6521d586b2538f4c779934cacc6b91fc5322c633234c9dcfe155782cb6b7596bf26997c66e3ea88f7dc62aa6e52d6af6d8ae45aaadcfa1e6bd515882d9ef1d515cc730e5e5558a6ab95fedb61b59f4ef64fa5625f6e69af475aa36631d4b56d4a9f453b)
(br 87
(br 180
(pk 7 25 0x5276334b932fbb377234b766635f199d584e61d100e994badebca3a42b7b82977934b1f97d8ec8e8eed3ff34cf9a432a23f795fe3b2fabd68de9e91ccabfc858f58b4bfde11c9a5835cdaaa47794d7334ddff4591dbbabd869f41da52c6180e305256aadc32d61a2f5b67ba5cacc7bd288e27460a8fd2fe9095fde7dff8e8be79d157a947e739bc7)
(pk 9 35 0x9617a3661f191a80a13296daa62ba5d823a0247de0f259dc8dcd446b0f43c1fe1afa2a91a61f18ae1360abf4fd47adf8091a97198ae1b0357ca196c69c6fb4dded57bc48baceea21521c5f0f1d2503c5f73b704b155e52db2d91c1e5973990ee99273b04cfa7ede22babc8d0daab17bcfa7466b925e98bae618bc572f35fe3349886bf3bf6c23132fadd557ecb4bf47a65e273a27d779a25a072397ab25fadd3709a4cd666971da8a113ea5dd49808e7f4bf2b17e5f5bf2da0ea9acabc66975cadd4446bbb6cef022d9daff0c64c5f57c79f8229ffed6fc038ff0ab4c8febbf694987284ef5600e431d87e042bac8be7f8be360aa35b92c7e1fcd010dabd27de77e3942c9f84fe959dff1aab8fbfb39182feeff3e9c684a2b6f0fd44deefc323b3bedcebc485b7c70bf4bbf6ffbc52432b977a5b191aa51fa3d3e6bd23a330dea85fef0119aa661d337e77c7a4d6fc33db55767789948c3ce57ab9df915290e462ff9a126294abcbf7788ca55e62a577eab855b6fddba1eb056ed5d8ccdfa4a2e6633b8ae7929beb11baa6a96bc456336db23a66997d6ca56ab75b9472db5fefd9bc048d78919df9))
(br 112
(pk 8 23 0x27b4cee336dbcbea8e331a8ad03c6cc6c8a5c1e3be77d3d798cd2e1be26466e6959b915f8edcd2c8a916fee3fed26a333ed2e7751295da513dee7d2fc665d329e7467cb28d25bcf7aff79ad293c4d57fa4e1605999e4f33f5e7d7713df1219f539748363357969d2944309c7555699301e78bbd575d09cfdfd0e7df798548dc710d3d49125f4fcf220bde0d04ef72fc0706ddfb62ea94369e8fc293f75bdff4faee77c997f829e44f91f7bf729699fbe188692625288e7d868d8a3e4d2be75b9f6972353722bdded6990e0d6453d73)
(pk 9 27 0x38e21927fb2e8bf64fb16f1adc6b3720b9b3c7d58df3e21b25fb9ee41dfc8e0ed9632e9a476be473ffd07a27073bae3bbf57afa13e0a71cfdf9db13c3c1e8688c592a5e3e5a594c3bfeaab5b8e02461576bf236973fea401d1a0dad2dbc4c3177c74c57f8a79a623c37fc60b378b291d82a2b0ca5eae1e91a78d2b2263f69d8f3ff4b0db7426d69731a651db497e7f5ccf8e8c6ef8a3b2d1d30dfc9e848a1fe6457907a8a3a5ab759937d3ec9e7311e1b186b7c948ec523d3c5b6e42b229972ffbc511c9f64385b0cb69f2284d3c0b6a45250ac4e79479ac9c6eafad3742677d7a4cd52e021b21f193243bf992be1655d270d8863fc2701e389e1310c0ba233fa15a7c3c3b42499d17ecf89defa4f3104a76c6777d19ac94476ffbcd867d864ea7ca5fc09c7f5ea5211d4b9483c8eb73fdccc846b9834f74f5de336da4e7f37ae5a5ad3eb23bd5))))
(br 202
(br 116
(pk 8 21 0x1627d7c4a1b3bd1a3d2c56af73639b749c3b9ab0e658bdb7691cdab5959fd7fda9729dc16f8d2ddcd4e5386a7a5d79a4e566af63497b605ee94e7747aff05a4d5e3341c71ab723492db49dacd4ff8ebed42a33057c57f975cdbd588dde337ee4e237884fe8abbf71e4f958034512f7b48069e2b5fe33960a84deac051e335febce47c9ce4ef69069ad5438f8487c1539497d99aaf383526468cd7f9f85ff11ca3ebc2b11f7edcd1a8d434ea278d47adb1991ac2b45b5d35cdcdd773e93c16e64dcec4bfad6936da7c16ef249a9fd91186ddea74796a1)
(br 236
(pk 9 27 0x1eacdd3b38fde50457494786d2c726e9ab71cf193866fe789dadfa5a3df40f7e925b6236028a1bb97ddf9ab5110c5fd6938cef56e6d44e7ba3dad5dc9baa4d2368c46e6ce6fb378b8ef568f2f89843ba7727a5925aa396d84c2f1ff8e6ec9df55985f491a51ee89226a24f1d8e435571dfa4667747aff0d9eaf04d56a397d4d81cae6df4ee80a992e38872de26d9c9865ebd58ecd47faff058722ac18a3f8473f894855397de6ac66773eee8541ce395df9f78ebfdb60e54924efa3609855c7f11e327391fc2862bba0efadc72aa97ec33aaff77e8f49de2c15325f7d592730fd59fdf44a4391a49e6b57b84b899c78a0b15adf96a8ae49b0ae2b77fac354c66453b8cd87ba099db6c53fd21dacff1ebfc3ebabdc57451c6a5b75cd872bd58ed72921efded4fc4da2adfbf6b22360e757ce133f0fc86f1fa3c71a651c0b39198342a1b2f91b490823f7d097df4560abf655c6cb274856839fac896b3de1b788160d19a11e382bd5e0cefeea68eed6150697c43234dd56de1)
(br 226
(pk 9 28 0x268ff8ebfdd9a4c16a9867ba1307ff60e427f24eaa1d5b8e7341c2a6e8e50d158bd03755cdaaaefdf518b7e063f1fe395fea98b30e5216efbe3df1293db950156e34d98ae3fc728384c430d1fbf60b7d9392e29e4d194914ae49e900c4cb4efc7f8357cfaffde1fe7f058e44a2f5aaefc5661fa7def0271cf567fb66ebbc568adb54cfe9a03210991a3421dd24d19c94ca68814ceaf4ab80bd583bc0fdf0d5f109ccb4a48e9b5573610f8e51498ae2180a64846b3720bd5a6b9b71cbd0e73b9fbfadb1b16ff4b8e80a77c9dfb3394aa62b09b5413fa42330127f889796c849e01db09beadf8e416afab736efdc749cf7f4b6c9e3fc2a52ef0da31187c85fcc2dd692e9fd64b51a5cbc4ec4686de2e6d5de4a1a0b21c66992bfdfb1fa9f184c6cf6c57159cc20b5a0e469dc49bb873bf803fbe3dfef461991a648fc40a250dbdf55668fe550568f8e77b5af)
(br 206
(pk 8 28 0x355ed7be4686ca1a4cee838cfb6aaa028addfb7280616ffdf031db6cbf0b2aedcaefc5515810ea8e80a8cbf2d912d2586b5a0e5f892b27315a0e5a2ab5ad8bfaa93ce930dbbfef1dc545f58abc465f5939b19dc495227ad578076fc4946893ad552fddfa4c068190c76b96a7bf7f9ef89e755d26b7e80aefd7fabfc54a12d2e2aab82b1517a8c9640a2a90777137b94967f8d6df96feaa0b30c0520e2b232182517bded52f8ae3b0aa5c562a898bfe3f407dad5710ddfb08adde4d8bf8bf55ea9804b36daff3f1536b2abbc169677d795715757928abfd1ed99229cbd031d89372db21d19f55e5618e5a894855ad1abdb643c1ca9bee1846e6c9507618edb60595a6c46855e95f4068c6a924b35db29cb3d512e8a17f)
(pk 8 25 0x6729d4ac9659d860398751c152a6a649620e77b839f905cdaff2ffaa9baab839cfd84248a80a3c06217f634ddb08c57541300fe24d2791a4601c1321596d97c8723aa9ff9926d84d2f13ec5d56a3fb75e210582a21feaa9a68c94c68d11badf39559a24a7d79ba2342d55779bb9e70250efb3ed88c729dfc9c01fc477bc775f5571bbde922499d3c675559e70a86edc6d8d9c8d7541535992035184bba5f3548d6a5b9c8ac9e5229ebde55c55c662a3da1b6bb6061c69571fec10e533ac857b67e3d)))))
(br 70
(br 238
(br 236
(pk 7 23 0x3a473bebdfd9fb3a92cf38eceff56311c848876a2fe3fdbf1fd362490c1b1ff36651249ad4d9b9b1fa9473dd23a349df3f9b317a391f873a95ba0d3286d9e72fe050877f8ebef82b6a8e4be92ef5fe1b52c9ce6c0d49f11fc8ccabfcce3101ea21a4ef7d4af13ab0687391c37c7)
(br 104
(pk 6 15 0x1bc73f7d7a0efe424f1c77f469bb82bc5325aefb9b0872718932357acca05f1265e6c6d47e0de387a759ee8c7f618fbe47)
(br 102
(pk 7 17 0x30503233babd40aa3fb2c4b4d537ca592ce838edf27aef81ea7ee91323de7efc9ab3510c2c06059e5cd2d45bcb5a46fef4df7c4f515b9839d1f741db7a6ea9ef9f9fb8fcd587f2779b18861ce620d)
(br 46
(pk 8 32 0x3aceee34523b1d63323e267a7516f2e55c8649e7eedda6b2ffb49de3e375ff1ce674e578a389ca8e431e962c303d1da6dc70c93d371bc8e9c47538ed7de278aa73226d6226da93253b799e894659323fd39d9ea53858cccf50f39ab3387a3fa6d689b0d27af993d66944af1d940a8e9cb5e6329d11cb69b00ffe16f93578623cd1771a92b106e0a1ab77d5a77d394d5b0c7895ec785da340eb66a3ac327b79ba1a0181a929b197cd34b18a2e4ed3447c30fa5a2a3cbe71c8693b74fc455ab2630d22d3949cd6e1f79a68b6ef7d9dece0fa5a348aa73f31)
(pk 8 32 0x2c446773029fa82b9679ea1e73560f936d9bf505153471a40af337b577c71894914c90f411bfb398d17a156056aade7ad028a72fc9e7da8b1d02b7886ff88141a588fce39d45fd8fe579f9377f86c38fe59c39dde8a936a98d7ec0cf3cd81aa054d211986d1e992218c49eef2922720860ba446752456e1e731a58fab3f7fb896259dc774e53cdd59b7876b56586b74e5799ab6305bbb8d6f29d48d78e3f799771ab58661902b38acc7f3403a2fdc0371c346f2b30f5464c96efbfc3f4d2fc1f4d234c4de1edc8436aac4c60af1cfe03319fe050e68d8c5675e8a4db5761e706bcdeadd5a48a2def34d356c8bf70687a6bb938de93291a05f10c885936dec0a7f1d232d0690962f31fee8a73fb22a203504a05f15cb794ea05316196bcd3705)))))
(br 82
(pk 9 28 0x3748fc9b2d91aa701b2760ae6c325b53c518761e33993beb4a2a43e2d672816943df1c80f3d439c3e4699c86281518bffbf051c9dc437ab5225a2059a2b21297799dff10d5e1d9f8038f97dfc60a00f35fc622054c95229626cadfb0f810874a33a9447fb52265f27edde31939d6621a9526473297ed4218d8d4a9aff880efd22063f92c0d0342939bbe923913604af1f12472562f803858d8853436c3670bf17554a4d2d6aa6e3f6aed649cd4a3b2e43b5a61cd52f5986bd6601e2a9fc83bf3e213c76f151492e7cb1986c6d57886940b4ba67a8769df1f964a39919a6ac61d72ce2d99c36c6455a4316cacc3461cf5f1034b65ac6529be0a59f1cfd8d4035f2317aef14ffb23cb2df84de2461a313bc0807aa789de38ff088d1e1ce6a3598865f6373637edd0d33d4071d1f994761ed65a2acca05a5007d50edccc3030076ac00e56428e2b3314d1786ef89518ad1e2fbf8cceb346874fd241da3670fe948ff13b84ad5847f421b319d67cdee8923fd51ba6ebf98d2c4ca475547ea48b0557a1bf679c36e6defaff49d327d5de7)
(br 250
(pk 9 24 0x3ca940f50844c78af91ae436033efc973370cc431ddd0076a0abaefd13b91dbdb65c8218f5efb1b7a9f7547c5bae6f22fad3c69cb101c4700e2f1ba6b3d64e1272180f3253be1c872be4669ad88ed42f0307e9403bfd34c68d5784d9c1ed13ecb14d07b4e939dc72bfc8ac34d1d328cc36dd47808075669929dfdbf563cb78e474069ea01715bd454ae65caff80b6e5892264a88f4acc554d3b91eeae67bce00ff6ef356c6f12fd4ab2539403994b12d238476fdd6da6e13cbbcfd81a94d4c4fdb188da730cb31ee8be0663b93548d6ac30e68ec9aaee39bec8a7973231cc5564ee2535124b7e39d79d27d500e88e6749ede202bbe28ead08da76eb0d725a4f5931a1e99d440658cdc21bf63900e96030076f47039bce5a4f1d51a1efed443b5517aa7697880f029864718cdfa0f5765deb91eb0d3d5b80ec0a77610d2686fa57d4e518aff06dd5f9b)
(br 274
(br 184
(pk 7 25 0x1ca913df73248593675102a911251ca47cb78df814b5de3f11bf87bf75710d7276a51cfacd814cfcdbf61ded8469d8bcc652b7e19b6e6c4377bf779c4274938e5817e972e6dfb49c3493bd5bcaf3e1)
(br 208
(pk 8 33 0x13d54a6561a0e42026ccaf2f4be6a97c754c26f2ff8fdd9b3ce0bde38fcebf8ce2f1bdcdfecd77e4e239c9aef8f4e3847566decf38f563d672fa7288dfd93d4038bcf567e926dbf65f502a3c72cf38815cda64989c73fbaccbe2051c80718927e9e5aa361c8e82c929a0d73603d5c70bc6fa501057ef886f71ccaf1a7351f9fb1e9c7fa19c72fdf96dd547f0d36d1ce39fdb73462d766d9b6491da9f8eb4914e5188feb1788e5271cdbdfb2680e47007fa2b32cc1aeac2951a28fde2757c71c9086c576052fbd5b6ef389609b220392ef39c7a051f9afd6050694bef88f5459b09094bb6397ee91)
(pk 9 35 0xc6bc834eeb71ac0a992bce171aef16ddef6cdd958c0398dd5893bbdb6b6e60bd79ddeb11556f188077f1bce7aa78cd1e75df6a93db6588eac5eb24fe652dc8851e3a4ac900ec2992c0af56f14718c59b2b02bd5bc579d861b829aec636913386204cdf2c81413aa841391d91c96be6ad55bf54c8c977fa959e70071d0591473de2cd25261cd2299208205f1ebcbcebff02872a4454a5679d55e6ca05679c9327fd849463a77354c97361b6056152fbef562580f1cc32487c763acebce99247db12dcc75776192f1ae4b534774730df5554d18a32c93ad1081416967d3aa45cda4d5ebfdefb3b3ce759d28b7ea9c0e5f8ceea1324edbf8627fcaf4628c9b45e3aaac26749c3d0d8686f24a9537cb028dfc706a9117ae6dd98a7bfe4e9ca02bcefa3be33d4e38c693aba978e31a05793aceff116f3b28fdf59d5415fc7a0509bfb3ce40a1e85e6bb0a55d5dfc1abfc40bc724e05125f7549ea95d59fb57d225e75fee6c2f0f5abead3245f6328140a3fdf1fb759a4c9cc60fd3a9433d1b7eef578ae3daa9a58176615e39dc758298e4ebce477ef6ce3bee13f)))
(br 160
(pk 7 20 0x67fa578ebfa64a4e07a4bfb18862e3f93051798f0d6e459a29b2592cd12ca6c2609b1a9c7c31af2e4af97234ec9ec53f7273f6e6f77acc66878ff28a253b8ae961cee6d48af38ea4ec14469898c09eadfbdddb11c76b95bb0c4dd911e29c7db36d723d0ec9dba59847e3b55348d5283526f56a457fb6c71a21e1)
(br 244
(pk 9 37 0x1c9828ac272d26d510d7faa67f292dd363ecb13a7701d3ab9d596ea4889b53a7a525a9bd67c70e4b2e6ce19ceb787ece9b31d97ed2bfcecdfcbeaa80f1def9bc2088781431a4439c49f78e47485aa1da2bfdfb2d4d09963271fd6e598b17ec1ad525f7e10bcb7f56779eaceb490b547a00e90be93de776a84c134f5fcf5674617549a4ffb035de363fbd5ac45f670867f1d282ee2b3f7abf4bd3e88f4774b24471d960bf22759b396260f50d3ea78a05dd1be6c605eb3012fb08ffdf4a7793c311316bfa8f903b2f4eaaf4bf50426029393f8e1b6e87a037abdb013ef10feaf3b557fb9b5221ce3b97c8c66468ed4524c3276d9fccea56e8b517c934340d1680f32126287c9e191da949be58cb41b82915850801fea691cce2185fed3cb5536d41d99b9b1c9dc465eb8edb2e6687ab749d2e5f3666eb536d3c47de3f9d0432df20d17a331baf)
(pk 8 23 0x2f8eb990c2f69572ef1ce4e1581a4c631349ae69c4be38d79b470778e9749b55df373dff2a26138e8ed511d62db679c077f8ddef10c663b1ca898f493c46bf8e674d517a9b6f1f52710cfbc75ff2d324066f2926cfa0397f966c207a86f49791cf75dea23d1bc35524bd528eb6d550e6d47201c7c86c239e0a2fe8afff5637689fceea710cc253b7af9cd97a336d982a953c756f5e355288fe84d2734528e932ffba53b38bd5fe2f0c896d2dde3adeb217a7ab7492ddcca3649873387a31e0ad585354a621828eab58642aa80d96eae9a4dac982966dd00e674f5856e61b769579cdd3ad50d)))))))
(br 82
(br 182
(pk 9 25 0x1f50da53eb7e63485371d974558d86398d90bbcd9a6e968f34d7c9ea194a287c7c64b1bf06ddcd3c37ab2945f3469630fcdb90ccd262ffb197d3739b549f2d1bc54a482f69dfad7a94d38ea529b06d68b4058d91ae4d34466634dd4200e2f1563259893c42760ab9b0dab34875fd91b4b5443966ab564bdd479c7f1c214b0d3bbcfe8391affb0c02b4261f23f588d311ad1a664f12629f87ee2f1c5fa2a9467ac2f2eaf5355cc031f3587ca58aa25d1f9cc8709721b4d89a66735eaa2f152a66fcb60be3d69e2733b30c2ce28074f6a7ede2dd02d0e3390cb97f38fde1d9a5d6782986038bce38875e8bea2463355c3553b0f8e1ea7840a21b0c2f02d4b3d4ab9c72353c1bef30ccd1e1bf2ecd173ba24c56992df5677fa46c9e7f399574d1988672630dbbcd48ce6399d8cc7f00e1ba26eb5abd528594a2a3d5c2adcaf9cee13158075f23351982d3d433dd1cfbd9c1debfe2abbdf0d87382c03919dc439a78837de71dfcb3bd42d84ddc46a1d2e5f778b42f8f3f02c19c9a347f1cc797dfb71dde6271cf13ff4a368f3b974d462467ec54431991e7e46e1af)
(br 198
(pk 8 20 0x1de00ddf869f645188dada8341377dc87d25e25ff1e779abc5841eba3f67666246bc524bf17d3c56ef612e9681ea778d8374b34ef02c6f74ef06c1e86d79fbcaff11573306c66fd85ea1ee84c2521c725f96097c5a8bfc71a435e2696a2b0323cbe9e248ccc403058ff5fe31234a586d3398ccef492bd3c56a23b478c77cd199570ae3ddf9f8499846c55fb235071d80dde133a0b3518a6b8e4f1af8a1)
(br 180
(pk 9 26 0x1798293bf34c4ba921d4df8d15bdf2ae157934b1ca427c69090e657ef74312198286b3f7c39d79ce47c6a4f786549339660e5d50340c24cd443f1add5e71cad50bcebfb10291a392ae2180c7f7aaaa01c2b3677ed649cc7523c60d319d83a9069433cd75219d278091cf9620d119d9947b5d45e9944d81c6ab82b9d9907772ef0ed4a59a886466523c0e0eac9399ab7ce65292390cb30ea6bbce652994b97c1a2b638395ed233a3291c8ebff7571353f8280e03536699abf26a94d28c73acb96b4d06ea9aa239b8627f558657cd01355d5cc6762f0774941ebc9b1f25a5dde1f2d2354e3a878e018e582a9152bacc2ffbc4a3b90ce6d184a04af1ca23422be38263503aa81554c7398d33872b9b498e401fdfdd1c7af31e910e186810c1bc79ea25fef99407ab0555443ba598d4be28c997ce3c0e772cdf8d67ef97ecf383440a136ea480272ba71cd5262b5fe1305e435eadd3f374ab894674f55cb9b6a8a82a3957f8e6f381de3bbe6ac91029c72b5fee6c722b97c26aa85e10f75aa58d02fab)
(br 160
(pk 6 23 0xce56b96193d07766bceefcca31679cd526dd4b0786beac56ddef19a648352681e3adf8ed24563abbd7faf52efc68ebd98cd27fb39b41defa9177aaec28f)
(pk 9 28 0xd484959d8d1af3a64ee21331ac0d324e6bceefda982dfe12a86059fe35e3fab011a80fbc7ab395f03473fb2be3cdd19a3ceefd9a9d27a840a1b34d2ef06a79262303cd579c2cabbbfdd3746c2549f79874839e680b8e12bb81b1e01af8e441c664699c39f1d78e50738e79b0bfa5cd82c741e6a77b3b8e028f0bc262fcd00efdf88af7edde7ab8f212864380de3ba133baff012371c9e561195309afdea036d518e577ea8bce02ccc8d0ee97c6217a6af571cee13375a9ba56efc5fd50be395bbe2108e710ddfb49abe6d5e2a108e70057eb7e1523511d4e887c713437499c9e38e6719cb3611029cc72a686fd7f9743df8d0bcfdf3658a8154a7ec1779d5500cadab2cd54d198ec8d158d50d0f82ff615e38cc74d46a061948e63472d51c6963c71caf1c159e7348038b6478287c9ead677c9b861acc0f518db24c4588357283bbe64e3962230d55c2c9c166a655986235988e58f008359cf16aeaec679cab98ae82bf8d1d6a834063d6e86a8f518676b1e4eff7e2f959aa0461f1c561e8683d77ee8effbd77d585d3598ac3c2b335e3bc4051ee6dba3a2f49)))))
(br 46
(br 226
(pk 9 27 0xd657199f87a3fe312908a77f2b02afee62868d442e9cbf0e70a9fbbf15d076b10c55f74dd730862a6ce9ea50cb66f2e82db63b777f1cd728fc94ef22b513dc5ea693dc7217be2b91c9c4f57f030437f5a0cc8c557d5e97e7ebfdc821ceefd15a4f77ec5ea0e5ad69380c8cf25bbde2f975de60ad593cec2fdadf8d85ff27bbfe1b17f58ef8874b4be1577b0c7e136ee12d13983daca2d28c3f5f10d3eea68b4672ecd17536a77f1f3e37b4b6d571c77843401b4b54576d93c568c0d49bf97c47e44c217f13e56c2a45de027ef1473743351996937628768c8a3681d5e88e23e3c2590227a81af88d730e732fe5cafc99f10fc73ef692791f96b08f87547f22c986ce6ef1f0ec1eeb1fd69a43447734db5021a349b0ac4c73937f3492867272f84a362a9a856f7d5549cce471f93c5571db69bdeaf4eff129cd78c36ffabd0fd9c9b35dca64b9a21759e693545ff4fb052d8c4d5b5be7089f69b8cedea4996b5bf7b49e4de189e7317cd98cfdab410f747f84ef1efd7afdf6c5a49cd01d829fcf1dd29d34e76fcddc2d621bbf0ccfd621fb4b182c8d61399df9af)
(br 156
(pk 7 18 0x1964c9b25d3b18862f41981810a825d2be454f15893354973652b70e7177e35fcd75e2bd2d1adcf7d08cbc72d9a409ab27f9020557cd4dce6d65f87a2b4901a2b0bcf78af779363353a825f3560577ec242fd927e5963c2dd3969fc67964f0fa34af16dad1a19dbf3f)
(br 116
(pk 6 18 0x479ea938193d6c92f2dc7a657362b2cf7e5d97579dd2d4e33159ad18064a5bf887d828ba479a2355d2493b8e364b24fbd0964363a21331870b02caf74dd3f)
(br 206
(pk 8 27 0x175d8bda70f86ded168de3b4da729e53beb1515bf6a4efbc909ede4c87da8f39e5af08ce216aca17d36c38c3fd39cd6e21b1879c9387d8cb4f729d71ac33d4cf2c996512ae544fb0f9cca58fdf617ee493dd3256f5ef9c2fcf533bc5fbb0a388e679a31b28ceeb35bcefbe719d62b947b8d5dbf7bb8d964d7ef5e1b0149c2c559f977e4bcaf2bc79fc4ce07a8fe036ac2bfbc8d4b5cbf8861b5feefc4d8ec07a8860658a64a911ff5762e3525fb9028ef6a49277d180a4ec2f10d8680b154b57afdbbd410ae9675865bf6a77c9cf314473b2fb09f86af3320d0353649356f687c84c3aceac997240d3cf8b0e3006d5d90b5bf79df6178a39e2b11ff499a37bdf05)
(pk 8 28 0x49c0d67054993a0b778194e7e26c7e3e06b75e5572abb13c7e3a1555d3256e1cf5e1d3cd790c7f15f4e24d125ef69432e4ef7457766bfdef90a880cf24ee1b016cd03bc75df2fcaf4f10c3668d49908eae545def10d8a85cd7b186f5df7785406f1011f2bdde3a50d1e5f9ff582a650daf867d6b9618648d278ed3759215113608ef90a8e36a5790eb96180c3b4d8ea9e64329df8bbaf4924c7c499399c77d78e8ad6484bfdd0d9dbf7922790c06358f93c76b242d57257f88d54e775c9080e64af230178d1f56de398bfd6191e3aefd13751c47c8e14d)))))
(br 238
(br 102
(pk 6 14 0x8ea560a938c4de6569272ac48f012f9aacbda71d63320bfded2f7d863aa265039a0185540a6abcfaa19776bcef3f0f19dfe3a91018c5fb1e33595baa537f9)
(br 116
(pk 6 21 0x6b492654efa728c53d37976c9e256594dd14b2b484348e1f12758ef434e59e397a80f6f50318d92937b8ff1a7ee0323cd17d36bc313f)
(br 228
(pk 8 22 0xf7de2939c7fd86fcef2f4d5490488af1de4c6b050f3bbf49fd59efbc9f80c67dd3747ef713d7cae81ffabf2b21501bf63917af7b48ff1d7ec72ced5211e9349eb561e982b298d216a8d581e0f517dba93a3d721b789ab3d5b761d5ce6a0de714a3ff2037ec87577b994b139a29743d6e86af8e92578fcb27a3fb29ab3ecf23d311622e962c145a3d5ca4a944ba7dd12534b42b1457a2cfac9ba74dda52f45ab2e657a6c1ea92948fdd3f6b2bfc41e81fc6937169d964a7753a19a6cd3ac8514b91fea8c6a95270d918cb73348a931f6755e6726daa01ebc3179d245bdf8c4feba1a4d126bd8157abbf1fb75fb216a9fb963947)
(pk 8 28 0x1e49b885e54893be9221a2c3596f1f962d59683429f75bca7218e8fd324b10689262578c476bce46b257a7bc47f8fd5e8e8e57afecb26f18bcc9cdd794249c43d51363a462b16fbc0d3913d0a5b540c7a4de68b7d5bbd25fb35658a69c73f43ab9c703d5fb89b4f5158e5ba5880dfc7c6d028e5265f4f5313e379056e357aaf39aecead7f8a48807de237f4b086d58e714f8940baa0a886464d77bf61cebfc9203378c54afe35616d50ff5e3177aff9610cffc934d587a746ef96b1c8ff3c958347702b3893885bbeacc6a72869fc7fe38ddb2ee5f0349b6a3506b38d5bc7f21472814ceddaf140beade2bfd270340cd4bb34a529e4e47215fe1ce676e87b2c0e7dd5fe24cd1c99cfef5779c03d537534927ef7))))
(br 151
(pk 7 20 0x2b0e73b8cfb6360e77f0a93d070ccfc332b84c1b1c9dd7c47efc996ac7f1f82ddf8cdba746746fd89326bbae5a6fe2a9366cdde5f504261be39a9ba05af86cd4664f0ccfc2fcda223788a5fdcc7be03d59e9126e116c764da292f3a879c58b561b7ce25e724d6e936ba19e15a0ca64ce9a7306fbc9e1cf88b673a718d2f9)
(pk 9 24 0x61c47376a82d26469a48ccca74f4b93e337f51143511b349a636c25ca27faba5c1edb159fd68e8d5b8eb7e5cae412781ff477c45a7f08a39de46842b9fde4d5462b515bf35a11d91c4c295f24f5d91e5bc5b1f2c4f34a53ae9d452c16694a50f093c8ab45fb237b0e3e91b56a2fe4d5ca477334c4688d5cf93aba74993eb4f69d97cba653cbaac86d85eac4f1f16bda599bcd30bda4f5ca3ad1771530283895df886938ef2fcd6ea82b9229da0e71cbe2b770e8581f2e1590ddf9de77b26146fd289c72b53a2aaa1ceefc4a93c99eacccf57b66053df5233d22dd0be9bfa6bef1ba67b626e0a596b58e11de3d8be4337780a4ce65f6d887aa7e3ecb10a93d1969decbc5de0f09a281646560189bb3c71656f58baddc300e6a94e3935193695fc3d7765f65a9b93bf354a58e10ff4ec2aa8549ef177a12e4fe2393ea868323983ccd3e1b05918b51a078e82c9e4dbb81efb16c53da2d1ed11a6648cbe4df0a2936589fc348a8446886293da5441eb2828ffacd62a895647c424d94a2b0a39c711fe88d734c9fc030d6deab5)))))))))
(br 105
(br 143
(br 117
(pk 7 21 0x33c64ea1e93cc3a7d9c1b11067b67e07aeeb92d86d3e04db4f44832112ecba6f022e61e283acc419eb399b4ce9cec137fd0d61e66db2489535823f21c04fe422bb7e087cf6d5c8f700712dd1665661e9a6f52b48865b963208196dcf4d2dbeadfb5e11dc7f1193)
(br 112
(pk 7 20 0x978cee8289cd5b5be70a987731cd8cfcd6d996c163a8bb31afdd531d4f5ae945d589869e30e5b1d3b93d68e6f639e08ba465b07b58ea95a85b6719e94395d693d968bad473c2a463449329c9cf0bb9ea6e3b93dd67db1b4975824f79752d12639f)
(br 116
(pk 6 20 0x388c5487778b8ef20a3917733d93d3a3eeb3f750105c44d49e9dd3c735d1ddbcb16149b493d3b)
(pk 9 33 0x6098767612e87a7d924b101db30d4d6b75557d357782c3601cf77fca56fc8d2c5d93d036a9b6877848d5520a32b71ddb4b5553c682cd0d3713f18b32f43fa08a45411936772440328d537d1709db584197db193c43499a18b39625a3611f80a821507afb20ac65d852c69b9dac42ecfb120888ede223f5dd28463df19d5df87e48277664f3f8653d31a1e9ee7562ed7446de0a59d87043ce23616ac59832da6cc16589749e038b1047059e78d40e2ccc3aaa4f20a190f7fe33d1b0b186c5d905504729305a9759ab98ee467d8bb353a231413b0880c722a9b312c5c3b30f8d4a037aedb446626f10c96160442c9b9d9d406f2013fc2e67d25162b43b27a2f02d2ca0fd25aaf9edd1ee3d1fc03b1a398aa06235d13dbddc058b8d9aebb15658d8b108cb17319a822e026f0f47630a33fbcb747661392b10dbb9856b0ea6421282c55017361b2e9d022f2420bec0b9ee2239328861780c626f617ee2961cea5a61a52780646c2ee423a7d8a9e48c069623c66790cdaff9bd84fb6ad6247d0951949b4de2b176aabddadde932ebd9f4c6d4209b305bfe3f154b48715bbcd0c59aab3e4fbfe756b49e9))))
(br 171
(br 135
(pk 7 25 0x19e6e18aa2f4b64df6b1d17fcf6a8eb529afe82a3236cb351b69ee1864a5ff35fd4b127d0687a72993594854d47c7fd19ed2cd43d0fae80335b3994bab97fc2434f6c34d9ad681517a97449b3ae981eeb35e183d03128e526965a1e516f1f6c65d77b74c6d45e9a189404326d8f9edd33febe4d5a094db580dc74a236f07e1)
(pk 9 37 0x1ac731cdd5841ed6fa41ce905774b7792c089983dacd313babe49bb53366992fb0c1662b69b542f664641e99b0df406999d671553a24ff84833ed49b1e119e698cf693b743d5b9a849d4fbe4b6bab419dcc754b6c5e90aaa6865b1f7a6197c94c9aadfb1a5a4cca167d198faa5ff608e56fc9fd62e19c7a8bb61356abbc7cd68c46a987753ad2cfab4752ddb1180998b70c46ba236db5e118c7c641f07cf88f4c5f3b96eacb816d65d092315861c341ebe7b77a6c8d53211552de4b17c931a2e6bb6084ee387d99dd403b997cee2cd551cf0a7c4673c699259ed71d2c5c59a7e684d0f4845dd4e62a0ecd0c39dce86459bda6bb0d60a642772449ee8ea1f6c10d1cc4b0d18f92ea77499d0bde38b304e14c96d347d8bd72372a3c62ea431cd0bb35d41e89176eed83d11cd636d9753296828e48cc326ea96d35375e22b6d80de424a4befa9936b3d69ec16cd17d6555bc0ce1d301a09a981a8c9af661f68eed361153533da7b64d9304897a1d9952654fa585d1))
(br 164
(pk 7 22 0x359dd4c7ad34d4faf94193358bc12e38582e0feedbf0edbcf624ccc3bd27b4f878b4ac8412043b2dfcb9d432d57301cabe1f3990e11630b5bf6a39a785f5057a856a6935d761f40549cea173492844e6c7de02c66970f5bf39a73816f6c1fa00b5d045b267405e175f0347a0f4cd35726eb7d4c730936eb3df3a19fd17dec1ea790d1)
(br 101
(pk 7 28 0xed3711a7ac24b6d632c432115b9ed32dd0f4ba9b96e19753b99c74fb1e4c5c7c231bae7a34c8fcb61199d547d86508fb7b658038a59cda391fa0a1a296a1ecb6589753761463f088eb1a67e9ba3a1d5b5fc82aaa2c574430b9dd119d467c1e4fa6c3e06a687e5dde1ec3d40ec744c6a49ada2923cf1efe88df5ba7b0abed32021f26d2eef7fc1fa4996f)
(br 87
(br 206
(pk 9 25 0x3bb69dbfe6356fc1e4d8ebe8568c06bba952a6e0ecac48e7ac1d39bb84b591834a79b0775a52ce9e9f6a51dc4b58a5ab61f9cd6732ec26cc276ee3b80e9e848bb2325118ea94cf341dbf8070afe8ebbc7e250ca596bd8d326ddc8dff4dcfbacf73e2330af9f265882b0e97339f67d821925d6b6cc3261281177a45a3bcd069cc9339eb25f0897756764fc6092d31b9b598852ce0fe8dec07255db2a942edee1fb3dfbea5637f693ddb47be8c563fc4a5f90a4cee3b7561b69e8e4e1d93feb589e01df4e6746343f2b3385ffb8f73da77846dfbe5f49df49ca27795ea31b8249ff70bff58cee3f296dbdb0cd0e8349e06e326bf8773bfdc1d8931cd9e8fb521b4fece963fdb1b7581b84e7f39261df7c7927332b0b58ec2f13f19efcf50aee95187617b058c84f749c9c9615fa622f8751dbd1)
(br 192
(pk 9 23 0x12d4ccc1ea34dcfb7ce2ed8c973b94ed8f7179b6523a629f1cc733a3b2f8c6bb87a069b5050e6acd6ea688478e68669b1b446770d0bdd0f5b38623a253437b59e093682e6344472edb26dff0c3a936a5dde4f20ac6ff936db2d8f40cb9eb12098d2d91a68c3e335be76d96c7aee2d8bc466d2787daaef010bded7fc82b6cef2c0ac5db69aeed6254b4b878332f91eb27a6a8ade7e7a4fa591adc0da20f09d21a5ee3d3b96d3d13d9d2e5225b62ecb943ce317fddef2cf3f91eb19d9eeacd6da12bc8acdaf9c5d9a4c53d0d1053b949184e0824fb292d20a6727cd036dc01176abbcfeddf65eb7e63462179f25692eaa4f0cb99f240f568684b499f2cdb4f74336e313cfb1550d2d8bb09efb123ed68f4ee18cd1f6da0a9b50533dd583ddb0f7176de3072e76e67f436ba203817e909c840d1db190e78e8173b76696d217b1a3067fe05cc476ddaaef33e5c39e78eddc3b2d87e1)
(pk 9 30 0x1052fd7fe917a8ce6695a693fcdd0bbc8e455129cea612a6cc654e5810c8e93710b19dd696496b9bfe9ad63bb5cbb49ae941d5a7da697dac3bbabc67e338e91cb18e94469749cec333f6ebf6b7c22d0b8785fa31f87ec3bfe961d87aef2fad3127a4f4edec5fb0cb487338bf9712d6998b4bbe637311bb8b4458474071849056fc34749b0fa94e6972da5b4ae833771d1ca4effb04828acfb31addf65eb7e311dc0addde5f6907a90d0dfc41ddd944d7703d170c6fbefb3d8aec35183121db6fe771cb48fc555bf20e678c17eb18d3d9c91d73087467f8c6ee8fe562302e8df72c774d5b08fdfb73df6792466d6c217af85ff342e8c7f895ba2a8e4b466233a2b1fc9ca9adfb4a58bf0c435b942a3b6d9cd1a0a0bb5b1a1a32603feb3d8cce461fb6e68e87e7c3bb3918c5863a0e758ea915a59099cc5f3971a2bb2e9050bb23bfebb16b34e56e511cd1dd208753569876fdeae18bd8b665178f2718acf384f3b60bf590d11f2519c93b82e6ae43b57c85e511e84e020f7377a7c25f7b3)))
(br 80
(pk 9 26 0x7aec0d3dc73a42272537072beb41276231bfda71ceb6d868867340f2a6be199d6d8947d815b8edab8516dbcb512e92a86626d857d3e21925b63b9e33d6cb8da9b936278ec1e4dad18da21d058f49b843b6f770f71e9ba0d7578c12d29e9bc76675bf2f5a26a0f65937f46a0f49eb4749b4dfbc9734e34dd62348925c7c97466d318692eee1125c640f19ad3e9fa8eb01a615ac30bced8c5a243d28b7985f6191f96382054ee46127d93c678697c61f08256d1076eeda09c606872665f82c8d361993d4f9f0cc8db6c2393a72c3e519a0cd684a8eb031f8b8ce9a1dbda116e9e689dad3ed37098d6b3ddff30879379e8995a1a7b748b407120a6c069dafc01c223d37803e30fc98761da6d14dc5da5d8dac326baa84bd926d20b6191a8b19a4669754ca2fd8e4ee977b30ed83cbf9a699f0c8ec9399176631f095d)
(pk 8 26 0x35d86a9125ba7a9b44e6a4b4a3556b0bc9ace393302edfa7c9e878a4bb28cb0328849cdbcba094d0f6f661a2ed3519ff4f1bd3d2e8798c0e92687ec65a5d735b9dc9ed3970a668da24b47217add3d3dbde420251773ecbf1c20a062ee993169a49a0d520f2d033bcc5f54a674fcc8630d2b33699dac2f0335e91f9752e5aa52dc8c64de0f69e104bbd8d2e731f144daef03069ccee3ba1cf627e7807c71f82ca2d435528c054a5d0ca7c9ba62654c99d)))))))
(br 209
(br 143
(br 127
(pk 9 28 0x1bdfcf777616b49893ff8323e2d964b425cb385326735d36cacffcf8fede33f6d17099e1785d8d6fcc69bd6e7f123fa1ccc1e0abe44c132b84279217aee3f7f522a9848bbf21d5eb3d26a0b082ce877c42b9fef565e033fa739d3c9078aa0b554173f78886dd30f96796e274b3c998762826564bc61d43fd02b19c2ffe63c29a6e5438b1c131f6696b91d330444ea502d53124f15c275e2d073e67cfe6d2bdbc3e8a9add15b18942a97de0914b3f9dc16279c26724db0b1236c2f22794ba9826e481d0e0aa2e743ab43988f7812163e09048b9434de7cc29f0937b221e046d30ad278e82d3e0b8e8bd1bd9e432dba5bf9123e989bf044b5b260b8bd49adfa7d4837e9336d37e6f4f8bd1f02f378c94a4d97ae4c3a7e282e9f4990b229a1e1482e4833f370f937ef57154171233dc82bc74a05cd269daf8f)
(br 117
(pk 7 20 0x93579845efd171f937bdcd912bfda0a9dae53e7d322171fbea0fe449ad0e0d95c1fd05262f408f2e6090b15bda9f15ddefe0f571204fe16ecc56dd5ca28644a2bb58982a3f970f29b5e477b432164d9f458f0641312840982efa0261f27912442a252ae7f3cedb5444e48bd279b7a44a2a6cb)
(br 112
(pk 8 26 0x3fe3305d78d2e83aa7e4ca77e442e12255c8d54a83b225d09a5dde17d23fa78ae5a423a79091b3bc9eb95796cb0e785dcc3dfade20310ca42617579dd2e3a0185c26ef7f0fc4e09422bb22a52e82c373e1998c6cac3327c79ac922a8e4a527176036105a0e42170987fe4e6a515bc49b85c6b863c61e34f3c8d985e4067249e5d97141b1c933174666df69ecc74ac12a60b393371750530561cca39cf4a1a3c9b8907b22c34f968e81)
(pk 9 38 0x32296c1099b58d6e730bab11d2389e05cb3731d36b3adfcc05e56e74a7b89f3e1d6f1cca7fe1de90ee18d55e6db9066561c94757a6ec330e9f7ee5d3562eeab147b96e47a7977cdec13ce18f9e38bacf69dfac765d158786d2dc2cdb637f3b1ae933ce877520b7ee81da43661f223998a59ee3dd3c5cac7fe01c27e36f0c858aead06a9ed29e8982c571986d1e023a5b3e0f03f0d4ad6242c426fe5d154ecc3864437986c4807018dade4715bbd1e9304b54b7eea531bdc12b413ff3bf9f6180714134fb6d262b4b77a3dff457ee5ac317026274825ecce0ce2eb21f548a1322b51bf3c87633da8205a2f902c6d262b47a5a105e6f67abcb54a474990e67158161c81643f90ccac622e034e704c565ea4e839e467f403533f75e157316ea8ee4a3ffad66e48bda2bb1d761105aa61552cb0c8267d8609dc8ae0980da937d609c3f6db58a1dcfdf5869f5cb542b2e04448d809cf3b798cc622cdb6938bb37bfe1b239d024d4ec8f1e4dc5acf63f239644dea561864fa8e256a8ad3e8f177de0947864c3b554a7b99c3602ef7fd2daf48766a84b73987e1))))
(br 164
(br 59
(pk 8 29 0x79082438989515b37e5a6d2f3a9279c8bde4555c7f8208a89e715d5f340321a4cef2bd136193ce7350406936b3de35f02a67f4330ab757e044be4a0e4762e329aeccbf39b4cef8ae384c9e74e73d958bad48a1cad1b05c66041b8f036d62b31b98caf6a3ba8f0ed550413393179eaad4a4a0a3edd979343cafef2a67fb8e3502fa0179130b1cc761f0a9e64cbed397153098ff0908a82ef7660b15a4f5e975bf7d47a781a8f00ea617450ae1d8ba73adf924220b49d275e2fb1999840be91454d7ebf74a9a9d9c69b7be83db44f6b3c86b1b5144a9afbef1c8b7a8d6bc667b4b4d55e1e4f53c4f87aecdd20485cf76ee382e061982d1437f5276e9d0bfc726f3d6338f6e5d339b4242e5b8f46a8ade3517866f62f8a92674a71326ea77d97d5)
(br 45
(pk 9 24 0x11fcc6a9ed3f37ab0bd9c43fbb2f0ec54e534dbc679b93efddec6f0115bbdf51e1b7fca4b5a4be8ada5b87834f31be28ff77b54560f297325ded31bd8c6f69e1b4e531c56a83d7326e2f65e6f07beadd74b979834ba179bd372933cf401c509a5d3e11ebd44ed723a36b3826a46d1d4f9eeffb54843652b96a350f3ccceb452b7632e8573b73076be1119809a9cc521e4380d72d23ab72d0d991559f453cda83cde5f7dd6199ccd485de358f017d1a9d84cef79971f1ed2bd4569093d9d373984c5d8a9f229743cb91f28975484f9ebdcd0e42a2ed7a88b4c1c6ff91c2cf59279af301d224faa6b3374e8bff4f7c5fe38ea4e2e578e6dfde0b9bde6cbd48de65f551fe83bcccc1666d2103aba4efbc710b7fce6b05d7ce6ef4d2d05fea3d39c1af3bce27ebd14769b8e73271db4afc636b4305f54a4f2d4845e6b1c82f2505fc9e5953484bab7798df82bf1c728390bea4c4a1b1986fd1e93b75debce271cc5f6aaf6e9087e1)
(br 52
(pk 9 25 0x30cf612af0e9d9b53e1f097ce51efd773be2fa78abb051e83636fd0f0f7c15a9828561fba078768af60bd0adf2f3552e13a9c6b365ec6178183d00c3fcc7bfc76ebbd7a8061e2e3223d71da0f5c10431c836273501be885b4afcbc7a5e76ef9b9b79a09db54b82c5dae484045609b99eefa3a1b6b2728ff1ca72bcece642522f1aa670c524c9efa82b97dd21fe3cd29d5e2cc766a990fa6cfb38bcf3941ee0a6716609c3cda49f2f7d304cfcdbcc798669b54853d1783415099f4e5278d49e6d65e2ed6e123d30c361e57959cc9f3ca7bd81665f327b3cf1c56d517fe837f4e52359f3e9d38e061d171cc3e292779af5228b8f80e7d268b1670bc5ffab2497908e8271b49f8e2e66a7ca43c0d25e6b8c528bc6fc1707a3de6dc43e606f542f09aff1fe2b0b8cc163a3502ef47b74b30b3cbc009d806e5271d7d0da2a696b4d3d39f1f070812aa9cc9fe4847327d1322167ac2cdcd44127f90e317dde4f2b03d7365efa1fb71b4999f64475a6d61d12f633b18538695911d45c13df0bfde57516922bc9982ce6045b408229e3a098f21a76f)
(pk 8 25 0x66a2d21b24e3c171ffba0a959ba07d754bde17f269e3826198ab8e9ce8a9f3d86d2ff41b425b96feacdafa6f5ea7b49c2f71d15e7546a1c93d7d85ef894ce178f73439e39ec3957ffab6bbee38be2a091634fa3d3c57e9a263971982fc817c987a1bf10c7faf39ec93858d4ae3622e91fe0b77819843c1d9c8552e21a882c4c0781811ed6e1571c661b019d0799315c1a9b5e6dd215d3d6fc79938a49c4cc67f8cc1e3a02fddea421e4a7bbcacaf2f86c55c6b01decaf4f390e5e43fd57368e3748defdf048f0f3ce193384f22b0330454396160b38161b42513bba15c8a0fd297fa0cd7dc70a84c762fd110e09107a726f6e554d149ebe93923be575e6edcbb322f7887b7e2bcebb0b01be4072636afca751024d538786fb7779d35a2fd211765))))
(br 101
(br 152
(pk 8 24 0x93539565db8d32c6c932ba5cfbbbe7b57802efb78f71cef9394fb6068a82e7e6a3d8b1b77f1a44c9f63a76b35090ce89a46cefaf19d6cd2f53dee8054eaf6ebe8f6fea08aee3bbd2e1b2b0674e15d14fb4b5b78efaf2fd145701b74af6afd9fcd3f461d25aa98122b792e9ca757a4e5c5d34cb499abe8d860abad6ca9af7e4a71986c32dd453a5385c339693229d4793e36351f4ba1)
(br 161
(pk 6 11 0x17fb3c870784cd4748add6a665b9582a571af1c5e73396fe36ccc764ca749b6cf6dd1d6b8f066ff2e451b)
(br 116
(pk 6 29 0x1f39f8bb63be2b09a648e652e520a7243d450f8ecfbff293693ebadda71163ebc3629edd34496ede4fe44af6a5a26db84cbf693684425e6772d6e94eb)
(br 98
(pk 7 27 0x67889db8e61775128b687a974b0eebdde1b0ecb465372bd871bfec332f5d032b16440734988af1f9a26e7c5fa8eb1b5bc199f82b8143e025d4b0ce7efafde1137c38215d2e3c4bc073dade33920b6876883b5887cba1e893bc4a3a105d99debe9c9f7b013a7ca3dde1ea5cbf013bb22725ff308c997b3e9cc21ba2492d03dcbd74a2c689379cf65131175adfc2ec9bc30d)
(pk 9 31 0xf25a3b613cd399f5ed21fcb8ee2b97e97fa1cee85649f91b0ab1e1fe6708a6eff87a0404c5c9bc28a229bf8e02fed6af0076add479e46de3474158372cd475de03c7348ebc9fce47f5d3d98f742b0da5a3cc2723b4bb615a5abc742e662517e99a6d6d857a7069375b052c3a047279351d4b9dc3693bee79bc17892fd79c3b2d4557959b620a3b088eb48bcb41fd394e765fb38342beb0aec69adbc948f7d7920a62048b5da4eecc62036e9adfcd4ee1b017d09c625d5f3e8ad2fa1f2286f78ee9f0f84a8a9cc276af20753cb8fe922ff493e74123653a5cbf09aa63b020d9a8afbf8e1df1e3b4e1f2fc64c65af57645ff0f8ec258237cc8f40f5dcd4b55ed2970d836938f28afca2fa6a77097b7583fc20441264c6bf15c20801e7c82b0e687ac88fc3e123b0ef0433e631cf8bf997b1321af78b1db189378fdf737e53d7a392bf249325729f22670cae8cc3babc36332c59e72c89bc05531d02f5ece00eda4db084b9576173fcddb2bd0e3409251436ef2b056668f0d809b4747a6a4d0d9abe95c3b5f9fecad5)))))
(br 80
(br 171
(pk 7 19 0x1153e2bb22fa5d61884ccb40f68677cc9868934e84457858c8569b3199d341593089e67c0b2b9dcb5f4565fd31accc8e2b94309177c7caf973e98d7c9ba65a67eda88eabc6fdd078729a030aabe2935f5a9ada6a2126f1871a1ad69e19ac44af456e87a6f67936b799048f986ffb097c67ce9)
(br 199
(pk 8 26 0x1acbd6aa3b0f91c625d33c1725edc787266021dd238c5d619ec34034b2182edb104aa80f7e2aa4b2707867073bf8e0e55f8c263a0f71c0524c63b6a6b7ab5ea5702f84d5866f630958d365d4b77bfe9b95e3e0d17fac0d378f41f3fb717503adcffe90e4ec2a2def1bf5b08fc3f939170d7c4f6280bf761779fb9f803a45ee15cb56e7757a9d4434c8b4d9cc7a4d300e2afcd63e2d6ef872bcc3e3949c620f3daecd30c6eb6cee3c16d61f4b9aa135986b43ba726cda0bc5e61cdb3b15d6fc9b579dfdf0470d5994f8c4ce1bab798766761db87a5ea7757add32a718ae8d5d55250e484cc6b5a6bc3493fec6c38a6136af5dd1169c76de60ad624e45ec5a679999d4426645ecee9730c26766b45f3187af28db85b8e9c34a71b56fad91698ff9)
(pk 9 28 0x39517cbdf238aa02a71c894852e17c1fa65aebb2ff55c3308283a59083f74f29e010df898335f4b71c1e150993cff3b8ac7abbfdfc1bfdb02fe839539ce9ead6fc8709826741309020a8594466b43bf1d144add6d36e592ceff4c30d2650705b597d34d761e6b53a584cefd7cc45c613b9eeb58dff0f4da1219cf48e5bfd3480e05eb0cd3261e69bd2d2e2ff5a3ab24621305a5d866f0ef1a887ad63dc49b41ba66937a79a52cd6663e3059c26d67bfb6425f79a73c8d75a4e79ed35c5187c77b68b4c12635a6b4471930f1914620f0bf4825847c3d0e87a69a6718844b742f23cf81ec14ec7f24e79861be64b2f93d85b602cf1d0584cceb70f936d64b30e8f6b008b8267f36e3cde5a4db5e7b740274cf5f33dff97174342b4e0ead6a539f42baaebe0b4b89e08eb133da2a2f816556a613ce28ab8784db72c4f6b1f0769c3e6ac319d24b958a72e93645d6c60b8f766131299ed4636a9e635fafef)))
(pk 8 25 0x162fa88378e6bd25d4fb0c735a63d303fc7c0a5b882319c9fe16d7b6cac1f2534cd16ff5fd1a7c7049cd2fd517d3610ce3a5ed69b1409fe97c5fef0f3bce8560fdd3da2fe30c8ae2b5baa63fcafef644828ccd622974c915cd3e398f8563949a7d86db198f71eb41f69890adac3e6985a8848a92676aaaf07be93642b7e3a990b33a687c73a22f59161899733dabcd51e6450c51ccf39edddb1154adc32670ee184e1a39becb968de636b29c2994fb0c9b0ff780bdb0180948ae13a4e8f3cee8164a4b2b31cb9697f4c5f69a959efa6a7b338c3a6b43e1fee62db74b90ea84c937866d1293d9b1403673e8fb3c12b41f11032ce528aa5d33596848942f67adc3e9ad3c217f4dbc5e7aab59ef74d61fa5ab)))))
(br 53
(br 235
(br 143
(pk 9 29 0x1fc3f7ee7e19c28f369bc0bc8919a83f52c6ba9b8a5d400e7e15a1fd795e9e27b1becff925e1b4839738a452d1389ef2f6608b6593d5e8e318de3ec31c9abea29efceb09ed4589687e58ba1619e9c082fb60fe296b587dfc3f678c487354f52d14f730e4f645adcc9f7b0fc67967f4ba0ef10b9052e80e31ee2ec79fd844e16a787d2ea73ba7c05ac2a7f39b22722e852bae68e6c52ea7a110c9d53e17a3c8e0ff0a7a9f33d39ec3d37bfec331eb6926a9d693c6347c1639e6aceb34b4372727a635a6fc125fd7889fbb4a1f5ddcc2a63467b238e9d8cbe2a82154984d37619687dacd6366b0b79351da112f191d3e455209f59d40399cde338f5f4f65a3b00bbd152deae9a439d4851ec2114f8f91e01a57923caea9a8205e32167723212d6b4f8547e11cf9da7d5)
(br 164
(pk 8 31 0x374760d078b9257cf2539de4ce43844851e1f2782dacc2da05b569c493a791331811416d0ff8a7925ad60f5ebf41917c6c544d8a3a6b930a84c16f6698b5ee7c2fbbfe909dfaaa99dfba15c9c9cfe40f0d17d3e5cc2d45f35cd7be35f2d32fc2b97c554e6d4b86c1b171d17c092e43fd18c7a6735ddd2098e85c43baf2e38da040555709e11c9753e1e8ed157c55d39417098f5978e868132faaa761940ed34f855e63fc04e65ad6757b3184d3cd2d688be9917f198d3d6e33ffcf2e6154ae3ca1fbcf25df49c17a876a2f96fc5c7fa9c57af4391134cecef2b1daf)
(br 171
(pk 8 27 0x13975840689dd3e187735a6f20a69baa64730f31a6c3e17fcc50411c80e5e03cabf45c0b887e527ba2979939e76c2ff9ddf169f629dcbe7b26cac1f1540ae13536b5bcca51f52291908f5f3e08e1be83caf2b1cd8e29ada6b7148fa5cae16318ff8a1f31a3933ff35ad0a83c67d3d2399d1dc3fe29a8bedb5a732e984ea4dfd5b918e63faa2ea887c162da516cb9aa1)
(br 185
(pk 9 28 0x18cb503a0e9faf0c71503a6e5f9059a6f96675b915364dd6c2f69f65c2ba12313c64d69bbcd848f5a99630fc08bb25b787a8a3a4dd3c8e9cc60f3531eb451f0be4de7e28ff2fc5d9ab8681d911599c322d4f20a2df6adc3ff184ca5acc72e6b1f012bc568c452a9e4a6edd0980a4d8c0be68df843d0c8bb30be9bc9e2ef3c22d5964fdb95e959eae8c2b6ef8a9376b0d19ebc769dd4e6634b158649b19dad2f6c7f83df45d94a822b60b1e10fdfc3f3a01c176119d84167ec734961a6d14b785515016ce0efd7d396eba2e9aa793e30d3e317e324fa0a2b0a91ce66a3e57b5820fbe8c2367bda5cac63a1ed3834da7b350593cba841d4ba76d9091a6e6d2f91dace6538a9a834f683977544b63291930e53815fab49abe557c839dfc43ac8f1f0eb991e5f525725a0a6aaf8afb)
(br 83
(pk 3 5 0x359ec76137fca71f)
(br 199
(pk 8 21 0x4daf87b16cd1b587c90d1047da5f16e30bd0b0eebc3b3fe3c3188f97b535199e2b8774ec77c8737abcaca79626d4e04af5388758f8be1875a089db4f49874b578ef1a9c7fc7a0e17ebde34d35e9ad494e5731ea8222be6a1c43eaa9d184dad510263578fba83e4bd30914dc653b17f4ed673212915dbb2e2fe11fed23a8eae51697fcfb116b3cd382c3b08d79371df8f308f854cf1dd514b1e4941daaf32c3a67e3d30c4dec7820fa939c51a5371b5)
(pk 9 28 0x13e26fe919170cdaa532e34e515d9b4c69170c17a388e5d4aeac9eab329f544f538f752e7f98c68446dfaee4d05d8dfdc2ec9a7e6d2d79ffc1e4b17f348ba5a6f6633b13e03b4d1476744fad296187c08f7691278385c0d46db01368074e59ad51de113c77438570aefedb015f8ff5e457b27ce827ff26c7bd5990e8b40b6daca4af463b11d154c024657311a5ed3215355b5bc2fcbe4d9f60d2b7999ed50b97cff8c7faf0574e8c13d61594ebf09d10572e8e632d0fa7c5b4e23a22d023a779ace00bed388efa3ed20d2fb22c3291d9195e3a15a34f17f46dcd31dd14ae52d23fd78b6a693b1abd33e5c263b84cbe175385518ee3e1fa9c5709918d5a797efb2c521f023da2f3b93d7b5b85e68a4af30e6359dfb15c8c777b008688e881a9ea7f9f9)))))))
(br 222
(br 143
(pk 9 24 0xaf36b5d83eb6aa821d3e33a983d0d2d267b6f1f968db346f53af57ce55db64715d969b53694f22e6a31d3a11f5bf584e3d8ee11354e991c6d6c337c9220c4aefe8f6d5b6c7b6b36e6a49910ba38c3756d6dd7915949bcd6d764f1dd4c6d23b1b5948c4dee4986359a3b420bcea2bb0ed387d3ab8c7a18dba70fe093e1f3d1095e4f9a4d5a3a9d9dc3e4d735d135fcc6bc85c59925ba1783fcc5b27b2f18b590b8e2ec1673f349f75368a59b860eeeac5c5baf3b3995e4b316b3b86dc71f042d5de55578a4917bed51c91d40a55c5cc0a2f1bf3045ad61f7fd4e471729fe86277d0c4923cb36a8ac3ff26add1ca0ef054a5551c1f4f353ab5b789e1668cd6aa87c2c74f27e97217887e17020be942cc6df4d6f509f354ea50f83fa46345ce6f16ef9853343b5af35d67)
(br 164
(pk 8 30 0x2c5e83c27398a22e54e9d2e1bf3c94e727b1b0d17acd6e7db18728bd1c84e493c966a982ea74d2497702b2f0782eab8b7ff5e3cb7b680bfcb9bf15c7fbcc1e99afdd5f15eb69f795bf54cb49e8a116990e5f9582e1a93915a81e6a6f5393d08d4be930dbcc1ebaed814ab8363ca9b8e17fb38e541af0e549c16ecc365fa2974ab8346aa76ff20be5cda358f17edc170f65fa4d254e9f54490afba742f8b810be2a539d3c935ce74bfd)
(br 171
(pk 7 20 0x6751aaadc3e694d8ee598eeda96166b0df213872841e05b6dba0ff565fe6f6d87ebd2295b55978c16f30d7d9790a6499a2f334b1a0bd68348a5a1e2e2d6aadce839d6f2454bb9a8974b4d2f6398115767354e9e51fd)
(br 84
(pk 7 29 0x7565a2f05f349b294dc1a6d18b5ba86fc394b10ee0bfe1d5d582fc1bab8305d59dc98649e6b7f89b69f66188f93417b57d0ca26df302fefb77c72e3be872aeaef2f31daddff3560e92de7ccbc627c926c85a63f89c4ff2157e9a9cc1bc72c58d16eea1ff99cdff7eee8649a95e64f1f0cb05f61d87d6e25f865997a85d74d760eb4e5f354b3b9ce4c8ec16f)
(pk 9 25 0x4960ec3539d3405fb777b3cf4bf725c9db61327804fca53d9d269bcabb484c77e843013113d79af9dd3aba8abd48835fb87e158fdaa5bb37ef63130543bf60a899e66f06fcedb04e4e437a83e4fb71f4fcfafe3fda5b6422718d04ef3e38178bfee09de6ba31bfb6e9e61a08a22fef34aaf3b919d94b55ae7ad26ae1adc847f3a4f66a4e4d490ed1dff7b1163c3c7b605079f3b69742f6f030ef73276d326d35ac9e8791c2f2c4c3fdc3dc56f11c7c6fa71ed356986e3db8f6c7e6ca3ab0d323ab49271b041dc31705d08d62e7b166c1fdc9aa4e6793db356914d73d7d8776e1f29dbc2bfcb6c8d39c43fdc163f2fbdf5ea0293b0579b19afecc4af5bb0c3dc53ef1bccc39aa73987ca44bcca0be94163ab7166c139b78de0451230d1d035f642f301539cc3ea44c4d4b4b16ae4c7b1749a6f65197227d89265110feca1a32d10cbfb9fc6ae1a3f7998c99ab2c6ff)))))
(br 261
(br 143
(pk 9 29 0x9629452f71b22f57305ce9ded29d87c856c28e538e4a1f99872f25c0474fc8aea0f29d829e65e53809fcf87e5b5d22e9619e4ee462b554b68f3b3059eaf4b3798d3ab3f9498cfe75aa9f47f4e7bbcd4a2bbfe0f6961975b473278069cee1b078ead149b785a93ea51d9cc7bfb4b6f625c36478f592cc1a7368ea4c260f2d2e92676843f1859ca5ccead6f14786df5142bcb2130ae8cf3e4f25d291c7c3ad28d53c4fa7691cd4b5968baee2b207359f13da53d3bf0f18ba7b96dad3e670b80e608d71e11d4269f779bbe1618c502ce94f2c4918bf635670b95402567e69618194a53c5354334521f0bd11c7de74ad653b3d072391659243ed653bbfd1bdb68ac6d63d6961a7cf35a16f09d8cbe5ba8e6ba529b66935ec9ad402731d94ff56fd14d46b537ec02731749c53fd3a2b3fd5)
(br 164
(pk 8 25 0xc217676a20db99874c9ed29a539dff4be168f61b4c1f527515c4c4274b419a984886c3b61a24dd2374bd2139bc844362eda510442f589a162b9bdaaef3993dec0b4bb4a7c3c27b747526f67577b55843ed6a7690b9dff6288a0f45cae01e90e774d20456424f0afde47909d282f32e517b26e9380dbaaf4eadace64f09add2e023a1e1d78ed379b487a361a16d4d44d577926291e74043edd2109b50f63910fc843072bfe4baef079fbaa8b81753e33fcdca6e899d9e4772e398898e4e1f3cb53bc21afcd0e534aba823fc5fef0995e8bb2f1da652776605cbb75530f845241dbfee6fc572bbe5a1b455f2b1daf)
(br 171
(pk 8 25 0x2dc8ad30d05d15de77f22f4d439db4f9e7ac391f520ff77e72970b40e33d55b6115b9557326c3fe4c7d9917bcd4396dbbc220f3987c4e05a3af3c9e42df43e6ab76502cae103e13c94b6dc54babdde560bb6ee6f92996e9aa3d45f39e715b62bb0da63ba897d6e030899d5e56b497421764d98f4db67b294c86496856e1f6b79517514b74e8c631f9c26f1378626d1cc39d5248a64b6280cce63d6791f2836e0f69e90c65ac15f1d35239fbfb153e0b3d8fb7311e5c731fd5)
(br 87
(br 206
(pk 8 22 0x258342445730afe9ca55e9ff7702c31dd364fe9b58cf773b17f44a2f64b2ec9e1f9d29da4c45f54c277662b1fedb2fceefddfb188af1433cff962b856a4cedca4f618c50712d0d1229d22ffc06c5ef25e922a5af81b2e5102fe22d29430bd4f2fceedca132926da6d2539d92e88a1eb18f0d85aca476612b3dc576b70d1b5a6d29f23a2b5b0b6ca731f561da6a487f3b0feef9ec5698ea7ded188cbed62fbd82e045fef1b748ee322fc767b65ed58e9153c9b9aba56f)
(pk 9 26 0x5a9e23e2e37662796d3864cf5f8c5b72c4789c3a9edd1589e8ebc45af1fe5925ba7e20e8d7c0bfeddf968aaa98fc72db217662bd7a0febcbfe4465ac32f8b53e5caf4db1da726c0842554f9bcba9a312926c7c2f80d3918982e1da4a3d554d5eb7e104743a4b3f5ea7b579efd19a235f31a6b38925530c776e0ea480919895e8abb6696abbc7fbbe9711b6c75dcd24ba72f924557c91d873452eaf293b8a98ef54a9afa8a3cf25b6ca70256451fe136b15c2bdb289dced86453128b68e8754404273e4e324875dcbf9a3bdb9863146232d6345d528af5779ec71abfdbbefd886139fb2b3f073b72c31a73557f17cddf2fe3dd23c8f3fa957ac66efa31ec7e17dca230ff661fed98717faa15d7ccf974b34dad5e0dd22fcee048a97de14c5fff9258768cf6864ca7016b510c5185e1e9bc469b1bddc5f878efa6d517e3fcb1f11908aa9e28a79d0ac4344eec63936fc93daab73b03))
(br 80
(pk 9 23 0xb43fc9e7f2b37b0d3e158e718555384d45865b2c2bdd03965a130eb377c8455633bb529dad37c83ab49e1e9183dac9b538689b0fb5b0d3e0fb530c34776e4b610f9a9d598568658c0f4bc3d1ae0ac106f98570f80969ec1ac3278a78faf3cc5349d0fc3ed48bf401104bb2e578afc34f4b8bba59e8390540ebd4261f0b87ec34e35c8cd33c042e0d57a7f2ebeb7514aca7464dcd48d4e842834e0bdb26c269761919ec1a09afaffbc3f0d7e7da24ad8a23cae2bb0822aa0761d122a89fe51452b0ae82857d30447c3b95dde9b8ff5f9095ea77fc842c4511464508b4a0eb779a9c3e5a7b8dd65fa5f188ac2a7f2b7e97016d8e918ff16db87fa157b19de09b52c1a7f5791c6fc6ff9eeef0ed6a69743b3a6a289da683519afcc997b35e183e99d3f24a25a8a6f07af64ce1986c3ac5db7258ec7c758793)
(pk 9 30 0x220f87fcba72390554c5706968e744a74d83fa436cdf58d2b545a8a2b432a73a63d3288ada6f25f236b4b8856cf8d43e9e2ea0f5e3a3f1549e6a9576132fd3d23db8a9adaf5370ec9905796a82cb62d97378134730e0f26c828ae114f8f98d35531cb55417d1d7315919093d12c329f01c3b601137992e9496c685e1e813fdb717e0fd23087ad0fde6a67f2829b04dbc2a83d5a74010fcb54c9b1d2d0bda4df822fc05b4968c8f52d794a6f4f0fc369c0abbce9e5e126c74fe6a4754c9faf189743a476f18ebc22937b2f95ee64149a990eaae35425f3e4e330e4d8ad4e15d4d5eb463a71f29c5661c68e2f79841a2b1d30a379379b4a75f8c3f24b432116e9bded6a9f1748edc0b1329ebd2e0ff0abd15ccee53822e639238acc687a6da2d6d36aa9))))))
(br 248
(br 143
(pk 8 22 0xb4791e1f6f4f8fc538f810d98fe8fb4edac3304eca715ad1bdcceca42e55c9e29a9817e6d21d5b7c56d9d4af5a2bd9e7c3bc3f2027c129408f7fa3b4e0f169d94a7df23f73c24793c0bc63e4fb529bdcd748aa9b6dded24f6a1fc161b7d6337f97ab9eea5d67d7954c57058acb64384c04ee3a5a0f398d53deca507cdec29f6b09d39ec741ef20b1da1322fa96774dd8d3e752d0c8d7661fa35dd29f5bc6f756019fa70fc1613a820378bcbea4c75ae297fbcda91e733b1b6e6ba3abdea8ba1f295290abd145298c79e70cb41fd2d653986d53c5a173a22b5a0e13369d4724f63c3e3df0e5e55c6227f9cf27d84baee79f11a81cd)
(br 164
(pk 8 30 0xef97691ffa754c046ffafda4d97d3a686cb704a79caf306ef51ab139826b6af48c832e17dba426adbd1e5d09d97966690580bcd24bd174ffb787836a186adb6739ded56961c792a7697d9aa54fbc7f84e0b17d25ba136a3986f1d99e9cb4a7179757c5f1394e9e2ef987cf2d4d2a510c7334b7cbcb73b5e0ecd02fc80c6411705ed5af393c72b7a27937844764bcc6da1b1b5ad1cbaa2b779ba85f1386c5d170151636abc869e430f87321b7cf9882a104faf5f438ac51393b176695efb0bf15d4f2224d3a0231d145fad57b)
(br 171
(pk 8 26 0x976eabcb5e70e75eabfcaf219df886bce2710b68acf6fdc1deac2b82f8e08603174bcf10ee8cf525b953730b08817ac9b0ff93c9e4aff47eec258837c81b9e57eea587c1f5d02c44b41f2b65e13bea5c7fb0e2d02450f9cd44a4ba2d426a0f22bd937b617d684ef25d7d51752a62f86994166f4f8396135554556e80f198715e28a4b7e8c7b6a9cb8c6af15d2e6719d69caddd4c697425b878e63e4d8afbc63d60b92d47c80df62983a60bd8d9c9b012595c936a51db16ccadc1e1fd269a89d0177b8b379c53685e6f4fb6c968e0b3d8a4b5ccdb5d0b4eadf937f4731fd5)
(br 87
(br 166
(pk 8 23 0xf62f8bf151f3479f7bf936643277b7892772b011d8132d1d960da731d100753a8db8df2e778eef75544377e3a311f8ed5ea6925275e37a4c7e191da5f54179b5abb619434f6af766219fd44ee032fdb63b1f85e6df23de94840dfac34d2fc32d6f5d987512d90c55391ca5e6b7258f857f784daaf253c9224243b6c3f2dae7c13abcec5fa3cbef2429e068653f2f3d0352c0653fd5b9c75f2dfcb81aeedb793690e1)
(pk 9 28 0x69f2069b5d9975fc06bce7727af507b77cc75f4de7c915ca4bf23cfdbad61f8ffd2b4cb3baf5378043c849a42764c323bdfe4b1d4f018eebe114579bfb35683adfbbf21daad62b099dc43fa2e7792f490809140bcd766438ac2b03965d0f5ead63ce691f14fa03975eadac5e24bed7a4b770ba3ed36b290caf56d139a53456994f4de520abf7af8eb5aff8ad36a90bd9f394a6e8a674f432a71dc324f5feeacec1f8bcde4f0795ef78365cf2633bb2f9309c8fb724cac3f9a7b57a3b9d8ebb327d787f85ecbd34618fd249f66b704ff4933a47bccc49e43445f905a72d29d7d149ea7e1ca09f9a94332c2b931d93d49b7d776b1dc35248855d7cef5e83b02d3449f3bd4cefb70fd3c15fbf548a01be949f3b3adddc762dd127bbcfba4629ebf909267b1fc5ce813bcddd6eaf45d8051c1b2e0fcacbe4f176af54515ff634d079ec62ef00f5fc7))
(br 80
(pk 9 26 0x53834922b8eefe0f8133dab6c2d45fa74961cabd4da191fe0d1afbe3a09bfb74dfa4cf279fc75e41edd5ea72115d5aa60b4bbf9aa11ee8a6af5617217960af50bc1e6d06b7463e64791f5e1542661cf05d389bb31be5db6a99fdac570fd6a29edfbf223c1f2c17a084cf6bf1fba7eeb2247ae97c3571f8369c08576b0cbcadda87b966d67b04166a4d99c3e135b92fafe81d3547a78d722d5dba35753b6e59149ec35f99fac1d9a1f615bfd17d774f79155e2dfa57a5cce7e7b06a8974acfa2dc136bcc7e7b6933ebcd544b122868eacef670fa9de6cf2c7c8f6af33a9d441b3d1effb99f845ad2af5d4bc36bab7d1d213f9434dcec30f2e5ac22ebcc3ed6c2ee69b3e58ae3bd10fe69414b15c1667d79a4762f035744ba76f05c3e3c8f338565e8fcf60d77b4a5a5c06cf4bc3783d87737ebd4f63fc8f3915f74c6609db4ccf5aef4b15a5c575f2eae4d17ff75aa22d4b5d29c7c5ff98b54ef29bbda6f4b5161218b5ec3b3dbb34d0fbff038114118c782e2eb79c822f63f30e6c50056a28ece83a0ba27b4b80d08ee455fb593)
(pk 9 26 0x2bd2d1fe1105920aa6a090515dac329f0fc04c4ff659087f90c79f6bd00d049f3a1349aaa42f7d7fcb25858abf979924fe7569ce6fcf3199f85f24b5ed79201766792192fc3ee9220912ab752610426d6c62e47d798c1e1b4e7d4f07d3eba13e265f06afd910c8fb4e3e5d1870c9ed3c55d6ec89749efdd6e91533df09bc74ba471747eb44b7fecc829edac1fcbfa731fbad695f26ec2414b6c6194f5a80bd25f104992f9a97456a71d1775f146300b234ebf1cc647fa4cbea99364fe9b592ef241a15796b4d67fa24f3e9d31a6be9f754bf6b6ebc864dba405e934afd45a8eacd2f73786482bcc241fa0d7b69d078a4f82efea8d38ff33e2909a97c749e0d9e819e4f385340df33236e6f36915ec453f512f959a574a72e97ceee639cb9e75ed36b14be6b79f6aa9))))))
(br 143
(pk 9 35 0xd58c5f69d4a737b42bc2d27561a7d978afc675694f89caf4f07c397f6dbbc271ce95a5872c1f07feb688e47959d836462a09aa62dd3abc3d078c52d14fc614795b0c1efa3a1b6927ad0761633876ceacc9205ff31a7f3a8b19f36c7ce4b0cfd8c2a7561dd787fe63b8c948c7bc43629fa1834e16968da4152d4f05436af47c5f261456a1c81e9fb1b39e7e84e3aec6246a5d60ecad74f69d4e65ad6a57ee78ae839c603bd81d8bde4549a58862bb50b89e17b143e318f4b8db8f0b3b9860bcf810fc1f17690a82d2e838aec598e83dfb478c70804ac9601171c6b77c56a44924f5fe7f10dfb1394a52c7c9c14e5e7f7eed29f10c394c69ed874a52988ad18f675339cc070ee169f3a9187da4c2272d2074f27ded4aba35f119ccfa9b5aff4549cfe01c622a8e4b17ed5ef123478867bf33430cb54db74e936e9bdb948e154f9ec365a77b54dc264789132faf5e23a0b1dbca1174ef3f0f4ee0b0ff584c117330c64de670b709d827f402136b4b4f90a3d847c13290acc0b15b71e4550cb5ac6f61498b8dc6d68c2a249d1f8a5dc3f9fa7d5)
(br 164
(pk 8 26 0x30ebde4394ff27679d30e5ccafd61ce13bf4974f35314b5f34d42c2f7eaebb60524d5732f0f5f1f65f547fdf4b67d97e55d6fc1a6d07d3b4c3e112b213e9d17c93b74934f1e5bf05c4c43499e4b77d7abbd97a3c922a8ae5f54cb41e7b35690235f7bcadc4ff91045d5a3a42d57d158d9aa0d54d273bc16566e925a8b50836e60ae430d927c8bef2dda7072bea9bca4c162e2f8f70f41e7277bccc87ce62b9aa69357456111daf17cf7f628721706af3b493c92f9d34bf2e84caf0bc3b1665fb0f92a61a06c53995e260aa79a816f605e5e0bf757c55d6fcd55e077d3da5273fc133c8dfd2682c26f233a7816d4c61b1e308b81269d1abc8763d0d1)
(br 171
(pk 8 26 0xde5f14834f6972bc73a25db4843d6515a6139bfe9e93675db77f908d7f54a33e082842ec641e1f68ec20f4c3b9a7cea3e3a8411f6c2730fed83e84df4a0c8beb43f6e0fa89365669b59ccb7e9e62b2bdd41ef6a6417b726da5aa9f0fae9440bfa61e7a94657527aa4b45bd21e9baf7c67244f70c979eefb820b95c01ff70795e4db79c9f672877fa2a17a960d2d329d41667bdf0843466e803f9db08391a58bbc9bc2abef68ae937d1814075a356e60b3530f6f545f3e85bbc190d30d15795865c6bfd74152d176849673799ed5e5d6e85c5b44ec5)
(br 87
(br 206
(br 166
(pk 8 21 0x1ee4711de67bcd1b409f3f7eaabdf1248627db87d635fcaca7423ded87cf79afaa76d8093c3e3b1b6accad649c8ad445d8ecbf155aaf7db6cbf19f6dc7ba113e46fb3456b7296c96a908bfa21df7cdb3b7f26456d55b8088f593c761b3d52cd23211f8e35ef9431d8cbf48e6d3e95b540db734ffef3c25288dfdb7e4460af7808ec3baf5b968aaa22967af33ab6df91fce989e642fa7f09936770ab0c3a7652516d6b0f804be7f2868e53cd25cc68ec341ff4edb63290c936d7de513bd7b38f74dcd5a7c766d4bb48c49ea76f)
(pk 9 24 0x9604be49512fc76772117e56d5279a44e8a155f1d81b449e3a068a82f4a53eab581701d8415f334a989c188b9eeddf6ae5e19780ec2bd5e66fee6f2387fb6a31b95e409e5f3bb8c544bed5453f0eb5bbde47e5a02f623778aebc773551cb88c4309dde1f554ce4f8eca453e5de393db48107a5f6d0a3a541d2e4dbbcd5e9d5e3dc99dd7ab547e742b1902fd9afc15bbdfe31cb2d4f17e1d9744ecc1d5665e9542092646043a464fb71dcf7d18eb221911afc9ef56c1ea670072798f981a311ab97e2a8bd5b93fdf3df67214b3df3a06ffc7e6f2194e6f188070bd6710d12dfafc5af711868ee20924541dbbaf89346af4d154aefa89dd86277f12d3d4476a55547fa5db62a8adaabd53242131fc9c3fcd34cda1d89b779ebd81ee49ac03e33f7847564def1382736b0b1fce1d6f3f67ce276704eefb70fe5c67d518fd))
(br 199
(pk 8 24 0x1bb4e8a52b1ad045edad34434b8359d2b747b3900e5661ace699dfc425395803cdcf0e57c6dc29b3d6dbe7339bde6bd47be431edb176e91e56972dd8c091faa4b355b4f6aaabd18fda33fa88c4431ca1d0fece2e1384cab88642d5554073c8f3d857fb10dbb8142befc3d9d82f45ff17f2c2a515a5b9f99fdf9082a3b4623ddf3488d51ea699d243fc50bdd27672c0f020bd38dace1505cec3fd2cfc29a23faf4b88cfeef7f85ba2d300cb33b5abccf0197779457ca28ca25fc51ee7f4b53a2918ec5fd1c615c8f749a3f3a53a1650b749bc92b7e1307949475abc9b2bf4cc63e288913b259fe5c023b3a2945cdf148f23e2ee948a9c76b729755e5ef9bdba8dab)
(pk 8 26 0x1358c2a36c9e6de3d29b84e58411761905426af4606e11f39d33cd27f0cb23855ac1a6d579acae4d7d0f3191b1a2352231044fb71ee321e98cbba702442b4e46560aabc8d372bf595ee361310565757a6ca74b80f9b2c9b1f35584c201c273e351925b72c52f68a91cc67bd6522622b7926f5313c7eb49af28faf1ab7d3fb74be2b6a85462f257137ea58acd18ac8594139240d17bfc4b170e55ea4725a32f995ad5ffbc507b0f47f2d3d27cebeaf58ad23ec55f27c54b602454da5c26521f5d)))
(br 80
(pk 8 31 0x2d20fcb29e8a5d5e77356b69856392d766af41e4d95514634af4b4537f1c777b36d473c96621dd25abf9a60b1c9d12e2a9d18a7463afdc9c47ba0ba58eb3d08b637eb25e126e04ddc6338eedca38630e9f992ed23e159e161ade686f3b7b182c28cb46f7b8a3d83dd2d7cb0b6c26efc1a4f81a726c5d8047c575bb221eabc9ec36e839cf7f2bc4130cc4ba05b530ce81ff427d26b5912fe6834b74da727f584f9f498896c3e13d4e1f61c3d2ea0ee3b9bf0e4ffc7a4538373c2087a7b2ebe9a8c8af69cacc327a329c53cb4f427d35cd07462190a84416924d7f6e8bd7d6a354246a715c5ef)
(pk 8 26 0xc6db0c9fc040b23e59530233fce0f009d00e1e9857e2fc4c619bf4efc54ff4e4f9593627c562ccbf2fe13d9a92ee68cc14bb0088e260cfd15dacdb8f0781e829366a3e0f459ae8ce5b5e57a78083d6e970bd820d36a3c75530f4320ba73ead07d3c6aba0fc993ebe27d78baa49e99f59bbe8f481e4f6b0f918ac84e66223d491e8ec8a7cb4d2be0af3d9925fd04108fee4becc105f5a89aa519374fea9aa74178cfa72f9ab4bdcc1fadd797ec2b9882f5662cc5fb57cc2b0fc21d612d4226bd9052fabc56d5268bc3d7d07aec5))))))))))
(br 222
(br 27
(br 90
(pk 8 28 0x3f71fb65f283b57638d0f39ab9d43bc1774659ca32a4a64be903874772661dfc7ce1a5b7b532c886db59987bfc32a655757be71337212f6edfab9ed7d4688d5cea9f3fee7ee9ecd7b05c651b5888b82a72f885a7b7fc9b4fb1a72bcd941ab241b35767b655923286bec9ac398ee44d15f10cbe2963f09cfe7b992b72cc7d1b197cc1b4dae4c39d53677c9a295f1aabbda49136b6167913cea9871579a40e4da2d92fddf3bd9e6fdeff1956226e77d8d1d43b348731ab918d46b75e2fb97972f10444834a7523edcc4276c313d35ec1246ae4cac37249bf49b6e1e08936329d436fdded4e12397d6f)
(br 78
(br 143
(pk 7 21 0x929af16e8634a4728145e3fdea79af53b9e7c70f3b749a2f302e0b595d84e6e86292f64b3bbc9942a492945e78d7be8eef63f2398d79c57baab82e1245c87acc270e56a9816f578b772f7931720a64a913fb2f15b542ee3b75f390a69aed7a8f74bb62f50921a9a2b782446a7937b47e774f8ebfe23d647a11fc1df2178b505d97bc6dc17fa2136fcee8824d6b210f)
(pk 9 28 0x3054a1f49cc6924a4ffaaff597a815d6693b6dfbb90548bdf2c4923ab59bf0698d07f1c4d8b63fe317f3e521245c3210ef55a5d475d64f7b16c1a589eeddd0c18f598346358d82b548579d7a82bb93a555dba24878c6d23e62942bcd1c83c1aab90a4e69dd3776cfb324dbcbc4e14a63149b69579ddba52471d58c4a5d0c5e025285e42ffade9c3b7329ce6c681e3e2e5d5d815bc19a89180bda17b2f09e9cc0a21c9b55d6e5d5f078e4d1224deb324f6c9a1e53ee9a48b3ea5216aa77d35ec7abd92a557bcd1e60bd9bd2c2edd09107a38e4a6add3fac232dc53507b4beb5982e334cd2283f0cde1231a5b079bc7c8fd9dc932471ad6d2b721094d0fb041f9df12cd7ea4c16439785e3e8bb7a4e5285c8ba537c83c170d34f982e27057fa0daa9d66759aaa38d5d5cabc50fb2f07ee8a5170583fbbb6362294fad5e126aa39adff351770f50f3b79571d05d35d668a6a2f05e171398d6f9780b490345c3c0df3f1))
(pk 9 35 0xf9663d98fc4c683732b73f9c7fa0d8b3294dde2755785c3cea7fddaa5c6a33ab0d724f1ee643ec6ffbe93626d4553c0a6056ac53c6bc7b51ddc12dc2263548b04a708f89d4dd5556e4f7b7d1d7accc1731e3454ea4b74fb5866bcf8d5b8fb563028ef75f5e22425ef661b0578abce4a8e0a389e1dbdabd1545727d6578a495330c6c4688d7b5ca4bc54916f11b34abb6c314d5b8783425e759b54249e7f7b6f7883535b647a519108a64733ea6e0da329a2a5166c36329fff8252b1a196f2aedb1ab0f4d06f4308d78b79ab29f05648167d0dbe8b55395d6661cca9f06b6d37e7085e7c555db5b55fb98d3a1d2a647523492e38b37ce6350f57d4cb1ae5826232dea9f178f71ea19460eebf70598d0da6c2f7fd32a99fbcf825088df9c6a9ff1137f446d787928472fa725d67adbc166cbb60bf22b245384b222bb40e3a7b2d618653382b93564d9d4c691e942d9d4fb7361aa6f68b6257a9ec32e869f6b31af9f54421e0d08dc39a7ef6e1ccf1d53e7c610fe3ac360ba38c5fb983f5bc2cedd723c4b36507835b69795775613962f3)))
(br 1
(br 84
(br 90
(pk 6 22 0x579ccb37fc76f9c3e0b35acac64d526342cdb46581c17b726c2729ee49ab103edbcbc6caf4c93c761f630b373f11ff9b79c1af3)
(br 82
(pk 7 21 0x7efe975fed363069cc7f28151a6d4e7305bfdef989e57c1ff90236bcdea18fec49c78b88c056ed68f4913da804c6a3c8ee42b87e4f6bf22b2893d192cc47f0b0b951a92238385d1e5f2cc05aff88049252c62b15cea397ed1ebce177889c5ea1636dd)
(br 50
(pk 8 27 0xd25545e35f88a6bcd4ee4db782f7d9ac7d1e0a8e9a87cb58ceca517a5f6449e3b15d9d4eea2f24c684e2abe2ab8876ca50e797bfec8a314ad5d129e5982be3abec3e6b51f11bddc6f0b36c4e52b1a3a9fc99e223789e34ef3440ef8c932870fd5726c3e634625998cc6e66d2123da6696991a77fcc68b432598323e8d3aa36988d0a5d2cee99516b7fc78d13809a9aec599f60bf88bb4d059729b1a9dc7cc697c9a75188fc274fbfc75515ca65b6139f47c47634b5860d4d1b)
(br 42
(pk 9 28 0x189ac6ab53e471ab753ee32bc569f9a58859b6887aa3754fddfe7d36dc8d443ecc7ef8e363906dea11add2cd7fb8e1b7dcbc1d094721b6f4e759bf5fe3f8bdba42463a98856394599c73ea344db998d954a46398dae4723106f91ba767fdbc13f66be38e404abb542f1d7d65fe23c47e3a1d3b2bd7cc1518de3949b5ce0beb5a489ec68921fee519a80877978da36dcfd05facfad762dff973ba0bfc4493f9660972f1b138433c5ba05f9c13f77f8e457b98d8de394b95244c1db09cfac697aaae37e6d8e6ea76c32fa89261a6269d6ff8d5d54b123876ca0ee9daec9623319a36cc83146d66dbfc17abfc5edbbce1add76f2f11b3e65ec68dab9279cdbc6d6351f1348e6761db28fcde65f3e01f12f96665ef152be808c47cd65882f474d4b069b4721f55c519a751cdbca51f1b17)
(pk 8 21 0x2b9a9ab4bd253ba86c4e9b876be32f493598e8fe9e73378766f7fc8e37bdada37e44f15f278b8b9d21a3abc436fae3d1072f90db978ec6fccbef39263aa34c44f2953e694f9a3f29644d632694bc4f2eccbd8d0b36f28b98c1b93ec5d8fd360951caff136a6e138c582b93ba89d9375b8be32d126e9e598567e579db482fc65a3da59a38332c25efe4f0b8ca7ea50ce08d07ab57f42f5bad646a073edb425dabb9368b3db0b371c4e27cda7148ecbfdcc46eb0cb19f46ce3ac4bfd1c9f64894f727df11f6bb)))))
(br 90
(pk 8 23 0x78e6f6b241a589bede3c35aaecc922c9499aa52c4166da7bfdc23525a9918393e8a964f69a0fba05cfb799664f879bcf6363e37ccda3dcd3b937f705c349b325ebaa493ff6eea10c986ddf89492026a04cd7f5b9bd94e8ca3523cea348fdd26cbe873050fb5c966166c6af3bccca499086c8d7b3a18d4955cbe0ebdbbf24a0e46b1af3b2f57bfe53bb3ab88d21fc85b4686d727f36b6de4b1bfcd22ff7b06e6b542f8a5ce99ba128d2c94f07b8a1df21c9b3293c72d50bff717adfebf036dc121f860ca749b52bd875a2b76d2c46d2c42fb90343cecb70da1e697b37936d5631b05c1ed54681752b6e0505eb1fa07908e5f413e449fee2d58a2a7cd40f9ecd1b6dc13e5e0bf54afc61ab6b79fbf3f1)
(br 78
(br 143
(pk 8 27 0x30421b9298a4f15865a440eee766b53e30df4e4f1d96eaa211f15d8c1129235db5b9831d6ea1df07a19acdf6e7d1589c0bd87afe73042ec6b73aa3bcc128af67ee3f450f9397c669adba1e01e55c2a6adbbd56e635d59aa42f6aa82f1710b1b5d8c68f9f3f981e13367d868d15e6523b092be7c2ecac9a27199a879cd5023f77e71f6c9b270d82ff5e21905e8edd0c7048ade7ba5)
(br 164
(pk 7 24 0x1787a284abe681ee4bbf10d276e82fe4138cf2da9d5c17bab93f3becbcf285aa7b4764747db9a9f455df597c3d47527e3b04439a90bfe8a1db683be7fd3da4d6f386fad51d0798daeddbc75f3)
(pk 9 35 0xd35bd96f4aa2218bf7b1d2953c2197a49eaa31590a5cf7ef38923bdf892be3f1c70d771247221998472d8d2e422b2f9df998869932701af606c58f38e49cbc7f7599b54bfb9e45e189ec3c463dbfedba9622da7dad4ad518fd0df86529518d57b0abbdbcdf3bf77f1882a748427c70364ee86ea0f65edb59258dea195eca57fdd0adba1f8aa64b6c84728f1dc9bf5fc4e528ea9a5294869883ceeb730f49ccc687c045cb76056f2287b6b63fb8291694979bc0424b7482093db19d677ca51dd26b5896e7d9ad51edfd14847b2b52b6d271eda52db6d5f23d8edb658e081fe6249fce41329705bc4ef8d669260fd10cc78e26fd1f7910b8bb0cb18a448f88af60f8b827054e4bd2ca23915ed8cc7370c51199365f84e927da6e6d6b457b548983649bc434a21c335295ee4c58a963cfa453a58b048e9b84b0d8dac3ed2693bddb901a6fc36ab2f1d0b8d3e425ae68843c1d8ae6078f8f7c045dd989472771c6af3b04d47be381fefef53489c0baa8dfba07a8170538e13aae059bc661f21fd1b)))
(pk 9 30 0x3f67f50283594650eafc91b6c321cecbddf9fd1a32a13cb5d8ea1ada0ba49347fd1ada2f017e664d239e0db9d66469b5ec7fc7e36a6439492f7c39cd7646cbdedc360b267b2cc024b8f1f1b7e865792921937d295f57fa3492b70785fc70e4add1af9e7c636d6b7fd97be35fb062da21bf697971a396a89ff39941e645d6619e451474855fe2eccd236da0de305fd3bec90758258d05eea5c85ed73e636b095d5e88d778296e756ca5c69ad44b8df9c5c7b4ff912e3555d85e357acc6bf712ffff430754e43a0fba7315e6da721d47c43a927b5943626f0cfdcc4b32bc17c6f572d9aec4cf8a5e6d0bcd4497dd57ee0beb471fbe4586dd0c385be91d87e2aabfe7b748b69be3048f8434d98732302bab7d78b285bc63635722a4f1759ba9ff3f7f6bc5727b44f433acd37239b49f140ed87734dc46a9f1b4dbe0875611af1c7838142f4fa8864c1a050f3d28da1991a8a163124b02be7094fb590e293a39ea82749914c886bfd5e42330147b7421751d7049b24c99a97df39d9e4b3277d15f49b6b49dc75bb492594f29ef6de5884ef3))))
(br 14
(br 143
(pk 9 28 0x5b9e853b7d02a72bacc8e5a654d27aa532a2bd96dbc3ea77b48ebfd395e26564705c11267c9eeb27aeac6ebddea197f73f8b94a9ae866bb78872a4e7f37b74857ae5e5d13e7257aa72b7582254e9aa5743f9c4913940be60ba1ea7da6e5af6940be60fed876a77d6e9dd373a4703abb59aadcba6bb670766f16d97bdd0284e5d18b1a1d673da05338bc0d6d5bc5ba2e5d6535d9adee7a1ca139ae95e604decddf6b1a0bd49e35e29d79dab69278ed40af561f2e872a5bcd9c6b674774355c7b53c1727a4dba648972a284e9d2c39b596d156f4e4829a7430bd74c6d78d778229c5c26b74b619888ed64f1f118ee1cade31210994e9e1b47a5b04649bbd5c32425b189dc5db185ef9d82764d5ead43305cc3aabc886fe1f021fb54b04626561814b19f74fc39cd7b0c5ac32c885e4ff309cb329c1321e7de257c79bdbad60996a17d4b0f)
(br 164
(pk 7 25 0xaeb39be34248e9eabcf6d542587adfb7ab1ab6f1629a55ebc42d4bd54910df8bc216f8ac1307a1a814171d5b288427a186fcabdd5c0a9661380be97d3dcbd6482a4523b18b3af4f059b386b82b0daed341a129efee23b2f52059e5e9217b714e276e96abdfb9cc24ca2101170f05eaff30ca8a6a2866b341e73178340fcbde66f5d)
(br 171
(pk 8 22 0x798de7532122ead0f9eac127b6d85bcdfb28d7a4b55fc82a6b0b5f09c2ff0b5d9a2f928ac3b97adcc1793494b3e98ea649b1744875cf6c5d115b809babb7b5777e4d19c555e990c89b7308bcc3e5983e4db2f6346705f35324d82f124d9611502adc3eab8ba1a2e211be8142e3d940ade37fed7ff909db6513a2815bd9dead79d6e720b96eba425a1e49872ee963baa0bd7a8561ecbcba1cd75e439e69a8f7823db782f676afd)
(pk 9 29 0x9edeab7608425d2db0d5e52abbe74d2d699ccd5872ddbab8eafb22eb27a425a6adae9461facdec6dbde5e1b6d57b31aea1ca0bc5ff70f817755b914e8fcb4765f0f02ec33adeaa054eae13a594adcd41a1caf365ec1673045a2d35dedadcfb1579a3a878b9cc65a7157f31b6759e83dec3e4d5bbe7521fd57217cf4a6260909369a13233da60b397e4676d69b823860bd1c67b731f987c1e598be9385ed6473d86b7566a48259b22471ba59bdb29efcf52dcf797baccba3287a95bc4957d7e0a6a994d4b4f55d5c5e6ae19528fd9cf56c6ba1a81463670b734777f8eaf555549dbb979b613a88fd826f7439e8ce6eeb353fa2a130d3d31abceab847a5a880a6ecf97957b77998c5bd3a72be7f6971a992f50d26cbf0f9d5e612bce6f5d322d2a53e70d176d3216a8eaddad3ef616eebf60ee4cde5f8fdba920d0f7d05e554cbe6a417998d36cdf4a2415bfd05e7e0d28a95ec4f748927a1e3566f07971abab834b13db05d0c6acdece171ace5995e33b79ed16ffc142cc6a2f414af512d3a83c420f0d2298d6a90bdbe99cdebbd986ad9c8a84c1157f3015b3d8abfd04db93d9a798687ea4893d2106be70f31b9))))
(br 174
(pk 7 30 0x7895abaef9256e34729ea55c56bce96699a4d63582bd5a6484ad55e731a15efd556e91a2e6a3f10cf57d6603cfd91718ba73f89182e5607d54266a3f6ebc8877a8aab6b054d10c9e4d151c83c747ef64ef9aeff88fcca38d4c9c11b47e622ae634d7b1ec6d551acc38d21addd663dfec1ec104c43079a989356e38d13bc78e3d98cc4a56349ca2f196ddaac14d78be775983d82bf7757)
(br 156
(pk 7 27 0x3bf792364d4a2941be582433d2948ddb10c47c73782ea5c149349a59b5d5f90bc729a36dfeeb35d5c431f9bff7078b809a97c539bc3e9a6a5f016ae3f25eb24b311deac14f66bb71de6c7fb01ca8d9e835bfdabba1bbf269fb6c769f71d3dfdd3d5e60d49)
(pk 9 31 0x925920f31a2107b6bca4e6e96635981e1abce5885e5f848aff2481fe3fb5baeb8e5ea21d86f64f4ec7b790a8e4e4a657f9621ca1b09f057883c85aa3d9d1ef8eb72c906b8ef10bcb1491395943be2b72cc7b1ede677cc6b542f71fcd570bfd7aa77df1a7d96265fdbb35bbc577f71dfa49d4369ce2190846859acf68579da774496ef59893aa1bf5ea11a8719b597e5f094f93da7c8e416656421e79a56f0f1c3272d28baab8549e3f237ca77c763ab24b10784e0d9923f612daf56d52179f15d5dd66fdb5df522bfc79f12f8ea3dd6696d5c2cfa188629cb3dd35610a5e1e3c4dae6a74b095d24a95bc10aea65038bbe6ad86fdc9fb70f75061b7d7b548474b941a12029be2bfd82f9c8ea55d5cd59d5e7828760f1f81e36ca329629b79cf7e7adb3045f6d7ce1435d1daeaeeb3096a91c5d1b1d5b68fff7175d4d5a7a7ef6c32aebc5626dd28bc6f36b1a23a728842f1624e5659a529d87f8d74d5adc17b1a27a03e24727aff6cdf834b1166f569df756ab8ba9df7eeeb36d9b4a74f9cd6e1ef28d17))))))
(br 235
(br 27
(br 102
(br 182
(pk 8 29 0xe9af17ec9a4ce0a838ca03908ff8e0be7afa35d8fc3417a5265e6db00ef5763588cbf39e643648841b0b5ea39ff6421ce218547edb4f43ce9a177ee219caf9deacd7637e0ed96757305bab8acd2f318b36f09cabe6a0238d1aedbc437de3b742cd623f52bd5e097f9bc5f7d0dd02a0e757ce35697ac960f431ad2fd5272b0506ca79a7db977fc7305bcb9f5634ce5751bfa18668475d54632266123f7d60bd59adbd1a6aec4bcde21e083637ef56f32bc1a9eac88ecbf0a966026b333577d1fdb843d124d7e3b1f8cc5ffa233ad28874249f7989d0de618d29aec1bb716203a9106fe7294eca5179086221a579dc9dfb796e8d32e78a52c436c1403cd17f98e37ab4efbc539c723b1ce656ed55d)
(br 174
(pk 8 21 0x3e6a72935740fb705e37e0bc5412d7671cc417ea9bc9725d1b9e35ddc8176aa34b96349c17c725c164687fafbcefd9e17460b90c0b3b886566b1bdcc6c13b559e0f2f9aa7f0f56eb5652241e3115b3c9b1d5cc327d93426e48d6e85c766f5663a9cc8bdf32358e8be1e27c446b517c0dc5ef115bcae71cac6f6505c8677ee997932de05f1d2fd9972627beef46862a75ca31bfc7048a5a53903c52d9a6a124722b28247c5d589146cc6d5468b5dee63ec8d2f968b465326530eb937e0cb)
(pk 9 25 0x5c909ae31986c4272538785433778738ff41caf746b347e1188e6f79978d8549a8d3bcfc726510f3c7ab998ecd48d1547283895dfbc532741b31af8e9a9183c57d229d82992fc76a25b9e5f6935d80d95a6b491b9e4d478c722bbf7c701046e326495b48fcca83e799e5a3b33f48fc2664cf2cc01cf55c5707908cfef295cbd5a8b77da6d2c17c6aff1597476120f46fded94eef2d011f92ddc25acd4f9d7c18c373e4e0391de62ccdefdc577ef556e71c1e7bb556ecbc57699c7c6d2a22181f4e1a7ba940fb9328b7392ff9a8d1321fe22ae0dcf398291a7b807528bdaa1cc6d4e0b504a531cb2b349a340db916fede8e5e045a1b788344a470c855ac560db98bb155e5ff7852a2055e23cb6f3df157f60d8de1b2b07ee84de90dfe20f8a78d13bf3dbaaf159dc3fccda60cd17c53e2fe8b4ceecf6a9d8ef4d815f3bc0f8d8eccc2508f6a6dcb4c8e3b1363b7ee4c2b730ad5e3631dc8ed096e9aca71c37aa5395e272f97e1b6af79ef9cc66110ca7d5eff8ed4e2577a3471cac1a9a53a10937aaa12e904ea97f0518b83b5165e520bf662b8cd5e438eb2c165f69464694bde32b50131)))
(br 96
(pk 8 26 0x1edc11ed4bc43257972a5a64fa223cee2bbce386c328aa252ef21da6f7024ea3bc147304f6524f092343275a513c267daded4e12467322c98ea9e2ec76c369bc8647ba53bdab04e448a3bf129137acef05857f46c3b4695e1fed24dc527bc4c1a74dc323b0f48fa2731ee24d59e33e0ca34aaa9137ad9139c64f8789ed627cf85dbe8469caf27e33c4c3abf0453913049e932f8c5ed619fd321f7b8e61e29def2edc3b25a654f23be19eb3728f84446243de477c3c332346ac3c76b952b1a07c993f910ca115994f821f698eb15264b39305360f759825989b6a23444c6f6c31873bd5)
(br 90
(br 164
(pk 6 16 0x1ee01c730faf08dc6a40fbd41676f9795e2f0a9a98dec39d505ce9085f3b6aabcd43f141507fd0bb29454ef8b1fa9305f829acd)
(br 220
(pk 8 27 0x7ab06d7220e4326621abda5b1be59784eb7020565e038686de62e3c8c7f67ce39534361ceefd9785f0280d5ca2d312ccf9c5e6444602b7b90d8780d0f00ffb94f3e65e753498bdc5a26d7c557aa7176972bd0fde3f72b303d94317bcd2d3dbcd1aef1fe4f26cd7681cc3add40a8391b5527720fed815dfaf3bdf7932876d517834fd8dbcd622ae0cc5d2ff7b64d10ed31da2a89d5941a27f797c97e6bce771f9a8625bac448cbc36e48ad2468ed074f93dec93990e64f0961986f3469ed158166ae532111d8788ccf39282e1e270662e1395907d549)
(br 80
(pk 7 20 0x18c378deafa6fa3a8a3b22ccb0c219331778843c9e1f1df72ffa28c8dcbbd0abe9c53dc90cf8c6360da1120927969ecc3b228d0241aa729e893c5edc05f170c621f1762da705edcfde9cd)
(pk 9 22 0x3bc1ab705d8b9875bb74e87a644dd1e987112ddd411fdc7fa51ab85f6cdacd3963d4c6b93b05cc409b700e96a7633505c6337e8f6f30e5d50223bfb1fb1b6c76166fb0d8b82227352f894fdf741bb7e4d391de5e7b13e4a12f79aa6b22390e46c8d0e425c8ee96e9f644d508ef9a46fee18d2fc680f1e9ec2bcd35231293c7e0f43697230fd6f791bf4bce07b8d324393d3705798bb1c87f7a8ecdb313d9584946a597d6ef30bd07210dea8598272f85e688decb17f135d5726447add4ef95e2f20ea273634636640d1b136dc3c7fd50ed09a42f0d83caf732d45965cb50e6d5751d9690ae5ec2dc8a3587266b306cc6bea1ea3b6e96217778b3f21f3fc69f1a97dcbbc3ce0f0bcf71ec073e7468b30cc4cd29ef3abbe9dcbe1b39a8879d916346356206c0719041a9b98d58bc9eefb6e4c9eff7081c4933fba1044ac8710c1d5e8f608ae54500f8cc69b84dbbecef8039ff0797d0f50d879df5e537b761c7b017b436fa7b948e85e06878075bba97a91a83adcb10bf540946be81e7b235e4b10bc2efb0ebebab6d1ea31b860dcefcd205))))
(br 60
(pk 9 25 0x322090d2f8cd44c388781c8f52515f8dd7bb229e07b57593463a6c660a2dfac6ff9482cbea29929c165f07b1eb3526d798c48ea129e5c8ee992c2a6ad327a65448e127b111a97d32d3636af89720b890c82c9e67fd779a97cc41dd56b67adcd56ad5ed26a0f4d46cf87563a74c9a97ceed3058cc36ff83ca7ef4d9cc5d82b1265e7396f2198582fbaef2b332f1503dab32fc15ea4b027f57ee95f1ed50ab05a64d9dc96bf137e57a92c0827db2bdfce4012583c45e2d2f2c144a7d9177f1c0f329d48f699ccca66b96453e5df10b517e7f4385d9ac446405bdc4935337be5f936b9cf0cc3346b497e6238e253e9e3e632689e7c6a73991d83f5ff3dcca21ae5bafdd7f86c8d06b4f3b8d2c4329396265d5aab93a3a8978c33f4bbec77c3bc7af10afd30e4727ae5912139bfeb43ac6d658b54848e3da655e433e2f1d53ed5797ffcc2ed35aac65f4c83c1a9f352d52238f8ca4bb90c8ae9f2907b8e4685433d25cb51d059e5093fde67a79debe129ed2de7e98c5)
(br 78
(br 156
(pk 7 17 0x30c8a25e39eca5de9f29daee54a0fc3c30f235917ee7ba9e9de66a6ada55e46cf849cca29e2371903a2a7e9668eab926c1ea5234ec961710c930d423abbc1e52737669a6de0959de46a89375a5a4c7673b7)
(br 180
(pk 8 20 0x1d5acffdbbe35aa064ea8f8d4a6b1d70d8df1aa54fcd186caa50d799ac3e9f07f1bec193ab0532b70fb4b1b2083ed6244820d0cb5667b191d48762b3d667cf94935ab60bcd871d59ee63ecd5834a4c38870c2e3b2c4751db985e3ae33bd94756199427058d12c762b90e46af3b84b4a7d2ed6ea73217b25a944620bbc5722cc9aec910d4c17959a48fb35aeca0531cd634a54b77ed843d19310ee94acff327d4ad6c0adb230890e97297bb907daa5275799248b823ae304b1a19dbb487f86090f8e59105f723a99b1a9668c6a2b98e6db5c9873a8ea2bcdf391d4a42768d)
(br 216
(pk 9 21 0x755c889ccf66ac57fcb72dee4a4c683424bb1d43ccf421773458a698d60909cda49f117fce83e69631b3562918948b3e6aa49154ec6d2999a5b9ae6b548e26c7d154b7230dab14e61f29c464c7bf6e09fac307f54c38a30e2a7c3f34d5a5468fb2791a84c32495983cd58078ebd457230da9111cc39a2e1eeded664f9620d307196f726a42763ef1c3941e427d93f89aad58bacc3baaae4dc0a55665822c6dcf730c9b149f8c60bab1a1c3be245ff8ea4f1111a0d529d91572750f1152d824f5ce1a95aa3bdb25832756a888ede23e356b935788350ce507a0b836f6f12e47b8ca4990f03f0cffba8845ec1dd0fba508cf70975228d9c746cd06d620e5629b8cd51e8cfe38f79a1a2967daee475606bd9ac2346bbd7335abc70f5d0c7b5664d13a49ab822b323a94a42573326db8e97737eaf4d4b946852767a9cfb05ec3a4aaa5f972ef0d91a4dfd1f7ac1a4bc06def8d6212ce56082e84d53d8f5ab1d598d7aba648e9df2b3605609ecf7dd04e0f50f88fa270e530c5c9f7b5787a0b8687ce6471d94bc43f05)
(pk 9 27 0xe47bb76abc959f7e3dc4e17a58347eed7d66589aecfb489598eb4a0d3284e433bff7c0d0f0eca71944a69ab63743557df295d4a57b3dc46cf50087fbc4bee76cf252441e7e0c83c679fdba6e155ca5a941a176f64f0912f06b193dd412743f06849ed727607dac776ec387597ff1ab4511b8622ac45764bc82a8b22ca81cf5727baae4c3450f9cd4a7bbd5d73320f87ac38ca1245469d54ab930ec687b5b8684bc48d505721fd51e22e843b2961a2a94f2eab930ed7b7394632c56ed6d212b93987f4e5ce44a5e861f9caf1229add4e824bb3de6aae6ab18e823ad447ba50923a697e7dab3dba184e1732835e6079cf79ee3bfea57ba739df92f32cc87656490bceac4734fa17f887befeaa1ee38defcfceb31e9e6c68179edee1eee8cfdbc107863db6abc664b047bc0a9a24ef202d52f8354664e181e75df90ea051e337e925bbef99e09f742e3ae3a11ee0d25e838cdde52ea470f5b6588f71f61b8cfc724d469ef8d946e446d283d27a48282b124ae78e1e98dc7df86ac1b8cd769ca471583c2f0358d30e56681d94476b52bcc1a588cad588c7a31a8ddd18d3daaa0f67b8e84619f82f127b38e1a9f3df5412992111aa475aa8a0ff155f05))))
(pk 6 25 0x5e6560af77be0bfec47273bfe82ff20d4dc17909ed4e599cc4fb2bacce6c6817179fcacde45dd2864752b29d1704224d1f11a764bca7f9c123d0afef7b8f7650cdb824ea429fdb))))))
(br 14
(br 143
(br 140
(pk 8 31 0x2947a473ed370c9dc4a93dc744d86670bc59b09d59ef34993e6d98d07aba25ed49b08b307b82cfa7308eb05681791b57acd2a52e87e683e12a987b89234dcfb52d6e60ef7bcadfb0d53090b84c1f731da5c17d601333f1fc368f4fae42f619f65d7929c762ad7141dcfbd83dc4fd7954c1384faeaef479fcc39ed23a8f8275a2b7833cf22a49fdf5a87bb787cf363c258b4a68e62c6e4ea9b147bbd96cb)
(br 161
(pk 6 13 0x1143e3b07c4a9d8426f11fd4f9e53c79734e7b4dccef212dbc605bc9fdb63e132d963fb5)
(pk 9 26 0x7d57822af1d8bd464feb118a88fd5c3b0793e5caf5a237b2505c48ce557888ccc743dabc9f3da962949913b2bc48a777c968c8bdec38c1e4b1f0956c784fc65a53f78541e634623d62ba5c74ee13ef8c266e61b048118cfc4b89bf63a8794e7e52539d06759bfe9fc25151debc391b3493d1819d382d0387ebe3c7361619bc748f04731f865eae799d9e78675471620d5c7df4e4556901cf8d19562bac207fee61eb07b82246f3aa7deedc7f1d93c4ff32dc483ce6d4c20fb39bdeae1fe440efa30616752e7370cf843fc68f5a6175308eb37578bb40ef571cf1a3ced72c3207639f258ffeb488d869e554e6b92d1ccc54e4f0fa7c58d79bc5df6112059dce6414361f379d4153361bd5df424d758d4e71427e31dbdf91687e7db225aa48e7b3ce1b0e3d0710c2ef10d8547e7f2384ce67b798a2d3ab922b4eb05da91f13cba5aa70ce584ceeea18d78962ba756b635c8bbe01d861fb3cf85dc34fb597fe0af11286c66c889c1d1545d2cb43e61c79ccee618d9a8091fe22417a9133863fb09c1e1279dbc21eeea5a9f6305eb14e52e7e731af13dd2cd)))
(br 164
(pk 9 30 0x138599274b38ecd4241d8bcf4fa2760bbc32b39d1a7ac4c3b2b35a11d5329ec519d49f534118af727fcc338b6bc5ff734c766a2cce6bad517ac927adc00efdd55ac7ba6629eacfdd56bdfbac92f59e9ead9caa84af5d22e8495e1a9e27e5e420e56a47be9af79327433b4aa62bbd5979741a123a4f32abc5443aa3da00e25de6beadf5e76e1d1d53d27a0f143b6732e096e3ddd66face654517664b2f05d081704ced157c171dfa33ee9a63c6742ab8ced68a93bf760a6bab79c7a091d0ab4b55f4dd0e56977e9ca021bf2fb5472fdbe84f97add79f082474aabdca74261970ee930549836e098f92e0b02dde6ad6f8c3619731452e2a73539873a94b558f58e663a3141d65266dc85a94e5b9d4f3184876c7e41b2b3cb511fbc33a734d487436e60ef74d7e64eb7af6f3c82edbc630b3b31f93ab7ee2cce6b92d1bc76a665ac2a1dabc493eab88bf5d4493af3277e68af651d211c84ea57d294f5f387aba24eabd94e2485c4f3f7aff4e765e021137b565b86a4e53bea4e64f5709af25c044c5bba77be97e285d9a5f8f3225d7b26a4ed4dd47a10f)
(br 171
(pk 9 25 0x3742edb1ebdf11609bacec305c56deefc3983866db21aa9babd74907d5015e9b5968b9087d147a3df396f1ef9c85b4b56f38b4d49b4c91c255e9cc42ce2f0d5c2cea5a138729188fd5ae5a7095e473aa8a7dc825ac37ec5d0db716e02a2c33c6a7c1ad3452d1704a14c9d585275572f229150bd87726da411d65f61b75b68a731705caddec2938796a584a649b505df80a0e466675399a9dc16d522d16957a4e75efe32d0e7555979ec2a3fc2b49cccd5df985cc2b0d0100e90cd7c742bef2df5467a50c2e6568f3c5f1868cf7f5a28b99faa737ab1e764e136d944639d6e6dd54cbff6090f31a09512141c1633554e9ee6812d616bfc938493276c246aaaf4ab8ae4f8e71994146d50e45c57a3218168a577c6610584e6d5efc39196817f62bc2c9b094f88655c6f175c9ab4d29552fbf655e0e058b62a1034bd4671ee991ed39e14e1731957a85e25fb3f66bd2f620a84d68f91145562e0968b449ddcc8a9b0de757363097b22b3daa2b0b8f78d3fde168653e414eb16581edd77e396acb83e5a8adca0fd26e8a7bdafd)
(br 101
(br 213
(pk 7 21 0x2dcaad3b1a89e4947f968ef02a2256969b74e9363bc5349e665a7456e87945094e6ea6cfe33e997ed2a27b50a95ade4cc7f0824d99fdf5e7922bfb5349553357a5daac677527525349983df577b4a58cbf092077b43d5d7d3cbeb75345c7b4f835b95b62edbac25dddf03d676f078efc5cff6e1f74fde4f557a5fbbdf466564d3ac33dac2114f84cbf09619ecd50a3)
(br 220
(pk 8 34 0x30517356020388f01c0594c443979a4561e47258bc49cf025776c174cc072383cb10bebc659ed2524da6b5b227560a6ad48924d24da2b051666ad91654fbf63b10e5ef9c8e199752d9784e3b23be7af554c62f7f186598c5e6cf1ddb9a4a7b72385f82329742f6d83dfb4d9ce035fdec336a34e0addbc58837092e96af4522889a8c587bdaa2aa1afd925ac623fdbb55341e7e1993276d3064eb8de626cd28c761a63c252d69ac888d7e3fabcaff3447f358ed329a02136561293f10ed4a706a167)
(pk 8 25 0x692e292c1e3aa09184137a288c4c475e8fb438ce1f80cbfa09cb941157da7d238ad3856aa876ddacc3e5349b61d78ba1d8ab4f33d8343f8a4737b0c22f6a6ec65bad3a8a7d72ec891b294eb707948065c7cd6c6bf2bda98c667b6507c5210ce5cc6c3986dc31526190ad10e311e8575791d6e4201d2e31d7968eb556e4266222ea3084348f4c579996ba81a5bae9db77090e5d18918bbeaf0fef34e46c89d9170d3422130eda88d49d4f73d29dbca7234d23a64de3a4156e1f34d49d4d5863b0ead11a6d9c3ab7a2eb1184482b229ad65ac602f3a4158661b550823fc8cce975b9083c9b350f8ed7e2301795542e013f54c561511999a6f65f82e1542afa23c90ee96b19a9fcf68a48239a593)))
(br 185
(pk 9 28 0x6f29c4f8f57cfb0b2223a3f0cd6fe1af0ebc9b0ca6e4f1d618a1878f0ca9d373fad26af87bf576b158648d8d37fa47a28f8993ddf98d185c9b25c7d260fa9dfc320d3d94ea419af26eb6199eb4d6735f0ad8f744f6b26c3e471e33d5717ff57a97deacca3157ac330e4f298a4d2791adce85f9eaeb5ace6533456af2b815655550722cb57f929d6faaea4f87c17f2d854b4e0d2d7526d912f81ae67b61948113657c56a632f98722a3d2d69cc9a74321042583adc8422fd5a3a9e25f18f918a758570db197bf2c74b7efc2b858410782ea4d54dc7aaa1fb3fc81b2e05a5959af5608958dba77f5503c9b77e52d6bf4e74b84fe92de53c9f20a634f4982daca5188dba3ff20994569c30e28663c9b6b5b99efe4789c1392a949f46237323c8f2f02c3c6346c34f09f6e74bf5e2df087e74db0f2953605a9174342097d867b024fb1a29056afb)
(pk 9 23 0x19c3ac6cf99377083c417591668fb45a723d1568b4bac316c516b3914acf3630a9183c904b584d4ed87319912d3b6b0cf0ca7469b02d3235c342798cecfc24da687ad23edbc6f9626decc38a1771b3ebf4c26587c63e28cd234b52bbf7ecdd3315b2a58ae461cebdac01c34bff265e04efccf8f65e2b894fdee91d54f7c54746f2d0fbc1f9d862ae1a2d414963ece0135c7a9df391cd3df37db8b9ecbe0cf1b6c7bf0715808f6cf63db655b9efb5ade9c83848a28eca31e3a9234d056b4657a363650127af6c88552cbf2e8f6de33d2f911cca6799707e70a7df1afdf8a5a675383bc1644f7f9c476ef1a0a90510f454e3b1d231ef2eaa5b87d14bf232de9d4af9e6bf833172497ddfbc8751c9c3b15b74bf2fb5878bf0688e9c4dad3df5153810f997b3e282f632e87ac89f7f3a0e3a0fdb8921ea5d20135bf8ce5c69d639a9cec664b8a5a97d575))))))
(br 143
(br 140
(pk 7 17 0x12440a6afbfcf7947a4c2629486121393892f22aff7c46f6a77efaf26f3df054b09efd55cf77ee7e37982937f87e01dc752ed935e201cf1ca59b403803b1a2ccf8d788bd7f886fdc5dddbfe9c79621a4c2a6a8f1986fc272ffbd47edb1bfc4f64bf3fb)
(pk 9 29 0xebf437fdf27dd643968b31d02ad39d9f0073dd3d644b4738604ac548aff1f9eec116785f3b6cc3312909c1239ec7bd6613a138fc9e0fe920a18ad47a8f73e27e1862ebfb3c5fb14112b4b0e5af27530ac6ddf3b6cc39e8c6729fb3fe2e32273c10f4599efc863276eb6ff730cb4ea9f2ddbc9f7b64462178dee6ead1409c2760bb1f663825adacd1ea37e19d5972a7a2d0ed3cf8ed158d29c24e61e9edfbe0a5393c7e4bc82a6e4fcf4a73913fc862eac190c53d90475539a948f68e6d89c145d8270cf1091cb78b13b1149f4f910e5846f2786c052c4fc69411d8cedc7dc23f6ea5db66a46ef2782ec8d636e6f7336c9eb419398cf5e32dd2cb74f807079bc496eda45c894eb413e25bb98e4f6ba379d584334a0591f867d88dcc2a1309c31d26a1cb0cbb2079e987def130c1687174e8f70c525b6fd9f93e7b18b18a4bba522b4a6ea73a9ee093a479882eb54af122f90c47d3cf3174527b894f8522fc6218b30498b22636d356c1171a9fb3d4b86681622c790e2e1b7794e8b2dc778bc843cf099aa1))
(br 164
(pk 8 21 0x9f8c9912d6429ad21f04e0a52b73059f55dd662bc598b9d93c16efc6f21665d8264ffa4224de6f6da2117652f33ab48781e7bdb80fb72d0bd7a9ecea7417bcdf4f735747d1f0e9dbacd3e6de39aa0b27bde3307b486c02871d578dad43bba71a01a1e7b7b4b10df8eae8bafa171c688735e485bad560fee07955c63d23be74f485e6d560e0a9ca079763983c845e8f51cdec369ed3e4ffa0f2ec509f0fb72e91e84e81b69cf8ef1c0d809768f1666d351f01c124f7b36b594fd3c90a9ee00f829941e421ca93109d03c176d4f51e932fdb85d90f5e1d2ccd2d4644aceb3d5514552909d9f4da093a644ec3621f4c7bc5176a529c16f)
(br 171
(pk 9 26 0x6e81ad57ec070f81ab7588df4a37878dffb9e4d39a798a995e71167ad3178f76f1a69933424def22ea8856adc6ebd98cb45c34421e592176d8864bd3eb732a6a95a79f861158726c1ed3c33787ab70f9904ea734efbe35742a9e56ee3b984b48243c2bb507c54975bf780b3dc57795914435b84e08039555d5eacf71e68fdc5092dd50868fe8c3330eb03cd16aeb496f326f3eea9ac2d5e7467a0fe52c2a0e5fd9bc2703dce5d0cba5afda5eefc655deadfb4bdc7795e7093572edb994c68c5c79cfaa896de39bff9e5bf4c605c52384e9f0f849fbb72d7d0ab4cacc7ba31d55de65690a9bda62f1ccb4243c523ad10c8de249ca1ad210e2bbcaf5addc102a2e81c1684b77d379d0bd7e84177872bcc07df0e7796084e219e4b304e4e55ea2e1ce79ef3f77f9e6aaf5606b8f79d571de2e7410c5ebcf9e767cd1a8df14b42fd52581e776b39bcb1832845c9cadad51664f5cf3560ede1)
(br 185
(pk 9 26 0x27c749fc2af2f8aec5db22c318936293e32478c4752e4f5a4b887a735176ba0b19ca2eebd2ec145da718b5e3133145bafe94e53eb1f27a5a37d78c50531f915b051e153ecbb741b4e2aa4deae61455a53a6c5a6232a0e0f1893c9b0ca4d03aa643af89a57d625feb989e736b466b2ec4f2d47e18c6c38f399364625f4a4f176d65faf22a9c9eb70ff3c8ddfb74e92609e34b1d618c4be05d447a7dacaeaf522d4b914be7d0f1d5b90b8e5722a7f3c045d8fb8c7c87318345d90e9e4148c53ac5d059143401961783cc6a656eefdaca5fb5f81ada0ba5fd02ce81e9e450906dc32c652fdded6e8e82cca17b57081e3ab75d23ff67e305c22cc2fc11ee1772dbcfd8fdba2b4e2f58a6f12e2afb5e19a91e615a25239498759cc9e15a32f982e19ada8ed78a53585ed129363a1f354f8a43c4fc6d642024662fb)
(pk 9 21 0x797d1444f156a8ff46aa959a4becf938a2dfdf92cfcf2efd3e25554270a85da49f4fe5c5fe392b29f48e72e043fe2ed28cc123026205daa8f6c9757808822488c5de5f5dcf2756c12782e566d398ec72db33d82fb84fa1e3c693d8d309fb57e73e919a759cc462e5934a4fcf49e7d1f25e188c9f44b44faf09ed3fd8fce6cf2d4f57c3f3bb4886a551237cedb0334083aa7d34a79f40b5a892c5e6abce818a4e96325eaaaa24e33cf013f08d276c1384e941ce79170cb72538e01f54156f21cefce872a990ec10a8fc74ec8f311738ef7cd597fb2aa5ea0ed55783f0a58e4433790e310aa5cbefd958766f07b498f090e3bba6161974d28cc333f0d546180f649ac8f8a730f969c702625799986dfc8c3c7198562f272f9291d2613a0d6e81eba6343d3743b9df7fdec4f5c755d24d6069daff30ed30fb6cb1cf185873da5855ff7b4829d4c62b5bbdd864cab3078eb78c2b5344de19a9870398c7c8c1f3b0c3fee39d653a1316593)))))))
(br 84
(pk 0 0 0x0)
(br 40
(br 248
(br 102
(br 143
(pk 7 18 0x4dbcf23cc46de791e62d762ae7e189667fda866de239d85d96e256a9639e355922de67a3ccc6f2b2d18fd2ddf7c935740a3d4aaf188866d678fcd473fa63f7c5df23b174b3211796e9aef159755e6a2cc7e1e0ac0defa94031faaef25d188b3f3)
(br 52
(pk 7 26 0x7d86bb76ffa138361a06bdc4553806fb1d29ce6bffbc077be2e3b5e70e75fe972b37e7b6dbaf9c6fa5375f7c8076480657b4a72be7e3af3b6d7fcd1bc5e12f033df546f5ba116f9ef9c86eae1eff4842f0d9f672b28efb73f1eea5f31394fc1add0f02f8de67d9adb2131007c7f7edb6a8b8728866a5f2dfcbcc0fdd04efdc2f37b740ccf6593)
(br 166
(pk 8 32 0x5b8ea3aa5ef760f5210044f35e48e4cb053d451db69dfdfe77eb13293d75763de913788604e750988677a6f1c1606392dfbf195623ad5fa32989f4fd4a976904ef771d55094d2153adc3407a8fc8ef9cca588978fb4dabb1d4037b808cd4e52a45abb73013bdd4424d46635df97fc0d48b3ce42aabe71fcf509780fb5985e00e7b988ab9ee13dfe21801c0c3377f6e21825a5dfa9daad76779f85e31fa2dfeb7bcc31a57d89eaf7db)
(pk 9 30 0x6c9ca06af09aeae935fe32a9e58f7d219291d8bd6f57ac92c4d61aa5171be75705fd58fc097a88d96fc645cbf1f91cdef9cb11d8e81ad78e5987badc77821cabfc8ef562ccc1166d5c7e1ce6b302e37b605c395aec6fc9ca4e5b7138f77abdd3f70bf5b7bbfe9b8b323995b6dd37be719586d213eae423b0f16483643ba1ea5f307da5e3f32ac9e38e439c394b1163394d5df5baa50dff91f60ba3bf72c5757592f3554ca0f3ecd034b337508036bbf37a8162c3ee8dbe9ee3f6abf7529086f7b8cbe658bec5e0da4db6bfc9ea5ca2b792116609fdcb5376341deae4bcbf592a52c4da2ef30e61fbaba27af923d74ef3cbbc7eca5f17766e38060401bde64e3e30eb52f5fa3dfcc9fa5310f7024d1b01a3c1760fd01a2fefa5c9b8c6f5b83d3591529752fde5bbea6e91f3cd138ba847bea9df757182f7379c75abab8ec247ea21bf5ea0f2ea681e277ced6a59ca7edc76d0c76c49ae80bef91efba4e51791c52f91ee1eddf375))))
(br 60
(br 143
(pk 7 16 0xe385811233f2f16e816f6d5350c63cc3ef3582e6674122f0f666359b79e514bfc6c051ef7d4e188f92fcf2bc43f7a28d43c4a131892f019dcf3ba2b1d4f04b48105b628dface3ac412f65a0ffa3d8662e3dc3d3be6342731fd5b85e6f5d)
(br 87
(pk 8 23 0x2c9215bb741ee4136c61af8c7bc334f38e7fa5e71d2474dabd5b6fda64b5df4e52ae9e83dc74bc335ea030bfcc0d311bc62f7187369eeb781cf15225e745c0f1882ede5fb6c2f375edde18f927ae82f3c7cc853564a5b8ed536a72a7adb4ef8344ff7bdc1fb72e986f625bd5abc5d395b68f539139fb09c8703c3637f8af5173f75e8275ea72db0bb1d7b05f54f14f1b413e08182e6a8df1c8f77886e39ec749e62d5c3ddbc6278d6a9575d5c9e8bcc15b5bf59253db96e1e696b7b01f2d3c19db9d0e8c41ef9cb7036b4f49e90e693be311efc577e877fd41d3d5e65b30edfbf10c9e3a37a7d44242b5f796185df1f2784af3a4f36fdacc3f32df834e5f1a3a0604ef7bfc133b934e936334b91f5e4d9f26eb4922bcea8927bdb21cf)
(pk 9 28 0x279ee0d3ba88eadc0cb612af399ff52e38654f9e4b2661ea6a20f52670d5e618969b78067cf3403aaadd5f3e5b9bcb330dc73dfcc37a7dfe00e2bcd4ee39bcbb322b737bfe0d0f05d7aa3d53d7984e28e1abce6a71abb79639ee383cbf93029fa5fcf3dc56b0bcc30bc3ccf330c80fd624518adeff81e9b27c2efb7b0f4c25f14b5a6c89b5ff320868de05fd1bce96b981a5885e471f76e7b37976078598bbf3f3be6b33c9b0c909ab3dc54f9ff0f4c9ff733ffa60ea5e190907b796b3229055d5d32c8bfe6f1761776ff1a096b3db1932de0f066dc8baa45297330dad681ad32dd24d5b8bb30d2f555b744c34c9d61c6c50c7361b4cb5b6dd211b24adc6adfa7ac6f27c6b785e7b5d359bc2b7b84825aed3e5a79a72c9f32e988de7dbf76790e8f17e2ec9e0bef2c401b7ee8e48abb06c3cba77988f8ba4cb7982a75b1bc55d8df071755757982728f51bf0c6a9e265904fa9e29c36abd8b66f27bcc97b1915ec3ed591677c03450fbcd556196b327a09fa4f1664380ce48f7abf1a0dfa9cf612f3b70f76e74f567b0bd08172ebcedc843c756369ee5df04fe948df6ed21765985d8fbfe36b54e8daba13bcd3d47a9e786fbf1)))
(br 192
(pk 9 28 0x1c77b98d1ee99234ca6bb7be635f47bb690bce7b546bb794bcc6b6b8e179952df48e0b9b4749e0b96661dba585ef71acc923dc668abd52dab9aef8df87ba492fcf16ff5ab6f5eb6f3d2aef5617b6df476e38bb6ae3ddab33daecfa37e35de0f52df5761b67a433d5f1a2ceeae368fb4731b9b4c469d96b5914e63b0bcb69b1ee6daa8f70931a13b22d23b4fd399efdb6cf76a85e9caea37b561669eb2bab1f54ed61f1d7bfce3dc4907cbb1d1a488bbf9e179b586f19a45356657ce1a0681a6f4bcc41b005ee99217925e4dfb9e9ca3dc5e316aade3d4311ee793137857f45cf29a1f09966d50d58b326ded6abd5bc8d66de6a9ce21db8a445f6c35757abb062fa2ed56aecd41a37ffb99e5b356d578925fb826098b93c66d2ef1ef14733a3dd367d9f4fbabba73567ab7d5d5dc7d56f7ce9a310686f4db4b1b558671c62cfa2093a4f66be73560d7564f76cb70431f3)
(br 96
(pk 8 26 0x1716661bd5966d5d7d325489086c045d5e8e9efc471cd5cca9612af175e73dfec09c3524477e790bcb3cf3cf51c87563a7b779deca59a48978877bfaa178eaf38e4435fefdb5d8af1736bcae8c13dfee12752922c6e3a7a9a92f3106dd62e656446d5d0f0991db0ebdff26c36178364bd9474b3091cf04d5830fe446e30da5ec37ec2f31ac16d0b379fdc170f05c872b304ca172ebf739dd304d5d28978e824e4057f82e62bd44bf54c739d4a45dd15bdcc1ea4cbbde424f6393a86dd66d5cf34a6dcf04c9b05cbe96dd0d839c4dc76d306dcdd651b51a454f2dd7ab75e274f7c3aeadab027de4f1d7b3bf6ab049e4682d2c56131dcf3bf1b6ddac37edd0f1ab21fd)
(br 90
(pk 8 24 0x32926d2a7513129cbb6d6606962760785f7bfdf88174252ed83cf68d1397c8d9fb4e53573dde20b7ab7ce58b6d79c9ca1e723dcc685e273e351e1bdd0599ede6ca5883d24328166599189dc9239235ec2e179fb588da1ff4195de2e1236a34f3e699316e81ff436f1724c6368abcf7e8b3392427b9633be1891af1079ec260d893a6d0b27b484c727b8e89365778b852131e1e7ee0f020b9f877c7873bdf76602a25f4998a3d5d47bf88da36778c46df1fa9e8ca31bd44689c7bed8166cafffec7e13b6de646bc53d7b2c4db1667ed621b157f13dd4a2f9a368b34ddff30e8f5176526d67ed694fb0c7699b7)
(pk 8 29 0x6536c55171c24a48d1b47fb61b5d57576b3eca694fdfd53859e92647c933b05cac7b0f4f8fdcd619a97c8a3f5eaefdb7de9cef71949f05dd472b247bb29ab8f74931a35829a426217a73804e7f39462492dce8e5a4cfd5fa61f1cfc66d683addf51ea9af386c724909cef3be2a0e02bab9efd04662b31a3119fff7b9aa57efc7b8bc5c3f3bf58f98fbdf8ca7e9a1b216abd82e1bf249a5de97f7c75a26aed5199c73f3ea34b10f88dc33e8df90e85df7e313bf8a579da4de6d761fa2bea3c667d3a9e33ddfac91d368e7ed55570d5dc8215f9310d9629ea328ead624e57b94a62abed9b6439e8799ca6d7b35d872bcd826aeb310fc463fa65357dd))))))
(br 143
(pk 9 24 0x3786385ed0c8ec3f7538ed49e7d5a1892b3c5b12d2c33d873538112a9091db0d3ff4c3650d9a8e69f461d4762eb46f493e85f580ba7f202d5f4fde7d09d253856ea9f37a78010f35609b492fde77cfedc27bdaaa2ec060e5480d3859eb1d5bcaf125a199bdcd4a6da2abc8cea5a761ef8bc5cb5ade4a5f32c92cc3dc976d6e39066fc0696460b955b6eccd5e5df9e1de937e1c6048c5b62e492d352dd4ec23918de76ea77c1e8b3f130cb1692df931b793e1e7b5d3f605c4a4c362a9dd5e155cdde12b6a7cfbe6dc3fdb3eeb2bcc48edd1f16a5866f34e1335421d475634f644da27bec339f01c12c893c3ec323bcbdf4dc1717e0af1264d28fc9bb1a7d910980cee1209d2241d61da73987e7a0b82e747ef20593cc5b67b5ed4aba2bc241e16d20bfbcd4f7cfd9e3b3c74a19a945763dbc3345220e9ff1d5738ffb1f3ce59ce3deff166634c147a273f1dbc1daae679dbfc49ad46f218aba48f724a95fbdb0ccf225ad262b77893f52cd40cd6b4754f5ecc10e86ceac3690ff1c7bbee79a969ec07d5)
(br 164
(pk 8 24 0x4dc30279cb15e69f1ad577b1626bb60a761f15eaba7855f1a298ebcf63d0ea64b5608dbd661dadc9793dde7bbcc5d9b41e9665b8bb0f350e7c90b0c0f351c6af53a1ee1e651660bb6a4d3d1cbce681b55c1e2cdba933ab0c75f3bdae82609953a33279398e6bc2ba2fd354599d2bf58a9b8e1febe025e9e6bcfb79caf1dbd443a70375e1e57be8f8166ad4cc3af792d93cf63a42245b9dbfe4f15c36babbbd8642d55fef23901884e924431bf10b0c06d5bd141e7b391bfe9aadcfa8aaf7329c492fada67d9e968b72ed7403423780f54fb1eaf3319bd33a4420f699aabd167c9e6a8f7e5acd769f0bc75d355484d424f29e27db8a43f0c1cdb96ea7fa49e3c84e82655cda5bd7a3c7c07)
(br 171
(br 102
(pk 8 22 0xc663730915cadacd41badad132abda46b1403f567bf79d7f82e13b6aacd319cc570905efdbecd1cde482f960df2697983259db9ad0897367c4e5c607cd1f1aea945a704126d6ae99e69961a283432398bdf3b54af9a6b348fb4c52e621812a7e82f977d8f70bcc71534bed379b565bb28d6accef7bb54744369ba92f6c3360a357bf55de5b79e735d2e78975f69be8ccc7448481c48138f48e852e76ea531eab5b78523b35dec882f8a2b0ea1398c62f01cc87514d7e9b7825beaad)
(pk 8 25 0x6b2910c8fe835910789ea649bfa9ac16a93ddb5fe7d21c51442fc140c357f5ccc303595ac482d5914e348b3be032ecd52127a5735019d134eb0c56bfde56e1273177fb1e48d47d870c31ecec53980f0530ed6b36083c3eea30ccda5f54532c89b7ebbf1663931a265ab25ef66a9d3743dfb3594a6bf62e471aefe346bb1ab7b9e85d8ecef9867bbfc1ce30698f0d35a5aadb1dcf8a30e39bec5dae95e9f69121f786061aeb779b49b2ea5a283d5e3e039b6d2d62f976a29f57806e0992281fc91dfb9e65d9ad6d5c305ce994874cf7c2586d6429f2e8cc8af715c7bf6645a201f784dc5d23ad29a8529b6afd1440d196ed322ea9d6f3e9fb9a170ea1134e8960adc56637d60b327dd50340cc14a386d2af15add8d4a2efbaad))
(br 87
(br 185
(pk 7 21 0x25b199e06a5c52e81abe60b6e111e191e926d818af468f11d3a78af8f3faf4b3571f82f1e5f8aee3b6c0642d22b313097e5f018afe42b855d29b17de5eae2b155265d296ecb8af310ac8f0b75cc9f39810c47c3101b74328aaf2789b4babcfd699e4f2d6eb4919d)
(pk 9 26 0x3c95593e78be924efeeadc5dfd9dc250240edb9babf09eff91ee81e8bb37fcb4c25757a45c30ae633b414a281d09377730cb0ed840945baf7c0f02094ed187fb696491bfc806bd64123c7f8ae1fe8dd987fad3111f44ee3fc7615f74a2055e46a45cc27bb6c92fd88f0d2cc3f3aa51790739ebe962fe3c474a2ff6c67e12f89c972eddd20cd0886891ecf5291a8cd6a9d3d58d2da36999088f74329f3df7751171c89a627401c5e53f924866a9adf96c84024a1315c756e24dd357795b8bd9ce0b8ecb063823b894bdb0e74474b52e7709dbab7011d868be020cc354e0086e91eeee6f4b1741db6491d21cf0b782122b8cc97add0779214f41baa0605f75b69e27be52e963fcf724b6c490ac5cf9f48bb30e5a88129754849e3a05c740b4b6c0226f9c9e839082e5f6b0f93c56570fc1aa22ba949fe4d327a4a4f34970e816f0092f49885e982be316d97e1392e8a95ad2e9385e9d0ef3c96926abd84ba40bd3f90ac76d2f21a696a8acf09bd6fb940beb3984ed349c733adb27cd47c7))
(br 80
(pk 8 25 0x6197c26b7790ca7c05e63afacf0edea2f55d0db34c5bacf0ebde9374bfc227a2a389f2e454d8d47c1f3ee36f2bcbe021f7d1734a30f579aaf4cb745cde2b2c51eac1485e59e0f976c74e4efa64b418e34f7b49b4b8654eb70d288567bedf4e05a3b0da62b8dfe413393ced88d3c97de6e9d3065cc66bac3ddbf494ed66d176d21fb70ad694e2d9fbb7b4fedeac59b59395ee1ddbac97d6eaf54f8fb1d8b36b310bd9f84693dc2fc2b76798d35d9d5b1cd25c216d230f4ecf70d0efcc0c463b6e8f7a431a76793d035b856579ed8647353b3ddbde44d3fd661f98bacfaa8bba630ec63b1f08e42761d6dad6e8b6aa6aaf77e6e91c53bc8fa70fbfed7e4992ee95be193)
(pk 9 27 0xd2be0b7d15e679fbfefdcd5c196f0bc9a1e4384475e89f3f3a259fad3ee93e71e8a083dba930bcdf857f4ec898c3ffa7d2aa4cbeaf0cb496cb82cc4db67dcf239053503f49363e16e93129c8cbb0ea78314f4dde4deaf1c9490b0937864f82bba70bd2f0aa6c31d1888c7ea4d2be4724c8da8d505399e6c2b4694775629e69ab8c4b43d2b89a73310bc57601cc68b32b30f7f729dbcbfcd2d52c5bfd97c7e5f8ae83ea9841a472d176c35283cc69e3a5faf24c1623d79ccaca743147aa69c5225a6d69ebfef924143eef0343e2b6acb8ee5731cf826db54df241a1996424f05c573a4fa5f74c2b4732d4f93d7ca2626e9cded035490541c9b6993d1882b525f0c6d35f9615eadb11f543d3c8b34b6f7ce618907fe756c15fb9b42f9a4d3126a9c9f8dba61379ce9031494a8f5b8dbf69c32f92c66f3e8f46d420f5054bb0cb41f310738cd56f5e176fac318f95d)))))))
(br 102
(br 166
(pk 8 20 0x1ee0d8bb6c46d2a9111ad64db6b90bd48bbf37a956cca05d7c8d328fc430919cd1ad545297d5fde65554395ef827528682fabc71b6172ff79294a5f554ac1b3ba5db66dcb04f4a4b4682e4a4b3315c1c355a2b4e75382c3bde3bb48916e7658744b3458eb2ae2ddcceed66b6fc9a588576e9ca3b5ca5d44caf9cffe8af1b2ff996fc43b486d441655d2d262e0d779361ddee0d2d2b6d8b61b3bd1a4d9be94e3af8f799024201aff679c434d328fde69927be9ca310185e6500eab9aa91305aec038ab7e6f6df9)
(br 169
(pk 5 12 0x6a99c9f78eea6357bfc5bffa7e7d139dfba0f9fe4d39be87c2c6506a6c35dcd3a3ddc7db)
(br 174
(pk 7 20 0xa712f0f4511af8db70f7916f540f3add123dd3d6e92f9d5c9a4314f2f8e2f84f82304be4d9574eafc73de73817126b33049b096f12f04c4609883eeae26fbed506d637a93432ff8c564a7ac132bc8df94e46b05ac2f63796a9de0bd382cee97799a3de949bf39f87396d5796e9dd44b58c242f5d)
(pk 9 30 0x2bfbc431fe2e01ae97ef6a7c4a4bce63b0f29c4af51ccd78dbcf105a8a4c39d7a84e2b95bc94e07d78bc0d869ef95be72eba95ecabe29d6e06bc4b35fd52be5c84f2ee1bd5e655550749af8ff3bbb35c91a378340c16662f8d3778ba94258c56335e7608c7de0b73211eedef2f31b963f00673239dda6d51c873cb3a6305e0f1b264cc35636240f960da11eef5782167a4747fba135e46d79e5bd5af54e71fb776c0d29cf7692fe69ab85edb36dab631be947987886b104e085ea5b02872a9157a139abb6c6aeba58966258bfc80f3796a64a18b8e83597aa65ff126adfbcdaa3aa9b6d827e0404e372cf2539c1adb26813b92c95aa21af52115875a441e792a506b4cb7e2b0bdfd8fd814ab8e835aec6f991abb6d0715dded60b1b29754f7c05531f8ec575f01ed7de4d82c3ed3398485ea2218ed79de845c05ceae094f506a7ad763b2fc7e17a97c8bed212d50c81effb18861396213649fb3570ac5c0806df805ee3f52f9f1cd22fcbe0377e6ae7b8862b8ffa73c99bbdb6423aa531))))
(br 60
(br 123
(pk 8 23 0x4b0bbe576fe5dfc67737658ead259e5f4c89334757e40cd6f6fdcb125a696a9dacf6f72890a696bca7397e4f2b1cc25059cded44d76a76b4d2dfb51bca7029725a9f0b962c0a6f97f43cd48196869827b505264967be9627739b5834d4a4f70667a74c6588acb4ea474fd7817a993eab9833d1d6b27ebcef6a7562511af63cf9dc8d5da7fcd08f6b9650bc9bfb93e7b608ae524985d2defba9a91a4f7bc747bc78b30bc1742d5c633df5a81c9e3a734cba87cc3864c6b6799f3cdde46969950bf74bc5f4b354ca6fd0657be3216f31006a53ed679b5305bc0b3baa29cb48f9afa933aaf5d)
(pk 9 34 0x1722d5d4c9ee977fdb59abdc723436f11d7b1a6be7ba9cbb2dc1d0d699de9b2e4bb6d93549d3faaac6f22b7bedb96f17d091cc3d742f055db56d62e588967f479ec3275de4b46877c4b305e066301e77aff310d7fcb9c8bc4c696cc8dbf4efaeb5963e619be864763d45df3585d5ed54c8881e5a7b6b7fc4a192979177df4fb8c0611dd1f455d91a99790cb1a4de6ee1c9e6220f14cd57a8f571c06d6d5175ad4e772c7e9081a588b37c6ffc5df1384aa7049d5bf6dbcd355e1394ff4c69f9e6a16edcf75385e6ea7bcca70411472f51e259976634728888c473c11834eaf2ea6cafcf34845ecd60444a6fe822d34f6f09eea6af2d53ed347d9ff75090891af209d5788bda713ded72c60904cdd6f31aa931add36259dd311ac6efaf12ccc49f28f7ecbe32b5192259974afef29d1a4dfa6b7b319f0441b17f4e1ef1198313bbc448bb25e2cc5899a64e69ad24faf02237ac098f71ddf39c310c6bd5e97a1fe58183112047f27da65890bbdba77015c96ce6c897e1911438ee9af2d4af1ee57cb0121478c449a92f644bf23d3f3c57eb694d811468378c46d383666d2dd26c9790eef5c866065f86591c11f))
(br 96
(pk 8 25 0xf6a27532e0554cbb1e737d290cd38e6fb4dc8e4bfdcc3a7c992650bdc53047c143c7154e53a3bdcfa213fd114e053dc3ea7f68f653d4d8611ff98dabac4224452ef94a763fc875b93c22ee375e2843c0bd7ceff994979fcd5b5677f028d78d4e52d5328568ef7528490adf3c3cd4eaad4618ce2b594a7c76174dd4e1d8f7a712093dc3b7b0cf55d411def83de5d078f76e69b94d8f627f93cb565d248b30ee7c3dcfdb823acc6b72ec170f31b74c786f7115ee8e06c9e46d2925e208bdc8e0f28cf944b33cd7a5629f04e6ef516b2948d7b5c9ab31af)
(br 98
(pk 8 29 0x94786cbe934b7be3f07fbc75ff61834ba21cf4cf7d3b1fff7166fd87d936b102e59be90a35f1a048f8365d91dff6188e765f35fd2ecf41bc1cbcf6310fe1b47031ac8d019ece65f0446ca67a3b2e8785d3dcf7c4635aee40b98be80d39cf4f61b3b8793df231b9ec17506aee67d8cb526525d54c5d5f04a349e9752e46b1948f9dc58e793df11746cef5c86de277235a424f6c13a6bf261892bb5e34c782aec63f58cee1b79306bc038f5037cc8e57e1bacd125acbe8f7913d3a1b47bdfaf1879e1a2efd0779efa774d82c55730e24cfc69aff9691c1ac179bdac68f7fddfb166069a5364693dd63b13e895e963b779d7d3165)
(br 140
(pk 7 22 0x3dcf7d6235d8685dffc6db51ca5c532fc127a9d9ebc42eac5577935356a059ebe733deec1fa13bcc2353e9bbccba7b97d866a2344cf4f9ee5fdfb3c94a0d60bcdd48d78b3c8e7bbd8c681876fa123af302ec69ab79b048eb64d8bc3ddec8efd80dc71d5d5d83fb8c3018ecb6292cea4d0934b36b)
(br 90
(pk 8 21 0xc61a7d925f484af65235b63a620ce4f4a293f195502fa26c16363a22d1420131a1bbfcfa8d7b1ed3945e2931bfb8bd42ecab131ae4ea992bd1a6d836972f126ca121b0e509d9798d7b86350878fb103dcbd81e2e09fdcc636249c698703dd48d7998d3dfe70c61a620f4c84e1263442b132f1661b6ebedea162598bdc902f58be7f105c53ed668d3b97df5f1a4ef8dad244fdf920761bcad2451eb262c7c4ea652c92c597bc54a52635f1a9df3daea797d7b9ca23d4abc841eecc7b99408a9c9afbe98cd)
(br 78
(br 161
(pk 6 12 0x359ae7d2e3b7992e9ca3ef8ad8e58ffba635cd397276077da9ba06318a4dc96061b258b8786b141e111f)
(br 112
(pk 8 24 0x61bebc417a58a9b99799e06d654dacf8a3861a124fdc9cc61aaef106aa6a54ba9c253d8206e2bd87b0f0c5eef1d2176126a3e31a24bab3db0555788877570f717096b3d9ae051d4629f27c0c9bb57fc8ad2d78674098f35af3f72c41ee38ac36a5013ded863e457ac4f7692396d4a46849c74e5632fbceb17e2180d3de2b900c629cb4e176123e45c16bb0ffcc27cc45df5e4f658b049e7327ee48be64727c484e53a2b041a4f7d031761f114c5f56fc3e12b9c6234ca1f09c43af9df)
(pk 9 33 0x4ef83b6adf3b6b35924f5c86de38dfbb2f1ec6449e0df9dac8292fc6eac0d3e9b6d597570d2aed6f631fcf3bedacc061cacf075733c4e04b2834c8835ed97e0982c61ca9eabceefdefbbc5603311c69fd97b8e6ad25f5e20d31aaf394c7d661db5bfe8a9df15846e39f789cd62229944f752bc493f4e538dadee3e74f35b2bf75d5c5e08daf30e035c844ec61a7bddff1ab2367c035ed4e4f2d995838d72738a3dd48eb1a1d93d649cd4ebabb59ee46d28f63984b58b1a730c6c06f15cb071aa63a6d67b6a518b5d87630c771e456a095f0dae4eb8c5d87297b904d7624fee0dd28ffbaf1132eac5e8e7599576d8768ef9d7575298d22b5608bdc3df1bca6c1de357a2bcccb58f95e3b32b4aa69b96d7209d63a5231a3c50cb9f75731b5609634756626b4da646bba506825ee18bab9210e31eb318dc76781b321b6eb1ab97b5e24755c310331ebf30ec7b730f)))
(pk 6 18 0x22e1a7db64d84b58922f293aa9465c105c3c2fa4bdc7b85ef607fd4d0c91af24de18eded4dc243e6ad3ecbdf3b04a4f703))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2.result
