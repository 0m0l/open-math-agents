import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3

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

private def cellTable : Nat := 0x1000af80062c0036a0006a7a9e93d6f41ec79e000b7000573caf21e678e0007d0002c800784003d200036779dd3beee1e076cf0bb5000c93b2ec400294ebbad000c280027400334e9ba4751d13aae81e273e0006900029800711cc72ce6b95000d9392e440018ce3b8d000bf800251c470e0015a709c138ae0400362001226f9bd8002e9bc6ee000dc6e9b980061c0029cdbb6c6e1b537eda1ce6ce0009b00092362d84003f2001f06b9ad8000ec00418d5b546b1a9800799a869e00064699a5800221a468e0012e689a135ed04002ce000a5000b033ace19e66ccfb35000bb8003319865e001a1000268007d19464e001ca6499180070c00442002166398d80080c0000a0022a629898008a18861cc5b0c631858008298460e0002b00107800819805fcc0afc6097d80011c00060bdaf45f17931ebc1905dccaaed0003c8006a9745ccbaae465971332b8400166001785b96d800434001f0b5ad50005f2d2b416c59e000c1000338001816458e00076589618003b96057cb2abd0006a8005095c56caeab4599592deac1b255e001950009a2aaaa40032200035000162a2a84003b4a7a9d0002b29aa64000b8a5a95000d6292a415251ca9a8d000ac80063c0034e0005f000ef800101404fca0a7d0003a27a9e1424eca1a745113928a9c4003460008e4d935800501344ce0008b000cc2629840010e000844b92d25e961324ae0019d000ea80071c0007e002050000e24a9212648e001f7000142429012247c93a3c4a11d8003e91c46c94a35000588002f11845c8ca2c4a91526e8a4001da0016e4491180037c002e487a1c4410d800154000a2001d9000212128410a41c85a0d0003f20a8240031081a0500054800601003fc809fc430fd800574002987d9f50005a80044c0008a0005a3d8f51ee7a40035c799e5000461e2780f83bc7c9dc3f0ed226761563ae001cd000dc1d2744000f60011f000f68000c8e438e001fb0010a800038e037e00002378dd800060dc36c709b5000fe1b26c0e235c729ac398d51ce6a40012c699a500074800690d033c6899d000b18002ac0037600082328c9196644003046398c330c519a624002fa00168308c180034c0037a000922f8bd17e5e4001885d974300b91865c4001ce0013c2d8b5800444000e6001d62c8b18001b8b02bc5995d0009f15a560b42ae000b9000a21525440019c5394c2a8a580030c0013e000fe288a1800380a027c5193d000cb8002889c26e000ad000df800844003dc4b92d000178000989424c4a9250001c8000909023c4891d0003111a4640036c45914260891324409a21c4e90c2908516e424001b6001642088180038c00392001dd000f580087c000143d8f500003800000781dc3c8ed00116800898741cc3a8e50010e800040701be002241b86d0e236400446002121a86980008400034338cc1a0650d63207c18c3e8c5000e90c23007e17c3f8bd000650ba2e40014e0006d000480b22c05a15c2d8ac200558004ec002d4298a5000680a2284002ea00137000e009a2640033c258941384909e2405411e000f30004c08a224002ac2188500027800128400fe001d00f83d80045c003c41d8740f0398006a0380de001520d8358005e8340cc20865000758001c0300be001cf0007805a1602e0ae000f40a829800204001401384c0a0258005b40002e0001208821800034000100f83c0801d800824003fc0d8340701980007c000280b82c060158007cc0040009824050118007901003e0003d0002401a0600e02e0010a028098006300801c1180c090050620204600c418043a801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x1030000100040000000000000000000000000000, 0x2496a9e48000000000000000000000000000000) ∧
    ClosedState 279 (0x1030000100000000000000000000000000000000, 0x249609e48040000000000000000000000000000) :=
⟨(br 145
(br 127
(br 117
(br 174
(pk 7 24 0x19777cc4e59bbb693d1b495b46443a6f86dc495e453124a625d42e65b7c028889bae6245fdfdfee4a6d7ba6bc5a00b6efee66250d74fbef8ef6b2fe05a7a1bed247572ba6a1ae23893985c3a7794c4ad7b2c6b3e65639ff6c12751a9d62728e7d4ac4a528d92c9f6f0d48cdf4f8891774cb1f939af95fa88a4189c7451b7a9cd9cd7b5e7e873bfe9)
(pk 9 31 0x1d613dae52a75d4dee444127d33a7e9ecfbc2b292995c6a12cfcbd6387486676f12c062a08b3dfcd74f31d49955dc996120e148fdd4172b0d4753fc48eee9599dcc0762cd8653d6f3dbd60c1d7f3e816757a23ecdb95d8e59ce2cb01dcd1b4ad89131d58fea3a897749faf53df98ca7f4d67dbae0b2ba566f35ef40b1314a0c7bba091bcebff0a9abcc6f9249f59e7766bebc2bd4aebcdd467a29e6e61eb9275ff8daf8467df62b85f73ae4f1aa36094db123f3994d769f50dad938b5845197d46aeb18b96fee87ebe2fe599c014e488bf52c356f3d6360fc9d8a727137cae1193891cafd94959d67ec709f5e14e487449cbece46cdebff586f9fbe7fe2fd749a7d7dcca6f7de7e9acbe35626f446c8aceda15b1c9e22ad37de7afd057a8d575e6168c12c1df6573894bcd2b4f9cd74d68dbd7a4e97b87b80c7b92dd658eb23a2ce49e1d1efeb7dca43dca4afd71832795d8e8b1d6e4543dbf6acda22e24512c1c5f95e3f22a2c541d764905466240eb67ec25996e26a14b95f3eebf27b688a4b29c44b732eb17a4306b06f5ba5244b4adf646baf6749182ffc95b5d8939895fec54fa4bd543674db27b05bee1db))
(br 99
(br 143
(pk 8 29 0x120746c8aa742f92c50bf2cdf23dad3f8a6726b0993da245a4cf98ca66b399a5f6ce27248bef46b5f5d8225f6e631ca7a3d1b3496aed1f38a17fc5e97da28538a3cdf04aedf7b44ac4713afd2f53aff37cae452fadd8a6981db7cc4a2ec3a5e7db4473bf3eef48d87c9ec531db997fcbf724537db426f63d83b7f744f1d37da2691ea4be764de7caf27e3627eea0483099ab1e0911df72f7fcbf572de1409ddbfdf7049c51b20cd12963a17fd176efec8b96877d63dbff2c37c24ff68b3974c8f8ba14d64f5fa7d5f978f64e1791bff5f12a3)
(br 115
(pk 8 26 0x7506a971fce5e3a2a757eba3bed70805113df63b66f8f73cf720e03b588346232582f1d673df479ac8d7bc24fb88e4eccf12af98d163f0484c68ba9acca25db1ec7b6aaa59bed1cf094d1647dde09099571b1eceac70489d1cf17269be52531fdfa6d5dc8ba7422fce4d2519ebe3cc9a0e5d03a8560c457e824bee36e2156c4a26db8df40bee276be3a32b074ba8c3a29f7d894df33e31114ce36e071efa7633e2c44bbbecfbcadc871fbaf9a84d27)
(br 178
(br 116
(pk 7 22 0x1e7eb888af734fe51eee33b167f5b8d4df415f6658f1cc960389e1657ca594e81cce870a3edcc45a43c29e2b15e84b74939a3dac5f398d51e0b0ac8e03ad1dab34e148a06c4d01cea85f7c2698332adc315eae28f16430bbf)
(pk 9 26 0x96465acbba8e6ba4cdc51c9d7fa5bda12e5612cfe14071fa7937ff33aae27ccf0baa863aa903aa8ee6230a9f3380ebe6795f282d25ada2e9f3599ccf5d3dc295c7e87161cd970ab64645914d4d17fae9ec456d67e7319f669854f99cbe015fe54239343fe159644b2ba99c837d89b1e33a9d7397879e0e7b1be671322c29ac076889b6e3e915aa5dc7abbef7c2b2785867d55b355d5ce239ab40ad92d1e2f634f99daa3f7fb0a28e13ae7945afa2d52228d56c9fc657c59176e2dc28a3ba974ca392d1e7d4df68e66342dbb5851c8125968ea7a4dd49aefb345ac4dd474ec53b48b9d1ef92c51f56133ea2efbc332856e745df79150cb6fbe153c4f2c0afada8bbf776755c7842748bb294d3fce453eeab2cd523beecea184e9ac45d2e46670acb5f773a2cea3e04fa6386a434757a793486177e01d9c832290a6a4f12c4e33db8478298ab6d237c6b8c27dba30763cf7d6e47f3ad97cd25e11dae7b224cab77adaaa397c4e0b4ad8d6dcc2f2df3ddc7))
(pk 9 25 0x1ccfd6e67d76294cfeafc9e9b81d175db68d7f5adc3f1d6299cf3c1c44ef01caef715fcffcfbc8f13c1d7f6e8bb1bd83a2bce146d3e7d138af4f5d99c759ba2e05a36be7eeec6ae5e1eeaefb99d3e6fb681cd7a697d691f0591494bbfb07641df825f7204477503bd605b38b42fd7cb0bc89be15ffccecb279a85eb71d097ecd717afd09a0fe602ffdae8fda038eb6ef596af8136fc47117d97cf8db52d6e8293df7a6e1d4792cd70ce0ffeba4f6d3ddf6c512dcef6266b0ff12bbb9a3b2bdc8abf3d8408bdcc2625bfcd23d6d3f35c1c03bbbb2facff7ad3f93c02add961d26869b79f07edaf72b8967134b3649e45f61fe305ef77db18966f81c46497c751eaecfea1948962292e92257d9adb024df2da04229021d12cdf3f6773bec27c96ff3f39c8a36ba12de66a2d0b2f977c4e122604c2c138fbd35a3))))
(br 159
(br 103
(pk 8 20 0x2dd234c68b91cffdbbec4f292d7da7c8875ffb3c937f80aba628a78dac72c76c0b1f5ca31fe16019afa47f5c977d48df6780bbbf0c4644239d61fc2b73dc25b2e733ca3c59d3f7bf0e881e6c5b03ef734bcc2ca66b8d857beadd0d2b297f9ee0f9ca7c0fba852fa7b8397e536c6b4f6118c67ff81c44c23fae4852287c46d667496ddf73e9f8d6448d6e4cf6e5745bdf3388dc9f925edbfc264f2da94314bcf11585d45a8616cb22cd2f7799fe0be3c496e725fd9705129d426f988b2b11df75f)
(pk 9 32 0x1aef733bd93934ff8f7076283e5315d02031eea718fb20329a7d6cce7316147ec80f4b18df64b88da3a6e3555fccf7c22ae30227577da5a4b80d7bd177e5db58fa69b8925e67b9c92c67b08259c4069ba6c4d74aecc26b22754fb182d3cc7e782bd37bf674fa5f1f99e8b5ea7df67b987b2754ae19cfea73fdcc7464167318134d2b3087e4ebd5e7bee2691c676587f7f232d116ee6d89e68aed7f5d9b996e211f50cf6109027cf7996cba4dd7fd911daa5ddb2fd843a3eab525cb6e24f752fd6caf5dbd5e7bcfec3adf94e196e8b5b32cceb75a52e92e1595df6bf82718d1349cc75ff5fd8aba07439b0ce729bbed4d7f11de6c511309c7a4576a9a2ecbd50ca6fb7ba90c272ae5f23339ade69b09ba58ae716a71431e94d149b2dfabcc2b6758c53d21334c577b82d3e4525))
(br 165
(br 81
(pk 7 18 0x1d4677bca6712dfcc2bb2a274225c67274fdca8627074cc4bb5af799eb64aecec2a6ba25c467333c0e7b05f984a3f8fb706773951e3063ddd3abcce2462afa153ac2b4fd7fa30b5c6c1e105c7b736779a7eaee551c2547cac656b236ace2f3128aa56475b)
(br 90
(pk 7 20 0xcae42c713f5b6aa3e6132c29372709d3cea9333aa4cb1b4ac17b1d2b3ff51eceb3ebd4e2d53b38e7afdd2b46c8f75292df3bab3547561429ec7dbd4fd33aa52613656271837ab3c3a81f2f984e9faf34f82cc24a098d6e4e2ff49e752dfccf39595)
(pk 9 29 0x179b4ae4f12948f6254281cfe95c9ec26d6b19d9ac9c67ec84cabb7089465267ba5b90a567c2a46ffdf467467da23949ad3f975c7b3ea7c4727a366deca8e09b99b412edff755b3ffd61d7963d15bf8c2d59f039be157af05728d96e12cb8828fce47bd3fa7eb2d129f5317f6b68860cd7765db2d3ee251c9f03aece63460bb56c261fa362f7f9a235beadc90e5aebb6d8f49399cec556c26ec89ca3bd91e135b293939fac77a3c14eeedcd1cb4f8e14fd1ea4a6d7f09b39135622111385a7e9f7cc223adae1785fab8ca4f284e4ad6ad5368fb84b55efbccef4fe136d22cf19632679814ca9e232de32e25bcf85eea19faf248b01fcff5e15c91977735ecbb665ba657d00ea4c187e8c99e2b0c2b645e6d75d493a877c38c799c4ed579949ddc0e933ee3fa8d17aad8f67ab3cea92613bbbeeb6726bee17f9af015d937d9d7fc084f44baf781e326bc8efd11830cfab32b3a44a84467faaf781c477df5a8b767cacf57d92e0942b8cf256b658e059edc7ab8452eee6755abb265fb8d752c9fa4707f015fe8c8280f6eea35985ab3063fedf1ccb3a8ac759f2ff247abaeb9ea757d073ca238cfd90fc899fae9faff29a7f156ac5e9f7adcad)))
(br 177
(br 93
(pk 8 24 0x47ebaeefdaf2292e11091ceaec22bafe7e9ae2f5a5ff485e049ca4b8965afb6c6bdfba82f7d63428591b270bca4ceca235a274671c9fa4a7f99ce65432badf415dea144ea7e896e713826544a8a15d8c9b7517c79ed8e67138acac42a3394441692e5a2b3e292fd84034612ed3d87b473645ab84ed18973f467f32fdd4253a4746fc7b6778c2a162ed3f6cea254913b717e529fa6b2df4a369b5b25fe75e6e71384e4a4d1516eea8513ac27985c30098ac76454d33ada7dfe9d409250942c6bdaf3045ce3024bb5a57b1de622671d61ffe248bb1ce2159177e63aee0b3ab9c2f27f5)
(br 75
(pk 8 26 0x32048c2cd7b9223c2b428e077e826a61feea8f05bad848f5ebd8e32630a1dfe512c2715a6c8f1100ac57fcfd097d246451dd7d45f92cc184b15e731353f576933de54ac81059949cfc7fa1a2f281606c49e14788e7e997d536e932c98a6ce53dd68cb0f1c9fa4b183092328640a56bd0e87f13536e9183ce84794eb6320549afd5c452ef7bd43083bed573ebb128f4d9c85604cfd3d5ce9c4b89d75a14cabf4e8afc4b0fe95b4c9faf53aaf44d46416096f84b3167e8bdca062044b7513f51c988f46d75fbd926bfb599d36e973a288ca39ac2b37d16c71142ca643bf1ed9d851f99dd20fee628e4d3293a93244b85f8a813167e916a4cac49395)
(pk 9 25 0xbf493aa2ccec5f9265e67d709e7eaff94676fd0af613fa17bde5095697eca49b3b2a225d4dfb700533a7ebcf05b1c3a0945b550222edcc188bbf05b3a44879f6f7e9b2047f339065fb3f4eae7425c4ad5699d246b67573a6c121127258815b89460dce384128c89d9d570c254bf2f06c9e97eea6f8744e090bc2e05c94ca4bc48b4612227f9e096a9ec4a0b08ab88340b3a6279cdf8f0bc03ca930eb54a4ea409be6adf9debde49a7840ebc962044b8f639a7ea1efa5853ed9195cced5bf2df18e65ab1c676cb9382794d1667d780a69b2b90c37fae631562af4cec734ca5c2c1349d7a123a44b6e276bb1c4e82c17393f3acb75b3ad7ac70f6c77275ca33b08e44a8dcea38ea79f492c9fcbfb733b46d76751e902c534ce6856b99c5f91398d37b0591b3a40a4f294de62645b5cf67546d8b3662994b43da325984ae876e696bb9c9b63273388bce7e872d3452daaca5f9f89c0283be45928241693c484b30b1c26306274eb498569b4fd7482dce7b12c7a28e75b4da7ea327e466b1794d8a732b9a6c72197f8ca65fb596894ea3946090fe409d673a8e00a4d3167e9af2f46ca97ffe12f5a989b240a4e102e73b2b)))
(br 183
(br 81
(pk 8 29 0x49db9ce31aca61d6d15675f6358052fe9e03dba7d8ae4b75a7bbf0ad4df4979ec54f874cf73ae3cf12dce4f4ac4e57729b3da7ea361333ccf9629f996f8e65928ce2532eb54cf69f6dc61d10f824ced79502b25274dc26d5096e0531ab84aa3a3e9b308976e159597f8abd3ef48af5b25dbd88b3a82bec8163b55ae5f99e8b6ad25b4757f55c67c7ce72b938e516d728ebd865b2c7659d53c3ee59176e757ced1b63059c9a57b944092ed89ee98f)
(pk 9 26 0x1a634fa71902e72b546552d36d2c26610606fd76d7b615d3ef32233e347d367573a489cbc5b8d30b4fd2b894817ff47090d309958112f2bb684cd33d76c818da7eafd8df51e1ee5e092a5874ea72d7bef1825b7b65fbec120b150ef89cfa7febad11e54b12d6ba9e7ddb1cbf1d2bc2d17a9db89ce9d7a49ce259036c5b1916edca3bee2589d940285ed2238496e2fd2efe0b87536132fc3bee74fd465d22f69668906674913827fc1a716573adf95e27465ce937098cb7097b0476ba7e7e9ee0b39fa5361a6f7610d63b8c98ee46be3cb31ed0bffc88650efad6389c5412e8e6fbe9f8c28532baa567dd6ecf19fd2d5128cf5265c732fcec67be9d2135b204ce4ed1746c4a9b2583f2f5c2ff3ea36bf05aef9385ade83fc73f41fba71a4985ae18815b96e9b7d9f496675da48a47394f6bfaecce750145a474640ff975c120ec5))
(br 93
(br 189
(pk 9 30 0x3bb9c8fcd31ec2eea6cba3e6fe323ec6f718fa6fce95a67237965b385e6218ed840919f2d1a4db87f70bd635ee912db48b1b7d1696cdb65cf8260ff1e597beb309ca499d6f8908fed169fc893dcf6da779a292ff11a2edd3f1e3486709ff6d3bcc4899fe5525cd10aca964d29138cb469f3bd26ff3499de668db96ef702f26ecc4cd868b696b4b3fb6e7ba4a7cc4fdaed7a674db5813f496ee92b8df67b09894c2a757abb499fa3dc5fdb35bef97d469633082e9b2dfa8af3f4135af5bfd1e7d1b6dddb12f365eb8f71c2c2bb49c9153d89552cd12983bb62b89d8947fecca7a338aef7030c30ae29b4fd006f73d8583db6533fa261fa914d2569ae6884d24febd630c5ca6fb16b38f5c8165ab672bb138967c853451b63f57a8fb2e674f9c47abb29825ac6891bd705afd5f81789074f45735b93ed7fea5c2b7181d8482d76533589c744ff9b3fee16bc0ba96c715e1fbae3d7abf5b0af95191319dc96fd518c2f5764831831c2e74fd291505af4e30cf5f32f)
(pk 8 28 0x26cb7991abff9028b5e1498f09fffbccef6333919ff6cbef2a4ba6c1e1ffca1b241b9cce5bc9b09f70ccb3f5ea35dd45a85657a7ebd48d2b0e9e8e8f9460ce4b4385843fb1b9d0c81486f0bb2930b1ceae0614ca72f7a9a7ee0ff3a53bedecc6cabf234087a2071e2457e932a296e5edf9029b74b59ce753dc9427ea6cf7235ace9ec243ad699cf6c23197f499d7231849d37f0c1784b12bf6bb19ca0c613dcf6c6d111fda9))
(pk 9 26 0xc23b15caf291ed9c9265ab87a4941a6d8929b2c708ec2557989677b978aed64f17e758eb6b32e153e41a2c3a0ed9cfb925ebf9af6c4b72338c70327a157f07dc96a48e7b6bb43298e1492d7ba3c4b35db8f74537c924f4fb484f0ff6e5365a6d3f51e7b37d8934ed27c57b70e6dcd784b2ec483bd702e744bcce8d1b7bf1c8d76ec499c258b13abc17dc3248f451c825a43a7aafe0bafed8553f5beffc623f7e738c189fd913bfcb6c4b894c6f639269e7e7560d7eb5e8f84d7b99edcc7ea9be91ca14164f099a41f0e96e0fd63f4a62be596cf472b4b7f6671c83e41ad947d960b877696cb69e536d5b2fb7b5d8d2b6d7920ec25369fa0e0e8e565b09dddd9b7292dd9c67ff1154712cd24144cfa7647457926ac3b8c6b1349c38bb3894144b3585c679b0a69e1d13bcf4933b9152da6d98c2593fa827c49eb6e4158d5ce23a2bf5b2f04cbbcb05cd6533912daa527d0e89d05312c61238119efcbc7f66c2ff55b3dfda3))))))))
(br 143
(br 122
(pk 8 25 0xbef2bf47eba6c66b779922a35dcb396f7f3c84826b46716c9ba791d32bd6bad7ff2eb354ba4926a5fa48758a86f5478241cc4030e728587e9e33cf85675fc227c8e62d21ae47794ad1ee5ea4f1994cd2bb5b8bd1f04b591e11d9ae42d62b93388b98d50d1f04925a4d7f84cdba959feb15d85e3a79f54ffd924f55a72bf8cdf63526e8fbaff2ef9e6697edcbabf8fc8f5f2057e343a5fab994b77fc7f915cce5ff95bb10c59d1b7d8cd7dd5150d0e95c3ff2f5f84715fbe14f102fb26ff09f0ab857457d128b7d49e1d5ba904a922f0aebe474dc7e12e7117f51f9159e40afcef17d1f7f03bf645725ba4b8bf35f0b58239aa3da5187ebf16e8f46d73945f299afa33a9117be17fa8cfd59fff09a42f23ae9ea0e791d7b)
(br 157
(pk 9 34 0x1d73453bdb466f5807bf66b933c44fa9b4353a092c8b3f099ace398ce3614f5d52cae4e2a3ef27027c98c754d09fedef8959bea0e8ff5e0fc2e8d979e5f0de8352d1f9e4e6cb9a5fa60def95cef4311c69b896dcf5c51d1f1828e5e07f39a7d4dcae1d4362894457a736be3c3f690b2bf14c3a55db8bc45cdc66947b15af2bcb57a57ba3e147e3155d46444fa23af50c0ffe037eff7e2377ed5a3edc6aa6657d1cfec66865df50d5deff11f18e6bafff7d377c22525867f519ef857e8715236337d9bed704a3c4f2745c65ffbe30639c64345f0bdf53b8dc425637c3ab29318d1b7865ba3d75191d34812658f259e5f0ff9f0adc88ce0ebd3348ef62d11c3a5738165b69a41262ffae896b71aa3e26022668abfa3f1bd4e6ff66bc98ca8d5ef895372b9a45e2384fcc2f16ee6097a9f574fb344af25a4d1e86437794d79f842d534d37dc57c89c4366fb5d747a86f87343d238c267c2474dd8a259f)
(br 117
(pk 9 29 0x68fa89d25f6a6cd350d4cc4761b792bb566f889ccde7d07a6b7fc65fd2444b4d68d8249ebe2fed098ce73b27bd6cb5fffc1831242d4e8b23a8bb358e579d6fb290195f5c0b6f2789ed7f5724929c83113996b5ecb5fd7d1b04838e5749ecb05997ae3f31f900c9d8a70253798ccbec462dd6b9aeec7d96cb4444e657b566fa1e35fcfa9b97cb58a136d4912cf8be25bcd95b4fb7999ace19938a3af8ced15e9f7722d1a8b622d1d3299cc563fe6dc63916affaa7c33afbc8cc3a271fb5ec635bf994de1d9c45537328d458de4b391be66ddfa874cd03196edfe9ca2cbe921d2bca64c4a3fdbb0d53a9ba52c090258c52cf33cf29ea4b1fa4ca3a94bd78fbd7b68971df1ff769e077ccec7e6f829e65c396fe12809f3f29ebf73e34466d780c8abfe3ba8c39da621d0cc244a2af2a6876d5873944c1fb9bf916a40733b99f6de5dcac5db14f12cfff31b4cca652bd53ab644b0ed169b4933afe1d3ff1518c7187984af4cc16f3c3a72c667baf57b)
(br 109
(pk 5 10 0x33623783b5e5f04b476e1fcf8bc54cb7e6b)
(br 103
(pk 7 30 0x10cf3c571cdeaec26f54dd0292da125a534faec1720c669b668c59abbc5738c4fc444ff67ab885ece65c6866f9af690fcde62ff339a4957e351cafdd17c8e669757ce29337c6a22625789c8a9b95fcc62a04fb7f)
(br 99
(pk 8 33 0x7a97cf539a6e3319f284ce4a65acd5b9a58adabb7f9aabf65bb4392c168513a16c2fa89cbb5212e6e658b90642a2457e31f776da6f94874892efa5dc0866344086b44b24913af435f742e691765b72f53c8b5b89d1789cfcc6ae694623297be86b739338fc459a87313508cbc942512df7535f65a134937cb267348fc4ebd430e8d4436733e2c99ccabb4fa4e68957ee88cbe4711743d50ec925e57914be0fa1c9395769b98bfc0e6b6688e57f3)
(pk 9 36 0x2cfde31e9697ad904a6c3a3529b6a4b140e758cd769f339edea812f8ae8c464e9b87aa325d53df12b49ad7f38a18264b7986732b9355fee3534927a5b81812ae3843d5a5bb3d372f12d764f6d7f9ea7a96a713472d314bf7b07af02aec967aa2d7ea612e325fbbcf5828a5e3c0d7d5d329a9d3bc1df181415f61fd2b5e915d6ffca5f97795ea81024cafada82d8e408757a579be45d59a4655ba4f55488af54f18b956f9a1a6b7cab2534cb7692c73e875ce67b350e092c9f88123c12b7ca4f9b9e79973588b26257a14d25fa957464319d1f957c0d1f525f7958d761d7394c9dfa9d6ff0fe578898a6e5766917cc5fbd729649c436badcaf29459697cae87467547e453162a6e5dbd4cecd4088a7cd47ab2a3c09d79bebf06874fcb2cd2bcd28c812b8898bcc96e80917a4b681ca4d7ca9b6ad9a65f353ae8ec5571c8987ffe6bc5846f5769f3d918135abe47)))))))
(br 119
(br 159
(pk 9 35 0xfb0a81217152d4a6ec93965eafbc6cb5831f9b52d764df2cbed4996e4eb2b9cd7bce292196ae4082edae36a8abd59d129c4458a5333fbe5feed7a168078c2d0ef54f99ca62c89c7a6ee7f494d6fb7b9966bfc2d57a8cee57c5a5d9eff08984a4b3e17d9ca48387a12ff9afcc571bf5da407098573df5f2c5b1ebd04da466d504dcbd483799c44b0951ba8cbff1ca320ab407bf47c0b0d6b825feb65a4bf3ffdf571c965d435dfa9006e5f7ea0b55f5ca53e457d876f5349adee3a92b08136302e1f19afe9f46cdf652cd223aec55faf5afe922967271291121307d76bd3d2efec69d78761cebe59977db99964e13dfc5a7233b3997c1737c8ad70d63a296a44e1dfc0a396887a1b3e22960fd6ebf2d971e90665cf9a4b2e935cd2e41efc2d1d9b2fb1a6df0250a6945dc4fb32f12d7a36419d4df73313fe2fe7a384d2d107b96525adf8c7c26f2d7d889eb54af246f7a9c9471351b62a1d0a030fc69ea4e257c2e925db)
(br 155
(br 117
(pk 8 29 0x8ceac293637acde7d7dc733f315d601919f5f72bdc28b11917651b7f87e61bf096df32c2e0d6389d16c6ff5f954d8467244df764c20b8247e736b8ac7798c8b598cc26f6ab288a12a2514f9beb47a714920cc6ddc516b0121719ed249aa35ddc6b85c6c977eecd7134d90524ebb096dd41fdc88a51bd32e296c66bf951ae6f514d84db7df1459c5fad5b2ff8ce519768b5b2c73fa333aafebd5364c6e5efa7cd69b496d33b15cc5b37f309d58a133922379cffcf7d97d90b)
(pk 9 32 0x23d3e559bef7cb75c1f32c97db69eebb7dcfebb267199a4384eb0a157d71985b540b252d8d15ef44b33b7a6de608f3fd7577205c8f72d6bf80a59b6da496d5cca4ed6a089b627516c08aeddcceea96dcafe3ddb4440cd1ccae2f30b0cb5ff5d16927512cdf6c04e32f32f6a6c67ff348ebe783d1d7751ef33afe72fb6d227e5f9bc56adf04da7560f70b38b789dab674a44b79a6c8c9fbe85200537cff3a9f05d6889d5e625b561fd00a1da49d58af5db17a0b9454b6fa92ef3d3770833256b7331994bc7b9141adebd6ad0e014177f8bca6d995ad36f3cd18cf31297acb38a297bb3ae6b89b56cd37c5608e31387f3197b35e6d599cd625a6ce7d46f89409099999d360b9c8aece914175eafe716512c2669199cdb4975104b223aad8e894552cfe8cc4b6686af42b6f4d9ca30e6cbb7b502465816eae6ff0d06c9397ad9b269b69f1a58a1a1fcd319aaee53e7fc9344ca12335b463b244671e15ccd0d5f88ae79794fa52b65e669a45ed63ac527109b5ceadf5161))
(br 175
(pk 9 27 0xb45a0385f4e92b53a51c73673bd1eb4e3aec6259a4fc5be791e5ae762dd58b7a38a9ad6fc20aca4d17bb2ad6fdf72f89cfcbfbf57ae8e8c97e92577dcef3444b5eba39031e090375e9d2fda42b5bf0e6fcc0afd6b574773152292e1640faf9a0b22ba95abe3a26916d6b9b56255fe291f1b016596d458264a226ec345f07d736bdb559a46658cb7b956576d155f236a8e6d22588b1db1d5248d8c562c84d9cb6d72c8a9983aabe5b557e136299c0e692c934764265f669cdaa2b9febc784bb5396f2db37a4f59ebd717ccbae117d5eb5623396f32cafbb1ab177e3e93948be4ace7ac26a3b61fafc4a5ad545debf7c2fa3611bdaebf3e8a9feb2c4e497a09a328a4daa257bee929393b2932730f9e6549ab9ae6545fade789cfaea2fdf7b673068f4ccb7b4a6e935d9c7d150924e9d2dc91efb2ebba8e5bf18935b6aa2f94a58e273792fe1)
(br 166
(pk 0 0 0x0)
(br 187
(br 165
(pk 8 24 0x8bbda28c1a2cd66f7c25a9f3b22bb2b598ac22ba927e151ee56c72da6737fa8d62fed6e4def85eb250e6d2523cb4524af857aeac74595b9964651d3c531cb2fa39dc0a0e8b993b20e86c7371315de28eaf0e7973a8f02ce7050cae050adaf8569f7b20ff286a6ce257225b676654ac8ac545d0a655733a6c2b8b03a79459f85d94599da8816736f15e1c959ccce4a6b5110e9fabdcec8ea5e7bf3)
(br 117
(pk 7 29 0x1943b129fd3ded99c832984c344a9f3aa88f43ea6d46481caf2fde799c3585aa32c93ac986157fb1d62cb66771185492b1d72a2c4d4f9f90553bb42fffe81b696e312719ee399855cb47a9b33b6b58cbc667da80782bb20bafe39b599c4d4fb15c9963bbe332ed9ced70a7c4e3f6d50528ebf1eb680537ce4cc1d8bf270345cfa269c49d9ad197be57e9)
(pk 9 28 0x7b9976ccebf79895b5b536e3187cf358b213b7e3855cc66b4d95c9ce461288399d01b681ac272558f73a2a74269f82910167a72d23333a5f6cca4e1ecbfecce1cc0c4e8c1aa5b6a691995d6f18fb51cea7085e5fe3f3cc6d67e3a902b7ea27efc4a722bb9af52b8f03be114815b0ef9843f7bbcdccce3061103c7bd62d5f40703e456288b7f5d99c7ba884af0a6cd6e645faad17fb6c61c24383bbfdb5d98aa2671441c577d7379bd5be1a7188f482f0d31a2c2a3faf29ec1737ca5f66732e34385e1d48a1587d4677d20a5a8e63cd6f3c2fe979994fb82d0e8a63f357cd1fe96e59fd5d9963abac75074917db1bf0e65f56d407334f866571a329c2875f94aa59fd2d09aee3c072bed0bfcc32deec6273ad5c758d920ce61a784a69f511ccd2385177a8cd8decc6d61eb075a3acf44e178d799ec3a8ceded35929056338b153e8f1e9cc5e6b72359bef515d44fa733d5c89f5472399a5d5258d3e39e589c37345704ce5b40e3345f29aef427676f)))
(br 99
(pk 6 27 0x2ecf622259fd6d493adb5d3349650e9f2987bb6be072ed44b7171ee692947bcc4b0d052dfe81d74ca68f895f6f443de74ae8111fb640b6e304c56da9b5c81622709ac1367)
(pk 9 32 0x194d2bd79896725a26bfbb1384ce57a71496750e2514f1bcfecc5676317edf4c530e6827b5510a967dcb32efdaa8b13a490625af460547a395a888055fc7f47b47f14836d5d9b444cc755a27024fbab16a04dbb5256bf696e43dd14c2b25d9ecc23de55834938b69d5056345896d5f84f859d87bcacf67269497ac4b186fc5bb55c23de965f91583186367d9a4e252c682b6aa595ebd46c4e231fe8f6c5fb1b54f0bdf12d366b33a7d27f0f48f844c5d96ac190285535b59d077d09774747d25d2f76d4e4ced0512deb13db8c85a0911112cb1983e7b46d196311caf58976cd669ba43ee068bdfac19f4f0bedefa6c4b33b55266bf854704cfa04e37f0b6825d20e1298a22baa4cac7091b7d358896bcdd2c65e1127ba2b681cf68b5e9f5258d195fe3c112d12cfa5347dfa3269bcf7c2e93c25b959afda674f9a5c91396cc2ea071cb581811ed16d9e147dfa4be117a7cce273a9a78cf3e6c127e1eb2d798995a98b24708c21241aa587f33468053144aa967b225e6bf6fe3a32b425c4e2218714b2756d13b35712e0d6a95e73f097f676a966d62d0ef37d0fbb3483c595ae10388964fa27e8e3f5f)))))))
(br 115
(br 155
(br 122
(pk 6 13 0xb475db136bae98f9e0efec3af25d6b0a9ef246fad88eddf6f28634b74f1186b353e75496b994897ff093c6b965b88ef7a9)
(br 117
(pk 8 27 0x7fa7dc9afd256cdef202e7d950fec563afd95e50dd6f7c682c03795368cbdf63bcd0c1adfaacd33c275dc5b4935dd68b1abb3ab29bde59a52018d9153f16c6bdf4f31678769206d7bdd1d7ebdf3c25dcde33c542d76227527a1948564c23161051a3f896fc751fe685412a1c51225d9e2acd959f7e7ee1187b8ccf1f948d59a51b61312def8f7bb35ef7eea4cce0d7bec54d946488c8bcc316bed8c714cf1fa6cf5a567a0d9331bdf3591a6c269327d3a22e43cc7f1acd49f971)
(pk 9 29 0x341384b5e37d021a8965ddd6f0ff4b0fdef6cc6bb25c77b5a4cb76e5d355bf34cd5ff9e33c2b9b94630d1bdbf6cb7d580cfbc297734bb95260eb5ad3371413b59dec7150e8ef7244678469d629028da6c54fbcd2f2dc4b37ccef3c1239d711132eb354410a8cebd8e418241735f8aba6f8d1adb20465a0436489279a2bf73bc998ab2240d1fde48927b2e373ebcd7a0d76d8ef2069d0f740898bcfc658d272de684f762debd7e8d82466f3c5e6f99e68aec276e934dbccce22c4b6316989c6a1d3a8898ee86f169ae337d36fb0e98fde1a90a557e25b2d812e8d6f78f73113024c44e5e7dc4ad9ed33bc3a2f47c0c28bac990a00acec93cbe682b7bc75b4dfa2310f98fec6a1fc699388bef17874ce9b358b73acb775c6fb65817da650332db47635ad0e9604f73aedeb96cc4066749a3e5aba25899f9280d091537ceb31ebd3e92493536db874daa44b17db0248a3)))
(br 159
(br 122
(pk 7 24 0x2192b345f22959a2e96b889fb1e975cbdf4347c5f0d77a7dac5f8f08a788f5f071c9f6efb620d1eea231cbaa9118e7cbd6d77bea6adb12dceabb0991905b6fb47d253f963118a15f62a22b4639af7)
(br 117
(pk 7 22 0x2d42759464f08561f81b6a63d7fb98a32bf2fc2606bb797da2ef732d496d7709b8e19dadb527b1ca64c3bd7fdf0f7cb750fbafbdc1c0e8bdff73f1533d8eef134ea93860df324c964fecb2794be76f32c86b2778c8d4368b88b2c9e0335e476cf352cb646a39aabe63f33cadb11a3389abbcd14fdf13d96fb1998aec1cf2f771)
(pk 9 33 0x8ce4b234cf739476b876358e94bdf430ce4b0dadc9fcd3df4097c4e1e912d9bb1a6ea3371afd9705918430d9f0ee3110ec8dae2708b89f87e865ad7409f6a45a227a6339924f896d7ba8d327f56ec1e8df5db0df2590f556e751308d8d02132ee0a9f5b8a7344f9663b3a3cf716f8cced79ca1de433f3754b2025dee25b877708c6efbf16d9b3e336b8761333fdc0b636b8ccbff3c3af7c064f43049e98c87f7273cadc262766c996c8f48a50a1d49749acef47a180c9ecb7be7bb5c6989c226cb121dd1382ef580686cb1c22aa6b396e3a437a26bfdf4bdf37a4e33544cbe755310275659a2e74947deb070b6dd16688f5173aa181defa4cef7add2d7310199c3f0fedd1721c594bdf0d76e01ac8d006b7fbc74e9bde2de3ef59be1d3444d4adb56bd9d97ff61a76efb315d6b9a23db60de699396a6fbecb7ba77ada7f2e5b2df5dd7191663d78f3d626358df462234ed89a070fef7a3c264b0c40d3e6b99e19fd7fa75117d9ac0e5f7b929758c927a227b9d42607f3)))
(br 179
(br 122
(pk 8 24 0x2eeac8bacb39d433defe4048d6b164c5267b92a18d34f1d6a4317b33ad9d52b47b5c9e5fb70863af8281cbe22ecf4acc4d32d43658afd11c47fca7917df8631e479a775979a1eceb388560b2f94afdcfaf279133b6eeeb179f406714981c75fe8846fc36495c7b5f9409f20ff7bc759345b3dcce9f3904d9dc14d69599e2f0191e685f111fc138f29d66b5cbcbe07f446988bac69b1c3623433903ada5626905cdd6a111d17c448d6f9c699d4ce923aad31110d29432f886d6d7bee9f8cdf3ce77b97ccf2c9051a12b589f1739d0d759c2246cd1184989952bf3c5f5d6b18f4adc295)
(br 112
(pk 8 22 0x26db19b6c53624147455ebd2b08eb855be116b0839f5296a69a2229fd7e0597bb8cb78d6e14b27f4de2698d4cd663cd2ded4c6eb6281d37b4629df6b889be7f44bcb1b5a62f0a6d2e9f1a31645818562d7512eeb2ccb5267461d78c7546639fd963df1e1a5dadaebe08e501c965f2c8988bcb5d35353e7579e39d7ccf66c9be55816ce1b0cde2fd2c84afceb79ee934cce9bda511d275ed28a6c15dae93f13b10c40c5ecb33917d28f08939d78c5f056c4decbb559b1735dadee07eb9d88c5a2c537c26c6cbabe0ee6c26d3469c99b72cbb1f5d307cc533cd34156cb365260f8f782e1843675f49bcf629a7ae6dc647a88ce5e45a321db7b)
(br 157
(pk 8 29 0x67c163e459db6e512cb2e70ffc86c96c758a3114b9d267e541d157d0899e4e416f7746c47edc9736b5ea74ce129f06a3cbc33edeb531cce1db6b5c7456c660fa9d46d25cb2652a270ea7d8b2b04fb6e87e8f115a06b3c23af5dd51af7b8bd0fcc68b59050fd6c1f73fde9f53a111d46cb24787ec7545b3f86652a53bad41f9133a4cab29aea3fdf23d96561f81fcfd6d25cb2a744ec57bd1b11090bdf718e73fcd)
(pk 9 23 0x7de3df7b639fcb53a60d44813e57645a32ad3e34c7b626f434145f71689162b8a6bc62f61a6f3ac3658b2b3df39da27b0a635d66f3f119658d7e29b12709e62b85a26b2211ed179ade6c54d905622d3474b1cee7f1adaf2f8bcb649e6ce3dc32491aecd63b1a33e11432fdbf1ea8c493944cda6bf55d40f9772b559717b5d3e4175f947bb3d74d10ece5a5b55ae137b035b57e2f7784e18c412bb4f84dcec3a18bdb79056a838f64b2141770a4f829f98f5e52232b94429f92c1fc9a07f31b3cc4debf3de0a2a4e6bc4bd507f87ef397e1a7246d52f318360a0fa36759f47488f6292ae7c50f607912e5231a0c8c74558adfb630d9d794833cf299b3562c23e52ba46c60fa370522c5b60a47f459fa86ccf629451bd71d6be5d0dd6a26eecac3af54de5a22d6ad7628ab7c0e59cd))))
(br 172
(pk 9 24 0xf796a696ebc44e5761b2c57e88f45d9cbe12c956d5d7a96d35e0ee70eb155d11d59bccf3973b69388c459a0923eda384b469490a0e2ef2ceb7bfb197af08fd97ed57382ccc83611af72617dc33ed966f86d1a9fcf45de3d1cb1cb559641895ec46e72240ebce76bdd23a2d2f8c6bc0dd7fc38cc69e6bd18372c4f8e2ff2c387ecfb86c705d4365f3facb9699621481a1b37a1ca1bbfc668894a1be7335d32899057da182c8d4e97cfe8f426559a241913ec339ff6996c2345f64093db426e4cb6d0701bafbde0fecbb0265838880e8543e389d48f634d1dd9f8d2ecd94fea6c8d3774efb1fa86c7af2ac38177b2c0fb40fd32db5063de5cda263d93854f5f665b6dd83f9efa0daa1e95663e587b970f56bec6984b847a3af13f39b48307333ed0adb8a50d89ceb5c2f5b15af22f7)
(pk 8 36 0x6bc597c4e2f79968749e9a2511fb5c2693a6cf612e709902bf6681d8a223d99bdf3a413ed672504b554e805099125a8fa15e6b84f875fae8f46c1f0fe6c17288365ec672acd7ac5b8a224597a7f5f02cb2bf13dd9962f85b0bdc7c3b54c9e36f9437999ee99a06ddca38b387f4e812de1fb3c13f84e72719d5a99a1999fe1f306927f0eac1a67250372b2e2c12b38cec21a33c79a2dabe17977754a335c0ff5d9c5e56a8b9b74906d7bed74544ee4129ae67531ef4feb843f4484a75ae1414f4cbfb034f4ccf844af609fa7c8d14084bdf73e3)))))
(br 155
(br 133
(br 122
(pk 8 22 0x3edeb659ad0ad69414830d75e8de4fa1d6b8cd360947924730a520d5734b987e5e1d6fe0eedb5c1235ff288bb46694347a3e0b2bb345af704b123d7fb67547b4854bccb761d19a6de42e1cb63f50b6dcc2aa20ad94f76204d89cdab47b54b5069b6c46a6b6750d1ff70d7d6329feb8247f14597b2152bd963af2a2e4547874ae3dfc82466cf076764e51f04869a6db5c3a92152217ba854d45fcac332d45eb35a3ca7df)
(br 112
(pk 7 26 0x4662db26e54a121e321b3406f7152bbcb28566b3f18dfa6b8a824ce6f5782b3326d4ebd7e9fd7f82e8fb5a99ecaf246f59a43a9f0fdd6d7199e14d8246826d71fdcb1986a2c2b3582de4ce1d04c287e31b70e790d2599a6915399ad36350e8f7f23328dfccd2901b6affb5)
(pk 9 39 0x652d393f169abfca406cd3e8df7b98efdb5af4db6a511eecb6565b12eef5c23d7f8e8e539db54ab0d903f7652e6be9d29289a401a8e6622f915d96fcd78acdacf62391f652541adebf99e961975e159065269626befccf54b4f87525febfc97188e66aca99afefa3dc66bfb5671293bdad4eb6ba6e1735e658e101876e6523acdfa5cff6bfb21a58e6857331dfaf30626e851478b6a9a58e658acd7b962f582e261cd5c66d7afed7296f84efb1abb9350f7634f9f48a1da14eb96198c66123129349cdeb494305cdf4f8dffe35da8bfe58e6667f53e46d720c3a2f7fbf77293184826d2ecb6a6ace764553aa6825af4335fb43657665f64c68ca4833ad9a3dda5881a381e728769fd66954584c3a75afe5fdbe19b5ebf9be75c52dae7bfd94fa4a6e090b82a39b9db569bb134875ae8b3ad9412cf3ec5baf6747a55a484c3ad75fcbfe6906ec8bd3ee43304ba85baed7afeff0eb350cfeaedb50dee5a46f1331b1351ce5ab2812f737b5483f27e39bcb299e2b5090d920d0553a0f9bcef62bd61fb490e567d1c8e8f7d54971cdbe5125db)))
(br 125
(pk 6 23 0x7ffc2ba5b257333c39e51304d1874a4b7d93f0ac65f854e5b0b8d5e6117286f92ec39f09957e7e1af36f094b6e50ef85e6cbaa7c2d67c33651)
(br 109
(pk 8 22 0xd4f4099e8948b67b16683e6befe9b2533caed5458248a7d355f704a2c7d779146a4c3d670266c27bf9989cf44a932ee27516cacd2284efa33ee0504a6c2c1ac233d9a7e1faf474c515d83e8b97f6b0cd360b50bba727a638b2a0a99b78e49339c6e7f08ca1fb8fc2f3f1969c9a3a32bb4dc569b02fccf85bca3b6a6d7dd376aa6c8d76f3622f0e8f0beebf848e6267c2ae63251cd84f7ff)
(br 117
(br 103
(pk 8 29 0x1ff2595188f2c06866b4f869cdef8d78c1a15bfc66bfa49ad5ca74ef7b976fb89ca4df1286b1a884ec6a39167ac563b1224830d293bcd15fc6a0fa4a7d0ce631c66b7020cff77693e6391eec58d0cfea2cc67eca7db5bfd5a98ca2ffb6457098ec57145aca50d84654dc2b6399d8a2ef45a034f95ce65dc6a2eef76d4311b583b3dc937e9fc6f7cda3446c228f64de5db10b3fcc6e401545172fe1651c836d5eba80b272898445527b84561759246bcd7a5eb118ed0688bcceb224e44ad63dc2662335eb1bedb59ee877bdd76752339a4b69123d7f9963dc3d15df97ecf1eec70b0f5140330fd3d5db8c14cb1d94736b19fd0f8351795d9035eebf05de9f6bf134dd0c1a7dc2d848b252186894cb8b764fc66b6e31eb9056fb6d31d18fd4db)
(br 95
(pk 8 28 0x67199f7cb16a4a784b68a51358894b560ad5cfa31869234399134f2834667dece51933d66591cd1d7370962cbbfe119ff6d88cec6df97e6379b6e5dfc6b288ce6c4622f2d8898678e0258a9c23ca51d6ca6ec734cd6869275bd1aa9351c7e68e228b4332ff99cd65215b1dc8c79692b84ea3284a065fc9a6ed528a2996f43022b3476997e09b2116695c4a50fddaa68e5dca2937b977c6c8a3893255b28bdc2d6fd167d4dc9e57668359bab1a622bdf28d6347bfb561ae65fcf7b843591a6ce4e77f09912db293d37bd1fc93eca18a2128df30b)
(pk 8 32 0x1fdf9c5247a5dd7eb15fe860316a84bbdf63a5616cb0cb7e71bf94733d3c2bf2ab9aa4a520fe1ced8b63fb4c033f02ffdfa235bf08894e5fe62ca6795e4e83defdff6c9e715b2a7413965763b34681a4f765aa93bf63bdf0869f7ec57beeca4bcf95a2e1fabdf6526b2ba0c5b3aa1df948966e07fcd3ddf72b94dd80b4ae4b38b6cd764cf7e49cb7dca4ae9b7d00cbf7515e9b252ee714922a6e45d5d26c72ed4bee159f5d62b9feeaa70130b2ff7e1a5bff4ddaa22929f87e7115877b1cce7eff312bb9328fcd69b6394bac755fbe9971472a78b79809ddf0b425daa57bdf45cbfca7beae6575927ec09ab928fa1fbadd47fcac864acb6dbc4f06be9af62e54322e508d13a033ea8e05ff8a3e6834c18c54e3dde7ba8568bbd)))
(pk 7 17 0xb72dceae4b52462436db70aad7ac1f0e9cfaf1f7cf8b6c5b9a895e6b5e5ac2cae72beb8cb7f7a5b652de6938aed5138d5e67851eca22de309b6d84bffa3b0abb69ad174ad9a27b2dfa1b547ac57db9c4f2667)))))
(br 159
(br 133
(pk 8 29 0x33585aac710ec7bf2cbaa2df60347db54930db2da311ff8458ad969658309376f1350ce5aa95afed7db7ade7a6dd42856e6964d272d7a329a91859ace238f23fc8a49427f2db545deb73b7afe015af7905a368f3133e32d869bc86b2f2ff21dd18e37d14b3475c68f2da345c396d4833448d48a4e16f165a62514aed846f7d0991f25d9795735e339bd1b4acf3eed7f05ca7753ec6a969b04895ac527919f2d4d059ad1b4f9473e97e3b6135ef7d5d0c7596a1c915dbc1fdb2fd85d44a1f9ac3b65cd25a92cb7f9ccfa8d94cce75c635f1b2d34bfca65fb3a6c69133ad3e9225bf846ff33c93a94c5772b68b3790c9714a87572cb46d1e4b)
(br 75
(pk 6 24 0x2fc61e92ff195aaa59d44fd916efedc2ac2158c97d1e7e3a9875cc72630e68555c8a6f01ae86adf64a4b20efbf77534d17daa58257f0994c7e6b49ae98434aecdd506cacb7f7)
(br 67
(pk 8 28 0x144b9bc3641746d1ec57484a590d16a86dab1c0b3ee359ac729aed7a6139bf2ed887b93e58178a5366e319c42ca61330a6ebd4f0033beff1c58d6a71ee05b5a6e8b58362ab8726219b6b7f6599caf8d52d60d8a71463589e2735917198537492307c7ebf560cceca73dcaea97e493277e579ee570ec7e9bbdf3897ff758333b2d87cc71635b954b119ce2836197ca88d938a9657bcbfc35eb14eb750c71894aec5233dd480bd754b45b1d7a7594cc4cf3df43da89a13895acbf5931e6e43c502dc4a457912866277b14a79a53fac6b8becf264562a4a6e22a338f991743639de6b38aed7e43fbb29633097df19d487bc5f2c13fdc9d34cc675cd278252ce305917465735dee38f9866d6346bbd6f12fe1)
(br 125
(pk 5 21 0x1a646c9dfe67e323797be9b9d4e9cb49099c81edca74db14eb47be1)
(br 195
(pk 5 16 0x15e8b3dd76fb0e2d5bff25fdd53e6b3ac0e7fc92f91bcc1257)
(br 117
(pk 9 28 0x2e18092a1d677beea39064abfe301a63ae4e6b0397dee22fbe155715c9a612da3629c41a621d87f5ead95dafecb39278a919c40ec51359d9d1d7648bf92ba8d7373a39efe40594365f5d6395ef7d731f6af2318b1eed31d6d626a6eb06bdef7d8b0971eea7119c62e597ddae732d3adef80dacc4737a34d6c9473adf71139ba5ae4e397f95e13639cd96f7cc5a38c3eb03a7c9f86b65fd057f8784756f5c718b1c55a8cc12ae964e51692e5a3a473e058959cfb9502ce3e42275daccb924927e18164edab1cc3f4a84fd92da78357e917c964273c8d49499acb2ec89b0970140bf7c1ac718bded6cd45d5c86478a3ee334defe613acad51b09b157a0745c8dd4530759d97669fd496588aecd70d5fd0c06cb5a577d98426c545c0e5db17bdf807c44f72a7284ba86c4af7c9e576254b77b1d8a75523102578451d9ceae8ebfbb257d7c65f5d4dd240fa33889ac5f3037ccea4372fb2b93cb425523995dee79b5872ea7bbecc4f346530ccd6c51a33cfdd1eb75b60d339d6257dd1b19f6a590cd8e36f)
(pk 8 25 0xbf10efcc5af04e334c864e38fd97ff58bf3f5fab07ef90e757fb2d7f2ca922cc6c43a9f04af4736c6b272d9117f8ffcf7ce26b66824451931ffa87aa6a87e4ef7d7acb7b98fcfa418ad9f9d46b0ec896e8efc4e5dfa390ce9d5c51a5f60e3dc541fa7ad9695fa5979232fd9cf2d6096121bece2f2538ab0ddf98a321599e3f65bdf33919acbe8ba6e932cbcb0825d1dd635deef7c1252b060730ab98de4a5ce673594df673953c2f36f)))))))
(br 133
(pk 8 31 0x5a2903f58a51c4483349897bb3bdb4cb16251869d36839ecfb0d0320c0fd63f50e9df3fa2af68667aa6a15ee7d9f689696a134720c4481519af1c28b888460b1df006a594de8b1cf347b93a8bf38caf773b0bb86a1defef9962ced7eee6dff36c2a9a8b8e10720ae200dcc661a29384bb17117b0f78f02bf09c311a9a731162b4db1846157129cd0c7a5e3eec23d0ad4e8959c33ed2b8e16bd174dc0b467bf216a150fecd267722bd9677834708af9df436d6521b8119edaf26cebc51c9d0cc8814b75e31a4bb5b34dd1eeb601fd9a460d8bb4ca7374b8c1bfc9da2d37cb2c8cff7c2b19a690345dec570722ee4bb672ecbef44282dee464ec458cae1abd3ad37299c9a45e67c7)
(pk 9 29 0x578e53cfc7afb0fd6bc99b8d3713b143d117d1cadd857a5f5d882e690ffe31f3a56fb7b3355c7a738389edb371eec27fb1caf69b607f8d0a44b2daf4149d96dba6ec52909bfd2b579e077da2cbebb795309faf349c98f684ca6f3df6bd461c9fb1985944ebb5e826bece4dfccb63903fb8ccdeb67027afb5c2224494cf613308af2f5f781a3024ce7bb1987fd1eecb4d1ee5eb3e288c01b389af9f663c77484d4d30bcf3dd8a9d9377d93b112920eec04ef71fdf0f7d7bed5c5126c528c3d1b651c7af29812ce3ef8fc864d9119f75f76a96234599f14f3d8decc7ef8ae1ac279ec65ea37204d127b3963a188af4835f779765a9b299767bda677f8f713111ed84fb94b1c4a5f7f8893751cbd1af206705cb6c2fa90fbcf4631d691a6eae5bc63dcce676bf63e90351b1c59f656ae72c04ed3dcbe39571ed843db60e7651b37944e62244b340e7f5974db148c66f3ce97beb42679f761bf8dec036100cb7941f49b354eac19e14d81ca756936bfe93399667617b812b70c5359d76d7a189c8ee8587de67da120481a2eca5138b14277f8894d9653766d9b97c0e86237bf3f842db766a9d5d926ce5f2b889d6bd2f))))))))
(br 143
(br 125
(br 162
(br 179
(pk 8 26 0xcafa0dd577afd2bd7a0dc76ac8a9b9481af53cefc7477c546c22a532f48453d153abf9c87652e55d7335e3bd4abe0f89c38f3d99ea7394b8a58e4f33d9636a559868a58283eb06de04475d26bbf8707f0a52465fb747a63a92e4aeed98cf0d6f91939e5236529bebe22e8d1f8779928b44d5f895e79a335de6f228e67ebf049aadf1125f599294a1fcdc778eb1fc87ab7c7ba389d7e9157e92e379991246bf99c260b91ecf07f426d1494342af729c8958a1db2d1b7907debb48f79657add8dfcd13c8eccf536e50932e0f917b)
(pk 9 31 0x17ccafa0751b4793b139077f73b93783b667143bcc628ea3677fa9ec528778c2951b5f1488e873bb7c1f1ca3c7bc7e407c6f342f9dc39dad6373fa9132bd5020ee7c31b234f9be23a6eb844a41b5ebe408727bcef669ecd18f17e1c1f79b19987731475668fe91be5ae72b56bd246672bb1defc0f637aafc4525eb6bc66e77485c4f17c3a0ec8b2c9eb37dbca3d8c8107d6ba4238e334909408cdf0b294a7f5fea9a2749099e56b5e674c8e72c1e4f07776f307c56a0fe697e4a115f0763c20718df0fda3ce333b6824b5af5367a427d02672fde83ccaa57c2e7598a56f2f69d31848760f80ce28712bcd972d10376938a29a19ad37dcb2ebfacd1f4fa1de6bb3b9d24091dcc27fd5de57ae1397d9ed7e2717eda22a3def2ae120cda4a47b91156aa5bccca77af85fb858bea38474da1d19837cd767392237c2c73fa5f5fd3e337dd76a963d9df8b7a235e8251227bd44af33d49c884a19b2dfc3b34ca929f314473e6799d26ecde4dc459f12af7683abb658f7a83a46b5022577a43dfbe13e8ced78e8765fad7af4dd))
(br 166
(br 117
(pk 7 22 0x52937135f01664bea5316eb789c687ec59754ffe0ea8ebd2fd7d317ecba1717dbe075bc3c314be3a9bb372a28170f9333604d7c5afa7700288e275fd3394173e9be457da6cbe660ccd7b2dd71294c5fb5fa3d14bac75939ec270f3fcefea7aa6494ba0f35)
(br 127
(pk 7 24 0x2dba0051a63f2beee711d1447e52932b3edc2dbadf3fc475f2e9bebddc7aa6ca41a377e6736aed7a1e2de571ef53ef6b392d3d7ee32dfad23448e5d0e9062edab771596e746cbb1e673588ab49f72c68135e1d46ca6daf3deb14eecb5a599d96b732da3fe5d34939f77ad74ef27c8ebede4797c1ec6bf89dce0b8be1d2d18307afe26b9c17fff216bec1e7780d9e13dd25)
(pk 9 25 0x7f8b75f32c786c9d651d7e40bd41b3fe59a3c8137de57ff71d6b3355a5bbbcbfb445bf69f075a43335fb536bb5ea8433f3c8ac7214af9bb3469dfc82afe69af536ff1989efc95affcc1d87102d279e5fb7e31144e5f3e9af922294d992e3a17e6f3bba2ebc4e3f689fe666d51c6f0efa9fef9e1d7fed789f7e5a2d697add83a0ead37e97947aed2250a4f74b9fd2d66db9364ddb80db4ef204d1348cc9407502de650e80a1ee96418d4258f5b95aa6c25f59fba62bbc1f6f2fc74ceb726d8974971d13fe36e8e3b9947ed27907574d5697aa1dbdbe13881ba4362eeefa65d0b89453902c6877a90a6fcacf3fcff5bf4b0d3766e349becc796f353cf0fd024f355bde6031bc7e777415e402b351bca0e88fcb747f3724bcd97481d2c1d34b58ee8a37d3613a3ffcd2408ee5db31aad0f)))
(br 154
(pk 7 21 0x37d4c75d2872058dea37e50f6bc6622f389f96676a98d32f5f8427a14eb6a89a2deea3cebca5fa91394e27f90f65b9d4a1bfb4c5ba228f7399da4baf85c91f076cb0af2cd2507aff3afe1f349)
(br 174
(pk 8 26 0xcf3e10256bcc4e1a4f117359b344d43bd4667c26af27c3fe5ba4bae9bed57d8fab46a0efe10a57f8568768becdfbd3ff343af29f97e5296a36344d5eaf7d021e32a94b656a3cbbb1df6d217ff7b6a7c0640bfc3cc7f7d0df6079bc8a9939a57f08ccb5ce3acb1be275d22c251e7de2d852efdb9c735d4fca16a6a16b66204df0f77f223b99a6cd1aae826a593235206360ee297e60dfff7069677e4f39f2cace72dd68f4df183134471aaccd3f7ccbea2963a94025172bfc2b13bd7e111f94812794b7a39d1445f846be67bec773adc09c52061c689e796b914acaf84b4373813d10efbe5fe6bcc1227863eafcb56ebfa2c6a53267c8a67e52bd44e959483545b37f845f21aaeebf62932df5e9f5f0e6995eb0c8529c390e47d5e9)
(pk 8 32 0xff129b4dea53ad6653a1a1d0a7c3948b24061bb34728519b28e54a453cd4c4701acd9a2606ecd923f19a3d6e4d278a59f3d489667fc2928ff9b5a65cb1be5be520d9763a7c9e5ac55998afa47ddbf8dbf0825728f1cccdfcee5ffcaf8472eb94dc7e6b13596692057f351fed6cb6de904aefe7d5dca4fb2daf1986fea87722fdb902bf793eef56511d8e959bd6ee72058a8f5d1cff9c57ea5348e4d4bbd2d11ac24bb1f0e6d7f60f)))))
(br 115
(br 165
(br 162
(pk 9 33 0x6faeddef244b5e92e0b9ceca5cef5364a6e97769be2d26a3e6c446dbaf3052940f0f8233e0f1d03b9f50bcb55053594a0f88cfe0e8769b688458aca9e368d415566d0e898f36796f31691e65c74df250747f16a8e3a2717926f35e6cb1c222ce35be11ef0ed97339ced941f26dde1d11489734ba3e4a362d3358a8746d1999ce33a3d36ef3687c25cd10b95ac662166dbed526d9ab465d9f2d8e0d4f04ace6b4627869848d0e2539da841f4db1e3663a4fcc2368f29af199de549f051de4df391bcd414252ac73351a849ecf1efed2266b1c8c9fe4a5b70cca52399a668761377b5e3bc8ef8595052948c6603b2ea39b50a2447115eee52b28cc9477b5611b309b5e09134a56547e59af119988c6c8f2d338e85936512ce1f08c90691b2a7978ef368abe19b00ac52d09a36cb070bcff426d54377aeb28ce4d2163ccb6f8f799be422a50cf4dda2971c6f9981a2397f082619e284d37d9d6623b294af28cff4df4900a221d796a94aca8631d47277f0a364484cfe8765a0e35bc81d66ca52a7b9)
(br 167
(pk 6 19 0x10f6cfbdf4d94a077f84faa225936a9abb27e538a2d75b51399ff799c062f0acb23bb1fe105bcca625)
(pk 9 29 0x1bd0c4a8f8a55a728cd7aa5979af9f1837be8f8ce4a30c919e6403f5266fa2ce28fe10d29c5a37a3ec3660bd84df7c23d656bc73ff0c37a3e530e85ffe3b534777471e263281df08986a78c2861646ccc52b344a030d498ccb6dc52be11b9f09fe7fa31be344f4e7c2230eb3505ff6acdf039f08dc66b701f98cf129eb1347bcc88268d7ad7c39453d2d1e714f868f783dfb53314b3612acbc82692db8b4f41dc5462948867e61b84852b92c99dcecd4971c84ceb535f79bec56bd6c8ee92ff4d60b2cfc206e271e69fcc13b73e10919869d6e9f095299dcecd2ca49cad2decf680b27b94d9aa6fda37b57fcdacd7f81df73384c5eb4f3390ddaf0faef1eed62b2eca6d35f05ff35e3a6d67179378e79bfcee7adaf134266f4ff84273fdc9b4dbffa733d4a1ca934566d56bd6e38576671e87600bb51ea67de6894b3e45c05b97faec3a4dcfc300fb54f1365eb407529b5f85846d778abef5b23ba9a2f198d47a0b7c2cba3e6f251a76a912f33bc694d8a123d7b5e6b3167af49048ce6d1e7c33e425dbd6ebb3e1c539df099ed59a2526bcdf95e99844a5bfe47b6b2ebb1d0954a4c9f0e5138a5646ad6a714fb56e733ce768f59c989db2bcf351dd)))
(br 151
(pk 9 28 0x1a02b1acf30a1de754d5bf1bcf5ab0a6e82e8f4643704a19a6f20f5291e062d0cf51dc5b4090f45d0c7a347d4fade4aec370f40c79eb5053bc3a1ba7c1e877f7446e453529bc1ac20d6bca14ada0f67f486aed79ba48337d36c74aee84ce76f42b2cc2aa3cf5431fa67b561342a3f4131bd85fd1546a1ca6b430dc5ecb749cbcff88f6791d8a378dea57483b33c9e5305927cde791fb6e91e372eff85e12f59aa1e447d9ae145e1d1e83eff1983cc24797f94d6529bd188f2c8fbac940d29bed2b79ae1379c532d5a186e778dffe22e908aa89ee99e37a18f4443c6f251bdad644d91cf9748d693d963845d55da6d3d32e1f3696b596fe62deee9c55f7c46e4c59202f7f76078dc395a29dd9787792f484f156ddd2a18f078bd846b3a5849ef36d69c88531283ee8bce5b57988ba5642d0f06db834bc9307912ed85d23592996fcbae437d51b5768cca1e0fb144beb17773954e3e6cc3cf294fe6883ee894e570912c7550932909a980dcefb12dd5c2f3224e5181ed6232f3a72c461f0aa7c46ec6b61368d77724cb8a74ae8dc799785dd501a186fe6613bf5ee91111879afffe1)
(br 109
(pk 9 26 0x16e7f8cf19e5faf3ad269fca1d1837dc2f5fa4c3475934f3275bc7a87205261a59bde17a051853cb7996f9fe13dbed784d8c9b5776f2050dfa3837c78786fb3d84a50df5a9f7295ad6fd3fca522fab8e2954e35875947a0effad16e35ffce079bd0e8f9c4179687b9c175dc1bb87e1b551c5a661bbf00b9a1ad840fd39541c2d4acf0ba38242b7ddad63c17e6addaf29bfc0ee229da649e39657fd23d9a60f176f6aa07ed2ddc8ab8c73d2395dc69a9c3732e382f616307954815a14d6a4afd3672d79c4d34cfac5a2fe703dce711857739dde014b7e9cd32902f58bd7ede2d07b31a617b0aecc61e30ba56b5e30934e9e7168996e09309988e48e41cd4717f813711afecf08f519f62b1c7cc47320704c6e19ed1c64c6ae6aa8269e0df2fd7e31ddc7103b7bd60efa6dfe1e07858f653069d6bb099ecbc66123cd27fe9f05b185eaa0fc718c5e137133b283ca638b92eecd3d8f44e46c67ffd24da65af7f80e5aad00527926370582e096323bf47253ad7e3495d9a98e1a81cc7ff16093ef9330ed7e1)
(br 95
(pk 8 28 0xe79c6a69a4aec4ea6dabf70d6e825aef5adc1e7585ebf3a48f54260f2aa56b206f741ef65dff1abf7268d51d497581509734c35eb33dbc5d850241d5ae911b32ddc8d3350dc5a5e0eacdac1dcb0d42c942a8eae974a6a10483c8d7e99e0b07c94de95902bd626aef561f78becd3e1ba4aecbb6ed705a5661fa92ecfe77f9f76f7acb7d50789b1e464ba84d90ea4978b72d5185f7bbae986ec674dfa495385f1b5d8a6d6464466dd7518781f0e8d3bf4f24a1577ca7490a4a1d094d4cc63b7a946aee1436304b5c03d6a958bd940f3fc75747b7dcbcd7f32ed95a634daaeb00e19552b5906a0f93da9ff8e20567927ce17bef1b05eff7590ee9a69215a56fb89d638ebe7464cf8b016a25d25feb33246ccfe1)
(br 88
(br 207
(pk 8 22 0x10e5d37c5ee8e2bf0ba487250d5747dff7f093a078abac33fa46bad4da0f09add744742955bc67befaa7c23797a94e8e37bac7425b3174a6d51f7a4373a56b5d1b199be35fb9bc5267a958e3aca91b2750233d3ca713cbceb63bd8ebd72cc7459ed425c1fe91eee10bc2f8c84d254cd65a07fc26d64c5507ba63616ed1ee1494c76d4eb4151b5984caa0f3cec7bd7087519b4daa31de1e6b74e29a742b78cf23e5)
(br 179
(pk 7 19 0x4f9779470dd1f4f62f8f551832ffa53e359a52998619911af54a719aaab4ba8c2ecabbafacdd70d3256f88f9f37ce454b48ca665198ebfdbc5565a4aeca6d7116ab696ae86ed3bfc4cd7b4e72679a81b944e89a1ef2dd1137da71a91b543c6f1137c4a75a649e12afd76930182c9fcea5)
(pk 9 23 0x73db2b65196d07a5634069303fc209e52d98f3285c71e97dd0e6335328aafa74fc2ff232d1add0d5952b0980e46de0df55a78f88f552d1aaaa1e4607b32fc3a9bba51f283ca7fd1ecb178a6de8ca5431108cbdecfb098380eda9b6b847112f294de2791fc223d508efdec470eaa234f9549eb305b6b58d3fc26b351f0fa6fb10d8dc03294e1bb03bf0bfc2999b7d0a0b3ff5c70b696a640e118bf2807dabbfb639fd1c25dad3383a5abb5543ba086fec6e3785dbd978cc45b5543a77b5dfed3c78bb55433442629ed3d9aa0e385960fa3617c786f666d1794d662238719acc69b3efd39ac91aa9b5a8f2ad54baa5345fe137c22cd55f0a7f6586eff19ed436301dac6b0b924f7a60cf4d17c28abb4dad67de3230a521b2ab35f0b55fe80c769d33e11b806dac6462fcb27a7cc0a6a9a8a500bd2a52dc88f556d29c6a5a1bbfc6ff84173925)))
(br 67
(br 185
(pk 6 21 0x7c212633bd05ba5d409ad1ee8e1d2ea6c128287406fb9a877dd7c2dab2876fd6b895f08251a1b29de47f994d964f69db46fb93e1c66b0dc261d6b89636e9)
(pk 9 32 0x34fe84c5e299ec62aadb8ab663eded8aef094b43cca596283e0a73eacdade2d2f2654b74b78d8bab4f661078475dbb6f87ad1984b6edb5024d8aa5e6bdded74182f7ad953f9de86670d3d9569fba613d0f7e662aeeea7ccff096e048f7b47a73b32e923a2712057dc7a8d8b66f85f6137adae1f0ba8daeb79277bccd4235a40812dbdd77aec7a351d1977be92ccef62e1b3aedceeee74c8b7dacf7d8cf9b2957633e0a628947413b6e82a6c8337cded5128d157a48151b11df720429a05050e984127599ef5b283dd22534c69d98d3ba40a2397b5c6b1e5b9be253094ef842684bbd6418f5fe9a25afb6b8d412c29680c6a688f48daebaf849e5e9f74b92ecf85ec6e1a76e0baaaef2ce3daa468db5d26dc5e44bd6431d35d4f29aadeff41d5a6f9022057406a51a906fb974f5f088f8c52bee4088ee93841a9bcd3b7095658a1bacc590f7d94a40ae92cc598eaa984daa6fb2cfa44d6be57ad763d7dc47205f0b588db5e3c2efc21d3d147a4d0a5299696b733c92eaef54b5ab7a61379e8cef358941ee9ff))
(pk 8 24 0x26b1cbb9f5191d36672556bcd68d8d333dde1d198b32fcd5f91e34f62a33fa4a7464376aed09aec8d26e8aab475ffe535ab7c238288d9767bdf23f1936b2c26876606a347c44df437be2f0dce5ec945dd6a717f83c67e69aafbae20b7e63cbbcd19353ef3912a142606e531e3c1f46cdf66aa96638564551291ad329bd8c1f096cc5e384b4d66f8d7df7f9ef91b029b523d3e6f5d3fa86386149eb3214b43cbf7fc6a396b1f4de65f35b53d8f77671397fa31191d93e3e215ad1e6d51c9611edce37c280d32ff1564cbf22758954a2369c7d85799bd8e03389cf1f87)))))))
(br 120
(br 162
(pk 9 34 0x1d21f9ec9e9f6390a1f6d4648b572df249bf44f9b85a7374916668730f92b876ba920e31031ed0e01e68df572d4ae6c796d7b1d01f35b34fd64638a3ee3fba4c292c6274287489e5d2623ee6adc3ac69595fcc2a95a2c2b361d428d0a9ddae18532b653e1d96ba5768bd74947accde5f4ac7e2f9dd0a732c91c46c5e274a8f6de2707c22c61e5b9de47dd17dd8f6f39219e06ce1103fcf8a22af8ded335c1c5a7b36e3f217c4efbb9ce7c678a91d4a11685e433abc59a25d9f15cd7373143075d6b9667e1d4e99c09a2252cc5f3b2bcbd679bc4f81cdc6b570759c57851bc9a1523b34b22df22b99b9f68db740ef583e6f9ad0d1ee7379cc662f0ea14b2bd3389bef867a181bd6252d4d743f4df7a61d2c9bdce737900d9c89478cc5e5b7615f69ace6f23b0996726faec7398bd8a7cb49bd5bd652e584297b357796e211efec2bdf19c3834c56b9bcb226a3d32855731c06575ea14f462cd722eefdc031d339c48f3db5f2c0ee5e1c8b439c5e58ee76696874cf197f179699d8abb35a368f9281)
(pk 9 33 0xbc4e095b817743cc5feb35f669bef13eed25ce66eb822a7ed5d6919852ba5efaea19486b5f6db840bc8741f399a40fe9da8fd99b476c7658a5ff1497a1de6f65d571a97c473596a7c3597a668f7fbd7ae74dd08f4e8a1574fac8d3ce6f1643c2b81e5502fba64204fca50fae4cdd3882cdf9a1bc2c66fb47a2c746b92b71386692b8fe9349027eff46cae7dcc8b589bfc8afe603ee9cc92f1e4f2913a19efb79ef89de4bc8b1513a9ad633deffa60fc7568c78b3ad4257a14a406f37a6436059f45e10244aa1440f90e8816f3fdd6275717763a647e2af7cdf2388f497358f574bfed4a3ebc98e42f91d3f79543bdf3f2dda5e7678c179742d7f6599e713ad1f0ee4552c902d68affe95adca53249154c91c2fcd748557c5f352ddffe49366535ac9e0f3161))
(br 110
(br 127
(pk 9 29 0x38f3871453e8e2d652bf91bff1f61df8e31e45e64ff5f9f93740a84bbd31ac0c9ba9c6f0b458ba1e269c8bca4122f514126f37cb718ded6419de0f8d7fe540eb93583cf65507089f51ed302b32446b6f23435f1f4aa6f3962b5c55ff576cb7b2d3481e7a5d532fda6115ec0f68bc5b2e60e0f41e07f9e7772d1395ab5d160f42960f745eb7ff1ec3e379a4f6738f0d2272d5bff975147746c74c3fc1ce273b0eadc4e92e829a4b48a8fba2f4f83d4e2aa2d7a53918e67ed60d1db758c8d25c4e0fa7cd22f359691ea7093684c3a653b2e533448c5ebfaece53240a1bf56454cc6c06b74fafe526434a2953581cdf134232abe8f0594b1cd39302f6f83c122ab9bd65a7f83b7915e9807ca5a80ed63d85c0740a1836b54ac72de9f47af9ce571513a268c18615345930bffe6f9ed8c7e9316a7a2f8de5f35b9a8fe47d0af161155230ae65ef80ed6861189f6aa45effbd89f99710bd757e9c89ac63f63a1a8e2bf93183b1b7be2f0397c2cbf5372f9e5c83e3b8e2d6de04d77fcf72b02c8a8b1579f140a5814b532ac0781c2965effbd65bb44572134f8c75eff8e98af8cff6b31a8f97e1)
(br 117
(pk 9 38 0x147c7ca073cd993bc7e7b3343ec5ca67686e8e9581ec6931fa1ff81e096362e21bfcbfdeb45dab46ccf73fde4ec4fcc818d798b8be8665bae18f90380c4447fe4edd1c877eb9cb4cf4994dd8da3aff37977309e17949871f3f79f42c5f6d7fac9e48a5ac70cf5d8a22350488b745e0f07dffd2638683735ce22e8e4ed26ae9b0fa21faf3b44d7483ebf4fea7cbe5a537a732e707718d7de5733c1b0c1a161f97de14d98fdff267a3b1c534eca483118b0be51df51b7915e641ee64068dbce5d6a2f949557657425cb53e727b6f4588a4d2b9b81e2b03c0e8d17f07bcf17ff84eeb84a5934ffc366d5f3f1ae3514d7019ec66a383a33e946c26b78aff23909a7d0546cc43a737cb7a0e65f79e3d1796bebce51183deb43ff309488a4cee651eb3919ed79ec61a86f6529b0e8ee189a6bf6f7fc5dd4caed5b9c7b992bc0b958a71b2f4ae9bcd09b96af395fea97d24de2cde15a4c458e4e2d03d8d2b02c77695d3701dc91aecc4d318ba734dabe17cd9bcbb2339630e9bcf5af89ffc2f2d3d9ca6d2b7fb1f903cefb504d5fcd3079cd2b717913835bc772d7fa180c2b2c87e7d6ac2b2a95d0c8a8ddea6c47372934e0e93116b)
(br 187
(pk 0 0 0x0)
(br 109
(pk 9 30 0x3f4cb90e5882ef5b5e6f80e557301c1ed6a92ef5824266f9cc3ebb07a361f05d7e67914df7ad7f396bc0ef7b4139fa4b9be82b4ebfbd62753e463066f29a6e3a2a8890487cbc7a6696ec5b4f60737ccc133950507e6aa88c6b9cf0a4c4e2a958f4a6d3af83a729594d7eb46695e9320cb7ef19e39e69be932d55c67de55179cc0f9b9dcbf9b0df1ed8968681c8bb46fe9da49bb340ec61ad60bbc5a6e67cc8cd8b85607bf4ac6a499f80edec75717cf6f5bf770eb4b5f82ec6f3ffc7307f8da2993ef72711ec57e51c9adc49da4d547277926d6ae4cc646907319ec8334e261e5f98e3ffc45388fe6e3d71e4e19e7e1df1e07990903ca98c933f3882434266bd23908547fe353997cbfb174ba7e3c637e0711ee5a433097487e654dccaa8cf059069f5f9559b26233d878d254448feffafdf7a4c547a9f0481caa695a3353e45465c50a95bef1a99e574dca6072d47c126f6b61)
(pk 9 28 0x17e3ecdca61a8bb53bcb22aba41cbf1d36a9bf3afd16a154aba4fc63e9271cba41ea707e0fda5387c2ad6232b8ae545aaa3d3db08638be98f2e8ef5de729855840f838742bb55f0db7e5dbb2abd179cce25f03e4c9f8aa73d27ded606d1f1ac1ebb4d9565f099cd758da747cfa206699b51fb1a2dc4cf0aa3f6dc2ee2d426aa2f620ae5f5507ed1cb0919a66dba07cbcb7c66dbd35bbcb707cf68b0981fdac67316b1b2fcfada97d029b75aa3f3409d183dded214cee3df4d8a22adc74bbed0756bdf09d5c5f9dec562e4238f45d847b392f11af81e0e0d2a0d8d81d2ee8d988789cae2abf97c5e5a1a721f1ef2c00507ed5baece61362dd04a36398f07cbf3e4dd7fa71a20fc65f91b19c81dac3db8a3d1b2b8b52d0731d2d41f388e68f1ddf574d0a1fe2c4e2f78eafecba7cae4534c068d8ee5b370380e1d37af97ad622c771c1d5dd543bd8afe9f299ad0c5e07afe68cbaa8f7f19a2136d32e3db96d2baaafe9f1de3cb7630f156fc9b8a79ab48f866d11719e98c7b1b2fca6d65f83f4e5)))))
(br 105
(br 133
(br 116
(pk 8 29 0x5ac597e45be9e12c9d657ac19a3a48cd19be5d32a45aee030a8d28575240d86e8f39a3eafb41b7bc59a33543f56369ff917a1ca741e13362c54eaec263d07d9f5c5592e2ad9aa5bd65fc6d2462d772631b8c71435d7ead58aa5a9d46c1f7ad8a1b87974aa8a45a1c35aaca5a148a31676b38f0bb5553ac42a46ce0fb2e1ba484c1e171af767c625e6baeb9e51cc4f95455f47e5ed601f7bd954eaccaf4a18d7622ba32ca1d362f79ff06ec60f35)
(pk 9 33 0x18dd20cf5e2dda7d18d5a70ed955a94ba0a8d83e2219da4a2965919ad4feb8aaf69b39819dd46e433184b4335592b3229786e18595428c3c5d9547c1615965b5a758c2add0dda720db559a7c44173adad5f7b2e6f9cccb8ebba3339a186faa594908b7616078c7295392d2ef9c00d56edce5a1b8ed8f686f5530a4b58c3fee9128672347ad35c7d46cdf6aa77c6652e2a8c16e718b56dbd1cbb362307c78c4d44ddd922d732ca1da7bb188dc79e62cb01ba39699a6caa0fa3c8a852c9ab72b34383cbc5f97a64b4376b08e3124fbd1ffc0147d8f54b495d20c8fb34fe68bd6cb294cb148f69c3c737f6b86e3543c5e6743afecb0deec4a5fc1eba8ccbff98c0373aaed1d80cef2a2daa1bb45e35052d60dce03627e01b2a15b51acc8569b18d99326bc59966117954d8aa4a57ad2646a4ca76d66d564ca6f98bfc5e65698af2efd1cb2d5934162387a755c16a62bba36920fd899afcd67303c5a8cd45dc1ffe0fd6786c94330bdde6225e716976c45a4a2dbf18aa82e46d4737b0dbfcaf9))
(br 119
(pk 8 45 0x1e2ce2855347a45299561b9f0dfc665a3decbb1b143a67c374c461f15fd6c570a4baccbfaf82e39733e1fb18c79765acba49cc0ef84bebb877b12f81ce6fb613e1daa7c1d6d6fb5996a2cbea397e51a828e0bca8b49889155df0826be92236d4eb0d428bf26642beb8bf1802b59502657a38658b1530ba5ce651fe1490d6aa3e851885a3dec5703ebdf84e25f1b52f8077a4509886caff09bba3eb38b34d1e3f6abe877e5870e42aa759d9705c837ad8a335b26f8769f1139ed17926eccab4cb9cdacb21fc39f55414e86e92ae733c22fca6b24ffc44fa4c8d389675c6a65852ff9800b326dd72f9539b566c1d8fa5487a7457ca2d5f0f4826ff6f)
(br 117
(pk 9 27 0x57ffa6471758769b5d9a651cfad70fe3fe644aae6d62c9abd36a4e2936a2b6a0f69343d7309470deed7a28e340c4501b888b243ea648aebd381f6eedd3838d52975a188dc45ebe69dbc18103603052ce3f7a286894c20713a5df5db5629de0f9bd1616118ab240fb5fe6b3797fcc26866f303a2bfd7a03e288bb52fe168b5726457275ef480dbd032ba4d0da77982db522defca08e2cd61b9c9698cc87f22e2e610d4322c7e861a8d83d7dd2e2ff990f6ad3b182eddbacd10d627d174723f44a8b271b56885fdf4235e997cce1fdf60a5ae9b196af78ccd60309b944e9777dc168b0ad5c991e6330ad17018b54327369d657cbae652680792342752e4cb28ec86c209c1aafae3f266498569af8a03e64aabefba283be935cd7fbcc6c5ab379a383729e984d5e35b197d95172eeaa6557bd2a22dbc45e9e65d20f5bd338d3632f33fe4c83bbc6e2d8f473186ee94d8bd24decec0a5b3917d2e2bc13937f9775d99d36257470ec2b7ddce2a5324c9ce3e63ef1fb1354e332a38d3ccb1ba5691717fc760595d2ee44538ba4a3b285822cca2daa617471cfa466bfa4c4507014aaf374b82dac02960dccb2a2e583652bc4a935094775bef35abf9)
(br 187
(pk 0 0 0x0)
(br 109
(br 157
(pk 7 16 0x39c1e1cc789c377319ad95a63e7990ccbc6f85c3973351be39cd83c266719af4bf8ccd43307edbf0671e0ba6c4ad3b69ceef5c24f9cbcc2625308b72e6a7b0cce53656dc630df68676ecbb29bb83c5f1b11eb4f6306e7ff)
(pk 9 26 0x150df5adeb337dfed32d5dc5e7fb3a1d18b46e65f302f8c5b895be542a0e11b7bd8d37fdf878cc2d0f5f03c47ad1991e1e8d1b37efe157fc97398028e8936e56e92e7179b19bd1b49351ecb4ce67645a3656319dcbfd0ec4992de716e2d9972bf17f5b951b215bce22d0f18fde2d7f8bd76fb9a2e738b582f7233315dafce671fb11e1f363fd66333fefd7fd5659c435a63d08dbc0e9b7fafe3d92233583c4a935d8f4e269cf9ec7fc98f91f2d34526fbb9ce216c27d856fe7dad14db47afbd16074f9bcc22a1e19e5185edce3f4508a1323b706fdb87d1e0b915f61e8f98a1c626d17d18df6b09dbaa5986c0f670d8f136b3473e4d9acbdde4584d9b3a3a2e8b2a6f3147c946fbd862df4d998b5cc8f070ef6f9cefc5f22a4cbba2e710fcaafdf72d1981ce6d6a45d8f3b18c4fb8beda8c5f8777a3c1f65c77978be8f4485f3e07b0862f3d3e6707b198e3d6e1acd913a305d7f942a724a2ee9936b1637deddce636bbd174c98f38be0f1b55))
(pk 8 22 0x128f6f3bf509773897e8b038f4f6ba5ff6e51c9a9b76a6d7996d3a87e9236298af525765fa1551a1ba9d2192985ce392fcd8ab7440b7e52e0efa47db674f8c884cfa75925cce739d1550beae8a622d74dd4309544b869eca7b4e97103e4edb8837fa274da62995fb9dfeab9feb08aadafe9c47a12adce30dd2ef0be3e895d86fe15ffd2fbceea186ec62f921f66d7ee9bd01f03f334250be97a5ab6a7b2f6fc0e455d3f1ceaa9fc7e9f29779b4e7b3594c5761439d7760dc12b962c6bae918ad7e8917ee17d9717d1ba53e2f0fbcf18ad18839ced7084ec9700a310b96ed63186ba45ca54112b40f95769299312f8e7e9258f))))))
(br 95
(br 162
(pk 8 31 0x1bca8bb9ccf7dc4406d77c25739e6ca50c940e92bccdce9657c316076ce1c5f7c3e61df68eb7937af4cf66c91292ec765529e49a7994a8a0ee679957b36ad2b37b5cd75965134a4cbaa57ad45c95f745a1a1d1f6379aedb6e803432b92b69cea52c96795ae5c2d611624afe12eec7633e825b36df33cd164c22d7652a256993b9f48a8d9bcb2f226aedb4c425d769844b48af37e05ebf496cccf4ad328dafcc431255f0975c57f93eb1c4d379ae8a2a3445311dd7e33e150e667b)
(br 127
(pk 7 18 0x1e4a3f3e81ff0beee739ba48f6ad8cbce71d7f0ba469ba26afd39ff8d747ad39e5319968f39ba58ea686726f4513a95bfc3a667205f84fa8f5fa3eb3c6f45078ebba46d1f94ffb75f2e85f96fc8db5d2b33c4d19e4a6f1148addcebf6b)
(br 103
(pk 7 25 0x66575d8cdf7d736bcce58ffd8bc875ad0fa6cfbfa45e0d93e87fc2229a9d2f65d2218fc222a33db1888d5d269798ee40b32068cd708d5f77f8889df85ac119899fc31b265757c4592e26addcebf)
(pk 9 33 0x115e4ae1148f1d461b9650ce5d395eb7399e31092f9518748b7f5da7c598e95cfa3b9786e0d34499f2bfd33cb29b4973487966e65b8efa75a0e83ffc1aad399d28f6b798b44c73d399872c50de60936919eb4f825f70d9236661dbfbcfc915a75f3cdd2446a8f43647d33c8f1d6adeb058d5f621b0ff54456a196eb3d2118d9a257317f8cf1818a3d6e5469ba6536570cb7f44a7f344cee72fcbdf686350dc94cb1f7984b6eda9f2df4e87116374dd1b7c8090ff59f7d3aeb9d8c8a57113c8d6f0bfcab4de2325ae1ddb4e45fbe66a94e575fbeb08ffe6efb4fa2c7dd388c1b96564146c9a7635afb894e41e8cffe090dce41f31cbb41d0972ed75d25c2ce5ff32eb8251a4a1beca3a0a350dcce2f07bee178b4ee4a9f69c3ac77446be11b1359981d26f94c75db52fbef1b06894e5b56f35d7e9135e6c2f8e9ac1ee75fd97c834d198bc9427f7fc43f7293b183329949435e135dff7536e8e1588b1c4ecc81af37fa2db5c6255d3ff4ef3d3f0819afe136275ae83d1b639bfe174a4b82562e63997a1add1e2242f389abf7b))))
(br 109
(pk 0 0 0x0)
(br 90
(br 160
(pk 8 28 0x36e9c359b2c63eeed12768fb55fe57a14f81438aadaff33f9a48aaf84712efb3ee15f85e669f5dfe87d2c2a7788a1c0eff2bdc995e63b3fdd2fef899f850ef37f4ff539f082ab9dabfca59f995eff199285f7c2d5ca3069339d484d13acf26f3e74adca90b251f03793e639ff11fefe31f099e7122f37ad1efb9cd94deaa7394f4b8125f255297a597dc4a6f0b11f95669f1788894b355329505be12961137354ee41a64a57e94e2a071d2f8e2c4b66e729445aab1b79166a349cb3dfe7db1c921455849f2add8c65389d17d99066f8d44dbd1bc2c22aa9cba5246ab281)
(pk 9 36 0x62dd3e103eef3f8ab7da6f07c5f9492ba55d2e0af9cda1d54b3f7c133d27caa67720a8d79c2854761ebf85cfb4cf4dbcc772513f8bf718867557994ebb941c538963e47974efa723e6794bee268eec24d9842c552edba3c716f00f4e33feef33d3c700d143c2df954a7c29b86a2de9bea3ee8e6795e6994734a1d0a8fbd0f7dec2685439a6f5a773b104d7c5ef37fc21e418c66386de95e9241fc24d1c978fbe6b71f0b93b9f0bccaf638bcdeb747d0a95a1da71feaa646df84cb248b7b5bb9d8ca9f0f4afc65d533cf60b29153d13451615b734fe9a6ee91ec3c35c1cced5dd6a84e9d6d57dd2bf85e9a7f4920ccf7488a3c5ec747d0b7a20cf84bda76d4caf8bfd7c6a5037a972048373b51e9fd0ed7178ee0b79a156e4a391cfc2bf1d6af492c8927740b1ba56ebb5a0a752c2ba576b70183ca4771e92b0b5fbe161ff02cbe492a2f32aa83e40a3e7fe9c127f899f0c6cff628f19deb6abcc5faefb3e125429a5d2611dd8cb56ebf33))
(br 133
(pk 8 27 0x2b8b4b38cb2419ce2aa94ef589ae70382c7317968efd292333140e5422373148a4724ba37f967320eb14d4556f80723918d5ceca0937d84212eb45a1d7317d99de991132a9c779aa6dfef58cc0e6f89a617382e3c15d3e8a6fb98aa9467653882c2f8b73a7c66bf1c954eeda119dc4509528e7242951dd8771b81c09c50bcd5fede07925cdee63a2759de37b7cca66071a888aafcb2cf)
(pk 9 30 0x17ba4eb42afca7388fcde7c2e92a15477f862c2ac2379348f05fecd6af8bd6e59f49ccde071d156fc0d46bf613a5f71f97caf2a9bca8a6b56e733094da7798a89a353239dfb5e1bbd600a5e2d179e8abd26f3b8e26f33ca17bd54e60f8bf2a6dd22262f996e5532268f40ebf37ac99e00bfe628055f9cd66d51fbee597acef4791c499b47317f39dc45aa14cef370bdfe4d276e8e65bf43b8ac3bb89fed5bd1841c543bb7c077994fd27f8352b11d5a9064ec4d8b01ccc535097a06e734df72c9c5374595ca7038888e8bf0afd1fae0388e2a459afce958eebd5eee37ca84483b7fc27c3f709d739f80e45bf1163cf5b55372b80df735e474975fa37a28ab3c45c53d638f3914b51deff127e1d747d25caa6f3894d26fb8b4df7e2f9dc07093fe3c455d8eebd1f827172a9433739bcd7f335057e9738745eff079d6855e8ee35014b20258d36cbb6fc2e9151981c65d15843bb7c457e50914a7499d6855ff983c6bae0cd17156e8f0ab7859d2e7657dd7f1e97e1e0f966a607135fe591cf5c54cf87))))))))))
(br 133
(br 155
(br 127
(pk 9 37 0x37f5d8c1d09796bd25cd70f4d86e2a59d66adc96e505c60cdf0adaa1b8bd6bdd3723853e69436d12cce5a12fff283fa0532ab515e48479718566fb54ce99c1592d0c57c7d90af72a4571ba2cfc6546570599cd28534c70a199ed50ac3f90aa53f997186e4567516bfe74d9965ac60b9fd4d94bdce7250bcd26f8561b96b6a72034303be8a0f45cad465e73499d7bdefbb21b83d5d165447a343496d53225a4bb69be5ad57ac1734949158d360fd3910a995d908b444a275164543178a824177f9fbc83dac2dd74d86cbcf183497436bc3aea23177cbc8c22ab91c4a2a526907524d2eb079120c4e88bd9793ab0ad83f7e8f3976b692753498e2686d52bf64d70590da514ff92e2bfac7dcc8966b7f46fb3ce79b2182c741d097d9f205bc82becb3a87ad42a57250ef2a31df4d687d979e678063a258947df2e42ba719d01a1b9521274e3d0ec74e5969f15179de5be7117ca4b88beb11f6a03fc97eae239be2a778bc2b96ecb09a8755fa779be6a67902a2e1fdeb6ac160ef9f5)
(br 122
(br 98
(pk 7 21 0x1139465a92288125e0f311bd2518c7288c0c6270bd47dcd01b45ce3e7fd0c55e7f0bcd25107b2a3de4746917b5d1f1e969cc6a736ce7ecd2037f83d94543858bd5e46fb2ffa3137f346b73119aa3c7a8fa24250ef384a173957ebca4ce396152fc77f2a743)
(br 71
(pk 8 29 0x6681e6abec4a71b666b4bfce43b916bc6f1d7a83b9d463d0cdb6a453fef27fe51e7a9621c246619bdaf0ebfca7116b9199b14b11395a5d4bf9be1d37906159adf60f537df026cd6979e55bd60b9156cb3a096befeeaff6b8b48bdf3583df61d7b8728c46d33e099c91b5c6212a211e52d91dea3b819e5ccbf8f7668d59b27aa69a4ca3b112883cd69f39bee3e075ee3b88fc88f29be1446625c8aca731dd6c7b245a6fb345a75624dcf7ff1cf9398c4d4ca7b98dbcb)
(pk 9 27 0x2dafd6ca3e7112b3a7d2db2ccaae35115b254129f0f64857bfcd1d47faa1d03f2b93a5594ee3dc57c8b526855f9be2d56cfa9f32e6932065b7b91e7a1101b88f701b9815819eefb9bd88c56cb4d14d9cce11aeba6b6cd46d7f946a99922b855ee23a89eed7457ac2adf4ad32d55f8d4fa756b53293a674cc7315e1582d760af2d8a3c454ca0a8c25154282ce6bbe6a6b11879360f29fd79a65090fce6772dcf87466b16a8d50aca2d5f7231ddeb0e9ccfa09467c844e6485546fe0aba854760f863f8fb99f50445bbb7b8f71eeaeb470e5a19f62dfdb105bfca2e423b483cd611cc47728912539cc1e6b8f045972d4cbfcf74de59be379532ee669431ced9ae48c4aea47bfa9d9229ac5e0f437a9a99d26fd95f895f64853f05b5c8fd079530db3c87f71290d480ceca05045893a379a9cc6f42b2cf712948e8df0efaa0fdf)))
(br 167
(pk 9 36 0x32e3d620584d695daf1c2ff4771a6ecbb68997f2ec997c6c5eb288bdfe09eba30bba69779ac63853fb13344c0b9eb4b67125da5febfa965b675d9da874ab016daad3135a7f1e8eea961d8f36a33a9d1a5c4d1e56a3bcee0fbb2c56cb5ebd0e99a3bf3c5b0c2b5d788e2f4333d1b4784c6968efe0f8d5eb12cd6510ebfc241df5188dc3534a1bcf6bc372d7a98e3e7cd717ac416255fccf04cc734470f797626c63d6bb4b54b5b21de57ac1d8ac7ddded4cd7589604ef46847094f877e53ba30bc741df50dc88263ebeec64531f640157a5382c8309a86d4d1eb2e55aed1f9a86c5ea1d04db523b5361abd45a7e8669a327d639b53e545a99bae8f12c2af52d4f8eebf22091aab53ec746413e4313813f6b57be7d33d25c4b6aa2a6e7aed41dfb85bb547e5337d651d38545fd8b6e36d44b11dcc3e9e54ebd2b8bc4b9afb83659e8cb5d8e18ec7291c9bf58c7d42f1d23d442bd9a0bbd4c88fd91f79a3bda5b1c599e1bbee6392e1fcd876177f725daf6743b7f9ad36ae6bfb2f51d9cd0ba7dae512af7)
(br 172
(br 171
(br 146
(pk 8 21 0x3d0fc340ca87efbfaa1c12ec88edf0add9bba2e1537c33ec375dc7337df43d3ae387ecd47d9737745e9a29a555ccba9a737d95d7faa1a4fdaf65b69cc6fea8d2ec9ded7fde238eff52ef2e15fcea111ccf34c94126bd45062ef2e03ca2b9948e15a2ceb3bc7779945ca48bcd7922d9adaf27588e7dbf6abb26595dbdea6ab2ebcbb04c30b53e9ce0640a2759a737f899cd9b21936ead263a29ce4de6902b7c7dec9fad)
(pk 9 25 0x34cc09fdb4b699a7dd386c87e171a7df7f99a1595c1468928d2829ab76da7a290e16942b88d2e60fcdf19beff61afac31cc8e9a2180d1668bcaf5177de7134fd87f773fcfe2bbfa29652e0b83e66998e111cfaf52ac126897f9b1a7fda5a9adaea7d9de7db9dbc825d928affaf0cd97cb317ec1f4e9824b512014a5db51c29fcd104cead2eeccd112d37f534ab6bc1bb58e7343ca1b9967de29cedf02bd4ded78eafe9af1bb365b5c865ebd941b7f384cb35eae8745ca568ab863d32fecf51f0272703b4199fbfd97764a2828d7e5e534b69eee2bc4e9d6512288e1a1fbbcde43ecbcf4b870877ebf29a4e63537dd2e30609625cd59f7950ecb994fc44c7ccd97118973d07e54ae0645e699bea65852f50abf229c4037af3afd3ee6a37ef35e57b34661b2bf8af870d0fd15964a7fbd4ab3490289d04914a26bd19eadf112cb9bca245345f7239ea6a65f64f525a1b08aec9fb2e86e972ad4d7ab5e5815be39dbce88ded0fd32e2cae4ef1c3332d5d0537c1fad63bef3be09379c8aee61fb777a8afaf16c5dd915e3))
(br 159
(pk 8 21 0xdecd7aeecb5bf6aa4fa1503355a4f5669c9f4063e9a664fc708dab49e8e4766bf2c46695eafecb01b4ed1c393f01a4b83beaf596a0aee664a494696d67c669cb4ba8a6cad3969692e097f9aff5258693f7ac343b658093f6592d17019c8dfa7710fc85a6cb55a582ebf2947ce60937cff37daf3992c06fb6d524399f96875fed73a9a5eb7ae9e18fb1d6b9a2694fe3d0dce69f3a896cb7660a16a7dde1fbb268e5becd20f9cc87eb1de1292ef54919d22bd62505f5ce6d7b7dfebfe3)
(pk 8 33 0x419f9b5438949b521582a4ba157a71095149bbfcd0acdc693b9f66922b69f7705db51a75d05637ae19ceeb0a8f761b6be6b5afa855ea33fb85e337dd7f22905d7d512c17e68960bb1b6bd90963a198e112c8a758667faf1ae7e2a19ebc7712c3acf1b5d734896332387b92a89427be33f6bcfeb5df796133369a521d8f7da1582875eb349d6bb5a9b8e7542b94158fce2fa92391f82b7d492920d05389a433cd1193f7b8e46626bb6f0e2e7c8eee7085a6f9f92c19968767f0cc66d6bc545ecb3350dbe711bd0ccc1d19a909724d7c67ef58af25f4e7ac3332f5cfc8e0572fd995488e8f8e55d96711a3244a1569dab99a71b51dceb6384dbd0c33f56aa6e73b6f86f3f4507edf0ebdc3fca274ef7aca2ecbc88a6f92c337d09)))
(pk 9 25 0xde671bf287519be3369c225e757be0b85b323f8f36b37b2730eb946e0dffec5c1666b6adc63ee6e70a6c332fee5b520cde9b6bc77179cdefb4865465417399ef9a8240c6f47a89b4bf6d0adfe9bf7c223569238af1f8cd95af28bfc123b8e14dd9d3788ea45db79f536ff7b805ffa3dc83436580cfc67421ff383fce9a4b5284563dfd49b8b1bd3b09dab8d1ccee66ff8c669754d9eefb6d0199f2e37a1cdc6f65c6f863a394dcce702391d0fc4eca89df2f0dd32d2331d7942b9637cdc2aa223896ea312d457091c8ac753b99d0185634e693b32848761f8e8ee9b9bd189823312a77338769f6d3dd8d6c83fba8d445ce8c5fe35636746675990ee160fe1aa6c996223b85d446351d88a2b16f59322b7de4ef34723aff9ad373988e4b0558a88771f9cca728a6e6d57090edfccd0ec578b9fd1e81d47b41223a1a7dea3bed451c35265899c1f05daf7f9cc5e090e8ccfcde0ebbfbfcce5117e69bb825ee312751716a3bf925)))))
(br 125
(br 115
(pk 8 28 0xcf1a71e514b0ea17fd1dd1191d53ccfa1974248b7d118cc0f240fc77be252fd36dd2ee3822668c46070f19efaa6a7ca36c1d176dfff48448ee737c92e91188cfe88d6b1f0d80c92605fe25396591fae939f1db1f7aa92c72d9fcd847740ee7f2630f35118353fd6a93795ab1447b67d0761d1e67afca2ea63eb550b2e9f4db197ec2dd2366a06ffe8d93af598e815327fb5af97dc7fbaada15321d7963839177e6a94c78354aca53625019d6fbbcdef075741dbe03935ce63812defa2914ad03f488b5a1e14dd0d79c89ad58e37f3b3d4a24c3d8e6f55)
(br 157
(pk 6 23 0x4f88f16bd2a8cce4a737d37154eeff62a65ce52ae8df3535eff5e9474ac1e049ab9cff3bf648726f324a59afd493e7f9a96aced85b0defdcf28a7cd)
(br 87
(pk 9 31 0x10cb406014d6b30ddfeda0dfd9350dc0e62b7c125bd3b6976ec81cd10dccf751304713bf86bdbcd566ecb56cd0dde7874cf2288e581b165385c2d5f4669acd9744712b4ee676532770cb6bf1552d76dbb226b34373581c8efc73ca038ee75635d3372ce67b3eafcdf1e3a96dcd543511ea9b71d943a8609115ea2c0e231adb007fef700fa77323decea550dcb7afdaa1231ebfcd686936a9f4bb2b1cef5d921c78de6a2bd0a37b5f91bd0aea03721cf29dc35478e77e1b9d4777fa561723c947303a3ceccc89d22d983a269bee712a659e63cd89b8d5aafb2bd0a228642b7b1c1b9dcd116b1c6a1bdb727145a905b4573169a9d4ef6f3ea3c06ca2211462d958ca0f7e3eb3cb6aa3be5a941cbfa1fccbdbca159bed7a6c1269dcd52c471294bc805630dcb6de697f81d9aba66233148f46557dd9d4dca4cd1a09e3d988cee35630f)
(pk 8 29 0x6f4de2edf6f8513456f3c6b22931bf55b406e4174d895d9432952974c71e615aa9363b94580d1f2674ec686a51bd48e66c131a870a5990d7dec5253566833c9ada6f63b923acc6f493aa1bcbb28f23ecc26e582e9b314e76ca9677458e59e7fc39339aa39e43c379d516bd6d5dadb2ce651c6f6b33c171dc4ebb2a54dacca20f66df869039349f7329c12bb9412c79bccc29cdee477049188f3b999459aba0f55))))
(br 120
(br 122
(br 188
(pk 7 19 0x47452940ce2d203790bd1466f5669e4d4b46938997c815959bbd58a30a8d1e86b3e232d7f8d4742b562ff5d6507b345a9cdeb0ada3a19371195e85ea4adeae27fa8a1954eb2d0de165452a2c9114c4ae86f7deaa4af)
(pk 9 30 0x571df29575ad34466e765b2e5714b9475b49ce5e5787a8a15976cd7adc42f1565d56511c555d4bb8508f1e6b4ddf6533ca6485575fd2b23ea2478bc1f73a6e03b9a28229794fbe151a95a64eb5fd1e7706aa9ae556ad77d43b81c07693b2d594a6fa65ea68fadce555fc8f51750fbbe5a7f34db3d4ba16228f969551ee77f81dae483537739d6bfae96bd46a3de0eed81b415e7becd68c8477a81cf82b9ef47eec16cd90d65a3c06854dcab7d94d882a0606c7bd9b21e39d4a3e1dae9a41e8f4ddec4508e3ba7d24a57393e31e7714cdfc459b9e615759a295bc116215356751e112390618adcb429965ade38c914998c454cb75d94920cee3f9242a358bdbc16774ac2b95fe5b627dab877350ae68d1cea5e4de0b079246fa9324c8d359ceae01a9592daeb359d295eb0e8fa6a7f5ea959061dd77fcb6b5ab18bd5743dfe83bd0858ded65dc945cbb3e27ed915a40b4651771069a57f0189ae73883d9d33cb61a47295ea7ae6c28de997a83d6dfe62d2d9616ab7c88966cbd37575a3))
(br 162
(br 127
(pk 5 19 0x3a23acccf651d10d96d4d9d63bb5cef1aee8faba95f4a64e73ad7eacfd4f5073499d0f)
(br 151
(pk 7 20 0x33dabb62867118e366444b48b3eb6ac596f2f57f751f7148f46d8a0bcfade54ade787f6ad4d0ebd69f5da496e58ae99135d99b976334fa6ee608f2b139d988c68aef69a43a9f0f21de66c990da67975d8a6927dcdd923eccceb79361ecb3ec5ff5c8d8e75345366fab507ccb051b75c3ccbd9a9b207da4db1e73627e6d65e9)
(pk 9 24 0x31d1634882e334b989a073f1af1e07ca1fb5c2e19cdaccd733fa4592af523b35753709df222fbb04afe866926e2fc715abd59c1fe642f0dcd37dce336b9a6d99df72dc39659a6f966daecc5967e4de4df3976672f6b95e451b6ccdf6bba9f8bf8bd97b3e92b952d32571a36cb61f19d067f409cba6de400df74cc59d68d0eb77632f8dd45b3f20ccf3ee45bd3a9962ccb9ae70fe648bbb2cccf361f9fd87b4fb5d3166ad5943faded11f4b9f7aba19a53f9f779b8cbb18488ad8bfa4a9767119b343337cde2d5e4fc7f6195cd25de50ccbccbae1532f25cdf430f9770ae626c8f673aebaed0e35f2978171d7699ad91e3321e65be43b470becca753245db5d8aa308e3c55d21556a5a84e88cb53e98dd4caae334c997e992e4cfa9668323b119c6d6700c87666711c8557bb3ef364474eb15353e5a5e99f1976d91975d9177536c5a5a9a2f05c620747aeb39a4453e5a12155d95c2a1738ac846c463b7c8227ddd8b4b28a7cd25a8563990e90c343fb351703a56597bec7f50f)))
(br 154
(pk 8 27 0x5bcacb4cb68543f23aedf7059e8ad8168337dce5e86856b68c11f1e5b132dfd16d8cd81f8d10366bee7d45caa198da51f14792ef2c4cce718a319b6fa8652bb48d4d19b5d6c3b0e9cee9668f73996558a32bf4df47d74a50d8e8f3eb9d67b5eab66d1d8340ea6150a87a28cc3bd2399d2ef7cb7958b786fb16bb1dce528f4c8cc3a8b792339b2cde32c66cac6dcdc1fb9c90fd6667a498b6dea52992db78deb68c0e4d91adb15ea5dcde99baa5)
(br 158
(pk 8 27 0x3b9eb284a844dd3b8bfb16b888f79266da4631ed5abbf772e8d48de88cb1c0b11ef7957c6346cd3e7383556a1d6bdb402a4b914dfcb348ad66c5934b12e1ffdc22661fcd7918f41a506d2eec89ff9659afeb4879b0a91eb87e6645ed692ada58d47a22c537d360fafe336b9678ee990534a6c6692ea45adacb23b131d74d94b24d0c536ad449b27ddcbd95967967d37906770af2a52ca7d19af5ce26e6854ab3e89a8fa15e59d45b2e9f158f4da59b20af3b5d978d5c866f2f4cfd76c4148e2af5a7d8cfaf3d1b650aeb2de1fe682e4dc786b66bfd34b3106a468f3a650c0edbea6586abb6d24d11579651be3cf7fcf0d4deae452db48de37fbeca2b663accf6537a3dce5dc8a0b5a7a949a594f5b33d6169aa5)
(br 199
(pk 0 0 0x0)
(br 166
(pk 8 24 0xc4890d27efed77f9bc1891d9d5fdce9b8685664ca7749d735b56ae6b95e9a0699f5cd48bcb62ba9f6ad2462661a91cde5dab8bc3fff017c14ff2c6623b2a9188c46a452d5d113f54b00a26964e771df6b8471dd7f59fac854f8561ad76932cb53a6da33c66282be36dcb69622c42f592efa5c1fe5a49ab5ccb52658acd256d8a6a64de1a773388e65cb668d42c35293132fed77ea18a16ecbdfb4c85e470d91d2e7e830ef5d66bcb144856310b0aace9a316d1a79f53683b37673edeb3e15338eeae1e7923c6bf5deb57cb0bef5f6f53d6d86f2f6f91e7707f97660e879a4221fd1e6f4cdd35e8aa5)
(pk 9 27 0x8f4cb6b49f7705dfe96bfcce70292cb0de6b42169f9a4d7ff8b366e7150e6d15c26971e9c0bfc33d732e442bb468ebc2ab4cb8cb65d695764cece0444d137e7f0a867cecd6f36d9b1334d7b5d89cdeb37c3a59350173f9fb631152b8eb6ff205c666970b1640f7fd13a0922950a9d136c7acc6a2f7dca6c45b5e95d88d44746e4bbd615df6c7b2155102ffc3a1e7f857b66f0e05ca711bf3a59238de16f2cd268a1b3135328fba0575b2a532d2cacfee15b850ec45a23aeaf4a6e7344e626a9b1607ea58470147dad54b00a3d117f94cb6bddaa68796d7a53399abd62b511cceff3e8d5f71375cd71a8ec358d9972f1163cb63a3999f481e07f1561b6ad8ae97f8cdae37c5b3495f39f93bb65b1d83fc932fc8c62e1fdd224cfea6f792b9f6093fcb5fabfaf4e64785c1d67888aeb4d6da65db3d7fc57f5996eb13a0de5f97948a69328786a63952d297af483aa69bcd15b65b33d57a8fbaa5)))))))
(br 115
(br 158
(br 127
(pk 6 20 0x1d607b32ee2f3ad42159c57e9a6d71d613a0a5d980f0b754835524d0fd17ab01c2b79e759c5abbf33cfa5509a1fdef83a28f76f78fbd997549ee0ede17a4b96f39ce070b)
(pk 9 31 0xff06a9d8c4b51bc5aa1f4f6669c9a333ff5c2db307509245bfe536ec8c37525d8753e2f1af92cd8e039adf9967b8356a96c14553ecb628442f3f87bb2db47424097d2884574cc75e32eb5e633566aff5cd5accf78503aeb5506467d156b99e6a93a092ecaca2cd07ae396bde06ceafde3d3d538e9c199facc0e7ba1def8acc9965a8932f1b120a430af4eb22909d20a0eb48c553e2f2cd9707c126a449e72c4d630fd74cdef947ee113fc2575af19b2e9f39099b56affd76cf599d199f91cd587e872768b4972ca2e6ab3c22def7156b566bee35e7006d06dac463a70f5a26974fc781751d99bdd6071c978832a7bea6117bb180f96cd739cf1ffe39f68d359ad23e85cb298ef7273b2f18b5188e3c8f5997b12cd9a33236bdce8f1300f056960950b1a14b3689a966758fe4a28564e2cb918bde455ab2672cbf6bb2c9581cb2c4358f1d7fe096ac5dc15eb71526bbfd6cb79c62b627663765594d9a8f35c4cd792f76108b65cba576976ec639bcb244b34cd7682a1f5c8f7265fcf534cb2f62c69f2d55))
(br 109
(pk 8 27 0x498783e6d1d3ac4d658cc0e71747739be47954bf05a8588bc3a66f102fdc5bfe2a96f39f7b59f96da60ba3519550f5fa5dcd345a1cdeb60b6bccf638cd7bdfe12079ce8cd449869a6332ee6fb9c6bf705eb579e5b741f4d9de093dcbb511359a6fbec374f8ccff2f18b5f1e31672cd548f6b3fc7b87ecd1dfa5b6ad95fe9d699c67551d6f61b9192f1d78e6d638d0f01ec43b5d0dcce927b3937c637eaecaa0b389add2e850716918d61e6a5be7d50e22b3acf08c6328f9f4bba8526cb27d42710b5a6d6997ac070f18bd858d6335d303b0dafd73a0a9b65aa8f65534b460adbe7f614095b4f97e1ad6dec2599aa4677dd7dc5e353eb1a1426b7b2c7585b5a87f2e8781e698390b8e07aa86bcea5)
(br 172
(br 53
(pk 8 28 0x59a1d977bea96251793ad715432d06eb51d62a6968cc2bf3ee6910f6bd965103805379aa3f6fb9c660d91a66f3f055ce8c8f76f3f9fc2760a39caa82edd51eec7632ac3826b2dce11829faf7a908852e73f334d93b5352b01b4ec61f8df3469f6aedaf115ef337ef65d8cf6d591878cd19c140ed5431e9eec2116304b2ed7bee66b5ecbadb336b1f49cb135ea52f7eaaec54126886e7f5afa729389060fb1c530a1aab517a7039c58e09c361fc311a7f2cbf92031288d84bb3d392ff19bee935)
(br 60
(pk 8 27 0x17719effe23626bdbe0d511899877a56c79cc7ae73e68eb20c8e2d2effb093ed78bc1e1d9a93e4776c70e2c673bddbd4a39e147a625a1a7b6d0cc948c35fb1b2076f73d8a5da250713e335da6f5cfbfdaa8620dff2d39b331cb53ec7ebdc3eed15427df2c1d08cf2388e146a45acd8e351ea84d30ed768547c1b9b323df9c7b9983eefb56b9cbba1c6b0f542d45ddee759bd7e2d56a3ee71b43df50baa6ab473feed427d1a91856851aba68f9a6bb6d4b22b322d926a998df165feac85b028d3c67110fab0cd5f7c44bed8db54a3ed4afe8c46a07a7)
(pk 9 23 0x32c26b7c3b23599cedeb02475ad4a2312add11c6b575a0aa50a4eb626f9f5aa861da7c8cb7ec19b1295febadb8c51310f2853fe6821fdebc377f8dff7b1669f4aa0f73f62a687646832979c926a28b35af37d74c642d09c4a5fe63c72869a3ddaf629c506758a366428dc1ec4a158117bef639c72c471a20f351a2d0a3b7a94feb1437369ee467d658243717ff9af77b5cc462352683a1e5d942c6b5ab357680f34627bf381ea206abf755b4c569fd3899e86036acddfee177dbd239f5efbb56e933d38546040ce26f1a0fc1e328fa14620f25368dc259f3fcbc9f0c40c6a310a4a0d068acfccf66a7ccc63438bc979c03bb1becd922d351be3783ae8d54a39d1b6ea8620ec6311a9252bd9740e2399a669f2945eaa3adfe71179b457a4a51aaed74cba6d32ff3452c333d0e21e6cb7bf7709d7dccc53aba78b)))
(pk 9 23 0x1746ba5bfc5a9d617dd15049eb359c452dd356d23cef7bb790a274d6a7b1834789dd5b30e78552b68dcbad390a1ae9ffdb4f70ce765bfdb4d78c46352cd4a0f8fc3fa3cc2d32e8166aff6d5a7f93fddcd1875cba66308254437c6a33616d6a9d62748e14b0aaa0beedb47bff8cca25a461de7da974e69b1cfea8455f74f96dd0b54b8c5db3968454a2521f4e1e1790f8fa4bb29865d6223317b0da1e23a3d1f33855eeecdee707f5d30374b358d8e252ea955429d50a5172f34e6a5a553ac856dc70589d528abf71e770e481e5537c55222686a0fd5232e938a1437633aca226d3a6749455ce6f11d9a623413a835ef316396b5e92ff6d4f775ad4da8cbbeb36a66316fb38f625511d68c9f4bbb1cde4d1a82325ba74a8b5a889f73acfc878e1fe7425268a3ae02a1f74dfda51179acfa8f1119b5d543f23367aa11dbcc66a3463352944e84eb134c1a6623b31fcfb1d6da38beeaba4bb99e74c384ce92a6aa950cdfa7098b))))
(br 160
(br 75
(br 127
(pk 8 25 0xaf6fce919de8fb6b182b576d4fa18aea3b91d9c4ec8e4d32b7a07654de7147d0da222b9d9e70243b65167ff91eb3bd66e457ba8b3450cdf1ebb1caa824bf79379dc39ba37978cff2ecbfc0e4d1e980ef083fa329a7e140645e3e79758ee3f2179c57a1286fcba2f048eebfbfceb7650a678cf37d543355c5843b8bbe7591586efe674caec932d6eaa5acc72a3bee1fb9dcc731b8c2de3983a2f282ab999f15aaff3b202a368f08a121d316abbefbd98ee86e711c41a3d32cf4ff48c2da713ac2b1dde57ab30f)
(pk 9 26 0x7ff4874d9985eed39ccd8c2defb135373bc67ba1d2d49468f299cd3e2f05f75cb4e1bb1afe8b2ccb3d25b272d3cd9248e6a50aa9d3b42e86b92ea7f2b5929f69d8c3708fd28b186ec45bd35433a55455a963a4d63c23d9df8ce72929b4f8bd86c7e8f0dd8c7fb7d9bee7771666b52c61bf8cfc8b394112f7fa9fc1733d36ff47aec12bfa4accbb8da1c9459a2f58745e6f2cba4ae20cbf87405494fee41172bfa4824ab4da7f5d99af4731f741791c52fee611239334dce053fdd47ad0fc3b4dbc99eb35ea6e0b4953412732d5fe7c73b4396dbf8a856ec330d2d2155dbc4774964478a5db34faa966e927d674e15add1b9dc0274fd566ecc592a15617486e2c9e6fd668ce98d87bdfae9859a8f3bc8f3d0b0451f743ab34f9dce9599cf4e0e8c2b45ea961ba7d0c4739ba4d41d01dd92cafe6747874b7a59729c3f1dc3643a8d94f744d7ac470591ed0f))
(pk 9 28 0x2ccb30eee4a5ca749aa65a58a74e183678dbd233e9dce8da1524a82fd3894aafe8e92a153f9b095efb54aa0794ee7da34d399e4d12b4cc28951b6a99ebbefb874a51ec2112770b0ee2ad982d8cba8a17afcd5645285584a2077ddaaca8c8944d2d459742dce9ba3edad3b79b4cc3fe48f51f8a7f53e1dd199e51077a95bdd911e77bf150eb91bc2437a95ce75b2928a5395514a679ceafd22369ccc16128cf3b91e5e2ae92393e1dfa6cc2396677590cf69d4ae70382ca2332c88f32748e9c66f294592d0bc5338a563ff0494cfbd3b4b5d86e152ccf8e518a5926a2942ac2090588e594c99e350f0d455b5a7738ae07458ad99666c20dcc733951dbcee6dec9d6e74f977145d049cd84bd8c2f39238e41cba3bb4fa594410aa5ba096fff2e9fec25528a3c4d99024da770b118793e6a11d87ea3e6c75d9a2c6decb1af5ce51cda54ae0b257942b2fc8e0901e67a46f330173a59ba416333ad3e0dde57a867ebb6d34ee91a87a48992b95aa0d66584571f9bebb3fada8b62acd198bce69c2a7e5e9d33ed2cfe9a4a77905ae9a8cc1bb92ed841db1c90c25a6ad3af45ab2334674f39a786cb7e45aa8bb612ea329b4ec68b6fcd))
(br 119
(pk 0 0 0x0)
(br 105
(br 159
(pk 8 27 0x17f3799cd5f586e4c89b2ca46366795308a1928cf8cb3723130be974c5ce15b6bd2bafe7d698c2576a8df6f5efd6c37629c8aeba6a4578b0d0ec2ace034f892ae29616299dcef4c54268c5fcae9d1f2645743a4d1f794fdf878d387be88f9f86b794c160c4de5369ee97773984bfb60f47d4a7de40aefca3b3a8b47cbb9f44d1fcca1c17aa184e664a49430ba895a707b5619ae6f2fe0ad5d3e6f129ced97f0f7ac6759059aee45f8c52e23256af42189fb2e7f15c7efa16ae472a634e318b199c941b878ae2d4a70d0dd66cd681daccfeb54c4d2b4a6b6457c6720ec940fa7577c34c73e14b086f24d7d38626f17b089525dd57a6fc791e1337f5b5ad746d8a6f94de7e35ea7da7e9)
(br 103
(br 122
(pk 5 15 0x1a49dc3415fe05bdd9615babec6234ce05f935d175708cccaacb7fa9f393fa458549)
(br 171
(br 175
(pk 7 15 0x2d9ee72679d50ecb84ef41bbad76993696f1919caf576755d2675c45e5c9ab9ce13aeb6d5f7928bbe4a6f3e9c4eb05f93a462de9eeb35716ada8f715eeabc08afd39187bde9c50b96b3b673928b341f93f)
(pk 9 32 0x6b83fbd828bc0abd328de43f9596c7ec51a2b996f6147be9c7faae71ba60b35cb03779658145dd4570feda0cd720e1875e725083b6cb3577ae665d0a3e95d176ad2b431fd943f18ce4ce1fdde5542ab9eef2e8e34b3ec8bbeaf7e2dc295d161acaaf15cb33f75155e11bc7ea14add911e9de4ea0d9945264afce7de57bac2bc68e59981393ded8afba01c58e72b00df4fc855545c959cccf7475fb9d77d5cbfd59177596df79814030d3386e5dcf09ed1745a287b9fb183dd93acc190aeb7a1e137b5657f39e5d64a5d31aceded40f0bda00626fbf29bcea306f9dc299eb36d457abed0adab792fdf45f87a280777d2b15c06958566f45e9c57e739c2c3f8602c3d67d93890a4a5e9472bc16ecafcfaf2eb69826559cca6f26720abdbb2f0cc1a2ded1295ec36933f0321ba9a6d38bdd2e0b3d0b550a1b5d95171df66785b55d0a3857a29fb2a1dddc57daa199c3fcc8fbcaf3f5ef6ad0fb20fedb569343e7329783f752524dd673966aed35a1161fb40795f6b2f1a183f5a6d5d1157b67f46d0f36aba0c42e3252fee4f629a6f966afb403bd3d8af8d946e15ef554725e2ded3de9))
(pk 6 21 0x1fa9d09cc9edf782e734ac160781e5bc53fb33ac86759a4e5b5ca6981f1b26d541d6443c1739b9c943f5ea643754b4ad1b3ac2b05df8364ae697652b6505d1b28bfcffe9d737cde33)))
(pk 8 29 0x7c5b365dbcafc8b5dc8f2a8ab766dcbaef86e7b16af54e879f96dda9d01a157af207bd9d61bf781e5bfbe1ce2232157b768f0d0dcf72a9ef28a4bd88990f2b82e537648794a22f4939a9c1a5bdb961df6f6a2d722d59194a7bf9f434cfd26588b8f65b17acce1b8f7630f14e7d31592ef6a7229d6fa422b65ffe5f8553f9b2df4cf8a73aaead9ccb6c4ce4b666fb5dce33)))
(pk 9 28 0x36a713f57b1ce5373094e0b0c0876152bd840d99c61252ea984c7ae6ee4c7a729cd47f53f9a255883096b8bd6c9843b1e9cf49d9d55e834dd6bca6921d7ac17753e96ccdaeda82cec80b6f92c26af9e131863c7572679b55b250bfa4ee1a5eb5b3b8af7ba3e3a85a14756133a4876d38e4bd8ca7ca15630f26c51cda7e8f28b1458a9fd16d8e51bcc4c18c495b50a27ddd6e31a2ecb191fb5c825dab6260b3947eb4cb42875ea6c9d8951ef719daf4dca23b81c3b39e9256d39788f7b8bcb2a134a6e8db6a3b96f1878cb16a12b534a6e3d4953d9869cdf1626314b6e8bcda916b9749b6c1363039a9ab16f4fbe3ecdc6f63251efaa6d457b1db0eceb52479bd9e22fb2fba15aa676e8e073e9d255d2e67a364ad473eedf6623e562dbef64cf0b826cc8d66c6392e4b374de9665b3f2f62c1733c1e57e51ee6f4c83ce046a7d3d173b192b03fbe9b8942c039bd1e0f1ac2894a47a725a0b74bb2c263675767b82d436418c189a256bee94ba38e4fdf7d74ad6ca6dce1fcc8cb759e2d8f1cd9994bcdeeaa5))))))))
(br 134
(br 127
(br 136
(br 161
(pk 7 25 0x6bbd62af2a960f629bc03b0630609b14affebcf5f8f78b67f01ebe9d3b73d7fe43784133d3e168b9df7b45d8b0fdae3fa196feee745c5ab7f25bbf7f8f7d41d1376f5ce6455b8d444a6f3f2c39ed69)
(pk 9 28 0x5e0f35c1ec726790eed3d6dccb8933ba48d6c65118eb9eccb33f37cb62287b798fd9106bbf845ae61cd6ec743dab84ef2ba3cf45f6938cc4a24cf3d41e7a1e93df924caa774be24b84d69a2c657497d91afedca6e9134fa5f97cef0f4934b1a14bf276b95df7b479eb33bcd2351eb2c8d8d762f4f1b232a78ab452f95d9d62acc4f5832fb78b5d7eb1a5d3ce1ef1797cc66720c6a6973cfe929f7dc788f5f07b18bfeb4d89ae79303ade2a67b9df6df00c07b2ed4f89c3a3f60fb5a8be02bf77b6e72ed9cfdde48f4fb8f32e8fc678421b09c3fa93bcdf276438b8a49a784b31323e9efbc9fd0ccfefad0a76ef847e9b6b826ef1a99ed304e4fd4dab652e73499c8347b1918773d4322b1ccf152b9bd25f774670beed3e92576d1a83c2f329dc17fd8e9f627e75a33bd134407b3c544ebb5b8054fa4b49b43bcfa4ddc488a276745a83e695d598b5f4bfd9221f768d45e6d33e3127f09a66f39ae99cbf0339e18e324bfaec48e67843e6323625244e093acd25f153eacdd3f724ad91b6e746743fe41d0bf9d1abe11a6df6cef5d0ffdf1a3ce3d7a60ac4fd4b7634953ff))
(br 157
(pk 8 27 0x23c01d07b44f6389e9ab6cba3c7b7449a2e3659cff663bf2d9ae7c5e1fb7df763ec876e737d748379e2215fb3fa33c787596d509949f63731cf41f5b350a9740efb8bd3e276a9a6d68f7fb9932959f5ce9bb2eb6fbb54e6f3d7efb37d3e1c5153c9614dd6bcb6df03b557e5d69b2e5d2f4ffa9747dc72ba3c3fff13f91e6d6779b41d8a6713c965239cac07a79ebd46a2af201db178c671dad507dea528c99d4e94c2b1ebc824f38ebdfff84da1b8bd1e861365a7c7a2af2b6cf)
(br 115
(br 161
(pk 8 24 0x6f69b9ceab73ee375d2fa64eb6b51c4f2b7d51a889f8d3f4c0eb78fe030fe8469be9165bb5cfdaa2ec5fc200fe17dca6a8de3525a64060f739ac561ad177fb796e1536b7bf168b5957e82c2a85e5320338d99165a41889be35599eebf7dbee9945e19cf262ee5794f03b164917644cb776afde7eb8fadf1f43d6e38a7924d1353ee7553046dbfc6a6faddfe94d0fd303d7e7a34c751d96f680ca13d07fbde6f94d684ec5ff4f69d72c0fe3f22f4d66531e9ac6aff7b81e1baefda9)
(br 175
(pk 8 28 0x4ebe1bfbf750e9be12ee2681b22ee286959deb73c25f7922e6b43638b3efad50976f20534c67755ced7dd4c9e49c711c6fde4d35d2057a6785169e03499246774b0f772fed13adcf75f817e7d56593234f3a677eebf1a9e7ce225f2fc9cd7db845ef6c46271aa4addae493d1f57cd77ba2d7ed152024def856e40a1d7397dd5af7dc06784f86fcbc0898beb4444e09bdf3f1c57e272fdfa354ded37dcbed7947f245bdce7357c8897c06bf4993c5ffbd9e5)
(pk 9 33 0x6fbe1169bbb5c5d5bb5ff4729be35276f85168bc98b63259a2d2b863e1930f14d756ed76307a3286350fe8b819269e1bad97c1dd3d0a1176cd1d5af8d4cbf08e28b5fa9247e89a990fe85276fa738ace73f19d458771fd32d7ca3f7c2923523f49d89a6fb4cb32fa65f088d493e4c3f1dcd345ea9961a2e44086c3f931eb5abe1ca1ebac2b46488bff7279388b1a6bb9c5f733b1fa491faf7daa93228b24f0d8ce8fd2644cec2574e14ea86fd17c299cabded6a2ee4d329e8566fb9d9e09a445fca7513b78ea43098472978e76f8b1d7186e1dc3c52171f86fca9e09a5e35627e10de8db5ab5e44028fc236e9b20c3a275ce35624b4eb6c2f33bd61adbb186eb77bc5d97adb69a6865a1ba0ac4b5c1eb77dc7e5815054cb141f9d13af85be2906e770bc47293c1e7a09a276159e5ef33d6d053a80520513a3d6ac5c4f7e1be8fd545f9)))
(br 95
(pk 6 26 0x19e6f2fadd753686c77d9ee44a4ae6f7dde51649b5a48f71b9ccea5bdb633f0a626c7d91377c25a4789626869b2bb54fdf746cd26fff4971f7d6bf)
(br 87
(br 206
(pk 8 23 0x5b26453796047f7dc1a30546fb8bce61b88c4c8f9f1a25a44b77a223ff48fc617f9ea697eae7fbe14faed32450497d676d3c5a8f2856fb99ef27dd6f661b279f84b729c5329b3dccefb83eda7a5dc93e111ff195df8cf85d4b33539c55be0edb088ee8a652747d5fc49943a3eba1402c1406be09f9e53493ddf60e0be7307da53230b54ffc52d13d10cb0bf78ecbb630f8fa42a9b62fad9dcb75b0ad8c6a538b0370a5b3c657f4cabe8b039be95819fe37bfe6e351ced81cb31304c6ec665f4d267a61587f29a9a5ac6fbde4e38e9e4b)
(pk 8 26 0x344f77db699d251675430bc93ba4fdbb58f446e47fdcbf45118e8443b892fd5c236cd75f0962a5d5ffc3fe13ecc0fe4b0eb9d0c9ea44f2a35abb12115f7783abbe4c53fedcf70ab58d11b84b750d7ec92be1cf6adcbeb7ae0e599f7c96d03a2c07f3c2f7513e64b3933fd9d6c04c7af88cda46d507fcf2224df747d9afd3e853a99e0a31ccae657765e4dffe933fcd4b505036f73543ffd9249ea620fff6b2e6fb12d7a3c4f33db83b5a7fbdccea49a9b7ed3e2f83eea0df9c33ffa30df372bd2b581619177e45db17cee2367952d8a7d624cefb5d5b73a3c6a463b85695acc0cb71d63ac1df0a3286e72783ebf76a0a6f995ee7df663b92b0300d9f60cf28b5d03b9c4d1dd2687aa4b13))
(pk 7 22 0xbf229e9a6e7517d6fe117c97943e92cd517c77a63b80d76756d07adb545be51ddfe83cced75f5d994adf701ef33dffc776f116de036ae7425f908b5f179196b9de50fe131d152b3e85fc7f4c6a6f32db32f9e9ba79fe6f7c2540f6755c25b5d7ecf))))))
(br 111
(br 102
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 82
(pk 0 0 0x0)
(br 62
(pk 7 18 0x1abe6d5937393c958196cfdf617ad910cf3bdf81c7b8b41deb2fa6dce623b8fe12cb7aa131527965266f3519e6f4ec9337c5c861c7ff2fdc2a49927f7430ff950e52292597faa039a8b53b45c3fd57f)
(br 57
(pk 8 25 0x8d6ffb188dad86c13b730dbccd41b3e23ba606aef5b9a070762e79a861ea86e7de5dc8b97e6a897eee7bad6ad32cb47e84a5605027d316ed3ea856ac0af35813cedf77de5286342d41bf736b1f3f089f5c48c8d38f964cf07d173546a1df71f8b57766a30d46e50b2bfa0fc681db0899d1f868d53207713c2fb93b13a2e529e218e84ecf6686b2b357299afa4ad3c5dccae2d512cee2d0d8b9aa1df21e06befaa3507cfb8e81c1e87425d7e7859d1c53dbc1fc772763aeaa2e6f278ea1ffee2747977cf3faafe45)
(br 81
(pk 2 1 0x1aa0f)
(br 197
(pk 2 1 0x66e3dd)
(br 189
(pk 8 27 0x343b9a5bcd1e57f84ef3b30dfdc3bf39f78b986e6c62c6ff7519d06d6e754ecd56f0dc6afdda24f0b7ca8cc76b6a5d1de0d1a4f6a8ff6e7d23ebba36c5286fd6baffca2599d4ecbb4fa6daf6287f40a16bce0fee965eb0fc74d43f20509e07957e4e39d77aa0327a7d1b0dd8a1fd97ee019a6fbb1b67ad056bc6a993dc9da2e62fb8757c5f9a875941c271c50aa10ee3427d5355bcf0afd267dca9b1f427ca674ef433fba3293ff8be0e7de2e13a4b0f13b5bb6afb10e3f630ddab47f3b6c1a6fbaa2dfb17d083eea94a65ce876efc062a5b2ef941ec5e485e670dd3ecb8a8c0bee379beabd)
(br 90
(pk 7 22 0x2d40e06e1ce25bfd124cd320503f996c3c5ad2f6887071fd424ac95dd0196dc5427e07fa101bfa13f9abf019c6ded46d79ea89926031c46afcee6aa1d420f5f9d603389440ef3b142f3ba5127256e72a4f04d6c0db6b4f08958f526539f7127dd4a1d51f59d03875f77393dfd0eeb72864d9a6961eff3dd7e752f0ab44d527cbeabd)
(br 42
(pk 6 22 0xfa3f1a8e2e8cfbfec36cd03afd74c3bdfa0bfee5f039f59ac48c983d5329522ecd151e9bb81d772e9a85e3fe71881e1c62066d526aa2f27ea4994ed43f4f)
(br 77
(pk 9 29 0x6b1aa8b877c95a0acb297ded58d145893c548b81efa033893c54d5284745532031394a146b57193559e04fabfe7f0e06d8c375099d3e33ab4625e302f21e92e701b128d8ab2e681323049777d89ee8b56d4c47efbe4cd507a33e78c6fc0bca267848761ebb188fffc540f1d0fe75531fe1f29a4ae99e1d4d93c1ffe3f6d8cceda92bad593c540e995fb9d9a9379ec498a2e3fc50d65e6ee0323278c0bec2d9787b12e8ecad5a4c0e30231c5068e8da1deaff87dda52471922f0e313aacf177035a464a98145b625d2db6ad62437289899ffc0e1fc49c513acb2ad769b2884ccf668aa7ca6ead30170f33d9a075db186efb03c8bb4d8b9c07b17faecd58287569757d263c2702692621baa5dcd30dcd542977da7101db79e60c65118bd89ba5dda07dbd50fe6789c7162ceafc1d073579c549ede5b26c0d83c4e61b6341406f5db3dd1eb4de6bea73)
(br 177
(pk 9 30 0x1775ba6dce6577dba847ac49d62773b56784a4604550a1ddc4693cd780de5739e763d633449e133543a8c54604f0ff9423b8191f35136035a2ae746d2b1810dc6b86c7599baa2d854393ccd522eef09c4fc16ff84d6e4adf5429f738bc6baaa60b56dd5508a80c1f53b50ea8bd86c371501b4ce27ff98c0877178c09f8d3da9053527c9995e49e355b3fcfcd17da6c1c274fac56561b2ee27675ce0758150973c2da9ab0ade06a323ea11ea6568a8bcce178ee27fb3c24ae4cff1361b019ebcd279051bb1f505a986cd30eb93bf4d54281b7d23e06b5ce39f28d06951ab1f3e80dce2a5dce20d858c8d55a16ac5933ebcb34545e7e33527aa6a38b2a15ab13a2e95b7835d50717eb4c06716adce2f2315622ee630e2ee9febf79f798b3acbb1c5e2a559ee67634f86efb05f8c80e530d657f91ed233708c0fa989ea371534ad0fd3c21b7dfb5355bcd30f)
(pk 9 34 0x3ca2144e993eb5468d4bb96e0e17bfc0e25a646a9b4f89d7d0e4f6283be55145c3f52b4e3ea05ce6f593efc13fd41f0d87ec4652175434558af59481b45db501ad279a4e79a0cad58cfa84b3a935f8d59a0fef29b45d0e3d47f45dfe937932b3ca734d251138ee29784a1651a65357c99ed5a3e3b9a50e854d89d3151c181cacd2768b94818f5ea8fefd6b1c54b67a89a363b9a5fe51c1292ef5945191b827f54f0fc744672ed43c328efa9e16d5bcc66a81b5a7145c9e1b9bcd273e732b35640fabbf94d5354bc8c4ea64cf095f98fa90a54ff1b9bcc36a4d5072876a4f07db479cdced316e27657950a1d69a6356fcd28713b3ade01bd51386e7101a1e322a65da93d7be786b364d66ee8c837147d095d358147a048aff9e762734c0dcbf79aa0d8fb4201bcdce809d52d4b70e527f437279c41b0a1f46afd4646049e7e38bc21773f031b7364c7ad6a32a7ea34dbd7f2b)))))))))))))
(br 125
(br 115
(br 106
(pk 5 14 0x22073afeec5478ee0319e077def7d9d790187add7e7dffcd595b566f)
(br 117
(pk 8 28 0x19429b6994309ba7fcd78d21f471c754e73ad3b068fe5b6f90cd452ca131e9f41c521a1e650d509f44d09ba4a6076a87f069adfa2d8be35efb184ffc1e353eb781bcefba6471ca52f08e76f14b54fc3532e949a9a13159feb66f3ea4dab1700effb6c4a4cff3fe2e488bffbb1edfaf89a67632d5d8cca277875ce53493c22febcbba647e69a4d2b45b2b12cf148068695e5272fc5d9f1c7fd89b621db136349a9af4defa78e267099d61d2981c6627630ddd2bf7b8b6ca5bfe523575)
(pk 8 24 0x39d75fe414de6a0771aa3ca2e2857de7cdf6ac4e1dcfcf75f8d196d8d46bd5cb86ffb9f7b65b3f23c0cf0877bf79e8c222fdbc23197fbee8dfe8f50c7d5b81dfe1d1ec796f2b22c8ee9750a0735068d5957c1a0943499457e4e1e3fd75ad40ede3ff21aadcff3fcd43f15db4794426f56ddf45bd56f87fd1c6f07355944cf73fefcb6eb0e36fec356e889ae2473b7d8d5eb3b8dfe5a695bc97456ce86ea8ee784bfa13579cbf4edab1437efa5fa92859e353126f7b8307e4ceb78bbbc2353e8de9dafdab33c4ee713b5232dfa46e73e84c69e62f0a655f9493b9343215fe354aee981e5fb79a6d59f56e1a7f9dc6a933dc1b5a6503597ca5b6d7e78517499b5499e49fa638fbea687e2633cd4f38d3c318d07bfd6cd4bbb69443acae703afd1e4fe9)))
(pk 7 31 0xbb8cbfe2671636757e466f8ced2b18f97fd261e26cd1103b1beca6a6a566f8268e2cd65fbcdfa269f9f4caba8b2337ce26b9905c6258e6993b4dd33e7545a4e2fcda3669288ccbf08c0ca44ee763875d934ccf5357e7ed529866e615a4cdf47a6cee137cc379de075d5d9d4beec874e7fe7d05d365113fc262bffa4e9871ab0e8f07b2ce9f84fac53ad891f90e7735))
(br 117
(br 115
(br 155
(pk 9 26 0x1af151e84c1eba9b1385e27e75ef0cc71da5a6732f75ae133aa9d6bc4ffe6ab3ccababf991fe2aef3457bccf5122f5e8d989699d76a75ae13ff2e8e2c4683c126bd7ceb8a6283d7bc7a67b7c7517d758913fd7e7e34dab6ae68cd8b3ab2c98e26f653a8fc2ff2270fe679f72f9166f471e516e2525dc06a68565f3abc25d65150ac31f8894a4efd0b5445e0f112f94a6c0141e6213ff32d7eea3f0d3512a4149cdef235f2cff0d92f37c266b8fe698894b87f97349b37c99f59e99aff13bc93a5b2a113bda2f31669445abc84ee88dff9bc12f5bcb35af6b83e3aa8b298adf09c8f98d6a40a65e53796c9d1a0d037dc95f3837c834f49f338a9e4ff3466ea8ecca31f37e18eabfc7acbbb0a336be312f911e17dc3fcd32df8a84dd4cd2fc9bbdd665790b406276dafd0ccf35e77f39321e38911a8667e5b50938d09ca8665fc5c1a079a66aee09eda90560379669e8beea68f44e689cff799e137be5dd0e56f7)
(br 159
(pk 8 22 0x17ec6bbb643671322b7633fb0abfefd2c8e22efef5b68b34269395bdf06adf988bc65fc3751f76daa5a751c64a90781a844d2cbccbb916cd9245a96a8de3f97eb4bf75257264f07e1b2fd0d264e3389c8bd57def7df695949e774e20f06c09e9137f6d7235d3bc372d07718f471992fc4ff766bd37bed6388b238837e62cbffd638838d1233022d946d60f5f27c4322bb923a3ffc5b5e3d2981c59bf16517260e938cec49e0f6317f6d24a5a589d6ed41a272eea6cb365709126b01aedaa2209b557ca613e33343a53630f310f41d7ef7)
(br 171
(pk 9 30 0xd42527134b8db616e6469bd7cc7aa7dc2e06e59f837ebca46bc99c9a0e0537e5dd81b6de4a6132c9bc436fbc24b63f09a5667678e21a9e933ef3ef092f99e4f294cae855e313d4db36a2679d8e3ab16637543187e8d1c471071c7c9fa4d9a29da9f7bc25b1c434fefd26479d78ff7e0ff186bd6a748b53fe45dfeb204c9587f7b9f965eb5f165d49b1bf6f69bd26d562a2ef797bf5e2ffac831be122644d44bdece4994234b6e97bd4c440d7beb9e7fcb62dbdf8c5ef52ea5353f9fd79e688f4a6091a2eabaf5bdf218980b8dc47ecdacf604f2b6159bd26d594ee33afdeeb7790c53f2235f16bab1ba4bcfb1325a21b1df9635f72ee3ae2d76c51de3dc7f072e910adfe0dc64667db7be5b33fde33cbcea45ceafbd64a83fb345a5eba1e2e947ef270431aa69bcfa2700d7729da73e5db7def7c2b509196dffaa3ac34672619b547a67739e149df89333c6177b65feaa842b0ac994ba820da21b8b376c5da35ed917debf2fd1bdf07fd51e99ca6c693710fd126ed17c1deb5d0f2fc9933cbe3313b9c6aecbbf9f3)
(br 62
(pk 5 13 0x2facba9bccf45c54a11deeb0c869ebf1d7180cf70fefb)
(br 175
(pk 9 29 0x272f813a3670aafc4d3ef989827920ffddc6707a84d547e42f2328afd9597e06dd446c4c44a324d3a3a292ef59b5d46612433ae320af2e265cbe34d6aed7e9de71f4c09c35ef27b56030d4c80daf7b6a03934ace2b22334ba9b2bb3a80c9d8c0b69e405da5f6b1b2e6b07b81354e25f1c0ba8de4e15a57e679eacf33dddb5ba099a5cef0dc7a4392c6d5bd131b68e3ce3f4901ef37ddca66703cf770ad761335ea80c6aa8412eb0cd5270ebf31eb29f5ab356641a82b8b6abf06d080da64f09d48eabf09c598c538652719586bba07117913673bb643ccebf19e49b41e2701afd436d7c608d0d8244d1980c4c34c2e26b1455942b01a56e7f339d94547e15b56c6ebf79e6672784f2da236f915628bcfa930efa44794832d1c7a3ed1340e45b78a895edf32864b3475eac998b8eb7d22c9ccde71c5cfb51f495e5bf4da9f9eb26434de333e93cb4a51627b8b9d957eb544fb6184e1a35e570cfae75900dced53ea2d423022b26c8c3c2c90c07af9587447964ae7f1672e36ebfc969e61f8c432cf993b45856c616c30ad1742cb7518bb7a479bde79c5d0cea9b50dfdb)
(pk 8 25 0x32b341fe0adafb3771f8d2927a19759b173c2136bacddbf7857176cb6a6780d262d0e93efb23b65e2edb2a635eb49e8b0ef90bca267298741da1bbf18ae90e9975c9b1b9e15fbfd79da5a0e17cba1bdefda3dd693c5fda80ca526bf3d03df54457f365ee946ca2ba4617c5b6836d91aa5eb65f7ae7a26886ed62e8f4265dca62acd01a1b5d25ca58a2ac883fafed21b593b49f98ca5f0317f7a4d7e5127))))))
(br 155
(pk 8 22 0x8925bec52789c7b361d8fbe28fbc64525c337787e45990f8c5bc2a4595bd6d6abae705e93ac44ef59ad70b5ed6a2f331af9c1ffe3ca2b9efc3f3cada18af7d1629e12fdde4dde9d65401b577a75ff806a3e685413ff5b2d178241eba5fca5fa730dca5ba14dce209c9a56fb997fcca6611e8e0ba6cbd6f994ebcd06c9be1fdaafbdf9fb5a8379f5c7b8f7fb630d2db1bc99dae095d09a6e5215ff079ac567fa7a4a1b2a882eccd4589fe5f0ad9c03c607a8e22346499abfda6f11eb8766b4365f3)
(pk 9 33 0x1649c07e60f94a2caffe2c8537fbcd8dd79b2e43bf6d4d939d114ba8e79bb2fa92e3cf6f49febbb536b1def14c6c8bcc6757784e1f074762778e8a12ebde717986ab24effba526d7b157e662fd924d0eac41c27316ba6cb7d2070f3b28a6f9d218ff999157e0737dcca9ff9400eef5f86b1c5f0dce2687596924dd9d948dabfe7e0a9b5bf21f991b2c2b2cff84e3b0a87c2b60df7b2b796ca1f31fbef04d8b49d8ddc984e66688076dd25b3f168ec86eabd2ab06156f1fe63dafbcce544d8b0264591606f4ca7b47a5a269549ac18c5bc3c3350bef738fd1692591a3789f286aa433b4513afd94a55dab9a2b8bf6f2baf43d765229c5a780e99d5e7b1b29151ae13dd7ab643b4fa4bed97271356c0e2f48b1a2762ff0ed3eb64f37549cd74a8807d8e6866ed310f3be2cfe99d9442ab40f1d716a11eb566467bf42af7377279c43fca66ddf9152ccd749be07291789a1a09d72a0143a712886b321ac327812fa22e5379ffe4bf1ab54ef3f6b079b6a8b13a6fb4f738bee1e62bf4d6336f5f)))
(br 157
(pk 8 26 0x3bb6b18f41762dd4f83d8c6a4cc45e3d7ddae8cafd16cf2dc3977355493dab39d165436db1ddf45eb7ff036dc9e522a59738ee1bad9a8b21d28b9c3527b3c349c2ff21aadbfdced77d8f5f7791cff73c3b734d7bfc1ebfc5923759677478f0c58cff238df847344f940ef946a451ed5bfd0eceafc1fd163438db5fb5d4917e785ab180f6d3c67cc8d39597e8b862fe2fee00ceeffe706b0ff44e72d9a93c9c8cf93144fa1b09d3b94c5e676b8256e79ba0f89d87eaf77627901afd2bcd3f)
(br 97
(br 167
(pk 7 28 0xd768bec5ed58273f27c321403861a93297de785aab4daa14c0a3ae7c2267a33ee4f8d6a9c4c5465b21aa61fff8cf4583c644f6d43f8b5b7dceb139536a430f67c8d1e67969dcf7792321b169303be8552b22e19e51e6867a789cfaf37e5f4ad1ed589a784a40de6bdf4650d605425cf7674fa3a27154b2e9e63613b6feeda83a2a0e66c59e75e3e876fcf29e1d77e776f)
(br 91
(pk 5 19 0xcf414b4feac0a7a24f7ad8d8a1d46db5ae750cf3ba303bfd9a27)
(pk 9 31 0x7e6d6323ff153fdf465ff9af221b8035f232f278a8d2efee5135e3bdb8777fbeda63acff45916f11bfdeb3eeb810debc0c543a923f27b54bed70d678758f8384ced181f5b5d6e6f00dee37f99d4c37f734d8df78a116be959d7ff34ba67907632379bed8afbf383b82756c369917cfc9efb89c54bbb54e26999e6f7fe2451c8ceee72aca5c3a1333b5ebf7fd1ec533c716f1bf5c1ab45fb71f7ad5c2d6a8f3e9d4d30effa23d62bfe4cff49a326f8b003857ac9e51cfa3029bdaa1a47e8dffe993bb5c88872b3efdc7fb89bdf7f215cd11ffe1c7fe2c7a4f797d8883916c57f92b3f378df6df70ac6d420dffefbedb8837cb37121684de643604b8853bbfdad5ce4f7ddab2fb34dff7a328638fa64993d0fdf78422ff01938785aa3516136b889d52b13807533f478f3d55b7be26a847dfbc862622793f15ff1f4d33cc6a56277979e22a13029efbef3022dc4813430d91f9a1fa1d1573a12e5fb0bfede6b9fedff73fc8cfab7cd7584361f9e17d886ce2688d632328a361ddd645a56fa2f93d9e62fe887728a98d32859fe5f7378ebcd1683ed4a10f0b4c1dc546cac0dbec26f7df793df71c0a50a935e1df018eb260d7fb5486cd522fa071817913acdd)))
(br 92
(br 167
(pk 8 22 0x1afddc7eb722a14ac873d29a2c713b90e8c87236d2b0d628f4a6ff5d3ee1abe8b219df3a33c9c46d4c170e9a3e0ef97c0e1be413ba6069c50def82ba10ea2e8b1e89de59f44b8a20568c69741d74c1b1736c311ff974f487627dc6783f918938e2df1921ce2a14290ff706f929f4cf37e29930c4429f989830d098bc0efbebfed9ac2ee620ef8bd6f92dde5a3860e2dfe8c57c873d3c8c51f3e81c06cfd6a2c356b74709b7eff41d9e83b6d795f6f16ebbc3cd)
(br 84
(pk 5 19 0x85fbdf68f2ee3f7399e27674342b0ee0d98a64a477a763589d3252eb01b6d86f3)
(pk 9 29 0x23e63efad8913bc8c5484435bc620e310ec26702697494fecbff8347ebe113fd19a5d3be5f0d4f81d126d7d927d6639a35c0effdab70ed3ecb912f73d65dfd88d49a8d704b44453fa7cdf3133a66973d165c891aa77f189d9b719a5c8c3b7da6c776743b9f85a939fe2d7c8e7256bbbdf3462230e16a6a22e27637ed8c726c8fd0eb028cae989de664c49bc6a8927f237db6a15efa3e8c8fd259d5214a1fd323368d0ed7cfb7ad8e1ad14c6f2d3ef9dff5ef1a8777d186cd4eefb4a6bb4d874c173eec4ef6bccecbdefbfe1346c97c351d17ac8f3f73ee6a5dcfa5f0fd4a05069acff8744d4c902a3234efda25c36b4c69f93ee6bffe9861b59ff30db7e286a5a6b2fbc8ff9ce747e8c59e0eb7d6e22e1abfcdf179a6581717d47d6471e745a64c671158dfe4ff459da9f3b92b47c0377ec5e191f191f8b46b38b79431931169a7e47ec6eb1a07aea925952678684c35277e643bcd262e09c794c5bf6298b1feb7c8b5ac1c1ac30398add1eda13b623f75a85f78eb1590ade7967630b664ea2efeb35b182ffe2ee751662ec63f4ade50da6233a8f5f6da3f177159f4ba7163af9d4e6dd)))
(pk 8 23 0x6d1fdfa27f4bd9d3d395bdf3cecbe7bc35f82495b79b4e2ea3bbef1399e50f901ca5605871c4ce9339b9b2b03162fd7f5f71391a15162a996333c2b738d0a9f78b138180e3bb9de4cf4f86afd3c1a758cd676844d7bed58fe43ff5f8a5d4a199334a5e76285499e773ec9cdb60507c0d099eff2eff73344e063ddb51dc379ccdf2634f43ad1196d1a8736950a4753c8c9770ef9f70c1a32436fd14aee916531e83bc9e4ef1a9b41cbe5b4f6bbef07d884f29f94286b799d08a87ef4999ed633a3532135f89cde4f086e4c5dfc94a1d68e246468aa4c9e53e9834de527d5f80d26f28b43e687747c3a5f7e8afcde4ad493fdf2fd0ef7ce2531dc7d8b13c30f))))))))
(br 127
(br 154
(pk 8 26 0x8ce65fdfef7d669e32a2d3cdfb77d83e7f83f1869a7be12343958794f138799e9bb5d7659a38f0fb47765e3197bc9bcbb077f9efe391eff130bd9e65271bc3f9963e526527018278e8fd4f7d8cc24fecb07c4d14cab717b91c976731e9fc7f9cc3c9fe0a0f9c88bef897688d9d4d7d94d8c74c637746fb7fb2407b3ace534dc9eb705822e54f04a3c454c8f1fdeb1329434e99f407f84b7d74935debff32ee66714b3a4bb48547df0b5c9e831feed496f8b7672df6bfdf09bc9c39824ded747dda6976cb7a69ba49854d2f0d1daf853720d6e5247b28182585864297a9a34468fad1e6bdbbef09a78d1b372338ce68dbbd6cb91f3712a9aff47ada5bffa4afe6dba2289a35f)
(br 166
(pk 9 30 0x263cde39b7105b77fdfa47adf2bee7adae82adcce82f33fc2ceb9cd28f253a39a48bc84ab73c2de26845145fda3a136fd04749ebf6412a3d25d6d6ebeec83dce3b0b48b5ed7179a41f949c46c8dfb14cb0576e3e8463c4ece9ae7b7e4faece896da5cbf7a21effa73b4401dd1aa0cbf72448066bade334bd6b37c26baedf5e9827fc5bb19c9691169ead912688ec6b9107b15fff72dd1e5bebafa78d212b949179699c4711ebf94bbedf17fb21ab4c33acfca6fdc20b48f9d765dee71ce1d25b32cd94126fe28efb703baffe35d6e697dafe744cafa5fe3cfb7a2925fe7c8bb4735cb524eac135fdf69f723942afed77dbb22a0b11c4a923b2ec26f59e8a49f47aff6d7d8476959b885e132d5f03f5b949c30a25d927b9d0aa4bf874830f18977ac9bd98bfd9152914ab8124a65bd12bcad53ece4712215f7cab78b8fd8d3e92fb47c88be852393b4acca4e17c8e9934d6fad44e8d5fe088d6d984d35ba93ffe10f6ccbf32dba798fe45374b695e2813b1f524a795b8eb27932dc065dd26991fb1de4cf6f96e0e93be109444bbb1c06ffb613ad8d9256df79e7f5)
(br 200
(pk 4 9 0x9c7ee5bfd4fbecb4ae6943)
(br 122
(pk 7 21 0xcb3fd5c670b02e185e470b477ea0a53dfe98979f6669437dd3a65e677a997c9bd7f15c1d248a865b0a8f7f88e5ddd912bc9964c556652038e77feae3d3d67ad0c8bfd1e9e4dcce2bfac8a86d15f0762f5bb158fd01f2d7ec48aed265d0894c4fddb722ee860f129c47a0b9f)
(br 174
(pk 8 34 0xecbd66f8d2222cd267fbf8769d337c20c1f3eee9df9fcdf0ec4e7255db9ced811b74f9f32f5c9e448af3cab65dae7d33df089ceb399e137d1f0f5d7fa13ad96c3e8903db5de2d6597f449e89e34f2dd20f65d0ce6baff524e5e89d2ce27c7acb22ad5d7acfa1fde7b2e759be67493517e5b2241606019cff855ffb6fc0a3d13fedeac0b7853d2444ffa67f7c7471dbc83e6f00c9d0cca7bcab6d34bb5ce5253e3d8f1c80d4c65d3c3b6bd74e644a4b2ce77be1d47a4a99d667a6996473df5364c295a5badc309dcfd27f8786aef09caae9be4a112fc8f275ab72f1be223d1ab5db5eb4f89cef1ff6e1e7f849cedace1add14d0f8f36bfd1eba3512fbe5bc904eb4450c9ef7dcebab72f01fb56fe7d49f0d7d4b796bf9123dfb)
(pk 8 21 0x3fd3cb5f09ccb39f7db2b5e6f9a51e677fa4339d6bfee8cbff5feba6ae0309b2874775b790d5a47ad5ecdfeb40347e6c94bb3fe5fe513a5fffa0f8835a79ff77934a789e5aff298cfff618d74ff84bcb67a35edc9fbbb41fc0eeee256e69bf96cb61ead2bd48d1f3ccaf59fc890affa6545287c9feb49eace1afd883b70717ef38eebf6b9d6bfadcd2c48fc67be17934adbfc75d900d1e9b8f4d2fbaff2914deda9926dcc9ccb3ffe11070c95b123f46dab22bfd664f29dfcd70bfd6cb221117fcb44c79bc3063d4dbfd6bb28cb52babf906ecbc8a9bc269e5fc6bfe7fcfe0e5fd1ecb6e2d625ae44a6e8f29aef0471529852516ff8cbf12e68e594c6d03f841322089257f88c29a253863d675f))))))
(br 119
(br 157
(pk 6 20 0xbf85a26c25c3f92bb2cd7d9a213275b21e939cc8919826fe8d88b1df0afcfb6c0e9f675ef8698477)
(br 122
(pk 8 30 0xca49db4907f0bc490621b7e893b1344abf445bf3365633334692bf524a89259d18b5271f0c7d41ebf94d36073999cd251090d28a7beff4a574ce324fa2a853381c1ed7e74b692af126ee7c7a14db11476a6a4d1eff5c893cd03bdf4fe8f8f4e417fe32a31d70a1a616d81defc5cf633a3c994299e0ff940fead78f47223f57b16597d6731c905d72d3ea6f129265ce97ea1457a9ff19bff667a9fe5df3a3b2bb88f0d9cf299d2cf29eca65937daf3398b5efd4937be151249272e3e16bb222533db5e62735b7c22fca66b3bfcfa163b3173372ae9869533a1ebe0bdae06357c22a8baec1677)
(br 117
(pk 7 24 0x1b683ce622bb7dafd258e074cefd75a28b2d3faf9ae974d8951b5fbecfa292a0f1fccd15289984bfe28a7632a33d947128294ec9cabeccad5886c4a7b28df9ff26ef8e2834647f977d9ab6fe04b39abbf49c6653b8a20e75bdf)
(br 186
(pk 4 7 0x1e9bc8dfe5a9f3963)
(pk 9 33 0x8b5cf53983445eb1cadd708a9ad7b5cee39fd944a696b6b1ca65198253fb3ad2349ccf9b434e55b6634ff8d234dd8245536513299fd43fd6a5fd66ec82cb2268afa6675f4f5959ae2ad6abf7a9946a569b289398922d6cfa271fca3f77f87989674af1399d68bd8e850d3fa5b3d1137b5c67bb1bdd65b0b19b34689a769cf28e970d46bbfb0d2b6d7c499cb67c36b16928afd36336bbfdebf70fd66350ff34b375bee73959f6771caf8d28335f2c0e650ecfbef8984794ecff9a6457b1aebe57b3a5b6917a4c66514799c0f1be66d214bf8f4260ab2efe1db5deab5ca3c850f5f5b2fb068482d1f799bba2e7a831336d273bdeb11d746c459b629beb30c72c7afd9d3ac3f47accc445b45a8aa6c5ff509ca2f515e3549bef35fe24f520af5ebebcd219b3a675bd67fe6246763f6288a87a33fc8ffa9d6f7d660f3481cd462728c4ed2a517a9fd08c699fe85684ffe00f2db40dbdf4fe2a873fb77de665b4732e2e392fb65b4282dfe8aa32ba67f4b51743a4e7c5a628f1996daf96ff1e9dc94352fee6623366c889120257fca7d2243dfe5fd0acb0c59efd152ff268ba3e7fadabd74c94cbf7c65bf8d4e6ff6bc8a671795e8f75e3)))))
(br 117
(pk 9 27 0x4e0c76ddf9af3049feaf09c3c662bafaecff465b02335797f669662e07a2518af0717fdf2a9f73b2c06924598dd60e9c93bec128aad465fe5bc8f24e4e9e682a32731703d055f18ffcbfce7fab84e0639c9fa5ef81cf322c93bf992f7ff84ebe713acf3865f97826b3ac948cef32943379af8f9c2f33f481f3409f1afd6cf99a13a339c0d19039f867cd2907dd9a81686033e83d843311671bf3ffdf379894c35a688e329656d4f17cb46ff594aecda7faf58f082e1c9ff1955c95f661079dcff58d3f984ddd197be1d80c134f3973b2d25ec272db1a1e3288bd75febcfe72189a4c5b95929e7171187987fc07825d7e40983c9eef9fee78b7be20b96e779af8eb631fcda19bfe268d3e72c6a694bec864a61671e407fe8b0fe9e339962fa9705de641ff9698446f68eca222d78cdf61d5dad8386ee8c33c64363b38dde3209a79e78396c68bdbbc4599d1fd826465b4f723bccec26d07fbe3772de3f36219dc58c1e53798b7160601e39e6fc79fdf264992a198d6d3c860e13d7fdf352fce526fb30a2d3e032ef68941e77f5)
(br 122
(pk 8 21 0x16e6fbed6044b0a0d59c6745c9f6ef596f665245ee92b6880714914fb63456ffe930d10b6d1eff215bf2df66532a7f97292089fe451f9b1785294ac857b3fd2503ca64c25bf3353b33c8f7fa677d8d79c9392018072b3fa931a2659c0dbd6d5809035229b306a15676c0330222e450a9e7ad2b931feadba6891e673fd2d1a44add8af9ce592173437c807c5e1574c9e92f2ff5f81b5994b7a30a93c1df3b2c736e1a7716f0c0e355341efb1dcc57665ad795b7de06c4a934293c071f)
(br 112
(pk 9 22 0x38765ba7c3ac481f69445a5eff7fa93214e71aba5d3e4e0d6566fa9d0fee71e9fe890ad3f6dfee31afb57c29b71f18ed8457f2c3c27fa4cbc2030ec37ced3f9456d77c0289d378563d1d8996c959970a9f148187fda09f69129f6970ac5bcb4784df6c68f83d3e7a00c9ffd1e16f1aebe66db93b09f1acc33fb4c8f0a9328799d478e8be2b5b5a1d6b75b5a0198f39a247cf577df3b3770ad3f74c1313b0307988f4dde4d189f392981b33a9a5bdac663b795dd1afef809156acca097a6bf37f128f2cf7f18bfd2e5bb7724fec33afdd1a62dc6dad58bc544e15a3272e87e81fb6c076b6dcfe431128d197fa1e16db9feb94667cff47e1e2e1caf88c1cc51e67eb96f972148c3c2642bff34df535ebdafb18e331dd3214c4461e15938ff4abfa33bfd13b7717c8cf4d7318797bd9f665afacde7bd6626f1ea2e77)
(pk 9 29 0x20ed9493c2787cad965b1a1ab12e4da46be0c081a4c349c77075f622d187b1b3c63bd93d3227499a6cb216fce7c9f607f8546ff3e84ff0a44a64ab65dbbfdf71ae30dcd1a2a6adb35f60e63079ef5c7dd0d3f8c5e723bb1c0e1bce63921129d5ba15eb62bededef8bc3a0d1107eb34f5fa4cde851ef4fe1ac717bd87b12f304d6e892ecf8c41ea207adf196eb41f3e092897cc7353e7a22a558ce7f17a9ad7452c365f77ac09688f5891d629bb1793d0d123111e72ffdf0458d1286f7cb43a1b277fd844c2a7f7bec701a1f9db11889a63d3d1432d4fa9a7df8deb66bcd897d8ef6233673cd6def99cf6c7241b9635d76f5b15ce0f99f69ae5d67b719beca20e2d112e7c4bfd0746c9ce0efb0ecdace92272cedcd7c659e591a3dc85ac57decba3c69e7b153fce5bfb312983b1338127edd968f8c64c120f3be5)))))))))),
(br 117
(br 143
(br 115
(br 134
(br 154
(pk 8 29 0x3375e0a5eb2bf402223ae74cbb4ec5bf58fe45888df7bc1cdf1176ee917b029eb8c9749c274f177fd0546525c9e6fa310c4ee737c3526eb2dc5dfd09d066785dd3af5ff9053ccced75d0bbec1f299bc8d644e8dcac3389ffcf42324ddf5bede79be22e933ed1be1214ddf8994a570a6d8a676ad9a07332f794eff8788b86d57a6134641945d04090fda8ce00be60f6d048cc9e0bf23c97b2a4c4e4dddb3)
(br 98
(br 121
(pk 6 16 0x77a4ad8c1acd4e8d63a3d2d038096bdbda5bcb85e074107ceb2984c7a996d9b116668c071a8243a3d2d5346e5b6d0f0b35a528b739a9ac3de9434927)
(br 111
(pk 8 22 0x209aa426ac778b6862ed6ac627032f4cd6645e3ee8157e89d4ad9e0e9b6644ef3019251a768d85eda1f26d1b07c5e2862ef4d7ca5c3a53631ef381d9277a0b6c3a1379e414258c8c4e0f46f69aa545e0fa0c6495bd3299a67d6ab9f2905ac509a28d83e469f178f43709af82417f20f3bb2bb65f29722f3e4cfe8a0a360f8fead1de6ac6220f2e9789cd70c276f392221b8d51715630789ce207c150b54d56b93)
(br 180
(pk 6 13 0x5fba357db559a4ac5efb926789c0cb4cb6c6097d84c1fe40c966fd265cef207afa48fbbdf0c6bd78ce2e2f83c162f93)
(br 101
(pk 7 28 0x32bcfd66794de7a0afb0713bf74ab09b1536b647bc893fa41a6fd663f365a09561327b2ffe5de93cc8db0f816edb091e7fe8ba7df68c43f5a6412c61339d82df67a156cb1ef1109b2f6c0e462b01c6e4d874bc257e7fe1f1a9b41316fce5682bcfd7a2cd78ac37224da06be012f958c5ed57fc983a559426acd6b)
(pk 9 28 0x2f81032066497dfe4aff44899928e4cb3754d54ec95f38a80c4d2565f4f8a8adf7357a39e6de27085958a1bb5e9937c5fab05ebb2b0050f8897bd7cdf5c24adbcef075742619b4be2afa2f89c54a64c6db647c09567f4ddc068693087ebef8b932d32db1bbd962f2f949ab43cb161561d8bb56cd7f97dac21fa79d9b4cbab0c80cdd094b34e2c549a43a105f0d8cef4c9adfecbf48252c32be27b56604679a64e2d9ce19e97036bbe4f3773cedad5f74cbef05886c607cc9d87781f6f901e95cc916d66d86f3077dceb62d5e62b0cfa67bd66eef22744e69ac09991833f3fb9e645b5e5814b213cfef20d0886e2e53033aa1cf2b7fc333c8b977e76ff7dcf3867e8aac1f24a33c8790c75d1dabda0b219090d6ca9ce9d96d7c0b956da1bb1b562ad6d5f4c5596ee977fc9fb840e6f98e9d22dac1399a2d7474b6be23f279d521b1c9159360e93819928bbd37de5f9371)))))
(pk 9 26 0xcf2504d1d65e2759c566c69fc9e1c0a9a82165383d24422d522b00c2b8c89e159ef057ef9e884c8b8b805a4d67b6560909a089c226f8bf9853240e7f5b5f734701a322127832cacd5984cf7c1b45de6ddc3fd2626a0acbc5b56684de68b884564f3d3cca7c8f38cbc84defa2cce8bb3504cf1e9682f544fb629fb00f16164bf2505a51343701bfe569973bee678a1b66765f020389a931a80ef786aef8b24864bdfe98f4b6435beff99d80d8d7c0874dd25ef932d9d5977ec123595a9126f78cdb61ac5a7ddef7c263bcf770bff44ff4497bf14592201c11e99e213814bde075d33d66225bb02136549a569f418c8ffdaa7c0dac0a7806fbacc5407b6e217d65f6fb9f7926db63814decd8b89c6d40e1be56e3f709dd6d290293cfaa101b2bd339f345f59cc92427b6ca5482064bef0889ac5f5b65071a91703139e9e6acf9845c1e329d31ef413d36d3d2936479fdce053289af4ec083fbccd4139ac9b34cf10ea975f72d81a4d7c0874cd60f2f81c929f35a9d46d2607f4c71459aafd248fe276685c3)))
(br 122
(br 151
(pk 7 17 0xe19305ef8a88ff9acb303749761e52497f837cd6c5518175506b91265f4d14293299278ce9a0aa6925ac06557483ce754e74f0685e7ad1c93f449ea6fb114f8bee4ce27aa89d8d5f30f2a86a6cf34704ca2aa939c6af773793c86c70dd32bca6c02b6e91107b9cbe7207dd0b)
(br 109
(pk 8 19 0x4cbd9cea595a5109199300d85ecc46de4648cd4b643c5ed65f124beebff13b331e88d69674d1a4641a8c462b4937b4b9613b4640dea926ccde3026ab47209a9272b2c766a8d4e59aca5a02384d522e1d94f241e35669ff32b65d8acff5bd2949679435c9e7f317704f33332d325fff24c04d6384e556118c089d7de215fa7f4a3b54b46b6a17ecc2b38c6470b3c496b03bfcbeb60f654ca3246485261645c93714f)
(pk 9 28 0x86b37dcaba3afd33c5a7110f3b6a654f0d754b36f2ece270967e60d15c13142ca435fef5a7d95195b713fa3d5d8e16a8f395a93d6167fb79feceb30a5c5ac4fdb05ad92117710d629be08a5182f344f6d6e8711df1765a336cce4f599beba6b237fb907d8d86cd6ab2c02468cb2aced99c1e52f7c4407e22914d9bd871b6e9039c9699d05666f9183d7554ff08a1b5d361d0d739bc83fe05f2c8cfbc3de6521107eacf3092ede7742a096595db01fdf49bac79c99ac4ee1925276616a3526aa18fe435b11dd1d8dfa10a6ff109a253265611c9fbe49cb2e859e67a17adb9056539f1188ee819fe34c1d26cb4fa793e8296ecca75d9bed78cccef313d1808c5465599a0638b37cc03cb1d6b438f999ee8e29eaa29a641667b2c0213338cd6c24010f5f)))
(br 118
(br 154
(pk 7 19 0x77ba39d6675d3fc6e093c8cc8b9c25e63aa8ef1dfe5be04c676c13d27f8256dd2d584eec79ff3a46682826036cf3764146e68e496fbeca60e5d5b74924960faeefd0dfbb6549720c7ac61b896c55d4d9e7fc3cff46c708e881cfa015766fb35aa4f19eb9ab748c09134a6bb9e337dc9c9900ffe43fba64df2b6947fcace137c441ed5139cf5903e07b3)
(br 162
(pk 8 23 0x1aa378174dc5dd1c9c1b9ac712d8c3dba26eeb199c0283e0b9be8db35afb4275de903b06564dbbc5ef2f5d63336bc958bdaf924d99aceda468da4af8332fc9c56972311224e76b851b00a0b8459c7080426c712cd60fb14dadf492f9dc6bc715f0fe679b295a546c021362bec45aee90e838ab0ab4f710ccbf8e04bac1b54c71d9e4dec70706beb2977f34388d2f805aa4f6d5db5c33cd03b2a935f1db)
(br 186
(pk 9 29 0xfb975e11e9776bc2c4e2fe95428c8d785f3ae98f08e760e73dd35225817eb14fed8cbb538ff2f94729c2dac6f933ee2729e2e20df76f6958cbc169913a84d6d77cec5978454e78f0e5638cc09bc33f8b28142fb32566a29c556cca3b2561619f4b838195b0dc3b29d7e18be0b6adb5ae1bae8830ed9ad8df65231c57d2e59cd23269726a141d5012b2b31ab1d19277c1c548ccfecacd50ffa7380cb1a842615cacfafb9c51986525b19b15ef819ff179c216671d5beef7df6ab37c5c4af572629071a5a08d4a38cc3717a4e56160be5669b68894d944d5c2990485e6a0b0acfaa76a85eb6dbe4272df93020bf4b3b837636f8630ced0ac6a2f1ea4d198a25b9c5e1b8a7d79744b46dbe73b28ed55f256d58ee096a97c66dad6341d81d76410b032f7daa93525d4ecff4e10be0f1735eab39d8bece1c2c5415d3c62219b5b343f977e4770bbbe778e55aecd781f68be4b22f74c7088dad0c05e57ae2365f5447b532e68e301d75066b8966b9d311ff22e0b9ff0ca56b8d4df5d04919677619fd8e11bf9a227fafb194cbc1b)
(pk 8 33 0x498e7ea904cd958ee72734419c1fb0cc4ca1785e98330cd36294c0e4609d66ca75965f738848e7fd80705b4d17f8cdaeba712709bec19e301b2bedb4b2077dd76fd3bcab6bc74fbe9d05bd37be0c89a7d738a7369b466824e717a63de6b93064a416c6fb4645f5468fbc134dfebb6294c0ef4db48c059a107eecd863f8222ccf5af5c29fd2b820766c36d0bd3daa8c87d0cdc42e6f00a22067ee13a244e82c0eca26a65aacd1a351ae68ebee816035227834f5a58d57682cd6ab4a0b461ff322f5d65d5805f651da53eb55d2da04b9c62e5fb62315639e4cb7c1304261b8df07319a97c71026086b8cc715bed7e81ccc682da5f22973890c82ff934e981e0b94b81344e2d54fe2249e381e3711f39ad6c867bc687a0155605f2c020e8c31150956dbf677))))
(br 110
(br 154
(pk 6 21 0x332ce30ccbc266fa7c0edabb79e8b803590f31f284d8649b473e9760f04d98b7a5f12e92c32ddc17f94a1b1ae9190939da81e097ff9)
(pk 9 27 0x16c930875ee8e26c5975d26fc73ef271c43c0bf7cdb262f1b8c93130fe27c564a03edb4a71696cb458bcb62e1d96c1e5ada3df2bb1a22f639dc220235ed7111989edaea6db4c72655a2e18dd37bcc78e33b66b036632731de1128c6f111356bb4e7c5a6b2acbc158ec8bbb18da6934cb6abf5172ec3cd7e4057767cef04da7a2b70c430de347bca62749bce3e30ec775d9b5da2509807fc12ee96bfd26be0704c1a6980ed8ee1099e865b1b8e59d34e70d2ee2134ccfca6b157322cbff4a73a93d6162fc9b18d31dc16e7653e99eb02871659805432965632704566da84b902895266fbffa42719ad979ac8d2bd58264637db1e9660e4d9796d4853258ac07862fb5e663158e73c689cd2e46f3cdf2ac3b29bfd262fc774b6c7e46f291293e4b436b94b89d045f6b498cde4b78cd5c8b423bb2f3903cdf6da6b5e2db6958e70b9be73d232c5f5c4daac4d62b6ae13304b8b83c4abe599483c1c559c9dcb32e9c5b285aa9378b53e891c49c663892c82868951711b63883d0505158a5cfa226f41594b6bd944a771afdb8ee81a2bf212c1a5dc76c2f52a18be1e5983b2867053638f90c5e9703432d794ca9c755))
(br 98
(br 154
(pk 7 23 0x1e1bed32198130c0d754d2a9485e8de79aeb619f4e30798d25e786e7207a30988ff8967dba5d67857ea56d71c2d5b654367269b2c0eff2a8cd9a03aced3c40e04dd2365b1d99323ac3d67e40f650b)
(br 166
(br 54
(pk 7 19 0x39cde95bcf29c16931340352da01e30862c53e41371de66412cdeb6d5bc8271e2e0fbeb75b5974eb19a09adcf355e5abca1b67c9f25bcf26fd6b02bdf2913fb60dd075c8a43de482d60f6ee3152eea4b562758d04becc8b9cf6b8ee0ff1)
(pk 9 25 0x654c842604cedd1cfa5f37a49c47fe329f399ef4c16ab267bee1601f8927c8d79a75b54b6a698b8cddc4d39e38f93acdf160f67d254d79d8db8d3267a3be3d10d97ca5abf7c210d2e4ed276dd178cc4effce765295f1a5d8cf810aa82176a97daed61af2cd46b20a779a3ac9da4f90e2c6d6164173e4cc610bcacd6cfea767fb77459ce069f0ee4b0257c5ff7c4592c063d4cb9d4e499bba91771b9f8e1984e0785b196e569fbf43b92c2d52c69f7d8f4df29707cb63a37f3ebcbf5264debde761a36d9aeee6382d43652cb73c921d721dc4b052c9a2760790f902ca4c5c716294ef8841212d545389af8425b4f8194ef293697164e25a92d7393acd7ff179257c776b1582f1dcbe92d61313bba0f9076966b5fe16a277e5744a6ae2daeff139c43c2d49dddf1c957ec829f6bdfebad77d8bce524be3d5385e5f7f9982b26e7c4e67bfd66d52582d64db41fef8d6e784b1e856cd7d956d812d4f245f159125503f349f255b5df1ecc9f717e6516d5031e326715df077d3e449272eb621135e5aacdcb17))
(pk 8 21 0x5b5a170756e9a458797d741159d0819dce2d549bdf410b4e7a452771135c59fe9bea10f6b88ccf93eef37c7083e8db2ce58a22be0efbabea5c8267b46db79a1076dd0cc882b0f1785f965d9fcbe00f2d349c0eb360f904b838e6bd16a68f5e7a9d66b2ecb1afb67c231b37cd63bcbd05e4b41c23a1f8c5fd79b6ed99a20b9be25bc47765d1b07c3a22d739d8cdf69f17c9)))
(pk 8 25 0xe42cbc454d62b2db5f61324aa847a4021b9057402dbfe154778cda6ee8cc70301682a9314678df798f949ffb12cbb6613ea8164b6cb619979544adb17219d6cd12bcf49bd65d258b616a45b83172d81b6ab3149d6b3bb234ec598391a4c5552c717fbe3577692da384f097470974bc66c62598c676d1936929338e29da9f70b863798f09746599be0b2ab2db5cc58b6470dd80416136312caada27102dd0f1480f74def2e979971c824e0105c32309797b))))))
(br 171
(br 145
(br 154
(pk 8 24 0x175f6f319ffc9bc44a53b6b54449c169b984ef8208f98dc270dfcf0948ca4447a33f584f4e8666682e5391fae8e799bf8f047ef3cfbda1b94a9df25d7dde80beb8ccaf63bcbd682130ae2c5d038486e5e95ff70c5da75c8138cd59eb0b0d3d163a190405161e182457482e4862627948fd7417ae1109b5d762527b560b30214fdb5d1672302559cc26826bc347e976fb7de727341c364105b2df78cfb1bdb)
(pk 9 32 0x35af6c0253499be238c3da759a254dd8a6582bada5a273ea914b9d8a7fd66a08f5e52606ebfd60d0cd4abccb498094c262da94f06b88fb6d1af1669be5379c66d410b3edca329d4fe3d04ae84d26251bd5e18158489f8fcf1af1fdb09b4a0e1b8a4af76670cc1a1175d1b791527f828f424eee0d46d288c3e7a304af093271ef4fe7a20f8e18233536688ba33d1c535c1c44da264fe3d673ec7dd7c61b803fe7dbcd3a22f3711fda7fbbf30268d0ca57cd5334d287bf7042653ca5df99e64cb4a7315fecd525bd707ea42629815fddb2a4f0ffc84865bde0bb70c4629f2d76735e6bf2cd707c0426ba22e4131fe26c5116b88d9dde3911b609f9825436b669d19a8c57fb15ed94ef3f78cd29a302fc88b5c55ff8cb6bd32ba0f9cdc88aedff6d5e3344c52e4ab04afb081acd1ca7e5bd))
(br 175
(br 118
(pk 8 26 0x5fcce87eb3bd32d29194e25278bfdd9bc132abd4e9a5e9ccb8c821a413bb4bce3bdebbb09cf784fbac232c313487755cf5a089dce1baebd86971d8fd7ddb50c4aba5ddaa0a61b65329d94ca54ae661351709ca773beeca77e3f92db4e7b5fd970981ba779da6732dd94e530731daf03aeb14cb0faecc602674dca6da2ad8ef2675d13c11dce109d7cf214bebc334a86eb63806f61a433d95e9315e7b33938e37607dd63ad02bc952c87ad7356af31ce899db526976d753a5b2bc15e5261703ebe5b2bb5321a858e272fbc82c1749e5cd)
(pk 9 27 0xda836ed7f628cdce5fd196c4ee275bd84f2362bdaeee866c2c711ab8c2a6157eb6294d8ee435dcfadcc234fd78c2cd63adca2dd386e235d29956b650cbbdac70dc168ce6d788968f4d5e9d8e668d21ab83d0bed7397fba4355db369768fcf08fcb09eb309dcd781de5374143bdd11b0804f6e411fad37bfb4ebea45f00b5c73b082dc96594bbcb63846e8e6f4613b8959c5e802d7a363e51119aece2064e4ab458957a86c7138f59da76d2106b68cedaab94e5dbda77d8e55b4e2613c57758ef863bb1c57294e638ee4ed3c113db574e104fca7ad2db51b5a59989e7bc166bd4ebd6cb66e2b2e22013ddb7939298da575b2f39a9df2d2ac7088465390ac4257dea78374e5ec33890f6a29639af2d866973d123068d1385b4a88d5c87b521e9cd3f9b77f10f4ece432c9e8b5da710c4e6654aeda94e0e3))
(br 151
(pk 7 22 0x13c7ad56d894a6fb5c26533b68bc3772078ab6fc10e4cebe8c55368d12985eb5b79d34411a9328e959bee8da82ba9e4e110b97f27f531e94edacb099f5e98d397d8e55d8ae72086b15be07e53397d1ad156471e645a5bd6cb78804e6c51f985e48911d8e672ac165a533841bab)
(br 121
(br 120
(pk 7 27 0xc7291fdd906fecb95a8048a6f884a5d052dfd8a76e95ae31c57bdf98847f9a6715455cd57208480ba7fde13e0a98236c7b66edc62a8385586061f6836dae1f2294c063473a7ace2c63553d99c7b033d16941f43bd2d)
(pk 9 29 0x1058e8b8945e5315e867d83e8d9c402cb6c331334ee65bd71e1071786e0dc3c6d078bcdf65bfd469fcaa878cd39e8db6e08658628ed71a19dc0a65b0663fbcfa5719d983b693f30f5a56734e066d537d07db53d113a0a86d38c1a363d7983f915b513adbef5d9738bca0ae0514a9a64d2df6074fe0f8894f68feec5b4607caf29b1a0a34d39ead08d5c0cdf7293b389477de43d280446a41f6ca6f2019fb08c2e4461f61ff35db4e5d9c505949db445032de35e8ad5b48b0ccce5ef345fca76bbcb6b18d2b8bc24460f93b1a367316eb8bc833bd8a070922e236d3db65b8663c588dddc2369eda6fa52b812b62520c5e20c1e5641635503d8ef4779557afa414bdc6f63dbcc46a6ecb613f9f383f5535f19e6f4db042604bd969377986b1c27930271bc916a519e7ce49b1d4c3d6ac7987dae71cd05c1b2b15df48d9ef039eb7b35cfcc7176cccd29688907cccaf60f415265379169fb09b57661228bca5caa07115b026367b3becc7fbaedab94f))
(br 109
(pk 9 28 0xce45b2802be2f33aac8c82e398d4c67ca6fb2da72bbcc3733994df453ad7a6557b9cb654f68268339de8984da7a5dc15eb06ebe37cbc41bb0ad0558309826be0376c42571e795543da31082c371da715fef0dc784457fa8f68b7a5c606bed1b1b288d3d0569e2c3ee2caf639969c16f317f4ac7e71953ef429fda0a384163d636d6733cd0bfedcd37dc98edaa70e116ca670a4c4710b29cc371cbe3fae4370cf69f75a6df3cf3cfc336552150b87fce45fec337997c81416199c275939b452f042b11ab8bc7138475b09b74e2874e3714cbf8e413fa3f0ad3c57837411a726117ad32b1c2b2b8f4f0ad8b7d6fb291c62cceda73315cca536117dc8febd8f7b5a7dae698e217d8f61e158e105de9944eda386cc3e199debd38aec0fb0a0a0f5999c8a076335)
(br 211
(pk 8 32 0x660faf62e5ef07298b67081da70dc266729e3ae13923656ac30b6db1c2572d8ab2e4994e91ab9565257ed06b882c22db3d068ace470976f623d386622e561d706e22be0d3ada74305b782bae3871c34a8ce5763875caf65cf66f69d0ef5cf9a1b734d14dce4a7a54f1041e5505186e7317a2c4433bb29b4e5bc66d672dfacdb9735e9d3cce139cd335ec8b9129e22dfa66afa56e7275989e286d9abf6520145b4ec6725fcd2efa3905f795e21b8403959971c330b9ef6a66872653ad5735970586eb82504f6b32513c5b2f95ce5374ad6667da569a37d4e35)
(pk 9 28 0x22e4117af45515fe611518d347da0d930cc8af66dda904db6d7b0c46bb0b0e55d68bb46e21995e2f53a0f9c584f34305a4df6612d787341a1233514e48cb471919cb2240e0103f426737a0ced82c341214b06a334ac228f7eb9ca455236dba07d9b4e88cdec58668ba9d3473bdc4778ceec455a5daf55d3c45d3d7564b67b04a6e738e15fe6411a6d633444ac74143cd37cf39b98de6256d19b760b8586b1dec671c316631e9b5182cce9baeef455210e12332de96c47cd5cf32bb191fd97ae443bb2d83c2ca43855e4196e5672c2297997768487a759b6f74e07b8d26bb4ef8244a23915941a8c0e5eae82416f69b8ff69c9869d34e2be69c985971c2b45d887e76db5264494d1704935536955ae7a23a29594c125937fed4eaf4be3cf6aecbe8c5f5209b6b90cc708e735684e3bbc1112999a663d04a6e53a75987ca8bea7)))))))
(br 99
(br 219
(br 127
(pk 8 23 0x1ee4c49dd635b0396c0ef65f4f04e6bf3923dde8be9bad9f5166b5ea489f4e2369cce1b8df07bd88ad89e0e38477357cd5e79fd9eb12d7a674dca468b5b918cb64c4b2f8e113c1c42bd45aa870a2e3b9f9681726ff6d58d6c93d7b56074f1513fc810db797be1597d3d564dc9e553d89f1c7f9ef286e277473e94cab6349498ee2aaf156f516085c416bd13f1cf6fbd3bc3744e8e12d739cf03a6e0fa844d059f49e7f89d2a9689673f29a749af81f65f31e16b391de18ff6ade6b28204bba381cd6cabd570ae3f82542f32eb9e50c313c167e1653e9e6b6d54c945503bfcf647)
(br 145
(pk 6 22 0x29f98689641a36f583e09431137ce53e6713c1df639732d01c6e5d4314fcd7c7fa3c66b)
(br 151
(pk 7 19 0x18e167cccac3fef253154f3864a1ff75966e867fb0954e44a51cdbb54f1e10acaea6b5692156d61ad07d8b95f94160f9be6762effbccd6d57da49849a8b13d5492444f79ed421256985f86091474f0256b296e713df439c97927b58d49f313abb638bcce9f38a2c020b1f94cc24f79384ff36abe472e825bbe6e76d4ae2127)
(br 109
(pk 8 25 0x713e0a124860b4e5f5eafd3da9d7997a9e7ac3cca27fe3ac127319a9d1feeb5358de65312ebd7eaccd327eb509ffe1bd1c56a0fd3c38487fceb45e39fe92a6a2960f8e11d1598249d01edf1c2e8e3f5fa7b2a4ca4a2dd1cd6b30d49b3b075d1c3a60b459c532bf4be0f1f9382ce21e558c202133d918f56d2594b653988db45e6709bed3e6f9b6495afad8cbe0999905de7fb93fe2cff41867d1ccef34463331d3c0e1dba388433c68b397d84fc70ddf60ca495d2794ff65a743859c385840cd3c1b79b68e55e27c9932f6fb0875499384998b0e78cf3331a0d396127c1ed39be1b94ce57f35671b)
(pk 9 28 0x57cad6d79be0eaf854cc8df389f94b17bc2a66bef0f75b14cec3e4f2c934b60e17c741d6ad4d91137c8fd8da0a258e107dfa4144bbb66b603afa9d738cc7e5920daf01d974fb69ed263646c6a6c8688e6f854bc2fcd17bdeb20c3e6765929934ca5dd0be3a6f86a9b223b360aad43593cbe076383d9a8de552e2781ca6922683a07345d1d8e6988a488ebec60f276cdda82f2b8e57c3a6bada25b372bbc2a1d79a1d14f15ee2a106eb6f62dc329bf45f258ce8d879af1ec2c2690a2e6bd3c2625a86f729e63a25c21ea32ac1d7b49b6590f81e136fd1a5d9257c26a66681fdab2b09944aae17b7518bcbee410dd76d8f94a65b2f31c74ceba2d923844b3982416bff18c4e81f9a7d7cece40ee732a36a97c7b66937fc86ae1d7d9376b2d95a43250665554632a4b2e9c31627)))))
(br 227
(pk 9 31 0x1cce4cd0f2324b357dd1d052d24978bf8e0eebc7e09d2fbd63d3bb9cec7e72b857bfc87c1d269dec524b356a4b9065f2ac377ad24f32f979cb1f943117f2d60ef4711bc81cfc1d2febd8a0e9e8b985eef6fb9c5a248844cd387af925acf5e68a8463a4f4305be86bc759abf053bf28bf740f92c8b223bcc7757e8966b369e78da72346c3cd7839cc2f9340e73959373966a85240e2bd7af649f34586e57ca35aec12eb09a76349237ad7098504d7e4ba92570dd0483436bcd62f46c1f2bfe04f743a729f11c12fb9221358d6aa2a8786e24b5c108e13a0fff35a302c70a182146aeb46531fcc028c25415535969ffe469bfd84ca1e39daa79dcd38d3de9f84c7182658b9d1c3df67f9d1c3dec3866e35bed5c38a7a181d54b842cbf7cc57013a721799690cae709171fa78f093a6e0b5922caef32d0dd8c4fce6d7fa3156553b8d6ff1783ee72d392f91b29e623b291c5c87a734efa69cae2757e939a73f0bdfef625c91ec5ff3651c909961918dfc6e73292c2127c7528be0f9a93ef314d3c823aff3ceec72a74125a3d071ac6efb3cd74888ef4731cffd75edcf)
(br 211
(br 159
(pk 5 11 0x1cf6b462be3151cf22722fb083baf1d39635d9844b35bd7a503b4ee7)
(br 96
(pk 7 23 0x799784ccfc86e2581f2a72c60d29b64f22f2534133a56bf4e58ffc52878b6661279f38e4a60e02c66708e9e4b7fe1d1cc1c471ee50e76dcf05e82df461c24f3b8e4476c5eff490dda734edf299a7689e616298d34e120f5f)
(pk 9 24 0x23799c9542b739840f3849e7fbb50692c613bb5e0cffc1feb50a09be238a8cca64d0887cd79c8e84fe4f21217d4af2ff0734a95af435ccd3bfcaa73945b7b73c8675b082f7282931c2770f7fe1dce505e595544b1c23d9e4cd944a3d0fe9e12f38577282c2278ae9c4f079eda779bece7a2f6a36b913deda7bd8b9b4e645b9eff79c6ab04f55e509427f23a25888ad981f0bcee5b5f1abf59188eff4a6c66b13a084ce7fe6d4cc758eeff2a2f9bfe473ca7fb9e7915b31cc54965b199cf35e73ffc55b5598d61225918e9904777f99c5f6b1521e53cc962373cb6373fdec41f304bec8b38566ca5f1792098ff071cc1042ebb66b17d54cbbd11dcd8cdadf2336bfd94f3a5309182c4a92ec50f04dde28ed57fa2df65e3c83bccff7123358375f17c7a617daa8daf94158ce5ce463d696d995de6635527e4a41686712a86b3b1d67b01c6b19e74e614362bfca85e5e8bfe58dd6250588eca4d31becdbfec5e8e098e883e44ff6317d8dcdcfcd)))
(br 203
(pk 8 24 0x13c7494108ec9b1a09ecd311f29d79570a4b88efbaf7b5ab9deb3bc34665f694966f889cc708d7871ca9e576d4cab70c612783dd29d03895048c02eb2c8c7cbe6134e121c9739d8a623ba5b06729e64b14d9cda1e72be79ad89e8c70a77cc2c6820fd2ff8df0f6590fb981c25addd2d1555cb60fd380e2792d25c89eb68c070f0c33d76c7b3844b6bc53f313e4c0f212b896e8745ceffd4a35016f345b4a69ca6be654f4121ac80e34e482cac203c97ff1cccc44dfcd06a5da30cd3ee9ccb4e4bf6d9feae2365bd2ebac720e8b1269ef341117f9cdedcf)
(pk 9 29 0x2f8164a038e72812f2be3acbc7e3a2dafc1574462f415ec252f951858d6cbeba832cb6ad5f7d83895764593a92b8452ed6299c2c6722712cb672255d1cbbd066bc3e13daf53412f2d91bd8ba3a52ea75af738b370b2af78a5c1c4e25b98f609d535982a94259ac161503b189725e6137563f2cae8d055aaa948e308aa09a8b21a83a5937e0aec2459733cd7c0e6320dd7b02c8e3373c77b1919e15b5d150740ef2be7b11ecc0d49652f24eead84e928bbaf6537c79dd4365338488cbcbae409735f1ad96e1139e67084e91cee37c37cbc660b5b6d2f9187d05134ef7af3419ee91b374e57118cebe03e535f99af79358d2ea0c73cce46665d237239657961368c227a313aeee9dc253088e670114ba4b8cdcc5bba4f1986e311bd9763d1384b46c6f2b601658bd8e3bc1ff)))))
(br 187
(br 51
(br 145
(pk 7 22 0x5b335be16225b86c6f66285d3e9246d8461f104816c6bb5ea499c372c9a8612954ab8a54e4920d76093e94c02d2db5f7309ed9aff29f32d978ad0f78dfe576bd8abb490dde794ef3ba5d5b2506e669496ad95e888241fec410729895765a2bb364b58d3335eca74dc0e43116d4f8dcb46735b92bcf3ff3feec6b255e98d5c5761e9)
(br 175
(pk 8 25 0x4c802953acb2a74a5c2275f3afd295d21553ae90b87795c70cefb5e93769598c9f7a4ef9dc3a27dcee9594a2ae95fdf44e53005a7630029eaac0785c8843781414255384d1f8d2b89e7b723cdacaf2474269f43a2029d69594ad78eebf5d23bd4bb1d8dddc992fe53afa2c505e4d452d8a0b8b54154ebbdd252f9ad7a563b94ca7295cedf44e67309a61fd7817c9b28d94a27532255faa75af2d8d7cc8944652e39564d3e80a9588ceee90055399feb2361e9ec3a9b95c9e8a58e89cedeb12986d80426e933125edd2339f94cd6cd19985ce0e431e6541c3a4efdd93cd7a9779e673089ee4a669f18d7a945518f7d22719cccf3233bdd)
(pk 9 23 0xfc175d7dda530a0aa82bb48266614d9de0b0880504e46aa7496b6d42207529e28cd573f98678e068dfe71a82e452dccf882ca5798ee67a788fdb61d5e83c9e7081b11694df534171540e0f0dc8f6bcd258e53bd89eda8e56d74cde67b250e13589d0584e9519dbeb9da51f7a47dd6ab21513ef4c2d3bcdb545c4ac713ccc337d73948d72b0cd5e5ea9c4f4514a72c6da9158e611523210e53c8cc2b4529dcb52e869b49478fad4e824443ae95d3c4cd25683d2a7081e23e61991dd9eb0ccbc33357494e0b798b55d698336df1fb88cae7d2994b87e0609048d27ccee0787e5e1b87f04e537024d411351d19a6c2f52a4b584575ec9c69caa11618e4690646da9c417b4c253b6d240b3095ca5c375ead8d7a7bb2aae450ac836d4b2711e8e17ddce9215bb1b4a9acef7dcb21652c7f33cd3c2ec051d68142699365b54911dd29715fa4a9065215275a11732272a92bd5b7ac5fa502de646ba07db278a6b494bafb5e04e768d89da500a6b7ad8ca58e77af41712998c77a08e300a9b2ee0ad84c4fed464f3088caa6f9856878b54cfa725e8d7765e1c4bca56ccc0794c88ab6d760e79837da5a715fc66b6170a60e79cefc9f1cd)))
(br 59
(br 110
(pk 8 22 0xca3fca4183ebb05a4c708bc716b3b8cd1b5d668d4cb8e74894d6bae78e7ba4773eebccd39e3bf98e7b29a52bba44e9b835b6e7c77c9b82c68607cd322ab6ae9cf1303d8e8c73d1bf7c66a2ee66fb5e26be8379c799a91a6e8b884aebb2679a0b6a77451cf0cecfd268b9cfe604b474dcc617270ff344224c9f4a1c2f7f1c214ad944dd6a5b2d87ce79de330e8242723326557335f7c42b878ab958cc67e462f36f99cf04a5e6f9157ad6a5)
(pk 9 34 0x570ce6115e0a6e015362e2bf9a7d7e9cb582db57633388ca1ff889a337982dad76072a117986a7db4e62bb094c0e095586e07db228ab7ac615798be482ba3f13503c03fc44eafe62129a64e24533ca51f9242c0e23984615a708c21dc694deb6d4a7651291dd033aa87cb4e1c73c40af8ad275e9c58e77b140e9fd3975760f7b2ba3a75b5436a9e1198bc036163af4f7948fd3e89de653afa44d3883e00b1b03d263f5daf524e4eeec69b34f3261134e3e22508d6858b74a15d6a4af5be2346cdf5eb5a82e75ba4bd05c301d5cbd2569493b515fc4865d576d4bd0369417235b05e9f6976b65b33694fa1da481fcc0f3c20dfcc0fb06613c40f6dce9222dd179124b6ac646d29debd12bcde2713532857c346c4e23a4c7de55d57da4ed8e15a64e20b36ed45dcabb4537cc2f37321915e23f0dc551a9272714fb1af42f4fa33ce6da72495445ced39b6f4f39b389388a922a16779e64ad6153cc4fe2710a85b9d7a21205309c39a20837927b45df76af9b153ed79be33127341cb4b6c2bb5d4dc12c70e8e6f5cf))
(br 75
(br 105
(pk 8 27 0x328ae369cfcb753e3a25b7f7acd6bb4db9c033b72dd737dc1e3333b09e0c95cf0a296c5ca9bbddc5e8a5d221e127b9e944d01d760f179060f9e1e90aee7ac9a715ce79c8b559ff0c2bb6cce1b9183c1f358bc66ff7485ce91146d6855c8d3f9444e223b9c81526eb02c0edab7cd39186a2c9eca5b4b7a228761d1ba496f9a3bccf3da8d6e25d228b5653882eecf35d05c4d5fc8307cef37dfe9244071d6af60c1abd3471f95ee90ecdf1c2f0842331c2ba7594234e27842b1fb0875a3358df0f5fdfe2f014462f7f99c66ba014f09388b6ca97619aaafe73c7a0b96a48aed5276d3a2ed86e1ee32d93de13a5be3c37a35a3f1)
(br 60
(pk 8 28 0xbe08aa495e7788ec55db686e071a580455184ce6f3c1e670388ff8aab26f8d7481d760917a9a1d86eb6d52bc709e85e477a165add33e2f5af4e1e8e101e66e86b57720e1ba6606f985f266fb9de799df667884a74581d7a729f02eaa0f5586b3b8761d534e299098053e5a9b9c9142ace5ae499e57adaea4d846b328a89a995b19a2c6b6a713395e384c27e30bcdec652cafd6bc0e33d29371a93276226f8344593f333d16f127f4ee74f0c395cf)
(pk 8 28 0x7b8c8ee22bb7f964f3930acb53df60257a662add9693cceff309c22f72ada4a56529699c1ca705e59b6612bfcc777fbfe5523459be5394a7f8c246713bb6b59fe546b1c27b15076d48a7f91ad1afec3fb24c25374a7de78e1046ed9555f63683bd99ce4373fdb511225e7b2e537d9be45048757a1b89f3ee9c62f32a3ba2780f7c0b6ae713407711cffb5e66150e13b9142b58ce532ad29db55e9ae9be99e66bf10ae3083a2ca7d31b412effe973c1e1dc463af4ea57a235e9c9c5aa52d2acb2e2c8aaa8c2af2f58d16e969416708eb7fa94d3f8b6a1c2151ad39be610594ef66d5940ef1b669cc20b95e1d5b78b5e6614ac9383b819b5071c2bd09fc40f74c9807f3dec22daac806353c53985cf3f)))
(br 83
(br 145
(pk 7 23 0x7fa8cb1cd61da1a4d94c2da5b635713d486a66677d85935359a6733fafb84cc3e65b5a63ff0f46e2da2eff2984d3de7b699cb4377d838346a8dd5ce68273b2b511ca6f586b8db52d397fa7d6e48c2ffbb176d994a527ffbeeda6fbec1fdb075d94e63f33ee4a7dec1d25)
(br 105
(pk 8 24 0x6d7990c93f369c47bb308681a55ca7334d366127686fb856596d55c1d83f879547e2bbac0e546dba3d1f8053083ec66547245715ca97716469277b58ae4f384073301caf0892d3c2fea4e50e88cc1ea961da9d5d2a2b9f811f854889ffc461b222b5b188bb53893cb28b7ac0e778cda5351a575bc4959505423d4f91fad0543630347a57309ef2878aa4a1348a2db5369a76d73f11c2232a6577995fe5515073cc54cc5794918ab4e778fce63affd8dcf74a159319adb)
(pk 8 29 0x6d634582ca739b4b0db565ff2d2a918161e0d9e915cd2c38b827ffc709ca8c6d612508384e0707857fc9d15c472a90cfde9824b54d29031ede6f7c16464a39636f9fe5713998075d8cdd2cbb29c94c5947fe9f30956e8aeca462729d8e33154d6ff3fc3ca8ff92c223165ac1e164325211c995ff6c5d073ded174a509c619bc5b52701c33baaa4f8cd196c3e07c3c5d095b5d93b730cce43a460f6f99412d603c8af156adaaec2b27644b5ec7a687af12ee5638b3fe825369d8c6546127fb0ad2fe9f0781ca6f1229e03c376b1ac3a66bb353ecfd1477cd3f31deaa733fc745759279fe4e1998d4a452696f4a5bf101d683e0ae36b318fc3cbac207cd4e1)))
(pk 9 35 0x49195f6032289460e1b98b5298ccff69af81025c39b5b7ce6251dc0272479525973e8a6eda9ac835db689a45328386c81f6f86bdab7e203953a4cca73f277c4f2ae51990f6925be358dd6c8c0b9cfccd38b815ff038bd760f9059cdf86537d8aa3f636d39308e649fe8dacff0eaecccca878e421842e0eed6da89aa120c8a5bf10d93f5d89e6b570fc1c4f331502f25680e4f0dc3f333c4b99d9cd762f233193c9d45c3f0313c847b758f6cef5becaa0df32bdd0cadaa4d3cd3c33f06fd85ec21d32b835a3412f8bb1de67b49039a71b98ed848427793db57981d756c5a9a9e27e89ed6c6f99d3e572ae3491065a9742e638231ddff1a9acb4a9e2633f4f3cdfe1f309c24da0b2ef30fd6ae9ce3f4f2e8fe41c6bb1ae4b1c827081d0b8eb50a36591942f25cffc23ca6b49798bc70a99fe7fdd7b04be26629128f5e353395d98e0adae86689b27496a799c26a4e058e11a9cb191b1cdf3d91cb67b03a9e5594cd333c4e2bcd5f77f80b413da7db0ec4fca75b6afb09fcf18b67e0e29bb18fce481a9ed6149fb084e612d85c6649c61a6fae8255c592bb1d171a91c4fbd09c95cf)))))
(br 83
(br 211
(br 159
(pk 7 26 0xff4d705cecd3987b7f1afeeda2de60bcf73c4eb4a39fd2e76682427a7dcf73338ce4f8c928627668e139bfa35ee78dcf325997414af53a13008ddcf339cc9ee77ac470494c3afb4f910886e1f336eccd0f039266b0e9cca646be0a875af4e2fb9)
(br 186
(pk 7 25 0x52b96bc547a863bfcd7c68dd88e7b0e873eb7894ebf998be453e6f96dccff2b8dc216b34e07d1835ac6b1b9be2225c11acd109896331e8e143394fa9a521d28ebf8886ece79a0fd877b294a9f5f55042be2712cd622f1b3096123591e3)
(pk 9 29 0xe56caad79af1bafe13a1e22938f10fb5f6637ca89e4b0660e9ee5fe9eda74facd768259b9bcdf60f8e6709cf358e7a4ce29824d65f0f651ecd5f4954d587b5f8c15d592c9d33933c7781cf66783e73758a8cc4e7107bc053d9cdcf35e4597fc5f41038beaa41f32087becce2fc317c96e91cb58a73dff96df6672fb9e07ade9c7b2a91e2eab230441cc2674f9194d8239deda71b9056dc87491b674c17de30959741635505519066c3c1983804f3ff3599739e6b19e3232adfc827b39308f435ce9f3395a837336f8c27b2999c13d381caa2337e0dd89d30ceda24f6da2272659f27e093a68314b15de41c219b34e7b1b9b44ca6109eee10a74ffcb67b79b9e5b04d548ec62ef9cce53be29b5b128af949d37847848eff39f16e629afe0fa1b4e11bac2b3981ffcc230911c9e4ae8a8603330e68a22d2f99fe157273710a93e7c863d4f9543cdae786ebf9a0f3e9b6d55fc26663840e5f3c2673a4cb83a4cce66b94113c962386aaacc5f2a2f8786e668960b0488ed799d8d05186663b60f0388a097ffc5b0dc609a373c19db637f86e6f960dcf13dd2aa671394e27c5960f34b68c730f59bd8bfa7c7)))
(br 175
(pk 9 24 0x1e8a0ba779925ac9d37b149f89493940f6d5f1b59755a9c4b31b28a5d78bb8cce5f73d24baa7319513d68bb6c9c262d038782153c117d8dc84ed1d6435e9fd8c3a7b592bc4f7431ebc1f5992cb5c239ece6b3d6922b04f587896334613b41f58c257ca2201f99650cb84a8ca1ac67b2969cb6014d87965e6eb4971d14673c7b2519a2c9f9a5206073d89cb2cd0d458b3ad4af3a3b4c9e68e08b5e557e8e7f914a9e072c8accd006af1b1702c35e65945e8419e3394113d8556157482cc326064e79acc2a709e73c2af65385964fc2a4f13e9dc4d3b35e63844b13ba38b5a713896579ee2cd7c334e2b7e90d4994f69e153d8d22c0f273cd7dd2a631ab8cd040ee97215c1d4f8e21db0793b099a70c84b825701f178c63869bf987b74c6a629b08ce73c4b7994e480e25b18cebe334173b5)
(br 199
(pk 9 24 0x72384ef17f5f07acc7448fdba1b26b070dd1d35ef2edb41e079ad7c575d9c97e9d1d60f415fc3e33b3a39a5fcdf3309d92e6681d66fb5b1beb5ce3844f66c10c2555a82415fd70a35b331a71a37f36d04ab73b2d76d59dec76bd4d5d1e76ccc333520b09544f5356f48336df303fe4425f279c867744a5d551c253b9835af9053cf0f93c919294ef33d80c70a19f43763ae888e88a33270b6fe5fae645b7cda3703c89de0781fa7fbc9fd5445e6b1fa4733329ce43a921986e0fe21caf96ad86ee93982d3e0713fa79f554076719e481f274fcce17d8be415ba715692d62781e675f24c9c1f3589488aac71348e46470adbd8d3dd41248dc3849d3e72538aab407c720895ae1a94f33db3466b37492c34ce6fe7fb765dfb0097f5a78928e54a2d2382fad4693962d222d9f3d974cc262292c72e639b39170704a0e5f12cd62380ce4029f6d1bba5cf)
(br 159
(pk 7 21 0xf3461b83d9a38454c2ba309a62383c3739bd6ba0701896877ea4d7f46b60dba014329c231a165766894b2732e97fccb60e1bb9e79c11c9ac1e25f481d411e8d53641e2ad7aea197455de7993c13266bdceb470896413335eae39f9a6bc8f8c2ba7)
(br 167
(pk 7 23 0x1a738db3041daec6e78c5a9d16b9a30db33b19da794ee308fac37d3c25942d929e9d686e5c28c0e553d88b1d8cabbf807f35e057319ab655f47d2daadd2a5083e26f99cb43e610595de40e453840aa35a03e8cf6c6ca625c74504b3b42d5cca52796c45e4a5459c2306b32703e9f5b2a9564efb9b2b18f4f634ec79bb50412a6c81fe93d6a503ab50374e2d555f5d)
(pk 9 31 0x7445f1d11d04ef3e99d3efb0dce58d4a230360af30ed3e69bcfbaf5b1cce538a78cc644ab0ddcf10573c4f20ae799cae1baf8a65fda0ebe905112e1081df682c6ad4d31193c023d77e53193d07c8be66414a501dcf3acab150dfa45f0dcae7a2689defb39416319b582bc74cabe9e4b1562db9e530e97c0e69dd06e3bc8e7f49ac6794b1764a5311044bafbec744267ba29f49278e1b976184a666111ca75ecb6748d11c37bc08beab09c67e45f2a3d92c7083f5f6b004337b072e80e9f04242588d161d94ef223b9e038757c076b139e0592198b41fc59a0e7c99ae93a6c76cbb861da9d534b6127393be5a9113be5530def5a3ea4ba9429e35990896299cadae9e7d22a929eb63c127dd2f61c203ad529e225911d1ac8e0678deca6612f98fcc22536b31f88d67841c6b6773dcc0755426fb74a088e73dccb847bf139e5a5fdc964f1b31cc74cd2239c14fdb37c396b492fb346e2ae0a2a2d461f))))))
(br 203
(br 75
(br 105
(pk 7 17 0x1fe0ee5140f61ca69e2d8c61da83e1ccc36c0e5be2a1b2dbbcdad3af9e28c5f19c1c47e277cd845b64ef2cbd652c622e57f85855fe1546217acce6f9645799c2d26778c3e28b73ce8876fb9deb84df7391b4a925f07cb24973c59ff32f8f99a507de6730a8744683e61e92c89a779be4f55)
(br 110
(pk 7 21 0xa4b3b52f8ee55b5625a4c66f595c3f23f102fcc165eed98d5caf2a81cbe258efce14dd2b8ee8a78d9a2f170351ccec8cb51668e69a183b7447fe5245fccfff3c4651d5ca6c639d997c7f9d129a2c3abb2f8cc1f285b23a5a5f229abff69f29470f42d26653b917ce9b168ee934dd9ba38d)
(pk 9 32 0x1d5b02cf4d5d972b3c979ebad2c31843e8b3a3a9c3a5d2eedf99e9d34caba097004aa7ebecb1867c595ebdbec9f108783fe1afc9393d82e04bbef680e435f330aa79eae0f6957ca5788eecb6d5a65005862e79eac8b49825d3de30aa0733824a6540b92295d4301fb6220f49694ae07caac94fcc75cdc2a35170a86c58a4eb611ccee02ca8ee7e076f6ffbd2ed98f3b7e2708b794af69537477c66ff3382c1dba8cf32e9650434060fb4a8d96016d431988b8761df379ffe8b113cf7b477c29b383836f492f3d5c65fff58f359730c2ab2ff2575c8baaed287b41694a5cad729ca2889cd0fedd205b56f129a54cb75162c8550fed1655abdb73c650b36de68b1981c1e5d2a6717d4beed2b9e18fc5ee5c68bffe9c24d16275375d8e1712bdd1ceb5995126eb1097ca5f759c32cd6ca517aa3de94ca388d749dc6579b6a1589ad2a6d0dd1d4a28f63bb294e8b2345cafe7148694e467e5d1dce7876456943a0139b194b7a4b)))
(br 145
(pk 7 17 0x2123431ec8ce4a80edf1ece6b230956bee6525594ce4df79e8679e0e495f638d1192c5934d3c5b2a670e9cd0c9e6a399fe8c735f74bec13e61cdeceee0923529e7896fb74a199cf35f29d6d3e725b7b27dd)
(pk 9 32 0x737b1cf4eb6614150d0b091aebee53d9bcf10d5d9c570305821bba70caab66e6524365ff34fa53fd77ccffc75f0be57a382b94cef3c830b85f77729cb5e78b6ccbb7f1563a1332b97d9e7b53ee90e77e6f5977a385d067f0efcaff23966615334ed7bcd07184197c4fffe6107e74d7b0c8a23b2e465a1d78998776f9a6650bfe65a72da8203c15ebff3287c8a1f8e9beba269b7a45fb307fb7c4f4c73fea5052ebffca6f141599feb7180ef105de7997ccbb6fbd69b0e97ccd3cba0ee8d7de26739becf633630cfa52424f303a7ebfb5eb41d335d7488e6a3294c8d3c66e949414983554e2093dbee49a1e9449e7f314e28f9514f37588e3db1a09c9547e53a6e217dc8ca43bb8ee9209711a50de950bd2b74d42b664b0cc3d12a0df2b05c683d274a9a365d9b135a57393ce61d3fcf3b674e336aa9164b529fe1f0cd8d04df0ed054f99ca61df10540fe66a13f1ad01fb6c231f8d99fe7716ca83e1d1dc7e4f30b9d7ce1)))
(pk 0 0 0x0)))))))
(br 145
(br 155
(br 146
(br 169
(pk 8 22 0x5f86355ebc6a4c311b24e63c14df0cdab37cc505639cb15173385d2472277994c1269dd3c89c2cc505e6c5fb3d06495b4fa6ef23312a0a6720d957416bf396f26f34cd615fc0b5dad3979dfc3b2fec7743717ebb0b13bc8e19f1c809565bc7314cc00e2b102e4cbaeae43765c66f379ebb3aa7cdf633387655804c2bfebd24bfb2c015d5754c4a542feb40bd7cb5da4c02cd0ecea6b0cf19c8173e530dc0b672fc66c702d977f379e42433ca536bbb3246192e47)
(br 196
(pk 4 12 0x3bc354d5dbcb68059672614dde633)
(br 172
(pk 9 24 0x6282ca53e87fbf573899e091fbee3d1d652a67c58c4e7de6af1c696c7cb0ad4d493680ca6bbd566f0cdaf4939b2e30e769f8d2fd37bd00d84449f41f652b89d7abb109cd0d05025c3dc70b07e06778eca94d0187b8caef1521ef648b9177d876cabb4f84cab5fccedde091ff931ebd0c662680175f2b31ee136a766f13bd66d1b96064b14d744bc9b62e34a44b30fa882e5634fb69897452deb00a41a9d788e6c51b1e9def26f98a5dca41a36da1b99d996e4baef2e109a7f65b56df3164b1994ef10cf9536fa8e64f9a35d050fc2d977e896138e65289f5cd73f6d210fc66cecc4577470d13873753f34cbf8587f97940cb5d0ca579f4c5082ca4eb3f17e7ec43f15fa8de09ab988af3712c57cb7a87a362e6d05e6854330595e4e9fcc5e994a1ffa8af8b85714bb943f32c564972132d8bd6e1290fc179a067a8ef5587c940fbb2f2676256529328188a75bb271297dc54df2681df058d668268d655fcfcca3b085e44185b084e37ae13e89c2c0bbf2fc16c252bf4b84fc0b5c2c6c56d257315c1ac72bdf8fcbf8cd14a515e9d79721cd14df1f80a47)
(pk 8 26 0x22a56888ddd6b65969cc83788f7184705e5bd4a41b9298ee9246c99d377987a345719b5aed7bae3a93683132480fe4e4a115704f8cae34a5d90eb96b57abb00975ccfeeb84d3612610ce9f8d9cd976339cd0e472e63504bce3294d73d11d709fd35cccc20f84d974ddfc0d238895e4499a422515c4d6ca6c7a51c7e7579bd4c2cbfb07afbaec4af30dcfeaf4677423ae3591caf63b2c2673dac51778a6dbd2ec89b42422c756a2b94e8c8fcab6382f2c04b17ecafe611b64ba3333afcf4f27dee8f0270222677be6db641656a57251cb0b1b1))))
(br 158
(br 118
(pk 4 9 0x17f2a16f52bcff611d78c8912cff46f1)
(br 122
(pk 7 20 0x15f8b7f0cd5f23d29fec444779eff7af347ee8e7857ea4b94d265ffcf11493ed19444704e507a5362fd88a86ca710b54474dc16f24f451d6ca678fca77ac16f528a908afc23fe517dccf0aca705e58ae7d95f1)
(br 110
(pk 7 24 0x44a1b561594a1b2299f8499fb927c942115b69aeca0fa64e73e5f80aa59ce37de161fa648aa5233fa3989dfcb639e3f121de90dab9b977d8c8363bee0667a7fb96695d05bf84c4e3f947ff43f49bd7e783fca6f7f94a4b1c8950de3ea7aa9)
(pk 9 28 0x15738e15e31de3d256682e5299606466b9c72d945aaf20bb35145b5a2b085bb8e6189f21bb8cf598f2c54a5706096ab14fe8ce49243df58d9c6865b9f4c83e7f4093339ae88b050f4f793ea2da462299a68a64c7f37ee463289cca5c1f68969fd6d62c9bf8584210a1a4dab8fea0d7d467e23371dd63bfcf17f28929060bb342b0dce4ebfb2fe7592c3ade2bb1c2af117aac080bbdf6c9fd218fccd436397a8cdfbb9c0a12e46da15a9ab6430c9d78ea4379cc305c4bbd1c82c8abd1c89d7e53a4c7f8e579a67f4270bb2e6e335af0c55957425fb6d299ccb43292deb6a9bcab86f16281b394dc896ac2b0978ebdb6238a3e7bef34d9646f2260584711792ac4bf66288e8a7027da253735c44ad7d9ef908c71ab5c8cf472d2437344898e1f08aac7fdfd6c3707c898623c56d7208e5ada86e4a737bc88597d632fec4c09c36ad06520438de4a72d09acbcadae4c79b8e61844f786a5163797fc92185cbfa97597e25f10a5214dcca1615de9f6337dea682574477f5e84fcf57))))
(br 122
(pk 8 28 0xa1b6ae93496a9ac50ab95e7178a9ad5491e94c45effd84596c5e5c95357d5192e8fc54ff648588a4707a2137244907f6d74982cc5d794c126b2e105c8ea23597f6d3c706ef0efcf32ff8af523900a9937c547e33111a9cd75e7bee7c57534f5cca7c34d65f858a74472b8305dab058576522d6e45a2b1adf6e23908f7f27c6c91f6c6d882e6ff8c4d7e235a782a337788e225733c16f50d78a86c8aa51925fe22732fe6bbabf4c5e2d7f3)
(br 166
(pk 9 29 0x3580572d794a0fb14df53536091a98adaedb4c505c661adfcbfd3428e5e6932279bfb788bfb9c70d2f7f924dc6b66b4b7fb949284769b5dfbd17fc66b4924f06bb04ad858eb5214b1db0af915c7359bc6a66109294c446bcd69d0ce2ecacd3ed967d999f8de3f9f18e1336317fb38b666fb2d7fc90571c2a7de549a7f37a4a2de7b5633295718f97212b34a4cef25b352ff242c20b8c44ce513935a7c16544a5ffcdf8da993331e5b14335a6f88866d619c92999aa26dff12c9f9bb64227282cbfb58977a2d0471a2e66bd2b894dea6926d84525c8c72a8bfbe110b31296ac4595cd09b452a3befcff831a5fc72d6b65b0cdafc710bcf224de571a804d1383530d56e7d9a12910375e9f2988b90fc4bef93ea5c61acdc9bbdf526d4d92d3c24fdb4b65a9a9fe0d1625b28a6b55f74cf06bf4159a25458d719f67110b299d19047eca2ca991fa2e193ec9516c76a9380ce5af7aa5b5516c7723ed4d62b28ab353e93d5818342c33521daecfbf21eb2246beca4cc6a25db31b44a5f518db4ce19dda6d97ec75a889ac7058464bfca5f31953df6bb65ad8cc7e11e497bfe498c9242d3e2bf9e6713)
(br 190
(pk 6 27 0x9f6b8e4f4028cde693150f4259a79e6c98c1244bd0d1b8d6aecb4d969cc6bdc18d7bebd6688a6cae73153ad3765aeb11aebfe35311c638a13cb6678ffd76119279e26673effb)
(pk 9 38 0x35ee435d75d778f4fe8973f6defbcd3c5fe7c245b35dcb4b54bc6bd706c7eb3643b5fc3e4fe5d708e5ccdf3d626c511dfe3184a3d0979e52f339a79be0224242e384df6c44b3f1bcf5c2739f62a4c472e16bffc196abdf5e84ccc44f339399142625876a69b2fe6294d9ae40144cff0b8a9d6238666f0927f5d364fbd60f8057473e8cc12bd378a88ec54d84c2cdf512189737194d70687a0b3b2e4438e9f0f494ff159af9a7f9c27fe5ce76cf2a61ebfcef07cdf2989daf5296d443b1de3de0cbff7f18e7373d7cd3c44279600bebdb5ea6e520fbd66fbcd953c4f733ea7f6bc669b35d44cb8a932df060935d4cff1311c4404f3f619b3aecff7ab5e269fe75b5e54d73d6288b35d937de324b44df984ca2e0d6c6e17e210d7be9ef2ba27cfe3de535c87625e3788f5241aeb33aec1bde8bd4f52839238c4ab65aa52862af21a1abbd7094ca2bd5d99d374911c7a9bbf96bedac111ad4ac75b726f1493a1bcc1b37146f4ca262966d765a0b1464bec4275ab839d784aa6cd00825d79ea79afff114d84c65e3ca1b9d6bd62a6e3bc7a2566889be530985ade8266a0ff366bffcebf594ae8a7f6bb2d33b1))))))
(br 159
(br 146
(br 171
(pk 7 18 0xf209274d89a13cc836e95d8a53af52a01955d84e6c44377ad751b8298a1b87c823f229378ecb72c619cf5821307c24af11695321baecef03eb825090d5d35c4aae0fb15ea2af2de5d82e573315dd253b1869cdf94e9960167bd)
(br 165
(pk 8 28 0x75d70b6947e9329c125780562bb253668d6a521626a6ca634ecbc8ec0b62b98ebe2254dc72544ceb8944d4dde2f2d287536ae2cbd44a2ca6d2b3994bb344a164e0a8b45aeb91c21a1431343473373899db4a6b0ffc5e44a05fa9a252e0ee7f29b78a62989b34e69f11c457a6b33a489405e6084a83a364cebd378694ee8271b04c6e4d89b299d5684c02f324c6c4b32539ddd52c95eb826376943b7f)
(pk 9 32 0x17a9235f2b53ac729de49580a01bd111c1d1a3afa94223bd42c0b610047f47444e70575c8b23175e0109a7f11ca62b96474c5c71cd5abd603998880795b7a0bd5cb2f7e77bb2d5432cb1cf443b3fa1379e0b9566884779feb01d1434239577a2dc500a083e1bd36f3cf44020e660397e663a2773ae6b8767596552cdfe62842e5fb0c6c46e86de4ad402a1927ccd71d8cc0b5af52bd8e6f6283b9601674f8b25d8571512b36666c570b84efe54b6f1391b1292c27f515d9774a0927ec69d29b07c83ea8d84cde73e41da4bcbac229202e11f5e4e68aebed26d2d7f3d7c868ccf59c2bebba8dc2720ab847337ab358e74957917e0625590cdbcd76bca6e42768667faa648a239bd7ecd966ac19d3e4b243018f7ab9cc03ba19b91cc91c229ba4a9af7f1a790afaef535f2e0bef35f2e33965e49425418778e8d32e0eb3908cebfd2b342beb99de4833986afe924708e19afe4ad2bc8a933d2cd0f8cee9cd91ebaf724fb785e3)))
(br 158
(pk 9 28 0xda89a10b09bc709641deabfc44e506d71df05efaf7a48cca65a397acfb57285bc16330cc7eef02f1c33f5073df04df60e3716efdfe61198a94ca5bf8577fbbc4e256947ea1b29454de891de72217a96466385af7412a9bfcc252afc300ce5a529daef50386ed30373987e78ae538e14986ff797f03db20df2c2ca94cf63845cb79ec50b31d1262c35fcbaf3c9ccb1f6af00d84c5594de65d9264c582a36f3c8db0def63bdf2a6590f6ac7f52da0cdab1cae597ab2d6caede79ea70b7904e4a54f52668d321abd9a4e597be52b2c54d7238affb1f7aecb5721a4ff8af5308ac75d15c975c366a582be5ebab504e52c37596c958f54eeba19d6fb5d720f72dbc27f5c430d121164a7243cd792bdf9d6a7552c6ff14183a1eeb87b04e63de9fcff92535d21fdc6cc7218948597ea6b820effb51995efca527dbce4bbea5fcdef54594cb30457afe3a610b1caf6c86e9f8ccd2ff1ef40acd2c3f51472a53a062389dd90abac8b9bafd2947082b6ca5fe4f232521a294ebd2585580f05af5907c92a6452bdb524dd1528e133fca68c2cc139fd8bfea3fc9d0489134a60aca964de41bd44bc6639d6732c8cca5d8c9e2584f7f5d1ef4fed78dcff61f3)
(br 122
(pk 8 29 0x7d8d11bb6fbc69c876594601314e576088eec1aae57cc836a5954999a1f7ccba56caa2a4caeec932455915f0c71f5bcc2c99bf45b99da99e15148d3f3345a19b923bfceb41f243f11ca9c87a508ef31188e6795e9305afd29c8b326b1f8749ea388cba996955d2657906d96d8a57c30029dee57f19b2de7a36820e338e4a792d579ffe35a7823b597fcd29d1b03ad94bbcf41697cdf85ad6578045f52fb278f5ffc31aee8a6da7c33f179eb80b67176063f52390fbef14ea88fcf00e1932ae2bed903fe6694b6065727dfb5ca77ad88864c965764181c13eb6adb0ce16be4f07f2fb4ad54981d484f72d649f3047320130da65f7827dc1c1d5b1fda52780e7ee209f23cbcd19de8622ba62664c8ce35a7601f2f7c9e59bff5)
(br 118
(pk 9 28 0xf4070d86d2defb2c59ff2bd266b037f53334bda9ae1d6295eff2fb2c342c537f9adeaab17da538427039d33224caf1456a3afb0a78d9c46e6b0b24efb1994ca5749af93ae13a8e37f935e072492c892ac262249d73594c121d33fa927c413aba481c1b95694b23304bc875140b3d13cfa9fd0d94158a26914f3fe9eb3238423f7c9506c309d5c276f3ec375d8c10d77583e12268e127b35327d9f70f6a312a35c6a099867d7410e89a33e90590f1c86b22995efb1566b886f1d29ba4d7e4477cb2bfebb343b1a3f6747449afa5076e932ae259332b794502b3ccc8d432cfa9ea0ef4a946bc169668b2e0f87bf635e69054dfe5790f6b27192c893d71bec02133facb2bda57be75afeb02c515294deba67ac5cce384be158295c7a9c3241d7d924e10f88a6f3d64b5a3)
(br 110
(pk 9 34 0x3ad789df783fead76688a4a0169473ef876571df0f1835bc0339ff09d4af4be3ca92bbcf19839af2faf4c652ba33271baed7f04383ea1db4a4183eba73009bce719483735fe221b90c1d7abfaeed86f6bcdadfc3f8871abc6b5ea2ef1439bb14534d88a3663d7628857abb009061a945bf58b60da2c451af20136a161e94de75e68e0e868180d80d5c44b5e53721be301caf9332cf36cf9e6bc42bfa0a784bf9eb15e781d94b659ac76439b90ef5777e5f9fea989d7a265d3345b778e1128d069bce54c1a8949833bfbf837c94eb5ca747608de37cad7e42731ea8bbf1c93a7f1c26f294b37718d6374d9ebbd2fb167c1a6f45a64a52597f0d15310896d28057fd797f82a6dfe332e8497f2f804128daefcf2dfac44576f0cdac15a94158991b12d8e574fe5309826096d74e5eb78824a509a2e93115d98e36af0d73f3732ccbf55fd48a6930d05e28a58a3)
(pk 9 27 0x6f0055fc3b9914b15f866520ffb537abc7d99e326e7080288bcb15a36d67dc911b128ccde933282c524cdc256242bd3cafdea0ee324b10d9fbde417391121b2fbdc5051de44df98c66d3fb31c6424fd8747a5b8d5e38afcf525f58af5214f18171dc71ddc3641741470968272c538a259e492b59c68c583a2134bbec70868e36b2faf4ce933e1e9698b964f917f87526d852bffb62aa59ad054945866e4f7d4c679b19c885acf97fc4f52909f2ccb574f9de51d8a455b20ecc93f24f5b6291e95c216bf237a7efc2d8b5b0abc99e64a6275fad9620442f6c970415c5fc52b36522397e49b84cefe34c620ad69b5fcd2e92b6689e9767c92ce62c52d8d724ce0354b7ab14c4198d3ded2e86c3d5214b96e45efc57be51c1a42528fc345c57e38665d1cc5de35de88db5d812fd5e39c70b))))))
(br 127
(br 175
(pk 8 25 0x35e1b97f5f099e14d80e4b17d8f6aed1b62a09976d7407059950caf5fc0bbac55de97fbae4d72ca91de62a792c5fc7ed5b9cb7502e27e346d326538beeb85372963259bca967e12dd4579df2f6ebcf460b30c86cb0b46ccbc682ba2a3f7512e499c3a385eb9bd7602d1256a0e31d64fa0605d4b35fd645c102d26363d60e9e0b88de5db2df499d2b076b9c90644af4261d24ddafe6f02fcf368ec67cb413cf4f5dc53a4c7675d79f7e15293792c65dfd0ccf8ccac705a37b08e4956655711bca49d71659d8b32b4daf8be062b95e526789c0282a714e17631241ce8eeb6aafe932bdd4fa63e9f3)
(br 183
(pk 9 31 0x35e5c27b1ee0e8bcadc896ca525fc9495c6c44a6da02a7c10cae08c75f8591b86371ccdc2594cf0a785fefc440fd7ac374f80a2369e46efceee923872c7849659c63ed96da02ad94c4331ac80a5312dfa0802afcb237750ea0eb4722fcabd133ceee2bc5cf64ad48fc3c2f466595f42cb97db1ba4731713bec660d4d0fc3b2b5b2b85761bcc996b6a5932733674b39feb6ad8f6375c246d4ee91b0f7e9b65ac358973249072984cebe605974c7526b4933bce657c7b41053932b45d3e1b80e9ecac7720de363dc752127db2d3cee93f8cbace6b6f16c23b90947f7a25dcd96d3de60ddac6bbd1ac847b31d3d7692f35f2d3384fcb392ce319cf7775c29cac0871c95abb54de592efdb2bb7b894a4c725beed837cadeecb174d8e53c256bdd4f96d75f6f63acdcb6b4cef3c5)
(br 174
(pk 6 20 0x1cebcf575278a1bd7fbe1b24c92c8c3d72d73bde67b2989774b2f54fbd61b8240506fa59bccea96cb)
(br 187
(pk 8 27 0x196d8b2165bf520c5ca60482c45abb41c0b306183574d93ec1bdc1d965709e45f44f5e28f6a389f0460c7bb7c8ad515f5e657572390ab27bc5caecded53d8394db44f75156eb1e109cf53be574d9ee1a94f8eabb1ce293d36537bf741eb5f6c6ffac45d91ef043bf1576717bef565a7d05bcbf248bfd8432783bec7ec73dc60d3bee5766e15ed8f4ea63a2c8a7eba2bae81a6e5f7dbcf4dad02c85af956e57609534025a82ce24ae8f5057ae5ac3d92a4c44a6f3df6673bc2e2ff980b3d7cc4ebf96d0af40172a09f5d912888860ea44715f1c074f79e6701dac174f9ee37)
(pk 8 28 0x8905dd3e82e3f7aa7d96865d02dea1103129a5d6cb2cf582f753a5923b60851a787bdd5a670056b13df65b01fec8c0531fd43ffbc75f3cfbcb3387d4ce2a4ca682fb89ad298a23a094cef5c26710ddf99e271fb28a7b2f57b96dea5b4f23153bc88a3ae8fca5ea276b72279d45792be4997c8912cb2c512906cb7dc0fe602cbe9f27dd12d05ea23af4ea372659602bd58a4f6505d1b65d360e393d29b6a0896fb04889ade61ba9d4f9564752c00a0a3622b85d9512e0949afd74033f5e886d973380eb4bd6b005a963bbaecdccb92bcc671b8536fd470bdc9fc028047a868db14a652e094fe9)))))
(br 171
(br 103
(br 146
(br 96
(pk 7 26 0x73da660ede82d79c83ed5764daeb00ef4371477a8d02fef00fb728e6edb36b39a5f25e80852faf1dfb4370099ce5d38cd2f98a4d900f6bd5a51cdc885d95e93895db35ec7d21b89d7470ab84ebd0dd8a997aa36a766c13c126e34f6bf15c1de607cf47caf576d900ee603ad65bcc3733af8cbb6676351)
(pk 9 26 0x17e65c13ee5d1edf802b2e4a05bdbef01fa62ebd74bbb46886346f6ccb0dcd32fdf168a22bd96ab2db6cd16808abda9b39838ab1b5ce6b5e8d8cc120b947c8cb0302f286ec61a0ffea6bdc9ea8c9cb180f6805f6f7d367e53ace357a5e585996a40295628cdccb74ce05cd8a3e4ca57b08a37edac532c89fbc82673081ffbb1576325d1f9c26580f6c830dceb1c2f62bc9dd82609e5ad92883e9b15e022d096bc13675f35e4d819441bb9036ea1bd41f1e86e82c65b6cf2bb297da6539070a241db331f7fabdf3961faec80536d79f99c66936ce26be2b9b6d9056f87a1f66906e8bf762bcd812ce396df2ab778f6199ec26d7a4dabab32c94cbe8e2bd9ccb44996422ac04d7e32b937043d636a99c0b825712a1e6939ab0d356ce0729d33e68cc5de5ba2b8dc1baf99bea02e0bd9a5f20397d47cc65cb2ac655d8ced7d9ab1587a1f694cb5da6976d90f46dbedccda02465a3803e99feb9668fa5f0acdeca67a6e273fa2166b4ab060b4d8040eae233b4e1bd))
(br 116
(pk 3 4 0x2720b33e5)
(br 154
(pk 7 21 0x3cf29450720a243ffb4dd176a8a5d68ca4c4a0670536532bdb7ec68a5e79396f1c793ac34224f047ac53d46fe602edbcf299cb6a32833ec384a40de782de70c05def87055d36a8328ca2e3854e8a6ec1a4e439bbc95ec709c5837c6a2d6c8f44402f3333ace4a61b817e5b718bb32c70a9d45d3255b1e0c5fbe116d5f)
(pk 9 32 0x8965799c0b2c2b1d13d137a4fec77bfd3810d90ac3e287ede63461ff3fc9c5dffb381f5db2cfa95cd9ff6c84e1aa624dd6dad8324f1cf3f23cb083ee97fb287f00c9dcddaaf7d194332d5d6c891082f4a1577bc0ff6d494d8e0d9b33fa9ff8e09d2af28803388d33aec526775afc4acd2dc5cb78e2bc9c279311793f308bce3be3cb0e96f7ccb6960d44ab8891842b7882ef7d96aec7210447e8af2595fb1c2b139976c2c037988804a68efb4b09bdf5dbcf3d35efbafc45971fb1c7af366804a60b33e3466584382c655939de7d8f58f5ec50901f7a8d1e88a0b351df696d2db31fbe1ef339089bf9ad88417e4fb4190c1c79cdccf77b431e5db09b157682d2de799e2c0b0fc256caef33986e55a1af9e4ce530980757b2c2adde9bb553be4520c7a8932de2532d62bec19525f0af5f6719c03f7b08c2cbf3d8edac61bb9))))
(br 95
(pk 7 18 0xc782461bb1f99ddc4f67aef82e5b723f33b5d7d84241f302e678198ef3993cd188fef107cd4c7b94eb4931b8b796f30499e5f7b0fee3b91c53c04c141700d9e55bcc37c63468d931ef8ca532e0cbe29bb17d1222bf45b54fbc94e59c6705c58199a6afd77c420d715d2c85817508fca5f77987ef66f6ab4a8b49894eeebaeb1e60fecf09112ebd9c86e38db1293dc1c3)
(br 87
(pk 8 25 0xa4a1b3ad8453c1b348d26250181fe86c2d160fe75bd8c69ff7c143c2a4cf10b571c309194e930597ca4ce05bdc46125fa8412e0e12e03828d00ea1b1fc0b67109d686638d3c6ec46a19581650df99b119ee2c00b3f064159f327df423526c7296d6314a3278c3e50c1650dcad7645e6c998b265e5ec3647ba0dddc46f3d767b7d98dee332972d80ab85c1976365fa2f241824c3f475bdcc27b33c83668fe3a60d28516525ff060b02c1c7bbb02f3453e4bf3d86a78fe172d935e758eb467b1a45cdb34831d7c193d764d184617be5b28c063dc5a4c529e27b478289a4d81b33c1bbb93282aedee0fe4ff22d8d67b3b0f7096f)
(pk 8 26 0x347a36cf36393dad4e48d8fc83fa2e17264bec22cf4713eec4f296aafc16295b37884f3591ec7bb69f8e2671e19176124ca6ef4a22faf4c8c243ab08c35369e637b35f0ccebb8b196c237a94311e333b4cb1f8302d0f34c711db24cf9dd334c705c77b1f5ef71dee4da836946109cdbef2569b30b34defbb4b96f7d2635f6d18f704b4a6f00b6e317dede61fd08f5fe6384c332e973dbee41825a53799baa6971c7d9363f206f9295fa2680c4a55ccb0d9c58a099b2cadb561b906cabf0261b3b3cafd75ab3dcdeb776356baf6f2b6d7aecced2c58346bf1a31348301f06eb))))
(br 118
(pk 0 0 0x0)
(br 110
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 82
(pk 0 0 0x0)
(br 177
(pk 0 0 0x0)
(br 119
(br 175
(pk 8 24 0x111f424ded7316d8fc46be66b1db57ac1762f913a082444176d5efa65956e36d798a1ab2bf1ec7ebfb5f8d7a165f9af8ee8e3de63b6bd751fd0a3947a2cef6d28765329ce4ea0f61945d263f5f8842795b5d79235cfba363f0b5fbdaf5ab3af9e08ebafe1a6f45c29d63d76bc44023060158a15b563320dd426b72536ae35f35e4cd1c59e49e42eb6752655c71579947e0b236a75245de76a33ac8437ec22b868cf04e5b5695f73299c564c4e45efc42bd32c597bb56cb1d8c4a0acc2c6fb8fc4ebf7648cf932de93b29c4a017b37aac7b1fb1c124b)
(br 166
(pk 0 0 0x0)
(br 187
(pk 9 30 0x2bbdf5f8ccde67ca8226b4a5a928b17f69942e65fb749ac92a23355cbe3f00bcf5eb6a2fd33df2b9bdee668dc5774b4ae977dd3e33c6309b5991c251c2b6a906f7d7a7b9f44e6f5f8fdd4165ef2b28e27668c19e14d8f4de6738a2cf6538e19a06615f9bc42e4375b01fd65a294cba8e724015b493d30963a899a06f25d55c065d99268e0941464aef3dac59959bbe38cb8ebf5bc3f827474df799164b50cf8ea2277d640c21b857e289386932a4fa232fa7e2895d05056b31ca3d91c8dc4d7b98a3dcd6a230e689d7e3f414ce7b79eda170256c7e6630f489241b5e7310a897f28bdcce5a9f53a6b1ee30b02885d7f338f406b8402888cd04e49a28e297ca392b3ded0ffcf5f9bf2b1d563acf7276033389d3edafb8fc2b22835ec8b10a4daab27d379f6ea1d504f794f7ec996fc591b8e9cb8e02e92aebf6d41268437a63b8932dab1d3e1595e51c7e7d3daff4b17164f3df67503e68eb171d4fc538e271481d2435ee30df8f73accba4bb33412fe071b8517ba2caf45ef4ca7bb1d173ef6482f6a706e1fedb03bdcd605af9fa4d16bd32dd40bab837512d25)
(pk 9 29 0x395b4fbec0597c45b659014f3f15ec7336673d6671cfdc112cd62db7e3016a224bde32b852f61b6db5358863633b28ae0b5116e3108966bbf3a47e932ddfbdf0acea072d068dca25f06ba5642601b91e153b4a51c55f3eff59c484a3b19177b0dc570dfa4752fd4b33bee0d15994b270b236fc2b7a62b56fa2fa9c1aa451d298ede3f31421b65f294984c96564acde573195f34e28b8e115f1ca4262569460cce3f29d5e0b4d135ba5046cc86e8d96457516947f362f81c07922d96e4e281cde49784cec6e928908beb6b44ae4b775d8de6ee65379448459d2a12f9a379f8def444d9f93802b59337087bf8e3f9df5c2060b819629157abf455a54ca36fa144af8f7e16f70657b9d7173517796a9aa0b992c96c68ea8da91467c995b7b14378a2be5c1132938ae4d565d58fc6aeddf8e5acbf490761))))
(pk 0 0 0x0)))))))))))
(br 134
(br 127
(br 155
(pk 7 20 0xeaae5e9279a35e817fe229f893fe2fba5fa4de6cf2f97a5eff9390cae49ffc729d2324d1b2f3a9acbebfca35937465a5f17a79fe3f4fb280c1fdfae95b60bc4cbdff339474f96914bfb69217af95ecc4ac2c9d89caeb6a40b0847e57ff83d74bfe44fc67ddeb433bd666f97c444e7bb2a7ccf02bfbf927d6c7a5f3d145d26a6bc84d3c0bbff5)
(br 115
(pk 9 33 0x7574bc8d6cbe47e886ceafd113a2e69b4afb9ee3df5a9ad8d64eb5fb546f659a6c7260f016b25f6f976cc6f6a83d660e43e717c9a7f8d7bfc42b2163f07acde99ee68e21b2e93a339492056071606495fdcffda9241c8b930185e7a5b2f7cad7c95aebd85e77eb974e05866b9272486c498b699272c2d929d87b958bd96d2b5a9a6275aae7b3177eb7114d2487aa69b2dd4757dcd7cad8d6c063ab47064f6274e269b2c9dfd83c0331c965599c5f68c8fe0ac9cff1be0733c93a9ed949d89c1e3f0b0060e351783d0d2b7ba90377ff15a9a0b9563f3394df75d3347465f60aded49ac1eda2129d17f24982c0f276529458840d8e2278cbdf7a63bc5e17db2f916f617fe896d9d83de9c327f3da2d8d7ee76501c84d1d261d1e90e3221b139269d87fff0f4e1db07c5c7b6bfca7837b89642b29a08f437635b1a99eba724e72651720d09a2136b974244d7dca5ca6c6b2bf3a8035938ea97e4e411e776d8d3c51cbe275f9ef177ae1d05ce20f956c6e91a8960ffb863acb24f0641794590ad48b2ca9593d260b35c9cba1e45efdec922f6b8d44ef7f3)
(br 125
(pk 8 28 0x1190875164f599d41765ad86e46d7d8c1ae3ba397d8e9e2abb4107d6cea2735a2c1a918997d16e8ea7213db5567fe6527b9875afdafff84b99d86a5d2ae70dd8cea275b05de6eca8e27cac9b7d17dbcca3b3fe459ab4ac64651cbe6f019cf1c072fadc33166c03c586e54ec93c2e38cacfa3ff1cbea759b54cf139f966c74d93d0c3f89d4974b652fa995f89c8aa96c70e98e9fd2231e99ceee01536678a8d5aabac559996da9d37842be521e291f62ce2268dde3637e951765bdf2289df79472bd948607638de7a9b8d486a4f6ff4f31d1627049d4beb692ba49a928fd91054ad87afa5a2145df783e272bc4d765941ee8e51ca857df949ec0c3ff1d7c45c67531cd566b6d5990741eebdf75214caffa4c066789e57b5)
(br 160
(pk 8 23 0x132a44e01e6ef48af3459055c9b3de299fcbd9f0fe566f0fdae6f654f09d7b7eb40e2f398f797f8d3fa569929a08bf16452b95613825bc3f2917d7a8b22ac08c09a29e57cb2f5aef71cf5609c466eeac89921018fc237a0f87efa10e597e8a10f9165bc4ff62ac1bb694daf7fbc80d3f94e4c878f5e6bd2780a67634ff484cc320bdfa48a9f1545d66ca459aa7fc378a2fa49e27572672c2a4f355e9d2bd6515bf2f9bdaf1b)
(br 165
(pk 9 26 0x355ec4fff32b54bb3e529b34c860e5a038bdfe5a673d07a495f5d1b07ffe7b1383de5665746dfd2365922fdc59737f8569ba78bcea46b62967264f79af25e4cf002cc9384faa6bb3b5980eafb51ec13c735cff45e39f459f31ef17c3166f796430bdd596462b13d5e6bcf9f73fe37244fb2eb9f5af19dfe7e4fd1c7fbcc0529caeecbca2c7e679e24eb333cac7df5cd30053c272901b2d7665a9a9e4315bd9fe7e26619abc82759765e432571ecf32bd8e5786cb1ef073c93d25eb9f0b2db687b1b1f41359cc87ad33d6b240a271fbeffe59cacb351cb37780d3e4219d5635e7ee118f1b9df2360e0131c99ff2ad66f646e7f18e55ebbd6b30075e6731c6fd1c10cc9af8dc935d3be6a447b26eb257799ae8da79123dbbc7b0735c1e673a86e5a4cc94dc5e13beaccf459599081ecab39f36a57bcc5e1387264324dfe3f65e52f47f4fe09b2b6a9e2bfee7fbc49d3e05a190f6a92276aa4cf3ca5965ec27c5df46b839ecba8cb29fc4fff01cd51692d36f)
(br 110
(pk 8 26 0x7dcbaca270dc163f63ba41f05fc8880141d5c0fbd16af4ab1fdf85a1fae2361e1b83e3a2d11ebc240fe28da1e8c95c7bc5a0f6c6db6e9c60dd6eec2cf1f6a1e07eacb769ab0b5c25905c7e15a6e2361ed763ba5795d366db6cb79aec37731793731d14d4da81ec50b997c916ca27c726e07c3bd0bc3c4bc10f5580f9fd5c17c329b5e132d4fffe868a304f2b2c3443f69179b95d3f9b76aaf1640b956aff317eaf6615f0daf36ed4a5665a0345dae15bced8a67e5994c1df33507bf6a3d412cbce3ff)
(pk 9 30 0x638fc5d3d46e6eb633899ebda8562174804e76573b24dc2e0edd0f15e67415b02fccaf24caf3750067b8c09c9655b137244e0139bb25782e6aab8d4dfeb01caf5b13f99256cfcf393ae95a2c02a9605e84de7d298562102c6e3f6aad95eea37b380b010f14bad83e098e79dfe31eb5ef92c6534dc26672bc1ed563ed424df9eb9d6d0566598f484ff5f4136f1f9ebda99c1e8da6cbc41f5afd00924260941356a926d8221fb4a4bf4aecc59299309bf714c1e57838f5defc615f97ccf78da7a5345f49166f14d647d521662ef4e95798c3bc70a66a8b7483d8cc18a65773ed4497e70ebb21f31adb699d8e3fa3b31b79e895ef39d31e6b3943cd641d4e0d71c538abd3794e7f3f96de695a642a12133e8b2ce1343cc54cb5c1ea47e17d99bc93b57b861f84e3fe1cc80a2b8d5a56f179cc594cbdc460f1aad95f5c2cbbdb5c57910d3615ca713b561b2b1c5564f581ce76933789d4ffb2cce7bc97dad)))))))
(br 155
(br 115
(br 146
(pk 8 23 0x26c262f19945ae53631e2676c2a79e6c909efc333544fcbec79d58b96cbe4216b3525660f93336be513ef958fd420b0c9c415c934b1c0d35969fe2e0bed7c5db191ab45ddeda060ad136c16cdaf9a9ac198b44db53644bccab466da360f8bccec4d717a499c89b4db6c3ca6316b9456ca64e1ef2ded866b8cde7b2e559becd2de599c7a270794daa86222fc63385645d568c83d27c8d)
(br 98
(br 121
(pk 7 17 0x32fc1998bdaecba578acd0ab1219a835d70f156439336156b8ab9b1ac599a1ab3a4af89cc53142f7e3ef2d8d0d4d6a83f68d792093ef6265cd937aa2f8793e925e7a316cc5e9b04cd48baf8bf9a31db198bca6672aef)
(br 111
(pk 7 24 0xfbba5f1f99e623d298efd783e22ff2365b18a3245e286d89ccf0efb6131c0bb79c2e8e99be2e4e8a254d78f023f85eff5b3bd8a5149aee524bfefc1812f1b62f321fc3bf6f3ba3afc0beb50bd9e5337f9188e38a934f9ac231b414be110f80be2a89566dba109ded7b4d0f83)
(br 71
(pk 9 28 0x33f29b342b389af2dc5c8b49670338c0663558fcbe8c87ef28b6af29f6e266b5e599a66cae193faa5b0ae965f79ba6ac3f6aec0aeb354e8244d7389d25e4a41e17369e9a6fed264c6681e09f5917ab0194daa633f9922e540315a4c2a605170ccb59e9933ab0ad0516a3f8d6acdb645f93318ad7e4d16051935db2cb2647f45a4ca615a4b4b8cb9907a36d5b3996e2264321fccdf39413bab13b9d9abac5150bfdea11d358337c45fe77705d8afbb6b5a90289d01b34de28938a9ad6fc0cb89327a5250af9264d17c0c5afde9a487fcad30b6ef7ad1722ee9fd094141e1fb7c6f85c3f40a37fee07e692545ce34ca91bf21fdf8f5c9ff0fd1779668b538cd8b48d8978b7af197afc60f86c9459a6fa6d265dfb2deb8df28c911718107c814a2e765b78a5b2f36a99e75499496711f3)
(pk 8 24 0x24cf7a62a9b6a9182e922f26dc1879aabe067fc7dc59a819032927aff2732bfcdf6ba493ecbe2bfe0544b90e6c15e58ba922bca58fbd7b121936efda7de82a182c2b37cc5f6cb864cfb68b26bee77becdf28b9d3262d78a24e13f061a7c19124b79afa6879fe8ffc310283fb5cd69b268967e2d383625a9c1988791724db356533efc712489a55afd0ad96210c9de6f32d9e5d2f03d4d1966f9))))
(pk 8 29 0x354ffda6afbe29ba6c6e0cb648f797e7a778f36d92673593f8c927a628bb44710f24db099e484cab6130329c15c586b078ad9af9dac1bdf3472979b28f78585b2b6173ef7de2759a6ff45c194982b52cd59b281b1094ef36ee4924e2e449de3d3471fb835b7958329c428bfb2d81b018fc44cf1bdc53fa48bdf69f198d456d83c7e06f359566bf05ea566cabe0ab287f75a86d6c9f72f1fa857ef10add450e6afc1fdbe2e368654e3bf83057835f9082f714f13de2218b0a8d14ff7c3afcc7ecaa1108565f38b83d514eb35f8997ecd3834f150b2e945ce4f65155f93c3)))
(br 171
(br 121
(pk 8 20 0xac36ab9d7a4f2bbc8a7354f38e0ad493d4dcec53d24d1243b6639d44f371999e3673224d2e7a24da9886d0538937f2298acf28c8ddb15ecd2b93de42b224eee84ba8df99a356f22d6c9d453c67da32f96b830a89ad8ce137a21adfa38a9c330fa4c12ef0a37e1e99f1d8d6dab133379fc6b666298f324c9383f85cab17f5fcd134de66953184ed9be1087c672f024556cef3326ca72fd4cc5dae6199a8d)
(pk 9 32 0x18cf3ff14736fd7a520f8fc9e6f1f44537ca234b65b1b0c2bdfb4419bfede963ac984c1e28dd00c511b9a2896b81111749d4c67bd1de1379db3fabf918058c66675113a7102ecdbf06cd95a9f707eecd522e3442c606271121a98fc86a403a745737defd8b40f570d53950666bd4576ba9b8fc9b224def4a89c2afb53279bc2be35d7de1a3459c121310b9debff1362c1507df7945eb23535967bc067529c2c7539fcc4eba452f9bc12e0c2667079b60a5efd8b66c2b664f0d3d0cd8c0232d777f078054e9cdaf639bc7e5f0489d6ae9f62637ed3ed9c3bcab18264c7a6d13f988bdc2febf333efe0f1cfa2bdc19f97fce0d2cefd33bbcff8b9760871fefba33a7f5d67629fd83ea300c5c77dd27a884487d75ee1999c7bb18cde634a41e737f9bc7e2bcf5b73463ad078cca2bd0641f231f97665e69bacce653292cffcaea71c5fec65363b347e0d9bc5f9))
(br 111
(pk 7 20 0x1c1b285f6cb61f1a7796ae88a1de89cae1aba93fe7fbd108476025246a8a7f14525c19de228daebfd4c4ce0cb622ff4fe513fd4c0d8985c2a86a738365a1388ff6d3994d253ebd29c847a5dd42711fe29f8b9d7594d653a857a43377a640be429d45ce4f65789cc44af7ef3)
(br 87
(pk 8 22 0xbf4f73bd1cc4cbe43273fc3c124580dd693ca3fd3c3e1093fa7ebc758d2fc2ed532a93299cf70b3197bfe1a1ef9202ffed97b7e5fba81ed77f45bcabd5fe581eb6ba9b95e2f1b204ee93a05e69519a6bef4a54e951390293dce8b1ee275ce173629afd74332ee307fff90a8357a13d7afc9e2d5382d6dd1cbebacd3af8305e1343d24aa6e7d9ef6daa17de9f7c65f26d493ccd23635b6bcbe094dfcaea286baf5183c26bb3a81ea5cc72987c9bb63ddde7d83d6cbc6bba549edf)
(br 94
(pk 8 22 0x3832d939eea75af2283e67afd0d4c9499b94cae22d57a13a7813c9205e8e784420f2ff345ebd229cccf7a61e8658fe44d383078a2d61edd6d03c85a3b56ff6ba2cea216d58363e68afca2bcf781e6b8601bfed84ea49bf98af437def7ca5b4b442b724b024986ae5ef2ea29ded75fad79c57e5d3507cba1ac99363af4be07c815e69ad5dee794979b294bfc1ef4c679f234dd167110b836d358d2a1ab2a1b7eb5ab833ef5745b1c424f74765977c8932127af4fa69e53fd7f9a7fb836b6f)
(br 185
(pk 9 30 0x7dd9435706706062bfcd7663ba8b7aa75706a39aeae6b9173453c36389ee45ca1117b29eeff521ddf1d9bf73836b0f4f77d95ccf4966de951a7ce7debf4d657115f8bfd7d794a2d94cdff0adebeede78994a9af1b2747def7bfcea46d495deb66af5d1d372e12d48ae733d95af4597d44ff092fde6f14f3eee745a6e57292ec353854cf2293fc87d9ff6c9c6a6ef7d1613de9ff0ccd1e97c3dff628bd4e0d6384ef76adef95e87fa229de70d81be26a5eb4c0d6f45bfc455f189cf7b6abbc8f48cf3f6f7d0d1649689c4938e035f98f832dcf9f6eabb11757de9aa5763b35123de6e7da99c1b583488d15b5eaec269bff9745eff3aaf58ea72a792ff29ad3c84319394c9bbf398bfc5af31c6ca71c57eff84f7478dfdb0a6d79396effcc735fc26d7628bc8a539be13f887cff0d327706b6bf42ed797c4d33d8a0929d4423d51e9694ebb5e996ae2bb588948a3372ecd4e62f71ff9377b8d774577521f98ef2f1453701aed3ebf3ff35174921f9af4a6d924d59ef132a2b)
(pk 8 28 0x3c7341e1eeae0dfb078079524c5bd434dca9aebf2d3d32854bc897e468b368d538020f63a4ff835924b01ed52a7bf903c8725e537459d43b53037c424caf14f16caa483c5bc552e07b832f9e924898a237af58a5d3be5388c3deb344fa01ea90ef4bdbf3ef297c7cd03c77913f63de9207917ad5c87fe37ca725844ad234f9de15cd1ab590c9f921d9cc5ebb5338309194df9a230fa4b830ed0534df701af5376c63cdad1a8f73e9975c079a17dd2a6683fdff91ebba229253a4d3665bf8d8f2651a0bfd98a1e3de92a2669f473ca5f336d916ae0794f327dbbc6a1e9de51628d03c7adab64fe21de8b5703fc849743d4653ff9feba5117a2def8f79ee92fb3aa993eb6bb492f914124b1316c127d137912cd69ec642f3)))))))
(br 159
(br 115
(br 146
(pk 7 28 0xd752e33434fef5ad008768d83e56a9f1de126b1ef668b4366de67a268afafc275ce2ff8a644d66937250c5f2f012beef1b9f6a613427f103a08743c290593b5a92535fa0ea84e03c65db1)
(br 98
(pk 8 24 0x1322709a9b1ef0383eff1d534b4713d1e2a10ce5cf09e25b7e936b2065436673f9bd30cf177fa6ee0c94722e4ef9d8a75e2656477d9ad6aa2c6789d160fb9c4d2d6325c9013fbc6b8b799ce5e0f16bcc193bc7ec7fe3a6999e6f0389af4efc4d8a725b5679ab563508f7884b6487db892b2592bf12d92ef00efc71276ac300c9df2567c0b3bff69df4fff69ff4c9bb064ed693e2b0482ca4a11ef8601f99f6d7e322ee22d4f02dfe636bdde68ba43e29ab4a58c4e2286f3389f7250619fce435a2692c259ff0e2ed99750996699382c7dc94ec5e498b90419f31e64e43629c9a35a862cd5943674d26d648b13898e3e9b564c20db13ff966834f966d6268568b209986613191a58eb5e330ce6c9226d72df883c3596909a23303e6bcd1470e967321bb5cd6ef9f5f)
(pk 8 24 0x1364fe5cef5b7a6cd109269e0ad9a4607afb58965bc613d981677bdf1ef5b5990496ff58d494e13856520b73f9927ec2a9933c2f5210c5964b300cbed916e25b4f17db491e05a581b10866d12dcfe1d80c7a1345c194fed43794bbd3ebe24db0abbc2c6f29efc61bb606f5429fd97bed9654d9109a2135fba89c739474cc90dd0454bbb19275466c9751193897728e4183e0f1a3ced7cfed56374db264964f127aa4e4920bcecf799a5906ee2b7f61a20cff8664f7e5fb5f9c3)))
(br 103
(pk 9 26 0x6213b360f23630cce8b4a76665b55b0ec3e8f9a6e4f17749d9cc727b21d77e62a5cd37dcba3afcd02853e2aa5888171b74737a6e4b90dd2c64e9ae3f5d95d7ea2dde5fd9829e4f9ada2c7e0e499050731fb26f52311649c938a6f5f9998c9a09a09b24b4cf06195d6c6936b632f8cb7e64e4626acd7e07030a7b34dc0e40a2690ff87fb12743e5fb19ee0f2bada0f88999b08f8a281efc70c132319c95e836d847262e5e8ec630d57a1a7c0de7925ee7f48667019bfecbf3dcce537a6759180d32bd0ad6d3f760f15df6ae9fc66674d87c063d4f8765369457c7491f8af0c0d15eeffb0ad4e7da499df78ceaec6d55bbf15d8e037b90d8fb55a5f9881c270f46dd2ff3aad858131bccc16ba724ea62e906db7d9efe79a65821e97ded92c83e232bb1b5e3366937ec9f7e3ae0d3de1d9769bdf996ffbd2365e0d0cd5dbcbf8604bc57fe6d66d477e6b1b2de613335bc21990ef5fffc6fbb0493a753fcb4b6932b3fdcc4504536f0786e3d071dea5c5d4af14cc1a81429bb04f499a4d249241cbdf6c8144de8e495b51cc70d07a6466d787c994309f644e4b)
(br 125
(pk 4 7 0x6d7cc359a1993ba402947)
(br 121
(pk 8 24 0xe9bd9b7993c8ce2c66b0d060d3c74da9381ccd237eb60f13d7a92570e94ce65fc11e7df83a336b2d4158313527184e6bbb6281c1eb7ae39d4b09d9a231b3cf52668887c198eaf8bf498670c8d5abcc2f0cdd73419b5ce675fba9613ed487769b81c730d495f066d63707836d8f70dc1e46822f4fe2d535daf44c2f86ad119af8ca673412b874cdcf8a099b51fe36de16afc370788a369e2735d98af2fe18245a4ebd03f6d669b86b1)
(pk 8 27 0x7afa7cc0eba1ba7c129e66ec94884ae62bb35d69d6991f94e1894e4f0ed362f079acf75edfa4a361ab79a2741f08d3c33cd76447762cb1b598efd205079e71b0751b35d4e4183e410ed7a0f46dd93d20ddb4a536d59a134ff4ad8b589bc9c275bb31894f165f3b209de95c8ca42b2fc86b252b3278765f89ed97fcc2b9d4579a696484e1de927ad521badfafd5b2b948597e4497cea7bc6f63a4874bee73893ca5aa6b1666e4d319e6860b8ad5bcb4f56d7e8df37338f7af5aac72b885255e4307815f99e4befcd1be0a030066e4f35c93a5b666843a5462df993d771826af2fcceae3cc9d487553b3da98ca73f0f49ba0f9b18fdb55b5ef482bed466530599d7aec8843b6586feb234163297493daa6b14e07162fd4ec6268dff)))))
(br 115
(br 171
(br 146
(pk 8 20 0x33288035580609d3768b74b07de619314563419ad410b36b88e2059f956058199ebf37aceec63198d144669b73afd6aec86d8ef0af545e1d22b3f0df219a6de576bf032160f7494495fd8f58c0222676dcd3ee0fef2425cefcd02f66288499e04aac5a4e33999f7a32097a6cd0ac7a7e3efdb8a4cb34a3e6341a5e0adc5efaee2e1689fd773bec65a20ccc26ef2ededfa227b60d1da33779c7544177dc2134a26f848a55606ca786334fc45c43965a66ed368327aa1388d0254ef7c0f13fde2ad9b6c8f60f6b99faa4d978108fe093eed355ec1d3a101b15bdfa6932cdf3132e73f3bc1f078c0a5923f49d8244ef216515f)
(br 154
(pk 8 21 0xdcf1b645ad9d7163d1d7ae46da93523ac75dbf5def0a75b2f4dab0e2e1b618058b7bfcf0cdd7bde4622135f2ecbe0cd040c0213b68b93f2c8b209f8aae978a7c813f2ba10717b65349b57665985fe7ef0fb99fbc9c3fdff00db4d88a9a19afd1750b5527765339c9cd5d99ff74131342455aff98fbca604c1b643717804a416f3068abec8c890dd048305c4e856f594d7e27d70f)
(br 98
(br 165
(pk 5 14 0x1af074cb37deb669a07a9d5b6406eb19e699e5b09e5966d7aade6048cd647bf687e5e71)
(pk 9 27 0x1f635fe656a779befbf596b2cab2b51f8b6ce6c1f058ad7098884ece8679238b3ca0c090f9f77e3cc13de1de6f9a241b2d2b8db15af7381c792a530fb64ce04a91d7e6bf5ce59266cccf43ba37cd50ca0a5a0b93fd31d67e3d399cd3caec64ba4e0fc25cec5d712c85ed356ba79f32ad9a3f5f99812276d1f6f21219025c096a94b4efb54f34d7a6cdc66d7d8f7a6c1f37d8cc3f734feed3884c75c5b199c0cc657eb5e0b6b574705c99e7378ab678cec6d79060f3799e2bf22ebaf563f138ab59a74cb3ec2786669d3235d6b88a9a317ec4cab35e9fd8c639fe9a3bc050051b9a5cab106c60f95609d2c6bc3157a5998a4f32a3cf4b0f13b5e416cc3ddda5fdc116056a74f2f686fc33de1ab75b9c4466fbf6bfd5988dae036bd678de6bb1920a0f4db5e688b74b098accb137a59ced8ac609dad7113689957ff6cd731ad2f10971fc4d078ef8609bed4e8f5054d59b9ca705a84871700e65decb7dfb4a15202eb43c44fc87d1c0ef877bc2f7084ffaf0495a9d7b4dadf1146c4e0f5c3ab36bef05ad889065fb1b28dd074ceee1fd74cc9b166fa24119fda649eff4fe8f4e37bd5633b5c3307c1232f3edb4ef632ac7e7d1628cf3783))
(pk 8 31 0x77a56a105dfe127774e9bd30659bb407413ed057f6c95613b615336b83ef6aa6d88526f7c1909afc06b46f8a67f7ddd84fffea419fd13ecf4cd3aea8fbdb2bf4eb5981b5080d75aa3d8c9c41fdd9c0afd1909b558cb47ae938978db6e2e3376af86b55ef8b07f074986db6efcd1ff9a067f981475c641fdb5a1faf8ef3d5266975de8fd1d4bc1ffd97c07fa295afce3604d717e7eba5f38b4b00832ff8b73acd4e5d668fd7e161167ea44402afca74997f9a591c4b217c189c7db8802945d47a3ac64590b82cf4d3c4f058fe288a3749c9bcd174b0666f59a2bbb65394b824ce530dc755deb99a265b83fe7f96d56be2fb5504f7f9c3))))
(br 175
(br 154
(pk 9 34 0xb28b4e9bcdce5bbf2fe664bee032f8d2dea9ab765f808fb8d5390d3c25b57d30582f5f07fb6bf44bc3605a1e94f31f61950be5e69912d519caa934712565e993b6aaeafd2fc98ab257249c9266aeaf82e2f0fee93d4644322c8bb65f019f4444ea565262c899a39568b868554e138320385cbef4ca28bafd27e65fea8962b357c807333f0499a6b83ba467ba0dfd314864d1c0bf913807536cbbab0bf9ca101e52efde1485c06a702575448d89927df2daebd6cafbc264b35c86432ef6e4bc84c8cb774d56722e44a201a91384f27e6eb20b6ae8f5e402521b905afe64f4982c758989b1a510dc02520b27c5905a1b2d952e93925cbc443c4157548bc12cb3385317051713bcbef064260fda8a1ba0497c02cb920324db0dc071fc5e2f87a0927941339f680dddbd31e805a51ff904d6d3c9941496527b3)
(br 98
(br 186
(pk 8 36 0x1987575376717f303f57817c4b9e25c7bb94b874a69b4679937fe8383abb14b7cecff471ba4b35eb400a9b19faf54537acd100af029eb65c3ad2e12bca02b9cf12e3ddcf02a6c4b3d60f4362980feba965b7fa9b05c7bb8cdde0175d4652e3d68b2e53c612de88f5db226d7af2c7ddd3f9eb1d2ad36c5153bbc105b97d78179b0172db63decb85692e6f1ee294cf3b847fb8a7f58972db4b91bb64d79173b3d6c511c10926c44b4b63acb8dc65c1de6432c1f9a296d2cd2f5444b4cb42bf1c54db2d9532f1eb8b7feb9d9a1d2937711108fe94dabeb2d2f35de69b04a893225977cc3a2f11b145feb3575ca2be7fa5a465f673145e675b1174373b5b6acdddf3bb31cec848dad93495ac9fedfa338ac9599a2c670b12c0bb6df966bfcb9e526a713)
(pk 8 24 0x19a77952d1bbacb0f5966704aac73b1305afa2c541ba7f659684c7466e936aea32271afce09af07ddda3aa331d6fbb9d3277c1ba07f343736ad17f2cf33bb8ac5e51f2bf2eb348904be7bc14b98aa612d7b5ce04b43df0c673d1e677848f4b475b608a77a20e89907a40e510bacd6cfeba0f2c8cdaf4efac9b26886e06fa5b2e74c09f8142dd2dc08b517bf3893c6baacb5a5f68ab2f369ef65ed9ae44a1a74cb4b79653338f77025a5b447a07b5fe4cbb2e94b21bc94c9e15b8135c3ab7044f4129b5d976d5b559d265d976d3a6f27bc19dbcd3ce4f180f002b16da6ca73f85d04266ae936409c7ebc817793d2f87a6aed134665b2f329fcb1516bde1ee32336c2774f2d5978675f5bcd0f3066c442fcded6594dae1e9b4b432c7e8ea4c5fe9a3))
(br 87
(pk 6 21 0x36a33a85de3324838efcd1d67bc759c0afd113c32497a4ce2a41613e1df89ebde0cb55ab10bca4d7ecad2d984b33b4cbf53bef0579603)
(br 66
(pk 7 25 0x4101fccd121a92d0cb568b9ebf4cf3b12b83267390d86739d189d760e1b639236aa62c3df0502fef218d1f3f7c27e920a344e324873f90c96cb3cf198c0c8cea4ede44e8b98d6a2c3fb242c1f6c495b74b2c4fe68ba0a5a012307bca2c4c7517e9d5499cd145d8c7a8cc91ef53650574ea90c67436a859d6fc425b4f0d6702195f81952a7)
(pk 9 27 0x24d062e784eb73967cc8b852d9aca6ee79fbe17e1682d5a56ba6f7d266ee0d864b424f54f46ecb59c0bb061a3e6e25f92c2ec326ee0d96afd6d566a58c0cc58f4b353ad884d75d14f167a282c605cf58bf75de7a29b0480dc1921d3899b7e5ef268bb7bf6a3f46f7a799a266d46d5693a6b0725af7bc528316e6c9c6d8a404cfe1fef7818170e9ba41e55a86cbe137be7bc1bc1b923debf2797805d262cbeb21fc2c5f1780c9316bf6d56c7bcdf170bd6cea859db581778847a5dd5127551621d745d7e68ba89c535db4b3d7246aba97c2a3f8744e33d71d4036894c2495978d2dd719ac68b38a1751b819011ef09c39dc966af99c5e015f8984e09aacd1107758c3c99e935ca5cbf6b0a97b56cd824fe34402b3ba55aed250538cff2b058aa65aabde274649fe74c0ce56b8767ddf4cd5fe335e093faf8836d751bc55aa2f059c4068b93dab1fedf9c3)))))
(br 118
(pk 7 26 0x24eeed0e3af7df912d0cb35fba2f749e8d6896b8da3af5a74daf37dd2d71791913eee1368dd7e5106becdeca2a0ec50081ab33882ee876658625ba5ae7f57be0905ee5f97f342f0f8414458c6a33b41fe1906115f9c67f5c24f12c4e0b6adb03a0d6b7ad7ed2b5c2601635b6b52893b289a7d3efe59a417b83e1703ecd7b)
(br 173
(pk 8 22 0x9e7e7897d7ed77bc05d6bdc534259a5a936a667b29af66f91acbe46536593388d2091bed26b61ff064f525343f695f710a4f35942c9b137f67020b6bcf74fb583f81b36f1e0cbe676b4225f5b099ef6d618a3ab19ce0fed567da0bc97cb337c9e6782d6b6acb744635cf93cbb0406a6afcd2f567b9046e4184d6c1f628e8a6fb1c6091bc5ab01b156db55f9060fb362cfb41719aa0b7b)
(pk 9 26 0x1d048b7b3ac6fdf8161bfb6657083e259688b706b86644b74d3455df8b42e50e502e51678e27a5d2e8657c06cb71645dfb1bc574fc6845efd32d58fd9469becc6d7a665b6a68f47e0b1a7b816f621b7be072a22cfd32bad5856f7c0ebf0ec1933d66caa70682e0f8175a51633df91ec45c173e27c58a81df76c9ee1428cdb788eb509af1909f1db23ac4d1580c26b79f86f80bdb221bdb3ab1028eb27ba4cb88717a6c5299eed9508583a0b9ac7b7e0d199b657e9d8ba44b657d8abde532ee310a3316277261f77768a6b5422d4fa897632c6676ba4f831f67a9b1ac2e0729b5a9bfc8d1e4694d3d8041938db2a7fbc50bc82bfbcf13f3c6196f2917031ad28fa161f934bdf7e9345e6bdd176941738accce0ae2d95e4de0116fd944fa68e45e4cf603f825fb6412f79af4d4104c5c16b48bf91a5300846b4a625afc022b0e82b2205d448caf7e336bddb2f7cb366b2bd333a4c0c0bb361805a3736f7d52f6966b4174328896dadd22ed627d529)))))
(br 160
(pk 7 23 0x15c1be4a7216acab6379b28ab2fcbf0487b85a64017a7efa1b2aca389a36bedaf1aa68167a014fe05b35ee3eeac8b558357e558f7a6d926cae4cf4c30ae559f4c4bb2944857aff399a5ccd5ef4eb9d266f9f32a39af5c1954ddfb2b5c3aff02c89697c125fde046fcefae12ac8374bc3a66f7a524f0d433cba4249be0cbe1d139f879bcb233)
(br 167
(br 111
(pk 7 26 0x18c37c75ef33a09375a706a639819e88063b33b26686c21698bc5f1d16df8bede0f7afa9fc453ff91b5f8bffe2734c6ff1ca2d27cf721513fd7e1361f0ea3651217f8d17cfcfa2f29d7a52576d7c8ae5451c2af6ed4173ebfc54a2f3e61513f6a4b)
(br 99
(pk 8 23 0x53c70f48445f92f8d2f6fccb373e97a7b94b824fabf42b5f85874f2b6da9fcc78b49b2af4a95c93004cb8ebad5ff07f7b2f734e0d7adad54fe1a530a596d681b0af89f618fb02b0987d744416671ae0cbe78bee2daf9a63b3619f65ec45bec9ae0bcd7db545f29b13ef99ae460ef908b3bfc8ddd272f4fff2dac605ad002ffdfb5c3a9e63b293d9a27af89de64b13fa7a188454e27a9303217b47b4627d356cf38c5d5b2357f994b5457afd5c4f79836239b87dff0f66f044f5d3d99e7df62f8ca9e5ad5b5574f6af13a2cba5497b5)
(pk 8 22 0x9db5c86af650ec637a63df8af7d2f54e7dfe99174361473ad8ec6531be4f2b7c19aac76990daaa162b29f47eb66adeb47195aea11be6310b1e5c195ec5b0213eb9337437009f4876cc7bd6513264d308abc9bfbd8ecaba0b5709a51e4cc72bd6caeb5e1580d0ca7cd5d1799aae076207d4b9440b863e71d26d599dc195efc4dab8c437c9a64d15c31b643ee0ca6510ef147894ca38d650ed267d5fbc9f94936cd53a0fb563f62b1c3df36d95c2c0fed41a3115c68f7343b6d5373dc7faeb463c309caebd6576416511ef6390a7f3d826bfcd2daf49a1af7dc54c89fa444d7b34744a2093369d1e87b7af208636bf270f4160bdd14ebad8e5bbf2680a2f6fcfc1f9ead9d27440fae3d89f6bfe5f98abf1a52c73b27a5bff53a4b)))
(br 194
(pk 0 0 0x0)
(br 111
(pk 8 23 0x2fadf893fa88a21f4103e139b5da2283e2bf288b5b5b54fc714e4f06df604d7dec27f8bede4676d5f6add84e1a07e6e7dc35681c7bd28f6a71077efb764fc51ba28bdc78b831adabecf653eac542fcf5886b282fcb0cde09afcca273d77b0d2629c1b0bf3262c53cdf8d1272fbe6503632129194855c86f609937869ef61d41235b277b14de2f3a9430da504ad97ca41f5dda8ec8a3e4cec064e55a4a19b59590f4acbe604ce8f94fecadfa2533a92bbd45e1b4a714db2cc74f4cbcf14c4dedaac8c7539d40eba5f5b0367b29278692c2cc30fcc52ca0a6f071799c8d8d972b289887f61ba8b3d92855db5795e95ff)
(pk 9 26 0x14d05de54ea6d6ca28bae97462dd7518dd4ccbaecb382e1a205f231869fd2d277933a8851f2f6293f06e0e13fb39183e33bbdb54d9440e3de28e30936f98b3190c682d37570687bd75ae076a91c14ae9b9eda57decb3ea2e21f6482ddf3b6431028d21ff5e89b3b33f9691ae8babd1993949e8fc3d07ff15cf7886ede78ecc119bdc5115e7bf6430f78693fffaf3f683bbdb86415765729d5709b566cdadb29d0f8ce181fd5937d25debedfb0d7da1a5157672195e33c643158bb927b5aae97b90cf467c7053cc99cf7694af2bb194f6aefc86afdab9364ad442b198d01a7f5d26519b4f44e8682138bde58e46031fe94d2f5ca67da9c867b80489234d8af277628aedb42c575db3ad02c15ddbcf793ddaa9b3cdd92ee15a9d4ea2d32c77b31d7627116b918fd166d3d3da2f7a79853509a24e53ddb190d5cbb8847e35d5f54bb0b3c235f1e3a2c67da905636bdb31deff9e63d37fed009cca6136a89d198847ec67daba2e182c462b10ccd4479fd9ef2d75cd)))))))))
(br 146
(pk 0 0 0x0)
(br 136
(br 122
(br 115
(pk 9 32 0x3b8366cccd031d5060d992070ac49c1356eb7380c19495bf32ebcd7c09c9805ab5dadb4b493532bcdc420c0ed7753932818ecab7be39c55c91dfcc55056510acc9d8263f030a6ea3b1121dd08ea49b60273f9e39dd4021dfd9ffef8be0e3d63b8cdded78ef5d695ce131dffdf6e618823b0ee896b8cdef9c956ce657bf963ef089c1c9aea259a821e466890ac7eb693fecd7db2b4f556c8bc3b65a77cfea30033b86cc103a1878b067fb4b0c0dbcca682bf019e62b559775d9e472076f658c83c097234f17436525af6bdd8d4ce8a59c09c906cb0ee9f3e1759ffdaefb0790607706d5bdf65a56f601966034f5a6ae0b54565d375afe04f09ecd318e68d3b30d53d8ad8a4cc8ebd29bb8a96594de5d3389f8d5c64729e6ee7859a7b21fa30282b04b87e997be4f07ca2d28bcf672cbf4c990f1aeea019de4c67b0208a339d74c0f05e67558130203a4da3924013a998fc1e7599e19ced523599c09aa837becb20b3904c082b68e593780dc99ec828c0bdf73a9b2f4d4a59a393b17b91cc31bba18f64ff882ceb641beca2f7c0f46920743396f88fd0ac018ace754f3302b02f4cd1c078665b9dd4c3606e4c67d2cf2677b1a32446df249dc1ebe499261bc83d6a9)
(pk 9 38 0x10f2f36495e512981c8d05f7f37891479c3bf3770c736ec1c8bc12bfa330ffc8a9f2374fac35fb15e06e73fc86cebf01ea8afe4030077e66abc39319fdf218ab89266e1a8aff6f580d37210eacd86e94f9ed048def9c43b07d7ea6406f2513770b0ef706515b63ab3fde6fa3559c8e798725447ff52393cce37e46034fa782cd09bde6fbac1a32d52bc16d293e18a84c42396721f38ea4ff3dd9792911d9637c13b81667669f85778ba4a29f39795fa4e69264f28f375b9ce203224ce82cb391090efc8cf652f3662919c2c212395e668ab921a78a6cd3eb4ff01e0878ff4ff570eca2cb7ac1df253b30c55c8f29948e0701724e499f23d4311b178b286a0ece391c5951e68ae2be6f9e15e1b340cb36515521aa782acd19ecd963d76649893def81c07e67dc24ebf99c9549bcbd67d7de03599e2f242510ae51bd3c477513daaf60f5f))
(br 118
(br 186
(pk 8 26 0x33a4f9cba62ad76a12c877b386b020b36aed4966e7c62a2ac0b13049a23d5094b1bef694a6cffe138d90ef7f7be5d3cb0eeff259fe9d449f4badb542643d2d8ffc86ce43bb1d7e7608db9fdefb2fd43a9ea5f77043d55615c70cff52da0aeed77c355dc99f7939fe16573fdcf347fdd4d95cf51321db1577682bf9eaf457e9cc86a65165059983d133817d856d53813aff8f5b53fad9ccfbe68d4665f5fbb28341659eb4233abcfa9b8eb50bed9a1d8267a46b6824e2bb35aa33bbe1dc3bdb1a944356f669192cf5f7c3b97eff17)
(pk 9 33 0xf51a998c71ace7f17ae83d968227866ebc7ea9b5995ef3cce090e98dea0600c981e18ab0f7490d467f3447f608eba5b2e4fea63ae584dfeff8a2be00b2e510799cddd18b6473f99ca41e53534161d8bd74e6d2d04afbb16dd254d109bfd464af05825e30982c2bacef026f2bc161341ff96c3d4a5956735ddad7055a082e357a99c03fe5f9fcee433174acc3307401aac1f1982c036e1b2c2a8c0e1312ffcce8234a0382c61e12d15e4864dcd41e672ad7cc66707f8ce2eeaab5d87671079be01b7ea078e7bf9af0cbf25a84facb33ff827ea012997cee12a7f5b3cfe7099febe258e041ddbf5079fed133ed0ba56194c17792936a7896c635c47fca60735231d4c44c46350f2e9b383546beaf0ab36dbc6ff4d17481c931345c8a1a85a8462be15010ed769b33e69e8413304a8588d41ef7c4b377009c5aab66bb5e716aa7f0e94c459682f27307e3339768c86af062669bcd13af10ea083de494738ad6059aa486ae748d66e12cbaa6b5ce60b8d64c02770baeb0c66bfa6daf65ce21d79295b1dc8d04e7b475b3fb))
(br 110
(br 154
(pk 7 24 0x20ad97bf8f4d58134caf178f577c3c89632eecd372cc3b96272ed660b2bd3702782e0ecc4a0b3795ffef39176ac8acd292581e5d81da513fa8bd37869f0bfaebaf21d4fb8319a0b91cbdf735fc073eaed8acb35d7f724312ffde9a7f2fe12344e596a607896095fc4e0f8a5ffe0a7c838c65fbec65e63e7529fee7293179e2583cffbfbdf6366a3)
(br 178
(pk 9 25 0x1f7258561fe3887d4515733cc731d5efc599f1ff66739c1a934bb1fd6196c77df97caede5d5fbd4b66a9f699ab9d6daf22944ea1a8ebef2b8c60afe0e34b60ca53f373d4de37b835fc8b0d37250e0d897ecd7e33039a659f1075febfe581fd8bfcff5b6d31bf19b983f9afc6335798c6a7533b62bc5057f65a7cf50d5d4be66633f21be9eb2f4dce657eb86ab345c29b37ae39bd3e734ddeb0d4bfc7cb2bc9c621303996526be412b1ca598c71fe322b9e7a2cbb9a606417af1c9fe6e03c3523d6fa9957852276bc1f9df20ccafdeb05167fe20a9fb9ef95e530daf17f6907ca998a8241075b089aa32d780fb7be92c5ef0ad375b34d96c752b47d9f1d596fb9fee63517e32d8f4b4a6cb4dc220e460f8bcbabf954a3fd0618a99fc7faa6c55f2ce77c6baff9e7fafed728e57bcb9de7a9707fbf044b97cdee7bbe434dda51e95e6f62bfc82dfc42d75fad10fcf3d7d6b341ca2897f7f41258fbfbe829b95665fac424de1afc5125be825ad79f3e7735d6ce727cd)
(pk 9 29 0x17e4dd4a1a8f72c16270f79c6fc61a8bd7e5b0f8609497ea6317e966bc2b6b8cca2023d09a361e12cd5c189de2f22f1ea3ab435e928816a619e69766dae45b2ddcf82943fb5d3be296ee345d96bb19b36dba4be07d349f6884cafb462cfb99f71aa7f625d15f15a52b507c5a1e27788ccbe517f86b52c09aeaec027a9b8ce3673195fe533bc4e571152c303f681157e307a7cdf6d2bb297ca273d701e4ec6fe1ccc70f2595e086a3d36957f0d94e25f818bd4d299bba0e334d77c5337b31660b29718afb59729aedea6884d9683ef8ff1177e6b8d944b6d0f3bc7662ced95fe98d784b3f8c1ebb65fa9eb04ca41c75282b056af6880d82b35a688d171297d76737f94cc5b566f534700a9a68fdef7cae378ce6e423b85287fe5309a09445ebad717f1ae5d90805b6db5e4653ffeb413d199b7d46d5784d074b16c26b33d411efff44c8fc3a6fb6b32f91a08df37289b54acd098d57496199fea51dd05af17b5d94c79c2bf68eea6b346a3de1591aef95653288bfcf00d42cf61ffb2e823df8ce66d12dcebf842e7356694de78cce619e32328cfba8f5db12c2bdb7d7fe3de623339ca7d4a27307)))
(br 154
(pk 8 33 0x188490caefaec8f9a257d948675d0ed4d3987f3acab37a4afbe76ca2f65a7ce48df682c6a53a5c966312fa85e25b345cff059cd96827d12c07190c682dfde79473eafd326f3acce5fcd73bed3f896f5158f55280faaf876a691a0a4d4a6486b27ae33889d2181829da72137fac6674cc318e3b9e2c63f67ae531c757eec85f667a90d3b39a65f79a6bfd51761928bf1722b2c524b70623fbe232650b019f43b5f12cffc62f765e47268b14fe15bb4f84e664946cb11d5e19ca2cb34ba7cde331e80a0919250c9c07370ff4178d97347fc45b443b07da5656b989ccab21e30f77033a5fd5f79a69dfda07f05bd618991205ddbed3fa7c524b5353723410f)
(br 194
(pk 4 13 0x6b99c331fd48ca25794a3bb5eda9baec47)
(br 104
(pk 9 27 0x27728cbdf03b14ef3eb8304ae9bd604775830e42575e7eafa9efb9f4abf95c92a131c9c58124b3c239fd5179a499531c1c1fdfc12ba2f25863cfbf02437c4bbd37eee1da0a539df534027f44b158fb95ffc44872669894448390c0c6663377aeec894466297daa69be6d19e6cfec6391d937558e5c088e2ac1c55c6455aed8c56cbb65d33de7beda25b2c3abfb5ed72996dcd8ce462661ae6a6e23fd98e7237d4cb6ab5da493f8ecae37fdb2c573efcf3c2b64f4425db0ecfeb2d763de0e0315daa224e23a6eaf1c94a77bed8a0f337fd189bc30b24bedbb81d66ff8ee07151988e0f7db1bd44b825984e6a52bdf3bd8ab46d12c1d6d79e7282805efee494da166db026d0136a9816b682e3ff37c559b6eaf96deb8e922f9b7fce040e73db17eef5425b690537daf6bf4ba4fdc3411a5f53bdd9659a6f2ca7d4c88e6fcd3d)
(pk 9 29 0x22c170d271d2646724373acbb2f3feca431ab9e19bca2467299025d278eca1312c47cd233173dff514c49c6161303ea90c4b9b90dfd3ffcf18f0dea469fde7b37699a7bdf6119f5067eaff5fbbcffe7694a53fdbc37e35b6d578bf55e4b0a896cf0599b94cd0b86a4e5ef65b3398bfff9dc07317ab6acc06cacd059f8c5fe5f0c7bc940efeb87763d46ac671cde1578bfc3a6a39529eb0b86461ac91ef4fed75f31c6a7acbfae81dbb0d96bbe57b5dc9a5a1218484e7bffd6c4955e32641c256bffad053fad2ffadacc4a22f179289fec4622629768aaee7f0e426926a660ef866a0165aecff921379e5f6dcd1cb3728778d61a4fd99566142b59c1606c359bb1db40b92ca4e10968bd95b5f78c938a6ad943b7f8ddc06dad7c60bcd1964fbe8cb8537638784eb66f026cc420b3bab802ffc9d0539bfd1dde98e66eb06f7d5c1efb6d198f58dea25c1)))))))
(br 151
(br 122
(pk 9 30 0x10416cb738abd36aa4f9823f232548a34ab5343b35f965905e5fddf513a10b7858ba17ef81e0eeec300bd7bcdd15492ac4eb90bd763623d76b35453a36d60b0303f0f06c100efd96d766431053e4ed0c683455e44e9642d96d622e540d8a73a1ebad944e657bfa358d65e1f106e8fd4d37bca495653cdc0581941492f07fd4b2b3009d45d91905a4a99c8d7048d87fd518d6aab646d453762989ea05b7c36b9cfee338a6dd6b62bed663581804341e8302c4d38bc92574c463e2f20b34dae5139f3875f5d51443eb69b915a511b56a2f5fd96d54ac16d70183e5dfab14a905567907f699f57f399fa91bd7ed72ad241f570b3ea10c32ffca6e5788c9f858e48fdf019ea1f45d7f2ba7802731c89ad97f25ae3d1677f74d58175177877b122088f79de4f72f2d60fc490d7f3ab2e675fb4a10f938b2c5305373d47e34ae430b165e4a53cbb5398905a0a195c3649e4187f6b8687c98063ac06595d3a8858a79b36b9cfee4f2b915a54dce1)
(br 158
(pk 7 23 0x257ab57d4ba4a03494f90db79caef36679ef5492bbd6a4f253afc55ea2b16f125a2f05c3e14f9ebfdd8bff5abcc4bc9644a53370ae4f1fbd36390c145387febab04aa42c10d998952da29550fd5ecb9eb9bfbe63bac6279e0bf538404376182761957ae24c4eacced9729de4b23f3d4e1fb3d566252dcb)
(br 200
(pk 5 13 0x6b2173b2ca3eaf1551567f0494c8317059ce6b9f4f)
(br 162
(pk 8 27 0x293c7ddca6c7ea96d635e8daa58056b0e84dbc0bb1344a5c7a759066701dd5994976329f658fa6b4f01746df44654ce6227008062b043c0d2d8262db161f70efed09a9e52eba70c7dd5639043a085691393595692b63ffa8015eab4ab46d253e861d81666d3e347e031ccdd8f76084d960116a798cfe7a94bbc26df6da1e014903e0ad8742bf5c5117743b009c4af695969bbc93cf562708b7e253b98de4f7da7c3b43416d0eaa59be014a3a3657399566b494ac3e1eace9ba1a4a4ba7d74e66f5a2d4f51)
(br 166
(br 110
(pk 6 19 0x68bdf829b9bd8aa43566c7e8b43e578053e3d5b088443f122bc097da384ae4fb1262012d789495c0f57e3974e4af2925)
(pk 9 34 0x65c9c5931b31356bdf13fb9c51e6e89524120f17b598949134dbd30654d59b55973d32f4652b388a72ae71bec4a235beca4a74fdd6393e07adbf056bf6ee29e48a70796ba5fc9f65206b7ea338531bf27eaa13e95c26b5ae9f49c482abf59aa5b5e17378fc3ad726d662a8db5d7f4dd7e9fba3e88978fabadf16a6ea15f9f5e4e27fb191eaeb1720d6b53e92a71aca7788fc55ae9bc9ac9891f8b5242b394134c5e9bf55b4dd7ed7056fa0afa5c72f253d0936ae05c5ec49c68c56bd96bfa6e6f6bad3587c156b65868b5b2e0afed961789bb5a24b51df3d0a94e3fa52cc4ab8a61583f408b5c659c15c4afca52ee8b38fd07c7f422dc7312f5923493d2ccb1d966d5856d283e9245fc40dbc8745e1d3764547ef545b558e4e68e59fbe3949712101f9f47a1ed5629069bea0baccf4dc0a84de5729491a0a7ea2a70275916e9f4b24e11c4afebd33b5d961ef135b0f4ae295ac429c4cdda5ed034fa214913e24c4a93c756af36a08ff4e4a7747ec4b5dad4d0f79c9c59c1f07b76480cfaa924aeb6ab8bf4db5b123de52e9badbca849d8e161120f97756571a5afb0ecb3a12ce6e1fa91482ccf22a6ed671695e4e1))
(pk 6 20 0x3792dd4fb582f6b5585faeda01628f4a62962731ad690c6e14dd2aed8a38ffc406b1f56945e6b39afd276629a88bbce2d6f2bc4af317))))))
(br 155
(br 158
(pk 7 16 0x447bea7d4de637df1cfbbacf59324fc9e6fecb29c5279c6221665d322722ba629ba66feb321b0bcf29c0bf2279fbeefc86c6d5b1ca566f2f15710c132a2b557797a97e16a1b59dd293bc1f65bc4941cf195cd)
(br 122
(pk 7 17 0x2b8d5f83ee4571bf1412a2d713e7d9a59f915d4e492aba34c7e1632fcf415eb5b29cf5e6af85575ac1e5af535ea99a344646fbe794f6ac162d19a88e5c43f07b5ec46bf10beb5af11b31aa665a6685ed97f27f1b241a5382de455ae92578fc454a3)
(br 166
(pk 9 25 0xd63d73accb33d28b9d3fa2c6948e11394d3f8e00a38b1cde343b294fb19118abf8ba8e498e46a36b6d731df94470c90e5adceec94a654e19cae9f39139483d6ca858453ac44e469ad7e272974acbe0f29205cd2907b144df17d9c99da6d9a22c367116ad79d695a360b62335669933d247a420d1adde3bf1c709379a63c9817094dc5651c1a17e4b309d678e9e288de99415d9293155d889a78cd8c5be276bc66928d82d9a23ab0814aafd290368b38a6e0b2d34c7d6f89a092f98ea74acc4a5d9a38c98077e7e1fb1dce1c85cd363acc5393339482c0ba8a7d6c6dd71e38e1e62e8efb3928e33ecd505cf47244cc75b6817bf5b3f14ce4a23d6bc931ceb29779cd1a35e5a1345db5ae9263b6298246c9c870b3966a68ae58cec6665b3f1966605c3ccbf4e6c6b3717d40d16b5988cd1df696933477be29fd56c3b4f85c6f4f06abc733252c60b25)
(pk 7 31 0x18a53232f129eadce6bd457f1c234d12baee30ec02599af331faeafe5f9f0ef138241ff514cfdef95c562d9f95c26b38663d70ef7326312220d495e5d3131939298ae631135ae5786cbc57a1e07e6f825decb8889a04ebe307a360f9f44e73290b18afe6e6b9c87eef0dc1f28acd974dc1ed6299b668d78ef3f2bb37199e637307f9))))
(br 167
(br 115
(pk 9 32 0x368a416ba63ed673ac52a77b10bec672536a31c26b2d26e7c44427d27dbeaa477f365e78f5efbeca63decb9560aa031ebd615703741547a9fc8146cdd0ab811d362b5f1b7891b16a55bec4ac504bef1d1be9b73b0b523b41d1f63683288c736beda59f55485e24ddb29fca53ef7d7815a1108aab5e8280d97465420260912cd9b0e88ed93d9443e6d2322d51975ec2677728bef6709bbde8f5c9b1c0c6daa5a63a24a663eb8b7ef20d88df2303e17316bae877180ff37059728b5c26bf20cf9efb2ebf5350906c72ad4d07cf6c6032f368b71db27cd7ed1571b1cb47a50e5c892aca4e1075360eed2898adb183ea6b342ccd0a7b6e9888b5c5eb6be344f85a371e398f43667669618252c741f075be2d229fca21342eaa63414169307ef78c51af6632f06af80d982aa2529a9a55b59b6ed3c29c3b2ad42714641da32d63aeec86a4f32629ed92fcbf2f0b82f7daafbc5a17cf83eb6670ed764daecd5a1b931ac03bb520eca7b6452708e21a8c8e10b4602d9dec555f278f68361)
(pk 8 27 0xc29b3cc6c49a86095d7e435535ca69fd3e861da9a558f22b2643e2d4de8cdf33968f4de529beb95641b086ed6136c2b40455ac9047a5315c6f39aae6ed142359a1f46aa939503519cd8a8db5caada1363a6cc7c4398afe2aa62be378e966599851b5cb2cd3842983ec75db14c28c70a89e4da04cda18afae592f9520d7a1d28b563844ec70b05f0c7ef7d9a6f5e9fd5d83e6df10e9457e6105dec09f935b5c6366614f09c70e3))
(pk 9 26 0x4caa9567d105944697c0ac6a4d8e87af0ddeb5db0db4a3c470c375391550d3c864672f2bb293f29a35e29366afcfda573b2e090586e2f4134bae530fdc9af466b9398a995fa8e32ec1bf6eb0be070ebc5337b51b551789c62a333048d69576ce2907faf20c532f66a65f78cea6386d29d663671d6a2b4758682d6c9d48ca43fd2997af20ce411b8a91997bef20aa8a57c9b2f82c55011557796f2d79af2f2ed063d285c8a56b3b081ab4e2d2b69bc1b372917d36ae55bec1f8d55129178629bb149b556c693750debec22ac4a61bf5d7931df702e7234d7b798aba9b315c95474cdacec8332f2255f8cf263aaecbc6bf6d094249a7ad21805f6bec83d78bca22234eb8cd5109bc593a5fcc9a1ad8ab2241384be5db2e849bbf00c6b0fad9b1)))))))))
(br 120
(br 139
(br 162
(br 143
(br 127
(pk 7 21 0x45a099d0312d8e5d635b8e255ec37e1a28033eaefb1b1515cecea3ce66f57426ce757e89d1358ee8e2597ca4df5b83ee7797586f4f851149c08a3f1caea1338f504fde7e24595c538e40a274de9b9c48af2cf15c2abe4723cbff7)
(br 77
(pk 8 24 0x1e2bbea0710f390225acc57c727d12738ed9d2bc57ad1f48e66aee7117745b9fc857eb96a931d75169f27e866e738b33ad37dabb0fe5fba2b8398cd60fbc83d76784be15e68bf1652712a78bd618af008765d821acb5c60735d8802a5261cda5bcba74d0d0a9baef99c836b83c45636235d8d08458dcc0f4da24c707cc9f5db350e031ae1f058cda54820e1562f2c7495b7b)
(br 102
(pk 8 24 0x2a2156ade6919f223bf6e2e398b57c768f35cd622ebf19770516f277b15beda5f0488b1c9b8f4aceb0d10f9ab841256dcda2ac666db27ae163b1047bbe2a5f50c935cfa7599e23a933482c50a3b9d64e1d03fb18c516fa77e684e8113f3a959d60779f1da9bbcada083e679f4ef0e8c281c2baebbe4f22c8e5bc733548ee8701c744e007b53c81339d6e7790efc4fc5799a275b0398a563f33d761a26a3d1685409d687799b7193cd753741bf75150a524f73a1ceb6f)
(pk 9 42 0x20551c3b0662d8cd6cbbedb48aced9916e25dc4d03640e695e8666f399ba5264344d07da5bf44f3b854960d159d66b9386dc65dc2b00d5ef4d0d3cfa8bf106b3c25b787bc1f416df22cc7a274782406f4deccf1ddae072cee84ec43b2f9acdef24513f18d654ce92fb8710f6e1d598ee450a9085aeba1ad9772f8df678f716269e24b177a137fbe09dec258ac3932022dded3c06d9bdf8855671921c95bdf38b3824f8b07e43b3d3fbd80ec182af64f6f01b3efb25b6a4a7f33a2d96f15784fbab76597cc56dab6d73bc47f27c8713c3ef7e4870ee5f2a8b2283a64e5b8ef967e29fe18e64f9bc544ff21f1127ee8eed72f9adf667448cb9f09c35d2e6f2ce2decaf79a19b87778ad13e4f15b75d1e988cf8d256c57afa325acdc77a943e60fc69ec9bd9a1de4ce0ec1f076b96bd59aa4c723867c39360e8cb5db56cb5a51393f166f6ad8e784d30d10342cd21f1bcdef88ef54385))))
(br 115
(br 154
(pk 7 27 0x1e9addae44b9c1e238328c96e367daf17f6b2cc5f637eec8b03bca49efdb9f7badb044583faf8d030c62c056ce743e309cbe9217d66379d6fc482b7e6065422f81bcd4801f3adaec1efd15d297459f8550eda67bb3ae5b9f8636a336918fe5987c7abb47b0d967ce06c5ff13eb5d9a53942dc6b18040d16b6f343c7)
(br 97
(pk 6 22 0xb6073ed77798afd65da5918e72ccadb81cb3ba6bb149da5341b0aa24cf3e90a679345f17c698889f525ee0d01a9286e98b63734857109b8e63f9)
(pk 9 26 0x4f81ca227316365e1c2b135b4de43f980c6ac2b2893bccfa34a46d467735d8f34bbe521fc1223889ce231961b5f09e186890b3fb5960dcd1e90eeed8823b2965977c93b32f8cc7b44d5b5a738f7850d7de8bb56cd0ab8885168667c93cc75906cc122992158ee35e273b8ae981b3cf0d806c56fa59a144e9206def9096d097bc4eb9c0977476b50788e0f888ee26989741cd3788fa17bf416ae745e1ccd0818706447e97461d2e8c1bc610fde42b889be97a110a35e71d160eeb773b357e81cbed28d0326c4d6d5df068181ce2a12945c1336c08a4db8fdf0cd8522e0666cfdba2df6f73198edd42d72f8a41d7682c49b5df09aa58e42b5b5d967946cb856a101b689c7745ad2efb6b194db33a873dc812cf341aa133fdf0395214358d16b60d03867e5c209a8d0db6ea856cb3d787dbb6e925d0b8fb16ec88fca3d9a1067ee9196b34815b07cef2e85f9c47d9a88034679c5fa351af8c7cec4cd312fb2e8c9a62113b46b61dbb25af2df32e636d69667668fd25056c697d9662de0d3350ef2928ca25aa43fa63b4a25f0ad968522560c3b4921d489de68361804c76cb5e71f83)))
(br 171
(br 195
(pk 9 27 0x2b6765025ca3bef1093b27bed961de8dc151bd8dff22389ad2ae8ee11c8bae3bfb2fb11a8dd8df6888c02239a2fb37cd2fe87f60a3d8d1358e68a74c836b88e8685765e63b8a5d5ccfb43a5ff77cb15c049e3d345f68b9e79a267dabbf1df0cd5711cd1526f415c1a6ef23dd9d083f1e044d3eeeff76b5cad58e239bc8a011146bcdf7972eadc7f608ee516bbed42865bb5ca2fb20d9700a7f509ee21bb477c474295c7b794dbeca396f333bb2cf11bcf3794bb2b5e0f9a5f6d711cd18b09f9728becdf6b94b99eeca7f3dd7623a15168713c355d5e35eec02ecb1df6cb4295d97345b4ce811e5ae697438f02673bcd18214eb9eeed3a6cb942a26920c0f9e223cd9a4a202c77da2419ddebf93f2eb8444cb9ef3d153a7fafbb8f4099fc026932e8932e47f604e5b5e82224e720c0946b3116593b7de5ccb8e86f341459bef62b55132ef315e0ebe3)
(br 177
(pk 6 25 0x50d50dbec774d902bf81fa852bbccf703a0906ed6d3f8dab70d467b223d9e937799ee82a5c7b6f8f7ae22597671ee3be6b902af)
(br 105
(pk 8 26 0xa98e1cda65a103eda4e1a6798f9c27419ee739775e051df6d696993e9af8e14d2c398db4db6e5f03e380282f20f225360733ad95d97c2b10955739b5d761fcaef2b611b3151392b0fef2e26d01ca26879bbcb16852937b9d3615a79e2c742a1de4a55e7922869e8b7ae6dbf9448c0f0f912fb411ec45ae51657d915e641875df3dcaf766df26923bef28b639eeda872ef4b79b396db4f45f2281f515213c7f78812e44bec8a5165036bbea13dde6872b8be3442536cb1fdc3d81bc5e505166d06e333a0a35daef97708cf3f2cd23895fb41be2f65b8f168ed4fe00a247a8b65a0b5f1996142b4f31bdca4f1a10a81b3eaef943cefbc2aaf4588e1c1be278a7ab9f85f31a7e520caf4db9d768b439a783)
(pk 8 27 0x45bac23c3b9cf742bcc9e11e5195d7ce23f913834aebe41e0c45a789c0ef3e2087299e3b9068b11ceb3dc1979856852bc69f0627ec82395de1ac669417dc8139d993be0e1df3be83107aed28776f7063dabc7d5732dc2271b444177b32b988ee134bec02b6676bacc9dfc68b13e181ac69eaea137f881a87f1205be706a4da1037087c8a6d5f2b513b2b83114df07f211e5239f8443bed21c9ef30180e4d5211cf785468a67f13fb3a1cd20f6bd1845fd65d9b2798bf96f6414a5e5e6cd9653d88e963d95d026b99cf42239bd8f5ae9fcf44fe87c4fecb1107cfeafb2ed2cded78f403708441a1f048ae0fa04ca471a36cdbaf1a67f32ef6cb5c38c3d8043e1a40a77daf038aece89c7))))
(br 118
(pk 0 0 0x0)
(br 199
(br 80
(pk 8 25 0xcb2a269f51e89204458c8253720bdccf22c8e3ed69029ba9acb81dc133903f0281fa4606db7c9e4ee710fd9b0a45d9b1c7be9673b35c1902cba6ef2f4c7acea2d5e22444a0516349df2bc8c34cec7156969b94b81fa7d42c38af66a7834060d50e69f560caf33c57a1c3ac733d162d52b1dd3c4d1330e578ee2733d8e45f24397c8e419b96d020c9ee10360e1406d37204478c90b0c7baea967c69c5a79193f9cfd322f8d3ac463d4ad15191a63ff7c4d3373a154090eaf2ce6e3ee38be59c38488166b3cb3a10642b0c5f27ed0a93d4a7dc1ff34a53e938830e477b)
(pk 9 25 0xa4f305ef90e8d0c27f92a223dffbd99e5ee7dcd707f113d377de3bb5d167b91bc7d3016bf7b352388af07f30a3c53c7733d8efbcf19b91bc20aa787606438ae2977c7387239e28b6d5b0797ca5629ee869ba145560cd363cfad6dda692ab3229b6156c4d15f9d3c25dc71bbe06cbbef711c852715e190af8757160eeff889f43a789da5919a44d11cf78b1f454e68cdf2076b99ef17def7d0c06b319aae547745a7c47a101ebaae5dc1938b4b45a6e868f59a14bb3e8111616e2b04b9a4eb0360cc3994b669f4815b039f4295c875788d499a4d3373a5994b3c22cfb1c57a05ce279a4060922becce830e523d2a2ba1c8e34668753703b3b663362d9d652c6b9ca4af114b66a7809b7414df4627838540e1cb3a100c550227c32d91cb77be04a30111567b47a70d4a08be83cbe2570fe9afd5b20542cdf17b))
(pk 9 29 0x17f6bad138055c9eb30d07d25b4d6398e88a3d048f7b99d3e3b91803f145a091b5cb41737c4b0eeb32a578548a211ef03622aee22abca4e39a13a9452c282b4dc7763825e9acfc96c233e25837341737c89796d7b536570804b576b6e0de4bbeef1395d9a8bf133af18263abc737108912cd0700d3715a14659b81d488bb33c24efe397710a15972bce27a67bd6f183595e4a50a15b33ba78b366a153d77c0e1d894b2bcf0a84a4770a3d9a15ce52818af573accd1a71678d61d2bb5d3ef7b70ab2e53a6759a49be572962a7f68696682bd81f414e89e88763c41762dba5678b3b9df70d3deb844b34158aa1534b4026f914173ace201e3bc9499aae1d83616dc4ffba3d187beb91c033b93ed711d9a448eec5706e61d20a41a7c0e6fa49ce47ae6be2857bf8ec077a23bdb5f))))))
(br 146
(pk 9 34 0x92ff3fc1c9b8a98c2b948e8779b34deb77962f15729bd43365a6daef395161ab311deaf369605d7f3f4d9379a55a3601b4936df26cdffb08ef347cd2f54deb8cd9b6bbc9496950d2f37deaed2a2ed9053ad39a67b2ab9975cde9bbca85e6655234f65668a4d8e7a2fcacee9fed73fa55b350d0e1af6793da6cd22aeca2e8f5d53af327117376ec465ad5994225bb2b337dd6b1ae9b04429ecde674dd76bd639a22abf805888fb115d7115e5663d05cb5743a92bd0765d4d0ed8f6a7c4586b3a730c48f94558ad5b34de1d9ade292aea235d24deff169448e87311526fcabbcdea534fb6af89b0fb5db594a63ee6c9bcd6d37b3a14c1bacab85e2b4fbdafd910a5f3f00cf85f5ec30fd1fce99d1afbd9abde2d8736a7d9afb9f617d4790fe6fb53eff59a0b8562114abe38540766ad0eb5e51349be4dee95c66cdc1379ce9a15c466d0de2ec8699e7a9516b7944f375fe137ea779feb885a1ca9b9cdac07d8f986fcaec9bef10b58e6997c8f6e6570eaee30f0c08430733b04b41e857988bfee89df711cd33fece6d1e7333cdec6a5)
(br 154
(br 127
(pk 8 28 0x124a9175df7b4a226f0eaf8a455764ad7d374fb98f51e02ee747fe2f9ce2c452dcfdd11875e55ff25b87c0ba987ddcfb78ce791aebef63aa59f7bfad29bebe273e88eff7911a988a1f17dbd8f68cf115d39c13688b75377de8b07d05ced717ffc1c2c9f18ec7ee5db112998e68ed11c11cfc465dbc6466e8e6bae7869e2f8af9906cc7584b29a79756c2c2215bb7a0aa7c58b6da571c15bb041f47c275222f3a3c4539cad9967fe2396fc463db8896eebfd377decf17d669f6d730fb950b36a2a0a3e4623bc57a0fbfd8eb37dc9148af9cd84f05cd98ea58de615bc9ccde1e379f70329a2c1ed29775c2b8e6bf383e5dff1743c9c45b77888e41f237bcb98540f5d0b4ddfecf47cfd)
(br 118
(pk 0 0 0x0)
(br 97
(br 167
(pk 7 20 0x2233c7e0faefd4f2ff6bb7bc48a87102ba6f47de39a7313fea1d5d399b46af9d95b9b845d94f0dad109f77044635f79a9b83f6e41bb00bec12b84ad4f1f5277cf4fc46b76b85cd75588c55f683744dd3e74c1556a0fbd6735fdf63d6b82ea5c3f27db3df6dc73691f4f5f3d61b1)
(br 172
(pk 9 32 0x3d4beceb2c1292e31ff33cfae71a3d5d9cc8112c6606734026f79764a4cd06c45799b904c597663346f8919711665d5ff52297589ccdecd0639636c098c8c4efbdcef4d86cfc1b371eaec3b10806f441b3228357d86c473d5cf1cfcd2ce6e3d036717945c7c02f7f62d713b1fac54f875af5d12c78b139b5e443f5357c7d10189ad7c7cf1d599e01ccdbc3f3d3cd2a78c31f7b8f646bd96bd154304b356e3f1eb118ddd9a79af65b147ed70e866de228f8673e92017a8a91537c71cf63adc7a68a48e7dd996e639b370d99a9e1d1124dd629759ade1a3e8ff9cbbd90244f3e669969f0485daf37eb8cb5b8fc353ebf81cbe4fdd82825436c56bceb5fa785ce732a399d6ff4f97d0c4ed28fd762ad5b5c44359dbd2fe3f6699e4530dc16bc420378a39f769f256d17648e0257c3fb5e333117f2c5f01007fc630475ddbd6cdf50b)
(pk 9 36 0x314bfde9ec57ea9d3ac8a19eb89a73cd7adfd5a27a902cd796397c2c5bb45377bec7071a33f80b07a6809b39f02ee6c7b43b3680b0bebd1f4dd7f09b859fdb65af6758e8f077c6051937cf9af332dd88f59fdfea7ecc629e8c668e33f86896b37ab5ce6c77af681c890ec8d8bfe1d1965ba1e328c9e7ad9aed0daecd6966964473c04e6c62dc2ce6090f8ccb746b6409ff3ced4cb4a6f7653c4f5dcf2eb36a3e559a2eccdcb7c637919560bbd444eba740b89a46a74dfce1f8420f8ccff0939817b48d1f13d4fcbb222f573c44f8847665bcacab7f8d3c9a2b0278453468a669a59128c688364bba9889571f0271b9dd92702dd953a0243a320b00bc56627bb16e9e77bb2bb8645bd44721c9dd9d714dae450d11d99d62743956204b69a255aec9e0fb5ce6c6d2e9a6d5d9fd9f3d4761d823d5fe3f0caec8a05e5cd137974cc3a65d043a0e861185f5c330eb5d1f7f69639e0205dcc73f2d8e48623346869ffb)))
(pk 9 30 0x2abd138694a9be54c4c7ea7de977a7311ccd3e86ff118ad4d39e45411a679481b1bc453e8a9150b1163e06c591a6dce1d902ba650af4a885ea7dcd39c548c426f20574cd2e1db3ac712dc44140af66e47c8cd2b72bce6d2b3586d74c3b389f58e9bbdff11cc02335fd3e3a21d0f462e0a2f9cf0d89a45dd37f920b2c8aa68f5769fb33343b047351f8b349e89e10d5fae71399e5d8753f5976659c33342cf38e0efc462632bae12dbd3c4f6d09ee38def874c775f615f8d4cf4ce33e66aee636d5fa0245c7c0b862740dda27f113d48165d89ca4cf059ddc54f457bcdeba784febfd9d4f8220858ac1a0b0e82e275b12cbe0fa3e8a0695f53cbac07dbe072ecde9e01f8846fd5d2297e1c2dc3e9b2915f7d3e4f26f6a1e38c4f1f7d761a8f9147a09f342c4fda37e6c1b74bb07e9a5da9a177d9e36c524b36ffa3096103b6eb1cc41f293691f91e9b17daec14b6743fa7c8aa129f10a69199ebbdab8502c7279be1d5b83e165d8f42ed71e6093c55cc229579b6ff0962aba876b8057c37fc48daea1058ab78c577b3370f))))
(br 166
(br 106
(pk 8 24 0x2edd62676bd52ccd9b378246625bc5f60161921696b702c42e742a7f577df91890292238cd1df535361ac69fdf777c336931eb8c71dd9d4df97be829fc45f61e02f2c64790f7dd48409fbef28ed59be212bcdc79ba3bb1b5cbe515b8bb361e797033ef51881774f38d190fd496a4c82dcf6394b3a7e34b7b9cfa20f6bc773c49c39e4cf89fb9c9927265bc62d266abe5c3c4c59a5b044e8cfdea687f9d189dd8e579b6514cdc66868ff662cca5eb368c9bd9a096505b19e9b493766999af73f146223f6cd9e2f7e686cae99eb36758fe43f1fcdc3bf9411099b9c8a679042ca387795b5e317583c692731d98d39a1096a05def1bf3a7dfea81e0c57f3)
(br 115
(pk 8 30 0x6dca33cd5be885cfc2c0d80d969fc583093d0ad4d32ff611f7cbd09cffee32c89810ee69bfd65c77f2e77b6ff47bd3fa3d9d65bdf7d856673c43c6050898313f95a6a6ddf31c12e08db0337719f028811ebfd7fa9d116bcc70fc6c466b1db1a616fb6599ca68f055f46e98c971b67cb72d58ce7bfc66cb33989a7e783db602f6c0c0da9a0b0eeb3ba2697c1f1939d8e06dbcbaca8902c06cfb958e21b01a92764645bd9ae91339be958d32ed9824325d7a2f7c7a27e5b5f032a228b1d1939ede2085a246f1fb3566bd276cea2ec745d3439f3fe787bc828962599efc2b1ca6db3e945941931c0c163f5273bef27c0fec34bf60f9998b6e92273edbcb766676bd4d6b83ca2ba50ded09b9d125ddc338f83798d)
(br 98
(pk 9 30 0x1f8ff1a569b81b47d8905375342b47d9d0b13816521937ca226a04d37382acac5cecea2a3cbe678921639f8c3fa1297397bdceef47b3ac70accb0b9a16f6d74fd9a4b7980bcd1dd3c1f98b151e4494dae5f414ff116ec4bfb5df6096db6316fa328f79e23966699a1e4f0fc96f19b0f133412fa3d740d98b34164f3f6f0cd7fdb79b1048c75c8bba78cd9e34207bc57ea6e813c756319ef2114ddf46452be678bf7291c62de1ae9ff1e683cbe6f3ac2b4d99d04a8c68120bc51644ce0f79ed74797ccf5d196d7c650f9e8b0ad0b9a45b7943367e0bfbc719fd5ba4b99c479fd04ce4ab882c46d1fdfdaf477d374ddb492979d9819a78aebfe20ca3259cd9499e409b566fb5c273c7ac5742de3b199a7df793c7ede2f8fcde03159664f63a6f347d20a05f7a6daf73a329bafd1dceb5e93d942c4f115f7b187f7ac7cd31d9a32a695e2f83)
(pk 8 27 0x1ff8896528844719aafe4270bbb23c4f817cd6ca23b88e7847a5320406baa5887e3b29a0bb343b2a79ade968b0fd7af9dbdf74ba9a2147c2b0465a044b85765667847a34ce73ffc94a7e9b05c739fa78818f87e7aa6b1c8fbe8c7cc706c4aff7103741fffaf9e6f0acd49e5e652af4f255c19021631ca507a9abafbca3bd36ae7f8c86ee5240bfccf5759b4b1ea3207376308304b299acde780bcd02e4b78acd1e4479e8f69cd8175280de5812a73e66afe017d8256ebb3388e63e0de51e5eb78aae9987f77dae215720c7c793f0363b14b4b5281f915e89d74be2a7cef3466b77fb8ddc8e3df7020dab9bc07ea099a74dd2e855b0b19e2a25907c8a502ec8aede3d3c2b39bbfd4fc9))))
(br 115
(pk 6 25 0x47a088b1154fadce043b18fc1c5997d7624c7ba1d19bfcf2d62ef242d3f0eaeb9e43c30deb3e0d454226b6ade3)
(br 206
(pk 8 30 0x18b34cf009cfb6bb4797ce047707cf3ff112dcd9acce1df68fd5c92b6a56534be0c422cc25db3799c44eb5e915ce2aa1412778d1f4d94a7bcb4117ded669710b5e513833339cf85f0cdfebb6d41477381b7e65a623deca9f1c4a263c1858835b0eb120f8ee9b5342b2940e6b3396a7db524f4fbd7a3f6bc8a4088e5115765040e66bced99cb42b4ddb46252b62a09706854db365374599eca4088447378fdb4ab5714a82478388c92feb8c56c6bb1823b94d6685fb)
(br 194
(pk 6 17 0x2de69cc0f8703cfcd2e17493ef8f0676d1ef3c8a6fba5bfddc16f25a535b0e956175d34c1383511a20f0c81907d356620a0f79199be9e6939accb419479ae7e96d4a4fdfb)
(br 174
(br 202
(pk 6 19 0x2d45fd8ad8c468fce04b704da9fa1e4fd35d8a847bb81b435d0789a1da255ccd73c835fd970fccd8b4b1442ec55fa6b4e9a7f07acf8335f294a19ad)
(pk 9 27 0xbd330d27fe2706d70e61ed7110b9a61c4f8f3fc467f017224d2ddd15d05a5ce04578f26f85cd216706d609479e8259f8a9020f33dd937c31e267e6b319736ed7dfc19cf348cd1df3d20b3f842f3b06c30a63486dfe82d12f7df34b8a6dab734bfccf378a9c1d989de4f7bcc07f899b3ae8f90223bcb835727f537def7d7f4fe692d025056bc11a4cf832087cf395e6d7af4d7a7434c13d35ea265ccd73d7bfe3456e1f0e2dcd223a362aa741f2b8261cce1a61f5c57d79af7f0d3c1adccca26bff87369447139f460daf157994745c389a0f80d9f945fe34f21ef44d70cea675b5ee7907fca2697990ed72ae720cfe7021913c1ef4f1a731122dbe7a227ce989e1e1fabc3fcb8041bfe866a7b442c1a799e8cfeae66ad277cb5e704cd63e9663ebedb1051873810b4fe8324571fa941cf07c386abaf43b29875b54d3812d20b587bdf4feff41429c516269a5e62ae733cde25bca1d3c0f5293f9ac1ff759856e843879f95e82f2fbacc8a1d9ade67a2b8571a3d06f8b5daf7927f52a793f8087ab44f1ef82b3696fbdb068b76b7f8cde51f8759aea3cb47a52864b68252a3cdf33d66531fbfd33ade4cfd))
(pk 7 21 0x570cdfe9b27e9dca51175e48ef69717c04e05776cd75750bc4a6c7428becd53246667accfbc6adc1cba34505776c075b4286af83fe6877330b3fcf788a679e974e61a870f3c8e78e7f891466095dbc8f7ab8cf4f5982d885294adc11980914bca2a3ec56d747f61d247bbabbef298763455ff651)))))))))
(br 133
(br 122
(br 154
(pk 8 25 0x41178aa7d60f351b1398628e3ca2d7dd904cc824477dd11e2846c75c23bcb9e2e3cb12939b3a8f959ce4153ea438d2b67cb3afb6ad767e80fd4b12a99657651f3713f4a4cd463d03a2aebd5bc34312307950c7291c4fd9bb781e2a331a27ea911f2c6b91cc63e739640f8bbc81f0e6ff55db635dcd940e6f10a7d1eba463b107ca85a5674062a330edab654fad84fd033ebdf875b21356e2cb55154749582d7499452aa9414950788e529bd74676d1eec94de416af)
(br 158
(br 104
(pk 8 23 0x696cb3ac8e52bd4e2ce99dbbfe5585fab05ed32407679be7ae68121ac19585e5fcd74ed0eb5426f2b956c4e703a495d96bfc797f6966f0d94903657295effd8828f626fb35ab39e920218eba3d14d75121ccd75956337d8bc8a20a6fadbfe24cb3b99673cde697668450e6a1fb5669070cc4a5dfc35378362280d5ccd1d6226a079d314a4195dab65b1262cd2e951aaed69ef9787e37a979ed9f647989c18ee7e31f2b02226e9b3a49990040dbe0ad6060a3af281b114ebd59322a23b56451fc00a979c3bab83ac54c9be010fd3245756469b3aba5923217ea07ff573e68cb0cb7a3)
(pk 8 22 0xc4d2892efde8ace85d6342018616a250e3c770ab88b23b15e3ed37de213ef82d59c4cd8f3fd7e9cff58ee73b5d14827adc4bc796282021d7ff966b88f01715d06a56fe5ff2e38dfa66aebac718238fa600b811a5651847510b1bc0bcba58f582238eeaa15ffcc5e54d4daac5fca51ddfe2f126c965a5859bd0d9b218970b47838231fcecb03fab597f815942c2b47c0b86059dcd2c9365abbbe1ef55c902f863311d893816ac3a3b81b20ceb00a64a2abfb086ab0ed96072cbdf4c954659ace871fb33dae6f2d03b2c172ad9aaf7ac572ac851f11cfb2afd5e6d97f2fe7716a24fb23bd48323c1cffe715654230bf3c3beac995df059a932af08a3d75054d4fefb4902cd411c063be1a83954775b6987))
(br 162
(pk 8 29 0x2f10e3d754d6b9660bb28720a32893f7d4763b9a41e621a67023a3739457455abbb739ad3269431ea29c5c1a9a1195cfd7457ca3c35eb425aeca1c6221d686a1878dfea2979c0f9fa11dd3b8ce83eae87284eef256328909fd9d5de78f7a9a2f345a59c50e3d65c77c3ca3d8b2e47a8a24e66923c628ee108e169a02438f467cb5783bfac7f6c11d08ed77c4455d97aae8ee673486a1e481e6f43804a2626965155b49230d077eb9a03ca876a69beba67a151e159fa9b176930e4707f0bd927ee685bc1fa8d36c1de14856f66a7e96b9caf39fd457c91e734d82e0f32dd1dd2b5b349428ad7113c91caf2d66c80c032aa519af25e5176454772d5bcb9f)
(br 166
(br 104
(pk 8 27 0x114c59a3547b3867d2cee335172c0b5918cac1fceb06c14b0ac65d5aee05a85abbbe6699e061defe0fe03b630de961df560170645479e041e04ebd59968bef9a5b832ee8f53648bce0efba35d58c0a340b06415d088ae79a4a530230d9fa3d759a35313ab71334775b33d4a5b12e8e0b88303f83086ceebb624dc5f747ae69814cda680dc64cd9588a23c78cbb6bb5341667a3cceba6b0501b16041b22804ffc8f5621aaedb6baec3b1171265d34f31e7c0ad792490088b5ca2455d1d313c19c197b3a008d32b706a52d8de758bd894acc46a8f9b80ce2115bf3a0d238ef0b29463e4eedf12b23a6589065ab2654a15b9c52b787f9d0fe651acd57)
(br 94
(pk 8 22 0x1a8bd164aba099d7f1f8bda434a29ef1ad251ffe625af9a20915a5880491d424557492ff89cb8a6624472ecd47eaeef0a656e802628f1a96570bd6990d48ed70f0c589459b8876f1d1cf6259d4787f73bfd2b17a143a35528a5f507e21bbe3eeff72ee524a295cba7f69a315303cfa92c3652a9a2137c0475fac1d3cd143f799132cecd3ad9442410c906badfe46f313d43ca5e0d376f156ba565d4519dd6764d4020fe45325d0f329feca418cd9c45751ec4ba3426ae9be1cecaea76707a51bc8e31590d574b2ae228d4f79e54a77)
(pk 9 35 0x158e8906d770607eb128efb79c4d3009888add0b4b03d3b11ecf7be223b91d9d2ec3932b7eb0a79315b4c9147eecb2f3995e649e5ce22baceac80c09732964cfbbe5b2a07eba3b35a2a2e594287e23b5c1eca11c8a1ab1233348ffcb3a7f9dc6b5919e4adb787e061dca5ba02f958d081de5428566b07e9607767a13299c2b738ec09733da5aef80d9dba60ec85465ab29512ce8369922e5b79bbf0e08b7504020b8d4cf73a250efb4947967ef328c0ae9906bbe06d7f5fa6b32fbe02f97b265597399ed2d1734a06ce8a8430e997df60d5c790d1c7fa1695aece8cff5215c4992afb23eef8ec42620f348642aa12334d11cb23f174aab8d5f63415449bf3406b3f855d229f5ab1be1ceee7077872a6786a1b8929513371324435e4b21dee989cd21fd41deec643f5b23b9cd2d4a21c8b2dcef3d1e5ddd34964d4cd7ab4c108ee2f415b11d77dce1b0ea1492ee349121a5966b9cce4391e141de17a5dea33a9442cdca57de06c5ee0c776b6f9f)))
(br 182
(br 172
(pk 8 21 0x6f2af503f5e59a3480d3f61455c390c630ee2310dca4fd3498ffa3bc66ceb28393eec81fa0733d1f1abfc35cd5d878decae71bc1ecaab31d2c350f21da55607ea3ea52d24d17659a2328555aefa1d37347e051ef5d32d4ec1b20737de4e6cd1d8fbca94ad2c3b3edfd967cecbbf3e995d33796894b0d94dd0a4fdfbd60c42bb65fd9ab33cde2ad149fe481e1f19f1f39d64c537a946f0719f7f30da0a7e1ae6a92c19ab1566ad2c7be32fb7cec52b401a9ba68ba648cc3bef57)
(pk 9 29 0x13f4b4a40feb96536fb623123b5618ebf642f8527e83edef5ddb5e498f0e654a7a5140e47ff94a344d4351d025ac669d9860f964a50a8fbb11ca50f0d223a28fd7e8565ace9de1d9f405956bbb2e793f734456f5837f834952eec40e0f3e8765a11dcf03f570e6b975cf1ef31a135d326b2683358ccc383cd40effcdf1a8560b03caa945288eb202c9da14a389ad2a2b5695a6406ca67a3dfe0c8d4de5986179be352d39e52aebfc9db342b52ae2efea165af4c9a575cebf8840e6a1c4bcd607528162147d1e2f7656859355701c5e9f653495ce70e3eecad794b1e737ac8e9fa450082133fd48a39a953f44fad8f167b20715214043c678b7d41799dac0ede1aa934c52a288e016f91e3ecc8fcb2238b25e38fd8b5290d43d949fab40b688a55c39e034e8a4a8fb95ba08f0bd90a8d5bd8f91886bb2570588885195343ad7651687b565d9f14ccdd26907ec5e4aeecb297995774dc4db1e72281ecf10d8b78c4fa456ad94cf37ba5eb3595f2c0f735ff83))
(pk 8 25 0x15dfe81c669faf50e7838ae03854d424a567ff076ef739d99b8aed2dce8f7ad9752c02477feb41d9bf1f11fffae19f2eedc191b4cdfc6f95fec07e976a43ba69ae020163b074dd0e73b00914d2a6bfd7db453e21f1245479cd0a73cf7fd4814f55973a6ebaa2106773ac5722c57381d1f66b12d2c02cb47a7e88ef51153f51eb43bf07ab069af6773a7e9cedfe812a5152cbc9de22facc49a9377ad3f618a2d737d3ed214d69656f0df1fae37911a9e4554ad132e6877e0c4fd6fba2b869ce1aabfb0a94a1d99de549897be668d73a7e9f50e3e791a9bdab7be2a1a8659f52f076cabf8f7bedf793b4dcd14fa3e01defa3e2a5acb8ec01527a2f0bd327f344b4662f01d4bfd69438f452347ddc9d9e8e5db))))))
(br 154
(br 106
(pk 9 27 0x511787fd2077aaf48c3a696bcf54d873d734a7dce2a7e46e9b667b3445753707e27f0f919548e829a273ed84582b6b366dd9965632a099aede7acca8c7b6a47fb6fa42a5dc5ee9bd3d482aae9e718e5ff2e0caed74de7a3dd2e8f9f855555e3987e6617b9cd182bff9196ec015d9576c175ea3ee93e8ab0fbca3e6e08ed720d7f79e9feec21f2a6ba6baf4bde90b6234b3793b33d9a2255b6bb039448c169bae9a3240159a18bdd36cfca4170ecfa6f53469737ad9a92f3c4b37d1e0df1d3173a7c069b154cb5c4782b625aaae94ccb97fb66f7399722a743b7ac33ba73c01d789c5e39f05e43a74c970cc3a73daf3d1a2d25bd2d24a67dc978c82173f40875652cd826ac0d8ed72bc01abcab28bb6247177045e695b3192e3166b563182595d46398472f1767e8cbb79625daac3c0e38e79713f6ed0e7c5b23e530dbd632fe88d9ab334aea9ad59e8048094ddb56ba830bcbb7d3d51b1c3a210b0e65ef5315e95e9fc73b304b1c447a41f484282f5075f7652f4fe31478c7d7abc964d2cd3c59ac53f4af0742cf566e33d75cf55dc472648d3e31b3ca0bc83e6cc8daf370f9d29fa4b0f)
(br 98
(br 167
(pk 8 30 0x7aa7ec58bce667bc48a5782c47629894bd4c57f6bc450ce04b2d7daf7c553f65cbad129a060b35fec172ac89bd2f69d137f1b647f343df2bfe9a2229fc5e8253e932efb178a3ae22449eb5fcc57082e559a252222f225f6129fd056f18fada23aeb56828f82d328c99d07c24a44f94ba1eb6c8051153a09749a4bac7682ef51f17b5ca65166ada0c3f167757091b3ad28482eb64e6d7ba5945ed0b10ac0ea74d5a2b5ccb9a5e8597be25796647298f2e91e5ec729ad93f6f4176336f4b3a59656b82c8c744dc567e8fb364b)
(pk 8 27 0x35cde6782c73e95fca69f34b681c73552891bee9bb344574d78f196fe07179a504e763b663b845b3f59e398f1f292f46945fbe6986cb30206cabb6822c91cb6664167e8f9ebad4cf2933265662f2d99e696c7ec77ab9e4c9472920d9711cbdf58f34b0581ffd95224cf65d1e82aa8fcdc0b34acca51f41ba0fc834dce79a48a5911ca574ab66acedb7816e953626d297ac92cc559a22ba4e01cab1dae49332256c9260b2e9f07d4e8152ae35d3333d4d7ace623b34a44b59803821f7a9076c8b4dd6c09c6cba0c647de34fb68a9a537270bc3f333815b2a75ced7a6e150721db2d87cdaa683d22db6a0f4c7cc6bd0b9fa789bd8d9720cd225a64df4fb5dced2b3a0b39e336d291d))
(pk 9 24 0x9ecc7476376e78c0eb34f9e21e258b3b4fc45b1ba33c9ca87e07cdd48bb2b9d6337d8e077383e7e259cf33d1e274514fdc590364bcb2c5ce276be5054e7b16bbd4af4fd3a1d80259636d26e7c7439836483336ad76d876bb7dd1e5959a7c9d8744ede4f80ef524229fdd8604436dab492768c89c0f49ba67876b32af51efd0915649589cb2f56f007ee8f81e1fba6da902aff6d8bc4e7e5be90e965660fc6bd9fa3d5bd669b94d768f31c59425e63939661e73be8db8a5d9913b5cdeb32a042b774dee91f95478567157854df39e8abd2f72a940b8e61f9579ca5dac9be47bcfddab2ec88567e95e5d8667fd20788b942b63944b252c79a66bcfa8b24147f4938daf29facb9fd179cc7a271995ba65079b69a467a263cb03e3c2b765367ef4ca156d3cdd236741f0f4c89deb47cdc2abb6f27e8ea480f027cb1dd20f483ebb0e7dd2f2f5b5e412921f97b985e210bf1aeb780e87b9d9dda0f9cf37cde520ea50b)))
(br 158
(br 102
(pk 8 25 0x1497f0af39167e655ffb30d7a1dc6ac724d720c2cc489c6785b285c05de91c9b0ee8563baa52e8a55e9aa6c66623bac8ba35926f3119839e988a294c94bf6060b63abc0300f2e5dd4d232126c92b23303944c48bb6449ef0d492d2d2de7bed0c8918eb884cf6757bd0ef5ce10b7e35fc0b6373b9ed59942e1349cfb006db56bbc485eb62afb9b0c5691b567731283e4310be0c150b37ad9f760d8d96e8470c40cabc44e6f791ef4957c38a4af632ad942ae482bf4c0e9fdfef3d7662da0d8f791ad913961a2892d5b4979edafb0990357c77c65eb9976b954cafee705d744e5a52e308a55251f0c9bd589963c77da59dc2975c775955)
(br 106
(pk 9 28 0x175993e771976262abd8977ea5815bce78ee15ff66639e47b62db4b5cbc631e9246169ac12dd981cfc59e305719fb568908e2bd5566159fd6ad363b8640d5676d8cfc3a511d8c762b35598cb31fd9a690383be70215a6c3bff1e4cc33bbe1a6c0af4cd49f460c95e629255bfd058ee8c45b62bfb3a2f478475505de44d39f8d744e63591dc23a1cf877d58779461b30dcd9be959bc664d9dc82fa91fa03b620a837d91225b9cdf3d4d51fab4916cfdefac8c0a9148df34552ccbdeaec5e1da7cfe82e276ac3acad2c4704bd5ae3335dbce04833fc48d2d88cc2c52d583f23cef5b19a477652287fe2ce9ea8f39d44d22f2de393e0b3ba09cf6f1e4fcde3bcc9e2f527106337aeb8decf07ee7c4a3dad44ec501a088915af7f3d463379a5b630ff1ca29f23b3189bd6783)
(pk 9 33 0x28892177a97b1ea51bed910096915f75fd04df5d038322cbfa517f9a4cf59a4b6a3c161cfeab26912dab14b3c7f5bcf4eccb37d124d718b2192eb7c4e59c7914f5bd284aa9410db497f9de18296e99e166b9547df66f66acd89ca34bea3baa8109529059dc3b90ee81c8de7a4a3caa696333cfd89794111d9a2d9dd3e5566f06660d53eda0cb5ed86f20c0eb305d77d417adbcf236341009bc8903fa87f524533c864e436eebd795291eaa23d4ab3ca3b877330a7d4de3312d7f13b2af5e59a0ce26144fe33d12d65cb054a5769f179fd19ae81d1eecb342cd25110b6a14b5f61512c8303b9c4d7dccfb65b555782af537c668db5df76d5eb12077fa3ccf0589feda9105ef9542bd43f34d648a7d5e80f66298f52c3017ff242aaa5166cd8689b55620b6d4853063c459537fd81095fb29064b40e67bee8f57995b42e196cdf6b9bb81b0ad16f30a66c8555eaa461796e08de8f5511dea73ad955de43578060b598d6fecb2dde8aa6f79ee0c5ee70d96596c590d481742178d615e597c60588542e71ab121edb45af447794295f1f1ef66b1)))
(br 162
(br 106
(pk 9 28 0x899fa6f5d1f875f6923a4470e97906cbb5d322aca25becb4171dc76076076cd219d5e3be7fa0259a88475906775186f8cfa9ab2bcb21e0de3f4fdba775341d8237ac804d2f52d288b24fd9bbee1e19eb9079c464708e0f174efab59a6d3f412e0ef0a8c82ef5669ea3beaf83160e15747707969a4097730f31e790f469fa692d739ceef8770fc8e73706855df738187e479df28330157cf882418b918cf7423a89043e697a61bd188ee77ae398f662272f197d8fd6d9a00c77d88fb35e3d9a82b1289d627598aae896230f1887ce607ad344f25911cae57afec5379cc2f9fa706c72e2881fa2afb134af3de13f48d711cb805743a7ddcdef52d4fdb15ecb9573855bd8874454d5d0bd7f1137df76ae3c13a54e8847306178e25c449eee312698eeb2fee637d99f774e988f23c12c896274f96b4e3)
(br 102
(br 174
(pk 7 17 0x3a42f1506743ae26a9d4c8756ca5799fa6d591767eb783f7335d9e6f14b1e2f34997ca648e1566b4b54b654c89c4746ca50f068999519a3f1c8c8eb859a15676f28215d706794bc0ce7e9fa3d436cdf111e476f0ac3285e43d899639f49a57f4c88466194fd8abc083d7bcde550de532a751ec4639a1f)
(pk 9 28 0x14a5d9fada54d2caf14798fe44667a09a4e68f28ad8bde266ec8cf23854caa54c88923bb3ae27e9dde2de11e4975642a295acbb326f2c8d7248777c03fb1155ec73a728ec7882b757af19b448cf4fdc72c8451b6878a135ccbd08668cd259ca08f1f3241a248cc302e1f11223bc9f71c44cfd7dadb6b14efd082e731880a4a088d6856e823d0ddf47b691e3b5b7d975ac47e5284ab6879741eb73f40ed372b0cbbfd9076332cf905eb5048cbd3b81daeb62cb4a1a9457cc8cb0ec859bbc95f428f3c4af037d83bbbe0ee1b4b4c92967be1bb86d0de89dd97923c8e7881b764b223b7b1cca1d88ecb5b496d7debb4b34b5783b9904b8f2bda1286fd6d286e98c41fa697d96bc4d610ac9420657a181b4597bf79074b63a66c19f8fad5a64449058b1ca89f341bee83ca1620fb3a3c63ce992875c50abeefb2df6b611e2b0134b97bb62e7d8ec0898f73a6f97a165b6876b445d5fa59320f33e381d9dca56698a65a5b1d1e8c5b171df))
(pk 9 25 0x1a5db349445e6711d4d13bd5669246820f2a6280fd769a56c03cb03cee331327ef501459b98ccd2518d8037d13b9de22699e339b80b87a32d8ee7ad999eb21f9379fade9222a56f5237060bb2ca2706e66945caf738ce3c35bd44b8cb83853ed1e2f289a4e60fd7055a5399dc4e4533d1b4947b568ca15cecbca7ab291e7c851c1c1f523738a9ce8a6f6bba466cb398779fa6523a24f5415b50b10b36df5159f74bbec9d81e8def91b5798966f4f50a8039ff553a270f4293f3f73468815bb3f4ce23b46bdd0b9674e8bca2cb13b788ae5c29afbbcfdb18e7d07c5ee7153f7318e45be91fab2bd321ee75be0cb67366b5ccc59269a423225c19fa658e1e8e5db33cde16ae0f35668f383688ef2f17eb9f835095e4553a0fe5d899719f6874e7e0c4d0cedf4855aecd33dc1bd73a2db9d0a67a322f228ad7354eb2ee0c0da3d8e519e7aa2cfd9451b33793b23e3)))
(br 199
(pk 0 0 0x0)
(br 166
(br 106
(pk 9 32 0x2a521e997c85e7e3b83211cca776249a33c77d668f7d90552c46902d5df6cd624cc7dc3c66bb8c8f2bb9d196b8a9e7285c5229628c96a35f74a66fb4b0099c3a8b79495fd1e357db1b12e7e5ca99bec6ace875eb6ba48ee1995cde921d6be25af0678d95654d5b21ebfa3d7978c8feb8117831bf98977f875272ea1b34b8ee2f5b2702a69fd7ddcfb820ee662f59b133a65fc33fb8ef82bb15343a92f5b15e880905bb08ed5b343c9d315db0fe96d973bac8ec24af719069d35dbfd696b645e29b31083ed9126703fca3c17ea34b1dd1e6fb12353f3383c2a656f13c645366219b833b60f05b4b41669be23b12f5598227e0b359f0c7d5af07a329f1982cb03e5373d4b5495b2696518ada0874d2332d9be826bc25052b9fa9ade6781e41b9dabcd2898e2ed4b1b32cee9eaba0f07c42576ad3e926f904ccbcf5d718feaf2cd058b49ad72b9a537272cef79659d07a925adea69fd79ecb95c1bd4ae99fd83c33ca37a8e4533c5a8de3ff279590fc2e1d8846f790b599df83)
(br 167
(pk 8 24 0x5082cae32eb5a58a9a821adbb6575b2c7478f77477d8fd47c7aa68166304cfb492e6b139482dea2be5c2e16f2e1765d582b19d9fdabfbfec63b682da697dc6067c68cfe4a5148a57a34a5598a456fb4fcdc2b8f53e691a32abb1065ef87a9f45a9a9d3415d9fdb6f2528d58d9b9378502ff6012118cfbb63ef47cfe0bda5b822efa9167cb65b825dcb85cc6ae340218a266e25d4b18905cdf4b)
(pk 9 33 0x9b974cd9a67915485dd49f8c6327d8360339fcfe515d6f9b9471dca513b34478503505e12ef9dbef9bb770c686f5ef87659312a1152946a8f5d0febd5fc671dc97a611c6706f183b21052ff85d74ded71a5fd1dc6a160bfe5825ae695d3fa2233229faf78e7c637c2bb4cb07e81b4151f3f1ab12636fcd93c292e6794ba86c6ac49bc456c884feb2faf7c0a15b10fe6ece8bc35836c62ca4714c645b3d4917bfd18179e536b9dcce29a775eb2d12412fe54c7d7bfc4574cf6ac4d18e686a47b6ce9bce045e44e34799cf152293b93715d70d6897dada2dae2b104f799dae4211d641e8b5edbc4fb37998bf1a0af5a9a9df477d6c8753734a84d67f48933a3c45e7e24334192ae0cc6a8fa32b3b68f79ecd9f1e2bd3ad60542ac1ba5cf7c0cdbfeb3a6bc845a8df3e82e359948bfd462829f6bb12160fdf78636d52cfacdc7464da16a68a60fa9afd707ec7c409bde66b494473cbc8a29ba6798d643f9b95c62cd50a32bde5117914cf5d34deb3aca425de2b6f3cb2cebd6bafb35afd10a2d94167d3b8d2e3b34fa67535f61d115d34a0a6e6d5292d59ac5e0fd9844b2cd9f312f104acdea4fc18d)))
(br 137
(pk 7 19 0x16cf3666f914cf34ae9cc5e6f689cf34b4b4fe29fd95e1a2a61a5b892b9af511bf5cc4db626b87ec4cc59b78d91cf59dfd7acfc4db6ac8a9f5fd9a2b57305a3c1f0e989516745e9934f3964b3e9)
(pk 9 33 0x4231caacd3e1bcaacc844b13831f5cf4453f96dfdea399a23447f37c031ee3b5ccc47ccd66354e9926c803fbf354d3ef0d67f2dd78b4cb99bfd2ad25f770af23b56f5598d589534b74b27f69708ec48af359f29a7be6883fa9af33f5eb8e9f2acb608e79895f0a7f6c669e266d59fa6566f537c3fd2c4d16a8ca149de751e339782ca2458efb60ab15989ca79a92e29f899beaf58f3ea2d48a3a5121ff88b3f49d878e7112476267b34cd65cd462a38472689c3b0ea49cf828f4923f5e228db1455b7c5e411d13b2ef108e33696ff75ca396cdffecd9fa31c8f9465d7674cf668ade9aece111985a3f238246a67b15ef675e2cd434644f7f0df2d0eed8bcce4fff6928fc482db1239f874a208ec4aa15253f57bc6a67b344e861707362226733d9a6ee06af27eb121d5fcaf37c17339cc5e339ab1fc8f7cf7a489a2f34b39fae1d28b2ebfbc95e163136f5608ec5e43d5c6217ebbc80ee754d3be7e889becbaf4b41fb6674f89c3ea7edb1aaf7bd65133a7c4e172d9984a5952d87847caf55913f4336fb62f290bc2d1b790d7d4a225a3cff0f6559dd0d42adf7f800db7a9125362b46f998472f1bf1ed7e9))))))))
(br 143
(br 154
(br 127
(pk 8 26 0x19e2d95ecf52159c459c712c524e454178acacdd46d708054650cd305c126f88a3c03f109c8f2f1cf5931dd7f81cb7b651c167e5df587ea44b4f3c48a2287a2c0f37176ba8f45f3154e7b081647176d89eaa0f3e89d247a41aecda0f53038bc633f39f8a01ff98caa0f7fa9917adbfdf641aecdf11df773c5844fbdbae8d950636785c78cf0f07df625948d3d29857ef919e0b5b804d304a65e6159d627638894fa83a4f36a1b89b42ca417aa9e894d5e5fa7a17a4955f737f1df6bb2c829d3a3a1f0bffc12efd2cdb2db194db454bf489bee789e533d71f9c4f059641c0b3ec540ff225c1158b2fbbfd8c272f5fa07297d976d83239e490fbfd7407537123c7f2bfcc5363cdc8f14db4aa0739ef0a2d1478584476f)
(br 122
(pk 7 25 0x7909e0b0f4dc3b7388ae8e2133e6dc9fda536091994c0bff61cfad78f1a4ab5639c00f3f97ad36098703d9c12a8bc17e5eb6681cf21e036743b1a7a47acba6d74e7b5d1433fc91cf5078a8d2bdf6526ac1e828881f9a66fa9ab69336cc59b998889f53750b560b19b5ca79c65ddfd854cdf51abb6c37d99482e6f9540e22e907bfce78e616535d6adae7d0d1d)
(br 157
(pk 9 29 0x8d8aa731ce6e536339e331f5679a59fa8af6687b1eddfe7ad9b9ca5961a0b20fa819f7ce7f31f812f07554f305e5c4d31a0d8e4f0125e63b1aaf8bcf2cc9639e5334b1ed8f3d49bddaf58c3b6bc121d34b7cc68d82be267acedd3be7aaacf58f033053a6c7279be5ba0879a5fe44c6037d554ab2ac729a1d1f17874b7f30ec9e0b3814e99126d7abd655becdf198760b1182ff038abb77447319cf22e1b1d3715389a5e652592bc8a270e88bf5f26692ce62381228fe57a0112c1dbb1134ada5679e5c55b6cfee09673d1fba7af3b5ab56715e9653727b1da52df89a6da23e2843e30b538aac79af0931eacb752fb433481d6c1a5b4f43d998dbe5b8df41c63d1beeee2f669a56c3cb22a23ca6da0739bcf2dc3df7e26945a09be0b22067fd74278c1acfc81e13c53579657b6f8c0e2f415fab68779f1058f5feba029e25bd99be39f1601291392cbd116389f1e7781c3a557fb3a528b058a77714473f0bd6ebb47804b7cd2a9a4e2524f799cc870d43399a58e4f1fde95e270e91537d7)
(br 119
(pk 4 9 0x2d6dce1d666f9f9ae55ea8f6d)
(br 187
(pk 3 3 0xb6bac609)
(br 162
(pk 8 22 0x9266c1637ab6b5673a296c1f79a9d3c252e76f7d9ce34f5679e60fac88f6f864fb9ee9e6226f8241f3647edd04bdf4ad3256a014f566b1a6e3d6ed593ccf398fc8a1dce9e49d9c4a58c06d59659a453cf98747e1921c0e3f4f87fcbdf22beca58c3a06c8f861ada0327a6f6659bee4b2497525e65dc19b13ad976dd8c8733791f988965407ecdef84ac3eb34f7d96f6cfc82dfa47acdf6c4622ffb8c51e0fda31f336a1d6f1887625358f66f27df9e3623c1e86fb50aecfc45b37dca4b2c6061f8df31918721fc964a40e8d8ec0d599f9c58e59cc9f734e72c9b4533773afd1a1f80e186427f5f1)
(pk 8 25 0xf98c124fdb803ceb387f17f8629e6915f2598ec27e3599a60a0678d3ce79f542c57bed5aea1c58238dfeb5e9f43294dcfaa141516348ffd83a0faebfce7bc92c74be312dbc7318e30b1a5fe0679077189d3e57aecc707c56ccf05cde9e27d982d7c4166f22953c51e6f92c25dd2ccf2b3da27b3cd2bcc13c4044f6f0ff2e0dd5966d59505c9f03f071cf11531cdfe5be1a391fb54c2cdb766e4fe2b9a59be9e7fc3c410fccf34915f7e46fce89f9a41229b1bca860ffd1e9f5fe1e1db2c82dbb1ae979750e6aeccdef325e6f5)))))))
(br 162
(br 119
(pk 7 17 0x3bc38a9e5898f665914b3d8d0ab89a920739a3f5c2ade37fa9aeb3ce9ea66ebf498d0768beb72b3d444aba1c685bf55f3e9bc7714eba64c5843998a0a7e1cfc15cbc9a5f5b15d14b60ea5)
(br 161
(pk 7 22 0x7c1ffd5760a49ff5e78ecdbeb2dbcfa5a599c522af5696b49b33249699fc9b5cc8b79579b63ccbc6c5dda730f16fc9f43b59bd4e68f078e8e699f107704825d0f2d78a240f112f56d25e6f59eab375968273b3f5c2b5d75b7981fa449be828b20d9b1)
(br 105
(pk 8 23 0x688a3ce66f8bd9d388854ee34398a799cf0a8292d596a8401cfb18df53a49663f7177cc543cfe462e95dc5bc78e791e79cfb60cf3d24fdb228facf2d025d77c54b635843e984bd325933c4ec73cfa4b4354821f29e22e8455325be3572150e5839f295080cb32a749356cfa292597bdbd8a29627e74936b75b49316d1eb4a27b0f945abc2de92ee29d0fa5a94ef9b73f411eacd3c5707cd96657b19be54ceb1e39d22be62bade363eb1fdc1a4f79cc88bb7b621f19b53cae67623efaf88cef338860de682ceaee778ebb06294f2c19c5427e583997a8af7841f8195c9d9369e0c8b579936890ec3f9f2a4395de63fe94298461e7032fbddd7)
(br 98
(pk 8 28 0xee259756627489134bb4d22b4a73639664b43f4b3a1cf57e265daecb7db1cb49db159d5ea1d04892f93cde2cfc67e3d24f522accdece88a5f3792c89f331a2e345e7373817fa83ef81d3bb2c8b152ef397cc65e05f4b29f50ee4b6398cc7eac7f3215127aa3d8ece87b744b5a33f5c425f18ccc473da77f89e21d630add2d2bcc89823198ee82b9f29f512de3425084bf3414fc9fb8be5db37489d8cb28b0eb5c7bf424fcddf7912fb16f8d66a145819437a06c73825e1c4545da545af4ad5252b36c17beb7ab0069e06cef439cc8ba2524b5057b77fc4de853f019fc38ab560cb9dd1d3232c8849be2df2eff4d3b844f8f36cdd36958ad5dfe20fd0fe2e69239a93eb14beba6f33d5e33d6606d24a1852da2b08778034f154dd1e44fde692529b57)
(pk 9 26 0x10e0df67f39b964c663f7cc6632f2f8bebbb606dae6ff99ab6eff731abcb6871e905bb1d8bbea1dbc5673e5a0bdafe6bb24fb80602c229cb08a6fa942ed1bc9bba5eab3f35ea2da622cabc53c875798c5fa55f0e2bccce71d96e8a5a591c76a2c0ffbadacd7a27f12943509850a699bcfc62313f0796a3c2ae7434394bcce65903147a752536ae1848ae745dd39a3d0a6989cde0bdbce6b733d8cb5ae86ba57529f278deb2f139c9fd8caec74f33a1985a50fea142bed1e6989ccf37949faf4e7f55282f79d9b6b5c9ea12b8b39f0ed0a86a17dd0e7e5993843c7d9f92859e3efaec4178eb1a85e6de10fe49f66439fa87d30a855bcfbd999e3f2d258c5664f4333cad47bdae43a4cdb080f2a5950a1445f335c9e8de313e3cc25d67a489cdef2a50fd171507d36dabbe214dc6b9f50a1ad92dc76613133cde3cec9d25e123c06d737d0a09fba483e6cb58cad5ab2c9bc7bdd252b689b87b724f9bcb1fd42c8f53c4ff11cc73dbe4f19b0dff3e913d9e33c9662b315d84c7f569c1)))))
(br 122
(br 182
(pk 9 30 0x1882c8db7a6cc36cecf32b1340fe746fd2ba58a7d33c37d9956b8c542850318ff91eb30707fced76944d37cdf6e05b4c875707dcdf6f8f5b9d7e52b4c9f434f94f03a4b5ce78de546a22d60bc536244bfc3b2d34b43e416993793eff05b151b3ac0e2299496b3e80731f29e35a649eff2a4cabb5f34a15bafd7ac126947874d6343523e5eb63395674993eb5caecf115e5acb6de2651468df2b5991c3145ba2eb156e997d953599ce2d295c3a8f42eac37b4a352d5fa9b9a6669f8de54072ad5ccdff01c77c9ab030a8d6b879cf0c17a4b8d532e91660bb9cbedfc86b5ccd01117475fa07816fbbb07424e7b5c676c790b5a2d599ac12269cf37dd607cacb3d78a1059e1388cce7db15861aacd1e0e6bff99b77d44f2145e8fb590a1e07eacf2e2861f9bca8530fba1ace20f4c88a1c29d7eaa5)
(pk 7 18 0xae34c385fe56c6a2d5f3ef0debebae35689fe0e5a7ab7c35d58be075737a95b8d2452f8d0bca734f2b76b2d877349cf2396cd4e6c51e83b5314c30d2d35807ec8bfafadfe1d6b95e73d37439eb3b83bfb5b914d257ba2f8ae5e08e5edf116e847351bfc868cf9a08ebed654b639d9a3b5348b0a015b81c855a42dd3496cab4bb3))
(br 194
(pk 6 20 0x1b56c3a5bd7739bca53c4a54aca6e78d3489dfbb8751b224ab34bb5ca70416f22d911794d8a6f47c3966528cee8e7865f61a91c73feef5)
(br 174
(br 118
(pk 7 21 0x8f5b35b6a7f1e86a28d75d0caf1520eac8fdb294f3b6bc3577ab8f18f0f3eede15ba018e7b713b5b1d7ed990e6db627297d437a97fc1aff14a549614afffb896d70d1ac4b737896cd50eb39204e8a064face9aee7b1cef57f12dd9bfd32f537e68e737aba7f1abed422738a157ebd4c5663d059a67da4abfc8af53)
(pk 9 30 0x7a4acd4b451c894c7345b75fc5e823a489cca61d0339e36748b55bcd2db136a1eb8d7b67a2739e646f89c4deff5d08bff86a51ccd6ff6bc5ebae9151c5e17de031d9fe162b8ff43f8fdb46c54c48e2b804dfe71e8913c473d5f34b74e8e63a4969678c16b1a5f173c97073d8b34de661d0cf5cd6831efeb88e6789cde998f08e3f9599c31333d2989608db857d2d7ab7138aeb87473ed8a6196e4b2561d3d3363643064a59d138684f1905c785e0d66a36fb1e95dcf4ac73ed8a96514cfe92dcb51af6c26abadc4e6f2762d45fd9b6daf33add1e62e793c3a67b9ffc69bb0e13f9f86d2d44b0e9f969128234a44f570356d7f3bcdf3f35d5ca656fbbefc4de4ec16ff1cd4aa10f2ddb43b0eaebed9711d057aa14936a1edd999a2d99fdd7a274ac8b6b7f9bed7638bd1eb3f51d274dbb2e995b11de791e1e1d3497a6a097f96e5707b10fdfe921d6951b0793b2bfdc578c87ecd6f2ccb707b1dcf9afff53ee5737cae1cf09a652f9))
(pk 8 30 0x11f27cadb9cb2bf905cdab6294c44fad75d7a822736f2bb781c83fe01483eaf4c814d32b82eb747b5cd66fc916c1d7c6f1e1ff4117d16ea943de90ab826a431e8186f2971429146af2af06bea34e9cd01e22a9525eb059a7bc66a64be45f29b9495ef58714a37a85ae853ef37296094caf15ee942066bed14a578058a3339896f24534c6aa437ec41229a6ae51d6ed58a80532536d35c2750c12bd339a5281fc455819f1156de7d1ea19157455d0b10e7861ac727c1b3))))))
(br 137
(br 105
(br 102
(pk 4 8 0x73d1f969477c3b15a51682a36d7)
(br 115
(pk 9 27 0x27c29851966752060f59aaa0a9b19ae94cd103edcf8a53ff6b024ec3331658f88e49f6e78b73f891d6c542858aa670788df4428f94cd11982d8ec4a24bbefbc064482dce623339e07d0c12ac07e2918ccb323b7425c558287ee7b1255aee339ca1b307b1d3e50ed03dbca63c9b293ced975c6803e1e16996b98876c497c666b3ef73df68d1e066ccb577c2f558f28c9d98aa8bbad84518fc0be29acb879c667dfa574b33cc7b1264efd72db5f1220a7e1fdbb9f8e1c739ac92823fa12487df6e919c2812e675df00d482f35c18f862aa8318859ab165056b1c5490b66fb4618a3b64dba96cc50a6f6510ad1cf2937aee242cb9cc66d89296518956ccb7b63441842a66b2cee107c636ce782df442a7dd1dcf365f4926f12b6cbae06bea1cce4108db16a621a5a8c46aa2ca917705cd8faab016351f3add90fe85a10f61)
(pk 8 33 0x4d9a6dc34ab74a84af0ac16abbb2b799e5f2de3d36e9398024fc3f38bbad85025c062d8f995cf77cfa2dda53c855781ea43584b23319518589c7929dbb69f4346d5550e5629a53e924627e595e991982f18ef2ceb98cde429760b876934b1627292a85617a644e3d6394b196a3e399a56d32cb9be8daec16465587278cfc997698d5e32d9942fa345336c4e78d21f816674f9be1e29b334c359665d7460e6ca9ee9721e3e4ff0a310b18a34f86b483c87b31a5dea105f18b7961cedccec541596c43f1a5a927d4cae984d6e79e4696163a3ce6d70fc697e6f121a61c62c6cb7a66543db3ccd96c8dcf3bd67896d07dd4691a7c8bccea1639f4d7cada1ac79d)))
(br 98
(br 121
(pk 9 32 0x428927c3c9f5bc7da588e9a4fb7d2446a2a1f51994de908e7c0f16d0faa1ce78039fe74acde7e4fac88901de966e707885d2bd453d5245b8e4dccca20347c1722a90aa2a99d77fa94c420f2281ede33b75b13af8deaf01737c2e26bd65318153205c74d1f34d248ba4237efa85a88979ea59aae58deb21f999a45a4efb39e5122e32b98c0bf497cb23346cdf2bc453c0f1df5cc6a6a3ea15fafbb289dce4f05c46a27aaf9a537134b7365722e24c4acc7e438fd6b69cf032a4d365a844487e2f07b5dea3d16f5c2381533bca7181edb04533723e59a1285ce53f68c3bab8deaf11201a91a7187edf31f38be5e57279b60aab11896219b7aac73fa9660d30f67ce4393884876f19b2f18c66c55529b9b4ee73b9e63bd0ee17e34f10f660caac275798aa26d5f1545e62fb0f6b87a2c7122aab8af263c6288a09a5b41e5273f1a7d36bd0acae33318cdb4aede5902e774973)
(br 115
(br 122
(pk 7 23 0x1670596228cdb8b58a3be2690abe4655a9cede1f8589f0f317d13eb4665f5d66cb9d96636c7385c9016e7828f313de50a494c7a622acfe5c035b534eec48126f49534a25f4d8bf5c04b1179ae06b65f2de9a5173c1798c12d6bb2e73c4d276f7d89537ecd59bc3afa5c067e4fdb0ff2b3a2ac28de422942a76136bfab3e8fd6c2c1de7d7eb13245bead0a8c94cba774126a3)
(pk 9 28 0x4f9135efb1deb588de1f5ef47b5cb76b31545d21f8ab6f2f6743fba65ca2530ea3dae2f0f6bd6e5a8e0537c1f650fc5dda4fdb3bb1af787b9c5ac6e7c700b0f5bb5efafa273a76ce9a67d867b7d7934412396634f83e5e635d048b7ec5e821d331ad442282a658a5346cb2a681375cf03f5cb71bc3fb707b5cb48e244152fb0182e6c0367ee707e5f8cc7149fbe9a52731a0a0fd31c5ac64bf5cf3263ac8a43ce7ca3e8fd3616c49f5b0f02ff57ebcf7d8fa21e5ab02ed288b5127bef4d977deb69d8d65b8bc3e6994718dac6a589af5b4f94e26cd18702daa4b724c4cf88912bea126cd79bc2d6cd4d35f04a259a0cd9b5af7d9f17daf6573a926d3b1afdb8c59cdb2e014b22251135af04ad923bed305c527eef37c4ec89694a239db71e5c4736c465cb3db6e5f2d7facb491ebeed8822db33f20ebcf3b36afa6cef32ebac4449de926f3134bad97afd7dd08a1822ed4bda6d5f3787e8cc4d29f59d656af191963d2c41a16d523e8fc2e276c78e1e5fa27c8c880d9eed2885bb5fe8248974a6c66517791937e5cdf232536c9d9664facdf684522ce333f8e1491478f56f2c6d7d627755))
(pk 8 28 0x508359dd1a0ad9181b1814301a333e5bc12863bed2c93ce693127e3ca1552af2b093db5166569718c3d2e29ac24f17a1c84d291e279591ec41f23d9d8ab7d20d0855fbf68893bf48e961496363a912b50997a513ac72297ca6dc699b5fa6562230faab3e7711cc8cb4fa3c4917154b48cc589ca9b7dcbec208ba4cec5e34b1ca0fa6cbe99e73f00c1ddf53cc2958fac446637e8c79ce8ebe6959)))
(br 77
(br 102
(pk 2 1 0x3f41)
(br 189
(pk 9 29 0x166c497a4bd66b37ca6671d67cde530e8c9f5948cc28770b46011bf2dcfea5dda04af9e31e5b29b1c39cfe1d1737c42a178a2d1f5d46230b4321ed620bc3ba35b2f8ea61fa8d8faebc6137c0b87825d3d58ac847895b415e21d6dc6624f12aa0956da6fb12cb5e0b18a9690efd26321c87cbb1733d462dfae16e5d36c71dc3f290ac9d96566f1467d37a84f19bb5cb3692cf2ba5b43c0fd19be1ef430e94216f1a7128b33c089763ce26a6e789bc7e1589a676c4a92cef4f1270eeb2d72bc169e1bcab2bd3745a1b197db589a67d22b2d8e67af4e6ca4f3ab9e4935e41b329bc4bc0230b98eee934b6994169f4145d1f73a30789d8ec617816de37c785e772db498fa4bb0f23d19214da788d258f5c37a7bd564b3758d7faa082cb2ce63155bdeb7a2db0cc8c3892cd0d9ea5)
(pk 9 35 0x10ec4984b3827e7d2296794520d99e416f0f5830eab05307d45659e39066e5783f6f8614da49d8a7cb392188c505854d9dba21ce22db3828b625ab33caf434fa4cd86f1121b241a651b0cf8ecd972882e1c0b9b1cfc52bd373d49d89626b494fc78fa5ab2da2cc74d9adc38569bb695e0b625913a7831c69f059659d3c94c0bae9069965df7b568fd58906ca7bdf629ea625a9a61db5372bd0c3c3e9a4feb5e336227229667f4d68b33a6ece9a43b7419b16f50b68769f33c0f70207acb2d541072d85f6014f90605c933b131e9b2cb69156c8c8f3197b13af3a43d4a310dfeac2c49175c8f14a2f4662be1e58b6ae83f1e702d76bc4dad113768f07ce7a7d8c3ad76acdfea3337dd49b00bbcb2d1f068976941ec714bd4cfad487c498eaa31e08ccc191f452ce6ea12bd889ea537cb2d7f1209058413d66425ae747c12bc5b77defa7c832245b6186992ab69a473c3036da996bbed2719059c53592fa94caeb3a452a9879660fc4b99661099d1b144f516bceb4f99ed739804d20f478cec4b4309fe5b6bc4eebd)))
(br 70
(br 182
(pk 8 25 0x21cffc5af308baa539ac87e1d9a5eb9519508a5521f87b9caa8534db83d60cddc4daae3b693ea565a6e65c598e18470ea47d59508a523e5b94bab4296f0e9b4dd3c8ca3e012b55b4d9a53287e726685748750fa942e717aec323d1f009f5320f22bd64f52c23ea3dd6cc308fd169bb727e3ca47d5b9d6992abef634f8fc428b4dd8ed2a94b23350b3c6133c2c7d33f5cf14df898fea69b5e735be719b6a6ed72cc89ca59ccae15d134693f185648cb9e8b1642ccf164e7969199e9bd0b107eaa6157)
(pk 8 32 0x875b30a6e5273135b4fa73cd27af8db9ea1e479dcb38fb5cc73274c32cdd516438ebeab242b2bc4694661d7a4dd3cb28b32bc684af6243a19cef18f39e8a107d2468b3a83be5933b4ca6c776788d8cf50b9cfc4800c343b12ceddae0f0bec5eba513426be842774dc86b267b12452bf1c2fba8589fe75bc6992a824e673b4ba5363331c3079471de1d9465b34f89a73c2b0ed3ccb9b887b32289a9b8ef0a657ab0a2c1611b9fd5d23b9473e9a53763b6acef46272a6d32cf509e2b2579f8754391f46c673d8eda8b05816c673db5428b3ff56b93ccfba1355c1841ef14f7d7497c4232accfcfaa3ae93a65741442a1590c2faa5ae9b2cf125bb3c53322f8fc2cc78659804be3f6d63f51a5d9fd9f77aa5))
(pk 8 29 0xbdea21294c9d3e6ccf5853d5191466da4373cd29b63b19d21ecea2cae13d57c44f273d42c0f3d58914fcb7678ae0b65732fe6913914cf1f9bc2b2b82ceb237511f63a7d3685f549229cccf1395c9fae05a3cf2535b3aeddae35ac9a445cdec21e2cb2d1f8c6ff486f61f51125a757d9f570a3ea682e9b0887a304ea3c8f53315cc5bd247fa91eaa7aa4a36145b19a58e754dd998ce783c8cd216a440289d47b5dd27d4c99e8aa5)))))
(br 127
(br 110
(pk 8 33 0x3a4887fa4df3f54b4faecfe948976edaf69b8f5326b799d43f614d89b9eedd187ff71841c18123fe30a6c5bbdafe8ceabe17b19ac5fb622171ed6cbe613a9184d80ab799223db1c1ba1cda4d652856312d1f05d8e17f5795d31b073e53f0fdcd195ea2c2bcb12caf291ef1c616d1ce08587f360bba47395aec78bf51ade28bafb9f96fff122c8127ae965a6e535d9198c133ef3c4359610c2992ac481c8b5a9a80378da5b6e598c2d7a6357a3285008b33e5b2bccb9f3d08dec845bcb072b9045675436f)
(br 102
(pk 8 24 0x49c6030ac83f69bf342884b40e61006c36c5e24f9af8be7579e54dc63109a9acdf47888bdee0ac1359125796b182db4bed72cdd1a4063a83de80097ca9ad370347bfd24b2d2817e6c68c030bbeeb67b2afd6281c5ec211b0af99575a53989afac72dd74fadbd2850acaf4dc59f15239dad95e263993ddfec7292c99e8f3f3fc75cb2bc458c894dcb455bc6d119d4f7cb32591799455bc7be323c2e39cdb126253659269f4c6af1bcd5d247)
(br 104
(pk 8 29 0x959ac1b607179edb58cff7b8c26050a0d4b6cf95a145e3d7d9f4324aeea6e5b28f2ddd78c318ce2f69b038d47b8e88e6135bc4ceaf0476ecf03a0f980cdbb5d9d1785623886dfa2f5bcf47a6e6b2999cb53fbcc01033f2cc219b77b0f656fe7ffdc475b2dd6a336abd0a6d86be0996146beceb9ccf1ebedfa2da9b99db5cfaf363431d2f6615790f1d0a17bdd89789131bccaf11c3f5f6f104d59d82ba6f8d4124146cb6d635b67bdf187141903623816b6dafb8b2473f799370a06456067eca13fc0e187581fd9ffec2bf50ac50ade223a767f8a82d5e65b784716f04d7d4d71bdfd05d95af5ba6dea0e01d683ed29bdea23b5caf6d5f75)
(pk 9 29 0x83f7038bcf55f39bfcf57b5d2148e35df73535ee9a536d79f775359eb33adff90dcc5b356d37d050a7b071edeaf5af8f68c8673749a4436d781b35c5395ffae9180ef62f0f72b5ff30be93e6798d40ef70ac42bd8bf9a09a2d7049bcb47a694fb1bedd2866b7dcf73a8f60eb68a1aa14b4a69b6d5db5e82fb4f9beb6462f2f8e6f64701cb795a2ebad799e7b611fac82f11c7b2fd3bea3da31f97b75709a5e2ff22c798de67b912bc417d9c5f72bfcd161961acba90cd46d4186437500a061f9fe6b52c09033e78c450b933967d5ea36132e7733ad8ebb8cfe82e9b3ffccb7692ee29326a670b04b75112fb1df64279aee247f8e6ba637b3a7fc0f6e2ccc8b2d1860b85efa1a99ebb05cdf22d4b0f4619d447229ac4202a36c4b2d7af73cd960bb3ae733c7ec48d4d6fb4f9d57a214619dfe2223f3cf76e15eb6cb459932be96f121f7b4819a9959d8564122a4bdc03fb17d4cd6c27ced7a213cd5ede541f8d486c2f307cd63dde9241c0b6f2b37))))
(br 177
(pk 8 34 0x3091a09ec44c5e6754390469569f39e196454a666c90599db4f6c75ea2d2b0ff1fab122c97cc48c16a1b6395e6ace93cf5f3b7229bc5ebd912521da7d8d7687279ee5f3086882af615597d2d36b129414e28522e8b153ff5624622acf20b9a416119abdf56fb70fe236d2f82e5934945d48b9420c36b1d78f3ca12bd20cdef641fb9d43ac4fa8c7f4479b2b35326782feb86cb79b0e2c26a4515f274cdc35730440911c6453f4dd940b612c9ea353d33435bc9e627143ff27b3ed89a4e76dfe57)
(br 122
(br 119
(pk 9 25 0xbe43844ff93325921d9dd20702e567dd74f86b2f3af12179985769ba3b5aa89a4236cf635c179152fec599b65915ef75a83ae9f7acce11690380ffe349163cd65d824d10586ada369f3aa4a89328fd585f8ff235d6e09067b7bec56aceacb33b292b9797087ef2225f8917c5e7024496dd483039442b7901d64ce7b9c4421aceb4c2f5b35be9325f15f8a7d05bfd9d2ae61d917a7cce012fa0ace9f9a5af4cad914146d8a591553518991165603ba80ea5e799cf7aee8e5b2a1adcca38a005a5f704451eeda6e3628851f5e1de78fc45063c46f5cd65ab675292b8a9a4b25e43f90e6ce070d7d2303f0b5a47bdc345a0b523491032cb1b10e604a5c4205733062facff8228ca45a1657bc9de8f9a265d705c0b22a89cdfe7532db3df1235dad8935c50a2c923d181b74989577fe516a7d287560068664af3de17342f9ee46fb414653e8f5a6b97853af6dab3ebcfa9e4ff4384d66a30b6ac2ff9ecbdf20838aef2b243b356cb480b47ea4cdb1ab5acd3599c8c7d8ca64cd2205fa9ee57a9335e41f7d81cbe469f7abb271210846b854ca1c696cd6694c9535)
(pk 8 25 0xb1f782da669017a5cd359458919ad2994f13d6462a60707ec4f73aa4e52a6796d7c7d7b026151ece81fa3225a779a2f3d0c0207285d27b3c9ed3633d372b7dc8b9170594b9a7e4fc671a8704fb41904ab12f99aa233816866bd9ed28d33f149520ac8d3ecdb80b7bf247a88bff70905fb77b9486a3cfacd3deb88c45d8998bcb4fbcd6ad0c50956c4164ad481dab33de45f0422be2feba7ed8c5f7891cf17797dcfa096bc7466a3795b33544be0792048128c8f1182b6ea04bee62594ade4346b11f9199f71d0d74a1bd677c11cfe59a2267fb152cbc905e89f7a6cb364a1bb850e8d4d66b2d428668becef922fadcebae6bcf40e03b77c32935d88a519d4d7cd5b9f644fb8721d817df6cd7d48a73))
(br 157
(br 125
(pk 5 26 0x734162955fd7e9d669355da6c3a0bb5e6b7dd947afb0081db4f68d9be8f5b)
(br 110
(pk 5 23 0x39c1d5eec9faed190acae7474505a6ef2410bb5e523579b16ac838a66ffb29accf)
(pk 9 33 0x8b7b196c407c0187cfc8a1f910884aff6e33c641daa97e23de28c66daf0590f299e224f3c12d594beefb7acdf7b1e2cd3c48a36caec99f6e0b9be0db7d90f94dec7a65a74b4b77bbec7bdaf599767626d11fb865c5adcd4123f1dc604a3cdf16e12f71a8cf1d95822f7c502af77dc12531ebed896f2dd86ada82664101723feb37d168dc13dde794db51e3d04a9d0ed76d58cdef5e6b22c83106d91edb6efb906337b0e8388b2d0591f04ce8db165c67d7b1466bb1ebed6c3a5e18b3b1dfea9ad5876bb199ad0a0b43addefa86a0646a551b34a3df69b18ebcaf765f70ef99f71991536d78bc0e6d7642b38b1cf72d5b22b35a53cfed0e53336146a058bfee9b6257bc7c90cf778bc94c67872d179adab33e6e6bc01f1039bebfb688be6c505b56f2334d8bcd667adab87b9a9e2445366a08f6065ac47afb1b542c6f5e7ae30d8f76e7ea1b54b3ad09734c838a5a6b3ddb5ab17ac4ebcd03b987b1832acd222c60b62f36694ffc79059a63d7d88bd657c6cb15654ac92f04b466b654eb69ac199afaaec0e6917af56d36d78e641d77b21caf8a47)))
(br 125
(pk 4 10 0x73199ccfc4d1105de292873ddb)
(br 118
(pk 6 27 0x1cef732856972a1856870d4dcca7b6f78b16b9f62a1d7923354d9cc2ad6033b20e65750a9786ad733ffcece68ab453d7ef0589)
(br 172
(br 121
(pk 6 29 0xd268e5db42b52b6e7ae95d90d953417c60ab1cb1079abb4f8757f1797c7b73106a166ab81cfd1b62b5cea1de8c9e69317dd76221fbd5d40ec54dcd41b891a7eb29)
(pk 9 37 0x13f6f8c3f81078cccfd8aff1a91b34737f457fd91c37e3621f85c3fc48c6b3eb0b7f5c60737bd7e61dd918e1d16da9f39b12923d3fa3362afe077f9d6bd22c8ec705d96f27b2c95054f5c72f9bd60c8a853f2bce6d5856c4a7cd7115bb56e7792cb34596f2f98c390feb15cd49f27d0eaf7dcfe8cc456e2a597a9cdeb0add42cf516e50f3b56c4bfc873539b4a7ab79f78b2bcae7e1be1d146fce8deb38d7a31739ec0e0b0493b3c215af4eb674b2455fca8e6d2f58d3d5ceb72bc8ace97f737fb1267b35d9659aef52badd0e2be24cf0ffb2697ac2cb2059518e5a710ac8746d7f52b9bd25db58a91885ec7f54383ffdcbe59624d245674cf39bd70c334fdaf0378d042b349181c717b7ad3c82b7c6cd5bb9d7f039445ec57adab3eb4a315f33ce63314a28c4abdb1cc70cf5bd1cc8c3657f179c597f619ffa14f56f3a8670e15ab1234943bfc8a3f256e6b20c42decebe4679d71201562679bc2def197d4d2ad247bf5bed89ec9897f82e075b97cc434b2ae3a82da42a9f94a14f87ef737))
(pk 8 32 0x3ca1bedd97b80c2b2347b7fa9535874d23d4f9c42b0b4297e8d37c57cd15ffcea37eb8f7352282ac46ab23e9999bf727a1e0a6ce602e23e438c5afeab99c6575cd334f5b4759f0d2c2c1bcb2bc34c68f228a26f5ebb28f674475dee66cd99af66586a16674f914f69b46495f7a91ce8e228cdae512fa6c8f7f18b2cdcf23dd96c60bbc91d0c7b9521cf72ce6b9c3fccc8f7f166dd361a19e3d95fb223f251d896e572234dd406cd0d5fa36bde15f65922a1c412f3d91c69735fc730bf5cde33115bbcff9257f29371aa79f80bc63191d272a186945369b93f121ad1e866a37e3292fb340ebf8826af7f1))))))))))))
(br 105
(br 143
(br 122
(br 109
(br 166
(br 60
(pk 8 27 0xcad5313777fa0f0649d8fb5998e5079cc2926b4604df0ad3e79a4d3cd132b889e4a6aa4d026d462e24fd081f26b3429094292ff49bccb59410cfb9e34ca620f8703c55b7598d51eff63f4e21aa6bec4a9223c17b73477d9c9167da596a1dac852bc4d696710d3ef3ed289457c393cb48fff15ef4d421a85599a3946f9bc551b5b0084cc4ff4f2d0f51c37f9ba3acc37d482355ba7c0db1fad2c265f694e594d5552d38857cfa7acd4d497aa1c762a9ff0401135b4fbecce2f19914d2b7de20bf4b1b2ed027f8781e6fba3fa81f66f6478aff349819b33ccd45aa1628757)
(br 102
(pk 8 22 0x2de3c8123f4af33ff29771b7d85df9e855dd8881d50366feca353fb7e67168790e46f2d99a5e71425579e57db83dfe2256a1c0f0b6b15e5a872f942d635d98a5da5bb0586450b5958769542bfb2a3df711d60c7ecebc4bef9d89ad56d40cd9a16e99fe35db8a1550f09804b77faf8895a37e6457c6c5dd89bb967aaa38af49a7863661a6796914d2b771add659b4cb740ace89a0c85659a762a57a1c169921)
(pk 9 26 0x33ab4be557029f478ccce134103ca5e6cab338dd9666ee238164222a79fe83c36429bb90d8e240abc0b79c93fd1e4193d9d79b9e27f384234295f037c2e1b1ad0aaa33778547e1fa979b4a5efbf3543be1fbac53677fb717ffd0beef26d1b6f9786fbb00ff85fdfeddfe5f46da5d6a413776942f6b697f727da5bed14b17a0955422ab31a80426850f03dfe9e052ffa8e7b5a8542c5e299ac1786cbf6a9f8456bfbbfc6f9ac3c84c7e9667efb9c542e77fa2a0f625f8d725fe251cff4c35a5378aa64920b579ebf77d84c02276aab349ad2dc5fabd9d6b7d89dc90084c0bbeccc6a037fe3dd98f704c4ddc4ed6b4a7124f993fd2ea1ba61926c6fbe8dfd1e1a67738d786c228337f3f33d74c026f0cef70f6e1be1b366f2dc3e1e359541f2dc76870997ea4be9efb8de39f1e3787afcbc87b61bcd100c784ffc712fd4becbff9a8487fb89f04ce0f621aa042f07fa8277aaf56950f3271278994f07cf8e3ad44f68e38bdbee930d1ae14844ec2537879881b695f71ae143526676f55a2b)))
(br 154
(pk 7 22 0xbf671ebd49e5e7a93de6fb8f59a64de1303217b7ad91c6dcce10f38a9cacd32018222e9322e1f397face089ef346ce6dc2b7f1eb13d49e1e4f83cc4e53c5e8d83cd105de649c10099d3e0cb557645fd63c3b65c555447cdf044a1a52bf81c26179e8a5541e2a8515873fb799066f32e662a7227db82ca40f9783dea9f59db)
(br 162
(pk 8 23 0xb4825ad639727115e65be53cebf8e451dad1b5810bcb57fb7cb236de45fd4734d03e295b1f0085fe639c3e5a925f5fc0213ba607c2e169136e8d9c85fea5f053eaa6f38cdde13b5b325bdfe6c9242adb65ba4b2ba4e61dafe6f39d696feab60103e5c5db587936c3673afbd626c9b508cddfced66f6565c1eb73e478cf65b715ee615e55cdcc8aebe9379926a4b7650f13b23e4ab48db7905b6379fa78e8ee4be6fb2ec46f7893f664081df774afc6f878bf1b17d895)
(br 178
(pk 8 24 0x5a2f266774b9bb9c4a4cb7f29b3a338f038bd04162abf294f3441e042dac416b4294acd3b073e9a6b33c10ef1fafb08a47864b4027359d35febfafc6699e90bf3ed5009bba1d77d4220b5a4c2cab292bfd32fe5f09c93cf2d0ab15f8d5ce27facbbb2cd1178ca262b66a1058c549ac2fe92fe662d31fb18bed241c2f2363b3182ae7da4968a43b18b9e7ad3c6a2a2f10add66ae290b24b89aad1ed91723fa566fb415b313d)
(pk 8 28 0xff14fccb45fb65b011a8ef37c0e8f29dfcbf859761adb7f89f946f2f2d93dc4ce5b5df99e724a109ef3558d6d80acc47d0bfc3c2f278d47663953c4d7a8c1a9a2d44a6f8d455ce1a3171558326723c3d66651dddf1fd23be423d5d93c1e4ff1e8a310bdbdce2a712781e190b0e69e7a85ac1bc5366f8d4cac5f6672fecd32855a11b53357d4bc0e632704378f10f0ed685fea2afa45b6c6abf8ce8f73c156a69373cb58c1198a6becbbfedcf503eb6b597097ede79bc37c9f054ce7882a6e637ccc5359af99e7c714f43ba5c35aaf342812e44bd31e8df0fd4c2c2eede37858944d42c7d7f19866453505647d7e17765df79c5c07b78d6844f070768f5bffa4c11a5c17fab8c7e8abeebf81c7a93041e8f4c9bc6a5595e529f672fbcf6b)))))
(br 133
(pk 9 27 0x5aaf7671008ae3b0e7a1c933ae10183e9b1ebd715e3ce2e4aa16dfc123fc4df35ca6365f924cb7e87573324b7978ad44919ddd73799d1b1e25d763d4ea3009dfa7c4a2a99bab57f54b6288933ae2d8f4fea13515622cbb1402553380c96a65ab7fa8ce22d457cb83e8fa0889fb20b9e6d63eec0b29533db1328bfbc41f57462d51f0d059d65fc129a7c3c462f0be18d72f00a67c45739e91a8d543bb41621a250f6af8724b88ae1f177a9d1c5787079c51f413affc0effad3f82ee986ca435094b9b4ac36e7153e83e16c12ae2846648fb786a5305314553282b5cccbb0090629bfa85972a84dae65ccd88661bccfec2682a14fa48bce7b5d18b57ea13d88d48767db9e7583b8f8e7cf8f47d99889cd367137a3ed71ea7c559b287777441f594fa8829f5a55b29de57989ec3c93ff6c460f47c4319cbe849d936bf0b65c46b457e58ce23d4bc111bb2adf60befd36bf9cdc9425515ac19481f324cd3aae2b919cc5c466675a7d25fed61ccb66673f2807321436efc66627ad37fe558639e33f3c87ea2b878872514822b5675b23349234fb5806f62b956821cf5765dae77ae8ecfa6f37cc4669f12bd4f71e5f8cce3260b85)
(br 119
(pk 8 23 0x8376469f2d00a3ee939fdb5c08ccb9b9e82a7c626a310b0f51f0d398d46ee17e63152b3b618a28ac5aff6b35c0792190fb766b9aefb25fe3eb5acc66e8e6f9699d9aec46fb7bd5d25e6b988326b979248cf3b61be2e97aaa816e4490875d14de993c4d40e6562ff74bd64c22996db174a6cfa8f28e655a292693b1f7cc45142eb19e50b1fe52fae785e6bbccab108af89ae0e1aff33c2fcad6652db9e2b321cfca9221177151989ae94d8d4e7d09f49dc288fcb661cf7d62884ce6299135e6d559c3ab8c473c566566133ff2822e5371e493bc6623e645fd4de47ccb173139e9f59db3d4ef39555f)
(br 94
(pk 5 13 0xb54c907c7a8db2de601248eb2fceb863fa1ed8ef7b37c8d0a93)
(br 121
(br 102
(pk 9 24 0x5b8221fd54347e29b6865bf4c55ca5b82b4821e5b16eb9decbbcd0ec4410ed69796c5e9fe49b52dc4d5b4d9975d68c7ee2f46a129bf0647d2167422af14c98d2a3d583f80882915f747a1eed07545fddb4bd1c414f867db905f1ffa2230843fb4b7f5bb711a19e704025a57db25b99f2e1a3bd7f65922bdf7695ab58350bf4442e8e1ad308e856df7134fccc2ac7bcf431146c6611d719d5ed2c2f5585e6a23d5907ec82e62392495a10a7857aac4a58854eb4a04b91287276cae4675f49223bfdfa18b41d94e6112f0bffd0d52d65f80cc8aeca5fa38d58ad65ef46836e35979e61f046f7bead8b6456942bfb334abf51c5b7377d94820d46bbe4f3962540fbae62b6f3c35eb53ae4a5c1c636ebb5088fbf84d251872442652e5e5b2975ba7f499ae09ae5dca5d2350081cc7cdcf)
(pk 9 31 0x2097e7b4f6a9495e6ba296a4cbfb3b63f4efb72dcc088aa493a69322b08a4222c9df8d7b73065373a6988ad5798959d7fa870c8b5aa3b3549d466a93e9d0bdae1343afe73419243fa9aa47bee353146e781c92bfa329a3cef12b2cabb71ea7d0e71674066981df62f3988a3e43a860b58f615f6faa872a1ac1e46cebee8747ba4cbba48f291e9b558aa284a15a4d36460fa2e6227c78a85403aaf526d69aa4f2d7ae5edd54314665555085a895967b27a1ce2b30f7175091426d7ca1151a990e250cdb88c578c0afd5460cd1c190996a3e212997e8a0647d43245793e4cb7827e1787ed288ae78554d96dd1f0383ce662342a93c925a54925e211a9cfb77da08d715b717b55f73cf0d8d4714f3eee7a291ff50398c311e498aaa8d45ef51ded67ad34344573d248ba762ac332b124e0db96b911f2653dae66211fb544f8643729f3ec760134a7dd0c109fae51daa99310d20fda7d68a18bbd6d746b73cc452dbf5b8fcd4861ffd49f7aadecc47d687db))
(br 74
(pk 0 0 0x0)
(br 79
(pk 5 14 0x430d0b6dd2e033d91a3cb7f37dd76254981edf)
(br 104
(pk 5 18 0x1cebabe8fbec357e934300ba45f07aafa96dcf0cf5c73ded949e45)
(br 115
(pk 9 25 0xdb1c473e2e457645ecc4acaf3b66b19825b32ccb62e5f047326ff0b37fdb19c5dec72b38f17767746b03dd6df1e6739f5d6ca59e147d4e81dd1e2eaa0699d9306bfd5dcf9c43b8ba3127aa0f65036cb1133cde2ef3c7c8b919ac1e6f49a3e348f9ca3d6e2f5d079adfbb8e886c308c680a38a4fcc87febe09910a3e3ba107f5dcb4658fcfa4cf33374bc337734b65a08d236ac90ef73cfa5aff05dceb319b2b2c8de77e5f8fbb62aaf91f6b17fccdfcf0e21911ee2eb337c356b5d0d4aacba9acb00c783f898aa75c9942be5317ce26f8681dc3b6b02cb49bd3535fe274197245d9518555f5a1ed962e5a8682537dad90ec3fade9614304ab6ecb919ec35b60f13a7d6750e5ade2f97450dbbad660f8b81fc972962ff47d58e78e57d973d83293b065b0994d97339186917f3583359e7a5a1df65b24154060f7d9f54d2d8b8d0fe393564ec4daad083cd6be1ca262e390d6dc13a3b78028be4cb71b0c934619bd8781696b73594cb48e48f70f3e61b19df82ac5da5cff47c1492c1909ac9239559d33ce4c9397534daad96d7d975fa1d4d9f3e97566f6ab85)
(pk 7 23 0x9ba15fe6edd77c36426dabcd7c6a2fb2e461e2f838bcb7ba2bdf9953c1de1f46edf9c7d07db17f72c4412fe7e6d69515cda94245086eef99db593eb49f1abfc12ed565faddc977edf4873964ce97b))))))))))
(br 102
(br 118
(br 139
(pk 7 19 0x65d1a1e9462b347818c488e89e886305b63107398ce46cb2bc66735f2d9cd8e48df65c472f9cd1e3b155248f1c1a0dc7ff1561c62465f635fdcf0c769558e92cb97c6663ff235bba115550c35256eba418721b6e3638fb628cff0399d771e53a46922ae324db9fe47a111a0999cfd7)
(br 121
(pk 8 20 0x18aab7336565c824133b139adc3717eb926538e0ef1a84bedc6351fd0d634ef8d44162f4c02b140ded4611a0dd8ac0d46677fa932eeba6bb43579b433b79231234963fbc49d731df8eee93b7292ac306af2dd1927fd0c1ba3acdf71ad61f7186b053fba435fb03b1536624946e7917638d78d0c3b24a0dbbcc3c96eeeee03228f02cb7fa55a9a0ed06cb9be492f0c4ab27159d2af431a8af6363a4876870e6b8d1af9d0d12ba5cf8f)
(pk 9 31 0xbbf17359e444c711c5df2b5d5460531fd3196cce789ace8e7f95d73b1c93ae35b5931ad4960d8c26855559d036ca252c23ac9776b1158ece8d766fbec08367f290c926553cb5c7c6999d33b0ed0546d940d55036cea48064ecc92476d48a9fcc43106df78ad8124eb89e845541550d3165b311d7abbe0accb0dc5cb252da8d68a2afcec8f9ef22f3fbd301b5dc4ec70a58066cd544763bd310554a51f2caee27ba62a9cf139171bf61e46aef8d542d731b9e192cacd7659aeecea3e276ee11cfa162a86a12e2ac5c16c731105ac8e11dde795f7da7f377159ce23b3acacb39e59b9d9d63948d31ff818c411319974a4c8e62a289c6eefa035eabc59b4a57aace755358764622453ce31513b5cfa22b1cb24708e070e4d9ac57c3b19e769f58e35950788ffd7443f9ca036bdf9369920f4c3)))
(br 134
(pk 9 32 0x5d1039d2d6b34934c93b40f5d5b24ed7482d16453f8b6d7fb62036b4b66a32b68a936dafba107d7445b1e15ced98ccdf74b5da54582c8f87136186afb5fc5b655b245dee88b589371e697a59724ed36a927d24e5179af5c2d63359fc1787bedc844e77afca86bbf0ae522beed55d30ec0d89d9d1a89a3e8aeaccba58cbd0fd3de659fc15218693579365dd976587f10865482d68f28fe25dd746be9313eae882dae1afc61d322b19d9d6997475d626d85492cf1bee317d2bda56545b5c662051693139473ad95a54cc335c6fdbb59668a15950ab2f744a749a06d1ece8d21f9c59b133804df5dba574d86ce68f37703615a1dce93e40b3c75f1c9b5d15f17464ff834ba36c1e629b7489d327d2cdb52a19b696dfaebfc307ae1d80de536ada7645c04d70d15bc95ebd4f)
(br 162
(br 116
(pk 7 21 0x57288965178c51f8ba4bde1f3c63d0e2fdaf4b12bee968c8337d369233dd3eed8c43ce63597942471e813f7723496968766caee2317aecab6b8ec50e5bbe6db313bc71fe8348f693b6222732ddacd5b7cdb7440f49e283328784d2f05685abb309b0ec7c616f6644955f22e19a3f1a6c2b428844d33a548a9e59c3)
(br 121
(br 160
(pk 7 22 0x11e725e82bf99c0fdd83b8d85f8cb3462a923af4a8342d50d436528e3f35c7e8f7d1119389f1b3695056860a13a7650d99977314f90c1acdab5ef6539a368fdfa1edc4797397ddab7f08ed1fd21b7d8ab688047d673366d91b49daa5799c477dcfc35fe8b4762ef25eb13daf762f7dfd0e23bee1a1dc113c26aefe6e890454ab4799c8dfe869be4f0f)
(pk 9 28 0x5d113a6c62b722ada488ddb9c9156c0792f7447d1f53c897622df07f252ddcc344f82312340ed3688f480ff7f4fd589df46414f4fe1e0ff0c6fadc4472ce547d2f09e27aed888f5d24e4bbb6cba9d205d24173da2fca5d179c71b4ce0fa0b186bedd272c739a4e537ca12f10250afcad59c9e5bcd97f2618f593d8a6df69243236c5b22afd2623869ca08bd272a3790d5dfd89f7ae9b4327a3cdf114900f1c35482adb5f78c02822f5dbcb14d9be27a9b64cc1111b1dbb2e677ac0e19edc3d3be9204eee8db83d3d263c47daf2e908f3601b9b1c5f667496e537f39138fcb3390e6fee640df96ecefbaee4f0ed24ce521afbbd6fb179cade526d6d05331125dadefe40a08460a9233d719c1c57a7f1fb29cc3c7faa58cbfc9b4b0ca39668626ad9027219ebb288b1f38970a75c0e3ddd7817928e92e57a0a92b86f812f811275efedf11f66fb966c0a3eadf566b99d8fc8c5e82b2acca391c0b8896f360f9065e075deb2ddbe4d8781e8126dc9056ba3177238f2d8396f26e88b7b3138ebd77dca388e7d6ad94aad))
(br 185
(pk 6 26 0x5fd6fe4f25ebf0190647a7994e891f828a4571b1be1f1f9f485e73cc38ef47b58c71d9d5d2ffa58a3137f5c85409e719d3ab43)
(br 106
(pk 4 9 0x79ba240a19e6cd77daebf5b41)
(br 119
(pk 7 19 0x2362bb9f59720cdf747314a856595988a6c23d2c72ed0533b1d048c4d152debad18a0acd977939969068f5d838f31e5e1ab7f464194bb2eda654db38897f4d8c5def3d94d6759532ad2ed36e62f5f)
(br 187
(pk 5 15 0x543b5df49b4a9929da5a158dfb73acd649964eb509345ebf)
(br 111
(pk 9 39 0x1b5ce92c3f4f02a9d2b529745bed05eb5d03b5bfebd65dde791201a0dd943053453f926a5c03b72dd3ee917f72fd49ccab359dde6c1da9d725d778b4229e1f1cb6a0cba20e32f6e0857f9b7dadee9cca43c32e51dab3920c895e9168bfb72a4a0b6dce5d292bae60fca2ee0377ecb8e142857327ad294c8cab6dc4a5d955296bc0a495665c1cef39d425dc9e2ac673ba15c71487ed8bfdb947397ac1ea96997481c6ef7fe4b724ca715b58ce4ef467ac40912f1cf9723158d8db8a55912c711079e66c0e65779e4fbd2232516b920ce92f31a0aba0f4db1cef2ad028d85ddce869b12af029922db889f4470546c8126c3c9b2f2e88d19792fd2d65d14f8f16e0f97f07fcf099c9cc44a7506825d14f32c79260eba1565ca5d055653b58e2f62003421339112b5ce239b696224f2ac4ac7ba249960e842607cabda2f36dd006365d19231072dc935a779b588bc882753b177a165cb76b1de8c0f8798aee2953696e7d5d919cd1b675d1db5166ee2573d0a647608adbbe3bd7f225eb1df7552c1f329744a93c8cc41fc546c4a2f4cdb002d64990aed94e64526ce4d633a34488f697449fe4d69cf77c5a0fe4f27945a33eb1c9e1281a95f)
(pk 7 24 0x1f46366b11f4f4f06efd16b70b7442153fccd80f4f4197472e794ec2d85158b6b67f01fa54335fcec0fa7f5901fec062ec2afcbf57934cbbacbf3bf3a33a0457e5186dd1c7e736e6249a797ed6314088f33f96298adb5613417dc56ba59464c8a3afd3d8a41ae9bfd24c8be932bd425ab70a2855e637e5fe190b75ab2c1e536ada04a8e7f2732fd3cbe6222592f))))))))
(br 166
(pk 9 35 0xda5edd1a83d1e73c5ef22123bf426bfb5dacdfe291a50a25047f5ae526b4efa0b90558a048a26b4ace81b5b837fd7e8b696d72bf69126734b9cbcb2ce79af18e4da72baf38d3c8f35a08ec1a7f49e40f9e4fe7f5e4d613658e6cc254f5d8097492814784c66b707a0924764d83eaf39e49ba2ff31a7b5d76b431fb178cd6c26ba4f3453faddae824489e079025f5b93d6a91582649103b426f28d9ac1f33d9b2c15b35d4939e337f9893e0aec13013187b5e4c7f53bebb0ed05ce9959bcc38c37e42cba2796206ed2d17b5d26d97c2f9b79e35bec04413389adac527fc631e1ab9e2efec4c2aca3de925f39ef25ae48e2edb7ec5ded624fe9e2f39e0d331885c2bcc6349e73d8b4b5d805362f6bdb36d99af1e32cff266bb6c90fc7815d100fd1a351783c8ad75d99e4c0be9704579cf871f76d244cd714b7c3b4939ee4bf3ed8a0b5de9819b7508fd95668725f1)
(pk 9 31 0x7d9744f1416b7fafd8ab731306183b64399803879fcb5b400d489d791cc4ded496e88a514f15a12a8e216e8b13c49cba2fa429b57fcd8c180d9d2ccc8ba34e954f2648efb04e97bc9cc0ef4cc1f8a1466ff4dbec470dcbe82d663e5721cb5fc413c4f3fc61bf882fc6a174a64be6251caa897a74f19b0fcd4bb893c64ebedff0cbfae89746d9ae63bded5a7f3069b1381c26ca82623427ae8e34784cc63f9ddcf13323f56fb89f94b60fd177dcc17dafe23a6cfb7028b61569b094c180e3b2de34f6ab90648b745d25fd8dac129774f39e57c37da8447bd0d660c3076e4925fece0d3d2836032bf9ccaba27dfc482d66ee5786ba5d425adb1f2dae8a046d2d2049de33165d3613cc51acb2ad971a902f59078c0e0fa6c47b600dd2e4171a9883e6b52112f0dcce49898e5b63d765fd7df641f2a112a4d989e0abbf88b5cb44a63332fed14133b965c8b745f692a1204177410f6d3be2bd6b86e44a0a3ebaff33902fb0f)))))
(br 112
(br 154
(pk 9 27 0x32bfe15ea0846f896cbf923857fa93e70ccbcf2fe91f8702c9c2b2cc33e78b8f46db712dff0c19f389612e1db11a2e7397f983fe75beb825abd0adb7a2dc317bb44b43bd5a545a9d1787657ad819ff16f744670c462117bffc8ba2af7fa82466fb2d9d5e82962f59bcb4732c9c288c67170ca670de7ccf33d2a43b29956f744556f9943e78ed08457c3bd368cdcc8f8853257a7f429482d88ffbf8b1ad6ffc9e31e5b2bde228fe4f1432584b3062ceb90ef4162be2c8fb9cc09f8428f8c0bd6d779bd30af6395ab290b73325b6a2f860b2f61442f912cb2bd8b4ffa515ed5a3eceb9d324ecb2872905a1b78aa5f934a5e1b292de594b2fdf441f7cede279da97e9d8e5959d797a76044efef0960fb2b6af1302521f46fd6edaba5cde78e963e5eeb82cba2870a59698bd86dabc939946d636ed59e43ebd22ee50e0b1192da390545bfd04e50a152707dae59934f045864da0206c5fe4fec28f4de7923f942c3b2e8a784f85b6798b90a0fde90abf224132dfc332a16e85645acbc447ee8c38df216f4b7b7ea178457f00b283e56b6f5dcf)
(br 162
(pk 9 30 0xf38232fe6076e52ff4ff57c426eecb2fecb8debe82cb3ed524cbe50b39b608cfccc47e55f61347d4e8296ba67237d48792ad640bd49d80d18a6d93774f886142ae78b2dd5e4384b796584db53e56f45f2fcaf46fb113984ce53fa85b5e4d63b27caf27e3ea1293774fe298565b6db1ade6335bd716d3e13a3bff4544d5fa0b6a845f937eee3acff6cc8178938fca4af45af61968d635686bf41487b597393c22325986fcd376fe2f2da779c9e987c1765edde60a5964df41652fa40e695e4bc5a49a30f2df148625db5d23de60f62435baf75cbf15fe4f326d74301c297ede31498b56acf095e276d4301b5d16875b1145d74a8c499159bc4b5f27c5797f1f22e4d74c59715e2b052c4f6e3d22c3e13c782b1545f92dcbf1fd26a7414b8b885b7592149d95e8fa2e868b5f2fe1ee888524d5e2b5811817a68b2163ec7e80c9fe191fda49ffa45bcaf965480fba628f07daeb06d5bc4215d18701a1457c7cde5f18f9038296ce94e54f)
(br 106
(pk 6 20 0xab9c0ccf93ede6ee5b4f6a8198b79e35f4b93b0320647e14066de088c60cd1c06852719c668b4cae889c375bb1056448b0b11bd566be0ad5678c3)
(br 94
(pk 6 20 0x35df81c1ed707c7eda97cde1d3652762fc429fe516592195e68e0ca3ef4c1ecba539e409d6f5)
(pk 9 33 0x33499a384daeba5813773fd0ac0212c7f676183fb4707fb065f8ce4c270acc4d1ca52794b24d4ea98bf87943c61c5c0977f8f0a9675e76a14ed40cb2e5e69ed50646f8f828f744d292c15935e69e0b8bcd2957a65d168e4ec0673d960cb551fbd0865b5262937f81dcbc8e4f5e69e13a3d599d7f3b157a60358127673daa0ca3fb44f9cb2cc4ce1b956229fc190aef5ce86353998b5de222299fd96f34f581739a383265c7c9d80ceb205ab6c9f10b2d3fdb2431476f39e2a3fdcb5ce6223539ee972777ee72ec7daa758ec9ff4c1da990c9c865589daee8e9f696031565a6574526532d317963f5e9c58e5260973fc378a3e5a0c99c37276bde75dbabd420965d12e88ad60c14b2d981154cbef0afba2d1cb762183315b29f2cea9ae5e9bcd3c724e160eddae0f5d10d93b79a7a7e4d1f508328b851955e37785fb001f2181934f314fe3d34739ee70ca42e62e4ed16b64b5420cbec697c526e974c93b0cf5c7867c06fbb9d60d0a42d09d6b337c5e7fae796c31ca36aa3f0413215cb6a09bb5860717461db03021fc66b6866f1116de5061d3ba29b074ddee472d179a7beebace9cf158ceb97fb9c266268aebd303673c4f3d6d769b52dc33129a85267bcb27583d66f55f)))))
(br 97
(br 177
(pk 9 34 0xf632e8fb32d1ebd69279b9ed719bfcf3bf2d83b5576429ab39fe6728b2a8a80d6679d081c7bd76a80e36f41af39321bcd7c1b1ff51387f3cd1428f1e9e11bd92c4f5201700b7e27e9493bd1f231579abc1ab3117eb0f4e2a8eb6f8705988351ad97c42a7b4d2443668ec75dd9bf45ae395a278384eaa1ed1ad96aedfe338b30d8fe36a789aa16bc30a5d3ce28b6acfb7e7ae9cf5d53568a2fc39bcaf1ed3e7307a3c3b535ae077a97d76da018d1ed4d621a2b6c4269e2bd0e6be393f4e35c33e78c69e59cf826e4350ebb6d31c32fb6ac31ec318533378f58abb006191a6ac397da72b7a36956bc987b5b45d9af798a15b51357e8b9bcaf22b5d0ea18f94838147ea39f4de5aa1295c21ba1df6a74193ed8abb5fc268f5b6d6393d428c35268f8a92c0f61ce4b4c592449a3ac1a8426533bd7f461ba187b47de8ec67ff18a797b8e5f2949a3e82c6e782ee896c6d851b4e7c2abdab1ab0c8180c98ed39f4223c71cf877a3691b1de9558a3b4147cb3d3a4c1ab5fe6298f7e4b17e5531bd45dd9bca41681)
(br 165
(pk 8 23 0x5991b0dc9f7207078bcc573b62381fea22857db9c95792dd3cce3d48dde07f311db2e8b99eab40b97944b9e69feb3ccb49e25c32cc4b79293ef1f6aa4c1911d771cae89194a4f1c66cb1c9e3d3981ccef35dff30eaa2e898db09e7af3629aca6cb8af4f799494fca85aa1a9305a316d1a7d244cba3a72d9390cabea078d9e6544733998af49179eb735b99c071379e62725bfe31d3dcf)
(br 171
(br 175
(pk 6 23 0x17e8fcae8b0d9f58c54f09cf119e68fe3429570e57eb86e14bf933414265eafe13ba245cab687a34f09f41ee2ea3af53cba2e7db1ee199c812d39)
(pk 9 30 0x2370482cb804a68da3e13462dbbcb8977896fccfabf87d6e79f9e8f3c56fec5500d27e645432a56a1150e714365a3f765e32d9700bbdf64513e30dc5bf1823d91914aa472ed9c414f10fe4065b4f0586a0a47db2b7461ba199e3634bb6c747bec461949a3e860b0dc026707d0f744854121c87b6f3d1e672949a3e13410d46811ede54ccc07edc3c0f15a823bda1c4e63f134b463c0b2ebbb61b976bc095a9ee0a2f0223452393e09e627673cdf77e429436d76994994a3e821a813353bae2e8dbb5de5c8f3461ed54b020c0de8cc0c6837d32dc845527215605e989f54a88a47156e99e786ccb5dcfbd8d3f9ed3ca4cb13ecd8af38f97ae7cd96bd11cfe112e0dc545b55604065d123bed0a0db306e6c85502156369a5341cb3721bdb0a9ec3ddd14f20609e6ba621413e882456bbd95e9ed1c19f9c99662a467a6f6ba2fb6a903765da097a554f204e7c8d72abcfc4f640a4cceb3860bda0f63c02f5b1a9d2bd0ce482e61ba3e5e89b14ced7205cf3198ca505b69305a14ad44372da83c4d534265365d1e0f82ee899ce7902a75e4475dad))
(br 195
(pk 9 30 0x2090ebdf5f2f61b9adfbb9ca1cff2588e42de95eeb4976f214bb9aeccb37d07597f973c0f4f1661e046dee7c6cfad39ecb352ecb84d05392f5bae8a297440ff586138196393d0c3c5fe247c7abd6aa9a7893da74fc39fe342f860bf3c236b3825ef113aed7ada1353a779cfd8fe9ad4d0dc0f82da4fb98d70d24e5f673c04f2ba2409c9de6639e00ff838f10f415fe23af4e7acd1b3993d0d744660083bcfbf87ae9ef5e6871393c8aba24379e93e2239ceb8d67d798f402c7125cbc1ef663bcacd3cc71474f864317b1c26535d9985e7a89f6725d78100a84d60b135c83b7a9ef5dfe79e01073d4229afcf2784d04eeec65e8d81dcfe934e231a57bc876136bbec8724e79cad0b779f8bed1b467988fc902ba2d647ecc472679eb8b76bf9ed45949e5e78e429f451c5e460b9cb5d178ed53880de3ea0bf1e198c5dd24fabd652d70902726f3cf5d7bcbcef1df6e6622d7a9366340e5a1a6a3a64e9234589cfa8ab70db175ea1d70a09576e528db2e47fcd17e22bf3a12e198f66bb1fd19a0a2109a1a09c9bd66bd778f10e62ec77b33d9d42aed1621136dd0de6e881cf1d74f55)
(pk 9 28 0x20574525b5d20f97447d5d14f16a379e6716879b5acdbd201438d726dcdaf60716ebdba22f497981d6c74a78bc2f670d3909f6fb455a752407a79eb2fbb3694a1d97499903ee8906df88ba31f7d86ebb52e671cdf9d33e53156090f33e21794c323c3973781ccc19df97afa813c4f15eed439ed24db8c8f8dcbf2f006d9e2875d82cf62f0c9e899cf140eb881ff13c07caa9efb9d6a6b2e0728e0f53ada5ff4a67cc8161b33acd747c80151b6327ae8f95f9ca1b5d6c8173c5b3ce0b1b9e47d269d0e7c7f0d925e131cf8696ee89c9aeaab32382ff8e195473173cb59e21f31a997ffe9e4099d97064965d113ea68be30983e67205aeff09eaae4723b13cbc03bb347297db541939e238a74eb5cc2df4ebf009542ed712c4753ac365dde50d0a73c06bb0d60fb2eff6d59afc1ee639fae2a22a32bc060661f987df30b9313c09cc88b7ec53a7c4fa4096c967fc31cbc6e8847d710cbc9e1f0ccb69e9f39e40b79e6820e5b0961f553a46fff07f4e3c253a4b47c0ed7204ce23b4eb42a92c3c55b37323c7)))))
(br 92
(br 134
(pk 9 35 0xb33caeb5d5ea134c5a91457e757e7a4ed16f50360d1c3d9c67dabb7b1ad770eb3bd2f648bb5d115a65b6d8d704b322aee3d75cce3d03cf5c6fb5d91f66fa45afd5e1ec5f7a665d5f2f404f56b098af03df7687df5820bd028568533a3cdedad595f2457af41b2df91ad770c8fb1f0f50f875b509a64537b56578fbc3af8ccd5260b6a396f5cbebd1770f4cbefeb0eda57a861968435a5fb63ecf6926fafc7f1efcae9f5ae06c0f8b6712feaa41135a48eb36db43f52d36afc5c0d8568b22f6aff0efb345a042a4d21f3a59228eff2578d0bc6abf16a7a9534c34bda113a4dab1f94bc95e45e92e97a815fa096ba71c8707a033395f8d665b86559d03768355ef5099cd9d178792549171e35a296d77188682b0db68c6d457d11fb60f290ccbbb6c3492ddac34327d87e1e74757ad2183d6e083b16dbe3f881921c1fcce9d615ae8c32fdb10fa84daee921fc9e63c9947e2cde07d897514e9409a657b1f9c1fc42235b87490b)
(br 154
(pk 9 27 0x1983bff12d4d1188ff50a92ca61e01f49f705261dffa23923caf52426b78f2ee2a00cce62ad536714ca0a4b5c26b733550cc17c7a87d5670c45fabc9ebfe152589c021db9c8da23459caf3943299cc45973fdc6239e7662277fe43012dc0e1c4603bd2105e469b07df6725574b1cff01bd3d06a1c7c86bd06a1f89c51f42bc8f5fe073798ae888ee798c579531c288ef1790af48047af4c1bad907805a3a18bb8cde62e79e63e1319fce0ab45ce86670980d1f7a6935529a870473c9c86cb8ecbbed007ffa68e30613c3820ac1eff4679d98960c06198749a3e73db6ecb311d1f7a8f57622f889d1623035200fd526622722885242c928223fb6300989f6133923afcbf8597ae67af92187cff548e6d2e3c859e9ea8123e011ebd48fc405a9bb0aa4720445ce460b07d36bb7ac38868778a0913982c3c4ec962ecad9db)
(br 104
(pk 0 0 0x0)
(br 84
(pk 7 28 0x233d57dae0b22f6e037d29d33386e9fc6054fe5507c81298328ce437339e2262aeb997e93c5144b4ec02862ac10fe795785f2695ef2d5a64b2da81b12d671f156482a8c37338041f29b5d05248ebf0189d7685)
(br 64
(pk 6 24 0x3ce378b5cb7b6535d6d18af574473e71954608c5656085460eccb3e7490553ddc3741377019ce36d4be92238650c63f219db6d5ea497fd4f173c1634f3b5810087668e85)
(br 214
(pk 6 22 0xe4e7f381c78960191ca639e8af2f3c45478c1f156ec28f0ffcb6be1e81e8ce04bee97492a8090caa012fc282cd6699bcb5b51f)
(pk 9 32 0x31ff89c4a67a22308e076cf125ae807667dc327af385959a38b3c5145fd1a9d73f93fdcfc622edab35b0181b4584d3bbd23bebe639235bc859e7615e07604e7bbe1b8e608d009a38bd1ea35b03f437298bfba20648edacd16b779e01bfd8806aa2ab5e31556d7c5788f60cc7ce07f915f243d5d33ace0853ad719b9c02b67a4bfdb2db115609fe1e222adba48ab771a765b15e5b3064ec335ebfc3729a3d6ec4306d6f3c239105760c0fb35d1c6baf3b0f5032fef516272aae89cf49c668f77d760f45aaec32213770b3c56d3225af4f3b5d45dd2b35df41276097d2555d6bad96c8ebd08ccd74d6820f749e9cfc68a3ece59723798b96e8a35909bb9a5c021f9e88ed920adffa2293b68e792713b5b245d6d1e382c55235b5dbd5da261c6745c04bb7551ffe4477a7fb3a67dff7b4e058e3de73ca63dc65a130dd0e357623921ce46ba0c85606c06712bca68b2d39e938c37438d34772632aadd24ce7268e15aeec19b6ef96ebb014105f4b97a2682c4b5980504816d58e2af9490368b5fc7c55067ff406b656d2460c47875d5ee337b56b321c94b3476d2d47d8eb070a09dc396fa8e7dd119a15ab2051f12c57f8b6a4aec4e5f5ec3)))))))
(br 94
(pk 6 25 0xc6229cee8b68bbfbbd61f19cdce3f6d455a7f247aedb8b23432578766307db3d58d3be210edf71ea44b911afcc8a865bd26d925f2044e4f)
(br 87
(br 119
(pk 4 7 0x1165573e66dc3a4c8b522af908e1ee9977)
(br 116
(pk 8 26 0x1744060f9ed755e6b6b8a8064e2f0f7fae83e16bae6f2e8bcb4b74d60c0cb4e25d08d47b2a018acfbdac0f131ad3e159d03fc48f9ae920fbed1e7b12ee89ad671627b90f6ceae8becd673ae2f78902b4a096c6ceb5c4d3122db4f064df0c4f19c5e73ff35bec546bd710266865bf14939870bbb5ae98aaed1e0f7f90f6857c819a13910215daf66ba19f7b5a7accc525f496040f2afbcba30ece88fc45e23353598fa47b1591737a786d4fc66f8f9e30c691e278fbd3fc50a5ab15ae43a04f115258544ba108ba32fad9e76852a47de98ab141e7d6d6ba2d3c682792fcb7836ccd2c355)
(br 121
(br 84
(pk 7 20 0x8c3a6271aa3ee9098838c2f006af03be8cf64e9ed0ad835d97f1663625fd9dbcf9bebde995c20b95a8bc8c8339988f4cc8b13b5c671eaa5d1f20aab403da8f359f7f9086e098e2edd761e9e9239e19)
(br 64
(pk 5 13 0x1f668e9cd3c5a482b5524f4b9e13a5e0806192ddeca89d1f)
(pk 9 31 0x1ac995adab068268e15e9cc6d66712ce20355eaa06a743b34f7692b306a4b7caa3e1516f4fd2bf3534a034103254b2fd1431d323e4e39f744d2a2c8ee99d3e4c6870f2ee1cfde0f9e72eda071c9967787463f8c630e117a231b13d0b546199cdecc66a0f9a7b3b6115996cf9bf5781ac1a1cb21995096fe9683e6b22e60414b7923f1612d77066bb95fe99170d676e35cd7ba36e73270a25edca3b5ac5de4548f3d2ee637121e1acd8aa8e4af03b4ed1c1543c5da521ee883496699ac34f1b8bd34316e9cb65bc6422b1473934c2b388b41f6d7fa25db13acc7a5b435dcd1e09b423053d143b5d1e1e7a643c6626321b96d07c2651de998f4e2add137cc66a2ab59898d0e6b0fb715ed393917b30ab8fc81a60decb62b0c469e8b75534b16014669e098da3cfe3a4887a1e6b696f3c5e5a2269a823b1acf451e5ac51aae881cc48f47769e1a82b2bc41c6e29e792a23e1ebb904af34c3b1ef7d88ba78b2cc1f767237c8fa78bdfa243f94789cbba3495309e545daac583203631ac87b6ff02592d9389f041df0322db7a7168436c765b9213a76e47ed8cc0efb86e62604e22a877cda4268e920cdd17d)))
(pk 8 34 0x1e4f36657808b597c968ba7db80d177d902ba40e6f20cc419492295057dfaed3e3e6d1a1d8bbd3162e8d9c3550bf056032bfef58347d177453d0e27b7db0aa2f427929a1ce76a6d4638fe9d287494edbb74f2f8d4eb152690f9d1d31e1a7936ba44bb337edc8323c1c6f99a49cc5ef61e6e88f4f0acc8a4b42b3a5afb432bc5e8f2a88db4ab0ec3f94d423d7da1b58557c343c461eeff1ae97de524e419ff13c8b22f6a2af93ad664b13e3e50e74a6fb06435481895078bc4b35b151e1d31b6687408da2056dbd380f4f33b16a268a9026762afe2749390dc4466355bba56d0c232a7147da70bb9c64d0d3cd38e89c50f6cf68f17ee8881e913c9c4f5243ed4553df92e89020343e76cdfe1f39ed7))))
(br 110
(pk 0 0 0x0)
(br 157
(br 72
(br 134
(pk 7 21 0x78de9a964af22bcafc4e6327fb7332ded93d6ec5dee9affe07bfd0219db264d6f37d4990d4866b753ad289db5019ac8a935b2bb5b7929da7af38e73acd626c5caf13bc5e469e2c6f3c7)
(br 154
(pk 8 31 0xf56a13477d83fd4855ddb5ae5b2a993eb9ce22de374b9e2c76efb3d5b43cfa211a93087e9398d14c78f97ada2b66579664b6d42d5ab5b78a0ad933a1a3e71599f532e712d021fdf1526b91c4cc783de799c8fbd5f80423b998f6673836159a58f80da9f23d18ed8e7dbbd4f58625accc77b0e4111d42f25dd60425c7caf74ba4d96da52e7bb3d56e8f99d5fde8e7f92661ca44731eccfa932fd5e4519c96e72f447d7f3)
(pk 9 32 0x2e9cfe2398ee72efa288e5dff2aa4f908549cb641f30e793cf9ada7643c583614f3bd2bc1ae45b80fc5feda902ceafdea5f9bec7087c41a471574bf96d6acf3ce47dd2ece9028663f8abc8721c977a43afdb565db444fa23b9d8e0320d6d7a87660d36f90aaa9f5ce35a29a393b2bdae43bd63a1fcc0d6cde2226fb5c816b5fadbfd3c9574bb9d7a8fb1ce790f0e2efe22d599dce8fb14b6ad51e43ff81b65dd2e59939ff4e9cfb48fa04a66b33ad2b9c557ebd21392f619f45ef99cf3589653205b578afd1ed28848a870317eaafb154fe7d431ff0fe6af3cf5cf4b6b719e47a8e4a9676d3a6cbad912de68f8d11c4eba6c3673a3c0eb67361b5d3f2bf27645551a8ab7a2aabcb773e84a7479b5bef036ba3d55695ea3c08bba76033a5d6884e5166ee8726796adce537da84d7934fedabd6595f762bcfb318d552ee7d5d902bf009c8b6d93b4313a9)))
(pk 7 20 0x4e6309d5665a71a932d77b6d5cece93263c3f918fe4b6ccd39cf79c28a9e647148bf9ce48307bfcd1ce78d517f27f912f61805265bea63bc8d45e579cdaee8e3329b4e82274c969ae8a34d390ef5bb2912d0a1afa3194c6db4660f178a896c779954fa5b6c23914e7a186b3ad2bd47df1c5))
(br 118
(pk 7 25 0x1e5e5bcbc8dc15fd8c1d97c3c5fc517ee977006df7d2148e452c89ce642b6b9d86cfa0329625e9367ac6d7cb2273998a1ecc5f860df5ff38e5d17b69ad8cde82bf8cce79d3c91989775d179f5367951c071e46c8cbe4b16f6aec666bd709d26311a865bc728e77897e26d233d6d80c1f410adda198e1c5f258be8a22adaeebdd1)
(pk 9 35 0x4295ef2934174bae8a3ee7788d659f923cc41e33da3ea9741471f28d9dfea450c53b7945c1e541572cb989cee8af8574abbe24ed3107a1bd95e272848d1fbd1348b2373e742b8c6da13dacd8da531a35edb2e8b9c8a27d724caf3dae88cd1f6b89ad2b3b8e31956bbd7c4628f6b91bc58e08d0e6369962acce6ba4b164e27d11cf162acea3f66297456944d0fed72bc4e25bc40c7a95794174bae8bc51f01b9ee98797ac2de80f0d90c4b78bc8ecf523aece717ee89c4f53339c55acf5c6453795e271192c5d151dcf6617bc93ebe4703c2d5ade6f42a8b2f934718647c8ff9135e286c367b6ba0b1e388cf6bbe5788ef2f112c1f46d1e46cbce6728617eb9ae49e2f52f896736bdb872e88d6ba67d01a1a2fd58ea4694af11cde23f23139ba259ddf2edee1cc74ed1603eee093f7a6eea1636d4994b2d77)))))))))))
(br 139
(br 137
(br 111
(br 110
(pk 8 20 0x2a850fd3f739dea38689d9ec84d22d6210ba828e3f557b16e7e5a9686e751a58c796caa5ab213bb789088ae82e4c70ca577c351f3ded42d5acda550fa251d8b2f185b6f6a6b6249f5f0e589acdabe14bb8aaaad6b194d04d6cb0dc7a46ba6fbc069fd385f8f7b2d9c8695d8e29c336b3ee794b70fefe3e8d764cf312975e886e88f931c67d8e8f95c1fdd9551093663e981ceb552edaafe4187f5dfc6d394a4caf0ccbb3c47b9432a9f8b733e6c44d2f77e1a7e9868d3861c72bee7d7de03635522ed1c5bbda1c987d1211fb592686b4a86907ca7044153c61ba7da513eaaf6415a46c491f6b21b987)
(br 166
(pk 8 22 0x11b76d65bed0402bd62763348b57e5fdc8cabeaa2ac16d36a4e3f25f00b2edad2a4afcb2cad665f9d8e536132a2088b97ced3f9bbaefd318969cfd8e4daaad22244712ae5eade7c115f01f236e820145fba1d31a7ce6d2dd7597ea9333904884ce58d542211c4aec97117ea0fe6cabc89d896b1556462489830f655b52ddf514e72fa2c8963b12eb48d17607d7d3f6e7795d8e5dc526e0afce4b4c4d2c4c38be52ea3776285adb97c1b8e6d56842952ee2163cdbcc38f55f5d438f51f00a419376decdab4964dacb49a3ef596afd8e5f63a7)
(pk 9 25 0x1ea344e5fc2915b52c8baecaaa1c5dd25b57c8655fb26d062fb6b2b990d4c374f9cb189568e4bf8936b487aaf884cb9a71ad0dc4aea07c3eb9a1c3f9ed755452cf3d4690a752d0b96e878229b6e31d46e0cfb7392b9eb757eaa014176b1d45a42d336b1e245abaf273d38b4bf39a1d55a79c17c6b127b9f129d50cbb869b2d6ea4427d5b6ce75de6ca65fdcc3894e7868f90da6bde9365ad21cf457bb39fd45abe55a8486a57a550d6221d8b2e710361a69d4d7e528b147557a85aa78c4ddb87c734d9d5a4db75890dcb076c6d5501a19a4e62ab3bd9b4557b349d481764e6d3cf88b1ab38e27d9668afb147a1b99d0576c6c4afe5a5be9c86d3add5cc78707cc4adb49e78896a095da7ba31abb5841a0db9ea2f8d2b9de4199c935a75119b317182ad7d5dd97dc029f46d25cea82c79621596be50d8d46c9fc526efe935c2c692ef2821f24cf6da9f63b1b9936bbfb16a7d2504e6f513168bfb6d8ab2d16e33da0881226da68f6a3b91ecc77343b4aa95)))
(br 115
(pk 9 25 0x86188590f6a73cfc4a538fd8a3cd65f199cbf457bdae8294e341b8c0ad056339433fbd1a686c6e2143f58e38ba7ea1b5b906f614e35ce7b63aaa360cd0da741add9d2faf79a699d287531f3b156e5f3f2ab3a31464ec667b30da6ef7b5d1b2eec78726408a0506699cf32439cfc36bde53ae9f933ae7d0cf4aecb151b2d41a7471cf2f7c15bf74021b9c97c017b34f436418f6bab692e0b46d899b2d0dfd38cd4360b01a4b804b4bb7bd0e7b07c83c61371bbac60f906aa0d346ce9c5052574376310a1d265a5535b7d05b72296635dca59134e7b86752a21d896fa7590a1bfbd198ae8fb9d355b454cea9d94c4db0ac60faecb5544083712621badd941f0096bce389b1a0d2b0c876d0b2d9b67cc542bb0ad0ef41a8d841b183eb785796fa4d1f06ac8566b91c38b30c873d3c85dec2eed5535b5d6c375e99cb4bb9972a29c382d7c005e5bfb51f652cd6358acbe1ec35be3d2fa3e1594be9892fc3989f78aad43056e8e87792dce94fa70f)
(br 116
(br 134
(pk 8 25 0xe7112fd4e4f312e4d85f3f335fb7c9ba757096f126f639f51b6b8be747b74196c678ba1c9e231311e2402572a1fc78da8775ac3f2f8676c6e2dcfd648f1195692d83e69730df5b0dcce7e9f625ae693987882db8d1c49a50d6d240ba0d70a3ce60fc62bc019e8338647f77ebb3ec1b6b8838b790ce1c0f1b219b3b107d936b98a75f318ad888290666da3de9fc0d9656e9f3997cf64fdb49cb)
(pk 9 24 0x2a5f8872a674fc13f2153066f72694f496383201b773c45caec7ddce587e2609a6f69b564008881b7dd5d70b5f4a2b84d36222ddbe83414cc6b95cadd08a423f0fae7b9276be17cfcb50a87202bad2cfcbed7108e7181b6988f97eae852f8b53f6381b10a1cb292eba9e18ac4a2cd27eca4468fb87336584c34ab1d1f16a3965b5c668313f4a156981b2fbb2de2042bfec7a20c6bc9f9052061d76ec9cf628c1027ed77965462a85390fc196221b617cfbed9645753bc8953daafb26d883245491584dc59894e8fa14067e5f0d6d6b9cf73b1dd937a49a541c30335f0dd8a11286e6da7b98c43f318d624c491791bc453c42872253e8c4fa38521eed0c2b2f8790e4290e9b725dcfae75f0c9f86660df625458be4299908470a9d87f0c0ca18d6590df7a788d658e428ac852fb2d6e3943d290a7e1a23c72c87e734fb627b2c6e2dd74cc69b673c600b6a1b1d94fac64f0f7b))
(br 112
(pk 8 27 0x54cbb9e418e72737842552613c296439b18702a42e50ecb05964376b16dc9ae7c395b1cdf952f93ede8716c11fd3c9319d9b547cd97d8bce1fce66f36a5467669a159729c8b0af4f274065765c7251e1df72297bd9da4ca8a3b121cc8bf8687272ffc909645f859646e6d5b4c44e06d7e51d972c94e0b0dd6ce78f72dd40a97e42014ad1e62e5ab47db54f2c82d972fdb8bf89d7347d3f8f472550caf65ca743ae10d29e47e1c62a74190e4363ef7334cae826be7d28e6ce45b6b4a306ba57a7ca39507ce7af7c2964266d4a3aea6c57954f4399ce70b410cf18677e2f93936d2198dd1ef65b8f6173fa1fc269b0f)
(br 109
(pk 0 0 0x0)
(br 154
(pk 3 5 0x1fa7155be3a1da5)
(br 113
(pk 8 23 0x17f7f6b954676672048a3c6ce43e9c636e8518c34917f62c55bb54fae41f19d4fda4918ed0b2dd9d3eb4eae0af276d62da83e9f5d82e6f9cf7516e4586d7f2fd8aa822dab4fe8a0c5531b18f18dd14bb58c63a912290ae1339ac3761b34c02a3d75097c4855695d2d43f96e21db573cde3d6b8bfb95ac4a36d43085d4469396058988cb71595d0d3c373124fb605b6ba715cdab73796ed642bb552a1519c5fa362b61c3b5d117ad8a0f82e2d542b6cbbec57ed1545b3a9fd393e1627b8977db5a710b5827890f)
(pk 8 30 0xc4870afa673693ee9d83c5aa61fb4c8b590b3e9e945a1339998c65615271c41fc5618671fda31ca0ab893b46df410a4fef1383c27d6a13b95a527cd131391ae18d240a1812a7d552dd9e4307e50ab74ca6330580f3a0999d5565199a504370798b4ff78068fa18570e7e45c559321b07ec53f9ad3e828f1383d0c05089a4d347aec376d45c66628fb5a9e8b29a2821084cb30cddceae771bf368db6ee2c49cc130f24d65ae34dd0596e44a1d765ad762332986ed3e5c1de3f9fb4eaf3ab29603276e976ac60547de99bb90c56d28fa1e277396459cbdf831bfdfbe88b24367300a3e8b3b0d5718b9d6ebfa9a750d4f9e114d6402418721b5a3e15886caef4dcf))))))))
(br 112
(br 145
(br 146
(pk 8 29 0x14dd5970dc1f13bc8576e8733a081653434120ed02dd7fc0741624e6591082d7ef24513bd614bfb49e9a09979588376b04fec3f5b89d167e15b4b3bba36c53799c4d5f5f904841726d8886df631f201f99b6f4d2ffba06e26ff0acb2626b33b2df6ba7fc179c5c7526dacbe855715cbfffe32fea21df6ec57f99da1406416d6245a0cc5731eb86629f69700f05f52c84557cb28db)
(pk 9 26 0x53ab707e8f02efe9b37e1c8647fc377a96a4cb33f9445abe479e989fb3ecdee617cfc4cffb62897d6caba89c5a1dfde3197ce655944021baebed0618ea260b2cf993610b5516b72bb6b77dea6255812ed2c86398f5d7194e0b1ef5e99da6cb045865b2f87ff1398f782c29ad870a227f643e3798b53fc287a517fa172dd42b5d315783d41c63c44e263c2fb8aa2e0709ed487365fd7ce6ea0584cf78857a36bfe515bbef5ea2d365f5d3595e1bc3843dae3159659621f1ad8f4bebd629e10abed75b75415e99c5b3f39d36543f418fc09562fc789cc6e667b7016ea274d84f121139b4989ba37c5643510dcb76b9f3c9f6c643829f02e835fc2dd8a7e5802cb273fd3b1642ed94efde5b91ffe0b838f2b65887cca1d95037bab6cb05d7f4fde82257d441622b0e7fb3975160dc4d0e82677fa1dbfd3ebfcd87e62b62d9fdfcd15d0ffd40b1308c3995bcda9e6d5d45a1d7f7f989389bba543df35f7b))
(br 124
(br 146
(pk 7 24 0x1b48a5386592910a4c2b28a2c51269a5741319afecb96fb41bdf87d15f2734944bf62162987bec86aa156de0b2c1182012aba8869345948195fe9803ed3bcb293659d40e7f21a1d177a606cafca3bf69a40e1d9d5e981a7ca2baf50fe1583c422a597db2ce57eca8bbd)
(br 94
(pk 5 17 0x11f8fc3915965b80b6a7cbe439383fc317c568b056b24980d5c26caba0f)
(pk 9 28 0x26d964382449fe042b4ac72037e0a597e5a89a23efd890d4cdbe984d5f3291f4cb9ca4ddefc1faaa3cddc0dbee4d2f8e7e228f666d6595e0f039bbbc5f7a109e99554797dfefb91456f4c4c93f6bd37f96b1136ab3fab8cb6bfb065d5d56dcbe6b7f876fb36cfeb2789e8297da9fc2b5514bafcf89fb72f884af47c4e9173f876860617e9e8b65a080d1f052d32450fe6bb70ed665f7aa766517e2d4028f064cf397395e9df550dd3fdb95cc4a659871b5f7be7606dff6e5f4dba5cd2031f97f42530fe7decdce6d2fa29961c9d9644b10938b786662d2bc6bb447f16e515f421372d1f1699819531540c579fcff2b95609ae5ef82550118957ec7387f3f7faccb751de28233dbb8aab3b41fc7c6e2d0b66d567c2d721f81b58341ba6bbef4c02b02fb01a93d38b1e8450454d37473c2276523f7e572fd0e9f4fe8faa93b0847ebbe533c2da27652beb88b90b2b5c9d81b0189c9a78a9033bf8bc58ae55594f1b7fc0e45317d9c9a6cb28b471de3f4784dbfbec665780642cb1541b2863e6db3276d715e8b26f5750ff694a227bf34c0dc3658c08a3165fcb532eb9a53c35dfd966900bfd1613289831f458bd315e4dc315b922a85f66d0c93b0183d1fbd)))
(br 110
(br 162
(pk 9 26 0xbf134722b2088b920e4cb5b51f4f83fddf2762762649a7f8b14bc20fd1672159aefccee187e44a0b56034ad327a65135cfe159489ce7c485359084214bb700e25add4eb9cb06064ed2b932947c8578473e201909af3e313951750fcbf3d30b5696fedd4b874c44f131b647293ca58a5e9d052c4f1723e119309b568b3c28a5a77cde211579a562978bbc93b3cc56be0af789a4e4f76f3655896d283c7a2bdac1fc9c9b5f318722ef114ba7daf0c35db944c50aa7574bee665d3f0e268b43cbff22b94b642defdc8fee7052c57b562915c28d6ba516bbef019c9f7c2e51b61575ce4ed7c4ec855c8522e8f87f3f154dac197ef1ca3aa8e5109b161e18bad17cb4565839f019fea7c845f42bddb3c8ab07d1b113bd97348698f418aaeb5edc25db2b63d2fce5699779e012d751a4f705b53e0fc62d5b3122e1415ab9bd2b1af6e838c736b15c3c41cfe2759)
(br 118
(pk 6 21 0x1d59dc35ea14f6bf23edadfca6c481cbe1b8cdae752efc1860f219e8a3ed726e948fa917d0abf4ff2604f4a7b36a7507cf78587a18134e14a6bdfbc333aa88deb203)
(br 154
(pk 8 28 0x106f1dabe8b49a158fd03bfd4fecbb2da5ac09969a1e30dccf866876f0fc85623337c13c4637e9f39a17c84ddfd7c557e694fe9f3d10f6e695f89de53f8cc2fed6283fe21b1151b91f4337a7f0f32cab05b284db507964598b9b446fc5f9f438562fd3188b36e8f116b87607c3077d75978c53ac4c181f328d1bf86306074f9bcb2302bdecb7de6343872ffe98638c3c73165818515e2a8b4fb2cb26f6ba146f7a18a6ce6662bffc33cb6b964cb3026577866cabe2a45c28421eb9bd0aaf5bed81e39efed9a55f4ac1f6b8a8e786bfda97ea5f3b17f2961cdffe8977c2d7bcb63f9f7c28737e62a743b7472fa3c1f8b23fe4bf6f17f0c9c45c34ec3e8884d1c0d97f172f93b860f4289cde2b7ad3)
(br 167
(pk 4 8 0x1ae1bed2d5d6244b0591f4fbfc544b5db7)
(br 158
(pk 9 29 0x8fdfc5d366f57ac18476abd2c9b50a89cc7fe514dc5d74e1dafa58f5e27f47c08c0abd47965b5011a7d2e4ec10fd8f804d1d7a47e1db515e27e98d2d5eddc45cb2678a89e7da58182be1c849daf4d1c0e595b9bbaf780d6c8923f05896cbe604bf98c5a433e70213696591362d3f8af0af438afb78db4fe9080c2112974d37709a0b915f0a22eaf79eae3d32bc9f872fcc0a824ecddc06a695e2e2b80857c3b78ae604d1eef8b60db6a2afb93f60df3b0678cbfd1c0fffb9c4d47d0abd286da536583778d2725f4139945fe0127d6bcf3fa5331bbc87688a226074dc789b784bf9b24ec69ed2fe22d3eb02b1f8977cf0e53f2fc9c3d2a5fffdf3b34a26c2813785472764fcd98dd1ec1abc1360eafbf5835ea1c57f89cd1e51631c91f8f6a5fa6ffc770c3c2d2803e995e77944bfa9aefa2c26c136a606193b5ef1c9e13478501a3e59525b89a0fed32fc84215791f77cbf77a093b1a3c381d16162fdbc16ae6f107c0e330767a2bd8b364be3c21eabccedbe5836ee0edb54d8b533b5838f2c18370c21bde302f4c9d9f7bd2c98caf870fe0614697438f95c53536043d10b0caf37b993)
(br 178
(br 195
(pk 7 20 0x1e21db144d894f8ccb78d9bebe20c9c6fc150e5c37a2d46f8cfc9cefe5a43b7845a420d138cb7bf1cc2dbf22d62b9a56ecafba88c5aea39fef137c66d73794a7c3b3986f04a753e5f7928dd)
(br 84
(pk 4 10 0xb460d5e1586072c265937846fc1bc15d)
(br 206
(pk 7 16 0xc53eda63d75fc8529583412203618db15a9adaa2d69e23163d728e735fbc8b4cc2256db415716431b717410574d1811516c2fcecdab18af8b857e781babd17345056db54580afe274ac3a6f2a9641a9a676bd378ac26ebb6ada68b47)
(pk 9 31 0x36abf4582c34a7e217844d03f4bd6ee0b6978604b889bb9e132a8ed77cee1ac0a7fdd2194762ec8f0eb52d1103f695e1426cc32890cabe76bdec4b97ede3c210dfcc0a10825c0d8bf4fc3788cce6302bfcc47aa1b636bae82c097bbeaf08774d5f0a2bc0c306628b09a7f5d28e34915b8c6ef9a644fde2bc31852dd2e9b6d3e89a45aafde11e151df3b2bc83865715e0e5fdef0196e2c37df9103f860757947224ab3118e32c181dec5c575901f57adcbf0e109bd77dff60cfca6f16b89d955ee975df33b0369b15865fcc8b6d2e4d0876afbcb22be1c5fabc5fb6697945cc6d2e598b01b44976146ee6306d560bb0245802a3969bdab03f4831143a7c420b4330228e0f8b73e532fabd4364f912d95e66227fc5ac4bff5cd6627de0b07004130ed5ea1b291127a11bde4faaca6a69896dfc561461a1cc444bfc282b0b22e7f0c4c357db286e9a289982b523718bfcd6b712c0e1b8770405dfc959070d3e2bef78c49c0b4fef262035ef34d94b651335ee8fbc30a58a2a3a0b47))))
(pk 7 23 0x116d16abca20186b6a6b2e532d16bfedce72a5ead9ea0a0ed446919b694c450562983bf91ffeb125b8dc2dffb10dcde225a1d82db579821ea7fba435b4165de5a5a3db5fe86e515d7302e3328eb9056b9aeb86ebca3ce6bd9f21a1ca60f9de702574feff0ed4eaf5ae82d643ac81f29b5cb67a51cb)))))))
(br 103
(br 118
(pk 6 15 0x15998044d7faa11cf1a0806aa019e8262f89a7b95651de4a68bb1da7b02b1e9997c028c1afd66e786056014cc9621a7fc6672f84df75d417dfb5219ef89)
(br 106
(pk 7 20 0x2cc7f6eaa1baefba9a2ca5316eba09de1582ef5c64fa0bec4b0dca6a757a7b9a6e9ea1e3d03f122d512f4738dac752a8ebeafbc4257395f17f5a675d534a6448f45a863dc65517dca0b10678cb76a63417b)
(br 102
(pk 8 23 0x1f3b695f7b3277ce3d35e90bdd94cf1ee7e0e66d558919d089aec89d325eeeaf0e4fb2bd32d29fbe767dfc804dad68b15e4d55085ee6d4ede9c28a10aba135aa94326332be15e9a2c0601bdd77c9db568bc3075a1676af0183ca1cac36bddcd6d2bcaf7bee993f459eed5943f7869bdd3b356193c803a19b26a28af7dea1bf0cec8451c0cb06277ced54d62d50c28666b822d57bb22b1430a9345d7fb5)
(pk 9 30 0xfbc847b2f804af15819036ba4c5f09c359fabd26a10caf7692672b65a50adf61da2d3e69add340cba969aa2f834d3bc69b1bb55d95babcff81550c084d072d44229af97f93751d67c205d5ce33656947e5a1355e2bde135f470b53ed534bb2015d5891811089daf91fb6e141357caf1a60844de8e65070197f9385751fc57ad8ac6231da93a2c086c0ba8f4b475556d429448fd5dbf01fba8aacec846760edad0b4a79d8f0f4bb56931830cc56268bddcfc0e060f451fa23f755fd605421fb6abed291516bb660d27ee60f039b457c289d899d916f6b318c87e8af5fee987e2173a28af8b6f8df932fe0adbff3b15e15e7e8a22d12e553488aea45df8f766f59f7bc31ee9321b1ec57af4f724d42221b9e107d7f68f76d89052cea5b9713b198d24eca1bf7ab6aea2a8ac277b47a5f79dc5c93056aa0cf90af2a8ac1581af4eaa12d6dbde19d05b58dceb321cb))))
(br 208
(pk 7 24 0x16c26f737816af4efb2c023fdc610a6dd426f2b71f155fd6d15e156c58d6642d722f0ebada5faaa7f570af57a110ffeb563f379a6a134b8f5b416e97d508421578531b4b212bd8d0e2bb1b3bd554bf8dc677aa47c04757023022afa60b064873d6d09ae96fed3fad1431f6d0842c21d289d7af28b9e891f1d91f877b16742ff3dafc7bd3f8b51ec987bedf3)
(br 175
(pk 7 21 0x5fc6b6da821ef982d0a07c9ded6e512d2075de4aebf34accda5fd96f29b5f82c9fe0ad1c83e77965aed2e39d2d1f24cae7bc03ed386bd3d219c95da2418f0b5d7e9fcf447a68abd6cbdf37535c4cf7)
(br 180
(pk 8 27 0xb714247b1906072b818e7a53bdeab3139027e066e6d33e8acc0e8f15cf790259bbc867abdecec10abf92cd64d2df85a93e01bf81d057e6770eeaba5fcbfadab8769f34bca2ca4af5f964de2d49f8721fa84dc37520df7bca56032bcf8155d9b26b139e14feb3064b393089a159285027e1d143fa61be4ed5d7ef22d44e51349bdea39878d5422aa90ddb4f99c6601413bc1cb4afdd7181f1d8fee24d63a8391e372898a2d74553159a64dae333ca36e285d57d96fbc0b6990e7340816bf59865262049de49d)
(pk 9 33 0x3bc4ec4b2ff47a73b5c2c54c8051d105c1df6e8157c45baf3039a66c75c4b19bcb6b6817a87f1e94c261bb6ac63167babcc745709bca2eca36b719ebe33fa3b140e593db12831063f18ed34b12531e89d1d1410ff1a1cf633d290ed605d74ce395fd7cd134c811d13488b8926dac69d2945cc35b18f43739872f851da866d263734d89b77af97fda3a2b6ea2add157fd2e97d32b60b9bc831cb986ef63a9ccbe0298c5f28b1adaccdecb2ab5514b77a59dfc86af2ca2d7e3a9066cd66942c737e7b870c616bf0c8d6d1c0c82d7ceaecc2bde7c408a2cec744c56e5f5b2fe4e97f21b0cf5bd2d4b19ddc28277b5d7402bd46d9b45cbd866d55438aaae3bee98c17439eefe4d8398c0f7096d3789312bfae86e9933d8abe6b3f35a9a6277cc016fc876f14b866bf23f48150e1b9eefe5fc40a6647e9d1415d7fad734a3caa0f9440b6b1acebb5cdbe03f6b5557215ec4eb379f9))))))))
(br 102
(br 162
(br 165
(pk 9 29 0xa9f81c34e68407f2272781a7f971dea22e854fe4f6876bbe522ddc856fe754ad4e0aedd2986c8362e741aa132e4ef273237f7ca00de51606cfdf7dbb332ef70ac864d86d084417b628fe43fda430fe0e1f82e52eff11a62a514ad0da51df664534b0729cda4e52f3e6339cb4a99628fe1c33b06acdcc733fa133b3f89c77b3d6cc5071569e239943ac8c755914348c4e5263a9caf18d09c84e84ba56d5493bc1e57915366986a1a840e52fe207e744f8b114a8fcf1f2ca4d1f4ab089561a8f39aedb5a52c98a1d0a2d0e5dd8ed2c729e2e8fee8ec361cd0e547ce6f3265083f8186c943050651f6acbb9bbbef69586ce61da56bbe0ff168321328b4da670658975fc0ae9956393cfad2cbbb56652eed2b567d06d9d45a1c3b292cc29e53662dfd6d663e82b2a15ba68b43847e2876d4ede41b8e5222aee5feefb11f7e5789bef2925a0e6b9366b72a7177fc48a228fe7b856f22d53a14538d439f926c731caad85650aac3b316ccbbaef88aaf1570e50c5908ab35e4cff54eb653e60d3c59c0eb247)
(br 160
(pk 7 23 0x21789c89a15b9c544ddfde2f599c423c6dd6b989bb73c4fd970099569e24d62aec429e5bc29370e1cb995657a644df278eb8a7238a778afe1e3c565be6d165cdae3bf1447c6479128255168c9e1d949021fa9ece6d4e9ee28f7e29e1c1737ccef5b5c4d0aee84759a881fd9)
(br 180
(pk 8 30 0x3deb640876ca9207b36d3bdf716ecc888a177acda9e6f8454ed74385647a33c8788a4d03b0f5b94e461fca43f8ff104cce0f692ccd2a259e322c81ec9962389a6f875bde263a9f997e7b364814fe34fd8a7925fc88441c2385c075126d9c511db92fcb703dcfc594b13a1473b3439a41362c84b62691cb30fdbe0ee7590bdea124c99c94f364da9b3139a4df0fc1c2b6b83c4d05dd933dd)
(pk 9 23 0x2ac7e24d4762d9883268a456578c40baffe38d0a1fe500f7e6909ae5e2a71a4845fd9b2eea59f6411b68210db9cdfeb18a711e4df1204ce0db373884b32a3493dbe4931b49a2b7fe84263b373721be2257b23c6df2e11c6fcd8781acba7dd08fe7e2073391b1d4e9e77f09afe807a7467bb012feef96673e732e7fb66852bcff718aaffef004e75dfcb9cb2a16dc65d7788d06855e3fe806d8cbd9bc4bb91afec7fb8812bca577c26e5fb235d9d8698fee4229cced44b97ea3ad9497f269fef88bb90db19e234f10dc7177853efeca7b132e670a772671a696dc6bf9db0888e8cb7c69920939e6f10187b9c0d53a78cfd91ceccf14098cf173205329b59e7450fd853c4cee779dfac83f88f282a4353a3e9f7e69134b33775fd0966810c5023453bc50d641ff188c56d834a745328bbf88691cb327909e2409189acb906ba6f86afd6c1b02a0767ce0abef6672d289a6f86b5c81853fda32e2381f681b1342b0ed164081a9fe28779f9))))
(br 172
(br 146
(pk 8 27 0x7dca8fd040ccd243b0cdc97502ff3fefcc7ca0b3cdbba2e8b1f72a8b6547d2b5d91cca8b65fc8bb97d97b31498d3492e419bef3058548ef38900cfe826e48977d9788fb1a5f12cf2b3bf79de2af3a7392bcfb634d9640e471f4bb8580b2bd963816b071609be2b35836a8ef15bb2850659d08e164495ec7520162bfbd17ce14d984d8e0b035a45bc441b3a557b0cc485a4762b981ca2b71397f82a364198a2792ee724bde8c5a748996595fff807748bec806c5e5cf)
(pk 9 29 0x62156d6cefe73c1e2713426f8afc676cc8ad3bc74a78a850a2ae73f860363855bfa73c3bd0c7b28c470c655cecefccf33ec665a2b2788eb37dec72fd12e7996e5c294b2af58677e73db40d80ca4bdc6fb857f6512eea23944bf993c3107a6c26c49cd76da73fede7e2153111de27bd5e2ce2ce7ff917e42ce0a54c6dbe65f430ab9e79f3bc4c615a788cf7bc8c69f16133eef1d39e5e28113d4469f657b1b2cbe731ef13db5411ef65b6e9c7608e13f1b1788d5db125f399cf2d2f74e0116918997a47a582ba7860446aeecf6a1cfecb5664f7563e539ce76245d70590c737679c4eb311cbf910a33f869545dfe4315ff4136eecb8a38e62b5dfe8cd7038cdfeb9c558e427656623b2e2123453fe098ae79ae9d333671282ec81c475a3c5688eb3294b450d63cb92138890673a45e5876d513cd3ec997ce2fdcc4e852cb9c7ea467742106c4b88b12017fa62f89734bde8c4e3fbc8509fe27ea25d960365817c715e44e4094bb2f4d42af1896888a99d91cbd31ba22c22abf1295f0847ee75fbef1969f8c5a879d13e897791550bd3b32cce622e75e89c7f02252c54238de4af1a28e520db32cfcb9c541b7a2bfb24511f1c2385a4b9))
(br 167
(pk 8 25 0x1181feed36b656fd8f13f46ba5ddfcb7ecb7ec886f6977971bf05e58e5ea6d050ca2bab727f131a2ed6bc85c2300eed694575d963a9d5baf504562f56ebaec886ec0af30e197c76b1d0a9e5eb98bd3f11dacfb435ba1de718c718a9c69cc9e86b231a0d3a516b9ae539448f4b7fabd00d5ecb8045909fd87623bb790ad0fe60d5ebccab0087fa710b1ff87c0bcde42cbb11cc4e6bf5ebc5e6f71ae0278ed2c82c55e6538a76b5f)
(br 177
(pk 9 27 0xb734b2eff289f63b5a461a4d8ff468db150f6b24dae52ef94df87bad7234e543768278939e36b1273db50d4dbfd95ca7815b9311c86a8ea70c40bb923b32295e6749439eed73f2cdcc53abf5baec83249b7ba1cdba765ecce7bd626b5c2b765ac41039535a0ac54ad1eff311eee42c28d99188f6b8c31729768cbfb6b6ae4a6bdecd0e1589a0b3bbaf8cc14e5fb4dcb2e1ace834aa7add766dfb3387f24a215f7f0d39ed75ba30668c06bf45035c8ac15c38320acdafcbf73dee6d1ca4a1daf194d26dac8da76d92e23119115e9e6d43e9c1908ccf190f0c8429d5dd81407b446ff5c9cf5b99cf7637a199cf08c56a7135896d21f6a34bdbae411d8bb9286be3fe4a89b57317d26cc877b97686070ac8d058e626ee16c7e60f76b204928de78b4fc8b620d150c88c1b07f2061c5a42a0a37265dcd8de7662ef326f9cf27f9)
(br 187
(br 178
(pk 8 26 0x112ca15f3654a57d16d283f5df67693daa09360ffe20e154db58bff8b982c2a41468f399158ea729b426573c01fcf35a0912594f431369fe2daa4c1929229cf508d16ee7b6e318c8b4829d3d96fe828f34b6aa17ace7b199cb58829d7c8d04d6334596a7b181db5ff29d1a5181c8a4082d7ab7ec8d25a335e9fd41165adfe472dcbd470e23921fcfc1c4fe2ca3363a148a0b151140e1f9348e78db80f422143bfdce7fb7a03fd8af4d9cf861cf0731ec9b4b5a4688b5a4451869222383e40b15cebd317f968ccabc66d2fb12863347bfd0fb575)
(pk 8 28 0x31802b43b03bb273c46eacb099a598c11d55eda860cf048f4b05904ceda661d84c0fe68f36a1347bfd20c172cb2c46c6d2ccce78cbc6c484dcc2d9228ce7766731c1330fddbd6a75d95fc419cda5976d5e6870fd12b8444c129d1a67104cf19e6e7b10fd368269d45698dacf31d9b57f5e96596da84d8acb868c5b4cd0e67349683fd8f3d2c8edc82632bc03e6225a53adc3b09b687f61d19ac1fc8e4383af51ffe34b46d3af823b6a11f4be6015d908f1e2739b680e3abb2f5b2c421a0759ff0fafff322902fb10bb2447e6d5a42ab45f7fe9c00dba1cd8bec51340e1379846dce669207c452960245153a96bfca77d88ef35e84c3519e304016b3cc4597c7243329d6255b6a1303bfcbe514f))
(pk 9 25 0x136750993c8f0ec260765bcb9ff2c914551b47d983607ee165155f82d0e5384d964f5a8d6672275df0d6d279cf00856867bdb80ea722089ee8605d140226dbf88da9eeb48af111394da36bf8a80fd9014057fe875a7269b691536224726c758f23edcd2e7ba9a7fc3297690f20eb57e690ac4d6d4b21a53e9c6b523e6333ca84a76d6d46673c4779b98f3b739a3d0dbe007fdf61da362a6919b2f1866eca296ca3f02b46474fe1191c54e7f913776da9a40da9d7994d99e6a7468f373e1b69d911dc8d38ca7576dba71c90c354d1396d9b19642b5fbca782923dd8688e1fc45913466a1229123f03943a73eb2bc59623869691a9c1cb29b54e9f665fce6a6f8bb26f968563a20d468732b9e07dee459cf27f9631cff35ddb93d577f5b8fc45c8a7e70084c4f6f9de37c842b5d8ccb478a787f670c779521c3dfff6c9ce2a559a20f9a5eef30ab72875d9a69a294603fdbab1))))))
(br 97
(br 162
(pk 9 35 0x39db97c0e8b50915e49fb3150360d1b4e64b0783e3dc12d6bbd316d4745d996ebf53843f7842b610ad411f45c63e4fa896d18713ff235c3c9a9e2627bc7190db40d95eea11f25b3a1a8b598853c0cb30c8364c7343134571c3a80cafc77886bdc1a46c6753d91cbf59c284dd5295d4385dbf31db22ded3c4ed76a832932ddd1cc751fc485a1036148e52478ac390d0e2792cce23a8568e65be4f2b3460bf0c35f7a2e0a465293638a88eb343a9c8f26b90687b1cdbaf9bc025783d058dae9e5396e14f747ece1bed8de2b0240a03036fbbef4c9cdf456c1922966538a8d499270a676398ef7da13ca76595ed7da031f47c516ea433ddd83754a447a7c385b96f66bf9cd3c0d80ccfb5f651237acde7b2943a1516455b1389fe2990790eeefcb30a38d2b426d2f935e46d7b8f6b6350e476236812e7b29c0345c7f14f0d058c7a2162e06d0cf3b413bdac68063a68f4ad74d86cfa42c7cb711d6d16d5f11c5490acbe396aecc7f27929c7ec631521a2af72188e8575f5)
(br 167
(pk 8 26 0xbd3eed00aed9747d8b0dbfde5eac74f845115ea11c1f1c2c34fa8b8b64c9fd531d4af5ee3de098dea23bc9e42d18476d5b876825ea346f654ce8f917c702e0ae9bb81bf522e9a7ab1fd9eb3f819625176b919ad8d42345ebdf918ad3d67e143df2e3de3e0dd72d7d9af3e7d1efaa820d46bd135f816bf235389611c7fc43796fe98968ded4f98e8fdb3c60804a72d0da7a7b6209869eeea7f4fa305a782bd3c03c74589af5135094e47c1b29428a71a7ac982f4e2793e457fe9c4b16fa86834bf6389a3de7789f4ea75097af6429505c32dc7bb187)
(br 172
(br 183
(pk 7 25 0x32ea6b12bb6d47de25ec33e8965a31d8b6b9632d6bc303deab86bfb4b8a5ded763de5cc5cb1c98132f8fd17cb435769a12d0dbc3f011ee3e9e65caf1f896f10d7b94977cea528fa15a5bed276a1a70d96b35e96b5f4e2f4029fe492157b5e94b6a471ee315a7b0b11f7b96b1804deda98bc9ec729e28f0dcf)
(pk 9 34 0x8e2afe7a461d90f697a0219e362a3e5a1ee189a09af24bdcb1f485c7f531f543d7aba90aa4bd31fd5a77b84626cb4283273c689e2184da5ef49c633208dfbd6c52fb54a4340ecb2d13f1c965993d86cde5a73fc8c58e16235e807678978e1173c358a0123ff8c4a8c445144f599ff4ee24112d13038cc8ce7b5c176ef118c6c0b97c44c7432f9cf06a31fb4fea2f976449652f231e1803ebc313b2ffef423ff6bb12727fb9e3dd7de252192cc729e271f8e7c5b500ad56b94967eab4c73ffa3858b5892398af547ca2f2f16f07be391c8c02c6753d5cf43789e29e35d473d48bca082cb7fd8dc2319187f0b3fc7e6f6ad86d7f7a05ba873ef4170c860d83f86af2162e52032a121bd82c4717624af2ada91469ebe4c7d2873e1939fe3dd6b5c8cf6016346c8e638f752fba7c752386a36275fc7c7ba186b0d92c01f1c423f5df7baf504fba317e849f7b0897d960122aecb5048db51f9d70dd987eff59805e9b18698d88c37fef634caf6ba094719ad963674c618630d8ce76a036ce88155f7a03686bd62b5c666f4ce38347f1f0d3b3694a4af2705a789e27de804debf2296896460c9a39482f4f05))
(br 177
(pk 9 26 0xeee4b3f50ac0a674fa1ce4623153baef77a27ed58e3173ca305635da49f46f13da71b16e628c8536de8c51b1bd8960d7a9cb6a68e6f50da0b1e363d85a4d0ca1bd390ea710f6aed70b2e8b42b6a73cf68245c969e6d4f6e6540fe2e9ef5490d6369cfa9f63919682fc8a7013468227a9ccec50dcb4e781cfce463e4a2c705495ddf90a04f5c7b4f4289ee6f416311a3173cb4a10d3939ea73880b902736299d0b7ad5872ff8c7de135ddea650ad54911c3b1a3f7e822574e866c4ba296b84b4c50725ff834234391273cce135d95653b121a7de90e08e55e27e349a3e3d92da705938c60a9cf31464171c3819da6981b6aa2c2a345781b4e69dccd586c710f4e277a8f89ada82d14275ea0989cf09aa728b182dee08c4d605da15da9a7f28b3111c28e0561b395d35fb1c6d4fe5c534fa0a321718e5cc47fe3d27e3ef65dc8fa7cc61ca7088f6bd29c3fb16347c627ec5398f6548bed5893580ddd9b55f4f01b14f0e628fa845526b4da9b505cb1aef84326f53113ded430c2fed2897ae45434f6c6f7b3)
(pk 8 32 0xbff3ffd532d2bbbb4b534e789cfa8da7c548c3ced3c9f63f41673d2487ea444f12f4bb735ce4e7a7c04076f3fc8e7fbd5aa23b5db505a1ceab4064b50c036fe2478e48a2813ff3d9fee46e6d4178c071bfd49e1be4a1b331b53dacd96f38c75ff39731ec86a5ca75df237dee4036e0cb5de2337f91453c5a3e21efdd475c62ed162b67b513542936a9488e3d85bd45ded7b807dd5ee67636d47bddb2d42fb235a5988fe43ddba9af519bfdae7b9e518d14e7abdcf6e7b1)))))
(br 92
(br 162
(pk 9 34 0x70b751ccf3e3e9f94bdb84ec29c4e703e5ca25a4dbafa98e85f2bf348cf3be345c8ea2df5c67addf3d577fc421d59ceb220b5decd2bf627af661d421cf8abd2601f2e87b4871f09af2431fb5cb5ce71f552038846396af26987435df4980316c2faa9147b02579b5ebd939d3b032c7135f78569379764abdc276b020f399144ebf0198d64bf0e85392bd0dacbb15e39317b5f35b198fe56ceada9347ca577c8e5fbd44c633dadb96283d1f1f92c992dcbe9947bee1fcb7595df508e56c8fea731f9ee11e1c9df5b1584d9328618da579c434ec74baf81b4adf78fe8f438550f8f665b39a3c5907beadc0e11e1dce69ce917079cd360311dac8118edce975f8b09a7b34526a69a5aeb64269df6d82276934531d0eaf368b37d11c7ebe7103f1c7c735980fc4212586f43e3bc451ecd04ddcd6993c45626b9c33ecc3f88ea17dfd5607c8d)
(br 167
(pk 9 34 0x2fb4d9d21e3bef2bd765ec2ed31ed8575627229c57e8b291f61c85ec84e6fff2ee150b7b0689b126b0698ef54d65c8abf379fe854598c7dd92f53b49949ff0e156b3d5772dc2dee5b2ddee873d5aca48aff638210ef4a4bb82c0b63c3b19cc6885cf5ff21f65ed6048727624d7ae3d4c47a69410982e8f9cc16b68b138620137e6d0e2733af8033eff7b11238857baecd60b4143f91b45a89aa137a194fabcafe6903afcd3639156caf6ac3b11d763dc9d690a212587aed09e39efe25d378325113afc8a69099ccc7626df1412dd0eb5fe5f14d4fed39a3e6fb1856c4a2cbe6b27cf7bf189ecd6d581d7e2ac7871393e8a826756be9ea1da7cde698a9a542bf22a2c4e579edf6a74f2d6c6136d1f8a64d5dc4fc3bc468bd9fb663a932964083be6f49b14542c863f3c48497a7019bd19c8bc58dd911c3edef5dbca86c1715f517a451f1386ac80c85aee26c02850c9671cf111cb2c4b1b4eecb68470b450f6fb5fdeae9eb6e4cf88048a27797650a1088f7615a1d89eab7112cbb2d5bc4471a5c9c25ddad934d6d681b7a9f299447443b625fe6b12c63e2bb6f2d96c8e8fbc836f4b574a6111d89a3)
(br 119
(pk 5 16 0xf61baec516b024acc0a68e428643b289c9493be456d0b01c0576752d)
(br 177
(pk 9 31 0x462f719ac89c94d8cbe6b0ac9b4579e37fd5ce8db50a9ac7abb0ecbe22075df7395e6050abfca66f876670dce4e65ddcec64b1adea85ecc3837638643236981dadc8a8d6ccbc281cbf8e932ed0ac485526394d8cd14f91a9a13da59bd5d935aed8e08ff50d8cbe9943a4c2b22bc96e4582f6632dfd4b3f287032be57803237a5bbcec63e34ecb3453d36274bc985634e65188de496b0234f223b32ee7d1f896853989d7e8b8f976da93077c7a312763390576cbe438d793d5a68f9cc8a160cd19021dbcaa5b0da65d91391fdabf29435da09cc16de0d2190b5a13f8d0ef58e01c3a15fe5a4327e1c44b52662521b6613859cf7b9663ecfb2eb767445ae7b89bb787433790e8a7962e1b032e76f9ce46a487a1b3d4197f9bf74c59bcc3856b50521c33eccbfeabb90ee645c435bb32763d22f896bb3a6f3dc668b0ad0e931a54af04234962f90fe481c708de4bbd9938b7077c409f4cf6d6cce6278727e2cf52a4392db52622c32beecf25b7b139cc551630293e2b08bdcf27b873fca2ce1579c73d5ac460c89ac729af77a81bda2335ade30d2f3e46578f63e877a0b50c8f6f30a17a7)
(pk 9 27 0x39c6d9a7cd2e79d9021d8f5ec02523dc29eb0caf0f634a8e7ad2ee2760106c5db56048a276d4afc706a19144e57b89b50c7b0ec87ce63ff1dec5054d39e43d7f510bea026d5a4286af502276d4bd0d413ee3eb031657818c77f8fcb245bd6cd7a7b1a158048a3db4b8373a52bb2bcb5190a06489cd0c963d3bd2bc0215a09c91948977e45a148d42525ebd95e259cc3b1eee403e48f87e34b4a27d6bf882619b16ba7cbe10a282b7abf39b78880410366c46963542193470081b22ed1a5c3402ba68545fc815bbeec224ef8ac573a599eea47df11172b0cbb82ef0fd5697a86033dabc2a4bd38227adbafe731391685b35fa91510af4da9ee738c87a72f4f17bb7c87422f5bed7439f1a7bdf263abdd4d3869ec5ac4944beff435fe3d39ee73887bb4ddd1f7b8840e590b08c7ab06077385a2ec71bec6854150c316c93cac62a567d9)))))
(br 87
(br 162
(br 110
(pk 9 32 0x9aa72eea75df052c0e75861a6ee784815a57de9580ce78f8e54b19ed6c2ee54436b67b37701d9bd31c48604cfaaf3901a9edd8d6638b7712b2bdfa22690281ca3a14a4e76e5b92d97e991f23eaf153939fde0aeddf8fa7101b14a7292bd8c4ebee38a56539ee189a070d8b0e2736d3937c060fa3d86c14b349d486bea70dce8d615dd8a73aadac916865f92ce20328e00e2c1f8c8b1abb0fb1f12ce53f9650dd7c48b1aefc5f47a7f65b14b574e6a722ded0a0f1342a4b14e25b48a7a749ffc4711770fe958a7274a3d9869642b22fc41fe14f15783f92bb305d8a6761df336477b583e073c2f1134bf6eed6a4bb72562acd3161835783c547a395adb8cdf260a7bbfe2b32d019663f807265942b9c9c5dc2a5b731383cc56ca6d8d9d7145f90b55f83fa9c2d5acf6852f80653b1a1bc7d35dbcc397e5bf881dce258e6bf3c4967d11341df7d3c69d1c48bf15f1f4a8b2bf4337a3ee70d1f4562a75389eee2701f3bc2b5397cf66d2d4b453ba89a8b5b4789c7f04fe28b430ff761c92fc8be2defd6aee1c5b13a0be27561b157907ae87f739c4b2da21c63c2730b17)
(pk 8 32 0x458a96611d0c288a061d8057c2b0c3dd9db06c7c4d348d681674b2275db0dbc9c403635ee752bd7e22eccb07170be549597c579c1fdcee2154561b37a2c4ef659b58f639df44ebea73e48f00edc571afcaf34c39eb668ca948d0e99f4b3935833770366961b3aa5626b4ace88b0c4e595fbc9c574cafda7a81afa07873a914d6527b9a48e47cb3875df019170640669e722f0caf231ee4750a4d68fbe243258f12bcf1a1226dc26e85ce592d00afc8b6ebab33883257a33c44b2cbee213900accb3875f0a5fc64c35f8e5821b33c221b12dd2e030d7aa4d2b824ef9390e2cb3ca5a7f21df472730780596827ba2c4d2383f8ecbf7508766fba2c4e45134478f83257964e2a15f896461aa54e1487f10a4c4b2bd8dee7b7911d77))
(br 195
(pk 0 0 0x0)
(br 172
(br 119
(pk 5 14 0xbb8446b9e5a92c6d706a301916f6018f8198512c464247ef517)
(br 94
(pk 5 21 0x9f5a3e04a5240ef77a6467547c7a727b215bbb680d0d1637dc59d0d)
(br 146
(pk 5 24 0x21bd11379bba2ecba3e8561b59afd60d74c0d977792d068af38e79f5495e9f12de271)
(br 109
(pk 5 16 0x16808ac5ac53d42fb4934769ca4d38648c7b0ae2c2d8b8f90a71f534f6675)
(pk 9 35 0x10201b2cd3d39bd60d8c7ae9c841a5ec0f9c7ada1a74ac2a8c32c4bd377b4a01e59151f378d1f5176c9f7102fa9ebce8b229bc2b2c89b1703608456af06a90688fa3bdce8332ae4d394aee00d7736a5618d35a712150cb28b8568f9ca7efcc36736bf881ed8b5c6b13eae782a15dea2da7399692c5eb9e196b2c8cfa06d6673c54af750eb6c9a5d7e7325bfc54b22be14578ff0c8bc611632bdde45825c436a6866cc33dc5b296e8e852cfa60ce2d0454a4867246c09e9def319cfde1a716579cbef0113f171f1cc1472c41effa7d896d009cd98ef59916d373884c40c39639634d0f3a47cc70ca4ea6ee46d3b9c47ce89491b4eaf3c5de035a6946592c6059d722b10c458cf7163ebbba14f1d290c566971ce59e20ff0f3a2d0327f637de023b0e2af31b4ca383d6e07008474e3133d70738aaf1e245a695822d3026cae05181bf0fe676bde7308e741df21b165805ce2a158548f981fbef427459a6cb05c779981cb7828cee6cc61e432a01bc73a0148bd987458cd3199ce240fd704bf134b12bb7de0365804f60f6bb990c864bba59bc4af293db12ddcf11673e25922ff787f2901bb3675e991f828e7ae851501ad306198af34da57a7789acea3eb06d76f4f)))))
(pk 8 24 0x42cebe977a1b216d92646fa90a7dba60f70fae6f2d7dbc9e33e42bddde6995e581522702cf75df2d065174987b7d1354316034285ddec1cd71a474314a1834561a9f10da0a57a745d26461dbed768bf10588e16b0ebf538130d42e9d057bdf782e71229192cf20d623123bc44b43c63dc7b8716057c690f9d22e19a6695f95e4512ca8f67d11378f7a7430d29c5a62433c5eefc2187058f6e2597910f4ea68aedc69d4f1734e4e3d8b4e2599fd7c638d0a9e0dc1b9ad7621239b1bffc67ba5d116bfda3e231a23692c93ce662718bec47b008f5e2bf791ec07ea9b2794e9f1f67d1a53d347bd3964fbc8769b5ee2157727c311b686835ee314f13bd))))
(br 115
(pk 7 22 0x7d13a4652756b8564f9ecde75299226a85b5973891fe7142428648d7d77d058ca7ccc368b958b0622cabd96a7d8e1cf096406f138c5c8bc98e713fb2e1406553ebe95a091b18d16665a7cab18d6942b3dc472d5d83549d6d8f367c31a6f33dc5aea0f5396659a373f9)
(pk 9 31 0x21c2a4594e86872928e0750adb30ac4b06f9873210f02b0e4f3ea64d316a57947299b6b83d42b57c2b12de6ef056da1d1977041a7312fc84fe22f83d165a8510bc4a711c9a4d9d5a4239ccd2f13589639d9a88be39a8c78eb8c59a9d1686492d873cddae052c1e283cf24ea1ba29021b35f1f769a41b6c078d93bf969e39808eb8a4fe0659a3508eb8c864e3461cd62de292c5ff221dd50de31e21dd4765b12dec4f348970446ce1f5d5e423e3248727ad82e8f7906bca1d328d947736743031626965af0a413ab1c8ee407d7f3bc4df3348e88559cf442aa2723bd7f3de2cbfbcd52c1f5b2c669411a5ddd17cd25799e1c63fbd0e8f2313517e4f2e63693b1d264528a2d0e6739b2fe2147da595c28281b5b2c65789d96227307cf644a1bd6825fdd4429a58e8a9b2515f4142b38bc7ccaf43bb09d8d0a33d071e2798143a2c43ae1de6d0feb89abbe1ad29cd74d2b65048c9ef1794fec62143a2c3c2a579ed77d0a82527523b1))))))))
(br 133
(br 155
(br 122
(br 98
(pk 6 24 0xd6de219fa12d316547b1faa6915e9a30aab8e215863a6230347c44832739615f2d2c0c8588ce26f4393074d488f4626a3ef2a7)
(br 80
(pk 8 24 0x3831bd9d1f99e4c93ed7aa2bda3917bb29c34ea80e4c2bab388f2706a75dd8138c38de168d1f1f44a5df0b7b95ce9fb543b0999e43f91ee4af58f78f2ad424164c3fca1eecb63fe3474cb4c03d29aa6a1def765695ea67a4f560adfb561671750de8d7f057967bada3f0a1c4026f5fb6a251f956a15b7dae9a3e394edd45dc1fc18f50d6fc7e7bb2ba914d6e0c541e3b2ed4e9f42c30e7e561b3dc06359c95ef1797de4ec4ef6a9900e1c462b286ef8af7df70295098ca0f0175650b2859b5287c5d1d0e9942be854d323065b56ad320b43d29b59357)
(br 71
(pk 8 26 0x5357ad077ad5b2c469bb4637da65fffc52171a75cd6f583d8ad9bef5a77ca5d8a9b6b9f4b65fd6b2e34dd8d3fe6f09a33590d15f12e625cfb47cfa853583ed935106d2fef04c07bfd6d8bd651535f6b50a6b29876f70833aa3221c1a0da4b5366b799f2fef2083bbec5d46a5fd19adeb720bfb49abbcc46370ad7060b3e94c269b017c4b8b5897169a5061aadfde5fc54d6559aa6b6c9a234bb91bcbf46533eb2bd4d6014a2d2fac43276efc51bf3e0b88d26869b3947c880b5a625c7a9f09a19a5d6d1f0f0d7fd1220d7f23ce9762776dcc28a0ce6525b26a7539237f889ae48a23c85945eee0daeb635c2bec462bcb)
(pk 8 32 0x20a39737fbd794fa5fbdc4a42cc87ee0d25fed60c5d596572a0f0a80b5a7d29d3770ccad1137cbf419f469fb47ba8f773623e878fe391d8517507dd8e4639673ff03e7c34ad7f9a845f2a655e6fa3d3e9315cd475253285926e21da31d4872d05894ae5dce4a23f9cc3b84b9267fddc288dfe22515b21d9cd0cff72d60bfb651edf398d4447f4dc915e350ed1f3dd24e6cb4f8e462350369fff5053a8d28d9d65bd6310f3e85a2a37e1abd0a1d9129f7b8fe219543b2caeb067d67666d8eabf4943bfd4287638b1675967d65230548a0b328f7acd7c1dfc9246752b9473dd0e6553b560bf9d8d657ec87e698a7e0d9d39ea484bad853977159fc577d4993ab8159d09e948547dbc99f5))))
(br 137
(pk 8 26 0x4aebd92a71638f489d68f8332b0e1c92c30fcea172e1b6098cd4e631b8170f0753f63eca1afd885ac6451b0ddae336d3929f52fe34c39494e332bb567ab113c14270794f1e21d883fc8c5ccd75fd1e33399a59724697d58daae8e9f0adb088785648c5cb2a1914d28f3995c7e347962f59b3d454230f7aa4aefb9d161bb5e1c2b32b9399be37e1a3d377a1146dea0f5fbc9a5056b196c5ab3aa7d246669518a889ad94155bf5c64db49f40147e5a1a1e73c79271de419b121e64a4161a9f5398e53b98e64fa7)
(br 112
(pk 9 32 0x3b06f88c3e966973bab1fa438433273c1765b9f1af5b44cc38ef08b4aefbd6733fadae4871b932c4439f89c377aeda2de2ae14e4623630eda5599c3b15ed97fd299ea149b9daa8b8b8270b5e9eb6ba30336dd2e7a3132a29a77bc57c7c0c9ceaea42be1cfeaef8f5d2ecb47d7bcd1ceb5ea14162b195d58e7c724b056d61f8e48171b6a99199be51757f89a43a7ed99f5c75dc0a1367f36beb02c75c662e7b69e76f10ac73e2c5c3cf7a7ac574a53c308935dcc390f6a19b105886ccecb6f36a0adfc6a73722737a7c7be427e1a2c0645e77d3f9270a1bbd6bde43ca436ee6f58102e3ef1214fb86aecb751a5ef4ce25956538562631188a9cdae8f54b29ca67f43b87434fb6a6c3c18f5c890d8ba9cf7a6fb6b2cce6b230782fd4003b86ef86e7fce21f3bac132f49b4a73af50e6b06469abd3e784eb34722e1b69170a15f4a533384d60ce793b158ce871b842872dabca262851ea7db7ec51c2b7df265473d8e3c09b9ecba7c890dbc3f1d5cf0b0832a2f39e8bf91cf5b632721a9cbd7929deac61ef7)
(br 167
(pk 8 26 0x14f7ab66d55a7f29a4ca5322ef8ab62f71f8569fd26266d0aa329a655e11be85c53f90b402a75b11339cc37871b6f56e6c01abe1447ea1517a7f7d9a435a52d16c85cc2bfd8fc7a269a97b0e0ba6473f27dfa9ea8c016d1a4b6dbcb1c52bd573c9797a8c9df53932fa53623c5cc1a6a399127d38f3aacb3e6a8692cd3858bd2b89d1a84375b4fb68968613ec87b88d8debc4f187764bf9b4e77f69d86deac7c4ab535e5051aaa5bb20b945fef5a7daf6c3b15c2c4e25e3)
(pk 9 29 0x5e4305c6682ac1b6af79cf1bc46d7b2735e8e65e54371274ea5fe1f8d0b85c939cc26da9686e23ff2905e529af51fde715d3de91f3d6b90c05963df690dab247bb90cd1977dc4f56b8ce64e73dd56198fe7d421a9c82e734fb2c0131b87190e4feab2fb21eaeb0c3f7bafe272bd486957a84f5527d6ad3271695050650a46ff1f7c75a806465244b9d7ab078e1aaf7c839e9f549b6f94497ce0ef8bc376ac7bb7bd6d7357e28f874da5399abb061586712939e2589c8af215bd3e88f1c690c87d9069e7f6319debdd887e6a697c4bfa1077e295765ad469275a542a6dfe33d582af71f8d5f4bdf58b674e1abd1f9ee4e5ed8334e92727bb9d702a902655fed2afed71f89d19a573ccbcab8f721c84155fb69cb98f743869894ad4fb1fc532316f0cdeb51c857799778ba90ef145a64eb2969434de8c4d1ee868b399f8872a730dc4f0512c69dcfc8a75f2db08ef4eaa7)))))
(br 159
(br 122
(br 115
(pk 7 17 0x865ddb21e65964239f09749248d02c3569ebff1ff33e5e785b05767549a1a9bf3aa568b9f51f43125e62ee238c396413f3d0a47fde9fe73c9758bfd9c4fdb0d0f20ae83d4e965e2ff46deb43116b)
(br 103
(pk 7 21 0xad3b6ac1e3d1f9ac1916bfcf2d62f07eab2c0215ef314b0b02eec57929253fc380c8714e495782d697e7d6b15e0b5df7f9a5cf3c6855c7d3137a971569f354aed60f018de16d738c28d645311affe42b583d5c2f499593f83c0492e79267e193222dfd0ce6826993eb43542416223bb37b5c030f7fb2ed8e78d2c537bcf396babc5ecb2d75)
(pk 9 29 0x3ce23b432bdd2bfdf81ecbbb00a49e57635c93ed0c1db92c8950e13296f4fdd24b4b5cbf4adce9f3e83cd36c5bbf7962413114dfcce6973c6b1ae77cba416b20db4adae69078d63b4381e75b14ce112e2bb58aefa4efeac57c7eb9cd2b49321bf0c4df7e07c7a360f9a7ca30a46292131e8047bc3b1790edb2e723ddd6947629c423437e9b0c465bcf47ad52c377e7d1788542a5c8ffb34ba86b7d50b56758bfb9ea44225430dd28b4197acea9374c8cae4543b552634aef7f4f8ebbb61b13b6f176ff565fdc4bfb585ac72c5a31bf9ae3c01b52877e6b39ee91aeeb38bf5a3abca858ad9c517358950c7fce257aab6754995df4c5479f44a932fec74a1acbb529f509c5268c3cf2367f05a2b2b9a56cb2a4196a96cc462c57ac77915a9b74926e467ba2d2ef0971770f19c3249a19fc9df50c311909bcbf0a4de2b4ec0da1b9cf3b5db2c06573910b58d64a2ff94b8721cfd1f0d21df664871a5d42635f95b29ff1aad60b6ac920b15cbbb6e79121ac7f0798b4b7f119afcb9ca1212181df9e6c18af26794585)))
(br 134
(pk 9 36 0x5e622d6ab563ff53fdff39977065eb73965aec70e6f9ea1aa4d56f34db18b6cd50bc1bf5349bed5c91aa1ad5bd6690fe8f94adf12cc8778eaa295e37bd7b206eac596de24b3d43f537e78acc9c49ff2d0bfc5044c45293d05b1ca719cd5b363bd013316bad3d4c543e28513db54b085fd2df64a76395e3d5e817c384b1ab4feb1caf1e94ebd9b18b1c2653df82d161e2bc57eab597f3d48d8ef4ef8f1ea1bdeb195efb765260c82c6b27293ece6bf07db6387e4b3ec4ea73d46f49e23fd8a6e1d2b085064430e0200ed59643fac265b085684dfd168e9b4a1ba84346907bd6731109f89322f876618dd8dba4ffd72566bad273fe3c2ad6311b55a2d8643cdb3a3ec9b32df64b22774a3678eb9663f8f169350a8bfb18acdfea70f1865383c7815fd685fb51ef43956578fc16e9bf189ab87bd57)
(pk 9 34 0x82f586e2f5d37dae5339a7cce7259b489a593a49c5bb50ae4a7e74b6b1e2bfc4b3bf3b2dab9e4ffa869ff7a396d42b6c9633a6bcfdb6f0df0e48aebd395d07f91694e5205653857b2bf14f8827665fe4ad1e6fee7ab8f4de15f7f07a0ad95e9c5668f139cf490ee1cb7ea795e9643b492909b6a85d5149b5257a9de92bae4f547cf96c268f658af724b462bd0ef2bd37acc53b5478f5041e25bd4269fbb31bc9cf3894ef55d9d9d5118955d24a42cb32cf54de9309a3c137cee2e73daa09f1a76b37a62772639a124fecaa3c75e1b21836134d2bad0ed7356a3a86e990eddcc643bfbeca55e17f86a6a17a6832521c302526fb0dbad7e213e8198cc517a0afe17b6ac536bb1bdcf09becbf9163cb30cfabfe70a3939770eb385148c4af873eafc2673e3ec70aa9c73fc9ae626f155ff88e7b603ec5665920c958fea1cf35cab9cdef1253163afdea3f8c69273fe1323dcf21ddbd3b239c9cb2d2b0d9d6bf9bd0a931dfab257929c2d967384a00ead6655c39aed12cc4c139fca4b32d0995f7f16a1eec87f253967e216d9a0d244cf65cf6591eb3bd3b3f64cacc5b977eae3fd0e5ff6a3beda4c951f09b1d967d3792dd433ab8efcb6b)))
(br 167
(br 111
(br 134
(pk 8 24 0x31fbef3d868430a9fc79d8762b91fe4fc4fe7fc19c1e28f61bdd23e9d07e3b131f6f47d27f236e6ce0d7fad47953a145ee0d8caec7230c91b7f8779447ed077e40bf06b72b284bb93655c1afc7e46538277aa3802f27b5b5f9063669730372af15d34e98f402bf2ee526ee8606cd50aab8fef95a465b8729c57bd2f50af62f03a67d17a3c45fd0df8362b5ecaa7c1a60dab3773dc0db4ace99ebf3543432015d327f0d9c1b547af4d751f0e067c8d58b8f78568e6ac306bca7c19438f8b4f3aabb96dc1aea1434f6a47b93f5)
(pk 9 35 0x621550822b5740269174ab1574385718c57731b9aa835a8d3775ec581b7ded17877ed6778bd58bb2ba0b8947a8712dfef5e33fa1da324c93415ded4fe25bd48c4c1a93590371a4d059d24c2ad36c7b4bf5a1d326eefabbd30a8650ef15536aee7e4d8c634441710ad95daf56daa6968fd455130a92b2cf9eb52438aec54e31439ac260b9644b38bfd6dea9f6394236187e3e80c8d2a0dd5863abc7da9318e1bb7c9e63e109362234ce693982e0109cf8e0df4bc46c71d8349d6c55bb31d48f4639f7cc397ac7590c4699d7e9363e50fc960d864d964c57aa77b0c71c7bc6514d93e370376c117adaece25dcd62594e5aff5fcafd24f91231d967cf38c857e8663bf9e469777a4fb596d565ea1577c7e25318dda0191fe57a2d57c36019db8ed57b1acb6b47d9f276dabf3d8950d7aa3855aeec79304c49a6d5d6b6a1493759b494e96b15ef45b0e43fa8bf5b0ca98ebf8bb95c34b2b5491f7912843957a5921c0d4ef7))
(br 103
(br 171
(pk 8 27 0x1a73474c9563def4d0d8ca68545bb29fd05ea7bed17f00e9caea143098348c574186e734da095669e9ad70676af43574eb5ee2bcab765e2d29edb4982c87bb0bc2c08195e21bd00a158d2b7a6934305bb21341daf606b577aaa215ecae82ba63a39f4fdaaaa8b06db06fdec74306ad4ca1d267b82f28bd5705a1ca6a72db6928850dbd1282fc82982c042b78aefad29c350a55a84aa7b61)
(pk 9 27 0x18bd94505f7669cc3c1df8c2d269ea58d34e99eff836154b29d7f0d74b6b4e010dd16a75ac996d6369c34eb15dafc4134381752cd75a4e308268d8c9434ed179855669d36e911b0b19eed8dbf6555d9d2f64687bd31932c3fe1d7c19e2ce9f9d1d177f82d843f2d3a20671c1a3f30df0230bc4cf059770ad5765321df2f554fbea36eb8f741615eafc4fe9d7a5389576873dcb7a45a25308fe35a99b614e97b03e5bd3e33a4d6fa3d85bcb997e2b89c539b5fc34f7184f723b6d3ad314c376a96f239debfc1f9dde9df50b8aa7889b19edc1af5e42b6bc6c3f3992c1b7d4ce7b12d5402b2b19eaa67de263bbc30de3602be8ec2135eb49c1877c61699c18a716a7064279da7cf641bbec37e30b99d1d7e6179650b1c1b097ece30f969c34db7a25316644b7fbd4fc158c25a8fe8ec7df241a968d98a4a2d8b0dcf65ded36dea2dd))
(pk 8 21 0x2c5316bd2ee1c1b31e26a5621ef72eff16b4ebd7fa9d1f83e553afc97abf1a763aa5a69e36614987b3dd85ae9f0ac2c35d231065043468fb4aa02d8435eb461787cd3b598e7c2ac682c22f69fba0d5bc1830d09c50ad5e0c710b69565f4c60bd69857631877d06cf8778dda536d0c7b0560bd3af4062149a7c45ae8b9ab16870f77bd23ad850c3ce305c7aeca4d75dbd842c230b58476a7c530cb230b8f0608e9d42462190b094b18b769eedaee8db4a6246d547d263d07c4ed69c4eb5ff063da3e015ff936db17e75954e8f8f836ac38f3aaf70f7c185bff1c6125)))
(br 171
(br 115
(br 137
(pk 7 22 0x21873d9dd693291bdd79c3723e097739d9c855229828cc75c367d65af4fdb4107cf0cebd386152867d5eb1da7d2904e741bcf6b9176734ae269e18cd8e7d1a4326d9cfa33a319b6a3da7d58e282a1d8e63999362f8f55119cfc62d17a3caa25294dae9b1cbb804ea63875d98f0c37b3)
(pk 9 22 0x36bfcaacd0cbb8665f7a2ccadd3a54cff72612e9ceaadbe442aebca3eff19dee38cee780d3f49aa932bb8b30bfce54ea30c37568aa3ddd9d1d844ce90d5b347bdaeef5e46e792ed36c2159c09334e8c3176acf7694f2aae96306d99a72a86c7825e90dd6a748d04e2356f555325261d716665bdf6bfccb73d9763873e0bd9d27b7239f8c07f36ef63ba543058d69a7131b5ee2d15d3a08571bfda562b1ccc19e9d77747b14a2c06da21bc64ed1763af4e75c330cd6866263bdd304e4d39cf7b08333417814c5ba4175e56116a4e2b33f3ee0a31be016d535972363a8566aa15237f8fc82f7392d5d6ba8586d80081a0bdcc22f5ef8d4293059291ed53ec15878d86c4eb2ecb47c9441acef4bb82ef0ed895485e25157b98cc7a77d2321cf70b30d85aa51e3310d90c85174c9f96d97ff265f420d173f00b2ef70850eeb4a2ac229c775))
(br 103
(br 145
(pk 6 19 0x2ddd86e958fdd9790ac269933975ee8233956033c8082b2bedb1421cb208d2097b097b8e9328619e42c821a70d83fe543452d32c2412520c61bada1abd0dd5c2b8960e3)
(br 180
(pk 8 19 0xaeae0b2feec5a9328db5176a751b4b09d9933a6cc57a1176cca1ece9c82b369fc45d5776769d2e478acd5ca5c5ab69ef94579288725198bd8e0b749ee1a74b5d0d7e536562c13ade38c6aacf4e0c95cb38243c3219ff0e41f6419abe38af76ca2bb08ae7f42b63a2c66062bd0bc88d0e4b6c539a58f0896fe5d9b1854bb5d5e3497833614496ce594d2d324d0cafd90aec39605e38a7f2391e8567bb2e128fe1c16bf79c6509950579eaf136af20dab614109f88f715f1d983fbba775)
(br 175
(pk 8 22 0x6343a655d42b365b6f66db4e1b99c57af75c265ebdc7671e08bdcbb15056fa4ea3d4fe8501802f774e315d9ca6130dc3d7f505b5964a3dfc9e4eae487861a5184c7a52e33bddd28255a1adb5d8415a2da7430d1a61de4ae1e896f475e38e7a5aea731c9b34a14eadaf7058bba71a2ae1c670129975c90e1a8c7ba9c43bfa150efbcce5594ce48d964a1282ce4b68c4c5fe9d5d919d584dbae83)
(pk 9 27 0x2b8eabfc3bef0ac2b873c70e44db3c2852115684c7b50f7c928fb57cb3d82c3fb4e1abb4341abdaa254c8054282ba96d12f2539eca60b1ee08f7cb14c68ea87940ac1df5ef654caeed96e0acb0d4100bcab8f732abb98ebe78d5439e5ecaf652bcc82d8a41a3610af32ce2ba0802ff68ee14354b4162a576c574190c5b34abfeca7639af8ca61b84c578223f3c6155752db57a715d9fc4210327e2b929ec7bd53470dc8cce8545d7633bd58d39d5ef75ae62b2ebad75b07f8a5aa59ec912ead4571a0d43cacb6e6c7cb7a26ecd32c67b29cd232f7af7166ce5763415d4c9a4af3a9be46d785264a7739d6bb0c0de6cea50d9919287255d9866f75087592abc22d23def45753942bd1ae910afb34dfe9d232cded9669d7a0d572bc6e06f7ace599f4b3bd3dca7761295c37ca0c7b2ed572886ea7b8afa7298af465ebdf6445bc4356ceb6a9bcbd53aa96ca78678ada0e9c86028ae4a15d544b972d9d41b7af70bd46c5575b43095d4bdbb0dda7215eeaf10a439fd5cd3bdd8fb25d8aa35ec82571294e3dd5ec7e60a2b85ed))))
(pk 8 22 0x20cd2af7a87b4e65353b4e2a89b18ea8dd22311c3a186b4f0431c6a33af06129a7e0d9c873dc6e390dd0ed384d043e652f4ea437bba54e1a8543b4f4e9047511e3c753437b63a6f5ec46576599d4d69d976ab835b3db0dba4ab762f2fd740d8b4388c045a86fc1837ec9678343235df0ddb51f01afd1657d53837215e4dee3dc2bbfb0ec6d578a2cea3fb6c51e1c136aa47f4d2d2a2ce5747ba929b1b83430d3f3152675a2961abb94bb5be934e8b5fbc4028f86ebb17ae9a194b0dd091f349cae84cae86a169d4e21d192ad)))
(pk 8 28 0x35c0ddcf6c26671b2f5bac8997a96828b7935e567d5ef17be56258d8b48b7946c65b2ea3f3d76c4b74bde74429309accf757a47e895436a96cb17b9c39d7a75647be38faba5b5dcce96d8f1ccee594e7af288d5d959d6347ca5ceee73256e761365afeb4bab67e15db4e6135a53e9617f7d570872c970c8175b0112b5a41c3c5057c7036efbedd39daa59754e95afe010de6457410dc02cb35c6c4635dd15d4e5115cbd46e49226f58f0a96af04f2f765393a91bcf7a8897875727b92d994e8f5871f925deeca130b0774064eceb8a7aeaad36a02699c85b94ae9329e18cb959d494dabd59d0084ce402aa5a563f63b2e66cc6b6f2eeb984a85e179698c9da72f4fd260b26d4eca43251679c8f5715135eec52bce4c2d7e9ff)))))
(br 145
(br 119
(br 122
(br 155
(pk 7 17 0x45659265cb8f32b9af7927562b9d6ea496f8a3e6523aff924d422f7168df92f3bf9ae2d516b19b27812bd5c49bfe2bb2d2225da0c5fc8a48d53ee48f1d87e1141ba86bfe2f0453aca3955c6a6fa7f2c0b0b7ed255c6bca30576fa9429eecb6534c92497316bdd14342ba93514b8db)
(br 159
(pk 7 26 0x2bca3c6d14ea4173b077c60c832b53bcced2b00a08a35aa96c51a405d2f20c9cc71d70162ecc0864b4271e3bcb75cbfa36d7f3c5a4175155fd76fa35d5cea44573ae28ced759ff11b46d37a8ff2d33b38eba48b2f75fcbfa32651e440cf9932d733aedacec968aa67d57c0b38bca2e2a8733b7de8528e2bd0f32f514bbc8569db)
(pk 9 36 0x169ced52cea014e5a5afe015b2f8cb2b1eea23deda08b4bca96fa92e75c52fe73e78887bafa49eca29f3a88a3f8c5458f144b4325dc6c0d516716c116b58b7cf99046d9ee6b2d064cfd204d441c5fcb4777bb23d164949ac1d89a71724295c882e4afa58a069105c832c9a4ae52733a9acbc01119f0bfcf33802f63c55c073ace6b4d179e51d9b25917b5a0a8f0b5d94d3e497169629010980773945ace248597f5717aee4c6b510ad1747c1fad75174e4f985ef3dd937cd166c885f02bfd5d34f804e426f6be24912908ab912bf99d32e937cd2012d3ac11a4b48fa91a62e5fc830382e6fbc4b20b4ac0495a2e6fb2dfe9ddda582e7e28fa8e6d33e97edeb9192576462a1dad94e651535c75cc98154b36b8a4c8acbf9831799d9470c0c29d1e1c5325ce9014e62fe0ef734ad06075c2fdfe3c880e22a74e88759817d1ae95ad5916d1c6c3ef91a5c02be3eabb14f2e4422b97dee6bad3482134859c5e68292f2b0851f3223ca38f77d2f9c8390699751d6752219ff)))
(br 157
(pk 8 21 0x26c0ea74df79657891f8b3a3939a4bb577b857991ef6c353f8c3ad7f0cd3a1a733e41cfcc6f371b0555c0cf9932353eb72b319e69b10b686aba2d3fae35ce6ff65a7c0eda9580a6982c0bf37930679978731aa7c5e0299c456cd31e82c4ee57a027f3eec0163a3e2722cc18edcc279b1cedb5525c3451ef5ec4149733af4d2017b9af140d75ca6f2729f5dc3bfdd1d2b05cdf1eee667038bd36b4d7f5)
(pk 9 28 0x172417ed61c077b8dee58a79fa8e5ac820beba664925653f9aeb475979124cc3a3647a4b91445ee264a75c5e29d3dde7ba9653613ff722fc0c1c50050603969083779bcf00a2c27890e5eb0dc03cb79e5af3d76dc62c9d6f41aff9c80ee6d7bf88db5d894c8fd8a779a4b53725f642b91cdeebd6b5715c0583a1dd57a6fd53ec9b59291096a891ef35f1ae5749782f5624e42bf9c79bcdf1ee6a515e97daa342213229a5953e9b17bd4ff9937a302e23e92de72018f797a89decca3dc880bcb2b087ee5226965b512b0d7302dd4b2dae3816df32b1e1c2f39be9b58b83d82e1a4395b5795e9f40ef128e26a1cdf2cc7c73418f61165a086b5db505f2c6dea0179435e2da964029287731e9bf8a328f74562aedaeda751a54778948bcdf05db500b9bd71204f29cafe4180cbbc50d3e804a5ae596d50ef55f1d5321ac4a4a0bd51f35089ecbe874600a6399005ec6b918fb6821c6b499828ebea8b81365b9bdc4cc3844df7b8bc73c4b54e20d52072f90e6aba6de3a86a1dea8cfc625ccbe2f416d07ef77fa850e0b1aa0b6a497fc6b4870117d19248d0e355946c992232f2ebabdb)))
(br 115
(br 159
(pk 8 25 0x46779e2ef37c0fa9c9134cfd77dcb634fbd0641625b8de1c9f478c7506db3eb16e229b4cba98836eb4c5fbbd48df2ad76017dbd6929b113934dacce4110f5c8dd686c0397dd63cc78e1282c44e2c77dae89936f71d72de6411de459a57bb54f12acb99e95e318898f78223defe6dc066deecf2df0c6dc8ae8c7cc44db31ebaf7a433dd6b8df1c88db96a3e9b798896b5daea361146be6bba8d72de1a4dc94a369b79bef5b2cba4a3c1cbad7fb006fc0107d75880172d765cb53e00af7e910c8822420bb02d7292faeaec63ce071df6e35fd72b287ef14e5db0bf7bc990e30507ceee4182e8441fdd89236223bf3ec1cfbb65bb5f961)
(br 155
(pk 8 29 0xfb058d5da48053ea96688c61cc644ef29186193675b5f061b96f6c61513ecbc62264deb98cc6df3931ba291c1a0cdf50d8bf1a19a6cb098a584f2b76b3f2182cd6524a115bed16eb847acb96b6a0ac668bec02bd33a494d436df1df8a9b24a8b1c5e22f714875b9f5c1774557ad5adc02b2d32c532e6d8e7bb4af5a86d7bd0578ba85fe614e0af32890579af6eb837475fbd6a1b6be5)
(br 179
(br 103
(pk 8 23 0x2e8326b655b6ab1c16eb69977fe04bafa23bd95e6bd6f237fa2099be0291b37e89723634df788d85be4980ac53bc82913d8bd97831846f80a4a0703703b7d32c6014831edd6f365959436075b2779067565114145e37c6fc3bef4145e22d67e32f066b41467ba87437e89bcea25798051faf8d5b0f896ceb2fa4b8c2e76f1656396e0b1bdc03bcc89d6789700a7ba9d5ef3e97717a45a74b38f7da7b233a7184608f70d9b19ee81f19dcb68028bc67b9742ccbaf9e77a5d462fc09109db82b1)
(br 203
(pk 6 25 0xde0e6ce0ca2e0cab00b2e9239dcac5fa1b18c9759512ef103cd883525c2d7009257c35ad4df1175b092b7b9bd1e30f487161695d461b6339280565)
(pk 9 28 0xb70675a2e031c190588fe389d71703adb08cbdb2f9bdee38361538f7060da3968c3178f3e890f6a0ffe880f9eec29f6d0dd6d8d74d5225ecde30af94fe4117bc585f7b10dee2e8b63d70eb0b4283e8b80d0cde17e946f7107f07765330e12a2fc447bdc68c20bc0f1fd217b137c0bec8c30a1e5161b2c4c68b3fa135d979ced70a57d20700a03b1911c8fe1798f0630b7c9f156f76580c26db6c9f5bda9f98e522fd71ee869f4294b68a5ce626f6d4aedb6a8b250dfe0cc292e92014fe8951eda1791462ad975d99e71ba830d10befc47976580437631576c6300b2d95b48eb974e896c1c6147aeaf98fc48287cfdd4318b804a463c1b0b1c630ef25599da582cb4f8366486e0718a0abe5d479785fe79c1ed0c5aa79ec27e698eb6b2c8df84b8f6cef12365923cdfba92be53405185346b0b5cf615b5524a426d2cf3e1805b5c838b0c1525c5e5978ba91e1b8bc0b628b33d0ecb9b518abd59ac941faf8bc2ecfda565bcb0b17bcd85d4ac365d91791944a60f9d5651b039e7a56eb54b009f440179faee9616511f3)))
(pk 9 31 0x2141785bc816f2a4065b46937590f831d6423ae2e43309287ba1b84b8c2e0d4e3de2ce0de4168b5b870d0c237d1b1d1b7ad9df61ca9d6ad9e3cc6e946dab3c0a225e0f8c38a5ddd0384c376d03fa97b3ecc28586338bd8c454e9cbdc31979a61300aedb783d70fdb43f7bb1bd6c56391db06e4a83176b67ec6e0deb2fa08452c4437659e5ee0a1b27bbb25f5d9f91bd626bad8b7090c856110b2db58c8d95268b80c4a8b29d0e1b322090542869db54938517c2c56bf62f9f9175a413d17721b293dd84610107f2de0cef4fe073dc5acec27074d0ebe0d2622d765fee0ff0e3f00304ced720c0ec51129c7c5fd53e86ea74f02ba4138b1d0e410b5d3e8053fa15aa072986f6c8036105dd8c21853b294382d267f58f0461130c2340e67099042ccf17b1d0e41c7c37266ef9458fbb08341aa41669807835b25357cfb1346707b45f7b11b69ed04966c9b23bd1748333cdf98958596985175d2dbd8bd3605c5b1c34445f014394c5ff3c5f6719ef4e9f32d99d1844f76391bcc34ce9b8293007195))))
(br 155
(br 118
(pk 2 1 0x1d9d7)
(br 137
(pk 8 34 0x8dbefb0b75ab757950651aef9569241a0a8623751f68973498442d841708da536dac475eac399f82d4bd6670a6bfb082eda6700936a1b3bcd25a446182b58542a436cb93cceda0b29432fe696593c1745bd60b2931b64a395badb29d6874939b7b5c0b8af917ec31e0730edb152434fa9f298d69f996b94add84dec74799db4c6e8ea370836593df644c5057ac62ce1d457b2176ba3dcebfae869d6f23173c60d30b9564af5a36d700aec7adacb2986e226b005469b313191ae9adce8fe5d8e43b89c84ace923f790d27174e686e5abbd1d4733641b14e6759f4b5f69f4c8eca653f82e7572ca82bd6c55dafed73ebed3ec2a7)
(pk 8 26 0x10e24eaca55c29989f68d32b72b18fdc57cb49b3a018d0d63c65d4b3bf5ab097e732dfddf4fb98479a9786c7a9947e946234a39b1ee4e358f7131df0c9443b64ce965379e013586a1c37d72d90a570846b6c16d59c5d48fcb5e99c6bda12bfcce72517b87bdb42b135e4871b675460d6d98c396e29a3daee58aff35afadab7daecd67b8ab05c907f853edab0593deb35a31af2c0a9fa4d32e2853de2e1fa1a4d42853dd77d5d87b213d4d0afb82c34fa876f1c9167254faf580505ca532da8f8c30ed7138946f8a82e8c7a7794d366bbf9d94782cfd8e7d4ad977fa366f32c9444f8a64e21bae2a35cd2fb11ecb7df75fcb77302c72fbb7aa625ffce3655d)))
(br 137
(pk 0 0 0x0)
(br 97
(pk 0 0 0x0)
(br 177
(pk 0 0 0x0)
(br 159
(br 113
(pk 8 28 0x65702ac199cc210d85c9d58cd7b64930c38a3c5859266b4605e74583c663870991984945f93926c2bd2f84b8dee09dee4f3a5cf0e3f50b2ce524936138cc8e77523438c29e52716ad9d8e97390d86fd42fbca4ced7a74c59a69949b3ba50937e30c16b94ff86e5f314ca84755374a9c3091df8e36df47debf98441172b0682935082ce7629253693599d8c3f7bbcc6768721ce2753dcfc3f9acbec22790ac396077d6f143093efefb099882ccebb0e609ac89ee2779af7a42521d8636549934ac2c692463093474dbb3bbfbd66fb148d96ce84df64274bbcb2117273be87b9562c3643eb528457c39f82b0e4a1fc5a3dae520b572d84d043f75659c9f50a7db898deed5496f)
(pk 9 29 0x3cfa4a58e579c96dcedc8c44bbb8f444269b04a9e136182586196a8f7572db5dd26b61233befc958e98cece60cad918e70e5b6122be8cb3a49d0caf6758ef32f81dcf4a4ac26a8526464f1eff7df8c1b56d2874d6486297dfb868fe9bcdf73ea8e1840e4d113c0a77b5c9ee98f24b9f6e051eb13947452ca5c44df2346efd052fa6cef7dc571293c35d251c4d29cc3aed284efad316f8c8cc282b10fcf7099187f0e43f36f10d26dadc06826b9299d0e4f3dde69b3596d1b4ae91dec4bea961afbe28c2778cef5d25e4d343868de7e1fb58af8df779e52c1bcb77b83efb799d4d38daee6c3f552d96929b391358a07099891beea607df7414251ca849daa71d709c9ee63161019737d2a5e1fa3f8d5617993d26534332de628ec4e6224f30a6d8bd21bf6ea963f96e361855e30b17d00de78e3eadcd27797c44b7e92dd8ab8ae3afa6fcc64dab91939bc439849efba4d473dd87ea195d36a1b399f95))
(pk 8 32 0xa60f47180596c55db6a6c1a61f32792b3f177e62173e930dab91dbbee1fcc657f20d2bfd83f8e4c2836e8b237913318e7048d76ff5b4ef06fdb2c37b63d9f6c20e31db98d77059c434196ec22531db1e83fc10dd262f34729aec8d3daa28f322514d84578050e1df67e053c68505b2e01695db14a28ddb91895f7708b7b608dbf498d1bcf09985de433af0d8236ffcb7308e36e563a4949c87ab3a4c2ce2dc2a0b1bdce9f313cc27def74982d42da46f33ccf7959f4b741d58ab6d49a082eed5fb21cb3af8f67b9f7f3bd))))))))
(br 137
(br 155
(br 181
(br 166
(pk 8 21 0xafb5278cc4193279f6e210d53524167120cab09d969926f4224abac00cfe857657a210f1e80144af42667064b58e92278d99b1de378a70f615e84c73666976a493edca77c85131f4728e3b53b2d32ecdf34dac7df269f35d98892bc1eda6b29ed927f9b0fccae6f4ece32a3290b6b8e441589f331ad849d7fa4c89b2ec65c37f1873a52ca15da9c89d664a0ac25721843dde1761f605a5139a794fbfbc6f32d98d53bef33afeb06b652b05a6cde3f62b9c4ed2c39678e112fe834dabcd2887d2d98889ef0213bb20f329f9bc343f41dc2c42759f9)
(pk 8 29 0x20dccdf13727a68aecab0a93d373e32b0f913da5c697fb1d69a1a43bd1c9be029243804165b8cb66ccdabbcbd3bf4f6c77f9e5995e446299eef642559c798f1d6e631cd8465b34d97f73694d313a78e6eb19aec21251a76e6946becfbc164fe732acef45ba7f64ce1a5c653662520be597058ab1afbda3a905877671c638ff4a9b6d5be4cafc5be4d34d82f4ec4751b91e15ca854944e5ef640d73053b2160142550db7f1a48e576c2d3a6dac61fa1cdfdcdd9415b41f9e11ccdaf6ff1461bb17fdba734e26c4273309ee6dd3ece86e5d2aa73ec62b5b5757622449ac37339e66d3e3f0f))
(br 187
(pk 9 25 0x1cd3d8e474e9d682ae15d20ca5c66ec9de6f8e28602f1c3a48dfec84cc6b6e4344ed4e2dde8cf4e390d1be660ba12d9cba82fb9a15b5d65d24eac254da1a873cf4f30b2f1b1569f389cfcf27a4c161586a4a1b4e7505d74df764a8dffb4794ed4611845f1d63416019b6546cb9b43c93420ae9f181f0e1b9eb1a78d0d253e7261b67dba8db4243b774da9cb4edb1b175d683f508144fca8a21b6944ea36717399c3525a739ca746659594bbb24e3c4b84692673bdbe22992a5ee331933a70f20c37044dd5ea6dceb765afe54cf339486ef5906e412e34c94ba8c6df21cc21e5241db003c70cc2466779e33a952e1854bb4e7d635eee0f439c91364eee676ec99fa526c378f2d91a6c1e2a9911271968df64194bd6d3b1861b843d74c4b8814e884eea52e67b3b87e9b55b30e5bf)
(pk 9 30 0x34e29d88f21e1153b1cc2677386e72b72974919d8a3187359a61ba49cd998f0534f7467ea187d729b55c4e2dd8a9d765057ac2659e297c7ab692795fd0665226f89d8cb48a699bd9d198fd18d363ba9ea1d61edf5995ec729d960b09e9cc2725f169be536d79f6ebf8cdde1b96e491b52e50b596ceb5fc666fa32b9d57e452a20d3ce60e8b7c171854bd692237232fd4e4957f358779f7ea571294b4a8c88df33db8371c7798a9c6257bd2fe9e3d5a709488c2023d5ab612ed2dcf8b53c3c3710d8968abd6ea30b4ebd4f9ac9e721b9d52466bfada970a52c3ce255055c27aaded9d437ce89c3ad198446a7428a71cea23155b3f1295c678722af44e69c3c9ebe339bee618dfd9d3bc196393c3f522fd885d7af50dd3e5eb3a48a57e01b715199afc8c5320f8f9b)))
(br 167
(br 115
(br 134
(pk 8 26 0xb6ce3cdfb3181066f7a365b28c5bf7b3a11b020ac2b78de7a3ebc8ac68171fd2f15111ebd88bad871f6e98f77e119ae1d326ee43864155a2b49e1b0696afe3e2156a3ef2da021f7911ad7675166f9bd74022f06574d1e8f81b306358eb354a39a397a15f4550e16018691856a423fb6d49b54027ddb058f797c1a7a2db34dafd7aba6876232e8f790c619bf37b4ab4277a4b3790f93ec66f21b0dfe73b0e6ee7b2fb688727453f25f6d3d8360bfcde9aa7e032163e93295dc2d48b8d0be859d6bb0d81b4597cc51e52bf5eae982e189b34a211a136742b5d8650fde8f9e9aee21b1ed0dd2ce9f594437263ac04744cbe59705816caf0932194597e7bbd290569f0ddd97dc027b295d4593aa7)
(pk 9 24 0x136521a0182c53c7c2b4283416d6136f88be8c21f169e836cc6b8714e9302daca8615a5594dd945ae8ab390e378885ddc114e1a1b8899dae2dfb4fe3d5b43b2e7f4836230af8b50eb3112f9ad970124ca7293ef0899cbcd6164de7461b528729d540f9eaf4ce8d186ca79b29675d95a4d9c4350ecbae5ddb46215ae8f1c1aefa2f06ad1d6a7129330e5fe2c161157b23ee5c1b8f1e1f81abb612eeb71225dde3a2ec97e9db5936b42059b5fba4fc6167825d954042b6d8e87860ded5ad1ea3ebd0d33b4a7974737a3f8f0e828575c16867d06a35d50e30460cb5475a850d740c595aaa3eb551eb0259067d32ea0a7f47c2b3a46c53a3b6429df53f94cab4294bd32dc717cb5ae8527fd3157edaa55c7c4cd4b153174b5f182cff6d8d76768851f8597e5efb71e88584b20b50b758948bde86f3fd3fd6f177d5b7d668fbb11cfec70eba00add74ce0b5f32e42b7d25c3a637caaccbebaeca2e8fda2ee530c5fc3539058d0ca72310d6e559d0580c957d47a3ec7b56c68a4d1c2b32d588f1fe182e29a6fb75f034a6cea2ffd4f889a397c8d7e5e3d1ab8f65e1c3fb1e1605f671c05e7d8c6f2ce097918dfdaba53f97b))
(br 111
(pk 8 23 0x9984a81f2df20aaa8572ba73dba66c65532f154c2f20f8bdeb6546155fa796a6c8cc207d557e6decdb936ad54e8bceeef5e942a6d227330b2b48425d16c979b6330a3f145a864f6330b10a929360a6859b1ea7f47d3fe595d24fb09e7185e54aab61c285690f4e8734953e988f687e947b28610b721d3c39558d945569f42f6923fa7c9abecbbcda621bae9a4174f8bc628dd31b09334b0fd308170fa7c5f3654ef11984abe42afa2de93c9540da186b69d2fa8dc788de4ef46c0255a4db5a72ae512b58d291ba12ddecfa541726e1c7b2547b4e62be59)
(pk 9 32 0x1a28519ec467b16b974f88e09c4436f21a54d58ab36522d5973160889cab710a54aa436ce8a7f23794c0656acb99d9dba6529c68b705ccbfe92f802c19b5b6546dd23d5da4bb2e555093ed243bf58166cb573213a5b2dc9e575dec4571610ae9c675842c3392e32088746d393ac6f282b1ce20b0d2aa36c446d38bb415b90a360fa4b84bd2673c219ded8ec52f82d6f361ea193f4e5425c606c652aaa4d8d3cb1da12ac995e45a16c3a1560c5a99c062d1a5bbd8f469bb3896e8584bfda3d957b23df96369ca9b42cb26de9313f0c406d75f8aa42c69b748574e69f1d1fdabb19d366fae87ebe7d07ded0e34ab8545686d5966f46216e5d73b24b1e2f51222c5217a44f8233f64a67d6512887d9378589fbd4caa97ecace9f4345fdb822aac5697d8d2379a5be113f0d1bd4cb6088ca69fcb8167a54a14ec5a89e3493f6ede872938f91be151a5e348df6b951ea6c22170ec5e8fb393eab04f9b468d805e96014de553be8a58d245e6099cfb7584ceac84f2abe0d8f6b10e7b2a6b5d2f9559536f222a7989647e1a8f27)))
(br 99
(pk 5 13 0x7d1655b2ad28eb5ef6f8b6df0fb691b6b009b31bba414744a57c6fac88d8db8838ff5)
(br 185
(pk 7 30 0x17a365541b156ec5eb1d100a22d59ad9d654c97c6b2a41441df8815052f312e14ec629620ee118b4c53def652cc5e8e5f3e8b3a9f63a36d777964b6c59b26c3e2cf48c51f9be0bdb9f58e8da499c547a9f397fa82757adf6c62fba18e282f1fea45279a44e73)
(br 115
(br 179
(br 111
(pk 9 20 0x214ab8c19179ad74a4cf90bd371f1ced6b64fae97557b4e48f2f39c852a9f5f1f47453ef27487d6d7536b4e717c38d2192948ce29e329c71a60de74982ac6d7ce8888b445243e010ec1fedc65b68e35b91cf91f72a30ab0a520771eba68e47afe391efaa685f044a1b8aa8c42af8fb1e45f9c548f8640f97d18d5c153682675d17a4c6c2b0c68aa86928206cce0347d976add986d1e154bc5aa2f9c03862ad2c38a6d91e20f2d0e829253111f815d5c2b69923e0a478dec5f32d9c020f98a4d97c79e7dd32e362af48e588aacb5a298ab3663042997a6cbe52cb2e19f22e55ac154fc285608051e9347e0a15b61559c5e33af8a60a1839f17da6116b153946c21a65a352460cc4021fc38fb86cd1c1a0d2f4fada1c021923662e057097d6dde82a6cf3b1f9a38050a87037aa6a83374c77a4d7ed6afbcd31fb2a3ebb8bb8ade8c6ba52e1b9546c835d9897d4368f491772f87a7)
(pk 8 22 0x319fa99c9ec375b14fb43a33e107d28daddc2595d2db7c30ad9f9656986c5ebe34c7e1f0d36f989cae97dab4cae165465fb59b71dae1c6fc431083a6c2a731d1bac53deb550a2f9698b1d70aee1ecbc3aca65ecfce36a7e461f8fe30b8905850d93386b1dcea4631b20a5f07c07d9d525e8d9d7a505367628707c92ebb05c51709be0faab5da75d98eb40fa362974df92e1bad99d5f46c5f37f4b3241492a167590fc0dca6dbe78cbb851bac744863f496d0dce6fc05aef0e21bac53dfb6a2daaaa37e4b8eb5fe94538df46b21f82fce8db5cd8d33e87169936dad62d47d9975ba49b0f869b3970b7c881f3a237cceb67b6d4141ffd102ca710a9a8d80504f086e5a2d48dd6daaddc2a1b69dfa3947e1b55adf417195))
(pk 8 23 0x5e2f5b418da37539c50eba14a9e09cb2e79613f11eef5a69f5d8e41482c7968e8b1dab297750e8a33cc6deb08653054e29cbc376d02c52ec2ea73834b55ee2875f3e1b0a775eac47c37aca577638350afb0bd0971fc61c368c38c7bd63aaee465b0e1dfab6395403520143411856b6b390c7597e9e6c86851487f10b550a872ee0af4eda2d29df71e97c7453fa1468371c638d29e1cd9f6641125e5a23d2b60b3abd6c74148daf8c5382f2893462ef0ea13ea14068fb18bfa70d4310675c709d790d7d11a74674467cb8558241ed11f0e0c0b26c2c747d4286b4610d2230e51360d8fe726d1fa71ce321d5487b623d856df51b005f58a7970605d3ed0be5e44c78e638be1bbc7c0a5e99e9b3))
(br 111
(br 171
(pk 8 26 0x5ff28f447e5e90d5b39b9cbfb6aab20ca60ab95a61d3ca5429b7906a3499a53ef2bb2c269e7d298371c87e741177fb13cb5233eca6fc43b49fd3eaeff911c99e68472859b5a20a79b5e943c35d86d575a8765c8cfafb6595445e549b6a7aecab751a48721fc8bc26032c918c747c3a4c3750cdad61b46d053d13e93f4e10be5954271931eadaed971f5d4aa46d2c4db9528da1cab611a42bad49bef3bd1ecb8ea5aafcab46d0fce4a5f)
(br 157
(pk 8 22 0x5acbe31ac3e8da6cab099c8d2c634c3a6de4facbc78875a831e63c0487c732b2e134dafccf437b13d0f689e22da635aaecbdc22b8d3cfe9561345bcf43a0a8d9a53601106f6820f03976d388d3167b4d94b9e3c50c97778b46b0d8f6a8b4a8d70e2d4f60146fcaa8875523c9e7e13764ab3bcbf913d80505d1b3494c0211db763d9c8dc009a38d96cb8bce47647eb4a5ce9e9b3d984e76bb34db)
(pk 9 27 0x2a984e40c9843fda9316ae728e9f5f36c30c3977318f4a9e871cdb69c54b6b17afe418e53c5402b1c745a4da264142641851f69a4a67b0fc6c63cb0fd550c9da1d6d6823392a43e36d20a5f0d29a3ec73bc2ba75fca53c3eba95afcf68fda847e8f65d552b8aab4375b49411799cfc262aaeadbe890cb76a0e8a3d3844aa805048fd10851d543e53490dd6dcc862faa9ec8333a486eb60b88fd2f497721f45548d25d748fd09e341740a252985ae9d0ebf6b2c184180774d1df5f5b17d0960d685f77c53d29cef6c20eb675f16f9e821856a33fa28e0bed5f8bf7692e2dd386eb6ef349547cd99642615dc35ac5b0ec75fe6cab00a5c21726f4e16cdc922c4d8db5019617217a9917b455b62f7b1da75a30f9eca87394fb1aed18d6373da360c2d770954fe977d5c3444aadb55b630dcf77430b4ec75ddced22d01f259)))
(pk 0 0 0x0)))))))
(br 162
(pk 0 0 0x0)
(br 102
(br 113
(pk 0 0 0x0)
(br 83
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 121
(br 119
(pk 0 0 0x0)
(br 134
(pk 9 30 0x26d6d6d9db89a5921f4873daaf37df62d033b74a5be3a2c698eddcb343279ef2ee579e8966a715ea2c45dc1b0a8af0f871441b664e74b19f6c75c43b1bb03c630e10a7c78fbb37d1425789ace8bd1e759643f06e1df8c4565203c2b6eddee6b8af5fc1df415af8cd27775c25bdef33017f495e15b5d0ee654df2d4782ecb633e965ac47866b37497c123edd1b6365c2a1f039889b5a1e43afc43b32a275bdb2190dfe86b14af65fec0e9b5b07889f51fd7319a59ef04af0d2d20b393be1e65f5c698759b59a805cbd940e1b9457f47ad314cc1bebc914e6d8f3e89a593119a2d9435b73a9aca2d75f06854bfe299d9ad9d45c36594b28b626f704d2b708e6663ddf5e4bd04ed8cca3bcb29ef7e6506b11997d1e7d29dde630ae2ad9de7dd709dab3e83339b5d951655376ceb32e949dbcc3809db34addb4a762caceafccf667db5d16ca702d2cddd6e7d9ef13c4c860d90c9cbe5133966358e7dda869d7438d57e3363a3cea5f639389)
(pk 8 22 0xd7395835ef5b885f3b154fe10db524f8939212a51de59734576cb35d1a78e7684fc4e531d990fcc8f319ac92d8e65bd7c48673539b5cbc0e43652aca944650196a4d1956c4355bb711adaf8ab5fa7960cc56e54ebca0cb54a5768f674b406935fdfd842535526ef8b64c8c4c27c3e936adbfd00a9a6fb5de6bb19855858d2430dbad82168c484892ab627696735811a9bb80d0c829e15bbe10da97490d05f72296b5584692672611a83ec9a327b68ebbbec6fbb0dd98b7c89cfcf32ec03617da909ac1894bf295bdb09e0753b430a307c44beda23112f98eb8943a74259e3b18be7e583826513d8c270d7ec76a9062cf3d8dc9575)))
(pk 0 0 0x0)))))
(br 134
(br 125
(pk 9 34 0x1e54df35bb2bb695ff6e92752f81e17479cca5c1f790aeabd33ebc8f5f629c69d645508357dad41963429f7e387a1ccec8495fdc9b51c2fc8c84a7571210cc8f2a3b50a93c7896b5542579f9177e5b3a5349462e625a5c13ec803e4d1c4f06f88ac4f59a93c8fbb578c38876d6cc32f3b60861c5434a7765e64e12bf1798d639e3b527a1dbc2db549b8b80c695429ac1ff8a368f42aea65ff1678b481e4f6f1381f8e522cca99e2d532e78721c324da9dd9799a83fc48f21f66edea94e4f6d4d328bfca832ecbcc9a0642bb547d1e10b789a5f4c8df750e932df9a089c6f624fc17ca34b660cbef37a2ca5893c8ad4365794e934796662add944e55d97dde41b8913dbc29dd9793f37a1432521e877981f8efe82b0b72ac4f8bc8d6d50a68e528fa4ca779b1ca3962ddb58e7d45aed7f2882e6fa67c4ec8fdf74adfe4cc7944175d2721a7bcde4877ecbd21deff5fc264fb733)
(br 115
(br 157
(pk 9 29 0xc7fe8f4f90eff3f5bb714e41b12df2e0846a64d6bb14795b4ad592b5382de654cbae8a6c5ae332f0a98d8fdcba63ce636fb5bfd963de0f86a7c8bd0bc4a62acb8fd6cc4df22f1e5ba3f47afbbecb6677dcb72bbb35046dcd5350d6fdf66b37c3f8f79ed765db5e7fa21f87ec5ae6b738f717967fd26da0ac5d3ed743fb87ed70c90a63b66a032d54f96ece6a8f9077e1aa9e2c2ef5decf363032d68fa4d4269bc4d50b29355eefb9a9aeeb032a72d8162b2a21c3bffff49596c3235d284c956beaa7c6a3433edd772e9d81ac7b682f6e479ac891f2b317facb93e53539be6d311a951e83fb729ffdf7178786fada4baedaa335d414d39f0df6292e3d5d3597bfc0ca9fc886ff4163d6c9f22d73dc550b94f347b68cc1106507fe0672e09eb9ac2ad33fcbb8be19768f9f11eda1908950f0f444c6197f9880ce5dee3def3435b3505f0f287b86a7bd)
(br 97
(pk 8 21 0x1e212186574a5ca5264682d5ff598c360cef61ff8930183cbcf669d99e5f452f7f3126f797075bdbc549f7871f00d0c8cfc0643d673e4ad6805c7db6863da365ec5ff4f85f1effd1f3dd777a6274fa1e7575a4d161617e134f6be1baebec79dbd3bd0f5d9feced247584367061a648fa905a9cba7b79e01379a67ba6445aa855e9d56c165459a56ba8b47bef0c8cbe7d2561947c3ac33e42147daef101a0a861fc7db715499ee2259af96f6a855a11c48d)
(br 92
(br 167
(br 103
(pk 6 14 0x43b3a4ac3403b38628ff7aeb6877cf6b650ac48bd88a3bc4c18a3de860e2cfbd7a8b6f1be030ec7a010ad6e8b429a3a1d09322d8b9ae4c256535a2b0b)
(pk 9 28 0xb0196789b7a1a934362bbcc50aba6bd18343379a5d4363f1a91ecf2f6d95fc5c1357d771bccf134eb432eebde62531fcac679ee35291bc9b162eefbc9d0fb3e2d9fbc9a65d9e0b1471a4f93a65c35fe864635bde82db8b7c8cf1f409774b84d0a19499487e16158bbc30dce8fa23d028342ca7150513a439f5b4be2147c061afb97767817f798a8f6f2f4d413644f91864de3063e919350511b3d0c26b0d90299e938b8d652bf8b32eb31f869a8b4c526a9817e6e0510aca5bd33e80d77c7a3dd4865268fad90d2862efbcff87326b918faa390b16bbe6bb1183508bb859bcff86f22f80cc3bed3e21b0584de73a628f23c6a1a3eb4536caf468e379357bd661d31834c8debba3c37ef3fd2335bef3bc9597f1730df95089ab45dcc1b5c108ad42fbd17135a391ea4ff86170061947c0d89a52064ef7b675323068774c7b82d3ebde7d47bec35326a0ac7b9776d1089d5df1a8686516a147c60d0d9e3f8b4bf2fc5f6fc52df48d74d86dfa2a74c4d9f295a77c3d379eee5b523791de90a60c5a82c46b06ad3398a09a806065ac344216ac4a62cbf2ef8c9f0d316379a1277e18bba9d532f))
(br 177
(pk 9 29 0x54b6b7231ebfd1f037665badc32dc0db1324205b3674d4ff15819f253adafb6b4594773ba5d044e8844d7ddae338b853b39592b6bb396e9fd0b325b988acbe2dd6bf45f45f20a056b2662ce7f24c97d16302fdf0e369de35b3428562d4df347379afd633989fb1ed25fec48a8d6cef423f3cf622289d4f6c4625e37d6eb4de3afd8c75d0e3c1ae1e6cfb96a10ccad989f28b135422359818c5ec350becd32a110be9326b16c3ff219ed322150953785e2a353474935b4d1fba65b6d460c87fe531135b696e34d7fbca28f1f4b64c99e2f353ea3c447a6b874989aa13a835daf393e9d90db6f5165c2759832cbbcb7f20d06ff8d574c0dbcb12d30b56fc6118d6d3470b17bc37ddf172f9d451dd6e8e4345ecc5ffd122e07228b3fd67e47773473479c3d2fc78ea3d5b62fbc68e170e437b1fb6aee2f8b5b5d419c36bdb0bf2b3a92bb7b513b8505bc8b50d8c8df67d9a8ce161ac2ad86aeb2415c5a9)
(pk 9 29 0x7e2d7ba0aed054f9895dc8b951eedf1b46622927ff619facb343a19a8df69726d05b77814ff016b42b0d4291e7433b64b31ff39fe9450c666f9d1f3a5435fb73b1eb5b8fd0ee75ab028296c9a90efb3dc66513795432ef52c5da9d7043999fa36ff4a236b1c4867ae15876c9be6971a96cc1c61d65990b2e63ff1a350d5be108ac8fd61b5f844175c27a233624df1adb906482b8527edd8a41876cbad496baed363337c4433fb106cd6ec40116a2b79873ef59c7cfb7b218198aca8d1be9f1350acbb156f0ef711728e8b1a7f736b426f5e9ee37d362b2ad75d32cd0e1947e0a00aff1a89d6ba4989fb0ac436f4c5abcbef315dc2d5dbed8daf0e3ef872d42186ba615a3ea168e154da196695c3b9c013516b13f68b21ba9a6150acd365c029f4928b5d378a62ffa4faf80cc3bdc15dd986fccc85ac5ce164fb5c7d356d19b12865faeef20b3dfd61feff67f0090647e8f7b6a930c5af7199f4f6d752ef27d049f92496f9676e26dee447df59666a59d0895e24fbf65dbfd7da9312866611d72f)))
(pk 9 27 0x59be8fb32829e115018eba12cf12c7c46bc98e8586c5fb020d03379e9808b649678918bda2cddcc370e2e4ae3e43815da3589b317803bdf0de79c8f83fadd896d19a562f86a443953e8d59d179ce2f150f97d769b1598dce9922e22829e150a3f6663fbd9734d962483a0942a466228b5b8d14bd8bffc78560596462f7475f9bba49f46615aee31262ef16a3515bd0cc2c73ff80bad9b2ccbd8a9f5b960c4d378c7fd0ada86fb10a2eb35dcff5bc14c4de9f7162eebd429bd0eb32a11f17b8873474b01a4a7d761d71ffa205fbcff72c9fa131998bc162eef7ae150d5d93ad7a5ea2efafb85e420fede7de7dc295870a81856564adf788153317694685b872abd29c31f78da10683432013476d01bef50bcaf4de86be435dc038f8b560c604191e9acddc7c097cd1c2b42869e4b435f6bf4283646a4875b168192d15ac09efc82b6eeda43cac550c0616434fe46da1a3e883b67f65de54d4ef87646b486a60d0333cec955f8b4d1c557ece80df79f5e485f609de82d4e2661c6fb5a1815957b8d4c6bb855e41d1f508542c064353948fa2274a6fcbd3060d29cbbf8c587827517151a528b93))))
(br 157
(pk 7 25 0x138ef336db75e81cb7c5257761ab54bc639ab4c6db763a4f2a3662b1af45e4551cfa4d8650d3e3d47c42579ab4a3f4586a86135ddeb1c3b1ad3db596fc2dc9bda542b7afb87914b0caec660763220b82b7adf3284e4664bd09d3df7118f117c96ea206a9a4fda3d7defb36debca1c196243199a38bc2b43a3e0cb2db)
(pk 9 29 0x1145e0c4e6d787d5115ea3ef32943179aabb9fd2195f7634a9b6bbcd887cb34f1b75f28c4a29b6bb4b5b9f53e927b8629f66599ab2bc350d8b4a156f9a5c865e991359d13c388afd1f295a313664f79af994350e3f6f09b8701f4abf5ad745af4a4bef33504f89439fd05c441f65bd6c626b6a22970ebd62524f2fbcc576c138f0aadc01e389af413270691266851e22eb505b6cc355f17d7716cfe5b96ea15b9b1b5af6e9b535e9324e7e430fe7f0c966bf15348bcc4db49b558ebd28e6d5b0cbccd3ca068567b2bfef32c5bcdbd8cb35b7d9056c269fdaefb37ed10d9a62f003d5db96e1d4365bccad91a9bdae2fd521c320aeab6fdcb65b5145ba7df905b49c27db8b0df331e0aea93fc877c3b1f126a9e87e873815b5b9ec3f6fbd284a11fd7d8879ac733f61b6d46cd2bf2289df710a2ca2d59ab8932bbb8f4ce95a6ce6d749b1caa86d05478d4cc5a2d6f59))))
(br 119
(pk 9 30 0x10e0a6950fbb8f589cd6db65c77b1dead5f210979d2ce65c04a66fb159896677a9bc5ec5ff41db575e1d3e4163f1b698e2f5b21dbd85279fd2f605ed4fa4cb6ecf20c816bb914fcbe0ebff1fc3ba96dfe7592018eb6cb5c80cc1194fbe5ecbe34f31fe24ff0fc2d7fa9fbf860dcfa4bfeb98a7a2d67058bceaf5478cf1a4d1f188aca5765f49344261af335016f6b66a8fc6a31d45111701baf9adbc4b79452be49dfc5dd74dc75cf601b90eb65c99940d170ecf68c8fb38f22b33933172567de6b1f3886addc822ff8ad91f71030d5af7f119a2e9ca61b3fd75e7754625d73e0bef5651fd77d9d269df3fa5e3e80c2b21084a9892f932d58bd6d3e711296b068fea9c885270a658fbe4f324f20e0123498d48ae972fac19cad0ebaa8f9773e9153e927f4b4326a8322add4cb0a5dff335c5f1f870428287d7179ed3e46e8e855df29f44d32e9493cea6dd217ff994d3236753e2f2d41fdc42ef97c8e2ce749a924ea7b338846a9d9ae466efe61af964c6a527145064542c99793894bcdab748e29958165052ca84271a7421b033eed8d61)
(br 125
(pk 8 38 0x12adc7e0a9297c9e5ddf70c13c95ceeb0d66678ea9e8525534753f50a4efe3afd8eb7516f109fc9ce30981c72be6a236b73562be9d37e1f9c83f75253196ffa65f7285d2277a5c51384b7e583cbb62cde26fc374a903b355b93f1c3adbda319288aecbef69221442730ad0c7ee9747f186a7d4589af103d53a46815db395d289480d1f4789dfebf63a3035ca3d1b65805fec67550a4ca58e53497da3e8b43a1bc5bd945208cfde226977b061d61a93880ca28b0087fe98257377d3c73964f897ef0ff25153fda0ca843f28949188e532c9a3e15fb13c6b1c392587496ae247f9d40eb6bb0097e1944de870d09a4b69197f97cc033d30e254f9eceaa69196c6c1)
(br 115
(br 122
(pk 9 26 0x231a2ce3d97af906cb85fe525c018220de6de232217e4c26b46f35d180466534335dc9a255bcf65d66ea197bb750d428cc0e1329bc9ecce825b745f23599d4a87eb609066f9c09e89a2e74fa481f4f9ec8337d36e76a9677842e4a22323e4b9c0bc594bef3cbc137501a8c02be6fbccea72929fd708e7c9b2d8222f33a8b64dd2e9caec0239d7339569f2d876efb2846bddb2ce50524b49d8eb1fd6695a92acbb9f20abe6fbeed9ce1791b2e2af3edc02d70aaf88dae2a8500e859c031300dc8beb75a230c872bffe8f407867dcdf3d8bd0a86d72fc7c5b6c9e48fcc49ea91f415fec520d48cb268de68723e19264643e70fe2619db83d6a89e5cfb2aea2ee79be8abecdf20ad7deb648edb12148df6f22f08cfbcc2135ede4a3e7d8892a6bdb65c5dcbc19c9a31189956ea01a3e10b95a3929bbe00a4acc0da3f96231b8919cbae53eb642bbc2ddcafc790bf647c90d347e423bb6c96e3e7f979272ca12afcc92013d7ae4989a3c8f073cccc43a103956e75df479cea455dba1dc88f934629cb7535)
(pk 8 32 0x2fd77ac666268afbed3f0c95e524fa031eb6d157db2e530987f3e4a8f8568292089abfed9427fc9b6acd1f5df0ad058ba8fb4784d3eea5a825bb38561ef9d271fd591e9f62b6d9becb9c8768f3fd974fba8c54cb7f6672e9a9461c752f16bff5c035dcb7e4b7317b0b6dc580cdb7d21c96dc67117633299ed8d44b9a267667179b51ebb346dc7b921cb6a4bafda2e19f4df412d5212e510d96dca2ff65a146834be3d7f84df749631abec4a8baede4eab68c12f3bcf39ee90ecc54535dc25f5974560c85ddd63e29923ae52cd0cc5ab876599f1210f6e1a4c193389b7fdd43bd9e44c5b377653384d26f283aa3574bc7c958d2dd18f6be18d9a14beff6b9a27545a4b4a358f2d1d7138e0a8d5bf3))
(pk 8 27 0x1ce396db80c2b2d8d0a9396f1ea149aeca41a19230b4cf1ebb16a3613a4c3e6d5493a8b3729337cce5a312946b6276d493daf8612bf6632feb86746de636d414a65ab066700a4c8c2b3d9989409ba90c062297d4866fb752ce853ec24993a2c5a8b6a9d6db1c5b61f31d63e79ad8ce484f4fadebadcce928fc6231a10adf49a9f611a79290c2986558a6cdd46b8ad18eaa6132d1174f37cf94243b3036122c2715ddf21969aae432432feee4c8bcb28516d5295b94c4f1365a4cb63ec702b4625f3094ea47b420ed8bce4a2da46b74fb2d16c792671c9846e24930f3cb6f66276bb5402333aa7d242b2d0ab3db14fa4d1e52c25b6f12c1))))))))))))
(br 139
(br 115
(br 137
(br 134
(pk 9 30 0x65069fa4cb2652b6e1d2eee71b5ce9f47d18d35f49aed1e35fddd09bdf29ada9defb2ee2a15a147b9d76a2368d11af944bbb9de99d58c0c0bdb8d2884c1f31e248bfd98ade4fc7cf61d1f7bac67522bb478651a6746be5dc65e3df7f3bdf42ea86bba933fa1d07ceee132ac7a92bb47b1a9b04021b9683f5a92c65bcf93ea30c2d48169454d1d1ee7434145c06239b16af9ed6e5df30e0d28adcc5da1dd74830e9106a04025a6d826272e43bbb642b290ad5b70e9021b9ad8963289bbde85f5d412d5eaed187f0dcec41fd958a695a60302f8906f390c0d93b73804b57c86fbcb4f40ff04022d53e0fb14d61b91b2f0e2393036dc8d3e8227739bc3745d26f61fb12e77dd361b9aca8270d28e40a3f73beffb90e7749b568fba10ada1c3fb2b4a035b8e8a606d0c5bb5514f)
(br 110
(pk 8 26 0x1192ae0b5e35cf83ecb968037677834e700edc749b9333b310b538148c77b4c379760a770536b9209f72cc9b283e7795551a682ba86e0171be995463f7842b73145a19696a9341c6358268f120d0376aecb53b5d1e9d4a41b261baf9193d308c10e31955629d7691b1d2611874020b98c12e912d0dcea0fee66cdb8908afd814631aa2003b71522bac4ed0eca4b75a238211bb32e3e8d5fb614b94faef8b51f9ac68e318c98d79706e393e9b462d510ea98c7f709b156c1a87822d2273ba996b75f1cb477a6638f90519cf8fb50bb8a1fc1f5dcfa3d0477b1f2e1fc436729334a347e86be87291551ef3d0e53497e73e817460d22590067e542b74550d5dc1b71abb7d780faae313ebf6ccec377b)
(br 106
(pk 7 21 0x19744b9c34be53479772a40869480cd2ec68d8e2fbddd20c77b1b387e1fc8c8d63049cfe5a5116acb44b6e1b80d556b5bb906cba98ec5153b9e4fb916380ce43abb892df6a2058cce1ba48ee0d555ba1454e4062514dd4ef63a88409d56b6a559558e82b1)
(br 112
(pk 5 22 0x8f45cab23ee88a4cce3dc7cb7a68f41f0dc06d7906c4a0b1874d662512d)
(pk 9 40 0xd5cb81b4920d178f6e1542ab3e5c1d41a7f207696ed63de3d7d9b648a6aaffa2263b136a0a0aa2a69b1f68becef6933585f7b53b737bd331d02fb0996ec47a228c2aa37a63d2adf68f09a247dfb51e3d35956f7c55eb3d1534b75305554ce0f8744c2a7b92fbcb1a5b81534edd9622f7b4890ecab009061d478847a137d9ad1f31bd18a6bb7864311de98e8f345f6a6ed47c7a0f8be3a61fcce5d1d6b77ac533d85d8bb63677ad905d708ee2729a2ef59123d62d3469b1457fd0e06e96eabaf20c46cefb09936a6e58be1f17c89cebb1e232ab0cd56bcd141417154894dac35dba1c90f474691ebd33b5e819f18abe7788906ca1d11db804c5af206d8556ca6ec5f11c4846d7a3f2ec499dce8bb1c0635d0b6a86a21bc19435b6bc6aeb9c62a37d9025584d543a0d22511ad06233b836f4c43b0098a7b4f805891dc7a1d358898907b51ee437012b73384cd7aa8541fc7e876ed67773bc688e2c3a0de713b62233d0687d1e1badaecbbc10a96b7629ced50d85aae85c9f1d413bd9634d2e2aa242cdbb6ad7b2c88b755391105e3c025dcda6d7bc702f6c46c423892854718837514ad)))))
(br 162
(br 97
(pk 8 25 0x4ef647e322a3b877a147daf0af38dda6ee95942fa2373f903f8d8b119f53e2709a2c9f21393dc57540a58f7f38eba6088472e77db88ee9c945acb70bea1fb166b289c89d6051dc3aba6715b29e07f7b5d36a8778be73bda7811a7b81877cfac1b1c4f22a11288a584e7d7ca2015967b98b5e115dc53ddb13de44ab6ea3d8884ca2828f3e8dd8c70fe444a93796a81d680617cb495173e9271581526168fe7bd096ee98b754db8e3db91d5444f073186278fc4a6d7b99ec50eae9c52b49a4b1d16a7)
(br 112
(pk 7 25 0x852a4f82b6e3653f51b226e804028881e6c85cb997c60939efd875b2199eea04befe217cab1288e7435fa10aa04439509a08244406159f7b90ab20bfb444b2d7b1954147cd626d8ac62751774bb1efb9025978884a2bf4467c12958d232a7)
(pk 9 28 0x7991ef62a5a7b9a643bcd2b5b41390700a3d81d89026b5220900de39efe20e944817903888ab9c69e45f18ecff3b5f665f9c775b32f74d8abb3cca88c770331c9ce45b9f76c28f681040a3e376b3abb9f4594806077d9026719f058ce61c13a0767b9c841a82d67381d6dd2560d4ede675089ec8104a578e63ac93e8f8fe6393c308ee8a9696c9c687f38b4a0dd53dae9884b4eaf3ce73bc838816ac34276783e2b8e33c067d13aa2cb4e70779205ab1f39f14ba679129c072d796294e22a4930d3d81d3c874d8cf076290eea01a0a52930d62a78a91f43639ee9dc9d0ab148347c31060a8fe67b5adba4c4e3bb144ea873a4ad6e627b88a2c2127290d3a8aaf7bca187f2f8480e5f50a0a7d13d9aac7c4fc248d5128502f2b67b3941143f4fcb8971d6b536947c4442d1fa6f14222ac4631e538b5449bf20e2fb2e5af120daf6b547a363b8248d3e82c752cda0ecf3b0775ea15b79a694b8f774cbe27cf93f0c7944a7ea853fa7d693f4356cf65f1f67f544fbb0191af25f1162f98e78b4286bccd6dab65f1f9506a7cf6ce5d8534acdaf99df6224ae3d0cb542f2f3070e33e5a6778421cb8d7a781c12a7bbf7)))
(br 112
(pk 7 33 0xf70a955814fa562734c4209256d59a389e15ece76a4c7a868f8ee2fe58040641a3c32e41a7f29824adbae9ca2daf3386e44876934fa3e2665c3e73c12eff863054e29d9789215449f6257718376b2d2d8b77e9a69f31bfdf71e2b0db56ad97534a77501cbe2d7528bc4f787)
(br 172
(pk 9 27 0xbe04db9023dffccb8398fe67f86bc5eca21028cbe7b315b88b159d0398ffee98cba8c0e7b33d9d3dca2540ebdd7614bae7633a98ffcf70c6dc7722ec9704a18050a72c5c4917bb1ff8d698e7bb4e7b5da91b6e87467bc53c02ff1ec1c1d5d9211777410476b1aeb4b3bbbd3064771eb90c707862afb7539c0ef17b812bb4d0a93de23a2275d19f767597d898ee7658058cea1d7d9c49f9706e247b8750a0321e34f9caebc49eb422ff2eafa33f17c037affc451904d97b72f80bafcfa78048b0c90b422fc317f55ed890eb6bec77b1a3696865593d1747c3ad796ef16271b2f686e622300f1ff826d7bd9a71f45492ef68ddd0eb2cc5febe17d1b430ecf86e7a34b77f8886838ba8cfa7fa1ebc37659440e7fbdc900e9f7b53407921bb1b5e1d625b71c6d431b044f5a5815d41a7fc2885da6fa6a18be06ba6438b28b12bb31ad7b90cc55d0301e9a04ba847a82c49edce5)
(br 161
(pk 6 25 0x6b5113c8f3cba7e8d33cface9490285da4f7b35a1d76825a5ec334e5b244f8bba23f0d4e0113d05960162888752536f2fb2d43b914ef713dd483)
(br 121
(pk 4 9 0x16e34eac66b1dc3aa129cf7)
(br 202
(pk 6 23 0x815a7b0c74ef5b169af36349394f9b4ee47f95eb1a4b14683615765b2f28f8724ed5e636eabd90568271a8543969f94a32f5e6a243b2c321a9ee9ee75)
(br 193
(pk 5 12 0x143a7e75a0672af4a71453ce6eb1c81799ee75)
(br 160
(pk 5 21 0x3cb553635975bae987aa6bb47d1a2d4d19e2b0e5b75250d3e5241539f7a79fef7)
(br 158
(pk 3 5 0x1b54fa4d8c8979)
(br 92
(pk 8 35 0x46cc4542f8be7a52e749b5e17ffd73c9719edebf0269721d6fe453d2cc47b220dda93f0a8de627d1898541b95e9b1da29fde797a7ad2d19958b9d9d0cf5f1dcddda581bfb93fc988c89022704ff1e356cb44813bd9d63b2e1dbcf13ebc7b852934fe669d9c1a27b447a351076da67ff35ee46dcb8dc1a620d318c8431f53a1d9ce7a23c364649c476e8569645fcc791aca6f6964099c26853913ed2ee6d521dca8886f04cb944093d33b1435e351a9b4b79e8222e736ff8ae3012a273890cf791128187696699bca57a79a897c26853386edb7619ef240c3b2eb404bda4c37417fb1902518774f7)
(pk 8 30 0x536149f27d1724cbdde2ef66ee45f1fa3d346df454706c9c0a3d1a7e4bb16712ea360644a30bef65468f44428f0378e006f613be884f971a5dcdb267df0a31e75d30368b8f829a8c6ed298a97c9f8b62576310f98973b53d6396d5d86eff4111b137dd6389a1969744605c256fad4d31509daf6d6768d9bc7782c43b1ec8867b1cb846274588c15de9631dee7f6247b5f1e85317bbbded43bb3e738dc025a4f989fe4705c8f647a74f1de4fa9a885324b45fec50dcce837492e7a2a9f09e8f4e27ed4e50c8f7783ec496e318a9c10f4e3419117fa2ce5050a625b74baa7a114ef7))))))))))))
(br 155
(br 136
(pk 8 27 0x8327f08322c57fb97a69ea149a4a3ecbbec4dc92725a295a64c22ef08df945f75724c4d6c4dedff8af1f0ec7a8c75d53831c1af944449efb3484d1e8dfeba34bf395b84623c1ad8d9f1d4ff5b86db16af883920950a4e185353d7e136a80d94b53eff7da841949b949533148db47ad784edb8a9d43a448920ff0645f669399b6ebfcc592e3f7eee7774fe6f65825b469a40d906465f0083b732eff91f5a4fc9b64927e186a9e9c752e8e0e7d6e7799cb57f0654dd9511e88a3e577fbee1c46cba49d7cc3f2393e3f5d7f869680978725)
(pk 9 27 0x5f137e0c899e8f2d8e83bfe16db7bbecb7245b80f837db9c68e0f4ee61b96e57495b73b14e6ff14def8c2d46ff1b22f7cdc9415b62d460d8a588df50d7e75706235111ff8356dc1997249df8fa4c1adddef93c0fa944f06cf71070cff21dbbd3fcff5a4f5732812358ee0c0f4e0d5327c8e0eae8d36c1f2eb9836dc755301d73db77a4ccf0d91116ddff068dc473f17cf72353937434f8eefbd1e1b86ae9a4a2ff251343b448906df9f796a43f7cddc4f3d50bd34dc196abcbec5f52914bfb19251e8c89e4f267e0e1c4f297fc4712825c6694f85545f6f2925294e11462affd8eea2b93e5a9e4579496ad4223db09425855ea1cbaa76d33aae65c711dfe129129a4484c7bd1e9241bed9663573aad0a84b6d4af70a51d218d6b5e788dd00822bfc18752de0d3ebb8c5f1b8ea252fadc02e0ed82374697f7db3ac7464a70ebc86e6b17c9f761c4713c75cbfe5fc3b917f9a51e8cfcb70a57be3adb2c47315ccc55f2ea9975965a4a1a69e346b225b0fc4cee345f6853497d198e1c5ddb1e2983714c7a898f338898a8c536973acff44e9c50da6b724c9e239623dd4944fbde0d4772f3))
(br 160
(br 143
(pk 8 32 0x9f1a4f12914696538768d89d36db049ebf22b4eae861d79e3e876e67292e225f1df1e35e252bf129567227dc20147a095d30cf9f223be487f6aaec026720c15c8afdcf6e655f128756919872fed52a24d3e9a29acb6e8c448b853e3649ebfca9b13c74463b00a5b911ca28bf934f9aa344af287f12e10eebc56084f0d6adb87639be8e63ad7918ab9ccb9de22870ed171e62aac7323f38d54c6e707d3729d07ec251b9a707)
(br 101
(pk 8 25 0x26ea472aebd1c85752b2c14f47cb739af67cb715d76d7b1a08a99f26e7170abb99abecb550c7a4088eab94aace9ccb857d4d6d20d16528af0c86a72ace4553e1baf5ee0ef65ffb191ad39345971e9562a2b9eea74fc5c821f55ffcbe7262bb2679022ad78255482e61554c35eb1c91ccf7fb18f14e6a227d549f4f431566c8324ca9ee2ab9209451812a6d527c2e2afd8d084227650d545582bd2999f6e9f293194c93032dc69f445aa791f21af94c8121e379d38ce9286a204556dc9e868f9defb95ccec817d13caa3a03fa55d32bb54ad4a68655ebc93113b8be4fc18f745dce1ee430a572d25)
(br 178
(pk 9 21 0x8f5533b6b2d6a6e1a68a082e32d3b24c62a27ec823b633455ce0e1d25197619c1aea0af43a0739894ab4d17d560654e9f09dab90435f78455632d5a7ca73836d931f66e11c629efd3c454396a6e93c7cf26ba68832da92ae1f746ae5f0d45c29074b286f5190ecab12a194e9f8b85749796bd6e557f1101a18aea6ad20d1ebd43a7c35ee20cbea69a2875bbec7a937f2ff05b4ab3451e2d673999df3ee8ce4f15d4e418e86a7c07297c4bb8c5ba3c8915aa3b8320be4518d13c049bc31e877872078321d377de570d1dd3e4a4dc837452e5fd0c816dbb3677733c020d8f2ed3482a729ae62d1d105a2559065a9e62e58443a27436748acaa6b9c744e68253896dcbf1cedfc554fc34402cb11915739a191e820133add97fe55a7c3732d1e5a73c65d7b84f1a3ff96a520918d03ab77bb2c94cb230d479274d5f21d968ffb24c8f5d539d6cb6ade434e0c77465b9108af91ece1fa0c679214f6eab20a4e9a5d33ad550b72c1d47)
(br 174
(pk 5 17 0x27c74b70901b0b994ab9c024501b5a3bc6e2ac120e9c68de8947af2fb49)
(br 199
(pk 9 29 0xb702055b0543874cb7679ccc36573af25dccecdd0a2dd02b4e5339b54f254450df457270aa814a3b14ae9e676f434a70a54f14bdd0efb97faa7d153ad7a1a4edd1299729c864a5d551544aef0946e4f2ea948c25c52eb3c13a7bc9d11500f397f09c549d408b741babd0d106eadc9ca968c1f1d14597b9d009746ebde52a2974bb1e5d1b90d7c67938aacb3386efb2bb561acb90e4e77b14171100a49069f1d79207830a6cdd2f89444a83853ba86670e8a782cb906778a512c98247bc32ea2577d372e1a111c8139aa94e2756853dd29a19776906777338883afc5773938a7bd0e7158257554581cbed5870beb4a75c27f5af2981dceb7d38f765b2ffe6797468bf45c136ab97c34faff1ef0394d3c5d551ef09eaa0ba9b04be3d3ee5f9241870eece53e0c39f3b4e1d416bd7082f3e0f5246905156a93c7e92b84bacf0af0677733b14bae0c2ebf97f021f8227a98bed3a94ba4fbf208f4a61da7d275e2388513a8a5dd1382e41a3cfa92e0f9de23b2cce53224dd0e6786ffa321)
(pk 7 20 0x1c188f7f18abe275ce8294c8a69c9e8c540fe346786a794806ae45e0ce0cef0499f26dc4a3680c3b7da0a3d55ee8f829f2aca66720c4afb5fdc18f5e782e0104a48e8346e0e894a51dfce41b2e4f0dff06e14bfef707))))))
(br 165
(br 110
(br 137
(pk 8 16 0x112326aa42433454c93bbe10db294f9269f24d194cfc2948b150d650e0dcea114665cfcdc019126f26c4221173b514ada90cfcc50ed2e9cb7044cf34caa2b6fb50e5837237a333e3d22ee9195326e4c68bb3e22345c9bc126d3d363a9a4daa812173f0cfbdddc9a639da9abb211647e8c7256a779102ebb356e6364347c7ebb65ca634c3e4689b71a6d13d1b72ad1e679ddd3a67320d3739534dfb57b)
(br 127
(pk 7 21 0x3a1f848fe2756d177dcfa6f0fd69534d7f074794363ddbdd11fa171ef6a3da8e5c20b9f5ab5b947464de699cd77fc59222cdef16ecbda8f5fd3e9b94c0204edd1eaa466984626ff39911bee9a75a1b80e537508aa593e3fb7479ed6dc96ef4c8d74de8d805eb1ead8750ceabfbefb5ca3d823970d9a6866ac814a3e38f63fa4cbfa9f1)
(pk 9 27 0x119733e225bd77c0e4fe599d9b3129cb662f641a4cb68c98af65743a4f9c844e0f462db4d8399e22e4a6778252b9fa1ed4d132d116d435dbb39cc1adc5b4fd63adf29ede788bc4a25a86e974d80460d0e63a70dcff2d6d788693e448d1f638e53f4bbaf7746cb5ff752665b74d86ea3997114f86eda520908e9cde5a5123590e729ecf4e6e1cd8a7cca4439a8f1604ed01ca8f7749f2945adb62d27c2e020096bc519f9d40e7ee71382a9b214ed2b4f875eb15e2d0e03e5328d3293b4786cbd6c4cf13bf1288fbf2a7e9bd3e931f98a0713b1ff3a67ab50b66c7ee778868abca2773e011689945de29a8f2ad8ef5874cf7dde23dda277750e51cb91eba95b98ae869301f9c4e2190fdc07ba5ba8e695499d299fa3164dcd3e4f8d9b97577c583720e4f9108a24a25a7301d483be36c01d97558c72a77e6e22c1e9a7301f9ca2651ab23988bca07f4df72df2c3a110a83db32d712ee4b75b62965eb39a7d777bb8ef8d88cb6e512395bdd7b552dd2b5d1576fccb7112d26e8d0e7b3929bccebb5)))
(br 80
(br 162
(pk 9 26 0x2ddc1915fe9568b3927ee8c7b78711d6c4389412baca8b345ee77c263943b393f7f2da1c8934426676d4e9a2c1cff69a233d106214ac64225364fdd707fea32dbd8ab9b8ba73fe9e8672a1de7f694d4f91db8551f63d29611faca77b2e454141f5296550e0e276e23447c670ef91a41a2d6c8ccdc1a066ee0acd874e6512ca9b3e0712bdf0edcfaa2333e4fbd95644a6e938623bb215681d9570e725163a4dd42192a4889a6c511c558f36934599eca590994ada9ba9c12882ed50c280c55c30d65dbbd61d1316719d457614ecb6e28c3921d1ced93e53dd0b2a75b28b54e79b5d45ad1fd33c3bdc16ed22a6de45a0e1504e2c980e7fab476464f3269b2896c0c8e4640752a0c3fdbbe031da181fada52b4bba601c5a1cda8711ce516030e944d31076d56224839b8d549969cc3ada628f3fdba7c08c4b29b0e91574ee19f2a8b4a2df2659568f720ee513955c945d088a5d5b90ece54a20339197e79b8cbd0b2d26b493752557)
(br 137
(pk 7 20 0x3451912d2c7aba35f706b3af51fbace35163d0ecab2de4a1467877b34f6cb6870a91bb0ce3526e446231a72ae1ca3751a77b5ef388d0e11d38f568c4ba2c7a873d3cb7be55aec3b42b9cb4b06eaa6157972515d26253d86c3)
(pk 9 31 0x920e2ba4c1203465dcdcdb0c891ef393396f7f2b36f2226f3129743964269b928ef5ad50564d9b21d956ae0320cbace6dcb8f4c78f8b74ebb7b9b72c3dd5c5b0e5df86ea5db69d4476599c53d0b4408b6e4af7289699d3f4b239131d63ecb11d8e92d391cf86a9c084e7d19ab0e5111c97eee7776966f437f96444c4e61d2b9cbc59607338ba45048f537a69f51df225964180d1f69dee3447c5376bb49b46bd12a1dd01ffcb26227eeb9429b72c835dbd8cbd38265d0920d8ace8a965e2cb06ed4d88e1d9f45945ce5ac7038767257083722265a2542ff1eb688e50ad39f4e34d173e2ba8925b46bdc9f32e151f39afc0b55160effd1ebd8890edce9f3d8f7aa3b8f6ec855fc0eb02131145ccbab8f5b47747cb49477b1cae3b96c3b6674bd31d0a097bca1cc9ab85ba707459a749a7dd4722357458f4ea8a6563a2c1b1d4b267c304d9d45a14553e72595396e462357f10b2f6cb393a99e29c1cb5264e8f6a6153abfd6ca60347d7bde25a4aa5)))
(br 90
(pk 8 24 0x32cfb1574a538a3e2733d54f6094391fc1af4347719e8369cef2e93fce1b36aa8b0b79e6e01d573a06cf81d14f1528ea1736804a514a837b14a55ca3981c25a71360169db67c372995cea227dd6f064f9a77b2d2943454aeda3b898b58974a5316539152b9e22acae755539f86283add54e67108f066788a54134e9ff8cf9f0d298aa4fe3bd87304a151f63a7c55363d55289ef3a29294aeff38af5d4775915c1f8761d071128eb5fe2cbdb6a3e1bb1c233ebd3c53fa732b4e34c6d9f7052c9070d2bb543728b9d6cc77b593aafe255df30062aca251e8051747d6b1c9ba9d3e5d651a2af9cfd2d94aff3d86b550eba2539145d5e7b5)
(pk 9 30 0x11e2d96cffcbe58eae882fdf6e0feca8cf10ec79a70d3b9f8476c7bad624295d6406e7a356c4b3f4e7f3094f76d69c57132cbcd4e0e9e5e66fbae745bc71cbff3914ce755db2c2622a741f789686c8723a836516849f944bb6e28b111c31d5ae945e21d36983ab24f9e62533912d53d2d119fa0ebc570b9ca2ba22bdc920a2d1d19ec4d32fef33f4a31f5526ed3bfcddcceb7393a9ed0ecbed40b94c365aa553a8fd0e5731d1e1acf21c948704bd9678323eba152282402da3156dd1157439d4fb90280c220a9ee3a675a3e0e2744e7e2be51659d8f4cb0e47c7f3c247c8eaa6d113ee5273557f9187f09ee9e5d47bb294e7563c7cb6472983f9ea1e0a3fa57851aaaa398709aebd98a8729d8e7770d92eabe9c516a95dcfe6038837369dfef3529a626e1d3767829ee91426d38b3950ab78a16a0a77956015545c2652ea68a9168315768af363d0a94fe68f0dc1f390700ee61d3e79a988f3f4234922e75d2e9eb6995eca6871fea5727511f6b9d))))
(br 110
(br 175
(pk 8 26 0x3176462b25fe743d9f8753eeab4fe3df048d1904c8d76f6c47b435901ceab413cb8aebba7caf31d4c76a1374329cb5198221b17526fa724b96f7bbb918aee395765f2908773d86e67adcca8c830ebcc6852ec7198c67dd0ebb26f464579b83dc60ef58f4ef5bb143a04bef130763d22f61fcfe0871ab844ae46c68cb7809ebdeeee527f1f97f8cca44d7b7bb2653d04d1a6cb2da75c70698a0c3f010c080719ce917b532ad077ca4feeca6f3a14bba9e9ecca21698174182109e56d71e1bced869f2b9dd986cb2189bcd8ce6675c8e71d1e39da96ee88b2e0af9d723929f2b9d6de9965190c431311ca11c652f3c216f1bd19a60fb6a72f6a518976727b6743b047763c38738c1339461db4ef351)
(br 195
(br 137
(pk 8 23 0x51126f1656dc51c47f7e531cdec9382bd0fca3a974f88b965bcf4faa8e6fe778f6262ace9b68f683155cc3fcb8873f5a39c73ecb2883e2ab9da4b825b4738c9b5a39699decb84e9a1099ee71a0b8e43f9129db9051b7ac553b37e5299e1d5eb94fb2e13ba2d393447ada43c1115dda86e08a0d4d29765cd3b9df79b98c4728e62cd787f5fc364699d8c6d13aaed4c110b94b1955372d3fd5fda6778e7b23977734c11d9537dce4a4d30e425c6bd560dc7944e2996a9b2926f26cf15472ba86a69ba8b1)
(br 169
(pk 5 17 0x6898f796a1c3b23210086ed3b193e2adfdc8bd69cea27971dfe63963da94c17)
(br 162
(pk 8 25 0xba3a93ace8af0a096b565869179477e288b183a2088a8e3f039455dd112a5084f455912f6497ceb919f6e5a575d5c2693a8e782cb2946c9063abf869125d1fdcb0d5fc885289c8939dbae8f7285f02cf9b33b778af8a36dd2edef3a7e0af772fac5bb9c4ef3c8322412bb3bc7a9f5fc273b88919ff899452a6e698af75cf649b04d04ea5a7e53838f15ba8e391a6cb86ced3d94e3dc5af815de516a7d138c1b9ccabf18379f641b2d278f4b91f3ebc50e526f42b2aed16272b81d0c877f9b87513c14ba29cee212f7e7bcacf0d382ab8d3f1113d9fbcb7738899d89cbbca072bb4a0f9f45e27ec47b39de24e523dc5b5645e293e44de1cf9c68cb9fb3c1c87c3af794224ecaef59cccf5d149df699df32e83cfd)
(pk 8 29 0x9321b2ae8fd8bccd1ca59fe6e21062a78bba390ee8765ac50d374734996ea4c01d5beecec178b155cf445752bcf721d14a478c9fc535a75737b1c162bccd21d1a391dd4e8761d34824eaa60e7291a7eaec3b5b90539f105e09a7ba1d628987667f6758a1d805970e9a53f55c1cc61d58b1b987089ca1f763057e8779e86276743b72f10d2907c029b498758cd2073d1051f7658cea0fbc5a63f1837dd4d46426692d4da1cf9af1ad4ef62f3d0c276ea7525deb0eca741d970127f50edd8e5628a7b536b3e65c4d4e91f1d8b5633cf40afb9973a4499707ba29dda6ce484d94fd3d17382ecb07d36737a8d874d2f6029b6f178281fa8efed07d8aec772d765e631754994875a7634fba5c60cd29b1b9b573))))
(br 190
(br 177
(pk 8 27 0xe0ed9181caa53e1b6255d92339efca695b8320529734bd61d1cb98f61239538e54a150ecdbcc5b84ce4a977fca52807c19c1c28c56ea62add9946e39c60792e4e8cb6ce65346dce9b0dc2a95e0c0ff714c3b5bd795c111ce3b63db136a8c62ae5394aa6cbcc2a39ecaa8ae262bcd854fc7b731d95509bccde1db28ebe84e80967a56bd2b9f9170d413903af4c434fd37b0772755469956189bfad25d5f28e54e29dce5abce7e82135e3fdb2349a0aec836ebd7dc72c646cbbee93573987e1d8ee391f839cc453f66c07132d8f59504ddf6a533de74b662312bb93db1c5717bbbd8f44451d4f95544fdfbd4dd2e73f985eef3f72a9b27253314da4cfccf3effbb8327)
(pk 9 31 0x821fb14443f1fe5d225d7652419107d3632c89772bfb1c7352e658d0fe08fecf8d107c1207a6db8ca12233f43f2de9ab55422b76bc021769de61cc301a6e551cc64ab53439228fb88460824599f2f0252e92e5aa682e276bce7051cffd2fc68a5f327f4dd3fa719d9fa73638af9643594971e835c93e44cb272ae5017b73832df2911e9ded81fa9a212c9c94df3c26bf113293aadb8a82ebd45cab7b0f796ceae49df22cd93bc7a533d80a14b83a9a8d906271ddaf49713f6f1dc18051b8122d22bf1e04e662ebdf727c4555260f9a4371e94f180d18ce67c8db905779a5c9f3ba74c22b4c7ea3f05f71ce77c73d7db534a63d3d9a76a03e6d5969f2204b4b9680411c75579db94ca7194fcee015184dd5c6b2b4b20b94fe1ee32907a1bb9538536c88ab68e2d3b2e64c1b1f06e3994076bd3a6223d55b1c7e53c3298e76cb2971395686f60ffc4275d918bbadd34d1c3f53b1c7707f75ca03f980ff3b2953c53b16e9aca67b9c9da166e0fe9fa2a275726e5763affb2aa0d3911231dd373a834474e391c74ea62970ff4f043d2ac45548fa9e0c32d6ecbaacf6bb551d7831ed0f6a63a32d03f4d5e996d89b1))
(pk 8 24 0x17f4dca58fc1a0acb94e1ba1ccbaf34b13c4a2399464c146fd06c61717e1726e13c18a394550fe290a553b8761b84c3ad7b2b15c183b728b27e938a58936136bc4e8b0de4c6555b70f5de57bf69ee96e1edd1d5c875953e5b98e7c13753bc7727da469bb65c7a01dffb8767c069b65c863b292bbd673d391db4398acb8241f235d348127a1fcfd2edcd8cbfb91c83fdbe5aa86e44d39188cf49b87099a79f26fd6c5136c75e3bf3a5507a774589d9b282a198b3eda95d953f84ee89b3d5b65970cf9e24e757ac88a6db1d9a72abd6ecb294ab843e07dcc62dc2735d1d0dc032a876011eb6a8707cceb9e3825d87596751d43a07606e336cbaaae437156dcb6c40b87c1b98c104d6d44730e5bd3838871a6e7832ea959637721e0e33ef9f1ca353))))
(br 103
(pk 0 0 0x0)
(br 175
(pk 9 30 0xa500151da779edac4f5acba394aceafd5c758f8af7f102caceea8c6bac61cbae4c7205496e2133a575ba56b210c5afe8f3115e1d4e02eb67b2dcdac98ec4b63b9dfce722bdfd063dcec99d9f574d3528a76229d0600db14af61683ae95dc86898c4539d4d12ac856d7e9063b84cf6f3250a5d51763695a76387f1d62d1ebf7dd75ced5438a58d949462ddce842bdb4ec675c70d5f8950e8332a9cfc3af3ed45ddd5119eaf1987293db5487f2a757a3bafe224695629e38d333b7674e3db3d8834ae265df332e588c47aacb6d00a9d49431368d7eaeb73db912926d386bccf6231333adc374900b2cf7cb8741a721d9744d1f491831ef4365804f769d4447dd65d058e53ac7185ae477117989d1cc1017ca69a4bb132f653a66546511472e55b2d258eea1042e23ecabac85a4aec91a1ed418946d939bfbd67b79a0c50aeb1ab9484c5abba732c90af25188cb4fc04f6dd1a73f98928c7ef602517d9419ced5da8bb8e1a216d5e6256532f38edb27)
(pk 9 36 0x95889b5bb739632db18ca6ebf2dd483b77c51e4d1f492c89bd5aae5394326e3a6233f451da60b84ee9368fd26fee394d90937d6ae77646ee8227ec10999d1b2f6904741d00e090287f7641765c4293e265591057f2067eb2d9720dce8f43bf24ed455d78aaf1691c8815fd1f065dadc1dd028d7e836cb693109e7a3751741d1fc8134881f59ab699655517074d9da9a0b9288ce7184dc24854437755239051f63b1a7f11d0d8ab88290305eb73b2e0fbec47653813aa14d2625305c55e0c10df97e3b2911c53a051853b9ec8815cef170692e0fbd6756bcd28f11d0b3e10677c7f4f9f47a0965204ea691d32ea21b8d7b499d1f0dd3eb741c641dac383a4143cdb2efb05daabf0fd5c8bb67dd48c5643708e32da05962394c595108b97b89bdd1a4fbb18742afcba1fb1572d88d4c7ce0dd4bbab21edc53253e43e30436dee311b882baaf9459512fd4e04a7eb2d6e13312dd4d8c3a9f3dca38fa7))))))))
(br 143
(br 125
(br 154
(pk 9 29 0x6d40bc58d1b35e6a8763d6e77bcbc518aa4a0fbb6e8489587f6e55bbc028db154eaf4a8ba4a1706a1c56184a37c39e8f155434efa482e1f08107e7d058deb2212af5256ed27221c7b3f6c094791dd83d6f67d54d25300a4b191e3af2b634e287e17391548bc5965eb383ebb4190af15383f5eb9c8abaf5554f23c3e559033ef500abd791ea2daa522e84957ac1d1323f7605efc278d91e834d8175db623edd8e08558f7221ee9156c55720bebcf16929fa45be929d1f47ae85768946e17b7ec500a1ded5d8241d414fc782ece9493f0e0d4f03b7eceadda4bd13a4f43bbc2fc2e8fc91687250a517a440fa9744e34eb543ba5e576a711f371ad49d4e6900a22f52906a783556d55ff88bddab745c4eaede4175b0faef3f2a10d4ebf4ce9b8e9a6d0a7793d8a5fa3f79b75b349476adf700a7d1105cde1f0f)
(br 110
(pk 7 20 0x5380dc61e6943f173a1c8cb9fa4e9526f149ab9bbd58eaa552a99157a536bf3bc814a77399e15ba1fd173797deb262a97fd643a2c6a679bcd25f5b391bc3d8d1911ed50c559329d14bad3)
(pk 9 29 0x250b9a272936e77bd66916cf4a6e9a61298cb43c271e795badc10cb531f5b033176396f54e4bbe8a13418ef96d7f5d5f1e9f9e3684c7a5f0c8195bb4ad88e724a453d6b72fbbbb1b1d267c35078d6beb74d6de4dc8fba5e4de715ff39cb19f46ad7d6fea0ea316a041e0e8e681114539d372071c479cc121d33eba47e95afd2db7d6a3bca9f720ad3888157a557e39464513fb4b440b253736d08df6c4286934092b152054206377c77388c09b7479ccfa72c727119c82aefda734dd7ee9e4dacb9c56cde815f888ee7363b5a83feb0d65fa3b80f6b1db9f7f57d9c96e3988e95e5824558debd25bdb31a30e7cf7fe2aa47bcf887aeb6a00cd8348141afc5f87e5c54749ee397c5d1a4d4f41f3997ed87ab6ab31df79f0331f354babf73a2cdcc6790151cba8c9028f8ddd4f9e74849d30c8f225d6f218beba8e48b7d529889ac1f2f9bd05c9e2e7496bc4438c1b75b3900d1949062eefca44f74e72a19e148de57cbb79491dc029ca36f5906bf83e8f07888473f374088323ebb3fd2aa464e7861fca60c824a3888d4d6693986e4372cba0a2e4a097c5d278aa91c9b3496e02a787)))
(br 160
(br 161
(pk 7 25 0x9b0eb5e2ac28fa3c022dd3ab94c29f4ecef95d91f7a8b338e7249b3bdebce20ce68b795b2bb47ca60933a3e1c17799e4575a876ac7e1855cb267b54d2bf9ce9a8b13dbc53f9b9cbf2af55d94ba4c10e77e4d8050f20bec7a3f0d8f37bd453c96aba4e46e03ca984a70e9ded7956e7279a72e1f584ef4cbcdea1baf8b4e57a1b95d0e016d25)
(br 121
(br 162
(pk 8 23 0x20a37d906cb5d8057f65cce8d9178cfa0ec748f1ad515d693d8d0f0477cef948cb5a44551b33a73b2a56d59143a71f9712db88ff311d0e52cbd34c64f79805f61daec3a52ea6906ab0b48b92dc65e571e0f8ef3f1f5477aa2cbc3f15e3f7e15de7a4ca44a2f27dfbcd1b1031e415376b98343fcb9b677ce057e4ef89df22b4bf0f20a3575344f558bc1abf65fcf36a7e1b54e7253cf6d2ff2e47a3f34389ebf524e33a4a451cf9db711d7e2a1be4cbbccab4f9496ef2357ef534df7204470ec9)
(pk 9 31 0x27c77895c7b48ee5a0dda43bd4d36ad26bf1792997cc8fea806090ef329cb648d44977a1cd15fb68765b043af3c92e6a33e964397b2ceee8cab00b19b74e4f5718da5e6e8e8b9563531ab805b52619e48f2517b911e012d29a7ce47bb8ee8d83ecabf8f7b68ef0983f65b8cef923f3a25b70e99c25d5a346dea4f1df961279720fcbc051e6dd3e7d7a9cad32ff6479e9e74b20df88cdbc923cd247979de6a5b812d23d38868d5eafb27f9e699430c44f9956c204eae8f62a7c7712a4a2c1f6d349cc1221ef636961d8053e92fb65cd2da993930b9879a363586254f9e724360bd532b7391b8e449a79f4196a8051e525723e1c7a5bb90ef1becce41612ffd4c742bb18c857f4cf92dc6e2bede9042ae1a2aa6a3e35265a457d5276521830d6df30fde69e14c1df50b5455e62f1a8cd5a853252431ac27994f0e1297e8a8df24309d61314f48cef0096df942509f8d402536d16c79123db49e61f53693b7fa9fd4d13a4c7a571a8bcce521d97ff6f2bb29805168750bcc4aab0f))
(br 193
(br 97
(pk 8 29 0x14d14e6f119869a3bc2e238f09696d5bf7727d543c8f3f1bf9c8f4f5f93e0305971978f5a4f8dc57799840520f491eab08f0946d227c2e012365cab204aac51ebec138c55722df1ebc5316e68aa83bb649f3ddc3f52e2aed1dd9d79c116a05171571e724f8dc47e9d9d5b9854e29e5dcc2ac8953bab4dde48268e72d7b2e12a264b8253c0be4f3d5a4d225c74597a6812626cc97014d3955023f0aa3d3ebece63cf02b5ea96795bc7c8dcdc3d3ebc9033be46f2e3f1dc5365d7e9c9e051f8ef4d0225e3c0523dbd1455bbc34c6ee15f97906483446b45e2d392527b4ef30dc1e735f)
(br 57
(pk 8 30 0xd2cf23527d02bf009054e43abb2e5596cb9888a723da1a86adcab2bb49a72f0f0343cd30cb487c60d65c5746f2da732ad8c02f98a7921fbca3cfa9fcf38d24811b8a74f03cb40f2d357903edefe1afa8051fc127ff2a96a753a64186b7f3459653aec12d78886ecbadcce43cf94dda5a9b83c81e918c37a5c905e68f2ac695a06ce444e686e90dc94ce9182d52b8ff29f05c777a821f21e179691df9e5cc0795e0912ac7dafe6b258409f9d9df542a2cae4f4dc573940a1de6479796e2f1385f9d7dd3ee8ed79bfc91f00a20cfefc9f4393de61fe5d1e52bb734955)
(br 65
(pk 8 28 0x3b096febb14e873795e3d4d1f97a6e1a1851afd121df274b430bd69a5c9c10d67db402558179a8fc77675852402bf91ed2e46147911842e20a3b706e9c23f4eae92371853ce611636574c8e76ec53793dab21a9cb7ce817591287722bce3cb7f5115840b914b7bf59d7af90fdb5561e0bd842f0f5f0fcef34e31140f40b9c12f9d350ebf91e7e4dde60297cf37317c41938f2acb4e607a05cfe45590e7f7e2fc955)
(pk 8 25 0x49763352d0d7eeda4f69d52d242f551ab6e27e32d3471e7ee5f1e2aba5cce92dd5504fb9a94ec3693ab2fc77fdd8cb40278145e8c399dc457ebc9f8c7e62bf90b85ee97da49c8dc228f6288c681e73551a3a4b55ce690af8fccceebd19509e77e9c9a73f8206a3cee52c2508fbce3d048052b54972947a565fe77a41ddd23f6757f6293d6e559cab8f441468f615390d7f2b95434538d41a7bd20dd8c7a1b24e326438a5277ee96349530695456bd31623255afc3fa15715f4e925207b49cc73721b8ab8ca71f7a5025fd304e2fb5fdb5169f1f94a49a4b4373914a790246d394d8a5fb096a17e6f28ebf5ce53984b3049353184b5214c9e1205a72ffcc8c8df28a184bce4b5ea250bc8a252d07ae11eab649cd54375f))))
(br 97
(br 225
(pk 9 28 0xaa5f379df6e3be3c5ff53d7cbee5bb93eed23491c82e64086ec6231a53f0c8921a9d8cfb1e03628a82ef5821df1e3bb4b07df71e88eaa34b9926be0363d971e824a677085a4be0b88e03bf89f555598efc5540fa62b8d3c1f4fecc655b2e40a7fa42f2329c9469cc33e670ddb45e733d54ee90f39ca74f118039596afdb5e447cfa36a8364a2c92af040f349e81e07abfd9ebaf15df6c6ceb6a493cd2e643438f7cc2f1ee58424a7aaf9e7d23eb554223f51f46a1a1d7e92559773e1dd3d540761f2b9783cf5e915feca75f855e98d8dea13b91b5f19d56692de4b0c7c1dce6aac66905da70695d16d79166e5bc905f041edbea1ea36697d9f78fa45baae5c5501f5523689477da729e288e6f5f26ea7104811ae9348d21e46ce94f3e2f91e8dc8348cae4a6745baaf2e224ab1dda46f720f2f8779bafc21f5612fc2d409694dce9bf39c12ad7a7ae297d3f562b88c4767537019f58425f32047a33c7c2ffb5f84bea86e93996e696968fb3afb0d4311cfb5e3bfd49bf48f4e67215e3da591f0e731de34029e5c91f3d2f5f88d6c1118086e05d7c06a3f347ed1caac0d79b5efb0ecfabf437a969ce097e48d274bcdaf2fc717)
(pk 8 21 0x461729a087714edd9d0ddb43cdef51e80ba997804daab63391e6556339e92adb4c6a623b159d37b98bfdb9cc471283e07ed8f00fb98be3dd20bd375fd7e8d1dc554ddcf2609b722e8f678e90bdf81f6f14745f215c3742b54a68d8bc3d7e8b956e96341392fcd3c78d40893b71dc39cfaac903e0ef043bb7b2f1e55a4ae12dc9d7ee9690b7679cee3cf240a1cac5bb4e742369612dee11e4859d27902de0780a7d5fa087be824b76f009ca9a33f2e674903c6e698f0e776e5a9dc5b87a0b181e8c2e3151b2eb71bc3ece94e4f5f3cc4f1a2ff381ea75fa2fea026dd1b6280d0ee714e9f69390ee53afa1bd57e1bbcc9400b3ac69f697a86e40ebc45b5fea5554b5b8f5535fb5f1b1543e3f39204d25eef))
(pk 7 27 0xf3225a3d29b6b4e252349628bf479086bcc5e8d9d7a8de4a863d0eeb64b80477910bc6e088dfa47e2d4f1f74e34a4be3823bc13c252d44e7d2d37b3b1e770e91b1ef3ea49bf22925e36799b0ee4f1395d7eb3af311f96ac8f3f17914b58d1b5fc115b75533af53d51e5bf75f0c256a729b629062741f31f94977914772d1ded23bd18fc4e744f26973e7)))))
(br 165
(br 151
(pk 8 25 0x1bfee49225533872b786c371423712e0051928721bbbd712e73b2d37af0352c731e3bd4ce60f4692bc50371754bfab97f225fd4d86df71fa28443cbf94c1f65db4aec363f048bcef2d0dc4a0f1b24383467e72529de6bb7a924ce5e730786e3a4ace4216f4786e33ad315fdcb1d1f0e96aed37438f434d2d3e8dc9024bc8ddb4611e8c949c9b806190fcc721bb17d40d932ad3e6f0ef682772da5af3497aa983cf51cf174e0feda7e50ab2e2ba7ad855256179b4e099fe8695a9dec739e1da7278fd9723e6e9329e7d7f2d5da319730a6f3e0f5db6a6779a98d3997d417298d2d5b5ea64a41aded53ce6e7269f6a5767454a7da0e94e4dd)
(br 115
(pk 9 26 0x29dc83c084f5e0e97a3cdaef5d90ace0d87f7439276ef32786d39179c516d555509cf17233eb0764bcc694cb72aa487423dab936ab51f613cc72c30d8e47d3f285e62ebc3a828041249392aad5ddb035543ab61e1b96e27db1afcab7c5d385361435e6bb3933aa8357bc628d5d338b3acbb579d0ebb2cbcd1812a31a73b49e0d6dd388db41b3e0d6127b6a1d9c9c72867b9cb5276ce9bc9ef3078a53e56a4f33b04a84de1adaa3ec2a634e43f33cd4c370ecdb298ace6f5bc927f9c5e921d33aec12c7551e8aab2d38929f5b738dcace925845579b294f8a7fa3b185c892c2a669d3ccaa133deb29c5836f5df744f0a777a4bfdd6c8936bb09a199c5a0ef73366ac2223bc74876d00b2f2e6d0f03cba6ba763974e54e2a81a436da72eed4f1ebba5579e52ecb0783e1d1133a0a5ddbe68f34e3707)
(br 95
(pk 5 12 0x4e92e5078d11a9a193c957f5b07a1ca6f5cd95da70d95d11)
(br 97
(pk 9 25 0xe43f550dd8e2f0054d4f8683b128051b2373eaa538e96c2f29d1b1d07587ccceb6a9bb54061a8db9e1c9f495b46c374e5d23caaf3c551c3e839ccded783a6f39ad17ae9a69e3683b136db8d5930e9894062d54d95c252e51dce08977dc51d5b9e053bbaa5a36628c1d27919245ecb0195a804e7e68b0d28eda62b746c1ea6f23916e55254646f685e736c3caaa256e67851ab5745f4b1541b094aa7a22404559b8ab866dba8718b5e2f39add1b07ae91a794e1793d0f3e07555e4cebb24baa61ca3db51e92a49f56e2349530756f148fba47ab91e0e154f22f37610740f8f1bed9f56fa7210f02b12393eb653a3d7f27c1d4f7269c6e3797bc89e876e47adc4a8c5ddd2b50d04b6bc83d7f17a36b75313d888e315d0745ecbbcadcf2c40a5cdd8eaa860e878374e69c3a7a4917db29ad38384a470aa2d4ca6aec3b7fa15670fcbc7a399f24de6490b0c076f47cf21d0107ad85e4775849e42ef)
(pk 8 25 0xde1ac255128e88e309cd1e0fe58a67afd114e5263cd34388e47839ddfc812b4375b09dc5ce98b0c6140a79818c55729ca60f6d0d0fe275ab0dd322122be87e274cf4f15ab3a47cd93d52cfa1d2af399d296ac4a930d5fa532379b0d89d21ac8b29ee728f742aa7ee977cc2612849841299f377f1f84a1e0d9212b9097c88db8b69e0ba6e6104afec7129fe81fca183cfabde40af5bcd888a0748c94c56e45f239495311432057980ce74f8d87a0723f3ba7)))))
(br 115
(br 180
(pk 9 29 0x34e9e05efdf64672cbbcbee9349ca0c85a81b1ea857ef3aa251e278a3829abe4cf3eb9ce7653493d655fa298ead88b141db7205425223d39a59075e928b5fbcfd508d0544a84a6524b75f6112b74ddd8f196d9f5995741c371027d5fbcadcb9365e37e8812a11b6070f24cfaf38e0e83a17c65b1ab1f3b997cb56b745caa03e3be584bb5e69e1432e9efd63a3c744acb15718f79792b50a3c4a6bcbd8e9313a2de5a5a14a5969f63350891f8db5041f6bdf607e9154ba5e071dd3ee42aac1a8e2748ce40db6abf233ce3b89cd333d0d1f69d3c6847f884de6ddaf437dd1f1e8d45e1d1e4750db55b2fdf5b9d1eff447dba6f5e03f6e1e4da9e08350bbd67905dced78d4bd8a1a87a3e7ccf39c886a22e4353c8e8396e2f1e8d4b7f20f478893b7881fa404dbb3a67b9ca77ac1979478bc7a22137dba40e0fcb91e1d4133df75c2723d3c66c83d2070788aa8b746fb4f97ec103a4c857374bbe47fc954e58aba4335bf61)
(br 200
(pk 9 29 0x1e6aa8603adbdf4b8558f497895527aa5e07820dd250643b771e527567f0ab54059615da6dd6a3ceaa1d74420165b6b568fa4c3245d0cf6077ced967df1e61d2f958f66f8b21d485e4949a1dd03e9cd3b6b2e8b3dde83b1551f037aa0c9494c4094c93564cbb7a3c755ed18863df4c3b4f3e0f3f4f7444de277907c386e9f351ed4e4f21944b8a6b2e1213478e991b5ab3a0f68c33044ee732e0e3da99a63ddff9a7c86d7ba4170380d75a7232aa7b560ef195e89d172db7afccefb7dc194920c350bc90819496d21dd20f491bca9c5bd3b880d5bd84dbc650d3df75e99c37495f8740e4627c7ae9c5e5ab164322e032f1ec3d1e1d2987bf34603909bba7d172794daa4c8ca84a186f3ca67817cb9971d14fa1ccf179dee72909955ec8bebc499e9f3b3a9913af653e4cb243d87a050f7053286212962a6c7b3bd3ee943b7698f68267b56c54323e4fdc2fbf2dd36537489d07b2e44f14923350748c3ee4a6cbcaacb9ce529e538a50e8c8254ee1df56156f7fdc4ed9ec5ba0e8d5cfb9df6f23d4e9b2e1d09b5f95f71ec8bcd0e11bf2908aa9051aedb61)
(br 195
(br 122
(pk 7 26 0x1040cbc865645e0a1fccbf723d57ddfe049d4157bd3fe51b3c9e9259e0eeb54d8c545d97b7f13cfacef12b7900b2e1db71ebd6d6ad79de53d241ba3bb9de1e0872a9c779a8213dbcca437cae93b01ae9f385365057add277e50bc3fcffa4ac8d3cb72ac31113ce73a6ecf949368ce723f34911b97929cee7907)
(br 112
(pk 7 24 0x23208ed9753596fb19e1ae4bcf5a37b6b513a8da6c46810073a6d7782f1be25d8710a1a8bdba4d1f4346cefe722e876d50c7455215184cce8fae9b540642e1b67402726fbd13e8ce78711009bd42e94983d0ca73b8a71b81c1d35)
(br 159
(pk 4 10 0x2dc74023bd2679bc0e1ba7d25ce4f)
(br 157
(pk 7 26 0x6834fad32fca40a523d6b50bd6e83e62217f89de391d47cc74187a011dd05e4428b99722f3f9cd565866bf69e4e72f8705ebd7b4124bf93900b6b5e77888eff721d0a9fcd1ceeef594cef79efb0088b686adc830f20803f106dd6320504c777aa9cfe41b1f3cf0f3939e1e7c9f5dc10be60bda9cf318ce632f5a2e860f7b29c5e9e07)
(pk 9 30 0x69c5f74275eb1c02f62e87eb5ff4eee6372e749796bcbd13a1c771a38ef36bc33dde724bc97906a09563aaa35f75e36e1784393dd0e889ddd8de3aaf292b7cb810dbe5c1e1b97769d05de6d31cd3a06ea499d3bbc9ded7fac49e70d9f32e0e5393c799fdf3465587de24f1a7af33cf3fb6d43009de6d00d6e779cbd8e512d57d8efd7a36aa20aa898ab8deb1e9047477a2ee8d5ffb056ecb33b54d13476bc7a72fb09b2ef146de65ef3c02a63d6f25e1d5d279de01538ef15a9def6f30099d17496365c061d0be1bec2653a377a2565ef3a7208b71aaa771de3bb184f77ed2984de2f582efb118eb5f8a1e7673043a37082364ad4a5f1364c517c977953a6733c0c85d6ebc0b186e7771eda3bd62add14c29fd34f6aaf5f61567c6bbc7b23933cc0bbd6bd3bd8c371b1b1dec5378f474bb8f6027dc9e3da9c028da74cbb904bd8e1d861e4113ee83e5)))))
(pk 9 31 0x3290c8ed855c13563d98fde979416a9d2f35588c2e497b6c52dbbca7ca1a3a32a92db87449ef365de4ab29c7424c655facc6b7ce5b9ede64f2207bcc6e02f6ec655bd61dd798a0e725b9265128536dd7a5527cc3a62df733d9d2a1d2367d17423b957fa676748333d7e1d8f4444b971023a49ea9fec91a5c81bf4de27cefce1dc9ca1bd295532af6f770549f9589d7a52d5026dd055f89481557ac7a1b9cdb0ad43bef58f4a69d3415350529749738341e672971e81b3dea9489c3abdd381926e483c0ebc376539b6d2c1e228a5bd60e1544a69f5e6529b544ad7dfa34de1546a057ad2d8ca469e0f983b24b76bdecd397e8d6579a6c6973baf772937adc3c1b6d18f4c3c37113903a9cfb9ab0d7708cfde3bbcc250500a0b9c57e38c3396bc8b5e9debf4338b9d9755099a669c7b6c03c263269a983a8cd783a7dd))))
(br 110
(br 180
(pk 9 26 0xae3a47b4ba412da4de083da70d20f6caabf5b9566d6d166f63a3c4e932188ac2f589d1e6fce9372b1f857bf1d33a575b8d56c8316a2747f49a63494e8f07ba30b9c3e157a56cd269ac829c3f4e1be6eaa7277631849b9ca7ccfbf2e9dcde1ee9c532a1dc3e5d699a76a09d2c83ee92a2983bd61d6333c69a706e52d1672222f63b184e3e9fb1aa97e823d4648c3b639558ed8436a48b39070fe4fe5509d4bfd0aa078c93865b727fa3f8e79cb65547a0838765393f94fa75726e47a3038bce51908e32563be3a98e7031cc995462dfd492652e74629530262e9f61f12dd7ec7078bcd36744e8f07dd206c5d1945f396e27c1bc67f4120f3561f5d0763caa869b8bbed34c7723823e8e4760e1c87cd2ba9b8eec4070841d7dbf6f11682357e638f81c3b378e58537532fd0c1f65db4e4620ea700d9091a6e68e273797ebb81d1e574fec7d3e5)
(br 190
(br 97
(pk 9 31 0x4648f275fe8b5a68abc42adb80a6937b14b745c4e38b7a2bd804d300d9d5b4a3ef138bdafeba3bb104af56457b429bba6ebfd35a58394d7de6f34c7603d141b1ec7e51c4edf8abb6574314b806aa075eb2ceee9d37fa1dad81f86bfa7c453f232aee434a3e9a9f5d0e8aa771cab8abe784dd2711ee19bc020e8393f6f9cd5884c4bba3651c02bf2ba6ef4c038e8ee62225c5bbd83e3b9a68dafcae9bd3659b22ae29de38a98f4ab0ba559c0a6ef7ab9f1edbcd39701ed21d18dd0f7e2dd2bf4dce3ab55084558b5831ea6e715eb91555c71863478b10b8ab37f9874eac3a578f39efc22f48757e571caaada9b36e014334cbfb1005de299edaf4fb48497bf1d6fc6055ec3c57c546c9f8f3497b4d2ee0d031cefc8f5d00a18393e7b38e5c878f4e3ef479f57e458e84c8af6c55fc7af32b9c869389a6bf5d9f52b47dec8a3de9fc7a9f0ec3b040ed78c42e2a015388f94f7e31b4c7bc56c7e0e85c297ba0b9f776bd7f6283de63de9fd7ab6d2d8d88045d7b55152b9e68f1a4fa9834eed3a3)
(pk 8 24 0x1bcd2860faef98a3e53517f14581fab3923d48aaf1bf6bc6f674a99d53854a7590abe3d2536d82e6741f49854936d4fb1603155ed9d03d264e7a6d1d1f03e182ebf29fc43ba904e95591eda445498aa3e86bace89c0f5259357ad7a4fcce834b27ecb9151e6f5d74bcca70734e2a29cfdd2da86b3c03db749bd1eda9f5ad4552745b3abf3494ef3e72d853b9ba1a5e27382590d5d622ebc69a539dcc5c67de1a590194e1e11e9137828c34bc9884d580b1ada77dceba5de96bc0765d157a3775dd377de499dcde52595557))
(br 161
(pk 4 7 0x5769bb07c3f1d5e98b2ef1)
(br 121
(pk 7 20 0x3969d376569230e8d2ae22e90789c4627723b8c3368665f308f4f3782414dd3ecbbcf5515d484e87f10b56c533a7d652c4ef4c73c5574cb9c7f813f22e5a8ae0f4ad3ef4f1c47970efe6c72622de704a6693981f8c27e93a79ce9721f92737553cf49cc8d0241e29a379e9f09960d540484edc538795728ab7643739d24e2304a445ede6e30b2e460fc57b)
(pk 9 38 0x7989581d2a9152b828b513aa39f53eabab45099189d13a2ce61cf568236495ebc559f3561e225d0c3fd398e51559e1f5e7ab4340a31f4e1b2d7bd6ba61312aa7d8ce51745c39a7ce9a7778e54b9c65d8cd5997c6f3ce4892971dca77a1ca50c216f739891ab521e36f6228040903f0900a77a36c71d829f3bbbcf07c8ccf2937bd9c98ed473bdcd9d272d7a7d76468b3bc1f6751b31434d9bef4ca9bab886125d1b7b1ef13acb2f5347ae7391d82cba6de78d48cae6201539a6344c274a56425c7f4c29fce64bb4ebc0a36bb1e92b1d738053e86e9ca6f82309ec4cd7ab9feb9da624bb1bf83de5829f0995d9d01afeef0c5eee93e8146a34cbd1fbda365da439309756e53af021d739ddc8e0a7cab97140795c12c640bd3262b93eaa44451095d8a778e97395f2dd638d41eda90dc4d379e2241620ea31c5542d6f40125abd9a58ae943cabde40a77a650f166531112aa3f370cbd36e460f46c4edab3d369337997cc6883959d3444412bfb2ee92aa5629e6ef30ec1e0d434d88cae44afe873765d7601399a74e0ef656255233c28704aec22e9195a99d83ef5b9e0b3a1d4391445bc41a914e617493b34a2d3e679c8fcaf2677)))))
(br 171
(pk 6 18 0x5bbf95cce828f112a6c720c77daafb069448d5201f1ecdcd24dd4fc74e8b29c1ad39a6143bb69a576184ae482e3)
(pk 9 28 0x2044a3f4caebd73f9bc7812e8a71e0f9e78ebc8d5ce6f24edc12dff2c44c12df28fefd8d24d1985025baaee44dabafda465579202f3fa48d5f6cb1fe9623c47bec9dfdce4de32399f936bf77703d74bfafd12ad49d3d2ccbafce5f78289ba248493ce81fa9673902b6a964a1c8fdd2736b50ec7b2b4b959b48aa422250fe415dce76455b4d9a6bfb7cbbcf5fa6ce4261d7db1d75254d21c642552da4ac8123f2692a97fe84be4bfd2c8efafd2704692678f95d290fe5fa4a7d42cc8cb7e7a738a6eb7aa83777d63ffa53af3b0ebcf33addf67fa4a2212c33780df380365c8c92aa91e817d9fb6a36aaa9391d83a36eb8404c134ba25f612912edb089e9bc2f41490e9bd6d7eafd033e3ee4a9cbf874e46a52e6f6aa0a2f74aa5add0a531ea09a7182edb9b8b61e65b9df80a3b9a52b174ee1db726e4dd02538ee694946e726ede4dfc803e1e3609023d34b54a7ca027c575940f03fc6dc3a73348d5bb91f1eb2329afe6dcba040b876bbf60f87994b530fd22829f73665f2e70e9cc57354934c78861e5703c051eb9cdeb70e8dc4081e8395e59dc7a7)))))))
(br 136
(br 125
(br 134
(pk 9 31 0x1abfc07f54ef1dc5d9af39ccf2bfc48efb71cd4b97cbbff06aed0cfe9ffeb3997c3a66f00825067a9754ad22e9e1a836dd892ff899d3d7fd894973a1c76db1c1a0d29abbaa228b80d6ec7eb4bb6c668ef7d8e8f93d182b17ec90dd4e72363a6e860113a2e3ba88271eb55b48bdbf126f0e7d26efba88a247edd69e2c73999efb9e24e7e1a89ca47f0b545056cee0748dab376950cd30d48f3a1d9f50e3ba29192904a1d7e9f5ecb6352a22b1cb4771b4af89451f16a996df58d3cf50fe2ab858eff7dc8f40a2f749b8ee7d4aca6529313a32f7cb7870ec4f7b26e8cffb6fb2d865b58fb20d5f82ebf5e7a840d9158df67b284a944bb9f4ddd172d47fc9e25abe1e3ba9a1d237dceb0ecb7d50f2f9d576daba66abd3583b600f561806863f93e7bcb6f0bdf0089b9ec7df66d7b22ece9e122a1bb20cb7703d7701f3723413d944358e9e6aa096a988beac922ed593132fcf69b83ed280c35153ea6eff2792b509f504a6b72780ee97cf63db1a35209ede2abf525a3f832152d678562e1a97d771c75e71dc7b233aadbed27b229afd4521b1cf73e49f2a5)
(br 110
(pk 8 30 0x10c8775d9789f9ff2b0fec18ebe988b3faef9029a6034128e2a469f45c7234cf18e7e455c4ba4bbd6ffd2db2370e5131bd84659d7b5f8f6a4061d22f1c770759e7e45c69eae6e7de1cd58d0f21c229f937e97b0d2f8eec73ac7cf545b3a8fa1cd35f94cf7ce2991b7873db861bc3dd245397b7a6d2873977b675866889da98e4f5a53df7b34753505ab52433db88fa061ca2d1e3dc60907804de213894c6afbbfc8b1de197f1cc62fe3b7717cf609ba80d7e9f4107cdc06d8e8c7b22a2dcec743399696f8e3ea5)
(pk 9 40 0x4b7407a3069edf23f36a2bda2c3d891effdce731dca6af8bf249ba8924d63207e3bed7f24db13e4575f6925f7f9e81d63944ce5f225fe23add19f024f9ec120fd08925cb04a7b9f7bea18ef81eab0fbb44b6045376a0e96931251895a587b1904a4dbb93ebb0c68c775008d5266ee032994596674132db51b55254d52694ff1a929cd1e0f6d07ca2d5c634a3a8d494a6a12886c32972efd84b7f6a9bd96a684a8c470402e43f63a4ad08e2dbf574d86c444742237d2eee73988d7ca1bf81b11cdde99440292129a94c12c67563c7c3518dec3c3a513188e511a9cc776243b3fabb9f31b92f9d4025a1c8d402ea82674e71d22afce7751f7ba54e78f28e3251f797079ee3e1e83c6a3068b2fa3e6f2dc71f735930e2320f437b11d891dd6e7328b2d24e46ac75b2dcf8043b4984aea5a2603c0ecd4121d2fedc510e929173e5ffac47793d974ba6bf7c70ecb6d208de918c2537dd75638eee96a83cbe52e1d0d7c48a5aa5)))
(br 115
(br 122
(br 158
(pk 8 18 0x75a9650fe2111f211eea8426a1080c60f9c93302f323e8bb797e29b7344f3d2ceb1099e6f86413544c7aff79adddf1497d4d00918d4de863b1ca090e74d560d6dc38ab39d49521aefaec8ce4a6fb83de875580ce484bb812e41522910dfa784a3fb059727bee39227dca8e4d2e77088774b23cf4526a1dd6f24236ca69cef36eba921d14d4a355f3544af26f152901a19f74f1ae244f0d5f5e524528d26f4c123794dd11ea9054c04c9e5c5e04a89ce532bff19)
(br 154
(pk 7 22 0x4757072bd66784b9de79bdf65bb2c830edaf79e559beec02623fd5da9baa250d460059d4441f26722483ba20db827fcbb1316f76547a5b988037613078f4ab29aea9a5dc7d7c2f18c172232b743b838f0895d9fd581110f7394b044602723d9f0e0e3c84a662cb9063d7f9453ef7c26725f4f)
(pk 9 32 0x4ae71afdd7525c8e54d6d7600ad5df094433ef243593789e011162576a50e47ea8b406190b7dfbf0d57f1f14d019305ea6221216b949a3ecbff04f7fb98ca4d3e5abb65899965f7f8b404544a629f671ca7de98326f157f84c12931a0f01e633670660460c9f698326f0c6ec3a6f5b832a6011eb5e3fa5ba1c4a1e078d065af009a5b118c5d685a8bdb953d7249f32cce5e7716aeadc3bfe534b45fcdf065b8eb2c32c16dc1e3b97995125bffa788f62e4278bd7e7777f98b9d1f65dd9fe948c0a77dfe62e72de3eb6dc11e3040f5ad79891255b4b4e99063d43534e46a0165c86553ff6417be5d17964a21d4e9a9aab7d804892e9f3b2c5f498d23e9fe67f86aec5dc993e5b28927f4b3470090842fe8343249aeeba60d036acf3cbe44219df11282227fd4fb28436e014792c645b21a89119215db9e4d7e5911019fd3ea7f06c1ab48ca48b4bea6b12302812e302bbe79dba5c9d9bba77dfea7f347251d849ad7fb957e1abbf7c118cbfd3bebf6ad26e21a673819fd37a4d6047f5bbc64e762fbe1aa40081b1aeab568f7be82e75f8321a93e638a7a3)))
(br 118
(pk 7 26 0xc6861da84facabfd530daddcf0e0f150c54619da06cfeb2df63e05f75813c3a7225423d6ac926a031a1a9741b2301c988d4473c329bfd344ce1308c6596f7d2b064341e55e388d2687822fc1abf0cc41f19f12874783dfe82658b89d28b2c8d8c7fea819790d3c1a86d2b77)
(br 134
(br 110
(pk 7 21 0x10c87c1b3a3d9f96a1b1adcbe5134729a3268a7f838733cf4d489c060794abacb1e99e012d638f93ee24389f876307977297ee73c133ce0da600c7c076c865b8c84c8c690c46f6a6ae99e16323e465c53fdb2ee1337704da3e5)
(br 106
(pk 8 23 0x2f8c54bb18357dba4098c74d16ad6ebf0d3f2e95354bcc7e9821bb03beb7ecc60c9296d2db1ffce2a2f0647f232a63ff55af5b99ec4988497e82bb82f7f42fc4968a9bcf65f0f01b5b17fac23c84b60f0ca4ae9494d6b54015f08e24de0b62e40aba990d34763ce7dc3a73979dc3bb12534db5e995b9bc34f654b025fa5ed783d053457eb7478a9ee1f06064d1313aa7d314ee62ff51)
(br 62
(pk 6 18 0x16b83465ceda7020f345aa1819fc40952e8fcd435038682465d319dc31fa9ada037b3890c86b4ba06823f4641e2a7193)
(br 50
(pk 6 14 0xfc21fa4121b7a69f5b28ce0cbdf3b0fe1908fde3586c6a4654a706c6db0c6978310db2afd133eee9977)
(pk 9 26 0x5db4c606e9bd98bfd1fb183d6cc48ab9cd114a6a3dff989aaa217c6ab726e9f6f3b079f715c70c43d55b0329b0450c3da79077fc1d462caf8b6bfe207c788fecd5431304319826980d3ecb33a0bef1ec65eb13a9df2dcfe302527149ed3ca884395dd0fe7107d892a084816d276996ad1f741ef2fa0451ed17b122dd89f8973e99c95819a6d2d26479dc4454b67cf1ec6415b68f46ca61d07c7a7b3bba74ca252e930c46be27ca5d328aa7df693da1fc4e01a188dbe75bdbcf8793b10dbef7d93e3eddb66d130eb5e67493291e245f51498431f16f12fb4df391982430788504bf1e33a08ce86065e2ea32fa19b4a9e85eda86c7831a0fe18f097eb836accf4c83fb2a85ab33da53f1f7e7619102097043b59b2fbb4ae97018e983a77bb832cd929afe044a5ba5c7c0908fc0fbf430193b5bc7c8f81986923d27606f9c2f32f128222d7919a5dbbfc5b3f29b1088793fa85020fc32cafa3ef211d332bef9cc090d48fbe0c1e4edce872613bfbca96c5bd2e9a3d79e52932768f9185eb77f903247f61c64a6975197ddb0328147c7a53383702262fbc575266a348fa4b4b2ee4ece04a6a68f5194980d054ab517)))))
(br 110
(pk 9 32 0x3287f73bfd324f88d912cbda947b01b8bbf3c21811edefc657e012d2102a990913a8dbfd7e5933c4e95bda8e5dc52b8860ce2ddc52adc4e965fe99139079e3e23f94e5a6652f8f43a3b9d4e4bb9c44e6eff72dc43958d1ebdef6f59763f84a593a65fb81ebeff4cafc0f67945e29fc7a1d3a977377f4c32824d34da365928bfdee2cca423d2347cb5e99c46a190c448d23b60fe7bfce7b13af58f5962960977d338945e2a43f3d8687e4ebd65933ca3a518c5f52bd88e7c86e41a91b6650f0d6f085174599e1abf33af6d2c38c714f196902c11c89ad97f1f21cff6dfdc5fbef0fef96fe990e2de0e3345192101b78472d32fca5ce758639cb20b1d18ab43019c47720a25f7bd35df47c1e6f1a464de03c2608f4528be3dce17915d2dcbe34768f426ba8c68c3052c797b911f4d38110813071945ef83)
(br 106
(pk 8 19 0x3fc12dd357fdd41f2faeca667464c6f66a89d795b0f1d4032439cbe3d7704b63507ad20b4a6f6acd5b7009aaa21907ad32ece12db91e44c7749f72077183cbc547731ada6ce4fe8f4777de08c6ed89313244797853c720c7a51437dc3dec7b7dc7739624bb2f0f8f7e3e755b2d0198aff060bf831a0071c3a81f38bcfe9483cd5c597d257e2dc4e5eff2eb12fbd82fc6675ee3e47c68c4ffb607dd82fff414fba83a772f8a7893830c8b73bf7177df4acbe0a5a49c886c4e68afdaa8f9d4359e4147cddcea015b1a96f90bef7a53f)
(br 180
(pk 3 4 0x11f3e04429203)
(br 200
(pk 4 7 0x1779ceb5b9c09a20f6d)
(br 165
(pk 6 25 0x86465974fe73b47948f7ed492ac6884c454255912cf6e6d623d07a8c69e24a6559de8f73c18ee3dff8b765ccfb4775347a72c48bee974d48c8ec0fc6ae495c1ba9b54d0f2943db601)
(pk 9 42 0x175d4bc023aed23e1e63351eda55b65738d589c705f1979e7f4263528a4a3d8c1e6700bfd9f3888c29bdc64e0d1b5d22d4d6e8f7be529fda5f06a74ce22c5232ef1199f231ab1b299ba10913bbc14989ccf31fcb29191d0f087d3738e7f2ca3df8888944e67706f4d8ed0bf2c21c4905bb91e19ca6c1da536550b2c5ef61d369ef6244ee78f93ea23b88e4926d8262b0c9f351a24db99ccf27f9d895b15ba613ef7b43a9fca2b635625f63ab12cece28fa8452c98b9b4da0bf83383dabf4fe9060be0b571ca234d6ecb47a3383ca5bd81383277b431a1d874a51dc6ac49d56d263da939c34947bc6064785341ed0fc7562632f4ca2015424a3ac904aeb8ce262783008c4691e8dc96c8f4faea327027292346a39d8aee24f63ae313f891aa9acba6daf0791a0a259620d9cf4b7093044e89ca2e77a6728fb1c3a3d431a41e0d1df32d1255b2f1e3da91dc6a0d2500ed8761127d7814e98894c8379ecb87b5e9fd2643702497a68948cf3b4b0edf6558f4cb906c43a2ac484d256c7739da012947fa5f8c3e35474f252e5339e2c775bba865d3565996da829fd97151a9c94d4255a4d171dc9402c65b344895bba84a0f65a885ea5ff)))))))))
(br 155
(br 137
(pk 9 29 0x174e62b8a779889eb43b0084fbf52a1722209e35421db90094abe349464d976383c0ed3e738fd45c22c200df96064c34ade4c119372670fc68ef521f8ec3f3edf8a53c1b8eae1c9a4cf0eca4061a69872caef529163d296114ef877915a3967d2c338c2e7158e63b48774d0888649949ca6bc968fd24937e7a8c14512b72d29462dcbb9c440607ea18c23b279571f188c7529f4623228fed046330e0553b38145b54daa57e0ca852692e4ce1db2ec707a98218f89c550d0eda8f250263bb2eba1d9f7f14f0ebed253e4f9ca8894546924b915e4c4a09460ec561cba1a47f2530db1472dd429b3914a64fc9a8876f23d314a7f6cbb694a4995db47a1e09147eed793e3ab75a4dda45455a4c5596b843ab77321de6e80f2bfd9a43aba8d93c1f2eed399b40d26b700b2c89d428ad27c8a30894d0f240bdb24d7c6d6ac458ef16255b5e8d8747a2460fb2b48b648f3d1db81f3e62b9856e81f0e0eec4e6ba4f4fdb2fd6e6d678f349b2537684c0f5a2149532de598a92ba3bd1ad98a88b4c5512247a7d115f1ba7)
(br 127
(pk 9 35 0x21c95b8f79127797843fe3fd2ddd632279377d7adaf491eb55e99d6a4bffb21b28847a539365afe27af926192299602a6b924ca4a6212513d0e3e4312832456504bfd26d8aeb4ce10d3d1f3bca60941a49bb9a44a8f2f9688a9afb65f690cea531d8ff9377d420f1949372cb415fe0327ab98be9bee2249493751ca4e6e69468b97da856cbef2a4395a3b47c7a8c22759f088bc0675e50eca5d1b414d35fa3b83e2acd1225ca655d974ddf71c95d3c44adc9e925594bb489ea613a2bf8a915c2f7374bf3508d7d9e5f951e8affe178788e7c57f278b28248a9f249edb3c9285e252dd4c47e4ceab806533d15cd29e1cf9ff756101d792f78914d2ca2acbfd8ae6adac703eeadc06011e9185ebe4dd3c936c5336c3ff0bccac77db54ce933ac3490373fa7)
(pk 9 28 0x1aaea9f7f884ce5abf8e4041eda06969a63c5376756ac7e798f89ccb6dfe8d16c70c28db7cc47d92fe528fc390e461a67186fe30cf9aa26349fbb2da8b1390e47e63563c90ef5b5b8d6758a53d51172aed6e5f45cfa6d273554b2c1a2601368da36daed6e670ec02afa717c77a303218dba7638d0094d3c65a253ee41ad38b589cbc82e5f479e87a5f795b804aec5f33cd420939a3cb5f66706a929b6a7c3b2ac0da19283d8c86aa53e55b56c7097cc9e0929ba8254669e7d0d76f339b2c02b7399310cbd7f0ec1273289c9a649b4d262fb2d099cd9d064fa017dce4ea4700fdbb126b5c84d1f1964d7f925fdf6348efd08e4a2ab344bfb65d926b74b1c88e3b06835a51e23a24bf96a19f46ab613150e84772022fe47127156924691286122d497317724e67cbfdb93c92f332c054c349a9e8e4d58bb4b5fab6109a8f50cab47c944629bf109abcacb5fd97378a654ae10bee9eea348aeef0f61f15d)))
(br 165
(br 137
(pk 8 35 0xae0626d1e53b707ca2734f5d5fdca3e3d1ec054d65d6cb41a2d543f1338328b4d94aebded3287b2107d32b84dea69f5e7a6e015b392d2dc4f829109f8a360d511ea31188fc58e8faea6e53399ed1613931ec7b87247b09e465a67dbe20111c9927374932e2f27c78f74e49ba8e597ee32944b6dc674633c90ab0bee750a91147175e1958a3369507cae15864a0bdec5ba3d7afecbae8e5cd365ab61bdca99ab8b356489e4692a4d79e89f8e21b092b7824cf4e9ae9cd36225dc548ceb7be0c9f51652d56bd4d5b1e99d7f491296ed10e4b689e8c0fbe99e6f24b9a7f5d0be6e5ab63dd391e8732008c30e4c1172d3a4ab8547d2f755282af17b1edccdb369ba1c831798ad968786746754383ce4a25307c677b4927)
(pk 9 30 0x4719eec02225ddfc36dd4d2aca6727318ad49145762201399d5248e5bb544d1b12547fd84212d22fff6c5a1d6dd856e19ff8e0dcb8b4ce40a784d345c027d3d94c267363bccea92543a309dc12adc36599c425223918dfce8769df77ad7f350f635614f5d0ddffc1d47f6ee4a06c46fa097a62dab822ca69aba33aa6eff4a5c46f62bb4b99d3d95534d5019a9268f8d4ce2f5b9649411bb5265398741f497f9ec92a4777f45b92bfce56b08186dd24e489a27b46656f5b9fc753d459e2ba675138e31d377b7dd6d3f8dfffa71496a368f0bf554c2217aebd9c8a5d4756128e5bac84eb3c8f990d5029e352df719f1b2e950aa28af94ffb60ece56b6c332a3db4e64507ee47a6263922b45ecd59ed844ea1bfedc46edd3a6ff5eb5d8f48b7447af0f659ba72457adbcda52ea395ab633bff7f22d8e656ffba7a948715c94ead39ec9c0c74fb7da1d1e853ba227d4fe73129854af62951b499f5a584c7bd9b2b84893bc358aeca7f1ed34ae3d84d8bfd3717ad8d4a6ad11d0ef30f))
(br 118
(pk 4 9 0x6169e19066ea13561d7526fb49)
(br 119
(pk 5 16 0x5df29bf18eeeca3ce4d1c361c4fa8e38d576da7532a3)
(br 154
(pk 9 31 0x14d33d2b231f9043abb20dcde782e34b7f488d2b705da2e931209381fa9765c830f0269a3454df7c178c81140f1fb048c7488d4b6ed79e21fe2e97eee7a2cbb5e52bcf11e0e3e239b88cf06d2915ce67bc4c62e075c1a6cde536e41b2e0f29a7d841791dbb49e2da464e62210eb4b04de22a95af34ba4348920d962967de7d3423305764187b9c799769cc4831ce9acb05c464bb63e26f674a58f11f828c52cdc4c2105d8e2738c3189e97e88ae0c0ce0cbd1b152ddc1a184d37655303fb28734ba4c6e9197278a8869db889141dfeee7307843a533cde03d169ada706a434e5714313988f7181fff4f0c6a69782f049a63c35af82468b8e55647b984c5f94c7bee7d6523674e0c3e1e2323cda8da0c8cd21e2f39f3ce703e33d939ffcf7da53899eca1a13869e27289bcc62de52481)
(br 110
(br 137
(pk 9 28 0x5f83f9894d17b48a5ba1d07f1dbd7045fc383e57c603b6103530ef0c62de1bcaec28652898f1b0634cac73e1a4ae1db2b1874a507d74a69f83a70bdcc1d17b5e6888adc269f5d320ce6cb9054cc21e1a3053e0f65ca686130de913e34bfe351052e1e14f4ec46872c51f0e949bca5155b821d96c883674c066398e8f2ad96828fdbdf854e6e811b6bb7e733483e8f2aca78c036bfc169e9a1195fed915d47b4b049cc7a69e094cd2f3d4d9f27fa462861d349bb9cc42ea0d2bb1e5f685fed9a41f65c12459644a6e871e94c00d8c793ed309f2f8fb77de09441f7606836d394bcf09b5eba6f696011565294c40f3d2ba316f36f5bfd534fe8747ae7615fc27053fa183b635296c0482c41de590e7714d07f1bee5bc396f4e3bcf9a45fc3da434da3cd33731a8852c2d3b18f518a23b97f22cb39b909dc120cfaed969fc7a702134dce486c2a61dc8c1eb6784e46ad)
(pk 9 26 0x638dba71a529b87b2c7a13349445e013a995c8ae6d235345e44b4b388d2dc8c5ee4b60f9f1cba8058e08c747adb2ca22f4dc03a7632db9731aba473906cb9cd17b7078746a512309a7c7a534c8af7ec21d20f5ef6776944e43b7e8c83e15d95168fbdf74ed1ae73aa6e61863903f4e43c6417553a1da7c5e51698032307874814d34fe3d13a2c890eca6e927e2f1e5139adbee863569eec2907e08d48f39048f4210f0094476da2900d5d4d47ca6838c2961462bcdc8bbeec7652be9c2120cfa6e8b391ab439728cbee21295a7347cd201b66387b4e34a8b22df97f95cf0c861231dfb4f7411720f8f7978e5188c1f3713fed26e8eec2946c27508fa94dd1963ae8f41da34fad7fa753934b1c1104bd8cc275531c8c247053e32b0fa699149fd4fdf8e43a091dd94038e5b9854c34b097f72e929cfe3d14b194d16452ff28785706dbc06c09b9c740a03d85e100c44a6018f85e39468b9573704e95f4e993c54c38f0749ba1f3b56675191d79dd97239da299ce302eecfac31bab9ba31aba32194d8d04e20fb1d76cb3d15f4ffea5))
(br 98
(pk 7 25 0x439bcd3857e8eb615e0812e03064fd3f37581103ab0eeb737a0c7d1f1dc3cded7a6dd28b795b8d43afa8607783e7118bfe0c3c0da2dd2b693c711c91029f51097fce0cfa07e3b9ca56f0eb48f1ab91793a3261)
(pk 9 43 0x49cdda720e384466cc3fdb5eff45d96252d42514923d3976debf9e11e977285491e3b01a3ec740bee625315d361d399ff6d9607a95fc445749f15ba2e3bc115df626512e0f34e811a874a23bb2c02ff9374826e1c3c07a1fece6773efc91fb61d18b491e9d259651e0d6a2c83aa2f05f6d7f46cddd26ea3a81a94a8d9c4063de67d38e806c3ab7fe18eebfe678709aff257e81006dc52c5ce4528bedd2ca31e0cb63b1021ef11024d878f4eabb1e29409752f8623d26a6b2e2f1a94c43377d876558f50ca525051626f6bc3a0f9a4449d268b4644a17f3b54c7573e8d59d0f79c5a56517bec1a8e96c1f7d68b0f2737beec55a412f2dfbf0e62cb408a8ff46d7e51d03d934eb79223d56531280596d504a09de51765cecb8aba8afe2478c4dfc4816ac9dbc840f06e70ea0c3b28044c80aa96f10ee3749a75123cbc9bb7a4ade7c354d61bdf4dc355733ace43c7883e75b98944ef179a2455343b65805941f765f613235b21f834178a7dc8751aafe67b929b082a81795fa2da5414060929bb2c609dc1dfa4de45595efb3a5287b7560d6a3e5d7282a6b2e9f1291ed))))))))))
(br 137
(br 155
(br 122
(pk 9 32 0xfbe5233263d05c7bcd5a9bed8ad32dfa10c3843ea7316dd6594a29f916bea8433d4abe16874438a349ab4f5334576cb50a15f73714648cb0ed8be29dd1ea2e732a1d56a4a3d96eb18956cb2256f2e14a9e5b6e49adc7a759467c211f473970a529317cd2ae2b9f4effb47c7acb926d8d09e755f0aa0c883c921a5304a3cbab4ef47c7acb4f945ac3498ba8abd35082e55a149451146fe0fd695d42136249db83a439499e1719f7e9bc03ca1dd94a877f53ef1b2847727bd50e1f3d588ec82ea5e8e440beefbf875683ef583d422febc657798be28dbc8eec41d1fdb8b72e9a112b663222fb09a7d4a5bef0864cf2ae341fe50fc773784c68738be24de1dea4999e5f1502faaa527fc822b54d7909e97175b08adc7029d6bf84c35a45b9dc23436c534c9285a599e934f92a3)
(br 134
(pk 8 21 0x11a9bf692bd2780cfbcf5f668af4ae1d09b548a3d75a53983c77db792f9f8062b0d0e09c062311a98d5bf16d795d8787f7d0a8f95c262d2988d12d784c6ad8d2064391e290834b70e2133cc7f28faea89e2087195c2ea697eea55b688fca3e0d842a68363cf4505006361d74a655fd88c714654d471379fdf6bf28f26086fcc71a932ad751f860d3f0ee45891e22ba73632fa1cbf52cf8868506d95aafbde99af26488756e5f28ae9e54d0d6e1c4fa1d4ef7844a8d39365994e72fd2fad4151b0b769df14ab4939c3e1d18b145b7edd17edc271fb4a86ca01b8a4d3c3f05d25dce51490644f1dbf1bd6e54d51ceeeb183e5d8d84c9e5f31220ee7a7798f91a11bdf5)
(br 158
(pk 8 22 0x232fb8f8747d24375b00a3d31dd2ea9049cc8cbec74997454e65f43ab8c69df4921ee9d6bf956da8d97ca4b5c874170dd972223dc97f2c4796df7a1d8ca6e90e7dc86e5f2347d97250b61ca678c30e50f7eda13025d60d3c7e3b8833192c65f612cdcca44099de4c9339465233fcb139d249f2521def7de63492da92fc4b3ef2538721b4c22250ebacf7d193ad0af29fc710726cbf5)
(br 186
(pk 5 18 0xd5b8f7a84a55fd6d1f628b48a6e28df835c8455cd28d0d1ecb)
(br 112
(pk 6 25 0x1cfea228513a1d28e7ac39cdcfce34126d6210a28a3d1cd2b4cae50cdccf0ed0af2528cddc26930b9cea12723e0d842a10369b947694e713a2d5d26da03728634c79eb74ab)
(br 166
(pk 8 23 0x1882e1d2fa4d95f73f19daf34b172377312afbadb2ef16d33ce2174f17f329f805576a9bc1b18e389c3f8f893727a2243b5344c5293d1f6384e141fb99f02e5f0994ad500a8b378257a3de3d33f0edaa6ee9df1ef4298911ea3ec721792dc3b87e62ef1cdfda565d6cb1c8948052f8261c06c31bf05d6cbe8cbd36304ade1d9669fa87ae39cbef87464bf031a23b295b45337508073e4f94c29a64de4d96fb09a9806fb017c67ec7ea94b4efa2d952605c9c2afa1f898ca77a6bc8ef05c1918a78b10bc5d94a62226e4dcef94fc63f1c71978cf484652999ce445f6097907f1c383a63f13ede50ea1217c0a3bc7c34daf0eb92844244be0947d8e1089a1e3be31e5cf833e31e87b3e5ab1ce4b731bf2dfcadfa8f5bf5b7d98f0e697915394dcfa573bd48d)
(pk 8 23 0x7ab1c34fde3105d77d462b49eadcc721358d27d7735e6933c6785d3ebb7e349ad9488d6d7950bf0ee3d68a807604a5a5792fdf50adef725b8dbeb6d7ebabf9a4e68f1c4da9fc51bf8d34b8041edb871a2cb531a3a59f71b6db2c6a7f34bb816207cf4462bd5ffd365869107e355c86a5498a391749bd58884227149ba8fdc51bd24ca7969f24eddd1c2b74d5b986e26f26be2fafe44c62fe4454ab4dc52dd576b21812e9b94dbb6517a83e5f79e73430e88a3c3d13696532d84d562ac43b46221bf117c74d32cdc38a888a3cd29b9ae7c3f4de4c6b94f)))))))
(br 115
(br 151
(br 134
(pk 8 23 0x1fcdc303b6014893b01b5301b52bc9f7daa111986a1118654905bb8855dc9ee7bf2d94fd822e78721e3c097d517f0db56d6e2ee8cc38aa3e480c9c442d5fdd0ed1c492f2282b728846e81e518f17ff76b20f93ee2b94b04c3b6a84fa998b80dbd31e8a9bb80da7bc22900d8a3b8c382036ad7ed301b0dde0a95f8850b1f00d8be4c99cee3e5a91233db94d9f235a05c5e92e0298bad43d05c8af02111185dac5b7096e831ef58fb223a3ed6a3c443e6a9ab826718a317968172a6d11bf43c62b7413780f867da6f4b31179103f057aed8834783f249f09f7d7dbbc8f8c93dce464675662b54416878f4ce9ffbadc47708b5124f16bec56095a9b5bc83eb1a71eb77468278363f152c91bd)
(br 122
(pk 8 25 0xddd4b2a2ef7c3f0311c3a84ab47d1e6ac2b2d0c9e2d919104a1d77cce47e2cf92455673d1288f07db8dec4ff4bc47a7e5936ad4ce43b9cb2ca3f465df95b2ec9f87f70428cf8d214798ca7d19aa5e3d7d86fba699f44029ddd8a3f1e888bd1f049f55869dd92d65ba7ca6133ef240946b62f0f8870d792ed4a314244a6bbad927df47c6bcb1e93d1e17175194c7a47e2844bc47242f5138165ba8d617dd49118d11dfa2e0116ed73e4fa8a4ca6e91ead97ec5c904bb6cf09444a1a0b95)
(pk 9 29 0x6d358f5f78c8de194282e4654a490f7ebf48bb4714eaaf4538efb064de530e43836c52fcc098977e3be110fa327d657a71f393cafdac9f69b6860545a14e26d0cafcdb6cda6046b5d419f22ed5109c5126d9246ca2130eb2e595b225e5e9afdc714b687c6a316c3037831e48975585af238cd8d07cef13cf49bc74794a86035dafe4d422e85a911d10824ba622128adc894fa7975057ececfb8641d30fe44c32dcfba78760a5fcc96ca842bf69a8473d35d22b265f949e4259cf3aa62de8b72de3c7e2d1d1fc1df498f45af21208df7737a7c9e670efdd15afd93e5493c52e83f54822b421fe58b58b24049a5addac7168eb5597152789e8949bec8d974d20a3dc873b47db9123d34c02bcbec12828af496f6c094b8fc55136b2ec46aa96e2f104b7da343d6b1813471cc993f0a1db4b46b0235c908e7d8e932880cc4ab2947a4fa6017da1a8576a665c4f828f2ec748c3709a48ba7773e395305e5d91e715395273ed0bd0faa0e90f6e393ee044f696215b14df9ceaa6ac9a7d68e54596ea06936b49dbec1ae452ddc8c9ef45d9729487b6f4c0bcf9d5181b434983e0ec7956a125)))
(br 127
(br 122
(pk 8 25 0x55e750af7a910a0a7582e85ba69a1bee1fd7eb55953224919ca7cd1530cebef6297bf1563a0e91b53654bdd06f21d78483a679b2e9af529342a6f562d7786b47c6d055b2ee1b24194a6c3a443f8246406d794d0a09251971b20c137e97e5299c83e6b23490645326ba7591e5da935f399754d5b4c41359bcbceb4ad42d2a49caeafcab0a499aa53cb0c430881e55f00537929cf3229b76e5f8a49e7f79dab3bd94d63aaee012249d1a62fc146769e8656aca5b9973874a5cef1e83e752dd54bafbb5ac8aa22cba15aa05ed9ca7c13d227894cb0d7e43d513c9d24cd5df895bc3c8c954eab64617b9e0f9)
(br 112
(pk 2 2 0x5e866f)
(br 134
(pk 8 31 0x5b2169406bd20ded3f8041ebf0e90a37339d58ca6435b05c7fb437bda31e81d2f927dc93975486712f44394a63d42b590d6817196ddaf479acbd1f00fca456e8ba56016953c4f3d0dcb532be5b83fc91f931bee8670f9af92d2cb4d16d4fe5b913594d3d357756c935f07a923c375b6335804b5b5974f85abf06da55b230488b2b79970f79fb0bf0d253ebd07ade6c4f24a350b2af4fbf550ae759)
(br 92
(pk 5 16 0x214bc3fbdf65c773afd16a15fa7d1098e06bb21549d4d7ad)
(pk 9 29 0x154415af62aadb94ed3287d74c4e8f576fbafd23d33ce7d10b8ccec7abf57682d7bcf49c86e49214a5548f1b90b1947cce7389d7ddfbbbede4fb538cd15340ba1c15d2fd9b319e91978a6d8464ad16ff5eb6941ff5f8e49b6bb39265f6157c6f653ada57dd768646995f99d89d290f2fdd4e75a2eb1dbd160ef8412f6f20917b3a8dff3b215c98e7b30637c9845bb8f60f52411bdcba5b4bb4637878531e0fc7ef86f5fb617b182e727101f9e39defd3009688fc3651daf17b14f6fb8b539d1e751082575c4be2fcac959f753a51abc73f31c2f62bee2d79da39a50f12bfbb4ade7380c1ecec5bc791fba0f3899d9befc7117f1efd2eafd6e4eaa80da2d8e718623e3d87e3fc64df6e67623c4412f66f23f148f827dee9979975b97c2fc65ed471ec443c6d5f62804ea6b2d079bce2a608bda3e65cf94707df834bed7b632991874ddcdebf4fa14bb9ab06cfa3f07cda555fa7d1ef38aab71c2173ade1e52148555b75f86e2f5b7ac8ca65b29e3eace4bb8845beac9d4d9497fa52de4c8f87dad57e9f46f65fb97b0d75a69e15434c86dec366dc1e1d5c0a40a641dbd13d9dbece78672f217f5f24eae959)))))
(br 167
(br 154
(pk 9 31 0x155056daf0dc1563775d286a745b234cec61ba9d3bc7ec75eeef106db964a9a54f7ac73bc507c0200ae8691da7770d5bb8ed5154abcf6954eba5f65fa446804c77af1ed69cef2926f147a6d865dd79043e5d672890a3743ada04c50260978ef206e119c02b6d79185e456e11b64370985c1acabc098c54bc6d38360a1d766179f197d9bcaa2adfd033e47f6e86e225e45cd881da356418057af7d02d6a0bb156e215f47f21efde210c7c2fca0d86db8e4650da7309e807f1954ab3faa698576852f03f3eb726e08a7af103b49ffb3bcfc3a71b393774dafe84c0bdb90e370053e7a2519d872e03ecec1b834530311825ec6b74f18fab4143bc58ca50ceeefbb4ef3331e1126cbc0edc72ac9f8f2369e3817772972dc23b4a93becedaf3382e1a2ce8da9a5529a7cbc8d8bc1715226ca194b98a99fbdd5f)
(br 134
(pk 8 24 0x7d1865247902ca9b05c3abf4cbdb150fb1ea682e6d3f47c0bfdecb8f440a27eac420c9befcb63a1f957782a29b6d6c5c0bfdecb8b63e93fb0bf3f8ba4c195c28c2acef6ac5df7874e26f23f2084637e0d80dc64bf66d751f2fd236fbe47d710e93c9f6d65cfeb4b43534ab3e97ed9b4adb2a25efcb4c5f3b0483e1d30e91ae80bf921112fefd1ae6c307e22a2d4f27ed81f5f2f1a23de4bc2f6b07e2f2ee2b6c5defc2ff24663ca6bab42f5b466ac429e205196ada387e2f6b52ee2aba8f38c38705e2a5f10adb696e3c0b6ad1a8621beb6b56035d361b0befd7def7d0ab02017f40c988044e85436ee5de8486408847a3f15bd)
(br 165
(pk 5 19 0x1f89ed562cfed5c227913105daf1e87b74a4ce44968d2864c4a535b)
(br 122
(pk 6 16 0x5e17f25a9b82cb9766b461d977c8efc0c97edeb8519d58b477a27d65faa1f11197eb40411dfc117884835dca12a6549a7877bef0b888749e7de8cab17db)
(pk 9 34 0x119291d6207df428a5e0ae97f6e418ae332e3a5597e9e0f7c780c37116a93b69668ad98e093c364e04bc77a3c5a810fc396e75a17d316fd98f3623d6e67298748f197f974dcf98c94d5b77085ad26bd03e02efb3eb5fab21f4a627487f18bc12ba9b13b6b1f68d4956930697195a1745aef84df617cf949bc3a990bcd71f499f4abf23ef8cc78d7e34983e8f4f1a046d8c7094efae949bd1b1fdb65a133146b028f1a5b864ffded5088ddd4787f6954e83e1d62d4bdab7224778774b7d8bc3b289b4992ac743b147abf2331e048ec8210ed8b9b04db48803479bde4446b5ef7ceb5b884837d8bcb4a38c6dc65a514d84c3bd536907d346c8101b56d2c26b84ba3b46155fa845e0d5aa423c467cdef7c6a84d1dfd1afdaa17d91b10087dc7ae88a7f411a4491e267f45eef36b4030a111e988bcfeb191de8854ece047a1d4583b8e4c111a1d289de40a154d0ec45cdc136cf8bc0dbb7e0d8f5e805ac29f15d1bcbcb48136b1884c74a3f6528e931fda12856618e25e93b5d3d58d5cfb59b74a5fa92fe4c221f1976950856a7aa8278cb2b54a4027d1513e7be09428643dde32522187276b65190f0cbf930bed90c0daf794f68ab7aa1bb)))))
(br 171
(br 180
(pk 8 24 0x42e963d7da3d1f14c7f048f0230c9b1e6c394db0a1efc22ee4cf370cd590d491726cb8d11f14e0b0b2efb3fac70342e8fc93641536cc53391db82985c2fd7b0f48a56e673bd1ea25d3ab4b4082d4688ca99f7725163c39af468243fd87f0d6f19eb3394b55767de025bd7a4c2626e1d19363d4f289f63f00c31463d74b7797ac2670286bf6aca26974fefb2768f53d398c3f006b6ef7d8f40fefd77a04680609fbd748b827c9f78519d7c8ba77a726cad518cec68f7d86e85d547c67c734e72ea63e912ed13f9b71a1a32408f022f1aba0147d3621a1)
(pk 9 30 0x20c73c9b95d7491e0ff056941ad320aec3752599b14d93428687577a994b4f074f0a4519875eb2cbb611f457eeac077e0b14c253ba41fb20ce778b91575e416706faa29b7098a6aab4efb6aceb6a8d9b23c7bdf7d25e10efd571c613ab2c2f1a0169fc83df7e74a78e5447dfb7389e72868774b9df640bbc0bab5c610b36538f78bec1aaa41860d7f4554089b61778abd2c61bd0874e31121d4d771e7542aeb5e9b0084c55617d86f973d62ad36d84175e3542fb94d04e4ceda734e5b534a42e68ebb06c30dc263d1cc1068d90841b8ca40cc74eae8ab75356534a4364ab73bbcad41fd4bb4aaa628ab1b3a605f2e65c17222df1f4a78945540bef684a7f5b4c3327965c45b47e52e1061c22a5a7bb2c8c21929b0b366bd44ba81154c37e8b7daf44a1f70412c55b99f4e302a9a69975540fd1a4f14bcb4e4ed96b02255f93cd38fa3bed2c551854a2e40a2c7a8fb2c98fee38b70be33946112671a3d009d5af069269e520d14d1a0b96a8c55752dce61cd86e2327ed2dcce750086fa70131a5ab69564a3965e840d2ac46a533368673a78f40243756111db5f))
(br 154
(br 165
(pk 8 18 0x11e3385d3246479cecbc5465d1ea24770817d7afd21aeac82f244be5cb57a64f1f90d666cd5964c286152f4650a4f1fdeee07d36024f9c99c672f152344a88e888aed7ebc4a5c9fda2787ca6062a0133a7d3252e08d0ddf0246bddcfd74e7d58448cbcdbaf4df9e3163ea6948bc0bb937c6c1fccb8e0d6dd58e4a8b336866afc42ba509f95e31e0ce5f94b31f5d23ed2937ab789d124ccb8e2aba86d5dfa3adab00afd296aaf774d9aa75f89f8c5d2c6c2a5963912bb39338051e228732178e402d3099028aa6d1b52f05)
(pk 8 27 0x1485d7a876779e9f7393dd265c0fc974912884c338484d05d222550108f2e69b5e1339da49de73cd94ee108e0a55a69c944a62ae5c74c55bf0273dc0a2ae39ced225d0e07e0a9b009a5c73d2f20fe738d760d1ced5444b939e194d9f3c2d58a191c83ede436aefcd59781e7306512faf112f3a4d7a890ad1c2f7207c9d00484bdefabf4db4cc7998f1c85eaad3b4b27a19e5bc51c765c0201412179c9bc029b3be498a2f3ea1a6c12bf694b2bf47bba74da663cc8a9185e44bf5949e86590986bcb1daf1bdcc15fd214de69b2de7a0a9a6723622c6699bc09d78d3bd0c2629a9df798299ca5d36105c7091592ec6d79cec024efc3554903fa7b5e7d05d8b1e0d05c02e768a2a68dc4f432a804540ba3b626587ecd99c558c5e5162dd))
(br 134
(pk 8 24 0x4c9ab522a05c85aa0378a196595b4fc44da6df1a10a85ca26d8b85acd85abe88174ec1fae1c67f4266f17a2f6c2aab32ec69b2fc92efb4a0c9bd1f2facae9b4b4a6dfbab32f1e6aefc8cf90d1a179490983e82495d05d076afc3f98a8c443f5d2a05edbe83a6ba8f3365f454a9644d5511ada25584d4c699707dbde8c9430d7e34e76b68510a64bbbbcbf4c97742a1cd877a48d2a0d1565009775da3e0ad321bca4de90c288fcf7aebd3534267029fd3e03357171a656f2921ac806bf872760d934f)
(br 122
(pk 8 23 0x68ba69424852f9b82510366d97cb0ec14147e9905c69bfa8db2e4dc939d45abe44997b550e16a4cab82354c0bdaca60fa3f2c890c5534e6c761f46b9c875ad517bd68fd49973e2afbe43854c932a37e2333e020d52cb8f783e921d9fd3470653e5a8cf266f00927760e8bd32016af93cf06bcdd43df83a5fb05228c5d6b32cd60fa3099048944ab508051e4a2a87ef12995aa6d175c277a48063dc8939b14d4d24d322af13569d88cb79d0e6cfa3485ca1d8b20222be148a9a736433894a4efcb25f4f01765c8db)
(br 196
(pk 6 23 0xfcd34cb5ec500acb0e95aae8d7367f4de225ada07f19194ec3fcb1a535964a0d0327a3479b4f79de34db5c81943df882b1ed498bcb50e8f749471c9b8623f2a1)
(br 109
(pk 6 13 0x4387783e34e76b49f6dc6cb8048313635751b7aef0e7d0d94905c5eba930dca31e2372bb)
(br 110
(pk 8 21 0x35fb4032ffd3db192d46844da340dc7c1d8739e1e32feec37368985fdae48cbc2117195faaa7614d55aab1c111f55462d432a9c8bb8c89cec5ebbb663391d8a6df85a90ee7bf26e32aa4dcaccbe50440cde6b0e82eba1b97f68bee45a87179542d1a1f5d39daeed9640eb9cbecb70aeb682e05c036cd1465eee567cbf2c8a9bd0a06c7e86958557f0ea451cb24ec63d5e94e22745fead2b3789d5814a5dad57e83e7d1510b4a3fa1ae9b4c7393634a44e9a66f55393df594393)
(pk 9 30 0xa6c640dae88a3ce293b47c0bdf174b5030b5509813777a629c739efcc716a15e9ead3b1054656ca484de7ed8f87101a99df00972a1a656327d155942426d4793fe7bfa11bcb8f81b07e2d4a8758a295ad5dad641534425b263399682b4fe865e6ca76d68901d6d2972ac1f1c4bb5e825a845de33672e89c607c3f82e1491da7a26883b4d6bc554fc102e5f5d9b0d77417bf1974db5945b648db3e212d38134ba94b5d6bd3fafd77c0ca92503b7e1b42f976bcb5c68c496ac44fe91aaa0b18328f32dfa7c6b0bb90a9e255696d7b2f6a6c26a6956ba73b39b617e463d3e1a7f41788aa82ee900ad490dcbe511aa5a9cf7e5dd4d6b2fc941fc0654a7efca5c6bc6092883ef107f5f464648cbfc652e9fc138a2fe7d8e7f5aa8b1574a713aca47e99b8140d2d4eb1288532d2b1cde549f129fd0887ce762fb60337ec6e61c13fb43f41a2c13d6a6b56f36ac9fd10b2842ba8fd09c8d13f37264d978f7996fd543b009b6dc3)))))))))))
(br 160
(br 151
(pk 9 25 0x2ed3f1e13a71eb4857abf9a7675fa2af383f4580a9f07c128ccbc6c21c52ccd97f24de7d658a505d25e454ab5f8aa8b2ac836aaf4fd7e9b82e699bc353c89949e45aabc5e51efa05c3c3fa9627cd94c27c8a32b957a71644e82f74218719e872cc312db8aa5913cfc553e6f156dc02dad20fd18438a6f3e9791eb7151796f96370a528e5255c6cbb36cb62883b72dcfc27a24a5c836aa7f28e466099e3cb7590ce8c2e9f1a46e46d8a3bde42e5597b9044ca0d43b299e47ec7b563062243b9df15088abe8a69af3cabb72047aaa0905c5e1bf48ba79b7739ddcd2c507d8a9ef2bf94c12fb9bcfec791e349f3d8241975c80f9f292b94c0f3f22112eb955907ec82ce4123df6484f00a2b6f963929a29dd7907e4b978bae56ebbe2d41f47a3e4f0b844a7de576a6956872782f6efb835a5f6531ea6e2fcb8de22418d974748d8183e67628d1c59bf5d90195c7e0fdb887bbab4f85bddf7d13afb8b52fee85ccae75fd34521abf45c233e0d2740be2824e43afbc927a361)
(br 127
(pk 9 27 0x218860919933cec4e96fe20123d7c22de3ea051befd55a5926525357095641ba39d4c791ff7057d3bf5500ca4f0bee68e212ac1b1195cfa219b9d27dd48861822bbfabca1d16f4f196fa81298f46bdf48cde2351c174d86ebfa0fd80b97dd1dab47edd1ed29d1dbe7cba4994d0cd337bee9eb223c60cfa5f1e82ed2c84b21e2f893476e8f6392d5083112f0af7e394f00cce3de715f9a5fea9b1f32eab08dd83b9f2fe155457fb10d54f45a0bae145d74e4865e3fb0aa697f2fefaaed79ab23ebaa3855f4a52b434f2194afe9b884ca7ef2595b24ed1733d0af091e72de2b540a7898a9f4f2eb7a16fc2f27fde080fdbc9069dd1d1e18ef531e3f16df83e17fa601d352608f53efb88b2cab6a832a65d356ba9f0f1fa4add182f23edc8a4afb096e4f13ce516d528e68e8ba6e9f49bf7dc4f863dbd02ed790edc46b2695d2f9f6cb8f07e5f873f859867a4ddf74e01db7a5719478328547c0672fb2acb241529f6125)
(br 179
(br 101
(pk 6 19 0x5a46ae377f22d53e530b529a569e86d55eb4e934945c5346c6547d8222778748b8fd1f0e9def39409690699155e9378422b32678d0a6d095694cf74944aef2c23925)
(br 122
(pk 8 20 0x45c9de095d1573e78a0c5e445a93c33cae524fbf8f4d83b92baaa27c3997e465aaae93cbf0e915a25094ab4d076a64d9e43e019f874d2bf2b51126ac3c1be50e525fc963cf28f8e8874d5beb78552f2d152fdf5ab03e17f1154dee45a1f4be7c881dcfa1e48bbeb49b2a8727dd820853796a687678912993d7c285f4fcd29ba1de5172f8943507c43a69945366906f94391725449bc0be426f5da1daac50979e892d0ee9a39e6c2d7cdd3ca91ab7dbf0546bc97e7c82ca8b9a469f943c927a3)
(pk 9 29 0x8c8b11fe91773fca9e7580d551f509563de06c85d91cde9199ba640347b3cded5155497e5785042f4d5d3eba552427aff7ea17396a7c42930c0300d5e6c43e75d6ac215fa79bcbf5200aab1c85c873726e491b2f0e412ed05966f33ce92d53c32cfc8e5c0d997371cc93a443949f0ff2d24a51827b92910df8b54adde74ea90d7e2d66e4c43a7a1a9854aef14343e9c1cbeaba1cdfe408b157ebad5a3eaa06c47d57287f0d365fb3c72ef299974e9e6f497978426d54831165d255d3e10a6d1afc214f2994b4c8fa4d3723d1fca0f9bc279f8934f8f0fcab213c63eaa1caa93a5fb6a6e171cc910645dca3084f1e93a3e523e2149a7a641f37ab855e94c848a239f15f09e548c8ae73bc8f1d5fba5c60ca2fa4139f2156430e2ffc4574eba1194da77f5b5169f0197ecf6ad8a877393ce487433f2fcd8d042f21ae51ebadae9725)))
(pk 8 26 0x46e0bed031e690084254551a5327b4a29e286e0dc2753de51df4974589efc2b3f842877904a2cae9907d3be1093a323e7dd20d259b2f9bcfa790f370afc9f7f469480d0c7f4ac106b8120cf21dba2d2351438bf5be27891a15364a208480520cab5d1147a1de44de190dd2fb7e23252f1550c25469f692797d8426e425128e52feaf43a8b4315279bdd29b31664e9610dcd22513bcac80174a3d3e5593c4b365f62964d26f3eed))))
(br 165
(br 95
(pk 5 21 0x949346571ad50dc72e6515b12b694a1a7cea93e22a8fe1c1163a726f5e4d87cf17b)
(br 110
(pk 8 21 0x550550d9b07e2129828aaa2f60d0f22e1f1c911ed84aa3c3945d1f3bde98e8aed971651b6bda363f07e5b736b11de0d9b1e99d86763589a6958423f9f4a40d9bc988f9ba9926c2653f10a3bea6b4e4dc7dab4dc231e69e1a4c3fc726c3ca4211b6ef7e206a8fdc3951079eed88f11930c782a8e1ca8e46c793b708df7ee6381f22de30a971bed8525a9f9323119b23c1fcfc7255368d99d8f4fa0b9bdde30878a6db826460991aaba382e9b99da567e615b1b6dcc21b29f17a6e46deba28e6f47b922cde546d212a8792b520796ee253233bc54ced6d7564415551e9bb5e63a329309c88a18bdf724caa36b667736f6a5)
(br 80
(pk 9 41 0x6d06bdae96ad8aaa292ff41a3faae4daaa36517fae4613c6851299276d2a56317d1a7116951854d756db5247a9b91f312233b6bd924a2de318d86729cef82e54b7b490f807a5844768c23235fef8e38cfeb0695e3c0ab8ea15fce2bb82dba49845aff46c2af441988a2ab0c3c5ecc4fea376e2a89a48ab365ab619cd11ef2ad251f6fb42ae5cc8ffb91eea0d136c250cdf56232ab63d433990dec2f8f857685f74b75585f1e28ba928aa5dbdaea18047b733fa5af5bfd54b47b156d1b6d3aa48f75e3796ea2e72d00b551f5e95c3b47bc4eb163d97686d2cae852acd96869c98956fb9d61c31e48360b6ebae75b2d7faf58f74e1ee6d0da7439a72f26d644a0b989e3949b610f11946851eb4a9bb2d0cb2da728b3eeea03119ca3c94865945aa9774e2cde84aae9b1850c8e64255a00cab29659745a4a14aa23bd12645255c92478e3d878f7b43de391e9c535b6ea5)
(pk 7 23 0x4f8877b2adba360f86e7202551e577dc5287806a1f10554a0f610064c9b1a1bd4af1da3936dbad14a016d1be7ca103c05850f943f4c9a67d28e01a95cefba3c5eb63dc39bd1b49e9c392f622fe024a1bd06f17516e02255b63b4e7b24ac95d0e7551))))
(br 101
(pk 7 27 0xe6f6d38ee090e87722e720cd2ba51155edcd0cab00825744434a1f716996886ccfb711721bded65ca8067b6765b8fbced2b1d16418d0a94a69290487444a2bb1fba3aefdc4dc9d352db9c9a64c869ba3e39bdaeb78fac44e9e40a4a6485f23925)
(br 110
(br 180
(br 127
(pk 7 14 0x731322bf9cdc8ee39638369ba6c1e09db9062d5473957e2ab7707a6e9f5fe3c72e74134cde935b93b1c955a7218679e9bafc3b8898dcc78f7a48f26ee53f83c8d4cbf2985e8f39b911412fedafe2adb8a66e5ba323c830f23e939f61)
(pk 9 22 0x26c8f822bf7115b8bf62e2ac71a7846339d5b4e74b11131cc7d39dcd3952b819cfb4fa2db16f23ec731392bb6a1944defb98ea61ba518837183c216f69da42ab731145972a8fdd21e784ae8fcdc630f077d3954861e273aa7f42b19af627261873edf81de7c63061c63a587ec76e738ec2a1f139f4f09a6038b32d8c3be28e67cc6a69b91f0469130bf6971b1477da5a6e9f11e90e83ed79054d96d7824ec87d8a77e313a51231a56aca64533f19cece98f1dcfd3709db887b745b569f1d8e53e1db08d5e32ab69de3087c7734918787a5b9fe9f28d2a161cc4e4fa8b13a2283030ff73c2613f47c2afbb296859b9a657523ea6e2d5764c46318760fdba6e09e92dc4d0e1d03c466c21513491e115bc682e63d02e04879379f3e9d51f8a2fedc8ca25baa82e69beec21d13ab698e098e1977a728a3cd3b18f41b4d4dd4c5749b08519343b1d16574347d4b105e835fca525d1eb6cb39b936a6e5534f043bd888a3c3c7663fa47fac56e9fb65277f1))
(br 190
(pk 9 35 0x1ab068f6739f786fde538ca1e547d4d923d9e419495dd93bd7f8fa41b0534cc6dcab34b8e5bc6c356ec9a6c58f15ca7b111394aed3ed7b4e1b9cc836907679e572ccb2db918ba43b05c37155ce51094906533b9d42a8c318f07c830ec173a86eb63df489849768a7f5da7c173bd8a55b4e013786f6eb64fe584ca5c8cea3a0e997a44e74a6e5529707e3ca4de10c6cef2ac6389b48ee621e1ec2e22739b0838e8f7b1534b7e9b9a7b669b2c7b5517e1ed279efa751ec6e0b8a38358ea68b65147556269cd39ff39370d01a0a19dc1331edda73e86e272b82ecb1dc7620a35f7156fe1be32dd368f9f292dc22aabf9a4375b1ec3c3fb3654d91cfee3d3bca698c114efca38f7d9154a96e77e914b8c48301c657e9f0efb7c67b2973e25b954553bdd1ec20d6eaae4451e3d80a3db8bef1544c7b52e690ec74ae88bda6c3c7b74e5d7f18fd33e2ebdba4e5ce3dc79cec0209147f3cbf692282e2a2ad5c8ffb9f91ebacb9a53ecbd386e0d122e41ed78e4d17b5b1571594a66fc62aba8579b659378e6f46a5)
(br 127
(pk 7 18 0x10d3e723de3a56d39a61310be88ba4d308e2a56014e5af5fe090c0413b0402b2e1e07a28092f29763ba1a5c996c2de036615fa6e9f4175105cb0c1afcfbd21fbef7383c4e87cc73b80657610bca441b9cab8b7de9bb935f7a5f908fa8a30b79ab2327e6f1bcfc0e5552188b5e37)
(br 121
(pk 8 28 0xe9739140b905b70f5c89d8e984d3762bb39e7ceee1896f7e51cced1b5d86053d0fdca9724dcf174f978a6cb009debb4d84caa29713c16991714da6448b8a54bf645529a4b8e98fd17a9d5fc7a9f11449eb914e7f2969c2186bb3fa18dbb08e5ddc8202a96229f690eca6bd8a6170e83ef595ae28531e9dec5292aa7dcaeda7f3c3d86b933b1c8ea6d9769d760dc669a7c4efb8bd44a68bc6e2fd4c3a010745ef6cba7ca444a6988dd8c53d2419443c410f08bd2738caa0ff3669731a64dd4c5fe4dc8e474eee9d32dd06311b88a7ce62ae5ca277)
(pk 8 23 0x3eed2cb955d1ca39bd36015d9d43723e1bdf8753e630f31bd9ce721a4ee5fe35f81452d7f620f81e3a22bd87740a9f8231beec5970dd3e8d9029ec1fd793607f4b9851efc7e45ca514e21f93a2118b78a274df8d2fcee4dd0a5271108fc8144e8ee064d8ee07f84bb5671e9308777333f9c3fecdb83ba8e5347efddc44d120c5e536328b1d381a55223d17aeca2d7984261ba7cea394ad52cc241434b539dd34a5d97114e7652ea622c5d2b029f76f315d97486e7769035a5cc7dec1a7c37117a4a2539b8760f0a2e7178a2b7e9c663d786e74cf93e2631b13f14740a0bf1ba826e90f2dc765df3b869bbe753961bf208a5c5e9f07cd32294cd26f0c555d59a3af41f0fe2ee6dc0f1bb2e0fedccb727783ed7944a5f1bd87fa7ca93)))))
(pk 8 25 0x1063c63c7895b3b0d69e65f74290cd89594217d33dd90f5b34e4d8dbf15cbc8f6f0aa8372129c9766dd41f87ae9191ee45e1708b4f961563c5e0f1456c1edee62b547ebc29a34eeecafdb5165111fb5361ecdc12a142b551f0ef0c3b94cfaecb550bf6b679bf26d4527a73ec8d7ea145b49f6ae438f51ee4479433e1c8c8d3aa3c09722f0c94871dd4b108aa5f48f2116aefc636e1cbf9f43144b53e844b1461458b78372c1eb147e9daf2ae3)))))))
(br 122
(pk 0 0 0x0)
(br 133
(br 125
(br 115
(pk 8 33 0x8c6ba74f81b13af516bb12db2ce9dec747dd78e9c3a67b3a528f7fa4d1f4313a141d797ffdc1b74d5c708dea2c021e0f375e3a71aa12ad268b2963af7d31a70f0082525bb861bd56aed96c3c463abf794347c07a38f2ff1c3edb77c381b75e28277b596c6e088fb746b5ec74303e1cba6abd793ff2f190ee443bfeeb15251e1d750baeb0d4a03d1afd6d44128aa85177450c3b61b8a5c8d7db8724e5ca21d0fdf51e1a8684db51eba1d0f5eb1c1cffe9285162713af2bb5b294a2e92183bd8921704bc4443af714443a36fb34747cfa1e4fdfac504a85265ac73565456acebb37dd7881e0e13c3749ca49eeb67555)
(pk 9 34 0x1fe8cf734c697f9dc432577877b67d31b994a7b1e4770eb146ad9156daafbc477f8d1f4ee450c0b2b008980def92b8f8131b328b29c13a9d321b0d7a853904c948f3fc95eec64da1ba9752b35664fa0f47e1c0984aeccf13914a246bd43adba39a58cd3675ec208d0f23da40f074caeaa8f70eeab963dc4af5875d96b522b3a8ba4d1f4363b4e67a948404cecc122ad9543d1f1451a15752623a2cf6bd34f0e7b9d49372cb14ec752b190df8b65960d79399f41cef4367452874dad71c1b1ef7789147723ce6aa3dc8e694d4f14932c8bcf1dcaa8c4fa30f01c0f1d3a8abc89c2753948e6ff01c772c03a956c4e07e3f6495afd6fc74e14b7a4d918d297b3f18e538a91f1b4f87678be91ea523ef5ee4394aaa038ead914b61e14e1a1720c7ada72cb88e550494437635d4cbd8ee35e90a57b89ba9477b1edbdf1347cb72b04e1b2d8caabb13a491447459d4f652876f))
(br 160
(br 157
(pk 7 27 0x26d97213fd9de31e3efd83fdf94e83ab99682ba34ab298b57ea43729d5fa021a6018b0063d7f321ee13ea29da178e8a5bb1eacf7a0e9fe5ee42e80af75ebd4a9747273573b9ea239f477392967ccb954775ea9c57c635)
(pk 9 27 0x6a7cde1194494a4e3f5267f974ee7f85cd79a99c0ee09fd79e017d94f1e92aee47f4ae1e8f81b365d1117f17c6cd242cbaf53fdd208e94e9f15d44b2015366cbae61e10a6d4a1455ce64706b7810dfd3774e61de3ceb15aa3d9d7a5594e528bdcaa8e51e7dad79e0104b4b06a891a9f2aa486e9b039472c1a3fee4726acb2a86e9f39a0a1e33b21a074fbc42b9088153fae11d0a83cd9fe1d2881d641a593fcd27305c1ebf3be50b66d05f029c0a5656a01437ba4fa0c6c65abb55bf4e08eeb4e068ebf237ee56abfbbaa05e7d4e8045aa1f13c618760d52bb0f2ede9aa552ee0117a886e23ff4939630394bea33af55917f5b6c97505e5c8bab63c9ba6f5e413de7f8dca2a683a5e2ecdf29debf6d65d3efb2a88f00ab83e90875123ddc7a7583ba7039652b821b9480e411a55f51eb1e4a34eb769373e06bedf93f7a10964cf654ad4e1e5b2ceafd1b11478efd796c8df9d3bcd2e52e8f15d68d3e2a3e57114dacdd1cd543715ca72d0f1651e0fec8df974f88f722ccd979fed7a3ef28b0794f95eaa500481d6ab8bca4448fbdff4d874a70fc953e294122fd7bedea5528e59167d2a86b3abd3912a7c8ef7))
(br 115
(br 127
(pk 7 26 0x49433ac30dc1ec60f99d96438f0fe222f6ac8144e9bb91bcb6a93eb1c63a3490383e9b5b5d8bc4e8f3743dec291d35ab1a7deb17a14138e6f5dbdc210eb7417111d63dd2fb078097f263723535ae38f7cb4599c87efa94f91ad23c8f1d5fa2f13a7537aa8520713a59237525)
(br 159
(pk 7 26 0x5d5acea335ef10033f8897fe307c376be1ed926263c51878bdbf798f4d8ab071d58e14f20c9bccf763541de23ab4b6cce136383e8f5e8683e1a842d139bc1e620f84d7faa0462f0500989a3e52d69c51939d81fff51f08879489c7d1fc934243c321cfbe990f0a0eaeb3a87ff2850ca524d1f59e2d7e3b60ec781f7ba72da7c5e8fe9)
(br 167
(pk 9 27 0x5d0eb562d7e67afd3ea3eaaff45d4e9167187638d6afa7b06c8a2d284a1447bda3e85d53383fe3a353a7dc3e5d6abbc419798e5dc371796fac210bf921d27ef8eb523ca330ea13cbd89def80c79ba81440b1f1ede542bf109df0a7e0fd4c30d5d0a4d0d1f139484884026aafd1876bb285efc46bc831fe7e448d4614a35a7b28a1db0887e277b0ef491e04d1ed11db6945b429347c1b0c941baea08aaecb41c517dcdbe4231f95110dcef6311cfb2ef5b5768bcd5e3dd1a0111ebaf60e1f909763e31a3151786eb67a4787c551d5da1bfef46b578a0c2f7f968d224b6a229bb3547e4e034aad55a41bfdb5ad4bb9f5af0900876478eaed3e85a10830dc745fe45111bd2f51eda4183855db62789440e015fada4af706a1c3c56b5e85625147dfe9f04fde22ba5fbe4bb99e52465d2f07e5e3a06ad7917def354a40e9349742a3ebb9d01b3e1d4397778ea94a4b80444c67d5a2f49a1c78b46aa38f6d0d5fab657a4fa7)
(pk 9 32 0x12fbd8e6bf558a8f9efb47acbdb3d9abe58c5b1a8c5396871c80812a66a91338873deadd82a16f9ba75d5824381c9469f6b1ce58c7bb77a3686e134342a3fa731dee559ca9d5e87c21d8b14e486d3953eaf4d54649e399cf29b1aa1bac63a9761cdab47a6d9201f4e35965d115d93a498269c87b4b0286a32ad96a12ee7d65d24743f0fc6b1d978ed83a2635f8e05c1c3b01e09053b509a263898c72d9d117bff9aa7b69c63b70fe20e5d4ff46c73d9efaa43db5117577b467077965d1f0983e7b8f70e0fc8e2de60945540731c4ebb631ed19d4d7e9cd587745a55826d2513fdd69d258d427bfac793aeab1c741be31e2d4391ed388aec8daf29baaf5e41f7f87e9255db7aca25e5e954bd0749aec45040b87d0eff478f729288252622bab5eb1ecbc03f117ab6c577189c3bd29f))))
(br 154
(pk 0 0 0x0)
(br 175
(br 157
(pk 6 17 0x2962574150b1884a5c3b7decb17b3a2d635d295771e4784e63047a1b9cb2d4e47e5cdac77af7)
(br 99
(pk 7 19 0x175d9723dd6552d1f69d6ca3aebdc5762652a17aac5735288ae392169c8327671756aa3e3a8263be9ca38e67868e4427b956512520e3862d9a751d8bcc391f3ddad568fc0b296306ae2f65c547be39451e25237de8765ce9d9cb)
(br 101
(pk 8 24 0x6978ea4eae8e9b14e64a3a4c771ee2652e826a96f1cae932ace2c429e3a9c575e8694a3bb92dd4b2080eea1a69f1cd4d39ee5e4dd44179375bd39c96c4c733df8a933494a239425716a7290f18ba729552f1c3052bdc62ca51cfac71ee2f57b66d0f19c0b8a763a7822998af5d403aee9cd6185a2f653e94750c38f8c5539488570bd62545a6f0a09c02b8574a20f33a6a7519e2deb862599368cba7b63431878c3a94e830c6a625709bc868bc4ae40523)
(pk 9 24 0x7e1072cfe3c16c785b1fe5b47e2d7dba5d68a6c3723f2c57c70351c12e9a8bdc8659fc7848ca931a350ecab1332974fcea514de9c07ef713d391802918d0761c9b51630f32ed8624a2ea9c847b885d64c3b571a62d934c952ea0d6d1f2acbb2499c70a7c72bae9d4fc8f20d169b29d4892bf94a68c7a4cd49fdaabd39129dc2f4c76a9c4a52af79c95d260718b4c0714ff7652131ed89863db3f4d83d1933cae7d654928f0e348137b94cac1e877656d365e26e3cca5e53a2c8f6342316d3ef36342b90a1c2a7e05506c4fa9352c3f7f4013fa9b069b15b051b0b8ec87eb4e2f586a489e0c787f8e2d13a1e2e83caf370386b1e92510d131f79b152b98a9c4dabb1c7ea50775b94042ae27043b49113abd65146cbf4e0d6d9441eba52e386098293acaf16190d5d8c444269f2c9ba31cfde994381b27f379d))))
(pk 8 31 0x176d947e6c3cf02a56828041f11cd27523394977ac3a7675ec6ca2f05ce6024f163cdbb21e2f399d58c3a672ca420b5235fcaee4ee04d75d90f391a4bc6a0b86e2eb96bcd28c73e25d41e903f181e0243fc47ebaf292757b81bcd8848d76a75af7ad7f4fe22ca73493a9a58f4e2363399542f633986cc10dc123b1e3dc733b8029aba72ce91a74500af20bbee40a4d9f878ad6564afb2765f40f28ee68286b7e392748fca4d8e88f7487ad9c8bcee75bbb8ce90894871aa2bee096f0770141e379a9eeb21647d8f11aa95cf2225d14b4add95fba58c3d25966f3951))))))
(br 127
(br 115
(br 146
(pk 6 20 0x246f3d82724bcab6adb53ec6b794350733c1f7a32de8fe6d29e14f34ed1e39c882ea40bb3a67b5e0947cac418c8c1a2e213781cd35ef9)
(br 154
(pk 8 25 0x132019d7757a3f695193eafcd500cbfb0daa0641b0196fa5b56a1025c8cfdecbbdca47bfc0eba655399e9b4cf3917658f86bfee4b554d2f4d8048603b6650f24db81db4d333ef48baca0a3e42164851f3d6072ac7e595d43b673c5c06994f39c9f262df389f75e9805eb4ec5ba9d32d52304a3c074f17bee2747e67cac1a70cced321fdce0ca9d4d2ea34780e1e2745f2f522937b2bef4f804d3038526786460cd353f9)
(pk 9 28 0x1f7e991f2d232da1b9fd29fd33c22f48b189d5d216333e04c5cf4d1963030d34f1fb9d7e9fdfef37d81e083679c999e03a6772b27f0993fc153ac86a4b0d7f44c7ce2cb1de8fd7d6e9904a4ca682355b478a73bb4ace8967d9229d3fb3c49e72f0d4592f12cd6c68f6241e3f5efdafcbffe1b956bae71ef7d99d8c92cd9da09979ad6c063b8fca6828fe51964ae980def8fd6e6f5b5a7f9fe53356d2d3ee7f750cbf77d8fcceccfbd7e89a6931641cb7543f01964cec4ffd149a562caf59ed53acfc31c406039a67f9197857ea3e49c435031a69e462f6ac4ea4e5622bf24cfb035f89d3b84e9a68cfdc8fa761f41c1222462f6a89d738ee7bc8f90d91f1fd48037f9c57e5f4945c256ff7e8a9fd3674b58c9eb261b4f91fbaa5d093cf29f4ca5f97806f7d74d8c1e356a9a2ba21ff27b4b7a2c87f566494d085ee71a8d3bd10b6a7cb505efb7c33d0a41dd5ff65225f682f3c027fb794ccf1ef9)))
(br 101
(pk 8 21 0x416bf144f07499ec447de566a62d4b794933b09e27e33da4e287c95bd78aa75b7657eb9c5e4f31de80fcae6e21a9d5c076b08595c37b6579ff2195fa389d2f886f0a488a07495300da2e9e5710bed8e69a4e52c2f7b9ec79b5c28a60ee2dd01bc6de3dcab538d43a35e527fec87b8f701ff5a713ab19b46e458617bdae8d310a9dfe3f33c35346741afd0dc6a2f27f7504c89368cd6be1ed7dbc6d7b1eed796076f67c2f0395c7bc021bad9197c87e99e98364fe52c9b94c1f39aeca5c5eb68fbcdec9ba1bb3fe2ba1e51042f8d3c1a4cf0ffc73b34a0a7c572914b574537b91b1c9b7)
(br 87
(pk 9 23 0x674b729117fdd398a98f322ff88beae2f8399dbf23fee1545219ffcf8a7fa3caebf789374f5a2967bc8f20e0140603a2a3c57937dd7e9f33dac03dd01cf61d00beee752bf0ef2a1763888ee5bf897bd7ccf21ea914965b8bc1f7de93036ba6713c1f0be3e0ad9ffb47793df7839d4454629e4bec473e5bbfd7cfb237f9eed5493aad93c0d95c8a5fc48be0263f1c0eb65b2af6039e57d7e3b9187f4acea455b3da3e4f258981dad8e8bb12b0212c8406302b63d802d621424bce6b77a4dd151f1197b5e8eebf49914c7f4d1f5b294f6314fd84545d3c1b3fd5cce9ac8ab60320adbe89673036f713cf7037e789592d6d1f791ade41ccf1091594be4df1cbfc48d7f6fb80de245d3d1eb425b124642f5b7b498a8053cc735c2926f79f03a0d9ecc4abc9cb)
(pk 9 33 0x3c5273a25e3afdf703937825d867ff38b725804b537274825e954f00ed9255df614e4b2bbdcbf12cbe8a28e5f03a65ce7bf939d9e24b6e388e083cbed79d4033747d24f3744ed8373bfd3dc07e38398f7e276624de460778f97ef1ec4b3a2bfff1966e6f67915f604951ef2649ab81fd952b4651773af5fe80457ef2ba784ef1cf6455300fbd81cea455f12cd35f8ee5331dee4653df774c531dc51d5cbebd3ac316f0c8f5f13a4f22b9c1ff28be771efc8864b6bd9425f917b9d3e8527cddf603bdc79da6e4fbd2fd37679ff895396ec48a8966eed2d268f9147b2df1d3dfebecf7030968607369373d228a95e2e8fb365f69f5d9d56c6f5f328ec9d80c9eb44cc700ebe5a820312cbd7bcdcbd8f98e5f9f7d94325261138e82b64529bd90de4b4f7694775fb795f545b3aa7c0e3a88afa3c06da825a7b11fcad281fdefd31aa6e8ba789a4c1b2e81c54a75df2781b6b))))
(br 125
(br 87
(pk 8 36 0x1e213bea1fc0673084eec48d5fa8549d0980ef10c9cc3c680cdb0e9c527047ac675a8959547a4cbed6a22714dee8731bce1defcf52fafd4d88e327def6f7fd4e60ef9775fa033dc0da6f6c6b2fd1d4dcc19892df8864f58f3c75a823ea2a4f0ef9cb65b2a1fc23ce73497fa4d1f42a09dce2d2856fe2e01143ea2a1fdcf0d9d2dcb54e14e624753d9e10edcbfeacb5f8ee714dcba5423ce92a4ea6953726f1729d148f17dce35f5429c4a77fb3aba4e11749b9db56832340245fd323f2439df78b9acbed6a7dfe2076d3c6568234b75d4ac0e678743cbb243be96324adeef7d0a45e19e27b45d7eb60d83a523f914e2ce89f5492d5f22fc777f82e7799e070feba45cabc9f5890f3cb77493ddcecbc72193d24f737733d9653d9)
(br 206
(pk 0 0 0x0)
(br 92
(pk 9 28 0x1175fa9b82536099a9ac065d532dd1750a3ed2a18328f9581ebe1a9dc4ddbae9aca6a14799e1716f428c9583cf66f11430387f1ddf48a71145256051fbf3c832737fb2e865f9f568d4561c8bf397f9d632ea48195b942be7de196e122d1d6241fd4237977fd37fdbee82ad4301b9e2e43f4ca10c81709b645ca27716f371e05c9fc5aac094df7ba6f04f91a45efc037b93e46277de06ca6b60773bd37b3a5fdf2324650f4b852eb472eb0d8423dcd1536d9fe8d3ec360d696dc513b8032a6b17175f75a904123d29bd3009748b3cb7186c4ef3756e09d2cbdfaf10813893c4ee194780cdd7b1eda38d2cd5893882eff0d44e7028f6551f0c0385efe1c2fdd1a38eafd0987f2fcf23a171f7c55b7d0046fba54077896edc4e06cd43c0b88bbbd7ebed3e69750bdf4313dd33d9d73afc07262ead26cf68cbbb9c6ab02271dd86d7ef4c0d9ee871ff51a5db5048cf74c9bc6a070ee13bf3810ec0f430d3dc3fc5c46be92798763c7)
(pk 7 20 0x1e4ab14eb43a328f0e90aced9d21656024a874cecb468559e3eee95c31a9446a081c0c87dd9144749fce9e5e37e45d9e6f068f4f7193caf85b054e0f7c1860d2ad7e9a3bb21d2f8059d37cac1eb8153131f71d33b3eafdad482e6ec99e0ba1d424e06db97d9d37a78550e3bbc9a67333c4e013476b5465d928db))))
(br 160
(pk 9 35 0x6d1927e61c0beee3ded2e1b681df621d36da41b2ec5630397dafd534b43886c4eb2ef2236e466966a439f8fb97e1ffc5382fb53b7a1bf532f277075065b8499c3e9de2e37e29abfe87b1e5593febc10f9ff07baabe34d049cb70b546c425ee717ffcd556a272d0c9976d08754fc8b8bc77c48fbcb9a85f46dac3f66cb710919f27147d3b1b744653877f35d9fe4e073a3f9535f6fe8d7bbc779f036ddee11f9b6889113dc5f7e94574d86c65465f3dc456e1fd32fa5dcf33503834a804a106b6e5288744e358685209eefb1fa9c877a52257953c0d6dcbab03279eabec4e89de49d9c44368510bef27a3f9d027bf6d5ee52873a2d4ec4f9b14597ccf9360bca66786e12013ef91813812b53c9dcde860e8d6fd4eadcbe278a83c3854decba3e7f447ed5c28f9562a35178d295fa1fc43fd41ef3dd196d03fabc9e5b4854d29df796795fb6ab8c76f7f4ddd9)
(br 115
(br 97
(br 167
(pk 8 27 0x23c10dfa3a5f581629bb8d33cf72f8fe561fc84fa530431fd53ecf5e67fdfa3c68430a00c836679ee713fa3427c978f786d74cbb8772a03a8c7ebabf4ab2f84da59c09aa54693e44f65df69bcd1c5b7b08c1b0cde834bd7b4f2157aa71bba3e0214ecf14e3a536a97ace388fe06f7a5e17e31ee08ff2f3cd7ed812ff2a4f8be5ec4b68a9dc5399d87f278607f256170497c9e2a3d6d2250a532db694cdb2b8c84206db6196efcb07aaba8f1a2fae91a3c0df9119397ea75a13a5621b378047f025dcb57e79a9daa7b93)
(br 202
(pk 6 23 0x3cdd2d79bd66fbac55f989629fd2275230dc3beeed36b773b83ebb3137a43539775e11827ba3cf607)
(br 146
(pk 6 18 0x14f15e43a5e34ff53b5e9f5db68889c2179a49ee3342558b63ec36f7de99ffce5dd76ba60fe8517b540cb737b12542f869fb6bd)
(pk 9 32 0x493da3c025594b8f4447737773a9a2af2d7b68f20d877217380c4e7fdfa47df860549ed152857f0c3b9100d0fcc68f32d6accf112f538428c9c4774f248ee3f150199ee727a9a373ce314e0e3fc5e34441797ca21b9f4697709356ecd2dff1b20bfe3c1b8a0d628bf1223dfe358ac4969a3846363e5dc4c225a2f4febc231a4f96dc25f06ed5d81c56dc36c9145def31a8f39f123f8137710d8f02035d9d64cdade3780d866f4bd5397a714f25654ba101d42037bef329d076853f98ee9fbd633cdd475c49e6a30cdaff1452bd79972983bc8bdeee9b441160e32428da588bcf0dd8ca2073fc0c6ae9976ecbb974453c1a5492465eef41a0cb7727f127f9fd863db681d04e2f2bf3a91a7d8953b44bf2fd6d33c1269cf86e7f5974fe3de73b4291f876e92c4bd6510397cc4b179ce21ddf41fc0c9f9564392492147ce23dffe02eba1ba360609c307c3a3ded7add04bccbf98d0bdff7a7988549bd1f9246b5505e2515d2f4fa9af609b5eb021d631191a3dc7eddefbd3084b58defc93475d32ee065c43bcfaecf3890337a6f465e821713dcf86f7bfbd74d3fbccbba7db))))
(br 92
(br 167
(pk 8 22 0x45e1fee5d0c944021dbad7804b6b73521cfcd1c279d2f9746a0e21cf7d316c7b81c384c8db442a1679bc536d098040eb65f7b16ec6b653875f8887423892d3e9bdb67cf39307be5fe968d4071f0b70f9d01f6a84cebd9f618cf5b0ea4c67979deb71fa18d4be2d071a13a1a6a8d9bcbbbfde9b1b69f4f28ca58a873e89b7ccf63d97dd00c344e83ec53dbfc02fb9f57e17bf43533d74b6f6543f05a7ed2826550cd11b6c5f8f378bef65b2eece8bdf72f9bcee3d624b62a5fda636d1c0a3abf0d50d483a8727f1)
(br 177
(pk 9 26 0xb7c83649b722f891f97c6a7d150eee2b0250818d06978b9c468afa643bb1ea0cfaf9ffaf038b5265891feb3cb4d6e45cfc689cf2de3ee2d46be9772d8eec652e75497fa6d8913ab72af7f690f0d942cb905191e5e094fbdf47decdb94b388d181524d1c538fbee9336e323f41be99771561b5d37be86a16790f3a431799ea13ec2843bb3b977b51e076bc8621f38dff219e9b712036bb9f43baf406275f745cb254921333ad97d977b08c68bc39dc9bbb7165fe738d35f3045df45f45bc91ea3eff63286186342c7892f9f419bf4679a8d61b5d308bdef2d44e9bd192a2306978a8f50de9bd9c4276340c03e77bece908da066d16b2b10d99d7b00c9c9d9c5e409750a924bc87d34412d6a9979fb93e7e2d078cadc5a34092108fa61f47bcec401bee3d317ae32c36076788ca0568e7f8a6c5ec5a2116a33feeff267c8bb979f467bd85e343200dcefb9f44a7a59f72d4cf344f62710c387)
(pk 8 24 0xecdfdc8300a36d7adc222f20f39a89d06c7c02b4fb92ef6d6258a20a48bdde860146ad787e50fdc829aa48e8b24eff877069ab789bfb9f722f71ee00ffb5ef35f06bef2b0d552d8913f9abbd8ad797fd62ed047779fb8d5af3ee5a802be6f798f78fb11f7ff1f94d82f65fbef0a01884bebb19d351fd8a61bcb83b6e1a956d06a7ffde2e71069e66a71594965c2e0030e95def5b245fef6757a52f25dcfcfb39cfdf4f31ac7c2dc0cd435f4cf7224f63f79850705e3dd77ff091890b487ecd18b83286715d8c4a643fe1b084681d6e5bbde1de9862221374720c3a46d2b9c2e9286cd9675076bdf0b79581c6a62b5175dbd338a188c7c17ffada1d31115f17ded7fe20fab56e68b9ceebb1df893dafd8daf3151)))
(pk 9 27 0xa111e4af697c4f4235750a8733c272f94e0d2a5efba5dce82e2f7fbd82f1dc68e8f6a4678ef7e45c1933d7e43c2f909d15d29e2351105c744a5c1f2fbfd7ed2b3a33fee5245c75e41c2ad58758da55832f9e17a6daa147c4c8acac7731236d10845256ec68f8745e7da4b6b2cc45eb62e10a7a1943a51abf050ad1af7ca6953893e2e8f81df860e93d351f0e981c37278bcfa857a6077d8987108198a62d2d1f05c02275f31a90bdee7b3126764f13ff989d28c6d7a7dab1de1dd79c2a52bf27a1e741a032ee2165a84773dc127b32c770ef8bce20ee959d23e214f678717381e1d43e6d8bef26759e3b8bc678479c5fceb12113b9426a38b103af275b5627455ad5a5508331747d9d3c2bffbcfbd1f5836accf179cf0e2a465e9874d1f078ea1ac09f49e211a0d09b643538fe153dad8e05695962f16abf16c0da504b3cfa0de72fc1b6c0292e73efde15856743fbc8984e864fbd)))
(br 171
(pk 9 26 0x9d7ef3e4c939b80d1f38bef1a7d28926a638b77431471b91b181e51c1b36dd8270f4c82e0365b191afe23e6e86bf414776380ca7da43bb3f26f0e4dd6c8355ceabb635b13c351a6964d7e8289f8e4dc0c577d2894b54d2c309ca70f3fad33a30eea3b4a55914428d84c7bdeb17b1bc83e735b286693688489658abbfdb5fe2429a793f9dca72884f49a194bce7f205790987cddc272322e279fed288d21c398c4e5a88a5adaf78ee53ed14e1d9642437d2dea85a1e8f9d45ec60d5734a1a74d7eb765e24b776e045302789078d3130cc58f3eaed041a5729d0576596033f0388fd83651b09d42d5949bc1fd345e34428622558cf1e776a9a57e62537f27a23e65d939a3643638bcad42455f75b7de1fcfabb7b0366ec72247abb43906d501e9e829f4e60ecb2dd3f9f5cecb5d88bd99cd2c770fed8051f05d0565a1d6944ea2f16a35f)
(pk 9 29 0x9e2645dafb47c00f1c3d6eb4caa207fdd260994d464a2b02fb47d6a18d0261e559143b6acbe8ba4cc72f91454a2fb431a3bbfa2d871a88a9e1e22cb9a4a25a350ec02a108fd905ee7d43abaec5f2b9566f3e8af1e7b9edf65e4fafcdaf7c496e82535fc6a5a6973dd0e3d795dbec1cea13e0b145e353aa6c8a5f46398c497df70fe731aa843c8cfacabf5a07034ae1d88afd044cbf542fcb13c2e920120f8b709779457f891a9f50c9f22ceaec4c0e828726d7e4e01fc48d40e0f112889a1d1b3eaf826f76d8c4f2ba56995fcef20ca5cad40e89db99da784e028279d7644dc4cf78a0ee51472f075cd42f21e2785ceac60989eb45a9a85e3bdd87707add8c0f130b6dc9d9d7dcfabb3ddb13fab8029b0f1e96eeefc87d52fd2dc694e1ba1da5138ee1b26297b2bb22b51d792658a1d09bd85a77039f41f6c4ac4d36b7735f3f)))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3.result
