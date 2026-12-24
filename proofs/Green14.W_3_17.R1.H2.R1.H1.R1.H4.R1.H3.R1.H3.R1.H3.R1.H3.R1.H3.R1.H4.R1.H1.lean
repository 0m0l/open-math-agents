import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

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

private def cellTable : Nat := 0x10007d8002d9e879e000b5000613caf21e678e000e5000d53c2f04001b4efbbd0003c800601dc76ceebb5000c98007840008a0004b0001b800089d474e00024749d13aae81d673e001e90002d39ae61ce72cebb94761c9800314001dce3b8c721c53b2e21e270e001b50007c382e0400108dfb7d0006b37ade400142001986e9b980023400170dbb6c6e1b5376da40013600093000ea362d8400198d7b5c6c9ad80050c00244d5b546b1a9366d41c269e001770002f80013c0003e0001700008342d01a267e000206799d8000b19c66cd1b35000fb8008119865cccb2c691958001d99464cd2b25000d48003c99063cc8b1d000598006b4001ecc5b146318931ac440015e000d46198580027400340c1b05000a0302c01845fcc3afd000f88004317c5ee000410000a8007fc0041cbbaec5e1758000b9745ce000385c9712f2b840042200019001042dab616e5acb7ad45e9698007316859e0017c599658002f40025cb1ac4591618002a4000d4afabd0008d2baae400290adab50004a8005715855cacaac581552faaa1a654e00191000ce2a2a84003ae001ca5394d8007114c52e001ae52949800184000a6002210010328aa24000560000850941286a040044a002024f93d27e9e400452001ea4e939800109384dc9da6c5193528e9a1484cca7a650009e800241304be000a44b92d2629640029600087000762529440029893a4c4a9252569240033e001c9000df2429012247e0017a4791d8005e4001a08da34471198005d40021e000a64591522e8a11844c91a250001e8008011043e000504390d8002010c42e00118429098002b10841e0013e4190580061c002c881a05000b3202801043fe001550008f1fa7e4002b47d9f50010a800188f83de001c23d8f5800760f43ce000743c8f1800154003c8779dd000371da760f03ae001103a8e9800654003120004700105800000e438e0000c388e18000e8e037c729bd000f31ba6e4000e06d9b50003f1b26c0e635c739ac3a0d51f26a0fe34c889a4548d18004dc001ce00182338cd19e6640034a0016e328c9800578c831c6598d000cd800688c430e000aa308c18005c8c02fe0016b000b6800458bc2ec5e9742f8b918a5c4003b6001c62d8b5800160b42ce0005700033162580b22be0007a2b8ad800388ac2ae0010b000e7800134003de000050010d800068a428e0001300007142500a227e0022b0011313a4e09e26c52935001161324c0a625c5392c2a0958006c89424e0013824891152480aa23e001570007480023c00268459142308911a4408e21e000cf000b010a424001be0018d0002e8001cc000d03f8fd000188007887c1ec3e8f4200798001f0781dc408ec208751063a0861cc5b8e5000c2800548701be001b9000240da36400378358d5000990d2344002d0338cc1b8658006c4003ba001f30010f8008486017e000fd000050ba2e05e16e002190010b0b22c05a15c308ad000190aa2a4003d8298a4188518006985013c3189d0004b09a264001a4258950006580027c003f2001fc118458005604410c2388500044082200480fc2487c1903d80062c001901d87500063800638380dc1c86d000588006ec000c8198640d03180065c001441785c0c02d06a164000da00035000148008340043a00026098258000f82408c138440a021052104003be001d20781d8007440003a001fa068190360c01c05c0f82c0a815800704003ea001b6048110260801403e001460380d8005fc0017600083000450120400a01c0580c030050560203c00c3880434001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x200000010000300010000000000000000000000000000, 0x42169421c44240000000000000000000000000000) ∧
    ClosedState 279 (0x10000010000300010000000000000000000000000000, 0x200042169421c04200000000000000000000000000000) ∧
    ClosedState 279 (0x80000000010000300010000000000000000000000000000, 0x210042169421c04200000000000000000000000000000) ∧
    ClosedState 279 (0x20000000000010000340010000000000000000000000000000, 0x80210042169421c04200000000000000000000000000000) ∧
    ClosedState 279 (0x20000000000010000300050000000000000000000000000000, 0x80210042169421c44200000000000000000000000000000) :=
⟨(br 156
(br 154
(br 143
(br 145
(pk 8 31 0x46674694f71a0a580078cf52cd18d398d146de1b1ce693666cee4dc37d668a5b8fee91073d14091a0fd6e34917ea95599a6f49ad7e73a45e2ab719d258d6ce9b95ce660329ef48fce76e99a5a8ad6736a49fd35b0c7a6f2ba9c4bf71366226fdec33ad7e7545ba184f0fd67de6e7ae588e087ee646a9237c48fd849b2253a37c9e926d99e16ebcac416ff26c6cf591fb14f682917dca7bd2e73d65fa6ce7ab136a95e5a76547a555cc1b1dfc66d454e639cd38f5eae39858a60c1fabb78579a760db8ffce326d53a678f733d88dc4dcf34e964a86fac5f15ec060dad29cec94d653f064d0682d7eb141c7ca7896abfc89)
(pk 8 29 0x8d7dc67e35f725df79d14d565c7dd364491ad64ba888d53a6113ba48d3d136aa366c8a444bee1b35cdc95f48425fe8aaa90ec985ef54495e4372acef580df6a1daf698fc8a9e9acfe672347f5ec30d614b7fa9ad0ea8adc673df218697333da8c677b5b23f8fd68a0a7f4da13da448449ef3a1bff0a6fc73b2fe96bd4e289aa6b7ac3a53c95eb9b8ec4db643aab29e1b7ad9cf1fefdd0e86c66227fc6e2320aecae0285ed79b5ceafbef35944a0dba77b2e448ba4d12f5a0de91b0efcf1b96e1bff136fcc8f9d80de9c896c89b2be51192e489e9063bdbd644f90d8d2373d63d4a5f8890dffb2cdcf79eb35bfcfe7bd377dd951524b59c578de3))
(br 118
(pk 6 24 0x47ffce6b75fa5ac4e38f01f2a9682b135ad699c6bf0723d62747ff19e86c8f224cf2db6920f5f70daa2fede2925c9fc84da463f)
(br 163
(pk 5 18 0x2537f299b5edd2d3de6b0dff97b0c5e59cf69d1ea4af48746b66d)
(br 173
(pk 4 12 0xde314120c6ce74dd1e077f92edb7515f7)
(br 166
(pk 3 3 0x105e5fe57)
(br 169
(pk 5 16 0xdc0e1e0ede95e136b5e3b5ed389728cdcda6b13ef6cd68aaa75)
(pk 9 29 0x4aaebaa1ba5a6e41a6980d98cd4f6b8797f9466a419da6947e9bb2e910f0def4b7557319bd21bb4ffcbf2241d0dd0594015fa55f71bd687af416224e7eb0896b0eaaaf6c437d9a5a35fed71d112b135c920db3a8cae63a7f19c6e8d718ecd9492fd5d1f539bd626b558f451c60de0b452c44bd61eca3d7c6f6b45e634e66b2046682b6a89537f8c8d67fe7dd154565299d915625aff65b620997b65367df7654b68a5514e68d3dacefe6e2578daf7b57767de4a7bc26b6983737a5b5f975514b9969c6b74eae414892e3b65c955a1b8893a33a35d467d7ad15511278677bca2c59fee6f674397ee704fac554ef7f99635ed2fce97faf71befb9867de29bd49f75eb463e339446746a59adeb37d95ff5f23e8d1eb95ed65c44fb21cfee828d69ab96e33bfe3ed93fd625fb3a3e765f8f5fdde94537cdea89e18bbdbe7a2ace5ddda91788890a577567a5b22db114944673b586d8bdfb85e8d5b67cb78a9af6c9ac94b7534e4683ab45f4194c8d977e37fda4bb625f49069cb6d95566538891f7cfb69537d1bc71e1a2d23e33576bd6e1a6d25de805caa613be7bc7a96fc868a2df8c6e9126ba90ee66b5888907)))))))
(br 118
(br 145
(br 139
(pk 7 19 0x107fd222a3c682b5eb1be33c1fa5277294165398ed7e5fc7c990e3ba9deb2939a35358c42ca2b18d4b3025697aaa2bf336a78ce6667a37cb116d45fe63f697ea57705e8595035f1be14bd7c6b1f698c8654266340ac507ee31a09beff3a2be4c5adf141656a84c3bf1a0456cb2f205fee43a47731db)
(pk 9 27 0x5cdf55736631393386c560deeccb1f6e87301c99065e52d1f9ea63a6b5cce946fa31e906da0222a721792d292d01b5f766fa3e118f9ffdf976aacf9016f8ed1f7309bfcad6c5842e8c7e818ace4da0b21d88aacfac42f956a109f18c7fb9bb4ddf73a17b3bd1b36b75b1d33e78cfaa237ebe30d0123e4d2ceff59b494b56eaa5b8ac2f7846ec3f2b8ac38ec3b7338c0322b62454e77e1d8f85140915b177eb85beb9d37c4d2277a1c94d72b39aa8eb527f8cb30cb76b119a1a3da0bfc6b3f551d617f4f5969dcdd8af43c547654963b0c6c55f48948779702f62008eb461deec81c125fddc6aa3b24454a5620be4cb1b2966d1d802524b2a413d4775a0c5f778bfd292e49194f234ee4c2d1ff19447fe78d9c61de1cac15c9488ec92cbbc72bd0396bfb64552f288d547a1b5b1d9de6965ca4a0a4b9297a554e2b47dcc25a1cf7dce6910c23133dacce66331b236a8a24a58f18f52b8363))
(br 136
(pk 8 28 0x2fffc8921cc908bdfdd2f20b91cf03245bb112a78b1dda92fec22f8448ce54511bfc1c46c717eb12d976d5432361ceec9819a9ce3b015bab3529289144b4e6aa8b5612feeec36ab25b9c759c26e64d6fbafe58683e7f5ce89f2897e76c31341aee57ac2876e97697afe3e068851aac68cb1a66423b1123a26b6fba5f1e0df39b11afee3b9ae8dbb0eadd48677099efba3da5eddbf31bb7f3f47cff7dcea7637dbb47d378a6bb2e7cd154ea8b70b763b288d7693ee64a4819d4bcafe968918a3a37d2ef11be6b13825badc78d2e4bfa887568fe7641750ec565a3a8f39ff16e50cafe5e5fd50d0df18264089ade34533e4b377c7026b133be1ff8fd3772f37cbf3bc4d618fb79cbf7dca23b229eb095ee1a6ecb6c43b49fcef6b9be564bbb9cd24ea8d27)
(br 158
(pk 3 3 0x16d2f1fa1)
(br 174
(pk 6 15 0x4b7ecc424d56fb915078c39fdf3c351a06ad369c6fb8ace63d37c851aca7436464517)
(br 141
(pk 6 18 0x4e7f8b8347514663cdf23c89348b49caf96263fcb4844d9f968f6312b920c432d184c6cdd3ee16e57aaacab3d4a97f4e55abc87171293cb3ee1af5db)
(br 160
(pk 0 0 0x0)
(br 143
(pk 9 22 0x49119f9943f968f2551bd626b446448a779c97373efdde143bef1d91e5a52a7a9d1b2c0136bfd2fcf40c461d42aa6613ad4d0a7cb4d5513c1a06fbd58a792f6c872b137411f9d5957224ddfccff9050ecf394f95876d5a06313f9a3ed91ea312f65ffdd0313b9c8fd39ff1b2d61133216cb1589bc5947a951d864a6a2bb85af166e5898eb989667fc76db25eeaad559c4ac3adbfc4d1abb96d0eb0bc773067fcec6c19135b1b35aaa2bebc2bf288197b256dd1f5ea662244e39db7dcbf1933935469fcde597ea24514bd13e4b8fa51c307a7f0e8a2247e9721cc85eb352f77ecb8f6cdca0a5a53fee3f85e8a009ac987a317f8ee8c8a9f6dcbb1d176fe36d8958770a27afb9f47eff693ee4ebe21dfd5f4bcec387623f4d2717f626d3fbef4e14562578873b9f3cf255387ffe2b8f9f504bdb4d34da3d0047646261fc899ed8773f8d8006fcdb0e2b3fc44c556d155fca3ee44ad8cbb6fac918a57cc8f5b12de3db3d544ed87243f8ee5643e791571c163fdb8ff94226295f922fc36da9e3)
(pk 9 27 0x991e4a3219ab788acdf1ac9a347a8e9ac690b3a8030efd2fe29ca90e4cfae58b715864a5eb2ffcbf0f587159f7afd1ab602a55f9dde5fa56e97efff1cb78acb95f2c4699a70bd994f18bd6fcebb92ac444c7bee5789ada3456179edd312c513b77285a4dcc92ebb95e672d02cf2ed971d7ee17b76be41cbccbafca25b69b75f71d2fe3df63e3ee198f7abd68f8e83fcdcaf4178a3f2d1515b77296da5065a3fd15657d4ac7b77da29e842ef7e423a29eb658a2dd55c0d2f556704ce46556b746cb6547ac2b639ff4bcec26babff290e5fbaac4ed409947b679be653b23e9caf8d26b3bef148bfdffe9963eb65fca8fe4aa52f0d2bf1daa297fd6547c52c4a72e5b3aa45514d478ed054e811365fb94e327f2891eb6fba5eb45fd8b3c8aa4ee1d8b1f1d975ba02fcea71a75fe949caa9e3db22b2f1d653f32be3))))))))
(br 158
(br 106
(br 133
(pk 6 21 0x1b5f7dfc7a0474ac45f95ac72a68f7b7a0da66b26d52aad2af196dc874838fcc734dae4e36c91628d1e8f72f6752282d33591b77192517d2de506bd0f)
(br 171
(pk 2 2 0x20dc687)
(br 151
(pk 5 20 0xa65635cb7f9b29c88943a9ccd0cd93eec34696e745bf1e5cbb3aa49ef19)
(br 161
(pk 4 8 0x1fe877e966b45193de42a7)
(br 145
(pk 9 27 0x26fa79412ecc3070c7fc838d7de71cb53ebb87a8df67d649ca7fbc47a82225615dd1a9bbef699d03183d7a9e792892f32efa3bc62fb442ff49fe641ff2f2e7669ff7a1158143b5e92cbffb5c2f5bb335e0b78c1d7658cb6c31d8a2fbc640a1ef43b2eb753fb29780a073f55b1dc0172f62bd4b9ecff5eb4c7484629aca32d610aec024c241d8bd93ef19c7e95e8c401324fb30f7fa40ee3ff19cd1d061920a8d0d8892db1d7802ff689afe4762fbd3f78d7985ecec312e244ebca080a42fa03b3f5a0e58ffd781c951af29ec2f005e93ce0aa79eb7191b94cde4bb1bfe86f2f1ef174a6e53c75b297652b1269f8d9d37a4cd7cf6413e30dd4e4abd689c6d79738e53d9464328432cc7497c685e7e6fbcac0167c4d014082e167ff98e9a7aad8ee17b5c7fb35b698d78aa138e9a3b6e3f1e5ef6974047466643b1a0e9d8bc63eb9e65aeede1867aa699af69c3789fbd8873d2aa77f075bec471def63ba456d2c4de42ff12f4cd492c6bd88ee7f158c365426035b39d187a039d1124a6b19418af8cbd2f41d066b4d1d2338e3f82679e7d679825f54b66419e80e94d35e9eb434e20f05305f2563d7af621fd78cc301dc63274336f3bfdbf)
(pk 8 28 0x5d9e7d60e1726647cd6fcd73f4698e865a76881fa3f821fa91dd6c22728bffa7d2b5b469ef8a9a6c3365e52c6e25ce8b4743771be838e4cc5f37a686e8d2d5b1d0d9ef79cb817fd20741bc8cd68756fd6331b9970f3a1b8cc4fabfd30ebc968ee310dd34367bd95248d7b625f98e735b696fbdc6ca4c298be964bfd53e3a1b3decad6258cfda2f8a217ba5e865d827ed358becf92a3436a7a9c43b67b7ef2d791f4be224940e6b8994b2bffda21c6af59f1e886b64a76a9d157dfa64b5b3091a74f7a10f287fd3725cf3ae50f7a66ca099))))))
(br 178
(pk 8 29 0x74cc4e2d25db0c476b33af14169877652709dac663b37bd082a0de26735a6ef68f5359f36b4d027f19bb7fc66e4653a66834d3913adc75b4cfeff418a0ee7ccf66ff394ab4dbc6ead4d5dc44a5839612d41698be3369359b474e44e71d5f33fd19c5680bc45f39a68c5ecb4d9464b7277f9cadf91fd6e7e1d33a7bf0b77d7fa9ce6cc91d7405e2b13ead9d67da68f0f9a1d5199911cab46fc3669439ef5204e33fa7df2867daad14aa9efcdf10e582733bf4699d2c75bfce9b29e73de733b31c37)
(br 171
(pk 6 19 0xbd25cface80a9cdf67c75348ce68d374cc8cb4776a7bcd90dbc59f69bd68e15849731359b2dd1ea68fc4df78cfa665a3f1d65399b2693defbc368d43a92519bef7199)
(br 90
(br 141
(pk 7 24 0x6f7240407e881f2f48e7802d3c7722bc8eb1ded9b48d2ef28decfb11c8bc967388e29e1ca7e6503f475c6edb768670f4adb91c2ea68c7b2c6bc8ca45a7adc7e288f54e80a546185e7689b5d6cebed4227412d)
(br 161
(pk 5 15 0x3ef188f57699a9c6fcf9d2321a54773f9acff832113)
(br 111
(pk 6 16 0x10af6dbecbd62847e5f3f877e326e5669931c3418c658b1fa3f295b7210db82c9c4b9d33dc63a0e1123a474d2ceb519)
(br 145
(br 155
(pk 8 27 0x3781dead1f5b4c80c565ed3afa9af2f34dc86f7aafaa9ceb3c4ef9af639f0f526a6bf59867350b34cde956e6d3dee045ea9cffd758face50670f6ff53f22aa43d1d640859b4d752b71863a4e1bda73663590a059f1d6323d4896a59d0de448ad220b418f4e57a6d35c122ae31063a72f1c0ede018ac822b39d7b902f166334a1fe9876c43aa4871580fc6d3d0158bdecff3f39949b75c474e7fac4e38aa9da4ff3b7f01c235b387febf9224825f2920d99e4ce58ea18f4cde542b1bd9ac41677)
(pk 8 27 0x75c55016b8e94aac4309fd182cda4ab597b6e17dc9e59f1dc11ebdec550200c99ae67e32348e097b2c213596a0d2eb741392c39e73a59f86b87ed733ec62a5ea19ccc0685182c43c5729bae741719683bc5343c73b80dcbc2bd4bc7e8dca3ac625ec7b0fd0d3db3c32b8e7f8a994fd82b3ccf31133d631735436f423feb9aef5324f9c7679f9e3464e67e6833d4ac43e34ab3e9a81ff3d29e6d5a9df1dada6b44a5980decbd22248df1338ca44677fa0adac483a25a9969988ceb46998ca9371856e6b39399d09909fc412f6a8c54fe689fd43dcd1333fc42f5b6f09c885d97bff136b9ffdec8adb87f0b5b9eacf53a030f286dd224bd8c45f688ca5ad92a3502a70bd96f47f5a651d4b2f7fce3ad5ccb69a3f935240ca9ed2d3bb3))
(pk 8 28 0x13bcb4cb47e526b18a45e2071dce60b7af9e367d4e3d17d0213c1a68fcf5889ff258996a9d35aecfc8bc46edbbc45f1335c10bd22476a1b7539aeb73ffa797d6f2f59ccaa45bbb41c2725fd3a106c4016b89f19fc74de13a13b1dc672f76ccb6a861ebfaff7b3e57afbd0652b63acae46f1ea5bd91d29214d0eb93e9861d187942f81d352cee5edb13ad5f792a3598627d66ff689fc7e3ca1fac42d635cb089739e66e21839a64c94f68efc621e546b75056d628c27348fd22d32d3799)))))
(pk 7 20 0xf5fd05ad91fe919331bc373f889469d1fd48ce9795af7cbc28a95ee9ac8d24e365dfdf57ab11f59c652f1dd3049f2885d9582d630e5e805309eb5e82d621ba69c674bba1bc70052a927e2edc6fabb82d4f1be5878848225dc6d71098a6bc5051a6ecb0c31bc54e637a1a48971f72e00f1909d2494b30f0707e271d8372b820dc98027f3ca5ac5344e840ec7)))))
(br 84
(pk 0 0 0x0)
(br 106
(br 166
(pk 8 32 0x260df8c790f38c6e5613d79da8a27330c4ea69d4f21f909f898c47594c05f586ecb6cb6ed4087e6d58596c4f3063a3dcf334d7b99de1e9f2d12957701b619b2ff34b4d30194f3f0f1e94bd62d220ac6db8c449fc4d3da0db477e5d2cac27558c230f0fdaf3be97b2aa9ccd94b6c34f630d8d013de929ab73a9dea40f216b03ccc4e011aff215879d4b4d63ac716153e5af488939cd6dd0f41451d0dc1c1b8372bebb1fe1cf7a6ed3630b58ce81e4cd67e635ad9cd2a661bcbd051a13d7ff820617bb8cad4ed326778fc3d6a7539d9efb84ea89c756ca4c9fe2b1620e4c64eacda2b8c743713de82d03fdebb9193454b77de536ea0d2cace70af8c672432f172cf5b3aa6a2bee3a2717)
(br 133
(pk 7 29 0x180d8efe9da63b802fbdb40a540f3a92319126bdb4ea7bc313279539381c0f6be31db297e27689b63446dfa981786a93c81ca7bd632274794c278d8a197b62278c8ef4cc9125aa73)
(br 141
(pk 5 18 0x4dbec5ba9b8f59e6d69a54449d4e7228ba09683437391d)
(br 178
(pk 6 26 0x16e276e90dc2f4d3fb19f99ef1947b28ed54638d21af443ff1fdc85c63b61128c02b33dec9a91969d55f191d90ccfebc27d73)
(br 174
(pk 9 28 0x7fb3043fecd05e4ef63321fafb92c87daa89ed9b8fe7d42971fe018dc7b5082e013f9333ec41342d62a2874c5a254bde881bff1884f440fd35b45f716ff4c358a08c51a74fa950dce6d132a2a53abee55b30e77f53e1bbee3d5eaad154f7b46675c9c734e3430d336874640c7b937939dba39dbaaf539cf4503f583a4dfaecfb135cf5088f4d069a7d09afd1fdc738998bc4b4fa0ad4f2696733ead418f45c81b90564f8c6f35c99cd7a52ff3fcc4ffcab758869c6bd0f43609a257fef55a9d1f2ff74270e7302fa39e68c694a6e738f5985bf7a6109f91e91a0c56dd3eb9cfbf1a6e73f48a7b4462bb9ac1e746a9c2e87419cedd2c4d626fae341339694b11b42bd73d702f1206cca7e90668f5937192ff883c673258d1b8538dfd6312ae5ac22b40d77652bc3f52b714dfa35623d21493a6887a6bfe4af49159cd0368a6e4d7a66ab1d35ea7a35773cb8c05418e8ace77e29ee71eb7fe8968adc7babb0f0758bb58fd3fc87cf387bf5b2a08f45ffd6036f39f4ac3c4bb59d489)
(br 182
(pk 7 18 0x370698fad5ea885c17818791a3c0d1323547362d0dea8f7d84636793862646f9a431aec1576aa6d495b8c91afd1e9606939acac6365c75b857eb7231384d2def55358cf0d4789d632b4e2fc3bdbdf8284f0213992185e1aa732bbcbdb3ed72375)
(br 82
(pk 0 0 0x0)
(br 103
(pk 0 0 0x0)
(br 171
(pk 3 3 0x12a1b81e1a27)
(br 94
(pk 9 25 0x1ae1ff504fa371f82e4cfa3f17762bd692fd6886002e38056cb36875d85ede0b61e1a6bc5d37d607a180226bf0363c0f2bcba49f41ab11127697b2bc62f1252d132721c44ac456267f25e372fda6792b3da1ad217b18631f8363dbfcde29e70ca535ecb85e174ab6474512ddc2417503d046fd71d1debf631f8ef1725cd4aa1def162ab03d513ab4fea3ced18facf5bfaf42e95461d13a559ec68f37a44abb61a4a6bcca49d4d7bde1799b0297eab778373a9bd25972b23cc6178ad24ea5d8bdc131ea8ff589cea1a225b20798d1831ae19a348bb019f7068de378dc1bb187a3e7ea678bc6fcd968df2a8735cc9e49c8631c92da33afa415df9f5fa9fcde273197e01a4150e179b2505b73e98c051f8895fb586fbf246546d179032497db9015ba49bc37324ab590f62794a86e875a2effcc80add240dfcadd0e5643cb9d67b)
(pk 7 19 0x3e8343d152abd29497fa440103db4b17f1fcd121e009d967edc917fa8ac44af4bda2a06d6bf6bc0f21ec5af3ad144e5d9fd2d04cf314a86862c060d27a1ab66d67c4d24bda2fac0d009030f7d7fe31df87fa87889414537834ae913fb2189e80257e467cd7bfd4fe0088935ebb0fcf03cacd91eb0f5ed5e7acff079627ebf6317e1eb1b69122a18877a4b8f4aa3)))))))))))
(pk 8 28 0x1e44d2c160e6709958fd34f3a6235a1e21ff19993ffc47ac99da5a438d32b5a04ff3cbfd8f15041593aa23fb8ce79b601f5e8cafeea05552afb9c9e966328b7a4a8564f8c58935eb688ed496740cf1b69392a7907c1ad9af3cc1aec27e14d1eb9accf2793f19139ef09e9ce38326c387ebbf486fb6d1589fd02779585674b657c649b44cce695ff0936c0371ac4bb0ff5e40991dcf2deed0c839d2eb0ebd2ad1656f3b44a5bd22b29db8a4d4ad563))))))
(br 102
(br 134
(br 135
(br 151
(pk 7 21 0x8371962448e916da2aab42a69be0bbeeea1dc933f54094a0dbf4cb90eb6297468138d3c339ce6cf112bb9dadd7dced09e10ecd717389df784987a74a699f544afc304ad80b754d7a94c27042bfbb36cccf05bc5e12e9da8d25d1f2ba49f817268f69a532bb8d147e09fca7d1123f014bae3650ae4ad)
(pk 9 29 0x3f378505a6e3296d198b8951518623cd2083a020b81f3da6093263137a4ce4217699181caee65a1e319d109eefb8070ba02820f6d389f3006f1d1f04b8c8e71c577ae51d431e55767e9e34554a43cacaa751583cb59e46539b15c8e070ba35c63d42eda26e492494b0f04b4f65396f83bf2d37191585c76e32b94e497d5182417cf3969e5a1dbabef6c7a84cd10b1587a448274b42b6323048ed9b69eca05d5c8dd43b6f924941285a7ae191260d613be9ec8e63698c734561e07ee1411ee159d9d5e104b2d89f704acf420792e34d1af968e25171f38f8acb50e2173698f5fb9f9879c82562cdb2bc27e14b7c16193ffa1b5c836e57365c6d0b1d8e03488701c559f527c568fb19628c7b9be048ec74a5e78c754832b9c8b8c61128648fb94c8e092b92db237a864fbc0c7b87edf4051f07ee3b982c1f99821fe7c72413b37d2db44b320b679b4f525fdd7b1cc1c6baa2147f629f4cf2134d8c421db9256eb8d9b757d0b249150f02bc2330914fdc6d497d6bcb6c417d704c44b6c510a395))
(br 111
(br 105
(pk 8 39 0x3237e3d6d9f40c8e2240e2b6785ce2d73bdf7b74afe1404737267bf3fa39beebeab657719d3eeba3c26741b9a549839b3c24c893e1f9c5af745593ef0195c56953c7097ab2e418e6afaf1f78f852689a12637365ce1aec2639827e806025be1dda7c78031d319ca6afabee7ad51afe12ed573678e5db682d2464ffdb706369f84af1eaabeacd8a616e300673956a0cb3cf57dcf74d3965c756d7d473fa5f56d22b9b0cf28a98733deab5fe38db24b52ec2c7a8edbb3)
(br 89
(pk 7 28 0x7d5314fef3b3e800db5562754535ed78992998d250563060898346471f79deecae5369aacc65d8f70590cc8bb53d372300b06953396fd2aa472f8af1a4a35eaeaacba9f78e5dabe80b76f4a54f9b708ac978c57ad96d5f6185b63572ecb6478ba54e6762e9eeab0a35ff41c7d6c321003b62f94f653d5e1d7a0c167ccb6a685557a5e3b2edc2679670d1f)
(pk 9 32 0xfa339d993d534b17391cb6cd24671f0241d1a42a3c5c3f15c76f137fea0273aee674aa5b77061f9033219d74905bc7e31e273fa0742bc74d5a9be822bc782d25ae96f0a3e679f3c72cd49d0c782d5f2b90ec5e2d789856514a8ef8aa09f35466a67b9a0267c90ace6b6f146b5d1e47631f403dd9d9281de16e671c91cf76953d4ece398ccbfdcc14ac959ebb03b69e65e035f558b3e1721a0671d4cfbba4a57f081cfb2c536e8fb8eaad0456d7bc7e8bb8f131cf769a8d25325b0b0b9f60c5dab81cb724859b6864f504e762bc7824f4b18db2c92f547ed91f9f35a5c3f065ea91007f56cb6ef4a90d04096320d9bc75505dcdbb15cbe5b9639b05f0a31de6d1d39336b9cca6964a828fbc26300794493e7d9131bc7024cf90c5f6e9d81c7f9e67a99701aee04aaf70277080b3b9538d287af8e8c420704893ed70766d2367806e64072876cc667d01f5dc323cecf5002df23f29e3aaf76e160ab1369e94b3d47e6d40476dc28d2890c95bbe1155cdb0c860778e3d65ebc31e56b99602af9f3679ea67a1a340ecbaeefbdba95256bdd971)))
(br 103
(pk 8 25 0x42fba3c4ab4f53bc5c1726070a657aa0b838ce6b4ce5c6a47e1fd88531e166ee09551a151a6fb7677a691c5dc67863f60a820ebb2c15f79b5e18f005188bb999c5f4b198382f5e02e3d8c66074347ca8898ae8c853982ea8ce3d80f9f78a08e8aec618ede68784d325a3a478f13235b8f0c79191c1e3a674320f4c5a7614ea8b87d6c421a6c185d280b97828851e532d53c0b6302fef02c87740ee371)
(br 99
(pk 9 26 0x1fdb8ef3b1861f51dc7613bd5c4d7eec959a0b4e24f6e9a3b6ec4c744bdd8c51f13257dd0db0f7678e9d525af2b96c04710c9dd50c96b3ec6454ae8c5b67c8c57f49c347fea060b454ef4d252196dd5244d6a0e1de5fd3b2c15034692aaa3d355f23b7642633bd15044db57269914e023b09254575b9fa2a25fd3b92a3ba2b221f9d35eea5a5bc91de4c8f3b2495d8c63461dc1c0babc62bd24774d6ecce0715d092a543bcec8c940fe911c05e1327d0323359c31d82757c79af039d213bc34d251b7d36e11a17d36ee892b76d5309ed8dd99f5eb529bed505a4eae917d4dde909d4cce716ea6aa9d5bb25322e35e0e5beed9e7aea896444a03fd5d47b21a54077d0b85915679f8775503ad01ce895831f8edc6327795d8c479a1e033f4ed972ec7593e636d46b7649e30b9281d0a968a9de09232b)
(pk 8 28 0xac3d344ecf6d6314bb25d67d5424b6b1a10858fee8081faf1b7e8273f7109d26043f7a9f50c87dd8a63c38bd5be38886d9eaea492bce39c8991cbb3ee9547ed8effa731d5c41e31d51d50cec6d5586d96a4bb4a90cb71e15baa68a6055475717d662540900c641e7e754285171a459e952392571ddbb4781900cfc9c633acfa8f2b1d89511a93f0ec9d5f6bc8fe11d3e8853ff0886df139d4633b8ef4cfa2b139c475996c003327ff4d6472dc64774936b190a02af8e6163bab18c910590b883c03ae001b9a54ccbb7a494faef3c5f77433af2178de10cab939f7aa46520f171aff09eb7a5040307)))))
(br 118
(br 186
(br 135
(pk 8 30 0xfe405be3b6bc16ab130adfd9e715fbdad784eef33feeabf4a4cf7503bd48e8f92e3a8d853c9f2812c671c4ada9a25b60482c761b0ef5ebf18f2a3f141e15a3e71c4cdf66679f7bf2553998ff5442367546679d4e38033188e2a3aa38fea42616048b8eacdaf0fecdb423bff08fa1a423a6d39c8e667564f8befbc3be1419077fae36c7c478a336ea467f18c3c7f5a09451b0841a66a7233beea913f82504ee545051ce4e3f7dc2b13aad95eaaa1972fce23bb88e341e296615aeb7ed1a2fb2ebf4a331b0383abb3af4743)
(br 104
(pk 5 15 0x9633d5ae3b78562588ec8e86dd8ff1e6bac6d8858e1fd48fcc79258c042e27)
(br 145
(pk 8 30 0xd724b6bef9e5b4a9a1b3599e8e6b986aad79624b7ec623ad24eec4a86251414e5f725429a0741553112515236ec7e63b1b724adb8d22469a4a1b03ae89284e96272aa82951d31fd23e6d6b82dbe257763eb02124240bcf6352376ba6fbd47dcbfcf2d03a17d3d5bb41553b84afd6ec6292474d0c52b5ec55436f1170945a16914558d988e37d630310c84169bae5050259895b17233fba056c3409a1b147b39d22bf1892bbb392ea14942ef1551d412d6388cef0482d05012d31e5)
(pk 9 29 0x3c2da8d332533cc67e7f50e5054a2527429acfb1e31aac8902d975e5bfde57eee6e13f91eda93c68d33cecdc71c79c65afb8990db3da6b4890adaa95e73b2e6a26e3393bc433bfaca66a78655475621b4691ba8670e258a31c6937ca651b5391fc67a9d5484e09effe9c31deec31dbbdae360a7f3d4effa71db04f8eabe809c64e4b8ef3ce4cd942775468cac6a55e0efe9bb319bb677e7d4a5bf18be75473d2f5839c45ba938c8c3fdfc389cd93bc5fc39fcc85f6be3e0297f1a47cef3c53543b72cf8bf271d751194150846e3bf4732ea7de72dd2ae22d7b5f56c76fb9ca3ebf4544e8acc8f675ca1a33d48fd6c0d0b1c463afca9c6f1e28ef05a9c9c95752d9df24d3cff016bc473b6ec242e0fda117132d0d8ed4f3f6ba02a3ebbbef558894146929bb4dc9c2709dc69c426b2d410732a6e82742243471465784b6c36c6c7))))
(br 170
(pk 9 30 0xee7f0ee235bfd818773f09d7b06303fb903850d05bf274b832ff1635ee916764bd172a00f63b2937c35176c4aa367cc68f257ee323f0b68b4059f3c7fb5148848ee07142d93b1a68a63df74a9f4eecfa9d28957d48c95b60d14163df9847f534da3a6f8ac772d1fb3e4a0e1f92e8e54016ea0c0d021a7f25058acfa7714bedb80f9f2d4d3a9033fc7916a864330325cb56e8f409d4fa94e2cf9391e8a97b67d54947713857a8c645250649d1425f74dd02069dd07ea540e75722064b1432fedd038eceb948b45369d48bb6362098e069539551fa14b594368b0f15e3f8dafd2a3ac581a8c639a3a1dcfe6323174a79df73a86ea8d795b640c1c3baafd1030d8f23f9467ca816fa630dbef031748373da3c919e78a8e1cfd0786c85275b96a3c77172db5d344ecf09e3c6db13a968779106ca6281eb1dd03ce9bafe3fd54a85c0f25bb)
(br 202
(pk 8 28 0x926432978fcf53bc77eb97f62af37d943c0f72066c4ba86489721c2913e36dd8d3f65f10d588908e867f396ea541c0f0386117d227531fa48b6733e288b073946aabc722cca152885459ca5e4a1e578631b55995fa05942b073aa29fc8d98ccef23886540e67069d5e971116fe259511e28cc7703ad234c61a751ae1f24421446c0e861dd2ace07a55cea48d09d886137d223992fd9758e11c33ae6d58afd2b1a63a1cce8f8ec5f8f0861e7263eeccf132701d1645a399bf6224ceab554789cc6431d8cfd)
(pk 8 30 0xe86bca9df16651d4998ccf8b7e31c931c664e5fc78ac47078d2de1c36f4bf603b381ff45d246ad90482818683cec889289216531d34368a92fbc1d2fdd01e366d478368f8d11631a494634e75ddfb2347bd2ab5b6e81e0647b6711ef3be81e60be9118daa9ba9263adabcfaa7836ce72274785f63cf0ee571f21caf170ce26ba62d6fba5bb1479cfeab17d2594dd639df0701dcbc731a503c773ef394c27543a28d89ca74a18c9dc44274a427b6ab4785d7e9b91e1a46fa640398d6139c741a92fbb3076c6234ed1d345d24a46938cd03113ba6e83a4fdef498e25b6672345c531e12bd37f0e11281614bb0757dec9b2f4a6e818a2578be02ac2fd9ceab4c2d7898ed1a3a13038791c8d1e52855fa182f7ba1e82b65d1d3347be8855514e474a46c4fbb))))
(br 158
(br 140
(pk 8 27 0x15d061e671d8caa975a399919ef96551f9da31004be7d6f9d40f333585ad56cdd2ba142a68aeb18f1d41c0b2595ac2d78fc2e07926390a3df2de96c36bb4cae46750b8fc6cb52badc745fda95cdf4d66588491f0a4796eaef792cc88d1e365bb1c26577d3de8526287e0ea1b27e59070496ec8ca5e4b73390b9ef4d0c8dff6b5d1553a5e43112421717e3cbf3f85c64ecf68fdf7ef0fa9ff741fdf91e2f14968a8fce555051ec721de90bad8178f391f8164c7286832cb7dd451b3da639cba8dc8f1ef8ab5e3)
(br 145
(pk 9 24 0x10eb7064cc33636e4564bc59e9aae5f535bc5c719b8665333b02ef5c978b4d352246f4ae92a32f4ac2912ecd6f125a6c2858366c51962b4430bbf15f7f4896f7f0492b74a85de935b4cbd9951ee8079275c63ff8add7522dd5459f3c4964abda456139cf1d225eba18774b3ad1ec43abef1e590fd66b991d14b30fe7e77cdf8239b5c76022b9a37ee38a4863bebc43330385c76b10b199af063a3b2b0f9976582da64a66832bf46d4a90e8670c419fbf98e808ee2ddea876e9098fed036f58aa5e71cd2dcf7e99c6563de979d90ae4b7654546be348bd6dd058b86bfb47e71dc6ca1fc133b712f3ad34ee5a0b0317adb99a2a5d4059e5bcbc750c646b932ede3a6bd632dd6517255c9157fbf2b85f12b5a45616e9152bd8bd91dc96ba3966039d208e99fa37)
(pk 9 29 0x41b748ef1d4cdf13963f6a677e8c59484531ebf56a68874c46ce2350525db17ecd766ed89f5a69a1b3d5ac3f20d08ed6167ca61b18b77d229876865e5b3323ab9f4cdc8ae0dedc78ae2d49dd4b391f99e14b77d270922e0b8d8611278cdf398fc9bc2093327651cd26025f9d19eb8272715224658afd0169aab5e5f82ceb94b48a4c171841258bde4613325566d78f02d49babf6b2297ce466262593bf296bcf98fceadd232d71dbb502dd9db571fad42637432d3d2fefbd062d21dd2de9866571bcbc137ade28285b6dd67cbda0da66b498a727bc2ee37d072dc0e2391a8fca3b3b4ce4b26fbd347a03eeb4c4b97c121b301a109ae896851bd63b5ac270a657f259d524c06f591c10eeb45dc6d9561789384796e5538ade9679fd265b4cce7e68094d2faac7)))
(br 166
(br 186
(br 135
(pk 8 29 0x87db75b1ee94494f3981cf7c1bef23007d7a139a0d3e2daf80726ce9ecbbfa467a18a02d1dc405933217b7bff631b91941cbb9fbee6f84e4ac463cf2eee4643f5a31b64111d8dba328d7edda5b3913230488fd20757c655476f320909dacd9b515657dcb538a4bf65a4cae955b37cc64931bfb310857bba08b51c1d54e465fb46ba90e3f2709d95f739318cadaa24675e30da75328cbc33ef256ccef48e7fb719df2613273f8b82f79f4f60f35a0ce231eeb8d551d6d4efd871d8ced498d1d21703cd)
(br 99
(pk 7 22 0xf240faf4043718db46474ed10a348ee2825be3196dc5d1e07cd26ba8f702ed45a830b9396e28fbd8ca68d43909c714773f91c2e224ac47cf49d8f11daf7630ebd51a455b0b18e0e2f6e46331c3c47aaf316adad475051a3a8fd040ef343)
(br 63
(pk 8 29 0x1fdf71dd1cc8ba3e29aa074d7a5eb409a35f3be5d410f2be17ca57f8c438de024972333a131905a105d375ecf01d184e29d479da8cc21ec37234a97b8a49fba6a347999f9a8e058b4ac8f064541ebc473b8e8a4566d6e999ef05aaa348e3a9a8423cd11e0d370f6300e471ba2b3dfb03fef1e71a532578c8cef653ab884237188e9d42efbad48ced494d394515b58c6138aca853a86e426b3985d776bce28327)
(pk 9 29 0xaf87995b61adca6fbd480a0dedb5e715a83c5b633f23f8cea57358fdad9da8ff1cc6857de7cd1f5dcf7e52391e197983cba3f5dd1a47219a3598e5d39ad45cb663271991cf30ef52472b7a4809de2e295715c2faf18e694d1f57ce2e313d505c1c6613171d0ad095669da8231a30ad348c2f6ccaea15c789cd7b506e860ac744c863b5b9ca023ace26d29f171ba3e7695de60dc5abcdeb29630db1efbc9a54d876e482c7c3279ebc638d0df79b589c26b68f42464691d51486e6b556be68562e4738c5329eb1b83f8423995ed1c776d139491f5f404187da1c665b5fb33fbdb5e5ac64331c8de1078dd3cd1dc67691a0bf66757c65e918d518ce9d4d6710a6aabef4974feafdbee67191d3a9c72ad9941e2e29359068e27651e62e753d28618cd17c6e1ac168f3aaeefd8cc18c508476b0709f))))
(br 180
(pk 9 31 0x77ad585f78b7887f24e6769c4772b8ec015b078ea67343b2b12b91d0dd548fa122e29160f1705d0476dc9a337de0ce50c2b71817a63f1fc4ed3388fd6e7322f8c62059de2e3be34e33b96b1477a2e0215177bc483d9ad0a3b82f6e1e8b151b516d79dc18b55461d0c8a8bb602e2c5bc6b68b1f3c2875738c7292175848602c5ad95dd4986de30b9fcd61b9c4a4ce3c1badc2d66985f78f1a71eed23f2437e3ec47694f3a338d5516a3c8f1bb4fc48a430dd5475a61698ec117b0ddd42bb3b51fd3515410f06f94b5d14016657588c60c1bba8ce6169bc2aab0a9c99c8568b6c7bd24b5056e2c8705a3e7e29ed95f8de63690c8316a60c774978ee92523a56984a612cd8f4686d3bf187f2b1d4c27982ca68d47b8c02438cd1edab140ad5af490ac623bbbc923ba3f5c3953d55f7a27d93e010142b8f9fb5321def24c58f39a5f57119cdc3fa947b286eb16bd16717cc9b8ef8d1b067189857625aca1bdb09924018f9f88f3be987edd188ad0638c2cef20e4ad8fc011dce6da3a4e71ad8f7ebb44e6b77844bcae3ef1ce3459d8be413b51f7ede252a641ebc0b29b8c563)
(br 98
(pk 7 28 0x1ef6b0a0682676539c59c9f9edb5e8a05da98e0b7048529df113bab0aee264981bccdd0b43b4ccecf588fc8c46852a8b167263c1adc4d59479ee9b4ed1ebef5aac2f12df49ba41b369a34b6856e63bc4be0ce0cbad378ad4c7237a446841c8bf5b2adbf6c0617df7b588f542123a6fba5a737a58c63335b2398431c5a98c6f4adadce62b7de799d22c9d1ee3)
(br 82
(pk 7 19 0xa75a73788ed8f0799b690138d8d1c71879302dd43b9f758ad42e63b6958c61b98ee238b8ce3475d6368bbc78a28902d766e0318e682ec705f5ce68baf1c50c43c19c62e23c511e082e7f37d24ed5b33452db182f074f904eb35e3c58b4cf0b45831cd8d8cd4feaf14733a3c7475b64f77711d5d4e5f231151c8e34f3)
(br 182
(pk 4 8 0xf572d252347ac4ce0b)
(br 99
(br 62
(pk 7 18 0x39de17210f398322c5f22d6eead44742bcc27c65322e09d407c95a9098edf1c70a8b0badc56105272d4f38f38c719f98e9277a3a284e029a42ad1dbe10417ef04154c56c61743c6123c8e79862c6fbc07b199d142e75479e777039d)
(pk 9 34 0xb8a7d8c8b23ad22f5e752515de60f02e69c48aa4a023a9be918e2917c703cac7989ce4f78b91e77e33d3778557c437580f93e3a80b1ff193a3cf31d1dcc720c3d34560709a110e4f80eaff78be0fc47c9f5dc5cb73f31a680e164a6778ecf7eccf2f8255f83214ae1c756ce2e33efa708fc62f721caf760a6cbc205d51e31f9e64a8e16e905eed94c28ac9f29fbbbef10dd62f95f61ff0c23f19e6b609f04eda3bd1c8f2b23215ba7de3842da9a1e671b45d5f3ef0711623bcdba5340ebb95e14856c1e46af90a2e2f99e02328b8be45fdeb6f083c830910de63ce28ef6cb3f5e03dd60f343f1c29c6ae719590ab855f0387ece438b9c61fe951201c16b701fd22dc1d031fbf73099d0475556c4e8f31b19ac385ee2e96e93648335e8ff79fd4e3b84424390e2e2b3cd9e15e33538d83d92eef0278b0dce46d634525c77bb22b0ac3dafe378e71a7d93e2eeef0a64fdd621af887d242ab8be09cae25b78745159e692fbcc67147ee153c3bced45633a8ac309ac0e42171c62b454bdd8cea8e4a8ee431381c077798e429588eae42b47785cae07920335870b98d1ee816216dcd70b877de9578eaf918be8a2b53))
(br 174
(pk 9 30 0x35835c3bef2695388ea39fd4f691d2e5ecce818d7ba2f886927511207db99c872f8cde6174a8e9ad6a63adad1068fe245fa43c4178b8357d995cd62fbd219c3879cadd84176cc79eec3bef822b9e660331de94aa49f784d6ef16bd1557e1c0f92f49e942752b84ed52a639cc184fd62fddc872ec2da61bff0ce2afbee6037ace4c735bd20cd44c842f717c67389e706927782e5717d242f73bd449e9f14a43895873ac5a322c13b70da4c8f1672955a90c75638dd7f3abcc3a8dd179f0e92a787de21c39e6724707160daea7f4b91ac282470bab8172a1d48e2c860f49289f5adc7de841ed63af88bb2b9d0b70f6b2dde6b637dc222c860d6e47140ba9f3abc504b42eef3a7c847985eeb2b92e4acc92e479b1e0c7475439282fef11c6e1d5de72e22397d6ccee614fc5b353)
(br 202
(pk 8 26 0x10def43aede6d79c48f259a2eedda7c9ec2cacce2ef8c675d624f88e09fd8631eb9c673553ded735ee34776467e38163aa383e2c4739e5168574fa2ce5541ed324ebd9494f1dc4f6cd11de20fdd339169289f1124a8e153e63e3288c66bf48ccf302c6e8b3978a3c5c1b83d1663134dd5c388b599bed7bf643873a98e8f339197c131297cd6f5975161e31bcc17d70c2769be31f884722ea8bf0a957dd68ee0bc9237a486b531cfc89f15d1de38aeea73420b816719f9d62de20098e6317c564e719e63cd8cf685df7b33880321552184f1667238a31a2c8b17788612068efdbef2353)
(pk 8 26 0x16e63a2cae1015c6c9f38bf65b8fe3b3155d0ef3228047aa8ac276a3aee9bbee31dd21fc70c48e958caab471bb648e34957f49c61b55d8d0e5b93389cc9c7858d54e2d13989c95de11d8cb44eaaa67a453631958f4ce6fbcdf117a68e65b51ce290c3f3f9da3137d6af307858dd7deaac6cc71ad2989d16dd170d78b5b1705f286e4331dd45b1e675c71413e45008bb273ef6a6629e4c748c6374388a1bf1859ac871e2391e418b1d53053d8e27c2f7339c525fb2318c0a7efd28a533f22d29af5125f22c1e63700affbad305a3c7e47c52991eca0f585e90df8cb6e42e3fbb6148f6b55211d51e6866fe144a93cc978fea61c1ec6b52198e7edcc23b1b8fef21f27c71b1c52b)))))))))
(br 170
(br 155
(pk 9 28 0xef3649cda3d3b29ba6a6b538f7b739df031fedcc877995ec2e67375f71d844b642b39dbe06933def9a9eb7109b3bda29f6e7ddac739d22af72c819adae3b1ea81c5bda8c33541bf034b6bcc82cef33bf3aa21d681a38f206138899671c7eaa479f35c7ddfc326bd2f8199ff70d368d7a5869ac766cbd23b9cbda7126af58a3a7dcfbcb3019be6b5bc11bebd99f9f559108c7781bde7dd6e09d16449ef633f70564e76671d3be6b2828f7b3b732c67b39358183296122b26aef07781bdec60eccab8f78f4cb47cbda08b781a305c52b9f72b67c1c4608909963b1ef1c70d38abc3b3f9ac16fbe708136e73b3e6d4099e54227cdf395f95cc88f993b59f41b75b23b8efdba04638199dfdb0ded26a715385cfb838894a4083f58afe58fd7d25399571581aa4df2bc818fe1b918f48f9efb9be091032b32103f4bb2cf8eb41b75ce3ef7357b6072204ab81a224cefbcb3d2942e1c7bf0dc8cdf48ae8ae4b62771062a04fa48306679506fc131a5788580e6b3a15fd20d0587a0d05cf3a7b1590665e38ec8cafd71fc7a2be0d031daa1e45a06571d69e710b9f795039299caf5537c0d46b775)
(br 161
(br 143
(pk 8 26 0x16e926d7b4761dc5068ee711c4da4e3c7977e0efeea62acbb53d66b461b56d6a810dd1567a69763b85492343abeae5f87ba5cbf82aaf78774b15dfa68611d4bd032ed1f7bc8d0ab62bb6879fae488b7e3b8ad1f40dae928d6bd0aaa79bbc7f1882c7bc35acbf23f484f9f2ddc4b752af202d7aad225a27428ff6e3deda78e76f4b3e3a9a2b1a78f33178e2be7bde3b2dfd213c545797b8fe8efc46e36225db8c528fe4a0d4880100296292d5cb10912d53c72d7a4ec8f2836c52714c91dea63b0365e09cece36a1dadcfe53463d296b4918a8197647949ba06f79374a2f67bd2f251128a92ffd554a681b5e92093c7525beb9dc81c699)
(pk 9 33 0x7bd2f3bc8ace75f7454643aae467aa4994ca0cbbdeaaf2c5ef2548bee2c49cc4ed2c57415d8c09622e80962ae466f8ee922bc2b7bd94f3190b9754fa6e467cd24962826d440caf95a7b36fb8cda99d373e6a778f7e8137d15491dcd923048af174aa586eb7d78bf6bc176a5f8ee2a556e7f0ddc43a938bf2766e59ead709d3732ca4600b4f09dbe951dd15495bdb3592a428cadcb13bdf962121ddef02fdecb1571624f04277f1ae4f1535cb11b82cdfb609edc0147da7a04df3a82cef365af720c575e35eda30477bcb7b63b3e79e7f47d045bb78a824093c75ba0e78f7d7c504e30de03bf388df7f1c62e50ec813414565b6eb1013e37275aa3f7e5bbd76d944db70ef0391329f7277535efba2a3212678f77bf4c8a1d96f628aa1da7976f1cd3e2bd267ad7ef7e4b2fcef5e3df2f37c4b849d22b2a9f2d40de93da5a73a455f4bfee6f97e8c5ae22e19e2a14e232b68fa9cf51d8894b15cf5b1206fe7b7d60de04df25ba9682de61a1ef076af3650a7cc57990ac610cc527488fbad3b4625748e538f6a8a9acfeb76d16e32aa5d9ef0dc78ff75bbc59c314b75fe52ddd496cbe031be161a0dc27d1526aea491a9))
(br 165
(pk 9 27 0x2bfb9581d0461d8bc45d319324dbb4f00463bf2d6991934348b1ebee2b9f569a680267869f8b13f22a0136929ca6a0ca8588fc9b23245d2b09c9e61856efbafc561e0d0b0ac48b19e649cda0cd3b40102cfc0b185e2465a319324fdd7e0d3215c35499e06a6ca8dc0b750ec02d8b7c7a58ed4584efdabdaf1048f5a6a886eb702b328c272c46f3428631652710cebc46327147ca7ee23d311ca8edeb0d3911ae8beb17048b4a9a0cc2bd25ba9405ae77928ad1f389e3c581ab72b94d6b7e0b33d6eda002f78fdc90300f65ee14f99db1934259466a818fc8fee1dd8a3e0b8b1b5cadca46fbcc739b931409013e136e255ba2a049510b5bb18c6ae5ba322fc6281623944f79f343bbc877518d686f9433c6e5f8ed34d92bbde1858deb1f86434df0da3b15b1afc321225809eb62318a3940c2969525b776915c5f7194128f8acf7bbcdf39c7e950fca681beed78c9eb6e92715a0350a5340cbd9ef7dd6c581be26b82d2c767cd037b5cd43086e92954556eea4e182ad15980c0e857a44c2dcae063f1396dfbd61a15c138949b534956a9277)
(br 180
(pk 0 0 0x0)
(br 164
(pk 9 26 0x2d410f1f285dae6b801869dcbbb7159de40c2c5f8de55343c0bf597439c34ea4934cf952d78e6f8960d57a6b4f3df5475962cb78a12c356e8178e6f8ff3cae37e2bd67392eaa4b3e8c92e44b07adda6ec83354c24b8ecbdeca3b258ed9fe3aa9b86295d150e7bd2f6505a7b69c29c516aa3b6e141cf380f69a69365ab8aebd8e8aee4a6cf83f57aa0691fe71151a34da850588e58023b9ad560603c7742aa84a4738481e55785376497372b1ec9daadba8fb3db24bdc528c8d6e1ff35b8ec013657645a6e1b4ab177d48fcbcb78aaf15d761d9dc57451debc25d5e2b78f7e3d676d938e0a53e8229f35bdb2ca657458767bd94130b514d5521476dd55c0c4187c6876915d9374b2b77b185765aafbb3e46ea268af4626750d0020af579646d515878830bf71debb2df708af4653ef78ed8cd9798268186b4cba8b2dcd69b2d2279a29d471951d07)
(pk 7 30 0xd924406cb263fd518a68bb2af5879e2f5a2af48fd033be8137ce24e12af7a441e176a13c5a2840e7b9126f22fe89f29ecd97b77cef64898903978f7584e39236a799aced5b96a2aa89c90989fee03569d01a4e53f1692ea3cd24b1755aa4475941ae407c88ea4fba2385e96bd7e875395e6fac4e766cfe1b9c9df585956e3b8781e1a8a3a4aba8388b2bce71dc0c772eb3e6ca3))))))
(pk 9 34 0x1375231dcba80866ea3a84a122f4dae3a4f54d4146918026b5fa2aead3589fc1394f7996dc962dc58bda14a8758445a526fbcf19784efc77ebc3c66095b1dc7e33fb9179417739ef5bc897e21d7b989b166b2300412811168e2a65dae6b2ece7241780885ef26c122f4d62b73dc8b10fee175a5b66ed4d3638b76f143dedeb429555ad9df584ba828de2d31ee52752d21e786e079a6852d6c5356532ff74231742bd6cf8d33417de73a2c3442448e8bf4d0d4529e0969ac40d06e8b7e5d639fc91425b8b8af4606fac819af26425dbd6466b1d0dc3c3df63251c5fc585dc8d79fd09ea4d444a0bc4da813a9162259b3d6e00625b12dc4b0e139f5ccf7f1dc4b238145f38e52c66ad78262a5bee11a7df9b4e70dc95af7321ca4e7030f20273679f791c3d147740c2ef7fd))))))
(br 174
(br 72
(br 134
(pk 9 27 0xf582e8a935b01f6219d19bef4d67511a1a6a5447ec6497b14da10ef7fc4dfdd7a8ad18f9d4daff3bdaf39a6a5487e48d7ffde2c4d14a9aef5189a9f3abfd5c399f846ae0fb13a83157922b84adcd6fbc5d0a088fdb9623682740f725b6ed076a5303daeae72779d56a226047324d73b9b52a40b9a1c6f0b0627317494a90d352f5247f2e5ec50b77b1fb72f4b78a5637a2c28ffbd3a82c9b5ba5e87386cba3efcc85d7b3057bd0fe305373ab9368312e479849515fd277cbc574af192ace171092bf75b37ca7ba3385c8febdcc1b73f2a74f2d7f42d5733a5eff349d456e308c5c3cb661c969e2b1fa1c44b366fbff5c779aeaeda6b9d7c207cd0e84963146b9a64af42c0f4735e8f99ca697b99a2f09ea5795345c8ae9222548a4ae15c3cd253213f32992bd15b31f74a8cd5e091fd8b)
(br 118
(pk 9 35 0x5b78b5c9b3ceacba5ea746930b1d022b1fa68f5ba06b7c770ee38ee71f12c90fba51dceb7e09414548cdf951127216d0cea0b392dbfdd91f1b0eb2beab1d506c721887ba84e4ba8d6ed06c4d36e998fdfc1490c44cc3e5ba8349410d9ca2a0b3346c50ff7aa683c8b9434df40a9c7eb115a2a5a75492e9c94e8f8c43213a38c7a59c5589f7203952d9dc97a119b922df52da31bf0223a70d0cc3504e91090fba8a77ddc679f21c896efe97e67fe8eee3411f8cdc8244394427a3921333a7d2253436ddfde7d38d2b76921b654519bea3112b642723f0a9f45cd7b3c4af2e611c58f8dacb6247c7eca72ff2d0799b377e2065fb98e9fd633099dba58f196f3ce4dd1b46a18bf4b343eb4c7d9b369414fae4f565cdd0939a5ed7847f5060b527f9be4621eeb3951ccb1bf7507fc63a77a2a0f2309b347d777de9a720aa35f42f4e1fac56c154d67a9cfe449ae872b8b)
(br 106
(br 135
(pk 9 33 0x12437dfa36bce77f85f37a0abf2a6d5fb7f356bcff8a81f04b1fb88d6283da68de4a430326a3be417d290ca7c88367357c5f3752ddc8206ffd597e4bd2a4b5fb84dd255a25092540a53b65ffde58bfcde5273870a76c5ccda546f07b4f1e8c4565b8a8fea85f7dfaee921b2d99ffbe9f0f787015e13cf881e53c5cfbe3e4c6f39a0df794ac51f3f9a7cab92fcfccd2d704bc25f95a486cd7cd9345d4e29872fc3474cae5d4467fdb4122a3acd2475871e52b746c4a12a7c5b7de94a6818b873a35a3f39b8f0a59512a550e1b26378d2ea9535b939e88926f20d3bfcdad3ed91ed0cf3af2c48d4e20362d3d94a70543bfd2a123fedb91ee35edba9fc778ce349026d9cc2a0dbc96aad6244884428cdaf29796def33255d44d5bcb704bf0a8fcd140e288cb7f74acdc3ac0c950498091868a0abfaa9d6f8c3ac1453ee7edd7b48497224f5a062ff41cecd7b12b308c41a824cb5a6a7c1e3add0bb8c158d)
(br 139
(pk 8 24 0x3f44be4d0ad5e218a34bcd67de34a0bb5d02771d1947745c84d8e134309cdd05347ad35563a5a0fd1660bb747e7a268bcdf8d787cdc26c710e4fe84f8c668d2f471fecc1e393d558e97f047711d8e07f190d352f8535e47f46c47f8e9e87acc2a03d29cc127bc7ed791cb44c8667b1c74456ff29156922b2a5e1bd1d7cb4c766da3ae10dcd4916c43f1cd19dc290562fd3fe6db1fcea58a11ffe999af26e8b78ee454fcbf3a826f5e14bc7f8f88cea9799b98fe6958b8de14bc7ea4d7997398ef7e3dea4b1bdd795)
(pk 9 29 0x1fe6f8affdd9a5565b463a9bd0cfb8d68e29bb39a918f62cf8b187bd254d71a2ff76b6f4b3eaba7cbf3cdb265b7fa510fc234bfd965e219037a7c9d42137bc463a361bc94a76c376a11d0ee8c77ddc96d69ba32b77fe60b24ff8a7fca8752a029e6f5bc926bdbd7a95a7cf3ba233d1be1c42eec8943468f3fea715b4f68a3e816ba49fc984d7abf75667dc8f8df414fdd95f71dba63a68ee1dfbbd26cb786d624a0eb74d95892b794fb64683156dda352f2f63a44fd6f49b444b44a79adfe09cc26ec4d3535a06b6d118e4d5037939ada616ba9ecf9153bdf9af9246aadaf4f88d6c94868d2067bba5f9d423de151bb68ac4e6fc8c155d124f49e5077e851d1ddbca776fbaf4416fb65a3fefca4dad746901825153994fc947c99af0e9bf2bd1f7ad56fbaf42a6be1c3af3a237eeb3021bfd2e75bce4af55a06fb9351d24d6b1544948c5ab7db2ef180a92e5ae32ebc95f3fddbee792248ca482775e8fe70e2e8896bec4d600b7edda1ce68f919af4422774748303fa1e0ee8cbd9da9202944abe754892a34b5f44ce6cdb765782f7f75ce6ca1057faf423529ad030f80bc5af21c6deb3368c19f7b68a3a9afbdc65317)))
(br 155
(pk 6 25 0xdd81f06156e92ebd55bda6ed0bee755b89a5ef2674a055e48cbf5ebc9de1e77105be1a4de9c79db10777c61be962c4499f2ee0554df8ee5303609be6f58a052f65e5503)
(br 154
(pk 8 27 0x436f0681a29dfcddb79be0b3efaecc52dddb1dc44bcc1dd0b39acd783728668cda0b48b3692b6dda5504e5962886c407b98356d626f6e889bd57c662188687767f8a43535056269953392a12df543bd11206af504b48accde9b6c423f2db0f612b3f10876e025b55bee5d3783728fcd95c81ddbd6eff6677bd62256c8d7a1e7befc78b32129ac444925e65aab0d8f382746f3fce69479a9dbe559299aeb4dd5f6507c91cd7f0e1cd2ad1ef8d1131603fff4958a1db3917495e7bd2aca3acf83d15bb25e3084cc6d3479bd20d82fbc79d581a80d2aeba4ce5d55af502f14107bfde60f3a4a2cb4e4cd370de8b676890696bc502664bb9c67bad7e9517d285d6e74b1a16a4a5e31131f)
(br 139
(pk 0 0 0x0)
(br 160
(pk 4 7 0x176fc4d28ba50a531d)
(br 170
(pk 2 1 0x3b4fe9)
(br 178
(pk 5 9 0x8ed98e3a224ce434337a0682ab42beebd45b3)
(br 234
(pk 7 27 0x976697a1beed30f5bf0f1d386727560a5a92953397f6ab617f6c44b44f7bda5f87bef5dc8e2fa139ccefb968eb1d568d0d7bd3e56ced7de8539d772036f3a9bb92979699d568da7066ddff495abefddad9689beef2673cd28bfff2fe2ada9cea925a3a7399dcd035ea2cef)
(pk 9 30 0x10d6269c5106a74543665ab6824a7f168bf37095ea413b8fc80cbab105b28788675a22e91be54331d41f24a3b9f9a29d595c8a7ddb510fde0791530a19ce21d34dd7722a578a0a352a7a6d9750a5ac7bf1a233f59176c43e13c45ee3ba04b653e89be1ef3085bef17e73642f725c5f21d1f5ea7d3722c8d621e68d08b75e2df49df35ffd948c3ced78b2ed792eca9bbfcb4dfafa5e22c1eb192d7db3d702417a5037dcba472db799bc47b14b13bba4113cfeb2153e8e2fbfc8908af3667dd0887da81b4dfeb64ba6e8b49265b03c8af3263b846f36eb749cebd91705fef12d1d673c2672a459f7664633276a35d9a0969ea1dfc2ff40fde079e6e441a1d09be9b88968a05e23cff8617b9cefbc8a8e5ad7b1c8b7de1ee26ff7de852ab525396b8f86383ffd05f73bd6a798e51f664bd69f79d459e5ce4adead8b59d4ee65a9981dceb69b367f1877e5f8eee56adedc22b6892e1c1444a6e2d50e0c07eea50f3f3f7885ac0f6e97e76c4668aafb5ec14fcc86f09efcba1dc3)))))))))))
(br 90
(br 154
(br 145
(pk 8 26 0x1f7391c79e20aedbb29b4816f358ae2bdb9bfc4ca1612f93ee6333bbb12af5eb1dff33641667a2bb8e65778dd8e9cfd376dfae8abee3d33a02f118b29c9bd28afc6b73fce593e39ddc135e3bbbcdd859c6fe3747c72fadde89bb359bbf68376edfda2ff71c392caf0587b04890cdfc376ec44bccf69052a9caf33b4462cafb8f41a8cb719f05bed8fe1bde11bb4f004ef40444ac5c6fbab834ba3a8b3ccf7cd)
(pk 9 31 0x238a23379bb1d0be46ab1d78b5c4674a2de8f5f72f5c9e61b3bb7f69e6d329fded0beb4af558597a950be73a6e6f5a950c394bf46f75667848a8f6d599b777add058e19f78a4667bfff847e17988d94e9329d431fe34ce757d4219a53cc65ff1bb44469719ddc3d8fa345a53455a6f6ac5e2d11fa0beeec79beee466ea2273e8c8502ca52dd3cca6f108684dde5b61f9eac4de67329eacf9d3a885bd5a653cc846e25820de3421a310d999d773aa0fdcba8f96fe889b71bcf33a8f4bc50d04ea675b469fffe688fa51fbdee3344f7b3e8a9cc8610d992e7bc4b0e7d4266dce5a68df14489099fdb60fedad12c69178c4a33968f63a42ff5292bd1b944db6ea25fd2262c2d46f68fdaeb1699e64bfa108850d1c5788ce08975e8fc7aba3cc6e5710bde224fae41667719dc4a544d63ac7ffa4bbb97518ff46de6525fc47bac222b2a3fb875d496b44b1a2a36deb1d6525e311e7d347a51c12446e12fea515f43a6a5d12f120abc8fe88f6bcc6e3a4b0bbe89afa5d6a7b3ed3e7b4be7db08f4fb6c2d78b9d2a79ac2cf9750518763599f4890d))
(br 118
(pk 9 28 0x9522a771f8cfa1c7b4d1fe467140989372ac443f747b4a7f11b2db538f52f42ab09c688d1343fe1dfc44275886027f63962953fe78e186928966eab1f90deb23a16d8c771455f7a3629fe4492a1dd173f8c2187b8d74467f974623ac7ac74a82c3f8af14dcfee33d77606c10950b92dce95f6ed6d2f377baa74aa297b11ce81e77393fb3374a7bef419b5941e671d7183d4352a0db0365b762247eb4639ea522966e36ed6dd45a8a84a85191c16e32593170f51dcd2a740a2ab1256d87a6dc7c2f4829fce253144ab8cf645af8683bfdc890b8fd1edbbfa588e32a11bd5d5af454cf8f963a799e2e33e2b682d1ec45fafe3a3ab91eae66638ff8fef12d068ebfc449cb8c954847623a7f7d397fb5f4e253f3fce3e516c17a198481cb3fac47ed32615acf11241ac447e51c47a7cce3add11f19ca1894449d6688f64d15230f8b)
(br 98
(pk 0 0 0x0)
(br 158
(br 145
(br 136
(pk 8 22 0x3c5bc94603826d40895fc74b31bd68ee5bb8d4e61857a63f2914e5097c9f50f6f2809fe62f0a614b26375fe5a8523a09fce444b7b4c520e13a29e1dcc5eade8ab5e37ab8dfae0627753c13ac6199e7483a65d1f93729fcf6b8d2c984d48dc13dc573cc7e6a29e959f1dc3bebdc16528439afb509ce7ab8c4262825d466e9bb2c7a729a3b6c1b85e742d7b8f5ba7f55397416136fb1)
(pk 9 33 0x1fab9c80daf57ce68d9629b168950f73088923a6eb0aee7e6d142907ef0eee12d879c2e09855d06d12a791d4e24f95fc9f3ef90507cfd3309f9b99e257429ced14dded6b85e203731e8c4be0bb5a5344a5f1975bc5a2774719d339af080f387ea73f3546b07b079d13e7f35d64bac2226610bb3ee3175f4574239668217c84f5c6dd4a24f92e1417a562fce53c8e268f3e893059ec8217cfef1414a9ec16b75d63710695cd56f34d79f37368b64080e2be95d626f17b4265f41968d4bc2fe7cd68541ac2bb8c44491c4bcdf2412ea58378992c5401b5e62afafa862b46e679e91c9717b1efad9f3d631421341792f99712a086eaeb159aa1c1658a0310e7c57527f004e66dd716dbcb44d98ba2e8b8be82f1fa2d22415c19a770971f992ccb6297c9f2c770930c12be77688978525fa55dba60a73f09ba4bbf9b34f86f1e64cc45d2963f2b889396532e985c4b863baf2d325d3e18e7c8d6b3da7a358ba1026f5468c32f6171dc6ebac7))
(pk 8 27 0x3ef268430677f494c5dd9cb6edebda46f22f8eb67d227f82daf4b270bc72b4f53948ee263d3f88c8a5e97b5765368fcfffe3ac5b964d9f4214dbaf68983cfe95b12f06f15848ea8928beb466f48bef13f899694c8c7ad3186b11de9f0bd928e91123dbd820fc8e73adb750bcdc6455b9096edad769e7f2f4850ade37b49ff7590b946197b6c85224576eaeb29ada6a3ac504ea1867929e6d1369cd7af6e6c912505c569e7f411dceacd95f5c84305b8ed9bc71cb21a0c7a2259f276a1ce46ff358f4ff105239064af31a1bf3f2c76a2a5c5be7daf2a263ce51da2ecf89fb508ea53b786e9b8eb23188f4b49ea685c25ddd378a16d86b46f69cb742e4bb2bd4a64d79118f5a64e08775ac7))
(br 155
(pk 8 24 0xdb9e2e8ffcf35a3d8e9419cc3c4725c44a0d982f3b9065f1fe465920a831741f5f1a46e4bcd8bda3bd62ed38661e5f4a0227d65d70cccf24db849ef8ce61f155b10a5ca87f0d4540d4d561587b69aee6b55a02e31ddc94c2eff9e73e76a4422556f49da7abeeef621f685f3a4d617789ef3a0fa7112b16b9fd5f7a4e1edc6dd41adc8eff513180d99cca6b695823454a3d8acea2ea543854f85d052a7a78c9edccec8beb70333e2962b68a8e5ea730bc7f6f1d2f6abe71cd3fc2f11fdef416b8568ab68e7146bdef52369cb31a32a52b137a0868d222484de46ea3fdef3f8b)
(br 159
(pk 9 28 0x3a9ad7409b4774dcff2a3da869443186f2b41892284869a1a0294ed8ac2e1952ffb5de27f1dc3ccf9e8e1ad8f4790f6f3f8fe4b2b04bd3f948f70bc582fdb453fa7b4586ee618a69097b6d94fed3c0555ba81e4a5a0dce85f3d5b85d3dabe8b8d116750b97b4a06ff8f535044a8609741f358b6bc5d2537de737a7448e7764738790b1a9efd67a48e1f24baacea7fa2d09fce60f4a833b4fffbbc5047b309e9171d05dbaf2b5032618d344bb207d3e9ecaf21cb00afbceaf2448b7e5fef68893ca18f6f991453f80f6f653fb5e8b8aa9f23969e2ff113f78ac7a96ba9e93abef0f38ea0f1128aadc9708943789fc7a6f0296c5c971a4c82276a1e99bbd37a54cf7f1dc6f423f0d941bfe45da8b7b6c06458876c99052c4c8eb0b4495e432f64b737f0d067f014b52b828ff984a65ed6a5a7931d117b8d0ba3)
(br 175
(pk 6 21 0xff43f29a44a6ecf48835a2955b5a9cccfba85b30a6e733aa54c06b129a9f82229771bff9aeea45b13fd0b1c407c68e310b51c5de9394b)
(br 165
(pk 8 29 0xf58871622e59cd192dbc859a217fbd64ae194ffe07c54ef1ddaf5dc5f4b31206ed1bcdd4ac5c23f394c2f5b4ff111e9916bd8894df27f90c449ba1e6395ed378d586937a1750dc311bd2bfcc72188911cc27bd9eb7823de7f8691a384a3b814376b91ce6b4dc239fc9ef6e8ac63ad41459d7ee1cc054a016be1e71d440ded53f93a8de7553cc7068e9413d28625ed43a53523cc202968794295539b2857ad04873080aff3a87bcbdcc3169ba510ddcfb988ac988a8d4cbb9cc5c8a6bc5962cd8023f656b93db5e61b790cf7adda6cf1a68cf7bd61a2d45d7ccae446265a82ca4755fdc43ff3d27a7fd28d2ea3acd1ba1e37e3)
(pk 8 26 0x3fd0341794b41f5b28985c2f15a2c772eadc2fbca30f3992f8c8d67c7b9cef2f48ee96e3cd995058e4b9e6692a86224809baf2177ac47d36f2091230ccf206de9afbc449040a13f111f8de94f6afc54b42f06bee31399746e0b98ee3414b69eea06c51d5c91632c5a3dff81b9f453fd1c7722e69bc4a8bd32bf6e7fe786f5ba2ffbee1cfff94b7527fb9b3e8622c991d1ad1bd026a7ff9ac62b17a59f5b8c36b9d5f755a9d8e17bff39dba1a7fcba6d3bd9df45b5d288aa3d440c62a25a8ff98fe4ff733fdfd497b802bb98e4495f25456dd9f2dcee1e4b7ac4c8d8b34628eecf9167552430bfa62f38ff8b953fdba0f1591f7099b7320c3ce13468ba342b5)))))))))
(br 135
(br 134
(pk 7 22 0x5ebc42b6ea55885db1d3ff5da79be5b21179241e7e35f6e69af818de479b16912256bf443f45078ef1b25473449eed91cef730cdde972a2dc54ab903c5c36827ee6f91f819c72af099fd11e79520ebe905689f9b5e37f8cef1f83d1f87)
(br 118
(pk 7 24 0xbbf4848ef27d4a80898fb6314af16e559e3f33dbe3ca1ff696bd09ea5add388bddb2c608b7e628e28e8d39a5e2b10a91c529c62e8c433cd7fc258858df71b3c3c5237dfc86cc667f9a450a90e954b21ffc87bb92e09682a0ba399930b91b)
(br 170
(pk 6 21 0x19b02ba7fb96dea6d7df495fe409a888e2ab5e711882b3e23170af84fdcff468aaf4461a311d1e95efe9a4349249bca4b1d71f8f738e7f12c390e56721e15f6c2a797a56ab9be47)
(pk 9 32 0xf9273213fa0c8ade1eb7d4fa586743c7c8fbcca24975842a05525688902ca7c956b24df267fbd4715213950e6f3ab07bbf9ff6d1a343f96e54f38f92acc6973a685e979c88955a369c666f824b5e28aac2b622507e8f799abc79a185c4110d7cbacd2094155aee7bebcaf9374abbd7d7b6994f1d25fd53b741ee70ce06f0e895f5a25daf7212ebb8fc741f5f412d1b1d99782a688fdfe6d40dba7bc12a735e5bf5576cbac891af3764dd6fcc090da06d32d7d3dea7015564c259de0f588fce530dd6944b06b094f1075f8d42a06a71707aa1c12d128e125635615585c44b9cfb225b5b5f689de7e6832191fdd53c79cf28747ce71f9ef53a5e224a790cac0bfd7321c95b84f1024956d2a8f8f73ea55b5ce77d7c7f5a57d0e7bdbbae7d9790d4e20e1c98ace7e93747f3fd250ebc272f4188cc534316f11a192d6aac7699c6884890b9c82aaf2552d3486821b3eebcd7d5a5e73025ce495a8da7d5c793cc3a9f05444b70d7d2f42a068d05d2c9836731596bcc194fbf321a69c4ce4b79cf607b5e8747))))
(br 99
(br 134
(pk 7 22 0x1a68c2e8b2d064b4ba1c8beb0b90e4f7e59b5bc0c8252bad7fa2f61d28947d26dc3af85dbbe105cef093c9de2b0b8961cdd92adf1b759f2d0f1c49b37c835ba16ed6de655343dcd787968d9f514571f09b953862fa3e9a0f5b3a07b5e1771c91250a197a1b1ee176ea0cb59e925db5)
(pk 9 28 0x40d193571d1bd6cef9de9edf70dc16431b4927b1866d11988fc5653f510c5ce05dba8c4663eb0f1a6440f6edb3b55c1be1fba769b5221782e3e5eb38e9c4135b8f8be9847522f30ad0d08f32185e29bb82489bdc68ab90a76f3a8f9b4a4e21705af48ed45b429a8a82430a8952baf4864c968c46e3545242a473b5153475227282b537ae8423a3f7dc8e5a224ce1741a3e2b8545f962b059e68182b8debdd7d9b6886e17949be0b0f53bd62f9ca0a53d2af454afd23e22b49f518efbde5ec12dc5c120efd04a0a2ab5d7ab877d06b08ee72de731c952a9a8090d1f22ad2ae82e38955b4b37d05194857693de52227e9ca7b21e789a53af0bbd295454f52331c95bc18b5e72f5aba065d780d9f1d3d646e3545e940caf67d9b37c44fd31d34861e710895b7981e161a2ea09689a496e3f18e5edeb159c5196ff4b43c95224fae4fa74e38a2dd08d9251c8a866ec68c72d17129c42a9b))
(br 63
(br 207
(br 216
(pk 8 21 0xa726ce3570ba3e673de388171f539fc151c536430dda21a5de2f0b81b2a0bf7638da91f7bc07f1bc28f80a875a8ac2eaf20a379da320addbcc1ae679a3e7399dc66f05a542ea74938c9ad10f5711f7995c6c0be9cfeff33cf763cc0be338a19bbb51be870da3eb6cfb769503f8dba00901b4443093bdf3c79c6e95014cde4843667bceed2f38d0d6a733ebe7158f9ce61b3bdc4a70a99b0559ca7798f9cce3e3ccf9c152195dc647c150d0bdb764f2dd7d43b8c7ced1c9f3f871fa1a21ab9f4fe7b826f9e3e345f3918dbe14a26d0e43bf848f21e431b15dc7bb1183c2a1fbde45137997b6b5f)
(pk 8 28 0x3fb44dbf566a029bcbda348668a30bc1668926137110d0ef9c9505c7c8f9f38d82bc3ee854bbb3837134aa384df21adf18f9c871121e7bdbabbeec572538df38b894f3777987eb76a7f06899fea453af47cf2bd802778ad5c2ba72414ff2a7d8a005c466f36ec574310d4f33844abe570a92a4a8a1723a68ad24150d90d364a9bd5fb53990eafa548615bbc0129e5b8fbe72091d0347cce799cc150dbde02a0dab87a692ad52a0d24a19af8193085616f9c57831ef67034fe929b20c5dd9bac96237307a9d252a8191c57d4e1e52b62b453fc34755c79c7c7f4d89b67392062e15dfe1eb646799f3a541693c60683ed48183d14f36b9fd1f1ee950ee1553fd245e4560b5dd35f4ce79bdeaf))
(br 216
(pk 9 26 0x1542667f1cc340bbd38606c3968f3261c5cf3639a181a8a434d8f526d8e4549d11fe542e02a87a7450b8fecf763fa49e6435e898dfbb0b7311f9bd1f230db7c6132d3941bc85c1a1fb1d34df1dd2a8a713bc366f7f8dc33524b0a88b6ccce4cef3078eb5c0abf85c97cab442f37b762bfa05c340ea8287f1837d387849bc7749317f9b5f6d86cfa151485dae7bc1e85fe80c6283412da829bd7a0f04b37ba1bdfe7f3f398dcb747e28b752bd47c1eff36a48986eddb323eef05de593e2677a9f4421dba94375f0377095f1b899ccafeed4f3e97cdd81a8bc6862be1e430d9a46f7bca7953eb686952926f53a4436bbaace7d103cf71ff7673ff31ba962e26c71581e3786a28fd7a26a7cafeb85c505e366c8638edf760bc90dc5055bd38ae5eae034cc177a6f85cba8a71398fc7526d4794b738e21796becc24c283a7da212cb265ebeeeb761a5c61c6f8b853c361704b89018ad6e17a495ed16edf9dccdd26e5455b8a5edd4325eef106e1919b566a77b5c17ae802435aa4f1be7)
(pk 8 23 0x5b9ef79290799cf3301a9d0e23d726d099eff0586836150360ad4d14a95cfe4ad76709e60ffa1890b92f42e672186d229272798ee9a6fa0a54c75ec10a5fea069a430d98e9b81c23fb01968be224df1d692bd5a9d14e2bff87adc1a7985cce57def15c995fe302a36fb8ddfe520dc3c81c688911c5dbb5e88194fc61e76975bc0f0b98ee483240f130ba68eecc4bdaf7642be3558be57a1ab9c60f6ea6c0f5e85c3743a54e60cbb9bbe4e59f29e7bc4d067133b8ceca52f437290599ce28a43069dee6238aedd250f218d8e32e99eec1a57854332f86c0ad395ef303474ba173bccce6936a3bc83872487be785)))
(br 54
(pk 9 29 0x5c3643238c4f35a8997b3931d05ba97a54f79c8687accda23c082ea42f1586c449bea71333b5e711cde70a43a3ef9c8297bb1c53620879cdbb054f33e7fa3fd5c8c7e179a2e19c51f37c6ffd66cb62b8d934a815dd8f9d37143d314a42e0f43be74f6814a90c0f0a9e7763e74d8faa5e6a711f0f1fab9f4573e78a67be8f52a1726d4e1357f48227ec122a54e8949b47cae9a952182b758aefb3d9f569f7ff5c7ce6b9f3936d794bc0679a9d1ecd24a95fa4337dfe71d156667da81fe7aba1c67abeb85ed7a6a540ab99be3b89a2915361beb1759ade4df1acac7ea7cf7a7b5ba2fd3ed7cb75a0d31c360fc3417268ab5cf315d0c0aeec579557df514c7ff1b8f4f91315e3e70d1e768a5902fa713875f1dca42f128778fbe715e7b2bf0e53c290f2a1df5ea7cce2b8548af36ecc76f)
(pk 8 25 0x577d25189c837219d1f55cfce28f81e8f88938854160dcee798371b4aa4881be76ed2a57258a4a86c2e671d3fa9cf31e7e5bb2b86e1d0abea1117fc758e217d07a6d6a2b8e78c2e7d3a21f246bde1a218342387c1057ff0f3a0b2d7dc950786e4a461d1705c957b01baf7333fd02af35a9bb638371b3ebe7491bb38d346f8a9282a1d1b9e22ea88756ab8de165e9dc3ce60dbcd0eb6ae1ba04ce798fca4e21737c44a552203d1cf30ba54e82c345d7ce07c900f826ea55737686f495e6bdcc471b3bc16b53e7389e639aad251a3b95c2acc912ee3706ad82e10dad4f9dc8741ac78508e175b056148cd242fa9b09f)))))))
(br 180
(br 90
(br 118
(br 158
(pk 4 13 0x63eea58ba0ad92c9bfdf4a5c63a0b33)
(br 190
(pk 5 19 0x87fbdeb1eb65791e8e5a5e4b17235094492cf561558fbe5a512a18893ef21d7c81f9)
(br 186
(br 204
(pk 7 26 0xe7f4cf3f7e4d6ca5b3a0eb489bf8d6e58dfe5b463b0858c4c625b277dd04b61a3a72c73f112fb92e9ba06afbc504f2fd9c5049cf5651d8e49a17ef2dcd2d11eed92242c677091c173c1bc609d8e3452fb54245cd8dfe5a2766131dc42c61e5504fe8e9f9f92c73ce190f1f3b27ccf25b563965337debe789399f6d0cfaea1317)
(pk 9 26 0xe7f71f9c99b2b196ac5c62244e13db2db8e2bfc873c77f2d099ce4e3f40fe8b6cf3584fe2655a8d1ad9ec6297a90ffecdb999605c6f0ac434cfa7072e6c60d10939ce2255455738f5396b1c45638e43443fe3f7ba462657a9ad8d0474398acc1372fe33c01b64e06f1894a781fd3eb8c7713913e4273363f19bd4f34e8f8a79123aaaa1edf73cb93c93c7b23e1fbdbafcf5b43035f485e56c638993ba85cfba2a268b1e65b61a17a3eafaad1a4653f18895891eccca6672fa81784773e68a8f85e9426fbdf4e47af225e353a3e4e15597b2709e3d8fcb643ad89f3d1eca733ec1a3452743ae4e3465b265a25c8911ae6ccb61eb1cb51e7fa912837f91898c5f72923cee3fe53fd996dc84e363db191ed4e77b28e8fce6721ded8785a71ebdfecf33e3e5273fd22a37b458a1c3f54e536e410f65081f98f6cccf0d430fbc35ed1d7d3e71ef0b5ce4d26617adba91e2f37))
(pk 7 25 0x374a547fd208ed34b44c895b39188ff94b59e313979005e286263f318ec9c7faa792509cc319f036547d34c67d31a5b6258f1131425fa27188ec1acb152dc4c1a467e6695b29036c5e27f1ebae439123b3b915034ee1fc63fba84ee6779034206b30b81ec7))))
(br 98
(pk 0 0 0x0)
(br 143
(pk 0 0 0x0)
(br 136
(pk 6 24 0x3e8375d82b3e00b5e53c552f037caf44ccda33ed53ee018ed6a1121e004a562bd33c5713f6c628a47adc7b8c456b513270fbfe79a44df4ee5955f)
(br 158
(br 151
(pk 6 23 0xabc69b9ac7499889409a5af32e998e3a9345210ec79fc7eb725099a25e21d94d6178b29ad6b1c9a163f45214795c773f8b8eae6bd7d)
(pk 9 26 0x209d0ad1e3a6f34874ce9d9a3ca6d7b8de23b006d73b91e71a36bca63b2d79d38e6e2242f71feb798b6a1d730e898ee76bf83aae4b9351d2737a56d2f3d3a3f4224fe371e63ab73ebb437112009fcfc4b33c525fd298f48ded0dc7718e7c1db5d30763de5088f8bfe0fe28b81dd0b7bfc2e2b8ea4505a66b0dc84d93385e3ca6e358cd2505c44875a1797d377d66ba35309ce4bbc4e6dd824dce87a83c6253f1e55e5906686f9acc828c3fe51d7accc579a0b6bff8788c4c448f4621e67477667b4623723ef48b9433b51e9f3189fcce5371aa2b139be8ee7590ea73f23f4c2e37cd07fed424b5496f2b62b9380f9f4901bfd51a6b346c4ea7f4215b9818f97ed0af1b66b4de28569407936703c89298570c5d50bc515f796a6e2e15b9c37d59a12e84b64dda453ca1d32d9ae3c45436abc55b83ded429aa73d4a6d7ff19c7b4c65ac2853d2573b7c8893fd2ebead72d35bc56a3b5e26f46a27cddb09cdf7968ead62e4b3ac7f8a29e6b79d33c9ad22f13d46e4b8f29a6f9446aa1ba6a6e224a68f82c7))
(pk 6 21 0x6c2969ef2372bcb27c4d31a73d7aed301b1ff725a3269ea094e4c964da7410f11e829b6ed44ba148fa72735d6ca627fa7d42912450c499d56a273cdc8ff5f))))))
(br 134
(br 151
(pk 9 28 0x3bb15ba9cfb6fc96d63372069502ca21c1aa83b8b87215c4744a838d0962cb6563679d78abf22b5b86d067cd4e71bd084ea58fd330aef5af3374e78582b8f95543b867d8f2f7767d4789c55bbd29055eb898c71754540b92016c4b15050bc589de1d0214729549b15a18fd95a2bea4936ef35eda26d269c2bdda6cb0e64b06418da15bb1725877fa854d256ea34867d83133e8e70e8d134239eec719238b690f16418b9f8d34515b8af503319ab79de5e32f57c8f873c5e4b6d9ef6c643b6915de0d8b85e0da0d14fe615a1a1c2f40df4ec39db55336e957b9b4ef67c9a85c01ab0e3f4f9c59042eb105a2b3e8b312c6693463bb530532b058d857f4d315e0a452be3c4365ff342962314921a04361de99e9caef0e35f70c305bd0a3162d02b5e857a85e81375ced3419f30a2d245cab738cdcd3379ec6685b7a009d4f9a05253594db2cca4db18726a5d38cf8753b29f525df56159b0dc4950a751db5ea745595169b04e1d4e438996adde292868b65452db867e15a4937bbe3)
(br 165
(pk 8 26 0xd8fe61b7dc62ab2d7d0efba8b2ae6a98e3c136471c74739be4bac4d4e6916c85eea73bdb0d28844c7516636ed1f0e22bbca629b99be14fa6713478e9092a18ef253994fc144a1b1149b92c669e19563091537ee60a18c91db7af4d73bbe934fbfd8f14eef6e96b61a157a86dd87787e37dfe99c947a0287e4c629a6316b683ce46be2b0533a1228d81e3f2881e919ac913547d388a786ff53c78c724e915f7763883cda0099ce4a6ff4556ed79d4a526be1de1c8b6a389a44daede70485e6d6bc7edd8e6b752b14386cea29c55c6478efb0cb1af99ba7bd29c874d962ef15b8c1eb5494d1d4316b82b7cb)
(br 136
(pk 7 18 0x8c11a6c564b8c65bee0052a6915cb335ceac51afb624bca6f389caf47e927353a5e1fd61f74d86dd3b36509ba15cb539494f1daaa3474e4a636658f10e1d79b1f8eff5ed394529a68c56aca1be3)
(pk 9 33 0x3e8fd564666f22377a0b8c33bd3794ac4c6ca8746afa9b41e3f19ac4c6811f9bccdc53b8e83ba6f8c67356a3860b4d0bd02537acf004dab77d05a6c3abe41b13189b8a26f7090f7d4f0c87e346ad63c14dec7ac487ca1d63206671fa323c0ab511878c5347326d947456b518a6d57a9febd7d21409bd15c7150ac73ca47a988ed4629a6314fd1187909155fb10af8dde65452891f4f2c8a3b877331dffe67b7b29367596854d53b91c8eed77918cdef69d5fe7fa318eaa13d4f31631a1c238b544d167537a9d98ce090f343be1f8cf4420fe1ca0a779ad6aa79647b199b58a9c05c3a5e67538fef496de1fb1b868d030a110cb4117d4e28f922c590fbae34a09a13bdba653196ac4734d8fc3b9599b8a43c109b3bc6cb09c5b8c6cf2e32ad9c90f5ba8546a6a3d15245c20314ad5f3c2ce75e757fca15c67543b754e533b3fd2456171fad484941ecf7d12b7bc8050bad5551e1b0fd0535556aafa992d371493ba1ad4c2e0f6e9bdf5e76194f0ab103cedc7bb))))
(br 158
(pk 7 31 0x3fe2af27bd0b5e59363f69a6d381446f0062f4e2b793b659ead3131f96e0b1c92ff3a872580bc561d0e526b32aa9af5f44d93924ed414d6989aa999b41e52bdb533968f51a4d4d929efbd373586e6f0987a3deb368babe66d34d03ffca417b57d5ea512dfffcc27497960ad7be94af4d9428ec1f2f16ca46eaa277d5eb982f149227e3)
(br 170
(pk 9 26 0x1c335e1a5ce4e26f22b459d426956ff5949631fd6545e6c7d279792cec29696b92ec61d4e21c0b0287e0ba733c031beea6d0e1848f587b1258f5b1c14a752016048c753b0779f1427b7229dfeb2a18679f9be864ba7d7cfcea26fbb366f8df6ec58c607b5bb867b243028128bca00a8670f7084e8a762ec3f58bd61c3880b14a5942f4bd611d82c5667d3816b50e1050d10327d86289585e4ea277b6680d0047676a5a9e638f374fa00d143504ef6c6e93805431da0c629af69ca05b0d2f6bceaff22d48a58d9497162a0876fa9fe9ae4c055b969d50cec84f05253186f9e9b40560a8f4557c9ab28ec04ffd36fdc629a40dc969c658e24efe451fe7513a06127cecc598d1f6d151dc3b94ef54543a2a1a6bdfc9aca63139038fd86139daac288a8ee1de0aafd2dd8d94a7a1534627205c5878c667c545554a4433f8ee2c1e751b)
(br 186
(pk 9 22 0x3ee7707beeef4331d147f73388e62b349c4a761aaf363364a46cdea29388d9c9567331dfea73a94b618ef6c0f29404756d14e5e4eaff0b7ca186cc76f8ff6f97d5c55f10b6aaca56cb6c639958c74b1e796bc1b71270770f2a94b7cff29f681e3643588ff371d0a60663c7a29c44f1a3f0d63af699d584c1f371144f6c6342662e91bec709a1887fe7b528c771f23890c1ea74f389ad8e66e050a7b9c794ece19d032d5598d09e98f23d2e45256cbc8f59b9af5385eaf899d4c6cc6fb9fbcb13f98cc757c867247c5336744e47b8c6b86336ea6f8fc7f63589ea159ddaf2c628cdf494f2c6a439fd453f8accc94f546938f513b8872d35f1098ff78830d211862745784c71e7d3b2d8db9c0d3f8e47f20d8fd2068c1a7a994fd546d4a863352282b98ce74433edb270273b9deca1afbaa9fc7e467abc99dc4264a2707e848dc4daff3955411d3d58e7de362da9e3b8ad0167be9b5ae65520b03596c463df513c7877392ac96aada459452e63f9d40534361de3cb63f58b69af63994fefbff83d8e1c27479de8d7f88f63a1058ec75144caf337d17)
(pk 7 27 0x130d8c76f9c34602adcb4e77de27257f9bc2ab4285068eaab618944a588361605a19198e4c1bf167bbce71998fe41bb738aae0c79421dc9d8c428b20c9c268cec43fe01a3b1de066c9b4c74bd5f0dc69c474c62743c783b43abeff34bd0bee430698d377850a46fdedd6723c5c4a8a77db7d))))))
(br 186
(br 84
(br 134
(br 100
(pk 8 32 0x239dd1a4a42535a8c53501679d51e13907e94ce48e8f7f9ac2c4c58e5fcbd658d52e83c743beb9369c697314447adc4d1a3a75271b305718a324b14609f5d981f58707aa9dc3bb914d0c433a07dab5dbc423af2826646f8470dbd2427fac15fe261362b0db4f1997786be0d99aab3c016bc4e518a65cf0b9956338ad239db96e5b6921d6c01b32dd0cc3144b1797190d829321c855573408fd14ff451dfa016c4736b1c38d7a8f0b9eb91efa755b837c64340939151eb6277f9ad63bce45af830e140185755028a3dd626b0030b6b87e5b85b3df49d5f3b8174f7a39b360082c87bd0790e4c0baf8e7fee34537a4e5)
(br 170
(pk 7 20 0x9ed9a49b6bdeb408adfe3b83b9f856dff4ef00cfb546f31a386300cdd878d84f1e6edac3480670daf26ca5ff140d8364e677f806850fc3c678a813ea51e65e2aaa054f7a04f9de27ca0f52769149dd6a2182c3cad9b5b3aadd2e1015bb4399b985560f33de84f947aaf4a4fc2734d38a6490e3f6d26a29defa0142c1fafb1)
(pk 9 26 0x92dda3dba31e888fbd00495f4c70e6f0df0e15bbd0ce197a6f6b936ab05a0524d62b3bcee05ecacf1442c390efa773790d973d3ba2b26ceca9ce1815928ae718cdebdd863499d1efa14b99bc2d14e1a9c569249d1aa5b270a700dbd0e0049c278fbd7acde6671da26d4d2183d27281ea4d1296309e29bbfa43a4bfcaba74889ed8787fb252bce50341aac4c8bbb0551a4704bcc28ce67b283fd68a82cde80a040f921fa96890fe1443ff0fe9c277781f57308e6a73293a2a4a683d0f543b8fba2ec9d4a7633e93ad91521b3994bd270086771e2ee944520f405bb218ad144e77836da75655e826c42982ab5493bec53413e812c5b5ba755ebfc8705af4efca43b79fe8aa401036ef4d65cb49b7d387541b496b1bd957a8f2949452567af994c6f08037acdd9fa159b24d8a344b8863be6d1a67795b39c85733765135854377ba24fa6c7393628b2d7c8114a6d62ef136ff04f936c4c70e45132d7d26d1a4faf)))
(br 118
(br 141
(pk 7 31 0x11ecf989de2f6ed55969cd016796e4e1b78928b8aa1b21186f5a35562e8f1d9b4ac658ffba295e9b9cbc886d9f74682215d0df8a4cbf630fc5b172546a09eb97fc317ed1a690d95e6b1f9cbeef282277fad9d0a7a13bcd7b1409be5d411d0f1e9b6ff0d)
(br 158
(pk 6 19 0xb135d15f6839b1f246feb7faca1d782873f4fa8e6a8f39598e6d884e1998ee297f63e56e3f408029a396fbc46b262b653a9993a19cd1e17)
(br 160
(pk 2 2 0x1f4ee1b)
(br 139
(pk 8 24 0x14903268f8cbffab1433398c62837d475fe71b8abe7de3c2b4235ac4dc2d7ac51c851ea75050e2fa77b667b8ce24a574a2a8d5f58a5b282b5e6746b98cb1eaa8a96b74770a9fe66fafe7edaf2c4dfe320d51cd99c64a8d679cefc0f5fb8e3fa35035f0ef6c2c6d8ef8df738d1cd6bf43abe753659f235503e34cd0cfa098af518d9554d7a1a2915af8ea35c9f75b895f7bf398ea3471667d6c9ace43b9f2debcaf5527)
(pk 8 29 0x3c929fe7eb71d21f5c8b6cea6e87e856f29173cfa2f0fe054eb6d2cf04f8c338e80b5c84a4ba3b0a7ea396f367dcfa0534d76d1c9d5565b13c825e94178a69fd023aca428535aa999c6b4ea4e658d38c6db0ec48df72123879e3b64247bf32b99963ccc7639bbc127d7f22b29990803339ad575e3fad0fd5f0a8e7793a1d8d0d801afcb7b16d3ebc48cefa6a348e4271c4e1b429dcb1a716cb51e7fd7a1c165fdba344561dcd62a485ff6319f628d141728e9956a0bc534851b408e67e0a843ca9acc73b62321789c74091d04e6cf05436aa66b6777f87e1b630f1fc4eaa6704e589b4767a9ad0db0c00cefc646abf4e38f653bd1a48cd509ccccac5507b5e5ab67781e8ecf1c9dc4ef0fd1d82a57d990995ccea8f6f87771)))))
(br 154
(pk 9 32 0x19c97f594f7a51a5a009fc1642006670d3d7350e3b91c9556a77b4cce2bd23a35cc8c6bfa3a39e6d6e7f454d968c782373337dcd92386d55b154f0b899d155b1dcdeb7049b24325c36140fc3f6752a739c01a3467851485a02e6d14d36bfd8c00d0a66ca6f1d7ac8cce06d568adb76036a9f8cffe9a1e0a2fe7621eeabe12b18ea3c8d25dfed7de8ba7fbe99dfc3c3bbbc2f02ba4f738600b3733391adcfebea0b3decda91483dc73c35f037797323059fcf7e0a06db2f48f1ba6adbfe2a3ad387fbb33c745363479d4510dd6d1553b76de26e95fe531f9b26f2142a34c63a7fa6e6ce48ef2dd336ff38ef21eafb76b7943fffb2a9ca7cea450aaa1d769bbf697a2fad19915bd4a9b99cbdb62f77684b67e29cd1092869940547430a42ccade3b3a9ef79d1bf0fcbf3aadd1efe67928682c77b10e646631dd626f0f478ec86360decff4b5e5785e74b944a6e73bf0de6673bf4a853c33ea39feaaacf2912ec333364de911db0b1e65ab0e733fac6213985eb66d689be712fe17fcfa63b13de7f99e86761d267b845b737791e63cb9e13999ac50a6c9ce3b38adf94686e28018cede554afb91c8c761458c868aafc9)
(pk 9 33 0x5c454fe52f0b780a00a14d60b218375d789cc3ced10cd35d0a6bff25c27c682213aaa0785fe8868c7f7fde8018f20af6d4493998e2fb5e364e003059adaf7fbf651689fd6a0ddfeb7c6bd10d6a4e4db1f235eff9a6bd0d98a24ca70c763926811f80a13287b792b0147f150e2f7eb3a18a5cc13671e23216f0927d0ce3a02cf1d8fcde0280469750988c47f50d1e339cb998294decbf6d11d92a3d028acc29c14b76ad147804697503b75b53313278a8d61dbe52e3f428978333adbd9d783b6f237f1ea7f13d38ff5fde7cc156aff158b6aa7ea71de2e3b523e29286167cd6f2ff3786e5d0b9c89c2743954e7f53c3fa17d2985d1c835390621b97f7b56c8abd56ad1174fd0442312941186b11ef91d0ba687860ab49ccc5f512029b2cf91ad8b59de47a9a0f29e425e8a7be715348f5015c7378ce029fa1914768e17d4d1a17479cedcb69a5314c6e37b29b5ba91538eb7b4ba7aadc7e53ff339145ced2df89963c422679f484c3cec176b17b750ef7154e8c09f339bd0e53aa33a2c12aad1d49d8f7e05e4b8c372c49c976bdef))))
(br 154
(br 145
(br 121
(pk 6 15 0x8e5e95e09744a832d663317834892baee3ace723bd23373fa23a0e34ce18e0c9b3db7a41cad520ca56def1637a6f1882c375b23eec2bb1cd)
(pk 9 29 0x25ee66cfcef65a39af8e7451f439ac8da24ce0dc8231c690614d923c183467870fdbc6397ba3e4e10ff46a9372240d43f8439bffd3bb14f0e773e9ab2c50a6f3c333ade69574eb63ed38951a5a471bc8f0a06d5231cfdd1080fca14f32357d1a47553466e5c85539f9970f28e526ce5ce58c940d3d61c3debdcb1c69fe734e03636a85f4f6f4fd1b88f6c71c836edc2f18c8e4a8d2e94b5c749fd7afa5ab70bc8dcc813cbfadd95225a4abd23adb5d6235e74fc70f704a48cba17eed5c0686e37facddbd267fa3aafa3da6844ff8067d72129b28d5d6854d00ea89ed1c2391fddd99cba3b244ada683446474daa79469fd5674f23b759546f7bdbf3a3beabc72aa735d6962a589bcc4a77ad1f294f6a7d54af2d4d46b76ccf6455b93341a6bda58ddc1b0a6c86efb861291eee54f9b28315ea7c76bbbd2660d854dc2f7e7739e942b5ee6912348ebbdd621ce78535bf39b2f147cf67c912dd1cfe969e94a391cffa34e91904af43a3e41c691b35bb544c356be412d67639508ec49416317891d05fe02ccfb167d05e20096ca9c736addfe4aa56318666b69a4ac0b5d16ca9b))
(br 139
(br 118
(pk 5 15 0x27b41fb502a72bcefb9c4ea8b1d7bd8751681825f53d7fc8fcaf1)
(br 182
(pk 6 25 0xcd8c67fdafce3117d75aa28338bc453ddf8f0eb47d355e4babea8a0bc5062fa4598fcc67fff12e8466948f6c9ebf26b459eb3d7e51c20d6ffe52aa3)
(pk 9 32 0x7ad2277ca25759ad6de98f33e3bcff5124768d3eb63f38f3ccd7774178ad91d06e63ffef7590c5b1c241f4c296e53f77409ad75bd3f4f499fe71f63dfe225e2b67b2cdba33439edfb849f470bd30a086b77748fdff3e5cd165c338f5b42b74a7fd9219e69050e286d794caecfb447e0523fd2afddc45b3fce2f9051ca27dcb6e7940291e5af65cc5f4a0afbb93dbc2764aecca63f3bd91cf3732e919894cd963f749ec8b51c256bdd99af633ee1eecce99bfa3f653fcb55c36c85cd0e2bd75c82abee7177028895b78b2928a26eb39de917db2399d900a47c2ddc9bc891f9473fce39a54b88ab67f1fe5df4848ec159f6e97b2799ceaad111e55963e11c5b1e053b0e695fe3fb9d5475b3e35ddcb4ea79a5518bd46fa2f9ce4123f5e7863b45beaeb23d194f20d28be43fb8fc74476cf6a12d047d5fd7c78611f91bfc84774f90dec8be544feabba53b56d2e23f11091e7d9c576bd6c765af734d26e94772196e5457ee912d7c9b9122f9ce43e4ff3fca502f53c25b73b5e8d55fc312bf48c7e864ab383f16fcc56557a8f3bce3a020b219c4376ba05a437e79c4ecf498d56dc73aeb12f91124bb053bc5f8714495dfe697fa7)))
(br 143
(pk 9 26 0x15796c47e82d1393faa8f7aacd67c7bd632afb9ac95f2745d554621664720c9b55adc572fa516912468ff1e41724a4733418dc3de847943155b9482d94b5ae8510b3198dc448cffdd1cf6cdff1b42f3947dec86e7f3454a54449371421ff0fe9d2aaa3a47dd13683339dc251bd0a30ff4ad23dca6fe7ddb49572238f20ea90e14f6ae4895ce4a24b4d7f955a71ea690ddcc745745b70d90bd1bc94d3d9c9dc732bb74de6cbc48cdd26fe947c985b3971fe9dfeaacc2fa9cefe99b1e7365a6f5767a4402a56e9559c7942f7b7dcbda09291b372893ce0afadd33a46299b338b635e5ce1fac62a1126672caaba21a497ca6d1f1299a14ce69870af37aba1e9c1b52e54538e2035715d150af68e91d22fa67557e61fa1c5e9eca51f738b10a7eaa11e14ab1af39b7a48d4a0dce8d90dcdee48df457231892b4f38ef6bee73662bc791aa4905d108d5d16be7f0c8911e1c23c69cd8a3ef3)
(br 124
(pk 5 16 0x22bcffd551e8275237451f5b43a6e3ba556e4667)
(br 135
(pk 7 26 0x7b92fd7b225ead06e522471123a9aaa39739553685339e67fc6969557ae633a3e8d1d558a46a9ce3a690d55155f05b44ce84a7379cd627fc29363eb4d59f71fa3af4b4ce9b6c67552d3305f4b1a4d95f28cc84e24721b2a2a154e762ba2a4a4d99d5f438ec8e8d75)
(pk 9 32 0xe7eb9cd6aa9a7afc9699de910a32286bff2eeed463e7e143a09747a4ba357fd29a066b06216c923baf64787d3e4fa674a792f87a3ba98ce83415b5ddce15c57436e465d29e7c3d7b475fe5779439692e41ebc80c2f197527a69faf954be2917d29ed7d5eb5f6cf6bfe9d98f6bc5992a9f4d5b73bb15ef4d5874cfee793ee7d1ccbbd672ab2535bd26f3d68cf4b9de66e1db4f9cebbbcc28ae15d99d47ca457b1378fc1f87e467f418a6f1b3e23a4ed33feddd92e1f22e955b7494fe8670be101beed9b9118ff1506b70dc955634f095d1eaad129a28fd23342d9ea532c51d577683f53556728d3b8479d5b85fbbcc7a837ffa45991d9f3b48d15047f751dcab1e6b6e96a9d6237bfc43bb91c5f11a17b41bbb480cea9553fdddb442bd5c5f68c69f7ee2c7eb8914df6cf4c299cec10aecd3e2fbc92adaeb7a4fe530dd54ba826f78eec6b467fa3beeab4dccf949b))))))
(br 118
(br 204
(pk 8 22 0xebda21c0df747fbf7230eeaaf566cb79502fd98e671d7319477818c4756c1a6398d6916764dce52e10be9cb191de24483afa2263dbf6670895a134325c7a98e5ab1216507db18e2cfc3afa664e4084e63b64677b25d347746aaf181e6be2c5c3f39999b594435a3a255099b9089b623878ec46b1b1c1afae3ff036dfd1124fe43bec7f72d4a839d8fcb3e85fe2163aa876225051977830d3fe3b43044f95dc8530beee41e73119ffe516c1419aabe77b1d9cc6884821a7dd8c8b5a11b2ac68b1dcfc8d722145ff881dbfa2610f23aa43a54d7901bf343336768e130974b74f911d44860f559cd1a9722c5f3c95254ddb10d6bcfe7cd82abe9a876b8ed956c2e8a9f49c46c775)
(br 164
(pk 9 27 0x1cd8281e4c21e77aaadcd9a7c771daef9ef2406ca53ebbb9ad8991645b9bc92bae39a9f71a0435fe665a3b650d39f46b368a834cdc6b71dc51ceee271c265179ec8a66c6bd8d163a6573c8b730692bf445b9ac5b6255cdd94d3ebc9dc85392667ff92ab48b17bac0d17d4367b8f1552a4bdc7e5b0594ed2345dfe8f905261734a31a2ce51f7943a69ceb15b069e43f21459691a0d1fcf39ca880d28e51a45db135baabef40ce7140d8f22ffcbe16e1af1005fee30badca949b534b6cdae3b40b2a3dd423ff71faab4a3c1a6681389489728991b8c0692ac79e67ffa04a4168fb5e66ca4a23e9569651347dd7a243f733ee2e7d751997c0d5afe19bf280ccf875b55b8c4c1fc3e8929f8f8cfb1791d9991ef70a051f95207af431e7e9ae1e5aca5d4d553317c2fbb)
(br 214
(pk 8 26 0x461d63912badfe1fdd68fb3ebb9fccbdbefcf3651c22bfc697fa8187b56087759123a6b4708f556818efe435fddc8856378bd921a3dc657d7589fdd1c2ab2d1dd03b62c5ce8b2d7e71f8a7fde433659f39792f8afe7878c7ca1f3653b47aa74a901bfd56e53c2a3eeb07bd6e3234a3a89c94f9a065acc633ec7d167231f29e2ef6cf4a91e4e57c94875a728553f19947a7398e986ac25b62bce1a8b4f6afb2a5474b7c96c861e03569decfe8b665b7199a3dd433db1f9c9c4eaa7470b67d23e666c8f45b7e935a542f938fdcc9171bc8d74f1a7d2546aad30bd2e3479b27317)
(pk 9 31 0x8fcf977871d72899cada44af8b82ecf0f0858e18e1e75b110c7a54fbae3a0bbf94e4e2f9b28bbb084e56c7477139fa901a3cfe1d56d7b078992ec74aa2eecef5598c768ffa42f90e2ff73281e971ddf7479a56ea737018e79ec4067657c34437cca77640d75e30985c4483d1e634547d981a275b558ea2dfefa8f31beed122fb991673add5f4f61a6c4897ec72a796dd4268dfe250f35bee2309ef3e2b3e9a638eec65ec45b1986fd99f0f18e74636b133a9cc0fdd9164e8435a15a21d1644c52d3a9df20a3b90c6345bc4777640d8e11d2dd4f1d83c8ce629fbb12ed645cf635ddd56fdfd0fcd2dd98c1fc639e060c5c887da3d58a092e818c3252d1d238d2063ed5913eb24400b189b8e14ff08953cea4313232d7ac2feed0342b30fc83fe30cc67f34b8443308d30a6ec99f7466ece861a5ce35a22dd4c6465a716610d2ff4b68b03376d9f4f9))))
(br 98
(pk 0 0 0x0)
(br 158
(br 164
(pk 8 22 0x1efd5b5a85ce575b5a1834a9cbfc3c7b307eb4d2615d3058a27b35a146457d3b10e55520c86cc8e1319a9ec8decced309cebd293b40f179ec0f3f4565a7cf6a502e76985bb83d975b2e4c3068e1335705c5721a1411dd3514bab6215b0ba0d8e5bb512fd3d90c742fa8375996d4fe1a191870e7ba7c574ba249ed98f37d31ea9bb83dc828f310998cffd943ced2f8c719becf66b2353)
(br 234
(pk 9 30 0x10bfd15e2769ded0c25c4e86266745fa532d9e6276395f0ebcc764436ec77188f3b1dcf91e6318f3d28b6a3784ec71347915b5058674317b6395dfef2177642b57f448844f0e1e1b52b731bd1e0aef42e72e3789bc866389ed431cc59f3589a10af44c79f283ccc7127de4a670fd2d910b2887ca34ea5a5bb54797c43075ed5dd0dc6d13e45f0fdcaaad8edb52999d061747cf62612bb44abe3ba0ca6522fa9d144f1e95219fc6d6892af47a3b8876c3df14afd16b6d6e4aa74a90d353e8ea3d6d4ede2648a12d1e9727e640615e8917daebd65439fa8fd6be53ea6d1254a9cd1ffecc910c743e5eb39c7a262b806fadeb71fabf8fccffe3fbcae8ecc2886c4619ff95ae3fdecabb454f9ceafbc28d2d339cce93df195f873ebe639aa12ba545f831bed9227f35be99b448be434a95d293db5e4af85f5955f17108de2e770f)
(br 194
(pk 8 39 0x1da850fe373bef13aac4a5cd517d9728e14c2911a4e8fcb63a75b5656e8261bbfc7eb7006d9e667e12d39fa43ac27ecddc7b58e527f4c34e45bd0efe72371863ba8993be87593548a118e13c2ebc10de8fcc73c475c9190bc660bf50fe943130dd62b92b4e2d2e9fb27d516b8ef7347f3b65169fc8df4841652b17885e9ed97053d97327b6388ed8760fa4770f3e9da3b98ee3213cce5ac2d66272148be8eaed09e684fc64610b91d68b5ef6a384977d3eb5fffec0c4cd0d951c2dd2d5eb456c414b8c5343c6fb515d9515fb73139151fa5ed3b4be71a6ee91fe3a21de96a0beb297acc62d11dc4e8ac14e663fa56af68c15e11dfa5e65390d2e12b71bf676b5edd3eb)
(pk 9 34 0x18e431d69a4683ca18f95da72e37e71d997f629ff6671d6977accc0976b428987897bba68d656aa76bf62729dd9451ba977ece79426f9995b247759994cb52fbd625475343cccae12e19590578744386517651e27198ccce86563c2dc2863b2f8ce7cc1e970dc856c61b056b9fc5f1db869a4a768ee8f457d551381e8accf9bf511bfc4ceaf0a2aa8571e695b9f313a030cf20a2f23dfe46833a9fc84af94338bd3dc391c2d90fc560dffcd93faa442f393b4b42e8acaaa27639cfd2a24211394d1c2bacceec8ce7b1fc423b2cc8d6a533995b45af5dcd14f61e2d7d2fd4179d0e1c2b8f0975afd9fd1571a1daf5a938fad6271dc1e8f7cd4485766b510c9ccee314e3f28ff45544ad51e3bb289ced453651c2835d64c7a43c565d415ead47e2745589d50626cae46b133963bd91d9172a97e9f10dba52e1097577b687b68ad44c2ef640ed2ea24feb539baca6f367d5f))))
(pk 8 31 0x7869afbdec89c44a2a2b3fb3e464326e73bcc8975ed35bd6263fa9897b1d8e1552308f1c2f24bbc31c93b3e04e79a5ede3dfb57903dd21d7cfd0bc15cddfe70c3cc1b6e7d4d0f2f6ab7b24bbf6f0cfd42fa7c57a14471df0a5625dfaa45f5e495f98d3dfae500a25dfab3e17b5e43397ede48e9553e7606a156e6b07bfce554fd457c5bde7d112fd88e1ab9bb64182f93cf2ee6add7b47e9ae96893f50c43f0f5bbfcb4eb4e1cf4f031c79add23fe9d03349c33652e34bbcf0ed8834e8c8b3b2df28562f32e87e927b2141e26cb91c0af49e6fa2e18cca1b4f9e6266b459c9347a6ca2ce57b07a9cf785c8d2b1a1ef6538ec1ecef6e939d9f3663cfd5f70148c860f459cadb44bd2faf35f))))))
(br 154
(pk 9 27 0xdd8758c7a8f883bb555ebee7bd94cd4e4da6e3a1a6ad378f07fa49bb766602abe6ca9d6d4c76b383ac71a42ada358290b28f5349b6ed1f4722e89e98b11210737390f1120899bfd26d4e39eecba07e51cd98c6ef67fa0cf7ad3db140f2d6726e6723c5916841ec6aa2f3044b1c7a50374a424b8ec8ef088926df712e88ce8d2d26c7592e3b7f2348e79aa99cb4ea1ea6cba4a6855b538690a411ef9b83534a68d3b4a477330fce694390f6c88f540da729dd48d42253ade8dcbbdb26e736e9d93f9d4a642aa0d5bfa5a53c58a6827217bccfa3d9828f4da7252158c2f22472cf83c431e525a5d10eb929a63720db22b35eb28d73339b4cba1f34ea78ffeed5c31b6729aa70dd6153e8f891b61ba9b36999c74d3077b6cd3594cace5ee7c763c8f338ebbd874cde67fa3cbaaa79a9cb6ef6f11d3b17753339bd066ca154eaa73f70f3ddf901bcde3eac48fd789cd567a784943467553f2daa99d68abb7163fd6cf31d8de7e658f3d3f494fb9f3fd99feb44bb2b5e0c311b322e77667cf5f755a143)
(br 124
(pk 0 0 0x0)
(br 98
(pk 4 11 0x47137ec7add5b8cdea0d4792a95955f)
(br 118
(pk 7 25 0x4591c4c8474aa24be69e4eefdbda3f60f63953d540f2d13414bd55177679851ebee8184719cddbb18d0951818ee34713bb2a288f0a03ceddca9e8ba5e917b376cc9beefda1fef22c19bb252719912670c6a4750e225f78f22db)
(br 136
(pk 8 24 0x21beb7a5d7894c3733ea9e67207db2f4421fe12de9c07c1fa202424b81f961d4e8cbb8a60107b64466b189ca094f2eb7629f5173e0059f2f5ba972729c844e4b9b2850bce50e164faee7f13419d8faff0bcde42870b3e5be178915c3133f8860c3ba714f453b52e78556682937f85f56a270dc16ca70cffbb13ecc4270d04de8f2fa8047e5a467303d7d5fc46ce58c04ffcf89884bea1e8f2f6cf897215266078c27340467df51380a6ffa0a382b3c7e70ce66f3fb48edff07e38cacc7859b3e0f9b9ac371392e48a11cd3d9be0c76a7128fc9eb9308978557119c9e90f7b4bdb4cfa1121e726b2f64c46ba7eed534fa4edd3bd844ad35c3b8414469726a6d29dacfdbd9727f8c380b3e77b15c4bb977fd2f68603ff078027f51bf3dae30c777d53c5ec9d350f9)
(pk 8 27 0x15e0b9398f54ef68c534fbc89f137f7b4bdbc4d62bffb751d4e3143bc295e48342a694ac4225745dff2f6413ffc522265afabd672a1defcbc4fbf79ced778e3d33b75e1f489a6626f1689ac893b9ed3bd9ad22d3788c4375ebfc47571fb2a9e252ea30f11d1506a8574c2512406f6a9cd6f326d56515c77234a956e88f13e32a52e99b749745553db9ea788fc73fd9e3129ea72335bdab11f83d15f57acbe42d79beb6a11293609d4b5f6d873b6aa9ab1378fcce5ad32f43ed439da8f1d4e9a5b6a67fbca5fe873f86e5d214a92c78914db6d37d33bfc372eb3ea627))))))))))),
(br 126
(br 145
(br 143
(br 156
(pk 9 26 0x9799b78bd65aa740b3f4562b57ff9469c32faa5e8183148bc6ec39050addaf15f2aa8d32e896b6257ca4d217898e92bd48d7ccf226a7bbb4b1297f1f3811dc8f7fe29a7bf034a2799229e145010a3ffe4f302179fc7721cbead16f3f9caf0a9cec8753ea70bd22cda15025a7f34d08edebfb97e1a39f1a5128539ce3bf53efb85bce9b8a2a70142f7850e92ae654195d24511689f99a796881762cf1dcfe19f992739fe513fd5f5729538d8267a8b4328edcbf7f25f34472a130b5b26da8b46fc9071a70c198a9ea7f29e6a3583d9e7d934e6e78868e1ff80a538591b2e129df65fa361507ba4696fca0c4d4f490bc1df0dc54e70c3e5e138653d06d72bcbf8d7dcf52d3fa4830d510e013a5553ec3671e59de2b6aa46ae125d1a66cff874a91aa487cb84d4f5dc7e761386239b897a7bf32e74057843643ee9062f6f63d90ec6d7d3d9564a156ca42f573f34c6b3a6c87ff70da6e837ac5f1bab6a906b35b0a144afb136ac890a7d86d2551822096a69ffb241b31ba8d5f3bcbbe8bf38bef67c895fe58cd3339c5dbf3dfaa97fa2ae15)
(br 159
(pk 8 23 0x2d220134f6bffe53fdb4f32f7dcf54aadc9793d9ea7f6c8fdd94fe0b006cf29e6e250daa9ffae7f7792f3d45e4b72b53ce892c9e12be6f334afa9fab9279137c9fced6e70d22ff1975cf73fc5e3bd2a5924e42a3fb5caf3d59f0f065b8513e6579ae15922784f8721d2ef0a9d767949573fce4aa2f4bcf54a92f7b76f77ddae5713d4ecfbf1aff7678f553fed3f9e74469573b83bdcb452f0c234fddfb1775625e1a1206d87b0375c0d768f14b3497c8c94395da6bf26dbe5c7f5a86cfbbd4b73a56c0b692ad6d08ee7b6a834fb8ffe21eeb898034540aa58595e4a9)
(pk 9 31 0x19d36e9f68d084355537961d6b0c96a79552242ca92f176876d53e706909ad1b060ebd1009ce96cb9b5ae3afb8be4d5775786119d69df0cbb44cfc26699fc590eef0cbe9f51b54f9cecd34a55214925678d87cf5537ab00d2bce78353bc5f796ab035adc8b5aa0d5d14ef0929df17cfb39d0e466d3e74bced42ab5b9743692ae854d174832fc7e577dda6b43f9a682b590394811dbed6500951678d9f6a0c1b04771a47e0d524a9075f927b7375496e71cd58bf81fad7789185407e96ca3b9b74ccad677c3d923ee0d09636e05bd56a1ad5142e40b769905443564a9542a686fc951257ec4ba61513f5dcd72d4f976b0d58aef9c9b8da692dda068497e244d37ce72278e9213f9655bb4d6b0825360954ab6b39497aced4d584972394520074d511dfbb92a0b128681b4e5d9df670cc12b8967e77c90ed3f14f338020dd3539c738a0292523bb715d7e09ca004d32fabf561fcd02d35062fcdb12de5087f51389de7a8fa94f24010e2845f7dde2852eaa2e4d1092d4d0dadd02d7ff)))
(br 155
(br 139
(pk 7 22 0x74b5052a52ab0147be8a2a9540476b1408eb7c77fee2e933ef6e57c2f0eea5f75b8ea03e22940974ae9589df7100fa266f13fb3e1aafc2f5bff99e7bf032f19e0e96289497465e09742af7c674fa1cb477deab1456f4b14ab3da6bd0eeba8c8a9994b9)
(br 115
(pk 8 27 0xf2ccf39ef1177fefc94516bdd9bd7404122eb5cf207b52152335da540535d65ef9ae52cbaa8e36b6e253c81dde0aa5b3c440b1debfff2edef827d0efe67e881105e792a0a44ff77c85af712ffd8297642f7d750e00e9c6ba94625b4f678063ead768b2e1a965efc08bf5db1174c3bf4b054517be71c8412979df4389835466efc4618bb6e5d9fc22a74ab2e0b7fa0b462a0c2d705e7a9af9e23a701dce3afd66bc0ac482ed20db86f60e5d8c3538f574116badcefb64f5a920f2e67c0f2c5fe7d529f55ab044cfd7293f8249598018ba2f335957)
(pk 9 32 0x3beba3a0e6fff80e771fd997e6fe8802b7da42e8390fb46fb95aa5e235a92add2a2e8ee4216690ead48cbad32134c540b3ac0b9eced01f44e54ad48c7a2fa54fb0d99ce59ea4019da83670b9abda3acbf7b4e62a29d12d1dc051dbd6821da71a8bf2be0efe1138ecf1f667996ba4495740157ecbbeed77f089c71a85f5bfff47b527da786a71d0117444747f4697bda84bfab1b5996887ff6ece384475a42edfe04775703beaefb993ee0e579f77a8467695e64359ba05edff345fe16cb9fecc0b95003b700ba6b54bd7e3b98637ea954156eda6cf558fb9d0eda8afd37ac02e794aa26f8399e6965ca5012056a2f2df450e30c84e48cdf8a87a039d1a9eb950bfb507780cfb3e704b444cdf36eb9f70bb137b8c305133d39c5be26f15f8ea543ff5f3da4264f198bc5700c6f9dc7fb759)))
(br 173
(pk 9 27 0x3b464d382bf3f389492ec4ed347286137c4d01087cb1521d8ea7088eb41ff17b9fae845ec55017fbf6dd95585e2a8a047b8474c4f3896a0a022639d0ea4fad4f5b16533adc5869a18b6b98e3d76d7e8b3f9cc5595fe5b5625c5fdcab2c4ed3e71969bdf2bcdf6b9fcae8b7fa12d049d0eb7fdb8d38b593764b3f41650418a844b2b73f45de86135aad0104b29deed95e2cb931c75743f559c98e3a5f7588c758cb06a1b5913196ecbb24273412fddee944b5e1cbf5b688f53551559bfefa9cb7968b7dc4b7dd22269a6b17cbb8828eb3a7f679f78bf25795f0eb3019689991e9fe9525c92d679f9afbb0eb1fcbd08dddda692a44ef7be968b833ca58fcc78d3763ac51492bce2ab7bf941f663f93fa49d0e9fb17f76fff7c25b7ba48cb25ffa9bbca6ec92f7cecbcce1fb893f78b18fae43c1a54af46cdcfb96f29bb5dbd376e46b5452ce4774cd46992279c59556673f9757af17dd1704bd1d590d08aae820a6b25695ea08695ed70d4feca15)
(br 179
(br 125
(pk 7 21 0x5eb2f93018e8d5fb41996fcb7825fa10edbea72dd5c32ba06909be9549406217be36ab17e17956bfd105eae3e64b6f941df9211d6ab53fa24b7f08414bf3af7cb711539befbb30cfdea6b34892968be6b3c993863f0686d02e20d50ee4811fb1cd712b359)
(br 101
(pk 8 27 0x8b087c96e64ba1a33835a9a39432e437a2ccec0125ce4c72e86c4f65d4e1a94f7ddefcbc32d12d7dc9485da0d40d327e2d4c94e363b3fadd977b2ae46bc94fbdfdd9f6722fa1436079a53f560d4fbb34687e67bb4bcbab54586cae5120cccf2ef0681ae47ee23c47a76861cb95ef6a140e40632ca5d5baac3627ad5a24ace250cc1fec1efef99b675491059a4a254f80a85049c5777ec94b58d392bac934790741a1b1)
(pk 8 35 0x8306a65edcacb8ec0d47cc1eff29da0d0bca6f6dccafe5d45801dad515aeed177af52de69b44f7acc75553aace233794d132dabda5e8aecb6a0f6e33e4d6d5e2a453f71c55671f5cfb8cb6a0f343c41cd25be6da7954e27c54bd0036ef9871077f14bdaf500bd05ca4a696ba2adaf598ecc5220f77ef2743303dba0c64ceab459c4a7f76362fd96f4514195c36cfaad35f71d67f3bcc77ac75151daaa2e0433532a2e86eefedda3ae4af597f944f1a58e7f552ddc34597e76bd68b1d681677ec0d28a9ce2058bcbd9506a36571d3f2089e717ad54ccee3d95aaac365afdf93899d55be3df2b86a694db713d55163b98e95539be717ac7602002640e410d2f62d9b0fdbe3b4df6637cecdafba122a2fc646b16bd2bbd6b531c7556c4e40d3359)))
(br 134
(pk 7 26 0xd249ca8476f7c5f4b397edf7054955649aa9af13fd6f2fffd755ca49a8995da41112eb4a1db89ff4ecf1a325fcff912ec07f7d9732cd1fc9e039dc8d33e9f79039ce71ab296620d950ad12cb6ac67350a2f8c9acfbd503b4ce62c93621fa0db)
(pk 9 28 0x1af26beff3faafd227f9c7490b15e5e36b7c8d691dc1854b3c5d65782723dbd663f17cd67d968bf43af7fcbdcf1acbe7d8f59f32ae8fb5a178eb5d05097b2a3c775974dda62f9aebabf40876dca44f21cb7bf6785ecb82a2f82cfc3bedae9821d6b19f1d263ff82c3b256b456e809a4e8ecdf65ced4a85ecf0899feb1dc7498e52ca66c060828ce0bfea2499a01cb5973489e1a9d01edc919a3d6782d5117d02526b7a91a5a829b94f3581c7e87301afc4f2920fbe5d7233bd0d3286d040549ba5dec119ab8ce0c5ac16e9b42de4ab026b9dca5561b2a8fed9f79a59b706e2c76a10cd6d96592ebe5d9686c356ecae0e7f18b65559c52d0434d7d9aabda036a9df53a0cb29a1b3f1a5c8544b3f31c3533f22546757e4f9a19206a152ebc9a6e49bee8d2df386811a55cce3d02bf71ccd1f969fcd62f81a8695d0274bf1da3a5d416684655d6cd02672ecb19d386966b3fe9425d56799d4efbb5c368b4d55a50ed56486d3f6ba1395bb1))))))
(br 141
(br 125
(br 139
(pk 9 27 0x4af2fb8959897378d19882a6a35fb5d4e8d35bc54cf2759af0e6be89e5fd452745ba53f12d596c672dc426e8efcf74112b90ca7e8ca7d112ddc647bb3d0864996ccd957ed11d3938b12d73fa059e7616fc9065a0cd63d134a423f048eb20dc81ca66567438eea221d99a5f7231be04d153c90be2f19199e109711577725a5cb1e47b3e3899415bbc8031e9197475344de27f5a5d639579ea2ee7b96bcaa2b734b2df97ee2657643dde4fc813fb3ca24a6b8e9c34bc24d7206fc95de26ecd9412d76ec38545bddf894fca24e556bb0ec74a5ae5d9ea9b8fc67fccbcbe8e1db288f0efb8c99b454e17b3c9c7a85d298c9da8f78b3132119a31e9acb6fc3f56f5d6406474f6d868717cbb110a6fdeb625a7909cbf9afe101ccda4624273d6dce43280ca6d3daed1bf37b144fe69ca37c09aecf09329ea3d34fb73f9ca04ecf2dd2d29ca82bdd0ad13b377cbdf2ec0e9b8fdfb3993bb)
(br 161
(pk 6 30 0x1959b9675a6e1b3bcbb4bd1a23ab9f34194f2baa0268849c8de9429dfb5f765a5fb8a54439e659221d0b685e7110eacd9e5ab08bc43ef97e695dcdec94b5ef94daeb74e2681)
(br 143
(pk 7 23 0x17e1ee40e52db49afc9749469956b85f26178c9359902275149104ff3ce599a5a6322f9ad4e5d1d0bd0ecf2338626726552671fa07ee788748ea3a4b3ce5fc3130edefe494193d1d64d5eb2ec5f68b4c5719fcbd76d04d79e33da4ae52fe5fe515cec7f711e41232d253e255600cfe3f7ada2719265a892c5e49438050887d37dc74d6265791afd2a17949cad)
(pk 9 33 0x175aae690a380712e56ec75b443684652d9f0f7259a80bb4327a68b589685b46566e40cd2b7fb4ed3391d026d12e7e1b17c656edee39cf9e4f4d7510966a9da2d3376ea8a8faafab4ff126e9a723acae3b0db447e4e11e8e9788c9fd6d91a2115dc9899a6dbf12aea9da23f40adc66087595c323f689dbbb7f3da414dca4dfd8c9decf186d169ecd9b75c53795d66521966717c36726bfbb4f3fafab4d2f49388c8454e8a8eb1a4fc6f66d1427a8316f7dc4146f9b86f42748f534097d3ca84de6b7dd1ae43112ee7f665533446ccace5d6ba30ab663f8fdcd59f4292bc4f54d6bbf601974cede4c42cf99d247e3ca14682214a7f0dbdf40bee26d73a5a1baafafd5c2fbaa2afe3a43b3cadefc3de0457b9de0934dd7287f32ad4d35eec748c36b9de579c909909bc2ab4690f94e5052caf21d11fdc42f06e9c4221dda556ef7c22cf539c44d99aff75b27))))
(br 105
(pk 9 30 0x1af1e31a3d37137be94636f1beddf7b6179fd9f2bd1a2f9ac4c77c9c97eaa4bb79c5167c85568e339d65b1b491195ea89dac48851dae72fdbc462928f555be7826cff264cf5bb2bcc197e0e090ab8f5b1dcaf15b824d27f1d6461b132fdbdd467c8de4e40e2683bf23ad0b51e684c4246aafdbee3a7696f951e8d4291aea46b3d1c963a944735ae38706797f0cbc8de8ea60718c9dfb31ca3d013127ba4b5ccf1f94e27a3db551049c56e5bdfb299e3613d98a797243b7763259f76647a1750858c991e32babf68d04990dc18b63ac6b44231997f23fdf4d897998be7d9fcae5fa12335cfda25521ca5fc797ea6677647875ef70e8b77bbf7e2073c575e03688fca6a89ad34ed679bc769e5294d1ed1b619aee98b4f73cb3875d523c8f96f3f723c99c9e5083bee390b4f0bc4c763cc8671e5d211341bc9ceec3acb73fac7e50d)
(br 158
(pk 0 0 0x0)
(br 100
(pk 8 26 0x1d95e39cfb066d998693602cb08f3dbda6aace44e3ec330d5f9db3e9a8e77fac948594930534b57ddbced7b4e44e17d759779a7b5369b89c7e3adf73fb186f3f3009dbee2723db1d677b3e7f39d318d5e31b589ec9b96631d1ebee82ab2395ecc57fec3d54e289ce3aced4adfaad9ca724bbc3ac61d9a3f03ab6ef631f85eb74b4d8c7e2212717ccf901a3a1966b11f89d57e4996eb35015e2969bbf6267daac187504055f80d28990ea9eab4193677c78f28e0e1d81d2d6d1e83134d0147eb7378d95617c6507e4126b250389a999f55ac2579f65d7dc4e2646636e8bb94fbf0bd2afba5834fecf95e926b1df23b59c51217c9c74ba26aa4a6b471e58d36832a8ecaf29ea737c22979fc46e44e8370cf2637796c1cb73cb1a9ad)
(pk 9 35 0x19d2d1a14dca64da0d34ed5ba14b42dc9eda3a3caf67cba737e23794d138ceca1789497b859e7bf375976851389b7267b68ebc479afa5dba1789e2be5d947299ed353bf2d594f3349b2b8eb13e5e2d5e2689ab696ea9f17d5f11e5cbf5713da21784bc7b17ce185ed113dba574b588d26fa7b719f625d1d2f510195f29f962dc28f3b4014d4f6ca5a3626e48d292136df741b19a642ab6b2ddfb19db2cf237ef543a420e557f12acf1449c28508b12651ea8cf262233a44beb0a27667fddbccf1463cfb9dc4f0c4af3d8db53e579acb7540e8d41209ee1d4227390d0351e4c3449d6d8631bdb255a6bb41a826d235db3e9617f92de0f6d76e8ea793ee4a84e535bcda213a53552eebe5de9f418d38f238d2ee1f38d754a97627089b50506636794c9e068e8388cd967a0d541a633794ff611f28f7578984b56fe233bdf88649becc46c7bdf3699d054e811fac4c6422c58c7597eb47737c4dc918ccede70c00cd18d07b1689bf28c4d849d6da0c1a070d9fc4cc99b03169269925232aced4267a6cbf17b1b45eb0c43446ba31ac50e5d19570363d5475e2379dc0f6c22cf89c122786c58dbb73a963ae8137c4324ff01)))))
(br 135
(br 173
(br 163
(pk 8 24 0xae5865b6737b2dfbe83558af6620ccbe722b582f4320c9b5f86b9f0f5eb19e2aac1a8337b67ce5a6431f6726767d7af6b5d06390d32457fabcd34190d56e6a316e92ebf252f81a8a83364585c95e6f6fb2d0ca19feae675ea357eab3aca8b59a0acda2b740158b2ea72c6fccaea32ffb18fbcf3475d7a269567c6be4a886a476b92a35a7f70ff159f2ba49f7ff55b5c6c570effcae522bf84c62f3e63ed5e95238e2f9e28a5f861ff3cc3044a56227c3962ea2fd17ff2a499e95388a4d3fedf1feae66474bdce4757ce6322c54f5c9008c6af8ca9d776e99c7a7e18c33a9be08ffb36f6a6c4deb8578b7a17de457afd58579d649a7655886cb)
(br 185
(pk 8 27 0x12cb17355d18bee3d6f2c5376d04cf1b358c997fcaf29409fc06e7beee44bb6ea298d5ae0da5b197e636bb2ea886d1a6f6dd25a3e99371a72ceb6b9e7d65d488f4629783ac347aab68b3bda577dd6a06aada67294f9c7f5312caf4df353c8d437f41d63a1b9f0340d317dc36251795ded1d5a86a81004cf7f6bc9077b961a3d2bbda5fda8969b378c43537c3ac35bf55975ca440dd30de1b9f5e8e72802ff3cc13586d260c31bc86c74df0c2911acd1efa5c941bdafabf0bc95d14bc9bb7949fbd06d5c3b2b85eea1d7dcfb2bd0696f6a456c35ff59)
(br 207
(pk 8 29 0xd5fd56dfe266faf432e41ab9cd7fb8e9ace2fdf934dba92ea39d7e3fc5f6d2a6b43a0ca4e294ff7ce0bfbb563967aee17b92bf6f7cded5683432daac6c5ff91d4db3e0051cff3937d7a917dce238e9cb1cadae8e2ff144bed07a785f14bf6f0cffa5659d5617ec75533c8d4ff7cee52237629e8f32f3e37c992d29227357ff97ed7725a50254cea79a89f3fdc6fd59a6f36a5aa45744da2db1bc6237f48ab58d1ba354b9a3934d8c4b6f4392ea3349a74d38a9a69aea3aa6c6f691372237931293675fa4b08c93ee79f44cd36a26c4adedf34dbab63b7a066a6ea8957de6ac259a005d5e5f38ab13f28d4d09a99e4e84f443de59c86fe6bf49323fecc663be8dfb92ce875bd8c47ae7a0d344adf5b2ff4487fd8765e12fd72397d92fdf59)
(br 229
(br 42
(pk 7 19 0x3e9d447b69a0d967891e93e2b8bcf15b69a6bfd5bd86a0d5e2b62bc35fb91fc94fef9f4941a7cf060d4eaa629b18fe0d924a8cf2564f15586a9aa89763dc94efb4dfea7cecc5bd055a8d962473effa0929ac591b558bf972a791a97ec67d53165d41987660dbe7d7)
(pk 9 28 0x16a5aa3a5e82009c8e2a6fd8c8decc37fed449c275066de17cb1ebf5068a53bf3581b6c53397d3a9763ad064b2a5bb08cd8c4a67fe41a5be71cbee5fa9cd0de732d2a754192ac9a63fcb35ad9be834d4bd6a37e3e21a812bb4f6b9af2245b5378be036dfdce6a3be94c46fb589b7f8d8df5922a317ddfc0d3dc0d472de501b153a735633c47af68be6b0c2e4ea48c91f7d3cb794e608afa573541559d4917cecf78936cda4837fb74f99e4a2ff569a9d347cd285173a1cfb94df61b26c75591a88e5d0af699ef2c66c67ce5dc6a5a91fc85e32946d86c332ca519722021a77cbafb8f581fa34845ae665280b4df4d78705f1513da28ba78ccb56f29b7c3dc4adf62144d73dd626895c656324d7871bf4f8708473328bef88b6510699bea5e72d158ca8ae4b592bc7dfbe4bbb9f39de430354d9471474912b30917fa6632517c225d358b61af1547ee1da3802827dd7045c962353eb45be1b1ead10bd990604a73dc7))
(br 75
(pk 9 32 0x9b0681b9e835592cc9df35864c44c9704667b877b3cf862b267a388e74913be3453c68d4317ce5e8d89bcb44fa34a64b870d964f9c8e945864ae4fa72663f5534686d026f8e5f396a8e55d892f4da4ba999de3d3190c746226593efdd565dabefdb452fbb8dd8d1a8b5914bdfb55b4428fd7dc6277dce7b52e0873cb6712d1d564ba0d5f2bda2979df04b743587392ee3625c899e356e12f8c6d646b3cc99eafac232fd9e1b9a9bd9c49bb2abe89f18ac2e7239de434bda267a1c6c3529db19f917ce0cb3378414105b6fa37d6525d69f791986fad57b9e7ceff55861411d16ae7b67e74b2c7b9571a3db2e0c311d7dcf96dac8a644a5339c6a24aca39064a1a95c6c1dbf2bad88f9525ae17999f3ba84a82477fcb0d1ce96dd3fcc92fda67e291d221b3589bfb8fbffdb22de97e1ada8de633a3eb37f8cac4666218db25fdc670496d6261a32ee2ddabf32f7)
(pk 8 28 0xb2de1a9a658afcb26b330d2fef59f4529036040d6f9a6e73cd79237e5198e29ed5f19968d0906a43e7e892d0e471d898d8fbe79c9becaff49f7ccf5dd1af7ccfb38bc097ce5b0b2af5b1d91c64f0e592d292efd8b2360440b149153ff8af12e78bacb0d6fc738bc3bd9824679e530ec6cc6731a39d063acd7ce3325f898c97e21a4b9df7eded4dc62cfa373c7642466e453b099e64d6299bc6a318d8974f6c0d3f9bda0c96e4f55e89e6fa4ac9774899a0c98ce666c86a9792f7496364b8d3be5439e299be7234a6b6fb99c3673fe20d61be964cde7ac432ce7ce1b5b75a7df379))))))
(br 143
(br 159
(pk 8 18 0x6d1eaaaee79b67f137dc736a3ac77b79f10489efbafcbb93025be9f24e5cd74a2ec0addeac6ea570c9213ef334124f5ed5a806ac558bda227e51ee09911bd579ed74b3912c6894e9439ebf39497221a72ab996d90a9d1567ffb79da7bfce3a9c13f352227ad51565de4859e3dd33fce39deda79ed7aad909cb2e27a55151ea9d3649059ebf12fed5f719551ca6d8969b29a6f9915ff0f50a9)
(br 166
(pk 6 21 0x95df55f9310c28525c5f55cb1df4bdd16d85f716a346ab516e996d74796f05cd374c88b6cb757373c8b50c1835265baa4b470be4a2923d50d4e2fa15)
(br 183
(pk 3 4 0x479697bfd5b55)
(br 103
(pk 7 22 0x355594cf642a81413bdbc482fb9eaab3a0bc97e354aa511adb22d2bcc8ff21961a8ef90eda82f21f684a2f26004764954154b9a258bcde2692aa12348fcf35bc856239aa7cd24a76c5fb95b131d4bcbb256990f546f096b89e8e156fdb204bccb196994b5c9ab44c5b0679532df8843e46a553dc150b)
(pk 9 33 0x73b48f7ca0497fa917edbaa7cf9d1ad3358d67258a2a5715c319253fed338f93eef9d083d7fa13f07b5cf938a07eaeea7dbafd8fd1a9135bd43d677e59d6a4b39ab93ed2e125468fc9735f89e498de750a39aa378fdf416d758a0554d69227875b7b7fb752f38898e92e8e79ab3ef34ab213c4fc3b4b5595e287ffe9b6cf27dc6aa621129363b292bdae531d6d355a68f778bee3be4d1212aa55bfda6f125d34a68eef635c184daafca0cd60d4fd356ca5687a7dd68748b4ed2fcad8ebf6b53cbfca44f1ebeed12d40bf6e48daaf1133789b7fc13c9a2e1b5c72ef698f4f9df7339bcb61664fdafd0f6a6ec4a5feb70e0b4de81fa7dff72b57dd54cef69ac4d1a3af50e7e96a99067d2c284ed544c754e3519b4272b5544e234db4513da67e2d2df99a640ffd9688255f720b49117e949bd25565bf7419e66b4c72d62955b4d1dfb22875b4a4abf549a5ae215)))))
(br 155
(br 159
(pk 8 27 0x3fd4f94a9df13d56d3415b12afaa4712ea11699df239feb27cff726a267fc54a76f7b4cf3eef20755a908adb12bbaa8989f9b148dae3a47c42fdea11554136b97100927baa2a9b0a5b5068f68a9e838e75ff9df2ca447a1edb0f444d2278696c2c0d1eeb816ab6244c6180a133686c513d90293cbf8a94c3d5489fa27125434b269b50f55277dfc8237e9ed1135a80527949fcb21b425224d9e9aeeadf)
(br 166
(pk 7 20 0x9cef2edf7ab37c8326146552f688f9d2b146fbf8df205d4852f05a2b3e7f0714edf3f9d7fc5df7c2d65d06df1eb786faae59def7cea0b3eede45423d590157ec94b4f556833ff4555140e9bb3cdf525b4b55899de4f07f2cfdc844ded1ee8a81404951537adff96ab827ac4124b0e477ec5109fbaf2811d876816f7be57b5)
(br 82
(pk 9 30 0x5b322f8a2184eabbbda73b2e476b95e72d31e964deca7193ec8e247ee3c7ee915df3df9d9c27526ccff6aa2af29f197872cbb8d554913c55ef58f70547aba0cf6cb21aa54e7ee5dc665b6432b45b067dc981a1d65a6f9c961b79b2ce17e73ef223dccf80898de168aa54ff751d6fd06a64b3df29e0aa0df6970ce644e6f6197d9092e2be0cb5f38b27516c191c355faee57054dd2a8a44308eae4f9a9f1b508deb49ed1c510bed9979f1be7f8f64ce99eb3d720b10d6a44d32d6f169df82671df1e96931fe6fafdca2a4416713d64dba67f13d65aa67ac85e3f71f61332712c35842f40bc4ae6fda95f3882dba915a9ebf12df694e378695f3d2c42ca74d94cf7c67fd473ad65ed882d2423e75a193d4899f3e0e76e92157cb69bf6b09f384137bec344234dbff1c8f6288706f11c74d991cb4d05aefda5ebf8a96d9c3dfb8e477d6bda3bf6d04cecb8ba4a7afdf77357befdcf62d2bc7afba0afd4ddec755d9a65d9172e578df0206b7cae1a741a1c25ebe16589ee784a257e5e37df8de8137d15d72fdd4afff8bfff571af9)
(br 75
(pk 8 27 0x2582a072995ebf1372cfafd772c97628928f47d44db4b5951f3bf92be20f65c0a020be2a5885997a72b8b569e830be58455f55a282dbc6d5afbe7df5c122fe126729afc3d4bf7058f737b3caf40b5ffc78a0aaac4b73ce2df0e57f2dae42aa6bc09beea04b123dc22a2faf8be1abf8c30693637c51a74bcbb0afab86a26b6d175e733a5fff0e04abd7e1eafdc46f95f970035f9df4569ede21d722acfda8857eb45a1621396786a5ab51303aacef3be2bdf9be4d95eea1866f37ce302689455ba9e75d6578ca080d7dcaf7daadc73e71337a0c7872e351cc53a8aedd071ed8f9)
(pk 9 33 0x1e5c9fefbe786119fe6d96e445b7da047b99d4fa441dae03a44ce96fde7c4b9141be60b33ea922ba1e9325e0bc0f9e0b1be4d02015365d76cf9d68a62bdefa545f054f1713e7538af9136452a7cafbb93dbc327b145f312ee87cee28f2c6e9054ef6535afacbb4bdfb7b5e2b6597d9a249bfafc897e4bab08be7db752a28a5e26f7d09687ce0ae784473becea17a1cae39fc8efa7c4f3ce88a60abcbf34a87e6afdd14d76f7c1c298717ac47b9b41630cef570a04a64066fa293618626f1d1f27138633ce3e5a6fb94481028ff532d7ce21dd3cab849b014fb964b3bc164f1f392f870a65944f2fb13dce3d937f91860282f873a8a2b153a5e532d57169f6439f6a7dba7c484623edce18a98a6f9c7db9169ba43adf6e44d23e417db07320bc7d899ce64f32f17c96e2fd97697091c4ef054529b036d8e2b23dd2a574bf2ebf)))))
(br 134
(pk 9 25 0x258d80166cf2b19634fbe6caf5f765c8f6cffcf86729fe13a38247a954d0bc0e4aba258a96ea8364a162452969d08ffee41b3a94e34ab8309c64a64c38ad1ee80a2a67e886d9ef7df75aa8a2a679ee0f7c93ff05906965af2049ec88b73e0cad358b7cb3fa60dbfdd48d2dab1f68d1c7c838e28e1e96a516d516bee320b0385b758cac4e2cb85ee89f059d522ab3640fe6da10176cd2f2a70fc5e816b8ec0732cf8e9fd944d551a836f0c4949767c7182fda4452a72bfee0b1d3d967da64b542a2eb4a29d3ef68ea538d26a6ab94e35a79ce4a8320fb7d653bc7618a8f8e7cf5817cd2605e89365c2820252de3369f26ba9e39f6bb8ecf09d07224d77b1491b35c8e7c8e59b65ce291551d13693c84e69e84d09a2714b39de41c37cb09a9a3936d8734fb449ceb6f6a6bc50a9639e7b23d5b3)
(br 164
(br 113
(pk 8 27 0x87196db4d5430c86340efb95c3e427b6854f794203cafb8994dd967a2acdb0efcb2235993c55bf0a96add2103ade54dd153644f4abef7ecd94485fab05f1ea66deae113df7bf6c32fffccd93b25fbe6e73867dcb1544f43a2a2665b529b33d4ef8bef69acb496e45acecda909e3613dbe33f74767388d4bf129852d17cd6722daa0a97ef36cab65fb9fe364d96d9cd76f9e2b213e5e511082c0eaa8a89aae4813adbf291864dbfcc36778e99c3bb6276225e597fb27cef29dd038484f6eb5d2f338b2d2072981)
(br 125
(pk 8 25 0x1ba39d99c8fe5b75c575bdf07bd46fc96cab45d979f70a8cd099c3b5d6ca764972bcd2d60774fcb6eaeb42bdf1b19afd761daeb3b28539365ba6b715f82a6f78a6bee857b24dbdf3369abcef2ec7e67f279139d0d77e53792d788384e12c9eff2b5cfba6b36f39bc34cb721fe78261c1b5fa04de7226661bdfea952ec4cefee699caa27d82c2a3987591766b45422bac7ecf1d9e62824df49b67befb84edd4dc7e8272690543a6d8846c73b647351027ee5b67967bf2f33d767dc36ba7ddac4cb60e3a67c15592f9ba5fe533689054a61b04a5)
(pk 9 30 0xec0299f27e50d92c96b466aa4b8fcb45fdd0dbdf29907da069d00b6c596712a519787e7b2cfc8a6778392a3b4694ec219acb9cc4a114fbce5cbb17ca75612a533b2893e4994b0d97589ceab25c951b24f98089ae25a3f4542936ab068e909c9ad0133965559703a54970d89e4c5365cab2d01364e70542fee8e304970ef91f8f23acf89c955039ce596e8b2af2ece5a41dc927bec78899a4dab10b4bc770e215a81d556c967e81394386e2a154cf2a082a586b64acf0b0ee29ce13f95884eb66621f28a8356043e476e227a285ca9fc0b81084275514fe956785bca94547efbdf8e44adbfb96c359f6996d985ab5293d524df7dcce9b2d7748a29eeb63f5adfa5e3a5ba5a92b1409fdae4b9f6d32967d35e1072d9d2e8e6a8f10d4d4a332d59f3b3ed0ecd9be1dbf9f74af0a047e7297ac8ce5333261caa81d9f19eb9fdc4ecbdf40a1cbb09176765e475544c151b1227612cdbf2e87f545b6c3b0933e56f)))
(br 176
(pk 9 28 0x10fef88a7a950db782ce2ab1bef551588614887e9b3fc36d869ff429be5a639fb8873e7b2150360a92ef6a69c8ea147aef9b2967a90bfd060b545efb4cf109592d8b2d37be5f2894d67d7e7da3506421a8c41a534b395a3be592643ada5bdf05574f2298ff53bffe7f9faafc8d97cc4ba9e4df7edb3e7fe98ea151d548155a2dfb8e5092c356b1bc6c2bdb482b5d34abf7df70bc1592793a1b322826b7882aba1cf905bdf418e9acce1b268dca2586a526cc91302a834690b95baa7f9361e6ebf12cadb44a1deffac169a7ccef638a44bac9c277ceaaf82c97f1794542a46ca8f2bfdd7b271ab137dd79831f31b33ea67f872dff9c9a153ca98ba51aaa9578c126931ca13fcfff2055bcead14a89e830d8ba5055f1329bb212f7d3f137d6ab69257ffcf64e2bf6926d0678ac801a98e32242689f5aad2add9639e14ff12f7fbf89e6684e13bf7edd834897ef31a6ec2a5e5313211ab3)
(pk 9 28 0x15e346436179f6ab06a1c5f7edefa0c7541bdf5a6f193ee7fc622d6f0cfac0dcb9fffea3d359ff14d38a9a61613cd0d8d5fbf20902d74e29267038cdba87e8a7137fc8d7fe04f8407ca12e646c495eb37e59ccfa5c28d650b1362bffbdf4186c309d59f25de180efb3cd58f640efb8d5edbb8d6672f812677beba374f917d7eab06bee1aad0c8fceae509e464357dd6a5af14d069bce81afdd64bf29a45560d65ee673781c7e0d2daa46afcff22a0e6f89cefa5ee7aceb3ecbbd97efc9e5ffef80e363c83a6c0753559e30603bf63b69817a25eb6802289e6ad1537ed44d4f7003e555bdf0c27bbc21051d14c9c0bb537c7b777895ccff99a049bd22b27901d019e6d5eb7dc6033af7b09df0c3b9f35e69e7f6690d8f3a683978bfa7d2e14bdcae690150ecffb21ea6d59354cab78980d65d4575e9df7b5250b3)))))))
(br 139
(br 125
(br 156
(pk 9 30 0x35c530e297a994f523d9b29c96bd4539a82de297789da2c1452665799d6df59b3788528a4a23d0bbf19b2e9e7891ede4a37b9139aea670cef8a8172a291bcf5679e3319b0567a7b4bdbccfef904406059ef959ec9f6c3144bf532fdde67c552a80de832fcdbe650eb3925b33d988852f532b7bf90e3c5998d8921c4cff97459b25f2abd414542292d26ecb0f6cb7e8d6b8990a08e9f9943f33e132c086b8fd72eeccc9d05bce8f6cf251e99c2267db0ea91f3fa455fd02936e378e4256ff1493ceb8eb333899ae6632d22fd82a1fca5c625a5699fbd3c474e44efe2968af44e8d01415b7002def9e33f6e13327e195bc086ff7db0c1540a34eff08675fa547b4146a6b5c844e728fca2f23d24ce47ad180cead8dee43b028717f1eddbc4e56f2826645e21dd20467aec6b70ebf8013fe78d78f6f97e8f376e4cc747ba456ed1fa2fdba77cafca8139333fad8ebe8a2cf273b)
(br 159
(br 69
(pk 7 18 0x8d29a58c8f7544bf72cf21d491c5319dd92ce90a9653fa6dd89d2f390ca982d063c46ab3f6e7c87ccd28c7baa2cf792933feb19dd1c7087b462239072fd09e29114f3c47e40e424b4a5ddb)
(br 58
(pk 7 23 0x1669377f54ada5e3a376a4ca2ab35089a2ddc929c24960507adfb5d56f14d4bc16a5244ee70c722a89f99a5bb0159ebf3b02a6fb885b9c0303b768a9be7ddc769e6ec44123b418dddfa997edd7cc4deff5d247e1b4f6b8ed2f711c77dd1e0b6e9d641377f5c83af3cc8950b78661c5dfee4d4d59ed3cf5b7)
(pk 9 30 0x1baa8dfbdf375516f43918969ccb7a0edfcf6111efebb7c28c915e7e1b88e3758f99a27ee1c29aa4516e90f4ebd21dbe8a8ae99253e7662551558ec22d76f2dcc4dd29493a5fb7605f9fa2ba54fbedd624a95bb5c22e39f678c8bf6eb79ded14aa2a090264977fd80a68eece44e6ed9e28bc20969f7a01680d4f9c89c6f09fbf09c0a8a824bfb6d3ca0552de104a48a29789dce53b7c0b6bb88c9f705adb4cba72f17d17efcf3c85e134a5e6fa49e1d11eb4e688498cddbee43e4ca8e4946758cdbe60abca5a49c40e5368dbbb253e5d75f17bcc92bd82aeb1c52bc23ddbb2ec43d9f860280366defafda78a44e14d8f1f54124b8859269cc488875a1438e38bf7cc2c768f609089efeb94f249e753e2f12b88e20e23493dcf7fc8a5c90b797eaf8eda492499b6e02efc8c89fd76ec4b6e779a6f4f26447a93be42d769974d2723b45422827e1e78691938a697611a77be539380a29c978b76876fef7)))
(pk 9 34 0x7d5b974623aca9a688ba8c3afe9a2f56511b5deb78becc212e85e25ac61ad0e24f3373777a23495309b295e632d4685e71273c91908f4d674273eb1a35c8bf0269fea18ca4f34f304cdb76d346a1defbec78fb6794c7b90b3868a124b1a31d2e8f3f73cdd795a2ef88851ee534724e67c29e20e4dd7fbb73990ce64e779319ac7eca5d1ea696a34948c4ff70c67ae73e19935b4c3f7f317c8fa7cd9655bbee4b87ed146fce3c8f4cc6885f6f118d6a69f49cfa1d684c6e4718555aa2bb9297659042a38a38bd0451d7cbdb75399c5f0ff6187e7d45d57e48b7d35d87d5be003966492ef0c9189cc6011a69400c392e252119962bce2f5be52be1db44a67d969acce4ac66f85e32fa8f34c628df75e828df8162f55b472b4864c69a924a8f1d18da20bc492e004cec4bc72864fc96e225d0efbbedb96e0e32c796adc2a4bd1cca25b7065eab78705bc536fd48a73d5a2a8c54e534a5eb1bfeec4a3c74d137d282fbd3e91df874fcfa4fefdb0f26883fd4dc7efbb75062735a14a63dcc9688c4e836252f2ecd62e89c76ca93a2e6a85479faeed56198d3ecb3923aa2bb82a4b9f)))
(br 115
(br 107
(pk 8 25 0x17bd696811d64691eb96d895a8be71c017ad02742db6a745575e4f7c75153f2ddf9ef93412dc837ef7c1c8f14407f7d1a00a0de48ebf29e7c3f5d5fdb5ba2a8d2501fcb9a802c48eb7acb73acfa044d1ed77a8bffce8f37b1d600a0b3e7257a344c22816b9c7296fbb0f716eff2ad5f5bb004d967de153b3c511a92d04bb94f53e23ddbe629b77a6004f708d1f4f9d66efd67bfe4820e3c402a71ea8c9407b68f3df38be79e3be5dd19d2ee4a97bd942bf677ca6f2f5e7d984c8f674b7ac0e316e8ceddfd29cfb7fe4faa62eb937601389059ad99)
(br 89
(pk 9 29 0x7cec46423b13316db67c4c0120cb6d47ce28f7bf19f6ca79622f86aef802cf9642a6ed6ad745f10cefe5e16daad8fa8477084c276a961aa3c8f3b200a5f6d49ba0ae883362b7e40a865f32cc09625ad3d2f4090f896bbc5e4b227331ee82460089b488e257cc0285480cce32004f9e4fa5ef211f7ecc94b4bf595557da4fa794b6c12f0b899f32be64632b65fc09f6b352d7934825e168a980aa1d2c74176d559505ae5347b1ee3255dda34dd933c5049c77c6a7e4b998e8be5d1958776d1784d2cf8659d2caf23a287bb88b7c8bff10a96ab22c31efa871d0552cba00965df1697f6b9700571465f9df055e44e5d23b108f763dc4e7e7934cfcbb3b2854b65da2323ac12009c6dec308f539e5353e3d67c7e00a08987a3f464b86040a84d3865f44cbfcf9f6d90599f59f0a92f46aa89b3e3d78412e243ac8f51e96556827104a3415a707)
(pk 9 28 0x5a9196458db4508b5d02cf96435038bafd4710294fd5a1c3f4527b96a3dda43223ddbc81de3150f778a08459869238f5582f1c5fb8f7bfbdf5dbb43b448f528211664521e3c22d1b66f76ec1deb01c8c357d8352d81ec5556962052abdf3659d151199a086a8a9a7c8ce294533b8e33c88e3eeda247d89631521fc060299cf20402251a22ed76daaf3dae3dcb267eecfc2943fd455147e4c349f7144762d133f4f67c7df3d48e38e384fd11c12d99faca7072d91ad15d22238c040113454cf33f2679fca90121f5d153d4a4cf29510672da994236d9e5fb39941ccbeb416ebc88f19b51ac9de400db7dc22cf1dc7a595a04adb3fe97f972fc0aa567d6afa65ca2008ca5e2df2359304b8827698116b3cfdae110389deb239f6ab1f9772ad9b23d48b2ecfbcb3cb2009996a4c12fa817a894ccf5a70b)))
(br 155
(br 105
(pk 9 26 0x90c42cc7f71d0badf65acf691796c7ab4d38d3ae03aeafc0e5d41bece72da5d7e1d30e3a2603ad082ad6dcfe1cf91d811f6863dc0584aaca25ba50256f1e5dd5143a44b4bf2ffcdae7c67cb59e8b6fbb0c79eb73d4970f100d23cd497b6dee7279c49893ac0bfdf8a348ef6a6be7c18f3d9f13f37e35d6eec03db9d1a82f108efe4096f624ba3a7f45344dee758e19ebee21ecba8113f3c058edab3ca7bb3c9bd16d8f5795ac885b9e6f10f6bf144d1968a3a818f35c3a58d023a5d453cafca6cfdd9e659fedc25d3b86bf0bc964f33bf6911d2e96b061d63bf9327e2b767f73993c91f159b58a04fe7125c62955a97475be33def72dfb2986a5796cc8f7251d2e8f47aa3c156f90f063d7c8f50716fcc51e6296ea269720bcee7f6ed9f1e6dc879539c7aeeca6a898cdee7705dab3)
(br 100
(pk 8 23 0x5ba547b7ea705ac5e134824a24952c05afdc33f8f717f2d5fcf234bc2f3bc0a2dc16f09ca5e953f9bd99dc353bec138be053eca7a9d0e13b1955845059f05eb6e3d8bc5cd43b9653db8d2af09f5cb10b133f876964a82c4b5d371d67c0978593e8dbc3b1dd997e6f60b3783f9070f3ca79bd92ed52f6f2e8dece5fdb1893fcb67ef735fc267bbc4f2880e463e607b12cc08ba00b2d989a0267ad9749d2a1db39def0b366f409640edf01de21eb12338b6cba79a4fa04cf7f67ca7463b9be15)
(br 75
(pk 8 28 0x4e5fca1caf99339f78f22a1146825aa08f39e4edf1d2c6558902e040729cceb823c9eb869c84a20cb9624515dc9435237f1eecf8643503825a2cbc546b68f454bf4a091bde7a54050cd39f70a8ef81ec69dae7c4c46fe0705a0451788fabdf6b8bc323eebe3eaf7dae26f1dd8b1963ddbb2ed2f0d59e810bd5f65c7d5e2d7b70df4a0b5b9cecca7591e48c64e18ec9c2b082f8755a2b62b72ecaf2c9a2b72c7a95e59fd9fc515f8fa99bc59e77)
(pk 9 32 0x8ad8628b5defb44ef377974387602d9f5f7be076ba592d74b2b6de1dc9e7881cd7bdb1367e29ef8bc1e8eec14228ab3697dbadb5db846f04fcf8ad76e120345522fcd0e0b795ab3e17b333f7ba54fbad5e59f33df99de950bd02d3c84a23136e94073defc6f1df664ab1134a89dfc335bb4f1af6fe280b70a3db7b7ba044f6f3d385a813b1bf7607386873bdef85b6ede728f0eceb6ed1553f9e5b178ee7cc5a0e2dcf95e713070dbd0e17b5f3ccecf990cbf964b696ccfba293c1db78de644d22c14a22deeb2ed51689c9649767c4cfe579ccc744fa719a532f023defdea7932f4e17b44f2a7b73bd2a87f0902d765c4f68a0c70f7612144f9b76f2cda1c170a025a1785a00b2c7494de54f8ecfbdd29f592ffc5017859bcf0415aecd876bb2897ef98511782fde7048677e4abba9f134045fdd877a7b78a6fe2bce33623dfbf8122ac76191474773fb5d62d1428cdf))))
(br 105
(pk 9 24 0x2d02a814967b1aac8aaa7896a5fde3c1ab64fba385a8e0e146443ac24539a738758c7762d5d397907e6339f28f378414ba094266559752cefb768d37c9334927a6b5523d686737472aa59da917bf6a26493ee97d56301c4aabf5a5f91f909d012de244badef5cdce475bee278ce2f1fb440739298eb18bd63f1dc018962bc2d1f10bea7eac0b69650d28eb40bca27da28e8d28768b30a2af8540bce2d14b679e67db9cebf14d7ef7d29f7672d8f19fa292b11f85e0bf290e9738996fc96667590ef2d129db97eca4f32afd9c4bb86c76ca7cf2d77c97be96c48fcdf42535b5f8f36dae5d13d9f46bd534b7e205e52dd57ecc48ea29bdafcb0c91fdbdf34a363c2996fca0da6105630b5e5f72c4c9a8f51a815aa6aa9740f6e46bcadad4df4d7ed997e2da3ca27d90e59a3e487de71fcc97339a45f3ed2f04a030bc0ee73df299efc79efb3f450e37ee8a7246f7f23d6a4c66f67c8075327eec04cb10f912d9df92ed8ef5b9bd9303b899)
(br 100
(pk 9 33 0x11ae74f3b3e2fcb552d5f651246d8419bf3a7782a05467ee19fbba34f99d35ac315ea737cb43b554f8f1f67e7df741f9d7dd2d9e8e16d563364325a27155f78d23dfb4cfb29e9733e32fb9de9104a498dae6f428665a6f948d2633e3d1954dd8d5d134972464fe6f9d7dc3dda44e0b25e799f05baa89198cafa5669796ecf8f9990547f063191df74d17cd60ab4c944cef63f3396f90d23f413ed9f551ea9cb51e9664df2c8eb2a123c7df90cd85cd50a669b9b2cb9f0da62fa9c4e1173dcecfbeeaacaa89bda6829555bccb2e9294f7ecb24772250bed128c57d29f66357089df74d1b3fb1452cdd90511e89126eb5a53d596e31df9b27697fc92df315ffb8542fb44a5c28760b4384ef5facd4511a43be403dad2f89e4abb99d1c1456185f7d9a26152f2add71e651dd3e797ecdec12964b3ed196990ec163f5f828827ee04e50a85fdd13cbf7640aad31928c816d83a8e9609210b4eeeb29ca0c151907)
(pk 9 32 0x219cb4519a416fda2a8a231017ab1f921fdf21c0a27cf3756f943f7cc6323678bc1fb2a54b53118966f3f8a7cc76ca0b0fd958fc43d4cedf4eaa7ae3cbba3c2a438f53382a6913aae794d69370554e75865469133d99cbee3b6f624ca163ac47e237ad094a666fc9adeaa763095be682f2716d50f55a94c8dbe3cb25103818528cb3e9a9113964352178a347ce3ccc623331a3c2f03a1f5da7a092a790bd8da46f0de8cf78a06b891fad095b6960a99a5478eb7dd6a0d56a6aaa9c4e07b73a378de724b378d2b745cb89d573deb4798913ad058ce76004e7296fb0c25f2ccca5db2e46239528db1983b5caa7ba38d61a91def9309c3f469a6b26ecd1fbb11e7b99eb703db11eed06530593c662bceb74a7718c8dfc6f254791d55af713b444f0fe2a69810e41aadd5f439a4e4a696293f2dfb253f543a14a605cf6c3b6cfb280f657b5c0e6799b1))))))
(br 136
(br 155
(br 153
(pk 7 20 0x17998cffce48dbcea1b368d2df65cbf13e29bdceaf3933189b47723cb015fb453b1fc4f2ecdedfb65d4efb09e8706dbd978314e372f3bcb705a0c84fe7a824a25973ecdf0d9b7df17ede678119ef453944fd4053656e467dbdf3c53713c94d91dbdf5f91aaebe4757)
(br 125
(pk 8 29 0x1138e477dd9f5f17c3acc95bcfd47d5e121c25b0c193d0595ed23ab3dde67a92fdb4f269231e9f687784f9cfd75cbf0d5f3096e7375f7f27f3ad7d567dbf63d17c7cd4c5e36575b743597846ddbf5d8a66b99811bc52ccfe7cc69e26dee3908124e6bfecda4a9797ebb1d92f844174e2f5f778bc2812999673c57452a7b62fc99f6836e9288de54dfb1f35ddd9891be9c6c7f3e63b40af56c4f6e21cc948f566df)
(pk 9 32 0xcd8ad96acd9758921291848e80bc4ced72ec536e66bd3fa5e4b14db8ed01059a50e317ad011df2964733d99f31829461cf5eec963a5f25a56f1395fd71e7124a27438f76ec4cefa3de2477b5ae57d31dab7058ecd2876bb68959eba6ec970ed3aa689ab14db1bcabbd3f9752d56046d0ccb3e64add8cef2748e79810cdb55d8df96dd48365c765e9bb2d6f251beaac474ed1194a0c9975aedf8537e5f19afe59636c66ae5bab1783b3e6fda667408cdb7bf97f6e17824ea7ce1ba709c19f0f6f7eddd894919fccc77278763df0d5bdfb17cba57a05556c64f7d4efcdacb89e5fd586c4e13dd40a0cf9332965dbe1d8f7dbd8913559a4da23901ab8a59ebd13db9f32535cf7bf2dc2c3e6cfda38e1a935391dacd5bafbbd677c1206aaec4beecff88ef211de78030599c5f1fdbded178ab52961bcb87a6d2bbf632ba17e05cf6b9fa929c93c369f399b13da67190db766939aa3ef622bdb86ca4cfbf0ec24bb9f62f11d9ed8fedf8a3dfcb80a4b092ed06751a61c335bb693c27b12762c61efc2bccb92acfb274bc87dd8537e2927bb12ee9fc8b6aaa7405e6c45e9b)))
(br 125
(pk 9 29 0xbb7a479d0edb7919038fc69235e5944c6a5ad12fb91c744ab25d01e588ed8aec49c812cf8a7cd7a3f5f81dba8f493219491b42791302efd02cf86d6e32a40d5bde534a4df1f837175c1bdf7ca187893b4bc0e23690892909caf4a44d55f93c407bdd9c9647ce3cf242b7a9a588aed46b66e8ddbe6de854b4a6537b9f9afae25ae7a9893a2572a6fc252948b744d044a16bf0481c07b0d7c474f94d0abb807f2357ed568f178e4de91793e7212eb4addb5c673cbd3c5348ca794bf4d52c12876b8ec0393fbb3c9446d22bb86936e6fb30ce58de4be50a670cc6969747e071337c7f3a0b40866f69dd715e3c22b74e265a769fa9de4dd4f3e104fc9a34e71df279579ca2a09679e509b2fb9f390a533e7089a57a82328ab3ce556f2cc42ba96b65b21776f25a3f4bcfe8e5bb2ba87e7ce2f1ae326d14d01bc25a6b238e97657ca3146c783506b7f026bd392d64f2df27)
(br 115
(pk 9 27 0xb71181ae52558673a2a0ce0cd97cdbbbb1eb679e7afca06fc0b7f23ec44bdd4fdfa028abd71446e4cab6665d91f15404fecf04a5e4e6513233fac509541bb67edeedc22647b673c3bf3f5005bce28aac7ba028ab3cfe213f0dbc8261cbadba2f9146af0b2e96b743919556c84ef131f35224172859562a798a69678bf7e5bd897f025b3f23eac5e1990f901466e7320f2cfdfb3b7212d071f303ba8b44eb229bd68d6ec1252d70052cba5fbd469eed99b2f206b7e0e7f1f8f1bf7233cf0d995a684f264663a2ce9948c369e7aa2a82fbb2ad4b484641dbf7bedd80a1b46c78437efe5d19d5884fd197f02de0b209008b4228d9e815ab789c6923217762738eab6e964275afddb8b30111b92fd956284f247151992d1db2dc2f03a5efdba826977e85299f39d4124383a34c96ebf8f57)
(pk 9 38 0x744efcf99ce6db729bd9088fa915697dc7737c5aa9926ef12cf4153b309afd096ea95f0b10ba96d24573ab4af886d89d8842ebfe633234b5486ce72fd0c792caeff37beb12396f7e8d0da026d3a97e3547eb97e00ecc86fcf767824ea215a646648c56edf755468cee87e29bca3efcbf32268d2705eaa661b48496d86a16cf49289244e79463f148d96c1ca6dd2dd9e65028f2d3acbcc4855b36ecd6f657ecaa5f7409be75376e9b4a680bf68705aaa0b3cea5ab11f89dfc3267855f9213bf7e26df92975fbdda5a445746d3d25f7312d26f9d05b30fc6d012ad68763d6ade2ae3caf6ea0d01454d94b3a81d9e921a8ca35ae7f790da9d974bc8cba266d2ac35196f6710999de092ecaefdb4d6a7565c2f10d8ad89dc85a264642071f82d9e27bf59))))
(br 133
(br 155
(br 153
(pk 6 28 0xb7038f7049de5fc7b4ab12cf2fdc5025faab4b442f12e761dfac1786c76ce7be0bd7e9168bd6811ef9f1775d9ff73ee573ea0dd44cba1d896bbd4da0d9c42c966238b3088de7737c4f)
(br 109
(pk 4 10 0x6c8a9d8eccb5cef4ab2ee2d1332923)
(br 83
(pk 8 21 0xa46af10c955f39eb1b79061cf8decbc79eb3ca5e08aaaf7115e4e19d6bcebc18f2321848eeba4e2b45f7383ed6aaa0bc94cccb12e41f28ab376cf5fdc2925bd7dd6e739a4ead73e6cc0d999f6ddc1ad9aef17ce4f06cd13e5ba917b41b8f78b3e26d77dc52b713cd2cd0211eaadabb7673219711333eab3e58fdd023bb36f14052f107c95476651e26cfbee2d16e7d4f8d4f7f7bb7865a25bb7520d465046c178c898456d027158aab48b7628133eb5ba25c6a3ac3b757889b36deeaa4e7dc6452f9c9e2967a622ad766d89b7297ac52cdef976779624f1b0dc4daf2f7cef2ec24360254e896fb84024cde54dc77b801b48b76b9eacddf97f89454bf325b9766943e0a7929bdfb670dbdc36096f07)
(pk 9 26 0x3445b6bdedd02533bc02b88afd33a9cd8a5ed72eca473541b708a3d9e3399700aec99edc7dcf72655dd8a203b9c1ab3ea4ddc39f729412df3daeea11a9f7dd4a59e5555c5b1e8203b9abbd3d6cf2dc1e2a5b89c08e3a66bb19ae763376ed26b939aeab0f2ecd7c332cf98e186a7517daf72adb0713b70cb49540e0535cd707dd867963a70dbb7dcf989e5c21f3f6e8ab4f6254873bccb29b764618401ee1f5c4f4c8a9579e029d88796f25b691d6ed150e9355aa8bec47dc648c7aeb92c0a77d899a02dc2288ee58c0948eca603eec9f7e33039c51ed3d8712313419694c056eefef42f0486c7130c762740ca830e1cbb7dd627ccce525b8e8d24badcba471d3767ac1cbafdb4f05cf99fa8bee530973bb3e835465aac635d65db66ec357355b2eaa2ab1053a53c691a8c355b4daef598cba726c94d515b45576161b3b4d9f6ed2c64ecb62df3df73dfc4c7b4087776265d0eca6813287144ea2beb9f7953df8ac106a3273c788e1dbbb36a8bf6ab34d07bb1d8a253aa67d2cf264ce2c35320f768efc5d8d96e8709256f))))
(br 115
(pk 9 25 0x4a8f67d228a861558989795b24b4bc78693167cb4d68294968e008977e0e7dfd7548af9374a7e5a32db91555ca672475fbcbd6263dcd6078a55038d8d34beedef93bf4b29c7b5c8c627be8a093a13a89173cfdc184dbb71cd37223dd4627db75ce135af58021b79039934c97429e180abbaa9f64add9a616dd419cbd60086ca6f2071a8f9c75d166d6e05a9089bbbb7529a59a556cd8a7e5a34af66c0f7701fcbd77e41008753af296828edee106642d9f0645fa60bedc6194c0110704d3cf8f5bbbf1da32df839d01eac471d8f2608aade2654bddbdedd1804be605b481f280246def147b46ee0eff2906dcca8c7a3fa9d6f7005175c8a1d5ee75ddce4ed7848e073dce75595f4af2d76ebd6f12371098ef71cb8a6f277b74952cf981d6c51cf0021900be296470c9d5b6e83b2e41d71f3aac8f9e67d192994abbff59ba123a8bc4165edf7ba28e73ac7abb32dc4c8cb57497bdf144f981cef43bd6955fb121796e7b8c44cb7712a858719607664ac559)
(br 105
(pk 8 29 0x45f23291429f3ac534a61b544dad162594b7660b2ad7e466f1f51d63b82516d82c368168b5d6e870384dab1d322ae96eabeef1469221d7e4c9e60d8c6f1d3dc097967cfb7ec369a28aa92aad6271c61bd66f923305ba81c03a6b2db05a599907b5567d24aaea8e232ad13e946422b1bef6c75aafcb3e791b78a4975063dc0e75671576d25c88c5fb7aa8eefbdb3aa4b3e074d1d2523ad1d555227bf250653dd89a5d9d4d395efa482d56835444d0d95d2a636982d7ece294c5f358c678a6b54fb252e8fd626f33969c93)
(br 100
(pk 8 32 0x3b7eb1365f757dfb69aeb196f7dccd02f14105ac5943b55e1544fcf2225f3c5a739917cfb5591cbb2c1eecd6158bee5d2d23b3cfb4601595569491264799b188a65f388e0e1140e9ad35f9d67e43c999abf34a58b49cbaae1369ac5f11dda53d7725131faac0ea62eb8d3e73edbad339c955607790ccb671ce4aab29e0723bc98dc89118aa25a4b99d54771e7dde402df9c3144b51cef16a9928a6f23e73ac4ecc1451f746f04b3d196217ce1b3d563216029de1790a239ebf2d95306f8f7e6fc6cb2e33df9f97f54cf663ad8ed846ac4661626f9cc9f5a647e6f29e7ea5d2c99fbb92ac2077983)
(pk 9 32 0xbbabd350e67190cfbf1e2f9ef9335aacba43853dbde5662ad1ee8aaeafbbdf39c7a95409bcab3504ba466b17c7e8a8e29e91632687b90e57bfaa2a574aa6bdf6259a28fc5f960d5bb5a5b9d7c813c7df89e6f8fcf9cbacd865e45f8179f5f0bec476e5c010d895bf185940b4ab3ca2c645fb8c631dd61052ec350a31e31c52eb3defbeede37897158cb5228c3ef96fcbf8accb10922ac4cd28bf7ef3c16f0c13bea4fa5e4a5733ca23d06e542f0510bcac6368db963cb73a2dfb99e8c2739808c6ba5f8259598b4ee6f8c667298ee5da2beedfa60023f58f9429c313d13ef7cba8225d1deb457dcce691e4b47aa2c447cb7e6f95ced66cde4b330d9daf2746f467ce4aeb6c002a36dda79b44f3a811882c4e7ac78ee3f3325a3dfaca0c07b9a59b556657bdf0d4640139d2d17282d014a99c77408fd9e5a556f58df96d6525ae5d3907)))))
(br 153
(pk 0 0 0x0)
(br 143
(br 165
(br 194
(pk 9 29 0x63377b6fce412d3dbc5fb37947a169acf5bb444d80496ed4d78a08df9747b003a6658a90df97fb0c456fd5d2d10026f95059f8cbdfaaca63a466c41e9daab4dd9d9628de9ab7453966251e9df1882c3f42533913a687f1428cb33049e395b49a778fd2d626968c9347e8e4579c0969495be5002718acf109fbeff821bf6938a2999ea092ec273b3bd8909c16823a3139cab73f6a605908c229c902ccdb4da69c00b2e5da6ba476a718aac95273917e45f417eaca682877d6f2fd942fb92985f9632ddb12ad266e399bbdc1e9bcd27e105337d69a6e6b32a6a5887e74a4bda74b4f59bcc4bf53002e46914fdeeef1155fb3a29ca49de85488594753ce0b38b2e4db74139bd8e9bf689297357ece70d54f374e72f824ef1937b95fbf29ff2fd9fa25fbb4cd2d345229fa23bf2e26e177e7fdb87f9e499a7b4514dcd25a7252de1fc500bb207fa6b14229938e8719e713e50f47485f56ffe3be28b66b448a53ff86f0b1fe981058a9d74c145544637e5317e7f363d8ef25c4e537eda3bce4b0955ddc8f61fac53775ecb44d6ca52fd8ec8d4b780824574c515d30e1454ff92ab57)
(pk 8 23 0x2495bdf2bf670c4f338bef1678ccca98a6f9ccaa8a30cad1188f761c973f64d584b7746c1a8a6d969a14f08d9f33e725cceee29e9b8dc38a24baee004355d74e6e9936476a692e6cb4ca78c577b090eccdd7cce48e3b2f9c4f3869142b9c1fb296a9b2e77d0abb9f395c94a792efb0e54d7e11d4eb134afd4c7dc8956056c94f212d3becb8759c670e4943b9cf9c1b573b137bb88e23919f8eaad295f7ccbf33910269cf0cff19b4e78a7a44a255f338be7db292a121c47ba366e94c95567dbd917d5f5f8e753c8534d672b47b2b522985f9cf0cb0d7753ea721d280a973d93ec3f2d0fd0bc4e49b13b44fb25e9d1534c8d11b10b34d0cad1ca516b38be254643a5df3cb))
(br 156
(pk 9 28 0x69a52bc2bc2a822fb9cfbc28fb1ce4a53a6cfbd55dc479fba678590a440ac78996e23d3f21faba154815dda6eddfee4a4dcc21d7e66f6a711f978634bf32e77f98300a762369bca99b243aa91a144cae3a366620c5a43e5f71f96140679530db754e404971d76a926cc8f246cfbf8a19f8a44947ba2a80adc3ba0d1b442f3b4da5f88fca9408a6f24216f68a76241afe3c4b8e1a90eedea753e3a675a232fe2968e89da2f69da6d4082cc32be39efcb4cd4e269ba7b3c866a79769e4f72dd66bfc31b544b79c5133d61a1c2f57014dd4d8b5e29ba059e6f230cd39f7571bfa46cd1a779c27cf7ca3d18862a5151a50be8b4e8e7f0aee794a1a6fc80cce3ea009b4172a65029e26bcd6629e2f82a36653c9ee4b01108fd5e707b935dcce6b1e92853bf466b8047d416235266de77d3fdb96f02196defde1387143bfcc91263d8f71d3e602a44153f9af0e813b11a494999443e69492ca1511ad2c2650e19671787e2733cf3447d446bf2350a68994df474bbaf86cf16662648179f58102af2d3429994c951a43dba4b5eec14e3a05a2bf67a957ff)
(br 159
(pk 8 24 0x14dc51a288eda273869cf650befd4e870edbf6f000e514b6d442c6f1ca9f20e2e3c52b8775267bf9151b121a4513ba1ca6fcf13122b90efb0c96d34a0edb5ae769fc12875bb121dcdab752a77ccaf9c729f3bef16ba1cfe7cefdbde445c269be6261c62bbe3a41ee7a311e9e45768db8911988dacf38e82697234f46de454153a1d7fe65ee378f522aa821dfda26d37dcef89e37a9788c3f5853f70bfa79412914a3421440b53393692e738d27696179e744534f24910e6355647242f5459e915de5a13da9a9df3b491f11bb2c8a7490fdcc4fd1a42c928bae45d3228d8daba656b90fe2fa577de087b7c9d24d50a8d48aa20b3686c95f726b7ff114d166d895ba485eabca4a70caea743ffbcb2e27cd)
(pk 9 28 0x204120fd061506fc50257afd2d95567ce7de34cf42b5244cd60dcd12ee41b271c57e4add471f74747b396e0ac88745b9e40db9cfd0a6ce271f9ca6b2b642620d3b44d13461c2f025362daaa483d74521cfb554125c2f7791a4f013fe5c40bffd55af7e3bea25f9044e73e4ded2cf9b444f439d9546f3805c47972c49f369968fd17fc83d89e67ca624d3f2f9cdd4b1b42f14d19c8333a4514d15fcb53a9670ac243afd4e6f6e72fca220e45da4b4d9061b778ed363c521be68eb4535a0da26757bc2ce10ef8af9cd94b533d5f7298dbe291238a76936f0b12349aef523133f86d4b759b4b4390ebfd11492cec12d333dc496e19da8f1ea8dae671368d8962463ba1de3152fcce3b9375fc513244efa5a1cb5f38bc4d94a5e713b5a25866f630ca6bfa70fdb6d441245469106ddf1d8b4eebf278ef8ee2729a3edcd8652fbc0845cf778e472854a9dae10a939dc33ef021eb39e498ff6e43a3ff1ea5fa9c979de7a1cd70b2fe05bfe88dfe77ded24b5b4c7eaa2747a686ce99))))
(br 159
(br 125
(pk 8 25 0x10e274889bd6428a976755768fb2ab03bc252534550e699df2f5b9d94f69657ca79a721cae511eceb8ef7148485a7cbb4b25144aea75b921ece53b2bb79a3fe614e57e657cdee26127b30e14105a15568f46b79d3d95fcf538bc9215f5fcacf5b9aef34e6b8bc7e66ccf642a5ff6791e4021d24d051e9a2978679de717a1dfb025ce04d38a401cf14dd914def9b5f4a24b29e4648a525c3119ee29a9c84e57a5775119f3b73fd77664084ec2ce1a34158a66caf84eb805b7022762f2494470ce549af4e0f76ff0975a571)
(pk 8 21 0xa4afcb25cd3f379039bb250a85dd5eb8eca60101c30ef65e32e740e37cd255d6e2830016f38b3c27ba8e31e3b0028d4e6471003347630c4f6885e273681d758ca3ed8de1113ca5aef3f4fbbdf97beaacfe04b4cf1fd9eb5f05f6c0e738cbec3711fca2389fcc90e7134c2b4f7a1fcf5092c9c4f17be2317dc840e124fdeb6e520e48ef1bedcd0b33c8f01fe84d1e05b4a91f76d2b847c411a93690ef73fe7a699e460125ede2f14c78bd892169e1105a0aac8c8e76496d9c31b6492519dec61b36c4901aad3d97a476e5db4f1a5fcb77edf3523fb86297390e5c091de64849e1dc92da764b02fe9f54c2729b2fae7dfd867caee2179b67dd86006f4f2741d8f7d1ed979ef2b6152eb38694f104b6b8c5))
(br 151
(pk 8 28 0x12c39536b789cffa5ac4ff73a1485821754f4c42b4778d8a67e2613f7614ffefb2dbb551dac41627c38ef5537fdf076ae7fa9ba9925bb458b4def95ceb1f348aa7837567d47aa27d7391cb4fbefaac7e2653d773afdc13dce97bf6530172cc92e440b00b2e4b850c9d865971da5c5bef83632278fca258ba92d1ed8976c5f7f9b2a8a44ea579f6dda350a9a57299ce4bb7b08d7eebeff34bcfb555d97588fc4f8310643aba5e27aaac4c956f4ef25944e48ebb94f6ecdec7ed5e5a769c9df1faada6a619757bf942bc976febee1b7b5773b59f00457ad413596cfc420b267dab4a9d5343bddf9)
(br 181
(pk 1 0 0x1bb)
(br 155
(br 173
(pk 7 24 0xbebe578f9bfa5c51dbb0c8a960522ad9ffdf2f4e4777dc031daf1cfb78e8eb2bcdf13d02a7689fd9b8a8cf37ed95e1859fce12589bdafb9865bf352599efe12e64f44f7dd4e4b2913e2a8168facb7cb99fae1ebdafb8e8c3015bb299bd9af1e1b2bd974b2f87ae78af3bac4847a87831c33fa044f67c4d9b6b99ded186d14bdf758e9914775d34d9f3cb5ce96ecc4cfab2d)
(br 125
(pk 8 23 0x40990f51799f3bcf0673dc504f15d1c5bed1538debd0d95cdf53db33c07b76e37d48e88fcf348ef5cf229b8a054e789079f4b279fc86c87797bf047b3e499f60bf9f1e29a031eb9d614dc9717cd969949e19f68753ab8df6cc97603e88e70edc65e67d4f97653f6c7a8f0d8e757ddc240b453dc3f95d6c4c5372778eccbc908e86c32ba97af5ef976510f1576b949940a5fbb)
(pk 9 26 0xcf17ead052f68bdf33da551489da27adc53c26d9fcaf1e59c4f1eaae179c52f14c0a720e4395c4f789df21d72abc9d87a5d2bbc90a3ce476ab833d938a5bee5567cf8f7ed8368f67e5957e5aed901dfb7be5741a5c13d4de5aef7c556faf5aefb86cdacf89909071e4894fbef2b6167be3b42e080f0e79a735d5c76a3e599259d2dc07178ec5f19391d63a26cfb5cfe1c77d8ca0cf7eaca605574e18fb7f1c4e92db905e0e0bca4bb571c8a6bbfde3c4f0ce7ccb95cfccfe6f5882a406029c313ce21b9605af4fec159c25edbaa01dea3fa113ea39e10b89ca2a952edae693f99f9713dbe3d91794d064b86daeb717cfe278e1b8b3ea7ccfd53b25795f15fc8df78bca9acd4fb1c42f964bd705e3b778b6a417abfbe1c9d94d019901d76122a82f3a427a9be2799dd8cf727bc5)))
(pk 9 32 0xae3a791b4d7051e2f7906cec8d3a4fb47976a72eb44e74bffd56190cffeec8f1ee7c94ff538624063bb3d5158b5c17c55713d18a284d37bffb11e7dbc9181c7ea7144babd0d991d713df2f94c478a28d13d4e4a85a2cbaacbb2de20a8bd8f05495bb40bc436b73a88f4b144ef670a1cc929d44dbb7be070d859bd566ecf6a8ab7a577fa38107efb78ee77bee643394cadad12ec4f65d62676b8ea15a1bf95f725cda3b86c577bef14b29b3d6e33c5f55258913cbb65cb7fbc5107175c8a61bfce72d58a901ec19ce843dff4b13da6289eaa705ea478c89be279bea9904e2fed0471ab2eb7639c1c8e0ab9096007ca122ba2a8a082421bdff3a89e52b1466d058cef25735a5bc20958a145f29a53d46d3b5b97aab7ffdcd319aa071437a364b90518ed6efb8c92ceb3694f2917deb5a3fd69c46412ba1d4703db)))))))))))))
(br 114
(br 134
(br 180
(br 136
(pk 8 23 0xdab61ead26d551bedcaf11648fc126f97959de1dc09beca07c386ffad733dae76408ecad0e9a072bc5b6cd77655c2b658f02256690068f05b12d733a0caf3bd955f3f80ebb40de815de933b26b55392d1c78f489be5d8fcda71e0da648bb46938f9e41ad1f32b1be9b7dc6fbbfe8b48d241f48a3d081677b3c1e4d8bce70d6f829f445346f9d01bdef3717caf412c336534fb230ad9d2ceca3c9bb607c3c7c6f8571554cc8502b71ee9246ca8f2d2783f3bdb7133e6920b624ef409bd94df57cfe27a9)
(br 106
(pk 9 25 0x102deca8b07c7f988b3de47655dd9c3404ab6c42a5a0e79c24fa4e794142a6aaf5e71fe605227cad069bc624141240446b84e1b5d9e77bd4ff3cd8bcaf22d95558280a70d032f045fd8f4fe3f2b049016d3863872554f09fcc0ac9fae167a5e6ef0566d763f6d8f3b5cae12b6786c129afdaec095793cf83db2a05540517cef4b179ca21f45e12d3d16cac4a04fed71fb3d2471dc34bc5166d49165d845bb3bd02d73693c3c2053480209178231ecf529186ca6ecfcaf13d6ed77ec61ed1e7144bb8705e664241c79bdf45e07b7dd6cdee70f3cef3ef419f60e014c301dbb8721f29e5364a5e4393c37661b3dfd15e15d90e510a5540e2f13c369a967d84800bfadc2f4b06102ad01e042d7dc8cef07b3ce48476feb70485e4d3d2bc923b1e0bfc245527def0f72c57c0ffd7c6f4901445aecfcef7859502b74bdd9)
(br 158
(pk 6 19 0x1f62f99ca57a3f438a2fda6e984a782b05f9e453b7d7d9fcf0521caf705ef0b5c7e289c301461a1d701856abdcae1850ac366f9bcfec494d7a3fdc27644f)
(br 166
(pk 8 24 0x9b913eb5f6970fec5e74bc5f0ed18be9da9e0ed53eb841dbec2f77ccb0d349b1440e9708bf61130c7c3d291453705a9f4592efcc5e74bdde479cebce565de788364fbe647bf3179cfb7f9a5ef0c41ad7643660d4f99dba575bc56120d619b854fafa58bb11e72b57ced07c63f7fab79c2d7dbe6aa97958ec9b03a6abed31e92e1df199c4bbb42ba8a58bf044dc972b57d2e136452fb7dd7599d2f3f9a9f07e656ef1d9364ba5c2830ef2b15c256f9949b2fb4bd5f719d9fd93228459efb9ded7091373ed7594f4b368f40eb0ad04b8d1ed71ff2a2a3f2987)
(pk 8 35 0x3e91f4bdae813ede9159d071ed71897687523f7fb29bcaa1f25c8fdc247bfc97764fbfb2e8236a398b07bec513e9fb0899df65609f1efbce1a6eccaa7fbec1f01fec114bfe485615bec8f0903857064c8f30567038f50877a0e3d184684cc77fd42f91f63f8c428f5a479a6fb41aab8cdf340adde0addeb5ed2117d044cfab0d0a7d2d4d3942f920dd97db8c9c2aad14cdcce8545365061231f3ce122f0ef1793b448f0eeb012f0dc6b0caf00ab670c8cb0d0e9a66834b8f57d8a21f90782a3e77936764051473c16e6e2f2892c31441287a7cce57a0cfbaf8c5c276fb297080afe1a1484a24752253413bc04c89351d9b9680598453d2e3c35866c84efb144fa67aa3f3d120beeb570bef2bcac6ba95b969fd241e2736a1c9e3ecf0dfcc2d1354dcf389fccb)))))
(br 174
(pk 6 27 0x7d675b4beafd57cdf29650bbfb0eb63fc5a49f36725c6ccf8a7233a13ebef2229b3023970925959de23a18cba3e4fb55a15bb)
(br 135
(pk 8 39 0x233483e9108aaf9a9d6826f43b5c16d11f8ac7a5a984ae22cb689de570b45e0bd1d7c1784db0aced350623d3067463f29db5d25d3e4b8293ff35158fe5e7d541eca2505e57b2d7c96165d95755fb132ba12585fb6360d83cd1968e250fc6de4e56c054d0beae273e6778259728857ceb0bc9bf907b291c362466fa6ab9600b2db27b2bb1d92f18af53e71a3aa8be26baccf0a1e55ffc4202cb3c5fb0b12c285796fd9d942c1906510611b1fd362b662bc9594a524d73686d5c11aa66cb9df2f)
(pk 9 27 0x3ef33e2909a394b40140aac4c4223d58781605e54952256f1087c6ceec0f9380f5a9b2179dad13d4ef40e7c16ab37ca697f40797dbb1b1e1aeefd92d567b25f25fd15f2f3b21d95eab4d4b00f90eb7edf60ec7beaacf0cdececa2a35db928459d4fa1a5b2e4a3b689742f17cdf047e83af871e386ae927d6f0ea911ea7eb2f5eb009f49e8c464b670f03cb4a5f4a754fda5c1fad25b38ede4ae33dd66c8ce95309d904aee2b1b114aeaf1d980c962786dadeb0aeaf270445efbf1829fe49c4af2972ded48f525e8784f4f9f7aa07b7886cf0b6c830a62222fd5ed50069a0f12dbdff8059b956a7a5e5d8975f25a58304bff83970a6830a896e925cdca23fd065d83df44d34b0ebebbb645df9116bfbb3ca5a6c0f13cae17ffd2e17d909e569ec2f48fc54a3aff2f85f9a252b8614fe66f646fbe4f0c2bc1bef174a6e856caee07958fd4fcdde3c97d068b3d83a5f4da7c2fa285ff1078ea6a3e2b430be2b89e874a2bdd9bb558dfec145764da3ed12afbb242a5bc92f79116ec3775b3))))
(br 141
(br 158
(br 140
(pk 7 18 0x26b30ad75e4ce6b6547b449760ad5d7e1891eed13216d420b545747e79be640f9983d945d246f25f15c696673fe439f82b996f4217cec934c8dc378f5e226ae13850cbc313cce5d9bd94c578f8a17c650a0edd)
(pk 9 28 0x20a25d09899a929b94d6a0d09865194c0e854d7d929255c32f18f392380d92e259974194664fe0d768ae1ab592975083e3b46e15d0adc1a4c6f2325339ac9aa6134437c42547370be1aa98428cfc5d95ccd8ff44971d9fbfce13ff523afcf1a709bd49c0d8f1fb42a3d5157784fb73fe2125393ecd26769eb5138fcd61badc1bbb4ba3583e4d1e0dfc7da184df228ba468a5d9f0c27d37b59e853947afc7f7edadba4a7b6dffcff2e91bf63629678080fe6cd2425d0f51d9eb511c977f03f890c26f8fc271b84dc9021b8fd7e43ed338df8f6d02b6f324276a3cceaa082b272eb3eb7250d99d7e1ab759e3d37ad4f10d23479be0741555a2dca1a2529edfe36cbb362f81f0726fdafde201dbe0b745f8cb7a0bfc1f15ff6dd662b90e51944dbc3766c0e5d35cd105bcfc35a1460ca33d9261a1303afed457359757e077201de2de0f8de190fbda0d689303e37127d926ae40fa320ad344859cf5b581fca350f))
(br 166
(pk 8 26 0x3f3842de3ec4cf2cf159549690a1f23c4437138098f2134ce8c07e29a5d1895884f44d69c8f5a641d5a5f0853723932ba9d5f2d4bc1d2cfdd584e1990f6ce155fed6e1428ddde4fb908c43f67132ea5ff1289cfb8899ada9f746f131bd9b29689c3747c1ff58dd270dd9e3392edd2b09ff617dba6743a5559163d94f56b33c2b5b540f753141f136546791bd189999755447a7d3446ddbb9ba5d958673ecacc80f9d552e8c8af3c0f86e2fa581d06d33b4a7ea97568cd06009f0c5d2caa7d9e676e8bea89ad54b4fe1bfec67ab0f)
(br 151
(pk 5 13 0xdd5bff5dc8497ad3d94711e9f2ffda28bf63a2b19)
(br 174
(pk 9 27 0xb40a8768bee586728f81ecca70d47fb3092d32b621d1f3bda32f7feea584bfbd696d2fca3e1ddd10ec2fb9c86a6679337e2392ff2fb0e9991ce56dbaf209bb85b55e4f860d2918a288e74bacf90a146443b6ce1deedc4506e74c9ad0a0d6fc8eb5269a4bb615e1ba02979492e8f547e7ba199237bcbee1a8c465688e1f3912e475dd0a317f99f9b2a5e8f9de92960fbcb7599584cb4e56dfeff353e779f696bb92e25d76ddab2099e1fd9bb41f550ebacf51658f87f719aec37155776f4383f6cab5b6032ad2f3e2c38525a157497348274855bf24b6b3ca5ad3bcfbff8860f8fc476f7dcfe64c552d37dbcfe77bfcd6e44337beeaa8747cfe9bb7594a24b5610dc2f7de726467a19bd0845421bc123904c4ba9625b79072d55dcab562dc172190f8656907ee079e15f6f3)
(pk 8 30 0x3fd4d4557f72d2ec31bf65d6a6f8ec7908a7156e29ca7fb92e97e22be1a336add047485ebb6478dc7effc994ef3148d95d4711a5c978a6476dba7991c744a87c853f75b25cf3aa0f54d9fea54e28cb3d64f0bed92ed544c8e79b31f62e90b2999e66723cb7965e0c3ccbb2bd54a4cebf7913d4d95baab2391efdb748e7ddbc1f3ccb0c5115897caad04cf6c82b6262b55beefdb90fce92f0a169f7ff3ce3c1a42f214bfcb4f3968c743f2b13320f)))))
(br 136
(br 166
(br 104
(pk 7 25 0x7dc744de12c81ec2aa527d8fb14f18a22658613cb0de19bda79cfe3f9d9f6aad89e0ffdb8c015bb29492fbd2c3493f9fb3b787b13a89f3719bdbc44cfe6b9d9e1b355e9e19f7fb3f6167d719adba52ca7b75e292826f6512dd547a79f384fda3eef017fb349b61c188ed26fbfedc6dd2ca5ad02c13a24c84cf0cd935ad9f632e32913d1ece33e5c3659e7b)
(pk 9 35 0x23cb6855147c116e98f918be674b18ad65cef32f069ec9b3d75f0caecdd47cf711f5a4f17499ba8e17eac7f6f758629d2f28b76ee8bf447f3d9819425211454d7d89a0cd6854b0391bf863a47553f6a257729d9848326f23899fc9b37d015586e8bf6cd43f379f43ecb0e21cca3c53fd14e79fc4c014d559aea285e3042fb788e8c51e662eed51f4dd576cd6e34a65cfb0d5fb53aac3f5a32a89da81479bcfe9246b20f0c5f979eb5daee8355a5a1d75fd3f357c12fda14d66703f90fb27b8d94ec37fd6507cd6822ca3901a8b8c4c0cad55769ac4ca70938d191d350ab6591ee7e5dccf5606e7fe4dd19070f0fe097d9488e6f4d7ed61b2a494eb45a926f7de30ee1ccf4549e428bf562a284a766fa4c71cb467d5d6097ec8d04cc4cde8717d29f52fcc585f7ed151333a58f72560a8303e13165296dbb128f60a7795f110ed2c9f83e265d9ded378802b560a8f024442f2e32e5fab11a3f141f775769ec355591ac2769fa1eee45523ed1f8123e52fe2ef281664dd0721dbc1af9bd))
(br 170
(br 156
(pk 7 25 0xbff5afc3d156e36770a6169b392ca8d3ed39b92f53cfba99ac26b6f0c97fde7d4d89bdd1367689f09df60c1ae6f2cb4a68ccfd8478606879222b1d8561e0b1123ecbde94bec6c8e93627ca3d68fa27decbeca52cd628afc786ce873bd5f59af90919b94f6e94d06d397e9b159373edf999f063d3c3364fe648eebc99)
(br 135
(pk 8 27 0x1beb6424a9794cd91d95cdefda0c4e870779e09cb82de4961adf1367c844e3d4bda69a0b5ea29495cde834399136c14babf3652f2b10e529c570a27b1936db216696f4481adf0334f6df75aa292e0a570ecac8597bcaac9baed07240797614a6ab792edba6cac283470a7924d91b2db67c7ad3794b0c6140fb92d132da3b2e6f2d80969a29fd22652ea2f24acbfd7d89ed9e6b3c34bcbb7faa0cd907d3ece1f95dfea0b65139e6fcde5da5f5f)
(pk 9 32 0x5059f3ea333ee4a70f12c021a7d215f409454dad41e26dc9f73fbdc822b67d6a01136f0ceb13685526e9264bd4e029c9b2009f5bd157b51036687e0916c24b57f4e850057a4e26d38349b29efca56a15a4bc51f5b9360997c784dfd14f9646b68329ad4df5e97a1a7d289544eb078d942b92ba3e871b37e9acf9e90afe412fea2547e9741a8200ad41e369381a00db29e5f37364a896ea8c7c280fc2bccc84efb06545ac5753137e426fca0cb5f78ea17e7251fceac4d762301e43feafa4d9fea2ec172f3b43b17092fbd3cc97c7c2b521376df43ff226c0a72a896c9c918f4b0c3d3787b06f34b69ccbecfb83dfa847dfc2a9c9106879691cf665136bf079da3df47e2957af84d5da3d20a278557d617ed564a5a467de5c5d8345ddf92bea3e2b671949c961f0ddf401470a709025dacf45068f726cb49bdf9e6645d2cb826da6978989c821a579b99a7c29cccddaca6832dcbb29f26eb7a8a27c4887a0f607f7492a7812f3b6cf82bc799bf1d1323c299c196b2ea14a7afcfbf7a691e5813f9c53bed2d344d062747cef42f925585d9)))
(br 176
(pk 5 22 0x6a3b6fa5f3c36e95f47f3e5d3913bee4721176856629f9049d915b2ea72caeb)
(br 98
(pk 7 28 0x1901a8bf49ef0f69a8355a98a2bf137e4f301a1767e6656ecf87bdffd1440af25ebe8c95be8ac66db3e2f86aca928f3f507ffd42f711ac2bba3f4cfa8e5b6d00af32dae9773cc1a5a47aa83559f72659671d07b2ea7)
(br 50
(pk 0 0 0x0)
(br 174
(pk 8 30 0x42176ccdd42aff9079caa679ee9632d7a88deb281295383e9248bc8492209cb85acc26c99c1ef141fbc9e7980812bfb62dc3bcb2efbd68ccd128ef3567202d0a15a68094cdf41bf399d56aa3f0293391be090a8e23fde41370f8c91f9a8911d696f6c0287c2794a4a14d9cb8df66a01f9efb82ca5bc6633bacefa7392df2f308e17c090f1d18a5b33941fbca2561559b219f25add5703a59a93979f33326d0e16e113cef0159709c384d68cdc95c2b2b657dd65fc79da243ef479ecbce213cec2fce7ea095595930bef797dc84cd971a80f2c8b4cbc1b6192b65798f3f25743b745da386afb)
(pk 8 32 0x5845851f5f1d8ac130ebb9e180a75f479d92797667e8ac13f79f44bd9e093f817ea9991d5e83c43a983e0934e5e27498b29e42595d62fbec0957fd93efbf0256182bfa4226edfc832fb4967d04d65d69aa832fb9619235b49b76547b79c532b21d64a24b0de41ece27bcf5f8cd382b3b41ace834d391d99b797e4099d7ff4e55456679711e912fd5898cbcb2d9689aa9ad1ecfb28ea0cb20f672b8ec9ee9d611a87613ccc279da9b70b79cae0915b2e5860f5397fe77433a995cef1d97653f2f65d1c3b15b3eca462e953e53cd6476ea5aaa1d7ef3019fda9beccd7753e477b279b759753afde4cefbcb2586ab85)))))))
(br 139
(br 156
(br 158
(pk 8 25 0x3caf5ea667502f0ad5e2fe8f213339ff16de9a6945330c3f9dc05bc6651550ec9c3b1b8746548de662f0337e17aa9ac221b89dfe9c7f359f8ff7f1fad5975394b48a433fedf0c4e4cda69a264227556894e50c8e4bffa420cff9d8eb7853dbe04d2cb85e15de86e1a4c9f84e3acbf18f98ed7b4e5e8fdaca76f97f94bdab151081c9718672f133da5015e8a63d543d559ab5358d64cfadf0dffa6f3f658a0c84f8a23f6bb29d90bd9708aac90f593d71ea5dd7d4fc7a3b004df3a65c7569f0c3d6b1ea229a1be20a9bb3391be1867f6f826ba2a677a52ca08c90f)
(pk 9 24 0x4c45fbc7de97edea67f4932a969bfc97333ef97249954a6c4d84fee741ff9072f462f25315990cf1edd538c9d88fb4a2a47c9629bc32cc76196f8225615a93c54e671e8a6a732263495b3e5a3d5fc764a28df97e53994f668bf31f9cb78476288af44b7c1e9d1f144fcd4f8e92e53f9f047ee199b80f147d92bcbee2b3f3dd33ca68a029f98a22b25bf29fc229cb1dbe18ce735f2a7852cf2e45465153603acfd0bbd9aa9ca25fe6eac31eb13d74173535f97de7dd05f60e57c65de5464b28a29115878a7110987904bf3b0063ace2fed82d1ec48cf7a9a7241fd1d0f6289fd622b389b59eb3796897b49bcff26229a45b69234c5472d60455f978ed4ff20036b88afd151d76413d7593c92e7d94d4e276246fbd4d292ff4d29699adfc6e87b2e3b008fb2d7de4bb27cd68a288f77915a0d3743afd5f323f861c92953a29be8f91fbf4d8e4670b47a2a494e5e3))
(br 176
(pk 7 25 0xbe6223d37ad56db3efa45fb89de45380b0acc5dbbd4cb6afa3efa58646ba5b8b3ecafe8965c84b2459fd9a449736505bafd96a29acbafb372fe9da245d23cdbb542fbec66afa3650a9fe67413796899fdf4851e594b65df7e31ba2fbd943bef7966b6724227429652f23bac0549b4299f7457d9cb71825d924bfd1e7f97cdd463d133596be99dc7bb)
(br 186
(pk 9 34 0x23e278157d7da1c51197debf11770b3a15fea77917f1f494d879db5a455582c565a84810aefc3d7371f8ad650124eb9ae76f249b6fabd0eefca416415b690176fef970ff55992b682ca0b7d278920511a49589e7f55888476cb61efb8469c9b99124cbc92e76afcde3f7ada65d652d878bae474abdc0f7f41852fd1f05bfd94bf34db4d8e47f8b378c7f94e8513c758615abd6d33276803ddbfa289082d7084f29e2fee2c9ee8bc67ffde3c7eb929d4d774167d1f65332723e092caeecf9bd0133aad1535b28f525fe9a5a0e1469c3df725ce5e582908fc4e1440b249b5e84ffe0b57c228103e3e45a9dff8d05f449a7797d07b5d06813f84f77996538efc4f7c6f3330540ed17643ee080eb6a84546a7df7dfa4aa8bb9f677d54b6d9663e813fb44a896d3937429f6150052d67ca3cf3e57df780adfb451fa7d988fbceeb17ea77cd5f0496b44c8a483324f1619f65f3fd9466a46492125a9b8f)
(pk 9 37 0x1550a26e324aca6e42fa0cfd8253ea72a3c61e70a4f2c9190acd9755c780e9796b8df48cba4ff03beee8fcc9c490721130596476d13f89d1efb5f10dd642abc02a3e929b81dc61526cb635d1527a050add920a5b4e13f44a77f0ede6874537b3c851782f2b211d929c4ffa6ee2c789beeca6fb96974e41e3123ed89bea922f9321d9329b3382a6889793d1659159c74e12cb82a3ec7a2d18b31f09da4a73b23f283c89ff219670eb424dabc0add68b7f8f5a65d7dd5f2965089fd5c28a3dcde3afacfe3167f61dbcd564d9a3bb33aeb328541e2ca321dd1163c1e8fa0de575936fa420a97ab39f0f77d53b7692311e8b486be2e90cb64af3768f8a8fa0c9b7933b2eab05575c114ef30ad5ed337c4ebb917766747c9736476ab4190b74b49b458af0a83ea84cb513ed12f776bb957f38b642832595de6ed2e57be838be076dad4af07c913c376502b0234a95ea5e6ef44694d90a47b2b8d9749dd93627be8ed2f2be288fd13eb97f1a3362ce3590227f13e3d975383c7672d14bcba199afba2cb257dd64df23769bad64bfd2f2c8990867e838926ed4fc68f5abea5e65025913d75aa8be8fb2a149c8f5571b3e0afb))))
(br 140
(br 106
(pk 9 34 0x26e7ea479643d3dafcd2ab5e89b29ac8e8f23e414778c94fe1d52ad98e3a7d56bf28c2829e6d3f0a9050556199753dd617ebe53fde23e14599e7871d93d8fbd3e3a4bcd47aac9e2aa6a2c94be857fa291c851e0bf6d15376eaeff75d64f6b2ca27a5efb077ac97516528f23f1bf393ddf8e30fb64e3af8edf402bec9bb317c7dd57846af755cb10c192ff242a3cd93ed20a642c8fbf1c5a3c7555fb3313258512f85615dca7baca76f653c855d6f0a1d2d3775f7853c82a7b02824aa8b2fa589bec5d222c0b3723e0ce18ecb7e55f178ab8f07c098b2fc2ffa798711f0afbcfb0a8ec8eafa984d66fa5f0be015d6199197c86290574d613747d7c0a3795f8a17ba1dfe79e26ab0cb80d93e2bdc58676852f69dae23cbfcf218a8534dbcdef7a9a7f15eed717966a029618af76ba14fb53bb26419ef3fc3afa9de27f34d186ff33ec57bb5cc864a2278ec6829fb8517afd7702b79c76825d9012657e3b6cb2e7eb5c200fdf5660f1da1ce18027d992eaee72f222d5fa423f6b91dbce7eb13e098ce6c28025a3f21364fb299acbad79ec4d666c9c90b368a5dffdd803e6614fe00b9ab2ef6461b3f76595b4194f6f3b448c3da3ce1ecb1d9de70c516ebc22f3a5e533f52b)
(br 111
(pk 8 28 0x9f18249eb73647a53d5626471df0aaabadf62e96537b1d214ef0a919c65bbeebb4a65fc8a7f4197da11975b0a97c02b32d8f1320982552fad4f335563f9a382a557dc15cf9617d595dc325633248ccc8fb6911ee4f98259198cbed52f487fdde2ddf65d22dede55f8391ece03d5672fc73738df671a396feb2998beaafbde402906be278eff28f8cea859badf609156d8ea6ad47af597cbac128e57eac7d998bf9f65073abddc6ca3afbdeb17d563cabf080ece03a988f5b37b552892c35dd7594f2399ca73ce670a7199cccb02b8f32fbbb)
(pk 9 32 0xca5314dbb1bbeaf56dae5925a6ecc534a4241e323c01e5cdc970aa712b7c5687663b231f83c4f1929ceca7b015386fb07bb78fcd2520f8ac2f43adc4f03e6cb6560afb8380f0ac290294731f54a701fe91a98e50556facf02a962c311e8e91a2c941ecb9659de4840961535652ca79f25de5f73bcd2a7c8c1e33c6269caf63df776fe3bc5d7977dfddfe2b3fb3efbd1f2e8e9c9970befb23e7de0a330445c1779fea247deeb36b725d5966b6a2eefb5907231f66f63ecccb25d89f97428a28f9c8ed1cce0cfe5de4d265c3c162c84abf3d9defce4baae592dd96e9c87334c982aec1533f19feaaa03aec47bac766922c2c0bd73645f339df2f0ace34f71697a9c96e4ccceaaf0c2af2eb350a89e2f91cce854a5b53a98a7671e1bc1c1f7ec97196e99918edae78683793392a123c1fbb1552fc1506ab0482d1642663f15ee4b764972c9)))
(br 135
(br 106
(pk 8 37 0x1bdfe927ab5c74d6512ca1b079647d1b5afce7dfbce47dedd07665591139225a92cacf89d4c8a3fb67d78619852c325f7705653fbe432dd288b522f1014d913c4d772bd0af22bfd8b297bf68d5613cd113e02aa9997cb22b65da250abac514a379ba942a014560755cb2a99a589d347da515899f72e5942fb23fc6ffa0e852c3054948efc3ee67e8ed66af0a15fb23144945e53b2e9a5913c7e796b49ec6c97bf51a25ecf98512fcb6457ee8b4c8f36cf2514120fd2eaec9a1b0a827c91be9c76123dc3f3f93dcb5380a3dd56bf4895e015b28a847f4894e8492b2bd45657d5f938125b2d08864269d7e3b791ee8757c5e2bcbb16e4bfd7eda6892bf5cfe42178cbe959e52c597f6bafc2f42a5e3)
(br 111
(pk 8 27 0x13f8cb2cb9f5bd975b56d1ec9b231f8122f67b45a6831eeab0bbc6592eda28e0bfeaaaee5b0bfc8be2383bec7f964efe34255670fc6554fb5652fbc760b26e0bc7e0b4d9f30f5de237dc0a1d993678c5985338df293dc234d8ed1cdc37729b444d8f7279b8597364239be89429c68e778652e786586bb8af13df9dbad17dbcaad75bc2562fcac9edb4fd5a6092febe691926dfeab0efef2fc3b670294f99d9e697debac77c8aac5f1789b1d9a4de17aeb17c67cb47051bc7e8f67cd5f1ee92093eff7aac4f3ecef07659625f949135584e9f7ec26dbb2f8c93944f191b33c36fda48e78c2a298be3ebede46df79f52f8ce3591642a0dc2b2aaa5)
(br 151
(pk 8 31 0x11ffd2cef65cb24bc3c7ff8c1159a725d6ab23ddeb0c226823f4b1d62faabdabb9ac6c4890a592d6a095e4bbefc65327b2e06ffde51ccccba5920d837ffa60dbfe1c591955239b2f167da266f291299f697063fdf64996765048ecf92998b56dfea7551b68b4dbe19bd5f84f0d8e3a4bc5c70606c2c450e26c96d24bf9e44f3f5fe50cbdaadbda6d38cfe731560a77afc7617f45d9e55e66779c696bd68bf6f27866f665febacacf12d86cfcd6370b054bcaffd0a7fd387e1b2665779be9b092fb53e2e95e9e18ac7ecb82f8c973daa9bd99928be2f)
(pk 9 28 0x374802315dcbb4101d69a55f197d8ed4eab4040f87eb401079a476aff18badf2de510497fd257182a693f6f025b47b87e609074b257183ccfc83dfa33f1368e91c66e4aa84d615cd10e521d7e1e2be365ab2379c99198dff4641c4a820dfd07a685e2b2bf8dfc1379e02af595fdde1befb9bc776cb21ee4afe68a381fdb1b82c14332c07093461c74ccef4d293915afc2fff03d7746df717dfe427dcecd26672fe3fe8896f4a594af1915afc2f461a7e8959a992f13664cee32353bc89b5a4a4c592309edfc7f3b08a5eb2b66d7dc3fb123f5908a0d394fe78c2cf1bf6dd6517de4bbab25b4831238dc188e3f9b78ffccb92d9c1c4d3783d06ab2d96bac5f1ee7f1789a7fe32b11d4c289f70dbf39a42f48f18540d9f81d569b8c4a6f69236a6f1d27f7934805ca167fa08fcc1d5f664295e3ec1c980dad48bcbee1d63fffe37b48d562b039fe748124d0811470edfc150bca754dd35d7617a5aa8be1bab26bcbaad05ec9a5c62faa854a6ca2ecad2c9))))
(br 145
(br 156
(br 158
(pk 9 29 0x4c1f1db0442d635ff8ae67718031f53f9ea3f0056e0febb29ae37b1ff5da7e4b0ee948ce1f652b19cfefb0031b9a65fff9be2b663ed9e1dfd3d6de00c8c66efd9edd0d93735c54df1dff97f0446b4009e8cf6a4b95ce8ddf5cd3fe48973ecbf9841cbf4137d7d023b57159f9bc270dbce5fbe66d3475c37279cde6d17cb0d9e815e95c0526ef983b67cf3a05a6d1039f75f7f07ad16babbb20045f3ede2d34086ebf2ff3cde2f002df2fcbdf09f853d7e82ae7ccbce0f6fcff53f288de2bde856f0e88f99442b008ff34df15d7e7e1b9a21ff6487ca3f9bdba5950e15ba691b5c00c3a92be02c90f9ee9233b270dae7f0057e5768d3990c9fe30d3505bdba7d8becdaf4df784d6038ad27299df0c26d7b87b7a2fcc89e89c96886085e6b2f69d3425d1bfcc30857ae1f01c6e79038f46fc10f668cc6e19cf3381f5a6b83e8c9ad6f509e511)
(pk 9 29 0x2ddd5dc9709b396593e5860d34fce4c22b5decd4ae92c1ed4e978b7746e94df3cc84fef0cbbc03eb5557e586332e12fe0c192e1249f7e7135396883dddc973efba25c4d2535baf86009ad97c839f73749955653e18023a3b1ea0a0d257768bc3d83656672afe726e5f7b2fb1e442d7ba1d7da0a689a31e43a5f33688cee99d3467265101ccefce66fba0afd1f01fcbef17dec94f358c9f72c5a1b0a8fb9116bfc67932e6e7d86cea04ef5916b018ae7a3bd4f1bdf0d151e1b5820a15d644ce5fc3bcd4efce1088b257d706cc8b6f4911d823d7ffe4a74bc115933a09cb5c4fe84c27ff5112275e46713fad7bf418f24c766882921b8994f545da323d7e72d3bcfb08b5fee1319757cdd34a79fcdbab0a0c64ae131b3eefb22a75249bbf87a889fd3515191b8d6a4439d6ff4bd6e3a927f1f77dbf519efff3822827c36ea0caeb0a49de8aafcd632cb814ac6741e5e3))
(br 106
(br 166
(pk 8 27 0xb22d3df5ad29dbccbf6caed0c9d1dba64f72c968c97774d55a145f054426e9db607d95eb231d38cada6d67ed9801f234492bb57d13e3d334399214ad3daee47bb168ea58a28e17ff39488e5aa591cb2de9aabaa2e8fc5b5f1ea5e3ecadcd43db09bb6b0cd51f63d297e7289554191f4c159f667f615b653da6aeef2ab2616a5e5da7b874c2f23ecc9f0c325f3ca38660819acb004324c56ab28907)
(pk 9 36 0x2fb5fe89aee7d878a6bbb09b58cffd3ef07796f7bb4bd7e779d1bdae9ec92e56fba44bea6efe89aafdbdac29135a9d6ee1ec7c33d7f98ecddad323ed1c1d3bef132bd2e86f0a789f7fb0cabc5dbc457c653aa28ce4e30dcdebbb4c3a8f6c07545e522fd8ba4e5bce57969b26b7849723a148ffc478301cbafdbeb77972db8c2a2371d58de4dcdf2253cf86117fb286e6b7dce484a7fe8fb6c8b37e8271d44ff32f2bb8b30a71d591da6833c9b209395b4135a610796135788387a4b07055e11d376f3e37e6eca27de32ddff9bb913d9b0a5e6ed1dbafd807975659663fadc676a71c7ecb94f8c83802bb8756a44d61b90fba6edc8b564072cb75fb0a80ff75596e429d417ddbbc61678d745d960dc0ab7a0db1bda672477dc4d1cd0027d84707bb9f6a2662dca7d8240d3825ecbf6178cc98b504c8a24f6325613926793c2383b74769628bf6ab8548d5))
(br 101
(pk 7 28 0x226d4b1b1d8648cb559130391d95bc43ae2c81dfc6f7221dd907ee4bd74854b2e95f5f186d708a9c7f809761fcd214bce5646f826917c0e4b4711fdc962d42f23a64461b006f694f08909a5050a32dec47bb0c8612bdecb9a975569bbee5d9c6b2722f90930f80f864ac99bd56659a0296485227f054ec9cbeecc264bc6cb5de23e23959fce728fb6f7dd22960ad5)
(pk 9 33 0xcf2c8bf4d559f6fbcb5e9c8c83802778a26b1697635d041fcf6f391f7e6186cc673dcd109472ef5f23e6407197d8b3fb19eac55a1657de31683a56aea32dc7e1f77a3ebb4fd6851c93e3c73c1f1ee6b8f6547384bd23ddcd19a1d23ffaacd1461f67f3d83ed6fd9b8fa76ad33a7b55aaaee9a8535fec321da6568ed0bc6fe210dc2238c65fd3d9b296ab428beca070f824ef10c14556d5402361a28726e228aa045113cce185c665356c7f852c2d60483bf39377d9bb772b851d5621467ee7b1b2bd75958f5b39eb5a829a7c35594f5b4b17d0afdb8fc825c44f9abe9ed0761fa5d8a28a906a9fccb0bc34bdf9c07a7c7d848ce8e19bacfad9558577719e142b66778ff3fd02b5fa08b342a2a6f9957d770ac02fcea764fa6a9f4f6abfd8b0df51f3b593e52a704f18d9f7c964af17c99f6440eeb84c148ae8af4da811984bf850e3b2642c4f89b93ff51134549585f9a1593c3fa7329ed93fbb))))
(br 101
(pk 5 18 0x66c16d7597dcce536ed95569a07378659919ca3c8f331d6955)
(br 111
(pk 7 22 0x19c17876fc77b7acaf769791e366f864a71f479d42b7bafccdf75511f2b2b94cdfcf11f66169123db215bb722796f8c7e3767de3c2c9c5314c9b8d015267ad86dbc37c799beeb25e8e838a8db1f81d04d6dda3c4c6474161f)
(br 105
(pk 6 27 0x6a762a83005eb3955332ebee1b23bc20934968981adf802b76e7dd355b123f3bd35946f0b25)
(br 106
(pk 9 32 0x1c6690b6abf76e5db5dbda2dd8444f0bc6edc30147a4baa2dd86acf9768a9741dbc22f08ed95027200a14b7594d4787485b754ca4f7e5dc94b2e34d47bf6f21b1391932db69bb5b66238af81dae9ecaa35978be69fa01db69f4b09fec85e7b3bb0fca24be14d657c2f359a78c3e2fdbcd12ed052c8c3ef081f0295e008eccbcfb429aedd8ea028134afc9cbfca5fd525ee43b34fabfb67d27904da093ed533e1f4d0d89e008364ce5941c089b65e816ba152c4ebf591ae0edd91a6a057eccc80da5ed3cd9428ca3ddb89844110925593497613bf32e35552df91a5990b9415935dc356f7004d609dd8012ff77a22ff8dbb8106eacbf12e1366cf91edcbb2a8274481dee6937794dad725e2b3ecb236723eed9bafce352de584c020e5b8acaacf3367efc0155a983302b3f0a4a6b17c3541b75e5e13ecba96b6ab2c8b2b7c62fbd)
(pk 9 35 0x1b43d65c74f3c6b70ca314c032511e57bb6b9be3d728325fdb2b479a5ae6f938ed5d84ed68506ea83571bcb2a148e6b2347c19c6e4ba4b6ed9c543585e9aac7c347d7745502aa26365d6252ca6dd9185ff4da1f627d544e367a87d01391dadccd1e11c7adefdd156791836327ede7d62706d765788d4fe9c64cd707d740faf7765eb7754191b0bdbb6619ef41b265da3edee3f1385adc719c87c7a6b2eaaa3d9ecdade04ac07a1f1b3f4b6ed6e660282c9e06ef447db0b2989dc68f8ec4fca202dab7233947aa804b6bdab11f6885b48ccfa8f33bdbf37c4433ddcd0361f4d553342a5aad1e7a8ea02337aef44d7e5a6f9bd6407c7b8447ea2ba5bdd6e02976bf112395875bc1abec6f690481f279bff4bd778ccfb25d97791e9ace776ab02c7e4c0891d9e52d4d07))))))))))))
(br 156
(br 118
(br 135
(pk 9 32 0x20ed98ccde239fb8ce04ef45961efe1464a5122db08942a08e1de2b09de0a9982f2ed214a3a70e9f90e08854d92892bd617f919f602bc39453855f7288457de5ac5189ce4513b18cc99e5a6c91a64cd4f015afaffef066cb7eaf978fcc787745e73f520353a7b412c37de73cb4bcac25fb8c7959c8d02b7725a5851ba8d052df79acea8d1f82a271b2fcce1b06dce786512b3502fafa6e917d8fb5fa9e978c8a2750ef749355845a32754b1fa6e17ee9ba561f86d7eaa9797683fbc2b4bf4fa5a0b5fc56cda69d522d36bd8afa8ea331bfc1aec518e66ed73692bea04faeadf0d2e43e102fe8a846bed74dd97c4a5e0f7e88c5677dc8e8da95b62731fdcc4a6f1413ff9cbee7521ada5e8b9425fd46d31d52679f8a55f26e56646b12ec4fb25d068cb16305a04da4aff25ba802d33be236f8fc6515945e089fc741f2cb3d151fa9d970a8a46335b2beeb51513be9d46f8cbf7dce3ca2b0ef2e15a45185664ce538d999b2f09de4ca77852d97650fdf59f7e197da341507)
(br 136
(pk 8 23 0x784e3cb8ecb4513bc9677c7ca7b09d4dddd86ec26738e6e58c048cbb6ed54cc64efaf9ba8f92f2eaab0b7657f44dfe8990fc6dd90ebb4082ffc77c68568fcbc0d65c564297aab2999dea4b1191ee8f130cea73f656ef199a27c6719f096a2948be8547d61bf3e93d8a2406984cefc53f76aa8d429fa86c5f8ce7ccc363b5d9b253f784610c3df9adf7a34ce597e762b144a52f6ea3e53cd942abc3d436b13bc6416ca2f3a3e57dfaa7b33c38f4fa563ea6f3cebb550ad5e15c694c1865bb07)
(br 139
(pk 9 29 0x58c131d15e2dc22898c4cef1dcb6f1fa3dcef847ee7f33494bc960c767891ebf7bf133eeb54eb67dd7ece23d2c4cd6b7373f53bc75df526e77cc61501d0f2f419f74f6979a475abfc6a4df135f4c7fba93ef147b5b23cbffa6fa49df9e2896eb59f8f989334567d6dc8fb2c155b6c8163ba9c34c397ea6c514df49784c8479f2ff719419c6e51f7842f6ec225625be8d3c762418138e3e289be65cac8fd7cb6d93ee7d2f1be4d0a53c69d4cd249c6fa3e2b4bcbfb0a1ce56cbf15f19d90e33beea51415408451514992fda4053bd242f2feda4140e3b78457943ac978c95b76e30ef282a0732cdc15aed2c15438451fb710e65f4563b5b89d022f0c73bda7b4d896ead99d2f16a695e85cfa3415ca4a28a04ca2f38cec313210566c0ecfbf151ca070bc56926cb3e32fae43acc70cefe1c0e625c82a8157dc66c9fd24d26b2fd94ca9ff)
(br 174
(pk 3 5 0xe9d498e7fc1f2d)
(br 158
(pk 5 14 0x2fefc9d37014510ca6e26cce196856762efc2820fa285ea7)
(pk 9 32 0x1fc6658cffc4554afca7a1507620a7c3ad90eaf9692320f8f517a5e5d8ecfb95e512efe288dbf273fc6cb43ef2b326758a2949d49498b111a8d9711db9f9d33dfd51489c61fcee256eb4761f992c5de2d7b5ea6732ec75444ce390aa8c9f85e6b4d404163b3bcf55bfdccd899dc71c763226d38a2571db15e0a98937bfdedd943a94957182a4bbc2b15b10525ddcfe416519479d63b12efbbd42be4577257de68e3bf254682a8f5b95f5b5380a2f7844b975de6e719325a16d1f73a56256c9987e65d68d8f523ff73137e1195e26af92dfe1d1f29efcfc830bd7e770fd1f8a1f8968dfcbf3b8af8bc60faa1b66ffd21c1b3c32b5394fb845dbf3365f78cee39667d7c5aa7478f70a9f70b25c386566458a343df82b32cc7dc56a76d3fdb85b677e4692456dcdfc48e3abe3f3bcb4ff95488f88adf8b51bf57ad550ab628a414d957b2e2b33191da1ce3670afebc32f23e3eb9c33c77e7dd2b2ebb8ad2f2fcecb794d90c46c4c5796cd29e34d64e15e0aeb90e644e77a5e85118ca456104d6c76478d771fc2a48b302a05655299c1d339f7e4b2b21cd72b1b05627d75dd2d9e8d3bff63))))))
(br 106
(br 158
(br 141
(pk 7 27 0x1ae26cfa0c26f8613f64627680f7f1d3e207bc4edd320fb589359c9d40f468f34c46f2853b59f1edf5789adedff1bc610ef79c0f8097eca68959380f3362231a64e6bc997eb7426d09e6ed10cefc84affd06281e3240562bb0f86907ffce740430a3c8d4ed7589bc0e820f5a0ac27f2bb03a9c2f411b86f6697bd91bc6ef69ad1e4bc3e31625144f97)
(br 133
(pk 8 27 0x199af5d92b3094cd92fc0a0e2ecac3bec8fb7ee18bb3797fe270d6eb094c5664bd8f718a220b335fe83e8f5ea54519785fbf5853b1bd66a7dd360be47eaf24e15bd92741295dd6108a6e8f23428be338d35aa8e80a5da6a48ff5f976f380e327df20fa2a3c4e28e8853ce77defd5f9d4f8bebba6e695525c645e191f80ae3158a2b74bc2f8732e3863a0f3480a52bb9777e1b3c9d8a4778cf264bf9ba9f3c97c2f438a33d87eb7e19a09d070c9e4d71d074b9e5180f7717cbf2f41e6ff40734c3f29f482743e5f8cf2b8cb4de011bdc9ac4b99cd21c9c03a5de355151f5f)
(pk 9 31 0x71aedf5eb0bca68d2d57cafcc2426bf2cba1c857907214e86562d7d78ee0f9ac74fb615386634a8879d77071faa9c32d15dc1f61865fe3f7f9e98bb5440a00829d7b5d770743db9f60c419fb4cd9f6407853c803d7c017d1d6894bcfd0a038ebe1cc2a7014d6d1cb9970f4cbbe1844d7ff98b1d78459ed187418390f3ce333b80f7700a2f32e010cb64cbfb20dffc33b0c7619979afa7a7c6ba9e2e965cd9584876bd974bc1c015bb9c26faff3b3c6469ac26fa65cfd661429e5994e9980c6b7a9ce413da4ce4d673969afe26bd8839153eb3769a614f6f073a378decffcfa3f6781cde80bfc76fe2314dbe5bf1ebaf96e30d9b5d0138cd6b7193a71bcdf81fa8b2cd07a9f9763a8d42b4566b9720cbb53ce70143fa7197f26b53fb0cd91b0f29e3c2f4deca2ef5d37bf36409f32870043703fc61b25f970445e1e2414bb35b61a1c6614e9f9f45bce5611df87f3f650d5485f45f7f9a9f00f06bba6ea7de45f3f5482cc26c86c3b4e3a355589bf482a9f3b3cc385e21b9c5106fbf0f0da1d762fd0d972ecbf5a2bdc0fd710e142f86dcf2f29c858703a4145617a9f5bac2af992149850c36fa5865d9d064a7b0a154f87a28c475a65313f1997214eb8cb63e7b)))
(br 154
(pk 8 26 0x771a45e5daf45a9ce73a469de4a6b79e31441978d6f3b7e459a71b51655e8a7b30f208eff88c7e8b3694af495fed9166142d1db2b3cb3c64ae47314539d4d00428c5bfd9514ccb6d8dee335af50a5917d15f71f7e3b6362539d6cb2bba5b4ce38d1b91b551e4586bfc8d954512ec3617b8e343c654087b8d2215f1b9716944afa547998969c808dd9e050f5a358a9c3c2f45b491aa7525dd1e77b78bd61d466b5526b326157874c4c154905e69ca62bf8c5f25dbb7e65c65ddb7e53c5135b8d1e177d3bf29edd25c5f359d29458746c966e25c1b81436545972978a34fccc5f798538de50a1b33558a0d8ce35512545359a5e4b4207d64b95f5f6bc7f8a66d8652dd47fec671a14b2ea07)
(br 166
(br 143
(pk 8 26 0x1f56ded2ec4d1a0de2d329e2f3b5ee6bcf554cba94692fe34d097c0a4adcfed16bfca2dfe7fe29a891f5a3efe44de23a76a68a277aa266bbaa96d84ff387538e32dbe86e5242e7a2e5ec9f6f3a58bb9ebcf625bcf9745b8ebe4f3c1f911be516ff1db09fc38d1b1efcbc24c193fafaff97194f78a1c23a43e7b79d2a8553cdccb9a4fe26870adc7b9faa3e96de741abfb0ca765e7b1768faaa152d0e1439eadee9ec4dc67f6bd065121ffcc1898b58ebc019eb58b6a051f1eeb729e57d17e1f26bd168729e974e1db02d77ea7f21ffcc3c2afb9d07e4a29eccbf18a6a89ad3f1068d42bfde189f4dd9e8a05374b12efca5bfc4c756da2aa852b)
(pk 9 27 0x18effdd18b3e41fb4ed53a112e0e9aaa79667f9d4e9fee72ca08013adb07a4d16f48f63f5380a832c81cf27bfd116ef29570833541b4cb276bf8673a34c9a6fa63ad91a6d442146585f564ed1f8984cc81d69f4d79a37ac9e1ff5e9f5486e5100741aa8f430b4ca52c5f5a66f22d28fd004ea9a8d45b5077dda2ec1c3ff3f407831674c5b545d938bbbd333a98e00a2bfd1a539e0b2d66f7dd050a278b4dca5fe1b89be9f535ffe4af89d3d977148b3dc3f21d673f8c5d9de8768bf39a51aff26e4c5e765d4e5878cac186b48f603b2e4bebc1e7269a6b17cd7cb083af078309a9d545f42b448e9ad2f4c97ef38a245a303a0ed117d2a523d23fa8545aa9af7441b9e7b1da07de3ba6c95f2ed94d6b1462667a92611365de5b0c05079ce753ebd0a4be7b3f118e71d17da6421bbef5514430ad42a2c7a9a6b5922d0acf4192fe8ef186b3f005957a8b4d130ee788ffd4fb8e340eb5a8240b371fd0c27d3369949ee9ba69ad1a7de4cc9e57703961dd4199aaa15a22671fe7192b0f))
(br 174
(pk 9 30 0xfb9164199f13be768df6e19c5aeedd19417f909dab7f220da8cbfc32cff17e70cf9cf954fbe7ac99f4599f82f2ea3becfbef16b617e753e545cebf014377de974b0a5a56fe568bb3fdea52d753867e2722c2f58202aa904377deaab432179d1afa7964b41ffcf17d7ca9c775dda21bbfcd547537419592f792941de73f3bcbfc6482e1ec5adec77293dc3cfce4dc1ea73218f6e676e970f85f9cd9584b80d0e115ee19978c1598cd8f9b28918f1478bda1e77cefcb943d958bf0f67c64a4effd0034e31f20f087cc3e50e8d29cefd7b2eaa312ca6e3a86de70c7b70ea2da6fce29df0e3580ca25e5f5d4d78c93763d3e7de5953f2231c8b1d35980ca78c81fb77de1efa43655a6bcef35eb7cbaa964750e9bbfccea12faf4dd05a631457dd97a7d4e4c2f2862b3655e05f7e5128fa1d3d8d9af91f97b2e3169a44afbb833f781e662fd8eea5918c6944a612161c8d432d0f394fa993)
(br 182
(pk 8 22 0x64fa286e762707c8b6c8d9632d73e455e67d38e78f4c232578f78b5bb2ad513e82bd07da62bc9d309ad1e6341beeb41de76b4e70bd3d89bee329bd84ff45b28c94eb2ea122820fe4fa0c6263454789c4fd937b39d376bc7eb0bee6bdb3972f40f5d9177ed37dcfb9381f616f3a595c39708b7f33be7783eca9697fb22753ade7b0e87667d693af40f59b5117974b138a2b08017eb309971b83732083b0bbe2c37298bc6c8ee3c3a6cac28f432b)
(br 246
(pk 4 11 0xf29e785786ca2edfa82f2b53eb09b2752d19)
(br 94
(pk 8 24 0x32e291e1a5e5cd2d3739b27ebaf0b0a5401cb9c8475f9e1672e1125768fbe50cea47b778bf7ea7521c284e643bd2f46dc2566bd162b364bce2d0055e926b197dd5124be1878ed07fd2515e751e271bddf0d8cbd5b358c94b75f432ed23da697a0f2b14d68cbd40522c023b50d18f86004e9cad90d9b18a3d7a27850fa81fae525fb74fc86c15a48b13252d592fc8f4c46eabb06e4d0f29178b57e078f86e742b709ad37192b03cc6f0d4f8c6513a93715eb0a6edee5866f96e18b1de85365667b)
(pk 8 34 0x57803eb85169657cf7ec9fa9de56b71faf5e767b5e17997bf3b2c9f176f0c642fd965e96b7f23b41a5c079fa9fd163167d94f0c971929b5efe6c9f0bcc7fe632e0f31ada3c75221b95e9708d5ee4b9e18c9d964fb5efe653f0f6796b8eca2482d9a9971d47b3e2bdc011fada8f665f82bfccfe8b16aaf77adc7877e2becd4f22f64fcf3877afca7e593e942b17e7ba4b3cfe26e18ad6e4a275af9187b479c1a507164a27e4bf0f2ce0a634aacd5bce69a79cbb365075f53e1592e0f2c81f2d066b3655e77a7bcb85665966e6bcd7613a82bcac0f5aaed978564f875374bbf39d54f92abedc278632b081419e599e7482cdc01698019a69fe759a8f5de712e051ef976532eef3f50bc28cf67515bfc770e65c786fd4ea6f6837e753eb0a1c05432d))))))))
(br 154
(br 174
(pk 0 0 0x0)
(br 94
(pk 8 25 0x45a2ad36b9fd62009d390f5dd6e69f90588bcb82c3e71a50e52b322ef46f1b851aa8f0748d6e7e7f3abdefcbf9ec00ad3bc82693c3af29b126d67ca8467f240f7199858e30f39ced36ac53d8bc3f52c632f24fe8b624624587ded3947af5556422f7bade6b4d7e4a76aa99a3c8c44114929458115a1ea88b64482d90bbcfb70eb428be966b784d94d47b128d29d27cbf0443cbb6bcec5eebd98779f38cb5051ad1f229bee006f529e12966cbd1472e2f23dc6110ed68bf3d8697e668b3b436465ba575)
(pk 9 32 0x75ed7194f08ac59f65cb2fbaac69f74b07ec60f8341797089ac0fb8cd941ac5ed5903f7a3ecaf12635f76ca9faa0feaacd41f2c8ebef6ed13c2e70f26b69c863d7b30edb128bdf6477ceb01a28c5f763419f73b8d2992e41f211a74a58cba4f10eb1b9c2567343bed3ff3e1370f8de3062ccf4d61fc3d68ff345bc8bf78d5907e07e57dd8d9f26fe4d648ac8bf0a1970f2bde257caf66c23f7188df512be69a5b7418179f8daa2542b919f0b6cf2e348aa2bb99712dfc7f523f651885e26b019d1fffcbbdb8ee956308aa271c58d335e9c9659f5b462ca2dd6fc252310695e5558d772dcbee99f11a18f847cdbd22829a4a2fb329ac48dfb8d665d49bd224b3732e73a9f4bdf8b7d3ca3fdecaa31a4b9e1ac2fbd22533b31bda254774d7fdfbd97def6ad2344bc2a613c32992a0d9fe31b5f62a31ad90774d155125ced419b26b1d9f68e3c07ec67782c3d5422b135a2b12bd2cadebc3fe317df71b)))
(br 178
(pk 9 30 0x69b3253bef65773d6d317cef929ea3477e096aed0576a2f99338667a4c18569e430939e4e602218ccf7da2dca037fcb4432741588fe69e5e19b865ac13f96ea0ad4ce5a89fdf109cb4d6262fa6e075dded19410c267589bd6a739f03535babd4537b2a9f33a6e263d35949e5cf184e5a53cd6071ea6e267fb95dded58a099d8e7b2327d664a29cf9bab5e133944af432d66da7199edfaa71d89d95bce80b9ab4486e6fd51af7e9ba083e1bbc25f9498e5a821b83e7d9910d6ace3c7d69bfdc652913f515a354f7ecfac4d632dd34ed594f5b4cd1ff2c3ec961dd3eda96aa7326fb32fe097f1e0fa306486fa0f75fc9c9f5df378deccf096acdea5bd38cd48cc4ec72dccc86311319ccf3e82b58f29eadf8336f5dd4eb1bf396e9ac64a4014d41654783eff31d18ee1cd9)
(br 158
(br 90
(br 139
(br 194
(pk 7 22 0xd767c99d6e309f88de20a8ba641c48c9e2d3fa3e87bef451863b99c666e13bd67865ac7a6552b5269acb48bec9a6d2cae4277ace4b56a3ff4e68d714f598c043084bffa11895a25d09ad15375aa69c89c696badc1e7eef934654e6f1e9acb4ff72b13386fd70f453b44bc13fdd56ac708220ba21840f3ad6a273c37a587e934d3ae4b90935cb3)
(br 82
(pk 5 17 0x4f3c2b8cb5774699c64f66d5f9c8646ebcfae3c48752e2f8e69ce320cac9c9e7d1)
(br 170
(pk 6 19 0x32e6f3aa3d61418c482972d1e81ed65b8c549eb35a08c51502cba69df264ae9864261e8ad225dfa89747a696e74a69c320ffa417229698ce5)
(pk 9 29 0x7a427282aa2f9e190334d6b57d3381c0f527db72d4501d6a8a675b8eb5ebe969ac3354d26b93ee85265ae639acb4d28f19af6dc61588ff66268f3aa0562d30c240fd339f6dc673e5b87587c048a0f5ba04d69aff22a4e386277f2d4a90ce8b741b748be3ddd338750afaa09ad545a3bf4e44cfcb725eccd69a7fee90f7e8ca54a7c1d57c21fdbd7a81359e2ea6381f6221a90cb4d381e9ab53909d6acd057a8f1319ca3a9c86f3a1e07c1377e89c6b328f139b89a5bad8334fe9618e9ad044c5f19161ee916af69c3f86188a2a8b064a2fa0898ce5374a9fc220d4f854dd2e0e9932a1c623ba2a934961638641ef58c5774186b52dd7ad891ea0d952e8521838b719654563af562fa7cfc219d4f7d67ac4cb1e6f4a85e978a27eab744f86e9083cfedc40664116f0bd97c207a5f61d725c29b9cd4fd5370f418c9df20e9f0cd8593e3e7e17e725de19370e886fcfae829a721e21ca41d855463992b0ed32979f35dd1add270cfd44bf27fc217e0c53cacff6bc5f6e9dd0be9ab0a08a50192a0d2ecfef))))
(br 141
(pk 7 20 0x1ba4f348ca48d19427f93538843c33ddd13449a4e13a18303d0a769d515064a6b13cdccf33d0c119da8ff423d3b5154e823f879f84dfe3d29722932999c9aced13fff6897396bd886f0f65099d6b54dde2ce10ffc79944098bfad)
(br 145
(pk 9 27 0x8f5d0f899c7a7690c84e9f47569a6d69a03b4f619c82c69b5c7a81fa4c72d7234ee537402454a891937d11beff9619db7a5e85e76a456ef1394d3d4731583162ca85f40e00906768be674dce6f54e274f88443ae5a729a3a00adddf1f9fca34d64308cd50a17929da2109fde6a35bebbef11d53f046ba11bc5baeb13a26ca72a78efbfcd63ac159dfd71acefa1bd1bc37cdc3090eb9ace8de2f0ec0ac59534ed39fbcb141b74017d0594f7df2a78865ae4a2fb4fe909ad6e0b5e84fc9c875e541a6a554995dc06dd7bd90d227685e2652cf539ea12f3d67cefa69d64df2937cd8e1ed354eb0b90475d6e4dc7bba67a1b79941680c05e5b53e902de431dbff7a3fcfbdbe2ab53a3c8eb6f9526bc44dfd99626f35c4ce7bd2d4d3b9fe13faf12d075ffb791bdab5391e5da95089fa9f39c6f29afb2a0c014de3)
(pk 8 26 0x71ade6b4ec56a18446b89f353b935d4ef85a86de6b1da8c3d7f2d59c27ff2d40241bca12d54879f6562f08c3339bc8d0f2904b7358eb65ce3462765689f2a7bd1df2935a6a5cfa5264210f7eb2fe497198a3e932546a09089bffa67d184cbe125d066f3f87a337aa76601ccfed50fa86764666cae42b2190b8e3c4326f14665621ee8ea4e33aa4a6711caa9c0e338a4cb5ccc4c4e5a464aff454afd19bf909d))))
(pk 8 24 0x34576273fb61869ae135c8c784fc3e927f588661c013746e1e493fb12cce46f93f935cfec48fce549621b80f6f9199a05b0febda335272c489c37af3d92ecd7ee9e186ca50a4686193a0683700c80c7c3fa3e1a68df2e0b2175dba449850084dac8553c4061f0f03e0d3786e316259f69db9f4c874d65bba25d974606c78649f8cfac48164e8503dc9d80f9afc61bb443d1e6eb2eb73329194f7f52f3b2f0b68cb89787bd5b0cf5a09f81eb41bfb45de24da73e44e7b4ed8e2904062509fe385386d11afcbb587be8caa843178038729e510ac1a6bbd))
(pk 9 29 0x79bd16da827b69af58c919acb23153f181d55fe67a6967d8be83414c205f1904c8b5ce18486592c4e35d92c441132585b207f4cb27847672e3286ed35e62192194469da874869517f9a9df55374ac8ec513652c62ce797f1639f4e0ca1b317696cbc53cff8b08ef7ebba73a1c233b65f7a0c0ed13fa592f5d95fd3cad41fbb8f284ceaf8ca0a9d54cc4f1a3be673326130acc9fef86fbb2ef5ac59ea7638f2dec19eee769de4b8bbebbd6abf79983b2eb0a34fb0bdc5b308a20399364570ddc64ef2b26834b0eb9c215e9d66987d77dd1b277c135a97cd4775b3bf8c422357da37a110581ccd639e0fd54b20b08e5c3baed865a2d0f8512b2d59a547735dde7f29de4b22b03de85108e88117ea08d70a565e4b79e303f8ae78ee7f2c3e5c628d7fe8787a8ad7004cd1a26676788f4d7731de24bb6832dcd1d2ee5d6d36bb44a5ad7c878bb3c8fcc7699975dbc3eb2c4cb9f84f997028e87f2c5b9b4eb4b0d53d628b8d77134b33aa9596107a0dc68721ebeb63f453216126c499a1ced3c39ed1326ef96c34bff63))))))
(br 102
(br 134
(br 135
(pk 8 26 0x65f745491d91db24bf88d6e559e7503c2cb675567dcac8ba615a5245f765da6728a4e07c182f83c250b9f2548e0e26418ac2b0387d52289f28af4b38c3d2a270256975a5653a88d71992b038af2605d58563b68a9d2a57a3422597d4f976fd82d06aa675d6ab0392d5e1f96d5c7790696537d95e292cacc8772a07a80a565c547f46bce2d15b7515c5707e359766c8e05205fc69e1f632a28c73f4a437be241e8a9fc0b244b752724e7863830cd70a34d86a671c810f88e0e263ffd0b0f12f8585f5d72d2849139996561f9ca9db3)
(br 145
(pk 8 26 0x2c854acc8c7562fa25424d63339ea715b9dafe4afbb4df48611589372d5199dcb441a120fe959060fa6ca8670bbb0b5d3962bb61eb2caf5aa544c7595bb7de31343e71caac594fe4add9f8b13f3f9291dbb17d0a5d084ca148e5126032508b76cae3689fcbaafadc3e23d52dd996d54af3933b50cebab95f6790e67d8b27c775b1d6ed359b3303f94b1aad8677b5c0fc90590ccfaf077fafcc555704a6a09fcc860b5b32338c90c7ce22b07)
(br 105
(pk 8 27 0x3345497d096a9e201cb2aa992d18775c66ba4567358fc6f84bf9de30cd600a34772bb5c748c2b84b27db845377a36283f57dd8b76734fbcf6c7958bb921f9315dd4c9145365668e0fff515bbf13be8d23adcdf7b47a929aca67249d3a9ac1c9275b501c65687ae3df556cb96ecdb69c47e4725498b6cfb8240265b8664973e8cb5e5db31c3950cb5e197f45778775b8722e50c9f8cd5d8c2b8ee648af52e9bdb2976954d251de3)
(br 103
(pk 4 12 0x195531998ec38ececb8cef2b8fdbb)
(br 170
(pk 7 19 0x22ab9c5ed49136ecfcb501299ae8ada778ae833b0db14024187c6d399a7d6309c2745575589527fb8761f22a315ee22bb18affa28921451ce65f4a746fb8dad3af805711c67b55cbb62b25)
(pk 9 34 0x259ea8aab2517da63f3ecb56219b72b9b25b999d75e090cbd60fa090bf6ab2dfb8659c2bd4cccb5563a0f9b2427629b7b35e089b5eb6ed996ac515e1015a657a1f5e70cef4f6a733cec6d5db618da8f9be7ad7c3b5334e02738cf6d0b01f83288ae6ddd92cef2bb30ef8a1264cb976419da295aafe90667b346ae832ae9a6f67e6fd99ccd944660112e698d14c303e630b23e02ab0c9d91e663f531592c2993e8325b34d005f7212daa4889722831b56995ddfb1f6196d37b367765d16316a92cad579f05a11fa4c3067d727533ebc57dd8a7fed7ca67f405546baaebc56b6642dceed7b6bc4dec7a723a4ea92434d04a29741f738fbfd420e35f2c7e5bad15c247660a56fd92aac0e9712cfb13585bb323bc6b9631f96953bf3cb50e288eceb6d351869a682ed90e0f2c97551404db0241c3f873a99cb6b5c312c84166c81cdecc76ccc4bb108b3e1dd98ceafd16c1a16548714d9a5254838a7603befde332dcfeb11f81c94eb2a7404c50163f5b7d0f89cec937dafbd154f2c227503873cb04a99971))))))
(br 118
(br 135
(pk 9 27 0x3bc361343452bc44f992151c47438380e561d87c66e195f0646eead88a9af4e13c28da6e0dbec5653fcd4a594afe31f7b6aa42af9f62f81c1bdd193b2ce409be3ea72f69b56de270c3f4360a0da0dde8a6eca8cd5ff4263d5d56ce717496b8cf0c8a766731b3efcb672421b41906b22cb59b232662b3bd19c694c9f6685c48e6765cf0c2f8f557abefb2fdce1ad1d6c878de22b462df181c568aaeb21dd1ea163f551d7289ce3320498847cf07cda076505c51773efbad385ba6757c654e9e74a81c5f1b03e7508f8c22364335f14e38af438f5390f9e1c494f953b255e27df8c67abc6ff89d9b27f0dc61b6e936506afa311b9d759f7990eb2acc71bb2aa1b337de0741aeebac87ba2455e7e7e6af08fe68edd5d6aa077dfd0bf5622a38fd5fcda3d0592e875390eaf1b59aa8cb292ab45b6cfb8d8ac8a7ec6238ad2cb)
(br 141
(pk 7 28 0xb4b0969debaccc569baff7413dfabce7c49d7de3de3d1f0ebec95823b0488d5e39c4de3fef6c8a5b633f14e5f53ccff8937ab2eef523e34b65d31ad2da3ea8c4ddd6d1acc632b2fc9c779fa8ac12945a46e4afa79c6e59f733070bfbb)
(br 158
(pk 5 14 0xb752867227049b2786467d9286c7632e37d)
(br 174
(pk 5 16 0x1a5a4b81b9464569b824f50649b35b1f9cb748a0499cb3afd33d1ee3e291b)
(br 192
(pk 6 19 0xb6b13dc3519c4e43a712cfdc873b16e7c954975149c5373ae50dcb03599051f32260da525a1a5e0cb3d8d1f133aafdb48385)
(pk 9 29 0x21d97457e8ed94fb5b9ec9ed6da258c4355d78865611dbbef6536b3e4babc31ebcea3aab2566092da3d836c68f33148490eb2755debe23e3965d8fb26a6b1d25d6d1f35e779e3f794f3c6fd249a9acfb6c297dd79f98ad7e9e7630473dc8a3ce7405afa7967d31fed611f6478d90e4ebf4565e30a45653e87b144ef4184876b6ea644386d6c5135e7677a5495558cea2671c18643675048acaf2392fde1d7deccb20fc28b1961f9d65a6b67ded3a8a51a2a107c74ce64535497e29b9ea272c99815a18ee3f2bcc8863ef32af6be59c64e4b9bfd0caee5957cccce5d8a275bf55928b7c70bba2160c33c6e22d25978a5c6274dcf567d95612e86c8e662b2cc68bfb6bacb646bf33579b2fa5f9911f7653d9cb8c856e3b439f79ce4f3f1bf3aee5bb892ed7ad95f7e0edbbedd6525bca3e9eecc327f5eae1357b9d9468c35f91b4e71a1dc4c87eb7eaa66389933e1c7153d770f7764fbe121e7b32e57a97e66567996fcccbf3b16f84e24975af83eed99abde1438ef43d7cec9ce32d78ec24fb95cb17eaf71cbc477d2dc3a8cb68faf2dc9cbfd86f5909c95f3b65550cb342a3c4d2f430d))))))
(br 158
(br 170
(pk 5 11 0x1da3b8ad0b4df4621b8da6a3c15b693afc8f0d45)
(pk 9 29 0x3a0ae4c3cf56ebf6d33aa083e137980b1b3f8ef0e3ae2453c771ed10aed59925c8cc9cce47b588623efd047e266b2e92e74921e1a19932687c3b92751ae9afdb287b5a3c4e06c7e1b8ade75476477bac704b06aacc1a07caad466268625850ccec66ae277b5a74e1dbec93ba21a30fe0143e09f5889e68343faa52c700fb3410f1b01e7e6ebcc16bf0dc4ed610598791c8c7eba333ee2880afc86aad79b44fba4aa945f081e230d672f82f89a39acba19c2bf6b0a3cbadd23bf0edf311a925ee1aa9bd95d5f6c84de21b189bef6a0919ca0d54b4270e5d5a837e8aab707cd91ffd47bc4d65d654a98ea60fb9b4e5f2675650c26b235874cfaa49bf79b20d8dcfbd9a3ca6315713bc27cc162b21c84cdb84e749139c3dd148696115c3da6428f13bea6129834ed157e645b841fb49df96a16419792e7396a48e70f99f327de5afe6bb81f721eaa1096acd5ce874ce541bb5d2a7f453f99e21bf4330780f4ba118e42e72d21abbea54fcd776f60dc84cde64a99be9fc223b9b28a639e670c1e42920f8259464def74faa610867e83e4b9c8e94aaa2a681ec721ab834a6dd4a9e6fb07))
(br 166
(br 176
(pk 6 34 0x7ee6efe1b4cae275a9e1c1c3aeedd24b83353ec2f737b60f6f0a34d6b6fbcd93bd758dee3e5d6893e6a70bb666b5b798fe1c39fc3bade20cd4d677bef2bf0653d1a11fec7f746d2b04c9c37e3)
(br 186
(br 104
(pk 5 20 0x2d52e76b76d5f7015063d1a12e0932ef47c517891bea4148e7f368a617e75dcceab)
(br 140
(pk 7 21 0x1ac8f8788f83ad60f6d129e720d4f14fb3f1289469e198c8c07459acc716ed782cd68b75d5074543a0975ba6b69833541a79fc4078f91a38c64e13c41ed917c64391e3fd61faa7527bd1278eea1cded06465a3a6b47a2d6d0ae357e690e970fbe7b7798ebba0d0a46635547bc3d92e43a9e29e875626ee39e72199)
(br 113
(pk 7 26 0x279f8df7bee892399daf6e8e3a741654194f43aac0947b11d24e17dd2a8d23beaee8338cf74f9c6662cb6e36d3b4cd6ef11378b5578a348da22f9f3b510d4a3c660131c5afd071a68d3b75eb51c6dc8d36eb)
(br 185
(pk 7 22 0x1ff8d4faeb2146918eca7b71a3b28784e10f71d7cfa64a455fac68f1b49c43b653cd374be53f561c5541e0163805ac7ea5eeca1b95d543d6c1c2fa7b03d7f56e9df595b3386125c7df4fd5f185fc9f3da8d0655b74ae67193ffd26e3b2a632acd0b2cf4aadebd241e2c48284e77c3f183c0edd7d255c6fbe5c2fce7d4355338d6a45fb5)
(pk 9 29 0x45916c69547d3ce57e6e573c329e4765d4e47e26331d1e46d72c99dd9a7cfa67984badde8b291d95f87cf0ef3b4a69f4aa3e877883c863ab67f35392e9bee8638b07a0a9ca74613873edd2a8fbc51e9e78d33cef47bc52ae203d59ba7e7a2407888f745f197581d0eab1b63f1e71de4594ffd29fafa3cc7c607787b64f99e53e8e77ddc873d9c631c39a3f7993e98c8d1af3dcc667c7c9721cdc8f9e70399dba03d3ddc0794fbbdd9479c768738a39f7e8910cc8c68be329fab08e01ef8c4e07875390e7ea2745193b6c32bcf71ec3efe735e0e8b22dc48c77a690a9f8c8f4f849f9cfce9be788efa8f82cfa95454c747cf747ad4bbb1d3ec1ec8b9e700a2394fc6bef5390cfe79fba01453eeca9cd631cf6711f4494ff18ce7199c59388fe9f5d683cf9ec9e73b51a64710793da9009af6e9c6fbccabe7f3418488e4f777ab0266944512dd1579f0e5f)))))
(br 174
(br 104
(pk 5 14 0x47c8ffdb09d4c707e1cce4ba9c865dd1d20afceab)
(pk 9 28 0x3e1879d45b6bf52f18a14f17ad9c861f0c44fe2d428023177bcc5a640f2f8a24cc66efd31a64cf445bf3ff0d74d622c9cd2d4748c477078befb04dbe6bb5a12eb1917c848b7121d529f64f8b41eb5497799d54869e720f62f8efb0a69ae0234d9a5c69936396e26d73f82cef2907c77908ee8a3ffa95789af0cd479814a24fb344b8a38ce2ea2d6a69acfb1959106423d4d5b79aadf719506f336a5efb933eaafdecf17c409ad36eb25d5677a9f17cda3cccbee00aee42fe2d59163f4ba3f7ddf7bc4b200aee276a6b9fd981e774a9558e19bcc4e4868a0fe8fd2f2eaa9eaca317dc8534d63d3efb719c931de649b517e283f1f0fb6eb5175fd7da2a664331d2af10335339adf77def3873b27d279cce5d9fcdf7a69ac7a31bacfbe9f655b31c757733492107e3e851e25aef999082c1f49219b21b9925e97dd27b0a26c306af9f46b933207f89fccfbf9c19fa8a1b8032f2131c8e03d16e6b4f8c4d69711e17ef14f1f0cafb5c3797b990bdd047d33f7ad8c40131c8efb2eb20de2a7c5a1ed318a79c8ff7743ef8b5b5850b4f8bf567d106d72c82442ef23b70ac2dd29e3a63ebe9f25d6cafd5a5e3f9becdd9e74f77757))
(br 212
(pk 5 12 0x34e0d9cba71474f389c838f7ecb243db3ec56dd)
(br 180
(br 104
(pk 8 23 0x7e3b78562a70ff5c2738e29fcd7fa41b305b0521de63e74e60bb84273f945b63ce36a19fb1b69ea2714fb61b75e5c23edb2214320cdacc8336ac3f46df09de028f0c836d5d9269e7b1ae7ddb59e8a8020049c9ee9c4baecec661e369fd7083ea37b8f0598d5c266da30f6009762880a77c7c8f9f7451454e3d4f30febaa80242439388a4ebb80827570c054e029b744d3090ec3aa027602a2bcc6e7d719e60f089f7a18761f15c315f4f5139b5031f53a1cef97807f1fd3450a3d1a79999f61c861ba9)
(pk 8 27 0x1f56a63d3365f7ac27aa2a925243a0df72147cef89cd6b6f13f1a6311766ef12bfd13aa9ac3bb35bac8b7831a13ad4f9c787e7e68368933ef07d6e92526305a0a3727c8b08d598b0c23dd73898c632631bb47d48752a71acc45ac38587a055720f6dd2a73583eca779c51a2cc5a3eaa428f0442cffa6418def4cc677c770f1646eb41dab4fc4eb6215918d6e3c0243a3e77c372c47e0f45a4802521ba0a373d0c661ba9cdd2c85dfd8fa3e27de1ed3d8faef86e8d1329fbc0f0098fc20c5696d8e6805ebc59a76a43814d66d29cfa9ea8aa496acc013b4e3b67d7119ab86e5247cd750a233028831110bbc751e69a1adaa91f66a729e6934cec26bd5c5753a98721c8357c9f23fc200253364bccdd29e02c5))
(pk 9 24 0x31db18e2cb28f653311c3e0f4da8898a5c618ec68a179d486e56bb01f6380b87669ab67dbf65b2baeba75529cfbdd2acade61448fd5c634589a0c37e3269da2964561216176c3a2cfe19da3b58d4e1d435a8a62f747d8c22cb7b28915dac4331b5f1f31d346bc7d13e09768ed8331d1682f125d0aab37b87359f5449f4c483377da8528955becd321c1e2d6331cd6288245957dd7e74118e0c45c1d58cd448b2fb9bd44b60b7e75847443cdcdf789bd9fc775443099cf1dd3f53318fd1680515e153c47ed9663cdd3f868b6e93599ca24c74d2e819aeead2ad8c02848aff9c38e795df68fa380f98e1d610dcd6ab31c479a2cb7b11e2c9a8f9df335b785af2311d157f0c1f233fa90c7f583dd11e9f1bb13ffb21e7b31c876f631d588eaf51227e9d14ecbe7de29f799089c8cd65afa7ce0c04e9bae3afb99e2cbe71005a61bacad8beb642aa8f3976b73eced870dcd6f133005f785f639de79eea348be30f32ee1ca516bad54d96ebeac36a2b75))))))
(br 190
(pk 7 20 0x967da6157a141e1d944fbba9040f96d913dcb58a083e75405566d924563249374b9b9ada6b557a311e7ca685131d1f8979f424b2451fde2c45460f7b52f592db05ca07bee771ef6f64b646af0efaaf71ef0e5b832d9406cb7de3ebe0ec2a5)
(br 170
(br 60
(br 165
(pk 8 28 0x99baba49ded36bd83d9fa9b22bd37f390f9497f7025959e75079e7152483d4f11526f24af960b1674d13e4b9b5132ff0c2babdfcc9acaf122e0bee3279a1c73cdd2e4dfd94cfa4d63258690f9efd9d4f305c78cf12d073cef463babd35f744f94c65373ce289711ecfaf59ba2c772c87092d5d432a669fdc9c4b6bc2464ef3e643ad02668aea62bfec46ea53c1e799748a2528fcd0f563f3b088b116e7fce7f33682c7677b57877fd8652eca678784586862655e67878af5d86627e440ee8cb289f29e4bbeefd41ed93a929e6fb08f6971445a64a58c7778be8fb464bfba487799451dd516e16525944fd434ca9a1e365d4f325dd)
(pk 9 27 0x8d8f2b8f993787049c41e927991f459faa1c5970d947ce28ee79daf1646282cafb9c3fce2cd59f9d5e58b29734594b3f547a295c8b4d47fe721cf723e874b7e72bb1916ea47aecf37d96e4320a2353748cdd16d7bd642184e5e28243abe59617d95cbb323bc2432767ea2c267ee9052726ed12948afbac23a3baddba0f7ed06531347a08ef4b15cf9a3cbb5925df82c77c53ee82317893991c8f56e4659752555fd0e92e2c96fb29076da992d564838aabfa4b421faac896b316ab1dd68b3ba1096cb4d0f25bcc29f374b9f3e9fc84c60d2dcee439da2d1a47bf50cb64af0ce5077849076a3b2b991f657b715e26f6a6b191659424e651f76f14b790511ee92e98a6570a27eaebce7f311f3cea7a1caed78b320afbc9e7ae1167f385ee02aae5b74599a4ad64b0e5647d993183f3c870933cb2ae2ca09ee67cbb5a586690e45bbd1f454ae9249b55b98d949cf3255d))
(br 176
(pk 4 7 0x9776964fe268339650f)
(br 180
(br 121
(pk 6 17 0x3e9647a6b4d39232d7dd6e260f9488a0dcad1b1e72527647ec67d35dea1e139c9da3f2c95d084efb6cbf3f0c536ce7148491ee41e717d3f65a0ffbc4c3b4229eec85691590d)
(pk 9 26 0xb620b3fa9ae1afb8f9accd69b28b30e7f1321290ddf4b707e6f58b0251684ae0621b160f3ee6b9a0ae2d669c8bb5927993d95ced58b4d94373f36d1663e3f3d78120f8030e3769fe9c57f2c716787b2777e8f976217783e5325fd4052f2b651f33fac47e710967c33dfc16d3d956a02845896bcdb2d047f163bde19f5d9176f32bc52dc122dc34c6525b8df125b82648ef55ee04c507c4b5749580d7665e25b19e19e6b737bc1477e535c61a2a6d2949650dd513883ef51de2b2af73ed0ecadc277b60a0f96a4da96aaf1e26fa68a83364b25d134d6eb3efab6f16ec8ac81ed1a722d3ea3adfa0a293da0b683e8f122d38bfa5fb193704ebc0d45ca06afc027dea7719614f9e7365a689f787b5854f9761df166315825f31eaec90ef0cba43b4f3ab857bf3e6808252f388716be5e0a26fbc1f212eedc0a7be6970ef7ce9f2b824e2f647cfecb5847cdfcc4c58482d39b95e3c4d6dbd84de190e7e0fda87cdaf96764a79ca0d0e082c2a27cf0c4d61d8625bf9b5af7d1f38aa2b29eab08dc15e9897217b269d851e69c6a0dde764ae3d9b52131cb0c4015d8f9a3d5e6ba595e7f326b8916b36c3bd8d0ff43b27bb056bdcf543a34b28b1582c2b6c9172c342b1b812fb4efb27))
(br 206
(pk 8 23 0xca0f0ef347746ba2dfb3f710e7c5dac8af23952dad1f75a95cb215b80c5791a5b3efb91f747f316aaf07bc3da5db6ebf392d1abdfcdf9cbb8b1dd1eb711c3cac5dacc79cf0c2e968ae7bb096d2e83258965645a57f3db58496b267a5cb79442b5bae71083b87adc57a32103d8c57e9968b41e96d7a3e1a42eedb177f727bcf8bb5925e442d8b056af4b7dcf9b5eb53892df73c3586d9d9f763035616e95f6e15e560d2e8affce4b422be54593ba0df43c574bb2c8288b836cb485f44e8f428132d5e079de53d0afcd13efb8fe783d8ba47cf99ffd92de192d64977642ec4246af3eff62c8ac605e55bac24b9ee08d65f4ae8f7e744fadd956a5adb7f3585fb6e8278b7d69abc977509851d948520a764a274495d1e89f29e4bac29ba9dbaf3)
(br 153
(pk 8 34 0x2153d83ae754437212ea27c4d224f73736b5e5122e9429f326f0e45a39c90ef339e59f78bdd1f4bcefd3e83585fb15878ae2bd3e77451179f3b01f2abb2583e4e1d13ac2837ecfe6f86e6b218f1d40bbcbb4c37573aa5820bb0c7b9cc29c326eded06ecac22b4b8c1453a3ce67b024a26bfe8ef4fa2a3f3726e977b4aeab15a30964b7cc7ba44ea8a83a7cfcc25e9f277640fc3be8ac0f0929dbd87ba303cee55eedc3ba119b4372196a729f4a8789ccf893eb0bf623aec9745b75b22546c83d232cae238a89f418ee42fa1ba3c4eab46ac2fdcf6ef)
(br 240
(pk 8 26 0x2bd1c76850352a82392560bee489e7343cd33b92e281a2bdb9381afb9d809923b67bbcea5b6c2d0f422586ad63cfb95e079f75dc2e50b12ed8c969a1e07a5c581173869de23bcd576d2e10b2d2b6cba413a395e8260317483d2a6f6a74d8d1568a920f96fb9f0e7d7948470d9bad4772dfea17b92e145ceb08ecee9bdc5937768f64059ba9fe81e772eca6fda0d5622cdf3e14cdcf38f4d4609bbce59ce89f3ef2a53b6574d5392e2ec3d9f217d585bad9)
(pk 9 25 0x96c60d5582c4e15d8c37217d26e0a8a03e5b28f4bab0a5efda694c4e4b868487383e581f8203e59f347a1d8c739d97fba4b27cf03e12616a2b0aadfb25dba7386a0fdc9bad15e465631834e6a21bbc5eb07d05f703629da5313aaf3d610afcf25c7729a15f74d55ac2dc3ba2586ad12e465615e472c829d44b9f77d951748247ea2efee097396ac24b9bb708f9e0a2b1f5055e525dbee574607c3ed407caeab5867b7982ea34a9ad14a62bc1036144e9a9856aaf7dcea79842cb738ed9b95153c57ee934ee7987ac2ec897ecbef7e7699bdac2837ec9725cdc91428d365ba4d5f88b3088e6e04d392e3b3967e5b299f2708d0eb0bf66b416545b65367cd96f64d5716c1b4d5e26f14d913a27da6786b0bf6534189aafec592c33ca435b0d6ad9429eb093a92e2cf30ac9b0a1e03e15d923d2d0a923b83cea2bcad94f371c96b6dbef0d6af424de79d1aef)))))))
(pk 8 24 0x5bb5d775fa0a5a04b75fd8fd25ccc58dfb9cb16d3945654688e23ebd54daafad8c827053598121fe7fd0656ee954cf1b89df8d7b3fe9f66ca3497967d2d3b878cf0f520eeaa66829680b5fe9b4a57e728d4565910129a5aaa96dd0f922c4986e72592d432d453f5d467a396c2d473a7394a7b3fdb804ebc3f2407c14216dfadba8ebf722d7ce58e193eb32c97f2c2fdb3eddc75ab1d5017392e19409b5aebf5596f8467151d634fa8524b5ca0f8b)))))))
(br 90
(br 154
(br 174
(pk 7 25 0x14f8cc3b87fd00bf9cb78d3c6eb17c79d5bfcea57960fcf39cb0d068f8ae7b9b5fe913a8b7c4f3452eed92c86cd58d19db6f626183bb0b4ae73b77f45b551a9719ece542362917e8be4bcb55a57ee3ebfc9767e59d5562e9079f7578b3767fc5ca4acd)
(br 204
(pk 7 19 0xa89fd15baf1aaf21ce8f6c75fe1dc751aaa9b3317739ea28b46add14b5fe3ac62aada2d37f49531d38661a3377b657b246a32ef4e65ff67d5125ded7d0356c7cb1f77d6ecb5bb2a2a7791c9b2336566a877971adbab2ea769b1acd4056ebf6bb9ce6c97476595b156351c8dc67557)
(br 186
(br 118
(pk 6 17 0x11b027534ba472367b29eb1d63312b2b6f6895162cf2cab46921e2cb2755b722ab2919656da4fc45ff9b595156ded1f9c88866c677)
(br 192
(pk 6 21 0x11f1de6e47418f3aa44b4975590ec64dc3c76ca9a55c52ba2c5d23f3e5c1a663bac59f3aa696929fd17e555fc3)
(pk 9 29 0x1e40bfca3c8d56eb0b33cf2e129ec1edafcb977fe191ee74a80151f0a53cef2396cf3be91bc93cf75e89558f0d2e58619dddaf55c7cbad28dff9ccb8ccef1d32f1e579ecea1de054895d777f9bc228aadf9de65afa468f961d3e2ee73d3ebad6d6f1e912b9fcca62ea3bc4972d237d0df4fb1815f9c118f92bc8faa7d7cb0cff8b23eabb20decf6659458d9586116891d3ec14d6fce4b8e4c6cfbd925d35fc305adc5d2dd285bac2345815d48b5a4ad59552975f91551f3d9292f0f4e3922d5f2becd5c9a740fb738aac3745066cfa7d5d758fc7ade7541e07ad1df567b4eb1863aa1a55470fc79998c556ae23c55918ffccbac63378c4e2f11d9b7aa57e2b3e45f267971d4c667d548f165a2b879543457f2079d079f869f66553c2cc0f3363199448b9e4dc34eaf2279fc8c61ecf3ac5fb2ff3017bbfc247419d4fe7f91cec8a335707aa21178aeb29f5a337523fb27e60522d5cf655a701ec67dd64971d1d9d56f2a2553cea7655ebd6757e72bb346261aa5dce41a5bacdd62d5d2ebf2409d2332ecd2a942ea2ad778aa2ab4dc8c3cccee0e87423fe69a335bc434f981a94cfbbd9a754ea7c37b44bad8f8d)))
(pk 8 27 0xea3e6e5291174a1de505f5e6bd3abfc7766b75519878fd94b437cdc3ce6e71654a9aaa79857f0c7e5a8fa032c51e8a6b2e8fcb7762ad0a65de6ccb0d3469dd94c853a3cdac6f5d38e5a214377891c0a5add174a6ecbacab90a7ec79ac3571dc5d23799f915fe8afeb1e70e5add28f836d84aab4d1749ebf23b364ba6b1f8e96e5dfc3632296a6c6343bf866f37b3c2f33a96be90afb4e3b8b))))
(br 176
(pk 9 34 0xcfeedf7b37d07bf8653d35d2799acbab65861c53730cdd3ce330790cb2633cd17064de3e01a9b9ba5e3d53a3e8c9bbd9fb8b0ca7ee87b62d19cadf937b117e51f23aa9c496fceb354385019faabe2614702a5e59359bd94f65d4e79b64591ebc48c4c6276a0dec9fa9ad4edd5b37b29e0f671ba1aa6850261ee6a8f48bc5e15529ac47e33fa7869c66ba47bb339698cf335a2d6cb28f879c7b6f5fe466b2d1d2cad9e66345bee673651f79fd87eace27cbe1950e0690c3c42ceb962cb75940621bc9ff167e07af866bf2c7327cfd63e7dea8fd5491f710b6c7b7a70c68f87178ff473cdb213eeb25f9689f4d9bd9183d5f29f7587b2e759a80a97b75ba597359750a6f1e8658b2df95ba6c9759a80a45d0f65d6e96ea5f75a9d0190ea79bda0d5f08bf266876ec1e798bce6b2eabe80cc725d2f29e6f6839e7370aca3e533e689f15e890fd6615707d4729669b81fe207ae88f94670e4680eecb57a6ed9cd63a633cd16b65947de576e3)
(br 190
(pk 8 31 0xc722f153b2aafdc7de8743451dd1cb4634275961d65b64970a2d3abe97c4c55966c964bb5a95e698f13753c78a23d5510b64e28f87de3c8566a9780a8aadcde28e5af9f7b65d95e26476388edc2765bb2f180d210047e854dada3e15f6e5ad44cc71a58c31e5c78afe3950e27ab28be8a73c5a3e53eb32dbb259dc971e45fb4c63f1f0d8e97a6cd96e976bac568c43f23c33f995e46370cb4347c5f5844d6a40664cb82a34a66f60f)
(br 158
(br 210
(pk 7 27 0x4d0bbf50ced3da2fb3434529af5f51a7f1eff874ba749ad549a3b5a3b5fe3b7d75135983af13fefa6b79807336bbcca845145bf6d40d1d85f37b3359dc57cb4eb4fb1c219e92ef26b2d07974aeb0be5d426527233c319)
(br 183
(pk 7 24 0x649c1e720d2dd089babb6414eb0ccab873b1cc8e967d5d4f365613f57850e474dc1671cf9b326e73bf3af50534755485612183aee198bef6a02aa5a130f3c313a18ee0c553207fa332d1d07ca8ae8c0fe3)
(br 228
(pk 8 25 0x87c83d34a79e4849aa28c4c717d2277ced41263a5541d3767c4e8f7d1daee467b3f7bb43cc73978c1553c8ca5c03fcc178603fcf352334d4e8d1bc3f3e12eed17d619772c33a432f20f2367ffc721b9d555ff0a34d0c50ecd3fe3c193cd3a139c8a2b8d5dc53e153739479e7e9fa91de61da15f9cfd5ae179ad54d73a475e9da4e6b9faa686e277fbeb44a026b839ce2b25d55b207bc98e86ae11cd33da8514627c3432d55070370f9a2a934b80ee407facfa3cf0c4e3b2383)
(br 180
(pk 8 24 0x1e2126b7231dd890f5bc75b3155dbf6fa9f6c3d9df0a7a6f5b139f2ac04aab5079d26e208783966a5603fd03f27f5c3ba97f96a5a94ac5510f9a2abcdfe6b6989af4d25a431e1f8dfa2406e33b437c15e87ac4aa8f534e65331dbfd6e5d94aaa6a3e283a80c2fc11b9aed346938562c30f50a5d940f8253b58873e5ac7968df348c69a5ea81f370ed949c7dffffb22bfcea60b95fb47a92aa9884661efd9daf6ac594d69a5a2146338227f20789d34f56ba0aaa3c6ec7)
(br 236
(pk 0 0 0x0)
(br 170
(pk 0 0 0x0)
(br 198
(pk 6 25 0x6e8a91359fcd9513e82586bbbd9263b5701dcaa8cde60d1065f29ef657735a1bf63a0ec3d2a639b23bf78ba4fd93083f93fc9c878f)
(pk 9 27 0x660e0eb316d50d7b237878cfda0789cb477c867d9a6a3cbea66b16b1c41a7cc729ddc8c57c825f279d056a1e703d76a7d43d8b41e74c282dc393e16a75e52f1a327fefbb82ffd2087cdc1c4bb9cbd099516385f821e3a05f794b8eef6fdf35981eb0cf2a669a31d84b8fbc3d7a6b3921297faa97cc70746bcb64a7f647ad99096b3c77589ce6b364a6f35700ef276b4496a9cbe133b6be9ad3664227478e9a74f96d844362795d9acfe613fce17e27c07298af83f92c35891c56ae79f64f10c3546b999ce0bf2f53bcc1d13e5bbcfb279fa3b7b477ef3c58e0e753f5bc4b0d1aee86330585e7c2a59504feaaf1663f58b3e5753969acd943fd8864d10c1c5333e4c4e8f98476184be3e1a5c4bd506e390bff41c764679ad2c2c716bf4073313ab9e643210c277f449626ba089d559486a8a3ca730a27c29bcaa9692f30d84f31d9199a374c4b807b52f90c8ca6c5c207cd793cdb221b9cd72996a55e7d95dc0c2cff64dc1eb52d4d4a8f30f43d7748a34e554b5f5fc31d29a0e4532aba5c3325c1dfb7d5a9f99e64a87e0a330994c1caf613c5aef9919b23ba7c210769aa9e6728f138ec8de5fb6b83))))))))
(br 178
(pk 6 24 0x16b6acd6c37450bd2a784ee434d67d94c73efdc2320e8d19d500ff499e6466313a3c2785)
(br 174
(br 140
(pk 0 0 0x0)
(br 98
(pk 4 9 0x5bfd11da577796557cbb1319)
(br 113
(pk 7 23 0x96dd69b4f415b2d555eca956d4e4413ee5ab319b98b5714c3aafd22e2a9a454c8ae6f639e5bafcc7d37906d98ed71d2aaae336d62534168a964843758db97ab66393555a274846716968739ca2b91dfd66a3931e9c33474d552d2c9eadd6519397d0d)
(br 94
(pk 6 26 0x33ce7f27f131d78c120b94058cd4b27daa41dc2430f1073d552284d6333748ab796486ab3f8796b13fe1de67f62c08fd66d89b70ae343f7fb1c9b4d09ca83458c5db)
(br 118
(pk 6 14 0x2a2266613bb8b2b4e56c4a96c5fd19ff7c5254cf7482265b1a23909bb6c433f394df248993e9dc791942c7)
(br 155
(pk 8 24 0xf27f369990aa2aa679cf9708ad9746497405a6791cf6f5ef6e79fb8b78202aa2cdb44772e9aedee1c25d92cded6ed3131908b49f7d51af9eb747b665dc77dc25bca87bc5da8e91ea3f5ff3c2d7eb86e665d7a92eac02d7cf099209d21dff578ac73c33fbea86f637bd7bf3d84e74b2708f5ff133dc323355cf33d697a7b9affeab1b732e73aec96cf52037cf825d40ac4da772ac77194134aa9bc5e7faee527f1d202aaa04da17bc4ba5bb843c528aa2cb796f122e542f7f998e91de44660fd64146e482e88780a2f385e3be7b4545b2e5bd72eb5bcb2b)
(pk 9 30 0x18e3a07a0f95dccbfdc3b43fdacd97514dec733e08e92e3d67c831519aea55f71bbe50c3de68bffe65a894904d7a1de8dd67d3577358becbe4ba83e207d5108ee9a078dded3ee651bffaa237f89755402b308b36d15e9585d958c46960a97b5e02b78d368ffe6c218dcb8c737c526c5466a40ae2a55af378c7fd154d65ce80f2baa4c37b30be75b86d8131fa13acd83c1d4740975bc0fff4d02794de17b2e739da3bb74563118f89f2870a54056610b7bfde2679e0858e7aa05a64cde96fbaa29a5db10568e9b84daf67b2e31432ea552ef4790fb60789add5b725a0aab07b53e8d57cc75deac78935b193fd0c889a3aab39cab19434b6e95ac8dd3a73a45514b09d5188f36d615dcd69a0f3a9f48ac4c77dd06fbd2cd919e8f5608deb25d698c8f24da6527c34b6e8e80339d6cd28ab5cb7959da80ebc5bca66153ecd2316086d332d51dd2c3d0589292eada38aa2730a02cf4b6ba3ce73b12312eb1c0f037639d5e9ce5aac8c52d2e21adf91945ad39)))))))
(br 70
(pk 6 33 0x1516fc4b5c5d2b5e8c3da6d3a342f573ab29e19656a79834c65393b27cf9a1f8cc94eaf4547d974599aa98e95)
(br 186
(br 118
(br 113
(pk 7 18 0x666b4232f12d46bef17c34e44381bf7b886549f797dae3b8f23c5f7de9057919abd1b94fa9a8aac49aa44e51c72b22ae5f68715386beac5564e4adb1e4cd566ca381ab24243fd6bc4eaf8ed962c591663c52698be3)
(br 59
(pk 8 22 0x8b1f7ca34b29987075c7c887466dc21db8cac8ec4dcecd3e546451599f5f9d1a3452fbe5c8d5142ab25df9d04e20b2d2bff422e32bf169a952297cfa4fe466badfa99b22e5476667d27650f4fba3f23f3ea13c8cb2ad19cd088d7c5b5cfe8acf4157d629547d950caf91af2ecddc5a3363139c61c40fdaa3310a3392d63abccaab7f98d1e46528f8fcfbd510d9598635799a2beaeb3fd56863ff23196bfca48d1f1f917290d1eb7e347)
(br 77
(pk 8 31 0x3da347af1aaded8b41976ad672ef0b4c74856e3d6db5e2802458f8f5af844868c71f11c68b8ad79deab7885e8a9fce2a7fa23c08458b3d51a90834795797d2c8f5ed1d47cdabad5f08b3e45a15a235b9f962432e92e2f964b10d005568fabe8d2704f161645ff815e278bc762762be863f4509de11f96ebc7252b69e725cf0d628746714685e647d2ca19dd548a8abd65d292d3963852c72ca3416aa42f689c767dd1c5f67c3252b717e9e3c2da9ebb8eb45f92eb4d06aa3a58fd0f6bd6be6431d1e24639eaa48f9dc43bef9bc788f93db96c8477291ea8d1c8b31c64d3f718ffe47c77178b695f2e37d5547b5efbbfc669cf266c8c4e34b1c015557edbee4f399459f845b6aa3227b13b63)
(pk 8 22 0x3316847e7df280266331ebee3f3ad1ca87e9545db0fd6dc9fe1fdb411d270fd621efd76831c59997df51f13d59c66313aaced6b22c696e68698b191a58c7f463bcc7951a3a45cd08ad02c8b22e2aff559c4162bd6aeb21a451f5b9cd7ef9123e5cd4ef65266476d1c332d397d8b5d62391bb8651f29e814d3923ada34d631a289df79138aeeb13b93719557ed7ade29a3b956dd3f4ddf763453c938c77732b90eb6b1691bc55682728da8b1d5471590656e31638f))))
(pk 7 20 0x3d64471646b2697ac6229ffce897822765318b284b71e22e34ba4cb8fea1bfe773abc2d5bb3e9de18d2428eda77fb4c855675b6fa7862e93cc87e4f23b47279cf357db20794e84ea17885e50c0295abe7999))
(pk 7 29 0xf428f5aa6834c62b93be9e1a1c117d13d8a1ded13b4df4cad78f4d9ae3726878530137bd94d0dc56e41b814f2134df883715c289b6b94f0141679a1eda18f307835678cf99911f1a0f2104eae5d2f20d7d21abc8e6c3795b3f53655f3190195f1f459998eaaf0b2e95)))))))))
(br 174
(br 78
(br 134
(pk 8 27 0xe20794f9d6f69df08aad3f1f68ad4bb1b4c2b517e9f62cfa1b427d29f5b773eb90ded691ed8fe0befcc3c2522469c7ee23a1edc566bdf7c94fcbc37b91f7f451b64faeefba6129ed87f4e19f5c92c360f9c8e879065e9a8b6bd2a92431c34742b9cd7a3e54505c59f46a6a2d5525060f3a5e39d1c984990c73caa1599d945bc47abd392d3d42f25ca52a45667d8b6c20924b3e34f1a7c5b6cfb1f23ebd0e0f38ad3dbbcf3bb)
(br 190
(pk 6 26 0x16e6385856ad4a8d539de279f59f0cd66381feb2ec75f77945fa0f94fa136af50e9538a3886ee7d3e87ac8f32b5595783d8576cfa5f8f84df62c6cbbb8643)
(br 118
(pk 6 23 0x4b1c371c2f0486e2f92ed555ffa0fa55b0c1e70ee6611454df0bb958b8722c2a6bedd1a92473ee06fd0da4d3e79978758e43)
(br 100
(pk 6 23 0xab5a7d9ce57bca9c7ba3dac5829dff41a0373ce2f93cfe5571f43a4153dbcc482d9ac58ad6a6391ce1a341295)
(br 106
(pk 9 29 0xb639d3d9627a875c7d9f1faabcd7cf2fb2de57e9f7761f7f5bb3090634c7492dd4954e38451f15c2223f1eec15762ad85e6be799ec764be5d71a67d5e689ab6ec55eed3e1e0af8d97a18090f262dd067d94977f5772c825342f8da351f12e1b47ccc991c7dfdce5e4e70c30dd07bb3ecddebaad0a5b04e4cd1f00597b9f0ea9bb9a1f66130c6c416f6dda6a39bb3f0d782f867794a4b3eb11dfc87edd8360533ec4cfaa80c7da1d1a475907679afd1d4d35a4a1d1f55abe57a3658277a0f804f25a00bc43a3706ecc71c3e725973878de33dd86e0f81f008deb52d158e2a87fadd657aeea7d2dcf050e8fbea38e7917883ce23ad558cd4f6e1054d90ddb1f46d773659f4d2c9f69f3331ce73ef92bc7d848131aabdd1688d0f376fbde908c56d2cfb09559b257812cdba87af1bd02f116c6cdfba0f5bf79d227d0d849f62acf9f599af37a0879c3eebc0140ada2a8f39cf75aae6135f2a5783c2efaf29fa6ca61570ac2dc20a9de6f6836ea5e0fa7c0953f24568d8b)
(pk 8 37 0x29f08d406778540ddd62f8de0d2c8af70b27df6ab3769f79a5e63a58982ea483fba3cfdb5411616f6dd29b8e9652c07aa3f774fb5a7d262dab3e97ca7d8ebbad8da442ddd6fce926389974855583d9b2369b87b7e9bdbc534844dbafcde4c71b3beb6968a97a45e524aa77deb497dcbab0c14d2482a74fce4ce47e61a6391eeb34eadf66e9bd82ac1ecd94dd54ef4b66331998f6c1b77156fa266b3be97bc4b48ebad611b3bdba0dcde9f0b7fba0bec016bcbe077c14be0f3bc5e2d3744b849c3052de22ed689962eff27cc1e77e735a9f1b365610bd82a6e2fcf3bcc3ede6567d57d01a34af8f9e4c7054ef4b4bdc306f6dd9ca6e80cfafb55bccef4b31cba45a956bade4b0f89bdf9d4fbcd771d9d783e5a2fc7c3ad650a53c1a8b31cabdc4bfe9e680c5d2968d23b9cdd9521a61))))))
(br 134
(br 80
(pk 8 28 0x294933386cfa547fe41289f68942a3407f943553ece4f2973c8a792f1f4d414692f437de642d4a9c383a7c0f75add23a429a820929e37772f45316ea3323eded1c826f76c87dd8643ce7383a8b0f03ecd6292913aad968cf7605fa7c187ba7cfc6d54cc8b23f457be8bff73da57be969ad13e337d0047e6f66b396896ed37f3824975dc5f5bf206c226cd3f1f1fff484cce3ad404d8b5db5151086d54e76ec77cf045d4d73fa5cb12c62e49636ca4010f7679e7ead86cb4e78f99e6bfd297fa49f995708ebb91f5a36c14ea70c869567)
(pk 8 27 0x2eff4fb2f1b393a977471a48f05343dc3c86aee715c9adc7f87418360f0fb15df7998dfd1dca7a6b9c387f5bd87b93570c7c3ca15b7d1b16d709c33cec360aff33a80a57d2b0e5321b380dbcfd3a90c8577570946853eae4b9f6b797eec4d29b9d6e7db3eaa3bac4fed737b2b0acccb0d2e14146a9f386f27f317d35bb60a2e92194cfa7db5299f6a999f7b3e7a3e87a13ef4303dad347d7d8a7b9d04d636d71b7967d05891ea057a4348aaa69ac017f95e52b48ae4330f25d1f409b4a554fb8d3ee1b218b19b5edab99019dbd97c6c2d78aa3f44c8e4ba0db0e9f2be3e5253d308ba52a533860d990158290df988ffd3694a2d3099d362b9ae97a0524b50a5125868d7932470a6fb37b0db463eef))
(br 164
(br 88
(pk 6 27 0x17a930f6c364f9a75cdd661d638d837e144f8f379aab1c841ab6fb97587a35e4cff3c7cef7f9a555657b053a8245d270ca67da6139dbb)
(br 178
(pk 3 3 0x2bd56677e7)
(br 74
(pk 6 28 0x5899de6fa663cfc9f7fcb80c0b77cf38f3d127da7d56578be4bc7c79ee1203459b4e760a522e93edbb0cbae31dfc5ab2523f1fffc4beea3eae0b5b9e7af048af2a43)
(pk 9 34 0x19eff6d11f0f21a2c1ac4a2bf81e7e546cd5e13ccb0ca7cb5f982d6e06f5ebb92f0637b18e89f5706a2d2a436e941bf3a61f223e3cd9b368b1b7f9a54fb218af72bf7438e6d66c6c8f63cbcc1a0f9f62ddd8fa41444573dceab7978f3679541f06b1e046bc3dfe3a7fc540bcbfcf762058e31c4504b2bd7d4ab3962337d7fb74eab6ae07b102ff31b3a82566a7f369e67e6b647f5e7f9683cea1879412b51fedc80d2a6d03ed90c1abd112cd5be07eec97e0a8b009ba0798899df75e8fcae7f9e737cf9c7c05409de0b36b0566d309ceff31b6ecac8f64bc6b31c1e3f491e5096479fd113e9c7b53ead25eae362bde91ed01836fb7f9ada563e5aba8247859cac9795ee1ef9b03f766ed0cdfd70d7e597a4ac4fea40f3e17995cc71b3f82c21798361e77901b74339654f8dfe725cfbbbc7c1f497d0f2bdf7ad5fe592033bca524c706a2c1f17490d68af77f9ada44ea0939d9b60adda5e6ec36d71fbee43793f337d9b60a60aef59aa5e0b40bc2b7d7897abca8af618f34bca56d82b36dd9ded7e4f853e979ce1ec159b6e974d7dab12ae77834868b293f3159e66705addc3))))
(br 118
(pk 6 23 0x1973e2ac41f2618b35a0d34d786b1708843ce5aaa72591af43dd6c30554f82d1b457f5ba5e3ba57e8430ece0d959ff1f5b)
(br 116
(pk 5 15 0xdbf5627fd78fe095b8b31ce767b76f281573f30556e0d)
(br 106
(pk 9 29 0x6f21a3e3a841fd4b1d228fb3e7f88b323faf329bcebae35e4d89bb2033366ce70f94f99c58266ef5efb8ea0cd2110f18880e2d63040c930f1bcea2ed4bea3a2b47d9efe6936bc2f6bc59f4bda3fe67143321a3f51488aca257766d16f4926b87c0fbd48bc4ee07c4daf35ce729589f637995dcbaf21e8a8b48bef3439ac583d013ed77275468ff9152ee43cc58cce90ea7ef3ef512ff07a3e197daeed3158d8a7ceaee91ab35c7569af0ab74f12ae78aceadda45e44c6255a10121eda35d7a9ec053bef1624ea363f3e18c569cbee0c340aa82a1e093d47d4ef99e81af81eda727558c133d0277045e28fa4475ae6d07d54ea72ccbd00a3667ebb76aa47d9a2cd30f9b4cf193ba7b3a867f7958ded797805d781e35c6ec554773fb5053f5e1e0f8c57af58eb744d4ef9939ff0367e0f520dc5fa6b874c8be31133307c2714770c95aa874027509c595e338d4d59117ae77ca514ccb579823bdb)
(pk 8 33 0x42c7f25345aaa3e31e1de17f9b0555a344da27e68a0090ad3cd0e47db1e9dc37f98d79f61507be909656c0ab86d11598f55e102a051df150ef31d9af8f33b99d2f0447ddfccd7af3490156c3624b2a75a42978978fc07b0fcf1fffc5a75943beff7ab608958faa480239d994fb1d140fbb800ab6eb02afa1e63875a141becb0df799a0df9dfc30bdca24d96e91d2d5b0540aaa00b5ce76bd371feeffbcd7bebfdf9c3d5e356f0bf3bec54dce7b35a7c7dfbe5e2ddd338b775975fdf25e8456263d38fab131fcbfde27d5a7d26dd25d557e76e961909b26b0553753f3ce3ed6c84cd4fb74a79c2c33ecd9fbba870944bc297a0c9bfde65e71f2d823f62c7383d165f1b08779a5eaa720f38fd37429cf75a9f43)))))))
(pk 0 0 0x0))))))),
(br 126
(br 143
(br 135
(br 116
(pk 7 26 0x39cf0d41e2a2dfaf7ab782518f7359a5e23afe422783b27b699f891af8b248a9a520949aa1b629bf4cc4a49173f44473c213d1e2b98cf5c1a9a7a949179a6d7297924eeb899f4e5f99e4707a9330d42f53a6c3923998a5fe5898ecd2cda69b47f1e9ae49c477fc1aaa97e8e9b02230d9b24b2f95e917d11d4d541e095d)
(br 102
(pk 7 21 0x4b0946768628e8da8e5301556575fa1c6d21ca36b32594d55af1d83c12871c06b52d239a22e78d9f4437fae04fb3dfc667f07b5d9e3b9249812591ccde53f8e94cfc3923475d)
(br 88
(pk 7 32 0x9626b8f1487299fa9c1520d511cdc9bfb0b6a91e7924e92d94e38cb9036e5741a8865df8093996531d9a42635014bacdb1230daea740fd00acf66490bc7e7a054ae6d34b92165d023f539355dd04ef9daf6a443b269b2c39ca6966398c899e9f75c4be2056ac7f9235d9a6ad103428c2646ce53e7466a65dff)
(pk 9 32 0x64cc8a65c70f5e3dee2e7a3a0d949ae62bd5ca63278aa8be5d235ab74652b3e398d1e83dae4da711d36678bc6f67b31369af1698e529f6768ce0824ba35d5399189b232e86c12f6495a65fd5331d88ccce476516bd1c4a661c77ce8a4f6b35afd11e46589a457b73cfce24dca52769151865ac9accb5088c363510e29fbf75e34a123b75fce38ec47cad721d18f7f20287f9e7d32218d1f75f7733c5e5333c7a943952cd0219736e485cc0ac5488ecb0fd77fd24ff50d87e2dca3eacd997fc961ab4a129918e994670e8e6b9af0e4292a4964b0d7367a94a4bc48efd8f78a4b4691dc843b6a9fa0d6049800c054cc8e1b1d2bf5e5fb7f9338c88f225fc09222f1366f7fa59637bfd49224a3a46853386d4e45690d5e48e4c875a1ecc1df91da6811940c36426d0bc9b7f94e78a5c4672705))))
(br 141
(pk 9 40 0x4c7f29fd273b3681aacbb3e19a594bdbda2ff9ff24a348df6bd67f678247ace12f68e10c2a8a083141b4aee185ec94f4a87967b77436769192f4c5f06587472cbb29679cd2f5f97b7b27695e72262365e9f9235affc2569393bc7646522fca8975c4f06dc4de1db2257b4c5f39c26954acf67c1b468d3592ae2f2ce844b1a257cb698272cfcca1c5f0da1789748d566f02977fd85d7f38bdec64efb3e4b267419139762f975affed338ebf256891bf6278ee8178add2a6f399a795319c94a6fda091bc534309aea8a46521790dcb25a9109333643eb679c7fccb0e3d312432a253fe35e5eca08f5c8ee297f1499b43adc4ffc4b32953b50df8a6a9bc4f6635d1a388db301467fe7395e7fb9106a536a92e43f9408be7f9d3799c8d681954ad50e4f332995cf5bf1d8c9ee13cfaa5e1efaf689a37d4bf953891a328427a5e6c71028cf2472de1d698f)
(br 156
(pk 8 36 0xa54d05a4ef88fdf14f7b92ba66c92b06cd9570e4afbd8d3370ecbd22a88a64c3d8514fd939c531e13b70ffc8a67601552cf3d524efaa2f2272ace1e94ccff405a96d14d0e37b3facf3e133795340f4d6a41546b4afc67ca92aa3b4d426ebea0677d95068546aa908f56a929acc0a8fecba30fc7f792167ead2f3382f45f4aaa4f2464cf25aaaae059dcf27397c1ffad2b3495553a469e9e598d66e854cc93e485ae57134a1e439372913d11d4794cc9568d1366515372ade50247f5a66766c74b536a2a0525776794c76a79535fd646b9d346c3a1b27)
(br 151
(pk 6 27 0x4d408ee0d4dc76f7b0c31e6ca9899af77cdd87061421dc683653d31ceca17afd1b06210dcb538bf5a5d39a69f837efaa995dc324d9acbaff3a4779)
(br 159
(br 107
(pk 5 13 0x10e437ea68d1e91d0e77d043464bf7fcf4d4549)
(br 125
(pk 8 22 0x96ee3ad9f33e360f345cb5ea768bf0c4b9b78e323db2d08cdcbc499b6909a5eb8961f22cf8d24b8ae648bf739e66dc4263272cfbcfac53edd24635a6f68c90aee5d18626d7d1525dd9f53a9915251c7112854cbcb0db14ec57a35a68497895f8dd93aecf0352549351cbf53951352523b3ca6dcca061ca9ba24ba54e77886886a98f60b84e4847d505687ec6daf5fa9c98c85e7307b3d2295054ba33e150db987)
(pk 9 28 0x789b44c947ce5332bf5546a59f4dbaf8a6bad6249b0682c53b52785e29ca97f0e09f22bd54e39094a672db1e2986ad51a260d9c89e7cb53a4390d133b909edaa5f8e65895b4a6316886c4c84c8b432948ec4a3d90aab459f0f772fe0c8332ce5e415129ccad4484d20dfb5b51a9b12fe82d6ed15abdf6e86c6d68fb51a13d6be2421926f2950559f8aa4b75f9e2c4917da2945bf14986029df3f90e799f0ecdad55c3b65834daab035de4db363b29c912bda035290615929142815ab1dc9b7933e25b51dadc644c847a4d634b4cf19bf00b3b78ed15a95e482a5ada09f2494b4777f12bbe66c167ff11df3fb90f20c16f7b7bef6b44155fb4ca629c5210da5bc96b12474389cd1a6e3949aeda7226cf827cf523e58a45ed105adaa7c426927d9b23a4e5)))
(br 194
(pk 0 0 0x0)
(br 164
(pk 5 20 0x69cf69692b53d59c95eb26c0b2ef2a5e97b9caaccff7cae13cf41276a9)
(br 180
(pk 9 28 0x2599efe81539c4de39df9297e9c2ab21ffd221f39d95e7788afa27b58fe5afcfbef8da0fdd1aec27fb9c6b49cf80f926d2bced587daaa5395e2792dce6f1faa97b5857e917213393e740dbad13bdefbd677b4a1f3a5133d4d25bdf2bcf9d611e9c608af09a6b3ac3568472ff7ada7f4179eb57b467b93d451f9f6ac727bb5c309da5d131ca54d20dc5546c43b4430b5c4c6c3dff4d2bce29baa83d7e7dad0ed917b5ae3d0f73848a53a4ffaacef6aae496d6711ce81c197e8307a520d6c6a14f7b530f7f440b424bbf64d8d14a42aafda34979f7e532d52b5409bcbfcd8bf97af494d3889be5069ee6514b2d5325c854e8352cf0d92f61936d787777914ec0b14e5bf328a46e1cfa0d2fd4c7726cf9d34761bb72594e493e3c7ce7b6599cbfb57bed17d3be7f34dbd541ef1358fc4c7aff0d9d)
(pk 8 27 0x3a05ed33a8a4d855612bced1295f067ce057d681a15044f12d4c6827abd2a0ab745f7be76a1c8d6a6852b5efa5b916827deb54508971eb5cd8d90d28ca4d34af7cf9ca795eb535a6815732c4f428ed35c68961546adfc25a059dc743c43561154c7b44fdd5a0da60c28c12cf7ad354c87fda53ecf9ced2bd4fbd968926ab09ded0525ba71788ead4e44f40d0aab299e869fed48e94d2ce45f4d4546a0aad031b)))))))))
(br 141
(br 161
(pk 9 31 0x5c13cf1efcaf37e57beb56717daf369c5fe9b885fe1dafce2393c74a6b1c9905fdf42bbe5177cd8c322e1a70c4de57eb8612eb0bbc27cd4e4bb3ebba144f8d09eed1cbdf4d9fe8d3796258bca86596a422279540898cb4691812e2658414308f742e45c530b6237a544f531fe66085eeaa55fb69995fe5ecfb0c26b4dd28c8975d22535d2356853bf0ba59d0a65ecde4b8becf670a0d5b67f8d87468a9a09bcba65b65da9d9e8708a546f4bfe3f0e4996a9774db5e26db56a7a4640e1ab12ffd6ad7a9c4f1b036dee44d9351880a091893b2cead1196bc22955ac6b31b498522e3266e044be5aa113965d4ecd898eac4df7eab38665778765e08ebcca6f3b328ece52a8713ff0760427e56030cb3c4ce4eb5a9fe41b38d7964a6505561791028998eced39b3c0e15537e6e5a09e03c4b05391d640b8e25b50c88b299e4f559dee21d6558a085d5518e48d22431957249992f1226ab19f7c8d3348ad064ce5db1ed65d71ee1113c916719d22756c7f95d3af24ff1863dc5c536218504435fa5a08e85ddae95881c281c487affa0b12b646cab56f530d)
(br 173
(pk 8 27 0x6516e4faa6f089f67d7951701d69fbd34dc7af22f8de5534f88628461995ce6ea5c539b8ca0fe42d0d186d9965994a8a18d1aed7a1075e7aaad9dc95f21850271ca47e7f05e4884c37be3dd2c3c733bd6e7f5fb5f2b5e0e8d40a66a9b94c758a62efd8452a3dff35cd76f26211c4a495039453fed7089949e21d7a6e3d132d1b3c83cb5fe4b899ff1a97eb1ceb178b5c7589e6ca0deb0c257a6e79677ecb44c1a5316ea299ab2e4b8614dcaf7edae260d29cb827ed2af7d6d067da6e5781c5f254b0dbcae82e821b18b91d)
(pk 9 29 0x1712dfc771e26f177566ab2f6f26716e39b37545c5285569394432f368cc43a3fe198ce45e2ce1963b7d66b53888320733bc8de87365edc467f2b456a3bbcaad0e7f9b80ef22f62e7a7ec6c5596eccda7794d4e5d678b93c538bca896de1fc7abda45eb75298a72adc369b9ade4db623fd0c105c3c926f4899f1705c61656897b35994cb2297b9fd556f13797b7ad1bed7943a08f464ce1a05edc48b365ff1e97b3ecd6f21b33a1d627fba9d05c85e23fff8340e0f9a7f81b1e8eff94c4f252903afdfc93620076d6a3ba69e485eb417b45f5f9494c940eb67e496714c894a6afab3eb6b73ab3186811d63d0c2f12f682d735d9cbf3b9ea4b3f7ed6ade10864c4bd8ee671f838f75aa05224da0bc4e3a6afdfe1e0cb7aeb0828eb398e8eea8bfcbdbd61db51f8693002a512df9365d64f2ac352a3d6626e141e57bc99c5fb78055f83c992b1a312f682cf65070d397fd6232b337bdf1ed5199a6d8be588ee4eb44bca6b349fd5a6655ec5f5581c1eb1006cf12ef7e4466b5545b05e50a1b2e9e4eadb9)))
(br 134
(br 165
(br 135
(pk 7 25 0x1e465df1f5b65b75050e570bda26783a9c075922a3115b4b2ff626499719ab1742a19e5a38424e68c4baa6ad01ef4595e88e03cb725a929ade2b8b8057fb4f417d24b699b6f5eb32591c65563beb59e7e2d0ba69644e871f84ffe091a5bc73cd9251b4f23b122bfd2f747df)
(br 115
(pk 8 24 0x36e287118555473a6730bc37cb323c703da9976779487166520e69e53ef8a5d4da19dbab8e20a94d4e5d9b4ea5700c7123479d4e94ed7b2ef1dba4d4841e01edc45c52aa787d68f2ea5b4c151d417fb2ef1c052153e89f5a65d1d478d6a657055e59705edec4fa049cdc4dad78c17df178e9e3ff8a75633d4ca2821c54d1c0bd4ec439a985f2a7bfba37ba9778664623fb2cd34739c364b9c8ebfc2a2314dccef368a62f6bd623be4477d0bcef4bcbb571b4797d521778ee25758bfc98163982b1ef5e6e29142e320f2d3f)
(pk 9 27 0x208d109072ebcb3d974d108b89a3c69ad271c4439e7d27792ed9733e3c4c4f1442e32160fab2ede77caed16be5e0f077071df4d272ad097613b12d22613e5c516d09d1e2613a1751a7df0bbf549f4162789b3108cc5cb2d79b59e0f2ea3ceb24670cff71292336df35af3c77568adffc236f135b9f8ccd3d644e37a39d3c702eef737c885949c701723af233482b7d4ec019eaab0da6aa271c85b4fc3186c491c9289e654ae38d88a62f03867ecbdc971c4af2de55655a13c3eb0542e210714d1cf1ffc716f1c72e10fd192e9c337b9085c51bdf05e27b36ff379748d48d32417a3eae780e6d298ca6aa8e91edc276247627add9778e7d47d8a0bd67783bb7571f3dd12ec5b4962f3752f379c4e185e0e25ee163b039bcae27bfc98262ff7c267df592e3883f915cfb2ccf1b1dc2eff421dd6a42f28c24070b898c91d6eb5139fc5038ea6f1d98033e82d9e46f1ce77f9770bd254b3691690cd4c52e182c9e78525de25b8848ef7881fc8e389f6e5b8649e76132c91aa8ebeb4f5a90fbe5b9f65bfc9e2a9c8a7e5a7573)))
(br 153
(br 154
(pk 6 27 0x12ce2cfaee57b5e498f7dedd4299c7e3d0d9d3450975e2474155969028b2a9a8705acc9729ef59ad5685338be57b4cba7134b36726ffd9265a292dd45ed1e2c3b548b0f)
(br 135
(pk 8 30 0x1e3baa4c68ae97a57ece28a811f99d2a17871ffcf0cd2a042f1fbc703a45bc4bb0c4ae67b35637895d61c961e463a9bd24ce43a12355a15f7b7522e7098af25614d6790ecc5fbb91a2646ef1df22a10989ded35bc59e7da0a6a0e44e48cec27ef84d568765cef9252b3ded538eb4def9c47e13ff9bc5f4099c8d688d1a43ad0fd4f3bc81577de43fbe7eceb2cab2d271b037fe33dfdbfe836dd0395e1dfde46ca8fb877ed566eb3a14217509a56788e1c7e68fd0fdbc573d1415ce0cd1f7c3a4e2e389fed79c39613e4937cb9766f7be13fc743924fc92ef47)
(pk 9 30 0x1243f89e7609f24e64706d135e3c928f71030cedaecd6e27ba81b83210b375af4e2b9dc4193c38b81b932c93ef8eb021c49cfc1307139d65e06cfe11d1ae283278a46c096bf6244ecaefd929a4b4984ee60bfdf0a200e96290b74363df36133d2b96c91fd16dc69d1085fe9cea87ff0462e763a1b5bb3891175ab3c94ea5a8721c7f26cf625e134974afb3ff0e85ea81d4bfe8320c5c3b3705df64bd33fdd46642e720d684d9cd74703a5ee18d2349357408fe81f7dbc961bf3d03fea738a3c7f3bbf63dc96e48c07914506e544c3bb99148a0e96cdb4cfe0b4093c26b43b887ff35bf9ff9c27348a292dca551fe89485ef9c81c936bce09f368415927d049334267b925df1a35f5a390be9cafa54c305a1c8f630ce6825a2893c0b717d663f16d535a048c57ff7f0f)))
(br 159
(br 125
(pk 9 31 0xbd451c75d16f7d24d2cf99b4957ccda293565db4e23363b4385ce3975df41721dcc2487bd538f963b55a349664364b81c8efa1767c2c93af11faf7d4714b34a1264543a35af11e49a5e3b3f8919bd765c85897be6945e9ecf10faeea1cf2a91b5ae5d85c364d4ba828d05cec160541725af13038f582b96691f2c05856f49a0b42d3df59fa232a1d0a8185d5607468ecda3d4a477e9d15ebdf45347c749721e39eb9b963af7cb476d743b3ce4bb6f1a5a78c47642f7ccb255c571d847cacba494c75165db8732c7125fede2876bc99fead79902da2d7854d1138d116594e79eb422f0ebfd5067e1b75034b7b4da89f7955adc4d635e2059c46def60ce54b8c48d420d95c5c0be59a39ce28ecf7becb84c0b0bfc59f7be530ef666d4dc42f8f1c51cf55b95e29764e46aee3a5224d4ed7b5059f6bd346f26d15b9de6d459d4d3cb56e695238eba3c4f4e00f9bbd0f)
(br 111
(pk 7 24 0x38a99e8bc90efc82f94fe3b95c992f78f698f24ef426f505f3e3371e7b9e2de5ee7a08dbf4e56e1448f0b5bb5e8f672090ef99428654d568d55039290bda539e3dc834b29c933ca6d49e3d4979e427f584ef87649bdba3685cece497e20aa08a6475b85d036e86c7b9740e726f0ec9ff493e6546d3895de49c926f296bcae0aa0dbad34b39ced1cc792bca0cd)
(br 160
(pk 8 28 0xf1b7079d534e2ca6793deb16938b4c32685877f6898184e75a260b078f4e506bea3ad74899eefbd4f1297b7e84f7569e72f5a45fb18e56f766c163abfbda45f8b2e65261e8994daf4bce52ac4bdacfb27da29ec7a901bd6c4b4f4bce79549174e29bd3bc5221cbef9c4f0eb87527e7917f47d029ddb4692d1894b2e195527a0ce22b87a690929ce13d1c69d704f32f698613d891ff5cd27b92b2f0756a5fa278b935c4cfede29a0c4f9ec1df885993e45c3ef8537bd91c9a6b12f7ce72c9)
(pk 8 28 0x5b16472785e7f22f2ef7da7b749f248f1636e54b1fc98a6e2d17b42f7be0e78f1e26edaab411ea49064c2c52368619a72bae98a8a541d2dfb1485db832da1946cd04f91ccb2402a2d68f407959ec0b4969e72d79a5a66d5b925ff361d648e2053a2a908eb79c0e03ad43827e6dcc124991249ee77dfda6f69c70f0ed2cee0e6fef68ed9b65929167d6e8f788ee77da7ae13ed4478dad1ca16956bc7a7f2ed9778e8f6d71867102dae9569e3d6bcd3f459b23c5f6a5a77cd7b451a02a09c4f1ca5af389cde4360f1e8e91ed4b4efdba9c6d57bd15627c91fe2cb56e3bb5c0730c0b527ee3f3c8b1353adc7acf03816d2876b8870bbd26a91c4eb7847b527f36de9bd4e571b56af513cef84f3bfd16e0b10bacd27))))
(br 154
(pk 6 27 0x1d5142f4d17d0252a76be2dc9dab747cb05a541aeacb7886ce76ea45e47f7a3a47a45fb7978ae8955609fe7a256f519699ea61cd510d9095ed7455dd23fff5560f)
(br 135
(pk 9 30 0x1fd4e55f3385ed71ebf65341398cb366909c992dd522ab252355490781c2367c1aeefd99d0aab4689e41ba8ebf780e752a7f938e54f1ed463a75dd29aa91c5c13a444cd28355b8b28fd6227a5524940e82aa4617c5177c83f32b4184193935bae9927df09f3c7f467be1f513abcefb3cff4a8d4bb2e6c33a84cd3fe1b678fe091d6d34d8d33d9c136b2330c0f22a365c81c6b1253d5e46a4ca924ea474f2c25e3261b45ef8ed2b244ed32f7ae25a57842f542bc9acf2d1cc4a1d7446ffbdf2367b2e67796b91d6a121c8e26de33e26bb9ceabb12301dc85e737911ca6831c9daee3dc4ef21b1b498772a5733c5f145758c0865daf2dfc8ef1dbdde11d9a45389245b484cbc5148c9335e17c0872a5ae1790e8ff8f2070978e697ec4ded2981377238e73dbc30d6fd)
(br 151
(pk 7 20 0xb9df67ebbc7ea0b2eb8fd17fea21fa6eb409ce135e445ab7f7cfacf0c2f7cd69a7d9c55e8504ca76b911fa6adde32c2792f2b991efa969a57a99fe2be4417266b0d9d35cf1dba311713c5730c169782faf589df3fc6dd554c857174779)
(br 116
(pk 6 20 0x5afd53b4d355638f896b9773e4a26469a9b8eaae1ce4d30b90a1d569ab52d42dc32d4b77426aa68f7791e51229d82e1e3f79)
(br 164
(pk 6 19 0x9177b2712d3386c07972cae27951bad9f09ad7adef9cff4a8a5e53650a5d6ff5d78e4b2f881971e4b72339d8e7b5)
(br 171
(pk 6 26 0x948cd72c779ebb8f73fb29ea6c381206dce45325355640af484e556922e5ec117a176a21655aba88cf442b4bd2d0f2f46c92745ecb6f)
(br 175
(pk 6 26 0x7b44c7697feeba56ee6f7cef687789ffa6b13ffe85e3c260ef278e89ac5af17ed94d6923603ae9d4de4bb5244f41e3f23)
(pk 9 30 0xa702dfecdbedf72def9da82678f4922b49bc967aab25c6b2a11bdd5e2491b47fc195f28c5043ea761e9bddf1b7df1cc4f9284019175de2ab409322a910ad015dadf6cf0ee3f5d0e35a44fb579511ee984fdf3dff0a1207ba853ef88b9f52ff64cd4ff4225fd05eb82e3d15ffce2d3bd16c13ed597ae467a59082fe89c2e5eb416546b78bd42ea8a361861ed8a443c53866ffc9c7bdf3bf2dd7486d565a1740bc4b14b3d3bc8757297ec424f0c43dba948f13d4c2ad093d745d25098dda8d613ff388843de2535a9f8099734d7259efff9a5a6578ee0b31268bfc1feb3fe5a93985e13dc433e2e0bf5d89e314625385c99f82ab35d14e3bfd2c8d565af217a093fa6bd2e3d4d6509e2387624ea692ec4d04fb152f399b5e5ef85e784fd35fe1a5fd62c4a2a68fc872368ff90f04fa4c69755735e5792349fe12e26244f35c7e9789fa2179cc16f7d24e394653ac3bfd9b6bd6207c909fd377c9af714b84bfd45650587aeaff7be7d3ab28ea64bebef9377a109b74ce3fc5e7f9e9c508845dbc52b1b507)))))))))))
(br 136
(br 179
(br 125
(pk 8 30 0x7ba44e28ab7578cb054dccff7a0d7732c7aa31a77c948ca50e29e1c6c4b7e2f897194595e5a67788e835ae0f070741d1d6c06db7d1cddf2bd4c47c1e5c8b32eb8121a3f8f78a3f10a51d07885c9348b4541b6720fa89164e458e81a0e218a272507bf7232c01d0c589c1fe4456ba0cd78f25a06f69de8f789cd0ea250a32f25f83e535ce8f55fb5ecba2ab91444ff52bbf6712bca8a992d292e0c8f8525a0315f771c7cde84bb7944aa665717d3db1603a14e3ebb2e2578c51d4d08b87b10e8e8f41bc8c939ae79711b1eacda69edd76bc752f08b2f2403e523aeeab7b23b2b86d760bce242d7995a412f093670df516979955d97186b749378e9cd4a9c03a5de9087b3)
(br 133
(pk 7 23 0x262ac42cea5b6c7b863f4b6aefbd24576f2312dbd25c9171a5b1d451d86defbc48d24af37a983d063df598f01def8efdb948f746a49bcafcaf22732bf68a17bdedec8e83aa6b63983db9280e1e0599328da9c3227c91662c19b73486d5179fa7d3bb3)
(pk 9 29 0xb296471c54e523baa283793929ac7e8eb162ccd2d06acbed118358b256f22c6c460e0da2993e878deccb117a5d94d7e736659079adf4bd8eac477338628a6ef2ca49a8611d415f9cdef97a4d94b37d5dcbd965629a04878ee7019d6dcb70fb380d4b4a9ed96eb69a7e2588f472a230aee38adca0d65cd7a90a6cc9ea75892cee18879d6d8fc8a8505ae16026296f97c4966b271c8d7f5e4a62ca314c6a5e8d9f4ee0d4fd94f646bfa8459fd8f55a0d4b24e2cbea69c63c45cd66794699d343c1a964cc1e160d81cbf8f327894b5ecdaf4b200c1ecb85e3b00ecedd0409570da5a9c511f908eeb11cbabe97b165de2db71cd78cbd677cd6829a5a0395d98a4a2fda5e21710ec6c8ce47e218a47338351e24484e61e672d5922aee677ac6200c7747aa20f214125d8969cc36676c3bca4503bc4f9976f1ce195c4f5886a9799cfe3f06a999b3f61e6f4547b2adfbe4b1675cf555a5efd8ca9d0a67791f8d2677891fbe7be3bca1d8d94ca73df3fb6336f06c3f43140729c470501c95e4a673539bc368a74590d0356c113f47044364f10d8c5c9)))
(br 155
(br 165
(pk 7 23 0x6a2991c815e2ff0ca92fef4cf178e5d4ba7ec6c7ec2a27a9ca5181b779623ab25885486d4fef8e5cc32b435e79d5371f6e7246dc2f58577559682bba451a817e7adda6278525158673015fe45712ef7e5a75530c89eb0aee7cce675259f352558da1d627392ef7c334e590b075a894f6bd6139caeb78e17b2bac73d88e3772ed564b99d032d47)
(pk 9 36 0x253599ffb3ec9bba9bcb0e582ce706ffda243bf4fa6a1ec12bc7581995dd227306daff239229c9ac6b279da650877560d8cae9e2b413dfe11789d522d72ecb0da38659c873794ac51422833b44aef835af7886cba15064d636a61feeae4e853fed30d9cd22819ba0dff993c574a62996a39fe946f3acc0d5e83cce751d2d19f8fb41b1fec4b5ee47222b73b5773a94c0a8da0c27a6c3d30c8bd741034ecb39836ba0b81258cca636d79ccfb79014b4ba725fa39acce8bb51cc849c330b034364f21391d2e9896726c4f1e12ff835147a9140cd6d76bcaf78aad185121cba5a11336874a8199c2f40b79de3a9293c5b610e32d610bcce77c53d3561ce6cd673214389eab478f6fcaf2fce26bdc89e5d19c6ce6ab2d4717e111d625bc11bd439cfdf29cf7ebe4246f16bd5c214a676ea0df6b21d192309d4ca4ce35))
(br 161
(pk 8 24 0x5399c6457b378fedfea690f7525d99cbd9ac20aaa5f9d38a98a68e2f528ecae85551d23ac84f1b17afffd86e1c350177a47553641266034cacc2cbff7cbd06dbaaa98f7d9eeb15674be5532a91d144ccaea71a81a82679e3b8a6ca5a2799ded388a66b3c8daf2e8ef245302ab6c4534dcc8a6f7c746caaeb6c106764f2aa90d364ce6937bfd7a530d63471420ebfea0b78ad4d6179759e5da34bda99a7025965d62b6f7daf2127)
(br 164
(pk 9 28 0x8dffa6cbbdf5aa14d789ed3667f944f5cd3fdacff5d09ebd9c930d51d62decb3c2270c131607555b997bd4892b5e537be5715dd922ca20274caf7b5e4950522cc0f71bf3f3716f68ecebd9c2a88a20b34c0e532ebd93954594ccbb85addedff414892df93dc3867fe71417948f8e5fa493e58b44f7f86d34baf2f64bd8af0e72aa338b978a622e68f736b5359745b557a9784f460d82522b5069a4e6923d2d7226cae27fb2a40724b37f9ad6a749a43ffa597502694bdaf5ab3cae751c629ac7e3d46ac48daa59270cda35acb089d4e6f2532e9ac57c3bfd416f5a34bdaa5d96948eb3899a86e7ad477439230516c4ac594a4e423cf9239ff058519b2c0d5ba694f65429e3c905b4ca5fe1516525d46cb997e4971699d9339cd613a961f1d4c739efa895a29d587340e7b55a79d6125daf07215ef9d58290a1503a1d760265ac4ef65ca65f961aed0e3b570cf9e8505bfcea33923b3af1cd0e3b42bec9762479c1cb70165e25a3cea7cea28bb2af75db)
(pk 9 34 0x7fcb1df692917d22825ae52534ba291e9d4a8e99fe544ba913d115543a096a6a1339ef9e1074d458c4c9176a459743c721a2127b2adc413c5493c153c4f16548908161edd5389c3e38cffad5ed41438e24f5dd172c0f5d8b6ad98e5fe320d438ed13d0e7f52d7894d99d07bfe08b789eb54d5bbc459725e976cc74a4a6361ae59af7948ff9e5c7585ef9cdae3fac34967a15a8387e921e5a3a5d4dc1a6700e6be5add97698611d73837610cf987df4bbfce6753892d9cf0c9bdded917fb33c0ef257836ac1cf2d0a503df9a885d5514937af5fb358ea061b2ecb79558f5c8075fc5b5da6cab72d1d7ec76ab33aa86c9e6bd61250dad5e41b0603af54e5792eab4c97fb3a99cb6741c73ee5844af0bda6f24aab8a8137a0868cf0d5d2abfdfc3a43ae5b211d1ffff296d49fb2eb90a8218b27bfcb474ba9b86dfb10885773aabc25f5e0e7ec6cd915f370af3be3cb13cf2fc99e346533efd161d3fe5b6caf293a86d04fed737a9a306c7a8d793794c6a27)))))
(br 139
(br 155
(br 154
(pk 7 26 0xa5e282cf9ea537966b77b4018114ac799de4e3b7a2cb4efa44ba2fa2ac47a6b2301c531c5f72c513f77e04ebc07178a66f43b38aff85e97380726a4e11e9df7de8958439f3ccd2e332f68bf119eb137a3dac228c54629f93d631588457591a3d68bd8e60e912d334594de3563edeb5db633f1e3acd2b758a2a08f4ef9748de2744bb68e81)
(br 174
(pk 8 24 0x1fe6b1d624619c8a5353d59f5dc9b7925d6e3be1ea4cf3b916e471b5962de1d1c1dfbd395acb559dec49ac440f345482ce3023317896cf0064a911d2d72ab258badec47db46296e78cb7ad5176ba4d65ba6a89f1911d362d7a99e626b8c5e23a821e313e2cc334d6d49e25c666267dbbcb788aff964517460460453fe53234525b58e3c38a6d4770bcde4bbdf0d40f4a5af24cb541a2b120b4108bda296b232fef4bfd10f7dd0bd4e11b8f6243b78cd4e54819486514d3b74597a52cf3c6652b145bf10e8b2d7ed86e625cce7119dcc7dde9def599fe516573a48a7898a98ccae31689f99f62969f7c4b7d91d6115dcef277bdf29cc94c244bb7793b8deb14bdc8ba8998c56db)
(pk 9 28 0xb6b70b1f09cd4ced9f2d4183bdbf139c8c64972c8e97e8e69198a1dcc46f8b08862e76b9fe94262e8158bf614ed93c4ab27beb68d04b53a5b5d1a76cd75947670a6d8c89edd2b91d3516cc91d06469b04d647a2713d5f65cef1d5b41b88a632cb95e81a27c9b38b5c972c929ce46fbc751e830b8483c0f7215f1eb63a72cc0384e6e432d67696ce28e26136e5641a5c4993691679ad06f7d4e4591d0666ad3bb8e598ce39715a8f4d6dd7b281aeb7a5fb48d44ba35a04e4e8e6cf191e9acba910ca98b8e2b6914b9063f666d9ce82625b460f2c59e08fb5066623eeffe8b1ea09fee4ff33a380e11dcba313794eff534b34594da867e923899759f19d7de399c5fa891666727123bbd89bb94694334a31489df038475aeeb76bc765d7883c748d6fccb)))
(br 161
(br 154
(pk 8 31 0xff715fbda711285aab302ef4939f02dbdc47f614a481653fda8755662988cc27f95e493fc2cfb9695a7cffca657c33f696e73363ba7875f8874f5bb3029a1d68cf6b2a494f5ecca55bd23d30973a57ad2a2d611b8a28eac8e22991feeac69f2ce769bef059f6833659e5a81232ec226b4d1072d675e1deea9697c829512eae794d3556ff2d08b39546bbd1d40b28be3514a5a385fd5ca25b99d386ab11b38e25f0ec8923eb0cf54c452b4ff5f9b23b386096f77acbdcd37ba6ebc579ce24ac8c522845eb1886aab1d79e04875cd98e65ba91dec252f719d77ff19fac7cdeb3994df97e67b3abe02b4915c33c56a9db)
(pk 9 27 0x52b0d53c598ef837ec7754e5a25eab9185772740bff8d15c5c7ec8e342e22338450694ff273ef11c1930a6ac3bd2148af83278ea1c3bd10895d22294a273226fde194a9565caf0c61cbe5445583672f5644ed60e99f7c49ca3a7d9694fb6096d6f455b5ca6b15d18a2269a78afcce2921ec5fb65b92256f2de797a67ef8cf04cf7219b3d250295544d348cf715eaa2966b67465b67397b67918f77defdbd63a837bf222395e78683257de25590896e44f7d351c5ca34b6e73df3a2e336950a35e7386d7ad9c8e6758e977913385d02652647fe40a447da5789ac082be182cd6824c35e7f6515950e9a48db137b69e7cf0e29b9b6543b912e91b512a79decd0f62452e67b95792225b526ca2537df55332cb673928a6551a13bd391d42b4426ae351485169ecfb6f485da38f730c765dd5ed735ce669ea594308e874f71a8753735cf9934a3d91ee952bd9b737adf792a084a2e632c1d77abea9166137acaf411391c74cd6835148232edbc669fb3d2578deffb082a9ecac5c2571d63b66263f6ccd90f3bdacf8be53ed6984b7ec85c750267ff0919b9b2f135ac255fbe57b396b444efd9953))
(br 164
(br 125
(pk 7 22 0x16e4dbfb6d741088e91a2d758e77647595fe41d65d4166b6498b16fca9e70d0e4a723f9519a349c4c9a69f2f1ed8240e2bd9b3e0bf36ee336e6344c34b93dc9bed1777146394a293312c9654d91a4e33205c8bcb1499afc76811fab99ef592d6e2ca7b3e5af1df7b38b626679a463a53cae072542a5a99349ab467531d67d05ae4a15)
(pk 9 30 0x4b3d57e9aaacf8ec225785c4e59625025d7922cefa29c4af1ee874a8ecb5182362b0897723d46aa85d0257cb8fabd6c49489f3c45cb79038faa694c4c7b95d9476096c6707f143aec4bddb4089e57a31ee3ea58b8aa95608af5a0faad4dc48713eb94aa82cb9396d54e88c0e5333cbc5719e59c45c5ec2d276d154db8b722dc42e8c4eca2326814d291d05eb84d5229cf5b1dc9aaeb4765862d53454b663c9e9349a5aca46155540ed8e31a33f593083898673903a689db02c4555eb6b998d394947ba0cb14a5ab8e497a9278386e22eb3aab5ccdba4a6595c8c5cb69aa64b25db0b9281cbb46a5e7780f388aade2b0a5e4bf792e5474a4b6a64b7de5366794b92b545ec2b1724595b84d773b164724ded254dfbcb594074dd99169a8dba407874bc714d39f24d572354c8b1e85469cd02b14cc0e5dfd901ef5940a81e2c2e38cbccbdf876e4072653b63ca55194d9f2bdeb4d411347b2c902459c73e588d28b361165697a8b04565e3eb92c5c47959c3bf6d7e4a3dd0272740aa1d61299cafc7ba96f))
(br 151
(pk 0 0 0x0)
(br 173
(pk 9 30 0x41bbcb0a673793383f07378ec759a4697126d639f145fa5b7c596e74ba5b9cf29147be978b3641e72e8ea66b24ca5337ff8d872d6af6fb3397609af9bdefbc556a71f674f4ae80e624b2ef2be436659f6a61d6716bc2faa49ff0adb25abc670cb1f66f2d1d5dd2231298a756da064bf257a2c5ffd845b6832c74deff1ee914dd61792dcb86f498b0d74b38453bb916618eb2bd9714ceaa218704f457298e8ef806ca732787a96f1d2a945dcb74c33e983a9c3a7df01e739f76d51818af927df39d06cf5657dc4a8a520ce743e5cb659359f6ddfd95e389e8e8b95f2cc681e87a49bdcc31ee41ff9bc122fdc3712ec1caf7be5322ff7ae5456e047df4b535595d061899d23ae5b591df6f1cd5e358b2ce7b9efa5cf7d2fc8efc68d79729f2997c992c7ee5c592cbae6a184fb358e91d2503d5d963535517f96bcb9)
(br 191
(pk 6 21 0x969a8bd11be550e0f1dd157ab566f23d26b3dfee44d284ac94a5ad78d496ce089911b163ac7a77c7632675faf54c72744f)
(br 165
(pk 8 30 0x3be172b8be81a5e72179e1ac2fda1d56851912d5f29de5dca79d91422de33f91a6fc671a9957a9a171fafd4c39cb798b164a568d232846485ce3c58e83d7a87249fb457fef8aeb71d7bef2532473611ff3c94c52e6f1c775eafc713f379442bdb99c7e1d91edbfcafcbf53144296be5b995fb0f66912e3a8a691908da8062fd2e969783d9b6bce2ff0bd4e278fc7737ad79cf10fca72c35e6a0e9d051fadc641e691372ad1443ea61875f7019cd57b7b51ecde3ba4a93dff59642c6747b3cfbe5a0b42bfca7824739797)
(pk 9 32 0xebf559f6726765def8be7ec818394bdf33bfd945f26245647522f1591ee6b10f63585add94ef9354430bda5d5dccdaf4752f76619a545b5e52ca77dda177cd89a5ff4d961c96126ab6e95def8c344f8ecd60b5bb3c6267173285047c822a6aa0de45f122e48e1bfe5b317c4d28bf4a2e79396e95e4da68be5122eac3794bfdfb588fc2e57a062f8ebcdfad4284e0c5aa633aa2c9d99e544912b25a7af5a66fff3fce9fe932d9599e3c599cd63d17c2a0b897b78459935c9df1d5a9adff0e4907ecae90a9c3ff2ef2f1d3fcb62d82861fb205dfaf4cf1766262fa519248a42fe354e4173b1ce9fa23925599bc2734661735a059e7aa2cce58619c154abf0b95defa0d0342dd6133d099919c6a6ecaa43992171d9d6bc26b235008cb6885e603270b4f7ed9afffcd157438f4ce20ca8cb1dac2a79220c1d49b2cbbdf5b9caee578be6b26339119cd4282695eb4dd0add67a69cefda599376ac48ef7f27fbc42a251a8031a2bd134a171fa2de97be77caf7ac5f191ea15e46b93075a3be913ab1550f00b5b87965566b45388baee85338ec173afbd94a64f))))))))
(br 135
(br 155
(br 125
(pk 9 32 0x6cd33d789ad1ecb23b6b844ce072e94c8d04797ad18642be6dc99b71089188eee592e9c378e125325a5148bd22375af336ae124a2e439d81272e64bcf7f2049ca50ed3c22f6cb1917cbb2e91edacb2c93ed05678649ce626d153bdf78e47b3b6f7785087ea1f5f09f37be121b1b4ed1ec7b8532b8978e570e2f5297f1fd893d45e1395c23bdc1b3fe78e6fe28bf0894cb4392a551c57c39cf54e39870d81c279310fe854e9bddc4e594c647f910516d1721f2eae3dd02472bd2a7367b5da42778e138bed83a5059f96ab7fa94c8c36172ec65a2b6a71c97ef547b29899185ea4ef8649de38a6048e57b5dd42c8c8d81de22fc078134a2a0b41481d3e5b933c9632fef681dea044e658c4ce7ec5d18fe715f8ecd28e69f6c52ea26de14baad9e3b78a73676bda593be9123bc4a626d708b3)
(br 113
(pk 8 28 0xf5622e39520abda472c5f0d4ceb6530a5b41cda053b6891d2386a4221dc0c4dc899c519604ee9aff226c2a53c48d7988ec15570f5feaf6ad81cce6b5891931c9a7995bab0eb29398e9416bc4d9b23a052e13da6823d30c1d24f5b413bcbb78e1140a9c57d8646578db5f591a49534b61e244efc26e5bca0ce6f1c170a3d9b2175585e572c9b0f3ebf1d9a411f68daaf3368ca508b6576bd9f8929239644b9353b302230cb2a70bcd20929a0b6a3d8afed2d409194eb87a475b2735c355b5586ccc220d93c2f5394da887b56badaacae17a9ca5e3844b2810542e0bf4f6f)
(br 107
(pk 7 23 0xbf7f815592a01e5b90d5192fc85fbfc0e7c4793e3cc0c7b11bbd9da4d42572473b5565d3377c952a2462fa792ab44aa330c1705dc9034a7a26b6f6807bf1da0c94ed19f7ecbb4f1d85e4a8c36d3b52552de27bd92b92302f2d2af6ad889693501d9c3fddd745a7a5a93590f9a5ccefe8cba76bfd5e167cb232173bd91de2f1cd2f689827ce3adc5)
(pk 9 26 0x408cf32a739825b4739b5fbc4f1663d6d4851ec172fdadfc724a2f33c7f4d94c842e8ccd8692540e7b4f3fb36270d471170239e844da37d997cf5b05ced0e380d6a119657ec2439e13bd325ef72d1e8981426c6b6d96de74894cb4ef950f730ccf2d9ad2a46812d72d308ad4fe2627214b8d8634cab3e5df8973cad86c61c385c155fd58855655a30248c0f2ab55f898ef5c0be7a444a072982a05792d558980e96368e235f9fc976b8c35a89c071739195581543bc8ec6cbf5bafb12c9a789c57c534b5f93c8c927cfe4893af6193957812bb1ccfb386462e110ef44535f966ac691eb6227cb92c5ef7cd7a5a9cf166544c12f9eda731c44494b1738af9533efc337d4bf46d12d81d2a463d178362309545492a36db4719f2d641b4b0493dc708e32e381ce4fe3f93c3ea76671b59ed246dee53e314b106c0e4a465db4f3f0cf505628c3438ec2e291eafe29b133186110b9af877b44e6bdb4b4536a7bbc4b28157))))
(br 179
(br 125
(pk 8 38 0x5c1d0317d567d8ca14ef99d1a3b1d544e69538ef29a535386d9b3aafd0e473937ad9fea6b838e2369a6d33a145f4b1a63496bd80eaf19b5c95251cd68a0bb9ca4d19f87cda90e72bc86d227e01d64ce471d8f719544eaf2f694c369a5a6f5b111c9e869b65908a3127df1e5df8aca8d26abc6901defc501efce1a1c96596c578b970b524fc5104aa37d4928e389efc973566d6469089ee4966657529421d4a55165de658ca3da481dae118125a2922968325b9a9cea2f8f50977470d8aeb43ff7c755332a5f927)
(br 113
(pk 8 25 0x2beb61b1705fef7aca8c0c9a4e7cc748c71c1c2f96659224db58b442f6926bb5e41b831632cd79b4336c7a479b7930186d08175b1848e4bd5807b0b9ea34172d7c8e27bf12ebd2f7415af68a48ed3e6d21b24a6a1084445c833b05f24fa9cb6decc1879b52336275ea0c9497339ac74ed03918c397022b8da0ebf339f30497fd74885e1bc24d8f65ff881278b6938c447b439b01d18db7a811dd704fae1d8d7959b6d3d4d281589181bcae4352c497954e8f76d360889ea70ef5cd71d2bc35398112db648ae3acc9a816f59)
(pk 9 29 0x2146c8c27e6945082a5bc4f155a586fd36c2ecf8a65f469226467460716c44d2120d4f7253df4707f6de2f2070b9da5a74b6b22cabcbf524b25965cc0b5c2982ea8cb19b6d72dad14d5c967b87b1a4b02508387e07f203a5a507794af1ec691debc171903934617a884971abbbc701fdf3d5565a4cd54c940a0cad94cd26c9da7e1e99c1d144a5e70b8d8d79636cd72de38fcb4ed78aac715325473c92aac0e17193394c77fc4a4f98d411cecd7114a2d32c35039de836d0a27e8f634ab9bcb5643c3b657790d87faf5891dae3dc94b4e935a2a89ea7c3378ebc5fb6bd623dcb28a8c976a811299f25170240565c0717a882e59bb9510bfbe2fa1474695ded96fc80ef2353cad0f92273c712909a4f7eac7bf972ccb1ee00697349aa63c771558f747bca1c41d684a2e088146c65d71e83c02b24fb7ba9c7ad7917082401b69227bd446d12e51e96bf0c28a0ce634838c86ca69b6a35c5dbe4bc8237e1b50a95eb364db3)))
(br 164
(pk 9 29 0x1620383db539505534cf11254f7408fc537f38e78846ee4a7881fc9947e7f5a4bb123925bbf1ff3625af6e4675423bf1f85c6707119cbc9ea521711ddd222c85c0f6c110acb05d4c6bddc7e76cd32eb474797f5e8ebc7660e73d348e594de400d22cc74bfb72a1fd52540aac999e3e5d2b78691a43e6da7a96bdf4d1fb8f6c8e4b5c7ba557e81293faf4e5559b731579707e2f3aab486ced69e1f5b13fb794bc2096b99eccda3b12e514495d79ce1cfbc8a3fc95fcb055efaaca4e3a1cb47eca847a86c1b5912a13bc92b12999e763a77aaada3558fc92b47adfa1d949e27258844f7bdfc4b16bc88d9ab23174135d02de29f8e3bfc8de9523338df6d6242552740807ab27df92c532ab6332792f0906e0a0442b63ea66f1cd283af4d92de24a8d9bcf55b5e89d56b25b0aba9af0b949c9a4942592397f953cc087f0896b88eca79e2933bf1c99c38fe9305e3926d92aea2594c3976816b824e23b49ca08d027f729b2ca5772ecbad743844ea925a66f1c715bcade5b32ad9023671723a5a7e1f8251476953326a1fef3a9e52f2bdf27ff)
(br 151
(pk 0 0 0x0)
(br 173
(pk 9 29 0x5881dae2786c769608aac5a9b0b89eaa4b52d142f7c02a586daf42912f64b029f0d5435789a43695071d5abdf922373e6e02284d2f7c1cf4d1ca12e54e73cf2964a1b0c23a696b0bfeb4dc357897b1ee3d8a1c8d3d49bde2afc1de1348960f942e025fd95e3a51fdad0a496a0475376bff92c1a99b435f3386d4e03db3c96a4b1951093ccdc0b74d6ca1ed525c96bba8d157398225037060e3a96717fbdf46b781e92ba0799ff65305e9658914056bc22178c36f651a649683956d912ef7ffc7f8c21d620a73bd2f14b25ddf26c48fbe1b1705d9ebf33a49f64de5c79cb8deae351f6ff26c752556175a86aeb6c102ead3f367167a09ea3364b9ed18af7c6fff72418d41aeea494e235cf2c940eff01dde5a37c382f7e4569248d427a5ab82e0bca9be4417f7dfc070f19ed9025fbab5d4edd7beb0f6dee71d1ecf545bd59)
(br 125
(pk 8 22 0x249a2577beb25d67b4f5fa29fd02333248b7b9c7490bcefa04ba3d2f6a41ce2923b445ba9524b35fbc74d0f7ca34b4ce844b689d50a6e661778e7367b5dfb4a8e605a4427e489e508d1432cd65dca1c824d16996593340a48847a221af397b6b85ef11ea90e4d2f16567e599a6a4ef70a8696633958232b332c899c2e7459344f4a6496695678d8cfb9409fc742e7ccb52f2ec5f2ea6b5de38fcd71b6f)
(pk 9 28 0x596f5594b3687390387f3949672a0d97c6f0a89249f1667a8be0a94cb02a97bec64d61ca1e5495071a8e52c353ec9b358c9e882b24f2e90884d6325d4b397886a3f5f8e7362cc3936bd8de95789d01c85f79f65ec7e5a1e3315dbd13e53c1ef0bdf29908b8e52ccc936a426baa66321a94b5cbd83896cd7a3f594526d7e5ac11987bc2f1defbc9ad34778132ce6fda27d7e53d569a957841ef7c5c92ce533f6154392484150d5eb26d6a9a3d5a04ae8de76440701c97f11f677a445f9a6715ca8b317e27de38667dcd3be7ab3d02f6a0faca647b4d0dbd7e44db4f1967d266e18da8ae53dac07789f6530d99d68a65fac6546a6f05c9b4d78ef3fb199d1ea52ab40a3dbda92cd9ad349b33854321b26c4d8b9e80abccd03a59acde3a61934cd93c9a30d5cccdd9baaccdb799c66155975)))))))
(br 145
(br 101
(pk 8 32 0x9e05e6c763acc21cdac99de4352b809964dca25733817e4357be3debe4c3483bdf65d0a6746ad05467a25ec1864e084e68762885c159519bbeff1f89ab20772579dfc622585c640b0b82e5af257421abc49bf6257aafa8cdb3d1109d6252178e4f1fbf8cfd65ecf5a59887d430bf697baad77788cbc9d3c562e40316a56a91844462103bc918cdb330c9bdf1288b27c5ec2c3b4d8e82a65fc44f1f9c75bbff5c66ba05c9db)
(br 175
(pk 5 18 0x1ffcd61afd58a0bc9a44f38e8533a347eb6aad723)
(br 171
(pk 6 17 0x1cfccedd9b0b9645ed75af705de9c56233dee16debdf2bac4a40319c689e3dc955b4b3fb4def949ac7b99a1)
(pk 9 35 0x10a901c940b930434ffe82d7bccb1e894cbf6779fd9884fcff30c0c3ff266b570f566a421072c97b18bd6fda547e7d85dba83ab4088519efbcbd6dd41908d46602d9b5f2cd61abd6dee323fcf4882566f3fe46b4168b93408a2fdbc86acf3fc8e0b384acc8cae521700c1f83919fd45f55bca4464cebb7a1301c4f014efa44da96322686c4cf01d086a95130af7e1780e2e732505edcb74d89e5ba90985c857b40eb9ae7b5097b0b163af7885efe03ff8ee1083bdab0ad4d652b16bccef2b755a45e2469bbf63d4aae877c5c960490de89e5a9b8399d643b80fff05fea0e16f5aadf7a0b3d4e02c1fcb74078768a062708b822efbf63d4a969035d0d4ff7a131e9df32693689e2552133bb3fa5abfca6141ebf44a9cd9b66876881cbda5bd17cd66d338f5029a52b10a8a47f8af7907144ef80eaecd023f7edeb4a8cd744bff09ab975084c6a9119ad10b4caf3be96950bc7bbc86a8c8123520588d08077a3b099af1343631a19ac484031ee08c1133f8fcbae482052cc1d237a2886a5edeb3691931dca73f208fcc9ca682a48aedb))))
(br 155
(pk 8 26 0x1066ba559b35c9ea6811dcde2999ce9564e7dc7bc8f429d5a388371bf2bac513f7a4d4fb79348ec4e67188be6f2629a0d744ba66b14d19c8a63296465db62d813065863ef95ed30eeb92aba323fd426af4a94defa1cdad12ed4f7acc00c16f1132ecde5d3b88273624f0f5b70c42c3bb3525b4a89bdec4f291d27133a30704ae32cce3d5b02499ef9d0eb902273cb40d56f7df79b5bacc9a96cc447691c4de771d86a27ac9622c40e81d7eb99bdf4b1bda4823a596b9d4cdefaadb459bd1355719a91b)
(br 115
(pk 8 32 0x10416530c2f08ea58f7c1c223ba0db92d384532892ca5d4af6c3aab321dcf80ea8bb498713a478d2de9e23b94199f4ad30aecd6d025ece5a7b5d641d659651a4a4cd6d32f67698896a87494ea4bd32ba284ff69111f4f792999ce4dfe214f3293b6b4f2362545cf198d4ba3457e0967b4f65d02a738cb08b5d04cae4d3b10be7467ab0c55c915d0672d077e5aa62ad9ca91c352aca76c11186335b0c15f378eccfd44483d3c3bf7bc2ca3bb896dde6bd7f623e7ef862af14bf097f69b8973af7cce57cb55a1462470d56d64471b8f115043b5655a29318976da0c971a4a25c6a451b6b9ca3)
(pk 8 27 0x8b5453664a598f2e8450524de39299323b74ce1cceb1a2aefea8c824bf9123dc968671ef4b4f2d69a9a4857f2ac634ce5929932552924b2278f48ed10dee24c4f147e74253a755fb4c965326a4bff219b3a1d8a4d9e7c339daed3c629a0b6e929c9bda6672d0723c6a191b11c9a39c54a8de0b476edf812cbb8907c8f54e3f6bca4bdac4b125874a986c47bf4b781e28e26fb725944a89f80e6f751159aeb18bf64b8611d17c64366f3ab2ef4c78a3154e5779379d4ceb142aadaf0a62a66af27508a9bc2185fb0d8fe68deb24c3aba478eaa6d7bc938f4965e5049c36071f9bf3c4b37df9d40e093edfb190db75a6712929d53df32e4eb6d8472c41c076f01d5c96ba9b8dfe4350ea99541c269ebcaad3f7b189149db4d6b9ca3))))))))))
(br 114
(br 134
(br 151
(br 171
(pk 6 23 0xb5fc9c3e2d14052f70bdfea31bb5a60be5450951dac17667e19c7ed2073e238d99fb72147c16b6b569)
(br 135
(pk 8 21 0x1a42e4c7678b31e92c76b21b0b20583241b33f2349748e4926cfe367e870bc92693367cb29a561359c9349046c748e49736f74385eeaf7785ea11e48fed825d28843666482b92a685164ea02f6bc21df123b8d6901091cf363686b923d2494466618b2b75c0d994b6932c046d9a62597657f6993649138af0b367b8915d251d2d3316ebbc52c2b1e86fe853696b1295e854b330bac8e64890afac91cfe85d01b60da84cb5c7a911d99a029a852c8be4c736bb8cd2126e9fc80b6b36255938c5e968fad8877bbc2098a16c947ff)
(br 170
(pk 7 28 0x855d8ecd25ed895aa441b5ad34d4782c15c9179fccf1cf8fd0e094091ef118fd404f1c6d2b979ff6cc8b7249e0fd0240c93248cb0bd6e5ec1f99fa8513cba095709857f484918f06ed534624b09e561795ed86d3d4ad2f5b1fa489e00d6f51798a2113ca17)
(pk 9 30 0x36578f4d2484d64a048447a5585b4c89527f665bb8b55e0c3f7977f08e8ffba20695ac5a6b13c4dbabba987357db0628a65bab21034d63e14dd4d8b6a64b340fbd63d1d42a456caf31899afc8b826af7b8517474b1ac8f03714e3869427ed65a171afc4424f22bbe369d04d909356eac25ae753c366b18a27eda099795aa048ff4d32294ccae88f40c28cc1f5f51e90b4cdd5d1d2bb3e47be8eb3f144cfb2bd0abb269f9eb967f11f060612be5a13bedd2d18885991ff18f1366ca0aaf9a50e09379d08fc2b2baec71d0242b5e21e856a7f84811dadc7ef12d09f31204eb82dd9106b4ba62364dc4caf3edeb25ce18c4cc27e30431417de7da5ac2174895e27f4dd7d2bd3704bef25cfb48a3ce84c7a2d9b82d225792e31cf91f0a4dc57c78e9ea7d3d11f25f4167609135667f3530771e4a319a1c32139c52db664131cde3a504a3cda3b25d341b41a10255e219123d4c74fb6cca148fbbbcb58538547d1c1ad28963c322b53c6df792e2d254897b41818372f7b2412d048c47667ba70c1ea539ddc0c295086b4a2e3321358c412cf8646e58b49284995e5dd9f2bc4d04b4eada1485471763b5759ff))))
(br 165
(br 136
(pk 7 30 0x1f87f142b2d38e295ddb96ee647da4eb3eeb91f53c5da3f562be3c5bcbd9770c6bbb81646faf98a7e9e5be98b7c7624f1c179b1c7213fbd1ae8f85918242b692d2f705263edec387e8a85554d03b050f91602190389a02423a663a47d554561e3b056e189ab8cdf6be22fd2781f398acb4d65905b12afc9)
(br 111
(pk 9 35 0x69d3cce5a3974749f6809353f0c8c4730ce42684b2e68fc911e69afe123ef508ef6dc71c8cfc6b9b4d2e680fd719829eab75ebeb360bf1c922f25e762ec2f7fb12f6b8d7766d350a9280bd6b5521fa45bc6f036de0f85ebd369a4fda78df0114ff82cd3edc538282fd7b8ec24c1460a4d992394cb230c9a9f865d236bb9a6a02d3cb78f9a79d1d91fc4ad63c47ca56f2ca6072ec76378bcf1c1226375f02f09149a5cc73911b44f0569e57cece1ab87332091dabe8b07c8cae8083b0b492e99c8c8e171d5a95dc60fc78dacb8eda78ea691c2e7a91afab8d5f05dba3e4f0cdf432863e17b127aed4fada0bfc737836f1cfcf1e2c80cb76bdd893685e8b149f97b48bfc166907dcce3cd8ec428f396247f243871e5bb3a2c8d2477511c3572be0702cc909f78c1f2345aac2e4f0279923784d3f56a72531da4974cc2e4d48e74e7916464791dc6cdde9254d50c159cc899611b7accdbaf2424604db2363b4dd7595e851b2cedd7929e21e3fd9c3099eae3278662c4297374e632e3075dc321d7c756130993c337a46dd37aaaac759b71a98367781d9b1d2667242aa9a2e19e58c8646dbad734fd1bd9eb7572b)
(pk 8 29 0xbb3d59778e7edee97b4f6785d3501551b2935edc1e3b22da45216473313c2f0fc420e4d91c76172c89eaab711aa9643c80cd259cc379b25bc8c86d983f8b22d09b42e52b4ff0b921f9ea5255b7232993525da791fc15a60b079f366c050bc8e17bd1fb2f4caeedd1b3ec2e3aaae34d378f58b2b0bb3f3f309a9090ff71d829491c2ed10c3b7369fe316692e62783275b4c1ffa15da91fd3c765926dc69b1e01e4b4d346d779164f69eb76b8deb22691ca6e34bd2c3ed73492e4adda79bc2f3f2dea954b45cff176df9e0bc7861bfc8f17bd2085e34e88bb3b4052f35dcccf779b47e34c933734ac736b8eaaa3d013bd5f33188ec1f1762b67c95eb456e360ba957)))
(br 102
(pk 9 28 0x12838e8be8f4b09a3cb4c6964bfa6752f482e129ed4d92ccb47f04fc79f64b3afaa4523ace330cf1ea5947acfa698c62ab53268ae941d04fad742293f07cc8c67d8ab5211f97475241f6b01c95e3bd917d2c51411d9ca3c4c20e2f9ad2ce5f51e67528e4645479491d24ba0cc52ec94ba811f959698c8c742e0ff19f43afb1eca9a46b52383f0103e5a63489cd9b698ad012483e91049748e68fc3c4907bbdd18249a8fc3408eb2a2b30c5eab54d07a903c168b9b3360fcf2107ea878efe0cfd10b38e91c26660e3328c54299b0f6d4091aaac885a25a590baa9fcf5056fe3390965cc1ed1460b98ce38c96a0964ec7326079ca91fd98975cda6255f18a5a5297885d0a531eb319d53199dc64633470b32c3c735713dd5624ec8f3b27c566d04f83c4c1f65e689a1e1472e7e218b246b23fa4048c46e3b5cb470199a1f2c582b32859ace59e8ab507a940504ce4629fa45470147e425943)
(br 53
(pk 9 28 0x22c213d2168cb71aacbb299a23f1b305cd96fd1ea8d348e0d8b917940be591734bb1eface32ccdc7d97fb455710c910f2d258cfa476668c78b232520f1083a2c077917429cd5159c17d112a98a68cc62cb90f22e0e7d8250a2f9c8cee910b593465052cd685e312da9773d9573945a38b24c20e1725992d33fa19248068a2d8b15d8d9f25b901d18cd1d6a0f429ada27f9bd2502b3030f532925942b5c56878f228daafa15a9c91be9163ccdc59ac331f43b446c985996458b22a538c3cc69232668f5d14c661ffd3fced4fae4431e465d3f31b4d07ea58d148e7f8aca4979497f4ce2c1e2903bfd14c6475700b8732fdfb2410f4324c6d1e5d7ed151f978e41fc5b2af5146c1e428f172dcc60b339ac578f4145917fe338a4b46948145ac9fe320f92e65ead4a5024735a48943e2166f8c0f46672d4d657232940977e816b2338a7d8f43)
(br 88
(pk 8 25 0x8caaa6f4aaca578b955a7e7c0b8f8981c7667a14d176da3f68fbdfa17c3cbd0dff884fc3f07d1f5e95e690bc56cb164d3347da7add0272378d76ea5f469e577a7d4733d088b7ec6d7a7e25fd212bd6e5dbd65a850b8f7fc6b5452ca43cff0b32a3e33531e108031b3326fe1bc1b8b7ac4d029a66fe8f4bcdaaa0f5904cbb2e81d99acaf17d0a820bfac852c07738843c177ed9e85682abe6f1a598d7025201dfd764b0fff2059eb545a68ea590d50a2147d221579598dfd035d657b27c5f358c716729baee82cfa59185dffa14626b23267a4ad6afa0ff641fb578bd58f00e428f5dbeaeb4b17c57a17fd1c8b379cda7a064626f64948e9aaa4237b333c0347addae6d5957)
(br 74
(pk 9 23 0xaefe913209230032bb990c8facad4c6191b5fd99ffae23478dacc1eb552ca08530f664ccde3b70f68ff8442652cbe8ec36af1629332981cb22f0da646d7f82c6c869a46b57226c5e8da119ea598eb8c1ef0b9b2e423160a3ea7a918a53677827e97a0cb982d49a5f5ae9ec4ddbbc31e1f814cba19644d7d212c83dfdbc37bf8fffc3f179f4fb9e410f9f74c4c956a3d5995eaa63234f6239a474796e4ab22f607b9977bf8fca5772c9bffd5c3490f3caf858fefcc7e67ad48c74b29457c019a5fc1ecf4dc7e585354073f18c99bcaa0f039982d7a78ede3794ff8c67efe33d764323b415d79cda4ad77f9a5f1f2a8f53f21f842bef73865ed5413d453e3b3e0b04a447f4abb9b47f6f703b369ed7a0b21417315d0c633f09f1fcda1bc6ffd647f1298c592dfaf53347e2c7d33572385cb4637d211b4f6254d9ffae45e5c7faaf1ca4deee65921bc20977853fe8fb8ca6170147e2f3d)
(pk 9 30 0x4aff66671c8d9748a1b3a78999e8cd4c679245b19221e9a379f4af59467d23459cc1d0a255ed50144fd9d25cd97489de574705684e4aefa26c1d17c62a9f52c91a6bfcda7aaee7d2c9fa2c80ce63b2ae12213315dfcc6469a67428862885645e729059c754a62f1fcda2d328f3b2462fa0649647a9fd99f31a6d4a2bd32e1e3fe9e579de1165769788443fe630ccfe962965f5e5e14583e3e65c4ae3784bb28a9117e3e5248fea50c593b1767f5723c5e3322e481d013596514bdb501c3c8cc6e3207e9022cef734b285817920b3fbfde14249433dc198a8b26cb2073494976cb9286c86ca0b09169ecfa57ae3078240d87e0f5eb983bd957dc6bb7ede3837033ec09963b2483e3a727da5af43392e63d7fcff205cfe902c60f5a9900ecccefdb8de3a5824e5948477343ff080eaf198cd297c7ac5a146d255938c645e1cc8ce594052bd0a2fa02b54b0f9ff16597d4094af44a0feb82ec66f1ea3d57c2e2f198362e4745bc94d0ae317ced5c2132d72386ca69a33651d4f6f2534d165ea722e2390317578be460b9990b2839161917809e246075205de9ae26a678c536a0bb1c503d6a597d2143cd93)))))))
(br 154
(br 123
(pk 8 33 0x1a6ae3a77b3b4cec63b3ed5f0d84412074578a698945b7aa592180e84af87c1ab680ed2ca55b305897fc0fa299a9c859416ffb621bd03ae655db365c69165efd9e1b34955bc76a74d31a586a8aff049663c8a22a6e5733283825041ef6965970581f3f1c732ea79ade07db41eb96ddacf15b20b329b8c1e8f35e78c4c5ff061b3cfcdec6778de76f311c28b6d7af6bc768a047597538eca2e7a698dc60f7f954e67e070d)
(br 165
(br 140
(pk 9 37 0x47b2873ca8e10bd6eb0815e266426cb7453fa24c1073d61f26dd6412f85f5a26eeca332a2a38ec91beb74e73645f4b88fc63eeac38e46e6bacd922814bab77fbc5ba72072d2497c9723aac1e55233a2d6647f8d04844cd437e8861fdee57bf6e6dd217bfcb0d1f3ede117ce7235d6dd09be51f8be5aab1da9b759e17814ef2badcd91951f2bc782c2f1dadcb29273cb3683ccb048f9a72069d10d99943e259ffd24bc47554cab41f55be838732cbec970a8e1da590ce747c0570eee3323ceb367780e85f5ef00a3ec8efa72fd8e80ea62c3ab2ac7dddc6c15bc06cd07974e4748cdab741036a81a7e42fa6f2bb8e9c5a34eb85e809c9b5e2d3c1a0f90b36bf23f548ade368e6e45b355c0717e9dc61ce29bc3f3deaf561f9cdae3b0480a8fabebf430ae6f53fa0c31f8e6da5704c97859b57daebf1de58b)
(br 124
(pk 4 12 0xe3e30733c5b2e731d2b70d48e968f23)
(br 135
(pk 6 16 0x1ea363f8a36ab9141dae391b9617c0eb57a396f1cebaca9207dfe749137cd0ebaa4115c1c9b55a68979139c7efc72b8edaebf7d432146d1fe3)
(pk 9 32 0xe7f55efdc7bfcde3f53b2e4d8fb850d5d633b64ff92779955c8f0925c338d4be2891e8510aa77895c85342f5ba3e3f07ceb493649bfd9c323e7c3545553473ca6f5bbfde2423f07d259cb32c47a1473ca57bfc741247f885e47ab8fc8f6f0d33ebe927ed69365d3925dce339f61a964aebf17eadba07410bd65378d67e0f7f96459921a49092107c073ec1f5796ab301a0bd65fb12573482595015b9bc1f29aa558d4b518ae8e23ceb2d4119c1e35036ac8fc6071efd6132b38ed4eab738f57cfb07d24516eb8c979723d681a9b23d5ce329964e1b7424735d390e657a49c6b411bb86bc6a91d4f0d99e01cb7cba371c5245a4bd730e3fdd738d1c1662420e7965c70af5d9f3bf3050bbd71817225f9f8463e2c8fd056a023b0161c06d051447556e3366fe3c36663b2103e51f32edc3071df9d6fda148e8f299de53d01cf57538fab73ec36426905b8eafb8d890d7bf8fcf0369c0e3f3ee6c73c55265d0add41584766917dbdd4e71fd39aee47091973f4d32b381d14768fa9d010f85d86c943))))
(br 81
(pk 9 32 0x7d1fb33ef33f924e716cc2f8d881fdfd3f3becfdffa897bbcc2c9b1cd1f433f69bbeaea512b38b2af29a14ff7859834a6dd2ab39de2bacb50a720f909f64d8e46d35febfb3395f1e256b03518ff8b3999caf0591838cc3c3cc8f2fb4d06a7ca7b75ba4af05f79bed165a854dfd83c9b0386ea81f1a80daa91415bbc534ba37b9328d5243612b7a085ecf9ca456e734d4978b347c1f211cfe9b437a3390f3ec58cdfe258f15ef18b4d22a33394cca571f83e0b33dbc731cf059265db247b59019abfaa2dded4d0bc1fab0af319c0faa1a86cfe5736afc86398ba79610cb15e25abd662cb5510e6f32590d9c9b4283e2cf896d522b283ebd8f25fd2ed1c2307a6901090da141f78d5e3095c71645d53f82d9e4601d186916fd026f3376e550f38dac074280f56cc36a55d094f37ecb4a79ac9b43fe368d9c63512a2d6e7ab5ccc1a813580eda6ec8957c4865d0d48b1b3907ac8b28e1b43e71c57ffd3d)
(pk 9 36 0x117540fe29ad73b4e6b738e591d333c7ca81539342ca57a6d0aecc8e811d677ca63d339368519aca9d37fcaa479255429ca186a2c8d88e8403ab99c76a72186a1b78a4a1534843e4d07c3c07219106a7ac3de91bea9377981dfe07deb286ca48518c4a37fa28758c341fa9d9f006917faa04efb4c0ed73b5ed6e949744a7aae4d94c74fd8d91cce2bbcc8c1a0f22d0fe81f03e8e533d54ea8abeaa26d54c2ab2d634dcff3d36916ae55a7c6746bd19fe9c9fe6329b3428a73f0f0b2364b477d393f32991a141ee719e3c0f1a9fe1611c557c347fa50db3eca3aab2cda9ba44619da677b62cba531ea69fe4b7329aab322d6aac16550d1ce3c398b6b2306d641f9b9be86de9543cab85fd865c95bc7e467846aca80956af372991d8cd50e142aa9ce1d9cfa747c177e3386d7eb705966b147a4645cbaa9de330d0486a5753916e60fa2e3))))
(br 166
(br 135
(br 176
(pk 8 22 0x27c9451f8e63fff09f24efaadfeb252ca7d439f07cc64613c7d27a35d19b910565a66f3907cc6a89194976d4ca5d0b97b719cd6a4e6ebfc598fb8ce5fb6b1fcfd9d26cf4d12e99d033eb597c425f5ff5399faaceffd2b8ff527ff5eb28c724661f0ef8c55627654927af66e9acb23f5eb2ad5563a67d11fe62a47bd938c501872c6ff1718d3740c849b3d3e92564cdbcc903332121a699d6a3ae6a4c7d6e8fc3f0fb2a4becde37b387d27a2ee83f1f03e46e419427a5a931c8b887fc2789b307)
(br 185
(pk 7 32 0x1e90d74ad9f9df7933a0c7a52bd2607e15bab51ee1fe78e9137f4e3cf9f74c5f0dff5241ce37226d99249b808e9eb4738ea8325721fa7f1d4d591543e928c326646c6135b793317da63123938e3b63301c24c625732139d2722f91c748c0e59ff)
(br 194
(pk 8 30 0x77c628be937cb04f9daf69c6d6f597668f8e111eedd061cb21936a71f93511eeac2113d2967a822eddded0f6d7e877e592d198d6af6a174c3d533f735243d6ba7349f4835d3fb7b48cce8473572824d5ed5a90a494cbeab3e92dc9367e67ac5d05253486670704e196b54d338f7f4a6eab1e884e53746f1d0a4c46967439e5a388f85d749b189ce537b59504e6b571939fe92b525cd05c989c8ecc3d2f60391a13ff4f1d88d36ca65924b7ef8d34072671a2bfe1439aaf448bdb)
(br 221
(pk 8 31 0x7f8261f18af4ff429ae32d81d7717dfb415a844bb2427948e527fb315c86e55471ff9384dfe9b0947c09216309c5cfe1fa060f992ea6a5eaafb3c35841858ced0f5ce967d07ce51cc93e3ea5daac7c7dff825ac047b85e707cc7243c76747c487d5480e3282fe139351d6c5c723dfd9bdd244e6b7ed01186b7943fbd730641f69a7b039fd7a528085ced7a59f17c327a5d555ab99ce72af91dfb71d58e64da4b75c68f8444da4a9460e668ec621266433f8fa120e46de5f5399fc97fe1fc10fe9cef1fc45016b8ff7f8f8c6de71de9496ead2439aa98d24fed44da3cf)
(pk 8 27 0x6f7f8a3f9f90cce3b1891b5c86db3e7685d4e03b5fda5b6d719eb539da4d85ddf0b2876bf411165fffccc0bc51fad58c4572a43fcb78e8f1f688ec6257345fc33ba5cd52c8c8fc53e83ece23979fb558b83f558c48fe95d013f9f4469c9b9cb8e0bde83f21d15229661e919f565da038ca5f0482d120cb630e65a3b988f288e2139db1d3199c91f6324e1f8faff3b59f418396ab72c981f460bde9f5bcff5d3304dcd4b29fb7f269c73392aa3999b196e3e0c525cc9c737d5925e6725e0e5913a387e4bc8dbc7db39da171bff6a71ca9493eb18b31f0c6a998ce4326c59961747cf05cf5fa4a7aaa0c07d122f8f6ac3d3750ab213c1c3d66379336846fff41dfd5705c8f557a0b9bf285ed189c93e939ef77)))))
(br 136
(pk 9 36 0x71bf8c9ad51790d4b4513f1ee5d1d9cd0e27a9c9b15b361fa2a935c2c6b7f0626423023fa5ee43591a7b7b65eb638fa65d3940b12830451f15c532f5f4b55856fe4d87c528ab63f93cbb011fd98563f0fd4e7a87c7d506d4325de29748d0272b3f442256eb39205a4ada6964231e295b8fe5bc52799b2b3f51371e0f9651f0ae1d6d6ad3dc67554348acefbda39d1a04fe1353f4115d14b309c7a140e63aa8a69c11596f1ccbb30513c80de4fe2d99734b04f85e50dc47c7adb04858e9ada69ec8de39544ce3886d9c801ac9f8fe0e6bc540467a134edb12663359312a4747dcf138b6e5b03b052c9499fe3bccb0fc3fb79b3c7336161373ca679e15b04fd3c7324572aa075b99ad4b222099650a1678f5f17d3db3cfe466b8f3c70882dbc42cf1b833cdeb965b84d711784cbb8df6718dc71d6e07550884bcacd48a0733c145ded845165e78eb74bdcd0e0896fea1411aa6bac9f88eb71c74394fceb6531e1e84e5e671d14c7aa82d9f19dccc87e6e38a29797b05aa86435c14019cd9f7a63e2105aa9e2ccb20dca29626d0547dfcac3f2c9bcf32d1f81bd)
(br 141
(br 125
(pk 8 23 0x1093353208b31d9a4277d3da5e5333930e8381f688eae8bb19312cfc4fd87e4f0a137ec75e2cf6b1e2fe7ec9f9085fe1cf86956e4e56c49c71fe2a02091af3c1f3fa96a1d0a571b84b5f19ab19cfe26cfaee3b0c280bc42e852d6f344225d4dc4d19fb13cb06e46e434f8a4ce47ec49bc1f679689ed85ee3e7f538feae35a367a4976624ff143aa47f0b94825259ec4c09025d6f2a2a74234b3c4cd67ab7bbc209312def026f1b837b71e1025d93ad78a15e4f25d8c59f7b574ed16b90ed5a699c4a8432cc8cf019fcf53357cb475ef69a674bc37260bcb63)
(pk 9 29 0x1a44e3c75ba47ddc32e734a1cfabd6cdbcb3d897e71ea9c22a88fcb5e031fb633d3247e31c5358cf5501089551aa223b6f589e2e420ccec799c3de1c84de9a07791ead84dbf381d985621b67aad4b7a78fbafb365bf98a19a893136679e0cb79f84cdeb4b7543fa2a31717464cc9a87f5a0bbb6ab12b52ace77ec5f19723a9b8ce3126b2c3be4f7b25a6af27a339353f1307a1d26646a2323cc96e4d0826e63ddbaca39cb5dc87092df3c21cf7006d057f3d57d4f9bc20965d6e56afa29c74953a6d8d491e6883262e7425a17dcbca6e0b9e8bbe213e0207130645cce74170828e9eb278849bc9cecc327681cba6626019ac22946b319da427d899391eb74099d4e27b2915bd3d8fc85340e09544e6f11a498dd1f0c6e40e769ade20dd77398dbfb8f23d2fd647ae92e49fb31b30fe1169359e9fbaa1e98d549c734946349291b469ccade23db44f2f13c47b486e27a3eca5d1e9bdeb26d9b5523b69a1f))
(br 101
(pk 7 37 0x1ff9b13d8c951f39dba4282271360ba6c129781c23b13851ff6318a3e7d93299cecf93533a6a5a090992151cffe302ee366de92789ced2accb74abafb2a023b338c5352f213783e83546346027c2e6594863c6319479a47e5f0a58c2ee3653783e468f21649f5d064a5558c6a5a6b0396422b66d)
(br 151
(pk 7 40 0xfeb578991ffd63b3b48ef2d30f4be851882e40b459b049ded05ff5abc58c2ef1d5f0063b137ffd70c46e97a022795cc96beb18d764d4bb97d950ab46918cb161ff5d479ad6cd7113696a32850c8ba3cba6b34ed93526fdec3f42665955)
(pk 9 29 0x7db60b0fa291d6e812d25b74ba184aedb3d776b968ed592f528d68c854779671f42b57d7af52ec4f1f81f8aa7673e6720e35fe81f7d4122932db6463bc623aa4b5b0b7c656725978a2888f48d546a01f79b6813e69ed9cda3f6911e2636c55523b647ca137d6639bbcfa5eaab3a2a911b78a55c02d9f6e284ffa1a91adda2a740964596f553b4d34c842be88e6fe8a3d2ee1cdff44fb26de51e8f90e79024c42e3b49747d2a86a9b975ed21399fe7c387a96728f544bbc61fea8bed34b3918b29099c74ba8cca4da2c047a9e20b9c8e59e7902e3a6e3b32f084f46a3d49b99deaf99eae0d4d3fc628d12399eaa3521da5998cb8ed53472c481d3b4f5fd02676b8fb587e8b7748847bfb69a6876fd2140e58e4cda18a3fac35f3c47af0a0513ea733a6eea6e39b33239571e27abbfe1a7999da5a2fbe956025d5b8259ee63bc2c9b3c629571247a133ce03086aab885188dc73bea5356a4f0dd27373fe3763))))))
(br 170
(br 156
(br 123
(pk 5 15 0xf8030f78827c576d1d1d9cf26d505af4438f23d56d995281ec627)
(br 145
(pk 8 20 0x3dca76f02e7ba9c3eb703e0fc44de29870fc3ff4f7e780fe7db044018f59f131eea8c917ef4aac7ade743daa2f43e6f7d0344bd37110fadc5b11198252812605e1fc140f8353608e6c67aa133a07c7649592483cdb189b857b83f91d4d03e56aa25cdc0a03c18ec961db35e292759df6792e1755aab3811cfa77f03ac3e91b6fa07d22f281a49df4d00cfe7b27b98cb68ccf3ae708fad9f73540c7a815f8e81f321d7f6e9df5e91a9ce55106aaad)
(pk 9 25 0xda5a939acdef58f4fe46cf9360883e675b3fd745deecdb125f87ad2fe1ff2f7a671df488accf2fd9c236edc65ef56e979a4f729fca1861a5091cfdaada2938ae77f4279a2d7bc5a13a19d1196bd63d3b49b29aa19e469b0591f9a17365025fe6dfc4f6af4e297784f14873eea94eec8aa4f2f29def1fd9d258c3d9435b252dc510d14f4767bfeb2b91ac747aa9c9b257b46bbdfa53c0a45344e5af105e49cad9b4986b3eded672fe5b7bbd67bcfe3a63252dc89365b1e1f92f139582287558f84c7a844cdc54d8fc566fbf045ef0bc3d549685e8faf4df4e08a9dde4bd5c2647996dbeaab39ef1e8df4e778f7ab9362702813e66e9e49e2266357c0196a0a4a1d544f97329bde41697b5d026c8f4ae7bcfb53a49d9a78ec8f67170d00d4bf4b4fe9a32caaa2b2307)))
(br 165
(br 136
(br 135
(pk 6 21 0x3f19bd708bc72b0494e8a2322f10ede64282265a0f8d2f1ca22b101b8e3cf5cf1ebf2496a71591aac76576b94e1ffa1935cae1c0fbea299c8cf38f856133fbd11ffb7e03e5)
(br 179
(pk 6 15 0x1979632f329c9bdb8380f0e45b56f3a3e671c75a885d7b72902e2961420d2b01f232491295fa6c218a0d07f2f0464eb9af4eca5383d36124d0681d6896b52b53fd)
(pk 9 24 0x2981a3f7b877f54f0ac6147c932c8f6d7492e338bdc8c6ea583d550a07a443e8f53c8a0f5faf47e0b37bfd47dba27230dff50accfa612f0b340ad4f5e80a29e3351def561221e8f2f61f2f51f496723efdbce4548a929c56bd09231e2dd5bbd90489c56e6a8f7ada6535848eab53d2feb9c2b4541236b9ae1f2ec762892fbf03e5dc9653c702a3ea757484bbb25dafd4e07ebeab0723e46af94ad3cc2ba2db808e5caf5d895396e3706e3391822859b0fa2a1cb4cdda834fc095b866d42c5fdeade3c7615b491ea4764678a808cf7ea71d90f919b23b34fd0ac4da5e64f306919b2698f8bb78f94220919299777a5ed35515f906a975013cc0f1b87f4e1fc502c340b525399fe92f2aba43cc22ec8c353813891e616b7034acb4fb4d1d98f4103c8d1eba5ba2a11db281ed3241129058ed6e420f2ac11fb9ed185da5c0f26d1d4eab65070d67f5f08c1b9e116505df9245de58f2d41e0787c168f03e4f8e2fe5a0fd2f4fb14110f9c86eca0d33d23246b974341f47c8514e5e606c79accf2287cb55412870733bdceb)))
(br 106
(pk 9 28 0x1fb51e68ac4b29a431bd3ac8da78324f42277d1d85e9203f6e4652923f13c370f37bfc678249e3f0d00f87bb28a79b4dfebf1dbd947792fc9b6e0f0dc1a56214adfe0722b5c342b0f03cd61b836688525c309df7adfe33041bcd06aec78697e4b49924f3ab22b12174356a618ec6fd3c0d0f1301d0be9e49c371e7940f3cdae9139de4bb4f3afcd91467b0f3b7139b43737afebef789ee446d1bc81cf74e348bde48c2491dd09eb4fce8e179817d3fecafd0e3def207ab217d97e73f515ee53282b74ef55145fe870be9f4bc055faacac9ec4f03c82abe6c9564068729de20f34f916b8ec5e07c9e0700e2f1f959914e052493d2f4503807325613dd95fb2eafbccf394e4069054555abe57c5e456d6501f6d2b1d8675c0d6f393de57e972289c62288ec4f55fd1e2a73796b13247ebf587b14476bea15eb89ebb8b)
(br 111
(pk 8 24 0x33cd273a6b5d94a5e504124bc0e278259edd0b138fc3f0f881dfb7b2edaf1d546f28a5bfc1f233485e12cf4b5aaf5559b69e6f088da2fc1404cb26c644f78eab2999f7095f1f7e3f9044dad3d8967aa9d9018693deda9a5369e679dbbc2192695eb3642a58bc17839018daec9bcac92f1c312780992648e3b235f537901aec26d76f1d5fbf0ec2b33f8f946245f1f8b2445f5531e158a63fc7364532dba7a8444c8cf1dbc761e2126967f8f1623bd1f7f42bca349771f0df7eafaadbcefa77a6a5838f98a5f480d7f9e7e26c0e3ec0a2f19bafa065df90d00910dbcbde48e19c9f1f6f99ba66937dd29f46194bbb210c94783e214f76e690cc7c2f5fe0a194066c866593725cd9470a3dba52d7ecbd7caf96e4f7bc65c57ba5aeef1f6a6f3)
(pk 8 27 0x11f96329155c7a689ecf069e6ff378fc449b0383c24669745553e267078681a8cd24d0fa08d6aa840d0475c0e4b7bc0d6f192ed07fc79b68167bc9c428cadcce6937919775c4f1e0eeae59212dac340d326f2d652ed0484981d5f42cb32184d6f2b0bf6465a4b53ff8981ede5d92de1bc79212e9cded792cba1c931f57c2f1f7e3b3613e52ec3427470110d13c0f3689f829bb2f338ec27ff927ff8e0251a441f2d78eff37b36f503576cb030ca9dfb1381e0afc474daac25a9d0309e5e791035c701f2c9079bc221b64ffa8dd7d968c369e78671d08981e1f66e68690d211d6671d8ada7b36cacf0cf27c7411e7560fa6936bfaabd8b))))
(br 135
(br 163
(pk 8 23 0x273492b4fde79b41f23e9b23feb7d7f81f494609f56fab5c049e64f6b03eba3bef2f5b3e512aa4e0c89ad56c9e9346307dfe697ad291bc90c324ee7169f4f44f3191b2e98139332d73183e46cf65cd6fdee91ad032507b39fe2b936f3b5c57278eb07a1c4be6d559e0fbe8391481cd21a3925fe0953a3e49cf00517e6c63aa26d9f14af9364c3dc9c67d3a455f1397019444d07c97d652326c768a544c357c226d439963e4f0259e112189d1417a91eaa990ed9b0ec9e4d926a9349cf4ab99d94ac72399852cb)
(pk 9 28 0xb82b678387a6ed309e5399efe0495a0bc6a8c4efbfc8d6b2c1bdfeabc4b5fe260fe6caa7a4a230d08c2f7ec4d5f96f481d1f36c509e8523e6d1f038af0eaf82e769b936b504a9c8e59682e4d05c82e0736ad53412ff53b54e92912587bfcb5055444a882e0e729b8f57604499cb3cd9654947da66b1daa92e1d0c03a34b06bd7ba1ff0a4da2a45e2462e262d073a348ac124e15ab28f417268fa0aa96b4c9c63138e7797bc63464d8c6ce9b81c120f3915155f491cf36e99c75fb4dc9723961569f7f3908bec949686ba1ef4a786819ca6e267d90fc7191ac4c3239aa530c2252a7967bc8a1225ff93877cd72c4a270892e312b9592f3ed379dd15de912995d0fc26ccffc10242269130725b78ba4b4d851a73389e71c3f7d84c1ca496dfe2453902659019a422cde7812cf37b5ca6d406cb088ace3a3e3ee5ef58dfa665ebe089e9ad0e3d59eafa6cce274307626d0cb5528f81a4bc596dd13d1fd))
(br 171
(pk 8 27 0x4f1e9e64f0dc1e4b6f1265b64a8bb4bb4709e577a5ac1bc1269daca1f1bcc41b83af4464d43427f881a635a06a510ac64706c386b63076d443c0f6b1ac6e8a9a8e4b6f5e90f049a1f1db5f1dbe92d037825d07192518bc5fc7f189366b13c1a22159243c23a89da27975173c947f65412f6768beb248dba4cec6f3022f33b41ebd6b17b9e1f0f569ed1b8c60f9bc56bf0dd2e6a10ac2bbf271bc3d259d68d010599c1f1381f3494075a13a6d0a528106bc50c9627b509e3584f92f37ec7f8765125adeaf118d2d19248cc4478101798afc44ef584309bd4e5757cf7b3e9227da896f33edda47ccb95a9ca757494bca48f93c342b176f490ad63747cd24a52861f64f21aad06fd9a502bd5faa2855ab74a1cc892a53623ad8f)
(br 198
(pk 6 27 0x40b2b3e0f53eb71d8c4ef976374349135967bccecd91e4f2589e7987c74b092e4c1b844f496c621cd09e43270b935ade9)
(br 180
(pk 8 25 0x47d054e04e1ca536a702604d95aa18fe4f09f143f7f898344f47c165380d97a54304895bc438a223590c1acd9df07ac26d7fad47657089ee10dfc4f2b0964f538dd256a6f26a437ed02577f94afdf4227f87c968a9b10ef4bd3794bc54e571e724d74b9a1b89b430d8f0ae913fdfc432b1da2fd32ad2d499ef2d49e7ff8a686118a49b49c06ab8392a9cd97a56129c4f82f36b861209309b18c44d41eff4394ee77207fedba412d45fee51f6b9daf6bec57251b84f131e83d68f36b01ffe278ad1659241e6ea5359b50e1103a6c3fbcc309b296bf2b93652079a1e81f3ce48f3f6a0a1c116b0fc9b3cd957f5f33c6e33d36fe1e9fccf77ca4e44c7f36b0712f110dd05ed2ba506d933e966cbf7350c3cc9e53a195cca22920f9b5ff1e1e93a1)
(pk 8 31 0xd66787b5d5c3702403059b5fe3ea07c910cf707a1b845ff9e6d48a3e93040fa4b365d8433d1b9588ef306ef799d081f172493c1b83f34475a5f9246f49433e182d2237bccfeff36a13fc8f7a10c6ed65a15c868e4bbd2b72d7957d221f168b93119e78903d2d7417b2b49433f86f94110e76e947e9f20fa486f33d36157d5640c5c269709ab94f8dd2e28210fb3e7bc9762456099613e086e3d55b281314b5c99e1a25c8974ce27a0843495385c373f9b33499b5fedd07d02f12d35a509da86b7d92edd5856a9babe27bd2968274111307a5ea620fe97cb9bd6e73a3843c2f2f6170986cb1fc9ebf538228e21c3d7607d85155d561bdae0d574a25cdfd)))))))
(br 174
(br 140
(br 136
(pk 9 27 0x58af5975ae6ca097a8c969787c0fc9459483a476e1f87c1a06c93360d0f16f16fc2ae2e4b497e1febadd14ac7d8fb70e5916bf03e56a649536c8a45593faf42c1f80b9b9a0a1a1b89e63b9837b7b605df91675559f3f99d079482e6f0189a9c261f290580a8ab7228dc8f6c0fc38e81a8bca45639e354b6a7764e18b39f09249e36d54fe1baf41f72f23ed6e470ac6e4c232f6adb5c627f7926ab22e9ca48a924f0986ec172a1165ae964ad305aae534db835167f5e84f8a2b2ddc31fd370fa5e29a70f52e494fe4b7654d4b189fd4e921bfa497930c0cb0c1a5a3883ca059596bca9c4f82492dcaca73c35c99513aed86e2b2fa93df784fc97d4c6ad989a0926538239c3cf2982d01df9c9a4d7091899c6e0dde2c71e4749aec839613b5496f)
(br 141
(pk 8 22 0x3c437c16539bc52534ba9b9183ee71e461b365a1787c8c229a5bd5206847db7db423f2943aad9524bda44b5348d05375578a51e2371e36d54e4857f0f9e83714f893268eb137a4ce00c1e7f2d25099e9750e279ca6f1f1545e59242e7479264b7f26ac49ce379e89e13c86484e081e269a7f0f84ce811f497f1f5a3be43fe3fb130e20cb2dca2ad3084d61c0d2de4b6db3)
(br 111
(pk 9 28 0x239988342cab55dc8d161bd981f4247657f33fe94cfa1767111bc1f9a311d128dae696fa7d6b3ff5d01458d7428c74661faddccff6f590ace6cb66a3305a020f94481794f52937c0c4225b35af887c8b2fafb11b2875a103359b1f11ed49934de1a23823b388cb06aaca754b72583ecd045bb68b2ce97827e8b2d63df16b519d50688e67244afbe911d1935f61b60988d6419f67a9a23a30da4f5c671f03ff5093cb75569af49abd8b22e0bd9a020b10958de1d6f6937a9e2978859afffc7abc5acf13aca0d1b9166639abd16bbee91942ac266f4f364fb4dc2f7793865b82d4c9bfc7dbcc114c65fe6f67a4bc5f303262e7585e4fb3bc37dd55906aa27d3080b1ae5a5e9a4bdd2532605af613f2131f87dba1be5f8add9eff49554d404c0de5187db364d1f3ca355aa9e7750887edb)
(pk 8 21 0x1e2bd1ae8d35e2fe09c295fd68f5338b5a96e1e0b99cb0687ff46d7d2608ff8b44a332646fe2b7fac8ff8fb36694c20f8a727d51fdfea4a62b77885568bb616484374d7f29a5e9b8983df61087d1f789982d6a590dcda4c36d34312636fd38eff82131ea87b15a3edd283299df42a6eb3553a6b780d965bcb2527844b52f7f83ecc0d4d594de3f85dfe6f38e0d8b0e72d9c468466f98cd2c597266d55092f4701e4f83299e85dacd54e25f7b1eb39b91678b306a146481c119face55f05fd2f25a4a7d823fe23e53790cd3748baa06a6bed6e45b78632c0598ac995c935b49b9b35c3c0f0f954e966af291428caace6ccaa86dc9))))
(br 155
(pk 9 31 0xdeff3de4c2916cbc9ea2b3f3049f6cf929fe6e9419f6c4f8b909e5f03d1aef2c13f757f04432f1acca27c210f4d4820fa381f6a04659ca5c27cdc0fb8b72461796278e909e641730c9a9ef5b91f36ae09b3e9117cfb255dc8dba4bcb410bc341650276b75e25d1d23a465a5e3289f26a5b9384c4870d22f3645a520a5b76d40f27ab9f326d98226251ac2326b12bec0f9326a5341238e52f04b12dd292b92e42bf0bdef12e1a199badcce285ae905c89f0b91d6155aeee71dfbaff32fe9c127d82fb8417261762eb80d3739894cab83ac3d6e267d9cc6494f7a10b2ae4f4bcce7883504177a92dc9bbef64d412b7338ba23ca0cd6dd3c45cceb73125cf9936427f0ddf32d567da3ea7cce5c064d82bc5e59f9b9c679b92dcc5dc731117263797726f494a0d61559588ccf39e8cbc13fce59a8892e9c7f7e2fe6133abe596ea0c2eb43ca70b81ee56ef109b329991a97a6711cfb19eee73bdec8b31335b897b5962f684b533cbc7d991bd6db)
(br 173
(br 160
(pk 7 25 0x19c34ad7d4bdbfdbcecbadd0280b1200d14625d35b1c5b80adc1ebda8916f19a425a24a2c3d9fae22e6ac827ade892dc4147a59aa4596e2aeb1e8995d1c3783530909ef34c58f49b7899d4eb70f58e945e83edd6896a0c3d5495896539de28a35)
(br 165
(pk 8 21 0x3491645a16bcbd6e07b78e904658ae9643af886b207cfc97b5d1f1fa5b74343763f4f9695de2a721aac1f0bc7eb7aa39b4728bb21adcae5b8861f111d26f2c9ad4e53bc07543e7556915ef13bd0de2b6bc5ff8b76966c0fffb1c0790e5e6562775491442d2bbb5ca48a26aaf01ad6dc7307bde23f14bdc581e0d8081e8ade3998ffe21add6df9030bcc4c94b92b08fcfe6658a97afd6ae65239db8e60d296394e5bb9a181e8096ee7212b22a02f0181f24a50e639301a423f8a92bd296f155cc5da1d581f45ff91445c55383cd6732981f914ad67)
(pk 8 32 0xf7b3667c53faaf62c8b71dbdc7b8c505ae45c910e1c09278fd0a02ca6f2e8ce72b2b70847a927f33c5aab2bd6690f84f68a0cd6536e886fccfaa29d6e6f420f89e45d7d779667d34dc8b15ffc7e7f265a1a896d753976266b3f33d72f4280949eaff1af71adea22267321a9cbb0f8431d77a5a81290fe85bc749ea7a214b921317e4d0d773de7f1f0e4b749ad1c9789cd1cde95eb3867266210dbcaf165446f8baa23a496aaac92c5316e4471ceaeaa4f2e87821c59cd49a6ef58c5aeaf857ba725d13c3ed442114bcf7801e8980d37189766b03c9969cb289eaa5d638cfbf0d)))
(br 164
(pk 9 28 0x1e2b513d352c33d53de4d49734a029a1132ad10d9a297b327d152cde6b16c04127bc984ca7c6d833c52ede99ac97e33db1b8ceda21c90b875843f139dd5ef6d9b10cd39e4a5249aa1337b30cdbefcb69abf68a1d9b378b934bce13d3e2cb54588fdaa28fc972484b12ca5ab696a0b659b6da785c3713c3e5f81f8b36a6c59ff20534fcd242e809acda0fbfd6e2cbdefe4584c3e0b5fadd04de45ac8d3feaa570dc7a8419cba8c917d56bb9fcde5cd7a1ba1cded147c122b4139c2ec1781a0d564cd5f96813ff867f34c23a3d7afef78a15037939cf305a27e6833ef79960baed5626a5bcb7b709cefd5caa5de5bc96b382dbf4c256873bc2b9797697b97e8773048d79ef22615d680dce15e9f3d0e6872b25ef7ebeacb95c1217b94db25e4f33de65a192c5b87d5da2bf10dea3ed73f8eff8bea86419847bd1680d3506fb0f)
(br 179
(br 160
(pk 7 26 0x9a21cbbfe2d014195e32e6ce13b496f2567df2277cd67f0034d37af4f79ac9afe57a0ca6913becb771e880cd4b592023714d2f3e1ef147429f7326a9c59e5fd4efbf38caebb603c0fa719731bcf760f677bf39df29b28ea2d84046a25d9ad2240ed82e49bd9475fe1a458ef9a4d9fcef8c54e4d528f118f91ea4575837fbcef9f0d9f2997632831d5b2c92ad)
(pk 9 26 0x1feaf58d60d4863dcde1f5c249f018d6b277c4bfe04cd0c99d1f6399463b3cb1f63ee610c7b095e3a5758be2b26eb090936435d6fb18eab13c2f4b990734317c7494d8515bcece4c22c345a441f12efb26e6265f9c984564c2bac9732fce86544b09982af13c7ea72937944b74bfd24c70bd9c63c7d570319c5f287b3394c0e6922165fe74fbed5c4b92266be6335116cf145e707d6a0f62e131c80c9afb57eee15e2c8604b1c08a197d56afa980f06e576eca9a0d29aee4d21dabfd162dcac7ebeaa72966c1ac7206df7e0228b0dd7abf3782d6ace05c5292f65962e13ecaeaf826ef2ca8a69f6325947cc75a0e7034f3b3969f6af827cdb3748f704afaa59f0c3c75bd251485940f6d0583e1d2283efffc7f07f80c0d6fef407f80ed47355a5f6c1aa598e8b7726ab845a8696ab1eeff8b22d296e4898fe033783e21ec48f80d2923512d16ee91ba522c7ff2d609e24a9a907030c717cf4a4f9a2c176114897ff8a55bc063abd058d4cbcb3))
(pk 8 31 0xfb216908ffafdaeab40a3edd058c76f415dcce1ef89ac095916574916ea087a42b245b95382d370ddef166697745d522cb28f86e0b41278e4872827c5a19177a1bd650434b46755215e8d4526eff83eaa5a9b8f57a59b706a96b7b522cb29a69657ac8b0f82edebf22ef40bb445f4bc65bd05343427b1c92aa8abf26cdaa706c7c2cc5a04d26d5faf42e6383530ad04f430b22c11936a05d8e117a4b2bf5ead6dc8b2fd8e9a5d964b467fcff1bb3))))))
(br 178
(br 102
(pk 8 32 0x524a0fa09ade280895696fb5952475a7844d65d1340554c663bdec3707d2d149aad63c1d736f3a1cbbbeb4d22d6b52e8755556c74bc940547d041f2d136714a31f8a47421a59f4c4ae7ea6391f254a3e6ba30d066a3568088663a3ed4ab2d16f15892d6386eda15e991e0bab6c451ffd270cc0b191708bce5d5b67add54f7b98db66a92afc786e0f898e89c4acc63a32a8ec04634d52f01467fa2e02d15b41f5b98c1a46aa4bc5cec017b763a93dc0bd508c96c665f1174058ed32d19733f5199590c335216de7678fc050dc1f7d47c4efe18e4a5b77368351f404fe82d307c370b98c8d544e3334b68e01b26690da6325d1ee80b3c8bf47e7f31b3e39836aa08f7aaa5291364898954a6e0d662bc8c9ee5a39248e4e0be58b)
(br 94
(pk 9 26 0x3781ba26305be83eaa3abd0de5ba27eb5062e60fafdf31b4c737e6c69ea4c6ef154fc1f69e221f31123135b1f8e98d6a6d92558b034ccc7190bd6e920f98c8d89179cfc336ad55c30cc6173fc35559f2ba2c9c7fc909c59983ec4b4f5a98cdabf18c35414b556b83ebf5aa2d9df4ec188b84f1e4666ab058cc98f5fc26b608b1cfe3d79864f3059bce66627478ecfe3711bfb1c4e6d3deab295f82c63db3787e372ade96e2c0ddfc4e3f7fa2cf3136319cfff47f3199c6a3198ecc47bcc63db4598cfb9b0237ecc4e1a979cb647b35f8fdf3044732769ed35f88f1392fa1bbf9d91e7fdb551f849247f6bef6479ac3a0b8ec7bc825a63f339bd8e47c1346acb45fc7aa96a3e7dbc8d4d18b0e930ff1eda0dccaf49bfd5b18e1f98f6c4de61f87f6d7f6a9a85b7989a021a523f6321a8f575b98e0587c66da2b8dc7e25bf3f863ff938c71715c4e2c334ac6aa465b1acd)
(br 86
(br 190
(pk 8 29 0x12d8c8ced4890d1f794136af5fe71d372d2e898e86e2232b71d451ac6e0dde635a1bae906f34690fbf646068f318914365bd63b5465bd8114e88371d4b5d06ffe6d02e6963413ccda3aab08bfc3b14374083ec725c917a1a1ba69b41f2f50cf368931b4f38fc788c77367ad1e450d1d3bed321bf65d23fa4b358be3f3b5a69a71ca4798686b6a238b10f2d1c0f53add74a3f1e1a5d23c67e994759761de2368bcabb71d66c9725fe3286addfe7e2dc9b1cfabd0f8c767091efb0d6a88e2c8f45ad6697a134bdf35545b4cc768281bf4682db8c9f91f47bf3ac2475c26507c41471d016b09c94323d7a32aaf21796bfc6e1018870eaf1355e1bbfd659b2d3268b9768e31cfa61e8838e574c78bb0b0d5abfdf4faba21ebdc75548da2496391d4db)
(br 206
(pk 8 29 0x134765d91379868fc8a2b0f91e3717785a8db67c798eb31d17fd05a67eeacb68c26b6ce8a7d235de83ac1a63fedec8ed7769a6d51555e73bc7365e97bc7ed8efe216da190e3523c9cff78e5da516b18352195cf79fc77f4433f8ff1baaa49ad341a7ed0c75e61a948fec766c5ba21b4f30c3bdd514db606be988531ec6273205725341f09cb1a7fd55f6da66ad3c4ef497495a67f31c592f0eb1e735a64355db47)
(br 164
(pk 6 15 0x171e72d0a1ba1c854d4c64b16fa5a3a464a8f1e8986efe2dabc169a8355944a9f6f3a195cb6ecb44bb)
(br 171
(pk 5 16 0x14a6b2c763d9b3c31353cd28d93105d182e7a4bb64311ef37bdfec33560b938fe354d)
(br 214
(pk 8 28 0xd5591d44f3dee5a8b2a3a6577fdb6886e764699f93835d3cf7a28f363bd29631c7d7986a1a76a0d56fdbd22726827d3acf88dfcb55f86e2706a2c866b364f37d4a2935b45a78c96bfd163d3cc4e1bb1863b3f641fb57db2dfd034cffd9f7acd6852d18ef98ce5e63030d5d2edbccfe620affd98e88c71b85b96e755b44377b23a352ee4af6bd968845b26898e64bf451e6221b8fa759ce56979297be92d4c63506e79ff8f33ef961a82cc86d63e8a6a2dda93864f30e90ae9ca1a336cfceccdef023ffd01a231f493c4ae95227438f)
(pk 9 27 0x1e62d855e974311e1c7b45fccf378c28be00fcd8517c7ef396f36c5be918e4ed37d16a3cc9f58d56034c78f7955bdecc6fa662e00d7f31398a58b97b7b2f7b5aa616998ca4646a0696a3f263d4d18fa2329daba57e8c5b8f23de607d8ea897b1e8c96d6bd2f10c2f2cfa0af5a617fd8645b49268f975e2ab191ef344e637a59f418b0be7f34a19128c6a47abf47d8ed3130cfd0dd7a5a873cd16fdbf836437639e71e05e55e968c77ed9aacc6273c3792585d28f3265a8d5f5169a8f3069773cdeb3b4c4317f05d8c31f118c9d163d790be96948fab2dad2d9fcfe93519e4fb6d1e1baacb4c6334a32799dbef618f1e47b38723ff6e71fb3cda2f14d44e6b1f9ced30685c3a7ca09d23c37076f1ff61117cba272dc58fd06d30bee7853f665e4b6b4b68c978d5568f832fe7bce4a8743))))))
(br 70
(pk 9 32 0x4040a14abcd3651f3eb9c431a91f92d37f886677fb3e290a79b1edb3ef4aa8fda18ec880dea18e8c40a526bc381bb9fd221d0cdeca8a3dcf3671bd7aff45658f8875f1cebf1da6e1b8f71a81ab35d18f10dfbfbc4d7a4990df7c9fb1e6372d545f44de5fe3d4599c12d938c7631eb1ab44f32191e6963bcbfd35a6dd45a51251fb64a9ad36ea32d89dde47c8cba06856867d57cb63f6c11aa478dc819206b1eda5b8ecbec7c95e66301aa7444095ab8135262673e6029b47e4363924b6dafa767d478ba1a92cda08235411872d9e8ecda2dc786b14aa940d1b861e898c2c31edb75f7fcd136bf70ad72f6f2f681af3268fbc4855a3acce6ca09741f1e665baf4b4cc64a46ab340d6d9383506ef31ac98ec7eff6998c7a9a27cf8de7116bdc74dacd8fd33513bd2af975a6632568c5becf1c43579de667651f2b97633e892a38def0af1c6731e1c642b6c8950be566afbc3d68b1ece92571e9989d35e5f48c4fd27a62c85798aeef17)
(br 198
(pk 8 24 0x2d6fbf219f6132b0497617bc47677b3c2e92f1ccf6c11034ce09a5ddcef638c8f333fed6a06b9c4d5f63ccca1a17369741f9a3efd2659bdf9a4123b6f38c502263a0fa4a1814a5a31e4d02edb305d6c9c2b969ce3118ef0ccd14fb1f815259b1ebfca51626c631c329a66054582da2271ec10b6af544b4bf2199eeeb0bc72b81566a092ecef7f0da27da392c33bf68a4386bd243aee2e4b3dc12313ee3d16051eb36d113d579)
(pk 9 25 0x698d2a28c90d6a6d417f974b537131d0de641b9d7ad372ea3e177f82e1df1cf31db1c638c7798341115a6e9a17ad6051f1d0f73cc231463ffcb0222e323b263c5ac782e644fe9562d9b47c44d3dbde3b36c4bc4fb058876e6d10e2dfe1b8561f19e96f105fd3deff4d3f06a2f2ff281f45ad044568b1def39160d45cdb245fe7b1c578353b27aefcbb2b276c6d16d1eab0ebd8fadc2e1b9d96ba0446aa625547ab7928c796818f0ead8fde4b46e3ddfe1d63458c6cf172d8c32545fdbf1561d6ecd8fc37409f5098876d7610f94de8f877fd8fa23ccc725d5458e83e37c0976761581f6b8d45e06f1ebd9a2ca26437d2035b3473d48756e2b4586a68fd6b9b4221b901b643014138f0aed8bd9b7e9b85484c5efcd13458e8b2180afb10192aec8fbcc32b6551ab447b85c5e7a4406ff31a2e5976fa172e037ecec1af98be117e5dbc77acfb2d79b6636894f2547))))))
(br 160
(pk 7 23 0x9aa9ca545494d634055f18dc71fedc0f93c0f88927fc4a749a322681404743d4a4e590f445b599d2974b2723bf4276c39937d2389e110f3c46a33ec6ff19990883e53cd6818eb4d6e93f64acfa29b292e5544f33adb1c638bdd51d85148bf369df94758e178ad5f67bea9d02920fa299524456dfe27138f)
(pk 9 24 0xe6cd82c576c1f2ffea682722739b594e68f07c5684b23e9f9da59294059534744f166bff92229fadd40b2868271e436607df522fbc7aff2c9ce3a669a8b0f04d17ed478e73d69e1d87999ea47e7a6b18a4cea8531e8b39cdaff07a099b74c6fbfc44243908444e76a0bc4c83e265d218f43d8b0cfd1d10ac835b3b9ab74868a926c93545b36a6a8c6399eaa5f516cd28fa6d11ec627510ad0c2b39aac59f4dab64dd0dfe63a4e7873a198e624c2fa4ba0d2995dde48f132541482bc90d4f7e41a30c8883dc8c6fa18c1f541f08857d507d9e118b6722ffc7f994e7917144eca2bb617cb263334a7fadb904a3869fa45cf01a6373a1cbd8449b930587eff7e192b17b8f3ea51a69c1ee74e535e22671cf505837284f020799c851e1f18e48c6429a3a72b70e46bb8656c75f43502e6afa490f9e0cc3958e6ec84cc60190e1ea766d489487078564cc665ba7655c28f1d0654a9d2f7415708ad5f027f3ce769b742676d919141fe1139ae22597d81eb6655b260b6b9fc56fada35))))))))
(br 102
(br 134
(br 135
(br 101
(pk 8 21 0x4f676539b563165c575901fef01e3e03a3774cbf195f4a2cc1094f7589583b9a4b99cbe1ee9b2c23cd0b8ae0ee3dc20febb10a5e24b2cf47c76cc665f6bc560bcf66771987b15e8d42c50fe3f9eb9e9a6d1fca69625e34618958f12f1c9baf2bcecc764195d551f039ed4a03ece68cd5e733951968413e218a2d13db01d378cc92d6c8518bb3f35c94cc84fedc23f8fd763b0cd8954b39e20cc8ed0ae32bd545c36cb33ec67b0afb12b0f)
(pk 9 26 0x1dab94c59425a1da3aac2d3dca893664f67d4818f646b36053592b622db6e3165890faa135ac56c1c812b7508ab32c768fb7562e30790e2e5792d094d6cae8c7e1c6962f939640e7252123b38e8f919cc8199d6ca4af298cf09965734c12e640ce28c0978ee388dc697af0ee3f143f83965566d39024771654cfe83323a0cae4e530147d5c67303ba9ea0f1c4fce4fe47047a99f81130ec86c432da239f515d4ad8aecc279115a0cd15c4d4219273341788e89b6b45e3b5cd6464758e5047893318917815b2915a0bad534d1a467f5571863f5048ecf1b0c640942537d9683719768fa415e392ebf14968d211fa9f2e4d0f4084684421294cf23887eadca857d323170e72cb6ae7f41a096c3d542e7547d02af2d92a2e733b33c7f81662511b3c3f5c3e19214ab951705d5e462fa09032c9adad70fe2e947f128b9f8fe56fa12c7e12176f723b4ca53d8f741b27ce28fe7b29a7b3dcc7ff1d971df699d92c94701b3db6281fa3b8ce5a28196531d411dbe85ccc65c763))
(br 145
(pk 8 25 0x842e3b82ccf924a3f15b4c8e0b96ad4975ec443734aa099a69c8deecd9440e736790d0a66cc8ae4800f2ea43bfd38b3358e27e7aec4fb017f0cc564a0e429a72ba588ac952a9ab090cfa2e473917d0475189272fe8091dc6d34b409497b1d18a0d50c92a4ae32bcd61fe0eaa0824ed0b3bcaba64bd72d27b3b810cb0b831dc0a1dd224a3334175719fd1495924fd8c3be8ed95f6ea0dc6736bc575890a9de38a2477195f176bcd7b982e640a20c0ae37127bd7203033416095119134a65c47713f15c927f40561074d4f6e323be84a645d9730ce395254848e161f)
(br 105
(pk 9 27 0x45e36251a30ded25551027a8616bc7898b9c75592c1de247b8ded3a33f8db46d26a4318bc50267c7a1ce3b91aff42c6d4b42a39f40eb4ea929a0b94d345c62c4986ae097f64fb5e03c3b4ce53d8a6164a92bda439120e3c72535549966f704a1d224ad338e96f69d205e3f47d3d65bda5a3a3b9c73eb685cac5775678748f6d5591c7af16995d55ba073d43acdc90bbec5667d17d2ce518a62646e3b52d42625ee67e87d4e877f591d56463eddf03b748fe3006729a03a1aa8136b14b6d839cb0fa90f3d2a572eccf3b8139b15a1c170914030cbf8138905fd653f16e23e5b346bef558e3ba5a266432a61dc94e4ab0e2e670efc6369d19a3cce3a335335fd1c62e8e0962990ba550e3a73e13c4178f7d1d2382f5c765e105dac13e471fea8eb8f290a3fa2b3eaab9942e8c093f63)
(br 100
(br 186
(pk 9 33 0xee0fa55af05a04bac4aa9ce2b5ce3b12aa3bb2ed7b050cb12fa3f289f42107ca21607cf58a04fafedd4688ff4a52dca8485a87c25626d87073b612ea5b58a323d9efa39cfe6b32466d3a81ce832b6134e4505be81c755727c5b18928993fa342593fb84ce299f51d93efda690c751a4a8f139f59aa81f21d656d340fb98fcc846274692b64baaa8f7e726bb4b68e2cb370c0fbabd4720b35ec141f55213295253aa681c0ba733f191e058fd6cb2430da8fc93e591fc5228ff3c973213074696d18756c0e8320dc8ceee03a32160bf43e848581664771fc3e7cc8a3f07dcdc30c8e1cdf8c32facefcc39fd0262909ca3554096bc7b27cf1d9ac4866d408cf2ad79d582f849a698eb1e8d40ac4c91e75c6072d886689d0354533e83a3495c6dd3aca81f192cb32c4321f3f94d551a472513a3cccef6e23c837f13ac5142cba46719c89a344f348e072d4ee5)
(pk 8 28 0x32b988e2e33432a85d5e26a185c0a3f0c6161707d6227469cce4b2656a271d553d5b0d0ad72185c8e2885d3471147d4c90cb4ee41ca8e554b2465a272bcbe662bc6774ed6c0910ac8ee32ca1f57333070d757d5ee6a39e9db3fac594c65b3aa344df59e8369bb27a568e865eb661d8e91e548c8ab621b3aa38669871f5d54c8ab94fab9b755f4a89b9a906cc5c2f9a70a32633f10e8633fa461755075301dc0e17660397e0cce9ba9c191777ca70e213f1fd644e8a3a6cb5d285ec39d373253d36e81d22757353b2a7439b2d7f48168a9b81d2f19c6174dcf0cfb5b6e98d1e277ec3d32bc70a736e117c9547219c71a0261d280e2fb863fb12d75b468eb33b397))
(br 85
(pk 9 32 0x86c41d3524945bc67534e3c4dae7263138d794f10168a77b3cfae99d45afa67579f5ccd34a45c49c6f50ecefd715d0be13ef8f84d8f2741338c5e169a98845673439d5e28f82de11f92932617d2d0705cafe780f6289d456732dd2ac9f5a62675720b8af8f3a15c85515394c564a75b71d9634e2b5d1f3bc7b92969c9fd891d408fd258c38e1d096f1e26c1430f5e69b934e58fde39eab5319af8a8f84dcc7729910eb24a77b8f2e103422e8d1d8ee070a79dfb44fbdec9732e6a8f23c1a0a6b3e31c28fe8a0e25f1d3726928ca98e40ff78e40e5f01c074a5bba3fcb259d47d991eb10affa821396eef9938e7d66cd8f999c98a339f91e33342e158382e66741467b3338f70a38a6730ccb26144b1cfd733c4e67f1a1057fd3be9a26674ad89c684cce6b48f23b8cae213b7525b4ccdcdb)
(pk 8 32 0x2d46a169e09f18b619f6874ac1a6aaad8b919068e431a666314d1721a08984f5cb67202bbc33031cc6c2bc712b075f65c33372697c4d4624246fd92f2c3b0ed659c57aa8eef1239688f4f5b4d412c33390d2c1c47138e796072d4699cc6ca74663383c7c1655ccefdbc75b40d54af138b874c98d1f21a5a096eebef2d8640913966735c5038e81355973ab4d06723dcc6ca5a34d5d769540f8c46671d80e5f4b15e451396827aa3cef40ad4673a721df3b83876f139d320c9c82b4c8964bd733c626a3166419c8e968ec8cfb33a184217538e9f326a1266fda06671d88e5fbbfd))))))
(br 118
(br 186
(br 135
(pk 8 34 0xfb2a8704bf9c767c09029de82f68ea683d54cd6c7f231147c1d80c099e0ff9eb6f5785f6541e0dd38ec724a9c3cf35d06d905c704f8ec24099b623f90181f11ae1f0d930fef51ddf92ada625f75e10903f5fcfc3d5299959e2d791a3e864a8c4e3b5df5224a1b1f51eec611b181b04caa9c7ff5345620457f45f3bdfd49010ff3c9c38c1c25372bd93e7cce3adb7b86d1f78467bbdb4223d6fc21e7a15357723130883e33e7b3f347d5f7f18db4ee28ff94d7013f5c602ca8e89bc28d408defaeef25192049cd746aa70c04ca9ea4d4626f0a08c99ff4e36d296bccd569c23c49c7412f6f11369e43d89b47ae78ceadf9af942395e2780b5ecf3d413efa21af83eb1655535e57df54f778acec277d0da1c0eca4a474375)
(br 145
(pk 7 23 0x4a87c1bc677a695e35e1f35a69651d063a48c6801838ef3205b19983230f60da8eb9ae0d0c30f8892a47bb8b6a791cccaf2ea443223db4d2e8d68d1f7187d77108392564ee136396205e7d535d0c194333fa01c8df6c442b2f14101c33010f94998658c63aa2363a5)
(pk 9 28 0x3e88f224a812e36cb6e70259906a847fb773e9397f9452167199ad8ec7843dbe3336980a82738c340aee8f888cb1f1a41c938c7677afc773955322b01b175f89cc83e952fe2a48255417cf05827d6e3f0d9fc566409666d7ed94b7bf2a86e1c672aa4cf23db4323692951d670ccd07f456d282aaa9ca4dd9227329bc67bda0df5e277d74cf049995eaabba6d7ce346c61b5296ea44e9a5786e022fcd6473913788afea691aaa14ceb67dabe1d074901436218d433e8af5dce2523a8e298c057df9e8d138faa8e7991eb242e7d5b3f523436dcbf1ea65ce2deff8c7171e52ee329acc910b0f576424470cfd0da3e8d0cf1a04fb770581b259432da17539d9543e07cf587d781d952c9349cccf511fd04728f5521955430d09eda024a1b09d948e0758965a7eba483e1736ba8947594f9a1d14ea0d3b4e267789183e9b8f6b3c5cf53aa44943a6725ca391141c78f48b83a088274995e4782e95984a2e4e20a347db2ee1721d480a8d0e935b47c6c520d588a413efeb656c7)))
(br 170
(pk 8 29 0x699f4d38a54522c158cea2b6c31088bae934c221a35d8e49918c5ee22c448d9ef48fa98c858a9354a7c92c7970cb050ac6d2246193ec8c36fa127ab2e17b9dc45d34a5513ee88a6b9ad8ce43092ef16c33211409ea1e8688648e9191c2ecbbbe23ca86495543c7d1dd2a42462b520f89c538ac345f9c4352a6d6bd0f0a8090be83ecf231da0b2eba2c957535d2a364aa067674ed934b67707bd681393a82cb60f92fac14ba06c11d67c2e6b87c531645a122eab28539e476ba551f0b90c53e94a5035031df4cfbdfc1c5883eef9fd160d2af76e13f501dd92c22f765da63fc3bc706f740d95305739d6be2ae55341e3bafe06471ee7d72aa3a7515968388eba03ee9e18ed1eca0387c2e1dd081f4a7f13812fa751fc3ecf96e6909283c4eca3b8b0df35)
(br 166
(pk 8 28 0x2198c26662de9493699d56f12c34791c8b6322c879e7db6bb8acec4afa2e45b88cf2e11c599be838640ea4198388fd276486f1dfbdd638c6051f5556a06fda3c6d29e38bec76f1c0e6b320cb1beebc4e5901c326bec2e6add875580a850c219638b2c2074783098868b13965f7825fb78f064a718d07f32814d8b32b68ac635d47965540766b64331d771d29f478f86341974644e63d84dac9f78e89f558c78f5dc8607344b7529baa78ea4af1d1524777f9aeecb824751c8b238caac8663a9d1e765f)
(pk 9 35 0x2bd0395215b8259e6b45087ef0759879c930ee950d03cbe1983a49d59e8631c9d6c07995b67550783e8a53ce4844e739acbaaf7845f365563a8f91f7dbe8070356aa9acbaaf17d0ef0c0d6c312ea2b414189d7717d6d9c5b28cf5bac516597b2cbad29ef09b275497d5b39de3a197590d4f9b2266b2a87a2cbafa595b78e2f9f6ce093c3471640f19a07f7a3aac7541c580ec72350dfb193c37a4fb5b33c288e3643ca4af3a975a62b7b27385f5afd80ece3ffd23ec755a3206639b267218c48cb0e3c23e0efd9aca555161e038643e193abd3168aab067d45dd63f35862fcc97c0f2b01df7a1a9c07216389c8e12a843cc701d1a2aad97389acb2431d03feb385f17bbc747a506d7d1f83cfb67c59250ad81315955f3eaa86885f56cee6ba2c4a87d2109283d196e3e0d11d89ac758e0e6b9f59ad991388b074317d0bba03f161dd62ca7f3945359644e4c951d62c34ba21638ea8646dd479d833034a8e9168357a3c677e3be49186774f1d25fb1ebc4d66c8e9fd55a642a74a6389d8c87250ecaadc87fa8d1d91aec8cbf6738a29202aacc68517))))
(br 166
(br 186
(br 140
(pk 9 33 0xda809fc75eb8a4c3becf8f5376bcc9cadfd650cad8c4e2670f9fbd31e2113d477d2727a6da090d247a135bba48f6d41c26c49fc749ab2a29ca09c48f839f80e192199a6ff5247aa24b6839a08ae93713bac31099ac7bef7e2728369b3ecf1d5b428f4efb28fc1f32d7aeb1dad5249ac0c9a071b87e5b21bef18bd20e9afd8f62cb645bdec86b5073c37ece53518cea8676eca39230fa4bef7ecea76bc5eb35aeb55638e40bfa1dbbd35f9daf31cba8b1d55698fc8d8c9a3bd57c5af8d26f18373fac4227531cae927856e9057e75ab125749630c727d940ca69c7c2bd94b8e29e97ea45d7c787a7c47a92aa512b0d356cc7784c68547b8d1afd8b8560ddfd155f6bb618240cc58f0dddeb11f81d16335a8fc0f0554536cae398c6ef58a2c23248f4190519a48160e3f8f88f7fcf23cc76e2955671dfc68d23d1bde36b28bbd59ae32e954ece2464967588679b164319932aaeb3f7d2eb6b0e3a6e48b8319c5c118f47)
(br 135
(pk 9 29 0x46534aa0de946d3e984cd013b56a928f8e935059463b205586e8cd52f70c2668ddd1f8ce4eee336314e8d1b0301c84f99da4329453c3bba6e4d5ba4d681a1ca7d3e3b31a922ee8f749ac7af1afbb82f734b2923fd7a4140175e6b7d39a894a062917ba2d3efce232c98d0303a9f38b3873a7c251c2f94fc69e197b00e6bc9bf394a147abacf0d06b5a7c4d6093634a791eee2f6fa97b9e1befdd061a3b391a078182893f4ba8957d3e91aeb17ced13b749ad7ba7c7617bbba380545670a324077512b7723ac9358c438d9ec853aa6a34a8c0dbaf48b80711a0fd4d4924a6ab54c37712a7f2ba4a3f779b9ef3185c53e36be086349990288bbab3cb2877a55f17c11323dc8652ca7f49468b28d0673544a73f1c8f77e74391b2b1a3e825b8bfb0048166beba9af3f3de8f91fcf33ca595051f397f26f5f3f72a2745e3)
(pk 8 28 0x23cba3aaa0adfb3bf77394967abf6c635df5e35bb48f5b321fb6353e20f874e6cecf6345397e72c975373333c1c5301670b5e3be66677f1890fd0c9e2c7ba07d1e0b750d6c7149ad9c76594d5aa319c6615b1fd17d5f4dcf7935211891c11d5514a997ef1d75ecb9a26ee3b1d61c0547d5f41038be862c481939de56ca091d07d9e633f908c534ba5ad56bf8c21a9338d2341f3a8e89dc6595b330389be8c8b90ef1c5226f1f77638868ffda09f69cdd070ba35c6e2214a45c8d1e2738a38577213a8be5910ce7e9b5c60747)))
(br 174
(br 106
(pk 7 19 0x16d62732e94b2a2a6a265aaa3a216b9cccc6ba57e986afa480150cbc98d74266d3f5e406290e92736bda79da82b23b1604261c5967751827af55948eb1c1ffd186ca29ee524c73ed844d59862b24c9525b84b2cf5ba14a240539ac313e3a118964c59c76bd6ecff7b0b31735e25a2e47)
(br 98
(pk 8 25 0x5c94545a048b414aaad0bc4924c661f22d143f0faad02f1d3417f459cc8e7a8452a5d338ac7e49263bbc5a6da58a2c4d62a546b0b11bd4da8107c77fa234d1c74205b29fdac67247740995b5e2419e926541fd72fa99cfb2a266d5dc7749654534c1f9a3d55b512a4167163153e323d78b5eb7235911df57d4e88efa32a61fd95e67d8b23721e6fb085e68c31f107cb47dcd3396b6117d562673b621418beb092974dafbd56f11d29968b5983ec7)
(pk 9 31 0xdeef3421051085a08dab59437395518ecc7981439311333652d1af39fda245c7f1fe022f6862c36bcc0dde6cd57c463bc44c4316527d7a8f36683b842686219f9db277ccd770dd64276a08286ee5d86e431b4c5e15f5589eaf335e2cf195268ba5774165d94ac51ed161708283ff1798c4ef39909c4f5fa7d1f9ac37219ea42fe45a556af1133d4a594dd9a430de021172a7f7afe9da77de2312d0dc751759550fbe2f372161c12f63cfc4fb4adb3e9dc4a26a71f97b36ac437404e4fb17daf338ffaeb642c722cc709e8918fae6f387c776518fe20efb5fec1cdc7afe9f8be45a1ad51c3aac6b19977713f9f45c99da2f863db7d461c62fef3ec118f56780ccbc43c7ea5515a6ab57cb4e69a9a98e66476a0ac9a182e8baaa613531c86b5415344f99ce881498b2310dac7f3bc84bad9a4b619779a5f54a04a30dde645d50ef339ae2d65032c217531b5f69f47)))
(br 180
(br 140
(pk 8 28 0x106ff333a9cf52be52af0e9273469fe6a7dc27d907b0c9bcf60599a890ff748d7575b33b0906ef438514b0f8457399de8a83c9f2346b833115c0b8364fa028ad8628b3c0b7798d1ed17f98cd0e77b9907254ef78ae05a9d567783eb13d4223f2bb4d7d61cdd5bf115e290fe121ffcc740a0ff0ff780a26bf90c19de3fbece64dd0c8392c9f784dd8b1f10613a755a155293186e7a9de314dd245dc5e3144a9cec31998c4c31b21f16acf744d547e09f1d391f6da3307ed873187ae3ab31de77f47dd71b4ef66aa7d9af01394ddc7f78cc8fbbe5e418d684cda27297adb75146e439ae05b69098a3c86b7785ba477df552493fa3c861b9d9a72b)
(pk 9 26 0x4bcea253aa19687eae73fa189ad081f028776d13164e902fe21caaa1f9396d98cc84b5b734438a2b9fd1ae31d494555215235d629243b529398e92f34ed6296a7733a68c4feaa420f9585cce138b3f157d6e10f6efaa25a330fb61a1c13eca369f8db023a298c4ce77c751a1df745c8a6d8f877c39f378ea7d78d77121d013ec57ba4272fbd1f9a21654d26bf9af151a6bc79cf184f6a411b75e487861dc4175303a56877f624e5ed6505fbdafa85715c6421dc2f2476b3800fc4836672f0a35c626cac93e4262b552c61cf5dc68087eb4ef999345c525a3f33013c7af247492b2a7572939a480a66f0a6ef1cf999ce2437de9a3aea5f535aa9c998c4ea358ba068a40d660ce30be79c6176318c89fd792f7e37a51405dd07eb54c699f9aeb4ef9ccb734b31f07dfd753f6b25a9a63719dc58cc77294dd9e6d0b8fd543b724d4ea818da17dd05c9c8f6b1d469064c9bc629c521cac4a856cae37))
(br 153
(pk 6 23 0x11f3e9d85dfa4a6767aacdd2d8f88e611a7f54f3323e8e8d65e2c948df4f53fb2e3f8b3eb88950bae91065f2b9099ca7bbee6aaa17d9ad44e3bc3917f791eef168dc728bb617)
(pk 9 23 0x378f23ce8d7e22b7defdad5561763de6436ea096b8cf1d0e7e2679ebb4d1ef114c7add639765ba90fce81f2b2187e6d2b9ac6277d05e39cb746e1595cecb5130b062f31723c9ed863bccb6a82e271eed7788e9f6fbdba77d94ce9ae34585a8347bc7159c45df7b8dcbf68226c6149c4ce78c1b1adc1631f18acea5a0ed06c6756996b8c86e44cda53479df35a384c63cd21b4cc6836bc28977bcc0bbaca7875a0d1c77c0c779af5dd5a2c537ec8ef13cc5c9a558b94f29a08f094d9ec6d73cc4c8eb4173a4ded936d4178b5729f2eb79aa9562bf63bf78ae3a2991d24710fa55e2e6a3a75538b90686fbd1641959d86d634591c8b2681aac53f7f8e10ec6314aa27cae3b21ac2b5164aff0d03455b2c32e8e85f7599556a6d39138862ec589629d4b5067231fa8f2388efa5acb86ed718b1847bb9d8a6162392b5c86523b478a7ea2b322d54c6ce335b3a29369299a0ced3a98cb45de3ceb1c47a9a2d04ea5a6310e948f745b4e29858cd6fe916fa8ee25f)))))
(br 170
(br 180
(br 163
(pk 7 21 0x20f053b1cf0e2b4c24579a9c3ee292eb89a76ef114c41c3b45b2976228d0fb6b2575d2731e47d50984f5c9c77c3cff320c3c62188387f163b4557209289cd609f5538e07b6df51b28b553be498a6b5b4d47a90f7c5189ad941f38e9243a90ac098aaa7513a692c583c9855e581f5b13a3d145675358dcbf228e5b5ae3edad8c7e36930ecef4d3ded91ac1d256cae77)
(br 161
(pk 8 26 0x8aa74b9de4b049dcae38bed6bce539bdab4f3f94be8ece43e1a166a28dc58617b5acdd061854e9725bf9dec6d9a455fb91b53715c97d324fb2eb8936e8aa47f21ceee2c6202fe8fa48fb9a7994d0378a58fff4225746bdedad2ded4bc94ef6ab3ed2f76bcb49cae5d1dde292b6d3cda7f1d83e3efea69ca6a5bad9af2b8c340d2e492dcb66a9408a52dea4d7bc0bbf1de389dc11bf2be787aebffccbf16b89232cecd73d314ef08976aa7bc110b40a9cae929a92297f45babac475a098da786e5385a2a4bcc38cb4bddf4d978e7a9b0ceca55f490ddd4d718605a93aac504372064e1d9ddf52f2b0d)
(pk 8 23 0x3c2beba3e02afdd748445796a705a501e0b4c821af120a5afaa020f82dae8fadc4ce39eb147bd83efe71c1a711fa041ed36322902da5f87aac1f3ec7ef103b4d6226a1a7a9dc0769834766bdf949c4b12b05da82d5f3cfa59c66e57418ec4d14c640bf92c3427e24e068169213869ef07c0ed3ce2ec925f6288b7654e0fbcc5a770790e073de0fb3c1eae2b9d90e00cba3d407572d3edfe63b169dc1e4dca279bbe4d7bc070b1ebc7af84d69e715386988eefaa43ec1a8b139b20b1d9ef78f5fdc20279bfa4f34d42915f67bcf1cec8af0ddf058ad4e0c62c0f0516d507a7740504ea0f83c6ea78b789ace56aca0b1322add94161f6bd7e3baa86e5214c945afcf3679dec343ac4cae3f4548fd22835c40d0f29cd673344593afdd65db)))
(br 174
(br 155
(pk 7 26 0x5bab82d8921311f83e7cd1f36fa4e32d06671e90d8a7bc73611d6ac6b85cae911d4c4256e4582089ccb07f6a7bfdec094667b39152a86060262cb0dba44e2439f19c2bda989083e714a252333c25fc7bcb5b707c84fe77229764ad3c62429ed4eb72b35eaf9e926ee5a2431a8a5e0b88a06953da9c7f5d9aea40f8c4ee4758474d7825886962819191c2ea735976560b0f)
(pk 9 32 0x3926856cf92aace1780d047b9c51a44672fc470f25abe3d6995e2d04e4628c57750ea8e68684193542c3b91d68ea3708a57468eaf96a4456754a8521be93f9b6dc45a34183c774b82291159769558a290215eba1d1f5f96b4f66c7e6d8b059315536068fa6e9676a450105969f6750dc4ce5e60ba282f284765c372ebd29a722b0f4525d2acaaa1f29fab5a87e264697e79b864aa88e7b57de204b8956fcf7948a4992669309553649c5e61a26c5ad41404e4da2b07ac5468b4d4044ca6d457ca1c62b3de2921612d5e2d2aea5ab2b5c75b70f8b50a09f23aad613958afa9ad546e6b9362c1f3cd54370f1eb0d3bdb3c4cae5283711cce57248786a444d6a7f3a07c0ac987b3cc48121e3f466d488f732e2b79c91283e08fe8b9ad31ef5207c567703e26370bb41bd25598505b84f4bbde6ab1c35fa0d059c9747d2cdb14175fca916914bcbad707cafa5e3b9773d7e769b47f263dcefb4d565267c10dd155c36c50794a55a6961612c505e517eab5707c3741495bbaa1))
(br 186
(pk 9 25 0x19e82468f0c2c64bbcdaf1ffc729209e63d0ba686929ef667f481a8f6b1163cc4ca836a5a8348e3bb88127a5e63b9d535e245b51f83e92d7a022241658d1e3a3a061e1ead49ca886256469529455523dad343091c912672c491fca411b83be123bb5ebf29f11b747c51229ae221b94e799e1e0988859c868225281a3d544e809b50456732402e443c3e68901a5657f48234f9ca08e3ae915e9264dc6e490fbcc272b9ad94cb54e41f238986e954975b6412e9298d34ea2b42125235f3cc5d7e9ba9c8e491107c47028928ee7044ac57c23249c57d4e123b750f7bfdd7caea71591d17e9f48e73c10352becd3ca9f6028994499d22877ec5ca7ed9ef65642d507bdde76672ba6f1481938f7bbe15c122a342e09439d44e499b9490b549bca843db3a388e53f6d54e5e643bf75f9ec174a24d3a55f4e5149226813aabe8f8fd5f321e54ecce4a67bf8e8eb54b61f290ea4e7290533be8b82eaac612e56a739460b8fd55ae7f0f14f252a7382e1e7cc958726938567b93db9250ae2a101f24e398c847572bf414507c76fa3dcf3252357f488e9bada2e58b)
(pk 8 23 0xfd621e3d92955587f6e75655f82c8b8ad32dceaca0f91d249c0787c127715c4d0f825a75698ad15946e5aa922d030c5254e4cbb25c9ab50e2d951df270a55f284fe245cf03c2c34ca2932c562476f1138ee1a6baba5443da08e21f32ae81aca820fa54ae378fb63a1e71e389482d24f34a868630452b44ba556d56b1388fcfe0fbc7471dcf4a06574a83e2e6565e2ccb9d4178b5a861273c497a3b28c40d820f8dc821f540488f9e574102ea41f1fa07248ba65849c77655aa696d54dc62d73be26c66995d16498a5b0d03d1cfe3bb3e6347b9))))
(br 155
(pk 8 25 0x171318b748cfeab5f88e2387cef9075f539491cb1d0050f78a5e52ab7239d796ecc0fc58bda2e0ad8f7129c9983e5369eb641b54d46be9eea6bd6af15b91c8d6f362052e240892f0f46d792c2e129191f53be5bb6812eaab5b414216b9b6249a96def14dfe2d6e0f96bae45b31fca81e0f976d16bd9e3f39b4d025282663dd9b625a79dcd79491ad99b3eb0a5e89f66c9aa5582a2ce4647b9d505890d10b4f23336b8eeb767a592c5)
(br 164
(pk 7 16 0x770dd04d786ac4fe1e0ee1f6c9216879cca75e8f3a0bc2862147623f2e8c366d8945291eeca9196533683a5bc14d70f2190dbbc27794da25ddf8961283689ef03d768a3dd94a62e215b75)
(pk 9 27 0x8a38e00a84664cfe82133de4a05e10952f6be49c769e3f7a8a56b2c581fd310d56787cccefbda87404d65d4d1ffc4330fb5c432465c3ed3cb534da814062c9882873c8b5916e49429a4ec47884b384d66d2dd784c6e41aa1e588843ee466590c94ce54d584efc1318bc4cb89358bdb93d48633598b19ebc67044354721f10fb4214a2566dd6bd04f86aa5929afcc916b56e1bba8ea35dd41f8b405159eb12db503d8e491dc340fad4c726a7f07a09f60d5dce886ca818ea1d50cc4539d4a52e6c95f2c4c2122e04bbd041b9ddf61dd682e8a921b9af424daf83eb507a7b412d4beee29f7e3ed6aab31c86d3d7ea76c0fa49d4a53505e9255dc8663a285ee00ac72c41a261f87c3c8ab2578b8fb6bdce049f6984e67792e536c424ab531cb202afe5e1f61acb615596e31d563d7bd9df428f63f1dc759a5bcf3f861da84baf87d161e11685e9a8a6e9652f14aa2aad06ca948b07cf71083c1f8207ac8c4db0ddd0e77e26174583e9aa6069ae2e4bad05ce72618b2caacb5ca3)))))))
(br 156
(br 154
(br 143
(pk 8 31 0x3f465746954299c94a75565cfc1a0b26c3c7b43f3e07a04b7c4ef312e665c3e6b652ad2daf767cce09f38ea8a915cbf3db2cec783f05d56e9bc7677cae3726e1be6e5a3a77cd77e7d9b2850dcf42043d283e4db2bd63d0dd98afcaaa23d67da6aa6735a3eca7f23c9ba368b982ccdeb0dd4c4bd14ac90a6fc734b1eb5ecc376d2ac8d1aaa1ea6d2d946c34ceaacf48d951e8135a4f181ba98a4a8f5a33dc5f7a5224aa5399ad0a92aa670dd1594a61b47cd23c8d097e963d2031acf35bc5370794c3d3a49aae38b)
(br 135
(pk 6 17 0x3adfa3e4b73909f62899d547ae31da9c5aafaf45753abe5a7ec14f7b2a291f3be0522df9d6d8b0a3ef4db55364a5a6768e9d46c08db4d97ee619cb8d)
(br 85
(pk 5 18 0x77d5c6e3d29e308b5c4a7b8ed1f3f81cb495668d2c82ce6bf)
(br 163
(pk 2 1 0x11badb)
(pk 9 31 0xaa9694a61b0f86cc1cddab1f954e61641d792ba6b100359625ae0b233d225a1f7e956e9294d199b79cd0a1b553aabe075e9d0dcceca8f0ab8f3308df9ca68d23740416926f1f8e7965a1b7923eadb03a950f6f5b0bb16fc5af4e3b05878dd978ce38a4d99eaa6f67d05a671cd63b4d559df794929c006b4e6aef697b8fdeb2462f1aee33f845b3554b73a0af67bf3b02d2535af48b4f1db985fb3df9cea7cfb2953014d969abee326e3c13e2fbc9bd272db1154a9d34625b9d411dbd63f791b877445715e5437698be3b47d4fa0cd953936aacca896e37348ec9566bacd647fad26341b83955e266d117da63a33f1e47dedd678cdce6ad609f408cd7beb494a076dadd2b1eab0ec69d4de3f408cf24373be9af14103ac8bf71a086f2aa7ce60de6ed703bd678db0f1296d5568a5d575bd257bc8be25ab45469659f5dcccf432de8cace22045cf6d06f5c782334673b1cebd1d66d7a496daf4a95c9b53a49bced218e9df5247c696fc5ba0f03bccb0d07e3f3cba69a4940e67eb8be85330f11944166703ff36d9fe30ae739ba9b4d39a5473b978a9de4cbc6962744ddb0f1441653d0a679601daf571baa8171e8a1f)))))
(br 118
(br 186
(br 135
(pk 8 26 0x29e3fa2abe4a87b986cf15f1f35e9d5ffa3a50b623fc69f5ae85369989e443d437f5499e2b02834bef3c35e7f186cfc23cf1ff88fe4ac56303ce5ae2215e5254c625071584498ef57085eaf8237e95412fd19ce5fb2f18052c5de953336fd255486dd41147c729501ed0a30cfee315d883a1ea228c4d36c49501cba0589197874d5b12c7c56756d2d90c567e0bd1f8a1f8772bd8f42e57a086df51a3bcacfef0180a5fca89c229ab63ac08d39e3d422fa8c630fa281f7d0d9f8f9c7c8da773)
(br 145
(pk 7 17 0x2083e939e489d39999c7ae06c681f4214f7db8d04cde29ac62139b8cbf722fd3853f8c74e3a7670a09ce42676c91578e60e32e1f38d010c2073998c0f88ef73b2265933efc7348fd460e7f4af87cc6a7460b48834ccce57d7eb15383e912603cd2541f3381ce97ee6ee7d1dd2474e3193389937f1c8c3e410d0cb30c9185e0fa3e92c63766e675fcaa5)
(pk 9 33 0xb7963c4a7399469978d48ed1f349c6e42bb11031e754e1a47ac916084c9c8478f4e863b9fd3d94f7842f47c767784ba1df86c1ba8e785b33a1f19fd1e8fbc27278677958864c1b39bb84e943de543e714f573fa2eed61f33c8f7a8ec3666ca2647eee0fd7c39b919c9abc4239899286c903e528a8d5dd942247d65185cda109f918371f3397e750a8f3edb9ac0bb691bc2af8fc3e47d7f148b011b417bfca9a2553c901f876538eaf8fc8ff6801c923ea28a9a464927e30adf5510d998be71fb43ff12563d2426af38d1a9d4b18865259652fe3d029ad71a5086de1233edb1f6ef3307c22299513a485cdaea7192bda67131ea3534faccb21b07d248c84da1707108bf8f3a57ac4ea0732c947c7676abe359da078d2c49a686c8f72650d12b2226a89da63666518901636e9ca286d248fafaa20dba8537f5c212afe1d7b47c8729739923c449111a2f7e4e1fd2a3cea1f25415a51703f8a0914b1528c46670695e19159307cea17b6c7)))
(br 170
(pk 8 27 0x98f4466b1aff4f5a443b14290e9a5adaaa8f11f4301f47c8fc5faaad2b165492d3aa16d84472678b5221f58db1f582b79d34daf52b2c4ecea6be503aa91914f47893bf98e2c39ad89225a4aaa1f1dc582d6e8f3aa48fe5417ac4d78a8fb28c6b463349dc22130b35cec073191aa96846dc8b09b1a9f61a3cb19532ac407cb968a2a70d3adf90231be8c7167a9a8f0444e1a7d0ad0ed916da5fa2e5443cba6246da1919ad9f03a6b384d75b972552f3512b9748bbe8f9afe385677c443ebf408fa8f4b626910068b0d118ac959e7725487f554c61e2189a04e41598fd3ea3c2cea3a5b92aa3d4d2b13947ca8746c7d27167f2dc4d248d1f15947f21c9b1a9)
(pk 8 30 0xa5628a0d2cb3e1b55439d45f0c6b522753917e0c0f2a7383d0d39d373f98deb4a2fdba75158eca4c68fb28a297a339c3741d18fd95e38ac5139cc6950317c871b8b23e3aa7a3c0f1d2601bb18b2bca5023f953ed6e430683c7681bd91e9cff41367560d1898e59451d9e19f6bf1d3a9cecd9caa94a6e1b7d47a9edd323eca9f6f582d6eab07d24956395e8191636ca3263173ea2d7e2641a55517c9c258b1d78906363ba4883951af758c4a224331cb243a543d1e174dd9c630d8e89c288617d1db)))
(br 84
(pk 0 0 0x0)
(br 106
(br 174
(br 179
(pk 9 30 0x328b98e3fcdcc77cc730c972548a044a56b0856ef21b3336740f1b992ad448b42b6383efc6b5919fd156656135c38218dabaf80f8d25171e11743ddd4f2302f24dabf3e1aad14626f5ba5a0277d029af1237d1b51edaf163a57735bd6f0ac4d7bd1edd70fa1c5cb0d5afc92de336ba090fd17f3090cd785cfcd99635887db010dc3c66c71aded7d65455ec5dd617892e1e77d94863f1d29ab7c80a1296b32c9565677e3e2bccd7718add56398790e29eab7795e9b958cc2b0f1718e0f3a592ee8b584ea77d37fa25d775a07e5c874f817f231365375dde28f9fd0a3218e7a47562b1d1b0f3edd71945653be87358ea58efac868971cd52e12e47bf5d7c6296a7f28d40d0a25deb1940d0b0e6bde812e8e3d8037897b42f90f8946e23ea7fd2b08f75bad0f0d66d40addf525161e5da3ecd81f0e65e140f46a33be9656159d489d78c55a3ef2cc620d2353)
(br 141
(pk 4 10 0x1ba7385cea4dc57623d412965452d)
(br 136
(pk 5 18 0x3dc687790f11489ae5a36e9c7a623aa52088681e740f1b91664e6235a5933)
(br 123
(pk 5 23 0x1133625a2ca8ab16b8c33d5013a82eb281369de397f556bc74a57a4273)
(br 116
(pk 7 23 0x11f33dd4c26f794f673b0526abf0db8ce5342bddeefd1e9ee4da8fb27c6d39029f46c72b4015c68fbc7ebf9626f7bc3ff8b303ed3d6a466f295e8f4c305f2447362c338baa39330b94ce916173be732d5e9d59eb71d55593eb8c8cfcb53fac2ab69eb7238d02ee348ac7e8b6a8e8fc7a18b79d53524b2721a6bc694953e7bc5ce75f99a1)
(pk 9 29 0xd83ccab51e6ac050f463cb9dc8bd81c22e47ce7cfaa8e747d9ed7a2aa94f1d7e9cd6ab2078c434d7559641b1a3a1bd7a3644504d78f823e21e21d329916834ac4a2916e42342ea46ac81e1a3a7a378443b54ea8a2a8786f183aded7453ab4caf4696484fa8fa8fac26f1faac741e71925f5b74a6ca8ae306bbe45a348746a4317e738d069126ad35af3a2aacef929e94f298fa949c8366e2ad3729ebf7953865bbf4d14e14bc2ed792e3a8d079ce7587d6cc06a540d770fd09d40fb525b5186f2754148b75af1ce9ef119fbd97b0d85d773f908942ed6108bd87df0c5ede2a78976b23e6f719385282ecc35f1fad047273ddcbf730ffa06e6d34b5079d03c42940d82b559198b285af53e7540d6a3b1a0fc3f0f91aef9cc957e827bc73ddc3c42a4f5acb12ca8a53461ebcf0fabcfa797d3dc6f4a2b3aa9f1d5031711b99f4de4dd794d77bf1be48cbf948a9f2bd25e22b784e73992f7bf251bebe2bdaf17d11f57b53e311e95f045fb9c7a7e6a7c944a2e0503c9522bb8acea3126a3a425ee347908b97d57d0e65245183d2e3a02a4f19776bdf5c6738fc5cb))))))
(br 166
(pk 9 22 0x8b07df4ab1307f1ef8de28d6f7d46a9d2a875e94a321e7bf279b716d8e26bf5cc663dce6277db5037939a3a4653ccdae531663ad0f779061c5cd923e9fe79e1750edc692ca6f07c375534f667d979fd34851a4626bd2b0576c85ae1b89cccc74bcd23af2cf7d5e94bbc14f4393756ea59ce1add51916fe45e5d5f3bc3fd5a06639f5ce9a854b09e34f778b8c755bb2e35fd07c373369b750a96f11fc62f581c23f4d468df2cf2d158b9ba5a19576d27bde9e26bf46969b77d269e2713e2e3fbea3119f54cf5b33c32a4bc9bc52cc46933853d22ec5ce84e3f8eb6be8d28c3debbaf90a63c60ff976b8b914986caed1914ec74efd78876d19aed0a1bcd1a66ca34b67cda4d796665d68e874fe2c8b1346a498e4acd15a9f42439fde4731ba582e8c17850fd0a922c3f1e948b86ef5b8c4e428b558c73159691a49d43759)
(br 74
(pk 8 28 0x14143f1373fb4e79fa3ea7296bd6ea0ad3c87970d2f5de70bc3f7ea5b98c01a028367a1452bbc147b9d45117612cddf9daf0f21b4f17782a3e7f651d9ef6f38f7375d4510bd2ffcc53b4f3fc28ec619b424fa5b79c7b9d475ff39ec202a7c3c691b92a58cfb27565179cf794c863b0bd82958a75265c3e753f3233de3b857628fb5e6d65779972613de0f22c1ee61476262e0951737218f747d372e171585e65e7b0fcdeae71ce6798e15973ab2ac51f5d81435f9745a7b0d32e2f66a6e916d21fdb887a6969ec0553e579c7bd7d2f)
(br 94
(pk 8 26 0x1af3d61e4f7ae465b08982879a401b8e70d251f479cac1150512cac83af0df3c972e2506ec14acc997270c457a667c2711b707a9866970f2ecd89f5e9a2b187b4f65bb747cb494867ea289f85e15bca02d70ec888971bb362721e5c94b75051becd4510be5e3050366e373a918149b8ea3713969373f699fd345382bde0989f050ddaedd056232c2f4bc5c490d4791ef5e277d235ab3ed3cfe8b9533c860f412365c371331a3e7f1864b06846492c3e79d30f783f5d02079ef348881e37492b06e7bc7d40a3183ca0a0dd7a1a9492258787cc7348f3183e9848dba92b41bbabbc0d11b91d138fd4ef15eb8d7ac53d98a69fc864b97336c665d6c08e5dae58db9ba148b3f2d253f5318797ab68b31a7b3aa90cf9bdb3196929d44ed33f501582aec32d731b7083d978dbf)
(pk 9 29 0x6bc3c139bdb86b4f3696efe391720e5534779747c2f3f529f97f980a3f256fcea8d12a29978fda243737976afa6e81cbcfccefb749c3dd53e60a2f710b2f6c97f2c8d75f642fc3196fcfec9d5032bfbb1a97827134be36c24bb5c9795fbf6bad79d7897aed414ec8f66152e7b2c2bf530363e5fff992bde10b248d1f2f7d07c1b8151f00aea0be5ccbc3849556ef2da7b7a44c7586e67ad8981ee494d783cf71dee553dcdcd7778d78f76ba542e1e77aec0f9a8f85e32ca2f38ed1a00b0a7b32cda8f92bca0c976e9de2bdc7ed77bdfe793e794307a8447bc5822ef4d1daa85c971ad3d9f0457667e5e70d6e1d93e5cfe1780a4bd975b31e98f3f9ca6964dd7b1d8ca3e179de979ae65c1f373bc2f0151f3fcc96585c444e63262b84bb4bc0538610da5d9cb8c7a79973f5b85e7fcd83f307b6801db87adbdb3bc26966d31c089f2eca7f47c2f014bbc142083e3a17bc52f6f318799f7a9a3704e050ed6ce1adf2ed3cfe979ae37db2369e7f014b4da757d2612e14b736c66b8799715c32daf3d85dd5ee2f385e764fd5552f1135f4c4df2eae1794f68653bf2b1246bd621b6e1bf9369fc76ca1785c054690af7a3e09f9428a24a7544fa9f2d4a80a97ac22354bde11bf15ff21fb35)))))
(pk 8 25 0xacce32636bee8ed835dd5618463313910cce3bec7e4f24c39ccebbabea25ba834f39ef968d0fa09daca8a4667a1968764e314d10dc84e74c17d6aa7d631b4d7fd02eac050f5fd35de65c9a552f8c3698cacfb14e4433aaa9a8d664abe99b3e2642219928296baf043cbdb4b45c14bb3f9ef53abed1bd3ea59cb2a2aa998e8f4679507073c540b5d1b2e39dbaaa3d299bde504cc1c96cbabf3092d9c647cc4d2cf2960ff40289a5e32ef04feada4ad1cd9e671949584932a35db138f564798a53014670719ab3c8e76bbca38d21c67f2c6791db2a55ae6c9dea896a5a9cf7a1f8c1efd6f734b5ee112ed9e6f4b1f4447d5026937b2f4e87551384f1a7f32f246f679b29693c64563650b648451595e129a581ebe7f160efc9af26c7)))))
(br 174
(br 72
(br 165
(br 134
(pk 8 21 0x2cee9aaa920f9b4867d0243ed799b5d5cfae62c7cb5e28f543b5e7841e093494abb44fc53fe345feafc39a3e6dc2b84f19a217197199d2ade6e8af84f1b5e79173ccbc3797248ee6f3335d15cce48265629a47551cd6ab74d26ca794d555f1dd69ff0f1f4542535aaab8ce1a54860fb44cbd89b443b706cfcfaa4748fb31cdaf179e19b127dfccfb3388506eb1f665543382aadf5c6566b90a48efd890ce4b1b54d15c3e6f75)
(br 154
(pk 8 35 0x1b23ee6399f68a62f6ac54e92467d11470aeb358662273d31d32f89b23d757046c748fe6af9f6af105f7544193ba4565852991f16d52fbcc6b8db3816ff7dbf2ff8caa9b15e732d5725c0b650d2dc679f949c33f99f611490fe9d182dfe5387c230d73035fe0fa0b39c6b436213d2aa42e63a0f9de5771e52fc1bd7b329d4f1cd247ecf25d62cb83e578b14e75a2c5f39abe0b38f5e128623105bc23543c734283ee3116af5a5326d7e0d2195c3ee2d775f9ef2929fa45f33cd006dff19994f4395)
(br 136
(pk 8 31 0x1d55c4c26a1edfc34c2fcef1296241aab33a705add0566a0294ecf07e4e4febd7a26ff0fe2cd2caae67888af83eafba0b32f6e26d82b860f5092baf56a73e4fcab70b619ae57870a519dfbf29db2d303e8b750eaae24ff184c09e323a5e2bdf82dde15f8d16d323b2af4af31ccd6827aea607c31fa390194d16ff4c23153cff2932cbafcb5055c8cce77b98fcc22f5e781b5ed86ca12bf5d62f95e779b2733ed619e61b)
(br 118
(pk 7 22 0xab4598e4103e8515af65048672699aaad0a1a13779031709beccceadd03f17e463ad3c9e4354ff48a0f0bb2cd22eab2f2a8a116c336afd0e40e3e58ad036aa9c7e0f9f62b2165412562cebc61bb17e42e45a31b)
(br 106
(br 145
(pk 7 27 0x263c26181f1ef6fcf3be19771d82f1a5e564957c7d6ee5eabe124c56d79b54fb5ee3ea695dd335391955abc277f0475a66643b98e3bd47069e6c4a43307fc8e1933b8fb20756a781d32464c1abf0baeef167a09cec720d5)
(pk 9 31 0x23414d024356ad312f9e0f81af283f409aa4d3ebde09751d54f19cc2e5ead5a2737d6797f14da197829ad3e320fd3be5794998e98611661ad78e543eb7c59df69948e99e9ee71f69ad307c7433540d851f7372d73ccdf45f2bc06f1af4da305b5796797b30c8b32d3d0f032abfd041af2322f9f756730bff0c92d3ca7aa8330bcd7ccc5f2bc24f9f63f6b9af87197f9a3e02a617d784e6174dcbce458d7238b22ea986292686979d374c21717caf3355bead0d3c602abe66aa85770f79d62f5e08fdfe9245c5179cd7579161f0cd7d563a4b474afb8de2ab1965493a96d52ac63a65abea6a524566554245cd11a699b2be86ee8b569fc68204cd47013c61863cc139b5e979efcbb285caf0fdc7345f198b1bf4f5a9c6ef9974724a926166bbaac9847e699c5ad54cbf0c3d788b7ffd5ac5229309cbc2eca32aa2f39096a9e37b053b8d7a02735fa826f26a8b16ff1af55c5e5c2e794613236c886be77da6529a4bdf49c2d3544bdb748de2a63ea1130926ad15b3c6c4240cca45fe0d5a9e4e937bb9d4f37e1fa309e9e47f28422b4704266f534d26ac7))
(pk 7 21 0x232165ccc7778bcf7472bdbacdd4d4b442f9906687e4c7f51f0f75df1d74bceac66fa3baf5954c4281e988cbe41237db5208fea85e2928b4d55969ccc8de3a3242aac71cdbad7b28be326c8acefb2eafaacc767))))))
(br 116
(br 141
(pk 2 2 0x3ce4257)
(br 134
(pk 7 24 0x15d1657423f57ef4b4a44c69b92d3591fd78412abf1b482fab8d87df4f195eb0ce33a1eee3dd22ea87390304860fab9ca5e6f4f6b705b2e4da2b338c677add0fea862ce3463a724df93e9e1426bd9bbc7386d7717c8ea63f94dcc42ce1f8c333e88e76eb8c748667234d55394945b522cd7b76c47e6f1df2f4559)
(pk 9 30 0x3fa28fd5683788be42f294428c757a19fd0d880efdc8bf4a61aee4d44a363dd2260be472b4677b161f504c3661a7fcd14f6eb5c7e754300fa6bfd2a45ce3f37b3d050926a9f519f41a7243795a999cfaf04bb34d218fea84b59f1f91aaa55faacaf3dea7daf8d1d0a62d971a6d4f78fd1f6b8865e60a8c75355487c621be91a341f55393690948eb8c66437196484c31f9026d5571b7b909a4f7df9970da0257b4d9b1ee431d2c886f5e51f2dff19e79d5fd5c2311a199eccb20fbe9f4eba78ce68057f57369088681059fcb2d7457dff45a38d7088ee0d369d4a5a281199ef5a8347bdf824fa357452fc1a7ee64923670679f02cb5a61a46217f33a510ebcbf33c8c35afc621579feb20f9b47447f42a085b5023f78a3e4711daafde13de18869f564b4473a00b1636ae532fd7a6f211dc578fbe9f33f94d98759c98d73131f423b8fef51d1cac9d41621b71ca0b3e9a77bc844161a0debd545fd50a875394c21113454a0f8e8ee7f7d66331dd9b0683ed782ae647dc66ba1c938ceada3922d989adcfbaf0d99dc6920ac08b27e9b)))
(br 179
(br 134
(pk 8 20 0x4d9adaff4541219e37717588caac6cfb0245c9574107cea57b2e8b49219d11ed43fba90dfe0ba2e4956e60b37b2e87660e95c5d06562523bef192492493587a691abbfc87cb81e926b67daf2323a690f8d0925168a6f05925afb115961b2eb266c43d75e968e817d70f4386c8707fd02c926bd715b2e3ae321d895f810ee57520afcb371c9acfa9807a54235d2961a35f7b341159ce3e290d91f6ca04ef8871b45fa5785c56e329b388442bbe7c748caf33a69f43c52771df2f4135e3e43e5c1759d1)
(br 139
(pk 6 23 0xfb517b52275572d38dad6aff53eca578ae8cef8e9f5a277ad59f39a291c10c9dcce9a03d1d640f2ca19069cc7)
(br 153
(pk 6 18 0x22c96716873595e079d416675bcd3f89ace0a9cd73b9df2f453a1ff078e99d0c8c0f0ba38ced40f20d0d6186744f3)
(br 118
(pk 7 18 0x1e142c7455f844160fb29affe3b9168c7f269af2a1d623b8fd24f6a333a19ff1f1986664ceafc1a1de516bf0f248d130157ccbfa50cd7873ff184ab1923bb2b3e1b45718b843206c70daeb5dcfb35a099fcb8d1f3a4591fd)
(pk 9 29 0x226f588337988e5106f38a7db519de8864884ee78bf916743bbfd8e5598e92a61f9347a975fa043d926f22cca0f9f885b4a8995e97f15059f40ffb44cbc7c336a2d78c7e7c35dd0487e89a975a22f290e95a2496d2d57f347e8be2331aed51cfa1fff8f41f40a49b4cde2bea53170fd01b459b8b65d7eb15ea026f3de257a936055645c1457d2d23eb9f4ee35d56eabb92ad5e2472d59af4a6f24d172d1b0a6d4c465ffca5fc5aa18da7a5aaf9353f9ad777185c367421378c4770dad4d66d32bb94de5ed1d07cbdac58e31c66b54a5ed9c2f10a4cbe90d0a81d594490641bec5c0506665ed5a8897b2bc978d7e720d6aee19a545a698e53a1a083e4f398aacfcdf503e40887cde52bd1299978948d66819f6831f35ca5975a969cdf4ce9f3c9f9ccfa17a79ab74a34d6a7ce6a866b8ba1464a4f3031090d375a9be2cb5378ccb9f75effbf324fbc465ae02a0a3fa22931ce93ce097ac5f5d6bb9cccc2e53c7729252bd7e8e1eae1e6fabd3f8d9af984573b81f7e45a90f5838a7db517b3e1a18af92e9a2181a45ba7d28d3be9bad48e4d17e306d4c5763a3)))))
(br 193
(pk 9 37 0x3fd5c11dbb7a8257f5d2509b52f6bc64e502f9d7e52165288d55250c59688634d72965d7e172526d1f3d78c8b3a16a39da82dd16fbd8e97a4dacd8a64b3e913c9dd5623be64b909364340d1aa75fb310a1c5f99f68b5e7bd7f0508fab4ca4777896887d7172e906a955655cd76eafc57594338ce8b48e3297a6e835fa064353b303e9b0ca5e5a4341338b12f42663a4daae6c3c1b3451cced47f218a2385d7e0b5b8b3a2668a1a439c6e4aa8dae25ce97eb28d38d0a286ccc2a11bfcea6f07cef49785150892e7164552b5069043ca74947d1acc87bf1cd018b7734319a38eff91dca625e30bbcc4d8ab33529a0a33cccd8e379549b0f3cc8b3c3fe6f1dc3dae8f9ad031f827d9b6e85d7d47fc5f8554a8ae9daf59af893a9a4ff45c503f3e3772f22253b9ef248d81f6bc15733e7fc59b536843beaeb2b516434a622a178465e0928be6f7985faa3cf123ea1e6862cba6d2d22dc813e2d711f79835bab2719743c2c90c15785432e1f1f53bea7ca7bef5703dc68506aa07c36c4975166103eda07ed42e533cd1c37a1638574329abedd5545a3e3ce297a363237df522c69d4c70b8ee4db311)
(pk 8 29 0x22b7bd62b2999de6bc9058b6d4a78f6785ba93623a360f8a7548b7b1f7f8f33b37e527fc397f97036cbbccea8107d25552f195a8e964cdcc770b96a8234162c66de520b917bb775fa519b86459d56437b33be579497b1dd8285ce56bc97f9e5ad5aa9166f4139117bb7729965559e0aa31d57084570bbfd196ee96194f20f93cb9a499ef30f1e43ccc464a158d22cd6b523368e965f45f40cfb2bd970785d56ff2939d7e8e07c491dccd3493971757cf703f5433f023f65ce1a1c5dc846ae459657a4297fcdd822bc8ed765d3477830afaf1f1de932f305399294de1677ce1860f3e8b82ad3cbda2aa8e9c9e6470d)))))
(br 78
(br 134
(br 192
(pk 5 16 0x23f1f1b833ece41efa97a49d94521b8a87b26d2ad14b)
(br 98
(pk 6 20 0xe35f60afa1b2d5b873b91ca78feef3b22b7933e4a295fa1edaf07dd7f765e11c6f44b74899ccaf)
(br 202
(pk 8 32 0x4a92a2d01e34272b51e917261e304fa2ac3f445fa5645235f8c873c5eb1b17af9b80d20a24f9c62f71561f4c7f6621bf3364420ef0e9517dc264f92bc73d9e9f2006872cbea2dc321d2e4acbc4a7a6541eaa1b2cb4ccdd92340f17257e827d0aaa72b52690d98f49359cd867dc75ffbba0f3e970d6e95173d53cfa25851c59d78d1176e92e434a9d94beeb1c6093305c6df9d14864ba5ed79293d860babc21132e83e92b74f7cd5758b3a243b94521fae9082bc48c87d329365b0c0f78f9552bc7a61c86ccbad1cf408bcd8b0e1d2be96ecc2e2dc26caeb3f36c340caf5dc36d11f7af23cb)
(br 210
(pk 7 21 0xbb86d6c2f15b47efd96663be2e119eed7b89ef6b32afa42de232560fac7e0bbd3a20f74dabc6891b6e1b08428cf4b729678ef6c4aa6c5e29ff12a1c38f488b95dd393e171ef19c657b70b7019e90375f68bbdd900945b15a998037795e852dee91df2a64f878ef8bf238c77b68d25cb2aa4a5790c932b2f)
(pk 9 31 0x12d2a6cf1a5eb092e3d5b5dcaf95477caabeabe303dcf561fe2853ec4d613583fcf916e9411de56f08e1ee11de8b095ded96891976a1bed96a2d55c877cd9413fbbd2d61558acfb14f4d9c5772d39fd09a54d925978e7591cecc40dde2e5b39cf7d20e1db1d7e79841eaa668d23a54fe6818257760a4babcd7e88268a663f37af492958b60a26f449c9355e0ef308adfe257f186d3c6272c15352ba213fa5e9991a2ed8e8b8b62bcee6730b9c269a6f3a0cc273b881df5f468ead4cc3bdb8a9efafce5052033f370d0368a55af6e1986587e7336bdb86529a81929fc9845d6e0960a15f1872d16e19fc80c1217414d254d8ef95367d3c626dc64c29ae19ce737d9ec1c736d7b8cfe9542cc29a4bb0ce32eefea9e715ee63b8fd56712525ce7dd3e435f2de9159cc9426e258a1b709ebd865a45b90990ed9af4daa956550b30b050bb7491c1e7bac4ae30ab95f4a177483de125c595f59239994f2be58809f4abeff712c9991d77969b1f52ec55f261ab3ed772bce73d92f5e4a9363d25175d70e7a5777f0c2f76895a9648504b0ce23ed7d05ce4705f61929b27d83ceab1b)))))
(br 154
(br 140
(pk 9 28 0x1f606df6b711093e465841bb60887e6d29b96c6d1c305f617b94487a4fb1bb6b0c44efa450474a9df9d3ce5abac5fdd255bde41cf83734cf1f2ad291fbf04527362c30150c2c3379df4e218146e21aad3da14ce5fa5e31bc1bff96aaa683e46fa92fe3c27f30de8b07c15d6b77db651258625233bdaf28953ef4ee93de088d99e3e1bb3643960fb1b92cf6bd2d5f2893f80ba210d5e9b99aad77491ea58962b8d3dc694e29c1bbfb7499d0a77eacb47ffa3fc11b2dcd718be1e9f5fd294eaf37086d0d7e9eca61c710bf1f3bde1024d7c92292888fc93556e03f556e71d186e5837f4844dd61bf3ac29a853ed77550595534869babc498aff821f90adc3e5a1e2ecddeeb0bc71cb4be6bdc74fdb615d23ee59414364a66fd28b92178bebdc14ab17dfe17df9afcf985ebb9df0e117edb1ebc2a4ff1087c1e66fabf349debd3fb0522cfe435217cf61fca416cdbdd01078345942aad7678367e29b71b8505570925f9c79cdc2367bde16bc2fd173)
(pk 8 32 0x679fe125af58b5a50c439ed9f55a0a68e34e1584aafb2a22f15d0cbf5533f1bfc731ceef8955db410d38cf725b79741f151bf538f739a135feb2dad10bfa6a338d2cce5a20cb2cb5cba9af59bd9f7f86a6e944225edb91af6f447467a3e7133b125876ce7f496367bc7d21a56619ab8ccbfff15dbc67afa5128d9758f56836a8a44bbcbb64b922557c2433fd2826d4d5842f5fa3f6da2556a7cd75a8ad32529e32aa5a699c863d9eca7c7a6f5b7bcff3de671a4b57c581d826fb7034844353d14b77f39a35af5dffc6e22cfe95616882fbfce3a02b74b7eab7d47c6ea3789bd56ff46bd6b083efa728f9cd5c666f0f39569f04c2e55ea2abaf2d2612317d568d53ed7b74f4ce0dc748c463b05378c719f68de20b17caf4d55db0f))
(br 118
(br 170
(pk 9 30 0x5a216b80d6bbfdf484e3e93b2459b8416d8ec79c10c4c77f49d9b71c2406c2215b133b2b0878da3d47662a68eaa9b47e09f216e8459f14ac4928a850fd25ad79374710ec33f8ebce0bf27d14ffe923aac59fe3f16c351793e45ec316ea21e21aa38888b1c9ffa4abd2ff3d88761092612d90e1286fa56034c9f09a1397fcb2dc11d636c58454e07cd09b5fe99d7e870ce0e1219510bffa4f4d84748fe4b08fb96fccb7e92f7e90d1e9e90f3f9f9c1ed6720f8f73d25667b3bc92bbb2cb51a853d306429dc22e5c708ee7f4ab7483ccefcf359f10ec23a07abc425e4a0b2cffe933b3dba2b41fd3d313ea7e79c231631714e2536d3477495b8f51ea5890dfe921204b48a5249286ffcfb657de945cd3ff4488cee1a3a5bd511b5de252fa6ba19cb3e3d2e8eaaa2c3c953dc3f4711686d707cb72a7f1d67c1eb4fa5697124988655287357fcafa53daaa1416b75847709c917)
(pk 9 27 0x31c7c31af0f45b30f82cfe8a493a45fd2618e1e6b9e8843ce4bbc53746a7c8bdd5510b92325cd6cfbc5062c365a3d7e8ff67ba38c694f087c82df5e25ad3cfe4c747719c55504ae316f094f698eb949950cce32a261a13069caab3c564aa3087f4a0697a35ba67834ab22533d2be5b0ce196a35557e0b5b8ee53d2514743d638b8ce0f380d83bac5f53e8e14a54770bdaf8718e7d3b81b0e1c43562dd5596df87dfa519e90f94f166ba2c165a42fb04492666638790a433ce22dbcd0cc98d83663a067e6d7abe57bbc8b31c5c5f932ff91f68f6cff07c1a7d9c99a2a4aad1a3ab65277a181f2c4d70be29fd02592933a3059167d824ce7f0bdf9d4e4758c5cafd3314a9edc7d068f767ca909991de61cd7abedd21fc8d9fe7e1a54ac4ee3fd54e4b28e4823cee3172a6767cd6f15ba48e2b24717d28d2660b5ba488dc9fe8f1a0359f40964951a4667d08daf533cc29a92471f8ee7f0d93125181f265953e38b991d0ebf09d899cb7aafa8b0f254365948a6ad9099f62178e9995eaa7d8a77c228d0cc1316791b2bffc7705add245c5658a09ace4367d84d0a068d33e94434f85ccebbb1c6bebeb66710eea1cb))
(br 106
(br 145
(br 123
(pk 7 23 0x337395e8e8757da65ec6279264c27433ffdd11e9f5520f19023f36b8cbd9c73ff3c562e7fc049a2d17d70decdc8a7817f24dbabd29369ad636c42ba3d284b67f6bf195e3a1ff5eb1379df6f3bc412b69a26d72515a395f663d3c64b4e37b5c572f29d69c6e43e2097ffe6bcd5b6f1d18ac84c1f73)
(br 165
(pk 8 27 0xec79ca4d242ac78c9a6e11335709f9916da1213d78be9791c7588eb77bcb717c8efd1f163c79e25868f28606e30fc461316b526a66471d7388f7e43f090f813e30923117e9f2bf0260aeb2bc7d97cb7678b81f6b1daf8e3219ef4dd3dc79c8c2f4d2b13591f7d8ee9bc67be3ced11e998efa555032eb9788eaf0b9596e7bdcc31fcd59e418f9113be724317d0e7347d9e0fa9f39d54f7a9e07c23fe9829aaa7daeb439c6fcc2f16b70adc34bd5f20bde024eb77c406afa188d04de3a66f179cf15ff4d594fdd)
(br 179
(pk 8 25 0xd7172be9705d98cd689c294da6bfa8b1d05d99f56bfc9b87c66564de3fe902e57a0896febe3a335a2da7c66568fc08b1174105edcd6ff07c751f3d428f4a5591c31dcc707d3721a09652d182e4b3353eeb398fb38eb77fa9f1d417bcf25f05c189ac5cf27a52b0d7c17833cc0d1abac57e5d3e7a4acf37e57cbe791dd5e6ba3e2b7bcc739a10849a9ad611fbc28d412cbfc74cebe17fc60ffd22e6baf941516a72dc7ea71d93e5011bc241753ef79c71f12de81ef1bed7c80d1aa7404121f15cbc17fcd583f05ebeff07c7f5662beeb29efa6b1d71f94dd0a5a59559cc5f079d4febc2b0b95e7bda2ab47)
(pk 9 30 0xaa3dbf7c8051e945afc0a73a5479d0e10d7f5037ffa51c23ac5c9717c74fcd7fe4905015554e9ef8c3d78c2ed1458eaa9da66825c07af14fc629428b4640c1768a5590170152d7ce753e5d68d032038d00a2bfa3e55e0babe4a2fbc257adc244f3c6aa9ca9caff1a0657a9f8f86ba30bc6bdf2c03e8554cc22a7de95851e746e892afcf7aadccf2cf959f569e4cfbc220b9df9d514d235511c0c957e220ba06dd28f90cf7b39683079dc6ab479d2f1d470046be95032bc5f3b49c2734c2ccfbaf29f479ca4af4733d4e0fbc48e4bc72cb66e151333ecbdaa9db5f2bc5058185d6ff5f4a53e5a7b27b57caf17374e3afa9caf9b8972bc2f165915e8e282ebce62b17cdd5aab8708cd6b164fa3d82261ebd3d8ad2f57d164125dfe471dd0a6b40f8ce671a535c34437ef120b7564089e62d1bd653c8e9677ced7f8b88cc71dc9569165923d505c8773b30dd4241962b1d68c471dc561f2c92bc54f84b162e5a67a2045ba85eb11e0aadc65a0d332cc6895a2595d1d3d))))
(br 136
(pk 8 38 0x3d35ffb3e35de9fea247ae73f9da8d584af698f77b4d6512d707d564a738b09df8feef0d224fb64ff17b817ffcf44d4f1cfe142f14c20eb4592c9bf869542365de5fe9a6e39c75cc217b809539cd0aebd7a35a8e7099240db7625aebf22cad6a1587e3ce67b864904ebf8c73dd639d5e39cbe71a3aace653ed8c4db45ad2d9d15e48d7ce64a2b2d3d56b06459afb62dbb283472d590e7b6c70e34212d3559eabf2db496ac502733fd294f78a496475c8fb39c4c75559eb65a4a85468be472be5e22daf49068445bf495bdacf96f34978d2a769c63721d74b66b4d3d52a5d0faabc56a63964f4ad29f558d1d5d657ee906874b6bcbad1dba97b3)
(br 141
(pk 7 21 0x851894b4fb15f956de6e86b4f26126235a47e7d25ac16fce72af752e139ecd797c43a9f4fa16d8874c535445271a79188eb027ceec14ba0d1726a2dcb556e85de6688c2efe20a17216f7eb19854f9d)
(br 135
(br 155
(pk 8 27 0x39b8f448d243a24ac7aa32911e9e43bfa0c877d8f76bd2a479daf7312ee3a7c7377965a33e37bfa27f4490e95588fc56f7b173d297254f705c44e37e6b0aee53ebd2f0909691e37968affd23f1a6ef04d18a4a813a252f1b35e177bc7ab8d2a1b4bdaf3ed772eba7b64135e11e892b1ee1eefe15a15de586ca77bc876bc374f9496904b6564141705c099507ce68f8ac52a0abff491f7e67bd2f4a3de4a81015c68fa0cfcd04e671df8f738cad610acfb3992e82bf0d8f769f4f96907774bdaf2604a6242e79689f68863af06d3558473a5c3ec5c98db6c73879c95979683706bf048fa5777f3964b92f92d4878f63f86d7fff40b5e124d469136ba3e844b09b6233f9eeb0f1d7c2d15fa57ef2d1784f786c4d4e7e6d781bf5e89ab)
(pk 9 30 0xfc4aadf1ac29adad142aa5a46b5068b2de37bd49798660a6f830db6e095ff0812e417336e5ef098d8bd6f09a1662508a1cf25a8dfc7f7313589926b455e9eab51d553910bfa09691834f711f4673496b8fc42afaadae53d2d068d31368e9c9069f1a75f7b5344d2b8c3d4c36937599fc3e57c8c4dc6391735edafcb3a789514a504408f1ca94bc273d127bcbdb457e85af269efdd3d47f09538c34508ac3c6d11314fd7d0abaf051d26bf4f12bde252ce7c7be69c703170274c744a57e49bc74e50e9ed61665dde4e4b23add1b41199f681a094f4c27f3d4d26b67c75e2596ea9f3971c6968e746b8eacc142e1a69e0933399efb61352a12ab5f9287e227bd08dfa7934340952d33c8d8951f662037f09b9968e97e4a7f6eacc79c0bcb797e74167de221259fdb332d06abc52950225285fc7f927aa08e565026f5b06a3ff))
(pk 8 28 0x2f48c4754ba83290bd00c1f04f19f7f53d96cbed32d2bd1a4a71ac60deb5e57f5c8f6e09f20a3348fc0fc515f2f3867bc747a6eb8eadb3ea52930cb66bf8cb7bf9a7d2df1b90d89a4aac24e134bc7e9868a92cc41bd1c74e186f56f7fa7dd7b9c68e379f6f75cd71b3eb34514eaa72971ea62950fa694e9e08ac47baf44667b3bf1e8cf44e6521b8cda44c264714f30235e3dc3ea4dbd7a0079e5fd85fe691eb416dce37fb3d5608e96c5edb1df41a3789686e52627d5b8a3dd6138ffc8a96ccb6749626f7fcd29f39d2f7185d1c664631aa4aa59d198e76c2e45cf26a7d97ac23ab271bec130c3331921a7f21)))))
(pk 9 22 0x8b398845867dbfde28e131cb5e61e93112ee8e40ec23d6905fa139a63968bdbde798f3d3c44771e6e23b28b7cc8b92456384cd7f9c14f2e76c46819fd1e7871f65a390323c18e28b31d6cf6eb0f52aac96138710a587fbd45c3bccebce71625013d6b85b850613672031ba33799e9eaaa679787ae419ce65bc4fb798ec95a0c80fe81666bd551eda8c77cc71591d79d18fb0eb2646f33955916f12d55899ef5afd3cb39d79ce47eff6382b9784dd940615ee11c61c96f9dbf48717d40c8f7588eab2567950fd152433fce5ec5aff540a020f88965ea25957f9c47f2ef2a5b163d75e22dba71f27abec46b5258307ef56384c94da5d3307d7a497f10ffa0ce216109e672cf9c5065d1dbb964ed7883efce667d96d518e7926b163ad799899e84df4d12852b575f1ce33db18e7a5f)))))
(br 154
(pk 9 27 0x1fe46822addc223f58adc3dfe7fa13381ebdaa8a954a9196b09bb562cad20c68aa9562ff6b92d5f444a7a151414dde94b436baad626f7d3de8d77b63f33a457d6b92f187b8ca333929ed717dbc86594b4566a458fbe8e70e948b6cd77d5ae38b1aeae17f456d66a5794a6a1dc6ea3a8cda6735a6f2ea69acf4f18f107b34dff2ab5ce746aeeca0f4d41252290d011ef2cdeff39a3257e97715e2195f571eb9d1ac22a35faa5dfc4cc166f2d2914b5f8c5f4db62ee9566b60f53e8f9ceca8d03df4ea8f4434739289434e474ff0f10c1e873fb31cf6119ddc0d03ffe34670c50a35771d769d40d913de37268deb22bd6de92aa55588d6e092c97fcf7a2e28836d6e46aa5ae62abf8785b46abe906e959f06eea842bccceab137cb38e827bd4e52cfbc59bfa128a43796d7a6bfb93c222ca76d75b9b5e179bcd9418ef7fbd20511a892d0e7e12f8374a17e588d2d6196c2d0cf483d354fa156155aaf1845e5432aa35ddaf059d4fefb0e1fd2896750dd6d77029e9f0fe775e72375e60b5f12a032988fbdeef0e1c7d1a779bd013aa691faa586538f3a1d4fa2f3)
(br 140
(pk 0 0 0x0)
(br 118
(pk 8 23 0x1956253c651a4a5284cd9f19ff8eaee7f2d039adff666b1ebc48d6d4eb107915652a7f2617003fa750f51eb623b2cb10880375399151f0bd9b3fa1c74b762cf96d7caa9da47fd733cfc39ff4311df4851466fe26e3522551f66592c508fd156e699e8fd512d091c74b50123409c9b56d1f0b84517283e2c335a43452916d522d9444461e58aa96514f466e55f1d191632a40a3fd2bef4a6aaa041eca5a324a679dca7d0f8c753d42f53caa3e81412bcefa7308b3231e8c83cd2cbfe11e29d502caaf949305e52ff1e549c4e42f19557fb9b2a9c86b12c56db0d05c2dd5dd4aa6e96837fa31091a9468c839cac51dcfe7abfc983cb4261a5d255fe5a3d5b66453a2372c7)
(br 155
(pk 8 25 0x198037aa5ecfa059ecdac4315b9ef824aebdcd23f061a598b7823a64b5892f05a71cce925548cf378067716acd4e5234f69951bf8c26196e518ccc31a4d3d98bbdec7e33ef137cb4a8c31d289f7bd8ffc271999319f669a83f67da508a6296a819fdef11562f7b4acb33378ea62afdb0eaccfe7be0c592c08cb16b330d16ff1d0c32d6f0471260b13e5bd335fae7267a6ab11f95f8a523b8cf3e5b3a45abc59c10d02b67de8fcd26f069df69fde512b12e8e97b39cf080ba2d717a6f962b70d027277da6809b562695708e74067f0b9dfa2128bd7cd11c39782b5fe400c0520bbfb8426a4045bca562a7d03239cf2c7407b53b5c57c605f5dcc111ebaf2f0f)
(br 125
(pk 8 30 0xb65a594357a05349a9d9ec48c5a26d2f6559916e76999549b0cfd1a2d722ca319ae9ef7c61ce2916f24cda4ae312e2899df29336bc5e452b098f6dc53a2cf044feaea4508b787b7a6be08cc872a841953d5f329367b8c7e1ebd6c6e0fc868595fc1eaded3c277a13b706f7d599c8f4da3f3f91b8c3cf1415b1eeab3a96a359ec4aee723fc59d0127d0d2bf7a58ce34a67bde4407e1255941f75805b652e34710c18ba8ce55758ca510f5e4d8b6535fa2079d1e9cc4c7c346e338ed868d3ed8f4cd9bc9996be1e9ee230d0883ce52a3a1b96b3cbac7)
(br 113
(pk 8 22 0x22061a5e2c7a94e56c8c089188deb162613595b19311d0359fe322ce90e49566426259825b06a34cdeb1eb1259aa19f8b26e3233fa81ae18cadcd35e927ca5a65a809a59e62d767cb73431728d1d06935b502e1a3ae35b4716ab6dd3d62d046238eafad54ed115b3f5cb613e530ce2d354d5b91f4f0caa7428d34b41a323a66c713564cd566f6b9b56da7908dc177f)
(br 107
(pk 8 23 0xbadcb1d135b91c4300a8b1166421b9c60fed8dcb48c179fa888ff010f00f45abce956ebe0991a5888a78b91d2f2033dcf7203650b965fe6d0566d4e9a7f0155f211dc4301d116a44848659331362f3660a8c01bc57753ebc470899869c647b5098cd69e4ac2eca739758e0c73de356c39c8c3cb5baca3abd06aee2d938b25e2fe42f64c0308dea94b647c61ef6a7f6bf5c43036698f893da40cd746afb8c3cba4b218681e64660f689d10c1ee41bbc242f6b74ef8c8eac9a2108799aeee18352a9421bd5fc59b5234421ec735ebb8c8646eaa6399dbcf)
(pk 8 29 0x8bc6f52a811fb128ab531cb443212aea81ac710d8db6f70efd7cf4ebf183ad2edac88a8548c77f2e8bdd15b452eac52a2e189fd62952941ad4a6e32ebde2544d981e8d625ec13e8a6b369c74b57c6695489c736b4f08a2cd1683d64625d0e3934233b510a54da812d0c99e1edd18b36247eb14506a6966084d6a746b93638434257c9968ea9f8c73bc42f2196a0ac4a6e73c73d7a39cdd5f5dd2a02a329e4506ee89c31ec43563a661997b7323aeb2957c9889f264726a0f41554b588d229fe7c20d14f4311e788e9c53d680add984f4990afcb2941cf4048eca2be3b6084987b12aa0986806c145acd94ba8a9a3a2f6e8b))))))))))
(br 141
(br 178
(pk 0 0 0x0)
(br 106
(pk 0 0 0x0)
(br 118
(br 192
(pk 5 17 0x9474cee2632bd5f48a0bf653daf96f2275b7faafc7)
(br 198
(pk 6 21 0x2344c2280bf673a9d9e755b1d32315dcba8d3913453f68d7cde98f0ef918c9efe58a25db74b5561b)
(br 72
(pk 5 14 0x87fc1e9b8eb5ed86175b09df98ccef0abe87)
(br 186
(pk 9 29 0x56a721aa88f3a9f6e229e4cbd8eb0157d43da6e828d1099b2ff82e27e4ca1767a0200d4eaac6ef098784d486e93edfe4cca08f555f9cb0de4e70bdb0acff710db74d2aa0f3cdb4133a3026324e8f4ad79ac5d114d1f9e5099b630ed7c268f085485c018f4edcdbc845e2a7822e4261e58959e0331d50ea35189bc79d41f7923b6e182e1f78d9955258f4d391d0689dba44acc6e94d171adcf91cf6c1e089ed33fe03e275ec3227337a9c96c3430844991e393ca5551723dc41917754d2e8e80a2effbc41a79275b6bc8f1d6d9498c4e4df6479d5e48f52d785e293f07867fde2cfaf8e4327294b64cba03549d1993a06637e71ebc5e430cdc9bc106d1c3f8e1cecc63197de5d488ee8243d9ea3d78897dacc664c714ac59b96ed798e9c8f98da475f23f23c5cff0b9383c3aa44d617339ce66647abba09284fc9741e8534172558845143ad226e405dd51a3a4b1e39b1a0d53c90e4a2e8f10e6d5f0897469aa0d1d83f3cf1de50ecf460ea3cc9cef2476efc09c8e35158c2ddb9c50346abe778f73a9224e31ff834cd04ca483e464cba3a5b9b8271ae4335426ce0c6343c2eaf)
(pk 5 12 0x8f0790b5c76d794891277e5fb387a270e1717e4e8266674dd1e8f9f683635b)))))
(pk 0 0 0x0))))
(br 180
(br 88
(pk 0 0 0x0)
(br 178
(pk 8 27 0xae68eda67f198e86c3faff764e19bc2e927d8d86e67790d0e2bc76738bbfe3c17751be69f6ac77cabfa7d3af8ed8cdf62ceba6a8d643d33ded8c418a7ad579de2d928f4055eab787fcda4d8b188613d2c6826b90cf0f8c53f3e3a1defb3f9b3e8b29e6b188baab4c5a9df9b83e17b98d05e11df3135a3c6c3ac786d9938f0c9199a99df79fced1ead4d63a453368a2b5b7349139fe7bdfd1d5ea4bf8053fd230ea7493dedd4e19c7266a4ecf1dccdc50a256e31e452690ffe70ca475f514571e3f21bec523f633ec12da1dbab51899a48f54e1b69a689eacb7ce218dcd7113cd1f)
(br 54
(pk 9 39 0x661f6866ffa523e763203874dc1b6755929b3ba799c34789a2844e6a746a3e198f49fb9aa8273f5b92aa99b3ca4de7709ffcc64394add5502b18f3ff619de9a2f5de56158a2051df15f3b5ee3923c6cef1ee093a8e6563bd2b5ee851492a3c2f3f3386d79de40685159ce1cfa42d7ba692efbd0a7d92834864e6315ee18df390d0a7a5ec2ee3b27c452c9bdf394a87b2182522270b8af05162b2ff0d901d7c22dd29b807fd3bdf9ea6d416bb79c057f85ed7b123a093aa6ee215b3390b8fcd73583e82aa0f1d334d7fa3d8d165fe51de7ce361598d4873dfbf67d90e3672aa8613c7c3bc6652773aa6a3c437a85d541efd271df375ff8e8f83d176c21fc7fa679dd1faf8bfcf0fc2516cdac4da02b29c4ef07cb74a17a3f140d25158f4ab1e8b114d88ff1daecf47ce74598c561ba71f3c69ef3ce58433ed36ab2d2ec77beabe8aab31a5ee88bf785d2275139764c80d828f1e58881b7cece66dbb1aa73cce68f9d86e57)
(br 123
(pk 5 17 0x1083cd672d73f9ff7d69de2ca5ed55152c771eb0a02178df1a53bde75)
(br 106
(pk 6 13 0x4b414bceb2d6a436b92e9d7a6bc0b1e2613ada10ac440d7b227af96eff2e9487897ae0f06fd)
(br 118
(br 84
(br 186
(br 134
(pk 8 23 0x3d4a4eff53484e4742f093e6663024051d213f409c43b98cda3a721b014acea21ca66c6c38f0da7b3bca0b0e31b86e6438a4ef54523f0bd626946bf673b29eae3149c6a238624f9b4711f98f3e287a99b665958a298d4e3af1aa8ec78da846dfa369596e0f8fd9bff0878e443f817f3384cb1e0940c74cc36aa39f8c09f35a2909a4ce4478648f1ebcc61f6e64c3986dc5d4127e34ff779386c3718f048e9c90cd2a70614263331d5b41e0bdf3e336fe185ee6d127c98ce6243bbccdc54a3c5feb6aaca830e75159c5fe6550280521f18371a093f4e8a4dc84d666594d5b27dd)
(pk 9 28 0x197fde291b73307a6fc630dae6c9089dfb33cb656e733899299fd1f66771ee82b420f8d2d9d0adc982d53f682363ee7922a4951a9b150cb122a9650eee2bf409de71ffb3e111ee0f417de9a723a4a8d55330d0e30f789f6029c9636d17ea34faa742078885636ca1755a88560f3e9f9fc4342f114f8d40a9d35059474ef10a533388856c42566d13a04cd95af38932d8b86d55143e6b89c6bb107cff7f7896e6a342f409645236a709f2886a88d386fa9850a725940a1a6ea7d79fe22bf369c42e66ea2d86a299aa90a342e1b731ea57c9bc535d4e7b29998280a1b6bca4ec8fd14ef6d1c63f27789c99ffa699ba7631c4569a520f9de29eb794fe5b98f3638c09b473ff3fd98715bb73fa6a87b7f83e77bd4b1389b443fdea44cfe17fa1492c38ee2b55457b6a2678d8ec0da78f))
(pk 9 27 0x7f84e8d09c8dca3f3936bc49498ec585c3ec6f74670aaa13c7915ba3f69bfd8c3b5791e721a21878d93f70e77dfc2766fd9d456a7218d929d960aff32befa8777bef15e0d85c75df1df1a664a4c46ac4ef4c27459c4da57a09ea9a3bb05558509c525ee6f9c579aff4ced84c13bbe0d142f388fd6db0d4ee187612babfce485359eab16170987b61b756c44875585da18ee5ec22b092fbb5f46bd62643b75f6f4a9ddf29fde72d94f53cdcff3fd836fd957ba689c0c9bc282bb71e386ec897dc2c14217d3d36b3d15fe65aaa9a08b93185ee9b8fa4e1b36c791febd326e978c8b330b8c626777fad9c74d1fe3ce38a0feda9c4bed8f77fec339c7f70c70df392b3d0c0dbbe34d939a917d48a3dd4f19d9256c312b196e14d86ea779b2732bc26cc3af1eedf8d73b428e92afcaf5b67))
(pk 9 27 0x5a4a3be8f96b4cafc3a18958c43d3ee8b7c70acf1f7f1a3c85956e8a7785d4822ea733640d14b98459c28f8fd942e42aaa89fc7323dc8e8abdf8cfe3dd3554911763451490f228606a5072e71e590790996db8c22b116f6e28e727552050d4ef985bfda87b417de42aaa77cdb23983ce55f23e6f1a14f5bc7bacb0731e8d4129d2cb3f899e23ba6bfd8d1f4521aad9877eda1c228d1d29aa71df14f52b42449c2242f6aaf1d44d96981aef319e18fe9452afe79aee6667551203bff4a242eba644f0c420f4d4af38227b84f1e4792e9a378c539e29dd2454f0a753bce66c99c4f8a7450d3a9ccef6e98ec2b6268f6a77de8d6781ae59f96b35145ba398b9fd1f4d41a1ccf43374d64340d6d3509d41eaaab2d5785521632bc772c1e1753abe7a9d53514224a4367))
(br 81
(pk 0 0 0x0)
(br 86
(pk 8 33 0x6bb2a147d5564a7aa6a45c50eff34824eab70bd4e811583d7a7784f95345b28ade284f24fa717d8852856c72cb61da873bc6cd28b415b83fe92ac30a35421f28ea7b6bc053185e8149451c49cd27ec6d54b2fa49b61eae34e3495ade5c792cc62b4d55969b2855521cc69b1ea42e09c8726d783d6e13b6317d31cb4bcb62cc3e0a2acb584c65aab364b2759973613a1c2efe8b660e3c919b718a3f0fdc87f0e1c78aa48b89078aa671e26090bd4e3f0791509de1fbd6f4ff3364e669a52aaf1497f14b1cb70c2113078f471fa6685459df0e4570c863a33d5259592e4487fd99b63410baacb7ef7ce3e742aec768d)
(br 134
(br 186
(pk 8 26 0x86a4de7f210bd0272675ba3c87cbfeaa331fffc8528ef246d80b2137b74e3d38f7ff33add519224b31d2bf1e631c6abb47f37bec1886ca3dccdc6637dd309c28c8929f887425272aac93e9edc63f5b3312db9dc8f9a651d3914db210bdc9628ef37bc38d89a65ff7f5e92948ea344d6ab669330cdfdea06f2ac5de5b99bfd6477b2c921e7b7529c918771b4cea1b295ebe8f53bffce3ad802b8a494ed2d7b28e236fa4e5b3f4f6075cdd3a0c0a82fbcfb5b33a7b0dbea1894ccc6277d39554f6b69ae30d9c33bec31624f61787af61d94a4cbfe4f67e9a8a1b11ffe3f9f9feb29a7fb684c3c27143f7fa9f49309624c0a7a41f7fa7b058fede3fa7091c31384f372b)
(pk 9 29 0x7e7f08498f568faa45ceab09df62daa69b910c5ee0bb4d281b2577dea6c3fdbd70622c9c77663bf6c3ac18eece58bbc5a83fbe1c83854549469b2a71de2c8d826b7379082e56368a1bc6fe8ee0f21bff5c43fd9f7ee1167050ad829064d5e3be74ce47c2885263bd342e36ccd861bd3374afaa72132182efa4e3b9c47fff871b21d6ced9d8dd4d7fc3ada91ff6cafc53c4d6ff539d4b56a2b1fbbec141bd321d6dfefe1ec30ea87d71360af0c29fa70342837162bf1649f44c3c77d8c1b10e9b916cd5510e3c710adfe77ebb5e6bd84da658b35cef8afe8ef933b21dfa7031df828b4750b158d9629a2dff182bbcad4e711f9f512e367f6b086303d86364360f9ded6141b74842b77d351e2f716d0e14b0843a89d75c53f0567087e30bc32735c77c53860f2d3ab3e9a9278d56531a067f4584e1d494ed3189dab53be3666b3e6b788f5d74af516133bc6c4d2717b8efee87e0b8755079c94a5e3))
(pk 0 0 0x0))))))))))
(br 186
(br 84
(br 170
(pk 8 28 0xb1469af16b82c4d94a50ea7408ad05fe6bd9e35b8600d55b0c56ca2307f367d87027ffcff115f8f74332c782bb615a0afc34ee130a0686d89cda715fa3dd4fef25b4dc8e290e1db8a5b3ba6c3bc396e496e9c275d24bc8ac8e3b8d813b87f4dad79c9086c3f47538484efe08ad68f39c8700febfd0a9aaaa7b69210dc504daff277a90ea72d938d6e39563c6f556b9fda6ff6c3afbd65585084fc4e1221fea3ce5feba7b28e513051e91bd33b44e477b270cf4cdc9736a9d35feef09f2a06f9c43886e1a68acefb64da736a069247b504fc8fd4e26d0c0fcd3b57e0d5e8e86e7f7d0f17f1e9421d8b5d6e7565550affcfe6d07bc9d85c13a6c294d95b19ef)
(br 134
(br 153
(pk 7 22 0x2bed79cc25af9ba876f39c8c8ed79cc3c931554868d0e5d1e82d4ef1478ee6d394d1355b61cffc9c361f89fd1bdd456199b47747e8918deff26751095aa91c7e673991484576c7227159bc6c7357fe9af7fc39443ab51863f624cdc51deffd248b1e454247d88d27fb3271cd9c3b6c6f2e9089c4bfe913aa38cfe84573b6b73367d627f7de27439d51a471b71)
(pk 9 28 0x2a38a9a06f55f1dd254e4d9086c8fe88c0302ae470ce91c33b8d7e223b579411d4d15f537ecfda17f932c4b1538f06c4dfd4d47a1f5e48ad51e8e3491e4353852a21455f07c71a8c53f6869a6faa38ad456b1369bc85d4c48fe4db2f634c626c8355e4c6fa1e23a444385553b484363af2ca7f67d04c6268d271c4750ef6a4a9c9b3183c844e94296bfc27f53a48ada2bd10a93a25126a3c9cff2187abe0580660af090cf58dbca341e7ad28ee92786289a4bfe3d277121c9b4913a69fded344943ea895e94d0d94ca78d417fee8018ebc4ba5347a29fda3f4924347a091edb32283f0bda6e642bbe827521a448f9aff06cad26d8175f3ea6c5bb8bea4a9ced7fae928e6a4d086b7f8ea08037368a44ed419d4565d2d8d9ceb157d34b69b2da392a32d51474861b494dca5b07c3c736367))
(br 133
(pk 0 0 0x0)
(br 166
(pk 5 20 0x291d63469b536738ad04decf46bf63a9200c22cc4e8f3a964e2b6bd)
(br 118
(pk 8 28 0x13710c1e8efdbc91e545f40fb16ba3bf70e07c69b48136b31483d94b2b10a8a629f4875f2fc9c2212a19943415237ecce633f847fc52d71d4d335899e531e77ce4cbfe428245fa3b83e270bd4e3f35e86297557de6d96cacd2ca17bf6a760a5240f3667c7d52ac51d26f94690edaafbe9d46d2631b8e813beff5b2dd8844b22e0e868ee0fb5e5781a8e42463926aa8a08b381a8f7f89c5f6781baf339d4d76c7307aa8ea9e3fe3d9b089d4f50a8efa34e422ff29e2e5bf27f71)
(pk 8 29 0x1e198799cfb4a4110dbef56d94372a9956cef1d588115bdb928c1652496f0d0e77ad79b4e437379fd6dd4b687428444367fe2d9cd39d85ead9f67faae6f0b2e72b17f9bc7603e09bdfecb8dc6743470b28da7420e8369c1e73fa246da35e4fe1b90bfcce697b95fee630ccb893ff4c73877b5a2afb36251ee12b99d7fd06e27fc09bd6233a70b7b687379d4972b391beb1e36d62477b506aac4a9d48e7972ac11ac975c11469d823f4b22366da2b63b3d4ec783c4fd0a57b99da6c9f6fdb74de3b53abed14d49aaff632fcc671cef828de9df38e72428d34da92232937ac48e77ed99e76fa39ff0ff464702a181ab6cdbfdfbcbbcc5))))))
(br 154
(br 135
(pk 8 29 0x1e66e473bc224067ea11caf2ecdc0a3a5867395cfa79ebca6411c5c8b39ebd847fc2f1e9492ef4bf6a70797522663b0a258f99e1652a0a9f7883cba8ece4d8941e6affea726d068a6d47d04ef9adcc691a7d72847d72423fa34ce94fb6d1f2394b99e2439a7d0cdebd5d06f49cc8e2f95e8533634e785e7317cd682fb14a5c83cce4525424da9ccd9d47ca6c6539fc4721e5c9b089ef39a1534ce1c6723db3d3da02768f70bd82abedd4153a3e6f294543b19e2f31e8c73484ef643b5add52d955ccf375)
(br 163
(pk 2 1 0x46b1a3)
(br 153
(pk 7 25 0x2247bdb71da6a9cae21ec1e67bbe23814048fb10bc161b88d6e088ce746a15fb4057af7b0bce9fc3f23aaaf47685432350a6745478e73a1d4311c6ede22a37203c6ffe21a08e85f0f663be11751df19bff413be179d7ecef0dc7e117882cea65dbcfe6c8bae6e943b1a9a3786ee446f89ccf18f252614722a32eb39db17ea8d942bf39619ce9a3a86f3)
(br 159
(pk 8 25 0xc682250f3e677b78a0d22768f58be972e8a3d1a6f38f2344a73fd5e92ad12a7c3da6fdb99370d2049ba063d7473f69e90a4dffee4eaf69decbb4e25453aa6c0f850f4bf3ffb4cef0692a9b4694f8f538af02f23d1d27f079d0e836d8e5e668f695c39c7fedbafa8f868e6740d4ad33f9b47a9aa626e9475974ed48a9f4d298ea150c5dd7b1a832992e3d42a0a3c79fb5ba3a4dd5)
(pk 9 30 0x14e6f963d623f1ce54ae6c833e58f8560a7fe5cff77c915d0d23c0d859a11ffa180d8f3985a3d8bd53088fc2f0cf15897ed0c639e3386fe21e714ae53cd2de23f22f6fdbc9ceb137bc4d93c50c455ef2e45ff1d95727082f8f08e6f2f71d9b7e8e61e75410f3630f33185f1a8ccf238223479fc7985ec797106f42f47d2a0b3de7f2358d94631b8818f3f9ef0bff62fb98c6de2358e6873450d4a86e7f4d37b899e8285b64181b04ba2bc8182411120f4dfea9b1a46a89035e93b506d9358de621fa0c2906d8789b941b878ff9eb103e3e07db81ede655708822835882d1f0462868ed7b63c0f711943422179bef48fb60441ece768f7389decf31ea160bd40d14b99bc7f5573fadba97a828754aa5b10d2a513a81bf5eb469a298f4681a3720bf8d9f28531d388a3ce3c8b0474aadb7ecef5391f2a5d1ad28cb1e77d2aff853b48f8d3a9ed633fd0cfef2fa7439c783c7505fefa3f67cea7f31a6c03e35309c57ad35baaf12dc1657ece7790dc9475fe5d2347b9)))))
(br 178
(pk 0 0 0x0)
(br 164
(pk 8 24 0x1499be899543c17ca2771bfd02715896422755b273dc7ac5eb13975026341797d0e76d642fba9992a1e5dffc5b83c7cdc53d82d02697371ac4ee7f97587a50d3fd1ac4cdd53447012c49aa82394958f8fc9a957f098eb2a5ed9766d023dcfe8f8fc8dcc731fe544d8c75bb9347019fcda63910be63134dd2a7fb8a518ca47e27147969139ad224a6c8fca477f62c47cbae385517644a8b9054892227fa11f9cf5b43b8cb7232106ac4cdf5012ae5139ed0d3679ad405)
(pk 9 34 0x18e2d0c69da212691336e718d74160bba99dfe824afd0993a6e0d0219ec2708b3d0a8a9bb5eaa9b69115367608e505e3415b4a9dd91972b53814654da6ed866f016be0bbdf16409369155234d7fabecf650d14efa3b8b87f184d1a9acc8d20c2e4df50a73a083537bace35539d3733bfd041e46fa747d8b67999c61e0d8f8699b8f4f973974d9014513e6853e959f63efdbd933a182bcbbdeed48b14f6e1110ced95a7909590b2a778de5157c053f522c5efbe93ded793642b7494486e432ba5bddaf29e7bcecfec8b53baa3e6712a752be869b4535e26e54eab507f929df86386560eba76bdfb764a7029efcfe339aeb2bd77b60bad8ee66428aaa433387eac87512ef2d7a172e3f3f5b67863b078e96dc98d4f9ef7992257deca069b9ce786fd9099e754df1aeebad1f332bcb31e2f8721d53b37d3b270c84d91c9377f97de931974fb1643e14685cfd5c66e93d27a768cdc898e835e2171382ed645ae9161ee3f233217a40f7d2caeb9b94e2ee3a1ec42661707a3c8659d12219ca3df34d82ece2b136dd246674580af0b2e7347ea94494f3deafa5)))))
(pk 8 42 0x6e1e98f3a3f6e6954fbd6cf8fcbd9da6b022ff665725cf7aee5ec747eb239b3cdd220ddbcea1f86a6a199d011d9ef67d628a3ada65d3b4fe6b2b9bceaf29add2678692a98ae1e3ac584a67fdad199566d2f6911f944b057f0caedd2756ebc96a0db1dfa0cfa9a1fed3760a4d0eac92e0d7996d741e87792d339ca2e14c642428ca374a753cd34ed2daa5592aa9e81ba9b05079e6633339411e865c7e22956d4fcdc85e5b2250cb6d5cc6e6f59fc7a0dd0a226726f068fa1de53442d945a3812b35b3f8444a1f376e9364ba9aaad7e5cfdbd25d5b67d10cc423707bd63d4a3a5a47c2a2d6c575312f943bed390e553d4d854771313a5503))))))))),
(br 145
(br 143
(br 121
(pk 3 5 0x368cbaa52c4f25)
(br 155
(pk 4 6 0x5d1bcf36975fccf86a82cc72152d)
(br 159
(pk 8 41 0x35cd16b85b3ebf1881b34a5a7e553bd6573889400ebb44a4765701401afd22310693c0a8bc52e4ca725d36c55bdcab390dbf864f47f6bebc314d3995027a50bf2d27c3fa6eb827ce3a2ad7bd6955f9c89e5d1ead54e6dcd8f21652310d549f1342b4cf9c7a26c6d1edbdcbb6c0d05e792dfea70f69b95e6f6fbdba8567dfb1de6cfea8d25cab4ad52f7be576889e34c112ae81a7a5b00cc061e9d207499b6163f0c6109f06254a854ab8b65255ba3b7be5725d06278025d3882a768f5fc57d73c713cdb343e742a52625468d4f226c125de9f265b73816940282da472fe1d35605e78dc9)
(pk 8 33 0x339306037348b39df1e95dbacf4293a7f2d13889e7680319b693f368d2a44b2616488c064e2a05bc713c7f5103596fc1ff98503420b56640b13821a4fdf39e74cd3149d2a713ded6eafc7e099b522e54edd4a89e38e1669d581669525598c54ca89f38c112cce1a97b45563970c9b92493d09ab88af955c0d2894716520617e4a7c246edb3e3ec4dfd063f8ce4ffc19245e6492528974cf9c7bed2361fab9577e4969949d213836dfecf9fce868d587e67c99d047494e6579ad0a0d41eb84e6824a3ff344ffc8e794d34a0b41358e835231a796ea0cefbdf1eb3c62b455a30f7d69257b3e85345ac12731f506a44162f9699ee42a24a5a2da76d7ecf488e919246434b51aff67d35ae7f5d))))
(br 135
(pk 9 34 0xcd2f653e6a7688ec0f24cf7e1a93e55889fd43095ed865f2940e3511c68cc0ef7d56572e85d4e7313da29ab203a0ce9682897275cda05d2a8c74cd0e1105bfb36d31740719f75564320d2867b7ef81be491964d86a8c308e9336f8cfcd8ea599b28fa82d488d12838f50a5d4d1d3f8edef99e4b4e0857f2d113d067f4d78e7e254df7ed775459f17256b8fc7a6b794b4d12c11d118fed88c610ec059b69be71be173288ab68b9ace202f0e526694657742a6a9e589a956133b2df81166525d1e8c7c8979480cd27165ce68aa9c0240d6a0a2945e446612a996120385cd7ae39bcc684a3ff23512e3d338cbcfde43adac8ec2c075f95ef7de3b2e874ab5e6d2c85e5753c0465c733fb6d1252b89693e77a15f799783468ede4071a9e518cba5db369651a76a6a0ded20c976ced251a55c5da26223254295de75c4ab6857923713282c717e19516034cd56cdacc129cc5c7e0e3b7923b5921986a0e0d233a4c678df131aa37218a096432dfbdf43995c7527c44175265d102f5e45654662f02e9c4bb67e4d56728095ef429d10a88778e076981615395f53be3d663ac74f9c74816fe65bd12ac9747e80ad)
(br 139
(br 158
(br 165
(pk 8 25 0x34c93c7b70bd2a3d293e625ecca3ff59955c93af724ebccc0545e72d11fa442e5ed5178f9b0fcd23b9732996dccefcca4f22a682dfbdf6bc964f336cc93af732f015d1a74f08f285e9534b36a8b5e808060febe69334bd010ffcafc150061634afcae5edeb0bcee1d78e3b398eed11d2d32f6809a0b944f336f88cd217b4f396997b1fbd6bf5b80305e79947d5517ac01b9a85e951e99974163bde9252c152ba93ed05679989ed3d7ecaa88fd7a63a9)
(br 83
(pk 6 14 0x77876f8a427d7a09c3e504cc402b709cd2f6092ffc32d1923f9e4d9d10a90e7e14b3054a23b)
(br 174
(pk 8 36 0x7350fc2568c56fc5d96836997e2e8c7a003b73ba14f6854d7523be74d7b7cb400b32de0202baecadd2ece6278ca5ef217c902f27df259eb4498c85eecfa9f3be6b2d6f77bed36bdcbdbd68234d1cbc68c9662df5d8e5b8ef1c21dd245e5bb8e5e8065b84f90e17e52ddfc3458f6ea41713054fc68c93a19c9653be6b00751570ee3fe53372427a0a5b95dc71756f0169f34d70ae8e2a17bdf3fa1cfd4d65ed7e35e2a7738ed3c018af6ed3174fc31e48fdfd43f456f4a492b73c17237be8e17206bcf154bdd74b4977b4df4b69a0c749fd4bd8ba4c5d170ffd60a8f401348c5347af5defc93967925985d34c9df8c8bbba67dc85d24af940572a6ffc809fc7f3b8a5be3ffffd)
(pk 8 28 0x4d2ea6e523f1ea519f8e81ac23b43bdf79130ae24648f7df253abf6bc4b6e27948df01ee1d95613224fbf010fc5dce82bffa63c7056497401b2a9f1ddefb4d0119db8fc4d68be68bdf0c2bad7e570c5df3df145dab715e34947a8c819e39be3f290d528f73c6ffd03f6f67d92ef23ad332ca2f9769546b2e0a94a0dac66ca46cf46b93e9fd9b455a79df5bb5d04153daba6b1ea691898fc4703962ddba82ff327cd9b69e809acb5f4e47ecb7a2ea1d4f8eb7d2969bd97a48f3ac342bef4b67cb5eb12f8e2e1e4c06e6a6b3b44e1b0c0cd2184971d24de0899baf2f7cae6b3121cee7356b928ee7a65d34666335a5bb45019ac7))))
(br 155
(pk 5 15 0x2a172782af7d7e1797ae22bbf8ba770d46b2eb3ea45df237d18df3a0e4103b9)
(pk 9 39 0x1880ebadd32c834e17b23d53e6c95e6f67863ad617eccbf78bb77488ec510cb386af7cb716e1692603006f7f28ee7be96ba85b62eb1cb6003aef7c1d7a8559267beb7eb16d76ac9621945e4b7037ecaeccb65dd32483d2e9be97c81ce8320e456db5a69e52dc8cd6eca326903b5d7e3f3f8becd95da61a9adfb1e9e6692df7a44f0d617ed77145345f31d0af24c4a74cffe2b8ff4b654195d9a51935994a44f7240ceafc173b0d634b65b2ecb41964aebd19eb9fc57bb99c0186a875fb4cd6b739cf3da574b2ea0d7a1513852c1ab918a6898f44f338ec10c40bc55a6ce65f280bfc7a65836bdc653169a552f31da2570bce2b71fb480f1a1b0e2a7e743bfe4ef2b9f8657a45060746980cb7cd6483b4564e6cb77fa037a399fb4bae22a6b795b98af73c572ee2e77245a6cf5dcd6fe15e7d3301af59b24eb8611d5ec0700ee781a9de95dc5f2191a9474fb795d0e90a903969a4696e066bb3a6a452c155eac9ca0a300eaf1e965977bed35baee5d31dfb40c5f7b28504cf4b7c660c308ee3a4970d4c76e94f2597463eeafc153586a3a4773140c967a5be984dca502da64f09b38ce68ccebcad)))
(br 115
(br 159
(pk 8 26 0x12a16855af1e85c448f6b52596e8583265b9482ca5b1a059e38d96bcbdf2e82bbb196096e717fb4c871b2613f584f5e133d3fd68383488add2d3904870457f6e0b855795a7a3ddb6f70020b402bad3d81ce681e54a97413ed3dbdc2d6b9f2d96e5a239e7fb3e2f2097b5b3ea01596f2bf25c1fe929faa14ffbea0a9de5da7b072dc5cfc32829ff4e4bdfe3600cffd3c08ffe89ff94b7fa5b96be9aedeed3efc3d00e784d9e2f3fcba26def9f09db57016839ed77f23dbfd9b6edbdcd2b6d3469280259722d63d8e7ea9)
(pk 9 35 0xbb5fbe659f40c5ffa9165caf0037ce0aa14fa36fd80e2f1188dac5147b0bd232de417ab017b50bd51077ec7ad3c65c976beed19fd48ba163760fa6103ddb7b4cd430bda0a92ef5aee917ec367e198d0047d5d7ac153982c2f468e601b5da7fe6bad3472a54b74280367c075d07707d73761941aea30379416bf7933a031773623dfff350617fd45970ba0b1773567dbdcaf6a148eb8afd0ba76882bead52f77b2a88ee7de6aff310ca62b565c368c39a9407ea57d62fda68c5e4ccdafc110da3054ba00915ff05cfd2a0ba71a63d678397b7d00ecf576ec7e460b4a8a28d1b82119ae96912628b750a13ca2efdbca551ae2194b6996e966b1e80e2696ba95678b97b29e0abca5128d3ca735d7b823e5970bcae5205edde57eba2e98904623bef71a0b95a49a9cf9c8201aac04a22769fd5a6f6ae99cfd6e493e09f1eb5ef1548a5ee008e9209cc2e9179693298801c7b69e69e6c267732ef729460fe0e7811ca5d3bc7ae20ae4c36851e82a6755c55a6dee71f5db053eb3580a91fa29465ecfe7134b7b96bfc7ed33ff2adb903622098391a5a149695a3ae0a85e3f5b3959))
(br 97
(pk 0 0 0x0)
(br 155
(pk 8 29 0xb747b02cd74609f1d63fae87f070543518b27d2f67b44d60b85b6999bbb552825b9c73a02bfce47f3ebae4f78ef20a8ed7d42216951ff3c0bc9f5a8111d85e888d047d5c705eac68c7ba701c27e7bd905536059af4e3522b01071c2e9d223ac8da4288a0afe6691ff2be0519f15723adf17e7f130c5748ce45d0475ed795a8ec154bdc4bea0b1f5133f9415a20a99ded4f6723b80a4d8bcbf37b86d3da44353919eba0a86ce44f766f78f6d70bdfc050deffebf5db71760998c42919dd825045f1ebf6279daab68a44d271cea93e5a3bab806e5b4574e5fc4f59)
(br 77
(pk 4 11 0x3a503414abead3c7a99aa7b6eda6bf)
(br 195
(pk 7 31 0x6fafaa44b23acc725d3474ae4cb4bf2d6dd7e289c42e73cd817ae35ebedf3f9a48d0092f53c97ec907613f69a80e2f36932085d75565b8fc3cf92e9baa27ce6d527cae6931cfeb43ea00bd66f9f864dcdffa4412e8eba0d9b0a8c75a9384e857261705504ff15020b9bb7940581cf9d0a638bef739)
(pk 9 25 0x66d4e0c2da029c57e3ad34d2590040e3ead731c995ce504005de969a3b09e0c39b7266c94ef2ec0c07b3373d84cb2748deeef14486b08ec15410b1ceec693686165ce556ae0041759d704e3d82c053904fa44076beece7a32400691925d69e740054e82835e0e8186c9827d7e6d0b8a9fe4d13641ff02b6e40c1c5055dd70b8bb5632b616418d2df41483150bb82a952cffdde6e4449dd9d67be910595d0e115f801d77f12cdf05e4bd37bb3fa924f9a44b24decaf0b9f38c2913903817feb4005223ab6d349f1284da6ac25794f7de30ad0e90748a93e735b454e474f9d9b2782e5fc686c570736894fa80f3401db4fa8466a5ae926fec3eae20bad341549ff0180e115aabc1d9aa4257b201d71b5fc4bc023fd7cd2b579388011c7d75adf97e5135cec69689062e716f84df9b6780dfb1414cbd91a4a2715f8a7db96095360d6eb671688a24f3fafdb42c9a43838e8bce57468a5fb8aad49b144d22f1ef96ceebe128bb493634b99373a3e60e3c7afe891a2f0ecb58371344a0a978a2178027f5715c696ba5a66ab68d3f82c5d9f6d926b80301e0dde9bbd657a15a2f65fb67c511dcda599bbf3692f7121edc80c733b344bb29e71795b8d95ffc9e5)))))))))
(br 135
(br 159
(br 154
(pk 8 25 0x7556314fd05b5c7a34d54e2fae5bd2422f69b5771ce0e6f834639b2d22750d4553fb9679be71491bede394b957da6d14aae6c167eccadf9a7ecfd8155628a1cde39cb5fbd939d9b3886994df397b4452836b2ba9bded344df9e7166d2de9562d55b5de3a44353895dfe926d6385094c6ff05af41a7dcd96cb4d497de1cb896b7da2ddf206a6b368abd2d3791fc7a8aa4bf756073a01fedb)
(br 134
(pk 8 18 0x5ecb0bc7287524bca3e7fe18c0c7f13c5c3d9277a57f9d44f132d318d3256c6f00ab9829d0320e2f6549131d37bf7c4a82dfc7549f67fc8627cc9c379d634a8980c991a1682b6637d2d1bd64ec265a9b919481d034bd7a4a82ab7be968e1eef75385bfc9474e5a6462706123e6c7304b4c517f1fc2f194381c8d773a91c9525bc3900b18539b3a423a3495e385a4a9de597262a2cd93328c27f6d9a01dc8a29ac48a7fcbd2701dbdb28e83b33e43b25dd25ac96e49e65e4b470a2731771)
(br 174
(pk 9 29 0x41a2ad1321b032186a40de99668bf0d33523ce09f7f1ce5da1d1a11ca19b08df418f5a3041886d58fe454359506fa903bb9c94b3653b29cafcfede01c2e52f4c43398c56c20ad11eaef7a55aef54b55555b4ce4aef2964dba873926f3abd734874694a490cb6aed739936f26d0e9bd418e76a57c5d75f7a4c659065fcb170da62177f19efe3fd27d154c3a22b8da4f9a6e9e669fc4f499509e6d7924a0d550e1777bdf336a4dedf2be29fe51ad860937ce637d2aef5d63be4906b6029910d1adee2940b843cb35afa897e174d69da9a452f69be116bda2a7369a4df9b05dc4f6df53ef190b8488d7cef4b46f8e37acd9e9f7824b5753a651bf36694547a6d5aab843f68f4756a714df24c3f5753415cd0ad71d207fe6f04a5e4af917efd5e4129b9bf74905d79be0bdb0024b27bb213e497eb63af2e20ba5e793dbbc9413efce64acf5b4a8442ef27f375be92bb02d245dc3ad847df25bc9cdefdd68e08b3c1a3df71dbe049cc974aa6ffe37ed8e69c2595541058a7b72239da9e5060c966fddc6f0973db952715f936ff23aee768b86f8b931bd6fd)
(br 182
(pk 8 22 0x2f496badc934e49b058756b7fe47a3b0ec9cbf1d5e906e5ba3b1d55ea7aa13a44769f09897c9e4c8f5fb4b55c0c4a722e09d7daf455895399736bd379fd2c2272aaae2bc91bf1d55c3bba261bdc0dcd4edf267bf6fcf2cbad2cf4136fad46a69bf67238ca89e96947ecc6a9e4aaea4b35197e461d26f7225aa5711934884cf58c8348aa82d7a0d2cb4c7595668f44e6f6f2b48199ee47a1d3e5a65aa889c62bd3685c9a75bbf78bac99d42c1a7f38e524b923bc44717eacd8cb2c246575ff3798e6b3c5b221d937e4719b92924decd86dcaf2cb949baefb7c4f1c49ce8c149c27d7491df411340cded32bc93e5be497f35f2a111fd4863ca77d049ebb47)
(pk 9 24 0x9a5444d434fe4d899f4e932b18260d6fc18dfd3559241aab3a5e859039a657e9ba54ab3da524c71953f9ba74465bf5d703103bf6f1365f247140ca4dedf1c4ff52a24d373084fdf26c18abf49b281aeb6ecdc7ac22629a43574a2724475eb7b2739a56c74a1446e43fa354423f44c16bf4dcf400bebfd7eddfbc26ab5a0d3270b37c749be6b3cc6586854c255cdcddf5ad9192a38ea7f956de7b51b9136b61605918688c94169bb760c6ea381bfa5ca6f9641af6b3ef23ad035a23b5169e935118e69644b57fe989c186697e752d7b47afd9ca6a062546bbd50c93ab4f6ca793fd7bbf0145ee1c5edcd7ad35b13375575c213c9cbfc14da3cabfd9376eb1ba55ee2824a8e329baed474dded289470b9a9bd7aab6795d0ad13fd033fb45373795d9ec62d3d394118fde3792246df38b123f9185e7167c62a4b481d5470b45375a964aa16575fbda27f474bda9b936275e93679c46fa52d98894c88efe6792e9a9cf7c63fb207561beafd09c18e6e709eb5539b4ae26d49fcb2bd656709353ab90e5be7a3f56b9fdef8fbc0f6e6cfb4c65a2725d7f9d4efd8f5568539e68bcb)))))
(br 103
(br 165
(pk 8 27 0xa2a6dd14f779e494a6058885efc23ac302930849564bb0cf2e705df60de5126a6d92278fc75d11befcf2e73ec4b0a251781bba25fce2379470a61abd83f922e0bd8ddf002004faa144f0e4dc1df9368fc2e015714c2a73038674a550bee4a607470b837b94aaa713682cb0c912787d45d244e8a3b17ca6512f28182a53ebf05c4f319bc7ebac5a513fefe7b17d1d7b0f4b642c8e0d37b0b90d0e072629844c6aa8cab332c1a271d34a024d5f326c62f69cb12c1549f37c010978c4352a285c267ec490c6955079239b18126f66d18161137c385196045cce4e389d7a876d1b2151e3b98a2809c8eaac7ea4f91955bcb44f7e2324835ccec6d570998f47df)
(pk 9 36 0x3618963f29b45cea8c73691634b55558e948afa8fa9fc013585e9ba0c6462c6f5c396ae388ebe6f049682a113a8bf533e726d06791298c4ade092d409d5157b18d4bf390f5457a989918ea17dce9f96055c4ab1a239c4440fc2ae75fe883579979eb32e42326743461dc82a75456f8479a911d3a898c88f55064e37ae81fe8b94b55469c74897422473e71302aea3a0e0de757fa52d964b844bbfb336aa5d03b5c1a272792c1efcb479a23df9c77f92e9bbca0936acf9cba3f3ed5f4bd0a4e27880cd57d1a5ac6fdb450631854da310714b26ab2d2f667df39398c22afb45e4cefd9282aa64b0541c642c4609b99289e071bd5ccda344c96d2009bc9b2bba9068c873ae89de7b28713da2779cc9b3fdf8dff7dc8e216bb8161d49bdf35975775450a8e3a19ff3bd97b39c9c23aa9319559decbd88f1a46673781c96445c3b29bf69bbd6822f81db0c556fbd697b05428be83ef8efae8e72c55176c36ebdf038495d3446353abc969a2151d08c9))
(br 173
(br 54
(pk 8 27 0x37b3da0a3ae2a31207367fb5e6957c9444cf6f29fc705dc59f6fb4417571c59f7a37af45e3937c534c96e49e22fd52735d73da46b9592f51c40fe91c050d6d45aade79289e1a9d4ae67a940a348e37ded51bcb21737b6ea5aa8e79a949da8a919a3791cba9a8d6b9d2d58c53b3ccbf943a582ff4e1b36b52568a05be5b6f5e807cf68a06a8de8e67dc4b23cc0cd1bf0427c50d)
(br 68
(pk 8 29 0xd11454d29627a2b36710bed8d31a4352f40a994b5dcc29b7cf4ae05eabf81b6a0bbaa1c4dcf5ce0ba38318192ecdad494a67121b3ed33ff93c8c5a64bbda3a475d2d85df38a617bd3c9fd369a4b63258612b8c5a6264b8ea0a68be6b29bf69baf5f9d9c2752512a3b92062572b21caacb3bdba5d8c47aa70355f1712dfc9e9abd1fc4f135b59125cda3ef91524867f4d4bce22f05d2c17536ee99e52d6d1cd37d23a5c08e42f6a68bea092e5ebf8f5efbca6eb8f2e56a3d4d5e91d4839ba39598d)
(pk 9 29 0x816f1353afd9b398d49b1df2b55ddba177ece71cbe74948a348d5905cb21a4d672e91c29868e7f6a8a6472cba89147493abc85ed711d8d0ef7cb223bf95da23d3c99538a7551b2c3ac546f5385ebf08b473cf9c0d3d1bfe5972b81a8e378d40d3b6c3caad1a2fb7dc94e35388df8a08b78e7cf80f22379bf6a456314e09e4df2c3fa47e802ce1aa18a52aa3864e80e7be531726da2ff06b04751496d9aeb57525ee6f1d41132dc565caf67cd614dbf543abea8e5741a346fcb0023a73a5e572bd068d0b8d46f9d63983a93ed73fc90c422d863ad5f3a95f712a8042f3bd1ec00c5404e6d12b99efe816bde97afa91592db5c4dc64db6b9f63a264adf14d2d1ca78f625cfa0b457e33dccfc367c5f35a595d2323d251d7f3c72ef4f15248bd025bff2ef0e2c207b68167d052dce39b2e96cfa07e8d71a37cc14b6df923ac30be95ebf67dae813ff921de55c82e4f6ac8def14ae8281bd0d69)))
(br 180
(br 182
(pk 4 8 0xf9db277549974b4a4af794b)
(br 75
(pk 8 25 0x1efcb7d299ce77de4d67cec6fedf5513a0463205be07b18c9b44f655cef29a159c24a008fcfa4a175539a9c6ae4177506b041aad092cfa7965a89f5848185ea76892cfc7a3968fd2d5e8df273e7f25389a27cdecf0b996ac2f1ceae184dde09c912899f9df139c8eb25e7a8225ab38ea77df7c53fd530fcdeaac605ede8a3f57b6098f7d29cd9de6db449b3a835544e1a94ce95676834ff4537aacc6532d004ae3f727541428eabcb67f2a9ce44b62fa52bcb704ab567d255a3a750d41ccfd7)
(pk 9 41 0x3182a303f27217b61cf93c989efd87d929ff60bbe77decf8eb6a3e783034e6a9bdef47e18838761725dfb7dfe11e8e24e7698c98b77407531be7114ff8485e7147b25c0bc7698446f94c515e4f114edbc41ecd3f2f9c3b57727be3b408156a3794ad99f156ab09bd93540c97189be1a2bc637cf061cb36efbd6fbd6acf930ef741d63be3ac9c2126c9e7d24b8a4f4f4abc0989f0effd4f2f9c8ad85060293572dd5ab4ea240c4577fc8c50626b56b22858816fb4c97189bdb744c1c00f683d8e777cd96e925d3b44887b724d4ded06f1d6135b4cef3e73b5efb745c1893ae807095847ad31399e2e1eb9d56b8df5b219bd82c0ea669a584f070899e3b8a573685e5b3d3182c3bff05ed4d303bd6a506d7910356c7a7f01dbebad06554db5d02b7e8c6270a9a2b82d02d353aaa485c6a585e4b6a6813a98df79fd5139d34d37cece03a584e76d32986a0d4d8218a59f39f33bdaa98cb503296b9ba0ed34d4a0b98c0e7529aa8fe94a5ae5789c353aab)))
(br 194
(pk 9 31 0x12ca7069c73a82c9b5f96a584c62cda44da6f7f84dfe71006df3a8df7a02c983862b415129bf2c074714c0ff5a4da94ae19dbe7ef6a14d60b60a964db5e710491d7afa5a0ae5c92c76da60be7350bfa68e4dbd2b681cb418fc1befd02bd39a1ca47e537fa38695f1a89b4a7a4a65a832fc2ac65bab3e838d28a7f0d4c5c96c691c5be3f270976957283188f4eaa72b9ec8d49c3aa52d9b257a66a3ac150493351d72c9c25a85720151fa54ded249aa072c352d695a9c416830c23a4cec61be63b6fa57aacef6b55849a8617de81a140e5a7a916989dce3fe44efb5d2d027526cfe3b558becfa14d65786ab5698f41531beee87b529caf5ba6b05a15a4af0949b5e739acbe5a81b3e633f96fe80bb681299de736bcfe716b95e0e2741b4c7af9c13a3c69ba1a90e68690bd0168a9ce2d79cc0e09624db6c630260e00d6a3ade9558346ba5cd4aff7da217c92182a7f4d4696b3e756b94b4c4e6b7f9d1be29db7d135d)
(pk 7 25 0x2c8df13c1608c97f9bd98cbabb91a74d3aa39f7d1c2449d1d4d51578bb90689cf866b48b4c5f2454c178d11ea9ece5c970a39670fec175d1cfdf6b98c7498ce723518c2a0ae26f7c4f6b976584a280ab9cf48fd16554ea6f34afaa614bc759f39acba1381b3d06fa1ab44ae531d31ad))))))
(br 139
(br 159
(br 158
(br 125
(pk 7 23 0x37bcd31d6cf9b5dbd3582989950de639e054ec9172337bdd6c2c02e685c263b3d6edc4f7e293f6ee64dd13be2708775f4f35dbe396921fc7231ed6885475a34e6473e6fd8c815f268b5cecd1144a0be38e1cdc6bc65c381833e39cfdf3ccbcd1573f6e6497f7a40cd1310028c97771399f9a68e98ec8b403ed3c74548cc8a4fdb054eb2dbdadd138ed7747080f415ce5)
(pk 9 28 0x2e1c49689f34e68ab444eaab549397b24d462f480396230c41dbc475d0bd2f1d2dd2db22a471a0ea3536fe3cbfd3c5bbb3ae5f85925a4c4b5cae178c48627a9a71d6db8f7e4e6c6f18ef9db21deffec555a819ccb26e989b896ba29da3acdb4ce4953610789004d2d32ba6ddefa280373137da8182e15b1698ad59f0b16e463c93a2d3c3d18b4d2d357741bf641bdabba5790aa906bf1324fc331216cd9c87a7e1b5ee5748c59b689c84fa932e3b00925a453a6d3d15456791bf80b2969e2782a6939494791976de514a48ecdeca270b42f45be4b02b559475802d78ae8c7d42f428e8b47634e48e558189754f45ba9082b9ab457740de96b9bc1de48f3a4b75d138a4ae438b7a08e297b05db4d69ed73f934d7d525491fcea5bdf526bcae05124f9db8a8a72925be290eaddf8eb42a59eca54d6f08a623a8caab6f4b65296275ec79e56178ef7d414c8151beeeb58239915370cabc0c237f0709ee39a78bcd2b5206df10ef440eda911e7c070a8dff6b4c7f5a10de3bd968cb7237a29bf04296f9d12fcf4b1ea3fd))
(br 154
(pk 7 27 0xca6f81d2a7f3764bd92ad2e37df905c4ae7b5755101d56625d7e5eb2592c1ed9edc49491f547ee0d68b614853bed3da65d04b3ef274b6fa7a7b40f34351ff2c35429bce25d631192dbe24fb56863fb16bf9975facbdaa2d53cfecf9257407d33f6374ffa384fe6bfdd39cd7937534badfb69e6f78e2f1be357a4a7bc90ce97aff37d052e2d37745ed2effb3fbcc1a5)
(br 174
(pk 8 24 0x35c176fa6e3c99b6955dd0e96f7c4338b454ecfb2b5ef473197957d2f4a8efd7adc2f2baf4e3fe67ad8d38acfa9d0535cd6dd95777fdf9efafdaede4a8df2de56cab850c6ee821d3a63e61732a6ce2435b5dfda2bbdf6ea357e973fc6a0c7df21a0bc9c5be5d6f69bb06063c89c3ff6d0e6f699750554fe6f8f36dc9696fdf324b05d2dedf4a064bbc8cc192a5be8bccd4a3a1e8dfcf37bcb3e96bd657f8e9412d99f4fc0da63be692f1e6dd5d0e9ee3d896b681961b5ce687a7c2494f25713c94e696b77592c4f1befce22e8e40ca59f411afa714a09957e1d2f5e9ae97b78a6dd0637e296c5e3bce72a4391464176fc193c829602b8b3ce62a0bef18aee4bbcad54ef5bfd7a3222b9db37b363f3d11d4a96df8de5bbf9492ef5abfd)
(br 182
(pk 8 22 0x81a5957ac33e5a69a4a9e90a1a9d29f45940be0a2f392e723a7f5726f0471296569937171d3f9bdbe11ded53c85deb7ece5f7881999657290eca8e356497e37e9d7a7137a5569a25a91b3f7a689937da69a3b1e26865caf5a63d965a17288df0b8e6595d8968bd64bbf55544b4ecbd270738ba332a9410593cb537b4a9749a95dfedd09ee27f98b367fcd03a54a0b93d69b1895357d4ae2790396271c5ff9453615e8762e3be7a6ec147)
(pk 9 29 0x1ed06a5db63b439fdaf7d1e87fa537adedad5f4a7571c9e8a5958def96e1c236f9d6282b1c72fe643dbd06a00bd63ad9f3fa0daf698f6a23f86b3714cd0a7a1ccf9d4a5ab5e73347a7f1dca8c6b49856df57af5b4f379c594953b2b9be7f219df1ea384625336cfe9afbcb6c6cfabe25a8a6ef59699ffb7e193fd19fe72b74bc8d289654d3ef4324ad79c8e975ebb619fbcb744735b93a1d4f5d2eb99aafdba4b220f7225d664ff8229f0a394d8e5fc43cfa504f3218bdab7ec9bd90dfb6ed59fe3dae6c65be4727fa5833da8fd7956069a394d2bdba8afdbf3a6e5713cde9167903f2bd3faaa3096daa8cd995b729537d6a9ae2bb8bd73f79e4b57e8548b3c4f29fb6984feaa8a7335f7593575a67fb892a0a38ff472708c4d7c95e85325a0cadaa31392e9be9a2d4338a09e837e2a657a23398a454893ca7a6e830cbfbf396b9aa3c62cfbda82a8aee5dfa0c4013f8ca140709d2472cad5946c9c75a975be831bf9f1357237e9e95f78e7e9bd8bcb)))))
(br 103
(br 125
(pk 8 30 0x2ba5ef6c7193482ce623d7b80f0ea89689eedeb3be578ed735391954556312d13339c6580f6192e9699ce22ef650a77880c6a39d1002df16e8e4e630c740ce4a77e6fb79ce2d16bdc2e77824091782cbbb98e75669ad31800c55a4691a5bdebe6385ec140eb7791f9cda2572edaf7920a3e38fd6e1781d5f6bdc97790ba1cef2ecae7d4ab2380153270e27d49db18e731ccc78767d351ecfed137d6e47520d2625d92e6755db2d67ca48e4a1aa0d34af7ad04c61537605d1991310e0e53da6a88befbde424515fa5b9aadcfd4467f52f6dee77b1c2f378df4701edec96a14150598c35d7)
(br 115
(pk 8 22 0xaabddfadd54e65531058d25239dbc7895680b8af907f6e7323c5b68241f5a348a883dc1aa18a35adbb5d02558091eae23730176d1ede17002e7762d2da340d1a450082d048f72e38ae95d07f6d51792d05a356e29c79d61db154297b69a282c5b54ba82253595efdc7bd6779c9923f3e2ddbb4150138a3db3e82292d8023f3996db8a4019a6d4afc04e354b6e385d025b6f396b932a91c2e72b6712734140a85a0226d7d1)
(br 107
(pk 6 24 0x731dfb0d4ced3dbce5a2e8f1fa98550318827ce223d9d8f7e527c5c7d4ae92b72fcec9794c928afb7c76f397ee5a797eb6d8e3ae8f60bb7c1281)
(br 105
(pk 8 28 0x97472b8090093c2f57da28302dbdd0bbb1894c18eecc9cd57eda66b1c45ccf8543e76ef5bf6d3c150bb125b49f409be71cdd9beaa279542c6fb8956dd8926e892f625a217391aa063c534dd720574c70e3a29bbd7b9efb482eef18fc949f6f803730547780473bf2bb1247b89bddc9740e559c4aebfaa1cc16c6d055f94fd5260c97617797339625ba0a8025713d7f0e6252fb76898f6c31ada0caebf6882a81aa05b8e726385c013f)
(pk 9 38 0x31257c9e82a34e391f8e380c50522b6dccef6bdc282b7e3caebf6908ceb3bd861259d24574c625a5ecba927c8f0912df53901415bf15691d9cb9bf0c0180245604505270ef12278b6d27f1d899de63c38dfd1488698fd3c5cd345178738ab13bdc7311e5b6dbab5bf4d04f9be82921626ca63b1356718b1857def9bb00ef731efc4f68a6a05265e1d8f1ca213dfb79d06167cd2f3bcaa3c73b3be4b4f4077b918b58da61d9de695fb98d2c702c1cb65bbff213dbdcf98c4e39c9181cc64a80bc8ff150212319899349f3c8bc157102df5b4b456af713dbdd22bf13b4d0e9a464731e3cc60a85e07d72d8d3d54b71e8349f4f640600da0b7e0bef3aa271c81a6ab54d0a76c99891cf4f870e213e4e0b56f7bdfaba4b638a340a2a3c7d7c062bcedd8bf1726a819c72d4bdbded8e64e578fab79c12818084a6381c5f5da36e017be663b1263b62739146fc53978e669dba0e9e230ab45bce8f6920b3f)))))
(br 173
(br 68
(pk 8 24 0x4332e5768892ff6e37e9c57279dee6b76789e00cbaddc08ee2bdbca7d3de9171d9365e870cf900e955b9bcc697bf67cde60d6dc4d78c975fb6ecfe815aa3da6834d29a09cb5e5bdf35e153c9de877ec8aae832da99aed203b9319bbbb8aee72beb7408c5aee2793a17c65751e4bc5369388f5fb40c5c96b2cb8dff7c530afd17d515757b9f32e976cba9edd0e38a5eb9ae7167b78dfe3917df22e899e7137c09ae67c5d3ef4693b5cd4ae454d2bd5b95edb3e17f4c813f8063c732b6ba19d7177531718f065bb5cdff4f28e0babce2493fa042f5b9bca737f5ce2470739a8c75d9629854e5046963ff)
(br 54
(pk 8 27 0xb72ea1ce504de631d3f3bc77af1df530030a82f2f0dfd748add2d9ffa0bb1cfa8b9ecfa09cb0566c4d55a4c72e964154b6ed0fef8fbbb39c08173f3b9974b78e0aa0bdf4bdae5339af8a681054433f46929ccef7be2f2582af2ae69e65c1523bc73f68915815abdd1ecd2311d243eba583f2eeb9bc8a98838af61ec079a34b5d8d0429eba59365d2b9dad1349de82c70fc1547b17ff873ebd1a530ff766bcecaecd9cc9e1f92eda3c76b57d46902e42ee20018ab98bb9e8d08ee677b459fae53790fce8c465cd8715b6d7390bbdf0bda2809651efa77c50fe048181de48b6d5ccf5b6f0a6f7c8a86ff379f82a40d752f688c864e9a3aec1463bbbd)
(br 82
(pk 7 20 0xfe190bddede7a1c33e491d7411d419c8fb2cf36c7db3b5d3475045f5ddce0b98f1a18f6d1ccf5d1a42a054ce8d591a43d18ad992ca34e2475a8d22e71cb674c74111f5e3d817534382b549264f9c59e2e7bf2f394aa1da2278c7b573174f1e48baf985e810c7ff5b571dc33f54f9cc176f8df0c7177fc96926cb0ee4f05c32af143115c6502477ec5ea925ffae83bb)
(br 75
(pk 8 27 0x53b7cc4af65da672fd964c7419f6e74b22a982a37f5c3139c032f6091744fa71631cf0e8d05d1482299d6f92dc57e22b6c2a05c7a26675c0ae5c0aa4a2ac9258e66c77056047fb7f450ee67d5b2345d5c24b1af514f7c1c970c23b8beab23b4c018eb2e1fb7bb1c7d8552ed9ca37c88b6def87f54623fa9c75be438bd1a7ff941a58631e116dbdeda2380d2d9e3a4fef43aaa8e5ec124c087eff631c33fab92c8ef28d41a3dc4e441967f4dd247a6f98c742a2ac5594a2b8ae836e874c924add977351d27e4574c3382a79cd91bf6da78b85e2fbc82a451f877337e5f8cb456c3114ccebff815456b81da789b4ef45ed6e58df3f8eff4009147e6fa0d0e2e2f9077e8d35f2da62298ded5204dd8a8ec1127fd8fbb)
(pk 8 30 0xce3a7dd539bc9766793c0ff2f14f43af5e6387a77176cf00c0ef16fd7b66c63bc94c94c4bb6cbd1d6bc2a5580a351e09f17ea04b74e925fb88e2fe02fbfb6bd0551ecf6f02a5ea52e94de40e263d14cceb9bce456d95d4e8d689cd0e10551ed02fbfe01c652e66a37c0502298c40237c68bbfe7fbf8bd9f4ceb915821bed96cc5af970ca6aaade9864ba0a95cfeb51eb5d1a74299fad535a6823b9bd8fbb0f7b5bcfbf47b3ec0729b9bf63d65c4c8d00659038a70165c73dc225833ed9da22518c39ce57124c4afbb09e8a537f17)))))
(br 180
(br 75
(pk 9 34 0x295aa4e2b737d7a571f8f50e3b98e76a2a73a06c48e9138276f875c5584cff48f6bb689f16abc0d46fdb5a8ad7b4f339ce7f1e8c45da622a4e708c6a99c3044b00df7a0b5df45ac6272611e70194a4cb1febef1cf7d4f9c24bd15844dc38fc922726e496270bc68ce37d4ce8b506fbc8ac49fd9f3595ed36b8b45c744fea08396c72a7fac489c16d704f9be38c95e9f7fc30f6b4713f6995c72fa4d4df418f4018e918d2628c5ae272633a4a984edc43ebd4ef4802bd2ba2ad4d68329a15a63a45fab02674db07149d6639fd9f206cf98ed35b9d46f9124ab4e2e5271d7e816250e68c7b4f059684c03061d715ce98939f20fcce936daed31dd9f46a05068f3fb18c6261741b883518fd6c4b5ffd0529a2f7d250e3b551c7f1cf7c5e0b24c546feb96e68a967d896ba2ab83b25fc03a914fbf027be00df8f98ea06f4927e7acc4db5a7d5ec11beb7fe18ada043f98b4d2549adae6fb1ccf5b95c9c1737c756e4bbc74569f1fbb)
(br 68
(pk 9 29 0x1a7e4989c01a2a9f3647a7d18497670a44275314d38525cbda5864a0729c0e8714f9131d8df69e072560a4da1ca770c7657e5e1dcbf7c70f5e132e98cb0d1497c73e9693ca77109e524bbc7b73df3df29f25325d5edbefdff245961859f31cf24edd2576b801e79e5df079cf2ba6b01d680efed325c13eda9a6b7b0a60f545a6e93d97973802f1c4f1d37a44fb2981cb525cb5ced31d3557ef1f64a63794b830dd28a94164b85d6f6c765737b78e8113dae637de534d139fd9f41c2a08fbdcc6848c51d6d325d0e73a0c8ae4c61752b533f7ad78fb710bd53ce1aa5525b885e34537be74f7d2c781d07520b67a2a97bc713c3b14ff6f8573ade3a50524b42bfdd7961a58ee85251bc298bda2d3d492f5e295728289e7be97b69a24ebc4defbc7aa6bc9c7bea63b1e1f3452955316b89d1ed3ca77bbb)
(pk 9 30 0x26a972d1dc4cafa2a96808032e803bbb67f6995e2d39ced25d25ed3bedeb430a2bf522cf86ae44c5a624b8509aad9c7df7d2c3fac5456da07c9e3afd157bfbb3d68a53d329d74ec78fbb1e97b55b1c63afc22bdb6da2cd98e923d31624cf7f4199eddf79ac73b9558bb5d0418eda04ece4b663926f94af4b672926fbc2bd38949c78a2dd769a0c7a691f1a0ffe4a6f1d0e8aadc532796a9cec166fb5dbb0b96e9a6f9cc7a357a3f270986f6bda79ad17e9be278fde5e39e54a148b6cf7e496fa622db07dd95e63aac5beee3c7df2e4ef2db19d2482ca4b62f13cb7e3a3c513cd38779e47abc4bfe93a34c67fb912cede4e5c43a53dbbd09e814d42a0d147a45b60fbce6ec572f63a8a92ce15b2c378e3b17bcf6ea09e3b64ce53419031e6ee5a9caf3884e3abd69e8167a2a828338c7bb731bdfaa29cec72918d2dc4eff7ecdf5323ea876b4d11a877bb2fc4ff1cc6551dc38a6539df84d73898d7fe443eede5f4770714afd0e27a5a9c8be382cd76c37fffdf7316b543a8a8fcbdb4f3cc5b6d14d2ea34967a46b65a6fd8763cbf814126a595f76d72fc8f97e3a5)))
(br 89
(pk 9 26 0x4c0e0b99d14835d414d5925c785d63a991e3523cbaa466e3c474a299317b1d1a9024f545bfe132041fe9031d23c5cb2962723dc4173b09ffc07fa12554396802b50ecd01ffc769b94caa4e8f09b1f763f83b4f678ed14a69b9dbf55f42b452af64e7253899c7a6f76247e3b92f625bd9b05b44bdb4f5398e60aba31dc524762960a7169e8731ce9a7a2a4c543b2557b61d5b270c73b1a1d9be467d68ea3d7a82faff1e8cf6c62150153a2f974251ec1038b574628a5ac7989cda4d504f47591bd9da82831dd1a4dfef22cfd103263fefd29b22f886ae38bedfb55857abdd2d01fe8946a793fd24eaa968eb7d673c9d9f42a0563ed8775b67a93e17af50682597d47aa86a4e0e8ae4eda3535541daa77dfe03fd16935b63b6d54895b22f63ba625468be1dbd8247eb84c9c00daeff638b4754f9df6b89df47663fef7697)
(pk 9 33 0xbf23cea0d343ae514ba7fa38a60beed1a3bd53fc248d139c975c41509cb31be9eb4522fb226cc6348fe2afdeb0be636cb64e1a627f5e25ab12afc7e5a8189d776be59244a2f539bca6125dc2a8d149beb6928a0e1294d0abf694695e0a89ce97e3f05bc2097d37b5cfe5a272bd028e3f53d2bd96e958522184ef9ad517d40d5600655fac7e35a4b1ac245818a7c2a65a0a91c520e2924c5439be4737968fd51056eb3e8eca4de920afa4693b6d9f46b39eb5d06ffd0d4623d5595e96d2926f318a22f852c6cf9fd2a344e5d0577431a49cbe925be319d22a6cb475b3e571dafcfed2d789c152ea35ce17b636bda4ef8eeff2d7d37cde2f91d56271f82edb5d06674b254c77e3928a34152bcbae29a0a76cb6767f925fb7874a63f5b271335b1fc8726f474d16d55922affbd))))))
(br 136
(br 155
(br 159
(pk 8 29 0x391cc52ff3c66f54e8a8de8a52fe8c73890a30ed31148c232ffc19cf279aedf0e2723d46d313d8937dc7377040eb8b2db4b2234d865bb0b0c5747267dead0fe8c9876deda86f67f5faeef6b9a96b3e73f9054e8e63c40dfcaf7b4e2ff5ead5a65d559de3a26fca38a48e0a96865bb736c5b996ead51eb6aa3aa71a873a2aae7aee5d1be1c724f131d258e73f761df2058540b369beb46fbd76cbdb51b)
(pk 9 27 0x968af64712daa768e94e5a7132e814bc6fa29dee2f7d0ea70933ffc6c0dd546228ddb1bd17c205b9915e11393c2d0b1943a9c053f340d22ff39d58054b0545e45f20cbfbc9e4242f4d8122647ae2042dae8a732b9e1ff1a80d84cb5599de10bd4e6f2d0d46f233686b0ef7d22732b89acafccf33ffc3c9996d78eb4c2f2024c1109259a6efeecbff7dbd0e33e29397e4740b5eda43824da0b5aeb867b96f0d56419273c9308b88bf3b965c735e1defcda5726c744eb4476ce61f30e036d3fc55a96b4d9b08b619cdae71d0e810593c055af39a061a9b56f36113fa1c4f13d39d919fcddd58a316244ed71d4782afbc268e1b037bb0b377a623ab0ee9b14d6c7435912ab76479f2fdcc7f38ff836e729d9eaafbcaf6b8e9da7ee3c3626f7cc8744eb4b51cef5640d51f9b7))
(br 151
(pk 7 25 0x11a53457b416bd2d4702d7b1e8c534ef64d6c8be2f659b2264bd52dd6df3a0c5ead13dd8a71e2f63c8f7ce642623e7d644d3ff4e58177b7dd9d4785189fe3a27c0cef7ed0616be738e11369bedd39d15415599678f9eda3d98dd9d4e81d4763b36489953ffaac5f4b1f88ed34d1fad05b3fc9fe35099fc8e8d454b5026f8fd556ceabd1947b9)
(br 159
(br 115
(pk 9 24 0xda5aab3984cf4b6e21b05462cf0c9c63c711ec109eb858a52d0e114622a0f63ad1efcc5b46d705ffb36824b55c7ef3dbb2ca2b743647698e949b44dfde1099d2cfb4c76931d2d36b3d6efc270e0449bfa8e2bd83d6bc99c42c7d45a321b8f1c465b6323d57d9e8f77f043e6a44d2f78e7108bc23eacba1c5e32d27c623d1f508b7bb4140167c51bb70dfc039e96929df6245a62ca0a84ce84e2b4f479e11fc1d180e3ba6ae38ad44d66dc5acd8476e2be526288239e825bafce4af6c117332b5d7e721b67c38ca162f2d95c36bb02d97438459e5a731f5dd88dbb5effc0041c4a3d00285dd822fde7894a257e1db8400ef7bf094021b1eac8b212231b201784120b8436d7f1c6523def705c2dc37ecfa3cfe162540c0e477925990d8f47427c7692b3c16d7ff8d7bdb827cfecf5d88c114a2f3122500b4f1f5296526a3ae384c515f82a55cf716f)
(pk 9 29 0x2dc6f82c3b3890d95f37fc9a7d4cda32d1b62a7fca3f98a3c2df13fe626fcfe5bd7d1e179d015ff92a77f133bd935624bda9c125db2e831d2f68453525bddaeae6eea8f4276a5a8eadbc9be26472312ff831b6d73bde5a64723139b968f4b7ed71396bd2f1695d252f69e726f832feaa8d34e3a3dfe66f12b62d7fbda92269badad4364d316f71e9bddbe978588d95ed5a9be71d351ec9f7f82f5d48ff261f54a251781c4f2d6fc97b899b13088f4e227a38169bbda50513d2fd309ab9c893894bcae736cd72d8bc30a316c2edcdee570e8bce3a0adcdf13ce37d4b7aa237f8a38ad91dbb4796b5dfe197f965ed2d5f53faa3dce78625a0bbb2eb4c8e00aac977d504b4d34697b3ffc4b73a78bb1112822e4c8f4bf7f126690ffe6272b4f1e80ee43632ab389d32a1d9b5050ea5e4c399608b89f9b29414f997687206f6bf6d319188ebca1f5ef7cfedf04ce9ca69f866ecddb7465ed4bc4ffc13a0acf538f4fe92f7da7845ae87576f))
(pk 8 33 0x551dc7a315aa48b28d0534da1ab768a948c8e9152e96eb5bb13d977627bb4b75743df97bed2f4cf06092f5bb465fe79d56a3bd50afaa642205b7c365f845bc6f9bc6a625649b4d8f0df55c8de4c325b3391cdf4b4181cba4da35bb04a09d4b4bf1d6f38a2093a976fabc063f1f50d9549593e1b04b618a2779c708975c52728a49b1c0daeff847478f6f75c11131e94ce59b37c4f416ec3536afc76323a52fe2d933785d47fe1ab3ca595a6dd8c8ec579))))
(br 134
(br 159
(br 125
(pk 8 26 0x9a71386b7294b8a6f1bd5c260b807c726ab0985a0939199b978368e7643a935dbc9428cb1895f282a232df77a7805eec4edef3445273a825a654d6f3363a74e2492bea755ba9c162266c2f18a581c94da5205cd0559ea769fa20bcca1b493b0392b4f054a56ea76909ed8cdb4d28edaf67d348d9504da872d12c8b76d13364e7572105bdcad89fd095e39cdae3a1501deb2d5b39b8982c7b35e2f02b9f094474f105c475727d4a77cc571291a072c2f8a43b472822ca28eec571c371273c93bd)
(br 160
(pk 8 24 0x17b455b1d5aa6e1b4889c4f33cea91570b2a9ca45d8a00949f41a451bf8757f7d4537bd3c52759a3f9d4b695bd37b138feb47fa722cddee06d5dde264d71c2583131d72a2bdf6ba9c2c1bda6ad7f66dae8a0b3bcb7a7c286f7ef9efb6a55948370d6a4dc4b5d2f2df5e60b1648222bb3e1ca4dda703bc74a989f7d6d2594bd694bcdd9ade2f4cf3abf89ed714c91ff4f4f667c51d49ab8e5bc171a13ca57691e9c89d6cca7f6d67add4e3693ccbef88d27141b831b53509b787486137aaad98994ea739a2d97883694645fa764189d6c4c36732d71)
(pk 9 34 0x9cd00396fcd485e3b57c643b692b845bd944f78e269781da2731c73c2d720741b60115d9b57d9ec49a5a7ada5f6eb5479d4b73fb6b5e1dd706937600db83ab9c4b7cb9b5e39cc18dbe88ef7cd4e232d0a80e5a324d4626d3995e7b1c471b7539fd5c71bc5e03e50a234f11bfb5d953dab9f30739a9c0aa9750bb688051ec977be3165c4703b985ea7c9f1c49a3ef4115bfd0e2b601271fc2995714966d6c4daf7d631065aacba27898220e03898ece24b6a155942ad79b65aac7581cba27bc8ec4f4cfdc68952ce1bc81c1575494d2a8013da4ba9819c4d731679036333ccf7f6f2063b92376fe633be696a9b1e648f4d271c44f4913b28ed351c38de82a92d329b616235b86c8e8d03bef793f64c97031c774270639d334ed45b69deb8e5e938f98c728ecde3da40cf519b52d6d1e4d44e05b887cfdf3864c7f6f3d93b3238b192d6ce38a6dcef6993cb73faf4e2744b3d0f42226b6ae2799e279356ed052a96e417b8e3fb792d568e39f684f2b9dfa4b2594b8671cdde5c70c7a976c716f0ec2c4b9648730bfdf4bdaf3f53692a0cc6d86797789c633b2bcd8a2d3906d044cbb1494ea2759)))
(br 153
(pk 7 32 0x2fa5bdf2bcfb42a0d751afd97b1f9b556739a522733a9c93919bc154d5b0399c951e2381c716f46a582a388dbdfaa1dec9cda6725c2f5a89e923f054940e8f2f6b6d73fdc56867b79acda3f877bbc51b488e5a44c0b9ce786da2a740a322b98df6e1e899b56e621334da8ffae6256fd)
(br 165
(pk 8 28 0x2c692dd2e28954b8a2f1c989eb5d2597669ff11f2e388599779730b4e5bf4cc4fbe37d3989d11c93c67c55bb4f6995cde39b4bfcbdb36720598b1227b454ea7e81799771699eb1b1caf631fad113d4e5a92756d054629937bda3d1dbf3a086dbb5dcb7e974d922bb48b9711e9a4d5004bd1701b8aaaf6836e4d93e9df3270dbae25718a9c45321bff0ba0877dc63c32973a91c9c92d36e82a8247135581c8c6263edda7bfde4e86d1e5b4e315c82ced1c32992e4e4704fcbdf29689da349d2b8d96919e74d8cbb94de436a66cb384e74892e1c7ebc990b9e41d06291dbb2529dd419faf2a45d267d46d0566cde00c8f3ad12d496f8537be96c6184ced3c7d474969bca45a3a499beff5b866f4153f)
(br 154
(pk 2 2 0x19ffa8f)
(br 107
(pk 7 20 0xe3b4b52a2ec1c6cdfa8b3dec9be58676a0992305da67f01c5e8141dd807769d01f5c713fc53125d33c1c75770241c267ac315f9a91d04d247fe67a04462f7fb5d4efd4076efc80b9563fa852565)
(br 174
(pk 7 23 0x290999339c73a391b5aabb75a7a5e0dfadbb25de4f9b5e67bd2dc5e296f75aa33fda217691df2a0ed52fe71d05be7fe4f82f9ecff7100a1795cee14bf80a9ecda4f2dc4f1d2bdae9799ce6f7c768bcdd91b3d4a5432d7b7c5737d2e397ea545de3fbdf37bf2131b14ce673bcb8c51ccbd679ccd2178eea4f270dc43bdb96e4f0b)
(br 97
(pk 4 10 0x1b39ff5ea356a4d1749292523)
(br 181
(pk 6 26 0x11e77367f2d390586c95e47fff29531d7352c32ea4bfd97297bebbbf681aacdede9365ba676ec8e4a1b23391713)
(br 180
(br 155
(pk 8 32 0x550c475c883bf9ed344fb5ee49c7a4696786586ee030e69f512fdb5c2f08c182cce41abc4c6d391856f14f7d2d0e572eb4c4cef5bb77d2394e10d8e8239677b1c9e85e1105c522b185f31a9deca474c25fd917d6e815e814badd584ce3a312bdce45237697a3faf48c27b7c01bb4308973b9159f54464c6281dd8d339916eadc364e1ab114aef1d02a7188999d0733538f92d09edd81b34a9a9c8aae812920e1c5794fef266bbb2a3baf7f3c8167ebccf2f62db9553845a4c30827d7da629a96bdba2672573b92229278df3773ea2ef2be2ddfcd2a4af6989bb45c15efbb39e083d97f37dc9adbb0581ecceb086c1234f939bee4ba1733b779e578ef263bfc99e575ea0cce962600ce214eecd22e39dbe3f9f9768ef1842e80376a341ff)
(pk 8 31 0x3a57b7de93b4e73a8eb1d2489bf94b485d33dbbb6b97a3b629d4e8b4749c9733827bd6b1c42e65aa7529b910699ad539971e5582f21d558d377feab33cea729282586527696aaaf46c5a0593de50ed31d4b633c97b00522578613194ced1dd9e2daa1d7fdc82d0524a5fc831e8e99ced0d85cae827f18b75e556ff4a2a9380b439c52d064e571b1dced4294a492bc9314cce631d43bf672113a82fbb79188f44cfeab7fa3))
(pk 8 24 0x1c45369899da8100525579452c6d78eae4765e8d83fa04a6a4e2a8bc72ba9c6d758365f3991caf338270b1dd6a7273d3488711babfa1dbf494ce8d0d9edd32ea0b2ad5248e25633aa309d69771e77b449bd8ed4f91d7595da6fbcbd38ad1e899fd0316d586c6c81bbbd58d981fd04f56af248c47a6755b7646b523ef5f54c2788e282c01312df3eda8ecea7dd78df693892a4b2ee9bb42b917))))))))))
(br 133
(br 155
(pk 9 29 0x3a2fedced02f3c7117a1cabbbbd689af9b34f05c547102f5e9c66ae3897f6e050c4aebf4549738c096e770f65f31dda2cf016f7123359155482d9c38c7b2c8ee8a92ecf33d980af3e115c163606f7bafd8c67c7739132355527d48eb66c75895395d7e02965a4a70b7334e1665e0593e5d47b015e3b5e570bc32e205a5c17461933edefc73e455677840503a3d95ca6d3c6a17e0ef994d2de5e395c2f419a7a7bd930517dd92a0dcb13596f1bc5f8beec745f35974e6f21a9072aa71bf4c32f281258ceec363b8933dda31eb870dbcb43533bc9c5af568733d2c4d22735968844ccda7604adc3bbf2780e1bd708a0abef7b6bdec9dad11d6cd8a64f65d892385a027226aa523a5d2322b3d80adf013cc85aeecf3b52c6c2f389b56ef2471bf559f3195c74babf27)
(br 115
(pk 7 17 0x592dd9464c48e7cca4558f7179038986c465eefcc475bdca4ca7ecf9df97fa784b554ba96f4e33efdc4824a9d39250dc7a079ebb88ccb4ce3b286c74a6296467b8b4f171d51c831d475fb69a585d0673bf29fdf0dbc95c9b3328cb4f39790d8e8f4e226de654b1367)
(br 160
(pk 8 29 0xde31c527f2b48c7578331f2c5eceb4ccab4a4d647919bd2f1ea54eabba392a0e31f5e7ef3e6bc6ea896cb24dab71d0c2d35586c692975661a599bc9a8c36477225a6b3439da9b9f6830c2752d3790153248386a3d2dd9c62d335858467336adceafbd98cefd2c3aca184d6728e4d6396974de5353c68365566316996ac86fcb928d20f6279b5a60b4bd6ebf291ce6a9c779fb4ae237dd49a99bdeeccde72313394cb49892cc2357ecc77226b0c2d3404de1a97f9e534b33c52c96eb83a9bcc4e1968612f627b5e471fb05699ac16d3d9f1d45aa4b726d6b89eec1b21b26710d433bb049efcd14f36590b25b3559618d6b8471f566f29bed797b0886a8d330d88faeea5566ce2d79a4df453a23e79231e193127)
(pk 8 34 0x1d51ed3d150212c98ad2aafbdba46823d17cd65d13cc76998c551d1d9b42f791331c532b72adfb8833718a6d31cc6874711eaa75064e0fa9d9a09f1e077919299b4e5a791e6c47196722a07553f23dbc4189ea954eb5de40e6d195a0cad4179133316cd3581c2c1d38e68e6c698aa1d9bf68098eb765059cda6751f51f8c68313039cd773abf6d3298fea847569a075bb3969bd491494747e5a3611caa28a4c86de40e0b0eb37ace5944e1137c6a23c66fd044d2c0e0b0749a2ad747a45048cbea76113682f29a47a7ea3126b7e9edaf22b1453a7b337c9b259e653f379958e8322b909d6eec2759))))
(br 115
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 143
(br 125
(pk 9 32 0x336324933802bbf90d994e8ce8a927d4caed3fa9e462a6da34b68cda823fa9e4ca9d0acf04a44c74b7f3cad928ead1fdac3bed11bccd0c5986574ca064a60165b7e4ae6b1d7b5fb2d0c2829a8d7de46cfa0d2c36e409cea691824793fcdaee92603254ab1cccd2184e51cb67f488fa86c12272da38627f1d2d93a0a69ad2a51678f36dc92a96ccb4e91e4d78d9af8d7b235049c4ce91250e6a5253350c2a8a08025a8f6d051f50076c0d94d2b6c01a69c5066596498a579491a04da7f67d1ae446d61fb1c3d5d2da39ed0da66a8d34afa8fab326653487afe6717c8e7239910a8330c57e43bf92e713226e54b365d0d5ed345b43f8d93b5c730267054728e793bf432fbdeb26bf0bd4e8117d56c49cfda3d5b2969ecf2d09cfc264db4f7b506cf33251a9950292d7250c29b94a5b3e6d0d4af7b5a7a089a98d2ce6b19a384e66184c51a5d16bf82a328d96af7474094def67f9a38fd0b)
(br 155
(pk 8 32 0xbdfc1170b45c9909eccd2715f50d4d16bc771929404e26d7f344fe12390c93dcc2f1b5e49c503fb9a6d4c38536d13c2c1b2d95228e9395f8ec050065d05c20b3371c3be79cd22f2d3cc99c156994de14aa93e179c4ae1aaa8ecd2029c7c4b362fd5f5c1e453727ccbb7ed3c36178265e6c7f1dda7975ae093b5a617a561dbc8ad603be7a9a59ce837be870bcc99e353987771cb5e54e4e1dc152e9c8c8770b81259751c04b4f7236836e44cd5cf937c525b3188e63d9da0b699199d9bb679369d)
(br 165
(pk 9 30 0x1391cec4f2eb2e4dbdf4b2ba9cce4a3f1d0022994b4f24b686a3a63b5e27f2574b69148fda792f5e278aaac8853e48e3ade942a5ced04ef48eb913b4747e52748d28c16936e6a8d9370fcd3e4e62b8485e1fa33c9de98390c89c35f271014a68a9f87e2f398c4aed2537e1d2cc33fc71ce65772d25eac8e39f24634f79d796914abf2f4d27ce239bf0ea39f8749757e3b189ef7eb7691599e74c12de2b8f23ac36e628368a45065a4ffca6c3f1a9fea8c8e5311e99da664c690f7c9bc95a7bdf5f94bda26731d2091d998c4538a1612644a24a5a489a4dabd9f636f915e1c17b3a2a5d82734fd31fac3da3c3f63e6d49f682a49e4fa92498d2dae6131fafaa48c20fefd155f545493a4527ce7157e3f5234cd3f6a9a063f0c252092ac645294d25af7ced331d262163b476df9a6749740c6b671f9365ade704a1c3a76a949aa348a6203714b3b2571f538ed054969e514bdbc3b14dc5373bdef8766df1c7e5713cf1c0a368ee1c6d738de5)
(pk 8 27 0x579388aa722af69a363d4e64950666954919b78275ac706fc99c273a3d169f9ae157107e8c4e3532bcc381a9d2667c63e57935a3b452c3aaa0153daa316988ff66d48b4b2bd60dcb32f84956b0490ae4c72e88723552bb44958f66f7f26a3a48737e247ffd9daf69afd3d95a6cc004c99a2a6d6b9a3963c397f379b4732a3f698ee531dbf1563c3b8d9a2cc621623136ca769356995d98e9c930fecc33bdc123ea53058fda6671d1986f293c66188fecd1fa29513ce628caf27e6d358ee4d94d2c01452e82c63b3da696263672ff504a3a9))))
(br 161
(pk 6 33 0x5fdb2325eacefabebade92bd9f2f6096ec94b666ab4dcfea6f929ded9f2396978be6b12e995634b665e030e75451014124db895568eb2db4d350c608b574362fd5634ee5249bf5daf)
(br 151
(pk 7 22 0x5b85c471d9fdb822ea81470bce2737f48ff935fda69540ded1e8e925ba85d1d68c813698e885dd845750208ba87fa26bdc4ed7fff099d236a71d49eaa3fb30c9dcdf1d43a7f845fce38fa8fc12b72ddc52f35ce2bfcda3b446436690bd0728089c5a232cd9ad4e363a522663fff5ba08ef9e34db)
(br 179
(pk 5 16 0x3d37d7eb738b4d34ce474bc62f695d48fd6c77)
(br 159
(pk 8 22 0xc8a7297e235d42f7f039d075d5684f97bda34d4cd4a896479af6a49a6dc1fc0f243faac91d4d4a8738e950c2d3176f9275e11c5ce3b4c8d7ee282682b36711886126a71c365ab769db678f2e23b0511d8bb7daf3f871073d2912a8e1118b36006ab6569bf9bef232fda150734f7d9ed795de56c6c4d238bc680e8dbc31348f4e38c4cd04b5e1134bc72b8edbda78a62acf49014dfdd9155da34af0bc20a7137b2eb2ff77349ab3dbc2e698c6fab452ab62ba4ba4610569c899fd3c7488ca4fdb66c36d167da6d2039d269f5ff)
(pk 8 33 0x2fadb87701eda2a23964703f4a8f6fd8c7da3b1d24640f767f4d04a0729352ede9539877cf1e88c8e546dc6cdf3db15b6f7b4bcae92f6735b9f867f4d32a6a3a5566546f01b3629d3cb7eb05c6c871daacae96461b47404df2d9eba853ca9793646dd8f4fe3f9234cbda2a1b26a2f9af299da24b9191d5608ece4d894c72aac3646d3eda540c72c93aa04e2a726da23f1d2df670b3d6e38919dc177f3127a52d226c0c62fd8be961785b0704ee95dfb7de8538a586da6579da6417ab33ebc3b84db4c0e7f52989e3f4920f6fdfb5566fa0c9ae58207fddbdeccecf26a3d1dc36b717558381737e53aadc4f4706ed9ad68ea5309e0e7417f95d5491c6d5)))))))))))))),
(br 134
(br 135
(br 151
(pk 8 25 0x1778e49552936b62e9636fd1945c768726da6d13c8bdbe7d4d35b4d7b22a5c37feb1200a6b92c92493551c27049acb9f22f84c49beca1225c8e1f304fad8c52b7b9363b12a39c85b30f9e524b4b4c9b2c8ac7623f19cb3e8a3925f2fe1fd64ad9bed326c67223d2cad32e6cfa4a0b784dad32e96cace44d9f4d2d66c72fe16f1ac9c64a2e3a5b41b319a382f09ff0c6f4ff05dc63982c236d14c96a68e96e48168e593f)
(pk 9 31 0xcd8cda3d23bf8aa2e3f0bc0edf1fc3e336f1ccecab043f9ca338ec49be6d1f99ca6224bf21daebfcaab44c6fdb0784b6cda4b9352d4167d032397422238c8781ecccb547ab695ba578be4b8e94167d03239747a7dbfc7e0707999d099293cca1607bf88c56772416b7ca4c83e4667f44a5593c603cde461157d2f0bc95916906911d42bc81d2c94226d2d2ee5336496f07d8936bfd9808bfb311ea9c9b5222749f1fc76b202d678c7e0fc9abe545fd2f1ea59b4017b43de19a2d93c2492808e941bda6d4d188b69a1e4da6c4b364af0949893f9b5c8566d25bd2f461b4bfc8274c60c65fd2f6ab280f4d9266dbd0e592493da2203262a24db40ffd31927fc6352cc4aaaa6203a2ff0a21f294912b6934fc7fd7044562f1c768b9894e64f12a9adbe8bab837edc947c120b5e85e7f69bf6278f4ba591b66a5bea0aa8b6cf5535b967c2e637955816d239fa824a529237e3e391e87bf42e673f1a46fd57f11f13b675357a64594709aa929491cff9a6241f27a3e13692d8df73f4747fbd49460b9be96f1c7e8f8ac225d03b8c772c5))
(br 153
(pk 8 30 0x431fcfe17e7a6afab4f131fca2cd87caf998e93923ad95f27245781a096e127d7315f5c7186da6175a722b9ffea3d8b66826020e6becd0c66561ec482ccdb681f8f12cfa0e67f18cd1db51e9a1b5b5b91976292f07e04130f08ff6b68a3d13c4caf1b4c914ba8697f46db704c3e49fcfc944bad830907223ad777bd9c91c4e484f3e7da58fde1125fc6da60940939047d7f0f84e282ded6bb12079e9682d379e8dbf626828af6ae84e492c0f57189b598cd2ad85671836e6afdbd906ccb45eb69bfad5dce6825ecd34a6b246d8ba30876e4748e64c262d0bd2c0147d6fbdc51398e938e450215eb8769a83f9f2488f15984a26cc76162389f847cc249ffc37dad5)
(br 159
(br 180
(pk 9 26 0x7a43aa81ad86d1f4bc9b4799b723b439f444bd3a4527168af7a3bfe490f14a284ffe05a2a3dae6f07de9a49460a56dd8be4b9fccef43845769796c4e0f627c703cec92b74313626e583e3e23d56911ecb551d8acbd2783229bc568f83b865b05c46c24d4dab523f15563648cb0452d18472e065ac94d24adc78ed5b870b6f6141b25c9b4d7de3a506f2d37f9c939e4e96c1136a1838b61d1bbd37a4a151e9a4d2703eeccdb19d66ec1f94678884a0fbb1a4c3006fda5822564d82d0205c7d9b651bd49bb2ec578747cd3f3c1f088036d25b760fa098c76111bcc61f3429dda085c7b2448b6a3e4981277f258748d9e3fb6b5da79c75a8ff9425e0d956ac6a5043fc90f1380f92fb6c65527f8107c9e6ec9463831fd7a0587c1e3a071b0e92c281f2c3d1d6ec9536270da4e26cad24f68795ca7fc1e92e7f2d1b3b486fd8372dbb1356eced4bcd354274d96bf78e84d56185e0e41b1c0c3a58625854b0d836aa3b06c3c960c9252e199b43c9f1e189407b5ab289c2f43a498ced1dc18bbc93)
(br 160
(pk 8 25 0x3c113d2906e07e575a69167bef2d4f24e95ba3a374f669c80f3923f48f537d6250956b3dde6385216aa9f09eeb1bd929bd9e2df586c8cd9132ea38112985237d57c1eaa4f216d81e5dde904f8eac2f5c0ce709a57ded303df79ce6cbd6467add2073425ab0a13044f7c894b6eb12db07166a39bbc3dcf319b22b16a52828dad8e936149aba46badf7fec734d253c7779eb5709f3726cf669f6d5f3c353e3d40c3df21bab)
(br 200
(pk 8 25 0x2709df6e8be824b8c575fe4b886e59f1babb3717d032f46de14a3d3187f8daec7a2fa5ad25fd3d2cf69a0d25037df54ff7dab097fe68c6fa8f40d5556bad5f2ed3d89c5f04d3daeb2ecac974789d342d25fefbfd63fd7afcd1e78520d185bba8190bfe3d237de9baadf4e90a1397d5625736cf0a5eff391d0f1744a5dff3fb4c3acbb6c7f7cc97f4764b8f474b4523a554b668743cff32cd4a0a3657bb)
(br 210
(pk 8 23 0x1b4abb1e80367deb229d4d26cf5b187b548c05148ff244e78f95a217eec4bff7d555841e470601fe3b2fbb24e4f9365712f929e1e3e895977b627177fe77c93bb09dbb8a3624ad09cbd53d283d348da3065122bea0c4b6c9e793fca503dee0b07beaaa0c8a7a4d8b66a098c27cf91cbc29e9453da2bb9d0798ded1e89f0a7ac9b4b41d5852ff47c432713d6c1e5120c451c2acb25cd236ec5a7a278e876acf4a18bbb75f428389240de83cc314fad9f17c8a920509f6cb6aa8cc66f12e8bf4ca274d3ea93d76c2c5d4503e75f4b54f06dbb2513a6cbb95bf3)
(pk 8 28 0x4c7a82728701e0d1e9b8be274c2d105d8f49bfd01c0321fa411271d627a0dceb60f5debe8180e505ab1d3d2ddf845da5e510be57c97f494feacfb4de1006dd89d37297e71450325dfe5ee4baf6a4aa26347a6e9aff25eec945a4e4369b3e0ff4b9c4c6cbb8bbcb73bf3174f485dfa45d3d0c48672164dd7cdda5a909c5f4b92dbb288baf8681837060f73898ea9e0a29782c2fa54913a06ff006cf89e9add822bd960390c00c6d2d944f52038783643f0b9fd615801b5ce60f8b4e648962ffa3c7a41803bd3fc4411b657fe896e43c20fffd32f1df6425d303881f65686d344e923b546f70a1d41be83deb2d26dfe42d5b766c91a6bef25d03089d93448386c953d8365f47)))))
(br 165
(br 145
(pk 6 13 0x7e15b1ab9043ecd89b972d046d0f81c7e6faddcc1bc6d8c27c92ba0d85c45223995c2f0b8aca5bdd1ec749bef41faa2d30f81d1f13c56b743)
(br 143
(pk 6 18 0x6cfdcda27845ea48f6566b8257d42fd3cc49d66d5f056e6d225ff49d1f1a43e1e3b8e7e82aad76f05e6f3e9f89d5c690bcec325242d53ed2c271b2308292e6726a3f3f0c7a6b3b26fc9)
(pk 9 30 0x5f505fca51d92ee323b7623cc92a999c861996ab0396b3e446971c3a51e52ff1b1c7d30af33a797a2f95e8c2fa93dba02463879e52278edbdded1ea49be3f5d04ed246bd84667004d3d4de9bed11da02725a1b1ed51fe2b8f40241ec9c91725b9faee3acef87a171faac0e77ef44a366738e4625f4c4f2e87c6e9e856daab26c0ed313ded339c8ea48ed7d4d26f97b2369e8b040656e1b494bfe71c124c78d22e278a676472729550b133782222ee9909a9d26b10f66f61d322bb969741f3691d0c432369bec6ff3525b91cd448adeec49bf548a72aad26e9cf90acec19578f4e5ed53ebacbdbf6433cbf67dbc32d37b365553771891332cf3babb89e2997c8e4e10c3d6732970d3ba072b9cd773973535c11188e2c7977027dee52a7a5c8a7588a7e5ada7784f1f218eda23b59ded348643219b76722ef75dc4e5aaa6b16d58e7ff7a1f96b3c27730f8ce0e266f7339f31d8be696241f47cab435dc4c9b31229cdbdd0136a3e5a3b18977276f8ce7fb7dbc8f84d354107cd63d723b23f5eab8dfd)))
(br 180
(br 155
(br 143
(pk 5 18 0xbc6cfc61b98c4def1d5f1befe8fb3618b49024e4cd7c8de564527a08ec2b0f)
(br 77
(pk 8 21 0x7a0eae8dee786ba7a07392d5446c17a3edf2287516f6a8df8f0e9964502ee77a2ed5d1f438777b9c686018fe17a3c761fd5d1fbd36a5f890df8a4f0fe2213d0d14df234795ef207d7d70b8eb38eb50389e6d37ce41b3a4b8f218fe9b1bcfcff544df9b34886161d67f14b7cd2218fce97b1e37db46d27c50af144f3996efe5ec784f6d1da5f8999a8363f088e89e088b84faa0726c118a1f)
(pk 9 29 0xe9141e1d3a59fddbc20faa9bd2f2051f5444f132e9365465949faa07719bc691387efe55520f7feec1747ca63b5a9bc128a3fab8d84fae07b06f949f76b9aa207b8f10273f64368637ccf8ba4e3d299c311bf99c740f6070bf92abc8883648c1bcb749b2ebd627ecb8d6aa88f44f21bc20f1d3385d54571b036e646279bd2d577607b288e70466c724e17038a6a82c4f03d86d1e823abd09d2f1b49f142256336058895d6e17348e89eb0c7481b41ac3417394d2c5f3ec571fefe8a456f37d023605becb0a98372c4fdd85790f673a18dd8d88a8766c4cd23d05ffac31adc73777a0bb7c53e04fda9aa25443e546590dcc437a52fc86f8db760e0af7615dad507a4cabbb2e9cef2369d02c9e6f862d6551747cf2e7ec81f37d518f30c8f4b21b3edd887549b5a0ad19e5fb4bff5a9c7624da0bdbe161f98f824730b1bea4586e338e4db4c2e8f29aaa3e07a8a1cff4b233b22b7841e090ef7bc88a6b4ff26de4b43e290793c178ad021b602df03de7fc17a88f314f42bcd88ea89b792338e3b66c121f03c9e3ca6d14ae2b1693d481f2d49cdf9109d1e3d3faab8c561b66cda160e12f5e5daef)))
(br 107
(pk 5 18 0x40e6b3cdf55969c98c80d55fb71a0a590d14225d23)
(br 145
(pk 4 11 0x22e1786872d159337c5c6346431d41)
(pk 9 35 0x981860f932d5b8160fa5129fd4fd91f0b1f80e14a872ecdd9cd5107dfd49827c5d3a2513518407b720ea5438eda66982255ed9f098620e153ef68c35859f5bfe63274d1b7b2852f6a95e13f2cab53b485419ce9add7948861784df69bda7f343a5e27b29035a94c650518c34c186d2e14a4d8dff2178ec99ed3a09f97784fef3d90614bba3fd28eb67d2f31bef69cd12c295e37c36248ec2f3bdac2dd81861dd98cef42a5f549c6f9063634f97236b7685792539b521d9caaa62e13c7b5634aaa31a73c0e2a96f95023a54989652ac5bd33dbb6d1eb57a5b2c89c70df8b2416455eef71fd7415ae33cbb3bda4b5dfb78e2b34a913c74b12a8ac2d32bc756a9ac60fedf218ecae8f8ad25c8e969ad5aedd9354d36844610db7a0b0745da4749c938df36af460372676b0eaf4c61140d51059ac30a0ccf4d481275aae88667458213cbc2f5fc9d2d1f13d343f1e2ebda1fc30807b1f0cc326cabd2ea3da7bb793761857b2f416af2068f17662d329ef2834a4d77aa9397b2f07c26099daf5a6872d12bbffcff9e737c873fedd1e9213859be0e16502dfe1f09727b54d55359dacf1b23c270b07d0e0937c7e2785e110983ffeaf2911b6147acf5ab92329e3))))
(br 72
(pk 7 34 0x1f45d411483c0f57175e8fede823fe5c16111cdf9b12dee5ec7c5625e5e0e1de0f14cf3dfa36278d23f8dbfcda27b5f7645434d491cdf4a6f25d0b87c94924e0db47c213836e6a8a4494b474af429f9abe97b18ae278a20b78ed7253990c4e038d849f57b1e0ff7ab5aa5597b3605e890ce3a3d24924ed3c7e9aff3683caa4fb73e8701c93b)
(pk 9 32 0x6e87a6919beaf99d2c0e61f1747c974c27dbc8ac98be966f8173f2be57e5880c9bf99c7f8733e3e3b2567a5cd3d85ae72f8221f8b9fea204f84d2c03450892eae0899c77e8cbfe84cf46c39a3ecb827cfe823a1f920bbef18e686138517a3a1e1739a2eec9429a4f8024d47495c7a179fc74563c708e5b70bca59fddaa25acb6882ec63a6500995366527a3e2b8f3285a68a5be23d952cb5a64846233197b5bb4aa23d13c5c3e2289e63006920f915be8f3c0b94dab7bcbc1a2d24a7db98be96e34d04a3e2b6ed2f5b82f2939a227cd8bd273382ea59e82535599f2c672f9e95e9be09e3038d8e607c8d9b1d31624f990c168f9362077bbf8fec65e91f7f8a5bb4902bd2713c298adffa45249ccc64915ee64e17892cfbea1c5f7b82c0b2b678be527d9edf197768da4ec2b856867ffa293f8440e7a3f9d3ec51d802929a5ab49becadf54f4be82fa0fe94c6c0e7ec7af65a6851334de9b5fe4b91bc9ce4bc3dc67d01b73d7d30aa9ad6a0f92b283a144deca3e59fb37dec93b9)))))))
(br 158
(br 139
(br 141
(pk 8 29 0x2b9bc7e1daea020769bd61b925a66946d33394c47e94b429bc6faf88e4c523fd634cc986490711ae8b91ea448db312ded30923d697e0183dee498b3da4a56ea902258f3faa919bed3663988c0196c0230c6f8f35aa9a5a79152bbf2d294933ca9a3793410cdbc0181deb2eb28c300439db1a57691137ac7e17974ecc932e9e2e99bf8ba7f678037acd3010dc9269656f99549ed9a5a1e3459e733267e043bbf26c299c512a61d8062bef70dda79ac577f2ffc21eb49027f2bbda56f58928cbacf003811597b6886e7f4a1d9fd89348b812467e34932494eba3f0f09389666f53fe1559c2d2824b89c927)
(br 111
(pk 9 29 0x19e3bcf689cc67a36933e2a4db4f33fc21db7b9376cce6bcd20389bf0ed89b511824f79ccfc15db145012e81c9b4d2bb8e053e3eff3d773dec49fd0130cd3d356a7f26009be921a5cc4de1251f841eccf9e92c48fcd16f9fdc6498f4639bde191ce4fa47bd1eae0ee3e14558f791fb8c4e59771d8026f9fd013de619743137c69260efa2e278fc32ff4f26a7209f2fed5348fe33fbc737cbf262796e4b447e00c014104e53c71763ffa8f05f24e3bc2667bc12d3c4f65af8ccd8676de1d1896f69ecf9966d010047e6b393386f30dc65d3925cce80a689ef78031befcd11789bfa3c31ed2aa7d26bde4c5dbc70be49fd948f38ecf497352194cc7948f4744e72009740e4bbc91f013de478fc323f2517c4daf757c0103bc70ceb9a4f79af974f34fd1305688bc8fc49a2ae8cca618d257186cc67fb7a69e34f33b3e567f0ada519ef0534b809aecee34d6828bf1e5d333fabf94cb890044063dbe195bfa071fcce00d55e1654d7191b5c9e679c715a908caeaab66fe79f86f8c373293fa144051eb931ef666ed94b9b3d971d71aaa2a279c31fabf243de0ede66d01292b861b5e3da79c31337b3caf93df47e2f8491e3f2ae6cdf133f9bdf5245ef3)
(br 106
(br 90
(pk 7 17 0xba463a1fc3cfc2f03c6eb6aa6630c0f40de869ff273fe68cd7b1e337f9d955483b31e56dee52afb12008ff28461e8135ed4b5fad057f974ca3b66823f004663bcf102cd61ed9e94331e4b1f99db6f)
(pk 9 28 0x490f3fd986eca1fffd19a47e198241cf0fc9c32071707549c3780d9767ccc8da27301465ca4f5025ec5c79ae86568127ca649337be50e89c125d653f40437aa062a5761889152bb922ef2ea886a1bc781ae793465bdce4d6961a89cce48ac6b8f03c6e719895354529395d922a692eed43200881cfab7a1af348d764a5d0c3b600a586a1740af51e79b78de5d88265aecdb132d153489c763ffa07882a041e2b1e6e639bf88c0ad052172e6b2048c64e381c1e2e552787589b6409aebe911a728feca8f38e6638ee6b548b12bb03cf33f9287688cd1e46b6de37fd0dc46c4b3c66323b810bed23aca65a233d11df57d0c6d8656e597d475ac37259f866645f62597682802924e1a4c865fcdec0165c6bfe553340ad4e383d9549f4f5b7b2de84f9f48cd16f29e02409cd156bb126965bd2f4d280a5c73fe1d0a8312882a940f1bd9033bfe79b2874de8e52ebdc76251faec07a30dee03fe00a9c379a1bce595024b2cfecfacd5037b2bbbf68529918e8ec5c348fd7a71cc85eb54d0499a05949ccf65aa1ef7f0782a669acaaaa403))
(br 101
(br 45
(pk 8 24 0x677d7123d5a9c99c1e1d1a94c0f07719eb6b3128f3989e00b2ece1aa336a4ce04d7dc66b310e8b874ec8c4e1d1fd6a89d020b6916a324d824e3b48eb4b4089c16c48614886a671508f173af5a441666d9db118ea05977a47d5517354d0c25acf83b02bbb2e6967d228e137d37661d12b35d8cc3c23663ae4853ac46d63378e7f079227502351c6b522815f53927ff0e61eaa3b4072866088d15479ccfb161338f470b2e6f03b8cea080f2ca70f39057bc095f03d99b3d1033a80a052e2a475481ca1d196b11a3c759c7489bd2ed9fe7ef3)
(pk 9 28 0x38cdeef79759c237b9d9e6cfb51889c4d048c1d13b4b3e5d04c5479bc7ca53875a4732ae57f65c7ed73588505b2b2e5b55ae2eaf9225f790ab4e73798391ea4caafbd61e01ec0ffe2075522cfbcb2949f0f378fdae0b2ab9aa2556f6ba1ef5d651d07b5c9955c8f1eab5c8f735449765d5f797f83ed80b0c36947abe649c8a9563c16f1c7e5d4d68289e08fcce32738e8f299cad55597650c8a7954e8094975971757d2aec7996a7f986270547482c5f67816f1d4e7f4a2972016be7fe7c72d2821e6763c4a074625b618755763ce5b3198d466e6f1c01678994c7bed976e314998497d43d6a64fdb9478fcc9518e60e7f83ccd4e353050c879c35ab126b13c046754aa8f0793c968ab3c641e4799b8aa6d38bbff798f984f52734548d011e6fe6242c05313fe624a0ab52ecfef0191a0271c1e7cfc7dee293cc090f35958a5c60f0d4d62733e5c960f551ef524a02a062765c5c625e6ff404350b83c16b75f080b9bc06966f682a0401455e795d9))
(pk 9 32 0xb15ff86f7bf33c3c010cadbdede5d67bcfcbf30c37df8fde90b003043ad27fb4f18680b12f25ec623b13b58d227404987eff6f86e350fd760d72a14ca2e19dfc791f548cf48c80303b7bb36c49c8982ec49c91b7be55ac7b3600bcb3e677e9a2768b3cbf3a17a0be903fe0f0f789ffd95548cfc1a83c951eaa00c376269dcc07806f1c24f97b1e97412b6f09d9335fb2976468f550dc2f5f13c47d567b36d7390a71f6cba2665279159a077d7f8fde613202198f23ed96c2caa4d6a2300b9bc99a9d02ff7d079bef42ab36999ca71e55ca333a00899c9748f23cc9b2cb8959b3ed9573e4b81632abb848f9a07797f8d2caaa3f688eb3c64014051c2311a84ed5f41ea49a02d98f4e4701b7ba9348e46676042e3f37cd639cf417d137f82b690bb28023d5389e3f390bc9c0e0f33c378acbd9d4d1d9c8f7fcff65d4e1ef3a019bff41637e2400633fe810bce60b522931410034a2054b365139fe00d95c6d27181c3f2889c3d6953929982ca46fcb7e2935b8cf78cc78d40b8c4a77bcc8be82e33cc760f7d334614b781cf3078ed7437d962a52822b19858fc3fcf3282f7bd57f)))))
(br 141
(pk 9 32 0x411896ef688ed428c9780ccdb486cfe529a02f6e5ef2ad1e864aed979a14fe69253280f02b75ec073fa901d18fe7e3f97b184cba65a348cef329470623d34b01afc0ef01a5c5279fac5b9a5945c6c07822fc3117cad3b6df54235b6f105bcc475968feba924c2b006ca5a7f4d0f34f625c70d279b796a04e616bf936811d6696f7456dc8f7256c5f53f930f69f010fcb7b55b1d676936d3da60fcf1fffc9a4dbc8f5a78ec3dff2eb3d6e4d4621762596299485c49da15b295d49960805264d88aa9658a30ccad222bce488f4f2dd26d4f689f6c6fcf0984cbf3f5076f3fa8610f6da446fd369e1385bcfea913b4bb9e4d878566f454dded69eb6c4ad5946c29ca5be6ffb32d8bf3496dbf2d526da7955fc82370c62974368094c79e39fc4f65c12d12f687399c7454759da3a5a682179744ca4b50f0dc67146f3f2029b4d6f80fea1877bbdec4d74d4e5eca6361057f1d23f45ff4d334890e47261ddf8a4f9bde4a6a9d9b5d1f89e6fbc2f68244cd267156516d54127)
(br 140
(br 161
(pk 7 27 0x154337a7f4dc7495b4c552b728517a7f3019bcdf26a651c2312d3a2f537395a8c4de56a635b3994be5a99c8cefbfb4d6a97baeecfa14cda79354148a2a926f71974e9956a6d6b9bd13e738eb8ce38eb7acc452df149f37ca6652c22d765d7e6f6986117dc6671b90337b4c636d3735c50f7cb2d232eaeb298b8ed49454309c8c504dee6ad37b20a8df2d0a173397522e329cd)
(pk 9 29 0x2fb3e5d3929cb313d22b3915ada63ac73f6ad4bacf9c8e9be8c96765582f20e92eb3e33c76a9bebd7f7686135bc8fb072a9885dcf6f0018f4628137cd6b5cf38e3b3789c1320f5bf6c3bae2303bda7234edcc068135bd6bf784e90c5a4618eb5c9a9be3b67c5fe8647e1e81bfd240742cd2de50cb7eae1cefdfcb7af87faacaa485b52fdda5a98629b65feb995b4e39be2918629cdab60930e2b2402a58afa64063a48ced399b4a4619bf9e3f856d357fa0e6aecba1cac076f38f7a4d5fb3ca4224066fa1cdab739976d7ff3fd9e926f8be52c49272e49b54b32888a5fccd9fdb47faf8e6f787fcbde8e62b028325d95ee4f3366d5f55eb3da79be6f13d896b848222f0cdb999b49679be065a95b7b3862f9bde5bc2aabd1cf12af8decdb970bf27cc4df85f196d990bccb557ab5790bb9a694b5b2b2d444c9fbf20697057351c7c37d69935795fad8c93dd269eb518a6844fd46191c76c11336a15f79bdfe09ecbc0d559f3ad8613b6ae1be7c32b8c606fdbc92f378acc82aab73397b01718dfb67f05594fa62658a8b76f034d37bfce41e37))
(br 145
(br 156
(pk 8 25 0x64c7d6513499b4c0e3be7aa722aa4e8adbc7f990cbf866dca78a8ac6e5b9fedef861f84cc94e50ad4e1b8769d3f68f84af8fca4740ecae40dc7e4bff00c9b15a68fea594bd8f78c6f5bdb0649a300e7ada63b3e1a6b38c937661fb938edeca67c13fc985e37db0cd5c7f6e4640673bf0cdbdecbfd6ccee31f9c91889ac8a9a0acf4042f58401bf8019cd4ed68c555cb43d69544748c3539ae3fb994a9cfcd76626dfedf0fc44b782137152b9897ed76986de38ec0e17adc33e7d38ceb55ec77dfc31191d46784acff3d0f4447f0c9fa96f1b46d405a62b7faba2a6f8446ff448ff81ca47a822fa586c01329593618735c67246b676c9)
(pk 9 31 0x32e0e2f8ca45ae5b0e4747a37cdbf40cfccdec1c8c28ad359f60316f40ce94ad839184430bea44d95e9f5adecf19c7e5fb17e34c142903b6de5a37fd49004b77d35bdaff5793f20f19351af4a4c8837e8e17570173d2620e1b82fed489ed46477b23dfaca01c071713cda3f495729230cfd4299ce498a42e7cc7ecf4884f4c7a5ec9bb69a1bd6e92ae39ff4d0dcf8685135ddfb6ead8c91c9b667fee1960837a171e991f52667429697ecda67265073ed9f66cca3706e75342280c4b1e9765e99145ecbf692b6ae655eb367cfa3715ffcfa8c741bcd66ccee64d379a633bd01fe8e45c6f3a0eb077b2477ec2e72e36995e74891cd0df272ab897f5ac26377f0837a6b42ac2f64563f49575ddfb17d035b4897acda620abbfb364b1b9f45d9f1d4d5d0ba6bff0b94af42b5a821ad74fd0ab61da64bd96e9b286f3eb5a2a0bdb01ecca14fe207fe74fadf15ed47f6d260fdacba7f2d0ba85ff2604561adc0d05f9dfea2ef4cbd8dce43d327b5765b1ec0cff5eb9d9f2b37cbd89e52a71fc61b28035394aba0bc717de52ce4ba7fbb53d8ba76ee8a2afb317a5edb936539009ba8cd737c90cffd2669ae9b1b))
(pk 9 40 0x1a42465bdf1e9bbc861175fb5da6768fc56cda084f6e2d71a3c2c3f4559e3ac6f8b8ac4f3b5012baffe9f51519be7ea4a289a6618255f40457ba053d94d0ef69689e570ee49cc9c56b7417ac0b6d05f29a2758df2fa14ce3a76919305e8f5f8af6e736ea1457768bef26940b4cab94ca33154f7a32d52d2ba045f53a0bc86a46d71fcd0eaf5c8160c8c6f59f2b0af7427a78a2afa05153e8ca2acf86a274791d030c4edf914ec33354e279be92ccfa16f7e327cfe9a5896b89e81b74b494354531209d059be9a174907061552f49a1ca67ea670bb8cfa36b76995c4d2795012d3eb99ca91ef056b729b4fe8fa32625a61b2b5da7aba29ae7d48f6735cf43181a1415a5c8cfa65ba851f579699d0d9284674bb2f62b69a5b12827e2adf8b8f7a925c94d6f)))))
(br 154
(br 140
(pk 8 26 0x15f63aa5967c8c3d665b99ac31987894347d83d7e669bee8768623391e8ecce57b9c72aa7d9b2590798866e7560683c8fe87bf2ea472ab2d7d21a69b2aa67239444b72fb180e6d525ce755a0c8b57a6e555d8e71e4b852f69cf6af574592367298e4f79751e67f48b07d6e46537d7f9e90a4baa8e37f18e43c44aa4bcb91c8b1186925992e47737188cdb04558547dbc742b9f92e6ca3e6ffa1cd4ded088e6763c5711c7d387618b4d9b25d6e679504daf68e9962c1f7d394332bec3a3f0687db2488b7f83b3068cd18cd8c55a1c29bc7f3998c120533bc20398e9c850f2d9d86030d55c787ff5be19a6ad8026d734048ee36781d974110febfcc65f90dbc7bd641e379ccec7307d39de7f9363dbe37)
(br 136
(pk 7 26 0x17ace2d6e4d4ba9237b28897e6ff68fc461a9a5300f2eaa14351cc6c33116d2fd1c1ffd06a2d9c06d995d24a2caf1d486fbf8f1486a072c928a54e0725186de0fa2cf4bf47f18e8cc369606fd07d2406d5aa9f95569b4e45ec1aa35311a3964aa0e5ebef19c6078bb67d6503918fd016baa834de8b6f806e52db38f2f6dc166f8fcbd2f6dfe96e366d2c83e37)
(pk 9 30 0x1a272ab0483e4d8fcce472aa3968ffa53204de3f2991d1f341b9d6335955740f33bfdbe25a3b62319b1c91550ae474b3e7d9546ccedd2bd34daff5e8e974a647495b5a412bd0a2faa26b339691d344455b32d0e68cb4decaa71d39330dcae2f8da48f56d341c46b206f514d1e9fc1f33b3ecdbf66f8e9fb1be30e94c0ee34d912a88e58f4d6672ea3cfe7f8ff4528b496c62525cd7fb325c25636f99caaa62ba140e673a4b25092e8dab2625541682bea571f94e48df47154b28ed13b0dfabf43be3269e9c647b601d7e3f9bce76617dcc3f9beca657aa2cc94a4711e1437d2c7a6b67b19694c22315581d9c59091593d07e315ed8df5581fe8ca857347da2bad5f6791fc2f796c3e2c37d24fe6f3ec7a6bff33c37ffd2d28af879beacc4b34886d199cbfaa5303ad9c8a63cb2113683a37e31a8e392c534bbf1d15eacce3d467b5482cdf0f5bcfe3b4945bfc66535a7fcd0dfca9147f188d2e2be7c39e51a86ff18791e66c62fd89374dfd147d98df3a097ec28d39fe3a8b34b3e1ab9c9b3ec5a3faa672f7292ee31ea516ce72c5b671ff4319fd99c61eca370d)))
(br 174
(br 140
(br 159
(br 136
(pk 7 25 0x8ab5c3515a7a05957e2b1fedd2de42232db932dcfe052ad156f8fe7337d173cb7d31196d533d552f0ebffde233fafcda6fb911861934be1c11438aef47f1315a0b28dcb76249a220d496b9be72812ff7bb2af41201ecadbc66d569ba059fca6f12f81656b95b2e8a1f)
(br 141
(pk 7 20 0x40f2b12d3c83da5eaa8a7bce1ad41d21e1f4d075879eb3e4537932ac4ce81f5bc38e60f90ab718b1261a293c8aadd0a4d59e0f8447be6b4c1e5fb787a748183ef24c69e54afe00ade8adf)
(br 111
(pk 8 25 0x2eb3b2aafad32fd29747556f2255f97c962e29f764992d49348189eaa2f93558c5f7bcaec9a5a935d69b965f9c2bbd0dc44b5189e669e882f863b6c8389f1c7497fb7c39d2f291fcfc8be15cc20384ed3f8c495cc31a7e0689f5587b06fbcc9361447e685c7497e4419a7afbd13e731886e66c271f0dde4a41717be9fdbe3fa6bdabd06e6257e92fcbf112dc9e13ecd46d5236db2de5206f996f24bfd732eef1619e66932064d278de227f5ec7c779bc6e1ce4f090bb27afc12fa4715eff78fe696b949b5be4c75941a31237d55a084f9a8ab9e7a0f49bb45dd415946e47ef46f95ee0993c741f7d23aaaac3777871e489da87bcf87039b96eff4dc76147bd1f2df2836d8f789ebd4a1913d067f7d3df891b2b6d31d428b8cb97e5b9b7b)
(pk 8 19 0xcf1fe5867bfd5398c52fab941ed7b733c2edf33d5608bd7ffa2d3fa68dce38f50efecaaf8ff34e3b4159b0bdae6d0787c5ba52049b78a44d1871507dfde5ae71dde12b78ff7a279b43737c1e22ff0e60bbf95f17a9ce4dadf4bd97158fe61ecb15929fd4da9793c53835be1593e4406b132c4bcd9291e6ac87f0037347c949e979a41f459bd4e17b2d512a5be64b7f8884f1fe587c91181aa76fb29b456854107db))))
(br 155
(pk 5 9 0x47813146b51a5fc5872ea89adb14c75bef20f)
(br 153
(pk 7 24 0x8e69543d4b9a2623a3b71fd34c46f8271c592c349a84c64621b8f59caa2e69e49315bdb1292f3681b4f39a6a317ac947485ded2d41b618a34d368fe8e5a9bc44b506b2e6d67afcf43db71bc6e36915bc98de8b7a1345ffbde5522c9aa5725b09addb9bce4ba86492e8e9398c42ed3d7eff36add0e110dc8e7226bd0f)
(pk 9 32 0xcaa75fbd66f3de278ab16e45d5a114d1d2ab1c6f37d1c17261b887caf21b9fd3709e75975e8fdae6d0bd4e233d67deb718987c218fdae7bcdf2913d0e8fafd1ccabf3a6bb7a4a5af48dba312eaac1a721e321bf22096f85f0331791860be2a5a6f53aa2bf11f539ccc44f65d7e6f7bc45bdf2c34496f888135ce165cc50e4e15f9686845226faad322a244c5bc9b126d392a95434da3acef8e93edae2674626ab3f4f07adf8214e8c350c0c582c90d551366da79bc22871589f943f3487cca8099499251a0abe523a4d26d47c2f5f9bc3c0f87ecb046e37b28bf3a62f2378789b4f0cb7c8d8f6c5a3f5389e9a7c34dc3a4c65ed06e639962a5a5ecd27f4d290f088b64dbd242187827d24d66296219fd359e3f544ef653191318d57a4d355ab03e8c3fa69da85639189a28b88523aa68cd597404fed3454a1d06f5574263bc6133f9ef234b0b9e8577b6e034b5eb7decf91ea8d2df2af190d34ca75057a8b378bd07d0304919adeb4b34a69b4a5028f9be6c9ef2545a3aaa2931939b5))))
(br 155
(br 139
(pk 6 15 0x67c7b6fcfff7f3cc8867bfc3ef721ca47ee60fd5c3f698a82e07a046a4c3a66df1be271472e33389c106af7915184d14243f25f149e33db)
(br 133
(pk 8 24 0x19cf786498faa45045796621367af46c46331872ccfe467a0ab836ceb352f383525a9c35318f60d9a2129a9686d774c27386af2bf96cfa5e03ece4c1266573de8b26ae6293f7a8fbbc290d4c66e53bd63a876f5b9adae3535c7e224ba8a08564ca7092d0adae8f95dcc57778112be8de822af01f575d8e6a43caf899ae36f99ae52202978d87c0f778e7028f641312781b32bf7199c311d67cfb71bcf354b83faa69049bc36df)
(pk 9 35 0x882225d39fadba9d0ecf8fae887d5f249f179caf175763a7e77801b48e7ae270c7b5f83527097e5d968087eaf2ec977a1f9336a9dfc0f8bc463a2604518e8d5bc266d0d79e6797047f192028c327d4472c7f691fefa87f1ed5138e1799ede37c104fb7c2dcfc6c6272d7bb44de77afc2f1b8fe0bb5c337abf7337a91f603ecee6dd0dc65612787e627b9949bcef090f0c551aa13c8d2c131437de62db0e63fab223fc65dccd27fc541317111a84ef59f0cae84ea22c979cff380c3213e19f49ae1104e78e63734608d6bd956af33efca45d195d92f2787e7f6d0f40ada587f5514ac5e86a1c71116f9e1f3f0446e47c4f779bc5d6f87817e799eba77d227200c62bd1337dfc175782ca5556d02b4bb8371a956bd8a72fb7575bd2bbcb2394e8d06196897b5dca255f41a5bca1c6ca71aeccde62dec1b13d2f718ac1f5d87ea4167d27f67d0edd5d79ebbac24d4310385ac9706462b09e645c3698c5807099455f8563511d7717726a837b51c232b0b3e5d0f0d9dff22e0dc1298da75024c39a58ace70c7d61e0da5a0608e80fe782502c493c974566c221f8dca6ed5b5557)))
(br 164
(br 141
(pk 8 25 0xfa28730f17715fece45dd0d1978794b325e4dfe8096b4d0a1f0068a95e9141408fcdf6244426ba13ff319ea81e3f6b0e94e52dc5edaf75b0f4092fca916995e1137d34baaa37176b73de110dc1be244f637253f40ad41bb3c94b51f1584502b533493e337f15ecd9bf2a58376b2e9185ddbaa2dc1edecaa6fc556f5b176fe65731bf3d012aaa36e3487d14af0f4e8dec9534af33a5afeeb24aebfc3ad61ea317)
(br 145
(pk 8 25 0x2bd2c5c970f80f9765862e360dbef0921ce9ef37c9bc90e4d1ea0640c993dcb1725c9775aad041b2fb32c931ea6a49fd15359be5ec8deb20d2d1f3ede43e79b6823ade704bf309e4b1bcfeab5b2baec9775836ded995fba37906f6fc97afcdd0f89adcfe792f3a612fdcc6e24b79cc3706c3ece130455115d3ce6caf609f86ab2b12d5e836eaac975a9ede78c0bbccb3f9bcb4762c5f91b3dc6927c22ca6fa4a1c493f2f378ae479c57e36e8019edfe677ab84e3093f3afe5e7e195ebdc2bd3d959dede707c12cf2f388b856d2cdf04a9168ad9ccf2bb2b4cdeb6bf5d84c9e5f99c5e7558931666b707d2f5db992c372fd9f943)
(pk 8 25 0x2fce97eb50cdf07cde7f046fc270341aeb2deea05e52d9f433fb4ef5983d5b234367a4a083e9ab25f8a62af4de2e5ead4871b670a59bde398ea5e4d525a4b557bfc674d2f51897b38df1706188b125dcd65d49f29f55e0a279b47e7acec929fbf0fd362ecbf666f291f9bedd13de50c3f3dd429a5064daf530bcafc7bce886ce7ddd60eb923f5907e7349b7e3a598ebf9a2b63f13ca42e23aa96236f81794bafc994ec51360bb7cb506532fd0d9f3fad5355f162d2ff29bcaf33a020fb4de436370d13da950e2558623965eccedad59f4125d362c1fb29bccc76da496efc679eb543c0d6ef2093ecae7f0d97c092b90c59bd37c371d6523e3)))
(br 173
(br 159
(pk 7 22 0xca9bd2f645650d4b0d40d63aa995a5066f9c86fc55fc315b34b7a684ed4cfd304f65b55b1bed367d54ba1abd0f6dc6fb79362e0b81ab6ab7ac4f325b434b920cda85c3e0030d2eedf5eff8de1f30d2ba689c912a90e67b54b2492b15efc57725f9ccff946f5b4bbd26ad43e1e9be9b0457a6f1ce49fd94df57d0c4b0dff8b)
(pk 9 37 0xc492d713d4e231434e6cdb4504924dbe48a2e249b8b24cbc8fdeb4f1bd929f6e6a6fa5e7e159610dbf062bf0dca5e8c5643786b74a6c4b5c7e96af6d6e0f8ae791aebeacf1fc157b61e1763d585af7818adeb253a59f22898ad9ea737adc2282c483ec70c06952d041f7ac1e57d306f9173c0d1ec971afe2c4f29e5ed3c67c7ef48a7e5ee53781aae06b1cbd0f966d8ca94fb2ca4ac2913a41e8feda495adea857340f7f26ae87399c01b3c74bcaad243da669625945f37bd2f59fdba6fa68f5546ca56a1580d8b0e06e61e7f2b9bc9837e5894897b1eb1b31cc59e6fa29ce4907b281eae257bd6af4a6b4d9f3fc5826f236f6aeecf69a44de8a4aaa6fae857c645ac8258aa29c73f50bc7e09c5c91be052dab982b1da7b49959f7a31c95ef2d8789e2531d961dc618e6234b7c698ae7129bffe251cf2c8895bc345c65188f4730f0662ad3301a286a9c4f37c73c907c6bb128296ab08c91583e6bdea2afe2ed949fcdef25d43034ca0d6f07d6a926f8e926e986d22e40c7cb385c66f1da595b959ad5f405224cc75f948f43d8acf253937d6a35))
(br 179
(br 159
(pk 8 26 0x5387cbb292fc5f6f2fd681f7e61e8a31dfc92527f6d2ff29bebd1b57f16551d4517cb7bfb526afcedd31f7d3e7de121aa5a0658661698e6ef206ed430132f5dcef0d52c97af97e3b6c078e6df8186a40cc303f3849718f6ced0b0df79ec28750cb0ad1bdc199116b54968af69dfe8ab6bb80fa763a5a6f92aaf43d0f2ed5f03d6a9d2df9c86f23616b16ff31cdf4bcfe2da2dbdbfccbdf297a0d0d378196a6aee9694e6d701515539be16dce060dfe701729fd4aefbcb4bbfac64b22d96491937fc878fea5557e2d5cef41d2d792cb85e3a874549b295f55eb371637e291595166faf5bdc3526cfe5ad70b0f5a276857957e5769e7f55251d5ea0515bc0f180f4fff17)
(br 165
(pk 8 33 0x10d244339b4172a9c2f04b5d7d64b2ecd8e77a02c4d5b5a23a728362a2a71e2c658b57125295c22bf5ef932a9527c8b0861b249b3f69e1b8bd0924b48fd04ced3ca5bc05f2afab442f539e658df55158b290dd05be45916d3fe4890c759df0dce832d237dbd8e5e9a595c61f13520a1ac86f8e7942f53b44dacbb368a83474caae71e2c759df0dc0d595eafc4a828bfed3cc77bc8a31b72a8d8111725c5f37b57c1b86c7d8c44d50ea26f1d2bc565217321d973675f85da19b26753a14a8abf8c8537bbb97704cb2eb25fc81bdb9bc22c70f)
(pk 9 37 0x9225022b54b43b2e0f66e2d9f2d59708b3e3f5a8a496d0bf18da56d122dcc6fbf4081f7a6bdbac927c85dc9ca05c3dfc2d59488ac94228137cdab71a8922ed203d646e0b8ad6a5d35a157a82738a9cd45bc3dea1412365dc1a7435cdaf2358d5de45a5e0b937ca0c97de7e6a3be6e7d835cf8d6ed64fa9cf221c5cac6c44c36d2e822014d5a822deced4f6bd3f89e8b06ab23d05d5c92bb0dd9f3ec5f7315c368ba6139afde353f9657a1d91acbd1639bc95f613ec5f2ed5fd12067dbcb8cc8358205dcdc72d0a1e3a9145250487cbf04f2d1cf2a1c34ed71924df650bd0e945d2209378ac1f0d8620fdbd5047b962b170fbfbcd6bf25de51ec371a9e9191b176087a2c0da69be81add9f3debd791706ddc6b3a06d777def2962e0b67c5dc5ef4df069ef4d415f86e3ae6912f4250a4a8bfe1fc3c1f6381b5f8341f3bd610f5ea2d0a4a0943)))
(br 175
(pk 4 11 0xcadf7fafcf5ab83eb7158f5e44f55)
(br 136
(pk 7 29 0x156e694cb37166389e7f4b5e83e0efc0d37429354b5e9cdb41b7598674ca66767c36335d5f9243de4375b81fdb4ad33fa5afd9f6f7559be1b5b9946e6381b95878cc3466bb044953c586e5d5bb59256e5e9c9be332fe2ed9bd6ef699c7a956a5967cba1b198dc52c707de41eb43334e2d2cd2dccc661bde9c824df16a913c1f194fd4f16cfac2fbc375435)
(br 166
(pk 2 2 0x3fcdebd)
(br 89
(pk 5 12 0x1f0f6f431668a1ba518bfcb23ac749b47abd2db6534d)
(br 176
(pk 9 37 0x8ade194517b7b2ec4b7e454f24aa197cc61b3d80c6fbf24a70b364d4e4a4e3db00677d02d3cda3685b5c378ae313584147e4d99e2c313a4e6d93536b8d144f29ca7f030edb7de87eb269e1ebdeca379828918b33b982ec4d38ce5f65c6f8bc71def23e17d7cc4a6cd753248b65689bf1437b059911f9395d915efda79958945639240b32d15fb4fab6c3fb79caaa4ac868c715ede996cbd39326726a3a4d6ff2d71b4d9f2cb287caa6f35a0cae3136af41f67ce5a64d4fe63c1164f792cdf0db50678d95741fcf7b97b49b25cce314dcc74937c34b23507bc6820fa1ce5e4c79a650695cfe6d07d34ba59551b8b4498b40b4f3111724fe30c16aa8adf698df9a4dbf245b5fe34a2dfe5b2465975a2aa82ab375e4c85fbba6e05c39896df33ff4f26c5b32971fedf9a1a3fdbe189be1acda1d7ed14d699d2189fcba6fb28fe16d3551d2826d4d4d45a6fbd3d68b25ad2dc908a0cdf723f82c9aa2b4ce49e1d236b90f905541aa740a286f8bb4b4ca4977b6a1bb3)
(pk 7 27 0xaa8a5ec8a62d2cd9256afdaf6c1f7b40fbd67c8b82f49c82c1ca099ed92314df67c1e3ac575fe58b6f1cbf917356a1be2d9e37a5c8883176c8b175f9b5fe0faf565a61a9160cc5ad0bafd7a82aa690cb9797f8823196350f2916bc5c9b6194b8a4b556fb28681f3785635551b84b3d5942a6ef6af4973ec7bffd060fa28660b3e15cd37c3779655d)))))))))))
(br 166
(br 141
(pk 9 29 0xc67464d6b72d4932b78e923118c6a84e46018625a271115754d68e0f4b51c623b4ccb2ab7c465a3fc95a88eded3c467ecf1fea91bf6738c5e47492b4f3d1d155fc97253f04b4c7f6f49066327a3afdabefed34d87e4c3d8ac607f544d8cdee74121abc0680887557b52f1d2813d669acf5b9bcb7b538e561bf12a75bb36668b6caa6f77f6f81877b9c766d3514cda31fe5521b8370c8646e0ded96cc48de433e90ce8ed674f4cd1745cd21fb784d3708ad8c4de968acc7ec6e111e86a314b06ebaf7b176309fd43f40b4d8c633a4470f85f691353f994d6143a3ecdb4c74fea643faec51e5776c7f59269b306b6f7fb18bded2f25c00fc060fda41f105264ffe0358767fef4a15a61b95eebb8ce7b358024757c6b7f91d9c5f09cb7904dfc379a4d4ff3f19ee81f4607ed9034d9feba23e5118b8df5673878450b9d194196a59774c693a4309bcb613eb535844378f)
(br 133
(br 153
(pk 6 21 0x96ba27bf632d34dcd6729a663f41110fb73bc868f630c16816251f67a08fc191168cbc2ee221f27fd1bd7a829b1e3347b69fb4a928a27)
(br 161
(pk 4 11 0x15d7a652cb08b8658cba2723a6ee34d)
(br 181
(pk 5 23 0x857ecfb39ca6676ea5abe80b12d717d565a5d19b18cb8c95142616aa47)
(pk 9 35 0x1a469f1cdac4b447669375a212b739d77398be96cffaab10dda9b91c3e0cabe80b4cb42e69251f3113bd2d82938586d27ca7dd73ea320486e4aae39269957eb7c1fab9cb753723a145f37d2d25bc3239b1a3e2fc5790161f4b3969f3698eb9825f58c6372cdb8ea95cded75ba49ac86a43a4622a4eab1e9bc9686170ce89de572915cefe8fad23a46cf37a3db3e43653931a0a4b7c7227112c2cfaa31c51a8f9877cbc61b1266c444f6898c4ed74f63b0b876daab39bca59bff5740d408997ec4f55a0a487dae6b2b3ee79a5375dce6f208817fb7746850c9eb46c603e4cd68513cdf4131b906b94ba470f073addc6f2564be3e47dccaa2e2ffd3123a8283724a46d369e8b7a25e8fde87abd7d23f0e8186a5ecb2f60b5c32943281975cef21979dd13cac19bdab12ebd813482bfaa4df0ae489c320f630a4959e64e68fc529f472283e19faf2aaab39c4e6f91ce8192616fb5f063260b6ba1c9a8eccf6f89d17d2135d86add1e91cf86853e958bbb494d511cc7567390af2ab3a25fd7213559be647a49add241f1d2944287b2de8bb3))))
(br 136
(br 145
(pk 7 24 0x269f47e6504ed69a4a156ca7d315837f4b4f0a264018519a47dc87cfe1fb7949763d03e6bfa15976f4de9306b06359c8eadd582656ba7b426fada529b3d27a65e8c67fed615dde4019768541b4c5f55a5a48e9b5355f4dce5988cde725d332d42b753525648547)
(pk 9 28 0xca69c519991db6263d57dba6f408854f653de59b945bd23d36134735a580247d6d2d653400d508f32736cfe059323e48c485a2b7cfb792f7752c8e6f35aaa90e94b396d4c55bd8088e7e1a8b28c05b7c9b15867fecb5cd4127dbc9ce97a9cdea5c9fa8abba738539e64df3f02c561b915caa25a66c3e05d7c6229c4added406d8d65d590ddaa19b67e6182b27b368108976a70329ab74f4bb5f540969f9eb1fa919f7d42281f6b1233d70fce46e1e8cae96dac4787cfe111861b988fe1604a2936df1893f596d31232aa1edb35964fece398327a7e5d0068f9de67adc2c8fb599fae0c9fc196d645b3f2ca3d8457771cb7891763f78efe4b0ad9cb6e74655158576c3d5905b126d3bc246795a3e71c4cb20b6f044378133c56730a32cfea48f97474644c56c49fd5f3bdb0de3c5377cdefd0dee627351947c09b65d9ad4ee483aa26b9f0fd9cdd3d06a74a76f856fe1353d55188e9c7b737b8c47a96ddf2539dfd252d65e3))
(br 145
(br 156
(pk 8 29 0x1ad19699e91de0828a3030dd4e7f29eaf9037920f62b29ece3a7d801f1fad9f2ef2c1729df66408fa7f383f4dcce9c9b4b843a58b9d6a7ccee33edac0fb4c176b25cfb1ce9f4b463352333d261d23cf0fce64b90193850e80a3e46769de08b5e2a8f61f91b7adc46fe132b3be159e865482e736f8320199e223d2f7fe3fca4568dac230f8034dfd1361733b99e19da3ad34155a59ce6f6e8b0932b1498b3d24ca6e1f64fd62c26cb74e74153b44b4c84d2557e967d98a24e79a13866137b493f8ed9e77c7a4b9f65867394f6e827c5f558eddc330622a00d1f1e92e4fc97b00305eac17263495a0d1b1977192d23494d59)
(br 173
(pk 5 19 0x35f355d412937c7a6765074accb2f4be04b7a3dbc98cd28aa4a685f3a0893)
(br 159
(pk 8 26 0x174459f699b4e3a3e0dffce474a4de7fb7c5192ff67c2b5d5b087b76abe9641bf62d962e7acd929f7725e52a71e95bfb850ff495b2914561bc28a958490e835856cbb177f3aa2aed31030c34d7d3e4989796b3ce7f49fb8557ce67b03e2b1be6fcf00685497f17c262effc125be84cc8be856e8eafa9ca6c7f93471feb4a56bce105238eabe82a884d2eeef25d39c5f196ecd104b4bbf49b67ce55f0baa2f2bb8be96b6929a8540eac691c705e4864bbff265acf5f503ff492df0dc2b6f07a722eaf8371d39e5d4d7f633fcba7f38e1bb4f36a0685494d59)
(pk 8 30 0x7effc2e4da08fc0167c7376b8c1bdb69a6e3996cae7e52cad337a157a6b417242ddcb639dca062faef2c1dfa39db1d25a1167c1d3305515deac19733e888ebfc3ae0b9a9ebcfbf3aee5aba2e9ebfda6a8bf6d707d6108aadce21ed2da7803651c85d8cd61859c25a1b802fe419ace673ac2bba06fd99da672ab05d6bfa769c863fb69a09907e5dfa3d2d35a0a06ab5de58cf7282de0dedac9ba2ff905cba31aecb32473342ec06e74846d843dc132e337b1e95bfc18ed99a8b3e7ec64bba61ec1862a7170e6565445c974bdd05fe984ed3bc2bfdb8c175767d07030b0dcdc6fdfa40b992de70a0d1f71b3e6f9215887b3edfc1768ad3f67ecccb207f9cf097777794d261cfd47))))
(br 125
(pk 8 33 0x1be1ba09294c8cce5d69a581b8d55d2f7ece56c7a4b07ee76c2f0a33428acf4b98a4554e2b07d14ae7f4089938aec2ff53bd8eb1e9ce8a980d56fdb3e5ec74b3c94e467dce74691fc9c7e1777d2c271bb4c6f9fce5a61b94aadf461087b04e7f5169ef69484dcee94d0273f26533bef69dece72f66034d0dda618462b40ddcc727ed7b6584b4747e3eacfa09ced3454b0db4d1a956699d137684e6909c6a5bba3906edf665b37cd7277d1becd36299013e1a498069aa8bf6b68aa9c5deb8ed5f32f213091fe14279609d6c7665e953a6858bb135b07d9c9)
(br 181
(pk 0 0 0x0)
(br 105
(pk 8 25 0xcf0bd765d2f348d27e09f0068aa031462c4a04b50ea7158e8160b87b54777b9bdfe9ce091361d1dedf17298eb418acaa7e73aada6769bde3c3bf4c871da2cf5db48740373081656f8c497538fcd226133a6401aa8bb3284f8eb232aad18898031d0efc0d5664fb1e2e34fd1af8cfd1fdb907480b9736886a73bcaba5a0a682e254e7cd157d5a2a4fb5d97313011f878e2e9edccce3a3f6bc5401aab7c3f78ed0568d7caa8cd21f805fcd709e09afd733f334bd95a7c512c0a9d0e05c9e4b8c4cd95a24b890e3b9b2b49f5163c9b34f454bcba668f7d2b5f5f08623482e4f4f3fab826136bb37f2a9d34bc86ab6096bdce3c91353392e7cde3a3d8fa8c51e71c35624016ba054e406923a876f)
(pk 8 32 0xed0d6a99e6426ca3a5a81aa00d9efe8f0672db064af74b6a7812ef6c487a30a147af2f923a6e67adbe61b81cca64c5c8f55e12ed056c94f98c93b48673f69bf613b3cca5c0ac5dbb5464336c95e1006cf794291d36231d34ea8ec64165f067471340d55b19006fce13ddd1f39d37793c28e587a8a3f653782f4f05f4b8c874ed74270c82cde8a823d2ec00e486f173a7ad18673d1ed2009745f313d212c2bcaee26fd2cfa6e831739c6253c971bc3d1d20d294c17316920d2e647f2f85b694baa9ab9312811e97ac6513e85725d186d726da0a71d244da78e76b977947f876244f5b176608f73491732d50bb177f65c85f1c01b44f0c0b49269c4f47c37249fdbc618d86e6571dbebc713cff1469f95890b2ec04df))))))))
(br 170
(br 135
(br 153
(pk 8 26 0x79256d6a1d03412d888b66f0f2b022b69c3b798562d113cd9f2333bf67bdfc0dcf02d891ef7f65d013681b9e0f83c939f03c777d4874d3f24c11fcaccf1169b36fa4f0c89e4bb3e659f780c7d4e3802809be6a1c223795c3cd7778628cda06e240bcf7d397fb361204de897958fb0ec9e6403e7627a0cc814091fb3dfe6f2bafc2f7bc820693ed90b371fc7f27e5c27a6a31ef671b42f3fbce28926b9fc517bda6b4da5ed9f4566c8a5602d2324565ac492e71d0166cae42ffb5d9f6984af4113f3ff2e4e13c7bc1a19272f09efe6b0f66e2f6ce3fcb26fa42e5db2e948a9b)
(br 155
(pk 7 23 0x2b3d96112b84e6215bf84e4f05e6e4b86645a61e8cae89bab419e54c72d66712266a87ed058213bde2ea589c62d7699ac5d7bdcd4ceb63dede45523fcadfd54e6a51a8914b537d53946411fe5e78df0ef3c56359faaca6830af2e9b99c1f43)
(pk 9 40 0x2601e76bf6279797364f24c05412502caf32ab298de57016652277ccafcae9ed51961a139d69b84ee4d6111325ced15d26f8fcdad7089caa20fa18654cf356820fa704e229b04e657a2617afd56825ed2cf2af26e28078696928ed37298164f240d5707d564f16922d75f9b422728b2ca66f92a0898aedebd7bc207247dbb65e432f6ab26f2db09e4dcd15e81e7c0f671c8827a3f0c9ccea89c8b53509caf559365ec1e5721c8db41a6c294e488efc0deb969781a4cb6316b04d065a1a0c0d532da6ca7d9d359f394611c24f3d81eecbf394aac9b7f07a29a14bd864f4340b579955cf78b65b3665256f16de8af2da88ed260f97b04430fb6469a835d15e4b9ba63a489244a1a3d1bede91b637c4f892ddf9fc2f0576cecb7512469c05e11b6ab92f3214753506b59714e1a433fa6a30359c45b69b17b6c5d31cf07d9faaf492dfe18b48ec1e1444d8765eb974fe4e4ae7bd4f95e4cf31360f2b9586f73a645cf0fce99cd6132493d50e65aa9361f2aa317)))
(br 139
(br 153
(pk 7 24 0x2f378c42ed3c01a6b5cfefd8f791bc726c2ea79631324fed3dfb8f130d4bf13c65f5e48ad1f78e3b8a5f9f8979e67f548abf24cf826f0f05914562bcbd51fa12e67015a7b2ef3132318a020b006d71fbec08c48ed9e0f79b2e4604fd76264a6ef1c572f137d05bbc67bf8fedf0e19e3cf31b916f40b27)
(pk 9 34 0x1c84b921ba29361555fb26cc99e6f86659a5975453718a90eefd7b1e13d190574ce13cf4742d34c91711f543749ca26d2e39c3c158bb283ce4864c18cbf27d794bd9713c97650d9177d1d825e53747c4f7fbde55bf270d74a78e5db7b2e57559249c48bb692af3535ea249465509f0d25d92a89f52149169899be5d4ad3d9713c8d562abf35cec571d9bed3c9b42c797f94f5b92327b4d565d365ba3d1fbc901b2a02bd2547cd2574b65c23cca5b2a9f1c2f37bdf87a730a4955263dede3b0f7ec500124d38fcec8627585e8f97b7e57ff45479e7e8d2d77bc6faf62daa1de513c9c09f5f92728784c8ca735cf34578e0b9253a6d0e3b2566453543fbf47c40eff2a190353e4a3b3ecb453241e4bbcb3db0d72f003f234bed397b551ca694b3de937c374797b5b6c9552e1f94bca9c6777b1ef9b97b2bdf85500c774e7657eff3209fc958d23ffd491cffa6949d93d66b1ebef2e158872bbfca7d7fa44cf3b4dcce7643bbf4d8ff26964b6f292ff5ce7364fb538263bfe77d04f3f403650ed26df0dc276c26fa649b3c7921e35))
(br 140
(pk 8 22 0x20db18a494d06ff0b87de967cced33faf49515355417668dcd2b5239acda1885ef4ab6cdf4de3c378ff0b54267d99f3db5445359f276ef587c26f78fb62424da461be69ac2f1ae58781f062ae1f3709b381f34cce7f2326f588e09b47bc44679265c3dae7e2ed541e46d73bc760903f269c088c4cf6e0f7ada61883dfc7f7bc8ef41dd58f0baae276c16cfe2db8457a2b53b4d9f3bc768f078dd640f21b12ca926b47af4ff32e46732c29d)
(br 68
(pk 7 22 0x648c1f6caf35aaad4b55318827dd698cad4ade92ac185edacbda6cbc7bfc74a79a1f56c1e6b97a9d0537433eda8eb91572e8e3e87af5896b8231e05938662ac83d65b6aa269a72592db7bfc7516140f2796d144e9b)
(br 133
(pk 7 22 0x1383dfafb4df7b9f4742f9f653ebde9a6708d9ced368ca9d378f3e9480adf1a4168acabd724b0fccb296a4a699cdf1d0f09d1c4bc055392e32526bab0a1293a6e8526369483c9e0fcad2cb43540dfb1443e7787b120b5f9ef36a3c915fd51ef2733c672b07e287cdef47a50459b4525bd59)
(pk 9 29 0x7d6d0b4d6fb33b3c7a3a29ccdb4db70c89d36853ea38276d7209edc35fdf2bd04ff73e473942df88264e4625d1d37cbdab1e1d132ec7a6719c575518a242864564dc789bb6478d5e7296ea4431f86e2bb7b9a8af9f33a06b64b7d825b062536c9bd26713d9f2c95b3613ca33d5d037f3e8b86d599a03eb28537ce48eb4740f83e4c629ade5a7795ca54e3a65cac0fcbd513e9e86608670fa9c44966b2dcf1fc01b7c28db06fa700d6e672ddfd1529cc96e08aca7111b89b9ad06cfaad7e567f4d3e918c9ad37c935ce4bd6837159dd702ecf949108a09daa8948f4df67ada6c6a3f81f310b8647e4dbc9f6cf86ff475749606b9b57d6c56cf9756e4c96e704fbc92cc84c442b57c226f55a196c4f579c979e133a13828f724b618a307cd68196e377d1f90ace72cfbd2832d3fbfccbac85ef43cca3247a6da69a52671d3589bc9ca5))))))
(br 178
(br 102
(pk 8 35 0x1d902b7d991899c75563f318e2aa980caae40df68e8e92ebec78accbfcdcc940d57529a1107cfe92263b01ae6868f8bb9f673a3ce47494aec6ca2b66c3f8f83524760fa69fd18ae4e1faadb88a8d8e31d1c536a06305899b2552ecc704f8030d18b991a6ad728c7b73c3f52456a4051d8b8b7b6cab50b91c951eda1fc65481b6d950e0b55037e80a470dcc68f9cdef0f7a5827c7a9a5ec94e3b3deb4dce736bf6e6fbd1f3ed034107ce4561ceaa59ca3219682423cf2a9cdef39656b9b465ab9b1d6650b39cb456230d07ed8b50ba35b36834aae4466fa1812ae5a0bbde39c123fd0df8a9388c652c74e44f9f8b)
(br 94
(pk 9 34 0x11fd45bf65d492ab98aa5e81adf46e6fda14ab965d0ec98baa21a519a3f7c88c7969174a118b97a926f29aabf67a6ab85ef09bedb955e62afd4586a22118ed34f37ed0a5d4b1731dc73e8dc32aa4e5a37c24961aaa9e64a0d4350a9ae4313244cde7fa3195f868e6370e61abf396247ef305894cdd50fd8eff37c371a46a0b0fcdf7ec65feb9fe1f36af49237659bd9b47162f62c7e220346a9781ad2097ecf37fa2fe8493130c1f37af47a326d7d3926a46319fab8e61fb192aee00845257a6d02e2ced698d22ebf271a79fdbdb3456deb4dd514b358e948aaa023131a0868c331dbe5d0d2d10d43469528ffd347121d98cbaaafa576f0365e06aa98e6f2e98dfc97859b41f5e8a6fcbd7bd6e0c8692af4f78dcbd0ba48880d32b52703479dacd8f)
(br 86
(br 214
(pk 8 34 0x9647e895e73bef584f0c309b2cd8f5a6ab170e9be8c6afd875691e5f23de606fb1a31a935e8677bca487f417b725c282ebb18e227d651b875740d73e4e1be3126a4339ccef58346be4cae49716090e88c96ce7662be8230d8f311d947ab8d6748d724cac71ad2dbe55b018dec8fd67d1108f448c67ad197c46ecf84fb05f6c92d1a505c9c675f9b49a91be89c22638d44a4513afe5c59223a561089768b2d04f905859c4a4db24b0ba1dbed32d2ffce53cab89e14169189dec9bec65fb1cce8fca1baf41afd7cc652ede606c947c0dff214fc2206ecac6b357842f349765747efcda1f39226578b7d0467f15f6f5ef23c1bb1c4f6e1b21a46d32e9683eb713be8af261aa1db)
(br 222
(pk 9 26 0xdc32f31485da6f2cdb1a2c328c1a9e86574f24e2678e6fab85fe6818444c355f91eceb706a8c57a1a2df440d8c4e184dece57aa886e39e3df435219915e1b55f1ef3b623cf6cb667f1d288f7d326fa15fecfa088eee9a00c468f10cc8d422396d08ccaee174d26b1c581a00c99e44d3dae835b52dbfc4ec711e352345a5de72ac7a578256e7bcbacfbca08be06c286fb48f56e7bc22823539328340d37f4159b2e88cfc0dff11c58357bd6e650f903736c1a85dfe94095bb2d441747938646e5b33aa89d6e7bc5f419ca2c9831c59917cce5786aff9796db4aad3ef744aa27bcaf30ddfebd78e3dbb95d251c23155837aacdb44121a7db711da91e9534ab234183e9af6b4c95fe262fb1c8f3fae96c7f161bf6dc8f32aedafdef1414aa7bfc73f378480da23b45be928b8bb9f3d635097293818fd3eb9232daf63c6515d58bceff31f37d825e615fb240e89eb85a7d031ce39b6ab33aa9357b5350a820d7860c58c6a358b91ec7209e6aaed18c1bc782503fbcccb3c70cdb1e52bc4e4323b6b77d0962f3db3682265b57b1c8fcfb449edb4855d9ef47)
(br 206
(pk 8 29 0x11ece7d230c6dfecef6d1221cbc7d72313b4ba4d4917f31d5848a0d8186e5a7b4ffa2fa1a5d84415a953f6d2f3cc3aea2de7369140b23fbfb14ffbdc1adc8a9ac7853fb4b927d31c106f343b41bbfc799ce504fb168664292bff66b26cbce67b01b1ed31d0355ebb8f5549534f7b1c3b2640dfa2697bc2b72bc7a115a9b4867bc6a0df3f6f30583f14a24866336969ef544cbfd1647b93c335aee264b0a19036297a3741975a637ea9352286ae44dfe6d5aa6a2f3e18c1bf5e1089766d4d413e98e3d6a1fc58af3a22ccae91f0a0363f298e7d1a8f5544c949c05eec7037d31c867d231a95e3d130bbb64f6af4d9784e1497c9e4ba7bd9f3388c7ad12f1cf7cb47)
(br 164
(pk 6 15 0x319e6a8afda790d6a267221c7b44ce0dc6b3aab6991a68f4a25ba56caf638ecff0abd2d5ab3e8190c2ec294f21b5a69c91f90c6b5254b5ea2ce615ef7d)
(pk 9 38 0x32d6b0c7a68df7690caa5f4592d19688cf4964de4198f5ddfb4507d059b2d7f898bec72a85d2934fad6aa26ff791a8aa353a0bceed35a7b2ec5f552d0c231130d47e6d7fbc8dc7bce769b74aac76f656137b25aabc34f62f85596f3e392dad19e5fcc1abcfac225faec1d5ea33e67be2c1d5586a2a59e1bc8c430beaa20f9032c30e3e1b1c5f0c296c6de725c590f54c84edc46876cb6180d8c2df9630150edec20ad33b4ce3d32fe6e6b6153ede718d5c0bdb8e11d296cf91c2194b6f38450e3a57b1e35bcd443fb19399fd94d5b864e779817873fdfcd748f2f8c705dbe674d17eee4781b1432744e3b4d69fecca277860be5799fbb9ad618f1dbca186f834da675b8eaf6dbde194b8247da8fd9e6bb8be43492d6dd7b088a8bf71e659b139e19efaa8b177ca55173f65f478b78fcf955decb7e41b85d6d8e5bde70f9dfcb4a3deaa966d37c864e14fa059a4b7f4d058f4d2d9d6318c6ebd1aea8d682f30a23262b9fcc72ea2d052f3deaa3b130d23c9c06c797b57e8894df41b4d0554feb54d2189b9)))))
(br 70
(pk 9 31 0xf294fe60d47ad30687a1d325b6c37459e6ce3d9672633c1135dd2478cd51351e16529b617584650554abf79e6cefad919c37cf9ba31358ad24f9bc7797ed1b2b656a5d8f5771945a096fe9d93ccb4cb1e5ec375b8ed9f7ecb70a43a378679720b93954cf34aa14f92d232ecd18bb65e8886e79a4bf70326bbc215fb7394f43c7a06313589abe8e17deb0aee4a46fa2defd0a5bc7cae27391d97dba5787a3579430942ef2a7deb29e85673eb6566afbc2fc7cbd91fcf8d253d0e5ec9a89d262c12725d3bcae57cdcf5837798d91e66388c347e6494236c37bbe675fd358f0db263ccc7853f6452bc567997652d3328626a08a33ccba57ddc321abeb4ca57726a83aa1a354ec86d34125398b03714aa2faab6cf332bb8f5fb2567115199d24355a824c7545fb0dcba2741247eadc9a9690f7433fec86276989bfd16479f1e735f60873dbc743bec3b4d43b5ececa0ca42e465d847bace15d8f4f4d47)
(pk 9 34 0x17b8f84a819f6dc28cda3b0bc738ad3d9b42f96825ecf78e71a915cab70ac9c50afef67d6a9a2d7708b864f7ade1c7d13657de1a85e2888fb798ca7de7dc50d4d5aadd024b11689be6d293ce3cb44066e949b26b688be941f088ec47fe5d99efbc5cbf260bad23de6c711eb6322b3e8d44efc8f6d17eab132d368fedc587afb21de6523f35da19e386a963a39c8d7a1a9efbf08cfcdf9e6fa2d24aa223dffe94166d118bc46563b0edbac202fe3a52032eeac2b23336c2b254dcef6fd9b59f3defb2dad4d4121c625a1a8e84b1f1583e65b72d0bed9544417c937cdb1e12b646c85def5b98e3ab5261936516dd1317c95e65b0673e29fc756e79aa89714abaa8c6f888236a67aac58355bf42df3ed99e79c797ec7131f995969546a860517627b02bc740d1f96d17d470445ec738bf73db35974bf875aa682c19638b9b479b7c225b06de8649c1e6661ea8f3098f3f6554bbf43b3e947ed2c4ee78237c86e4aa8a638ed3505ef16c877e2743a49fe2c4a4c2bbccda0bef48f871378e7bdfefb33e57bc731c9412799767bd1c0b0a1e18c98c688d5b2b73ecb4236c8d165eca4bb0c6a6069a4323f9)))))
(br 160
(pk 8 23 0x197933691fffce71d2cf81f720b2ca500fc9733f9fe4e4c0faa86aa7c169a57abf561de948e598a25cf09d57e92472e66386a7f1176cc4cdaa9e88b55736f8c7ff2ea6826d23d1d91cb7e55f2e96a69380b404d056b48e5bf1ca2f3e39fa6f93518a57d1d23d23b360f85eaf8c7aa2f72409fb637ffd3425ab1631efd990e1fd55b13cdfcf11c92643d8c6529631583efa6d8f)
(pk 9 25 0x6fa69edaa40c75c5a38537155159b92e9fe4a5a72fd8689865164e7fb699c53df99b5d8cd28a0f9962c862724eea0adcf65517b5298931d58b2da64252af758cfb3d32b38d23ad9731d256ebf7faad37476c7f922794a72c6392653f0309a19947a1f2aa483e268c27b7b65d4d3f15534e62c7a3da81b1a967cdaab312cc1f5ba49644e8e119ffd1c1fa9c9918f4ba5b6345879030b5ca2b297eaa1aa51c23b5b9b49a8e4c4ba9a0f89e3ce4c9ad044c7f6dc99130f73674915fc7262bb969743f33d50e4cb987265ec8c4c7e56e6e941e7c32cc331e390d4708e5066b1887265be37eaa044d6e5d4793a6ef681a1ff4af8e748a0cd9558eb1357246fbcc84f034d3d9262dd4bec7872659e4a6311cd1cc98cce4f54efbefc8f18ccbea069a26ce35)))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1.result
