import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2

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

private def cellTable : Nat := 0x1000c48005e9fc7ee000ae7e9f980053c002c2001967d9f53eefa1f87ce0008b00077800174000c0f7bdc7c1ed3e2f64002c4f5bd50009d80022400368f3bcc7a1e58005e1e478cf4bc47c9e180034400382001ac779dd3beee4002acedbb500097800681d875e0018d000403aaea1d674cecba5000f680006c00030e7b9d0000e39ae64003e4e5b94741c9800111c871e0011e719c580014c0006e0004c709c1800129c06fce1b7c711bd800231bc6ee000eb0004e372dc1ba6de00143000c736ada1b66cce8b64781b18005c4001f4d7b5d000ba35ad640016e001a30007680075c000bcd3b4c6a1a5352d21aa68cd5b45000588005c9a067e001ab0004233ace4001d20008e66999336cc19e65cd0b2d0006280016400084c9b2500032322c84001f0c7b1d0003e31ac619462e000bd0005a312c418a61e0010b0003430ac24001e4c1b05000c1302c040030a0019b000f18001997c5ee001d300013800079785de000210000b2eaba400022000005c9712e6b84004420022c5b96d2deb61765ae000465a9698007696859cbcacc5e9652fab217e58cbfac46196132ab01b057e001810004f8001cc000d4adab4571592baac4001c20016c559552aeaa40034e001b9000de2a2a815253e0007f0009f80072c00388a5a945314929aa414e51e00193000cf28aa214650ca9a8500053800651404fe001684f93d80032c002949da7500098800219384de001904d9352729a13c4cca0a6500060800579304be00077000ee8000ec0005c95a55000ff8008012849c94a4c4b1258001592448c96a4500086242904002dc8fa3c4b91d8005fc001fe001c8469198006b91845c8da2d0006922a8a11c44e000b9000a92228840016600091000f4800764003f485a14431098001690841e001cc4190521a8210e40c87a0500061800291003fe00137000a21fa7e4002787d9f43f8f92027c1123dc989ec578f580039400198799e5000b5800690f03bc789dd0004b80070c003a8759d5000781d2740ec39e0014c398e51da7240036e001eb00015800894004086f9bc380dd1c26e40022600032368d91b66c4003be0020d0000a800848d434c6a9a500107800090d033c6899c358cd1ae660e232e000f4328c9800398c831e000e3000a018a620c630e0018b0009a182604001420015a2f8bd17e5e0c22ec719750005d800154003a2000410001f16a5a0b62cc5b9650003a8004e0b02bc5895c2e0ad800570ac2ae0009b00054152544002c85394c2a8a5800374001060006c288a1800784000e04f93d000dd13a4e4000f44d934280991464c4001b6001862589512e4a0a424c5c9250004a80049400092002070001111a46400404459150001a1124408e21e001e4218858007388420c4790424081800598801fe00177000a38006f87c1ee000a21e8790fa3c07e1de000c70005680048c003f200117000140e2380721be001f41b86d80071c000a0358d41b0690e63407419c3a8cd000648006c4000f0318c4190618005f06017c328bc1d85d8002fc00132000aa168590b62c4001be001a90003180013c00078298a41505180079c00422002230007b09a2640001600008128490962440000e00002118458008a84410c2388500114800038400fe0000d0000207a1e03e0ec2087413839800828380de001f10001806a1a0360cc27864140310aa184003381785c1582d0ae16400332001480a8298006c82809e00093000ac04a1202608e000d5000678001bc00222001f70010e80004c004300d834070198008581805e000380581503a0a40005a00215001040220801203e001ee0380d8007f00c02c098140780903e0402001c1080c088050560205c00c488043d001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x30000140000000000000000000000000000000, 0x24bf89e00000000000000000000000000000000) ∧
    ClosedState 279 (0x1030000108000000000000000000000000000000, 0x249609e40000000000000000000000000000000) ∧
    ClosedState 279 (0x1030020100040000000000000000000000000000, 0x249609e48000000000000000000000000000000) ∧
    ClosedState 279 (0x1030080100040000000000000000000000000000, 0x249629e48000000000000000000000000000000) :=
⟨(br 136
(br 119
(br 156
(pk 9 31 0x6f19b2d644f7cb88cf982ad230535e0d52b06733ddbaa7c0d23535047d65833778b5e36895963366905ccc1d153e8f0e8e7c5ef7e6efc80dc18e8cf180c2b94adad719892e27f8a3138b0c32ef95c627bbc31b98369a71ba1a27dce569651cf81f2b6d39f8b5e8ab2a7189c7834795ce64b4bc062b2d8761df1a9cd523619b39af3aa370cb880c962a3ae7261863ecd19c324bbf71fd229451596eb6195dfa7f22a9c99d098f96774266659d347874cd0b26df97e719d1e8452f7595a1db42c87d2cac0952e9dfa74d6ff8f5bca725a29351ec3759b5a6cf9889622930c68af57ebdadcfe75e11eb9819369d258ccbd0d08cb62b164ef3d46af4a7cc18956f9a6b2a71837ce7661b75a505fbf2439c9434c6737da5e248235b60b538ef5e71a3ce396d7781bb48a05ca7769ff0ce32a0fd6b75df1db4a7535d2e30f8fadf20589a96e6cb19c46a5ba75671bf13586d4d609e1bbe61d8b2d1e0b9a8cecffe866fee182e8f19ced58a2aa9af0cdba892dbadef4f)
(br 159
(br 152
(pk 9 34 0x19956fb5faa79eecb46eb28a5923a6e0b7ebd15d1137730fd47743233303984a4ac5f766cb6606855e8db3707e164ddee31c970a4451f3ddcc7325aba33771b5bade29df773590343125a9d6283a2b5dcc314556a12f6cbb8ad8e0fa8b799e43b69050e778e6cc99e6f25a9dda7ddacc8fe836993339f1cd2e4c0d1d68b0496178ef7fd65426d33d62a746e3bfe932cb1c0ad604ddd5a8b2dd6b131c99b42f294676912aa7521a378d1ddad6d93a92435c9814adc49714ea4377d2be48d1918f4267b5e9be6487054711374aa3318012291dee4a3d36834debf1dc29ee1bddd8e17b06db8a3b8cb84130fc8eb26d05775b66b199bc17363f55b2c8e334536af497978dae23680db6e582e53edd7ae6d535a3896f7511dc458c51b9fdb3ac49735897e2fd67c98416d3120f17e892bd3f905eecfadd620a436a58da4d9e1ef07e473d712d7acf9ccdeb7196968f148abd7eb891c64d27ba892d1596c71648e4ddcd7aef688f14678218f99544722c07f90c57a32037fd1166fb7228c5f2fdcf98eada87af3137db44c9d628149f3cd6a2ee525e17fd23359eea2279c6ef048605eb9da71c6eb6c0c738f)
(br 122
(pk 8 20 0x3347629aa96cc97b6432452a137186d8e13d2b71fcb1a7719ac6769a788bfd6584fbe39d167c8b7e7589bbe45154cafcefb1d9f29f6e5fd156099bfac45873d9a33acd09fdc663adcada42a6f06f7cd7cb12c478a54df22a674de31c36fc5513c1aa938c998e54e5a37546ae481b6944e7638177e3a568e5739ef4574e038a53e4463b8436b2fd2dd9e71932fd6fdf12db4e783)
(pk 9 34 0x4753ca9c29fbee6a36f17ca375383de8a5ddf638f78f12e328dd4fbf35fe54ef30af3f1bf505965f9b4d5588f993b8f72b5702ef464dbb986d37bee6afd4175df9ee563248ea7dfb06a74165bf95d1ebd0c9dd646ca3af192c1a398e7b8db3653e3c7bb06edbacdab7713acb46e3fd395ce67773c535e11665db49e4f754957ea0a3ddf0cb4a56eb6aa2df9dd2c6250cbced94364986ba795c57b776cf760cbfb28dcf32613fd322fd735e8dfaf29fe50423aca3dfafe82dae718e68732be65427ba3c32eb5b80b668e9ee4b1b3a37ecb28c6efd4118a18bd3526355753b22339ae629190ef92b7313c8655799afce13a7adc87cb02c1abf3bd1bbf47a73d1385f704d4e1f9bc16c9aea70b9c6d8d5ac53dad5b22b78a3df5f9f1adc6f30cbadaf13455103)))
(br 165
(br 152
(br 158
(pk 7 21 0x274535a411a6e6d3565b7509fe636cea8a2898bccc74310d3a92effbecd75c99cc6639fddaeffb220b0fd491d29feb1aa5d3a9559e7b917e4f98dc26fb9dda5af04b36d9f6777dd62ed)
(br 154
(pk 9 31 0x61986058cc3363a71e84fa5f8cc6c0efb5df665d6e2f565b9965bc3156cc6ada3798d8e04663ac5f3c9a752b432670e64d974f11a4b9bc9b2dc5d6128c40a4c736892efa75d237b32770913a2234a71f0d9cc14994ef7095df758cea20fb1c624f3efe46f399ac529ccce59b5a424a9c97263332c4515f2e79d70920a190931dc5446d9c28a27df86185d177d96cbac863a57e6789e7ba461be86758eee2323b0056da03a2a3dcc6d83f96d377c1e1ee6586758f4ccc346b7914ad6d218dbc5865ef2d6427f4b554fbf0660d713b98e61f7dd64cc327a7521afc670a5f9b56d864cf53c8bc7e7ccc37dc8ed30939bed4f53edd5691a3e91b2d7e0febbb4c30731f6589f1b23662455d56231dd5e3bd24bf3989b0c6004141ecc9bcefe61eb84774523bffc8d63077bfecb2bc2352434339b63b9cd530d9cd31a36fcc8a7ee715113d5a19219bf3c09169189c5237df70520b1ab320f1ddcc32bf23a926338436f3e4a0f8ce112ba54d492293b998e30291fb6e08d4ccf9a8886c66f5facbd43165bcd7eb38648dc69cc32624705b4131f33c769dd7092d70caca9d86630bdf63aa7c311eb53672910ae98829fd)
(br 166
(pk 7 24 0xc89442d7799e8dcd48e3bd492bd96665647c62292a4e65dc230d91482c1e3b8edc3b2d332d8e8dcb2d5f21a3b93e3b5f31405bb95d0f8c5f6ff1df9c1b7fb6d81659773d0db3505a9247631dd4e04c7eeed43e711858e721b5d073fd3d9888bccac9b7f426d7a791a3b85a92ed731e6ee6a1f978ae9da28b9bbb4d7782c6d89)
(br 186
(pk 8 25 0x30c8b19df3046def82a89c206efd4db2d3a848cca2e60687e056f4dd1457af05b37257f8ae9f2bda6c894448de7a56b337b30cc21646878cc6449beee681cd3378e64740ed5648d0ae35fe133d094522859af6d3d43d3d8dfd6a7c9ba9ef66a1ae1d904dfe36d7b05beef73bec88a63d0969384ff7dcd41e8a9b82f2c4737a6fa64dccf557b6f58a92fd416584bd537238c77b9a96545cc6389435a2fb8e68e622cb1c34b2cd351928834cc0d590c55ea85744320d30ebcd7c51aa4cf76683eac8e0d6d0295adea26afda7c070abce7cf6b986da30e6eac0a67332569b83cc43bec86f80de7a49cea4d8815372ba702999444c8ee62f)
(pk 8 31 0x187ce368ac148e7a769cedde746e9d5b54f65a9d5acba292e1e4d383f7bf18898137189fbab4970233749f19daef969c11496a8ee609ab5f2dd53deae6eb0ca6d87fa0fbec151afbb1812545b4c8ed5f635f92ba7f9c21f731ae82d7b998e36cffd2fbb0daa0f3b44436c0a1f6ad79fe0db1fd3fb412c8bedf71daace63115ebc4dfa110d0d70cc1799aac62493c845b1fe9ab861263b518fc630ff434133d65fdc53b0da834c7318bdad75b6ae89e1b55f39db6441fee73b84cd9903eb2737ddaf04c3fd001d8ebbdf6de3847a737da925751bb8dae3e55a9ced3bffe593698e8a3146b8c1ed7af6fb8cd01c6dcbc1643)))))
(br 122
(pk 9 40 0xad9378cc9acc9cc25f7fb024523124d6cc6cd4ae70bce6750122c66a7cd221706e6e403a7beb3acb23e64b1d377dc1b1a6338c6498cd758cc0917dce148ddf2624a026271a37542603279df06e73894c93382493a92a8613342854c53707c35b4c64df1295552f90cfa91ecd77cb1189d54866b4f5d72b5ba310969c2687c63a76b954327628053ce5566b554f865aead09467fd3acb24f490c634575b5e33954ebd77e90d5ae369a796db3406298341f1b82648aa9cee3acc44ff558ef960183e7fadb524378fa6e1bd4a142c69cccf67403337dc091f708de1f02ddc36ec812d9a48cd580be3649feccbd5a4676948e8ad77c9555a050fc6bf69e593bf93962b29e1321f52aa49d919bf9e54a7aca1874acc40d37acebf0cc33b9c27375bd53618e931c67f1ac5a5451bdaf53e737dc73d31a469c671868f84514ac4f26034ef383bf8dae049de738457879a7dce1821cf5e9f4477d1ac31c3ce1a27d77a3d9a46d3e3d18e8646d3c0d092486d94912accb33c86c3fdbf)
(br 98
(pk 5 15 0x32fdf0c9161fe193c89f1e8e12b1e986544a434d986cd198509f6413e6fd)
(br 167
(pk 8 29 0x799b5977dd64972075165b2516cf3820d384ac53f756a8cf65b278c81c1a79cea7d859f69702e090c6ce79d3d367a35e1acb398f4dbdf2a63421e1a355951c204cde483482a7c6b0c86ad0c92e8dd52efb85c69fa08f84f23e16c70aba17a9c41d9acbbfe1be803f75b60b09f4156413bc82e35801000a3753a34f4119b6187c7e60f399535b6bbc8a5f71982d16d3f53c6d0d2b1b64913c06b6aca6c1edd3994fd790d83fd081f0dae33916dd71a469fbbe8dd4e824b89e0a56a1bf63c79cda46c30520d901be6da59a728dec6b4fb74b2e665b269e3788e83e1c5177ab536b17dae245b061907b8c1435ba7326e8f7c6dfd4d)
(pk 9 28 0x30ccbcc8177ba688b433cdaa6cbd89c920775999136f6e37589b864cc35edaf5a131af9cea13e8f0cbd49e4aaeb718ce971eee1692b7118234bc991ee750c4cd42433e5a921f6b84c3e8f05c0b1235cb09fd622eb4addd714d1dc673dd911dd0dd6b1099d427cbda3c9a5cbd8de4c6ba596e764c308b4d849fea7c9bd226f5ec9e7330f4b929d497a2332c365a46c89ccde194d1ee8658cea64ee9e6cbe226d8d96dd36c9775865e64e68b0cb0e88ef1a2503e7bb1992e664d9308ef1ac895034ace27bb0ca963ae207e30ad125c37af0498df929c32f52ab5c2bba26f17cbae28a72615f1c3124f9646346d86ce4f8c6193df1932ab5c256bd9e75cea39b32f70d514e11b6fb954ac4927d2e33d8654f36bd0c45f333999a21df32f30569138e94ae9b478982e8af5375c309a5c05bd90deae29a1b144d9b7e4e68d78ee81cdeccbb3758670c1fd2f565901f31ae8bb13ad0dba8f05c67fd)))))
(br 171
(br 155
(pk 7 16 0x6b7ebed62a71ac8792d21d6ef3b8944575a8a4d09e75fb7e0b839e66dfab57a0ba46bbc534d81b851ace32a3e39af514c9cf82ecd73bf83aa7b173b8dc5ae1f2b0af3f4499c43b144d2f019dcbf43f32fe37)
(br 115
(pk 8 26 0x1073a636651e07875778d87454df7bbc2cc37099aac3d7de039179c2b8b1f7e095dc26fc55d682d20a2995e77664972fe6eada6c77ad4531b552f53faf2fc760378633a6c1f4b80df25d6cdd712452c514bce74a7dc28f39f5eed03b1437f0ddf46e6b71acbcd4f9a9300baef3a5dfaeed2c69f54a0bcd1b9a81816b2770d8347f1db155a63899d1cdc2030981b16c48be6d7836d51bee8697ed91a70f8c1e161b38c9987e63b0ef38cf709cff700e09871b904ccbb9c2838ef37d79368f31814ebe47c0fbbab51eacfb8363f7e05bad1bc50158e86ec0e6124a9ba6cc68ddfa26f518c775d868a036ab51c69a13823bc8c3ef909f395baf3b715fa137689b1e739ac6ee78b)
(br 74
(pk 5 12 0x61b4877f69e7f4162c69adcca46e34fc9a03)
(br 105
(pk 8 24 0x3be21f73828f4bcd6249dc751b82d991df0f16350db55c4170ac6943d6f3a7862e85450592e6ccb0dfc41c58351e6b26b9d922af30ab8d3f8c59730682f3e67c55c6c7077d74d284e99f8f46e639c23b12411aea86b04270d2f3169a1b6fe268595cee62ce828b1a764b3e8f7587cd74f19ff31dcea53ce3a377382a46971fcacee5629d6a26acf8838b3b3237a79c6e2afb6aaef619ac0c7ab161d75e4a9c9bb17862ba953e2bbeed)
(pk 8 30 0xccbf4754ea92fdfcadb26bf4a466647782979a8ee3a553577c7ffd7348cc3a797b1b02d8f1662d7faa1d8195add53e2944e6cc80daf06a47371afd76e9fd7b29f6e8be679c6e56934063bc62b5475d529ba2fa8d9ce64d548ec48ef8eacbee12615ec55e6f5564331f38ee4079d8e15feab8b2e256a739beee333a347a6b3674372a69be1ec734b8a959251db5a783c1b70987995f8af6218cec2455cee33b5629b95f5e6bc2577b35ceb16a9373eeb5e80a0576eea54924b127b88e2807415482e2693c3f198c66cf0c5739bd7cca7db63b4aeb661f58ef7a29fe7aa53f3e23d58ebf89ed5d4f1507b5ebf05cfecf86c500bd3c55d67f33b3e3b030eb1ca7880e1b9d58a874d6eee33fa6c8ac709269c2035fd1c9)))))
(br 152
(pk 9 22 0x1e636ab32da46635d8d5a8fe9ace263058229fc54536334d08dd45ccad658c3b2b5965914ebb929fe6b2611cc70a39bfd449aa7898ccf431ab0d2b1b2bcd6978f50724afb8ec1a9b3fd673e7113279588925511ff48a5c27119083491b55efb87e3b73439ac0cfd06ee2ad23b98e7f239ee9b56e018e9ac9af93fc8e3f1fee14d8359f0c83f36c5699895ac37e82319cd9d37d041a67899c5655a280ce118b3e778b7455161af627c5a633814b8d04e119a9c1aee135cc7da9b7e8745068ccee70a8a3767c4831b9882ef6473bf3fe34709e90e240aa29b3a3bf04ef0698d837ebd39934c63ae346ef50947237030f4e6638c56e123abf618ef23b3c13e1387630662ab35de6b2312aa9d3aadd7e4d29dfdc6f923e7c67c9d3ce3413bb8bcd37d4233a46033fa7b5ed868adaf7)
(pk 9 26 0x1ac8a74673991efce111d143b45ee1f75a71c319945ee3bbf4131eb8fd3a247bb0cc60d9196e11ceacbdcf312cb06f18738a38e8bddfb9f22b8b8cefbdcc420c5269ac763bcff1344834eb56fdcfb4865c415992614e59d7279f0cb88eab843bddc943d8cea24135a1f25f39f0506b88181f7b80ddce4b9a1f7304691b4ce1068cd99468370e665659aee0f9d9ac1f38449144f3e1c2246476738de6551db9b88189a870ddf8e346bb807ae5533e734384f323d23433cea9b2b8cdbab8bb847ccb586654e38650f1e48cc9e6c65521dcf248b4693a9e8497ef3f57153b4db84c65ee664c6d3591e898eafdc59a1f150d865e6ac7345f903eacae6b099d095f9c2cf82e33fed3c59438ff3e5f70e0ffe99ad6cb468ce74873b38a6d65347fc8c1d7fea9c25df16fcee03136d))))))
(br 133
(br 159
(br 155
(pk 8 38 0x758c913384e680e477ed936873cd0193a28743ab2a97fc3ee39a3306966d609f5a7e709508fa6037675db91455ba7d0df6521aed5b0755b8cdf91454ce697be3f9ad3765b106d5af4669f89ea92191c54e16482caa3eded3dbcca5695cf7ed777cda723e99c6de3518c5a56226036ea5ec73b964decd2b36b4d0119cb77266a3a7b50bbebf198ee1a1ddbc9c6d594bc16d33fc3a9fc660d9b0549a6daa0bb7467370e84db57b6384c8ea1594dd01c53088ccc7d21f28e7733709a5cc09d9384530df405dfd213cd398441a0cdfb4a63debb459269b4dde6e771b5cc76ea0b290da4ee72f7)
(br 125
(pk 9 31 0x698cd921bbb397587e9b45153997ac582e0bc73c5a2ac57b64b5e8945c6eee7151d26bf47b8a8474d44e06e4c85eef82ebd86dc62c78b9bf6a8ecdcf38c546033bbcd8e1f72745b5ce462c95f00b39bbe21b01aa5376abad3d9cda550a3cee1f97d4e82f34540e0994e3263907e5aed46677058d5549fe448d62c36774fc66c8b849ff19c9cc71efc22fbbcd92e7b25da75355939a3d365f02ebbee2a7115e335c496a86dc6089e3a519fcc72fa3d3f1d6bbee06062ffc5dff9799c7ce75b8b22bdac5f2e3392ab9d3f648ebb97e731fd7e2b698b066fcd7268af3ca26ec9fdc6a74dd143f05bfe0f3fd1e47dfee839b6b2a29fe33105cd1594323bd7de6a71ddc38b38d4efe456ebfeb2035b629a0e0bd535d0c6ac739478aa7e3ba48f62f5e09daafd3f07b4d374d9442cbe97b8c87fbbcd4e310be6b444d7e59875d77c87eb21b385479f)
(br 175
(pk 9 25 0x273fce55b4f7648e3105e65a8c38aaa57b53936beeceeb177da52765659af3166b9d4905c3efb4de26e36b9dc0f83f693173beaecd3af07c2f6bb4b7bff4426cbb2513534bf2776d5f3489b2ff4690f88e8f0a13ebc87c8af776efac57b465134f5ac5236e9b4e72714263e6ecd346e73ea9d7b6b93ac467694eb8a3a5907d7c4db41e87db7349b9f5941b960aa27d2fe7bed0ea377aed09c5edc77cab60b76e33aef545ae8c4a36d4569158bbed2f134a1b369f70b392ecda8e514554c2647a3288504cdd398344d73123a8ced35db4a30ab2ee20f1155e6e2dd65a388ebe2fbb8e2dafe1dc9c517ba5f4417d712796965a75a21313d38d76dd2b507dbd267684db684769f49d42ccd4aa1f438451744ed28f7da559771b7e5767091daf9b83f39668fb4728d745a8aa4977c82db5ddd0e64a4b89ef9046fb90efb9af4636091b2328f135d2fc55b6369e8fbc1678f0c11ee5145df8c871edd90c5576818a9c7e2c7239719c2fba7efd653b5f21fac86e1c15a52cd479f)
(br 180
(br 115
(pk 7 20 0x1f737b16117fd2f2a606af8e8fe5f1f0ea2fd147877343b653f22950e57c161b2a61d5baa141d64673599674c5a8b1d372cefc7224ad309f551c4c55fac96a099bc9cfe39d21e9d5f89e0b34d10ea51aa90f924bae583c56ec5f8257f6b89daabd89e31317a58e35efb3542b7695d69bf1)
(pk 9 32 0xda288fd2ed31c391d06bb466c598b6ae76b9d6fa4c13e935fd1dafdcd09e7cd26233afcbf4399297316456acf89e2abf825dd3e7585ceefd33fce15338a7d7b7dc54ee5f379760b89e67beec93b8295b937591cc71884abf6e8ce4e37eab490e886a3a2f868fb9f2631edcb776a2e58bb6a3e91643a20b397dde6f96384a80817376ebad977ea15ed9aa7238160a8d145d8ee6931adf7d2d511ce4169bbed31c2236cd6431d09efc358396cd5bb9cef643526bda1b8aa7e3ad54dd47dfe21beef5e31672b2d5fae72ddbd1e0d6a9660235cb1bd0c6720c5153b50e2f7d6b719c08dda741d2687ef93d898550ebb6b5f07d6ad6ffb5486e714d972f9fed337be41eb235474df3e4f68a19bf1c7162cce4599cf11f4aa3d1ac973a7b65df899df4044e4373e7cc97684ee3ba52b1c2fc7ebc33e4ed5a42225ee71613e545f950b2348674c94734f8239229f59f13f75c0b64892d70be1ce737b3754155fd78751e8e5))
(pk 9 32 0x1a57382d913923a6cbf610476e1cf22cd24ea35e81b86d15f5d6311358b350e0562b79627d3a275e8cd1e0d0dbb46b760af582a615e16b01725ced205b2aa053d66817360a8587264456ffb90e970ecf60dcdd1eed02cfce127b4dd7c3a0b02ca8f9f70532bcd9674e1bf07c769d08a1c0a1a3a8cd035fb56d059ab77ee72ce6977d66d06a0b75a42a46d5719465db1dfd968ab177f887695d78bb15415f87b453efa45f13c90993ee201aff4add0b3be7217b2af6c718eefbe99a1be320afdafd046cd43a2336c936cd18adc4cfed29e6c706b6955ce597d1959ad74c416b7e1adfd153b8c8676819fb60b6a777c62a2d3136b767f99b7a7dc8ebf3318e1f7ddc8ffbba7b7252ab4a6e7f91d65d6fb4fa3d19af52f4387c2cfb816eed2978cd7a535b68f387167dcfbd16bc1b9f)))))
(br 156
(pk 9 33 0xace73b43b0d9135b354f8abed6e3e9d71aedc61f9c0b6156ce754c92935eb7eeb21ca9db8ef15355d95ef7188fe6b43a9f71aecc2311567c561a4e5f97c32bd98eb76195ed303753e24c38a2a64c63d271b9d7ebb2186c26fade3981d15195d64411ac9ce66303cabbe7ba9271cdd966aa206e21da732a9ac0cd48e1f73b8868ed5788de78a59568709ef9d05fc23dfe2eeb2d76e21fefef082c4eef9da612fae7b743f3789476d3e0faf6739de31fd76ddb37eda2fd0e3b4784f3e76ab0abc6dca515d3e5fb8e9ed08be46f0d2bc23dfa2b0caf135dbdc6257593317b8a7f9b15ac323af59fa276a28afd546b2d22a5f7e8ccae5db79c434af18a6f5e0284a6c75fc5fdd9b399e5771151889d04e7d6632b5bca3cd19c83df19977fae75897e3ad25fb7c50ebdc2659d2c715b06dc0d77c8b6ba9f7ea6d15ce26da5e97a2ade80b9dff23559630e111bc2e5699c4e33115fc66270d2289b19f6e61fcedf915b5db83)
(br 171
(br 155
(pk 7 17 0x18c4ccdcadd568ff628a13c04177696e6715b69a47c73ad6bdced2b54724dda8ab722c519307df35afe45cd05776be4c2cd699fdadc6a36d79f5836b4dec536ab35da3689bcc1aca4ebd1987cfac7098e67e75ab7a9339f0677f3e8d9353f4115ad5b8c70b2b6b62bd781d7fad45414072cc9ac97382ed50d6524af5bf)
(br 157
(pk 7 18 0xef84f3eeb354f8f44e39fdfd5de6a235a939f7eb39f55ea83946b5ed044f921d85857a372a69faf08ef5e1585432ad1086d7a20b79a8c4ee6f9073f67f8eced0aa33fbcd64c741d3f03)
(pk 9 35 0x50b86cd39af4577097de602e9b7739d9662f9cd913595cafbbecee1e14515033989df6fbe9c91da248a3e2fdf8e7df15efe3ad7d597ffa0ec2bcd635baf353193474c7131cd8656fd56a08758d4f84ad7897bf6a8ad0cfd3eb55f76486c72752f58a0b480dae01b36b42412fd0efc23f4e4a95d4fcbdfdddf35bfc30ed118065f808870700787f601cd82f63873fa0b2b25d0499ccc7942f6121edae83a02366b1c3ca82a7da5bae748df67f5d8af244cc73187d2f3b9a938035f014beddc341c16554106a35cbacb34d9dd152305daa9a3f449ddc20369a4d77b8a5c94a9bee556bcc6c921afd77c7451e135fd1ef5595165228c979855141697fdf773be4278d7c0327116fc7c0b494f372068ebb83ee675ab87492ab146b21dca14c9d7719dce317be4ddbf22fdce65606ac8eafd54d7a909b188bebfa1f3f5ae36755e700e0992d532dfc7b482f1ea06aa9b7ebe425f70fafcac9dda26b51157eed7094635ca572bc5193b22efb98a6f909c35453612561f00ceafce1bb6d)))
(br 155
(pk 0 0 0x0)
(br 157
(pk 8 36 0x11647337294a33ac422a7caad592527ee82cb739cd2321b8dc839cad422127646bb33997caae365845aae721be876163f4e626111d8cc1a5797da86bb99326a1b9ad7e3377b5ba83955c6e75b629b92182fb62b65845aae3218a6e705cfc6a26f721f4c438508a5ed74860d26b4d6d8a69f8cc72167fcd44fa7e3324a1156c6097087215ff7dce14fc0a7ab6c535b82ccba6fb03159ad6fafa221cb16b4dd9aaeac5a467d1d9fb7e1e81b8dce66afce64e1f5acfc536990dafa20b385fe0be6ad3e116e79483ba62efda82cc72fd1c1e7090dafa22b9f8e7a68feb4d87eb257)
(br 177
(br 187
(pk 7 28 0x17605cafb9dde64efb319c23a6a6baecce368f9373bb2c243e8feb2ed0d4ec93dcf505b22978f4ac5403bb0f98ce16590d4f048f1dfd1b6b4771e98c573bc63b829309df5cc1e318e83406573e83cd5c8ecd5a557dc7bf70c03191b6dc7333)
(br 151
(pk 8 29 0x543bd2fb9db1e12d56b8cfead2c5a0bf5ced734bb5ab15626957f8675b91cce4aeecd7f3dbed22c66d70c82c5ed7a9cfa5239cff765efd050164b49cb16d5a394ee5fbad4e828a12a9080f7e59850966b89173a28f46795aa76b8caec5c3805d3966cd521bf8557ee9f300c2e34a34b9406155a45a029b6ab8e8b3c43329ae73fadfb568a9ced5dbf4e5df0a8c82e2b7f10f2536f3273487dd5f48a995ce3d0e65a277798d2d60a4cab348934fe87c320b9887d7fcd2a1b223b3b5aaa9ca3ea2328d691602ef9fd8bb7289591187d42d53fbbe0bbb6570d)
(br 185
(pk 4 7 0x7a5ee6a39ddb54d60d05)
(br 183
(pk 5 20 0x123bcd60b4bd36314390c3f44f7151da7e7f384eef3478d4e173)
(br 115
(pk 9 31 0x9c3e18dc82dfa6b09138a95e983e4d234d8f4c5d2516740be376de17fd236530bec3e3b728a2a4bfee47a209bc6877e9d7738e7e524143479875cf16d4c5a29dfd4776bbf875eabb73a7e1f269acc5f189dd612adc1bf21c9d0fbb4730f3ac4e398e8db7a84e7a77c58e61dc5d24eb80882e7df1dae3b11c6ee2a3d38ced3e28b999ca376057ddfc7f32d164bdc55f321fecd60f4a4c39dcc6614bd77bee3bc9afbc5b54fcb70d036a8363179a6e26fb8ecc5f6cff658aa5e27515d80dc239718e83a178b8f10473ab053533fd483aeede2cf5a905935fa75825e73a35d15a6a245faac44f3d7eefdca7da8869ae824e1362e49172c3fc505dd6ca34f169beb98b4d76d97e6450178bf58f29239cefcf180dc90a7e6f91382dfa76b2b2dc649325cecae4cbbbbf)
(pk 8 33 0x14c2b8c9bada5151a4b9cc6dbecaa9d5aa2b39e2c3b7671bdc6b7d2189e5a60b047a2a35d2f7149d452a90d05f69fa6bee0489e543b8c342a3d58b0c1a12094d2a8ef6a26878470670d231abe8a61b3a7f65b8d768221c2a46d50941af562cc3127f65a698b61b2d04fa77c2dfaadbac1bae1679454fef57ddae875da0bf559eae65520c5bf04cfae73a877ea090c1ad37dc1eee4bc16d2a7c45c390ee67d1cc8e247783454ee4e6186c3d9a9fcee8b92218fa35dce090429347d3dc5a7e7ab8ce84eaa8a71db8f7bb32e48fb360d61818758b70d1))))))
(pk 9 41 0x3843ae0eb9fe363387ecb695ecfe8abb7db9beeb758954561f3fcc2fb938ef21dc8e7a65fc1c0a63bd09196fd236b3be2c2ec2b165d9348cbf7ba5cd9d3a9ddae75fa387241bd5a2575921ced851cf8a5e1f4fdff097e8a945a74df6863018dfd9ad2306d44ef3fc7f6931a8d6ecb15137e98bf33a3164ce2bf3589853098f643f80ae776750592d2516369a3859bb097ebcdfde17dae292796962c4dc20502bfc34bf8a3cc2bb8ff571e15195c16b8ce416327923816ed62a964afd232b834ff3b9d8e4a3a770fe2d94cd7fac8341f1256fb3177e33b25fae463eab682b1e1632709c0d2fc58a98b7f98bd3209e91d071c9d358d7032bdf6637700c3472259345ea57597d06d413f98f8b456591efcff7ea9d465791a5553bcceb257a0359692ba68fb196fdf576dd5ff238acaaf4363b64bf409c595523695ea680ce1a3860771744af3615b182b0d3663be5fa47151c224d6cd1de77592b9a5ee4d3933)))))))
(br 125
(br 159
(br 157
(pk 7 27 0x759a97c866b14cad073f9d6161a9319b2243189cd6d88626ac1613979468cbee41eafa6e9bd32b9cc4c9908d11998ea4bfe9b64416a14dda65766429aed7e2ce3438ea39fb8337e518bd0aedebdc26be9e1b0fd64b3)
(br 152
(pk 9 27 0x37c43f3fb9aed44be41690fd44a2ae2b75362f86efc709586dae325dd92fd158e2b8677a9ba9e56dd4d937a3af1c4adbae379befaf36b49cf322fdb456c77595e83bb67fac95cd5ccb5e77813a20ef5696b2bd1b57c1393cc8be6704ccee954192fa2e93f88d7377b5f70caf44c965ff3146f564dae11cd7a431df910997e9e1d6e180eb2339b2297ba4e10513b32b2bdd3896c7771f6c12657ed625b4a2cbd946d06cdb6755db8af64de84ae262bac70cdac39c1a218edb36203cdde84b509c5cddedcb873923d6264dc07189f2b2c71d716f413f59b43263b892fbda238d15e998eed276e2ac8fe3431cdb424dbf8d7a55b25c6deb228fc834462778d296e213eb511de6befb526ee669d94dc15eb4a6390c4187bb1d76499c69e41d213ff8d65e28024dbbb59446435bb33479c669829be64a2be39eb8666ed5d394ff30adae53cd7b7eb317b7332eeb6d53cd3e65953f8b5e39a3d66f5232f45f73717f2f686455532d48a382cad56e85ea958a0e67a9e7f26199c95aeb9e6bd6391a417dc4c9d52b17990daf19d238dce2eda6c3f36a0dd86d839915c97ff03)
(br 117
(pk 6 27 0xe399695e6330cc32d6ccb35ae1fa9de60f19b488f24582e495a5129fd9455372cc79466bd79a9a4e2dad7a8dccc9a134864d6c9719fd1e4d44eb65c96bebf)
(br 186
(pk 5 16 0x31c941a320707bbea76b957ac320b87b19af5a40f39d1)
(br 99
(pk 7 28 0x8a4b1f98436a9717ca2bcc9963a3c759711fa526d3280e4b715386514663dab641d3de546e1b496c2be092bf8ebb68dd4436737f7a26466a75176d7bd539d7a8631c6764d7731341758c599)
(pk 9 36 0x153f9aa1cd691bbed2a0ef90f62fa6dca84d58aedb6864194519ab6c728de9cee639310c60993460317ceb2f64ea33ff4239cbb221edb431bd5fbe418d18a32688c88b458f760be556bb4ddb9ed077ca293fe76d5f83cc75e8646c558dc1cddb68c50432a331c27eb1cd1ca5197d7e739fd8ea146e1b4308f6d50af4c77f2076680c96ecc3f19a3705d46d521bac3283e62be6479f58c73973bf86481c6cc3f19b324346e836487a706cd15990f6667ad1bab6809c731eecc92a1b50acb9dae4c6d1b60b8c575e38e3d1b87e335386583dd18e5eb5e0bb541eeda6e052cba84325e82e01bb846cc96723253e4c773239895148b0aa25391d548903b32446da35eaf2f62bd8e664d9a9cbdcdc3bdc2d78c82561367154a9ccbd81b9854e6658ee326095af258cd3730814334fc126e55669c864ae31c984ea445415af2702be5f68333777b4e64b1c71393309660a6c94e15e68751e8c8e42874c43867bd74c71caa8afd6614122d1a8600ae1d79a8e886628aa1571322eb650954da737f1164580e737e50d1dd88a83769bb5e3136bb36ea8e8f1))))))
(br 156
(br 157
(pk 6 29 0x876bbaa7c6636c5313c4d7b04c69d49a275d88e634318f284e8e887eeb1ab98d57c5f98eada85a6ad75a8e1cbe730fd76fe135aabd36a797f868f)
(br 167
(pk 9 32 0xa470b6341d3a892d513f49d65c6623c10d89c5f1de517c3cd2e643c8cefcd80cdbd12dce9070c0b396317fe4661f32cda188ead417cf132a8b3482e6e75630ce466619dbd4e66b94d6562707877e8a3f3b75c5fd420e70aecead88f6e6a1ec6646e92a8ce6527a2a7c7782df29b5680528d3aff84a248489c239de704bc54233e30ec8daac3638252cf91cf8caa448914ab6270798dc5d9a84334f2092cc71d2add904c38d5da9f0bc971fec4c3dd2589b52d71d48dc4aae78a0168bc2fb0daa5c82d367f873eb9dd20955a85ea037e243924d34f9a69ead0fbd2cbb9351da89afcea15baf6d51ffd454e9e9bf940b762b53d2c4d1db7496e78a25c16d09dce43418dc09ca5131d0c73059d46e719de43c55d92f066539cff0fab4bbe2f0c3a37719960a291c125744a25110fd72ab4f58221f1a375d88fc4254538d3ceca2c356de86daf576c621b8dcc97af)
(pk 8 32 0x129a1d87d23d155689857066aa912d4f27145b60b54e37f04c6e0ffc8c432bd5f2b650180f3ff34aca50d97cda7328c738345a626a8a584ba317944646da7955f376275a314a78d5cbc2d741438db3fb7451bb3aad13d144da5f28ddcfc4ca7dab53ed29b6e96f4f7399873a787151cd4536ddb55364b0db758c4bca1227b9cffaf10c6d713a6a829b1b656e73b04ceb594f35f2c79ced79f6966b3547a09d79a264335f4fc3)))
(br 165
(br 115
(br 152
(pk 8 26 0x17df6238fab5445f4b88f05910782c70ffcc311ca5d2e22fb8454eb54507ee418a2fd8df844063a7741095db5fea0df418d58b929dd523beb8d7ecf5a21d2487ce92754a36372a8bd895a44248f69ed769be76775ab543c61401a797bd3e635deb057b5191947147ad1b4d81ddb2b7421b718ef5a007e2e600cd429c23ad3275f35956a6c6db18e6ad61e652f332ae3cc71e0ebc974bcc6b279b9aec27415d9b65daf94fccab)
(pk 9 29 0x1039657d4436cbeac75ab24946aa31d6df23e68f490451bd53f8376d2af1a4295a371b6837e0559287be5936d5b6ab4f1451a68f77fd5aacc9c871fd6fdaf1b6f912728e101a5e1f7dcadaf514eabf25df24fe0a2b8b493ca3919957eb26ce4d2fb8caf124e501664174548caa34c4f974b8a8f0c27bbeca7185dd09ef93d54734be64f7c0b65ae91b8a2b4b744fa373a718562a708db31f0d234ddfa0a7501bbfe6017bbc305d729584af302fa4c3dd6a9eb7b713ee3c9948e30d1b24bbe2d22cfac791f7e3b737d2305d7cf3eb73348afcc6bb4dd1159a8ac9f323ee2a149b2fa6a7508ab68dd765ff99b63290385e575f4f13f1548d377ef31d77c23ce6aa7a2da7519dd6d71384fe4a0a2b9dcd011cc3d7b711cf322fa8dcf445f3991a038afaa51cd3ecdb07e6cc9d79a774ad8377))
(br 177
(pk 6 21 0x53edf787db6ba8c866373b8c3da797eb3c97e14ee61e9914e9ce91177639f5915eafb8cc3d8359)
(br 155
(pk 5 18 0x134aa4339efdaaa37aa0a025febd9945a245b75a5e67759)
(br 179
(pk 5 12 0x654327415fdda4657b7475e6c359335473277)
(pk 9 31 0x657fefd3f3502f188e55aee75397f5a56e5c2b354fd463a2b86e771a2ddf56cfb772a4608476ab17190d4eadb5cee563a1b2be2c65bf4fc22034bdaee33b999eaadb09998dc0bdb1f7ee600f16c60ee2c98c315c9f9246673bb77cc661d695ba5ce6956c10fbe2c66030faed3f2b2753ab281dce4ca7f994f12e67887418f329a27b5c4e2a82c33bf12ffcc6664d3c2551bac2e1362d361faca376bbbef313ed3151877ef97664d1d66a460f5d82f5a05bd98beb138cd467773b2b1c1ae4dc5dec983ba2df7c598b5704bbf518f24458ca8d367135433934f1937b333074992666ed1c13c599992c5b487965d766947e9b5189429ed4749a12c886c2b2e774fc8e56666edd69b518cf4d7ee70db73b2bb305caf3575b8898ea461e5a63365ceea32ff16c7a256b1602996b424548d8277c330bbe27a4c5b18578beb0780ce660d131dcfba2b7161931e8482654d199e6553f2b31c1ee29184d92d753b2bcdcdce778a38ddf7da40ef3592aca06f25d9903be55b4f2095e2ca7d3a371de2854f5b37622bbbb6ef82b8dce577dce10295eb0542a9e7393c3c95aeedd4cbe78653f33af)))))
(br 151
(pk 0 0 0x0)
(br 177
(br 155
(pk 7 19 0x51630668c8617bd565341317b25e10305ee4a55c2019cc2cfbf328ab2b4a7bbf9690bdcafe0aa2e511e1c647f2991bb2fa88744ac8a1663bf0551c4d04368a3f91c2558c4ad45a4697ac93f0375eb9e68a3175ab6f548c9976d46b27d8198d45b40dd172770c2bf056497e9a3313d2268ad15da37189473e69f9759fde619e3)
(br 115
(pk 8 28 0x3987a7cb98f4d68dda6d4ea7e565fc115470e882e62795d4fc4faefb954542cbfc9739c71e479ada45a51b346e315198d0ee7418a3ff598bad81b7f20b8caa57d751a69947f7ae2d5b592bb84385aec2448bee8dc493b38ff17547a87f8b71a8c9956d92eb239ae75ce70d11e77e719d73bbe561b7fcc657417203a7af5f935b9ce6fc54614d22b855b3cce63cc8d909b7e3786478e4edd9d65fa751cfd75caa270af99446d1bac916bb649369a1eb869e0f96ac58c4e9b3f1a372a9a79d45144dc307a089daa9fbfe1b385dc7a8e1c8e57250291dab4aea93d6ecaa0d8d6ecaf92673c4e2a8231711e932c51ab1655f329f1b8bbf93b9d397d96f86d503)
(pk 9 32 0x194e4ca0ee5719570cc67330d8b3fbfe4da730c9dce652a73cc1209c31b816e51cb70969e087868e730eb1aa4a7c6bcc9286cacf3722773eb96e13e1e48c5c38e9a98b63548ec3ad627aa4465ff8ff4fac534971fca89aaa0ceb8743b879230f16dd4549d4ece398c779cf998b8dc3d1db3dc592e59e4e414ace6b76bc173c50e7b7417fc1e5621ffec6e4870b19f39bb8a77f290f4f38443a2b18e9c2bb13b8f16bb2184aa7c3caf52f525cc6b46f548cfe553590e4e9b151d648f5aaa786ae63d05b5729ae1e060959f0bce57a70954c9a7822f164d636a87d3f387484c4b9c8e6b1ea2a6ccfab698d8d7c5a2a6cd6e74fce13311caddb191a4436b99749c6d419a79ccab6e8e563185a288219b7c588bbd228ddfd100fc5a601c367f7ddff7331b8ce17759)))
(br 115
(pk 9 31 0x61a8bb69fa0ead86f34b3ea06d32cb1be4d6565111dcce8e7ec765702e66eca3e16ba2bcdbad20eb241184a3ab41ea38f5bb77d5255ad6b85e2750a8a1c29971c85528158e128d73947ca1fc81c9a8734b90b860526f8471c39346c39e65590e82270d8edf661e67ccc38b7e77104ad11dcf496efea256b1cbfd361852be2ca36548c4ec5aedc6bf3f87788c3a545ae981ddb0e855109f8bbed758c3ba63bc6b89da40794c6a245b8a377197f761dc93ce8cee798aab8300e1bd3473bebf2fc2848e992ee7f4d3d49ef8afdae95cd3e63b3bb84439d62c9a63207c31dfa2f914d81da66b34b25dd427f9cc7a1292565c3bdbf99d7a535c8e7771c3ccd3c1ac7a829f9cab5951dff153fd937e4d1dab6a2bb07e439acfe7faedaafb31a5e8ecd3a079d6e97f48c9a837f140a7098c3764ae779b)
(br 109
(pk 6 21 0xffd4a34fb3aa2339c28dd059f324fe9d56f765520710f769b712680ce13193197d3ba26c8c8346512b33798f92b39a0f7e40e6ceeb2689e2c51827677)
(br 186
(pk 6 24 0xf36950b0dc6ad35becc9325b39924e9c6746e6482938a464e0cd8e8d3f32bd4109f169b2b849c5c98e7f)
(pk 9 33 0x329a4d35a26a946e7f09656b18af4c67301b0cd9cca9b0519d23648550672732cb4f0198e1edda69c2032d2dd2ec998e3154b5c0671a7348cce4c7136ea03c9ccb2a5cd9d870e09dbb4dba8ce495c7995cf694ae190fdae475082f4f4d98e12a8dba375c3caf5649fc9ce353bcc4f8b027bf295a60be92cdd8ced777d2339b8d469b56bd58b820289a9f125236a9b3f1268eb7552a729fc6d739416494fc3650f213f9f5b3e33e57aef324d384e669713acaa32474f092061674f51b895aefc20921240c7a55732b0969a6d46cf864c718aed071de5df1c59c602d3d76d53ff8b2e65e099fa32fd07299920a0e12567f8c51ce31541e2a331c65ea6b863c7480d857351b3e1931f17df0e8ad1b31f16a32ecef38d3d959f40e648e7ae63b8bf8530b38206fb20e6546dd4d9fe333f9044f766b1cf8c778a93714daa6b718ef6ea6d3f4d384dd1931d923a4c12f92d719ceb9286df63b2ed5a8d9f12f3a99f82122b51938753441a3030ee909c9b95cd11f6e35a6b66a8c0acbdd86dae330d9e2c19f53bed34ea118976c707fd1df655d243f9b5c4ef51998ea7bf5de188dad098dc5dd6bcd95c271825d8cc0d9ff9)))))))))
(br 121
(br 159
(br 115
(pk 9 32 0x38b5c92751b80138e40555ba97522d369d4e3b21bea9d2d548c6a6b21c0d13dfb06138598450068d3d95c6b64275f8df6478ae784e069bbb389c44eb2ff94696ff2c7f266ebae32c4f4f7c99ce2d7e700d7e0aa8f7ea365d99e344238167456fdc80adde72a3bb6afb5f713e13f1b9c1673e44dd3380d2f2bc223a9605e0b2ab5be4e34f2110f95bb88e515cf0d89df75ec060a7f69519544ce3aee9ea9392591bf291b9fbe0a938d4977e5760dbaef95f985ec9f897e965299e279555224b5cd9de69d594a7eea71df235bb97ee1324ce2691b9c0762069bcaaccafcbf0074bcbf3a1d54c7a7389d12fd4a0e55536d65747794a1f770bc0b06fdc51953bb4a584e551d19c224f6bee3e36510f87558a8ea13954757ee3f91a52ceec8a8b84fb5440dda068de03516b22b9ef9ddd9673a942ce34f9eb6c49e305afccf5492e2b5f82c39623bd133d644d52bf768f95fc3dd9ce673cc452f1ce1ae113235a1c2b9070f377f2873d472b764f3efaa4118ce67b5cd9c4c9365a8b5036316a3fb582dff5173e532d45767f1379bee76b320f7fc16078b)
(br 155
(pk 9 32 0x9e1cb7712a56b10fae1046a90cdc2a9046f9438ad6777c48752b5c70c6eb1bf11bb840c22978e5dca9593889d0ee138f19c65d5aeef946dcaf29562cf074f47ddd416dff38c3be44fb5d53a51cee9a4771ec6ebda31dc7a8703dbe955191a8b1855f38a3e171a923bcaf05ac5df4fd915195d2b844062743b74ef925f89da422fb52f3bb9c6777d62c91b0a2fa1663b76556943df14f6d70bd7b10f9c8def9cfa6fc3b1ba8ce4af5880dba772edbdac70f98c4e754add0e33b24d64b4f6f948de63e4fcfe3142fc2373be8b373f1388f63ed196fba52ac5922cc6ddf798c5172854a1e2bd6b9592c74227252966e36958931c4b34ddf9e12fca87cad1c2a16ad96fdf2b77b2ec6c229797606f306628c4bba36e899df5411da6acaf132b9d2dc8d3589f4bbedd132fec4ae785c81a6fd51f5159737b544cae737b2a0f064fad7392fc1b46f4562213b2468372243af65e06818561ae777d92274392ce17717f65939436ed)
(br 165
(pk 9 33 0x11daa5d5ff2bdf7219c36416c4f9479501056fc4eb34508b2bb4da87b4fc1a33a7b9c6aee5ff66103bbe2d6d8bfb39106cd764e8a26361509e2c44e3dd01f699fff20f9392e1d5f5e6ffb2d144f376334fce41e4373c6e1df4cae0d394fd01cc8ff91ec83c660b6453f15037151b8cae8d4044ed7659a527d14161757fd52dd18952bc4c11be4221b46ec594f11497ee1bb6eae34bab4a725de594add54bcdaec92a6295e59c58c42a4dab9c46ed5dcc897f8bb1d20e16a08dba0b588cc6aac9cc5b91ce44b395143ed2a561fb2c88ce720b7760576a7eefcbc3bffc4fa4615e4a15139f7529c349035530ea7fd588b666d3265970fc2ea7a390a8fc1722078bcffee9ff6be64c887c86272b0ea0b5981507110ce7e5240c43979a5c50dd0776d7b7669f844af4bda62bff9ffca1572fba8dba4cb2eccb5a2515d9d)
(br 180
(pk 9 33 0xb351d91ddda0d6593a023b464b23ef33496608d3f43b55960bbf0768d51ba725669fae53c4c6cbbbd7cb9c5d9fdaaa365b9de671dff5ee0314595997e7da7aecbf13b92fe284eed08a8c47efe5099f2b2d716138c3dfdd3fe621becbfe0d69a34e43ed6eda5219c75bdabd2bd2ea87450f716c965a038a63d37a6ebd2a61b05b4c1e7fdda02353353c2a1a5daf61c50041fff0371635737e3e90fcdaee70a7b177662efc62f333d922ad76a51debd9c3d90cb7870677e13d959b9f298b111643e7f6a9fa5d4e3a1c86728ac5cbc3edf9d1addc46d90f8452ea71daef3069ca2b9d8b27c46af31a930cdf48a59213d9cf86499f6237d0469f83dbee9785bfe871660f77e1fdd84bbeb8e5fa1817d7028f83670471b7e27c51a889f772dd66464b5cf8276ba338a1f1671312344ee24cc5bb81dd57168acb8cf8af6112cce23987ca6567df454744ec9e73323a0d5fb16ed38b75ff037328735739ca3d1)
(pk 9 29 0xd6cf1a78cea3a5711d2a60f6862cc2df2f354be9c6ec7d8d64a3cd2f38a7acc994f7661ed6562e7178438fef6e47fdc9c27f82d76a15ea5eb21edf7154717ff2bd8d976a4afc37df2c5c432727f8a3591a72751e1b64bb4efaf55250938fb4486ff89e7685ee7799cd1964fe27dd1c27ddaf16356a83e2dc9c86f91a89c1e12be9df8d3e5321308d7657af6d613b11af28670a69e135ec6cd7bd09c69272cd8b7caf6e36a6f2ecfa4c26360b0ac7b322f64f3f25e74b11f7487505be47cb13b4759773b4b909ef6c87d13af680bbe00764db8fa266cd236bae34290d90c661fdd01e2b6f1446a2ded8b8dc7d1ae2c27bb4dcc5de8984ef625e28b37b8dccabb1d4aadd2299977a4c5a1963924078f8ab82be5397c9fda8d5c25275c6b9f93f0b328ea8386f3e3843d5731)))))
(br 156
(br 155
(pk 8 21 0x55ed7eca51ddd10aa58379712d5d624909777ff0ab463709c5f90385a2577cbc2b2198cbe81524a5d69f6bf1161bfb51b94ab1d22fe8eea5db289c9edd38fbe510cc29257592dc462d2cb8aa8d1b9c89fce13afdb471cd19835944f1f6fe2887bb276ee35ea1c369b2b7c857c2510a77d0c1eb20d89be41ecd7856fd6b10aa549cd2efb6876fcb17ce5086741290d5f39a49eed)
(pk 9 34 0xfe3a552245ae7d56a7b5e1739851b896142b1a754f8cc2bacfe0d73e56b81b9f1db4930cc4632745710f955a4563afa8ddc606dd80cd45d959f4e891461ff9a74adda57a58cad4b30bc3e3d1d8a874faed46ee72ab8da455e22add856280c0a09c2bb4118487d4f4b6f1a82c54aeaef0bc9ad6173d5a1488da50779dbe9d9f102b5088ddb588f436ff934d4281788f2a7f285e0555197893c0ba5142bca977e1c9ae29bbe43b95e891e8c4229789b8a8d4f268a83449319ae535a370f80d76cff868802b2e1b4b9134d83c8ead8f516e70901e562e43eed518a8237dabd95eb2cb07b9d2cd406c2bb60b1eac42455160074dc11a6c3e73879feb28f353b2ecd406ca12e756daa53074ad0d4791d460f3559459fefe01d3ca33921cec4f0198c97c40ffa2cb3a0f238db880cd45492092b6b0e72a462998c164b05d3aaf60f25cd6e3d739dc6d734a8ac69f1fd8647ca30c3e6b69138d9948ee42553ecbef888c34a7cad941b363938ee323ac41416e77f80b6244f8f477934d69b239da6a1f65b4f8471c1b4f04a5dfb69df1dba4274f13b9d95ae4757))
(br 165
(br 115
(br 167
(pk 7 28 0x9dd64d77c2834bbe2a90944dc595b5d5acb02e529f5aeb239ca9f6b955641a1fc5b8b2cac1b73ab5d53a59134eea669386dcba84f621d7df06a699c33953bf23f3348a85d653eec254f679d6a9f4fc1acbe318b75b29b6b148dc6cb53cefa6835da3ad7bef9c719d64c5f198b768379ca787e0d26a9f4db2b25c4aabdb495d127e0db66a68f5df3b43e470463bc1562e74ffee4f)
(pk 9 23 0x268c9a78565cee64e577dce0fb24aaad7cbb54256ee94f3ac1b4576cbbbf46377ed463b74d63a407eee8930c24e1e49a26776a34dd9a95b273b6c9c6bb13bd80f7a7ed944c80b8e918cec3f3116cf30f77319320d1c42d92b95817ee3bcbce27de8a6901c0c570fd76d320e74c6b217b5077e7a24f161d154f6cb692b0f8eba48cd3b44a3461f0ec056240435da0bf28fb5a78d9a71e1b5d96b1024ef38a4d165b4959aec21f2005dc0bca050fc59a594172b13270274b2d46c37dac5ff3179a2a776a3bf9f3b54587ddf9e56ccecee3519002cbb7596d262e148a87ead13dec0fbb4ee2a6b646513d1e2e40d09b493ad1078a272efcf8b19ff606e49cfc4769fecb73e507fccc5b183b86599855a7e07c7a743a9b760f87437862617bfe0f08ac5f701d91da4e758eda2cacb0f8254d28e483c4d28ee939c7cceba15889d3c0a7982f77156034f77c4c5285dae641d5913af6f92aa8c125dba427e376339dddf73ac595e783))
(br 111
(br 152
(pk 8 21 0x4d770d8d27d3b637eefb0e9331b5d768dc3a3e56653b89b51589a37c4ffb35db31b2f38e1b6c83b343cb92b88cc2e7059795d3fc241ae2330b9ce813bb4d09a483e13f67dd59f6066ba3515a4ac37b439e7d03740703d4945899863eee09eda3707b8d7ddf661f186cd37b4d6b84ced6bb4d884e287e71a34359a6943049f616b412ac12fbf3a646689656ae471355d851b67d6b95b9c0a7dfdd497252b6b9a89bf011b3415a4fae7fb8f43d38df708d49770f91ae56d8e7ec7df0d587456ee55d71f606c799)
(pk 9 35 0x2b9a9f8e24f665d6075df32d32648eada7f990192e1270bee40e71279b64ffac54175ed479a8a665c7a4332ee1fe2d2197663382edd7269e1e43accb8e5c433127e052b8319926fdb069fa355e4fc0326b7998de1bef8142b9a57b91c583fb53e4c5982ea33e8451bee99a26317dc2227d83393bab04fa30c8c41765ce583130dab5ba8689a090a2a1e4faebcae702825cd6180c55990c43403668aeb817fb0374a30c4c6d9ade334ae36ed4f84feb0e8a5cd0fa9f6913f8c8d431d605405a4c5c8368c43049d0bda41a0a27ce28c34555624b32c186ce10bc4c9cfb33054e15193914ac6e9e2b151cd18eb324d60ce1198e45eebcaed0c19543618243efbb9c524aacc778f4cbdf32b53ec864e65107d2e1a68491ec2485c71b5d0fac8d8a56e932f10348e81c4075eca835db3afee06a073ad1df63309f21cfc7ff7526b5a781f8edebcac2140db33cd985d57b094860f1de729a26857254db9c9e29ee35d8342af676a289f4f8de27abbf))
(br 99
(pk 8 27 0x4fc9a5603c3c3438d64d3d96769f3c6d73ccac9e62f9ca7b25f46fbb0db9fdf8c5a68ab9cfa62dda179c50398bbbd28ad324a8569e12768543ec5beb5d7627a7e577e4905725158b5d958eb9cae63a497e235777ead456ea3afb64a8c2b52fc9afb5242bdd85029d73a8de7df01abedf8a9dac91aa6436978565b4de74f73ac49ccc82a14b327931959f3e69f8452f01d3cbf79b7998ad71bf5db9316f338e4ee84e13b5665df218452f018ec6e019abcc33c3312fc2b642518b75ce8a64b8b7552d773bbe4f58a8cfa272cc6ef3c198309b9913ddab58b79ac514edcb803cc986753f29ed4c5b7b5dce2abda372629e3b47b59124c269c696799453905d7b1daa30fbceb4ad8b77)
(pk 8 30 0xf946e3a560376a0f79445f3b2596ad07fad01589778605e3237664d77415b33d881d9b4f19a15c91bb1aad90ce643ec8b8d4fa8c25508cce596316ba02b175b25dcc19af98061f61e2c0faef4f09fcd94c3bbcca8df6b31f49fdda7b1b6567cd6a37bf0c5bb934974eaa946b5d9275d6b9f3253ec4c975f998b72809832369ec5b2e3732df9bb47d997e05bb3bdec02e64d562e33b8149b4f6b8a924651d7f21b095016bac69e4d1f55732c340e53fcc7de7157248defcc5d684f46bdb7996667293d140a854fdae560d6ebcceee7c1b8dd9a9ec5b0cd51b93))))
(br 185
(pk 8 31 0xabc58b0586c2f21be4e4ed5ec264e36677665461fd3c86eb649da335e8678673a41bc1b7826da60d4fe2330cf3237a9e637fc762abd19d863bd1e70b32148f7613e73331b97bcb06df4ce7c503cf17c4163b648cebb396d7390ced5eb0dbce399ca1b58b3b5959a776f46e26306377b61a2a9f5b29e76b9cff21b2dc6c35d9f7be00ab36d2189ceb0b3b5ce1fe01ddb68282f0dbd8334aedce0b053fd96c3bd9f4778a7b16d565b22fb3b5b5d6e74d844faee60ccc8ebd46e8ba63325db5238346ac6dabd138edc19fe3347ab67c320f)
(br 171
(br 155
(pk 8 24 0x693c2ed874fba6fd0dc24e5c56a99aa4f2b7be21eb97e43e32bcd2067166b906cac4fbfe335489c3e4c71368d9ce50177e5f8d9348b50869ddba1ac67d66d453afbe7d5de7455f60a0d2ab356ed5236283bc64cd7cb448d36b29c64d016964fb39c6d2bdde945a47d550bc9c3a0d3689e6bf5df81ab7453699c8a1d08d7790f9c7770bb440f46f3145940dff28c55fa375e82b9de6579f)
(br 109
(pk 6 20 0xa7856ec9b44bfc5b7463cf9aeed54a5e375c8b48dcea784aa156b4af92aaa5f54615dddbbcc6758a3765)
(br 115
(pk 9 30 0xe21df322aa333c2499f25d64b867271dc9bc6325ddd7071a6eff20bc9859f1ca1dcedec665dd8e9e2af38b30928428ec0a3f76510f9aee70779ddce7ca06f6d4f853b786666ecc78b31602eb9d1ebee2a4d7683b2a627d917dd3f8387c1a7dc9ac20f09f4c84f8ef543af346b9c48766c3fbf4781e83bec25f913aed0f81476fccb1e3f9dc4fbed58d474afcc563b4eb89abeebb3b0e8689a6a2bceb8ccf5b6fb0f8ec618f3b4644c215df1626affb665c0a3f63721a8ce273b5927f64545ba1d3b3cfe42b84063eed6078576df6aa5a78b72ffb3564a7cfce3f61f1cab099732f3358cc59fe3c76f08bbe2f0952fca3c4b1c5e50e992ca9a63ef85df14da6b29386bfb592b151d3fd970f89d627a64973ca8e95d71d7034542480aa9a69fc002bbdf636ceab6ed348977199e9d4eda2d554ac51ebd94f93ab64cf09f6ff6695e08d3f6989ad67ffe453e7ea9b16359f6fe27ced1d8a85566978db786c8187466d1518a6f90569b883d62eb13a798ce4553b38f161f770b)
(pk 8 30 0x37c5ce39ce8752eff87de17dc2379f16dd33c494bc161d02876ff2a19ce4d667857795d1ee7d3f2fc279f6a2b1d768ad464e03498bd729f84fb5ca7842c39bbcb3353a394cb889a20b3000b2b5c4e8ab2a1da1a3a9b518db78413c24c6a9bec27b14bdcafd1a91b4d1718502b8e9e3adca195467f2e4ab55213bb66bcd343a574d5f706bec4e4d53ddc731e708fe266326ac861bb9674f67df6768ecc6ff98b2ceec59b538936b84dce77dd475eb675a2ab269f38e5579902ceecfb645df1c347b9daecfb16b73b55afd07392684bbe8dc17f203))))
(pk 9 30 0x2521ce24ea133c77adc2f6eaef845af4f2949d7cf328a4eb8b67d94bf33e708ef390aaea279562fb48caa4e33e1c068ad2392a8edd8672abb35682eeb45518ec620362c75a5c50edd75d1b8bb871389abab0cc792e3a228955df79b7519c4c9ce1018eb16d9c17f4595c5f77fc8ed30fab62d7a3371a5c264e6338406b30731647134d0fb02bfe9b95465548d76e369725fbeb4d15c44d3ab2708914f1ecf9b94aaf367c6748f32652703bcfe0678e1e64cf31af6c5b3ead73c677601df4f08946e40628af74207a7f6c6283b7577dc7f23e870b24aa8ad2bbbf0965dc603a254ee0ffbb3be7fd3d3624e64cca3876bb0fa6c342753d9abd917ba8363a7fa8b36fcc62af34bc41cfb35a39583447ca385fe61bf0e9c2a7e690fae76ec9c48ec679923e206c2eabbce1bf265459aecda6348fcbcf89af928726d3cf952e65466bee866a5dacec28473587c1f3a390d1d97fa6d72b318559c58470efd75d8d60dc389f4875ca88a8e54f4dbf7da69b2cb84d3aff1253cc959094ea2779b9263fc4ef35ec74e11576c9a12ee036d))))))
(br 115
(br 177
(br 151
(br 158
(pk 8 27 0x54ae13b28d6f50d83eec35a4a7c78ed51034ad25bc1a31569fdea33ac54f92e2775b17c661e48276bb6c56bb58ca2c5c115c76a205fd91cf46f4cbcc46952b5da7af9bac76e5187f67a7a8add87b8b28cbcfbc13d5c943abede62a7639470a0bc6bfb8dc35fde5b028b346b16b6dd66b7dbea570ec754b67f1ec394f192161b53df693c91c354929ec6cd53e8775a5b1db14578206bfbcca38b397706d92d2f33b70662ca7cdc760a9792f678f40aa23d7252b95028ea62e3773)
(br 156
(pk 8 27 0x8712e0de333c7792c7a6ce9d487fd3990eadaaa2d6cd778947781481bbf5db3991d5ad37e8dc71c3d3c0dbb21cae9f15c11a4c3e776c1e475682efc36c3504967353d462719f29da6506e086b57a47a5f82954ed1ea38168dc5e2970c57ce1eab86f56ca1f53c494f733b1f6ace7c36321e5b04bcb77b229b9834143b28680dbbc155c7aeb0365b25b1f32d3cfe3fc3ede1243b0d363bc671eab3980bb7849d95)
(br 152
(pk 8 37 0x9d476c1efb57793cb4c16ffb8dae56cdc495d7e81e70da5ae61b4cdcff8f9cf33a94ff30af9bfdcebfd38eb5dd2c1214407fb9ea0dc54dcc2c33d23ab5af7e9b7ab35802575aecbbc27cf4df39188d245fcf1585ab414e77e9bbed7d840537c27d577dfa6ea356bed5156c15321de8e57a5e5f8f95cef0e7e97f959e4b62b525ccfbcdc778a37e80e57a5b2395cfe1e7dc2c13cced8ee24fe1b3914df60f2bbefcead5db2a0bf57e1a1450156a6ce5244a34f9555aef23a5eb139905490a57a6e3956fd8ac7e1c96c61ce9b9e9da7df2ab5ae25fa831e25ea7cb6636f02fe720b1a29553707f48cec34bc8ea7834ee407a27653e37)
(br 178
(pk 9 28 0x26e2cc2d7613a6614bfe53d66e72efadbbe19c9c35f691aee1ed328529e5de6d95e69c6c3eb0a21f77b228b6eb2b055de0094706966f15b584bd2c929f86e72b61a6b14ce645b6f76805f7e6e0a6fa914434ecc77d3d36298f99afed31d9770e51439490b5d9cfba8e7319bb4cac3d6b96cc34dd9a91b06f512dc63e876456ebb6ab4a0fb99ac76ae058d7946d9cc53c2d59d63e7db2d816962b25b49daa783e4f364f6eb9bc781acabb6bac44ec94109f49491be1afff3d86773f98557f45918000f9d6bd44ed564b9d37fb3cdce82c9ef827bb73bec7691bccf47674b39cd7cab1416487c4ed3440d2c50e77d966e2597359fc0d0b1ffcc4bcd69896875d82cd6fe78532aecf4a26b055786510fb5c7f9ed5abbd4fa092da5da39c1713a35520b5b9fc3425690bd5bc625c2769caf323724fb1da9617235df25c7cc969576fd2baf353ea48dbdd436d492342fc645b65d53d515871f4fbf)
(pk 9 37 0x7676bec489d05faa4a6e8dc000f879bea571d9fcaaac8910f8b336df69b4dc9758a3753f1e7ed3d04ed71b5bfe4723dcddf43835449b0e245ac4c94fcdc3faab1aca61ffd586fd122b4dd0b2e3d69fef95456358ec5371cdd3c739df999a29b4f061db982c66a1ce70f03cdb30f6cd5bfe34c535611829fad53b55ae4ab6dff52449c47db5dec882cf425c762b59bf5c6c313fa9c84b9ddb05aefa23b67a128e15c38d67a9de521fbe1273e915aaa6e65d5375a2bbc5376c3ba7b8cedfb8cd26f2efb8a63d60e1d77bb60a1247fb1599476b37255752ba2b36ddf19c5611877f643d240d83d97fe7a6d15479c8e4de9a6ec88afee7af6c164dd3ca785ce7bbc6b29868e73b65c4cc50070ed3bdce277c9ad0efb8fdf8144efd536fb5dee3873b43b1f2bafb9f68f7ea3631663b589b389c8effbeee33b5450e63978a4afd669643bcc6745758b382e796c61ab77)))))
(br 167
(br 109
(br 117
(pk 7 21 0x469fc7685c0dd52351fa49a23fc936c656479afa7f41282f6e50b983cd27f05d9121fec97e65b90f43d9854972a9fd6e17a1c9afd1dbae4b6941e0b3991daecd50850dbeea91095a4de6963ca17fcbea15e18ede1b5f2f588df925e37)
(pk 9 33 0x1623753a7ac79cbfe1d4af0d3a8547ffbf31b67aa5cdd5528713da7240ea6b351d06e1bed3406e695d98c30da92c7ade6c8fa9c91191fa4d2174f7fa76c1a96cb328e389ed707958356efeebd50f5d640475824f67ee1d123cc2c31fcea8907ee3fcf661b847f3995823f30eb525874fe9b06a69832bd56599c38e9730bee1f41479c212730ed13b0d5eac1f998ce6446a7caaeb65bf5aa4b4f6a2edc8ca98dc12b2bed3d9ca3c3a9452c6356d7e715474130e6a4d1918d34f3a7519fcc6bae34c6c132e7676ce799241beeb19cf5c3ca656a87b47f4de28b99868efe7e85882fd61b0beeca19fcc1aaf160f4aa3da54d8754fcd47f564c8ebb64b65cb6398edf6cd19cc69b1deff8aa1e84d3a5392387c291a46e5f9028750b9ff090fe2c0b9ebf33d9eb83028588d3a1d4e39b318b64a12ff837dcd58c23f850f03795f657f71eafe0e94f4a0947cfbc95086901650bd92c360725caa6182a6c1a47837a158a469614fa7bd7294ab1b4446fa9c77dc8344adcbd62a9fb45923a918353de585b86894138b3d4e8a4414aad7e71587a55f725cb6ed))
(br 165
(pk 8 22 0x474ff2bcd8b27efb527e43e66cd98b7dd86acfd2b0d1f7c5a9eedc37e8c3d9a9f059f7947a56d26baef76a5b35ca3d74f035861730c1a6570924bbced32b8447c3cb32986ec3b747bf3ce12b6966ea84e078682c1516da4ad2da9e76fdca8ed82150a8695a7f5a6494fe36185434ff8f6ecbbca69820fcb61deaeaedaefc59db66fd8ae8f7ee0fbed4f7fdcda8e12944b48f415974d87ec2a78e16965c3f4d9a894e45408c7df634c8f687dccc5a9e62dcc1a6230fb84befd5af8b0f80ae7a51e62e7b3d7cd920bc5b3ee9b7fdf652be59732dc253f4e072ef7dc241581d970c48fd5879a4dfad4d)
(pk 9 34 0x1f9d303f6c9a6b07a6c99351fc484feb07df2a7dc9592ca3d279673e92aeaeda7e3bc6d9c275f653ee6fb84054fd2c88c46d52797257d87b95faffbc2b6d05cff38b3f6ef1eafb1eaef1b6c93a16334e4b30bd52ff825a87df74ffe44939a0b175a3b21c751547187a5584753ef309f2a3cc5f382e6980bb61d0b26801fe4f582c92b9be56985bc1fb9d1bb2d160c1d46b0d194ea1da49a14128a4fb0b47b1662c470ae46162fe43a8f76cde1d53265c3f0ee9630489c671669a91b3483a56a99a161d7687d1e3091f1623bfe05e2d4436e60e850a85a09860bcbd9fa8b3669dfd2a3c4e3b51ec2b10ee2e9f32b0caae7391b63b1d15f3043fab0e2dce6b478ebe5d62a0ea1af339561505914e0c05fd9c9a71696ccd536610688e6a7ae2f2997069195473e634b0c4bed34c31d47ab52ce0d68c6d51aa3adb3ac15cc4bfd82a1a1639a8ab3ee3c0b1d69fae96c1874ad5548a8bcd86721b01b8be74b626d3c17f1eb80b308751d05ce11916037d205212a9f0374a733664b7f77e9871b8f4e1cb)))
(br 159
(br 117
(pk 8 21 0x9914b5b49db308ea7335e8807f73f628971f09cef1b83ad68bf2f30eee67eeb8e606f91cf4996fbbe4cea223e515f24cb1dc566fb5d93c67cdd8eed60d2df4da8ef37922ef68f46a62305a039d68e06b23a62874fc80def69401e230fbc6f96f92a8d98357646f1447d21193a81e8dc9d64ad3f068a82c5b3146d39d46cd42d2eda3d9a3a97fe91aed1a592ee6a75a3ac82d5d11e4d96c9239dad2990af6a08dd98f4ed6443d4cd6c48fcceb69b4c6eecc54160d4bcb34fc7ccb75d14b)
(pk 9 26 0x15c57b273438e7f22bb96a0f5839fb59fa6b3a351fdad1e54cb069fe1893acbe5979b81a3e018163568bae925564775539d1de66b8f8aaa24baddcc43bbc6e1540fee01b91550e3a9ce733a018cb5196606ff949d735c7dcd9706a6ce5a8232cd52b13ada80d1ed7509316704031d46be6550a897d7d23a2360c6e26477068a8c6852eaa269a395f967fcd43ed23ae4a2770fbee3bcfd1bb279d2c39d2d71d48c1aad8ceb1799e707e78c4b593084e55f2188fab45096731ea03914985dd1499392bc063bc73132c23b8681eaf35cd99d701c731f38688af2e1852f39d143be5e6a1fb8e75b1972595a5e4ea37dec84b772b4712e3716e3ba3f5a859724a24a491778526d9eb8e6cb1457bc2bbd49ecd4477ed8ef7dd2f4db4ce4579ccef9cddcc24521efdc1f574eb729baef3f65e96658af4776c738a26ca978ef7ddaa531dc35ae2c6b1df163eeeeac3a9c2b2452280b614ba4aa4a3f72b8d6068f2a7dc8ae6e4a7fac9c85585521b2b90ead3206d0873d75b3b64b39e58ff69aca1c9b779b914963e5180fe4f93aed))
(br 155
(pk 8 23 0x1c20eafe4756dae699d6fede632583a82bc7ae127704933c61a565794f8d861a7dceed4b1f64c3aeea28c4c8a75dbc153ba6cffab4b3789418a7d72946fe708bb1b03a2512c81b99ce37b5fc83154a5e77759c25115597ca5b268c4d1b001d595ddf1f1c62f5180dc9f512462fd6bab5f2d270b9d943f6231a6c6706bd5d6553f9bfcc69cfd05443ac6e007a50d28c395d52c97cb2c5)
(br 171
(br 158
(pk 8 19 0x1b2986de14dec8751ea5e3b26e748dd8c2761d11df16185ad2e1dc11aca3db18d840d0f0bdda4fce5e12c91532a28b676d8c6b62d16c3fec7f179646c4fd8f4c1d768ea3b53f97897e9acb8470c130c1ac59d8514f0286d11e8e8145e06c5b0f2166176436f4c30d145b549dd5b6302c0b761ec8bcca8769d8c5d146e769fddc27b214d9ae10ea0bca84dfe15a9732373b9e16b053957)
(pk 9 25 0x1c6eecd2643abec48ed1e075152b612bd360d59510b7dc7af306c298ca2170bbbfb653c302e3cb00497e99f27a598b686e02ecf59583cc6f306c3aa8850ed327435d957037ae151d5f75d935cc5105bbadb7fc6da5e577119321d0a632b47e2c2cc755de3d092b8abeef3478f816c8c6e2b6743f4d835e68dc497dcb31da7e1d986742c3e6189c7877167dc1eac3a02d177e03b1874129a634d86fe47dd849a0f31a37ad2bb930c3b1d41236724cbcc7330c2d3ca2ee9fbee3b5863b5c9cd34153bb55f7a27fdcd8c0585069ca7e1d3b35966acae619e60a9a513a73075a78374c1b390f2b60d1f29e3a5739a7efba083cc68d79c6e2642ba67346e0f8f28834fd8dcc2ff9587cb33d608e71efb93499c5c50495da153da883f8b77d1bb0df6a6cae7faec4ee1))
(br 179
(pk 9 28 0x2370532d2cc6154491bd69a8c4ed5244e1f01832d270c6b1bd6ca4b195b1f303dda8ccb3107a5879b1a03a5fa4d0935bac1a140b4712d5e984c700efd77c1f613bb48e7a91274b12c123e3b438ee2da60524bbbdae4a273b87543b5ad8976da1b9f61f0b2384b1f6338e371ab5874d49a53101ce9a91c2986318f9ad58d4d30a062598d1b8785c4d98b0a1e237ad058e828c749655c780d0afb43a93626b23af38f3ae2bfe07b9f1662c4eacf32b6562dff23a5e7711cee18144ec39f81a4d091f1ac743b9d12d5fc563f8186c0b30c3615a63b0039dc0ad60f65ddb30c6b0573bb5763b0d15a1d328dcebee1d8155ffc768bc5242cd0e77adb078fd1bb1834630329381c0f86e2b07eb6c21d3b00d32eda09df163ec7e0d4d38c99229188c251887e476551b17d609abbdcec5b2a8c4cb2e19490d3fc77db237472b30c4c28cbc5989d7dc2f7fcc22456eb01bec3e6b9f8741a35aedc677139843ab312d419e550249f86ca9a8dd5ed2c96b845fec54ea454b8558a0f7ddc61dcb76992fb95cba95bcd0eb8ec47680c9c561fa7efd2cf9c2b97c109c9a5d896a46e0d15ec25243ddd2e890e9b57)
(br 152
(pk 9 29 0x743e4ca92fba373847a121ea0bc263046575948a400ecb76cd7fd51136a4d2b86a46b1c6e7af595b29f224a2eb7dbd79c514947cca9a3387a43b1bb4a7c75fca7d1c3afd0b8a3eda91c8a4448abddc0b1c28e4e058628e148dcfd0b8f07ea2771f9dc1ecd07f97698175d413ff5b632f5b33a7cabc0b9109d326b674920dd9247be918039d629fd6f507f523ad9932ad9b99179b5cfd0fddd534f8ee0fda737050fbf9efb99ce322953ee23699ceb3b11461d0bd67de8451f5b2d428f80ead65fb605f4915d0afd7fdf7dd4fd8dc277089ba691d64eeaea668f83fa60ffd83ffd7dce16a03cf549711bf48efb6ea0b0fd6dab55a584efb9962643c6ead517dcaf21f8c556ce73ca5ce79f932cce19e2b51aeb8ef915b63b858ece379be4e36a5782835f0a2e34976451b99e186920b871a82ced6dc11f7f0801c1e1fadb5248ec882cae3bca719346a048c13b954e3f37f1350eb6d910589eeced0cf876bb22f34eaf921c2ced3b9d03)
(br 122
(pk 7 24 0x2ac5b51cd738a618d198476698ec75288df3351a4e33bc20da6bee056951b9dc21d7722a9ecb509fc62b2a32a89c0d1e4798414eeffbee3b0a701c27cd4519dce87178a7ffc7cd725d4813a4068bf21d43934418ad7cd519145e51bb8140c3b1d40a179dc4efb9ff9c4b1f39ea7ac8f57)
(pk 9 28 0xe9d157ebec76ffa0d17dccd1d6a69d71a93cb4d91af98779c258ed1773ce3ce30b32a85efb917c744a60bd4659d88060585ed9b9a6eebbb2a2d73849c51ac84ac8ab4a50daa52d761d4ae298f9f709da955063706c237e38d0375b5dfa403853f670bd5271ab9c6b338c9aeb77c8077b3bd4b3a7ce3cd117ce25cae6a4d1da30f93770bff0e1aab4e346e07a4e16b8ce135afa52dfa19e0b9c6251f7dd7f2053bbf5049a1d5cea2ef85ea91387ce12eca353e31785a81bfefe0e967443eac0a669fff53f875785f6d51f945189da8751d0d8a62a3b438d36eaf93a178d68c3e6b9d8963a95ca98fe312dc23bbfc8d143a7a8b326554b38f5d9205d266d146e247e6cb144bcb12ddc13d3e3841ee6b56440bd14b21d368c46c513a3729879b54b268e11b24a0b23be47c59ab9c6fb9c2135982daec88d5f727759939af099b4912ee3be594037575785af98eb4dfbb0a65c6e79b34ec0c2cd2c06a338e8a8dc9a3a81516dc943d8dd143f1f4f)))))))))
(br 156
(br 122
(pk 9 27 0x1d0b86eb06856c60d8491ecebac3a8ed22303e1916ebbfa231cd87f24d6875faf09fcc2c8bec1ebf7fc9ade349d8adbe3c07cc58d1ebf759be6f83b2c689bc92e713a920ffdd187606b7ac8e932fe5b03bcec742aef59645494b61f2a0557028928226a27302443e4d30ff454f5919552d996d2c33a06b2a6c36eb2bb0d52634b6fb2abf49e178540b96c4824694b37cd9c6c48a5d54654f9e284737bad2f8a2aa156945acae269b3fd65c627c1977d9392ba8227d52169791cc275b9bed6225e74ef1e845ff2883d94a9f7831cd465b14616b2aa15590ef1f5660c4dceb24e53efc2f4b02a1da4af0ed1c05876b02fd89c87e71bd5c22979969ec19ccc64b289a7ec4530e32b79da9e548796f5e2b81aca3d7aa5f768d3fcd630dbccb0d479db0631b99f6544c3b17a5b0dea5b271b294557acfb153391be10e436570375eb3861789bd4ab62591de557854f6505bfecb39a5e4e1dc103)
(br 117
(pk 8 21 0x1df1db4afc27e2c31e9acde6bb2a5c4c7da1f8d440c39e9d78d2d6270b0aaa9962638fc5b38d6287f0b352b9ccfbf08e714d64b9d64c8b48c547789caa9a3780d2709e346ae7c47fc335feacb6509dafe332b8d2dbe79c5b384e25ba8aa9a264381dd8249ac35fa6e961f3c9ca5358dc6f35f285e8dcd5d638b8eaa367155bf0c3675fe1b3ccbba9c65b0475e652709da57ab4a3c3e71d5bb07c1275face68dda5864c71bf479161fcb1c555624b32ebd198667fd)
(br 159
(pk 6 20 0x518546ed7b203089acde5f9d2c8da2a0aa69b89d1b845aea6c15df6a985ae8ad2b8c4da83462e7)
(br 105
(pk 5 16 0x4b09dcd2ec814ec064385f44d61db509e726b3ac3bb7382dae8add)
(pk 9 32 0x3788e1454acd6278deaaa90d7e723850d09fc63670339e3ce7f50595c7386ebc715182dbeca37693509a8a7ac159aef3d47cd78f2a82e8d27ba272e30b37a8e6f70424e64139b8d3552b13d6285e55ad46e270ac74c68beaa165e70367fa1c741e6bf4a8391c6b45fcc7aa5691af5e313b742727bf5df38f54af481b9613cd4e4ac9a0d4684f3b5d568f4cf05aa5c6efadb029124e7d7a373d729ae4ed26ceb20fa6915a8a983dd12b2297239dd9f8851c894e77fc6db4df61f068ec452ac3bd79cf77acb797790e566135ac9bf9c9ac0effc3186721ce53fc3ffa8a80ead4dd234d9cd4f890691d2efc2a89dfaa9359fd9119d1a6b46b771bac565186a3e084ea23f435d66f1fd5f103609a9af9b1cc389412a7b1b0d3dfe235808cf5a412b748e7eb9451fb018ce72eb653a1d984961b6a9af2c6306857f476128f303a58a56ce09579a9f6749a7de5c304bc7dcd2c2703318347439818ef4d91dfcf5068defe47091d1de9b3fda9a48f2595bfd0ee46a1f3d52d054ac1d93284ecb8608d36a2fd39a0a84fd65f2daa097d4563b35ebcfd4bbfbb)))))
(br 159
(br 152
(br 161
(pk 2 1 0x4b7303)
(br 158
(pk 8 22 0x1e17328bba0e57a30d945bd429bac9462acdf2ca2d3a532d886bd17733d7675eeaa498f5e63ef453750b4df69ac1b0d2a8b36f3ef4f1e8502e5e097eb82ccc38ee73471044f3564494ef06b4d2f06cd34b475750ef1af082358aa44957a1cd6784d6d33d15f778777343d2443d246f71b2cf5aa6ad97dd5c4726e3fd9511357b2a5e3593b4eeda8d47a6b6983cfba2c57bef64f0a924772cc8d434b2de2a7ff19e37)
(br 134
(pk 8 23 0x9edcecd3d6b0eb1fdd524734b1de37b591c3d7e82ab770f52e3355aa61aad64ed2aa2587c4406b59167765d996992e88c277596649657726b87c166c1392ccb1882a9ee61eb7a6ddc3992d16d7d169cdc069bd371489b3b8d36728d51e7b10a3e2d69b4392e4705b1df2f2bfcc0497fa7c9391b0e15eaec266f6c0b7e1132d65944669a2c1fd06928eac4718a4a590aa2139312ce3570fbc26b776b81f4772718924cb2e4b2ed5ce4ae5ae271f30576b171b5c7c264737ab731c49292ddb4d82a39cb5c72e7947f0d6abf)
(br 174
(pk 9 29 0x309dcae75d91fc62eb0d8ff654788344b4395835db22f2cfb81f4c8368c532ba1e6ce3a51ddac25aed65aacb42bf76c9bd22bc1f0a66d3cb75726f4d23a32844bb29b14d0724ab735afc4befe5946fe2b66cfa79ef13587b0738924fe3129f460fdbafc3d91193253fb6f922d364967b2ff4a13dddf1417987fef989d6992591671cb568e079561fd708f365703cd1925561f51721fe0afc31437202ad6ecb20346b175b4a8e238f6698dcaebdc50c5aa600e5b6cc1ad29a5dca7f6caf35a8a6e6e09f4b0f9bd6414ae4c4583eee4b15ceb4b0dc913ac4e29d63d65bc2ed8963e6f06c2b4ab299036ada652502854e1d32a4ab6571323ecae40b6743c4053927cb8ebd70f92565c2696d2cdc3fc125b5d4f65696586c1422b24ded05b0fb907c16ddc1ee283de238dc72efadd628dceeaf4773)
(pk 8 28 0xa78988e7ad315854dd15460b591843d6f06a5b322fda3787ac99737332574727b260fbfe46ab4b01e3ee115aa67da2bb5b34c2b255726934aa92c7a267215dc2b6b09b78343ff70f5f6a5c6b02b782c0d4b0c66e1125d96c4710b14d0a4ac00e7db496070f868e1cd691337322b0a6bb333db4c6f0f697726477d28ef3765e89af11c9705b575645ba3ed728c506c01c8a4c9bb5ea9944a982c36616d9badc8e4a153c3faf1ebb6e2156456266bcf7ee1e7f76e8fab811d88471d68b9b82ac9e95d02eb937429308f4af525db078441672b26bc2a587bf732c9d4c515544b54c7f054dddf4ead22d2d283f9339eb9ee8bbb9845fde3711efc4b15c7c994dc873bc4fb928454946e06b597e14cf5b6ca3d37accd8136f1bff5dcb2963ba291decaa933d1b92f2f)))))
(br 122
(pk 8 27 0xe16bc170e51b748e9b777dc2b3b8cee6362bcca3c26561a8a3e7701b8a68ec1b35a6b26bc3917ee4ba7b1ff4205e440d576bcd7cd9163d994bcaeb58ac4e6ff91aceeeb4bd0e9eca39a5732f321b37a6c9b8f723481eca8560e2be59a6f3fd65374795377c3672cb2bbf2fceec8855c2616abbe8acd2ff2c2b27452f4dc369645099587d4232dac994de6fac71e88e52c1f2a13b2392bbf15e8c77730a24d3657cd22d993fc2742134b23bbed2136b26efcbf8f0d8522fc9d1668c4c7b3953d09e92d5258a327a2d77c9478c5715d20eb5a38d6d227ca759554628ee667ef0415278f0ef9ae10e1263609dba4b2646e95da8b2a0cdc6b51cb03)
(br 117
(br 111
(pk 5 11 0x27b46eca7764ae7992654ba3b29dcde165193a6ed669dd4d9cd282df87747cb)
(br 167
(pk 6 17 0x12dad0b4d81ca9adcff14c140ba535a388e742b1e562b47acc2acbb341a9f9ac15a55ba6e7f958eeba87)
(pk 9 23 0x98f5e601939dde109d92f39ec6712f73b1524275507c3d9f9de1c5754c77fb85713b992c30dda0e114719df73bb4da8aa2648c9e3715cd5a68f3782dae3a5dfeb5e7745051356151c6ec2b753e63748c2ac6eee1de8dc27d7c665a37338ef6208e550e7a3e3ad9597f6eb83ed308beeb1019c25704a07c7b2ceedd42f76d0a4ff2a96759e71b9bcaa75a5aa66491bb25ddf251fe82999659309accad944be92348de2a30aaccaea1c8df919eec01ab9768eb9ea33b88eace6666465d93b76b64353ad55151bb2c500726353f04701e4b2d401058f96b94d31bb5e8ae20593b73ed1f176c93889595a477cb76e35a69fc1c1311da95c11772aa2db8cc94c6bd6cb835bcb7e22474681c47d7b4c281a2bb576da6d78aeb795e28039a9f86bd0a802576f3706f46efbab6a008af99332d515d9b5eeddb8ae3b8187df77662a2b059d8d3330a437c687d1bbee46b576daf7670702c573d7ca2a8d970da0f3f69cf6324ae353f37b2f1e119fd9a1cf16eaed46f2bc1d371ae9403f94784ab10f8532ddaa38071b9926b14ef83faeecdd6acd2891fda3d1393fd00c9ef4e534b9623ebd320584e973fde13bb2d92877dd1b87c1b916b)))
(pk 9 32 0x13f41c991d36d55095e1d993792c82064fd043e6f709c4ff945535499d0070f92bfcdbb69798a1878a5d84fa333bee0e4a3462388f1a1b3eb277e8b74cd6c52e64574fb2e65a107ba921c4f9251e218aae68e347f2d376d7456a14788974612f26e2e43e6b2a9c2c88349ca3f912d046eed1bb5ed779a2c8c0184d467f1cb99acaed76abde697ff23ae291955a5e6fbf1b9c70e58131489a44cff016a407166aec182c9f81a3ca36f0fb599737073823bc965535be59265966269fb355daa6d1ea984c6a4ec2166d44beb56cf96f2b5095807e2157f766599d628ddf72edc6f97134aab2b253abcd628ddce75af64e309d73d7f763513b8d96672ca643db11f7cb9ec617ddac0aae1393185ab5b06896a3018ce259b605414df83b22596b0951e4750b55ced77108beed7bcdba8bd6efa88c4ab4a77))))
(br 165
(br 152
(br 151
(pk 8 28 0x2ffee733b9f7c375cdc3cbcc9c0da28dc7adf853d603870bbb0806fdc4a8d3c0bfd18625a69ec4f8f4e7ff30cc2314dce6f51f1eaeea2d2ca274118a9e27c7a9ef543d09b896073082e1f0d70028dc4fbf47acdc38a3ff86de0fa9e69398540412fbe1b4c73475de8de8ca346e9ec3e6f9b1f37e7087c6da6d1bb92a931e05798ee36c351baec164ba087dfa779ce774d83c4ee2323fee5dd17eb755627b1995279f0c563eeedd4490f24dff414616f32f1ebf599fa1f2b7fd62a95dbeeca8dc448276d69370fb4b34225786c3c8f5fa7fdbc151bbeeae3b9583c778487ccf5248e8de5e63)
(br 167
(pk 8 27 0x11dd6551270cf9619244abcf42a23b326ea9d084ecb86a2d461574fb76fdd6d8121b0fc3cb2ebdf9d2469d0abaa8cd83c02fab0dad932ec30d0e6ed9a68e6a24fbbb536644341eb254c3ca9282e13ee7de1b7825c9371162586a27683c6dab2cb0ffe52405fbb5599f7ad058ad1cfcfee7aab44997d330836cbbf2f07c31a837928f3fb8f2125f627407b21af77b4e185049aa887905b2f367d84ffdd15ca68567323b5fd30c128e6f13401cb31f9e4941501cc29b1f00a7323ac596cd73a2c13f2d553c1317ee07e9acbb4adb3b4929b19727dc9aeb22163eef51277800f4932eb335d56fd8f)
(br 163
(pk 8 35 0x8c720630ce5ab3dad3a2bda2dbed277dc15653dab5361e542570791caf7700ddddae91dcc03678ecf2efc94046ee778ee5779914aec441fb6c570db03ca3993586fb86c1e2be984462cb56a6cb3239e8e6018b30dfbcdc723d8dc79b8c987aee0f68e1907d307e6c734707d5c248ee3ef30daecaa8dd6dc681729873707dc9d15da61f87c225983d36a483efbb937b18ed699cc729b5268ab)
(br 171
(pk 9 30 0x322e60b77c6dbedf72bddd24501d9726536cd3852f3186cf50f0697b571d5682a682ee0f47834aefb08dd005fcf26477978eeaf09e6fb9c77b16683ce1b4c578d937cc30b1369739d6c345b2ba9b83c1a1ffd8c7a6744dd16771344e5e57bfe38bbc15686dff3d86e733d62e10a04eee57fd71199e8d03dc2f94bc709e82df71f04dff7769932ad0d834742089aa64e1b4bcb27586d30a5ec0056239e0703016492a8610371fbd4e16076ba61bbed59ed77187488ee1e3220f779781f9a137dd3ab0d6d86c994db2fd84e77d303c0cfba5e7fc0d9a9b723ba0e0f4d9d0e8c2ee3e00ce17fdf726a7b4c361f6bae607ca99d1b33edcdf73858e89f6fd8dc6682c1a1fbf5a65761bb9ca6c9959711ab34ccb87ec6699cc1cfb7dfb6fd3b9846307ecbeead3bb0d461718c77b2cb87a3e70981da60dfbf13ed94e8e3f2a90c53a56251c8c24f1b0c0d2677578caa995e1e8f83eac57c683f5a51b8565f769b999afb2b308a7d186dccf50fddb4682ee2574af4eaefa09358e8b5)
(br 77
(pk 0 0 0x0)
(br 175
(br 68
(pk 7 29 0xcbb6cc4fcdc2565aeab48eaea57bbbbeb6dc959a1b26405135db85a6db359058004f5c4605574771129344a2f37e9d0ea8fd82782fb264e312b346e20bcddd456dbfeef81813375609c0fcf7cccf5480c0028de924bb88c14af7257c8af69b92fe8ee3d30021ec113cddaba9c21e86c44fe79c2d37989c2634271c91ff57605b820899d5b5)
(br 211
(pk 8 24 0x3489dce55b0f68521b66a8a2a7b0fc1a05eb2c8eced220b51614917fc63fb80a25c23a3529200ee41a5128dbbd61fc07659ce7d897ebef1b93026151b8fcf69673c80708b8c9107fd60d18e8d3c87b5327587e0fe8eba65c35cd53d0380ccbb96441eff8242c9908b3538422ff9365d9aa7d13bb5d06e0735d5165c1581d43a602c10fdcecbb2c3a26befee4ca7c529ffb1e130fdde9ef93181b446758bbe80e3a110794f0a8dce104b502fdca7e9bad1e4cb366e05cd4ee35cbad)
(pk 9 29 0x23c7c7aff9531d9c24624e5675cdce38dcfb819fa495abbe28c9bbe9b839e3744a2ee56c0dd81d474dc43a56cd4f09f1a2965d94fbf39928e84e3707891c64ed76565d05ce71bbbf55d4ea13c884dc81abd8df09da4aaf9699ebfb761c9dde6d7468e93325645c41a8ddeb64cb7aaecce73801c4ec4093b9384e6eb14509fd41fd3c7733bb473df02a6ea79abbe770da2ce366d1d6cc47b353700756c8dcfcf7250f2cbeba69845e5c14d31f8e499f6ed53f5b3125698f62bf563237ad238578d6b52573adb64416ffbec4942596e375b9e92358dc69a4aa4bfe060564a71d7539ddc3b858ef4904ab3255687947845ff1dc2a3769bad9b371f60b56855db2cd4e9ae56ed38c45f5bbe130bb484acaa788bcba22a611c9ddc770309fe233f9ff6037ef892a64ad768dc56a2353d144c8ed4fb134482d1b9d3eceeed0ebb3385ff01b4df74dd97659dc3dd187b40184e3d253ed493bb2cd4e8eec94eb76b5d13dee8eba1a7abab366e02f9763247df2378a0f0e326efa9e39f4401f75)))
(pk 8 23 0x979ce228da69670cc23e2bfec1b2701ff64597b0fee18428171b0312f0dfde3704ab07499855a56c1c27faa361b53f471e1e5d3d834741eeb1886cedb40732d5de68aa356f1014c31e53680e4e698bc3f5689bb8d20dff5977d9fa49187b630ac42ccbcbd9a15b619ed1f97785076b63c83fefcf0355b3c339fadba8c3617673366c12a49ff0541c9edcd1847ddc76d332f01859af64e8ddfa82569b6a02e69d26125c3d33343c2cf200745ad95a03b9d8c2959a4dfa2beb6d74babbeca556971068279d621284e28dd1)))))))
(br 122
(br 167
(pk 7 22 0xa48934f20391c1e14ab2ca9beee737893081337567259128c20b97187be150f9537dac4680e8d0460b65cac3415ffadb2a627cde3d6982df67faef669cac87cae6c30d140dc14494abbd4ffd8f2c849c72ba54c7a575a02586adff059c3fa75a8e6a37282789f8f29e1729e3ecd393747b26fd647a9e6cc2876ce6f4f8143c2bae83f3d9433628fdf2eef83f5a0d4d)
(br 207
(pk 8 23 0x7257568720a743adf860eaef0cff058f422b20f5615d4a4c1d0ae617856252f058e602338a7e189ac85c4faa47a11fd0ac1697a9e4c9be18f40669ab816c847ac571d526ef0cfff077f473973098614b6c16c9718346f691c566da6c0076f27b6ef1e95c223ecbb93fd8376d99079cc8e570f2266305594d85e0d58938e56265c34e68a3d4bd36b21f37fdc07dbc4b9dc23061a4540776dc82e73203d930eb53da9e60e84c339129a6ae1d6301b466c734f98639a39535af)
(pk 8 26 0x3d4119cdaffd3f4ef04f3816ee51aa977cbdf20289b9a8b55ba9ab8674c32b3189f2a8f4e799203fdca205b9a69f7110ec795cca2b6a9dd328b327fbee150b8180361184e65ed4d95b4dc81f73391cd35369b95c06d7db65dee7c18569b02d3ff43e36cc88148f4ae1f1b7cefb81a067ee56981a1f05b4c11bb8eff24e398050bd3d52fbbbe4c1f2abe55b9cae8253f0cefe646f72c182bfbaf3be2bade50e6b676d33360998384ae437ab613d58c1e37a93ff18f4cf5ca28ff5cc2f3ae9e1d264ef1cfdce129ecbaf1543b8606470749e0c3b99a39a5189fd6e7649b3caa40327325263395b89102ddd5a7ae50695b0bc3daa8095b9939f4d04fbe585749997ee18220f69911955a41fa9130d32178c75b05f5a7772c1d9)))
(br 98
(pk 6 20 0xd09d627fa92fb9df2a6489dea2a6dd2ae3bbd3f0db4f2240a44f395f70d028abfb970aaef598b1caa493c9f8a8941277e02ac2a7a0aeed9c327f3669f3)
(br 117
(br 167
(pk 8 20 0xbb276484f95aafd367759e79613b34ed817e2ca64bfa1bff49e32ff4bda5de4f213f3634af0ce31575a5cfd30eedc6662447c0fa3b8a6da879f90484f65c3068920f857ddc60f3987902955984e36c8df30695b375d27e9b812b3fa91b51b61b7f7379588f01c9707a495497669fae7a03b39ed7c916937b74a986ca8ac9718f27987d9a6b3608e267e1f2b7dc55673d9e66bf22ed992b24473d07b742f25df223bb67fb2e7e4fdccc3fb88dff592e3589cde64f0623452141448f44f9bc3f1254958b4cff5939a35c6fb89e56b38f11ebbe6e7dec8d9992b8bcd8024f27dc3c0ab30f9c75d1f78f7d87dcc384e64f27fcdc348f0fbce0389bdded42a742f313c1a1f9b4d)
(pk 9 32 0xb25098c3ad3592fd26171b2ce99a7372ca8f881e3f0286981d3271758c236637a87e9be19144efd8dc28f0cc69bfd65696481be64d7181a80b5c98a9dda89905c9b8fa857b26fa650c0715d7ab19db02b09c58c3f05dd7468f19a4e4d26264b2575944ef65ed22b29ba140b8db8879f7357cb8c4ec3138dc4f259a843f3ba3c4d9a0f120d8acdfd891b9e47c3cb220fcea0d0c31e143561a11660a1f4738c4f1a050f950287d8e843f56caad772575bcda6c0e8f7eb5d23bd5951427c90d83e3c8d66e75abceb2ce53381beb32315924bcce4d3a0f2af340d770eb8da46734bbc6e1342824c25748e77153bda4ed41a27911d673f0eac722054fcac544f1e6e9a9ddea0d7e89f3221e75b30d91c3f48d3f051ffb7328c2cc9ca34d279038791cf35a4436c0e6691a3f0f2d36306e03986a30bd1ad22d32643d924d23ba9873734cd814ee8f440970cd55b3b84ec64750a6cc891c477ebecaf13ecd5257b2bb256e6c991dd5f4ce29a46e4761aa440dd5b268f2089587d1a66e19a46f6eb69a2145358c3c597ddec999a1f73cc86d84df0d45951a9b6ae6977c5b2ad306958231de927ec782ae13b8f99afd4b9f7f22b1b46faf))
(br 186
(pk 0 0 0x0)
(br 112
(pk 9 30 0x1f1455855a21f3a9b8a327a97f45787d341f39e319674341f15abc11b50e626c33b9213deb941aab7327134e4d40ca2308f9a9505485c6f0c09e9b87a6919c2f57e92e69821354a4cfb4a84ef67305ebd8a84e8df255353d597fae3d66443e7aab60ba7b65ce788a44730d0d95b4daac32701769a95054627384c8ab6e639fea7b3381b6dee12bc3ec87b39feab5aa3391a176ea6ceadaf66a9d5c4a32a28d86ade252af6ad9b393554fd15394b9df031eff125c4f560f64ea4057ef1f902fa38330df2e2a3c615052b1e89e579cf2472e364cd8c1d180d3f37a6e0af53986dc4a29b7a9ca46d60854daa08ab0f29fa3bfc70d623648de6da8a6c22ffa0e64312a498e7eaad8e66fa22b8f613e328f24f5e2f91870c31cc8d43f66477b2ec8ac460a2ae4064e1942a6e1f28ab2baf3885224d19cc943bfa7af1417360ce5aaccab4e386150fb39a77c65ca95a6f4df565964791aab34924c3270aea5c5a597fa2b158f052e5e8586d5091287086d1bf)
(pk 8 22 0x1e6353e6c9a535f7ad1241a129e796a227a7e068db05b8c16ef3fce3c8bed348e659f871f1486a7e36ce12a27c13ce1bbc8de35e69f9fa0a3e4e268541baa734ffb91e81f469fe7230d247a33ddefb3f5ab8966ca18a73417d6adbb3867dccd2a26e565a29db9fc7882c3ad2a89c4f65bf5df4551918135c61b77a3cfbacc133f1f7fae3f91349cca7b867d954f69bd51e715648bbaab)))))))
(br 171
(br 152
(br 175
(pk 8 20 0x2b7ecaeb10cdd7fb2bb547b4ce17dcadff3acd4e1588e9d9f6598f870b32e4aa2fd1b3d35c7ed719d340b8251e9b5d09de7ea58fcb9dc476d681732569d8f9a7ab8add74dd467f22dff058fbb946638dca222f74a3261e9e6ee8de9e48eb6387acf9f51ddeb6e5b617a0985e17dc7a59e446afb28bba6944eeed0d5353226a087eb42cd4febafe8f8a7851b8f4efaf71a8d4f4556bb8923d2aaa56226f995c785dcaee3568af64f33b6a591d801cae7f07adb64416ffe50eeecb2991e182278dc8dcee740aed03)
(br 180
(pk 6 21 0xa2c33b98ca57d9faa2e75507c5b3037ee9b35e992a605f92b4c6b322ccd6a07da9538a0b478c6e46b21ed569a83d071386de6a19b5961a3dae0bbf1ab89ac772f)
(br 185
(pk 8 20 0xbdac40c57bfeeeeb7ea09950592aedce1e9309a0937d270b9df77686b0373d186b77c320e5dfa69bbee1641358dc41ef6f33afb60db4e37309dac38a3b82c7c0b354d69ab2fb8a62646c6ae102c7c1f6327bcca372ed4f32fd8d67634bdedf0a3729fe677033cd3da85d67ac8d871788efd19da1fbadba263b44c6dc85981bd52f5defd2641482767fdc2fb876c601b331b8eefd739c29b31bee82ed1c23faf)
(pk 9 31 0x9999185344971775183c4bd344d6ae435263e1dd3142269bf720f36592cefc723bf2699f7bf132bc6d811e64046bf1322d375de4ff64c87d65763aede187dd6e644c493b04cd427c37738d1a2d8ef071afca6dc230a0e59c781e30d3585ae4cadb33d95368f5ffa874d5643ec661a8ce17dc9976c1ebf1d69576ca6b9331a3d374f184761542313618d7f6e4a57914bb89a57b4dc46bbde147d3c3bfe784d773d0af77f515ed47db9630f4c8817ad7acdd7656bfa8c9918f8904ecd6079331e71c3b20620b9cec277719aef9900f2e6669e13fdd765d8fa6c82b31c2cdf54bcc6bfd784f9bc7077a947f564fe59e226f58c35b34ebd5a155adda26abddc3b9149aecbc2d7851d9f641517753c3c07b5ace9867d9978fd77ff8060d417aa2bfed34ca6c359dc798654d15df654da8aed77bf4ed71189f7852f265c8e271a37a9c5dd5a9a269b4ddaf4541229dd531a309dd363d6bd165e768efee38d2f7decbc23bb10ed8c038dca259c31330f8ce376634d800e26e5a606a644b9d9c71b9d1adf7478f8c0ee5fcf1ebf5e106bfed769ac5c959a9ba6df61f0ed9bf0b))))
(br 122
(br 158
(pk 8 24 0x6b6bd5d140342d9477579c3af41c6bd3235ff0d042a6d64c5515c0ddd759fc37929b84f1ebb6968c6ccfbccac9993a3b3f5877be2a8d9d3c3e7fdeb9991ec721a2bb4a3ddf6beb66bda659708dfc302e7f785c6cabdd6962ca3a97bfe9719362efaf6275d934118794aa3be4a0c50a1ac9d155bf68591b767937e7a3d4640e80e14ff3e4e12723c0ac2fe0da8da66147abfa8d6ad31e0c2715478ec27cd731c7863394f8d3938fd59a3d076172a08984ef673450284dead27de1c073fb3480e9cf335cccdd51c24f4602df7864d27966a6e8a822672caf670af85ac77c1d1)
(pk 9 25 0xaa5e121f0d8ecd2c90361a2a573b8ef0caf3e4163e26e730dce002e230af5b2caa7779d0633ba6ce95d5226e7fd711bd9ca57855bee417eb9dc21f2e1512a60b785f7046fb4dcd6ee564e06c7c5476ff95986fc3aad7582e6b5dec97395d362783478ad6182abd9169b360e645dc54eef3a05bf7fde17d984fbfb87c2f1d89c0a54e3cc31538f13560d9358cae1d2ba8e0dc89eba328f0d3720e9b0a07a0720e36617fce64bc919d7ea89ac99ce991443ea7b586c76617fc344e7b0d1ad37fce4160ba6f7e07ce848ed535a0f8e1771dbfefb4db2b19d61d7306b4d5c3b7ac78e741cd5fd06c793aff9039327330bc20ddf835587713f702caa27cfd1f26476001513f51e3d51e235def089cfbf2a7dc0a24be44f7e9f3daf860dd1037f9e56834e90398ce12b945cd343b32b845e5695c9a708e8370714c31fc65c7b2ab770c7de18683d85dd77e8399baa3ff95a41afbd1936e32ad6995cca98265e6557035dcc6ccb07af))
(br 117
(br 151
(pk 7 22 0x27574975de06f083df777dc4c3a33ee6e141a97816ee0f335fe79fdc0ac6546ce278387c777097e2403f92b2a27ce1693fc4e9ed01c0071f64436fb5dee3519779dbee9798e6c61dffe8063b31e642a7773)
(br 158
(pk 8 23 0x101d86f5b20366fc5461fbada50eb0a364c0afe20387e6b5df8745a60fc25e36ef457c8f59a4f2aa1b7cbbef37dacb55c41a530178d661ff7f5cfc37aa2b8b25e6510d59a3145142dc49e4b36695b37abae6e1384c6e846ab270967a6c203740516d42d375b4a59a8af7990eefb3527618efa60b61f9f6547afdb4d376a82e1f8a74476c60983de1b4a15464074c87e6ac0ed32792ed66298532666f0715480fa44d1af34534fc92f1b8139fd873f29b4c543f8f0cdbb28fedc7c501d1b8ce8f2ed6607b66b2ef57c89de7c48ddc76ea975324ce64b8f18a34ce99c45b32988df34ec26a64c6ef68dab976c8829ff3fe9b93bcc8a671d1578427c8e68534c8dd26b302c79d6ef932e31b2cb8e2ac6ea202953b73)
(pk 9 29 0x1f616173546494fed68dd7ea2717f8aeaf19b86a24c96641e8e7e14789d055f893295dfbff15ce386a2c2618c39a66fda6b2a6bb347577b535c3ccaa346be562eb4bdfa6b2fd628b7eaf3352bcd8fd1b1fd3498d79b8aed51aa346ea2e671aed1bbcd451ac9151f073d861fb4ce6570fc7bee3f4d6598a9d6ea338db13ab15cc2e127e2ab10ac787d452313789c2c614cc6e318f8934e659e64cc9ae54ec130edaa37f36ebd4d62a353846db22fbaf652a8c70be78a9af242afdfe824f9bf6463f5b3e1946eb339afba9c491fe91633938751b89ce146958cedd7e42accb0e882b9df9318cecd591d89b24544fc6669c6c96447fdd15dad373339a530784ffa6b9309f59a56671d14d77028762b1e6a0342e0e3554c05cdab26c6c8f26354abad84fdf320e26ee3b654ce9acf31b14c9930ab89b9d51356573184367dbba6d4476c6785f2fd4fe371dc76ca38e339dff5c25fb29ddfa617caddeaf31361b88d55c6ba316f94abd6356338b9a8a6c5)))
(br 112
(pk 9 23 0x390e6af38a8e44e83627e52b6089a54729fbc2ffa8d8cae746dacb546751a6cffb1994e2f93a9bbd70de10b30dfa8d39564db2ead8db50b5565375139bd44c9ce2fd1f1fda63c2709bd7af0602e687f323fac9970dc2199e386c1ab504e12689e2489868cca08d91e24b93b3e4cbe50af6b643d278fee11b60d0d564af26b074635a7d9a52fd855f63aea444c37e8c4d279c282417589b468df53d4f5ca51fd938a375d913aa9f66a1a14573ef0635d9398947ab8e50e3decaaf969295f76587373ece627a27c8f9c3386c834a533c4d33a89d6e6722a953a353ee753b0338bd47086814e5420f4ddfaf513ce8ad619d30ab5134cd8ae3d65ab7e60cd2f14b0cbfad7da5486f461f5606cdc362cdc854db3fcfb0315c1caf303835f636df6b34af02e8cec03730ed5d2f31b324bdc3af)
(br 77
(pk 7 23 0x41d353f2bdfa1d56979ce54d4e11afe73848a9afd7c97fc597126bc7b33867f03591eae85fda561078e84f83bbefd76e6c7db038fcf0038f5053da6cff7ed26b64c60d932b8e2ae0b770a81a8d83)
(pk 9 31 0x38d921a12709ce2ab848de7b5de6b3a73fa9ce03dae11d05e504ab353b603e2bb71e104cf95623fb2869afef914ea468dcaa26bd515ba9be7fa462a54d1fe679a09ab93cfb75a025af5a2b8240e17b06e37f13b25ce8b6eda6e91cf606d86c489fe77e82cd60695034a9bed5a0e656a7aab501c367ae53a456ebd53417c78fbd79779d3fc2ad78587c3b01c452c27d95c7eb8a9b5e092b1d87cff3afb73867a9eab6c3ae482e70da7e8f56410b04d881b779072b80e53e2f1664d05e0c4efe39edcddf86577cace4aaf326b5c16edb5e8deb43d1d7c8e383a69a9073ffece10aebc778609dc70703745b76dead795b2cddfb32733195d47a4068ec540b771c94c4e73fe9c5a78c9ba64c215d78d739338ed3706a0ed2b9dc475f794150b031df3263c339d5e35e3b86add63fcda9f15d1d109e6ef3aa4d4988b6b322db9fed470c1e8395699c9fe151f02c8c363fcfc54dfdf60072abcc8b07ab058aa886d238a27efe1b3953e7f83cd6eda469a65708532b35b51c2766360d9932abd46350763673869b46e9b98d469795ce8aa2b5b17feaf3e30e818e17706c9e69ae335c6fc1e9b4132a089dc7d4b30b01a46266339ddce65751d9))))))
(br 185
(pk 7 26 0x1fe4cc580c770db2d1cee1fa6e9189a6f9975f1631d906c445332eb251acfda065be68fbfb4256491c3659c5a797626e10eb2cfba7bfdcca79d8c58efdafb095dac87929ec5e5f4c1fcdb541ac305)
(br 175
(pk 9 32 0xd8e4600e6afd1c0b460d933a052bc0c3f8dbffae1d09d9fb514ee8b658f50e135799b450f6a9f092b7d87da6a33952403ed8fd43931ea6ef57d9d3c23aa2ee6584df703090289ddd94675d9fe84033ffc90728a9f6376f89ae13438f50766acb4de1057dd46063281dd9c7db0af5f4a46c20d9fad3638a104281bb67726a2d6845d1bf0ea3e2c1af1afb91c3f0716567f718af771eb257e7662ca2ed8d8993c8255338d911fed2c81b842b6ece17adf87c22a315a757f9a56d919c7d9d0fa8d478c732f1cf6c4c875928c9c0caea4765eb9ddfe38e8996ff79b74697dd3e33b2d05ba3b71d68370f6801c3a4c0677cc94231b2c221f77c6d9724a7f32ff4cbf169112f46d2824ada61f0895d7da8e1d239e9fb64ff06722e2d76cd4770836017168dd1dc2fb25d976bb8d84fd139326e53ecd472a0ec506d8d347662dc623fdbb87df2f8df271e938e5ecce67a2a898b8dcf0e4b28fe5789dd89be2df765648a84dfe33f7cd376c8b44c7ae8b27a2a70b2411bc265eeaa4b294fe2d1c51cea7606439c229b4ca7efc061369e687f334f)
(br 182
(pk 5 20 0x35d76c96e83ee54f29e0b459650ea9078c8b452ec0d8b7aa6d4662c999963332eec3)
(br 167
(pk 9 24 0x4ff4cfed758b09573d964944734c53f5ad2308f4ff571aec8df2e6c45ef6f12ef7abfd64f37eaedc5843a26bfeb4d2d12b5c8edd3cd629b4bc2f93fc1b720f8ded591fc1aad593980b92aefc308e1f5df4f3fcc5f2522d9246f4455c2619fc3ec0156a88a6bbd04a7cf927e7566f30f6343d1f22cf9edaef64a09968a387734634684badeaeda68c3695fa919ad1d05a6cd5156e2c62c9f70a9fdb3affa3bac1a9fa1cc31b5911dfcfb9b984f575a6877bd73431d16982e614df327a9fcff65103e9b0d6e9d506b4c598b6951dc3c476d8d3705d6e9b53cd7ad18bf53d74b88fe1756a38b38b7088e5bf17fd094f1accbf674a799ccba2d5aa21570836fe610be29e11367ebbdff4db3515f67fb90f43e7e1f130e84494d9c6b43db9e529c83e3867efb653a69bb68b29f9a61e4a086340ed2fa8e5d671c34dd1bb0a04e2c1df360d7ab8b3455f77fd4f6356892850eb582476ec3a993fc3ae4a7d906d361ed698661bfb554fd26ba94e2630fd1ccab)
(pk 7 27 0x2b6caef1576c8e870350e067db4b251c3663166eed2a0eeb5cf388944daec28fb0ab2300fa60da645de4b4df6074f34ea84e41bbcb3498815a6b4bb29fa5f6dd1882fc67130cee66fd86b0a8e4da79067b4dd36cb12689230151d0f76c0e1f5edaea6ead4d9dcf3e305d44a7e69e8b701d3c98fb1d7fb9cc9fa2426850bddb4d9589c8f8b0eac87d4f23a08ef4d9ddc2f5))))))))))
(br 151
(br 165
(pk 9 30 0x2bbb787eb6cc209ed97e1f9de32869995e3851c12be3865e3293ffccf31bcc7698b717725e28255bc6d71dc73c5fe826c873270698cd9c8dbf0ee6fe21fe2ccfa72ca1aecf33bb8e48fb8956a5ea23bacbcdf47771c677d8eede3b8fc977eaec86ac34d390e347db2c95dbf594730a221a4cf24f91ad7ca5532dedaae332d697b6ce5f80bdfacb5c6cc9d1e70bedda2cf1111c23bc7c21e53b6c40a5f2795257b7181225636c4371a9f273e8091fb3b38ee70eea61e459a07f49a70dba9551a36671dd47b36fc45cb7925f97cc976b2a3dea6f0684546cd0fe284e17b22fb2f845fb763383e338d23e571a36d802113848dcd30f283591203b3596fcd3c4bf207668fcdd40b24b784946eea5ba2544dc1afd5139aec671de1162dc2333186d7e6782cbefb1ec6e7e81adee33ea9c3f4687d7b2fa5e15d23a8fae2cd2f63e4ebbac8a840dfb58a6de6fd15e91998d64868dd9399)
(br 110
(pk 8 31 0x2883b4060398701fc316d6d96e5689e1277cbf5bc8ed328d8ca2e654c28163c37a5e6b0a875259ae244160072a69b13e3dfb83b030ff74221ea54c67d02b786d3606dd19d622dc157c6da3daaf35ec4fdf9530890f2f69bfe530e6cd2bc537fc28ceb14382c22fba3dfe0d1912a3d4789f7ddfa240581815c9406f979bf49e45313b78de24a9a92338441abfcf97f071c7478be7643234be12978db3eb4c779507fefe03916a38d39c38550ec61beff3422ac05334a81bf788698f122fb9b8844accc7dc76be03c58cd3b62f323991aa255990c8de1a7106d89a63cb733817cd15932d964ad02d8b7b0dfa0d478449bc38fa5467318777e28cb6128f337088dbf0edcd491394a5dfca5b0ee6e5ffe90e2475)
(pk 8 29 0x30ca8aab2ee96c5fe4acbecf4a7ad25bfb8673b8ed7c7771272ec76d613ee39a25b77c592dd185e3172d9decf8bf1e11154750bf928f12358c6fbf25f91c1677664c696c23fa1d84cbc61fda1b4d8cd072dd8da50523476a35f62d9f6e8d7990fe1c2f98c7517e6e330fdff270db22784fe332fe6a1c7ab78ccec158b7dc22061d86824c6e128e7ca70a2e12b3b9f51d9737f117c0bdcf5911dc68d5bd2517f5ecb7a108806cf0fa29af64e565b1dc1db7db75a438a68dc6f12773fab7f4e2adf325b237638a0934956ebf63c0bbd4fe6711c3a8ec477097d9f47bf6c4387488d1fef954e4b468a37dec1ee6e51db9a49f03ed23da2addf63193eed1631ad3ba8bf441ef88edddc9054ed89029c5b2b92fd09e887507ced7c3f5956af6dd71bf73)))
(br 111
(br 110
(pk 8 25 0x18da9923526f7da5ccbb3518c90a27b322738efbdece36251a182c7312f51979f5f3bebd89dea3a824763a1d8ea18c654d64d06b244eb17109b5ad53f96799695bda40abf0165b05b17c5d9af65f8eaed953018b327934eda34389c2f5cf19cefd3e4b77b64a6ee65fa8cef1c536339928cdf5a0abeaf83a816de197fc7789064c6111d90c9a0343e7d1a1e11780cc60bae1d4ac8b75bb30cfa91a3eb189d7b2b13c2511c5ea7d7ed50958b33a6dc0a56a8ef696d62e25f76659afda52c430741ade6640c28cc854d2b199276a0150c9a0d14dc546dfe13b77e3b5fd0e01af8965440714c543297a8c295a385300c9a3302a58ed0ec6162b1d44b69123e82f21935bc8e5de3a864239fc3)
(br 157
(pk 5 8 0x18c1577865861165f5a8c25622bd76648e1927)
(br 165
(pk 8 32 0xc33f770fc16c1a563b9d0aaef8b2790f6ef1593e3b8f81abb5980b9a226695aec970d8f4cdc96a02e2d921f4d0ee2b27c376e654613cc913c9667d88e64addcccc69da7dd2f2cc741e470f958a8a6d30c82ea302dec9215124ac7e3513d3f268d8b340e30fefb31920bfda3748cc93f74cc80ce146958a9984d13dbf16c65ed8b18f8aed463b939da12b98c59cc4693bb91cfb7682e65d6ad51bb371668f21b60aed83efcc930e357c46f991a8ccb60576df707b0c3a82d9a97c685e33089da61645f6547aaf6d78d31b9814790a8c8bb40614db2ed927ad513e64bb8fa6fa3024481ca364cb65df125b2784f758658b519da2497d351bc5)
(pk 8 28 0x2ab48ee21c6e2ade87199772d9ac4b7767d0c8f63787583b16d733536191982b22fb1d80ce1219ba8da1d97920750194a17bee873858b73dd0973351d5a6cee6c58ece2d669839f6ee3bc6edd5a9929a18dcd2d9bc3adf914e2bb6ea17bfec64709f1b8cd8b35afd0e3998b8b2d9769a166b8d4c983bac8a44b9debb264a50be7b37bfe64b188fa52366d1bab7327699256bf9ed287b70ea279fd2d85ed2a8f8cb7318b9ee60d0cc0596be7592dafc1a0a5547006c59c24d439aac414e376fbb25c6e6ccb1b4a4f6b3317d98bbe2328dd36a3270d72726a756aa377c2eada9f3b56edd6bacb0f6eb6943ab9a03a5b456655a08cddec356ce4362c6fcc97c8e76e184c88e7095439daff97c5f2706b989))))
(br 159
(br 99
(pk 8 24 0x2025ef29dccafaadb222b9c21fefac5db10cd7cb1af1966ecd7eb3f7e415f714c549cf2747b8da51d658445f8d7d0b3b258dbe5284a9a7e29a6e8f054b0c21f270576b981389eb8ed4bbe5fa2a8f4228dff8d6ecb7032356f3a9ffcae63bcd78b0d42225accc0e47cb3095d9573ceb6f58a8ec8610db8c9c222577c53839d6b115f17c428c992d070fa3c22978e9dc7fdf3d7ca3477338e13e26b096370d6d4e14fc576f11c2c6f0aed8d71e71731a8e64d7c8d7d11d761f47a7e3339a0e0ac8a59c562d707f2392468d795da35c6f141f2b5941c7747159d09dda9fac5926103f92d669496144bb9e5d966b7ca5b9fe22d850750932c9969634d66bde56bae339b5cc813e964525486d75372ccd63a8713b8af6b22385bf)
(br 91
(br 167
(pk 4 10 0x64b5d1dd996558bdab9e9ed968a5f)
(br 175
(pk 8 20 0x6a3fed47eed87d5d48a1403d221294337028583ab099964a38276a1f4fdfa2189d1f5ce24396675852613ab981c7ca338e5a38cd8ddfe05d8b24270e2fa4e130391a8df2776a07df5e6a365a07006c22765df27f91d9aa73eac45e1a98a53f13e5b233c277d3526032385327c0e8a14f290f5d4aea1619cddff05e2746be5db918d50f9a7f855bc271b8d43e4705b244f657c13e58d54e113b4996d98f499aefa65be59e8a1382818d5375dcea3515ebe53fe038df164dcfb9f)
(pk 9 26 0xfa840fecb0966c59ff771999937e6b3e35cded7148722bf47d4553ed6276a331666b2a1d0f664596b4dd46de384d77179aed8b6a59353a3e5adfa274390d999f8bb6aa1239fe29a92f33b44e542e5196299f46e1f0eafa773780d7ceb4b9fc5ed0ce533c3e476b89e6cee28dced7c90c6715c9ceee353956342650d967f2c12eaeb16b3671a9396457a32a1d0ef6b772c5461e5383ddeddf6b83c1a7766cdc77263b34fd5c2c70acbb48d5f67f2459985f2d75242a740ed9eb9b845993b41ac977cb259828fd4760706a7e13e64d995ecb649f3df11dfdac3abec583fb5a397c4c159b0e2397d4ec5c50373e38a39545377d8b64898ce66ebb32335401658995ed665e7c7c86cc9ec82d9975c112bcef62d9f4ba8abe992fe20257cf8cf15a84c264e5f648547c2733a2bbab)))
(pk 8 28 0x34a9ed9aae495db0ccc1f354940415cc578a77d845d9346e70834d4578a056124a39f6c1f8b116e7b40ed32285ca70f2bb64ac41e6a8dc4a1849a59175d65b4cacfa6a659f6cac59cf77d81d16cd359d9d07058d995ccd5935aed9224a4eb146e251505ddb05471cccb094d61380eb169516c0e8382c14c20bbb3035bc6f8ba440955cc956fd2185ed691037354691c1b01191df4589d1bd1839e3365e6ebf)))
(br 171
(br 157
(pk 0 0 0x0)
(br 190
(pk 5 11 0x12ccc3f2b2facaf61f9b0f67f82e274c91b5ab771407)
(br 200
(pk 4 7 0x10d6e6b1d1dbb647e571)
(br 207
(pk 7 24 0x3fe5ad4d98c4c9a8f01f9d8559699667f02a5a6c66061315e4a02b16b30c4ddc3b62ff475db139dd778f877940b9a130fb5a2d98630a595c1c45bbfaa1dc7c7e7cf63b3c852b631598f244b35894ef89a7b09592e63187e03c4c3131cc9df719d1a430981a6c25318ecee6b47c6f993b714be57)
(pk 9 27 0x4b2b83e13c58ecd5f37b34dacbdc6e56df8cce1a9f319aaedf2eb157e9cd5a5ec9ab17f928ddfb522056352e2a8d42c8933141fcd90c0afa5f56a038d6fb1de656e25bac7b02c3723c0c8f6333203c5825e1ac5aad2bcef6ae588ba806e6a3ca1e66b94b33547dd6b11a786968df322a260dc2ac90b97e2a7704dddacc66a66014f0ceb73265636c575a2bd5773ad322b93a9cdde3709a569fb35de038e7763995aee928251dfbf9219d8901cecf39ad49f8eccdfb7dcd5a5fa56b1ca2b15bbb2ac56614c99589a99b92ca0f6327e1258b772b93f7d1dffe3b3c9ea03b51adde39a64adf70ee4cabcc33d15b51f0a7771fc88d47a8dec91b9910fe69f38b8d1aacccd265923307834c5d8a6a5e65468bc43b8cd1b87dff771df4a5b7427d6134c9d76e01a4a6b7dc6b05563bacc2b770cf4a6ce1267f46bbb00ce17de513f0a08ce124afbbf54e13775ba684b12c7c99e2cb87ef0a6c6659adcd635bef28ced4d5199dc7934984775735a3f4c8fc90ee4cfa4c92c6b9a71838d59e2b894ad42599252691e15cf322cc3c9c04dddccac13ab19c66cdc347e65aa8a0f7f)))))
(br 87
(pk 7 28 0x11d9685ae8ea0e2a128ef4da2af650e48cd1a11e2e198b0ea164da2c7365e94a7eb5460eb1e6bb4abb4691a4ef358b8cc3a70575a4766a03b539df98792a305c1613c41c7bb563239b340cad7706dc586cd3b864983d9f)
(br 163
(br 202
(pk 5 14 0x226cc17ed59a347cab579dfc93893699f76233b340677)
(br 118
(pk 6 24 0x34da40f8267f488dae685d5964313f3d3a12f12cc68ce7ddfb8b4b1a998d735644dff0cab536bd8cce2c60d758923a961e41e7319d910dbb8fb6e3b)
(pk 9 32 0x944c26d2def88ee01e68f41a56b2f37eb74ed13651763e432ab8cfac8ab6dd5ec4fbcd9226a49dabbcee740d4dc307b098aa918349ae33d9fe4fa53bb897d74b1dbccfb0f9b3be55f11f4fdd7ca3bb0caf25a84b3bb8c86d76579f12b892d2b754e7304b69e19fe3324a1be224b4ab9e9b6e95851db3eb3197ed9a875ec067348dc6cf8ecfa1dbbdb96d8f5917fd5afbbac1a07ab32dcf165ec8664e91ae18cd8b0d72eb992269d58b219daf375b5ddc43e5b77ed8825dfa7e8f996e7f6e338cf7881be3923b38accfa64bbb3fdf028f41eee197dd361f8cd7b07fada66338d973f3b40a06bb2cce364b12cd36dd5c6bb39b54b1f779a01cb30db163305cd43806cd166734db7567dae52c8f463cd06bad36ae03e6cdaab1ae48b30fa4666b9db938fbf9329f59214ca4e4d1a641f8b2d1dcc5673fd38b2536473befc674799a7c8aceb29f0d9a19095a44938fc466ee710319d6230d578ca7f32cb36ed2c6b94973361ce2cb7e61bb40287d2ddde17cb28ed0fae3512f0f92690fa1806563b3b8659fb78d)))
(pk 8 26 0xcaff8ad08ffb9a0f148b7b11ec8becac639a3c28b33167369829f281cd363ca6534e2dcf6498b9b09f2cc58a63d85f495db5698d963e6d985da8ed2b51a12bbe9ed42b2b9e0377322f66a7d96d5cac9b7228eaca0e8f0eaacf33e9382c5f877376c14779ad3f1d8aa0eb2350ea9abdb0ca54507cea3d6233d71da0972bfe598151ed34730fcd96150a858d0a18d7340e46886bde52798b3e9589f25cf3cadd5a824f5a2fe88d47ac54e8dd86bd896490c8f4d5cf0945597ba03df6c6cd1c6d9c24c9255ec2857dd9f6d038e71b817b9e2ffda3b786ecce10a23c1c47d33ed17d25600894c5b54b35ed340be5a6c9c2bc3392b565997f4cb4d02e484a2693d01d37652cf93b6c627b29a625894162f1))))))))))))
(br 119
(pk 0 0 0x0)
(br 133
(br 159
(br 115
(br 122
(br 160
(pk 8 29 0x164735efdfa23b582da92112b699a61be2ebb9c27c9d03516730beeeaf325d9f6df732ccdede49dbc22f8f883770df7e95a02a71a5060d2b39ff6dc771dfb7490beeff23be9841ebbee2226f9dae12b4d764de5b289d4e8b00df673b6b334166bbf0edccf969101fd579d720375c5fd2bb6564b2c37ca330974e15f85d733e49d09a620f9c360b7eab576cacb130f01db2b0cda2d920f2a7ca9dcebf0683d76cb6484454833d0ea1c2d3739ad9609b0950efee73e687c7772bedd5185501673da4996bae78986836142eb982a4f21acb8887a1d6fcfd17cad1373bf46147727f09d8cd867911197f43447eb2ef3d35d5afd0615a39c8aab60aeb6949ed5b5f29eb4dda32b6d381ccb733f96e4d94ec5)
(br 167
(pk 7 26 0xfb9575c3b471fe3c4783b1647a9d5877fcf38462f5e1ca145b4c87f94bc553a6be0c419e962543a8550e0dc2ea80ac467b75cf22c4f5edd67f7e94f526ef388f833ad074c54f5cd72e84f24ad2f8949ec1b9637c1ce71cb6cd11c7c5)
(br 90
(pk 7 21 0xde143ce7b27de7b1ae844cd3473ef1ea499272e63997814ee7a3275d8b4bc4d6efb8f816d6ff206c391f371f70b3b91e6c05b28f4ddaa9ec3ecfa6ca8de730dadc53691d417bee1f1ca3c3e558335959cd164dc9bd77ca3ce43ebe41ce6e1)
(pk 9 31 0x7a54c543a87558e9038f4ece871bcaee88bd63a9d7f70a56bee3a568338cad1ce485553267b0dec21520fad9a87607d29463760807921d5a4299c053b42378ab1c5bacbee56770a8e1ace995d68367c3605d91067ac5875079fe978239b0742a9d721d37857dfada5df50974b2378ef598e471ea6d327840f037d764d753674542a5ae3b63bb942b2f5b67148dfe1fb8bbdbd5977a5e3a8751c1d58ed214ec3b151743a80c7a8d09fca1d7cc9450ea8280ed550b9c6f7f8f38464e53e58e1d4af699dd8b0d23d9241ad23e287e7a03933923b4b980d4db3428160ae4b6c1629a38d72f03475303ab1ce2c41e7c3b64e6d34782a14e7f7114af9c349202418a46f39cd7b2aaddc6d7101a33fda6d55ecaa5d1f70b239cc3cb5c1be5d33d65f34e538bae79be4515c92c9361422fb8f581c1e56cd6ba66b993620dddbc4bf5ce5fe394738441aff5b486f1d87b48e95eb70eb4fc899c2fb8a836e46947155fef8f82bd63b0bcc20f648a6057333eb21373b106f4cd5d235afa3ce19b8aa8a776483d65522b83))))
(br 112
(br 100
(pk 7 28 0x1aa3541a0c2b063b472c97d5b3bce654858836b2a47bedaf67f17db3a84edcf61b106de2787a4c55019f69538d1137220e3ca33f05a77363915352f91da6c19ccad3f8711e555181825eb549c24e399d747750beadb4f15089d2e3fa7b2f9df9faa51851fc993d8df65b88419513deccbad93f20c9e39aa717)
(pk 9 32 0xd4aca30520cff438c44f5240c9afd373dc976509c352769398192e04a1d49c4a276abe4d67362d64bfa788d6a483237e8064f38b4c3a89ca3b2c8a6e8f2fbf7ed1ab4e51cdfb9646f19839b3346a064de5932096413730b63659037e9064be6c731f06d061cd63bc4651b484fc46f861019c46c12b85a6821793be42733c906ded6571ae79039bdfa27a7b6589a6cf6841685a16e7b0b197aeaa1164dd744f94720996e5c4824bbf44f70154b93997c4d8b66b521c2ce087b8080c54b8caae7f689011ca0b165f66955aa6dc7f228e0227b3e737589f7c568cec892efd6acb38c982d3742518470ad4e15b633b060b1365b8c56e03d673511f3fe82a9059063aad7ea6d1ecf9cc4f38d0bdd5e5f84d96af8b8e213271d46bc59067120d1e2791c4e7fa225f8c18f7c562e139b3bfba8169d8eb4641ca51cb075bd83a9440d97fa3e7a889e70b2a6c4efd1345ea48b8b58b51b282c064771f903669e2c54836586fa8c0691f1510591d177e899e8d662d06f97e89c545f7f4daa9d6bf658bc3c551685ecb7e8f53d9a899fc7455a4872a8ab9a7))
(br 152
(br 67
(pk 9 34 0x3ee5753dadb7140760720ce1669df2d65d070eed25a476454fa68735b8acb34e2be7bb539d068380c16358bb8c6b05ba35f334d58ad420b0d05e55385a4834df3582c066982f371ca33fce0a51e5dd62771adb7273bfedd068459f41d1775d128925d2b082f393863c0bd445a6b6eaf7cef33fa0b8df90dc1b9651b2dcc8d23684e677cc596726905ee51ae3ce176466ebdcd37b33c91f58d4befe589ce5a7bd39233df8c419a9ceeea15380c2267aa8ee0bdd6d5e77141a2539dc836d9841975a60d53e16c4905b8ca2d9ca771ce7e273ac5adf267d482f3b6a36a0b5b6114bc06e2679974f1738b855e53b8c4bd141404d6512fc294e3bdf25a826b6139d59c6bda35d7960315e6b13a8544161be032860a9de62be2e16c2be35381489d96f335a08e799e5082d9667a095ef35ec83384feb2bf63996a25f4bd7e597331c27972cd5182d2f2d05f172b9be4c54d622e8ecee33997ac77ff8ab44bf7b9f7709ae95b52db513ddcdce56d96a951997baa2979971748cfe2e96db4d38996c5)
(br 72
(pk 8 25 0x14f74dc8aee3bf1b98e764e237c8fecc8bc46723df4ccf15d0d02c1f0dc8a67e8b09c677b73fe738399743769a3c447310dddca982f38986f87c227b834b49b8efce57bcd050745c3e67ac844e6e111c1514e75783c0b050738c3564cf3dce14180f3b67dff455b63d7cbacf741c59954ee1105bfe5acd69a3d65ac5f16cbc70a3ce6fc2f9974731d46dd3f85b6fce261cf0b73e538df5932f048a69b0c1cb70b5cf66052dd97359693bcc05e754bcc4edb38b96ecf22bdc8ae2110f99e13975073dd06847bb9b5)
(pk 9 24 0x114455f94c62918f99172654b584d9e1258092eb28382b4a63a3d3656d09df271309c14ac1e8fa3235af6f0405abd1e7095aca297c5a5b939efa4828ad28bb889a8b991769179ae697cc541a711cbecf9aee3a6268f4da2e57f38af05f441797d06050d2c61b816b36e02fef7e05cf97e4e3bbdc8f02ffe0d399dd58af39e5cb138d128ee9475ca29945c490af5f9ca32720f995403ad2ff2c6bada6c3f8cad8b4ac0697a1df7034edba06eba710bd1745a22dc37becd65d3d820c3d370b7fd97275329d9f39a7973bdb66a703d54b50e0b7feac3bb6d9f0f50e3b7ce45a7175f7417770a48af9db055b86f937a40ddd4566b2e9ee8c70d900d145745ae8b87dce839ac148f1e11da607b1cbff75b670b3e54d497fc41bdc5d1680ad2c3ab11ec8836b29e5e59a841b7e8a5b9745472ba97a9269bb89d050e050d3587cd3309ac7a87410fbee227dd5e405a6cafc3bc50bc61d383915ee3f807a57e4dcf67de2d087596f6d458024ba122fb85b971747757a48acaf99645edf3e66b4d5b5d5)))
(br 157
(br 116
(pk 7 22 0xa69969efcf7e6a0d3853f439ee5b8b57c6a5d05c93550f9665d6c27e95e6153520c39e7b99229fc92ad22be0b60a06b8e8cc95f9be02f934c17bdcd416da5e77f32a8d16ad19ec90341641f182d9310fc643eaa9cf765b8e0e498541c8eb2ff9eed379b2e4608b99d9a1ce5a67093c93f51e32cc6d82c5aaf)
(br 226
(pk 2 2 0x41ab47)
(br 208
(pk 6 20 0x83729f9c2d3116763d7dd2f4ddaa23ab439cde61ab90a2fbdc41d110656d37dd361d4de9ff197bc90832a9eec972a70b)
(br 178
(pk 4 9 0xfdb753a086ffb78ca505fce1ed9273)
(br 235
(pk 7 21 0xd70ebf08ab64456832fa7e7083a9d8fe929079187762a22cedb1de48c0ad5db4fdc841ab298f43b3f545968ec9384369f958d6b77f09a2d2f2d2c9cbdc37483d73b538f41b874bcb708c8b0b)
(br 60
(pk 7 22 0x39f240b58a0de60dc17e9cfee55174f75b6f08ef14d073559398b5492b0776fdb1673f7227ee56e1d5363d0230b384e66a71e1c3ddcedd39f7c92a35a571af6261781677ab5e6fe1aedd9ae35b6c88baf0bee08c5335f4c6b071e8d73b410b439c20ea2d3520d5a39c60ef27c8376c7bce8b1ba7f473852f37a7ef3f9)
(br 217
(pk 9 30 0x3b358a61dffc2f82eb85af98d1eb34221d9587615db2fb514c139dacc2d7270a3876f741cd7325fce48b538f5230b05ad40bdfc4f5c8b17b4f741dc720877d4706df5c5ed22c4e5e325fc6c9ec166f06bb623c8cd73b3dcad06e48311ced7799e725d33853f7dc26d651e48231a65afe69acc6a3629a1c239a88ed7ae7241ab1cc1c27799e87f51ebbdc64a0d2f13e3d358231745ed56aa5954ef90ba3da16691a3f8071c9063b3fd2f649c29fbee872b2008dd518bcfdb705efe6b8ba164587797b4834e6bd6b2bcc73c178aca3ae9b0ea47873782d04568327ff23d3586fd74fc163941925b71cacf8c19bcfae7217d1fb61d47ad5a61687df9de6a7474148f5c118f4ec64906ad9a730e7e88ed6d74537fd4e8287046678f566739cc1c64a0cd9d95f2a70b3247fe77b904fe7b9cb2a9de639e289ee9182dfbae1d47af92cf8e5d40a05d734a8e39a3147afaa39a21db24e44cba64bdc419e817b983992270b56993942bb7f3808d31682a9d1c4c0ae5e683b24ff8752cf8cd709d4537784d4835608cec56419a8b411b5602709925d1c90697a46f71ae6b3b4387515fc8b53f0b9be3fa7b31dba315cf1fe8c16ca13de4a3ea9af4ef338eb47b)
(pk 7 27 0x1da1ceda0d466a41699ee277f66af626ecf25462aacc9727e0d9fcada907ce17e0bccef158bc826a4f829157c65ffe8d3569fa0ea93dc83651deb6c170e0ed5b91ab9a9f88c2d91917aef9))))))))
(br 162
(br 87
(pk 8 23 0x1cffb80c3e64afcbe1e818ecc98a3a57bdc36c3c8eb71ad7ea30882edf80dbc54edc66787b3240c032ad2a1e8916f97119e746eeba3cdd03719d746e25f827dc16c562e15591d7b8f771a0e4ca09bc8e54f4858871d8591c064bb48d7c6770d2c90f7e592ab723beed4410b5fb5d15a5e66bfa759d6c2d74ee159b00d149db65577dab442983ef63ba3945038dec73ae3c3b85215e201b950581e5310028e54f10d18eb7478a60dfb49b1d7b85d45cee8ae3f711c1ad4678cf8f3e78c8a4dcefd3dcc9138bb8a937e141b150a6becb83c7f88856c80f050d88868c751e238bac45a91eb7bf561dd802befd73b0382da9207e68ea8c928f73b17d599ad422694d8695bc40d0a0db1c277e7eb5d7e8ae22ac95b62ea2e11472d)
(br 92
(pk 8 25 0x378bcee920a54c9fb99e0df8d117071d38a4dda4b4b89ea855b11c7476b2fb916a17ccf63f42d5e34d143bf546d6388df1f2920fc8d2e32e46d2a12924f51be5fa468c44f51930dab609128b5dbae77eb8f59ba56c5d3d924a364817e4ab41a15cecb7cb8fda5244904fd275ccb1be3b3b86c1f7ef122459af42527e4a4abc2a1e22dae6c3a5175fddf217a1c760d0ecdaa631d172c66fccd20b79b8aa9d6284ce27be5f7738abb8ef5a3d0aa8be57f1ecbab28475459a0a3d76d7e9b0b1222f389534e4a2ef7)
(pk 9 24 0x6d0745c06d766b2d4611238be47326ca02a126ceda83cfbb7834b254c951aa596d714c1e4737db6b73ee5bd19463c1a01b7847a39b38d09cee2c70d850ba0f7dcfb9502bdc765f77329460dfa7b4ee2999eecf24a265efea4a945936b733d5b48d04148c41ff9325531737532414eb9a57e699ec7b22ed7410df7cb701a2a2e8f6950853268cd2226d5725425283dee9af3dbe5df26c47ac2afbaa4157ef732b357e8b8baefadc6b4731d477b07be2162f8be0d77089d76463bdd9665c563c8fbf562383f150a477a2e0ae26a1de7673676453a17d5d1d2a63bd912bc16852f0984d44f1e40b0aa2a3df876c7229842d827cab22cd38e2795ef96bd249b45518298e76c3c8e0b7f70ef0f86c0d3b7c82d9a2223ab1db1f3dc360f2a62e8ecadba638ea8d9a0a11772d)))
(br 73
(pk 7 26 0x4f61f79f15edd68a71bcd7c255cf4dd1e3526cb46adcd7710b2070df20a2b9c6fe30758f19d97ba6baadf8c26b030bfdf17b4af0374680d162fb5d14d437c5d2ab4a3407aa0d7e31ab1c54c98ced51b5bdfb8e2b5c4be8a45058e8a8f5df79adc9a345acb2aa7bbf2be460bddc1f9b)
(pk 9 31 0x2c7ea08f4ee5741b906ddcec971a200e8a640f27569af364fc6b5956470c4eac536e417c5c0ff979992a937b03b2eb6c7aeb7ca7efbbcc7c3b02e7e3d7983ac5c17957cb890dcebdcc92a87caf4df79ab5ccc93250e566b1d4bc252fd10ea130f31cf760ccd0b1c81bc5cd53d2360251bdbcc66b934aac168bdb8e72cb7550749fc8b74bf118e358c76a0b51e88aaa45bb926be9417a073244a1ec5f0bfe4474582ac99ee2e6491c2d91746875263a22ec90ba1d5077c8f4543c9b06f331dbc8b8ec784d9254c4f8f4aa870ac17ea5ef9668e858f98b91c5afd38f4aef8870bc92aa9c6a9ee099aac278334be612db8eb21d04541cfc906a7b7ed1202be75fcac498ce12a2e06ea993a6f305d05be45b3da39d74e64c794eece47bddc62bf88bdbb5dd617915f2b7f945dae0f43915bdc6d228f1d89cdd2a5652957ccb7266384c5efe718ea452e9143de2cf627414df1369425a709ded941ef896ee4d7cb08e1fdfadbf)))))))
(br 111
(br 125
(pk 9 29 0xdd22edd695fd1e59af6fdd60339832be771c8bbe32aaa5162a939ddaf58bee22d8e316e97e556bd0d7b09bae2b29d7921559215d69ece28b3ad7dbafd65066097faab9efb9dfb30fe8dbf1da2b5e77185cbaf9da49be10dcaa8f5911de057cf32239c9030ef20efe438d45c0ad4cbfa0513178cc648531da7ee69017ed6a9d6ff922616357b331c779c77e8c4d2557ea1a0b8ddc264790e6c45dd97c64e90b3bc54195033855fa7b39c93250d14bb8223fb3d5065c5af3b92e55095d7ce32755ffcafd10c9c05df8788682454195fba20d6aef2e39d160f5f0a8bd737e41bf5ae770aaff18aae3327b33b8ef4b59f72fe68ac737f2f8b7166ea17a18f4801003817aa26c5a0c972f4e428feff000e831f1cb496b4d2f7fd0efb9ce82c94795e6b7fc1e1be771de54c3a8ba2d2ba59bee567691b3441b54fce6d711389aabd8c506d7916e720e437dd8b4bc75a6ffe938c8cbb266927325fcbb697309ca610d07ba452d5fb846495e4c6115e19a1f3b24199fb94bcd7cd699cc130b398780ca1b98210e70985aa7f41b1f5e059b9926b361cc1ad2f8c27339d7c97e9887055a0f052b75fd79f)
(br 160
(br 157
(pk 8 22 0xe59afa27dece2ff5ce53f399ae4f9c63abd7673e496eca39fbb59ff39c5e8623b8475bb6b719308fac72f9bb5a469305c5b90c5e70c5c0d08a7e73722389c9f2a390bc0b45ce1437df2c0cf3fe80a46a1bebf5af2f0c215aea0e05efb92393139862bead02a5eff993ce4c3f9573aa88ec5b25ab01029f62e4d8ec0bdb7fd17644e1272dc724c2ffd5db2da917393ed4733cd65bbb386e15311829a3b088eaf0aa8e8ba350ced176bd8f682d90c534d82c54623429bd8163b1db3b72356b3311eb43b76d7c578fe54eef248f84aa6b05a2e9b7f8be0b87887b42fee39fd11c14ff19bf5379a20eff2fb2d497dc660f0691cd7855683)
(br 164
(pk 6 17 0x19404e686bb56876c7189af0f1dc98edaff12bcbb69c922bf98b5ffda453b89f7e9c51edc8ac59df74e7069537dc226ac59baef17)
(br 178
(br 162
(pk 8 30 0x6e8c94a5fc9327ace3a7b695ed5a266e8653daf63b49175f399e459c8c41787b0df648edc94e764a5d3a9ceeb64a7502956deccf657107b311569f7d1cfab623fb9f751cde9aabd3fb1c5531e461b38f67dbb324e5d62aee91691b4ab44cbd897767923132774a7e340a5f4bb0b87fc9e71f7c9cb521df4daadd83d234df5885edd6527c651edc43e8d237252373956dcbbc0b0a5aa7f6a5d9fff49b2a99e31058eccb4685e67a38e77d2bae219ca2fddead2f72576fd2ee4620323a932cddecd1ac91be860df3f729f4866b17)
(pk 8 23 0x2282fb714fc505f6e1318a94a7fb34bcb33b15b9876ca59844fe1d9e89959df240d63916c76724f20fbb05de2f2494a736ea468755f48cad76faf0955fa8603eef2287929462be46aab9c5f196983eeebb2cdfb5273886b333d140df0aecee1d72557ebeec9cb2a5f72dd55072a6ed0a5e10ef482bf4e5bad60790dd6724f8b35da285e6ea1aa422fb82f3f1668e7675cf6eb2dcefad3028c847619ec3b3a1d69c49845828e99ebd82c3ee77d2958e18f93761323c502f3f82d15bafa0ba5e57f72ed6f49099cfdb21ab4173f13f698fb52fe8b673a1aedfa3e8df8b88e6173bc2e438fdb3ed05db9c83c731b7b7e23b25e1457dcb33b89f5eb5))
(pk 9 32 0x3983f472dc7d2f75b4dff7dd3f07d16f3aa0c3be7fb5fc089f7270753ff39d8fc759df23107769f81d6fd36476539a7e1408cb7116e8ef6793a9bbceb31672f02b74766fb5a0519157250c3c0ca3a46b7699fe335eaed5a9b62cbe568fbffdb3164197d3f5b93e20ff4111d97cb7fd22ddce5a445edb3eb1ed5e8ef588c4f90a445c8cc3f7717d58f5a6fb8830f045ccfe2f86b2276efdff4fc4517834be4317c3cfebf32fb3887ce7626e2e5cbf107aa273bb2f923bbee557eafe5e4564dd8fadd62ccbafb2567964d8aa22d322fdc115989f10edb66996e7c5814cda459b9047fe7dd6ebe1661f2f0becb3bcb8a9cb9f81e07a0ff47eb907a7e3b7fdddac4711f744cbe9be7340443bd0ba8838a20cc447ffaece87f4191d3f1acad2358aa43a96680b16cb651f725c4eda40cadda6e22ea2efed314e4c5bbaedfa272fb5))))
(br 164
(pk 6 22 0x106e2d20074294db5e8f3b8c7c58833166c1c63938ec835a47dd86439c5c068a4c41d0d047786406c91de50c5175f1cf3eb7)
(br 120
(pk 8 28 0x43a2e4948e4385bee3a6a31dbb539671ccf1575cbe1efb85b79a50a6bd8ead7f00e466598916c4cbbd9d7df37635948b9adaf2f91f9c2fbfb5eac3173a2c8b9dd072b19f7a3a45f2c986fc98222c0d0bc5065691f2e37aef23dcead1dbf139c57d0c4197caae4e28ad781a06738fcee459cb2e266b8b03d0e058f8eca511c5e9ec0330b562c1f9bdaf4f69b8ce8f5602f6f05a0dc50c7f37a2c6ae7cd2f5cbfefb8880b1d92e6a43d71e91d0439bd89f39cfaf099abf78be7c17dbdc5077dc8e3141e933e824364b49bcbe3a4773)
(br 180
(br 110
(pk 8 24 0x39c54d7e7d96bfd54f66bdbdf69cb3e47cb5e985a56a99f0aeb0fce75ed937e64878a8c90bf3faf19fcbc58e58b2cce3a35df1b36682989960606939af239676e861cafc3286598c4e6cd19df7139a906528d7170439af9bf489872abc4398bdaccaf6630e7d9a8f1bc5486d71df382b6e2ea053b373b55bc621debda51e1750b635e550667cdead4797c4c24b9fac327305e4ee237acc836918a5c7f96e6b2192eadcf9666b9de1db9bee22358672a59a3c87921520c14060b7dcd4e6cdbd1bd5a5f1331c3d86462d72a8cf25ec9c2ea1bd85a97f7b1a34a69f38bc3b730bab3efb9ae599fc583f6bcbebd13b4cb3359afdd4fc5f6f05ec5cbcdd71c8d032f61fe59af699bc06eb39950f7d)
(br 100
(pk 8 22 0xcf96e2ff5f19d654e31902ddb2d3f35ede20dca286277157d1fce37718e5f418efce75c543ea86f2a41df83fb36991d1e9f8f59a5f6599f20fac0b6de1f8777e46dd8eeb3234de5441b9c672399b7e599cdbc5b0ce8fd20587caae267c4c35d6d246b1ce5976589edaf9f6f3ef9a0ee4cec55cd371f67e20cc31e078aa1efc4199f0d2cda43f4fd7e33ba6b9f42a7dbf01655ac778deb34380cee1d8880a7d758ced55edc617954199f07d067fb344d3f39bee69dfe3da1bc35af20df7189cdc5d6cd5f083358ce16ec5f17dbf483bcfa1dc8f6050884dbc7631f3e37b923b5)
(pk 8 22 0x1e156dd8e432feb4ab2ecd1d9aabb1df7d8b0343bc177e2a9577ce6cd0f1fdaacd473fe1ed9722d7f8829d6b79c72ce2e45f8a05b07b2f3e1bd7c7e5d8bebf25d6617e35f4dd1ec54cb31ddb638c1d636fc291a0a3e05f1aeb451676e1f13e6a5f8f6fe15456e85c3f8adf9dcbfce5f9cf340a0fd7a55063f97a59e400e45a7b30a0c446a0c70afa2fcf82282e3c580f6b8ff2cd739fac0dc31c5e8a6b1da021edfc173f6b4d7cb5b9dcd7166ee82bb05c5981f1904ee80beeb7157eee8b707bee7dbc2f871d13859f1fe9dd05ce0b6e271e58b37d05f1a67d0630e2cb7bd99bf74533e2273724c5f0678e9)))
(br 205
(pk 7 25 0x2bc2bc631182d99a1e2bff57a9bb2e3a4308bea99f1ccabea7e14bf8d4dc5cc27339eccc9eb33e6215271cc137a7b17e9f8535930d4999fd54fd3deb8173597943baf10cb371b34febbe28a20cd716d27709b162a1607b253f158f)
(pk 9 26 0xeccd50cbee43da163381ba0ce721c69aa627668da903c830c94afdd70afda6b8d50631296089c552cf88784655a87a4adcd1302f6ef38237169156899aa2227fcea5054de737e4585e11d2845e9473cd513309aede469bcb36bc311b92148892ec72149cfab3604639eadecc158d7664b837098ee6be8c70cd240dc58d53b69a2e7287324a8830b21d0c1a19a2f7de4a15b6c3b356bf2223ffc2b4914b0417e2f3e3790ecb0b4f6033ba1b9c83a4d16e2650fd0f69c95ec971cbaec56f67046256e900e295acd1be47f7c26cd0077d0fb046287335f765ab43dce43e309ab4a8bd45cdc7f05473b0cb7d2a12ab5a548c4e18dd9c7713fbed1332b8fad7a3be66b2efeffebd76de7de29d67f150ea434dc3d7c5e8884e8609ceedb4dc00e5f7dd145b6d70a5f4787ebd8c59515370f03f2f8443f341fb5c59d999e333fdba97ab4a4eb992e40527433ae6e138aa1cef1bc86fd18cf61ec27d7916292562e3b37e9164da862bf9f73)))))))
(br 99
(br 122
(br 160
(pk 9 32 0x1149b5f0595a4fcd914f4a61e9321bc2976c32be1c93bd17fee135e99b2c86ea9bb830bb975591634269bbb22b5cace52e2396ee4345f02c98ea39ca76c29f50760c2245ddaf17fb3784a7fe790dc777a70beecbb981b0ee2b995e1dc2962ce23bd698adc8e401c80b5b54c2fb8884e70aded72560ca9959cff411cc21a563d0ea7f9f45d0f9166cee6381a76c6498c243ad5de709d81baa45c5bf7741911b148dd7af8927dce4a8ed3399d9490b067c22fa004732fbe8d6e4fd0f9cbee11137707abeac730a11e029b84ed6ed87e7d05399779d83fba39feb0605263a9517c2f9db90c9c2568653765af53a8ce4b9c27f1f12577819b9fce8088b1a2492eeb26a3202c70324edc0eb1a1b23553bb04f23f1a26a33905fc91542196593263a8c8b0a99dd6eb8760b7149929cb5d7a27d4fb9280a73059d8bd4909957c9c3910adca8ff45266c471d4be0b6991a767d175ac54c2f7c9f729d35c478ae73751aa13ff28ba14a53c9033aa143afe5eb541a59e400e27cc29b98f0732b9d6e8b11c1a720a7f8a69b98e36655f17c1a71dae2aca3b13c37eec0bf9c45ebfe832c95b849a91ddce1f05809fc73d619ab0ccf45d2683)
(br 90
(pk 8 32 0x56b23b43bee775ec3b0b6c5880e8629af6ec38e1baf60ab35acb82db747ca300764b54b28b7cbbe72d719b2cc2b731c73539ca6f8cc98fe1ebbace0c1d87501b98cdfa5d95309adf78f1bd1e10ced42c5a6f91c36b2fbb9e5738e79d78ab22033089b25df5b9ddc2059b0777afb87562ca72a0330b9d6ec935be95a6106b5ef97dc1aeb46d0e1285ea9bd0f7161d4cae16aa8d964580d925d)
(pk 9 33 0x1a5d6bce56efb9f5922b5f384de2abb228360dd471e403bf916825fd76a8179caaa722e4943963fbbefa5d20373c2eb80703701838bdabb7e88a19239f5913a2a13fdf6073872850c54f683951183a8ba4c2e9dea46a853289aa48085d4baecfbe13c7b456d6135f2231be1f72e8d9c21f54b2a5e174eb9833ab0fa1c4df776d0a416734bce71664b16cb6439ce93e7085ef0a5e0d22b9d1a54e61d87c185d02edb3bbd0eab44ce1378aee8be2b3e84c7dccc97217dcc3ede10ee795152e1f42b59925f32b9aa9966f8c0e6b56592b5e95e7f4f6a10c9da928723aa6358287ce811b566c823a886733fcbe549317d1c433aca3e98a5147f95adb37816ef1354de8314b983f5781c3a4042e98e4ac6f0b237eea141d8b6b2e8d72ef38d5655f2c9d15076742e765aabbf25ce5ded73706cacff238a9dcbd3bd940708a6e73c198021f62c32e1eb)))
(br 152
(pk 9 33 0x11d1a567d0bc5a61115b86bc565377a0528089221ee9c9013093d68654621a2af9e64dc6e7358477339823116444a7bd4529c3fd655ebd4522a3a9c8b5a04fd3d6b88d468622e6e22e65f2f4863b25c4ee7358c4b4ba17a7686e7b9fe5f71b2e5744c77a752cc7af92b49c5606e6979aedb388d4c3970c4b6eccb1fe0b9d8e32ed4089697a067facb99ad2fca00a1f91c0a5fcfa8d414dc3eb2dd658889dcc39d3b2edb1898ebb654bcd71e05a6d64d61f439a9dcb222efac4f30afb9ee831fe351eeeed54bc7a271df896877945f3131c5e8ccb4cb1499ff821ddd94ef34143b2db616a1ca61ff1b3b22de95319a8d1e9b91e5f0df43a3836ff228fc87d789bc3f66e6353decb84410cefa055198eff9c474e45cb1fd15baa7ad132e9151621b09c2224291d828b4b3003b8c06e62b4e11b3e801d6e61738f5df589cc17289d765f0d)
(br 162
(br 92
(pk 4 8 0x267b90daeeb7eaecfa6f)
(br 160
(pk 8 25 0xff23817190686e0f14199b883a1fe847ca53001edcdd50b09968ccabe30995ce8624af66be2850a9560265e20aa1b75fa40f5a457f3f595ee2197ccbce6afb8ec557d0fb54f746b2cee1b2bcc4cb18eb9464dc54f604628ce482f2288e5f2a8665bd9155e0ae20fd0a8c2fbe82af75a45653b2288f976e10e6c8ee232bc22623ebfb5edb1eee7267381bb1c45822fec91f6b41f0d21829748aa10467f82b5c4f1ac6b7507c6cfef9bb)
(pk 9 30 0x5ea6e193ebbea33fdce4008e91ae7518232b1d5ea1ec9c9651c72c27de3f286c6b7f17b429d64c10d92c887d537abdac4a82dae827f2985345cb0fa446266b96b40d3ad62d577c3621d6a3c28d72c3fba016d46299fca91ce4c28d64a3c295eb6c3ecb31162c897f289bbe65ade271639427f87e9b91d1e723afb8bd6a2c6b4e5cec9412858e6ad19851e45b75016f0a47e503ab215bc2c1fb6c9b3fa0b747fad4dc8ee231eb2f824f5a026ec57114d5b9619dd635113905650df21ab2a4a9bd1bc5eb50588bb3d764b9c45d1930fad7be5d07fbf87ef5d986f9950c67970854f3152b0322c78ff647f770d8cb368f3fa8c4c5331cbdfd56b84452b970ba3d7f80dfdcff0fac8c4f57c13f5bc4179d391659514118a736331fd59531740bd146654f436870feb2579ac0d0e0f8d83263bb82959cde8873d595f1d430492a17954433fe498e8208caf1742dee35854d7851a9d394780792ac11a6cde578cce1bb)))
(br 125
(pk 4 14 0x555b7dde680892270d9ca34aa33130eac9)
(br 112
(pk 9 23 0x8b9592dee2708a845b55384ee1197378f8341b3848f7a868707c00e5405dc516ad9b9ae720d26e6539539f2504625dfdc4882d3f73c88a86491cedb4ea5393e54cac4eff81eb88dfe4ae1352d0de6489f4bcff71180d0e6ae64e15eb0a933068fbd0d49fbe95059bd84ebca2f4abe5faca4353a941188635615ea6d1ed7b84bd39a3d3f391244fbf47a0b052b26dbd5f640d350e9695e391b424487b6148b2572e16e070b6291a6b9411b5965d6592f5cc9877946275b85fa0bd0ceb8a351be338866b2d1bc372c3d5b66b10025473e2265e8ea575363332596354ab2b889855c76ea0d7fdfb0ddf2725a77a6c6226c9784363989e08c2c3f4dc1a034fd1e72870edbe14827d1a1b2d65cb85a0ec56b44f64ab6e68f188ce8706be4c22618e5046724e22955387c4c0631139cb257ad42d185f28e1a8f8a7c59216930a6068f70997235c2c925edeaf5f)
(pk 9 32 0xd77acac2b74be1794afb8eadcd5bc7f20f5897a307d7cbdb6d52f97385e65435ecbacb8646f47b5d65c8ee723dd6e61927bdd0297b628de5321b915cceb7f7c968e61abd61728752a8730a37c2d1f14cacd46b6504a8bedd4dbe4559714c3e2d3ff7c47ab6023cac93b5bb039febd9ddcede4710dfce72a2997c9c11f05bcba2b071465d65b1c2d017abca5289216e49aca8232bc2b07058bfdf3be145fb6cc9eb3b904ba1f0bafe6229fcae364bbec886cd68d3f97c8d2ef11ae21977adf202958d77c4e39d941dc6e231a7328ce9b0f823174ff837d130750bda7dcca7f8be40a58354baca7c44a72eb8c11138a9fc2eae2f98d2cb591a7f4f6e3bd8e4a9b249164ab1c2188eba2967740ab395f40b34377ced4ef93ba1b80626f9dbb37302e554939d9af827732f683e537d3080d2765dd12eaf4522360c9b26de09dcc5a6a17509d8ef329f2eb2b5d7b02f7d7f17e291189e587b010ed88732731c5af92f8c72ac1911a02f3655890cceb7ad26ff4e1))))))
(br 95
(br 164
(pk 8 22 0x117043b77e3bdd20d4ea339a195bdf1310d4e27649968d7e47659ccab6416d6b7592cb5f98efe5689c5c4775ab4337bc51baf75f8b4feefa85d7aa26d4645563a5e1bec8a7ea90dc1c81cff1f9e4765ab5944ba091c81df6bbe0b6b4643b7f5f89c8662f29060cd9eb11cceec79c5652a6f91abe4c254c7b76138b9179d461100d4e51c5cd03fbe77c18cb56827153b96a2adb73907db404ed80d928ae6b3d675a198b2e97acb73aca1ba2e41bf8cd7e29af8ada198e91b06c95945b7)
(br 178
(pk 9 25 0x16b419051d0a26ff97ce6fec92a8ceec7d72d52a4ff9656ee859be9fd8e5dab17c0f73e3351d7955b6ec18f7c180cc25e85648fe26f76a31f547baf9019183c576e3b21b8c7bcfc7d777383db25cca707eeac6c99213dda02cb6ebfe2d5eddf8b8ad5197a4cedaa5560e28fe4caa47bb568c3641e5698f5272b75880a79c432f6a728e6093f10f2eea2e3fadc14bb56dd7de281457156e47645236a1257d1da46335e90caa473945d17cc05f6672fbbcdaaeb6e9fdc7920648a41a27bb45c277b11eb4adefb9d928273a2f941ea3ffcad2ec9c5176fa8aaa3f90f74a76e95add55451985e0cedbed45cb099fd7a1372d5589c779b9c868bab48bee8ff14bef7bf0ad4ba8437c7f2f5d9aad4ddaddf718a5176e9dfe322f39bbe60c955bab773ab0aaf307addcff6b1d963bea5822a8f78a6656be8fe2bbb31d1758afd6ec89c8e4b4bb918aafa56f7da80a2d51a5df75f82de6218b7b33e9abd639cb77f2917451feedc64c73db916ec556ea1b56f683)
(br 199
(pk 8 28 0x760a0caa7ad94eca7dd659ad2f2ccc718ef7699fee362c7d65fdc56b2da661eb40702d3a1ba6e63ab1f765f595bba81c599ef3fbf1ae856682e40eecdcc2d17ec25f9362dce7bf58ce149feffb221b607695154226cb003967941d9705dcc56f5a071cd1cc76eb35fc874fd155a97a8d236a98e7d238445a03199dce7830f7bf19954a97fd767bd6b745d6526e772cf227cb519ff4fd8ec5d92f4bdfb98eb2830b43d7354bf9e330ea7fcbad3439fc16bf9cfed1d68316b2a2a6e6b437561efd62d0ea0bb9d174519a1ba14af67e4befd7c2b8ae7413af8ddf64a2ec19f4c765b70ed4ecb20e2d9cf2b5f4c1dda2eca1db1ccb032dd9583d5185fd142d5f0d)
(pk 8 29 0x20e2c73bb592f9672e2cd5eef9974e21eea8c1372b2a38b8285fac69c991cb2fe5d3be62ca77cbede94fae7231111deb1fec44e3fc59e583602395f014457b4197b7e399feed37c110e6cb7feb655f89d0dc613bbe00776c36cd392f90676796bfcb997bb5a590056afb5abb06b8d7edda7610c256a1a6e5f7589826e69ba2eeb391d2f9769c837b976110e77796dd3e8d9e4891d68bf94a726efb5506dc3fb51d4fddb65395bb8cfabb5b65b8296afc4ec71bb975ebac8ea11bb464b95596446eb56d39d6be5b9332f7608bf97e41858a17ebb6a8df1cc9d92bd3bbad634f83))))
(br 91
(br 155
(pk 8 32 0x1979c514e74569ce1784ff358341e97b8c747c4eb4c0ede79aa9a5333cc01c6fd709a2aa6238a6919ad0754dde73eb240b2a9c243638542afb96fce406770df9a133797a6f1d4aa873ad304e2952fd370b8cdbd43cd8ce19d9a8e1d638168a13819c35a384cc1dcd3798e0bab5dc2a2209411dde704fde8b4548eb2ad13aa4aa65638cdc816c8be4c716916c4e06a70bc570e1aed2b416033ba6d46721118b25df3789cfc3fab4b376dce33594ddaa63dfb34bfcad409957f4eafd2fd0c56957fc3ef346be4af5390c8fc63ee68752cc6449b513ee74db4aa30880cef17)
(br 92
(pk 6 16 0x3780c75106973bee4ee0f6f97d1da37de609e196bdf86fac8b3bd46b1c59c5b0b3069f6ff741be664c0dc5b9c67)
(br 160
(br 113
(pk 6 12 0x276e9064efe2ef933faffa059b62c760ca7f4e3e49b743abb4aa1c93ca7eb29bafefb4143276c5)
(br 121
(pk 7 25 0x1d9a9060bc7b150aacc11877be270c89ed705c199574a553ab7513be411178674b83d8573eed34a0dd96fa3ee2c0df53fa525c54aa274587dd2ea82f1ce7f9f287ddc8aa5eff87d526a4ec41dbb55e1502f1976946338e4d7be9fafcaf7d2a89dce3d32e5e48551dca695cc68c5be9a9660b8651b2300ddcbb923709ae7d7f)
(pk 9 23 0xcfcd88bb177e3f8d5ce7cb35ecaa6ed19a53b1ff5cd2b9d73caf3bbac4efa8e7e8af0af3823649c27f106657d13ce5973847e776b955f79ed7a0f5f1cb175b37594a7dfba5769db9b9bb421ae51520c2afa249f34f8d634ee7087d2a3bc7f2733f8b0acdf1d3e675316e146c5c2b927fd7e598aaf43e19079dc1738646a70178df7d139fc41d896d9d0efe83dcdcee70a467cd38ee6b088e87580a359392e4ed230f959ac4e2a1f73e6cc72be0bfe47d3a7f384ee51d3923fd3749f0ea32ed266940ff54641d73795da8bb5c9832866e82619cadd35b9dd691b5dda6ab9e557d3f5017f11f2c70995da2a697548613394b93672d70790c3aa2314cd2a070a75b2a8534375e83dd7967f5f3163b4992f473d9d7c974fcfe7d75d384ce71067dca6b35dce754eed3356224ea83bcbc37035aa1e20daa33b2e5545daeff9ac69950ce105d4e1c5883cba38a1ad7e41a8467c59942f67dd9a854e556bbebf4539d6517e159a652f87e0b35917d9cec2ffb38f93316079356407e445a02ee73b4a9b5b6a97eb2a0c7707b7d53cdcddd7768befd7084e33bbee709ff5fc137f2c4ab7474e146a9c6720e2e53ab6193fa18fa62153e9ff27ed)))
(br 116
(pk 4 8 0x5fbe906c5a6e4719d1a43)
(br 114
(pk 6 21 0x21c53b5644e6a03cb1379ac7299a37d3f759bc7aad32a5d521d4aa6a33b5486f373a9c28c4777f)
(pk 9 31 0x1bfad017663389e5579a85cea733d1acf89c62ad21b160de970d564741e117dd46de4c26546b155984f75ce317d1df7d67d0cdd3399f5fb5ecd418871a3513c581de54976950dca99257d185c9ce5ecde0b7c9c03834d4971afda17520df73e3ea398b8d02e025885466284e6ec5431f516b6058697accdbf77c1199a836f33e2275c52fc4581be9564abea02b126147da59bad9a3a5f5f8de6762cb34634ac7758799a066979df51ab16ab5f42057589eb4432fdf514be3ea38d6b62193cc59395bbd10caaa15ec4f59d71f7ac7d2662c0c0bf744fab9670e522a1c997e7ee88d8b8b13e1ecbf679a5ecc1c7cb1b5a62e8c8dbd9d62f316eb7d2190175d48e58e2f57ccb7ed505c87df17f1554bf457c85e875246627ab5bbae0ab96ff2c7dc571a4c54aad731c86772718b8d3e9dc74e3d3b9c56eb5ee480cab5553e0ffbe80b16436491775522799304ddad20c6b9c564e033b99c151bfee031d73c8de41b17ece332655b138404ebdbf8d3ebacee87263eed48c1dc1a0f7dd9f155ec497fd1a826a4c9c2f6a84ec72abcdce4719ddf457f))))))
(br 101
(pk 0 0 0x0)
(br 67
(pk 7 27 0x7e8ba866ec2276a0b741714791b1263b55e13c5c76e948d4779e0c53e51dd84a57b4a1376bcc8f836ee73c392debfe5edda291f0675abc26cf7cf1464cba310ed268abb51bf6848a8609c9a8dae57a9da64362d14e645cba3c223b20cbef72299d0177d9f7f)
(br 85
(pk 5 21 0x67c1e3a9f9c241b8d4e6bcb4c2a1ad6eaecd5fdcec92ec9b2995eea3)
(br 151
(pk 8 26 0x1f5dfad6f2ecab9c06f4e5dd92ee7b6485eb7e573bb483b8427bcd51bea09c257bcd927b801c88dce7fb742251bb5cc0fe309bd3af5cf1632ab26fa46922852c0ef33fc8ea4b9a6eedb9c32c95f1da70a0edd3e8ba6f2b2fea8e11cdef9f3acde2b7167690667d15eea98f77671eec771bb35d87d568a735e97d76b2eb3df25230756f10fb371bccf72ee4621858145e9bad41dfa80a84c20f29cc72eb7483924e174f77f87d37d6b75d9ac8341683a08aa8dfabb6b73bf84d8662a9c5d1539850abdcff4f6cfbbe5f41dc8e68d1d5eccf6545dfa0c8437367d7aa11ca0eb54675e2c3617be915c215b990673ba19fda3ef6cd339f39a53fa9fb309efadf49c1a3ad95ded64e945339af9070b862e2f5bdcc72d)
(pk 8 29 0x9b0595d41052bda9d922d3b9f5ce2ea9f00a7254eed3e4bbd7eb2fd77171bbd7147d3addaa5266b87beac82e4d365f974254f7d686e66b990c26ed53af65df184ff5177983719d016a8cd5fde9253987c1779b2e648caedbaeb471857e9b186280cee1b356699ae62fc989dc2e765c22f37b8c280e7ba9c3f417eac44570e6b03835a6cbb8c226f4373b8ba4779d181e76e95df35c3571bfe5422dd821782d9c26e8a6ed165f45308964ba7b9db4e078929dabfbd069847dd7208669c993f352c9add82dcd9cc5e950ba80dff1d2004ee730e7b5dbc823b47538e6a7745d47622fdf40524e1cf51b8d01bd9766aef9ee33af68babc785fa55385f2d7bf53ac4ed3761d0c150c9a954faa737df83c4012fe87cca70c9a9bc8012fc6c19bd90394f76827351c5ad))))))))))
(br 151
(br 156
(br 125
(pk 7 21 0x29f2fc55fe053f84b76638bac72b20ce731dfd762a9b846885474b4575d865db22f2ec1876e6306f5bba308f7e362fcec5c2a6c7cf9c6b51466a0ccc51715e82ddb3eaf106330a859b)
(br 155
(pk 7 29 0xed7d0cadd64d334c3aae4efb4fa7f86c62195095eefaa5c5ba63a286fdaca6e3fdcc9b3fc7515df175047cbb0cab454284e9066c47d9dba514cc0d4d968ad3fb7df8d23a2d13eed7e7ff51fdc432b2bfcd)
(br 120
(pk 8 31 0x5e91552837398654c56b7c84bfe2716bc2ae05bf05c438b91a3275d165d7c3f22dba730a2ff3a784495d6f21cd6f91de36de101868d27f37c545ddf13b9e9ca2785bc1ac703a20e1c77e953835bab746636c4f079fde10cb2f057f640b10c4af6311eb0c8e1fa5e735f8b5a6b6c06ff95834d275df0cb8a1eb44545dcea2831134845d383e83a42d2988bcd34be9dfdd22dedce7406ed0adbcff198b5eae74d84add06883a39f)
(br 160
(pk 9 28 0x1ac7646af8569dd6316b906fd054bc245b95710895c0af3b4c8dc33faf8cce7147d0d034aeef8486dd673dd28df8abae30cad3944c4576efe94473d11d8551bd4ddfdcf81abf1fab03b8d0d768e21b170fa41856946db2e768648eb7349da2acd05a9ce7cb9167f5f76c3f17dfed73b455f687c8e1951a923dd27fbb61fbbe36cfe1a34a0ff441b9cc4515fe223476bfe7fd21280afbf5c43f4bdaecbd6857055f8b88aedbf3a218a8d2be0d2a7f5df089ad7a41bb43b46dfe18a2d2322ab5edae7f17df47da30ec543ea32b20d7a83b2e117ed69fa8df545d9f9b19fa22aa16381d52e969110e8c43298cc322b50cafc5a51a50e88ed65d9f6955b37c418eb34333663b0c4292b8edd27422a35fb2e3310e6e28bdd225054ed5f0d2b47e1d714287857d25f31bb08d41be8e81ee376f55092ef97e95d36a33b54ecf1547f5117c3df576a765cae07eb5da3b547f52f0acab982fd6be9db4f94e548eca95d6efd2cd9f0cbd5cecd6ecd976ada304b1d1727)
(pk 8 30 0xfb0fc557a41711aaa2a0aedba73563997d0cbfbd2fc56ef3d544068bacde17c81e8576d370587c5313af5056ecbafd3f107844ed30f3e33107fb43f5ebad9ade7e977c68c13773273b61b8487f096f524d69bb3e1910ce9075abf239841eb7b207acb1c3aaf1f6dd3fefd4f0e1d857af8cf8a0ecf83d0a43f3786c341f275cd6db9d054e117e8543a8c3f0686cff1990676b756e28f1d2cf98e0f311bc697aa8d971983628277f6384ac5df5ef15ba2eae9b)))))
(br 162
(br 125
(pk 9 34 0xed975833e2c31d7edd8af75dec4bb8b90afbb3663d4af6474e5fa0b9eb7b0c87938eaa859f25e8cbb325ae86fa7b05c6629bb6adaf6c58ef66721fc5c25faf8ceb2cc5e6cbb459767092f04b6c0bc433df1d7fa45fd5376abbe9b5ed93e628d04aa859f0f28d4dc976aaa57b4db8f743850caf649e58b1ffe6550a8567d5b0f21975a35c7869b5eddf3d60a8d377125dab6e15c336e1e4ece12a8ca30553aa87f7757b869b92ed521af65be4947c79cb2713363904665d092a36ebcd7a446bd95536086bddbc6a7b0ca3d4636cb7787753b3bccfb7f416e154f985db595779a6fae7b4b1a1951a3d9cfdd2366fd58b0add8ab7e7e8b2fff547a8d3dab62995d7b41d76edb848f51864494b8aed5a10a81786739f26d1663e51367f79becc356e2ed95398aad1ba662a726351505c47156552315ea936ff11a877a198e5aab6c2a0b244fcac588ae4e9368f19ab4af43b16fe218172505fa17a1cc2ca8aedaf6fcca7e936febf19568a657a1c7fbece936adcfb176e0cef576458a6cfa3d92838ffcabf70d1114e1a2eb1b)
(br 120
(br 111
(pk 8 31 0xfcca6107790df6e5ece6b452ac6af5aa7f5f8537b7500bbbd5ec96d98acf48eedaf59102dac66137d5e67d5dde9b388f16d2c912079de0798877f15f17e1e1ffeda554de3e2ef3bc9439fb5fb2b3e6f574c339cf5c358bad7c9769414564bbe37eeb897ff67ffb8bffb414f6edb541964b34cf417381f7efe7f8ec384373cecad2a0ebdaa4aef66058528a82b6d4fb25c4976eafdd62fc39d736c58ac7c87bd32f6c3f691d36c56874db92b1636c442badeee137070fcdf7ae1)
(br 116
(pk 5 16 0x577f5f7ddba6f5e916f976d95ce7fac9f5df39)
(br 189
(pk 6 26 0xc5045318af8ef20f6c3f05b0934b917cb55c57fdc5f195e90444ecfd47392331da1767c1efb38469dd05d07694feb17dbd5f7384ae1f1d4d95592de75dec5f7dc66bd619c2fbe2bf)
(pk 9 33 0x201c5f7f17f0c3f65c22fb56c17798cc7265c321ac5aa73952ed6b8ed3e91dce77826b0fb24a910fa187694f2ebe548f990dd36acd6be1492b75070fa6c8f0e2f890e50ce9f40b2d98e7ee437055653fe60c2ae140b62f365d0743f6c2fab87b338d03be03b22875f2231246b9ed9719a5b33eeed208f8ea5c055f0954fbf98617000e144473f7a48275b92bbd13df58ff6586c90297b17283eeb5ef98f3529d7d9dcd53f82edd405a564b0dceaa067a417f312fd6b2f50fc19e90bfbb79779d6ca75cd8a6de808775d73b246261b9238cda45a50cb3e9bdec3fc511b058ba12c72e7d5ec8e11618fe75f7c4f307dbc578acbb843cf4b79f4aa2d5edc58e2fa1d8632afa7b56d8b41ddabd2b7d9c2bdacdf8fa051da0b84aece7f2b37bac80cf670e92a8de88c6fd7455d29d6d232393ee29865e670b5d40386e6ccb9d9c3f07a6d9a9ece16ba838e6027f67d7f7b188178d68576ebcdea550f9d391691df720b76021784af4c59b617fb6fabf1f43d7b710897bfb64b3e7087fdf))))
(br 160
(br 111
(pk 9 29 0xb64429c8c44faf8e5db0fc66d55fa38aedccb245c45653067746db488796f5a63b4b0e35cec96eaefa9f3ba467f02d0c3e9b05fc46652bdd30d5d3e7986e443bb39cae99b779d028cc5304559e15f103d48e66c73a4ee7847c30f9fb354aabe8eb17aa4571ac93bcb764959cfdc058be2e21954c3dd2b48d76679fff4cac72a2b2fa2e2f8585339c76140dd9add41c1b7868e6132b1cb1eb56b9028ecff9bcf9fa2f8beff1ca398e1b19b8ab0595d4296a99f3b76da43f5e87c5f1d879dc755e0282c763bd0776c3f6e8e9fcee2f75af6650f31da5763e989863a61e5189cefaa945d2332aaab6dc0fe26b8e98628ac36caca83c446391b867f1daa52357852c6844620b7b3adda5943d8e73ea945cef4f874e42b94620f9bb6c34a722989f5f691568e4c5ba5bf10f1d31da5878b)
(br 157
(pk 0 0 0x0)
(br 189
(pk 6 26 0x1972954a9fda56bb3749bfee071ea6cc0e3663e907796f5a50ebb9a55e65e7015e14d892a3d2eb0dbbe57af42ead29dc0ddbafa1db866665bd9a78b3421ddaf5fc3f5f83d17)
(pk 9 32 0x15d7d1773b246d9533bbc27d42977ced3091d3d8c586fb536a37eaf6e4cd26dce12f9a1de7607ddfd68bb16be299172275cdc9b1f07fbebdb747d3b30a92ef9ebf54dd7b32f1571ff2e2b8891c34ae3eaa361801d7b7daad8ae44bb9c3eed17cfe66148b0fddb03eaf9d9fa99a747df93b3fd2ac54d89f951715d46975091afe6e88d2bebce2999ee2ef8c5936e09bcabe54bbcec00147711be477997c22f89028ab88fee607711f2dedb3b95e2b8157c1715cbe762fb2b926fc2390b0add994e724ca6d95e1accf16508d8c3ca0b95e4bb9d3d86e023983b8c51e12b7a0ce8d17c0b6669b157395760bb9c493b87c8d3e8fb94ebb4ef8f54de53b4289e77a33eaec86d75e85e00141c62557ddba0fe49fcfca477855ce2ee0072a6578f4663b7daac1d8d05d429ed46e741c6251e4bf89ed95461b0519c76a2e6cecf0c2a6619ab5e943eabb3ffe80acb1a56bb41dc5fa80d68e55a572bd8b30d7aac76ed86c4748fd16e15eb1e87dc4286c9ee14c522d973932bb5df1db8b76d7c53bf2b536c7))))
(br 113
(pk 7 25 0x446fa1558b90dacb163a125510ced1e1576568738748fbae8fba50befa62518262cfbe6468a8aef40a8b1e8bf6e0cd9429088af481f973878962bf454f6d765c320f713b46f3e9dac5b2e259f4179b8c627777cff072fd7bf618ba3a47abf2b715da2ed7316aa1910c3cc3310af1b3e919da7728f7df67f0b)
(br 110
(br 111
(pk 8 28 0x31c63ab0df024427e4a0b4864d721b9c4f33f5213c195f8d6958e1832767868d3391a03de1bed4db90fc555b4989fa15f67a50c9557b09ee3a0b48fd6fdd4d91a628b0d2af9bb7e25363a3108824ab4ea8e3b3e88c72d297159d9bad7da4defa2af104fcf9a56f838befd0c47206e2bdbf0dc7355543261e95e16491758c5caf1987b2b0c8470d3730ccec915f3a9261b1c5f554d9016948bfa865baeaf667e9bd11a0b8834a2f5fecc5fcf8c5f40c503af6ade10f6446d282fa1b545e1e6f4156ce7919f753b327954321bf1a18af613f24d55531d6e45f752dd92f5e741714b9863946b9d7caa21fabadba4463143b8a3f4853f41bf097b1e4597b364db7beecfb8446f8417af8ea0b8b4845878b)
(pk 9 29 0x75c79f4e57a2f69b3c81bb1613d6e32cbaf952ed3d66cf5d22a31f684e119cf5fafbf5f7799d9d36a36f1bc0dd370e79da1fb556f73c0bfd55b62caec9799c27d3b501338af3d8cc331c03a34d2b7ab6767f56a8922193de60cbe9c2a1c302880fadbded071d78646badad491986d7ea10c9477b41d1e9b4df741902e197ec4595f7ea8d8b41c222bb78579b23864ed1984a1c0be34fa645e1432bc5576bf4257c2aeb1115f1675c785006873da5eca65893dafb922dd8e51a0b1da1c00e8386caf090c84f8230ca8d6416c0162d6d8495ed6115651a2c57092bc572988d39f09d857d522c2432473ffee8f19876be75c38aeaef4c595e8ac5af82caa447d64038ae5317b4ecefd0c4cdbacb8648e115ea0e8f099b8620f55ca8ec768bf1ae4576f0a77a0578a4cd7a3957237d457f58a529a843b09519cb7850e5d6154612337da473fd64531891aa57d1c914aabc31fbce05727e82e18ae4f3e5fb623b02a8caf7da9bb9e1cc3f33165de8f39c3cb8557799ce9914d8edc461114c677eac50e4b91c572acbbed18bd5ba33525c3a422f5fa9f58619e21aebfc29f5369ecad7ec7))
(pk 9 35 0xa0162950a8339a435eb5efd0723b1630b93ed0fa25e8888fa546cb814fa7faf2ae1ff7e1fd0d5d8e16f9a3bd4905b8c9e4abcc32d50faf576d2663fda684bb19d90a98e5f05c3ee7713ef5add1e1ec365ffdb0c5163a1a080b1e7f91d37ba4788a8c515fd23fb34cc17b0c4f7231f2e34b1cbeaeade615a10920f2bbed3db2e17d5f48ae667ab48acacd9d672d232690553ea13b3b7466fe0cca9b66074dff3389fe8e282344f0d9febdfb3eefc6dbc27710d7c5f0fa25723d7a0badcbf05581dff69dd582e12a96a947ec11ac7486395a379a84a62fbeeaf0a52ab03bc208d9ab769487e718ff76a82e7677b2899bccfe2885199551852776886cae3382af3e14dc204f84aebee037999eb761b8cc76f374dee4af0add0dd972fb0dda2f8548911b64bb3ebc9cab3b4e119976a36f710a8c8aff55fadc26ce483f37bce2efd))))))
(br 177
(br 111
(br 157
(pk 8 23 0xc46f02ab15a2ee2330b229ba3ca8bc2ab125cca76e7415e406fb2195f922bcbcaab981eed81796bed76c168d12827301e2c65568f39fe8578564b9c5ed2b4f6bed0760b7a96f66ed9bc069b9566d0e1ce53f8d9a086b2ffcef0cb7c953e12a7b5cf39c65fa46819d986632e4ece1c5506e2c0b1e317d98ed0a48fd74de87f50a963fac91da1c1a0dcb764b54c4cb5a37f18768528714c62e7010141b6f4122d6e366add67309462ed8878b0b66d0fdf1ac30dc897abfe91b22f0b55f7649fc9739bb697968f456de825d)
(br 171
(pk 7 30 0x5cf694e7011b8ead1ac89ce763d5aa86b334a971581b4e50562a861edffbf12812ac34caaf2db6abacfafe2a80cba2b9b0295d7e954e38db7d82a18aa08cec88ec6d9ddcefb13cae9fa24cb6db88daa55c348c557f25dae5df15a4557d3a61dd85535dca74c3c91392e1f80859e9476d28095ed73bf1916d9408cae9d7dc3e3b73)
(pk 9 29 0xc94117594068771a5e9b72b70e5590716870691b2d9b8e94392d3ba1c5d808adb7299e175c7992175cfd85d3a17749a5cc2b3165d01bc7bb6fffd827f163d35969f63b669c8eb4b8d3743cd8ac3a5d2985b942d2c46a482d58af24564fbb629bee73158f8ab948e3b7e1443b97d9168f4296ba9b1d0ee96539e5c15a35623bb7ca91b55c6335d9fce61ded8e60610d95fa67aa56e822984f8befc3e877aaa51a809cf287d9a8a4e7843ca3b7e87dc46cd4577edca50bae188bc5fa197aadc0c43e30edd8ac46e1e541275e827f29cc48434ba5e6177c4e0f5eadc25aab6c6dbf851c4e988862a85e3bca7da25025d77e43ed8c5013b3e4a6c561a1ccac0dce71c8786e615d89d7a9b0f848ac3749a4d28e3307afc22f347d3ad20b1d81b8cc6da2e1f07853482d9a18dbc2902f6c1e6a4b72dca7362b0bd53d6348bcc8df84fe1955db019e10b25e76ebca5a4695b341e7f34cd8ec795)))
(br 113
(pk 9 27 0x8ac59cbea296a6d0e4556e37da80916ef6a08c51e29b0ce63f5fd15d66180383b768a0314d3767d1ff61be82fb536711a6ad8b7db221de21f6685a8b3179f5f95206ed6fe62e6e16b97d1910fbeebf2b01bf915ac434598b1dc330e1d9f2e8506291b3e277ff3068019f5ce1b8bafb38b095e12efe618f5e83c2ee7d3d8243453b21c6ce1a0b3eedafddf139c8a62d0b9c47d3b428ebed5906a3d9f40462b121a0bcc8bca2fd14654ec32025b6e2c87d7a8a57a9f79b9afd36298eb2addbc62dda09caa185d0198bfba9f4df151da6c275661e58f0871f71a1501c31ea9f25d37cee5d2bab165cac54e874271502895e51475cd1187594c5fd8bbc43aca1f5baf4e30158b8c4e2b2ad62b090d0531dc57892ebb4e6459adae563b4abf45490c1a57b0ca6fa0bd4e2f68a9d1c943a5d7695d9b03a5d7695e80aa452f1f55d2b0a549f48f2cd8b46a5e56864589d867dae61d8095d58e501727550a9da437275ea037609d1a14ad9706bf9863a2732bb47312892808ed2e8edc5db632ddb17c4b4392c4e874bafb850fb7e9)
(br 157
(pk 0 0 0x0)
(br 99
(br 160
(pk 9 30 0xeb2cdf62ac478636edad4e27cbce4ab9cc17b55d155c32b77256aa2310f0c447c4622dd656e626fd42f27c21dd91afa74cb62356ec667faf5fcbb0b936cb522ba72a0eb98ecaebb61295e9b06b549b0a7a2b7711b179c469530cfa3e82aad5e36282ef910ea5ce05212924a11b33fac4eea7c1ae727329f6bc2d713c66574f527c7acbaf22739bb50be417156a48b3b37f73c046489fcad7391d15abdc466275b2b9c974da9ff4a7329ce3b8aa73b87df50129f0c3357bf4a131b6c53c52e85777c584e8d229142cd9f69a73633e526da6ae73739e1578bbd1f95f415caeb2bc16ffa9f3289a49d665df76ae519dce5d048f5790192e658ffd35c09f08bb954ea487c7abbc5824762a1be7d46b29d15c36f16c96a89c75f7405dc54975361d2495eedbbda454bbf592330bbb41d13e54ae2ea2f1)
(pk 9 36 0x43a9f3fd5cee36dff096b877be85e55738fad6757a272e843eb4b8ed1f0760ab7ddc63b5d83bd04867a9f7e4768f577c3949574aa2bddb9cebee46acc823a768cdf69cb16e73b0b27ae725d3675f719d8826f4e72704298a2ebed3ad32b437199c900f86447970e8aefca1caa59bc2bd7dcac15cf29861dc5af43e1d56e37dc76bb7f1498a87093bbeeb17191716bc95d13d7ab71d8c5774e65c90757789f2cd7905c543bed0554b8dceb21f3918bee3b0f4755fd98613995170dcdaa26e755c619d1391f62403a021dbb6b3278c8a73bc9861447e5768fb6e39f11996f4ca24a9c6457d993764c97779730ea342553e3d7dc762aeb5e57627769ac2e15e28485dca1a3915577aef2966e377ce6de2b81a47e59ba6c7713974acfb8b32a0a794e686eb6cae3c291e76786fb536cb82efe7a8ee5db10ae3b734c8ed39de81a2a052efd8c3574dc3e82c52b2e814a9fc7dfb1f788dc6ef9d0bb33858ca54761b92e4dbeb2208c997182985b9992ae0d3905dbc4373b4160077dabd37a1f29d665c32cdf67f7119f4e85d0d1382ee36b01b92566b595bbeef20628566e705cfebb718241ef2bcd763a4ba6e3ff43aeb455e89c54c5e50eddf1))
(pk 9 30 0xbf15dc8e4ea854e76bec2bf5aa44ba8091a5338eba6532f395bed1e1748d25d367dcafbf571695c4e2adae9186543ea8705bd6754e710074dbec665511bd65d479da86f30a39fb41a7a86971661e680d6282e7798c95986d53b634c329986694aabe53cc920cd3b8beedc4322dafc068f2ffb6e3d6c58cd972bb9880b5426fb3f53b72f5bcc1b9214cedf585c69105b1bd98acd224b9578816cce849750cc31740ce368023eb6790aee1c8c8d191ae84a1a7c3f3d4fbb39d9cd887921da75f72073b3571e10cae350e0016a903b8a94c3b70a0d0958b7987116bf50d4fb24bf560350a3de617ed7f0e8744910e42c5b38e122ba514c252235e87baee51c7f30fa6fd4edaed5cece69725aaa105ccae6777dcbb32aec16bdc33b38a69b589cc80706af2f31595c97c90f6d5509da6485c0dbc11a1bfeb95ce700e695f5237da9cd2c04ecdda40387b6a8927fb7174e601e496e1776e7b)))))
(br 155
(pk 7 25 0x3f938867455da1f3ba8cad4e679e13b552fa3b62874baf306f2d6851fd818eab8ffa44bcbbfa509f75420ebb58e64a9ced70807d5b5dc621bb3a9d05fd6e83d6b745d7ea2b24e1738a67fb2df812bcab15413fdcec9654dbbf9f0a3d27f15799255b9fe2ea87ed9ff50a37f5fc5cd)
(br 120
(pk 8 24 0x56a189fe422a91276a02fe0fbbaf47f036ab9c3b95f7349670d016a8a6e76570b24050f9d65c4e97beecf98609e756031fc4f5a7769a2690185565efce16480ceed3477476a9e08748603f528888eb66c35b3ebd5edea1f87df5f738684bd03fa4edb2fb849c2b16451766bed5c573ec70eba9ec037327b575ecd2a5c32bc70e4963362fcebe827eed2bccac43f55150c5)
(pk 9 32 0x1f7773ed57ddf61faf5760f41ceea1591cf9f3c39a1f9f7927689eeb6caf5cc1dab8a1761579c928e2bfefd45d5c03f32ec5505e16eb3e0f40750a2e7f84ac8682ab2ad9f612f45745a379a2efb84cd87c570bd3b1e6ae061150e4e965ccf4bc25177ea8ab5c26b1c6fbee8fe8682f3595ddf87f77cbfd2d1b70fe53e7f0db14d36252184fee8e72f4427eec5981ab15d95199a3e01f99dda4e1638e80235bbe95e14743bbd4ba94ba45702d6b557b54b5cfac95bbb5ceb1096946b2c57795e562ae70a1269f97e8cf0df766afcbf0e8c3d291b01615ece7ea7670ef03807ae939e4464b8ebb109fa53dafce6ed34d098676d187deb9b264a32bbd0ed68ed5fddbef143ac71dabf3ccec76afd9719a6cdb7dd2f1d31dc202e1e7c430575c70f606e432bd6802141a33cf9fbd9bc3ae8dd17b4af0e5c3b7dd1a7d7122f0bfc1deba0d39808d607864466ebc283827f874a039ec7deb30f484a13fd45f857f70c970f683a02446129559f75bd58424ea8142ef43784492e05599119d9d2ea71d05599f3b01b1c73b3e150597697eeea09e6a8563cd83b7870cc770876430187ebd385cce725e5680e1954e682d27d2bd36768e5))))))
(br 155
(br 156
(br 122
(pk 8 23 0x1f21aefaf605d39ccc6bf16f627377ce934116e4fac7df515c386c8d4721aec09bf8f6192641e06ebda1da646faa023085ce6378d90e67147d3386f8bce2b0efda038dfd60b8bdfbbc9a764bc8db748d0d199790db9914fbce15bf86caedd318ba26bb18853f93e93874ff5e8cdce2a5ba4d2bb2b835641ebf2dc98fb9a33439a57e32e7416380d39846f29ba5e4598c8ee74d8b50e3abf6d)
(pk 9 27 0xdcc15d230bb606b683dfe339ee121fef0f2554de9799fb2e2f7489b9fd88a75a83a262a0fbb349751713dfa4e80ea330d684be95cbb0f0948e052982efe0f2da1dcb8adbb7338f6da60689b1ec91735453f998f71149d2d348bbe27305cdabcd96329de1093fddaf5620a27b23ffea0b2e8b99e0f076ec995a5d3dcc711c36dacd2c99b9e6c09e13bfe945fb33d17125a531cd504335fe8c984db5bc1980ac66fa3133ac24d4e8ff9a135e547148d710293676959a6789cfe86712d1fdef77eaef827756e20b7a2835f61f5c5fc2a1cfb476ba0f7aa6e63739426fb71fce315fae701efe07b7bc03af7d6717581ba2c8b6e07dfa778cfb718b9c70e37dd93024983dfa4305b9c8f6482474524a0b84a192b69ce687716ba0f7aa6e63738d88abb06936bab243331f61691b55761b1991c868b96fce82f70ccdec701e8e9b9bc16b9e8a45d150e4c3b76e2d56dbf))
(br 171
(br 122
(pk 8 26 0x22d5b4ebb2689bae8099f4f77b059fc98061a3a4cb4d7ed773db90c2515b040da72c57e1be33ae7a026ee94252197e55699db764b9e2815a64caf2735eab94f89aca7d66b25a51d5fdbaec8612b5eb63fea99f630989d7e556384c0f72d731fbe669fc1726a02ef8fb7eca9b13b5486019ddce5fc5405abd6d733ec7ea5e80c5eab7f739c9dc7f80b745674ca43726562aad05eb0aef6dd6576795bd6c6b6a89d7a9926c2e13999cc1fe2bedaa31abab5779f5fa64895baac9ac8de456db8cc37480f25c6b08b1bad2f097fc9931da6ac119fe128f93acd39ab8340f6aeb4fb4d00caca824766cc9ca1d3fd88c20d095ced33fd94c777efdb4bd2fd379ae1)
(br 186
(pk 0 0 0x0)
(br 157
(pk 8 29 0x3181a6d0241ada19dbaf62ddb7cc1779260071341a3309cfc235081e7f538fe9b2b79b4d92db460ce1ed2306bad460bbc9e75b395ecd7a7ad2f3aa19d0c5d15c11d66d277609ab1500d6e0b51bfa0a6c2b1769955cec95d8ba3ffa850adac9b57a649f89f2b6f22e90d049a153ec362f7e15df90d460ac71e636dd3fc660d8677eeb77d0704d6a5ecd51bd5ba0a827f8abf92f733ed5a248cd6ef951a0b9d76ac1bd506d8e2b5bb96a53d6a8c353672e766979bb2b7acff698fe66730fe4ef645d4a9795b045d15a184a28eb57919ce537bad515fa9422ea2ebff331bbe63be84d7e57a0206eb1569b4860dfae5)
(pk 9 30 0x6c945d26d65193764e5dd38c2e45d0db77171b7f7eda548dce82f377dbab703417c5cd70184e822a735697554892f92f31734afc6fdd87fbf3a6b974538a7d848b7cf7adfa46e7673d73da546330df8a2bdd09edde639e52614ca77f69bcc6777d96fc277b04c1d36365db4859aee625c4433a4aa35b82e9ab4d62fb3f629ad797f51af657a6ce717058b601d6fe6ebbf69654309d6c384981853458269735a1d06a749b2515ea36c533919d7913ddaa517098284fd66c453aaf1b44a435bb75ce5fe579e68036d6bab5df6e856e477f5ce83adb171ff49f60613b368c0fdd2645c54863b6e19afd3f06c11b79c6df3e32f227055eb18d60a80afc037656e8cc9b4ebb9de6efb1c00d1736eda506bcc86630632bb5cc20f03bb2ee2fd86d64b282d9ad2a9c497cafeeeb6efb74c75bea8d57f39afc13df9309f75ea823fc515e68ba3a1664dba1fc7eb5a51fe8d7beb3c373d6e66b5536a33998d5addcaf319b6e37c6ec56aab6cacd2ba6d46d26701efe3f86836ad73dd98d7ed10f4ad501bf595324ae77ab2f7cc77d))))
(br 115
(pk 7 30 0x185fc35db6bb174dd7b103abd0e563aca76e8caefd77ce4254dbfc9956da48b02e16976f302e1b9f2648fd40d6b19f037799309eb9c98f64bb3f82f7e1fa26ece8124c8b018e95f7cad13e922e25651b2fc060d6505da5fa72b756c9922cce69d32c95c1ab779a6fc5aa8a77)
(br 112
(pk 8 31 0x690f25745b76c0c778485e934dc24c74078d9197569280326e4b2c614bc9fc34e28a5a70901184abece165c2f65ad43776d3705d365700c9bd4791253daf6cd3dc245aff0b4e115f08bc86992223d0bd95159a13595713817716309784272d04f87c9a2b4d04aefb708033844eca13645a6366af736361c2386c8dfe8a1334e84876c98d92fb499dba36ba5769823157af084a08857884abd6998f2ab5cc699d591684bd5fa651fecbed453fc2649e6853ecaf3da0efd8d84c34d25e9334c5631657aff36d613069ef9f03a1be242f45649f3c197b82ebc89d73c99c20e112bc89c9a0217b2426f767dfe132cf284a63df8137efd6ba17a29fd469b34d36ffe6af4af35844279f33e1a5733)
(pk 8 33 0x39b2138bb248b76c6273094996982edd1ffad9a7d974d3a32b749d7ea6be5117bf46a0994eff6ad266dcadfb4e2ae2f77e72cb95da6c717efa54ce4ee57331d7c4447fb85fa15acd8b82efd4fc6975d4160705cccc0f464c06732b09974277b0cd8e08e52ffad0e4ce7c02da4bae3a872b174a7e9de6edb49437b198b24c75375ecfae2246204b3f657b6ebb6b9e128ff7ed369ad1f517c934b1c2ea9d5e69ca5f9f5177efa8d80ba7548b8e1125cfb4d3731d91d7380d4667cccc7759dd04e595a5ee07df6ed9c22a4c66d58a1fa7edb94aa71f4ba8776d7b32346f32682eb656a9958e4ce7d5a65d39b)))))
(br 115
(br 171
(br 122
(br 146
(pk 7 27 0x20d1564d32b8ecd606cf965f766a69a6fb66b91fc16b21e2bdf68a12e6318d806cb2a5ecfe0b153eeb29aad86d9f9b327c22ad2b28f4bcaf12ef9ee356b2caefb3981bee8a01859dcb23bfdf5ca503c7f8ffd325158c3b895bb247f8b4eac8b7e2b8a95bec83090f9dce59f5f868ad1a27595db8c75)
(pk 9 27 0x4dec7f8a749be8b363fdb98592fb81b04e29356ebdf59d67d1ed60f03c7f078752685953a307ceba369d30eb98ddebb22b0d9397b0fd418595bad5e1b399c2ee03677ac1e075b092b66a8cc211588edf2cfb4b24c6298aa3cee0f1fd340b95b27030ea0f7c277ba7c7c8ae060b2993211738486c3a2765a8f5cefab6e4d38a1a7d89dece12fb8a903958e9d7fa1ec497c9d7ae8f416958e500d92d29d64c0a41a821f11f4fe9b9c67d7b2705efeb726b5dd7463f9068d1ee7394d879d62619c3d7b0fd6cbd8493240fad4a7589df22607819caf6e7117a774ad9fd36d58a01ebe63ab517ad05a7281b2ff5807ae7773228e67f3a3fdb85e0f0689ccfe484ce6ad538ed934d46e4776394fae39f383a4d9251f3ded36007bb92f97e8eb5c4eb7cb6214d72295aa56e8bfae454d376dc163936674cfb08a5ef85ec90791480efe1a17c6f5d1ce741a251a51efaa03b34a9916bd89d97946eb90abd559039fe3c723ac759bf))
(br 112
(pk 9 26 0x58ac06fe4e9312a319ca3bc816c271a9d461a0daf3960ece836883ac10343c4e3d5ae5116759f1265aa9a44deac222e0876fd4ea929fe56d89ccf8bd9230bef2874d283ad4d98cbf5e4544f1e669eac34677c3cd22959a8367d6d9eb9536634789f5c3aaee453e41930994eff46732f2af0e79fcb2ff28ce20e3c4f029a9ac3ebf2729e7e5e44e136ad30dafd4e3aa88f96a2a762e3513e0fa8a0dc23582f0297d64d7f5f26b154369f1ac83c93f5f2c9528adae824194aad54954993595ef9ef8be4156b3a464d951bc8ac9c0a69abc57b99921a56309ac997a916cb7ebe427d29bed74115e0da120da905ff6982ce64cb55961e6965bec4c1a02dea26fb2bbfcecefe0f35de43fabd52d77cb54e48b4374eaff8aa843a89e1387b2ef63ec4ef253a301be8309e4fead29d4e139be596358394eb509d03)
(br 157
(br 158
(pk 7 22 0xa277cab92d298c8fbd881e8cf545a0efd56a091e2be7e0d614ca03b5d5b97cadeaff86d440d325587e45be56ec77eab5fc560ddd04d6b0b11efe14f0ab0daf6632bcfb41a5effa7e2ba2fd09eb48b2980b28c28aadc2729bfaf63fab77c0a3fab31a0f79512664bbe27175ff7c82e459a8d60bf57b6589f99df7e87b265f217b759282d2a8d626b94135e5c655c973)
(pk 9 26 0x9a23b26903a02bdb2cbed3ca0bab62e87612ada9c1773eeea99b6e13e33d44da764d331ce7e326da9aa1a0b1a99d6e6a9dab2c68cd35ff98240349d109427794798eade377ca7fd57b3be0be65135bbe0d31cc6add32f63d97b09f1892efd1883ab7a89b2e7fb34f3ad3762d997a236d620b77efc419ce9f95e0d69a0ac5f6907c7f2515fb528cbacae438c15d6f9a7c91f9a8c9b5d47ab4f39b3be6759654948264a8eea9c5982f2cd624c261af35e4135a04d689a697c6cf349431c244c1a17bf46c3aa88ee9f1457c4e02512f64eddfc6a15de4d44b2b984e053f849e164de4d5ad94dff2bc7f4d26409050589f29724e4affb8b2e329bcce42f77c4b8693098d8739520ef23a81bbc932e69f936b24c9e73f395bb52dd7b79b242f4f6a777c6771b56fc7f09ccbf9b8c00eadae786fa6fa75538919d620a3fdb85ebdd697924746a7cb1237193a21517d062fcfcd5a5cb17))
(br 162
(br 77
(pk 8 30 0x5fa29b20714a177ca7b56d92cb5b9444abd80c4d8f83c06018566a1b97c3605de4d7bf517f7a80fa3dd7597e0b3bac5d6b75098da4be07b7fa3b23f5dc5d35e080a577f39f31734b762914fe251de8ce8dd1d14b1745518a6fe2a6ee45d206819a6b6cb57d28ab34760befdf60dd6d37c12a528dec6aa992e45f748ba2c4923fe5fa55589ea3b0341cc9eb288f63775caafd7cbd79c73d18245f2cf557694551e5)
(pk 9 31 0x35c24d9d7b468f60d5492e8f5b97d1a12b2f48f4cf64d112439fd548ec56fc72aa6bafda41719d421b17bee13f91f275f71eb26c5792fec8b2360b75bd4bea22afb954d7775ec3c45afdf2fb44d363df30543d5a82cb26476d2555ed440c17817f27758897a2fb79bef173ad5c09e3348a53a09ad045342f7df5ceffc8ef9d374741ba3ca3a556bd62e22d5e3bb8ff45bd164b495df233a0314fd6781ea206203174101ab4aa06e93bb9ec8360ef3903add5239e39c73e2ec922f646b77fe4cf2bc2a06fd6a77ccb99eb119d93ae7c9a81b8d1403fd3bf98ae5de5dfc6262416d3a8effa7ec52cb59e6cf3cc1a060bbc81317bcdf3ae1dfd649bacf04abc2bf756d81a2f59ba0d094573807e6257f17966bcc3e590689e550b0f673c7a8380d3d82bd43d81d5797d81815dc3f02c7c299741503eb0a60a94c0cf40fc0e3a4d22e247cbbc5b2020d8a4583bf8fe30de5010fa6d81cc69bed73926bb683a2c2a6fe4d6b9cac82ab9a874496f2f52285b39e71a2d88fe532c646b9e1be33817d6ef8b26b7f2b81b4b5ce400e99a365))
(pk 9 34 0xd049d7389f4bc7a5739ac4540d035903401acce87475569554e6ae9077d5a55a670ad880dc8debb2e70a1d764540ce63ca21d7225037ee01f9845bf7ec25f72b2709aa58b84ff26b8f85f05b395160765b9ce8724d65ae87d3f150589375848bc783763c1efb13b5c4b9562bfb83658c5c34562500dc9d699145fcc6941ab2b1269f87cad4279b0bf5ae8f2fb557b2aa0fc817be49b4dce055f34ca7c497ce78b6c907a7e360d83e75c9a2c377d9d07a2deebee09610942f9d1c69b17f32289bee36cfbc5b07be5581d584d6adb2006a6a35ce0bee9ae75f717374bab17589c986c3aada6d284a26f9aa67995c782a0ddaebace33a0371b77da54944e2ecd0fa5e3a2a6b5e5faf95489548bb2ed37d87c4e5d4f6d577dead2b038757d0406a6c5075566eb22d763c250b7f02f5ecaa75f3bcce75c26c90bc257dd041b441365df65b1efc563fb7474257924acb13a9f6485705f754b24ad0d8a45f347dfa6c137da9b6483df60d59beee4af0198d64ec510d1d7c9cc6bfbbcc3eee13b2515cefd09d91db4a6397dc2a365)))))
(br 167
(br 177
(br 111
(pk 8 23 0x114d23c41bbf9c74df1fc4bf413cebb65add73c52aec0f7f0d03cfe0d455bd3e38d3e22d3ecb5ba46e3aec253e059d1373a340da683d66c90bf8c0d035cf143aad73c4a06be2fe754fae78abc617aed1c73a0c1a4d5b81bb2cc2c913aa5c60945ea7e2e06fdc8b90df801117ed82cacaa3baf9420ceadddb2683d15f76516b9f086c9a0b4bd37137187c4d116fe7adc4855edea9fd97fb9c21844b502c9a3c816c60973106ac598effb1344e8ba0ffc6bb09f73d871063d0f9358021f9abecac34120d5b67098ce66a27d3765c7787e97bfefb059d2dc86ee398f4c919fc5613aad33ddd988b6b87e979deb9e1ae77a03f1d222af19a5eb138aa61318a6fb39adb07a3d16fd44d8b9db2641bb5882c73f1b73344c8bf39aa920b43bb62f0b8b)
(br 105
(pk 6 17 0x152256173513bad92a7c3aa9cc98a64bfbd5ae7a8a90b15ae2480df8cb3c9a57f2073e5df8b9170db738c8b246e30bf981706dd9ae8bb8ce139bccedcb)
(pk 9 26 0x38eaa6ac54ed307b9ce342178730a40098d04829a0fc5817251476663c5c04bb11e2de008e38b439233a8a3cbee722987445e038e44e4f87c298b40e65a7c73761d09f207cbaf1e394518f8879f30286d73df720c1e0b185c85b3600854795662dce75c53b4d5ff60087971392386d16d935222284bee578b107db071c1bbe41e7ad8020f3d9c520776916f312937cade6eb0587903750935fad771469dbbb64f18831dac5a848b99baf942b39e6bd48923128161c55c933558d776b902c502f9db8e106c05f8d081f01e71d9cc59de40f7679fe8751c528bc9a03f4ce704054d2b1e4bb0b27b34fcf24d2904d75edca1691129063c06e8d6a81b92f3079600f1348a3d8b6493f12a9feb3dc53fc934831ee3bfcc1a7692e82c01ad142b162f4d4efd3dc39e128d89ff995b1605da74ef535cf62b059e6f754836de284bbdcf33fc2f14c8b77cdd67e6b25eb5a45eae302e62edcd67bf38677392eb135bd4cf40e39e7b129cea1139ef81c4d69e483df38f39c751df0dbb8bbf8ca2eeb88fd7c5879083c5c5ce275faf3cb)))
(br 156
(pk 8 26 0x1aef51ae4daa0dc0b9ea2656dbc5ce38276eeaecddcb173f5c3d89245b4ab131c7676a0b2e9f034fe52916495a6d547c50fe4dce7fb8daacb5dab2b4c74576cddcb318d81731dcecb5ba2b54c7c40b1a91e2e6335e7e8b6439b62994a1b22c3a9a45c3c5cfb7269fc3441b8f88e39be9ed964589ab09a774a5db9c1e0d411377d8e068c7baeb2689c6da443d9cc928ef059fc4c1748dea7ba2e1306faebb1786b6614a52a82ea97106bfc547d10353f1d81ad2bfce69b87e56b2ad7aa851e25)
(br 162
(pk 9 33 0x82e730b2ce4e713db6af565c1686efb8ecac3b423609c0e3917b5d64adcc5b08e4758c1d1b8b96efe0f3e6c9f6dd0d117dd39bc93024ad797eab4aacb7a83cc6c93dc6fcc0d385c6c887d0ebb4105b2c7f3b0f2fb9ca3a3c73c5c9a0b6ba086ccb917edb34e5c6b1266bb1c64eede4e3b72089bb48fd516f651c639bae7ac26bb7fab4fb45c16c979bf9e3d309f75a8f23d1c565d7f0a3f89411fee86ebb1d9fe562a147fa2e74e7721b0959670e518e0b84a3fd549a31e0b25958b65a92d5766b75eddb31f13b62db8f13600aa4aaf00e2e8f50e8b60d3b39fcd42b1612b2d5ad58a06c244e6f88f6e1e4cad7c93be7f23a1ef2238f664f103d5447651dd281439637dd953df6d34d718c73db4d459ae7aa94253567b18f162ad2959fc5e390378b261f3b6d4e33b1503c34fe56c2238fe75fe35dc44c6c40139dc4eadc260d1de33fcefdd9c5341b7f41648aef2c734aca23eaa2e831e0e83562a97582e6a477aeb82636fed535e0b4a8f65658afe979078283596446b9ed22339853d84a007695aa47017558e2d1)
(pk 8 28 0x39c9ad5068dbb6dd5beba9dfa82c94dc8bb1b28ffbb1a6c78b1fe929171ec8b924d33f92545b2c7dc40e271633e244d3ef1719e8b89c482eac2a4e2c0a1a3662d9756c95b80dc3a0d38078b8758e6be2d4efd7f0e94fe7dbaf33238b659cec930d2ab5f2fec0e83a1c1a7364825c2ff6a9cf8b6565aec8b47176099c59250fa92fd26ffa7e8b613563a25946d6e5b8564b912365121c89c599f9b83413171f64ceb2e45edd048b9ce48151c54dc21d35c4f8b4d117cf9cc179a717c591d8e883b763b38e0d3d6095b9d96ca9b916d531bc2c586bb1c29fe62d3688ff921dcbadf88ed933fb4d941a33b548e610556c5))))
(br 77
(pk 0 0 0x0)
(br 175
(br 156
(pk 6 21 0x7fb486d64d2820f7eabc315f1322e76ed4fa291573e286f97d1e472b758519da4fbbca5e0f8dac9fe1327769640a37ba2fa2d111d762435139f)
(br 177
(pk 8 23 0x22ed21f1689dff71512b32fcb5d1f7653f23453b91e651d3c25677f52d66bacd3962625c2ee70f89dda2bfee698f50a448b4f2878cfab23f24778c7a96a2ee2a20f5948c8b00eec0fef862fe7db8feecf8af244a71a843ec9f30fe74fd76da647d773a2e8f1de0dbb89c518f2afb88e7713ab3af2a287c7676891ea254e82414488f4ed04fc9166ba2928bfbeed21787b89079a68826ca0bb8e3d20bf2bb6e2825dd11d0315a03b115f5b6b86f8ceeb2b5766a277f77ce21e3f3c3607e070178f6e8412034113b8c3ee23a0a22443d1c76f9ca396cabb0493be62e21d8ce1018b44ed72676d9635eb073dee270fa0f98385ea8b0f253b9e3fee22fe5e61f28befff39cee5a4dc984c8ff53af8017b3b2d4646018f50e12ed8b8b)
(pk 8 26 0x5e75ebb2e1bea901a2e2726ca82e2135e596ca2705a1bb322e2cb920379f508e9333e148e7769d90159ff533897bfc97054dde6ca7f69ab474e34247ef87f38dd99f26ff657084589dd35c5703d21d0569b187f13b9f35236496824e3db01f82fdf117d62715eee05ec40bbf83a26e78745b2326128d943a647c5862c5a05b564c6d65ae806af67d233971239c2766e8c78b384253b99f031d71650b51e88632bbac9c5)))
(br 162
(br 111
(pk 8 24 0xbe22cd2b4898fc46732e95ba7b35c9b2cd748e0825c5963477c142f38070245168aaa2f91e15965dfdb07a6c6731f38a92602b3516bbf9c37c1ee3072ff17ab5c3ecd3b97782bd57be735c9837e6c1285314c60bedb153b701221e5b7172dc59ce4f7e9591d163ac5a6c3da2edd2a6fb33ec5ab26d8b0f1341f3da3082d792fb3e8b8f226c1c8537b013fa7417e2c3aacc5ded790ac164c4d4041acb0bcc745b4ee84e2e1ae2f7eaf6ac766c6c1d9b2fbdc62d1b37c268b415edea22ce80dc1add3dd73c39fa4bdc5c0d2acf8518e5f129a5a5550771b557664741157255487b31d8be267cd28506bb607c602f265f2a91c261ad28a84a06c5d9fe30981b2bfce22bc52e90eebb4a23f11222f8a43b2ea13cd034cdc58785f0dc90c58b0940c64f7cbe3b173266cd22fbb)
(pk 8 24 0x17b717ea0a29255ba5b3654f691d1ea3267d4f3fb4d4addd916c587905c2eb24af7389e809ad8b77d621f719365e45a77e6d8eb9eadab463a2d65fa6306b2bcc0bb12f6b1c58d8adbbe2076e2cb5e6126b1742ee37aaf81b6b85ebdddac579785fa33a6da81b9b0bd65465f7be915d91f45068a68521e069682d2d9b4af29ee6d0162cd49966b3e458e7bdb25aef5069d7e605e4622daed6758ed0bd6c9bbb17b5d96baf2c6b16aef3e0ff18c771b5d760dbc86e85f8c1fbd8b406e1abb0f1b05aad835c616ab2644f1d14c2e6b5f2638a2377d467681b9257a801c4d3626e7c1bc92b6b662d843cae7a29ea1e0983731d5b6e7f8379a4daf85))
(br 75
(pk 5 20 0x4c27a520053d89d46ad6bd14153a2e8395cecead799fea3597e89e4665fa91c1bd2032b)
(br 177
(br 111
(pk 8 23 0x4786d5a6cc625d6e5b609453fa82c0e0d7389773a0adb852410b65ce81a1e06e4834b312b6d36e296489dc94533b9ee1f7ddf69a092ac5fc61dd48b4d594ca13f190fce43d2505c956d8ba099188b0b785f6264ec4d3ef1e3e7189f3ef1eac8f7dc9976f3e0ea6b9c3457b8c1acf83d96fb89d3dbb60607bfefb8ebb9ce0acfb50a4b4dff12392b0bb9a828e8379d527597462651749d1739edb0ec3d6e5b8b0b4d294a31fd01b96257162c03406082734573a99a8f1791f9227bb)
(pk 9 34 0x319164d86c3b80a5b30f2fb316ee1f590b58d2f43a7e6a1dcad850eb2064d2ece89eeb7f3a6699da62a9179bee5b81277d32375d58cefd3b9a75227955843be2c0bcf7f26b35568ed311db94257dc1ae229437765a64a298c77c5aca5e874fdf77d9166af303268ed5dbd49a2991222bb7114d245d359f3c42d317989e742d05ec7486ebfcf73a2ef971548a5b317476cd96879923b5e180a2ee735a7e317ce7c1f26b3eeb01834741fc616aed960967c4509c5add92fd35835769f96bccbb0b1af8c5309fec2e4c01fa977c55c2ece9374c5a037dc1ef3650956ecfbdc174d43a1f35095ba7e31dd8b7d41a3b6b4117eb6dbee3cc5b2bccfb63cf9d9989c64d7b81345d716c6ade3a65b879eb15a522834985075149a8a4c265c2df5c5a3c2693313d47cadf7de67b95c143196d96a7e7b9acd4755b46965da41e35d8d9e9adc25125f30115b2d593582878171d0d5489a5e323))
(pk 8 31 0x3bfa462b70513b28cbe2e460d5979ab43a615e53f0887cee875bbec13f3da61cb953644771f99e97b34a94d09e1c3ebbf16fb1d8d876c9971e42d030b4343aa76489d8b56308e850e81791b241a3b0195f9931dfa2fb79acab74c510972eade200d17464fc150ea36579acb163a8e3269f7106b498ebdac463038edf6ae1dea69caf35185ba601d9334eadc9aff0037cb26b9e12a7b56c671b5bacbed05570179319d3f2d56a1d46f365069fe7b95a0e57690db249a214bb78b0541d16b2fb9b))))))))
(br 111
(br 171
(br 110
(br 102
(pk 9 30 0xddcf8e4aabf069257dcefe9436c3fbadb2bcaaf09119d7a50ed8eb7e70af9dab220b45c4af47dda656cf9d9ab98766af0e680ef3fcfdf2bfb048aa6ad369618e79582f4364cfc5639c7a5c1213849e73b64acc1247b910d255e9cca821a7b559d84fed8c2b1345b25aa0d12f5b766b7692cd7c2ef562f45ce6574aafb058a9d0c3bdf842f5b84aeb22daacb38ea7c86a956dba21852f7ce3eba9f648cdfcffb3c2df9e73f3c9df5f693beaa1be833c23b2944cd454d641818a92ae9430fc286d26a26b75eb5c0cfb21954c7132f7a56692e0af7f8a4f0af9f637c8b86fee046163c2bf16d060190f7519a8314da6fbb8a52f4fc6d95b18037df7cbe636443f65dba892d34bd3f10d58067a112a620c2c038b84f355e0a8197c9c3b1ac437923df4192e9b106c745d6e632ff391ee661b744c3bfd985e1ed1a43c331cffd74efcd84d8c63a2318ee78c7550af540b639cc79df5f09b99df5b6d5eb3b37590d37eb73e2bc16c88ece85)
(br 97
(br 101
(pk 6 14 0x4797c6cce10df093173573e6bd6c459390611621c5c4fe8322e5a517a2daa4f134e17db3e41bc37b17dcc733903)
(br 164
(pk 5 16 0x130bc1a8333c4e0dfe8879a8f69b2e24be56dcc67644cd3b)
(br 116
(pk 8 25 0x36dfa17934fd1be0488d483e4a2721b4c41cdb8f106be73c953cb8cfa18abf4922f9d3b335046d37395e73f09fa26cd24ab70376ea34497c25fbf120311a5286f89273046253f1397d62ffa5e2abd2bc8d3add42ddf434ea3a4d7399285e1be39eb99e05bedae6a7f9bf3ec4b1325350245cedd49812be3a6a49098807e767c553f66df99a21a0f74cd2bdf6248ac6bee3b3037dc9a09268adf9cd9be133e4e4fc12837dcd54a6444185b353f396980ef667c9a17bf63c218d9b4dcecd2942fbf01aa614cb99e1bed356dff029a68bc27b32bc755235248be869797fe110dac0652bec4e5d)
(pk 9 28 0x229a14a0d0bc4a0c24bbed4b134f9ce841f6f3420dc7fd336dc6b8370cf22f695629d5ea1be04883729635076973af66bfea5d4dd086836ef3934af05fa51397e15a6d297519f661d9ec40baf5a2ddaeb16009d568359cf0292195e5f9b6d3437198d734fb957849239c9e2694b1a0589f62d29fa49695ec4e3d8766d57e0a24ecc9f048f604a0d7c3f3c440b5a124a8d67e5893f5785e7c4d0141acbe7c75a8d754a7b0e7934194afb6913c120abef0975c9f735c485295e833ee2f8d02e97e91a58ebb3466d34e78865d4bc563c8f1631a161b6cbb35a6d299f27b79c284e2a83c79acd40b16dc849578af15e83926f66baf635eef354121a0caebc25d107a42e9d3b1a8db2f89c24c7824d57bae3d4133ea535feed21c7d709edcaf5e8efe84fbf42ce007c22aac1edcc766125636e52b74a97668680b242934ecf4bc23d6a90452e7caeb5c86052a05f08e934efafc689a167e8ac78bd89b9f8d2e91a8f7303))))
(pk 8 25 0x100ef54f7aed2954201f240d9cf18da5ecc9fa3c5ed69425dd39c926480ca55eda56789a3b3b1a2c8bd889c63048af257122e297d8bda3b5f8175ca9db9a5cb69007eaeb1397d015b89259c11ea1480afbc2b169694ba0838fc91d89c16d2cb41839ce27412a657adc16ac0481585aacd3850707a0d3f6b9ceac563c1d9c0c032a3ad75cf33f174bcac28cce14fd96c62b0973924d212cbad0eb49740ae713a0817d461d2bf474e15bdfe956efb38ea94fd1e80ab44ecfb2441eb901d511ad2a7e2764858b8834bbac12d2e589a552b0300f4af8c6479a5eae5a5bbc491077e31bbeae8e96603384ed0c432fd9f26b749754bc2e44e820363806557313)))
(br 90
(pk 7 18 0x64b54fb1d80f3e67f8cc7b7f4fd26ac64ab21b917bcf8752695406772e996433bb49cdc6c35ba2c6a896ed860a54cd4128ff4fe4bedf7068e7ba01dd9877e2197c7500c9ab1cd4f9119fe9b5baa8122dd5f517)
(br 120
(pk 8 30 0x1a89ae730d5461b0cf6eb5ed8686dd2ba1f3517f5c4f8b9879661e95a4971ac764b82c0dce498d4bf043ff3b1c8bd6ce9934fbee73b4a0955f72b3524a722fa683c340fe86be2487df73548cd63b2aaf6a9c313ad17ce7bf45fecc604e1c789aee11712c94126492a1bb22fb9cf0cbee14d8be1305199fcd761ab5a52a97daa9964af4bd6b086253429bb89a80102caacf09a2878244341c4e2c5c34120b86e7a97d16637dc4302c988645058ef5dfc4d82d23fa2faa05e16be416bbec3ee7771fd865f553a831c255269a50606234563663d756aa492bb353ecb5edea106127322f5d2f1daa5977aaf61626cd81aaf35cacd60b4df22caf05deaa9260bc3ac5c5606839f)
(br 61
(pk 5 17 0x75b8c06155f3e9ff3e0bd250f6ada515dd8e625149a70afc83)
(br 180
(pk 9 32 0x39f85df31c2492f846d98d6e33becd618c24e68d5beeaabd59621f39bae40bc6bde7c67c4fdd7198d7b7385e2acd2abd54a47e94d5772f9ba6ec687b397d9042e6bf3ae79dc035f0aaf584cfe5ab60bf8f0c6bbba6ecf6612f7a5155e83cc72fdf867dfc1edbab76abe93acba8db357485fe17d82f3390d96e3a7c00a57f0ceced763c1ebd4d98c437d8a453e8fae6036598d660442cbcb92cda4ee8bf727ed73b8ec24d6bd41cc20f5bb4a67e9f4db498ebf0d05d4cf8beec3933e07baa7d7ed2a2aeda8749be067f0bce3b75ec35728d65af3ae0edb8f66b8754b862ee9fc914fb95d9aab58ccff3833ef2e722d04178c5596bd9aebdbfee87eaf818ea1a807ba9fb0c1aadcf97cbb17966fa53e75ddc516df19f5dc294cfb57d3779c2f1a8ea6ef18fac60464c81ba9f5b9d1ab58fab300eecee761d04b24e775867edb87b0eadd165984bfe9f52f2cc7df082c12c7649fa1e3d1796e73f705e1b49445a0dd871eefbd02c52dc340b1f581cbebb8a3adf93)
(pk 8 27 0x4546eb9af177398e9f8ecfa1f45c363d5b6a52ba67a5ee2335c4f7daf68a27d34e79d47da0df4d76b1abb96613dcffa7467a753c2fa1dfd5ed3fa7c3ae10cf419ace34dc91174d1d461a95cc59819fa20206eb95e83124fa9d4e14bd6da7e2a24c6030eb76294c34d31c119fd96b73ee7c758742f0e3a0ff78c075b6cef383abf7340b0eb93b1ce83579cf9f1adc7920f6c72cce7bd81dbf201cc94e6d757b5bb370d9722da575c515367ce78b8920f455b697a7e70cd88d1d19af61bda8345c4f8f4eeb6df7154fcb34bdf48be58901ee93))))))
(br 167
(br 156
(pk 9 26 0x92a2fce453ff117ee79c6b60ef2aab7eaf60b45dbbd98fe4e0ef6341e1c9abd18e055f239c78a297cfe15fabb3e87eac573f117873ed6d7a9ed20c81c3cd28e9349281e4370a617f738fa6a17af466fd05d52e78a8b8160781eadfd8645aee1c988ae73a2989c47bd2dc3c666a9fc290fe29a7ed77e97c77850fcb45f3755a1c25f60fcb0d987f43867745f43238781fbf8b44faf647a7c1b6e9d09e585b6e5750a7ac7b824bebb619f44e1b19fdf6ccb8472b2350de10a05bc8747e9fb2d2ffb2b77ab1195d2ec761e11c2c2914ddb731a80a21bf9061f0fd968baf48e1e77d00221dee1c67399f69d083d745a46edb0cba2b02a197cb71c4fe83bab7137da00702af9d9bfc2eb1e353f268781e3f0ff6e66399fd7a8b38e073772cb757434120490d7906e1f5c4c5deacd6122b3bdc46f09abe85006eaf5c5ab131d76bda14bb643eb1ee9a719f45afd73db9ce0d470b62f9f)
(br 162
(br 164
(pk 6 16 0x4d7a0daddae9f62e86c8f86554df298fdb30fed11dfebb3f836330f9fd8b451da189099e1b77b8f719d248bb28ba470d8ef52434475f)
(pk 9 23 0x7fa0e177b60d0fc5779525fa05eacedaf9ab94bdc5a1ce47df16568b6bc9c64c27f60d7ea1c6c0d5ed243c1743c00e1e5ae90024b8fff6911bb38f0797da175fce9db3ed7f45862d7a0d26b745b439f9efd2b6e999f45d178d9b245fe213e17878bda446bd88bd75073ee1233265b63f937f96d8cf7472d2b741f14264f0e559ba4fec72dd078b6d5a0e877d817eeb8b5f2f84367ba9babb262e88b457f0984cbae255eb1b3758626e745fdcb2dc27db23a2dbf5492b099d38e3dee1a9d62cfecaecc53198343a161d3bc29a4abc84c7477ab08e2eb92234c6266b7eb8d05f61a1761c8d4958b0d7ed8b435f743b298fd99db23f582ef6d765f05b62c77a5c131b24aac4f87847bcd24ca7dc3e47fb3ececbe338f3ed8b1da1d6e2bbcb0dc8504fb23950a5faecdf69fa0d0b029de728a651d872aa167baef02fe8f76a05fd9fa7d31dc47ce8fafb59a3f3d0dc197668b9ee435f451de7392059c8778ec3e74982d3a31d6d8faef8399517452342b74490730b35156d91dd6652d4dd2507f0b0aac3d16de84685f6c6d91d9a720ae28abbc767f33075171e10f2b8d76bd9fc1a7d71451d75e595))
(br 177
(pk 8 22 0xc365d2900e8b8c24ca8ba7343b164d8d7fda6bcbb6128b874b463fb02c538a61388cf70b3a120f0aa6a3fb308bcae3861713aca4d21a5c10c3c7e7f678b0c2749ab6d794fd1c287d617d8651743935762e89b5f2c3a36058155b2c4681f9624d71662fec129a209de4d17594fb0b8738bece914257139bb627096483df7439aa16ca4d2a1f72874ba8739a3f59f71339a2bec9b973b609c7ed72b4598b0f03d345d6586c34fb845968fdc2324d7e20b0d134373ddf68707d17a1cd4e73eb89695093a117ecd0e4d059ee542a977de5195f71b8b1162eada2d87e870a86beee1b709981c86e77dac9438762e5996c32e8244d71cbf609e581e537dab08b1864345b095592eb15f107e5c3709a1e1417936dc3a2d7bb9)
(pk 8 19 0x1cc8770b29f68a385149f438499d1209fb88ae123869953da452fb83466cbe5870892e9977206e4984c5b0c250592b706a6861cb9f50e541e91499f537c5d62c248afe7fd853f3a237292e8ba0a2a683a249a1a17b24281f5b83e54ea1b8c23f392284e589c92b2558f704bedff150a7f8651287318f7b636bc9ff561e112cbf6c4e7f2a9fefba9205c97d1174370ac5974edcfc7f93561e516c9acbb24276ec5bed13da4fb6b109b2e5d3dc15c80a7dde61d8b4df3eb990e128f9f))))
(br 175
(br 156
(pk 7 21 0x5a09cf90c066338dd84a1db3ff6051356af434053b0ec2daecd4270c029dfde90287e67c35916e8eca886e620585091debe035ae15bee7d3f0a6b88ac57b20aa6290487a4cf98d3e669de55cee230da5ebc915c50c06055982774aebc26a852c8d88c033510d7d79579a4be530afcff6c59bf4fd2a2189be987ce73eea09d)
(pk 9 26 0xfbc91f593944e7741150e3bff95791267dfc038abd48d76159ae223b452ecb57a4d2369a7c7fcfe13a7c0bdb02c5f3ebd870090b868be7c3f6948e6e67c3f69708fa250e11382ca38fce38473ccb774df22e2f7d93a9684c9c17e7c262716153c58a8162906f50a47daa60a56fd0d8ae1904c4e994adf68e39d9f8d327b30eb17962ad3631ee2d1f4c4cb1f5945ac9316070c58c5a0347989ddae4582f73d5a0e98fde915e5c3a759565f182a77b62bc5592fb1f88d452e11051a622abd4565ddb6590f0c0b21b9dcc6bd71bed61a2bb6cb8624f967087ee741c58fa437437f2f21e11481e7c1a50e342c29b84709ded745cee61e5b3fd982984b8b01bac970964a2d91afa01878aca82aaf8c45bfb3ff70aca90e74af0ec063eb0dc6ca75495e50e01e9877ce01abc03cd0f84c5b3ff8b3b30b403c5c5bcf8cfc5b1d6a45b22dc52b62c25920ffb19f653eab58b8b63afb07a28c5a522d8c0f8f0abe0d))
(br 162
(br 157
(pk 9 27 0xed8bafd334391de10d4b6686eb6c130d8387908e635686850cc4a117db0f2be1740bc349b3562f541035c792068dd3e75b9cbcf1bdc5d96bb627bf54fbd5540b7b3fd1e21852e19dfe7174ab1aeb39d8e3156b2c4c21f3a2d047df278c4306fe9791ec2dd0f9c4d92f703486bdbf55acb719baf7190f713dda484c222d468ba5565d3e0786ce70a5b828c43305178899b9277d0ce75f47be8fac97197c4a1690126cb71b0eed5986fd33a3735f68ba9f30ea4d7bd92502c7b2504fdcb116dd26add05932ea14c6206e7bb5d9283df1f6226aedbf4f7e739d2ea3c845e6930ce57d248f353fc40f5acd1af6df4c93dc5a2617b5dcf2edbac71ff6c413c170c73b3454286d4f9fe36cc222eb07bb6273ff486fea82c9529523309524f71fe630a1993fb31119df1ffd9ab70c6bce350c8f282fbb2cba14cefa9f0afd766b73fcecc991cd50e7baf8fb4866a06e15db54888cdb6689efd58827def9c43cb64aae5)
(br 125
(pk 6 15 0x13da219942903a2dfa776699a66e313525942e1c2849fe5677eec662627bf4eff63f50cea465f)
(br 101
(pk 8 24 0x133ea2a0efb91d8b1d6e90c1889afbf5014564aecb47712079988e120f1109f429356eaf492a0e07b089f17da5b621b165a62d5bfc56116e8257d0c42f437192efb5ce75aa822bbc920f14f501beee322f897ba46c5b7ba839dc1a26115db2517b62ded154b7b55abc55fb50cfb4aad38b10dfacf09e5fe70cf5c179364e51fa26771bfb39d525d3ed92436eafd13c1a7df6c46c04e87d17a35f7ca4689ebb33d52d762dc516437e3c308b2798b48c749a4dc6bb38cc46193f4a6ec50ef879261974261f7b0e740e5a26330795)
(pk 9 31 0xd4f5bd847298cbda18c477a2e61037648c616472f716c1aa7cbd870ae35d857c79a89ec95609debfc4d2b5b82c3606ec99b17b7b0285a9f7da7fa6cba62c4d12dd21f10644c169b21a1ef20998b7f8cc4f6c197c2ff725092d3c23efb9e10b35524652d4d82df75250a4a6fb3b825628afb48b41c16a4becee1a16fe861238ed6231df8d30f84c3a4a0efb82c05a1af6fb50a59b364d9330e2de53b81e4d4fae72d1d88b9ed7eb34e88d8520ca5c3e4d05816c300771b243c8681a29899844853b321999526de129200dc2f7c6da2ebb2d1afecef8585b36dd414fc24c0b14fb53473e54dfeb240a2443332a651b2bd0e65c586761849748f095e558c2ef6d97c77fd40bc73c86820bc5d59a0598be8fa66eeb9c1762d6e36dea877176e282fdd4f52e881caf174c5c55bb6792a8fa2b26dd6f6278ede95159a278ba670ba550d9985d2a90e460b57b8b6ea82cd21b242f2bc1b765ed765505f199a559cf0f))))
(br 166
(pk 6 22 0xbad298bca26adaf8eee226c5be89efd5ef2c31e341d766a26e3963b2b26bf5042dca2eaf63baa62fa5ce286b715f1886fd414395341c77762290bcbb3414f7)
(br 178
(pk 5 12 0x652d322242553e3393523699ee9b02be99ffb)
(br 186
(pk 5 21 0x2025a71d7c580d36b6c1ebda7edd5e9cf144372d430b58d92e308a1c1a1753507)
(br 189
(pk 7 28 0x27ec9c335eea089dfa2ebb6ff9cf915b122130506e91827160375f0973ebd3dcc35ecc3324adaaf203765430952473e2a73e2267e7e852918aeb4ce382bfe1f189f466578b2d1044eaeecbcb4ddb0529979b6c095b984364ca5b326ed91d7a9227bb897fec12bb644765f053dc2562da62eaf61d3616868ca1141d96b11bf5ae822764baf3e9ae3)
(br 154
(pk 7 31 0x10df3e8afd4123b2eaf08b8f6b0fddb095ff4bc0906af2bd698cd23c36eb2e128279fc5a0827f5a8d66d0e47e48150c0b6da7ecb7e9551486d28b4164bb30da461f91d0dd6e26eda5e9b4394c3e05117133ec64fc3c97719ee0b)
(pk 9 25 0x18716bbcb91dfa1f6ffabc24dd0acb3df9c17adf162b7db2b2715bc58c44f9f41423e11f6f28232cf69189ddbfd1ef762a6117d8ed76c59856e0b0f9f5e82f33efa16e1a2af42405cf99aed8b0d2ee6c4fd79cfbfe828715b9f0a2b1119d362bbb45174b791b1662ef4cfbdc0cc5828c43e0b6985b1e565533f2e95942d31436b8afed4518b4335f14d89b272c35ab13dd80bf2e3e5e695a96e5dbb6d61a8265fd3ee562b091315e1e5a5efb35bc827f165d32e1c8fe310cc356fd354143987945d158b71611fef8cd2db818adff6543bdc1749f094d6a7ce72ae539ce30bbe165c05db4fd0c25cd6aaff9885a7784f84cbce74373b12e4c5621f3de4ecd920d028ce05bcf38c94303528ac3b0b04552f215a9ff0932aab169fac4d61c1341139cf1eacd595ee10cb5f705aac4ec8e50f2a4bb66986824767b98c168747a5f792f2879f995a85a4385738a68d1376cd41b8b1785a2948601cbae55e5db0b67e8265e70b5ee2775a3c0ad563fb9f5f))))))))))
(pk 0 0 0x0))))))
(br 123
(br 121
(br 152
(br 159
(pk 7 21 0xb2d4a23b3b90e965274cd68f3fce4d5648e1f56cb67c3fc67777ce34b3572a4625be897016bc839f07c99cbfe568f2183d5c2b8200748c8b690da9e46be8ceb1596bbcd9f6595f3220a0217b52b95afd4f13d46553932df4b46f690b499f4e50e8f0b)
(pk 9 28 0x3ed939f919f6b04f345b115e73491afec6a763e95e6e378f8de0635c78deac416ac60fe6420e50bd6e0ad67538a18d63aeb22d7b5b85f95c68d0f9a80d526d6f32875b4c657c147a289d10b70ad69d4fa83a850514e27d0793d9f50d52303b3558d994a08d627f1de31590f48d7cc6b9d46d4ba29a44d6291b5de68a7d22b582de1852f7fc3eccadb7da15ff7e1eafd161c3689a7b2ab4cfec0e827fe566a2a5e0354b2da5341ee559311aa88da74af450bc6d9d5af0f9c732d7269f5ba3177104a4e6aff88de4c2213d241d720d0954a2a143afeb4a3ba3ea089ac87d3db498942d4131cf571f5d74f28ac43ebf75999d3145915c3c0df8ca3c4d57e69a12fe753334f77c4cbf1783e9a695556b68fa66d143bae8c0b2b218d5f6a4237ee8626824dca71016dbefcb171bd91baf3ec28de9a37e64b15ed7e1fe675915ae5a583d35f9696b9f50e56a1b888744221f659acfe5fe7c6ae4745ff1b4ab5df5165a1db46aee26ceacc8ec484b61591ad59046d46b753daa7f67cff5f9544b3d2d))
(br 117
(br 110
(pk 8 28 0xd70ea1a6d1acf8f50ef31f71567a69d9a1a85f2ded76642fbf1d8863b2709f751fcce7196c32758e9353719caf6e2597ff74951854809c5a57d9fc2feb1b313a8d62de0dfdd5ba33b58d64d51ac6287ccb66bc793b0663258abe8fa1f65b27ef8da4b518d7c4b43b41d361fa1cff2398d9f7dac86c1ed34052eaadb03bed524af4dc13b5ab6d343a929bab77d2de59ae43659f4750ce32e755ec4c249ce394a6ce1be6945e64a13aaac43bf31e8752e0df588cff27dc38548ae3a759751ac4d3a92e3bdd46593b3e6bb8e4b7835fbb356c7a4538eb74b97ef9557179beb5)
(pk 9 41 0x15356785e36677269b38d55e5a5bf7dc9742cd2bb3e3b593194255ba07999795281bf7e2f1a8cf1ab640579e25e72c57f7c6782f3694b4205ee79b392e192b66adb2dba33718d2612916bd854eeef9dfbcafd9b6e36d1ac42afe2342784fd8adcee3a4b80c3a8ed0eda58be7979bd97ea5e309f7c71ca9374a750d2d43a85e15353f89f7933db5ba196a99c097bf04de4a982d95e6138e4c1785c17d0b4c2bc56ebdbcf8c6d8d3f9dc9a6cecb1dfe45bb7b2c9e9d563d6352b02e616582fcd1986cc2d9a50f32f898ca1773f82fcc8ffe7c612916bdac5235b84d344be94fc769d49c150ea6b12ed52d93664671ab683ad8a75d70ea856ef90df19dd6ef89c6d17b741583094d9c9a45af69d562d75511a9686066fc4d463b67cfe1f13e28b42a5e4e37e468931b33835edba2b2710cf97156a145698ceccb5c0612fb98d3f1a765aed46b93b78e3791f09d7938ee3c605b4507dfa5b3e3bb5f2c43ef9f68d6a1258ae941195e24b9f15f7b5f8562b896854de35bcdb84ed7053195edd56c666bb8e9d4e3b7236f65bf179a2937d))
(br 157
(pk 9 30 0xb76b7b7668d09c9d1754547ab7269320396d7e532a94af43ac4136ad782e33ac4328b04bdaaaa426afdbad70ac53ae08ecfbaa57354ce5f8c86bab6e8717b264e35cb32ebfcc0915d07cda983033cdf44ecb7dc1ed7af63be313ff3919975a65b681364d482cbca3a964daf3c909fe4ac916cb3eb579871d65071e95dabcd623e9533c57cb25cb1872689a6b9205d535bab48a0e576d0ea028175da89c3aa5ecb154fc1ea126c11bc163f28cf1a9f428646aff2bd0e13db8147541d0165d69c6f3a7d797f09c7fc90198d232bd96265760dc6870b3283e89dac971513e3b2babae5286089d4ab972427836a919bb4f8fac6d7afcb45ed7ec90c8d4a8925df2ad0ea358732c117efe2d6d48d831287d7f5b80cc627665f20bb555257a1de61956b75c6cb2ba197ab73fcfb4d5615bab9aa326948b5503d4aa909fccdd5bf19c781cdab110126f35782d7dc932e647dad219be5b)
(br 167
(br 160
(pk 5 19 0x7113effb32128a1799eb113c32b775be44e91a9f1d6a875)
(br 102
(pk 7 16 0x94b74496c9951d9c5a8575411b484fed6e12d5c526d4fb5428fb71c68eae3a884a556498396c27412a50d920795d1e233bbe65d723749c425ae96eb4a9136bc55bb7815411bf424310f556fe635e65562a6a82e21d5e6dea90bd997f)
(br 92
(pk 8 30 0x1fcda3bd99469aab0f86fb707cb6bd664555954474b9fe13b50e65b4b1046a4b96df69555b23f21582edab7159b1b455524b89cff392591ca56656e06fa453edb64fe3b0fb09833fce4660b6cc83c3a87c773da5cf15c900dd7956a99075e078d63b6f0a2bfb3ac30ab66542eb05823bca9a6fb5d6e17992672a89e4135ac829fce43e0b65bb6fcbec41cd3975864aaa2fb4fec96ea3b0deda7c05bf96be903d5682c926a26791b482fb03cf49a894a2af9e29f82d7c386f06e6d2952e746b8ded75ea1c661d69f2949af2b115bfa34762a25f70554fbec4fe2556aadc3225959fe872a6fb1d82eb14b68d13f25f2a1692893a184e2a46837dd64c67b919c4f04f915fb589fd6ed255f3)
(pk 8 34 0x7d904aa2b15c1f36f0deff62413ceb55b43719a7e45a585e0d992f287b439aac689952e329a92fce3455416d07f6fe24f12ea4a7c87ae0bbbe7d8c880e53384d6f38a5939f68aaa5aeb196c8237d17dbcd538315aa558b4a6afb6bc671b322daec1b326dd21c5bd59ff713692ea20076ba82096ad766536ef8fe4e19cac1a5b0f617aa7547f1bd3d865f795a58a1ae87af4c2ad6251c19c5b48dd52a9a8487b25b7519c8b7db5c2f451d4332fe2b946cda514c66db7228e5068a7b56a11fe287c66f36b95443d221f121b98a48a3d887f7368a2fbca3359714955a5621ecda76179afa9306674fc67a6ce47f0a3abd19a3552d28a82c1a68da4e4fc7a96de698732959a52ca996dc326a96f2415235be0a28ed5212fb3fab5ab2313))))
(pk 8 27 0x22cb4573d05ab4e457ca7f056bd1e07b78487c65cb4b6c913ef9053292c7a0f8ecd657cb6ae0f1ab78572da7c6645b947783c969be1f12e099724ce375abb86f271987daf4784fa58441e3b13643bcb683df05b041ae0d95713e0f097166b28eaa23559bc825b6f25bef9d87525e54315c961db79dc3a93a92c4b27d969be776a8abcb25468c83e796c894a3050738ebd8771e13ebc62ef80795f327792a492dac9339332771f1bef423d11d57925b20ab9684e6f032cb19c564c6bd07af39a0b44e52bccaa117caf27a9d4c6088f56236b13e0366b50f505793ba5ab04ebc9fcc69fd95105b07add928abd0187579fd806eb6d84244b1a86f95d1eb6cc94b1d96af3f6b5456ee356b77c2dd28e5fd9a6f00fed1544c65583)))))
(br 115
(br 117
(br 110
(pk 8 30 0xd337f16abb6dd203a441e128aa2f34d586f9eedc2a99e6c2d5f8ea4f72d8c5e914b6179a77e097548b5f1c76bf599f3e58caf73c202aaa7efe85ba96eb125c259d417a1dfa16db93ca12f8298dba1d55b5ed346694ad2fcc68366166ff359f16bed17fa86cd8c63b1271592c3a8ecc64b8a814c69a618f25b19d1eb1075092c76e4d7589d73e8c3a2f9bc67bf75bbe7a96959f2d455129a5cc8928d38ea35b89c67d8bf8de51b89fc37c4baa86f3b8b0ec7525d8bec7f5b92ecca1e349bfba89e694a17f715b89ee394251d8af60a9f939469a37b4d2dc782d40685db7dc968f4df6952db89357ebfa480965a6fb52d9bda5fd7dd3a8abd5468d6b935d627cb2dd1ed297ef937e7bd9c0a4c947a33cbf4d9cf9ea7cfe4d35cb437fd4f527ab6ccc5)
(br 109
(pk 6 19 0x1a68e3fb7bb71e1b664ae9ec80b1d38fe1e75db8a7f56ed181e4d5222f98c4d6f5b3505d7b)
(br 93
(pk 5 23 0x3897ff22d5cf08bee459574a9cd9cc2cf99ebd8938939a6dce23a9341e17b067f)
(br 167
(pk 7 33 0x3f51a565f6ab3e24cf4374392e0f66a46dd34b5c76872fb5416c6731bf56254ee7897eb1ac5eb715e303d6e2d1da1c7a67ac5ba17bac9e695fcaa6ac046231489f3c9cf4df6ea86e4b6e85ecd6bac4cf294b7bc83c3a8ce350292b4797ff78cb72798cf92b5575b8e1f7d342cfbbe12b5ccf6e98dd686eb76683c9c66933774a634791dfa7f1395429072383e9cd2f1335340b99)
(br 79
(pk 6 21 0x8b6b74ea128ce4b934170bdb1e3bd0828ee4c26e3d76698c29d183cf95288f6f15d2bace3e27f)
(pk 9 26 0x670b962fe4b548a022da123942d596c309fc5b425512596cb153e55b717b499b9e4b64f47bbe12a75355990f61cf77c257dc67018b5f63b2b4fc9ab72722c3b4791fa74e15f8cb19b3f8291647478ec9a12a75d28af04b0bbba5d5ba07c17559eca1ada47fa05ef21845e4e1d89c9e13c684e6a56351b6315c573b7d83e9c1257c78556ad20b47916efa374a25bb7b53f664061291a5d54e3b154689cd4b403ca45bcd9e58552651eb9ea7da57cb09bd627bb06588cfb0e5f18b1e37f34faca16599e2d2a9161f75cb61872e9c27fb8de1e694d055f163c6b731a75185f2d22eda0e678465b3fa9c2f25b0f26d18747ad44f358b5235e5f704f56c17666f3c631c6e59a457c48e9e757c9fdd65b939a443c9ecaa2518d347eb55e74a09b151f10a7c48a1e351a3d6da7eb71bcc52ccb17fa33a5b2c493a46b1a678b42d6669c4b74ea1270bc9a0f75eb8bccb61bc1db7d085c063acfa3cc6270ecae7f97caf2587c741feda3e5b53f18d52dd933542adbeec586c76572f9ab4aca8d1e638d25b2d268eb96c745a634055bb71bc2585c3d3aa3c9ad245adc2814e4ad75cb7ef93))))))
(br 152
(br 114
(pk 8 25 0x6316e5b4a89ee8a54df6ef82d9d21c45c05a60b05b692b0a17876dccb4548e6e393782dcbc224165b596e659d45438fb3e0bd431e155c736a17177c30fa98caea756457c8e2b7b8b45f1f246e497d941efc0a8f2b2b9ca6f8ef2bd493dc3e47358555f3aee2dddf3212f0b938aa8085ed566689aae3e251a317c9b56f71bcee14b2825a71ca4074952d78a16a895e5531a5ea97db35463aca8baf2845b7e960784ede6eb2d5b2a3ce45abf96c1da7c275ba02d3c6d71c7ca33dfca7d5e275a155191cb2bc175f8bc71b1d108bd325bd55b968aa71d74df51a33554f8f5962b5)
(br 110
(pk 8 24 0x2ddbc4e5795c8b2fa850705a8c6f058f079f763664d34b12f89f61f3fef5ca9a882c8d248dee5990bd345bb5bee4b97dc4779c70bd37e5e15da81ebe1ea58d26adf65993e629f36e2ab18bee445c11d9d289a91d04e564a3a796468f42f33cbd83d54d3b10eeb97ba309f5e35573d5ac7f8a6af15b9cb3ecc8ed96242bb5259f2de732d8c64b0244aaf095daf4785e0f05bfe12fb97c28756c56e7f1d98c9d995f84ee40df8274b409cf41e4b1896faa1297892ad8e3f7dbaa35165c6b899ef50fef5f96aaa99737cf517ab)
(br 84
(pk 5 21 0x34cbee2cca6e6b07a5b1d5b95ed2a8c4015fbd4620a7cbddd69be01be5a6fd1)
(br 86
(pk 5 10 0x1a4d650df84c9deacc83c3679631d1287884e6a97)
(br 99
(pk 6 14 0x5ee9f3ddc4e38cba18d100439e2c7e4972bf8cfe04f1b9e75c71b51a9d58db9aa357f8a6b9f78d4d1c6b747ab3f8ecde4bab57f99)
(br 106
(pk 9 29 0x137ee6a3b2b18cd6850708ac95e31819dc7f6be3c6aae01e15c462f97fcaed3355f12ee5367771221e564874d456b9535b674e32b6adb8d57f9f66448eb4c6e32f8fb938e9abae84ebf91b3a46a337c5bdf930c6a17cbee9be612b47b3ebff5355296eadef95b070a3230a9acc8d5a314f55b8d62ab9ea264b8af2345cb6f2c97ce59f478eb5e0f11ce5a65742cae2ffdca1f09af1db75df0a39ff87c2735567cdf9eb37d6ecc9686f0f2bc9917f4cb24d69a89d2389b37cd3a102e643dddfe226cb08a344ec651289bdc67422ddd786cc8d77294cf7c87d58809c9d2d04c0b01518d325295ae1158934affb8aefca169b52fdaf35517dcad1ad36e89c54b27352b3784a679c719ca1e369481ca54f6f977ce562ad40596dd1adf87bf1e6480d12bc31e27191182edceb51289ee7667afc4e732309d96e2ffa92f09530895be56e50b4daafcb65b)
(pk 7 21 0xd4ccb4c9c4b6d2b582cae5fa597c27a2139b32613a8f106fd8816a509d1e7c95d58affeedb884f96cc996bf3a3b589e96e1449c982db5c11a6fa02e2948c76c20f6646bcb5894ade7f42449cde08cd6030f9ee6abdb8b5c2796d995b8ef5894a3a9beee2a44c62f33c76b72bdae71cf9e91b4a67)))))))
(br 157
(pk 8 30 0x99c9177ec926bee034dcae0b238b4762a9fa2e2fc62d60b328fb2a704cc57c266a96b265b3544a64addee332535f97eb466896942505b0608dbcb76492560caf0948ea747b325f37bf92debcb7fd1a8cf0566c0a8f7e1d413648f9f992e467d69f70b60cae37af8fec92d1f72d37bad93af1bc67bfdec7663f5589925f7b8bdbf9396e6237b8e96f283d5701beefb354798cbe1289f8ece54eaf6496b29bc6cc244f967eb248b3247f58af8c5fa4b8755bb2f2c5)
(br 167
(br 87
(pk 9 27 0x28430afa9e2a1d6efb8283b696a2dad1166d5217b2523d795ad793dbef17ec4f793a444d9d1ecd2ad1ee177ddaf71d2942c1b33df1a5c72aa444a34d6b2553199d282c97f8974f71f425f3ddf60a8f1399e17a4627aa5176bb8da44ff6954ee3aa1a9635a17b8d7d541372514757da4689959282875de610b48395833dcb112fbb8c82ad1754a9c2a3b9253e2f3751d4d5ff5208282756c95a6a9157cff0fbeed2269ad329d05f5e1d1ec97718754a1d7eaf29f9b629d93af06e6bd070f6d56910bc28970ab2fac786bd787b6072a6a24badb357dd070547c5b15a1ed7516cbe56b0b8ca656aa42f2a6d364b2f5208ab3d345f3d62e0c12b2a9f50b555265fd71873dc5a49cf41d830bf4ade30ee8d76ebead23b48cd682a945dc6a7135429b6945c4d8274ca56a754c2f3d5a482ad4f14351dfd45d7953a0b8e53ecb1e414547a8a0fba32dcfb2074b51acb049aa92cc5cad793deb475)
(pk 8 22 0x2863da44743a89cc64dfacc9644c4f2cb7e4a9cd2db90788473ba46f0966a3e0e0461d413eb446bfd50455ff318f41ebe1535c18ddbc98ca1824df0b9bb013745e46e484bdd2a271a57cc113af2975f51b33278837e9c3b6e047a599565640e08dc522a17aa49726271b37ea02b1284529382a72c74b32b7d5096b263415083d92b73e63d59838714aa987cd2278ea17fe4ebee4b89f0381e0bdf39a5f47a6ce4cd7f8e99b83294543e3b64cb626fac703ac8aa8a02b73189c1eccb35c52a1649230efa96344ac4eccbef04472fb4889d4263593d52382fbb24231a47d4c7baf7))
(pk 8 26 0x1fe84a32625817b39280806366487df24bebc6b47829eef56bcfe05f494a9befd15c7ce38aab538dfc437f1138251a0b755885ec97dcd45497a269ac852e4ebcaafd7fcd5c4d7abc575c85514a9c24d7e938ef956cd7cf67581689326f8abf497a3289882684e9c8aa8cbf3cff01a6e8f6995d647657b0bf5c43dd5e271582d256cf7c91a988e80dd1c1e5164a0ebe5b2852db88c5440f2664c13189e345131037410925b2725b809bce387df7cb)))))
(br 109
(br 152
(pk 9 38 0xa6209fc3d450ebe80b75070f9eeed88efb95bfe3d0b74cc6434385a1eaeb6c2d3dc44cbf6169306bf6dabee661f76afd332d08bec179f0b63c4dc16d365cfed2f5652b89f2d7998df6870febc1eebed719fd8b507bf6641f5d7956e4527f4ea8279b56954dfa3d9f664eb033eceac4a7e887c16de23da67a7dbaefc43d2571f72dae1f51135487acfb2dab32249a479bddc3dd5c357cd622d433d75a8dea80bb64e785e1edd482f5f913692baa4c63dcd50f01bb657a9e278c5231351bd5d657876b95d3b3438c44d46d2d719d6280a6ddb0895d042dc6a7513e5fa68e8831aee7db90f4ee876a5f88d979a9dc6b0547f71d31b79af3797cd5d60b899cafc66d3287ec7c6f5f91d9916a08f7573919fe9a541130e781b916633ddbaa95fac44f13e4d43bf5eb448228e995daa4731984d5cc989aab6caf3cb4b)
(br 117
(pk 9 31 0x168549b061799cf773e78ce5eeb60df8d198cf7b509f3de6add1be87c05feafa366ccdf9798085a17c8c38e6b664ad9f207094175f99c2fdd43934f351fc9f3623e4ce323d48d4b7b389212c1a4671e6f8cf26cecfab6bf7c9f3c256ef5856750e3c68b59960c9a4bbd53ae93cd46dd7db3e6b0971accdf9a7067cf12cce1f58a18cfbe8eafc324731b32d30bdaa33a02b121db89e60c9d49a1cee4d7cac45bae53e12bfbf4bf234ab5d076a8de4c1342459db37e91bec5a637e0c2d571eb7eadba3afd5fc2da32fedc07dfd6ceb133edec1323dfaf66326a92a335fd4fa3ab321c78d693ae9f1f655ebaedd497589fc76872dff5a87d8d1f7e42a8671c4f5cf28c998d5b6b8bf620f28f2d4b0ce5f951fd427edbb4af551b519e4fd194689ebd9aff236c0dafac5349bf0edd4fa3bf3ca20213150f7dc8e06e7ccfc16fd1e6320223df998a9844ec2dcf8c6ee1a619adbac0dda4d34595c253bc6a02495db268c7831d4788d2dcf87d7d993ac2fc6c05bcf97fa7)
(br 157
(pk 9 31 0x6a0cf54bebdbdc8b018db3948cfe19abcc6f51ee62cb539f4875fe48861635def1e43ebc5a0777e64a871d6fabe4fdafc954bf456ccaf6e6365a1bec4cd41eed4ccae436a8f78f65bed6e0f6bfcc5f6a87958bd4fe33aa5fad75bbed92f3319b0af3dcc9237fd016f05f6f1bc99aa367f2f66619d34d5573ec641e4731806aff304e646dbac5b8317ebe3b47add5a142a531fc2dbc8ebd037131889780827b792f623e94f9d96b74f71f55c5f132be0c7d7dafdc91e6f9f8fbbdd830535d92cb38e43132d1bdf49a09bf22d9db74cce7957a1c76653e37c169ecae8718a7e16eeab75cf20a2fd5aa2489e5beb9c77da0243930c72cbf7d588ea0de863d4dd97157d3f8b5832395c327bdec3dd7c3ab1b321e8c8ab8f9e155d4a1bf322bd76f064f280f98b46cf96414595e6ea5760d0158c38486715fd32e751fd2e2c5afe7f217d83d75f931b38aa751325caf43fd9050ec19bd4fe4937ea235fd6ea7d9633cb25e675eb98d5221be15bf25df5ae5)
(br 102
(br 208
(pk 6 23 0x259db2d4e574975253f0f96a462b1dd3e078ea12be25875fb17d5c19f263ca326dd0b72bcd79664169db5)
(br 167
(pk 8 31 0xf3c18db7b3bee3b4d92dea37d4f8766712cd4c773c4badaa4d71a5b7aed2b73f88f4d98d6e7f33ee8d20df8d2b92159d49704a41f3f912c1a6f635990798d589f645e624b546fa5ed287c769f8755b9fdba8630615c9135eb3212ab5bd10ad681b4db7464a5c1cc187af54fbe4dd6b1d983bcab4824d6eac8e6bd603c4074b83add99212205236f5e18a6b573d59aa27e679a35833bc479556e991a27f260dadae24bc92c1eca89671c677ca9c8ddd0d85e9fa5eb6cc6468ea6ed691baa2486b8da7c1edfdc955adcc7b49b325a4689be5093e7cf1e9fd0d6ec192e35dcf06f5c4dbcc6fb19936fb8f3b32a37cfdba699eaadaad2f34b0bcf925daf318ed3aa9f6b99d991bda86291d4432f96e5)
(pk 8 24 0x9f65a1d16eaa77c8557bd660c6cd7b589866ebd2e6c3244d7d592c977c8469f00a764bebca1dcfc2a56c181825db1525d7a64bfa9d965e94c9b4b8f2b8ae0360da997323586b3f8cc9769443756562d8f59621988ac6ccb8f619f066a19854ceae1556cae4c0df6ead619d2ef96be55f2d04dd7d5b5f257b1989faf88697446725c4c5f5eb07946b1d436573535ff22fbbfd8a2ac1eab69a59fd7b4fc563a8436ab5ec186c4357539c765af9973f0c7e45f128984de1588c77b92abaadb6454941c3a8a6c18453fa7cb4188ec4dd7461786cd57b3f9cebb33792f51e60d1e9f9a9fd7bbc8ad8d9cf095cf66597cc20b52ddd)))
(pk 9 27 0x35ed292e9d7b25d636c74c18545b39fb3ec566cd7c3726c9bfb470674a60d8cc929f5fea4b84bcafaa7b410c892b13ddaaad89ed394d53d72878552f0cbe4e382eada9c494fc4f7eb542ba4cbbddae53a5c74b4f5a20f7ec9b090961c0fbcb5c873ccf52f5b6e4a7b952a51cfb26caa691a9737454b42bdd3d7ef29925636ce40a42a9a4baf22d27c2aca2f4b3ad944b8726ef4c6dd664accc3769c1f1a29e34b4a538e654bab61789e918642a71af935848e87d3f38e46fdd0983a9125a57eb5d4504f71d4518d3dedc15fac69af3d6855a45af562ade548cc1994a6d754bf4174d82917a46513c176bd0984e3a0be497055495b1afd69148d45836960e64c79a4ebd7983f548e9c8d6a8b11b2559c83d36be05e3d5a3be6223b76f3489363ff5b6db54f341696a8a6fb5f3d5831b1d6dfba88075cf1d7281f6e14cdf922b42a84535cf095a56e83c049ec3a8c994bf1e34f283d4536fba38bead64a853d984ac1e83bdccad283adcb47bd382a8e2f8a78316a3cacccd7378a95aa5923b2651ac1b503f75997f13)))))
(br 117
(pk 0 0 0x0)
(br 106
(br 157
(pk 9 26 0xccce5b93af5aa3cd5193c618eacb633064ce4316f2de5bef643272612958b3e7a1d73cc9efbf886be5e878e7322fb2c0d1e35635715f5e64d882e58adfac22c4dadf8eb0c57c22c9325a8ec557aa731d93754a0eba51adeca48751999245b50dfca7da590bd3e3ee3146b257d4fadf5e4fc9ffabc2470dbfe633919af44df37e7dcd5ff5be2c615e93fb73ed15ad374ae1b62cc456cfde1c0e08cd2ea86cd5b4e188472cfb7fe05b3176e6b89ef596d4315be4cb618a354ebd865ba96d958b5f9ad8968e57ec922c2ea0f548964e31d4986c1eb56a85c9fd68458ae6cc7671b525d42e4da5391564b332d8aecc83f1679a6c150cbdb4bd6355fa6aded7e4348c0f63b753992a5b649984cd56abf478ce6339718cd992684a1d486a533362137c9a4d1622c3c1536723321bcd7cbd82e6ad525b4371a6cc487d7bdcd571afc1b656be84c9dd48cfe0b218be432d1b60f26b3383076868d14c9a2762de101bee5eb06f080cfa2719f98b75ee56a1d90df70b0cbe7eb924dc1d2da7ecb6f)
(br 152
(pk 8 24 0x5095c4b4b611cb3bb4d5e18c5a575f0f15e77640f8799674d5c8ad3d2caa686a26599afc4b2358cd5587ed9cb695119afc4a658af45e5cb22cb1abdec87350b6197c4cbd2ac0f7225d88adee5ed36661d9ee328f11a1f5a07b182a88eaff3216c698a1ceedd198e84faa6b0fb8c2ba1f577dd67b8bf4457635febc0eebcd57c5f3b0f95a3cd6bf439dd7b08bf822631d4d066d4575130fcb60f2b667f5742948c167bbee4d38d8c74e57f6e35eb2742b75f0ead7eb726bc2ff9fcd63bb6c0f806960a4eb1355fa8942feeb32db9c4f3cbea2b10d2dd6cb5fc1c5656a58e95f5e0af8b297cd72f5431ab75bbe3a0b1ea0e0aa2bd82dbb691b2b54964c4b4d6f)
(pk 9 27 0xf54b6a9af571bc57067f79a9dc4c192c664ba462764b5c0dc3aa3d97539bcae7f6be346a3126cb15dc83a5731137b8c99b659bc66e2d51314c8b18d5b062fe69fc2b79af9a6355baf075b729f7165a7e21d6896c64583d8941889d2c9f32e3c16b18d8077a319310edc7f659bc96276a13352bb88ea48d1be6648b5965bf999ec81899cc6cb3249dd6d7d947bcd83dd7d35e723dc4d457b1a078b46a93715688d2dbd0c49c774bae58f3bdb7a3ec8d41d98ab83d1c31d781b312bb8b4889b2d44d7de84add59737afb06fb2d87a21cdd56cafba465497558d3b1854b46baa15956abee7f8cef443b6ce396c0f53bf826accb5ade4b0ca553629b54970f7eac195a962732425d7fd68992fadd5b66ec69fe71d3994acc67baf51a3a91ba4dd3dedc7f14ffad0a2dadcfa91b543d8ac9d1a7dc4fc69bb7ebefc0ce0f7d2b5bc140f311ad5c27d5405636457c912f35c6b9e8f694aeae5a0f22d92bf7d05b2dd929562cd15bba0ea24b7973f82992def31d438cced95833dc3399)))
(pk 9 32 0x11a25854b57df61b0bc677ea2b1caccaa5df0ee5b3d5ee17ca8c8555cd7bef3e67d5b018eb75df0ba939ea17982ea94b64b66267062cfe571359ee17bf87d43d2057d462bfc6b705f50bea1f2b4b89ac32e36a275387fca8f5e8d78ecd62b7e8f5eac5e686b22734a960bb8adcc65771b785f2d2bbcc3e03258e9a9b38aa1caf2c65e7c86636652d8c4de4b28be8574cea1baebfad2d95d73dba17adcc64b7df19cd68c37b2c757ddcbd98c99af092943d019b3bbe8d7d12efd9f2bc27e6306d455fce30ae06ccafdf454af0959f6b07a4ea7cc6cc91491636d7e4b2bcbdf343cfca7469fcb47f58e51f77e747d019ac88da5766cb43afd9f79b294a57a5b1d33c84e6befd995ec32b11eb94af9f16a5b71332cba23ed1a182abe57b8b7427b27da1a88337e3b3a825d97d778b82fa3d42dee2873dd44c617b7477d5a56e31519dc4c96cb4d))))))
(br 125
(br 159
(br 157
(pk 6 27 0x31f5daf7191654c7a1be6a1fb3233c921bf5ba310d786db5fd9917fad4e1ed19af64b75718cd7abf1d8aea90f9d420b936a1bd999f91b609afad53c3226f3)
(br 112
(pk 9 30 0x25b5efd4125d5b00bc9397187e21c1a2032597ca993992bacbe54f56a84cd2aa7e4f77bcc875cbf5f6ab97b7353d7e6077da54d7bf84a1af3d57314dc6bdfa310957a7f57b207a2cad8ce8c8d12d5d5e5db351551985dfa112cc5c91199c932f8972f5f697c00e820f25aa4a83ee5e01cd42a39e0557a6fa8599ad3bea785499457c327febe22f6b44ce2ae1f855ad6689e9b4797ddf0c89b92354346a78437f638a79578e675d942be6457bd6a82e31758a8d7cf7644bc5afcbd095d64b5cf731a6afdf2f3929b4795abe71a33334f22c19a113c4593a72898f8315b17dfcc7c9511fc2b463ce2972a6b443a5caead4eb993330431f8d09c69e7120ebe8c9d48fb2870313c3904ad7ab9549edfd52a3c5469b4785e27fe8745a2bfd03dcd7e6a7f20d0999726669d362785ff221c063abd9aab7328d059cd73daa5f47a6d4f519fd43ae64e56d)
(pk 9 36 0x6e91a6d3fd1ebf7ff162bfd2fc9b2866842f0521a8932ad81ebfad19966f40f1f945c5c82f2b52fad83066ad130889d9763866afa425878af8081f5b6513a8cfed2cbab40fbf5f0922d57af3c59043c54e42f738e90c3f316fe9fb498814da13275af84aefb4a3bc6ad91a3f612fc3dd98e252342a306c995d7b5e8c5e611c908f76e860856dac20baf845f21cf4786cae27aa4aaa113b5de61e7f7385ebd2b79262c7e2fab50c82144d83317a594e5cc7f64a4682196e83de5c3f19a8486f3135ed383ba7beb0bab5dff355cf69141ddf2ba848fa251a30db2ee3ced203a78ad187acaacbb984477bb6e234372bd94d6ff82acb757b51208785e335e9fcada738b1f5e288e356735ec0978b68db448b82d753c66bdc584cabfe876639cbcd448b5690c33a42478b6d5e9c8cc8b21bce9c35e2f29c79d9399)))
(br 163
(pk 9 30 0x15b56fbb221229d5bcdfb1474e6caad044c7199160a457371bf74e2cbb32abd3cad9baa765dfa4ba84c2c886d9ae356d76e764f10f3164163d129f0696b7358ed7e62c495a98df71b6b1c311c97a65753a3e9e13ab29e3c96f7e08f4f56c174145694c76ac5e5d9208f4ffd1b652b2ea756836fbeb38b6564aa8279198b07af673414b6ea33a9daa6ead6698d9cead4fab51592ee6aa7e22dfb5d214ff9c3451583f16ef8ae08fda7a2a0c8f7420a589614e564ac62cb76d2c935afc9211df2035d87e9fe132aecec6b31d7e56d23b095ba776518f168fa262c477330ca7e5da828a7b5ad96ec6316974453f8b58ac275e51725d9d8c60b7fc63998687bb6bd4514a7ab69278a7b8b53994fbf11eeddf6bc7344d35a25b1d1e577fb685708b6956450f21b2aaa486d70f95d13cea0abb77d9156bf5459b8b32cfd4f354b35adc76bf1929f9f)
(br 156
(br 157
(pk 5 20 0x46d3dccaf6bdb4e50ead77c141753edd7caf64331d04661913)
(pk 9 29 0x73873891ce29d1625edca270c6761d3651178743c2ae9a7c09d3467ac120b9c4e9b4591afb75b47fd7a840be5a4b57571e1a083c0691a6df6daa2366bf342bebd0c0baa6b1b7063307ff5e14d79d269cc6952a3b88e58d1e69af85f31b933c2f309555227478a5e3445f12857ba96da34bfc5143149ab43a0a1933d86b12aaddaef0be55a8a262719b1cc30923f8ff4719c0a57b6aeba2b692ea10ef5e7cb5d2c3ff5c4950b2ef934a2cab6d8a16d63864d7878cd83131b48b7dd1ca07e5f007393585e4d4bdfc4bdce96d14b231372e69fb28774664b7c8644d7aad1b62cd83add7a9fc2ffd1f3dba9adaf0bd6e6cf14e29a9d56d9ea1e3fb1c8bf2a113634e32748e9f1af6e89c9739fd54243a5865f2bd19bbe26c1f1c12b5a446c5ca1fffb6e892ad992ac432178af2ecbcea956bd4aafda2454b9949dc623c150a1df91a350edf3890da857e2fb5734bce34d1daf287092d60d9384b611d8fc1b5f878ace69fa6d1ef0ae7984ae458d347eb9d92d533d4d7d2a2a35be0c56ff5e1124ff512b0791dc4735f1d8580db47ff91319d3c11cc64ba7b698e8a72d78e68ffd11))
(br 165
(br 185
(pk 5 20 0x1ba07d6cac81d3da3d37eaa36995b5f62d4261c53d6f6b2da1969374cc4d4f)
(br 115
(br 152
(pk 8 24 0x1762b6e74239d11cfbe5d8965287d47cb9e93e5f6a1fb8e764775092452f1bb360750bad8671d128d3d235d8bf940b2a6492ec7dcd3639d97a98d34c36931c8e63411ccee30af98d869b31dea9a1dbb2ec0c5ffdec8e7fa1409caad515d9bb05ead2d4fd76cf5ca9b08a460bb755aa30d83dba8bf45df1257b17811bf602416e8e7fb140f4d917ee13b29554ec3730929d37c28ad8c633baf)
(pk 9 28 0x3ae3da60f7a993a4516c36cd2398ea131af62ff1413526b2a289e4d0f6f9bf2e7b098e1297eacc616ebc6edf8a88eacc7fa6e85c1edcccb5b2bdc4ef861bb877ea164bed6695e61f3b286da39eb7b04fbf0f3b97f830dab5d67af139d913f7aab5c516fcee12ab62d9185fbf60c15db6bd1e63239cc9b44279fcf73a2a0a9c9764ab5ccc6fd09fa29190fea47079c503aca03b54e84d697322c6db8a7b5948daaad7ad1bbe09a5ff5ca31f89ea74ef8a8287c775e6181bc8ccdb277c230e7d542b3f69944a7ad19eb8328cefbf78b9986f55485e1b5908a5e59035f8b4adaf4ea9fbe5fa4f19ae353a8dea4f716bd0481c5449287f564d35f35f839ec31f13372546279342fa3766ebf461479d6be1ec9ad222e9da449ec4bf5e55130f8af630d182f6311e2f698e8451dcceb51879f745b6eb4d8627a6d3dae7af60ff50f5ca9a8d4df716994e1e43f382ffd4daf23c93f269b623b9cbeee2f8129370b814b99d9d640640ee21ef0d45babda6c61a3318c7a67587a038e78fdc32fc0454897e8e66b0ab786248db4074ddbad54daf6f5a139cadfa8c345a7074f))
(pk 8 26 0x713f75e718aa34b9cb2b9de6c96e8e6758a8e631f8ceb2b4eb9243158d86ccaca551f1417ad1bb35f64835a2773b2bcdba18fc6e2f5318290515cc4f171a033d6dd56b2c6bcf0c5fd2316720add7ad123b2977648dd207e45adb8c4f713997cadb1c6647a231c02cd958a4ba087bd2f55934a8d68c92a82276ba2e51152ffa6b9c636ed0cfd19b2a294df6e4a1e46dacab4bef51324acb9a91f94979695934d3a627aee370ccad785559fe5f798cd641e9b35c1df8f3d22a15bb4fc66725f60cee12b9dba62ddb152f897bf0aa39ab970643cd7f33939a7b8a60c1f044cad5df148dc663a70d4574b750dcc25785e4bbac220f51a78ad61bf55acbd44d5b354fd4e6353ce6bfa1)))
(br 151
(pk 0 0 0x0)
(br 187
(pk 8 31 0xbb306729b69b486abfe54d9039eb837184a4fc0c172ee9f28c5ba417e2cd29fa68fe1ee2692384bd4eaf8e58db460c76ff79af4c6cfb4edc2edaadc9b861235d771b06353adafb7330f3ef51cf4a9d5aca9b0fd6a0a1f71b3ee76d7dcae43539347656e2ad4fc6c7dae6168f5ec1ef3a7801db8f5eafd51bfb4a6de65bd3ddb5ea9c1663078e98e4c1579dba9e5bbf99807ba509ccad922722dc53d98ead785ba1798583324e5c505f6a02c59fe9ef4b3e331309bf0e672c930b687678f23b2e035e98d7c73ad7998382dd1331c763377)
(br 177
(br 157
(pk 6 23 0x3ad4f7dc6cdc605b9a8cc98ac58c5b4c6032285c8be6d51feb6ad115cc5a4776d0e9f98c366a6baae186466820f13)
(br 185
(pk 6 13 0x26ee343bfe47b930c01c033d07ed4e3973ec7e87734376483ce91fea1b4d99726514626ba64d85)
(br 115
(pk 9 34 0x34e2d35c608cac2ea27c8a416e71cee6250164a6dba856e8a29ed9d1a7162a0f4db08aea42f0d937d928e47cfc80b25a9454f14979a4e9c5c8ab9cb5aa239ff1931e8afdd2e61d4c8e61348e75fa8713e9d31a5cc87fbd71ff73e21bc31f6758b07a0892d713b9d36d530e3f289a179dc3ae7be03f8a2b54eec621c62c33a31a690ed417bf82f8f7dfd4610e794e9a2d0d85e4df4731d3c7f30e285ec97a934ca3672619fe3cfb1287a007154534d343f239ab09928a64e91fd366c1f8ebee4787389fda43a8e8b440d44934e4492b0782e14ea3c25348fc477f0dbefc64126aec497e903b8c9748caa2777c8a3669e2698bc1e7ab4d1e0bab5861f8511df2fe27bf5a38b02748873c25353989217a6c4df358a9fd86148a51c3fa7df9a54f411add9fcfbe4a1b9ac6d98b4bbd4573f7d819a5ce57afcbff93b9458d140783)
(pk 8 25 0x1c4e40fce58bbb8ad2211b15c8948b04726622f2e392d2ee3c6cd7ad271bcdfac941318fe9a474f6193b1a7db22d544fb4b8cc3f9df1e563f96e90add91b8b0298cac8d73328bdf38d2b0ef874d93254c5d68fc0a1e86f144761a0703cc6edb918c6efcbb11621dd9508f7ebc9dd4603057f417aa9ee3c1864b0776446fbbe4e3a3c97416bb2b9d8715a7ac46e4873a28f5eddbe432fd00c75c5aa9b2a2751b5de6e765569c55b25c81dd68f7e864432acad773bce2bb36961988bd25efd360bc53166686e2d0d9fce23bd5a86e1b134119b9957482cee72f553c2fcfbc31be3353c4e2d0ba82e7f2bd2e24b955928ee322ddbacc60fa7))))
(pk 9 33 0x47456ea8d944ef57398ec935b554f075c5db0038794164a6e0a724ddfead0b7d40ac79afb30c25a6827fc58c5d3ddd368add6d0ea8cc762c9873b764bef484522addb74b5432edbed01dea750dcc6a78749be1e9fe7cfddba0a1c7cfde2c0bc59205f0beeda39f49c72a36b08c5cd8ac51ae0539b69fea7a1c7a613a45e397316b764a46e325cc7715da2d1cc3392653c5efb645db0bc2a0e458572ebda095311da56d3b6c67fcf5ba5662c4ab6234acac53ed8bfb40aff2ee9e36a4afbd11c6fec58791248b712b6498573df76ed09427c89511bbf14f62cff6d397d98c14ec048bf0cc6a34d97f6f9f5e8557e661fce57e2a8b69bb8ce76e051fdff330667cb9b7018b6ed3d916d5718e97b635fa84ca364c72ff2f7d4da0e935487609779241a37189dcedd65a23fe909b8da546e731865469e739cddf0653da6c94373094f0334c228e6b1d806c68add050db3ef557))))))))
(br 121
(br 159
(br 152
(br 160
(pk 8 26 0x535785b496193eb323d1acae3e0b15d58d64fadb0d68946adbaa7865c5a596679a6d78ef33d996e87e7f8ee846b645e16bc97ae0b0ec7d5b97088d61db52bcfa1f95d55c3e3f95e4de589996fa1a36d11447799721d95e162bd2e08476db705b572b6e91636d449e44f88b50bc2b76d39d5d5b639c889999821d9de7165889f4114b05e52096ed73e411a88de87cf3b08761b088ef7ca92f08f42d8d63d390f8d63d22ce43fcea7adb2ba6f3257af7fe7c8d7a41a2635abaf4cce5b3e08c977634dae5e2bbf)
(pk 9 37 0x21ab57b38c141d37698c43f06d13950b2caead2f25e53d5da647596ab138ab22d97137986c32769bb5c1ab703df5a6410b77cd372b24750b3e21cbc6bffccf5941bd07f43a307658e2d79dabbe40a56575db4141c36dd65ce4dea2b2cfb5ca11daac90caea14adb65c1eb13967e1c1318b9c1af350b2caeacd5dc716668b2cbdef8f8a304ce1bec4ad466a664d477d09626b6e055783c72d3a2396ba2c46aba92579167208d6d83cefab471976f1cab2c6dd5b2bd5aa12388e15e9f016a519ef88e2d4a12b47838ee1653df2d7196c48e721467089ced416bb1ab49fcac0fa304a24d961a28609ac82579ae89cac5ae06da518f0e3ff13e87354dd5a3ddb0ca6cff69acaf46f1f06b5c8ecfdf830bb8af6565d90fc6d05b9b1dc7da6d5af516646aac439fe0b443c862bbf394b))
(br 157
(pk 8 25 0x1ff24271fe7e4cb72bbe55e62ba1877f395301a4ef27dada15df65e173c349af4da08cafff93f8737ac55b6e2df2fcb321b3bf09b5192276eca45aede6825be588bbd2ec2e434911b466cb79a090cfae33e79928648b16e4dc6827d36656cd64ecefecc96f5a35577204f736e43078f5c682f328df4ae36b5bd85a41649bce47e79fe1977daebcd375ecec7f0baf15d963fd6c3db32ad5ec3a8f5af1b1af05af6da0abf3e8645a2707)
(br 167
(pk 9 24 0x7625f101fc562e76aab48ea79934447b72c4bb8d0a5091c7796806d1c907b556fd986cdc6e46489b4d0771ca0f71a85fc19e9a883558d28f7a545ed2df23b4de950be496c9655b62d5d8234712d58d49a7e5ba64471692dc8a1e3aa649c8f439e4c95b8bf8fe0f2df4d69832585e0f7c95855d9b555a06e7f16d086b680f696f0b2447ca5654fe54c4b7217a1847e26bb888e961793de48778c07a5ab6d38a19a9caf46ca913e3d0b47b0d9a89c34d13f85d56e9f95273f24ca8625cd52c4df4bb247c43029836ab28539215bd390d9533fc0f978d728567e69a7e1f16db6e3d987501fa2e25e4297ac269749c5444f9cfe8f23d2ca9adc4881e7fc2440d86e54ce436ac5b90c1e54acd43676053f8bc181cf4779ade14bd7a1f71e953d7b79b9d6eca2616bf951dd0be8530f8353707b4cca826d0a69e0c570706df564ad2a5e87d361fb4dff3d6f)
(br 117
(pk 9 25 0xd3ce5a39d2db5f2770b5f3c1e43711b49d5c47ad4bda1886f9e8f078db3f27e5accde45db5152b7cb5d6e2d679f2cb7390f29c4d72d7f195b49f9de6790d964e09db595bc3ede5428d3519c0f6d65b289c2f1be355b5c635e2cca3ce76f19ccf218cec42a153516b5f2ac4af0b4ae0bd2b482b620f3e784a7f219975f9cbc89dceacb7a1378ccdd9f41e275ecdecb6bc69c4e286bd963ae36651c74f9c547a56739de667b335c2cada2c1bb9e0586b685474d4327d73f18fa116a16d58b5dc619e7773b3bebc8b4b24e0f0cf892c0fc1976da4d1cd47782c06cb3b945c4eefa1f5e4a2cb2709c5e219f396346fbd95e58d09459e15f15e6ec770cf89fdce4c2be750e9349ae3a3edb9fd01e705994aac4ca32bdaf26789aece7e215a232f9d5e5a38fca857921ac78cd21507be8d4de4ce7ca6955be235b205a899e0c711c77106e46d4fe76744af9c64749462f2bd1673a64676ea469dfca678922789c3ee29186faf7f2284cf16c688faeb719d54772611cefcecc87c55f68750795e3d41cadc72ce37609f88583a57f2132715e338c26c2ccb5d3a819c6f2dad638876d728d4995b067df3)
(br 76
(pk 0 0 0x0)
(br 171
(pk 7 23 0x6daf3b0880c3ed22a607bb1f406d5010861688c96d726977cca8add81c86f926406bd87e510f77ccf0d7475e72167893b5eef8d8e4ebfe69bd3fe6a036d15561ad3f0527285ac1d83)
(br 112
(pk 8 24 0x199368ada8da3e5e51a1b78c133396278af923a0f654b483940daff998213e5436bf8a52d218ade4286a4b6657bce7b0618db9fe4b65b4899797666e799e50f1348e4af65a648bce64b4557b60d942f21be7979e233247fd2cc92d963b1fdb663a2ae25a91a0b69a599218287daa0bb2c55b707ad42348d7b338d4e2036d00f068f1982cacaa4b578a12a64b6a0b8d0dca10460b8ab99d21790dc46bdb2c6f89e3693b25b856c80c168d5ed8335b2c26c1abc7d577a42966457921789af56e199571a919a9990a9f82d6ebd19f10c81afa43a20e2ac4cfb44e23a1f0b595e9d86c05bcb323a579233b2b064b0f)
(pk 8 28 0x4eaf5e6b13ae7ab77c675e53f29f38e5a568bdfc86ee29fd0b5c6bbdbb6bd12f2d2a4115d21fd79410df5cf77dceca4305110d89d7ae40f1fc29caf4ee162b8f0bdb59682db51a5cb8455a2a0fcb235c5a4d2357f5e7251e9f85a557b5710d960f09d5d422b988ff921fc29571b727e0d0fe1a7252a5a1b3255d1e4c1687c54e4254fd5d96771f6b2ee72b9fcb592cc95e7705e207d5edc574fc4c2f21dcf0552bf6844a50df664863d46b2dcf9413850f028b6b4431535bc876add7a3ec8c2d20a1f6655a775e4ad579a6f6178ad0c77270789a582d73b515c9d6f83))))))))
(br 156
(br 157
(pk 5 25 0x6d3282728526a5ead35b7b8d4fb74d41a9f82dfd6ecb56c328a7d1fccca7c995d4f)
(br 101
(pk 1 0 0x6f)
(br 117
(pk 7 25 0x7392dc64b2b6d7da6f2186efc3c8455b5b8cd4437f1cb8de331306f844b0b12fe48e19019a5978a73affbe35afdf47f2d0c7c427718af793e9314c3635cad207d09ce4b697db68c744a3df3885a630fc55935069a5f4377e06915bcd4e2da069dedd416ef80fc383)
(pk 9 33 0xff7b0695d1b63d5e5ff23a7e6b0ca2b8d1e823eab5181e27c68bac9fdb92ea1693543a6c747d1be0ab6c8b43a0d5ba7e8f6d043e7710bcaa6a9189c5787444f1302f1ac8d78513265646bc29caf6f9456b9f42f2641947766ad87eb21e7ddbbf8ad2e9b1fcfba4b2510f4b288cd653626653a8b617a09a92f067841efee841232f38341e1797ba5aad7536adab6bbbe759674a5bc22625f18cf38c109562bd85e4d13843e25ebee50ce28ac3421e54b0ec27c344736e41ce28da20d1992c1e26bd355be0dbc5a5e4970b40483cffe712b8ab0533dfc9ab70792734d3ead09a7608ffb2158db7f0d19e179544e2781beb812f3e181e961af24bf91c155ad2bd99e555889daad713d6ea7c97df20f841c7e77f13a0bbed7258ce1beeccc625a6e51c74f936dbf2e783fca5e70d4fcde0b289544f2bca7395a192e9b3b1f7498c96c18f49a87110fbaf651f5fcdab74557))))
(br 165
(br 152
(br 151
(pk 7 28 0x15aedb40bddc86df2f45bbb348012ba494af13da6473fd640ff38d32e991b69219a16dbd0e37a1853cd9e21e528989df392c687cca14ee9189158ac3c436f7da5c6f2183ec4a20f7da928520072648ef36987d8c82078facb4a2aecaf21a8499698c5950e12a49d09ef33b97e3e1a18ec55c77ca2eedab2bdbadbad769219f4ae117cab576ca27bcd070c2be72d)
(br 199
(pk 7 24 0x299adf9738852498c81c6231e6473068a921f328e5970fa0291a8f9d5a33aedba82da318cf0a3251fb0eb7214cf31834ac3fba99a77d302d914507ef7e11abf7192fce435ee8aece3949e6655cccd08db96f3)
(pk 9 28 0x28e9fbc551829a0b01b79461caf23c86f30695890ad8d07b6c8e379d07d8d6f711de82ee22b791bf74bd0e566a26df91c274c7705cca927dcc63e03688053b9cd18d06ab7ecc6d713d05e64738e65118240b9961af6873bd90fabb452ab9cbde95195e123bd860fd8c1ef891b99133a646837a2b397107137ee636f6bbcd643e87524d42586223b66f41018eb4c1a6ab17255b6a49df4b759708d08159e65f2c825a664c421a5efba25673d18c5aef3090c63586a48b564d597941f32f0d945aae07ceee473a6ed959a7867157c14d05eded2d3588c78c1fbb51a9ecd2ef0ca91256691dfad4f61b88f50eeda8f9e883f635091c69e19478b2dae75f3996e791839f041f9eca27585a7e6412412bae4ae0b7dc3c8db318441f3a5a37849ceaddb77c4cc75b0b4ed891ea1d055b7dd42d33191da9c40de5dca84ded3b269a8999c35da9f9409b96b8bc9a06e33a8c8396d26587caeec1b80b88d6841fa7dec8721d595d3788b4387cad64ded333c8ed47dc4834d5f61f10a449a99f422d23b2ab4ebc339d55a562e27a97816755d84e08790eb715ed43c7f7654dbf6d)))
(br 167
(pk 9 28 0x130a11f9a55bbecd6bc86723322d9e894387e7b5ff71ad102a383fec4d93595b624b5e4721bbe970f8cbf69a2d04cfca25161c68331446d171457d569f776438352e5df648d56ab064aaf3679e609d2a25da6a020f237753758b4f324ad8def9d99f6e2b3cb229f958cf29a4b2d271a34f9169e53f9cd33d9672253e8b3ad66461161a06e0df4679f7cc71e9c328e52601a4d77a4cd1e595af22a184eb66bfbf42542862d8ac9f19b0d794d9af0d76ce43e0a9ffd9b615a1e349a4f029679d9282918a9d2f913a09af19a6566d9f74d0f2ca06c154fd267b9d0594d5df719ae4d23f307854e35da9e79a5e9b83e976c66930f29e3c9a6b60936ddf3ed34d3afc181a1b7df53c2b7b0f20f7989be93f024e4b4a35f72a675c073ea1850f646d6855a849277104ab1984eca4c2a1b4401ba53416c1185ea9596bd95cff70f9593dbc2b1424c15ce82ad16b0388b26e18a9a55435c59abd9df9fd6a54f664576a1078e7120f26f58a95b30ff18142fecd3a9c786191e74ea9f8905b26fc89a4f3af5ceb6bdd930af9cdb1565d4e750b5cd99ae0a2793749d744277b049320fe34f29ec3b121c9abc8944769106ab53da8577942b4dbcbdf6d)
(br 117
(pk 8 31 0x19b145a555d914cd8d0ca92bcabfdc68b5aeeb42923911bee9f83ce76f19852b7d9881ecf16e89c516f13ae0ca8cd1ad3caa15ec27b1784ad71236f458ef0128f1f3999bb3ac1a172b7421272af6dd6d147068aa159665f46dc3333960a7646d2b24e92895c5afba7ed35ecda38b4b6e651432c31b03e8082edd0cabab22e381971fec863389d7b1bda78d4260d5daeb134dd8da569fe188d5e6ce59992d27857993b83d015ec533e95c6661d1151b5a5468a1e50165b7eea1f65406a12b2b9c5a9647cb3a4bcdcf1385474c69a1beca71152b355e5439a17e0d7b3e8b58680932c9a89d86a15ec4cfacbf3)
(pk 9 24 0x1f665cee6b05837390cccde749d9d5b09f29424c75f13eb25465e49881d922349aa78877be05d2a3a22bcd7efb6836661d03715e8bd79af08c51459525156ca4c81caed7c53adaf9ec1f2090df24ba7b28f7d7b3a7d548de0f2bbe55aa9759b592ac6d53e82f919aa49812775ce24b9b729977175945b4826d8ce8f340bb48362d66579e34232a690c9e2bf2c30396e93792e0519b5e0f0cf96726ffb46f3669195eeb3249e02f5e68af9eca7d94a51985e6f2766ec06b5e6be757c8cd79411b5346dcc95b13b226e5bb3b999ecd9643c31444f15faffb2f39accc687cbce19d61e2486be342aba842a7d8575a7b66b68518defb3c56623320fcd82cb0aa495910f4a7be376dd05e5b43df2b376c30bc9ad2a1179cd37877ed42295abe5a41a299d61e1f2bbbe27c1811c04a7ccdba4cefc6f3))))
(br 171
(br 155
(pk 9 28 0x13df1352f4cc3e0b3346c8b7f6a6cda32e65c667126725735464f61a21cd80636824da222f482b9ab118db14d043e56e30532d6c86b9ed786fa465565cfaa340e34a16022f4e9587c67a1be49e3b84e45eb6680c6b070c46ee66c912bb2e75a6f13e8a61399901631e79a33139f5a6a10f328a82dc66db109eeda1b932dd483be9f6773e818eeda1b363a28a83f398c776d2a83c6a55178e3a199e71bb19ccb623b939c78c331dd70cd34560f692a36946ec2ccabb06e32fc6d2061c7249161790383cc6d728b57d01e15332ba7be29b38b5693e98cda4c1fd0b5d3ca3df35e15ebde17d9924f7fe89af6d116d43bae1d10e7b658a41f306c981b124f715c53271a78a227b66bccdedc370d42a9e24c1c6b1846f4c4dc9af64460076ba8283b5d3653db4faadb4c1a1e1f9e1b335e9d6a25eda5e6cbe12a39da4994dde7af2a6eda0ebd65351336f7c73ffedc9b7e13368ca4ccc33a78d628db5b264360f04dfb5f9f)
(br 115
(br 112
(pk 7 18 0x6c3f1657092abed990e60b5b3e3953c758b06a689a392a82a3548df1341feb3d3ac24d1338f92ebd9c42a5e6347b3e9f935c633b4fc904a3c66e1e999093a17add922acfb5288547a729b8db07ab0aa68c5b5cb89e31ab819f226b4ac96525dc89b040a55420dbf0a8ff92d771a0e9195d99359998227b485faf)
(pk 9 36 0x5af548a6f96b8ec4be53f1565cececcadb14d07e71eab44dfd6ecb5ed3756c0175fce4d35be55afe51826564aa4534d87ead72bd8cafe4eb734ba43a4efc0a4720d0db2c8b48c4c75f20dccfaa4aa4b935f282d34f8efe50b1af92d789d5a26cbdd0d6127504549a3d1ce7c2a17c60ef5e82cb6526be53f699ad183a0afed53514c1ba15487b69e239ce7ccaf606e1782c6c0ec2e53fda4a3c6b141d7e1f74d1b65c744f139c998d9f65a3e9e77d5c1575e3589d92826a0d4dd361e5e1133bbf150d627c4f1e87969bf138998537fec4cc783bcec95499e14ca89dc596cb89a0a3c9e47bc6130ef3a0a842f47fcadceb0b664c6ace253dc79c7a0b6499f2a0dc147d93e47cc05ae0f0ef5ac79cd78f6ea88ffc1dc5db4582ce245ab0ea8b1901cb135ece29aee53cd57b59716905b6656e3a56eb079a68aa5df58b240cb7101f958a8f1b2d3a8eb1aef5ac5f70a9b4dc563f997da0e079cbeddb5ed431ecf8aefceb513a15732ae50b5015dedf9ce33954a8ddf65a680c0a56031d9dc670fb4aa5442c0a0d02eea38e8e647f0b37551918a21534573d9af369b8c23e40e6bf7cae58e902930e87e844dbf35838b))
(br 110
(pk 9 34 0x25e5747160b6b89c24e751c7bcd923a4d31e2d071e99e2a36c25e1389ce4913ebc81df22ad6bbe3b3e7bd9d9a69cf1e2893c135ee27dc9134742dae20ebe8d0c4d42cb5967c219d198982d46bdbee2a123b371468439efad36f34eabdb5c55b1bf416ea8c43519ba25970a0b10cce076173f923306c5fa1f38cc97155edba0b51a03475e9f8563c124e17b6bd0c6636745aeb233873d9f7d0489d34d5fc3ea09d8a68f0fd420d19b353612359a54dcc6159766a6c7453068cc275e9f89c9b58d967ce37a6acb77f323af3ed35ec9719a7b27bbf7d916bd3e89c50e8fbac84851ea34667f33c532bcc8760e719ed9f4782c0a9a3ef99c6fc1b8aef89c8fbda8596274f1d65550848928aada348799391310f25467d4dd7acf98d1e4d13d7b77c80dfdd98b2f675922bbf6656576cfdb9af57)
(pk 9 36 0x57346bfb595e9abad3debceb1b203f3af57b1b328c10f621f98d6856e1333dc522319944549223346bf95327b72279c79cd6b7c91aff351452232f46fd6854a1d145410dade6c513febdf49222a51ad911a34faa113cd654df75eadfbf7e0168f5be57a27bbe160279deb65c99a34f20ac9fc563c13f8b65acbcd7b4054f47b19c5dc09f8b046bd77ccd2af08ed14dccda7a0eb206049c745ce7777d43af47af56e63272bab082d7e2c81dba95de6808ed1eefac8eabdd269df0ec452fba7e124f23da21e83b0b45ac7f33317e69b9f41e8db52b8fb92032ec16c8a38bbd1dca79dbfe820489d9c4f79b7520f1939bbdf56cdcc9c63a8f0e95138349a0ff141ea7c8d1d09e2094cab47b249a2733c54660d6b9f6fc0b09d5db9dc3fe2c0c13ba71f981f12b7a7ac95c9ac59f))))
(br 155
(pk 8 23 0x1b4bf7d1b4279734c3b442765e122dfa94bf7dbb38a8e52fc75644aa3147440c7df33b997bedd26f6add0158806772a0f62ad38a05cc63f2c94c03a2bf081cee544cc2f34d95e1a4681a15bf8a09678eeb713985f48a57818d3b738c557fb0bc0b899b3b4aca678445a577dadd4068599136035bfdf58f08c6ee77f33ce264c827d7bf35eece3954406db4f006a789981efcd3f300f8cae54e50dca986c9b6b3b82514af5e9ca232ec442d0d664cc53e2b9cccaa276497b7d56c0b476e653ebad3765ddb40efb43ee51e40981dba48b5d65caf7db0dc27ba65d0ee4ecc4c2550925695aa53099b5142e5ff7c9929e36839f)
(pk 9 33 0x2b06bacb4bb5913bc29b4101a1d2341c4dc615dc3416980c35b4241db6b8b8b5d1a67a8b68ff888b5580c4f4f3b966b514c3821ae9f9616ee8767fc97994f6bbcc8b65ab653c4eb4f7f13b75db1247365e7c4a2328b94209c69f97595691b222072d125e6cd3b99866f1a78e4ede7c665a8bbe064d6bb64b8dbafeaceef33bf4f7d1c5aedd23aef6d396482e33510ca29a5f4494f0d74f1eb68a7e5f2c7f1e50e77668da2466c928ee8d7a7aed96dd43cbe5db19853d55fc66228a1be249f43395e6aee640d3e7a2d7000aed04b56edb8b054d97667e4358dd3d44ccc11cb2e1a41d302c38e5dc007e764b69d5e8cba89df32f36310eda54238da9fb9ccca9476a91383504c211f32e29575125ce2795c6b70a725a4a0ec884f16091d1513b9288f2ae865e1799f51592577e3249b325784a4ca6d7e1ec06adbe57b57524a15e1215361a39c5809ccebd3c7aa3cf9942dd1c24c257856d01454c121a00e2c2aefe743879bf4d83f610e8692e57af2b236f365c72ff29ec67d5e816294f270ee9914e4557ab2ac27c0ceff61b30f6477db3e1f57))))))
(br 115
(br 177
(br 117
(br 155
(pk 8 21 0x3e45f890f8dac82c543a95934063506abcd5a2508fe73265f626b645633d40686ea34914074df4565ce3935d7c4576997e0d6989514382cac064d0f8aa59a4c61f8985ea14680c2626b7f1ac4e2966915cf3fa8dd7441fc52b7942536d30fd42630f8da5b21d2c38f155944ef35c123a84aa3df13c87c92aba968968a546325fcf392325b880d449c4dbb66f2b511b518252c8a16ca26574b6030d0b4271d49795259369d846b019db8a6326a9c4e1f77)
(br 159
(pk 7 19 0x2abf354b34cde364941f0b73ca03b2e39d9157a385acbd70348a53238b556c4e3b156bcea0ff7c47a22b83c96a2d713bbb3e69378b54573c4b35ecc4706e56c4780f13892d1ed3359465a0beb1a443c1ad775a86ec15e7a71bc9b08e28d6a562703)
(br 171
(pk 7 22 0x5183647bb94f15fc8ae6c59a7370762aed8b13b2d1e35bbb485c24bd671ddf51f109d8b631d6d71b3ba682c57dbeec589d2f7fddb0583cc6ca4d5dd135cd314df3eb970164f423568b5c1635938ea65a89acd77d854503048751ebb62a3aa24d0799f8a770d35c1b0a55068a6fb2b0eb7e0766798d5d185adc4751f)
(br 186
(pk 6 16 0xbd2c278da6277eb5024e9e9ff23b1827ec6bf712e3c3d0f3ee22d37d848e3a07e96a7d2f238e92407447ef3a3cae562b452634bc07144ba7269911f)
(br 175
(pk 9 28 0x351ae58a3bc37cd3452a705877bef9cc656a73fb4a8d1a05ca478a451b4b8763ab8caacb1381b2073a2a874bcae7874d963bc3e0b67d1e240a4751b2c3a87a8914d43631f6fee454d3ac24ece1d5f257350fbeebf5189c6cc8e0b168d7cb9aa48bed7e1d4c64d438295b4c9451e2f102e669f7ed9af587e2293ab275c387c87fb4df15b26e18c4617b4a8dfa1d1f91663150ad30d79c74172ba4d02fe8abef14a2fba2b4d96e21e1e80fc37dbe748d0efb5a9a72f1687d4fd09f68e1d52c0522972557875343abc2d77dc4e067dc2666e967e96b2ed312c7c4bf9075784af1e8ab51aa5e56a32b82f2d050751b7dc0c3d259863a91fce27519cff6a9f2ba9c4d9cf56cc0bc2dfae7132eb1b1750980dfcd30fa383e2663da7441f352b28f2e6301bed9f28c993628060fe2358761)
(pk 8 23 0x960d7ce8762c3aa3bec4716a5e4d69a588f0ad3ca73a2da1da74e1d69fcc50b453c0e16bf54ee36071fb161b90389ae78d86cddb4bc4ee2f913438f5430a405d1c81c2547bad73d3224a097b6c34781af92ef56921f47a5aba69cb660ea4b9bda15d06a3a5b30d9ff03816880d4b262297fc992247340bab0d0a5a5427385fb61291b46291496544df69474511f16a27f50a6e26ffa5ff611c4c3bf0d0a42b4c76c2a148d9327f5109573fac7aa0766b9c47a22a7f09515a6c0fc448454b7da35df16827d2c8e8a27b6fffdc33ce5cac7dc960d04ed79224f9d9cf53bd40bfad01d5231e1291e73f6d03b4c8afe75a2817d284afba38977623c1bbfeeb40437948a1fb4a0da26914505cc5a028e1d496d3e21e16b0d45366ab4e289a85df63))))))
(br 152
(br 154
(pk 8 34 0x12feee3f6d53fb4a9d86b24950ddae1b5757a8db0489f1ea1dc4361ffdd9f3183428730a06bbc3bff02cbde10259e274bdf6ffd243b3702817edbc7d85308348a577bc297bfe12a49de518a39a09cb89c7450dc315274daa7f771f74b7252ba38d37737753bd53636d2f7fd4908c396f57077e998c7c1b03df7f50fd864f20790e75cab40a613bc8a1a1244ebb657147a2b495d4bd86f507b92a465543a92d34bbf)
(br 109
(pk 8 30 0x289be889a0252b0d5b2b6c3693798f5faa296a44679095c79df606e1be61cf6a7df21268ca262153a4574379dd6ada9f7c8c44d86a30df7da2ce761952a15191d5af9cbb8bd9c88d015489d9c37d4fa7b1895d5b4be4630cb5d641bfa7099a70cece9d536b1d72899c2d355101bed52c37f3ac0d8275fca8462848bec75b8bb369be608122fb4bcae132351a3417a8d62d2314dd1bce0916a5e033794eef5248cce53eb8a9d301bffa8e791939e71c1a477fd2f692b82d4673989fcf53561eb9d74f8ef5205fd9ce1df52fb57fa73bf4e3a7539a0986fe41d23f9247fb137e5)
(br 217
(br 64
(pk 7 18 0xc377f9658a2964701b2ce3631dac49daf09f5c27ad30db3a750f728ac5aff92dff87e80227c4b8a5231275ec89db4d9bc76e29fb877cf263da9bdad465a669215e564f893f22593322ffeb8d5df9c8765dd83bb8e871cd2e034244ef2ab5c4e3bcea4bcb457a756a6bb5ecf65fd)
(pk 9 32 0x2d8f14e969be2d6530cc3a21b163ea6a72310db2d376bcdf35fa79c1bd30a21fe780e4e79ab4c1b2d61a5eca4010b7c03aec483bf5826573b2c8b69aec4e7a3bfe8261c43c11ddcc0c35473ce7f5054dd0e26c94406de6bf3e7e95d13e338ec5ac65dee72396bd537238a65707b2c3625fcf33dc66bf4c27d5bec13f71c81bf50e4dc0da21f0d87ed37708bf5407758f913860b899a34dddb03feed21fc798613e5b6469f6c8ed4722d7dcd4ac96c6318c62d01ebd775acf8db3f52b0687efbb7c0451724df732658897ab0f356982614a7b0943c84589a2d21f91c4052f7ffd43ca46d531892d7692591c3e5761df70e7b8a4e6c0e51c320d690f9737bbf7e1d7464b2380ceedb32232a87ab497b54dccf6ba9c4ebf1396c0b85b96033184e25767918ca62bff3c9bf0ea4817c44ddd6e71ed57fc6b361f25bd315d4b6d31b0b43c033ba8dc5bc76d2dc6fc1f35168492fd41d8574ee095daead99e12fb4bcbfe3f565355eafb06fc1d26f4b6eb56bf4ee034df5e13b4aec55fd3199ef521ec8d7a5a3c5abfd709dc7c4063993c3a1))
(br 208
(pk 8 24 0x2d0595d9f1dc50a29114bbb505e3a5746b5a08d9f3d1aa65cdf64380cef4911c340d1f3fe73a22b4b41a1e136d5f2527fe5af0becae9787cee8705b90cffd354391482c3e97ac8f4287afbfb851e723bed1e67a5ee421ceb9b039dbe2a4a6d0dc8e96bbc2dd3035a7641626ee68b63d1deffb54530d8eb03a1b91f65f70691ddd762425e1893be143b17b3e634b67f25df7e726f429782749f7fa678ae721ee9bf9ebbdfa0b4bc063b1b6f0aa4b55a0913e509ebef943b762580b3d2d058216a0bee3b1f104f4a4892ba61fc82c0b2bbfa5261d2f01bee04e1bb92361e7de130fec3e6516ab8aa6ad19b80b3affbeccf2294bc253abe4fb4721e087c87fb850ff06b603af)
(br 190
(br 112
(pk 4 8 0x3892c4deaa2dd416d739)
(br 210
(pk 8 21 0x30cb50eaa34b5f42cf83c157eeb569fd45eb62169cd1e0aa365a4626a2cf9231cf5f9254f96203f22168e7beef09ebcf2cb2b7db88f9e345289255d785afee79711945f3cd4cbf3ce873bab44c471361df897962f07d62179cf7e0f65b3ee3c63fb3c1cf7e96d7b55a6122b169b29c6e74e782f40635f60bdceca772bb4b2df6cf8e785aae82f3b12ceccb5f705eac0f7cf3bb2df752271b2f1271148742d9)
(pk 9 28 0x7fca03486fd99422d0fab3bebc4b4776c86f646a14a8b713ba6eb12bfae98fe18eaa3d7eede905bafcb83ee7ce3b39fc0a4eb273e54377fceb9bbd5ab9a0b597fd370df399a955ae97a9ddf2bafc5e25c39977fccf23aef2ba8776c160a74273be9c30295c7352476f0834e43e2dcbaca1bb56461ce5af53b87f5e6aa759673e8c873ef5e9b9a9cf3e3be4ef51dd550e9be91a6c877fad1237307acbfecfbd5aa0dcb1fc0593e877fde1731ce4fa1efdea39e7d364c4dafc98d7f3e19cfea48ec5c596a933c15a59dc16474bc9e5645e3b6bcf9e678cf4e7becfe0d21f3e57477d2e24e0bc497cb5c9e5f6772aa8d62a733d237165cdfe30ca777ab5e875f8b41a0a2f7d9389be8b39a8dc562c32793b9aac356dd69bb4b2a8c39faf12c379c35e1a0f588929bea3e713ebf18863d73ad1)))
(pk 8 26 0x234f42932574ebfe1dfd9aa9bffaa10f4761eaab9296817c22abd55976d515c10311e77f707a77e450c17dc7afd0f43fa2fb73b6cd4ef956ccf2707a77b22ffbf45e159df2f074e7f575ebd2dbf5421b1395d24650d9d2bbf09e6fd5d59105bfeb16b84f3af09536d750afce814ecae1d4b2ec4f46b273224403fbb4d2dc38e758be5aad79be4b0bc4cc3a5e6a818f4ad85d2d90fa6b251731d74473ea40eb15969a5b7df88a12d7f310eb58a3463af01a8c81c4eb27337a5b0e7a860d681d73fa3d75bee734b6978ec738741289398c8ea1cb3549680e569b391d8f42f7dd2f7701fd6dcca2ee419bed57daca6cde01868310fd65f75b37eb9ea144bbf7c94594ee034bd01c1a3d6982e44640efd19d235da0ebd5b37))))))
(br 112
(br 154
(pk 6 19 0x391c9cd242891b9e19d0693f6f145bcdb0c397ec6f03328bde14bc0345ca807520f52f7859f7315a33eca7dfd2f15524a4a946704657a6ef0d91cab8570625e96bf1f)
(br 100
(pk 6 19 0x147177f69c305dd63981946aa69ef84e6e51cb630e75a26bf54d784ad9cd7f11afc3ca04ac2a306e588beea47596538a59706bf7135f513729892437ef9fea2e313cd09a595)
(br 217
(pk 8 24 0x3514b0ea3698d40f0d8b70381e252ff066f2bc12aecdf0ae6ce5b71494687fb4dffa5afb51e08c48ec2d828701b5e5196dc5257b5827d0e251aa70c608ac0c2d571d90ed586438351490045fa59e917717f15d922e5456d22b26cb4177c06092595d0fc7b441a4b9af60caefb0680e1c12e18ac7c2d359d9a80ffd37d910ee5ff04aa26b96c15af28bfeacffa3f0c3eaf137036b82ac81e5a577fd9f25bbe1f619a9c537ec195808d7391e8925d04af03e1cc67ae7c9be96095ff7c7f96c4fca35c96872389594b682e65192d2da6ca37f4f6ad8e75a8f37bac4b2625df8d7d46b965fb28aa8f0e8426cfa3cfe0348d523593d1aa30a84a97ebd4f84b2a8d9d42b1730d52d9c4b4b89beab945f93f90a9bc4c760aa7e9c6a39a2bf2ab2cb62f)
(br 208
(pk 7 23 0x4c4be559390ea584acf8ed3f20c7b0696cdd404a752d83ff4a3830151a58f51e8b9acfec18ed2d935481b963121c962f3f67f44e2a7f91af12fee8f7d4276c1a6b60c9bb2ff98c7347050ae728d4fd94c68a4178b3e2abf40d176a5095a6e0522615cea85912baedacbfffa870eb531a3d9f651f2fd80fd8d67e3bc3035971d8f8753f51069f2471a95b9b3ffa3b4789)
(pk 9 27 0x404ded33998ce57e4b80ab5ea5769945cb54e6bf3a71cd5ad8c4a33660739afcde80930b6c937cd7d196c0b46becaa51259506ea4eba720080524cae129afa3188e79d6a353fc901357d54e4b0d3d40b93a125b4fdf20313e2f1bce7965f86a4d361be6f39afc31552ffd69f0f9011335a31aa6cac2f3b3bd4abd60a9acea311d77deb1a3acd454a50bff4760de31c9bd835fa3c960d4da2e1782a964d1b45965f92c7782d17593967c2f2aa34d786717c92dea150d45cfd35e5856344a0969c7ed18aa6fa752951bba855fd054da7533d230fa7e3b46a9c2b4f987176ce244b6595cbf4b7ff3b67c92efc0a452ed89f4bcae3b150fb9983b26f67ce306a9e2e054db06f00ed51de8ba9c1a6f594051a5fa38aa2f67d9e244f38ebcffc1019e83a140f25901d789f3192d8bc3ae6c1d118ce62491d176ba7ed2262b4b049d4b77e4fc7cae3c3fa4767d1a52b5101bfa10ef7c2a9dc38702a4b87fa8c4e6dd4d413d69d5f27ad1bbe4eaf9c304afdbc6fcb1565b17ff3a42d27e5)))))
(br 157
(pk 9 27 0x1f682c76af2d25e143f019353f4386236326c9ceb6f0b5eb646b8089c4a5e33b8cc6fb2680d6504e68718e0c7ddcdad1b2c759c64d3545a343b99ac537abbe809c93136d45ab169ab477b554e0b5b06bae4d0dd4e1d47f2d26b4d62229c91b193466aa1f5e72adab5962508096bfab514919af7f56c97739cea54fc9ab2726ff528f8ca3451685658824e4cfb8da6e028485d36d47f35ed6826a4d56b2c4a1a35e2ad50d35f0eb2cb4fc174798cd4d7894c9731fd343627867f43fdc1baf151fd370c7fe7124972a98681cc982cb0fc16bff58f541738752d18a28361a87d506daade51b0ec437bf8b6c812fe4e073cdeffdf187af631fc546738e63379350efbc18cf61b9a6e3939b5ca0aed6f0bfe36978f455f2d322c76476bce4a391a6ead32988e31789bf8c2e639daf178ef33d4e9789b25c68ba1ce6af29d92e34dd95042e5b)
(br 97
(br 151
(br 110
(pk 7 20 0x567fc5eb119de1319ffbf47d11afceb17e8ea358292b47a0d4798c2f86e358ced78a4ea2bff4db0df56d6c22ad715be448495cadac54b4424739ef9e1390040bcb4cfc885a12721a1505251631d0ea7b3877aed5a105a57318bd5e6bc5fd4738db3b4eb9273a1c54a2e3a584e8a1d5f2fd438f44f3e5fb62c97ae9)
(pk 9 25 0x3ec2bc61b77e2bff897235752ba9690e76168ea8b8adc6877dbfe1589bf2fddb4dc532b9925ac89539c1a69fd2bb58e65e04969ad5e2b7725ee62b76c3d2b2d2b9dcec3d2b1685e064245d64b56c78aae3548ecf9c13c7522032a41ba344bf922d5aeb45fd46b438edc462712c4a9d171d4a929d4242463563ea71ad90a7ac36dfe2894c63f4274813fa565a25f3917a2a7144ffce97b5c4ef9468bce716e48d3c60642443ab9817abd42c634eb12256cd323fc5246d205256632ad695a7f8f75d18a33ab9e88b5d60a6b0971c6733c54d5710db3b6eaeb39fd50912378c2724c9a310a79cd9d232bb2e7cf6999eb1157f1c466ced5c913d3a8370fe6cea3c913fc03896b1f9569c612dd4a50df7b39f3c0a417325644a24b91ac4a3c46f00ef5fd38dfa2ba47171fe812a5e7029d70d9cac5c5569a727502527f3a9c06f62d745df26499ce76b13a895ae8bc8cb1fd51c50eff3aa82e310948d1a8a45eb7c947f4fe25b25ffd72344bd706e46e939df22bfde31479317568e79d))
(br 167
(pk 8 24 0x3545d1c1b89539d9c0bce7c894ea1bbee09613ecfb3d4b22e5c0d25e491e473ee96548a38d1c3aa54dc4a1b985e10fbeecba5e092a532c5ae05c930a5e2a0a44b3f62ab23c56964e3f4fdd2748efb98496e609052b6b9c9cd177c8bc76e8501258e635f61fc4eb88be9c52b50de3c2f35cd3fb0293cf92d1d89cf9e72bf539ce7f5c9116f5037268e50751592cae8ab0bedf7871a6734fc123ae509577a5e919554ee37d9f674969a1955d2b11fed148bb0d150be5f71363)
(pk 8 26 0x3757dc6a2d288ea1694c4f26e9b94ee4bd5944ecedc8c0955f194425871abf826f1d18182dc7b7fe2b6e3579fdff0e7b5c99513ec2839e3fc8c3a88a684ac57fb1da8891fe9c8d02bfb25ce91a8c5114877850ea9a7421ce893b82df701959c746613b6143e6302c780a5925a71a68962fb202a3d649a7fa84ac5aa5350ea918a656d0389a6256e8930d6ae9dd01dff0fc16c913e2926485d6ce38ef2e1387238c431568a4a214ebee405846bfb0bc0940c12969c6a764997e77e9d3fff6294768720225138ea1a2ba6b1adddce3163149b2276ba298d6c6129a3eeeb8f265ea1b069a814b88ea5e4b31bb63fd882d7f86e56f2c0d3f89b1a8bab6317e82f2758d1ca43b28eabb9)))
(br 92
(br 89
(pk 8 24 0x1cd8323847b9aa45ceff91c88c2a921f35188c383eb236c446b9cf69b17b7752943e8240e27bf43ca5e4b9d736648376b80dc1484e6733d1baf53826af6bac5af2075387c1ea173b241b2d84d64924d7a84d807eb3eed48b091af387cc99b4ba91bf2a72a46c4b18bbf8d52de580baf0373f873c276f0d6245eda12c427c925cafd30d6c5af7328406896a4b8bda8b0d73606e124b6de3e157c92f1a17e7d8eb83e9ba467848f5126bd599e698d9bed309b9d05f76973235a9d6c19adfa1291cee06f3b4a09240f846774d09a2ea6591a1d467925c96092ce6d3ba8184b2a4bb48c437daf7a89c4fac4262e4048d1786117afcf01bebe5b1342f35e2501ffd1)
(br 105
(pk 8 20 0x17fdb56e8a3456737e1cf0fc0f312b9d0edb9a2c2366b20906316c3ddb7d8af5916c1f82d37a26b5faef538311a9434c2fb95dbc3e28b0e0d42270ae889ac913d14b2b945aaa5ca84fe12dc9fc753b71e47fc91fae03475c98c7fb25747818fe81c0a050f2cbfb06a11fc3537185dcaef96f3fe0d1dbfa7c6485c4b276b8deeda3c7614164dd58a7d974687e768a2ef9029186fdf70fb981a5f95b08acd63b9d93973d96d4406fd4a1f3242f3912c07a44750139d126d0a41ead87d177cabc5146a6dce4b94bd650869c87cc65b)
(pk 9 27 0x26867268c491b7533c1707d4e2491350389a4f1aaa855c6b65112407f44d18e5be412825a3444ae565a6d72be586ca30400731134638304b7e3e60b55faa52b6bf44614b92059d2b8489da475e3d60afd03868bfc98f0259344aabf1935bcb7ccf66589c6ea25c932f55d62bb2ce8af518207789cc8a5052f54d10f95cc5f2ad4e19233d92a582557e85e3126992244d8d7cfa89d4efe0bdaa1893ac91d0160daf7cafd62eb3f91ac90964f48c2f6aa943a626493a09a5b17cfab5f9cd296223895489ebf35d844e15c934a9bea733d6c95458facf646b2d588b1cf04b1e2c592249baaa7d2068e7bf1d9dfe9125170181f5b1d41325fcd3623fd905dc5aa56dcc4ac8bac63426580a55b27404a5715886217b9e8a9da40dc95fcb626f95a3cae6a9b5906aa7f4cf19d62f925d424d13904d5832bb4b5d62848855af01eeaa10bcaf7c949574cf2688ebf3193565a49cf93780de085e7a4137b5e6160f22056c74b242f33dae50affe43a8ec9a24419be97f53d5fd4e96e9f)))
(pk 8 20 0x29e9c34aa8d6489c2df97384e2e16eb857eb0e06e2e0ca7c3af1034aad553b489c6be74139f24175e64b9d0545a56947075aba7e2a844d06b453c5733d4f51543bed16f255a1cf3b380e7ebcb48efbc91b60f43bedaf69b58a62360ab45c3dfd8a64ab48a141ed2bbee713731ea2615a9f269fd738939d044a747a9d4565cd6a13b384afb9841fc1a695a0945d4d646ac5d73d9553630a69621ea26bab4c520943730b51a99c8a35809584a6ce5545d1a4b9f3c4011d937d47ac6eea69412773916caa6ea9a2a60da9aa1b9394a11335f061283e5b)))))))
(br 156
(br 117
(br 158
(pk 4 8 0x3ee6fd99d50e9f8ef1d05b45fd)
(br 165
(pk 7 26 0xdf79b2c35ed3716a89fa5623af21ae37e9781a9a5939871efff52f2aa293f49cace68a9d6fc994dd795ec739cd834dcc60de3fd05b2b95e0b169fb3f4bc9a3a1119d5305e1b69238b58616b9a8b08e75b057de50e27560d4fc765b1cc5f930d98cafcec897ff6b12689d874e04dfe5)
(pk 9 35 0x1d8fdb2d536fb60c16d2f0772dc385a3a0f05b0d1e634fdac0d437bf1368713a3a7eb2249b91c54c7661bb6e6249230e50e0c73571cec98c39bb7ce06cdb08c65767c1ba605b96c40e76c2e1e3eff5c667af68d31bd54e5cf17a5c094b79735b4cc7963632b9a683d8a75e65b694734fefd1c96fada441e2bd6cc6fb1d9f6161ccae0f7d95b0edcc62239c3c77b4b835193788a99cfc69783c6b9bb2e6798dea0fd382ce79ed28c27570d135b83ebf32ee399e27fd715e4bf4d184d57e3d26adc1b940f99fae63059a89b288a8b79366f26c54d587cd5ff7da469eda45aecdbac30f2a7bf60d467302f9735eb64c2681cc671d32b6afce470598332fce495f695c164767cd61cdd2b1b28c361f6191caedd48feb60dae7348dfc9a3fe51074d83dff077a6e62d07f06fb13238d4361d86dff382d1cfad97e3b08f667ff0824acd4ae1bd8322c7a56c371d46dd15fabecfed6cf9d6e65fd3eadfec5)))
(br 89
(pk 7 23 0x26d5bd0e4d2a8249c6f6b1aa394f66461be472ea33bd46a4761a091796c76fd73f19afaa456f35092be7c73263bca77fac8cee31d23a5b7f03595a608d491687cac96dccc63baf07b49afa239f10192d83)
(br 157
(pk 7 20 0x6bc4f6b83428775d44f22969360aadd79af4586fd46a3b06b7812df070fe1a8395e4769ac848595c6f357301b6ecb15f5b2d98c870969ac86cae8b98ce7f62fcdfae57a28352dcfc4958606fa8c20dcb56a0935140ade12e47fb2efb4d9bd1712d9dbec28736f64390b0e1ce2e9b03753bf5ce4467fb55147a24731adc72da2e121639e193)
(br 202
(pk 7 30 0xe7570379c76d753f1b6a90f647c3094e7e32f2ac57371170d371395b8cff2683dafaa73d09158d1e9b379ce0ed37ce0d31a5faf0ea3b54cf09f5fd56426f1b9f88ddf5698205f449aa16ea71cff06dbcfd9eddf19c491bd164760748daa8a820a409dd262f2ff1709cb13f89fa8d99ae8f8b4f8ad17139bc4caa4dadbf2b65b)
(br 159
(pk 5 19 0xff4ee41e13e96541117a5295621b73a6e8f095aaefa85c48e4b)
(br 171
(pk 7 27 0x20b760e8212bbed2a2b2ee542fb19d5acad53d55a368ba461d4d0286b06287d4ac491581b17456a933d63c3dc4271c7ce829789daefaa2ebc8bb5e73db098e9aaf3640a6444f934b1423737)
(br 155
(pk 4 10 0xb74731b4916d75092c8b8e937145)
(br 167
(pk 9 27 0x26979350ed2b21b4dac5c8d99977ab9da5447a839cf4a31a94571e0d0ec5c0fe20e8342a39af5891e8445e545c0d8a1cf073ce89b2eacb87706b4828ee76eafd33c472c6088b8bea3d6099ee713c8c83ba46f194e8d71b9d5aeb139142e5e44f1722e8aece4505d25303a0722c984556e475ce52bbef5656bc36e3447eab5c8fd2639ea1238ae29cd978f7f00ff548c7afb0aa2fd50b4a2e654d3391ea2a17e9c7ce0f67ec517b40a5a5739164c8bb8dc48fa4a1054782f26ff26c6a8f97542c933ec3d9162489e9ed5b5e0d26ac42743ba13a7c8e960f2a223dfefe25077ce0bd16a759136b8a2e7177109ae65674568771159da1134ff23a02b2e2d7168ea941b268b749440dfd8a35e3aff725184db22ab78425124ea3fc9dead773bf46d917cba2e53ecfb3a32ee61c73b245da9ea9d4ec27d589ab27f959166a3b2389c348d5391d644ca532fdb5de8084f387efa935c5173fd15cf0165c06f4e26a24699e129fb2acbed4e2726eea09f765f0a48b8ff8d7385e653b54954e7d732bd55314fb5673d9b6c293f29e5e8728b28b26dab22b90f8af5e240d39654d4bc3)
(pk 6 24 0x6bc4a29d491234db0f55a02555085e9f9a91577959548e3bc16a10d538d5fe1dd735f8da406b084adc9c39a24c720b0e0e9cc25e1d7ab81bd771b2398f)))))))))
(br 159
(br 117
(br 165
(pk 7 24 0xb210a5ad91784cc297305f6d95d2c85eae7595898791e2639e34f165a05984344958b1f3b6d31b2357915e68348dc582561a10c27fb8dcd65a791184ee06a987d1a4c9679525fcf766bbd790886c8e7f95d0ed301857c59cda85b15e0f3a76d1e547ef395ead86d7b2bb889cfc2bad42dc5a7f9911c0fa135bf)
(pk 9 26 0x50b4c4cc2b6c39e8733cd78d367398287c46aa9248d56bcf386bd60d5e44d85dcd3762ae643d5b60a56cb13b70af42263579c4d1bae8f35f2ccf25c9cccb5d79138928f7599e3b156592fc63b91625c9ade9c2489c1eb73e78d1e0a8d1a936953d1869e64745ab79ec1abf153bce353b2c156e0f23c4ef94681eaab10a12667b4d1af9fb4eeb113dbb8f5c2c50e5af67f151de8f5b83f285e4ef99588b552286ea309d54360b055756c2f36eae5de65620ad2b083d7e6a9bb48baf89a46f8ee3a71a30899e6b69876770d34fe4b71adfbc5c606d183ff251ab99e2b8601f4ce73ba35072bda51ee5815162dd9913a0ee3d77c8295c5ed41edbbad972ba839cd7924ad79c6b76679a78c3bdb0595439b525c747b967589684771d8f02df93d823aea7644760f2dcea3d7e5b86b49fa16c57772a139d63e2d15153731252bb527b4bf4c770c03851aa6457a2c618f0b72d791a86ab348c5e64bcabe2a14785e2a37d1c472dd46bb6445a3a9b9bd3f1511c3d0139dacb751bbafd8be2f00eb9e0d28c2e8814e321d2e029fd7c9b3b5da93db2f88e3264e3565e648d138a82d86fb324bbf427c5e91dc4ec5d103))
(br 152
(br 113
(pk 7 21 0x1d95549fb437c4ca9ac45a2086cdb757e4b246bb6a1fcb116ebe0b759624954f46a279791aa92abfe270315a6ecb0df7705a48da9ba1704d7d24cf1248d561e9a935886faa4aad620377a435c9c97259ac8cfe034df12562a92a99c7f356965ac4aadd25e5)
(br 167
(pk 2 1 0x2b4cb9)
(br 105
(pk 7 17 0x6447587eddce27d71ffa251b70fb916ff6a6eb65bfc86cdda1515da02ef95c4ea49ad66ddf6a840c02d8bcd6ee1f169ea3c03390543da730fb2c03311bb6188ce76e645dda80639bb923b26b5259f1aab9db2d4d9463d5e15eb2ee2d1cd65a959d64c958452441a57614b)
(pk 9 26 0x1e82d7346d08a1d7ab142ef911ebdc6736955354793085d4cc8942bb98d7a6559994769cf64f7a51859f26f4292839a395c1a0ff7cf41edd4bedc2b0edad04b5533fbb30d6986f81b8ceef937e0a46e309e9c2dbb654f6b297a1dd736097999b72308342df54451c8b188c996a39c7822facae71f9ccb5b0372aadce7d5695621beef8ce919fd762f036881a400a03b8c00ed743b7aa1acfb353ddb822ad644773081ddf519ed03ddbf66991ac29479652cbb416f1cf6e6be8f58d53bca5bf1138809043537ba40e922bb264dd06b9e8b891c3c03cb99708077668522756cd0139e975a46407cd03720bf92330955a7be16dd8d36bc4d246eeab08ed4ab944dc1479fdaabb716443cd36f4275834fe27a700d45b292c1644606ec2919dc81c2d578ce07bf9af4f7449ba139f4a73f1946dc06bb17d183e6f068cfd76916ab7416cac96bb1ccac774b3956dbbd60348f422beec88ce5aecfb508fc59f39d29760638a395c4eada841add01bbe400b3f6e77c9beafa333257b8a6fb5f8c732bdba72852b2d7546cfa2c574d911b5d5cf08b4d64de47695c40693a5a8dd61e27b278f33245d1cb))))
(br 186
(pk 0 0 0x0)
(br 157
(pk 8 21 0x15c9b25c6d337b94ddff1ea6d467f71f3a0b2e9bb2536d506ab75e518e4ad246aa31db22b6c8b1ea0eeb69ab40d728e5bfc8ae6aa75689abc875e5af12f0a54b3361db59490d0a9e84e8e57be42cc91797226c355d9ab26f3fc9ac53707b9eda60b6513d4f1708e779906ce4aa9b816cbcd936d4278b91757b323d9f95a1bbf27e3aedc9a0937da9059291afd1cd7e73246cd713458d42d82a239ebc29ed9a0a7fa5eeb7fe8f5e2dc991dc8e5ce8be586add3945edd95765565d68dda32dc9a5ecb56a2eaf2d)
(br 105
(pk 8 36 0x2cafc4e2d4c8e9d9cc91ae684724e3a5e0b63b25c4e80b9df6a3fac1a314d82fdd597cb2d17725d8b6460f6c9d51c85724626cc1e0781e36838b4ae7359264e51ecb05bedd7017b91d0d8f5369935a02b2af1dbeb151791d1683cac36d73263fac54188c3efeecc95dab660adfbb39ce1a5dc0457e5a58616a07d140765819a44cdb9e9b03cc42ea15c9ad95b15887cd13f7625c5b0df58ee4882d0f30a2e6b692ef34760bf5c4f5a16a7b1bc6794045a2a7f2231d8eb50b6b43e30a7b3f9ccad0e6b01a02164f631a377c73791a868f4577e3538efc1b1704f72eb77e78d98a83d7e7e81d16edb8d4c9035b8d4ec77a6c9b0b3f4f42d4b1ac171edda1)
(pk 9 36 0x41b771078b459407c03f7c77c54f8d68c6b792096d689e665075cae8f4db8c71c10951e6238c1ca0f2b59542efdb85efe0bcd6fc0d4f7927156d6eec37c966647a05b358aa756a578319ecd608cafbc8aea1828f1af3dd18312beca369c4f152c37e26f3257a594637c6bc6c958e92f215ecce906b99c7912cb5a1d014ba86fbacd3df7da2a91e58189fd5b65f115d460f0da8491e5c15f85a4fbb4796596e354e958b4acbfa4f66a724e15a55fa571ff32cd7c854c5c60199d0138f7c3d169d95a7cf5b2c0fca2a7f6b5fdda3da50b6849ee8c9ef24575495e0ad901b8b5daa3da553b250143a8c4b9de95889d54719476eef89f763fe4454cc8e346bacab760fe27627656906a0217b25a5a20b2d5974215f667b28f48a3ca1eb05184b4a11cf2e7e68961ea2bfbb147962f33725a54582bcce3b54b5d015e480a878979e32e7e69a69c6a0dc909fd64fd791de582b798f0c5990692ce347457f76b16975473bae7))))))
(br 165
(br 152
(br 114
(pk 8 29 0x1cc9be630f05e77d5cdcd50bc29f6ca67abc732bc30ac16ee3afb0d02ab9478863729bc045651809692f7dd9578f5df7a9320acbb03a6e474d964b52f5751d31a8d77b8becacaed46a771f28c5a569b265860ab26ba61c8bc995755deb20a4785b5b6c881f360beec251df5c77824bfec9bf463b8f99e319d2bb79a60fd914dc16b6cae8d55e38fb00e3ee63b83e4e1e0dab87a5a561ccaf6b641f9b0e991772bd7d08b2978ef39614395d0543769a9efb05b23a3c5b7e39c7d52d70ef2341a26987cb5f6178ded482179e87b7ea7cd50f92f4c8b5af23ab0e9ae58a1c9d15ddc3b8fa6ea7ab15a645b99)
(br 105
(br 167
(pk 7 19 0xadf25de3d05f497dc8a4779e84b92aef24ab6d490b60957ce3d79e3c87a738e5e396f0245e73eba6cacfbc78259e50c04132f3eede4e4d8f82be7056687c4bee72732d1db87bb1aa6d660812fb53c27cf5043ff743a8a5d41fd5618a9b92aa5f6c352a46a4a6d760d4d)
(pk 9 29 0x2472c24d26c4d30a5e0b1d4db9a2759dbc31b32005367dc749a3d01a1df61f1b50ab501026887daa1a1e60e0dcdced8bb13473430f9c4af60b2b450fa6cb4fb97b722d350fb183e092da71bd5c3b8c231e1b35aa87e75da0a8e8a84ae3f134063086d86e466d173b0df763137b62d18da95c1a14cb028bf8cc671b51d2bca171fb676db39c773ce3dd4e34b9db679c7ad9877271be142171bee7f1aa597d654882fdf0e76a57d737c2b6b046b4f90e137671b0caeb9298d97019c9dddf2a6a906ffbf19053dbbb0df6d7275da68175d8f8ef837f0dd663edb756b6638fadba9db45bbe271cf38e8c9be8d315ec4bdd9c7054fd11d676663c34795f3a6e310fb5b353ed7698a19e6ce9a2692532ead77379844d3085c05f0ddb578502f3723d5a6fa2d38ac143ee71d2d7318427720ebec2ceec3094398d9708b220d5683793b0d85aa9f02f04c331d39587dcc1239a695f76a48a1732d3ed73ab4af80d9))
(br 186
(pk 9 29 0x122570569939efb2ba4e65c6a6d64debdb5daf295a5f20f93417b493a6fa072b7195c4f87943a359130e14ebd36edb35d641dc874ef686a6d1ba630a8c281bf75ec0a1e6abb646f195b32de51698c20f6fdd4a2c323984ac05b6f0f9b9a638f0dcb5591a94f30cdc0a27e377c4dda7db3947985d6870bc8ecc800f97c330c1ec5ecca6fb228abdd129eac3ee7ce2c46ba6c3e73335277f4b2c207cb9bc1ef54df75d139e039a75c9a61d08573a8790798744a361659349d5bc465da6de69b934fb33540c6f6a1170a5cc7334f5fa4ac35dd664e5c549e31ab46767a239d9823ac73c30f82d5a15f74374f6399543efb2395df74376be6e4ded596bcdebda1b9399928dcd7b09e087caacb39f8cdd7af74550956015cd0387cadc5aba40cf21baf6457b710f34915ae35edd9caad28f4d95c1ee44ded4dc9b85d011cf5e57863983faf615edabdfa7)
(pk 9 30 0x6f9ba8d34725747c125abb438e40c46f3a5e82cd5fbecccb891df672bf61379075558e766552fb52eaa30ba92e06ee29ef2d0e11797a57b19df24d5fac4cb0687b6659a12b8ac68aecdb69b2df24ba1c9add0baa6c170d9bda454a686df376712a81490f52d231dd92e9ba2bd997aa37b9d8612d3f505a25490fb8b4aa4b1873334537c2bc3168bc9708a5faf073cbde59cfc5a5aa637caec22979ea9a3193d38a5589cc2dccc118c6fa126b4e8ca11c7612b4d9ceffbe2083e9a26e1873864fdf2b61f5a73a8a7b3e79589f23ab596a3168f443f3dcf0df5ec6726c5cba9e5113996c7c6035f73d15e56b99d38c0cfbb19991244ea981b4938e5e39fd8ccb19cf5e091783d7331879ce732ba5ed79684defa9eb20d0496df80f63135f723c4a038639818e76499239f72d4bc731f25e87d7afdaa5ffa9861f0d2feb47db1ab89ade81c0f95e852cd7ddf6979bd3661288bc1ec641ad2ba3dc8871b6a980c8e7dd8d494bd6211090695d568a3eb3d6c54f6655ad2473a09bf39cb77530cc6476ea249c95ca337b0ab505a85))))
(br 117
(br 167
(pk 8 21 0x2f2731680f9792f3d33dcebc88e6dcfc8a3e11f4d4e6f7acf623c3711da85a3c9f68a24af20d5251e6f0f236c4f0b605b76cde448914b5d51478792a76f0c172874a9f656a987d6058a38fa605f89c6dffa4da6fba8fb0a71dc71e650cfc3509c79f9b6697ab0d1558e6e35cf9ec5647508fbfd6ef194376698aa771619f3c7dfeb75124ad92b061f5efe4491efb13c5499fb9f7052ab4b8a6c554e9a107eb203d0b5d01e300df3457f40beaaf62653fc309c8d2d9226ae914a1f4071f8d508c349b8a2b7db06355292e1f3250eb71e849261cea7cea979278d5c64e61a7fae0255d09b676c170fb0e461230b8dbeb696e835aad7202df179c0ab79cd79e35eda515869a1166faa7361b03d3845eb6bfeb4a9d7b6ab8d79268ac793)
(br 187
(pk 8 29 0x6a3db8f8ac51e9b19cac1706879018a83ff451f3a3d83eb1a8d68c494791cc60f665960d468a936f213cdb2f34e75d6d7b5242a56c1936d54923bb87db2ead59b764387da546d753835015ec990113cb5940d3189bad5b4791c28eee212c88db1846f0c26ed837feb9d84243c89e438502859f70d0f85c02e27f4de5004ee030687e2d0f35227ed1b4c0b9431ac62bef6379dd3413168bd8028b6ad95b4c3f8f04f173)
(pk 8 28 0x17fe9fbfa9bb8a343f4f6bda9d1e6780dcc0f00dcc9e1d24a9391246cac37ad751cd2302f3a925737c53bf44907af2d55ec5f7656ddb73b55eabdd08af7ea299c6a6f24a5749947b4d768d5257b0f82beead8920f4daf205a3c632850fa68e3a2c8b8bb83bb1d107bad369eda6fd6a91d7b3795d4399115c5bcc3d3509357b137290f76fd36cfd2b61ed37584fa3c1830c4a6f1e6f248d0b9a03b5536bdb064c5e5943cd38f3197b318d85d4bdab9ea63e27dc36d436da60f4c81a1ecaed2fd139ab5d4ebb2607a29a86c9b44a1438d5dc8e4c86c1a7e874491d0e630a23628f209f743c19ce937e887b278c0fd69a0946cbc06e32e841bd8072382b5b3001d347c131f23a2958763cc74ee60985c1e58c1f31e983454261ea383fb)))
(br 186
(pk 0 0 0x0)
(br 112
(br 167
(pk 6 20 0x59269fb4caa2783d45cc6cdea7a90e03da5439e827ad0a02bc935281a8e607e229408c989e17a9c2d8ae3c0695c92b5c7280d5e4aa27b245aa51ccae18e61f4d30c4f7c9842a9a1225)
(pk 9 26 0x780b7360cc6610f83daf391371213e6fabfd0af13790fd3a56e73f0affd03284740071f2a0d8e742bcc38495fe4765a3d446dbb639934daf6571cc7ed313c6a1456de510f6be8c2b579eb838086109d104a3aeb2ae18f43627b9e48618531a891aa556848c7df6a9d4dd495e54f80c546da6ce4736f4d15e207094df7a9bc2a6ec1e51a5cc0b8a482a6bb6fd6ab2454eb2cd31e1283dd1e19ab010ed8ed0a0b984b325a28ff43c9bc14e6c3e234b52b65ba6168de16f60deed824e8b592c3268f7309595c5a655eb28dfa3156b0d23bc851c078b0041ab9e33bad8627af60bea56df687d91a8b5df1ade50ea156c984a551df1282ac89e1b99cb06f5057275e159b3274c6a362f74304fd7c9fb0e820b60a579f3c1e2bebe22b28ff5866ea2aab17ab6f515cdf21c2d89e090f3673526fd2398c3e2d4fda636d366f7183dea24a6fde5924ba0d12f2b2034d1fa6180dd47fa4dcda6572855bc5655b53bd431854d3f5c8a89b04a21e510ab79c89f927111e8e0c3d05d79d3be61fca7530d350728ad81b9d5edaaa7d42632bb5e6f410ed6a6d659399cd))
(pk 9 25 0x37a13f5849a0a229712256fbaa444f20e41c7afb87c237a95392b5e4561fba2ba7c562a39e090b6821241a1f33d4faa44fc952a5e1a47ac1abc89c3f514dc1fdb2b7314afba5e826d80ad42005ad241e570e05c2f0fda53dbe44f0f9efd7ca6e1fb5d0e25911a8ad90a8787d4aa79b37411d0854f556278629c91846af5c1d3e1f80de85f7cd034fb9db0d75bd523529253fd2f7db3536b6d4f87d347eee8abe5eaef6a6dce0b1e4c0d472f20984f1ababec35948e05c8892bece4ff23fe9ba0dd781a91968144cdb1840beebed0dd92adb21f1facbb5d321c8e6506951ab087c6b6231b6644b42a670a8bc8bc8fbe3ef0745b48dc6722ab20a614d1f77dd93f4ac788fb257562d7bb6bca46fd73a1c9e7aa2b4bac17eea69829db87228ba9f7944f7dce64bae4422e47ba8c267dd09c1481acae28b933f017f1ee9ba4c4f19ce78a06e4a5e45a76557861df9f8b52f25e16d64715624848b515a0715718dd8f4dc31253625)))))
(br 171
(br 152
(br 195
(pk 8 23 0xf524a9b873d947a0d4d80673bb9cb55af6507863a2037d314f1e1ebb13f5696109a89968c8a54e77415eda4fee316c0f13bf1eac6a3413f8f5627403571dc2fad01fa44c69b3092529e1b31f87327d6273fab40c01d17113903ab6d2ef9ff5e51ea84c3426e431befaf01b5c81dfa26a79af7ff512f61bf04dc9f751ab75e3981e7edc7747a6c4c36d79cb88723f6356c1c8f2a95cad4ba6d4407991f6067738d53698f5076a817c95dd36f0c10fc03a78aed491a8227d71ddafa4aa53f290789ea269b1d695c4ab4e0e49fdefc3ac651bb4d)
(br 175
(pk 7 23 0x1d9388f53c9a824eb177457d8ec553c4eb261718ecadf715ac937d87c1f87d8c8b244034c9f79f6a2b8ae3fc43098c4daa285efb8ee8bd680e1b34c83c9b461c64d41777dc9c22a371457d8ee742cbb48c8b11516037e91401df71e1b1d0ef3222d8c63e344a30e8febc777da9ccc8fd694667c9b751393280e0f0ee276aaea28f32a6a9d997f)
(pk 9 28 0x1e8cc94c7d465b8193228c0da8e4ad4fbca678f41be20db1adb7fc995901b32d79d1de3c034d0eb928a2c27d723ec43b238224bfea92aa5e3b8f922d351e4d46554db5f8c6b51d232fef942673f635f12b75e0f5af3e13b18e3146356ef0c14eaad7720f7d2f1c6ee75a6a933dae17ac499031dd370f7eeae1df2da56e13c10db631af5ecf9d858bb91e7697932787ee178934594aefb8a09a768dd8ef4e35ce9075e3f492ee8a53d8bfe57422b22730a5efbbc23d1f0b5f83e53e28ffdf61f079d715c801c63125a480f7f5e07bf9142ca3c4d7d197e8a7f26400ecdd7564eb6bf3220dfd6999576b10153ed61f417844e6e4dd95e126f84cbaea50dcae43772d7fa4bbbe392753cbc132bb59158da6b297c782986c1ef56b0f82f6668bb88a9b633facadda8a3822791387acbe4495a8f46acf2ef5ecc81ab)))
(br 117
(br 167
(pk 7 20 0x513d831839b1b26c738e7bf629321fd15a83c57060bc6f9303e038267b092894fd16e3cf556130766c489d6dbc235ab699fe2a9fbeecfc1c9b35a7ea9855e45492bf57609e309d081eace7f92a89d8324adc0d4565154d7159)
(br 158
(pk 6 18 0x74acee4dfa9b9fa54d6f90df196fae1380af60b6d48094cfdd30d74fd5c4bba251cc94542fbd23324d2b3bf1a752745)
(br 109
(pk 8 26 0x120a2ad289f387656dd7ac4c970df690b9258f0591f4ecd0db547dd39dc36cd2b9ac1750adda5fc736a4f67fca39d4894f990f9af7b3af8827dc74ba89e0915dd5a45ea0d41c57374f62b7677db2e1b31d1234241e36cac1a611244dd67338e684f3e148bfb22279fa2486f89e6358e518caf4e09a3831f7a74d1467ab1857c82c1a46aba5d4057cb8077e86f82ec454dbae50af9ce60a573b39c764c80d39d2c5fa67)
(pk 9 34 0x14e2d69a0b93f12f087ed30f8c6ac77c19839b588a8565741d778f536ff82b59d03eb73ac1b503c87e29aba039321f5b8abeecc9841e9b054ff2213b9825dceac93c942c629aef717589f08b88cff4071acd8e6c20dcdc1ebc8d2ee9a2a69af215f72b1ae7e1d1ffb04e4c1b06ea75e41595ea9bb8b32a309a2cc1c0769a6cc26658d7b5d8eed74dcd014d357ce6bfeaf659d29b937735881e4e3c3a35874281ec2b150b32eee25886815b392e029d1f26d322a2bbc9abee7609cf981c77c180b6ee0f53af6f59b9844ddce3c3b76ca35cb04e7c09c1cd814d579a31c6ee9ae2091f26f32929762ec9f5bd41f2765bee0a0293a6b3e1fc9a85ea0d53be5a597c67599cf971ca1db138beef9bc85822c562f6453f0dbbbec92bbe12f3b8d6e35e65a546ca4d18c2d834dd1))))
(br 186
(pk 0 0 0x0)
(br 112
(pk 9 23 0xe992517db25a5534f819a6fca7e84120dfea083f5c359d6d40ec9f2a7e2e1d3925d975e54534fb513b00f3e10767e2ed5df3246c769f83d449a5653ea206510b0d3f4ac7ef16a53cd943046bae19e2e28ab324a81812d5fb64279f2ca680f3a6bfb664b198565171f5e405935fda682a267da475e69516128ae061a03719f274ff5fa8063ac6d64eb3f9617feb4fc78acbf75cdbbe9edc542573197f177ce517fd6b9ecb4f69b903ab62bef898340622da9f2bf35095b8abd4e904d4547ce2f5529eaca6735e03128f9cc9f2256fa41c94eb58c5236d97120b4d01baee379ad1458424ff35f34ae9f854e6d40a0363389b69b5e40bcfb2944d4257905868b7d79d61be9eda4fe80932c89fe57069ac0e09463cbca680bdea8207d6c90784b2ea106b4a02bc8e87dc6c9dbc950df65a462615f531add7b39b8b5e9d41e15a28f4fc064d13e2e2f3af3ba3)
(br 185
(pk 0 0 0x0)
(br 157
(pk 8 23 0x2cbdcfcd49afed775d1bf427823b0d6fe6a4dca60601a2f5a09e2e5185bbefd1464e0ab23bc9539936205bca6e1acb7380afe28f4d234dcd40afd29ab736030fb8aa5e0d09a31dcda6e17140b7db32a773b2d3f20389451b099ae857222b252f13d977ecdbfe72ad7dd041f854dc07af0dd9b694130ddc6ef993af0d0366e9ec9fc786ce6fc75d1a6c4a7ab9d14e4361e49a82b6d91059f60636d2f669fed34dcc7833d4b6cd68d172fe3ce46b0b0a37fc9b113805cdb4fd7be454113dfa5577dae277aafce436d7a2c0b83904eb8a4dad35e1b9b816c6c1b2f28096ad34fd4e4db25194ccb3d84ad2b9d969baf23b77daf4573)
(pk 9 32 0x1ac4ea7073f2b4d0deb45345b2b43da51ae5ca1679a75d0372a44a6580efd71bf917748b235176d830275efb8286ce46237122d17d46bc49fe6a9f8ab2e83a7b05d522e6913907b09e39e3eb568a8342b17538149febbc6bfdd3f073f6843e74839e8770660745c1fb9151d876854ff6df71799b8a4c09c5121f1db5e26faab4364de571392b42b08a51c614eab6c85e6b4923c62a35f847fd5d789942ad2a63d6a9afc9af4595a72f935784d6d53119368010d71706229d30a855a1adcea2fe53c5d787997ee30714d7d6b561b9f23fe5d42d37d86d01c3f098b614faf7ab4894a178a612b8c4f7f77d92495ced504aca311b03ab4c2d545d2b4ccbe0d32139af8ae751132eb6aab542fb5de4e0e53fc565586141c295cdc3b22827b5fa8edf6ad1722ea91498ab8ddb27f65238f)))))))
(br 117
(br 155
(pk 7 22 0x1add6a37abc22667bec4bafd9e1caccadc9712e5bae31b8aa8d6c881498ddc1b17994637751bd5e1646342b86f9c4cff4d99fba9f64e09eb84cefd631f10b68c772766440e494994b66a915fdb8c74463f533e466933896bb32bf0df2a65505efe2c039d662951b898c67163f31a65d2e3b939599ea3c6694ea8a562733dae0602f03571d6064cc69b5165bb)
(br 163
(pk 8 19 0xdf3a022748d76557199748f912ee39e56efd0978b087a063e7d965da7f29d5ce852293977cf0ec045341c220316eb9c407967e848f997fb415dcff3fe761db990e4477e0939be787c0a526fd64e9ce363590a7f5cf3f3f43d39e5f2c5da9fcbe9825f3792cb9c762d11473e57e7f23f3acaf6cabb6943e24990d8445a0aa2cb9b3beb714d7b69bf5148b6ee45922459b65b5c771f01b1873c56b8901897e330b2ce79f)
(pk 9 27 0x8e4db5d5dff69fa1da627dff471a68fc462928f0dc6b574c62a749b69a2330f2e23a6e2c49748ce9b3b2ffaa1318edf78a6194c7fce91b16ba888fc27382937f2e26343743bf4a9beecb8146f16151f32e8b441b3fe8e45cfbc223e5cd2cd91684f45cf2071b31adc1726135676c5537df28d2a86faec4e67b8dff15bfe064738e84fd07c2b183624511bbf18d8bd33b9f6cd1f7ae1f41caf452b1b319326ea8e05e22a6ae7587fdb3a699f6573168e7dd0a7b48a4e89caea990bc22613ec92a6e56ffbc2610887c6c112d0b4ed2f1d7173e67c9738ddb491d452f03fb41b3b742495a6ff8e9aecb14ca27bf33ca18d22db915faaf32c4f8447514962b72389f885aae9ce3a7a1d3ed1ca88dc58235ba2bb84ce9a2b227e8886cee06451d80f3e06c7e5713123db51bfe62f4c57a387d452f0bc4e272e65a8cd7cd717db4c3e494743a248ebf3bbfdcc04940d84af0d98c3efb08fe899f3ff35f3ebf731cfc26b1cdff2dc44d6bca7e570a3a86e4387c48062d0d9fdebc403774dd9)))
(br 111
(pk 8 23 0x654718bd54f9252bcc266dd86bc9bf18b038d624e984c33b7266cdc3af5630750165e265cd31a46bb4df53e1d98e64c3dd0291c34a7c54effece2d37a834adf739845373187492b7c58c634f3e2d9953e7f4130d1caccc9d9863b92052d8a62e8c8a66e647666514b4c6fb9b199bf39bee2e39b329bbb89be2c55973fdae86d92fb30c348ed5318e71599032dc75469b6643ae42509afc351594ef83)
(br 105
(pk 8 30 0x5c4f9f6ba0ecbbe4c23629ab69bd95ecc62c819ad9a6356575b829c4885b98446ee8d792cf6c1b72579472304547f603fa7ec95e4c9c8c91b5bdde0c08d3eadcc30b976daaa1096badd467f86b2c3278dcee99f181cc2d77b69280d072b2b8f414fe80946c60fd2429db8371605316e6281fb9bd58b06e181bef0b9beeee0e7adcd706d76fd12b7731fe027cc5c1a633af06c9453a06c3ee4ff02da1c1a8bae5731a8cee64dd9d806e7d421f1b14d072b51b7472747663053ba2cd973c207122a747a4d85c7f06f1714edb08e53640efbe7c0ba6c343ac5db81275fe1db213714eab0ff170671b5ca55494fe7dbafb649b3814a8761ccfde44f17bf)
(pk 9 31 0xe716284e8d95c1a6135a6d17457845e4770d9121d5d1ffedcefb9a72ed504b32cba7b77d2330b9d92dd9b1ffd4f5e37858b0495d44dd8823f5ef69fcad1f8791e9d470e7937dcc9b45f24c38385e64936ff148bb2515072cf27f391f9e9bdd01bb16c3712b13a1c2f0f21b45da68b0dc85272c261aef7843eaeae34b66848bee57990928794745d9164a6e6171b55ce1dc37f85bf26cf5325cd3741ce9537d959994d8db168af0a8c8f9a1ceecf562d993168e001725a1243a617f6ab2dfaa10ed18ccbf83fa546168684acb76d1cccd6da6570368b82b2f999b04f866662e17a1b9cc2a24ac49bf02dbbd25751b74aff089bd38bb2138bcdd87c7f82e764a6ecb8d7cb86088973264b9b2dba45a2987eae378473c5a6d46573b164b47ffab32d5785df15dca2e0c45eddcee28ac963184c934dcd047fc1b2dfead8e7a473c58e7e14529fccb740c45dea032de1c1ee8d8376d36ff5ec31a6c3ef95ce15650e8e8add39097d58b22d0739b077e49402efeff1b56d979f061e923ab4ae0d0b8b77)))))))))
(br 112
(br 155
(pk 8 33 0x1c4b77340436d5073196ecfa5cbe6b2684aa36a8ce0beb892d2a0e169db6bc4e3f2432358c74b756279f629d675e7d1b4238b4b159fa71fccb8aca9df8b46a060d08b98fa2534f8a6c1507d2234a313fd5a62d10112d1adfb9a6c32f51d6d73e2f82be96e1a3aeda0ee2a2ff20201bf4ff6ed338c1c5f12a6c1a1bed2593396f7917e88228b2195e4d2b330784c6acf9fed319b8cfa83a6d6ea3eb2b97f42338afa4ac3e8e9309501c9a9b0f0987c86550db2e6ce27892d2a34037f53899e21be571ac04bee629c9b485e570d9f6f21b3633883f636953627d16f1f42bb982f6b09537db873c2dd22468942d1b5e41abf2fa0e195196c079af10c85ea122b1a0e7d13caae353b2ab6d231a2d652c0f50b3ca26b99)
(br 105
(pk 7 29 0x1f7aecb359f3ad9acf9e834733b02c39530c9ac2d67ccc80ed44fdf6e79f3171aed40edceb358bc80bf9c6fc968386b4296d3a9ac22571665b2a4592d968d7be7592c24ae7318a437c3eb9e45985df6fd23e9fdc66fbc914c0e968fc307d34539ff09734db2e096fd286e8b6d2217b2cae57916cf9857c7367c2a5a6b5095d1715ef235eddfc2f5f86f86c961e63)
(pk 9 36 0x6b1a22fa455cdab1656d5c0a3eefb35977c83c6b196913b3a3b73ad0c431bebc9d6bc9aa02cb45f134a59c6885f2db4a8f32f0c2b354b1846b3534887a7e8e1207a58f0a3889dfd28d6ae12d1d2da2c2596de49f9ae1f105b1b47327d896a7c37eb2e0f5b9c65bbf02a148b2b1b6ccd15b903bc2fb53bf4af146a03455f8c3168490c3257ccf17ab8c4f53bf8e6117eefdff25d0dc2530934af219fc8d2dd2ecc05bf3e879172e2370d161fb2caeb296d7c103fcbf4546bbdf122cda0212add372b4b76141c8b5196caebcafd1e5f6f0e64b664d7489e6cef9079be84475fa5b1adf43ff5f11ad5d0e43e59992857f2d84a867123b495c1e6f0939950afbdc78b25450a5c6ae608d9a7fb713d7e5a2f6e6e217865aed224584a9637afd34be17fd69ece6616f3f8b51e2a0f5b864aea36bc517fd43ee34afa70f28e6051a8fffacbb8d45d98d52e4353a5b34a1e35b78df79cc8d66fbecccdf97f885ef509542cf2dc496646dbf456aea750bb30bce64e6cbc542f56f13cfbbf1bc5a17935c6cb0fc96bec6398fa5b9f)))
(br 159
(pk 0 0 0x0)
(br 109
(br 155
(pk 9 28 0x6b5b35072df74b724a7d407069add65bebad4140955dbc73edb32518de4d79044b41ed3cf8a7a33b387dd61d4d6e70da84fa03fd76f0370df76c9b0867373d4144d8cb7247d643237cdfa51bade61d467ce1b508642e798e7945a1d54ebe37b5c867d67d1779817286cbe49054edc2bed0db038cc1e26fd6de5f50dfdfbec5ad57ab2e06e0d17c2e7f0da9c4926414667593089ac86e459cdbc7f5711673050682fbab7667485f8d6a89e45b005baf55395d99094bf6fd28636f39cc6b71690c4f37c680baf6f9c98910eaf00e560316af9f6e6cc9bafab4a2e7fa217cc6f5a2bf2368d177eb5de6caa12ba9d990789a58d7a31bfd5372b0183ecba03887eabe76d2c437a9c7538e3cf6fb3d602c65e53db4a575b83cfead9871dcc756e5635b183cb47ade45f2d3660946cc3dd1097628097cccf33efd50e562d1998d3ddf94e30f3f59db1c73adf6544f7c958cce675ffcd4aede0bb2ef33cef25e69c1bf2ea32ed6bf6329cb56e4c4bccf1)
(pk 9 33 0x542d0a9322f9c86c345cfa11d208f7e2621953ef0cbf33b745a157d1bf168be908b352c8d0f5b8632484bfe17d2cbf2d76cc6e3ce3351879ce3f695b9a9cee2ee16b580f1d4d6f20efce1f6d9f79709e223bb9cbede17f9dc43f65c22bdbd586d2b717dbd0e34a30e6be8fe7690479cc8f7ed30ca8f9d7ce7ddeb1cc7e468ac5effb750c16afe5c5f3ef84eeb726cfa65d8cbede51a072a2072f8b4df1712c19169039d9d1769165de139a3c3f3344039e4efc5afe7a1b8dfa63bb985afa110b72e71f301e905eb82d8b96f45fc097ae838a9308e95883ff4153782c06d7358790ea7d1d9de347585dae8093618bf4b0d2357cc213732385ba613cb844ff423998cbe268082b2ae72185d4e6e277d31a2ff0cfa71c8e6336707de4feb705854b69c04b79dbfd26c2a038968e25c7880b7af9a66ae63e55b468958834e63a9f64d199bf2e766cb9cedb2f63a73478a8e78636643c05975bab2873261968de23a41f948d378ecd6bc8b55d9f))
(pk 8 29 0x15cb6e1d47acbb36e894372685fcbb74ca656a7d6b8cc4e43479f2e23a9341a63658d7748b803fd83ad922e46d17983565ae54b70375b9827652962e27959323cc62205f2b45cc256dbadd998d65425a26d3bb68d4389e2aca1cfee8bb3d2179a5348f26cd69824ada7650dc435781ac2110d3a1fb0bc4f26b16cd04b64b9f4e86e57984ee118399e4599ab250fdbb3dd318fb9665f14b2b817f3af2772abcc3aae31d3afc2ba5ab1f4af422bfe8ad9ae6275cb6e524b24b16b5045ac4be71aded6d8addc11eb35dccae6526b9de67713e2ccbb5ddf35dbe5e659f))))))))))),
(br 139
(br 162
(br 146
(pk 9 40 0x12df4a94569518f652b5d41d376991d7e330d8297d52f37d715e88676563d0fd6e7ddbe190537d2b43938d1e17d279762f0771ab3bdefd22958ecb38765ab75e90e09ae2052dc56efa2d2ce3d13efd0fc2f20dbe4bb74c48d7b8472f9688e54c789e772ce56bf1997d2c7a5dc15e9bb6e5ec5af715fe896dd6381e3f17cc42b4bb7dfc23b9136ea27d52d509b085e1fadf1084cfa9671fd0995a0bdefd0d8ee3c277b961f505ae91def17e2864c71e87bcc962646fc9ef437e8ac263cba199c72da964b7cbb1296839adf6e25f1f3024d147a138209bd20b5d64febb6a093b09a0ace1313def713556bf5147a42b76f22877aa56096a17802acead19161fafd5a40e5a08a6728b1e27ef12e1c67f984c0dabf781f043e41579bc8fb254c09a85fc6712a546090462113ed791ab6d2ef86c4d430254df902d47f9d4a91be41d2e6ce3d1689376515dafd1421d52a5847f773adbc1e6ac095e8735fd3f5676d)
(br 114
(br 154
(pk 8 32 0xef2a4be777d88454de36dd68f6d7112fde192a6c5a9822868ab70ec16b8260e3928859ad35ed7b55208d3723ab4a6026bdafb199be05374791cee164797c757a2a0b0c851b46da9238cd370cab6c81e2fb7867213cf368c55a825d0eabda3fea6b76ba093c2e8a6e227abdaad41da8bef719b352c6da289f5b6a486cda61509bd640b47699a68f3782d642a6eb709ef70448eb23105c1cfbc895e086cabda08d915bb4fc2bf02deab474be12408db903911cea65436838ccaf204621622d958a3941ef4d4ec84f3f9e6e3b6891a6735ed1bf345d569eed7286d81bb)
(pk 9 31 0x7bca1065fdc654779676b9b398cfa828107b2ca26dd75ba8913955b4b55fd9a51bd3cf1b6fccb108d8dab75f0e5b4298cb77d036f2ab1222910bdba19690293eb8f5c7f5bb5753411abeaca430d9f5aeb6c0a43283c08157e79e1f05d0282838659764ca65cb59e3c5f1ee5562178f765829050264acb3ddb63c2fe57189248dab2435de578291eb2accaf3d0e1f1b5ee77064cc7bb19f41e413a1605049fd62b22105a05ae2650259d59ef1e82357d4f76d1b5423d8ccd7631eb6efa31a2c7bc1c32d4d5ed6785f5fbdcb47bb2cff6f87dd74519c8b7bd05a987e7bab55ed408d7728ad56bd7e6d2cafa1b9ee871d355e8cd5ed7f07974f50aa2dac9df8382a088a24145345b593d7cdb412b3c7916e357b432de0325b6e6516b5d391998cfeecd5ed41d64a9b45d3108acb7de511e0e0dbd52a279967a93ecf153eacb7bd62da6abded7179970dcd77d2fcae6e5122b69e7ee8171ed6f87f6d7ba08bfa99678ccb59e3cc6af68b46296152a16d05169b382feaad8923dc9eb77cb8c3243453eb4dd83cf4b0f26cf76152f9c9ac223157b55a1e4c6475623969767b80c4ffb65996192384417392f9e79ef6e0f307059bc245d6536f1))
(br 110
(br 154
(br 120
(pk 7 23 0x4def40bd48a257101faa16c8af4be8739a2175525c4867fd720fe613bd824624310b1d4231cbf5d40fb246875be09465f1d825bf130ff071e82ddf131db1cd331d16218f61dc7916cd225bc470797c9f0ccc72179e17cbdb1ec4cf137aa0545ae823b10b5)
(br 60
(pk 8 24 0xa9016cd9e57f98db96f51aef99b56e7f65c52f6a95b8ab89fec42a0b2650c0fb224cb59e5ae718265bcd0486a953fa4d526199ab4ab422cd151ab79e71e3d109a9af8dbea3fde89c3718eaf6dde413b36f3fa84a68766a3d0dd37d9777d16c66c7369463ffaf99aaece3fe93d5a56e7f79c51bc9b530ec2b16d01c12e5912bc22873683db1c638d82df75ed17a33bbd0739092f4eac91caf6a146d155edc439ed2212a29928f5df50ac4a92647e5b5d060441435190399284a8d6b8fe136f7671411fc21af6a1ccbd93549843e12390ebe4df14cad4963f6509c9dbd7456a9b4edc09031ed4c33bf23d7f74d22aaf687928e3dea07b7937a12b64cc78b69633c5f811e7c128eed072a5a6bb6d0a77a5efecb726f7)
(pk 9 30 0xf7e5d5ed12a237914491b07b30630dd7afe46ace5883e984b68c8a3449b46f99ab164549678de578ccfb444a62f6c9e82224a74531eacb750e6d6596e9e57ff65ddde0286dca0e36afaf5ee210486646c10936c391c13640b661e57aca3c8e3acb54acf2d57850dc12de592110e1e215f3edee96259f7a987f730e10d7b47a396d1befc21f08e46da6055f1c9d1ca1c1190edad53ec67644883b927cd741bdf320e6d1d65c3f2f91c42a495e110af0abbc42bd525cafc66b238ebb593cf1236b5ca446f052bc76b281dd46d08abdab131c5341f9e411091be37e5b53b318efe6eea6d35e9a950587ac0c69fc79e3b3685d75cd771c8745a85f2ad758c48d57b45549d70943d916598f09393cf18faac4fe83d495ede2198f3c4ea640c51bcf3cda1ef49a5155ed13deb4f867bf9bd1e8aad690563f560962d737ab422af69b4531ea0e3225422d7f92a6d45492c27d47a83a29d98a683a2ebbe55ad3766e89ec726f811ac4bfa99fcaf19c2a2d9937ec82b6db8e826d03ebdaaea7cb502ebf98be2a46d9799ab4af5a672420905059163113d6254e941c79f05eea5)))
(br 161
(br 124
(pk 6 15 0xb76ed096f968390775049cbf52042789dbc69a7d65ec4f5d9f46c56111deb8964f9ba1b0a6a6a51ef27b697a97)
(pk 9 24 0xf63088463a66c9f64fbbe80e967bafc43632f9674c6d3b5e808d7a2ab2cb0df134509e4df56c44931c63f9be7aec48fe6f4504ddbed96d7411b00047cf298ec2f8481592b0db4d6d8ba7b8289bb4ce4a899111e84c87644f1234caa0bb3827b959578256e7995b118257c030fe256ee4be82a99a64f824ad7b265042c0b4715a0e0ac67aa05050dd52d75071325ef7e4a332d7b7f5bb5d761ec0dff0aefd45d3535280bf0c11f3eab1054f5629bf6e1272d46d4daebbc5de231fd9744f9dd44fd9c9be2c9537b34b224be960fd7ed331bb386cb214a9b92bc4f514dcf3d77aba9e140aa6c87ed30512f5d7e27c8e09bd0d94ca2784cf1245b3b0509f7e4731826f60e18d659e0b65f21859f25d023711ab7d0ba379ae9c90ea40b5f1210a3854f0b94b0ecf4435db8916b8ed7782d047abf5604c1cbebf0fc7a54e691f0042a00ea448ed77ac472f20ec651bd139e144356bed096d9a098ebd09af9b416c96e152889a915a398d42bde4a23b4c4b40d93cf5f829457c2a7658b6ee9ea5dbe9af147f82516393265d692e7b8d88b7624ba2b9e4acc709f76bd82487ba26ad10df454cc7eb3535167bd5a425cadb96f04767635e8f7ef))
(br 112
(pk 8 28 0x2bea2eff541eb4423b45295f4ff52569efb660f6492b42d897d621eba6f9f3c47f3d087af70024f02e97d81cdeca6bd4383ce3b5c297cc654cdd5673cfb70f74bb6952b705b41d5a2a471284f54849436d9b496efaac1f5cf259c25d7faa6ee226d75095b3c473189e8d0db8b5cacfa6a52969ae7b86faa4a506fa1a1c4b9691c4f368be0a3d468788707691a91d9afe07a580f8d36ab82053355b95e870df6eb5214350bf2563d258b5b66278fa8667d183d837c063eb8e874df46b88cd6a4492f859c9e7a6ea0df24a19a98d916f6cca92ce76678925e37946f931b54a8ec28f50e1c77d5ba1c7a80badaeac0f679efa24bd3527826f3d47ba94696711b36946e24b32525daedd56efe15b37f82c7)
(br 105
(pk 8 25 0xfa617d1987e63169597c8b1eb54dce231aa15a9f27d71197c4884358d5635154be691b7e0b2dc3ffb1d83ec692eb70a8a7dc0afc57b9011bea28903e091a5be11ae59d998e5bb7992b2dba9168250c6b4ab159ca95189751eafbc25a0c6a880df2d7e63c387c98eded771dba31fb325c3bcb45177d9c0904b7b57c9f21e1da2c2a4fb74b7fb3e86b04669712f2ccdf78e61c27add1a6f4159c236dd05eab3a88f658a089f54bc208eaa89a8969743c0d7b412c0efb7b96e0f31c61366ecc5f2e92e8a6bfbc1ffc8d55efe7bcf)
(br 182
(pk 9 26 0x766efa8c79ecbd4c7f59dba9b4cbd70f68d32e09ae493538132cce51a2c529746b89beba1d10f6dd10e08c537d424bfa8c751892f5658b39fc62245a2ebe85da920e3088b2e6d23b50db4650b1debef03f3e0e0a0b7bdc97c3fb2c6dbc63d09964f87b5492e41cba2b52a34d45f1fc45ef712d2ef2a6e9cb5cfeda65bdef57119cd6febda51bdc548560e6d26fd971a307b9b8612f90d146db350537f0c68f7d1dd4a31559c5f7b85f59d5ed3a7854659dc50507168e9eefb59dd19a1e0b16b2eb23357b61c6d154720ed46b9632ede4463799b1c0d85153b20b168e9ee59c8e22078eab3d502f7b8b2da531cbf7faa6e8c55eddd1e97cdebd05af6d2fe15cd25c3ee6a0b490a43f7f0a0943c512e824333daea23318e9459f896d84f251bb0f621f429c73256ea3d21ec437c9f1fd9654fde5f8febe0a5a58bde9bef75485ad6dc12e00f4651af4f3cadd6c73defe6d6e8fae4f73eeb57e07bf67391ad1f138f7c7be90e6bda6f5fc08dee2f7af66e0523567439fd778b51497205c5b4d3d25651bcf1e7bdd7c5f7bdc474ac37d5225e1cf7125df6ea6b6f5b)
(pk 8 26 0x65c0a979ef7ad7b5d4dc42fb02b1afcf3c66155f1fc3fe562cbbde1f9045d4b3844af1d07827d7d580a6797ef44f3cf0895e3ad52f1091c10afc380abef703cdef7bc29791df77e7a07afd2f6987b3cf7d9bcfb37de9baeb8ad8d84bd97ad44f2bd335bc3f588c6f035f844f46a8a48b62a8613f6cc66d7bde2477da84be8f7d18f3f2d4233d2e8da9024f75f76c22fb0925497055ef742bd59c8cd524b9f4de16198d57cc6bf2d))))))
(br 106
(br 115
(pk 7 22 0xc61d85f3b3b92ce37257b7be1f11c39f770e6f14be10f15c78afde1ef0789eab2d5bd4de72e38a19eaf686cde1e579f3c961f879e8abbcef55a6ad319d076254501a3de14bcc227ece1d98cc25f18774cf6a2ed5a2701b2018e89e1b33fccaf3bd7b5a44733d877a51cb1c723d916391f6e8e5fc053abe056a39d317dbcd5b2ad17e3c4be04a8d415eebb4d)
(pk 9 27 0x17cb72cfe1e4ee0b61f5ed726397c31b72d0f603cbe5ab233d50b398b08e4a3de913557e5d2dc5d8a3fde9d88e5f31d34dd19a585d0baf6738e34a53d534ec969780f750cf8da90ba65a58fca90bf9bf1a3bc3ef33e8e80d52f0be43b4b878ba78629340fc6958f4be59d2f591698c75014b260beae348e4b2349e529f52f31c86f554dd8ac9b1e22ca2bf4bc060a4b8e8ed7a4d1ead31dbe125148e1fa04cf0b4fe8d45b726b53dc69bdc3f07b265d8515dde312a78b748f66ac9fc976f92f3d1ee59bb6a4680d1f147700d1af97b9f5527f65db8bb721d1f2d17cf70b60447e23bde10513593b09702a9594d2a00a74e4ed52f33e9744d8f46be4d6f0876d42edbe452a0f902968f7b382d15e123d348da7c063b260fdd875675bb78f717c8e63b4b2cec2d2629952af719f4dd6a2a2bc4c5a69ac83c64fe7d31ce8bf3dcec5075ee4df31adbe356f011b220b26874b1eb644e3c2dbb0af72430f57c559a474dc3d8b6298cde6b7d526f47dbbcf))
(br 102
(br 120
(pk 7 21 0x35cae3c5a6bd96971286df7bde784a10ded3a9ae41e28edbcd7678cf1bd8e531bac7430bef3de66217de7ea64682e8f6be0479eb7c7e7b385e817114c1ef92bdbef5befe408dec76bc3f2df0b9d)
(pk 9 28 0x96598f51a0e47eaadb056a61f9a8e9677bc218bd6f9abdef92a40fc6c0adf2b4ea43f57cbdea482a853a87c5e97946cf4b15ace2b716ce0fa0547140fc0a5eec78634f9e436b967357bc3ff32df1dee21651aa4d9c4933c36b7cbb8add0fcd5ef2ce247635edf1d9ae5add5ed188bb10b5d1505e96bd31f1356e9bd968a6147b1c2b7735de7a04566cc2ba3525b988f3c81cdbb1e7ac9e66a1fb8e3bcacee6318abc7be8859aeb7f2cbb09a100f82ddeadf2bd3ba3c79ec22ae4c64badf8f318b5cb3be558eccc3517b7b1c15b95fbcf50a3d022b5f37c525cd74535d76ecdf6f918ab22c09ece8ae387684a2af5925c8f392bd9a4bace0af1b1cd7184b3c09c58e71a115f768ade508c5af96963c256785ece40abc8ba2a102f571456a2d4bdd97cf36753e6e9af99529765be6349827966f14b775a35c9adc26b71986d7e0b6bb4c8e5f65c521a0421fbcbe11053cf3b09f12df0ec9c68ad9e32ced670a9e7a0546b2432ce63b8a946a3a5bef3fed14c512663af6e281218ce319e7d0a341eaf354b3adf31cf79aadfb725bf8d3add6902e2b7c8d8a2fb50d9e7dd8622ced77c8ec9ab5763f2d))
(pk 8 30 0x1b68b57cddf7c85eb153edd1256f8393797d2da7e6318a6b0c8dba5ea366b73dc0f04b8dbb6d6eabdab75890c32cb18c08122541c329bbcda59636d6892b7d7ab7e221bb6a8502e24bb5486748157b55ad37b3cca83d4e636ed2da55ab7c496e873c62298278b4d37239ad07050cd92056fbe59acb6a6cf19e87d71496d08ac46212a6bbc86052e4a4b89fef02f246cf6d0b16448a44d9c3670240f992eb11d1a5f367b5c1dd50b1b4925dbdd4f93))))))
(br 137
(br 154
(br 165
(pk 7 23 0x27d977f3caebe44f723912bb468b31f09e6a46d82be65a1824abee460913ce4c89dca417abcc22ca434690376a510236e58c44c17919059e0f82cccd9d1704b969ca95f82dba4212596ef0a891b3c244caaad892e47212770b13c36e5d6610ff3c130dd7e1f3747fa97fc0b44666109ecbdfa5f88da776c3f4bd46ca54c7658e952421c948516ec85e9)
(pk 9 38 0x6cfefb6948d2f659a691c095bf7b5c5341d96a36579a0a35f6e405a9cebcd4a396ae294912ba3ba0ebb07bec4f798aaa9cb9a9672f30a6e7fc24442154a0bf595e61b35698fcd33d02c7c0b3b06f490e07703911b2c2c4cc2cb97cd5c95f65b48e0d86d1b74d6e1f5f3091d07592046d1b3b0efec48272c9b29b2e1d9086079b4690c1e1681657a98ef35bb2cd5f6472fb90a63ab2ca21e26ba5faddf81bbfbd32c64540b3f97d97130904eb656d7cc21135d0df9b68a76d1f1175fa117d0cd38d7d8e54e5473761084bdefb715dab419827bc7ff46d6aa8dc5971356a345576760c8e46cd63b5da34552f6a47590ea0a0ebdacbfea91245425428d35bd06cad137aaddc8a68b8cef0a8c5ffb03ef48e8d1559ca05c42e28391c533fa34166a1f59d3290579c87d17078921d4ae265adb2efc73290c8a9a8467e044555d4491da5e6a6789ef798efb9482cd3facaa4bfe1b41d041ecb3305))
(br 134
(br 165
(pk 5 14 0x3bab919981f5b711b549a24ca3ae8332661d229f829bede25eef6a6a11b484ca86fd)
(pk 9 34 0xde760ab2bd223439e7ff468fff2ecda44f56d527d40845f6a13ceb4a1f794554ee33d03fa3b9ff2c9ed8c723fa3486b1bf5395c970573b3abe3334afe08aed4a517acd1584ffc6a829932364b7d310cce218592e7a4136cfa20bfacaf43d1259e293b10d04113b0b6de1967607f42bab693eefc6a959d5f3ee1c116a528fc820784b792efd359f88646ab633b516923b4d974682c3b827f2b8ccc272d4caf09f5f03edc77876227fda84aba9f5f656fd0fd0e1728809ac3d2f439c882acec82ee2b3bc1d3f35238d55f714fcd55c550315c2d857fac63543c297e0ce40b5fea46d2e3555782bfeafd0ea33f729f3c6fdd502cbd545d4e721fa344935896d15b15f29d9b51aa9719ad177e90882874ff54860c595453f3eb4d652f56c3c46c143114c391aad9f5cb7425d0d5d962084aceab68d6aa113b157e45fcdb2eff9ac7af0b882a36dc2bb96a4695487a736b1968ad25def719ea2e7dc3897213b9b42b90c097a0633275a229dc9681ebd1c6dd7b334a9d2bc21ede0f85b0f67e2f96875dd9715b08755ecb03db608da1bd1a12ad94760b627c7a1ecb9f3f6d70f4b57afb4628753df93))
(br 158
(br 165
(pk 8 21 0xad5b6b2294feb88ab1aad98e7da3728ab4627857fff928e1ca286657ebe82a431f848450e9198e6f36b3c14e360882a337c2b29089b5016585e4c71ab15c10943a9264a4167b352f56df2171867e2a811cd137d3095eff8544812fa2612b2eea27a5e13fec2ada7176d361fb34ae715489ee37bdaa3395da5bda51982329fd3f4a7ff9e9fb446f055395d2f439b6098c1e5533fbb)
(pk 9 32 0x3f41f85bfda743c363b30aeef42b6596ff82856948644c7fcd2ae2852d433714a48a14adb7d83cfa0b1ae6b8b5d48c371a7e892ef0fcee5e93264765ed751e9ae908761f985a626749b198edc4abf5ff5703c420b01c0ab5948842e66cfcda2372a02d53f9b5969b7840b61f1a05b0b99eb769901b29f8ec11c74f205a902d859041727c5eab7d2091a27f2a18acfb029f55e6ac8e90dba85e02ffea417369ff825438f954e26a92baf09b45de53ec6892b4b719ab67f132368e528b69042e3d80f82670484c27cedff1ff0e7967538d9f1309fc28864f6955613f3f79e5059b68c6d6b0cd21b4aac2e025e37643229799a624c2d287b568dba4a6c8a7e333f8da1657fd6f04df4bb1a56689edeaff502159b1f4e86f2b1a6141c164b8ac4d5c5657b735a1cee36cfc42430fdba313ff29112045756eec15bb65e8ca733b74bb8d2dcc596156f177b2f292bffc2a556d197cd02dde173de7d5b888cbff0b63))
(br 114
(pk 9 39 0x1cbd50e2a73c92c09cf557caa4e89f1a88b2e73c0b5f95cbed7ff17d1184b5539e7357a6a632a71c39aacb1956072ad97fe4ba9c546d7d8aca4ff850eb4d5ce2322f9eaaa7e873ff7f5b17d4a368966d05b5ea7e6a192afb5386cd9c7abfbb1ffbf120aab211291f0f3f8cd36b259d8f68c46e2343705b5e90d6d952bd170293675f9cb3449058d7ca3acd0754ebf5965bcc2217aeffe96e30ab590cd9c49554fc427db557633a7e1511390eb587c4f563fe54167a54be9a6ae155db2bc28b9cbe486cd3ebccb38934a3fec6120abde2f32bac4576d56b2d4fa9d95a8dabb657bcfacb6697635a2aaad56dd6c2de18d55f64319c77844fa314a7e6a05212211552ddc0fab5b63d2954e121ed7e4b184540b1102eee1dadafd52808c4673192907c4b53559283de502e0a7fe8be902a0e5f1d369595cd6875e9dc965d)
(br 186
(pk 6 22 0x3929cc44dc59715953f86e0a89058e31f7424a72e853d532c4c554e2ea59296d0d7736dcf494898f4db173a9f98c6621)
(br 166
(pk 9 29 0x995295ef0595a88fc97568ec3b2e871db45d18438edfaa6a8731b34e6520e5c731b3d7e3f7118c30dc94abc33fcbccd531184df7a17f54b5172fd7a31691cc09292a2beb66af6767170a9c05b480e5b8933347ff882c765769a2ef7984a926de2d0efed123cda7658532a5bc3f07afdfede0871f7bbebdc1295baa93df42ecc8bbf9072ca176671c6294ab0f7e42f53992a18949848094605c49b484d5817b3055b32521a5843dd1889aa9492b1bc5737e68afdb1f2de2a5307a6766b9e74c6f5f5f833957266d26dc7d95aa8abcffe446644ab2c97645f6be82dff74011de59d4e54c6709f1bdafb673dfcf6ea278219544565966d2cedebf2f9eb9e4ec391743bb7adb8b2deaf3872b656dcaf63b1ebccac2b45c596bf261bdca9cfe1fb8a4362e92e33859dbcedff79b555d608ae2a632795de8208e98482c114364442873e854ec4f48a73ffc8847ddb89a5cf9563fbe8aa862b2ba761e898ed4e25a5cbd7f0ab95113da4da2e84bcc16df4609ab8baf36eaa44fb750953b6cc7cde97d65ae96ede2a2e9e82c2b7782bb7dbc11094e861b8be5)
(br 167
(pk 4 8 0x1043e8baed027d359b43d6f)
(pk 9 28 0x3e9b2bac4fe27c11a7e053b2a6b75e9c9aa55bc6f1eacb4d84b9ebecd9487e3787d3f668edff3919ab07d9a56c65b988d2a77ab48a8b88c5973b2e8af4a61c56469f23f292fa0e3130a8929b7659b4ae87262dc76d32d14d9a839cac959c7308cd7b021f5bc3d6ce5b99c4fa1c3f36f9827a0901f56a6e2813893bb3fb2c9e4d2da2b90f3fd509bcc9e49f3351aff8f53f1de83a8c22567641aea146f5ff1becc14397c661f8df5b3183dd513e5f6a63bcaf41c259a1f98ce46c871e89f717aa9cc7bbc89f49797d24424d7564255334cd1fb74533374c1eb231aba6c6656dc9445376dba72d4c241e33d74d32ba1c22ff98e88c55366d5133889892bbc4baa84fb3ca1daa7143158f221b3511a58ad7a332fac899cb52b6567a2bb34e5fc3d9f8225bab27e7a42b12c4572dec52ebd0465db19fdff3e94a7daaa7fa45debe333b3ed9110ac848ccfa3f8c7a2051e565364a4cc5ed3b147349827f34e4d4ac26ec210882848f4a65b878389da920f58bece5ffbbc5fbb3185092b5ed914dc677a18f34262e156efd53347de6bff767ff22d5f906f8489cfc7ff8826ed4e4e792e3d607207368841e94ac4a53545f4dbcae5))))))))
(br 127
(br 145
(pk 9 28 0x23cedc951ac84dd0a155523ac83cfefa31cf3cffef439847a5f152bbde17d828f44f952f8a91f8a9fc1ecb97df6a4b54c22a8f6743a8f3b0d276746f282b967e34e53307e45df51eb2332d00d2c23cafca92876ea1b16ffc3d309ff690d9d2b01b2e1d889aceed4a74eaf79dc865d1f4421ea5a3cbe6bbb3e5a4642adba2e45c8131212389e1e79d23cae905086c90c91a58324b69e265f790754dd85432bb1d1d8b78fa9050d83f54478ccfc91b484a7e6b7daec2b2f524bb188d90c3e0f3304291d39c7294325f18be44f69218ebec55c53ff506d8e6aaecd2739455a9948f1df3ad4d022bb235f4854956a5e47ab34fc8aebba8650a06a48f2789b8ff787d217f34bed7dff067d3ddb515afa7f2d4fc3faf878fe5dbc89afb652b7182bde7d23ac8cccaf78f44d5f21085c6ec554b12f480f4b56cd7543b5a7dde9765a19444faf36e9323bd5267b2e42b756c79a48f5bd49595452b759b4e54fa8befb6bb23ff34bf9a5e3159fda7cc1e8b497020fe22dd5fbc557d11fa728d38119b8c9bd988f575a5443af92d1eca7d5dbcffd)
(br 120
(pk 7 27 0x29d7a5f08e53b4e2997d7e8ad28c4a7d746be4112790286e253f9a8b48439465e9d02a2caf3694ff1e6eb2bded2ada8b4a313b29c5f79e113d38a5f0720ed4a7650a9a7e9692f4097d45a46626e53cf5495a5875f4f37169517ebdea9508b4d5ab79)
(br 160
(pk 7 26 0x3904f9d7f0ebe9dc7a6b6e9fabe0fc3ebbd1e3eee8450e6bab2e5234bc7654870aafa6e639530f2d51d998766b3f0a9ce58b2fa810cc7add1713e8707829c951887ebb19bf5ff13d961dcfef20c86cac22ca873cf65bff1a47a594475fab743a5e08b5358a9999967e0fcf5aa2fc792d662cd36658d45c7a63ab4437d2f9fb1e4bef2bbbf)
(pk 9 30 0x16e74c95facd0501d6a045fbb5191def166c71dd7e5f7d32e3f6c96e8b98ef365acaa57b7e6bae4d33b27e3627f1f2f052b79725e83afd7b15433f4cc5990836d2cb4bc4f0317fa61c97b51256871e9c226af79f4bd9794e36766fe51bcf15ad80ae3b8af56581c536baef8d984abd84749ff56df96315aacb2dcbdadb1ce822a721c841e56efd2f1531e9798ea2a49525d4a6589f1882d8283d527d0fd7612c7b2d34bc86adc78c43d80c741e4bef40fc9f3d07ed4148fbb2c88950eb913aaec84cc8f2f89fdd45f053b0eaa6fc5fb51de59c66108197c561dff3ecb7a70c5fd5254c795bd99e7a8feabca655ea0e15ceaf32ab92b757fccf392a26acc8665bf1342d2300c64fa6ce4bbe4d6775e416342698fe6815929f75a52ce67a929786940e55028777ccf6a92f59acb89a72c8f569f91e8703ca26a3e8835d4d8abda05a4542565381c699ed2b5def9188dcb8b94e2b31c4f26bbed396ec5dd4a280cb34bfd477229963ce43e54b2b3712fbd5f44d7111eed1ffa4bcd28710e52189acba73ce4665678b363a8b8c064dfe8aaacfa6234a6a5e18c5dc6f79f5eafd0ac571166c70aab6a9d4b))))
(br 112
(br 146
(br 145
(pk 8 22 0x570fcad8f8f43f7fcb47f617c828d9ff720847a362251fd8bee2fb17d5b210fe91ae36ff878e466a907cfc2f90bec3fae842da04afd24a9978247f0bcadf1a7088927d4bcda446fb5be7136eba8d6910a58437a07fb2471b2124aa376c3f05ce3a042172ff87df20ad35ea5f1e4694e7648c33cc6d904c1c7ad738b670bd6cea582352bd4649049a8ce0f408cc21d339fd04fd83da75b6813ec87038607e24bb2bd0538a07d4a9978454e3f90bdecf0f43ff14153c3da0b981e047221590f89f35a2ebbe6f6b4d7c36c426ce83bec53c6889ad2f4ff8a44c69d947ab44c4f82af41e978edf41d8761f0710c56f)
(pk 9 26 0x33cbed1bfe9fa5e12d296d2a8b8d6e4d88d4b7d263dc4e1def00f109bec90ebe96571d9a8764d7fc4e30414b1af78450e2736bf1370f46d92d2c8b22443236d1e84b0ed5c54132f7bbd42219be867a44b838647cd4a35a53f07f1e4c4b823dda8977e08676717d5f5f8fa4cb448f5d13246f725d490da7ebf0cfd85b6131a962b697522bdcf04a26d50c97fe457f15912e0b79c4157d4b4bc32262dcdeaeaba7e5df041b7b849a8aa9771c1afab79ee4191854ea65e1beef92e26d225d6c222d6d0b4f60409f5fd03ea5d90496a6d0e9f8cdae86cfeddf478845f7f1dbd436d9f7b3514a9266a168cd1b4d3848edbd3a97d3f31daa3d19cae67be425d4b34be56dfbec063b1bcf6462625c112c922ba09ad3f1d9684454a5d6c28c4bed2d6ef9135529c5a970b4250c53f11b0480cde5794a321bdb7f567))
(br 154
(pk 9 32 0x378da1c7a914752dabd932528a9fd15bca912be46d7b81ed098a70c4889e4f2cda33f8a81ed7ca29ee1b698f123d25c49367072ad89dfb2e2422fb155b8f408ac8ed7ac0ed7784d79fd483ba9ecc552a3d7d856dd7795302ded237b75248496953c5c40df8f56ef7ca7f3cdacbbed235b6196b92e9784f3d870bd150ad74530fce477a0e3323a9257a7f95650ebf25c2548c329787e0883a0e569711ea04d61f4bd0e41c26fd642ab785e554e86524a228e925261bc8ea46462db79947b690adde2a646f704a2dcbc53d1b8a047ad224856345e48edf2dffb4b1b4f7fd2db1bf286c32fd21085b74c25a432cba6eaea1fb347781397ec13641b4717fc22fb58df2f1bda813c853f0532ecdca0f09113313fb3f2093950c13fa37de8e52c35d21a935e9d2f5924a2f9e837f66b2183df20a331257a130e04e9ac9a91d7a3bc3f66b8e091f152de3fe5c92a6d3723af4be435756bb3477866119d92f1ebc2d36077da578230fd0e1f6691e08413b2bde16f0da5eb6c8b3f38fd879e764c089dfbda41184dac7a1fa1c3ecd83813839b5bdaea92cd1aec91c7bb9076b2dea57840bfd84c656f8df0240e90856411cbcf0a5f0413fa40a59647d7b1f29)
(br 167
(pk 5 16 0x205bc327d35b5234f72bf46f7d2fab5b679e0f7d92e59c862d259faf7)
(br 158
(pk 9 27 0x15a5a46a4ab4c74dbe4ae59cc6217bc24766a55291f2aed67146a8d44d9d29261345ecc37c6b48abc52f3512cfa9fadc1946f138b547ab0331bba8979109a2e196786c2a762b6273a909233d56d743657a1ddf693fa5e6345d6edd4aa27b5ef5454322d89752b7c36d31d95cd46b7a71c667ccfd1e6394d39ee14890c264f59714091a8fd267bb30dbde6f13e15fdacbb31da3577b754bc4f0d884d5ef7d0a8df1492b527140bdec889267825497d0db5e97885ba89ed2a51f51a7143358b88d9d4b7433efe4c77bcf41de54d9d1af5a7146b2459521aae50ec177a98e26a26b13caada29d583ce391a27e521995fc48f35979499494abb18af15c11aca6cde7d152bd2f45c3c14b286c8a7e9618e52d607bdc6a6fecc0f09f64636b4086fb6c115cda4a7890c1eb6df613cf56d3dcfa4303f8a9c84e2d9c125b6e52c602f64f42a6526d413d63d3f4dc531c6539a7b87eac66d74c6a2574b33459db4c6576f45fd)
(br 89
(pk 7 23 0x129543ed48f4d999284f9ac5c6d8ad17fb3e46f886a719e44deb912f955b8fab9ea720745cd644aac992892fb1eb5eb79ecb731e1c2de342afa55f9d22173c83cf7d2f7d98d7ac9efe4daa11f5c4c95fca8f51aa71f6b424a1857495237e7521c9e40eea153e90c2ac73b)
(br 114
(pk 7 25 0x252576a81548ac7caf1a9e8af158717f54a53d5f4222b15122527229ab5b63f8929494bdc3d57b5e4240cfc085ee29a9d5a525741dae8284e68ae127d7114d916a8131a6e83929574fca56bec9e78d5cb3414bede3dfecf78be6f31f1431c7598f0e3be50dc16c25590d44154e9f9bd2c4a4dea7150296b140efe3522d3eaddf633a9d67)
(pk 9 29 0x3b4fdc6c8b2363ecd9494e4ce494af9ee471c57d6e596315d38cc57f93e60416cb4571d929cd2f9ef7a5e9504910a752ded50a43757a14d98c8e63aba911b22574b3343c6314c3f6a54356f14d493dd0e1f92d290f3046f27814a137a5d91bca9bb3613fe2b87effd4eba2bacc78d44fa3df73f18da6fbd22f5bd6db4d5d5ff23ac83cdad2337da08caea528713cae763193f3b30b5d2d04b2ba4d9d2f6ea7b89f2111635e4798a48415a6ff9d9c6f238844bf5c6707a2c1164a49127c0f87cd1af52f6607c12a612c93c124007ec8276ac20eaede477fc4f90713eb7698afd5ff1916aa76be5e2795d6baa4e690df62ba599a6b3f2f4ed0e7a1bcb756559102c39b456f74a42aae4b16a7e7cc78fe767256e2e27917d2be4a4fe472f844aed5438b5a4f75084f2145caa8a2ab1cfa3794213783f5971408cce5a68777b41e57357669fb6cd91157fe5f15b9a494967a294fa42549f9d953ba89)))))))
(br 102
(br 182
(br 146
(pk 8 24 0x225f82ceeace5424c6f2e8fb56be508d85d63907331beba8ef0f071d5a5fba0a83a384c0c478f1aedf644d82cb5e108af60341d655cd46f34c095ef4979bca8268a47569fca51884a1b4cb4b74778aac81f0242234df147dc684f6f08c36723088e0bdeb7d9e38b79c9468d2bc501db6108a82d6de689922c8adeacf786c3c037706b2b157c0aad844ae71d424731c77b5cd4ba5698854e45fd25b29)
(pk 9 29 0x1055a47374be412bbde529d19ee52f0465a595f930b4ae16c5f8f10c0c31a10991c9f0725a2fbcf08b2cae59d5adf0e4f3cec115f5e8f098191c1bb2d2334bd1aeebd159082d8a5bc084442a36a0eab892b7468cc068f0eb7af43ba4e43b7e211bda89f4bb34ad5b50955ea0ba8c82e4824fb489ab57a2ab79ac7ff79d4bc668d25ed272bd784de562108b500cde11876df47ca41fdbc428d47823948b4a82b8a638d729378d75a52a19c45544625993eb7ccd2624aea575679ecfaf38e1dd7479efa7cb382cebe72111f6be255a9b81f3640e05d56f3c297409159b290df298f6e8e95c625418c52a7a4574bcb4d323bc297bec637e6b942d1bc438aa756a0494c11aedf294e853ea90e095325def3beea6acbc3582216ba9d9e53e3aad75a344fbc2816ea8dcf2ada46f79dc9876a5951e5d))
(br 161
(pk 9 32 0x6f12252656f33525413b96f819512d844f00c9896e52f0005acbf6416cddb71bd5e15f2c515a3801fda0b66f4360cfa79495d8c3e5933fc286f329503949d66fb75252576cea77e97dd9a8952ba5115e5785292628e58d0072913e3bcbe26970a854be3bec82d9cee9ef78646408d9fa1615978c73d7f51a4709219960515db6948d2f6454e963fb584d5e77215f8c6fd2f8c7b22f9e7968d796358882da9cd75dc565126422597c26a73792ecc692e2b2bc11acc606b31740890964b2576f949677544b2be3cc778115d1212bc16bd4a507052659a48c215b2a25a4f68a6b7d25915ab6596f2dd9e813234935ca45fd20aa3a62b6968a6f13b7c6931d1b294541086df49141c1502495443e2baf8d8811131c16c6d89f238ef412e8aefc3798f645494abbb325cd31f3bb2df6266edb82da2af65f79)
(br 119
(pk 7 25 0x26fd59615798fa2f7a61108d72ea59fb0e974b3a4612771bef24daf079174ccb3ba66af2572cefd414b5ba283fb74d679e369790b89169224b24a0f17baa743a4d1652590f620938b8ceb74a4b3f60b8ab183a1d8b0424835ab75092e3392c4b2b50de4ff7e010a5ab9ab290a9351564550df8bb795698dae84c6814664b15352d)
(pk 9 26 0x6932d02ad557daa4815bb490ac84b5d69828ef64421cd2a5babdf62aeea08b34af097d9c8295d6ba975319554927c16f29946c1d25bedcb2f0b6460f3c27ff4676ebcb2af86d2f0901884975d2ad94863e55482d87d023aa2a51660b6dd792598ab50735bf32c684b3140bde63a895d6ba5754917b77d8ac852f0da096603155a97e7b75771742fb58975e497028229c3e757a2d5e40f1095e59d677e5f890d77ef3c35a0ab4294dcbfbd4a41fcb168483ef3c1e1176c14aefb97821058792fed92514cc765af414d5dc37c08ee1f65940f5e4ee0648cac8d2117dbd2fa21d3cf5ea359648e082d8b37ddfb28d6f251ed2a41030d72f174845f5e4551a2d0186672966abd7715a6389fcd5f96f6d3902ee975175d9beca9bc8aacaf35f32db979cb18ecaf3c215b95f4558fc6a21158de564bcee6a9c576e37c52cb92f47cd6378de069787fec56be2fb2d24a9155e0b61d0f8ac3ed4ae2f878b43b6e8b049791ad6b30bf04ba2f45a8d079e7b2e0885f64bbf1f6acbe3bc5d3517b53e6998de3e5ecbc150707cb6f37793))))
(br 167
(br 82
(pk 9 30 0xf565a1d5b18b482ebef06e9cfddd1b64b85e1edc6d50ef8bccea3d17548913e3143ab5ba7bd969c1737464b7679eab38f79df104b1d52d735b8d1703c3cfb7cae2d7fd799953da8ffb0c47eb30b7fd3f4f4eb8858e2fe2b775c4feca6f79dba3e095a0c5c5a5ae765a8f38c1bc86e9251e4b81e5aa75985ea96bb8cbca951779c68b33f5e799ee2a94091608bfa448ed57667674f68d5080bbfadd1af57191dc5a55279e766345d5a4be3dee7a9971a82fd439ee314b049a54e8d54a09d8764f8f43f3cf7e9745e95b95374d8cc8e873cf594053f0fc1cc72599ef519fa507880974538122ee902d26202775cb9637a6ef32398e67a7e1f2ff15b87619438c4f3c2e83e0eb725fe6a97cb2d3f0fc132be4d63b1d56c3279e9f85d83eb8b7cad2194bc36d7fb09b828779ee2ad8ba4b46a2efd0940b2b4a3d5a83a85f6f74d)
(br 87
(br 154
(pk 8 24 0x1218a941e396f48e6d7acd65c18b694c31978f540b6b2ef38f1be1b8260e65638be63d6c32416540b4ab6d5453df071a51f071917e1b97a530eb2b1cba04e550adf35bec316d7eb5dbab2f7bd78883bec49642d1c8131f2c2eb4a2177e6d3daa5ef05a872bf5eae27ec56b8fb818f34c1c8e13e4605cbcd71932acdee36902248ecbbedfa7a908f38f6f411998e392fb4e54b)
(pk 8 26 0xd46adebd15bdd42fb65a2e8abd54a9d2f0675f16757953da1b9d2b60b4ecdaf466978948c29b798f6e2fb4884abd59408d4c50731d5232438f4d60b9e78336e0855b5090c56f5b25ef73b328edfa59d233cc651d1e1160afbf44bf2884ca251b1e2dca7f286e4706d9b8a823f3ddf65c3f07c1c56c725c43ac87e83ebd36dd0db163c14e6edc8a88cd52de6cc43123e919ec72d0c8d7fd7abde6a332f91e47d54086b8f6d1d99ef703d9eef785eddd5e2063fb6e655f35865ef711eff28b98e8fad88bfa8296b3204dd45ffdcacb3f62a9ccb2f92ed48e6563b494a918ed54826b6f8da40b75baf353cdb348f15f636e95a4824b8d0b72df241452eaf63ccb36a0b3d5b0ba624518aa8da811f88f2e8b6df16fcd8c832f3e2412cec717ce46614f2f6f79))
(pk 9 30 0x7d9e67b91c3efb43a3424f43d0631e797deffaac2b79e5a873a413385b4e8d15b3cfb79b2c62b2339bc4ffc2d5296e1de24f1ef5217ceb68c65f811c9a94e6aad37ca72d065238715de9325a3c192dde7a9cc267907d5f66d18857058e8b8975b9ee8d8a468fc23b69efa48b024556b2a191a3502adb4aa4def7bfe6ef9a9c4f17c66971055aa65efb10905a9f2a745127b93374a7e0a583d82bd39092f86d8bfb1eb31ba6a1488b5377bffe8ffd258994a81550a5827b92c5b6f830a3d1adab7659e7a9ddf713746d3b2338e1925d7b055b69091d3eac45138275c51ab70c8ac8a26b3a738e2bcb16765a542ada04b41d828d7b9544b93c79f52126a760b3263bd0e63adc3f18bfe79c8c48ec20931db7bfe79988db1a148fbda542fb1b7f5595b5b3cd2e1549a46ada71b42705eaad13f7412a7c647bd4ed55647f9a9412f78aa62ad56c33641be0ab2598e54f9ab4dbc4415653c8c366a89b69239781e8af7b094e32d25a48d9cf43b556e53e4c5a1969715de54de6f674685b1715497039779)))
(br 172
(br 87
(br 154
(pk 8 24 0x12e04ba8bbf50ef322e29e5510fcfb4bdcadc3b151eb762967491c45e5ef723c7a366be59a4c47b80f7b8dde89b23858c837c44b6399502f3379986d1b5f0a64bccd7b33ccb02f789b192e867fa19a3984195f31c391b8f25e29de836ca17bed175aefd3bbde0bb2e8f6d2599455ef3932e3654cbcc25f6f3de2eaf66798f231bcdaf56b8c6c862639b7893605b792cc26d7d82f4fec966b61b6cc7a2d88e4f9657cbd8735d329)
(pk 9 34 0x1f8a65717b1eab8a6fb07f0e9f82c8f9424e4662bb79ecf1a0ccbd566b1d516b9323f6a6bbb84d8ff29bce40c61d222bacc0f574a1238ccb3978558e91885206ffa32223dd4a41fde4678aa525e9299b2b1af433494f0e3669528aa7efb4d5975712e76655bc664ff5729acee02652679c8c43c91c4f6dbc8db44c73b0c3653636e94d64366de5fa652797d7a59471db34d6773f50cd9d5888c5565a531cf3d5ccafd1f994552e539468b94be79fa4ca59cbc4b807fa365e6462b654bc972186cd2ae6ead9fcc8a3798e814bdb4a4408957986c2f13dc69d57924944a3ca695464be586d9e156b91c163b25c8665db42b2fdd18e79e6914cd6c37a195d1de5986dc71a19196f665fd32b3c778815f2a23b6bdc09ede3d9b3df64b23c91d7afb597669ae36679150c6f59ca456b29c872f1c95d648a367611ef2ee639e7ca63c94866a2cb37de6df0c4e4add1a2efd05d96a256d8e477997f88b276b7cba65a29646d1f8aecd5e4a6471b5dccba4cd54cbc9d9eb653c8c2a7784cde449156635d1e88f7b7c1fbcf8f1672f4fc570e539d4b))
(pk 8 30 0x3dfd00db5779ac1f98823469ee97856da08d4e8d18acc1fc397be27ea594e742a6b2ef8bbcc7a4cfd6a275267ba52f34bca52b1e8a855b59e4a4b3219dab7291e8a61f83cc77a99ecb56898cc59d145c2fd3c084c52d6c4fa303cae07d6d2c53b0db86789d3a0546a481dd2b68613e213092de5652a2b8e3689827b6ca497125c427b8e1ea8b2f7486b754c48e9ca53119e6eb691f53e679bdc6d6bfede4264eb293dedf))
(br 146
(pk 7 29 0xb5bab8b4885189c73b822792ef56905b6ffa5bcfcb77b82d948922a8d7121aa5ba1fd6c81a31589781253c5a4986216ca59e3b64d2c3304fa75eb4b4c375b33cdefd9b2290df23389ef551aa4f74a4de26f7966e21f99eaa20b792dfb446fad2062e0fd07cc55b216a0a8936f74533df6512615f30ade9f764df1e166a7264759698735)
(br 84
(pk 6 27 0x2cceb2953e7bffc3f03da59a8dba456a45193de8a4f286b48ae2b725d5ae3875f3cdd4a45e22b6d48b38f33c6f4323e9ca548d02263b69)
(pk 9 32 0x9cf13e875e8a81979e1645208cf796a48b39edd4e39fcd4571eaba747b8aa48c3833491f2555dbbb346a6f87529a716e249da903da1d528974b03cf3d3543ad005ae6154c12096e5bbcf197da9d1462f37aab567fe7fc5b44563626feba2a84de3664345c7aa740565c45ba479ea53a37b183cf3d45c3f23848ef66db87ca52ddbd650e71632a514bfd478366f14f9d714151439c83c3f0db48b74a5378afeab546316bde6616d0ded2ac59cf1579e72cd31a04148858f6469f87d7a8f5125944b466a92b4546a6f93094989f24ce9bc6ad613f50f94f0e37de9ff7b8746d37c8607b51ecf0dd24c134c0bde27a9de633093f46f827f00b3aa7ff5b5a6721f3f5ad1a67a9ffe33dc7ec82c60ea0932b871aa74c6f7289bb052cfd4179a9c4512fb51a05b63c3a1d0b33c3a6d877ed7a8f4b874ad9331b522a1acc6d03c4a754daf5218631437d6e2618c8c973a2cdac8e07de9ee2ba4f29ba290d1ab742965cb4bd8f037aa268d4dd1ebd5bdcf229910ca3536812d37add7baf049bbcac14fc59b513c43d2ad3b))))))))))
(br 143
(br 134
(br 115
(pk 8 22 0x6abfe974587e33bbf698292d3f0e8ec84212fc3a3ccf9ffbfb2b2bf22c15ff2fe7c74366b4925be7982a3652a85fcfbd5464b4fd7ffa7ee9114ae0bff9ad244e4d4961fadd591e214b64b8e954d4ae721f7dadc760aee3b854c572db3fff1863c5f4b1c7bf4fc6b17f4b3a3455a73ff0e32d2e76638fd6abf38f9405a5c9d3c9fbde7be9e72a2d37d8ed94429a6aa9d964732b8ceae345157de9f9969d6dcffb59ef3df7e9a211c87def771ff5495a5eb7f79ef211d826fcbf2d29f7421cb1e358847414acd5aab70f9533fa31dd2f53)
(br 154
(pk 7 37 0x1623f93dae7cf50b7538ef30975331dae8f512cf2cf7e098bb2ccfc102c1daa919374f5114c7ad303112ad9679694dbf9ecb8a612dfb4d96a2be05b232856976cc714d071eb538f4bc451fc24995de8b8658e978f4bea16adfb79a9859acd4c1109058519fbc0cdfde94f1f3ba7e21)
(br 160
(pk 8 33 0x1422704a73d5151a1d4f9fa02178ae86333f8291da6d78d39fc533c9faa90f7a18ab13e726913e9fb547a8bbe753353fd0fe129848eca768f5de67b4c7d2bb2bd33e7a19fe89f39b72f47eff9a596dd7aa9e638ced5453e9a98fd45ef354fa8a3edbc12ddc7f4cf9065b3d1f59555a852c10cfc11eb51dcb6552b28ff486a747a9fc66a84a0cb4e52ab5d3ab5332d3dc5c6f79ac437d0fc7da2658b94f26235f44b9ad15ab0ec738b2fe8f08fd7a0ca6cc7375bd2de292da6c98439199e4d53faf596e784df43a475ef3c9d96f491afdd9fa3d64f9333d51e6388fc515954a0db5fa4d2679c83bbd1b784b7f965c14d63338c9ac8163fff06fcbf1cc54b)
(pk 8 30 0x3ba8829c9bc75e6ff8f4cf2facafd9f1f4567abd8fbd6b2772ffca1c9859777d7fcbebf67ccf1efbcd7a72ce7cbf859efda4be2150a9ca931432df530751ea7843aadf9fdd68bb2d63a992e47be8446609f12de13e8f97a297e421d57434ea6b7e8acb518758e47087a9aab4c87b23318ede7d53c55cf914de5cf8766cdd2d95b210663c18c558de83dbd0b084bf87a2056a355eab9d8673cda5eaaa573eac4d7e4560ce6ef11866fd0c430b046a4ac46eacf447d57157de4b90ed4dadb90e4f297e658f5bb496e421da94210b6a9f5c704bf21af6216ba1ccf6eb88c504be65ea69610c3ec55105b8db9a9d3ce52d9bc8f4bca5741fd))))
(br 122
(br 115
(br 178
(pk 7 19 0x589696adb2f8be45abaef7fc41e53a2bd902cbc5f3d15e9e20e0e65cf914d33aac3a3b96cd6226136756c0a44da4b1ca8d246f5693591cc25a7ac1450b4ed5269d18f38cd5f79357658feb285b4e5143aa85a3a557bdafb6c2d2be7c5f17f58e50ebb158ea0c5f8f19cb1ca7bf490f046105a72a7534b3dea247ab21)
(br 182
(pk 8 27 0xa7a77ac556caa3d30bbea122d182d761facb2b4898c5070520c169d1898441d1b49a7be4f74461261321785c84e6e06e9d4f4bda4ac626165784aaed9069b82aa55c201e46ca97977a0d013091d3777c3ea2a7ebc1369539d5f1597e3c8a02d4faa5ed2a85c6eb3ad557645ca3b3f53d60a9426622b23a3e89175e15c8c566cda5b714e5d65ef9eae3446a784d06412aadd522ee9bf)
(pk 9 27 0x2f82bd43c9847a2d698443ebf3de3697a3c267bddd0eacbf2b8a2fc98b748748b7e211e8444f43db8b13a2113dea82bf0ee774a1dacd4c6da8abf79d25ca3fa1da7a52bf46317aa289985e10bdac57f653c38f52f468ba2b278b46b3bb222d7d8f44f4bd0f641f8f8459f47ffc2fe08bfef3ac88ef645f2b59870ee4eb65fe9089ef2fea6cfbecd2367fe2896c20590b902f393b9de11094a505e2e78442ea1ec2f6ea77a3b7f79effd3de672ecc4131794b52825db8d7ed30944f295fad2b7f533f142dc9eacf45f8f28ceeb2472b8e908bf4f418832f95bf54f87effac43abbf7952bbd2a7ca17cf7947b49ab3d46d62a794aad97f4e2497fa4bf8a367773a6109e7acfa3d543de832641eff8844dd0dfac8425d4a436e4d6cfa6e252754f4dd6ef0acbde6b1eb4bec3e2e8857c5f8f4d)))
(br 127
(pk 7 27 0x4a4857abf2182bfe5677f7b5e2a3a2d3d52c49695522b753a462e311e5d7d2a8a38b7621aa4255897d65ba94c69ba16af4e51b291da5e2118db85d7e8c88e5fe951bed7b593ebbe1db7094bb4b8767a2b838aca916c44dcf8765d17eac84bb3eaf62e82ccf3fac56eb2a3418ae3c8f1d223949d696693ff6e5a0f6ddff1d0da02eb0528d3496bb2aa9da529f7e5)
(br 112
(pk 8 22 0x7bc1507592aace96f946cc980b952e02e5d283ecf16e4cfe8382a9da634bf2a989654a432fc4a67c14249348da608a98a8e15c4f20d1e4468d694622123dbbbe0a0bd196e670ed112d90efc5284eca5b3a2b5719914a826e52dd191af7a9d461b2b1567c4fca51b2c7968b7154c4ea6e8f194b4a8f4d615fd573df2a715518714a42456f2dd7c3baa65a326de8622189e5a67aa4cb4ebf77d45ef71ebc8a132aa11c884be473aa77bd7e2fea72a099e09a0cae5a9613258de91a0ee3eb26aca09d74e8a41208da8c4cd6cfa35646627a3cb41d13e099c131695cfe7597df29)
(br 109
(br 145
(pk 8 27 0x3bff05a1c9a2bdbe0523c67d53899d41cb10a128a72d8243b58d68b6e38166e139ede5462765d654b6e318a8c5a26f0a5e56eb0c837360f238636e05fb2bb91f4e7344d3305737de1b6332b1ea5b13654bc2eb28f4ae56de7bf3436fb8f0e93ca6ed376c16262e958c47aff83c1426e466ee16e7c37dde0fffc8db7c8e333deacfb808f51e2d4b0662bef1d1da1ceead9c721)
(pk 9 28 0xac9653ffc2ba9674e4ffaa8e6dd9f4b6156f35946b7bd108830a96b3eedaf5063c1368f560b23a09d9c74f78466f90bc532bd7a53c3bf4fa96cd63a5b7ef7bde3af0becd6b1bbc3bc641ddc218f0b4f42d6103e5e7bd32ed87df7d3c4b8b7fe1c6acef3b3feaa108ec10b61c5de30b97d0e9ac43ef0cac52f4ea8f1f5559a871da095083a7d4fcf854aecfafdd651aba93debf03d4f47b22576a8a86fb49689e212fc173e550a47b74e4c9a1d09946ded799292c66fb2a854b62699aaaa3f7876bd8f0cf3e758e9087615f7ab2f605dd496d318b5eadb4884a8f5b91f6283065ef439060cbdf055b4790712ac4ffdbb5e4b5edf83a7d3b23bde565bb5e474194e57cfbc21d99af45427d631e1da9c6c965b94ca33089944302ef60837cd98ef3aef6129d9ea830ed7b4623ef50e72ae2bcb61db5883219695296cd68f7d04414831f23c6f26b7daa6b23af442ac834441fbc2147a5b6bdff16bb9ff39519062bca965d))
(br 111
(pk 4 12 0x2eb75c683bb346b4a5792d0e3a3113)
(br 114
(pk 3 2 0x293419bd)
(br 102
(pk 6 18 0x42b9eeb0d9d25e42136f1bd7a2d2e94f7ed209d975a0e084d58152d46725ef97a2bef6bd4f65)
(pk 9 28 0x16455bc2a96128df7a0efd7ac622abf946675be1e9089b90bd4febd7c8294acab7c3fef3d59523a79ef25968cf2aadb65168ce7f5beeb5ebde743a557bcfe2175af56fdb85429cbb9f33ebd9d8492a434b63a770c5232667f57d4ca0fbdff36eb7dc60ed5f49ef1775e438ed7eb7c7bd4eff82d95bed54b65790c5431d74e86cb7f48b37e2ad7cd853a1cc43e36cebe5ef396abc22a77175377fef4cfc796874e5ff4dc544953ac5a51f21da0ca98c5e1b73c2c25f9e97a368f2d051740a9a8e1d6538c9c1c6b153050e8193a0f1ebc32fd74f50fef50ff54e8ec6c7acdc91065ddffbd2175a1dae87e57bed308cde17fcee0d85723df6e617195cf5b1cf9f20add3087eff8edd6cd3b9ad6e394b8f96fbd69238fd5ef0df46a92b72a392f6dc491dc8cd74f7dbc797a0dfbc14767f134c4ffd259f0faf854743f1daf471ec471d4b2d8678d5bdf5b4889ea935be486339b3c9f2252f71eb710fab8c2a3bef695bc5f53a5e07e9dbc422a4c3a248f497652232957b09abaf7bc2f90ee5b5243ad6cfac8cc4f2d94891ca4be215fbde477aa5c11dc5a0f9dab))))))))
(br 154
(br 145
(pk 9 28 0x34fd4e55b1b3508c4ee5f0c91d9a45336ab7cf52a6f7de86ce8c48defa70bd1aa3e21ebdeb15edb8e4990bdefd22c72f7c828a8d33d46ada19058e7b9acecc24bd669dbde1dbbc660dd97d8cb7a11153ecd7790b2e10c796fcfc217b897bdd05cf2575144f77c13ef1bf29c6b65508498ccbd10c792f525e9bd972365e3d43849ef372346f12e4a3a137bc9ed63dff46d591997ce47eec45b28de7a8a4c91e8e0f1bd7c9f8f91ffa0ba2e35638e9b4b3aecd67bd3c0eb55f17d4ff7b487c3505ca6d48d2f2a7d43ac71751724776e434fbc6654371e1ab6cff53117b2066ccfd9723c3e8efd13ff78f090a7f7a66417bc6c0b15ca086f4ec1e3cef5f6e4fb3df7af73debe5ed6c19c79373f710d97c3f07d3c27885ac148220a94327b99c82c707db515c44c33a7913c33fe8839131cda6afe8493ca6e1145390f72916e3811d4845b28f73484f3a79ac2f99e1194fca6b3b08f4f419f8bf5b6b9f)
(br 125
(pk 7 31 0xca31715f3b87594377ad2109950714722fddc1107372a49841c1713df765f3695f9f106cf94a872a41368aaf7f4fb2fcd8d755bbd07b03a6dae8790bdff0b2abf4778a60aa9096ba383642657f41c733d8434223b0906ec3fdb906be1d41d7bc5ea5dbdeda20c9df85482a1a0f7ea336cfc2108e7755a8db4f)
(br 120
(pk 8 23 0xbf29afd0cce0e8e77132400b91fd7ad628e7b626dd51a6c1e5fd922a3d46d5919c48242656a32c152422add3904f4af105a94a2156fcc43139f329e6d51e771064267f748a8612a3d72088441bfdec4195e47df89acb7876f7bfef345130efd52fe6cca4191d7a52b7591137bcd6d4f7859ef3d3b8fe24cb9621d1a46c717f14bfca419ac1346b277fd354d4e5fada7bcd6475e90c76bf3b9bc42be4d914ec02fff7e33d0629e565bdeb205a30ee3cd621a2ffc4f47b2ed37ea84febd9aab665c523f4bde638d4efca6b32a3e8c483d1c854189e91a5e6b47bf60e20ddcf303617948753)
(br 115
(pk 8 22 0xcb98e9b479c59626313d7297f4ea7c61d2be4dddc6541952b73f525a57c8b53e615132f2a289883a376cc74dda8dd7bf55a57da8a7265d4f3e45717bc62ca6ea51354da9f73465fcdced9333ea3a74fc41c79aa275b31c285415374db3e8f979523b33ee4a7bb35a7e2a2798e2fc9a9c1da7f78a8b3c7a7e8b9a9eea9f22f9f1279bde7a4b8be41953a994acf919a57b53b4d1a8f799473ef78a9c9efca8aa7cee9fc114ed37ea30f9dda63a6a6fd20dc9ac2cd4d9f2107d7e8ad259def5de6b5d86f94a594b8f7837d624a79fbbe6a2fe7d0725ff52331de74f)
(pk 9 29 0x176b25f078c46ad17be8c32cf99e8bb74c72ee9e22df9c9f9e836e8e46dfc7fecc41e5daea92efbdead89aed46c72fe6c9bd21d99f2a57bec434c883bda8c4c9d0eeb9069ca49de69527fe59cde3218f77db2ed9f518a94a1e41f4cbfb23df9f5f074830ef3e59d803c441d1a2b5ddf1ad38830dacdcf18f5b29e6c2a9bd20d8f269f78d7b6390eafe9ea631d465f05a1dff23864d6f44d9daf466f7a9d466397e3c096fc1bef57f15116fc559f5e85037c64fecf05327fbccb33b5cf7e5c6bdfd3c5504941b1da90769189160f5e8cecb9c73ea5592f9ef5e91452faa8c55f7ab752d25ec5cfe7b1eec0a6eb77a60a5bfbb22f4f5b90defa714a5ed6d364759152ed7d1e34012f628ff96f7b4d970cace116f6fce4540a836b917d5df519a8ce35a783d64bedd717bff420dc8edfa0c851ad38be3bd37a46a661b6554f1aa9419b5cf8d35f39b2159ba3cfe7bf50dd4f41cd276b21899b7529f4e9b34850675d2ddc774d74d8ccae8289f31dc596d41965833aeb28319efdf7dfea63dec776d9f65a8c4e889ca21)))))
(br 114
(br 120
(pk 6 25 0x6a77ed4dea578f4519985db593b8b4d6112bd0e6a83107041ebd3eb5e948ffaca086419473697f54ffb095cfa1f906098fcf9ff6f39)
(br 162
(pk 8 29 0x73a985eb269565735451ebdee3dc966073dd7cae6f5bf110c922b27977969eb04a3d2353f78b59f5913c7ea79ef2b89055eeb6c49694af7dafd0e726f54a0b094f7dbb15cacfe9eddf508a17bf19f5a9ee9a9bde573ee52a562434dd46122dcb158acec50bf2d67d660bcc6433e8ddb41c8e4b50bcc4f69f79623cb6505265eada058aef8bf4466368cefcfe054329f767d4137c78ae25bdedf)
(br 166
(pk 9 24 0x12c19bf1b57e65a9e21c5439ee479b07e526a69625bb96719aa2965496e8ffe32c56f117532cee79379c772bd154daae16771aab4b5cd5f7b29acc2bd2c753218e3b2d39298738deec8af97f042bc17bde66d6bd7d97c63cdb749a7ece3ad9fc5a355e95c52fd846db259cffaf4195fd4cbf5e8f5ef7a9ee5ffd9aa926d3fa8a295cd4d67ca416fb74a5ee4a7883eda572de5b05f7bdbb91cf7cb7eb168f7bf1eee20acdf51b439e287adb5338fabbe50df9c52da53ad9f527138ca45a3636afcc21ba2518b69cd294c13dede353f7bd6c85654c235defb0fa1c2baa657d24c2a75137a0b4de8bf6d2b2bbed64dfaf1c647053595d7aeb3908ab53c5ad4d7e1b37a9da62dd9a5af79a8b2cd4de196eac8b6df3e494b2bcd5283b5dbbef3531f0aba99696f6f9a9d93536ad79675fb2d05d651d1457d)
(pk 8 29 0xd4cae6a7767ffec57d7a5b34b3a09a9c50fd7a2ab4ca4d25fa75255b0c9ad6e716f38be8fa6fca37d967cbb2ef3e5a51ea65a809aed667b8c2271b6ac415dcf32eb6daf9f799f839fc6df532f98da2dd233e5b4e34b2b6ab896db5f696651933f44b7bd29e2bd4e2a08b72d36ac4a3561179a29a63e5b867de821b5acafa4effdca41169bb22b7c7815f1e7cd6cb696999fbf37af488c0a564be67ffda988a6de50f3d2ead8929e24387fc4b531f5517f4d3f13da61556951644bf7e2b72576d0f4ad4e7b95d2d87e7fda6a2d2a36d33ecb5f32a5bbf15d47b294dd7e57369852442551b4c537db8cf07a2d33de6336e6f8251beb51660aeedf))))
(br 110
(br 162
(pk 9 29 0x438710ba99a9d18a53e969dbd4bbf4832bf4dccb2d22d4f23c52f67a1fedcb23be5351dbea6f52df487715a9e6f08f4c22ba8cfa278f47d2d8a19ed6dd6498cf1a8fcbe560a1eb533fb1fe409e1bbf25b74af0ee26a614fa5bb1d0c50db85bb53b1ea929babbe45d41c96eb053e794ab113823e608ce52bc2a799e64aa341c4dee1f7bf4479d3cb7404e5459e1fe0bf9e80ea31f815d9c2ba1b53092944f3d0dfbca3375b75fb3e638beae51fbdb4bff793d5bd5a57b29546b10cf2e51e9827e44f8fb7794cf7a8fac63afd46266290851c31fde3b6b974d73fa58f7cdcbeece21cdf20f9f0855c41fde1b2f6aea4947ae9bef08ee29ef67e082514ac2813efa210947a9afdb63cd733fea4309baef67f0636eeccc77ac11537fc4ef9eaf77c9fc629dd482ef8df1aff55bc51eea51ef46d21d9e11fdea8ad213c9c386c4fb90230886f90c76d32a13565a6b8b48a21218498eae31487b5baa5f4d754839e970552f25ab87b2f8f7f09fcde3dc6d01ca4b2e24a484c7afda60908eea531f5cf2eb5ec866784ab71e8df9e4f560a8852ee79097c9ee56ece325192fc9004bbc37cac4fbd9cc95af1e99e13d7b5f8aa28843626eb6398a41be64ab731ff9fefbb)
(br 178
(br 112
(pk 8 29 0x167d7a3e6848cd2f2644f845915967c3b2d92f2b2115b78de145514edb14a6396d94d471e085fcc520e7ace5b64bc423bd595b120a4bbe94973ef0ec381d856f02dde1d8902846cfa5b2f8ae3c1efcab8af81ccdd78a521bd0eb568b7a627d83fb7853b2ba9ed4d9f4dd2d8ae43d990dcadd9b1ed600aef0632f6bda4e5d9ab8175315f3e27c965a5de2232bfbc3b2da1c249736b48972d5247bca71e1d0a6f53f4c16c7bbe212582eadf171586dbdfa97c37ddf56ca95509d244bd3c5af7)
(pk 9 33 0x745eb7aef6f7854e33d4a824b8f564665f69143a5e14ecc95ef02ee92996d9f2bac4d4cfe1296df68cc854f21c4282f735333eb2c76a0ef537d9eea26abd67ffe0c9587a72571aaf5fc4ceba425eb09a73733f62eb7d9293b7c83f96c0ff3f495118e860fcfade5ec38affe17c737ba98fb493de00280bac7d59d0eb1513a085fdef6e2bbccf767e2e1b6397d699af914153b490d0e3b5894aa7969a9a1d2ced8f516c9b34d77cbc2ebef22df84bbc7e2957a4b97ffe7caf7be5b63edea6d96cfc1c79ab27c109aebebbefb08cc7218969459de7ba6984d88c767e894f6d3de53d03a2a92fb13e962ba8f7de09215710cb20cd3d039a9f7c43f93f8d4d0edb58886f925c7b9f0fbefeb38e5751ea5eb242452eeb2389f2bac454fbda6a7cdc844431f5367d4f8b944ec4709374af2f7843c8ae3f6ba4b1f5f266d313ebd45cb63c19e560a2d2b8483c62ecdf4428d1ef7d4b8658e15d03d886f560f273c6672ff828ecf78a358b8ad17e50e355f28fda093))
(br 161
(pk 0 0 0x0)
(br 190
(pk 7 21 0x3490bb35119cfb3a8557bc327a1daab22fb7cbfe7beecf45d93f2f53a18853a85ff938e6bc55ffac8b4f7514329f22fb10db843cf25edf23b7d353e4f943a9d0f75037b1d56ecd77d13c43cb0f4fab13b7a876da6a59d4ecf158b6d550e866a13e750af0e6abf259bc4fc2446ab113e0a42d863c3a9ce3b22211d9f499d)
(br 105
(pk 6 23 0x65c5ea82a34bb2cc779a8829cbed6e312ef4c38747a7b9c92cbef7afd6ecfa8828c5f73a959bc6a3b41dff078292cde33392b7dcbc7bcc715b721987575589a9df92fc4fb8e7d)
(pk 9 26 0x1647ba523bb731dfcb3955f2ff855639f546d325e5614f70aabdb8bbef93dc1182e697ef47b90bec59c14ec4356dff0d8ecbea741872f5177bf4854d2d9cb4d97593b13cac96646f5fcf3677cb755252f3e96dd88245d7a8771b777c84c94aa63ab62e959ee0a2d36bfef96a6bd4e82197d857ff5ebec669bc519686bb168cd8e2b7d864de9d4c2c887a1621351b69b8cc2304f9582ce8ef784b39d83226dee76726916b5f2f2f91428760ac759352f7ec66352117496570e1dbe8adb6fc43b1dea3115d38ce53d24c2f790628fbf21b2a9b73e6686c169d90c0acb2a67416979daede6b75b6e61d071ebecbf564d95ebc7db342d693b595243b1e8d9a82d97db8c0f299b3abf15356ffde9290770e433fe361455567d7bc2b5e9a9dcb5f198779f35d213de1e8310a692d3b198779f11d594e860ffec3a0b7f0ea4be5773a85a43afa5ea6076d576f784fa1cb69b41c167fd5991cf823525f633163290595aec4faf9ef6f252422abe48627c5776f319df8cf798a6f99b92c36c3be5ee2eefcfaa325a6e5710fde7b8fc79aecb17995acd6df68ba9f21c3a34a79bed7125967d14def7cceb4f))))))
(br 115
(pk 7 26 0x1e7a442573b8a1f59258832a05b902cef10eaecf01fef6397f3620d761b051d95cd787acbd57cf7a2ca4a92ef4933af085a5f1077ed29486da8d5aa0abf2f9161b48c1b8abbcf852faafc3a62cb69452464ccf95116476e7779d38f797ecc7c12aab656d4d4f)
(br 106
(br 161
(pk 2 1 0x10dbd9)
(br 162
(pk 8 30 0x19f6a97a0e4def67f6aa03a1b8f43b43886573ed7b5d05b2cb0937128fb7e5a6f10a2835f65144d5cd4b40b61108f4277e6f3a5f0d4ec365ef74391951785961e0ffde358a8e2b8e97cdebf7bd070582b2cb2cf884df6f94c10934567cba7594a7d13c747a6786f8cebf5bea2f7f98ae6a79c3acb2c1d0fe21d2984add1090def6384c5a6123b4cee3eaddc8f4de5f21abc6e9d916cd1e884741febc369b99f266bedf050379f298459d87ed2b7d9a1b4dc426ba60a7e66645578239d3bbf116fe0e053b73d692bc3d1fb6cd778ed520abef70f0933ec52298a58f735e3dedcfa3d137855cc72bc52a5adf54a359fbb)
(br 174
(pk 8 22 0x31c425bdec36f791ca50862871dbe2e9dadce3c89dcf50e728d2f90be46f26a496fbac75f5ff9487fd7def0f4844f949fcc75252f14c3d27c4b7c77b6df18adc6536978a567be5ff13525ee252fa143b25eb2a27288cb4f796f9689271c422e9f545c43f3dce31e76e52ab8d51ea94d5b77a9865272cb9db1ea398e459b2dc7e14c4794ffc15d118f652294ed97390fc2d2985b6ee2e37f9781dea9695cb718ff27af787e1d9757b2dd164a45a71f8cf7be59e0b6dd7b311bb291b192c85a32f3395125b5714c197b9179b2cc38bf9cf6e93097b1f545371511b61fa2e870d53b3dc92916a2610fe5f7add0edf43be322c914d85cf83665f5b9f652f797a9496bfe7b89e90a50673ef759bf)
(pk 8 26 0x34d532945592466e8fad73558ee29b6eab3c8c88c6d96d222474ef5223e35ed0e6bf4969bc772f7ac84316943228c8d37e3bd237b83bdf57cec9b17e3dd7c4bfbc654ea933f8d490f497afdaf5eaa5abef2ce87918e5ff0faf5495773c8bede719d89e18bf9ffd25ebe9ba167bf693b2d15ecdb97a67b2cf75918866df3ad0e71df97c99c6214b25227a9c3659ce2246b7c88c8659c6d6e7b3e92032f310edad3671bf34932d062a57ca5e949f44d7b152f8842deb6bd9e7123b39e7cf5bed2d7b4a9b130b58e699486f95ecd1097c921eb7854b38f44bcc443c46638ef338b3d102fbc2fffd44ae2a1f378852c5e8432f7c97c767ae4a2d5bea226f7bb))))
(br 102
(br 119
(pk 6 24 0x5a0d5d429b47a0e96da6096f29e41a592e53dc71065a1316c6b2c565d8a20f5eb75933d76bd6e967)
(br 203
(pk 7 24 0x5d9649a920ad790df621669bda9a52336537a5f09967a21351bf06346cb53ef319dba83085a9b52ee9c31cd49d3d2ea42eebd2fadb0d8f363ab699f6aeca8ef965edbc63a184e8906742694d18eecda78754a08da4ffef28c6929468b57e59d2c5d)
(br 62
(pk 4 14 0xab0afc76a9090fdda889f20def468ba8f)
(br 162
(pk 9 23 0xa7a291fd6f7914f78c72dbbcbe0967e3ca9bf5117ebd98e74af67c5353dba2f286c8ae122e8451e57ae7b3c1d047ef45d719ea137af63bdf18e45f673b2651947445747aa69f50a2ed7bbe67b7457a78a6b31a07c2d6153d9a7bef6bf2a7acae3bc7936bb536eb5e9777a891c55af711b2cc267a2e2985e63a9e3ab2f676bbde865979bbe5f67c5191c8745af2fb3eb2f3174eca34b6a662049ece7c877757b2b14736eff7b1d5253fd647f7c61a32f933bf171d90da9db87bc2f26f08b5172954f174af3f97c9777be4863175f1159d08d5fbcf9ef0be43c8c752916fda651678af4a2198adb1d892ef8367bcbbe8dc8a60f666cf977df90cb41d2d0c50d659ad28edece7feb0c7e2436bbae9e53dc4b346f0c69463cbbc4c0bc63468d1725da542bd863df6a6f97853715fbd7e2d53cef8f650f14bbb)
(pk 8 28 0x14feb04ffc92f76f352517350c75089807bd2acb53d64be94b53350c7ad3aa9ceeac97e23b858d73b45cc7524d5843b1271dd054df9a9b397da216a63cafc2d99fd5b4dbaa7525d6d82cee8a613545dba67db81165b7728b9694ea628b6b2bd5db89d845baafccf7bd77be4b2bbc53c7b3b3b950bcd4a3ba5a15ca86b59f7b79c92dbe514b4a7bb8d62473df108ad4e7639949657c0963df97f44997618b5e3e0a2d4b)))))
(pk 0 0 0x0)))))))))
(br 137
(br 154
(br 145
(br 165
(pk 7 16 0x1e2aff8574aa5efa490dd6fd29c7c494ed282549565574720f899783ed34bd8ca76ba97aa47a2a125f7702c7c24c7ef0038f5973b82343bece8ef816e608cd5263aed172c7f502caa51623ef345d950263d6ccd0a8fd3c1f159b8c013321)
(pk 9 33 0x376437ff08a05648e5752f0f9e625ce7c08c24166d6d967ec721687029d8b29914dda7720414a837972f7b62647ed746b4bc820a63fb1dc44cd79f7250231f5dd7502300105092ee8da88b0f829dc3f4295b60b152baa3fd06d497aa8c24164f2f5da0ceba1ae56ba1faf7497bf666046875f2ec59cf9c84a2ea3195b66d154382ceefb23a6eed97dae84fe93587c167e5e816bd4dbedcb4c8c19eba7db7a6a5fd30780f058bb116d22e565efd2f8db9433575973dfaea9f2ac5f2eb13d524f2f34bab755bb89674114ee3e448621aba6463442979ac11bb2062e3587f2e323af897b02f3fb14e66eb590bd5a8ba0bfe19957bcdba45b8c882fd198175906cbec2b94eb5755b7683cadd02f37151845a4493ac837ad76342f6e9ef4177db4a98bac64608bed7a36c61a9ef33ccad4446d1205cbcee539fd36ca1e4df597dc8f4118366d23bed75b2822d50a4421b5caf8231ea6d321339a9b698f442395f5182330db6098895546f91c8227bd0792b3c0a43f1252f6691c7cd9d6d97d9411885da2fb58199b0160f5b6e50731de6d71b712fb4de8d72e5efd9d084670458c88a6e1e5db7d83ced14cb398e6b1669c7cccfd0b8ea2f4f))
(br 165
(pk 9 30 0xb2659d6a4c10b81bb4a8441a86c4bbadb28dd1fe20fbf8a62356297a2d8db5943b1b7595427fd334d6732cd2adf354aed176eb2ea618886c6dd4830bdbad4de77b1047da483525ba550884a2ea37d8ab2b1ca4906fd812c4add4c63339b9634f14624994dc3f14c220b083a4ac57b519ff097f7ab35012077441998242b9694d2c8aca9d492a66d3cd3199669bb365e34db4e5dc79b91999e5f14c61d4d659ad2ac4c71f1dc9fbc0b38d9136e908ed07da9cbcbe3a87524cb2edefa97ea0898ee146cca56a9efd4db436b94695137772112f79c0825d4d0ea49988d59b1c639a6c7c4dd72d497def219fdae9789e0075253730a2d8a6838bef336a5fa9a1c745f120a8265b2bd4f30a82e48d0ce05dcfd1f234da824ca9e236b1c14f2a4663b5305712a83a20541c533b43f69b2e32c6d12e4725305c92b4c76dde39a734d661e167918e506ae8265e54a5fff04e922f36097daef2abded217bfec701e24b31f20e6589439f6c7330ef090f29b69d91da5fa78b216a78f50ecb98032f6ba0f13e63909ae87c6d8237da0f854d8f5e132e57bfebb6a61f59876921c1614995da97adb61bf)
(br 115
(pk 9 30 0x3520365447bc6d468d106be51ef84f7e8c5075197caebfef354b528a94ff8f877ac1b5264630fd9772f0d99ad39ddc9fb3f32a9c119507cbe249534dbed95d63159a6e69b581fd26a5999e7ff283ce4919958e9b35b4b4c3e645a6d46c2cde723329895e45bd24dd12248d149ad7c9f9cfe81efd392bc3f0ec6c57c1cd5f68326e5f7e285e6835924a5285d4170a988639f3cd8eeb32d11064d0e6567c63f7b8f7c63a7d364fd671237f18eb3b5d4db4c7fd21f8e6148ff9734fd8e4ca8302329811acf4a17c4abcf39f8779f13ff36316739979e65f7d8ec7ca2d35bb4a6d976a694da46a4d9bf18cf382ee083a3e6d2a70fbadef1ea7eb34614425fa95ef0fa1c9965cc2cf95d7daef83e253f758c763196ffed5b14b45c81b73a64d8fbe4ba4fea2424fcf5e1099525f65fd9074447dca6e41c495f2f0c6733f0a3de51a918997607bf7d997caeb1a4ea04c71b28d19942b94197e5f8d84614a1f59bf397da65e6c08e5e391d40a0d3f3b28c579d54a7e8704659d64d36b07ced36129bbb8587679afab66120d3f08a8cee55151097ec74f)
(pk 9 35 0x1c9fc3c54de6f5136baa24943c3f0ed842ccee6c31c3e0e1d9990396476953f29acfb23fea5e1f1cd919503f69194ae802448aed2fbd1361e1b4bc66bd2bcfefd207ee9efc53b9cb97ebd5274c11d1a61137d82c3c76edb350702fde04666079aebe3d0daf659d0a5ba2bccf5328967b6cf3cb8bf373ed037b94cbc506328cc8e08dd69b9ac621f71418881ed4d371897c81d37153c818b98e59c3e54130465f7ee5cd61f5fb8b5177941bfb9f95238e31df6cb0ee046419bb32fbe4fe8bdf9481ad90323036a539a722e8622e33fa2fd4bc4ca546b9efd4c8631723d0fb347783d065dcbf3e0c59f7aa8883639c68564b2cfdf946a2e27bcabd536d32fbf854bdf3122ce0df79b890f059f7bd06b36e06d675fd6cfd7bddf5f8ef1079f2ceffb88aacea60ab9f7bda626f515723318f7e634dacb520e398243d25bb537a9a9fbdda08beda99e6c79f8b18226a36976d6e2ff5df37bd7afd56e9c2944fbf088ed9a36c7a31b3e26a35bb52f4a8d7df77952f0a21))))
(br 112
(br 122
(pk 9 22 0x1ef4cb7ab9e9bef72821bd19ca4da10b066fd294615cd6a61b69eb25a923798c28379340e692cd6367f675f1497a549cbacaae3c194a2b8d13c4b51b68290e8857cbf68b453bde2282d23b1f1bcb70464318a043da52572a9db34cac67e9092c2ba2b2574a596a43b10b5af8a296949c867d1c18c7947a05df69687e1c40c6886caa2f5409681b6972853ffef3293bf2bc8128faa8ca3bd595fbace34a5ebef3e462d9ce351aa9f3a54e4a494aaa9c9929b703e437118446da8c52aaaf544a48dbf7ab0aaaebde0526ce265220464920eeaa7919ef4b8252865ea92ab6ef533d47ef41046248e6fc55dd4bda754e50f67291fb4696dc1f43f7aef1de67886d2f19f237cf7fa9f2118924089bd5a6bf1daf5370e1b74ea31ca9d5aadbe4da1140817a30c262d4f48db454a6934dde6d651348cf9f7a8a8cf9b7563e49a9f752d3a51833ef0e932f5bceb6d30619fbe88170c988dad4c660b8eda4294640adfde2112728a3f78982b2acbec62a7692ba5891de867f7c103)
(br 158
(pk 8 25 0x416d0a36f689e3169fd27e8707c165538d63431dbcc7df15e99d9a1abc51b6fbc6671084ded466635929f4231fda0f21a8c83ef7d95c6f04957d1ad3811e52b9bd8348c1609f54e117d92c24c60f1a957fc7a6ce438d36615cd3252670cedf6f6a8abc56f45729ca9a94fef38d129d2c8118a84d57b33caaa313db49d4c7ca0ab5658d528d62be5d5fa8233eb2846afeb68c4e2aa262cf1a9199e41279c7ac863df42596a51f12de889be9a99a9d1b8f6675a091a82d5ef711336b58da41e372e9431d652f53d1adc9677c666f60c6fa31ac690cb7b7ac1497c44b2f783f51297d71b8bf60460e09f56e53ca40a5fbef15552120df2aa8c7a80d09528635870669cefa0c6bef29495e8d5bd2f1be9e3d6b1296a6f40addef759323471e0d1cd)
(br 166
(br 114
(pk 7 18 0xa7854be635ed6c12aef53ea08d56da2bf4121be6046de37a9f57a4043ec198d7afb2bb3423c559069ca78aaefa9c4f41508c5b52c124178251b8d4ef7b6e917a7a9738b53508c8da2ef6d56ed95c2145233db3848af3d5e985bdbce5a9a043f1af4c821e1be697de0cfda15ed76a6ba925c6b4e089e83ec1e68965f08df669bdf7b29)
(br 230
(pk 6 15 0x13c3ec19df6a05d4b42eb7bd4471da5ef6d3e5a49e0f60ba2e9192da5969c07a04c59729d9eca7bc3eda3693c6da2671b42d31bf820ad0939e2781ed5f9f3d466d5399ad9d54f9fb)
(pk 9 25 0x9622e625aa2b72dd478897ba9c5d627c174b8ec4b931ae5221abc13bd92f512bf125a523b6f1a8857a66d90c215d2968f85a6970617036b342e2ad44762b2b8b529d3246af0638338e52265782ea2e57e19e3505f888a47fe4b3a8bdebbc4a55ec20fa596e3d263b6f8225c2657827bd0c16d0e6793c16f027a45dc6eb2d1d95bb377e0ab627fda0a8cf6f82114a5ef21afc717d51a2ebbc22437dad64b4392f5218a52e226242525f93679f6968afa42db7821243a70d4de55423b1bd7a77f8a1c995241f9afb42d2f4a8d45ace7899f4f9eb9e874baa43decddf0b42a97e95df2b7218e5a12f9ad602356f71571f6fcb35aef554bbee3044b96e35d4c1ebde6d394e7153b517b82ffb4c86de7d578554f2b6997d832b9afb573c72522669e869adae7a5c5226ce9cf1cbe9bc7a2b6e175273d5aa7a0437c40173c9f5aef53394243446348c8866f093677ab4dbb5c88cfbece668ad38324f2f68182a3f78b2df7f94ca1556ffaa5454e3b0943afc7bf60c44f34b8e54c8c2da71d81ff6923eb1c7a24c038fbdf041ec455b3295096d)))
(br 167
(pk 6 28 0x204e3df538982b491a38c1f953a1def696929bb340849f3ccf6ba9d52dd5b433e9433aa9174b9174f2f671d88756e43393f946d6b205f4cf92ea17cfe86d37fed3da83df643)
(br 174
(pk 9 31 0x155ef2a66160caea782b4c4272116913daf291538f533194f4a5b40cca4ce53fac94b5c1760da4db024a59f313e819211b44fcf9f425df75b8cde50a04971577fd5c6a436ab2070744a15b89e1c6b7812d312859ea233062af89f2578099f6107ae2cba6d652f67d9181212bc812374b6824fcb78e2ace56eb29b2ddb5c70503fdf50a02d25f60cc6388cc7c4f816ef1db78170489dfcd15b90ce0405dbc7672334b8fa575911d8238d02ec1968de72cd46e9876a913db65304223cf9f2dea913d7b262ded107890f017c9f59eb7168dfa654d6cb7b44b53948ad39a44c29497bd9529c6d5265e1cc71f2d2decb410a5c8097fe41552969b6045f67f5335343b3fdf353378522e6f2bda5ea6330642dd4c7333e51a2489e5b9335fde7d0a99e7533e4a4ccb9f7b35c84366efa9cc7407d9cf9f796e2797b24c6862c189e5a69b0866160860d5f046725cf9e64ae297da6a627caebd9682d60c6781ca80a542799caa23da27cf9e12c1e6842be10f7c1d96d75723257bc194463d2a901c1f1ca02958642437cf9ec8aef7bda9884a871da6dffa37b589881fd6d43854db44197e9f69ca7eb0a52a338c4aa50fc82bed3e7a2e8d2da3)
(pk 8 25 0x3062bcd4b5257a258f633f7863bd4c9c42825d0a2f8359198462843ce5a681125eb897c97b702a04a1a49b74a2961e92a15ea6e0a6d71206c8ccbe8ba35a6ae2b9857a3d3de11865179f80a72df9f2a7537148ae14aaf02cfaf546bd9a5cb8b06d30667e5a0c7bbda627cb59a3d1999ade4ff5336615734971258340a1c3d95c2d9fc04e225c8697e6b8a41ec2351b4a35cf2248a450e31211ef816a6bd01f836338b78c79f046408116308da5b7f40882fbd1a871bef4edc8ec22ffb2ecfbec66cd31bde979bc2d122f734de1452c38cb7a2d46a199a9677e8d2314b4f3be3eeb3ed395))))))
(br 105
(br 115
(pk 8 24 0x6f83975a962ae3b05a6e6b4bcee186fceea7808a8287c5a77edc40b516bbf297594e53d3e948a828797b408194faf605fce8c10bc17a0491a04de0a316ea8c0dc4fa7412a83e1d2d0513c54766f38ea41dd3b8c74ef620f94c2781b3e172b4deeb54dec0f25e0c58b2c3c22a3f780ff790946519ef3ade9b90f072f8859f40a0b07440efe37207fbcaea79efbda05050653cb1e303cbaf7877a503d061773e374ed8502078befdda120d9fde0aeeef9a8b4c1c5c3087c117b46955c828afdf44218120e7cb7093d2883dac246ad023b04b3955ef53df82a6fdc782deb3)
(br 124
(pk 7 23 0xcbef166aede46ab7da7fd7ef4bd0a2b714181585072f4c4572cd170f7df0ef94dbdc4bf834fc9622d9cd96eb060a8381f3f259065a20ccbb746a9efc31330b42d419f52f2b53d3f258cd7e29e08f50e775994903812fcbf4116902be0a4bb25f9889f41cae3304deddb0197e834597a2d4fcde57b773e3be318bb5d5a2f0b4df29)
(br 106
(br 145
(pk 8 18 0x4bca89ed2a771bceccc3b0f3cc7d3f258171846fbd4bcad9a1e53a01cd5170372f9d076f469b16b02539d80c2e870caa453f652b3badda4d42861185027d76b91daad2f6978594d41564b462bdbb53f150c81b885ece80875bdd980c5f6a2bd2b7eb03b6f43bfe8397d9ad43e3a352a4b16f1111b57c82c6cd0e1f654fc3f37998e47acd0fc16591f4fc42871882d881562541e8148c5b9f)
(pk 9 25 0x6259097eed312fccca99a8295ef50a597191f96f083bf0f82cdea7056595edca7c8376719753f65842d2cc5d4bf1db7a330b96e3318f9833bd95041dec74145b7bdb2dc0ffccd69f92c543e799d2cef6ca234edf9176fc2597d7acd0f8cd52d74c69c5eef6c48d65ef87866419c779bb60a2d3086fd25efca9efd16d0706e798f36f16afc1ea9bd6590171c1454bf418b3ca588df6f16d07e277d7ba24040ccdde82e1077a3bed8cf9be2b999ad6e5e879581beaefc0e7d392e9790683bb31d8afd24b10676a9ef41cfbd897598adf4b46bdec568936567d2ef72cba34662a9f97c961d2101962d52f51c1c097e77da8ba3be15f2572f4cd7e3122f73f2ac9456ea748e0477d59957b7e2a919daa237c5babeb26c140b6fb117b6ab12cd4ebff3077a0e611e9bda82de14d9ac730235bf2cd0e439f))
(pk 9 37 0x7d0097cf72bd1995add0655a2877ca02b18103e9667a9d321f7d812537b2b81e32a96916dcddea5e16f7c2dcfb9758fa4b54bed2f19bff7e3eab17a94afe478303c2884de5bbd5aaa33bd3be51ab9ebd2b919bd2f6906ce042297958ccde32bd82bad96cf8aea6c867add46bd8651a111d96a5c20cfa20cb4222f7c99292e3d697abd9c168be35e15ec323b589247727867b56c55412e91afcea754df46844b57b1d89eef9df7d2abacc5da3b6b40f37b352f60d65520a4b8f4be122119b74ba3b906d46e8abb7de042667684bfeb75eaa5f69f83c74972935829f5d66f1f688182ed3afc83f31cbe57e694ec5c3feed952bd886460cb4e3b74c951753fcf257af6bf7ab89c03b8012c59e58d4b344b9b36ea7cc04fa51aa483a2125475b30e8ec5554062452edd5b9c765aa54f8d55494d1a35ba91b3a80a9716b75469dbf254fbd7ef3a72dc28d2ebf0f6ada9f45d528d815ed3a90683e94bd9656194f69b9161d9da9d4ac835f89e5a45df415df31ca29cae2154a5cf96a8d3bbccfaa245dad660eb2d143b8de6f9589969d1713c4bacdffd7))))
(br 182
(br 110
(br 63
(pk 8 29 0x1326ab6dc85b3a82c3bdefb2ba7e056f4dc43a28d1a8180da52de3a86ef8236e9a9e83787ec743a1bb36a6813969a5e8d4fc42d2cb7d9ade9ca526d4dda6de05b166a0452d107b3d71497a06057d41ca32441ecb46f574cd5ecbc7364119f8de42dd2ba9e5443539ef4b9f502f3dd407bf8317f6a60abd41da49e61c67935658ce3d46df8fb5851a838c59a5b98f7a21d88bd730243a5c72169b8ba396ba0a6d4dd2f31cb4ac69c09b5a454157c7bcb3bc2bd65b9438e87924a65e5cbedd4df5317c755cbd6a5eb4b53bf418419ef77cbe555394a99205f6858ba176fcd4e6ca95634a954e6d2a8ac6876cb92fc84de1065a390f10b8a56537116685f2d9480adeaeed)
(br 91
(pk 9 28 0x20dc828a9666f0ada5a5f65b3e120b2b8b36f097a31be05248ae6f5510ff9e69278835f9ea9f625fb3f3710c6db1a27148ac6881f7a8959062258afcbeff8ef46844ded48d2c4aa7df7bd9d4eed38de8df0456566b0502d4c9905b93537690c6f67c645459891596659e3455353e968df2908d6f0a9bbd17add7bd02e57b419ef203f3ca3814d5a99b4b323e9166d3573531d409bc1e94af96d9674f1670567da9a048e6a72221d34ca5f6a7a5e56a945b6ea1ba8a7e80e20c2815bc7a211b5a80a99111bd660516e7c40b920c2159b4df8155f8a5fca220e8d4e5536728ddabf2c8b57e59def77c6753cd9dc603a5d50e51d88467d8861e418addae239a20070466d0ea6459cdd77a8c8e1d1077ebe5b6fbbd2f40d3f01eac84876a369a4fad29b57a13e8376954d54e5a3f97d5c4bc295d0920d3f1095c8d579f0242d7682b92b88a9ff6814e424992a4df7a035920b51be7e07adbd3049d3ce9c6ba98ae046b2925ed741ea27bd59095d4fcd)
(br 77
(pk 7 23 0x1ef110e7b6b791c6259c2acb63a05a987bdda22423688559440c38ede337fd0ed4da8153db3f1b4fe745a07ede87b5a77a469a6de3b6459da431bd0919afb897a5eb7808dbcfe30ca57ad4c662e85594fc4236b52ef5ea5e9b4fdc5ba6a873b5ded4f698e80e1fac968de6a2d11a30d5bc146281096a6079990c745abd59824bcc9d61d6641af441891d21ca17f2d2182c5dbf)
(pk 9 26 0xa577e02efce97a5d208fe56575e9d05469c72d12ed7108c51a1138ebd529f52f0b1a772813ea8d7b066ef5cf28e6833ef3de220c52e75da3359f3930eba7f1eaf4ae9f44b9d2a03105da3b5b54659848bf71d0d73ca254e2f7aa57e76a9d96bda537ade2fee7d3c58acdef19e4da0353c83451a11518cfe6c8bed2457b5b6de0b41c8e81168cb63a8c627aded02056d392895b6fb7239055e8ba6d1c891eadb7d82dc75353c16fbd58cb6eaa4dacdf79c42cbdab7d9d07b5728c14ccbd3bf460acd2cee2578728c768a967d4cae6f41189b57cf32ce2d167ef8a95d33c9ea7b3fbc66dd54879bf0aefab14136b9e5ba86f8920a2d058ba670b3a8b5e05e6bf65aa50635060b44b852b955f8b4c59767c8a4c2f7829675131d4f17ca9bd0c2cc54b4ac7a150a5225fdcf14f292ff532bb4aed1da119457f1a151d0c76f69a06f7342a3a337da2d3b4442abf16cfc36b781bcd540cd5d13ed31de1b3ff0e16e59296d17d7aae5e9ea9e16ab10659df8cbb919af54f4a4859e67cc7592b085b54e94a8de13257fdbc838882db5))))
(br 145
(pk 8 39 0x20cdb3c4dfbdbdaebb483d68d51b5cf7a07cc92822f3cba0e2b47669ef2dce87de6bea9105cbe8e485372096740b58de1bbd00bc16f2ff10a8e60b1c698b5db4f29c72dac947d551f6b67bcfa2d56eb40fe3e6b13cf567b790dd6a9668c57b056e7d32556caaad0a2b45432e7530f31f6fd21ef7d6f5ea0b355c37fbc6f83640b9f042f55182fbccc199081a7e02e37f138999c57abdbfb2e8d66899b7409df53e991af7b92f8f7884d6de5f6d0175baf656495ff6f06c7c667281018b7486663041fad0ba27a1c8b3252fd4813e3507bbd0ec889f1eab8674f29caeeea308b5)
(br 120
(pk 8 23 0xbdd390b6bd5e69be639f4efd0a8da4248619edaa92fe9cfa1243f78c729cc4aecd3de8351b5ef44153e4376e7c6786ad8fbd9a8d05d7e430cb4bb7530ad9e82128d21af41be2a96b98e7bfce8843e10be58b96d5e8dba9b34ae63b4c38cfaf7647242638e3e7ef3ce1cf3a2116a6dd51905dda97a6f1bd52da4367c63df8c4d50ed751ad874f78854256dd46aa5b544c7799ab2518e03ad)
(br 190
(pk 5 14 0xad3de3ef6399a41ace218b69e51811aab32cf1a56cc427c0cae2aa736aa40387)
(br 158
(pk 5 14 0xa21e16c9ad02a2f7b4db4fa83b7480fa98da62414f2bd)
(br 160
(pk 8 27 0xcb72615fbb4b35082d95d1ada05be253d68db9f694a74329d676b9f46dd4d7a3b56e40bed129d457e76b3cf796687153946b1c6940b69896e2de6cbed22196ba97878e6db67d3f3565c13d23721d1f67db41d1eca95cb9e91a5fba8b10b852988fa5e6af7b3cff97d7f1a391da67dfb2ecf966353f3580e03c3d9026d1fbbce5aef7b3e8d6ea6ab7322ae8300f79f315965d1a56d37e5b9fd5c6acb72246ad02da3954cbd5f59c129c51c8ccf58a344f21b8a8a06dda9b5c477d2b94f9f568fac7dd1ac6d873e8233b9671555)
(pk 8 26 0xde7d1ac3a3683acc4fa7e0b6216e9a8755c0f33167a94397e831a95e04d35f0cd1c215907afc879f237533b85bbb596fb559dd62d2e257439a8928d548debf20c125fcf79fc839189e9f8256f65b5da441c09dd5c12ce0515367a728904b37bc221e08a640f1f1efbf83aa416da9a1cb3a9ce84084a7db4f9ad5bdeb182d753d2325d5b08a8c6b43accd9d4e2a77212462b633dbc225767dda21715ffbd5210c696ed6872ce32e833914a816119e1fb1468edcf9f6acc6f54cbf310ea381ebe575953e0b0435acda9aa57e41eb883770b349068395cc955253b3fcdb405da00a85dadd2ba8c57a552d72ce9fb8a1db5026af33de867d1daee4ba951f4923b4c51abd55)))))))
(br 196
(br 190
(pk 7 29 0x53a8f997f06fb69658c55294a75369dc549626c67a2d75611258b31f166bf5f6d33c620fabbcc8615fd95d918119af59f0eca4ee379f6532a0fd397eb3feadc32259939e8154bde36c55b4c74a467799f3df28d3beab06d45a6a65d05707ae3b2db5e6a7c8b530892c671b6fb2cffa7bedc6f1d0300ca835b159b4c1627cae84496f35380c5552a53ce359a31cba739523)
(br 77
(br 134
(pk 7 33 0x21d447a9781bb293c8ceef9676d0bc9bfb35947535bab238cccb7a2b4353dfa349767c221bce8597a331d030f83563c1388ed118fae1176d07439674091da990482adb46b1a19d3becd65fc1856edacb79c6f4beae0aaaefd9f088287cf7de9a9acb43377)
(pk 9 30 0x6dabb294adc1e1f60d7b79af4977c98ede0fa58565e02e1f35c2d9953153bbcadc5910cff2de379997d7ad49704fde348c411b4dffad44fa5ea348ea40ad3fb14ede86570d6d5eceb2575e9fbc691c382c0fa58ae058fbb60f157c8f5f611595183e6ac76ba9d45bc4d8f82d647afb1891efcf786791badf6a29be17a8c86949ad597eb2be3683c678fa046fb20170f6dbf2cffa05c6fca1f32dfdb8ad7fa99d054d62ebd9dc61795486a72b82dbc971a21d5d48b5153a0ea935c15f844056a94b8bd9dc7fa4a6b65deac1f8d48ca96597bec1e430595f3e5f94ebebd2d15c55dc5244a591f795016da97be51a9baef1f6f18a04a35f0c275ac7bdb5f6812f87d5d072383e6151b74626bb27734f530552cccc1a9c670e6995a6e3d2b844151a1f4396929bd67dda5e97ae296baa7add3707844a9b4ae19c8d355135a08532b2ada7bcd58ede0cda84652198da59d369bab3ba52eb5395c6f0ab2314b03))
(br 120
(pk 0 0 0x0)
(br 160
(pk 7 29 0x1472921b959b70f966658774017f3c6d36c37d4e8234bb54e5995ec674ca36111a76f2f295e10529cf45f3b5ac2aacc7ae33b41db7f7ab0a60c5660b5def1ff4a6798ea2446dd353563e60a9d0dc929a30d8447b2305551697bdba5664ae54f713a53d6c35d82a79d4b8e7532467794a1b60c152f7710eb31555de9294b20b5)
(br 84
(pk 9 29 0x2bdac3e2a4b0535799dc148febed47b4bf6b2ce2aacfd0305b6d5ece3ae7edeadc6dd4df263ab5836903c59b7afd7ac19fb024b4bc9d4e9fa064bb5d7b5b98e91be7de2b87558287c06ad3b92da9b4b2d9f5b8aa5e59d0cfd3594a7748c862a3a9780df2d280bbe4b31096cf1b40e9c29e569e347182efd519c719c148b057de6a6754f2bccb9d6dcfe52a1d52bf3dfa562179ddb57b218c5ea5fd3a35da03308e044faf43ee2e356fe82de60f9e902ee4098a1d7b6b962867e81a5e1db72ce63b4a3652589c753937c16cdda6719e4a77cf26f888a2559a11fb0dbfaa719e52ea27c671e9d3de974687775006750259d4e71e5e6a659fe42aa20a31dbc063de757c5fcd188558d4f43234611166cdc2a0a31dbdba95d9f5753b4177a0f4be3105b05437dbf56660c6db50aea1224f2d4d9f659b5520b67276ab059a92efc56031d5fc3e5)
(pk 8 29 0x2097b67bacc758a9e178f7a09eff3589d01b68dad2d5ae59cf7e50edf7ee8d29d65353b7e47704653cf22fb29db1a48c757e59d94d4c4768ea18eda91b491c1a709f1b5da3d2ba875eb4cdebf0b1233aa72b3508a8d94868de21d32ab21acc25ea49d72e348d46a931af53767d651a0326cde378883d3b623b57d9f0198c62e29ba355df67bc71495030a7db58ed1f0de74bebd53858da03eb07e1ccab318ce5dc0a9bc2264a1f05c2f7be528775e44ee6b6ba35c6a932d3966d45f1dbf4b8a9abcc676ea3aaea36d3a93cb5d2bb94cb0e1f7bcd6e31a81487c06678d36be6871571c13b86b054f1a3937b3edd31a6e3146bad7a77439ac3e867bea43a9485a89969e35bf329aab3dea72f55afd5211918df))))))
(br 203
(br 120
(pk 0 0 0x0)
(br 84
(br 134
(pk 6 24 0xd64badb6b844cf6d60d5c6172335eb3e5f1b6fc96d737864860bfa312fc634e2bd221a9cb463be9fbf236ace7bd45bbe6514dd9f0537a5e4b5f8b5f24b9f4d729f2778d)
(pk 9 33 0x27c67329696732c0bde673685e064cffa1d31ab02d113af095b67905a67dd5c665af952bc72161d659b5ac3fa1863fa7e8be6d258c4e9a9b29b462226ea862d2b46150a7dad592dd6b10d94633fb5219f3e5ebde0b19b4c14da02b6fe95dbc2afd0589ef31b6e3549f5a52b2ce1dd4c97b69faaf3599e45ea4674d67ea6e96e367c5a7a7583bfa0b08d1fb05b941695a20b0e1521bedbaa27d0510fde27b8c11516ebfa3ebec2272310519b3fa9875bc43da671d6938e91b8db7d9c15bd5482a46e37dbacfb4e168442dc19b5dcfdbf074adc943608d4f7c95df4c1c0945b414f7db8315bbde74cf25c14866de3692069c819488073ef98de4b7984416e5e3d438f833b5b3e2ad75e9b392ef931c16d0e3d0c77dca60f533b8ca559f2b8f50e19189b4ee5a650a0fa225f0cab54f43bc21f2a3d3b9acdb6e19f95629d5babe4ee2df7b49a9f98fb4e6a66f5eb3e635ed9ab75199e774098e2de36a3097ac6f32b8c56e75ace1db233053536acb2052c0ada3dffab76f0db45656ed4cd5ef1132a9f4e067cbcc7afb75afd3aa46e335a8a9e3415f5b32f750db4c2f54b535ec037f353a353b6a34196a729045f5f27eb298b48db7eed))
(br 145
(pk 7 25 0xca75c89e7d02d7d4f0eab7842a76b5d65d010472f1e85b0e9b9aca7631f6cbc16278f5e177d012b46b350e6b82fb1c8967c39b1695bc2ba7442ee5ecbed231798f8edb228f4c0dd66985)
(br 160
(pk 8 27 0x43953b43e1107b4a6d6e8155c36e995fed6bacb8af0fc0b75ef56b2b2cdaa7b20f588ef518f4833f82c4fa89dcdd409b47d571e8d63481a732ace2b8630304ca4fe9af83e3a58d9599673e3be27b57c98c3259cc713edd5c6919dd5a5986acbb8dfc0a33042f0fe53a70972fab995c6f793e5663a2e17c09022bd5dae279066b906e30532551b55885e12116a6ad249a5189667753af6a30bc31639a5efae7badbabe901051f6e7ee874245f572b0bcb30f234f7b6d1721d15eea354e0f238f40f5f1061407abd303e5e413ef250967cddb21062fbdbf)
(pk 9 27 0x5f9aa089e6f00c34bf9533f048e837d9a6de23df99f630a20bfb2ebf07845f676b3ecb809a9afd4f0c8ea1c42bd9c9ab3fba3ea083cdf44cf99f83e67bec40aa23a86e0f23bed644f0ca02d7462cb79a1d4f6eb1c0a7d5f92eb120a0c2cbf323069c5f92545bb0225c99165c8339f23b52ce036998cde3de74af05958ab359cf3788e535943767c8d80af77a18a02b2d31e419f82fe67093021274af353c5ccf98d7bdf043aea9e66af878d66e22fa6ad97c8e6314ce42ab9944f438f4748e5f76c1d6fbd84fcf98cd3b23f87bac1f29fa7f68bfa98d3cb7e6948c0b955e11cc3960ab66b43b548dc6b2a3095bacb53c2f0f9677592487a2264d60a1f1ef724cac9bc6254ce9ef0fa8e8905646987cb7e16438d60f98b3a46f78b39af9aa43fb5278824979a8c2f2ce6b57a6ee30de7422ca3bd1aa901bb4d343bec3e5703da0ab2634baacd5b68a2f7a8c4f1d6eab1469b437c7a871066a56b107845ef1d4ea728d1b68f2d4f0c8bdc3f9886b31673967c4f1e83df61deb37e4343fc8dabdd2152c50643405ae83d45ef81ca1b5bdc69bac95c0c2b4e24724759350577)))))
(pk 9 35 0x6f0c4ae6176d02a75e83d9f37a0382cce13e2e1bcebde0b75a045b291aafc846d9f92987252579187464f34a47c3be176bc43a94a8939e338c4fe0f0543a9f3417fe4c486a74bd9f6687cae6f0548cd307c6fe36b29712a2b6ba1f5ebb8be2d518d1bdda13f74f37bcad7ae28131d440c6f1238de83ddf954def32bbdea720a46415767db42b823bba8dbba7759882be352d2b8d5bc14b398ecfb532184a0c6a412f59bc46a2b291da616d3eec97a1edef94d82845f60b7850eb12a966126f7f2f4c25784ca5db2f529474fc1e3bc6b64e3371b40ca72b82b8acfa602b3443e2fb6f0797a16873ee7e6681b5d238cdbd5f808f0de9e6ae3bd0e53afb4908cd25222fe151fd06f088308b5596ea0b4fcaf4c19e269a30910619e0f987567ef012533def3638836d3895e8d77c55374fc674c9fc2b94e523b4cdb3a671fb6f2384bfbcaed30fbd8420cff687900383d377a1276907022fa08c76a81106e38df7a473b68882de0b2be7c6a0c55de8d56d83d977d8567c3b290882d3f21c87530d34185059f674ad2f10a9e5777f7419c25a97d7a53cfd3a8e954ac422ce1c27d0c6ddd08ed52e45c250602b53bc3a1676dfe5)))))))
(br 134
(br 127
(br 115
(pk 9 32 0x3b3a96df64b2fb5dd6975f95a46210fb2ceeb7512ce25cb23ff783f1783fe4a1d82848cec1a9297959c710b510e25cb424b3bd44276bbdba8ce7d9ea464f8f7d6d49a5073533d1aa96bbde0a0bff81dcebefe316425c6dd109b3897a7cdce63cf7a3c676b87c145a215f9a8f5ff6b12ea3172fcbfb767da64b11552ae3c8f9f8ad92965149e4567df6cabe3fe5f8fd729ecf1c74f553fe367bcbe8ab760c16b6456ad115b90a9b753fa4c4cbc4e3f5fd34d076aab6317850dc36eda1c1e2b65c76d77befc161f3b94fb25fd68b4d50a29e420ab7472fd4f56b560d9f1655a1d2f7d87cee3b75a34cf07a891d5acb53cb620e42870f8c41e12c182d1876a79f8a7bf59c8f518bde41c9df797c9192ff7d395b1e1d8492fbd51a3b4fcab96b3964143e8382e8cf7bac76216ea27afc379421528bebf02e974f4d)
(br 155
(pk 5 19 0x53d950d443ede4bf5e69d54a71f3677ca757e92e773f80c223fb903cb4962135)
(br 160
(pk 7 20 0xe365c55131d0a5c55a0b6b75b67659d177bc1dfd4b6335ea5ebf469a61f2862cb3f04fb91132da92c655b87b8d170ce7e3af7bf4966bba1992d7e27dfacb1e5fb2ab471bf197e8c95aa929197f4f0d97efd0009adc621fbc3ecbff9fa8b9e819fd53d7c54d7eca839cc784bef31e550fd5a0a3d7fcb3add0ecb1b9f)
(pk 9 31 0x334ad3b018f5374fd4f2f9fb7e6abf1da75218cd6e33bbecbac42f9ebfe974fd2f4787b7b4e27d965392e5ff78bd3b4487093e996865756db4a9ef902fd8cd3f41d2f7f06c4527af927905b2ba27d375165a9e97934669f8581fc2a646da927d295e141d2f50bed96e4663d114b62f53fcb7175a9f155fc11a920a19efd42529f44ff2fdef3562fd7ce52da3c6777d628382c22870ed10525c66bd4fff4d4568721ca34b5d65d621b4d3670592ea2e321af2cb4b60f44c79f4d611019de340a2368b8cfa4ba84fea7657bd7cca05fbcfae3766a125c0749108bf7e45c7c10e9e2134491c1565ef655de616e8f65e0f91ebebf0f2213317c1e7d9089f7e9dcc34f0669a437eb88ea920a553087c7baa7ecfc9bafd5a587edf8cc1ecb9c87b3f12d74faf797c36219c83c4f0d97c975753ea7e8f552fd6297bde9f9a9d9fa422383e9e14ef37cdfa6e64a291197f3c7a9f89e5f0dbde9a0b4b79f))))
(br 117
(br 121
(pk 8 23 0x4bf312fde3b19a7e63594ea1795df8de4bfbc33fdeae71f7cf38d2665a8c753f75b3efb5b9fd62f946ee81e9df8c998c429fb2c8625a6c5c2171a2e43d70eb6f15d0fcc19f7e2e31fbc43833debc9353f1dbacfeb745d96d2673de21359350e8d5fb6880f991d65d671897158827fe338853a8ecac33ebbde60cab79369ada9c6f796842d76951b2d6e96d3f1d9851e63238ef64672f2554b2f25a4fcbc96a757d87e2131bcdae27c273e6f3068604a77c5f46f1e6769fa69c77d9baa5b066d6b8dd7cc76556aef90c35872a9c719c1e6f7d90c96334b867f7a8c10b526e5867a49ef7d16e5)
(br 124
(pk 8 27 0xffab4d58145b3b95c3d3726409690317204ceef923b132d0dae7d7598c31f5b59022df780b8b58c13027f6120437afdfff31d26a469bb5cfa7775acbde6b169329cee0e2f24d627f1dd2f141fa2e5e4ae5f2fe2f984df5ef2fcee0c65f14714e3df7e472b8f466554fc22768730a2e7d2d7dbe43f26bfe6fcf8d73cef2cb5933c9a9dc48eb12a8b51e962de9c33dbd7eff9dc273fbca29ac9ad71251a556d)
(br 115
(pk 9 29 0xa31dd2de589b06bf378efa5bade45f4d4df2ddef36665cbab4a53d8962a545029919b3817bdecf13f2476f4e5a1b3cb3bb4fde87691295235eda52bd42f54523dfc3bb7136ce47a46453b38ed257a84a76785b6e5e5ef21b1247f602c85831d0f8f4d4be635f9bce39df8c610529715bbc9a89f3deee291759c73389f8ee1cac2d4f6bde67b066f6ce7bcde9a6abf5512410bbc68ee25d629be64ab6c4f8b7dfae0ecb12d4b86fa9c495f8cefb38e1daddeef7e5016cf318671f352f91ceed30a46466bbdd3a95312e0e2d092b08706bf0b855cb1b60bb5cd5f6b59a465adffe2fa5bd224b778c2264a6781f4f9efeb0de08fbf555b60d9f25a7e67bf82bcb6125a7e45205e0fcb0cf6e97512f63658315e65bba6fac74c56f2d3f4df60c1738f73c71c3fa31c7110dbca2bf3e19dfc67fdaa99423ea5b85e9f99eeb3197deb7e19e15d56dcc796a7cfea3697bf88ff9ff6b508e3a5d37d54339aa7f5d5917dafd4f8befed2e2d2c0837ffd84d6fb7ab2b8adda75c2878f55a51254fb3e4b2ba7b42264ad331ab6dd60d46f58a2128c4233815bfb0c54f62bb9e24916b7c6325d269b4db821d3dd2e7fa96f2d99e6b98604d375e5b282dcb0bfef814b6aa59bf8ffd)
(br 154
(pk 5 17 0x3f148b7977dd6b15bac90cfecb23b3e0c83b7edf94d67ba2e63)
(br 109
(pk 7 21 0x7e9fffdbff310a46e3539f49721886267632898f3e47cee23fe5acca1658fbc811c77dbc8cabf05da514cc263ad97f6e69c79fa666aafee784b9f6fc9844b4ca8d539847add58ab67f1684c5b7ed34b1ef261379df8b595010da0e7f21ccda783)
(pk 9 29 0x7adc7b3f479ac74c6b2ef9379885a66f19df200fcda8ff7e31bb82e0b5f4323d35388986fd93e48b66a4d37fccf327cf38777c670b50cef9242d633b9fd5ac4bc86ccb72c2dd70972d10844de610fd96d29be0b0cbd4fe16eb94af319d4eb721c5ca70ad7d0fde5e44fd64a73bbf41c22572fce84d8cd4f7999acb48f219dcc633ab124265e6e7a0e11109a876ae6313e770fc677d23cafe4c3ba1ffdd2b96a3df6839fccfdf9bd4214a5a8f63109843ffd13213bf2fc3787afffca73b3e83b2f969bd0c3357064afa607779f3295ae21359f6341efc9acfaffb5c7e131eb4c33109bc3fb60eefe3c32f754ebcb8b4a3b132d3eae784fe54220e4efc7d6e89cda1c3fb23e5bd4ed7439f58426ee24838c60f2fe3467b53ffba5ff15506f85b7977c981effafccc6f5f1dc87061afc9e7ef6919a1dc5792f31aedadcee8f11a874ffcd8c799e9a5873f9ac637703f557933e9e5a78c43d7092678997dc677469076a43b195b2d6b85eb74788458a18f42d2ef7))))))
(br 157
(br 125
(pk 9 33 0x8a32efbded79928297cc6412945ef5e6ab9e728d1fc7f438a324bca5ad2094c834977df2eb1886f289a4f2a51a1fa3cfef991954824c6a2468a1b45b1b683becf48afbcb7e455f1ab93f8e6b452890cef263f33ffc42d3185ae33b2c4f59cf73c87b3582446a913efcbf352f98ccc1967833f358f135eca8b08219b73b24a1f19a7ea90c7889e23f997cc6865eccd9751097d623f0a9c171ffc35f352882769f884be9a1150efc4263352fd6827ba3d4fcbe6a111893552fb5689e52b8d24ca4d1b2a9e6ff0e799af3d26abc12478211987d7b3612f9bf375726a579798d492fd34cf0cd7dff34b6e55138107ffccf33b479350c4d2789a6b43ebbac87e35e53a87bf2a4c5ad8191a8d997fc6d2952424cd2b3df69ab624329426bf81204c6088183ef0dab4ab2d9e6452dc576fffe32095296f5ae223c6cf5af524b71f8d7ef0672a5b2afe9ef25e4d33c1ec3c8e0bf55b6d)
(br 160
(pk 9 29 0xffa3c3b6a8aad2097c16572ce11094fd7b04675e47a1f8490cda27a35c72f45325568863583ef09f17f04ed495e4226d8f45d4a6eafc4fb715e71c7cc1e32627f2d84a436bc15ba36caf47afcb3b5857450523a3424d61b5b8a58f5956b289a2d904a56b2f7d21dc88a250ffa132197d3f47984cf2a89f397eb18876a4b612a07f4fdb707e9c8ac671df8c72f185fafa3ecfc6b1f481fd120b1e7e902c7457f21d672f2764fc8f1b404495bbf5c667a35c4318145d0eb62fcecd557319ba1f95de16107f4920de8152db95907e4d9dace2bc793696cc2f0e3da1da7eb27a418b62ce6aa5b35b1ed784160ef5d875257b051ecb092b93e2f60a926d450faf88a59e3c6e460b6612c1715891d7a48c992fad31c5f8a40bf9c725bad9c9d84c7ef97e84c761f83ce56e63a5e3e0ccecd71e0a11328aae5360a1debd6e9787e638f54e91894392d95e8baf4248e9b6515fe50e1118829cb512db55b9fd1fc61990d8c07b5f05011dea120b591c2f15d4dc50ec7d6231066e2d8161b936477c95396c7297b1c8112579fff08243e0a66408e61e9219b180f1dcd9c91e7e0c65ea4a3c3f2bcc71320cb64dc08cef439431cc39ac661f1bbf19)
(br 115
(pk 7 19 0x414c97c366afd15e0d91095e398a56b79642cb22565b89ef1bef2396abf2f224492fd1e21fd8102826fdefd782fd022416def7a68872dda8582659afe8248497abe50769ab383b57354112ebe725291dff2cb78d642fd5f86e5b)
(pk 9 33 0x6fa96eaf798e212233eeaa1d3a99e19ee8de63aa61e7fd1c6fbd478ef591bd7c87a72bd5d4bdfb00098df2fd0de680239816bc6fb208cbf3303f2ef78b7bffd10ef4bd9b819dd9f9fad45761c6ad7af890b3ba89015bffe9fa9c594bcd44b5d4fc8e5f3d43b74a61d987af4d5363bc8e3317e3d37d64ed0e4bcc77113bf00098c5382015352f1eb78590e812117e4950e9ba5e458c7bd1eac81e3d9f902be7eb51569c4885046c553f5bc677dca7c9f4495499f5b29d64b32fe30ec1e474798caf7bcfab21b26c7c9f7e6e37e6ac74ddae26e35e4d6a909be8c7f7bf4480af79a9f58f5a0f85b2d4f071c6d46509c5121e5ae8246efc6abeb20b714b66356cc42ddaea75887ee46046d82bfa2a5f94fa40989fad579438fad6255b3751f71a5b41a49aeb3230984c6565072bc22fd19af231c86e32f7b28768e9b07efe0a23d93e8c7adb507f8276a513f195f09c509fd92f72ff9963c7f2cb512023396a3e1acefc13953a2f3f090faca2c8c129f8d83e6b630ed1ebc9ad23215717a32053783d57bd25df24f227caea927dcaada1cc61b48d67))))
(br 102
(br 161
(pk 6 18 0x839bddb20e4d2d9c8acef02b709212ce3de4ec86bbf6322a3af4572598d15facbb2cb45716837648a257afb239d8c75e8ef2ce6319c5af97bd6456a19fd16ff29795e9db8a4b5f)
(pk 9 35 0xb48b9766af4fe159bb369fbde59d96f57151375fd64b48ea32b72d954c70f3b89f3b0eda80c6b63289083b725352d5fb3442d36e511698c445bd940b783b2faf4e4b53a9a8854ef90ed8e24a3f635f05c6555946a5b5ebed2197cec22f7ab61f097cb8969ca2e03669bc4f9ddfa637d8855d831d6eea2c18390f8d5eddf0868463eb4fc56bf6a75bb902dd5089f5b87ceeef9a9d97e9705fa2bd560b73d64312d16716e585a5f393b80cc66a6f1590ab8ee5cf3b2fd3c1091b67774eaa7f784b6c710bbb068145ad8bd53b545a83bcc14497586ccc5bae798237c5d5a17f7781ed607af885f6ac61578a3bc3bbd9157f5b0ae97b08ae77ae37829ab90f6c2107afc971ae0dba0a2d638c716d243665ed7e1fb1e47791844856632ce17ac8df06fc97539792d2b914b0037918a46bed29df27cee55f9261307c4277612b845db51a9d7784a2d15afaf6d791c97b18ef642606123bacee259437ea583b29fa22aa296eb3b4fbc4ba89ffadfa2d43354689ace5))
(br 167
(br 82
(pk 9 33 0x114b449695faa2ad1d9628aa2c189ed77fca73d063f612d289302d227dfb94c1b1c8115b1f88d7a0e8150c57b8ffa9fed52e36910a8b5d65c4c66787e5131c098ebc9ac5a8bb071a31d2c53e55131dc497295234bcb394e968bbde9a825b9943d6ba0e2d8d0c81beae9cd7adde60cbdc8ed2fbcc7143f7ea2e4698e887acf0af2ace31f10327bdb94ad531c132a05e6f7bf554ca25dfd8e2ae0c9620b2bfa35343dcddd529f2c57ab8bf51751410771acf238f70662bf9f6aa63064f74d329fd8e1ee0c6c31e8934f5ca1f98c4f25c328b955faf7eba1e06503948b7a612656483a59673198e2d418ff7a3caaad397daa54ee345de6fd02c1784b3aca35c466bd40b03af26b4bd3f1087c65ffa2ead0fce39958e8d09276b753967120ef5efd79a854e554098e7e9555af52de294a91b5d1754bdef35396712e2bc9adfc31c3227aca7f947fc0ea971bcd7935b4a354ead30704b38ffb1d977bd025f7aa854e59c1789026387b46bccec8382af26b54b4af571bcdfab78aacbc9a58e9618e763d4fd2f3588542f3409020af9295e6d33589594d6f)
(br 87
(br 115
(pk 8 26 0x125235bbbe0790a021fc12df485ea92ce8ba9ccac94caaaf78977b8de54e9fd6bf551705dc467fdbcf9e86ea7354766f4b9b3b890eaf20ceaa2f7b4952e353bde0bb48ec4857faf70c47ebe23904ed4e4b209bd4feb79208ad9488cc95232a9d96745c811fb4add8e2fa84f9e216ea6b32536716f3dfea4614a47826aa5ced792cf1435e1f91e47043dbfe5290e829765ad18e3ff04aaa205ffa45bcfbcf5b263ab3d476a769ca13effaa424f9ed2179544f45d4e6cf2f14f15453a95e8b8ae0f190497e54b821f550a0ed263c09026b5e5538f2464b1ea355a8385ea7dc4b3905962e6389eb72a9bb4e811c50395236b8a9d3890762fbccaf74d)
(pk 8 25 0xac8f029baa5a6a1be5188eab6b78a2face6937d90e39bc7629844955a1ba1cb3acc05a52cb3ccbba2b3b095e4d6fd45ccf69545c6f5d52dec96eb387e5526878ff90dc4a1d2446ffb2ba97a461f4fc67ab35f37196738f5da58e0b7f382dd5389e37a5df24bcaff84955fafb35ebcca2362a85a54fcc94e56419b70f29eb603fd5670fcaaad47b498e5a29bec662442b6c766b43b2e6556bca087b718330dcbea96e92e0b54a11b94c5014514cdebe09638626f86e31e0e7fdaace7a2ef7aa5e6320c8f61e65a7811afe617daf9b47b8df30256a935a88ff87b5ecb8b4426a3addfd0bd3abdef70ac9d7ec00ed2e3510ac643c67a5b5cd5170bd8ea7169eecb97f88be61607652055507199a91c4383))
(pk 9 31 0x4b62d48c6f18f837fc363b2a94b025e43afb878a27c8aac2696459d446865f24fbfe2143849979aab2b710b518d672e767d6697be75abd58329754936e84c6ac0b7adc62211df10f36f27232474e48cffc691a4cb4218f11f2f43a59c54b044b1c74393d20c71094a195e4d4760ade5ee0c8e636bdeadd18a2c12a89e8b8b6892fffa2d9cb92ab63389e3d6d982d8b496557d99ed70bca51084923dd5169354eb1af715b811ba4c125468292498c7d2ac507596bdbc0f3b7fd1f044f691be2becaad64153b06dd45f79f7fa084af23d5a3542478ac77ab231886f89208c0975f3798e3647d547a87ff044f3d62ed2a73d45773c06fa5c43f6bc63fa4111e27d3ea958a9c3b91eabd49746c516342a7318473b15fa4b7a51e5e58e6fb729d540ac764f8123233782939e71d1a4bacbfe02e9496b23bdd825513c0a2489e6a3b457fdf6137930062e3ded688cbca28f748af810ed3936d)))
(br 84
(pk 5 27 0x1abde1f829ee7f53e9bffaeb7aa8b8997ba52a04626790cd5f348c32d2268d53af2f9)
(br 172
(pk 9 32 0x322f220de58516c97b5b79a9db7456b6b90ca0bf7b49dbdc6d470e3c12981fb6891bcd70720b2b3ca73f729acf731329a9ee3de1cee6b5e544a7a3810eccc6fe2415e5176397c9636825b4763bd17367695ae2499ec2dd45b23864377905b15b2dba4fa0e6be51ee3ddc743468addc436ea059608ee565e6ca754686cf708c7b90d96b61b6f2c71027bd5b6b5c78f71cd1046cd5932fbd6e4731c62e27720a59acbe334d60c25fde0c5bab2a325aef6d40de4492f2a531c1b5865b14895c328d0a2c24cd46d57223dd158da6eebc679700208c6d1fc8ce3b39e193b386fbdc1be48c92626ef1144cf2bb0e0c59264bb743f354643b7f092dd451bf7788a422326ef9bc279acb249fdba04d11924be7bab8f765a9c56af6e33c6e0425e764933dc4f70fce3b4e9f0e5b4c70ca8b8af2bd5292f4b823dc3f5143183206f233261bd2f26d40a5c4964309512962e34d2f6d5e53627a8cbecd5953b2c82ae037d92f4b1055bb8cf12bd158d56d96d46d65e46d8151d6d3a90296c45297263dd0e3c332b650ab697f3c2f05e2784f513dc1484a2db91e490578fdd7548f2915de1b6d32c33af32cc58371fde3)
(pk 8 33 0x11a751243acf40bf4a1872bcf76d0ecde24fdb2418d5e8d6184d7ff19be486a745d7a3110e0a468a3590df2615275faa40b2d4eada6e6a98b5d9e6aac8fda44d5192d1ff2bb4ce54ed21fa8d6424359d9c829d0fa1db5795e99736af5f20f7e96886f7560943a0e0c061ee13aa5732e5ad4c64b0b5446ff905b231e82c3c743ea1457fdb46d44607850c9c715f9be40f25b6f8d1b72c8b4e0fa5c2db237a881bde95dc463331bc5abcc09ac109e6b14882bcc7abcfbc3379e928af283172620c50dd567fe0bb6c272b296d025792e510935bbb682498f7bd8f))))))))
(br 122
(br 160
(br 166
(pk 8 28 0x65f4cf7e9afaecee80e573f9aeb4cec3b5768d4f15d244d36b7c5746cbb0fca669c385fd34d8eca880f462b3574c8e4b8a61725bcaff86c3cadf0f0bfa60b653bbffa99ff2f74c280f5f6326c9b3582f4c6232791acaa1d95ff135db530511044aebd1514f065e9592da395c4cc20a631f1ff5dafa59ea5d977048a1fe0ddbde679dc791b56a8c18b3d5b190790cdb8adc056ef97eab4af567d03662ad2b1f81717cac2f7e8be336e1bb6cbb36ab44bfbf530f7a5d6e32a730bf72904bf4906cc683ac454af76d7a0b2f91cee7d17c7e9e40ca7b15c0db605ca1e57b262ef05afa5b9)
(pk 8 29 0x771df4c3e27c15db23b28cc7782c26d6c8b5d53c320017f3db6636cc277784e43e3b8896f95a83a66d14c4c6765a9967284de6d672282575de72cab6cee3c620a55761b7fc35d0b772db0643c9282c1b388dbb4e265749113e38e4330a7b55d56c777251a5fb63b9aba6ac8d9b064adacec0b3ea7906408d5b22f7aef0eeadee9dbc27e9de3b8f66008bc7d1d82ed61de4fdb872611cdd865054a0afe79dc5db6dc6d53574c2eea6764b7e8ceb24f3ff0651a2e877a5c4c1b27897b73ee552456d4e76773cec9e594e38f467a7857931dbf5ef5dac95cd63e07ead4f132ef3b652a0fd76535f01f5fd75ff06c0cd1aa69ba6d64ee1f3b17df42aad4939bd1663d6fac5ff0c89e698cde139597ea09b5ff1b1f57d8c597708bf5aa7f655e57ab71587))
(br 104
(br 74
(pk 7 20 0xa7f122ace4163c2515b79c6cf3291f9f821b32d96a671dd81758b28fa530ba67b22aea97b288d388f9780caa9195de9946b56a7630a6be37bfe162aa6816a71f098974bda55eedcb6e6f814baccf7a9c6a5204ce2ae50d9bd7f4e3bb134bec1905bd7afd2a8aadf7f2f6fa6aea63e9fd62ca64a1bebb26d39d)
(br 41
(br 228
(pk 7 28 0x2f4bda8cecae86e27b0672d315e3dae823b10ba2f02efaeb2104f2148ce42fa7017398b61e1da86c8b1210cb25084216dbb0ec2c0190af9652c82359741ebd05dbe05cc94e42f17aff62bb48ca35f0db634f12816c6f9d5b6637b582c7a3bd2f6a6824b01ffc26191a56f91db92f1d845237fc161db7b292d344d63)
(pk 9 22 0x2fb90f916d973195c72be3f8d923bb135be741d1f2a1d9fd8301dde1f6ef416a6d65b61b5e406cb95cacd60d9d97c5577b3e33591e89e686f571e1d6a6b26f4b1ac0c974814b85e9ee6fd1d8a9e1ff2c514895adf1b499622ef583a3b6d1980c5452256199183a21b1d4c3b1590bfe2ab7d4f19f0219758a4516f20cf6d9186406cd1db29231be7f066c54f89a2db914feca4f076cf694975b89a47761f3cec4f33d42eb5925d6fbe8960caf227909bc1e470009779d085344d1f284427608562a503da0b9fc9e4a8a56071d05cef0fe177d09a1f1d97452d88acdf0cf14898a537edc0011772d3889aa267d25c9bfd623dd9d9a721f519b78cefab13c6aabd4c7d97b74efa9efe0f8aac9c884fa27b74b1eb132b12ed2a8e283eda58ea781c295599f7609b6aa8cf159bdf6dc7eb78de4f2b264a355719f44c8dfa6fe40f6d6f8de1e1be5b2637604e36da79a66f368d9766d0a668ae0c519dd4dacb11fd4aeb451ff8da55b8425f3973c89eeb4bc10982b6f67b6a287c45b12e8da9704a1702d9b693c9489aa3b0482b29675dbe354aea65bdd94f22935bb6707746519d0fa089af946c72361))
(br 195
(pk 8 28 0x6aadcbba3479d87e26e98e4a937c7c2a536f0ab1adf1980ca4a586a976f66edb96ebd7e9f40026b25904fadefe669ea36cf28c9aec29dbe34dc9f41ebe749196f2f1d9596f7ba984db40f8a4b9aabe1fa0aede15b899d30bafeca763e844a90dcce652b726300026b6f4d14d9a378ec5d268f865bb3b8f1a62a658cdf0b9fdbc673e8ef5b663c88c606154b3f451ea6dae3759f46da70a6b7823d608c92317629042ed39473a81485f6d86d67aa9466dbb34f28919d8456eb14bd9a4c4bb7ced601c0657ffe6b4bc8e83b3ebd33d8307b5d590d582d2a3e29fb6e7d0ba0b1ea5c570702e0dc0bf58589141190eec99eefb78176319b5319f6f94eb7d64664c963fede4b318eb532b0dadf1f291)
(pk 9 26 0x3fe38cfede76ca10818216d5be1dd387e436ed90859aae630edff5f1599c3b0ed35c8d3cd1da9e6f22dde339c9d102de5bf047c7f38c9696c8e1753c4f5d817eb319cf7c3b5e5f433dbd2d9302e8aaa132745376d375e59f0fbfe215902c676943ecade267263b7190181ed5e5d65759785ea7d623b0cf194552875fc1567aca5f4e53b537d3be7a278256008321eb13e89a2b796e3794d2f53c56c945632590012a66b2106ccbbb791af36d82b538a53a62919fbeb20f09acf590fa8f68ed15bc2cb709efea71fcecfaa32ca5e2782c3749ca5e42059ea5190f9fc53f295335af2dd7a87c8f52d8a5eb6cb77d1da479103a1ffd813255be267d7598d4640b684f2aec64b14a3bcadb4b8e44c908253a7d2f2fe58b58768d4926f8f95833a647549457584a7fc7c3bb2bc80ca726b7c1f8f190a5212b7ff53102990fb19741082e4ba46ff90ef24d2289e435087e5d1bc65a5136a6bb29c33021feef2819210fb03b3c0b9fd65f40ca6b180cfeb3cda2b211bdaa167d0ec5130ec772db8425956631740ca440dda712de558cda9aed95026789a8cbce44e4c6f5588214c9d1347cb16536954b11))))
(br 146
(br 165
(pk 8 26 0xfb107cdd30f40a8c16cda61391c9319b03914a3ca93933c038211ffab268ac2e82249df35244a3d754956c2524a6d30a6c1514a4b92a26c9877a07fe4d5f0cf2b910232b6f5d88e37d38f415a6335bedb35d949ffa9e4d13c41a71debb175b661e1141d911f04af53786988d38cc7afd566118aec8441812a9dd14779b5ff2edccbc134db1e8ef01a5f054f7e95aaa7affc2f51d9)
(br 161
(pk 8 29 0x53e4086f4e29a6ac4f38e0e65edf0c934af1ab6c115b7fa1de490e5d99ac311abc0b3c2a657a7042b41d34714f38d5c0b348e3f6a67ea9f65373e93cb2e1e41f7726adb36e995cb6e927291a5e822952f3bbfe45553591c002d4d5877d33e94f96c7e7ca9f64812b2059e432b89253ec9cac444a896cab8c24bed68b2328b7653ca7beaa52f023827dab29e0a4f553c8a5b39c9492556a6a3330cd2b5399ac4aa8a54eefb56c3effadb2a64c5d0501ba715b5864e4af142b2b90d3d0115e57c64b8553457faad0eeec1088930ac10a99854ae5e19e7c6b41df614e3044a95e3e67cba0afe4daad53c1b2de3f74cfb2aa75d8db1752fbd06f4bc6c3f14e0b35f6f0bf5464da5f026b5bed4d2db4c4c77934aa477fceebd3d)
(pk 9 33 0x1aa56eb4687e2911894ee33f87e3246dbbf41f88852a9c7d8d811f6dc4930a488a76f89714a8283bf46c49bb1fa32d55bf5b5181b721fab6daad135cc3b3507785fafb48ecba8daea057b7d8aa6e4b9f5c6573bb54bebb8a29d02bd2fab3b9f497263d023763113d62a72f8f4255ec9a2a6d56adf530cc53934a5694cd7b3bf1a19047d4a77f71c090cc2adab4da8b4f158a7b7deb04f58a19a04eefadb356cb7c623f0fb4eb7c98fa26e34569bf4bf4fc196f86229c12b53da99b54643b22dc457b07e0aa482b73e95c861b7dcbc8a2524610936d0f60eb2785fa6ce24a2aca5f762b5507da6f0844a5594bc2f3f96e119511a54169a06604e412b8a4ac03bfa3411fa8a44fab9e186069e53d19f603eef10953358aeac51c534e45b1b0fc49694443ec5ad904fa54c52e83683e1136b4a778427f25b71534108ab8d6ecd54b2837609f4ea90892e7d72517b8aaabb1f6052ea41f08ba4cedbdff)))
(br 181
(br 228
(pk 8 27 0x7f234b10e93597c97427070969ceb317e8dfff10252d389f6f84f8c136fad38d96dc8b63faa69c37ea9d2c49f2355cb1d221b784a509ffc265efd502ff8cd3440b8c8475e1526df32a9edc4df9820194aac409c77e90c794ed50efc2fa47bfeebd4c264badb48c86a946bd5954f76814d2bd0e03784d6e36a8e5ea763d3d5bcd6872bc10ee04572160715f3efdbbc212985d02a6dec60f5734218387559dc8389f087359f7a9325bb7c7231b5dcdb718e8cb7087d5faa3131982a0e778f2359482627f3b86546fd0bd6eb7c4a5defd5b91f04ae785f28db7c2554be83f9ddde877effcffea7df)
(pk 9 26 0xb1268f588a657bfe4d7850e5f379ca244161f3f9e1358cbcfa740523aee33c4e36091a1b2bde1390597cde1f3b9ea75ff5191b5a55338836e3d26f58b7ddcba1d01fe897c786c4c749a553ebad6ea7ca15cbc3f765482eb7dc6b7073c21b203719f4761d95dfdaea9256109507e4d5d9ea42a4f59d73d8ffab048275b34cd4e4c66c114f3e0f8ed940762ef8aadf26577b8dfa7d1cac4ec7a633b9099f084ce020d8fc33560f1ff06393181a9291c087f8120faadcaae3175fa1de53e8e49902b756393299eec4172bb3375d808d3d77ac1b1f9d204743bcab72b593e8c7041ba760d495f310a98092f48ef6310c9595a363381b95d76a3a747b8dfa56be90c276e17e9caccc7ae519c7a2a772b71bfe0347bf82a3b4eb7b7c3fb78e9dcadc6b7c1713eb0bd82c3f0b9cab56e29b7a1c671ce6833a615631d4d5b65f3182d823524af6a8f5ff5dead35bc21f8d9a6ac663fbbe29ac8eedf2df19acbb8cd3b0533bc46bbc0d1f04285405bd8a9d4b645277e3c8156a3cec5bbef1977eaffbaf53))
(br 102
(pk 6 20 0xb7c3d6fb6cd46d22bbcb6d4ac64b15d6d4f3e5bdaa67914ec52d2431b70e3b5aa877a995a1db7e9c8d21)
(br 83
(pk 8 28 0x1bc35dd9d3b92f3146ac45d19af6b7d6d9de9855b87c99131984a978f57637a6af6718ee6e2b538e950aaf79f29c676f96f8ee2ad72d92d8c7525d18cbe96d374681c505e872690c8448c7680db99a74fe05d503e66d567d9a3b3d4e935d99f2fac8cd9ad518c7dba53aba9a337e40c8759132dccd9fb7cf91bdae5b21c8608aa40406d558a9deaf90889aa58b4f1aaf56f30701d9a58d180d37c66318c96e4c63941bce9156feba1119ac8f934066ae529d6fa2bed1aa321a6e55653683f762197a9e9677ce59f2f828b7e5b2ab22f94f643296c225767d9a1e39cac1b4c1f3309bea570bd2d9069c4f0e8989e3de34bc66de25b3b6e38dbe6e1d6ba487753)
(br 172
(pk 0 0 0x0)
(br 177
(pk 6 27 0x52846b9e2990d4655115bf549e564625754f29cf42e25c4eb60329d2c3bfab734f29ea379341e3125c565593e4a95d53c06fe15330eb58772db530bb0277)
(pk 9 30 0xbaa78984dc91c159f318cc3a762edc8ec556fa9e9a25b68495daf655368f44f7847640d3a6ede39ad2ef530c2573a1b34d2f3b7fde1438369a2bcd25b470ece4a99a6b8f14edf9f0acdc3a964bcc46f33184dec7041250cadea3151be45d5dfe82a3bca1e80e17b061fb7a1c2606192bb4c667734eb56f8df1e12f266da737b4d8c771d8abe7d41db79cb8dff2badf699d2b4746c863119e26d55beb23366994a923630c010010fd83698cdd985c5313d5a31358cecd5be8701dde5be3212634124ec77a78f0ea5c1067f4330c9ac62e35bead48edcca1d8a9d0e5bcba15634103c98e59aae53e0d6f8f4827f6554b9e5bac1b352d981ba1df6778d32a09242a175cd24a4818761b3bc7855c79f18d2f3323cde9715a9904391d9d6a8a73ade6b0b29c9e31c3a3c7a53b3514d9d2ca7549509e269d248f9450fc7a27859bd4f47a18754e24d68174607537e9cedc463d319ad6fbc2872ba3c664b7c9741d8ad3c6937edc97512c2df287199c98d6e8f0f498746f91f1a4b89fc6538cce4547a3b770a92616aa1344d679dfd08d634d36bfe571d82f7ca1cc65d3b8f4726f4b2c953f753111fb1)))))))))
(br 154
(br 127
(pk 9 39 0x3f4e38c4c7174da9ba4653dd8ef1d9ac0b7bea5d60cf55fa41c49bb1ebded45390aeeb653fc9761ec8c9e7beb4866aa495d13e4776d9714dff787356d8f5911da8454be8ba8d1a6d0905f12298d92551add1aeb429152ba3b23b4d366d5b6e53705a1df6d743fca650a0f35d0d92302a5e0b711fc7c0fbd88bdeb6d76e5972b4beda74195697c6b2fb26510cfc0ec1652aec4905ef2ca9223d1d2119d497c87ccb99a22c8866673682e3b4fc7ad46ad64307d3c050ed647a42226b40adb4fc73791553cfd15f79ff1f19e5172f31a05356dd229fde811d1502fea2e6d56c2baa63ab4d3941533a7863e93aea54f771674c842b374b16754d75b5468b9c98ea790c25492a4868d40ab672a377cd38b9c77c9eff3357acc753ca97953defad1ef21bb2a5fa5e69ccc31cae529c43373de6d3bbed97399f93f6b8f)
(br 157
(br 171
(pk 9 26 0x1fde6efecfee5e14d9320b2f26608cc945e42c55497dd753ece64881267d62f683b920e990a19ababad0776caf0d8844fa2c7a3f8782a17fe097eaef07bed977fd0416c8607124faf2be596b0979082bb6e424125325fc528b8e4ba33046f083ef42b370feb9e27ab6a91ab77a5e148286eb153392605bb08801c83b1d4f0f450ba6782d6580280e39816577cf793d1abd24a5485d91906043f7584481ca3fb1c54f554f5d879ef0527d322f7cd520b4f6a1ed046ada378886d602f05954f479b4e29115bab5768a6b9b8432a63e7c16522fde6601e870254a2da04a997984dd7df04816d2a7be5538d68e5029bbb621098a09bb2a40b82bb53c4d169ef2760997f2a676bb2b4a9c1c8de20008da04ff94c929079b9ac7a12a7b50a71789198457608e54102cbc89a92bc179e8ca22760927c29cdcfe7a6c22336a09fb2284b5a2f3f)
(br 199
(pk 0 0 0x0)
(br 195
(pk 6 21 0xccc75e9cb51fcf71e41f5755b60ba956c4f9accae5db31d3766a29848b6ab50c76a255b3582d0efb1b21a46d7549)
(br 177
(pk 6 25 0x20bf6c83e11a9e678a8bab6d0207ecb00449adff13e17425fa54cd7910cf2b5d21a46fb29236af76c4c60059577dd88591175056ee4ad5ff4fd6db5d21a46fb723b06e1c3f)
(pk 9 34 0x27e0cd497fce5912b5d53756df66ba4f35d6b3dc2b7a22e5ef0899668ed9778536ed87e15b7e4886cd74330b65cc28395e4bc7bd2f4c9981f9faeaf532cacb9dbf6babc2575fb43914368e5eb5db117b5d47e25f7b24432591bdcf0976d55be6d4579cbd4a439532fad9f69efd65750ce46f0866362a46800a3cd751d6d8332457a87bc9d6a90899286f6bf9e119794bd160225299858664586d802e23cd175e175a5e8f589eeeda6d2448608c8eae88ecb4f4dc816b210a9c890b211cbc4bca65d72565090e49e08c8b7a8d9660e000aba046033ca2eab5971b454176d2445567347665ca697a95ded3355d43706c81bd395b98e88cd6e4b5d4b33f0fe01bb8bcdc52ebcd4bc177675d5ded15f3f2ba6619b548b15591db2e9b35a7ebdb5e0e470919328491e9ed4b2a786c620d8a77b238e7887e928330235de8a4677250522e6ed65f23398e36b77aa6ecb8989ecd4dbde24bb24bcd5d4333b6a469adfabb7119b67238798db22a7876c8c091da8d44becd6cf1332321b5d5e8267e1f82c7c2a538170f865361b71c8bcc6d9b41fdb36a6b3d)))))
(br 117
(pk 8 33 0x1ef22f984599b56baac88becc6714ef2ad04c5c2692967b66ef586c67bec763f7119ec969c6cf492f267fc866bccfc43a106db41910a921bca05bde9b823525ff653b8cffa07baead4109a99af9626a2ac618fde1e6b1d35436f91e96741c1ebb0bcbbb26aaa87fa7214d919aef2afbc43ad05234fc59433fd3cc8ff794cbe05e29fbc4fbec425f9f976818b877ff1150d76d608b56f285fa5e4e3915fbe6b9ed75da2ede7be9214be7370cfe4fd5f4fcc66a3a1702ca733df6cb8ef7fd7643b2979dc12be596a6b4fc363b1d5e47cf7)
(br 112
(pk 9 26 0xf7723b359fc1190bf466cb94e27bad7c7a12397da5b29d64b1ea5e1b134697c294e2fa58f996085f4bdee17fec7c36cbb1842a77e95497f791f7a091244f1eb5d7aa09eef79ad951a330feb7d1a972329e7ebd2ccbc363b0f04413e34d3940025f215e8148f425a8f78edca92d257496979acc6fb0243d7c424b9ab2e74fb042367a4d4b4a528f646b23f93cbce924705faca59978c63610828c636d4ada5e1f17c6df674a94fc4913c7a26d26abcb5997051d2f9db68ae9c5a545120ed3f7fcaef92ef08772f292979d19c116a77d4ae292a4d4d6af029246a367f7c10feeb412bf4c6b9790821838ce9795e8131849ac1e5f8d2a5a633fb04f8444fe8dae2e4afe4bb5d073b7c9157dfa7d93edd42f199a63b4dd77beecb8a497abc433f92452c10db1d90824af7e89282d4a754a6e57497411d9acfef234ec8ebde9bb4a591b35a2a2d87e27c428bbecf435e34663af914c7afe12fbbd6f)
(pk 9 31 0x6bc0b74557975add6f892310bb5a27aa51ae22f2540b3502cec74be9fbc2de37fbc6f54c4b4799e27a1d1a3305cbc6237b4ef4bd2a6f341c779ab8a345325e74be3173047874c1614fde54d3f23a1d9a31ca6518903e7f6651bc336abcfe92c8691a5e6517469b7b55be39ad32b8e1763c334b1bedb1e85d978a9959f4e22378532e883823cd6445505bd3683a3437deacd188643673a641f928368e51bb8f5abac1120c6de46f08bdea76eb2c78de9635438ae955f29fec83238a378d7cd8e48d2f1a6d4d32a3d4797938e163b20c8ca99e12bd6da6dc47a0b20ee52f1d8004a9a7e22de34e2a0523ad9794b1caf9c46ba69195d2ff5837f67743b69f6a7712f92c53e531d06f4ca1b8712d4f3da5905a0e1197afb299074bfde0ca0f59dc83b5146551c7208d7909fef5197df6bd335bfa41d8af799ef5408ba77238ab2e97af5ee08bf5c94118f4cf175f6699bef23131d1abd6b)))))
(br 146
(br 172
(br 171
(pk 8 25 0xf0a0ababdea7dde64a53d1ab427d6c87b5c95a2236f149d89f45c2f7e8fb81c82af03dd395ef089f26234aed2dd55276f79582c1d888914c81fb0bdfb14b21236698230d811a0f845313e5784b50fe3fabae35deda26828b9c7fa1aabb069f86ca57bc774f3d29d5222e69b945b13612f99e87b449537796d84b5854abbf9d8765745c228a813d1649954b4a2b5d4e5f8d7d41bb0522046cf131244453fd952b1b4e4483676820495e9c4ca78a7a0f7ed97784d636ca31279ab154d8251651be9071b0793b4126604090017d8afe11b7f49b3b4dc64b644d7793ce237e946da1535a0f77915e6f7b2514afd2484ff09245169b8af64362641117d3c7d19e7657d75d38f)
(br 155
(pk 8 28 0xcf41a7390790798d2a6d27f7d7eaa53f784d69b439cbecef0fcbbedb35f9296d924fd120fcc40f26306ed7b29c22e3bccd2a7864a8d75713094255d4576cc7daf86d02839595d0455843e9feef0fc8d57bd15819a7568d9bdee34f09433d713d527f29ef653de8c4d27d82089afa506ec76e9c1e5fc6c57409fd97a130a2dbe2f96fa2ea35ed5c5f267a3f54ead8a4552ebbb53da9b54e3bccac4f6d)
(br 179
(pk 8 21 0x36000a3c9ed2205914624f51f84d436c77363302c7f19b735d0ddb66bb7621903768b9774e9199e6d2ee8d5d56ef7b2506d7c3b089f3c4f3251f9c607e1683a6c5319adb56f5d2605a35465f046ec8dd74bb870c9576052e35ed05075e9ef2455d46ca33335044ec4f4f67aee070db341b57876c266aa6310ec0043bcfa1d233ef8c4c27823ef63847b54e86137eb3c266d1f90f041fafab1a7ec83ab1db89fc5f33cc70fcda360db5199a7f689)
(br 183
(pk 8 31 0x37c957792e05ae40af51195b33677129edcf9e53932bb5d4620ff5d1ab256907eac4919e24bbc7780e34970fb7250017190c16134f2b416a6d748f69a4d4d5977eba4f056babf8adaeb4bd4544c227674f4086cbbd8e67c226784958008ad929e6f73b0ed5d4fa13c9f7b438ef3aea08caebae9584f2b7ea9e2254dde13cad6fa08a84fcf95d53c004790110018d00057b56127baa6a3045a6ec0ff5d07e0ba791225743645212575f)
(br 105
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 115
(pk 6 23 0x57ef09e24895348d0259e63c54f5312e6e47d943ab5758f3257256ea2985e7b82ef313eb77171acd3f4c7a1edd9a94f571ef57355748f35753d209fa6e281821b)
(pk 9 27 0x7baf984ae7f4da286c0cc57bccf11736f08575345c6ed39aebe9ade13c2ee134f28ff44f2489244ef1b8f2df47c11533ed85053da3111ed51a0e8fbb0a6bdb532eeb62bf14f6bccd2c72b11495ceefa45ca8c24795ad34aecbb7db7c575be7ff78541f9ec1b22b5ead7418f05a8c33e9fa65f4389e3d5d937a5b6612edb5d4b0c7539f5a9a0e8b5199e2bddb5ca3f7adc7d46aed37d4ca723dba653d5a8a08eba824004aebfa31cf4a741c9e06e9f7b19f0259ed857a7adda59aaea3f15a8d5d5652e3c2b922092a6abb2b8624f0d8e27da7add5af313c63648fd36f8ee51ab23c9ec010deba5d91ecf05adcaee2d751c448f25c4bb5eb62995320444572320cdd3f5915adf4b23fb635d5f29e3d84a35717d5d1372b8f2bb8a2aef591b0bb8f455ba8f4c7914e1179932a9079bbc4f2a69ba7eb3a7a98bb53cf779bb308ac95313f4c96575be3f2ecf72e4d854d971b45b35411de7bd92aef23c2c6988ab5751231b574d365d1504faaeb6dc9113247b4cbeba47848009aed191e7a32fa62baf46d0e6ae2d751c12543f3b))))))))
(br 165
(pk 9 29 0x82acee59c46be9c963c56660b48ce3bb4e3bd53647a26877fc243ed74120f0c226922e82c123e2d3b825238f20ab157212b22625ea4492ceffd25ef058bafd454104a39765a4304c69dcfa24a12a70fd58a712ffdb61319952edffd2be5be03dbb34c79cd6d9976530f878bf97a482c664729cb4ada4567e04b55ba4bb2e7719b1edb24795134540a2da7e5de689f978128d01b8daeb91340892fd645a5b4b247b489a05143f39120b4fc3d89f2b156f23c3f3ad5a6df4c951779bd48dd21f568664ddba73b69b0ce3e047d596925d8e6e89af85f27424d90cc740bf8be7a6940fe813025f125c486f792eb119ab4b3a874c2ceffff1ff96c4c259114ddb34c7a436443cbf1409e697cc233d390e7e097fd6466978456fdd82bf68a97977dd8cf27cfa9fb750fdbc40b4c1e1f71a756d1a9f83e27e6db4f)
(br 171
(br 157
(pk 9 24 0x2f4f48d83766b4bc7ca72613278d7611ea5e115ba6eac0fddc8c1f08fd86a839e89f9f824e4a4f24bc25cab6f95b7766b4dea565ae3f3c1e61054bc7c81a913c1b30959ae0bde331a9317b1f552a7aa08a18d6978f2132a96f4e161ac224d3f7d17614db44824cdc522bc44118ba5f3e8fc1f89e4929fd848ae4a80b826d53d5a8ad556c396ac882c0bdf2a66b09e7240b684f35c125fece4bdafbc27db9df33dde14acf40a466b53d5a26b76b8d6a47c8d3dfc4e2daa7ab47d8156c836e411f1fd0cb7409f45516e2f84394dddb090fc579aa9527dbb20bdebb1359cbd8cff7bad6ee226ad01e170949705acbe9b5ae59d7622355b5071983c254f09e6d8aad357891aaa07d53627f08b5d9ebb3e83ed40f09274e763583e224dc9bab3ad257da14d902c7e3f9526e3c93da0a86ea7059002fb0f29bac9dbb62bdc82a5ceb8d891762e82c8b3b0dc1c12a7ac8ba1eda5457aa488002173fa6d3705aba828f4a60fa5e593b09892ba95338f)
(br 117
(pk 8 25 0x48fb16cda64792a29162d86c1e0df66eb56837c69ca70df18da17533e7b4092a51ed2f25c1183836cff33cf751160461e0da235bbe8610f25d533b1f43ea717808e04da578fc1f3eac862367af81ba7124838945b04af8ff73de11865ef96ea6b048ed02cf2bcfa9fdd964fa1e4af2b14d1760c123e5f4fddb3e4cf4536985aca9a0e1fab9767d27c3251d9f6eda9a44ad983c3f4fc6741d141635127a06295d9d87e11091b1501efa47d3badc4b3844d68badcae3d59167ad1ec157d27fec059644b6824ce59c3f16e259e095f07f072ec3ce36b3efe8078f6c1a3d3f1987e0b5ecbf4e3665793)
(pk 8 29 0x1329c0d85bda0e72eb407712f74640a9c4e0a7e1e4535956b855d5a929fde54d6addf4ae59cda760d8a888763e57854491b1e417e9e87605754e236fb04b39b6c92f19ef7898f5a5c4491b4e1b6a99f41f0893c92f36877aeb224d7829f9f26d53a8c82a9845ae6ce1e7ca0c68a54696dc1248b6cece5f5fc614096502a54bcfbdb1fbae4313539f43e6b8a1322501c3f4bd6d9f44f8f4226b7133ca9be4669f92fb3070360f0a2989f1e97df2fb4dc3f0fde88b67225052f079f4a99fabc6ce11e29bb158243caef0882e07d250cc693cb54a988d1f1d80055a83abab061e467088d8fe4115f4e811f51a0e54c227a697bc76bbd46111251a3341cfa81d2816f6ecbb097182af4a9dbac45d451f499c8ab5)))
(br 161
(pk 8 26 0x1ef19fe625ba798e3b59568ef3b99af48e52ab514fe46e99b5669c816a6a498e7f4bd659e56ebb8c638f943a7fbd167bc0cc7f4e8ba2d5a1297a48a2e7cd2678eda64917f594bd9288a8e7dadf1da5ec7b517b2814948bd19a67be6d375bb3ed75df65dc696c3ffbf54d4cec88c32f519a044d156fd49ef54a2e9b5244cdaa353b928c1df368b24af0936e4d3d7446d9772ca29c98f2f2c96fd3cc7562b15d3d1746e5c53fed072b91c476b2b1a9a4ab751d91de9c24e455d65b02329f4e4f6969fd52a30a68a5a4492b337d03bd3d3f4cfe4ba6ecbbed6b98e6b2bb4917b24b75a72cf898f87c82346e7c7292a233579296fdb6d2e34d9655c1)
(br 174
(br 157
(br 159
(pk 8 26 0x38d9f521b2baeb77d6e26a745417bdaef92add89e0d8327bbad9ab713bb7eab64f2279aa1979ac4234ec89e8db19ef33396422ad23a289bcdefa786da0bf5aea90f26119def0d9543db7db382adda2919d6ee4aa720dbf1a3ce0985e15ea2bfe27a34ecd4c19cf5ff591de1b41c3f05aea7b22bb54cbc49497adfada9e477d0ecf54fa365d0e49955fa678ce0cac86f54255e8af38cf48b13b73ff6f87a1f3343e8781451336c47a780b93248db9df3b7d208edc67d63ab)
(pk 9 33 0x838fd906e08bacd3feac8e59bd25fe62bad91e4a7a7a29f4bb574fcb7c14ed02267fd075b8bb2df6aa94236786bfff55a9aa5ef3ebd4ba46f252369e1de83a9e76098ec2314c3ed9c870a9f95c978ba3b2488e13ffe83bbda2a0dc156000aba8002adfaa7409db571b6e314d3f2bac8aec7909e4652f31cadef53c49988d08d966bcd0e593b0bb5a561257454089d6c0fd6c14322e95adca7f3237fe2641cad972b9d9faa77bd14faf31744cae3b5f4fcf72a7b6617c3f76b779bf5a98ce27976458d31c815d89e1e4da8a0f89e0b5b33ff507fe13cacbfc941b2fbeaba9492fc91029d8be56ae824772f1f4170daa4bae42b776f32ee04fae4a2e949263b72d54dadf4bd4f6120832f360741785075badf22454f4dbe416cdd8ba9798e3e56053b20a3b004f34f2419f94927977dea03844f720e6836ae8a26813d))
(pk 7 27 0x191697e9b39dd5aa79b56f984a7aec7b93f3d13c2229b69e70a4d4c922e9c87627c6954d36f88efa0f2672d8c0e226d7f60c08d3f5f5e8768dbb36cf8bcdaebd29cec4f11b76fd29f6fbe8ba8a549f6057b14e8dbb82596d96ddb3f9c95c8fa72158319976beae0ef4f64a94f4b64c7e889c8ed9a8d41175835e97ca92bff09))
(pk 9 31 0x1e137b39ee67e29dab49795ef43b6396715e9e57a0e3dc766b1defb455395e8387cc2d3b7ca72dfcfd92f476872f9dcaed37d8ef2bd654f2f68c3e736e31f5336824a9e27c54d5cda9bb6eec821de5f4513e1795caa5ed044c53a7cfbde2bdd9e6bb2b59ccfb683f4f392ea67a5be7254cf87e433faecaf43adf07fbb6b905c4ee8115e2a8e9c6bb4e0f4fc9e64659c1bf78babe0c9550ef73b0db2fd241d89b6987e77a71b157c89a9291bfebe6b3bc4503cfdd7bb14c9e5ef35d9f828ba268b8f57c2b830fd7a24122f9d8db1debd155bfa423e7c1eaef524afe35bea3a73695c66ac870f836cfab57ab7c487aad1aff89e6d359dc543f1dd9106ec4c7a27d6fcbc59cf8ecada040ba05c5a6ece364f0ffc19e9dc71859e53ace0f64d7cbb33ff443331aa7e891eadf5289aa65df1710fde97d3c14e31054fd7c3d9f279593fb4977ab2cab9d876542a3f4bc531de2e07dbefa7bcfaad6a8f4bbd461b469d8cf890fff5a52f13cdba999f54c161f588dc6aeabbde106cef134103d774ee2903d5d13ea49c6c9ffb6c273f3b80fcfab1dcad497d692baf976da871572112d))))))
(br 158
(br 102
(pk 8 24 0xb7d64be0fd5965a93c9148364f9ada439bb4b6c1a5ed3354bfbe6b0847e452b7c96cede77a35b2770857d5c2e95a34c777c445708aba1dd74fda78b7cada8ed24d4c67fb2c8fecd15cec6b641ffe967bd2f7532597c28452571e09b222935212df0a093b07ebe612ba26a4a9e543b350fcefd397a548dadbcd970883c5d48c4d6fa9e614b95b294d9d4e08fc8a8157aacca863ec1e72113597a92f67bb0eeae34a7f36ba02ab3192c426a2b048205edf1fea5a9e9234cf38e1faf4a522fcb535dadf18d6791867956a899c75bebb2ce5753d3faca7886c7713cca4c7829fcaa5463d685728d76f87cfd298d97f4a7931ac5629e6a4ade9cb7cbbef)
(br 114
(pk 8 27 0x574572f63c54ae845f681057b22b7aefa5b7bcf53723db514337b97a3f216ba45a482955ff04ddb7dee2ad8c466424b165c9928e96711525fd8319d2d8e564aea495475b4b212be2f878174b1b66e590a10a8d497fc159b1eac6a0f7fcc65fbd1c7593dcda0b8441e4b3d38842f7052fac89e33a2b6734c71c171570883c32124915c6ada0afff6605e4313cf9eb9e528cef505259b4c528aa3478e97c1e6ce134e4531a9c17fbbb1ff199b48b95836a5dc798c964df3a2edaaf94e5fa48daf77da2f4f02aec1d1fde8425fd2c18ceb277f54bb331b66e1596c397fc4597044ccff8467fd84be60cf57a2a4ba9f7c8e78c2a0a5626555367329245d6a7c844e5493ba9c66fb1b6c63c086ace532ad7a92ea1052ffbcca552f53)
(pk 9 25 0xd213c186b5d4b7c9ed28b9c87eae3f9d468ac3f6d0995de12cecb86c861d3b355ded2be47cbdff3be2b1a93dff09e56a4a5e3b0e918ad5d18d67571fedb3bf971ffdf764fddf2f5fc965dfabcc25dd8ba4b8afbc3c7738edcc23d5be8f294aa696d56bcd1436af9302a19a9cdcefa09549e486ebbb53c5f14fcd26b119f6fbbe8d14f3d7719e671b4ec71a369ed257f2d4c7cd95ea298c16eec27c16a2945fa4a9ebbd84a9adb05b08eeaa3da6ae29782c4f5d82947b7e49721fbc57089efd4cbb4e334425f5736bdc3b10e3cef8c69f8ec42229fb9790fae92f6d2846f9f263404660ab23b47b48846d4e3dd4b7643d8892376d757c539ea08fe27d653a82c24a51e90fbc29b065441f9574439d3afec24ae89f2954e551ed241563b22dd4e3bbe195da928ba350e6d7dadc874f2ec0b615c9f7705493193c8a5574bb27cbb6136725cbb3d12f4f7fcaa59109507b643c957e42a4da8549643954dd42b49a70dde9d70a4ae8765e25b6855a8422b9727e1e1322acf3511221e3bdff375a4c09f22a25b8fc42bef21e9fa9e5)))
(br 114
(br 166
(pk 9 35 0x3592d9b5db3f98d97fe719a682f740502698ffff2d14c1e1b4fe0f09e3f7af85736ffd9e2f8d9ff0a0b57e9c05db54e11050fb34d2c08fc837a3e49cf2f91445aef353d3d468baf5bc2df4d7d95023de5b0ffd903830ff6ee22986de656bbd4e0f357bdc82abe691572cd3888a022aa9fef60cb6c3c5696589af541fb4de81fdbd390ebd0ffdea629ede3596ce43dd4c848129f832598c1ef79ee2d0525bbdb7c15d7c7ef783f16f7df41b356b9ef97f112f8250f17b47fd73e78fe37c1f5731a082219678a3a95bb0942e26b0522baa62bd6c7f410a28dbd0ecd60d2db4d118dfd98f9726f71c7233fde1f4b8e2e4df4e259ef1f057a81498ce5465f6d159894f6ce4137924f79c82e1f51b0384a63078e59f7a1588bfe5782d95d0fdef7c814b222ba1e87050f8cfd4cd9c49085b411b2e3d0852cd3096f1bdacb7a797ac7df0e50efe0a4b9f515a515dbb4be50a46b5718d3c8be32047054e5a07a5b12dab98cac15ad8317d2db6814be1f722b9093c9ef1103c1731c57b9a4a96f3e84884bebdfbbb)
(br 174
(br 119
(pk 7 20 0x38e6abac5ef22de6efa05a4bbd5568a8d5cd10be8e2dda7a78532ba5c2b94fb32f59a3353c15a6fe5db34c63e5d8cdee53c211ed387b763f97444bb04336446a79f55ae2f3600ab15d647919b6ead40e5b94c1899c094f1b14f12a4a54bceb6669035bbd29fb79f)
(br 178
(pk 6 17 0xe317e9f6e6f67cbbd491f3d439c6e469fff34124f50ed63d5274dae67ab612c1a1c928ef2b866e59aa7c8822427d)
(pk 9 26 0x96c6dcfa6d9749122dc6f79c6087929fa4212bab5ea1482e2b7f04429e7dbc67e0c08533597d7acfea61de6dd332e5a690a0deb3a61fa7b5316fa9b938cdefecd412284f21197edc123e49466976ba819e3575553543e3bc444b6ad9501c533dc227a1eb22cf04565ac6b2df8e1c65b7a7e7ffe7d18da4279645643c671c12b79a16d399bdf28d54d28119b4cbff216892f5c46d5ca1128da7bd3ccf1c4f7b777c96d5b55053184a67a9c37971b46d2b9acfe21561238e0a467c245ff25ea4b20945a73fbbdadb32796977ce43ef79eed731bfe3217790acaddaea4ab7257c91d424bbfe3d11164fe8108c3cadc23cb60f87e0377b9336dc8bf68b39b9707e1db660cab8377a13fbe9b563253fe4f7859143836600427f2525cbe6782909f2794dd0e5a2f9c46515aa9b8a624b70f86cbe4ba6ddb3def7718af558471b23119b53713c8296dd99b467a70f28a811655a1edc536a67a06419b23e54c1f23da570f213c455d4cccd3dd0e66c0a28a6ecd5b44606788cef795c1908b4a9b3d30d3c8a9b5b8a6173e5919992b22e4a477fc7acbaf54f2f848fe5a33e5b7c85c124ac38efe2419ecabcc63e6b0ac44842119af4170606fd432e4f78874cffc56fbb)))
(pk 8 19 0x3531fdbbe436cdf7aa4a5b0f96f4f258aa2fb79ddf7ff0816f1f8cd0e5766ac958f73e027de436f86f5f0faf41ecd595bed4c281fa7b181f909c76fbdc5bf7a6f2598422fa0ce3bbeaf8f41fea6a789f6515f3e87392d1abe6d623469b89f6455d75307d56d2b7ec9695b9f17b959f35aa422f78c9946bf79e8326a7659a5274d2da299f090cfbc7cf79ef72de3495de849bc6d4cbb3045ac6b7cf2119f3e99daee336a2a926b2293e75337fd83e21046fb6d9af6c4a919bdc6f35369894b6b74dcb3a28ef538af94fa2b764b42d6b3dc674f8f)))
(br 166
(br 110
(pk 8 24 0xde1da2a8daea76b760895dee4210eefde0c8fc7bffc87265525b37af4aa4b45d3aea8573910eb6d3bb097bb65c3f12e1e4b4b74ed7734065a5addaf4de33ac4bbf7a755f151a9556e7b849bdae69f98ec491ee868bd3c2098c3cb5c8af4a9adb390fdff05832f71c90c16b6c53979074914a9bfe4bb396baf4cdf67519eeb11ac17bccd33aba9bd3ad2496d8313589bde6551553fec53caaecd5f4411cc39544f09ff935bb1747f7d4bd832d104b7d3032a4a2eef9bc4e9eb6978e749f6ec557b0a152f65ee4a27c1f8d97b765747783d2ba5ff0230e5507e54b42d6d12dc3b4c08ddb95eb50a7368ac3bed2eb13ea75a48774f088dc97d7a211dfbf53)
(pk 9 21 0x6f3b5e95c563b53a6f557cdd6dc3e6b177ffcaf1de6b14ebe191f87cdb24637b42a57773de7b8c2e5830faba0fe926a2f93c853d33783d8305247171b4e38283ffe6392cf4f794e67af9ab2e2987cae360dae57c5377c159717dbd172665c96d5c55ff60c14fe1b0aa5b3bcde30cf6f81e32cf0ae370eff89836d37f1ab68a536eba7fd0f4906232e43b6f12fa4bd9792f1f15d1e8522f9f79ead45f6f085b49e41f3b758daf7055653a1c4c0ada6f27952f799bf237aba876b21da4d60a72519ef4cdf91de2b334be7ad47bb6924560993083d5d57238afa6be6a6b011abb03cb645db52f07c2b065b763bb53413b3b83b77a70ed02bed4ef4222b6f5acb75be2f2ba35adf3bcb7e9210b50a955a990d77a92110ab5611a8ad5d3584b2e6cefb08dd86b2f4d5235776b6c1f85943a9fc92d8774e416f261d86771199e248bb7aa485e5754f5be6a41bb4b8052b729e7654a167897e4a136f0985848ba12e6b3b4314eaeec6b5dbf83b2b6ffbc6cea7072ef4e53cab4946ae761fceeec2f95d4cd4d77170eedf2d7d))
(br 186
(pk 4 8 0x32191b210ec7ba4c6720c937fce36d)
(br 110
(br 178
(pk 9 31 0x5755eaef7595c6f4bc4fdbcbead8b385468c4ed022d0ed5c6fef8def790be97a3254bdc6f5e9e8fa725569b57fc9b0ae99c7b92384a0ee22987e96dd608c8b5e985371688b1d87eaf2f0ce92266baa49cffc337d12f8f49415e5f1e7db25eac91e3db2227dc466fb7fdbc96cf424afe14722657109850e6f6a37a1d7f3e3c2fb1e9bd7a1297ac9150c8f8242a743a921f97d371682954d44dff7ce92a4538f677ea48fa4de977cbc297e4f7a5ffe4d87b2d07ea91ebfef7af92f4b348508471ffed75308faea076991ecf49289f35f7a6e5f078be3bff853c1892ad8f799cd9df6bbc320f60d543f07b35079f46ccaad2adaf6d7268d0844cab6e872191e59d3469a97d8307a5b199649969a66a1922c7a613df641e5ee6ead87ee2633ff83084761f83dc5832f86497a98676f9a79b067acb6f729e2f4f)
(pk 9 27 0xf6f672389cb6ff9fc96c6ca7a30915c294fa667d7cf760c6b955527cf31eed62a7a977d4f1ea9f15eaa5deaac45dd3933dcc89c9d8ab1aa329c5a53e42189dea64fc610f2af574a729d84e6922ee9d62a340a5d476f9e06437e9d4f89e8ddd5a43b36b755d98d6e16c679c65d5ba9535ba8d917cb4ffd2e2ec9e8d2ee9c27d4ac40669caf2daf5a4ec3b5b968aea9229e8da777c4fbbcf976d3ff2eca7e7c9cea1c9d99f26f53dcdaf96cf0e2ed4fb2de698ec66b21fdeaae13d76f538bfe7e5ec1976cfafa3460d66ef4907185a51aefb4c764393eedc91acf8ece5836f0667196c88f34bb7bb4d831fdbc0a2d72325edc5a6a9392baa779a9f33f6203da5b92f3bcfb2e24af65deeacf33e3b6f2ef4842bb8d0ecaf524bb978e3924b78d33dde0be876aa346d2f17edc734909ef71e836d77c99cdf9f60da5a7ff0edff3063f93cbf768d12d94f4ae7bcdb466dda7e0a335ed5d5832fa9266e5da43d93827d))
(br 112
(pk 9 27 0xd72c98d5dc6a4bbe2f93349087a32a90659e59469d83d10abab40a36191d89c2915ddfdd42bd2e3d36e5c678978dcd0da5a3b66823548df15c571d96b34428da115c4f368cef9468a57c8ceaf25e9c5709e5f8d7d15310be4530da5ae5830fbf8e39a4037212787d655c71db5a529dfc08c4f9488d2aff20a77d8c30616e35f460dc87c66295c77cbfe6b31aba59392d5636adf6698471f92ba67a5c578d17f2e7f0d50c87d77bd55d6fc061c278df3dc1eabf7ccd3b248fe7fcf740a7e327d1315c8e29b5dd63372525e5a13dee72a906637be295c69ca7e7906df2a73ed470df15cf5d6215e9eeac329f9119985d53df3ea6e2176c19b9ebd2a6610cc99c9253be4f2de9ce2f70f7adcf39a3f9f232f5f7808e5e2d2b13e5f1e8515d1327a2986cbbc56e4b449468cf647bdfce3bacfa7b91a973fe83b8a047bdf76cc36fe7ccfaf440ed36ad90a6362b69aa62ef14cbf3caf7f31958779f0a2293e52db8a2db2ec1a05802f0a0395caf2a64957abbcf400452d49779c93e0edfdac3d216f)
(pk 9 30 0x1bb22948d2ad50fb83468eda6ace43e9d8f5bc843b49435b34ec9e076fa88c4464f0ce7af53dce55c3e07a5414e5245a61b190655d7c16884edb4ef84bf063d2cdedbe6d309bcbbc6b6f5beecc62573b3071a425de5a5f1bdc87dfc67acffc2c9898eac335eaba9250fcdb34002f0a7ea91d8a9ad0f6514b25d13c3b2b199adc59726e2bbf2f76edf308fe8e2f6df0dbe8adc8fa141cd75594469b057fd0e3d14c3e1beb1264687c7ff314d5a13a738e28a447df90866e0fcfc36de7b385b37cfe9ed0d8ce6960464b2aea5e9f5c63fab0f998fb02593d1fca6ed8768a1f6f38c6627c390e14e4a2d2b736e0ccba064ba4f3b38d4396467175375b8371a3b1f15de4a9f95d4b4210ecef563592faea14c7d1c27829587e488363dc4f3b0f82ab84727b08e29b2b591c65e1796c3d9363e7b8a9ab8425317b6f83f3eefb2365b86c29e8b28d19c3e761b4fdbf545b8ec4c3b333919c64534698414fabf9f00bdde76b7cb7ca6725bef97d3dc3eff89e9)))))))))))))),
(br 115
(br 171
(br 133
(br 111
(pk 7 24 0x1d56bf78416fb0887e4cbb665c3c3a3e7989403f55d6d77395e24d6a9175a416c206c0d2515d630e71379ab5b657b5d911ebb63a3f3195217bacf81e1783f01ab0d04cfc57b2dc69fb22110bc3a25fe696a816742f40442fb418c6d32f83d4f83562ed9fea94fca8747f6e9544dd6f3100faead3f3fc22d411093554bde2bd2274fc7ff33cfac4cb6f5cfb15094185)
(br 87
(pk 9 26 0x285154700844d3e679b3d4e821d45b102efc140b0f7fc9faa44254d57683421094180c71d88349702901b75cef3d73a1f7bced20c1459b0877fe270bcb14120c14d7f36a3cf9c4451c10bc0c82d6cca8ecee736641a70a44acb10524a6ded26497d2799a9fe1fac526b99e2ea0befca9b7b4e74c9917dffd4e24f3047060f66cc3ca90cfefad84bdf1ae068bdecea376753ef30940a48305ab6b105ea7094a49738ef00fa437c2e5489044f375d758fbc832a52eaf7d18aca871f5c4900f98a3f7ab6134220d1b5dd6cf06794d38370b3e35389b9c59ee8d68c1d19fff291ac67f79ef09c2e25166678ce614fcd6c42975d2e2793df298235092a1d32216ed048aa0c8ad719d00a5d7cc122a09598781745491150fda67f9320d1d0bd0135039d40b4fcaf014e9518d61e1d212b66b2909ca84ef79ef948928514aa6789b5d5875ef07966551533c24ac44b1481a4ed70b8173b43e71d528233d385d13a0c0d04ad54e59906a33251d7bc52ebf3f3c86a439f)
(pk 8 31 0x1016a0d0883eb16a0fce89e7680d62915264af5cf2c53c658a6a44dead953e98d65229da86e932d47e665b57741da3653fdf2942ea379938b3a7de1aca4efab3b488cb32659f0a0ba174e89256052a11383fc60a05c0d4f874a613b8d66d70eb5de627f7937ba768ae9095a5ad80d274a4ab52235418170f01e175dbdfd640416799b5886fb77498ce39d4d7e7906932b7b5db65c2e0a0f54895546eb8a20ce3ab6949339c561fb554bcc0a583357be298ac53a7c16133a528b38a17cff3a832a46713bcdef6a86842edbf)))
(br 112
(pk 8 29 0x5f8d4d4e59eafac97533eaf5529f6d9d64e53ceb2a262457bae9c518a8fea41f80e03fad3275e0728a8fed1af4454a605daf9b690c2d56b5b0234fb254a941fe5c804e754952b869ce6a3577f4ca7868274afe8469908e3d193cd754942176aa48b06a36939138ada67fac8689ca4a90959c07bde551153bb41294cd6f4c07fad58f43cae77dd7c4047bf5bcb80f563da2089321f3fd64484c85b3157bd644d2447b5b5175a293be65d6dd6e2a7d09527d85c961f402a21abf3ec727f908abfe0fd79d02e29898e383fefd1932cb82f0d5904e915f425106d6c2bf0d4633ace350975b8ab781c129394f4f03)
(br 105
(pk 9 26 0x58d3c421ab90f9da1173ca4ae59c4b4181a144a47bb148031b335b3574c9972b8697c06ca5c81a14d230120ca676732f9f2524a44e170f929c32cdcef795cac0bace0fe7d629ad99f2ce1e5463f02e59fac0b81ed13cb38dd44f088954f584ea3031d03e17138681eec7de30909d76290e8170d71c05ddacb2cd5209139663bc67674dd5d4be36def10ac53973de611f8e476ca49b3a264443a3f2521a3b5670472ca7fdf5b056c227056aaa566a35881671c15aefe1fab63f86a5254929ad952ce2cc9e0fc1f0b2c86bb687b44275ac1251818a30a1a7f87c8b4f09e2f4187874a941875a873c05a0d67acb3248851843a277459ced17b3e1d8a32ed41e3a1280eac41d3c767078b320d847e07ceac96635564b0d0e449ac86fc56084d671f5b2eb3019148289c5d1207c9100e03ab3beed61044a946034b07e8328d7c7245b392b0f89e71ccfa3356e87e39c30d07edd9b824422bdb02d3239b1480aaf02abcf8b6c1aaf1561bfc65ce44bec3e8b65783cd7a7d4665c7f157d9ff3da3f1ffd665f0381ed7ad95b8040f8a20d7cdd9b937d1434ed1)
(br 98
(br 210
(pk 8 24 0xdb679655e6eb912cb8e5f38d595c4f279402a715c85a6d436c195ea1188d62310bac3f2b93ca03844484209e30f323ff04b4fec6a86c4ec1a9e61092792b6ad63fc1a2655d360f2ce99833ffa67f75a887ed46a8896d9a7aa1b07a65ff15407b14967de350855c3f65c1183c1a10bfc10b3fec5d7fd645712a795b59427dabbf3a539c66d848f871c9650e925d4f77caadd13baccb62490f813c7d00500813c62d99639f7fd661544f19d4f2493cace12442ed)
(br 278
(pk 6 16 0xc889fb08ab89f35eb34db4c9221ecfac8e42a52769a60a54eb3acae0c6b20c7434d3491085a7294dbac94e7d830ad3b5)
(br 261
(pk 9 28 0x35e9b8db25a6de15f9325f0883589d796297f25a8932bf60d36ff06824a8ff0a2b9cc5b15da814ffcf8aec61092d8309d345388fe9b95044ebb69b78426522bc2442acadd926d9f3197d6472a7acc4c9d4dc226b5b635a6e128aab65c599a98c6232b5757d95e7286e6b0aa65674c125d0ce3a4cb8dc4e5a501ce39ac0aff2909c2674dabedaf591742f512bd009661a394b07652ed0eabffc31d136d37c19252a4c8841b6994dc444cfd843f698c27a9ed7a657bb634b5645ff7db2f3634cabfc2b640b6365100b62532dd6acbb91c8ab226b0f24b088a7423fc12e7ac6a0d9326a250660c4f571ac275e35923ff6455d5832ba9baef76caf10bc29b39454913fc1709fd64cb49fcd659d66fc2a5f8980e22b06653547f4400208d18931936d66995d3cd795ab826cacc35e56a545e12bcff7fd644f109b38ba275f95d4eed61)
(br 23
(pk 9 31 0x4a4ff8282dbc257b51c71f19c6db8df6211ffd37587d2c0a57418d6fcae9599756d245af698842241959a6af361fed73e1d59c0ea79c8bed52415e1089660f19d9fd37dffc62307d5c6cc57eb13cf7b43aaf3aefc4f20c489667da8b30f892b93e456aa9c2f13c4e0a217684e0550a9e57a6a212eb0452c8a48310b5e54a7e0ca165dc95b0f66abf8ffa22be5b7427945323e79df84f36679d0a8c59a9d956da5256ca6c195e48929cf93da79a9e6aca57a5273cd1e9b5ebf28d4fa177b564ae04e9a52ef69fe57784993583c96bfcbcb8556700bbfac5e160cae9b25a8e5d464a532e4eb60cd9d7e0a2713caeed6115825e6769066b184ad6d92ef32ce8c7497a6c187912d5c091f2988379a9efc0fb0a80207e8f7b4d504dfab6ae946e43547d83799cd1eda6cdd59c31d8d3c996bc09dd79a8425405af51a9e5fa5933d613d5b9494f1077e72d787874ae6affb5c2f517f17ed5dd4a73e3f)
(pk 8 22 0xbcac5715c7e4260fec211fed61ece86b6a6713c9a84612c17effe6535dd46a6ea0f0fb588544ba2b1ac559eed0973fdff3aa719c2f2aaa44fdb65b64dfca1f2ba7688467548ba27db39ae53dad1562b30e8295c3f15c8506adaf4d643eaeac8b801307f610a58d7db0230fa0c2a20da9ac28a7b50fab8434e0bd3aac54fba8cf35cdd3f8bde627b52e8f79510794af6d995b3994d6b30abb5843a30b52ba279daa3dbc62aac4b327)))))
(br 189
(pk 9 23 0x27cf7ec3e1d0f8af1113ea953bfe1cf0b0ee53b450b5accc38042f4fc576a271441a62365bdea3696e8afa7862376f2a6cd46ce35caff9ac492fdef4d8975b09c5213641d54924e394270c824e2f8843e018ed1875aa9f28c4b753607d92eea946209f6fe1aca746121037754f3b414dab75c67683eb67227cf788943a4a31fb2eb2132905e1f594a4273e32276bec4394240a43e248a67254d56505e0bb55470dd66aa8d1877de289fd975529b102c1f3b831fc741641bcd5307de17955ae614020a2983d37b595c5e6836d89c2115216772c9756589c41925ef7687a109508d387283092a0c7b9135aca03a7e2a21121d53dba9b5930a8d960a0d13b3e10c1598d6058d6d3213908a6fa013a9f88321bbfeb3132e43f12088bc5749d831064f8d69beed3530cfeaecf8cbf7cfb0d50a9edd7bc3f94fda548489f0bcdd5b68332f5529595889e0ed1d71384f821fd06961d76a9cbacf)
(pk 9 24 0x17e7e1bdef31ff8ca3d334c7ddb5f8cf5485e9becaf7bce887601014db2b6a69cdc613ef5eb3019d675672b1cb79bde1e32eb7291ae7c27512b0f4448ab07937d7dae9b6443d80e112a01f59db1f8ad663c256060f058907aad641b7e1320612ae2b30b4c16ccf054a4361e858ced634d122eb519321115868487b912c8774e526440da8ac33e5058ae88e9ad52ed2c84806ac9b05d9134c492d4e54a2033a7bdac0dbf1587e7850901b515b273ca613c10fd95efd71fdae56679a42e05f8b2c44123a03069aac9c7c47f5759856b3594d95d7fd6ad98ed352ccd63ffbc13c6271da8a5ae3e38ef79d38f6cc8a416d58ac569e5ac3e67962670a67a1c967c62b6b0f8ce57416c2c3387e9c6793e351d38e2235eb8afec0b8ce3fb3ce5a55887c7a543b940b2b5f87d8667bde0f402178f5da19cefe5367031da4eabff))))))
(br 151
(br 112
(pk 6 15 0x9e3a2b1d56ff01d1784ef8eaf817a78c47ff586956746c7f94f03839a66ca2ed2015705)
(br 98
(pk 9 32 0x4dc857e0ae1fb4ec526ba158bac0be1a6e38e3f9d04a0dc66b6448e40386a7174edbf0ea64197dd7f32e74c466b0fd37265361cf2ff488e51d86298ae252cfdf5186b56178ce9bb8c5587837f96291d129b76da68b60fbf3766e1e453395de58a55cfb4532b07b4eb658a5dcbff78624e339da3b4ba2a092120c7f085ef139da419dc54d6ca0623bf7f71891fcbb4221d7f9cf71bfe8e23e59a746ff167835f2ff3e7bca48ee6b4029bb6dfcf7e941d4eca1ad5df86861120f65d77bec723f1ebfe69599dc554e5767c2856bec620cf30a2121c426b078a63ff2e36cee1b106ac4a6e05cf8835f17ffe7689b9083dff2b2a5f9e87a65cffaf894dcc62a74054198d371eb3e2111039ee41e77318e44a30e5c8b838c6097be213bee4bef3c18ff2b0fc23857221a332ea379986762807aba8acf9cab0da210e247abea33097e3f41d373b8a83a2484671390609ca09a715b18441b4f)
(pk 8 30 0x1877ef7a6c10c39d41c15ff196e42cbf39fb5dec88d7461c0388020b2b295802fb40707d141a6e106173e54b8ab8e4feed3ec471ff8bdeb33b4835f19532671da7a3f85d4f1060aa7712cc7a1b6444223dfb3e5710225376845d5f29824fb3a223cdae749753d913b5943410abe7e1d1ad584a6ecb7bc14a827d53469ba9d96a182719c6619afef7171bfb2d663fdda2a06888fe8314c1fdfe40fef22c06cfa7e63124e79c3a338c1cc3c1914fe142fcfd4c1ea139e52ee34023f18c9cca0a1ac7e178a8286d5a0ea313741ec4603057f82f273ff9f4fc3b7e17e02e2eb0dbcdae3ff53654085e832fc1a06d19e872ef00872ff6ba7e5f13b2a05478345a253b28ea7e9bafe9e29e63392672c5f8a175569)))
(br 139
(br 165
(pk 9 26 0x3f045361f4fc2f2ccac3da5070d9cf3aa94892e1863fb43a7e77090f84a0fdfe4fc29aa56ecd3f77c3de6dda20fcc45f2b4fcff596e9362ead561df8eceeb8082aab65799fc4cbe4c8a82d15f9839b6ee5c3ff0c9909c36514ceab75d7db03e1175bfe1e4b30f40765df686d3d8c5a406ec64ca6caeb29fe59ceefa9dff5dbad7ed74aa28f7c7e5cf515df6ceb7f911a7b30c4a5113272fcff011fcd98c4bf75e5b91fce44efe5f4fd7eb29933caa9ec9295aede6edb2c7f32fcc4e67aec62b25dabeb20710744759077fba1dd275c910b83cbb6cb5d82b4a882fc45f8f20f0177feb04a3f125c0e0967b6e9bbdb2fdbb9676e4889ba41e75459eee84dd136fc2a8798c36dd4fcbe4d13d1092272b0daa44aae5c5d62b6553aa5522e2e791392e4462534a0719ea9a11cf2a3aa078377583dd089c81da5fc6185fcceb51494d5079dd310fe80d17664954ed24b947754fbac624c3394fbf89b4aded3ac5d66c33b5544acdd4187e5171f2c562a95888981806d26a93bb81)
(br 158
(pk 4 7 0x27f442aef092b2b9fc156aff)
(br 111
(pk 9 38 0x204ade98288380e2cc7ecaf3106aa20cff9de75d841a05ff10aefd305a6878e75a61f9e3a6af83f0a1ec675dbec6c12ffa4a39470291c4d7610a6b0814a630889aa07d6c8e73a0c15a0f0c3ab365bfee473e6092cc8024094c3b0459b5995e60f7fda63a9a76cc2471111c2bfc2a6121facc14f4097f844b305de10fc1e470545659d9e0e2f884ea2dbb6d36badb1b61b1a6755aa6555dbc271ffc7fc1df60db4cf1c2e1ed94af785077d935768a47ff98ce0d9cf390e4e0905b0859aa6d61d3d0844ca63597421111ca382e5c05ffc40bfdff7db2e5f7269908f4532382bb8cb89a65779dc53088e42a04aa274915dbc7359fe4709ab159084212838fc1b3d15e07402d40a7f8e950db644120ae37bc1efb1541a6ed2d5711f1a9e6426193239851706052045755abc57008eee40bce739ae5798a8842b7615af87ce4cf61bc73ac678e6b3f)
(pk 9 31 0x50ab2393259c1ed3214b508ab61226100890782efdff7da1d5b0f906114949aff34fed3bb03ae795c85d659d9436f3351fd5caa10dd9297f84f7459a38d37e170ef8e1fefeee1ce4efec862bfd326a284d0736ed8b313268844eadbed3b95e7e4a44a77b4a84c79e77bc0ddc6fec1a7b1b36943f30ddfeb7fa05428a316071fee7b39ea9103c85d5b607dd6baed83da6e439457f6ab0dc573c0b24a212bbf76cedee8ffb2576986f2e2b6fe5deac1fa0cd5d3252423fbfc83df1e8edea933a456bff1d7620c98dd409a6fee7a29b00e0f7177c3afeb7b4ff1342e04bf894123565d27f0fd648e6b15e01079e871c0157770627fab909df7107ac95ddb450ee9b487f2917f73c99a64e1a90974948c4a88e047a67fa0cd383e70a512810f4257fe389c8b4fb284a18b3c3afe695faa558ae57aa56d553f063e387ee73fc73e954c3c82ebf6a2b3fafc929fe2759260c6fc211fe0c05cebb6124d8d92533ce3d32aa7e16b33ec8332e9a57402948faf81659b0656c608f37a42bd23a41bc77f8530b15d1f089669f83dc454ee94bed2b9c9e3e5cddeb40e58be07fa6c607bfd7626494f34d2cd653f2b85))))
(br 155
(br 165
(pk 7 22 0x2be7d2216a60f65713f955778c61f1083e2584d3513d0ff634f06e7b476ae793857b9fef1dc9fa64ad533ac3db49881740a8930c6ad94b383c11a7b533af886ccc53d8b393699b87255db7bca983d65fe2cab53c991082e27308f5a9f98598243da9acab2faec672ce8179a7e1fbf)
(pk 9 31 0x2b9634f081bf2bab266318c4344bf1b21fed0adad7c262f893d18dc958baae799ebb139034f20731badc49b0b9a6ada928a73970fb5325263ef817bf0444a55107721fa2017e74551925758a6c0e5fa7a8afc48c636d473a522994a2cfde26d75f6a9dc6f35191c3fa7c706bbe3b5213597da983cae9e3ab4ea1223f7d86a208c3e1b392abb84c63a205e9ef1c0c0329e0f639f94f00f48ef45da3195b6a5f29f769ed18cc45f5189d14fde39c950ae88a8878175adb78416ad8a8442e9b6a683becae774fc2569bb60f0f91ced397f883cd82f7f8ff80573de60b7dab6113b406770855d15296a6f1c7f8a654575f2018b615df87a7e091f39d1ccbb911d55fc41d29d2517209a6daafda6a2ed91c1e76bfdf604a1b4d91d76fb07badef79ab635d1137f9f61183e2d9b4c6d81ef1efc4759ce559e38fec37bd5b0786f84a5743a0ed376dfe39a239771b6c8a946ad32645365dd62bbf0db884ad4c1f64355fcdac5d64d85cd3fb5464db961909d66a89b8aecaa2bf59252ef0bbbed4f3405df5635f6cf3f7d3c1ce42a3d235561ec8e1b3977c1eeb0e7b539b3139c564a5ac45c6cac89ddf631452292a5176d76727718bc74507f00b19d))
(br 127
(br 111
(pk 9 28 0x552b0a05418560a3f729f88461ffefc55654fc54feeb4f612959c81b464e2af18ab1405266a5c7a40a868575aff3e0ffed090357e963bfcf2ff89d7c07bfea7d5f992d321435072b091970cee52b93545e174d75d3d946271283dee883fbdfc0d3969177e7957be7bcd9847579f0347e2387867d1af93f2ab3e4b3baa5df1d28c7b6ef98d713ea8d9df81a211d154f612bbe400a0e9222987e9bb741e5f7bd9fad84ed5eb1635217e919fd5588e9aa15d20f4fcbe56cf9c9fdd66afbe750979ab7c6ff10654a8f0ca3557da6b8e954435b1929af5bd27735c52b3cbefe618945545947141fbf1574a178991d22c256942f2a9fd46170ab464e656b87c4e3aa33fb3e8baa619fe720b0293f916d29864e8a5fa8f4f19461e79f58418ebfa8da528d9ef375affde9a77c22ef695d4ea83e945644347a1f3578ccf2ab4a7f0907bac57559ab7ecf84a201d7e6be9f3035e61702b3e4fe39a59f2bd0e1b0bd5b22dc6bf2589c13fbcff5f8eea817ac17bb)
(pk 9 35 0x134b11d486966a4e9084162be3b2848eb7748be8317d9684f1e289bf1f5587a62fab1a4d2152b17534ebafb0ac365c34067993ffc5f0561bac6c2004c2ed9915f2cec341c59b2e9228522aecd3dbed4ce9bfc0ff52a17f8497c4fa6e41d7fc54d424adba213c75fd36ac023cc14831887f4c7917c3c695fb238f4df89a1aa15a678e59d4e903e5253e5d34ab0d6ea070e5ef1757589cb35883c15ab5b0e2ff6aa9c891600b0387975bf8be2eaadbc767806e78f462a7c70fc542f2b3fc99459b3fe3ed2b0c37a565c41e6797d7eeb49431044e40586e99e3acd00900e39ad8e5a554952b35f136ff4bad94f7b3d8773c107469f95a6dc6e2d55396739618c51436b2275fe9aa83e72548fec3100fa5ae86c21d54d2a83e569fa0725ce33dd3589849b088d30d7280eff2847903e67495d661899727fbafb62c86acc3ffde3be13a6214fc54a1495670c0ab9ee5d63fcdb3d2c4079b0cf2f9ef4b6ab8903868fe06a584d0e989b655b0befe3f1ffe38ff144a3b676dfe1dd30e848d8853f086c8feb34b1fee4be4469ec7fd6c7f551366de385cd2a3695c6a705eec0a739f))
(br 179
(br 111
(br 154
(pk 8 25 0x35d30b2e270038d5962716d6d8373f2047da620feccb94c5546092bdfe7706dd632e175b0fce9970f001c34777db18fecbaea0e7fa0cdd43514160f30d8d04ef82cc66ba44c0da303426039ba8fca3eb15b419fe52a087e6380a7ebf0a2bdff65c154186c341eeb40bed7e3b7788a37db348368356d9706a298c3f5f15e420270d4aa365898db04837020d1fe74cbf6631b68332a8f49f6088ff149f634f7c6cff81c419a483136d81a7f950ab949c0b774b)
(pk 9 32 0x102ff051525bbe1289d627f22d9e52e189edd6bbadc615f73c15679004554c8af8c8bcb1af521a1da0baab5c4f75b8ce99655f79aed29162704fc3efe50172ae189ceef7b2d3f71bacc9537fcd0419d91069dafb4fd9e4b1513b3e1263109dc67b257fc2bd3dbfc554195b1ed295044264a401a311dff0f6902e2a4255b0e78299ea56577dc69d452eb95424d89df200b770d3d986cba507b700e015840a3f2582f0dc32b201cc3553f9119863d9864b12a7b1ff4af3b9e23879e61795f58fbd7d215b3470f6f00e80e771504c083a272e7fd8dd605804614b0696230f34e3db462fd5817c395bede1078908aef2f909ba56419a55b06900e4bef81fff4f65f0fdd6d2a2ce307d2c45bd9d59524b3a408edb610893464ea17975e60bf49e6a3cb97ce0ad841a12826db79f381496db671d17417141e53da1ac1dfeff8210939f5dfe8b6117fd9f4c8a80b09cbd243a2bdb231221e2b2e784ebdf9ae8ffedaf86bc0909dcac2261b6c6eb53ad0614ff8ea012ccee2a210d158867e0ebfd7e5f8ea0c13ba77055181702f02a30fc7d2c99a573842257ed25298c960887933dd65283e96d704e450e09d2746a4e0a0d0492ca826dbbb))
(br 165
(pk 8 24 0xd3380734c49fe0b34d58d397567b8c1ec9c7c1295aa88345bf812bfd489023f39eecf6247499734c360f20d32141e4994488d34ccf659261970f1f20fa680ef7a2d87e698140294cd83c8c24b91671dff3b5d98cea713dd6b1718f83eaabb13c0e40bbf96698ff19e2240b18ef59438a867879116d98ef4d6939c9cd3123e69cf689eebb602e09cb41a5b33fc0bb2f483e0f7dac9b6a70834dca9f996ac5d0f276829fc4d9b01712b3bf)
(pk 9 24 0x1fea311cffcb4502e25268347f94c3f0344229271b54d0923842744d1d1a7072104aae13ce69e7c771d64aff0ac2f7e0f25f0a508359753a0dcf19f1ae9b8dfeaa15bfc5d2b82c05dfed76789aaa10cd83d142506034c5ad9e070ff618ba276b86cac795f9841e1283828fdfc2a5fc3db9dc6ecd73f4c06b0c830910a0eb2ff0785cefb0cc60f06e525381c3fc991e7ac3f6940f9b18cc44d8acbad80521ec67eb84bfd4251a244b1c015cf69581c6232cd9bb62facc316ad6cdd9b2e1eda561b007749485c83842bf366edfc0aec5605c3450ca4ff9fe8ba6f79a6218040bdd8174da28d8470bd8bb669e5996dd31c079c05dfe03bfaed62599929dacaa753e45aa5ba1ed5b4d8ae1262d2932c3810990f2ff0505df8579b3fa84c60b41d2926424ff76d863f09b0d5f85108eac87e5f3181b290a7020fe0176cb9eae09548298c42edafc2c971ef0b822fe5a6e92fcbf13c087d00b0c03e1a4f36ada04b6d7c3b29093fc0fedb0c2ef785f1e41e6fd9f0782ab7d62b41d2907e071bb360f404fec37bcd55b0f23f0c2172b9db9483def05354c8bf5f1551a52d26a7fb7480bb3e593)))
(br 134
(pk 8 27 0x24a4d82b8dabb647079ba3fc0b5c15c778e25a6fb4fc9f8677f88543949b61d920442b227b8dae2776cb29f82cdb759725d04993f27fa6e793f3126cdd7fbac4e64a9fd3c7f8f98c5cf0791d52246714df61e4ff049fee3aef0fde399ea7cf1cc476d533fc177409ff99e4ca7e1f438795de31318a5f1d97452354f4997165c54e04970ff2af91500b3e1a35bed541e4922e3bec1e21bbfeaa041eca36d3761046eb2802635cf1ac346107c91a2512886849255f17e1490084bec7e3fca93fc3c8a5a5038aed90d6e712e37da09541a362f9894fb74284213a65cf38eefbae9e41c0ac24ba8e38f6e37f0fd653a9ce628218e904f7ca7c59b56108ff873be1abbcb29b04c1c1eac3fc3e9e0919dc67a091f04af94f554b)
(br 176
(pk 3 3 0x2bed4f2b)
(br 98
(pk 9 25 0x3e699162412839085e8b447f67fbeb2264182748ad1641d15d60b91ca979bfb2f36694b826123443e33c92e267f54816c54c4f9ac9a66c170ad426b3856d4213da788e458802b9e27c11bb60f69811cde3da13611897844faef6443eed91d9753d3a98d4a1165683c0e0f60096753da5953779829254db4dff1ebb625f68057c8a3493cc29134e4d85334cdc4ac87d9717d6715f0e4704c1ccb825531891da9e397d8cfb0935210367a1f87c42b241e441a747994b028310773d4e2a7008a989fac0f3103c281eff5f65cc2cfaef31a0eb21d67c1e635941c7c45a897c27dfea787c45e5da81ff6214d0119fda61f89f0f81183da6159122a45c5d67f491852cbb506a64600879fe27d778644af1b0bd77b2c62bea930a0e7fa6aedf615d13ff1eac8852c41859d360b631567442c7b4992589c7aed)
(pk 9 31 0x1a80f7fb004d6ffb48ba8b6872648ef1c0f4375f40241da9d76c79a38515d902c4f4e77c9ed0b26c34827af35d9ad4e272102a68ac1d1283f8eff9a828247e1d476440908de13091dc52c0e27bb1063da78419ad5868249227499787ed64ed9f61381188d2442e1e5ae9254d9321fb3e1edff30acb2e0d5de8398d344dbfec8a9e26cb265abec75e12a467122b8702e125d7f86d8af3aeda6d81df68ab2ca4d14a242c02ceb289f43bfc02f077fb502c48269e422f9e3aed4a2009ac1a3d0532d3565da532b79a6da44f4ded32fba835957564471c2bfe2715f1bec6b3bcd26715a94c89e9f66d966043b4f1066a2467af87426ec0b4e017570731ac44e5f1e82a9dda3fda5f65f0906720da8f5f7e653c08ea69ba61958ef76d16dff31bc73a1f8ce61051db4e57424beb2163e3fc83ac83cad0e418fbb6ca214b))))))))))
(br 155
(br 133
(br 169
(pk 5 21 0x1dada1ceee70dbed01d3d231519662a69c0276baccf4565d7e81)
(br 171
(pk 8 27 0x1baaef08aab6274fd7a190fd367fe956d83f15f6f515096e9624ccf049983fbf00dda6eb5138535fb4c2ebae1e4273f0eacc36716ccb801d5af57bc2577c327fa6d46d289f5ed537602fe6bc6b0fc9c3e404ba61bfc2ebb53f2920b818ade6210f8eb0caf2bde84e12665e951fc56520f6332606e1b916d4358c256d415162a8b680e9e902e1d34c2ec8b2e1f829a606bd5f936665d4fdf619891a939b38670115ddad29298a5999e59c4d322bf6c098535bf9661f5f8abde270948694bbef30f)
(br 166
(pk 8 28 0x34cb2ac40d97da9bc0276b341723b5e29b5321a01239aced56874dc3e2b44d59dab6c8017a8f2838aec87e08ebd0a54e1842ed784943cbfea65261490a7004a8c38157353ed8b6deacf2ce9bac52ad69d3094bfe1bdeb14153bd5db5750cb344d0a564ae5d15d008abbbfc45ac5267962678161f8173ae017c8f20f2ed200455db0edb1299a5324def02c53d2c0a2987a9a023f97467e9de85700857a416eb1ea1daf094a45d1326a8105848899e40eeb3517572f68c569b9aced402a323aba15f4fa8fe327dac52ef94d5ad4c84699a5a9ebcd5fe2113d74416eb0dfcd2ed34c023b6b5a533d4e8a36353fb3b6fca72b41259d5b020cee89afc6b4e7695c3dedbfc428b97)
(pk 8 30 0x17a617f95d14af0c4221669715b5d2cd0adfc9927368b84ab84c3cf79ad18d62991c359159512eb28b82ea3239af05d52123bc229b93266ae8692697d746b58a47f0b66ef6b228522e8f5a89d1499f504da6ad24562d75df265376bd172ead0db31ded64ef50909e6e36c67088af0d155a09cd9dd7a27a8d52adf799e13eb1ff2f0089b77b5df3319e26b309f5d2cd8a44cfd8b3870abb81fcdb220b43932d341db663d668975900faab40632420183e7ea7348d976140ba9820f00892196743aca6e475e998ba317586c144c1ead08753bf07f3dfa66c5484119ad0e67b9d4e7d0cc45490d829feed))))
(br 112
(pk 9 27 0x38ca484356f23c529e9e58a4a61f0f46ca7b1b5e136ad0e71dd9b5e7f9f43eaf0251d118e7ed4c1efb4024b67844563f30b928923d53c4eb26a56fb07af53f1eb3cbe2712e56d4fb0221e92c526f12404282353991098a2489595d5190a9d3d98827a2e3a98cd5e9848424628a0aa7a9d86d24e79f4994f59cff07e333535cf31b9c994dd87ea33e882a7b51902a24c4cb2226ed02938ae1cb3b48b3d38334f37a5955f9a545c941963109c914849375b1c8d97ad9cd4134e4a69e09696f02224af7f92e693eda78d5fe4b1ae1a88437e1b22b5ede53ace693fcdf7a7a759038629b4daf25b2e4731afc365ed1202de71a7987a45487af4e486bbcc64769769d9c528b8ea637ca49b09a5988191f1e848235186300fbd59d0334e299c42e128ae2832f7c08676f53c3b55d1411144c2e769779895d29539b389da5ecca213b7a28983c62a753cecf53a303)
(br 105
(br 139
(pk 8 27 0x2a510657c225707b8833022523f2be5c67b5e6c19950c55d9a2983dc562974501f367a4db9166c242157fa08ae90385481bbd590ddfe612bc0ca4b640640ab85774039b4b044c0e54cd03a7374198107984ffed994728b952b83ef4120359c39563d39568758bed0fc7abd067228b00b0dc45966c027259d6282ff100bfddc4db936cd48219a72f748ffe316748feadc4eec33521053562176c99079dc3f7115eefd8edfc83d4e452312a264af4027da1e9bbb6311a2db5d65d15862a612005c55ce79309df1120136d4e0cfdb22b22b5728a640bdfd16c3c40ab2120537a483c52ce8c881806433f0fefbbd3576cb3bf)
(pk 9 33 0x16710822da64ae9fa1c8b69ca49102d13332d913274ffbd1befdea59eb2ca89bc2e59f0ca304bf6506ea7a8cc3dd06ed90be9a70cc3c6aa7afdd6f91889c66579da1ac3e8b6773fe6c4ea719878c2553f1665f9d1526da8c34f02f16ce58642695f12ea703512cc7a57bc2aea77359c71b7361f33c55f6a2ad644b39c9f5493fc24fb162af497149f6ff03d58aefa3fdb63fea459a97695b38e7d2b7db008e4a9ab44e96d9ca2da1487e804997dacd2be18fa772bde10913b49ac5642d46b3fbd16432d2c015f89c247c4c83e6c929da21514b8103d7f864bdc32a611096ea89c89cbf025ea9e429f92c616f05ed83ebd0ba9039675f9bddb22cfe30ec8442e089be010a8790274272017fbd47aa23b3b79fc8b0792fce17b8700acc818b6a3e21ba54b394704aede10999db810ed1619ab497e210cdbc6f61265ae37ace3b7b149b050c86cd0f7a567214dfe13d9696e82ad4febd7da0139439acde1f331bc4866ee3fdda14daedd69264e8dec2018fddb09cfe7680cbd0189ca8d4ef2c47fb5d73ed265db393f832bdcdc30fc086b90bffbc1d397f408cc81129b8447a873b80cd7ef87eb21f29))
(br 98
(pk 9 29 0xd744e1256bf1597dac12960c9d7f5752bb0cae9dd654e2a3325bfc11fb26c9b1976894b58db19ced59151082e4cb098c3a15a5957169459e53299d36770eb52f83f6312424bb5f45fa597b40c92d64bed78cdfee5160414a971a029eda5124326aa2dae71c7febd46e22e89cfe40b5c360a1f9fe3394915dba5df04fa8ed711874bcd9719b78ef9595bbd15908678fc171e9fea36eb89fdbc81f33a12dc97c6640bfc179d2b2b77a19ab6de58a428dd6f58a58ca86ec0c02e22eaf4c6ee409c758885c6635997a6f0558845972643fc460ebf31b507f9d08828cce70cc32130d8de68e1021faef19caa3d804ff2a3a17bd4ed071d4add6f65439eafe1b052cc3a8e81084cc6f768e5dcad87edd63c318d023b629d79ba15769f425aebbce398cd62d102131aba6a153556a49cc09663a610a89b1d3d393e78e38f7023325b5cc63561207d2efbd54e2f8d8d7c4bf0a621fcff2a12c226b656e8db813a6f77d6716315c4e37f0fc3ab389c358bbcc1737426c4ac57ef712fc92338552c3aed1fc9cc631ace1257efb034f)
(br 109
(pk 0 0 0x0)
(br 189
(br 70
(pk 8 26 0x3d4ffa9955f965da1f83d46adb2e155905ab6872bce4c2618fbce05af4a48e0feaee1a6c1676849eae4b39f77e820f9c83ec2190584afd37434776c1e8385584c30fcef28adb722b12f7afca23e2e82df4726a7370f82eba87dc37db4a0b4dd7e2ed93ed0e3674c013b4a254fb59acb237a204ad3c5ee182c3ecb89d654f2cc2452504e92e9b823f62a59c16db313e8709560ad61912a96474a5af0f9ca1ccc12be58a5a9a6c4fa1d07411ebd5654f2bc2529538cec8b50d6a7b4cb3a6d912bc3e0f13bec391119d36872ce76ab651ad663eb509811997d5c61ebcd7c025983cb3b78872b3f)
(pk 8 33 0x3532b511d69435d4d015eea876b4d61932b50290be05a57a91d86351d79f121bfa083e25bf938746a6ad3afef55919d6c6abfbd55cd4cd5352a809ab6293eb4a3bc4b59dae82ad4b9a98eaf47d6ad289e9cbe204aa062b3f166a72ce47568d75361df946589dca8ce59b343e18594af66af4eab694ae41ccd05642c53bac88cd96054e820abf6a696154e9877fea1527375c857bb5a5f8043a1ae05ea15c3d5392cd6af4665f5fbb43525ac42f19afe0471dfc81bd695044ee247d26a62b769741fe8d9a1282ec30c9d0513b533226b8a82e75377184ac323ea87608ccbe59d665215a52754e9b8ccbe9f994553ad40bdfd3c3befeac1e57402097d4d9cb3b4ab153d4e72335e89cbe9febc1d2cf7aa783ce32941696f))
(pk 7 25 0x624f074b56a6e9b718286c66adb5e51630ccbf7e0300da95a8052e1559c1177c621b6be9c33bb43a30b525b4add56a0e477f15a36f0d36f3219fd4e769a80cb3652ce45b78d34b31878af53b55c6d2bcc4ecaa3a79629949972b57f53)))))))
(br 139
(br 145
(br 169
(pk 5 17 0x1dcbe692a1e5ea0ffb629b895d65a62f99866066107dbc6f6a2bbb05)
(br 166
(pk 8 30 0x650ff913e94f4915330aba9cbfcffb5855abb62103da5fd9ce198040fbd811914387cdbec221f25b54ff26ca70217dca65f68e7b61886500e0ff122d176e930d3e766a2e804feefaf9c498a79702221b9e9d009ddaacba847fb52b81135437afb1b0ac804ee2aff4b6aab621351369bed65df78625b3538c86cd545c3efb0dd6d862fa85e61b25bfc1bd34f6ef9163f0ab549ae20b8441b5fd20a86db910a58a6c369e58e455009840f26cb8a0fc72ecc9287df6cb65ddb2645369275a186ff8af3b2b8f4c1e265eac333d7a1b65dece0bbf8a927c596a11c82f5a4309c16920933aade22cd84d19402ffbb322ddf03e85802cd1fefee212afb0d966f57)
(pk 9 32 0x71ffcffe44673eb2cff33265960f6a8f4a8ffe29b8fa729b19b574c9bb2debb34c1e8baf8353d6f055bc485d42470545d1fd2456b1c87d17404224709ad09e682cae870d4982e5fbd2f5a7021f9344d0324cbe45b9099fe477da36ef4567f82caed3093376c7a268fcbd1982fa576128678619e58bf1426bb05becff6f0ce7f8189af537f134b8d9569082a154d17e4882cae80c84c23d2047ebd524adaa110d954aebff2ef48287c1fa9824d36a332a9fc14ae9583c36610f9cbfeee1fcff7d87976c8b6ebbe1fbd5861282ea16572210874a1c7f86205cce047a1fb5d4f6902110f94ff612551b6d75c867a56414a981c3ca6d3dae36e84dfd0a5f6aed64e5599a1cbfd36edb5d078cc273179bdef57da6954190b43b547f9097c9bca03079567d26f489b77a98faca248f5ea67aa4ada5aa13cd8041344f021f89ee50e0b01902fb56ecd0a4c2397f14c42b2458af4e581f408a612b743c80ca82e3fc429acde20528789e05cb4b2c0f568046cb133d0552a76f4b)))
(br 120
(pk 9 33 0x137fccf7a87e4713b9dfd65d6d28219714386c1769995ffbf1877fe3833073c70cab5ea84eb375a7546733cfae3e63789483ab75a287c7630c8e51cab6f30cf413621f87d04c683a1e882427d58af646fd309bc7415dead71cb9e3ea84fb33229cf35c17ff87e09bf43d3e067c5d857782f111ebcdbd9a148ab845dfc975e9f75de653717386daf6982e1fdbcc326e741c62109fd643f0f8e3f989aba02ecce745bf1bf4d627385debe3869f8e589ff340b7faef0f92dbc3fa253ea94571653e82e3d7bde6e70f10f446f26d271e09e6c3739ceff38f42548faff1e86da43f32573a85d645f1e9ca77102d4e6b41c63e3a2d6952a7c1f8bff01e4c19a77fde39b6017e383e6e85c45ae9ab1732536ccc9449ba7a78ecf3df016f439520bb0d4ed57a87bcba0e312581edfcff25865aaae4534eeab50734bfbd5aa6bb44635b288fd94e41ee286741081e7d109d7fea63281ec7c16cade61ea635821fd17cbacfa3126cfaf58af7b88de3ff8fa47fcb8e382eb478efe37e9a117adee47f20ecbae314dbccca15c597e7228223fc2c175cdd3f9ddcf52058c916ef5e986ac779af07045161c65f671f812dfe381e6237c12683)
(br 165
(br 127
(pk 8 21 0x2b020af304bc734e3bed2bd625089dfc7f4b8234e40eaa6dfef7987a47fa26a881128817fa24953d8ffdf7f94397356e792e3ff49a69d36e394cd334cb45ea57b4865021d0b2ab74eebf4dbfc3f009f6112039d65c2b7f879dd4e03610170aab0f9ffc5a546ec3a0b9884910479a4ed742729844757e0842d061b26dc85365ed8d28db13daa3b86e37bc33216e82e772fbd688813119064774817e24db48cce47544ff1f4d)
(br 105
(pk 9 33 0xafeccecc5e557d934d72ac026bf3b8c8b64f8653e3210c394fa73e8a6cae100ebe56abe4338b94739e1915966213afd9c14ca8075d17a7c13e520094f9862713d528072a68331eec5fc0d98376543a6d62fe57a47f1fd00d1a9102f198c8999b54bacc40bcbbc849a57b4a013318a6c75ebba117ae9b37bd5ba15ca80cee579068733298743a0dcad2e0197f75b4ebbd4e9ae6b99ee8495f011662a8701ac4970fd96c8fe59df8679639e023ee58179d8b9637e1cf4df59c6f5908a6c3e3ae70ba9a4a60f100bfe51fefc4f4e15591d75a2e1f3fc15d88070d76a7652cecbf11ce12421f965fecd5f87ca266729f9055875aa1f73b8bae01032727473c9d7feea1fe1224e445642065c7312a09125dca2a7d62831038240b3a5f2ba7ebf2b0cac5fd009cd4aece73f99edd53b8be4194ba9f7d02f41b9c41eeaf95da9c9c1ec54b97ad10f8c49282eb368b92ea7ecc1566b547b0381)
(br 112
(pk 5 18 0x8818cafc4e6f66f1052076914caf4d9674382240b8e1ec673973b0cc20bea9eddf)
(br 95
(pk 6 20 0x375fee3b54b381b9f41b1f2a90c6d9d13817031ff44b21b4d17c3683204408786caf7f934ff960abf39dbcb369)
(pk 9 26 0x144323fd02cf30c4394d9cdeb9fce9b2b0cbf8ff1ff453f2b87c33aa201e0276efc8b7582e1515d3fc9b3941a2e2473d9aef28e5378fe4f53938a9759ce8bbf9ce4f02b9ea722d04df9607ea395ba6f0c82e0af371bac36204a855fe1b719bc3fcebf3d09c41841c093893e89e64a43415395bb84e73b5c1776682cba29fb03a2da8417eeafce740ea98cee1f758c7d4398042f0f82e19548ce77411f654ee56271599ca913afd0eaea197987ceec94370236dc7ff10c18950effc49739ce7a4df7faa546044e3fee7517a9fea981770ad3aa81ef0ce7cadd0c83c74deb3204efe6b0c562488a84d5515095d3dbbedd29966120645c064ef38cc0641aded53bb6dd3253fd46057e0bb2cd727d2048e9fee442d56595e193b8a61f150671ffec2565c822cb5d413911dc8392219d5c19c324a139e86641df8831f1979411312baa164586420e59f968843aa10b29fe7604294294aa0c41a6419b2652725e0507107ae8620e08ff13d380f2fe62f5590e607b325d42bf38e1f05410e9472a0d4ebe0a87e041615a125d4ed565e94d)))))
(br 110
(br 190
(pk 8 32 0x14b17a14029b41d7a3320dfea259da5ef7989eb1041cebfc6dc0afc175419d898bbee23ed8120ca3cef35489eef916e2a118a9da72cde1c8fe434475a6571e9cedd6f39f88c4561565a57f863ed44ace9bc57fe1cf620a3331152b20cc94dee2f52c5fd171254faa487147fca73328afbfd7e9bd4d5aa90df3e883b14ea54925efa2d24461d64aff95d647f45861fdd1271c93c7a198799a9fa4a66f14d8835f3fe40e620ec0bfe2b7a1a83e2f7e1fec5523fa0dc628e387485520a645a8c46db75a70d601cb0fe9f93ca6fd88ea9dce36cfa1d8bace4c5e8f60607bed97696982a6cbf3920d7cd2bfb23919ccc2fb91eccbb50232a39154daca9da4440a49536bdcd0e8750e2e7dab9f73f4d)
(br 116
(pk 7 29 0x2ef2afe379d6591d65af0d875af5f0ff50b2d179d866f7989c867a3f85c54095e4b9f5e631658f48b0591d657aa121acc219eda66bc4d025289c8fba10a68cd07026d3199fe424750ab8e3a6900e408fc0dc278ff03912f60e3382cfba4219fbbe636a6a2bf)
(pk 9 30 0x1c9fe9fb0c663fed7aca7efbdd6f0190c22b78f6a15e87ec36bc86e2f37f22854210326312a90c805f7d9c5f3fcde3639cb0aa943fb5e6f2179b2caa43270279b2f90a6bbe102be7f79f386dc48ea165a29f4ff14c4599a7e4361875bdaf01e93184c1eb2838c48ea121af4664d17a0fd72f516f5dcaef01b34bd6107d12bc86a12ce832f46c4d5f0cc2a9a1535d06032aaa5c5e6d57f6be285544b3845fe399f8e76fd27d91c2ca21571c07ff01e4341c3886c618b4b8d68a20b43b75a5065fd4c29a4e70a2ba6b2c2ba999c2c59611210e3c08cde6ffb2f4a287bf6456f19cfa43574fcaa635facc9b3fca2bed7945555213874fcf67418440f654d5147782d3f43a01335fbcc3313cb03f619d3fd962aa6fbcdae8323876c902b38b24cef0856679fd949871544efccdad28ea68ae4f52ce9f95c7a216961883d4d00ab4b33398c1d599affc0eebac8c25759c35f937179b4b2c6756a84b39ff51552cc86de28aa9c75481ab)))
(br 85
(pk 7 28 0x2aaf83f0655d66210887c3eabb92aac51773b5586525fd3f13907021fe6c4917083125702ffaca7ea733064b3a2c8120c8120cef5833812ce0640221dd1023fcd893554baefcdd2ce5980c74dd2ccb38efd6ad5b962cedd0a4cbbc8b884831fa2ab6f1d4e1229b9c9ab2a11ba6796d4ca7bf2f49c7cc092eb2cb40e0ad36bf495ac6051b)
(br 169
(pk 4 7 0xcd6f052f89e59c3ead)
(br 105
(br 180
(pk 8 30 0x71ceb0cfead7bdab45a427a2c3a9cf34cdf0ba915e3939e81dd66ef6619cdafc7b1bd00ebd35cc372326e865a4fee2bd0bc8b78e9705e0ed109dd1f3759e19a88a97f72bd12e3ebf8104256ec6a29f6f808e6fc06e2668520cff042296e8f50415ff6f593fcae12155f4385340b50ebb99b7a0f99b8c020d6de418095e1217d3e28b5c08dff6dd2f4e4662789cfb00952b24271ab57a4b9fc25bafb10a2ca23f90e1acc19b4fb5864e4c312fb16606e36f0792e37953ee04ee35d9e277cbb37192e8a420ce8a0fd9c1c8cf5b8b55672ecb3cb)
(pk 9 36 0x82de45b4892ef95308b2ca675d6edacb8ab614dc80373958bfa08234021facbb6cb1eb89d154ca7e0ea1ba64de728abe4dc387581d14ee821f1533de3b2d3f5e8444e033087903ba1e3cdc09989907a05671e3bf966148d171078e69d64661d8b9a54f00b2ec37e9bbb6b7b5d65f39b25fc05c500903a28df459a872fe6cbfd278e83339efe5729da5eaf1ca7ba6e950cd4e37df875fd4483678e373e1924c3272c5ba598e34fd4952cf22330e01201f789c148de72fb15355f4ae5f14c1e3332f65c5364589c7da706e35722678a99c8cd3f5fbfaf5f633ec43f9d0895cd5ba8879c6abfbe82f032a54e71d911b6bd4fcfa543b32aed93cafc3f69a96a87c8077db9d060cce4ae1fbfef6733dfc42e2fb4fd7e0a4032495203589664e395e97c779f5ff138ac0302539cefed575b8bb33ba7e331384e8301ace5175bc719e58d6ec48733da1e453710fc577f906bf102bf65aca9ceeff93449662a66cd1539f80e0e1c5bc483cfe4185))
(pk 6 15 0x3feb6d4c556f50b0c6f2fc51bf2d648b7e3357e04b385cae15351de12772b902747c619bffe8255218575f813eaccbdad))))))))
(br 185
(pk 7 27 0x17d7ba4179c159ade331bf0c61f3e58a665c5c1be38fecf39e074e933b9c3f6582b5d00a0966cd396efbce7193dedd5500d4ebbd1775b34bd8127186f79d378280caa40de89c3277204a966acf7a0483d6808c44e67b2fd40ac365f15debcd43e9492d4f13)
(br 151
(pk 9 29 0x7a8bff55639f2af84fd98ac7e67d545feb3ae0e20455077fb9d7ae4402ad4e16ef8292245500c0bde80b8e55e89cbe6b75bf8157fa0c28cb02627add9bc65804677185ea913c3981058e83df66f22c72d4e0177cd4ffe40acd9e65271c5fc74a3b15489e24b8c2f2ccee33d5e874ddc55b05824857e10acc743abd5fa7ef510b78b30d01e57fe1bac0b0471dd9900ecfdd8cadefb57e7720d072cc75d6b176c3f4081ba99caa855db44288b1e721e1a84bfbaa7374dde754bfe9f82c061b5983825bc67c046259dc72886c35eaa8e7564e82bb75e5944cbbbd207729b3b0d4fffad1457e59ffc24a281e776ce436655de9309ffb120e28e2f7b7b482d00932eda6ea158a9cbb8a810fe9ef1c0d209dacb3b827f382738ecf77c4f21eeb3e0d21bbfaf4cf98429dccaed39fff87454e3101b4ab51475894d91dcea767c226b1982ced1f6afc38bd770d0497a12420d560340ec856de149b84dfbfe75a8b2cad65afbfed21faca6ee74391ceed353842577e0d3b45b70dddf08b2e9b3b834fe17044c47fc1cef8ee25d)
(br 127
(br 145
(pk 8 30 0x2a06bb4be5613ea6aa7b2817dab9eecc3206e94d8be330309afbdd154d95e98ff150ad2536156a12e41901ba4ade82a1a156797df6b2e5ebb436397722c247a10f8e036eb55fc40aecff76ccda6bd3d435379f04dd367c5356d0ebd0d5922df6cd45c2454eeb4acaf5365406eac61fa85c06ffd495e8a998ff4db91e7eb5a018c9a57cd376144d09c2af43c06d97119bed3bab44dd236eef78432600b97995ed3058223efb65c36333eab4283c1f5913b4becee08d4ffcbe0fb2aa857de562104455a6f7893fe0b0e05031a7db9b9c5a426ed2c723fc1a549a9b9a42b3e1f568fc0cf1b6008922eb90bb367712d58ab547cf7d241183fdb56d37359aaf46abee2d2cbbecedee9d)
(br 120
(pk 7 27 0x59046cd172d2ed69bfd36770fcbebd3a3303429aad4d206bb4f4f5050cddabdad8336b071abff566a891bb86caa37c89cfad2bd419a409586d28312cebfc425f5e8f79d3e79f58641bb5fc4b591dba47fb52f9cd08f5517f8783aa75feaa5c0a35510fc83d539cf80ceb03e7f3b416ff8e88958649b90af74832be1095fa848edcb8ed1dbf2fc3c0b4420e8e7fc7)
(br 165
(pk 8 31 0x2a660af72ad66bed079546cf2bfdd6e2a1538aa271f3ff645662508ff1ffba4e1b7d8480c83265971ffd63feb48b0ae90a988267e332f850870a54426ee98ebfe1b1883e6e09516925c62cb8b3d53b6fcf5050547c17880d3709c774afc1576d1bb22e53ea8544aa475e1b3caad22bb04afe0441aef12884735a1907c837183df64f2a90349e215d833c03ef6929d39e4e091554845df2cf58841ff7b4f11677bd37371fe889b8791e9846d9a770cbecff10a8932ed9d1c953863a2b45f6bb6d553903a44e39f7a65363b69919bfc721e1d07e9b740d9a648318916e5e6a719869a415ef2981a11827c4af84189d3d86451121462e5ba5f1553fb39860af67462e15b27dbfedd65ced06a2f7e691553b2e0f7db74840b9a2b7766e22f8e54d)
(pk 9 25 0xd35977c7abd5f8febe458abd630c28f814ffd53edbb14700e9116c30b9466a8ae29b059fc2717cad1fab1f4641603e0506aa20fed76c0b640695d29f8845f3a12bf17efbffb3e9f8841d557f59817351715d4832cc54fabf1d519daece8a9d15c876f48eabd9f0683cd3bad32c4fecf853cdc8d556ed9c9fcd52185a202d1fb4dd5f33e214fc5474535eafc7a49536149a2e57e3d2ce2abd5661f6c1e1ab915d335cddc31b353a02140bc4be40d96782564dd0b9aff28894d857deb11102e44ff1de61abc2be10dbffa6e3fc4c9b61232257b96ba929b9a66de123b2e097fa0da85483095f59322419d04a89473e0f3b6fc0ae2c35cf6ea6d373fd65072f9d9b4b7ff6698a97d7eed83dd981b659f3d057483cbe6933595757d991733f02e68331222e8b75009dab9e3d66a7e0d0b10a6e5))))
(br 145
(pk 0 0 0x0)
(br 167
(br 120
(pk 7 24 0x7265ce5672d4e65bd1e92c66d30545a1ba024c8f3123938e77b645e2059cffcfa698355ad564274e1d0f6f25c28a0e770c8b6ba4b052383c7a2990dcef1dda73b1815e394aa7de6d51e83504860f76f3e31)
(br 111
(pk 8 32 0x100883bfdc8f43e0a35cb9f697d87e402b376de66190781bd378dfe39008ffe39d33e80788ff26a38eb3fe043c48150cc36334b76828a6e8599345a0bed7a78e1e6e9b3294213ffcd7643229d33ec678edd1f88b720fdced581117a4d741d7a0f21a7e402278290c1e6f59e50b321719943da4ffa1900fdaee1c633578e358127566509900a689411bfc704c487c3c0bf12049c1a0a63438580a1e07e50bd07932f8a64313bccff7112de824731a0c1cb9d02bdcb8641d1183de3a2aec4f2c8a1dc3768eb3b465d74d137b626fd8d9b0dbacbc0aed00a0b4829bdc4b34b)
(pk 9 29 0xeda2a6984ffbd1d1ebd43f124b9ce6f566521906d76187e7f8ea648a6cc39bd3122ec3a11c7cb04d939cb3804419383acaadda5ec101bdd84d1f094b166260ba0a9e4b59e253d1c41b0d76c626d6964b3961f4578e8398cd6870e442961f0ca9a9b728332dfea78782774bd7d099d1cf944cff5def1c2674175eacab10641261326abaddeb32f895a726539130f766a18523ac3c83b918bd54f6eacb8acc05b1ebe4675913e6b53cfa870f2cd42e2970ff26c483f28c4d75f53c330b87dd6079763e9700821097da68ff4db9116721bbd164e4ab944f963bcb30eeba732cff166419254d9341e631fac87b4e6b32f8e5c5f04a59063d03f2e839ad0e9f87c971ded87f9ce9a1fff6ff9d79a84c2271cd929f5d767da587c48b38704a0c38e4cf789e55663d21cf521d3250b90def562b8719c5795e38a93bd347aa77682ccfd668b8a645b5d785ce7278e42f309287e7fbd4999b2da65624ed65c123613e39f810720fcf1dfe25d98e5fc193f9c959f72e7d422bf51587e3613a705da60b22498d98a61b57549105b30bb3cfb5d7a9c8866c12f1c9a3d0fcc2313fc4fd6d3020ccb3cb0097c65f8d3c804ae282847b415bc816323b5)))
(br 111
(br 109
(pk 8 25 0x1d35f3eff932211515b54094912bd76c9900e94cb8297c164731911ee9499f84fbb0d8fe0eabc3a6a6b892e933190c1d0197414fbe3946253c71748b31aa59643dd04f2ef14ddcebb152a87d2a3f8a8144955ebff396e854bb35b573e7c06bfe1ebb3515036f5ced30d90d845d87894ffb7486031d6d99870ce2c6659ba4fc7563883c4d5a08268c2e85829e85621bffaa5d4ddcfe62cc25964cbb6213184a43798acfdbce7718928baef0f82d53aa27bcc74fa76966e244c241b4a38fe3a7edea50eb65a2ee264af579aa4ba78e99644fa72dfa441af5340a2936db5d5b9c9a2acb4fda43707)
(br 120
(pk 8 28 0x35c3212a6adbcc5332851ade82c3e3587084441a5f76c86026af090fab41b9f6922f0dce61deb2d5b419dc9665d7a7476b183c67ccabd2187c28846b56ed87e610592c6ac6769ff3b8603adb3ecb87ed52f85e9bbc23d3597a1a3314c424b0595875da110f80dd6dd51933cda51302fdb37f0ed8bacc3ecc2182dd3cd92b221d1fdef45a19a65e850d1a80c1773e904b34220a088f8cc0be7db209061f3661d39f5d05622720fbc3a88dbad21decd520a410364602053fcaf3e13e5f8e79a0bfe5676bac8b1d0f6f)
(br 171
(pk 8 37 0x6b067f887e55a513cfa6b3b406ac9643bb1d33e7f8ee50587dad82e440a3f4dc80435aa3369bed3fcadd048884c0dc61790cd6212a99abd390f854cc36d30a9ac144fb4ce423ff09818ca147eade60fc2c1cde8872bb415e124d0dc3e0b35a8de61790dc5ea1506133a098fc1a86ec209394fc3e111090caaf32bcd60b01906611d0ffb64b029c76449638e834fc3e43059acaa0f9d01bcced630cf85ca4b7f80d264e43fbd67c97761c95e5710fca5095baa319fcbce6321955760b01b2de67f92c037693e188b12d9fc376c7a0b79966419fe3b0482bb13090f35c6ebb6e753faeb6c7faf8f40bbd3a598a87bc009afece6b851aeac0c1e6bc138c342cd5cfc0bddac7c7)
(pk 9 32 0x125d8e357862b04eff075d9c70e7824420f20e833fe83bff3e30a69ba5cfeb51c0267c9a274026979df6612582e25950fe187410b0dfcef070b1cf2990ed244eed0aa01edc0930a89459b187f891d99fc36274295b612fb694fc2a68fead961f962ed1d10eac8439e6105bb64b085cf2cf6b66dd4a519c2642f79f44e1904d06c9449539613ad99f41f9cd6cd016599e59ee99f9be354d069da26a5899edb48cb4b63810eac4d4b1210039928a8d59e40a64c30aff8d5340f4b09aade1b1c023192d57283b42513bed3fcfe214fc253412ffe7cab94810f0f95aed0c7f080b3f9e44c9014d109a95a0cdd27c3692aa39022644d22c286d06838e8d2ff828a91627130084d41a18ff0b4fc61c021a213195aed2a99fbb0941f7a0a83d0e2784a5982aecc6966a7ff3e475ec1))))
(pk 0 0 0x0)))))))))),
(br 127
(br 143
(br 165
(pk 8 33 0x3e8f1eec31d0e9ffea0eab1de27922717d1f55dcd0770d950e7ffdb8a073416870fbacfe723339a7b279694bed523a3d8624409547bfefb7703c171d36c8fd740f19dbe059c8cd0e0a19dbe7f844643a7fc67bde9b7fbec72fa22ca272f875dc2a24eda2947aed3da574a982e441947c511e54647b7aabb05e92048f5f6ac6e35637615f9364a6df1b0ccac3c9377f91d07064ab55860913b0c8f1e22cdb0dc976c22ad8854bf94750632992891d33dae16aab8b550ef523dfeb3)
(pk 8 29 0x1e8cbdc5a67a9c4ebb7bda454261392ce1ee2ecd967f526e0481d286714332a89cf75bed5453b8aab0fb7e2ecddc45fb51566b4d3739ca1991d37b20d865d9af765333f91c7e19a6ac9856f8f5c53fc302da19bb4c66fb46e11093523b98337a34d3f5e89c3673d31e3fce50e614f6845e64d23f482af51b9ce523d5ee9b1cca57ab720d7e74e3710e31934e2eeb079cb89d5392981b70529261e95fbd5aee6695c46c6783a1187dba3d13e33929524f76bb672a605670c88cbfd261854d19eff35c3af73bfbc7aca5f4564e359f96e4d09064f73546eb107b5caf597fa0c433de832e8e6e28b86c8333534c3bf1affcb77faf4aa81ca1956774fee60b4d95a373590644680b5d1929763cf5bb5f))
(br 136
(pk 9 30 0x164125f6923c6ccf3bf8639df9df722fd1048a99821124e6259470ffc34519acd2cd6870aaef308cc7a6d885ba159b8f44f6459aa2331ffa66a85e18ff47db9865f1f8cf1fe724bc35e9d1660238fc305b34e6fc61a6fa5b7505afffe2a4fe9bed2a2274b5f916d712d1d34ffb98961b62a72bd8f645ae0d97d58779d10c5162430f9413b482cac4d3ab2dd4ff3252aaecc3b7d7ed5239669687f50aa62216a9f4756eb7c8e13e1bb8620c5f559cd5d5146d8f5075d9ada8ac431f74dfe273577dae9fd7aca313912c25c35bf1096e43abeb7c73e23fc532a71a4b4a1fa1cddada2b5d4d83fa472b35e8cc8e566a14085ce8af57ee7904fab4a839442a6eb45485447b3c4665f059c89c8f2103df1eb0c566711dd54b5e82b5989218eaf466adb5cd6f9bf0fd0e6a32057374b41da6615105264e5d63feb786bd1ff36d2ab472e36e4f68e511f937bb0493896c35b9082496be1d730ef2fb5c977f83)
(br 178
(br 59
(pk 8 28 0x2062e8f22f6ee3539cc1f0843f5f17e3c7f2d21d1488fa63fd247f330e889945a833cf5dc30f905dfc832b353b3a7b76d1f86eb6ba9b50bbee2f7207543fe3d6ee353b06e23d404974787f0c06838f4750ea760c22f3714b0394b372dbffa7ed526b4a9b19186330ce52fea1695a6bd6ea6d036f8475ba3d363340bfdd832731d265db3dc3f5ba9d950ec1d69c4e6316514ce5ff268ec50e46683a2918797cc4d56a0c08e1e0c6e968c85b1688b7cad3d89e3d976514b42d28cc8e65712b94995ee6bab2673d584ee4b222e79c30f92779e1a05156fc5c7670cedf7fc9a8f3765261d08d98b44e6198b4a15c793628c9e627a201e7f2aee9f63c4e9eda565392ce1a6e47711cf7cc31976cc37b81f148b4466834b)
(br 73
(pk 9 33 0x66bcfd5baef9fc3c8db7d906cb865f6b226b10a3c622d61a526b6443efe47accded439644403e531e2de2976c16b9c0ed31298f16dbda045fcfa6cc3c83eadc48f18a1daef37a8f5c581d4e110f7295a94d4e67d9d25245ce477b995ab4b78fcd2524710a0587f691e47bdd064a5ea14f3717fd8606e8f1ee321edd6b7d02adef83ae7ba6a9cc3de97f80a23d6e516917e20b91ff2718a037ad83f43e909296848848e80ea4a1da7d42d478c91e83014b43f239cd647c0a5262e0c78e6b487e52be11dfcf7718927d25c6185cfa7c93986f7f5207743ea059e6240e9130c41faaa80be1ea9c4a97bdd8838a1071462c32a49cc37b911bbf1e3fb5d37d297bc8b71903c5df3d5f47b9ff28e4e717cc32573d23fd2450206fa01f4b2e8b17083a92399704765c51730c81729a19fc7b62685719866cc1f718cea708dd986f734888f1ebb8a5de9177c417f5194b)
(br 66
(pk 8 23 0x330525219d2d6fadc15835d9eee309703c4655a479ba32faf780795e60ccc1dd909eae613effc791e7ff300d7a3d0fd94d67427c1e3d14cd6cd439696f80c221ec7a1cffaee6ccaf703c64193360d2d5bff1f560c5a7745ce536651d4b22f3d917d53dc27c291cf3539f63c31f923e7e25a3c66bb239ee226adbe3547843eb5a3dd1e771d13e1fa7e1ea2e227ab9ad8213bcd481112ef0899efa7b8f55a32ff1f6745a9b1cecadcd5212dd7c9abb17c31ca4dca4b72d0c5f4922968a0d9afb9c7e9)
(pk 9 28 0xad9cda523af5c645992986111c7e97fdc6875f5d954addb9aadf6a9a4cc175691e32721cd94cc0ccd117d28a7394e842d3c46547eeb559e2f9cc28629398efa9765dafe0c2b35d4d94a6ecd76c8eff828c4fa733e78eda3a520c52e53f4387df632ff2cb74c3f5a911c624e0cc538967bb252192bd21ffdbca5be8a319b07c14e6ca2730f35db5f0993107888f2929b7cd315db13bbe731e960510696567f87b6aa2864ca2179b039fe871d0fa7e7ab92583deea232bfce706e207dfed2e61096586966a01851fe0fab41987ba3de6cf78e787943314cc327a220d76738a8e20c737b83b9bc44e330fc4b87350ac7e425b92f06be1dd7c1fbfc3e126a418640f4b07e74cdb229a7e331fee50eb7cb43fe0e248bfcd336f71d6ff65d3f05c629640817275bb90b4b77b94c7bdbe20e28474b14dcc3fdc9cc3f0649e8c78be11109ea96b7c668714ce45f4d1d9e3c7bb0d831d0c61c3e654b6a91dc461a588986b31e2cc7dbe0799983392fc0bfc810cd5b3d3297f))))
(br 94
(br 213
(pk 7 23 0xce786c5f5245f274d7fcfa043291770dc5837f95be33fc3f3a4d35509fd8313aa897144b69e55d896c3d518681c8a5f193312c28e376ca2139a843f698198361b8d42ca6ef109d2efc8acb3632af819c30187cad1b9fdc6971e7fedc25b3c5d3560d6e80a841406e36f929187aa6aa59c9cc61eaf9a6cbe5d1380d37c8b451cedf5d9f7d4f5ad)
(pk 9 32 0x388817f97462bb4a594151433030193b6f935ff239cc19d51389b76ca31454b16f9747394a2c7874e60b33484ea3709645172952d5b0aeef644324b0faf83e3f0ee9af47fb94fc4bbf0c2ff8733496140c5b3a59cd1bfa86d9989a3aee39adcaf48b7ca0cb6733ca556dba731de571e0329638fc4e817a594738ba1d7a0cdfa7e334784626b2b5d171de8738e1823270170cb482a5897293b8e63d943f698cd175e896cb3f10adc0c064ff3ac0eb707af415948eac5642d35fa7e873b81b9cce44ebb0fcbf8316fe0c3bcc1f9909ff9ed04610ab1356fa6dff36cb7d21f1ce3c276146e0305bcfd9a8fa175837f22ce56e3ef5b5429a52ffaa605a5158191c662690aed1431ad1cd6fa445843a729a788073f329ff1e23c31a3da550c52255bfe0c9743e1ce18faffd93a1deb283b5dff7f873863feca2935765222b491ca5947e9097d734e1a0effa6ee62863e0384ba6a38729a875923959983385b35ae9f3cac8f7360c24ee875d9082471df6213fce674c3338997d43aed9e60d073d4b274ba313e7c6e33c873f4b11))
(br 87
(br 206
(pk 8 31 0x96e4e65556c3386700e44680897ba77187488c33dadc25b0bdcc39fb49a83c1473c19474a12d8684733310b88337ba2a92b2e2bb1e86cb36e9dda5834fcf7d127e9625b981f419cd0ed5ff38819674709ae4a2e67bbed5083c613959223404cf65d1750bfedd358e5a9ee1fbfc141ef89474ad2213a4089a7fa591dba0a1885da1f5199ef7b983b7651349714b7d33607a6c8e77607798ccb7c9642ad8536a0a5de93983a96474946b10db8963a729b6933d5d1eac323a585cf53919d24399d35af232e1b3a7259c1ed7593ba6c679aff077bff0729288ba2127ef711f4a527303140a0dab65f6391f40704e5d9a47106ee288f6b3062ac240c192b9f80a5cc21f315bfc7359d201a056fa5d2c10934b2e52c3f41d9a01ab15e5cdb1f2e7ff8f)
(br 174
(pk 0 0 0x0)
(br 192
(pk 8 23 0x5999e8713dee1084267a1d76e37b939a49a61d8bfe4b95be7291586c2268e6b333d95143eb7d0e33f323d17817a8e4c37ba0c7f906fa02dfe9fa0e1f6691d0e77652cd7bc4330cdee72061888f312fe5a200f2852f20973309556fb2a6cff1cd678304e6bfcaf0529453644992de1c323ff065bc074dac842ff8fc064d8f888e8906d23def4e8aa7bb8ccf155fe61b9855c3b7c9a0f9f6ecb126957287b9df30ccff01accc3198ca4dc35da9432d5223a2268e97c47030cc511ce6eb5da05c64d271c9670e12572147d26adf30bb8e4f76ab8adf3fc14994395e80e83a6c8e3a2385c7d210f8cd0645409d7862b1ef368e1670badfce7b4aa25ff51d64f7986f93fd50f639999f462188ce94b)
(pk 8 26 0xf54b19bfe7d0fcff711770220f89029a1f8c8b27d40bae8426b93ad22c1b083301d4475c99e80edd79aef766213b34b2062eeb0e604655225be863c466f1bb1ef3125acc598ebdc7f86c4e0a4b3b3a1c8379a8b4a2cdcb8a872af9ea33b7c19d512c748323c532af2035d8532bd734ab3bfe83994b5cc72175ff0628312276ea0e59a2af22d35b2f0216bdc21099b1063e32899f96545ff1081af4a4b98976fc79c4557d6bac4bd8135d343239dd8070e40bb85b790cf951f29))))
(pk 8 25 0x8f22ebb26b34e2b30fc3e8f5f3494cee1b1290b9ea4e8b88fa4b3349372984ad8f3495c5089a6ee7ab4988746dcc96cd175bead9b375ee5fa0c71e35bb90be72c88239487d0e1122e751b8ad662f9386d3f20cc0e7b91daeb2b14ddfa28c9ea5f0a69031861f3ab130c0e3dc41725c88c77bacebf30540b25718f75500cc38f2fffc7a81938fb1b91e2777690ff8f0f20a06e032b05f541b39bb22b0da5ff79eb8211d7fc38e634e546ee3b134af8be74731f3cd95c93697065dc21d52285d34b38217b8c44de25515a05a5768f5cf7f9d617237d507bca834b))))))
(br 162
(br 143
(br 165
(br 178
(pk 7 33 0x355779a277bc9865ba3384a9ec1722cfe14ec416dc595a5e6e34dc861fe4c3fd723b2c13867a89bdc43822fb68ff26c7e6de701f9b6f875945de6ab23a6e288119449b69edae823e94ccb0b64ccb14acc36d2f840d4893e89f55c645f31a72a1adf8f)
(pk 9 35 0x509f5db052fd961e9ecda1b55f19322c1cfd5410810f099b51bb1ab81ddc131b90cbb7b815e4cb5c83d7e4590ccdd57386c24ef141372fb5db7186df677056bd1b84ad74121825fe0f196ba096df07e6d10e5a4c87d7e827726b7c170c7faed6fa37331473475e1438223e0a775bedb3739fec8bb62b1337024da7bbef9c1ec5e9bed6cdaeedbee8bb31b34047f8a0bc7950bac928766d1b9b467c165930499ce751458e727c66ba29b67b04fd5c6a21e1df3218e312ff081c99fcda9ecf716ddb083f15bfcc28e02499607611321eaea336695937cef1337787e8877c05e66abcd7783db43a7d82494613685d428dc8e4302ef701f03760fc4a61aef5e30d42124c657c0595b0c4f87ebed21f65bcdae8a05a3bed04d7d62cb454dbcc8f7e0a7fbed05075beed8a60fc15de3c41d4fb2c32ef6bec140fb95b61105865aa6455d5defb3af08a6eda6e0f84cd931c975c42776f313b5e43479fe336f))
(br 160
(pk 8 30 0x145366acb5bbb60f150cc4b91cf187cca167726d528a194abb0c9444a32b9d3033451c47f1d6f82615d17d7119daa12dba083ca523865c64321fc75dadf3687dfe6e9b467643bc266e13650d9165287ed721bc711f0d76396524a0b417d09f10990d957647cb10e284db46e9361d9bf0db36517f8982cefa4260fa4d966c25c9a9b56f8ce1b78ed36a90d86d2a30207d0ccdb8d96dd264596cc9bef6a0e71eba82122a5c949b74328084acb73db9eee26d7245bed6986d860268a6f916a16107801c17714536864290da5aaf1d6f9d)
(br 180
(pk 8 28 0xfde3af95ee2bbcf1f5e07bfc4f8443e71b2078580b5fc30fbe39fe8e8383f5d977443265c30651dae40db825eee4f578edb326dfe3359431868e330785b0231de7705b89b5bab8a4137609d790db662fbfdf6116b0cc2628145f0fb2d642545371f87f1f2fa6efb6ab0c877786d14f7716969b5e74470f9eee26d592a4c879b42502311a2da0ee2d21e5af22c1779b2daa1b0742fc73dc8613c30164e6e3dccd149b3dca96dbbbf04bc7165dca916fcdb1e5b9b6df)
(br 190
(pk 9 40 0x64bf3538654c98a9e93285886661f97ca9771549a4319c9269459db678fecbce4704d55f49b3bdba1282ae57d1de87589163326b4bd48744265d6bc2fa65eaf96950a6e474d8ef4547b4a128aa7b19c8b4390c6441c9bfc2f892b79322c66514315097c720563ef3c737828e833861f9fe7747a0e2a33d502f4d8a69bea18128a193902a217187178c8a2c5c83f3fd36994526808cc54536e855dc8a8e7bc64679384a3391516e36a90c77b5f6e6bc77279651138dc4573761f63cc27f87ecd7c87dea0f78ee713a1c81cc313b343f69844550e33afc2bcef7c0992b2c268f6698597698e9bc4faa6ae30d9caec256522daf05c8764c347a048f19d4bc7095aa0bb8c8b5db2d6e876bedf0bf868382ecd5b86c817f87c8b3fa1daa12bd5a5964328c523a375d914bbc443a057c61d14d23afd95969b0fcff5bef1c4c55768f6d032be1370cff7283a3717db5c6053dfa6d2bf4d9d1de4d85b88f573af17ddcc33fbc746e8a662f91f5576f7)
(pk 8 30 0x1bd73fb8c323bd04c36d0a43b9c779a87d7d76e44eedbc213512a05d91eeb751e2439740b33098bafa3f9364c66d2a29b8bb141d2ba2a7d5f21dee9b450fb58c25f78eb75d87d1c615d9548e193582de3adf71591775e65199f43eb2d7865c51b9ee6b046d3f6053583c55fe0e851aabeda47770ca1f238ba8b45c8da167fb2d76d578e137bb4b5efb598384cc7b66c8e7f8cd0917d9adf814167b94c2b1e154dd91416bc365f76c162655e29872560e8f5baecff596a865968178eb7c666b2df1f6f)))))
(br 115
(br 97
(pk 9 27 0x27b1ed5b0f81ed6a8bdaef8c24971b7403d233c9b2cd4ff4b2a45ca3d65aa033574c2485548063f07e8b05c45bf82540dd88bb7c3fa5b2b55c68f33c4e3d9c6bbd200e049d087595e6556ba773505408063fa2479fe549975e0b155fe67bcc3f54889a3e8455457c12d03ce094175bf52224ac81f791655019efb116705227204989796e3102124db12e335f42052e2315f0dc12060fb08bda6b22ea415e77bc4e64a5519c06458999ecb51dd00cada8bc77c33c5f44ece9ed0ddfe2cf76b27bc4f05b54955fc130273e5e20b3aa45eb107bca0522d610447dbae31d187cf5c33d1eedbcc2e35e3c7ed745d351fea2248f6f2bc22512ff38adee654588705b3c6db8d9108b54e8a981093bac9fdc6f7b9c8b26092b6bc2263696ab2ac9bc6c8f4087b0883f3fc3d89c39ce8b7137a583a4f22edf19e1203717bd96248be4584b9cde23d112dd90995e6555de2ad758a752bd0e26589d8a5f812a93a273fdf63bdc80b9db21d1f150e87eef0f73ad435d50dadb838cf116e8eb8dbca38f7c17c0e599565477433b5cbf3dc6274ea67f99440b9d35fcc4e5d204ee6b798e74c72ff214d)
(br 112
(pk 7 22 0x2f94224b8c091cfe1edaeeb3d516e705c81efa3fd5a4fe1b35138b4177195e8723b9f545610aff8e5119f962d6b97c1759c5f3ada48eb7d2d8c0951d1f072a5eaa12a916511bea4d5977d81b491e4ef7b8d964c6bdfcb3bdc8271e5b54f77bc4dce4f05)
(br 87
(pk 8 21 0x8e3f10ab667b4a6a4d1ae65477f916e447d2a2d537837146ff1cbf0e82f15947bf388b3dc840f1ee6f61108b4ac16a91721dd708b739cf0f7f1c1480a5fe6b873ea0bf3ebc550eb5fc71faf8ef6f836062583deea8427032a6c4a1568a6797dece459252c567265606b7def73b546733c0539552125f9e7b8ae285714a9cb3659378a683b2ee740b2b5739e71bfc2c6a440dae4cf79ef408bd0438fbbc659b12752045eb15294429efca40b2eb877a06fc27147b3ccd7cabf1e0daa48e052e34f623937d9daa1787b5be7ba2f1)
(br 92
(pk 8 21 0x3fde386ce3ce4aa0308bcb2c87a1ccbd578e25bd6df35ebe78f45d673bddae47b5ed72b01aa545426201b5fde35f52d723c0ce60824960b4ddd2c55217a09039b3c884062b1ec17c7b9d4499ce415f5be26e2a26f0fc9ad46cef1d140308d1eb12a49c2c77533812af1b627e3743a75e702b4acb51bedf092129a5bfc7cc0984e099e562e56f92daf7126f2cdd0f744bf2ffb3bce88928392d15aa2a40e267dd8b5d3a83f8dca14e789797ce34e6cbfa4ada7b37b4a2bc70b85ff518a94f1c9a2feeadf7b82d131fb2ef56bb88e42d82de3b19d)
(pk 8 30 0xe7ce7c245a64d6587c636f2582e2a8de49288f5b2de0a3db22258f896b3952be8b1e352bbf710fc459cfae67afcf705c490f627a29ce62127ada4b9f02dd09812481b828ba05d31e0961c8e29728875f23a8e94aa78e8b2040c8f73b18e9e3a047e25d08762d4915027ac06083f0c5d65565cde5f8ff788102f1e9647517bd172c0acb09322ee8a0b02e75347bf136ccb7adbe2591c0f239ee1f308e9a8f65f69596e2ff17c7be04844b630c79c06e3f5f9eb4231e58e9162fbdcd5c48e7159d163700f3663cc6b9e25af9d675d8b7af2511fc0902a3ba3763c4f13bd9e095273a5df97e0323f5d6710a6041364c68389e3acb8d6fcac14fcf39d161d8a1272d6f93)))))
(br 101
(pk 9 28 0x2cefad55db29307b4d863d4fee68b5eff3187d650c938f0e56711bd171ad6bd76f3590fb78dfa43fdf90d76d24d6aacb0d370c9dc8e661cd1813d9cefe384edf0d36f6bdc44a887c6314cbf69463df69bb2e458e83d5a0a370cb8ccf5da2bc75be6f690f8cc6c198b3afc67972824c86bb201c36d35be81459b3c76ab4adda61b23b8d76a2210863761a056fb5e8bce510b833026345373fc5365dea4771862b38cf27595fc7a7b35f42198fb888b6341374e4b389b051e2ce3bce2cefe395f93eca4c0306e2944cdaf7159131103b445e2713d042ea47ee85c1f8e4cc8ea17584f1e6365ccaded7afdc5ceb38626c4f31412ab2ef373a048077aa3cfae36f8a24775a85ece27c48659dce8fbb4b1163791e273191c0c0ce1dbe24b29f5eaeb50a5b8d05a4818dc43b778e6726e2399976b7d2da5648bc4c66e930eec7ce13e33b9d64a8970a48b9487b6c4b19bd41e739309db84eed047faee04cb15c9e3a89449b52d)
(br 87
(br 171
(br 165
(pk 8 26 0xca47e73ceb04b39fea6913b3b39ee7815d96702e0931970c6f9ecf140371f07bb2bb092ceecdcf970989ef5695946cd76436b9676bde639e4b393b1a1016f672661e55da299ac42f266ce9d48b77ca9a12a74a12b5ccf5d9677bdcf3632e199c728aa522a237c8f6a7d62f67405a533c674784e0a844f5d94a1290de659d1464c30b881d1577a4f30929fc3b7c8a59d8606eecd36eb198ce0bb9d6fa894bba2ca09676527c45150e55939d6716729826a427e927)
(pk 8 29 0x3fc8a9a2c6c8e95386d2b72f9647dded73934cf2ce391541d52b259d15a406cd334227d5b864aa7decea901b930d256107b0b20f1480e9a24f67bfca824d762c5446dadd15f28b5252853035bbbed289c3667bd5867ab25690fc09450c2579898f0068a25f62abd10af245bbc26e4729abb3fc661f6eb9e6c45a95e4b3a8b9c9be3817e1b03b5d7683c4c33382e1e3c5dd6569086f87474a45e2ef68370721bd0a3cf5299d987c5373b5ce59a7f82cd987646603de554b76c5ef6d9b22e233cdd3b44a9e73255e4a9827d265d23c838b2ff3674dadc4e8f0374eae33e99e1f5d96778e247fa3c841ec9e40f3930ba130b4780ca52ce12b889fa504c06251e0b94ad21486f309c5190269f6b8a69b095e682035dadedf))
(br 206
(pk 9 30 0x1ea2bbd0204dac1c26540629999adf6d20b4387df686cc310126b97bbfc72ee19d901e4d595dadc5436e7038f1c4cf70b43908310f5da05423f3c866b6194484242180e07b032ad207aee283ddbe391f1c87b2e9866705de3855eeacb20fcd855ee1b45b78eb7c1344ca6d9970d9feaca256421513d31e08e6794322ea02d2b21990ebc4d930584c29d09853a2d7a03a289ed7247cbbc72643f1c878573642d2b7c77b5c8dbed610f2a386a93b954e5ce12bcd62816aa7b15204b7cc49acbbac143d9af663c2ecd91f0119e86dd508ae286221e1a2b5e0a47bfd0ee74f6a159cad2332c9c987620a0f10adf23e2962392075403b107ba97be896281b20872a4a58c519e27b5e6c678ff3c9366b82d13a0ec0f39521ef48c357790e875d786b105fef20748a84628ae74291928ee93228570d1c0584a656f8843f3b829fe298cc8ed7bdc196b83345779f44f05daf19af22122369295ceb7c25bb4b28b344dc318781c2498644239cbbed0d897656ff1)
(br 178
(pk 8 26 0x1f1f9348ef1dba7f8bf4421b7c4be26b09db6c883fbd1383e40a9f2cecb82934072fb887b5e6199b29a55e84c3c9bd7bd56ef1c16896ac9b227b85b36473312d65af78eb7e849a23885e38a624a2407bd095bb5e4d618534ab2121d0f6187c15fe10bc23bd9118952d5f1c4e1f33c3f6509fb38ce0b842f73fc8ad44b4d095fcd27b30c54bfc9a1e46db745e89811671941261f80ecb995470383ebbcb433a188fe63fc66f709b96284c96740ca5d90983d023a1f16a2cdb900a5915487e4d2c8a56232c8c9363e09517bdc83e679b70240c16badc250c54a20e4cff65d42b77db867d84aca9394ca8665f312edf12447e5f1def535a92cba6c1fa65f6adf565480f489683b2315e39144cadf35a004bef78f)
(br 174
(pk 0 0 0x0)
(br 192
(pk 8 33 0x32b38424f82dfe09334d9dc3e8704f28cc4229a754d87d0e0b677578473313bf04a6833726113e1b5be4747879ac0365b20f68b6ca210fa1d6fb5c0627ef4ca1186626d7046b6c6733d0216e3d9327516682cef048cc8f3bdaf838eb72339ac8ebd09895fb5eb779a0e0bb4be8bd23b9695941d7e4d5befb5147397e22b05b9c9298544ee876bc42b2744d0901bccee1f4d95864334dbdc171dee2bd71a0ed7aed1e2dc98231de030fc62c3695c5e6333b87c175e432e3d778ed55bed2b214849a1f82afcc950759739dc33c4b95e50120755d6b7de6e31984a1985daf23c9a12f31909dd8e5ceb38ca433647e932967695ced5a123d0c1928c7b5ebb374c62987c44509a28e0924a8f01a2b03b5e0b3b9348b5750490a1c0a743ef74b)
(pk 8 25 0x17cbacd07d029625df99b7a04a6b90e57d842ea396fdcf02e312591cc2f55bfba5bf426e8bb1431043e3aa4ba9b3ce2adf13e3c31030257c477f87c9ae7e247b4a1dcd5e958a6a10fd0ee7ca6ba65028f10aec15971eccf204bf648f494ca813378e205e3d124a67de41095d178ebbf670cf47e57bdc63a3929827c7b73751e458a6766e27d0189ccf7b3916eb72f924ab7820eb36e3e056f829fef67191dd0e3378e4d3fc1eca6f673587485bab7c266c72f6747a6c5343997b2496fc2fabbd0cf653ff5d02a9479af792894c1dd70a39e75cf78c952752c6b8f762f1e9f0e5024b1edbacb9fe393333c9d5baf6778ebcbea3d7a3e2a45e3eebbc713c157a3135f2a755e79cb7202b758afc7b5e4ee82190bca1e27aeab9c577a0193eb393))))))
(br 171
(br 112
(pk 5 17 0x49376654885141097c9afa3c9af799ee75bb9120bc09a911bc72942521adf)
(br 92
(pk 6 30 0x18c4b4171d5b2f903af537c9cf199a9f536258f9c84feb80c7b7b3b9c831e4cc3129378dc4e51f1d6ead04c529486f3)
(br 59
(pk 9 29 0xa38619b9c743e0f6366c365e0459c0e664038fa6e034b2c43a614b4292f8a6e4d582b7097a506e6efb3825893d4d9a08240c1f7302098ab78f1ce96bf9b036696756e05f6c293024ea2c4e710b896eb59de6339c50d5a39cff125e640e275fb75d6b235d4d5b99a070cdda14d9541128bad7e6ea8d89929452cb1b722cb18ae4996e392638e8b5212a8fa952a2530841b30b1ef54b13388a45acafd372597d34cf2ab545319d0c2df0dc88577824a6d7d6e507c1fe7f1c099d19a8432729b56eb876283224d545f313b29e3f39e633838778826df3c74104acab5023e33fcdc4130704f396d82c8426828a8121a5be9aa46f07514510b504dae80ed786c3a144516c8aad07b13d179e51fe4256a2b88849e74c5799daa69dbe3fdad372db05eafe7145fed3767905cd61e4c956fa03999cf64133a9badb5be4b1981766ef085cfe39a71e0455e1b4370904584e514d63f865d)
(br 73
(pk 8 33 0x58adf150f2528badd16f9d192c79c1e1b698a69b7a8b101baa825cefa548292c492ca4cb12e81926cf816918674e35314c34512966f225b18618a8b2dfd782e176b44d6af985d0edbeca29af2ef897c536f322d5bae0e8170b0eb56914d36b122cbad530f2bcc2ed6a3725850984db86572116982e6b0186f0d6712cd7174c71e47e1a372ce6bc2b54cf2aa181b59c320ba2da6c864e6eb0c9a4b7a91659d6ed5338ddb7da41713adcb3affc7)
(pk 9 31 0xe2722df0dce4941ee2210061cf71c32aadc5be1ebd12cf9473e1c551e225ea05a94ddce8dc2f592b7aebc8849903bcd042569457d13565aa8a323756396b4a973f8e2cbedbe22c652ce4d648fd56bd1b84af356892986361826df2a1b4d95e0b5f99432e7717209395f9c44345a5f457b22090b10e5c5bee76902efc998663e20678e5c25b23d68a2c7d8a334984f0d6fa298ccd2c26a2b4a59d025522ea98f2a6c326b827889607ba971198945c36922ccd7115d534a079ce2391282d76a4c09cb5af1e0e0b8a38667134b11baef8df694d3622115ad13daa54c51fe037729626fb396e67ca6b0cbc74333445caad6bd6fb88848b133544f9d49065cecae2fa2421b2892c4e82e218c8fbf233edf0ef113e08d1b85a08d5524444c8467d5e57a332ba27d916d9eb87de76ab2991d710b52e8321ab0227b9cf55503705f86458652daeb735d864e7a370bd6e2abe858266c8292a29319c36431f)))))
(pk 9 27 0xe40a57449ba587c8523ea282b2b92607ef6ecb3aa12a2317aaf486f309ab6ba4756f5576b75be9ede3ab5974569c79c4e28b7b8cc5de838b4cd762ce3f05dc4a30269ab5be65d79fe39b2f1c36c7c59271e3b71e597f91cf74dca23f05414510b5e9639453b8603eaf4c3f1dc9adb1388126c35bb75c61f600baddb78ead454dc17698aeb71e64729eebe23c7d1d5f263bc22128ceca088cb481e7fadf355527fab586192b69adf8f1209857222e5f305daf075c87fd6e9bd564261ef1daf14d6f9683ecac62f49acaf3218569b5e1fbed7b87d673f35aac303c0c9b8bbe17579c0ae784a9ec32fb4a9dd22c1417696bc8af74b09f0270cfafb43663179721b577e0a1db7f8293464dd27c42512fcc4b711330aec258a1efba63595e8a6bb5fb8e982a1fa2a5ebcd7b4d36fb51b9f5ceb70f6298c4f50a1712dc7480f938f6195bed0d98c692737027100c9d697fe38f75fb884ab7b7fee845d))))))
(br 167
(br 146
(br 171
(pk 8 22 0xbe57a6c6b0db53ec2d75615b0de9ded333fcd7fb3767b49ac8f33d3d473861ecade3b5448e498ad6630acb587f34d979b0c0b68272bc345549747c89986d52112091e8baacff15d96ac353a6c4958ac846722dc64093ab453e4e29ae88d0115b87baf1d66b64084caedf569b78821b31b8245336dd976f577c1e33c984e9de3b5dc57aad46eb382642c8bed1bbc27f8161e4b7d)
(pk 9 26 0x4d5356c62c19119feb7c5d1384c1e67bde82cb78ed526c6683f8c80735b549ee896278633997b7ca78f3feb3566bbc75389d87e671d68cb61a9d58cc6227d911745af08ef2594afa03e3d4ee72cc9896362ab91744efebd69bd4668dcd4564b619caf5a6332103cce53beb2e0460edf6195a377a96f98a845ae37113ab6cb48c329f076f86c53697123ab5144b5f1fe6c2726e9c987fdbe4f3e44b9fc384df425a2b5471f2c36211219efe4b9f55a35b8e81598243621124f4d730d2ce4fa08fcc0b10c3ab2b44e37fb17ceb45d96d56ea4d5a8dd67024fa4ce6c1ac8ce5288a2583fb46e6a65d3dd9ba10897f7fbbed75490a6360ef315cf16b553f0dfa8964fb9e4f3446090b67984678e6bb1eac7188bf34b45713d1bafed60f63cdb1fc852c21b6998dce9b287cf48fe9b6a05c599ff67bb69629bc78738c698f76d37bac373931c74d89662258d81e6779b55a69bee30239d1e8735e189ace38e214894b10b4a9df66a27766ebce376d))
(br 112
(pk 5 22 0x1c5aadf6904908236b8f51bb5e474512e8dd2c4f5384df46df1c2152b0673169ee43)
(br 134
(br 166
(pk 8 23 0x34897f52dd861cb8f1865e793099e7c08dbaa368bef3fc70f426c36d4d8cd9b79f146d1b5abeaf704fec07ebc81d52da7bbed6a8856e194585a7fa1856ff8f427178ce3bbc561199e81656f36b2a1daeff4535379ee2bf1c264dc5219b43f838f46fe23ff061e7932d15884de6dd21a84352824daeca7b916098b82ed7b069ed848a191b0644f0c26e636a1c3f669172679efb1cbdcd70f09e51550ce6befe2ab9d8356ce6435b9bdea198046f389be01ad)
(br 174
(pk 7 21 0x81a9128726d15b454934da2f252dcdfc4874091cf43cf37897a8cf959713939e4b8e7009648e635bb5d0597402d29b20183be8c24d8d6de4ce6c3402325ca63568dc5f310e797cc0db7d6843832a4bef7)
(pk 9 29 0xbf3619abe1eff90d4fb5e66bfc7f86f8ab159f75d11ca621a060e36b18f3ef479e662bb22cb68fe1f833c76f0da0f4d93c8a6bd2baad9a13edebbd9123b4c669f9088f71567d458043fd3fca4525f0f8f5c6bd05ec303c2714dbc653faa3fc109a5ab59558f1dce9fb5eda5a25d91b5830dae3b2a0bec49570278e8633084adaa8b008ff7fc561e4bf31b4ca8b932590de6f3e1ce6258ffb5e1e2987eb2839c7364760da5717f3c7c333d1badc4e7f986078af7f8bed7e57f096ff3661e943bdc73ad2c87fb3c4d87b8eca0ccea7dee92dfd1b930997ccc81a97fd914ead24d4f954b2fafb7bc170cf276ead4f6bcd623f89e523d0c73e5d78864e13e346e4b6f04f90a1c7f2a87dc48b2bd4fb48feb15742aeef1bfe3ffbc3133d6349a930cce36c71c4e7f18a2e446f6bf28122fb142fe6ee1903a7b29fd28130fbe596f4d91c2e6bd92b689beffb756e0efb7618fe328b89ccf8156c409cb8b8f6499172ac4d7aa5b4b133826f1d5add15174eab16478d1b9364b4379e39a3dce6bc3ff295e1955aa8a2b8f6d1b5bd6e459b1ff888f61b5ef92abfc0995f4322f87eb4670089)))
(br 154
(br 87
(pk 9 31 0x3912fb10b4a287c12166ba73c891712a61b3fc67a181ea5739d1bc424525d6589cc322bdc26333fedd4e2c58624ba17425a8f72dc99eb4a04c5298fb7b908ff2f9625dd7153cb32f8e51c7457161b2de389f746fb7c04e46b702329bdc76d0dead937a8ef10b8a013fc1d0bd729453416e90d02cbb2de38a9b691ec8170d875feb28f65b99ff1379412de1971c4e814b05d259cf176f5eb486c5f131091d524b0f82ee38a0952a084dcc13961304c539b5d8652ee813150c35932735c75ee41176df39de382d36d25289b292e821f456d1c8d62412965289c8633a3d96f1c4b6d8109a6c4e61a9f2b2e80acb4a7325c6f0baa42e9efe38df6f95302806b6c238e8a6eeb90dc4f712cd99ff0cbd5c59e097192e0b90c324fa084f9da46761b2c3b6f997e387f85db4ca6d804d4c44b12c6f6d1b56c6ac5d20964a9f87c3b5d44b731b5fe36f19364e399090c5fe281f3)
(pk 9 27 0x29c651712268a25f6a6e310fbed36bd109d1c736b5f48168f528f427c445c983dcc0bcb8de8abe509cc6c8f39a2a6d62b75bef1c32efa0f99c43a5d33c6da1964cf6be50bd08c86a907b55d99d3fc62696d52479e36271e7e57b85d0ef8f022199873643ecb90c27d360b6b89ccffb237211bca6093987dfcf6d982d8f49e467046298ccbe27d4fea9e621238cd1b9c97dae679b681654b13f785fff30590df61b6045d13711b72278fce27588d526b7190c48d4844f1a9e64feb4e3009e7b9dcf23139db48e37a5897a517198910937731b5ee36ab5fe7d8b157dbaa4624c7bb893e50ce53ee3a010c9e78f3fecd69fa046fad88b3165bcd6f8e6c94f0e5c83b526e666b8cc8e21f1c8637d6d91e78cc6bcba017d8f9910bf915b8653765c987e37e9bed64265bcda1636b98d6ff0dade423fce5ee398f9dc3))
(br 165
(pk 0 0 0x0)
(br 166
(br 171
(pk 8 32 0x94f2213cf368af71c5d1b934dda6fb273d0714c3cbfe0fbedff5bf7787d5912d74ddaa1e443f2334d6838984635dbe8b884fa24a3fc4bd07f3432cbb5e83aef2fbfe1b69f8e7f8362158013fd1724ad305cda7a02eda1f33cc2b7de382f78f9a79e4ca0e9b078cf23d71ab408b74086504c3f95645b88f666eaac46687bf8b79ed76cc2be217dac83f7a8b933fcfb5e3adf549aec05a5aa66bfc6b0f716bc4a370b1361f0b2f6df41ce41f02ea90b05b357d11b858f5c43298072245e6721f6bdfe0dffc7d1089273cba0d63e4cff9779c2a6b5ebe3a1917021525859a16243d8a6a6d73bff943578ea49b67f683c99ced665ef6b499629e385b0c880f64176f91bb2f16a9cfc66683daeb4acb55c6210db5e7a13ad219860f14c42d76a9aaca6e9b0fb2edb91)
(br 177
(pk 8 22 0x1af1e3898279bc797a719edad535914a5e7149a7174e36d0b9f7a439a773848c824dda78b8b7566e8922c3613f1daa78f9acabd21bcf1ae0b267316b9c56da2eb293765369ea043c6d45804266532ab79e315684cf3f8a284cd560069c8a5a2eaa500be991657d899e3a1c381fe19584b340b0f76d7ad31e7fd9ff61f13fd15ee7ff89253e9f7975ba6d0f145d33729fe3fcac986427ce3fc1ee47385206f5e6b457daef32ab6d22fa4396d804679e3ab7179e0efcb8e41e16394940bf145cfb71d205de8878bbfcdaf77f)
(pk 9 29 0x7d9082d1b953262a77a4de785b5ecb739251e7c5c7f210fffb871e7e45a63faf4f3ec87bb9c851b9e79168a73e969b22da5e8fcd87f9648514164c8ba2c2794d7d74f3c3c35b8d647a08d0ec88db450f0fa7b5eb081e7382d1b8495ecbf6e67d99ae72145b39cdcc0e453ff8da9f6ad1e7e9431b47fd6c027189b19fc928ef26a126d847f908ff5745acae215ff6e70fd16d9553376ba5bf9613f1d14275a137322bcf42969319aa017d20387f6d699b78e6145c1e79e8ad748b2198cd35a360849b1093616adce494600bfc8914f6a3722cf3d151724a3e3510d92ddccda3ff2cb7d75db2615bc77f4ddeaa1402cb169e7b5d19294ad432b46c56c79700f10de9cc36805fe4ddb5ea0b9e7bc73dcd5148663d501fc0756a6e3693690bc2486caf940265098735d2a61640226c2ff31b2cf3f0c0583c62555b885aeb8e6d963fd65ff3dc8779e36cb45302d3fc5d653ea0d24428a811894a29cdb2d84d4e62dc838ef5910cdb2df231267bbfe0f1b6acc62049d694f868521243b8ce6a487dff22d9cf2a8db644c6da7a8da0121b9)))
(pk 9 26 0xac5495226056fa9d14b74a7f884d91ca2dc9cf6917cc7ca0442f1c8b073077fdbe2bcd6f8965c6b561b613c75f18877abaa9f3595bdd830b726f3dcc19f949e58ca1b79ecb09470e498ff8528254d14177122af8c5b48a331b5e7a41cc42ff4db49b55ac9308e5645bcf13c64621b55e0c3cf56b236ee8c432b71250a37272cab456ff936fe3103640c8946ef3d96b77988bcad741694507eb47fac9084950ddea3bddf6ba210d8cd428acb6a892bf1c37abcb8251ccd6309af84d64bee6c18c5f4696d18b898d5a738042b198ac9e5d6e3c77fd589b949145c6680e1f6abfe26629c6df3ffe38c3b664fdfe24127d109aecab5bc1ff86ee2d75bc7b9af082e870c9ffcbbcc3f239b436f3c07c995b786d5a10b68c748ff36845b6b8f7c67963fd6fbd46619692df6d804696d1373049e7af8b75f19953944e2ff9885427fbdd83c3)))))))
(br 112
(br 145
(br 146
(pk 8 27 0x7fb5eca6e83b7b067d0fc8ed301af4667300edf2c87d8c6d8f2df0f2db2d026c9f5ac26130f5e9c844d4490493e699b020cab997378926b39a373ea1cd59a8f25c51a97dee36e589d537c4b899299626491cd2ef9408446733c1b0323ce64ed75e9ee25dbe7dfb2c86d7f6f69a0536248ccbe69a2ea9524c39b0bfcc3b716d9275c1282ea9272b611191a4986c4e1925c6cc2531ac95fe4331fd7dee25865c4da575b9f2ff60edf21)
(pk 9 33 0x34a0cdbe2123a6c0ba3cf572c8a85049b210424e531fe8ecb7b3bf8ffad9970208e0da6d21c96fab4140a6ed376671c7b05cccae0a1989da41ee64df0cc86289625dbe672db13b48f4aec18cd49058703ef473198456fb181ed4ebd0fc9a04c671ddf50ab6fb7105c3657cd0ccff7dbdc3fc988444537392ef0bfe87093313817805148ef550b4c0890b5c4933dc5ce1b72085fe047f8e485b57a19b18922679659d266adf0a085b5a42700af833cb91c77a297ce4b40ca0e47058a33b347fdbeae3f8be428a19ab8ae32820a637bb50f86d0fadf65b4a28edb087ebe965709e4208d6c190466d8498dd7a08b54d0636d7c908b41e79e805370fc2699e42b2470467d6598d5d7afb46e8f0fb582ddf6e5a69a24722286e4f26b5932d2d1ed77caef02772d36a812f908d4f4123d2b82ecf7fcd339567d0fa376f))
(br 124
(pk 8 32 0x1279f8625af8b583273c88cc68f19f34db454e27985d651fb5081e579ea2497b235d440c975389cbe4cb701fc9afce0189bec5ac8b9c66433fa8e58da717d6b09f8e152870cbee776633899864f0af35e79b4c2271ffecd64ba0bdc7dbdc228f78ecb35a88c8ac4b2a2d0ef2712fec226b4df13e1c65b6865446ccf0ef1687f4b4fd5b0519af4e6a26f02edaa7659f2a7659311dac4857898729d8ca76ba1d440cfb11096032a894798c5a332f82be57a19b379)
(br 103
(pk 9 28 0x7f28b3d7925d360dab98cf3c56bc9fd5b30a6cbede8f2896a8409c85a707e39368f03659431459577a89233393fd44c29b2fb068f50ab6d31bb5c9cf2ad6cd0e3d35168fa495b9afc42f50848fa396aeb09046f2aa5b955846ba51aaa6ad82ff9691fc9cf4024e0b5f4cf43ae7c115cdeff92d1e351279f1b84b8f22311e3221668cc88c4ab68760c679201cd45a16a3dfe0bc4787dae966b908e3af843c55b2a1087b8a55562f93f0f5e98caf46e613556cde452107bcd15d585500e8040f6b90642ae488d4267954968dc9c6f66b5cbe4461be7207b4d64f69689de7d488f509e3fc9bea488dba9ae81ca19be325bc9abd6fb7b3bbe15222a1695fc88d37dc5ae32a23d41285548249032604e4d2d96573257bc975be8ae7218aa0b5c216a33a68a956cd4a44133fb49fe3d823ae0f6d7e72bc84a94d158fe5157aacb05dd633b4bbe066baf8cf3d169ceb249152f7908e437ae4d35c0da6e79ae4b5511e42117382341d649a3d1695425acadf10240d79029168ce72804975bed2820b892cb77ccf2ab9cd6e2e389a05dd67f1303fb30cc3712ad6dd6f1dea4e3acfe4bb4a6c16caa55ebaf6d)
(pk 9 35 0xe2a2199ed7d9fed7a1c66450907edf478ce5becf3dd2cd7b69f2de632ef4384b35f25714d1e423884e69002852a13fce666b1b4a6d1e6d3787d49111bc4b0cbdcfa9b413fdea4de88ce3f93bc728e938dbe139ee11ecc4f7169c7bc7b2ca97d9c72a64730f5e9f8e3a5b6818213bc33be845ac39a885a1590a7e73259bcae24af119c7ad1679acf72a0a6b19aa4c661169bd1e7314c1766bac1bbbe19865c6dc4f690b7c700e0a9ce2fa0cdeaf73cf50a9d1efb3e9bc962d2fcd82f91d5f10294786d361912628ac5a1bcb431bc4ee28a1ce189e8914b43e633dda84d897c4e26ada82d236e591ce5584be2e39aca98ad9c70795c8e2916d1b4850536335e8640c1b2d7c857a49ce2cbd78950f641c82403cb3953b68079a190079b457a07ebde3ab0ffc41ed2bbed2aea8521b6baa2f1c3ec895df6e62382fe2bd0ded258924210b5812470792eace6bd4dc3e9f806426ce6bc19458cf7198b2d66c4a5f43abc12a29a8dd7913))))
(br 172
(br 97
(br 171
(br 166
(pk 8 24 0x71573355adb03f3c2ef1c3c87b1b6992bf4c73aba6eda2ba59c526a565746d92de389f66133cea27a225f15dc8ae6aed97cac4c7b2907b2245c636df69254dc9e43c8f4be1b05c11cd6b3fc73932aec0e94bb31b64f26aa9513ef4c1ed588a674cbe6d597252795b6a936771a5236dd9e5c94b349680eed85cc0e266d2655e0f4456de44e4fb7f84c9971bedaeef0ed916f2f09136adb1e88823f69abc7588cfb4c9a63666f18db322d613727f8928adf71b6cdd992939dde39cdc56af14735fe26b5823e39b4cd2676cd36b651b6d7bec25e391484ecc5c7fb9152e6d31b6cb9fe122e9ac6b6ce45f29595d9605db41230bfdc84c7bf239511adfed7c0817f1d3216089fc32fb092dd1769e5594095c45d5cace64c87b7c71cedf36944da173903)
(br 146
(pk 7 25 0x120ba7e6b6d1b5cefe56e222ca4f494db929d2097f981dce7388a7e7fb35cc26b6965ccff66a58fff226a7e7fbb3f3152a7949f57ce3961adc5175a0c8e6527f93198c0e1135aef7389b6865df71b7c57022bfc7153a64d354fcfe4b2fbc2126b76cd71381668ccffa20ff13292fbc7511cd5a6e59cd27)
(pk 9 30 0x30d18b63d588d24466ed9ce36ad4dc279db091595a2b2adcd04fcd785a6e7b7c09a2e43355d18f34c6702157f8ca7bf629cf9f9a452f0abc5927ca45715e6b587cfb27f84fa729552fe79f56d90d02fb25d751f3c645cc363378422d77341b729b8c273d37d99a9647a1855ad02928576ad30d74c279aa92979df62bb5bccace7b7568567f05c5d56a0154b9f359125d115ee5161fe5d5de66932cabd964347f8e09599f82c22c4408b6bec7a0b3fc67292943b385b35f67f9624f69adf281ec9a2fa454ca5667b41cbe7aa729b664f32b51cf34cbc46a1735c53be1ffb345f9994db962524f432c9d6f9e65fe7b8d69e76f839fd9b47b94ff588c54e4d60b35a205c082767c74d116c7844d136e5058ab8a422bbdf6b1181602eefa269844495efb561345d1e7ad6846c977ac8498ce5f61e487c4bbca2ac249e09b98004e51e76627ddeae479954a516d5b89bf9e7a65810995de6f913ac466d7f9644c4fb7c59263fe6a04af0d9c7f1c0c9481657d9159981661724fcf4d60882caf7840cd32b6af1c2a24db135372bbb6579c9f59ab11b229f9acd3120b5f)))
(br 189
(br 151
(pk 7 30 0x1b4a96d2b872bacc673589c171e8574e8f5cd4e05ca8ff9a8b8daaf3b83fd6dcdba87031b4ba191b7484fe383f0e67414a1ba1c327236a4a2a1edc6dd1e8dbaea6ef7658b3391b72865a4ee032bdc6046db7ca25159917b7c67bdc17abcee517313d2ca2655de7487b6cee655790f6236990f3f0feaed653950ebde7a4244ba1d73e700ccc2eb4d9)
(br 96
(pk 7 17 0x17c1717dcc8b9efa443745c14bfb2c5f811ee8f9b8f9f6f8528abe7a586bae9a1897df42a57f1cf1c0cb7de3998e6125592d2eacd45cfed70cc97008bb44fb4795dc694bb6b2724b408cd6f8c9291fdee4b0c9c9d)
(br 228
(pk 8 30 0xee870919af0adf19ac464d0e94b4d1eae4b03d4cabab167a5448f2cdce73962b09258f4ef2528fad03f877157513ec88ef1ebc21b0f219ab3bb4d5ab7c968f80471c0e3347a85eee50e3a6b2bd370fc5d6ba03aef4fce75719d96090b8ae87599a6f7025c9895899a71e0fcf4061d4386cc2961db7c1deaf785cdb45ff1c258ff294c881c324c1e72e391b5be133321cba65cdaac13495cc8f31201ad0cf2d6dbc7b203ddd4d6fe8176dc5321e4193dc6c57b98ef78ed3198ae267fe759f9)
(pk 8 29 0x2c86c3db7c574fdccfb8115ac95698e75a47c022ff8e33cf76bae3692bd4e810e55b68bab2cb17f9cb2964d2b99ab21b35bc227b231e2bad1322b29103a892981322948a8eb74dae5d62e9652c1957539315fc723edf0b31257b4d4ea23a03353bb2caee60f2cd3dd5afb53707e369f80c7f5928b6c78bfc52912ccdb36f91eae7a8ad1ebcb6e98daadcb335a62cdb4aee68913102e2eb2c39257195e6ae45f949dc065b60b4d76c7a3a34ce77346011fcda9669d381ec2f644cab946dc94d6bc70ac574456164d159d201949255972600aba854eed85d5a5f6a5b32612e072cb2cbb7c6795d13e0b64d3b84966e7651eb34fa4345c75290177f7b817a729eb43a4cae1d3f89cadd9bad5b6e15b6d12b72dcd84f1cad967dd165d008a2aca8e652a733))))
(br 207
(pk 8 31 0x39d29398f5f6d7942b317433158333dea2bb90fc528889c11562fe90ae9cd1289c6e48ed277407323ce114fdcc73a90cfe658ab8aefb4d03fe794b68e71296764c636935ee56c26ca4afa735959f74494bdd64cc30b6c08fe59bed431e1af45eac21f8647a9482dc4ada4d46700900d68a7949a8db30b2ed377c575787b15f9a0ff9daf29d8ce6515660fd51e3ae27ba1d026d4036f866398eaf80cd5a611f1c32bb3d115b6ab5e3b8acadf2b96fca72c399d591985006df5713e0f26d1b525512ba6859e6ab14acb95d00c7b2c2bb6b3604564e2f95cadc5e6b7c32f74fc0cd94dcc6332ccbe47287353f2ba3c19db72cf92711e25ef79134a31fa40b2b73a2a89ee1be2707eb369874b)
(br 165
(pk 8 22 0x4e2a36cca9ae294dd9a591f997cc4f1cdc4660b7859652a2adf9494433ae81e4ac38ae470fc9af347889644df4c197d3f4387e279eee719d5e3df65af3a09c3ac8eacc0926a2e994f6bd9d372387e339cc75b9a2c7892a3c86b31342e26d10cdee26eba876bf4f15de2a158f656bdb667da245bf9a573a66cdcf70ab191ebe1339a8f31b2e576bd65660ae55aebbdacb11093301159822174dde79acb13b6cc11123336b988f1f9de6683f3ad7b2caeaf2c46c0e1e5837119aef2bcae2a8e7bc11bca6e332c8cf065bfaf2387e08bdc4f8ef19c59c789c2c0f23f8711ce639cdd0e5708039ad78ebbab)
(br 101
(pk 5 10 0x799395d6fbc71ea3cdae291cc9d9689fcaeb2b7c1994b8ab)
(pk 9 26 0x94ac95fc713394dc7f1f84c9e67b4d596f009e3c08fecd13b7c65edf13ef8f765c4f743fadcf75e4b3cddfa4657bf384e9a1987233549360c632a4778eac62e24d478f4c0e4713b9b48bb44657315a013c77f5be732699b48ecccc64c7ea18edf159313b2e8bb9e9c7f2df0f2e7453065726123ff8e1deaf2cacc1949494a69e3c08ae899824f7d219c023d1d574804479cab4022afe4de290bbd6794a4f72ef07e00eae2b4a49b9a666330bc7711e9cf5d1948e0529b9dcbbf8cadf177d0e6a931cb1b5eac9ae76d50944264ef34a5af0575d3d0ba82dc4f70cc198139e521f83f5be0d1545af1ebf929731ee5d39c250cf029489a1fe9b8b5eda1b5afd742554bcd6e433f9cc9a8f1b6c90ef756e519466e52bb0e4fcf45d39877d90adb61ec024e36f8a4268a138756d389aaf1ee5126746d7105c8e9fa1ce5db40b5e3d0fde3a2ab5a74265668ca4d1eb3334171eb4f063fbddc4cae564b7d78fb3d2bae6668f47448e62b4e2b86d9e8fed7791b49b95402a76bac9ad79775615e2e8a9b91ddb0f2d31ffc7568aa52c18e6f71664a5ee662cf5e0cdee2aa70ba88495cd1e574807512385449df1e4d3092b9fd029fa65af1343b69778256700e95f))))))
(br 102
(br 171
(pk 8 31 0xcd15b7c96a2090895e4528a71c4953e7cf05bded75e4d659e6b54c69b80d023371044a946df3363cfb5f1677a088239a1e2040ec8d6f789152b359157bfe558cf78eb2e629f54b5d00a8e6a2ee73fde1645a966370d6c853d75395e8ae704f8e8dce674996db3466e73fdc96fe983a6a9b9ac8b13d7ac0e7dd75784af2b16ddbfae6bdb8ae296d902eb311f8e13e3715acb196f98dc42c739d73204cc9b4ab89673f32b50c3985628ac1675f3cb7f78c524559a046715b50549b5ce6571d0597d42f36bc86cf1ae4d1e806c9458f286b9fcff66b679116f1f22731b371596a6b859e3a1866f1e29e3864ff4b8234e39c6e1d728f2e84cd422123373b2d6e579ad3731aca3da4170d90da6731cd1e1314af29)
(br 180
(pk 9 28 0x132df1ec0b608cc03bede67335900472ff335dc24d70304788c0f6b7cff13d6ea2cbe29bc8d4cf21004d67f86d64be311de948ba131e09b34803e3b8def15218fc9005008ef4e6705c35bc72008401432291deca12e37bd660b0a656989298f0fc8f31ac8ff19402b72b75254d113c996e81e219d1f6f871e9f59b281601e9f26a919c4f697121b2d5a31f786abf3fcc2f23c676545358c56e032c8bcb11c0240104d5dae7f6585ed347f8e05cbbb661ac7f9553bed79059148004ae8612674e651b7f34138043da9dc8e464314a4ce4039472c206536f85cb7d291d528f7e6a87c71a974bc89bc713e3d9f361799e3fdbbcc2577c63157ad09032909ee92c72321b6982254ccd4e66eab5e6b9fcb36bdcc176590c9b259660b84ad7b2c50ff835086cbe7369b5e128a643199178daaad798cecbf1cbcc782653e0c54444f9fe2480c5347dbe799777500c67bc7198889f1de0f0cecd16e2694bfa85aeab44411f1d370440c1f9de54db305b8a60d15f3c19ac888f1c44d99cd5acb3fc8ea1456a78e78ef9eaf08fe2378e22720b9c753ef32bc17c62450c27cf1daacce2469cae80cd15682da9d144c46f202f47de5e38990d52a7c447796678e06161cedcfeb2366e31fcef3c7315e54ffbeef)
(pk 9 26 0xb20f18bdee304d7dfdaeae8bf833ed1fb4daf7a88f2f2161d115753776c8ed787e96f1c194a5e38d9830b82f82c9aba2fe0c771fadd15a6d7ab5e3bd4375b0fe36d74d74abd596312ccd4ee8a0cf8e07e32243c99829e0c7496e647b0633dae98d7a5793a22b652490ff6fab6a12fbcd44b7e370f2d74863139adf88ae264b2ba3f86ce82cba4d9e395cba05e528f0bac1a5929cb3c7ad5171d22852956b48b9a3c88c06d5152590d965299eb7710fd020f6ad65d113ca024ca1e563c660c49a59028618d38cb26f3b213515bfae40b0818bfb744f5e498e95ecb798cc31a2e5a613e033597c242c2a8056ea705f1048ef54c0313e53bcc4f07de4b3353bb989605931ad9f1b877a72e8621d4cab61b39953607698cc1d319b7132e5a3721bcc2e894bed257a52ae5bfaf19a4c311adf696bd96ae0b21f8eff)))
(br 92
(br 180
(pk 9 28 0x5bbfc1e0b4389c3f6a9ee2796e5b9601d67b661ec7826dec1becbd87f1cf1f2c01bed98e939e27966f9ee2318a44c99c4eda0ce161fa6e8f238cc4f66b58876a9ac3f59db332efb3782d83cfb38e7a0624f1cde6d1786fad9e3b6b2ccb6b9ee87d53c7ad0f49e711c5144122276b1d1b1ac87526d995e848a6f98c62d704a9402476cc078f6966438f56e630bdae6b4b90eae827eef21bc4c669b035b886b323e291fae43b5aa42cf6cd1f79348b3fb258998daf19b5def60043d1ac740b60617a757f65b880327f4c7bebcb23b5233570e63bc9b541ede63c755a0b19d9b4e05b318013d36cc487a3f0bd4ea92ba1cd65413db339adc8a54666f1cac9661b69abb35a86f7da7915c9ea9593369c6ae466dbfbc4523d0b13e18a4d61c4e512882e6f78ed7b8bcd320f4505e6aa99b1cb985b32ba353d6d1ccce1339bc7bc90e3d19c4e36d0c549de6acd78e54a78fbbcb736a9dc5ef0591e067b89b5edf0d58a3afeefb74ff1fc333743c2f6abbf5b5ea28f719399b596f67478de54b6864c69d56660c743dca49929d307f266d19eb6a121a9fac1d37c569564c6dd5395b6d0bb5e3dfcc8fb7cb717f4d836beb46d1666fb765bd44c0bd7f79792f2fea532c9f75)
(br 90
(pk 6 15 0x25f980daf14c79e5a9f8dc0b79cdf512c5aa4dfe7876d3cd42f70c6b46d2609b4ff8ef973b89eea218f9bf8876d17937cbcf3bdef36580e5237b5ec1a7e3382d89f259ad2943bec54f743)
(br 210
(pk 8 19 0x369fefb7fa2962da7486cb5b826ffa72899ca25f1d21b2e3739d2c56e3713e9a369b65979953c72b6dac18186d5709156a453df2978e0365a8ab4e726cd1b7894e94957c91f1b8af6e4a50dbc264b2b6f715eb28b64b14c3f73392858bf832de52778274eeb7ab2cf7183f1edd5a0e87c52196f94eff0b8575d1efc4ad6f46ea232125367f87f6d0e80dbbe3abb2c3feaa58f74a42f356e85c1e624a44d5b44973a3721addd6ad6f1b498da3b447ba525473368daf745f8e9)
(pk 9 30 0x576592cda7f379cca510f753c7133a45de6d577f8f1f4932b76f9af78e36185af5bebd2bc2d9adbc6ce36c1ffd80089e6a4fb6bfe4a915d15a4a476ccbbe3734a291f70ea53a219ac9f07566cba9d0e3105ca54519a6c670ca3c8f94b490c33c1817e20614d1eb28769358005d004bf3ca97ba2e6ce574dd528ce3bccba76d9d801152741df3db37c3bd4a338749bee864ae7b9ae37197669c4f90d344594b48bac551e5f3fce552da522f78ff54daf21a3777c6df55b8599d4390dea21fbdee4a46473ad1a57f0606e2988a945f4f15be13cf9ef1f2c2913edcd1f443aa953930c4279296592431a73f997af09f338a444a4a46c5b4311929c99bb44b17b9440f6db86d94c50db359ee52c6e38e528a448784895d5e45467f1f9c3119ce73538e0317e7824436ec8e8a3cead5bb4de4048aa602461c779489b660357403295520b63bdf747b596f7a7fe6052738671d0b237237035b85e0915e4c88dbc95a8091323c48d38ef6ce2dc984c87059d09ca5fe1b0daff02919bc715f553e0cf995bad2590c6da273a946df79290c985af066b6438acb1960f6d1b62b5eb7dd6a71b5fc94fbddf510cadd5a659b47f948cd44324c86dfba89))))
(br 171
(br 133
(pk 8 31 0xb20b571b61305b353abbe753dad78ba36cc16ef9d645792cc5713678d9e629ab35a51b7ec1e2b9988816062a174da27af22abe40bde8a6bb6ab19e8ba2959eb004c460f0d8cd366d77dead7adf514ea279580c8b695082e6ae6b2d1449ae1d8ba2b4b9c71f74d71df96bd96e6409b5140dd44536071b60399ac22a560b97c07e62c8bbef73b2c03f307bdd0d99e8ba2be59b1e6d98da848b515c4ac4f3a2d7b2c9c0bc4b75efb70af964d0f6f935aa5023a1d8af577d6e2a86097bd623d13c06a7c59a0406da59731995e132a439f811260319)
(br 115
(pk 7 21 0x538f49400ec0e6b4f684e6c9b8a73a3d3db971ceae9b1b0aa7b60115dc91e1e14dd6b7dc595cff62c7d49b8a250aaa57c12572ccd4275207b26ca0658c52a41ee4033aef24d73fdadf6117e88e51eb3e634ea85c125995e2a4db5018ce3a8f05dfe2fb9cafaf)
(pk 9 28 0x65275739a9592c0694916e2f789c3afb359a9a455cac4c88a2d8ae857a3366ebc5c548b9d07bb115dc96eac35d7804cb1e45d32d22351d949979c0b5bacd5381c0b15402b754d3803355e5361d29b9d4466d2294eb802961d739e529909d66a97cf0ba45c2c062789c7a5995ea9aea08ee9338a1b5a7e4b6a95ecb82ebd252e5c45d058746c261e13335486b26c8bc2578cd020bb882d521125aefcd09b6cc494e7a2cdcc0897474d9dc5523daeb1425de89d22366a181153999aad2919b749874ba75a2cd7194f68a913cd4e6aea4c81d2233668c2aeef9afea1cf375a1112536208d386a8a49a3d097c8aa3c39ea138e33aa427cea9109a2ddf53e528a9f890d9e6a82ee3e647a52adb895c661b7bd02455f28a52e6d291fa5ce67864ff13894718b96538e73a4caf65adedf02244661268e80c574b111d7710247b65a73e79ce76b82c1e3d13c8b3e78d49c671700de2ed722cf9eb33282f06f3a94fba4c8f94bcd7921b2ec8b72bb99ffaf)))
(br 189
(br 151
(pk 6 19 0x1cf39cdb4878057a77309ce7313db6abacc866969c31811b40c6607f42ecdea0b8cedc572ff8e26dee3278e0dfad13c7d2cb)
(br 228
(pk 7 17 0x132b0c72bcec89d45ef0672cae7ba06c44dea561339e3c9a2f2f87e733def71c7f36d21adc0c9357af339879b406cbf1c0f3c70335439ac77b29c7403f21ac395d5b60f2695c6aee6b1de6d9abd70ae1ee1d7a0f66a3df227c325d)
(pk 9 27 0x3a6be56912cdf61938e063a566b3b8ef092cd52dd33de38642b29263d3c7e709ec8d98247ba4cad2b24b091750d00867eb90e9bf1c5d25b28762e5bf65008bf4426ed99a8e96607bcb008480de3b74984c3dd38d51ed44ac96f1c3f5be032f9cdb4731986c1eb2fb6bb29796bb682f7abe4321707ba25180478f6ea3172f23b6f96fd382672d8adc320be2e0be88aee647dbe65e72df749a244c42627cb194ac324c4e2e9951709f389c2ae4866233873aeda36fbc130fa909af4164b394a74a2f8bf300f44f1ccd561b1d1b36e8ba949cc296591e5f654a55213335e84a366cb51ecdd70214ce4949a958eeb97c09b68f6b733dd9d11b42e6b81967e427176a8fbd77b84edf12514daec8a7e03594d878600b94cab8aef4ca13b77bcd7d2b7c207d73a3d49d12bc0bd95eb996f962b86fc7610afae949b500f108ef1c27678a83cd2324a4ccf9437b9a78aa478f6fef1afcedad53c76bfa83336f3dbe36c025bf96a7408624ffc7a26925d96b7d4eb26d8ff3)))
(br 207
(pk 8 27 0x665f6bcaf1529138c5ef548950f5b0227b864b3037d2dd695ebe38f1f4fd89a8bb28c440150b4aa70c9cc7e34f98ef398343984afaa50a530226825671e60c2ffabdc3ca960d1efb39b75977a83ec8f71de19e26be0109a3ccc79cf37ba015f0f62fc558bc76a903b687b8e9660b35be4ad795eac5524345d7cf1e046d730ca3d4ecf2539639da8169b6f9ce193de33949ef2e90c52b69aef72ccf7a2fa89a19e2269e6dae23711dca0949c7be96589919c086de7d7a1d2cc1a3ce6cae2cb409b56f818d78f23f5457e391c328a269748bc45fc183f396d3b3d7d1)
(br 180
(pk 8 26 0x22ab8db1de12f719b745d0789ea765bd51594cf9b3907f4542398bb1e1cc7b6936f1d64cf6a83c8ecd7abed399e9451ef5611af9b593a599496e2a36f8e3bd0e3ddac4f90e24ee78f7932c79caf9ef51b7c94864ae67aa494b9854220b54c7b2c86a74091f150e9678e5dfef69121b8bc66dd5ea45cb3c78105f6e6788ae6b719d15982a81758f6e0051e679163128baf5dba53e756f9156f8652922dbab7a72a7e5960aa3d7a578f44f8f6b77c87e0b4399ef6765e50e974d71d265526d65d96b25f7236bc75e51fef2f544d7592a6f918b2bdeb765cdbc736819f2bc96e75e3bdc1ed1e0fdb5e3ac9e3fb3bb996a3c46783db69b39d9c4f4ea45bc7189024ee28add655993)
(pk 9 25 0x102cafb029019162e82e8ba9f7dacba0158a9c59a3c8bd3e75c08b3804332cd036e78e19a923dcf292dcc49994ced7902cbe66bf88256bdb4f7a0500bec7a873bbb353e8bbac9aa771430a7445760c2764b6c54ccc184596b11895d662fa38be9a09db6e7093ddc936b2cb23adf7da94c791f45af713065b7ae8a40988b354c11336bd2c9d4cf0f7dd6c47beb93658c081878f03ba99806a3e64d92dae6118ca447d1430b31347b7e7bb877de54e4d2704474eea9369755d7a9e38a60bb55961908a3c6d9ed136ae5d4383f14d3dacb4b713c7d7a289b5e8fdee26a397a03088f22bca45f5e5ccc193601c099a8419bdc5df1c33474a4c23d066f79ed0ce289a2afb3091de38a63cb88be1eeae126143cd8a6e23d4c983d7936d78a6576d3ac538f17c1216351f80c74531e8448ee72444c94ee778449ad0e148ebc3c934734db08d68e2582900c1ed173a0b3d2c94c0326998d78cc0cd61236d48b343539387466c1a1cbaaee9))))))))
(br 177
(br 102
(br 133
(pk 7 22 0xfe279a54b35086c321d6f0ac785a7fbcb4c8b8b32d1f0e9aa551ef35e56426ad42623f9ba97d271a3d175e69c0b21b897395319ac8a9fe0f1def3c0b0fc3e2a59fd8cd47b9c25a6610d95e59c0f311d2d7d9e7966ee47b4c4fbed7af309592bc26740b6f730e836d3695753e79e0ab2737987da825aec32bd143f21a854e8f690db5ed3ad0adbc5ac6359e783cde5d)
(br 113
(pk 6 17 0x6184942ff309ca0a287fb7acc563f024a394ac784ce51e47acdaf319dc178043a274e0eb9c6e45f063bde4a76a6ea28ff31650fcc257899686f265d)
(br 111
(pk 7 24 0x562ade1f23b986da500864ff028fc2a62617983e4023f0507984e4161b4b0ad2ddc775785a567fbec24c2e72bdac7715e6828623f6981612ff22ee639a010b8ff13e7334aca8d62a772d3a0507e54779dc4f9ad8c69950a87b4854e6561b05b7c79aae38dc2d1d6a1bf28e87cd6776a8e4ee04d6e3caf3342c9659a09346e096a7fbcf06b0f5779)
(br 105
(pk 9 30 0x7f26e0475ce72ed9031ec322851439552ef87ee37587d52263201c7f8f39db91e7f8275fd81ed3569c813f9aa3e01016753da5992c4f68eab2a68352610546e6af3c1d7f1522e793b9d0faf227cb32a458d596ee6495db09f4b0aacbb6720b07829037946e738f354b8bbce87d792cd160b4818f3cfa910576c5bd4887902c6459aebadd07e03d9db7bbca9f91e7a7964411b9c4f902243e4083e3c563a57452792a62b7299355cc1f47bb9ba94de43b7a40b1816b78dc1792ed753e637da2b2af2b32dd4912f94c6d6b62b656d1ee3bfbbe56edcf94469b92c81d51ffece56c920ebffec3fbfe9f22dba23eb69715d1ee616f035bd74a4bcf71c5c16a5d4f3c2d777faf45b9d733192f882b15a58b604b38e9503d170b3fc2d5987b0d5b2a63bdf6c89ad37058b4144012cec19cb895e47ab1d122b7d68b1161d03e3ec468bb9c0f0fd2c8a5044f712a659bb8408fcff0b60089f60e52393b9678dc8f4a583053fcac81bdbc9830fda9976319075cc669252a05b998449ac79f290297426e16f3d5c8f8a05b909e4d616ac4947c2b090b5996f1b8af796f22e2a0aab83c15292ce32358583f4b0a8f2fb0b5dd7a730933)
(pk 7 18 0x11e763cef0905e505c79e5599ac77bc9a8e60a95d5ea9bb5271c57f3b2b8cb49ececee753a0118aa8dd652d798ebaedc15e71687736526532956f0c537718c8631b856e7830ae3c74e4d66a5d)))))
(br 92
(br 166
(br 63
(pk 9 29 0x948f3caef74bbc7455156b58f7db31cf6613a10d8af6f014c244aa4ea8a72052da5ed39292b8c4666c915ea292f5a6cd3fdcc2c9a574546d1bae44ae599974f216cd323b66e715714c3916ca49cc8a4ff4db49bc2c7305ebd802fffd8da6b2a6378ab5e1b392a6493530023682df671cb917948daf76d99c5f6f3c6185a2e79ebbdcefb6f03d16d5aa29baf564360a871904f0cf75909f8e456d7dab90e17ab4578ba648b833291f808c92699dea4bfe0f5ea9cae54f40aeda6caf1e7e5cde517f8929ca683cff9e81f0e6b21d5d2657a135cec8a9c996d38d4a1caeb17cb3432ad166e636716913b251568c54e8a7f9869a7b9acfe0b8b909114f142c324cf8e07fd845fe7badb4ff3fbbe73fa86462cd5bab42f45cc2f1f5e241b1ff4a5e79bd36f783cc26d0b0913616aead0d9c5e1b8a2bc36311a1229224c8f3e88a87f9a08a45e12579b67f8ef71495d02c6dc9441b6d1b5cf5e2790ddeab1fe57092b0982c9e5cbde53ee9cda60bb9de39ff39d5deef561925568ac14a8ffaf15f4915c46d448a5783c538debdae78e9cf01ee5322cc28e5ee65e5224a543f6d2d)
(pk 9 35 0x59cffd6498f41730b5e436aab26bc709c50ac9bfd911c5660b9e7b99452dce4578ef70993262130e49b79ef2915bc4623602d2945551fe4c253709b7b55b41b369687fd5a527bb9d7a119252a711e7b93b3ac8a92e1295378e310db5e4b73a52f31bdb4f75706ce5297395d4e6d3cf6bde3e9944fb02ea4549c5c56db8fcd50e379e7a1cbbc13ff1ea2a2ee73ed7783e52312643f898715a5bac98d4369a53968a8f3c56e5db0f4de79e9904c3c24e50e166e969977fbacece9486daf570fef3c2745a535169d9dd60b86c7e4538abd30a9beb49ed3cf1556b9c176bc36d3f1cc35b915fc7f4c9e7d61e7e07e24b8e52522c0457f6df6bd1f682816ade7e99915de54c30b84ca5e1c79ee2d5ee3204c65a616f33fd142bea8995d24ae6698f60b9bcd32a05e1ceda64d5a204abac9bc929cda7ce07e96948d8364b4d1a579ead512a5149db9cfaf02c4c8ba679ead2695f884cfe57716996ef75173a9d162fa4645b4fe1fbbe45d273bdce719159baf7b7b47ab6b74cd79e1f8c689ce513cf36fff4899105837c4e5bade66a8a2e875740fcb6c4605a1dfe05a9d1479c56df1c3221189225f69a78f5aa5))
(pk 9 36 0x8a0f9de5a27c479b6ac0a4a7d7950affcd9c45ca9ebf9efb2bd0e4a477d4a3c1eac560a4672b9cb22fb3dcaf02f0e43d17f3cd9ccd4dbbe72572bc92153d0f46d2c19cb43f0d83caf7fdf66ce87db312e9f15f98549c276f05a7e13137db63d45e395ee2ad15f14d7a2b79245eeb760c269b473ceb279e26dec1b344f23e26e912cceb73fc167bca44b322d394968de2a6d4dd832b87cc8c7aa416e635e963bd586dc38907b9560c3f6695e574fd3616ab4782d0f52d62dcd6a26d56f1d177389d8c2b62b2915c6466272524d3f0fce65aad43a8833e6a7cf3da85a1695ca539ca53f53e7f3cf0792df629529120cc7a1c4e6f2b27896a739a526b3182c24df1b82b01e5ae3bf894df2ba1f19df62b04c64ae1b09d6e5212896a5739fef1da55b4e7dd3e2b9f896e61324a07b96f14227cc25ab078ef8f1be372b45b643bd8cd6f21cca451a937bf9ee26449db6654ae79e16f8e0fa73c4f3dc9734d398d0e8dd0cf1c698dadefb390f8903e08f9eae3bd59ff3fce65757939e0b09624b8b49bdf2d7bcd1712f1ec98ca23fdaed32bd361fb68df14577b9ba4dce22ab8f6b2cbc7430ef4b84c57b18ae24867fc384d1ef3c2d6ab3))
(br 82
(pk 8 31 0x6bd4a322542e89dbc7f96953338bf3ec4637b58a9d382d3f1223ca95d4ac008fe36d4e9e4567bac87d53f225bcf036cb4ae7f89caa7ffcf13c5695e2ea52f96b95dbce68b8cc478979e26c0b5eb21f9fe56470aa589ba41626bdc565b9456b257a04f1de7bed668728e55495d6f3599e1b0c87e873f8aa9cae7279e3cf157b8173292de79ff48de79faa6e9bb37690ca88e6fe6b439c9ef140dfc9296f391eef3c77a90656f0e7667b9bc870b9c87ea121de7d6c14942b32b4f3c55a542a71ec67c093755289ee0a529fe190fcd6fb4d0ba3fc997b8f7cd1e7d6c2abbdccde5659f8e538a9b674a7656318c75294792e01)
(br 62
(pk 7 24 0x12b279efb53bcc96ca810c897455a45b1b65415ff9ac02152bf8e12c5e7b85b022ebcd94a279e39e39a134b6c79917fc2f59c736bdbc6bdbcc61f4fd83169fe54ab059c9acee57db9f639b795c967bde427e5175f624543e07d4ada25e912ddc24bfc1b92227549ac6fb2a722fe38df5a470c9ee6a9a2b602945b69e7a04e60b5e46729)
(br 52
(br 212
(pk 8 42 0xb9296a8702fadbc7133dce840d3bec4a1cc66a2bbf8efbc87f05eb6cf1e7db9ea33f56c48ab335eb42b46ce827891daf4513e5395cb47a8badcae84c3bff30a2ade1df64bca3bc122e55f21634e4d03722d4f9319b75044f7c82e269e7bfb4ce7f1c94eb8fea53b3b72ccaeb5e78e366bb9e8a84a283009298a324021936bc71ce2ead1ef1eb7f318c96064ebcf0fa2ef978e0ca69463cf9d71bb00d682e7cb5e93fe578544b5e1f4020b7d96726af2733ba1dfe0cb5562db345b4cb2e1bda27df2ff89046c0ef378e8176df6a1baef2ba3d04ab89a929cc94de4c659d64ff4dc720a86e27c269a2ea2e69975c12b1714be4ae89f578cae7ed1e091f3599a4dd257fc74a8ae13af14e243cbc72badb31ea6e72827f9ad1e27caf0b6f)
(br 222
(pk 8 32 0x721d0b2bd0e0b5cb50ea6a2e43950b62a0102f5e25952a212d7bcd943b847cec1a1c3d6a4b6d0f8aa5a43c52a44b8b4e518f1b5eead29fc71beda3daf713dce5a60a0b6ea6e3d53ef30d91caf2ce27ac8969a34c233a05a3dad790a9ef4922974262a5a34de7b528a858c648f13dae69d48547d2960c6b0b439a98f480caaacc4f33d4e5b83f294505875662d02e3c8aee4a5c855673fe24a761a938adeb46a82c3f09b4e521b0bcc2751e6356a9c5ad9c2df1c63158729c5aa2b731b4ef209a5a3c5a2e89f9559a627b5d526335bfe9baf21f07e5272b25604674e28ab2d70f94aa76547858afccbcb35a61b2245e6cb02f1ccb5a54b2ebc08daad782c3e3d6d6f)
(pk 8 31 0x1af09d09d1de1f25255157915d346d8f152da40d159874ae3bd04cf0f945668f1b0483dd5dfda6a105cea3cb36a93c8c8d46da16310ed33aa482c8ed786c0c93718115b6b5de791e05a3c9c0209897389eff874babcaef13e2bca412ad1edb30f8ab78279afc4a53dc4be739d9ef33b9af173abc845194b39d381939131e56a015bb1f3ab63bcee73239cb5ef1cfed2be4f713cdab28705d5ae252a9f45d15aeb31595b0b258ae3ca7d67944b47a68adb082daf35e25009c91c4f935790f97956ff02302c48f4d66bc5c994569a3c4f9292a724d0fb7fd9f681596bd290fc6b3a098b91c574b60c54dde162cc7c6b548ba561f0979c383ec6152d0ae0b3ddaa75428045467913e8756ac5e66ba95dc0b65a704b5dae9)))
(br 42
(pk 9 24 0x3ed52f72a6ef8a804ff5de87cd0abf6cf0d8d5f6731762e148f996df39a694d395273b6a9f5e047cf256b5ea51cc1745d45ce874b393a548497ece8d61ba012392d4e66892a1ace9aa9ca54d2ef2061d45e656528491ce53f4792f284fb9cb3a52724745d3f3199e87252d6ca4e0a573fda1cd49e448db169531bdf6522f3bc8da804a7e85f2a9026d68765368db12a2cf32504fbd2ea54d056202445e8a0be2eb31af26896532b50591caf0a87d3f2bd2ccbe6156329d6712e1cd60468ba9c5a6bc65e38a754c9985f2ad651ab4e73916882ea745ce7804ff8cbc732a6eb90ee756d8d6c1945739342595ee028cc13c76af98c226fb3ed12db3264af1b64d05c0b89ca4d76d3e49e5c9ff66aba36b58ab79d1bdfe12cac791e6fbc9ce0beb62705fef6553e403e6403f28b88bb3fec57bfd6791)
(pk 9 29 0x4a41b20c0833153f0eab23ea545fc2b9af6dd6c3e9fb39e0bcb41f956d21caf05a7e2bab379e5b6739672abe5a61b05a526d121775e05ab0f8ab789a2a6f43e909aae3fb7add050e4f15cb255a8cd3a9482d0ef941350fb068f804d76bdc58c25950295e4f23cf8f3b6968046625af05900a2ed79cd15664704b583256b13fd793bd0e698168ab7a4811ab0c9179c6dd7917f1c0b1f892a69009352c0b4a5fe7459addcec656d5ae274198a1f45cb324baef30ef38aef324aeda2f953f13a3d4e72bc8f3d023a5793256dcc546624a4914ea6874e636ce51756bc75bb068054e57ac914255ebc2a093abcaca7e1f409a7292b9582675943e1636f98732baf6f21d1e566d4020b2cde49ae243ebdfe47159671fc74494e7fbc8cc73409f24e4882a1c9229a97c00858d3be78013dc4ea7cb30eeb9c00f584f00ab4a74d2dc8063cf3d1753e50eb1e909238016be9f32ab9d426d248b5ee292cc9c138335f4e13b18948ee97377fb)))))))
(br 133
(pk 8 41 0x4a9c9adf619d23ab4af3cf6595c1decd5b1203201c5322dba59dd69be4f68cb5d4e4ba0af49b542efa826b48babce7fb5e40a2e84af36ea0ed481563cfcb5be42446dbcc1a190262d31fceefb6595ea109d237ebc0a571895e60f489b2d8c01890fb4c77b5e472bb490c62540e937fb5ed37184af32ce353b8c55e2849ab29457adadf690d9a70643730abecd6d30f9857900f34b30f02d79696191c863160cee668f)
(br 119
(pk 8 24 0x2d7fb3c948cbad9677253ba335e4c1c099606ad25336570cd8c3fca537ce6eb7a98c6ec795cc69ec7ab3f0c5e4a72d2cf58dcde61ab68dcff5683ee714e9674eec18ab2cd5427f41194dc1e37de81ed2e5240faf104a84662d4782866f5c3065ae33479cd8322c144f54cdf12f7a0bd2c6f8226dbc3c1d351b78682dd7f26e3392e332bc1ebda71aca4a777252f3cba259af0222963e9b95dbc6f7f832ac8b8f266abc633bc0966b0692f6c0ceba866c2b4e82524ffbd04aa625e5876370e9feee948f9410c8323d9f3170ba1e773a2d4a466167cf0c9fc972234a5aec365a095168ba573982ca98289ebd3195c791e8b9bc14c654ce645ce92e6135125f253c0a3714c8fa90ac1658193)
(br 203
(pk 7 25 0x81e48818f342d57595b1935067064465251f7b02266a45962cc54628b9671d65c0bca81e74af2cc72d5fe0bf2d0477bd7f12d1601ab6666595d8ccbab6e61fce8ff8f61b55d99cc66f3c195ea3dac994a9482ed21b)
(br 81
(pk 7 26 0x17783e5def675608cdef787a528dc728b81803810e87a5216019985de07296a07bcf1fe5a204a95c79f6af2607dbdea332595c1719cf3c6b2d73a3cba06570fb9c36d371218b5af7a8cd1b89ec19c817bb32b8f4b1742674d6679a8901e5474273dad7b4dea6a1b19bb98d7969)
(pk 9 34 0x56c3a6afe8054fbe44f2bb06fe79e1fc325c7face478ccc51ba9ce79823ffb63f8cef406e8b1371fba6300377f8288a6fa5279e4bb5d051bbed4e805252b22d5ae64c2569b5e1fe4f882e09eb3be5aa25c14021341d72a9afce50c784fac5d5e430be49955ceadb39e1cf092ce459fea5e6430999f1b84a0f3ce844d5c5d9932bcbbdac494a8e66112658f22fce7cacedd5e4254121bcf0c1ec2e3fca5af6f32ea50a87d4fa4d2cb8d8de416193698cc36d79e7853efe824c363d879effaa56c62a76bd4a13eb3759e411bdcd1606f45c146ed784a472186c624bbbf88ee6aa854f29174a5094b390d1bbcc49758c5ba1b7120b3c0b79ebcb5eff29cffd2e7f5094a3723c174ede175652ce4d3db4c0d9d0931690d9462673d2ccf73c83d364747bfc66a916bc1720bfb4b0dce1bcb054ac45c453522507784d61e5778d53c92e56576f2bc35858c4a98a9def41d56e4e230460b7d9dce4d5837cb5d4e06174cf821256f56c627715fb46f0bae5c566a825a2ba2ec62b330de2a0ba91be017c99e7266c780d054f92e7760d2c4b47b88c44654b3174d67760c66bd00da854b453e0b7c895e92e2ea0147a0b7bfc318dc994a1b6981)))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2.result
