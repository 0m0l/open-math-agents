import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1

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

private def cellTable : Nat := 0x10006a80059a007fe00199000563fafe400170fdbf47f9f980028c00358fbbed000623eafa400152001c1000ec8008540003a0022b001143daf61ee7acf7bd5000103d2f44003f8f3bcd0007380005c00410f1bc5001063c2f01e477cf2bbc7c1dd3e2ee1f276e000e8769d93e6ec1f875e00189000698001a400374e9ba5000e88007940025ce7b9c741cd3a2e61d472ceab95000558005e9c871ce4b8d0005a800511c470e0019f000d3382e04002fcdfb7c709bd38ade1d66ee001850006e372dc40030cdbb6d000b680010c000c8d9b650001f80006c003e0d7b5d0002835ad61b06acd8b5500031352d44000ae00055000e334ad21a668cd3b446d1a136ad0400176000490007c8001399c66cceb3500044332cc19e65e0015c659958005a4001160019464991326c819463ccfb1d000848004ec002aa001370001a8000a40044e002226198580003c00010c1b046118130ec040000e000025f97d8008617c5ee0020a5e9792febc1885dcc4aec6297580018400394b9ae45d171316b818c5be000950007a2dab64002d4b5ad45b96980035c000a60002e599652ceb240035cb1ac50009a2c2b040016cafabd000608004915c56e00121000dc8001d40007600038559558007b15454cabaa4561512b2a815a53caea9c5a14d31aa61ba52e0014d000408003294851ca4a8d000a18002c14450ca2a850003c800669404fe001464f93d80033c0009a000584e9398000ac000460021f0000c26a9a1364cc9ba65000fd262984003ec97a5d000ea25a961384ae001aa4a9292769413c49ca0a4d000988006dc0039200036489212469012447e000e04791d8005e40027e00092469192368c11c45e001630005322a8a40017e00170449112268811643c92a1d000468002f10c42e0007b0002e2128440037c83a0d0004d20a8210a40e000870009980010400422001fe3f8fd1fe7e4003e87d9f50002d1f27c1003de001483d8f52027a4003460006e3c8f1800340f03bc799dc408ed80030c0032200083000d81d2740ea39c759cd000c5800658e438e0009d000e7800758e037e00047000f31ba6e4000bc6d9b4378d91c26c0e235c729ac3b0d521a6a14a34e001590004c8003d8d033c6899d000a780027c0023e001d3000ef800438c831c6498d000e618a620ca30c65984330c119a604001d6000b22f8bd8002b8bc2ee000a50003f800680b82dc5c96d0008380076c0009459965000e2162584003245795c2d0ad16a560ba2ac5f9550009c8003bc001e60014a298a514e520a828e001750007e142500a227e001a90000a80002c0002600004268991364c09c25e002250010d12a4a09624e00110248918007e09023e001e82388d8000b40042e00024228898008488821c4590d001008007c88420c42905000f71024008c1fc4e8fd000c10fa3e400302000e21e8790f63c09e1de0015f0009e0ea3a4002c200077000480e2380721bc398dd000508002586c1ae001501a8690da3407619c548cd000638006cc00108318c5000640c23006417e000d9000de8001c85c16e00172168590ba2c4000fa000fb0000f8008705414e00104148518008385013e0003d0010209a2604e12e001e2128490aa2405611e0019c118450ae2205e10e000df000b70822040036a0006a0f83d8003b4003b81d8750009180009c0040c1b86c0e035800780340cc1c865000d20621803c0be0018f000e18003902c0ac168540b82907e1404209e000cd000ab04a1240021a0008e088218001c4003180f83d0003380080c0006600030068190360c4003d6000440581502e0a01c04e0006c0481103a0802003c1181d000be8005d80c02e0015b0008d012044002c80380c0280501a0202600c3280434801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x20040310000000000000000000000000000000, 0x40000000000000000000000000002008425b8020080000000000000000000000000000) ∧
    ClosedState 279 (0x20040300000000000000000000000000000000, 0x40000000000000000000000000000000425b8010080000000000000000000000000000) ∧
    ClosedState 279 (0x1002060040200100000000000000000000000000000, 0x40000000000000000000000000000000001a0140000000000000000000000000000000) ∧
    ClosedState 279 (0x2160040200100000000000000000000000000000, 0x40000000000000000000000000010000001a0140000000000000000000000000000000) ∧
    ClosedState 279 (0x2060050200100000000000000000000000000000, 0x40000000000000000000000000010001001a0140000000000000000000000000000000) ∧
    ClosedState 279 (0x2060041200100000000000000000000000000000, 0x40000000000000000000000000010001001b0140000000000000000000000000000000) :=
⟨(br 105
(br 175
(br 187
(pk 7 36 0x7d2ffaa0e297c1e8b23c48de89219778b26db2d2bf6c996a173ef0e524ae13112f2ed292a723f07e1ec759d81957767d63134bbea52bb59ca71f8e48b3a92e539b0f9f68ec78ab61eddc482bafb8641707b1b0ace63e78a73afc5dc7dbf899eb07)
(br 111
(br 163
(pk 9 29 0x6b198ef14825bcad3e6569c26e226aa74a703ae6d5116d19336f6c9ba064eb765b8bb0747ec992633fa0a8398e652d5773a8cb8d87414d04646389c1e4109a54950a2f61dc20dc186b68cc7e78ec7827c8e6153e8323865b94a8fd3723698b55386d9719a9f41d9941fd2d6548f3ba56190114c820a865a80ddf6546d839dc152b09b0eb4d8e94528678da7f45341c04c732865f61056bf4145f06471f05bdafd31cd383a7c3ee241c3eb764d3691b93f608b4fb243cc74a7d9d4264dc4e1f98e9d61cee8389eeee9f4d65a9f8bd2a02958287c266120a9c08d160c5ba3b687efa65a57f3fc9d6d601d749b84d2a83a1295d9c9d2d6332b269d48e33523e9ad752a35d4994194e628443ecce361db5c54c095349b96e4db1b4d95a7526599197cd067d2f31d3414651f0129f32b1ca559dfebb073f098d348d511153c7a56c38bc4de5d3af124c538bc666b9d19977bcc9bb4e8352b8867a7f43e2759d87453388c83204d37f30a899cc7cf26d3a59d592d6d51)
(br 91
(pk 8 27 0x30d01e5ea68f1d250fe2f2d4dcb31c537d8d77a8a9a748f62b6a95e45f16091eac9972a313e80cfe4a93bc4e27f139372f0ef4c6deda57f434ff7a6626743729515deca29af53ac531dea913149b457da5482d306c2af54af7232b8915760da569b4e83fc331db4152a6c138891cb5647586d3f90c2ab5fa1f4b90ec531dea9598b77090fd3a23055682af51d8090e638a6bc74aaec3e8b77e78c74d8ca3f2087c26bd972d3acde9a2b2e23acc10da5662dd8bd92b8b4e0f2a64974cb40ef164a63e7b58e20ae9d227370a77b1ae048ca7e830a9ae59320dad76009f9b65cbb368985ef33a77109e792bc524b3aa9c0ba54931d80a2d82fb529c7e8b7d60e69c5292e2914651f5e3e3)
(br 179
(pk 8 21 0xbd57a299492a8926919f52b2579eb46d3b16d2cd8b4fa8b3a8a757bcd76a5127671d614e3b26e49a56b3a2ab263c53a28a35e8607f5ff5a7419268b0fd1767678ee9a32be853fc72a51da0c3e8b1170e13fb1695e29fed84914504f37672bc7587e5e0a22fab3d17746d195675a9d5ac30d5a3fe6c776723c3f59c775e131df67c395eac89bc8ca6b6a2c93c44d3acebc716464aec592b25be6919b330d1ae8b4959e393116d1da0f882b2b4ffb3a9a91a2e4b821f45522bb6e50653526c20ad2891e22c836314547ec24987f4b3659c7f7a36d9157b5895b24ecf58b087fb8245b662e4af3b39d3)
(pk 9 31 0x2ee30fd6b367da9c29cea7ffa9f7074ac650d71accf4d6b77f405824b94d120fccce4c3b9186c94fadb28d3710e19b7281f4c8f079375bb0e5b747dc7b0e32d429fd489f4530a389c88cfab5959f57b3e94f3cbd8b7cf1d9b587fa2df35aa0c23f53e94ea6cea7d18f09b7d4cb07308d744a46bd8097252d3aed2b4184c2a7fa2828e5c4dad989d0c14acdd7a5c9998aa2c38e452d9bcc5dfd14f8987c450633d17229372e55e5ba7fe861cb151b87ca323368567415536ce638b0a9b3c7661a67c5b111e383cbdb3d0c970db04d36cc9b843d348d16bdbec22698ecda28ded9f3a0ff4ce479be9ae82becc38261a39c646e52e0887feb39b47eaf83848e9acecf65b1c439d44e29d67148a4224e8b5ec3f838876e2124f9e59ce4bb06d8e2cf3a54c8df2d74529b8538f0e8db5d836197cdd0d7597a633e37598f374322cea31dd15335ace657141d2a6397314e4c64e18f676d1f632a7c10e4564a2f77))))
(br 51
(pk 7 22 0x16e59ef428b5af5c5875a97adfa9c3f9fceb74ba1fa451e29d265d0262e5d838b72e4794cea62c1d5e41ef491534e28200dea04e33194e873198d4e2d741c0199291a94e6af22ec9febd6d31c5cd91c2677)
(pk 9 32 0x5443bd5154a0aae40a639fbfcb45a4e5d89c8f6583d8dadc45e49577b222bec7e82713fcfc97417d41d9e4531beaeec97c83a9c62e35d138ed07710569cbe53e4d6c5b051f8554a5241ebd67717f9045b29f670efa6520e7ea5665c59f516062d724da730d1d98b4d3ea29fcc7c8ce28262828b5ccaa35e3aacfe48a0ef567ad006c324abb674e94a2e7509d1e6c267702b243a6b594d366ab53a2e32f5d163590d06cce582ab70c9cde6564768b14f3ca694d53e994a118a63b32a2c01b644e1aa40d759dd4854f0434f0de9a3be28e64df56cd365abcb69d7d6c9dd146609c433142f9e8e1387f47cf1659664dd63964c4721a0633c17471b7829d512d32062cb2c863364c78ef37324758a743a740dc53bb9f56c8a08ad63c49a4b670b58f276590c5a873ed9c6b59d6cd38b9fea514c7f15219ccb6021921d163b4eb9e024d65be22ad4e8b96df4b5147fd99b1863fb5e9d7a73776ca6f1146dcb7151c8ed063311f2c53a2822c7b65671395823fd08b5aff9e2db39141f76d3ab3a188e54c0f97f32b3f111c8722a9c23ad118a77177057647711c76e21f1fe7b58cc45a8aeca7d32dcac9b61aced38b8a7711db4c4d8e37))))
(br 180
(br 123
(br 157
(pk 8 26 0xe62450e119fea252bd9f7bc72891fe6509a071dddad9379fe4e7f067f439b708d76122b73665649343dd05228bbb75b1f4ff4c531fda67fe925b2891bdcea1750e915bb225b0037309e643f1150e9e1390e3e2db48c8a3f61fb3c9309a115aee781bf4725f75ccf81da767cfb5ec894ffd99efe40ecfd9b87e767da1300ecf193fd9f1fa44c7a584c7d9d49c19adb98a5fe654e89c270df89f49ed24ea96657da759f14b9bae7dd787ecf9cdd75d5789d12ab02ff977ec84fe113fd3ae299e4f1d8fd5e3e3bd44fb9f1b8ca4f919dee2069dc4e0a19df84dacd37d21cd243a44e62a34ff93c2ad3f5)
(pk 9 25 0x1ac1ad443d97ebeecea2caec2cc86e8b23944a79b6cb2e8564725926565964f1649c422645ffc870cf48849f3a21535e66da24931d9dcba42d67f21dfed3991fc3eff45d745452a75211c9cc3d74fe45d7dfe43cdb2691520a02fbb3cbe4e498ec533ab2c9d13a103e24fe25dd09776d4270b884cc429b692e93857ec5d8853a87ff97cd992c4e93a463e71fb199fc52174f033f36b39fa8ca27cea565f69d1391deaba87fa0ef891426ccbfd8aeb9cc26dacc39d7ed8a859e3ed083606b2ce6152883391eec427e9d164db6089ea74c358f866a49310ce85624e94d3a733c2ca5fb2f9cc7307cfd4d1c8ec3f15926dc908a73c3335996948b3a9c436a893a9fad5dbfa838cb4a37d0efcd226ea2499ec4ea6933cf30dd246da1dfd94a7b4f062dd8bcea1f6924c9c48d0b4cee3f4711c2b288986b278ff7507cf3b6289fe97d9143f731166c333d89c6fadddb278a78a1f9c8851c335fff5b))
(br 91
(pk 7 21 0x2d71f6b4c56b3ee754a8fb5b88cdab6137f14efb7712c0d4eab55b7f2953e29922c37df11f6750d53694803c13729d42a664b69b8b6a4168b986937b05761e36813ee5e92105ae849d167363)
(br 195
(pk 7 23 0xb7657f968fc6b3b3885529c73c3e952ee750a7756cbab732c1c59d778817a90e7aa444b46e2cadc766d873761da082ec316a9c4ecb59d1683fd896fb60bf8bdbeeeb09b69d4cab524d1b89ebcaf1f8ae921)
(br 178
(pk 7 22 0x3ee19d44520b3df6e64f711affcb38aaacc28736bd585996e52a8394e86f6fc9e2c8a6fb8656751ad859050c8a6af59cff3f7db0d25e213d6d46a4a35c96748e914f8c666d6b3a1bdf61fe4c8a2cdb4d382416b63b139265cabc911f14aeb8b)
(br 111
(br 97
(pk 6 20 0x5a26ad4593299ff4a538e78333641d3914090cffd9bcfa65b712671f3f2dd6a629fb321f0269f09ffee3f619b14e43f193a721915c4ed6c01a2d25)
(pk 9 32 0x3ecfb89bad253ec86ff14d25489677daeedc1629dfe0a7f9c84c7ebb0c8b5940b9133ab59f7c4fb289f586529521b067532a446b67b8a2cfa767daf0560b2ccf1ed84821336a9cbb3f598911f8459b7fb4cdaaf76d8bf432a8bed7b5c8d6e2d99a69b8454dcec247eca8b4953f3907d1653a4c7da44d99169313b393ad2bf9f6af3666f90c8206e0b61559394ac34a7e1aab50671b776c537c1626e6581c65192e4259dfd8d681d3609076b47c25b5945591e676453d84c3f0f972b50c9c9360cc0e3b1fc3e7e8df88d63f45c26e291a94459b61a2d52b699e51259b7931389e3f30d0fd724dc4e8dece6287e5acf9b24686277146e3959c4569a8ff8262d0fe9a4c529b02a796a7e36f120a9c16443ba5aee567294ec93d32883c966d2d331fe451674cb969d4aeda0ec50514cbb0ff4c3f7f653fdb333c517fe27fb14a7359723262fd8654b7112fcc2d7333b9d56c710a6b3e78cf4f62c0e207fe03ed3b5a6d7b5e3e7e4c6d628cd6aa23d98a7235b3c669635989f5c8b59e83ad47b5da530b4e3959d6a538f66549ad8da7d52968f6b5e29b3b494ff4557a759d))
(pk 9 47 0x3fc7e6bc5333917131b32ff1fb3d7c3f539b56cfa416d966518ff1933aad94f7401865161536994b313c48d6539b51600cbd860b9a7ea1cf184f990c8fc935293c764ea4971926be2d97dde190aa9453cf116eca7192ffe20b9eb072758b4216e369914b2233864cea411fb3f1b3e4ebc46b9193a94fa667d3b4a499b56cffcc8b653beddeaf0672ceec17006c37aa8aad9633c2a4eaa7458fd07051d93c51cc93aa4c9d6ed4d22dd079b6fe2e8c5bae2951d9945361dbac018653b3aabc2aef14694b336ca1d2c93a879f73c272d73169a69dd82ec334fd556cb8b848fdaec4e870a253adb9aa00c49645f721fd1cb4cfe5a3f77a8d4a1ff98b263d389cfbc334c6417558b79e29d233aa0e2f94e83a2da70a2d6752998c53f9fab2cfb7629d0e28e644104854896b32b8a584f5f7d778836a452d5192206e4262ff865166d618b27d94efe299fecacc9f7655e3fd6dac171fd0e15658587fbacb6bb24c9e3b0d9e28ed9f24c96cf09d3cbad0e4555cea4ea838a6f54aa122c56ce258822f8d64f63c8a822f5dbae51fb16d9caf539f68716cfc53a1dd3ec64cab9191e2057f275faef0b9fa820baacb3a1c911fe94a529a2c276521a99b))))))
(br 157
(pk 0 0 0x0)
(br 190
(br 123
(br 112
(pk 8 25 0x1093c1d035f7fa3ffaa8c9bbd3d7bc432a1793d2b6e06e94faca55c497b824eaee2389f2c1313a6d9327557a574aaceecfbac27bf859764f0213a7505873fb4983d76f46dd532751fa54ef66ed33161ba46cb014ddd18bfed38bc3efb3b995a5766d6091e473ed4a1e2f49e7427725b623a6e240f9d58e7d0a32b2c7602fa0b1cc2aed48d266ba63a948e1332bed2a03afa0a474f13e4677029a6ec33fb36c4e0b77864c34bafe06e6d09a748e5e01d4f67ce67713c2ab25344e13a7a15b13cc711f2acb01245ea73165de4d)
(pk 8 29 0x3e756e58643215584d742f27936bad283245fd768380ea799599054d999ff195cc4dd7c65266f7b00d5cebf42107aac17fa65a516d16bd8ed4d7982815fd05ba0ad95a47c135dbd3f16c2cff9d16d166d75c27f6f52adeac52167b1cfb13cfebca507b0d7642bd09b4e8e2553c3fa7e3c145939938433796659779e34a7cea664849c27c13ec5c961332ddc21bb7dadcef2ab509d3a8589e3ec49089d567d0b0d5255668bb3da73a8bf361ef2ee8230a27a933e26e9d536d30ceea37d2ff33e1109d76b7cf00ecea4f07bec4e61cec4d07e07cc9f636857d8b93a9b4233eebb8332f651969426b6197766653fe89d5e4881e215))
(br 103
(pk 9 36 0x7113ad5964393accb48e1e554ae4af5a4d61529cbc95a6a4a65e99c9b5fb0376fc2732cd65fea7249542f50371fb2d4a54c63d1696b56389a0efd4c3a1430265f7edeafe3174c247d52cf54163d96275ee794f996fe1665ad5ea8755dd3ee0e2adfc7f489f72adfbd41b135070372137c864ebf5169e1385267552aec7e8e55bea0e43a956a52fa8fdb65a85bebf59604cb17a75653eb1904282163aaeea902d2abb165465241d3a85256d4091f64e84c7d29c47e517f80b58073c13a794ad4d642a57f2dcd6c714b28c78a62ffbbca7d2abea55a9b5767ffa09d68fe0487e279d44f5394a0f25314a74eb9e7f8a7432311db4bdaf58723a94154d4a8fd6a434e89f237129c828be961a27b1e6541df6fabb295fca26dd32ec6b712f94e3f2d7ffd17cb73c52a7d3ce3976fe3f939f408bf4a27be8502a9463e46c7f4fe26da8b53f63dd5b)
(pk 9 29 0x1758db2941d2ca56b12478bdfd66ea686a9660a638394b1f9393ace97604479fc3cfb156087afd9d54d36c158742ac165aec16e36132cc1b87f0467541ccacb050a8093ae0bba373ea4c7d520ab5178a4db1325b9396a1ebd12d9ea72ecfc5a9b94b07029c6e9f1da54264dc96c3a3f4f13763c0d292d7d64c5e3311e4e0f5134c9b87f764782d9352b04a227ba02cecb37f2e8c7952ed93fa35a9c14452f4fd3c0694bbd6e0b51ae9fff4ff0ac531c4ffb5a9073932d3e29f0e19906bb3fe228b3c4f9529d6a333aad808be811b76d767a0e4f0293c3cc3a0b756c62b3cc5ff7796a324f0f81208cfc1193c3d6d974f8ef5600d25459c761e30bc2741c820f853bad495103fac116b978656e5d05e3cfa13a7b29fec7b693abfad89d6efa8fe4baf19522528612cda49a95c356c7ffb1ff4ccf77078feb5523ead00cfbdc9f70d93275488cac765b1a3e921)))
(pk 9 28 0x16c9f3a8fcb44fc45912e4c6272fffaf45f45255c763c1765b0cdabb7aaac871566b4f61d6af56c8bd9e529565be8fdfd5e4112acf33d77f4fb071945a329e637d31a78f84f64b6ad82ec3244baebd2565b1e4db887dfe6cc263db0e20c76237fad9f6da44d78d3a78a9b0ee2c44b69549507219389d53f3cc302e9e044d0ece426e9ee1a273f1be6509e248f26feda64da1aed0706d7589a6ffd49d4bc140aa4b7f596fe05bf4666da7dc56a651c53c7d76b648a4a00d9683b1e1fa4699071b6dc06e6553e078fb1a798cbc6bbbd2d95b63c82af4eb3a12b539ad8fed2a35a09ff463ffa8fd9663bea13ec7e4984c4d4a82c537780966ebb041e7765adcc74e90a6e2c9b13a3e7724d86895b0d6b3e806478c357645f8b044f95bbc894882cafcf30c09de753892d493a8ff4cfb71206ac88f2754bedb9333e92b270cf117aa2c8ad324d363f3b84d0867e94f290545c7e928f66d229374db4c26b530d3b8a5b92f139595b1f6f55d90f37961f87eb7073d)))))
(br 175
(br 100
(br 111
(br 102
(pk 8 30 0x1779338e5fa55daba91a0cc0d1fe8bb5bed11b2d76447194ad96b3aad4d3308227c06b3aed9264e3732cb6ee19de3a071764ab8dda9927743788da0708c06f1938e41332d5675d906f1f4c23fd2d40dea699992c61959e4a2461fb1b61e4d8833c9db86623855d4b9dced1938f3a864d88557836472aadd8295c58649990408271f11eecc483316365d94e9976434107dfeb60656c0119524105d5ec92993a91d761f7f05b29dd81bd1b8d719e53d320989fd6a3f3b029841bcfffad4c33bb839821e39dc8f4accda9a6c8b8dcc1ba55a09fe415b22dfcff3057f250767f5b7fb243b7fb1fb)
(br 166
(pk 8 30 0x55c1bf989dc19c1a3e1946d98aa3ef13e44f90e9d4073ea5da9ad099866b907871d986113b5febf0c98cc72e06f5d53576271d9fd0709a56edb734c196299aecfe71bed0367755a5c15878b0f84f08fbfeb9106933fd66f61cb94946b97e1341da9ae9dd2eb53fedf923b4c43ff44eba972fdd534afcc7faa8369bcb1beb745d74fe62fa21ba39fd1722ade2c262a11ced82c1f6e9c0cb0e9c75d9a7c6b718e1bcc1e9288e2a9d8311e474257f2a30ccd4d5d4d85523799925b5d9fd0423ad6a69b0a97ed388a8faf)
(br 182
(pk 7 23 0x193779fc8f558544ff4875797567773ee0686e7dc3a5429fb07011dd89fe3fb516d768b29fb53eb13fc19f4b3b1219b2fe5f86423015d90f2b008fcb3f6e58a694c05164741cb78cc5558fdfe5241ad8aa5318d9de631fa3b9756eec95079dd0194ffdd82c7)
(br 178
(pk 5 13 0xfd56c74be69552b14cc58603ca6bb0b81fcdb3b09fc5fc1c87)
(br 146
(pk 5 14 0x372e47b04a52b0c87f6a6cd5677633159cbf)
(br 144
(pk 4 7 0x76aceba1f579b33f9de11)
(pk 9 30 0x29be85301bc53ba64a6da9892d3a2b2214850aa468b14c1eff629ff74ba45cd46ec72540a55b1e0c820f05b0ced29bfc29e2baa691a39dafe92a565dbb56c0a8a6336fc760f61f354b67f22a6d472a5cf682996e0d3b9abd99b5e417f92516d861f20b152595c6322fc0a9ded5aaf659aa1d67f7d7f8bac7d4c82b44707d6ac718e14bac92471b977a6929fc41bedaad8b6231073d2b3f1be298b595192535f8b7f586054535f89aef7dbb0656a1b82d913f8440557659abcd5190c6d76533fb1519d91cd20853ff003aea1bbea6db30bb478369cb6366e94fcc5a0231f3f3ef682e5a147f249f70d8f6fcee52d4d8a7d0b65996c394cd9989065b3cdf42a19dd6a66281c7ced63618eb6776ca1b98e2853c302bfca82aff57d9c6fd5fdc298332a7f3265759bc7eb505cb5e1afb2e7d3bcfb6a270798846ff05c1b0e9c705c76da846ff4d8cd5ecf29bb305058617e1ced5a773ee5aac45c189d362da383cc4c75582ec8ad48bcd7fabd8733568502aed758a2766f08dff2e3ed3e7f61d38e0ffedd904ee7272ce6e45e18c7ab058440aca8c8320afb8c7d3e9f9fcfbdb761191e27312d38ec6c3a2d6569f7dcfb560f3ce5c17a9e1)))))))
(pk 9 31 0x87da42ff75c530a98f5621ceb9a7f59f34fb41f92a565d63beced1fa2b64d35d41c84ffc4d911107cba2b1b9da92cea0de3b52b8ba39c4a71676ace9d47f156cbfc172298a4cfa62a75e383e06f257f462c7cf0ee438edeccc9ba95925a69774c7763cda83f12383795911674045d9d73c2cf747e0de8badde67371012e5875e3a75d991fae2994eb45a06f2722c4cb62755d710cb4cc729ed0105ccb05622701bd7e838a64996cd3ec853af275fb0570e67c73c3b4d6775d3abcd0e057e90efb1d82a2d3ab4dc6562da09f62736d4d8cd4cfb3fc82e3c5f608b155e6bb3ed3b0f8ce39ecd3f96eb606f2f77663b53d91f96809fe45ba630ad30c718b7ed073ed2ebbba5d4980de62475d98e2322f0e634bb347ec263a9aaf3b9fc9c5e7d7dea63165a540de971fb5331de6835da0f9e08c82c14244e06f051798e65bed896d06323e38b15e3b4dd9b22c397205415d9fcaf06f23bcce6831ff5c8307e533ae322cbf62cf3eca667dd87f745a169f8378a65d8b22d48a7196c7d9133ccbbab9275d4fb4ba4ea5ff6b4d866c4eb5e412d6101051fa9c7df68a6271d))
(br 95
(br 143
(br 104
(pk 6 15 0x11d1d059e5289012d4182b343bc23f3b414da33699fc045357b191ef462a55790506cd23fab0eff)
(pk 9 40 0x1f3898a7538bb9bec3a0ca65a76fa8173128948466cda8fdbf11f880bee0b60945863b52642e552cc7e9766b0822732fd9652a6b4d059f2d41857fda19d4629d7b4ff9b16a976c92263f6cd6fcd987cb5ff29528fcfb315aa5f8bb412289880b4d467db090a8d9a0918e7d82ee7d20a6d067df69f5ff3a8fc2811a958907f5da28d88469d5f47d8e7f8c7b7104465fb3e7da56fcb7c2af214d968bf3a80965c18b54dd33ec7c512fc853af6fae306245416129017d75d376e735787c63da6ca55dd8738ceaa541c2ffb4298d8e5a80b7e83948bceec88ccc6530575ffc2998e59f629a10cfe25302734ff19f04a3b11644bf4ea31e6c3e14f3587499fe04b2df588ad1f8c723b347eff188506fab3f8c4eecf3ece6129055e33d92396b343f7a25cebfa9fe0930979142fcf42c6c0c82514498cc7fe6117ad44d208f9b90a07f0e681584b544d4aadd3afa9a712053f771f7fe4e894becfa0d4a2a6a69979eaf04b3ab0ec70c77721d91841bcc44935ea1ed12a85d745d5e5120b4d8e6c4df695e64a6d6bfebd3ccfd07036931260925c295e977aecbfdd))
(br 151
(br 104
(pk 6 20 0xa592526cc7f8dc293bd324c59b1ed3b60af5b38da8720b0e05c2fb19a9a5261d3ed21c4d59ccb7a69cbf363fd7906e65dff34d5ec3a95d716482fb39f109bb23efb509b242cd47)
(br 167
(pk 8 24 0x2502734114b8bc769d39b3c664546e043d75a129148f1f09131c7d8734e6b712eb56715ff2ccff0a81f42b55433ffd371982be6cfa0cfc3bed10d345ef6988a159e6c7fc96752f68ddf6b724b8a9198ec44150d915f53abb46664a9ba4ed21d90299f365553788cdf5528fd8707c09facf9ccab5f4ea7fb0e2a8393a854d93aa5ca50bc425c1b42772bd695a9b2abd507fb17d368a46ee2cf22ec93a9855567ed7f)
(pk 9 29 0x193189fc3eb502bf43eca04a6cd34d295099aeecfa0e7ef532bf82bf4c98fabc0ab2bbbd415d324c4d0259f19826eb64a159657ae99fec4c91d8cdc89597984ada534fc7faf19e914baf1734a292e8443917fb37671f4fa8a7e11b269d24ceef5c2691dc7d1c312bf4fd53536cf91d070f864bf6152d58177a3fef619fd0cb3e5f9ccfad99260496734c54e6ff1b7ee682b36473f850125e8faf9e6156919abc737f21d91dcc4e3a94a26d0cadc8a5fb0dfe9b2167aadea5f6cb1c42d3f646e23b34a5a66207d1cc46b96a2e2a1af7a31bd3add8a69916ce257341179fabec5fece93ce74fb55a888f9f2ddf60fb15ea972d095db653b335e6cfc6734f3655af97ae63d66cc76596b49fcef9e197e9f58a35c650b52a8c7d6a9530edd5619a7f6508df70cad54a5fb0af74a755ed9f0a8383b4371ffb679a58e429d39c1813da2bc1548bc1b534bd9b46c97edac3b2a38ef2b148ee1bab27557d9c75d89cc6b91cb3829e3b0954ebfd88eca69f9ba9a9b8b94d23bcdfc7f31079545ecb4abee118652eed164bf3bb0e79f50f1)))
(br 159
(pk 8 25 0x32f3d67690f94bc934da9bff404d3ea4ead28a2d5a7e94dd66538aadfc694732919ead96663fb4a4cd2298984dcc4fe2ac4a628e8cea69cfe809f826b42988c9d42323dde5bfaa256a3f52995dc13047a42831e39e3f57ad4932d7a36c453aa11a4ee2089f14da77ec147d58a5f4db7c9b9d482621f8f954feb55291df665bd00ace04b653a9d5c93ffd4024d20bed4a59f7287)
(br 103
(pk 7 29 0xc77daad27d9f75d9746d9622981db14bed967f1b2d8faaf4a50da875e67f4eac39f631ffe218ffe846284a75725bf3fbb6ce3268567af3b4feab3f2ac8761c12bf8a8635bb104a756ca08fbab47187622fa0b0a0e43bd4f57f23e7876e35fb0e21f531a1c628a63413f8fc8ecfd32bd856713)
(br 91
(pk 8 20 0x187c402a5964cddde24d5e3b7f635e94a4fb3b678f8a7d4db9fe1f6c83fc44bdbb2df433739ba967e316e950ffda0e7db0fd20756295bbeb0ecf76e68faa5886d04bfd87799da3ec70b75252654c1b8e68e4f1f33ffbc0bc1db436e1bfd074bb7c52ff2443acc52ea6e59cdc1faf0369b84d9469ff8d9fd32b4e04a54cf769b53ac191be5a9ac3abd9af3c5183da9541dfc7f9b5a7c64ddc6c768302426cd61de6768fabcffea0fb4d4d30d28ca9bccedab2c518f9ed38a856546ca838297e7f768a22131ae02ab713f)
(pk 9 25 0x31c337d9670a2989a57dd1378dcaff332229af2a9b58f340222a8bb1abece932ce26b22b7619298ca45ed9228f1d8e19d1a94aa657daad8f3276ad9610561de62f04a7ec7c12bd85f6b3f1028e0ab2b3c94da0dabd864dca4673abb859c0932e379e1d44b4c7e2998f4d0541f4509b8aeb2ce7e2acebda3258661d32c1fb3dc70e0c51335404a0314cc75a92b4b8c2b4d1b5722ed3192a05b3b1cedc229a932cd30be6631fa473a9e6ee028a8659109476e26d056253a8f1d80d4af3761c3b10154b3d8aab5d7a8a62963b223379804a9418ccac90190e0f7aa75b38a5b549d70e2968d8c252b561de6c6eb0ec361974cb4da1f21c1ec98ab04aaaffa0ccc88ccac96f8704f374dd96918a6bcf379d4b39533060e2f6c9b48a2a84a83b045ed962aac931531553719aa9d432564db1b8cd8dd83da2a8ccf1ddc3bfa13537111f42a7a9c725f074ecec24117ad4040a9056a035f74fb4afb34d6efa32cea95e205595c56a9180a9582ba9d4fc8a257e85167f3ed7f))))))
(br 143
(pk 8 32 0x6b3e956c6771b2c7d07d690966a95957bfd7bfbeaa36b2d97e29b65e6734716cfc3ebff19094c54d12cb3645b94e754735a8da9f1041fd5196b8b598ebd94bcd8714c54d1cec0de0eed7eafe7fa745ecb2114ee9ead39fdb2a716ce2c7b4471ea472d96e351abc4eb163b58544733f5b4473b14cbf1f718b683c4413f799cc4123846025caf4bf2da9cfe06f61f4c7ab2d748e5fadcdaf36981bffcfe5f1da28b6cb09eeadd2e4eba99883c0df0708fc5daff495a77663011c6316bf541bccc6e635af9ffa9b4e027ac1d5e3b14d7606f3b482bb037f13ff5c971b28e2d7f52d9b253303bb2285ef50be97b4117fd05886bf5539b2e3070ff0f3645dda06f20b0e832fdc4b6d913)
(br 111
(br 154
(pk 7 17 0x53feb744e6d0ca9406fab0eca65235a4a037a3dd8ab29ff552b53ba29a3c296b625280add6f0808a6a560854a5765b48cc48e28f69ac323e6318b1e776708ffe07d1454b73f3d74ca44ebb12286f6236d2fd)
(br 156
(pk 8 26 0xba3b808c543b703784c9d336bcdccd064dc3eed29d7b44a37325156714cb3cacc253a8c8ac3a4dd4a0248bcdda9b10a80db5cd9a6335f8764dfdbb1849be3602d3ff26e53bf85fe58a795ec976c6321687fcd96830cd1e773338ca714d7602191445d450c94e1f59ccd827f0ab1734d3892fc5a4e0ab1c3864969b36b30999b4899b308379889c4cc6c79fd366b76c6333d31398d34cc9850661d19b09fffc35e5629a54d3e185714ccb8e3f8998a9b6c84d96332022a3338f2b31578a683a9c29c55de29f4e838ed8e9323f8552b206c357b08a6325bbb6836122999d969b2c32efe366ca6eec53f982abf30e3eed47)
(pk 9 32 0x3266a4044e479541eed5d20ada4abd81ffb926cb5ec768366b0fe60dab60bf9c6e3cdc56c8f61d2b146e5506c357855976e23dde9125c3ecb61854a52ad3a18aa40c2a8a53006ddde8334905da9a56c3245db4a0ed069a14e53016214c3355609c6568314e4165a0eac55a5312dd6d8a52f6a8c3e156a68e52ee512c206f3f9ac14c86917dcd24df7788e3e12356ef3490f8fca206f76a3c10d1e56c49b6d059b1f337c3f6738687f5301da7c0b9f729853c70608264a0d5fe6d962914a795bfb08c3ca9721f61855759beff11e5c53b1606037cb20a5603bb37629654914b9045f744aa9f7dcbb7de5c5e23bfe160679bbc3c2f51b712e4971f12bf7a5293536286f4ad6c62618860dec113aeb2a91d252914d5bbe56c79deb65286c62da9d62d9b44fbf257760f01b5b22bbc914ea3b12640de4331971552e24a7506d8f0796dfc3b03794a9a27238a60f52aecdb81956929441e03736ada75632901d298edc40de6cc4ea54141cedddb7fa65936c4a5fe37ecec0c8259ddcbf0580922c10ce5604d05068e03643bb37d67246e8bbc3a99e67f001d1d06c2135a616a6fb4a31c687)))
(br 144
(pk 4 9 0x3cdb27aa9e6cb633317197d061f)
(br 103
(pk 9 34 0x1fa57fed6214898ad9a37b4e6674d966d237730bec6ce43b192b53a75fafb9f7095426ed5d174fe1369d963f9d9f51c5bcac1eaa276b632296ec461dfece731ff653a88e51ed011fa73539b7d40a90ed959ccbc2ff76fd5dab1fe5aa577b3f2b3697c26ed615d0b169053a8c6edbf139548e2472e5c0efd54ab3cacbbba04623b292d177b4b7d449559b463a6476396efa1694a56c66ffdff3984c056c76fd65b64df0a9b5a6131574e2da9ca63596eb6157aabdfe321255531c32d3d398afc7f25656b3bee6f82be6c2d3bbcbecb14b9959da669dbb4e9d5daf30f1d96bfea59dcccb6d3d574b961d854e3732b69dde3f3f9b4a7118dacb29d742c312161cd253ab64864546f769bff4b56724fa9c1673615dc98bab3fd972dca74ba96ec1f8227f1559da67d6b768fa41ff67d3ac236e584b5bf4a94b2ddb6e61ba97ab2562611d564161c7f6e0b4b9ccafb388e625f2094b2d56c9815ab11d4e2a66fb2d1729958eccb638a7d9fa6cd29f6ed85749c9777a554aab059052b5f8c7239894e322d34f2cc52b43837806f5d55b58a72f94d7b0c8c4536d08cfa5b3f9f54593015d4ac2521239e73aff93a9ff1)
(pk 7 42 0x3580de2135d2f6ffc85933661f39b4e8e61ebdf761fa23bb9f71e7dc1324c4cb08657f5f70caf55e91ecb533ed9c8a2a5f2fc1d87d9ab3bfe5666091fa565e63b358ccb5ded380df8741abca582fb82d56bb39a3b5359d854e1b2d9b5f5c929f9ea5b2e29c09f4c58e7d0a96a0ceeb398f692b43891a38988a9565a4b746ca3f1388eda7299f56cdad363)))))))
(br 180
(br 95
(br 151
(br 168
(pk 8 22 0x7e7baf7d048e556668a897364f0889567f8ce59cc42a24c12a2132ac4989f7cd30a82a93467baccd411896efe1336bbe4f59dc4be92ff82b3b5f66c72ff6693d1404a387771bafb59cfe3e238ee3e6602b38a1aa55a92e338f65fdd4da9a7fa4c3e52ef9167513c05d49fe7eaf5280ef0d313e473cc8f9649855dce3758eeffb51dd54bafbe065decb23abde6fb059c6d3c5116f8f6a98d84d4a49955fc718e9c6ccafeb5fa3fc7e1f05e6855c58e9)
(br 182
(pk 8 25 0x6fd5e51b0676cdd50e8c2feff84b2c61f5e49f455c58621d94423ce757f45d3a9e26dfc174711d54db30bfd86ed27887471990fd81d824b42a4890bf9541e8bb2c7fcf89aa21fb2f9741a33b38e4dd716784da49625e1a0eed779675d679222acd7a8febb12471f903efddc0b96a750676e4aa6daac7e0f3ba080bbbf92269b66d2a91d86651f93deb4a3f82edfa90878964c3244bb4a77a25940af6fd89161fa42675213672920b1)
(pk 9 29 0x7d9c748174f2a9441e67b1399a7bce2269d41d9a8e07476a781d39a2e0889a4b6fd6a6212a1d5671525a2cae8965d3f8cc5a965d1037f6ca1c9d73772131f6fe24f694826367b20897f9e9d38b13b60eef2e84fd57c0ca782d5f43fda2ebad2156fcc6ce59d96cd0564b098f69d5185fec8716443a14a91da6550abb567094c4bb9adf9077252f5771f9de43bed4a21d3c0e8462cace6277652e8733a9dbc4ff712fd4dcf2584be2498654acf2ea7aac8a3bf686687d91b2bac7e52cf76f99066c19bb5bf439ff9eb3b88f99a43904a47e090ffda523f6fd964b20bfc4c5d4ea59955964f7f7dad4717da5bb9f632527994d9c778dc93d2024729b2fd673b5cc7e55f113f3c43aecea1ed9e3f9f3ec37eeb3ec4d2aa541d562abfe59f64ffa17d3deb0dce39ab53677e049dce6ef2fc823f470ab964ea21ced4a04b8846fe0756a7177652f)))
(br 157
(pk 8 30 0x34a753b80969ba01a34c0ec43ea4d21f3f725f6141daedbd7815f6f50f944914ea5b4d658489743d937a90f6e0565b1150cf1feea8f4b0d976e068643fbf0ede69e691fd2ddf2281a1dd34bc2f054eb9f02af96e623965a1198764990833ef024bf39846191c80bfc5327a926f710340f8347e5259ba1d6e4de392df4bd6e8bdc48d9db8bd1b8444e62ffd21438e7fd86cf10a29ffc4e2731c9f92619b05751bbeaf62fd24b536750e73e217d96922197a93799b6e2a275ba4b0abbc26e64cea7738e86f64d561f7d8cc93d2149d449e93fd376200b05f66219af82ffb3e4992c438ace8cf2f779f64393a9993ddf05ff3145c0924c9615158ff12b3ea6b3cbee27d9782cd85293133d)
(pk 8 28 0x154c62fa09559736df8b2a532bfc2a3366968fc5e0c71fd9692c591fe90ff1d63af10ea4d2ee1da789e9b2d0356aef45d1d244e60a4b31328d3c7ecf47f7ae0887fb1ec0ebd4e3a95868e8fca4fb6508cb34a98aacf4ee0ae23edfcb40aa47e0b678cd828ebd749f736166c5838e7534b2ca64ea0cdffd7d2aa345dd709854096cb3eed07cbd2506c8a4b316989d6dc67a53a6314588f42b37f607f725305ba27b1a6cdb7d5d6094812e81fba037758cbc2bf63f01a667d92424c75bf11dfb3ed3d5643e59f5b617bb8fe590fff7bcbb9f11d3effee89aa7db6cbf50ead586a56fcff7777c8e298fc59b70fd88094a1)))
(br 151
(pk 9 34 0x11055ec2b715a5f8bd8a3f22aec66649729d41dd7ba5d5fb225a330a1113146708c1123bbcb65c96efbfe6cc2e7ef987dffb752615be598504f395d2023f4fbf141c7c3d133e8a82ae6336dc64275e232132adfe119f6755db7398322b67348e36b77645fbe8b70a11c1db5558461f2e4fcb7191b38ce2fc54932decfda6916ec336993b936c49055a03fb92e5a72fdd9a6ce63b5359f69aec5f7416121aa23f13fece7175ebc3d87d36ef91c76cfb64dad397eeded847b7131a792c2ed7d0d575d1d239982c8f6bd674265417e8cfc6bd2c8ceba2c9084d07ec73690b3c56f9e0be3dceb755e088547e9d2383ef724317beed34370ad76151fdd62ff9b48e6cc323b7d4d9e92c596c82a4e6c8fc97c4b7658284633499d9e30e6b6619ff997da79938fc66e44cd337f8ff89e613f1473eca85a95578eb1eaadfe25f1fbd2799e6df5c8aa2ffd8179aed1985fc4e28e3e17c22cd134f1ccf37d59f2cc4b73cc2bbf6cb0d960d9c77243e615f67c5e691ec2aebffdd1cddbaf09d1c59abc96ab06cc3eb8ebf6ccfecfaa4219f69d24b7e65dd8bd9a2725a75164cdd2ff275b7f34f11d6e32067f69b21a75a56e9e735ab6687)
(br 143
(pk 7 29 0x3e15f6ba2f5d89d9be6168f5d723e116cfc7dbf18d360ea8f4e5c9b33cf3c0445c7f8fd3efdc61271071ae9f736df8ff2c1f193ec7f6e7d8fd09cc772ea0b356fb23ed054e07d6c5badf7f68fbbab7299765dfb839a44c5dfb3114f5329)
(br 123
(pk 8 41 0x3353a8ecc79b0d26ab13dba4fcd7b2094b00eab61c5c590141cb7faef9158b3a90dde1584e8e13327fc9d73cb3d78178b3eb43fb156a0777d56135793af13f5353a4b154e33a8e3fe4f57d9c9d49c164e81097f70a070f6d9a0e7119167eda0ebf1807e25317b4f2384dfeaf2ffef48fa5bd25f96bbd7b218965e415791d9f2fa46762d67ace9d09abd08bb7d8032db391c7beb9b43bfeada2e0b8a6029d0cace5dfb659a59ed3f12ce5e1599eda07f5ce35e659a7ea38f9e65f82e9569d0764596af208a64f0cace2ff89b37d97c866ce611735f4e66f95484b74f41d859f14df64715)
(pk 8 26 0x2cefaef96cfa43854bbf629948b6e38a527da212d80bea7919f89dbb214df6275590ecb2c9763dd79049786c54d0a96efe49d9c9b6f82c6232c23171fb17661d36cf5e712dfee4425d9ccc62cea866ff19e6aa4eafb2d63471f73aea65d298b77de59f64b0fb08521a748e0b19b180a2e9e3b90df64e3ba08961f17be9a2677f311395416c26f86482475207cfc08a7975c43e165928dc28a679fd89e7f24d4fb1aebe89c264766ff9fe7fb519a4f5b8a7d82bb80db7e77b72ce15f48e3f79c5c19a2e3b9d58f292ce535aa550717e533681df7763e8fb72c7baa333245336c7ec53b9f69ebb0ca0ade9)))))
(br 151
(pk 8 26 0x5d87b965b1f94985f63eb565b0c2f3d27557dde96448471fbabfa11882ee3efcdfc4b5f08296a70fc3e52871385be9215b6189d56c59f16efa7eab638be3f98c59d708bcc1f276994ebb25b65c59f15787366398643db916837dca8fefacb36aa6c3f41dbe65f15b95495fb05886cb3320e0b5ba53c17d66553fa7a9f5d9f7563fa1ad4abcf904a47e26b7ea377cacd2bb13)
(br 163
(pk 8 25 0x3f7f98e29be8f667a79484d2b0bfdb36d4cc21fe1c3ffc7f6e19ad098575495638f667e9c6080f6949d8a363828ff18fbb74755426bfca614b1f147a418fa0e7f3140a055d87ccd3b069b23a0a5cad42f1f5d9f9761fd4c7f99e4cb769d49ff9107cf65db537ffa2d1fbfc7b20ccd36c5014cf898b6e0885fe6d4c1f63a7e907f4f19e97d66a3a43178fc0bdec53edd977872fc7b31d9f2f9b4858d2c4f5ec968eec9daa7)
(pk 9 37 0x8b2d23d125507c3d5e1377b645eed4da57f6cb291e68313a566d09bb4280aab2e59fa463db3661433235e9e09c2e693ab09f96efb4adda5a533ed096efb3b90e1345b35da4b6cafb531fcd2af9b07e56479dc0bb532cc7ac4fab940e1ea126f2c7d9b20abcbec35d647adcee0f214ec4926137d2f32175dda73cd29bb00bf6feb73e9f4190a2f4f3d76b0d96772129024ea2561317a7fd82a9cedcf93a99b184dcd2c6dd56270f8f4feaf644973aa24aad9fb7990b2c26cd3cfb4af4790cd94eaff5f3e82ce9dba9b7e7d413b6959fc7a2725e7d362f291f8ed23d9ec389fea0c842f3338ffbbe69af6a626dbf76bff8ec9373a1f75c7a13bb1da1482a78e9fe219da6b2475f71aef48bfcf62ab37e52ee228fcea297fce814ef12cb1f71a131d78a596b42dfe9fb656a9663d3caac7)))))),
(br 121
(br 165
(br 151
(br 132
(br 100
(pk 9 28 0x5d8f62dfcc9e2f314b82b68ec6daf02a1c80ee56682b0857f43da345ee561aada292b1b37e0a439fb0e36f7d063d6131d6aacb957aa22dae20855e9b4ee1582b8d179890ebe2fb461b99218bee106c3acb94b987be77d0edae46e4463e1d2b8b2dda28d1fb5744c8f99cdde5f1ecf3bd5a2da08b6d1629923d45cc49ed39b3831b4f1cd139ed76b19f4b16a1917c9669145b22a1bc9476459ef1bd6107d98563697fb71a2d55250c6d4999246f7c15c94c435add3103291fb4cf622ab231d3c538c5f97c7b0cb15df366733258db5d1b9591d641e6877d360d4fbbe9714a10103d14f33f3b7eb3d7a64f14b18bed17e04429e67e5b1e98b4ec567d4d7ac7fddb4ff788bf2790e02faef90d8ce6ebdbcd2b71b39905dae2ffd90a7c5459b59f2f9cdddb17cfc9693e5ec7ec52fafc8ba1b34c2c321cbec536f9a56e2419b)
(br 80
(pk 8 25 0x1cd8e34dc5ace6c3fd01e8b8361d091ed2f757983e715179864c7c20c9f78decbf3ea08c36394bedbad41ee358fb45788f2dc6ccb34c4da3db5945257990516c3b0ad5dbea0bf6ec722a8de6bdd9389c7650e4346fd7990eb736c59635d699f4e684aa62ed2d85626b64c2fac7096e6e2dcbaaf35b852fe6ca355856528321d2e0ae222f68ec3e7e5bad45938b9936c7f586b258965e971e9cca56ff587124877adeab561d1)
(br 90
(pk 9 24 0x4f28861dbf9ff8f60445e3e2df10c90f92cdae5c34d3ed2897b729d03b4ebd798fc96c3dd83f9f077f57c611fd126fbcb75f8c3baa2ed39b5063db99a63db3e3f0fa75168d2fcb3ed17cfbaeab7fa638323cee5ed0b346dff313fe35991bee65ba5b583de137d9abdb44bf528d7febd191cc5bb7d91b4afbabb5167372b23d85fec9f9b3872f53d46078fbeb45060b3840204f95963057a7851303b225b859dcb75b02f6b96e7a2dc6f0f6e9b5c162c94a2f7b3cd36c4037a2d45f29363dfbfe2eb6ec6734076b638b76d35b0e5f4d8b7438bb4e538f600c6161cbf1a06e5653aba897d57b19dda775769fe8f075aea5f61d2cc2b6360335b4d8836e6cab845e8d2cc1b77a9acf97cf3d32edd62c7fe12f98bb50845ff1f1ace697ea1e7ff85c58d12d337cffbb27917f4c2a71e804f6cf87a5ae55d47c619bef07fb4be2eae7b25d5854a9687)
(pk 9 33 0x30a7b1e514e87d7c5ebd8be768b84a13ffc5e95e0325edc5fa688b4fb3e34506b5ac3d730a3ffdf0f43e6b8c75fb4e7fe1ca712e2ca970b956e3c70115329da6457797e7ed93648a21bd64131dcc8d216b5bb4eea7f8e6d66397ed329c3fe60f99b4d1ed9f398973da0de6416d769d7b6b07ca98bf2f77deb6cf11e66b8d29c6b97e1f1532e57acd418fcc72797d9f4e8f6129cd876c8036d1fea693ddf67c7635d68f62db5b4c8ad9327186b731ad8ebd0cdc7335f98fddb698ec7ac3b0a59f44691a875f10fe69112e4834515313f6b8735fef8efaff545ab320ca5899a420f1fb9591469497b0e79bef10bddffcfb4d1edde1ef3e20feb19dc823f01213cd3eea1551a775e986e85bcd6e15facff1dc845e3f4de146b2200d9f77843365fbafa883e27117f2e02efff92e7b398257749447c4850c34529c2418571a9b17a9acf987be00d75638142518af6c75eb18f6d397e06e0c76ef67c9ea6e991a9716418fd0937c42beb7ed))))
(br 146
(br 117
(pk 8 27 0x6ff1466f10afbfa554496b84648137fe645bb98af27b1cd0c05731a94eedb7e83bd1cd4d79a956e35451173ccf1eceefb5a33cf7de24b9af321b111df147db2055ae6f9613cfdbcdccd337cad12ea74d1b8a475a24b77da125cd4fafb77cb483c6b7f7b01028b5f7e58485e6ef36f8064a46a2906f29e61d2d2fcbe6d5abbe4f159de7dc1aa9f602c245ed9f6ee794187d8afa520a8d5d9697cfc7d5a0a024543388648ebf22dc252fb10f4de6e4f9b39)
(br 116
(pk 7 21 0x729a3fe89791fa105e7a0da79740cb89f843d9daf401abcf0869a2f2fa0ce4bb4509ac2a497a3148b7c94f9e8b62cf2bed3beed931449df9bf16e8af61c8169df717b1b650c06f954445bafd08486025145f8c1cc2dfb11ef03205e6ef0a00f177)
(pk 9 29 0x5d5e41b291da6c4d88b8236ef37d948c53a2da8baf90dbb6d647bf49b0a367cfdb450663a51f6d70bcc46c5ca5e54a3d76d079e617da795e7e5a4b8877e8939821dfcb96e0585d55e92e7e2d39ba5bd198a6d01e52296e1cad45d06478bde47e6dc6072c5dfb1b4197e81ca5caa57dda248844584e756798a36e2365f8222c94beea54f07ba2be39fd9916f9c4058ac2a5838afba146182b0bed6e2f292f8567338c68e67b8a2f9f98bca2d4568b3cf50640c80c1e0da2e4948bc8e6ce6001f15449313a7bdb0adb210ad1ec9e403a2aea64dd8be02cd97db2834694a6ec68f2ea0bdf07aef992c78a437dae62dd415b235c7b2922f91c4bee55ac4484f9289c6ead9325b5c2b26d141e4f1af911684f5a8ba0d7dc6bc218920ae2d65f6b72037de1bb0ebbeaf63324a51a2fe44e45a5f5db6fdff0e5f6af41b0968ffbc4f0edbe8eb4483ddf51b050360bc37fc5a9314db9fee63fd46f6b8b4e44f0ad6617fff182b719280abaf1f26982de89f9f2d49f364685e9ea6b3e3579453fd6eee79b14fc42f2551ed4671ca20a037496ef8b)))
(br 167
(br 154
(pk 9 32 0xaa723d6cbaadf94415c8893794fb8e66e1bb661e064dcdfe3d7511eee5e9db867bb4d23350b1f87a5984cb0c775577eac3d6680dd8626b722a4ad45aea9d6369b1ed977e9a2d6181bb1126f38eed77d8d8f4eaea47a061ebd6f555cd9253fd5e027d0393373dd9e6b3d77c7e5e49f4245fd34c90ac3ec45996cbb58c6a9d5d48f89047b598cd6ee3d0f6b4479ed511f36166f8fd2c0a393dc4d67dea05ecbb47eabb55d62aa187235bcbba2492e98efa223ba58ef1621f7c774787b36308f8512cbadd648b597991e0a3d2d3fe2c3eedc311e6b7b81106969b4947a1e89bc5f20a1597c7ffe5ab47b660672699ecf3c90bde43dc3af30d1e31e88f9e765da798b344b536d976a2deff4c67fdaa2c165abdcb5837997e059a9f745d3c0b023df44436891f6e5be3cc3b842f8592202437705f6feac46357a4aa69ac7eed5e3b3cb4c5511dc7d7501bc8c66ffc5f920643e5)
(br 152
(pk 8 25 0x4889784c35e7b97512f64b536fbbb43d393ee2cd22e21f6b184922f7b846dc43ec54225bc9a859e4966b5e8fcd64e5cc0b2a82b42059e8d7233666dda1ec4d585ec7bee62a455643624d9ccf7f51da8948c2c9625bdc5f392d1eb72435d9363da24aa91dd6d41d87c2dda9b124ed12f0b4de4c4e4ed358b10b590cbf99612ea83737126e4fa4a20b16b24dda881e6f0e79ed1eccd7157ec85638dd40dd8191e891d8f71620d091e8b1f20cd62daf7b8c59b275b59c6bcf731d3344d69b2bfc9e87ba5a6c7a6b559c919ce6a31247a6fd5e4376dc92d6b21fcca0ce2afc23930bdcb5d1bbfa16a5d0de4d6791f2250d1ce0723dda772a85)
(br 156
(pk 8 24 0x112eae11a8bc7b124c39a49954eefb9be53e7bdbaf4c2f23d57926e567d2b64b7ab0ac17feebdcba0d1615b7e479dcaa6f908bcc3ca351e486771e8f784d155156bc2b46f2f8df81cc2f7b730aea89794be7ff98a76bfdbfc36a26f0a95ca4b5a8514b874187db26b1e94af745d9e97622adbe71c8624a24c54fb036b2eaa8cf214cdb54bbee498563d73096f728daea9b67a1bc0195e41a58d6e57be1846e03a2e5d74c437d78533d454f95e3e3aa862cc3b036257a6d867a09aa91092df3fe5ddad90f5ee219491ef6a358fa4f9864331bdc2873bad18145f53937db8874f8e679ffd128d856ec3ad141f2e2fd)
(br 162
(pk 7 27 0x2af7e1189a5149f755124b6b244bdc1370d7cdf7240346213530fdd6e0f4865c3c971ee1ec330acdf701ff2ebc7922212f112d74a478721eb5bfd884d52aa8b4ffe26b10df2c2d9225042f61e062258e7cc2b7479137519a5fe21f44b6ba10d6964bf93512cd663170b)
(pk 9 34 0xf22270bbec317bcff8eeaa47b3e37f6e890fb0c8f7bad57a732dd2c869d535985f71abbffe4da3c9b0e4ea91eb5599c5f21e8f87b560e5dedc55df859df0f72ebaa6c7e40611896a2478d43d553ba9f76a4a0ff90277c7b937ff86940f3b8ee058d121ec727baa92d37166101632d61b0e955750f872d648c7336f3579ee43e50b516843e0a4dc2894fb5f945bbe928438754a8377fb69a0ac80f64cf45bbe68dabdb26b63e746bba8390ad0e985e1e892d42b62053c710f9bb18f618bfe1f6063db923941bb5095ac7988fd0c0a4310922ed57b1ecf5a51318dc1581e86f709ab74bb3d8fc5495aca745ea520dd462dd7cb7ea682b94b41e2fa3cf376244be732ebc4a730fa7179753f6b25befcc54784db52196a11ec71c3b7ea6bcb590529cb54b2328873c5716fc17b4b561cdf82b97fe2c5ef939ec8be929c885ef36793176512ed8f6436348cb5af1d8e5167bb45a6833344a2faed699b91366947bae469cd9f8f70a17b1e0b07a5d99124d1489cd6ed6962130c3900c19d6a2e5b8ac399287fc959b90ddee35b0e394b05635ed724d23314e5c96484375d788588143b976787e2451b2f08537644be7bcd90ddfe2f3d9efd)))))
(br 188
(br 90
(pk 8 28 0x3fffeebf527cdf3338d06a68657ac8bbd9f2fcbed11694ee65bfa8e4fa7d6f8d9db8e4a5acfa61f08f9f4a7b4ba9a85b1af205e3448096fda5bf7c6bc0d8706c593cfd3ebb5e52277c648d7320df514dfbff086cedd992fd852c5ba235a339e8d66ac709b4de2f07b036fca4b5763dff3e9222f2f94b0d9f6fd0d2ebca7d20e86c51a7708c325f8d5da53f114483ff9221968bd4e74a6152cb9c432c209320b1cbd5db84197fdb96e196b30c19c9fb9a5f064e384be52a56b26d9fff41727c1ee69ad6e915e927d7e4680bb640cbf2dc932c768a782eba685125f6cfd358b20b3b948f4328d016fd4b2b)
(br 100
(pk 9 25 0x1fcbad313d72bcb8b3e66f69e4a5a65a5fc645c29dc5aa77ad6e2f7b4928fa116a0a772ff68fdeb7145c7adf0db9a41d93144fb72fd76cfa582fed0129cb47b61578fd2ed65f6b7710fbfe345f905eb69b3e5f2d1fb5961055bb8cd8834b21768e6534f56896eee367171cfb5b9cdc506ba3661aed69abc3e3f1e3b19c748cdbe4b73b7f71ad61ed165ef69a6967fa285f6f9aef6668f9db9f2e51724a6b6e5a6c557a35eb5bbfc967a2d0acc5df45b3eed1fa35e789e66c35a59dde57acfa2ee36ed46b8ec8a6f6abdc4d635a58f5cc758c71bed1fae51ac0b098d4e46a2904bf494928f8f5c4efff9891b2e76a1097863c76d7228f41e9720b8b0a4beb25d6fb276cda198c9e63a5cc7160d8efb231ed44f538a7c3853a5a0b0986ed0a05431ce2e79e270dff3507bf5ff2b)
(br 65
(pk 7 18 0x57b8a358a96c3f2d6c2c39ea34c4acb1ebabcff917359ecba8f6019ffa63ca5a1168b70de5751f187177faf47b4f12de5176e47b539e7b48b8b7fe6c664fdeb69cd997e357d84adf937da53a29da1f7fa8d2eb72d718b)
(br 80
(pk 9 32 0xf214b0db2ed8fd991aab2d62034161d060feea8361c6bf21fa9af368d601a2c29fccdb4c5f5a7d9cf09c41bbaa74a4bec0c82b5497e9dcf25e3d914bab14b8b7ba8526cfc967d96ec76fdc487659f1ff6e6a4182adc325fb7ea31ed9f4bc1cc22fd8feb144ff30e6eea451edcc21bed5e5fa0cace1905bf2967c73e235539756fcc73989af5fa81631edc53f5ca34d93f661b120b5e315414fb9b324b5bf6cf68c38e7fff4cd0b37d0de28fdcbe7ded44d31c321cf0fac6a7fa0bd4416cca70d764d93c9ab5b7e31d7f7a7d38a5dad065f9ccda564527b635b8ffba9ac6b8d10e0e5fbb695b35f635cbaf74cfaa73fd146a1ed2c4de1949b4827763497646e7ebed12833bbd5866ca59ad88d62ff8bd67b170c616fbfd69de50626bd5074b98e5f8c3c7f619211f)
(pk 8 22 0x1f7dbd4fff058b31e99dc59b115587b7063a78fc5ce27a0fe2d8fcbd65387a2fad1ed8de47ed60f8c78f69c5db367f8863b90aa8369bc676dacc517ba87e8b61d2cba96f8cbaa139bd669a35e5ac5ee2e428b1f0ad78e7fa4c96ed9700b7bfe432aa5cff5be31ebc87bed7ac43364b29d14350d53c15afdeb7d399f4a7fb71d93fc9e731ff84b38b006f59e5aca71ce2e7f8d70e7d45969cc9ba9a42f594e8a12d668bec8c64faf3bbd6f20f06c7a4b639ff36eda3)))))
(br 172
(pk 0 0 0x0)
(br 152
(pk 8 29 0x6b1d63dd6bee4289135849b945d576cc26a7349f7abd6dc725ba4cdaeb63d93cd998e31ed497eab8b08b7b5871efb2218f8d6c46ea23e2d362d6f65b6cb0e63b988f10ce4d9e496ff76fc82892dd0b0c4d39986d5df186bb7cd2ddea896687c4d359d96e105896e33dde6df800f86d1617106c2c351ac63dbbba6deac230e37b93c3f991dc6b3b916ea631725cb536f35d4d637f7e8b31c8f3b851a248816f757bd5bf37ddeee4f61bd)
(br 102
(pk 7 17 0xb40ffb69ca4f9fe9e27bdca71cf643e1d93ddb5ab3fbf3ec79b7390f9cc280be4ee834e93c778bed0856ebaad9e4e53ad62d9080823fb8922cee3bd790c1f42cc9eeedb149a05189e5ad3c1d0b6974f1debd073995ff6ed3dddba50e43ed961e6e3)
(br 195
(pk 8 29 0x48802c6168c3240c034f9863ffbaec0b0f6b205f5448964f562c78147543981c2b7f8d1767b7263d91ad8e05a7cff3f1e6e00e3f32425b1c5521bdbedac63dceca2cc6f70edff84cd3d0afd6dcf51f31903a91fb7ebb31c59b3f0c87b5dbe425664c459216b23b13416ea87cf77ab1efb2060d83d1a21a5aeaff45e0e01602144d7abcc8507c318e1e8baecf52c8c7ea98ad58f61bd20387b8dbb25f1fdb94718b3f55d517166fb0117b9486a307bb4a4167bb59c73b6ec3ebd05ef0c30ad60b1d98ad58f228c592b0de640c1b014070531634b7ec6185ed30f0906f27b12dea397b877070f622dd62e61d2f8cdf502c39e01bd5382de361b7a5)
(pk 8 27 0x55fb49416b5228369b3ed4e4b23c93ec486fb9840884a7838856ca49b6383c76befcb7289799eed31ad1e294372914295f4a218b314b7f7e4161ae7b5d53a1fcd80975b1e72f9af1feb4168a054b778a34a30dd7eacf4598472bad6ae52d80877f74798586df9488da5d0986bab116d6bb2290efd5ee21014314ef2cf10bddb30730c327fe8a94f726860687eadfb945e52390796d6acfb65871442d8f6e2f94ecf87c5b639176b4e98883cfba90922c59166a7f9c92cc21f4b98e5a395d6f73d5bf1ca14f)))))))))
(br 154
(br 131
(br 132
(pk 8 29 0xe677c9eaff30a3e66faf48ad392d363da2d8a26f9f2fc2f1973d6ed397e7e2896af839ef018dc03562dce42b5eb3e3de6f07d3c24b9dbcd3e989b5bcff0eecd06a5e64561a4a128d769cbf679c763c9e5aeccbe159e6da4300ad9e7caef92d9bca21fed396742d629595efb357b94a267ce89f868deb787b02656b1175f937856f0accde51455909587418e451729594526cf62972d7a745f80f4f29c2af2b8bf129dc538f6a6735bdf568da9b0a6783c0a0f3cf3d5903cdad4d153631c7ade679f9c267c381e571fb1e0ab452f3d38bff)
(pk 9 26 0x419cd5bd415da4ebbc7bcf3dc7eba87f169b16fdac41f83eedf3570e7b30fe747755f912fbc550a2b87ed42cc3dda593bd882fd61b6accf664da9d799efda8bade9be53cd3a4efac8aef16adedea27accaef8fd175b8db5f766c3a2d6f79bbc7b259ef5e07fcaba96f5a7babf0d3a72a187598b4ffc61ab90cab62b7c7b4d8af1bd6f313dc55aa91edcb4c56797fcc796f78ab0f4b15ebc07e80b187fe9d70dab0f1645e06eed24fe3c4d0d52afe9be47bcc04a2dca78b56c5bbb58f7297e7353e0b2dcfcc2ff4f4dd589e5330c086a956146dfd2dd17ef03779a924d68af8ac38e47efa0cf69e58a371fe1e2b2299bfbe5bd78db8b1ecbaee40b559c717b4db99d2886b0f6f8ab574ea2ca24376aa8ae3f4781fe61b6edb731770b3520d91edf9dc01b09455eba99e3ec383d17ef13d6f53))
(br 123
(pk 9 29 0x6da7ad778c3c5b3ddefa564c561015ae2b3d66e895abbd4ad30979868aafff2e87b6e586457786a90deb9b6e01e12acdffc7b015dbd6e88cbb2372443d5c8f03e7470d27d599a3ddd6e48ff201ff56b6886eb4bf0ad5e4532a774c21db9495da222362f53e0b678e5121eed41eee4b2ebe84a5243053b808a64557865eab577bdc07c2eeaddf48f4e9b66d25bbd882515cdf0f3b9885af745972896d9173aef28abde59aabf58390f2adb9eccaba7cc4ee021c97d137402e61687ce98bfe25bfd753af71b6caaf6b224c5022cca2e09714e774cf5f84667bddde57175ee9e45ff7acf59cbccd8e65239dd6e5e602efb78b45aaeb67f8e79f30d03745c5fcf22a0c01b3496a4933b7758ae36cf9374d914e6cf4259a43419ca74bba65bebc2fdc96f5b1cdac0caea241e4b4f7abead5de079ed4fa6c6b9cd687b4d8943db133db461192b78f61e68b114b0e19e7a225ddcffb1401c589b2d2d915995bd9e57399bed3218d7ffc38018f67f9fe0a1ed1153e00d9f344f71645ab85f06e5b3a2075e296515f14b667b587b6d2df871fe7)
(br 110
(pk 5 19 0xae8652554941629624780f0b2a8b2b7f5915ca635b2b2d141abdda6b6a677)
(br 119
(pk 9 32 0x6b3966cb34070569d847ec3abf18cfe51f396463528c6b8fd9e80eecc0587347b6c816f528d90181bb5905317537db0843e5c32b8ccf295cfffac176681b59ca3fca7ea8dbc5317e461b593b6e1adbd2c5bd2e246b033b0caa891a901a938eeeea9f4053c636fd86de4a106d69625ec9a9ad34cfddf1ed8739a2c9ec443e9be77ac10feaad226faed6e732df0b1e35052b8878206e0b37fca5249554772250c3c52b51fb0e9b1edb2353736f48d160948369ad35b355eb7ff81eb78f6551f8d73cff69bb3cde02bbf374b79cfb237ec343ff4502c9be77d35308d754b65e484b0d84a5de6db949214dcf917dadcfa167d5de92c1883f5301fd79015d3bb9d9a1b6654e80c9f4b319ed236b0fd85068a4dfac44e7b1a7b10c15f1f9be357d9495edecd095df1ce6d06f2d361cee5bcdf7dc96553bfac73cd97df76e3d6acec828d6e5566459c7097dd9a57218f6f2771966f2dc3db23f7dbd6d666bbc0dd7ab7ff80bcf27a8f53055b)
(br 85
(pk 6 28 0x3fcd7747fdd553b8b27f82dc76197409b62d3dbbdb25db793ba222db656f779b4961d78c6fa794fa9328ba3eb7fafc9031abcc7e8976ca245)
(br 188
(pk 7 22 0xffcf02928d5818469d17948f6c6299fec7a6c9bce39ca5ec12961baceeef8338eeaa5986c94a7464ff9be05132298f78ab5f237e43f2720bf95876f3b82c3c11b5bf92ebc15a84c92fd4d37aa06246243fda98fc19fcb72d363ddb759495512c64b8b)
(br 163
(pk 7 28 0x6b7f9be3f7386b8fdb2bd45de602e54496e03cefbb79ce9e51ab87dda0fca4b4db8cf5f6b45fe5f5ea2e4f2f63fe73587ce4d3792d21db994e6c3bbed392cb7d926e3db34e397fbc2d0064b2ff3bb42c37edede2b8e38679d3c3e2d6b2dcaeb31addc6b9e7fbd614cf02fff53)
(pk 9 31 0xd96225a83ca3629badca1f2abbb115ab59699376f2f94966d95177c81800cfd3640daca9a865bfb625f9a2517c66cc8cc579ecccd332016a38a1ed116d72fda6601fbe91b922d7f2e745d6f448fffc27cd9ec3597f6f0207d872f9bfd97f8c99b137b67e4cd2a6893ff4c3d633f91fa2ed90fe79368cf6f1ada652892eddc9723315367b10d0312fb625f9bbf3a79325d9a9a8b8569d77c96835bc7b01928ff07f96064dc0fd4d9f679cc9e8dc96e77987d8c7f1645b1b643eadd12c273ba57c567c6cfd3f0177bd73662bbed367f9c9e0f3e7137c3ff89f27cd64326539b0363cd799b2f9dc3e35cf4181ed6c47dcf39edd9abb72477f9f09169ef5a29ce02e692cffc527bd6d3738fc0ad634f1dbcb51f3ba2404037626ff31ecbf746b0fb19ddcef336cda3dbfd0dde453907cd6d92f8f64188c39d4cdb77de6ef6307316c68966b321597fce79997b663770e69a6d22d4580cf53658ad4ee6b4b106732539deb6653a4b6367a29e46a14e7d3ed087e56f48c19d9e8b38ec78081eaa72bb9a7b93ca27de679bb187156f45acdfd5124952cf21f5d9c81e81ad))))))))
(br 163
(br 132
(br 131
(pk 8 28 0x3bfab71c9c426543a8491edfa37b5b724261ed05876cd4f228d335865b52b2a89a735a90ddee50fff89e0b39813155cf3399f8c2020b2abbd172fddf25cb84a2f5346bed6e48a95b94a21f5d53614c5f58cb4a5ababe91ed392daca2a50948a538591f012fc5f7351b3e63c3fc45e2ff3c5f713f7ac59b29ff871ace5cb5e0e50dca3bce4fd9bc2d43ff29329f53d4a1cf1b2bd9ed3510495ae6258b3c56b0bcb42c17a8be8130811fa197130facbf0fd964f8c7a1b4c2314fde1901279485684ff1c96e392bad48f7f77809c70bfff711930e29de579cfacc7b98b595bf6f)
(pk 9 37 0x13e257b6cb0e3f187e8ed4e5f98cfac5511dbbe5a00c96e667e698d8ab53ab4a2682ca3cf17a2477e14de2489ab551037315298b07f465dc9df230bff4cb5e5be6f03ff7b314a131421fa1eef67c1671c33bf3e811f8125a78416fa833350e79becc94e5f8fd3c9b32bbd4a02af0ff9984c5c979a949eaec389e5658bb22d70982e7eb02d7c29189a237f56e39fade661653d6236c95fbf309f808df4f1ce96df75096fb6f495c6d9a00c8671cbe2fcfc0bf59c9b22fb5bd65d78b1e39959b46b36a6db923c05a662a55a81cb5fd7ada732f797e21731fb0e6f871f4ede07d8ab5db37ca27761c25314ad593d14fe132b0e9c730fac0bf404161952f683f4f77905a2a50541bbe5aed26f3d9ae53bcbf13496cd5bbb594d9fa4de7d870fabd2b36a280465c5f4f04f7d5f2fcf581c94256a6b40ba63bd69fb1e2f21992e5632949b3f0fb94865a0a3969dbc0ab7a0d097290d8d5ddf2ddb52bff))
(br 159
(pk 6 25 0x7b94efb3fbce6c3e395bc80cd6aea69f635b23509bfad157c78096f4a5996ea539b729b651e826dbb3ca711b35c5eb)
(br 123
(pk 6 21 0xfe9ea51259f779941536fa2cad50e8b4513680367ce6d6451ec5ef2b7a6c3c25668b7d67ae25097103729)
(br 153
(pk 8 29 0x1f6d45eef33c7d4a19babb4a72ccd6632d68bb581fac8f1addc77f29c9eb7f3147ad6b37c945db0377f95c3c76aea5d7eb65c9b777a97ec080e5eea1e26bd607d2be9fd234f3e886b6bc6e40f5ba1ad7d16b8bd43a8427947cb159eef41deb71cd64bafd628e5075233feb2790bebfd14fa5207a7c49eb216367ca2fa49a4645622c3b7263ba93d5e394b1853deb7df9b1e7b87b45c831ed6e53909becd2a91486ef7dbd62fbd7f569ebd33fd077d29c512c613f7f949cb64b5cb77d294985f154fed692b0b01bee77a19ee3ddbeb49649d78edb0e8490c975e6f9cd1bbb3229ee018faa4bcfa537506b5b85b356abc5e55293141a958721bbf3c62dd48aef1792db24f518d)
(br 174
(br 168
(pk 6 26 0x72a19bffaefd1120341c5e1183391e352194fa37868795428db1bedde8dea7c3c23755ca478bc6a937b969839fbda791b7bc86a73f966193b9f5bef301)
(pk 9 37 0x14d84f296bee3b1477262a180b59cdc91ecef215f17b0eb51ad99ff49f03ede9198d14b7b7c515a915c6ca71fbbd87b707c0f77b591445b790809bedcf54e5affa598d46b6538e0bd44512d1adbc1f9738e2680abd3c53ec83ffa651db649e41529f6dc4ff3117b79fd4a4debe1b57c9ec671cffff3605a3b37dff46eae283f6f2ffd3b9de8442326e4b7979acaa9e25f1e269dcd497f3609e697ec619751a3789ab71af7e771a84606dbf60b032ab7277215188d966eaa37f79c96271c32778660e57fdbcd093e8dfcf05b72918d4048362757ec4d066bd3cafa5ba8fab7c51d93748ce380966c7bbc8a63f95e61373b3596b79914e6b4f73b8d5b3da728f2e3643c51055eff06c05b5a3f4c53f0ef208fcfe03c6e12bd6b3960e5f798be9bbb637cb7af8bddac66b4f03c9e6a720130e8b47c048f57a6fe9665138ef314e2dfb28a7884bc4ba796ffe2f2a94e433ffe81ee380334d2cb757d3404cf422d3db59deb72187b3fed3b453dbf94ff5eb3ca735a126251728b55443c517dd4b7a58d))
(pk 9 30 0x5b83fd6838ecc582f3291081367ec8a10dbe3cafa512ce5fee57117dfe5bcd1ff2105fd96fd96fcaf3f0f8a56e0b65137fe8a52de9cc353929fef21867dcc595b87f0facb79b4be8367c7ef58e4bac24b7a790883bf3d6864dde6d67ac51ba87ecf9b5fed91cad5ca4563c06dd4a52ee3ba6c537cfafb4c7a0c965efad363f1c93c7b1d8cbb2ed03d6f25a0deb1c97d7ad65bfccc27290fd91e3f29770729b6c88d144da781539eb023f59c9493cc565051fbb7bd66529d87399adff756696e62a03dd5eb66d78d64366e3cba81f11fad08a6c2526ed8fb9735bfc3fe60f72f3627946948ab44f295c6de431abbcd953bb6f3047eb2296f9b72a5e0e07bb5751fa97082c8f0e5be3db0e5f668bf5e02b7975612f8fffc52baa5bcc11a299f9bb726fbcf5b03dc87c2e30cf8b7a7cb9c73166caf6541dde1aeea7e367eb399377a62ece348cc545258e447173dc308082cba8453c1ae9eb48a368f8dbdecfb65074daf5da431a84f0284463939b34961949e9776b6446cd1c92d4f9efa8d))))))
(br 172
(br 131
(br 132
(pk 8 26 0x3be30af4ae5fc5ba8be520f368791e49bbc2229d48d19e0dad6e5795f7561d76e65d588be9ea52effca262cacff21d8aa7ddf1ec1473bac583d9cdac15a61f36a7517da07a28be0affd2369ddf699067b61c8a6d258b4c2a5ad913b5b937c2b88bf5ebb4ace43920e9a35d9961d5d97cae43095170aca2c3a74d61f25fff94bd9c3715df61cb473367f9449ea5d931e2f5ba2e4992c7b35b0e2fdd49bff0d70f0bd6ea5a7314c5c32973309698aa5a7e215ffd3ce34a52ec9fea36f)
(br 159
(pk 5 18 0x155ca3d535b22be3db3fe47bbe24ad5a22078d51d80e64930376e58252a5)
(br 146
(pk 8 24 0x76b148b4d1ec4bb78fda65145808ec47ff872aa5bdd99c37fc294d3b43ca28676a0645ce852b7c36ca468b9b1febe9d63c869b5a63c6de9dd5b916a74762198187903ff1c94e629f94fc8cc3b5258be3d94ec893d863f4e96b8f68b66c2fe2ec8f508537525edf5e458e3fe5649b3b45dbc252df7536ce33a337dbc03389c9c7342fb515fc9363f66b15c4c36d8ed4e6d213156fd9e5)
(pk 9 25 0xf5e45f4075e97212bb639e2a5944fb39a6db21f61f343de3640710fd96f1e96dea8d872c5291f9448b78e50e94a4dfe2f6fbaddf64339dbcbd1f988f63939b587dff06629031648717051b2dce2f108d9b37f8c78829ad81addf6b5e530e0a3d2f7c5aca0d6afb1c796bc0fed8c5ff71315290e0e3107a294f83ede39612531cbfea203991cd54f2849695fbf61bb4bd3f09dd9aa1ebb7d9b6962d49988db10a6f7daed6a2f49f63c42c463090f44c8dfb7f94933951e17aa80e117adf512de437a76e0d47874c9939235473d644bbc7346c80c6b3d127fb719caa5bd44e5498873272c244b2149f6246c4209aa8587443865ba3dbe2a921ec7a1b868bc6dc240eb0f1327694cba8111e218796443424438f76b12764f81e9328f5421aa96917cb2223b794e5432a8503dca3d87e6bb7abcc34435649bd3a299862647ba3c045969c5d5c4673d8d630e3c40ffdeaed17ed43e856a4a2fa9be4a7d1e3581b91e933c9798aa262b10d67b62ce9257b9bf61618beec8a8b4b8db45dd753))))
(br 123
(br 132
(pk 8 26 0x2de3db341b2ec8ccd0ed6c5af4574f0e76f5c8abb7879762e61c3e893737dc6cd98924353599398ed87128e606ffcb79ecb73c7fe18303d144bff93a1f6e5bd06e2d1279c8438e65ddb66a12c3b3ca2837a84a5b8a0781e27b6cf60da754b76246a4a5ba1c87b58040d83f3e56699ff16c4689c9ac9708b35064509516c3989cd2c778eca2d62ff16e5a64561d5e8b011edb45d1798c5b157643259b54d69a56b7c94b7b3d9a30ffe5fe2c59b)
(br 146
(pk 7 19 0xfb17f354dd5f4941b23cdb16837125d3d9e7bce25e459fff8a53c4596dd4eb8af1c96844bffdd81514e22dff1ed168929cf1a63f0ae7f77fde4d3026e7bd3afb03fe4dd3bb7842b47b39d34389c65de717fcae452de9ebd1483d699e7b66becda8b9b)
(pk 9 31 0x2ad0ad1095d768655b2651716a8d9262ed0d8a9a2900c5f8b05186a5eb0eb29626de97494c3512370361328b5d8b24553581a14888bc00e740de1986ab8b8846d8d540c0db0e24437594d4dc241b5b787a2229fd105b32d641581baa269890317ad4531b6ae8b9db7f8d55d651424603ff2189e1a15d086700db58f64545a445464882ab93786aa359b4728f0f0855cff2bb0edfe782b8a2e6fc6aa132b168d69e4240647bd6af17ad4c59969a56f7108722161d590c8f6e404c4a5ad162b9ece1ba69606e2de727ecf209884a85d98967600771084e76f9706710c3d2510ad61ca21ac5ae39425abe55086847c02930a65d4a1298b0e2f7146e1f0d6840324c1e0ce92944aa818a21ce99ac3ef53105892def598bc4f66e4f2866cdc9be9b12414e31bc58e6f2a682add095d8339884a3da6caacf33d6c6f04a4257b2248add762495c8bdbc899b24d832e21448671054912425e5be940ad0a0d9145d5e8920a2d8b9e3166d899ae25a5145f92de834595d81aed6e564725a4d8ade43c6b1f916beaa26d7c7f2512fc4b47e7bff1eb41ad1eda6dc9cd361cd9b825ff06729579134a4db8decb762cf2b81ed64daa9ff25017bdd)))
(br 119
(br 187
(br 146
(pk 8 23 0x495df06c1e35c5abe16bbfe47d0cdf14a78b476cf0996060f53ebb4943e5f69f89fe8a69abf9cd3794baed4e5eec94dfb16a0d4fad5b2e7635d9372fb98df14957fe2cc57398b252294e4f6c825665763db7e5fcf9b327c822c0c82efb9202c24f3caf811af317ec83c18c962e7907ccaecafd93ed6ea6a6d14a737ed3b65f63e41b9e68e653add0dc2579313e57e6b4c9ec68b76cb506fb4b)
(br 132
(pk 6 17 0x3b20dbd9e1f10e0d7b6c95e416c8f6d666d595e41731056bc49b66b11ad5f2b2dd562f6c946d8745fef31014ac3ea5764d857414b0f9ad8d16c3a555790ca5c70cd95d8dff54f)
(br 167
(pk 8 21 0xb7ad475975dda7486419e6ffee2b46febe9a2031326ff0334f018861e1aa554ac5a95880dea968225bfdc52b2aa0e372bdff161fe9bc2541b3569bf9585e80cc3b758b504b7044828366a5880e46639b03dbf8b091dfaa89777252dd4f92d6a62a1b652ec0d162f2a87d48ff292d64aa4b725bf16e6875936efb591db65877f94dcd413644cabcc11fa6c54caa0f29c7b0923e83b5075b0eaf5ab4cd9add064129cc7fe73b78c8ad1fb4da70943e83e210d2dacb89c6d556133233362c4b30f37767120748a9f230c80cbad4b0ee6b1)
(pk 8 24 0x3f4199e495687bb671b7b4cf2c4f2b7a598255337b7f6259ff9b7604ab55eedbec9ed67fb883dded3bec646f79a8203d0c7c2d6fb8d8862370621e29b35d985079a04cf7a9312bc0de8a4711fb3283febb77bece72b3156a48b1f84f3bf61a1b4cb7f7905f6622d5fe860f8fef4ccde393769d14dfaa86b0f77a59c95583ca755330af48d8538edfeedbbe9d433993d8c9b9b3358d9a5b4c82639e3669b2f7c9e5cc7b27b64bdff192d65ae99e43f9b410d686b64abef5aa5846fedbe2f4c7fe779fb7dc6c3f1633d0d8dbf137a1a62fb9710c7f80b724350f0b4cc0fbcd662fb26d049eaf45a01c410838bfeb57d9ccd72b57))))
(br 159
(pk 2 1 0x1fdfbf)
(br 171
(pk 8 22 0xc64eb0e2eee73e6ddf3724b07c597cf3de1324db6c43d4c86bef8a949b4177c9666f91f98b87077c6eaf64f886ae67b92bad4c265cacd011aa3995ca74513b9a3e39b3764719d77c961aacd20a46d622f8a5777d232f93d16564d6832936da9892e2e322fc8868bfe5298a22cdee4bb167b1173a4b796cbfd74354bb364510eac3387e66f17d93dfe7183318f8265adb24de78ff20d5b651429c6ffd4cc26238d0cc45fe7b2f780c3d8d589)
(pk 9 29 0x16b8a435872454a46e1a61f725af5a759adde6789b2470cefe352a924d27ddb2ba0c5ad6fb4b0433b61d27d6e965ec1b8987fe570eb7d9cede5aae9ec9d3b341b66eb2d7fb0ea746cdc92c934e80317901b650316b91380c19d1b98a2df8d2d4912c343c7efd79366b5bf030861654aed43ac320c4bfc9346e6d837136d90996a696a21876cbb6296f94bb921a5bedff75e3c57d346a886aa8db0f2281e07ff96fef579876d4c353edfb647fead4f94e55bc96af36e4a6699a8721bbcc50cec781badea510cae9b29710871bad31b24cdc107f53246d114d917fc61acd6a65a76ecf94649b9c6928f64b133732646ef83d82ecdacabc66837550101b86700475dbca6e82690c14b443f56a61327ae780fc652c796dd6bc715348c83ca62a0caca469326c839bcd4c6a8daf8acde5645e1aa4f7ad7a431f83d991ec965b6f59b915d980833b4d47c84bb7b0e551edfee292853ffa6618d54e9ffca29ed937eb3943c8a1f8b))))
(br 159
(pk 6 17 0x2df4f8368492afbbc57e50516fd3c3b64b5df53408bfede72a94229391dfff495c5ee3dca4beb7e7a966d78e49886bb173894b37ce6b)
(br 71
(pk 7 28 0x86d4ffd819ffbf3992c3b6b46f739043f1f277651776621e377cf27b237aa8971207c83912f92cd6a68ec35c1e36cb0345f3c5f40c0431592fff26b0990c9dafca40d129d1ed17b78f3fe3b766ed2063da74064a5bfb6008f9ca47ffade558b183caef98a1ec376a8751651b29015aaf)
(br 103
(pk 8 23 0x392d7fcc3a695ce5413979d16c645af98fd30affe3d9159ad30063545f7172f68af27c7fb172999c44b5df529c504467ff31475b32d3926ecddff200ced3db184dfbe158e47e92b0ee31661c7ea52094bbec673d90fc0841f25fcf16b8ba605fff6d7c5f2891ec297ceddf095ce55346f4ebb60ad963664059ea5209371ca5876efa259901631ecc5a6a545b3e9a0443b2fb379c877990e78986c52faad8f17ff84de4a216494e8b76d27f94300e84829bccca5a9624f23f66f55bd653b3276ef4bdc623e4f80b89a6f2c5ff06a97a97723245a9bb9dbee88bc6929892cc553a95eb0ef893c8af7)
(pk 9 41 0x2edac763d92d2577c1e0ce2d29dea04cea6ab22ef946c871edc4b50676e47d9e5f769ad03a1237aa8ae5321b810b7a1c2571ec4287013590ce0f76b6443c4153788442d7a62d2acf65fff000ed5bfc5003394310f7235826768885e39354ca36cf458d7a2d65099e54914f1bcd1b001a4687ca1aa26f0a21e094fd0e801e188680c735a8bd990e52c87b7987549cb8f2a84dedf0f5280fa1ee54a4de520f619564f98f2141108844b00f6b94968f6d4d99bacd4dfe6b07b04a44c97667a2c728408eb08de9d627c050da65f353ff10d46c537199268db0dfe022fbac930990d50674592ca6122fb112c1d61e3f0acc930d494c54983ac779e5bcb5c4325829ac7e720eb29f9dbed538c5887fe21f7d1e3fd684af594ec63f03d8c2935e41fa98a95acd4e2c10b987f1442d6ecc07b46b6444386e0ad64e473c3999398ff6457cf182df6185683c6c3c76a69283ce6392d12ed4ffc54da6bd53477160253a9f006ecc963db1976c39cce2bfb25d8bfb35e45f7c1ec9791cf364fc415d8827e0aef9991ec3caf0239316bcd)))))))
(br 117
(pk 7 22 0x33e71f23b83c49f928cbb57015a722cc75b324b26e9363dd98ec96f2d34e94f8a22c45f2cce6b1307b71a5152b445a9e20cb4d6d936a748a77b76080829459925b17030cd8dc2e4a124f68a95fc0bca8963)
(br 159
(pk 4 9 0x15eff5b89a1f68bbc150e57)
(br 123
(pk 7 19 0x224dc8b5fe872baec5b17af4e83d9ad621fcc6b95fea9ed325c3554d07aeddeb79ad0885dc8a624b06bab1245ef2bb4f4698b4c846bcd3b881f103ede8b3922cff21cc51627a5acedc4f9b)
(pk 9 33 0xb76c94e4f0dfff67c82896ca943e31334df21d08294e5110a0a9453b0c3eee919fe72f969ea7c429d56bc18ffb4f162e570aad4f9484efc5d8898f4c82a566b586b5ab0e572d429b28a9516964da29fef229cdf72b0527d172888c9320641528b74b770795c87b78f28b1ed3ae4a6d6a5bff905db624396640cb75a893bb4c8ab79346216ded56efb1141b3e555d621d659aed8c525c0c421e26e32283eaf4395d176a649a7dd42b17516a7903d4c9308ceed3664e61f16b594e37ebc62e11ecf38b7248694eba87d08a79b7291652a7abca777a1c43b241abda993e2e27a2861ae386f256599011da95fe269064b6b10eb4f2354edaad3c4f42d3b79094190d6c8b7b5bfcc51f1ad0977ebcc46fa14de1b4dc95284a30dbd3c8a8b578d05f21d8a771ed6b4c28a1dcc1fff14f1715e4be294eaec7b59b921f89579a4b95d0c6a2496fe1694e5fb14b90ad27c9bbcf0ddb21571096bd4d25699145bc56e2d3db9229c61a9d276f213b205ff842878b0b70c81833b7261a1317256f4b2df371ad120a2ec64f39))))))))
(br 110
(br 151
(br 195
(br 141
(pk 5 21 0x2597b490dd2f8b2527f698f46ab77f914daef729ac054a5b)
(br 152
(pk 8 25 0x2456a166b3158e81c8f59c2541c84c56e31c0b65de1c82cb83fd7e10131f51640b19faf39af4d640a18360bc0e4c97b707bb6b610c9167c869082e3d97c939771b6cb3263bb6bd23c593fdd8769705df97a7f0535a6e058b2ef5b96d5ebb7167db2972f9a92d765c23229228b1531ab323b5e98e0f6e8f65e9d008f47b625a98db97a5912cb5fc1cb10e6ea5c9b8d56ee27f6ff48dae7212b0e896fd991353a3d975ac7663af4fe2cdd81631020d96baa3db39e6974674ea2d9939b1ade0e39fae8814bd032b)
(pk 9 29 0xea92f75bf2ce6b8b47ca59f18f0d28b60c08c3799f59dbf2902ef25ef62f6e7da059c984392d3fa8d77feaf665bf0e6e82e024ba6e12bb4afcfa96dc2fb0e0d9f30ee974f6dc9cc835ee94ba7a2d36acebdffb585134d301055b96ed1d113b9717b3f74430acf258b6bc4d46f2aaf56a7f528bb1bf941b2ce070975cc891fe26a4eeb58d7dfea359feb767d4a08a5c9b8f6735a2f31b136914a5ed7794a0ec7ad872e18c4b74a0bed0c383636e07adc09be2d42dca3da12cf179880b13396a2f5bad97ed95ed4a3019685988939d213160502e552e330d163548b16e97b42f5aa95a5164b5b81a035e17b7ee94ac32c81405e97b5acb65cacf52297b6ed8e125d245e376d670f80b3e0b906b4398d4e8552b32d167f11eb679586cf082e0b013d589ad7b1caecb684052ee3af41acebb6c98a563b67b4af5eaa7)))
(br 175
(pk 8 25 0x1dafb167d3d58706163a60680d7583cca2f1c48316a4450d93a45551171f8c61fb663e36cebb18cac3bc2ec9aeb18a37fc66a6a5c45928150588aced129c68622e56fe18f8dfee3367a97663f5088433d0f1a0c53bef1b5348634da7f5da575e3d4254ba0e6d688e4234332a2d4aa68873c82219581b92b7f295a622638d4ac53b698e6b57969fd66606e29b1082d855ee1aa54b816cdd7583d935a7d9d6c9095edb2335353a865f8f55a9b5782e0b1ca080993219018cd1ec798f74ed3f8e4074155e8b2fb1fd18e6c4a0517a2f869da9ba6917931ebf4cca46505297b5eac4b33ef10b516ecfb2b26c66536717a39ed622c549536e23b57954b6370088695837f5360aa70f1eee9)
(br 180
(br 111
(pk 8 27 0x597e72c453dde437d13cf4352ddd3d6351ae5265135f5e6f56ca2c9f5e051a937027d0d94d1aa2ed421dd412dc2dfb5ed966f01095eb02a0995eab382e4ddbe61390ac65f06ce3dab3baa6cde8489a025a73775588ad4821282e4fe367d6220aef6cf5b15f49e12b3c177ae89dba50b6034b27f49414b3a2b86b4c5ff59179bd4b308c069eb5e8b4edd24fd29f594199eab5374f19404866a01bad8b606ff5756749718b3855ab1ff)
(pk 9 28 0x523fe3429891484862c8d6425febdad4e384ddadbf2a9378ce37191a764da2d3a5e16514a513dacf43b7f09ec3bf2db46ec127fde7070b78edc4f35b4508d6f31ea33904aafbbb58642527f1a3f6ed0c3fb440d5aa24a4b7f42b212080b7c3bf582ff54c76cf9fd6a353a8b1eaedccc63db38ef851ebb54a6d2de0ef5b117b45aed48f405677acc65f2e5e611a797eb50ecd6b41ec0abed673a50f416bc8296170a71b8bfd9e0a8b3f98a0ef532aecd411d86e156baa6cde26b3d6e24cb7cf77d16d3fd6c817dce2473c88ff16b4c8999b93d89a4b1299bc169ebdb88036bc26fdca06b454da626f9e6e5057b6b7688cffe4b9b08b40c7b713ee399e76178b50e7443c60563b3dd1685b080959198ec5e2d3d89f36d90818ebe22161f6b1dd3251a2a90a9228b263b39758815858fbb30cfe428b3112682454daf1cc921840ee93c165fa5acfeb126c64d1bfde0fe932bdbeb57b4dbb5c5b2c7f50739))
(br 185
(br 111
(pk 8 23 0xbd754bfa36a0d907d6df8c6876e7ae5635caf2fb1ebdec9943d2f70fa83902dff12dc9f8627ad5681606e0bb654612b4db917bd6fe315227c1c622781538247bc0b894b1eb76feec1989bb1d7b714f13585deedd295ef517ffd915345f393d6dcf518e37ad8e2d978e3345a4b8c7a525e80606b0ef65a8bdb28398e9b97aa717f89fc5f5e9c6d8e9e16ccc1b34ccac70cf225f3d52c393d2bd6ab45a5b52475eb61c7ac44dd3c3b5385fc41d02e9b712d3fddfd)
(pk 9 31 0x14a30afb894e2684ffad66561de613d6d168d22802c70c847c6ca707d95b967f3c2f3ee7d18b6347ef6ccac34a2ddb922ef096192456eef21e345b102cedb1fd2d29ddeb733388ca5fc66b0348248b7c4f35c98eda7c1c4f52b7e41779223541d09df8661df4c7d67db53faec6bdfffad5b22896c76c9721f0dfadb1df45f212c744847d563d869484f7906866f8c2b4534aca52dd9f4fad64317abce6d97f0d63fc42db5a9c840b001d27fefacef52db8bd12fb6b6437789a35fd02634887db77ada2ff46a8ddeeab8e36194ecf9fc05776a17fe9ccf4bd25bfca56e6535209eb27b6536a51d9ccd602df60ca54a41eb38da27dff1ccf453a0b10b78c3dddadc6b070b44f32b5b1a3a77dbfd6c80d63b3e4886d6b6227c1ca5bb29508be7d27b5b64912141c16431798b3efe0d75dfd67d076c87f896ebb3fa6d4e2d0f53c910581009a85f4f41cf0b80b9ad3e56278edc684fc29659994aa7da524f9b6c5de19a349665244048253a18c6dc89351ee4c9b9fd2bf5))
(br 111
(pk 8 21 0x2fbb4c59ec6af61cb7e98c158722fb58e41d9cfaa727de88b769794e4f2920b7e6fd8ee2c69b4dc2ee9575165e625f292093d5e765d2ce524f4591e7f69add8cc55e18af96dbf01699fd76125d0543fa63ffaf4a7ebb57b20ad5070561ace2cdfcbd62a52f6a52d9fcb34dcc75bf7975992cfdee2b741fcc1d8098debfd76cf41dc56e6a5d179c55e84ad8158bcc0a7aeeb1cf5c1cfe055dbb389a9eb0cd4b1d9cfa02b57ad86ba929fd68521405767f713beb53c27bf916faedb15d96c4f1d8468a5aad01ed391b93ebfad59c141b178ccb3b13b62f52abc6377198d54624f639675dedf5)
(br 168
(pk 8 26 0x2f503b7e0f86aefdde2dfd45bb5eb0ca8cca350d6df2611ad40cfe82e4de346a9d69c74dac5664254194e5b24c174b137a06b3bbd499346a3ad9aa9b2d76ace5286a56e411e18a554430fb118fae318f231ceec40cff39bbe390587bb510f18933935e3dfd23cc65a91a5c257b3111e9795e54c4b9d769db9b29b16168f52384bd5169b4133ee21f57d288489787db1ebb4fb36068d486c6e8bdfadb)
(pk 9 27 0x1eb16a5f5d6656fc0d05a2dde1eb759ccf19b8b0eb396a8dc621db8178b2f0bd7685ebf417ddd295432e4c1e84a0ef32f98ebb778b3fdb7520f73d675a994c720b114ac7c6deb215b92c4631353eb3eb77f8d5fc7adfdde83bd4f5c9acc5ead4fe26a8c7f1f26cf4825defc633b21a118643e4f39fade6353d79f5ba942e6380bbdea9b8766338d85d7bb4aa7a5b07aeb7690b72b4b5bb16bf84bc77b4d8c731f762f3f90d9fd107ad33f85b8e2dff16bb41a0f472169e5d60bc80dbf6f96a4ffd2d612d38b1766389a06c2546c383c91637fa2dbf027f82edc5f1e9368648bfc0d216e56e02827fb449b45f259f38e26adc8202a327b1168b7f4913f98cbc8271d5eeda512627bd716247ea339095dad3eb7c8631df6bcf5f98083c7c5f0876eb43bcfa94c466312f16b1c567b48331da649e3f51fdeb61c5b9da590ad4b5639c71058809add)))))))
(br 154
(br 175
(pk 8 25 0x5ab0f16c4159bcf512aec536648684b105d86df91e61aa522d3a7313a96348b21bfe44443d38861bfa2742bd41b5baeb69550a64582e556cb1eb75d94a53ed11745feee62b4415864a08a63ff8c46fd05c1907875aa95874e3b0aece6d96520c45d206fe90dda7ae168d9c29beacf6f0bff46aa6b4d79a4148a05b3adecfa566c0e7b4d4c1ecf05fac352adeaf16ba2aceb4ed139be020aa35eb3eeda5472b3ad81cad46fd3ef69b47c6d5bd9e651dd68db4d6b07c92aa89ca545a55db6a0f7d4ddd)
(br 185
(br 77
(pk 6 24 0x1a2a56784448f25a558f458b7066d9dfda45f996adf4e916b32d40abcca7dff2a9697a015b4fd26b)
(pk 9 27 0x13cf593fbe8b3bbb4632dddbdf699c804f5b14a83dbf57bfc95537a45bb5eb2984a02fdf5a02e01aa95fb2bb7a8397adbfa36ca7e931e187cd669bb54d52068315c520b98c1fdb2b8f912c203a74192d3cc355187dadf07d0c4dedc624f950b72a62b702f7b27b0c4f5ec72c390c7fbe1034f05caa4e21add86bb37c14c72aff0102abdac696e6b2ba941f4f7fb7e5a313b85982d3ea0fdd9bef5e3c52adbfd8f2d0f95d7b619ac31b79b650a451b53fa58abc62aea1d0a92dce3c8b63d3c0bad18b58d1ed27a3c04df5da25821beef0139a943ec12aa9aaf61e349c101e322a947b25a2d36c512c11391ed15d8a5687843d3ebfa09fe93c278d09d6cfb820a72639258577ad52afa7d277ae301b8613fe85c8f125fac34a9869def91ec29b689aca79938b0162d66358f8db5aadda6d64b31391ec2d29b6885d892a6b0fbb806a785ca59367b6cefaccd6708365adfb446db4bea258614ee550d5f7040bad84a85d887d936930feb07bc5b64d6edf3198d3c085a737613fb7b210f45cfb4fa315dff8b34f3ea3ca40a04bbaf2aab839c22f6ca75aeb2cc3e0b5b95459a795c170b3015bc163cc46316fa052be18c5dfd71d))
(br 172
(pk 0 0 0x0)
(br 195
(pk 9 27 0x21bc5b86dd05db21283649a9f494b76247e92e835ea952eb18b2edecba532ef24c7bf00e9cb5af0eae3bad931094056c1e2f5d89c8f31a98e8c1058098c753a3e16b7374cc52c078d0e45ec74ef5eb10e68d9f8b23aaa1cad9df7629b4e2d916c694290abb318d063a31d1fed0c6d45ac7404dadb23c16a50f853520d83c8e97966bb13e186268f5477b126f57c183caebb2d540e63ba1cceb725bfd2218aadf97b741706cdeb70798c748bcf8c5d1a36c8a64747c2741e1fac0fdd3141aed4a5b5bbd69525b584ebb0128c3d6e2f7aa5486c458660a2b4ed325949fec4b6d1b387983d0dcbf5ed8f05c4b74290177bd46fdb90c4a0952d2ab7d9c53b5c16b51beae117ff756753e955b9ffde0b88b3b9e59c6bba5e17ccd868b34894b3db90da23db11896c5ec24df4aadc725a5eadaef4574bb5e299dfbff58b4576b63cc9178a99b55e25dbc7b273d)
(br 123
(pk 8 28 0x77f321569882b7e165995d822741b32d3816f667d1a37814e53cff86e2d022ccbb4f5ab4654badf07d744a278c6cfea4a85a72045e330d139bd6fcd9f984a1f5ec21903bb5e5d0b82c0adb2d63beb15c66cf3161c2540e27694a84feb3a1991586cf0583c5e5b6094bd6636e052dc055f773e7aad4af4a2749dff5d665d9af6efe78aeb414c42525bd46d48d7ce636e7c24fb3396b04e22e0c96c7bd6bde9b397b527af455ea52ba3a0fef)
(pk 9 27 0x4d93774d102b18b5db04b618c977ac3dd6182b057b17b2336c1e86454598da8b6c107a2fbc16e56f4c549ac5aad2d45b4f7798fb3b150dd762196ac7adfaf48665b5db0c969b2d45169762d86bb399b57bed359c8928995b89d825534e966026da2ca4ba4f2d35bd69b2ccdb0139551d5ba2716b75880999c15d8292bde5e895ea22a2cb6bb06d6f2adb88b0a6feeb04aabb2dbd51e189838cb6ff3943753e1291ef54f0bc5b555187bed93c5757bbe2fd66b8e876dd5db04b63aef1766d6c8a09588ccd79f08ab6bab55a0d81a2d9edde1ef3e2db589e0dd7589f82bb7ab3c5e5227f68cfc6c484c5ade45a3e3aa51f26ceae96518b18bd61c1a97b4045bfe61d7b057616abd19c9bde83ec3cf79a0da74a83f8f4f2ed7bde64fd4952798202ef1f7aa6ece12ac68caa4f5d9944ec105d9fb78d))))))
(br 157
(br 190
(br 123
(pk 9 30 0x3cd7ce3b14933b96d9e8baf48a9dd2c3a55764dc5f34c5b2611864d9bd48b775d8ae3ec50d29bffe1d9f148a62c843ecf9dc93cf3304a7dbdb988befa759f891eab726e0bc582d2a04b17f43e576659f5d80ade43749d431384e1d9986604e6c3a58143b575d2ec95ac21bbbedffe2724cee450ad6e636f52582bcc455bf0e890fb3eefe98beba330bdafd63324993b3e6dade452bb4b3e6cf5bef1077c4e45d6fe849031992d164316c32d38f1233915fe92c81a2d49a624918347f8d02f86c992ef5a12dc9dea7fbd5dc5bfa96f2e5649bc66025b217ac23291277627ba5d25c1a19766734e8b7de7fb6dea2724d2a450acfad3bdf5ea0dbbe67c2e44adf9e2d391dc08a4b7f541c5e1964dde633677a0e8b3bc1a0fcabaa79bd6c1619091eba06a2c5e7262ae2771d1)
(pk 9 33 0xb77b05525b360202b77c1ff402fa2dbb123fabdd351ad9094540e13f7a2c866c91b69f67467fe16cbaa336adcbeef5ad64669dff23c87aac39dcaca0c7f77bfe3764bfb0cac9de14914aa4aa1d4589bd6ec39b609483c9e06fd1fff6e85bfa9d4b0b77a2b2ca49f99d581c5e8ffc6fe8ef453fff81e1626f6e1940ef593c6a2779decef7720e1988b6f2d6981b8b82ffe5bd3d3a3f837e63faedd67d3fd7c2907773e8113d2e5f4814572f4d67fd87d3f4ef2708cfb2e26fedd3b6eec445d16f35db949b5bfe4b29c66ed22edec395973358527d0d8156dace916c9ce66d38cd9090c629b36b18d52c4f76bf8fa6653b189c05df36e1c7d20e9e954bbf9ac864256569377471c545adc9bcfe6db594b9ccda2b2b4d642ba023b7705eb7eb392f40b9c9fff5db33d8cca42c7e4ced995c73f88b0a03ca16fd12d3d5c0f38e4e16ffb14e6efaf4fffb36778d16c8b0a27c6bd79f18cae3189dac5e0a9e777d8d1f12234bfa7b944f020a25b588df4fd04ae64da186fcd9cc3e8b24c6615b0ed3b3e7739b95925ddf5006bbd76f55a43179eb8dc517360f36cbb7783c4e02b7bd7948f16d085e8a21b8ce98b0e77d1))
(br 175
(pk 8 27 0x8a1b56d1761c4e95846b78ccac91e9d08bfa24ce41be9219dc8549fcb5252de13ad41b0e0a81c846b9dd3a03cdab68b38e7f4945b5a77d2778ee564ace43e14e9298df67a8c5e4277227c46d07398a615fa8c636ad89cc13b879c7494ffa472b78568f0b647adf4a2b24a45ae00c454dcd32b7a835589a7053a5a428dc861599866392cca49b6387fe4d9db695bba1960c16731d987f44e29bd52e53b659f7120f3dda9b8d1fcfa64655eafb82c320f67c5e6336273b8ee15dac7a234853f8a604cf6b)
(pk 9 28 0x665b3b33d4d84ae27d2715d165be6f1817748453d20a0da759eef2b85dddfa0342b3d6b0404b16036eb4ce39eb3d49a5141e4205d892327368c7192329055b89c8b8bb8b8956ec73663d2b666f3500324ba43ec6429d1ea2e8bb7852b65ac146e15a758648cbe3b4e9b636d89a62cefb70acf45b3526e4267fe7d2d8250ac6f521148f8117c2d856b64644f7d9f398a9925272592695711cb584244ec1655a8b12472020b84ff416345f02e19425fc8a0f46ade4b21134d2161e8119b18d3feb6cf87a428b258325bd202270f6344d059b4bd6e01353e89c280c85dfc5a2bddadc5e427a7217d5d9e330790bbebd8e42752cfbb43d4b36893c6d69e15c2c14094293acf8d10f1ade6d18e963d0702efe20e4febfe15cf582ba957ac16028683d0a48909fdf7724ba17127a82b98df2359e62bdb1ffb5839572689612eb4e4f51b9ccd6012762289522479eba45724ba1543a47af601fff075e88f455d63f49ace60f817134a4deb5b7711629ffbd6563aa5efd61f15d6e5f01179c9ebd52b36bb4d6c627d1)))
(br 172
(br 175
(br 131
(pk 6 22 0xecaf06b68a6294d4a1f3f949ff365f7aa7516128767319bfccaf5094a53b8717c9d7695937c4c6d6d90538bed)
(br 112
(pk 4 10 0x25d88a9af52445eba7f1ff533129)
(br 143
(pk 8 26 0xb76fc6c8a29fe207a2b751a54d4fd4d4cb64255f088a2d96bddad3d56f39a9c45534c61b64d8898e4ac3a75bf6a72224798ddac45ba18b08b8a5313892ad13bb6e8ef4256b0c8f13ae9eb16fe5b1cbd745996a612aeb39bb65872b2bdb11619156f633d5de9d1384b5e47a9a631716d5eff2b27f16c729739ad17a2ca723c4e9d31618533ccf42c7c4425074bb1ada544ec32102fa8a62f316cb88e4a79b18a9)
(pk 9 29 0x715707ad528e42b5eb64253f8ff36ad9cd7abdadec79e16b853fca636a9d2b369d13bd586564840a0ff36b745ea478b74a8b8b49d3ad931006bd949c5094f2b0ff975b052b8bc256c9595ed8c72a6a7484a7ba02efe479882c1abce3a98cdda1ff82a69929b456189c72554ada986099b23fe95b4e3b6a6619b588b4ed183432f91bdd88ad145f69a2634a7ab4414ca9597d252b2c3b3d167fea641d6f4599536cc84abb369dbf862534ad777b1873b5ed6f5398c603c8bfd78df7f82a2eedba256bb3b622b557b4789875261c41998d729f65097fc9ba9ab78c6dac3bbd9e6cd7c293369c9bb3d4d5bd5f7b09be13b30b46e8da830a629c83b5fed1894add2a836a630b46128398a554a1e62d798c2b1e456495ec7bb477760b3a2cf61cda52af5ed7a628de464da0d5ebdadec523c1e3b36bf8a6e35bd769b5387657ddb478ade9))))
(br 159
(pk 0 0 0x0)
(br 185
(br 111
(pk 8 29 0x5f5b7a89d9105cc2b6c6c9b7da6c32a99b662f54ef695c533294e5a76dd8b76f16d280f318eaed3ad113a796f05dfcd12d8102eb7d78b6b7b0caebb2d2fa4a4b61d16660955e2799916b44e9b3d04b5a27a6f6f36ae8dadd9961c254db89b35ecc42dc1a1a9a61d36a704dd92b78c5eed3d57b5f2ecf55dc1f6c837ad7697494caf52780abcccec2f8935ec95c5c64b3f9a2b4b95b6195c4e77dd815763b4f3440925c3976a6bd63323cfe05efd7986af1e96bd602bb2794ce45b5a8f4a7e5d8277e8b1e0065eb7618330fbb14894ef6523a9b976fe1993716dda780efa9824f0a5dbbc86c47f034aa47b1948a662ae3f97d760f3127ff)
(pk 9 26 0x8d23a96d1035363d03e4f80907ff61e3a2f2917c9a2563b9e2fd2975a1034919eadc833331a347d6d6a632d9a4a95a2b52119add891d689554d4da19365303e7aca4251bea2dfac5a525de78cd86a57117c7b25b8a259bcf4296b650f408a52fa241ca46b3d896be5524fdedb2e2394496d094f18a5b3d0f6ec8f178f6b7218bb3db7914c7fc8efac5281a629ed337ddeb7717ae2c4f299a2ff5e8e5eb5eca79b2de23e3a47483ffb0a94a706c5f27cd8c6dd2e17ed744b731a1d3b506b777a0ed152b62d94adcbc5bc11894c8d298b16fd62db28cf185c7f02f1ac12abbc8627f14756e41ed48d970349b278577c2d8e93c8eb1effea5d82e9b5388ef1d123ac461fa90b66aa445c472730518ffaf6a5689375bf18e29eb729d8cb43c0f2798b283d0f2980ac3aff59385a1ccda9a9dbb6181a4dc6ad48f6994eed5791a47a926c6da7b10f46fa1a2e1291eea8bc73ed5bca4aa7f318e823d4a7adc8ab5314de316f6db722a9b18b20da3eb1da0da55bf36d1b7646bf8530a3a35b14226c665537c25ff30caaa4a7636557))
(br 190
(br 111
(pk 8 30 0x835ab6b901b05072452e657a92cbb4f179ddbc7a625e96cd8158d49774a1078ced5e665eb691d3726276f5c596a5b199893d4f8db4df886a7c5db3b0ed4e9d317abb32d632905c384dd87bd20c955b293fb06de4ad28b629edf7b4df7818dfaa6f06af52db86626eb6bbd11b6634f01d952ed2b4a7afbc866f8256377e8975a99bed98a493e9f3a635bce37eb835f0b6ece0cbd7796fad5e5781710cf1a2d6ec382f60b0d1d6fa54051614bb1ff45b65da79c85eb52dd2e413ed16e4910f0536d1692a94ef079b68b5aa95a6b7ad2df748e8b6b704bafe4dd863fb1fa89ba78b467a986fcd90989078ff071ff531d85ae665dc34745f7617f1b1ff)
(br 143
(pk 8 26 0x1feba4f5a80bbc8a76aba4ad312d74b516ef06d0a34aa2deaefec65dc194e737797d6f5744a555e7f2a9da5e2deb5dee360bfe10726f29caa1e876a1798fbbba5d96aaa170178491e9eb6215dbacef05f040b8170f525d5abfcbb9e3d02f8c575b6260806e90676b7399acfe4340a1feb12d8f0f7265a850177b726d9932f0bd93425dbb372c49e0dfa840c3684abcf59705c6b9292527b72b58d53e21bb1b6c4bb13e37fc62f58b2bcc6dcbb2d4522cbf53)
(pk 9 28 0x797d5caa0a3fa92f52c5eb72da4ab74b82ad476d6d6fff246a491a58df49a375abd1ca2ee9774a5d2926e455292d3a173fcba7612af43ac3b4252ede310ca85bd17fb72069b655216652332b0da652e367f5ddec5a7f4f13d4e02e9ec429678e6eadcca0ac64f05d166df19b6a61a9b4cbea7143ecc9095c51ab884e4ca7ede1e8915c1e172956e53a9ad8c4c7af83c14969ec315cb6fe448c42f763fd8ab476bd9878d162ff7c72e33616a5f5322ade2f459261f4e95536bb2758fac680f5b5d619884aef8e40fe7b1569be35ae9b599315e8bc175bc9ebe5d0a4b218c78d52da124b2b212b262dba434eb4c8f20642622f276df761b5ad6f650bea435adabcdab4e648ef516c11162f4f6227850d77774cf7f99e5aeca665d9bf6e2d2284de2da9d84a6d824dd029d0c6ed472bb422fb5b04fe48c251f15f0eb777fac5a0677ae5d254dfa8cf6643e8b35dd27f13d)))
(br 134
(pk 7 26 0x2bcdb1ad84a06a3abdad4962f33dcc15267f05c0d4480a755ec32a82a3ac7a5823be46a45a95e0d295b07a56e8b7da25b4fa98cf5d36f3131f11396a2d5f39972f5f598cdb13b59762c274f)
(pk 9 27 0xaeb6531d37d824305259727305deb32814b776d4cbb270346a7c58f17eded92bcf68ea2c93078afef3bc9e4ed4f19a9dd89eae5ed7209edee71a2ee3b74ef631997ddb2d619df7bd25d044e76a05c85d22193d783c7f4f459a9c68b76a23a9e1b3bd766fc1bd24b1397b8d57393bd88076af9164d0d45a24253492f82e9e06988283eca33dad1227ef2585bd0d57e4414ca12e92bee8b7eb37f6a7a10a784feaa12b7725222c1318e9fc95ba0d9bfea1ff22219fcf4aa069371785b3d17b0d7d8203d7d4893293fdbc05d483c287ba61ec58b6853a17f1aed171a290f56d82422fbf82b1a353cb7b1aecdad24ef516f5319146ad89c859ed4dea7f890b6d2cf079ea9313aecb92ef4cfe52b45b6f213d62d3b742b9ebbd76c78a99a7df0787b12d4ccfaf3993799ebb2d937a4a3d95cb6de2dc66d6b34b1ff13cc532bd484455b313f8564f77c2ea4d1a423bfa57d8d689416fb6b4255ecc93122e7976da62995233fb22bb095cceac58354b7b1a6f5b9cd230a2fade8d3bff1727253bd627f19b))))))
(br 131
(pk 8 40 0x27273b7f97e61c122b1e2f77d03988cc6b57052583e57a34f09587714d89a6f81f1653d82454de35a84f1f6502f3e20ffe0e30f54154e736c8a7391827f7fad507c257ef12aa34f0202a78ec056792cb2d65f67d76d939bbcae65a50e4df98ce4b2bb5a9fdde65b7388280b081f11134d9f8c9b8568dc64e3a7667d26614b66f6c8f632276be2e7ccfe5bd5c03362f95d6f19b1ffa788a727341c6b278e5e6023b5a836a797109c645398b239d2af4c6be2bb9bb897a7b20e762dcf3b604c2cbda0172fc4a77694c3599b880bfd8cf3ed4df2825c1e274ab5bf955c5465f9b91f67c4921aece6bd1cad22b1ec3ad4c5062981ec2453982d6ec7a0e944f14c162f35a94af53)
(br 143
(pk 9 27 0x5d4b84a53b886a578732e2c96afe353897fadfe5ae0b3cc70877da778fee24226b1eef2a8ed2e736e5d094a7e507297f5c1c17bb4e52e07d6ffadd5ce52eff94c83bbe4b9da58a377ee92bc54f85feb211ebc6df96a294e0f0be5cf594e8f768152c082d1cfac9784c96d729da75ecaeed23dcc1f24d6b0e6d5bdc4e6e506d12141e2f693fb725522bbd6e637763c85044b5d5e8bd7b0781a47988c2bd3b9b56f25ad6323dfee2735ec2b59fe971658473360281ac172ad399546bed164df691c8ec8a26a8ddec782e43a26925b4c8ac6555d312de05fe71cc102c2e4dec798982e38085eaed3bd672696335c5cbfe8c7f0a6900aff880b310c80adf08297ea381cff838c60b3f95c72ef8390a592ab72bab47c53f7a0b3612c14b4321f2290e141f3e4af64ba6498726e25d6b2b85d397f71694259e170d64f80bf9afce2598b38c4de42b90e68c42aa051f05e068f81974f)
(br 123
(pk 8 36 0x2dcb22d1de9518d70fade9e298bd8f3b83da6e277dc2641eb537dc4e44d694a9ff6ebdb3e5b9daec065d8f17adf74137fc4a27e649185ff34f13f8aec5a2563d9967d4ab7e109e0e6517c0241e9c22c9dc2523dbf79a33b32694ff587625ca63b17adea34a81e9e4dee9a3eb67ccc1c919d3eea1174df03aa3079c713914058576b55c00d852ee24b94ceecfa03aed0732af79e2784a278113c2bfc332d3bdd2ea116d28662ce789e4e27ab8a665bd0c381029ce94a82e9723d2b6fc25ef0e42d9723cc41e8b89c6baf5251cbcc4266535929e2d3b1235aae1ff3d7694e2eeef33ddecacf8ae5ada644c23e2c9b4eebd8e5deccaf57caf27facaf95b58ae4bdd73)
(pk 9 28 0x5be5caa43dbff5aa566f90d6e5e85328a65d0a60b5adb9c72fe31073e9533ec2b502d90b7974f41f8987bc62bdfac0a99de7d933fee95d074b8171e8897d35d2785fcbad4a887070b37a2dc98039f2def0514c82452dd5ce4ba657f9fda741f9402ad1ddd637fb98044f3953814ee5d0176aecfe83bd65ddf843af2c859a5258162ca7a0cec9702d3da336715bc5977aecef4631f6f77b155e16b1b973bedc4f9b17a9f75872f60c7f5768a949783bb5c4ef27dec1708b7a78a6be1c6bcbb7aa566f1ae413b80e578a641010a7074aaea460bcad90b202edc8de0c76d39ff0a1207bb88357a0e02ef0a954b8eda72f9991496d1344c64b01579796b6e933a6caf975d9766d7332e4bf644be9bef1927641c2facc28395fc5a75a97b971d97c96d1df9855c6155711fc0b440beb38954967f9741c0ab7a30d6569e2e85e50a432f5d794c4f05413912e2b8514d556a27dd48d7663777280b6f46603698291476e57f13d94975eb6bbd07ffd26b))))))))
(br 105
(br 180
(br 166
(br 97
(pk 9 32 0x5984e3ccdb0e8be9774737589651aeb019b5b8b3431a61d13775a352ed4bad8f203235a21f59979092e84fe4ba5ee2a535adc19ce39b775b46c4d93de56e5b1a14e561975c483c19c26ab6e3a728bcb34114e428a0ecbb75056c94e9659a350711d26a91795dc46b5bc96915f57586c4228e6d2cb206f485363abad88b4f2bc9dc968e7d61e20d914cafbfee4b64a706ba8b98e476cf9749cbba7192babf25885841f1a3b80391c51694116afb8a839f59492944ca83e4195b8d753efaba9e7f93da46659aea59315e5c9144645928d83c9e838ed7567c9647216032f38b0987e876f338e73410c89e1e7d2c8a6ff5f0ec5f7f88d8a60f35f128a0ebb4a69db23effe296aff4ab8afc6bcf9e501c728e0ae11d38ccd9b14ecbaaf8c374d6c7f98f99301f9324c6bb4ee1afa332290a7a94a521770870d794b075a99326f1e8941175e92c882c9f29936163d6ebae59c4fc756c428ea4a2f4db4d4d552477d124c8a7d4b2ea091c9e2cc58c7ad92c4f8936c4e62a10cd9453558ed161f2383d8767)
(br 122
(pk 6 15 0x1ad6e1b545f4e9d13de66c2747468e6469cab81ca5b08af1ba14ebbfe9e439bba63faef11f53786c2f2873e90e8b92cc5b5ba8e26bf3653148e9b2b8a6b57d25a75de412fe9)
(br 112
(pk 8 31 0x3bda77f3b96c048ec516c778e9db644fe242cf897562da68b32dab99f498b76713a743aa7e691b091d2d9f3d076974a16f144e8262a89a45ab64767c8794172b7a557fe4eb17c8ae8e91de44ee602fdb713d88ec5de4fe3e1cdc08d79db64d3f95ece20519cc5cf8971707667fe00c75171f1df441eb4e961f391e672931fc429e84bc9ec5101711da74fee4bc90b15cee8fae6e239812112cec4273f25c8937f38d5857731ede4765a3dff8d)
(br 108
(pk 0 0 0x0)
(br 102
(pk 8 29 0x891cc092c67692b89fff5f8233b69c66bc769917732bf3e9b3d1fe7b177427278cc597d179ceea3fd6d6a7446757b4ee56225d456622765f67cb5169d476eb09666dbb82f7757e271646ba74767afa5a8e88b8e5a6ba05ceffdf4592d79977234756c62bb6cdec35f8a35efe27e9c3b0edb5f1708bf1d9a74fba89e3b17ad41b5d67776d7c3fffc5e91a7139dc1ee5245f5e6c3a51ce1b1a2edbe352570a10264e6cfbcd19c86e8d442ee219d4a91cdb33e9e41ede949c9d44141b178bfc95d65dfab717f675d8b228ae8799f7f6287ae662c584f3a5a67e6c57fdd24d9c9ffca7f89ddc4f5d3bca95e8e4ddd467d3e950e2f69ea501159425137c732e27d7e392d76c6a4fff00c68e687ab)
(pk 8 31 0x1e7d4f38e7d42c367d3a1b9ba0f214f1aecf96cf41e85cb221ab07a9e3e8ce2fa1c5bbac7f9ebb9762c5bba8b71ae517c1cbfe88b61db574b28cec5fd2f51aed37f4f10c591cbb2ddd6ab139db438398eb4b4ebf16f3e2da6ece0cf493df516275585643fe770e44fe47725dd4498f8fa96af1ed9f1ae9d4b8ea1601d86c06bb17c06a08f6fe4755916e9a27dd41334abacee4effabcedc6c4b79e891d5f8ff19c7f9ce9872bd8f8018f39b7f4985ff3691ab4d01c04bfd3896416897e354076980bfc938b17c35c3e9b407698e4222a9276029d7fb4cd5a20fafda7f2693ecd8087c9b4f5350f7453e84be8091d8f215740721dea951aec510e76cfa33adc72778d5a45b37944ca83a54859f1cace473fe347ae62cdee83c9367d1ba9a4b4e8ed9da7b951b17))))))
(br 163
(br 106
(br 111
(pk 8 24 0x5b74d6e763d672b23c71cb3d8c052b2bf2799478e8dcc03e3237839acb5445f96eb6ea317899ed9fd169645a9316ea265778fc04d64f7d1e39ae7d59c9ee70447235d8f4c531fe9af619b9b366f1cacdc807067197dc6cbf622c524cb501d82661f98b8c932fc4e7f22f37b5c3f82283b927e29b01aeac89a7b5c2daa499859f338f387e6b87f2d3f4f3e80b587f172d7198a3224da6725d0457f5e34ddb628d4fd8cfb073b6bf0fdc6d8a298ff5e7a5ab29a6359187e5162b1cd833edad39c65143503326b37fdedb9ced94c3bd9d6e320ca797527011fa8ba6c4eb727af88abf3b)
(pk 9 27 0x159ff9ad14df4e65f8d14512bf16d79f5138c67b9d7411799fe99a66514c841e28a97d39b1135c678ad5fb5c5fc5c3c7632ebf8289da238a22f36159d8736797e1583cbe0b90849c7c91d999c4f6630fb4d8a3b2fd91450b625a6331ec4e933b9910ec7d6ec6630474cbe3d927e4511120d6999e235aaeee91428dd3317cbf17f6a3317850281e66af33cb5af2fee99fa65ecfc9b3be7119ee974291459b3734c0abafad362a8a92eb14bf1d8499b270ba66b5449243e3d97d36274989ec34a226eb4ddcba3b4d84524afc932984eca7a5d13c7cc2522f83417779cca23d977a7f45dfb6a2ef3cec4fa507ddc4e38dd1387ca664df512bb65ba95c496bc765f72b1bcb14fa1f1db8b3c532f8f64f5a5d637d14c6bb3c66865d01b66f171a9c8c52fdc6c6a7f76de63d24ce2a257cf22a2e5989c4d66f0f612c6678f5de59a241e1f22b18cece5d5dde54b07))
(br 112
(pk 8 22 0x328a7c6350fd9fe58aedb3e4070cf3cec3b1a87629fbc73e74e611d8d77d1aa949ef5b3e7f6ccef16d35476e614ff5e43bd38d40803ebcde628fec53f678e407cc69f90a02bd78af33e8127a9788ae1cbbf3c047c28bbca4491359bc6b998ef08d7923f24709e3fa701449ef3f0cdcc13d78fde59e19c53be94f4fa48d251f52bd67d538b51ca47b3b6661da5acdd12840b34b3b239a4892b74f0177f519cd6e0f634213f4f101aa35b9cc32af1fa8aec35411fc2bbc42effa16fd39813087791238647c3b21a58e87dde61f30d753beecabdb7232db98fe8d985cfaae61027ddf98fd63287d9e4b3f2dd72cde33ebc172bf4cec6577adc774a7394a133e35d7b0ad173199b641f02cdec8866763d8d9a59b2ae3f15d7221a3b1f95d8c87cc3ba54f8d)
(br 176
(pk 4 8 0x1de0a5705c5341c9eb771)
(br 100
(pk 8 29 0x1a6a717dce475cfeb1f6bcb5e1a9b23a1b837c501c1ff10a5ac1c088f9f73caf63539917db734ef582f92eb3d91217d7369fe9cc2b055ed9f67b8db227f1ecb473e729c66d331c1c3fdf840f9ffeadc320a93e11aceef2e4bfbf20eba42e77ad7e108179350bdf7844b96fdc6c230c97e271aab95eb717fc907a556729c16533eb4e7dc65d810f98be4ef3b4a9c4d4bd94c3d7d42a4257ca6c8e5ae93664740b180f08a58cddbfa1971b1a8a64aafd041fc2817098fd6e7679f94e0d4ff89ebb7134530586a8257f302685c1a258bc5973b727663f486a0e8174605e4f8afa617e35b80f3b0f60d67a4fb4debc217e1773b18225719064089c9191d334df11a4227fd396e0b276ffe4f205088f8bf22fc47e7a1ea4ffd4f)
(pk 9 25 0x5f00bdaf14a972d3beeeffa7165386a240daf34da9482e65fad37999efab3b3ed38f9a5de71c887fd63eb158c32118cd7ccacfd3e69270fe1be11befa040fcaa7a57700f854fbbfd644fa250dc5905c6bb3c04a4d411206affd08a6dde197997e4705c160240682610d5a7885982c7abe26c497e6933300e0be734a08168699e04624bf1f1a43f91273883f874c1ab48c810e3858f353f0ca3ff53ccf7d632182eef0125adc7e5f997c8faef5f2fde6021f32ab8ae0fa93294cf58c3c46b8b27f5db926579259fbbd9efab5839d8627cfc5a924649fe31ab22bd87be62dcf225ce9b3b67e6d8cacaea5a406cde3b010ffdff5c591322badd211aa933d1d48cfe331956a09de0a0b9fd9bcb484e763fa3d8efc8366cb84f25d3ffa317e91d045d35f22cfa9c613d7714e73d1baa63cbd9ec882eb38f65f3bcf5748476024e7d1b946e7764f79c6f6c88c66b9fd74ee8ee79059bccf42cf9f4ec0a17e499167cb363cca6faf63f77808ede6e4fac13a3a3de17d239fc7acf838a77d5773)))))
(br 172
(br 94
(pk 8 25 0xf4db44a8d82e5199b61af911259329d959be34baab80884a8dda3a0caa2c2ff1663575c61edd1fe52295e3aea89e915cac65a0fb398cca3598f14b5168391d3aa248d48ec72023d06736fc87aa7d46c3135935da12243db38523a26f751beb2ce21a75c59f758d5e332d238291428fadd47fbfb28ca44ffb057b017397c59217acc1c71a0f7d74445f959e3d0795c15c920c74758bae73d2ef95c53a5dc60272509c9f5885755a01bea3d22f76ba80bbc171144986ca314b484bf8f4487b097ae343f32a387b8231f92132a087b671de3f05c05e4be42bae1a927)
(br 112
(pk 7 20 0x34f8caf1acf147a7434fe8e91dba0f50dd25380dfdffce2144fd1729a4d12b8f64b2393968f37508ba863a0f50bf8af1a6946f2803749649b4b94113929eecd2538b2c12144948f51def3fca36e078ff28f193aedde3f8d239fda24b2b9dfa733cff7f4eb1e93bd4eca31544664b4eb19683dcb671ca3db71d9fd1a8eb4e27f5)
(br 156
(pk 6 26 0x7f73544e4f59de53acf698ccb484fcbe1f3247afb87fdb45c6669ed77354b91ae79c63474f3c4959eeaea3bff0fe3dff656ca351d29da7)
(br 106
(pk 8 26 0x1671b6b38a360d02edf3d2cfb903c1d5a867de125221fb8db96b44d21b7361e9d5796833dd99e494ec9cd2b389c28435de7a2c81ab507b72d145a244f758330f430868a5ac1e50e7cb18a5120adc9c9e25c90c726cc6bb14915bb963452e5ba9a6717f2be349b83c51bd8f621e2c9e4987a2b1d9a4936c93d368be6aa740eb7f5a2dba915e47fb391a3d3302231b8c3b69aced9b289bbb2ba1034fe6c9bc876c83cbf6726eb3724c9be51ed16892249c33572d09f443d434e909cbe55ebab1dd)
(pk 8 27 0x610887be26991d5710fc48a35c969e80eb5851652474db951a83b4da57bd3887410111fc621ccc5ae7694884e4dc83eb0c7c5a6bc877dc596083dca83a25a70fbcda8872bae81d216337c9130fad01c891f41cfc610891c3f67022b91b9035ca2715d0dd10c68b98e9748de23e3fa0948d27f8ea4fa78be3ca136cff765dc774436d0da62cb04b419db9294489d1a9b43827bb8c5c9b3b38c51f2d57cd9b2257229c7d6e73d391c916b3f4466f5bc87a4e5c9c83d39b39228d30dd58ca7ef1b6c246e30a047645d77b22c36294801cb91d9c9b6a6a833b72894e82b190e4310f67b70ac8d71fc6b26c64337d369d22bca2c8e4b2b82674bbcb969dcd565)))))
(pk 9 34 0x11b909c48b4384354b289828a1df79c5ac164f13c4b3f0fb944d91708d70f97edc82ffdde49816bb0cb95feef12cae877ace44f6b609827acda8936c18b2eb42288ad1bbf81f9cbfb1584ef259da2c531feeb1feacc58ddeb634ea38844b72e9027f809bee62bb0a1dc40e92206adc326b7adeabac1be4a544d028a1eeff80d17865760db891cd62647261f5e1861ffba2f0c8e77e653fc29fec24e05d75ea0a951389aeec1177fc4d139777f122ef0a6cb363d073291c325766f6082e0b139ea3b8946edf3d5fedb4e9fef54213b9ca61c62432b769aec7e5dc3fed3b3e4b37e766b24c8e1f9ca0e309d9660bf59945322a74db8480ce15d9adfcf3f514c9b3921b93b4c660ac105a78c2fe65619ad766fb4c66e4a1227448bf83de3593c77ff4ea12047d6c2d25122bbce6047fafd744d014eb0b3c5fa1c735f0e55c915b9766b054b37ed392d360b2fd959f194115ec47571db5f85278e79f1455930d13ce4ef4b3f3cf4cd289778bf36ff609cc4f9d3b17b1ae4f48f9d1221cec97167f94c439a5867f67aec9eba43ff98691c840476298e78802d35ef08ece62999a93d))))
(br 190
(br 154
(br 123
(pk 8 24 0x1a7ba572f7579ec52f8ae9dcc93adf1ac0ad457a51ac29ff0dc5f0b8073ec3a55de1ac3cb6bacfbbfd65e8c3fac7dfe7fa789d9ff33cedc8df5275fef3012bb99e67217cefd22a627e78be73e6692f64fcfff315a2cfe1ca34941e0a5722abd9f1c92da2b54d8103e04cac7af5c97aa5414ae39239b64b6b0299f752a0279ad89cbe4de393d715ccf339b15fe8b2fb0d8f893d657053b8bdc95ba55ea5bb29158f9de7)
(br 116
(pk 8 26 0xc667ce3628ffe671e3ab7a91fa75d9173a6796c7599ff58f6c3dd199ff5ed877279cff5f36cffeff24dddb798d36fdd08d7b76db9622e507a4a0bb0ddca2a698c2b2f999e7f23cddc79e7d6010fffd3eea72a28df4718d756c5bf58b248aacbaa3c06e8e55e788f871d1e5771ad5ce9181eb4ff8cef53b9770c5bf59febe5aae8b2bb52aacd6fb3fc2bd45e4064f2442b9298d94770b9b667debef39fcc533a7ad1c9c5f7f84f56c36e5d53feeceef33fc72b64ebc79fef5b14eebb089fed6e569c27a57a9940447ffe2df33cdb3239e79f55af66b40762b0e60e7bd4cbce00f3b04a586bbef319e61472f535aeccca785cab7abffee3567)
(pk 8 25 0x8b1c8082ce6abc65779aed8f0d39ca9f534f20491b52d79d2ad4032aeabd54680e6339373eb2d9a97ac3acc5eed57c5ae9e74f2f523d3ad8719b3e3979b9dd36c69ce6b6ab79b1e0fef16d945247a7580cbe730ffce797404c7afa78e58bb723479c684e0f5abcf2b2ae9e675a64581397d49eed8e79c1f9829b52bb716c669ad4496774298d4f13e3a63fedea5d79e52ebcdb873a941b95eb16fb5d62b334605452e93aecca2eeeadff847e567c6a731cbbd758e52f5bb398c5b3f056b)))
(br 163
(br 106
(br 144
(pk 8 38 0xb3cd88da241e0aaf22b1867a50626a3493475e5755a857637de4c14591c93f0f03451c3a28fdcdf83c1d05eaf6731efe0ba94020d27f0dd127305f32e483b6bf47f76692bd61d03f92e5164e3b04fe2b34aa7c16c6fb32bee392d5448644d12405bf3ee14b308cfab50ba8c4e69b3ad0fc5aae7b2ce3e1f87c16a37da0c08a0c570754626d3e7d86e53fe633c1ec784699b865a7aa19dec2c850bc3e4e37e5ea7c662c95c04ba85baa0ad24692f3900b3d1d0c9245abaa3a769e289f6cfde664020f8571494860b7d8e5df6777)
(pk 9 26 0x2bbc82af47e00e947dbcf2925f7dd3ac1ecbeae69cf275f7bc9071edae6670e15d779fbf109570697492288515d27fce9cf61c3d2331e8685535704ce477bd1a2499e8f5d62b83404e6866285cc501b5fa0939fc40aef6d7b718f1f4d8e6cff2d23fe707c114eb52baaef711f90acee763c46145dff5943f1c82ee21f73ae9675e811ba5bf3b1bcb0e735a851cc0b3c847da883673f95d4bae92bcec8a697de324abdaf4112295ce214891f398ed8cfc715173cd88a3d391c5991d7870ffbf6517bd242bd04408dd679f76738f24c5c39a594236be1f9b5f17188f7f34b151a92b58a3cfdb05fe978e2df3fbaaef350a3e368e9f8b57d067d1e87d0665331fda6573d815479902c0d5d01b5e07e791d1348fa337e86809ce0e936cca0997b60996780d7dce3b1eb5d52e85b189a7de347dfe83a1faf9475eb73eb29f5fd44397dfb03e1464f332af49c7d034ca26b7e02ba27ed8e4edf3a8da43e195b9d8163b354f))
(br 88
(br 126
(pk 6 27 0xb560a9f5d8b27e894077987efeedbeec38be165257df9d58389f03a758953fef25789ebb72dcbe3323acec6e271c32f24353ebb62ad5de72e51e42d4fbbd07fb679f702a5)
(br 181
(pk 6 22 0x17715a75d7782e1ff1b535bcc16830bd95ca5db7189f10c1d47f6cf2dc169e27a0a94a4e727ab804fbb51c82cfbb752b95de27b492e0e2fdd463f283c3c373bcf27ee773)
(br 49
(pk 7 21 0x5aae1fc740fba4bfae25afacb3690fdddce1fb285bf5ce3f523288c2fb703feb027d474fba54d60846821acbcc7070ffd85b1d2094a55a6e1a3d0fe6cc1b712f48977484be87c1a41adeea9e41e94695f69d8a8372a46bb67)
(pk 9 30 0x5a83a4fb4dc44d77a8c161f0c9fcb305cee2e979c4bed5dfda80facb5427d6b59cafe73ee794d69650bd748f7791b212bd00383d9ec3bbc0d63d0740f3ad6e17feaf416a372527cb5c3bbdceb3ab904ccdd7fc788d91c8a8d1ea3a17a7f74bcc736667482ff4ba813cb28cbe6b705aebec7f396a3964439e769f582f7f2f90b9472025752ae88c0896f145c3596b1f92b2d29bcf26da6ce2f975ade60f9fb88e439b769d3c358fd25628e5f6652b29bf247475a5172a61c8656727b32e25a9faf60e0b437f45b4f8fabe9e7d2de534979a7bc4fb716c1c8b93cc1c7eb20d9f7a69b28b5f5e1c3962f139ace3f96b4f99eca0bbcce6f5f38fb24c95c9e775d13e9f02c2e7da5866e27f9b880b9ce6d65e994f32b8f9ccbe02a508d1741dc56e4f3f627e559f3ec17af88d9fcb5e25217e45170e79d7a0bfd257cc6973da8e4ca6b79b2219f595e04fb1f8e57aae213f57a197d83c72025721a08ca6450dcf17c8686495fb7126ce47e9e5dd28e2d25ec787348b73e0fdb))))
(br 70
(pk 8 31 0x6559c665ac629e52103482775d67c04142b2b3abd7b19f78fe0e46e454a1ff1731367ecf1ef0e4b23a6f8f804d47f7555c53e95b8a74f2f8d27e57755ceb70ff7a9e41c9f1d49f5187c0f9f82d6e5ea7fad9161c1f858d23ab763cafde3d6fe4b6282d6ee72f96a8cd9bbd8729dc66c1f1e81efea4330fa09c9a753e51bbcf408c682d1d7ac5e8fd664353c397aedc08d3d09eb05024ad280a7adfab9eb356b0a783b8a8ccb75103f138e320c9e727f2f8f46339ef3bd44e2ba8860e3e41cd41f65fb)
(br 97
(pk 9 27 0x7d046fee1c1411419f4a3073f4d88a28f9c519969f6ea1fd186ce0e1123b8f3156aca32819c7c1cbca7ce3a8c05076654a194773cbae1c7d3254af58cd979dcc61fee98629fbcc1cd4cf3eb9af9f45ecf1a9f69bc433d7feb1e7af0e08f6c5d714e6f9f3e9f5139e4567c147cdae8324fafa5416ba354f34857edcd96ea267e338bf2536b85c1e67ce76a0bef74f99fea94ae39e4647380e5efbce23e33ee7066507f4ccfe1fec34d936afa4b20e0eeda4acf81e3fd3a348e71ce235495e569eb5389f9e7916b8f8b57c4ba68cffa5f29c0da790727e3d6eba770cf884b49a09072393f046a07b04828ce2cd363a739e5385f8a0273278d58f7169cdfbbd7a32cf99fcca4a29d1c84fbe477fd3f33efbeb3ba94fa14a363cfa9f1d3ed8ad2ae1f94b8e279054af59dcae0a2f6d713fec5aacff2a68f8fa9e13f94b6b)
(pk 9 30 0xe7fbde11aec0d0ca8deb0f4ae23640dc3575b4c232dba739cc3ee2a37ad2b755341713a6c736fd1d77a8c232ea4e9b07b1e8382e3cfd779fce3abda8df17a09dea4bd0ca789f6e5a95ddc4f352efd9f4b2699ca29f4de856eda2e45628118eb3ed6ee7e53b14a216b5e9bd62724c2fd28b8d69621bd87b2892da51c42fa4774ab30607e3ad999ee36660cd0af8fad799109f5a64f41d5c439f1a359a83f2d8391ac9797302fc469f395c321f42423697ad071382eb72cc9e65ba96a05c0dfa418f9cdc4cbf635d9cd20f052cdf62d759cfe4989352cc93dc4f63705842215d73313ff4321253da641f8da947d1116cd9f1cc2883bedeb3e3da339cdd1769b493c96ed9b3f5adcbdcc8d9a0e3d7a7cc8bcd3b9e1c839b323b3ec3b3241dccb6ce2ce9583ad4d4664e6a7e7177e8f6e567c51b38d51ad613cfd07050cbd67a107cfbd1c91587738f87aa68e736cc8222d346a9d75288f6d26b67cb78872cf399c6f4ee25e8f968e67a661de33fa72a33eb58d56a3d0fb3ef599fe203da5af321987b072d73332730f9aecf1b81)))))
(br 157
(br 191
(pk 6 20 0x27bebec8ac106712f1ee1abadeb634ea37534147f7ad8f245f66f9143606896c7ddd2294321)
(br 123
(pk 8 31 0x2f07d3df512bafbdfd5c5ebd92c3f0bc23f4c3c24175585ef9c17fac16961f3d6e1785fe748aaf6b9de46c57119a74f52278c89e17bbd3606ab9388a3e914727fde498564b3bfcd3a7d6b1382c91834338f008a7bc5e9d0721f4f36d3a4395328357eb0eecab4aa115c4bd25145d12149fb0fff4cc17d5bb92069f4bc0788524b69488ab887c1724e6299510efaa2b75ec3265778af43a2b81305c7619143accd4d03fff93c72735b995f66c3e47b051689034fe0e6941d8f1cb89ac16b7448050bb943a0690757f59f47f66419c4e9ea6b86aeb034efea199c7494513f67781abb26f5bb045248627559dc0419cae14069cc40feaed9f534f31d6dae952eca9a121aa4d979268908ce3f6ab046856e2729a7249fd41c978507657fb9e2440dd)
(pk 8 30 0x1872b9dbd43fa30ac4316fb052b212fe8112d45061f90ff9feee60a6f887eebbc8a4f0fd746b7b2f4e4aca587e694bd324c258100d064d91fde4da29443e20e7eea982d12bda0d8acf97d4e29c10c374c5becd3b98bafb37c444af696e2c16b0bda5bed78fa41f9db0d12fbc08a195948c6fe8a0d16c12886aad3cc562ede8be91e29cc08e79ac5ee95a298b16f79773374196e8a44e086a87c8fff0367aa8d75aec94019a4bcd38f48c2b21bbd166522b3c6a1d6c13bf29ea85fc00c53a593d073287c8a8bc67d0edc497364f32a0e1f459167447c6e799ca71d12479dca5c6dc46a7e8b4191401978f824969a49637634ea38962f5d66527a0ea68d41b33)))
(br 172
(br 60
(pk 9 32 0xf43ff06726f125b94491edaeab25aea940d73b4e53a75c58713aaec35d69521cbe64a2c496e54a1ea3c0d0b3eae51ea971d5d73c5f1d9c9eb8c0da13d574aea7d040881b957161c0d127ec06e5dc6da87a04a691e5aee7d60a3edea088b89ac727d9ea110e6c933d7feea348f3d537ca7da3a4b63d1243238f5eb0db3c8e90e372357429cb3a2c9fe5ed0bd6438857510b7debba7f46dd8170d55d60753643a2dc35b97d94ebaa24851a5773b1b6c8e81193475a40d218feeb9704a4bab951a4394e9d652f1fca29d632d17d4aad36c30103c04db4a8bc84b5129bbb11e142f957fe23d44fea47fc797a0d61bed771a1eb1fb91f7ff2f1c933d4eb2629d14578d45c57fb237191c029637d93431d1fc5fea9e46b3c449fb957a0fcfe3d1274fa9b3418feaed323bf68d2134f3c0d1fd3cccb16ac04ab0a27aaf04437de3ff13f4e1fe1deb2ed4f07)
(br 71
(pk 8 25 0xcaa6a0eef7ad064492a7fbb0563db932907e53d48b8cf5c54eb04e55263ba2e85f5b98bb4496b72c7995cc46e35db4f283f7383609498ee9cdd3acf80e67a799e3e14f3ac64f5f00f12ec69ddb9cf5dd052efbcefd2a57aa3c06ee47ac6efe7146a37e518fbc298d3f8f62595ac712fbbd0672b9866ec13cc67c65a8790311ac7f2c6e3d5d9fc89403fd919d3c1486f25a1e6519b1aeb64c4fc11771d44978111f0348dbaad5ea792bdd2efd9bf06d8f47575034917dbc8878d3eed41772304f43387e7d99486feb8a19953044e6e41b5975cf71e539582bbce23c7abaef72a9ff)
(br 49
(pk 8 23 0xaec97f15e3a20f1dfb3951d8d157a40a748dc646f0d034f544996eb0b447abbfc753b09535c3480c59635d6069221e4742aea22634cacf3fe0982fb421790becca06ad415a6f53d10972a1c172173aacaeb50341e8655fac475365e9d29bca1aa21950bd8cb4febadca8624624638972a761247824faf4c726324487ec4b4de7936488447aa457a9d622929ea5eab6095c17fc1f03748ebfd3a9b5d5a640c0d695d648addde3d3fb945e468d52121aea9)
(br 27
(pk 8 27 0x61d7c0268f7b89cae2d3ff36c80cff012f0bdc6244ec742862b4d7bfe81d994ab0e867ff177b445eb29e0e4a92b741e86ec6889286e5f198f4d9ff9ad2aef0111b7dd6fea23aba82ebbeae601214f2dd1b8c29ef70489079ebcaca729f9ff4b040484d1ba696cc2f08a0e5db561ca7712f8e2b70bf45e56a1f844d7fe9529cbf767f806e8533d2c45c8739fae355811571cfd65da372d7fc1b21c0d01559ca3f573bc2b19cce44b02243af67e5397cbda039ca799ec6baae83c05912f7fee25f1c93f9cbb475ca7f73aea04634c542c394e3f80b9576f2c3b66325cc4f0a5d51d5dfaaacff7a94f74735df597576bf7adf08714c7e3fb)
(pk 9 26 0x5351a427f17aeaeb395754d25adc9bc1e0ce3d6e71e0698f527285028845e1320247dd2757b87f583dbb46b8a24a58da4e421699eb958c0d3954e799fce5da0729e0e81b4d820f678083391e5736d120b90e8d165fe52ab77b953adce0b750bd076e40dc858f5d63293fc74c98cce9eea3a3d3cc248715319f746b7f1fe0ccaf2e5df99e5fe70bd9ef3a23296d34ba1700b0f07f51acbb5d1e89e43a3d8725b89a772e926fececa7394d62b9f94e2ca7496c9b04a7bc33550b9c52ba1727428bb57177377419c85cee627908109e14592ebbb8c61ddaea4b23b481a8ea273c419d9cd365a438b27f0ffbc3be70ff3ccf0d8fe9e3f810373a5d0b9cb8d07f5319cb1bb95d3f20d1e8906736c84429e1cfd80a74c7a0e4fc62f906721720c723b475740dcf3bc281b0fef41741fd4013fc394afb2ee9f88965a390e4fdc5a47a520ba25d7290ca4fecc88f763d7ab4db37388367deb4ea703ebb0748729d27d4ad1057d96b8c0715df64103527d4a2482c53a7bd4cce9c6f9b6ef728090bc93c36724f4fbd1296b627c3f90ef276ba8b23d4e986db6595)))))
(pk 8 20 0x712109c7713885753e0720f8705e715f19944b607a516a1727c770a0527a9c71c6423d3bd5e7c2753c86adacbae257088ff8d52a20f1ad26372db91ad64f2d4165a82f194e4f2578bfc81dd0be9ee2773fe0e2f2129dfc8ea35a6144fab24f9e9c876395bf783fb9b3e276b2fa2c66c639daa8c4f3d3ce8b0e83fa98642c124d1d22e1de640f9d214f45a245ed174f4492775224ff13a1306ade4595a9941ec363f18f371057f89d2aaa48ed129d2d6be55d7337b5abc761cfe80e3971275ade679c64949f1d459e63b3d1de2e3cf1a4c2f2bffdd1dcfe871f)))))
(br 175
(br 154
(pk 9 29 0x1ea7e739e4f2ffc5ba2f94e2c8e8b88dc62b91b36cfbeda9a7fc58bc7df91f91f362038b98d1c469fc74f523e92d55e15a2caf74a5799d122a4b7e9a40374c6fb475a4663fd065e478fe37e969e5fed29d353ea3a9a14c53194c699f1d23d3ad2d6458ee8b672d85ba929a8d4a6cd5c32355c571af1ace5aa682ee76cb4b3fe85ee745046abf3d1accff79b4853198c17239ad17f5cfe4ffbad6a9d65175e0b3cb36181bf933e9a7767cf20ab42b199e4fc8f474778bba67b4f1a33f14b47d893e4723f36be31982248b659e47937fffa3ec6c5cff4751446fd473e923f2baa4a45458cc9b91edb0ae1408d623e39d10196fcc1239901184ceae890442495c746c48f98444f3653fca9c69e6ff45aeb23dea28bb8f1ccd3a5a167e5fe0b748a5354b34948ac379558b3f52b82dd79d671f)
(br 157
(pk 8 31 0x1cea3fe027d7f631da2eb709e0ecf14a3a2e6d4d20e8a488ff290eb5359e478de838e58c8a6d90d56ae6b16d075346a4895928ad7a98fd146e8323cee3ea399e8b1a82e882bff304228496621202118644ef57f29d17366791dff0624a8e7745c932cd78e8f305168ad916d34c7ad847517d36c8600d16a6561151e437fb119d198012fe4a4982c72715b0b7ffdfe2cd8517fc1169d9838c2d9f9262f1cb0e3b4784da8ffa28cb9e9d16c5b515d494e3a5648b3d09330225b83182fa2fff0135901966651d81ba6e37183f62c8495dc92b28ddde5b22a38a2a54dd23fe5652844de060d8e59e352fdb2ef32a12c78030eb22909dca48647c3)
(br 163
(br 167
(pk 7 24 0x2bbec7ea545cfeb55d42f62a1289124bcfe4dfdadcb5042fc11ff9220efcd11bb3268f45d4a0442fe2f23345ed42f8eaebf429f9809663f84cb0ead4b5b90450901474f37d1138cda9af21ca3af31f26d5c9bc985)
(pk 9 26 0x57653185a54a7ca76e1f0541c237ee4ca7e5f7d9fe690fd44937f3fe35937d88da6f1e1f9ffa4cc31f2bcf3eef2c7ab8772aa6bec5783ad4570ab405334d815fe7efb23b99170ed07d2f239dee6f2ea623a51d4691c156bc4576786c87abff8ae822485e4145c5923fd8a7d47c94fefcef5262b2814fffb1f3fccad27ffdf123b4a2b8aff7717d8b2470f8d7b52d45157b7c7f4147bd2abb475a75187dace3a0eb315c4128c2e17b0e83aea436cabbc80a51571f14788bd413330727f45f20b9807e2b882975fdc2fd2c79956e07ad16bf90cef95fd139f6d4effe71f33bd6e7d2c81b4121a11ad44efbb1e650caece3a915d2a1ffa5a7224a563fff829661183e3b2ef8828d4bf0b8aee61d95ccce4adc9a2082fdd6a77138fecaf33f6f853295075d8be540864b4fde4a8fe0e298e4b5474a5dee49e504bdd2cf20d1cbebb15dfd995b995c7e92afae23fe9fb53817319a72920abb7e1f664b5e21d94b2fd029bfe6633bd96946f858c614642ffd3ee967bcff8e2c5fa7db5137679c82c4ec13ba56dc713b7f9911f3294ca317add6acf3f81e7))
(br 166
(pk 9 22 0x9b573966714f3ea3541c59ca82b1ca3391b0ff742b273d44f6e7a9fddcc18dc148a471474d61d13b766cb5215a8b06cee1363a13add4a2f211cad52b1a10bfc838a5157a28a5fb1707d16f28e2030b8c8d050f9149bba904910ac1b2b9fc819dd0e3fa2e567fae9455e64a3717a9a5652a5fb0e5d2cddf4830feb66371876ee4398eea95b49f6e856660d7114aa9a29a0e26a24720f98f57fd135073f8e64a2745c7743b0c6321cbd6eb58d3e8d6562ebec97488d1f398ec7217afd1c045fd4d0bc40fab8bcccd35758ae84577f15e2e415b98cb5fecf9fc4fea1fd8be6e8f519dd9d03eaec68badda241471054a5a33959c4fe47d2d6107143ff94244e9d2371947c93c9ca5406fcda9e50fa702e951782ad44741af12ab58ef6ceff30ee471a8a639414da9bc429ba7479588e6b105ff48e6c561d2b5d6caa7)
(br 159
(pk 6 16 0x11d567f1ff8f51678513f8b18fcf5a63eea23eca749d5389d1f90347421fd096cd8489f8ed173318f276c88eae9b0ad4d2f5ac930fd4ee28bc945729cb5143f83767e9)
(br 158
(pk 7 27 0xc507fcabc66a4142bc324d2536d4d5d48a62c598c3c7369fbc21db96fc3ec3b8e335d3e0fe796851ef470a2678d45c911532d6795ceda206eec17c6fa8a2c50789c14d3fa856cf5db448a5b361788725d2690f9e42dd633f4828bdfc79439d)
(pk 9 30 0x13a4414ec79fabc72e760684a74b6ec66474fe861b6a71fa8ce71a1163b8cf282ae46a919eae538e51d2f6882f39c68ed3bc411eae538e4a6e2fba8c4963d9e2f399fd083e53adca2474af768e718b1158f30ec690e392168da876219fffd9e8b19b18bd4d2f94e5360d82e253a4f2d64e936929d9921c94d8c9bba8561de945901a3ac117b890dd1a20ea75b920d89da48669ee9df945a3773725076fd8cbba24328c4e074db45aeb253326ba6a98db326d755e9adfe895290d4d51cd12ef00f9c1b304b7485f933142e693fa54e7734509d9f1709b05dcd077259337cfe46d4d577c6a442f11b68ecd50ecd624bbc85166f94e734726cba8dc5239fce6ea577bb6a3366cf21836e4b32ff6943919c47caa0e9d60d8baa35cd9eff06d0e37f7ed2a6a8e7171af92427f831cc39a3da2dfe291d170fb0ed9779b3664c5ff2139b98a91b5365076791c8dfe51a41d098d4e7f924df9ac876946a8e0edfd45a98cbdcddb7f85)))))))
(br 154
(pk 8 18 0xca38df3b18e5f64dc7c4e6b7ac6573b0415def587cfb4f197ccb5027ad4a6b5ba545f1d5b25bd66b010eb2d638e9376981b9cdfe2760bcfd18cee8e80314ccaa62c47b047cae63eac169e772944c9f23d8f52bbc2e2254c24d6dcbbd48055c1763c16a57abecee1d78633f4edc608fa6d8d6e4e2ce54bda369eaf46e954248f13e3a1b6aea457b734e054d20fbc52e6f3f5eb09c5ecf5b8d)
(br 166
(br 122
(pk 6 19 0x4b07a9a41ab3b8170257da83d371d798fe87634e9f7049b199dd3bc45f305cc9be3751e775d32345aff2b2f66bd26513c72d914dde2f4ad6ac53b9ccb5275b)
(br 112
(pk 7 26 0x3156c4eef244ae43a46a0ba95fe42ab3bbbc9171045fdea2d97b644bcf9f69a6516cac5ad3c6a7479a782a569d7ab3ecca95fe57f13d0f5cc62ada37c9e48d5a1d9ea2e334747c79cc91aae7b)
(pk 9 30 0x3ec693a54fa8717c5a16b83eeac7a748a4b7a8e53c5b7df246dd78cc1ab13c3e5716cb313a8747248e301bea2df25d542630cbcedc197711bf7143253c6b9141b5b2cd56438d8f0348195c01aeb3bb15178e8c712d33ea18b318395a2f7fa7a2d5671cee00d8fd23254d21c3063fffab62db483c81a74b5f46a9e4395c79a79956ad94b31dd671cfb8f295dd16c3330ab390552b4c3e7357bfd695c87692d9deec2dbea7bbc6b97ecf91d8388e95c769e3530d21ceeb546b15a63d9c9f6955e7ff93328d1f39bf8d29e355d60f4a908bcc95356e7a9dd1257c113b4de7441ddd9e8395a69e6cb6d28b9b93d9582f8e53d8f24d6a75166569ad45ec39cdb271cc95348744a6d75bcadd2a2be0a56774116ccc939ff6a7f7d25683e90f56e5e1cbe851e74b2a694105e7ac65ad34d846ba92295a0e87095424e3e1fcbd2b1ad59038b62706c7c8efd45800fa6c308c818b67d41dcdd2b4a85cfe1d9e8761f4387a722d9167ba43fc8c0dc69a75a5f25686acba9755b45abc7a33692ff9a7f1)))
(br 172
(pk 9 29 0xaee22b8f48fd22f5fe6c3dd1632138e0806aad0dd53c3dc521975b709f1233d13fefe3b5347f4b37f3ac15d5b2c6ca344caa428b7423d3286a94c1e90e0d92d3d06bad8243216320ad5deb73934fac44e3d755bdd884665a9568b182eb52b93a424995d8c160c4b3912d4a0e539b929d2f58792a292994e6b0f6ec52fef58284ec6ca68fa9376e1e83c75f90ccbb427f2973526f96a95715c33b4e40db93b712450937a27a58ae143ac4e81ce65ecd8e47f436287a846ca90f94c89b710facb714c3ce25f14f04c13ffac6840caeb54e9eaeb778db8d0eb2ed3a0a6b55e888f2bb86867234971223f0457c623f265a1cdb9cc43f56e4ab422789fa2577f0bdebeb8e80b71328799e0d52892bb0bfbd0731853fb4c0073b603777e347bc9fda6dffdcf594ba4085f6a0ccbedc656fd4d53f836950f81be2434ff06a957652c1ce36a17db8df4072e59e9626e2f4a997bc5530bf8af4ff43cc833e2042e51b3c7a52e608d85c332f0bd94aa663d95296e041f4f7ff384f06adddea573a15b)
(pk 8 27 0x1eb44a6dfda5ce2f19b1816b432693519a2ed34f29dce7713cbd8d039c89aef0e4a67aed45a9cdb81eb4c0e8bc66d3a0745ce5074f5a8a61932de9eb732902c9f4a0e60eccb88fc7ad329d6e145297e29f5fb642c6ac14f3b8a6b707d6e1427056fd4a8babda58da61f39b89dc53e7304532f2938da89a05b7e268a6ca38b37a79f83fdffe058d4aa605b2baae71ffd629ef13edcee2f3fd6ec640c3e142d7f60a11fc9ad61bf6e29c2ed3a95ce3b4ac0a7a7f072321f6ca9f0220c93ff81f83c6832173ffaa66f37e76d3892d9a529f51858160b6e0cb58a6a9070a64cb3e7f05afc17bd09245f89ab9d3c525394c02fc79ed4d2d967c4e08b32f34746973b1b4ce4fc3b9583b5f8c8f4ee2fed406f913edce2d66373f581)))))))
(br 100
(br 175
(br 111
(br 95
(pk 8 24 0x229a9372ccd147534c5874faa55e318378a6d13329aedcd1564a28ed58729312bdb9da7f5aba3bf08d432c7969fc052e775be09f65ab16896ea622b049b95c8ef27e7d95b12a864e3e4feff05d6a3b79a5da7044bf25687016891d6ec12baef3845c2d4c55c3a48cc68ea4fb8279bffed5e254298f906409f60171c8ba25794cc7ad3cbb54dbac71154d0ff04c4b30cd8d484dd17fca68ff3420eace0b0c5e59bfa5767)
(br 53
(pk 8 34 0x2fd8ebcb95d06ec176776a7da2ef057faf46ba0de6c392662e312f4d1948d6c63a6b264e75d7716c3ca6c5c0a51fd4516dc58cc34331d663bac7b0c0dea3602998d77668b8ef8d764a3156cc5e29598e715fa3cc65de771c494cd0724da723ca483a6d9c2d99863f3acf4d0a45306e9555af50692e348ce39cfa701bda2c7f4c7a9b11f4c45321f1b8e78bf3cf19b3140ba2beacee2c2ecc79fb3b03e2e02bac7da4dbed76ecd5e498d74949bbcd6745dfc34fe5de8ce035ecf45dacb38c4d17fbee0367e348d364116dadda833faf86095333066778ed6c11fa403af4bf20fe61df397602c3ed0378d51447b8e919da0acf30d68bf85dd524c786e27f2ba3b3ba1d6336196b86766e3be3579f8f28aaf07fe5c46b8a4dd9e57b598b8de6767da080cff19162e315f49637)
(br 59
(pk 8 21 0x1fe3efc96e03318ae7e8336671334acc43f47534579b01bd23f27dea62a94cc715963d3e29e45fe03e487f9763c6ad4c5e6cd4d23c3b623fcd9f4cc3b470cd8d2ee4b7e1914df7a75f304b4f1cc34d9b37ab259fb326e79bc8cbb172ae3723c3f3156e33ef530fd8d8a9a46f3635cc3b1f963619a3766f14c174ab0eaebcc04c3f606f2cce34d3c96cd9e79c3fb391bffdd8aa5dfd7110eea56a6866c48a5dd4c3fe3d766c2e837c8cc35c48fe4bb2d19c1c77609874773e3d1)
(pk 9 30 0x1be0da25658767b3445e7ed89bed71ccd2e5fe52412b27773acd534589f4d724c5aebd5349b17f07f2ba6b17fc436fce2907f31db7fa2c5c7daec06fbacd5f96d66e4dc22235dd9bccd6d98acbb47ecd26e6b79e9c79ae9758e7e5b8dc8dcfed381bd0731ddb16b8d71f9868b635e9acd2daf16af8cdfdb7173b4ec579a395606e34e43e888bfe2dfbfab759c47e22cfa771ca6e69c4759a72f7f589a2ab419c759c05fef330d0d7e2d982dd3744b5746d8f1c7c33bbb59a6031d6b396b9fe7fdd8785e3b6dde95aa929195947637fbb35359e68ad66b1ebe53452c41bc52ff14e0357b0ecd4ab0cc45aec677b183d877ffd058388ec078a0373fd6d6e774ade65d91463a2c3839e63f635352b59b81bd80f4e14b171cc310fa75b81bc037a2d34d6ed4301bf8b1b1fff45b80ee9677d7db0e38e7ecd7116e5476d55b262bb6033c73b4b5d06c52d155ff2b1141bd754d8b8d388a2194f7fd59d8659dc740c78eba9b998537d88e366be45fab3bb3353c120eed71d6e6096da714c82af2fca8b641645ff9a76e9a7fdd0fe5671c53b))))
(br 116
(br 131
(pk 6 18 0xedab3ca4c17b4f323c1ab9da3ac846695b3c47b389cabcd7f9e48e9197e76c59176719a4a4283abcfc229b36fd252fcd642b3e9de6ff67e33ee1c19c5bcf1)
(pk 9 27 0x2ebe99f5e20ebf88567d8ee2febfdc404eebd14e462fe0e2baeb0c28c5bac73e98e7e48d1c4256d7afae2cf7667db7d86c536cbac76b1f75e3f2197e8b5da12e93f93897cfa8ecf799add9808a60a11cac837d7faf4b969cbe4dd86ecc7ef348d9bc8a8719ebd9530d55847678297d1bd6c7627fac3b898e43b0db51722c4763dfe3b64cee1d6d4d6d886b9ade662ff68ea62982846bd95b3d8f21cc75341761bb5748a660ee9a6394abc8e3f18eba6b1fc6720bfca6e788f8711d15db26e8b8ccbef3c67dcd10e8b1fb0d858d75ff6720cc3dac78bc5b2e5d5cb0e4263e2839750e7682b7141b1f9fa25fcdd916a4104140b7bc6c87f34d10e2d5364bdb2ee68496377f433ecfa15892eed1fb1a297b2b24aed41ced455362e24b1631a6d9c8dde4d6337697e1966ace83b198e783799e35c19058714c3f42cd3baebb45b5d97e770379f47fbbf6123d10513cb8fcaebd089a9f10108c03796cfd7b7d808d75e3b01b1b53ed3cd1ca4ed638a616feaecc73bb530379fca73cdf81be9a2395da989d9f075a7d1ad1c15885b759a5ef6925e253719f515a98ed62c730e8f171d))
(br 117
(pk 9 34 0x1230ad56155f62d160c04532b8c7063716c71da0ec53188ac7a3390b92a6c5fd98c19b47f02efab731d7a195db1e2ca95b6323dde42c7b7eb54a8d769cbf2f94a9aecc66fa430ae0d760de45d9c04fa538d0a79e8b8b7362da0d6b532343191f1615c47642b769df6c531abc1bb315ccc2b2d3fa2ecf3eca7535d8c5b580c455b4dc7433ba1166d9e0a19e52629b9acdb31d5fe88b164241ddcdfaf46a4794b69171a46a2d1c8ed58c769f9c2288f45a6dcf3ac9b2f710ac7adc63dd9779e42058d2375f38e83837806f83adc9bfacf31c6b672ad6734eb63b23b0722e0decf7666497e47c65dea616d171bdd3f318e21948ed59a35cbf6a671d76b663ddcd4e0d56228b76a8364ceeab6a615a46bb36c87159e37f7671df755b0c32b701e700829f78a55e3ba3edd0b5e0ecf3bb9d1a7e6062dfd053bb536269cb67d3f638bbf663c5893055d2994d1d97774c75a2ac8be7632288b8a48d4d648c9ba368ac91f10a63178aaeff6106525c91ae158c8afa639ce2b0d8fadb0738e73dd9779e73b01b106f0fc5d91afdc4b921be9c76cd2d3147e2b7d8a749b3ecf23cdf9)
(br 108
(pk 8 23 0xbb06f15dc48ed4de664e329b86427d718e86bb1cb7710c9cde6eda465769c870120f38fa8243893f2e79b1f6b663992bb76da9b9d172ba3ad631f901bf9ffcffb399faf66adc6aa72b2b39acf2fbc4afa68831bbcdfe08f20837f93c8062e7fcb6ecde78ac6eda2e8edd1c51e563efcaede6736796cc6a48e5fa0e43a56b3c68fbe2ab67cda499595abfc7ffd6697eb541c47afed88b1a7fc958f23a0de63646d358a46b2445d3ae9998c478d59d74acbcd257fb4e06f5f)
(br 103
(pk 0 0 0x0)
(br 112
(pk 8 29 0x12b5ed5e0bb0d69a9cd84effa42c78bda9aed6e2db39dfd530d139cb8cc6ab52a776295e92837b1e958bce3a9fd9f461fbd4c15176362c198c0b2b6cc5a475b73e2d91f3cd4d2bd38aafac712b7140d899e41e9d5cc93532dbbd2225994b7ec24129cbafb2d80e9c06f7701bc82da63471760c0de34e83f6777f00363210d806ffbce065920bbbc059f6691c2b2f5b584aefb2d851b569f40dfd5300dfa7623142aec05a717717edcfc7c9c441856d3a46bbaf39bbdd9893472e59ab3702b6a33a9a61bd16bf938af4d7389998d7c7ecf8d)
(pk 9 31 0x1b50ec395c4ed4c531ae8d16c943ea2b0eda3fc6037e281aa2a0e6264837d9cc5cd0b516561a8223341c5313b1b53e22290afc8ea375f05fa2992522f3106fe705f07cec7a5e34fe929f414c6ce8382e4220fd8b3c1822639372b292e3334c7023ce8a18f1a932e463937c3863c19ce0de0890de9677d98ab8c6dc338e919cfcb77d299077394b058f31c535a31011c7f3cacd11fb9cc7d4cc66b1631df61dcbd6e91966bd2e5068e9690c1bc92cbb3d8d8f6a633ba3ce0e5dad5b966119925f3ba563b45c4ed4dcebab648cb91d98ab4c710de137e95e15dbdd2eaf79c1719a2be20ae47163efd94ccd6231e346298bc722b6645c49c5dc51739abd73dd9c50dd0c64aee0c14f89ae0c9af5a3179abdbbd5e2b419727f41c762748caeeccc59e5b22d69a9862c9fcae5b1d9269282ee1a06ec7beb53219090e8a322876d1f5b5a9b896f1f9)))))))
(br 185
(br 151
(br 166
(pk 9 30 0xb42f18e1688b6e3f4fa8a6317a54c57ce3a4ad397fa4c7162d40cc786713d23b567fc69fc62dba465996a2cfe0daec7ad39b557e48ba1cc696632d41a10bc871f4ac971fcc0edc046a0b33586c5251672e4acaf485abe8723a1b1ecbb1f18a3767c7b69b8aec5e952aa5c1b2587cb6ad9ac33f846c795506dcaed819ac9a9072ba41e973687c5f3d8b3958360dc0f4b83684cd69f261b35c5e45b0dec841fcdc576d3aac5abfa43e4a88ddb4ac5e3d9b5e4f53c123cd2fa7b174b3e42e336279a5fd4d64cc5a6f2f3211aa08157ff198d660f5d92f1d4ac97c3b730e547a4b21d5640c1b3f87c82ee05256e92125f181b57875b4c9576cc3918f6ab06da6e2330fad36a798fc85ba50dd56618112d09fd06ee1c98327a5b120c25d5be97d3d8c4963c832f13d088cfa6bcd19516f912b86ee2107759349dcc6561ff4bca08826d1aecf8b52c01b88b60d2b20c7c85e4f44b8d6b06fdaa9a42d331f23d89fdb2d4ac4b417110f36c2a7)
(br 163
(pk 9 28 0x4b0019fe92df44a73ee1951a7896da3d80dcf463cd98d7be4f593c6af25f8dc068ce4677ee405a7a109f3ae543d2789e5fe725923dfb3dc93bcba34d32689f2b1a247865d563d2f3eb4bb12aa244d579be06b0b92df8f653b8bfed43bd2ac6dd492ec21f8380de9359dd6a5226a0eb4e7359cdc585ac90c3306dbf1ea6c9e5e178f8c7ff345ddde34fae0e6690d08d10ca79a94e3497bfd463566db8a34f6fc3ed64eeef25faaa4c6b712ccc6a43b233d3c172b28ce2e1a7334f87d63db3e3529ed40839d3d5e0dc4d2ab8bc8d40486cf6e56b3e17d3dacf58d529cff4283bf9deff17cef3334ffcb93fdb32f56907b516c99c339734722393231aeaf22b4e2f258035eb4c227ff13f8b44397bb007bdad87d263f26d1ece3b2199df6297246ebfa4d1d39fea360f16c951a4b0cf643317a9ac64b6d31b4f930c180381b5800e9e7fe72ecbdafcd8c2be3e67b9fd)
(br 195
(pk 5 21 0x2d58e96c905fec363d8cdf2d7129c4d4495484a4fe9590e97)
(br 162
(pk 8 39 0x354b5ae1a71c1e165561bf955932cce383c1b1ec35ff70d6f8d78f23da6c6092df4241d346b1a97eab68ee4a35202f4b263db197f2a197119368b58fa0724a61a5aadc340d06d8f1ecbd3d29535c43ed3c2694530c166b1869e979063566b897e55617fa9ac7e434e8b897e3da2c8ac321dfc3eff34b0c2c5ef2c63d55cb89666cf8a4a3e714e955dd80b559597612d6afcd80b35d95b8bb23c66b7cd0d5372df08d2b70d25db96fc2317abcd61f368f67a55f916e4c4aead0833d129d9ecf866d9972423d8d9dbbfddb4db679c5a0b22d09a85ee730a596e30230b451e8348c6a5aae1a59adc0dcb52ac997d8e10d35b0979f77d639a3818c2c734e89ac2c0b20e547afa9b249c508ff0bb734904d31731cd4bd95b1)
(pk 8 40 0x3101f97c52587d117f0b12fc0e8ff7d0ca18376aab63b0cdf3450e35d269023ee937d561910c096b84230352ac982d8fd63d89605b0d8b59eb5a9ce877fbca547b9700d92e5d0dfe638d4b34aa251d5356821a2ec0cb54232cce3946c80c874cdd0689d2ff2066b1f8bc8fe27f9ae344b45c7ecf1ec5e4bd5966119e8be47f7892a37dc0d614a9bedfa258626e9058f47b05eb5037e967fe5ae20f03e5c69434747a5a268f6e2c697f59f5acaa1190e023546db86397ef25f2d61e9035bf712a82c625e973c812eead9e11b2643cd80e96a551a47a5e0e4abf9045aa558eff792d5754b3618b5fa1936c491b72a5995512fb9bec2ea89adff3846ab2d011ea352e8390ee27f524ba109702c397e8d08d84c729bb211ea2cb305b2683a55eb1f26c6bf5cacf2a7)))))
(br 154
(br 143
(pk 7 21 0x29ed6185c6ff67cdac4862761d9e8b851c19a3f4d18b9f4289f80c57f5b1d2637693c7c05f1b487d5684906aeefabd128a3176dd8fba6b745aeb27914a568f5a558b0cdf13b4405bf295dbb9eb31e9ebb3ba58117997ed127cd89663b22f52d9e7d014307d1b8c0a4e599dd9bdac4f550d2c7beff28c2cd214cf02bd6c85f8576bbc5ef58f9dcf5938aad64b5b)
(pk 9 36 0x1cefaf3c35240c8f4aaac8ad37adb90a0b986ee4b69d9e71d8f13800f1a75b92db139c767bbcdce891fa5da087a7cdf0e80de2cd1598cc5532907bb4db458cc8fc78a70c8b6d0bfdf6376da7754a30b3682e0982c90fd2c8b1d9e8f7d819c736829924b07a1259bcd8d87eb3fcf623cd247fd1a2db5bb0a93bb596a5f45b19a3eb36b0c7ba6b10aaa5a6cf60ad1ddfed2d3bed864794c61f6add8f679bfc1890356d51a53763ebb47ec39db6aedb3516c7b19b017f6f463f37da72fbec041523d26d258a568a634fb2ab59db36e1bdf3b9361e3914453f19a0cbe4249c173be0a0badc45625a9be926f6b98de7fcb714fecc06a31af2a7396a58f605dcf1a35b55b137f56e73b1e9b5eed55664bb5eb61abf642ffb48945fad9a3f63d9e66fd799e7fda28b8f9df1a4296b3c1731358d5db6c87c55273d7821affad8c5fe1f4501fa408aa1f527fe3cdb1ceb336d86d3bb6f21f17f1c5916964dfd4f))
(br 163
(br 111
(br 214
(br 117
(pk 6 14 0x2f650e98ef6835f1480635ce6f7b7b4f48d76ef015f98a8a77d231768ab4fc8df4e2f6b4bdf3a2f3628da7a6a47e48bbc9853f221553c3ac537d2fb35a769b3c8bc187e4f14cec8b8133)
(pk 9 25 0x578fe27fadc4a403764194dbde295e8a29d3e98ef5fe889bdd1b02b727e2f389a97d87b3cf4be8980d488fc139b9a7c34aae2114fc09ce0dc3541cbe767daf14df62282adc6a9e7d17fd67ae0ca34f7d8fc6a767c6f61f987d17d8d5c44f838b884fd97d4f8a6c55d87fc7cccc3f0fc9fa627a2b9d746c5e5f9b0b7e2f58a6950fd3dcefb13d7e66c3b140dcbe8dced9e77b67b0e354b372459b34dd9d780dcbe06a3a7f4d8032d713c8f611e844759f441fce3ae72edfd9101ba913fd6647145fe881ea7a55847e298299ff4a4222f5a3a4391af804d42f7dbeccaaf303afbe9ee23b5d999f45f03585a6c141df54646e158074f17dcdc4f02f5b892a6a79e28fbbd9074f1ab88eccf0186b8ed8b5eb420f1771b3ef398b9a667f044c5229fcbff322f5e6033505a163a7f4f22ec03aec6a3b766335fff06a41deb0a62d3772eff9064975b949dde4332f67a0e0f2dd114c68db97b33c50ccfc2dcce5e3a19a79d99ce66be0ce0c5376d175a9d9bcd7e9a5bb88a6f33519295475f6f37ac9e00d4614f334537c3e3))
(br 98
(pk 7 26 0x77febd6cf66a3aed14c149e77e0cc061b5d97b46fe63f20c67db0c6fbe8bff90cfb78e19bccec7def45d1b8fdb979c8cefa466b67b3578e4dc222ecc76c68dde6bb5a3fd6bf9a33668bfcf4a6aaccf34b)
(pk 9 30 0x6b30b0f06b734734b9125a77dfe9eb34585bfbbb53d6d1d6473fd3b0033d345ffbc3d5a9723230faf89eb0b1a2d3f7aecfff60bdb3554ccd8c0d314745e679ffd2dc2cfee77dc1179ff3bceffae77d89616f5bee1462b1b0e9338ecd9972d3b27f5f7058652ae22f7905344fc9608c1c197d8cdc46b8dcfeecc77da2a98feda240c967f41d2a7df79a83bf4507b505a5fd6fb5b817ff1ab7e52bf39dded39033fa0eed3ee57ccf59874538df59eed258f44ef5bbedca6147a22fed587f58223d3f9a297bb6fca408abd9ae3f46bf27d4b05798d4faf36e5d94df619b9ffc09f6c63f41caa3d6457a7f31138ec322f23a152b7fa54a682afc4a80aa982cd53c51b0e27e7a7599bb48399bccd7e0cfbda6834eb7fad0238a24cea999e318f4ef1c41f4ea2241f4e579d98dd983da71df9081bce8c76799f8b5e3720e9669bb3799ac91b4cfc4f498ecf3a72bc1b8a98bf4dd1716a5bf9e400e3a7f76a2e0880191d33d30038dda723a960b53ca506ff1d92ccd231fb4ee2c6c52b705dce83b4717be48c0dca36a1d535827da707b72af3d3fca6b3)))
(br 143
(pk 7 22 0x17a5584bfd3cbe35d6be980722e4ced2d953ff897ad67fd79db1a0fcb8b49db207d3e9b8c010656e152a0b9aceffb8c45d9df9f4b46b715b81acf98b65fe2f4f4ac4f9e7d9bf83bb9fe8f308fb6b3fa78fd2c2f359df44ed9b)
(pk 9 33 0x7efaef2a9c76e4fe631f69a46e77663b10d09872dcf31b7c5b9a007b2359aa6fca247b19a2e7397b5fb15a71ed252102b3ecd213f96671d069180194d0f2cce38fce7ce48ddc7f41d8c0183c5ae1f5a2d4333ec59b33cd7cf681e39f093cda35798091ebd77d8fb4d3bb99e3e8dd17198f6892d1fb455e8a3bf8cbf1f8d5e62a6c06ecd5eb3716b8d74d7391443b25f44a2e3d8cf26079267f2cd075a8ecbf4d8fc3e35e7a2e3d9386bd31e6024f1f87deb7d90b596e00f3c5f6fb378fb9fc568d66d797da0e298f600c9cfa769b3d03c8b83d0fe738e52890f41aa31341717fec86b539eecb7777790a0e29b3d69cef3f46a5be319ff8d67d67c6b8d6aeda0e3d81bbcc7689199e50b4d2c69b59094a6dff2b1486245835ba4ac38b5f19cc5b5ebd14a9cf580b3ed384696635f8fa731d92d9a9514d49be02da291f125c61f67d871eacddb916b91e45c99da7e359ec636b76f11075bfe359891e2dff2714cacff0fe7897b29b8d)))
(br 166
(br 123
(pk 8 32 0x4e8dc3117ff77ad5a62ffa8b60988c78a5620ca84195c1702d580b450707eecdc9ed1bad79178af16fe258790315d88dbc48ee98d6c7bfe560f9da7986ee1be278949401a7a0c5e5f8ed76ef25fea746dfc8a40cee0f00362958b6556ed3800cb5cdd5111d85e82830b35f68bb60b97235c8a2f5dffbbc02c8c8a49ad8913379518db896d79a2d8dc2798a5e9896c90b6468dc81aac537d35b4d175d808eda7e235d7e917dde92993362d79a1)
(pk 9 35 0x146057fdba0e63d3c4fd122fbd6ac4c340ceffa0d954b5122082d1acd68b708d4762f28c09059aab5d69eef13c5a6a1953eef179236bc31042e0eb64954c31d8086c4f77df6bda2ff1e38af6be2fe18a79558f2d206fa1fa43e1f4be27ff3586a9df1841d941a598625a78978f38ebadde0f5ba5576c14ac5aea68eddf41d16455a1fd6866849f55697607862cd6a5582bb386cad3c83c635941a5b0e95a558f00e6345be96c6e6998a0ed39ad125bc48b41dc5dc4b13dfebc63df589fcb4167dd3abda20de10fed64f41d22293cfe3e5d9b337dac80b4cee0aaf1d0eee2570352e95278be3e6b5da560d9063a7f423445f34dd808ec5e0bbfaad9f17d5c82428dd3e6c9b631b31d634b1ed6a3b7169a9c69cc57b22cb3601cb50923a8ac7a260d77a441a574b0eac7f31771a624f730692a9a06e55448bf199b360f21ed0f30aab74b8a7bb4055a3d92d7c5fc30167dfc84662f13b058ca743886f763fb59db16b70794ec11b74d6367c872d21f266a125ae09defe271fe156abc3e952b8bc2a6ff0fafaeca730b0c6349ad6b3b69a41bca5871fceca6d2b8d))
(pk 8 28 0x1d23653b4e838ed880ef1291fdbe3f834874f0f7c83b4f274d85f4dee4a414ff01053d71b19ab8fe5fd153e4307ad24dd3d86dc9154d5a8cc22d5c7a27f16db13b3d113c0b1a24bc36d4dbbbc3177850293ad41719816dd8f4483c7ac2d1f587f5f637153e437ad6ec390eef198c63a84044f5c45e4563034870f74bbc66f2d15a9490d6e29e096e573107b1e42c14db65c96fdfec2531a2bb99fe9b19bb4d31d943a04be5aed46e2874ffbdfe35d78b43cc799e92469b5790e849b618d2351e219078d890a70545c8d83a5c5e864b02b120f0e4b95cc99138293c1e4b5a5bdd624cdad27a431dbb)))))
(br 151
(br 146
(pk 9 24 0x3bdf429540afefb5d00ae94cdb19f6355e965d772938e6d9546daeccf4bfaef02812e8fb64e73db187fda6880a2815766cff8d43279de522f3cb3e156aba36d35b2325764a29331fd7cba866897e731ec05de6cfda58c34f451b617e97faacb30c89e1b21a0a527def115e409dcff06ddbf7767993c1602fb07ae9c711745b2cf97d173619aec86a6914b91fcd1e6eb3ed120355955de66ff809e6ec6de3df62186c4b77176b47ca508fb2d34f7467d68a4b9d3dde73cd5ed1b6716a4a7761be94b4c86c6cf14e910eeb654d199f6343f17d9cb39f61514b3949fc717734a297eb6ec5dc28b16fd83c02ee8d0cace520a6d6327908f69627bef3fdb0169ec6e2057e5a605c590c7e5bda214510e073ba1bcedea89f671081148293da6ec7745bc914db44b1b8aacb306c865529d12edb8c06164d13ebcf3b2ef35)
(br 144
(pk 6 21 0xaf7929798fedc1602ef3efe897eb0a5bbe8bf19c7446977725090bfe94a55e50dc0b4d1aad908f638e76f9cd9f7fc00e1e94a83c85eb3f89aef5dbedf6ce198f9f73c539f)
(br 152
(pk 8 28 0x6b30c0b19f205b9d3d8ce3e637c4635dbb4477337cf78d7567973e10e6d397f9d565c93cbf716892cfc35dd4102d7b0c5bbb448f5f46bf1459fcc97792cfb6e625bf91f8049e6d9fd7e57858fa81bbdac4f5f17efa0a821bf74ba164a815b8be5f8bdde5ab524c5a8a16afbfad977e8dcf782cdb6180b1d100adcb7c35cacfa471de416cfbcce6d3769a2f3ce2f88d566966a1b8f6ef67cbef339e102cc5b65d8bff3796892cfcd1fa4145cd98cee4520865e5766ccbf1f)
(br 162
(pk 9 30 0x2f63d12dc92ce3a2cdb0348184606e0db0c1e2d82c6a989a84a54050dc4d506d48d635c889befb83cb65bc4bfc6a99f74065256948aafb0d87bc26030b06b1726a8069b637f72e4b3e4511b35860d86aa1269598534dd9f65e08c5eab411040d135576c20d8be55fc07a2b492ca55e8b618bd578c2ad682c5eff672ddb959d860f229fc16bb1789aaf2694155b35c341bcf0b6ac0416354c4b8b37c6b9c770d42359760375da91fe92a8968406eb6678f9e8553dc8f45e8b1ad2d0389685c359e5d81ed8b7dcabc6cbee2556c2fe40c425682f0d763b6b65e09bbf6114963011fd277591603576b50984165be4bb30f7ea305beeb737cecc2b35a6c3ef2e25e206841e7a054df0d02da23f6fc1e2f035a767c66421f768849aa58a98b4162cedcdbcb661b85b24c969b1ed8e1263af2ebbb70d07c5c1ee94da2dc713372ed68d6c9951f65e178fdac6a71de43edc8337c69b1fda62d06e8fbaf7fedfa9a9b76892332fc0eadda705b6e1922af7feedbc866da5ed89f6454d3ee142fbf9a4336ebb843d3d9778683ae6c5f3ef87b5be5bec8bfa20201bb0febdb4c5a96df69d8cb6023d9b5e416434d1cd6be705ff67570fd)
(br 166
(pk 9 32 0x962d61bf96ce66d67de4e4a11feac797738e42c92e51a26a8f46d0a3447fc3d28d211ed7b5a6c3e61f69db84c3fa25897e589a7fc8e9dc99b9666219079c7716126f03cbd1aed06c5b42faab61a2f185ba6ce7d2da086ad976a556e6b1ede440ccd77059cd4fa546fb5a8d9f1256ebb035e46e63388183a5df5546249cd3370ee81d5ad23ae39e4d6d976b49a62ec9077e4ad67c3bffddb64d6c34dae4474b6b47b4592d8c49af14fa33856d120626ad71325df21bf9631ed86ab458b52d4d67c0bd976a6ed471d2f243777689ad2a5e16c5da475e88f62a60b558bd4d003499c71d856af22e3e2fdecd6d39cc59b7cd26befbca54f2c916cd9e78b3e7a1d55bff9092de536b45e206d6ed4ab19922330984bcfed3312126f103258bf0d5649b72c66e5dce385f162d9a85fdf0d7c8b9cf98f646b64a6d045dad69b3dd)
(pk 9 33 0x7a1790d0dea7c93474b962a25a22b63b4598884b142b19ad1a2335ac88f45ea6d786ced52cb52a6c62d499ffe52a3da2d3679ed6c8849491e8f8d15f41389f7435acb57319ae6ff5cdd2ed140f7fee915c36ce10d953fbeeb5309d9ff6ebd9158a695cb4e2fb12efcb191ada5bb44f65b97f642fffc59cd3639f68b7ef3bd6dacff5dd9f9c6fb45b62ceb72db7e8e9b56a8dbc3a3fe28bb3e3d1ef08d724cff86e434daa7de1bd9bc9630feed67318b842dbb8bc8a555a9725fa2f4bc9b55462dc492c777f6f967ed884832d6edc339892b537c2c0b358b3b38c3bfb739b3f9a5b95419c35a81d7ff545aaed2daed5e3d9dba40be9c917e725f57d8d17fe25f934ed7193da5db0d5efaea9237330f13b97ea33f3fcc3a624fbbf2ec0d21a5f846b53bbb5fcff61410460b6b30cd6eab3486df96bcb88134cd87c6e47eb4d6ed3ddd3356a1b36b19337fc6cc111fdb807cc0f56b4cc908864b55a4c6df75ed8ab5790dbc5e2ef39e12dce67f4507eb4b93d8f3523f2fb22ed9cddc95bf6829313f8c9cde42c7b03a79dcaddc57e349f90473f337ce145daeb7c3e5cbb63531b61b7ecf987ee412abaab3ad4bfab))))))
(br 163
(br 195
(pk 8 26 0x1a70fdd2fc0f6df2892195e1f4946b2463fe41e5f8f3236d5a127e41edfb097cda8bb0193744b24667687cfcf28a5d3d9072e8fc74f583e856fa27995e3dbec427a99b992b3e68095c531ddd6a67915976b91f80a86ef3138e3e035a0f1ae49c5c29e78b5146ac66d19ff92cd13cad786e8a5b7ec3a25dd87e7669d807649a232601e3a5f17c8f8a1db37998d1c0391f84ce41d49140177e01c6a6baf0c6f00e5a472297c83abaf1f1bcc950131b37d62697c02532467b4f819b9999eb5e65f2a95e7af2c7ace450cc3cbdf3a0ffe7782dfebaa7cfffb68809a2e3eb20f1d35c7fc1d27a4477fec86bf23d23948fc8ae741)
(br 215
(pk 7 23 0x4987cc7a767b4de63b1ad1c1fdf94bb68b893ed2289fb279298d4d9e455b070d6527d614c1f51a7807a7c2436ba0fa084f4757ec89f371d37ee4bb4823f1997c8ed141d17b50a683bd71a0175b747b36bb60da2e3f77bcc665f2293c82b3ff879bbba24d3ddf13dacbb3b0a684f3c42226d3cd1c8a14f3d9f778b60ef5a6cf45f89b2497d3c668de7)
(br 225
(br 65
(pk 9 31 0x38f3a0edc9047a4a93dff48278ca9f6fbe8b7572fc6af319bfee8867bce70a69bb525b8fb119a566cf4dbf8641717acec9c4a4a2d1fb3cf36b8d1a7cd1a7f2cc82f31b852b7ef2ccbf1a9d98c8b3fb76dbf20ad71e7993c06a0c745df79de0d626fd6ee25f8d423124320b8362f20ad4c3eb054313ca3d24e7994c327f6fac269b512d04f3e27666614d489e5fd930c744e79ddbc82b7c3d6b34d7dd3be0ad1117e4fe235754327d45226d4bbfb1cdca634fae0e3d0277ccd336ec1177dfd2686e6252cf16b8bcf466d90bfdfc06839922ff88d717fa669199f86999e9af0c6dc5682acf8a101803579ec5c3f8dcc519c696b250d5128a0d7148ae71142f93cb6ff9769526e2f2b9b536456a62767c6667fca9a8e8d48e4b3b14bca3a35be8d4febf93deb5ab5051f)
(br 55
(pk 8 24 0xd127ad77b4ee7f37665f3bcef00c1eed966413346e2d7ae3ba5748eae8f9d9f929c1ef7b493de4a72f87a19dacef69da6839148e9639d6a8923f796b69f5ced329deb59d1d6cb37c68d22f5d8068d4951759c966d2faecd89e766668a7cd3cda8d5db7dde83bcad7b48eb4b4d671357657dd5d60fa914d0703fb40fb516c483e7a7d4b4db640a7ad4a366d2bb7e0d89fb2522fb265729679b4c7e92c47f27d86e06de7ecc3a51b0ca096e520f25bc914dab4dfc6829a4a603ccd41fab393c7cd30703da75d635de606e8901ba915e351ded3b42f00eee32ec32a37d82a2e27279a5fc8acd1ae8391b8a92ae8bed2fab75d77d8ad367abcc9178d73d168f976d373f9315e62767aec6b9fd255d353c9dfe76dff)
(pk 8 25 0xf7d051e87bf69b4f34f791d5d811dbd2c65ea6989ce02c3e44f0f4fc7c5de9535e62d02153c78bd12d3199b4d3e4cd8e8b66cd3a98b71e88667dfd4134fb20d73ee28fc6a29ace4f3fe916ba35121f31ebf494daf3ff8ad3b9d9e3d5b98bfe2d73d6bf1ab3e53b018fcbe33148e75bff1a0035b121ae35b43345009145e7f77c74f23d475c51c6cd2ced94ec8967aeec5258c7eb50bdce6629866c06b468f3e28c56b5dc5cfe535918e975040229a37470a64f351ee9af)))
(br 235
(pk 9 29 0x33e3ac7ad5a992dce679cfde6fcbda206c824b7f1da6be4c2c7487e7b0af1d1f0bcf4564933cf79a3624f44fe437673b4cdb3e7d27ec9a4146b8ea2e52bb393ce6f8ecd380c82738d5b27adac5287221ec416bba644c8e9ff2e94c06e7ad4d6a1e8f6be172b73e692eda82b9c29834a47b67cd2b46a426b0f99d78499adbf5ab5739371687bb496d94dc69da7673633fb32fc537d93d1b9d9a6d7c4f35d2035de2760c7427bb42b3ec277e2e41368f7e60fde58f76f4c1d671e6af7daed365fa2ef3a788a4cf3501abadc3419d849bc28a6437959db95ab26c79eb2760b3eb4345ce406cf1ecbdbeed2796b04a464f4a09a6ec4f7477c96fee26d1ec7ff2fad637c6f97bc9b5252cc7b60bb67a76bb627712941d6ad93b66c7a845a29acef5bb49e6d796e56a455d8bc151b948f984e74df79ae34523559bb344ebe49828d746ed30038b9e67ee2cf33eec33c8833bbaf10d80c220f53ddb14d51169aed077157afcbae49fcd45ff9d21ea11ecd28a603b3a34dbfe7faea3a41169e87c962fea67723)
(pk 9 28 0x45c6a1eb1f774d1769ac93bc1a7f2a8fc2f053534e3ba448cf405ac1de2c959f29c3eee4fe55139ad6af88591450d7a74e691571e02599ce4328db5367ae9ac6a5e92b3e735d90999075abecd2146b8b9fc8a13a0909cc6a5f4b0bdc4c7dda93fc6645259267fa94745f1a3fa3ada20eb5023d2146a3a553fa9f15d4ee28e5d46b19ec0a63fe8a68916dd388a691ad7c8b967e696ba9bd63e16b46da263cf5fea6959055a817cb9ce7896a64125814567cc6a4769c45c0366f5f801f691dc61fff9a2417fe29a6d12099e9093475a992d9ea6e131eacc6814820f9175f30dd9cc6acfad368cc5d02ef6b05fff7967dde7ad387a3e6d19f24bb1d23aaa4751496156d576ef2cd1731eb45249e3d208aaff1d95d8a0d077764e7f13cd4c51fb5e923a46fa49e8e1ab22d39acd3de3b01349e9559f3697ca71ec3d1f18dff91e243fff954d62f53636be4444134f973ace03361f7f56a95212fdceb7af14caef59f5a5ce9e0f7134ea4ed86d368dd9)))))
(br 157
(pk 9 38 0x180dcfe635ce6d3bb366fef97e024f1f9dc4e49b4d4d45c967a3fd76c2fb91966e5ff9a9a73779e77b3cef1d9ebe271aec50293d2c05367a35c94bc74974c27ffaed0713b4cb921ce64b3f5a334228b3b4a8cc5f471a8fa5d98a5f836ea544e92b4d4d3d31239fc764f6790ed3bbe33e261cf83cdac645114ffda06569879d82df86a8d4eee26b1989c5a36ddfbf3b9662bf39cf867e31f585f52140a1d9fa0ef59e8a6fb00311c77cf5376fda68bbcdccd9b608d5fc07780e2e5652afe9645d9233054f0d5de499144f9b60becc44986cac8280452d4b148ad34ab35c56efb3d2cccf2a7d99f47a5da90217b52e38286ab0cee45a0689ba31189f9678c59949889d821385314d556bb319253258cee6316be31330b4f41e5f29ffe926c8b7392f34ee5723a547eef317ad0714c4eed21c6ac68413d2dfe02c6fb7119e93baeec85fc11760f1aec50ac29725714df6439b45ecf5bff9929b25926a6a55b26b8d03fa564629499dd1a4227055a45f3453a645f8a4aba71058b534f46662ed3690e60e31f)
(br 172
(pk 9 33 0x1e40774b5309cbe0a5cbbdb2115b9763a059b6fc33ff3c9a4c25ab52bcb507c3e291125e9a9a4546e498ff6e6a6db178935b879e5ccd28e364f3a772498f66c5a40d09db15f85b61fdbc748e886bc9323a114db493dd81b67ac4e62f3f9261edd2e8f66eecbb5e5dfac0fdf89caa8b25508c3bb8eab8ffcd7f9ff6aa69ccda3d9a7cb3dc58936fe2f24ccf03ffde568b47c4e16f9ba2ee9af09e3a20684e776daeed82c65545a27445a87db25c9b305ee95ce6822dfca90571f392869e9728ea248207e0b532917c1a712715d0e474d7a26890d2e40b19a995c4b3d4581a52274db1b9c87429e2136d16c794b7ec29b8d0977512ef3123ad415fe5d9c941c4eaf77903079146bad3369a47053fc769e620af8977a65d6b3b3731c6ea13d46b180a968718e255445934ab8742d8d795d912c753081934bbe484aa8b2389db2ed19b1a3446cc5a9ab88921c1ef2fe0759377b1b53212786c62d1208f51a8b9b2eb37bb32ecfeba55d25d9d817ef2ebc620b113c1bd4caf1dfb)
(pk 9 36 0x553531f2d7653646f68bd16469befe2dbb27f976d1216ed6bb5a7f3ba2c8763c975e8b8db310d544975f983c66ed5da371db1e84b089320b496cd69d3dfc91f916dda3709681aeb66b4e64f994933786cf9325e0276daa55db6a62763d20bd3c8e5a334ab194e771390a0896efb4eaf4de920a370acaac57f2fcda3fa3a9a4567c63e5162f5d836838f6336a6b54a89c3e43a26890338e0f1ec059305c841b1e6b7239922def7f7669521016b77c25a1d4cae2701b4f469087f895ed38cc31be0b014f630a3fa9cd19b31e42af003bbc4fb24376a649b1f684935b4e8b0121198a63b4da0986c63a1098f1278d42b66859e9217fff3ca2e35bf8f6d17f840c3c8419bbf8bd4d3253c4bb717dfe12cc9273fc64b7cdb1dbfa7b4cefa47fe91b7c62c7f9b10589e86bf217fe45f6b41612bc67c5128b1d8ee7f37cc96344b53494c5e51dd23d85ba66c45a1ed2d5169b69c6626a904eecf9889c851d01d13c9dd163e07cb315ff8498b313849c24aca9a275787f722cfbe429517f6eb4e6be0cdcbf765df116642159dd76e2af0faf1cbda616a06d634e6aec76b72cc852c6b648d61ff214d232fcae4b53516af1ae7b24736cf9edd)))))))
(br 175
(br 95
(br 106
(br 157
(pk 8 26 0x1ce1285d0641fd078fcca2f39e5c163415c944398748bd4ca2f41d2f9a41cf1c0a95f125f110c9a3cee4382c165683b0a5f0443b0568976504a149b8a6fa2fc617b6489451e23f2d199370f5fa6d45305fd2b17a3ca88e688b66e6122e31df852b8df48cf15bd45767addea8f15da51509078bd8e15c577706d6edc9cf2ee22f8d16bb112d4259a60c956661c8a488f1cfe43be8bcb52b38bd4ee8330e5e83b3cb34690e6515985f4bf1796a56cdd2c60de7167bccc70eb0acaeb77aa4a959166c618ad6e8923cbf63c04aed23b91f25ba02b4346611b1f2b4bb187eae8dd0731f85758284158ae7d7af3b3f0e3f3682b888b06336032569b193098d20eee38cdc6e32854e12b31938da588e741b102837a9)
(br 172
(pk 9 24 0x12b2ea24412e1eeb1e5d719494fea645316566473cc8aea5ddb62301c733f3532baeb018a6fb6783ccc929888beeb9f8a13d4ba0de870a7a4ca690a46e8e83ad1d1fa1264dd2b995822a969373274b1e4265634e45dee2cd1f9952bd4cc8b9d148dc2b31badcf34823460beecdbf87ec753e1f55cad9a2f164dac36361d33495e785736494671d256ba82b9d144183aa461e7c39c49bc68e8ff1138b3f9aa2161b72c9975450f1ce3395e0333d09294752ec2c6ae4948ac7a58814b4c95b9f64bea6a520b1e4783d8628aab0416e82f9294cbbea1b78ad4caec7155a994c246a7c523323ce6d3535fd23eeeb53056c7353e22b94c29c8cc3f522dd4d243aeaca38e6b1f22d4ca0f22a6f18a7d078cdf11b2282cc70a05839226232ebd7397273f902efc32f1299c6561971bed369714d2b5739d2bc39873f8d)
(br 199
(pk 5 15 0x6a2521d071a61855d60bbd51d691928a5a7f5d23d2b)
(pk 9 35 0x1fc31e4a42eec395fede404b1bd68bd6a125f560bbb3f35e647a6c6b9875beb25555d681c71f26327eac721d8c1e7aa16e5827aa08c1f53f9795c5990ec3ab5696317a379725d066ba6c970d6d789c697ec66f9dfdd1eacd2171ba8ebcdbf6941cfe0b77b1fa98cc4bf10f90f1a79bd2eb49f9f635d14237c855d5ab3c835d6a6a30f79981c956e46806c7a6f9cb5146c7f396a1586c77105c3e838e38d754dbc90361cae858823b09529056ff60ae29761b7374848f4db3ce31a455e8179c8698a0e531898eca14e5602d1bcb46682d5c6702de89bd2adc049d1b393e58e66adf2240fc58d3630ead0dd1e8db8f94be79b4e3a49707c2b0af41b4da1d0709bc684ed9eab449e1db908de66367a934daa3bdb99a84222dae668f8d73ccba07207e2467a520d0e21c77476d3f666998ab21ba77678a9a0e639f97b5bc69ea8a522df1a0e1f67af4c77ab14acdc9151ac3b3c71b28ee7c9b97f00646eb46f81df5237b098ed116416ab02668158edfa5d4a0b21a2298bc966488bcaa2c9ff0e1984ec0942f2b0175285016794b0bca1cf331d864d0092bf542529676e0a4fa8282d8882b413119b198eec71ddde737e976506f))))
(br 111
(pk 8 28 0xc5f54a2994904f3c4454cc928a46928ac85bcb9c1bcae514958f5aa94ee7f7a9541b4ada99937a1db47fb333537dad1da0de495dca2f24763982f2fa336a6a6dd189f97a63814073c8b7eaa926514d2b5d62b3ce0b0379f51e4dd1b8b5dc2dfa7703794a0ccbdab38c35b59e53588a4ccfab3a3809d815155e419e6b3a92a8a4aad1027db71b60394a3fc114866c93b194537998f9b8ff74f3f641cfeb4bba9e1c0acfd2b9882cc72968a3ace17a8ff56e4dc6a47c1822510828e367f5a251cd3ec29b1ddcb4c131e718b8e31f375f0a6fafb57905ce65419d88f9e023151c476d5d647808eceecf62280e35d7a4dcc92d28f68c74502517a5c16bf7718a4ca627f08f6e7f012098fd8873f9052b14ca2c3883f7f4bb5e668d714d1bf91ff1)
(br 96
(pk 6 17 0x38a33fd8a62682bd56738b530ac6bbb65cb4ff5de3f012b926cf31d7a18fcee24991c76fb5d9b)
(pk 9 31 0x3ef9fb66a469d075815f95ed829dcd4da03c9492f98cc8e3cfd94d843bc945344b3415cedf91e0b7dc60ad894862ee47d4ccbc55e4514b19d8c166ff22021198ed5360bc44d44dd31b12299bce0a5cef65f41917cc7f352eafcae4991fb4d123b3f7a3d576ea7759ca2298d5db47473f32f96a0f3cd148d4d4ea4a129448ecd36904ec7696e95a50110e846b9da5377fd981b0ad5dedf81bd4d2e48a29fd2fc93679c79de428f6b3c870114d48ed7af559caeaf8d14be80def32d77bee9476af958ed06f4accaf567c04ede759ca25c97e4afbcfb8cb465f2575e90ecf1d8d4fc63318c71d928a3e506839fc8731fbe203785b3cae5d753144ec311badfb3c17c48e29f68fbc4cdfb0a1dfa8b48e7f22ad4aeca3fbb417bc297d145f7ede507c461b2aef2bd08ee537a8ed7b1a7d9597a7e0378145265fb9aa57a92a652fcecd13283d6a975290e772291cbf7a925a99c6fbcae712980df2b448cb8de7ce21c05cd208b2452fcb946724d7a9583795deacf026092bfa438c48ea45346767ae8fece3e73af6cf39e6d2aba9756d9591997ab48e4ed9d6e5f147cda9b1a0c6ac7))))
(br 151
(br 131
(pk 6 17 0x7f09866dfe638a42c536e6e6564d8ad94eeab4a808a50d1fe42ef4da929c05cf7630b984a3f4a9ac16020b90d559de5d07)
(br 99
(pk 8 37 0xdc9752f0a7fa5dc3ce6d8932c0c525bf164b66c3e6d69535de5d6b4bfa84d8bfe87dfe6b7782c1e97489858edaf3acdcc888085f9b18f750ad886ac3f245de480bf82b830bac39b358b2ef01f536accc9f120d757d438c735a0d8c5e5121552906c1536457aef63d78ec6cd0796f1b2fc7e53b4a0c538c8b24a72fd8c8a7f1ae5d9af5e72d0ad4d511819fd6a5db40ff3af47e5658da4c77fefcc60d959ba99b87186ed529b1f81bba83f2e0f4e96863f68a9b1ebabfd442b1d65d580d88d594639ce7f2d633111457ea6d0783652ee29e0e19bcea480d5e037c3a53b890aea9a15aeac0ceed26d4da0e0d4dbfe6b18fdab587bb3d4d65d9b2cceeff06caa3501317141)
(pk 8 26 0x3e9cd06660b0120a0e8e9cec42dfafe2dc88d48fff1154e14e5b367329419b407b4be3ff12f6d67a9fe4bdda290e5f7135ce8d9047fec4b4be47aad766b638763228a33fabb05a5c04d66381b94bb629cc96241d231c63bd74b355e512d0ac63dae77121ddc717a836fe25c7e15bd59a0265ff30f6b3e5f0eb10fa3361f419ac0de92923cef6719ae2fbaaffc164340fcfeb7fc55d9cb4da0b8fe6cbea694fd26c0817697714a8a872371f1f4aaa68cd5e9d8ddae561148dd6ff97c63b2ed25c3f9b7ab194ee25f76fd358b6bd4d424d98661ec8cdfe29f49a6eb452f8c7019a5dc97bb0ab45fa02439cc61d147fce564665f00684d9316387c9be26b1df1dd4f57661587dda4995581808b5cee43a469517b655e64dd)))
(br 154
(pk 8 30 0xc55d79d7af523beb0ecd1f44a2e8339b4e952f817d195ce7bb46f36cba07c94a1f5b0ae3ffe2dc5dac47ed9751df1b13688efa5b8e83e36fdd915cbaf3b1a0d145155a24665f22b64da8edbace03f77cbe83e83c2236b3a2e456cbb60fb123f6857f38fae801f696f98ba97562d39b7ebb65a473b56e6c7969febb6625b6c9dc0798a6cbf688fd8f22e35d2cd85672d80bcd9b87d21992fc5305d9dce7af931b0d16751ed2cfe6790b8f83f874a9cd36835bc69e4b63f5d4baf3a35a20f9af08b7fe61c3236dcb705cfaed9d36c3fc3235a77e91161a50d9e9451b4c7a503b44fa7e7fc5cb308c3e61f09ced2533ed2b12ea69fa8b87dcfa98d69b2d5d42353e71c3eed0cb0d1a5b05cfb675765)
(br 157
(pk 9 28 0x5a8b9ccdaf31f90e4890c43becac84c58398763fea6bd5a72fb3e01115870512539262766867b2c06e25f30718c99b312cd4d145f451bb3296914cc0dc6d8dc6a629d85b91bdff80bb884ac3fe7fe1d69fccbe1b7fd6e49937324aca56837f1691734ff3ea29f86dff027dbab7a410f141ffedf97d43a5648f3bb1803212d19945767441a9a7f6fc84eec6159ffce734546e5b863e9ff684ae4cefab745df713ad9fe5ae28dc8dcec39c71c75a51bb8b67e83198e7da9d2190a9348a32b48cfe6ce1a38c48e76c716d3ffd73b3e31fdd9798a2a7399857c6d3f5b01216b04890e03c40db22830ff0e00cc8cdb285ef34ba2ffb3ea697da71b4ae419fb58ecc3da470d787d634ff4acca28859923b386e10fd88a2b63d634033d70cbe49a9a2ba97d4196aeb0e3e09d2b5b31256ae424767c6ac390ef569d8cbf1997cffba1fd1)
(br 178
(pk 4 11 0xef2e52bb69c1e5715ee89253a0e7f)
(br 172
(br 99
(pk 9 33 0x18da9d6a46ed68b0d8adfa955647975ff76277a97d073664391cc5a45132b0e35aec362b28e6cc3f8385643dd4c6c91235a517ab44ca2d5b1533fd8db4c47cc88fb14935adae6cda7368d730d1687ef45e4ecaaf647094ecdc6cbaa18bc0f950cdd3a19aaab6a7de2da90374a5d7d5acba8d7a99946b62ad9f974eccd63e4391c337366bd836be32bd586ab3faec9c28b5bd5cc64bb32d4e8eda7538762d8faf6ef289cca48fda5d000ea23fbae6b0e324ed636290d7fae8a4af408fa8ffbf6b61cbed38ec8fa400781b4b18305bfeedc8a9a5f16dd43bd253177b5759b0b600e767760267ba29b034d8fcdbc446fde425e992bec616deb84cad13b01676abcc84935d8729dc41fd38d77b106d6e63294eab07bbc8e7f2766a74022bf7532b34c68a24a9a15aad3b362dbbd7b5594e9b322ab41dd452537a906e6bb16deabb77b5a75445bffe71b4327bc5bff631770e9c8415dd5acba87ef44882e4395c5ea88baa66cc6bb9859aab6c653a0cecff9b274b48aaf6321c8eab36a6da575cd07ca729881f109c29e6b141)
(br 91
(pk 7 23 0x5525445f5f5b95c822195867c6ea2fc5c95cea4669cb65f499d5498e833d395cb7760fb2b591735c530d6779a106eae64561ca5257de425d5cc29c759a61f193a82634ad6f642f57f05c4ae656191556bb15991a56d1579ff48b7b429c01857756c876a2ed9b)
(pk 9 31 0x2ea768a83b34535d95976cd9ffb6445e74323c64d78ef4553bb301fff6ca191e3357ce975c66d768ff1171b12d69c5abb3b114451f90ccd1ec8bb42ed0d86ab14d2b2091ebda2a9cf54388a53a573662ece92eac63369e2694ac6295a9e9a45cd3ad76d8190445c3b18b4a62d1f23d4d16dd5c63a1fbb4c7a57cd26948d687cbe8ebf88ec6e603ba9455e5ad65d9adc6e8ffc55d4a94a5600705cc5a76373b0eef528fc9b94e5f30e33711b71a0d7b688edae998a2603330957b199ede2ad2f514ccdf1a0ffce34d0b5c4759f9915db45371443ac1d78d7cbd9157ad95357436afe357a471b80f2096b53528a9263fe41f7a56d91dbff5dbbd2a36b252b3b77b57ab9debed3b88da958bda9a0cacbf98a13283633b6bd2183df4fb359939bfdb2e2166ed36958aaa58703f14c45295995ff4a3bc5b8a47d3eaf33ba8b4a54545c2b199b5066b46fda418b6463e301cd987456898abc3ea54190593296ea9a30a8d6e0b29c86d387d2a735776bee413fb1b04492f9adc52ea55b1d5b08ad914e6c3f62bee489fd565dea69595c8714c6bff8fea75d39fb47f5f18e353483245a9aacaec39fc535d2fa563e31e22378eb5a1)))
(pk 8 25 0x4929b53311fb3ee763d465aa7fb7769a4a0721a3592fc58752af708ca1f6894b7e81d8f3b70a8cfea50b106a5e77369cc263c2ce6dca0c7e417dd4e05cab746fb92b7953647ebd14cc52b16e1194d6761f02e6c6b05f9cbe5d5cced73d28c65aec3988d72fc16bb14d2319592d4c5e2488d9dd07fe4be9d2bde0ede6ca3582cfffe830faf4869beedb4e73614aaeab8bd61f49a42d0707)))))))
(br 151
(br 106
(pk 8 33 0x7d8e75d5a10f74e70df95a9ceee111622499cf1a2db38b2be77c7257f9d6746954bda6451f8c9c663332dd36495a62b73bcf138c1c41792df50fe5f17b1bb63355d259c09f705c1ec3bac26d5a922befb24cfb0dbd519c7ee2d22cb1169ace8d634d917e87fe705b4de4665fb1967faab52a0edf904eea4849cf6ec4efb48ff6eb579316502cfb0b8085adf1ed1ba6ca4dcb0f8f3b08fc6e5477bb734c0e10ff74da8c65c370dfa6e5124540e5f011a4f3b08791a61f3979ce81d86ac17c6b337c67146e6622d9c7184bbed2c42fd7b1582d6ac3056e6b7799b54c5a53774284f1790b4dc54afe7718dd41cedb2811020b7dcf0877d05e2cf31793c98b25ea653ca7975263322b191a592ccaad20ddd4c64238e34f1ae0bd038aee89e76cf35)
(pk 9 33 0xe72942b7eb52080945a229b6711a872155a93b96ad5ce2c989363bdd51dba55d2f13b46bdb873b9f6f7835cbe16a55bb3eef5f98a7376cca159a8c536790d88752bb96907ec5ef893d75e701c5d5cce7e39e67977b4ec933359f4b0c37bed38dabd66559ddec65af2512e4bf7a986b3ecd27b3c96b71a8ecfc2971f2450ec0ce6a79c44757c979bf6792e5eb22b0b4d46ef20b147616fec61dd29c5f6c45976df4872e48adfa9ae719e69dcc5eb29778d752b4d8f44cd3354b29e6fb1d93d7e3ecc7347677b38245f476964f055f05882fb5b9723b3263af27dd36359ee99a20f6f3c66afbb6f3279a8edfdbed78aa5262043b7a96b9a4b7acbf32adc80752aceef055ecfc62cd7d792097ec56791496ef1dc07d25d39926fa247c73501ddeaf335c4fcb92297e71cf4d8ecb4967b043750565e4f53e249670db147680ed138afdde59d27f61de7876f3cedf90414e204738ac7f55474a5a6bab459e3d989a7de45cd1f))
(br 166
(pk 9 30 0x2e96ebbe6feb39c6fcdfd746ba78d4c2ee1aebaf51496f89ebba2032be9e593cd7ea55a8ef8c7ff23ff780e96a60efa3a476c48e9ec71bb9f2e989541ed4c5959c5e472f96bd5ccb53cf1423f8fe9efa952898ece4995c96625ab51dbcc6884e3e4c6ea1e8bce2875a83655079262c87b7f1d82a343bad5a2ba84b7532bbbd75086f695407353e3e4c47c4b056359ca25721c7b363243dbac8bbc154d2e5df1ab3e456991c667779633141018da7e6843acfc6d7cae7341cf4096ce55648b3ef1698ddb8bfe5a62fa17f2dd8b19db219b1dd671d946c560bd8ece21d6bbc4d5b95c5931798d05f3d7f46b26624269c7f4711ec6998c4b75ad32e40ba4d2aaf28d6447f5726c3cd25e7719a4c2f2dd4ce2d4eea279a8b4b395ebd84a6f856735a24c2887f7224856b5f54633cd0bcd717cec2f33466735ba1c6b812dbc67ef9e68cfc4215be404f4159a99ae24675b7504a2fbb6fa7f645462360229aeb9a9d628ecb969cd830d0a256e4168e1d159c66cb93fb089af2332fda975c6334dff3a9816f98946b9e826e6aceab2b97a4a7f7969aeaa301198d74ddff)
(br 126
(pk 0 0 0x0)
(br 172
(pk 8 30 0xdc989dace5a989f00a1c87899ab3db8f211f52e4cdef1ecb3977d6e6087d26fb19090d7789fdabe3dab99ba221d19d9ad35b92d9ef2d27e76b287a42ba415ab533f9c63af559c1405de4533588cba25ca34ae67f91f2f65af127b7e711f76c82cf2d1ebc95d6e63d301c739750d249cec56e2a67a2d92a33b1d9d75b4d1ab5228db0f02c1ccf6d26f16704abe7a59f1e59c1b9b5a2dc8364569aebd264d55e4c78d21e7a9e30b89eb18b2bad131519959f125d6efd4c2fd9cc7d46475346a8c1e2c98adc3df54269bd4ca294f2131ba9675ba6c9137c9e0bb532bbbd747ed321469eab3b7e41245de8d1783d364f698fdc41aaca86a8c5762cf7fff)
(pk 8 26 0xba5777836c12d229a5827a77699945103f487a76248461977a6c2c3d9d34c6ec61ea117d884fe2047e8d166efe8977c0b366921d0deeab9c6ba038fcca3b07cd9a0e2fdec5fe64490dbb2202c8deaef79c8c5ec50151aad9143994bac96937f6e3fab29d2ea1cd174b428a7c4efcf2e9fd6e298acf47fd305fe68a30dd32861a49438860ed2f56307998bda0e0f85bee144902e367849f50083a48986dc0aca5762309c6247a14913297bef02f6e425bbf8085e53304050e2799f6e2b07a9e0f55adcb9633160af85eaf1bfe07a8767b898b182974ae453f9bec307af6526243ce3128cdff89a49a559a4773))))))))))
(br 151
(br 100
(br 155
(br 162
(br 154
(pk 9 26 0x2478c8bf81c1901df948b20cd192cedd979883abd2d64df19a04df75df70eba255ca8067d2557258695519b68907949087579ab350123db5449fcb8ce1491d486a070e27d6a98bf9d6d64df05241757848cfa419013496b26fb0efc67d5d1948f884162332c95d2151ea8cdb6b26fb1b59a2b610c2ccfc0dacb4d8843c2a36b2555ebcda20cb5b64b66ff39db7b99602010dbee013e35dfa0cebb15ee68eb207deec57dc0b83ea854356b39a68b4f38041d03481df721b0c0d07d5616f3c26f8163d6155ca86b4662b9dd71ab7263f2c863f0343ec351b100b0a1ba17cc4aa1e9784606a54950f0b03aab0c8a48366b259fb28cc904586c67b9038583c19c2fba54725ef3acd2197241e957dd3acd5060640efc5d1fea823610c9c7e718433ceda1a68e0773bee455d6fdd5c519320ce896175db970d23caabb561847c04f3d2ed06d14d26a1530e889acea8581781b939655fd85)
(br 126
(pk 9 26 0x1b44b80ad101d6d5f6917203bb4edbd09818b76cb84c3a90b2683164fe52cb6fbee7692a479141d2aace1964f08135efb52ac2024a80dd0cbee14111af25c0b75ee00bee2e7b9b789e517669b4b674fb3447d1cd34b1491c26e4827f62d5b005039a3f7563fa038997a26b497dc976f8c407261bf9a144b9d12d77225ea3f912ebc0aba197dc8f40e627902891352565956b55e9d10a5acfd73926f84d06af5192cf70cbeeedb2e33b58d7b23f9e6554e207292871d513ff1545955a444d63c76b2e4914db6069517581a02955a21f2dfc974325cbc02035fd9317ad92aa4033a18526fe9d8332ee996c44b9771ee1a599c723d9336d4662ab488949607f62bc05679709a0de6cd25d9693ff28c9751fd96c86b3865852acb37e452fd7b0217ce80597745ec0b0a91036251ff8db55fdc2e9)
(br 168
(pk 9 29 0x5e84c8f5d659e4bd0c90dee3dd88bca71160c027de4ca8c455aa04c22d23c72594f8c09bdc089e94e154130dcfe62aa94ae104dfc97724877faacffc419c2ae15b115463672eab712e5c94a90f038aa29c2db2fc2fd039b4eabfa54111e87cd62fe5d06df0788d80f2fc7cd3863fa5906d65d1508f92538dfd6443a9aadfbaa6d0fbbe11de8bf0eb1ea9aa9d65aa413e9731b2584dd70f83cd653a54235f3b4bded9a4954cc52e5cfd73923ed2137b8f266acc312eac86e10b1074506788369725966c20f359ba0b67c112eb1b08c1f7b99148c66ff1fb3496bd67c114af546fbf987e63f899fecd69de6e2193fb68125ce391b6b69efa5c33c269faa929b657d183c47eb9a57217aa8d78a17c0e7686eac44d5ca9a42604d2b612f8c8d8c8c45e4b811f0bc19c9b7c0ce92fff826c32d7136c3543284bb4df2a96a8082c4675cc5a767c1e1184dd530e8dfe5a873b54e03404540b0c9637566f84cdc4d269d6eabfc088f91d090bfae21cb30acda1aa848362f07b4dd71aeadfe8967d3ad7276f6c48eac54d204a77ffb)
(br 189
(pk 9 36 0x1f6d2074a47ecb76c19161b542e33e69a23acd251bc86927e1233f97d7754cbc281c76e7c0bee4eb6f8d2bf68b3ee24775c84d72e17cbf7101cb238f80b09b2f9665f6a748e2c87de4fe1d4c9812defc66b2f4ff90df640fdd4bbdc20db2ff0cc583d9efb92f2e0e31431898185ca8edfb5d22f2c3645ace4784b3136ce3955fe164ba918c07658174d23cc3b3985fd7ba4334bf91eff767b3e219be6d67d9eed4e84d06f35e82c86b58d6d64335666ec9e574874ea2d7aff61ebf383e4afd92cf76583f846b9d013cecbfc8be6e12ff62c8098baa7f739ce3219ecb3dc4bf239efe585fe4525a2cf301135e5cc6c991bf96c30f8fcbe478b24b82c08027f567fd282644ab23de60069b17932d9ffb4d645fd9f69610fda1b208c6d7ce73becc6fb43e13b4bf0f90ed1612aa9a47abcdb9e1db03a54978db2dcbb319abcd6d12add3b44c41b5ce8043e974e9adee5dffed8d2be6fc26fb94b2c166fb2680ed6693b2fc3b1f14d7b3c6b756e8bf68af432c22ffff38d6f71acfc7bf90975e478fcf72fdfe69ecdd7e22adadb42b3d04dda09ca9fddb7390ea7)
(pk 9 31 0x2677ead46d26d81a26b4e261f4eb6d76cbb7f666f104dee68b48c82adfd03cd0981d3df7e2ef25a309344edf67e65d49f6f8ededa38043ebd04dbe2ad8fdb3d74e4859b72a2066296af5bf01792396ca4426719ef88e82d21f003b2f1816314379c4ae89f9c4f7210cfdcc27f11b37d741be590ebf67f5d0781ae744836ed9716a104f2c5d971f1bed1bd7dca73dc41689b4ede369259a497cd4abb6ed5ad64fb34fc4f4fb64d7af24b632c8d2ba0f61836ab97bd84108b4ecf23a93226036077e6895626e1af30a9be4b2cdfc559372c5eb4bfc1819d5b1801c4dfb0165b11b5f457a1190d40ef3e70b96fb7e8dea340ff73ddacd21e8987ffd07dc855f6fd915df7923baadf8ab3f92d8a47f3a2e77dc16e2d92fcf729d0745b0e7dd7174c32e4c0f26236a36b36bb4db0342dfe5dc24be7cc28e7fd5b590cace5205b92836181d51b590c9ac876a70a0e95620592ec0eea107ec5562a6898f08ea348f42a1f1ae6b976066d94b7c615f2c8d297e2d9369b3044d3e644f801d1722bae137f97e1967cc0c5452df29dda5586cd13b389e8bfd6447c27b8143)))))
(br 154
(br 132
(pk 9 35 0x2d43ff085af527c236219ba03abf4a1bdd551b644ae91a42ed40d08649f6d96953b347790ada6c41e05964d2c4f9a78d9a735d74490b1e8b0cda730ea2d411f9e106fb4620e8236b1124302e545ec253fc9213398f40c59d1b14eb0783655190bf5a8f584da89699cc0bed620ce316b61abcaa42cb523474a9f03afbbb4da2c948677e72b7c692f6592cb446cdaeb86585df239b6892921630581b65f68b35603a5ae88f41efbb8dbcd06599963231c26f836ab57955d7ef06cbd251f801c0d83a636bac230371bf754d17796d4e5c2ef3b6240d3b5dcaaea87529b960f77ce5f32eeb223b125b14ed836ed17e8637fc9cb2aa68ab479fa9f77c61ba95f302faa41eb217dae93b45ed658a5c97e4af98f4237fa918e2cb5ac8aca398dc9c276d1abde4edab06d8a4bc31865e80e075f76b23129730673b51e768ea9d51aada639f541edc9db96af2ab69ca956b20b17d12c307bbec6bd817c936d5663608811c51936b58501ea574ed7302d3e058ea71c0e8f4bf37d8ad9211642fd15b)
(br 167
(pk 8 38 0xd5553ac6ed67bbed975c1e77317c86a05fe4b255932181a0f75455866b008ea6924aad495e535b341e1d5d7d132cf4023ef30041d3b4d5ccd26b0a9beef9034ef24e5156d5da437240d7dcbc3d892d8c78eefbbffaa2f6ff2f09842a3d034eedf9ca6a1d4465583a810fd18d6c2c4f723380eb22acaa3d2d9667703512eab26d64df95fb0bdd54277da44587fb6ebf549675cf469cde665596a1986af3471ca8df8f8783fa6151bf7bb22727edac696b23d618ef45da611f7f8556a437e2b3ed92faaf342ccb46f28dad0de4341e35f2453fcbf73b7590d7aa5b4486aeab033bbee61dfbbe81d5e08a54d60476e1b989602c47a755876a2fdd5ff20c54d2ed61c0d95443b51981a0f357f8548f258f43e11bbe23f0a26ac1537facbaa160d5ac05ac9d51f7b85)
(pk 9 33 0x1af0c29acb443276d3ec3a8c2cc3fb2060d8d69502e9e50bd77bfc2e19f8e5fbc78632ac9b1f6a1bf2a6686c235d615fed92f69f5a85f9fe9e544a4aefb0e3d035d53b80d581586b4e50298a2e5463a42b17109178555028952fc6d90ab1e1e5e9ee351dc06552c2597bda1f1e852abfc2a35e979817bc950b2ac1d1a7c6d324c1b51969ad877fc6f2540b6422655de8de0206e55518464b3b87dfe14d45e8577deed129fc22542b09ce2e2ae54bf6a6105d6495c7a90eff6591ad8c96fb778d701cfbc531e6f459da7bf55851bcc7acb65877f9e66b1f3b4d4ed3f2acb2b51e98a2e3a83585b1cf1dc197dce63b7181613b6ac2abc66a571833561602c1566ab79ba372d02d4b445eaf06f4956963442dda731ab58a7fc258d57bd516b5bdc4bc78d7b2768a56914edc7a2ed91d4ed151accd624bcf31b64d6c78ed2acf550353f39850105b3e5a0c91c0eb226d67da2d6eb9ee15348a726dfa8746b8bdd706fb5b2c7b3f947b9e8c6d72c6b14901f6bcad42a11bec154375c0eb269572a1148ed021d42d8f5b)))
(br 166
(br 122
(pk 7 19 0xbd6a4bc393eed1a80b1dd09baa068755562986c957a75baab3a7517258536476850b5f1da1416326335964ef0bc2b09555e9d258b2e5438c60b53ee2134b05623b57c3202f28e6c9ddfce52586454ba133d)
(br 157
(pk 9 27 0x5503d70ad3a4b1e8ff16c6c9ae80546d9359e486446c2c0b34c1998ecf381c1fc24ebef3ae3d119dbe6e10e05846669f4ae8ba2f9eeb2170dc1fc380d8161ccdba7742476011186587883e843d4187cd6c3b1ca8d63377c859f579b43eeb9138ced30ef60b3342263a69cc73cf8cd6bfc2360bd912a1f771d972336e4e6ff21c1b66c3716a54772f67c96477fb662c69a7faa17c96cf8468cf0de132b2d3755fe81cf46b16bb4efdb2073de21eaec5e5c16b5bf8c9ba2f36baec9a1bb036b242d941b0e6a1787c2d0b4583e0b49b4c8fdac13e0bd1c23754b3e6a88be6e76c5c5f3d0bd2cab76836c7a41ddac3e0b0c93afaa5fc3784606b8cb86b3d5c9a4cc0f693507ffc28cbc116b4a8d43e0b550a1e8ee1454d2e220cbf1b3e0afb426ff3b7aed93b3238a95681c05867f324eeef8558767cdaeb92647634b3aaed970edd72b20a1540eab3af819e8766b3dba624c01a9acfad530162956d1b34a582a8eed30302a58654fe334bf88f2e6d6b33426e36c376c9312f1b0e6d0adfe8b33349fd870acdaeb9ab1)
(br 123
(pk 7 23 0xf319f72d6c56a9a1bd0387545eada4aa7706c1e27577c8bda25f0f915a5172fd038ee5c5f2eb5f9b08ba196b348ef2eba951641e15e197e150b1757a2cb59b5dec21945da25f97f3e001e1baaba1f692e4622ad65ec65a25f815a84b5d6361f0ea3b67dd7368569d2fd17e2ff)
(br 167
(pk 8 28 0x2ae558661aaf2bfc3e8bb09cb872164d121a734b364caa6d5e5a36982fabc651b595642e2c2825aeb27687faa61d44b1258b30692aee2569f1ac6bc5691c7c279ffb645f1f2aa254661e54872f0b14fa25df0782d939579b3e62068a98629f8cec7721a6d7949bd86dc82c3e42069dd684ae9766d30acd45bcaef89aa75517da22e6bd7579b9c6009fed8163e5e179a20d97f4b96d455da96f90d462c3d22f1319ac971cf84956f912cb74abcb375c4bc6d62f8d41fe5ff34abd175a92bdbb234b5b18d6c55b46e5985662f5cbf2f99a26450d72a59b0f285e9657c599bfe89411460f4486dda771597)
(br 117
(pk 8 30 0x2f3945f9a0f44a070cb595a853b9b611b09af0c2364d08f3ba8dc92f078581a166b5c3134b419c0d06dd99c45615970bc14ee5991dfc1325cfe859306e1fdc5a3617d9ba37699265981a1320cec625ddd087fc383036421e870932f0372e477146e21a69078c5f5981be529a2f06dac80c2bb928d6c42ab2cd9321faa7130c089759ad4b42a0c2a61bb8ea61d3fe93aa66a1cc3132378966e541b59695ee3c8b3c8ad881b7556ad31703609b1bbc298d1de6c272a9ba4ef1182b8b81b0f1cb56c323da80f0a0dacc46a2f95ccc780ad03c2cb661836ee55a100917d39cc162f9795)
(pk 9 33 0x178772097c5e890ccb96c974b606d641b64d7aef4371a2d3baaa33984ddf368e5d2736c9b512efaccc979a096c96771cdc8fe7956bbe47d2e213449668dd4d17d6c5a962774f6c237de4e8c9ce5c41c98412c85ca98c5ebd3190657ae792e4f2960d389dc963a9ca2a2f8bc47d3066b213208efc1e33bb104dde4b79b2677632d9882cabd110a62864be0db452e2c90aadca4bf5c2a1d43c4bf905a0dfc63970970186f0ca54be0755429fc0d17989ac82a5855c182a5e0663259fce65c9081a8dcc7068e794118f5d691bcda770d1265e65d81b59034c45e832095ec74dd27291a634b1051d5f2ebadac83d0672aa88259172fe8dc0d598551312f486cc641f7cc7464ba1798365bd70972e352cd064130d6060a4686c2ff336c0d8ea953177c36b02d56356c92e2c97ff))))))
(br 168
(br 178
(pk 8 32 0x344409e34a97f933be1baea337ce6e381a7423239b4c33521d1679254f295efc345c1fcac59935a77ece458c81937cf71ab445a63dc4f0d67767fb549547ed25435f7e1864f4956fc322a3b5928b3dee92a0db0e9c73dc6d3dd8d8f713711e8554fad57f87790edac6412ded74a8d775c7aa619ad84f70cae9932e10e46b2426c786ff3dcf1c3697a43f945de636ad458cdd991d8c235d16bdfb4963d7fa286f9fbaaf361358d66ba4d2ed3b9ccf77f855c43276a1c237f06079bbf2d55197eaf3516af110fde7697fb5da719b46ef71074dfa8ece7f326a7cbf77a8e5443b4ecb59faa2f41dc225f8baa1637c0eb58bf32d67351ddfdfe976d76119017d503ad3b4454d4b83d4f9fcbbb5c8af71f)
(br 190
(br 132
(pk 8 21 0x835e8df6cdc6d2a5a471f84d267644b375e97b910cdc7ee36b3a5426be7909e6ad4637c48337d674a9b78ba4daeba8d1cbd6d1999f6daeb0c4991f2275cdb62f7c6d648937dd468d1be8eb55d61c584706f2d2fb90be8fd988eb646a0c1139baf1d80c8d6497ada61dae302d757ae54b98b46b4c8bae19729df47aeb36acecce664b2247f277d060b51ad5756766a545f13d3da3bf4b8ad42611b3e6d51aade4a73d0264ef9af55e63a59a471efd7791fb88226dff)
(pk 8 31 0x3bf272a9d6eb8bf0387507fc99695350d43f7a418cb14da8b16b9377844cde5a9620736ca898b3dd732e8ab7e06bcd55ac0e52190fb7eef06ddc451ad598c06c27a54fca88ab50720fb435ab04436fb5ccedd30ea5df30dc35ff0d4f2e6154592dfed31bc1d49555f69cde607eeeb27666676c5c264b35945abc547687f276707ffc76b4e3e838646a5b0a6cfde55daa68def2c5d39a59d967a7b881d564131ff9e39b43264c7cf70a4b6c1f166e3f9af27bb1af64cdd3acd24bc336b0ef3009f81ced7320795e498c7795df8db5be230f18461a9ef74ba2a135392a3507fbc1fa33b6d489f7dd564aed725548a5b621bf29cfc8f5c4a71cc4cba2aff32d16f2155a8ea5b3f0abe49b58aff2df13dcbe69c7db5c264597))
(br 184
(pk 9 30 0x34bdceaf68e7c3e4a0c12f9c86b0e83755c792d66e889fc51ef0de2ef25a49dae4ca9e4c7da75c4b6fb597e71d64849be11a5f9c3ded8ede77f3b676dff498a6fa19dac3951ee3d106f7ed2390d66f2fd2ad2bff70435fd2eb9a4b35c4e4b9cdb6f8bba70cfffe08ce3759ae4aced6454c317e135e9aceec3bdd8de673f13ef2a21d9c2aff65b68c406a075604d962fee80cfcee4809f637936baffb473cd2b22afb50d0ab7d12871a49dae374fbcc8702b6bc921a9ce48f8c6cd26976f3c1b14da5f1ebfc3e1506db5b22c0d9f4370df6df1b717250300d40ccd512fae31b68d986236b2f71cedaa2b3a57e76d59a5ca06e4370d46f6b211949eeebf24aa3c73354e483d54c40e0382ad21f769eedb2257b2a9b1b6a8aa7b5dfe39d8db46c5f8f5128b670e740f0d0e3f92ec6d07966321de54e237f39c6124781b833937b26488834b3eb21d4aaa7c1e4394e7f22a1a1b550319b17671ef125587800e2940fbc3d81cc39705fceb53dfaa76a1a73f129d1730d0e53f96358ab994fca9a4c6c0dcacb197e1f25b266b2069729dc4235b19)
(pk 9 38 0x82e48fe410ff97eebd9cb8cee3cf3bbf56132598712630ccb9c906aa5cacb55957997a5f148a475f68b62e4b14c58d67a639703dc6c236d1cf096276b8dbf8866fe4ce7cb0f739f68f4230447e6255e31ae3dfcd17eb845b7dd535f1b7686ff38eb17f5623662b3e93b4cbd2b39a98d4e4eb17f39c70674b8d5be37ddda62078cd30dd672198e1235c6f39d96dfeb269f359f75c1116765f5c86c9b18d73b8df73afd2e8de66efc83d65a4cd35ed0933c1b5bb7aa1aa9ccd3d3ae11b1be8f3caa999fed1b3ef92e87ce86ed646b80e356fca77b956368dfcd2d3b32e53ad679ebf392c529739dad9345cf4ed3503d4ee6838c8534a79dbe06734969497d9f22a0cfbdee58a467b5df0643c074332e17edf0cbb5fc3553a1c192af2cedd2439f73f29c542f693b4e6fe2636c8755846096d37b570d89dc3a8e68629d48ff19d2506c37f9cf5072a9db2e435ca15b51c9527f11b64cc46a3fded56fd125aaf3951bf29394df352a9989872e5f63659e5eeeaaac95d39a75f886c1c647e3fde0f9e795a52ecb1af10fe5980eda9c7207970f96a8464364df7ef5b04679e5baff))))
(pk 9 36 0x17bda2fc00f4457c5e19c76e523325a719beed64e663434edd2583b35d207fb56c8bcf8f2ed77c8f44a8c232a9deeb4972236b3b0ed656ac2733683a2df78851ced31b131b764cb193b5fc8b535a6efb959f3691ce61965baee2136cad5e5885bd2473cb1ff06b675d0d50bfcd111beec2730cb2c2f65f175414b926ac6ffc2634309a5ee20ce18b2fb476c6ff69178110d2f790bf349bd961375cbfba0f3981a2cbee1959c8e166934e1af17dfcaa5a85f84e6eb808d4b459e5954841be50bc6a32fb40b884c960dbfcaa3acb9076f80fb4816b2074df5ab144d0992f86eb9dc936cfe47df8ba1d466dd1f238167cdf6b22f3442e8c4eb731179b961337f6aaf4e92de5066ff78c52e71e537c6f8ebb28708acb23d5eb3916af0ce59f4954c0f9478e7f210223b950cbe69ff3b7bcdf30f382eac2fead2eef3c8ea2a7b85e3f3d2eb18554e6b)))))
(br 165
(br 117
(br 99
(pk 9 22 0x192db74d855878996fdbe9f4a32db7310faec84dab226f8d50e16ae46a41a1cd7745a96dd63974fb6b7a20ca239e6790e5b9718e0cc2870c8db6b4687d91778b96399bc463afc3ad2fbf14ff294fdb96e1e07c1c8730d894bb80919d06bd0988a43f1b2fc135b8642cd6ef0100737ec3250e6d10f7b8c5fb1c3e2d7e98e5aae2972d36df67da1c63b8edaf5619b3ee367dde87d9131d76ee117194b59015ea33817070990e5d834b93cd61b831bbb06cf4d98a5dc91da1bfad858dc5ac80a8c3253adc8fcd1488f5ae69cd360cde9c7438bf21c1b8877710e3e1197beb3eb34c7558087c5ec317eef74467c62fdf6fa467ecd0e536f4c6335a5d3dd8e5df594d830fdd99cdc56e9b6b6f86377c317ad4c7569292623cee22aa8041787747761525d9720661a1cd4355ead97a498d5165e9fae986b4d2e5d5f96f362a9b3ecc0f5d474973ddde40d7ad397ebb29c7e0f8d2f2d8985)
(br 131
(pk 8 25 0xa6863b5f39979ea5f6b56a5376b8b7556d20d1e79ee417a4ea223157a6b7d9b56b0d1df21d38dc4195792fbadc04d3dae3c736ce6efb309ed0e66bb80a8336d48a4f62669b8b3dce49b650638a9fa20d4b9b9d99ef7e2a849a0d548626ab00ebc75a2a636a0fbedce183e2fe18ac21fcc1ebb3b9469361856e5451ce74e7766c3564088b5ccbf41a03b7e5e8671cfd9a8cc755a375514dbb0c43a74051e772ec4cecd84bfdf116a22766c34fada21f3c37f0c262b2df949d6b7124a0a6a7e2f79c77e9a524eb97ce0ca6ee4292ac1bb91d3f10e6a7d8994fb0c235eaad3ade6e71ce7f3d38b)
(br 143
(pk 8 24 0xbb9ccfc166b3d61f9cc05eb4577f087ee6e9703702a0e975b07f25478b586efe981fe4c660b5d644b3c26d39ba2c8f30e9fd39c2355b9477929547e02fa9709a916ea44d2dd0dca5b8131c1c1ebaf320653e0dc47dd6459f8065c73014bb4c168a1156ee723d0ca7e804fb6eb624da7877b064c3ceb7013bb102a4a1a2b7e2fd6e6d6c868907984f79717bcc3ebd5597ee22daccc3065ecbdcb85807263eef764fe8b54986e9ceb77ac5fd598c2d883161bceab09b3376369a24aadf96c59166acb4f04c45c37d27a5cd602a1d394469b4ea121d65db0d663bd59ca8f1de37fb)
(pk 9 30 0x21da636cd3437551bbecf74f10e0c91d0e83c018559717d6eef31d4bee8307c5966c9ae97a1560d17a61ed665659307aee10cda355a9f4b90eb75ed4b1000ee72de9f6582bd6a54d07a3cc68b31c3086ac6fdb82ae8a9a6ed92543206f30fbf35db3cbf1ecdb2f90c6725632060f830df928eb0b4875284f3c324a422a62ee30e75c244bc58985617b164f619068554263dbbe6d631e38c369a6243452ad253bea471bd339c2a7390f7b203056371d655f6c8bcb4203dc35c586d3a4685979e76799bb2630add9a43e7717d9e65f43b11927dde8bed3ded9e5fa282a5ed8acc8b2183c4f1e3addf60fbb2f8982f10f39552e02134f7121dcac305796fab50539dd9b166b561b2cee838082a9a43a5c2621c9fa66a218560f62fe3390c270dd8f08c5ffc996fddb1922b28fcdce2f125cb179ec43c5a3c4072317cc7628a2d1cf9cc437f9c22cb76c73132ed7e84f317d15979f3621857064df118e31a9dc452d4375348608fbb4546e2f719b10eac6a5a86aa56ee57767b1ce9acfc5acf2fbe832fac2a7d6aef17d8e020bce4dde83f5ae1b3a5eacce383f6282bbc8f61e75efac3e27b342615b4c86da099edf71493c86e77d20c2cd6e1ad36e719595b))))
(br 113
(br 123
(pk 8 20 0x19e3d93c2346e61a5524acfd78cf5eb8b3e73abc8829dc15249336696cf4259f488f910c2a0c3ebda69a6c707e9856433badd8581dd816af3c710c0cf4d61a5509619ddb5b90cab0dccd617af3e1f9eee89636777cc38f5e67af45695a373b99e938b87e5da7899e5754d67c835c803078e26e2f34b90c9691e99a71b8c362e69a0955ac976792d7ac3bca56136d34c5e84cb5bd68414bb3f2aedd939d)
(br 99
(pk 7 21 0x2bd63f5aab5e3774e368710edb1b54e36eac15e78b559e4f7d3bb3ea68df6da0974ab0dc53f245eb7fec86f877338e5f856d17129cbbeb02bb87e78e6d93c39f25a24f7ac166b67c1ff26f60c97437778093d0e725caaa5bb0f25678db2eda8093cee82559c50e5354ff79a0fee97e1d64167d4d24d069d666e960502b0d61033db9b5deccdcdb085acef765533e2b3926be513)
(pk 9 30 0x72c5977c5df13d75eb07a7a1e2f5bbc15db8b2cc235e3b2672c9f3691317159266992515ce8c351619c2192e780a2b7734cc8f14db37d78e58b26e4a8b82aec639e773f42443cac6221f4c1e69dd45c154e77d5e438fdc59ec9b0c7b36a2e1d68667c144c84bd6187d649788ad070993ca6eca705614e4a188fa69a64b8f74d61d1ba46835e94e0b5e05683a5fd6cd3d79e4384fbcd32f76587057df67d8e5e97e159f981b12f5e6e434947b4afcd2c09a123cc3556d115d66133b3370f9b5176063db3ceeaf316b0f60a931684266b48891ec0d9ecb0375d64ceeaa5eb08c7ec43f5a2c52ee3bc94c0fcc775d689bb72a0e25f0c0dc298efa0555bbecf535f6744e904ee5ba945af5f40da1d5ad5ca6284625592cc779aec7ecfe195972b65254e8c74da161c53e7b8886ee1aa0ebc7a2dc6c4610d590d509a9b93084e376d1fa21fb2ef0b0310fbcee6245f29f5167e29f3e12eed3d0edb)))
(br 116
(pk 9 30 0x2fa1cee838d49e0aee8cd427b1df3d1d45c423523df59a833f10a1977b3033766a0c59407059a815dd3f357d8b2cb79deb0e31d6957f4fb279ec5d778eb3787f5e4973c550553416fb23d5fd988526157b3495160a7724d4d23d3a80eaca28eeda22d3cc7214bbe9c70e6d21b3d88bea6a75746167b1d74bdbb2f925af03713c46775a958fc0bc4f402ef59f84d25aca5cc55e5f9ee45f88469590fd62579ec3aea2cd9bd6f37d97e7670667a77342b1ab89b4cc30fd27a5d3a42e39e0ab633cf4234b90b0e33419ee357db8c68da2acf568cc843ad75ac0a86e029f8565ea78ecbdaf2b2e26afa1aa4c35cf7ac7ac396f93c8e361fa4a6a159e269c6fe88b9a8b988bee8156c3ac84321aa1cfbf621b80948b247abcc97da4ad663a9e27a4bdb11417cc1f85f5b2c497ccb6b405394d7c90ca6f989eb63331638b42d4577213ed0e4788ac4fa4f5b5f23a20829abcde6eed90c7b1dd6b2d17216b1892e425793e4a77351dc28c6f0cb492af9c7e8ab0902fac5bde1dcd4bc1aaab1ca699c5e3)
(br 112
(br 101
(pk 8 20 0x2479f79b44665f398ede37d4ead959578fc145ae09aad75cfdf23b062bda25b02205e66cd3a734323ce3988435b1dd32d0b7d51957f64db14ba2e41bed7c3cf45078ce68bf7c4f0c956cfe8facf368e44bd0c847bf779f6d1d91cdd075e366977daf42a5851fda596b7e4e85770c7a241bdef56e91822bac07e8ad2e4b67720d89a3f668ecabc7e7363897e739f7e17bb84db2fb8d)
(br 123
(pk 8 26 0x134da093db4be797bb153ac9926e73bae94b3c77f333edc77564f2967df13ee345f79b4e7b84d9e733ef89b5d0d2bbd96e7e6784e0c316d5b9c7c98696e7172c73bcf7bd3cdd1b49f9620b6bcb96e795c92e82156a99e4b1f95517008c5d72c9ae90cd8dbd99e385e79172ba5e7ae5cc75aa4adcdf64db3cda43bd186e068331568febc9b1b46d4146aef4c7e69a47e4933733a710069636a5c1b86ff94248e0cf2ac97a4078d20b88da018018525a5d68267de755a5c156e21f5f66db)
(br 103
(pk 8 25 0xda91f90a70d425b3165b7efbadcdaf74f29661add49a76592df6cd5d36a03b157bcf9f6c73cec96f17156cb4ad1729c32091edf91a424341b17892fbb6fe8cfbdddf2d98b4d172f905b263f38faa73cab3ddf7795efac2df9d4f98e74347b8c8c4f88c6d92dbeab1739a336f7ec022fb192fa46b66d25a03af55626f29e779f88271bbd9cdd3ac990aeb4efb579cefbc52dbc89e8ba5f1)
(pk 9 26 0x21214ab0b31dc5f7c3258ee8413288826590665c0a42a40a040b3131c07aa0572827a69d010d8963ec4e0da76e05a5c27bf02b59fa689dee9c6fd609a79742485014d4932d9be1b1f89af59eb522c98b5977816dcab19099765c8312c2adc84abd153e97fb27ad52373c135e8ba176b826db2bddf5ea4c80f9e6d70f04db4fb77014112c27ceb69e2672e4b69d7ed502d7aeb15685e817bfb5c9e0200f4440c9efb5c520ab755bbfbe3f02b0331cd476f031faada70237edaf07d53031ae8981d79b5f644f9706b81a5dd53e2537c9dbf5a59a226d41029ca79b94293c4d352186bfb54c4b65f0d70316ec74b84d968b90486320c8290d567b9bf7a5efac73fdd6e8bb94fdab7bdeb54025ebb61320c14d5c5e52c1125eeb72f6676d689d327e7445acaddc4b5dbfa559a2b4eaf92dc29e5dd5e3cf668271bf312dc6e74eff1315c4b783798152c85966a77cb5c483db35965954770a326eb3be33738df7bea5c3bec8373b6354276c4bb24d5df27c35849a702bab06972fa2e2647504564979320d8e1fde3))))
(br 92
(pk 2 1 0x1765f)
(br 152
(pk 6 23 0x9b2910c2c5fdb0549f39e5cba2338df79e87aee3325d6e5be88cd96830f6eb7cbac70f7e80a3acb51dc667fc9f656f7559268bb3d16cd)
(br 154
(pk 6 27 0x1d510ded5e70d3d2372a358754f9aaf5ee192f85b7e4377a2eb77d55b9c3d6fb34738db92a796dde7761d9f7660f534962f3d9b59e9b)
(br 144
(pk 3 4 0x30b95deff71)
(br 166
(pk 6 22 0x3938c96778d50487366bd968368b0816ab41a5c2366a780337cb5416edb2c46c47a7ec8034bb082b8c74c71713e6c4b3da353ad30982b5a8b)
(br 122
(pk 8 38 0xc61476df8bd6ecb6452b67dd997e6d5ab9432165c9e5dc3be04b711140769fca37899ccc7870230a37e144ceeeaa4fe10c2140476c397ec519bcd252290a4f92d2b0b39ad2468685fc74a5c34b330db4ee5a9296c86afef3b38d0084f9c078092d8769cbf21a736e45eaf62a4f90b0bbfcae9e8ba16ec35bd02d7bb22e852d5725f9cd6ec392c53e68baf59e3dde5de4b475ca8baf59ec566808597e6c0a6d7f2b5468f5b2e739e6ceeeda56bb45d9fc4630b2fc0e3dc7ba0b3dde59b26ba05bb3b9ec02f3562ddb32fd2b71b1aa1c3521adcb67772a35f75abbd56d37920968f58426df36472a187590ed3b3d564b3b3c66d19bb75e536ec7bc372b261fc8f4893dbcc21bdcb5e5569ecd4acbe7320fd)
(pk 8 27 0xf35e82caa2f9683c2621f34f31791798cbb0dd87198fbe08f2608ea224ee292ebecf8bc2c86df8b547917857a02142fa79ec0b052df4c2fafe716a0c0074ffa16857313c317aa171b8d9cd7a62a137df7c8c6b70b67c7b016fcb5ddcaf709ebde75ec231042aede426622f9b1f57a8baecf61308a8b9ec2a34c904c569dcd014bba605935934070cdcc75ef739b951a81dbf2d1dc7acd1efc96d71df94db9c9bfa8baad9fc417fd4b8461365adc67de05976f76487)))))))))))
(br 175
(br 154
(br 168
(pk 9 27 0xc70622f0623f2f49157b0443efb0356b7d96bce3459170de60d74914c57ec2730bd0d97f068b79a9f1151a5f349227c8d23e1b09576a4311f2cc2734eb13f18cfd166361a36c99d80c3e73f24a95716a3d3da17e7e6b619b3ed362318d1708ce6d63f4ab4d787e35ff15664989b43fda2a359c35966a4312432f31ae9b2fc2a735ab0bfc9c52671bdc06fecc3e4cdb6fd759364eff0a9e7484e0dc6fb483c46d092f5ad1e6976f98f7433cb9a2e768fcd6fb63f423f4954d7e5dce3b2c4ec983cd286f33cbb7087ec58491d9b3cb987ebe114aa55bb89cfc49218f816f7156bc950568f38ec39ee5aaf4244e43c33032188c2a9fff85ff93ca3de67babc547247e1ff69e5addcbcb50789ce62ffb7479d2291e586c9ed5f987093b440e0ce69b8b39b8769aa756ba360b2eb2406f641b1b07804fcd3848334a4c1107bea9f03a734daf852bfaf17ffe254ffcc5ecbe734ded76be7)
(br 161
(pk 7 27 0x872b2a4313aadd74dbfdb28b846733dc43ed1ada9ced676e1901b08a5845907b26c302fb0e7f22706f6e79478abed07b86b0ea8d85867b854596e4db0add77d4261bb41b21bfcb3613dc3e6d856ebbeddcd2d92ac8fda64ddc23f6f39a4d58f23f2c153b81b07f931f6efb610172586425991f74e71d9a9ed8d)
(pk 9 33 0x2c9f68c68886b1b0fdc074bb5461494fdb9de546476f3ec859f3fd2dd84fc518cae40b41a8cd443325a77d63c3bed89ce7dcaabc4661df5ee9553f73bbc84629a334772c3a64c2d85da2f65e9010add72a9da1b079a5f6799539b34236cbae159555f367def4a365adc9cda4a9a98def6a24692946a4ee2f65992af06caba7fcd1618465ecab0e8bb0bfc856f561ad2ac59ec38a8cb955a197f70c90c7ec361d46c47dbf11d34b242b75c458b6cbba374d984c377ed233bdcd66931a6dfed93479ce635488e2b0ddac26b2d3dfc81f455abb40332676bbb0d8dd7579ac3f1726ceeaf06dd776a18c3a58d6e953ccd8033362e0b08c86a6b3cf735e985a9f923f2c615abf15b5dfe9d6eba2c0187d17012aa3ac335bb4c5777268c2ab1e478ab07e59e8b9add74587d86af058a847b4df76aed45854fbbb7c83d46e4b0cd61ffa34f15080df959dd)))
(br 166
(br 122
(pk 8 31 0x4f18b27f53e82fa79564c77b2e55ee2ed914b59361c2f43b2c5b364d887c38a905867f64cee4790d67cdaa02552df2b71357b7248183d2500391536af65dd34ecfa8d5606f6481956261549536645df8757adc461c7c3958823b90b26a317954fe3567d5e5f22dd5e382b360ade84ddf6a08d84cb4bfde792d7d63ab40eaf0a40eab4e829dc8247c20157f8c263579b972c798556bb6a62cb5ebb65fed)
(br 112
(pk 8 27 0x3cc1ca846c9a8da4ab7f2397bc90bd0a5c15bab72d76c83078bdd706c4c290b1e5eb12f69aed9b3574da54fbccd2f270d288bcddf54f9cd8f216ca1bcb826d2b403fc8576d8f64c8556af550c9710c88e2615e65f9b0338bc1bbb86213ba4a0551ebf2caf04c565669312d18ae52519a762e19f8484cda3260fca9f79908cc0f51b2fb2c0b2545f186322fa507debd5d551e5dd9a4be9193061b76d4d34cd8eed39665b10d497d2a6a6d7a836073a4d9932b2ea56cbc9813f28b8ae88d39d9b9f967cb4840a19e2e331f5cf2da00c8eaecd9a62e312c80b869b5d45d9600c844cd2af1550919febf97ceba74e66d45c548304cc3cfe9db2eb98d7d9668e91a9a789cd1d0430c4fc82706c797ab902fd79bbb642e2d95ba56cb08ebb8cfce38d)
(br 117
(pk 8 25 0xfa8330f34dafbe718081b85efe55dd67d248ff740da12d18a5187bae933f93697d376a55bcb131becba2e05187061b3cdc16d4b4abed86517425865447aee5895616189b0b0723aed8f5d233c1f9d220dc49555daf905725d531198c67f1986e3748f0de5f6581b23d072ad2698b9c55415a06f32ea55df85dc61a53633b2211f56ef699502cd9ccbec281c0b2e2603662bd83227da5842f5d732f69f3aed2eda0e97e275ddc6a8b84ef641d967716cb88fb5b713adfc0e966c9b2c7f6cc45e9bb94d9d22cffa445e9f3109fa8e12f3afcdd15)
(pk 9 32 0x55c390414818b3624bbb98a1b192b4e3367d7f0758a9c7d263bd107047ea0cb5469e2c8bccbedf228df772d30fa2735ea359fcd36656eb8aa6a579169776662da8ee2b2ab3ec9e6f9578aa4a66c197c97c6793329b0717903256eb30c157717bf92fd7389abb66348c668a1dd5568aa6915ffba2aa6c2a11a0c82453482afe837fabd9167c66c77483850569a1d69586362ac5d729a6b1712eaaa6854c68e838bd2b0578974d4daeba3a9b0558a372c2d78986a397bacb315ea5684ba6184561c6eec9aacc3c8898b4d52cc5a871151e80e6d1574975fc8e9598e892fd720e6d4251723d1a9d76db5cfe194ac15845e62ab37c2dc61123ff8d38c8eebe9c6895f19d56288ad31bd8e36152eba6235f2116d157b0e6dd831566fb35930cd3ec38a22832d5314ac9783a541169c5553749fe14ab4afde22179315e91c547cd2c897c8aff41c6681c9b5a8d31238d415de0f13))))
(br 168
(br 190
(br 75
(pk 8 17 0x3eaebc9ee352ecaa1bacee737de79c49959c6a536ea544bf3a19074b8bc80d16a6aefd0d637d20679c4c62e309a9c0fb8efa7707feef359dce13eb8119b399dc231ab869f9f726475cc8f2b2694980ebdc5f366c8ad59f0cc65467bb482f9c3f799b32b219645a53673de8d7ee1c7ab1f87f1dbd86aa78e90185ff4e79575d01cc88ff35a729d367308fc335695d0bceeabe4d25df2e797ed)
(pk 9 26 0x53ea37d28cf3a7e545ff13e77b9a5dc479d3e43113e3e8de43587266e7377ad52547ee3a728cd41f4687f18469d6df9c6fbc86eb89c6bb5c51b4e32f809f3b81bc338e1ff790654e63b4832a19e236be1cb83a0f107b5c6a97790cd59a43e7387c8673213de3575f6bfdc794af78f1dc57441d33653447ca9dfa55ebd8f1c8e64ca9f399044cc7fe209e45abda46d9d9641311be3e4307a6d776bbdc3ce1af6c3a1183c86c9aadc52efb864a49c50454e731ed736bdd0a96a6cf2ed5597cd9b355e9b2389a9c0af5d8cc387fc82a865a0fa3903b0c772f13b2611a0e61f90ce91dec654475dde48e6a50e9e6558c4c2f45b4c80df70373cad511ec466a92a86a87447a185e260f1cd574664e74ab64ece037bbda534ee50ef951abc269513aceff61dc5371a38e31a90388d9c72f8674af426f71cdc4f7098554fc9))
(br 178
(pk 8 25 0x5d47447d190ebf4d84c1e6d3fb0d0dc1104c1f6fca596c3045be1ce9a2a3fdec8df0dfb4ed1925722cf88eecca79c0fe067321ac3bbc1e7f2f79c23003abf3f6f854fe11b9ee90fe669ff10de33673b432a702a32d625486191f3ee5fbf8fb8fefc53a1cc0d76073ee4ae1846415ecc37f40edfad54b9672d56de273833093b546c232d559d91458edb5a56cb09deb0eb523b74dcb7c95e93031f1e3986dcbf97a2a04fcb493f6a9fd75cee1ac3ad4da95f11fffdee0fc7dc5de2297e9dd28de5dcd3cdac9d52b3917af3b6f60d76b1904dbfbd1dfe5ee11c4c16af7dd4e5194703846133ce93cbdc1953bbd2e5aab3b2c5aaa4e37b255e5278c7f0fc7d0e69ff0d9dd4135)
(br 172
(pk 8 25 0x790bc2f6ff6bfd0941ca74ad2e4add3dc86bfcbb2ad3e546c9bb6959862079336d6a79d21565b7c46cbb2e35855ccc983e5e6b23a56ffab01d61a56cbd318d95929d464346f8fb8b485596d328d901f6974e3a7cc0af6a19a5ff07fb98192ab51251ea37252e3f7fb7e53bcca63430c5e5387da7eee73eedb79a076683adcb26c417a3d6765b9223d09c36fc972483623f266d66a56d24ba4e10cc0c7c6f90db6abe203aa76d7469150e303518a4a2e249868f001f9c2fef3bd0c1e2cdb643fddc34fbd59c436277f)
(pk 9 31 0x146e3766a2e618a4a75aeb2aaac5e564a364e848466db9dcc73150fb48688e1a0692c19dabf3b4d4d2fb813e81c65758920db444ee11b260dde61af8c849f8467c3d1179aeb2183677606973f8fdbe1cf445f7539f77994e8490c26cd067478cb29c6a8187ce6873b4d6e38c6974db9c65e42ac0c491f9c73fa37a0e5393a5637f86f78d37394a3404f91464a71f87d076fc193579d9c150fa0de63f1a77e6a86987c4c99fc8f61956ebfc003b8b9c8f213866db0e77a5fcce2d27ee0d94ecd1093354f86ab3279630e3549868f212867783714b6c61b46c36425fcc30f190e63259ccd53496067f61de6ba4e724770fe59e7b4f2d67f53e6db7e9705f86fbaac65be7dc8edd40e59eadc340dcfe24a1a1637c317b9a7bcee29ddee677b49023ed35f39c637986c0dde973bf2d876f85e5536ca5bf29cd249bef437ee81d9ab54412371ff90641bc330e34494db7ee1a95ee47901605a1be43df71ac548652c31e4ee8f68daad4695b7232af1a49b569f3c9f817e681e5453e7f138bcdb778d482e485bee5f293681d0c83d46abb5))))
(br 146
(br 171
(pk 6 16 0xa408fbae130fe6c872536c8e5fb92c22a7d9722d9c01b3ec8b38aa5d8ca5b24541a10554eb502df5a28361e7107673579)
(pk 9 34 0x11fc8a836332f90db3f4fa099c5fc61351aaed415b38465d2f2d3eaec7cee06f489a0f179570879d38516e3a2153b8eff7177a36a0ececd15160f51dd0f81036d14268bee58003e1d2cb66846eb9a7fedcd27389a0f1391f45a736a2dd76cccbc634e106d36af3ef1134b7e36e713913ecdb38611354615d20ddd65ad53ee02b72361d82a4d5f80d90d85672ae965a6cda8b13baec65f9962afbf78b9cf86581125856e47d2424340e986cea1d637244c17fce8b23855e74887deeb89d9ae4b1acecfec996e623adcee7f67cda42f2eb9cd8536332e0565c249e74805dc2ac0d87ba6f8a3977db52ec1986e623f2c32b70b07c2ae95da359f75de43610f489bd21189c1e5575d8d46f37569be5ddb823c3b0317746d497715f92e264ba16c9f4bd967341c1c39db32e5a84d9cda9b7dd5627669be02a1d5a91e432ec5424859cf1b9a5dc1ff28b46a902bf5097dc46de6a32959c2373823ef366dcf387058bd8ddb3b9684d4e558fc7fd908db95ab9d4d0554e1f959a2b70231f14f14baf6c309b08134f9419b4f3765deb80764a735))
(br 206
(pk 0 0 0x0)
(br 171
(pk 7 24 0x65987196c3e91521b923bd1256d6c0c8b41fb843fbf39871fd6c94e38cdb0b9987b4bf02aeba6ca7e9ac46c233b84ca77b9a6d41f353484922b1ed99590b033dd96777399ea76375c6a6b09bb6dc73fd971651d79)
(br 196
(pk 7 24 0x17ceb6d761cdaae77dd092cfbf290a4a1904dfb1e249cdd70f948541b459eee79592b358559a53bb51ac6c3ec8a60e3fb9c85d7219065cdf8bd8f4ba349ce1b2a4bf96164eedce733ddb22c9b556c3a5ea9c85da8b4691e2f7dd8ed7e84cee0b)
(br 112
(pk 6 24 0x5e8be3a3e00721add2ff72ec942a9b34f491dc94687f2fb383621cb10d5c8155ca56e62099f2b06d2ecb399242d0fb9fee95bdd9a52bb)
(br 110
(pk 7 22 0xe710d2eb7618d531dbb547a5660da5cc297badc5a43e31d7bb50ce706f45fe76abc56e8edb52d78dbb6432cd1e8d37e9706dfc5a2d7cf68bdc60e7dd2e435bb442b6734577962d527de57f4ee13)
(pk 9 37 0x3888ee8892f34b815f964c768bbcd877278b185e848f61d75c8774411510f9c2f9b5bfdd762bde4b56fa4c3836c3a2adf7c7cdb261de8baec65a8b2121e330cd0ee9b4babeff05ca19b7a6c6eba2cda5f10d768a0f9710d1c851a2fb53487d36bd45cb95da548e2db3836e761d079e67e5949f59361adcaa0f518462f75d16420b3bb1bee10fee23a6ac3a465a6933348cd8703a6fb247f8dcd35e168fb0e64f9257ae6fe9ab54db3e045fb717dd24a45cb41c1cba415382e5778f51bcd5ec321dd45ca593730bb8fbbb523c84fec307b0ecf01d61d7a8e91e429d60fdf9769795164c7a08ff9759823e9971f30feeb3a8c4787cbc97c65de5967e72ea9ce753f463f2eacc3db846273b8d7097617e4cb5ab2fcb35b8462d615b8547dcbe0c23de5f717909e7088fabfa6d7151ce5d8dc4bf2adadd2dd842a1617ad79cbd5d87d8d2e5fb0c16d2b75dcb187ea92ce7f3533eefda6937da2b7130541563d179b5aa3516e7958711575d3653adcb961de6437e97e017f76a348e21854e2a755822ebb2d36f3769dca4bfbb38b9ca79582ae635d9))))))))))
(br 180
(br 166
(br 111
(br 126
(pk 8 26 0x266f8bd7411229962cd969ebaab76dfdfe37ddc4f636578962f5d536cf073129f07d3c268ea0e7fddad9ffc6de45caed964b178cc4d3d6753eed630fb89478af366986b3c1cb7c241cb389bbd8d84713ab0a2dd6c96cbb50b7fe1359dda6b0d98cba7f054f61618b9a7d0759d2abe30d9a2c80baa6ed4af5489f519b54737e2725acba9e166580ebcd68b58f342616e599997e6e2392d01d5f7b19b1d2d988b75e4709b585f65e3b51ad6ecb0fad49309a2c8eff35c79b2d569d66ad4f79d1)
(br 104
(pk 7 15 0x16cee24c08a78cf34b932fb42a2ffc9960a7f99da866ba821d9763a7aed97eeb01a6cfeef186ddace8b3bb4ddaaf5a1fc7af202bb1ae8ea7b451c5a4b2d3da9a3320c752312d7cc976caf2398a464b69bbe33d3897b5c4f2fae424f37c89f676b)
(br 60
(pk 7 33 0xd6579cdda7af77cbe57a4dac1d4674953a20a3a2c6bd30ce039164bf32bd592558d8eebbc222c97e6773f91c14aca74e6eaf5a4671be248663a6b82cfd0557c0e66ae4d11dccd3a81c472f6105ab17cb95f8668717c1aa696d77b1dcc48f8cf3636697235c328b2fffc2fad2b29d632e4872fc3dffb72073fcceceed18db4e61bd8227f066f1de217e0e85e82ed3b)
(pk 9 34 0xb744bf69d67769f56f1d0b7551656d1d779a75ef2c86fe366b3fa24aaef17a9a0d9df6b313f19d8da723b67450391d4b16bb86b79a7915a7689e87a5cbcdceeff4e8465b5e477883adc940f6adf3b45468bcd6bff0c5b84d1f2358b7742d5b4778d9c734e4ff217e313d6a91caa1911c3d6bcb2338b78dbf80ebb9465d6b1ae71dc90cbaaa7dde2f11891adc34121bd0e6331f1bab1da2e358beb60b16a08cca7eeb65836279051d07174f4aa2c8bd4d358cc8fa2358115ac2af1176503ace3b76b8bb989c4546bf32a2cd6eef71b03a03ba77556a8382c2abb724eeab0a57854965793cb6ede8d95e5e5aac24112c825aa7dac41f2558502ad4cdfe23adf02291a0bfd7c5aec97cb95b82b1b014775dc336a9fcb4d719c8cebe167f93de4150e19bfc1b1e9697279bf9424bf0729a77d1734ee8d75e6d9558cbb778e849c671addd68b7d1b18f9abb931978ee5f330ceac870cfce89e645af93c660b3bcd))))
(br 117
(pk 8 22 0x3ae471ed3a22c581e81a7b1e5504ece48d1a4722c2576770cc9f746de1a2d6989e4f2725fd0e774697d125503ceeb6b38516c2dad23ace422da2da74ebcb9bb0d3cc718c35dcd398bbc9369a8bf4f76c0596a79cceee37b19be4eee36ed9cc6a5b59c2c371fc84b41e3d81446ab313aaee3bddc223862870a2a2785988e935d33633937230aa79882b7749f43976f1c15136346e599a2ed0e4371739a6b77f24f2f9be354abb6ac8cd2e4e69d7df202a9369c665f84fcdd2ee1712fda8b4b62d59aed2afab380dba9d04e2d8647036872ee59595a916c4ef17)
(br 116
(pk 7 25 0x2f1c4bf18b514b5db1de31264da5f59d7b71346acd4cb24947defabb275ac63ab471d7baab359ecab0a2137d7b2cda7058296c8e9e127fec2a69ac16bc746768af6f33af5e3b1ae5fa748e6d3d1dcaf5a3b69dd724ce26a24bbcef6b057df2239c4eeb4beef0cc2907c231c369c0afa5be50e21c26dd15)
(br 113
(pk 8 28 0x259cc35f935f921ef977d74db8e8bbaaf2bedc6bcfbbc6b0a5dcb19aaf077e8774bbc71d73d2ed7a6d17670fef29d4daf1d9fbb0563612369fbe1597ecf9ea6c155ecb75dfeb725899670f6d7e6e0f50a12636cb2ccee71dfeebf133e15e7a9d6d775164b5abfc46790f6ee1326226a1c24c0a265d7771d1bad596b3bcdd5e8b5c84374b49a339c72e51c714391d6b250936b71318b88737e07)
(pk 9 31 0x2098cc52d4b16db9030565a12af239ed1a219b2e47ad611b67c8a9b4a975eca7beb08b55ed30ad5e41619dd68f5a2d67340e2f9d87b8e9d7126b7145a6b919c849ec76ab0aef1cc5cfb4e4dec8af6b4b1aece25998775b8c213da297f7464a46359e856732fd1a4b5d31b4745b5e23b364769abd1a5a4bcf9b4af7740e3b107ae1ad5f9a4b5348ec6732fcf62d330b4f666cdb1e889e8ac226275dd86b3aeb3127bbe8d35096cd27b45de472e58dad09091a5b587b86c65c91dddb2c215e66c6eb86bca98b9f6c8d79a5a4cdeebbc59411ad8db44b9b2fc278d42908c32c980d089235051796cfe4b41173a6335afcdcef9513edc1ab24664b22abeea346b5a05c680e5f898276be44b0d58fcbbe8bbfc4b9b136d77584bfe20be627f6181a2f09dd4d87ba71987b32719dc5f470f5cc23898f58a6d2df21ec685b86b96b18dade6136cdb98cd48de20557f4f6e5c97782d9f799cc8077545ed6c30beed8503b8988505f4145d1d75c66c6e2731edac3dcf9e5721ad929b4ea9f37c28b9351ae36ac6b3be77f23dbcc3ddd3be6a2bfc9987b1ec5cd1c641614b04c3daf2e5038ecda331ab0b66ceb511a2c87)))))
(br 162
(br 112
(pk 9 26 0x551723293e4343e08976bcd1130cb892071d77f888eb2d8f4abeebb5d2932749a9966625e31ffc975a23542225fcaa6e1a2f5da46cb0650a4f90de73cb9cd3e94a8bd9a21cf79beee20d5fd55b6217394954323d052183d0936c9c1efc920b188c7a074b6b7518bed12dcb6d99a34d534401d56a366991e3df0df09f7c4ec6074d47fcb2ae1b8231a88dfc5ec369cd3e890400ecd138f5960daed745ae77b9ceba3df304e8c03a3551801dee86a4c4b2d77c1b5eddb37c23407274f74114903c62d77d96e1ba46f9e8ebbbedaed9a4ce135ec4eeda75671b37b973ce55a1a324d0c9ba348f888b3d8c261041be4a039f76f97c7a20924fb851192386e693dc46cd3f77ad9acf2fae469d109913e1f67b34be7f2e41182bdc0b0de349c3658bd46f58f2fee4c9f498a44e6d517836425f67bd6a368b6c725ee00737dc59ef584686b9c2c7244cb6e1aeb8f65f67a071e9eec6cb1fc640c9495400e08a4fb7df7619727b90de703a2755adcb204eb6ba7b630a8d4427ba586ba457e8ca8847b71c7bb3ef31fb3da79b1728e2d11f6bf179389e8139216681c437146bf1366499099e66eb8f83e69d1cd79a1bd465f739ee5cfd)
(br 184
(pk 9 33 0xff3473c01d46f5a03af6a809f09a5567668221668f27c6fb497f9cef7d25cb18f73450c7cc7c46ff45ce7b99808475ff68fe868c3bf7619fd74e6e9114d913ef58111f09bb527c9643444ff1c20928ecd21aff06c5fc2421f439873e697990d2106cbe713d3479cba2df3f6867fe19aaff21b84d1738134a1c5f90a4fe5b3e5e392bf71d901be2ed152ebae69618f74311b9cfbae4e7ed84d9a27009f4eb712f8f71fe49b54869c921ae75f9c943850cd746030da24aa06a125f1790f6b185a59f6a180dcfe43e23b5fe2eb38c775e56c10fe42c67114b405162607d6c85467f16ab44268747177b58f2cf26d98d0c8a427f65bdc65ad28c4cb245926f2962d9677f22ee88f9621c9af3c34f2791f270b5fc068acfdc2b1e9d17987747fcb32cfe5f7dc8793e37efe06f462bdfcb6c78bc4e590070fce9147e5a59ae2026fb2c87fc424779126484c5f643fbdc668b4135)
(br 172
(pk 7 20 0x1c429221f4f27ce930e0707b0ace6d8ef8efce20f97fdce2b3e32f9039f73fb1f1ff2ec225d9b60072706cda743044bfa5d776d36f73ee08f38322594342a3d76dd83cfe86f7dce303b197c81ffdcea36f976658bb5acb1faf6e4cde72bcf5b2c686ef34d854f72fe8803a44eb9)
(br 178
(pk 8 28 0x12b765aa068bfc31daae076442735198bc6a9b3ec62eeeb448d5235183c3573b72c613925c733e3d09852eb48d0185571d0c71cbd1c272eb55f202a917aec58d2f291b8f66e0d576dcb7e9190c5ee3a110caaf2219a67a8b6371cbacd5b22af6c888d9a58badf84c2320743a6a355a2c6a1968a241e91117a299f5b2062ec0d1db1aadc5bf17c0e191a964467d1658bb4375d8cb6f219ddb45cbf32c7c4282713d1eeb4d38cdc4265f853452a3b2d7102d3422219a386c65f8b25aaa052d3cdd94bb6416596cd4f39faf2e9485ec3e1acb3d64e5dcf88e2a70dab38aa99b42da38bf44cb73ec80af73d05a1e867d3df70d6c856ec15689b32d8bdce3d6cc370863dcf6ecaa272d90b3e599b04fa447ed12679bdd56151fb887caa67a0ab4a5884d424c58272b67)
(pk 9 30 0xb71beb7af36c3dbd96d46ab32cb77f04dee57af8ff4669ab6ca1bb7e155512feee766add86ba931f8f70458db8919d5eed8f679baafd2520dfdd9644f88d87d2b038ab3fd7f0d1dfd2ed904be717bbcf4e1a87cf749f7ad86abbd9a61f7134ff974d5be5dcf86a2665f69761b8cfef926c3a0f1795e432384c0e9dfed17866e270fad8f67ddd55b83d573a1ff484c14f71a89c3ea47be5aa88e7f2140e2a3cf9cda2aad534cfaf3bebed39ff9a7de1b95e7e130a87dc4f471550f60eadd9e5f21a2df4ff86a26407cf8e6e2a0d44e54b74cdce7f35533fcfed217b6b8985253a6a150fb18764ec7d9f09961ea395f762a83d6cdb0ce16f11e7490b9fbe77dee494f62df9d7b06d960a113b433f72ee7c1986e168ff4bb4195b1320974f7159b0fbf6bcb9d9a3666969e6ced81f7e80e5f32f1e3faab3e2ebcb21e3337fcbb5e08d13e15c2d97111b0997ed132c7c150e35c59)))))
(br 168
(br 178
(pk 8 29 0x3bb5fbdee4394bccc386f3b7e967190b574a08f76d7ff0d3dafeb150b9daf1a0c9cc87ea8b9b509dceba137f844daf8cc27e5acd3bef320a347e77692e5ac3d0eed20efad7e67c5cbcc263483abfdaecd358fff6a9e67ad7e3edf8e1aba3d1fc24665ad28e90ec64747efac3bf34a087eda0af6b9c3dff1ee0b1f16b48e7cea4f62fc20bdc9d2ffff4b7e2d84baecd7917e7e55631a5547cd3673fc7e26237cf690e3b70c8e5c90e5559cb543a4b20b995eff08a28f5e961855da5ed0fc4cb20ae9cc86f193674519a2f3baf6b3a2957b4ed5aa20b59ee2df135)
(br 172
(pk 8 23 0xdfb52bf8e90a82be69b054f657b99a5ee21a81cdf51b7e3d83c1d18aeb8bba24c727fd47a4f739acc7b9a4bf9fe7fc674d81d21a73451ff19db64673dd6e6441ded30973de369840ee1aec1e3d9fe7fe1987cbdcfea3779cdda79db8e6a483ce10f49875eb3e31a49be0cee368ba3382c1166b88f8e639f5d16d338d780eadf34e3db1cf8d9f734dbb6666bbd49d70b2bffc3e8701d3923dbbd1243b5246f707a8c9c3c85486b97376d9ac6277101d1f6b)
(br 184
(pk 8 25 0x1acfeedc36587c2af33baebfcba6b1addc04f9a86ba4bf1b65255340e86f6fdd5659f77f06793c4192360d7aa1909a1a03ecedf94bb449970d3f90c26cb2483496b44a1bdbf2a987da482e1a437f81acbc327233b8913f9bc29e25f90d7989286e5f7f86adf97eea1c4384ed6b3e698dc933464dbc25d6fd84db1796ca4862708dbe1ee21f347f13f1bac219b50357fca5c344e5abaeb90d9ac2b53ffcc61d2f3c33342261f90b97bf54f2e660379867887b97f48f665bf90d39899fe1e76d7b3ee82f36b3be5ff6819d287e7)
(pk 9 32 0x37d9604cdf796b2919224fc65ce027d9adcb7ec68d2f96afc18ddf197663d97be76bef1bfeb0a79f4bdc35d78f87ddbfebb53c8266fb985556d3da1beedf26f905eb1f8d75ed3ce61e33b8df35c7373e58feede1a0c93f78d50e7def5ad8d26f9adda7ad2c3b5cfc9a5079c13088d79639bee7fdeab9b09c5227e765aa82a7935f3aa98d6d27b96dbf291cf0d6a8b91bf61a0ed25f8c8dff5f78fe07148fd0e66b9c2afb8fc4edfd9c0f9afee20b7d6a6a0c84e0afadbe3540e2490df6adf90e86843f7f98f7212e49dfee35ea997c43f08ee82f01aaa3d9b6a5b90a833b2d76f5b936eff24ce79086f24328b46f6b1abd6bc4263d7fb2caa79451e6e33027ece3b537c959c930997f35b5cb3b929b207456d7346ccd8e99ab3b1d78e26ab3a6cfd9f3ffccf27a668adb90dcc5bdb3ef357a6cc6e4b3eb5e22739bdc0d6dcbefba3aed9be436e5366188d57a4e6130a8f73d13b6c66fba7b1b6199f8f85af720efbb4924c7e08bcc66b39e4d35e7a0abb8eee669ed2cf5604719671f1eeaa39bbe07f585555a0777cc6c8a471ecbe79a0baf8a6922f9eace3f7fb34261fa9a1107eeff68f6e24157b9f3e1))))
(br 152
(br 163
(pk 8 25 0x640fdde11dc0be776c1b0f8f7497d9f1e433a6dce7ed0fdcc736b157cc6905e44d669ef3c86c0be77984ef71a6be2e81caf5ec1b1f0115f67de6426b10bb9e985f75b9f9dff548e7bd9dcc990fbebee6fbbc165651a733b57c276b6cc79ef1382c04df008c9cc3ebab917c3e01739efde735f8bb6925506729f9b39b18c2e68ecf8f4be5faded4b735ec95e6b766e276d1d6acf2fc7bdd3376d12dc9b677611fb4e84b8d89c0cdda875d55d81c19ca6cd985df6e13e799ee2e769d36f28e19b9d7cd7a435d6e6b34c0ecfbbc6b5f67bccaa730f4f6231038e70b5f9ee35cbaf4e5f059e79b2d4466bd20ccd6b52fe92b2ecc8a1b67c2939e929b4850c0b0d7b53faddf7646b2fd912f9cd6ef2554db3ecf215dcdd1)
(pk 8 26 0xa94b09ce79208be11e8e907a236b1ef9f1eeb91afb419e9d90d6b9150d6863e37d7e3583db5d78fc82c23379037402321dcf7bc6b1bf6a5f855a21977bee58c42a3f65abcaaab3496147348542765aec0eab17e7e0a82b97670f7c99165d79965d7677712cd11ef36f3a47aab3bda8d9b2d5e473bace9b8b8155d79c2af1f26c035fb2699dd67ed15e2a3f057cdd17730f600e1b4e59b6d659c4e9b57bb51a73211654b35ef5e5aeb9b59e3b1ec7e5c812fc86a9f2137d6af376b92ba7336f9c5add7fbb0efdecb613bc81ddccb6b32d727f4256aab2fc23792136ca6ec8655b7))
(br 193
(pk 0 0 0x0)
(br 146
(pk 9 28 0x1673e98c43d11ddbf669a8bc1bbae206db62c85f97a44934f90475cdbd9de4667e5f1a90d8624ad4d9b4fb4bf66f6689adfad50defa61af9f6f6eb8be4973a6c7bbacf86bda164daced397c16e72fc5924cdb23bb44c8b692fcc56ed3ff01ff4dfdba934ad4b91ed3643426d382cbf06897a181a06e0cef932b3b2c3ec5ba525acf99bfc8e5f1ad79fe327d458e383fd23ef2ed59dfeafbaab0c8f69b025ba34048e35312cffe6d89c85e59f0cec8b7ba2a5b83e7fde098546a52d157bcdc865ad977b999e067a3759acb5b9968e53a4d1422fda22ad90c9a4db1382a0788b55fce3d72bfc9177311ceeab06dc90f8925a1929013989686ce0ff4b4432730578b666c424560319b0da6498e3a38bf7101f22d5277ed08a86f269ba771d95f6ae4bae3d9097e249fcdb139a281de6ff213ffd2bda2772fdfe6d1ec844eebbcec9a6df9c3f07eeeaf40729067134dbd23bf935bb)
(br 188
(pk 0 0 0x0)
(br 206
(pk 1 0 0xed)
(br 177
(pk 5 17 0x7f3d9cbaf0cd1b576a2fe8c37dfe8a97e7d73e12bf184ec4ee131a83f7482b7)
(br 113
(pk 5 18 0xb7d291f139bb4c4163dece6fdad1659fbced473486fe90423099dd9f)
(br 167
(pk 8 31 0xd2d30363e9b39abd6a3d344af7bbcd4f926af0fa1226fc6b6f321a5c8b7fe73dd6427f7975c3debde67a5e02dc8d39fc3ed25e4b5e72e5db7f97dd7bb0876a3493db70df6189de52a0b51a2485d76320bee3daf6e43db7798671a21491f3dde6b775c7b3f908363d20745bb19b18d5305e98f77126f53591134056e333f9725babf4d9c725e48ad1b5d923383d075b24559f225c94de720bce6ce63dcb92bdc47de6411f841435cd6ed6108fade2cb55bb1a2e1f73f6fd0363d5ab8e3986ba2f226ad5fe0755e3d77)
(pk 9 31 0xb72a0b29b0b4db4a9fde4b3762dc3449fe5e522d2766976ff793ce8a33a0747516527fe3a4f3da0b11ce25dbdd6e7a8d079fcefcf36bae8b76d9ce62df4577a72cbdc8e69e2ffaf0b386890787b427f21a579396ae62df696ea47fc20b30d9cfffbf39ce5dcd8bdda93e5a9fb0a8d860f213fb3cb321a4d93bfc167330d9f8682faf59cb3a91b6bb43678dff99f967cd0f604e6eb89de572345da435c961f38b7014ae92cc0766eec9b5a86cf24e0b39b3f645bdaa2ca5860f2113e30963da5586f25b9fc5ec31aef25cb9252afd25be68b96fb3cf27ad3ace51b99ee24bee6893f78fb8363fc36fc7b791644936cfec66fa1ad601b2c9fde74833a038bc494372ec4e7a0880efdc165f34d9cf72cf8c7c7df44fec2827fb0ace109efb77121a68da82ddaf29561e71ff67fb9db9e7f6189c82c7e8c44c23))))))))))))
(br 185
(br 166
(br 111
(pk 9 24 0x16f5ef2f35dad5061798c742c0ba6ad5a2283abcb5f2cde5af7c5b13554b72df1c641ddeefa564b1ead08f8e9e6d45e615b65a4a775e8c341dbbcf896ca9fd5617c5fffc64b5ec0d68abc22a4b065e7fb46d46363967f10757adad2ede65f3dfa16a5bfab4cd333b84d2b1a9f6ede68184ae3fa23d15252d569c52c0ce7ad316ddb0ce39c5fcc71a809dd2b2a86cc7b8cd9c5045aef8be7a9b579a6fe5b1791d4ac66f36e5a662efa5840e0fc9a619d796a08db2ab2d3a959fc7a4b2d92b59c9688a4b653acbe0039b29d79ac30b0f45f0b6dd2361f980e690317c1c838b5f4f3b73598ed901cd627c3331fd9b4c04c5b961d58b316fb39338175e5b88c036dd56bb95892a5bc8ed16e25af36181d6e55eb7350ccd6bb25abcb405962623ab72a7558f5539aa959d9b5aad5efa027f45d8631f4c41d37345f8ce3a47789818356556819ce38092d1d5d969e8968eb899a7b51101b9fd8f55ef8b902edd9323b765b9d84901ab662be2f22ec716a081796f21fd6b2cc755d7cd925189a9a232ad30eb793cd6e34f)
(pk 9 28 0x19b9e587c65f46ebd57a2e412bdb47b799e57be49eefbb6e206e4cda05e19727f1ec3516e317b44b953e0d8c6f429fcbf83db1770b53d4f9beea81ab13c7b4a9b5a6ebb472c5a279ee2e27cac317ca0ef526777dd72fbcd05acd95aa0e3406c8f2080a2e2168abddea4cbfa346f92fc97a5ed6c3ad66cbb7943b0a2dfe31a9a9e635a06b1ef29579988af426369c5b0cff9621f0e1abcf1388c71c5c4243caccb68a0e9d4aa0de487579032d8365555bb98c8bad75de6d16b02df4c74a8bc8f3598fc65b3b98b0e7b1f1564b5180a55369593cab4762e006932e42f1f6b13eec7b7f8169541d689e4be20f92f2c6db73d08295b597c4f4b37d6a79770b755c180b5b0f8c6b35229871a6355ad458abbd015b9e89e5a84b8baeb545bfbfc8741c462f87b187df75da72e5939b468c6ac9b411b5067a6312d080f92ac59f7c4d2d9551a0f06cb6544dbae830a4f92d22e7b564dca83d969ed61eb1bc94e4b30d3b83d6a2f61279b56dd03a2d0713))
(br 162
(br 172
(pk 8 35 0x7cbb8ee92db1b27bfd12e4dfe4549920db32efaa0076e40527df7045a48f449254844e4b1e9660d83c11015586732384fbb47ccc3fe6939d076fd2aabbd21c33730ebc248faeda68f0cf5910c4e6113e9bdc41ef4fbffb443374a95e3ebe7f881a1c737c2edbae274abee248db0d81bd65a220f17c7c0077b8585b76c9aacb973843e17dc4e953dd7e6ccd336ef641781707a48261ec83ef713bb68b9767a1eade22182d1f292fe9669ee9b003e8bfdd779558bf3adceeda55065cb658e0865ef7538d125e91f9a2da21bd7347c92673d1ece246c496b2831bfe4ae5465f7dc2737e8ce3f2fe93355edaef2cf2a232a37cf6ebc19a35675c3c8cebd1eda21b1f16b3c66624b29ddf1edac9b36197de683c63eeabd100739c06efcbdfba8d930fa3ac6f76b)
(br 178
(pk 8 27 0xf583208f7ed3b0bccf702faa6d7f5b3e63ed8d6ab3dbd5b9b9a32ad7a63bccdf5bb0e78f6511d2668fe8a33a4ce4b0ab5632bdaacfb0972cf798cbd2bf1e823b71bf1e9fd77a5eeb403cb935612fd6eb5a70c89936ab69cd2b961169a5e6daac2bdaa76f22f70223b13046d9f39b91a9b5566931c0b355abd17f8cab1fff2acc0cd4ab414240d1eadcf77393816d155ec81aa7adef7a135189c276b1aead4e69838d296432ae6de4b54ab3d1a6bd6e539ac160cefcd3feabe71c6ade596478645ea9f9cbf0fe31a357a63ff9dc4843e3d3b39caafe3fb7e4e83e1829235e88527491f5667e4c4e6479d846b119a4d356e7613d0bc4c17d5ff9db13b8b45a739f22f738e7cf5f99b27ba9ce7645ff6e5bc1c1d)
(br 171
(pk 8 24 0x81c3eb7617f8bf568387b1a8432fa55596328f2f48f7d110d70335904621caf4b0f7c91f909d058486b735893d148f49a3a66d247e516d1110defce55b0a54e2d6a32062f3d18c7b6b31e917a540d5190ccbd31166ac346b698bcf593268897c7bb6aa9c5bcadcfb22f8f8592aab7ad466b3f01ba550d024b5b0321710b3ce8d9f1790d6e405c8c6d5bd3dd8eab6c88f36d147ba9d17364d98ecf9097c6a80ebd3491387c3dab41db253833bd60e8866995558d419dc9296c94e6bc3)
(pk 9 37 0xab478af1f690d52d84d242da6911275927c77c4935e48d6ebb886c003e9eaa9a9b0b1253569836bf17f086405925d51fb7e293f702da4d23e27698fd0c4b35d184e6968b5836435c7d60039b72525908db0d9b55c4da2a4a25d73577c5a863f4db4c32952ad58df26cd617ce4a9a25fb0beeea9b5d721d161574ab2cb71216985bd7e610d0bd97f05fd217fe359d745a13306bb235f9539932cd222d3349043496d6161ae91adb3137a7ccf5a9da6ff1af9c32a37f7b984d67a095a34ac00e40dac83624baa5f6c90d96ff6f9a6aca73ddfcc25513fac5f81c665bdc8d216dfb030fbfcc28a6b64cc33d6e48683c0d0c81712a37dd2a6d90de4b65e39deb36caa539eea303a43c2c0d48fb801d845e16cf2fc8745b197d56d91eed935cf83d29cf70fe113a56ec5205acc0ca16882ead8e3fb48f5860e02f48fd1252dfa8c0b3d3583d07b7))))
(br 163
(br 104
(pk 0 0 0x0)
(br 152
(pk 8 31 0x633b82cc7219be6335978d7a263c2018b8c7e98edd2b5aa556f6e19cd27e80340e06a03b269d63b68f1e97a56c3a54431f9f403622185fc0e01acc02b76b3442c3d99200c0dcbbfab59338063a1fbb987f3a45a8b54e94a91e2f219b34807440d2ccee62954ea3485e7645b97a7efa4adaa6c23fb34de1059dff3a4ee037af2bf869b4627b6c90b1a58d202f26fee4e66d96abdc3485b29b2d7087cb73135e30bf3c4240a94a88c11fa57ef334bdc0ceeccc72fad4764536f447be134808580466b5611d9b69579b3fc41799d789600e6c84b402da73e72a81133f9499d84f2d6a71e6d5f4a717b64aadc9ac85fc6b21190f492cdac6af792d541d2b1da75b033f909dcb40d4a87ca727)
(pk 8 30 0x123625bbab6a9500b258ebb2d6f4ef4aa6d5e6d9bed64aadfaf5d5528e97f489a31c5f4ade89a8d4dbb32aa5616017b96908d66a1f1eb894e7f0d38400f7a5aa36fd6e6b17d4e8e10141e69cf7b69cc20d1480efccd24c8b393e249cef71adcc0bcffd983624b7206e96f85e17e8e4c6fec90fbc93ff73cd763db198e1c17f38fd5ea73499ac48606909686a8da163dbcaeffce73083a3d28d9df935d9cca76cca806f858734ad21631f05fe5a2df9b617db83ffe0cfc34692f5db8a0ce67bc1c1796e96cb7268e303473e92e59bc349617e141cc4b75219f91ed063f0cffcc5c3a6d08fd10674aa74d259a830781a6d4692d6e5a7ba6d7c9b53936e76bf42303582d8edd896892c72103423135bf4a8f43e95b894e7f27)))
(pk 9 35 0x17a633d16e42f85e11cf6fe492ce92b962dc2daf482cf44be8e9af49cfe85fbcaf74ad4d1c273cd3cb684fd70868b3bd4fadd7617b8bdf241e15ae32d43cb6abb33dda72fe95ab3f45866c697d17e66b52175f44437b9cf64478efa6bd518a6d5966b1adcec67b8597b85d7bd98a599f63a53fe5be196a13afd8dc92e5965afd4196b7a425ae16180eaf7ccd3ff399f9eb7d1f05bc67fa53a51a6d1ed8ecb213b87b928c71f3dddfaf34e11e83347b6dd70f4d7b91ce7a7731db28bb0d07bf4cf0263867bbdb86480c0487a5df4242336f4c52fb3a09a86d9790781b98e2f63caf692ab08ca5968d75d6e7707aebfd3bc0f6a3cf3b094f66087a7a4d27a6959a2ed930d2d08d6e524269cb9b0878f2073d270866922773b0a34e60fb565bd61187e56ec52b56590bf84ce2cb179085fce731394adcee870339eb6ce88b362e2fbaad2a5a89af375d12427337d563d0171099f986cb8300d787c688165b0dfdbf209a7fd160b9581631b1f2cd439ed57aab26d0e5242cf2d4aeec3dfcfac02d6a33ba549bcb1acf641311fb084d8c16a705ba47ecf79a0d6ed97175c8f39bc81a59b2c5ff60e55))))
(br 104
(pk 8 31 0xa7cb7e55e152fca31aae8648ea0fbe8eceb06dce9b0572261a9cda4eb05de99f6ccbdb9b4e149d61adbf24619269f0a56e143253db4856ca393e316457a19ea83541149013efed1c20c8b92fe8c5bb705a9f3168baa6cde26a4fbaa0459f096cc44e7f2d2fcb966f5d1ac1c53cacff13ad140501ca36615b0a5f833a6d0de8de6d566f73af4869cd27eec02d60d4f2b94d83ddf22b591ecc3c90a410a8925faf4335bff96ec59bcaf6b4add56889b038009ce33a4ce275d0a7f233b5bba75b7e269842cb724816db75536bb77c1eea9b3794edf275808c6cc42d8c2aed30d48056c4eb0afe3568aedbf63dd531352b2165b37aded4e726d4e5214e1796b21553f5ed25511a1506f2525e6129d6753e15dc9fda261b50641beab1e206c320855a2a7c6a6b62055b4ac1642cdeb7ef)
(br 190
(br 168
(br 132
(pk 7 26 0x2f6f26f97dc48a0eb4f20cbea68bdcfbbe3df1bed20d1be679331df4320bb3791ed4e3d9597668d201d80dc943719b6b9b32db1a9a5eaded25a6c82f33ccf7b63cf6a3507d71e43d468367c3dbbed56ef5b19387af8df9209dab4da4375d5e3da6f226325969042f636407af31075a79c6fc8164fa42f888ae27dd734ded46088f66dff)
(pk 9 23 0x2d120f64c4f76a256c5a04406a44f8b1df2d6a3cf18a5969b53a2c7a154b096ee21a9f6b88bc3facf58f9d72181eefde16e3df82a4f33ea73d8b5eb1cd9f636fd4e29ed4e3897c591273fd5e53fd3188a790fbba6c7b1efadbf7dd3acb5fb7a67ccfb66efe9a282c01c4580e2d5559cd40b40c4161e1dc48922fac2088ca72bfd6833d9bf7ac3c478082c7ca30d6dc84ce413e5bb22692478460bdf946e66f83ff76d712f8c670d411a9f920591d4597edffc53cd889f05da82309cc3e5fac6adaedfbeeb3a75b92b505de987768f4498a9db061eff88f058ffdba138b69e13facaab759ddadb0b4d46db923541f13be5bda59baf9c6ce69acec8b444dfb6cf39b0dbe2335eebd169e7179b147c62e1fd64dbd6fb9154fb926fa0761ef4f5f1b3be41419076ec3bffb637c4fde7aed44b30fc5da76d688f627c043323a8f699a49264edc58df45e359c1d75eef06abcad47b2d1bf5fc6fee9))
(br 162
(pk 8 24 0x825d2718e583d6ea37f87d0763b720f2aa6cb44959d76bd21295188ccb22cd45eb7227d27c32a37f16d7587c2323c84a58f2629207c966dad2f90aec5e52b39894e7a5d20a0e7fd20218e524b4eae7dac8f5462d0111adc4165bf8cb295b864a489c3ebdad531d96a82e076934c1fd603ee8bc6a05938640eaed75908818d4aa1907e580efc5f75d77f4cb0d8b7459fda66d578f7fe21de886660597887bf6e5b5d9149f1db9f2182fd619fd0bd0d1968f19e7)
(br 126
(pk 5 16 0x2d26ed2dcdedf9768c33729210157af576b3b894eb7)
(br 144
(pk 4 7 0xcb2f59de663f4b5423467)
(br 152
(pk 8 24 0x413f8716e0c1653aed1633ba151544ef223b510d040b5f1ce06072bc4900388d98e2708d6a977de318136d16ef63d0800397dd631997cc72169203208a488d8462777175cf6a2925d88dd52032f88dbf8047c15010bdfda6c781ac7da00807b62736caa0b5b5212d4fa8d8724a552fb50c87d03bbd8c80c46c044f9665846536e015db3876eeb4da96b87295b966cb59c6fa9f20f0ee36eb925acfd)
(pk 9 24 0x1da5bbae39ffc3ec3979ffbf579cf9629d2fe8c3d2e759ca707adc3571b1ff8559f76801c524aadf89aa311bc99043fc9f2d52ab2d49871a7ff9d7a2929d61f31c66e9b3f9cfc6c524963d75d6e5abe268ff21bf77ecf906120bff42ffded954a7134fea3bb6a7396d19cfe59b7e0f69b3e423365bb4a75bf79da24beebaebb72c3209fc074e73ab7a9b5bdd06c4d3ed19ccfbf79e6a728d481b7f2f2ab2dbe39c2d8767c0db9c847a63b3bb4fe53adcbc6961abfe94ecf9fd476a268fb75dab506c0d67c1e1785b72552d53fefce38fac4ffde4114ea50cdf9a70ee72a83cfe73949135463d2d3b485677396a9554bae413ee5ad5759f022edb88cbab5316fc1b079d7cb37c84a5dc5d5be3292709b075bf5ba9ffabd19bb4e6479a6ce39a9cfb465aa8ce268467729bb))))))
(pk 9 29 0x5ae88f61f2d55e809889dc93472dda037d57240486af35e1800e0f2defca440ea4d6eb8a5c4d634937dd5659aebd0dcd4afbd2bee974546b3ab67ef0555ea71ad86ef620660c83b7349399db02b557a562775f9c06f0c1e02b5296381b61acdc966a236249ccdff1b75cc440dfceb9916ff3b0e1615efe62ebe1ae8102d86ba1e10363ad4049cdf801c036a0f5388f0d5d70f692aad5466fdb96e2d989fcd4e37cecf98eebd3e05f7f91adf70dffdf0c088185845c301d110070f9c1b39cbafbb5b894e7f1bf6eb3f2445f32bfbcbc694370b2f65e35066ec75185d350b010a86c5654663b7d7bfe1459c2dd89a0a9e49c63b46dcbd0b3bece2f7456c0b76618782f75d96e49be11a8d860ac72d43ee81568da86c8240e7689fbc86ace0b525b856562ce165af7bf8f36a6f89d86f3293fb2d76ef268b659e8cfe0a213255230dc35b8d15b6f88f68d7bae3f9380be6e82745b1e88bc17ccbad20d8c42abc5430ed4a44fe5a21e0aaf6565d4103eb2ce050caa983303b8d9a48d486bee7ddbe5aad8b5f5dd9764d3efff07))))))))
(br 112
(br 155
(br 110
(br 154
(pk 8 26 0x36de92da7096178acb76c7669d7c7732bbe5b2f82efc3e3b2f9b3094637d737fdf4e8b24231b5b0b93a5b748dff14b113cc45ec33b9b5cefbf0225af42d6d3bf6dfe71d27cbf4b8c5f1d50b52dd3d3987af2c51d9b414e61aa5e7c44a5b2c1f4310ddb5a5f5798dbe529d8d45bfecf8f4e7931cc71ee8a8a7d69947a65f69dacfbae15a541e797ac54eb688d76fc35de5d730d2c9ebaa536bfce614bff7)
(br 113
(pk 6 17 0x18a96650112dccda25f54bb995ebfc89e24ba10b9dd26fe81cc6ce38f405d51b6f6cfb32262f72ebdcf11217bc4ff5)
(pk 9 26 0x38a0dced65ea9d20826b53d677799625964bf9728ff9752b6b98966314ba953a5529ef87d1a0fd9c4bd1755de294960bbee0b69d9449a789e6a521d7c83b4f0201a9e264d1093b859d2d9920d3e34048dc329c9bc2663641de9c78900fae3168f9fc29e4a505513f29ee57a9dc9a2a850eacb44ace25ce90dd76d09ebad17559e620a932946d5bd97b5382cc4f87593ca689f916c490d1bb0d04f448b94b59eef5ceba01cbae6657146712f3d936e426b68ba9e7dc2864a45917b2682f2cba869e594c43af399e32ee586974bf7a227aeb436bb3bdae8cc936646da526ef52d133d09f7b5d0c51bcecb13d69cb676645b7a27dd3b9345ed3d6731025ec7531b14818d4866cdc4ac9b52519bbef27375d742f683c9919c531acc0d0ea02a507f898b937f8bec557b326383713ccbee3ce4b2e473e338e9d57f7dfecf850521ad65f70b01754be77645ceff1354aef67c7727c05c66d8092db42ff6b98d427e31303f8d933261653beeca26e26e26fe3f80991b266e2c85c9eda1931c953a199abee67d4e1aa10299997ba212327f1641efb89aef2110d2a5c08dabe02f9ddf7dc0466af259093d93e41e7ce0be36daedbee0253ae9373d5b)))
(br 70
(br 163
(pk 8 35 0x2e17ca34a738fbfcff0b0a3d075d382d4f82ee2693376c090ea3b6685940ccdeb921976994424de83363974b2554f94fde27bf83f9f4685fd2a33dfb1b4a31f7feb228ce3813f7b2634694a7f2951e9ed678fc62af828f4dae7679c73fb99c47767ddfc63d5e93cfb1d506d66ea37e9e33f4a0efdc0be232e53c3f2e023b297ddbf398fdfe42efd1255c486892d16292e4d29ffb25da2c5645937d905cc76a9690bbee538a5c60b4f25cfc4b7f1e9b3feca714ebed9f4689abd77b3ce6ff35)
(br 82
(pk 7 27 0x9649cb87d2ec0c17ec6a65755df258cc973b6449e27efc074b321a57ddbf7b2cf897d707f9cb91063ec994b95da155d485961d46bb3e02e7ef092d9f51fe8c69353f38e7833d2d91f8546513c2f3c15eb87da205e7ff)
(br 64
(pk 8 27 0x69dce25a21d477469682d45dc821fc65a4d12e74975512db4777af5c0271b64c6aa77b9dd41b2e8345c9e9fc2a25dea0757db203a4ba912c5c615fffb1ffa4d47de3e27d9dce3bae3f2fb591e82e7f0a8d5c4289f9e05e702815462c8fc672ecb3f9898eea054f31ec8f42acf6500a6312170a887ed96ba4b3fb5969a5059fb218d435ffc7ab6b653a93664f5028316d1b7ea51a762e91f8567d9e8d28b9cca79bb3d4d4190c964262cb3ef64fbd16fc4b024269718b5ccd27a6c8a83e692d66486355d678f65dce7db293a2a27eff88a2fb398cdda068fcca91856ebb9)
(pk 9 29 0x5f31e88b3af8b20f5e80a541752b44965d6292f65d50a9d7a32eb9f34a354d6b20f25b949704969d7a520e331a572659c59d341b1eb457a7f25945d73bfb00a5cfbd1156eaa34077fbaaa51e9b42a3a85f4ffb9fefb3b945ceea98b3e8d76864e359db4b306cd14b1e854febd651a8076ea7d829dcaa8329529b4fb77cdab3a74a31a3aff6e6e67c7dbf2341569069e41c637f9c36bdd7ecb6f473cf016351b83653fe2925a95d70583cb4a52caf5947abffae2c8094a0cf4fe5d6c93c962a350b7be4f0fe89c42d06ba9be435ebd5c97dc3ba5aeaca422c8c5491bac92e8d71d4a37d7c4f258df8de25347c73cbe8e3017512a992eba9ada146ea528ea81dbf68897c45f9529ada28f5c6a7faf146f46dcea5754d1a81c8d6533fa72ea11c66d316f4feebe9975ff2e8a815cefb329e9f732a973db389))))
(br 85
(br 154
(pk 7 24 0x1d502d4aa301ba55a381a1ce9e1f6ca3382c04647f9e016f9e4d417807f67db288ecbe507a05960494bec7532c2493df739b3eab5194858d4cae5075fbc524a6d1f9948e9505ce62aa4b52a7392d947acd0ab4833e4d25d575c3a8ca1617fd8d405f37940435cb254fc6d1fa3c0757c2f397c8d5cce528dcee85)
(br 158
(pk 8 20 0x970174f7886e4db2f563c4342c590f5930aaea0bbc8b2e51fd4ff672e587f974f02f3d2a17b260bb94155ec2a959e5ed3c09294179dd70572ccb293bbae8217dd51d8c633bcb82d9340ebacb4c74a4b025c59a06e5a153a7331ffb64fe4763d494b9e2c89e7b1233e5ac7bfd8dca81dce3b81367208f5d51fcbbee05d3c17a782e0b778b277a539c53e31fb972c9a155fc1ff4ad068ffc34ee6db26a308fdf4a059ffaa4bb89b4f4069deea034178f1ce86a3164a46a8ded65f7059dd9305cbca7c162cbbfec52a75b)
(br 156
(pk 7 22 0x65bfc5f0b8b28de434aa69539b8fedf09a05de238d4289f03a2424d294a028ce1302e5b9826d2891ea958e5c4bb9b1edfa95ce6cccb0b993379439b7ee805e4d02770770dc92f75603a24fb63d89366727340232068490a1510d4492c8714c57f14d59b1a874ac81204d8c1386cc909dcf213eb8852c2a693d9739482833b81a3d0ee24842a5564eefd9564bdd52b32e501cf)
(br 162
(pk 9 22 0x659a0fbfb2d754acf83e16132d92e5ed8ad38f80747c09b331e7c439a76c8f53ecd6929f1f77c47cf8c833fe696366b7f894f9a65ddf098d752b9d7a1e3d5956a54a8ce441d83a692e740e6f844ab73a957aba4d1bedf89acfeb22d9bfb216cb83e0b0a46f46074cdab1818f8541624bb9f6b225cbf3eff2fb342a9f606d64a731b1312eab07c2c4a37644dacd23bafdbd2822612b35c59f64c2fba9d62925dc0dac9245f34f13d16ce27a96178be825c9b3303435a59a5392c9a629e68c0b0a5d248d78304d8a23926f45f46fb3f6692398a69130fad92e96eda8c0be69a7d967c5a04cd76ce964d06cfaf6f625f5d1225b8956b454d45b34ec9f8c520b4fa59a7908897411334b3568b95f34de8b65fc67d87e247949f5cd916f4a58bfac824bf87e0c37f4e5cf39b2c6696cf2ddbd1)
(pk 9 28 0x156ac3e4af792c76d042c4d52a9906b3d1854eabbc17618b2027a729491a72f757140597bb8d9950480449518ea59dfc0b069472ab6ba97c590c9fd56cd16c9acc85f06dd10aef5c72e3c5e7f0370cd25a71c6ba40fc85f2d04975c68d4ebcd342f255dd1c2c88f860b892e575d19d9955aeb1bbd6626f6191a59172094481a239ae9634e224204bae61a398d6d9c035fdca5cb32baa74962a0a8bde5de7726f2d9554a2c9c749e85b8c0d3bace4d504c091d4a3255120d34a38c7aad589a19156945b7f01b874b3109643a8f5065cfb315cca25d7fc737636cfaf43e3f2f4d5db3ec41f2ebaf609e1987750aace5d72c61b97cbaf0661ffa399a973ecf5f75f25c3e0ff3ae92cd99a4a370af1630e6bde304eea470a80bad0252aefb348e1d57575e0ce3754a0cddc409670ea3dfb14e6a7f8900242fcedfa9419bf78ca0768881b846ba05f11f8a31952a070443eccbbc3acb9c4a416a340e95ea9fdf70e3dd020ca9c3f85fec95355b0acf)))))
(br 90
(pk 9 36 0x6f82dc61525bcfa8339a836c8f5cee6526d9fc8ee24482603bbf36644d2b67892608a8c165fdcec6d90ea02cb6f99a47186e59547aefcb8ed82ec8f10152954c931fb9deaa3bd8a5ab4487523caa66923f1658e52b6d3c44a7a5ce28e27d289e0463e3742ccb01ef28c0ef281702dcaf58303e17c4a7518fd2ec4734ba7596aa8ca40d1cca6ad8a11b7e0b72b927f4a91dc463b1cc8df1cd8fac9a463ea4b6fd469577bb5d725cc7c8044c638ea4144b89a99328c2c115580b5923ece7177da4b90b82c8e49937637f97d4f99f1325c01ce2d99483269206966b54074750667592f754663a79cce2fe4b8457ad91fb9d9977b591aad8a42cb114f783caa155b9957f6c8239fd6c0d407e71fb3e1f971dfb9c33654e1ed9cc3f52f7960673e9e18cba8dfff71fde5be209f3672c4f9741bbc2fa53b8581736cb323db928f0cb41ecf93af2cdf7f95416311f639a5b9619cf46f37317dddb64ca76068de8311c2e0b7ab2cc7e565)
(br 154
(pk 8 33 0x679e546a007522a989a4d72c1ad5f296cabfb20dfeedb65f75d59f0a91ca4bb8cc59665b28b7ecbe731eaac2ccf8176384aaca363348cdad28ddb331f29a48560d9a66deaea5aea9061655fd87cb90240bff5d3ff2c1f3f2add98cc3abbe77258bc6fc33a9659a81b5198b2fae76dce5650931b5e82d9a81c7ebe0338d58fc855751f987f6ff5d7300bf3baa5a5cb86b7281d99197939dcc89f3497f8fc3ebd5d1aad85)
(br 166
(pk 9 26 0xea80d28d860ba9f75d88c6ed5892518f80b7f32ad024b386c05dfddcd91fead544f05879863a825e36264b641e416e447152d024ca0d89a559502e95209943aa9f2d2a83c1b024df127d45d137d59f08d89a7337d8eac0d83ef605dfd466963ca2e92e8c1d42c0be7cd97f5e8120af52f2e9fdd567cc79fc09f5058753ba128c156c954941e625585c9604896ee40c4f7f1d7cda31885a24b65904b5b2092c338bfb9268839a40c4985f2ef9372aace8d19bb3174c342a0adecead59459a56481a3467e56a24415d7ae6d0a48bda252aef1a2fb4e3256b8a88effe2ff667af7cc305c288416ce2d91bb90eab302f5c9d41c64eace24e3574c7874c6172cd4d75c963b20972cd06fb62d79631d82d4d699cc14c6a28ded1a25185b3e3bc6d385481b34e65c8368e048ee1dd595f15505a71d883e44140ddf0510359986091929d0d809a69df8dcff352f6c6049b59bd993a4ef9e2337a4d8c7767258abedae45b3f93ab38d769de4b9553b3a699bc122de325a3e997)
(br 158
(pk 8 22 0x63225fea57adc9ff96e205f491e6db342b64d97f3fd8c9a2c814cbc6c7a07208b2d94bb1c64d6491e1532d54db219fccd0f192a4c3f5437013b2c9bee2caf417e5630bb2da2a7db5cfec88d43e62cd164c653812c98b262237fb8a8cff269cfb37b0c9637f857694ec79b9cb6923d6736d75af40bea05449058f6ca5e5459135dcf2951fbee69f1af4175b3b33888cff1f5eb64833b8792e4f5b16c2e150b)
(pk 9 25 0x11d46434a7665f702e05f88b6eb8597cbdcbbfc0bd18c8bf9a37ee82281c05dbeab7dcd4366cfa5f1819e2fb85a4ce5a1f25d7c7e352e5fe7f893fc3e491f7892396d9a07f1a559a3263a30652620c338d97a268b3e3f66a0c226c8fdfe4d0dfba6a4eb88b7194ed398b2c148e63832fbfc6f9f817057116574c596c4ce6a31b02e6a1f044c435a315747724193424cece90643526ae801d670583313569e5ec0b8c98d9e73ecd1a91dcc1955bee7dc2b1b325fbd19a518c9b6d9954cd24b6628de0890d1dffb8a2208a932dae6d8125533494b88dbeea99f3bf7b04342ed9a55cdc473971fd6c3e77f4e0482246fcd1966428df5c8cd1793d673f87508de54992e5b30fa5db2ccd592e0b9241be15c52e0f53e5aa3b024112119754490fbeedfb329581c137199755934f3915ef38bd9a80a95dcb7e68dbee5aa089545e3224b32189a9344f434556905664e6fe156ac7518c0e12cd65c35ba4a81737ce632c8b67940a623589f5))))))))
(br 110
(br 165
(br 154
(pk 7 19 0x52126ee8e67a1ebb9371a05f907bbac69655b708d9bd7b06d1235c4d6fdca02e37540948b2a36f8b79b1649e3d311ae1f206520da9f134b73bae8151a189663bd08d9feb136f25a0f19dd769b47b33d89ea1ee4d2ccfa7d1a1ede404e65dc69b31fab3cda67e44c51bdf3caf47a890f98b2cda8d61bf4f21f3ce300fabd63b64d9e1535)
(pk 9 30 0x37e0ce6cf82cdc9e8dbda36d99f21f12c7a62ed793b9b60ba50a96a8862787d122ca942c7af26d90c591ece62f079a4acdd5a3051a7b1e6dacc4e5c1adbad537e05e78de02fabde5bbb801a102de8eff729d6c6f81427128d2d9138dda1bfb91ed9921f248b66778ee0b194b93fd65ece75b779ce0b9704fc9eb15529bf9e73bd61900deb88d401e7a539ffcdf4070abaaef3b87c9a1e8b3715b1a90deb39d9f269cfb937eeda56356e43f8a80e15779ddcafb9beeaa1a1edda026ff1a744f9b3d7e4dfdbbee6f91214ede72d756e87bea26ceda58a7f276eeb3b6661fc6cb31ad1eceda03b3da2520a8663e207f69e454efb14681e9b3d044a1e303c3679d11fb9f7292cf10ceceda13c8eb7acdfdecc604039918d6a44431ef0312d88ede7b8a0c965a3b7dcf6e8c47a5b77b6cef9377b633452ca53dbb5371fe2b2b086bd5de49f77817fcd8056eefe336baf82ce65b809ec973fc170977850f6c7066302cdbbe42623d8d9a7b7ecffb8b58a5c808f662734ef69365f088bfc0506ef3bede9aa37c85defb95969ce63d8b6758a4b418f5daa7e039774a77d3652831ed4fb156fc4830445065cbfce65f644da1ef4cc34db5a1ef898e8f3fd))
(br 195
(br 154
(pk 8 30 0xb2eaf59f63d868ce0f2e85cb32ee28844d5b2f03462591389d62f3f70b2ca3ae7b965d5a08dada90d729f22a62759ba24171f4189dba5e62634b3cab2793d31b76c0fdd1297abe7fb6886fe4f6795ded399757b325d739e7c5a3dcb0a05028966a2f67908b2173cdd68fac622a90ddf50b221ff18addb90397a14b6731656e5efad4f817d4f50d810a4962f72a7512147b7ab3e34a51b701c0dbb)
(br 152
(pk 8 34 0x1e7bcfebb032b79f198eca4961edb5da3d70d20b0cbe1575cd102891a2b78c2e5da44ff2e5532f72cefb3a5661af52ec475c79cfbb6b70c93a25759e56bb4bd355d25f18f4be1708d810637bf23c2ee4bcc478161b1b897c111247c0bc0ed38512cc3cfb8b662e4151edd546fcfb1905cc25a905dc923c1e432f922c30a991bb2cefed12085c8d65d5ec8b0321b4449ba95a1a44fa8141712446c7abd91ea7c594ad9e48add76435966ccb6ca0658d5f2e488087c825ec1893ef02b2bb4dc80f93b76e796fc3248a5fd4bdb6695b7c0073c9923c8215292444ed64df3fa56b717d8b0d96b39942c2df790596f5103a45c96441e43486d101ba4d)
(br 156
(pk 6 17 0x245ca2c9664b0c9fd2653ec49a1bedf9049b12ef18db913673be562252604023fa9625bf0c8cb6e1414e3db7c049d4ab38f4c4624d25e3453b661552774890db0d)
(br 168
(br 163
(pk 7 14 0xd4081d5b94b9219ba8eb7e272f41fc078cf2b7bac127cb1b2eb2beedd9899d2c2e0f8d7bc6e4922efc82ce20e85d745b6e7325973ce05cb5c5a77dc0bed02fdebe424dabb579e81aa176e5758c6aa7)
(pk 9 26 0x1fe7a5ec5a2ae4b2cda251a9a78c5e69ce8a7b4fe6273b0ebd7b790f98d988d7ae5bf557a01b373aab765ace837fa74e6da109f2dfa0dbe7f314ac5e0ceac9471206ab4b964af454730af99c34f6618b455e53b0dc2d12af6c572b7e2df33169cf2e66cc6abdc667d4e4e01794bacdd7a2494adfb3ebd12549946dec7b1b7c97542f7bf09e5c9326361328f3e09f3a0caa67d4e1f23d4a1704e7f151edda9b91af200ffadc6aa54bbcc9d66e72e22331ec3f8c40e8d7fa94c49d2e47b286504cddcfe58ef617d36cdf7123ff1edda7f468b456277213893c66d75c2a0d72767cf62d4b9a9d573b3e64dea5986974695e96bd67d061e8a8b5593114f68354bf23fbb42abd86c6cd4e1614b1b0609b1b9d697ce629cac9ec3e6ccbde7ccb5e97ada7aed1cfd5f23b42ecb29d67dcf791a2ec9c277f09ffd75ce5f09e34d33d886819ff1d46eb415cf82bc4d98bd7b31172e27a52f68a7f25e8f6564bec34758c5b1a625e9e97bf209c6efb8b42ae2cfa3a3d891e74db3dcb0d))
(pk 7 24 0x18c9de59f7dd3a2dcf6e547ca3d98af417779e79cf36e6e50652ef4b25faa25bbcf4e595a2477cbad9e4e77f1ebb58d01cbd5b1fef663d3855c59139cfe154bbb58d7b324e38f58626730fec5040bffa512fca0b4ac7a52cb8d)))))
(br 175
(br 154
(pk 6 21 0x37f744d858d177d4ba17c9e446c2a0abb81817a309eec521e2f23c059e0cec78b25524aa7caeb37e52bb9b02f1acfb26f50d9ea63ba842fd126cc8f9622dcb)
(br 99
(pk 8 31 0xbdbf5d70d2716566e565f7245eaa55bb1e6d551909bf0229ee8d9a61b05ecb49902f1b9ea4d3d50d187ce010a6985d46b7237df909b65cc79ce9718f0d6e32aeadc33b1e4903fc6fbc1e13964652f0b74e1b9fe0aef07bb32e7af093bc2f46bfd942f37f7e77dbe446521215b45a0aa7fa197e94e01d0fb9cca7f5ea8c2e80ecf853723213d264fa869f49afb81501d754d0ad2acdc8465f55bc19a60c939fd46c605eeb3d4992163df72440b2eb74104797e4c23613856321a1306f0d1d0c8b2a37dc056e42df89aa4f509df416a30a227f9c4d1b722c4d341e88067fa1352bbe5c9329c04521bbb)
(pk 8 30 0x37c1539d6cd94e2f06da6fee28339fd09873f563ee8fed9895e7dd9f5267d622ec8c6db7bd9ea7f5d8e89b7afd7109934046995e152b252c7ad95a5c1b4eb2dce73710fa0d942724d06cf9cc26af4eb9d7b0a3306dff69904c59f9b33d942672527d71fc2bda2cf36cf84d1b9cc66cf7fc68afe77141e8852628517bd5fecb19905068ebaea69691b5ebaba367aa151b30d02a4d88ace629dc60552b3ebb34cc39b651f54f694e056d1dacf59d76ba1305b3e8dd2536dee0cc7759052b237d5d731bb56986815ce1346aeaf62deb9f60da2417f3ea4c3293833b1e4167dea47b3d3a95a375ec544d857fb9da22690506564936309)))
(br 185
(br 97
(pk 8 25 0x1ea5f623daf4498ca6df2d3e724477e6fe3a31ff44b44f35e7a981b19d18fac7398b47ecd863b152310b0cb81b1e52d10d98f79295a4888129522317952cb805ce41906a5e56e8efd02ed19725deb431c7ebee02a57577e4b9a83ec72f44c6393ad8eaa58d5fed11966d5f960b3f55edc4e797fa7d52ff0d537c26118d59e2724596c7bcc69db0a7fa3fc4456d69b45be28b53b9e237a616ace9a16f144a69d298bd70f5c58d832372c2dbee298b061376c6b8ccda57e998a2575c93c44167cec58490b4588a0cc59da889cec4a4ca0c83fa41d2807ae419aaf4b52c9b14c691d05cda5f64d6c03eb41b2cc45bf788d987deae75ef94f)
(br 123
(pk 9 30 0x12ec9bfde5acfd5e9d7cb69d3c46d6e001fe808030b779134a17d3c5e27ee56c5b6211b3e2ccb626268835ea784c9c5293d961f17b4edc96ddf9ecdeb707f261184ec44d2944c2708e5d94625b2f53cdf018ce75c0bbfde7e949899491ad99f5ec99cceb8991246d4a931df4b2b75423bf4fa9e621f27f53e89abd3153ea30caf6cb5d96c261385f3204e1339b2f93ca798b5e0b2ddbe026b70917949344f0223be6ec5b9590931e4edc9f7269227d624ff51b48486ddce9fd2a89a332d5784d2b8dc849e74db316c6533d3d9f6474d5e42550c922271f74fbce34a52cac163301bd86d15317a4736bb4acac954a46d4f418cd5f389f10d7b2a80aec4e134ac162cfd4dae9e2791b3d716d53372e1a429b9a63c7279be931f7239634cdae9e00febbc164889f2e653ee59b5d46dc52b15697ae75d7a8d24ddf89297abce20de7d4ca75d3c276d46af4f33a314da9e6d8ed3a52bd2d5297d01dd539a5606995c6249ba58bdcd96de493448464dc9b959be6e5f43fd7135c597eb)
(br 103
(pk 9 29 0xc729df42ebdbae01763f3d3c1b2db22a4c99ea5d5688bfb6cc80ba7e5988cf6585d6edaebdb3e9765208c933cb56dd595b378b62943b974f20643586b767cd9baa53b2c2e2602fe5fe41268bd0b12576a331d6efacde269e64648e94ca7adf7bd990c8e798f6e5c00d2c95a9c48fe89f2ef59a6cad6581bc922ef4ad9f20baa4b5a092d30353ca74075bb1e62ea8b485d50195899389627b3e4e65104c65c6526baa236febc1a5f61ad537fa944d77946d2508c9132a5cdfe3dacbb64b425d5274374ac1b20b2cc7d47fbee27de89e0d13f222689ea4c7eadc26b289cdf08c327d67c231344e04911f5039b35bb229e6f89c260262645965c249f56fbc6d9f40361bc86b3fe9efecf80a03b88589e0b958868096a88da9f799f7ff213667f32989f4a7e12197788d84426cf9e6d5320a57ea11b37e0b05cdffd3125bf804646595b322d5f33fea32f1a50099f2f8b6da62af21201cd9af6f2eb84d3cbdcac4d71d11a3f72dd5e7)
(pk 9 29 0x7f69f3a4a8d1df7f94f38ccbdd313c4b0ba348d5262fab2d6baae3f4ebbe89a657f905eb6cc26b10a6a7bfc915d9041b46e0f2035ac34ebcac5aa55b13d542d7afd16a4cb75e39d3cc44d7a994b7931fef5e73159804c0d6c822f2925bfb8b1eb70b9b316e5681cdf16f7a0389af5754b32ec9f9662c98982129eb4a5fd8f23d27d2b179beef7a90c7f8d13482b77adc525419888cbb02c13a5738b74d3c4ff58b680cf37ff12fe8970910f1e2680634654265da2624e4b92fce738758427ae1bea78db4e73e75bb2bd605d6ce7623127fa2fbe865d75b922621637e97fa040b11816277396f2631133eaedd714bead9cf2edfbab4a13504131a6d3ad817cf67deb059b9e1a0988c9629bd7f64c67ebf887d038ffd73afd99b30ffcff58a034e38f1c24c941eecc407d71894eb34692ce730faff49d3c3ee4ec3a77d2d2e61d6553e0958bd7212e7f4dfb667da50c45ff52e416fc9a3509957d7c86a276786dad970ccbc7927f509d89e497d71696e562db68b7b73a5d9b5c4206939068f76fe90c52b62597b2c5230df2cf62278114a4f4bc9896f31ac7))))
(br 85
(pk 9 28 0x1be0b849b9e1acef305939c6f673b0d2259452699b5c4e7ce26794db66fb89bcbc0b84edc43bb0f52c35f2c137f04e7a9b793f96f7bba14022932e43df9c516ae9d9d7f302fbe448940b43424f37e9c7f6d72fbbf7b34e041fe20fb4ebde786aff13b4edae0bb8b3c4c35dcf4fa7b4c7ae1a330ce2929d5b9691374fec7bbd1ba35672121a268934f237666eda2028987da28927b3319d9f9f054cfb7e5d411cc293b2c3dbf9b31e92fd6791e8964d2ee336caa02a56659e657789e27ea75c3d1094d9b96f8ffdc4b967991df9fcbb3fccabbe77542a21c6224f6ce3b3fb24c8b142544a4ce0b9727f631dad7ac6479d46433fadcbe6d5265a28900382ec635c16f613cf4bbe4dfa9f5213d9ce76514a139d76ecfe3e6fd2c39ed70927a3db18b95a678f855a2df9fc3d9ae3b3690f796e3d2e9fece2ff534cfe0fc94963d96e5fd027c61ed74db4f7d5d81ab435099462f2716ae851742dd808a44e7b3bd9403f4ba67e40bbee43178f602cf6fc2f6229efac8c68077c8cd1ae72a6468553dad8939d2c0a5b90cfa9eff0979c24a0b8da9f044591137ad9bccb365d739364e7a53e4b7d6d5b)
(br 65
(br 235
(pk 8 25 0x448333d6453a5f295cee9e5379051a054158949937bcad0d56cebbcf6849ad3d974fb91792450dd9962264569941519deb361d7ff3d495da8d0552d36ef1edf72c5b796d3ae736e41afd98edfe9b4f7a936336ccca264d893794dad2d989d99b4287c4b2d9959e738d0295318a372cba7b1b58892d1a35dd7234f7db26cb61d6cf989cc43e47b3692e74425bd113cb6821099aa6d476249dd73d76b3c27f2651ec9bcdabb38e00c279d21986a4a7f3cb14743d89e342744b669b01454495ec9bd1a9b1534b02229e652688c054e9d5ecfc93704edb36d1644911ff3774ff36d9c62b88fb28ca7b0b7e5042fad6284c663d89a0f5e4925bd725a787a9bcb13be4e6bdbbe8dede7)
(pk 9 27 0x5efbe488f649bb4ac83fa7ded54e973e4cf8d16faa3159c160dbfcb64f65146dd5ed99f05f59e454dfb9f4424a085eb398ae9b48215053d168958a2363b04f3c27fb89f9f754e64885ce7d164427cc82cdf122ef7dcffb7278ec5ddef3cc4e75b757e936cf27fac6f93b7bb38c7b4961846ff0584ea4fb677551a6fb2842fe2cd6df5de626f9ceca48b32b3935b619415a3363d0abe9378b572354b26d1b962097b151e82e59faeba36e76247d27276efa85b4f3169c2ccf43f9e279893b32224b4da261452279d09cc7e85eacbcccc96c5f76768b6271a1269df26796cd9f4f52dea4d89cb6ce6e4bda7adcdf7f3fd125b766ef92c893512c92d308d9152922d11fcb69e79647d6f53fcf48941ba07cf3fe6d77c7b5b97265a31fe1939924049676b69949bcbc5dfd05adc329113cfac93edd290125b1ff71921f13972edc31924f2de898662fb92205d6e94bd9b5cd987d913eb2b3fcb7ed159fbc790a83cf09))
(br 55
(pk 9 28 0xb91dab6327ae3d9b9138559c9279c3274033bed309e745424e893b1d054159d8902ace6613b1bcc68158a3b67c4b04e9e851a625b89679127a3519913da52836295d61473fa27c681773af8b50415cf127fef69dac45642a7af5bd567248ecfca357633769da6a138aacdb6169036d881f3bb669898134b739033d99204fcf68cd674e87b8e9e7aec6da2d11bc577c9eef7fbd59f76c6a3d87bf36d169b7ae34fcf68fe634b8912c4e268feb4546d1a7e72f9cd9f21a5c96f90d3f3b0d77cbf8d739d89e44a0af9a26eb2ecc63dc486c138575c01aeb4d7596ddab3bb6258a9530f6ba39efb5577c98e4427bfc744b3b37fad2fb3e5654d1537964427c49ee345b258f6ebb442af2633a310ffa6156d27a3af54106a195b5283dd53f84c273dbae153bdf43e151ab2808467946b72fa09bfb0c09f393c9c2a14f227c78b72a855d713553df76183c5e65224a352144e31adf3bacf25bada08b70bfac799dba3fd9c13854744d59d8bd49253427898ab72ba4b59cc7b4d8627d9fae7ad54ebace5e2d09a0896b3b114c6aecb67b091042a6d63cb)
(pk 8 21 0x3221530d67be897e5992719bb4111279363d85467a6f227c69369dbd97c3c74b0b8b45a520b36ed317918626332b24b3d13d04279d59db4d31fcc6cddde8959cff0aa5437209877b16ad8dad359dfe330eb3d04e13664bfdf791ecd336b2248995675b367961a5f38dacf20a4a5f09c267a8e84e7b7387b8d1b7c8cddad98cf93f78f49bed826db0889ef5efcd3cf2ea08266d9340527fa69e58b67f9e8d776bcb4e73199d9e7f39a71204413268dbd9c749b057ae9b80744d791eddaebf3ce8e38554d1d8e3decda89474acbb4663259e41739b66df3864d84c9be719a24cf9d8dc9d3339f1a2371ea35b30aa595363))))))))
(br 165
(br 80
(br 132
(pk 8 29 0x20fe89aeab7e52a3fb825e32930d6460edcb90255e68cba7462111692f3c4b6d66b320125f4b0d9a5812198312fd59a414e883d3ba9ec61fd73196b74b0a6782a5da2fab61f751c1b0fe82b3d994bc68da6ccb6eab7e80e4b003af697056644d7d9b33caf8310e19f50411468b726bea7988bee631f32cdab04d30fedbb343e735ef982dcdb1d2e86e2c9268966af6737d3d1a32e93e11af51a17d8f56fbb2290f9059a5b135a211f1)
(br 167
(pk 9 27 0x93eab7f9cdbf209f37c5240eb7233282cf7f81d025a2dfbeeab2242d872e05d1981a3c489dd81a0c092f02f2c0b2447e4317b72bdaa94fdb86a43586479cf9586b5b2a1d6cd512644d5606048b4e6153d23c129ccb90258f05bbed923d043d398fcb73c1efa844d97def4417f84ad976c8f30d6e8732049af9b4eb093fe6cd12d97df7e02448a0b133c37d37f1b2dc839a2927a9e98c48b0d248f573513d591088e70dc763d9990da4faf4b7c9e47a3e26f3035a406155b813a261b657b560038df7afdcb7430241b559fe6bb443e3f39c1843a25ec2641d1782deb5584365c524093ffb6836892c4bdffdcbe6889bf7e9755a0eddb3c7e816895d57b76b18f668835975bb65be48a070d54225adc6a4357b6e4aaed12dbe8f33512861efc81605a0bcd8a78c3fba24867dcbcc307596772dd1e55013cabd1a8504d24bd669237e8dbf66471d0966bd6fba4f9be5a3377fea912a8e6146a55e59f7244be161aa7988166225a77f24f3114965e8886d97931424e510d0fa91e7faf9ca7746f007101aad46231dc7b03885a6aa04cd5812cb259549a67859ffa36ec7)
(br 188
(pk 9 32 0x29f2dc5d786c77b3ca0baa5390a27edf725e0725c867dcdb11f9f6b7153720d8fddfbd1e57a9b46917970afd90d868ab965b90fac4f44a91969e137ec2c4b93497890ce64d39fe63b2f2219445f740711725ecb7c047ed1749896ff831f86fecde895ece64e2ff2e5f76d5399fe11bfb37c4a631ffa7d1bfdb3eec991f58657a119cc6acfa5f3c51934b7fa6d533f3230d351224ffb0d44bfb323a77ac1d34e4b1234fbfca49db1f1ffdb107c97c16cfbd12d4f8d4b96787dfe25398915b9f9f72f9a6c93d6eccb94b70bdf86faebfaa367c66a8339552e8921a81d1bd96df82c4902feef58176e14a7c132196f8f6cd21a45c96834ad818bcee61f280e866f4e50a4bc498fd826c4fdc61fde64911bef23f36855da3d65b3c497ddcc6feffd47b6ca6d8caaf2777284ca8c931bf03946dc1b65a24161fc9f126627f350dd4f8b2149fa67c1d3d5cc4da1b7ed965926c6f50fa4f9be9110c8ba44491ed9f1265df41b1be9cf327d72b2c287dc60b1644bcd5d70c7b33527ca48145599fb364149f7a659e549e794f22a6ac7)
(pk 9 32 0x61fa8c983b7058363f448b5eb2e4b90a248f25fd826f9619490a2504838b847decf5897282c3e3f0a2105206ed40e528907b7efb98e35cfb92f6ea32141a7a4f90ca737feb0f8fd6c4f0f8fdea7dcbb13ec14b7fb2253d462f5d6527ddf9f6a70c9bf7d852dd8e24f8cfacff0fa193a6a71f18b646b6c30a475e59971b9d99e87a2a6323cb47b7fa375d66d9542beaed1b9412d2ab3ef53be045be3ee1815876e3b09abad04fa1b02baaa43fd102281b65447dfd295a2d2ce3668f619a46db16f9e33135f6ef8f73277c3f5e16e34b029af93ebed6ef5664b91a98c37ca8d1e7e8649105a742ccd9b6cd44b95f608d8ef51e812c726344b68d1eaec591ae4df64263620acb3d49e0acdf5de85b518518e076dc0f03c2fec05dbbd7e65bfa8366f78da3e681d7bb932c149189049f32681f9e5bbd69f154b7e521206897dcb61f5e81637a0721a269f9f60a0977))))
(br 90
(br 154
(pk 8 22 0x4d8f59f7692c0b52c6cb186828d181697ce669473e2d92f64ab5f7d12fd66c36cdabd8ffedc5cb6bc670f47aa5db87d7a5ad91507b6fe43d6597c3616b18780db0d46bffca33803831228d259b5daed9bee704b2aa897cdb3663832ebff6e36ec96857be4d88db76d644b91981d6c8557a1f12483f301c152eb8de5cc7aa366d74c92f9ddacc5c3e77f1bb501c2a4bcc9a7965a5b7941af4fc55f935)
(br 172
(pk 9 32 0x15fb844501c7e4b2d798b454666d1bfe20448decf4711506e32e6d1e32691d93889de2a280ecd32607c8913ee7a43488b66ed38e30a5e2f348b10c5562f3666c849c985a4451c6a7d6638f96c90c7a974eb5ed4f844ff28bcce2f2499cf455eaef9b4c45cf6b1a5dcc794887a2a4176c41028473d336bc19f7558920b3be8d4f89bbeec6ff7969bbdcdbe00b7fc56c77fdc511e9cac3efdf9fe256c8960af920fa9acb7d56529be6cf7a56d3797aa5c224eb30f7ef577ca52ed9312db4c5bc600759986176e29448cd8fc667a26abbe9d217929fcc91eb725c6fa14eb528910b1bf56735b986b7c7b262443c8ec4a087ab4f25a961053ac5397a95227adb96bee6fefc15106dcfbefe0c4bc0ee81501dab3d2f6d3cdb64b619e323dda7dd890b4c31be3e40ae4f590df0ffdd7b5c4f8fc00ed650df01d3c311ed2bbdda36bb6e32df64d994a62c3664df1e906eaf53eea51eb98a3d9972bd26cb7623dff2eb06312de9c5b1f189f737edda75f07d08326a9336cd7665a2e6f6d39cc7a964fe7)
(pk 8 22 0x113ee6e1325bca8dac94eef0e3b94fbd96dde0893c2676db3154e956dc5fe2d8462d95695df53eab02970adb80752f6ff702cd59913e0c1a8f4112da03b3557eb13d2eed0934a5581e2cca0e2438d5811d954c6a6ccb5503b94db2242d9916e16775b7f82b4a329708dbf6ca8ca76659a248590deef2fb4efb90c6a95a454a075b9728a7024b8cb9d068692e11ae98b99db51bcc16b76f83259bbeddbf11b1254d5349dc90d37ecd76bca44975aa0cc0e27c496ed9bee2ccb59a4b79488a2e81ddae6664e613153ef061696f9a3336bff724996fdafb9138cdafe48190d244c6f2e65b8ab7cf28935f5)))
(br 180
(pk 8 24 0x4d9669e42fb8b7aa13f1f15b37f753ee94df882b7e441cd2af32278a913ea2d8516fd6fa61d3abe4b321b9448d375a2f2248685ba31bec15eb11b35f586ab36ae8545bbac5c0a420ae225b1aa587b7d8b7ba6d297790a182402adbd5e58626dfc68fa4dcb048cdbee2f5b9b3bafb26febbc932edd4ba825e4965b3d08d5bf4faff9b234649b3ea92aad835edf7e71422fbcda739b7eff3d31bea0816ea799be9e0f7f744efa5e7)
(br 200
(pk 8 24 0x795a87b5db3fe247d693ecbba1f0c8d4f3de8b83f4b057fd8d36c45e6acab4d9ff170c9e956d9219687c0326e34f31abfc027eef793ab6eee754eef28bd284b45eaccd77367cfec3f53e9b37ddef588c2f2dd4a4f7acc705e326fead956755122f659dfec5b049d52dd2b7e26024832ccf6a7cb922e76cd3ce6dfe66ec906267d45cb416fba9f79966e601688f547bce77cc6b523154a50d562f23dcac304aeec449677e3426636d16c8f0fe366cb7258a9567a3526ce6e63f96585)
(br 210
(pk 8 24 0x16cb7187c2fc19cda3ce7dd3e7dbd44ce28d8b9df6361ad9474cd5d69db2132466c7371c440a1338b7cc71ab37c93616b9ed2c6cff9fe2fa1bc57a1f53e3bfd99966aeaafbe7dfa8a5fb1938867d63ef7c28e2ef82b4f1969b574fb3dc498e46fd864c77dddf7f91ba6093ec4c53854743dce8c95a0069e24db5c4c360da235ed906027327dfb3ed3e7da0d03688d4cd25f120d8e5386acd61a24506d16cb8966a94e42354753b12e6e1b78846c98cd749317df7994192dfe772d5d5e4e67a10ad46ec9b648f45cee76ef45bc4da731e92c548d3ba375e968f625a26ea424dbec14b773a3a3525969fb54462fdecef599dcb7f5e35b12d8f4c7abbe69f45bb77dcf42fcd968978d7a3ddd04be29bbaef15f3)
(br 104
(pk 5 20 0x45da2daeb70ab88fc2220e893ff73826a4faa714b3d5bedf8b614d982fb6f2cd)
(pk 9 33 0xe25b057d1752dc7932ea61b747adf4f5dead9ec4bcd02b699a11bbcc3c982cd9defacd5d8ba34bafaef3d05fb771fa0ad3a259a93e73755a3ce7d98d7cfbcd39d74661f25a9f66f13bf067a824b7755bf638f5cc9f93669dd51ae2713dff26f65a231cd4e7633ec9e0afa2f9cc179ce2fb9b12db51ab62dc6e2892f1126c7e3346ea6ad17536ade99cf9a7380bee48aea7a0f7e80a94158df769ddf32dc6d832eb9f688d5fed92d4996e5be9926196ca25f65ea956da2467e2057adf7529224f7fbd4c7f44f66dd4c79969a37f3106f302734767331d3649a59ec1d38977ccbd9ea7575201d9930d31cff3f24d7a6cb69e736731532d8ce296f54498f6592d17babd3aae2892796f17e70fc29ce1f52ad8c77a82bb9dfd112cd473b8e37ac86d9aa65acdde39c978d7bf51a05bb84be2efb3e774e96aeb74bdadfd4bad354c6e2bac346d4d9e9f7aa0bedc2f99c47de24dbe6ba98e79ff8967b5e9df9b399262a38fdfe894bea7cdf75416df900ef58465b17fb6389e8fbbdce35da75e8257f9d9567e64c12213f428b7d44fcf8b599050f8b9bd69c2acfb1c61a24413a27152aac1131c5b77db9e7a3b2713573781c2d9a82f9)))))))
(br 154
(pk 8 30 0x37f56736d757954daaa1d212d42473c310b7c77a6cb36bcb487c869bf6f8a4a1bd27cc3a7c4955fd11c542396ad596b4a4f801cdf5bdd8f5213bdbc1956b7951cd565e6fc0a34b77387c2321a1bc5e772149f21a249cccb02c440ec7ee791df490d27df74691c59313530c2a075bf37c6abb5580d1881edc0bc941e9b6fc1b17aedf694020abfd19d060b8a4a8edc3e0f7dcb41b6fcffab1a9cc5e322dc65fe8d793679cc4d9790aa4cb765964cc817dc23eee946a73637d52418c79d5e52c30ab7e0d8d41e5a31cb0b00e85c290da34d2ee9b794eb2da50bdbe488a48489dc2f2df716a8a4db8cbfac4bb3ee3e119cdb219e765)
(br 156
(br 206
(pk 4 8 0x4d8ab9ce7a52de0cca416fcdf)
(pk 9 32 0x2ad6e4b9e46ce8752b08f33547ee4b0ca779b3ef29d73b130c2225e6dfc2931bc4307a1b759d2a3b6c4fec6417955a5c3e3b69d27c0a37726fcdfb34c4bdcb933708d27d568ddcabd2a6a4ac91a51a6ebcade41d2dfbc1502fcecb1b99b2f84d9624a75bf46db9dd2a173bcbe4152a17f9b54868910240c15538d5a72f63501245bed32b008d43626cdf62db83d2e5f63b3a38df23bbf0441e9502f568de0d90d346cb55ded3a9481c18915d4d9b1bcaebccdf499c0765c6a3b731590554ed39cc5e8ba0d4acb0f801d0b89281d7546dbcad965ecdf69045a70784d9a7317a5c8f75ddcfe8dfb963c8188ea5e709bbdee58d8df0db28ee95aeb2faac5647eff626d531b23be6d38e3efc37eddfcd39bf2a43448b66945be44731b3a5c4306749f0f9c76190d4b9e42f74ab0a7479598b9938824700ea44a7c9295b2d2b8673906eb01773a50e621b2ad565849974a8b3a7082911491258f76d1706d2b65a554a8f017a7c656fc9408f98ca275d4aa95fc4b899bb7d22248dfbd9df4fb2c1741f2465659fe4e974ab101e4cdd9a7f45d22f352a545953e24efc95a55092b3b326f222d53b199a8eff6936991d31e43c444c55ee0f7e2161baeba51b798df43c798f20cb8c3a7d8dbfd))
(br 178
(pk 0 0 0x0)
(br 172
(pk 9 28 0x26c52085057d8a6d7f8fd7aef9b9b57a2e336fcb43e6d3fbae52bff9e3726c8e7f6c8aa44354978e8df125958ccff9532b2648cc3ed2ebbbd3a91a46ea19662d2928229137cda3f499c8f79cac01cc7c18ab29fff14fa3e188fb9958baa9f95866e525f079b789fe277f4bdb81b4b9b4b5cddac616bfa564aef7feef5e94ecb9b6924c66c617d796f3a55a1a0c0e9493677ecb48cc76d397d8dce5ef8af43e8e6cb991f6715f2b23c5963d1d06cef79a194b2c84b777af6c4ff7336bae21e341bb74c23b89cca5bacacff1aa39ae5debd0f8b9933bcc8f48c488a4a46417dd46977f4746995a55cecb1da947e2f318314616a7d4afbb7e7f29d2f6eed630b80ddce24442e6c65eab7254d55291e39a5c17013e9b7f0a883c473952d5bf90860f48836c99a5a60d94fde2caac4ba1e1b031238f2572a64e947f478c7e4d752a154223b992be72ac48a557aef61a3e59ce3ff22de570776296182706f81b640d9490fbee2eccd75148ff388f171868f2b0927336a56bba530d4a1573bf8272921f73cb81e2f53544969d937dd27c3ebae59fe9582a8ed2ba94bcb9ce7a53c8223e53b165)
(pk 8 28 0x2b2ed94b0394bde2f4b87d765bb7de5061229739893968de3f5282e4bf78b295aeb26e344addc1624a75db92e867f17988efe49cef1485816d90b86c8dbbe5a75f74daeb4681d32d3adf7a32d418a489211bbc7e1dc2c4e5e28dbe2490c3211a87575a1252a577cb91e4bf93651b8f2bdfcc52b40c40e234188dbbd4e61bb6151fbbd06e1a77ad4d88ee64326e34c48fb399137cb58c647bd6725dbed9471bf9a2077565af4fb8f91fce30c2ecb055220ffdc8f1798827a506c861f46b9248b2df71fc0e8dfb9))))))))
(br 106
(br 155
(br 132
(br 123
(pk 8 21 0x14a5b2f15e9e7baf8f7c88c7c3698c75a0ff2c1fe617d9d6a17d3caa774f31d67289c94dc49f5df74483cbc17d788761ebe59e4c702f9aacb467228ada609abf4a79b5ba0cabcf713725fafe6638b57435d0d61a8fc83cebe5853ccc0666c4199e67ee2c38ef489e0ab4c7699442b18f9fb904906779a076d753eefdd279e6c4dff50bc892daf5ec5fe036e4ba1e9d1eea5a6b393ac5ea2ca1875)
(br 93
(pk 6 13 0x394162d9104b3c4d279460b03d96158e02d8fb25d0589b4a27bdc0bea5282b67cc666347)
(br 111
(pk 8 20 0x8dd7a2f3fb0e9b647b105ad4a4bb965da506d672d8fe79b684d4755b0c2d97a07579227b54a5191991b5be5e0991ebc1d2d1548fb90aafe8a1271691817e6f5529b32383375b5eaf9e626ebe7aa1bdd3f0e1626f9fc5e197dc26cbb2cb306ca56725c2c9323866a5324f70bad794024264358784435be615f36a881cdcdedbebf1be04f109bdede6c6f708d9c4434665cccbcf0986073aaf70511434bf5f2cdef4c22616024bf40f4620ddf5ab36f6f25f012bf1dfc25b13714e9b97b86c0241784511fb8517de6624f0c9b45e6481a599b6ab0bf0af376d4891dd55f29562fdc8a3625902c0e8f6a89adcb95db312cf2c5d450d8a5a2b6c7)
(pk 8 30 0x3cafc02a5c2317841726e63ad21c32e6a9b596622f6030ea5b21859e51cd9abc5f79b2dca638c2fd16640a16b942e2f880a5f31b7985c180942ad245db77c5ecb1e38325371784a5aef91de6e933986c70f987ccbdc1817e2325df2891f1b903b69fc28b3ba3b8b02ad82479972cc862c9b48ec6527f6596cc5064b8249a0756372580c2d1a646acb486472d9fd2e25d887537d0e0be78130f969a4b590a268560b7911d3cbf4a30a874daa972d5754495297eaf05c2bdc2f239ee7f7dd6a6177c293de4bfea189a38c9e6d7137c7d912f8c7f25b3fa8d4ab54b90fb233))))
(br 157
(br 126
(pk 6 17 0xda4736e90a3b08f969e919ee5f3982a26459767994cb2f63339b0850c95ef49160e136797b6530e3c5a2b3f2eec977ae8d)
(pk 9 30 0x16b4b1a788a694775cc6c12b4dd61fecc335c52cbbd11cfc52976790eeb81052408e94f665a6e2bb9108ca1d14e922b13ae75d69e827d537281c1fc0e1f2f25c3c6d535c97172c2f372f7dc1ec9f6c7d97a125c092fd525d1ca4d3960fcf58b0e11e5c46bdf317c2f77293486cd28734e5b0eebec9f603c2c97fb4725d892f747702eb8f47ec34607b765df6ef8724f41b9764a755641def4bcdcbd1b89d2f65f5da6c6d90790948a51c6e4ab2f3d6cb13ec9e2b3334b2cc41764c917dc97c2ca01432465a7f5edf62a0a9be21c7c1662831970361d57ca4bb94be435d0fbdc4f11da492313d07f2c3dea87a8610c4a2a970f417748300b1e53de0e30f2bec2f47122047a090265fbbe17d2f56efaf4cde6199735fa403d744b4c55ae58a2a2e5b935c3345fc267a42a7e04d72bd1589dd3934682a330ff08d7467609f4e85619dd09c58b90abede986ecde45cd748d5e46e8a430add7472e87eb904881f484365ccd7a199f90345b0e9668921bae15e325c8aab1eae87b7a41f192e09ea80bf3751a2cb923aac7c135eb487d87637b85))
(br 162
(br 123
(pk 8 28 0x1fce82d568345ddf3665faf6c8926337fd922c55e82a0e9d6a555af854a235cf3ed8ec438511583d124dd78e8b9922c90c76cccba75b3443ab5ef5c61ab37fc8f30aba25f0e95ef542449abd8b291a94cabd66f05974ba435f164ab2f0ac07ae35d80ca23b62a28bdafbdc3485b72a57dc1741d1bc8f0fef4cf3cab37d8a02a352b3c46d0705b88f9562281bbafb053dde6cfeb8eccf05f9292f5883e17fdd28c306d8af33177ee94c5ccce4cabd235d8e77c023324d4afb82cc779a2a46835ec7630cbf84ca5f98e8348df60b1db1493d235c9de22bc16d32e529fa3798ebde792e6078be4af17e7e91a74871fba9961dcba94664feea89335b30acfbde8975f2aa9406f619b7fd4f52f82a8299f5c97cf498c6eeabd3dc2a48fcb4c333f13)
(br 119
(pk 9 27 0x19a2b0ca070ba2400ea7df60afbe1d413624882b3510de215f8f15a120d01c16862a9178b710d8c6c4b27d97c274a03785f64530ef7c5fcded2f248988d59233f3516a57d84d8a2a094097b1ae5ec17f657899be5ec16c2650c97efb37d9bde4af0ab547dded00efb8afcc8944130a2f9ee2762fc71ccd8f5d3372c80761d2f86ba18568a19915df6220a1674855370bc55cb325f65b137186b997a4bf637d8297d9bdc435d176b8cbc27dc2e26bec1443a294faf6cf2d5ab2eb7c678cdc4fb72e1978aea98565b333cf3d4ae223b886cca67afcab8d11c41af5f18ea51282bf24ba1f64057c547963b4e9c7648223a29975efb02e0ce34a652f72e5b388ec36058502c5951aad4a97325991d9155fe47c67a191d06c611d8d662cd05171588315e1d33c362ce2415fd857d423d5956c52fe92888fdf3491708a33b35c51b91cca5fc5917d311517238ac51fddacb64c6cbac72ec1c826fa9484bf32d794a32deca5638573c0a052e59f99529944cd2ef8297d1665f9996116065fe33f)
(br 116
(pk 8 21 0x11dbeb4bd8b45b2e06c2dd010b21620d7cca5ee221d1c06eeb8e9c5b32bb16e2b376458a83b32d340702de9eeaf2ec5c9b8947e2d1ee0894bf65b5e82c157c0a5a8ec517f64c20a5ee205f22da0e30b71e7805a6e9721cdac985033e4584823f63db2e2cf15196baaf5a55895233239e679fbec5b4a45d8a31cf47169f61964425611db348da462fcfc5fe791e2db22df202d68460af733c36c725c5929012380b638517d0e23e7989b63b43)
(br 108
(pk 5 14 0x9765a96f7a596e25f9942ca5639a4d42fd86166963eb265c1d1a05f92ef6c8ba1c1b)
(pk 9 28 0x1652e10e11cfead8b160ce8345c3f1b415f7649f7418bab664873ec3a9379febc19cf70d7cc8eb4bb8f0989320a94c5b5d5e20d691c7e35c2363e7916135d2fd9ecdf512e1788a91445331797ca2c65f3df37a2d1ba0d8d9a4b92463975283ad7d9a83a2fcc37e5cbd85a1d2874df6392e80709d7868744597629b3ab67815573a41c19a0cbaf50398ec6cea84363e32af37a4605c88ec3b2d37c8679e6f5f18db344c80e64b34765f45b3cf36366631d9e2a9b8638ca1737a1a052f4b57bb371db153a3ee5d8d8bdab12abc86bccd4f32cd56b28e0a98db1af65f9b4c725f14662d848c5cde152ff6b82581d9e8b04faa3b1ad18146bc414a3a466602cb832839a23c0e19f16b283529ae3f8d435d645e134048f5b0d546fb96d56e25f853cef59e02a90ce5c04fe3bc22ad491e26b1ecf245f75d16402c58e31c130b4a611a956c72ad3ac63c0e14cf61598ab2e578ae59f816426bda4cd47e0bc933531165370edb30be74c387419ab857b5f0fc668e2fe31fc6a19af997340ce00d250aacc05d8a5d8f622c0c5e8320a1fae94682a8b27f6341318a70c975b0a19b25ac883eba5a615bae42e20d8a56f9)))))
(br 167
(br 102
(pk 7 20 0x178596954c52484056bf67d92486cb1a8fcd985e0be521c159f643dd4865a06f4bae728a8b5e5d71d9a9122f1d8d73c15af1dd6b845efec125d4bafd9ecb9a4fb1f55d285eb630ecde78e61cc8d40ab4b0bef8a51f310ea55a809ae8b16d2e093327e289e799e485)
(br 82
(pk 9 31 0xb9858904fb95e693e35c871962102e7ba243408817d10677289324d3483390d0d984fc2a0a87124df9720ed421075c2d65e50e48ad557d530de8d4134c41607f28c6eea247379550eedb928337d6aab1aaf59e24c1c0f8cc87d2375051ac1cd23dd1678544899eeb828fa1dd5610237d2e0917eeb854be3505ad7640fafb642ac56176c04f80a4f8d32e66c892f7528758b0e0f41fbab142b2e3561c2576e8c5fd64d98de178d58775cc6da42f3d0d4546fe295fb20bab22d8cb35446da22889be45045a425058f4b99725f3797c158ced986f07fb605db200e45bae3d0445e12b081291093acb0fe625fcc251a9ae03ac37a099872e4b84f72919575e71c49628125168f57ecc221bdbee4a8d5e892fc4d0d5998de46fc2d10345d4d47532d8f790ea7705ea8beac84d10b3b6293f611b058bc7a027de60498d8d72d7644d010fa44eab102eb2c718de642af53ebe69fb0f3d2171fbaad37da2e5c5eef8be2b237b522d92044120a0cd373534af4097d966c43516aff5c6135150576405e5d967a2ff9f5)
(br 92
(pk 8 22 0x3245f92ff738ec6eb84c56048ab648137b289f7c50f83e15aea459ab4b160e17eba81074a55194a351581aeaaad8a2f488bf3cc564d186170173983b996b2666acdf6292ff7789f0574a03ae6f0dc2b729cc26bdb32eb81271ca23d3490fe1309857ba6ab956a6f87d8a37ef428170250dce6fbaffd455dec856ad90144bae1585e3e3dd100a0ed3752fadef4a243deb82b63af5f0a5970ab63bfa516754ab3ab3ba4d481fcccb2698fa575cc5849847ccbcf0aaefe92d9786f8361d486730348f8dea33b90ad512027dd5488df245e669d139ec9d5529cd880e8258e056141e99b942a1f057dc0a065cf389332c289216c9be735f2f60b4a87)
(pk 9 26 0x9f3192c71f1e39f78a1319b1e5b554b97c861ea61abdaa8156ccc33928b6cf57afc5f8c99d4957c5ee28ab56d64bec719317a4b3364560ea20e63d5bcaa9224e8139bec6f84a2b3b6c6c207560482f9bc7df6e5c26f9bddb7db321aa435998ab621966159cde6c3c0e66f0fa5ce6c3f541f4498eeaa0cd725c1f00e126287d5659856430672179bd16b7b0ac61fcdc093996664e1f50aa5baf13ba8f37eab5909a0ef775c77c2ebe3b62baac68b97729a58e15793968d9e839cb4a8ded6439f54638940286664752fb5905c8b0aa24a311a0e140b2e6360f57feeac9d5ec02fb1500b1de4d4754298e31f15ee03dbd85dd59775c1e8b632a908085621f2a242a870c512cb8241be140af7628752460e9713472cba1c050b90ebe433cd6c0b84767282a958e31ce563d07564231e952e8390e1118f9e427c8172ffd8f9e63510d05159b9330f46a0f7975c0d24c3e8b39abc84f77dd7d6a02d2b3d5648a37a5c84df6e5ca6935024422a386f2a1e13192f160b12728911f07e4f9be7b8669352b590242a4d02e79c2d22690d6aa5eafaad))))
(pk 9 26 0x2397543bbe6d665f6cf75de42a053d07e7443ec887c30d7d21eb111c838757d875c5b1e7de194b3aebbc8f4560f91b2eca4ba1a4bc481f72b6b8ec5ecc91c091ee599f756932baafbc20100962853297c30cb8c71f5528c2a0d87154c7ab7add64bc9c44b36d7699371ed561c090d50eb23b10560751f638cd9bb20ea0aa4523aac96648e6d193b5ca42e9066aa0a8a30e16372c1f1de5c09fb00f0557e58f84d3bd71eba5d57b90f1805663bd42e303ef5e565644664b934c74a15cb14a461319a370aa38cde150908cc6d7ac798e092197ddf394d447fb791ead175ab5ed7522b09223b09b10c44d1c660fbd47503add694be61af0ab8b8edd7025ca658b23b1cda0eab4ab43a34f5315a80a94c95ecbe6394e934b4cf4c50d68ce683b89140b9799902010497b03e07972afae518f9d70acf42fe9c21a4d4ef859a13ba850250cd8429163aaaa348e05528381731f3c47452fb64c4bab6456ebe3cb3f07d755b)))))
(br 110
(br 132
(br 123
(pk 9 27 0x730f81a2df94d88abd04a3a9269d04a1d56c5bdb313ce1c8eb9af83ef301cf32730e0187b0f72ecb0ea4561c2b4e859d3760cd7d5ec38b5d9ebb41d9c84cac68b4e462fd7aec5922ad52beb8eba6eaf04a5b33eb83d254ea46c32b2b55ede519cb78465b9af8be165a5ed7226ebbbd02597c8866bf2f6658cda62a6e65fb22b71afe67d1d45ef32731f73291a95f7649e7465fcd8b749df1982c80761694d89bad0eac88985184f6830ad3aa5518d7199f7d2f2eb98444405bef858d8d22517d689de5d7088b22cde0b9725ef62fdd9852eb7df96e2f16797bb794d89976c88f68ebcadc4d5f9bf05acec39e2bd7c754f0103b375f43719dd4eace5bb1115c90a2f967087502d19e61cf081ab72d57a757c9ba317cb4752f7b61f1ae00d01c84988561d67fa02f5c563129428755bbb8e3b0cc6d87475e604bff5)
(br 111
(pk 8 26 0x5ed7ae53beb5df5f579b58c97310a59ca60ce535c6fabfc98cc2ef8572decbddfb0ff412bc9689974bd85271f70a133faf56ee5022462519cac0965c9a2c97a36af8152e6d89c33df1ae688151954b7af0b34abda0c46c2fdf84d875b1b4d15f72b0e5213bb0bcc54fad50380af58c46d2eaf2fa75f72d77100e26fbdaf4b446d7e6196d7486817ccf3b7418bd0abd96e32130b57f37e11697eb73ff28ef8520fb6e5e6a92e0aea866ce61bbf2b30d2a8dbf16f0e2c8085808bfadd7635de40b0afba2cc8899774631958fe63b730a1816262f4dc0af2bb369985357be253eb1b2d66f5f4f1f7ee36825331fcc477ef4dac65a0de8b32be66f831570f84094fef2b5c2cb6fa564674f1a38464fd2fcedaf98f2859fd5ad3e79efce535c557981050ccbf13f5)
(pk 8 22 0x928b507160b3baf98af635d7a5f9179e5b75f0a126da8cdf294b9880a03866b6777af922b4cc89e7d43aa56b38641701e533cc4b65a27f9c62d16a79d7129889cb620389507e4331ecac96cbf7a05d7916bf100eda2d3cf5f18116d50dfc343a16fd790468c291d100e61ac6b4c45ee52daf65fb3c5a668667a444b359d1d2fa0d2b658752d7284e9e0b76459b4154a020521892a5011785b4454cc4bf5ec17f3)))
(br 97
(pk 9 22 0x94b74f975e89ec717bdf1af745eddcbdcb97a2226393c29e61b8152e4f5f41c4da288b1d164c929e37e61768946d0de8e97d6c5f17ccc75859212c64a0549459d309ab72ccba67ca629b594435189e51b448bda26fad4b2c71e7a68e938b66382f911435e3a9ba2fe855754c5dd46e5010593c8f7db38d641b7705913dbb2e3a2af28aaca2ad9c9e22fd18e78e69acc3ac633606336c72c82b019dcaa30a2dd4b8bcd3af0b265619888b77945e9b5df92afa18f374dd2531578759262ab24cc63a3be7d49d22b1162b01a2c770b217d0ea0a77368ef96c718e862ffae27adad04a13bea038566235c2c3703abd4148ac74372bd6cbf1ae62eba5d7b40399e86e15978257d754cc6393d0733fafe44038cece09463c67f308d1290792ad2ea1164838eadae75d3d5e6d2d988cd7b5f1f09c8359d88b5a72d9909fdb0b09ec675864a4cc807d77e18a7ad975220979453fdb5ec2e09416e505cbd31dcbf76b21943761278513d96b382d18c7b53aaca31515df7945bae02cc8284d9f2e65b14c519b9979e5f6650661cde130b5507853dbf13ef65b05c4d32b0e0bb7197eabb0735)
(br 87
(br 172
(pk 8 25 0x7a8661eb32bf75a683b2ca4e5654ac9ebd33de56a426eacdc5faf3f84ee61ee0394fdeb26e565a57766643d97ee81a52cb61ce61ff33958e0f6e8ea22d9c5ddd798b25b93b37bd50731e6c5d22c24c59741cc9279b6e50a09ef5b4cf8b18d92386e6d82b94e54345b1136a4a3d6ebf987b3704a3a8c7ddbd6784e3d6499f9331c543d3f8ec12cd88ba612bcd1b972cf3248abd0a9b66c6622d9cbd0f7b69b8ff5e32466777631bc3a2c16246cdf362746e3b2469b99226e9302f165644dccd67229b57c25ee9fd6751bbe27eda2d7a1449567601c9babe6de6e1563ca51bb4c93e51a659658540d0563e9)
(pk 9 28 0x308c7219be2740e06b1ecb1f678d463efc4d213f9221962566f13486af4d9cf09362772afb7e1d59932c29acda9caa53ae7737c3ab94878f67bbe272fde58e1ab952272b6a80bcb0dfea2f445ea85027541f6387532f37b94910b1899ef5461af542e02b942eebbd42ad235839038130a1f41cbee5ed98d9dbcde2f9d9bebb02a81d842f4a7549a032e2cc1725cd45940e437547f5f64c09817936cfe4e4038134bf54ca5efdd969b2454fbcfd42cb1c0b5b18e3e25c4dd52fd283f0707c262ec077e27bd0a04eec3e6392e6b466581a1f45a120ac78c55f0f84a022697e131dcb813ea9d563aa992f7631e8c0b4a48dd2e816c70ac753d43abbe153d5f7dfa56489b6a55182e7f09a0e1da9f97cf4f011dd72bbe0a8eaf297098d4fe9582fa89c55132136fddb3f80d5526f07dd2e8ea5227dd89e15cd8b25d5b72808ee11b1c31d3f3c5f4749f0807575c963d93165ca5384051b96123ea4fa5093cde1ddd2699bd03b7ecf1644eca0b82edc0a32402ee425d3d2fcd28a05cb36cba7797f53ee754290d6e1712e2b610b1dc179470d0bc1c0aba3e9584226cb2192252ba775b8403cb8572a257b760ac6a0abd09987aacb67))
(pk 8 25 0x9b8ed8a3daf6c8b4c2635c5f1dcb9b469e9af76cd33a7d0f4c4b6c5d206bb79e69a30ac49c6e24b5ecf4ef94accde9d67bd4c77deb9e459e78ea3ae45ba9d62bc90cbf645934ad5e6d1f3cc69a449b4e10add767be9d71f4ae2c75d9e3b32cb8d76450734bae2cc454df3ce527fa4bbaeee30fe7ea4db4a757c133512e263d57d760a52c8b14bfd276f3c3d69fd4e8275e7d35cf57dbd186af66a3bf28bf7d1599891998f936cf8d18b697ad234c9e0be14ad7b46eebb26baaf210ad1a663ee44854683a56d17aa1b8a90de339a6271767))))
(br 165
(br 95
(br 116
(pk 8 25 0x315dc2c3f83bd4d121eaccd9711694d92f644c6cdba8090acbf5558b202bd05a950705474f52136ad178baf2bcd5e553342d4a8397428f5cf290590e8382a3e4a73c2708455abaa569723c5ac7114bf1139deb066680aee1081678b22496ab2d03a1c5f2552b728961f1196c9e321c5ff60ad0e1d65c92e42aab2ad22213371011240dcc46bf34a2d910cad7505427e8ee08a0e21d225fb642471a745ff661975f33c7de6a139c355f6ab5f8877224c99f09289f6832f714f0326663a0c49244eed65d56cb221f824f3e20aa0ee9cebe71fb0cd093d7562713722fd8fce729f89a0ad1dfa72c187f01c0a975502bea0efb9dfcce5488b49e83bd3efdc684399aeabd7a1451bf5690f9)
(pk 9 29 0x870541d96f523d2e521d60a9f88709e845415071f91efbe213454fcd982c3f5dcd1aeb74b87fea8324df641a7b266a1f6afe22b171dc77552cccce2cf57a56552f9dccd43c68c35e96e835dcf24c9e60687688bcbec4459428b8cc8ffa1fb88d4bdc47be7991aaf3ec5eea5f1a98e8924d7bb22e9fb344f438aa3248ef526760310afb268b87e43bb9b68a06b74cd638a82bb2b72ea354f1370544ce79a70936cf55d5dc9325c7e514399a19cc4772336231c1eef9a7e6929dcba14f378b991cf3ecacdab461dd61bf5655e00e210dbb9897cb3c62286a7e61d8a340d88aaa49a797c4dce1fa2e20f1987358a8bbeeba8fd1277e95b25b98fa65bea1dfd77e5b865f76fda25f825f3528130cb8c7cb71345c443ce5a598b3638fd930870cb3c68b9b7e99a77f9c8b9cec9639ceee5a42c55d514f34b91712b66346177712cda69731fb11adaba12b44ee634268a6e5d71584325ad91fa1cfb73e447725c9b98e2f25db58d254742f61a3ddfe73ea1cfb8a044516eb2c29df4b9890bec0bea5d4fc455d62443935966d68898244b9996627d7beb8f9))
(br 85
(br 123
(pk 9 27 0x61f99f4fce38643e34597f47d750ca8caa8943a33ad4f33edd70cace4c92a4cbac5cf2309fdd4baaab23561f88c67bcd3c2c5d56e8713c9a6f927fe82e5c100f753fbd13d2e736651705af87e41a27e9f6ac5ff21f0aaf56897b71793c1635d7a1508d75fb7a82f4bfd26c564ba4c727eacc71fa9740c2f434b60b796108c299e495170ab4c5b5a35de69ef5050258e65bb9361fa284ac0c3da6ec5322bf24da66690edaecc926be4d9156b0199a19aa9e3f2b2663249b4544b4c67f4fa19ce6398fc916793c543d90b0197fc45f44b2c6682101a2a339728b8ec6bb0e22c949369b7e12b0197e2fb1b04b8a7d5bb154af5832af327d0489eb73ab7afa0482bd58e27a4a3f618f9ceea033a5f342b6440cec7610b9bacdb8f9ba2d798113b7e6bd6657da25fb0313d66a9c91d61d953114cce68b87be25bae49b2f17f0e27c18269ecfac7129e65f98f9e215be7)
(pk 9 31 0x5a9b27aeb3d56c646aad483f1bb2215992c445bf998eb6e5064dd04b1b220a5bc52ef646b822cd90efb04afc9b3f2ec4cc65b21b9d6e31f1ecf72b22bb17b65dc928b60edaed95f16d8d2b45c3da2aeb659e831e3944c99d1152573aad9e2f46e1f6ef8dca9bb1146aed918e8b74ce7636d187b3732426cf4e93c80718ec792fa61d695af4ba9e71cf3b84d085a84fc623c94dc63a3cbf6c8a893229b38d3a663501487cd10e2a599c70ef56c725d1ba1957f51717735077a8775531974fd0c76c72ec49960ae3d069e2ebb8091d6c92cc4f8e8868bb191dc7fdd31cac78eb9b13633375ca8651cd13680c1421dd67aaa2e7ef3710e83aeddd8645ca924673aa6ba0ce6c38ec233664384de6e737644bf61d199dc257dd30ab7741d12fa6cd06d3399035d775921dd8e1fcd82b2796099de3a8a3640924a85544fefa37206fa59a3a9315701883c6135e8298fead8c78cc2579ba7a0e3421fd95dd47d27b3d1baf4873b99a82971dee909f56c41639b31c26ea13c8555368dd76c89485780cb54daf883b277cd58896b8f9))
(br 132
(pk 6 25 0x25d6645617d26e612c833b923f30d44af65b324f43da5154bdea15a743ff336b945a35cc71bbed9)
(br 90
(pk 9 30 0x150558e9708d75c56eb4bf313ba3a452db4d1a7d34c6fb7e5efccc22673713665fcd8919fb0d24c8bce98a2bbb0587b2297ec70bf5d18f7a550952e7db75acc9767ee22a7da53d0c791f977c4985527db96c4dd6e132196d9a8f2d5e9f42c4579b1c1e7a61a5bce96e2b39bbe661553a7a4ede9cc9ba34e3361ef0326cfc3dbb9770e565df2f055e5b41156b35991f96cc5cd579b1d978c10e2a26fe97e512b29ba2e59846c9ae9b64ac67752a0ef50ee3e1939a0d6ec7474453323cc451f2d346f29f76445c713dcb23475a751731c91a7d5b2c23325ea515ee99c71e61b12fc2b365e3b869150925564bdef96c4f133b8431fb2c1e2f2a992c7854853a05b10997e739b2b2c3aef9dc3f743d4987d26f7735c4a2cb46959308fca6afd2a93038d77ae987f01c41d0786f4d37325d2624b2346859ec91959f26e46390e8d61a03a9554b67ae11542c553f5e9f5cdca4b8672f586a74cc08789ecc4bd92915930f736ef96de507f426777ab6c81ce5c240e5501d307fa701c21e9fd196eeed8eb192e61dd921621bd1f4c9d376d3b99b9a6b334cbd8bb2ca3363bc748ea6d88fb360b5b34ccca8f9c77503fc78669e5a461577c2b2d9151a6d7135)
(br 126
(pk 6 24 0xeae98fc86cd45d2efb31289e5eb6e25f1b0365a796eb68dd23335df337e1ce63f2d8ed2346e669d22881f1f11ae187bb8ef4498ab651a6d)
(br 146
(pk 7 22 0x1c4fbb45bf41fd793370e4bafcd1732ea143dec9c7ec3e2796f36bb2fb94c3568e27a2b3e926c264a2425efc5ddf029ec54cc42b322765f925403b6b92e55664bf05dfbb635d7a1f17987ba975cdb2090ab403a1b82a74b45e89199eb343e7e1ed36da69cda0c80e89c4581b2eea2f3eb99759291e5d6f5f62de6d8954ba852f94856456c96e3)
(pk 9 30 0x1f87c3f9b61d065d789c5dcda4273ab0ade5df2da245e9719b4dbfbac0dce38649e5d651668cce3e18334ea2e89fa8198f08c80d81a4abd64d0717bd415ca8631c231f3bebe4787deac4d44a5c168496c23ba957ea4f2cc82c4d372b45126498e2f2d97ddf0d5315a9d5b72eb9a5215a11f6c321babb9753be58c72d992f35a18eb514cbd9c616a0ce62d21a78b78926cb22f7532ddeac544daf4257a95412b9d58554fcb08dc43f5e97c2a831db0e42cb39dd45ef20a973d1e78cc7791d97c6680e793d9cd3604a8bcd82cc738fa669e1c1562833cfbe18717629726d3c9361d06caa3377c622a77d2565a24aabb618d5363c17a62a855dc61774d97c162f0a41a283377f18ab0946e91bd7cdd471bab348b89b88ce9bc8c450962ecbdccd89f7a2d0b02ce6aa2d05aea936d734d7524ccce23305f9389768a639459a5f8ec5613e6c49f90ce1f96aec1454f410fee37d098a8751bd0923fe97cd25465fb449e1f39c1c5518cd9dd1d2885692bcb185766e81cc4a2fc75b6bb65df9b1f871f4cf6055516a4c7acd8aeebecda09)))))))
(br 123
(pk 0 0 0x0)
(br 175
(br 90
(br 119
(pk 8 27 0xbb819baf7ea2f4baec1741c15c59ea667e4ba1c4241d8b75568b695d97796333eac739fd0aa34aff24702b3d66f2d88878330b28dc89d9a0b0b8c3a47e9f4eefbb920d82f0864fb6e0243994ba65cb16f8634cb47083fa9cd9a2705e5b118917f50cb080a2d092ed282d566563e32eccadfb6c117d5568339b0fd41087e887a42677164aa52fdd5640c3e2701958bbc991e57f4819be5da14e92e1b10e1632ef4866e32858467da50365e773ea1c0568ff5a6cb1fb082c6619bb1a75bf3b8bd2f5605811dc9dd3ba32d963477659b6d2478392b4179e24bb2d061972f368e955744715b4f10138c1cc70faf55ef53b)
(br 126
(pk 5 16 0xa994bb7b0163cc516638a8b2456332fa917d72ef902f88c60e3b)
(br 116
(pk 8 30 0xc6209090cfe2723b1c5917892526271bc3ce239fe2ff4fb562442c6382fee31e67ae63439160b7dc87971891bfd599579b4f58e9f967833d57e40eb3c1c6381008c90731fde27d41a0e03913d48e337931d915a3ed9dea7f2097e2a18ff4a52e19017dc1683d2841499de65e5f9e4f3a6eda2e3b10c597eab3ffa817070141b2c45d8e61219229765a0d57ea02e2c8bb81ab2e19f92449783a1c2b742d23e5be98db506c88470bb2611bcdcb4ee717d23858bf8318fefac58b58e4196d29e6fe594c7915ea0d9664322fae652a846771693a35670c90e032b168d1f2ab46a965ca52b0131d07bb)
(pk 9 34 0x2a578d16472dbf3fbcdd062ac3a2e695a37ea50c760a9dec4e9124cb941adc7f412930feeab64c54918daf7b1547389ae0af1f2b036474245e98b245fa7d331fcc4cedfa755eab238ccbfe34a31c61b323b3417c2bd90313a8d1bcdf0cc8e7f2288a5ecb4acfb85588b6f6c39a2697f23b1922bdf98f32f6fe2a4363646e7162e7f41502b677725dfc8a3fa3c27431fedd1a16ca314b811fcc4110c41b292b24dda68b1fc55236319fd3e996974aac051a42159f85ee2854b449fa35d5642c726e0e59c10ccc2a8b36e9312dfa95b2cb7773f81cece6ccbf75ef663a0d87208ab1a38662df4b1cf3b39e6ca959fd7b0acfc46f473fa5d4ab75ea077d43ea186864732423cb8b508a8cfe9dca440ecafa472161d46bd0caee47cb469145952e1103cb810fd8e7d3b16ace4783baf766366b727f4b9882a68e5798b47491464e301b91b1254e8574e44e67ffa23a1c97027d6363a0e61cd32b0acc720a2fea7d45c2b369453a45bb38f5c7f36cd8c7428ea376441a757a9706ed348c2671cfe8b5d8aa67e420ccd255ec4e866397e35c263f791ea66aa8b0c7774bb24772f658433321d073ba3c403a46fe7d48e373222a4ba1bae7))))
(br 116
(br 132
(pk 7 18 0x612f4b9e71dfad101312a9f549964d1f54954c656615f25c6408be88a0491c7e02fbbcf0a8c288ef3f508e144d5f996c22cd89e5e6148ec70926171faf583092833490c8082ec2710a97a5)
(pk 9 30 0x68812ab228acf312937107bdf6d9ac44b7ec5ac930aa94e36fcfefba0c6271c7671d906fbbd3e859f684d28c4abfa5204b1cc98c4cd074754a5c8c7aebd0ce0cb3ad3ec240b970a11415b1606406c44cb529738e99a2b4ab8d94cb11748fd95bc984c66661ab3fa5619a3908ec4d31c4618fd0ee66cb51cb87609229c429fde6ef25a7102489972b1b695a11080965a8fefd8b39951ccb553123cc979b96e31b3f58ccaa326a1c41292d4ad06f2930b64af534d0907fdbae69d2d2c1d6b1120fd76fdf709a172e118ebf12f3ee0c3bf147866cba4aa541954156af58d14e21360708d46fbbd4b9418284421e5d4a4141b445e4bfa82a1a11dc6bd24d91199ea1b4676e60f8180197e21373412157c50b6a817c22f82822118131bc26ec8ec332f643f98120ac23b10e113af9a7e3b957b2c7056331df89c6f6c4519cd94982ed7203866e6c99b8a3741893ebaa22b3854bd8acfbaf066fa631e338c78b828b3bb8464790584c76582de88aeded725c1266bae76253ed848f0bdea9141904b35582a13f43ce0ed17a8ac1d65ed92fd5112f85f97eb85f5e17aa8c3d7308aece71d322e7e2fc54016f857f1c6c562f28b14bf1dbae9d106bfcdd))
(br 114
(pk 9 24 0x1967e3b93418fcd4bf63f97ba1fc6f31b12137ec74ac64f1a3a849fcdac524cfb65978c748c6dcb7118a9fa87a8eb1f92242656397094c75a6552b44c6f1a120afecc61736bd58a7aad4690bae95c0e6695ed14764575130fc970a8709a0eb0cdfec053accac9a34a4c4f3cd10a3a56df82f12e98b75239d9f66295aeec8470796fa8290f671a7442b41925c9b86a2eaf345c71408b6975a292605baeb98cbbf6c0cc52b75ca50967711f9c42ae90aea8710ace6d8d2d3ae21c566d986ce412442a2cb64f3d23f4adffe8872e978bf1668e5243b17dc32b51860d9ab537c8757bebee5a7f2fcfa3fa3212490a239becd613115345dbf75c7e3b5aa44fbb202b2cc544fe2698d8eda65cc29768bee1905b388ebaee2147ecd57a56d2075a2268ed6eba0451be987eab707aea8b64aac711dc2074915bb7e5f98f91e7)
(br 119
(pk 8 24 0x1c4160e3f5bbee0bc5ba38fdadc071976f497a53488ad3745bddf3f462f17d23bcaf48b80c3f63627d98d92267d82a1cc62e9a9fb1c7d3be1efcc520e7fb241bb6690acfd1a4721c13b734fd0ff0e31df58bb2f20ab125cbde2b34c6d84c41683828fc0597c40ab76dd58ab63b6443c5c7017180b8eac640cca54382b2eaf884e5665063b256e654ad7b3f30ed2c5f445422171c3f3cf65874197e128cf143f4779f51f60c06de592ccdda5872ccaa8ba07baf54da56d95f)
(pk 9 27 0x26e628e764a4652ee45d330b136985c56726f5e39d4e696709bace8f36d9a1b02d7a57f46278e192324fd372d4ac9336b8b0eb355efe1e3beacc557934c0dd677998b2d496a4a458dc69dd24c652efd829260b04a63f4d3bf10e841fa1df61134ec89302ddbdf30ffd47fab2dcca31fac9967929f508df324a26d5d1b7350e4ba4ccdbd3e8ee76d0cb8465656e44546d335ea2a8b98a561599ad27e2d971d9c42c4d1a5dd94fbd909a0e6a2d3139d4a37237cd36af80a5224d95c47eb741c55ba59bb8ab9a3c77d31c621c55f7cd4ae249b9c53173982ba20944cd161d67653b63c7c67d848dae2c38cd173984da2414da3a15b1b1318fc4d73aad2e3499575a907fd3139ec815b2c359c76dae24b0b1a5cc408ef3a46e1532fa8e712b7e9d8318d497996c66a3e86e0e46e8a69fb214718d1c77129b6831a84669ab1ae3b73bd5f6eb9698cd3f4cae775edc3f32addf5f6ebb86a3c8dd140be40fd55cefad964d8f4dd61a34cb42c7)))))
(br 119
(pk 8 21 0x18cd964bed6a27e9cb3182a747e1d64f69e23be0302b776361644f47ab34fd32d9e0ac6133358e6d0962167c8cfeaa1bc6a0ae95be9b6441c57c5dcc3620ac8cd331b27111ccb515a468a103ab61916373729d630ac843f4569cd808e6bed1b9cdc7c8cbfb056a505d2221d7a6c45e4c419d09578f96774e21fa784c9b2782e3798d1157b799728b954256939b65363b964f2d90945936d8af8771f3165)
(br 116
(pk 8 26 0x635bd7bad924d7c7ee24697c914710e592910e777f084bc91025c8bfce3ec562c8fd8d968d59cc2a42a7da7baff408f9319c53c77b396bc949262f823742fd1333cb2ccd2f16455e221d08fc43f38091ca49a7d8932fa531832876101558fdc4ba5f073642524585e47eeb96fa99623c6bae2c9fdeab3969dc2fd9cc9165a6452d75d4bce3ae1bbac51fc5cb388e9e8d209dd4a19dd792dcf3ae7773904a5883b7ce7f770c9cf1a266ebf2361bc8e62167df23ffd9ce807025565ca94282f21fedf5e4c443a7b291a0457ca4a25fbd4913145cca473b)
(br 77
(pk 5 16 0x14a94ca02fa6d68bd5f63514af96a8a69b245913dc7c8c92f5d)
(br 114
(pk 8 26 0x472e91fec043f73bcca5743f0cdcd7398fc8e15baf7b3344cc3ef84aa218a8a6c1b36c0d2a83ed4289fad0d7c539f6b835e076d0a1b647624d04c7ee710709ce04ba4d34fd622523bb28ef8cbc81d848a73dedf5f62684c47658d11cb7d4f31b79c3240e8e0c8cdc46fdb1bb39b25ef9ca54398d9b4cb9139cc4eca5312c96ecb229891cb5670d50c84448775d917384ca5094d539d0e2dee968fd67fa7d23fdb22a532889ba42a5268ec47f51f79cc888f75a1ca48a3f1d893d25e05137f)
(pk 8 27 0x1df0af648900e5a6362a3b24c152df8aadfcf3cf02fd09b357b528ee83ad056c6ce2488599a9e2696ff4f3128a8ed25ba1aed72e988529fc2dd3290e2a1a9345a3285fa52a78ecfc4f225f584daaf0a62cd1df38a4bc5dcd71095a7e40cdf9c9b96af8a416554ba1b77c60b9d3e6e73bebe15817e922248ed8a97ca36fe2f1dd9c648ec35d346ef37793166a28ee41df66a43a14697bf352937550982da21de98a4bcd2c55ee49cce3f6cf214371b4d22a8bb3c84762f2897d1a73b39db6516e156598995677d9574ad57e62bbf8ccf9b33c563522a38be2f5a9958c6a498937722a35e4844fe7055880bbef4a35e485d7311a995a36e238ac0444d06c9361ad456eec8cb1658d3c06715136e82b6e0afd188576464978c6c0da44b9b389ba179f5))))))))))
(br 110
(br 154
(pk 8 25 0x5efeb1429cf08be8bc08964b5f3ea3338b19cf31dc3716f6b84a620484fc614bb7b18a3bf5a30a7e98f7e90b78d0974752cddea86eef3ed78a884e515cb3449ebd3e8eaef3d394e5150ea1eb0a79a6593e89445bd813db0c7496fe4b6c32108893d961d764e5138f73e5e88a67c844e2a86e21cb366dae521c7d33d07b7a255b9a7bc65debbcbcbd650a4e3efd16170988125ed962f64c04897e87a2582ccb5a4331ba048ea5e82be9893d468b0eb8cfa69c7b3eb)
(br 94
(pk 8 30 0xfa141d4d3ba86970a0b75db2622f42994169590aec3ae7fd66153bbc5e02cba946914075cfbcc15adf5a2c5ed922a5882591f4a76105b3e97659724ec451ad922bae41e502bd45ddd29dde2567d073285393fac96ebf90a7e51643a98a5d7401b4d075ec15f5b645ecfb2f3c2705c84db22a462ca5d9bd96eb8ee94f520898620a0242277a99f436d740e6f82ee504bd6fa7d520b79e710459217d2d29ca5e56c5d415f14b7b09fc87539c4d96ba7a3e977eb15659499f629596c162f2fe8815beaed16ef02f29e610d6f293b3d2b1568815ad1300915538a4f47d52f5e72f916ce72bcd4a027d629c2bebce3)
(br 88
(pk 8 24 0x7dcc340934e301310ea6cfd469f5f589eca09f7e13bd6c16f4995671382e69d3c265b8270cb9a4f5826f66132f28ca0497fc448cd35feb6584d75a261bd7287529f7ad3d4b76579a65e0e007bf0a9d6a52a52296ab5eab3bb695e91df5acb4add7094d3d9e78b557e9c6737468d28daf14450727989f76d2b5384974ad67aeb4d8ca73d9db13b4f7a34d781d6651ad33bef63d59ca7a3459932f7db26e3a9675791495de96bd5759ec269edbafca2fb8812bae5d1fa0bf48ffca91875297180af4ca695aef17fd6d338a9d6e163d6253169af6e53f92c26655293dc4179f)
(pk 9 32 0x167754294de73971987cce75b0573782e68fac8dee74257b535d572e93d54e1a2a56584fbf0875bb1d5c28b68b6416f54f0bdeb1a72d659bfebbb05a94b22e42e7142f857ea5cf382fa2bd85cadcde72e998ad987beb16a9ce6e3490d0ac1725ad17b325382a7a2c34fae2a357bd388dc5c65ee94d394fb213cc6cb9667482227f3812d91298c0957f4f781d5722a0120ae7645a20b664b9095b3e634e37acdb59cc350cdb5e5ecfe366fb44252931698ffa51abc723a67e8f66919b527c142be53ce94534b4c7949c48f3ef63ccbc4e7a79f6c6d6369c961d4e75396a959e274f4599669ed99bd72a69b6cf7ac048943a9eb3d6457ce361d6e5637afc83a8251ff3c633ed564c85757b7945f28a8150569ad92297f9412d7a95a2d31ec1e4b2bf9c021516f593e5665ad408ad79a4f9a3db259967f3690e9986946949f76d4e5a5900937f0908bdde2cbd6cf5ec4a37d4a4e958a759cfe8d79e52fddde85ba5008a85601270eabaebb65164b34a3413e22958a4b2d07052d75c25c8b66bc6d76d1a15a2dd7973beeb9cdd3a528f415961d75ed99b38f8fd2ec270acb76cc4b6132ef55a67acb28b10deabb6d76784c2a3a82e5d027949f9f))))
(br 165
(br 95
(br 104
(pk 6 15 0xfc9ee687621fa1ed30a9209b418d181515781161a2df089a4382427812a513426def9d7b1a27858bdbd7b5569757aea8d3b588094241fb2e8ac73d9)
(pk 9 32 0xa5384417336abc84be66e7f9ce7cb39d7e093cecb64501d9fb73d402facb479097f74127d188ab3e838a2872ff897b3121deaaf212ac57ec62730b17e20f3b34dae2a7f4ec20b1cf1f6eb9f0ebd3ebd487d90e7b77d97cc470a145ccd626190a969828962abd22e8acf08d56c70120acf954b5055bf382cb705ab3373ce75f013c44384e22322b67d6214f30e12f0ec7713f18948cb41ca5254eb3e0be613745cd31cc2672a8be8755af4e7cf6c984aa3b027ec2f98fdb0d513115f86fa1d08a2baa567b2c1788873726397e73dba29bf2f17fc4c36210ff6c06638ef3e9e3098ea586455eaaf4cd931cfc2fd077ad3a9198bccc70521cfd8d9eefb4d4ae63121c57b463944c3523258ed9a715ba12a52fa5ca4871854bce9720301f31dd78a3b9311c999adafb25f2ce7d38d0fe94767334905b379c59179547b2aebdca9183ca6bbe11a7523716785fe74f42214391421baf2c21f9fb461ee7261eee984af5f61d9ec0dbf7148e4a1f8436efb66a7b8c6ec60131a73d31152c099137e705b4f0c1ee520376ae9558c8b8897b26efb7d17d8e633f6690b0ec45549409716224b1510856563112f728375))
(br 90
(br 119
(br 86
(pk 5 16 0xd963acc9ea305abcb637e4444fc520b88552ea541c87)
(br 154
(pk 7 25 0xa326f7ac1edf81d7dd27ddfceab2bfd4bad32aaac232197269f7d9acbb73d589f2ad3cc8decc61de6464c3987f5489dfc6c48de9cecb1e8444898787fa13d9661d7dbec896622a0a9b220f164aa42baedc2cb7331f9)
(pk 9 30 0x1cef59047eb76302609e679d4ad65937ad56cb2448700612b18cc8171b55bd6a73b7871df41288036376b22157965b0e3d7339ccc89bb4cca9d01d8771b61a3fc26329c2af23f839072790d4b897730ed3de6ed90413b7c273e1d7a1cf0faf344b811e8769e6fa563f76dce25c7a5555b2c6486facc34bc442511eadd96bd93c5908cc42629d875f30f0706572ef6cb94c37aa5010b0b7f5f3a952e6fc46735e8fc2683a56f2b63c4f974b24debc2569f338749f30fe6ef3b6bed314fea4f76a9431c9e33724163bd9eb122a73cd978d01f6b85bf36352bd4fc41f261ed4e1112c84865bd91936ff08f52b20bca03b142ad976af661acd2cef495b2c82e63998b6e5d6b30aa56cb0ce0dce1bb5267516349f7a8a31d03ef4518b99908a97088504f34f1df7bb7022be5becf39b9398fd75e42a77fcd99b9236e53766b1f10f67364cb6e23f7692d4af2152cd1741c01b4db60f709892dbf30d5e0f211652ed64112f9cdb2e286246e7514f14454c273c50979b7631a8f9438475cd45c57b65a563d2128d8339b661d7be46376e20f87af2f8fdb2a52782ac2e282712ddb38bd5fd)))
(pk 8 30 0x1529dea22ddbd6838823354e156266ddb0e65901f6517e885db80c022666b9f4c516998e7c5ae75f3e88f5116ba74a58bced37d69c4f7adea5f1445acdeddb0470922e2147cf7e3da94b484ecbf0547602f0b6476a766de976cf99f157318624a8cdfe77d18e12457b398541858f3857b4a4d911b035353a64bbe0fd16e9b51e32fb7cdc11eb25adfabc1b45c438769b1c7ad8e62c060229fbcbb77f88a7bd97e7d4ba95cc26cf8ec5e5f4b16904965fadcdaecd5e20d359f17987638ecbe0589f92de342f63f2ff9fb496c9b8a2eb63d))
(br 85
(br 119
(pk 8 30 0x46fe96b6e4382e696e7646894c3f39993f17cefe696fb2111f5ceab7ad03a5edd7bde5d20ff4b965b3e3ab8721c82a57a93c114899ad3bceca5c08bbf4fb9ac6bd36609092b629db2321252e26023f461ef4b54c12df80a3a12fdf37df9d4ad392d56cfa0e25fea1c9ef584cf330f1a1625e32eb3ea136c96550456c4b2afedeccd3338763f2669f7ccfc73e64e7c392ca225825a731844534f51a04e7c53a280929ca2251fbc9de13e986ac438c2a41528c7566379cd4ac01e198d3c1650e58cd439e99f64d9a976c9b6b6658f49bf63b68393c0aa763d9629c4f40fed1b9a3b3379cfb5b5f9870464b02afb2c91006c784bf6fcc784a646eb7d244971a635b2eb9c232f9e8cdefd34489f80190ceae18225bd9367c8543d1fbca78c757f6c7)
(pk 9 27 0xba438fdca41c97871f6bbb2b779b2f65f640d7612b0ec2c8b112dcd5392e1477c548a0b7b1f65fa9c96c3de987cf9f6266397c768d1e8871b4799df39eb9bd99c2617dad09bc4970a159854e2efa984a765976dc29b58a403e6bd60ecb716f6cbf322b64daf5b0e61a5ecfb21d8697b4b5f05f45c672e596c94e771158b43da2a01cfb30f3e688f3d13708dbccbc53f2dd30e79fa9e6877da10ec79a9df6be6d094e543b032d4ac19d7b66dea5ca74382a338bd8f658f43dba4b30e8a6329cecb93cc4a29dca435d5a5bfacda7152ad57a5a97659b4b90948bce73ece03fa66f36b90ebed90061e8ed6bd4519d9dff5179be1909a94256cf39f6e70a159ce197d84cda04c277dcfe63d21cd39f3e5fbd7de00e6af4873682b1ecb10e8f6ca951aef67c539d886fddd9ca5505612dc096e22afca79d8f1d87bc66657cc248b26f582bee58253d0f569b2dafb63824e70e71657c3b4ddb271f19559f1cf6ec738a114face75a13048463d5b79))
(br 154
(pk 7 26 0x247d4e6e505bedd6d7658eca4bb751479ce7089ce5e7ae9a73aef7c77f0efb8c5d588e651f26d658bcfc049873f45175ccbf7a80364da779b18a79f3e30eb765bb6c8972196697e04dd4e755aea8894ab02596479873f295f2eb9c460aad278c3dd4a2f3b23cb2df576ea7d4f3d)
(br 166
(pk 7 35 0xc6ed6696ab72cc81915a775ad5ead371534b922b0e95519ca3640f0dda8d67c965b1eb8d1ea25d4edf243de96bdb3ce3c8581887cb193c6552cd469e0d96a562794f1713ca7d9086ea21bb5b82b3e93e959372a93cbf15156962ca5c2340779a8d963b39b64b504fa09)
(br 108
(pk 5 15 0xa720bb7b4daf28d1ed8725aea7ee76330e09712d8659f)
(br 172
(pk 9 28 0x73438f6efbb6df969722e7cc5f3b1159642431d945df044a72e5db6fcb6f4b639a2e12b35c51a5b0485444b7c3bda8717a930e64056025375be12e5bf1db8a9ac8a89b4b587e737ee74f0a7013bfba9132dca8221ba12b981d5b9770e3b1064fb325aa18c72679efd2b66b0d231b931bb177691a4366b7e0f186e196d444346acc28e1ddf0951751a7478ef569b2c8577197a06720dd36d99f26453c3b5a9ccb7c3b8987f22682b7e04a1eea16a8acd9a2e3d9a7991090d37315bbcc5420a9b7414be525d12887e22f6593c4509587e70f67ef25a6d3d1c56a8e915cec62f1650c7e71ed2d47ec56e439097215341c25052922a4a0ab34875e94ee36451f94a897d6e7371645f8730c6815c361c6e6edd4a4c2872d63f20a863870451a8b9151baf6e729728284af22f21dcf32399e886a78c3dd54d057dd463d41ab)
(pk 8 34 0x39b8e6881852d8abe2e5bab8a3787b517547e4be6a33a2e5dbd397b5965ab2c15875ea59960a2b3b51e7ae34f5ad8154e7ad48b273b11ebba85b98152594ee707c264d7e7a856ed05f32f53d6e08c733ca896ea70a3ce53f11fa0ebdc2762ee6984ede4f4cd0acc35da411ed9964cdac384ab729c2a5b292d710480247a4f6fd4ff3cbadd0e3b409791531fb4d992fc3fe269a1d1bcda761583356558ab0e4d))))))))
(br 123
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 175
(br 95
(br 131
(pk 5 19 0x29b5e52dcb4c85eaa5012be6076761db3ce027ec26bd55b198a7ecf)
(br 114
(pk 8 31 0x6284ac6c639da2ec9b6b88bdb372fe550ac15e298b19f098e95b2e2eb88aebe7c63a66d38b45757e69a92e9fd8cca0a528dd85f517af0a9de82194c745df6e2d9094e615511454909ea83910ece6fb5d14515912143976ce02bd1337ccbfe745cfe7ded19fe73fb9807221112bd8e73bb48745d5f19c45fb36ae422e6a5652ef08cc5b38704a61d94bf52904fba248c082531c561537339f22018b8a2d139b9074c2a3eb0d47b4fa03c4dafb471b37d809a7a252d91530ee2eeb8560ad04daaf0ed1c85672e58713)
(pk 9 30 0xe7c39fa463b69b342622b66eabc2a6d2891c320a0aafc62bed139c7ed9296226d45dcc15e25d5942ff3b4da76699a260a28b2aad80c3fba3297c26ba2e6a220ce6da0e36d8a5f52fa95501c2ae17985453aebf710c5bd3297e26f8898ec2553f29644bdd37307f8a3b39badca239ec98abf015ebcdc4151c4715ed1e673e59b556bdfa45699a6e6738505594e7131dcac2f84d75c25d0509d298b0e0561c55a271414afecfac528b4585748a3f4382a42ba13c9b3e028de514aa12c22f36d86523f33f0eed84c130a3279cedf336bae8bb10ff1130a282676295f6cd9ca505108bcd153a5eec8c5cdc4d987780c66a8fd97b06edf99684a55ff69b42b292f642131fe98bf2521da24157e32ac55ba28ee59eb3a9a7de714bceca1534fd71977e7d7daeacfb21fbec2b818be3f0a8560b7d21d74b9578505588f14ad877f)))
(br 119
(pk 9 35 0xab328e2137794eca8eaac5125c8aa263dcb35cd9161d7aef1470eb2908cb6e09c752ac35582f9c73c52fbb6398ae10a29571736376c2b45dbf05d283673cac798e7ce5ffa978e01b4dc4e6ecd63790232d4ec602c32fd798777dd94a5f855db6fd87ba5d8392b3f0cbf362a45a6bd3ccfd074b8bcc4c38a97b2cdcebd2ffa88b744afcfee79add74764211256e75edcc870874563179098aad9a34929d9ae6bacc3ddc27a8fc7ab9f3aefc8a7326616fcbd2b5b82d2e6d90df7165b34fa940b9fb299652caf8fd1ebce636266b6b972bb24447a8fcdb2e36bc75ea34fc3f468443f5f9f546248360b6fd5e4addb9b996dfb357a472fdcf7b0a387635eaed9a08f93c996c5cc65fd65195bfa522eba2ac70e7f5960bbee6273cac4955adc95e682c325f92be2029741)
(br 117
(pk 8 28 0xbdeb8501d56972e79d7acb67c77b2aad2e62a465132fdc41379733c9945455b10b3e97b658558b1c5ef3ec8be1b144ef53767a8b7ed28bd6991d8bf4765ed7c263fecf6c30a2f99f863a8aec08136518594169555adc054e3f0ffb60d9671532eec15639235b9a31de6c231d888a62be6123ddaf5c4fe7318a90ab4e2e6fce7fa610c7e7489cda4730db2fd416e25f8c90239fecbdd)
(pk 9 35 0xf530ecb6030fd15cff4450b2965aea0396b1cda970ff64a77141c8734eed6732a56ef3f87f3f1b4864076388077ff3fa6ccd179b19fd91cd18858cad97129d674ac8773732d9aed82ca4c43105893f54a43af4a4065665b1ef61fcc7649b4bfaf125fa83a4bd668fd0a3463b37c9e6146bdd5376dc51aa5d967da731dd745de4828e4b82452aa7cb02e5e973257a8dba55e12cad4aba0d8a75abb779757685173cf0e1739a9b8f5cd1d7f466c958702cf9f58e66f92f48dc59fcde64a63a03b2fee03007bcbd61fea952ecfbb663a388ebf2eb8a08a9d9992cb66bc88e82af3b1b5cf1d3d47653bb63f6cb4467d0e165fa95ce2607f2a6d3b165642ba63c6e2df20ace9ea2b3d5041514e0ae1fbc82f2c52d41d4a63b8a3a3a167f50590e02a51513054e565a91a3a5c98e416d75ce31746b4c8ac6e773))))
(pk 9 25 0x3889ebfda36ba1c17fa3f698be6252417331ae9d7fa1421fbab1dbf73c73e7015e6fb2162051524556e7022f885cff54a010a156c9b3f68e317d94829cddbf61854fb4f668e67e67f13b6e8ba0a5f73559579dfccf5d7d7177d2ce70c6a55ec97cee6eb850bece77fa8c4a4912a83c59179876702017d4230b99a7f4bf5bdd294fecd5d625ae47f66afcbacf6c89454d30c96c4630bf78962a0a59d1cc683f61ffb5f40a47e72596e84438ccfc0717ece956ca1c1221d75cecf134cf5d5f14ec974bd8c2cb38095127b3eeb8bf9e27bef39f5b91ff0baed36692c7bba30a8a950e2febcbd9f9d83b5dfb59ca4b719b85db5afd97b42a4c99a1501ca7b404a68acfb471973c5be6e89cc7e5ef644cfae2a5399c7edeb1a015cee4bf346f0d858804b88aa130c2dbf11feb1896db2f9b92f7f74a39be9d94daf18bed96cf50e901bd55659b4c1b03504ca32d84dce1dd69e25914ba843c8baa95659946c80cc2fb7d20abd0940cbc21457aabcfb26994b230a7a3736caa5efec155e431b75)))))))))
(br 154
(br 112
(br 155
(br 157
(br 123
(pk 7 32 0x4185aacee51134aa5b6691aacb093bd75d658ec15991820adbfb32ebd7d23010accf2fa0ffc6b8bd0beaf3c9e5b0565ae9496b378d767d237d9983beae625996caa778d51ae82b3784606b3f48ed964dc2b2affd5e1f667143331afb65926af5f4b0763e021915f3ede63c8dcf6507216f73bee602d895512c164ca5ce099cf37c05967fdd15)
(br 131
(pk 8 34 0x34e0b4e2fc691b3efb82c6cf3d860f49f21012e55e4366bb46a9d057c6c5cf39ba0384acfb326cdf635cb969ccf3f084e3d3b94d9a03b32a68d703cfc16ed48d56cf972146a3e634b049e3cf05366fb6640941b35b42bbb47d1c0b3b0bcc40416e5950c1197248f2db0d12e56b23e2be64edfd9378ae9e81c1e6246f0a61d3abc4d7dd2ac541af85f1f18347df035f7078bd2a60e3d236f869f1808d48e3f2e53ae557d1b98ae0a0dbee8326f67ce69537ccf9d7b982572ccb60f3172a0736c4d76a8c7603c2f38fce71fcab280f1f2cc863348d990ad9a5cb3c8f06ce604a0c6b8ecd27e63e723ff8052fc6292e485eb60f1db1ecf2155)
(pk 9 32 0x1ceab4739bd18fd3abd0c5fb045ce03a738db1407366cc8f877623fcf398120f8a8c6467d9cd9eca057bb64ab20c2e3689cd3ad03baacb2b80a1eca0fbdd68d71f9881262ecb9c63d748c77fe1091ceeb6bc0bbf034e727484b3449a3827737c1ecc8ae5e0351e7bb180b95740bfb1f07caeca08f479d16e303e8ffeba730b6f0ca02cb29729be292101659be5f4deab479506347c1010a0552ba04b7ee74a9dc5ecb23c0d551f62bd1b3cbe6fa3a59fe1f3ececf724d9e59aeb1e7377d931cb3ed92a9a83e1f68512d394ad369d98060a5137d4d4a9cdb20d33d883e7b9a99497da0bcae7dffb3ca503a7407be0287b28175e1f9a95f3ac0f059d9cbbf25865befaa81dca3f6328deb0556a30105b78156f7f82f9ce7290125a0705b117414ae629ab353bdf72989c8aa571aec82f0a52cb665ca57315f0c718e4046d97eacc2155e7564f956df0ecc4bff6cd0c9c535328fe9)))
(br 163
(br 176
(pk 8 25 0x31e238afe6543d0afb0ff4ae909ff194d5db5be12d64326508d858f2ea4992de7ed20b91cd26a6d48c7c420f94584db8c6a11b522de3ec6d291a0c8f4abbf74427bbee24a75865850624c8d4dbfe73cf01adfb091d2abe6fc6b27cea83e7f039e42be31f0549f02af91c6a919cfb439a95bc873e2038f9bf0a3b07c1a471ef0392da4266ec15264f71e89323ecf8239e2ba8cfd3c52cfd9)
(pk 9 31 0x2b8ba0fe8858dc8f839a3e75715c9f1a1e2b977088c28ca3afe708d1bce70f05db2ae0d36c0bc0b3b0f9a4b4527e8dd5e7213a74eb07d37a25a60f82dda4726f06da6d3a4f93736ddf52771eb08c8174eb1908d7a4786d879e89a0b3b8fdb2e5571b3d64f76149f295d951fe16aa1eeae6a146ae774494b359e9de72a833847ed9644cfbd2542c6aff6501e3eaf6e423135e575768bc75063790b5743724496b224cade0ea35496ba82e4703ad166955846aa329422c81618fc7ce3d5d4e7ed30efe348eba1d40b17a13b8d704690b755bf0ebf7072ae36d19545e4f2f93ac7c5972b641767fec6fc7c3aaeb448e0cd1a549bd846a04738fcb934b447d6f125bf7dc170591af74f754ae4e95cf4064b277d5e8c7e0b950ef8c0dce67baf5b91784cbee468582eaa373a7e50bd39c7da4e9a73dc7df772c6f30b4506732fbee3f629effe155ca0b49f21be8d9aed5d47c963d69abce647dd0f7bac2d10cb7e4739bb52a042df767405dafb92ce6957f9a91a3a85))
(br 123
(pk 0 0 0x0)
(br 165
(pk 6 17 0x55bfe607f78d6f6993797b1a36f392c4318287ed7596e72882dd48ddc80bc36093ceecf5d290125c4816c489ed0a9e4d48f)
(br 175
(pk 8 24 0x15615756f1f90e9dcec0d961774e6dbee020b90b6472cf52aa879495cba8f1f72afb80949ccf75bc7ea505b3d8f55b04172b90c6815965723d774dfe73b117546aeed658ae1ee740c11d19be08f082e4786b96636216bbdcab918f7ed0a2bdd55e314283691b48e59eedb9d6f179558f8d38d909c315e8d8f5d6550a4dd124c7eced03786947dd5a102909ee52ddc11ee0ce198b2d4fb1ea56790a91f2def29191e0f76b2da41941af40966855d7e75bce6140aae5b8ac887c6a7dffcf70673c4d03f1a736691e83696585bedb2a565)
(br 211
(pk 6 22 0x7d8f8efe960a7b9d542a7730594390ad307f0d4d471095e3457ba7bbb447b78868c968931)
(br 97
(pk 9 25 0xecddf0abd188597c0b738d7d8fbc5ab02becb2310f28e942cb3d68ab524b0b34aebd789e0afbb78c1fb314a9c8e6041913f04c1fb0107b7d745d48f8acf1794a94c4eeb7a35b2e7ff0b262c7b596062f6fcee0b91cab17f04c7ec63993eee80986948d52651f304ebd290cee020f0bbdb7d90d8a3e8d738bf56396cab84feda92adbe51bee541fcb4202816344d6129179dc894decb7963c7cc4966fa54c3657b98194b7e238c70c28122941e9eb462ee6783e17ce0d5754dfc115c860c8111e94edaadbf3be0baa7db7d7542db692945bf62ebd2737f81bb72eaa545d61e590161aea9429f6ee7397a7284909be953447d4807a78b428f937baa39179dd2af7103a973812ab6fd2a024a97a94ee8e4abed942fd28526ee79f6528b216ea0b295001d49dc7e0f1485c7b85f2a3f7554a435f6ff6516ae08567c680a39b1ba5cb55)
(pk 8 23 0x39fcdd606aec2a502506736cb3406ea893c9e694bcee528d549750f8ab2c960573bec30436840d29ab329dc65cb2f6467d8d55c4f2bd28356de1daba8fdec48aa764b15556cc8d4e6e75ef3d1c06fec27b9d1ccacb0344d1641e7bb3d7555be01057d95d7654e73be3b44ade733bb32cf73a3ae94bf661b288704a52c95e8c6790df6835710f7e1551954572f295492c093bb9d978f31))))))))
(br 165
(br 103
(br 131
(pk 8 31 0x61426ff9402092905cc8f611b5548c49905058bc428f17ce54621c22104a09e53c9f9569e08f26a1058082a8c6a8931e8129b8b61267a898ab8048fd080b3ecf29b78becf059894968e59a9610ab82643ce5754a446c7b722b8248f34f6f212aa6ffd4c405221c8578ffb799003c0ca27ff28ccfae446142e52fb661ced723f3c095bdf76e55b73171f69dc781ee5ffc98856eb62db28ec10edcc7b32dfade79fe09154eda15f17c76d3217f813ca5ed6984f616ad90dbccca464b36ab95ef505728ef140a57651b5ebcae9d39b96a8f6df92ce79cfa0f3142527df75ba8c32c24dc15db08c76524f7ab3ef7)
(pk 8 27 0x2e80b2c7bea8fb57125127bb3cda52af64feb4db2cf8fdce39258219cff73ffdca2b9ec09626fc42b7ff5b3ecb63d0a6b3eb10828e7ffbc9771b94dae76cb3e3f0f5bca4724bab0f5bf2d06d8f08c9ecb29611ff9e5a6d45ccca597be472fbab10d44c79fe04beddacfb6473568bf28fff2ae5d3d975895793bb1886374b73c6f97cbae79cec4639a31193329142278fd2cd3553320be4cd17892488fd7b6cb4eba854b46a998889944a10565dd258f61928d7976890798b969d05013123dce7a679cb99b79df3ff1bdc62affbf5))
(br 199
(pk 7 28 0x1f6f5317aae539d49cf858890ae9dd89f642b4df0f652ba5bd30271a4610b3fd4a21f3b94955cb5e3dba8c7b57639eea2ad936843420b6584a35de6ecc96cbad7b3d2323da252d936bb42abb4b0acf71a8e56f)
(br 163
(pk 7 20 0x395bca284c6945750c90b35df769942c0f4eed4c565542496167fdd43c1fc63137f6fe48d05c9f21816c9fac776a65a4b0ff187cf75bc8657f93d8831dfd7e4d4f58d42816213923c9e57fb)
(br 123
(pk 4 8 0x19a1fea90dea5a52c2c5)
(br 131
(pk 8 28 0x11bdbc2b8ac7dc50d5f6bc76c78e378b061cd5c8582f71bec1b79579fe4c3cd0ee2b60bb3510af1ba8d9fe3bc98a283f566f5182c6bbeb3ec4477e5fefb1c9ee04dbf2843f2b453df086ae7b14a580c90eade4ee5520feccff5315d52588cc2048f6735a55a93ff260b5f75186337d5bcacf955a1251b6d29a337665f0ae2e30f9d4c2aa744f2d3d82d7989492d7b1c945fe8ce0d9941e6de733c9d6d3dfb40ae5aec454d1d8ac9e2cdbcb7a92195496ef8a4f61fad14b6a75da7bb5331d3)
(pk 9 30 0x31e2f7cae0b0113545110d50993b8f64decd43706c26f53497a67712c688a59dd3786ab07198b7acd09960677eecaff263cf1ea7b3d7fdf65f6cb3676ea4783b3c57f8921321aa2cb2d87eb757d8f61e2b8f83e727abdd6f18b5e1d62b2de6a02b2ec04363b30d1fa9fba20c48db96abee809efea424c5ffc61dd19a9ade61ba8f9566a00381f6f2d5ba7481a9f3285974a25beec3b3586e31a756f0f288d454cda1fe9b72ecd231cabc2f9305a9855dae74eadd96d92f8c81ff6c0f946bdfaf219032ec3392659a46ecc056f332bb5b80bddb91750ddff52deaf4786b9a6d7510978cf1ce50ad23766efb355e7635355bd5235d7956ffff26d768547b0cbef112ea5d42ad9728e56fab2cc963dbee02e7057d0591e6d8d5482ea43c6159be511d887d43da7e55ecb768766a6d03fec72c0c427b23ceeaa0efcb9e84b346a5177c7b23c2a6d025a6919ee3925b1))))))
(br 110
(br 175
(pk 8 25 0xfa67b1e0a2f13a3e951396ff50bf1e3e879dc16c7ade95572f60fc98c2b3534d9fdb3c93a3ef565b2677551ddd0c66d8fbfd8203e576b3add2ab618fd3e8469d07c2ecfa0da9b3d6e0ffaf94a83f1939b5127341b3e15820b5b90a568c7927ba32c7ede0c6147d9ff2f557a0cda0295d39f4054695bb3ae1aad36a0d77da63769d80b74765a0f015ba556cb77d5505e09fd7c98fd2d8e59f9b8e83eca59dbf0504f060785fa6fe073e87ce40b4d1d9f4761ff5194ab36730ec873e13815f71865c36166f67c19cd9f33f6e95217a9dede0f8ed9fed8d)
(br 157
(pk 7 26 0x8ee1f0a57259cdda6d75d6f3d6e82a541602f595d4606dd0b7f549d6cbd8d3feecf45bd6cdaed056d8ff772139adeac8ff3d4796fbdb4409fd6eb04ae0f1a8a9ea0b2ab1e573d4f53c9bcb1eaba8331f5cee8d3287cdb36a8f0bb42ac4cf526140eea9b6625202b7134b6657ac16a30f47c6b9f3fc3e6b91aaf36854b48d9b5d397d)
(br 195
(pk 8 23 0x1e83eed8d0f35e3e49bd70c9c5ec11ed2a55769b64b1e8509f5331e594b76296bd8d08ed8d31c75a7258eda60f627a9eaf38c96c78f41f7481cf5b287a050580fada997c2568bfc7d6eed4483ec6af59baed3a95ba731759ebdf28bb532f9b5dac6655a79637ad6e8bbb5db67d06bb4a9c9fe62284db550be14058cc506ff5dadd2b1d0167aed2d4ab53293998b19da3e7613be55e557f90a9f03c363e61ab734cae129498d1a4aa54a995a9a2ec6393d86aa54b5b)
(br 185
(pk 8 28 0x4e9e0bc4954c05eb2cc4f8dd55b94a545e638b83f9e79554dad83e394a95416840bdd84e962cfd59616c863536c452bb31c79be6089b48e345a841e4ecb26d4815559ff4550f87b139885a490789f463b2aa2e4062713e2718e576526fc3eb71a46b1e3b77e9aebea66a6623c98aebc6c33fdbf9b4a93c5eed5bc1b18f050897965206c4fa9fd37c4dfdbb1b689215185c277a9a8f3a991e7daf1ab4d88a2e27551556c09fd417181a2f295d988b56cc6f529d348d88a2e2a62df69a9e44c7c49136f658fc744065520d886fe3526d658ed5c9b65)
(pk 9 27 0x1768493d8262f2351ecf51f17bf37438fe7d6d4c1f918c8f98d09c2e3e21a06c79b6cf6a66d75caa07fcc74278302f123b45d9646bcdbc960070a813fa80a26ea54434a0077acae7aa7ebc13e35eb7964c7c1b2bbaab74a8bda983f826fbd5967a98a12586db1c78ed522747554398721f49f9699035bc96cb448ec7b31bb8ccb636517b8c77ef7ca8c058cedae2d5f449b40a54d3ac43db2973cc53d95e251f0163ef5a55db41a2ec9b5344bb57646006e8f9559eedcf975a64f293d6ba69a783d6a26de0420d4f1f0583e5ec7adcc52b1d11d4f0136adec79894b532ba554a761caf52cf2333e485eb13db47c0a623bcf8af7648d3729654898d3d295956c4a855d2b836b7b2c9665dd909892357a87485935ec17469484fbf0505bd62aab9e8f60c828f6a57fad8427a0b0c91b3a3d92ce46cd4abac6577fd19d5659b)))))
(br 105
(br 175
(pk 9 27 0xf2cf81d37d96d3bd4a3e767baefb3d4fc7a97bed4abb688ff9b69d4a5215a9a3f5dc6aeb474c79e17e3cb5b24698bfe951c972bd239666da959e3b5d91a7fe479c5327ea84cf4691b8fd30bdf5f23d5095c156745dd70bfb65bfed374477939b44a5a54a839dfa07e36f94634337666e60e79869b63936b4e5daf07e5fdb1d91d9dfa7759c8d5b31efba4147cfd5ae36eb9985e5731a9f7dc595b948912768aedd767a97e9c9baca57708c7ffd52907e5f619399b614fb9646b142c73a95b103c6bed4a6227f9f16e75b2ca2577ecf6591df60b103e1b2c16ca8e8e556f53506ab6bb7ab1ea57d82efad17f82f1f78d47cace51b3cadaec60f9f53d51e5dd7b1eeb96dd3470c61bb03c28f3751e5da30a217e974bca4b71d23a6947cb1a416eb2c0ab7a67d65b29827dc6ea5296114e8baec78bda6b3a132c0da3957675182ec37d1dce3dd2eff90ab865a50adbf7aa8df70155becc79b6c6fb575354475b1922ca46572cc726d2e4a466025b0ad176969a9a0b85609fe0ac225cbd477f4239abec1afabee30d52ba18d1f2f4023e5115)
(br 158
(pk 4 7 0xa6970bd6e7418fc59c21596fa57)
(br 190
(pk 9 35 0xd216c9b693992de59eebdd8d5a34af5adf1e19366c445bff0fd489616cf9a4f652a3817ffadf38a4afc793e34e71fb7c352bfdbd41fe09824e571480a344e845721014ebaac1f59827ad09482a77cb9dea2167e59f61fabc9c27d32b944ee8ba26e844a7e306d1dd251a7582ec1059095ccce78194f23a14cf573d7a42202c0772404aefbb3ccff59a81575fe3521521381abb2be3c6285fb02d2ad974cb43a23e00fffe77accc8fb3e049cd063f48ca2b6cb0eddc5b9526f0d52cf5b7cff422ecae9c1556f5b38968e858f44a2e5252c6a4a08bae0ae75d59c66d24eb6976cb69392cdc96761d8f8c980e0507fed4ab63d60c768dc501f9bd6745d753b6e59c8e833696cd3938ed4a9575d5ccdee74eb98d20f1b4ee0c2b37cb680e8d0f8962762ced4440992759d44cf9e5092bc18156d120d8ae521f21edace4182979223d5bf839528811eb91ae6a7f3215d0af5678dc73fa8737a57692587d4f8131476cfcd804d98ba049e3e07e59a72cfeb4a8115b23de9564adda341e272dab8b74a6295e6f3c199d9578af53250dd19d7b0cfae1517a9e3b2da94ae27fa8be0c6db32c50ab042fa52be781e1573ff3d)
(pk 7 26 0x4748469c28b69ef51db3d466acb618be3a892924a917f9256fb44ae3ec78023e60917296180b323eff5b9cd063fc6918f66d2bc698f292da58b446b7deaeba12d967a752ac471fd07c7a9aa12bf939cbb2efefe922d12bcd84fb76968aac91057d887eb2dea573bbafa61034f73a55062ac0d6fd3c3b3531655038e432a33bb3e3599689cd6e48982aef527))))
(br 123
(pk 0 0 0x0)
(br 175
(br 90
(pk 9 30 0x496e863c00ea508edc830f05ce68b8a4abd672eb7661a636894db2d672b2d25d4362cb9d8f1e620fc3eacf9d9568e63d6c21f5022379d9f0b0331aba73dda0755a947e397fb4d191aae15d1c6934cdaea3b76e7437bee69ea7fe7339fca545e93e6fc47893683c5911f49544911de5222f212d65a57d4f37a5229b396ec45bffe2bca7582e2f65b8da54be4348ff51eb6eab23ca749eba67a9394f9cb4e7932249774608ddb80398a4fbee738308e075777e529579a5fa5d1d96d675d9cdd7312b80bfc1639369a8c33152a8c16522f6fddb8582fa315718d5d4d05abc5e6367145762717bb6e9672eb756c57d9c76e654af53179baec77848fa4cc884ef75eb859d91d2ae72186ac63eb991c96bee1934bb55c17962ce4eb102d5d7489cb1dd6e3578a2b676a3bae6a5d5d757f398448a12383662ddbe976ae5195d6c0dc07f2738a8f91a06e2e9d65b5bbcbe959518545bfe46dd5067d0faea4896bfcfcd3a98a49a41ec35bb0e5bae7309d96fbb251cd99653767d3e87a128dec308c6a8d5728c177d622eb7ac28de765)
(pk 8 26 0x39f4a34955b5d34bb32935376949f68ec7a55f06c336b674e1e7ed1e3a7db0c49296fcdb2fbb4f23f295ea760e3469c239134f44c663ecc7e1568b24fb46b2d09f7659a7f6c459f4abcb5751d46aedd711e74538dda46e19367e2d7da10af6fe82fa1a15ef60cf3f6626929d12ed0fd2de3cfb55e1156c3fb055d1181415fb190c7e575b5d19c2bb6cb6fd1723af6af2e4ed8fb69d3852102f6b2cd3e1e360b2d4076688ef2ed82f442aeb8fadc3ca4e35ccb3bb55e4775c4e85f2c63bb68d735))
(pk 8 27 0x44851c6acd931782ff7df5b3b8b7a98dae1548a4f3f6df2555d9651812dd2bd99a5df4790636d7ab659808be9e4792c0bd137ce6573d8b7364ae3cfb8e8fb8d4dfd03d4d54eb21ac8af486777668e9bec7a241a61b0adc0582df9dc329b6593d087de3a323da997d860ce435b9766c8af58f3ec8df2851d624688eb0fefd8aec56e027311e7b6177cfba2214f154c56c9cfb10a79cc0d17b456ecb613e810c9dcae525b16d8dd8b62d855d92c4e6a13c08b1c646d79f74991ec0523bf78dd74674072e55e57f2617ad6c0fdf80b015b768cfafc345d9667b1351e42d57a27d2da91f)))))))
(br 103
(br 125
(br 106
(br 132
(pk 8 36 0x228c45e76cd6457b2e4e6ebdbab389ca251b69c740ef31245972875abcbfd2cf212378b07503aa2f34ecd14c340195cbf5eb14375a8a863a477a62f857018c5a71104a36fd2a91484495aa3807a113dd6cdbc1fe9239a6dedf97ce6e24bcc5327b3c156dd71b7c89bc0d125462297e097b313e2e1e2fd0c27b381eb66683a894be8464a2c14ae3bef09f4c76625d20ac256672217c9d164787569c94cb00c270ea8bb5075219183a8ec2b45b1332459cdc4a5717ec433731b46766999bd9376446276c25bc5c3a803513d)
(br 97
(pk 7 23 0xbabafd09d961d4849fa6623b606dbffb74edb136ec96fc2b3975651b23aad8b7f93b7b291116fc5bd2fabd9a5f8fc7b844b6c269af4116176c8642ecc2b4e9cd9a5f1fb2eea6575ed41d4c4715250ade7a6af3684bf45e454496c5332bb67debb2c9eb38fc298891b90b16036fc8a0ad38b)
(pk 9 28 0xcb37e2d946c6ce2f1249fa58882ad56f75de485161d4033dbd1af4be5dc2518524796ab211b37d1e6e947f4a363ea5edf50ad455afef40f13a75ad49ea30bb77ab2d56bd89c056a0b6fd7a8b80debb3d8d99e4f754752ed7c6598954c5275a80bcfa82f0e682b23a74fba6daeaf45d6f2282c059e0aab2bf799ab6299e91d5d59f64d92c83ab3255622dfa8de6fb2fdf48e7d3d5e94462be8b0ad856af2efba88ad28bb4c8e2a0ea2ebf53dd745bd45d6f52bb1e1d51ed3179888ab084a69a2f3c8beb89ee8766b50ac9211136ec83ac5c2ac4ba827fa1563c3aa8d4ac794142b8af7579893f5992fdead351b0bbc142a863101bf317b3ce562df89218f29b55e554772fe9cabeb7868f6fe85114c4beb5c78fb771118878cb623f58f2d71237593f484895d6ec2c7b4d8d9cb605e11450bc08b18dda2732458ac7b0d670eaeb96c84ecfae552bd41509279545ec321474b6baa2d1cfc1efd6fd960b6165)))
(br 111
(pk 9 33 0xef3b5b8a600c145569d23ed65bec2ad17ac5f8f26674963b51d7ac5d3b9c53165d5050367517093de4b95407096dfcd00d5f8fdd9b46dc9d5c8f1ccbc0c5f9d99a57c279fbb511ece3cdd2d8b2a363c9600dceb38787eb43b5d8e8b6cdaf11d672d3d07eaa089235f9692d3c3b0bacc9d9f966620ae77d93c599e9dedf1bed99cfa3843bed8b32a9643f1d98877743f8decd664b4e6eef52da8da1df67e57c8dc8667f92292ced1527a95093ee8c2bf2a8c9e5547bbc4909c76b552947de72c48bf9e24b134e7424d9cdfb4409a61cb47cace556780a948a24dd1efd3287d627e314f2556deb4e8b7ca65b95944fb39f669dcb3a7df331ba72bea94590232ad5e5c717fcfb232c4e37d255ecaecbc7956eb645e0727ab53c8f77ace7ad6c9657c74d368b12ed28ca5931fe45bcaf7)
(br 156
(pk 7 26 0x729a2c54a024b8b13ad59e44964d1e55bec91784aa31728ea310ea552d5aafd4622ec7dbdb2e9cac2c5252d0ea7625dbcc6023b066f752d51b3fc9f574275d52b45cb8cc48f59dee0951d2f7ce98baacf84044951972b797e7a3edd5964f59caa8e15)
(pk 9 31 0x210ea7294b859aeb856af13a722adc83fc375b5065a3bf10aea0da3c2fe8bc9d8f2479fdbcd95d49c73215a2d5f7d612988bc531654ae57b93c63671f6baf5b44957bdabb6d9095675b2ceca1a39e5b5ae98ed9939a9476685689d6f75cbecd289e83b4e5b206dab9debba0b77829a72cb3cab6cbedcecb05778ea10d5811e6ed3aaf1fb9c15877507505f302afb18595d4ec59d6d94075d9bb7ac2ab3b18eede65bdc657d96d29762c12a04e5b2c5b55d49ee716446cb3528498b03567329ce05f283aa101f301abe02f9ceca5c60aa95ee68aeaea6cc5e2ca2c2ff32f85623152b6a72cd1d8d339e7289b4f71da73db629d55814f7450e4360a878f75b632ac4a73f5c73a502857ece7cf15673bf05569e7750fedf4618f955b444efb39b9ca2a51c96abd6f59cf57e16fdad56f3dccdd98e976317c8fa0bf668ce8dd2a727da68cf8ac587fdb07ee717094d345088917e669fae22fb6eac48b1fd29be397b5943973aeb9e459d954ecc141ff2dd44e3ef6f383d675f0ec022e4e6d4533b7b651d9d9f279945fe75b09fce7a5a1fc756f47))))
(br 165
(br 123
(pk 8 26 0x658227ffe8912dfea12fde467f56f736e9751a9d7aca4cd06761bc97eed6aef10fa8bf17335f5de5312fbab30e2367cb7f562b78b65b4c1ffe18e15b9ff1b9ebd916af5114989ff9ebf5a866c5ffe1d9f3698714cbce6643ddd5cc5fbdcaa487bba71c17fc0586bdfab9d6af21ef3cf5316ad9a1186add9e4033998b877d84fff8d36ad154e47f98887d577759f224b726cb69b6b8bb5a62253bfd657bdc1262987311ecf7cf7db3e048e56c09f8ab48be79eedc89eb637fed17fe395a945757ad76048bcc55c6197c8bcdff39ebc0950c68251188549979324acdd32dbc8128f3fca269ad922f2fb5d9ef6f)
(br 119
(pk 9 29 0x861de2bfdcc05e7e110c169130c917f823165ab298abf17e96c59608d77d45989494bba62d49713563d624975e21accb5fb30dd98c5ac4dd0542c7e0ab7164a42512f2ce3a4ac7879ffe4e77d8d3e915568d2bdeaeccb7523b33b6257f0d636998f21b86beefcc61e311518dd6b56cf396e63e463da31bb087ff7597ca3950c9bc32bb322c5f6ef39cc6349ef5bb496ae5b99e3b8d1641ebacb7d86a93deb26f6f0fdb269ffabd76fb274c3c686a83de6ba5d625f9df5f39cbf3f0136a399c9bbb257e30c42a7b543540fc261ef5a98f59a3433fefbcd30eaff237e8d7de6b2caee73fdeab7244968d0cbed56f2be9e33f35f7da11808c9fced963fd41ed376673f7bb4efa9b8de58195e9602587798d30ad4b50f572dcb557f591a1effd4d3ef391a4b27d78367a37e58679152bd4b2f3d0c0f7930f4d965f5db64f52effdb2f27e191236a65bd7b4fa0f572ea79acbd59aa3fb30e232dfd60bf3f63ab7dbd49e118035db78aec3c68bef569915da11af646e1d6a1527b679dbe84292ba131adc8fc2507b6593796331b098caf9ec45f4f2dffdf6ed5b)
(br 163
(pk 5 26 0xda4b39baf6ed2297f9deb1ecdc8531ea2c38258db20f7d98baaf2cf1f93c2339ce4f7)
(br 99
(pk 5 20 0x176eb327308dd98365f2ba1052d6e4aab7abc5af77db1bfdb28d)
(br 110
(pk 5 17 0x13d6abdfac76ff766dcadcaae52fbd4ef8eebc2507dd63)
(br 117
(pk 6 14 0xabbb7abd6cc885129e5df7c4b5aa8977865da90e7943fc44edad58f2d5d615945eac45e6048a844af8e48b4215e717e576361048b74f1c854092b9ec4376c44ffb)
(br 97
(pk 5 8 0x147fee9eb5e18fff296aaa2fa19ffde2ff0e7dfb)
(br 108
(pk 4 8 0xaf457ad7e5d522ff957b399b4fb8b)
(br 183
(pk 6 29 0x84c5ce26fa64b6fddfbaf5865de432d2471aeccaa5102d7aecbb566d048a2be21aecfc3f3918e78ff42230939310a788b04c4862d361c9d420adff39225a11ad56f1cb3d77cacb)
(pk 9 30 0xf6e5629097e00c73ff884cd7d6597fd4cb5f95c04911dd78535bbeb10e3e6e985fd7dd8c55e31c225ba097d6046de3fd851719b5e77f086aade84ffd31de47aebc3128c25e23659b7247955759019b51769bfd0c1d70916bf3b266187922631a16af573add978ac2e55bd098a8a6d6992d68623fe1098db32c57af3527d88c6127fa8b1eefdd10b32ef83c267356f63d80eeb117ad9e92b0d113feab4f08c61b9318abb2cff30808d1b195b95d88126d30e575f832b18bb501296cb17e73ce212286739cc2ba84bf145156a0cecbe539d8f65a25eb1cbcc01d78cca2ec5fe7ff242f1922b3c05de31f555b2657078844cb2cf67f81e85e6213f7ace639015503c9659954e684bcdcab4022aed7fc019b586c7b2c9e21f518ce9774c3355696a7277c33bcc32115543c346eeabd25659558f212de57adde8618b87025df69dd2dede123f6bdde1f810369e015a5b8670c5091eef2187b2c048e56f61f945a231579af346e652fcc340196bbce6598469292f3c62af76fb15))))))))))
(br 175
(br 117
(pk 8 22 0x3e8a3854a156c8fcdf2a9695d4621146bf7d7d8e7fabec580e2c7df5057d95c7e3eafb320a02c51c63e47397ec6ab62317a6197168f7ddd2d88e7d63a4c06336a59bcc0484c478e437d38d9f98d8032ddf756c34751647392f6dcdf4a864aefb14d5652c2f2be1fdaa94b7a334e3f732740484d2df288a873a61db4e735f99fb376289858948529ba951c1273b1aec0965)
(br 119
(pk 8 30 0x7fc5d8bca348e0d97cd3bb39fd32d94041476324c388e7f16f3856ef345d46cd3983d7b75d16c57663f3b22d7e3af171a1dbb33ec6d78c5fba65700852d8c39399e155bb107b7e577d0565e70cbce5b52bec11851daa9a6cbd39a63f18e6da8f3f453ab0f5cf63d889fa46fb57bb31396de59b743cfd3eb14597cbf2a876b65bb2e7997d7055abec09c61979c13a95494dfefb2adf76a7dab8fcfa14d3bb177eaaf7389dfecf45dd39d768a14c5fe75b3fc3f425bd90fb76f5478a99f73c530532bec4ec7976f)
(br 95
(pk 7 32 0x38a150de4897e31577d5b82565e70573e6694c519951bce1e7a80da996ff16567d32f9b4511457f8c124e9c8afb22fe9462f382a8d9f7ad59fff618ad123b3eeda540969d01c54bf1cbcd3a3b6cb1c392acdbd30e7e0128fba2ee6f5c054e8c535bf3995d534e84602952fc453f05caec4da61a8bb7ea539e79ce1528dbcc352c74f7)
(br 97
(pk 7 27 0x2bcafb75d7b9f544e6e65668cf5fe1c67ad8771a7e2d825b22fa294afa7bb110cfb9e64b3744622f551abc252897ecd69b0f8aa6aeb9c763ff3a5a5e47b852bb0eb26ab14ca54a452fbefeace5b668c93f16ed51d3118e5b0c0fd0f4de6e87fb2e7ff21)
(pk 9 37 0x30e62892923d1ba73bce2a484c96602476190b3e15b2d67766bf799fe5d876ca7e479a71ad131e726d34c54854d79b794a395f12346992cb212f9b4045f6b9a0a7a54aa355bd4171c97c1b45d6f4a90aeb9f3c3ff485669f345ece478df33c1139d8ffe59e672699d1673f3b0fcc59abe1c87ec415cd52b0d868695bb15abecdf392887f9ec350eb01e99871d8e6e8cf3f33da6dcc7e892266b665f3b33b276ce654319e63fe39428e8a31a69f2eb8793fd2dbf4c3992cf8aeca13f95d5bc03246f32fc5116685365368943eff91e435aae9fe768d30d793e9ce91b40908032fd7834ca7e8e4bf2fa9567cf45c52c9578725b0508d96650eb7397e3f2451cdba46799491d25fb7808736aa690bcad3c99ac5ccfa152d169d994da092d4c39e637db5d1bcb939665466581d2c2a50557e529d9f8b3e91dd796f65213988eaf535875a12e9c3b3689f945997f97cb4bf1a2722a23e69b517d20a8121025545b3ee9aeb0508cca52a55ab3ea697e578c74d9cb51523c85e4728d7b811f3dfef3f4b3b2a1ba2fa4f76180ad401b9c856fd9)))))
(br 185
(pk 8 30 0xb7bd62995c4f23aae2ffa1289f9ac605e72ed1d7383ed44fefb2c8d3ea7a910d15da3d63d83ad389ce5a2e73ed3cda14f14be013fd2c9abd8d4a737f89f750256c1384ff4fb765af5dbc634f8d1ecb6efbb508b5d369deb345665723ddb77c6e7b5f59f76caec39d9493d8f30d61b2c54921621d827b795da3f4532290ca4f3da0127ad9758d31ff98f639e5d5a73176ec8b627650f64756a456882eef37d75a541413c6e3ca4b7c629bd61c877c1d5be36982ea5b55bd252b28b53ffebd6c7813a586d1152588a49eaf77d76c347b2caf42f714b9cc71b16006d74909fafb244ae8ebd47dada790a2d7555)
(br 117
(pk 0 0 0x0)
(br 82
(pk 0 0 0x0)
(br 100
(pk 6 22 0x2f76b7b74f4bb6a77c6546690aa696be5deb5eecf3991da72f4fcd2f30341eb38f6a3152cf1a69e761df6628b)
(pk 9 31 0x24d5e127db4f790956a9462012169d1579144571d7a0a6480ad3d175687ad48f2ea5a3a8d09fcfa87a25d7af6ebf78d3890bbcffeb6d3a34e74f31f672380ad29551e65a67a63dee436f5597ab3e7c0a9e65a67b8732cff3d6512612af505bdf4af6ef2968ccab5ceab67d871fe787bfa82d9f52bcb4e6d28a54172baad9e5ae65a87e45212d70eedb3d5774a2790a797782c04a4ae919e8a2b62dc6996cafb27dd43b2f6cebb7d98b3e59c03658bd1ec96fbaf61eebaa65be1b85d7badcc96fd376dfe51558243fc48fadab0f75675bb9cc49ecf2a9945410dd96c163dc9cf2041e81c142dd3de27c75e6ba975652adea34be69139979c5f329f8a49eb713b1e8eae8f6a32a90b225712aad9f0b5ceaf1fb3ee99501caa2a174b68db7996f556e767caaef91c7b73f580252b7529772caec79ef6f61c5d4fd3ccab38f48eef8f6552e894c51d7dc597a8d5bb4ccaed9a4fb8d2d70e652ebfe4f3d5ef6f301a192ce761d25451ee093fcb5f57d8f64f42279ef9662194c5eea37d90c84963f28b0f671cd1aaa16cbdbba5db1e3a348d4f25f7c21bac5e3))))))))
(br 157
(br 155
(br 123
(pk 9 29 0x678bc73ce2779c54c13314467f666ae8cebc31fd9bbf044a02664bf55bec09229372bb0e7371c9d2f8bf9c9e40d861647b08aeca0a05dd11624575dfb2e94c33fb85f5617ae87c09df418a6bb5e5d1280d55137c18b00b7417d7778020ecea34530cf9c7371d5e5bd31d7c144b0ddf012ab3cb627c5ad0c5d727812cf61caf16ecc8a71cb72c8b055de73615d6195c860a5145c3e0d8cf9c06d7a919e8f53ecde24a66be8b8678a394370a60b41a339694a8c15d9bbcbee77db3472a66749d33fbc724f7b9d9997dec52ac04e3a2e1aac39de35144ef667bd9b8a64cd7e15016622a766e525776cf72fcc34b4edb25e6c06bc700615199458a6673fbe17ef416dae3b2779ddb28b159bd471b80b1a390a79f5e2757cb323cdf36caa12808ecb4a596a375453678c462befb2ba1bb3793a628babce4cba67bccc8aa6e095decb298bd234f541f698a7cecf27987051233d17cf96437399224f52036f)
(br 95
(pk 9 27 0xaaf5ce9db370576453df1f93cab1285f86c50f39c2a9bcc7e8d9cacb479cfdecf02f26f9a2a158cdb2c6c4c662a377b3d1da25f1debe6d499d8a451df9a8e658145e02a574c43cc0d922cc1e3ac59f28be8f2eb3372dfb07e54c54f3af334555f61d0abecc4ca9be901eef5595d8691a2e3f1aed13151a390af5759e59a742b698348babdcfd702f8dfbc9b98278efb324819548f728aa0d3058b0ea89822f63d9e2cd3c840b612117abd5cc48eeba742b8d19abf278bd19c11fb3cd240ebaa2cd96c1052fb922da328c0948655cf3d64088efa95703f3f0957a265f2814232bdd02b0b2c5eca609a356ba2ffb32c15db137ba04b10ae1175d171a3d56b205f32f91c5ecd237ae251d5577dec8eaab94e7804b362ee33cb735b27da789eae69f5c230b025193bc338ceeba0b32beca6779482cd16205d64bae505aac827caa6425f572ac57a37298892e365565b441e0e832d1cf10b2cdf02d5d3cef5d33e341e72e899ec4b7a9025d7c211e32efae94f9c7c37c3dde35c1f26f0dc574f6985a3ee58d07d88cf12f5c2af7)
(br 131
(pk 7 20 0x33c7d5c04b4b6fb99a85120ff283eab228cdf7017281b82779d804a6678bd872d698cd9bd0dc5b3b39858e52f48885820ad306de6eba7840f034700a250440b4f39ad22988bcd33a35c72331d814a6e57b81582aa2b829a8ae09)
(pk 9 36 0x1ce657da38468493d8257c62ff78fd9e1948c494be158d767e3471df63f3e703cb5c67bbd6e59df2f23c91b1053e7d933ddf6d03ddc7c47d305af9eaf3695da6831faac17944e8fbbf4c80f1db12b3cedf7c11728d76ce33136a745e3ea23bf4ca28b46201994aeaf22bec121df81b0ca36ae5229b941ecbc7831e51feb88463521ed3ba4e834011a32e4bebd154d7e9e77659b368b6b8a9b64045f1914c4f6673ccbe1a0459f3a289ae73a3ce7051ff79ce5e17f28a3747c8a33b7996572782b4d06ba2b834ee0ff5dee72a8cb976d064514caa3ae3e45b79ee7677d74764733699350c6d8763c2c7eab3b9222f2efda758a41575d1b04c7c24efb7c52ba06b925b60a75a74d40ae71dab9ced9b642b9db9d4caac1e0a05badb22bde97c0d94945565b7db059ed94254fb1e7755146ae0a025e48f780a3f67b1e1a97aaa75b0439a337c55ab6c9dcab053b94b64bebd5773f6c52002161bcbf245745e5b0958fef82c097db0eaae73baaca6e51ee4897e46ec3de0bcb3bced8fd872f91f9cef8fddbcd306f40b4dee360aa6ec6630a356cb10a4fc5366baa478aa7570e086217b60cab8aeb62447fca14f64a3cc85e576b21605fdb2e9))))
(br 125
(pk 9 32 0x1dee8552f80b7e6ddbfaaad5e4f0561d5d89cb3238a377f0188e01ae8a6b65d1518bd55e478b02ac7e98597482b961590c843316fa5a61df48e5df48d8673020ac5419b0c5a38c351893b6ae17f346a99a86c4aa0a7df23adaac227e836c2bb37c91558a655b718dd699cc860a253347679a47d24e55248e8bcb348eec21f1c9cda6452d846c782c044ecf0add2bd79747365e9dbc45b10949eb7b4d764313a113c4e0a06bd451d33a5d17c66470082e2cefa190b1229175e29946b6022af6f15eec26f169e3110c5aed56db0a6579d04f74925591fd597ce7a01562772dc115d5ba318fd18de97d8f19a4762558b116af48b76f61b2c861f213f1891caa275d558a35b0a5db79dc861587c85961e63cc51659812b791d560a150d595b223fd0ac86421fe51556c22bd346c80cb338e92a2c53d251027bec3034ee28d89d8b6ca010dabde6ecb7d728ecd89553aef8a9ee1f21856d36d63)
(br 126
(pk 5 13 0x61c76a3234e453664daebadef733d0de0aa31cade3fe57a816a7c145363bad9)
(pk 9 36 0x5d0b7de522b8bc7c539e73e5881852742a4eb709d3cabbb13fd4f45b0f1dd94d2b4612358554d38b32e90ac848652eb86da48454d82d363ceb9ce2ecb297793ac416097be15fa5dcaff51ae1f330cda62cd319cef570d75d9856fdea3cf07db618a3574e6d3ea96de9e9a51a0a9e754332993c497666d82a8d6c3badb6814ccf482a8c3e4f45bd6de05290f7aa2af70b625a59e05a78efd20b8b13f378d75b8a6e76fdeaab0d3ef8d22becc56edfb9deaaba334f7c29a928aee307a3e73419b58a6507b0cb51df4ba7ecd146518aeefad5ef540a9ef723516bd2d2193d9eeb9987bce470a8fd9afa72d91961e62b161e06ab16495cd1b69a12c78c59e3142b163f66478e5f22e376179a3982f7f51893848e0dd6239d9095591e393dca36e72ae1bdb29d2fb1ec21913bb8df60e1d1bf8b5988ba328fea4fb7ec114cdf28df404535ba3aad488e558add8bea7d564708ca2020b612b865761b592b777290d8c48e3f05189c75ba961d06c5382297732eed943eb2b2634a30583c29b2ade918c6d02387ae14d942f7bbe8727babc68ff2817a3b4c2bc69a58bd62c86eb81f9913af48d31c7825c657dd2d6cf296caaef8f5de09))))
(br 97
(br 119
(br 125
(pk 8 24 0xb7add46cf622f272bbe1ff52f5ca12a0d128b3bf46c45177cc55116e5123a9df310fa192569bcab9ea7af28841e3a98643623157529e7ec436ffa14cdffd652948699c2b9fad8c5caa35d67753396c23611abb68377c2886eb5b203244ae9d618afa630355c4512e52eba6713789f1e6223a84f6f14788ad43d9e34c142539abf157acf2b97fe59641bcfa852e229bc6ab3772b3d1242ee45b1ba698a60a05f21d41e474756f34c3a89afb5b15699dea5bc4ff51613b14f)
(pk 9 30 0x52815ea3563ddc7e40c0ddb963ca4537dd223e5c59162659fea57290990ca94355f6118d56ac7a13d58686ecca229272d4cffac46222fc945f478b144efa623a1f999e273b98588281f747cfa3f6782c69a61ff20673ce3945857a9d518fc138ffd05651dc45bba3709fc94794db30c48fbcab5b71671a527d964e5298fbe429d56501fcadca251d215abe8b28df2ede0f6b7657da3a1f09febaa0a5bee90d796e3518e7ad85b7d89ceda11f30a01c4d2260722dbe7dfd17fe53ddf1e50d96b718a2982ddbb53cbbfea659a8c59287a110b4ca271d88f9851cf69abcc5f3ca1370f5d6dc8d5d545ca4d345dd56fd461f194f18a84421e8dda9bbfec28f979b8a2c455e8bb72c0da6c91821eee4df6f1f619d3729dca42658183d971202f537d30d4877c5e511377049e60fdb12cdc27c5d8925ef82b4c4f5be22558b3b6cf5b1d45add2babd9bc04328d2e8288ec0eacae8d09e1684b5210588c5a322fd297b129a6aff2773be091f09338fa95a6838d69103cdf6f3c88513df292d84b7a3eee9225301657a5cf0daa3fe6052b9ccb64248a34fcdb02f294a4fcb1b5419ce6413e6582c0ecf6e4b553ac5336d883a87c17bc1f65a67))
(br 111
(br 175
(pk 8 21 0xf52e8aba678b2d989fbaa65982c5334c72f562cf6cabcd4d151b1669a88f7cc956f55bd9e7e430649edc1ae5852d47f9bc3f11705ed9442ff6c3ac8a3f4038d4c4cb16cf63cf5c566f129a98a6ab51b72c7a354ce5edd5798a72d945d9f9a155825316c7f3b6bb17ecc5993dc637a6a6476cb690c7b88766fea45d4439ab3d6bc6264e78a7f3cf73251aa36fd4ba669dd39255a90a07b3cf7f218d3edfa942f0a8bb2886f2396cb3f447dbd56b82d15d65106d17b7fd0fc2f29533b9cc62c290a63961fb2e1)
(pk 8 25 0x15e9eef156f4df6659bd4af55a91d2a84f1af72abec86fe4c5562b9f8ccdad1fa1f9ee8e82da8667d93948a6b722d795e0cd3d5439b55b114c5f73c63c39fa631b16590b25b22d3db913dbc7d2ce58b5310536c8e2f2b83ca4538b2d89d1aee2338ab170dca5ef9eb460f313c93922ab53efb7dba30dbc533b954c4af5b689b79c2998a8db23f45a35f5945a8ffbe0a7736d3ac5377b9cea8f7193bf8405efdd2d52bad8f23879222904b041ca7814a4b649114ddb027ed87739dc48e5825054e96cefe0befbceac6866a90d738cc858b202fb6091fbe7542b0f6a52b2aa8ea93c0b7404ae6529efa07659b68d31067430cb9645a795df662b30a58b559743c592451aef73a74b6abb9a67))
(br 116
(br 143
(pk 8 26 0x2c8492738e6d94cbbb7ed1299a53ed54b7e104ef20f3bb0fabdcfb822da332c913edaa35e4233b9eac40bc3ca3df53291f6d641d21864a416dfbbd4a71ceea36106bfdf54bf1fb3cf75716b2d84c4e4cf18922ef6e4aa2733fee58e4fb6f36ca63dc7bb32b7a3781e4ec9bcc7e04b3795162d58a125f1faf516f35bc8acba64d2455a99fa16776111b39624230a5b045b5ef96ca204a189db22fc17cd32525a49809426062d93f298484ae5b2979cf15de4bf68d28092dfd84ea64e47b91589cb162ddbc16d3a9bdd575d1251b0551579688dfca5bc0c5bb7908e4f77733cf774577a82c2cd59f74c9e6e949b2b64696c461646400c8e5fd294cb10b20b12582fa02c35594b2d16b373128d5921a51a24869c854f)
(br 131
(pk 8 28 0xc7e1b78153cc3992442d77b89eae13d2985089a72b1778bf29982e74de44a94531383cc10b17fca57ab17e2fca6ee6d16afcf7245e6166db4c9bc32ef5a9ce1139f3c4fc1092cfa513ca617b9d6bd739c4a60c0ef275ccde1794e76244bbd339942de1795165bf42bd33b04145ec35a9896fe516d784fb7f5ca50db5313994b7f99dfec61879b68b2114cc5a994b7e5a89799caf7390b699dd71f7e7e9959ed4cf755)
(br 155
(pk 9 29 0x57bb0a7816aeb455af24416a5054f164ae1d45ff612670f2360adcaeb8b3c812b3294aa4d03c861d59a49a8c6ffdad81e79553bf93103c3559265989a488bd3a8b5103ddc32d30aa14554f244ae430cb0c3a96f429bc2f21470320f49f37c0dc84093bb0d5548c98143d5416a64912b908434356d90b50fcb6c5281e16b44d2ccab6da2da64de5516ddc5504b6b865878f09e1248d89e143558f02d2b3d68645e05a6f16f2f47024fda78b2488662e7d8242f26832a4ef122940f0374b6fb0bc64a608f560a63e9555b5d818aa0a322aacda6afcb1d516c8baab0ad3362ccd299d50a0cedae79d9ba3342c0be5b2a5d64246e9f80b458feeb35853ac53426d91ed4ab17922f2c784630ddb530d295ccd7991c2949747f267e50252982f78efe0945125a4f02ddf28f37856980aa51cd35b346bc5ff916d5cf212abc7e06ed9244a53a8b2165b058f14d9fcbce4581456f24dcf286c1755d75d52bec0b4f77b1)
(pk 7 25 0xbdb5699eeefb7e271c90dc28f7c374b4a59e30ad8eea32066527b7acdc3dd6f2ddd19969debc276d9756f59babca649cfaa27bb0b4cda209f396194f297405dd276267adfce71b4372c9ca8fe43bd590b031ec5b4de5d4f228e5f272f536865defb3145cdb59bbb64dd9ae71d512cb))))
(pk 9 42 0x13f4c6b9df34cd383056cbcdc1b2756c333a78aaf5eb0b36d56f7dd320eaee39b26e98ad3e513c3dc9db95edd625d5f9cada27a9f277da671dc963d4aaa2f608f742c3b0c9eab7da0c5b626d9dd84595b8e56ff2e51f97cda3da2514f2a25d5ae765bb647024ba05efbd55e6db32298ef7b96c849131239b67702d039dc84ae62af77aad4a5f39af59a613f0783dd16eaf45376db3541f8640e8e62fd3eb24b7fbb53c83cc45b6189e24ee6d91c28c72c7351224ab16314fa6409feaadf60f4490d32394e93c392994f2fbed56fa3f19f7d968b2c9db22d8aeb5361d3a5a64b155e393ef91af2916fb9e18a5def9b338e84da8928ae27d0dc092ccdb13b95511324ee14514c62e990db4e9de9900c04ad8ee725af923ec91677b7c742d053627c15825d5a89a47bd8534204aab96af1927379b955e80715e94e76d8b7d824165df2ef3597b8bb6a0aef7dbb73a054fa6714cd33b28598d))))
(br 132
(br 163
(br 123
(pk 8 24 0xf384cc0197e0b4c9e77e919e4e6c383cbe354533e59e1f61cbedf86745c532272fd46cf33f23e5170b0ac5f4576c5ff30ea1d95e19e78266ee1177a76e5d6d75f97a0b8b8be14cfc385ef2cf2fb9dbd9b74df0cbb6dfa8d1a06bbc84ae274497e7952c10ac3aaa8e615f770af97e42ed9158767f7c0f5d68bcd6eea8568b975a7df2ec9584845fdbd76058061d4e428c1e3370b39b4d5e5251470cda41d985e9a675f5d87c056e275a05a99d6a53)
(pk 8 25 0x18f11c5334612ade73714904a14be57def914cfe7bc6696fd3a4c8d75e80a75b4c3db1853ca3088a983dcac7c68190b11b21ad64ee6d6a6623147779be039e469873c52407cc72a99a327baabd165bf3139635e6cf3c81074c13973f445f94c7c7217cec5f77e99c77d7d1709c2ddf844976ce5a39da649dc88030fd440cf23076161df79dc3b2c94cf28283374548d99b99816bd5f8663b2fadc4ebb666e5651c5da679aa2fc7f5e1d98f0cd89461108c256fc63e4a34f2d42803a642299e89474cbd3ca99ebc492d056d309be575180adca67d148da6bb2898abcdbe60eedcbf37ca65e8bf9d1991da68b8076b875b8d82bcca36fd21cb48fcdab7578b2159ddcab791cd99cd9e04ec89372a24e6d9532b507b4c75))
(pk 9 35 0x5a95d6ebb0106a8c7eb77d006bb6cf5ce39b42b5e29b2c320aef7ad326db058f2d691087948c95ec150be433ac79cd960fe9d3227a92757e891ed74f45327a720ec7224a8d87790f77da65f8fca4dba4513c80d0a3d7152f9e9a484422ad30061fe49b69902b740525299d5d95c5323bbcdb3b8febc5bee8acf3b25a4e07c7acb0c966c7a24a2ef7a83c14422a15b4b4cdba662c0918f214f8d28d6a22ebd8f77c5e5d24472c36a73420f879974cade02d0f932f72298d36c8d05ab997de22f2f4a247ac1a670af4ce5901ee99ce992745b100907ca6df82d465765b056ec7809fac3a998b11a15f54cdbc4507e2c3ca673c0a4e63c46ca2cfbb6a6f50128d6231d932fb30538b3151b72c163c540fba63d1a62155bbece8aeecd6817fd52220da99c5f0a5f81eae61cfba7d8d299d1c5f91ca6bb27588ff918ae9c916af11e992290cf5129f634523bf217c2aed167223ec9a21c9f69947325886316528d3b76a5a457922c5f5dfa55396093ac922c8631a6491289d88f848db7db87e22a35e6bcc2299159a51313b45e3c5add2ec598d33e9e501f45d76dae3908da66215f2b3cb63486895d77c7a0f7663db64daa6475))
(br 162
(br 163
(pk 8 21 0x14c8be7a1aa06b1e2717b4c9b48eba84935cfb95d6e6d1d41d5378fb3366e3c8da30b0167ad95191e99c3dcf51d79390cd7a6a5339bf2a94c919fbe35396d70b6c8b3a40ea2b8478406efcd4cb22730e69476a99dbdaed90b36d5eae7b8a4beca5ed8746db5db28ce6d7906d7a6f8654cd338f8ae352d1ec495eb64a66def33f1db1f45db25328e271a89436abedbf1a85a348f0c81a1269435d22ab6c332f07d89be5ee8c61baa4d2590593dd6938beccaee685)
(pk 9 33 0x1eaac911ae1efa5ca99cac8fcb72ca43d576a6075075abbaaf5acbe8b25338af01a1d50dd72ae64a6775fec112fd68f840d6efcc0d16cb0f2ac365dd90f51d54b7523bae8b5e9f9df2ea3ab65962caf5160dbae66d4c16f9458fbdc8315dee1d546ba6a15cdf45a8d035d6889660dbbe0f64dd73d3358acdcb51a0cbaddb031f9561b177750fefcbaa8d91d6db0849d4d1c3ab1e37f9b744769237c313d7da942b470d575c6b16578c4f7c88e532eb2f64d4d743aa0e7477eeb4ce21bdc313d15a65081f35347334f46a85760f9f989c984cba675196bd47e659d9597d69e909d75f4cec2f50ea0a181d339751d53a3d1aa1078360b56d3123089bdd665f41e7d9d093f67d0b14c42d36d98d32890f548171a23508e4c4b210d327e4e5794ceba0b0d52bf3d7502bd49c276d91b466cc111f1263a8b7e884b21f9a88764f707fc8df3315e3e2cc75a5163d5336f))
(br 167
(br 165
(pk 6 22 0x176ecda63928b0348d6f0a81f64aec7b46e0aa2a4a08c86a4ab754233796a651af3dd4c96a4882b7684b1e2f095a9b11288243f352d5e4f4351594ce8f31)
(br 87
(pk 8 28 0x86bd9e70f6a0684a1a8508d6f13aec2fc2fec05bdd4ceae26816954604872b7815eeaf76caf1296fcf7db347c613d45df6e48d409528a67b3c83ec2357dd33aeeea730f7f2b7a339b544e75695db2eae6c399a723b0e62ecf3354de8f3628f6cf1cf543e7e0f96e1f1ebdc7eb5df87bd4d6c523b75e6d5b57d83d4abb1c8f6ebade5339a8538e8f4afc2f53d49da9a133429bedeadf8b7d07c4567e92df75095862de3e351cb35e6ba954cf5bcff081fcf199ee8e944565a96f84e6b65bc6a1405b7815eebab3c1fd4c46fe827af766d4cb6393dc2b1a8065d43e398bbae0f8a876090c31bc7d750ab4d338257a36af5d415d2d38be5)
(pk 9 35 0x1d99ea5284e9cb0ea55bf4c14b7ca7ae1b51784a00a25962f2fdea06b1472fb4c9f50c5bb79d85f25d272a1394af3b799542a9d095f456299d25b2710ec8ae8b9141b125875bdb26992855a39e625bc76152d74d3396a025093aaf29446c05549ba4ad344b6503aadeafba42a63df1edd706374cf56f51a6bddce394415396994cf6f68be989154cc580bd6cee1648aa853299ba97d1681d136ab70e68d847e692f852ea0975c8b1555bd4f3f40afa658587d3a76a0f051784a5f11f160a74cf9679085ed34ceeb9a54ce090a674e9fa9e473b25be505fe987eb68bb2c1525d2c124ca4c910c0b5b79a2ec39482dd4d22a69824154215bae624e3d8b537ee529b59244a67ef8a484af51f9cbf7490926048560262c7b3bcd16f3f67bbe532cc97e85097989cfd8f1d8afede79593ba2e5daf1cbe3b0792504f2b1133caa8a40ed92945a99ede5799822d4cc43b458948b49917ecce52d8289d888ccc56f9d22feeea336bfae57b3c547b1cbc8f88b422711685df36417958a5522f3c8b391f1a812d2014fed56cc427f2691adbc7b8e8af2f1e6d49176c7612b3c2b17b2cfbd72885401b4938b6ee6261e99cf4f7)))
(pk 9 33 0x16b85d752dda990e5bb1f8eb112aa2c245ead91df2a3bb3395896e592be99cb795d4aca7ae08772a8f7751d41db16582acb2b2c7a2cae089a6bc7ae912a4ac3b64574575ca663a61c1b65e79090a73e508ec5e608b5363ddf0f9559e7210c3947244dacfe5344592ef9cbb21f025d71ec8f3988b75bb1a6afcf650ca698be54754916a6472d12a993f51ed08398b55822d4d99398f71a1565ea41e46a8b44e6122eb8cd7aa523da20bcba68b5325d63a45045b36f2ea2d509178daf23ca5a998b454c8ea579a51707e9659497512b454afb5a83fea67c259bcbe3f473683f6fe53ee341407a11d4b782469e505368757bbae3d857b536882b2fb6fb5ab1e420f0ea64f2b110f9eed31516a3abd54aa35d94b04b307a24f7692ea4fdf3943ac5ad03e5d54ab5057ab37a391db797cda8be50ea4995e1d6348ebdfcfd00dd1dd763c0d0577c47150bcbd19ff56a47e52be59b6d4c47c11dd94154c9caaa55d339f588634cade4e16fccdd5a997e6513824278d299d1aa64e47d4591d57caefec842637546ce8738d1d4fc248e53a1d7c9caf71598a7a5b))))))))
(br 157
(br 159
(br 175
(br 94
(pk 6 31 0x6462c5467f48b04abc8e452d9dca423213642c326f82a05d75bcb415024230c9724202fe0afa8b428ecf735ff94e3539e344739)
(br 174
(pk 8 32 0xb2067bb37812cc84a0b8fcb66b13ff8167621c7cc52ad389a12a6cbe0b82cda425ad1bd2ac5871fd174c94cad914a679cdb117fe11f9ec7bc833b33ebc35a6c7e8e72d307cd666532091ac86b41f61c6b9b36c7240c665b2290ede538c4b6476e58a679399e8f532558a8c62c06e7f34913556cb488833a2c8f0d5206c0cb695a302ac4e45b6487c8b522386f4809749fdd7218c73edc8687d8f05b459652c3969db35b1eeb87d8723ca49d2ad97b863ff1bf4081c6f3f87d6f43bbcd6392dffa1bc1729d2a3f6fcf70a71a046a348f8728e9b2afe85)
(br 184
(pk 7 27 0x2ab731a6792b79b67bff8e463871febcd24df4a8368dfa63c1b3b0245fffd2bf51a0b9df0c230cbbcfaef1f0b6ef45ffa921c37d47fe525b779fd2a249eed94681234d4191adbe1451ff94e93eab0f80bbd6fbf)
(pk 9 30 0x1be04d5ea7980a447fb763c23dbb640e9ea13cdb4fd2db8948d73cd124589f634f7042df0ba35f7290cb72392ac7d96270c745eab78a522ef064e4b6cc810168f88727a89c720bd5bf804a8fd6dc02b77dd1aef3511c8bf54482ba648b7df4adce7dc94c9c9db9b024b68d138d5bfd906347ea40cb6397ddcee21f3b1be136890321afbaf6dc96c720bbdc8d0aa6ca586ab5bc4e42434237a9227b8f50aa6ca43281c59ebde9d6392993629a371e04f6e7b87fd51a48b8bbd8f6b1acc54cb72488376ec3d26f8c514d37f1236f5587f6d1cade15a0d75abd3a8923c9c63d709cb6eb90d68d39e8e5bc1211d88c73c558f19e2a35dbf44621ce8b1fb2688fbbaec5a36edf83606f2c1118adcacb1175d820da0cdf3f824869ef1604efe93e07446d22123a42a1299e15153459aef6d9044f7b73130c15bf63e9f054c55a65ba204b2fd431ff722e9953e0ae8b11995686ebabcb4d3889e6b796abc12059d14cb1d309d1c11bcf23b59a56f882a55c58f9e6d2dfa74d6271c87e34cf69a8c72d96181ba99689ee5bad946c32753f7fc4698b47e9224d))))
(br 91
(pk 0 0 0x0)
(br 83
(pk 0 0 0x0)
(br 93
(pk 2 2 0x237fd6f)
(br 131
(pk 1 0 0x69)
(br 87
(pk 2 2 0x4ffe39)
(br 105
(pk 7 34 0x6907efed963c1fbbf43d19a8900e47a2ca4b61ece845d27b8548694454c0187d16479596031987843f16cc3f4dc19dedc721144560d56db977a64d7fe02849fa53fec1659090efb2794f1226851a8bbd2229b0e4dcc6d7a7338e62ae4f4090f9fcbe7ba0c76427736ffa46354eb654d7aca745c9c331e9c926af)
(br 84
(pk 0 0 0x0)
(br 94
(pk 6 20 0x12527f2d89d3a9b0af981d7d9d9a755ebe7a0f14bb9ef4c9f7640158a8c66affa9da650c5f439affc77cf014d604ffb6bd46a39)
(br 106
(br 112
(pk 0 0 0x0)
(br 125
(br 123
(pk 8 27 0x8b627d3d4c99481ac3fa5aa4393edc9185a330db311616f67782cf75f3ccbe727a86db1ef5d622c17cc8682dbfc35796d74fe2b0af4dedc543305c88b7f505bbd8f644b677afee405a32971c29ef699d3bcbdbbf0c9c7d3f89cb6ab7ddb82c3b333075884e9b76615b01a2ca9b7e22c2bb7767df1c89d48cc5ecfe87cb6667ec6642cb34822ccaad064561b2d7b11b2984dfdecdea91b13ec591672246bd7c79fd37cc329af65b36c5bfb864fb56330cf7e4280c3133291390abdc409f5f62a244666223136455fc784ef34393ab70cbed164521c2a29a79de61e6c9efb05808cc5fb11c98715228bfdf2374ec5851de1596ccc87cf24bd6dca485560b63c76cf279eabe5f91e197795c876e4637b189094b6c62cf766c890e6de6bbe4dce38e4661f43)
(pk 8 33 0xef16518418ac5b1219368a425b1ca4a22937ef9e6db6e459870a424938e6d85bf98a6c515b1121290481cf9bec589d8f2dce8a57da63b1a9db31b7f5198b04fdbb1128915e6e0c7cedcfc5fdc9df5c9df6d8af9115f9c31b73f9b66767de125473a0aa6e1225cbf9a876cfedd91739b65ae7d609f79bb26e7558a614df5ce6dadf106a2aef558a66d94c0e1aa6f4c5ead89281c5361a6c63c428fee39932441b0a915de5f771b6353b34e2f489b5f1a8542b63cdaf718908f85b16b8d5dec3a4551a2f48b68f0240fef93af72ccecc364dd25699087d8f21a371f4122b33))
(pk 3 2 0xb62b161f)))
(pk 0 0 0x0)))))))))))
(br 106
(br 155
(br 123
(br 105
(pk 8 25 0x13705c651f45aeb4d9bc637c49e119f725e0a374cd6c912af4dde0263d2e2fdd59b937bb8a982f55ae9997f48ba5b09926f9775d878867826960852ad3c15b087cbf866e62c5f97d1648c4916fff600f7b32d9814532bb4922fb853050b20677e160ae81624ffce41c1f0a4f3f0a32e45bd058fc862f0991451ec0c51ef144082b5d55255e451f80a2ccc339d17ec4586ab8eff6277ef88572f6530b0d3ccbbc727548339dd20ae248b7f60a1c1f39)
(br 111
(pk 8 20 0x3cd7cdb2a8eddb66b72becc8a2ca6668c7be66e29aac32193b92fe2998a3df0fd8ad6334d9f79ac9eef8a65bcf1374516e99314b45446bed370b6aee719aa2142ffb14fcc0a79fdf6c8b66a1d80c450225efdad88f7da2d74b6cdc266b6664569de533ef37a34cce2ef2d94fbbcfc6b8edaebc2653227a5fb65a21fbe3b39fbcff8507337eccdcde46ecdbd2cdd3abd22ded7c6b02784cf3ce72de23bd3b9a5b8714cfb3378fe27dea304e99798d7275ace1c97cd3bfaa77f3b885346e788fc55b3bd9e438679a8d35d7f6639fbc66d32314de7580d78e77c7e5e00c2667c6b88555e8b39)
(pk 9 29 0x310a21b8297f12a25acb3bd818928927bed86298f1caaaf3fb05748a43c78fbf307c7e7bb590180937199799e179ac56617b8063b3c7a3c15d0d15a26744483aecea927669d5f0c9665125f1aefb0bd1674148d5a192b57e4e8079a2d0ce74019457a35c261f2fcf3892f53abe0fbdce76b1af3cbba62d798cddfcdbd9a25f17c7cf7738be26720cfbc5eef777dd967f4b82d1748c81b08bccd524bdd233b72b344b05897dab5e2ef99c8a574625e5aaf22f7c056c362c2662987d1232288331362050af355e053962e442b8ae16f4ee5eb2652e2b8cf3c67b28990bf0cb45a530b457f64eb04a62e2cee85e05ba5702aef3b2c72b37af1915114c4c1a3358a2efb198a6bd84c06ad5f02fdc9490d2fb0575cd533712061885645622664de3777d66e57856c11f7dec533010bf9aa2fb66bdf317e24b46069e0ffd95efbba527f0160e68dc85666e73fb04928717d171981ac32a856c0d8239d19d893761955818f7c10ac040909968518b29855c530673a2b978a613c7853cb8d8b3cda66794956c20b9e7cec54c9de74c9934ee93a0eaeb14c870620bf377c47b5b167453006bac264a581a371debcefdd3cd14bc6b5a2a5b)))
(br 131
(pk 9 32 0x16b989db57057d87599e739ddaf3dddac2b72ce80a3e78e57d9b8f371f00c29c58d796718b93b0dc267d82e68a30639c602c7dee45a6e76d7d8702457024f7094a23dc728b66afb8f5ccd0acefe72797dc4739122c04850431f0a6562057b9545aebaf4ce25ee2ca2661f97cc65ec8843595ac45f1b69f7d7198125b1cec8da8a02d6cbee235dec048a119c4a3fe644a6ecb02e6814e516015fdabdad3a86f8ce6438a6021131e99c373c9102466b4d30f9d8d46d21c79852786614df60bc560b9d6db2ab18ab67e5ff113c5316f11ae799e2d0a62dcbb67147ecf21cc49e53e19c1e2154c5c6c8f160972c38def613029c63721c2ffb3127e693a8a0eff79705803aaec2fb2f16a2f2ecd27ad92e6a79b992970a61048fbad9540b976594d9462b284dee76c5590e8ce08b0f3a5a0d50a83e25c8035e9159a7b8fc33c5645e65709b0ce425d956df643922ab2788f0a3b937816196657af25c6bfb5f00555370cc47b24da57a0660e6b94b5171577261a0dc5e911616b94df6651f178b53cd6489723b33fae3547)
(br 111
(br 91
(pk 9 25 0xbf41828d59eab5bd96b41fad19b287f864ba3735c8ddb3103ea9b67326679c76197b624a67df41cc4f9881507032b4df57245966260fd994d465cd0ae280b395bc33f357b346bf118a353309baa6ef5b03beab2e7737c760b2798878653c7418155599bb9c8bf1154ed8aa70cbf09965854b74c8a62c027beb7abc651d8fc4941cbf7390eef5a625b7f0834f14d595d8273f6c16310afb3360f1b9db5b62836152e466da20eb620eae41c2935452295b653102328d8a0e0da9056e46a6199a1b067425b91c8cb264783d0315dfc6cb2972ef55808a8727fc11b58c661ce28da1eef26f17ca0361efb024b4cc9db6de25fb143507b2c145ee56519765067d808a95c5b5bc550ae50a922160105dc5379c41be7067f67602e142f2bb297fde71ab00864bf6281a8dddf071e665b297eef55a2e1e57095c4b542ffb1cc594c3332c5312e6a1554576d067dff302e118e08972bc948afe1fd3c169925d822d94c5e573105fb20cccdd7e37d5c288c1c55298152e2986df7166b5f)
(br 61
(br 163
(pk 8 21 0xa2133357650347e2d9773b596116aa8aecd0a41e0808b5fc29af8da128536696b991bd17c4d9be0e61015ef07289879436f2b292f4c907ba41c09d5665cecd1af9117ccafe603754116649ee741a37299cd3b0da6677e992f9cafe261e1f72985a8c8381293f85eca4fe217c3b2f9702584c7c6f6b20b27baa2a850cf880dd18102f0429b28b97ffb032157452581a2ee50378f7138b293df683148294c97c1064081b7f072175935)
(br 190
(pk 8 23 0x9132a0f2e0b0510e32bd20fdea65d502d587ed6324cc53f7a5ef782cb379753271ab61a1abf8cf657b9c79c7bb9cb42fbd0af7c4eb95df2e5328a3f5e86a8384d060b025cec8b0d335acecefbec6a2f4b9df9d31fdee52cdc2af8f75192247af61d9f92ec6c55e739c147fde77c774c975f6c7a995f28cfb6bab02b9bca035ca552fe0c6e31b5590e05e7388449e67b59de6a61c9defaf995b305e5ac7f6521da1c550a15711ff947f0d464270739)
(pk 9 24 0x38854007df31594b48aa64c7f2abce571438d79e358d71b6f6510b5c4d8719865f386e3f388cf3cbe0ab3d4cf7c3336a0e5f77d1be340c8367a1ba0e60a2ce8ab7daa915d532baa68317f37af4839fb9f739a179ac04abfb3297caec1729eefe035ccf89c60eef8536510eb57340b32b592e6ad98a441d7c8a1723dca2f010f1dfc0b821539582870aa17ec9ddc9c81483aacfe5721ce5d5365b7205624194c152d7307ec058dd94973f96f2f783554994246616a0ec13542587713f8ef3fe52138d96e70b50341dcac8b8f6ce4a2656488a27d18d4fe29a0e9ba2ec38bfdb71532e7629c9be1336b1104b1b99ea222b951b97df6c47345b82622d6765e854a640a156d629173477d55accdf371459a5f5a41e0906a65494c9df6d13335df79915b32374eb249d2756a0de6130061539166ebd2dcde622b30e4b5c3b833368c83e29d3299b0d)))
(br 97
(pk 8 17 0x10760829095562a0c9f076085435f79a122639be6e20f09050068b0eb648e3bb6c3a1d6c951a2ce4bc5f8dccd459828f274e49d6ccef07a8d86621708916139d06933b0c583f940d5391be15ca298730723720ec7343dd8f9b91e55251bacd0310efb078e4020afb1925e668df8872c341c1f6f0d64285372f79e7839a4799a5efb46eb7992ca1b332f7dcaea9ceabe2d60c87eca4bb68cbe60cd94a60241f28aa156f144bcd6a3192d46ec3ac0d82e56cf1195ee19232464ce0e2b9eec2ed83d7c1971e75b)
(br 79
(pk 9 23 0x358b53c874189ea5ce573116f52ba5f5eb95de6b06c6a06cd62be12780b0eb7fd89e53313b073df598be729de08c2aabdb9aa5c850d41454fb07e1582e77dad21cc4c2237cad92ac1d3146a4f66822394cc2b56721a94f88ae02cd334287b87e114f28329e66b117f047766b0f781729ad61d9e5f82c3ac7e05a2808c9bdb059aef867252e40bf6d5eb79c81d9fe11c8a612a2ec1558dbca11b5f3942c35e2515bcd9c99c0a572457556c8b049e43bbc5b6f366298ac1c839897a770b1ae0a5ebee7e46fb23694caeca03354903c05b4bc9e0682d2e2b9ae550a584530cc082cc4fc1c0aaa77b2907c128fec6b9729f779ae23c1902c20b608d78bb815172def8ef2993c33fb051cb94d60cbef8a4ce7b9f6ca5a10dedbe7df0b464d4838ed7c8d8c90fcc567b2b94113078875b34a2676ca038da46ccd6f2f866b973e66e5bd5e648a2be7b8d60c657d96f97209f4193c7ee705a6419215464f14d78ea65df2932c5d826b57a6f5b)
(pk 8 22 0x2285217bcc29e4391baad5c00ce42fba4bfd8b37f033847d829aaeaa8a50e61ef648c89c872cbcd63cfe77b6c526a4564db923f973466e514ccf3516834cf648e404679ab378be0e76d87cc8676f11e7e17f7c65678fcb96b06a06937b2aea8dca0219c1d493dce77865db7291efb0a18dcbae94b947ee73fa99e21a8b7bc35ddb7702416c386b6f0dbde13bd20ec53f1cb9cb7a7991299dad9ce397db345ac44d4b315)))))
(br 95
(br 116
(br 91
(pk 7 21 0x919ce0aabbb9ce5772b3c1b28988c8f261ceeea41a17834ae02efc0c7e128a98843dcaefb4c562790f0391bf0d14e303c438bd0fd90964ca58988bbc49055bcef820139a7602b72d307f384ac164c4903f94bec717)
(pk 9 21 0xbabefb2b9569712b88fcb42f8ce77e2e2be7862512fc65eb2809f63f38e2202c76f3725110fda0ecf63cc3566ec603a6095b92deb4c686b0b3c5fcd0bcfdcfde1de2b77f9d7a4b82ca7082b62023beba2b315c85e9d23cc40977cbd155d01cd334e4ef98e37d851855ce6a84af35f3285fe6afd8cd5f3293ebc04b401a2b515db78d9e98c2418acc57b66f38e439efa8f04f9b903aef7d9892476871cd5328818ae6af6ba310228986c708170302eae31dc8e4530d519604cf975d2b82a2eb786a8a65a2b63e50b5cc6befb27bb83612986b3506e204850a8bc1d65121cda8ba4ae7b7966e776e5ce04b3d1744a3763ea920eb6e41b0a95485ca89496740d854b4c371122ea421cbe12a88fd9a3926ee7eb8ab4f2a98c2b9c97ba05ef01437ca738a93aa708c62f06db96236f1cb350dcb796fdcb223944ce82b6696b115f02aa8cdc47ae0b5c564dc3adb286e5f63623ca53827c0a9d10d2f631122b3916ce8d809f006af8ac15acc2a5540d7b20f09b484fe53df166e2b28a8ddec63593bafacc2a41f28f6a94b10f))
(pk 7 20 0x2aab1ee53fb05d72b8158abc0aca6f8142f4760fd9e6daf331158efa6af239cafecf1738a7390eeb96fa3623dbc0f5bd232d3f95d5e5efd90e14d1f11311729cac5a6c6c54f30551c47e719968c96896e31caf53a15bbfbe5bd7b23bcc14dcb10697a62e700a1c6645fec15f163d91dcc45377a125769baecf72bdca25f))
(br 87
(pk 9 28 0x17b8a63606bbcfe636d73a46295f1f91c2677d5d9a09f5c761b4be39628eb3337bd00348d252f1d3780dd334d44220344617c75af1d0904700e05115aa9e01f3c601f3d1ccf24b760e33d5d7bde12ea2e51443c7e2b29494da28e793d78e079c90dd1d0e2797a15cabd90bbd453ad37a36bc7665f76f3b3af2de767257b99e8e0afae119c3ddebf3921d9a24be677c224f1cade7ba757c5bcd6478df145f1eed6cf728ef80d26721d92669d9f9b3db718e74705337ccf32397ff6a988dedd73dc7b8ac4a3e73adee667999223284a5bc22ef81a0933d99350560566a7d898d63ee75defb2273a6e0aede3fee48772883803997d97fcd514e09f72a1c14e6ab28a613115fccc8fcd45777f399973ae429e2a386d559dcc5ba1465cf3be7bf392202f950e7f10ebbf65d521ac4d9e437472440b43b9d3cef84cbf62a4a530f15)
(pk 8 25 0x7c290b30e9df9e530282599b84cb7243a65b26b0b5c56450f1c1e8dd06457d8feb91ddbc00b112982cae313e5bca6a5f635c7ca650e2f07e24576b2298ce8d7822de3e2984c09eb99e6a1b5ce5317e25149ae73e06f46d46c56651262c1c7e6b699fce38abbda291094145367b14a2c998908cd56e7633bc5307d326095c77cbb459bd7b0fddeaed967f38ae040ba64bc0e311c99019494ca659429a11f01221e5c5efe29962b28a6516101217135314cad67781e53012e78fb2b1160bae39228d4d6763bd0c1f945321f311049954b8691470d62520d9dc5315319b95879d45c738076f2de760031583b8843dbdfc26f52a200352e56cadec28b8cc766a1969921c9e488caeec45176cade3b19412e20ab5c496ffb147af23188d326b5f))))))
(br 125
(br 97
(pk 5 18 0x32ecf9b2d0692b4c9b829f4b6e36f198d5df23cee1f0248e6cb1)
(br 123
(br 111
(br 163
(pk 7 16 0xa492991e02b77d2b8153c6dde87619deb10cc2250e8fc676f3be01bbefd98fd9aefa3a6c8a9d3bafb6c76c0c4926f23c2357aeb01518649efe0443fcb9dd3abe5c8bec4157a6514caff62def357892272afdb1e0b745213cb822c2bd2df360a624daf88b1b833519dbb)
(br 167
(pk 7 30 0x3cf4c0a665bf0ca4d3570cfecc79876f059fca4aa275b84a8961a1aa5f2ed771779af58ac7adefbb7e0b034c57cc9712b8f5972b989f948289c5bcfd4412e1cbf67cd84e5316f3b14c14725bafc7eee149f9d9b0322fb95d89caa525714cacaf87ea208c2b8b3d91699de3702a4db9574d120ab7a6e8b1481d149dc0d0a57af)
(br 105
(pk 5 12 0xa38b1741976eda2a7451565f623e582b33bcef37270eb1dd373b666d3)
(pk 9 29 0x3f946dc5c917fbfea90995e8bb7f4f228aa4ddb8e77d371208c29d9dd617f370c9d653b9f4a65b93a93e135f3b8a640d1b82b72ae22f37f60983f2fa45db095f67bcd91ec39372ffd40379d006055138e8933ddd9adcaddc49c9b23f2d1603a7def2284c9eecd7592ff661fa916270a5d6c3479f71238e7f7abee2e0dbea9dd633bb3bc4ca743c776612a2cb97dcbb73972c5278a22577f0f1e74267785123f63f93af8ecd7d1ba2566e572fc8b963beec25717d1394c48b3d96c315ccc145330d144eee8e0efbf925930c81a555f2bb0c536589db951a874e3959006513be749bbb459df1ed3054930197b778068eb37051807478dc8f4482624a3744b22b70378b9df2728de18917f324aca4abb059df3bb1e8913b0c223328ee7711cb0e0a33ecc8dd3733d8a7f59ba374489d7b1ca2e5faec7f7a7dcfbd9b95c266695df75ece6e24b151cc92b2146d80fb33315c8efb93866ee3f22e3371d7c088ec7ef3297dd6e4dc16c389d12bd30c2a8813bb494165efcc928ed7dc58f69992fb95d87679eec548897e0b3615ef6c03add120b050cdce3f1326e26f172fc2b16c4fa053bcefb78dc9b8ae112fd4b2c2657a1dfbca613a796fea247ed8faf))))
(br 103
(pk 9 29 0x13a5d92e8514761dc5dcd531b2e4766c45979af321bd426faecd88c5d7cbf0acbd8504d445fc3bee7de745fe2917058b13abebb09b999130c4de65f45e0302d7876c39494c4a1ccfb9a0b0157e44aec39e22e8ac57355873bc09e01c8739a1173f5f745c91173eac5128975fadda22d72e516c561d9ecc84cae7638e5357a3ade34c9c47f54480ba3945a606fd145eb74f50a21d096c288957a8bb3d888a15b24132111659c6ede9d5b89c71d1c2b2921badca4ef5b5d7ab6add88dd1ebc91a2e0ab781a9d094b6273161d7cfc477a8eda3947e81a3fbe9384e84438104e87573ee1cf5ba2996c52ba919b68ba5d6f0a7d0576c32fb972420aeac47439853c165711e5c05916213be90f9fce7666232afc8debd1745806dbd0e5bfed9a3b0ed9179bec15872fda22fc2273bb0a49ca6669f4bf9196c4ebb0579ade15b3d5e29a3f1)
(br 113
(pk 8 28 0xae18c58099b86437d13b2c44e69cc2658a4341a8a382238e157abac535db44149bf7aa926527892432bddf7d43822bd0e6a24e77ecdc00d091e48ca36e9286d50ab79d11c3be16f6759657bb39d765352323768b57b72fa628921accfa5761c9d5f856cb1fbd48afbb788fa62bc2f1144f3ef8bfd322d15d98270a535f749d14d6f2de0190a2d5f8f16ffb329c77d2cd124313b1e5264cbb3495235d6bb7f)
(br 67
(pk 6 25 0x2e828a647b7994877db6bb8966890736294d235be7dd1d8e48f6f59ba2e049153a5538a12fe5c9d4f6684af56599aecd8bbeaf)
(br 61
(pk 7 32 0x13791b191b3cdb609f6061f665cd5628afdb3f83ac129cd75f3a8a33800e378324787024099440962b0e01a45df1b6c51533fae473c4400d2ed9abc578ba91de661332c4a84efa3791338069986723289155e433ffc991082f3a4496b84e1f2984c8255f13719f1)
(br 105
(pk 7 25 0x12480c0d55b9c1ffb3ac441fba21d2267be938a2141ca94f618a3124523848822a2ba7e0cc8776d4b0d121d7165dfb167ea28e5976330673a9e575d1fa25093abd2132bd4537d9157537013dd45d888ad252256e5c9ecb1454f107e2b7f)
(pk 9 35 0xab2d82aeb55249128d82c0dc86c3659fc86460ec4c620bbe8970d2321aed960b0562675d65defc04533666619e286386ae5da46137a36bed50673f8b5d6ccd16bafc3b71b37000ccef63b678f8b6919b309674734e9738893a3301d4dd54966946cfe918a6bd90fbe4e93a922807f0d481d7abed81834d9a7584c8d994d75853550372d901aa927f8b8c20a397aa1af853af27580c5604a3f669b65503487972783300c2609412732ee2e5f12e66438095e7400f111773ed54dc5ae7782ca6a4cdfb7a89c19806392fa33801856203aab13b2d86bac862421d49cebccd7f2749d3997cfc5fcd7397666f57d826c5889fd12c03f7dc720c4781a615738e8714c7261fb3ee2457773eee9e7ea7d908acaf14894264dc9e55fa856142fa1cb24a2f90b9d7a133e6fe099861588b7fbdc82b738cd8588e588b7e488a99470d3a45034e38082caa2128dce382d6e1362a424bbc0748a9d89425ba1c620cdc1df530cca26438f86ae46efbaf30cc53c2115a6ecb14bcc25116f6fba24fe9d77972f51cb9cbf6455ebedc861d4998565171322097aa24ae5f9153a4dd827caacb57851897cfeef3222522c5c095495dd505c72dc9224f7d5bbd4a68f16337bf8f)))))))
(br 116
(pk 0 0 0x0)
(br 111
(br 163
(pk 9 29 0x67bee25d92d3ef05d7aca4dee71c365df73264beb70b010ccbbfb2fb948f1a9f61609d97bca613b9fbe38a90f19f2e018efcd6c9bec7994a264db99744aec67b4d76d920693e0b86d81bee47993c7f29847f09393f66124fd0d5f723d84fb0f41b9dacb036e5bf3280f97b70a6ee195502efb03fea2584ab74fb39fe96f3b84416c7b7e079dea79427ea9d1826d7e2e04af7eb942627092161af2e77738a40b11cb2e6d238c39dafb0333dee0479d5ebd017f09f2544c9928db72fbb33cad376cc4e505bb9b65dd0ebbe550065f0442dd94efded3017d4bbb6530a66aba7d4b98fd8a2ef3f0eecaefa8cdab7b7e0880b082cbefb2717cedfd7f02c6ff7f3ab84909e5c32e2a302edd6f32849629e3bfdb4e84ca373dd6079f89ca20cfbf7a19f138e9985c52e6a02ddeaa530d5dc6f8c7ef28a33f738e5bf0583c4e5f7d69a785)
(br 171
(pk 8 25 0x30ea5df9284ae77abd1bf31b428da01b4fb3301d9b9a360ae1d4899cc343c74dce58b33514fa3ea8c54cb972794615727d2b97fce739720f45f948dd7c437b9c91c376ceecb13bf8b74516ba4a0f30dc99f4163f738bfef3b081f2f10911524a386d05644a2d324bcbd9a2d66f3739415922288be5ae9e6a2452bb9fe9e8dbf8bf098502b2b0e17dce45cd0947e4f02f895c144ef567b14bf30e2a66b29a66513479b2371d97cd1b291758a44fbe8ba6cbe8e0af122e3bc3a5eddf09acc1376c72c905fcdc371fb01bcd44ef992517d4dcacdd996472baf425292299259829a88b05ea9937faef99517c3474899c112cc0366e0b6163d7a23af8e3a4bca7666a5124be6e288d41401b9592a48ad333)
(pk 9 31 0x1954827479b671d8745204a819b64a3338e0dc1e052d726c368e97196a220cd17478b79b9920cc1ba2c8f2cdf4e3e9b648bc78f514ccaee57fd0eb22d1e7d40c97522b844eda2f3cef3511c25c0cd364b6465c78f37afe22a054b8a635c21f88102e134d92f523db2c7dd611e4da068e2a62d769bd41e5114c6ef37324111ab67111ea14ccc15e6e45dbf4d5f740af5550ecae247ea5c1515df0be618bea4ab85818e44ea3573d4d45f7739cbf2e4be59f4fc5cb0c4c98594b7b9d3dc44f39fd6eb5da388f5e78e15c8b4f2965aedf5cd54955eeccca8e2a3b766eaf0887e7daf648dcb6878fdf5dade8b599df57de92eaf23c48c79eb765c88e08cbbb31226a27b2975e587eae2a3bd30b9477145cf56d5bc042fc579cfb5e69acc876223be52bd9e6d2fbdc21deaf32bfd32aeb11fecdfa7b9c8a7d93faa661a9658afe5088dfbd25c1d96fdb7dfdf5292b90e4f5f1ee27a2a4ae75e97f6f335db69bcc3f63627dbcf7717289d80c1547bb9b7f)))
(pk 7 24 0x15c277f24b87fafb7ab64fa45fcd889f97e79b69f79c8bc5b1177b2f370a78773a289167853d9b78a5b380cc517fc47e6d27adeef5b2ecc4256597e45d332dca2ddbd5ef71eeaa1b426c429db399cf7b2fc148accb379b47ed3470456cfd7d84c86ef3697ec462ecb8a4b872edee79858a6df9c42b01987475bd94765f9b)))))
(br 175
(br 126
(pk 8 24 0x83dbc765ac0395945c2622b69b30836db79de5ae0ae9a2e8e16e2f6619456bc6d649831a65b108f8a135b2f9462bd92715b5d8a6cd60ade4783adce42396cc9cf26e67d799eda5f33dea2a636397f0bf3a1fce4b6b4daf7d235bbdbf61c8a298cf3dd6e0bc1291df4ccdbd808ee72c262332c96068d13b7eef078656f480a3914f4f1146c1e36b2b0c8a71d6986f5ba1ca39cc871b65d7)
(br 131
(br 112
(pk 5 19 0xa3a4cd3a9b66f5e8d70f8fc8e86ec45066341b4f798ebdc4097d6505)
(br 114
(pk 6 24 0x3ae0ad5d09050165c5672cfe7d657781d7d6fb0305dd7578fda64dc15e66e835731107a709c3a15d0edfa120b1b89b9788e76c4b3642633b344dc4c2f5584ca62132f822b8169)
(pk 9 29 0xe23042f57ada37cf1254ee79155e86e488ffb366a2e62ca2b9b929b34c62c97390bd3712eca48b351239316155dd97c648c47fe75b6194516cca2ec0c3f5761d218560791fd708cf918b398feac1f6d13923f7342b0c91e48aadde40c8683f122737f82c25f5dadcc48b573fa8c86ee3297d821ce8bf5d823ed38b11b229c51613970bfb36644bf5cc5872290c254dcbd1581584b166f88c29560af9d1c12e53059cff47c1fc18b2456e451c9838733fb3d9016533062ddec279866b6abd245a456e64d16ab5716e8cd28bc533ddeb7c0cd2c186e77b11a4cc29d7610a7a4db2bb3db2b73907cc0d6ebc5596f4fd3018bfd2c53aff48be79f60cc3c3bdcfaf33292286e8dcf7450e516c14eb0eabdd75f0f7eb8a64be084a4561d06434df181f9717add1bd8722916470ac263391be7673244c4327495e8cfe04c17d016995cb36698abd0e61c650b360590ee723d56ef012ac2b099dc4e62c38778beb8502ab806d1e81aec16ef1394c6caac76e24741bcd8a3ff447a19a48e698b391d9e79b66c3945cb)))
(br 116
(pk 0 0 0x0)
(br 111
(br 110
(pk 8 22 0x61044ffea72566150257f2f658295fe8ff7b1957b77054e4a473a28d50a6e7118e71375afe0ac6b78ccc1137770eb4daf98ceeda1abde229fc4c3b8508d9e48b72ccadd8f1d8c8450d9f454da33290146f764d9dd5e67b242a0a97178b6751b91e69a4a1512925c64e16ff548162c2acb2133645f3b1188df0f5bd9e36a74bf838ecef31eda1787999955e41c9da6c3a22ed3331380989deec775a579682b4c4c27192bc83ad7f17cffce07dd5b)
(br 105
(pk 8 21 0x790fc5de893b716609d982a2ee657d0ee0a83e0e30ef83759f6bd3641ced83dc58890ef53174d17f582e73d41e43b7276397f18d85445e71d63fabd370332541c26d23f58f05994ee4955cb4ac9377f277cdc723282be8a938cad30448f0114cd3438e55ea4c1304a98d32a6a4929792e29ed86d80719454494fde6af22a0c8714cb58dc4bf8482bce499d8b1615c4e77071c5b49d151d64da2c2b9e3d5fd374723711c0dbfcb9db0a64efa972b8f1e0ec0388f78ecf0563c3ada6528481e07fd17981b07bc65273bc2914b7711d66083cfefb80b0915a7075103c2061ebb61346ddf2e0fc9d5cca0a5284b4c1b9766787dd5b)
(br 100
(pk 8 24 0xae0b55b144e5f66f055d67d08925050af98b5c261b5d4fd0507822e30605afc4383d7436125a3228542e86f55b9d9a198571eba0f3102f17701efbbb94c336284d071d8e752c2abbb2f83d1cfaef11e0e622f879f68d9afb89d6cfa06d5cb32fd9a771791d161503c87139dc7e5ff3bf8fe19b4fb0e9c7559dc2627059741f0e09ce29bbc43ab9fc1161193bcfe0f4948e59aed56190c38386d2ed92398aad7659d1b04b615668a6044b94bbfe8b6c4471518879b97721bdfca331079fe2c4ba1c4c4ecbb7)
(br 95
(pk 8 30 0x324649f5890e93e3244de6aa48779a51d31e3b05888558650ec151b34c6d126541c174cd392b1451f33118b6b0ddc05708ed13a65f9b4b31e3b34f3c1f518b91313694c6e12e8b820a5fa0d962f2b98948f1cc95f1b48f25c153622132b2665fa0db5256984aa433e13386bb6454fa530ee371f8091f866da6212b342b8a39ab5726722ec161d5f0ccdc807c0756e28dde60229999bc5f9cc14b809035184cc45ec36141c2a0aaffd51c100e54c0580722e6b9aa2a1d6c06e747334dabd418edce5b1bb2cc50d98d877c15f15923ccc47e2246e094550185671854f1c45a88982a213324c4b326e1e7d32a0eed9449b9ea7d651539d5cc1439dec16363b02b9ada229e382ab32fbf9a68bb9c479993761d1d98d944c93fbd4b3af)
(pk 8 19 0x3cdda64736b866ab475e98db27065a4960e32a5c5305b04da028382a59e1983eaab7711cca438d741c5fc4665a6b5d91db23f0ce5d9574c03c1c1dc18fd2fa602e21243357a0d124766ddfd5b0dab5363662a36bd60e2d288936af6b179dc8efe713eb280bd4ae3b19a0e525b6241db5d6c5b6d606ca1986d745cbf907928ef8209a3a6c6362a41cc6d372749d83b4ca27f1fc2a9b9f64ac92dc48bffa99a7f024948eaf3bc38664707aec35c66da6230a1c54d6f505ca38a94fd3cddd9cd8da6362a6fe0cd5cc4ec4db11890eeec91febd5ff4bf09bee0b194658c042f57b68666b9855c0b1ae4ee1a13a3cbb5241d88268eb7db)))))
(pk 8 33 0x5bdafbcb7812ef66f1fb2d872ec3b64df05dbf05b0f322aed6471794575b031246b271537794b2cda36aed8b4c8bf41591d3ae495d870791464f7add766dcf06dbf024b5a6af5bc577ffa2a4255adefa890782e7d623f8248ed351b67d4045b298b61428be97e1d6bd0984a275d862fb9f912181286e5ac06d3578ab148ed943a0e322918a9b19ce8e15b12149f37c2669a8a2e288121345d8d14cdeb98f646682546d928fab113dd80d6f3fc581ebf3639)))))
(br 180
(br 126
(pk 8 29 0xd30531e08fea47ee26d13b342f9fce6a222a62d47306de2cebcf5cf613ddfdc44e9d324daecc35ebc0dd7594b34c454d33dd12470a9b4becf24554631b81653189f1aec6dfb320b97caf0a6d1fb00e5727b3d1b9231a11edecba4e6239efdf11dac7f295116f0677666afc1c19e21c9158c3c0fcf00629954c671332ab3ddf5bd5e9d1af8a1d99cb25fcfb06c15bf14e345f5102c33b7b2e900199a3ad9db71328576485d7)
(br 95
(br 123
(pk 9 27 0x5d3ece4fd14d88955969d2bbccbf39dd1db14aacb09772bd9cfde034258b8b4e74dd49157c2d5f8d0e33a318d75c8a5ac314ce7cecb5d0a09476d0bea1cf7052e93a2514f9c764dc52018fce77702479d79dd560351bceb72ff8914ae5e137b73cca25e3b1cb14530caad97a59e18c68c5b60a0db1ec32a8bc2f3105618a6b777608c9cf10e22cb2748be22b72f968070a95d6977ccc2617b0c8d3345c265d0a79857e4ae812e26d82b0c8dd562666c42f3bddd771e46a78ac422f7d108ac5bc5dee3b289884447ecf09b4b8b9dfc21e7466facf2b2f51f9fda4c5bb6f2070769d21d9a2557af9eb6f18d97bbc28a1c53e717e343cd8f38539d5cb75bf3c17c8d1a29812c0600ddb40745dd70ad9e731fadc7627363141d86557a93c439b9577f237e994fa910cbdeee73dbccbfb04a48db8efb127b484caac214ef46e0b14b78be21f9d7ecf693b22704f8c4ef91b156e315f22955821aa8dc493333cfe892f1dc497dadd08c5ce42c522adeaf3f877179b1094c150cd880dd5cc3fab702b46cfe17ec60717cc4ae912addc722fbec1c8903aca6032f87d0380dfa8ce151ce0843afcec24b9c2a9e712990a947)
(pk 8 31 0x79fd612782efb0d575edd56cf098648746e3b73878ebe11f48a83dfc15231990308e198451b82aef092888fce23e59a4b95d0a79b49ed511ca26d19b3416396e4e6cf13054cd424284e465b91be9d90284dee3257dd7621c94c64809ba5e1f0af8939f0912622b1c972141fd93bc7d8ac12c1473be338bf79bdd8f3bd0e570988f9e0cc3c64e58f1cc748ac88f3a775f1563e0480924bf855c246f7b2b8a6397d3eacc67cef5c7dcea4645027337079fc8e5e691883d9e395998c89af60857e6325ee717f06aaf91d3b6e09b0ecdc688eb73ae5e152dee84cf72797c728479b1748cd82919a5449b83d8c532f87d1bbae9d0ac848f6f))
(br 110
(br 123
(pk 9 27 0xb4febb17937bd40d77cbb2bbbd6e859e5b313cc9bc8fae7dc88e406db8bd125f622119379887ee89cbb2efa9fc9bc4e5b2eb130e345e5f77176c56225f91b591b9531fdb63ce34be8bacdc8a7f2d8b5dea13ddaf39d755e3962a33a2e3b27b3cb7251cd9e5f3f81a73c9566ed3b78b7a6f41d7586131cabddf36d233f8ed125f0f98a9029f9b0cbc7613852f94fa46b56eef999f53bfde3d64626246afdc9cddf298b91ae7035b6325ceccb14e65f293d1befb11aede35bbf9e450d72371b09af6159ccbf24635af6731312812c8cafd7123129259641cb62f210aca58417278a6ef9cf3c4eb7ddcd9ea101dd125f267ae4212968c457774561dd1b8bce65f63eecbf4956cdb1533ae8a8d29766efb2d5e66061ba666ba2f3fa24ec4516c6a74e3af6be46b9ce4331ca757e1c9393a5aee5b9222dfa12a257b13854ff9e3d7be5a9297ecf09cd86499d783bba71c335200d254d89c9ba24fef5b7e9)
(pk 8 24 0x1146ec4633a9b3befecb57872af055a4f1ff9c7f578a98297fe8664ec96de04aee4e1dd8e3036770ff5eb43241ca65f237166a42dfb73aee1e2fb12bc324e7d2121de9f6cfe2773dbc274f5b1fc2a92a6e3ed78ef8c491795fce298ca1b2faa222a6cb17e16374975082d9bedade57adf9bcc30f369df52ba631b61eba27fa1b736859677311b4546bbd5ac7d17ebd68f8c06eebbd705b6b14d1a6541e6cdaebb4cc45f13a342b2c13b17b6cdf1a156b60b0cda52ebaeb2c845341da6f51cad3b8cc3f23198d727abc2549748e4bf0ccec5ae71b9d3998db4ba3b1318e585f36abd74bf278a6c33ba374f39a5370edfc84152fa4b3669cf3ea6c5b07a350dce79bcbe119a4da5f055bfbc53678fe5f679cc533b84c5afce69e334fa90856b5d745))
(br 65
(pk 8 39 0xca3f04c8a9148e52ef16eec872f93a8b94491617d35b1e33bb779779e897d88e873fb4d74cf056e91c5634ee82b513f39ce4e75f20efb4490e8dd889fcbe473b1f6bf9b0ec87f533c3c7515d6986b99a6deafb1c97f8d93a9bdbc071cb5ccc7f7566e8dcbf494724dcfb9bb79fcbe1328bbb32398f5c15ef9d7cd094738879b45d3a4deedd98be8ef5448542d7330959afb67bbe8a75c4c421f11e9f77d9a29e75a21d9e0a73d3a5fa1b8e6de8b866874672f9591fdd9dbc449b89ba8bb310e8ecd2284a153177cb714f4138d22e090b737b20ee6db415af)
(br 105
(br 123
(pk 9 28 0x679fc0e9dd44661587e146eb499a2451c52fc33158e4764539d1c84330ad27d889592891ca4bf45c0308b755e5f8ed78e3945c8e891ff5c5d332913b9c728923912bf31b36c76288afd1b0031451dff0cc519ce87f515b1151ba25252394913e8d986512fd9e47d29d150a576ec9d43a244e152fc4380d5709d7e28f7d797514affb0fce42daf6a29d448544e5fb984e33eb815e722a6e5da070a987ce9d61278ac63621f9e6c3edddd4d8569d21cba4e911cf36fe0cf3c4f5b2757e4dcfe391f8f85af748727beb05962f2933313ec4578e1f13abd86618ac92c6eb374d9fd124dcec667ed074d94a1089f65de7056034eccc9116d9e84e23bd209f8cd8054853ce5b4d8ed1c69929cbd4a61db277abeebcd998db221f5e397e86ebd9cc72664ed8a9d0723b57922cb36d86cdeed8fce67f5de7564cdf80c9d71b5d3339fae0fd4537215f)
(pk 8 29 0x1889c78dad87653022b336639006c339c572e4bf73e90535c97cbf7141d6c8b9d83b2fdfca265459b60873bf936b748a62a1075a2884451af67bcdcefe71499976fb2296ad8ee533325d5b3bd2a5f705b0a25de81c9121deaab659b586c106e981fadddbec877a8a2ee00d825f1983c2b1b8e2fb2fad93790ef532e31ac563685303b29ddb1588853515e39685b80db407f6d992d289731bad91525d25f0ace93a5fb4c1e6986d257a3645628e45346ec32fb195e2a81d363ac15115fd371b4d65f05316d7f018af511d681cb9328ec01b0c3b8df49a5685619a2a749b8d501fb69afa5070ad8cb50dce6fa1d9f64ad6ab61a072f922152718f140f66454be843eae53a4dcd6c6e281c3be736a37d21aa27274a642514775c43b21f))
(pk 8 28 0x33188067683b88fddf26ecd36cecc4cc8e99c761aac00dfd68c4d7189a66377e8d8aac7b3799262cb292d38e773360e7f103475f318a589fc5f6dc9483becb580d8075e38d766bbe2f65864aff66c600d5e110ef76b76582b7ec32790d40e2d9766600df755b0d6e552cce3b2c2ec107948b6048e9294c3f06782fa69ad955865d9ff6d8a7664e154cd370ec8abe133fc69df3fa4af37659ce1115d2eb8d247d37d8ecbf0111545237b314cb48d67a7456c524a3f5f192454962e67b9c32fb6448e133fb0197fae234fd9ac36448e5f9b65bc42ffecae7dc1df4c4531397ee8c92131b3fb3d172fd79e9b476c140acf5b1a155d21d176687a54c7c23f6c2af3761a34c58a86ecd659fc845ff39b5d7d9))))))
(br 163
(pk 9 34 0xf5ce391d84a8389e6961ce6bb0ab7328667f0da5e0694a4adb14879767faf2790fe9a4e580eeca22964c980ced829290cfe19dd13a240336069f79c7f4f26c3c5dfd3ff121b780ba49da1d1b61e522721a4ac43b3dc14d7082ee6c723317cfd5e7a51c323066d1b3ef54160a5f0adde429bfb0bec399c68e70df22a3574a2cdfa651aa0f84fb9fa46b8fdbf0c946e1495a26d3971c64eb15a64321289fde8dbaa6c6cf1aaeb4702217cd82476f484c63d24e52fb90d25229b4ca355d058094c2edbcb7c1cb7a7829b619fd8033d469883cdac63571c45324c35f2651b8a5b580739b9c2b5795e22f3a64a37006ecd364682aed7947486a693d2aa2486bad6e0b328920a0f08d9e776fca28a199f93673dbdb433fbc2192b78d4eee283b9ca24309e17d90e31767b2323812b41e83c54cfeba3b329360741ff5d5419dc76ef4ed83a47944b48e773282c230c81ae73ef783c13bdd3cfb758d486de1cccc4e4f757ecba7f18fd754ee835f322c6eabbd062a6270532c6e16b6c8f332b116fc8ea37dbe8f783a24275120e14894f36ede12b351a301c6ad00662ef9b41e391f)
(br 82
(pk 0 0 0x0)
(br 110
(br 190
(br 123
(pk 8 32 0xba7f2eb14e937164501658c5dcb7d25ee98c7bcd644fd417296095c5f5ea7af66517a0e0b1fcb71cd8dd05d9367fd2f634ba4675f1f1fc4e775ba0e0b9949efacf691fc911fa275a319d292463f76b788a20eef16b7279dfbb5bc84fab42645a9109fa7def46a2d9bc27a462effa998c489664f1ccf2a64d96b8cc2a626678064de5a0cee7333cbb09bbe6c17d73b31f04c5452fa8d1e3b273a2dff55dacfaef04c2a0ec5391df495891491dd61ceeaf3bfd7148a9a4ff16295d3314e5974c596a32913a4408dbc639e10d8859867f8d211fcd2c4e39875e31ba77213e858089d6f2f3d51a620aaf21295bc5e9e17e34a56f213f80aee089b7f3b93dd5213157e7)
(pk 8 32 0x2d0e72a6cb2a994a4fe5b3605057e995eaeb91b132309ebc0a71dcf7506d631d316a2a2c660798e31aede479dd7cae622761d0613658e3b6b049e4dd9e24ba6ecd688a6d479db9d3ed79371a3fc597b2babcdf2a853b62705f1a6ffd7ae3234df331f56b15ea0daf68b8bcda8b60dbc8b5bd5ec3a3b34dfd365a333ee0dd01ed3fa7de36af37ce3b0e86426ba27055da902955deee053f9f58adebb09b2e9067db015d45b4d8a5757969dcc7c684c9e052721aec133f90c9b89fbdd7390c4282c04ca4f2d2f7195cefcf1f30ec669ad75d6f458cc861f838ebb146a10fe4f07a37482ca5822add2ba0e2d3961cda6b63055bdd735))
(pk 7 29 0x140746c7e758640c61b2ad22b2d7605c5b7232b15b8086acb298ae8683e7231579dc6b4dea7add5bc2a0960e02f07524216a0fa63944a343e0b739adfc2757f38ccb4aa08857a9ac0a63de2362f65b1ecf24484fefb85fefb730c2cf50aee814a576ec296b5702d0d3b6f58395e61f5c522a919156f19ae91b165317c2ee983ad393d))
(pk 9 31 0x3b85a2a288cca4487713f679a615276297cef3be77db0d126d0a98dbcd5e8b9459e27edcdb05fcd1b46fa48673b042b29037346ca269489948f218553a776b0e75d293b91d1be9e92fc587c1501af577aec4e7f0d53f228034582bb72feef61a3390702cb09df549a624f506829fcd876ac851bda1bf10a2a51e246768e7d9d04fa33f9cd4b49142b2766cd31621c5f747317b0d12a35d3f6080d0a17922ee27fa9df9fce044238fd0ec53e93d44ca0aa58683e99e9a404e7f5e155114dec3fbc70069197bd739e74cf1f0222b3ee29cefbe24ea467734c56767a45027cdc33ca27ba69d016515581aef73b0e48a468dc9de3623eeb2f976bcf5487a8a047ae698b1c811158125ab37333ecab0bc2977e90efb22bd4f40941e072ed077248aea81ab760bbd125dfaa2cae667ed74b508bd738fe768b051230720eeef376093740e8dc67a4843cc79fcd460bbe3))))))))
(br 155
(br 158
(br 131
(pk 8 27 0x973b46f0592eb6d925b3ecfe2bd366775ecdb24c2b2b9be734489aef25fcdcac2cf90d2bdecf2ab05db078c177311fe94e9cb7a4aa5f14165ead064cfc2e5206f3cb29f779be4f2bb8b322699f2a4b85abdcacb1f0ef97770ac4d5606d65065b60fd89d25cb9446f8f91382bd1fb2d0617f295c83d2e2171a4616cef81eb47d960f853678ce6623caf702cb33d33ddae51f9cdc466a6a46af47)
(pk 9 32 0x125c6766d27864ae3f23baeb423e32bbae9dcf41b88cf3b3503ccc57cc8c5c6cf70d23a1bb32e2cde733ef34988e3b5e89851f367f7cc277c3e139731979fcb3fb08ff64f0565bcdd728abc93766efa588efb1abcdc9304f3792dd99662a7da3c7d94ad25aeb1349e2f3fb2dca5775d9a918fc6ae3da1692d9ac276eb8cdd99a2679d32e077d83cdb076b466bd36c4cf34ea0d9a6df3966c9bbe0d11dcc49ec8e71350381277c6bd778fcaecd7d9cdc4269199e2ac477e78fc267a3b89a538d70b47d8c7759b2c2c3b04987ee62e9cafcd41906196443e598124b66abf9c5bbd07d8f3c9516f3dce3566a395c0bd92bd82d96f85760de84d31b6cc8e1f6cb3c1b1e9a75a4b669ffbc02718ef9a7e3ed6ddecd4eb2bd1d9923cc41e63666f3a075e9993f1318becdf1ab721f27788fcb311be68643edcf795c2847bd29fc22769f238fbb63f7388e1e61a9a5753f8c0f6365b940fc2c9909e76c6c10ff0d18d88e7741f7b9c14d70e7c039de6bb3dc351de6513bccc1ae8eef79835be7549747615787de6e7f6060bf76fd21b44d6f4eb89cd8477d6c1f8ceb9267a0ff291e15cc1c6b4e64b09f6662f7))
(br 162
(br 131
(pk 8 23 0x76f125ccf1f1ae5997b0be777249b9d565edb633f17343d269e6049b9075fa42bd297179561602af05e156c84764b8560b79e3dac9e7ce0fb04c2320215af77e7169c76c7bcda4058b2c55e0b2df7067da0c9b8c1f3f39c5b05b0a9a12bed2330e29b31a972831f1347a34f463d1785f9e7dfcd5e35d2ae57b9d960f76dda9196972bd1e898e7057141b2cd9e37dc5d63ec7cbb3e268f426f73ef64c62ba773d4d47)
(br 111
(pk 8 22 0x2828eda481d0ef09fcc3e661bd6b2618325cb7bf934b7898bdbfb1ed96f8787f5b4797aa30598edeab6c84c720f8179e5816bd826102dbeae05b09ce7a0aab388f808ae5108f3c261eb087a332ac455b137d7231788ec04ae1af6f419fca72e59a66f1d83cb966a0c6b89af4975f1fcf45d1b1ea932cd2f6199a1e4bbf9df13390e47ae3e6051ebcd88c51f2ace705b3f6388b726df2d92b1bcdb0fc089a47004c675a71fa0d96ecde6cd3b1fddf1f899a74ebb33257b66bbe55bd2f677d5df70989a36d8d9fce41f62a4ccbd935)
(pk 8 30 0x16cdf44e06bac32eb83609a14eb1e214b2e42a4bbfb047bde8cbc62d067838fec631fb78fee2264b8bebeac4703b0f4947c72cf8c9eccd3dec378ab86475a3341b7ef33be978d979318c3c968f18a1f0167d19d7ad93f84d5ff649a469d79a884b6ca8fec078f908bc05963dce71a46f37109f688e2e47c1a0b40e365b04ff9e59817a3b8e2d03522269202391fb65f721a5f05bf61b2c8f3fbb49659ab8613dddb65e30f0aa070eb2ccdf52518ab525116ba749bd7b06d1713fb10e3dbc9776c5b3b67ddf766af1c9262628c4fb4e48503f8683f9331f3a599a89dfb37d8503b26478cc96f3628fccf5f17d44767b94b8ade7a0b78deed3a0c7baf9b340703dbeaf23d9a0ef1588547af3e7)))
(br 166
(br 123
(pk 7 25 0xd23b60626926bd77b34b91dbd2beea856918e59f1b65bd233b558bbd7498f9cc0cd3abe8dc6be92db0a5d78e5175d5c04aa0758546ea8ccd2390957b9708c2f3151b08cead7526199d9e79967c39733b39192c2bef91abb1234dd2da257a919d72da24e54d399fd68724b28a46331dbae2629a9d5bcfe773975c96132d7115)
(br 131
(pk 8 23 0x147be83c99122303cb7c4aa438cc78f06c0903c4bf7dc59b8ad380b0568ec12d47b4e33a5ca0c42b40906c0582ee169db8f1f259b55d230b7195d86331543d7a7705f574a8d405235a3ecd2e45bc4ed25b69c8e38f6457a6849029de721be17192cc7c5b32e6d8666d0657d5c5f2ab6546c7864b83c96ee1b695ab61668126f95704f369c96d96697204f3632d4184635d7aeab34ec2366d1d95d8a5982c577720604b116d06c33b96d7e915ea2a696b986b97c77511db3230ebdb523768982dc528a12d917b8eed60877c65cb8c4a46af47)
(br 111
(pk 8 28 0x69cbe318798dbeba1951ad8cd4f8120da9acd79be2cb9892c6ba0c04768cdd997ba7cf37c6c32e4bb1e237d722fde83efe18a6d5f578d725836356134966a74afe262e6f17c7e5d067663c10efaff666d12d68bf3a3128de3012e6ac611350604bcd263bea81e0a830160b08641fa3258d7559fc97cdef003609f25972331d80b8bbc3b7f470ae612f3aa7571e1f4256d8caf637799b04ec35ef60b6f1a771157195ddc8eefec99936c1653a0cb96696fd3bbe63635c04ab074369db8b1ebdb0b3415066366dd18765a0aef98df797c4c198b63edb3be60c182f1972e263622cd7c2f552adfccd239925a055533fcb9820fab989724274e2d973b86bbfadfde2acccbe265599235cb9126fe196d702714b39)
(pk 8 29 0xc0cc6423b0ad34ee5531bbf3ae2048eee20ac76f07d6f510ff6f2a899931db04be3bd19beae0529a9db79039182b5e0afe8d92e849545495d63e4dcc7a4f198c971fba633b03c3663c8477df37ca2cd71c1619df89078840e0663054b0345f0ad0691abc7235d9ae2dc81aee19a723f7a5c8cc607dada637306be3eb85f1f67dd71c8af06550259a5c9cd2319b8a39fc2a1fca32ec107af414665c81a771dbb44c39053bbbce6eb8ed3aaf239a857bfaf44c158ac61f63c8ce1355dd289b49633b7ad))))
(pk 9 32 0x6977abe9c202c348c77aa949c85651c481acd2bc4d4d67c573f5d34ad369dfda4b238d20b3934e368878b5efdf315e608892fb80a46d162730326d1f9bfdf39a74f735004735e636ed39863c3a4db25949ee392d84df1a6fb942db331c4ae8d38c043c6d77df70d7339d28d82cd46e0f31b7dc26b42b34a3f106a725f5c8c7ae0d44c541ae3923e93676f0bec1035465a1955846135bd5d8a62cd6645fe23f67c2b3bf5e155d449ee7375cf4c66d9465eb192ba4529bc570b0fd725515c547a72e7ef15f159f46f68923e22ba8c52447c56f87ae705dbce4bbd99973bd3a490896f82d68f574497b8b4e48f624e7a303a5beacb66fc161ecb31f29498d1cc67bbaeb7b9cbd3d7981d519b7991ce7b9a2dba11bdde7247c987edf3171adfa4ef36d5c76bdd5e3f24d6fd1c215fcda21940709599327c55ecd2e57435255db37d5d99710782cdba4754c77ab5ee1dc3cb96659aaf5d15a460febd44af3d0e4545763eb9de396307dbc49a3811f))))
(br 110
(br 134
(pk 4 10 0xfa62b7df2df5a556f5b98dd099093cb9)
(br 126
(pk 5 16 0xab70a74fee23925ebd3a620acbc635d7a8309b1e5767cfe9ee5)
(br 175
(pk 5 24 0x2708c263345c32c32371bd5760db2c84ee0f313691eebbb56f2b2ba5283)
(pk 9 28 0x1ffd7be31a7b1ecb13ae95d8bbc57527a8372e27955c57b296595cdb5bd4684af928137bffa9dd9e651795c32c127975ea395b9b6029b6590dde1778af3abd77d3ac1c2cb77808bd6e570599415f5468927177362744a7416572583f5e61bb2e77c135da7b113d2547800d8acf99f5e3ee2897665f3992cb47262a418cd9ffbeb787d74a4ebaf9d7773af25259cd5f7b24a00dc5590246eddb11210acbae3f7c5ae6d9dd6f126b5252edd763df58257219dd6f9d1cebc39a314b1448a9e8af7f054f5725ec33fbf36337d0ac2f054bd7a372747eec15e6c00c759cdd256228df0a5d6f5a6147936b90792c9e62ed635b04ae3d8895ee3a2e0db041e2a63d9d13a46131ce9e0a05c6025729c54ce6ecb139cef5cf0ed95d51c98d77f4fa4fe3363b675dc25ceab38431b88bf9109a7bbc4f41fa906af0a38a782c8c0a09c19c81f91e59df3d10ab26377c2b427017ee555b5ec5fb75183613e1aecc7e0936846149f57be90d4f7f26f2c893bfcecb13be8565a71ccf7390a2f5e7a2ff69898c6dcd878b55e3df532d593bcb82be3c14e38f5967f44b3e7309aebc28f8d))))
(br 131
(pk 9 32 0x38805dff40ba73182ab985b6f5becfe72bbe939b659f7698cc709260b4b96692f29ea0b2455fa462b67f147059665d34ef478095cedfaf3c386f6d948f77b9c04aef5bedf50dd88812c5055345153e35df70f97c158ae226bec1f9818e3c2831f9cd82d9535962e0c59719dc80d25526582cd45c63864795db213013fa9a39158c6837abe8ff951cd2c3ef8d3c52c087847e2f3254d6cb8b2abc65bb2d91e61ab8081247057de5738edb4ef95f3a42ecde6cf9e8e35e5f2e4e6f336bb569960f4d3fd84c1b65b89842a55e6e5973939d56d921b8b34b37989dc9fa5dfaa37cd9ea775596d8202f595df60a1f7d77c3f3d1991d9f258121aad07b2fc4e7230faef83396cb1e355582c767f5b8140bc527c26351d90cb869419a4babf4da4b67969c84db25577d1bc72fdc63d38e427757244df06a579760aad6ecc90c84fe04a22ec047e5f0fe963f57af7e4f)
(br 105
(br 123
(pk 9 26 0x9f7f38e5e659b1e893996c5303baecfa6cd39b336da496eba4c53d789ff64945b473b17b526612eed08049d4213c48a9b5cfcd242133bfa89bd25374e24f6195e4e678ab3e46e15def50efed7b1c884fccfeb8ae7167a969470aea58acf93c7e3314adbaeca3e5d8a6c4fd89d3a1fe3c4f523fb2b0415f47d48aac16b77db1e97011782dd053769dbd333cca47647abd1bb1e9d212ed1cfb56c144c0e5379c291237476efbb73b055c238e50776239da2485ceb6778519d4ddeb3789a933a0cd9bd5f657f10cd5e76146ee199e018762661af52cbd39001a9471dea47692c6e13f3e90fc5b46f27c0e40f758a678fdbecf9b67f212bce47feb8eaa14733f0440f9f1713a86244767c5bcfe719bcfde69d05995f4b6ef8306706f527b9d82919fc8512763f84b9)
(br 111
(br 175
(pk 7 24 0x4da391e598ff5ec7af65106db59bccdedb337e0913e69d3bc47650bc3d756c5b23caedfbb84d523d8f03752c6238110391db4298f3fe01c5b3eb9c8f4ab2caec10537c070bd48e3ac6511cca76f34e936fa3552510111c2830d6d831b43e7371d80e78e52611ced807c7252bd172458f67875a9a834241d782f533)
(pk 9 32 0x4d8354887e76197abec8ecde11cec9362674f73bf80a758d1b816a06a2fab752af02d0e9f41b85ae8dfbcfa0f2681f0f7dd6e07e3c26b281ff53cc67ad46e84d059723509923bbdfcf5828aff46d4f2bcd7058096a58fe24cfdad847279db9b288ff12270137b59ba581da06fe95139c7c446666f770e5268dd8c9b03861dabccdebd97bf330d5df6bdcdaeb63cdb26fbc4bf32b271510065a1d75e69ccc9dbea38b4769b9e61b196a925edde4f897f6084f3b498fe4fe71cf5e3f68d95efb0397b3312e758d1b8d1b40e1ffd29f1aa79877889e2a9b28c8bbf4498fd946a6d8efd63b7f6f629f517d2a9986926047bcb4518dc0dc1e393bef62d026d8ec4d26e3f207471f3cd4f8e42604f384bfaa1d5bb897acaa3076daf328c6e61d0690395cdb7d06e79f384e01bdba5d5b5e2a926d4b8d578e5530fc22132bd94404b6d5377bfade10da1faf56cec019458dde4b83))
(pk 5 16 0x25bed3a42cf25c2454476ffeb745b21c7885726d91da24f2f549868cfb6571)))
(br 126
(pk 6 14 0x1f49bf8d70980b2d9e47ae9dcbaf593c267f527ac1872b34b64b0a72f5955a71d994fc5b1c91c018cd8892ebc47d9)
(br 175
(pk 7 28 0x17679adc33ea4231c351e79856ca4e76568b880829e62d9068f84db20dbe28db92241aece3b2d2523b6b87c8f66b64df09b28cbc2137724a62ae0f28b32c12456e6546ef32ccb7f4df76cfcfa0f8cf08502c48fd5b8464705e24bbbdf4becd09a6dd991cec3f023b8ffd4472880aebd416bc4767e195e39144e792e161bfe91fc1b6580a74855ee2df96828ab11)
(pk 9 26 0xd39cefb3d312de072e4891f19a38beac9662f68f3aed75c7ef31547a29a7c23999723e180c973a00d6c7ac3fa12ca98fe6c2581af337bf81ee03520f7db262a662331ff662783fe6af7d866be019288ec527a43ed5c264b3d0798bb5ce8452126b7a738e057d27beddbc062d968f9cf86928ff185c9b3766f3d24b38e735bbedda91a24934d9fc5c9fdd74ddecb321babdbed8a7a0aa68b7934e97c3e62892fd9ed783d0389333ef64bd2693f02a6d7212fcccf79afb35c411159c52f6262b9f9cd68af429d2e5250787c7f741533f627993ccc4f5df38a5b47f7d91d741fafeb9a5f65983d9321739fcbe92988fc7f6df681b2d7382b0ce397d251faee3ef862314215c2693bb07fedc5d73d3eebc49f9bb2cef81c47773f84b39beee2c2b708d23efb2662dfa073bbd60a9dba23ae5ce0f15)))))))))
(br 155
(br 158
(br 132
(pk 9 26 0x4e96fc6ed66420e9fef6684ddb6c83d6f712de8ecc97b8a048cdefd12deffa4af34d283cf762f7cdb0db8c7ad2f2831aec520ef679abb320349df22f294bb157b768b4f48f72bdcef418798f459a68f11f0c9ef36baa9d0ed9acf89a3e8de6d82ea35e87527c0e319b5cc32044ec2569fbc2f2907e457508d8fa765c128e78794efcf92b062785c36e325fbccf9111cc8d81b4a72824147cfbd910f865db5ea555e41e2ab8b45777a9473952ea531845de04e915c95c57bb34d21f25e959140fc452e7ecc685abde7782658f4ee331e2f0d570df24eacc5987cb8e61734f1bc0078cee52879b47518f088eb346f0eaeab5905d49de2f10d972ccee0ce81c8f2ab144aad79c26317b1e9f820eedea5056f2ef959ef7f1e67be30ad3aaf2394b148f573195c57834076898d98c1235d23665a723bcb35b2a5307882e297bc4cffa40f9ee13c6cc91d9ec50ead3612a949defedb41)
(br 162
(pk 8 29 0x41ab954caa2caf6bac2e192ba55c92385b88366d8645e2c81b3ad8252bf81d1f49f2589af3125f75198cdb608921925beea31373e2a9487505b14b30346ad2fbc0e3050396a91e2c9482e5708e48f9a71181acf16aff892a316b264cf193198ffc230f98dee3f71135634d2694191853f9553fdb5575832d2ff0740ce10fc0e3552882d2ff3dc9a08c1785a0a8df70cab91a0f2095ca49752b86c571f89a897109a1e7a631ab3d2e5cb7b18ffa7645168b3d460b696692ecf41ff82ebd13)
(br 106
(pk 0 0 0x0)
(br 192
(pk 9 29 0x5e07bf8e7e67bf780fef9d652ec9c433a5fb3bddc6d81cc67e7f0c81a47b86bedda3d63cbddb05cee81cbda511b39812bae11dc7c4d0617dc3382135ac505c5e82dc9eed97d90183c9677678594a0f6d8f37f5993a593bc7244dfcee93e5ed3e0f6364cdb46b6446c097dd0387c11e105a93156f0292267ec132d39f6b4267370d417dce48cabcdaa771f6820e8ff198d2cf731e798f6787c260d48c3b9543e81c1f6938e946096a84f092db97d8e68e0f16a9246dd398464e4859ffbc3fad529f1335318ee0471f9025dabaaeb1e88e61c6e2f204ade636e58f05bee513f9d8fcfb9aaebd269cf3498fcabd9ae23f08891c7a268facc69c2939f8c7ee2732dfa67791ebcc611e6f1b2833a20a740d6092d9eb33486df71ccf4f7026365c3491f1f9b68de0748f0ffbd8d7a34938d844411637247cbd80e2d350fc1d0fe5f3cef4b8cdc9766f1307fb6a301e0ff785c8f64426ea9fd2e357b8c6778fe9034db0583eb48f0031fe793a6a0f85c5afe2d4b0ccf5460d496b5efe6779063f724d77312f01c6b3de0d5788dbaa04fbdfcef8de67debb605dee07fbd1e33c7ddb3ddb6a3a53cc1635d957)
(pk 8 22 0x4696fd38f5d47a8de9d3b96bbe470b1fce5c7d3e1902efea2064ff8f3515faa1fa3816c6dda6d689daf7ef18a7b858fc49bd0753be5e073bdc47c52ef690fa37b1d28ef7f539c7755df1faf71e05ab9dd935191c321f1643aa949a77fdc53827de9d237223f5e9b6ef91d821f52e1097d21d4dac54e8f71e69d93bf944d25faa05d2d9f061c72eeab65c4db8f0eb1aef91cefbd05ee53bb071e1d54d571617558891ddf1668c3ea5fb)))))
(br 162
(br 184
(pk 9 27 0x3ff27227146d29723ff91cdca25f628f8ed9a83017f94d1f5280ad295d2ece95d8c8f4694bc4f2598502f8a4b7b9e51ac60ac57992c7f1d5c7b4ba40f4a47956ea0af9e3e551cbfd8a7f4714bc4491641506068f44187acd1bd4fb14feff01d210da7c04c51f7b80bcc8e970b8b2268756fd1a553fbfd27dc4496cf1b07c31d2bdd8a027f1ec24499437a4f8f73fd3e07a892d757923b4b37590055dc9a328d4e2e27d931351263f32120c7f92024bae5fee367fe2a54737cd24f82b591257cf25f5bc7a6d52d549f5390dfb24eba5fb14a6ca8b491d90a0daca57ee3dc7b90b223be2158a35e1645141f2ed9a7346677d1e91872af4738b48343963fb349c6bc4db241b4af8843e7b84d720fbcb4f698c86f3fe96cbb7e63ed6a5e887ba090d0345f0f1041f8ce78de4afd8bb4fb2327c51bed7ad65e74fe7c0b03933725fee538fe72dfe1)
(br 180
(br 178
(pk 6 18 0x6569378f5e50def72384d9a510440fd17980fdafc4cf208ea15e8e541f0bc28756d734f9b644bb78ec69a34771fb1c6c648651711b44ffc4af97135)
(pk 9 26 0x33edf95c7cdcbfa9457ff0991bf751896ba81b6e694ed8d6369234a482f1108463555307cf26ba27fa94827a951f2f06c6a32211195c261ae9067fdf714c9f1df1903276854fb4452a0cceb0469b8990beeb5307c823568893708d2b8216f0da0bf842b402233ce418d1d4413f94b1e7a16aa558f6a6356fc6574a7dc734e46c3f93e7f08cae134340748653e3efb8926a6c6323d63d27c43a226a6fe1e19b9ed29d63e3cdbc1e4b208339b4b5a5138f43749f7dc1f26f0cacc1a2183b1f4ab169f1e90d079fca7553c203d912e41d164fe86f51a944107ff993fbb455424ca2d2a7c5e95166827f887cb5317966f77f0ea0071041d468f4e720926474ab4b341767c962ea847aae3279d19a58a6d55314dabad29d0cb9c3c06a8cd3ed247349a90d5ec781a5508f09bf2084ddf73e8984327fbdd1b8c9a633cb49b91da9f5a470f0925be9fc244a09741ee2ed44b48764992f31851e8c31206d781fdc8b749644757bcdfc63d663d3f85c2d28f1718e55e476a60d84d751eaa871cbeb41e59b64895187567dc426333243ed11ce307c9bee9721fd6a8fb4c69646f988e8d25a746abb6f05256e698eea84411e828be2635c3e0d9e7c6d6f1c6c6422223686fc5fffb))
(br 168
(pk 6 24 0x39629ee355eceb49f7986bbf3f96451efca37f02e4b3e0785c5aa63df92e94df9f87a5e8181cdfb8dd1760734e3ea47ffb83ebba23dda2c2fb137f99f689dfc61fe7)
(pk 9 38 0x275bdccf022365aa3dcbb3acb55ace34073492fa37b3527dc5038a7c2ea5294083cd991d23289a49725f43790c7d5c575531250394a0e97af3629a80bb1be2d64324ae9ce347bf15c06f67254a4d0855de47b95c9a4366a07e702e0f80d1ff826d28444eba7d740e94f9cf9e5206bc90ca723a0766bcdc4b568c9d60fd1ab82bd19fc0eb347d27c7b9a93784653e320cf11277e5181067fce72683d7bc27f9ee1ff0de97c046ae2cf1327594fe13081acd40f46610f20b5915cf3df8114a6a4d7f9fb441abf89d6ae7e1968b0fdc26fdf8841f52b591aefcdfb1b12404e6ebdb8a03972cd725fe131f801c2e20a947fe61184a85f7f03817a314aaedff3b44d708ee72a9b6ef87c518d304af35f21acebcc1fc74abab35a2c520c83c7847f9f14a81c080fa35768ec83e11b950792c0f07d06539b54bf2a1d47aae528149f02f844d3f8921308de7f6611b6598347a11b72c0c9bc5923ca44d108787501d020b3a7fb05ed9013e80e320742616fdb7280e139d67f6b26928de1192a4d612192bbf1ab92fb80948755739))))
(br 166
(br 167
(pk 8 27 0x722bd5c7c0d0942314911b724171db0b07eeb844915f65ca0243782b57d79691e35de76f691c85ed3b53c6cd1f2de665392cc5ba81213399a9f10bc16aa693d013894504a3d907cae0b1eafca94a39cf98cd34663e20d7154f9692fc8e4a7c3ba3b78ccb8e265bd8ba73b677f8af9a7b4a3bab440b8bc01dcd198e240d612cd2a42e52df4f98dc7fcb79a9c59f1cf6d9a34e3ba8efda57b1f7c5abe3e6107c776f0267692f9033d97)
(br 187
(pk 7 19 0x3c92c3a93776d1a2de7f63d5c1aabf90ea1e5e88c0d97ddd9a4b812a5d4cc7bc8994d63d8aed890ed6f44c8ccdf306be6bd2abee2bd2574e919a76a7e49553893271333b52cd4f35a2518e54a263c8f9a871caf5e4b0fbb5fc69f18fe6a13b78c72ec10097370798f5746f95669ff15685795254bc3ab342775)
(pk 9 28 0x7709b4b14090677100be9026bc72a714e510eaefb887c7283c629d5fdb14eaf91869f38a264c7c6f03e833f954823b1242edb316ea15fb4f23e24b4ceee2c2332e5932a851dfda970f892ba817fa94410d3635acc8cfb59aaf5d40abe5125954fee2173198bdba5fed9f31db3b9d3c9e83a86afec55eb491d8d3b6f1b38dd539bc8d46bb532384d7a390c83683609122f31964da51cb82c6ba957a62ecabb532584d2357b32c7a74592fbb635d27d7544b654adbef8f3df8de169de5c090560b654a635f02e3794adb09f10cd4a63d28df6f1c65c08d34642794a38d77cc5472961bce5ba98a6ac0c61c52f0a3edcbd3e31cb8b2e523a74db46f05b0432aa0c8b25535f3b25c0b02e1bc323b5530492c20fef3340f146b541e591da5f4e11bc7816f461a7f95820b80879e9ce47634e7279e562ade3b79c1b041aeaf36b14b4e4778cc1c23cedf4a799a80d5f572de0f4ba4f8b2190b25c0ea95ca4be9c1417551f15fe57a0baea8d77c7200d12128beb59a1c8b6740abfa45f1cf1024efb99990eef74c39133d95)))
(br 132
(pk 9 31 0x3dc6426edffb3783c8e7fce8af8c19a306654ff3d11c1d669d5f325833757683e554bb8a8cafcdd27795cfe957551bd120696aa8f9279946ff6e5c94b8b2cdef8d08c427cdfe13289cdcead1b929744d282bf7fbda27fb37aac551846e4aa990902f34db09a4f81d6b295519dfe66e792a562b491e7de3d46f70d0374a846e4bfdac8a4a8dc50d0128946ecdc21e7be875da91adec525d0d51bcc920591bd50eae57179a56073fd1a517984c295cc268d5566af8bfa40482ddf6d29af3a6694715f140b9d67f25d1a2f46f035df6f2beea28f4f69c51a07f99ee79733f9e98c5f5702fc9b9af3cd8c8d954d9a63cf8f779ef15d1c972a9dbc615f1ef8c16cd711b78a975bd68cfbde378ef8bdca867f1ea466d23adee2288bb6cd4bff80f849483a3e170f22f8de41c2b78abc496baa0776dd)
(pk 9 30 0xf9ee6a5f42585db2892c26411ef1a04e368c47e269d7aea551fcf43c81724497f51864ef3147d465f23c33da1ad283f7507e3420f9699eb891a96258f7ccab2a76c76d9a0f71391240384edb697c35b7817c50cca99bcccc50ff692be6d1d236c8dc1d0eabace65f34a6f5d435af19be75e9c264b15e078954af3d7992aa7770afe5a546c286f3c9e9cddf28f897caa2bb260b82cb346b940d00671c236b5128491c1b9e74c3d539c6ea4b9d1e6a51f3ccfc5a7240e864be5544b3e3e6fe94afba8aaed2555d7b027485c3cdee0884c8e83ed68905039cdf764c5969cabd52128d3ce95378ed0f01688b205c65f73133a6f0b05caed397caacf8fc7c86b0aea4b23937945a44dee4b262cb3e9d25947cdf7419cd5e1ee17ea9dfa344b47bca70eb8dfe2098c41021795708f892732554aae367c97dcb3005ab97a1740697eaa07124c9e10082e0e833b92fba94e6333196b157c3c08d551e1663ea571068398dee27313781353aa02575283f2ee4beffe0103a5a35d4b6f02e15f685ec5ba92c2bd2b0bee4101d0f69799e8023e44e14379541e38e0b904f83d0dee481213366ba92c8f69125f7e281ce6078bcaafb90d40eb97f8838a06d1dd)))))
(br 110
(br 131
(br 162
(br 180
(pk 8 24 0x638e9a8c787155e6920ebe61ab660bb9df451e33885cd71b3128b51dcf95f9123ac79e2bcf60264b4ecf84d72064b3136a65773a4fbcc1efe33d6f192d02fc4bd878a98ed9133c1a699382b918b537b5367c7ce21f5f08e87c671a74e6e5a3df680bb6bd7912b939b98ba673e3064769503426654100ab89ca79b0db0b8db20742490f82d2805c4c4af326d5d6f6a604aff9e334e89ccac6448f8d46b8111fb89a0b094ae2d3daf78a2d4dffe09a410b24e0f33e95df33cedf42603362d7995d8f7f1ae1f3d)
(pk 8 30 0x2d374a6920752afbadd820a027249c8f53eed4eb1a3a0fdf877f17195eb5a9a940073b3ffd027d5302e139b57b8e0113605fc643db181badc81a0ddabe7d21a8ea940233038c6b5a605e7bb47c1a493a2ed4dda59beefe1f05cf83244b4c7d91139fccfe78fe2605c4f37c4faa70b421b7abe3a7ffa7fe7adcfb4625b6663ef906efb3d7c4374e81cc6275bb1ea33b23a00e31f38c9460b651a8b47f31f3b4e63fa57b799f0669ce8bc14be3e05898c63fc4e25b9f0d49de70832cfdbd318fb222a691f697a24f1a3a35099f75313b89c70cb3e36dfcf78416b148477feaf9b4e97c3e10bfa553a62c105c2e235df4ae7a678e705c2484066d5e93e430fbe97dc47b768d40f1cfff36cdeef8ec7b130327bd4c75))
(pk 9 24 0x36605f3f12bc5a16584646abd14a6fc65bdd8cfbe71918b7e27b0b2fe1557a97c7ca1fe5ede39f8bbe972fb3e831f1546351e1efb887dca97ed3bc9b5702f725387b131d4058095d84170fa0d68f6b7ff8aeefc64badaf0233663524764f857bdd4c1cc1f6cef12b88c5c76f0be8eb949defb160fb49b47401c77d7b663ee86ae4fb9a9efe9477c18178e91ded17f5314cbb14edae52cc6a55eda98f89b7787ca34795d760971d7b8d97b062e58cc2bed382ce7da31defb65ed5f4a610205dbf38af6315dfc7b474175d87d6f5a5bdcc12c18bcc476d4ffcff95fd15c1454dc4725f629489d4d3117b3eef8c8c248527da6274aebc8283678ccf420ad5aa516e2e333c1a4b87988bcae9599fca578779f4d31decbb4b29674af04ab45bce41639b15fe6cde7a293ef7b1d198a1f29c75168f54a4b77d9162b989563cf8320fb4c5139ec2b98fecb875ff65))
(br 123
(pk 9 26 0x3c97b3a9b398ec61a4d817f4a57f91bcc244f9e138ad27c145d63c9ebcf21595ccc9b795db29748bcd89c288f542549f77d5eef3b1944ce36e695ff827323361d4593bb14e60f054494ff925d333df4fec507dbd9f26ef59209ffdd544bbd2b0998a10cc424f377f49e15a4f89e267948cdb26f49f0ac2683efa5677ff052126526e159cf3ee23900c9299200c66af0bb0a2c89c2b63d9ef2653e95549f55c15a469ffe426be6c0af2b9056af771dc3c3aad2f5e7d64e9eb833ccd94856da4e94af1f4f3d4d3f89c1e67bc9ddb427af03fbe27a12bee827cebd6e383d125903cda66247c6c1e33ff1660f7ac14ee89295d274cc935f76c76139b4e4a699f24a71f4d233fccdc5e4867433ba034ba4f5f6f0c364649b01923af0781e2b5a2de39ed8ea495373e97d932bcac7c972ef6cda25d9bd3c9c0d50ea837552319f6d5c3ba529dde52bfd94653fe5edc5cbfc4f9b0519a371304dc58508725ca6e25fbc7635c84057546df8e486864f23e0b2a7741)
(br 143
(pk 9 24 0x7f7ff916bb7bd769d31633bcf6ba020bb9291864d3e7137fdfc9e60c165f7684e15bc8bbd1e7275e32061ae9bd68ed5a2c8b4179561448f6fbf795ec76f06404eeb7b0e7c7c3f9aa59ff36b739c77cba0bc98a6a4b1d4e71cfe4c49b69e7ade3b5798f5ac44e7bbff26e019502dd4b8b44066215bbd2a5796c1913e39f2634dc5b6f2df747c5df39a2cf0f3139ae44bb6d761d4f62f745bf634b4afe83247d78e05638d9f18d8f399e0d0c74e468b98c3591af48f30a4c738f9643aa2fdab3762218fdf937a8c3aad738e59f23cc59e263d1bc66cc320684cfe3b69bcb68069add07cc46aba7b0b35e0f61dc243d17035a77140e951cb3e975d9b3c83f2a3f858fe67f91dcba2e5bdb4aa2a85b847cdab731c6e21d97bcec98ea2d0345efb90b1a5574260bb4ee2bd9b12e3e15044b92e266a4359f2e57a45c2c1406bf8b2a367aeb9df52d3caf1d507852702e30d53df5de6ccbb910f7173cae9cd724eae979e4f29f9e5d3b9fdc343da4df6f43bf9632f1d3d17179b4b27d0d5fd2d2b0f26a393997c3c01a468bb4d5e3b9ecdac44ef4b1d41f2eb3c1a2d12f18923d9ccda1f6f03e9e0ea6ac537eb)
(br 99
(br 152
(pk 8 20 0x3d810052f77df275892eb366f09fe93e142020147986ec1d58884054803a69309c3936af566c4f8a581c2419acc3d9bda98f8c15de12780428861e655b8751cc6f14827524ecb8f84e14430f77c9d4b0ea606c47bef274b5745616b6af657e9db5ddf198e599c64eb4bb15b5c2d9dcf92f9bc963bde89a4bf792eca05b12bdfc771d46397b73bd7a0ea222141f329fd6ed380e6a69ddf9b)
(br 158
(pk 8 21 0x2742641aecc2a5a7c79763be3cd5888c36de5eb9c355df0992ccdc345dde8bbcf2b8fbbe4358aaeef93ccfe11ff4e73e70d33df789816131ffbcd496b4354e83a8fbbe928accf2760ca7494266492c9bc4916b683efee70f0a489b15859eb4960f938571f9d60669eb2279df2fce73b1519931d69a7789da705c26571ab1416a30753dc6f33c91b4ddeaf46f5bc7cbb13368cc1f61277ede857ca07516b9d2b8aaf678f92ce63947db377c4929d6f41e318d26307261592a4e5740739ad67dac8e7d5698c72ecfa9c0fb71235e85639dbd69c715357a8f9ccde173ba094a5edd87572be9fd6f9b1b40747c1f575e9cc07e29cdcd571bfa13ff)
(br 162
(pk 8 21 0x71b6a6ea98f98cd4391302fa63f87f9c439b07f0459315bca83e324b078c51f5d12f89a84dfe05bf8db4afd02e7c433f96a94a740fa197d8af416fa06f3b53c201695bb84961331291aefaa507984d4f61b72a7f07c2cff50e95da73120a071379c149c2709c0d5282e3e17e9c2633e26575d5bd8a1f350935bdf093353914fe7f387b4e82cb3616283c4e5fcde0a33d744e13426d3241f71ddf07a0a6c2aa089c1e4ad1817a571164db8cef8aee738dd1f3252a044de36f15a99019fd4a2484e5f52892403c9f3be26044d704b9bc6bfe2d3f948861ff65c4de0ad8c3c8f0c8098b5300b8d28b566df475)
(br 172
(pk 8 25 0x27574ba037657cdb198d889bd06c61e6130f782e63ca3161a5029247f60aed3aba3f8faba0736c8f3134929d3693e73296b2268793a3957b4cb466bb39b532c93a7b059c26da11ce94620ae552fdc491dfc26fcfefb83c7c0ca8578063e3a8611f7fe3c0582c0c3d8106af45980392ed1b01a2641bba71ba683dcbf781f4219c8f2a8926d8751658cc436cb8dbbbe52e8b2b79b6c0dca69d8acdc8f928bab5de12e3e950ea89fc7b94a761a0f87233550653e30a9a6f0f1df166ecb7b6cff424799fdee707a4a4b639b43)
(pk 9 27 0x7c2cba0b21f8cc655464a8138eb777d2e134d82f13ff04c597f0c63e1ed380747ee8b253aedc4d98083e579aa6f03e1e71cb977ca716587bce64a83f74b940e6cddf463bd27c0e865c924a020f95066378b20b1f69ce622263133be5187eeb591a8b3fe078d9f1b703d2efe015e8f9dcab746a0f957fc1fed0ae17c61cc2fc9308c9852adb02fca2c8aa160f9df7f85d846a4dfde05d468de6cdca731641646f0224ee472817f37295d64a702e01c277b7274efe3e22267849bf1d477738ef6eff14f7d36538eefb95ee86a5f0c972ff29d6e24af42cfbaaa540f859647772546fb8925bc2e03de7380e9c4b89c2be74aadd75fc0f1aa9475ea8da00d8a3307bb4afc62084f89c674efaf9874e69c06e97ac43fdd50eadec9a757ac0cdb0795cef7614ca95453c6d43a16509e502e577f3323b8b2b7a5d85dfc61e5d9fc59079a90911eee49bbe553f80796e8aefbb09fc594b858f86a3ac6e5d395fcef3fa7582dc97ddbf34f08f80cbb8b2e48fa75bee4b40e55ea859d64efbfedc1983571b59e772bb4e26cd03ee4b941d18823a99f3d880d064ded38b21d454d5eef35d1)))))
(br 141
(pk 8 24 0xb5fe9e02a5779de95bd2f4e4ff628566400cca6d5e898ca3252e9f9f3bcdabe2bd68c078ad6715fe9ea57784cff6500d549003c45992faf1d541ca7a56654a9ec4277c7b32b9c278bad1cdf1e4cc20983a80f3b4ecf97d7a9eefcf0daca2f050121635e389ede368f66d995992fade170974f2917b1e621282ee74aa95de63664b4e7fe7b28090c94ccb1dd0af6e4496fff0105a07689b54a9e13f111d4a5ba4af79d83af2984da5ac8f1)
(pk 9 22 0xbd4b8295ccf03c9b98828bc595d0ac00749fafeffd12e1694d6594575d699682dbc274df93fad7a1352a57be7f2b8c9f497d157ae469898d17f2963d464e61ef02978137f13859f5cb95f744f5713fe95e2f4afa20a13ef885db2f39bdd9db2f577df12895d7b29df7d2163094cac4f6347ef28ae3a89e7dbb05b94590ea19738db09727e9fc3a8ed888f61587abdde25e94a55d99291abd4875e3639c1d48997ede033b65e7d5769849adbb168a9875430af7717164c0c87888aecbdf1a6dac491b4cbd494c927a8d8a1295c2220974d6976ecd362ef578503caf5795992ef856b45b8d5e0b6fc64f798db447fbd6645e6d315d92eca2625ccacde2ca792fce95baa02a37797a129a626a1d5d95c29ce85ca4e24652af7be9ed33175576ef10963ca4918d5ed8406ae4de2cabc9e1d4a569f7e36ef73a4a3beae0b2794b1ebae7218a986a8b21d43ce7623195fd09707a795fbeef75485916655ebb5d13064caeabbd46e513cb24f9e52886e52b91e22eaebb76a557b1fd2f65629eabbc651f7151752f6c2b57b1bcc4973cb9db0a078eb6fff))))))
(br 165
(br 105
(br 131
(pk 8 29 0x1308226843d46248bca281de6d94f1f833fe27a3c0bdfb94a4294f179fdacbaaef02fb85e6dfa2890e6c214f13d8fc22def21b262f72a56520987a6df7118592915c3d2cfb990a53e2e0272ed945ca53d994aca2ff40e02a31cdfbd934d94ffd476dc4f6503caec9bef4a3055e29d5d06d34f15c336eea9935bf78af2b1aa94264b84d0e785e570a3fb94368d5520b1b7eb727790d23dbf519a4b0416b70ca379b6ff1fe971e617d2c982aed937e28db95d823b21a7865af01b851c8a446faef26e5e08c32844131586878c39ee227ce1d85fdfeb)
(pk 8 25 0x118654da24b51d5bfda890948f41f7718d473c51e718fc98acb4e6a23b2136d27c8ea19db0fe3275d563c72735b8f79c1cfc8f547ecda3ea8b9e6cfb770f1dd8d3707d1d958fa3d4b8465732bcbec3d797db9d3db9513badcb795d292c26630ccc79dd7ad32790cfe71ca36a2e5f2c069180cf1d688a58a3120d563d49e6f1c843f1f61f1caf49366442aca0fcb115354a664ff18d73c9d87626cf3194a593bca1e09cacd40f729b6079dc51b73fe3c91a19b414e5fa0338793a27bc83f05b9c66d8081fca435794d8904dfcb7778e98fd31fd3a84b7958575a7d95f1b9457d3314a5ca0bce76d0cda097a6e44ca7277322d4dc14b7794b7d2de568bbd67b))
(br 100
(pk 8 26 0x11b260f9a9b329d6eb37644b9005048314e8226078f89e7de35ba1b9cc7e6a0dbfa83bf04df50c03d93e367329e12fb9dfb70a41814d52d9be469fca094ff4c95b9fc325f69846ef8d49613cf03c9ebd1050ca745ddb5b92db428d0477fcd9301fa08d0df73fab9df1376a460a20e99e52d6ee33621052d771898487e7d620feda2bd6fca4821f1a6edc753c13025ef79067709b661a8529c84edfd77c27a084d5cf61b5f7372b2569b0982bd6b7699dcf443d4c36cd84d78e91b4e0233609fc9bd3e7109e6b56ebd94ed3b344113399b4e73d23ce779a91a9f79f2f696d9712be0cc57dea63693ad309c1f68d4feadc85a7398461f258d483ed1e9f8b7d661cf8d)
(br 80
(br 166
(pk 8 29 0xaa53e0b0fc98bd8228d865c6ac13f8bd5d7a2f7caa8beeac987b0455ea8aa4923ae52b934c4624ed964107cc25b612674f188ed1d79b4729db2c83cdb8da6b479574b26e798d566a568d29f09bd8768c16af37f476c7120a8fd7f82d9fc993725cd4ed9ca83b36e212baab8129b49f76d9bda1d836fca0a6f1a9c1adb87e378ae95a117c1ebd67db26397399b4d64f646e681247b455e0d8bdcdf235d4c0b5b975d977)
(pk 9 26 0x18484ae9e77f01bcb4dcacd6233627a8b6627cea567749f13cf4b40b5ca08353e29b976ca8de6cd0f686a78fd27dd53099501d9a5ad940e5721aed399b3e78d004f93c7635c7fe5d529d75a46572172b534adda830f71a6a4b9b21e651c32e9f362bf91952ce64792fbf105889e7b2e527c4f353b9cfa9e446219bd0d4ee1adb91ba9a5cd4f3c8d3531acbe1353dffac0b057c32e1908683e5da9a3acd15c64a4fe93efb9348f1ae02e5e8d3c97623ccb9aaf5d53bff8c661ba862163d3690de6755ecd23bce3546b534f1347c7acff9b2595dcaba8fd7a1fc60b0a20b0bcabd363c8fab90c59388aec79e9b0f30abd9ad936a6f32308fa9aa93fdf45ce6664f68d01eaed16127a4ff9892b726d1a0f2faea891243da0a1bd1d15492b87905364369e3235b42bf9d1ff01f4379bfd13b7ee1e0b0b30fa7c8dd3134a757448ae5e7f9524a43d62f598f0459126f421c6a58595187c9b416b226892d931f130e89cd6fce4ad3644fb34a55ed32035bb7e3ee86a0a258ca712509ffa9fd))
(br 126
(pk 6 20 0x2792c265383691882a74eb29092c057a20a7907ebf286e3bfc8533e2e12d88d7af42653a47db3955d1a77ea611feb017d94e7ae342bf320fb52b)
(br 85
(br 152
(pk 5 17 0x1754de105a379662691e42737d8d11eef3daf4fe0ac677)
(br 141
(pk 8 29 0x4db26c0c6ba46a695c4c66bd29c5190aab9fe9b443e4e38090c8b88403327f404fb84864df3a79ce474e3f76fca1b79d1d0a21b97ee424a2b326d6e4dad651b4118dbce648767b1f8e7c627365a17b36432af38065382342d32ce24fb2d959cee50063d85bfdcd8993d9e6d2cd178d04c7d51c671d2b05698cc0dca7212cd48598986ab0372b0eb595b8b71e09b28081bbeea569b320a8b9b4a5125167a1295a3afe2b9e91d77)
(pk 9 29 0xf63f0958f794bb09fe26d9046d555c96476f59e791f0252b77d2823ea94a3bc7eebf45759b533b84bb7652129c2c9093031fcf6cf817c899d5f366a75a3b6e5d54e29ef496576c94fa3ab752b44daf2cdfa2ba3a3e68cac93e132baf4090fbb826049dcae8deed82db2fa1f60608d3d2b424e92f53fb0bf8c9b0166d452b19aea572799695a64be71b4acbcbecb4eeb373d0144de279251bf9cda51006d3cd8fcb33fc8baf84cb34adcaefab87b9902bef138a58da5f2d64dfe59b884f3d0663ca593650144ca766a0c134f1aecfbe8cc3e4b2cdc7ec5f736a60b44d069e59b036b2cd64df4a4c794bebec01ea6049a9ce92cfb9905368ff1d1fe56653d86cdf632df90ce3955d50fa2ee502d465941a95defb85f4f570a2b42984fc29ff65398a52baffd04cf7758d)))
(pk 9 32 0x2d8578e624199aea4d992c3a336a636b1755f71fbc87f93fa73f7897c6ca31570c66d7513195fcc789efe2a6d341a372b23f19a74c58fbe4277b8e145c75baf1cf403e6d3c64710f016647e62918cd913ba0c1113b6111327f5e6e2799466e3cf8cae2a6c89df83ba909633123c87c82a7e4ca4dddf768ad9a2d6d3882b33424f52b1f2598f05629ba816015ae1ac78c7f391e436fcdb011f95d47843f65719b274cc131d96f7c9b0cb647e137152a5827069e4da94a507de1d8f57536dfe83ea86d014f53984be7f4273aa906df9953bda4eb26319b69fae34c2c98cc16ef03fc95484fd03edf1809a360cee5292f5689fb92aa89cc5aa73722b0ff4c7b5414ceb6b725ac6da0b36d7aef39bb2264b32e52ac2477fd0c8ec2b088af9cd2369c3fce6997c019365f0fe3419cde46a908db2b0147ce30d53cad0f7ffd6094ea531aabee9590864e3ab82887f1f385695909cc7eef95d234dc9bcd3f9e4e7a3431df6e77f3b0eb4e71c7e1f07c2ca74acfeca03d5cf432b0cd8ec4cb71ebb89b6e5b466538ec264202558d41))))))
(br 105
(br 175
(br 158
(pk 8 24 0x319af6ecfbc91c766da4f8d429c7b1bc89ffc3581c07e11f83714ab92f468debd05c0bec92e33c3fd2f2139713db82ce136eae3515dc725c64577f31e5fde1f3eea30bc1b63d3ad6a9a073fe12efc95c170bc3db2009d32e0da6de4db134c9a6c0e9ccc7e4db06ffcd2173bd8d5cd2491a79744b03609b60b82f1f0928d4fd1fe7efb2b057e4beff5b21785d46a1d0c89d1bf726e51a14bbc6a8913db82f760f6338e190f9fe94195d8b277079445e29c51384c47f2611f11bfbdf55db9e7)
(br 166
(pk 8 24 0x34cb98fba2364b9a91d9f41af48f03b2a772383c590ca1bc9547a8d1ae4b48f8ed9dd29762e2be5ca263ffdc939985ff743e2c91fc423b6f2eba2f6089d9f5e95c72820fcac4dffa0608d139710997d23913dbbf92e69db6a725546143f979a42fa30bdfd44a3ef36c39a3b2f7669c13496a3a35476cbc6197134148f025a777e90f309a7266d9868d820fa689bc6c8f93fcb2212c1f277aea08b32a53e049b6a377bc8e6dd4a95fd09d8c7f5779d9)
(pk 9 24 0x32a36129585e67303aba9569cae69f9e725c570746115e0e12ba5cf9059c257017dcda40cbc2f73d2647ca527591dc68d23a1bcdb275f7808f8fe8184cd417f7a9c73c6807aef26690794e868b8e48207f3e134e9f5d9ff4bc8ec820498bcf6e2ec8386ecb9dec64307af4db0b9ce490a217e0e17fb3277dd8a2fe3b05b89b62c80de111b45db28482e1e83434c17f9fd1e18d5f1a8ea6cdb0d56065e026ec628ccb42b5dff73af4176ca0c3c0f5cf6c23e34d9415223c1fef067850489f519b65ddd7dcef0f9518726e77136c8ea37fb48924bfdcda7f0a16a987aed8f1aa95794e8824a879491f911e7eedb14718c9c6f792a53cd861bb23ed5343086c0c66da51469a67eb73997236947bcef4ba9c6d28f934e4cdcb930e647c4687923136edc9958488216b878da8e159f77fcd882a225c3edc2a607f9c691b8cfbce27f140fa3022520f5e8d5323d81bee46d362e63d9573194add9f4bf4d967a128952b04a4cfe277e4c2677398b2021189c6b2b)))
(br 180
(br 158
(br 131
(pk 8 27 0x2b739ccfa69b693dde15b3e8b8e67b0fb3caf4b1cda73f34c4d3bd691c1e15ab22089fecd2af3309e94ece71fab8765a4f3bc9cd246644e4df6a888778f2bb6d0fee76d2a7d8750901bd194fddadc46d1273bf9a436135f5f6a35bee4ae2d24cf8fc98b45673d286a662cf041fabd9eb5b63f89c73752d229334991226978ae1e57af651778fe6fcc13a0336b72c7b32ef1b537a42b755f639aab346703af31995c5497783cdb239684c856d924fe9cffc219c5e7a47c273502d4e696c94f79a4821e67e6c1f2bb27f46c9a924d3fe12694c2209783fecd2711f125dfce209df2afa4f08d9789afb21bfd4a16be4c4b0f38f1253e11dbe3)
(pk 9 28 0x1b2a282af2936b3e3f1f79309a4f36a6882c7a9aae5646d751333147e6a0fd44c6279d5795cda3e289ec1f0d54e6d7982bff19a4cd3899252758c3ce6ff24d238dc63f28e4d9fe4f7583f69d8be43ecf36b2267cebb676c7ffe893ffcd9f5a69c5c477d289e7187dde13e706a766d44b0b4de6c6474b199b9dd80ccc08826a0bfcccd3adc626efe8dc417d84c83df4f46ffc6bb4e635ae6aa94d3f389c9351274f64e81d19b68208640d31d0ebbaa98a4b2bb1789cff5e04ce9dd6132392cf36453a098b5041e8ce6bb3cb752c65d60762e02709e64d10409fa67a9cc3eb04f9c4984f4e5bff91fbc76c6bffa2e473f92d4a199fb4e1326ee79197785f46bb3c9f912bffd120b40e6cdb90fc464e883e6951f02cd4dc8785e0f3f8b235fec355d905f6ff1e383cff99b92acf48ca2131f8b235da72dffd83de30d07949fca22644b36a46268773a1af93271ceb5a69b93a0f037578f6ff1035a7f498968e21a3769946d43a3b03707e359e90fd9e63d4477846bc1f5646de29a44fb93bfc8a376a57d9760f7da95e49e27ff69d9f099cc67da7b9473d))
(br 172
(br 166
(pk 8 25 0x6d63c3d2ad387cffa4e6d3630bc1fd31a29da717a558e6c53f938ebbc8eb1e24a545e4fc201eafff76024fe17224177552a336e5930ace68ea6d8d042cc8da55932b8cd8d775e0ee9f10412390d5b713d1d13f260b812732c8fe4988e415d62ce3f231a8e55098dfee2391ede6891dabc7f9de930ca9131d0838b36694dc9543744f2b9e74e5d68e1cb8ed72e4e2a269f64d3dec094b)
(pk 9 28 0x3ee3bdfe4373725bf074bd8d71d9b364400e0b2d5227d468b92d874fe9e7fb9dc42e06c471f60e3468f61e4207b6d759491a5e695aa4241a77a581ec774fe2bd74a769a1b4e7325856435de7f2136eecd2399f80ba4c99b642863e1ec5cd20d2583ebb3fbc856868a3756646abce444a885c630f2e9b58a0fc755e4b61d433ff381177a09742f2e835de69c66d9a36e23e62b891c720fe781273e72105d373bda725b196ab8ae82c725761120a358f712ee9c7ce60482e6dcae13eeb9185fc844dc79af6b945c8e7e7f1aee710cec512361db661447f174b6443214dae99200707c3c8269eeca4fbae4e46cc12730fca54e69b223b4246bff8a228ce91da61dcd90d296d09e729189a44fb4c0f5ac261c79c9ba63d4e1047d8c4d5dbbdce4732784b307eea2e04e995570b55e3dbc9b48e5990d1aa235db24115c1444692b92b9fa89b4d2862ef3f9c091a537024edb3de77937629e8a3991478db8422b9473c4929c0903bd391f315cf61278a1ac6b7184bb573f056bb3b16e919474a35a624b19996e0fc50ec43715b337e1c4f90d05befc443400e64fee86f0698ae793e3dffa3bdb))
(br 152
(pk 8 25 0x1de99ab3d1d0464b31e4f1ac6354e865092785cdaa33494d89c16c253b186ccef3d7b1ce902d1d19169c7af71a9d6c6a31afc4c2c6ef05d441ab49cdc4265fd1cef0cdfa70bfb1a072e433a724ce04e2693b2134e2bbde47e4729da726ef33d13a61fbb7e2d044851a70de2179e2463b12611469ff0e9ccc85c699d69c8572579aebd98f71cf86bf79a7664a21580b3e7e38a7709c8a47eaf144a4f7cce234e782e4771b9d6d1f)
(br 162
(br 123
(pk 6 15 0x221399f1a8bbfd5c170d7e2239444cc52bf383ea513dd1b37fbed8a81d4abb6e368a7511c8fd8be61dceb4ef335c26391fbfcc938a8b3c074763e63dfc08dd235740e9)
(pk 9 22 0x1a702f8acfa944e57022da64987cc86a9f3ee178f0c03c680d70d8ee3c434a38e4e5a473687fc685cd246a6b88eb4948bc2e59e2389c6354f82e3a716d1ec8ece85bc51c6dd31b38f29e6c0b11b67d4fe2846c16135138ff99ff3f60476e86f0d63a13139c9e2e36538aebba7372e34a437d33cd44498c93415b4ccf4734fce48cda264b3c9a9fea23d9fe473eec2526d5d30f66d28b1422e1aba5982f4e7a6ca5e684a3ad27f879ffb934978820d1e506e82616e279bfcf67fd28a269e916c74d44c84d09a2e1c8db5ba496218e8b2692d59d78623a7022a72b8fcb92938d934cde6a511314e1667d8a17166e39e71f31e79e0be739ffc2cced84321dffb8b3c1731f1d3ef4a5773e98d7f34e0227632046442269ce379e6cf4cda300e67d3e5ae01099918afa7023467fd22bb4fd81184433e2ed91b2f6357d95c116d516b482d9f36b8a38cf5a6d056ae35314933e9cda330148f49c59e8e33f1a8c68a7c6be3225a4320b5791dbfcf0167c610774efb8e9a5759f1f82202cf5c99e3b0efc9f693ff19ec53f91da44e93edfa03af785a7e71f))
(br 182
(pk 7 26 0x30bf8e59f0987f89410efc91a9b427252c1e7729fc60983d46c9a54ee4d530b92d3fe9d2e4853635dc947400fdb1c87bcf819a7ca7799b93f824eecfa0e3fecff099e8b25195efea436caf134e90f179945de5c8d5fe236cfa50090454a7fb08e8d8e4859f5d31f8de43541295099cd27bf60e8df7b3c273adf702fbf6c8fc59c0e57)
(br 122
(pk 5 17 0x692551d9f8792851baed08bd058a0a4b45ca5a59e726ebcdfcc27e29029d63)
(br 208
(pk 6 20 0x39276cec7bff63f92068360f64d4fbaa04e11cf8d975c9c676c4e95289b426c65dd3410cc26694c2ccb92170ef7409996dbbc0fddd386459)
(br 116
(pk 6 22 0x6195fb237a7314d57b40e393ef882cfba353e2ddf8b3fbb923fa0893523f2e4fbff1092b4aa7df72e46a321737409ffcecf)
(br 228
(pk 6 17 0xd73252f112d7252a3af6615118a6aae2bff9c90b86afe8b83b3562b8abd8ca29bba5d4ea251d4da37634119375408d182c6a57d3e76bdb92392e5fe7fd3f63cca8ec85fe7a3f)
(pk 9 38 0x184893bf54098d50a6d8ac28b9b496d2fe234ede43c5918afe2482e4b632ce12178e731319b3e27429b697f9a7cca24b36d282604fb6092b92c64733dfb0f585db20a2e5123817356c8e58a2cca88409a12371ef34e89d3619dee95170992cd9ec652e928a070597b631e90dd2e9f67bfedf94f13cce2fec3ce099fb984082627259f639a03f20683c85b2236891244ca6da4176325abc575a06eeb0827604fb79327d9cd13e058f5a4dd1cde5476d09fb1e8c801d9e7db178bbdf7064d69444e260d81a9dfb425b2cfbcd8200710b4945da4d259079dc13374fb21c63bab887fddecf7de94ffe71f94b7f460c21af6f32ef39b9dbcdb5d1d0c82ebd99104b3e794b33204899446292c12511ec8edaef23539cafd87ada1e9cb647e1ef383a1043f82679219664f2ae074eed341079c9c2c6276ca14e984cdc4969b289b48d0d5041e2cca846c6d819b8989285de23609abe6f39b3e403977b69d289478c4bf336b65374a14634f4309dca900e475edc91cb8b1e9fb7dd039f605cfa7))))))))))
(br 185
(br 162
(pk 9 24 0x6313b48c3f582789ff59f594c2fed348c035664ec991933367ac0adc0f87d18fbfdff1956ea344a5684b7e160d2db2a99c764cbca0da4a8dac82c856e357fd2864695aa55ba9f0584db3f6418c9912c2e27329e44d690bfcf6518109a54641107fec1642f13ef37d34a077de483213fdf929fff0d43f8c011979bef8d9c66c0bfdca7017f5f7656d507d8aaf528724e3f715bb3c267a106d38efeb08f98464d20d31e227d4227388129ff31a7ee456e5c869f4fd5280b1167c844eea9adca7644b96cfd84e05c7dc4852b099ecfbfe6108dfd9a83a06ba5f6fa7fe7ad70d0d4c92b2fbb92100899e7ce28df683099b5eb3b19168fe467da5986dcd2691fe20fe56427a12c7fb98b9c4054a40fe65cb9c6db73097306037e83e71d0bef4c7db8a372b295623a22d31c716e8da4a688e6f3ed2de601f588efd83169a984fc4bb709e38d)
(pk 8 35 0xd526cc2b306ee1a24bee65034661aa0f77e9474bcefa682faf953bc9aad916f933f4c05ebc2317bf9fe32293502efad34a0782ccbb90c9faf5db88ee14dadc3b0f9fdf5ce7336c0f4692f1a90bffdb24277ef219a1a942635023ea90677926edc9fcf4a50fbb91ab76e43ed972416956fd4b2b31bc81aa5c12dc9c7d4d809fcbc1efd6ca6c0d13ffb4cb4d9a5fb18cbd2330de8f6d34252b0be3a4b4d969858fc9c5fc1f0b1e5a69b1355c5a657ec17adc7e17facc3de234ab1c6bfc3363425235ba740d419cdf65a9b64c2f4369fd2555e7f350a1aa1))
(br 162
(pk 8 24 0x2758d6574efff73b61e3f8ca74ae1181ac602b7df81e7213f10e5c42c27cf98f417dbfc397d8507f399512a33bf40e4eb0b21bfe8c953f8641b0792a231fe9f148503e8df6ff46e518101d571a4fdc7f891462642705fb8592a0ce9f047c9d681c16ff650fe608f8090c7a13cf6448ebd1340eb4a0389c145ebf87ffcca57e71ce0bb1e3d87801d2a93e248bc0d1365e5990836c999306fdc438740f7dd120d9040d7390e08aea701e1f0750d30406a081d07b4eca06cdb09921b9dfcd380e90e4caec78927f07fdfd)
(br 168
(pk 8 29 0xbc9d68d1380b868235eff7dd759371e9448df74261591cbb8cc7365e5dd30796974ba378da66d89c27e45d2d4a8fbbb490f548a44ebffcdd2ea8b8683c9d326719f5746e6c9be24dd2641f8dc96473fc8ec68de0b87b6ee1a2308fe469fc8f9b65d93935428f952937750319221e989c819448ee1a53a6c095264e6f376dc568c746bb06cb338e2770d5290c0d2060f4d96b4c7b1b090f5f576d30bc7e2403b75f744b92f30cbbdac84feb05c52893f01239a87aa3449dca6dd2b2c6ff20717)
(br 176
(pk 6 20 0xff9c7f795d46fa2b8f9f5a49d524977c4f2e663f9e540480c2d5954eb40e1f11add9e0f1a8fd9f)
(br 126
(pk 4 11 0x39574eb3edfc32fbadca50380b7e3f)
(br 189
(pk 8 28 0xb0f812132b83fa71e8ec81b3e21ef24fa37d3fe572591c84dfdd24fa1887e4d2514d91c0485e5058dde4dc5d93e43486a32f70654075f74a91d25bca6c856e89167742b26d46ec8ef7e444344363aa323b0e9f7efbac51b04874fbee0d036c9b0eaf4d2bb76214760b93f636b14a2ef3d07328c75058bce03a3594347674428e2b2a25d9e982fbdd6ea98a29bb1bbdf63e51bedde952547c1f53efba8b05235b85bd7e924d12950109970d28dd869c7b4456f5e0b926430109926f1d31a39ce8637e86fcedde5d1328d21fae7017f02d6e7f2683e4e16a99df2b8f26c1b91b8c89a6a886e2801c49167a70872a3ff4230c98f7936d36fe3f959272240dcaca7525219037f9dd759fc7af215e0b28df9df8f239db8efd4d949959f08d8c7df1815b864ee77e09089c0bbbeb)
(pk 8 32 0x9fda49533fb6477963b54c9b81a957dcb54dfc51ef46fd213aa26ae079051aef522be08520d406778e44605c9c27269b5cfb8f9fc4e42c781ebbedfaccfcf851bb2905d124244f97654952bd3efbb0480c0527c26270c847bf304a4260688187bee272489d6ba4b44945fe4227bb609048e81c230c80892e24ae9475bf7dd4fbb8697f410fe2795bb3c8341e53feb23704417767d947d3ef969469df8f08d494fab908cb824a93809df9c31e2651a0d01a538f6bb4d98f0ce8d0f212fe6d905eb43109109cf64d877ebd6bb52c10c9dc4efbb739d2a1192afefb91bf044d3b83feb3ecfe272481e86b70b)))))))))
(br 100
(br 175
(pk 9 27 0x1dadf85c16d98833365543a0da242ef333503612568c7ce69b12a6afe05e0730f398547a71fd4e53e6db26620f34f44493bc1e2a9dfa7c23115f4fa28677a09a4c77a9b648bb6ded8c21e4376cd2ed90f4451ab856ed34b26ecd3a3ce9c911b2b9041e44fb7e0b608920ba8df7957101e155e72aae93f1b9494f81e2c85e12896082bf241334fc2708b40f43d11f07cda24af47fd1958cff3169051a620f3fe1134c9fdc06f0f24f3ed892e295e44bd578111f4dbb44971cd34cd9b992b48d5e2183d1d4685c8ed3bb536e4a4f856edb3573f47f1fb7e41615794e95027920cb90591dfa80ecd1f39814b566fc4fe51813b7cc6e408171b4748066d77748d4da5cb4b923b536691a866d45d2b31b734857598d38cb483f25cd3e63e489dd39a7919aecdaf3ed3cb9fd182c7e59a3e958dc856c6892aa57f744c1182affa556984bb5c966856c7a346a133ea0a56337ed192bb7ef14e796195cde629b36443fc457fd699b3e84d6e9589d74efd2fe06d361323e89ccb946b4f2e891644e53b537691e2f313e854a9ddc52b04c7395713ba0b6c20bf81fb)
(br 185
(br 152
(pk 7 26 0xa34b846737789f29cbf4f96a90305846c2befde14905bd64411ceb3f9853c28f488c5ef295af5db3be88fec24e345f7bc7abd6230c6aa8963db999169e233c160bdf7d1392b3d3fa4faf49eb9016c23db45366ce8ce61e80969092f1ac8a75f15e954647dc29f702fa0b4bbcc7ebda9f1f)
(br 162
(pk 8 25 0x41ce81a181fdea60f3ec4e80e62bdc6538d9e780b225cb345a26e7f23d92cc2a5e69599bddf4e87fe62dd169dc59ee79b1b43e7a1487f1b534ac7b259a92efa69df7474aa0ba5c115b987e91dfb099461fd1046fb519f7444fe6db169c42be8102cac55300d1f392e020bbeec2f373bebf946b736a81a2725a4fbee39bbf85fd36a82d8a9759b89c0543af3006c3a19d1817f631b707c643f5aa7d07d6a0dce9589f44262473abe797397c8f5e3bf9232d13bee79de8653a0f2f8d52d663ec0829f7f4c44f365783c136d9ee9)
(pk 9 23 0x1b931bbde69b099cd038920b3b585e6ab2afb8f45f66bee0bb71cd032dd7b02296fdfc1f3f29c08b4ed136602e1f320cfc22b7c3a47f3d078d38588bdb7fa5a9808920ba3c5f52367ac8a4113033f8d37fa7067ce52d34d9a569b4c7448d737dfbcd10bfdf27737bd27cef83399ec0bbccda13ab32bdb60dc9d33796e5da6881345a7d33cfdf4984fb85c6d4c7c6a6536eb9fa6fc8ebef84d45187d7ae4f92e48efd03edcefa5984d512259e566fa164b20ef7844ead566af7a709815dfaf830fb590371384caaeabcf24130ba5f49065f3d8fa145e178f75e62ed8d1dfe66cc63b7099d39b4e6d84c4e355e87d9bcee2fd131988c9b1e91a81a2f13e8bb4142f8d2e5819dd37e67d057f04cf4f2052bfb146c44ebb3f87c0d0d4351f39377e47e38e7b448271fd11e92f3661e73bf7e9580a1)))
(br 162
(pk 9 24 0x18c6337323053ec0b8e48dfc412a648f8beb9fc9e5b496219eb03a416e925b1a0780cc11f475db698aa49055b92d2625f12e402c7df3724e6371c8ea74960a41353f9b61229349fcc623127df34ae61271c4e15909b7cc91b49ec10845c405c7366f35b827a4819e84efab3701b81ba4fe59b8b505750b0199a4ea0b48069292cbe6d4747b0bfb6638b8a51c0450b34f40cfdb45eb0220f3d78519b9125fd9325a1fb0c9473a93e51a1a445eb7dd6e050f2e939f7099b1695da99843ecd2f91da282f35b8661f353cb683fda76d2c1f3d03d828b8bc26d3a8c0fdf904dfaa99bdfc1901eb6dd46cd1265c35a7269bf052703cfed3f38f7483220ab883a2b7713be4f366fc08f4a0954d21e0d82b3e1325b191ddb1066c4e7b0ae3e20e8fd51bf88284177989d936a6c6fae271d8a5f36af6a87c794da06d2470cdc4ec61f69f442e68cbed4c4ec29544f81f3a208f61f69139a48d55c1363c233fa56dcd27bf6db)
(br 152
(pk 7 20 0x18c226d7e277fc9891c4b73155dc7b02b08f91be61b3d27f2134e444ef25531d13221f05fb66699f5e5ef49e98c226d7692c4ef23347536058d1ec172d5c2046dc1ff3239ccfc733bcef6eb9)
(br 166
(pk 8 25 0x713fc8d687da7153f28d1ece3a4cff6cf27a2e7be9d3b87fcbb6896ca3a8d1ec3dd2ed14f3607fcb13e4372d0da4c793d239723db4d444ef6138db851a705f21f77ddb1ecbe8d69c6f326c13693ef9b49b3db19491a4172b8cfe84f019c731d7ad5d3b909a4d49df2473bee63bb4e9f443f9df9b239cda7d1712dc2bb45a7b199f41eba770d9723d8b9e5a47b48d1709b5cb4e6d19a3ad22653e6f79b4c7ffa2d66ce86dacc134238f3a51cda555c3d771549cf31ed1d7919be9dcfb3ad3748e9dfc5369dde4d3746a5fc6820cbcae81)
(pk 8 23 0xc235e2732f8f41663ba7f79a34047b34e3e633f2dce26b5e015c9e54e0d6e808f504dae6cf9c39a0b08fe6bde079df11d91b019920745a5cb3cbe0dbca4cef9735fa469d1366173983187a0b4c247b310fec9a0dd8b4f341578d723bce8ab90903a8bb44b76889fdc934e3afb82ec98f7e668e6893bf2ecc51ba985f3352d7b4a9724157e936bb59e34737c9e51cefc69e5cf9c03a820db45bf125c910fee933e9cfb851ccae8d1aed2fb9ef7b88dc8b4fe3d84bce92a8564721137c603b2afb90dc45be6cf6682e2f21b14870a350dc8e29e23d126052adb31dd18f88f6bc34f8cc4fe5b09238fc7a5f2163df721ae8410373cbf5e6952d15715e0e8514b7fa98ffd))))))
(br 178
(pk 0 0 0x0)
(br 172
(pk 9 30 0x19319a43ff795ef7fa547a9ddb18921a65d680ddba091c49ef07e223063be134a528592fa71e6ed1ebd21203a1b36c69efcd62b262cb4e0b52145054a3e7f8a697884129c2e603a4b837dec15d73a8d81892a53982e54349fd0593165478581978a6a8221b7921a9d6dc9bfe490dce81cc9f787c3bd388616a317a54e6a541878dfb1f2ea53bd07ee39d4b6ed4d930fb8981fdce6ba83da769623bcefd26961da53f956dd2a730f9b72b0dfbc9b6520bff2abbe125ddaa60f0ac8488d8563b10dc59b105892674da38a37517be6545ebfc82406e4c2693241a74c48240651369df5e2cc5641a38f88f5d43e0376efba8d935d7be561fd750f17bee1aa52ef3be56621f26d1d2aa36629b5cc6d91cf2662cdb44075e158b6ea23b0cdaf81ebb5d5464377a56606da333164ce71700777ea7c52546b7725c6fc9498f69062f5e6eff4ab271be95d41133cdb0eb4d1731c65ea5ddb5388f0ff0df6c3f655c2b8255145ffd848e725063ed9124a59a5df6d7a77a5df761125365e5bcac24d28da9b337cb12943ebbe765)
(pk 8 27 0x25d6ed384cdaf2832d079dd76d2bdc23f1cc24b6e94c20990fb1e3f69c274ad29b4bb17dd1bccfa3506353f889b7e7124e611f3ac524497dc2fde1df8fe72f3c8833fb74bab91ba965641a94b52b4b859841fa5d4f7a9c9b29c11b44d285c52aefb8a52e16634d8fcb4ede9628d4176e29c177dd81a8cbc1f95ce9f705b652b16aecd1b28b9286f419fd4a3bef79ff0e71258a574bb9)))))))))))),
(br 155
(br 136
(br 180
(pk 8 23 0x1866fdd1dcc6174de37fc4f83b35d3a4dea42920e98cd536583c05cdfbacb1aa69d2faf6ab7e4d09a5e0270867fab8c19d8476cb60c6f193048bcf7e207b089ad6067e53aa6f8ec17fb0329bb445c599791d89b8325ec9b95a512170bc2f0ffb5b0322f771d575c9a1e37dc6acc33ac37ddf049d619e5e48baa64eee485c0b83a1328de93eeb88f56fb4eafcfb3055617611d83d541bf1bc4a23686f34956b90d0c9af338f8e6fb4e5f8d7e4a759546fe67ef)
(pk 9 29 0x697fa75946ac51425481e9b86abae4335a5792e926129ba06846f1fb59e511b56bd58878443a19c6481ae4f54ee299789f1aa65aaeaf245d196106c868713ee92426749f2d5292df109e4a6f16aaac8f05c6ffc769b09dcd63f33fd564c1e0753ac23ef017ab6135b3e18dd32af67d84c3773582271ad75e81a56b879df56a59477c0def2d5103ba0f6fd7ac2e92775508e3b3dc723f57a756f5221d7c7078525f6fc652aa6bcd3a076e9f1d3797be57e4a8df4ef97fabd4bbc774723c0d3bfa4510f664d6e26d6fdd7195bc0fe92c990c235b156df6b215135f1d2a5f88b5faaee9add52eaa99584eeef2f22e53f4cb4855d7749067cb17435a9f26b098740dca362684cba48eca28e21aee11e553790921a00d9f8b29fd2027e38c831ecdc236aaeaa541156bb7e5aa59bb289adaa435f1cee4dfde692de9bc8ee9243587cc17a57c87a908e2a9c812cfa9072a569441e2f23d3aaf697c75bc43401c5975dfe74d75c23c610e91d0935bcb3e5b5d7496303423cce6062df7a43aef8d7a4c612b6c5250dc0dafc6dc24ab0690cc284a269a4a8daa1731d5686f02ef70c71993ec0c19cbabf21a10ec481aa4d289295eaef28ab2ad59c6aa5bf2c86fd246fe67c1))
(br 124
(pk 9 24 0x44b0c1cdd2f74904c5f56430be4f9138289c12d90d4cba4b595d0cb1c2fc0cef31da4b6358d254e6382e4d7491c9569740ccaa4c0c5e5d97434a329609b60b98ec0c862df7aaddc5243a2eb04b6a377ba498e0d36c86e5606779bf562312ec71d887509f08c525e1355a1bc8609e0b26aa1c8efd289225dc43a131da378c7c352e924bdd2192f82c982e9bc64e5cd1b5324361993ba552d536dd2581b955799c55cba74a5ca6921d31c5ee939636ab3382e04ab03426575909f71da4b6ba8961b951e77c9bc86a1bc8f76981812aa8c39cb0fc87480c5f2a691afbc4985dd24232d18d97941376d59dad32a432de6b09b4bbe6d954864990e99709f28d6cdc8c6a7269565c3f0ffbe6b047c4934a82e05c9a45f682b21d047d240bf781303890f10de3b9461fc51bcd2a7974a82ec103660834eeed4a9a3660c4b0346f0adacb7207587564b90e92e4b8788748f6065e17f49fb)
(br 115
(pk 8 35 0x6898edaa36ab44366d81b472bb7e05ac89207a18daa869d54066f81f84a34a97e5f61fb3bd545d6555beb934724723c866fb7e576910c5b136fcafd56b2fd1bc0f0bb4df1ca3e207e1022a6c311a12e49943208aac0e71a2ed3de479571a37c460207837846b65e53ed87046114dc2aee9255713dc4626a1bbbcb60d3ce67119c436f9c75704d1e86f31c93468e5d258ce93c42bbbdbf5637f3380becba8198c3c573d1ad94aa5e04b16c6f8ebac86552374f2c2f437632398ec101b9617ad86be4b0985943c35b282fca71035be1d50f61e888ec08045e6f82e0968d855606f0fec35c6b12f79d528d6c1732aacb35597)
(br 118
(pk 7 28 0x5b086e91a09f5bea99fc68ba2c080d9b5480c235d7e513e637b8225190e8b7c34ee53b7e1928f087843b5607a3c8b574240257754df518874bcc2367ca3d13419632f6944937913f663552d83c63eaa2e5b7281e5e06342f2d83414c811321be47c9ee793b04ede152185e0d0be2c134590ea91171a0fcb39596192be67)
(br 106
(br 131
(pk 7 24 0xf38d9f2ab2cc6ae025f078fc6295de60f2338af1ad318d705cee895e3a8d1b937495a7d70b3f243a699db12518b98cb75e3cf1a33a38cfaf71812e35aa097bda63f9d02b9d7691d1e3b2f4e39e8f21e23e5d3202b15baec7128033286584be5c9680b449b82e3f1ae79e9de9c7191c091dc588b0b9448e337f92dfd99fd3137ed137a302f84ed3b13)
(pk 9 30 0x80c86772a9b69d4581b4ef911b05643a05ca7cecd6a411c481747023ab75c86a9953ec70875e7aa31c430bbaaab08e8c137543252652f2f4c6b4db0991c175327ba74cfa6e638b11c874133b24f84d7e688245ea7c13024e408ca5991d7bdf1eb2d068b91e6f96abc98c78ea24375d8421d4dd5ce52d90c467287954ea95d962483d3ad46f2e4b951bc57d64172ad58a4d6767c76335b973e10e8a7cb1bb4c708772e991f1cda152383d4843b968b2d773b4edd13455c5e7703dec128dde1196d4f812552fb8b9512ab094e4e103d94ef19022df0e42f2e179f1e5c0bd5954a4df6065f3dcd6ef0e6f4c725ebc1e2f70c31f0ee9683c5b82519d8c79d237af817138b2ad16c0ddebd292b93a8b2f6d3e3e592f6f25d562fb4f0581bbd967b83c5fda15d8e8e14a3b2e990682650e8ef63a9f75c3cc9d1812132f4265be40f094ee5cbd799b5575e08bf3b8bd4fb03024c728c0aac363bb09e4bd5c4bf9a6471639da84e095e2e1daf42f570121dfb))
(pk 9 34 0x134b351b591271aeb49a4946aa8923ce5659a494e114ca9a585b616dc5e663695f23afe4f721a74494a99226f8ddb5bf442d89a745eb7e7c919db8d1bbb6638bd6f5138a38c921d04f48119665bbe88bd2e2d6fa2484a5d48ca64dbfca68ad53458d893832f8fd93015ea75994b549bcefacd99fc993434e3a54f2e59d21871f0d68f8ea5dc3f4785f83472f4875b903647cb0a7ea9cb0ab84deee47550a72fa375761014ba24f429cca953b9818cabbb40599d9315f2caa1183dca97d2637c71fbaec391e53ade3d77c8e5aa8310e9ef9fef16672584ecb55a26f8b7460e793829566716c8f2aa541e476986e69cb17891c37611336ced69ef148e5862393432eb966639691e9560b7e77095a42fc2ed65ab834776103586e207ee48f167122cd5443a099bfdc91e6155d251b6cd3de6f8ee5e834a821d77d865ec15715cdf2a84de27d7a471c81d37ecfc181fb))))))
(br 135
(br 115
(br 167
(pk 7 17 0x618123d5ecce848640fab28da73dc24afca3dfa54c9f985243c0f51b19276692878672703df5f764cf737c0cf0df9461e103f95dfd6fbab5cdf0c82ed16677d60a75a6f8eab0d84e5e793cbaeff3b1797e5655f2e57)
(br 175
(pk 7 20 0xff0ccda61df76b64be84fa2cf9828e515792e138d61f7a1385cda5ed5ab5cff39192661c9ad9f132344fa603ccede3dda7237074f24199b48ed389fc72341719ab8666b0e468879356f43ad78e48cb5cae36a75f767de5ee3dfe397ba65ec671efa48fde30be9ee66d36505f86b2635da6397c703aa7cd386f688b57eb33beeab3284eaec0c8eb4bf)
(pk 9 33 0x3ea370d92e02ffe481f7ad3a9f64ddc27d65d51eed3bcba4fd25c36f5881abbbfae406c3a51bd6aa653ce677dd2a303277dab30e37b2c13836727e994d3aa879e68cfb1a36aded32b8cd440ddf1cc9b8e68db0ee1017a3849074d1543b48cf226f33aef70f65966f3acded397e564da3bad103d31984ff1c5aaeb7a9ba24b975e109c2ee9261335597591bffd2e0daacaaad77497acf384f2f5afc0f3586702e6661d1773c9dd2efad37c7346d092aa341b81f9617ffe0bbebcacc1da1bc9da20f6971c7df259be3a1271d75b0b6c13ff8e51af2faf730e4f043aa04260bb3789cb30f4eb2da45ffac9d6b0cede13ab95909f4df1d1e003ff0997de58466c981bd78c91dd257494eb4e00faeaf3939f69b0eb78cc777786df1c2602eeebf61d534bc6b0048f0f368ef85d540cc1f8e1396b994c1cce957dce49790955307e9bf612f54427eb0da0f60adffead77d1355e957dc339605fbc41b5b0be9a73936adef2ef571e7beac6157e927916c5c2d3bc2f33e4cce85f093fd7e45d7a12ab22d6d1ee3b2fc26f379d10efa49e51e2d1da8825af04f0e79f584e8bbaff1d923ca06c12bbbd78ed165998d492716b9b6fb809552aabc343)))
(br 136
(pk 9 27 0x3fc3b28e991eec8e0f11e4a6d395e3aad9967c4ee92ef92623af9ff4c823c59fe964c06e664948e33af3fcbd6641f17d704a23f6a18c3da7bb58393ddfe5f9fbaf7585747b783147eb98b8ae522f4bbdc77fed38ccf9a888f449171b9ff0de1fea4b0c9b917d31a37dec0da719d6b82b79a03b3eb79371c8cca2d645e90ed1ceba4fe38df0e48f4590dc6cfd5eeb91d4c9a7e39a545d242e6ac4ea6581b9aa3b2191dd27fe34525d1fc37729a4a4f7648c9d3977e916d366e766bd6fd840dd3a3364df5a6af69c7f4c8a5f40eb26772abeec3d246fbfdd25a6bd57a74c91ca5eac5e7daac1e6474e4e37f3399f1e6fe643767d1691c6e69833b04bd721b9aeab1a74757baeab5f0fc565e9e70dce4d26f96abeeabef3487ea47243649bf67df76b0e5ee647ff921d8872a6dbeec2ab2a986e9d24bd8a6444ebd3930b59ee37c9bdf63961d5589dca75d661faa8df7b9b6767de5da66121db4e10ddf9fa9f77aac3f390ee4f87fd24f7392d2548723b7498b15f4caad93ff5722c9323bfc4eeb8e57a9d5ff9)
(br 124
(pk 7 23 0x19129a52eb97456cce7e5d87eef93169f1cff4e056a55948c3b29c10eb2ed7b80c8b0ad77e3a2cd67ea65d257a9d77cac9f1f49f1c4e373e3b0427c98c98722fe39ad4cba4af43fbab784d442f3e393fa87e5164da70cb05235ebbe5af545e2245c2b606f37099f1db5da2ebbad2fd237495ea754ca2ffc0ff328bb0da77245227f1d0cd345d79fff6690f)
(br 118
(pk 8 25 0x1931623bb893729cadf606ab0ed1ea41b14a19ddf61928c93c2e53ed4e01eabcd99df712602011fc3729c86fd52a99d5f30f0324f1bc68d9c6d49468efb90d87449acd85a9386437ab0cfe42e5be599e46d649d819c8f1632476a36c3e911e8d07a2d44f35eb78daea476956fd96c12a9c71380bdd89c4d017708c3b1904ea582eb9c7458e51c5df226409de7e4327659a34a30251b59ee4dd4d431aede1df2877f6ae01e337a8640dc33a13e4aaaf5d8bcf385875bdca71d12bac0f4315d1edb0f346079545fd555b2675e9aa5aabd3bee6e79af11ca24dd5e76391cdc4d8a3f129d78bff)
(br 112
(pk 9 26 0x1fe90ad9f7fabcb5d73dc01c94fb1b67ac08781f8aef7f97cae33203b09a637199f82b51f3e4b14be9546e0d955a43d748dfd6cf8cd99ef4bad23f69211f0d99c8f5d7dc0db3347090021e018980f274e8df437bbbaa0dbeec99b607dd0371984fea1beeff657c10d775c7e24fbe5d15a74bec53248f0aff73237d3798bfe23cf1c83332ebff52457397bf944892f9836956123ddfbd5d098e4e0a884e7670df527c84fdec98f757144f76493701bf33aaf0dfeb9691d6f77c6664bfd5e7ebc746745d0ca37f91e7b8af74d137df5bf2b96b0c490fe548bff9fec38e5e51bd01d997b8a3cfcbbecef9347b81270eff5d934075bcfb3b33f2e4ed4936d871c8c895df8640586c2fb9efea139d9f7cb476cf8cce3b527bc60e12909ced862f4a95d7626836022615e0da5fe8ff1c1df090dc3c80c6bb724de5e8ac134730a1b524434b83c9c6492677a3dd623926576a4b2645193fdf22cda925f0ac1b67cc961d4d2d23e228945e46239eeff48c47ebb4bbe13ed)
(pk 8 31 0x3bfcbb516fbbe3bd4055e69c5d7426fb3e8393aba602ae45d58b71102b8b92bb916770f30794a48b2f7aefae507b1129478b907824754e6e89cc8a2c4d7593ac9a4a861fd32efb3e10c2537ca2647af7a012c37cfde8d723d464e5ee6f16d524648997e1384cbf23c2b6cc7de7f524bd392f42639bb02bcfa01c46e9180366f36bb32fc72d492b37aa67018253246b8566f945c6fcc77deb0b941eba576b2af09aff93cdbc4dc2fc15abc3764d12fb617d8b832763bc9f3e201da922645fcde43f79b9ee8ce5179a038afd98f72be993762b03791d8f7bafbc8fc7ff3c8fcec7e550151bb62be6f71b6fc35c4d01cacb4d19c094196adeeb856bc7608b62e8b299ed02ff1ffc66cc806f49347))))))
(br 131
(br 136
(pk 8 27 0x279d30a5da764c1b7dc3fbac7717f2ebd77df74a93ad646a9833ba498e5f089c935d7831255909c177c6bb0d68fc9c2e554abeec2fb12baddf61abcb3779268f66702eae2ccc32755a37667bb15d4cbe3b050cfa305d57721813565accf818c6ae97f2a68ccec176bbbbfa4354c27f26899d57daa64f3ac9c7179fe77fd970f07ec22f77532a6972333dc862a628cbe59feed7164cb32757cf757baec0c4e7c79d47277f917d4dd269769952efbbcdf4254377f97e762f0092fc470ce8f1032f559925355ced35c3bc37a75c76272574a752be64f279ff17b33f49e525cc0f9427bb6675b)
(br 121
(pk 8 24 0x116f2d110193bfc3c5ec5c491bc5c8be92ee06c0fc14bb0e96b81d61e019e6eb1c9225ff165f8ee8f13bbf82a257012344087b33e0645dda122f02f2cd8acfb33a25dc57c151bbf1645f49139128e8baeb3d3181f1709f03d0c8ba696c727cbe3a13eef2759c8ed173e3a2ffcab6515793fa2fc1e8b45c03246770b8b541b81fd2464bebbe55e174928d8eebfc1326c12701e37f8d9959f427c36576677dc60c6e9767f2664f0e89d092db0f1883ff76bdc59bfd86652f308ee0f63909274abe8b65e0cab8ae07479422704a30f01617730613e55e895c27bb4254d2dad)
(br 115
(pk 8 22 0x11623770aa0f6897bd713bbbcdcbc64d79825aebac71d1a6fd638cb44044eab04712ffc8ce4fdd99ceb8794d6529bbf3ff053af945175d4d5d6c0da28666709c3d7581a9567caa84adbbcbefbab139018bcff09ef5925eafcb6a65eb69be3926391ee3960abce81e75f970e139fe1e02dfb2c27c35a57e929a5b633b8229505deb246caab5d65aa3696083c878409bae0d955d5ff19aad4c825bd2b2c65b612bfd61debf486267e4e9099177dff0ccb67701bd3e879efc4133997)
(br 106
(pk 9 27 0x27516078f6749dd546f2a903770ef2f86755ac8063be0b4cf209a8c19ef03fee5d66299f2861384a8f077f21ea65de71c8651cbd5ba482712abbe9e43ce0d5bbe0603da3e40fc63f03e5c0f5fb7e0495c08a6793968b1ebcb8a0c067454936a4607b1acdf58481897bdaf7664715fa484df1c86d32f1074cad89d3d22ef486e924ed32c600c97c10bfca892e6521aac97558658190d8609d1d8d442700df1d2328dde128b61116250f5d80f8b22f1a0c8ee92f8e5b0997916c7b5c5a638b64d4c90f2c40ceeea8921918f2e0bbec8bc24586725c4dd2706249190d3a4bd3207d59545ac0647153c103fcdcf72f58e5e97909fa0781304470fc65b16abf699f3693760abcb61595c663f123095f6f4aeed8fca27b89fae92af1d19cabd32380ff27b9e637f9272595f67423f250d07ec73c736b84a4e75d37101e98f7573b54718ee67f1b14723dfc8efe386385635df4df85c33570169deb1b45b5c7604c589b809578217e169898737ab1f9dc864780b0408c37f49e5)
(pk 7 22 0x45b945343c4e06d87ca233ba24dfb0f6622fcc1eecc867bb94b65e1f83c7b979592884d9f713bf87187e835347a2504c0cfa6ad1e32ccefbb0cf32bf1c6e57644c881e53cd44c7d503d5655a69cafbaacaa55bbc5946c6481b0f292608efa6eb01f8d2328db225e13c6f3184ca37966a37d55abd4d5d8a489ca2555d6ece1251bae849bedf944aecce27f594d2ba1f9)))))
(br 163
(br 123
(pk 8 22 0xefa5ffc8f69cf7274fdc70fcb6ec93749578e2daeeec0d2a4789cf7d27fc484ea65d273384fa2fa532aef27f8cc92f9139267ffc756ba751dde744f29728fe3a25deef827d52d511de8f5e5d89ede4b92f5afa47def5d27d64eaff30ef4946f36c0d5eab5deb69c7232a4c2fa84b0323da25a2893bcaec2771e9a0980de92bd7d7daec018469713a13e77535936672f12f9300dc9978eae4c4664e54fb849d53795438eaf7f83406a6f29d09fa315eeba13e8de5706bdc84fa75d1323e451b8e206aad2dcb4ebac5e84f901a378e4a306e6128f7f93689bfcce53939d25e451e9adffe6b09c089a7f835a3760cb0c4dd)
(br 115
(pk 9 42 0x2fa3027d3e42f7d9721a0bbaa5a81a993cf781b8339b604ce354dc341b3264ef05c9aa17e224062d3edde6bf2ee13ce9e5d505e75981d346382efba43c0f0682317a1a542fe55781ff725dc70bd5cefccfc93eeccf1bcf2aa77813c89a2cd3ac819e7e82ee1a7d31b244ea32f15303405c9ddc3df7667012b8df7de51c6e8cddec6fbaf7c70c9902e819fec97dddebafc9b60681eaabc775d6975c703c2cebc765bf265a9283d250e95110f2195e66f8e8481a5a71cab4ddf9c3575a46079eb069dcab2e64c09e68c7ae5e9f2b993e52757d72f24f20fa69094300bc8641703721abdf1ddea32a93add7295fee275ba40d46fae497e110774bd7fa990358f929d5a5ee5d755f7098edacbcdc96fcaaa30089d5cdf612ec6f03ffc36c0e443235bff948cec7046074aea691dcaa3fa03fc89f18c6fa577c726a992ffefd1)
(br 111
(pk 8 20 0x14d1b260f62a994ab33f7d758fcc983c1a3594c88d6f2729936e24ee667037dfe5009ca4e57292b2b7b0e5f3b95309f196a74fd5eea8658a5f7d9c91d97dd576a84caf39148791c5256b9f98ee2d67adc95db23865c396eb339f9bf02554bf69df5788dbdc47139744f2af593ac523b921ebb03e8c556a4e6735251b95466271dc4eed5c651b92c70987dc58dc726384d5e3313b5999c72f49c8af5466b2fa99510d66faeca39552749636638b99714ab9a71339399c6b5fea826b598e5d6693d270f9)
(br 99
(pk 9 30 0x2bc7728744d06717cbbee0bbbacc77ff488851acdbfe4baac0c1709d37bee0ce818362889e9968943a0451e923b89bc0a3c02d16d87b08eeaef8e0063ba89b6190989dfea1d3aa26926196123d6f15241717833805b69d4a879764df3a93afc71b4261d9933d24dfe643bc8b4c13757fc0f36f184e0dad530a9c9d6eb1add509abd75aecdf36c89f269d55dd3236d1e757bc532018264b40e87a6fa328f52548ee2f0123da2c0cdb37e26955da12c2277c737d4657c98a4c201ff35b443c8f5795c2ffb1cb5253a8a2ed575fe80211836faeaa556f6fc8f3e97a9a1ebada9284a18db09c1e7737d4cbed2e29ffa364da92fb90ced555254ed5cce0c740dacba48793ac2e52d10161333f798c053ad2a6daeb275647a494bbfee4ebf1cfba7589d5c26b0b444c2039d50de63a128ded36a4e64e4a57e9a92dfe5044f86c8fa375db964c8628da22ff8494d192198575d32b79384e72299273f00ed322f06c3c51a12a4525492a954dda2f08cc7134a2c64eb6102197712ad799c4decce6f864171bf865c9701fa3dda28de63bfd9137f94393943bf9a8878db7617a8c9c0fb7cea0c83d93488817977dd3ac46f47f2817facceed50532aed54bea4dd)
(pk 7 34 0x30e71c9a523f0458cb51201e5534234bb590d37d9bc17238bb06c67229fae4873bf31708a69fdbc6660f2263511ad8d1277715bdca3b5d1b4fc73e641fd9ca19768468905d2e577ddf6ef28b1c51ade2f522908b95dbad715ae6b72b1dd1c9f7ef17beea498ac8898b78feb5c72d16129bdebb2384df657d38bac6273f76a97419e5ff)))))
(br 167
(br 123
(pk 8 22 0x79749c356b833fe7fcea01d11eff4177dc19c144aacee77d9f1d8cfd4efbae975352aab6969c1a25e2cfc8b0b44e255e9dd2f09f17b16ebe2a9a767df22d91f31681033e7c5a2d15ad73474e13a5c9bd78c998d94920671c54d4c8cdd24eef27ec917845d6b9fb0484f9c946cce5f890e5ee00894ffad7716386393ab5fd4ad72687ef2afd3afc51ff954727902fa6391bb59a245f7de566af1be9301a231e4fe9a3de7501a2687fe7221fe9c29cbc6400e13ec1573c85206813f035d984ced5efadfb4f4908c8b35f99593a4a88a46512c105fe6750778405a7024272e4b85106e184f855ebeb)
(br 115
(pk 8 24 0x17e25ceffe157aa6e0673b147d6c62a64bd784eb54159531e067dd14191e0672fcbee561f982ea641e950eb2709dff0dd99c755fe19c08e6ff45f81164cb8c96d191ff1db0b4ec39b544975642fc9df5ead39dc8f646bc499795f8c6f81f8599dcaf51797e75c9f44749af3dc77eb03ca64f588c9d2e69e9c275f92e1b178a894c3a44a86c034655036764abdcb5431fd7553ac3d4613867037ca06e8decce7723f0318ebf03c4d193ee0b09833a9eb0caad8200753e9709f95f7101e18367721c242707a8d8d8251d581eee7bfa98dd731fa90d3a97f91fe132fb444727ba9905c775e3f5c1a36a880d47836dfb442ac128ead6f697957)
(br 229
(pk 7 20 0x333f29ee6a490c9c274987b8a7524aebac051e5a43a314947869d63a643fe128f3dc6653824ab0901e4c524783735254c86ca313540dd824798eff7d064369d43cab292371aa9bc478097cf76672ee12c16e5fe5ac9b9587164de9d6406e57dc320b98edfaad82ff0f3b54196f8ed5848ed58de61559cb8fd5dfc839f2ff13a9938ed4945a7556b999c4e892955baafac12fddaabb09e1240c0d97)
(br 191
(pk 7 24 0xf981a640ba4e3558bd2ec114931c4e088dbc64f18545e279d086ef3a94c811177c651b14931e1b893533f406fdf2a8d69d592018b1f4d6038cc7e53eec67776a87676aafc553038ddcad11fff2ad7)
(br 107
(pk 8 26 0x1e663916ed541b45a921540728ffddb15df5d56674ba0c04e475da3a92c38c5775d9f1f75271f1b076525075ae51b2b5d7e6b199f44ed515356b8e476ad5a2c760bbaa17e23fb9a934630d75b258a393596834ff3fdad8d5c0b96a445caa3771ffcbea17f168901139ad75dd9f83b2769d3a435d81a9d4bf1cab5ede10e7537d1b9cdd12fa2731d01da9215e8dd5ff3ffb4cceed54b86d6b1cf91fed7d700e881b13a5dcad12b8d7877aa75c6f71f5ac72297b855a7f58d1274eb75b032923cd13f06d12a7dd57dcee147849d8efb8c84d6b917fe25eeb3aea2ef89dca1576a98fd4bac1a5a754d4609e8df752e568afc2df8472ef8fc26d7eb1ebc25ff684e6fa240d1daaef5657c1)
(pk 9 29 0x4e35befcaa31afd453fe3b569928c3960abd1efb97594e188f51b09d54c39597b987ea5d66a99a921b2bcbc3f55b031781bbd42653b041b4061faac32c3b4427c17dcf706f9427b7827bacaa7bd3213aacc1d10c9daabdffc6219cac393296a4ade51c245e76a946e7509cf7147a9382cce970172afc291f97eed560954c046ffabb8df9ad87d52e527b9d24dcd32bac6b91e499eec12df3aa74724e4eaefeb0df2a8460754fb33b26ed51497aadf4fbe13efe6ff0160a8d5fc877c56eb9b47eaeb78a4ae8fe920151b14949558bd2e749270355bf4c8df15259220dbf3a1ada7f5c6f19f2a491e1707fe6c534e994ebb4da973b34c9bce4272bbb54eaa8fffc96f9d41df966721205da76a8bd2e40d13164eabf56bdd8ae520d3947b9aeeb38ea65dae1a849eaee573090eecf3162197eed5304ed51daa86ff3df226163d381a1afc9fab5c81ad))))))
(br 175
(br 115
(pk 9 26 0x6197585cc9833bee6d530dd7c405bf495fe0ce4735b0e6b9a3de688b9130d81b63f91a72506704ce49526769cf73c93af1cc34f2270903c13119eeff425eb4f8f2d6713939ba03bb65cb0e5f3dc2ad17f8eb01ae1ed663bfda686ea7fc80b33aacff0bed71e44df753e80eef56baf1d8cc72e4f730af8d7a2ff0894f83e2e578c7f253ffe021505e5c35f969d5cc6f51ac43c2cce9517aad872712e0de0a120cef509b4987226083708c5e8e5ea57bce212e9ccced3b0aad5cc37bb7c0ced39e43ca3637ca4b3380bee5717f4909cf2eb81e97c1579e786c3a0d98de7d420327848579208d0dd240072f43cbd0d98fa4a2e84b0ec1ab1d24bec38e9f3055e7953edaef50de9027d15591f86aff4d17f84c0f274ea5f95cfb5679b0d33e8f7dc777dcecc2df30c247127c89ac89f04797dcd61e8e724bc35a3df1d4fa1bc278de86e26b7eab0ee5cae5fb59190edf4fbc94ea80e572fc0f470c85c97003f22f0038b033e37c769f787ffdf2f703c1527ad765)
(br 87
(pk 6 19 0x45ddc8e5aa3b098f760a5dac9c8bd6b95af9915e9a099dabe5162addfd5a4f53bf69933de75f8e0fc1190d928b4bfc76229117916bf78efa60f)
(br 107
(pk 9 27 0x6a49ffa93ad5805eefa6a48ff4ab5c6d2746b77e491e64e24e3e091c86274feb5d99fcc1ff9c5c4ae0b1dbc392f12fc91f89bdb333e2864e39d4a1d7b9387bb5a2d9f23a0cf3ad712a276673f29cee193924c3ddae2e4355a75ef2b5cc3ccb3390df7558567ba7527528c5c8f913525e6151138204b33b48bdbf3293b26d115ae4e7e269b679f780afc186d706cb1fb7c76d21fe37ddda3934905d8404c75591d5c36f058c8b35b1d6b80898f32fc00cfdde797ba0d931dd0c5e4e77d58ae8e606bada2f260f9fa840fbf66e79a88ec577a8123b7d53e65c53bf2211fbe2c7717b08655615bb4ae837790d91711da2ccb3a984047227fe3b599ad70c95aed255655b1c6ffa8097e1591d8439131f4764258e79c3999c360206cbd5afa9261aac3253bef2e5211e345cafa7023fba129513b05d705d9367dc4c23ef98e49de495615721a69fbbbf9213a74ca0e9e661178e59fe4d3e43388c9a73387249d58d63969e2e048273f55afcecc4e4777ffc3f7fb329d5a5eeed5)
(pk 7 20 0x3fc94985f41e7bcb9e41ec6c470407e0fabc8372eb0f3264a28b77d5ec8b4ecba688dcefe09a49efe5168f3ee044779d325c0f6b6380fc165b4fb42a61982763328aeb1df4ddf29206598af2745beecce510fdafc92a71c9792b33aeb5794b6ddaa3cd5fe58758603fc86ca6ab8db1509d48ae79c68e03d2453f2e0fad7))))
(pk 9 30 0x13a8fd990a9548bbb1ae8c172891e277c71993fd21fd6b87f91099a5a938245d320997f568e5157923ef03724c13d491f8129fa477a57e64776b0a88ee25f0987e72d492728d7a08be3825279d4ef919cfc06995be123be73a7077394595ffc7eaf6a4aded2f722c8bff715bc4e4eaa3d248de026d52753dc72d38d7824e8b05c27ab5787e4ac594477d242bce9167632550af3a833accf8edb13a8d6ee8bbdef3923f7495597ea32752ff320ce33d4904f7aab02f822f612030dcefb373254621bdeabff9763969c4c67fbdd249d2724e99f27f956ad77fd1873a77495793a80d9189dfead748897ce93a75104caf1622fa489cfce92cc9268f34e29d5e74f21fff9c96b325eb56b9ebe9202675bd1ff56554eaa356bf7839573b3e92f8ef72f39256b9864d611fbebbf7a3c701177c9d2275ab57855e5b651beec3ef17bfe09349d8d6d39900d6b56bbc898d65af8ef3731b6924c3b1328fc8555e67cfc63854263fad7024ad71fe9cd2b7bdc26ab5d8405766555ade5fe647751cea4e3dc8eb797d16891f8ec674c9a427eb9752a6901b1846ed))))))),
(br 136
(br 113
(pk 5 24 0x1d24a2e213259b3f75df5325a5f9c775c262fc58e52534fc71e6d782b7a46ef5791cdb)
(br 99
(br 167
(pk 7 25 0x19f2f8874439d2153e368877722485ea4af7f49f049c2443a5e5782521d5f0e5fd4dd39466636bcbb596acfa5c03109adee1da5c3c098cebca32222f9acfcb5a646fbb9f72752f21e6712ebeccf2a08c7bbeea364c5ec2619775dac11e9c4266579dd6a9865476a655c6480dd7cc6dd767c26cce571f803199fc8f8b0b6df1be97c20b817422b806254ecfcf7bb)
(pk 9 29 0xccf2e3b05c4277632f09f7e5321e63532d36afb91aca17a3c8dc2957c7239ac59a2cdf64cf77c7631db725aaeb78d7e613179a483b422f36b7d5dd5124ccff733c2e7b87746667b515c6f9789c1b498af093ef1bc4ee7fd15c4342d3b3eb569a9f124be4717efc218865eae77c2092ab4c9931fbe9eeca04cae5ea65f65ca652e1e667678e5852afbf7b490e889f166ae2ce9f46f124cfef6915e5cee7f11c4c858d2aa427046277dcdf64dcfde194a9f45f6a5ab296f418e44d29138339559326f212396fef0f04f8f07a757a1364c8568bfa45577bb8599d7ef97329fc26a7dac5508eefde95cce1a5dc770f5157a46a645107f79a612f8fb904e397d1dd37e3c1e865a8fea54c9ddf70989d2a8f5b15d86771b90f3ba74fe0d90a123961cb8b642c32189226a909d1e35c6f1be271f91e432b90fdc3b3be109bf1d168d749bb))
(pk 9 25 0x7f28d5d86d38e48e43a2bd1916fee2650877e813c31a51e9830ae8727c37d5da7e385783cb1c921dbb043f8ec746d37475df1df5a7090b33e4cb64696fd25f34e43ac99a717e3087646ba5195e2ebcfa34bf9dd2b06cb5d9096c3cb790ddaba2bfc76332a5da4870457c5992bb532270ac43d74eac6977d6921bdc2bb0599f4b19542d5564d623fc7959f1f3d3a7c777a13e879865e4ac43aeebb1f1c876e9821cab89d96cceaf699fd754cb9dd250ce92390e58dd242b5dabb4c696ccf10b4d3aa7c87447d25b2fb3e60b2bbeed10c58af762fc689267f78bc5b2de8e8d2fb26ba76a185ee3f1feefc210be2df1c398d1b7a495e3749574483c11e09f1da58d3ab6468e42b619acaa2f3b83d3a8b10e90a56fba2ec6c2cfef0876e808bf8feb6698d5d2bd0cd2be22f4a3fd479f8ae2b9df9fa485f75aa5449218472ba8892951356bf1ccf8b116feba5767c86438f11c4a3f9f7ef651451639975d83f137e3a24bcb788e9712508862c8b60bb89d748b876a3f1c24bee93e3f790ea9)))
(br 130
(br 163
(pk 8 22 0x77cf8f06c7846195789c7fc0cb5dc99e7eed3e3b280f4e884dbeea9910c9c8f6a6b00b094686df90bb9664ab281ff7c8262126d81af8f6f094cb4fa92ded613e3fc8bfdaebaeb77d3a8be8e8de8481a71cb574b5f8e8901b5e0354cb9c961f36f1f81f4d5a8cc779d48c48887a3bbe7c747abc1349ee8a61207a8cf36a6541a378c827f33a81ff4db2d41a892f126cf6fd2e6da2426b5bb)
(br 158
(pk 4 9 0xfa527f01ac9e15db9d4cb1bee27)
(br 167
(pk 9 26 0x8f37df73b8aa437d3ba5d83842683406a5d48a5e56f0217be65c64cf97d6f52436176bbe9721c13cfdcb7ee54cabc7764c72019912f2deaf2f9be2a13b50f8f4fdbc952f6e49b81b84c0d8b0a2f8ec46de9d17fd42a3335a372f69967ce396b1606812af3f1e549dd93424f27e973c8aa2d68fefab577d9f33cd6af64ceeefb3e058f2fcac23cc2a4aa8b4a9be5f1af04aa62710febd4b7acca7e5c8baa490f91787893e520f2eb849dcd66e49c534c99f43f38628f0af62481b97d6a00e7e4c1e63fe8c883ed40582d34ea118644e2d74c9dc23f9990fab00e5af1b00bbb1946276bf2017d2f89443d3986159784f8c3dc9e56aa527cb5273cfd3e8371af26951f96bea5f2d704532e139781e5bd836a0793986dccb8062cf3a6ed1ac4e84ffc730508bc275a901fa91bccf81fb848747c70264ed4033a290acb9d53c389bc5af6af2f84d8606e0fbb)
(pk 8 24 0x109ffaef09dbf458fc55cb959be2f0bc2e08777e7d0bbbcbf2fb2cdf1243c21df8e4acc9e0b4dce1182ec3791789f0bcb1f09f19bb4232d458923b7c71782ee77f0c98654c131e860f08dda2fb51f53ab2c767f7c747897dcfaef7c765b260b9fe5c2f64dbf63d1201b5bb01e30fbfe90c7606ec1270776a0755e02261508762d3aa64b58cfee92e7522570bd4c22707a242363ed48f57982a5bf3ccb9681d134c1cb61beedc8bddeee08643b6a973fa1))))
(br 118
(br 170
(pk 6 24 0xbcfe6fe240370cfba13c935a406e96d96178085f749cbb09f3d65645def7ebd65b7caefbf9a377d75d9bdd99b657e789ac60284f8e489134ada6340284f9b66b15)
(br 174
(pk 7 25 0x1f826a41ea38a62c2b75c1a6d3babc8b59855e4499345493ce19a71661a060691e23ddc01a309a9bb1ee137cb596f2df76b34aee96f45a887a3dca42a3f3691d233cbb96777d997657dd60b2cee7f767a44ac1a12b7e6d61d82f33a88b7f118c152154eadb07a7615796fc8f21a95659be32c616f23a198f6b64c1ac6f27f4269359388e22cbfc9a48b0376c71a138555f09f)
(pk 9 32 0x3d210784d1a1fad90cba30ad91649b4a99754860db0f93cbf84ca30f2146dd8bbf7cf950958b4790c4607b5986565ebce0887d45dbb150c3dd2d8d7a7ca3516ee4ac49619df24d1a6d36c8e06dd894084dc7823dfe2cb684b92a30aa2574bc7addb1f9622c5e1cd3e28dbd09fc2234bf0ca3551389a2e9798e34b6d284ff92de5d1bfe6c66db09785cb78bcb7e95d61caa8b35a9f020345f5e15fa144a328e9c2ac67b8a22fa69248100b1b53e69bd8bd8f29f0884c53e2ed3e5bfee425fc47d79e4c8fe099cba80c4997b4954ef2a517d028de422365d938d3a373f945f4089d233b91d0c1109f933f2cd3e085dbfa467b9dc8e0688f3d7d0242c6cb6084d2b8b0ca909b75a75ea466d955d763459e5a78d449ada509f31b2ee10f56c0f6121cac2f5bc1a53f8237cdb1503c4ea448cec2e01af3c49238e9d065bd8d9444a6516599ad8cffe90af69509befbf)))
(br 121
(pk 8 19 0x1e60201426b7389c1e7389d09f5d77d1a6d2b9c62cb79d877f1cb7e1c41dd22f8fd16f18baa23d46909359d909f8b5bd7c5724cdb69deafa5b7c75e38ece7086089bd84087b0330e3d6d3a60c59c9577c715e340399c0ffa02ee5fb3e4b87b04860e57b0ad85a777bd146444b559916afbe8b59f2fcbd022d392fdbc4300b32fa395ee4439848510f4bb9f4e9d3b0a3d99b4c92fc72b780330e0c27c07e45831777c88dcce3c9ad691e725851a1e895b4acc7f4f7ef)
(br 112
(br 172
(pk 8 33 0xc3742364ddac62688d91c3d2336c97554258683578f2c3a5fc042a4790c491deb3125e66db090d090103aa4ba5e07aebe3a03a4647af1d93cf2f6b5464f3d7509f12405875ed8d99329cb2b8af4180ad90cc3cf2ea92388e555748cf71f8bc715bebc11c19558477ebcfc57472ee088f2336cd2c309f3d76861d7c27d12ef3dc5e5243a427cdb2cd46ef3dd870117a5c4d00548bd5fe3834f8e499cc34df74112d137de926099832ec5c2f26993c69191f3e25d54427eee1b2d2b2562ac605656fe39226b33e57591e6d1be2a7f63012f44846dbf2cd2b5237ca321df8e427c51b2190e96ab3399407bc7f3e3a9d24e3cb049d93134103c0db96b226f90f36d12607a484f86c0d65808923de5cbb4f9852bc6727e39934b97709792ec13df5)
(br 178
(pk 8 25 0x28c598565a2d14470baa6526470d7bf728c4ec3c6c8dcae51e1bd7325d61e1b6eb5db2f3e130795d93ea92bcf9d50699f27327de7dd915b33fe27ce370de61c23a4c9499bd993f52de7e079c801b0c4e0cbb101cfd9133dd70f0a97786f5fbaf61312596f13ee6e5d618bd2e06e670a4f4bb21d15d1ca3cce1512509f91889f296b21377b081d93e23ceae7b0e08843d5730c4e61836ea4617bf84d55b2f1c0dc13bdea5bdf1c1aed658bd1e3e396e8d498640c8f7c7437a445dab7a0ca487410ea13ff2652b610f09c4d6e5e27d84725b088826e7f33c9f2e927cc2f3eea584236589248c1ab54c8f71b246df53ecf977e27d0decce93e67d86c21e5d8a98704079340eb089f11b446c26ab9e7aa1ed787a7e1b746dccb97446c9267ca52eeaaf1dd7631fad84664fbc4e887456df1fe9f14cac0f23e13ef7)
(pk 9 32 0x1bfbf51bbcfed2892a881bbe81c21d3b917437c7427d5c77ef694492b427dfc9c3922693bbad9bf7c72bb0c7a5e04e0df33fdc1be55664769d681c9c875a4d2fe1b793519ee71d12b637fded245ba7e5c2f30d81a13fbee24dd333a563f2b8a85be481a576504d2764c328f1755ca7c0d1915f0c7e2bfdd27c04f89280e653fa56a484fb33e58275712fa4cac363c866f84d21de48a4aeee77a75d9abc43a43419f8aef709d1e6da243942cb3fdd8f23f6369427d7513bf3037f06dd565a9f124ca97c11b93b84dd5211ca44481b32b7a4653e4db10e9fd968961b043c0ff33b04263b61dbecf23cf707aed97ea0a21352f8e265d525ddd1bc52db63427d122b886df2abaa1dd1954ca384fb1dd2e95d08570692e84465d821df2f8e6fa12d2ae6fee939c993e5d190ecb636e13e472ab922df5c85b90f03dc91df79d54be18576f8a92474496df1c232123d09f13bbdfc4905243b77960ec0fc9baad284fa9f3b9b6c6b6ca77d09f21a2427038f4db32949e6b60f76855074f9fcd1b29ff20788c64c5721d06954da4be392f22264c648f5e9b54a32712487040464e26bc4fa3761d3494489293eea866e9e5ffd42ba1aeb06c21dc99dc859ec894b2c23327b92d892ef63c1e7f95e1)))
(pk 9 30 0x5b349d7b7fd212de5bf4eeb84d4f90cf37f8ec61297e763bef4033eabddf233bd6f0f3bdee38f980b26133df33b2ca6abd5c3b1ebae428e11edef8e1369c11ee17f5e779bcbd1efdecfc071c9f4473f986e9ee61c167a1a540f60b1edf81d2ccb6cf2d42f6f3e8091d933dcb7e0939f594dccb96f1903c7243cfff48443bde67cef5adea03b491df70c90a54ef99c7d61c8f0cdbda6ae699991da18925da6455ccecde80ed213631997fea16ede773e88751c475753e60925162de93bf1ae9cf92e8ede5f73be44f264a6f16a033cd00e792688e3373239bc8bdec8f5e96bc4af6d0a490e97bc6c3b79129f70c60be9d9855c43accf234369658a227577889bd44668b2eb695d964ae46d3f7726799677de799684a49049f2f72bf18e57c1325dde57177ea5dc965b033b91ddea33fa99b5f340715)))))),
(br 135
(br 158
(pk 8 25 0x777d26fab7785eae00dc97544d15e5472abe19cb84f8e8961d21901aeb613befc55bb877fbade136ff96ec3b9784c4d55e67017cf3b95c1b8cf2bb33978343b9faa8ae1ff7a37901ead5aec32a9deeeff7552b6a326c35695cb3956a37fcb567dcb32dde95bb56b8780ffa693f3b865f7615a8dab56ed84cfb2af8e05caee501bc8c57434a84c33a645777dfa9005d0cbf0959652765545b8b497dd519bea396bcb823bf941efbb4b0596bd4a8cd99dd51356f7b876b52939324783c4967c5e269b6ab56bbfd3aefa67)
(br 166
(pk 8 22 0x19c2dfbaaab4181a55c23b0c89d2a47a0d46f8eb52bb33836798aa34fd7bb4acbad44e4ee6709d67e5dc2f6065725f33aad084f2b0bfeb2c3b9771b5e431237fe49759bb695a9a394abae8923c4e25c4fe4b33b1bf6a1250985555aecb0f116eacbb3e048e5f1c17518598ed222692ad777c7242eacbdd606e92d2b788f56239ac76a65a5e65aea97f7e6e708e4cbdaa9fa670776ba67c1)
(br 155
(pk 7 26 0x25c2fb5898275ae7c7cb691be6bef11e2e954777cda772a97da52e7b84af34c86fa3d58cbb7d7887825584c32b7ab5fa4e6725d9f3032f2ab4b052b748f0bc3cdb2905c5aa60b7dde478bc1e52cc82ee2a7d76d5bf2ee1)
(br 170
(pk 7 29 0xaa59b2606e2bf7b4cef9520d37766ef5ab4d56efc196a9976a2d3ad26d2388f9ef8e21a7e7923af97e366135ecbf7491fd79174b892b5697c7135914af98b54d61363679254d62f426fa5d5f922f637d86ae5f7c776beed6f7024a33dc9bbae953c92aab37da7a497d2efa79599caf7e48dfaf4ebb5f1f4e495a75aec1)
(br 172
(pk 9 26 0x23c222643391a4a23eeb127865bf4c27ef3e3e644329472eb615a79551a51df1f4e21c68b79dbfc17cf84e88cfc9580e12bbd5ae39bffb3c09ab03381d3c91ddeffab2af5902f996fc52f7610f1beb536d8f2036fd75ba4b481ba2c8e0b9ee8dc104fe4524cffc746886a3a5ca362923ab87fba4aea5d56df2b9a49c9956bb32d3b3f4689f5ab940986f00f5df3f20baac1d66621d32ebbb4678fdcdedeccb04092def76916611baeff5d6b1ac5e7bb4e95a2596cf55ad56f23fc72d556cff7f540cdda049ad56e6e49a395e71b30f9f4909cec6d85c2fa7dde7495aa1391b4e80bc8c766d92f46ae0af86222df2f6f607a5c4e575bcc969a75474c8a3c3d2692bd5f922f3248e4ce4323926128cd5e57533e4f34606e1df5da64aa8d1e17ce9e7489272d5ab5c0976e9cf235d183dee0fede8bc137e6084f479f37fa4f769c8e049ca4779ab99ea32f5583b3f7fd6bfc711caa15baebd57a8d3aff5ed1755843e5570be2ddaa643bef60877a40930def1bc9)
(pk 9 28 0x1c586fbdd8a44e06eed36a74e4c979778477ab60dd30b044d1d9541736f7e8928d0a348eb7b922919957cbbea64b5da57f5d1ba1966c7981dd4ad4d6fc6ff928447dc89c4aa1aacdfa110a93e3c67b785bcfc47a3436955e098660fc75d1877ff72ea8c64f8f4f9e57aa4522753f6f04df2128e5821928d4c19bfed04d53a413aa864db4af722d52f6b0ee5e7f9eed72e293b9f1c9d6f23b08a7c8a64ed1a59a184e52bd03a51bb9524aa6618a4874612b7c725bf2a7f8feac1587f56a6a8db776ae3cf246d9f75ac0e725094954cfbe17f886e1985d26acfce4aad8772661b493ee17254644a81be9c9a04e75aac9d684a56a04957ff233ee7df92c37b9fe1955956a23bdd655a3908320dc194352303a7fe19db76559915728b489c33e4ff7b9843cff5598386e986d4525d69f28936d5aff714856c9bae91ad48f5f2e7dc8f7c710a060d95e86288c89ab50788f822bd5dbf94bb794372e85dc92a9b6894691c87aa51a467b8af911b55483655218a6d5328d8a49a89078a7043ffbbaa23e54bb8df961a5ac04fbcd9e5f8479d9cabf2d6fd930b872db0d74632c21483749f179ad93c328f590dbfb9f77ba991299643819469b8027cfcbfab0255d2a0f725d5ef))))))
(br 131
(br 155
(pk 8 34 0xc75608a8da693e515e811ff728ed8e8b15375d84ff06a9a7f894897da3e0bc83c5eef1663b3ddfe5b6904446cdf7540d094b4eec6ca6fd564d6e52a2eb257ecc7565e183124de15bbe26baf8cb338e4587a9a6083d1c04b68aba4c75e135a546af23bfdd72cd6ca361079d88f4cb1c6393a5fe40b84ce180feb86a8a924753556238bfc9162695035089345908d75182bf2d2efbfcb3608c8322f51f78c9e083da62f44b33cb2e459259645bc96671d969d39dee37d699f249e7b960827ca3dfa48b54e4093bf4e671a53ae5b577877e40d4ab2cfcf2e543)
(br 106
(pk 8 27 0xaa8921a425b6b20f729160fe489f04e4d1aecc131ce8b65538fda44c5983f1cf8e84327f3928bb3e27098d709794ab2dbb971e6cf1cb7e6de0a3c86249bf0b817c307ee2c72f913ea33fe137ec16519eb6272aa2d8883d8556c79dfbc97f272abcc7633bbcb0ba490caa8b55978b72cc88b42e289f87fca190fceb85e4632a8dee044179d37ecf8b24672d59c9d644a33d9365613dc09f1eea397246a332d16abbb1d7973f978a7e8dbf23fbceb969f99651e45ee55f2f388bdf9cf56976105f055ce7633cd3221f6855ef8b18f9d3af167f2f22c0d5a89c927245117176a2e17efd960898d90d798129767df1ccbcbf42715dc9ef0797d82cb799c902492c277efccfa367d6b2b)
(br 99
(pk 8 26 0xc7826a38b07bae5e07caf243ffd0742f1ff88c82695ea895fb4fbee4eb564ea2fb5274cc77c65322f1251c510789dd7ef1e67f2f5717cae474207e903d165a9d55e3b2889c2cceb87cbbaacde4251abbb8870303f4beec70b3af48d9f2d43c5e860bdfd3a335ab19dc8eca799b627778af3a4323bae43762fbbc2163e8c422f9716abb591dead2afbc919f5a2d5f7f10aed2675c863331aac24432191885474d3a4a7551275f4664306ed247cce37e69b574969f262f0c84d2a1d9f9f736d3acfed389a7dfbc7bb2aad855cc70bf57f47be670fc9742128edc4579518677f459e925e378b321a5c85f70adb6b52d594cfef326267d10ab84f33f24e92d2f34bb3c842663836c2b50fe5)
(pk 9 33 0x8b64c3b3f679098266f5741bcc2565a5df6cce427231c76a313b2ccafa5a3956ebe748bed38978121c9a78b6897e34c8ef9da8d9eccfc73887e73d709863cbd1a5556574599581a9fdfbea56420f60b2d99c6b87fde4e8af194d34b977eef3dc7615bb5d70fcbf3df18640909b33decaf28c5e91b27bf19bbd82f8e159a4ec2683511ee2bf2f4911ee921f9797e04beddacb7c71cb339c7198e4913bda330fced4c84d0c7c755908bf7efb6674b9595ed4c84c131fc5ba4dd87ec79f299458e4dfe36675f4ea4ea2c1ecf926514acdf0fe0d3a8edde45fe3b197d9e5a1375c094725df4b56fbec091caeca21355b3789cafd269f8e779e6ab39570fdf1db69d417bddc4be473967515ce5d7532138327520f37bcf3393a84c722bfc75328475cbd165789263aa908578cfa59836b57d93a97a5c3f0c63f4b3e557120c6dab9c9f1dbe1cb2483eb812349daf9c4dbbd84c3971397490ebcd3d24e560b3ecf2b97dde3b9d43f7c77d7138e2be92d4af1845e95190c5eefb3c7e76c7b891bbe3b4ec37d8bd8f139697cdb3aba49c51ce26555b1f7b0c15f777d17e338b0596a64e38c7776f9f6264acc772ab9a4afdea2755f77d8c7ab3ee8c83bda24e5c107a5d0e1))))
(br 155
(br 166
(pk 9 23 0x3bd5ceb1d9b5586f26b22cbc2f0f46740e292359e45eee9d636b281d9305cc70377e633aaa7c525e6cf98e8f1e47797c7b51dc11bc1dfe1166b52495631e8c5e847728ed4be3b3ab859f7c718e86e8472f0344a35b5945b4a759460d754cbe81c2560ad7339931799ff1de5a55684a444d254f849b51d83d85b9951346f8a223e33185afdfc79c728c3c0d2f04a0f5a4596e6445a111fcbbe71d74d39c9698df105f754c90e6363b692035662fb8e93cd3a3b05e1bdd50bc7924cb36f879e5a363ba6f77d0de890aade0686be92390b58b7f126f28a75a6b5c17034bc406737ba8dcab6d5488975a4b8698886c2f7775c2abacb5e4b32eb5126f3fb4fc7224892f4240d5d65d6b4890b80d05d098b2af1e7542f0f43782e79a377319c62d66458545f931dcbed61260fa33182fd555e92249bc0da1f8ec797)
(br 170
(pk 8 23 0x449dc55ba9d5790d5aecf9a48d2486da8848fd24c0f2c2f0ac58d7a45bdc9874b45aa6a12a84c8a396219d0eeffa4c3459559363fbe7c71c9ad5e6db48340bf4e1fafb92833dcd3f546bb7d9f1cdaf78ff8216a979a7b5e50249d3aaaa6f8e45a16584c98fd206ae996d9b05ca3908dc071bf5af5656b9b6ef4eb3da77355063f77cbe470ff5ae1290ddf69d3ac6f8ec1212b5cbc04f291d6be6f22bdb363131a4b5aeb5d448556f0be2ccfd357b1945a55ae26f377a75f1cf373f3dcbf434b7b3dd77c779358728f01e544a98f9cbcd637fc9f1d6855afb7d1bc2652b3a5983239d237c9a238e3a1b782f79d3a557b094726bef1c9efcf8b7cad6b867ee97b92bad8f2abc96937b489bd597)
(br 177
(pk 6 21 0x5a8e54be9c78a984af8eeb91e5aacc90d26f0d575f040d1d9ff3cd6dc89a2490c659507a8dde2f)
(br 196
(pk 7 28 0x16f23a994e9cbe4e53fe9001baa6332a14617efc6f034950f3927f6b971f9bf5ab2ad8fe8f4af3855d736d93394bc7e1289a5983606954eea307b1d3e0c8332ea642ac671c1e771ae8d48959767d0dc2364d9bdac9ac7e697ff8e698b9cf1673a1c11b2785865aa195af565a9bfd5)
(br 158
(pk 7 28 0x19dc91eb547697661575dc5f1c2577ce4c91e55c10798f2f1fdb624aac80e086b8c6f3b6db57b4efc5111af6a36dc9904c222a4826aa663659b0f942f55f547959b585a27fe1de7c538c72da846524785e266b755c93f83c5492a99b66f88da57081ec24d0beb5c359bedc892b5799555bb92a0d)
(br 180
(pk 9 28 0x304e4b95124a957090bae1331edf11b226331d5e3bb515aee7c88c8ab37c4cee46fb7fe40d8df2f0f1ca73e92d0ad82ebdd6331d3739486a4f9ce2f728c97ee4b892a72c652658ebe37c2688cba32e498e5572b582fb51d82e5f9697d0de0488d84a6b0be4d2a9bfcee320cee527dc931f3e17ec7dd149067724a363b4834892abbea35789ab54abc96b0ca40e90e420f0ca6f18e31d4aad2b6f149fe0d31bb8ef6a1921d1c0db49adfc51a759fc932aa398fdc9bec98796aeb67cfe73f296637ee8a309649fd43a26aa1bd3ad09206bacb32d51b01e5ea46f91ddc476b2a90f9148328ff1c4e97b942e2e89944b3c8e0b813384cdf2def92304d77e38340fa6405dfca4ee55359bfa407865bf449dcd7b946f75c85fe07adeff35ae97b1af8391dbae1372adecc97c4c955120b81a72a396b4da8cc8d7c6b78eed693ecf0dfb78be93e71444a5986be4c0e88f4c840eeec6119661e075a7c8b7881e07b7d54c23d185c7243d5fc34a31781bdf146eff1d8e0d763b8682e26bbec3ab544968eed603bf1c848952ba7f0ca6f5b)
(pk 8 24 0x26d1b1bae05c536a0690baf5611b203f8e67bbdd23b92ea9937384368c2e06baee5212a88e8651b8d3e7737cb564d8f49f02eed834a323aa846e248b5aa6e63cdb38e406cf11b7251293e4991c994796a3953551bc46427e381763eb96adf2122c0d2891e11bae557c71282563ddeada6134d63ed4d24e36868aaa24293e4337d12637711b67b5905dc9094f7ea8236796b8c878704e255f291e06b3eb790b92eab09782ac9aa585e61d6295aa29df90d08c9bcaa67ddc86ebae6db92eaf9)))))))
(br 159
(pk 9 26 0x146a585935d1a7471189d8f19e6fe96599ea5fec7b09ca5fe75d138b74cbf8b6efda8fe77d556acb2913aea74b364c9239316250ef7fbd812d396a99045a6d2eba9a07e35bc80f9f5655a18516a4998a5ac4e4a9ff87ca23a199ecfdbc6bbbf1c7b9a484ffcac6289cb3a9d58fe3925c78b6ac8a5f1ede7c76163c8f5e9269d4a4acba4812c61341d348b534677b16fcf3499d787ec2867290be3bb3635bc11ffa364d7acb4a91e5a72e15d619dcfe5655ee9209c184a67e090bfcf763dad37a0c46ce55268d955a751bee459cb0eb723bcefe38a44c839d4cfd277b1ad9fe3f4310e2fcfc533abfd96436f1fff1fae094e53f48df5a74061f93aa0dfee7203c890b59df2f5ad2a12aaf051d5c3fa3b2c0f65e95a90a9f12442b5ef8bf8f7c755fd8d677c8ba69f8ffa4ee129175e59bae430e48ec7f1c7fc7e67)
(br 163
(br 99
(br 218
(pk 9 24 0x778be6e5ae5c177d25f7ea6a9f25d99e545f21da8db35fdc7f5ab285fef28999de7f7dd7a24d7d1c578ee3bcabee4e6db5a9f19ad55c138ff1f6f1f1c8df4d18fd2360647864862aabbae6db1c50ebba8c337fbb181e3c51b27426670997d0c91ebb2125c9ca1d5714599feca37f393209ab551a69476f203126727b9b65e976b25e5f213bbaa51b237f79de73bf95d27fe99323fa3c05cee5751b7c8fbb3aa09913e392037f9528ca32f27025573f3ed3e04edf06721a9d63289666b972a90b5248f77a9ffb92a203faca2886527c8f2ec9dde395e817fb946d8e2b84c72d23f3fbeefbf1cefb5527dda72b9f759bfcb5ef1672a2cfa492aef23fe8ca3234f2e267dd8e77e67e509a274d6601f8ee4d26bea8db6f0d72a9dd85e17f3bae5536d2673f78d3eff9435d7e17b965424c6fd445dcdb7289439634a86a9a0373937bbe1b9cee2bba6495134e7bb532dcb00ee24de86eef69a3973bd948f2554c9ca5e52e36354c81ad4db34e0baf6d2a644dfde436f9acb444aa64060cec9a5cfec60be7c9793e72f5fe92a10feded4c9fd8c4d75c26e53b9f6d69f19e49b7da4d6e52a91e4353eef135d24172136fee02735c93771ad54c9da6486fc449f0d1af4b945536dcba9f23c861905ddec70f)
(br 170
(pk 0 0 0x0)
(br 204
(pk 8 27 0x5a9796b4b37a1bd81b95768de0cb5995ac81e1703fbd4f9b5cfff72195d2a5a92aba77078be4f9f895eaa1076fb4a87975b0321e4c9c28aba5c4eb552754a47e86f3aa6ddbda7692bb726b77b97e83b5d77a9f6061e6dbec3252c7957dcbb42d2a88b3e470781e54c63d32d4912eb4bb5777349698f0f1320786c57a7c6dabd48ebcbdd624f0e8c71b72fc6c4be458195cc7b78b4afb903d4f8c7e7b504f6a7e2b9fd0c71b6b4b90fe857527713b26dc8ae863fc256b233727d6d96684b26c6775d2fa3)
(pk 8 38 0x2f14f7975deb78bc0b83dd37dda1bdbe1923adeef7c767d4832ef6b3ff590bf89b5a68c44fb4f55ca1a7a3ef08fe8df778332e1e0ca8f267d4310df2ed3a075aa637faa2b8039df9f2d509deea7dca26fdc69f9dcaea9f976179089a4348eb7946cdb2f89ceec7b49565dbea5de5aacf947f735b036e42f075ac90dcaa7c7e11866378a52f6a4b927d2e2b82fe13a72d6bcee435cd5e72d73e4bad5bc1ea4cff794d6d99ff736d1889feb90dd572b1c09dbe147766d91dbe89f2f819c3c44ff7e5dde6b1ca0da5acb037296a8fd6aa7e54fa08727fbe129d681c230ca5426fb89ac9b2bec6889a55c19cab4626af4be34ab83ed51bc0f6515d018e40ffb3b85f9311be8c9c15d97bf9413cab956a42672544ca379be292ef7559f07fdc29a339c9d8e8f))))
(pk 8 24 0x3956a290e4cf8dfca6d31c48e5076e9ca5777b1ccf5a7e72ad63396f970c6cf2977c064bf28779744e4ccfef33cdb1798eb5e49ca54c53f49725eeea499eca3b968467ffe05dd55190b01a9a47ade9569cff571328cae4d34e9318eef5bc01b94e547a8d6a9d632aab98e4de069dcfc7f190c737e8ee8a39772e4c7f7b87e63f541aa36e5d937c701ac7ab9fc49975471dfc9f3dcdf0fe545751b4497fee2d77efaed9acee2772e08fe14fd35dbf6d43ce515afbf7f64c4ec1653ee74925f89fcc55767d19f69f419f715e8cfca7c4cef8117dd8ea64be4e359f7bcc70f28d2f2a1f7571371e77dfed497ea884f7b28aefaa6a5c266e92fcaa749a7fb667))
(br 167
(br 111
(pk 7 21 0x2b9ac4f6aab1ac6bc6aefacce970eea5df35ce94ca2cdabfe5124950314d5297bac63e1d1f6c944b0d2accefa9713b09a934d1ae519dfc701b6392ed6aa657998c3d35ab262707b33beeecdbf55b0abf94af69b95fc5206f96b5ceccc6324fcaff1d8f622bda5c66565065fc118f3937c19caee2e925f15)
(br 170
(pk 6 17 0x13cba15d90f0ca25ac062a65f72ab5c0d8571ce1accf2df630d6b36384986be0a987cac6b40922f5afe6799d3a4d32109caf5d253a0484cbe06ec6ad78b3ca5dee2a93dfaf)
(br 99
(pk 9 25 0x1664da36fc0ead5f76328c4d1cb7206e772f3eeaa5189a3279b199bfc3f137d185cc34c9082cfef2a42438267088726bff94bb72d58cb4c72eb82e21c3be5273dc660ef9d7c72bddac6fc9db4e5c4472a1ceea21db95873a8e5c30f1be7f1019d82e7b833ffb9087099e58de290989c4d75c43ceb37d933dc86ec0a934bb0d91bd665d689f10bf83e8c95393243d51dc26a11be1b06ad3426ceb61d6315243259a6f3090d5cb89d6b17c6b9dc88cd86c6f367c84873cdd9b19084d776fc5993b0abc95552f11e06e42a653ac1b3bb09246f84c82665cfe4376134efd528ed421bbab25c5e37ddc3fec29618bc937d9094ca124f463f1474cd3e770ee7e57a9ab09d57f70ec7efbbaeab8b14b7e1e297b8b5fb846269eecfe57558e2915e59a1d7d469524cae14d189cd4997616b1e69315253a8ecbc26f84b4e2cf0d1bad4db8c1e4a80dcbe2c61849d5479a92860f9d03aca26ff569914916439791e7be998c17b5d1bfd548b2fd581710eae1503764c3bc227086776a21ffd2e7bb3edff2fd)
(pk 8 24 0x18e4eabd5b1ab5cfc76f315e8c2bf290e7b892a3fb81a185e6c73f09b89eec329b50fc72251cabb24d3ad59785990fcb2a5af542fd5c9a2af97e956fa57332d73e63fb1ca7efb6b14a7582dccb87797633b52f8235ab872891248f6fd5617033ca8725c9ce5fa113f82fa6b17a8f095677430eebae5c87a921eed38b23c4ebad6afa43b3ea7fc6d30487391fb32ad734ebf22c12133b5260ace4c9dd5aeb5d71ffe68bcf813ff6b15))))
(br 111
(pk 9 23 0x479dc5987f16749ab3b4f1d80c0d855455c7dfce67195c73eeccef3759decce6d9844eca667b506e2cd8e1dcb88bc301ba38091544b7e40d75947e82b930e51bbdc15792ccee1e64d875860f3cc9492d344067761d55b2ba491bc559236dc4becf1c90986e9532516515d6c7ba48ee7659e09a65265ad730cdaacb15f09877ee43436feec1b511f33999eb5c818c94efd2759036b1db5731dbf5211cd6cf3f199eeca61855df2e1f9ac6b8c9cf09b14b5c547e395e970be6b976123c7e56bcaaa9864265f0e88e6b51b12e4755330d72aca77dbcabb51f44966736d9eb3e507ea35e38035bddf28a2df6b3610eb4971e124be8b1a75f1593ff3644f3b7972e556bb1e1ae0f39749153eb3382a8fcb31e69f2b3cd65ef0e091c096fc8f4e8d966424ed7ac7ba4901808e7dbcdb022d61af44546b7deccfc110f2ff43b60d6bad548a69afcdd9946975569c044fd56ed5a96be398752a7229b79e7ce1cacc831fb5813de3294db7abc80dda272cca27799bcdda73b14b0c761b146e93e62a610a90e7667e79af29bd246d86cee6be514bdc0996bc1577f63)
(pk 8 23 0x77beb4e7264bf30efcab5710eb33058e1dd6bb338ee7272655d821cd59093b6a43b3e472af339bf3b244457e490e52c195196d64737e76cffd0ed56679cb33f693a271cd6b8ee55aedc929848bde64229212ab5dd71d89d9f35b1cfccf79beaad5ae227d5d972e10b33f25f5de77fed505cfa7265c4bf9529a7e0d7577f09d3fcf6b0e44e6577c497d2190ef7109ace4c8e44c999c95fb98ecf9dd771bc57359767ec98563fa1c8f19bbedb75c7990f2afac98878de4a8c98e09594171f9df91a73b05cd66556b95af82471302e2b8bfbd9f3e82443925764219659dc4ee7efc57c9b04473924e19679ee5735cb92e0b90e264bb1c3f15d0e45b25d776cc9b93219046538231d0cbb2710eca13ab10913bb62f6bfe1cb33a54c732be8fc9d04ce58a5fd6b826e4c8936b1687f5af9904c874715)))))))),
(br 130
(br 97
(pk 5 23 0x63d3389ac3bcfbccaae61f04579569df75584ce50f299f2d3a89c0516f54b8d7f56f)
(br 194
(pk 5 18 0x1eac8fa9db4e9d72b04406040f59805496ac7086d63796aae25706afcdd36d76ef)
(br 155
(pk 7 20 0x6153edff7f28327794aad7ca3ff09b724583447edf3e62c86ab5ec0d6284dd738eed2f0ecefa323c0d6384d3cca84ccbca39b84a5a5cbcc9b9e53a3b5f23c0d75f0e23937945df4250d2d528d9c764c87ca2544debf062a7f16ee5840d23c26d6ae145fea4df0342309b94d695ba72aac53743c17abad58fcb14615b57f97dbf09a54d665c1)
(pk 9 37 0x4ca3c0dc06e5dbe5521987d46facdfe7ffd16f47bea5d5fc9b613f780ff203fca3c7ec981f82795aef17813feac63c6ff25a4068305d2a6d76a7575cd6b7865d57fb7e79577781a7df516a86eb8bd56b78128e5d259d44975569725c3cd615035ea07e0bbc4e55a5605d7770fcc2c12b9666dd1a552e7997983ea51b0ff5dadf8ee2aeb96f1313a193bdd5a17ff81a8977e98aeb531dea5be5d82ef75d09e423d0ca4ae15855d776a5e8c1e5f179adde91b05fc24800c9a554a91ec12167c492d55611b1df4f3ea020be8dfee81aef3fd1e2cfa6be48872d762ad2ac2614a87b27e48e79c35d9e55ca5bf77bef29945a8a49335b09098e4acead653ac105c3c6d1acec326cd84853a4d2ba0c976e581949389d5a797148798f748618e4e9d4b54bb72efdd09f1e9d67c3b13dbc26ad43cb5430af6b84b523a9f4bb92ff67db92d4de33c3dac2f8325c2963dd2ce3788df2ec32b4631e4065564d1bc9bd832e436065a5729255fd94183090d549f19baec721a4a599bec26db727f359550695a31389ac9b4e0f17901a3cbad3a0c86c983f943336b75d507a5c0eb7e2f137a9728114cb943d3a6536c053a95fef95b))))
(br 118
(br 156
(pk 8 23 0x2121982777404d25af98ec04c9e10ee7522faf7b2573d162a787094cf6b30ecf35f7cdb1e7a5b5d701c4ce494d2ff66e63dee078a8d7c934cac5eeeb05763f01694ac3b8b3d01f742a0cecf69b795ecf84a1535adf0dc694af928e0ecfd9e6390baeb78bc2567f181d97d19836a951faad9e0279bb65a5661f339877b9568de9589a67a889417ad5ca42027695efce4e18d28d2b5dff)
(br 172
(pk 8 37 0x31878465ead575879018468b9561c49134170949bc8f2bb265561ae94eeba12e555f96672ac9c64cb799d567bb92a3af2d7081eecda44ee4abc8e2a16ede27629b73a84f2b0349191d99cb3139fc0d36d0ce21af235e71c5609ee8377cc58b1d8a56be4b56d84e253d0cce5c50bf0e34fe79f7242f48c8676729444a397ca3946e4b040d2b9458f1a7918f1639bc6bcd26771b3dd9f239b6b7b952bff)
(br 200
(pk 8 38 0xf1d87f2cc8bd8626886e30dc76a6b92c7bb6a43d2715d44db08c6b238c8ae0d632e91d9e5b7715d545291a12461e891fc1ec58b09c227c0a969d4fb7e892a90d23c230c81a0fd263c4e2bbfb4f2a0993481c100d5d5746f37cdb44b183cfec1fb8a7d16aedcaeb6190a24320f1aeeb4e122da457bb8d3c98b9beac26e586b08a9a12b1bcd338767570f6a468770ce8914963f0d8cb621e49134ce207c38b3184403235ae670869875b02df8bca58d0dc5258f7243b0be93208a355c44fe298dbaa2ed744964582a41e3d46a254ce06894bb4490c8e27212931e2927aa6717ad412abb93562130e049a1b554a240d77da58f0458acf1780d3d6b2340ce07eec7)
(pk 8 31 0x66717637a0ca5a730e7ea672bd583d840ce61ca9566fdecfbabad584a40982a672365b1d981d31b6790d31c1efbe1cd6c38f7982e2b85e6bcce63b3e0fdf92a37d8d5f921ad5c647bbddac2ac6b7b0e403abb4eab16f339a4cab1eea996b843f8ce5aa0b8d60f5abcc7ed3a37c0ecf866e63f54cce25799d82b791c7a236e4a99dbf203b1cff562304e84909c20bb3d56c7ca83c2329231c3f31b5cab8b3f4f97421bbdd5c1765aadc6554cedfb4e4d299d2b5d3f9094b04b65711c546fbdcd60bb0bcf1467f907b1a9ac54ad747acf895fe09dcad3e51639b814681d67b32d387daab53b))))
(br 121
(br 131
(pk 8 28 0x8e66fe3821591d16975ed86e5615d96cb92ba03b1c85de5e811870465fa5343cda7720e1b9d956a361bbcb6575f9839f00f3be55d95dc69f28cb602572eceddea7d99fccc1017795d6a27712136a56cfaf62bdd96dcac7fe395eaab5ab192647449dd2b71b467095c48576cce5731e2de6835f1e78a8dde517dcca974aa0c4e03fedeb181e76429596c01b095c04be4d1ea02c7e5de571dbe8bcb787)
(br 123
(pk 8 26 0x156c14599bde69f3b1f68c9aea9e5ac32fba5448fef78c7ab28eec7fd1beec155aed0e22feb28a2334ea2c1732bcd779e7d45946ab2fd8f26f628efc9165e611913beef35d895a75245f7c2931fca9a6b288cdc42377c4e51dbcb45e05d5d930277bd5dc3b30e2c32ea995f769d824260afc44fad013059ee388dea5dc4deb3076af76406ab30e25df973e84ac52b8ec7119a96b246575f15e2d1277473ce670ec97c1667644b31ae8c576388b3bfaab3cf6642144ecc735935a715d16ff0374fa5bde4a7ce3b88d719c8d80c844e5beed18b7ddc13057c91f7cc115cbee3beb33ae8a26651e2851a3f2b448d6fa39281b9f4b582ef8b6e92371c4f9314d91b14b48e0689c858240ce38cc030ece347a711d82d3c4ad9172b)
(pk 8 23 0x199e46b7e3c0464d0f0543a00c97d4921087dfca287544e543fa72a5d6aecda731d76a68096a4c60d1be80966c9b26477a880a552efa64cb9576a4e4b0546c37c9335b0b32e5144eddca7418a7fa911219f59447a4652c29772814a92329c06de1e2565dad9f6673c5fb79097ec39f58576437a9b4873b33ccf0f02018b0ec9a7f99ed64acbf1b0092e77a73eb03c12740f6b6380aef62fbe116873b6098714b355bd4fad67fb1c937674f89597611cde9f056d69d754974996ba92012736bff92f7b5e97e0780b1cc8b07d46d76fa5733f9ddf27d1d8fb9ed72b)))
(br 188
(pk 8 34 0x4ac19c2a670088c1e84757ef14cfd05c871a5f864497a9f58e779d763d33a5ca672346449c112845b1dda4780b0bcb6b9fc4a57a1ad6e827ba4736d1a0ba5d96297f019c09b6478de05e1bc8744ddadf4604995257079dcef52c67763c4b2b1250de23a27d4ce606c75d9f72cbf5be8cc663c6f04f0463aeeeb956af54b900ebdd3e0359ef527a0684c4a5f9f43ceedf95c8448f045f4ce7dcb11e565ed524bd576b7ad52f46bdf27fc4d6940762b0e95)
(br 112
(br 123
(pk 9 27 0x3339f4112d13484fec17dcee5b34455c262be670236fa3611eee4bee6395df45382899715c6461d1bee1925d5c0382c32a1bef76505b7de5d84ae795b8f246848f333dbc8eeb82a7f210bd5d8f23dc7333937b08cd50a91d6f27333811089c92fa3e93aa267f11f22ba38ed9e095f65c4e02a4e4855f76672b8a57e562f8fe15a673de27bc9700e4c018ec262fd33e93ae9d2df124064bd33912c926fdf8c76f9973ccfdae959692e2525e1b95ff763c77dbf3e7d0885abeeda56525cbcd8f1d822ae299cae2dff2926f79cbdec533c960ceb8052695b3395cbecf96a33986a0cca26799472ee283d24acf75d60a8c04cf13299ffca67f36a49b6679d95e84b523ef8e495ddf23d8695613220486fa24d1908a595f766709c4d95af6d289470682d0346e4a54cf0b5480bbffe59a765c7ba4d7b00bc9ddc98330d23651c7c9887338a45a9d5bc7991151e72276606f064debdbfc15dbee947a6ec7fbcfd033816909ade4761f5)
(br 159
(pk 5 14 0x2fe7b155e8e2a6078a9cb9339674d2ae72e098e9a7f97c4af53dd8f)
(br 156
(pk 5 17 0x3f081effbf67b0eeb8548f2189ac3f405fe7ba46c647)
(br 155
(pk 8 31 0x18f0df88ecabd81aa3975b0b606703f243e532a8cee6184dc78133946dd551979cafe214de4b8345bb91d591a39a2e5c2afde3c8a24a81be5efb3eb626fecc4dfb910dbd9dc0d17d9e8fde40cc7acc71c81bc90d40e952b9672f99c972552e4709e6716f087f2146fef1911c0d9d3bcbce52695547120af473f8dbe47f515bd122b9db3e9d7240d21f79072a4be1a7cc991aea5962b84d97ba2ba3c5b24d7d5fe6cb5d519e799cc226f6c9bc232751e80ecc972c635cf33b61cd9987bd91c2677f14c3dbcaf1971d204d21a28881d0cb0ad9c9bd9844cdf970eee92fd509b466d92ee531b36da2dfca90b2d9f0f2eb4e080fe490b159ed286f03acb6e58689134df7295c32c7)
(br 201
(pk 5 11 0x12ec15796f71c895fdf04dc4bf756c018be8ec3b0c5bed)
(br 91
(pk 6 18 0x79dc097c86d132a5427570cb4f966718e7fa0e8df4ca71d12ccfc90375b6580291bae650ab2cee1ecce2737dfc91b3cdf7559f0168bee51e673295c0dd96e5ef)
(br 181
(pk 7 24 0x25c0f77867ccbbbed128d03729c712fe6bdd73041f6ff2ef64d27d4602517fabcc9938e84ad03d2a02a317e15b23780a8dd737dfed121c06c33cfdc31f2fe479424a2e1b2e2f63e8da374bac137cb546e5cce25eea8fe85709ad8b6a512d16191efac06ca7285602c123c545286612138e5f5b37df512d121b00ea6f7d173b9ca2b7666d3cdbd86eb92b75fe157f)
(br 173
(pk 5 18 0x1a5d73b96ad95512830ab444923c04f32a523cadb525fc86cb21)
(br 206
(pk 6 21 0x1ee4d72a25fec33f8b6e5c32e972bb3ed176adb19ee1575cd24df5bc97ff15d0cb967f79cb961de5d9f7dcb937caac34490cf7659ff338b684c7)
(br 187
(pk 4 9 0x9726f5d98e7b8bbba048f124aee5)
(br 47
(pk 7 27 0x795d828d5dbe8de2a4901aeb08d8452599c9bcfe556a4af7e5f4b3baff21b1b92ba7f7d36c95e52a94b0a4aef2b2a6880ccc520f5352eccec45cb2319f06a2078cf837b901a9a35d2367e3703cb3127dea6bfdb407c18cd8ba4d3a93e51220ddbaf24d19c6b83dda41c8d8728a9aebad3ca6f26e159a4f772bae9dc6135b)
(br 38
(pk 7 22 0x8307f289d553ded2b677a3d8dd9a7580d863dee81bf91b44cdf31c5ebda4604feef26f393a49b977b36a4a24d3f4491a2b6cacb0f1df5d7d20329126750c2379933a4de24b4b1857e4e3a25a92cbc997599c8dfde3fe9e5)
(br 87
(pk 6 13 0xff27bb924de40ccaccefa5544dda030f72923133bf339449bda4bb5e3bf227bdbdd7635b03da5febabb01449377f)
(br 51
(pk 6 20 0x2dfa49391b267baecf3daedb33b88ccd49b79745628d781fd77fad95e863ce45760ad45968f0f75d07926fb892d253e7958c5b0339c77f8edda6d75ddb629ee15c8991b7a4acb9d)
(pk 9 32 0xa43d8704d76ccedb645095d28a4c07dddbc80c49213a43deeb48ccfec9f28e4c8ddfd492eda4db2ab275fe42461e9303ee855fe690ad23515e38ccfe69af772bd370f777995230f6675db9269a31e3a27b33bda537974516972923694aaeb943dfeb67b88cd207bb4aec9a375145c2b578957babdda2f28f7d78e1524b768f199da5d77fabd124dd6dd9b2671cf3510aaea37b37631d9aec9707f2be893ef3cf4848d26c8adb6da93e42eadf965a26bc646ec2bb7b199e2a49491f9512d718a1e91d34bad49433be1921e5bc5d8059278e04cec2ebc1a379540fef2ed1e515b17f49df15127cb1a4b3a0daf3a43c0fed9ee8b9370b7919d0fb55fe158ccc8dd8bbd35e133236f67c0fcf1b4c9eb8558d23c0608391e4674aa5247a4a8b9b5db16ebdd9856eb8e53dc1e89bb67bebb5db5e3dd0567baf1dd748ede5d7f24c91d342a48d4468f29495cfe6d2e5feed65a249376d6f0abaecfef63c13e290b787b49b6c331cdf7dfcaec26cce5732374be937f974a22b012efb31fc0f7d77b33f9e534aeb88556fa6b1e26717628aee4480c5b7b84fcbb4c38ecf23e43c2ac7807)))))))))))))))
(br 76
(pk 6 26 0x33380ca90f8c5110cbaa63608b44df7dd76cf84ac898e17c68f5a757b89eeb7fd4bb4a56fbb9432ba688123aedd56675ec4d4a88cca57)
(br 70
(pk 7 31 0x64f33b93f4be792fdea02d13b75586653cbbd99c4f468b12484ff9596a354cf8cc72bb2211afa7ba27d5b4e996668ce95a0c8b37d9fde63645dc4fbb4e6ec67d124c6d8f3b95c1e428976bc89d8d968715c5419b9f89ba3699c8b1fdd3bddb21d764de5c5b5d1e856bfffa3256bbeabdb3397c4d61c7625)
(br 111
(pk 3 3 0x3b794acbf)
(br 192
(pk 1 0 0x5b)
(br 80
(pk 0 0 0x0)
(br 96
(pk 1 0 0x5b)
(br 208
(pk 1 0 0x79)
(br 106
(br 104
(pk 6 17 0x34b645dd4bd1ad54cea6a8a4b2c17a38cd16eaaf683266eae4b88c59a5d168d44ae83c23755bf67e9f10c7bea01c114fcbaf984b661a6746f285b472b)
(br 88
(pk 9 27 0xfa5e434074eb26770c83d8287a7d9617b2c86c106b94438c7e1fb7430affd8d2f6570bfeefc19275d97e3f85757d3ea28b216583cfb1a0b74ce0f46bed3fca4367c4ebbef097ef0cd3e4be114ff277e44f9c9292cb72aeb1c3d0bf0f8d293bd444e2fdfd96a6772b3ebb5d4072bda96f2df8247459cb2321cee23a91f90aecfe08d5eb6a67d10c3b788fde2f575d93abf4483d16ba61336fd968d609e45f9b4b975d6f9d09ca5825fa8b3c431667ad23789412b7c44fd3543f48d1247ad59eb7b86b228b46f787255c1f49967b448e8d36608e115c433d46b0b1e895d292c72ecb5de334589d85120f21d828d0bb3e19ea4b33d60bae6d7698e8907a9945916cf8a2c757a998d04e7b6f04a572de87bbf68c12b94519ea39dfd75332b2eb0516bb5a87ac77282fea39b88746bcabd1625407346f686f7a81)
(pk 7 22 0x645d7ef2a6a58ed1468166f63c1e29249fd2b3378bc2b74d15dc0e03709e48e89f18f12832ef2c5df79764738ec30a8fd03aea6f23513e23cad96ae11d5e2c21855d74ee7c2f68a391a0d4bb2cc64795872422ebb7e2c3d6362d9df2b573c9d7239e92453206f248f010676795d8f21b05dac6f20f6388663ddfa1c72385bde8366f611aea51aae43a37b45759fa6725617ddf5)))
(pk 1 0 0x79))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1.result
