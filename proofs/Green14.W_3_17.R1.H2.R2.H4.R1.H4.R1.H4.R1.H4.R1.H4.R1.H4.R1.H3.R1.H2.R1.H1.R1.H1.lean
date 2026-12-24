import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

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

private def cellTable : Nat := 0x4002c2001c1000aa4230840026907c1c84a0d8003f40034a001be82a094170440017903c0c8320580021c0033d01c05000bb403004002b20014c7f9fd3fefe2047ee00061000178007d9f87de001e47d9f53f2fa4000ecf9be5000a43e2f840014cf7bdd000b9800631ec7ae000cd000dc8003e1e879cf4bcc7a9e53daf24001aa001a6789e18001fc000ce001c9000108000740002a00229001123b2ec1da75cedbac771d58000e1d474ceeba4779d13bee8400264e7b9c781cd8005b4002f8e5b94731c93c6e41fa71e001b50007b38ae240011200108709c1386e040019cdfb7d000b18006740028e001c3000fa80082400044dbb6d000f836ada1b86ce000506c9b1372d81ba6bcddb5c6f1ad37ad64002ba0008b0003e352d41aa69e001690007880079c0008cd1b45000e9342d01a467e001066799d34ace1a666cd5b350006880048c000c8cbb2d0003732aca4000f6000f464991326c819863e0017b0009c31ac618e62e000ad000758006bc00096000190010b8000398460e000086098130ac04003fe000245f97d2febe4003f0bdaf4619798006e9785dcc3aec62175312ba4002de001645c9712e6b818a5bcccadc7196d800654001de00063000ee8001116859cb4acc5a9658004e96458cb5ac5000588006296057cb0abd0006e8005c15c56e000e10007d8002015855cacaac569552baaa400312000ae54951800364002fca7a9c5414d80025c00120a5a950008d8006c94851e000e651945292a240017e0018650941286a014c4fca9a7d000528004fc000ba0003d000932729c4003de001fc4d93526e9a40007e0020b000f92629840043a0021a4b92d8008112c4ac97a55000192529413249c99a4c4e9252769213c48e000b5000d58006a12047c90a3c4891d80052c002a6001d70008e2328c4002188ba2c469152368a40013a00185000348007311043c88a1c4490d2268611c42e000b3000ba21284400176000490008820a8240010481a05000c9202801063fc839fd00054800684001d07d9f43f0f98006dc000d87b9ed000421ea7a40011c799e43e0f11fa7810a3bc9e9dc5b0ed8002ac00304759d50005b1d274400262000ff0002f1ca720e638e001b0388e18006b40042a0001b0010c8008ac0044c6d9b500111800878d835c6c9ac370d51ba6a0de34e00036348d1800478d033e0012a338cd800710cc32c6f994380c980032c002786398c320c51ce6240025e0019a308c18003cc002485f97c300bd800310bc2ee00191000f68000c4000745b96c2e0b5800728b42ce000702c8b18001e0b02bc5c95d00090800248ac2ae000c02a8a915a540ba29c6194d00063800598a428e000df000cc80068c00086000342789d80081c0004c4d935001091324c4000560020e2589512e4a4000b44992427091800784003f6001ea2388d8001488c22c479142408913e440a021c5090c288858005e400302001450006d102400821fc418fd000b58005587c1ec3e8f42107914a3c4000ea001d9000ef80080c000220000c1c871800048701be00003000000da3606e1ae00007000020d23406a19c398cc1d0658008006418c3a8c41d8618004386017e000b81785d8001ac001ac2d8b5000ad0b22c05c15e000c3000a70aa2a05614e000e5000460a22840026e0004d0002009a264003b60002c12849096244000e42388d000e880071c00204218841104108a2004e0fc2787d000718005083c0ee000c80e83907a1c0520de0015f00050800268340cc1a8650004c8006f40039e002110001405a164003c415855000ea0521402e09c1784d0004f04a1203008c18845000c78003482007e001970002b8001501c06e0004f0000b8008801805e0001e058158008301404c0c825000f4022084000b00781c0680d03a0601e02e00151000518002500801c0480c028050420203600c3b8043b001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40160100000000000000000000000000000000, 0x4000000000000000000000000000000000080040000000000000000000000000000000) ∧
    ClosedState 279 (0x20160300000000000000000000000000000000, 0x4000000000000000000000000000000040080040000000000000000000000000000000) ∧
    ClosedState 279 (0x60160200000000000000000000000000000000, 0x4000000000000000000000000000000000080140000000000000000000000000000000) ∧
    ClosedState 279 (0x20048300000000000000000000000000000000, 0x40000000000000000000000000000000401a0000000000000000000000000000000000) ∧
    ClosedState 279 (0x20040300280000000000000000000000000000, 0x40000000000000000000000000000000401a8000000000000000000000000000000000) ∧
    ClosedState 279 (0x40020440300080000000000000000000000000000, 0x40000000000000000000000000000000401a8000200000000000000000000000000000) ∧
    ClosedState 279 (0x204403000a0000000000000000000000000000, 0x40000000000000000000000000000400401a8000200000000000000000000000000000) ∧
    ClosedState 279 (0x100000020440300080400000000000000000000000000, 0x40000000000000000000000000000400401a8000220000000000000000000000000000) :=
⟨(br 151
(br 154
(br 161
(br 166
(pk 8 29 0x51ce7650cd8f473eb0ea42bd4f470f1eed4ab43498250d4e9475c8bef3195e6fcd8236532fdc129d99ae755390c9f873645ca8ffe51d376e22f33111f7abf7061194b3cb533c67895ceb251d723b5ee9d19159bea75cd6e51f8a6c48ab6e5a656b7741dd1c9ba75cd860d158e4d6a6034f949a05f64e892d0f7795da6eabf47208e3b538f3fe4dae4cb618fe1cff3fedc7512aaa1b87b89539dd511e1cb7a316d1cb7327f968fcb7a39b668b9b36d)
(br 176
(br 112
(pk 9 27 0x3a93ae9372a5ead356675555b5d2457cbf952b7cf3748946f9a6bb8fb464ddb63e5dc3637d0e244ab93af928e7540a79172aff2392ccbf1bfa4ea27aed155571cde524857bba413091b259752facc99e9c244767540aecbeb352c0bdd904c6eb7d0e49cad0cf9eaf4d1dd121abbf965332d7640d98c1ccfa451f9999ef0579355bf230a9f34637d0659bb8813c906575dd7f2129dc09afbca31df494e2446db1a2ba40b2fbc6654bf174254ae239c29529662aa102662107a3bb3426ea0d9e4cb2dbc6b2ab375ee615ab146fa768a37d08e05a9a28efa4f09fdf1c8ecbe454bf7317edc27c388151f2fa76d28b37d72355cf556b72fd5c8947355916954351c59a1d3a8cc6ea320e750df4e4ad2a673e4b90bf55edca2a597e4dd228eda2136c1355fee749d791a95667a5b6adb6815dd7f27e452e59a6aacdb3c8fcdeab174244ab452aece6e031bacd5c8a71741c3758d91310b5)
(pk 9 36 0xea3c9f2eec53cb3a04fa09bc6aa0d3cf5089bae329a8a817fcb0d14792789a9cc75a3b625295292941ad22bdbc9dcd2e88f8e511fce813de44aa519fd1864f5c87971454df2f895c73b3d20684af40da18570d80ba2a313ca689aca323155409729d5ee013d06e8e93598d2b3ab00fd20bbf7845ddd14a05fc881e94ec555c6270b79bef51cc87eb926f86a309f6402933aeac8a3f13dcb59134c693008c9a5e4a386d95667acb0d6ee0d7e99ec31fdd991190dba2e586d51daac7912ddd10dd4a6b4ce8a0f4e9727cbbaed4755945472cec306cde312e402cabb6d89ea365aca4cf2fe55748455d528d1e1300b196aea278fc3fab9d6c93af9e97f2bdd8628e6efc6311fbd2b90ae6f13d6414f221713753a7d0d21d641c068fe290f3f40e9d078fdfcac9f232f26336700aed774f567e665067c535607d4da2e99b1cfa0bbf90b59b6c0f7b7acf29a66e0edcc8f56dd38cf05cd644738bb99572454abb5c3967470ee1f4a6d972eaabab6d))
(br 178
(pk 8 30 0xa1a29799e5d2dfdf2eb281351dbf80b22bdcd27779accf2bb4e97295749969cce92b991dbeb289f785112e701655dd2e5d217694b6b6fca4a1a55475ba1d5d45e19985495db6fe7979be5d9b0b39b00b0cd29555df93af6db3804c7bf5a0c2bd4a99a1d2f66ce239a0f34006dac8a7351fade52a1ba5363eff4d15e7383c66e3111dbfa54fdfe6a57f2bdccb5892af260c60e6ca1804ae4de687bf590541325506528fbdcedfd0543de55fbcdfeac41b9729b1275b41baaaf74ab34276cdbc363152c6aa871d910947558eccf32de6a9a2961c54771f95d87df2a4af4acce975b2550bb6d22aa520dca3ba7d34aaabeb1148cc64130fbca513146fa554a1744472bcf4c6b35de68f9753f2db77463dbc7)
(br 114
(pk 0 0 0x0)
(pk 9 28 0x15476cd9e9a681ff607c5139d5eb22ed8ad42539d9f56d3b9bab2950c42548e11b3f269ab2a322a6de6129db2a6ebf449894db9cb68edb5b4a50f2a5550e0fa195245c57c412bedd6a1159f4dd4a8ed4eb2db5b6eeba877a19373ce86129dcb66cf99b0954682afe57bac6958615c08128cd063b80845cb71c194aa2a9ba2d1d02b9a9d52128904ade7070e0b686fb455154e95a3ae67696740ce83dc663b097ad641a4dbec676c8759bba26613d5371d9374a5a0ac2e75154a9265585acbf4815e0c2251ddc2517e876ddb6a65b422794559719e84aa72da15ada5730acd9ad4251c2edb392956efb438e5c5e6db5dd6a05f957dcd9c90f6d3ba2a2f1db8d5fb8552a1bad774776b9a1bc7bacedc67b836d8fdf37e34703f9d54329a676f6d872ace626f0f44094b9b7375a2e69a9553a4cfc875505c34fd6304aaabe3885d94dc6ab3b5550e72095e69d1f8ec1f143b22115ccb4e6f366a7472fb61835ce3f6dbd03db63f5b990cf40a9da9d2f972db09456ca60b3e53775f500dd50eee72c9b82c3dd63f6da1da8a3b745e67b0cfafb38a525988967cedb3ba9d9aea3fa90e5c6c8b9551ac254a8c54ee32d4dcdd2bcc676a76da5f3e4f4aad565d6eee5)))))
(br 159
(br 112
(pk 8 29 0x3725abb5b3dea5f77dcb719cb8b106f91eae44793e730f273563547b79c6dce747d4c061c96e89c5dc6eaa7d21d8e4beb713d9a7eae6cca99d7ec9c47b7545022b5bafc89cd4ee7b9d6ee91f152a6770b35e37aeec78c792959d2cc63e25a6a5f50cb699873d22d12a7467db8f34afdd776a86bd723ef35279fa76b7427b7c2e76f962e51f5613d4b0ed9e8a8252e5020d9bebba313bafaa6e11722e5da777518b25c3662e5675427bf959aa809d59e9af18935579b18ec2ef138cb33b031c6df29e2b131d2b917326db01a8b27f7ff0dd5dd64a2ad45a763f025aaa2570fbcf711ccc957e3bb721e866fbf715bec09aa6e2ff1f)
(br 191
(pk 4 7 0x123a2c396e89e2bbedfee9)
(br 127
(pk 7 21 0x1f47972017184aa9a1306d8e6486f8f86794fdd457d5157feecdb632a8589b9ab8d8e8affbed626f79a8619a8d943f44b32ceabc9b6cafb55ab0caeaa740aa7fefb0da52a83f95bfbed6c2b9aad)
(br 90
(pk 5 17 0x6224cf3de0bbaa8cd47e99a747392db6689cf2ff)
(pk 9 37 0xe59255c06d5d4eb8ec371993ce5a3ea1332c577da3f6c1cb2d57d80d1e6f45888dffaa354475ab331bae2ab9bfcc3539b7023c5e84f3b16df6a1b356eeb139edd89571393f1abc972653b4765cb347c6bfe2df26754e13ae25b0b71ff80dd4233eb2533b9fa4870f2d42e4d49edcb1cdf72d330b74e6ef19daa51e401d385b7947a8edaa2e75fd20473b30c2bd100b1c27f9bf7955dd4a84d760dafffdf6126bc87ff296998ec23c935e55e3572ac6f113ff5c97c332bcff8f6d8d5e9fec6e593c7bf63bb71a8b7544eff1d9c946cd4ebf733c42a7750ca1c782d44ed09f4a7c996a72f89f9c7b8e59c9a82d6ea750ced2fbac8f7da2921edc2240aaca472db3b54fc433f2557330f4dfb6905a6611a9ced7597ccbfdc4ed5ced44123f516df5046ee5b94ca551ffdb9de6739eeb73e4df32d4e3e6daadcb2f9bc6f12bb6382c7bca894ff379e494945ffdbf8ec9e3158b1c098a36f09476c72f929e2097fb7479fb4081a2240edb9cf7bbee58e24f7a648e4f27a8135e4f7f9ac2e5ae33262c2ae4fff5196b6d26e5a0556b932b9c7c2e7a674ffa273c54ffeabb325dc7bfe8129ff4a50fedafe96fe1f48e5a3b44cc6ab8fc2576391ee7b53)))))
(br 166
(br 112
(pk 8 23 0x26e3e8ac46d78d7dbb2542a7751bf0e57e72cd29cd5bab6fdc0994ea17ee7d15add0f150f75bb8d0c4e3aaa9f7b7f15b5e419dc556d9aa180dc5fbcee4cd0f52a982ebc9afae9d4ad695364848fbcf2a2336aa86572398d9d4315add02f974f73345704d8c374b726cdb216bcaa65dd51e86ea53b508c935ddafc81a97ee64fdc4e3dd64fcea5955d156eaaa1ffc0cb51c9f2aba9d477eeb47bb8915871dacb255e50c56d790626a737948fdfb813fb)
(br 121
(pk 7 23 0x19207f5aaa771455fabdc33593ebad91129d64b5e766f1f8a73932bba539c199a984bff2ae560f75783dc8521b95f60daa7d41ef5764959f7151d45755f2b5eeb3949d404fc752bc73aac4e412c8b4faa1db5e5c8ad915a55378ac7e12398105f8ec37fe1caa034f7539965ab9706a351c72ffb7)
(br 176
(pk 5 12 0x28c6729d6c809c3aa92c87770ca427584c4386e485cd5794dd47)
(br 115
(pk 8 29 0xdeea1ac337d9163a135d9531c990cc6fb73ce1c7fd472c34dceab600e50ccc70cdbe32e2633d0ed539d3963919b7396d27ebb8ee232764cf70ec81ab8576eb951c39712dc8a78909b1aed8635ea33ce40fcd325b37baceb0eb45b5dd901ffdc396cd72be40d5da04ee3dc26ddd4eb1c331dbf6ea484bbaa91ca1dd613aa33c079c9ee558755c2e5aa6efdf22356f0f72b4eaf71ab287bb7cf9a716ec8c89baa9efc43dc3de4edc7ce48566b531237c7237cea813b1f8df723874ee5391d0c026766bcd59205d7f728e6fa9c776a1e644337da2a11d503cc9fbc4a3a059132d396c336694ed566a4874157ef375910ccf3276196d9ab2e2439ce49372d89edc538e542571daa4d50f53e7)
(pk 9 32 0x921c05765f37c2355c390d7ee0f719eefb4ea290570d008e4247b8959354cb263781223267520f7061289cd06eaf3e6a80dc61cb7d863b54c66095699635335d61cad128ec6a245632a9b8bc80d6f04bcfe63e7f4753bb5095cb37cc93915bf77132d3a3b54de86a251880d629bb0dc68b1cbcdfaa18cbe72d4e8ec56336e39c4a12b9538255513353bb8cf33ce39daa2f50dda095e8d3fb9333b15ec73c9c825eb0648d771d81a74a71962563f50e58e0da9c77a9755b64863e735a987bdba4c2ab18ec6339517ef198eacf07a9d377ee7b863936fa7439c88c6f2758f7718ec6b95cefdc1e2303cc9e663e2a98eb3dedc488304a6aa771c7fba38b5926f05cb97eaa4563b73aa6327704a665f08d4e5a5b7cd92ae37f50949b0cc2a43c08f9a315f6e3e6c9f8a3d797c1e56ccda8b5944a659d266eb9a102af9a90470fea651ae4762b591a9953ddd)))))
(br 184
(pk 0 0 0x0)
(br 167
(br 188
(pk 8 33 0x51288c7473b9bd4e45b1d1dd4d6772f9bdfb88b476ed488bfbadda4e70ba3c4827cc09a945201b8b53475a2a44d9a743744879c1ceac22d483dba9d5358628f52c315ccb7da297eea3b62bb262a5ba0da3ea83c5759bec885436db0e55399faa7059693952eb640b65308c355adbab774499a8e515c4e2eb5254bbd501bf58641b9c1779869fba97fc7e1ddc6a47e31d5078344e0b5b87bc9ea39e757fe18c9e065bbec4fa728ed44abfd06a933c33372d40b0f039dfa9554e55ca777496558fc1e5a05bfc1fb902f832c7854225b298176e12e9ca71be8d3a48d16b32dbba1105c7efffb63782ffa707353bf54711954b5076d)
(br 98
(pk 8 27 0x7512fadb58d674376bc19ed84f54a3bcba4637735f3652aaaaeee8b70f813f78a40cdc24efdc7e4ef96d63cd2ee8369b66848ba1be17694a597d9a83147cd50c99db82353078adafa909628f5302de44b15b3533635d8d5dceb774a9f10912df223b7f7678fdc3d5502e96daee9774fbc34a922f07d4c4f1cb8aaca9d0c23091645fbb7451ea627aaa9c735d1dcfca9078c7156ebbaaf2a645cd04c798cf3839d0c23367955353742428e25df593b9966fa05e5d6940d8781b079bb774e1cd632bdd208e768e77f)
(pk 9 29 0xb7005f5069ad55fb1ee21122e6fe0e50e660788c7e1d5dc8baba392bc2355d3a0f7e9acf23f05fa4dfedcab4b62e72dc9627b6cc7a38739a02cdea7b6a941751c4b514e9632afde24a3d0d774d9d098365f37aca8a2aa9c701f47538887ba94dff1d15f6a20f4dd537f510d668098c7129b0306bc8779b53bf4175dd079acf2cd12d47592b98e8f9361b9db6c62ac2ca77708c50c8f95a766b8a2a94f2752db023f5171450f1dc1c1708c7d389ea89b736776326d5e6de68ee9d75a518eefd254cfa7560c2333e3c33fad7e45db4f3748043e8e0612d473b8420c716a495ea0f7ee76a3d6daa257a9f64b73ba48f9b1f93c55a507a54dd49b6c1a0b138ef4e1ca8ea9ea4a95eb24a9d5dc9d454a6308dce0d8f1f99e54db89b95b687deae96451e07a98ee2cb1ea6b106b195ea513947073aedada76b5e59aa53f1036de86754783c9e57275868b53ada58a3cc707eacd29e947e033a92db7776477f82674b559e6b79aecf41a0482d5faa846d7d2bb9470b8fca5bbadb5584f2595326f849c5fa72a6ed452bf452f933632bfb726c9e66be816aa0ffe12c1b2297758aa9478a12d787b5)))
(br 169
(br 176
(pk 8 19 0x2ff8c1d92c6ee447de374aa425c7915a56bdf281b2a15b965460353b78ef47353e565d465d9edbcd571f79bcf34dead4a7916e25057b3eaab4e825b2189bc5622edb45db4e3939b36ce33db30968e26f96e33a9fb89f5df34d51da2fd2719f21f3468d66b6a8e52c3fa577288a33747095153b41aab9bc12b0c1b775565dd3b2276ed46a234ec96163b8063bab35023374df4b6ca3ce8f90d0eec9374e51c25e31fc5)
(br 178
(pk 8 33 0x13363b9e8ec9111ceed1743711cd05513588adbfd2ac98f465f9534a38baa12ddbe41966a38964e4cfa8a3b54db6d239f5566f8e5d5436bc56b76304aa3d396e8f50dbc6a50d9c383f2899526a2e9423b2745e3e58e5616352a62a0b442319af0b44d1f2a2dc4f1526c2e8ac2c44741504c8f0cd13548ecd544099bfacfd2a5f2258ad1e54a3d4b4e6f4cd624da3da8dfb743c50394a83c96d7a84df4e53d19e9130b528bf3336a871d6544ea143ac5ce6f4e9dcf54a0b3ef3ae3c4392edcf7)
(br 186
(pk 9 28 0x2b5492cd7ecf25a6fbf6dd461212c4ae2393e9dc5fa89ba0b02c256e797dbf5628ab9d169d1e5dc4b37d0e1ef56db49cd826c947925dd02dbd0a592db2664b1cacdb41ee4b39d6d999e9df4a4e39d0f66d8e5ab6bb817264da676459b68ba02c97b612cd424343dc4a50c9b770900b6d0558eb20d75d1056eb350bbba013a2efb3754f36a90b4a81326dc2fb4eb1cf75947b9dbc9d1c84b93d46b14c97d9bc872599e6a64d187b7e462177c76275187e424098bfe7143258586b3317f14d7d10494352ac84f502c4fce6e8f76d339640ca337604abfb24e545a09a2a8b36f90d5d59299b3dc63b93af708a2c117a9d1175b473d292c099133953809fd8a39997de168a15c7baae5417f2b1e4dc57639eb7f0080cb51339c2e8616b8d8e7bbccd8846210cc09adadb7d82d1fd647a6e12fb47)
(pk 8 26 0x5b8b34d9abe5a2e1a97f0eeabf2175f74a13c5edfc7c99e6a7d645c1a1b9beebd6a11d4b725a84e7e0e3c8fa519e3150a74df6bcef02eb54d0c8f17f64d7ccc721af26ec5c74352fdb29a26a11ca2aa5d74e2ccc7fb8f3d5091f15c5523944d33951cf1ee26ab323e95d6998e52b4608125d0d4aeb8f094eb0edfcd4b536999ee1e9372594a061f90cdd65b9ee7ef19cfd49bd094a2fdac78a58f8987689a578a66a91cd1d37509c729a8cfabdddf68b94bc1c78129f2a18f954292859e47bd0f745592d177112dbdc247fd8a1d3a94cf6d8fdbfa6e5b1309714a51988f50ca9c8f934d6a07f5a66a96e8d4250b))))
(pk 8 25 0xabd547518ecf2267558c3bf37e8b44b3643c51fb474ababd19e95933f7289bea2ce6f9f247ad67eba8691607747a225db0f345ce1729cf287e912aabf53582eafd9adb06dd95597fc0765453f06fd545cd8476411a2919e8f0aee706ba58ebbfb4da2f32b1c396e0ea387bca8ea9bfb0398d26b72da70f764b75fe4381b94b629d5ff647dc38ff939b03d525891e84b15565eadb26c1cab56750b957fc9bc929c17b25924ea92cea08e1dc2b4e5b6c0eab64ac8967f6d)))))))
(br 112
(br 159
(br 166
(pk 7 23 0x66f5031858a86c0dd7466ebd8309428be8bb19f50e5f0954b4599a42a13d4a1b9c67541984e3389139e88aa555775edd06cdf5b35eab2f253d9a92669f9163f5573abaa297fd8132a656158ec3bd789cf715f8f476b6579ee552fc3f2c9158130371566ff8f22deee85fb3c8310610ad1d9034424576979d61c7b81338d3be6ff2ee8f75b02549354096cfcfdd6e636bc244d457fbeb)
(br 184
(pk 9 25 0x54c7e7391ea1fb6f16df90bacd1ba566313add0ba71ab1bb774a9f5972031d2061cd78dde76a3a895625c8ec2e967709af4874f23a997749a739da1c56fde6b441bbcf92bba14ea44d7747b47823846759d5060954dd7a89ab79d78c096a7d25dd5f1d9d61cfa51bb82afe2979edc8137c257196a5e722ac36375131895612afe34d7690a7ec42bd46eaaeee805ca84f57debc6ec785fba7acb1579d50dc288739b724f8d53a95641ba42e9a40654c4a6a50731d859564c0ba2167aabba128eca0e6814cee9516db74563f2e593ffd2ea97a8aa8fdb6751679d5fc952affbd3ccbfcce50c3635128bfb3c6f9a9ff2bc475ff2b3f7f783fea12891fe2538fa9c8ab576e75e13fda2e146f1060bd40dc5b9c7dedfd6220cd4ec0968d7275dc8eba3188450dcbef7eb9dc8dfbd028b7a6fa5e2fe269a55771096acea85267a856e7bc16772468bf55a319b6ab55ff254484da275a570bae1c9e1f8df5315e5cffa1c8fea2b1abfddc8b3936e89532e604bbaa1c82573260afad69a2e14f7)
(br 214
(pk 8 37 0xaa125a52cc6fd598fa03ea813d15b8331cc95c8846679d63da2a2b3b1f5240b76857ca99e118ad2f622e99806fa4ad228aa26d45184ab1719f4a58f68baa678af84eb3184f6a1e5ba1615b3c447a28a41f6eeebde69cd662bdab85d28a4cf3b77f1f62f1c1be8c5179bea1b84af378ac9caa296faa270b198e70e35e3b5989dd23f647a9afe488c6bef28e8b94729a54c7370667b02a3ef5228bcf50259c3d4c4398e54fa72bf8665996972174dd13c926ad7d28af0cfec63a71e4c6aa956bc762ff0ea77da9788a1893d6bfa672bcab13508acb1d7917663da9c9d3b3ac08c70e6a51fd0cc4f7da554abe599eecd)
(br 94
(pk 7 26 0xdeb745b5ee2afd6603294bed7a1d6ef35c9ffa0dc5cedb8c15130b93dd5fb51ab8de6afc25667ca2d3a0adb0b0f7a99ba173ff150318a84bff775239681b25e6ae16bc3f2bb09654be2216581d27d584fe91e8df39ae4c9030de9d0b026815b9f5c18eeeea26bfbefac04abf9ab6d13050b45e393065a4ee7)
(br 208
(pk 8 28 0x39cab22a9ceccb934b741b13c7b84feb3ac29d6e3543b73a94231df880e88eba36e54dd7d31ecd23cacb33bb24713baa7ebaa735c9c659cf71a42ea4d921b1772f12817e632655d5d63b279c6f3757eaacf906cb951e9ff15389bd341b2fadd7e4bba5cb1bcca3d2514425293817ac244742a69359aac7b744e0a63b12d18caf70c9a742533d77424af5dac4b591175e697b48e19b356e691daa67d15beca9d2a488a93efe44cff0d9fe3d9ffc63b1a61d39957043d47589b8b8dbb5434a4c2ed52fde61d9d6ee8fa0ba1baa3d859667a127717e6ea8c166fb4f3e5d68812d2a25f4aaedd4df3e4dd28f9a5e2521c03ffe93cc1d8baa69a495ff3ff8a1cc6a2dfc9e1d45ec1b4ea2c25aa125ae9514bdfcbcf06e54e5ed7f)
(pk 9 32 0xb313c09adcd2aa97b2f910bf72cd5302cdb3dd0236f893c5fdc6ccd79c89e54b37dd504e2f61345271e3d44ccb2d3c872e24ef5fd92a268a7913bf2194cee7dd4c732afdd444d0cc4f1eab5f98a459cabf955a8c16aaf360d9a194fcca59e4af7ee97b2ce7adb17f0b2ae2a89ca8f75132cd3fe54dfe6e9e544832fe128672d499a5c9111cc3b4a17f79f5efe2ccfff301b8c12d2659d744e32749ac4ef1e0fcafe3fdf7d6af7244b32cfecf275d505a4cb4bfc4c55f5e6b7f0bff58e86c3743b4393ce1ff296fb06c9ceacf2aa5bd67dc4c330142cf2b12e5fa4e1a4b7ae9440cbd54f317f48fd54c731ef35124afc9e79c7389ff6979f67593c4f2a8bc2544fbaa60dc9111cd137fb18fb599f71360dc0a06d7f12249eb66a9489ffb9222398f30b7db7f45e8840d9d7137f9bb148bfb06e7d86cc68a5fefe6aa5ecff53becbf9250e273e97c6f6a89bf931caddd166159aa6652cdf08afe4f3e8bff109e252664e49952ec48b224aabc098afdb15e7ba9cbeafc15f65a2f9ab85af345c2910b24de1184a04df6a7718992ac7d6717fd28bf8e9ffd2e718ce45d))))))
(br 114
(br 109
(pk 8 28 0x3c8e5d4ea41a28b6eaa24f1ec5c9daa8a2f3aebc946cafe13d55c61ff59d6baab4bc5fde40b0309fc56e175a5b53aadd9a2bb896d65542ebac1c7983a2f44c7eeb5502d6cf3fe71fd83b4e51a91bc41b3d423f3aafe142a91b5e26b787ffe75790b3ac5533a1c13a6edeab50b4f55c723b43a3fec339f7c6757dce8deee59117e8b74b51d14a97c8ea838ba9827f09aa294d4ce658677184f5caaa88d5d41c5baa5fbb969ce5d55c6a5709a47ea3f601d93ac746f25dd42d154551d0f533b9468b561bd46072f25cd56827f59d49)
(br 181
(pk 8 35 0xf9a3b8c8135f536962f9916d1c497c95eee275f2f23f051d897c0aca1da5b84a69e47e41adc16a57f7598308d6e871f7a6efdd153bb8d4ee729c1329e5ca78bdc1aba03fd96a3d437144c762d5b12674e23a2721c29af7155d484fd2d7203a067ee23908cb4cb3bb9cd9dfa3d9f21ec363e6c8f9951916d1c2751ffc32c7301b5b70bf7296b755bed1eb26cee728f1055393c3fa92580aff2fee39bec647297b3aca20efb1df095d5af25b34ac46f979dc1173a552f349bd633a4bdd4d5)
(br 97
(pk 6 27 0x32517511dd349efe154d545b96a754dc6817e9bcb60306755a1996ab02bd12d0dbf934af745b11dfee35525a732872f3f4fc59d4627ae4039d)
(br 199
(pk 8 29 0x7988f24a94c9479cb65fe8e12d855d67ef230ceab2d4bcfd3f7f8b18b792c54444b12fe6398450eff320701c28edaf53a1db951f5574b1d2dfc9a8f61d39cb52556978fd6722e7306547626ce9cd56494bd0eff0cebdc7ea6825c5cce1a8f673d5d62ff7efa2bddfc8fcf226aad2f69ec47519a53384517c6799fef2b10eed18fc577da7328f45c61d033abe4115c95319549da5cba8f6de1db8c59faafe495bbec64774231c8855c6efa67a34796cea3a574f6fe4b909e2c3db79c6769bc730e9cc8b694bc7511514e6e3d2c517945ffd5)
(pk 8 26 0x2c451016a4875fc1dea07b15b758169df651323ee5c9c332b4307727b1a980e830b65a1b0eb352aa54ba5ec2ef39d4eedfddf66bac06a25ad5fe02d53e65ebdc11659f6075489e32ae9f2fe43a5fd160353aa6f2193f3a94701c7d3a2c92e248d448ba32a67efd32e37593ade793e4a2d432fb0e8ba3550c9e2dc9eb90ca3c0ecd25e861de714b14d6a4bd4dcefb0ba44250c9c323a070cecdae85fd4d54c06fb0e910bad5720d45fbc72b620d4465027ff18a30b771f8836f1de5e793fc140607139dc32de7ed17d8f6499d106751be75470ba985b5fd721a593a748337f539641c5916f2fd38ae4eea3cf94fcca25140a8e6f1447492fd50e74ee1ba97ae993f7a579c9724fdf9a951306d5673)))))
(br 169
(br 99
(br 167
(pk 7 28 0x3f7ae85aba999dd7f738bf02df40b2b2ba884372c1858bf0427d15cbda29013fb3ec6617ea3b51c9478bce7a537f071f80e830f7091a26bce7631d1c1d3892c639159f4bf8fcd4de3e5292f37a8e772d50cdfc88ee7498fa1652d8c727a97271c20b02608e391f8ad4e6b2aa5ff0dcc8e3907d68fabfbfdf66e5a9de662b2581bec5fa7ad2c9c45c926aa5294aec650ffca55fc670678f)
(br 132
(pk 8 23 0x4b44b5620965c5efb697b1a7331bfe8e3f71b9c57f30624e1992c2598a7d9a4c7e129689dcef4bdde6fd4e6d7ce8c6f3574723a8f21cd6c31a9cd9e8efdd399ea5e3e0edf4298e6db12b85df54f29a48dce6a9308aedfa24ce8447e359ac4b61cf2900fe63915bf7528751f6248c0da3e4c2c4afe7c6478fc86bd830ef98ccb13f2d00c4b6d194cc73050599e0351a751f431960dada353f70894b545bc9984aa18ae79d99eb9ca3b6d796bb8dea33d3b8e4c73812cc3ef3499263a954789)
(pk 9 25 0x24db5451e41b5e76a66a53b9255d50ecc3a7ec3a3c8f31088e19f4b8a946a22fdbc6ead96d1f1de053a25e529fb744a12d2f59a04b3ba6bd0832739487e5c2bf2bb5584ef335eb6f0cb8b10dbcd8cab3f5292ef4bb798fc4a29d2513bba6dd125e4184e7e3e06d137984f4309410a8a211c263a537a9c751e50c3ab7f6288363a89a552ea92f7fb629e4849500ca6842971bc36c53fcc9360c5fd68671eed86fa90e95c6e994d6cfc9741852d24f5153564476fb52b4b055115a261d0775f661fbcbd8fd24b7fe37a8845f841c5dda328eda042a833f6f18b6ccf5390f5d1bc0ce1095afb24a8fde8d78ce12d0c3f9d2ccd74b1675d35e0e6f3d7fd1270b01b273ef3676bc0999619f996a6e6e81b89a664426bc57352d574eee3975296ca3432540856c482b2239a92140a5425435296dafd2c5b528e85af932475e945bcdb21e5d2697aae534831e8fa49cb3cc973a8fe7)))
(br 109
(pk 8 26 0x6f69ee0d1505aa5774f28b45b71f2f4fb7f8c4f78676d9e515c68b4e844ee391ef4e0edb5425dd4bf4b20d44b2bbab74b9ef4a8fd572e41a4bce9cfb633c87ca7a2129796ffe5a67ac8b70cd1e5b14d3d89a5b6d3d3cd5992798387d96de06dbf8fd2aab4bf0659111bcb556128995d97aecd3c24c2a65969f9297eb836d844f735ec1976f33ca5c3eab4ceee021a2e583e5755c7ec84f7bedf259d2e8c18bd5d8f7960fd120c3f51db36c1cbb8b798f4f73ba779c770a2f9a90e87d1e4915ca2efce7a19e625a7b86a5a972fe1d55c2da7b06edfc1b79bf5c6113ded204d94c51de5f470de6fdbb9d14f987)
(pk 9 26 0xde5a932f797bf7b6d39a2a1eceee117f47a5db63df4effa339645d09ae967f874e5c54936d177605becc40bba2a09dc8d39a05fb6d6fab1dd8e6378df775ff3a2cd5240c562cb69da39a581546168b51c8fbba1f1237bd2ccc7369ea91caf755cde9d43adc157762914f3ab3792c2429bd7b996bb58aadb93e8aed3c16875981746932d0487c937afd1c80da7ac45755bccb566a3a38440b774bc6f6399ee23c73a594b085674dee584a89e96ec883255d6bb4e613d75fb9241f9fbb3528172f0e5522fe7b8b0cc0dd9192c8070bb319127f7ff0d7adf6dd0f6956ea7710555866eb1d1baff595bc9350e97f252ab9baa137d4ee0c16b7057f9e98e6d2cb5c71437ddd2d459d2c8c8f83e1d053dfe9ccf70289dfea9499563a1f259f8927c9472d039e62c4ee312f4788e482fcc73b31ec876a0b32cfb10abe5dc8b1f22f84c96f2dc14b5c6aeb8924168b55dcb4e9f2f435a39eeb251c0dfd8f9277196a4d2f6319e82eba3e66769e28e1be1048c5c6118b0f8831382d2f7df2cb3775937a768c9d147a14998ca722e397e8d7727764c082cde639a1cf92d259cb4bd461109d6ac9a9ee9618c1fa18f20e4947d1c8b9d07c491695af59379ed1e7)))
(br 109
(br 179
(pk 8 33 0x12aaea5f4f13dfa65b96ea899f287647ad4e1693d136bd335399ec6575da2ff472a9d8bfaf87b13c51be5e19b3489d28fd51c76aabfa5f88794934bf301b89baa289a2a5edbff0f2bf81c27cb9c94651ea273dc8755e71554e0ff62283d4849ff17f27b9edc12fd72a65a5ebfbee3c13c7ebf9a42491b6dc65afb4573a5e87511d80c27d55dd6966303addfea95b25e719e546042f79bc8730d86eade725ea45be5355fa7a3f019fe7b87bf50fbfec3f138f3ce7c97ff30eca24e12ff32d4e3d5b19c7c8a1fa48f6c93cbcc72d241c27bfcdd69ea3a1c0ebba7c9ddd4d28afe8eb5fc0e9747addfe4e45a97db4bab)
(pk 9 28 0x3797cf4b95fc72315db8cb514165f5127826a9561c3d818f751da5afe4f0b0cedb66a3c8348e9b80c76ba6acbed2e5a60d547bf51776ab4b35f1543b347c9ba943f6e550f838971db3444751378f67689ae0d5fa1c7ea47cbca5ee7097590e97b9cf660c5ff8cf5c6ab4b1e5b747389f8be32e5edb71b72dea497b19a7a8ea9307442ff462ff55065d906439ff525f370d2f23397250cd2b7714baba5b5dd696a95b132a9d5bc6f8a6493d2a874b86717f64a7433b0aa6e6309eb40ea95bd590e57aca298d440e0b135134dccb6d913bb7109dc555c297caaa4f297ff249affb2dab923cbd16249ca268f0f79c9392fa92263dd066bcbf2a6dc3de2a17fcb2a78aac3dc74fb0e93c0713d1e270eb5f3a3d9f23ec7cbb3900cf72d97d1e1d1edaf0f7c533a2cf928e8a2a27d928f9da59c43e7caaf4707edeb713d44c67cabad7a265b4789c7b03a8e1624c5a7))
(br 179
(br 99
(pk 9 31 0x146a382d2e2b439dcbf33538492bbf43df6dce19d37223b832d51528c75203f5a263fdf428630775bf5ffaf2d8aa0ea2a544cb65f64bac067dd2ced1d9d64f2ee98e3c758e35b7292e49ea251ea9bc27859919997c06073ba2676afe02d1c7ea32887b85076db4b7e9da4e14b27b9d0544b44c0e271ee248182b4b649c848d696dfa6f2214b9ba5357ba88488f70f76fed2c0cd2c7bf38aa2d0d8ed0fbfb9d4e83121fb0f773cbc557ebecdfbf83633a4c1eefb8527e3e14763454766e93c568713a9c0dbb40e2fefa3ebbbec3183a484f372da8b354a0ec9fd6a90af3294f374ee82a19a8bed54c6696c90f7a97da5e2b972abe4a713c38922a25b2d1da1cc65781c275e4bbedb108975a3dfac7d1309c0e9718f9d9a7692e925b7d87ce6ba2557f03bfc03938fb5d2ba4f17f3ba30ecb5ceffaf62bb578c07c907632718393bbe7a1ddddab8169caeb9ff427d2c13d7f053900ca5d48c1badc189edc968673866e9251ca2bf82aba898481d774159d9392f332f92e647d44d471d98e6c943bb407a73ff4b25ce5ca47e86cb92ce1dbd6489c4f1caeeed8332e19175d7f60489f4edeb8fb3)
(pk 8 31 0xdf22bc9e1ec295d25992f4835db967cb8cb35caee9464e639afe2feb5132ff5b6c3354b3448c8a8bfe4aa4ed46259bc1c3d82e942e49e259141ffc7f96faedc1ed722580f880ecd51992b67203a8d242713cb55d2d8f6a33dcbba6449fb0f71f26e24a5e5476b70500f0561c4b01ddce24f25e4c4bfe9925f4b2563c0ab612c270b9204e76152aa516d8d6e11bed2efd5747b696e35205d78d2d724381b971da8ea90940aecf354dc92c6fc93b955e87ba4cfc0efb0b604f3e66972f1fe7))
(br 204
(pk 7 29 0x270e51ec65c82c561cc3b5e9bf3b244b553b4af319ca04a5b2981ba18c70e9b877fe43bebf78dd8f6fe790174e5af05f56533d33cfa442fe56697b08a3d5d296ff972fa2bec7b27aa449322df1387ad13)
(br 175
(pk 6 25 0x21ea848e9065a0a3f595b2a5726ce0747a94ee20f25fa1f197981d55d6e8e7907f4b1736649)
(br 104
(pk 9 34 0x35eb6d7d1d3cb9439797ca58fc5bf317ea3b8357e43a8e5653e68c99a9b8ecbe2e75e9775296143ef1251d9b6e3e508adea286e8c8faa4be8a7c8664382add6c5b9794fb697b4dc4f6312e3ff68bc53aa4b90ce96278f6ab2e7a12e16d8fd44768759a2d7497192e53a2b1ed14a2f4557eb7510cc149c5b4a0fa8e92755483eb6a53c8f6e155599149ca9cd7e9e7af19071e63f0afb03adc4f52e48920a3a07a3a976e9697c331ee553dad9e45bcd0b47d8c936de483b1785b1dfb0fd26659e5664185d3672da538547649e5144f6da2f0ea5c761464ae9383b2707249c866d39e431d7a74a5852fa2f574762b1edf66bccb138389e32038ac4ee1b7028e866299a92b3126962a03aa55b3916c2c785c8fc0e5aa23ba9478744e16ad94722ed7a1dbf9e47e2d8ffec0e0ac9391c6b61d6fe8f2d51a1a6f13)
(pk 8 28 0x52f09c84fc90ae86708f8df5784f630a5279be72240e9c84a8a95431589efa64d2a266f9f57f19263390ba3a52e9613e86eb2bcbf17f6f04fd7af8f70acbfa961c2b0d868b9ccb856d78ff98a1c3c54d1706d0ff61f8c6aa73560913d927aab0b3cc171e13c3ef3de9c8715b5ffe649928a54ed2d0ea2cd1f1ee143b0fddd21dfaa3a9c64bea9dfa768ec56dd21eacbeff52bec3b521c87ffeab07)))))))))
(br 166
(br 159
(br 191
(pk 2 2 0xcb9277)
(br 189
(pk 6 25 0x1d4cb162b96a5ee5aeeb1d441fb786d179be22efdd4320cd2356f509ee355f32f2cea1ae763923dddc5cc777128bf053e51505c7fe196dce5ab9)
(br 198
(pk 8 25 0x1c8c7b9b3bf701a1dfabba2689c2f6fde028a5fe19c1a658aec31bc6b367691dbf77fa2932c65868250695cee619ee76aa887095460d067bba199062514bfdfa1fbb99386026184ae7287b9a5099b39969d3062bbfc7ec301bf71c3dc3dc443fe8bc6720c572e5863f793a9d425067ff3d13d532d86037e8fcf37606cab9f9e7ec036ee75129e96c76199e4fde246acd50d95af0bda132db8b76a80dfac31fad)
(pk 9 33 0x45baa1d47d58e5fc12f22b9a481093bad06d5668efc6c30dd54cb526279c0dfe46309669686c0dfd8f413d7cccaeac35c827f4f3d3c6edd82bd5069e5766979bed86a9a5ee77108d6e251a8d604cbd50dd533eb8b356e7e3197f61b288e64425b091714cd762abefaa2abb2dc380dd565094beeeadc81a2339c463e72da8a2a5f3ebad9a66ddd6f90eca678489f4dd509e95f84a777980cf56e11b57169e797e8fd533dc253c7bf59f4d401b721f28bfb76a9d74f61945bee2cd73aa6fd1fa4897d51e59554671fb37fccd39c6fcbc7e3dd44b72993fe1ff55db2c1ce6f6eb964a5466361a1f4f5da74ca3dd3366abf438133f13bd6f219d8e2505cbb5c8bf19a25fb2d214b2412b52fe7a493de096a65f3b4f35c9f5cfd46f8a80d896ae2e352e546ab8f67696aecf425097c93a1d909893ac6e89794e808c260112b754dfc34132f618de7e16d6835863f047cd798b6b919e79e75d954f27baa6067ab8b85))))
(br 169
(br 132
(pk 8 28 0x1b6833b7a8433a8675320d117758184a6f4ea84ea766a4b24729c4a3b5b9be63c5c756a15620cef23a9c81d4375a2aa10504ad526493ca778c491124d86ea12a75e9d5dc2b197e836fb0cdaf091c815a8ec2504b0e9d24f386a7d538adc463395082ffa850ac67f718fd7f52653c083387894e8d45b3b24b8f38a1b18cb9ddc25b9f17284d44a7193825b7a3812f2cf26a1d8afa9dffc58d3b5eff62e6ae5a841a756f13b1d3a7ae75bd18397f8668a8ac967737b96d7a8c92b14ed924c1ec97e67a0728e656e6f51a1c92d7a75665d2f)
(pk 9 37 0x645149be83d69c5a3340a2a3b25becb6751df1d3a8169e1d9762deac70e78e8e9b9041e9bfd92ca98b6bf9c54d1c4a096388839e72d790ec64fc0b7abf4729b9d609969de71fbfdd61297f25a2f1720459da7f1bf4d17ab9217584684492df7c0f39d07ab8c2575b50c8d4248231d48e4926a03c1550c6332e245aedfac73ccbf3d1c7745fd851cb497cf8b84bb275e31ff2d863f7739d86825e9d51632797fbac4e971dfec065ae3618fc1a9d3d55d668c39354ddd6c31f84ab25fdaf7de960974e2717e32974083424eede0afec92455a9bdd6122fd2f0e199783b84f5874b9ba7a12a8f24b2a71ec25fe8e5461296a8ef90134761997fbad050e7c8d2c4bf60978cb6338a77c9d7ed928750993027d97e3259d2eee8643b0d03a0a5ce16a870917ee3648670cb7a8cf94bc13774a3894b6eb7f97fb70abf5a7414cda584502efb96e351b2984aa125dbd6e8764db4a939c1eeb5106a6e6318da96d866f18a9c962fc220fbdae49467e7c9d7af5dd5b53a9785))
(br 179
(br 109
(pk 9 30 0x7392d4483d3f4b4ba665ff334b05d68b5dc063cd6f51456b8d2116da4cad2e5e3b8ceffa38d2f295ef465a20f2bdfe9780e8c0dbc92f69679bb067bba35baadd46de50891848c0401a396c72eab5149d65b19c2452f73b7494f26bfc99848dba1c8a9a5d1e08b4a276e7378c42afd46bb4bc9c9796cb83395eaea1cee635181b270cd2e69fcefe4d69783312ffcb540db297651dacf259d0eaad7a8f9fec1da080b9d4e65bf97db2bcd775761a28fe6b737983439cf4e57aed54f219dd4078b8eac5f2b9cf93ce180ce27a846b761b8c19e1d8b9233d5198bae4438ce57bc834aaa39ba48d4ec37551b962581d941ef35d938c5e8fce53aacbca3cb80ceaf51d8ba5cdd79ff3dc11b7f539bc2450e053cee63139bc90b8b8e1b805feeb2bc3b86c6761a5cf4f92af53175b29ff916da4a3aad19a5bf4deeac35a62e1a5dcbc4119bac4e3865f38674bc699725e1dfcba849f392438f751a66fb15fcb3177cbba598bd387b95f7d4579978e1c846e353a5ef93b9697f3f)
(br 127
(pk 6 14 0xb4d697b5e792e41b7d92e79aa12c7f8b94e338d34ec3d2a8945465f697a9de63f7ef5d2cc97d836e30cf86c7)
(br 115
(pk 8 23 0x1e00434575ee933d72cf716d129cc9dc5bfac90acde690919065ad69dc130275e497f3f1c6268e3ad6e2e0cf5bb0f70027bf5c71d4fbcf56ea385ec8d5d83d929b867fb085401a21354873738ba4fcdad09969e6de5cb8cf377552a4b537bb2eff4f337305fa51ea4ee46a8f51d42bd31c01359ea6731732077ef9aecee1dc3a6fcb02a04fd7a773f335950e5b1f80e61e24fcc333d24e096aa448fb7582a0b93ce0cec7019ac126412a3c62d6f31fed925ca423f7a8676497277385acde753dcfb0d348d36ecf4eaca24f9c3)
(pk 9 42 0xe733c097903cf2d9eeeabcf523dd149dae143706c063248f1ce58508c772d8103eae2d26d1c11bd68e76b70487babc38b6c77596b2e96ff39cb595062d85beaca02b398e2d3cbac4d18b4f32669024f2d8e99ddd7669ae1697ceff1daddd603fd04841127e88c1577474b8f639e75b8261d46696b01b15c8349bcf28ed76977d96ec4093dcbbaa33820d4527d47b893eac6bdd021f6a42995dc49d7ec6419caf0f2aad4b846b77fbd0f6a36f0040f19c235bb4b7f25fc57379a526ff7db1d0e5bc604d1be41bc48ecb388e6029b97f367246759304a4de8aee265a297e9d6f2fe4d2fb35867c91473cf516dd6cd70b2bce8c82ca9307baff4b4d6972bd6eff439a5767a59c5719719f2abbec2e3cc496a8d763dcf5c6aaeb7dbf934ae40ce25fc9a42f6a751b8dfa1a0f6ae6f1bcf4d9cb6ab1c41cc5773f5048ce51f8c2f6fb7f26915449ef2f34b79aae0d0cf86009fb17))))
(br 184
(br 109
(pk 8 23 0x34b1c9f21cd50ccc90729cf65511897b740fab042fa474cced50847a592fd7b79feee6fe830e08cbe875fc106869d43708666308b5f5211cce53303b3537e71af119a5d3bfc3373aa4be1a7d128f555f0e1c34c38472f1ff5078f66b34d696b211a8cc9390af54abce1ccbcaabe1c9a6a660f08d434704a9cf4be6ea8e394bc67820ae68bd1d33e45ce8a40e122559789657b0dfc947cc9a1fa1d5433b4b51f17ca3feadb8ab8b97cdffa9ac2317df0e7ef197200c40af58721cfd8b8489bad79d69f281ed7cdc0397872a10e4ee8e1fb0c4b5551d37510cffe7b8bed797f97)
(br 102
(pk 6 33 0x88446a80365866519c17638acee2439637eaecf42f62bb9fabf789a499ebfcd9ca689abdd8e2b80d86b27b824fdc6d3cf94ea9caa5358e2bbf789b4708d2e55bbab77f269)
(br 104
(pk 8 25 0x38d523df558651ddc76084d9c45f9ad3ce88ef7643b4b9b85fca57668c7a92b29c721721e74a39dd724521f7f9e487b8053b80895115c569d66e57a09b23f62e374a701ba5c83ea37e1ca74095214d67b8a27287dc87653d4baa894f5d4297ed1cebcb07b9c8ac1c3966d502350d3bf476053d8a2f562a1916f9accf0efaa8ea2e66b0c1c1a6e538733eaae76b348d709bdb950ceb0e3d8fcb21514d38396682f99e83f979415c3ce92c2bb8edc074dd6efd591f968ae26a9d86c5d2faf)
(pk 8 29 0x2a9546749bcd8b8fbcc8afe3df76ca66b0a1c8fe04ed1dbfc93a96e9dc6fe725fde6c62b09192d8b98c1b3e5626f97c173bd38c74412d54ef64ed378fa7751378ae130cec5e0857870298bd5c703921eae24dfeec9657826a8330a189f97d154dc1e4df5e1d81cc122ba90973a12ddcc7ff26eb93d3dc2da261c130433b172ff5d029e972c91ce1988e7712c65219ad0f3392af0e0a4b5b5925f6bcf36bd46c92128bb9e6de095c8574ef046754f3534f38a4a395c0a7992115c1f05876221d686c5a873ba74bf9216697daf0961483926f3f0831225a9de6768e514bfc12766f8ad0e2baee97d3aaa7719c3b0ce0919a8e5f6bc1b05c93aa0f3d3ba74935c9ee17e3b05d7756d06c90a8e7c83d149b3a6e4188d1c8ce6b378ae9d2e4b5927758abc12cff17ca97))))
(br 102
(pk 5 18 0x2a42e6f7fac8ac5f8272a04f945a7509bf9348d3774ee323f)
(br 94
(pk 7 30 0x15f17297647bb2f545804c5d854d22b32c08936eb17187b828ad667465c98f386113170b9ceb4e75c8c5faddd1bc7b9a6da0f712a4d774f224a9d2c0a7be45b4de2533d6526a9234246fbba2b40844f9054e97346095dc2599)
(pk 9 30 0x24b5eff657f241a84f72f9d79659cbb2b87bb481bfb22f4b5b9f279d1879d1de516ca8702f460a07394ed2fbed9a975183d7747ead7f398bb9c24175b59a977fa2c156e7ca0526a36f3ecee9d7f28b008edd42406b6867c71ba79bba033f5653e44a12775b40293b21cf8b9476595fbd2e790084894cb6d28cf73ba04145f9f386b10f773aaeff37acaee9f2390540bab1d27c632a2e8e645dd34e2eb68680376dcbd56e0a127ca4d02a22fc25f9ea45693078676456d24adc720b4762e9d193cad168053f28efcd2fd47bb8dfe3d9bdf607b19f31ca44bf74266f09729befb07865149c79afb37d167512c71384a72657998c230f7b20d07d48eec5f89c483971fb86827aa5cfa128f787e704ff20f707f38eebec234dcaf038f60afe42493e27587759290186706b177fdd9d48315ccb0cec737883d5c2633a93d11eeab929317934bbfdfcaed774064870c33f9c12e2ee375aeebfedcd2657c92c11b472f924d2c4be687379e5f6d7a74b7696110d035a4f951bfc6f094f7097c684c3ddce93bb1beee9f7fc869a3bb98badeda0379ec8cb6d5dd426122fc7b8adfe9305eab9)))))))
(br 100
(br 184
(br 159
(pk 8 29 0x644e7a92f6bbb26ab052ee8e4899d8cd940b2f02fef3a97f00b29bb2a1df3b39e706c391d9ee08dd63cea75011292f375447bb6eba26f39a7416418f775b1e1cbba93fe439b72978956d3547ef3018bf9f4ab46871bfc4af17fa54e8acd78471e1f68fa9c45fc463db53ab89f4d4c6b39afe702dce251d6a957e27604b56d79c9370ff0edca345ee2ea20560526534c651b8b4d7ef61a1c3337c6e9c83679d5adcf30a6dbab0d271e33c39639793f24752ff926e66ec751a99399957747a6ee4baa6740a6ede41b1d456e06f6c7b9927233806ce556639addc4b93784fc89eaf7c93734a7773a8a755335ba8f7fd)
(br 169
(pk 8 36 0x3ccf4d82d7bad3a8a41dd2d45760b06d5720e8e89804ea8aa26fd3ddc9d70c455a8cc723f2d6bf9c9cde9ab7538287e63ca2e523a8ed9107ae49d43525a2c8ae49dcb4065fc22e375f98fe042068e1f90ba4192149a960acb262986a575228668a4884e7419378f17e1f983099925941eb7748f5159db28f4659739ecbba64d9979150978697b1d15bc0079c327aac84bce1f792d62d2c06a371f9969a4838251c28fc5a7b15b6d7aeebacde9781eae85a94c6dd03b6514c7f324297bab6d47ab02cc73053b84aa385fdbd467bb692f30f24b356a398dd46702a26a33dc19cb72596f924194fce75a240baa84f728894e7a372c538f703bf684763e4bf355880cf4e777147ce1673b1d1aab4dc778a739be251df7202e87ad9347a9)
(br 109
(pk 8 25 0x17f0b2e7244bf270c1d7c946761efcb1f2622fed61eeda17f97adadb55e965f1bc6721c40ad2a3cb6a8bf84f697c68e3e52f5551da5db8a2318ba3a1e34b1efab38feafe873e4eeb76a229be63e2a53744b378f705aa96b288ba74d5920dd081dabbba510ce978bf9c8bfd537594398f3b97cd47bf52ad47a93cc279cd38bf8394737dd50ec908c1b0dfd5b66979219c5365ea3bf79d4a6890d17ef61a76ae2737bdfcbf79be1f934a8d0620c37948fc728e5dd6b8a378ba31cb5446526b06cd34747a5e41d51a5d1c11fd2d4ea88fd0e9cc1b16d561b2483e71a4eb39d9229beb2a97ea8d9254f39cb34da391f549bd2836f930ce59a41b45d1cc7ea348ce426f4d0ce021d06751c7e791c1)
(br 177
(pk 6 26 0x8347f354a1c8f0f20e1836fd208383ab97231f80fb67983f279c83c4a9bf219c834a0e9c87e7ba5e6355bac4f)
(br 99
(pk 9 32 0x3b2795e4421fb3c0bd2cd591a509f14aee94a4b09f0a4375af279ebac566536a31911c45cecc7335edf35ebe31d5a1d7f0cd8ea92731bb52a71ca88528eabf33f44fc302a9f9c5483de61473941d09f9142931cd0e13d8cdf759bd6555c8cc2ac72425f52aa4334de540a0597ed9af1cdb45fcdd05a9c1e0b1e071a5937199ea14b51bb14adadb4bc69691a8d51a6c783c8ad295594cec950d8bfd937c28fe6439e4b75547edb2acbc45d5b6993654a722a8ba1d0fc8fd6d18ac8e71c375be2b3b58e8a87e537a72951e1f93b4df0b1ba174173583d775bc1ab76a8ef44a3b66f2e54e0baee8ec3b8a82ee3a957c15bb4aa763f0ec2d2f34b5555c162b0471f8ef28ed6f07ac937a7f4d2a97ced79994774e02fccca909bf4720c7e3bb1e5e4bf6c6f5c91535c903e96a4aa0d972b69f4df53890edb24730f041c8f4bcaa73585d63b6d2f820564d97eaaceea38ce51cf7)
(pk 8 35 0xb0c7dee2a33247b9caba9cd8e0b9dcb906e8f7a3a1496a8cd4a353e44ed2f8eea5153a873dc3dc68b6dac972c71f85058337ca8d3aa779b0c0f35258eda59ec0b1e53cabf54a0288a1cb417696b22598dc6a733ce4630703be629bfadc98555419a8e0b9e9bf39b8cee49ae50ea928f92a320c6e8083684cf35a37c01aae35182cb972c90a2f2fd28fd6470ad1c9dd2c7eb28749e39e65370c51d03529d61ac926d6c906c9626f923fdb82648758ef312d4e4e67667a75fad2c7b8774727f3992c754d59065e04f97a95ba17b3ba8a1cbea35fc0aa26dc1bbab6867))))))
(br 178
(pk 9 34 0x92121a38f37e5ab0c7e25e38d7ca4e532aa51ee528ccaaa68e415b65fd130485ab0d923f53562bdc1b7f241a26690bd8885057f10730fecc0998ef203739e83986be7762feab5d2267b87b197296d8ba1271e8651d52320a44fd356d6dd11ae52a877491e71f9c67f9947e239094af55972fdebbac36489628e8ec7a739f8db66d924f71a851241363155b6871d866a1a9441ba8a7aeebca4099b78e5fd6d4944c3dc2f5812cca8e00d0c447ea7ebb9eb9e664a444740b8906fe5faf212f8c327e73fef0978619b269379cef94e8174629aa36612cf679d583d92d47eb38c35f325c528e576951337ac8f6691fb0e13000b1d1cca886301259ee31cab85d1dd56472d797f1ee2538c7c9e7fa0d9e79c11a7591ee7a6f26645ec733524612bbea2770262b28f4337acca5eb53ac9f3d47e5fd86ab43a48f30b09666ee8644b05d951ea4adbb629a8a98e6875b8bf4551c3361b9c3da945d31e498e50a8e0f15a2669174deb3455b5b706a663aec73b0e0a9594725fc64af0ce738f)
(br 84
(pk 0 0 0x0)
(br 214
(pk 8 31 0x41e7c9d79e544ea4b51aac7b9252f20f10cedb51d5353374be075c43c54f896f9ac97cf26ea269792566bbadb0ce2ba7209370685d7144e94d697b6c33a5554dd8a095ce1f924a286755a2f4aafc8dd0d3914bd69573b5e33017534aa968617e8aaa8ad432fa2b5fc271279c55e4bf2833afe110e4b2a96e60ed7f5cd9144dc5c914528aa44be3ef6d95e3ddcea9aa472490cd4acad4a541324e697b63)
(br 196
(br 188
(pk 4 8 0x6ff738f27ae7137ee8707aa54e49)
(pk 9 30 0x12fb33f278080c52ea795ef733da55133e836fde45cc7924be2a8acada06d551c258ce5ce3c51daf1afe23ee6871ee8a63a980099f732af2a5cd8c33896a3b843b05aa67712da58f6a3b54797d45657f451677354eddc74a0f27f739d2e60af6a8f6e813511db5eb72885a74be25f56e64ad92e7535fc3cdcd8ce26aaba1cbed7add447baca2d2895912e6898d25fc1b4eb228a95e2500871d4d57379732aa2aa5fd8c6333ca98cd2f6e2d7a74d2bdc621452b36477f2a6166fea9809e0dd0e8fa514aa9ebd0e5f3f1a628e80152dcc5ddb9c4c5fc48a1c096540f72adfc254edcc41d1a5ebf895b9f08252fe010266389e484fa3944ee0334d2e5a5bf4250ae8e87eab20e9ee44e2825a99398776c0ed1f8c9552967731a448973898d42834be87511ee7e44cd23d8ce2217f084c1805133c87e353dae68fba691382a87097dce3cf2d0730fc8a23fef23d73a98a9c78e9bf8fcb402f3ab25ecf711f73b723e89e78e19486a213241488554be877105d4859867474bd776a619db68a5c97c5fea910848adcd5244ad4cfaa2b317e89a2a279a4be3f43a2910b8d386302ca3d4c12d9e2e16bc5f9538a5c89e8f1d550ce1226fe634bd370cec93741614925ab7350f))
(pk 8 35 0x49d2d4c766ea28a39051e48b371f9921a47d2b7f23e54b2e71749ba9a54cb515bce75c913b6c119129f9cee95ea0b0884a11ac4d26b2e54673d1d163d2f8215bcaa5af0cd4add137a50cdbfb1854fcc12f547a2adcb91d06a88767e97969ba0a7b839a72783a0b2a714c63109ac1a97866ab13d7756524820b008ecdd5296aac12a4b7f15b5e0aa90cc4f318ce2d4bc33aa14a3a954dc1b5355aa89e1ee8f4bd92578671582aa5ceaaab52f123d2a2b2e4760d44daf550ce5f43f518d24e76ed0c6312cdd5b8672d29cb79cc82e98c1a0b13dbf8c96972a3a269b92554dd05e132219f293779a883dcad59a41a89b5))))))
(br 178
(br 94
(br 90
(pk 6 18 0x116355b5d65b4cae1c93b57a26e34581360eee88ad2f25dcbbb765b788eed60b9933aa51890603db5b4c19ac174e96d89a95e6a75df532504bfae4a9f38f751)
(br 121
(pk 7 27 0xbf8c889eac11d454ac5c25d170cc566f823a6605d5f51ee815084f4e258ec91d8e6875b87704ff417da735dde3a996e72b12e41409412fdd3b6d246be9f2837afe2b1ee0a7b5ba8b28e5fee15b)
(br 127
(pk 7 20 0xb052ac968984a876a558bda2d3adb04b0469667a9169cc5d141331dd7ecd7d92042584ac5eacc5e7425f2dd425992dd86ea33b6b171d4c5cac98b895247f8551add658b8c87b5ff28a3128f6876965cb6cf935ba97f415b)
(br 167
(pk 5 16 0x2298e68155aff5351b6d23ac492ca31cdd5a9979c6a2328c2e70dbb4b)
(br 132
(pk 6 31 0x2a6db07ac4f34ee37ea6699c8351a28930e113d08dc47b0976e63984f0236da85458b727e76bc7525d93f56c0b560b97277)
(pk 9 29 0x357535e0f7df3a93a754e16394d7fd27484704e7a6c1e92d910fd9532feff2bf8c6f6494765b68a46b89aea459e9457153ba953e321d4edb71b4b7583151aae4f4a9d586ad2d5369eeb55846d7fd9ac83fe54d7f5b80bf48a93b352a5bdc2d79adf9106eeb026ff3ef1727516765fea7d47b153e908857f668ed237faa74b3a55e549ebec4f56276a6a32a67b08caf55c762ffaf43e4857d1f11068dac66b7aa76e16317b2226fb0ce0f4ed8af139d3538a5f95933629d44ebfbe44a5931c7766c5386c99ba0e60fcd4cea123c7779cccd1dcf98afd5ba8f6d5d2ffd27a759d4909ce422e4c4cd545fea7549d52728d553594ea1c3b82c5dcb71924c7a72e4c7340f38292a2fe7c8a2876b0629385bc0b5b5bb34a313158d722359f78bfd59d69531cc7de899f35317f3a41f0694331156dc155fd89da212e2e593bb245f866fb7e9f43fea66a1707a812c575390150e9982efb07b55131cd6e2b71538ec19e2ea9f396e6b2dc8a76c89034e312d857f915e243fd807d5fa12d4811828f9a75b93a2f7596df632d7f71ca32b170a6f44cf783c09a2a358ab2777482dc52aa57d8aca9825fd5309479d973abf41056545159d21e8753be4f64b))))))
(br 70
(pk 8 34 0xaeb29a9ac1b2daa586394118b24227c89654926ca8e7712b8c19b228f41794907ec7189402dfc1edf364d4bf3159b8e4ed58c70da74284e72453cfed2491cd5c2647ff9a2a3d7f2ca7724a45f659caf4e9ff8f47d274d88f71ff56f409676ec12fa4ee0f43b4b3d06d3ae35b594bfb24c1b7f57556b1aa207a4253e4d6c351b25c2a758953095bd4755cf5947baaadabb8b07b65357e9ac4a9d64ac516aa1171ddd0fbe9411cacb7f2fe3ef009e866ca8b5dd5b593871314513a38f665aac2e95ea566a9d453d74d37bcd878baba25194ea2d65bfac4bf836777d8aee364bc85ffa41504d9d95547de791eeb144d72b3)
(br 82
(br 90
(pk 3 3 0x71b9dd753)
(br 114
(pk 9 24 0xa309d7f7502df704ea2251a48bfae41751ca3c52ddac26be451c3b5a9a8da5f507b8adc92de113e46f6b7f23d9f6b9e580be589c7b3e674b271d4e2c7202ffd436bd911910785a3ea654ec8664556dd645504f654f11538a89fec6a59a907b4b5f22bfd1551d62a349007358d4cb1827ca07abb9458ee20ba2a7593ce668bf15af1d9063bffa5d6e755b04bf6e2418f3ac1323f84a9d9384d57f1cfe943036d48fa9bac418a959158acd39d04065ca2c4eb21d9f4de03a9d4845dbf9a91cccd084e747a0c1dd4ffce7e254d04d57f0ed1e1ec256a1ed8be459a16153a1a5d9b52822ff5d058267384e6f05851ac54796f84bf22680cd48321cf6eb2e5c5bfaba1f966fd914e496144ae03a3b7f1cb0c7b1afe857a32a764925fce16f6967541adca9c58ee1725ec4a69e4aece99)
(pk 9 37 0xd595af05acb8aa44a0ec2df6c71eee27f993858c270dbac4912aa412d1ea66382654e3ca9350a3598e27259eca9753ed626f27c9096b63a927a8c4235bb8e389d57246111ac0835a99f54eeeb608c1ed635ccee32ce8b2e48b3b3961718e4f769d2a683107940f409236554993f78479396482d1c27c33d1aa9d0e354b852676e06f7218ea64e6e41b273e38254cafe089e3cc71ed2a8fcd28e52091f532ba60ccb57ee34421286319d9584e7d53a89f26399acb6b747f09537eba9c8d52ea219a0b341594d6e11af5325589d724b2a615ea59acad78e464b92489ecf3833c7ba19f51e325b4ad4dd6495fcc714433b999a08c676506e638ba65cde737b0ce7c93addd45aec82065fcea92b10cb2db482b93c844a924849015198ff68ad449b205bec0cb96bcbf9ce45d2cf6ca794b9cf71a9c89717)))
(br 108
(pk 0 0 0x0)
(br 90
(pk 4 8 0x2dac35dd06d3ac9a98f7db)
(br 58
(pk 7 27 0xefa6c804642249c32feca6a8f5282eb11962bb59d35576a39067a8b5b47b9647e82fa523aa4968b28d1ca2f4a38b9473dc92117248ae111ee12b5e7aeedfc6bb6947ca1ee12b5638ef54676d9262f77432c0dd1cc6eb13a547b533a69c83a59b96ce51c7129135fd620095c6be320d7752e0a8164b0de4b9)
(br 127
(pk 3 2 0x1f6676c0179)
(br 121
(pk 5 13 0x54c4a938b94b44cbf825822481b9b70989cc7174a995d620f)
(br 113
(pk 0 0 0x0)
(br 115
(pk 8 31 0xdba98c7a9994eac8e47b75bfd866b7525d2aa1a266b61939b66b751280406658f7153a903f2154a055be904ae927025e74527a0f19bac06dd2d4e7e33673d07c1123d4983899ceea8320aa6dc8f09788fdbf21f9455b82b898dd63dca92b808a9e33ab5ff1a9048d592a4ef9dfe4a5169d2b113e7084418f2bf3b3f4f67f95cc8d48fbca9b520d51059643c7f384e41658ccbf254c88ff654cd4f7db3ab8c7b96d65fe0f392dc0f6a19991ff322ce74edaa547574de89bec8bc31c8f73a4c9acea75eb6a5b1f27b36c7b80819b6739c8c8f6a507e5392227619963dc83bba25c8cb5fc0dfe6aea3145b7f4aaf75d342f6c3514f00fca4eba5066c1945d2cb04fc945cbb4182144c69fd576e704fca29e80ba239766527292fe0db29723df17)
(br 107
(pk 0 0 0x0)
(br 97
(pk 7 23 0x77491e08a5a4aa83dc3d2bba23ef6fe553b36ce46594bf8c7ea6b44db6d2d5594bfe2e7506c76174c6ca27e71d554f4c73794a74d9dfae5a068b17790557e14fa983d7745023ef6fe3b3a56dfa7a9d01b297f70a54d9c15137cac417)
(pk 9 29 0xcc77cc572c12b5bb85fddf4b29c253e4441711b62091c577a383fa49cc0dc63b6d620f77fd092e3e91ec0860b4b07bfcbfc2631fa436e11dcdf462860fa2655728f171432d91ac35dd11536f0a9b544d1e3b69e469ac2fa419d7b2ed7f7e924722530d0637ce98f57ea09728a38b9bcf731cc5c720da8d14efb6f4450941ee2ae9be392fe0bd29d696dfd13709e98e838ba5483aa1044a7a3df6c14de5fd6232e9558b0c715c2cbfbf4cf05c724945837fa688e55345ba809d27b317e2771068a5fd74d514f36715d09b78941ab174589608e47b7089ce91ecaf6feaea2f0ba4970afeba68b386c574a82ac5c754824945514f1edc2fd4abecdef451493dc6406ec3790a9f5e93a60b8b2823493671be2bb72250aedb3061b196c6534f228c36aa5b152ab76ab84651de4cb38d39bce5ed894abc23cb59538143943e92ee7483d71cfdc328e275161a0a1d0635095e8f4d823944d4aca6db2f170c2a517a92cee58f732c5761b171a8a2d54ea9829ee5abd80dcfb4779317db45947a9d7a4eac71ee65a051653533b960bfe904631286c12bf78f74ab85cb62ef404268e5e3894d6ea0a898f76189c5de7)))))))))))))
(br 184
(br 94
(br 102
(pk 6 21 0x7fb0d45c94b4b037e8948a174e681089876403bdc12cea2c2fffe443d264bb859eeed8aec7b953e73d)
(br 121
(pk 6 17 0x1d4821619e93a7094f67771ba83c2c4b31cea605c3956720edb8374ef444b2e5b6b2b78394129ee1bfab2850f62582d6e0bc2ff)
(br 127
(pk 7 20 0x1bd52b99d46f1292c96876968a5733eafe62f654e57a0546095672405ba92d68eb59a9b1d525356f56415c9058baca2a6ab9ed9b6b2145bd4cd2d6e3a02d59ed4b14b9a084b7984a2bbae88255cd7f1a9588983fd35576e096a5f794813de9d12cb91d85d63a2a8ab22b07aa68997fff)
(br 159
(pk 7 25 0x1d5e7d23f4d2bf96b855ff48758e5724264b2fd9d2378e9ba5a0163f9986ca6eb1f6d76a2199d695ce00d4793531ee7da2cd6b734b1ccaf5ce0b2faba6f748dd655fc3a37adf894353c5cab8ae74b7bedce3dc2e13ce2de5fc1661e52567441f39f27705cb77a73d131722f2cce62ed7cb28f189413dfa03c375a94dd5dac4f5cedb498f772d56b905)
(br 132
(pk 5 16 0x21cc735bbfc73d4852ac3c25d945a8ca9f51a85d3a5a46b84b909e25)
(br 115
(pk 8 30 0x186c5d029d27a8ba93bcb3178706d56bfac8e24fcaf4d02b93e294ebcfac66b6d76a527e398e6a7078adce2ff530e4661e83d4526c33db174eb9dd4c7354c2adc3ae28f66455e0f0aea54f8a554b52334e4876aeb650598e6657cbaadfec639db8c718945175ee72d65dc08e3e3d22779d8e61cc8e79a1d7f0768b4e93d13454df548ac17d457a1d4e9370ba911c739cd2914a952a87eb04a3e68b1cf445d8ba75140f15fad4ca20f71a1dc26b31cc6673ba43371aa68983edceb375ceb91d04a03e881e025fcc2ae4641a265b986e97c8941dfb1af1e2a79bd1e995644a0d97f6397e46eafe5ac7f30bbd4452358e96b1e2b14c8abb1780163df9450e906fb576944876e0887c884a57ff305ff)
(pk 9 27 0xff15eeab2a51c28329a4f71ccc1b91b29ba0e4e15ffab9610ab79a4397a1cb1cbfd7e2fe2e9af4534a0dc42fe42ad61efac53b7483e9a87cb8b83902f2474bfa9cde8bab29d044f719697dd66acb6e4523df8bff8a782413b6bd0e64dbb29aaad15d6ffa901767333dfe390473dea4a4abb72a69ce76ea2b4b71d4cee251461da99a9b654c75dcaf13c64539e968152a1c3abf9a5b1cc032fed63915312ac4b4d4bff503aee175130f0f61d696a37daa4cf45f08bfce946dc5fffda8956becbee361836bdd628b0ba0e87e71ca2a69476d338d6831beae0956f3a811a8762c10d6639bbea954dfa570575fc3a899296f42654eaeb251cce814e8454abdd6392cde9129751ef2d755583601c5b344a19e75e444a6e83b56b15ee1166ace48bfce9ebe4451d2297f757fbefa4d595cec5c4f5485c412fe57a95b6b22ebfdd66eb2aed6213f9d56b905)))))))
(br 88
(pk 9 42 0x27300b1dd4a6ac4b949b8c8373a3c12d1d2e12f6c56b7549ce04b47c730e8a5e0ba7339ea98f8b82a788971d46c92fd6b1396b913cdeeb4ddc28afd05a2657b224b45a5d44d6aa01478c42034e6b74bda8d62fe4d2834e8a7e73174bb8d571d63d497afe3a4bc4b3e54758972972bdb6b754b51d57f5a34b68bafea76d8f763adc6734b17f1db6819cf66a5b77466a26c5d912fe1eda92d6d478674bdb614e751d6d2d0ce6aee257ab1c750bc5c639ce8256f2d4781633a8c19e5e8a53b6c255bbf4068b7551a5e115d35d6c5cf68e1eddc152e45596d845c675a39bc1e72f9c22e75a3a849651aeecbc25be9470ceef527da26b751d469796a3cee7b812e2f6da98254cdc44d31cc56223b0d536da3d6d3b8e7fc9d2a9efc5cb902e5e1d7f2b761aa61ee4bea9330f76963a8aa9871e5884d52ab71c87ba551ec74dea6339833e4692798b8e84fdb1284cc9f8b8f7f302db66b4bd6e8b1ee13ce5027c82e13eaac43913da973f66dad1592f6daa63ddddcf73)
(br 109
(pk 9 30 0x397a74ae4f8b06d5677375573f7d11da756517a41e61989fb151ee1cf3b4b28f509e1ed5becab8e79cd61cf49a4c7a3b9e2ea92adcf475dd14483748eb35d594d58ba75fe3dc96b68cbfe3dc235b9478b4b51d14f516b2a919c5b4e5689793d8bb7f3b947a47b04de99cce95352e4198ca23a19e9d517516e96595146709e634ddd66e836534446f1355653433a8ecac318972fd3bb8d467a570ae55e508dc697319066e9474427d1d8bada31458672fa52515abf9f620d45d44696a2ec5f9d81528906ea5b151d7a52f39eacf41dd2cea839cc739cbab4bb7acce802949730e8898a7a7351ca69538b906dd1c63b5098c2ffc1d73b5ec90ceff4eb172d3feae29d6da5ccf7a9875a7fb594983074d5c65fd0e168acad2c8b2a7a9eb4fc5d465973babe46f975dd3aa2dcf4705d62ebe748dfd4beca11b4b14da3aeea8dba4548ab584213af9e751acb4bc9146eb475a64b1775311729ccf4dec335a8d77565d5d32f28f6d1ca4026ea735962e33c1)
(br 121
(pk 5 14 0x63f1b194d20dfeb751c14220b329d162e3dc338de7b)
(br 159
(pk 6 22 0xe3753a71cb3a8c8340a2dfa97b84172e4a37eb8b0c33ba724cb8b956f56e05852d17f9c7b8e44f)
(br 127
(pk 4 12 0x75a98f66b20dfe6f25b24221d4bd94b9)
(br 103
(pk 7 26 0x417517ca9ea1b514ea3cea1e252d60ac4a2bf89cfa85f486fabeb38acc53a9160b8b9f8d946b0363d97f4ec55446728e1956109d72463f3a47588f6e32fe19cc4b32f39d68bfae4738e8fba997fa3b18a761d1712d05c06e5bad56135578e2d4a4339d47b45e966a7496548c64b3dc0fff)
(pk 9 29 0xca51da906dd567a63759726f20d92cf138a1d6f5254851ee8a08354cc5e8f551d57ce6f2e441f13a9ee55db865e7a947852cb8d1ea3adc151611a28f737e3bf9a702aa73a1c753abbdc05ebfe77c1742ba1c108e9b382b1754a66a2efd72d56267530563348f75eeffc331d64066a0a8b511eeca8ac5ce4a72cec7278e3ff5fca98f771416e58eca05c5c4f1c97f07572c921dacd5d6ab72457b9eca919cdc8fbea4568f5b8a2e15c4725fdbefd2886d16e48af71a828f69d2793bcb106b955ac94ea94154c54c2ef771c729d0e6a11adc563913d915ee174e5226b85c7eca21e06d52b315d62a4dcf515c143db5e7134eb7b9cf565c85ee1ba2ea5cd90e52a2a2e15f1f178a881a945ffe91863a3223dd498cdf1ca3c4f650a28bdb9725ef56eb24e75ff9a0b3bff8de533ac313d5219c14d47b9ac02c5cabea8b18b8b298d929499433e883cf473ce8a0b25254ea59a9d7592ec627ad))))))))
(br 94
(br 202
(pk 7 28 0xa9a94332a70e5f1d0d54a8ba5e9acd2da3f2812fba9ce4e73c3a2c138b7f9509f840ed8ebc82413b15625e352ba523ac4e4c9095721e54c4eb69920b8ba5257309f283a098fbd8edb35)
(br 190
(br 188
(pk 5 17 0x2de2a66ea15c192c7219b7f575fba2ab694609252f4ab17)
(br 158
(pk 8 28 0x75aca089c168137c9f4b8b953d25c82c094967b98e67969681a70cc39978f54784e94557ce3af21e74e314272915905f485096b217123f499589a58e9eb06f1772dd1465ce09608e5240978a0b9de619a945758829df243b04bd28aac4b96bcee33d4b7b687c82adc3b92e2a8d76ea19c5250866de094bf6fe1dac8583bc997907173c9af45a53ac4e9559519ddd4767b806648b6250a48873dc4b5bac82b26db53116a6b70575195b4be5c816cddd)
(pk 9 38 0x1d292b71daa4f9a9b7f6697245e254505b8d53fe91dbf825cd19a25a39aa67fd08050e7d711dd38920bf97409717452fdcb91dd58adaf2a67b2c9c94a4f0f2c8ba44ad414b245820b159a89ee125825ff9912f5184ad2ffcd6d78d664f2196826b668acd20dac4de3284fa556d7a5e79fddf2ebb9fb9ade6794bcb911cf9d2a097043cd95da2f759da5e7702c8edfdce6a8a27c4c54df9248cb9d775135a2a656fdce9ff66b5ea958badc254da8f79212d527b866355b9ad3ad2d4643f5229a97dceb74145c8e2d7c84b0b891cd47b6bc7bc4c4a6967cd91a9aeeeac4022c4d6fc88376bc3366bfc1735ace48e95ac929a6598559118a89e52f0cc7b8dfe7097fe8b0976402a34eb5e149990724ec418bcaf1ed76ea3dd154a8adaf5c93801494ab850ed78f6271c8097fe29067fdaf4ad5a950e3915b2432a515a5593640b159de08f7a99af19969736d)))
(br 132
(pk 5 26 0xafff7b9a55668151aca26c745b8a74175482b8cb9ff5b55355a5e771ed5d529af1d)
(br 121
(pk 5 22 0x3f754dfcb2423508ed64fab315abad78f6a52dd7f2bcbee219a260a1d)
(pk 9 29 0x166296255dd5b92412af9af310afe70c3966e911743add5f9eaaee307e6889605ddd549723bff3fc5fea677b217f37fa5ff146442c3fc4a1622eab5fcfa2b5ba289619aa71722a04bd37345e22fe1bfa5a5adcb58b85aee8afb9aa457ba9f4ee4e198174a0592d5309d52c8abb66d445345f5e6a455783adf0bf5caccc7308c8bc23e6ee9c2be492ee966df7315312ae78baac8a4b5fc621644336e82bf496a026b917294b5e35e25ce548bf8d3a91c4b12bcd14b5bfaba3db8412a29b7e91ebcae9a256aae84612e54a58ecdf1adcd16a508ba2f3e8afa82e5ca757b84566bfac93c452128ec48fee2feaf7a6abf713bb2222104ca5a29ffc2b2258f792aeaa4b5bf9242215fd5fabae26b8b8679457e378178b84427f5491d8887297225ffa5e2ca494b775984f8a65a90cc49a5713a6a63d96aba591da709e326ddc4df7097c233e9daa76bcd54729ba8ab23d8961d04f3554edd7b844cf374129bc1bca5bd9821527ca9dd64e92713a4fc5c2312d7f0ce266497f6bcb9cbc167972c33459673292c5fc9ea2a9baa9c3ab27ff4852c991578966ea28f6a99217eeaeb8a26173ff3df77564eec95482aa63db8b1712d5d65964661ddb)))))
(pk 8 30 0x1e612f9c3a174ed1c6ad67388ac4de51e2d463964bea7ee6832d6a8e32bd6556906b565ef4930139ddc3dec95319c12aa7fe791e6491a3a8dfcb85132064c3db58fb6e6900844f2a180d62aa3b7f9ce252739cd4923934996eb7f9e553a271055c9d52f30777401094b96fe1d09681378c9242297876a61a094a98cf6d1aa2944963dd8a782a5e7aaa110941a13c4c7b592e577433953b6b7f71248e5682282d256d12d108c837fcff1229cd16f35908a4758a6e934e96972cd6fe0da5717))))))))
(br 127
(br 154
(br 112
(br 111
(pk 7 23 0xb58cad693a92b6a6755c23d728c7c87e316a95a811d75d8945b4303cd35c66fa664e12c936e0884a25ac57608efb18dda4950d567d04b6f528983ed79dab618933aec4a1f55f89d63ca32489ecc438f8b56d1eab59a267b04431ea0e0cf5ff)
(br 167
(pk 8 22 0x2d2a6ab8fa473551528962703a3c3fdb1e803fdc1b273068b1833f617f9dcab87eabd1ce9027a034eac4d35cb0c7f407792d799bd6d32cee926998a8ea67a3eaa73a5176896bb18d7c6350c3c6bb1e689219a84bed7d89a87e418385ac6cf35ee115a9c8b4e9e56dcd2f8f8c71e409e73a76b7224bee0b518934e3b6dbfe0f8239d3bfd8da658bce3cdcb527ea2dcfc0e63578113aa4897ba5a99a8461fdd97f5dcb127ed432bc266923dbd5b41c4e24758a86cd0dbfdcb03aa67715c79d75f663a9f7a3c7a0679026b36b9855fb8fc6f5a07ab)
(pk 9 32 0x2e41cbe1f9c62f7a37a25969dd7331d4d0e55cea4cabbee31e99578f0b6bca31287ff67d8fba6efb15cdd442e9bafde19becaf5290766cd4999e118dec615d7451ffbb4b68f0b2a6ab8716757094dd57533bec9c2b84eda20c55d9939ea742537537513196a4caba8ffa49fe076135e17bdb4a9a7566bb6be8ff99e3789cb7a654cac2c5f6a31a489681ea2cffea43f11569a94621415352710abbe9354aa648cb4067b66227995ecd1f2043307a3bb336cfffd3a37a74b6edb8dba41b7f49a472d26e331d76d8c9dd7d4cff612da935596b5e54cfedc15dc25607d32898c2bb6ad9fe230ad531f0091111d9be5699d734a7e9a84fa7a3d9d03aef349d04b538707e7ddc6128fd48ed1eabaa703cad29e11a1d42797db84faa25f1f6a69f124c76ed8bf16757814a8fab45b7621cd463d7723e4c246a66b717ef4de55d721730ec85b91891aa33394e0675773374ce59fbd6da751292675db1db537f241968bf37ce94e3b510f91a7d20c6203985ed90b8a291f9c7099c6b4e3b6822de0cea618aae5c969bfaaecee7551189bdeb4df716d594a0e923fdb7536996d2b3b984b92db6ebdca33a3dbb09556e26b1fae4791f660ac2ea6b99843e7b)))
(br 110
(br 161
(br 192
(pk 9 28 0x99d1ff4dc56306efbae06f13529dc6ba6b2675533adc0155f1910bab69baae88374aebb7feb0fbae5132aaae99e3efc4be271ed6eebfdd0e2353a1b9ad54df31a84cf3b50ea994e76a1d8e67a84b935a75f2b72f94e12b51ee2a75acb14f8a432cc946c8ed8a780dd14ce63ed1a98052acd6fe02f2915a54d9d3cba22f914a795399add2f6aa5f5744e4567345eb23bc3d9965ae5965a1d6ee25932e670acd11c7abe194a9a60dff789adfc13f2e88e8a7297bb28387754c998ba1949926f96880dc65c5207fe4323be553a66874556ec7759723f03d0c391d3aa6288e310968b4f32c658628bd0f452f6678c82fd465fe8060bada12b8d8335dac31aa4cc9a04b644ce8bf72cfc65afd005acb913553fdf098a2a9b5df21197c0efe5148f94e972772aefb99eb7658dda18d35a9e8f7021948ef9dab345c26a99ebbca4efce6194ff25884335f8d9c0dc13f29504717a86e88e75cac7453f631a4df6aacad713521)
(pk 9 37 0x6b85ff5bd35373b9daa980540fe1c34afae069933ca717542fdd5d57e94f45e9550dc44e19bc232cb333ebd71da64a7a999ee20750ffc3fd974edd1a7657e290cabf7d510fd640e013eb2ccdc0e9530c9c0dbb9ba269aed314b6a75a2f075bada3d99ee25f3beee3ac1cc195cb33722f5b5647b33dc25f7142602acb00e2fd5d5965a4c4e5a0d331490f5f8647d3b75d6ee3472965453384576dfca6d98bbd7194840bfa195d23bf7351f7355d1f66eb9b4cffb72c9d9ff2adfdc24dd2aae9eb84d6a61927758cb1f5c21b2f750a1cf53329ea632c446bb6aacfbd654d9206dc06f59edd97632cfd213aeba32c1c8795d70abca66432dd242e15bbad7f2235e8a1354c0efe4d7eb4afef1e9a0debb41b96aba9cc2ea888375f97ee9528cdd17abf50c4e8a958ee198bd64fae25f57ea99a0ddbadfd8c0592b89b14e6b41bacd530d5da54f58e6e942567d229b6952c6a3ae320ef5c1a82a94f6fe8bcdd51351ef84be43f12a68654dd611d5f8bb2fa0af5db8572faccb94e8fcebc855d7508ace535eafec3e50e40ab84233d4aebb2856306fa876426441cbe5701daa135bb8d5))
(br 159
(pk 9 28 0xe123ce1bb54ccb6391ef59084490a1319ff0ccfe74c8f2745f7a641a3db8517acc1b55f2876e52a67e8bdb284590b922e1146a7574523533ff4a17e3d768bd0ecd6fee34dd2ae0c251da26fa3286995155bc7921426a980ca74e8c78ed532a7156bd6f3ac72ede94722479442c7b53a1337694fa0df58ed1dd7dd6dfcfa7fd4cc79d01cd6e6584c7de0db19956c1d96c69b44487223f2769590845531ea674731a68fc93acb266064cd53129b9c7275dffcfbae1d6116a872da74a3ff94d5422fda6468c50e3bea81046ae2dbd6487eb9044353a426c22e6cf5c656bb23d66bbb48fff577d3484c84caef4d55d3aca663642813255cf42c6a47990597212dd87be13fde55c11d7dfc2e3b82ebbe20891e7b047a87b48590a1355c3db555addc6a8a9c797c7655a944c0bb54e6089fb280bb3cc94f76b771fb)
(br 111
(pk 5 18 0x5bae575b51531857d79ae237104299dc2b755c0615c11ca7b32b841ca5ff09da99)
(br 202
(pk 6 16 0x3bc39d71d4c2b3f27446cd44c48729d4ea87cac737416173f5a863a98965fb72da71befc4327b07e6ed525b)
(br 167
(pk 8 25 0x535fe170dea3ed740b8199eafc76c3a05af711444e6133c2eafda9fbada1092135d44ae3f70d05d66810915b4d7ff28d7cdc882230d570bacd13ac26650daedff1e65072da5f23cae2580d024ce8aa6771385fd9631d42eff31a95442784f1c8f00a8cafb80f6ffab6bd19604f4c76154daf710382e7b15752842636bc0e3088acba9219d3213b8bf02afd2a3baef836694b435b56ed7b5d65c40e3bb292baee5b85af7103ada8712c23593d1ec3dd5ca7ca61701c073a3e8fb954ee2e1206aef4d356354e4702eea017ef5589ac350c00d2b18aec8a29196886d9a60c0bc26955dad)
(pk 9 28 0x5676e32fa66a915700e742277b3ff350aca33a77709af535e04e24e85a3cbe7bc4b54b974e5b5156faac2b0d3966bbee3d9ac39d457452955398c90aadd60740939ff642b1651540aa62f2fa54df352cbeb89da01d3ff9ff338fbae05894ee599f8f6f92cdae070cd1e259e94e99c25b698cb53b6f5305d947733c8f426070ba6e98ccf17366da5bc08078e8a9a86a2fe51a859961e8aaee103804b38a54332c2602e3c237615fb5ca5f44d2acd43adcfc7dea64e2af9427750b70a8663593a95c63a991fc42731096d3f0d0be87598f6ae99ea1d163aaee1714e9d61332c5553452598387e4793d919e1b549f786edb5656c02c45f291e6595b5f6d2fbaaa4d75c59b682c4e9084ccacb933edae132d6ed797d0ebb09eca268aa86a9352d81f223f93bc78f6776a075b47e642cb00abbe35118ec8f2b43e532d48b972928baccb0b0e52abc7dd8b38fd792100e5b961311f456c55f2fef00f67913194594c8844ae77319963c7f2d36ba34d99d9a15cc2b63bfef1a6994feaefdc08d960e06b281edbae1597277e217d3))))))
(br 108
(br 121
(pk 9 29 0x21ce3945643e44693ef01f1b1991b99cebfb3b4452c8910c6c374ac66fde3fd968a75d0e79fd8de9251f1a99fea9a8eccea51dbc796c35c3a3c49ea8d938b1ea7fb796dc4f79727a8fb27fbcdaf09fecc6872bc0b5b99ed7b87ad1e6b2dbbc3b81124f6119ae53b5e8f319ba9b9da13d4c2c119f924e2a995965c4e0e60e76a0572214adf8bde0cc774eeb11f80e05d4c07b2e1f3ea5740b076787e8a56e6344c90accb6799a56e76846d78ecdf3dea999f1e4783f5869708af834291c1b49dc2d33a9d5387d31d4ad0e77b8a3c49fbaa46d3abdd8e0371ec635a0da306d2380d6203bfdbc2c99e9ccf1fa0400d1bbacbf40b87017e60740a9dfe0d29abdc919630e415c71bd1b3f7e95324ce81ab7a95d03acb228711806edcb228ab29bfceb1b33d0203188469d7bc02fbe76a1358b2d1aa798cc707455fca67234a30d53968363f33dfa813df6e34d706c73b562b2a9969ef757a34acba96acea99)
(br 111
(pk 7 29 0x75bbb49bd8e9cc1a274399e5b3b5c47b5bbed1e9d21309ffd8d130781edd460d1a7885ec06ed78f3aeca5b121c8997ed39a3ce27b591291b51835f68f653537a74c98fd43291ec1a769ef7a236f23d9ab24defb4791a7aab86cab8049634d89fe89a37661906d698eef)
(pk 9 30 0x4b07f15b99de0b191bd16fb2e5e672cde3be6f7ed18071d024e6b93095342607ea19534fd778d44a3592e366191bf30094d0947f94ab8961298f732e509bcc25c0a8e673cc0734aa607662074c7b54df6259df9254c3f3364a98f60f75732d359ac9e5d4250086938651faeb99dcf2b759baf1cb47981375fb8a78115e4427323bb09149a5d627658ee795996cdcef9ff8e036451485ec572a19752fae66140acc534fcb4cb4abf74dc6619fb1a55e35ba87845e0f8eeaa180ebe5c94d40a6e658ad6fa6286e0f1dfe3512a841e5fa987ef3191edf6b73e91a6b2d4ce613b84b94eaef31d426a6f35aa794d59a673addc2501973ae192fd9492aea1a3cabb4d8663fd97fcdae7780b15f9a9d16d3cee60d867bcbf53017425f3205be957011ccbe893df28f4fa950a879ef9dfccd76640d91f22ff5fd0cb4cf60597261d0cb9b5e8f6b8f625017df58972c60593ff209724635b3a2ae646f3f4eae6b31edd5625a493cbd19416b2d771ff2d1fb1c4b5b)))
(br 96
(br 121
(pk 7 22 0x496bbcc575bb89dab92c68dfa8bd30fcf6a62de3dc643ebbfc69497082c23661ecd770a6705a8ccbd3772d1afa6b321dbe74d76b3ffa847b5cded784573a60b34fad938d50abcb53a4a8dd44a0955304bcb0fe8d3ab2e115acc7b40b4e887b5999)
(pk 9 24 0x173478acd4f2872cb49a7c477fd8cb73592a78926d56e3e539f21f88ff3fb6f1d9ad4c7db8e5595787e47b49da77aa70215c7efb438134dc023ac25693d61aaea52fcdeae9f5c43f7683f64ffa9a4cc7ae35dfbfea1bcc72da5525ca9d622b8aa755d3b4b9f123f4c0bfdacd99c5861f3d9c19a84660dcaf8bdcb1897c11a9e7a6a1eeedf264588f8c8c576fb7231eea41fb70f628ffd762b0172d1e1f04753c47d1ef8c513db7dae7583dbe5a45cce97c3ddd81fd3c443dac42393a3dd9493a3199a48d4923bdbe797f2d77163a3ce23e250e5222128d5e5131af0fd15907c4a027141983734b5ffe7fdd8631e7119388445915a0fbecee7d28f88231e6fbbc49d72152dcc718aca74cd983e27759dacd529eaed4513478396d2af113b9ebf95107f5ec73218eb98dfeb7b9d511e6431d77f9aaafd4cb1d41f5a65339570b75a3c61b219b729ea67f9d816250dcc5e6565d6eb3a0de3eeafd794df5db354b0e89a2a0b2763c33533d96e0fbe788ca325752a2677e3dfe632faddc4ef1dee2b7a975aa2a4232b9da9d05cc60b52a3dc55463b7752a4ceb86b571b99d5480d55c4fdeb4ca266fb5c33532a76429e4b))
(br 182
(pk 0 0 0x0)
(br 165
(pk 7 35 0xee296bd6e6f499be5b44c3315db728c3b69a859068a96dd71f7b12dac2af3358c40213acbac2eb2266baf5cb1356e9ae8345e48fb87c4d00836b4b696d2b06c4eb144c0e77b5eb32fac9aaa7d438a1c1765b0cd57b98572317eac96d2717e6b45524c90ccb9811727dd5303a1ccf5ccbefe4de619d1941daeeb01b96c90bf783663519acc226babb93af23215c6d76a2c7)
(br 94
(pk 9 25 0xd7b9b5e53b79aefb96d2b1a4b6b2b25730e7f914ebd98fbbb4d75f5d8b97e839ff531c2b9b23ac227700aecbe76925d4b6e6a9b5184d5de1f75c8f6a7c58ea2358a9ebb2c3b244e89b5e795d84677984f92f9a996e6b2251ab88462b039854492b33d8ff6b9de933ee2b655959db42c678ffb9891b554d3308cd6b7492e67b3e5c20b1857354dc23b1ec236bc165b44cd65ce1816b996cee578463dadcf99d49a8d66813d15c6ca705c0eb77137accef1ed5332ca6ac82cb406a2c709493523218a1ccac3ff22f3b2a60e01ceeccf15e2316aed841b2a64e3eedf3fe267f8edde5b1daa989da90e37aa69d095647c765b7c8323e7b35c8affa36cbd630c7b19039dea7617994d5da941b32ea461b70f6d63de2192fb4f72c4e57996a1379da0735711ec1611a1c2e4b)
(pk 8 31 0x61ba84a160f3d72d64d4f9191589aa36bd4d6e51b97520f9ec9db9953354930d6d773cd867ab904a118ac927749896d2426f33bd6d810d6a5ad6609545845cd8892f2bb2ec2e0d89537f66836f2036ef14add5226eba2f1949baa1a2625722ef2e6b62db94ac45b3bcdd31a0ac26ca0cb19475c252d9d6ef4a8cc773cf14e9d43202652b759de5cc649a60ccd1280266c26513143a75c5c612a4914f4472a56c796bdfbd5ecc1b91ba84aeb3bcb6b99948d7d78ca5fbd0e2b28b3d6d2a5de5b1110f09addc53b634a426792da260f513beecca7b1c6867598369e0f31a04645bf231f374d7950dc653c6972945e7787bca72332974472d8d21087246292db34af09929f45fbc23709ac8c4df2d9099ed3a1293529e3338e0a86b86e53fa8576e909946dd754e836c8d88fd5))))))))
(br 166
(br 159
(br 169
(pk 7 31 0x3be018df572cf937d4e9bb1dc603455024db5ede0a7bd6a9619f73adae5f3c9d757c5c339376be494350ff89c9d5b38c255ba9cc5e6e637ee27455f64950cec12baafe123a89536c31fcbcfa29cef3653a7543d43300b0daf6b99)
(br 187
(pk 8 27 0x4e53aba4cfaf36693b86405942d4bc8d3480d8e5b4dbeceeab28c8fbdf677bfc45c7e9b98add2f1da744e3e84691801aa33876eafba9e661f86584238abaf1fa675ba7492a72abeede1d9fadea75c8c2794de9822579dc5beb1b0618da672ba4ccd794269d3d044672353334829bc8dd5799978b8b972c22fb2bcb4f26f69e5b308f23335023f50918467048fe5e9b16dd426b7d51e5364e53abf30733065b2bcb3bed94fa277c8945b190942440b08c8fda6c5caf0558e537bccd2095e5331bd4eb91be5e77c3)
(br 79
(br 223
(pk 8 26 0x236aaad4836fa852c852f296fb309be01b6aaf15e177082a84df45e7b17f7087b6a65fe35f46aa0d55cc3ae4e87b9bd3c129d37c7e9987fae9bc90a5d57dc759f5af4cd48a2f4e9ee1c4ecd836c72dbfcfb937affa277a8282e7dccf37e9cab9ff460d9e5c6215512d7535069f763937ae0f7af6b923aa327ade6b8caaa49d53a55dae9dca67a1dc27dd8e0d3868e998eaa7a9d4ccde69799e4cb05c5caa579bc48c8b8cb4f178dedf05548fba4ae42bea834cb7fbcc7f1b)
(pk 9 31 0x345fac43f5b35e85445dab4f3e4eb6ebd34155266b3dfba86a11deb6556f37cbf834bed57d985e6c5caa1a3f2e4d7c902891f4ce50fad3481505618fcdf2fe32ca52cb6454b64cccbf797f3ca84dd0537df67b5789224d5630f7c21f75106712a1c1729fb9931b1e9caa6a978ae6162e5c96dfa129bca5b854ea45d47b4390ff6655ff5e102d402c3068175b6be5d3168250d7524898cb6a33a836a8f3f6b14268149b1c5ac20350e2563f980dfc8fe366bfec3343a0ab552231092ab0ea5a2f21dde2750c12f090fc1902a14bfb998c6dd2675f89264870ce7c9ba9b46d153d99465f40de683d835d4623744aa170d524a669d539f72960f75536640dfb1a6363f14b5c9f6c6af328f6874e8c517b96a746d6c6f6f8fa6370943656450df5e5b4dca7873ee40b7d7f28d3a097173ee754dd504ab9267c2558deb936a205f17d31bcd6e16b99e19cf29b7da1c5fe74f481ab935d1a7d6f334d2abaf2b35c2d78b63f8d8bef452dfff))
(br 167
(pk 4 12 0x4740b4d57eb35375d1fa751b62eff75)
(br 113
(pk 9 23 0x349fb2c3ffb1a5d659fcc33e50fde554eb7d83660c3fc33ca4c3395c771bcd27e1fce8f2653f46bf427069e44a92284cb63bc7e7580255c67aea6e5fc69c898690a4c3ff37efca59c6f129e4486ffb798fdeb50cd66f9bc26fe7d61ac32d902274dcc6fdea3358ae5b551a70e130ff919f20b940b3d3f23553e5a60b944cbc1981a12658277f3065b0bda133ac67943ffb1a46717f797fb74c3221eb13abaaa6185c3f59cc21fce9d7fa577222133fc1b83b3f716536fe7700a1365957553ad5d3f7f2cd1394d0fc2e65b06e84f213fcc36ae2634395e60c15247286706caa2a80b89d61afde0dbcdf69d1bc672ce0ba6f9449e62a61986759f9e9a6619d9bc343f0a60c6b2ae7f0996c3fb10fc57026fb4dde7fce516ede1b0ce55798a4279b0020db484a0371020d2b866797da6fd69d6196c3f9b5549867d7)
(pk 9 30 0xd74d89d5c933e2e62e7951a5ec841706894d79b14edd5b09225011688bc4a57869e59a032db5c1b519850284e375d046ae9c665693c834ca255e04b4bbccbf6afd3732ebb340dff04f11837d9af9b12826dce34d9ea75f6b71ba257d2045786d8c3da30a6bd6ea8af512bafb84a6cfc61536709433a89dd15172572d98bc260961c3750ae28f1dd75df641bcc0d0ff1704bd57ba8c99f8c071b3a9aa6e5b33c663a86808af7527066c5c12f55a0a4ce17409e812e2f3a0ff176f31df712313bab170aef40d578b58301aaf12a737d9c8cd3035437545d11d6b2bf7a9dfaaba0a89ccb798fe1301286b1e36d3c5fbed7b9be810575426d3454b6613ef2f0254e9dc069792972cc25b51c6dfa275eee33c9c6fb82e7a81426aab904a690046620e7bfaba084ef2db283384c1baa00c154548854e9d37909f54bcb97ef71835f6f31f890fcd3355b8f6a72d9afcb51956a53a99daf3a89569d5b38ddfdcfdfec0dafe612a892acbcaa4ef39beb))))))
(br 164
(br 94
(pk 8 36 0x4b6d111c5f9ba3b54c24bfb5e97add467c8296cd6c3509be6a7dd142d8545c918fd7c4d7adfeceb271c6c84a126fbecb68bc1b5795364bb8b946dc74b15e0a453d5cd488153545c5c54e2ec243a845fbf73e4d262f522e444beaeb896d2e74b649ea4d0982867ae53d115f96b0a2979aba19a8601094bcc90222abe8db8a850e6a8a156eff22d48fdc05fe64eb63fd9fe8ab71f42eb926248ad64b)
(br 120
(pk 8 27 0x79972a921fa8cadc157baa9d4ea2551a2f1c5c9948d28bcfbc12aac52173571941921036d4a3659d6c4f334aa608eb45cbd04bfca74fb6104bf384c0d9e95e5b5bb882aa6ae8bf32cf325a2d3afe5099a5baa8d4e81308344d4ead19c2d3d4095f54d6a33094b067c8aae55b146df69cd3a4ed4d16ea658cb129d61a5cf1863c77d8cb5d148bf5742f69ccf44b4e97284c25adc311bf393)
(br 107
(pk 6 17 0x451988a8c7de08d5696fe5149a5b5379d72f228d355fa922dd1409a5d27ecabd4118d849b6894613e5465ae31a5f71a6a84b52d7)
(br 202
(pk 7 23 0x1e7e7e6d9d6ee3636b992eb419a4353735ff7723588d32f3cd6d550cefe4256ee36bb91a8e381ad79be3e4d9e2af758b91bf74bc41eb9aed251cc2eac5e68bf8a6edd3cc88e319383f3860da8630ff7723350c8cee354836ea2438e6ce41abc6964cba29)
(br 113
(pk 5 13 0x4dde7520a5fd565e04afe338bf86c55116a7986704dc419c356e54c4ad7)
(br 121
(pk 5 19 0x64425fe634b89abdd14b1693948675bb884a050d32d3aa983350b8f9bf9)
(br 64
(pk 6 21 0xb62f66514b5dd661d90519d533948b613378045fa8cd22bc4d72350d37452ff2dbac4e97aa0af94f7ef4ba895e36b132d26f3)
(pk 9 32 0x12f19ebd527d24b88c97d025fc7de57adc7624bcbb624bdee3768d50158ec645351226a865fc6ceb69cd2f34a5c0dff16a5e2519c9795c4cc295ea73ee492fe0d4bd3a12a5c572dea72334c52318c95eb77124bfcd20a9ba5d398bf4538618467639b108c422238fbc576feff4529b8edd4254beb831d105ab1b0d2eaad58b0c97869ae06d52ab496caf19c8b5208bae29154d2973d5a5597cce14397aa7cbaa9ec9d71be30aaaf5a97ac8266e9cc12c6cbfbfceb17e9b8d6a54e24c6d86aeac97f2a537d70d2d806f508adc27ac33877ae5b4bc2e448db2ca213530a9e49358df52fb8a8553e654c45121c32feebfdc652e372d6591129330d962bbcd2e456b0b34e27a92e6b691a75d1b3f784a052ebdc4daa45433c2356fadc76c88fa330cd0822a7a90ee86d72a7373a88d85f3555b833896bf59d665b48aad2af0d2aa2a5cf7aa6fd1955d16f315e27888d8695ea15537b5cd619cc2252586ce2b8ed8e5fd434dcb64b349f7309e72f034674b9475d14ff23e5450e65a9cc28da67696c848a55616b9968dac78de6a995355ea5132c377))))))))
(br 109
(br 169
(pk 7 28 0x4381ad787f8bb1cb65f4beba2d65c603317e259ff2ccbc5f5fc4b31df234b5f12e2883141ad4494e6114ef5983455376b836c772d43252a7023adbaf139915fcc5d6d161d2eff348060d97c6c7c97fb71d5be8c7c8f9d745a9236a93b)
(br 177
(pk 4 13 0x2aa1c17711235f04750d2514bf9f22596daf)
(br 135
(pk 6 38 0x5189a3dd48d68bbe0718b8d154355a7aae35eaa0c02e5bfccb4bca95b596570ba9ade6c3068fc2343a9d3a5392d1b2fee259c9)
(br 155
(pk 7 24 0xa455583712aa4b375cfa53b17cafb55c839b3781d9225bf945b2bed570cef361cb9549c79094d9a89f852f06805c855363b06d38769b70bfc91ebd1860d157106d503bec493f4babc0b89c11d965396c42a10ad19565ec89187e4cd834bd362710a98d84b6d71d996978a1ec1a276b)
(pk 9 31 0x488aa245670680d3305dfaa3992332d3b96118b4f686eaf08c8353953cec86ecb338132ac547e3538f5a5d05c19baa1ada8aebc41b2adbae5380f2ecf32f2ccab925e1732aae6e9609d9543d2d552e99daf142745717082ebf80d8488b29b3476e0daf61b855d1f9168544bf8c5848bfeea0339737c07ea03bea9cf79bd473d71ec6bf5e12e4cf31c07aa3af5cca754fa75d7e0f37523a5d04489fe2335e9c59c919684906c34bc1a1188d6b53b48d71130d1cda8c2048ce3f069a4489231de50116148e287912c330a9c2e7598b923071bdfaf3511f97265b973603ff95493f255bcba67f10c3ae5799ec5c8748d14b921e9c1737cce01d84d2fd08cb9455572cd2f8f10823887cb4349228afca3b2fe8211a9d6c6545d2ccac25fd54eac5cd275a7358c29b6535b518628460684bed37a58deeb547d50f2cb94922aaad8d42f90891891aaa496ce108ebe25f5463f56685b4ef3111d611d7cd7aa979a4aa234ce08b58cdc5c1d434921d6e3611711b2368da771378466b5549b23098f5515cb05cbf9964b)))))
(br 169
(pk 9 41 0xfb903f6c73196c91a4c33758c5cacbf8c846748a029727552148d0fcfb120ee743457c33ff4f0cf2c15beed3d3315c64bfd9056999abee32a75a6e5577c98b9894e4e8abd93b2b22bfe1695bfc338422d9b84b8ca75fcd7a864f64b3ca8d6d0fd52f975427a814b96c066e8571482972d9f70cf5e6bc8e63ef0fda80f0d31a2cc3120222a77fe099b89d3f792cafe0b6fb8922cea8c1a2b8ce48ea3452933752e9bbfcb619f5f24ae8fc1b31a88acfab7064a7493181da67a9dea5b39195aa4ee198b1bb44d218aa78c2d9fffeb87ee137df24b92e1b4cd44dd409f2ff53ade86348dd3f79a5fecff26831f0bec7e199ba8a97d333e8c1ce80cd4eea2a15b83cc93824b6c0bfe296dfdf361fa287ffe9775ac9f73671f797f4dc3b4bbff0c40e4ad8674b3abd2d639fc8ce454ef1cbc2869bbecbe5fdfe7d35258eda7b5e8bf30d77c91acb8c624858e84c4e493d588bf37f57f26906d6ed2da67c9e546b6a5f1b)
(br 174
(br 99
(pk 8 26 0x28af772362e5b4bb0da68a425b505c33028cb2b9d0d56d53f75eb69a6338cd3f79696fb0b526e12b37c35078bfcd0a794ccac4b7eea170bf5469d07b4b94f7d9d697198157cdd0d332c7e9d51110baf439af5b03cd96465f5ff85f9ab83cd48e7fe8b866639b00b0cc2870fc1cbe17d6e51f49606d365615b4b3ed082675d5088cda1d941e2581d872e0ae1b4dfd8b68993ac19eabb92e69ad05704d3039bf5f67937a8c5b3ad2dfe87353f46d558bae43aeda8137a3603763804f2a27d3b9f942872bafa19b2eb4f22d69ca79bc65d1377ac32cfffe6c3fc5c2e4adc27755b2169be6cc2c5c659f87f649b79618f23f82554dbb86c9b2e58b83a480a313f5b4b916d50d)
(br 122
(pk 6 20 0x3069b450796d2ecd51b8a2d958bd3a5d469d4089a65a882b1d6eb6b1737ad267ff02d906b0dfc81a4b)
(br 84
(pk 6 21 0x64737242ebf70fc66635753703f2597cc6fe4af8b945968b4e99bf6770960ab931764bc82be481572329d63db4199e56d648372615c34020fc9630aae402c93c836d297)
(pk 9 34 0x30b4b459dcf27caaeb29d71052283292d8281e6c3b37d3359ea4fa3069249d5d3a2cfa590e6283542d9b7dc4682e25d49f771696935a493581c6a2f6825b4e684d169d2e5f61083baa7dc62d2c9b4935d10a269aa1492fd696e2a73ef948aa8868225492df6d2c0e5ca0c15c1a774524866bdda5a4ceb79aa020af3625ffa362d4ddb428d5746da58c4c1c52c8926aa054e0732c6925bed3a61c5c24d53551a367cb17498976e15c692cea2c5d683402072438efe469bb985098175c925a58ca753640ad26dbd451b26c3bd1b2c036d0496e972b79188151b5f3729e0d6385acb187371731c4b2e5929b1e7afec4528a4b035471706cd2b6848f175b5afb266879dcf23d069be7c9235c81b22380f32fae6c04f41b856be308c329e8a6fc8df4a78cb4c91b06ffe137f2eb2c4b3ee6162ec2a3239b0430826e46830998bad99102f597e43dba1843d363b069e58e2e936729374b604c0224451b2c1c1db174268a4f48a4b2489ac91adcb79a0594f03a1cbe7de3ac35fad305ca697cb6327dd4425b082b9cf1702db492770357284f299206f2362ff6573f))))
(br 175
(pk 3 4 0x125a58cb1741)
(br 115
(pk 7 24 0x28ae4c25a122eb0fe884b7f429028f65a1391185941a129ba67645c6fdc30ce1ec66515f194ffec3db79d424c8eda86a7e1106bf97d9a514232e47b8d83dc59b329ad5228f68d8caabf772eba2ff6461b7)
(pk 9 36 0x66ebd9456825c823b4b53b4c0e7dde63f0a8d8cac26fc5c0fc36fb512df518be6a36f25b2d159fa6ec8866fb0bf9fd743fca97b0834d6123ee4de9637c0b17069eae4b116a8cdd18b5460ad2c5717e419bec716d7c775475aebec7b6996cb928eaa367dd8e1fe2fbf8574d84b48b95198cbef379d4ded3d2d8eca6105c76a26b068b9c5d54118dd5c3ef2f1eb2f5309ac760ba8aa8351b62ec71223ae502d506becab8bb1fad338cd46e28cb2849166d541c15f176966928b9bc252f46d36ea46d697f5b936149babc6d41bab66584f5d379266c611208b2d38bff69d183f306a5ec5da6338de55c169fe2efe42f6b13d49bed3716f1c333f46755d85fbcde0d172252f4ce6971b5c331763867b21bd368d9f964496a1d2e419a78b83619d8e46eadb432d303b8c11c629d696a91ed339a5146b1b595b5865cbb834a06299220d6bcf45fdbcbf13995c7b9a19838df5d1d94fd6fbc90110a87038c5fa3f69f54bd9099603e492f8a99cabb49bc0b64110399115abb8823fea0a0d4be3655e31bfcc6afb9934e3cda8cec301))))))))
(br 157
(br 159
(pk 8 26 0x32d9aae6f32f12733ac2dc4284aab5b44c718f3ea1da475a2739e514bd7431a4b74489ff3541a57feb5595ea76d8660d86761b88ba4e88a52f5584a79eb5dafe7e4e697a3c2eb8c7edb32a3c2b1743a489560afaaca1771ad85d618353a3f0ce87768b75d17f325561196b172e533aed6f4c47b7acd5d639dabb5162fe625e7950c151eaba89dd56c5d7f575a6db8a93a0dd7235fd29e576ac8f89f5b34eb5b2cd5660d333cca895114191f0e2dd2d51fb4e6c350943559afefa60d4aa769b6c09f5a1c32f6cbfa885d52a1cfd17a864e05ceb3f097ec550a277db4e3657414c8b753)
(br 109
(pk 9 32 0x1cd57f6f23cb61d6d4236f08ce626bf9009ac22b60730629a24eb03a946b2ab6a2f50c234dd5e3ac481c4b3cd5834d3d37457faa9980395ea3d6796f3e8369c3172ad6c2c07aa659a52f1a46701dd7435fd9a02c1d5d53a13a5088bfc780f2e9bd2c0b0f29c5fb084b7caa54212c170e69645b69461755821bf4e5112d6cc27c83c5ba154a1d2a9b87cad88a86074b9ae5146d2cf95769c3ad7b4f2bd56413f4b9a81fec1e4fabf8fd4515b6bb63b0da58344b35859841708c0d7cb341231e03e545e3bd0c1efb439382daa82b71b1a8246a9ba11b280e4e8d8752e9b34be25fd24a734a7366845434552eaea6c1ac744c4e6f9aa2a1cf930b4b049137120d17a3d4abb1a84f596d7f426c5c22613e6a9244e6b6b6926363aea9f2d2cd54eca1e0efdf09c556b6792520f71a6d4a6581d2eef9a5a9406bf96d1345e6ade6583d2f466978e82511d01f0c765b66e1637c38cb978ab77d16bbb693a910472ae741a8d896a9249f353)
(pk 9 37 0x1a5a0890bf8ba69668355d44d2f8a34d996b1d536ae24bfcc92abada30e44331ad29148a305c140dbaecc25a9535350eb686f6b13c904a0cb304cb39d22b0aae2298aa9a94cd55f2ed9b664dbc7070abdb64b1cc96f13813074570973f624b88e96704fc04e6f3d6a0a59db41c1a1aa2aada5bccf3d6326acf2e14bc9d957f63924fd572da3a823206457a9a2984220e83b602153eb3fbb0d4c20e1d4ba3d04bf9a5e6bb37f18c92da4eca7e115228bcaf30aed143c2489ecd2f014da3458bf5fc5fc9c2ea67cb4b4384661113d38a5b4c3c21a838662b438509cc9d79a54cbfd2827321e01fac4e2b3836ad2e9c328aa49af9d3f2cc74818f9b0efc63386bda58582e7ca0414b930957b605f2a09fb1c3f41fb4e8674dd6c3f3e40513d1a750e8f9b0098688c761126a6e1539ba9b96bacb6fde30d10e835051eca5c9d73b8b86a7e16c4ea289b2bac199af6c5fa1cfa221d3c220d078672e4bf903929b47a5cb5a8517f614e92c00f565fccb72c96a57d9f2b308c3a82979256d3f309720f5a9fe2f1b55)))
(br 169
(br 112
(br 99
(pk 9 27 0x3a696a73e5a60a9734bffb3242bdc8adccb9ce8256ca2f4d79a6ff44dd6a57d84e7c83a5c3b660ea42723bdd3a18dedcc1bebfaadcb274ddaf31b8d4279dcd4883df66bfac3ade21d67c65a971fed85966768ac760a313e4919e97f7f8bfa58bfd1491244f0224d3a1eae75c523b7ecc60f21e890ef91f34a89a3daf1d65fd371d98d6d2b1d17f5f28de83f1d0b26f2e71891a4852da458ea5c1eb669ff8518749b9816490eb787a5bb69cc7ebb378bfc583e7424ed82c144736fe3ef37a26d783eb8698583a5c565fd1e0a5a630941e491d81745f65b40b523df62b01b9701ec7ae24c532a1d2fe1072f7e45fe2f2ecc60e07ff92f4988e64421223f3b43a6aff6dacd2e5fc9c7a495b44e3f24881cd78911f3fe7fa211e89d02495fc7dd0eb6aed66d7b918fd4e970781f7f2da18273197daf18e96999da5fcde13a068c5193aae48c5fd2eda36f4b6bda96d74696b36bcb4d4a35fdaf5d7fd102ae42b2a0750c8f620b3b5af18fd347e4595b4b1bc9c6fff794a2f2d6b94e4b516dce99)
(br 109
(pk 5 16 0x2c9e9d6d29d7f47b837150d1b5e099d6f356964eeb92514f9)
(br 165
(pk 6 20 0x2ae8c33b33eed7b6a5e167fce93abe13f7d526a2c6cc2a04e5c5475ebbfd3ba586ade9d28b9f78a7ea277)
(br 94
(pk 8 25 0x55d0240aa4ae8ac912c8af41418bd12d6eb9d5892f91bcd2f4f8aab8c5136968aac4f981252e5b210bd813306db22f19146492b17181352fd938623218bd0cc5a94b59655e4c7ff1a04abc5cbc026df3a5b42fe0f7fd59a938edc62fe56b1629ed704edf3a55852774b0930a96d188aa924b83710596cd7e58ca8c495afba75268316d495cd521218c5917a584eeb7115c744991c833ad912357354bbe71c59d9a916bf8221dc5bd17fb10fbdb5bc06dbc22690930aa041456935d996418c47660da5ac68ca31f7813deb98284e6bfe3da9c9b3)
(pk 8 28 0x18fec0b11327b353915bc0e974096c3ee3a0bb68967a075be740f0a03d73696eb2daf789ff8c68b1e44da8de07356968131a28968f3d3ee5b4bca8ee5ad2cafc61c7d65b1d37414c6796d968ed4e8a5fdaf159bdfe5ce775c75ae62b8168a4e316b9bd27c65a1b01640acca3eb079476265947cd760795c741d7912cd4257349a778cf92d60dfedb5bb960a8b3d3eeb37143f1823a2a0425a5966b9a2a74a36f1d2063d6d2da4bc9d3a7a852e0c762582cf953a5d2bf622e8d67ae6a2bab9fe7fa8915814512ca2fb914f5451506dfede5b6bf1d48b9a1c0bfa981229da1b89c156d3d356960548d0e7ff155cd7e58f65efbf18c4f94ea484e9d32ab)))))
(br 100
(pk 9 30 0x2a6c8c97f24bac255ceac1a771d6c8c8aca32dc78647459ddcb3a65a55afe2871c1cea9269ce91434b3d6a54171db43bedb44fb9d41ab1997291bb1432f918ead91228ce05851d586eb072d86784c90803331e16df78202a4d92ba1bb64cc926dbedf54287519f7124c9b61a3f3bcbc02d15b6beead152f5135068c664f47e1171a943aedbd4068a01fd8c1cdd7bdb41a5fd14b4ead4af72f17f3fab7184463327aef1a4259d2db04ab0754ae66e524f93eede591909526fdea537422e351054bc1a820701d24fbaa43c0502a74f9438156cb4d6291f26ef2fe0f038818b0456294fdc6c31d00dab874f9e3b23e7962ae8f8b561f97f326198967a84a4b17f0cf6630e74b68feacbf8054abb74832280877d61dfef4bcc3a3115de1a05839a9d6f927428d3b103d92dab380e8f2fe0ef5d98ef7a0f28c4a3d1126e2b07874b60708906b3a904b73c9)
(br 90
(pk 8 33 0x13af304e64f98dffee27de64afe04c3f2246029d326babb44ca85576cb3cccb729113db419fa5cdb19917f51974a629fc6c70d7ea813d05b24d51694176c00ebb4b7cba89bf73554e45766f0eca949699affa8c215772840e6dffd59fec881ca5d764b5f3a01b07dfd5689939f8a515b5e7e6a0d34aac92331443a1f97d0e6aff06dc525527f82dcca519ed9a565f74bd1b3ffcc13c525f5cd2f374fbb5c3a4971aed1b5fcc9515d97f46c1b34bcd2f114bf5a3c35c741fd4a4ae7d6c950cab270fda43ff34ba0a3d2ffb3c96867)
(br 94
(br 184
(pk 8 33 0x558e81dabd2cbfac5c63b0bff5db54a5b7170b3ae1dfcb0c2eb8ac5de34faec9af5a0e959f269c09872f38c696efd581e36ee5b4d17ab2d5bb5fae09608ee55db57b844f963c534b7a6960b49add02d315a2a5f3a7060e85bbe7b9234b8a97bee1a5e2e619d9f23ad796acba9af2bed956d36a44cdd4120de6c715c1ea2d70a4502c751b15dcb3e5565fcd4564b0776d20d8e258256aefa849795a04be5dce829eaddc60f51ff1ed48153a19a95f773)
(br 178
(pk 8 37 0x186ff4532d64c8e2eaea26fb0ccabbed66a5a63ad1465978fb66f46d4645eff870580c568997f056994d574021f90ccab8bb435b9fe2f62fec7eb3af6c6fe28b1bc1764b6a29d9f78b857812ba3ef0cc6a49d2c8398874953a8c06d34550892175c32ff057a008ef8f53562ce2ea95b9e9f253b4b3d05becbf9aadbd4f2b137a36a3a50938b8ed154e0b3d46cdeb70551b4e74ff36c292cdb8222f17586f4d06c3f2d2c1433fe899afd682a9397c6198b5db4d1b37a8d062fe2fffe6a2b053e5f677c91d66a3b11b87a1287965fced7a685d7faca2aa5c5244a0f44b2b888e6c4261532c2575805132da2f6c70cdf75604d762da16b346246f2b145b8c0b774e805d5db7a992bb5b5f700c9550d138aa575db27)
(pk 9 30 0x5ff4c89b8a1c15023a6486b8d732d72dd40d8d992ee4535664874ae46e890e6a2f9aa66a5ff6967ca04fba4bec275ba2a1c14967fd4956ffc5c3d6f2054f935226fb8ae345844dfc765ff24b4b6bb8f9ea757dcc8bed64d7170346bf6658cc05f53e50282ab3440d1f74540a1c961296737ba9fba42fb519de74bdd45fe25875525a4969669687649ac53bd29653a7dceee5bfdc6ab24b4b3d068af2f191117ab1244abdc12d5d3aff452ae5e7a2595614d4231b7788a3a89ed95a2dbf97f2d50a8d23a1b9be76a363ed59dd3a0b1eaf8bf737184a24f120628dfc7691d1355d4733a70fb570e84ba5994c12a74df71a061b97d160b3b48153eedb64a4728e742e2fb076270e5cedc3b15bff4c753ee8da4a2b24eef914e14ab8a4bd72286b9222f7e5448bfe7cbb62b20978daf04b04ff3b7d915fe32e31da8d492f7dc318db7f327f702b2425d734bc5c7fc6c82ff5912bbeb11d8ad33352da15c65981019e98be968afb04ac2a9d4bcf93ee924105886f0e25559f255852749602db545c63b247259f7519384b22b936e3a5584a25ad0f)))
(pk 9 35 0xc5cf9018289c927a812a7a673844a3209524b24e0585ec5731fed6411cc71b50a2afb05968c4deff5b353e7a86516dd523feda0a8a77b0c6731c3396a8c93023b819865b7b56b99566185ed6fbf398eeb0faa2c4d3ad182527639dc833d32e367929a19d65028aa33a04b1b54a044e6b64962e6ea8a282d02336d0ce1e094f9e3498c75b110b78e455a4b3177dc75696eb3e9aa8456e582ae6a33a8bd8043a534b51693719dcf636c797837cc0ce7fe2ed76380c4ab28da2a4cf4f25a69fb6a9409f20968cfb8b64effaa4966965611564f96450ed725a66d2c1ea3755b46d6d0a317d74b9f293409f72d4935d1e1a753cada017993847ceede9865e2e3ee4e8f79b4c83094deea8d9e5460e7562ee2a33ca5e5a77321bbb69bbad5d79a36ea5a7ddf697dceec59b6906933e4fba04ee9d5cd2f068472412c3d5609d6d0706a5e5a9d2ed244a19d9277ae61169)))))
(br 178
(br 109
(pk 8 37 0xb69d614867ae46d7ddf2e552827e85c6108e756791b0323765331afc36e17f1c46a33e4fc24d79d31b4b1258ed2dfe13c46105d5314161f939c7298b98552c3651398d8e15e130595315fe59bbdb3a98f1b3eedc069d7f82e75271db282d15c5467cf9aa9d4be6f71559b0e301aadf52f6e241bec639b0904576014dd579b289c3bd50fd237eb4f3eaaefb29714efaec3f6134b177989cb98d8115dd579a9ccb0ba482dab5e8f083d417059aa8e9d7f2a6265b)
(br 186
(pk 4 12 0x2b92464244b6da94f22706cf39b026d7)
(br 99
(pk 9 36 0x1776dd62b04853c80ba4948c17a59ebec560a6f40cdb2165798242e09c736ced1b358962ed9b6661505078a68cccb7dbe5d6552814fbcd9d09a735f9618058fae0938faefbc5c0bb4b5fcdb2ff5d125774e2cda82ec5d3a04d651546d951799f132cdb6d3271242536328d8169cbf89c5712d1359ab3ce08d174e914d5c45cee3146cedeb1245d6960b6997c0bca31766a1d46dfc5fabafbd17342a0b05cbecaa52b6bc35c2e19d2d6640a4eda8d62193be9267a8c271cee3598be9beefb0c858ffd31f7bed4a67b5cedca69b78776bb4eac16a51db2accb93d8d8ab8d95b52da63ada5ca482399e9d1f7d2cabff017d6ff37cfb9069dc5c494a8fbe6d43f4d26d6d1db17639a609b28d3ffdb72d17866cd2fb922a1851a5edc1235cb1db0f4b2bdfadca04ee827dc1e3143a8c11d3a75ff82cde768b9b6ac9cb0a2db571b35f1daf36e6efc80b6d0ebd17d71dabf7d84817299e5f7f823a4afca874e3af5e26194dafe538ecd2f4d025fd04f2c7271ae3b7d539da4b3f3ac2da5705ca69be8b4e9aff8660162e46d8bf5ac6acb6dd98bb083605ddceb122e5f72ceda6ccdd72da7dc258bb6f1d04835b)
(br 184
(pk 5 23 0x65ca4842ec5de608e67997fd1b44f4d1ea57dadc6be9f1414d9ea746ba5aa8497f)
(br 84
(pk 7 24 0x335020312eacd37dd8bb24bb34bff0ae3224b2f376cf4d04c1758f6d17e75c6624e536e08d6269d2ed5d44cde69b2d91650cc4b270d3c912df6d71db55f962e1a7b6d62b881363ac8c8aea4fc2463e6aca7592c8a5c09f244b1db5d668d9f9578b9b776d463b29fdb5c51e14950fd25944e9da7173e68bd43)
(br 168
(pk 6 19 0x32464168b5180dedbd4262ba4ed7715c9ae4b09594e9f817137da364276d550616a7f8ba2f)
(br 171
(pk 8 35 0x6da4a28edaebb4553353b72679f5aac422e596715b1cd705ea5c60af52c7394a29666b4518b8c8363a05fee46cbdb6965fcff49396e2d36968a3107b8d1340b26da3eada2b63aa422e32fe21572d6259e8c1d9acf566d5f73ad6d8b3ac75a4ebbfc4472fe274550e6c6adb12f1736e7469699a8d14a75a7d6259f73ca7364888e4e78bd93f16d4979b96a197f7fa2cb93e89d3abb12e366dd51579a62e25a1c1e19b2aed36b1089e5aaca2f50cc8dbab4d89)
(br 194
(pk 5 22 0x28e6d2eae174083375cd9e4a39b8eb99fa62fda9162a75db5651b4ea95f67abf27e12b755)
(pk 9 36 0x1a5886e11e9e5f98709559bc16f4d1871c4b3ba36d56d329581744691daf37b2aca51b12d338a1ae96fb98f3a64d66f9f2eb1c28b2aca457f85cff3b5755fc5259f997c0bc8b3433091565715727db09ca0ec2eb384f62790cd0cfae2945651f7eb8175fc59b0e963b99378615991ba5a1c65c4166f9b0c2170ef4b359de8cb1c5cc5d478e173a5b2bee458db532cee9864d30bdbb8cfc081ca3b05b1dae9bfc4b15efb9be7c9d76e5cb8dc2b27e122b7155a91022da17ae5f04733d1b2ffa6325ac5639c2229d0954a86b7a706181696799b08137fadc8ccb20f5dfe6db5cc9178d94d77c9364e186ece5cd89c099854cb5ee3155ac406558091b660c3fa9b1915edb961132cf971235c6b13ca058b8c5e966306616a719aacc22d2dfea199702277dc2af5caf19235c2fd3d6de2f8e187ed8baaed63eede0b9ab6b1b0e3d752bfd2a08e2708b96ca358ac25c8fbcda863b3791b4e5fcfc559fb4957e631c813ee157afb6c257529726dff8c89cde7e353071b0c1edaed1bb34dbb817ee582e48cfcf9a931759b0bd357e42269379727a7dd1bb21f5366135aacfbb1f6d773a4d891fa8d96e99f2da686e35bd0baa72954efb9fdb430acdd549)))))))))
(br 167
(pk 5 20 0x1f6ab12c11d9514af3e52f0e97f413bd4e771de24fd17b4d4355)
(br 94
(pk 8 34 0x3b0f93eeb3b665adac5c16b72fe25b24f20b83b3ee3a17acb6956166f5c11c0b4624ff84a865b53936653b0588371175752f694f2db1c234505cd56fae5feb2ae56954395e7945ef350d2f7fe981f044912892b212a2f7d83c1424b6a1a0b5ea72ffa588ab62dd59f72cbff25ae1f75cbec0b92a934f1709412e9659c8ad46ade7df99f3d63cdaefddfe8995e123ef06996149603417327f72fe770ea97adf61297d762b924f65e7dadb45de092aba8d65f7aea952bcd2f7ff59ae1d24a5545652f6fdc2e95fa61af950fa657a554a5fdf74e45ada97aca9cbfe968bd430941b326c5b0b9f65bbecb96f36e89f71f7d72291bffe418754b6624cd94e1d5b85eb0f5f75f02f76325a425e9a97aba77972d717214eea276aec923dfb61a6b893f78f73)
(pk 9 32 0xd52ada25ea9dd4e54a2a9d57c5d92ab17eda7efd30978eb60504c5ba22d8096dae80b84b172e54433adfd96d4912424cdd50ea2c05aa65ae5b651cf17069dec35bbf49be59f26b172b33e592c7358c58bbf556b20d54d5caa0fa312404eb5fc4d8054ab705cb6a56ca9a7654169eb9fe20c9b3b7e8165e6b62e4dae4b35dd1f1815a686955b24b96df582c790a75dd85d47bcdf69b7e8969a9cb302f1e38b3eb1dd24f594d34a336f8c4bf5a6a7ae805d75b9588aeab906ff234f5b6d7c93c972fb62e1704824d217c312f5fdc619c34775561afdcc77a6caf3182b5e2b7fa3de65fcc5d56b6ca82d32fe9608bdcd4605fcd36a2c5cd6b27ca286f55c796d46c700f5b8d765a7931cb58ee68a4916f5cbb6f9ae19d132d35a8d658e67cb86b7233ae73106f2fe5c697dcc94acafea2d3cf9aa510d17325e5b52aca8cb6a906c712bb4b8921ae46d3ccb513e5de0f3735179cdb1c1ab27cff837804b918b1dc65a0d3c9daa217b9d3ada16d12aa6aa5426bb1a9bd5e3ed92ee5c5589a772332d45aeef4d97d974b055ebcd99e1d4bc1a6b7fa4879549609558225))))))))
(br 154
(br 121
(br 131
(pk 8 31 0x14f578734f8836e308a2cc32e5dc3b42dc5fa69ff3fe8ca3e140845e175febfccf459fe2347125c2a38366f7d939c62643823c63c87d79167bc22ff589f6f5026939147121e34e1dde34c774578e575b8422cd63b5e77bfd02a3378e47c872b21dfb3a0769fb5aae7d8ae8c84dea776c9d5a650716bbb7f48e0f34ac4c8b90ff4d0e39378c9dfa813b4e99c3d4ef1c8c9dc34a76d9ece2a708cdb7bdfbcd25a127787daf4515a047b379dd3a0f38bef647590255facabe6a261999ea187cb6d21102be5e22b0af913f18cdd4eaba8755dd6120ddb03e985f835c199e8a6f7588c11ea277f9deb2e1c91461e8f02ffdaf08ceb8745252c9128d60e56d1c1ae2fd69ec91db964b)
(br 167
(br 99
(pk 9 36 0x14e6f58b5e5798d944f56a2c315cb52667b1ddf63396bca68fead2a578ad959aa56ba3c2ebfd267fe3a895312162ac245779858383fab6454e5ae5d35d1e6329637f5e393e9ebbe0733c5963479dd8e650755d9a175ae492a7fe1635d6b975440b039daaa245ff07301d0600c5bf4fb8abd4caf35a4c3e0f657ea2d148bf47bfd9ad7574de6583676d1ce16bd14b34ef6b8aec8a9d1efdc4e2b2dd307e2707bfd96aca9d39025f8975dd44a98932e9a2e1c1beac0eff33f30e3f47f9a2dfa4690693642a33a19ea3706b4449db302da76351ea66b95b4ced2cc7dd7d795e6b8c637a839926a70e33f32a2da99c94e6b8882cfabdc1ed78c70e7bdbf80d3a8b79abab3cd0ac41b1839532a6c71e02ec413d8bee50cfc0e11b21dade59ffe6c12a2b345bf5a69d2c9f8694e375e6dc90f09a860d9af535a2bc5d35c0f398b0fdaf3a15ef729a46eac0e8f168fba9c72a57d83dc2930bb53296bdd3ac61fac92333c396330a9e81d7ba75fa8f3dea9a066c7d9daa5d73347f1cabacaaa9c348d87f8ffe124b)
(br 123
(pk 8 32 0x3665b34c62b629e57ad0ff1c8d3d3de32eae03d6a1c8355cdddfca9d90b5973a5357b8494f2a01a1d65ac6b95e19adc30a71323c090e3f0936725286e7bd2a6e8364ba69ac359318977739437cfff48b35cdfd0e3e634081e636bd4d69ef9b1bc7e7a92639371631378ae3183c12d6755dbc018b189a4d6a318e7403771678a817e9faaf0021b395b473f45a91e6ecc3ba74c2a7ffe0fbdfa49408ad42c67ef13b594d917da9d14886ec70e3908d144b35c0dfbb346f9385743e5322cac77ea2cee65354c4ba54da07fca31e54d0e0e0183723ed8233b49312ead5181b010f03ac848825badb5112ee3825ef69eb31dffea926b3458a9d5ca3fd7ee873de3f0fc1d1f3669639dd869db1)
(pk 8 24 0x28cf7d5876b7b7aacb5461b12e83825ef02d268163a86aedb068eeabff34f036ff0fc81d6203ef889ff64d3d56112d7b5446fbe12a506a4737cb4df530a2ffe874546dc6dca98469da61bddc5a6b01ea84acc04ed49aae114eb6e8e00eac65bd6987cab4a4227e00acb0c222cd5120d3fd0fb68d8fe2c51e4ddf20d66ff018de22073df36fd03d83d4a1f3b56b729d22e4e1c7baa621cd702cfcb296a742325d70bf40c08cc606cb4e438595307c1eabad4e82bdbd6ee40177408b71cabb580210b6c0155a2ff4ca794caa9bde00bf58eabb6d027bcae54d8e2347102a755e1f0c3f6061c351b04e870d956d2bf2174dd29a41ac9eb1db655c1b127bc5a9b1106d536c1aef88b84457459ad658eaaa3a7537fe4b)))
(br 123
(br 175
(pk 8 36 0x51b3518c5141b31a1c1efd3d799acb618e9e15c5a8ee361b1c8f54df60f5298c4953898966998ce4c94ddbe538bdf8c2ffc12f8c0e696fe91cde3dc25f65b4508ca3ae7e4ddc6eeaa452072dae4db51d6277318fda7a9f287fed8595359d912c7ba2972cacb16d055fbacccb07b5c93a54526f9961d682547778499db2547706113be554cde8aaafb3bc7c110ec4917ab171844dea18856a62d8736cfcd27bcdb6b256c94bfe51da6ee2d3be9e07bfce33b69ae49b1de8ff61ee599b69f5524554915a8e5c80392af)
(pk 9 30 0x6db5d366f8fcb4175318996390effc39811fe934e2493a265b07ba483b289d491f0f7778df8a2e55e1ee3bd72db0272c78af0b54d8e4dc51dfae98eeaba2d5125ae1f13b2a0513478784e636522bbc42793a647a966c6f878065b3a1da28392bae1cff9a6ee974db3488cff0773a65a8dd4033af5d42ff50c9686e76a2ce5a050dced0953a1ecc9d8a47b5c3f375902cb345eba284a8accd8570960622517735db60478b7084a75d4ee35e6c251332dd64b0fad3b56acd3749aa2383d94d5761b1c7e0da8686e4985a3dcb02c4a74ef635348e1de52e4b3066c68f07fab1cd654ec994fccbb60f8f75132cb5d4cf05ce876c7ae4e14ab2988b806e5faa6a1013cafdceb09a747ba3cb9d726e29534577d314e0612f96b211459da7743770ac4a1cd838d75c81c728a75c8e76936d3ea0fb9753167ae72e6c2cd71da3ed62bfdb5903ba84bba48b30f9da92122581cf5651667b25fea340d52b))
(pk 9 35 0x63c57eee589d373290a5c1abc7c6b658d885bd574ea1b9969cca274dc1b37a1ba859f953b35530f2ac4c39ab07cedd6a53187b8f08a9394ed458e52ad7a265b05b8a9bacea9ecaaf51e59a52a88c25b3c1fc91d8735353f10e7a87b00d3d91556d70e86e205561eae75f544cc64ba99866a5478460b5946c96492b274abc6dc712b24838490d46d3308d3aab1fa9d16815b89dd456a9ff853f555b0d155496e14526f08c167a94f65374d63b5247654d568ea50ccb6cd6bdfe39d7049aaab648e4a5bec7611a9d6e51ea7c5d5de08c0f49a3698418eedfcd23b564222b2bdae634d9871eabe4b8cca9259779cb6783dd13aeb8cec0307d30f7e53bedf880910369f4f28adf62d57893fb8662766bacb669891ecef6bd363e24adc3c439eea914253b7fc2d093ba484b477540ae4d38751c0e0f318496cef5944d4a8f7d825ef6e48d172de7a0ff4edf8bfc51eaea669c5823a7834fad792e8e53340baa8c23fd))))
(br 115
(br 167
(br 125
(pk 8 26 0x1e6bb5b9dea50463d0fe3b2ffcff9d276ecc195e6f94e119bf156e2d0524e93cfc54eed8e4e426c61965f1f039a9be11add1604eaa694a4d13bff863ee75f32d33d8eb751c27a98c73a3f13f9c3d1f6189c0eff2dd6d0c5a1ff554c0617402776386c274529a52ffca8e713cc6535fc9a43c1f3edda77eb548f638fd8f7f83cea16a55393abd9a403763b2ca1e1914bfcfc8f5ba74ac3184c9d5a2771ea8f7d2757f9e60613aa78e3fab)
(br 98
(br 223
(pk 7 19 0x25433c7c4ee57998e2b2277c392a3317f5c49c3bb48b4a7efc2196052f4dcaf33db886d5c9d9115fdf751faecebbf81a5679ce8578a01d2849bfb18b20612bb771156e396b883715b899edfde9aca061b0f1148fb222bc1acb28e1755baadea443873d5649d52d79b1be3955c4f08c174a8fd3ab72fa2836e2a949bd)
(br 67
(pk 7 17 0x4fd49c3efba917e9af3a71119a8a98e43cc6ab9ac386b54f62bd0f142baab0955536e42665bad58d66b8eef50e6ad4a768f66aa908d1554c21a03d5e1700661d4c9c1a43d52a6833ca5a8a9e8ba34a9e54d2ef51a85df2438c7c26a4baea4f)
(br 249
(pk 8 26 0x3d36d713a0635ea1213c382ea91f30eac650f1cadd055bfa5ed763ef0d833a986579aa641bf74d86d764f2a13d29148a55f8e7781b0f84e99aacd8dfc4870b95ec60c6067c9840e1cd533adc233bc9c336ae26ba61e743f31d28f35d93a94d6121130aa52e235aeceb8f546307cff9191486103270adad653aab140fe6a0c710fd71dd3a2b01bb5d16b2aa6908b9c2729149de95529558dc8c7ec8a6ea4aa7783d761f97236b8ac83147039b638cbc886c1f4398c6bf35d9ba9d0cc4e170a78a9f33cc0d4ae46ea1a7a7521c3c1f3909e541f3ef21ddeb77121e294a9505bf75084e1f5328e54face81ea998d560faefa868061fd703de6633480d03426693d591f1584826aa952a452f36fe769e906aea2f1586dc53b9417015)
(pk 8 23 0x17b7507ea6779d55e34bf70f0fbe1ca5d7036f3374c2a9d752131f20d4b94d77987c1fbf8c7f34d8f63f21c44721ea4cd19baa861ae6e39d6a9566c9da98f9e6ef1c6a89a9b3bc17a51fb158ea700c031f5382f0e7ef08d7a8061f7ee7ee1f5332a1edc3ef15d56ec79d1a49b0daeea9395cc612223a5ec7edfc27578331f5d81b3ef21c1318dde4278e41bf70f60fa51e6fd271f8219b294b3d749b5d9d7cd8619ce9884ca0b9c5961884ac9b6354c9ba5d760c5287aa6ea630d))))
(br 179
(pk 8 24 0x3cd76753a91aee06feaa66103e3b0cf4037ab3ac2629ffc361e75f87d09c52c300b294f760dabafb2be29561e09fa9d47d3394eee3088cc78a0d866757aa99d41d9427ab4983cfc0f01ede3e242b8fe6ca733d5308cf4c7878f0483d362ba3dd41a8763025da17cd6532fe95e12c732eb81d29ea50cc4f713bc2e9ba0145319fbd4f43da8f5402f2776127709e1dd5c44f3d54d4a13b18343f9c875397ceeaea6d1ee2cafb3180bfea1d9eaa4dd1cffa99533d8afffe284e33db)
(br 188
(pk 9 29 0x1bfa3115a4c45223206294d33c612b50cd23118dbb5234d52a47e31d922184c6306bcc0254b79271efdc831255319a4fbfdc6f82ac355b5cee6b72c8a631119efb5340a4af8a52c14f7cbaa1aa8ac22456372cd6d70797c0ca76b84a0dfa3187063a3d49521770bd03c4bb53160ac12170d7eb5cc73a799eb6c3631b6d14a869cdf6fd798fc54c985c4d07aadd32a0e6abf47e5507ea6d9169d6d868aefe41e3447629e073187e4a6b0c3f1f786d2a17f431161be652a875f9b6b26184c0dabff3f73f7a717debef315ecf50d055cb4373183d169d39d099a554a71260e640f9b0dcb7e87e0dea0fd4edf8b0923fba866f18bf44733183409bccd9e740d0982b0e54a9da687286e08ea6c95205e9f890e1fa769ffc4ba390f79c170266b4ebb44d229c334b8b875c7c2ac7e5cfe603720c03744204dfb9a5264a9fadc7381fd5164430299d57319035653b0916defd5505e1d3a026030d0abf502974bf56ea781553aba5266f0d23e2c43911c0c7ef3ba41bfba74870b88b6b438e6542b8fc55cffaaa834e96f4ebca556b704e293f757ea5ff0edff45219bed4a1eeeaab87a187eff75db27)
(pk 9 28 0x1521e7ce6f1880526c619f532bd6f43026cd6b97c7ccd2a50ecd49b181e2956945dd5db0f70d8345f364c7cf47ea99ddb73620e54be3d8468a8a984af61aed4ea19d4fc1b0e53f2dfdfbd433d17ea13b8348d51d9e6908e60f0bac89bb533a8c7533ba1de6d8f2a1f82663dee1faa7b607b79380d83e1c2eafcabf2bc0ea1a95aea9e90ed870a5c388ca98a0fc99434a9e89f6c05281679b9279cf472a4f6170e5c56efdd2a01794b1c0f18e1c4f71335c42e1ed9a0b70d0c1fb791cdfc63ab162966687eb8c6a1a8e3d9ea4ccb4ded8a3826292eba47f238f62b4da9e94b72963da291654aa72fdc8b80f630f8cc6395a28e4f5c21183c1c0685cc71e295c5d20b50df72395e4385d47247390cd1eef18d020fe3fe808f0e53af82c2349a8e46aae319df14f4d68b6fe679ef02925d70bf56eb24e6fe03fa536935dac938fd4a999e85f3937d647cabd72ec1c5f0129c57c21ca1d335391a1a77c9e1fedf50c607d0e476d8721699933e118e9c0f2b1bbfb89b639552b5c0e8fa98195372d3322fee668f81bf6770377f34b0c90986f3e9229f9cbdb07f5c7cd913dfb3aff)))))
(br 169
(br 156
(pk 8 26 0x4a069b848a2a8b0e3526d927b9eb183cee8a4ba2be72fa6e71cebee1fe18c7b6079dfd20df8a35e37dd3ab403cf75dbac81d17091455161c348740a2d58cb4084882dbc455281e11e76a957dd1c2d7dceea3a953ae9019de958d8fb915dc57fe453061f83cf7a71bd1b052454778af96fb1dd7fa9d1b02970a2a8f6e169e9582c0e77aca5faaba66814dec85a5640c3a9d6ea380e2c2b02cbea715ff96afc92a91e2bedce4515a6f0e1595c0b998168ad4dfddf07123c525d3515b06457d8bf2d695d68997e4ac07b25f7f82e2af9)
(pk 8 29 0x1bc6f31ca79b868563bb77c9ff3ae73ce1c7b9b6fb8fc1ea5095ea6619bad42b777df677439379dd72864ec390e42937b84ef335f26e5f45559dd16122b43cd8e58c3b1df178c22d839a28fd1515afc9dffea44843f3b71f10ed52a74538df2393b8c70ee27de77c75c54da547b870cc974723b3d54b8c8e21caf7f056d7599d5a3fe2b5009d497dfb9af3757517bed15453e5433ff88df6e06b51c9d66bb2516817ee9d0d378fbd3749b0d15454dc38663543a2bbc2b353bc7219b18ef0f787318e5268a246e98d8e0d45425e69b35451c94f435a50d0fce3e6b8fbffb0d2a1fbbc77ad1ed0cdf4798c63a39fbd27f9caad6f1b10e45ff51e75c49de33507))
(br 157
(pk 9 40 0x155b9014a9d022b84886a281a873e755ce5b08dfaa026a195ff7959157e45f374d8fb6f878df1bf02b63671fbd35270540f7ca1b420f7ca65a6cca7ffbc39b96e95734cd50d2129ec8660d6579ee6ce55d85020ae09fd86bf72d20a96d5eb3ecaf1c8d27528101968df8a6b046a996fd5ef0e75b3f1c55738ff2b7f2bd42310a1345eeb5d81303e6e5afdd8e9b273ed4e97411bd24c690921bc396b7c485844529387c72679a16d535b4d07bb2a370dd1513f588187e58df6e876b58250efb613d37425c920596639d9c184a2b55ccb14eb3b26f965b4e0cfcaa45578745fd6a55355385caa3b00c0a7889c57aba07c44dcc0a4c1b38caf271cfe75d2ad58e7aeaae2956bfca2bf1f451d813c70b6af55df92aa1ba295596b229b899544e82b9a55879f65f1ae6c791363a3c1e3f95870beaf1d9966a0dbf4aa230b9c8f330aa8f78729d7dfa65a858e6eb3497674fd0ac53fdaab835da6eae119962b1c24df75a1ba85e70e6525d5f088e6e97d9ab6f93282e7107ad9ba19ebe87952790e0d9ba3764c4f0bac737c0e16a5)
(br 156
(pk 6 27 0x114fb86e4f38669d2f9b9ea1bed6aa84c9e591521638f915b975638e7f44500d4e7a0d0f6ac76f0aff72af5a26358f22d5d4a35074a8f977873c21c85873feb2b7)
(br 166
(br 155
(pk 9 32 0x12e87bb290edf668149f739ea9552e8c4aa658779a9105cef4dd69550e11c8e1efef0bb41189266ca033ee7763d1ce108e43995fecd48eed8a8ed3afee846fe11df65637cdf817244dd66b1dae15f53aa5d18a8eed35c0e6a398cbc2b29af640a342559266a1b1da68d58ce16bad9affe40b9d4737cfbbac534e14efb814903d5470976968d6a80cd3565f7360682376ba9244f554d70ba1c11d338521daaa02fb2dbac069bb1c239cd95e331aa9c5670ff23ef332af436695e53878669b266f46bb58108d64ec7689766616abd36eb06d52061c3bab8abc3c5476ff823846b25f99487769d6762da735d6d29e656e90ea7e731dce33328ed4ed412d53ad8c3b0cd42937ee8a40a53775ac96d55de17f9a5d8af5a5c8edc3470f4247eaab65a6a99cd94e55ca43895362fd155929ddea382ffebe328f715a149dce77dc6399947fb1df4e0ce2a738f7c8863a397e019db539ca3b78c4a3a5d0474547ba9cb60523b54f68bafb3c0f72d578ef28239dc5603414d39550e232f8023f7792121cbe3b15e394e052125f6311091488eb86fe3bee196dfff18e6f88cd2fccdc19a5265af315e230bf717067a13477f9566c12b2cfb630137dccad62fbbccd3b3835b114a0aa6ec757c3c5)
(pk 8 27 0xea65bcdf6eb30a8ecf5517ee1391faae550d24dbd642eddad75c11c0ffd4554e118b6763ee2b30bedc3145ffdc090f5531f114ed547557515bccc77dffc06bfdced4e2776e1af5515f61efddfe33eddc206f17c954d4af2f849831d9556a8650f89263beaf353cd9ce37ce3e657b5cc20a7943b775868f5063e5d6a68acfbaf739daf913acd8d466484eb099e6ebf63513922fa8eaaeae317d6ec92b9d))
(pk 9 29 0x1ad416dd70e653a547bed027a33da90e764f02ebeab14ee553b47a94b922153844060b3ae1c0d6a037ed8c6b5b1d64fc7252aa778a2962af9e87ec9957c88a45874aa476fe8daacb476b72786c0b2ad86c919e25719851793ddf55708454e0149aed16870cf0a587efbf7ad3cba43d0c43d0d7cf3442a719ed4fdbb27acb8554343505dac7596fa40c6b0213c446a815f21cf5671aa265fb71ab7a2d65c27e8d9dffcfb96e01adacb7252cb97eee14382e552d8fdc261252558733c227de28615296c3f2c98ab2fb5098d47459be0527dd6f4edfc5b6398de6b4761de8e8ad4a77d82f4316c251892eaac1a873bba5df7e8fca5b856476a757d491432cd2f32d8f76fe32dd6c7e987478fde93483493fe5c6125a75a94fcdce49e6c6f917e2c87aa45fb279dcfb9db3a3fdceab5208e28a9fff3229d9541a1663db8ab09848af3f2d49825a6943486c7f10037cd138706c9e5f1d9be0b59426a55384f3f709dc53b76a7fc7bb9d1b7df50af3dd9118c6635fb5b82ceabe8a4879553a263b7fb89f739))))))
(br 109
(br 159
(br 125
(pk 8 26 0xa553afc26c6a74918d68ecef9d745f5e75afc22e33ec7b1de53fc463fd7df23ae3b52d9846bea675678d75ca1ff7ef1347b8148f9538f276dc494eb5944f9253ce2af1d1347845763d9bdd43f165f7554cde752fd4a61275e4ead35c617e7e75ad8f9a11f2652fde4eb5917df29677ddbfed79af48d4e46bfa9d524cf575c657a55339d729d4eea2a53cffbacd576351f0e63d6e4e19ef231925ae215306fbc7719ba57a5433eadcb29a419bd47a96aec3ee71eea8b67faf877ae1f319ab9ca58f6b9)
(br 113
(pk 7 25 0x2676aa9adcb93d05d569b3dd2a5b66a94c6a92a7ce89a3c3dd533904f95532d8cf032e53708d6e6b7597e0fa74176f1831fbaaaca5a6f5c39c7b893286bf7ba4f23f0b9ac397a08ca81711aad53e208b5de7fe14a7971678bf3ae6e9b4581ab9297fe4f)
(br 114
(pk 8 27 0x1add524cf478bf3a5c93dd5c68b0fc8f92e5173a55c5e2f93c76ae4343f2fde75a28beb1d49e8b52c5167888be27819c6d7770135135b793a27952885c68bc238e1da5f1fb8c9e2bd0cea1227c836a6479e66c752f93cee0b654d9aa94dd71b1eaff8f6517d35cab0e6bcea3fec654966aa9c8723b8d7a844d68bff28d53ad4c9c79bbaa9fe4f4da9c7613df22fc584f5c957f6579563cffa9954af53aa68f6fe217f0ced426e46fdea54daaca58fcb58efd1ecfaa9351cb8ad9fee2f3639fa52ffb79463cf2711daf28721df42214622edebae651cbaa2905aa4cbfe79679ae645aa3df6117eed7a9ccf35c2fac3b3d8d2a5826b06ead7aa17)
(pk 9 22 0x2ec2438e0887de4485ecbb2b8f3338f257b91a944f04fef1e4f730aad3ace6639e4f7f90cf5aa91395ec475d96d947f227f79ae2799a3e131f50d8ea55baec169989cf21981f60ea59a89a3c5fd715e72d21d6edaa94167dd124b5dfb826551e691ec2313cfbe2dd0d63d0151cdd543278c7fbceb12252b743ebb26f1e77ff19e3cffa3cc67598c92d7c72ba792700e730e5ffd6ac6acd4796d94b4171c89cdd5d8b6af0ff388f15de52bb66f995313c27d59afa34cffe13e944cffeb61f28f5dce249ee79829550332aaf89c72f4d32dbfb1a866b9e47c7a3dea7ca747bd4c279984ffde136aca35b5a1bb454355849e52acd5da7329afe44e390fd748735e578fbeca689cd7513ca9c0a44f7db1a26755b47bfdfc88892519d4cdf6fde95091fb9c2302913ed9b6a2fde77619b))))
(br 101
(pk 6 28 0x657513cb946dfa0b9e9f5ff1b5db283424f5fa8f1f82eb22e4f62a55cebe3f49f4225d2707b6d923b3ca6df2d70392553)
(br 125
(pk 6 22 0x1ad5bed4a3b47e3aec835101986b411dd25fa98b4bb7973a2d55b9547c7228b524a865b6547a2dfba955313c234a8edfaa13d9723f)
(br 131
(pk 9 34 0xeb29a0d0973ac9eaaee38a16d2a6f74b8e29f6abcdd6636fe538fbbc79d1d695626d786fa745ca51d83753887d96790cd911d31555657679ff389d945af651f9e515fec37deb9af9a076d85f902aeb6459a57a948aca1e1e628386605b52888c75e5fb3abbc870881bc42372d4fae3517ce40e51d735c398af276b09c42261ab84d3c8e5ae874e6273a83944a2f2fe7a426833c73c8085bae13fb824d5ba639e43413760475c0e0381b8e9e07969ded77da7374ca80dc1baeffc04abde79ea955a799608c0be2afa30dec2d3cc69510a95502a5586e77a84fd116bb9659c67c8e33dae16fdc0755a91d8f2e46030762eeb9fb94ef3f68637a8ea4e79cd47305f11c7cdb669ffa3a487250c7da79965439e58eb74b7c1c0521f2703c4652b74e21ac3047461ba72168f7e8234e659f2db1d9ec0149f287367caeb3c8fa6e5c8ec068f6dba41a07139a8e4efc9)
(br 135
(pk 9 40 0x450346291cd6a60155b8cb92d5d967092d9293180755d40dfd03565bfa94b386689a550efb7950aae3cc621b44d7fd09aba5a632298cd350e1f945e8a6a8b6863b3e86674fda540d8995e74ad9ff86bb2541a259a1a4a55ac8866b2a754c90996f377f59d2f274d59143ea48aa38454dd5a8b54870d24245630cccb79d48b5ea9d65feb754c7ceb3f21cd5148bff3606a3d156fe6eabaa1a8c3343a55f689b1cc6eb51f6c6bda2e5f0f8fdcb43aad573561836a6e3552abbd1e5c9381a5542665bcd8cb6dcb8cb92bd4e8f4dc7627099b5a39ed4c23e7147a906e51530f85f953531da3cdf25d8a54c9c8ae7870186846a1c928e4df3b96b2a90961ba515648385a0beb6a9ab29968a19a9ea58efb54dfe3e4ddbb0dcee91f947db64eb877ff8e77a590da9bf542c93518f297211b5f8850ea6ab29ba19b34f4875b53b9db6951da26a52e5420b4781dc4a9939ec649d516a89ba26a36798d2f65b52b8d77fe55769a6a9ca5fe5f6539f8bffaef3d2aca8d2160f3cb6d36e24f)
(br 113
(pk 4 12 0x538f9de4ba60c8b56a9ba8e4230189c4f)
(br 110
(pk 5 14 0x1d4a397254b5a89466c9b778bd72aa6a1a55ce27c3b3525d68b08c7227)
(br 155
(pk 9 27 0x146f47a3bb5c53b7d2395e67b7aae3b17e5cf48ebd2d76151816d66bf1156f6ddce923d1f75817140b35c2d748585febaaddc6bbde21203b5a4871d75a199ac247c496ba6feceb570c707a737749e709496ecf453b4d6077affca3bb8ae68e2d81cf6068bee28a077d87cd5ae92653dbacc6e7870a98fd1e2c2bd46af5d8f8c88fd1cae4842275126307c664508c263ea2d2914a2bef34a25acf22b0622abde46973a88375c7de515eefe251ff3af48f260df6fe54433092427b559776e0704d31b355757abd8c4de7a46804a3a23bd1c0395eecd21a4459aff18b1c576badc35fc9d5f6771edfc82d6e8ae22451de40389c728fd59ae31894d348ae26a735db06039dc7bab156f23cf551dcf91022f2a53bc16d751add56a3ad4935c6a3e6bd1c5f67947b716e28f6b2ff55bf903cdd5)
(pk 8 30 0x2aa499e1f3583d13478e5fe0611aaccb2ad1c0e8b3d3832e4775573e8460b72ca2e6b3d27a9c7b04972d6aac2343733c4ec777c490ff53a83adc4975d7115d2c73b5247b6f0e5aecd5d834b67a8f2526793cf4d11e4f8777884e97fdcf5590b51683df6e9798fc493dca8ec0f924eb767ae3458f755fba55ce123b32dfef313c7f3625d0af3da668ae3559a3e633d558ec236bbfc13d56ea56a65a9c67d1c4f38bfe843d85a2dd20c7e3ae8bc4e52c3add9ab2c85570cdd63931c03fe00a0c0321da8398f4712301f1eac4db566858bf3c4be1989d375790e1137883951c89d686baeff3797caf09691d337fbd53fdc59a658eccf538fa4bcbf553)))))))))
(br 103
(br 111
(br 113
(pk 4 10 0x3ac34047ca977bfc8b66b2e96d9c3ae07)
(br 155
(pk 9 36 0xccbdbe5135d9a433908ef11a1d6657c566b5e31e550ce90f1594b15e0eea0fbdbfb1b21654dd66faeb01aefff3ef8c97b3e97cc6b651dfeca113bce0f923c43abfccbec1eca6999bacb611b885c6e2bef228af636a2ba1883beb8a8f0dc02cc99efa0d71a6e3bc465b357fbae8c6511eb8c62c5f41c662d25d1684a6cb6cb15fc9a42be2f182fb1c5999432d75a1c24f97d2665fea0b57dd4dec75d91b473e8c51424c64840412331c55e63594db5c668c7c3dcb1794dd581881e2b1a910471a23a8514b29bfc08ee541bb21059a4d35767fafbcc854b26eacabc8aca1b846451f0cc5f8d50ebe51f886aff7152beaed81515b5d475905d1a4886ec861d159a43be4122d48a11a4abf4cc069efd6168f83e7ba29f394336dacd135290554a9b0ad0de8a283866acc71944dc18ad376bcb611ca994641a6e96fa4070b047c4f6711f5aee299cc66373)
(br 99
(pk 8 26 0xb9763298e66b292bc0a5f459d768e64d78a45f9aebe6bf585f490665536b35db340a416eb7d46c1c7d46e3c05a4938a507452797d823bf7059360d8c75df25b0f75c331f6ec5f91b3e91a5fe1066b66b7311f46b9a6d760d17e5f1f2623cd1ffc5f6bcd5de32216655d0896a475da6e0385d132ced78bf7d3fc178f1f49c8f779f25b17da832fa3e8175b3c6bd9038ad48b836532ced78bf759f2bb4ba192fb6c027c891cca5d87)
(pk 9 26 0xb19b0951b8c69bb1bf445b47057409835a02190294786803564531933b9a84492b05a26d7a3c409be1f3d9bc6331dbf148b3a6b06991ef02908b8cc7a79c68105b836a3066fae7c2452fb84d41ab9eb84e9937dd6d79f5ae8f3ef0decc0198d4211a1ba4ae7c42498be4598f606630f6d52e87b0187b4bae74e8358f570e35d0e92c700a944e5f6bc7b0cd133ac8a2751d6a262da563b51241c7c893ae89867fb98f2a70b3c52c527d57409b215daca2f1831aadcd0041c04d8a7b9180f8f2a0ffee6421f12eaba6ac70e31a550fae64254b4cb1a269ba6705dc62b59069478aa343aecd23d87f881f60ee6237fcb8c974f4deb107834d4d289a6e03773a6ceb27ab1ae9566e3a6c9ba20d5cc4e89d9bc9b659f6d65267c52ee8daf34b1c90947a4a57c83645812cde4e1b99d31e24b7c0d31045652ea8e2cdd69bbcae756045c60452786cc97533aec688ec84c6ab5cd3a319b0221a0695c7d1bff1d3fe0d9179c97b4a447c397d66b264327b8b21bab0b4372a35890cdf6ef))))
(br 123
(br 114
(pk 9 26 0x6b4404c91ba83b4c0b69f58a5589f7214ddd654d0e4df923453651a8370cf5cd752aa6f30cdd66a15c1d67007a98acf2f8c8b11fd2a55e9a8a5d6afd3771879a6d77de53f43e62a1b890ebc38e34954c3cd31194ea99590f731f202b3a2a6be645538e11bf928f9e425179a5488e79b1c365179a66a3c312381172a0dc17b323e664f39d02c661b90ed6924cea9dcc1ff245fc8ca3dde3295f5d368bff04bdebb4e881d8e36777a75248859a8a54308c9cc369b4796f9dc251cd4a99abf7574d346299997d86e81c50360be72761ca9f517c0f6ac74ce8a0775a5d0662b3469caeb03fe8becb730ca89a9a63cfb21cc94b533efacd2ef0cb8cea936443e505a66cd08d2a7532b299d3a8ba64e515498f4769f138cfa5122ffb1c8f32dffd45f873251f3a670888a0e99ea4a20747b1da45f9b8d249273f545fbc4d35b0cd26581caf5490dc9f4c1103b4f88511de6699ba17406e57b35975d1a4a9a27532ef34cfa19bcc1e6789dc3d617)
(br 117
(pk 8 28 0x480a36072e46212354a1cf1cd64685efa845468b134873bb08c018a75270bf08d49210906c3ef345aedae89a3ea654f0bf7204a5010f07c49a9af88b5f2058ed51efdc9ca998f760770bccbe4689c23144911f38ea54c9d69726b98a291a7bd161151a040c3dca9f38062da98130611234f784fd5fcb8cd9022f8c93ca862036cb237d4b6b48d4535b884bd35cd665b89242dad3591ac75d80b483e9b090d6b407f426ce9ae9d273e74dbad1e11bf6cc31ff)
(br 110
(pk 8 25 0x26cc7b30cc38ac877d1f52a5127ea06de91ecf21c65a85f33733e66652c518854e7294dd8e2724267888ec89f5361147b8cb9ff09c63ff4ba3e4df375fa458172dd51353a8c7fced992e8d4adbf93ab465c548bf64e89ccd4c2b3505ca9b1c1bebce453e844235dd481753a557343f1389339ab2118a759aa3989cbe7b15a66b990d29965fa73ac48862a733c4e5f713742c872a715be089be6434e2fbf22e2a35da6cbe6bccffc0b7172c1b50cdf69becc72f64529c5eddf7d84881cdf09102b533229cc94f5386e31e9517b0ccb374a76318f34f44e9de721b9a9537c9a69cfb9699e97fa8ff51b1d41bbadae2bb8df7664522ffa1ca915f10922f1ccd386eea485d671fb2fe549)
(pk 8 38 0x205ab19953b3514af44ca9d295369a3cea7625b4781da6e23a99490cd19d6ec1ee192a7347d6b8a3c6fd88c74a8ab2c3181fcdc4be8aa75d85893fc8a533fb84e909fa3dc17cb0661f2fbf59a0d9eeb8cbb336c34e83e3224b989dc564573f26d447f6626d535d34224e269adc8ccb1737682afddd6fdeb2d7599eb2a36c34ce9dff34dfa171684ac4cb4e6e2a9690b44a49353813d5d34f791a288fa3cb607595d80dc90a7315b4c4e46f5519ad86b305d3a3f367e71258402c7))))
(br 117
(br 101
(pk 6 16 0x2bf452490712078f8c64e54e3c7955c5653201f48be1f5dacd97fc7954d2e8bfa6c977cf4b9)
(br 135
(pk 8 34 0x5a35e7385deeb598d41d568984aa4af4a82c2365c7599141c5bc22fdfb99e1183caf2942303c0bccd2bb18c360098c174331f34a9bebac03b52720654017ee50047ca98290d71de5242da9a6cf2a944d56f4cae74ba355b4795254d69ce024ba2a60a4f7a3cbef557ae08a94d5432a6ef53a2892cf6bcb689b2a3cbe5c92ef109337fe37dfc2a973aba0b54cb926d6844d27fe50bdf4953c9)
(pk 9 28 0x4535456380e62fe530bd915bb3975c2790cd4354f9c812d01037b916e539f7f036069b827a8b5ae9b7a1680b48efe23ee91e47507007307e90bf72ea63baba6bf9c73215aa33fecce7011d0ae3a2f3bf403d1a330663ad4e62bbf94dacdd3e5254face7ab17c4663bfca202d23839f2d14a58bf2fbf5d6d3da61190e6ab698139cb4909bc5ecc7bb1a9511f84a28a9defb2bc1ea57f9cba7a44e213df4640d4e6739c07816b28f1004eab5ea4953059e8f0846690bd97e59e8a4e7ca1f79836bb3ab1dfb96d0d9a2d3a77df2a920781e3f0207925cee93de6b706b34ac5256ac295c21130a48378ebb59b2805168dff86b00a2f0cc063ea52d7918dd502bb2bcfd51750f7f2229a9e381ed207f4953fdca9ca9d728c7eb1e15d8ea547ffacca2492d4587e6c7fe5ab169a42207d5352b5e755bc91e9b1bf56750f2cc5ec9b790d57d689096dd809d7467bfcd6a62a6cd5a8a111f0327103537135b28f73e8fdeb52576073cd339bec75d9acc281652fdfe7bc9bb3455f957ea32ceade8e0c235a01453de2faa6c8a8866dff9c1607599e556e948f520a2f202920daecd2f36bc52a4c53bd2a7ab354a3c4992a5ceb9)))
(br 125
(pk 7 24 0xe3cc1dfe21561e39fed2d79d63cebd603f3953e31e4fcebd72e669f17bacfaa335cea29536a5b49ea0ec30bdacbf97198ffe03b48fdaf2bd1365479feeb34a3d428a55d44c7eca6b732775cbe7796df27f86cb99ec00990f2e6b9)
(br 114
(br 131
(pk 8 30 0x24d89ac42afd69e6e9376694a227ef5836f931d5e0397e119fad5927f87c501e93cefb1590ea7750795e11a6608e0b71cd0ddf619b9ceac306b9d626be1ca5b023b840e6582c8a5fbaa075c5f29faa04d6fb271848a0e7fe501c9ddf2db5c5f814be9d6076bd1a3daf1240a78a7437ff48f7ee17fae99dce67abf08cd7fd21e295e6aefaf81b6901d03527ee756f15902a73b3c24562fe4d44487e2c9d31174ca5a935079eca369e014c53fed799e57aa4a9d30580f0e1f42fa939b08d60443706de627059ff4fd42329c149d50ffa32ea78d374f1ed14038baaf196ea8166bfdba2c422d3fd9d1fa2f6c2be64ca19a8d626a1135d52a3296679a9f4be19a4b4ca2a535b8cb546b1ea75fd8cb0779952d319e23da5407276494a1f5d)
(br 156
(pk 7 30 0x21c5385fb7a6d7dd5c7fe3d9f5f61e1222fc07ffe506c0985d7ee70cd8664ee44ef7d8cf8f1e795431fbfd372a1247ac8e6548ec7696fe47d8936b42f94ff795df14ebec7036227b3bdfe7d8710e5f82d675e648adbae9ff3387ee2f7fe87295dee34dea62e7fe439edc20b574eba699d140ba9b8da8878feb2a79270bfd7207)
(br 161
(pk 9 24 0x3f4149ac361c815e219d5f07ac9f517fccac295386a6a30be67960be64c4065ae763ac7a811c7be20cc3e99fe2b32ce88f4e873fc1e8717b0662fd0eb395339adc5a69d45d71c25f4d96866fb2bd5d3269034be99c33452ebcae20f54da9d5d637ff8bf3062cffac4340d81753a763899d62e765e1e88e3da74a56453b5fbe4a36528eba541e5cf1c7b69b8a2f18a264d30beff21f362952a8e3a6f856217b0cce9afc6e72972839fed328f8ae4eab99a5a6954ce5c9faf9590c9ed0ed754e0499dfa5187059536a5792969a8d5fa053a7d0197dde718e3643481e46030381a5c81b863398d7fbc06c0b79e61b3f757e4426e95efb0ccfbd717d4a5970b2c90bec33cd01b8a456578f660c14f7ef5589a19ac54b2a2c41fcc6979bbf1ca722988f794e7ec259e58c2c18199fc094e232bf0b29ee603f5011cae65fe9d541b8f96b03cf6197974c1f79fd1807a5b101e40affff9d101cef5ccaf6981b959a54c0e77aad8f026386d47ce07a6eff9ba9)
(pk 8 31 0x29cdfa2b2614aaa6fdd7ce88dcb1175930a9dd5532552eb241e5cea4a3e10ca75f40d0298ae3ff0ce382fd95c7feb143be432a354f8864a5ff2b3fcbea9ae6d4a92bf4c0d26e91c23357180d6295194534a6b71308f9c91526b370e19b9b386b7b25c5fbb1d1e8b71ffb4caf77848e9d72325232a77983d37a2ca8a59a54e986b1c1be72e6b619070d46544333a8b55b8ffd36617506cb6eb3e4d65ae2d3d71fea34eb35f6a507b2a3cd5ae0a7bac34cb732cee715ae4a926f0e6a9b75b882cc29503b1cf906cb67b))))
(br 86
(pk 0 0 0x0)
(br 108
(pk 4 9 0x67a9d4dd65c4c6d73ab0649)
(br 112
(pk 9 32 0x273d0cc09969d013f290bfd63c9d5b038f2e77c91f3709dbc5f1ee7c81b529964082c0f17e4ec60bdb063192e9ee0fdd9737a18dfa1fa9be7aac83e81d71fa0a6741f5b5a1835a029320db8cd628b5720faa651a1a54b6a31eeb299c0e8b5225d1bd47aff86a649db925d538ac5facb8cf9ea8abec1619d717e289a99d16bb019ceffa32e402959dcf3a73d485bd5e93a276c253766f3d5cdc63dff90ef8292a60425c67ef50d9e8d19c8d6a492e8aed29ba950cc42a5ae301bed372735d72579ff13191394ff89cb6e6549ec27d31c182397291c9dc67cb5d3754e3ecc51a2845248a0a4b43e599ec9754ed32df1007b375a26f078db324849ca97abb09b88baa2aa301baef6cf237b525d242e31eeb96773ff0a3faa33d06f6dc6b9aed909e4ae28e3cf92d83cf2a93d848333992baf621f61)
(pk 9 32 0xd315ea4c3fb07a3d5d1386c504e456a37c3a85d4347bb0cfbe5916cc066969d4c1ef4df7736b96cf46b3cca995cd254ec803ae0a78681b6260cb39d7fbc79d4f9c3f1985cea61a60cf7205211f23c0fa18a901ae64a5aee7c53d1e3d8440f952aa55983e14f1a40dcb7c49bb226fa3c067c9d6b366e207c37294eb908a040e2754ffce71e9a40dd66070896c9a1aa6fceca5b3a889377787fae33c1c2bffb0cf3b154f59019a51ee21b165a6b995e5cb9d86ea10ab4c4eeb66e21a619f9ce1b790f930c51f299ff958ba83659cc183ed211034f77381c48e7b9ed87cf9b6d6654e3d640ed73bdfeefa2ce87e0d019e4d7a7aa59130da433d318c148acaec38d672e98cb6037597e0374d9e30f4c7c42a52dc27d3e4c215e671f365d5029d0d4d6228bca5a86fb3ea29bdc2fdd5217fc41e0fd744786b84f2e771c84819552a67593d8c60e046cc2330ba9f20d296fb37a675933d0e77939affe17)))))))))
(br 111
(br 114
(pk 6 20 0x58a8c4a8881de47c8f6a9712bd6a3c2bffa2dfea32bb5e0cbcaa75d166ce397195e6ea3d398f627b21ee6709d1a19ea71b99735b)
(pk 9 25 0xacd766a86099a846ff2e5c69b8f55210ab84333d6e425cb112a68dce5918f500ffe4e75a38e4af4926eff8f44cd7717fdcce25f138c3ff0e20c49a2191759a391e654dd44d3701f8cf67183e610e42fb1997ee1f5496f9dfe7181888c56255d7213e75d46154ba8652eb89c6ae35eba623abb68cabae5e827bd5dacdaeff51a1c73997f96f884f6139c9d374e973338f903e67a985433527907c44a3a21ca3c9c30a88a0407fe127aa283d1eafe6e755482d23a5d22ae4333a13f8eca267518a3d0e9d389cbfee62d8d47bc392416955283e64331e43dcc1f2db84dd5cc165c9eaca554a8997d1f435989e08f89ee4cd70f1e78b8f14f3f7c9cab18661cafa86bb139520fe462978db92a6bd2fee715b8e4af419afd5af33c97419a86cd751af2acd2bd15e81988b34110d8fbcd7d1629e33714fab9649c830479c8135eac6646bf09a8d5aebed78d7b1b5ddf706118bef4df5892e8e5c3156ee27101aa6863e2575c644e1f50e1d1317d443ea199ee2e144cd43b5ed1a1cea72274edcc7c97d7313d0ee281455b04e350f7ee3788d0e3e5dd0c1641a2607e1cb908c16ab2fad8223b3514d47ea52aa5713dad))
(br 156
(br 135
(pk 8 30 0xa107f178b9955296c53b4c66e82d6456d79a97df635267fdc7de1cbe7952ac8098c6bea57eedb45b96a359aec7b9516524f4bffe35ea647f82d4a5f1edef0a26b9933d18b5e893e7eae5ae66f97d0e6afb856b980cde8735813ad88f637a346279454e7fd1f78b28e35ea8b0cd4ad794751baa54cf05a9cf2c664e7351dbd43e315880cf2d7bfde68b191122bafd9fa7a6dd19f91766ab21d73588edfe08d98ad14455a83903df0fe4851637e8fdfe1fc0844bec945ac5f75287d4eab6dacdaf0380ec9fe24e8acb6faa66f320c81b317eaba672075efd7d8fc0b8a22aca6cbd16d1c2b0764829a988a48e7b597e994dc0e7eb58f)
(pk 9 28 0x18c6bc0a54e6bff57cd5a63d6107ee6c9ea2f85851052613299c06c96f23edc7aa9c5893b1b203c149beb359481351d331c9f45f8ac169b8edc68ab27fcb164c381c19491fefbeae144ce42fa4838ec5fb98e76a320f1f12ee48d419d19da52a5d18e26fdd37508ec6a6f9236e4cf7eeb3c21995459468b0192e97cac33733b059da89a8514ae619952565ec8bd2ac90cdd2bb1fb9c130cd1c03ae9ab8591374e463fb36c37d247e67fc8b35058df110183d4c5f123bd32b21103c783dce46a9748b075cd1e1f7f9245f327185b24c2e584895f0e2fa1c19a66a150c974dd4a81ea7a6fb8d7d4cd7dcc54cc8effc975a6b74381d66747e9257c3eb7357fa75722a60edbffa0b019cf477f95ff19720fccb081eaf1ec8efb832af1f163c6a99730e792a792b70af7df4d4eb355a76290e393557ea1a6e89aba76a2acaa6a50383d45927b))
(br 161
(br 91
(br 176
(pk 8 23 0xed2a6f95cc7bd7c7cac953e231889c6e6099656608d1cc264a998fa8770209bb7769d321185d20d4a5f24ee6769bdc6ab548fcb938df7146b9e25daa64cc9e089fed87ddf2794b09e4f7a755764db30a05cb1f8a697222ab591341b37d9ca8a108814be5cb558fdc6ea6f9d6e62ff11f2b34559a986fd4b8d1cd47ca05c5737dc6170a4d6eef995172a649ed97ccb2e556f31facd65147d27916de672cd520f32dc62fcde9d2e5e6ab50d44b3b23b5d8f96307)
(pk 9 31 0x3961747ced96d1c5f94786efd709da052b9aad3a039dadc723ef14a1af865e451cca8ced1597cde51bee3dcf30713c72b9ca80e7d829a936df67bc56393b5ceb98727cd4f89466f8e515c4beab08c4f0380cf2a96dd92dc763903b0b186cf4a198366fa540a4dea973aec3f2f4d08ecc7e1680fd5f77399627ae63f598c6c226ec7a0e6268c6f94e6c8bf77daed061f77163578be077ee9d4e69b94b523203f5cd2dd6556fdd72711f255f88445fa295dbeeb29d30b8c93e103adce2118a70fe9c2f286e2968e308293b4235245715c9d4c9a95316f12dff7b98b43c3e4e1a3ad2e53aab3be117916f518d53e3173fc85bc8c0a5fa59c4f4eae6a32e4c2a419849bacf52e67c89ea999c7dcdf1c889c456641154d4d9324c2695cb6ec1e07153932f7a318d6bf92e4c2fdeb20713577b72a1f2fb8c74705709f55494d276737f23ef66419856e6afb03b34b919939899e732b968137a681c9cea61f90cdb67fae750ac2b7ca861e19aa42303ce48a764535f31f2b91adcca38aea6e2b71f))
(pk 9 32 0xc9a6be01488846d35ba859091b5299cb3a1dc614d2b21e283c15d0d15df0acbf43a47044e542c6578c79a54dd41c198f823fe591234508d2380e4c0345468c50e6493755f3a9c6e711610e71119b2b39533e59efb8457dc45a803af9f26ab3d472a33ca280ff4a31f2d68e2040a7aac9bdfe327d1148ee1018ec5a23f18c472fda98fbb8552c21cb3cfd87062fb89ee115aa40a50e3b0cfeb4d6e395f064735354a1cbf33923aa68e1f705d4da9ce610aeca8f1458feace33c5a224cec27bdc2312af15fa54e8e37926b5767979bf45aa1d1f9dfbc75a57986661551ca6adcb7a4ea67b6cc20a5f22211f3fe7dc31b291cd4dee1452cee346d104f43c5158870fbee456fbfd426aeac84a2e48dfa27b9622d350d46b908ae6be52a320b54c726aa53d85885577e44cea69b80caf1da9d23a8fd45f9da4cec23e5f4a33d91a1ed720b15acce9fea9b4d57538b91f018e5aee3519b652eb94e2fd8c72872fbee52be82e57ff67461e1b983ba3844bdcb3c53ccf2ce46bee7bcfdd64aca3819647d0e33ff4d7b98dffe3e7a4a384bcf1))
(br 175
(pk 5 19 0x2affea3a8f4359a3c16a54a990f7052ab64adc4f2e45caaee63e41c5cadb5c7b45)
(br 157
(pk 5 16 0x39ea62814b254416328b43a869544d4a8f03aa639)
(pk 9 33 0x21cb1fd45a8ea9a8c7de863dcde739fb53ea3ee5b731ae394cdc21e1699eaa1915be3b5baa654c8b35d1676fb8c4deab0f84661091a89937b50cc52a7c63ee72b7ff35c763108c163930b8e3cd75b0ead77dcb6a63dc2556613af384619073fdda54edcd7193e43efb1ee76846ab5bafac5c68ac60c8f7fffea9416b7159d68dcebb08aae89a3cabd4c5f311cdccb993c2f9affcdd6ea15d82d5d078463f24619a54b476cdd72d8ad73089f47bbedce33584b69552996b35baa60b55c503d4bd0f92a6327cf53ee8a6f22e6bfca9611f24de5c68717ee6db0905254cfd3d0c716a5d57345902ff45439ad4c7c0f9229c7c8d1ff026174bec4f59a1cfba2a268f577f55703ae49baa4568b1c972e36d86466f53e5467d16d6a9ea4728b15302fba860b6058ea64dcf3fe22c0ae47d9227d917c7a5f0657c325b53ea54eddce4793cb6cd17c7c7ccce070cebd8c32b18b0f91f76a26194ba3e89ffee31fe4f5ca6e0c6a9bfee61113f5c7b81c7c990ca34b9e481f7b1687059729b9586b994781c148ed9276aa67b6428414b1aad4745ed78ad1347a8a9592b76b81cb6ff4ddc63b0589ea9c59d0b6a454c657d929b8473a0745709f7d3))))))))))
(br 157
(br 90
(pk 9 43 0x6cdedda93db1438ae13b522109105235e72d1d9729b90607975155cf966b8d17bad135cc19a1a892eb8d732e7d69b9723b64c799a4ba3ac252631236aa3cf971c4d5720572a750c27b9b4b0e8511e657373aa74c55975f920d179a40ea21d594ddc6eb44e94954b92e4e0afd6487573391a5f1169904e236a991daa50e55419e95788838bd4497392acdd460a407eb1bc740534eab805235113baaeaf18aa0e275c8d42acb8524aedb66caa02c31a5a89bd0eb20daaea30892e9912e9394d20d3775b8d13648281d6d4e9f2b9d4c8754fec3d696052614e6275b66c5b41c735d3741aa29d35bec173bae67e326e66aaea8985c61733607016768aa9d16f971938c292327954c1ad2cd69d04ec93cb8a88290148bf7335a9a741abb6963f7705c4acd92a3baea3d2ea5227433d2e6ee07042c95dd50272bc149da9cee97a755661192a60e7979aec24b933da582e0ac9b260c02c35fcab944bb051b)
(br 80
(br 131
(pk 0 0 0x0)
(br 84
(pk 1 0 0x153)
(br 202
(pk 3 6 0x2ad8b84d52e47ea3)
(br 82
(pk 5 19 0x273e68d2f02923ee60a4bf255713c2db4f4b5c81b2e5d356b6cd8356594d68db17)
(br 112
(br 114
(pk 7 20 0xed5391cdc7251614e8f215732abe40b162dae52a5781553970364de2c14f954d4d0ab2ea9cdd3a7cb84af529454d4519492aa6ebf955a5b4d1e97985fc8fdc679438ef1650c2a74b95cc9c55796963bd13e5520e2e405ab374e956893cd2c1b54cf26e87e47dea227349853a83)
(pk 9 40 0x2e64e496968745538bf5d30641a880b535b4dc3a192f8e4156515927ca6e3f1f03a5c1e71d483eb984ec35d3ea1bb5e6f4522fc09a89bf8166e12ab4376bd330297eb676b895d32e100ce40b0e053b5ccaf0fbc1c0da6e1624d83198dd7947a941f272c9523e8f37f065481d9f5422d4828e5734786cf249bde6590606ead5ec0e06d8422f5530ac4e9b81e54ab71453e54a32791387c87075ccabc1aba957eaa6a1ab956b2794abf5539d1f817252e9c65752e951d9ea282c7ba5d1e57f7e8274ba9547a29969b25c42fd0e7a1492d2c5b0fd491e0e71d4c7ed45ab2717ad7aac0f6d23c7a7eb91e43e102649da679438d47ccb72d15dda5a5e9324d84a68ef736484eb97112e3f521d479a59537c8e44f715b07d060ce7a5a41d105b5286ea204c976e8de6432af4bc2406ea424f52f7096e8616ea48d375c27af90cc51f183e2019c92f2dca8a95b932a4652a5a108b74a7907c60e5c9c5b43a96e64bc168752a5c723a191cc787c9d97c3e57a5dbf9bcf7a67088215fea829))
(pk 6 22 0x3eb2b6a5124782f173b4cfaa9554d5d2f8a1a3ea9906aacc95587e55d5d83a752e8fda5b4d46a7))))))
(br 121
(pk 9 40 0xe43c22edeb21216e3d76ebaa47f2c4b1cb41f0d71bccb23b652aad2a8912216499f8b8b7b69d16eac0f71cd8010f326d83853282b8d92f784a974bb0b78b9da3ea133c0eaea6dc1a1bb5e89b6d929d45889772a0c5ea88d2e80c164968b8ac8d17ea12c9db5f573b80f4d8bf33d56eb3b54aca44e3df695169db2ee58343a77aa4dd7505e6a112c0e490fc3839089da67a298bc8ed7a36a56503c9d2e7a0795923f1a548b3b64874931f24d50197fe112eaf81282c0f0adb558bf2358e0e9ad764951410296c1603414ba07870eb4bb36bdf8ce35d8885fd903ded520868dc8342e480899e12d5bb64aacf40e0dc5c094930e0b55996f306bb81667881689d18821d2fe9be29501a1c6557a702c0dc90b851764ac9dced6bea8466f015367b5593160d62e035397d43022ae152e9553a8dcb0cedb44d5d7daac4ba240e8119c312f64b15a2c64beab9b61145f2c069570a050e64ac8acdf2f8447ba2a2d0e334e9b12ebb9f80fc3a6d3a653317ee5b171eee0cdd455651b70b89e82c8d856c946d33b28738b7964742b59dc611bd3d92872b3dc22142545d4c092fea37777d167ae5a26eb0456cd69b410f82e9605d72d3)
(br 115
(br 166
(br 129
(pk 9 28 0x57e48e4bfa5d0ddfa17f3f759dd5e3dce462537926ce5a15f9a4c86f4ea21bcb3804cb79a4c7b9fa6d5771a8aecb40c3b970cde72db7c6fa2a6d6992f34501499d74e3ce661294f9b87857b7d5d40b9d44f4252f558ed48bfb9d607a98a78a6f7c872232042d6a7ea984a868d848b7f18a2c023957586c72fe0726c81a9cb9912e563ec3df304367816500d676fee0c2482a5386b8354c0e5b391cb995aa296f87b96c3cc228e6b6a83de9c5abb107317ed536aafb2df58c3812a70552114e65943814156fa6d5fb8354c9087ba2bccc23f618ae5ab6832629dfb024081a6ea20f0cd4ca1ad707fb8a754dbe29c37ad052e484b6fdc4a3cd2656128a128e465fb8f0e2db1d0e63fd844759242dcbf775b0d92c78139ea9025b595541532abcfa7983d8375a53c4986c71870244204c334dc11c06eb706ae9bd561d05529f4301ed54e7b8b60f4566ccaf3026afcb4fa3dcb69b7a0f7415b118aad422dd03dfadab0dcea1844ab9a5f5908d043421e068664a7a993659dce15a1dc611095160335804b4653e6c797a9)
(br 149
(pk 8 27 0x14edf094231caca081cb63586fd3becb384b5293c718529186ae1ad3f2d3a7a30cb86a2beaf146f8465616b5358238a3937f320162e0d0f176d44a7aa2122741aa0c2ab16a53a59d646adf4103b0dcb1c84ba794f92f332c5aaa25bdcef350a2ca90d287210352303514f4254e8be3034fc6bb2638370c73d5719d9533673b3c190fe58de5f8a13676380eae8b4ce6fb9648cde1f989533655cbf253a78af45509a69c956742286a132dbf77595e9334b5a9d3611458d76724088fd6b25ce9d32b2f170a0cc7e15f2212970b7566ccb79867004340d6cefb7c87cbd63835863b64b17fd22a3353)
(br 169
(pk 5 20 0x3ebada9ee5f0260743a85fba6e0f2b45952dd0a35fb1ac6d2e393e4bf81a7c9ba6425)
(br 135
(pk 3 3 0xb65fd9afd)
(br 201
(pk 6 19 0x562b37cd374f0d372969959a7455c61c70f02fdc262cee43b8dac6be0ca719ae89b0a7235bd09402b7f9c12c397c3397f242b2ebaa657581825fd)
(br 179
(pk 8 25 0x9363b17799521e25be65a103b2217586a74152bcb98155cfdfcb1d8d62ff2412c70bacd1d9598f1b0a649acc2aac73d277e806c15f36383ca2bb6393c390234d0aedf0ef1d84021bed7e6651263bd11435028b8ba67642a2bb3d71b1c3355c02a949a37ce5ca6cb4297f3f0afaa272a4662be9133caadd2ae68269c87fd05cf592658940f74543c5f9ba7e1ee258e0956d5d557d8767d7a8df58ca3dfcc06fd2d7da9cc24858eeb3486797)
(pk 9 27 0x64f70d358eb243f1f995f8b9eaed361229d8b850f0238bb34e462eb7c19e60dae89b2525f2be1ea84bce438197f028ac3357e6e8cd3a84ee99aba53c39a586648b7394810d02879557d370efec0b9a40aab0dfb8ac82b0e678ed3757e73f0640d75f715d629f9df6773484a6c1c66d597a90e787653ee2aba19cb6a5267383a5ce39b1c97f1bcb4c9778bb082b90263c382fe6706f4aeb226e8c4ed1d9caec2528b0906a9532e595790e279dac8a32873b4be15d6cb4a78230d758673b5929242dcbac1a7c08516dfbb3f30e15c3dc19e84bce5a73b5bac12c15771701e7bbccd726153cf4e0e2bd0e8d9ba3ef61b1ce46b032fe7f56cc0a5d86e31f9ad0ddf67694efa056f75b96fdcbe539da84cf3b83caa2b50834ee0f9981554568ae58253b7ee5487b0c1adf192ff150118187fd455159f91da7487a74153244d34defd61b96b235d484bce12393d0286985fc9a43f9b0197fc9)))))))
(br 131
(pk 9 34 0x14a2fc161d52291d2ea18c83fcd34d15b830e97f4559215e3dd1e316fe1e5fd37ca86ebb414b97dc517aa543106ab6da2cdeab87f529ba8aca7435cdd92ab85d44d44af2a4d557072a4adc5149e715cb07857bbe75b7ee353b498503cbfca94884f5106b8a2c3364462aba269d37ac8f747a86a90bd60fd02a9f337bf72296507a972dfbd0cc5cecbe7d6487b87f3956d28a152e6a0d5da4cdf3b80cc9eb0e9d6e95fc3f334e17f75b57a64b8d0586a91204a2a9104733c231da6e91d16eb5da9d951e977193fec79f49eacbf733d8ebb32d86db55834254e937c88b5da7564eeab072d4a84a4cbfbac0754417eaabe52e07509a9965fca3d2a964b0c4a2a9ddcee90f048474ff258e5a271a80c99e4b8d1612972e2aaa76d8391e9bb2594b5c64d2e3299a901cb624a924e3ca953a8ad91ef974b6d5d69e65bf43b548380eb2b904ad01a5e087fd6324de24e3d25f2e46555645b5aa20d7eebf829)
(br 156
(pk 8 24 0x1b109150e65b8c14250f7bf20421afb11cd13e771953772292bb57da2d5943a72a60a40b3a15ae48700eac0a5694e5ac235129f90e0bd205822d1ef372a7fb893e725d5384b1e1e47cb8e42b7cd4cad1eca5c953c932f383cbb452d614a9c17e9044a54ce4390fd536a0a4c2aa1faed0ed254c147c9caae3872be54c7c9cca81b351cbf7a41c350d42c1cfcb433ba4c2fdd5526325f2042afe648148d40520f532a6bf86432f9fd2a72e54f8c074ba8f014b24e47cc38338339961176931af3814a2dc6070f0ce39aa1945ac96a748355e99b)
(br 171
(br 96
(pk 5 19 0x8d9fa1d925a9baa4224ba25d8f0f454af35739d79acae96197f)
(pk 9 39 0x3dd86eb00abcfa2ba92526ea1b8487be2e9321319857c90ce63f9ad95fc5e62f4412ee3e2ee5996c349a8b228a50e57b266e4de08975cf7667bf72131ee7cbf733ccb898a94bb4e3e67412ee4b9d456d2e9353b174399efdf28ec1578b94d75b8c33a4d7613e6fe5149f2b71e1e9867ba2cb5151ec791f3a8daad6dfba5ea61d2fe071c55979c66a50e030fc9a5d6bb6b53aa62733f35b9ca988a7e3d37997cf538e6389ab2a71655d90d67eb9103530f7ab0ccc92ba9c974d9c335272943996bbdb1027b8bf654554e4ba328735f2c54f1df21cf8e1f98134ac98f4595d675b2c7baed925ce2e62ec76da26876480c975579d070015b512d16cdf9dd607ee7ab4eac8670080cb5ea8a4d375da361ef03532069c12eb4ba1e14e2f9f7a7472eb558fd1641a365c9ab297ff3194a297233948056ca27a6f99ac067e78f02c89525731e3c1cd9c1d0f44fa47a117119539b380ca9b8eac9743df244f2a6f943a6e73c9a8cd98e6681eb5760763b175b1da7322833d5c070f75aadfb8834dcb8dd1bea46f322b3116d09a6c48dd391a7cb9d99eca03c124e3c12bb9d2c96e2e9749b6d9ba9bbad7bb1ceb5a8b7f22d694ef4d5))
(pk 8 28 0x168b62464bf20e558ba6f718348f2de52a8cc09c65b7ac30bb690f5299ab63a0ecb84383628940c101e669c15c19b866ec1492e846175f625d072d2ce03c12a96e048a327ca1cb3a137dbf4e42505d0d95425e8872d7da5d8bd59ba9f9ce7e923fcc34d738053f7c475d2a925d55b29f2659f8243909528180a6081c87327a8f22e2e54a5d49ba5faf31fa9f1c4388af94dc2372dc65f53ad8cba4615564a5d82a1812ba62cb9041d139d113388e8c805218f101a75649764e286716d6d520c0eab2af48fd4f362549e9b2bd5d6537c162b03e5c9b872ad224517445aa8763b3cc5c1de6a71fa6ed4aa32c5d7f0aa5500bcc4a6dd3c5fa3f4e8e8364dd481d8b9fad4977ad53)))))
(br 112
(br 111
(br 170
(pk 5 13 0x14f5aad2e1dad094365971ad8f2be320a04a1b3e5026ea9543514f678a35de90148bd821)
(br 141
(pk 7 26 0xbee9059e5ceaf30a4c330e2b4bc24a9f460fa49e8b4642d1f6943a4e5ca3e94a82da92e1f5137daf2151ce0522fc65145f7c555f8320a4463e49b8c664bdf594d124d424661b82d16e94ad48f28b4a9074a169dd0e8b4996e5cae8cabf88bb692d8ae0e35278f63cbb459e8eaad13)
(br 155
(pk 8 41 0xb4145b2ed0eb4b90cd644ba145a5f9cf169ccad148f8b3d133cdd29a5d81436084ddeb559da050149bfa5d559ba56fa3b96d64474339cfa8d014af897415e83e244ba6febc7382a5d75aae290e4b9bb330502894555b51430b5f83e02a5d6bd0e6a2d9b84da25340a6ec5bd64986c3eadd93b4beae8781117ee35b25fad1556b31301b25d5d50f9c13bf848a28f84692438c1b51f57c6e8789a5f78c1a2166915b290fc915fde4bbca89334ba122f826afc798a25129e52d2e9435b33d15af1370b0eab2f9da1184a6aaef10254bc148e85a41866790a494b8f317a47ee0292b0197d0e53483970ccfae96bced0e99028bf45246aba8a4bf5a6e6787492d7a1cee7697c250290b12e669451695d84b9c0983864d40e2b95)
(br 92
(pk 8 24 0x9c3da8aecb86c972f856690657437da81b6f1c9ef4ba3e8bc7487d37352497dcb453485eb1387bf708c925c97d17829e8766bad371d82909756badfca4de9379503d2ae35f945eeb4dd469424e9070724e6e89703a296fe143d1790600e1e977acebcd4aa9426261af116a0fc3a94834ab9d13058e57673bd6420fb78c44a097eb592f87967095cb49f23093d73b14f06c7225d09506a3c425c8b0978a1d57c8fac24f5ce93668e4640534a3a15fbfabae13d095cf73)
(pk 8 24 0x4bd76272e4d55d72cb272125d8faf7248caacbea272cb943733c118e54a0a472dc61ed464e74903c0a66e418b32e3b1f15d9747939c48a40fb2974d45f8504edd87849ef3784428c9721d6bc93fbc98de5da5d5742101e5b9302f382c323b5374ba0a5f970c82903c649cab19c1f41893a31e05f586c0e1c81e2d8721e17b7ee89b75435289e4c13da992d4ddd64181e5427758d47c0e19c4a1278b9c04c7d147caf825356f16c28eb39eec272fc2b5e1282d2eaace7056bd566ce6f5c8d58497bb939b9611053cc933985c57bbf9758670584a77389d615697c65561b2ec1c129696771b9e743593478742507d69062437852e406c2f18dfcf170e40bad43706e108cb92fb35af3d059ba9544dc44f38c7926725d8521e9471abd56390544d4a4f7322c9769e9)))))
(br 135
(pk 8 29 0x1ce0f8fcf79bd2a8f70a6e3924b097f72c7667a941ea32754cb32e33c1c958f738f4e5c439a14383943b0a4893520a48f3baae8a60ca6906e70b186ac618b03e0b594924d7f6bd1eab7eae4072f65e4eab84ea2f345b34237e9e51ea72e5af50d1b9641aad528ab88940f8429551b9c925fe74094277a59a9906d781dfa1fc0afea925d43b9c7aa12f9ca2a8f718991481a903a955689a3d2a3b73b88e4bfad83e8fb9965d6ab5cd45520daa651f385011799d50c9484aa99dd168f2daa7a44f)
(pk 8 27 0x1c1850eb9e706c2543779f3a1d14b38364ba97c08fd4481a31f21cd2fa40a5243b8940cdf39c11c57a16414abf4569b5e871f539ee6963dd0e4bae98b1a6dd4cc0ee955a5dc1a554a6f8ac0a6a669858741a5cba1d7dc1a84163cdaf2fd11d4e80c2707a5d22925ab342b9ac78d41c0317da5a1c149853a978f9ebb8fcc8374ed532061daf4e8fa2a54e2c932dba5c28bdfb846a1a3d722782d2a89a96e64a9462da26e33cbb87bb505a4daf1dfa4129deacc28fb98662a13d92e44f1ac5014a4afe390dd3207759063dd143a5fcb6aba1c4f37ae6c91a9e8292e7894628dce934091ae59a422de409ee27e4a2a73ce83e7a3f55c5aae51f184fd24e9e87e292428d76a68b7d641ae4eb97478f2be070fa7553d2c40f4a2d39aa7b8d3a3dc064bb64f397a88c85)))
(br 166
(pk 9 34 0xb4461dcb4bd8e6b0f21b9737407cb86716e5e3969f765dd7e4bbd5cda9a58684d50346560cbbd2d0e46bed370cd95fbd9bce3d138f3cee363888b63c93866b4bb2d030067303619c3ce73c8681b3069775b58b6eb12d6a8fd5e2fd381bfa653577ccf1d9bd9634848fccb2fe7963b34974df53c5806b9033bccf2cd374cb6a06e52e54e64316439fa86838b8af75b177db3457696ca7a0e3ad95ab34a36f2d972d7e4ac873b52918a87650cdc2fb6190e34c5039e595865ce2e7ee7e35120d57843c575ac9df4b03924dec7a729103a9e8c39f2bec1ecd03a5ea33774b359bd560946739bd5d306490397d6514b7761994d2ae1b2e51657594338779b0dc263d3cb873beeedfa11458672ee11f72f0ea361bcc25640e4be51f83504b9515382933433b2b2c8a73a5ea76f08a2ceeb39232c658295d92e9acc2c5ded481215f9cf273938f32f25f5d126a497aa424335b183afea95608697ce97d55170635774179e9e37d380a5964bcfcb28a70c5f8b28e84d3ccb2bd8e5a3f3cb9d77730b8b2338dd7b530b6bee116cfba98754c87d797f3c99a031ca4733d2e9fb42b9b0d4ef9)
(br 178
(pk 8 31 0x22d7f5fcfcf2fb05a0992a9a34372bd8605d72b3d2032a5ace2f52e24d59f6a935a73c7125853ae71738b8c24973b1d53543d344e7d34a4bacb689d553973761274b05c167a9d3a7acaf4b89d92bbdb01f542fe5280d535a8b063f79b1cc7175425f014d4b0c49ab4ebd354e825cb6c4976e24961984d265809891fba5fac5d567204d552208ea77a6aac7bafca85e63f4584667b6d925c82c2e74b55a2fa5144e9d871c556175d9ebac27397c82724a55136f95e97459dd56fd5da747e5c9770e831b0f5f353)
(pk 9 40 0x648b60a44509032d51a94be79aa3cb58f2de51773a66e62e397e9e4340bca6484c120c38018785d95b68dbf41af90e4f241a6ee36574c591572538d213050e6b520911e72827ca87154e0dc701e7932eed52a56550d05e8590b8e9f8052a7c92fafe09785dd2555f35289f9164f55afec72bd42b605e0b850e02e8fd6d560d48a92a4fc260fdb374b3245b25d7cce80b8ea0a48cb69e3b52aaee599eaa53bcc0a4754a89b28461735ba789067d513d6bd8ea1248175c81aab1e7eaf884eabca7416eaf12f9722f89eb211655545fd23ca0d1ea451507a85c3a5914b6f923cb70e55a91054bfc4c16578149836bda596aa49279bb25d044b61f85c5feed916699e3b7ea3d0e0f6554b52ef6c339165cbf7a9d3354becf2c734a750f8ba37d6047ac2e97f7ea6ee72d30d062af5b3db6c70cee946cab44aa2302ef4c99d069e47599edea2e76da55767e71c5caa737310e06747d50f7d9a9065a3906eed9a8da9d56db74bf4f2c94eb4b2fe832ea9874afe97eb27))))))))
(br 92
(pk 0 0 0x0)
(br 121
(br 169
(br 109
(pk 0 0 0x0)
(br 147
(br 164
(pk 7 25 0x1f73cd9216ea6311e7decf8a5523b5e491ca7acc60b121fce94b43fb15c05e4bef4f2d62e7592cab3b94344dfe630b1be740bc5cfb8ee4b55dd4b56c2dd5836fb519c3d4f475f1056bcb6258624ffb1cc60d2d1c6b78b81b453b645b16e8f763dc258884ba9dab62e25aedc2ab8c6b70e3199)
(pk 9 27 0x618e33dd86eeab80ee3b2324337f3560d2ac4b1d3ab12d1da09f806252df143f55e2e62efba88448a35e160fb61d9deec128b47325c3d45fdfe5bd728c1114764b785bd573af5e3b045c297406f5fa8b3c20e05f2cd755f1165aea171e1143e1ff51bccc6072dbee1bdd40c7e0717ea16bc4cd8c6c6a1bec2267ac9a6c4d725aec2e9ba01639dc1ac5c9547910aba248fab01cfc2fd430fcbd342e9ba115962eb3069da77558c54e9d0082d7f00b3f07ff0fe28ff3183b17c30ff6e952a08a78c4297b60dd94c885149a54320cbfa2f2cef333d142e80586c706848fd69900dc62ae1ddfd0cdae190feaa382d14fb9e8df194e9fa9d68efd03384ed72c17473601d9006f3eab334d5806b380eab012ad8e5ba782dfd03aedcb16f99e73a8b36a2b2220d62e2ca8e6d23bfc40a83b4f62fb628fd5dceafd35dfb9561e91c0ceb59cb35d1901d7f01ced7e83ca78b433842a1c17b7735c77f6638cc32113ffa96706a1cef4a6d9b6a6ce87ade32312d4ebec1e7763b6c48abbeed3c42aa32cd6706f19ff262ac1f170ee09f884c90bff6c571ee19d3732c33057579a5cffabc349))
(br 123
(br 112
(br 149
(pk 6 21 0x6ff0e1ea20785270399eeb25e28e5af28eb84a3cb645b874c70e99d9ae5615b87fc8ab315b5c444b93b5df68a120f9b817e5cc915bd684b4dc6c91f)
(pk 9 24 0x1ae8981d2a0e82f0acc5ba1b6c5af449872c9bfede67dacc483a51877f9bcb4262a6b818067b81e7a6fa2c2c8b6fedb0eec9394a490582a2f7dbcd2ad317f2703906db0c996930920d6853475025a41b4f5c6e8ac72325fc7b8f83ab61f781cb67af3ff03c9293053d17a265a1d8f705bd0c938f54abfbcc05f58920c27d33cffc1d5b3ac7b8fe5316649408bfa6875fc270f055381c87759c67bbec7c2b5b12566810f9be323dffe867e3d21de6b54ac96da3d46033cfec873dc566b9eb4c3f163d0a79a5af8881634c4f62bee30762cd7876ccd7c470783a245f1f074273dc5b2fe3e8a82c11fd69c383793f09630e45afe7e7983da6b40eafbd0854ed437492ae6b9a739d99290908b9ee7a5a6b8f83c2154928d92b1da2c61f4ba2f4781d640845f8fd66862de211dd056be6f0f22d57378181b45eb80f55f8711cb3510f962de2406c41842b7be1fff9242d24aa7a89066f82da5d8bf517909571dd2587e6bd8a8a7a05e99ea2f9261f2db4d6acd921f88a8e970acb76c37c496925a60b870fc2c5))
(br 110
(pk 6 14 0x109bd49b0d372d41479c6529fc504b88297d43644cb49fb7f96dc2a192e98d2e070cc2c1fd12734c2b8afb3183671bbb7f4996a6e8f2b9ae2483d98030732d2e8f0cdc20d88b92e99)
(pk 9 29 0x5161947249dd099bee2872fe0f0ea3c3e9d1220fa92cc679e1836c88fad5158a554a58fda3c5abfbfc0b493228fd43e8753829a505a62ff863b24838631f2b83ee392255430e437d7fc91da847d472f9473212d46ee750b7105699692e89249de7b8e5bab892d020a3ba2bb4f3bf18445d8ec965f21f0c4baeeb155c5f8ac5a6593141f00c640e0185b5fbf97c3b2ba134541925afe12f898e141da225d2feee1975ad0f72fe7715c154b14325b43b8a8a29bfec8a59dc6c443893bb8f184b0efae848b7f7169b5e1d8ff5bfd131f78741f0758b2c927e1f80feb2d9677ef649dc3a0ecfcb61b410389a4b07dc2954bb4c92a387ae17f1bfa78563a0b139de970fc2e497d44c961c587f7671c71cb8bb14dc3f0f84ad22f8c2b11248b4c8b5c6ef641aeb416ec0f8ac91a674c73dc647cc7071c7e716fe4321b24ac54615dd48ab47b83faefb16878578289992025343a2dc7372872ff3a29b6271e319249f87747171d5a7a2d3bd65f43807bf9912b9c41cb41d9b83b0407c30880e6492775158aed26e3b3)))
(br 113
(pk 6 25 0x61aae314eadc1afd451bd15019fc390faea10e784c39bac8ec1be768f13c8e9bb89bd86ff0a0f8ad2e90e164ddc47e6f5b814ecbfbbc968b58acd46d3)
(br 89
(pk 7 29 0x11b8d8cc1eb77e8b3ce9da816b8810f8afe41f830ee20d31701d5b0cef416d96834ed8746c975faeadcf1091b7ec5814ee9c68e5bbaa850e1611e899ee8aa296a2e1d05ae0d591d92e97f7f8eea8e0b9980e8b1ee0d51c9c51e74b44475d7097089c16174f564dd7fa29c80f8da2bb92da5a8c92d3)
(br 115
(pk 9 36 0x3951c570cbee9c3342d75292e96c2b95cb6174dd1172fbca1d3b29a8ac82e93f525d4cc2bdbb830f72d1eeb44dfe0189d8775b837f87bd38fadd451564ac63205d68b5913b5ca7eb23a8e3a317870fbfd2e8f08834c65b21faa95d6a3afe03ac3cc6570e5fc0e5b0ba397f8fa89be192703c7e3a1586faa2c6c4393badc18fdfe1f1ae22a503b4f2fe8f7f8668b0ebae9d3315a2ac9bc9756fc218d0e89bfc56198df50e49d475b92e97f5f3a83df6d70fa868f23c499eff0392aa3a94a393a36ff33db9e214540a87dea3901a1ba36c355de88df58218dae15878f41d0e5fd5703cfd8b834950117f12c346d6e64ebfe8aeb2da0858ea561d9b85b8731a94ebd6b20b2f9d4632d4dc631ff34e6330ba7512fe514ea81551c3ffb2ddea0bbc763fdd6072da6ee0d0477470652e8fdde3dc3a55c35868759e218d6d156e6f92e8ec237e65f37dae7d4cc767a82bd5163151d0259d6424de8a15f0cd3ff930da4d7111f07c1cab3a9dcd937fe8f04a6c74810e83a5721dde078ad04f5641b1b458569745a222d277f9f94ea392e82f885)
(br 167
(br 177
(pk 0 0 0x0)
(br 110
(pk 2 1 0x24707)
(br 120
(pk 2 2 0x28756f3)
(br 101
(pk 6 25 0x26c1e9355d8eb377ec40e0d3de3f559e89a6926ff51b167d5670338358fd62c00d7bbbe490ce9320c1ac7f3053d1785d5146dfa7a59fa889dec36534509)
(br 189
(pk 7 28 0x10e120197f50fcc835125ecc5fc4a951e50c48807148bf178dd3f6bbfc5f35fc2de090f9b28eee558aea241a4d66ff59cf30797f20c1ab4ab0103c5d63a37d4a3bbc2465744967ead718824058e3f408347c0937fa1806b3b1cb33f7f87fa9de0146c1b16c3)
(pk 9 33 0x25c3dfea1bec1f814aa5d093de3dd4a4a41ab3518242cc7871652975deef83dfcc1d873bc16a56ba5c4e65bfcbf8ae931fb0ed76963f059e833a464783ca1b1b8468ba29e0e8e596f9437a1dd679471201a485703f5cbe13a5d88dffe47b4b43a047e839b26ccb49907164554a490215fd1ed77f9fe7e873becc3f0146c06c4e1e4b8bd87edd42659c37f279bf320d68c655fdbb824f30ce2b806bfd8a2ca1d1c9b1d7d9dcef47b5cb5fe01442090d23f1c45bf783091434b8ce8b46cde5fc023f6be963905fd0e1d179de01bbbfd8e0d1f28e13f996a364195d5fcee3f7fb1cef0083688123e19c83529e7f6a2b3058ba0fc9c3a174833d25d7f7fa3cffd70fd6b1c9707bfc7e5171f3bcb10107c360d09bbea47e18a392ac6a54ba1ddf34b5d65863f55d894612a24955d76b2b3c702cc4b148e490f85d52b850efd4551d6675b27ade48eb13d8126cf51b43acc7f160e0fcc38ad1e5fc575118e8e41a4d7b936068bdfe48d1b1be2d4a59c5f7afb35ecc17e2be9659d16b319c2e9665f0268f7fbed1631a4cf38ba38ad4a37f4bb0e3fa19470738301eac7593bd860d11))))))
(pk 0 0 0x0))))))))
(br 149
(br 165
(pk 4 8 0x962e14ee45cdbcc24bf7097cacdf5971)
(br 123
(pk 8 26 0x324d9f9373657ae19b22a3a9dc211413196c32724d8964deb8526d9612fac3c07b29dad70517ec35394fd4d7a398cce964dba9d8175e0363f0f696beb43bcc83332990a198a55fcc93c328ebe82fd12ff3281b6b96cef31996eb415a758b3cfedafc5c05128b32ced3ebec062bb1745c9079f5324b61bfc240b92d7b8e745532dcbd2dd6114dd86cd15bfcd70cd2e5b7d878fdaf77)
(br 113
(pk 7 26 0x35d14fd8b846fb0ce9bb966be1b2e27aead73cdbd04ed7f8e4fa8a34ba8adbe998e26349a14a293b4dfd3c14f4ebfc728ae5d3849dc968b0d4da05a5ac4053bcb624f5149f5374562e19c0a57aa03)
(pk 9 34 0x651cac81e4b6f996f31f849ea2c5633baaed1685217edf32de63f05fa86accdaf01fbfcd893d7baa2d640ede62e63378267ee37c3c8d3d48e8b6e89352f893637f9b0bf93068fd8b8781d14b8eb9432854b8a82536c5f845540e2e9b8ad2c286bd5377ab0c1aca6979801aa247e297152a9c81dc39134b45fd95762e2301e56c8cea9c5aeabe77169d6edc197cf586168797d6428fbeb4e15cc6ca1b08a85ea7e2ec96339d4fb3a1fbb825f55d991078668baafb0363381eef471d728903d970cfaad20cd2f3090423f03c9d9b360670f3181d951462f340967379ad2675b2c31f8342594cbe757a9d7128eef627119115d14334d88556d563a9cc60734f112ce55127bd64ab16810e7a8fc45cd851dd7c2b86b0ca1c5f4b32539d42d1175b8d376515b830f55c961207b7b0c25c514b6b049fa042f8788d330beefa58dfcb096f40c5da96c351c1ab2a4594cdf31702cdb4b32de649d1d948d619adcb4581f8a05f6653999cb3f1a7d5e1154289389580ceb4ed797cedfa2a99ff0ae19d36c5c0625))))
(br 164
(pk 9 28 0x7dd0ee5b5d0ec5d6252cbf4e9d2eea7f5e16b98df611a7514beeb3d0d7f235e1df65f2fe5b75bfda41b34b123b51b5e62f6e3efc5c65c8ea46c77e6697f23afab888b95e8a7e75eba5cc6b919173162ef17e30ec058e2fb170f7697122ab6b750c17e327dea5cc387f928a6fec697258f59233914481a59c5dae5a7a6f1ae367d0ffab88671909d2c1b0a16f258b98d373add836976bb1df6037ebfc2e0ca051b70c382eff72dc6a3387abb87dd72977d8afb74e9f4c61286ea763867518352412e4bbb2d97d333efd472fe425fa09d2cb905cbbff5b9c29209e3471e806c2f57d451c8edfe4551543a59f702f10761df50a76857e3c62f968e4bf18ba5c288cd2cfba66118ec1ae3fb0d73586d2e5b50c06e9cd09e396d8866c92131205b71918749aa0f4eea82e5f0914372d98dd54e19b25336bc72b702f0e25)
(br 100
(pk 6 22 0xeba73e9db0e0f50b5e775501eb105c256480d07a9ca2afd329d8fbe96fdeb6fb396928ab77119)
(br 174
(pk 9 37 0x136c5d46ff1da1c17069dc02c321d7205d8be98579253af8fb9dc768ac92e604334c9fb8337ac402c74370ce8ab7699ad86c5c1a65973a5a5d4725ea85b1af174d9bd16c892cd9c1b40b96a305c6bc95898be38b68e036c5ce40eeb58bf9336edfb873914dea89b25ce99275d50d16f5e034fb9fae425b1732362119c24f352f365c96cf5974b01b92b11969619d8ebb51d5404bb06d8bb270c2914b4b4e9e83d542b5c8761d8e5be0cc09a53cc62398fbdfba6e97e10e45fa9cfaf29cd1beb908551a391b17aa3dd475d86732d861b14b28edf18b8886c76977a152fa1f5e2f8bfafa9e1be4540dd9632915ca592161a13588b5720d0cea392f5728534ffdf643a49dc1b37d644b7eb5e3917e5f3e81cc603379ebed1641cd9dd1b14b051672054332ec3f349b4425f5a35ffbb4b58bec3346c93c2723036b2cb6967e0ce0212d571c0f3b89619bed8ebb87287fd861692c34bb2960d910e2e2130ce19ad12d26534539fb2d620d4eb0f2814b769be3ffdc727d5081315c8303becc7362e9915706d6428e5a6327aa3b1cee17ea00d2e86ee0c1ac5d246bfd00a8e8b05c6925b0d922b1c3974cee82d2cc5ccb5fc4e15562e0d2fb5e19d9a5b9fbabfc7225)
(pk 7 28 0xb87b8bfcd98b95d625ce5079f8bb9b9321ba6e2a4180425e383df17aa1ee339552eb42b8671b0a3ee7615ff815974beaeb46dcb06c28674d8df7dc4b639f4eeaa119daa118bd512c1e19d94b41708ced391dbfda5c3adbed6e3a9ee920d457119))))))
(br 149
(br 111
(pk 9 27 0x31f1706991656ba887ad20cc5ff79af14d72da5dfbde985398d2bb0d38515de34dee72301b1784cc5ff97d98e7700b065705ec0f014ad6dc45ad27784a05b38b87dab96cdebddfca733de12d4984ee2aeb5e9ae1a0340cbb7701168c402a9426fb7f27bc9d9cccf1d81aee5df184a10909b1d8319c392da5d169bb2b8c76094971f931bec0a557246bddc6c703b51de1aa182f522907a09f64d2520106b1720d2eb70570b23ce2da296b1e4c3d07829a4eea1b844efdf44499dab49a323dc471ed49ca539bf906bec660acb4ee6984d453a72945bec8b60cea2249b7821213035db1c487220d121df91ff1e95265c60703edc720a5df12bc18ddb3ce3610c5dc0fe10e414cf3672bdc3640f9d38b840fe30312662084af6f0ecd7ea60c10a7406830164cdf33c06306f90a15d3c4d15c724195f14a31654ba8ce1d7f7e345dee2d8edc7fcb201aa5ffc6457728f5d20da78453a8b1ad5da48b37899b)
(br 156
(pk 8 37 0x34d543c918b8cb4c3fd4df9b91a670efe6cb60dcb395e26af739e4c0ac3f9d14c6075eefba2485d684ce7bb39d8303e7419ea06fe473e4a0c16e5375aacadc1465fcb877f3cdde229ef287240feb1480ec9678ac20d69ad1503adcc2a6f73be5d64e44908b66c33286678c97cfbc0f933afd88b927a099f81eb73a8564fee0688a1aaee4bf75119ccd690ac671c2d50d76769937542c7417db8c0e03b54dcf373cb819b18ce5db492f362d3f0cdb81e1a450aeb028beefb3533cc57a8badc69bbbd041a3bc2917bad14efe0519ae9a0684263aed83091029f8d3910fceffb5746ff2f3602e545070b4de199f9214dc339ba9b5db1d86d4076699a073f07a5d94a3646151986fd1e31a99498e26fd906638fde98ea37620ca2b5ca493fdc079be7a9)
(br 91
(pk 9 33 0x57afd4af0508d6e9335834fc33194a134dd166f5d9a53a1dc50c82fdde159dea919d759c32af2ecfb9d3435f5a09f8652fe67595e82cf033d73b177d665a09ba394dc65257bccefc883ef09aa476bb6452faeb6b451e47f60698fd70c3e5a79f9294ba8e6b0cd3a32900b091491c56e2b77debe4893076ea6384dfbc8372e89ad2eb4c29d7f22df983f2f829e15fc8149f219a88682b86a9a75194268b288eafb9f99e0f066567efe59d41fbf89a634bad38a2e48b6740dfe4eb1ff9b2c5bc37de50172261753abe6c87dced33fa85694b11dc18149e6752bd3dfbc068535cb3f5a98af1198e20fcd961f7a9984fcea84cfdfb9c928fe9936e20dfbb9195e32932e5f9c19a8e0a3bcca28179d76c70667cb1cfd86bdc4baf5971972c0619b35e52c7d771cdfcbecfba0b91bf7b2a2ac8b435e67575bec236badd4777855faa29bd4405fbc2312653961eb63addb582433d5841275d7c31ad86d216d1cd3c35f67bc2561933ea61a916feb246716d3aea706498cadc2beb2f9099fad37b25fe2d6a61169db8dc75ca3c580fa39b38b7a8cdd9260a61b232cd7bb19ceb1235d65fbcd9c1e26846b77ea86b79ce76bfd9b9f39b)
(br 101
(pk 7 21 0x320f0653d5af537562eeb7dcb682b4a3889fbc5a6e65046a70f2af142553169530f2b4d850cbab08a3993bc2425412fa2986dcee50d6eca5b4dd15f6b20af91d5687efbfe9534535c281557c5dfaea3178aa9b22072a72e1198bb081fae41992ed8b834ab9fbf7bf735640c02be728fb8b5773a6dd5533bf24cbfe05e3)
(br 112
(pk 0 0 0x0)
(br 86
(pk 9 28 0x3f385433be898b9de6695e2ec3378beeee598b8957b9f98bddbf52697385c7fe73d4c32d729abdd57739afabf795c030958ba8e6cefd55da46b4ce1db486857317e74683b9bdfab2eb4ba0b720322b0d4fd9a5feea9384cbb2342341318fbd2efdee88e12a88d71568ff3f1ff1505376fe77bae293872254f5ce13b16a343512e2e51fd499bfa28ad26a9a5d079cb3d59630e29068c21f8353395c8d3060a8bc5ff90ebfb84612277fd890c1b17cd3bdd662eb645d06e45b78fb82426fdf9a63039df9c82cd2d89a753b95cdc9de1ad9c53509af75d9dc4d32c4197fc61fbf9d6d656e778cb22eb5a973adce023178bfe13e650c1231d4bbde4fc9abf9414dce47d65b2bd8bb34017595ecd62f7662ebbfb16d76128375cabbaf9876e35966bed86a9ba84a6106c525d84aea54df201237f467)
(pk 8 27 0xe77509592e25f54c284afd3b8668a2c5f9bfb7a2992df1cee151933d14d215fe5f72ec84619ea2eb658e9a31f5052079beeb6484ad3edccd31badf3e6d73aac8cbe77f2033de5357bb5c6410a89fede7e1ff19c66f00aa89d6b6ecc888a1472df39da8eebe48e4680526a9bf4de5a6406e14d3dacde7749bf4d3f96457c943ea0f39d1a3bff394a1b19947bfce880a4f9193bff87de57bbc9bb2eb945961afab897d44ee6f2d08ce2f94dcefeb1c515be2510e71472e372c8d1ef6f0af9c8baeebb711a75ad09527765732b0c1e779e53bf8fc488d177d6c846af63e6ae64fef29def2affa110b38a7e4e1af7719bcf361b8caf75ad11b44336e3272bac0aef10653587d448bb0fd719c089bc7602c971b11d763b9f8679cb47bc4a9361)))))))
(br 155
(br 169
(pk 9 30 0x1d5768b2d1d835577388b0a569701dcfae3ed939cb5368525f933ae9efd33c458548f027505c5c039d8473b46f38e047bbf406d76e4fac95906b7c3b35712d9f8c8443b02c09eed726e227d047594937c93787bc98fbc9bc5245316e3570f73e989238ed48f18c895e2e07b8e8e3ea8e51d9302df00c81a3c292057c3dc9c0315845021f9348fdc6fe5059267fd8561228100b5df677bf91fbfccd383dc2b5c670ca397c6628e32cf5c708a6d16c91d4ad474cdc6cfcb8b26ae40fe9bc63270ece3a3f3856159ee113b502776a71c50483cd515681e55d699385f619a91159dc648d799be27c37dc6f28e6f0681a2d65cee2c5d86fb408c84515e8a3eb9eb8acaae111288b234ec2bd70edf71ecccd79b9af926bee4e2ef385bc41d7110222b2b9ee068cdfe2d320ddb38e0f7db0d368b192664e7a095bdfa75810b75e8e379ee0641159bda829)
(br 129
(br 189
(pk 7 26 0x2e8187158aee2723b2d719183031832687ba0d2ed3c8a485409c70196b0902d7c931d659640c597236732504226eb5c2e7d8912803e104a27a8cf71a38d41e4e16cce81412e5c60f352f95f9921df4cf38f8a2c8b128ed7637a888b8adc4248da3f3846d91cbade8764b884cb1bd85c60a79fed7094447dea4cf028b0d0243de6e3649f47dea612d9b)
(pk 9 21 0x1334387bfa7ead21c4ae0c0f094f5be4543407d53d9b7d19f6521eaf97e3dd727326efa5f66f09df2db5dfec868e04ab4d3f9d8691dc661751f8350e811570940e66096a83da9a78c4fa877d99e0d352b1644a811225c2eabc576cb3ee05cfd14bcccf3e8b78b0ca224121c7198aee3715d94726d53a8fb893dc1ee7ff67e8b39fd928e234ac2bc47094a2cb30c7e12fdc17137eca3fef0ead9f1fcc55f4f757a3d096cf383ef5aeb971e99e7d5943972e73f7866c43f3849beb22fb5811a45663544735d965f6699efde810d3b22a5a3590e6395c2b22ce51280f9a18f190f3720aa9da8e0ee1d379b32a6ffc77825aa1a651d8acc18928eb90bf4cc92286e6bbd799673ec4a64902adf1be7ba7a8e691c12c38463dfd1ced711f086ba39477a56d4ff0df6a25417a6a8665ae9f6c63bf5cd72b21dd6ffe1e2ed))
(br 164
(pk 8 25 0x1fa7d43d579ac895f669ad3c5fb84c208e43c084a59175c3899ddb026eacb5dd499ef73d7d9d87a12aca6a84b858665910bf411f88aafb571da3be0c76b2227a385fb3c877e9a9675226f99e3eced2f3389d023151df71da645aa380cb9351db8ce23224cf3e8c4e335768d5c754467598dc22fcdea1b22e76b8462eeaa8e630ce5ccf408c8c4b6140cec27dc8d2ce813ec33891684a8e579f5c42825c5c129570a1a051ff3cbb573b4774cf353ef98ab91a11d0276f5117020b9262e0a610bd38ee06bce88f46750d4fcb29bed3724e5d86fe45ae771bedfc902a2fcd41b764bb48c78b9370b9fdfed29e63d728e253f751de6247e53ffc5)
(br 174
(pk 8 21 0x39ce7335681cfb9d9ce12d38447b8624c23cf02158951a7bb8a0b37177d9e84666f38b4568b1eed21983df86130665b4ddfe2ee38cb73aaa04e38a4be70f50cc257d8685f3869da2e6b45529e8717e12ddb0c2319c6b0c34e19897f91c3ce70ad38f1926f7844d3361be0a2be11d4c88ed23ce6ae84affe1079f62ed39c3150ecbf14276f40bc4fb94f023d313f01fd4e719a3bf93487bd7847e05e9c2220537cedcbf934bf47efb947539ef18f7883331b854e86e6b870467b862ab51da84beb2c3068fc2287538f7a8942da3aa9f7175da38e6cee2b318bf25d6d29e0743a661161b1706a9c69fb7f8671fc5)
(pk 9 29 0x51c0be52da5c97610979dd68a4ee077fa149cf0e3bc54dfe751644c246a6c24ee07057f805a78ae8f4e0946616e2a4b9ee5a07594dd95febe39c1d95372065ccd5ffb01456772d20d15439d389c62033d40b2f50eea817408489902823047190515f39eaa8666604a173d3eeab94e3094edf465350cd348d3d0ba0f3b1be14bf00ff36f9023dd8e7a8a4dd4556caf5571a6ea14296690ebe37d4ec643f08b687ff22ad61bf0eeb5917e6eb841e5c84a332fcfd887129d8cbb47983d37018c426f6587759ea8e11acfe87de86820f4ddd6ff01a1d86ca0a0de21fb98dc2f3e76382b173eec30453dc91574439969f65720541ed3dc457ce08490b72032e5c7572bffe53728e9b99a1ebe40e496e9c7dd0e3f409da0ac51d4f5da873599ee2e12af19244fa6e44699c331c201f1d5c7de8e1f7cce7655ced4ce226f16e28199f9bfec11613093fc737f0cfbfd115f9748730f16893d710ef8453afc89fcd54dd5da88480e2b35a88496e28cdf320dcc6719eefbc707b14bcf1cc7126cee17a6a4c1e5c8cc07c398098e648aacbf3957191ca74e3b68e53f38ed7387a2b0f28fa0339c26ab2956889c99c521d874e10a868d6cb22b85c6ae37bd648ed63f512b5)))))
(br 167
(br 129
(pk 8 27 0x1148adf53a0ab1c5b2e12219b7f3bccabe2fe637dbe819fec54d5aebee2578463945452a71dcfc3ffdc65eb87ed245265efe068b5fb93dd9760b80a5c978714ed74b867cf021f977ce7bbec3c93311c061f540f1fac96cd8e1037297f18818d47ba5206c6d261fcdaa9dffe357e9475d02974553a2dfe135217da6c53f399f648aeec363a34577299e77890fcb48d01e1a7cddbed2e59c97271feb39ae38fb4303e6de681091f4261c397f83d0e6fa668a9f29767f5286574239d0cd409f9a137f2575cf36695d9032e79fd92f8e2d5fc6a0ed701f0e5fcfc31fdbbc6bfe351353)
(br 164
(pk 7 18 0x2a6c7c23188c76aa697a70cc11bfe8654fec2da9a1d1487e5f6ca6dfcd5435dbe8d577ae7db49d5e6e12f9f9fba1cbbff2212ab4abc53bf79ac2eabc57afb726a45ec68722f8affc5c0ce33aa7fb8fc720611ba2392157ef30687ded487f4d00f22318cc6af353a2b841b26a189)
(br 169
(pk 7 25 0x21c357ba7433b174daec721250c1e7a6781987a86b47b2e9b09e70910047bced4270844ebef8650c09ce6bf631b85f68ac5dfc9a82bc0ac96a743c24f64703425769b4091082109117c3cc3fb0331740a8e8da6c24076e50d2e013b57f0052e008797f7c8d20f61eb8e7fdc025aae943199ab1dae7e46c247e76a842be13562e7d073aa6d3337d2ed76197fff)
(pk 9 35 0x7d873ccca25148d66d390ecd51022efbcb32addbe75a75ee397fade51485a8b40c6b19c9bfdc3c40a36756a239ac9cfc4338780d8e1fb9f79e9d438703ff6ae351c46216aa18d46215a19c3dfb97f098a8fa29c3c0f6ff3a5c0f67a86b203e1328b499d022b7e81ed6077df3a2cc7314e9f87fd4fd7a1ae545533fcbafd3796b879c6a1750cc18675ee31594594fd4053f340f8e40bdf33a818b34e7dd0982a74f526eb74d061a7e73356867554eaae2f64570a75442104527dea1f3bf7438c53a0f137280c33a134558e245fc8df7637da4bfe2e438e74bc3d3acd74204d58f8b86653e5e7234f4ee125fc06fdc10ad3f533d3b863b42b07fd47be53d3636fb08f856e3eb53341cca331ef11dd7cc69743876dd98b8eed7149e9a5f99bc23b466fe545f631cda1ccae70356fe8b7ca4ead9cb70cc0c4d9fb9d464c32347a8099ae72398dd50af8cb5eeca33b88ed2ef9c1701b2cb878f4620163834eefe4d2cac37ea8a349b1775c650f0685d426c35db170ff352ec7002fd755ba1d2eab8e6f6a9b2fea1867ff))))
(br 169
(br 179
(pk 8 23 0x1befb3731a1dc4ed4ccdd17e8406319d9bc4ee10fc8dada53dbf8bf370f03c3499afe1473bf9c5586bb3780cf48842536c5d141c825f711d9bebf20f31fdbfcc72839aec028dcb9582a5ec45c0694f3d3752e6f8ed1521e859219d3612c5d02a381fac73bd00387eb7d86a05473fc3c9719ce7c5c273f266817716c484f143b25dbee703b24fa2b43a2853dc3b3b58b84a0182951cf9b7)
(br 164
(pk 7 24 0x1c225dba3b3af5a9c28f57f1c8b6dcee168cd76b29eb4dd271b5097f37d02e763a5e1c244b848853b5641a5fdc22df5c54f917d4f1405b3c419cf91ca8bf784b17068fd6ff6439f212f34a78c0a8cdf47d3b28bee46ff921cf77d8f93962ec64b9f3fe3e5150e9d13b9d02713dc817aa1c9)
(br 170
(pk 6 18 0x18e29034e7d759367b90f148563f3b62e0f78122af8904beefdcf771968fc876f5151d64dd9d17f227589e2a590d0f7e275bfd2f6e1f92f0f1b)
(pk 9 29 0x10ea12d17c87a15b3b56e271bac643c6d2ea1baceb3b3fcf5f7c4ee0efad4361b9d155d7eec8becc6b71386691cb50fc28a82a74615ea3f03348149dab2011c8b7921ee0efacbfd5862731a08e43403a3806c9310062c0d1de2e1d813a38ba0a86b2e2873e4333a8cef336749a2cea1a22e46e38dcbce9d472353aee1f8f3dfd76b24196c8d70a2d47a8670ffee6c59c3ee7a0f039b9c9593dd3a7c8e5474103123acfd768b0f719d867ca2f412056c4e109f60537d433b08c5482e48b5e283ddf619aed5d31b89d876b6f974c8c389f9c62e0ab6e2b743a2f79ac81f05fb8130953b844e8aa19aec6b4f33191a5b18f9cf4cb1c8c62eb840e31c370fc9151387a2833d7079d949da0a3163b5fafa96dc26bbd0b7d50dc1bce3902d1c4e7383e440abe427048721ff76bbacbff6411ee122f345a702db9040dea0a6366b809b5dfbd3ff9588a37d155b1eb8a53c2eeb9f64efdd4335facac7c96c05219b9c4efb83d0e12be35fac28f96e9df6f39cb61f96bbf7c6c199ce09bf93acdbf783de6fb0af24bee212fd374774212cdc08ee2ff70a368aa6ea44ee9d455b829fef9e3))))
(br 164
(pk 8 19 0xf72d0f71dc986716f9c2ff271b0ec3309fdcaaaf2af59d657a29f80d3d8d9d702e70fb458d371f47e4a743a367d5b35955ce27a8b608fcc33bf73195e19819c7bdd819778e73dbbf9972295e8a8f746c1a6ebad65a476a72facabdd6fe47a7e3511387aabf4dc46c08766937973e6539a62903ce1db1e2e46d2e693178725e29bfe192fce19cc63fd70fc2515ce18f9e0457b4badae97c9)
(br 170
(pk 5 18 0x65e1554398caf1854df7d409d74e0dea274ba86118dd8afdd6e3b)
(br 177
(pk 4 13 0x18d2ed4b60f458af9c06eb64bf77145)
(br 179
(pk 7 27 0x2ed8bb283d14a6d92384efa8bf21dd422fa1d9cefac37183cbef34d0e787226f1d466639d9eeeb0ec99ce5be73a66678ea727ba2aeb37b1cfcea6f9a5bfa0592eb4dd8e5c96b29a294d81e330683f06a8fc333873e521da342eeb82d95e3981dcaef9c249987b0c0f99c3396a6c0dc4703c8e66916987cefb894d1d55c18edbeca6d78a3e4cafb4e7522bacec3b831b)
(pk 9 23 0x1955e55f854375a85472c9ad42f4b481a2cd4dc872b4ea5c75e162e33d7d3a870239119ec8c5b4f2fd38c5cecb61de495933b250e2b08c1e4914eb7d2fce19bd5372b1f78666e9d47392a745215afa5d0e691dbe9025f79b786f9f4e5429b97d9ac5c2fc0f3dcac318739e74a2fe4d2c74dd3acd62fc662e23aa12e5611a6e8a43c768b3ad5758b6befdc1a53c3c6c81159927d0cfcb4fcee18a81bc491c8a47dea73258572bf746d2e3b8a1be11c561e653946cc6eb7d64a1d15538eb6fa6ecd2edd6ea1ec47235e9a761be760e1943df65c0f5b01f912fc3b198c2a62f95d6cdeab2962eca86eeb3abad37499d9d57cac396f8f4d3937f8c01cdd54fe9a7e65fde1d87e729b618ad53da40be481220f64b29d97cdf9707fe9b1be10727e5f0ceeb63a6d2ecd4421f43d3745294f06b17319bae30af8497198ba3d0794257c46ec5d7))))))))))))))),
(br 124
(br 166
(br 115
(pk 8 29 0x23724ecbfd86c932594cca6dfc57359bea7ca8f4cccb0d2a5056e8b2fb892906bbebb1f857c93f7fe91bc9a3f9c617bc8dc93b2326ae53d9378854cb0d0300b59bebddc67cb8bfc22fd018c4deb145b0c92aca2975ad3de484cb1854fe89156414b352ffc73287fce26aec9295d8ec6a9d16b3f601b245700cfd1b98e3f3e6096a4aee358fb2dad7a65bad4772d86c745915dda47aa90625b266b589830f3494d20c5946f164a1ffdb25ce54e3892a595fac97fb299ef4cdf657badcea39f79b0b4fb9a4068f4facac5ea6cc2c92c5bd167731e8eff61cb81a15c3d3e77bf733cd699bf56efb2db1aff4b98d369299)
(pk 8 26 0x1bd1bac833818c56241a8aecb46419d6e8a8dd0434760cf3a0cf737f86ba9d2c7b6149a05ce2e702696c2ff71916749d6f1ab4b51457a5cf888116e96ef1b9a5b89ab9d73d31f32628bd409ab8996d3697523e6ae5954b8d025f2bc766f0383da5b9c64728a8dc28f6dc73bb8adf61120cd2fd1f8f4eed32ceb9ad22add2eb98ae5ea925ffe3139dbc9373b0a8c65f79b1ce7708a9c72fa0fddc975b9de635137bd4e994da46f19d26be3de787ddabb403385df89c4a9e76b2e66fa9d254b9ec2bb29f70a70bf4c29d13afb9aaf8adcf58923718a06d5f2417dbc15c4c277189f232b25a97b9f2c58ee6f7138d4d1c77c7))
(br 141
(pk 7 28 0xfbbacfab33d4dac8fdc4566ae10797cb66b0cec945ae6fb0a74bacc0e633259f3c76fb4946fc971bb8b3494b6a531dccd4fb83c15e9367de4c7de2cf9928dea446e32a73195efd45e174157354befa4f516c92fa6dba27c2ebed5d75b9e63777fa84d4142fa2dc4c6a59f3782addeac83d140e972da6e97aa72953448ae28de091e1641e7)
(br 106
(pk 7 29 0x1945228cbbd2a4d8c9fc875791bf7c2688bad4e27adcc60a8b0a954dcb6a2b33295a5cdd50a2afb73a287f1102ff9fe4f0f606397c9fe167fd481724329ee2cb3777382d537349469c6eeb5cd6e5798d427c89eb321cef5bd4a4a9f6b3fd1bb1dd66b4dc5f9ba0b13dce63054554b526c834bcd6eb06a8d3a955b83cc65b039851b9dc16972cddeabb9d8eb292aa5e9538d)
(pk 9 36 0xb9d9cf94e38bbf24d471579bcd41627a6f731cacb4c1ea92d0fe658d27d92899f78247c6e8ac97718b8d468b12c16a2ab9fab565a682795490e1e64acf9484b8dc69eb326730f954a2a371fff93fa42092e4d8c7dc48681c67f0d77ffa1cb58d1fae6d3413a637458f6795159becb69709c716e0f65479931f4c56973f7fd5764867be0b13cc2b2113d5cc7e825b1de379d1ded346e3b351edc457548964eb0aec241c209ec0d773bc76c98a3384ef4c6e3d96cc72f208cd1c3bc96a93ee0f2da8e9746e07e7153925b2fb4c4f31c9f3d96dfe27a3cc65797c964fbbc3d8584b387fe373a47b322cf4b241e8de280d7b6627f2604a946eb3e70368c7fc6efb87b072379d325523da1d1b8ce38bd38c119a391bcbca903d521a278cb4dfe19d8e9d4bf1a1477326749da3b9c7b9281fde9e47e41a8a052a6ea5da633fe198a978f6a99b))))
(br 154
(br 115
(br 111
(pk 9 36 0xf85d37a669515c1b4dba41a8f5be524b433215e6a260fad8641ca7e203f252968aa7188c1cccc8855560d24b167bcf01e640f2baad8c07b29937f63a51620f320d08cf49e0f96ce2c73263d70c68b1cf3cfba9490b96b7596b9fba4a3f3e318230f595b85bac92b1dd2db31995df455331598d4afb03ff91881b33984c8f66c91c1eee1973e540d07d0866bd8af2fc8b640f52c8b4e03f2a9c72eb17e8a3ef8f07dda078581c9c24a3eb20b5298d331395cdc29ccbba4d133b5c199e139ca945f8466f05b4f4ddd67b1bc1aab34b6d76c7ff18c1e2ff8c1195e270c7f74aa262157582c4f7fa6e769f7495de0336ecae915a9d8d9e9b8efff32cb7928cf070ae6d6415fda6faed3cfb76a661973c7c319960f33cf5c6a54dced29743c47dcbf0b76fd60f9eea416ea4ef73d425fbaccf7fb720fe51db3348e52d144f07ddc72e11382d3faf27d765894bc74589e4a4a9e0b4fa4608c34f5c6ca6d7936ed17fd41f07f2a3c45d9aa57582fe4c9c7b24e9cc65b73c333316f25d3ce7bb89e0f98c4fe2195ba541c33ae4941b3e37a6ffe1bedf8c3187859feef123eaf9)
(br 156
(pk 8 27 0x8a74b1b3c3cbdf879eb21fe3a8607afaec8f3ac5e1a07ff80714196c335e5774d9852563b79f6ff2fa2b1eadb6648af41fb9e92b272be62d6462fb3b5d6fdd136d9bd4a3d9943d8e2b7f9ea28583272ef192656b1f645b6578643c491a50e41ec9494f6899dea18722b633aa2c9e046642e4722ebc01a1ea1a1b99caa53d63bac9b0c87833155e652b22f6f4cc334ea1bac7c32c6ea318599684fb27a2673dde4975eb400c3c0f928fbdfeca64f4bf6e22c8bd8d6e52c7b19ebe6564defd6dbf73d64bad1352b5e197df7f194ef8a0e1ee6ee3)
(br 106
(pk 8 28 0xeab87cd2e906aae2b34b66ea2aa722b197ce153c57733dbf88ba869984615ccb4f1e750152f937c48b073f5c516dc5ba35b924a3f57116559aefa1b81c1e117533c5b25a110dcb684cf3f51a8b035dc7c878eb1fc8cfdab6332192284d330545f957928657d155381bfbcf8a78a5f4fbf706d56a1038494eb7e39245710ae2c11c3167846c95b91584333e7ae31ece411752206b3ccb8a8514d69b846b7719e8582b32a1a3e3715e8f718edd233e6e92a37779b6496aeab751c9de632f82d1b8cff86f83dc211c6e9995ea76531a7ce924f7f07aec8fc76d8fd23b299a4c8651bc94679c93c4956e5b4cdfe647b11aef2dcbf64a37a9237eb)
(pk 8 28 0x722ddea299ea763f11f5289e4794b1bca81a775581a3ed73880cb6fb4d984ee1f70c6ecbfe7fa371c8ec0d8aa74fb2f58b71db1c7df7034d753a1bbed65feb145937c51b9dc247ccf4aa94ac2f869c41a3ec648e7fa9f297de4196eff07ca81e5627b7f326b86c6bafbecb380c5b6bacbac0e2ff1d4e2fbb54a2f93ca59c6ff2d3bd1eafd2a89a940eb18dd423b0c8591bebfa8a73b984f3631cbed163e279670937baaad36757ddb792069ecff067fdc5d2db2b81a908bfd745e52dc2e2db55b2d36f30cc5feb1eace8996c15b59832465f16d6aadc6a1718dce2ef07eae955299e193bde65b6338bfd1bb2ebc7b03adea40f5156959ba8dd4ed7aa5fe323f25))))
(br 117
(pk 5 17 0x18ecaff1dc7d2532448468738f7c8d757588f32075b8e49ced719c6a4760b)
(br 112
(pk 9 30 0x1175c3ea1a55c199f9b0ffe8f3ea26d781d647bf5708ed9542a74f8beca7ee3e2b46ea3187a948eb93bfe4787dbcc80732334f9d74ce678ec0611b85467d71b24c23f5265228f864adaf578877733d468dce78fb8d929f3d9fe32dfd625a3b17e91cdf70a8c8d158588a654349a9e948dce446f0ea90587f8942a977c3ee0dc67fd9710c9583fae3bf51c9fe17544546e0023faeee95814382d4a0754bee7eaa6dc3ee3099b525657aae119bd54cf4503d1552f92377722f0953c5e63e4ff3d5fa548de94163dbd1d5ffcf551da7d15372787646e4a8ca746299ec82c06e355d6e9f5481f9eefbf41f86e73d4b0c87d9e0ff09e50e6f64b89f7d301f143ba1ba4719ef9ca48e3e6522e5dbee2ff56fe648a7dde9642c15be4674cf23ef928981ca13ee720adf7593b01c4fd7954fb9f3feb727)
(br 163
(pk 5 23 0xe903a3e281bfe0dbba4cf273d856673f6c1627b4d255dac844243e7aeaa9)
(pk 9 38 0x3dac87d8e3dcf29bbaced08caf59d57f8ed6ed79adc25bbfe4b52d31c8f4ab52b73e7882231d924af56ed313d67570c9f2d30f8fc7b0d1ea343dfe956043e542c7591d80dc6eb3bdec511eef495a6323fab00c4c959eea51eff870f7461c366a40315f1e907ba919610b3a632f96387c576e54eb31f2dc889167b22f898f567a312d5f0c8c6ffa9db05f63539bd2396733c234596865affea94062b00e1fcb7f99758638ac706dcf7c8a7408fdcf6794ebe3e3ceb914264a29ccb274c43d54943eff698adcb1fb5cefe4b09df72f6c07917c7bbee5a4a651315b24c9778ecf219ff69b5e07271c79e928f739ec287375b5c1a3f2fbd0c83477914ac00e47215326b246ff72c322b0f8bf63abdbac228aefbed509ff436ff49c1a57a9cc2bed33d7dcaa7906a1cf9034f6d31d8679ee33d6dd5bb8ff1399e9b846eb70a2bbe7c87bcc8e58eaa8cd6279651ab71def50edb69859fe2acabca648b543e2b3ac6b99e915b96b20600fa576c73488ba4bfe2d793e4f3c90bfdfe79a7c6d7bb8bee7ed9e82e740caa40eff05b6d768b1892940b8ccf439ef3ea96985563f1cb4cfbf5)))))
(br 157
(br 115
(br 156
(pk 8 30 0x563ecd7eeafccf451fa262968aaf1ad28461aabc2eb7c77719bcf5566c6f914d347c3c0f159bea9e1acccaf5745f9a69da11bf763b6dacbb52dd2dd1f62ab22bc0e1639e3f1781e437649cf59951517ac83604dd6077482e9c8a0583a6ea544d1eab7063f4cdfb99e6fa9d2efdfb03c0f6a0fbd5f266494af5566b24aa1a69afdd8e071f4dbad13455f6b2a508c165f4bd0c07b96d5f6c775a9d4a6341d4395015f3c9515941d920f2fd08dd3264c07e7a2a2f758e783a94b51ea18ac2c8a2b0d16cb95594c1606e4a5c3ce7f48506a7ebbb7c6b1e1ec707d1e950697cc231538c1b5458c2ee45c6aaf9e0196a55264857b99ea550c45dbfa2ff71d21e5f0f82d3379cb806b381e148a7264974796771a6e7aeb495de47926143ec71c8cc1)
(br 166
(pk 9 29 0x1d66fd3bf706135f3ff737990acd6672e8f29f1a3f359567c6b453398398d4c29221e35f30473ed523b67864a73e834b7cf03baccf119e633c3df222d1f4ee780c2eb4f2bcef8e15bd03d2ec317eab9ae280da907b295e7ac35f2a8aceee706a3d3e8b0469a722298473999991e570cc37707cf37b918854247e4b83f4f2a596643640f9372c97c35106c6e7380d05cfc90a9119cf06a8f66c72552b17e49e38fc93e78deeb37d64d2a2821a69e6f82a49c6e73e910de1b9239ea806c90d63f2c8a09c7c301aab1676970a1cf32c23b3555ccb72d86a20d17e93645489f27dfd1a8ad2e7d8d4ad2e99bf4ee8be70180bce554bb50bdbd0d4397bced62d7d845652e65ac4d673dd8420555c6856f91a82cf85673e3c6e35968a92b1676b56ba478d6d4b5a46a0f4bbf916e53759a071ee3efe739067ca2c154e08462bb09f30acee8b55798d6f424e71999ea26e4f3dfcf72a298453b503e34c6a42659f45fcf16a868a7afdd64b2f96382abc2b3cf9c65126fa5de76592772bc065b8725)
(pk 9 36 0x184076b47aac7ee906f3d8e8993e22ab9eb34b6973b8181c93e739ea51ed3d16e5844627ac745ea1a54b697375152b3278899d157ba6d17b9611458c4acb68f43733ce473c5eb593792384fc955e636bf07bf729195512b4cccf06bad0dc9fe271b8aadcb59459bd8e0f4ad38a72b37a1ba55339303dba522fb53cdc0e58ed585be53d4d515e6e83cdf4ddd6c77150aa5934a4522d3bbcaa16133cf93e0ef9246a745b8d573799eeb37cef0588cbe494cd03e5cac727d2fa26e2458f455437582d365b3bd7b8fcb381677d137aca953f1b8db1f8ae22ef3e7b7f58a4d1ec706a55239aa1b9ba6782d4a0f02c1e0e649f7174a5ceefb038c8496aaa40e5b509dc49259f2b7181a065488c7ec946ef3821cb0dc90fea41ca7eab24af2fa2bcc0dbb3f7f39556c8a7e1e550c8351bcff3c939b39eabd649d221ead85aad862a41764b575229baa7b25441304f3e783a5c45f3c9fabd203956082dd29775bcf1c28079299e7cbad7bb34b65f190579777a6dc47ea541fd)))
(br 168
(pk 0 0 0x0)
(br 163
(pk 5 26 0x32a23e6f078f769ee932e6d66c73ca541a77bba2aad8d05a9425250ce0aa9)
(br 86
(pk 6 25 0x10dce51e9b8ec45ca58c828491fc2a75cc39197d0f97b25028f8f99998d8737270aa96af6b35271b5aaa124ae281749de7a5f2abde7cb6c65dc77ae66af3050c93a4a1203ab09d1aa3)
(br 113
(pk 8 32 0x7a3e9703a7d3387d26f35140a8c8d4ab507ff427c692337dc2071befd9280e496ad49534e3d1107d3f1615aa61c2ba119555629307a5de858394f9447daf7ceb0fbbc1f5fe784fbac3e039bcd25039d83b8bc84af69226f87b88a67356e4b32150f7a90066511b9a47cf07fcf4f95dc1a861381d3edb0f8fe89cf05bbf46123e7f38524a0a6b8a089ac0435457b351805faf3095107ba5b63f0d6abb9de9b81cbea9e2e5814ee693b4df5382c0e87456f)
(br 164
(pk 5 13 0x4f89ee6329753a4d2f4dd0e5f548e364c2a18a1f)
(br 110
(pk 6 32 0xa1191df6b3454bb8333d1e93593b573519acc248dfa1385954c91a5b711c6671891a11455142324661197ea8d667cbe0442a7c1aa359234c26b4597df23bd08fb92d4f3dcb0cee9)
(br 108
(pk 5 17 0x2af3cf915e15432a9da1d5203c946b2f091fbcc1ae90cee25b)
(br 75
(pk 0 0 0x0)
(br 96
(pk 5 9 0x4f854783e721c93916fa190baaa3169e9beeea9)
(br 87
(pk 6 19 0xc2d5c49fc69ca5e937a811a81b61929c7854c6a4b908eeb9cccefc5d52354640bf5734377ee11a2c5664495861c92d49f2a1)
(pk 9 26 0x234662db91c9abf52f575377d81cc20b10553ec88ec8be971850f822b40bc1945c168aa9c769774a29f29f0b6433cdf3b45632724e496e64ff1205c5a91565b957b4bc3e5a22ee34ce113df53c6a32fa247650ac7ce4938a5b4b8721605b0990fee13917038b99ccf872d46a76e2f45cde9accc71a4707d3e6fc0b5193e403615908bbd5508eebe4b9a96c8703c958d30badc2f35091ae35254d18be3de71ee935099e793781d4ea91f21eccc5f84d4b4f3b86a61538f8487acc67b78d5e6a9d697391ec50f4ee3ea137d18a907f9efd451ef2e773ca84726fb2291a9353783e1e795cd426781cc839aaa2fd1fa841e67f10447b83c0e1f23d0e6a83bb22fdcf5b263f738f8f72860e24d3f67832479100764c9e5734bba42a5416551a87d28d4350f49acd46971f87c831bea993d44c56195dacc8d597e8fd46e3088647ef918a27cf3c9542c8f15e3f731421eb32ce47d198399be556f2ac151939f488f771a47246e95cc28d415fa7905ac902aaf93b1a81eaa141c7bc5a933cacbd4b87cbe59c648d79829c938eb3a55e05e79e4e795d148f93aafd508fc83879b))))))))))))
(br 115
(br 166
(br 106
(br 111
(pk 8 28 0x623b36298407331ebd8b3cceef96388e4ce56bb6bc220d16763b1bbaae068a749ace4a41a8adf783daf6aefbe8c7908d4df494eb613924d88eeff50e4c2999293e891ced514b661b718efa6253c58317d63bab855c2613583d163e9c8c31590a5c63853ddcefaae3933c6388e0e5ae673225f8bd099ace7717e37ce5c78d1424e3c731a1a7af90fb4e99c919845f9da6fb2108caf55d254b8fbc2a8b069acf5c6a4188352519f91739e9c85)
(br 167
(pk 8 25 0x150a81aa154688de2a4422bcba6797c9480e6c473ea9e0aee4352554f7eea7327e4c9173a5c231f9ad8fd4b1242ca623f7b1c46ace067773b2c59d4fadf08da456ee131846a737c727d253143598c398df1be11bb8c54891a236dcfaa799c46a2db91c8c4fa93ab98d3b894b7dfba4c6f97e3ea358e1df7227ea358472e37edd57fd3a8e25b976b078fc1b1b8ef2c7f4b48dc4408eb6a75b891ccc68bc6f572dcfc2ddcd7b24a7246efd31613a890abf7546aae99d2e8adc85)
(pk 9 28 0x1440f8d648fc4d0ae9cc9abc51df5e64a9f7f644abcccfa1398dbf8c54e7a8b644e44698e2a65e271b70dfe25743fa2f9638d61cc63cd1accc7ca2116b495d122574c6be2d588ae63dfe4c6fa4a7a11bfd9a5f2bea41fe5348501567798d7d617b7eed7f5193253b95737de684ca6ac44dca4429b6451e108c472b91aae94f3ef331a2dfbd1e1a1c8c2a74158afde26a4a58a9c4f8d31addc553f67fbbc7a92bfe3716f8d4ccc6b61fbc8d2ecadd5ac3f7a0d6aa705034949acdf8b00ffdfbfa3cf42b6be238959ec508d4947e0d08dad76ba6b854b10a6c5777caf723397442aa9e5f53babb81b88e0572b45cd31a0e0c64b53c4cdaeae22e11a6dc41b1b86348dc1dac1e6e99e7d451cade4a11888e5f1ab189d4e2157231fa2dc7ef9c30c53539f29175ea738db9768aa3d3e45fb221019a5625a22e1130c6e79e49f4be15f50597)))
(br 96
(pk 9 28 0x1867a6b2a7be2b845fa51487a8212bdc2a9bd881e042f7aa59232901bb78ef84689bd26c36fe9bce627fa82175b9611358ca4af7f945bddc753d2b8ca8888e1984490933d92c5dc6b6f3f0eb66c465255ff422fdeaa729c4707af780988e7efde833fd4e015887ef9410520cc6eb09fe4456b30cd6ee64be414f42232aab212d21f8d2a234fe9ea4f24f7aa9bd96242129cd149bd9400d10eda5633efe4a3378b1fa7fce3ab2f1cd755dce121139ddc8dc26caa9affe64b79fbbde6ce3297ef325a4fde2c006c44bf7a6e3f7f825bdae2bb25211a71f2264ac92901aa8c8aee77fbac78e70f0a239dc566b3d45e4ac806646ffe8de357701e3439cac856a40f350080c22c7197c9df0c8560aa9fce8d1fbe9135fe9cef4e7191aec6cf52aec6917ce3283f30de06a97e985d46fa23baaba95c03638edd6cdd807e23d550ddf309adfbc7fb48e4167d940a8d1ae3700dfefd46f147fb491a8ddfaa9ab9bc6949a66fdb200e3b9c7e13c67555d44dec715cea07e23dd939bcff79e6fdffa353af9b851bb8a2ac5044d634334ce57bb98d691c417cdae579cbae46484b10d49d5aceacaf90ae8a2b3e91a0a7bad5ed3380dd94de695488da2e765ad)
(br 111
(br 176
(pk 4 7 0x3515b8906110ad6cee6f)
(br 112
(pk 6 18 0xab89a76b8a29dd65ce127a41985d5ce8bae037098564b17c849d428441db3f8ce3e26f930f59ee353a5dd42565c4c352753221e8a6155d649c71ad3d38d848309b7)
(pk 9 25 0x196271f79f2aef5f6e46822ce032503c9a7796c3b07c9bac972a43d25a1990a4d8de12a462af6329030ac41bd24e8eb250ea41e54c540f49b2c690795c3d2cf52624941ea96ce1677dc15c2ac85a7ac49cdbd2924aef4402d4953473e41e334fa9d8e3be3ca78afb0108c4058e6ea869f07969ddfbd3747bed9b2519ad4760a5b4541fc23796ac9ea2c3bc853700e34483cf9139969b8cb0ad3cdf9112eb4d703b71da6659a913412d60c406fa3a69b39a6a4ccf7dc7ad4a9357687dcde7a6a7c82a4d6f258a194814d52970b211c96cefe31addc6429360d6e0b3cb943c69b3aa64a41b1d689c4d61bb27c9f0f18ea4577f2bb479accf1c9df88918c8262ca3c635efabba93d592ed25459eac89daee3930e42944f6a7f51a909b0a9dc50ea41f76b71cb85911f716ea759d436ad79bcbb930b3dd977261f250afa9c2643e9f730aaee135f52315ba86390081ecd2b2083c94c641427f6244978428d79ac94720a57bbe6f197ef3b99efb07c53a848d5d46415339dd95167a571e4267bc4495dd26cbe7)))
(br 190
(pk 9 32 0x18d49a2df66f591174555217e64c6ddafcb3594e7122b100ee2b2649f519776b5c6e251d06c4dfae06d3cf94554abf2bd2513a5dc4c68272ed909ad6e5b24017196890665b51d262f6514f9bbf922acf98262cd3de6bb177d56b85c5c68be7056fbb89e6d65347de2c279b9b3acae9afe57613d6593cdc7cf8d18d930068a4a7c827f945eff3674dcaf5db0bd0625f3500a8e8b45e57996eb66b1abb799ae01b2ff7a6f648c9dd36d2654559309ae656b984adcef4d79f16e4ff6a7396274f9bdcf04a27a12fb32dacd70cbd7c4739496215d8d11cde48410ac84e448a32e753432f5d8d57e8b5495e46f05c26fadcc913f398320be49ba9a6f53acccc5a6bbeeff29ac9594d805a403773f39d526b82b3fa2c887f398c2b735d696dc66ca2d9d164cec936659f125bb78162a5c3ff3168b7f7fd92601bb1aeb4c24d3a9adc7cef4e760c426765788ba2d17805bfbcd761223f37bf5af66bfcee9b64b48cfee31b26e78f)
(br 156
(pk 8 21 0x18e6108844734120caf4be1aec2fd4bec72b737aca29f9171a7eeef5a1acfded4f5bd31eec7e5f1971a737eb918c2a79c96888af5291ef51ea4a2e9e6307258b02b615a28f93e716bcce719ea2be1b8b5f22357d33bb9267a1ef3e3acb8d167758a8603fe48a318df3f2b3b9ef5eeb154f4ce1fa0d5701806de8bc924d8d1fb48aed11bcfd927ef389a73a0cf56e19614551d579b)
(br 86
(pk 8 25 0x213829731a9c7646e442c8861485149feb8c99e29cfcc7432376ce15ff48dcca4fb7ff08ee5a82b74bb2c03469af2522a2d6b72d2555c02a249476efe6618062b3e474d05799acb4fe28c3fc8d69299eb2014572d86ff7eb48b4e5beec330b35fede8f21330dd59a2b6feaebf76e4a93ffb3ec1dd65b3af9a28d5d63cfb759b914154e8b713b30edcebc624b22dc78af2651494d3d67a8d688446fd5dc3da946914d0c8dc5d16dd7c219136ecc3e2497f9450c9fbd87f41cf5e30c97657264946a83619b9ea54ad1d3441c9b7f0ae6ee266babb9f71ee3120b3e6a8e3192ba856571de2947b88eecb1857f459f8d2fc8ca93fe7)
(pk 8 39 0x2b59c8318c9baa6726c156e394968e51f9657944ca56b8e63acdcfa6ec99f2e277a5d3e57b35f6b71c98d57d73eee5a4a57709ac6b55c72b77145dd8a9759b35d924a0a7cba9dec6bed6e2454e50afa8aefb4dadd9e70b8a2ff48aff235e4d844945726b12da5cf791bb0c531a5b0084da951dcb15cd757947030ca7f57b865ad18a8b85c52e7bd16a9bb33ce3b251ec5a492985368dcf9596f1964a3b7535addf6e5e18d68ae5906fb3bd1537ac51baed16b2c3f3075d79b9337e49fb82923188395f0c345a828054f971d77e9a7aa47231abb0c75a98dcd72b8c6ebdb926de7e16b59522d9b2b25251fe5bf857288099641bf966c9459c499e15a372466f18b962b9f937fa358ff89cb55cfb88ddc56e57634fba0b58fccbf371a2f9c3f0ac2b9bd7ff)))))))
(pk 8 21 0x38c2a869f7da5c0e26ef5aee941385851edb36eec0d9f1bddd37fe4dc0a1aab7db1a975a4fbbc07ad03a3cd731356d8cb8c974113cd607548ce3becefd40fdbe3282777db1c0e9b2db852ffffa159053e1afd50cef7dd88d70785928265427efe1b8a19fb51634d79332be722be8ef9a898d537ff1a93e4a4dc0e16039ff377798d0a3bdffc536634778507f587119fb50c2c1a930cc1ecd3f02a551307a665ab15130b1d1ee70285ad8d7854ba4b3fcf))
(br 166
(pk 7 23 0xb9f3b5ccb7e903a5bfc816f12fa5990c1e960f32d474f775490600b8c977ae737b0857260e4239732ff478b66ee335d2daf5226bbe923e44566b9f45611c982ba4604d7512d7a123ebe97f608b7f51afa5c526ea199e49b7daf37b8c2373a7491b85c5142aae1e9dab4cb7ee3acbf38d214d748daf1de1b863fa40d4891f5c08dde055265570935f4cd2e5e73b099eff5cdf7)
(pk 9 32 0x408d4572e1ec89fed2e1cf52689acce92da763c15f3d133d3f2261237369889f50a6964b997dcff2785cdfeb17ebd3bd14a8ed00ceb6345d68721f8d7310dcb74456eb771c7d5ca4077a41945a90e77ff033779b8a3d721d2c3cb061ff521ffd90aac77e700cef64ab9d17c641d3e4aa7ec4dc80cf2e740a753e7a4dddd62563067ddbf97ee6099da19ca33a314dcd2e943ae67ebb9d67de29408ef4259b216982e26588c8bdaae08bdd2c15ae7a596739173d2e4c7dcee76f18f56cd56568a2b1351f7bb3949e4b4a2f47fa59773a933a6c9d2df1660566933d2ce6f8882d560b147a1dd244039ac5d60b1cd13d00da90651ff4df4b642ab37cd2c8a5269d6e41359248959a5c53eec208cbe0b039a42252ced75a2b8d3737c150e918f49e13e0771cf4bb307f1d70b9ff81d622fcf23f08b8416f4d25a9782b79d5626583d665f00c131f9244eab59aa177c2324701febfc2d58f59bb2137f48cf4d5566fa1cdee371a9)))))),
(br 154
(br 115
(br 167
(br 106
(pk 8 23 0x3767cf9c730786ff51cff27f18b3f51f93e8fc8857bf986430cc21a4755e5e01c594e8f26717b35b7f15a2a4700aa5ef30d31ce38faa551ca8e3f23516eac33100d08d5527c73e6b51d098c4e3c33b9bef30cd2f25f179471ccceefde2b0cf6c6571f339496761a547ebdc43374ef2bd14fdc1ae473ec70cd6947138354e03fef13c48af01b4fc6ea669a68797c16b72af1e79835c543759b81cebfe7fa3f6cbb219fbff40f27cd84f6d9dc8d348c5e6c71fa6f7b)
(pk 9 30 0xdb3b8fc7b33d15e66f6e46291fa4db7145088f60179af706f8c035a6330a4c0deaa94bc07869b7fe67a5f543e07c3c4e6f2ad48c52381d1e9cca6a2bfc08e9caf0f8fd7b9a6bf44f32cc19ffc45f8f60fad1f61f1439ea45db386a425e7c7366535ee27cd9dc949f777cd684c0d3fe37d8c424566900bcd2f33c0f6ba7d14c6fd18856b2b1e673fd8e072bdf61983de6129331ba87cea4e8326c1219bbf2136bf2ce57bbe41f19adfaf366a5e015eeca8b6dca9b697aa52a5a5346d8686ccb0fe195552d74f95e0733cbe0b7537bccd201159066b81eaf4fad45b1cef937dbff31e5e13763fe6c02957998c7eeab29787db7bd92f38cc2034d8694f8eaa07b3cfd57842afd32d69941e076b98d3e19a5efdea3bfd576afccb2bd4f860c67beac194e71d73ed5e659ad9084631b0650dbd492a9f1243))
(pk 9 35 0x455f26cbfd3ecb5dcb55df6630872e17ed7c4b38e257549b60c6fb5cc645579ba7255a3b0c7ff125f2e67b4b75b2c8ab64de68ee218ad165cbfd7c60f7b1f28ea51214e1bc4837dadc1b6bb372a847dc2cdedbcef2a85fc51394d01bec16713937a547e12cae106c569b6b83fa4550f4fb1d37319ec0fc548eb76b9aeb431aaa11ec16cae31db1c7f86bbdf210c2bd7ea1ec15a7cc7c193fc252ccf32b7ced50cc98aa6e453b47a8fc59a072aff9159239b721bd0955de1192e77b28583ee2be5559c8a4e06ef6eaa7e79923908cb39f763bec16ea9539f55feb76bb4b6f7b63a74b0430f74eff053cb2be60d5f8353322e11899a3457ae4cf21336a8b5f7649c5928b71b1c7ec355ccf3b5c265b2a8ea1bad9a3da5e5f9579e2a90d959a19a9d09abc2b5b2ab7848f98d6e3be840edba91f24f))
(br 112
(br 167
(pk 8 26 0x37b2d30afb7f7182796bb8c2de6fd910d422ff543769a4726e37b9b9bedfc07652396be410fa9d5dcacdedc27bc41f50b1ff4e8a9bd33508bf7db4c2333dc22fd2d49fa7f97c9df73f7275dcfbc3806813902352772d5750f556e1f70f5152b6d0e793f563fe9f24607d08fb90d1f1448e7cce8862fef60fb780c2337c16a1205f77d8fb1e750d66a940babae10c771f7f9f2deca7ef9bd99ea397c2d1788e7cf84e1e8f7105aa4f65102dd50e67a07fc2bdb0f77ff3d1e3ef38afa4708dfa9d3ba29f2457dce36f07)
(pk 9 34 0xb2568f07b8c437f9c8e2b95283d2aff48e71ab1421b7c9fa717f4b08ceefd13daf5baa5ae73cfba5dfe16f14080cf796ddf66b7baa10e29843973f253ae34545f159d8becd5c84638cb62d385fe22bd79fedecfb9cf7aaae34eb243366985dc6baff535ff42f95bfd14776e2d6f1ec773d19e4cffd723d4a445c5bbf8c42b457fd88f4b9dec932b8d72b031cf3d8c5af50c91e69bcfffd1bf25d5f23ede88d3e8aec99ee116b5d474a7f11bb432cacc567d8a9f737964f67f88bd528cfd7dd79ae553dcccb2aad7ad82f968465b952b6bd436697f523e1c6caa654def33b4eea76bcfbaeaa5796c777115c50af7f046663da1b7b2676e3d8f96e331c276fb89efb35caf2a4ed4308daf70627b7bcd50a26a54789e6e24f8ac996a7709f48d51d469d7f97dd4b91eef6a18ecde27b5eb73e552160ee2c3821acbbea774a8e12616d9a7c08fbfe9be46968eb2adb111656a8b6d9a5b03a3ea4d2d721ea875d45dcf20d29d66740ffd938768fe78eecf3f4fb9ee6961627af9420b1584f0ac2ceea442b1f69ef40e67f12a5bc0b87d3))
(br 106
(br 119
(pk 8 28 0x750b6f7b5ed30ccf240d893394381b21cc8e4382333df0ddd36bd16c7454f222eee197788732b77f8861f9b9651a0b5f0caf7a8af9e5bfa4710c56e113c440899a9e3f49bb18ac4ebe1133d2e073cb7f48e5b7089ed78be16b77c8720e6f7ca779f4cf17ec94dd155550b5e27a1dda40a1cec0617ecae40693b4cef79972c93b80cf2aa27bd3297d7257b24fa1a268be1b07e54cf6bdbf83cb3b74381cb3973bc58b723e8faa196c47c0ef3631de5c858b10b0fff81a4f02394ca3b4dc7e89c19542cc8d2f4cf416db5eedfcb9554b9de3ba125dfa7abdc0bff3590c2b696b669bcf1)
(pk 8 34 0x18f62651462ab84a8a752e6faf73caf86684066b6483317520b09e71c975e9952b647bfc9ca97ebac4ecd3e8ac4f11046a8113bffd1c0b7c9abc5159ad33197dd60b13d65def44eb8c3f8b49a8c4e633276b8514d6aaa1089696cb93b9ebe406966a3cfbccf971b1f8ac8c97d447c2bc7cdf4796c64e4aa0d172b2aa333e3903aa43e5b669eca9db389ad3ea20b13d14a6b34fa271ec72439906c7b90c8a81fe35472ef9ef158f713da68a87190f68f523db6d16fdbb08614fcfe8dd3d90c3dbe9779a7fb9492371805406534c89f2186c21bb4879d2d3d45b6cb92d834f9553bf5))
(pk 8 36 0x3bd7c22bb20541e0731bccc3144f53b8456d7156ec9bff836e5b832fa4733ce14e8bdbcd909235389c3333c566148ebe452fc2f93d963aa9fa0e58caf498c0d1265af34b708deb2678cf4e98aa65a6632da5e5e3fcc967a69331973c445fd3d967a887aa9703a9daf1edae5f69836fd71069ee793d1de6308da5bac0e2b699bd3ad713e48e933473fd929d07a4cf2ea071598cf44ea3b5df21f))))
(br 157
(br 170
(pk 8 27 0x12a1d92ad5263908cd83b8bc4e2ab9210d7c1dcd88cebb9bcc06cea76d29512d9092348ed4108466c6b0dc0dd1127135f1e6e6e91f22586735b2968f774a2c27f47cba96ba4b955098bc22ae6f96fe6f12e6d2ee943709a19152eca8f7e8f774b87f707ba860775459bc927086aaea8b5106a7cbe6432c6349b43b07737d4ebfbac4f4d691dc297b1cb90ce8b1166df25f306016183573648f8970fcdae6b609caad5fbb8badd2fd08956e66f9b2abca052f7551638c8da7e12cfa4d8ca1bb53e5d27a3dd441ae2c72f98c6d77)
(br 115
(br 167
(pk 9 34 0x25c6d39c7cb4a1926439b55068eb362af1aa7b96b2a15157e0155a8f4123c35fc9061149e4ceab41a82fb47dd8431b404aabb4d8389375e747ac81d0577e610c7d6fbcc0e71fee061e0781afd21b0cd6f372e7cdfd94620139d6ba8d3fa99becfc08614f2d3b87bcc6d979fa7732f506c581b71a6e6a9bdb0863593390ca6a8aa805e61e3f4d8351673bba5edb61b8c48c186a241d2e1f7f2659a544ee8af306968265edb7ee3fc70c193f48f91f8fdf344ec343703a3cfdc4e8af91aed99f768b091f26f868c30d9ac625afd72e82f6abd4bb3f706a6eca034bf72630974a3dba4be398601fed2f47ddca9fbd1195adf28a42eb9199e999f55d45e71d52f8c4af03d46ec7e1fdcbf41ac31f326086caf90783a9c937238b3cc1e5f715395e0da2b22b4f36195ea7267e157723c241a8b7ea8b9740f718afaf383e9774a5eea452705955ce5607a28bf5099f37045d41b4dcc2e9578d53f1e55c349fdb38ba838334f9fcdf3c36834064bad7498c0e12015554fb1dbc372e3077980f909563d4e15c199843a101cbf28788341e6fa9)
(br 155
(pk 6 24 0x4bd531a2a3b642b211133aa8a82399eb212df17e1197d9376e72bd9a8273f294b5282bc7e660e5f3198ed4b60fd95949cfc906becdd00f04bf2b71508f5d2a108cbede8f)
(pk 9 30 0x2a956541ac35dbcc918af16e550dcdf53b8879ec843959c760eeab73c61bf548b8a5392fcb915f23a849b1ef3e482b7a8a65a84973b52297b5856aba7936a537dc6632e526fb4dc4eca36b9e75e772dd61e4377725ff4e7133932a80fab7c0f21a7d14fa7a3ef586d48435f9f2c5f86f97ffa7e8daeaee07ae41215f5c738cee63538afeb1c99e553100c865c976eb8e73bd09c48776f9f54e1fcf00ce7b59ee48f90dc45e79c67754b97e9df6c6376b19ac2d154dd15d6049c92fce6333f83e78bf5093f860790c948239264b2dcb2565e65fd2964c9f0ac3f4f0ee9d8ef4885be7b7cd3dcfa705fd3876af396c6a455416e737c3788563b64a1bc10b919bcf219cfab3e91cdf3ec2c653918f8c3700f8f2a59cdb2b99421fdb8f9c31679fb96bdd33d3700cd34860d13b96eb2e51537c3ce7af9f60f1e89f9d3e0333d37758ec5b5494817c67d3ba9fa9b7640f091ccceef313857427dea09c49c8439f24f88f44e9f8a23e7c360807717066f97dcf8bfa3290d36aa653166843eafb72ce7e3bf564b9718fbe40f8499eaad46a1b5be8b0f5097d3e82de551b58e2752b4f06a0996119be1ca0be54e5fe9)))
(br 168
(pk 0 0 0x0)
(br 112
(br 166
(pk 8 23 0x3bafcba4749ae67d320df2e91d733eb29990f4faabac8a560733cea727a5b0c861e7d519e7bfa16b7c3c0f48cfd8ad41592abeb31f96d0e7d4c219aa03b3c317a196e8f629d5290865f752dc9973653031143dbc8a195ffd7c8f9454dcb6a1969841eb9155a9d876a3642b5544564f92b6537e9bcdd17de119be9c07f55f7198433e6e10ed732e556a0d036f45fd480e973d45c9)
(pk 9 37 0xb98c1a0566f7423393e5a78ec1fbe4b3ae73ef4e353ccf47b9dc62180ea8f9a316c9dfa0ad548d7ea8689ac8ee5c275b4551e6facccf53f53ac3955ceb98863dd15fa6fa9d0ec20e5d4860e1589c2bb9a9cdf43888433a93d08b44ede02cedaa07185d4f2db71b9c1a69f74de73cb393b21246415e217de277557babb92ab7c8d7ea8dab24b99f26a86ec91381d13539bd2a35877723c0e22e5f7a4767e4cf08aa7bf71dbf50e11a5cd4de775f4dc21e86f37e846777ef2e75aa93093cb9ee137a84fa6785f7717fa84fcf539d61c8721a470f03ce477e213c5e1f2615521b9d2ae33b9bc1c1cf77974781d23afc523c3408967643d4ee8b3e2287a7c0ed4c8aa29661517ee7383846a72f8fe86f307a846fb29c390e2fccf45fcf2b3eb85c66f7106a3ea48aa1714aa9cde458f2841c0ff74e2d5132425f54b9c169bae439e616a17e875184789f2b2551da5cd9db60707b254e1dc55cba47cb78679ad5ea558f1d2b937d0cfa269525e2a5b0597c4ea9eb))
(pk 8 27 0xc639159bafdf246a642df16e422e9376a82c7bdbea7598c9e72da2a119731d7c37f262c777c9ce320e47868b7d60acf5156636bf753e4ac9f2e345cf86b733dcd01a5b73bf52f242dc8eedf456ae1545e8a8daa71f22ba442a6e5f2634dc23058669566a5c4e6aeb2d81dfb87d8e5f5c816ef9df6c31959bee13ebf724232a72e5d65f05846876db8d4baaecea7a0b03a5c90b8b25bf976cd5cb9c7a331ee6a3e4517c82dbfdd8c364fde75cdc4c8071f4b8f7a92cd9a1feb0e65e43)))))
(br 116
(br 155
(pk 7 17 0xbfd45fff21b938bf2e2fbe899cb97dd5ae6b324bd0c6fb3d95f41a2fda2eb2933d1797d489dbc4071232e099465aeb2d3cd667b8a91469099cf2f6332564bbe139eb9309761e1211845af4e645c265909879abf9553d24273fd866caaf)
(pk 9 28 0x242eadcb96c717eaa5f75b5c769737c3bff2b53b8c123e85d9576954483d86c72211f40faabd8dfe11d61f2e3d63f3c6bddbab58df99c7d3b5c199ee5add8ee7a34caea0173abc6132cdf652e5c249cdb9e97b0ffc15bdc92ba15b7cd72ffdc51d4ae9da8720dad73963bfc9b6f97c5f95a9c44ea57a9f7b06fb9f4f32d2ed41a7d5bb7b08b9eb2ebfa649f6066bc53265c037a678d6fd4bb8cf544bebbae92671d3aed8325e71cdca8c1a6f9e06b9ecac94dabc0dff255ceff649179ecb8649a0835ff57898e00cbc955adfc6d32cff16cdeb9335c834bb125dd742bce4df3f5f51517fd475c7fb0ed35eab7716397d155d018dfc3d5d4567b064bf0c0d50cbdffceb86d74ae525e0d61bab5f2437e2bec4d29a12ea4fefe6963a5ecac326fff9ef9110aba638053611cab9cb708ccf37ce43ef5d70c72aa2e299c2345a703d762760c199d79c60dad4eab9b96120acfa5fcf37f33dae9780c02c7658bebb0df0fa703d5e86efb8cb3eeeb2e4aa860685d6784b866637d2acd4986697a7dbdb1cd2b2a38634897f52861a93590130ff915fbfb8ceb8eafc97f3cbb9528c262fcd99607ebff99))
(br 112
(pk 9 26 0x64215aa9315cde07939d6f4d275d1186a47baeb2658487ad4e79909ea3fe4c34026696faae6128b81cfb9e81acb093f35ea08f13e4df19714fdffae321ba5dfba9cdfa93b915bc643f273aa5433269775f3c32fd0846e79f152ae03e4f8c1084926243cf719c6a5a597f75113abb96e6a1cf1548499e626faa3d9787a6aa937f5cde1a0edc4561dd48c8e527ae9bd134b27e4d5265bf54e9784d95a73caf38eecf5d4626f37fd77f97cab522db28ab4b5b389ae1a113bb84b3a2a975481b65f62700d174b73d7237c2b1a95cee6f9e61ab7d71ef12bdfa06b7aae15df27e9387e6bcf45408f5ea7245eed70d00faa5ec91db4b73f7b1545fa9d74533caf53addfae2e7b846f7e91af3708ae6aea7d4532190ac9730d56a390c6dce3e139f15fa2cfaee2df6f649ae418f5167e34ce8a5c9852f20c949267edecfbb89966f7eb27722d7eb8d91c64cc299ba9c4bb7b55bd9df4be7)
(br 104
(br 155
(pk 7 20 0x12e437e122150c23d3cdfcc72ba71ab75cf2c8bedf8b01cbf1533c2365cdf3215c10f57c6fc7d71c2fbca46b1dfba863b4103a5d6411cd35156b0c869a78df0f34d1a88d151dbaa5d431a5bd7daa20fcd9132c3a6bddfd44ef194547e2b0688dc737faa51dbf97eb2922ab91eb3c1ffd835cf57f1)
(pk 9 26 0xea37dad37708ecc2579169ccf2f959bdc699aaa5ceed2c0ba72de8dfc706f522108cd6e14ce8a35fe9faee1b44b9b4ad2f70927541a7a1e55159dd8e7e3dc9557d411c9854aaca7d70bb45fa4c1a708fb7631374affde79e239f6cf3ed7cfdf1455c473f37f32c48fb9799a5e0c6af553e96d4d2e2c15d6ea791caf3b972971dbf77b1a58d6df3eea9e78e5b97e556795e0d2fb53ee2a9c306d46b86ea26a4ddd17cf1e9dd14c6a18ac0ed3d09bec826d639baa3aa8833bd13bca79517e5c931203a9c9753d1cbe2fa5dbe0de79f69734f4a4f3a729dcba35f4fc8939a9cdf4507894894f9945c88ed72fb061dbf7d9494ecf4bc12cb3289a2bbbe961cbecdf39f9592d70397cfc20f9e0d4dd95bfb247e3292d0081d910c401ab91ae5a8ec332d925715abf884ce5f9e01638d60ff372cc3953ee6106aaa4c24fdc1a0fa703c8544988d6be79292fa2cdeaae5d1ce7907911443cae6b97c7d3935ea0c79e15f53a839f7c4ab6ecf1d43e5e6198320c3315c1aaf08330b962779a4d83539f82ba275f36599))
(pk 8 29 0x13761851e26b3eb737dd434087ace8548d18bacc657f15b9bec4766aa68672345969a6b0dfea39be64c384cf4b761ace718fd2101b877d164986f955c1eebf30b476694cc56315d34e52b7111e894d1acf9477b5b1e6b4644588cda2471a2e88345bcfd5cb4ee97c52196af3e799b7220461a0f7551d2a071b4c61957aa5155b8cca39833bd2a037452c8b352f1f9e84a2dd46208abdff542d8cc551dd4f5546d644271c9f1b4c7c3977d8769f09a18baae9a0d7ef2bcc26d20c7e15ea3b06ebabad0df33160cad08d50b4e3fde7c0c2d9f1b5ca4fdc6eadbdc971b62912b453d7b8dbf638e7d4d3f781ff69f6ce2d8b66d053cb68862a3984f5d4611b517cc36ada89099fbf791a93c71c66547455e69b986b46d2de445b4550cf97d8c95557959788af945844ee119bee2b9bb)))))),
(br 136
(br 157
(br 155
(br 154
(pk 7 30 0x819b74c13bcaf75845c67a1d2db7e2dadcf54a113cbad6e1e6e52c11ced058668a8db1db75447074b608edfdd2125a567922a7d22e439916e6c87111f59f04418bca57d521db6469ad95bf4db9ee96120f7c15d98d8e9b775844f4ed709f5cf07dd823cd02f43b34f562df8ec7e5a5b46dd2129b0a05ab3a59abe29c02bbaa3ea3)
(br 187
(pk 5 20 0x2276ea1575bf73b9eab4d845ed4083d9aa551a2c64b2e75bbacf65c727d)
(br 158
(pk 7 30 0x2da2f00bec461ddeb115bbee3db07a540d26bce0829ad8e41791c9b7764121843a11de218e415e8c32f36d15026bb4bda7a66e79b6148d5082e9c0a7e2d8860d63aec7e57ac52f5384377813668285e41c31e5cfdf8398753adcc277f3872b25bab0e68c0b1f)
(pk 9 33 0x1592f0a9bad011c2cd9f40b655118a910fe674e5394e0b645ad276f492f1b1a77e653b4fb0225d3679758496e6efb6da5ce18996dd64b8422684826cdc1f860d3ca13f69370274f3cdb0b6443cd990b744862bb36b706e521d3350b1da791a790684916de3f73c8310deb7e042b217895048cdd60be6e4d90cf203cf326575cf089da7d4084a97ed4f94db3232e2615e5ca7023c3adc3bf6866d221d5d935b8afe61f0868b2b2266dfd8539e124dcb8c5b7bfaa6daa9cf10cde3f18c390e31131b8216a26316d9e4df360f73d151977c02a2ab55d66fb7392e4307c2d18b2efcba1c1f21adcf548b092ea72dd845b574fb9745d505fd5b255e722fbe0c86deccbc67a48b4dc43870092e4debafb8112e65bf553d593b5023eef166dc1796c223b50d0e816fced75a9c3e5185578124dcf486c774863b63f0466c7ac3048ba320efd2f73accaf509becd39075b3cacfbb3296ef44df2e91088b845c23aede9c76f6a2cfacd5283c642b17e69c7c8d3eb6d0eeb5bcbb7e3925c2a8dcfbb))))
(br 106
(br 154
(pk 7 25 0x324d559e82f5553c589ce5c1508be8bdb12baf9a3d46c741d4785ccd1ae3a0baa55274a797dd282146442cbedf1969266aaba5062adccd71b6f89559a47f12fa28fbd2dfa3627599bfe6416b8292305dc44d0ead9acd71392504166c6682dc18ac3ac8bac7de9ba26b72d0cd141779d505bb)
(br 156
(pk 7 33 0x1b7059e8d9e54657a042373a54767bcee9b8f45154efed26c7f141a8d8537cd673c5b34c25527cca5e817291657ae6a16fd8e0854e8a3fab02cb88d519666d734ccdf3e954c858b4142f0166d7c9f05e9222bb82f46db6e71f987881ee74bb1c7ea12f9ac64aab4a3dfdd902558b39)
(br 187
(pk 0 0 0x0)
(br 158
(pk 7 21 0x71597a7616b7719c4bf1f41372ce3333b9c4f5c6723d4ff063b9ed3d501785ad87a8bde4e3b271d221cf2d160f8259a36e370646faf6ce3235cb40b832480c777182f35ded8bf4c2c7519562def0776684db48c6bbbe160a2bdddbd237e646d6c61a3218829f17e79aaaba5eab59b8828e48d3b9ea8546490b87a436b)
(pk 9 25 0x35d3655f6cf47b7be71bd05c56393ba6ea825d65a9b05ec9b66dd5639949ed6dd082b21a1315de68f706dfa6c652640d8d83945886f5423f811061788305e21f48f6d8969ac7e79719cba320cf7947ae327746f854aa6d86c17b29ba58e3f75a53c94f653c823c4cb21e3baaf19577aa31946d161460dc6a30af21495e39f34bea9ef24620fa40612341cd887abc1bd1628b234918e5ebad466101a28c926ecf3219ac9b3c8457b80df63945e2fd463590c17a368a334255e1504272f6c82e0cd6e905e9b04366c6af11d85764870372c97f48f2919af56e3234178d31b24eec58cded88f7b165b82621ecee41dc5a5e9b46ebd9669782f2ce6dc6a69068c9b7491bdb5eee377c0632926da8c861489d89d88b8fcd64de549bad04abae0f47aac25445fab15ce6cd6f24bf8cb35ec6b492aeaae3e935c72cb16fb2cbd51886179f)))))
(br 92
(br 117
(pk 9 23 0xa11167f0b08672a4487b739776f6a5e50a1e7c4121bda57a7ceee76b2095905ae0b0fef63c5bc382c17411c8e90e559f21f5c65cb73a91a713eeb2495e3fc3f062713327439cb82d71fc3bc5167d7a9796e491d5228bc1de2a722c3f886f609047f323d3935e7c126f710755e9fe150492f4db78426ba7eece72dc75ed408ef3e6bb7aa94307960920d955bcd5d4f902af522591d389fd765bcbdce171273fc19c4f782e4f2a652ac9d7c1d455ce0b1fd9a9797d95ee89daea44283f97b2197a9e7dd6a24bf88f525460bb963d1a67d66f6846acb71fd9191ecfa2c4304d4a4958acc1e82aa3242935deb80bd712522999a417abaa75bb8a2cfa1d1c56ef403567f138690847f10e09670cc8402115554f20c7f2bd0e0b7b47ed3d467a556f10c25b99b0fed74daf81db3cecf)
(br 116
(pk 7 20 0x10636220a0dc5bdaa60c8bc704fe905ac575992586e310e7a3d5f18ebbb39bf99ecdefb892705841888a67309e97e6c236f584179f184623d01638ae8bcbf94391ecf82f9786787542c2f3a303b55eed580b87ad)
(br 111
(br 211
(pk 8 23 0xa18e9ae213060398cb855b972c063b34ffd1e83bfa7ecf824d170b0a0eeba64610398239482110bc825672d46ddbc450a51877063b53adc565f9cb8732ddcb438cbe976b4fde24f8752f0518b88516e771088bf01807fb88e4f8cb5c1474d408c45fa282d1654f876e6c8bb10f2f9f73a2cb4ab854100a9ee8e80dbd02b237a6c06a9e955ba91605772e59fafa185e874ac0ba7e420ea5ebb1fc62d3c4eb770b8a042e6fbd04e8556553c76a75bb967d48ee3ed3ac7f0ea08b2160601be96e328ad1752c6fc84318b2dc14463787476b28b13a0e9e3ea1e471042f9f07fd73dd9f6121cbb6f75bd21cc3c5cb0c5642fdf)
(pk 8 27 0x821e95cf9bded656b82db902efa379909cf6c13ec747a16d70a410043b17810cf8937a62f74c193e64dfdd87689abc70704fe75aaf5c99d0c2854447b711ef568165a128a3ff120bec82a3a9f0a25e163fe58772c824fbd138f7dd738fe57aeccdd71f729ce3a35cf7c295280f8817140b2679b089c96e8227e59bf9aede64828bc691d0695e272deec723fb5c28e33e4dc1069c4c5331c872b42e1e058736611321cd35e29683bc5511cf6c1247669177067b66cf6b89bc9c4dbd811e917c57183c7a09add1b6bcf87282d7e59c504108eeb21656e46291d6e5a0345a7717745516ca22e999bdc1a47139bee159410903d666c7f3e82ce37639409c4c4b42e2962d6f69ea454e3140a5ee205aca6bae59995))
(pk 7 30 0xa05b2579573eb759eb85db92f82cb3ed1f867f66c318b61834d5a06c957ed8f004348124e7e8c69499f4f7906f31fc10fc14927771191cbdd1fdcb5a59127b5ac6fe30037d059b4f9695ef69060d34b1c7ee2771ca2de936314260d45b0936d7410906969ef35b8cc2e5efddf4bdcebb0e82f))))
(br 85
(br 204
(pk 9 32 0x97aad26deabbcd66619f017f6c1713e9ac4137d90b0c53ef4f312593f92f5b36e30eb1dbf19f1b40b9cd73de5aeddf1eea5fdf1968b88b8bf4fb7dedc8c41d1de55f073ecaa18cff746fb3536163f89cbb3282f6b79afcb718f69dc4e0d90bb93e111905ebb4dacc2595027d59383e5d12083a163bf17389dae17aa2093ec2dc8fe6b24677539f5c5ae6796b9d03367b463bc9785a8bdae16191b7a27413e92fce7b69c919ef08b85d732d359de2c52c50cfb83196ba5cbb0b22cfede18a7d2f7a3dece02debde59e593e7b4e22c16b85c9b26e7d24f6a7f891e43eb8eea6ee771969ad1363a5c6ff74697aca5d85b8a0a9d849f73a5eb13b4ebaf6bb77f49554ed74d9adc62fc1726c0befb0b727d2d559062c7db98f5240bcc9169799e8a32619f2a91725e8aaeccf187be32a29f05d56f3a3016c34243)
(pk 9 32 0x23e0aa8f6a6d66ef3e53d9739c6c255416f20858df763f86ff4bbc9f3beba046f1d20efc27dbcf565edabdf35d3f461173096a848674c58c27b73016df1b1bd053e178ee6f5082eacaaa151b9d5621b8d1b54f4595e6fa913d0eb5df49f4da1cc926b409f51b10d7637d5323d02c64ca1286e7a4997b8491b792f0b91a37bb936b47737fb502758e8028aaafa4d9372f7bcb29f2bc62469ddae02fa54e810191a1297998b27e8dce454efb09e8faefc590cf687f7e5537a5ee73b566361e3dd610194cf82db997baea924a6b084875ceab047b96423b249896a6750805bf3b945c1cd89b6105cb8ef320e9fd04e933fdade3dd61219d2f6a463be4327c623fa05c40736df8c835ef19e9f246a23b4561b834bb5d046492e23f2d73886a18d8aa978c5bda7aaccb73bbe7753887163b92faa0d6b848fdbf1f53e97cd80cb49f01d591b4973984978e9d24beba4f80967096fc7f0ebbc18efbd16a105b02ac8486f40eea7a67019d305c1aed6ed705806178fe1d6f6fd1b40b9d56cc3942d73d7105ceef7492030937b9dbf46c6547cb))
(br 78
(br 190
(pk 9 29 0x552aca7a29f546aeb8dd69507e5e4deec123322cdea2a3574741db3074d65f61067b622d55371dbdd1265aba1d6561984fe557ba65802f43400b6eed6520bb5cd63d21bca5422876e8cc26f659f5dc5a5e199baa1a55422ba89bc1604d3747b2a2ac345412f8ffd203f766faa4e0fe5b4a8489dea84f69880d15466135b6d6862e915a1c093f9935f28f65e74a1e3c22eaa872da47650584adc2887aa3a4370ce51f1433e2ba8e6ae8fe1d27f8c9f8b826dd995ec34646096e7f7ba97ad2a8fe6f8a188ff863d610de24152f0f98636478fe8a6f2fb0c9c8a968193f4764e951093f0fa82cddb2c8930b0c7fbf0f4faa3b92304df66a3cde870c75c3590f6ca3978292f379e924d6ca219afb63f9f11582a7052488fd86e48a5e94f4f8f843610623ebe32a5604fe0fcc49e6c15c9dd6c3654bcb68f096ba8e9be7)
(br 75
(pk 0 0 0x0)
(br 166
(pk 0 0 0x0)
(br 197
(pk 8 32 0x4cdb63154f2d47996f3068fc14fa97915aede22e315da2d333ad5ec4fee62c3914acbe7d1a7cc9f26a9ec806e7e6ba7c4d7a1f76cfe4bf28c26fb12c91ed78b04fa461030914fdb20c3a5b359eb79f4beb310c07422290cf564152fa30f46486247da3ec89d4e5f37d9a7d408c805c577bf1bc3a97b4f01905ebcd763f7182f71086c31b22d2f090b9b627657105d66f35d82f09e71ae325f6693e148fafc57f15d61981348e322b1f8ff049ff693f4e0b23c9ff6938fa8337b24fcbdc4439b075330287483ae059f23f34d75b04b5ddeca8a51ccc831853c46db7fdf47b8967018079084641858f4ab98d4f8702b3c0b2732a7c2e05cbf1ed4f805e96c3a77b5dc2a08514f68905e32db6f1061d1eca8a326bcfbed5)
(pk 8 27 0x166631eaebed6ea1a5544b6d735f344dc09fc7d326f9df1fb5e7d16bb36ddf641a27cefb248dc515762bbee5e4fac85e0c407df450be439b4bd6459cdb7862179167f611f576f6efc7a7dcbe36237644305e3a3bdd3ce4bcbdd671fd76513f28e764121a2eb478982ab31df8bf366b830558983642ae9233789bd9e92c9f6de5345faf7b61bec8fe3f3d9b7126c0c1d59f3d1c77b5c310ed77b7e117af6b216795facef74823a3b50648f0dd762d396db34c1923abf1fdee9de97b6d66bb5917ecde0d146455e2c83474d90474436d844c297957f683aae9f56ea39b7e8af3306a9ebdc57589b7432cee0c06112db266876ec2c58bd659f10a42c97b09beef99e28b98b2b722d03e27d91e0df743a3f96d0515cedfb5c2d5)))))
(br 75
(pk 2 2 0x165472d)
(br 71
(pk 8 33 0x16a8ccf82c6ff742bc52551d1fdae4d80a0aae596b458664bf29668c45b8c9af49b84c4be6d69364e51aee8897cdb08b3ae8b6ec864daef7e1beef0c219ef5976aeb0dd6111beac6c5dd1d2f4df39c60a6f458693e7e45acaefda5d875ae3924b8a092375bdac3798fc22c716e0b638fed7b20d59aac3a5ae739eed55bf46c9f0bd04aa0d5dbbc0bcfded6f25e43185df7bc6251c4be8eaf15f36311df76418fe82df8fdce5a0d7a551de178fe825a0d1fa36ab8b047d531409bc347e7a5a337233632367da50d068e06f38587)
(pk 9 27 0x2488ac1da2ca33dde99c76def6947811642dd201246f6d4f1beb4fa9791b74964ad0e6f6c58b245bbc2d3f54432ed1b7bae91fdef05acf6f10d2f9b3b93e57a9c9f8f248fe37bbc3ae239e0cef8c88dc39c5aad361f4ff53cc27ba431df6ef69579ae2395f0e96f3db471fec8c53ef34d9e63fe0c8b7bc6faa47be915de09662a0a7d97a4b60123f1ce90bd1b16cd9ed0f28e60f61d1dae4f9d2eea39f9c5eea5eecc3cd27ecc00f4d58179fca38ef1b1d25d172f6fdce21851023a6ed6677b6dbddc6277576b75387462df8fe9559b0c646f11413bec86f9f7f20bc3acd639dd1b5dacd6fa79ed0b076deab5b964fd943bdbd98df1b2377b86fdb05e495ee2bb0e08956f3bc17923b103b044462d3c179083a774dba79ce97bcb2b4516f0e82f46c5761b1c92397169ee73bcb47e48ce931611ef9787f3baf97643a13a53ec73a53f167d169f985761fe6937662d218924be5978abad10dde379062e8e16d9dfb9c97a2dbf3741691dce6f2496d59563a3365e974f82b5d53d571f8ef0e90d057b844c2e78dbd))))))))
(br 152
(br 151
(br 165
(pk 7 19 0xb77eba92dd40ded9fb26a392e0fa126dbdc20a054aad85b1ef275456ac47cdaf84b49b976f653ec93b92ee6e19b4ba54fa69a43adb961be6fa8638fdfaccc97e93ac9599bb723c4ba38b60fa264a5d1ebe6485ca1d90c8fe9)
(pk 9 32 0x127364de4ba5bca17a0b863cb12cd2324743fcd8963f85a86648e87f873b8b51786ba413269f8f0a2ca1d9213c58f1fa884bb30309cacfa058f74bed4f15433ea66afccf37443455fb82d0ebe02c2beda87f3a43bdf23ddcd3545f6272f8047f4a19b910a8f4535a660b355b115e4a5c92da7d333ea1edd3703af2c90966fe6d0e9784c78168e7db535f33358f32a21ba4053bb73256e2622f08e6c627aafc8bd578774adff426c2d9e0d4bd5d4dc068a25b251e6a5b35a66fd4aa1d6f94652762cf886df8966ea2a0b15e4edb52a6e1db98aa1a0b63ba4fa2b354ccd6b7189eaba9ba5ed7a9d7322c38388a6b454b422ca6bb511f9ddbc1737443706a172cf4c9fb51cfdb3325268705e501daa8c8a1f8072cf8caef7328e52858ea483fe4aa9dd2f02c480d953e64fee1fde8261cd41d49abb1e5a0774a5479b9bf58c9f2de1c171fd1550b282c2470b1d9bafb50a4e489cd54a4383a29fbbf12cc65f0f13f3621cc44e99b2d54512cbea5319a82c7fea5b86f05c1e931523b8344cb6e13eda81f940f07159f495a76bc71cff5374be8759055597))
(br 115
(pk 9 34 0x192ba6ba611421bf5959e59dbf8075f995a9f3d1ac349f77308799432b7fd3f8b1613d2d05bed4acb730b5f676a5dd67627a28cbbc7ee9cdc5a35fddf8ed4510f1db616cd7f47f1d34c3bcf9c765620b77d14c26abb1fc50988e865de77d36bb219361ffa19c76deb83188664ee7689d153e6ab9fe8384b5e5f1833bd332d82c2790d4a18b1b7e076b83c2196ac953c0f6db5cd8c5e6c3638b7bf644ef9392edfccc01079fab5e612c677d3edec4f0d324cdaedb3f84edf83dae4f9d8c75e6d9b65a8f32c347f4f936b3ae54f60d8e7ee3fbf576d7a66b8fe3a0eb1d87a827cf91e072727ee7c20a756df7c1b7949214e660c8350bcca69966ff7b5ee976b845fa644e16f7eef618d736136ac2782cfad235126be38cf31cc84b5dd594768471da140aefa661029a61a3a13e644e1a614daadc21d6184b1e8ca1309a487920d435a61123e7c430927d843b924fcdaed66312d553d39)
(br 173
(pk 5 14 0xe98b77543fc907a8e2297b3241c8ab6e11149dc2b983d0ed39b16df5cb43735)
(br 103
(pk 9 28 0x23d3e69a2a4ade5576c73a4fe47f59c2b7fa4db0817110df363fd9285f49b6b9bee6668770eb2972cd4ed296ef9ad64c67d0727c6f2df4d3ea3359f7f5869d0f194ff4726f6c490a32e9af874956d97c6fab8d800cfcdb4c9c1d5b91f1416a95605e675ce671fd6e571db8e736a36624c6d868f30f1cd615d8d1631ae625760d28e7a7e23e372f2d31d841fc2d513f5475e406d6e6f81e1dd21dd30b7942a59ad867ae5bbe053f9b71b51cbeef1b7a63f93e976547bad24cb36c49de6337b8d8679006ade65a2aeccbcd3c7184fd541abb0ef50fcc24902eb94a8113838922213ee4ef22cbc8b4e409df0e514bc7e1e3b56c47c505356318d0e6f924fe47c580e8a8733445330ee5e6a9531aba769ad2fc21d71415bc7f6b815df6e0570b0d8eea97815aadc74fa50a7c4fe5494db5f4c69b29fcef138ef6132cd7e9237869b34e5e15cc3f6a55fc9)
(br 181
(br 79
(pk 8 21 0x7f1fbf4b6aea54c9633a97ca692595df0be4f1486fb25fe117d8c171e42cfa5e254be0b3e07973be4302c399a64b6c873f886ded8c0b944e5741cdee7cc96b0158e5c91d7652afbf6547e9e5bd96b1a7d36956f1139522757226d63fc5e6542cf6f36f7e4ae4886c321d252edeca513a5d178663f5f16d776522fd38be279b55cc89e0b82c3c9f02c8653514b7b2861c2185d560ab2632feb8c269ebb2d43cbcefba9848610e3633c43121629d63b29f10d46bbdb0c32ad677fcc0b3f4fd67cbc49219af25de6ba6ccf05cbf73)
(pk 9 24 0x12fb62704e95ea13c9cd936c237db82c63778ef0cf543c6c9d43a9cb5766305a36b73bc0c8719aa0b9b63be1d2f4d853aa375627c9d1e870782d1b30add668bc259af236dd4569d01a5ddf2705a5ec307b341727877a7d2e8bd3697b1ced5d66f4887cd3342594c83cf274ce8c71b01e677b53aba6103adc028bc7e059b559fca26db1b7ebdcdb129d01b7b13d8e975996c7eab4d83cf21de6eb9422849e6c1e8774adc176b82df469538ff7b3492b3664aeb512e67be50c78d55e9b81a320e356f7732ad29bdeb91794b3b5a2ee93ea472d09653537b9d0385c3b0b0de6307994fbaedcb993c6f038d74299c0281191beebea758db7e30f486724579d20e6bb7c65a86aefb0a36035bb7e6f4beec6b81c2e37bbecf142aa740b252fbd8e9d710cfde951785a49ae190737b7eb74bd17b296c07637582c4f3ea7ced8719e633be0ba2f3b416de5deb9fc071640ecf97968870b98edf762edbf6525dbde77f7b1937bea010496816d22bb1de63df2f2852f0b9d70e2d324304b25d37b84381076eb4245f629d59b5d1b10d0dddf648ccf8c2dedd3737784da26a508cb53ab99398dbd6e219ad238df924fb505d2e0be1fd))
(br 113
(pk 0 0 0x0)
(br 97
(pk 9 36 0x1415fa6dedbcf414b6a38747a0b54878db2cf827cff2c2785c04c1556e947a6edc0a3cc5e94f5f926edc33654a83cfe0b4b8cf1633ed7a1de6bb095ee630e9e58ee30666cfe6d86833b61e4fcbca76bd1e970b24f0c323fef7d53a2779747749bdbd1bd8e85df4ef25c87db08ea5079244254e43cd8876367af77996b1cc9a748876ea5634e5c0487bb0bef46f4d9ae1798341657a26a50798c69d4f97978d39bd709b166b8661fa432ef91ebef7936f960b9e9a66b7da8a8e67d0cd4a9796de68b31a5cf5d33a7500d580f32db4a79968b31b5c27d3bac9b87558cb571b3a7cc9ba33d9f048f37a60b31a8de6df834b54f26873ddec3274ed82c25367ee7f2354aab0a1af4dcb74db8cf2ba3fadc2f69746d8d7646e7d2f36e7324c4a2f349d7edc911bf67a5ec1bacc09b5e9f4ba2f7db2a3613169d79b7b77899e9babecaf44d4ae14e8c83c790c87cfa5c6596b5aede60b45b35560d3bcc64e21e7d857c6f6a1325bf0a9ca1876fc069d748fbcb46c16558e82eaa76984effd0666c875f096f603719dfb730a8eaaa76bced70946ef0507)
(pk 7 30 0x2d8bfbd8bf37ae979bde524facd71d169852f636fcd7e935edce9e137dcc3b8746c97d1d4e3c85029fd1e0943a7d8370696a74b69bac414af45e04d1edfba5de35d7fa9f60dcb887778383c11e4f9f9b46d47275524bd))))))))
(br 117
(br 113
(pk 9 32 0x11b196f65f4ce7955a5e034d9cb3fcc878a7d8651713b9d55a8d43f6e72d167f2dc3ede77d909bd5d1fc923a778d677a7f831bc7f2841c1d6b0e47a856e7d71205a91a2bd314b5097e0eba49f82e21241edc8b633ac244e46a2fbe46c7e7f1e66c28078b4e9acf2b71fc92f7857092ce797988d8d87f3f6188d979af36271de69b5f380b861f36afbb9a477b2b19de1d43b4c11c8d3b445d5748e2180dc611851910ad749429498774140616054bd164bc86d30cd3eae846a2e37b7c01f1a71c42af8e4640979e3825e5b6a30ea7d169d558e7963c97def35888925b91504215f62b74817364ded99525fe1face3b95c1277a12bdce99424eed6084fce3509aee3a50e986b05268f4bc4e1d34925373e1b42595157d82dfe0abe77ea954ffed39c77f6a3c1fe584554119d6daad269782c796f45b8c1b7da7e45d383efa3975ed03a6c4d718863bbc9ed1105a4d55b705bd87e2feba36936daad5464fe0dbed2fa6dbd8c82cdeab4686d6901d4f)
(br 92
(br 151
(pk 8 18 0x1d84e156e598f7f82c8f7fa56ac6d009e9accd28f9f0ec1f54d48f311feba2de887947cc8ffe421e3817bb9627e59651b477aa3bcd850482e3f10d363bd32a87f9789ac121d3ee24fd086d0f352bd563bd991e7f7f9942e0b4923c15c63b54f05c16a57da4d0eb73524a6f9c36cbc3c3f89a8fec324816c44bc77562f1c5dde66bce52a7cfce72dd27347ad2050b03d1a1f98ffcc10fc770b64e27a36be8b777b31d)
(pk 8 26 0x17ddcbedc8ed62035543d94dcf82b7b18b0c170291eee4e0746d6b80556594151b4da8b84bf3e82f41631809b5d42d7a26829b0a70a1df431af9be6b05ccb6fa66546cf63c83fe47938fbc6591d1e819fc1d39136bed409a23f4d84ecf61a0b7b73aa80cc83bb3e6a920eaa9b904fce1105e92653f8ed05629b1235f0fe9b0a69e114102f0f8d9909dd61936270ed99ebb82192406f546d29334cd30a6f8863924a26fb5d87f326a8f120eef3b0cd23171849e8c91a9b79aacfc112677a5f1ec6dcf2fe25589f79f0cd8fd76aa7a6a4681e9297b9dae321d6f27427416a11642870580cf782f4db9ce59dc779d2340699c3f11429387831bdaf9083b56e27d3dfa6412ae7cc945ceb29b5f07556f463410a03b3ba63690c368d67e5e1b44f67))
(br 176
(br 57
(pk 7 22 0x1674e6c9673996f63a9cd56697a2c223f97c8da6e6a328d08bfb4f445fed107da07fb20cd92350cf6d12d9d27f2f9d9cc9de2fb06efbe787105da8ab8d7677b5daf6996c3e326f9d35c3e04d2ec347a8a6cc661a6d1ee374c137c8d698167a1d59aad2f05ebbf697c64b24b34f9df473d51fdc6d31941e214ef5f4ed318f47505a6320ae7390d35155382bd49)
(br 64
(pk 9 32 0x46e5e935ee59daeaba8b223b05eaa46d46ad3e4bd27666b0ecef31cfe82deec964c98e8b692ae6c0b05d2fdb2363897deb32fe33b98c01ab1ddbdbda6c36a36627dd5e2d31dba5ed24aaeece6b51599c764ee6f6f63f93f3659538c449770f19bf23d219563f9dfb6595f97b4ef29cecee6fb0c7f1907fee2c599b828f26964cbed28398839baddf25f660375116547dbd25111358869b0f63655f4f124705f6712fb3763bea9a9bc0c1d458da3922cfe76771039be3e4dc11b68f55c390f3f648777846e3d9ee2034bc17d322d64cc3702f25e7d4b9def5ae77ec965d9f6cb3360dafb0bed38a4a2cc745bb936f6c135d19ed002efc51e97ac83ab3a79f7440a6d6b8179891e6537ce69aad94823fe3874711fced052e46b969f1908ed9b65f31a7c65de653136d67c63b9f6a876d3c7de29b650c647e738c3af4e7416a4b)
(br 103
(pk 0 0 0x0)
(br 71
(pk 8 22 0x597ab30e0797aecb3361cf060fb7d66fa3ee99de4929cde8b4da5e644bdf50e82778e414de99ea8f68c226a25e0ef10bd77c6554d4d7c40778ade5eb33bd05a6d7195175ba576aaab218727d33d36d3748040e97a946492a236f383ae757b358446b25a2d64493fb280dd4443748259b74cd39b26e0fb4490590efa059cb4cdf192676a4915972c0b6784553cdf3a4110d16e759aedcb15b89de9f1de143e3233d23887a638ddb51cf363125f67)
(pk 8 32 0xb1b4fbedaf6698160faf6320ae5d91175ece5d9ece61abf0bc27e761ba2c9b9563bac1793e4301be681eaa97926ec4ea6c43af657becee305e39234de7ad22a9ec374dd995ef897c7de50786b36499f0ce197cef10c04c7f4785e4bd1e21c15711ea6ea9376676769b83538fe0b9240bf69e8e40bbdafa6a55e26b72e1b8f53a3fb7b04788ca8a2d67764d1369ff682b4c649feceeb31d16269adee5f3b3bbc1d9790dc864938f8ed83f8742b88ca88166d8682e117e74dbf690525174631aca9cfa39192497dae36a73698ef97b07a8a6f9e0b6d3e0b7db5cb65f191fd4ee5a470561a66393bdc4e71fc571d36d1a691afce109376635989cebbaa113d1a5b7c64f9dea2c305ecae3a327d947c1d6a4b)))))
(br 183
(br 64
(pk 8 31 0x285a78d6080d57059dee27b5eb7b165de361deeee23f491de17844579a516fb2483c6d1faae93b30da623beec167d33d90a9d421134b4ec8294d55cbe314bdc492b31f9f73fb650bb39dde6037d82f6f1de4325e0b540318b4caf07afc9bdbfb3492b32cb4cbe57acf29de6c771dcda8f1cb8933bdab6b83b413483cb63f6dd955a4702d98bf94d3b726c2c77496b816fae23bd516ceeef3f98ebb1deabd971e72acd416b716f4c92631c89ff685306825598d1b7bc8b05db0ed8eb35db7b15cd586767d30784414f51b019247f6f321058eede9183ed99f61aac626bbd0b88f058d9ba63416baaeeb05db6e755f138bbc3696d1783d576bb1d76db218e9d9d051e073975f6d71fcef059f4f79a99)
(pk 8 30 0xfb038da55bb3851ec12cf7cd39b3da0a7f3b3990f65ede41aa3211de71bc3dcad7c11fd9a384c65bb2766a27ec8502edf07a9f83368db1c7f05f1e07764d4de0be0d50b3ed767458fc1f0417aec43599afd81b42e76d7a3d9a6a9f7d0431f7ee7c17b0c7a7ed337828e81542058f5f59ca8b46d4547310dd6110cdd9d5ede6a16999428760acd47adfec0abe556a241d53a363682cbc3f86b37d9cc9a7cf26191edb3065c3d058fe3f558ea8a6c24de49b50781c220a325f50eb8e400de8ed1eb175b1dae3f1d74a6db6821fc49bea573bb380597b6c7e3b3e5f69f11c40e71caf4b3b7b6b845c29702f04160a6a09ef8f604de92714e875aeaa97ba5ce59db37d0555f8ca3c0649cfa2f3781dde77))
(br 103
(pk 0 0 0x0)
(br 190
(pk 9 27 0x258d2deec9cf667a77d665e592ccbc7c978896ed7459a82a8845a68232bb219066c2582bec97cfb4d15651b4b7e739f5cc33237c1ece39c975446d86dccbd5772dbdb8c229b5510da6eb039664e3592c65d2a2d7411ff8812b23b4f8fd1b37a2cf6e1a6e09aaedaf2f8c89f3872cfa766d769bb0ecaccbe219642f1c764fc828afb4b224d5c51b73e989d3f3693fb68177c8d7584517a69d1476d3bd9ccabec8aaa8dce1269f115c433d7deb93e7232f67090f65e17aa9a405cb649ba36219af957c59d3719ab8be954571acbdf2ea6e4917c66a1bb3dd99424963e189247253f1767086c6058536e09c74cfbe730cfc26b9cf496739ce6209bcf76c3235649f3f3785e3a12d368b02af8be5925e99f4d3f6857b334d476ca35412a19d04b410a7dd78749247a8add04b60333c92ca6412ca7d24bda117492315ccb6f60371a3f88253761874fc46a8c7fd67f93)
(pk 8 31 0x738e994c6509fd3edc88b9bc280e6b214be1182eaacaae9be21a7d028b4bf5e05a21bc2b2bb4e27e9b27d6c6d076087f05711b4de645925db856e225be803b27d246812d84b50af9679c6259e31fa5e2fc58fbc417d312a3a2de9aec508cb7b00a1cec87576319f538fcd35f096fa7a12efb5e6df10ca9c3a8317d9c3f9042a3d55ce97a7dd9c6de10e7d32582a2d2f4f97da87d7d82d546d8f2dd62037dba54e6347a7cd542f305ec8443189eaab8c7e358b0fc2c10865bed8e87fc4aae20b2f335d7ce02f396cdb82368acbe7da3f69ed1fdb6e749)))))))
(br 112
(br 154
(br 151
(pk 9 36 0x37e2a6ca5ecc1b8246fb3bf4bd8b76c45e266e2586c1b96848a6667f2452389baddf93b2dc1302dfef156e76804fa04cec93ae828cc2e8b396bf37f9136d37a136d8370baafc5b4dc33619e6cb882d2f604cac5befd52a58e7ed956a41cdb5ef1337f05449d15eec33c86c134a65093f822daf9be578338f23c2734a5054dd9115d0551795ed781cb18f01f6d54be6f9389b8df1eb6679da59ab8fc7db723f5e16cef8415c4dfbaaf8020e2a6c9964ca46dceeeb45d22081c935fb269a5a57b9e59dcb5e6f967f5571fadcb24b74b24ae9dd309c1595527680eb75f32f13c9ea8dd555151352aaeccca2096fb74592a33b809bc9db7f067377150c8a4ec309cfc8782a65899be2dd0e239b41cda0dc06bf2a158b7fa29bb8b2adaadaf2bd1e5f23f354ab3fb06db781318d964baa7422e2fd3d01a8cdf6197e8aab34f2b352aad97fcff3eedc0ec950b88de4a83f5518573d1fa4d46ffb349)
(pk 9 32 0x2295e076b9ddc2749e41326152aa907d03d5376bc3b2b2d66b29be5b65305bfc0e2789c011f54f47866c0995f0cd0916dcb70cdf65be55281eb6ab26ffe1f5397c0f52410390f02b7e11dfa2b71900547a89cbfb7645aded6eefa28aeabac4063b55295dbc45900b5e1d6e077da8c4f1dbc4a95f3893a3de9fb9200ecce81750846a737cc387712fadcaf47bbbe82fc0bf5dcb3a671891a116bcb406deced15a1c3b40bbb9dbbec9019ac56cd4ce46f1328ccefb26dd1e2f991deae1597d02c8aba3b6493c27f0aa4143b6f0ac35d1f264915f6ffa80d5774aa449107708234884de4c81e1a98275273abb91e3e1dcaedc5f54847204330e82d79f40eb76bf7c32e90a7096d9a57aadd4df050fbf40e99dae03194794b6fb209ce3d056e4a59342328527d4399f53ced01ba82efd9d38b5d662cd7d2b940635b9f6e07b85bceabdd6e2bac4b41553c0764ef8cfb7fd03c0f373949c02ef9649adb5eec33a891af259a64ea70d930c0dfa0b963cf6d956b57b9d44829d92f4c771dbd4de198a1f053341591358051423539bd42224519ae917ecd313d66decaf51aba6f00846a77da2a340bc2ff22d29856e0b3d49))
(br 156
(br 151
(pk 8 33 0x226afec583718a2a9d6dac99e5b1e3f48e05cdc098acaff28d7ac69e223ebf1f87763f658d38aec786667b84faa752bad23a6f17ae7046b52b32955ed797d2e37fcf553d5989aa901f6ca3134d2b33d5481a4d2f664a4d043bf3ec896aa7b1e05d291ef2b98501c55c3b95b257fb913495ca5955dacdbc955c780f44cb66754781d5e648cf7d50b85338a965bc072febc930a096eb65c5c304a45052380d62792d4cdfa6f15b7ecac91fa4c16a4479dcbe9873b2abf43760ddc51789b1e644bf38c5490ae7a699a895eb36bdfbbed4ae154a5d541689a2b7c44d2a761d9fa74d52f60357402c96d876c9513c836032c8f29d690212bba8372a9cc0360d0dc15c7c11ad5cb202593f3a9e56566014e8fe4c3bb9c5013dfd919f)
(br 165
(pk 8 36 0x454b28f356b096fd64b5e7d35aba8accd7aa54f4891e47f67588fd66eb94eadf01fce3b6fd1532c22ea86e67aad67c42593c0f34acdc20709fb67d9501fce2493c7eb3255df4e995af6723e9ce34885791275f5527670ae11cb5e19c98d6eac94e9dd86ab0eea7b74b3378f2342257496576c4b1dfc07c9ebd238d66e64d3a56a247b530f88e46b0701eddb3126a9eea69a0b82b8817221eb1204ef294265e7484ca650f2c83bcce1c333c9a37225d938f5246efa7523b241733c956a111c93c596b0c5e7cf2e03d4af84f652bd2e0f55c4d1f13aafb988f8a87cd5c609c4b2679d9267cef9a81e5f33d431e47bea75641472db09607f15900ace7d7341329d81e25cb9041fbf1f99)
(br 179
(pk 8 25 0x27ff7bfd49f6129675db552d42630b4f14dd1323dda9d15f02013ad74ae8f9cec96d83a14992be4fac5669ba5c1e64a3de6c306dfa0e47d52e6c1828ed6dc123c7ce759af8d6821f07d7f2bb8e7ba83dc7f4be64b11cfd7be6b3277e3063e26a5cefa7c8d32cc2770f82879a4b33bfd5ce0fdb0cacf0c6b64b79692c4575fd2d60dce7db599fa0e3f2e6af4dc1627a5c1e0a325f3b0e4cb5739e713b37cbe4fd993eaf38f58aa2419b873ce0f053a8ff67)
(pk 8 37 0xd786fe652a04c02c8abb627ee3eeb1d8fd4a0764f8f0087d133bebcaf5cce1499f26e0eca6bc165c771912d3765168f8791e3f00a2632b988883426e4ee70a56c844c1809808fceb1336fbe3be7e8f3247bdf3e52e5126e61f113eb2396429682c4b8a00a057324bd04d22f1e931f78bf57e19a8acc56899d495278fc2353a8c62ded3377cf4eccf09f92478fcccf917ac02fb37f1f2d05a948f9754a4703a6eca0a4fdcd1483d7c6f15f64020aa2dcaccdf4111707a472d3751573b282dc2971f417df0fa6fd9c6497d1e326f96a2a474bd8b287c228a537549c80223cedd63ef5f957edfcdecbe3126a95040f2a6fec1b7e1f0edf67eca0047caf3061867cfc8f4a93505bf4e6cb624fac4af038ff6c0d8eb1fbf87c1e73cecbe0105c16cbb9739680f3761f1))))
(br 168
(br 151
(br 182
(pk 8 20 0x3ac99a67c4b657992eb4c912e961a1ccf23268f9e5ee5720546ea7eef235ad749d76c6f67adddcdfbd22ce8e0ced0e6756aa446b652522fa35a70c5e81b0a06edc679f5b968b859fb99e09a76abf79709121c66a7754dcb760c69c315ba479023f094b33cd6cb2a49876fb0dc04d17cbd9cf5b0c3ece76574496917e540c52541c871dcf8b67d7550a553fa645e33fec0e5b3a67d942d9)
(pk 9 30 0xfb22b94563f61afc9ddfe0ccdb8aafc4a8bd84d2e7476c772d79bad94f2268423f7a29779aba7a7997b39f57645d23f61fd803fe7635769aa9dc517a5c2452f682a7a68420427debf25741316edcedd65149d7e0efecbf0ed70baf6cac49c884dca60cfbe9009a67c5b03b72c88f25ba1e5cdb12c3b2218f2dfe51bc1304b0d7ba732ced887d6651bf6e7e262ba6ffec7755ed57349d8899dd915dcf57e073ba74b5d29f7fd53ec1f894fbec4d89d28935b00b89ac0e9770a54c19a8ad1312cdbff15caab3bf73cbde29c724ee40944a444a55fb806c843306b4a293ff1bc6386e90c7cc31006cefcb2067548c8758bec0e89a5dfe6b3ed5ceb4e6fb03fe893b2fb5524bd1fbc528d4a9f924d1926571262724db59e7965dcec2289eb15df6010eb14ec099ba317da04f53a11973f0b55fc9aae3f44d2f943f5ee26968af4b370db3ec13653d6f15ced6eab9dc01a4cf287699dd9013aa25c099e544eea41d76c13653b2b145fb89ae179a8655d6bddcf0096c7e79df8ebfbabf5bb55f93effcd21b))
(br 165
(pk 7 31 0x199581fc274bb38d56c2b47bb38794b03f5e5bb4d3b3f5824fcecfc3942586667a84facab708c540bf125c9fca3fcf5960dc7e7d34910a5ec1e1f53bb385d7599e08eaeb2265b99967c026cf52d23925af1c8e276d42b8f124e30ddd68f2fbc24dd4dc73420fffeb8a93b4f848e6fae0e19f1e50f16b9a8481f94220719f643b9f2481ea108e4569ce2561f63d6cb2415ece3b1999)
(pk 9 43 0x4f805fa5aea3f44b9e48c06f31c92d86ded3a43234021996b2b25d43b7d8a6f409feee0aa1439fba5da9d6a9628bc765ce05b6112948697fb033651fbfd4a1110dfb806296d0f5f8c94b849694a431f55e13ecc8d6260edb932f3d4a32d4163ad8462db708fc72d78ca04fbdf0551b7b0089616dcffd0e35ea0f90fb39ff373a8797304990727cead63c2b05aba2187d4a5cc4a2f4b83d4e0f9c973810adbd550e8f7a51bf4d43e679ba8a93ea1284eea5866648f99e4fd94843ff439d79e4f8389f58b6dfbeb9d917990cba87c54dc29e2cfb06e04cb5d5af1582b0c240e970fa1c160f198f0aef5241f1e562afd42d7a273e44db6d41fca644c3e9f05bfdf4a50fe53be1f3f0ef7e10c3c21cdca53267dcf07bcdbf27f6d373eb0c9a357fd519e212cdc90dbdb5e94f07f5c11c7e24d75d6e79bcf2ca3224b6d5513659fb714bd6a403a26ff87651fa5dc182cf22b53bed6e1584bed5d47a05af54b28fbb382d9)))
(br 159
(pk 9 31 0x254b67596eeb791dd7d03ae6b3d2ac96e957e0af7961708ed045bd178966ce65bcd62016984757e278cb48f27bbd889a2f76751cda55fb2ba67418575c57616453384546f68f547fa15a2a8c96ded5f804cb933f546014e9f8330700bc500ca8acfa7769b297c644f979afb62c5852676b348369ebbeecc7e97a045f6b1bdd9fef1f56718629d9f6c0bce826b09aeae99914f68c35ef6a30537b7b9f91a9c9ae394ea2c373f4f4767c8585ed4bd5d51a66db55cecdb278d4c85885de82b21ed9adbd92c6fa548d57e0735d97ede6a335ff744d14efb066b5746b2c6cf6d02cfc99e978eddf9e1f9f0433ba7ebf7134a2f599e594a441300b9c04e2697b4a8ec9544c4880987dce6a797b6948995721b9d2a791d96e444acfa485f7a2cf8c8383e04eacb738fd89ecd455955fa1350c16e74a7b0d5e73cd35bbd8b3db13c245d2ca3b32faccddf8bfaffe3da9)
(br 194
(pk 0 0 0x0)
(br 166
(br 155
(pk 6 23 0x162bebef3eb28023355af7019d2622fbb6c8be431f689d3a649ebcb20ec9308278bfb2ff513e887c259aa2f9c87db3fa6f0535)
(br 113
(pk 8 28 0x71358430b11ea2b69a042b814f88608e11a74b3a9153a662233f4c1199d90af865a869a2c223cbfdf2b82fd1a5e4093d3f150a4566aea99def24cd6faabadc97bbe6a7d5113c64ed1ae423b67da6814cffa4bdfa0b55d6e21b4cd456a27da9e2ae2214ef97c4f698d5bda8fef08229f516b81d57158c9acd56e8102b3dbcd751078298457091be5eee059ac2193c2209a20ad300548e52c75d6eab9e6ee49b78df562de4d842184d18ae69b4947fa4b)
(pk 9 28 0x17c12cbecf17f290c8a3330fecaf0c82199935954f6bcdf2f25e32b26f9724cbed4595f8109f9124e3c94f41520ab6701ba8b233e4bd143fd7478d9e7de6df8d9c0c21ad045245ad5acd76135f4c657e4336989e6f4dfaba56eb2691fa3c10864aea24909d84c4313529ed73a4cc991edefb24e88fcaf4be51d28f4be5095a752defcb2a5d6c6b9977f2db7b00b9232641521925d257a5c7f3e193ebaa2924cd12cb721f17095e12f4ced25da6d7f45b12cb497c2699c024f89b64d3ca110dfe906cb71e4dcb688109f92e3386061e071f52f50c7e57b8e632aff56bb91a9ccb1eb75eebf2afc0099f9a433293556698a46fe0090c72d78668f086b43d457b9d47e691205e502eac97f9d28a725a2955d912f9e9bd434dd1efb2bc332749ea5590d34bd3708c4733b93404ed2bd4b941232e2fdba880297d5812faa8d3abe6f3b84564218af2f0be435b04205b516cd5da032492f1e55e049dab69e184307ad168b65e37b525f5f8bf0235cd69a7c77492cb2a7586814bd2ed303e90fad352a5c136683d675ca507ff)))
(br 181
(pk 7 27 0xaf68bb5ffbebb8d0943ed23456322bd9ea50cf066bf7cefbba3cd75757e4c2f6bada8766bc250e5038cfb70df6ae0d4267a2f30b22975bd39d2a71fbaa4ca59adc249bfedc97c79424f6f617495912cbe8705)
(br 161
(pk 8 24 0x7115ef5da3b7a8d7467501f7ccbd61db7eb8239e651cf5dbdb26dcd21accbc5dddf38a34d299a74ded4dfeba6b838d6231c502eda50edd17047970cf7555fecead5a6a3f68d52ae94e9842f61177d26b705d757f20f79f1519e81e76fdaba69a21afb41751a732b254a6105ffdbba8c22a747f09c5e6e94bd0269018c4223f51a4cb7dec28a5eacaeb235d22fcd24f04feaca115299)
(pk 9 34 0x437ea4b1daad66978fd642e99e79409bd3a47be8230f7f8d6caa4653dbfc9ba807055c1a5caf08e63efe91bfca7ccc82ae48a5d567717f9eea97bce3c2597f24cbdf0ee548f66b22cf20ab2b8345e19a54a7652f8474cccb910775d65a5cd72150bf2aa692aaf32f7ec4abafc35f56557e9790c592fbd7cde08e4f1d9cbed3c25a344f08e3f6559e33df5d208e72b53c25a851ede24c97a2e437ca2ff7c67ccc55b3c775f9923fff4c04ccf194ae53d9a0272a659ccaeb7f4e88b94b4912afb6fd19e4737fabfb70c9c859eb99e0f59259bea865d6db53abaafc76937ee37f32c88be4f8f34c863eeb82eab0e11e0f6d92fab51bd1e0f0eeed8237d3de5548c5faacb1111af24627974a5e3f4e84bfffb12e1e1bf87ca7e5e103c6796f2682a99ba467896655f997fca9e4f1dd2ae157eff4bc7f48e9aabecd788b7abf69a2e6b91cc5fb76547b8465d397a8de6aafb350703f6b83d46c88697e9b9e3cbbb25f6aaa35b853d)))))))))
(br 167
(br 97
(br 145
(pk 6 21 0x5a3e8295e92db9daeca69ffac45b2f25eff74bbce9fd097d4ea2412c7daee7091defce5ce9e4def9e096ef4f88b83dfee78ff6c1fab)
(br 115
(pk 7 15 0xefef65ab11f6fe8215c1e0e6fd6c6d03e024f00462c3cd1d7befd0f83dfe8a969fc6331bffecfe5f33c7d9febda89f4b452ad7f8f8319736dd8c6ea4e6fe3b23fa595660bc3bab419f1fbcce2fac462ea56750303c281c9f49b8551e69ae5b3c3b01c543ecfff80fdc84adc02ff63aec6d5a2fbbe7fd3)
(br 187
(pk 8 36 0x27db693008da94f45ec769e0f4abfccf13d238c48f77927f6a240816753b46ddeff00bcd8e8b3eaed9aaff7ec311a58ed9388d27e369369edf8c58691cfc22e3fbc8297df23726ef3cb9e3f66abf3e8dbce23c9c6d3bd3fbf90236d8c2b9e97575767d6fbd86791b56916ef96b4f18b7de91f96318ef4ce2be745813575cf13d49bf1f89d1f566989d9a9f72caed493e2766f52d3bf29567d8cd1ea2a52bd9474dde46df5e6c32d37f76cadcb1c02d3d16e5b9cf236893be3bf1ea769aa50e5a8b8db2b0cfa3f1b5cf9792f0ffd47c3f87c2f3966dc8f3a6ba2aa4dec2a3c053fa7cef876d92e9f575a477e19bdd09f74e9d08a767fff1164c930a3f206a4cf1b43e1dda191c8135b9ccf3bd42ded14d30aa29d5a39fff966f6639fdb947b9df7cfe9)
(pk 8 26 0xef849babbd77b62d1fc7fd2de3187a470ff1b37b319d685a2e9d2705e77ccfaa40aa8fe120bd3a97a5c0eca6ff749d2df9a369d67cebcf0ff567f99e3e5daa87f637387fe91b504bb979de1dcfaacdf8fecd873bef214242f42a08e9d5585a84dff213f81d3a97a280dda6558fb6c8a8d938ff7e007d636b3816db1dbf53a97a1ebd803aa876e4252f588ede85416ab693af3b0c67ef672c28d50b48e7f1d9cb27ca6163df3f85e2a9fd86dec4f53a2a7d0a476a13fd3fa7d273d2382f74943b65f84913faedfeb45740eb753a5ecaeabb7fd50f96777c5fb9c698daad861b7a4f20bc6fe491e920568fdd4240255edac4efc6cf240ef643bf48103f21ca754af6eaefb7b59cfe27a97d))))
(br 145
(pk 8 29 0xc725ef62de950b0cea32d957bf3c24b52ea18fa258383c82b6a275ef824c74c4792ffc7e12dfed74bf39fa35c17939f464fd58631b5137dbbef2433fc00b292d16a29d0955886b47c10c7c8fa19780697ba7892c3e6a07654ab7226aaec75db0d7332dfed73a80476796b59a8c7e8b40a75ceab4bf7e30dd304ff25b9d561798e1692dcf26076b827ed4516e29d749bdfe85b2f2192e6f1f1affc8b7f85eef11e4b4f836e95db88fc43db)
(br 95
(pk 0 0 0x0)
(br 115
(br 87
(pk 9 26 0x5772a323474d252ca600a84703e6711ad59201bbdadcf89223bd6c77a60347c6ab40464a48a671fcd0a96cd35d7be4ce39c0a83e6ff252aff0b684f4e091e4e079a67ce7b9dfaa45fe64e997311a6775dec2fe49d56d070df421b9e648fa6bd40c17ba41b40f9c03747ad148bed4f3aa3c2c41d08a457b819f77e0f34cece5d0e9a4918a843db51849b60d0374c02ff05ee91a73e21f3cd3123bdbff386857724a48dbb11fa6bb1d9deeaff1b568c6623d0c54acd311e20873383c91933f3945dd462ef9bcb576011d9049736adc163b3bc4e73cfefd078b611c0c3fb34fafd1f57cdb9f1690cde2327ce7119f474d5188792414f9949cfb3f95a9606822c61a3fae697306a3498c7b647f3aa154171ef9cf9f37b692c70ce7e938d99df2676f125a3e87dd59236bfce99f2e6d566e70127c6a1e2ceea3e2ced2a339e25b7763be4e7782f74acd4612e796add2eb9e398e2d4b8f84b6dcf21c5)
(pk 7 21 0xe9ccb45b7dd366a8dbf939f7c5ae7b48fa5f03e3c780dc90959aaa8c626f7ec993ec7319d81ac726a471c44acc1ac32d6b62dec17ba55697739de115529a3148eb31d9695cc7bb1b9ae808c6ab092187515dfa9f63c9559d5aaa8d9d689a21ba47c77fa87624b463014aaac1f7d18e8d66268b6ed545889e79924e64b51a762694bbec5b26dfbf))
(br 175
(pk 9 28 0x156c3e583fbcd55d9cba31251a4783b6c44567d453ccfc21cce73dac0be0cded45c499780b1146d46f795746ea78bf016920865f88835bf73cbb5a52b277b027263608d5b9c3f73f6cefd50179246c1d76decb5ce08f3fcfa810f97cf0444aedcedb4bc79a5e4e697e4a35b65bd553dd2755da9cfa97b7b518ae3626602bdf5f041ba2a3daeb3246032d6df55d8bef21964e82db1b556e92d33d1be7b508d97b6cb3abd96bf77f8f29f4bdb6bb8db9d5406e972ceaabdf312a9cb790bc7604f97d52d18b9614d634aa291fc1a3141ea5def605b7b3c9a81dce8f068fd0e6e59a406a36b284d5140779858fcf392353de311f96a292fabd235b7b45353cdbda4b1c6b3f29a7bd4654f9784f24f519ffe1e67dbdeb8435a0737b8235baaa8d7bd84f767fe7942678c4f2a7e4920374b2553cbf12faa3f81fcb0fb0cb477462c71f9ac927bc2ffd)
(pk 8 23 0x4373da7abd87d0e67bc723f6e5461f892416196c3e65c6fa88792ab39fbd9921421d527cbeea0d17f6dbd887df103920f90cdf00aad3ebb6f631a04fc77b361ca149f32742f1e5bcca495517c2f5d835b6e7ae72f007494fa4abdce817ad411fc1b00992c6dcaab7957a89f6f03ef61fdf4978ffcf049defac0aec49f50f90c5090d53d0e6e769edc9f5460bdd2c96532ced63c80f9213f3c4307aec21f507d7755afec5))))))
(br 102
(br 172
(br 161
(pk 7 25 0x74a3669589da2b078217173cc221a5d3a1bfa41710ddf518df3a3bc6d1f14f6a84d5c423924bd38de0bc4377ecca44de14f69b432b7e482f429706e782e21a37a67b4c5761e9b54aa7559e5e6bb1f86d771ec6d67d4ea77f249e51b8cd69d13cdec90891bea93db)
(br 105
(pk 7 18 0x1fa8d916a94eee456f1ed9b6c8a222fba6c9661c5761d4f946f45ece5d9b5568566dc9bed7877aa173b3b538c6db63db26f38694a5768d724740b83ba16da2f10c178ae1078da5f71631a9fb660b9e876de8ddccfd97)
(pk 9 30 0x1544f38c17fc62b150a55ed2546257bfc74f4de0bbbe76d5018fdfa6aca5f4513d46ece760763a6f3ee3cedaa22e6aece8aca5f873be7ab1019aaef9e479ec6c3b3d792c7a90e1d5dadd151b3c97dcf59ba804deee0d2f415333b752f88b9a8268fc6d2e8aca6313eac1a576fd368ec0b6543d274b7acd94220bceed3dd74c05cfa5f69bb3a2accec6b8dba844d411bbdb1554e0ab35b91a768ea367d2abd7674513c8aef0f9ad4d1f47d7670dac8422efc39836bc173546c14d63a6313c0f5f59b28be8dbbcecfa6358a430be3bb50537d571e34b78bfcf753ee493a06c9f732dd920fffb2a94be64853f4bea13b324daab22b18c6abd421cbbda194fdb9269653b4220baec17ba74c8a1df1e3b2fd94023f0baf698df60f1b61c3bc6c14177e84417ba79e18bc81f8d9d6a835d279509ab249e69adecc5b8764d1eac64c06ef8b79510c2f5445cd43db76e48d353be4d8da8c6b66c92aaad928d9da115185193264f10e75490845cf52222e6a2788d8db5e77518696ed63a0883b548df564ed8e33c80c622189f56e9b9f1)))
(br 177
(pk 9 29 0x1540bf8a7565fefa17fe614cda791a3e71a107c1f454e90d7c3bd5dfdc92c85cb17e91bc9771e6eed4e9708eceea16485017c55d8aebbe36920f9ff17b39d9ce4c9d33cb9ef6806de8cfc905c159bc47bed6bd3a3f295927aee468f7b38efb23a3c9de6b4b8fd3a3924b4d1592ae97c7b65d9f9c8ae759dcc7f97c76774bb8e6d3b2ecee13e83ded10f6c3fc62f4b4d47203aa495cc778dbb3a5c8d651f6c81714be0f85da756197f4bb3bb7fb950b1d5699c178a485af051fa3eef82b847e773096d1b18b7f643a3bb27da597a64bc9edb98778a495d83cc6e1db3874dd9dbc77cf5de3955a93f50e450b3274d546987dde2b31f107d25b60b8e415736bc67d4aadc27e99f9a7d7b41ee78394a3bd0a1482c173531ae67d01d0ebe7485549a68f53ff94aff1d1a682ad816a451782e632da3cbebb7f82c53896dfb54721cf6717cb6ffb23a6c81dc44357576aa3e6d)
(br 182
(pk 9 27 0xfd6f23764ee750b8adfeef82c56981df4b4cef65d55d30b284bcc2230ddf257cff3bcb88bfe178aebcecc38be875505a9c1c9769aa82f7382f138bfde9fa0bfb38bee28a65a733636a532b3c8a11c92450bce977574e2c6756a356109fa6353797c6a455f773f49eabc93b38eebe147cf2e7855c3829e8140bf7f1ec6c953b58d51df0f89a866a5539863e07dddbce2aa4f38ad816c92ab3a605ec908ca58acc6d313cdee76387d3ad7aca9dde3885e73de5af355283cb6a724b0ced611dfb6ece3a09e631f6564b9ea1350382b6d2ed3235ce727107ea7749c9353f636698533dc27d25ffcf24a8e86fc92797deece8a5b30dfa9746c4d1f01cc644295574bea9e8a1f44eac97d7892f43ee99d23f64c9e7389c61cc6c266a5d2a05ffaa73c3a726d)
(pk 8 35 0x52c6267bec8d518fcb6a454e5281f21bbea555d4a8c9d4985e0f27a1dbfb881595fa9d0f520fc9bd0921a7321e2d4a4a636b32a79c27889c76dd9ceef683eca57a94a598c5fa55ed1dbbe8713e28eed4ff4509e3e721df8dacdd35206e1c7253f3b5e6a3bf8abf55bda0f070ec39ff43852acef43e98242a51f7aae81db6d79aa1d15ed3b8447ebb79acacda6e7ea7973c308cfe287057f9c7aa8d031b4ce0b1c8444f34b9ea97b5cf9238bbc57e3fff7325dcf74bfdc407718d9e4058fb0c76874a98de68affea5cddcd3e70abe28a47cc6e781d2a89aa5ff9254ad8f4e4da324f7b9fa6b9a7546317675598c43539696cc2db45549e89e3bec8ef395981b0bcd41e8dd08dffbe7ab9b2552f6aecf2e789fbf))))
(br 172
(br 97
(br 125
(pk 6 21 0x5f999b7426791a6fd37e8bf0e2fdb9f7148fab2acc4e1d3caba24785e6b3b9df613abbe40ffacde6037e82f18bbcab1f3d)
(pk 9 39 0x1de12c3c1d34ff955e431ea771aed3cf0ee45f6cd793f8cc25f6f60e88212cc7a40daaf682f0f3baad1e7a6103bc7cf24f6c4e3d30d89de69f51d75ee793cf6bc97c37e99ded797dcf557089c3eea550bbdefe34fa4fa0b9eba9dcc2ab0e82f6d817706d798c0e2b3b6ab5cbe3d279df0e8a03fa4aae913cf5fa69c395e77308fc34d7b32ad5bfcd32f82a2b8d54f79e6f6f2079efb72863c2820700a9ccf15c1abb3b462b77b5c6a52dc14966b0971431055145bbf6c7dc9a289e77a3c1adef30976618d588baaf46957b030c5e47aef9de1784bfd1e85f85d467695429af27bf5d9d179e49af85b55eba5ec6d13d0e8bcf3a63f3b3a0bf5df1fa1c4998afb84fd8a6d93397b66af700a2f45b8c5f917548ba733caf2f904dbed23d17a9c9e24e08fda6827b4be976ff7bd26bcbe8ad3ea3a5bc83b6b17fba9de7955bb8e1538c406a1aa2b36e29178333c31d784b82ea5f1fb08172a851fb4cbe61270297d0417379e9e4e7f57e9a699efb34f5e6bc53088bcf273a594f785df1df542583edc70ba74e1f7b3b))
(br 92
(pk 9 30 0x9c1d0d8affa484be0f050bd815c9f249536b2877c9dad529c2e17e36c398c0478b4853f6ba5fe781d0d89f4f1cf35e29d35924c68da2c1a17b752f921278aafde1504241c10751b4135ba97c92f47ed580984af336aaad67cf7948a13b3b413322141d8237c56bc6155c6cab278fbdd4020f7672feb8ee4930dcc2ac052449615cd027a7e2acd65f5177cde8171acde65734f3f4e8d6d27d1a7f5d9f4c1d236f5bfdd8925588bacfa5f7b4d28769a0576efbb3a741e82348eb0675930762df8de9dc936a82111d52acd142f1261aab04faaf445c92ca8dbedaefe54546bb4e9848d7672f8fcc47a5f2ac9ecaa28265e78bfaea3075851b35e281772d2415d84cb41348754eb32f9cf6b0508bda27b4dcbe2089a7f2f246935e2ae63149926f46d40a8dcb053e97c22f689e658c3168df7c7a35fed8b414eaccc28a01aa07493497bd4867e8aefb5d805e6931fa2d46712fb08ed441a7eb4c8669ce89d1b02eca8f54f5155d3a8d88682118a3f6adbc1417d77cf4080516a29318a775cdef421f522e49c5663a1d84ef5aeca7d2264370d5061e2a9e99ccb72c02ae10ba8c7e0179a8a053346d92b3379fb560d15829e8f7aa75277b)
(br 113
(pk 8 26 0xde924e5b13cef5ee0179bacdb8224869f483cb34f1f17e4c8d1df8874cd32f3c4e5f7fa3635f9e5b5eea28d8043a6fdb4987c4f45b51cf77091b78b3b565f6984d35f459f86f35f6b491ee7b8888113f24613c9d1eb1091fee1d66bcc1b479b3bfd628306a4d0981fa8bfbd8ee57b29a14b89f5cb139de1f0ea4d4677cfc77e29de1d1b7837f8f6b5b745e73f4c028bfd1c5a90c2de9bf5625f7d9ae11e2b7351389224f3b8466f1a62927948ac26df509eef0d2e2b1e790ca9e8a3e4b)
(br 115
(pk 8 22 0xaf16cda6273780d627a828f32c31db3f404db0d037281aee0da67b37fa3db67d07843d37b4b3b987d04e9369e89a2737c98bbea7a4f36cdb3b6f669719bc02ab13d55c6d65513b8341ba302bdcc4e89a0a3c3a1f612ce4cde0d0bc1ff337227166d213566a6f1a285770a96722938da2791fa60ec1144734d884d64251ee4e53ed02109c74c183ccb135dc15d5713d29e57a5c4ed30afbdd8983bb1a5c60ea0a9bb66ba2f3b427bf7b8dccb989f9138fb4cb08abf039ff9a0f3f407a629bb69735c3b0487cf)
(pk 8 35 0x256c675b6bb115ee30c53f5dee172ddf0451a59d299673d7cfd27804e7d989eb15dbecb6a54b97f5cafc74c7d4d70f1ae3a27be93a7dd9fb4f6e99d52e41c10047cf6aec9d93e91edea0f4e9f76c6105c9d7b4643043278f7a9de0f5b98d46d303f28043e8f1b7fcd75dbab7226805d9d46db17d84c421f19bcece1b7db1613d146d4787cdee3e63f6edcb37b8d1613db6b76989de7671b36c34e93f0eafaf4c22cfaf16519622a33a9f9fb62abbcc9de945bb38e5f673f78973135c2814e8e47e977a0e8db09917c11f4735724c9c7d8a7149e79427a114e869671b37ef608b7321b09bc3e898df1e5987a4c1a0171a8c3a3f45a36178d324ae67789c2362b35106bcdfabb0087c3a3f134178e533a6f77)))))
(br 173
(pk 4 11 0x3090c0bdecbeefa3daedf82aab2573)
(br 177
(br 92
(pk 9 35 0x64f3d655dae9da75c5132cc7fb4bef34d6bea8f5dcc9491a4fc8f6bcf37ac9ac8d2d3d2943daf5ee01069247e9ddfc159b35cebb3180d7f95734a70ab23bc1f69bfae8abc5f4f69f9edbb32137e83fab246aba4906c7e6b12177e79933a4ea890c74712fc86aba771d2ba1ecae754bfcd64696b0c92b3590bc5eee2f345ec73e8fceec93da6d7d82f24abf73e0f59546d6552bad84632aa578a86fe4fa3f6575acaa6ac0f47b34af31acc17acaac3ba62090c25ce613ba3dbf0571ece1b6e68d88f5df134bad657354ef60926788ba367de78fc95ab44dbfa9789c510bfce3433184b4d94435ccca6d1d9f4d736f6cdeb2943d5d5935d71ed5533e0b34c6b9c52a81604c7e0bc59aa14763a8a92ac6fb77dd655ca6f37ce5b2552033582cf5f6252b47e252de41b2226aed51255fff681dab5671417584eb9571b129d31f5bf712d0975b282f69d9af7107db3a17e827d8a31b0845fedc9710549014923ad3dec15dc6a98363a366932d4a3f4ea4c337596985520bcd612d312bc526ecfe35dddd9ded5d9ea95137fb35ce613554886b982f5f)
(br 158
(pk 7 24 0x7bf57b9dd17b1e08fdfee716eac7fd163ac47d1b2577b097867f81b042f03ffe170ec04c35ceaba137b5545e0bc8ded82f0e05fcf2361f50e9904a3b6aba9157c2e791a67b9d42ded9ac354852a9c6aa0f15d4abb79bf4ee3306d3ac7598fdcee780d8612dbfabf687f92d6c3eef)
(br 165
(pk 7 19 0xe5bfd9e41a90febe2fcef35f9c6bb3e3de650c55bdf4aa7f5c1e14b83d0a5b63fa8424ef656b96dd9dbc6fdf8f6c54063baded422b3e9ded77397c9679b9ea905e7092eace119e6d1f1addf03bfccf1b4ef0fa1cde036f6e705f1b)
(pk 9 32 0x6dd49f6af3cd427f05e52d1e09823ed522851deee2594283fa1fc3c77ad9b7d9c873eff817c2748fd76dcbbeb157e0d094798cef1f36c760f3ebb382dffae41023d48acbe8f4eb9c4b36c7625a552e8f70aa47ea5637483eba033ffbb7d99e8bcbb0bcff2697c5fefb5e93068498cb62effc5fa66ef509420b3b22f8709ae7a921fcd1edf18c269b3b1d2eb1bb46c079a7f99a7dbb03eaacc1a9d30a840e8f2da084bad952a3b43b9d1b6b98cdae79445fa3d7b848fcee9765066af029b7529983c8d69e2d6df1825e9bd8e60c17034fb07b7b6d2afd06c8d2588d3062bac4fbcb03b25edb58b70ccaaac3ff08872b9697031fa4db6a73d7e8058ee361d115cd20d44c1e9775a135ee1affc6fa9159272f684c1e07e1b2ca34a61c7f48e5bf50ee3758b65fa4d60b89b3a1bfa5de08e99b8ab2b1e975d89bc1c71b40ddfb5e2b66accaf1ff99f6c6066ab046d5d8334de8a5d66df84b283841b171d52f7e9e7b9fda2a51e3f4bb343e15bf05eca8da55fa87ab))))
(br 165
(pk 8 29 0x3bcb64b9b53a33f5dcb1f636bef4d67e45ffdd0dce7ca8be1e77c2bfc067917cef8736dd23ea9611ce14b834bda2f753b441cd0dcf2033f9bdb5cb60bd9c5f0bd5607828fbf46ba0b0fa41edb0fbfce7bb562e376767e4f2ea73e36ee7ebb3b78cdc34bb9cf212ab752d9baca271ffda3f469e7f4844623e81ac5c6019d84826acaf71b1be1cf21fc2806fd5d9dbf6f7420ec4f6bb2bfcef5b2967682987399dcff4e7d9cff0726e4117e776b874ef05e5b3bef9267f1261e6f8fbcdd651f09a2dfb4ef2a214bea9ceffa652d72c11dc6273bc7f13dae8a81f2a7291bddc3a12ecf422d99ebe36f7ef33da62e76f6c37e9fb42c713ceeabea4b)
(pk 9 40 0xb1437bb0e2f18a74cf53beceee3019d7289a27f690e566df3cf26146d1650a283cb590a5ecaebe9dd1345a9ced748aeab7b6bc179df05d6456f89e31af84b02e2eb83782e67c18a25bf4a10f274ac3b36a94af05edecdf2f89e8b7fb5d6c3cb7b07a3677c38e915fa877b5c20f3e9fc30fee0b854e41fd3dbfe2b3ba5ec1e36b9cc2d7a360bdbd896eb13b5cdf31cbaac12273e82f3bdbfa362b538daff6bdc6ca5b2f8fe0ecd17cc61d408f8ee1d34abd9ed4a4f6cbda4d14ed2f81c61f58c603452d0bcd2b146d55b607890eb7b559fc2df6b281b8930f2700e52d42768fe8a01d7baa7b7a4ca8d51a36ab6f7cf0168203aa4992dfeab46c17b7b749958ced00fb397d159e77c89a847ff6bc8c8c9aaea44160733c1a647fc175b04eb8b61d749da8db7b2f81c1e6d0c68acf45bb3a1dde0e8f85)))))))))))
(br 145
(br 112
(br 154
(br 151
(pk 8 27 0x7f96faf13b89f5137516e29a26cd2d9e59695423b6da2803d3d420bb299b7205d39d917fceff133dfa7fd1b9e59ea7d02e74db75716577823bb72ca6c89be72eb747936ffe8e214b84cf5082e0a962a5b9949e3c57e76dfeccc889614cee1252db9e5d2827fd12de2943471068aff9f0a4a82c81fb2d3aa95f6e944e2f159c2c84cfcab71e414de3fab96eca7d759d0176407b91b72bfe0bcaf6bd56519f16d99477700c15fe0b4eacc3beab755c516c79bf0e2cfd9badc8ecd6ca5a9d05af8eea139f3e50f0648fd49bd127c7cb3c53a67a8e23ec8507eac8777d7c6fb7d3)
(pk 9 26 0xbe43ac82a663b05e33c3be0dc2a1052dc12775e051f59c0903443281345306ae97d1f0ea19ac0a3e5b02b35153bb44b07ddf9bf8729aa28a654ee27ab75741787d6776096d9852a7d185e4b406ab05e6feba7712d4594f637e3e3d82f70625a3d0ea12fb7c4a9e6be2b5d993b9e95e3d90214df7153adc811f12f9e03d1f148b04cbc414be4e1f0a0bd0dcdf50b8bf5650e1e8f828960bdfa7937cd714be229142ceb2e814e2a4d4d38f54a9b7fe0522eb324cf27bdd50214c45cd6ef8965f3265d70f42867aa1f7f07b0f90e677f00e853981629043e9dca053ea850e45c7b022c42af83fd467864af7b7f964154566ea32cba096bfb9e79d4cd82db6e44b5ba9dfe763bfc47e76896164ec238cbb262bebf3aed877570eecbbdf2568a743f1495dfc956dbabbe1db3c3ede32ea67fe379ec45c9e7c25a853a499917edc6525a7407cf19e5b769f427efb85c4814ef5328b7c7342750ade08ca77e7a75faef9be7c9f1f2dcbe65eaded2aa39dd1e9f8727cf2437270a68a85d3))
(br 156
(br 176
(pk 7 24 0xa545e09c5829515a95959114b7335b9d5e97fb00aed94c725f38efd29e7da0be8fa1e5cda973a19bde983b70b75914dc334a82f65057b416d7a2a94be05fbb23874d731ced9145f3b513510c65d356d98306d83773d5faad5e5d957661783b8f511220f9f)
(br 106
(pk 8 27 0x12c5763faa2ae1d335c7b89857322934390b389d99ed449e9cbd8b3426cba60dabf558fe29163a665d2d451cc5e590bc6bfb8b3667afddaf0582f898722ebeca3e755c7e0bd0e7ed0edf40db4d69a263971242dedaf75a89d6cc150c656a5f00eca2a7bcf416fb6bd143cea259e9ab5ee2fb4505bf7971a97dfbdd8be936fd047edb7583d7697350a053d814beea396990c2cc72950589a746b576462a5cf22b914612c6cc99675f9177b22ce914138f1d4ecfcab997414854e48a866b5958acd5e023abe887e1f3e6fe04da6dec4315db110c726b3e975d996883c9f3f1f)
(pk 9 30 0x4fbae3d4a15dfb3838991f736454b3eca44d1f04ef9f8f60a4139fa91e157360c9fdb3a9bc14d53fa647a26eab49f0ffee86a2cf20b5f370438aaf1c93710443dfbccb4affb759a5178d42489c9e9bd6457026f2712fa73d32735a7b60bee3c69c7c4ce28997f6c47c10bc793da8611fc7ab22b9896353af11232ba054319755e3c90c8ffb518b3f2a1a8b5a6e31ecf23c2c726b1f37f2e4af54786195a11e6148ac230837e0c57f1ebe0ccfc579ec93db4ce7ceadf69833d38efe428155dbd94d51cee6120cf47b3ea2b7537117e9817d779c2e7142345e49cab6da73e6ddd97321915f53337d4e75b75c3131ed6fcdd739f63d13d789fb9d29c5d47789a89d694ea7ec1b9d76dbf6453751da6d4d38a9c4e31f941629d17da51df47e9b9676cf69af58f6d334e2644f5e0bc4a9a8bf8f699f4336bd337063f53a9545139f8230a660b6fc999a984171f2e766f6eae13de047ef846e0d3a812865ceadf1692c3b3ee529c7cf416219c4f612ddf45f147da5097af25d4376284dfd36a3b8d54aa24b59410a10c21c5fb0969d357151d46973cb7b3d7510daf455f68a0b308f6be3d2085759f0f)))
(br 166
(br 134
(pk 9 28 0x3292ccab347ed7e93f767b7ab9e4fbac52ddd5f458eff4ce7bb9a8fa9f73c56ff651c82b4d6466c535bad4e0f653dadc776bae1abba28f6ca0ab30202faacb9e640b47065a848c5d6813ec668e0a40f51eddadcabfb4f6d969ad27dd5df00a130955806f586eb65611ae7ab718a2a0aa3934a282ca165da89cba0af361a2aeb5bbb9774a7d8fbc62bb8113f97daea5dc522c7b4d66742b92ec2690cf3c97314292964a402afde9d24f29a74461c3276dda78fb0bef8294af4615d9ec7a65d69a05d5e6fde9d123281d1c8608e7dab2ae6a1badc20b47b720177c3f7fb6a3b72c0a664ea7edd15538b7d7d32dd3f64aebec8f7689601595a51d2302ccd650b4a05a86522ffb716e165f8173329f28d5ba15e99a7151ad19f614a35ba46ebed335ed2465a2b7a4fb29ecb708c1664bb20cfc56f)
(br 106
(pk 8 24 0x25e74473026e464bd89622bda6c8ae58bd07934b103610b6705726853c4b751eef6e46253f91b2a5c139f102975d99027099fa7afdd463f027562c60a81324603452fdd764f87b7b3754357f449d2c59ee0c91a882ef74dc5dcbbaaad02d37b5693e66e53375ee15383dbdb72972d4de093abb2df5fac329709a9d05aae0aea7ae9ca2d3d40b7b69b5e97c26bdc84fac4bfa828f7a4b5ed6e5fa60d47663c4fb2d8a5c1e97a04f61ec641eb7510c181a4e752f757d83601b0ac4abbd7e90cd7353bb4c4b2d593d7b52f10d3e8fff)
(pk 9 34 0x25c32d76a7d17eafd64fde2b5e76a9c7a86fc5d6a51aa049fe30482efc799467b7a5d0dcfab3ed0cfca418f8a48fd31c8d594ee6132e857571452bd6ea770a6ed3008215137c16614bd2396d920efc316992c76ac8ce184b451906d3a9790d4a199a625cb8b48acba6ed30ceb752a9c324dbb197586d247a7dbf34a9d2ed705aecbf36e9b93fd2f30cea5eb13ad465d2fb47b28de32d26f6190b21843ef857773aa2d91a8cc0816f7f45b28f582815bd7569cbe5cfa6bbacd3059d9f1d69761bed1545245a8d58714915c466e442341710aa27a0b3ea5f28245f6ca9b96986c205adb7f4ce97804863d308f6cba9a8c9a47e4b030f1ae5d944862d25aad374b99b642c21dcdedb770635e74ed12cb443519dd1502d4dd45594b724dbdbf4bd1565aeca9f4dcb7eca7ea2ef7e25b8a7ca32192f02b9990f4434cd02029796510bae94c38fff)))
(br 168
(br 151
(pk 9 27 0x1bf0496c4352b7ee1538134ba5ed7316c96773b4179a9f4ec3f9f36edce79d40be4c08fd6761f9123c9db8eb70d756e04f29cf2b939d1c9f174db21964f4deab137523a84b43f221a75cfa2a51634475f56f3d73dcea355db910e76852e23ba1d81823a4705b259b7dffd8e7fb06dd40996bf748ee7886a35effe59226cbd60d964fcc3e71d66ffb61515c04c244b4b744c35ba8ffbf752d7e73c7e28b589641965e849d906030babf2b5911fa7594f7877f6219f7fe01b85e4ef3ceb52e4c1f7488af64d47e973b73f7e591dfe9cea295e95187f4a7736cefd124ec51366b28869729462247e1dc39f59b92a498dfd50e769724df41de184d9bfd81b7916514edc25b3e896a3df80df50dfd77eb2d635a5c41c0bf4f52a2bbab6cf29d1ebad91632fc8c3bbdf9e7dadc41c52d7a6b0c1339edb1a65c331e569f7fce73fc969d0bc0a53c59f8f)
(pk 8 32 0x164b675d94dd7370b8996ab8c9a9d4cf716e4d5979dafa6259da8cd6614e8d4dfc7c509676a6eeb1dbe86486a3996dcd7adcdd43a8e21b2876646bc49d7d2cc785d4505ff81617832ec57fa75afd8b6146f35a53d1da756794b57e9b9ad14c20bd6edeceea3a9414f4041d81729f54b7302f5afca260cdcc868707acbacf8e79848a8784b0db643029922a12c36dbf59b131f9dd1e093b808ef0201d900f9cd64fb78de8a0b1e92f7e44db97ea0402a3be93fae7b))
(pk 9 31 0x3e9ed143e955a9d130a35f5388ecd699c7e502c291f456cf3290ddf194ad7ce7843caab093bac92c3724be7ebe9821abc4b654bdb60a309dcecdfc5f12cdf14358a5f3d66f58465ba2694f32caceb0a29829a563c35c510d3a7a0339747b94ca2e04c5fa148eccf5093abe59e426555d122d4f043cbbd93a146dd19e8ecd67725f3c2be28534eb897d1e3d258c45790c8fdec3bdbff0af6d92c6f896d640a777b2740d420a6f327f90e649b6c37cf3fdbce7a42ab053a25120cfde74760a7562aeefcf37fda36c532cde5331daaface79f9cf4ecbca3ef9621892f72019e806d7023517e6f12cc8ff2bc623f5175bd40a777bfb228ed0a1df9e6f2f985c415ab7b1cfb16f6313792c6b3ef11702baf28ef5ee60ab936c44cf6377cf798fc1edc80433bac2546511840c863d2ed85e443716557fcf47a5e123b1f92300bccf2fde0152cea257b4f2fcca8528d0f2c2cf0866273ff425b59d6de01a89aec8caee0335c088990c6b6169ed7439e5fa8137991e9be8e7b)))))
(br 122
(br 183
(pk 7 24 0xa7711ed096b2a3c3a476ec0d4556085e6378d2f5dce9bb659f3693e30bd31b5cfc659f1bcfcf7ce8de0e1d63aee616a1bc777e38aadd6b6a54b858eedb121be7cc82f0771a65478cb1aa57d9eb22d70a1bdb6ecb1aa39ef4ee9af8f4d4be0a32d73938cee91c769b96b9db60d574df3e8741784bf4c203639ec1ee7d95ae5a394bb7eded3a36c5)
(br 100
(pk 4 7 0x7e82e99b47b22bbdb61f)
(br 110
(pk 3 5 0xf34b4f6fdf661)
(br 108
(pk 6 17 0x3cd4e3b3ec70777ed719fd05e8a3dae63ee7da68a3d82d731c938289cced8d59051c81dae7b51472d75ce55e93a45277786ffd4bdae0751d8e7bcd415bda521f)
(pk 9 36 0x17cf914a33e6b9f947f46f0b28e42a9e77d2f693572cec0bc590de17b0d09db5cf7b9602f276a061ecb2e23db4c9c1c3d05b34c6510d4dcd46a3ab98ca5e3f1cb5cb26d63b0c3713e36b0a297cd5a63f193bdae4f89f0699752f613b2fb9d2eb763b5c641d36a05a7fbfb80be7ca72709de95e99aae82a6340a8a9594667c9fb9adc8aef3b6bb4c3acf1deb5e61b6ec6905f460767ddd3a03a7d03b64d28f4ea5ffb3e6d7d81cef0ee2ae63d8afa43fdf84fb4cdbfbed050db4702f01d775906d2a6d2fbcce9a3a053a59d3651dee669995d82f1dc28f60e868eeb9ac86d1df69177b9f73bc83a5905ededae072d3bccba7d3b9db4d3aa3bda0ab61f2ba05f818fbd1adbcd4be0772c36f3bda24e768e4b856b8c2df9ec63c6995687b4758650cb9bafb2fb292ec6a54ef482cde69f39d3e64ead9420b2d9bdcfbd9cf1e076fc36eb8e99f2fb9c2b1a978f65a61452edbd990eb4fb354ed7a3c65bda7402cf4579a5c16dc9975941a99f496d466f27c3a0db080840c14fdc18061365e5ec34291fb24f8742f10e6c279656ba2b5ed33db4707cf6e705770f)))))
(br 117
(br 134
(pk 8 27 0x414fa9d67a6ff3d3b82dd68f7db5d8e5583b8828967d944deab712fb18b417fc166992cfe05dd86d3205e91aad7482c5a4b16d747fb71be3ce90848fd31dd8e4d1dc4bd71f66d59810971792f4a136ec3b9b67c61f4a7cb416a51ff285a4b3261bec7f6b8c8c436ad4e87fb212f4c9d9fab0ff89563bc58663f8751e0322e75fe7d595d96bd1f1ffa7b6710ff4e5e169b79c3bc5916dec69f425858f6c87576058131cc816f2b301b6dce979ec43)
(br 92
(pk 8 33 0x33c3577f6a5d0e729f689a01194faa7a2c276adca672cc080c8259f68ad953e59e47d241c689f2741970f09dba3b8b4fcdf5d1dd064f944fe77eb0de7585193fc78b4f6138e8f6accd0505a3dd62b4b9aaccb4d2bb3dd719e3f3dc713a2d77439fa863272f0c82f556eb479b43f97b9c4319e5a33f28d26d28d8a5e3f058edc49331a5c3b368fd570fe3b639f4b5d6e30416e7514bfda19416a27c2b2fd85aeb82f4d3218f6246f07505dd3e21a5ffe1918dfec8a7ded479fcd52e3f3d15dc469f2c5700828edfe69351903dc5fe6915c02c89fdb9827b47e1f991269a8d9802ced182ae90ca38d3fe5e4f9ec631d20f39bc2f)
(br 176
(pk 8 33 0xf43f9dfda634a9de5bfb5187f3bc140da625cee0a4b1feec3bc13b3224e5b9b4be0fd58ca05681c658c8fb6ef9c5392c7f038cb0d02a3458cc0787c968b4080fcec74a4bb1fdcf662081d28ca3be8b352a5f59aec97261687c6f055dc997d66073ba9557667412cff1e32e8885daa7d943bd409da5f69a4ded73a74146d978369d9a896e23fb28c44e7a9d9f0a3079c227a8b4bc7798ec9ce0f932ce984bca0964f6612f1a3fa7c0b7384e4b1d14eef4f9a43a73f1ab15ec2b4cd6740a3f990bc51b26f3bc4e9b9ab5c653a59513bcfb269fdb25eca3243)
(pk 9 28 0x11e5a0bf6b1ad7b713b674c226f2c939079c35c785e2d73e184d35b5cb766698ea7ce739fdbc4d34ec084b3d80bc75860707e7e5e3187cb33fb0c2371189adce2599194cb447d3e6d34c164325e5a59e7a3028ac0b4eb3160f89c3a65d6a7b48f23fdb64f685e8b5d9ab1a1d5981d5bfb79cca6d0156e2b37da7946d799975ae7e20cecf83f2f27f6c6567af85bd31fc62118acdb9f4bd163eb53db02e217ebe17e7dd734dbce2f5af3b0d39d0505e1eca4e8f8adb6978961264e96d97cf673a884a5e65d378ad7632d7c73da1f1ec8634f7a811977c99dc3f1dd3a6932a742297039fb7aec6a240daf82f059263f2f9fc1b475e8644633c3a36b9cbfae1d624da513fe3b88e25bb2d33baec7ea279af87f6f0ff3eab27ecd2eca4f9b43302f4f9973915a527e5e6a14a5167a47a25b677459942817c7866a582b31e8e83bfdc159e71e6b66d176060e02d880e7c9fe0c40bbe9d00ddf517142a5f7a1482e08759e65389dd15a1d327c8f4fb2854b81d7cca36a7ceee955875b6f7957416bed3ec6235054ee9aec3a432ae21a097cee3f874167b87))))
(br 157
(br 103
(pk 7 28 0x7ac6accc28151aed458e12f9dc61de7acbbe639e848fe1d5914cc862f9eca5b039be3b009de82d75da2aa792372d020d77d6e91dc2e27bdac0b2f12f8bfa28f9e15b59de73dbe6bbe914ec021d45bbe97a076cde79)
(br 115
(pk 9 26 0x598a24ec886d70433d1f591fad74b6cbe3f879b6270db1c3ce4d663f9addf66ac9a5b63f0fdf8359bd659aa550b1a9f0f13819b753eec1f07e4de63a49823a8564de06e6a7dd214c84321ab8adad6648f1a6fb3414720f8ea9c97df97c07dad144fbf10ddace4f7b9652c153ea7bb3727f10c39a10c681d5c3a3a6a66935ee4a5bef10d3ebcbab12c4431da46c771bd1291c80c442d67e7726f923394ae65f27d29642c7e1507357158439736c3cf348d1e4df5c8b3e1d31e888be72a10d8f9421d996217199f46252c3cf3d2d2b27f2816159ad732998a4d866b96efcbb189f8b628f405d2c7558b7df966563a1ac7dbf610c472b32faed86b730874b3328a82e790c3090fbe27daf6ca355a7ce7edb7e73f1cbbe932ad0876639f3e7f65977ce3d0f96bcdbf0eb783e1d01b2a84be32c6a7c9fa36453)
(pk 8 35 0x20553d9e394cfcb6baccb402ad3c91846314bdce73c4ff3fa46214c78a591113956c265a339e32823155aeca9ec243017afa2fe8c27485e0c73fa5df59a05460da4c437e9878c192187de63f3eb212d738ac4ee7a8c0b561622ab41631455dbcc0cb98beb37ef7eba5578b18b8377def0f7bbf160b456bacb96e712456b24dcf73b5d144e6b59db177b6d713874cf0fb4f01b97bf07459ab1885edb246e310cf78f21d6fccb798fc24a2ee74bcfaab7485d089324c97f3f8c1b05875fa14c765ab13e887d2053f13e14ae55def0869196717ecc8aa888c329030af9c21c55189dbf097a4390f9aa307a5e77b1af34f80d16797e9e87c4e3f6f)))
(br 167
(br 97
(pk 8 33 0x3e4bea008f97d42bdd3ec6bb61aa78a665e937e1b029baa292e6d25818072f4a9d2df9d83f8d37e99e09bf0fc08e5ba9bcdbfa74c3875611fc7396f225c968207639e7fc3b097d5fa5ad345ba52f778ef13fd23e14077f9bd9b79cdf9166dab17c15d79e228fb7b41059deab7fb7e6f9d1de2596b1a179bfdb04bec99ddf068fd15f64b0340d3e12c2a2dc5453a5a12c2f73cf2fd3969f45aed8e655f7eb89c7be0b12fa410fd58c222b3bd3e3fdb04c9b2b96e7bfc16042fbd8dae0aa29d45b9ee211408f9cf31977bf058ac0d25a048bd222e1f2d4eef67f)
(br 110
(pk 5 26 0x39e1fd8ed6fdcdf5181dae5a6a67a3d0ee78907b0f7e614eb1ad306d5677ba41443)
(br 102
(pk 6 14 0x39f3ad41feae73890cdef0d461f97d8430dcc2f3fdde1de1f5190c6d751205e14d36f2d16c3fbf)
(br 82
(pk 8 27 0x57161def7cf61b896b1dbf053208795ee2fb21c7aba14c1e16ef6cd6345639adbf059fc0f2d369fb2e4fd5a945f559f85ba7d4eade415b77c039b79c21d19cf71bb1af1a12e67af7514783f9ecd2c67c5fef663429a8c66a0ae20be939fbf039d229a95df3796c7c7dc1168f9acdec34fb8a3c7f738902f7790412318c7a8f824de032d413f9d67c6f6311f6987962c755cde4f81b721a05e72c58e5a6f72e3ff3c9707b9e2d14e8c14d3f73284fa8a48d26ea313b37e82430ab5bcf4f9bc628f4a8ed071a4ba4dde4b)
(pk 9 36 0x12e3fb7bbb69a7d8d0961a7940b5a1dc1bf4cf509bdc59d33a3fc7e127934a5dadf6b987d39a05fae0dbf7133d423cc583925a0a753991afd13bcb815d822fa66d1e62c3fbd81f4f81df7bdb1c77406e0dfa8b33d053aa1c687d23472d36392dcb45a05c1a8bf3c5125eecbb3fb9c9612fd0b0fac7258f96d4504f2e700aecbe3f6b54f6999ed177ea8502e28769e0fc5b50ca63e2fd53d33018ece79fd8d6392ccbad3dc1a2cd50e67a8584e9173dedfa0f7fa8e69730a5edc5f65b6354abe73e29bd9b43e34b56fc6225bde73dbdb8becc24322c714faae3b457d99ea11ff3dcb63ef621d58bb096b4d45fa7d8d6984b0d3cb5a04cf08a2dfa9d55b79d2df850fe0d090a61fde40673f4a043e0a21f7c0d77815c5f3dc5420b45052748612ef8066b6112d8d0edde6f73aac2f168c76be7848fedfaec7e6f37f339defd33c1406814ea2c790bd56e7a339e3083fad4692cdee674584b2374ccf133b5cea8dfa8139fce008884b313bc244355f5)))))
(br 172
(br 103
(pk 8 32 0xa6d6c44d7ee951addb8c7bcb1af98fccb42185ed3db29e8248d6514dcf0ab59664e659763e29b4d39b967bc9184546f3599966d00a84b27e4b33c6ad372c02bb53b89e878258f99ea3598feeb79a2a07be0a71c38d336bee5e1fc098bf1b4f78fdd60f53b8829ebbeb330a1c0297869cfea7512228fed3ca6a9dd20d89c96ea6140accf7a74150e97ed8db30b583517fc14dbce312eac14de71679)
(br 97
(pk 9 34 0xf5c70e7ea147bacd66d45bcd020a7f67a7d9ffa431ff589deea8a45610342f2ac17b4d1e8107bf50e936f069d36bc3cbe0a97319b513508ed2a1dc3f481358985fe3f9de0bcdf761a74ecc15d3f32e98b2204c5f92115c29a3de6ff378fe6975d3791a6e1550a1cbe796e7a41f3fba8f7ed14c2b1e79ed0c41ea36e4e3794aa951e6177cbb8745b9e69589b5fe0bcf6b7ba8e8b383e1d085a60d3d0fc3ef6829885302630e5197a4fe73c2f45589c7d4cba6f8211bc41556719fc763d1d3a6887f81599e5156212f72825388d2b41711db4fd351984de65d0ed7cef75d71d7da14c368acf56e0d1f7eb89e4150e8173c483f9c63fa662b6bf2d0e8b6bcd614ca2f51594be7787fa56265d37ce8be7aff0f9974ef588137539ff66f97914e7d593813d08dabb77d45af40bfd3319e45d0ed3ea2b21dbc8ad3ca752584be91c79e5b517f83d2f6bbd1152f0d74bbc3bdece86d755b8963a73dfeea75ca3e134ff3be5e612293bbe7fe997d3acbbbd80e92d3ae7fb4140bae27db)
(br 110
(pk 5 17 0x3f74b5d42a7711fc22bb43bfc241a0a8130a7443)
(br 102
(pk 6 21 0x431cfd371309c77b074c3df074437a6d5cc67b2eb1aa50a68f4bbd43a9d4674b57b5d54314fb0f852e65cc863131829cf1f69d58432e766179bd9f716eade09bf6ef22ba89)
(pk 9 34 0x1b5c6d6dec1a2189c2e7afbd845b9f49a47ec6bdaf4761ddecd212fa5144e8248ccbed1c64bb9b8891bf47ee9235577a205eb2e88b62f78fd235fe3b078fdcb5f13bedc180c3aa2f213b8cbeb99e9975d2c2d67e9856681635c6cf3290c07fa585ed10dcb139c6797b4438265a05a8c239455ba9ccb138d60bfcbe58ef68105679716bd37b4cf43886a1368748eb4cbef2b989ce5d994d57b1fc7bbd87e2cf69a97c4e7294515dc2a7bdf6fd74997502791aecc4345f9f3c7a14270da4bef87b79ed36b4991a112facc1a7bccf50b9655cfe0140bf4797a0a77a1d1624411fd7b805ad1491945da79ef5d844bef34099ea10572c0665accf516fd0fe6145acc4d186d7b436bcbfde6e9313da6b8437a19e65d50f2de61ad974beb9bd3290f7b1edee1364cab96710de68b53ce96a74851acbe6d51f3c6b2fdd81d55c3fcf1ada845bdb0834243f319d0ae21973ca0f3bda62589c3a179c673c4bf3e2a944b01f94e465df31afec6ddec6131097b4cf51a850e218d73bd43f065de7dcf7b7b463219974dfe0d138daa375ab13392d569d6f)))))
(br 110
(pk 6 19 0x781adf8973d0e3bfeecabd8bfc5d27d5128efcfe41d37f98472c697b8e927d212ddee7ae76e0777ee90a6b989dcfbb2dc4b77053139dd46944113efdf6ab619de393e9dd47a8fc43)
(br 166
(pk 8 30 0x2b0536792627da3f828dae900da4d7f0aa789cf4967b788f4d3cf3da164be381e3d14c34e98a34c577082d15338a6035ee0dfdc2594ef77b02d84f6a07a8dffa69a2ff9c4ff973fdde0a75e79177efd0997d901b65cf309acf4deff7577351bc6d7f91631c03f6a5c5325a149d7ae4bef6e207829c7b5e12cd0b007d2eb7a49ce9869d770530d9de7b4563fbbecd0eb4d167a117e34ddfc8367b6ec22f23a66776fd3bfe7d8bf3bb7e2ec0e5e5e2731fd0a5ae8a36b4cb6c6bfc53134eef3069eb72978368bab0add6144688d7bcf03cee6155b9eff65db200c2dcb54f65345849dcd6ef9efe9adb9fa43)
(br 156
(pk 3 6 0x7733cc2e7b88282f)
(br 158
(pk 7 27 0xd735c05fd2bb1ff896d563f4bcef77ec9bd661ab5d44ef309bd56563f05fce02edc00c2edf9ffe8707b5ed337c76aea4dcf75d972cd6ff7060b350fde556a19b5d4e7bb8f69df6e4b2cb5c7f3ebadcf3caaf7e50d2f218218e421c1319bedcb620dbd92ddaca2767b4fdae05eef37b3fba9dc0bc96ebfb1d297aadf65b12edc079daab3fbadf630a5d56b76443a5)
(pk 9 37 0x8b0bfbdb34234b9a82d1415ed34bec6de7b9dbf77cde058ff05d626b83159056e0b00d087f25b5ed70febfd212d1f1566ea69896b47d97fda936bdae5a2b65e711e7f4b8da67b2b5cbed30a0343dcf43904fe631b4fc053fdd96fbf1cee7b84563fd321d7daf7133daefb4574ef7647b51e4b1fd6c12ecff87f0f31e5175a8c4d65820140b5d7764b6df81e4b757f97c6d4bd291e14c6d751223fa515f6ef9be3b4b9420acbed353d37acd76749b4e93f739ad4a125b757fbb8d40f2f1edb71df8f65417f27f134560377ee67a5477d251e780502fd5da296d2eff09738fcdf4beca8c2f1ed027da0382fd3ca5daf43bfd76637140b1dae9d5282fb297b9e5fc692f1cbb3fa9331a4b23fa914fe770905778bbded1e120f3b8fc17ba46d4eb9e87353cb08717781ffc7ef6b5c7f1de3fe93fc96df8db567539e77db9e82a88c27d8982bb12c86699fe25b2a8a3dae36af9c877bfd7659dd6aba8b289682436f773)))))))))))
(br 151
(br 124
(br 111
(br 162
(pk 8 24 0x5b7fa95941e122be3da9be50d273e4df0624dabfdc1c51ffafaba5c9b258f64ad49fe8b0e7fa8e7f24cd47cb332c7bfc9b270f3c67f0ef7234e34d342890814368f457f87ceeb124a5c776f0ee54877d7a4aa7cd79d9cba25b9c7b310b71e2fc9b9726f29433f87f7d8c67c0db9c7dca72d232ce89cf94ceeae896f40f1a6858a4ba49c29f651d994fe49094575f6e0951dc671afc83648cf7cc8f795103c24909237190c2208bb8671de6c1d34d47a4cf3e345b729be78d22183c629b3784b839d048fc1)
(br 172
(pk 8 21 0xd55e8b5b937cf31a8e41792864c579a61cca7f0ecc73315ffe47a4995432f4bd874348ea6dd24959904b395fcf15f1e73e4ce7ca876432bf49aec3dd232f3190e8f59a958d31a8e0bfe0e95e933f89557a4c3a4ff63ee5e19c1aeb23cbac0a981582637f8786f3d9051f0e6ffaf4512ccb33383e285237905e98d4e259c66620bbc533c1dd79d8830e3d89643383491e4fe486dfd15947618f882c99cf18d7b2086c33ceff437ff49c57cd8776f3f4674d8fe9225d0826093b98c1ae78dffa3d8f81e57e972483dbcaf7af710b74cf8bd8527150c7b871df9e1bde526978487dcf24b45d94f2121c7649ef990ce90a50ef79dfe0c823da1c4ee7b29a9dc1c59c6bb4cc1a3145a1d3a87337daf33c8615f947921b7f1ef59c6f9337f3f9cfab0a093b92cbf)
(br 166
(pk 6 13 0x1dc62f433f11f61ed5af28e6b5254850b72f3ae8effb75745bcbcee9d9b22dc7cf04b9eb724a1b9ec4b)
(pk 9 29 0xf321cff1d4794b51a38673fda9fedf034a3ff9244ecfffd21dda8a7d2d84338d6c5b3b3dea73f524d49483635ff0366b5613c471790528eeeab9725f9e3fe8e4bdbd496f94248936ef2fd55a2cffe358a6e57aa694249de3d4a9d5da26a92be6c478eaa594c2e8fee106d154a97078afff73d472709d6e9554bf46279f106cee7d0952b2a296cf618e3414ed909232496dc56efb3524e8844f4084b3845c6e2431eb2c573ba745b8c5e9c67f289061b1a5dff3092855d77c01773b03e3c778a3ba8b88488bc871c712e30ca5dc4e9d738351e9ccc74a1e72716a54e9dc7f093d9b88f07bca2a4ffc7bd23ccd936c707a453dd2ef8cfc84922f328ce9179ce70083c1a312b813097065bf131a6e93fd0779ae30d9cc4f43c1b529fa938f1b3a0cfd9b91eee3d079855e447f1ce2f1e7a422c72840dcfd2533a7e8342e9347af3691e66c671e4eec728bb721140b8c7f4598c1e9ba4f9e2baf27386cf31883716296e10d0ba3df14c7773f5521159c0de23cdc66e243b899ee08379f77e5ce0f7a5b35087e63a4b853c1b528f7be86724cf69b14b37cfae17d9268566ca9cc25528b2f))))
(br 117
(br 104
(pk 8 20 0x3beaf641a922c0d366b021775d976494101b5454813cd4d5f1021406b38ef8f051529a0a0f3197cb3a2d37496dc5dbcc0cb397c7e7709e24941e8f4596acceee13ae05529cd8e83fe3860bcd663e87a4a3d967093673b92c826375a1d5231cbb886641ff23f1cdf5b97c174d4b4950e793baa4b5364bce66427e4b81b82b4cd9d66e109654181e07ce81f262cffe9cc7ebdc06f4447b8829dcbe6a92878d78e15d1e037494c1a6e41b1d15ff0ba3f27)
(pk 9 36 0x234eeb150a6e1fd1537cbe3b42915f124a2cee7923543ff58d13fe5cb66a2ae76e587168f44847bfacdf72c3397e744b45d106ca2ee121e0f9443e127955a6f297cff3f850e9a304a23f5251093ca1cf6078fe1fd31381f3e057571f2ae574d906516b4a9e53917ee69b250867faa4df2f8f6a531a547677439e5a607c968996c59a0fcb9466c4e0fcfabc0912f1c7f31c670faae3ce5968415b792bfdfb879252756d36e21221b49a6df1a7ad5614b40a487f0a25a84bee23d9ab4e3cd3495c4b65f9251263cdf1eda65b268d48aca93883015a4f674b7ab094e73e3ed2594be2591a57b226a6b32e9aa47bc73ac2ecc0ceeeb10587d76a9e3bcd9445715f664cdfb9be1e59c793a773554fc8ad1ff672a111439604b3e1534fe3319a62dca0b4db5905253d21846a8accd631e9ad259869de916b2d18b39d06dd31649594483ea95752a3b4b83e151e3db4c4f56dd0e89cd66311eda659cd92169ee5b729284bca06c04a2b3218f4484de95a1126d6702096b28e341f9f458764c5a9d208496d2625a8d67953655ddc0b56412b9065c4e1d3f09b2f))
(br 115
(pk 9 36 0x494d6e72d8c4831ecd77c02b116d1fe655f0ceb955d95db331917fd2e2b95fa5df63cd6a7345eeb66c124f1b371ce8f929391e7f0de219da8a5dce47d9a8cc474172d862777dc414f18bcd46dfd2e3fcdff46b0569b8c577ff48f39b89558d7a3c2569250947e5558f91e4988f0dc944e2bf9372e083ee5d0ff8aa76f72cfa46a5269396b36b5a957384bd1faa355d6f15cb61aac6215fc9542a747fdac59a5723e2a296147b711fd2ed32ac7c61ac47f06d8d7ee975b94c60f8589b47ad15d42a72960ad324a7f3182dc47b4b9dbbe497ccffe94aabc051ae4bce3a7d87d76e31ec434967c2d00848ae34d9c942b87ff4d9d45c61d73a3ddc9324e4acb0cbfdc71fa2196c57189bc3e99c6ba272de82bbe658cab75e0f8992a8dd6777fa2a0b74879ce5a0f638aeb3510f78d31b4d561ec744e1f3b9f9665a12e70d)
(br 190
(pk 7 18 0x289cf1be1ab5857e5c943aeb4fce93a16e92192535f66e21d0fa8e5e05b78fb1e758ce0ceee9f55ecd25b70f90d1e19c9f6f71cc19cfc6f771be05461d498f5955ec92e25a8fe7843598674587c908765ff6e7)
(br 103
(pk 8 22 0x1d27a0d5981fb74e8a6c9588e9793a6f8113f157c2bedc0da8374eb11c909069bbac3ef66c0ae955bf41a952f9ec48d3af5fc98334845faa39b63a5e59c596b8dcbe78af0f9964a46acd8e3f0ed10ae97a2cd265e78fc1a73e8804254646b8d8e3df7c16b9e1b4ea2cd8fe12ab9eb964dd171b58152577d0eff4106aec835172c0212c70ef38af07b57a6f0e1d939071d448f929b398f1526d39b7492a0bf72925e74bc7e4f8e91e243e338e78839f1079553d869d759cf82a2e73d9b79)
(pk 9 37 0x13e2ce7c3f2f0d73e2492f9f416987cd65f9b27ecc43d58ce1bffeae4bc0615cb26d8d41638fc33b210ebc8b78a6a24d982f3e74b34e9e48719f8c0a6f59b96efa5f460f9e5e6ef97c3a27414bcde7b00cf0e7dffb7ce94b3caa782b96c47016ded63d97ddf1d8369320d4957e7f49361687c16ac214cbd3e0dabff0ce932accb5cc1433a4fa41b3cb7b8b11c0b8ab32964df3c9b6b77c9d5f329d92f1387d661d219cfa354bd03e5a873ca6ecae79839b1fd2f79923d7a2ad3c068b08a3c9b0afd43997e7490b727a0db961d49b8c57090af0fbccaf7660ff2e75464bd24b3a084957930ea6c872507d6e4955e0ae5892abd39a1cc1b783e431cf9b35e507d96b324a1f19cf2f3638fce9558ea2c827ba225f250569925c56e3d86743a73411d9e4c6a9639fe3ae7a4c1b09e7))))))
(br 115
(br 162
(br 146
(pk 8 23 0xca5782fdb5ebb3cc8a4cdaf379dda82985751209e719ed7c5e799e9be690eaca88677616b545e1d59b35b0874a3510cf462c8b1aca1e20ad83d179eac8c5165c32c787b85bf2565f4ccbfe1589478a6d7ed4b1eaa50795e8bc11e537c4badd37f9059635d12090c821447e9d91daff4ba8c2331024d2b4ee57a66a504cbbaa883d942eebc0af5763e1a8937cee6b595dacd5fa285307b4daf9f)
(br 188
(br 112
(pk 8 28 0x623b4d44817ab8fe898e1615b2df26a38a2f7d5156c9bc049335a89ef61b060d96ffa58d18fa06219bf253dad0648cb20b923019f493e17a35a9ac93fc7f770fe1250cf456769be3fb7f7d8f836a2b41f2735a69c996e7f03a5e3cd33528f1cd67a87da0e4c4e534cb5106d8373d0096c0efe79c5aaf1eaa98693b20dbfcc19967d518d6935a6fd4d24614889dca8e88af1e809ec5a062deac930cb5dc51892180eff4bb34a6f384d3b80dc6221996aa933673379dd50629865a7f7264bb9ef16d6a263f9261b4e657ba9afb16fd54f79e18349bfc2e08a7906b9b299afc895e9fb3)
(pk 9 30 0x2dc3edfcb70d87fd3644fa3dae60a6ab40a6a8f64516096ea5a84595bbf03946bf648f79c0d8530bda7357e0375103bbb352e5ba3c2f69cdaf2bd376442e83cd415df1ed73188876673ff28fb9b4c7f051f6dd1452da8d46ab7336bca37567899add694fcb5da23876fef9cc9991adc9291ed9b29b2711cb10acc4828f1f37a2f1fdfbcee9ce14ddc18569f96a8f1ed15a60a67a732524731047e5c3120d8ea2e7a18ee519cc7b072ddaf0591c0149a8dd517a863f9bf419bd8e6bc7d39a29af973bc261883e0f94f598fe3b9ec77588efde5bc8fdf288c76b770535b28ce60ff744b988f754071678aa1a2f644b4b70f7516f4cb73f92e15c78f8fb54074bebc16c8564a4310acf76e6af781e93639547c770a509fe8e241f1fcc187f14cd66fb5e4192762dfdf61fddcb3b22b996c92be7ca31687d6a4eff1175b81f04dfe698ef53e669fc0d9fa7f072aedf890ae5b4faa23a4c45cafb116c7f1f6b33d3981363c7a4ed76609234937aefb8dcb752ceb364a521621df99eb32da2abcf))
(br 202
(pk 9 30 0x6fc09a7aafffe6c5689ac451db3d28d7eb6c76ff2a0f29684cc35a5dd09fe4de1c5ecd6354a8bf0c97b9557ec8a95132dbf93485d3d5743adfac529ec7426cd0796c11479c26adf301b9b077cf9e6d8039bdf83c036aaa14c14c1cebe620f9d8e4dffce74d9ab35c8d46abcf2285b776ee7417f8425b9ee5c14cdfe1b1a075da959a9b1f0a2deb10faabcd6641cdb9e75c9284d2d4e7b6d66a3bccf783f76c9426a115ddc1743ee79b9b2bb05c298af466df19d5bfbd9f16866b30ae690ceca54c3db63937545bdf9fc0726e2bc2cdb348bcf22bb42b08e35b9d9a9352c230780e3ea514315f4073da666bdff2e1fe549b9f270eb7714c84a3db9b189b70415c63da84935a71d5cb3b77f2498f645db235c634d72deb7f57b410ef3c2d8adfb248318b0fcc5b508530eb1db60f4f96f77543e43)
(br 181
(pk 9 24 0x6ff6caab5cf1696cabac44ba9dc07e763bfc6bf9dbfa25d968864e6fcc8ad5101c1f046a4e4bfff3c5b66d635039ee9dafdcb64a60a6eb32bdfed7f7c94f16daf73c0efd6b7f89ccb15e3c2bdae7c6b556bc56a12bcf546eaa509aa5074131d68ae77d96ff4fb9efd139fc60f1d262586a27afd2d8c36f4a4dcf39b65701ac40eedb897e996a375644067ae714c13665b9ad8efd056456976ee2d9fcbbff03c9d3f640cd6cd26fc7f51127701ba8b762c901d479ce71741214f1c8325576979cca25a4e09b32bc3d8ac869f00e13ad199e84ba957aae758b1d39acd37e7f98de08def1efc973c95e75969ea35285b7eb7a540e6a51e4accaf73c5b5aa51a9384f1ed23df3716b9c50ab8348ea55928cec69c9ff22f028d6959f691a608b69f933de8fa1117c15bbe82564b4279373c4373a55d75e50ced04361baadc113843073f76f95e4aebc44e4e7c4fc1b72b0d612f776d55e62be3c133748e14caba8d19621201739836da894453c326ea217193b7cf23d6bb8b7952217ba6ea53dc18467d142aff3b5135094305504b66fb5e0a73ea5979b)
(pk 9 27 0x23c936183edf8ff6eebd26820b646ebbcd80b761e4db551b1c9707f4d4a0a3da09a89ac30ae056e87ad0f60f273138391bb634c7b053dd076eb1c485f8dd63b6c1eccd7dccd784e0ce0f3a86637dd39e94b46edd80eaf01e2f59964d7edff8247e880e19a551e0307a4cf58eb3b720d36df81c576e969a5feb130e2f04b7eafe54a376708f8068d049340af413e673aede61ecd1a76505e6a13d355b94d2ed072e4d84d9ad8567f26cdd2d511bb2a4a89e4d6613cf10d3e89db9be57846a132deeb1a071dd6cb7fde47adcec0a6265495dfdfe5b90c8fa501c938f6e96e5b87b72a5a237bde3bbe8b616edc48e7efeeb3e6fedd2548693d78de12f74436a510bfe78863a1fc0ef354f7f9be955754335f3e7a49b9ee73d54f0387804f22d79687cdf0764e3c6a11d4a357d2ae7b2702fdc212defd39eca5cf593fddcb1085fd5edc9fa9e17f05b9351677d50b45dc19571ec836ecbd5)))))
(br 152
(br 185
(pk 6 20 0x115650570bacc7a66b8afb57ee1719ac1aca7f07945d67dd248e1629b1d66bb2d9ef4507835d2998ed2f54cb6e2de7c749b32f5950536a654ddcc0e6f)
(br 165
(pk 7 27 0xfb3d17593b84b24f7a86b6b9b8303cac31ea69a07a9615bb40fa14ce2a0780765f4fda24cd8c4e47c1143bf973f459b78af0a7c1ddb8df7770645e5b2b30734a96f0445c75e532dc5422e8ad09d4b614d93330ada1503dd54b03e6e4147bb4c60a6eaa131bada68c78f7d16f8445e1eab6398cd0aa54d34fb2f948a85)
(br 99
(pk 6 31 0x14b6fcd5235884aaaf701c537ec67dd3f2039ebe946149ef0ea3d3f052e506ec472a82cf7f9a8e611aca4563505b59be6fec9467f15d6631)
(pk 9 30 0x20835bcfa138773667996c7ab8b68acc0eef8c447dceacc36d877cfedfdc615730d059dfa26b6fd2e19e30fecff6d1322bbbf427068deee0dbf5ac450d84cc34a4db9b9447e0363a26cb4791e9bf9b7f04f321814b74540eefa5ddcdb7082cf7af744de705fadf9b7447f01cd8778afa02cdb7e5b2dcfe8ad587e9f0fcfe659739b8770a831e1feff28d2453f656d9466c1fdbf1cefa8f8d1528a5205ab26ecc4e49734105915681ccf3d8d51e1fcf886e95d9f52e5b558e84e2bd86c1aa1b747151374b8c24f4ec4dccb9edb96ca772e7912afa5bf01cfe1fdd74a05ad8b61fc2d6894a7da8516c7f0596a94d6cd3328ca81fdbb56db0c4493657335aa55bf8f194c25d214ee5b42937d8c7a3a4d84996f374a6695655142937d8d1d9ad5358de0b235922d3fba4ee7bd0a4d41ed3615bf3de8520305e6aa99323bf43a6bb74b9952e6a6b273e8a63851ea1fd3747f57ea531b45ce186e57a66e0c167d1391e13cfb1d66a565559f5b6639520a951e9991a5798d9e4f8e96c2416c914b46f3f88b92c3189fa7b2bc7f3244fdf65bed8aeb25b0eaed666aaa21848530f0f557736fea14798c14c9d2e3141454dd058fe1d2b))))
(br 157
(br 134
(pk 8 27 0x18607973ca4e5347e12a349c509ecb9e21bbeb32cba40e13e67698150095f94770f1be3cb3c629a6fdb048a8cd232fdb342413fbead2a8f4d8264cc67c4993f393e59ab758e81e076e8a18e89e2a3341d26e968ba26e7a9cb5468f652ac48ac8f8aa1bf5732da6d33595b8584eb9a662fc065b095ba8c230e9958e5b6dadd3612566f2d73a2a6e82dacfa286de0497e9996f430b3d11769ea315dcf3b96f44ed04e523c4675fd8ca7adeb33e66a3d942ebe82556b2a2e7e3434c7938fb6f0af28c56f7329c16dd3ac740b513f7e53b851f)
(br 106
(pk 8 22 0x2ae2191ea7e36dcf9ba8a90a42cdbc6d766f15df22e516f224de6c939f3a595631e57b6ff349b8986b8ab8c3c8be9db7046f9c610e29c7967c270f3751505b1a57335951f6e01f1f94a46296db6fa107047e075d95edb63b8c1e274acb8779f411d0b43df6c681c575ee79b2d7320cb9041e8abb6dacc5777d2e072715d829bcd8faf79cb34563465a4d8ef33496d19dfdf787471f9f392928b9760651b2a4d62c71d3494acdc65177a144783d37956e3e0eef9bbeaf64a402a1df1b89963bee47bf210528bb967a99d5)
(pk 8 26 0x26c4e9f11f062886ab653ea8aec9f1d27d147e2fdce50d13fb3b523b34dd4a90a56d154dcfa75a7d36cd7381aa3b6127138d39f62704db118b68a1217415430b29eee5dc4df08d941b3b4cf5228bc831e45b9becaf25c5d50cfb655cc6f8a55971defc8873e538838a1655455f43f06b9cb542c76fd91059f5377dddfe905df73abf45443042e3715db291eaf073b107f5565a9b91e24145a7e2b81bb627c68169f48ec6a86b9aac6780f8db87c2d1f2c8e80ca21a2b06c1de75983a19b0d44fc1f8360e53ae283a1f0a7e90c73fee34cd0f8ad1eaa770c6093954ef3edb0916f152dc43374cab706de650fef1575c123e54fbe24a8e83f760f9383a270a5b828cca27b8d2ef6cfb9f931e6063f4f95ebb189c6a88612db070f)))
(br 117
(pk 8 30 0xc70330798d6b4c7f74933edb1ec9642c98fe0986a2fb1f15c3f83e3fc9b3562c74aaad37940fb3529d32e04b6e0e3461ed8e8120f319da868f4da940304c15b4b8c4a10bce739d3041c1d34e4cda1ea8895596364dbe39f166e7018da41b1d964da8b43ffd9383a533eb45e61f11d8596d566b06d2e0a2de55a413fa3d3e41270eb4c23569b4a34fed85bbac94ad1f1a70c76cac71fcb6bdc0e0d874071feac1d0a06e8d665d82ed882b5b99b36c9c7d1de99c73f64073eeec4e310571f3ff8b7b2e701efab313f1aac247d7a7fb52842b21aa169fd36e777)
(br 112
(br 156
(pk 7 20 0x3240d8db8a62c134d55b5e1f209ea8592a36d83f149699eabe79eb847f758f2960337a9d1322bac8bf705affdc55e4b9cb576aa7a6f0a313ad922b2846e150a9d1315acb5edf4b88f5cd912bd97effc973be956a37b25ad563f37df64aefe10d9e3139f54ea0322e71b27dffcf8eeb2bb1f96b9c9fea977fa86e1d3)
(br 154
(pk 8 24 0x1df2814576ec0ab3f265cd4377ee67a55d5cf49cdcade6e91f9066fc49d9dd9265e7b6cdcf582656f814f2a8cf5d5cf4ab363c4aa665784b6cb676ea14dcf55b5e6fa3c2c829324f28532bd1ed7fd905af47bf6941df9f954ecd39f2ab212ea8a0b7da96ccabacc2526776dbaaca3e7c55f2a4dcf5ee7aea9f518b715d2fb05a94ae2d73dfaab65aa49b6d9576a54facc570a665c3ff053595282abf61848eefd5937b2aeea96f9264c134d57a93eab65ff1f)
(br 204
(pk 8 26 0xfb090a6fdd6e5cddc6dc5a2e94ba9dd56554b249f4b73649180462a310cdbdf8d7cf3b0baf31376f5cde60151b9c437a4dddc15c9893edc7a9f713325d5bf7e9d79eae9eabd80c1b748381b599f329dc567483a5df66de19579f8f823ef7ebb7fb9d662b853a5173b355d6ea1923018c4909bcf52ea774acaaa8d5e28d6f1462b2ab5624ee65cf9ea152a5d4e310184baacaab7daf)
(br 90
(pk 6 20 0xc93f29a99c2594c958f3c626dff97335692c5e9cf933283994d4de723578460a12317fc7a94db2180c31b2a77555)
(br 166
(pk 8 24 0x16def55443ff4370bafd653fd9e6f8b7c2a3619773e16d7eeac37ea8e4c7fd5a7ceb271eb12af99dc7e551255291b26b69a2ae95ccd4a3057eac9a562afd2ea745554976ade2cb780c13540e59cd67ddd8de5f965dc7e7db702b7437db82bfd44d4830ba033d715cd4e162aad1bde93edf9ed92abe8b587946f2b9668ce2442d36bd6eefa7d0635f5106ef1e3b933a8dbdfabb3d1fbab0fccaa4314c246b1aa3ee5e78de4be5498d746378975c9)
(pk 9 30 0x1b7f645a22fcdb5b49947cf1ddcf51c4cf42b12b2ead7a9d54fdc7e120733cb4f48b3ea144d550dc62eab2513151932520303883fd16d18d3557a9d7398b5a4db773cf7e45311e4ec9f71324cc3b2f4e2b9927156e6a07519d72489d7e61539ddcaeb4890dcedcdcf562012d7dba587179b66dd99f0a3d7f6c30d9faea9f1bd06dfb9cfcdfb6d3fcf3b3849bed83621a2f221026c885d4e6039cff6775cdd317fe088b736f937739eac94d01b7e59c33279e6fb5e09eb1beac5cceffce795c1354b63c649168dd60118b6ee66b05caba275fef019eac886a77555578abb842459ad7ac853376baab6180413bf2e62c7ee09f95e2bc7e573efaa6e4130fec29b7f3b8ae5b1e5584839142686c7e49cf8460b373372bd4e49850ff4daf55a881f9e4995fff945b1f9ddd241fb34906264f850fc1cf36ce098f7f8ae57853a50ff6b3d58886ca0774b7e4dcc9db3aefd1310624e77a0b8867dffb29d8d3cf17bf5aa64d743254edf86cffe175fb79b14f6e57b84c79b73f04af5285397))))))
(br 97
(br 172
(pk 7 18 0xf1eba495bb06f194b4cdaf37fd31bff49f81f94ab71aefa87aeae3ca240d3a988fcd3627faaeda287c13695e8f1fc36989e82e0d6523dc4483b4620d1db36c145fc537355d4db41698fe3f773b156c4693f04a8826a826cc7e035d9883eaa777d95eff7589cc71e04ed2ca13567f34f8a0ac9ce2d3b671f49d212f453)
(pk 9 28 0x1fe0fc9b7a8caf4b9f5420fadac4abbfebceecafd22a0b1dd1ebe95e630ff436505d2ea1e235e7f4558d1b4c6976feca6786c3f8e8eee2767152c0185073ce08369ba29b2b7f127195388c7123fd46fe748a60f06ebcb6952963b412b0532bd9940c0f65df836eb0fe4e01cce5607b49d5bf508363b4aacdceab368d2e70701ad3fa75c722bd211bd42980c1333cb83fe38ee8daee1f7ffe98c33fb2994fd5612a2e222e957e99e7e8fe0e7d254e1144fc0ede7679efbd133f4fe8f24f0c95e150b4ff28e27699a3c49943fdf7be9b6bdffc12095a8d827eb4dff2e1596bfdbf14c51ff1bd1568b8ad6206c31e8fee318835c25f8060f5eec7068060dff61c78ebe90a6c696c1abdc4d58c98cf19edeb14bebc14cc31fcd2b5b380f2b123d4b829ff9a446c78dfe6df8632dad0a6bb931bcfc7f1bc7ef301bd5814dbdc6242b4bd8a522d37edffa24715c55af33e66110ba4b7fe0914ccf17e91c56b17d0535591512ffcd0c4ebe358d51f03ffe3fa08de1f429fd0ec2962105ddc0d0aea3d2db36e5c97e702d592a5b0fe5dce298edb8761bceceb0f3bbfc0be197bc7ac52e1fe523c4b73044ebb1b5d429c5))
(pk 8 29 0x2cd098ff94ae937583c8a7ea313874b11f09fcc26b49cf09e3c7f58fd81fc9043057b9920d129caa30a6075eeeba206836036f034057671411384f26d783dfe1d69853db07fb66dd1d3c0d4128e290ce2b31054d1dc5ea3798915cf0fb4f1fb96f414dcfe9029ca783c58e5e79948e6ea24c9335d4741e078f83b2a6fbad8d208939fc25220d0fc78c411c3b706823f296a1378d0a9244ace5feb842378d7b74966a2071584bbe99cf07f4f5e3bbf5661da508ce28f5d9a6620d6bdfefb74b1991576283e38e98a682030ebfdfba78021f7a6d)))))))
(br 112
(br 154
(br 111
(pk 8 26 0x9351042a520899bb220d85757aac0e60ccf7f829664e13cf9624fa6e077fa85250591307cf11f3e68bff93e4ef249a3fa9f75232a7d04ae098cdfb7ba9d47aadaf75226a29573e7c823edbaa42d4a071395f5d11ffe5a122d8204cc1a8aa7abab77d96d4a074f95f250fb2521dd4e364625b2c8519e85248c16dc87a9821bf720e65272dd2459b72bcb6270382f3c0b57bf22a1c134e0b36757e4f934fa37838176e5ba7ce7c5eafc6f09cd03944f42dfe429870a24b6f5249a7c26dbe500e92b79990e0bc453029ebc167d538135f92bdf6fd7549552cd74a66098249652bf6555ff8149c75f328b8f78c5eaedfbc47a49f5059f1f)
(br 97
(br 162
(pk 8 24 0x45afcd68f0952f1cdf65aca3fd178e6ca7d5745fa864cd357807e39efc0ba5ee088a17ab915336f9161b9376fdb68f2bc5f07668acff03a0f5e0cdb3fd17c59f27c7a0bf1cd5754f575d4af47c389f0b997fd23a09f47c5f6d96c2544c8a0efd4a5787d3e142fffa0b287c155d619e6a46e463c737ba8f619e53a03b722813373749bff9372773f6c939d256470f917ad07f7f20e536e66a522a1ebab72dc151785df7445f140bb230ed781d6fbf24d6e0a8745efe5cf59a7d4afd2d7fbc9955e6bd17adc571fc227f4ddf2f926dd7f92715bf3d35f0e50d5c07a9196a6dc53)
(pk 9 30 0x1b7fe86e0561c78155f89ead66b13f73b2bce90702e6bdd52849e4277f8179e5f6ff3e457072a5bbbffa529bc162983e172287d33092420bea4dc3e51db03d488bffc253f0e4fb5eb7ca048aba8151c0e085375295dbdd3f9ac345e3f2d5ba13caafc5715be5d43b0cb46b334ee6e3f44cea87a528e8876aebc9c243c5a7033ca3060209915f76e1fad9370a1fcf9dec4dc9372062f05adf296c0ee20abdce1c352b91a7d444e5a3bf2679e793458927bf3b3c927d57b893dfb0651a3a75eea7d4a01121f3343ffe2561d6eaea8e7924f22ff026075287ea47170a2b4f5b9d8de11d422777c14409dd49026f32c4e506e5171ffef372ee35842335bcd6072d9f5c2efb11d331f8442c1126e4eb4b29fb20647205f7473efdd2884fd51366b9f3fb704152dd876532bcf2776bdc51e76eadfb45d0a4cbc1a8e50fbab701d6e54f8f247efaa57ccadfa08fd52db4782644c6f3b7baa147b7f1517c296e3e412563c3e6d839381674b30fcf9528f0897d5735b8546bdb59484d773aaa41377d3e2fcf29d50a2a0bcfd3))
(br 181
(pk 8 31 0x1d4929f1dca96947ecdd48e4fd7e11a94fa4aa3c1cf490b2aba6daf77baa59b8be6f14dbf2bc2568bbd4f1ac172f89ab3c9427e2754961c516b1dbf542b2940835c985e75466fde9b7df123f53f8224e0a3fa47a6b2085eae2760845df70ab89068c4ed795e6f9e9f4be8f50a1c2c3bbbe7b912d97d05d20b2af0e4ed18510f047699d56b377d3e302aee15fa493eb89aedc5f09e7c644ecbe140b4a8702c1029c97fc6be0c99dc19dc2291ca29f5fea495945fa8492c1508d9166a950e3f2bc576f9d4ea77c415c7fb6127fd13cbf5cf1bddca353d054e0eae6bef90eca64968524774f924068bcde3b71b7c9)
(br 188
(pk 8 17 0x13ac30f8d7b7bb9967951a4c9a43a3c4eb7db947c45f0fbb93bc362288a6077fa09a7bfafc6993aac921f1340dc2d770edaf5885cf4fd871dedc834634e8493935707c67a1d6efb44d4b6269c5e579cfafd1e589fcf8d9ca9494beb74a8ed0ec93ca3c9b4739e2734cf4ddd6ea91f82dd4934cdaf51a95054164ee17fb7f6669b840bea794aa0b9e41325bc928f3e9e8770e0bab95741e2dfe68833728d75465bafccf9251f038abc1e2379fa3c8f28d3a1d6e921be75923f20d5700bbea97949ddd74c4950766358c56679df89)
(pk 9 28 0xff0b70a4918969a67f1535d99870487246af6ef96daf5b829edee3bf1494a55b8f8b72a609241566dee9139d666aba0588eefa6750b4f3eb24ab772fc2ba33abfd5d2d6bd56579be5f5b9244ead8fb4c4e929d4337eeff2be940b9235bbd11262bd98136454647d75a67a9d416fcde14c7ef29f00dd7abdd7f917c11d96c41eb5fb780beb9a83864d1db7b7e813e8665bb6b7c34f866fd69e7d4796a0b58de9f271bde441b7eab3587cfc6b496cc6f75a335e4fc3f7cb70f8179289d0429babb8e187e0c92adf24871af929e51e279da128af83e7587a90ed6649e25b93a82c955b227fd1acc918ec14de5bc9d768fc873bad74850aadc2c9d4155968c4be0b110a2affdeea94b324b89ac62b71fbacf95fadaa4939292704053bb7ba8f8b53b46274ed6f1882dd735efd96e1f2dacc0e5f549442b4d2564a7d02771224c49dcb32b967b67f8fa7c7e51946175747)))))
(br 152
(br 162
(pk 8 21 0x129f95865bb7286f25357e72a54f22b4154dcdbc3a24ab2a86d4ae95efde2b756d9a90cca4e50d5fb35fcb06eb2dd23dc250e268bdaf43a666fd6dda36edcd594259134a5ec21d149a3ecc656b5746b431745b0b6b3910a999adc182e04cdd75d32dcaf45e873d66a2ab28f69be9a6b7452df2a8dd4d5e6b35f1ac0bc597012dd2d95edfde6cdbf21ae2cb8a227c34bc33e522a8b17994b613eff666fedb2192f541c071a5bf49c544d0e2b656dc101b3342c997cd9daf4a969bf6a14de60275f829c5e416922b7eb6439aa2b85af2faecb4d72eb316d5e0725421c12d1acb97c154322fb3dbfb)
(br 165
(pk 7 21 0x247d6e9f55697b574815f4e8ee5fd914b769435b8f24c9c7e971be085d3be97e116e8a7ca14f836ab479bef1257b830ec29da4bcbe0aee05a38ee172cfa8b9cf95c6f24c282f3b9431f3)
(br 161
(pk 8 24 0xdff637f0b02b1e419b95e2b0b05d42ea4e9dcc96f53a85d493aa4aa8dd4eeab75c782e1dabc29c523df6cf22917a57ecf2dfa9c0267d120bed143f7a643d5c20123e552f2bf29975ec90b4375cc2353b5e76907ac8f9720d54cd42679072848530ba57b51d7f69529a75d750dc24098c976bac545e1dbac566b2e75df93aedc6dca910b7f57486134437584d132ebc978f9f11f4e35c923edd869bd98b49ba5cfcfbe1550ba693877e14d2f25e3d666ad78495f0e7da89da8f7592b96863b9a9668faa91c6a87ef825d22b4eb45e5c6acf2e794cb6e22c385c14f5e25e2f507)
(br 168
(pk 9 24 0x89baa283bb722b1476a2a0c3bb9876d462db049bd141b6de491e7dea751bf2477d61db2d1ae8c989850fd1e3b97166ba3b45eea6a89a8b0c2e9e6541dd74151782c2ed7e6d8fd957e42ebad44afcb24e86e21a8b6e4e7c956d8fc2e8ae695510d44885179ba8aa3dbf874de47018ad3aeb479bcf4d6eaa736d9a2b53bae2f4b88a4e9710c245d616752fcaeb751374915d28f8733cea27b2aa0e24d0edfd53b9a457590cf8f0ba772214bdb2252de614b38649f49d28f9b84fd9872466b519e9a9f87e8987e7623999e8f519a836aee52bf3cd1f0e21a76543bb7dcc296de659dc9057dfd11d60b5cd150cdbc3be17a68dd8f15a9cc3874dc43db1bc27eac8906c32563c4330c7f3a6fc2ea261cdc974ddd60d9d68a733261d653e4f9349d21ed94275c94e9f557519e6ba4ed526e9cfa43b5a3aed86755cf25a0dbcc2eba44e9bbbc5fb)
(pk 9 28 0x5301b2adc16aaa37eefb51fb03a9d0eb757eb31e72aa89cb98ef443db494d5f957eeb4bc4315f8d2ed7727578f3467ded815e83b9a9d6ebf29577cd018fc1e689edd2aafb4bc29b3596cb5f3e054bdb614c1687355bb357393015332562adcfad7dccdd03a2a0b5943aace99135a9d736180d652a6a0745416aafb49ad9916daba9513d1c2fcf8cd0a110ed4b3aebf2dc1729ef37c7db56b329388b3ebe03b74cb1514b91ee60575bb5df3e83bb9bbe1687c90f2166a6ea2876d6aeb28af9502f4adc29cb92ad7f532245edd6bd5fcfb24be1df08acfa058a6aae93897dcc1c4d3344e232e6df3277e1e429ec3ba727fa464b22764912d96a7c0ed794d3b55fb7eaa29973fd22ae6d6ea22f3784ebe6aa182ea78a3db365409fecec2c656ec39d32e451eede3c932d8535bbed9337)))))
(br 156
(br 172
(pk 8 26 0x12a4ac7a26766bcfd047b5ccfb0ad31597cd5916d948835db359ed2255ddc6fc94e71317d3a93513d7fabf71b98d40c5723c76b136d5e4eaf9031791ef23b82640d745f3547f3c6fd924db6a317ec9ea37bd93246ea816055a2eaaabb4f5081345e2fc358fef9ef060ed5e4ec781ca889b56e5a2e2b80c2bd1aa82857d4a10d8bf60c0aa752abf0130782009b4ca8a32a93db01ae6ab414b809af415c88073b0ed5e7a9d499b70513522c89fc5372aa4ed5cf5af166af2b804861171f0fb9564993738f306f4d57543508863f1ac7cd5336477f)
(br 181
(pk 8 31 0x2b6a8be09a6a4753f31ee1528299105ba9a6d959846b99ab727d81ebf3b1f86e47f0407b20b3b2d479a8cd56d783b8f577ac837e435fbf0b943aa3d420a6ec175a4c234a9215ccedaf10cb76c2e71e763ef10d4adb6bd9477b300ba9aabffdc0b7d88691d95a2e6aa5ff37c6a8f5f329bc14be2b3cbacf67d8172ae66a6f8f7c45cc7e7652cd695575af1ee263285a180eeb64475858f1aff9c5ac7b4aabaeaaf4b9fe1c1b5a8dbf296a13b7eeb12d44c43db652bf8f1238396c5e479aa26769a68866fbf7ae837edd0e4df64981c28772f25)
(br 82
(pk 7 20 0x1b3f383b7e3501dd74ecd266e46635a3d73eb1dcf6367a26913554698241b101c078ac949982e5c6fe16c3575a6b9d0c0b05abbfa966b3d4abf476afc7905f537384ad4e5cf5eeaa54b906a525fb173dfcd7d54dc64858092e7e6ac31f)
(br 104
(pk 7 15 0xfb478f504e7b263dd6152f6296c9b991fa6385762683a3e4a4b9ea9dd6cae2fb20c79c3a75de12d529ab2a0bfc2e9ebec15c1326e447d8569a4a036520c06ec82b253a199a935ff27253d575178ae9cdd682d3713fc0d92eb3701cf4e7f09e526827e0ec1d2691cd55ddb)
(br 91
(pk 7 22 0x37e9bfd8f6072bcbe971bd46a3a74ee14e20a5737f523f4bb0dbf7ea91ca9b82d5d0395202ea93410f6c38f3f7e23f1f32b7e05934aa3d17f5966cc3f61aaeb17559d592ae373029e57310d2e0da2f2d5580543ff)
(pk 9 26 0x1bdaf7f9665c0bdb1beed56e79a9cf074b9af99aae5485a4d04d7c7b8802c30b641f3795ca97fd59570faad041573fb0d6deb9bfc92d5e741f2cc97a9cf24b2ad3db977ca56f49804b1eb44eadb25e772403d1a66fd35816081674d4a5ae64cf4ca97d64bac4d673b80b4cd04d4f79234e96acea13b8f679378b385aa590e5d05d6775354e8b3e427bd477d68b8bf007247d2bbbeab899ace314ed5051674ee9ea13c9df11cd32c85167ff24b54f36603994de0bd4b5ee7923353ca74fc5787c01073525ff70a317785fba9dc5d6077d8a1cbbec0e09b22afd66a157728b2d60b8f2bb263bdccaec17f9fe41dfa3e54a1a081cb11f54a8acdfe91cb205dbcecf78f2950395c918c4d406ea21b24ef8637baf7d9092320da79aa8c43b11bf255751c19dcf772ba0205d595747a7315d45c5d6ea0b49a0ad2c6a95d2ce9a88aef223f4eccca8f73c1c6b73017f6b30ce3da9cd4beafc0ecaa9495d61f51d489dd91414985057756f189d68d9251701a8e517710f0d4b01ce20a97fb10a9237e87cd26f9a942be3da8ec901dc3667e1b))))))
(br 162
(br 97
(br 134
(pk 6 12 0x3a7545acd393167ff17e7c5f479ec937a4980d3a5a03b7c527e1ea51e791af9c061f6fd15552e5fb70c5b91dd54f33d3b57)
(br 199
(pk 8 21 0x3ba367273511b3efc2128b364ca51f2a65dbcca33996470df966e37fe9261f7eceb9e4981080a83739ef21476ae8acd695452bcbed7aed4316f4cdfdb8aec1a31dfe7cf9a654b5a0adcbe3f625887d4586559503a7445c8b3eff25e6e79bdc9cc84c177aa269409444aab9eab8d9c3ea2d3cd23072f3a47bcad3be54d89ad54b4cf3d7d2dcd61f21e0b0caf3c80987d5d930ec56b39f02f147945e8b1520b7fca1a42f1eabb9)
(pk 8 24 0x4e6b1db6fcd2fd4bc36b30ce9b9b9e71bd6715e73e54e60258bd12b46746d86d62b375311ea2ad1954304cd2b36da3d5d723933fd37bdc58efcb544835d1837b757686516fc1cae8f8915eaeadde42d9e56ea18a1f0219b82a086f057582a1adc696b4e891dc59dbd421737eb1a239d0449170281b7f0d6060ab75984a86a29d05cdef4b732c06a50f9ad6b0e5ec0b88bfe52d0546c8abaa13d7ee58d166b29947cb74cd2abf3bf83effabc7301cf8afc25df050f8427a01cdd3a9337e937916ccd9f0fa4722f9b9e5a7621bd4424ef724a8256d0efb01bfcf27b524fefe451bd6d7e5335a05c170e1b8f216bd8f6fcd660cd231209dd02f7d3e051f6e461c99438f1dd4b039273e3b8f943bf37def42e1a685464ebd4f87db91357)))
(br 111
(pk 9 23 0xcd0863e79896fd3e578dd0861b3b2f280ddcff610ecc6eb244e47457b9c8c4995fe35a4473d973e1f253c29bee4794cff693fde48a6a0abdcca2465c3a3cf26982b264e8435a01739ddd544f2125b111d211bcd7f7a952e37f7cedbcf79f4a58f797de94a7491b514b1de532cdd494a49e80e6239dd09b9e0cefb974042f23cb79673f7ff599dd3f527527f9889093f27471ecdf950de149221a6e7bd239aa5c4b98d49fbcf029aad12ea90da6ef4977de68832a65cd79c10f7e10e53daf8a88aad8139d1449313cedf9cef53e57e521c0df3a3c3e59d3ffe4ea864a7adc5b723c9b9e5e677d526f22ee517a952ffb9dca125dac7d74ae9f47c1f528ed134dc281fae9f726f41f654ab9cf29088996dce250e609791bcf4d2790267d0d80479f31eb94923df884d6b9cdfbcbf79e439ce876378c4ee5be6c87ac1)
(br 104
(pk 8 22 0x3346ce0ebdc459303a8e4e94d14c9af3574dfa0a4d5d12414bdb7f1f7af75d96b35f6f337ecdaeb9ec35b004df89a5196cd49bf7415ee7957586d78cbbf2217996b9eb71e49d98873dfcbc14c7b2f2481d6697b4147b37fc2d8bdbbfb62dd3769a04efc1d66db575fb96edf2cf5e067fdc12b3ca6ff34df5b0df5b4dcf2831e01c277f4a007276d866cebb4eaf759dfba66b322cdd470ae3d9a79ff311d932f2884f99e52979d76d6651269e436757a0a69ba0b354afe595e6fd55cf55d47accf2c37795106798d69d72359c418955cf66e0262e96df6d626b280cb55d55cf429bcc9bb07332dfd3482a0a629b2f99df92bf0096a5e8a0dff986f33ce5e7a0daba3d9e654135af9e2db841b823eaba3db2c78790961b569aaee15ba281cf77e2ce134797)
(br 181
(pk 9 32 0x1953fc1a67654996cafda9e6854a05ffc48429af1102e23894c39927d46faceef8dffa6d86ca4772b31d5aa2f50845f46b2fc0a73af56e2dcbee0c0e0aeb3ab352a1bc38db35b78ec7b0577d6746284df575139354f6455706d6edc9f64736cdb55e1cdb96fe08072567c5322f8f13a5ba2ffe254538a48bc6700b57c8a55af5cf28099bd17cbcff59ae684ca3867fb782ed9faabdb9453a91d6e3948a6534af575951e14d6f9792f5a4ecdc9fe7d7e39e9bed8b6ae797582ee14bc34f8b9ebc9bbbb5846a52757c7bd2924c293b2f2bd9de04b391f663bfe8950bb7c6f4ff51be09fe14cb44309655746b4bc11e7dc20a931be086ca1bbe4ff5052fcb351037574ebd0ef061dda4dcd7cbc83d4f429b7e5f7072e3725f37d475f9571e68fbe77d662259c5e03508a19f37d2f6f3be6f5097dda1bd2137c2235acd7d2f1ef8735171ddb697d4f254df2fcb829ad7444de8c9b8348e9703890c159883dcf5105bcdfbc85c9)
(br 188
(pk 8 30 0x2dfec010131ebfd4453053120a8251adad007347c2f60a6cb0045d3ec0362008383804b6a180cb3b7248dfaa37d992260c4318ac54707c4e181214c7f24f21e89fe4ab82505fca842f6fb0182e1746fce67fbd053afc6fb19d2ce243476e41b3cc9957529bd73018b73ac349a84f2339bf92e1b4af3c1f2d73d2a795783ea34a8533cbf903b0d3749b845a931209c937cabace9d8f23ecc9f6bcb76f01a553a14cf50e62d0dcbca34fb5ea452a59c25049714d908a2bef7daccfa872d3da554fea1be252f6bdcf3c9eaafbf)
(pk 8 37 0x384b33b81b0dfdf4bc062187d26e7a840bb5cf9292d27e74620873e49ea5f69a4cffbb6c298215082b25139f4e9d52f742aa32fa1cddf16edee784d77af69b8776f352fbbe175373b42e112d6854419f4ea8cbeb73b96b0c0e64913aacd929ba750e65ffd2546248c4d2d3cb0d4a9b853c385a69aced297aacdbdfa5a4990dcf59c6b0373f4732481772d2ceea9be2394afa4bb5e770fb11caf158860a1df5e0d87c29cf9bfa9689376fdd60a8e7d52c9d7eea31deccb414f62396751dbf51abfd93e1f3ba55e5297a3ca6b7e82e78057bb0d3727c865a97f31af4381d26827529786a579a5e6fde56637d5c43623966c96440e9755c56a2379e55734a8b8305d3ae15281d2e41d743e578535cc0dc3cfa8e7d3fd7fec1328e77755281456e164b5e61a96bddbcf282dd16e776f7a4789))))))
(br 166
(br 111
(pk 7 27 0x6f96c1b5adcba9befd5da5eb259d3c52cbbe9abeea51e0f7520b265482e1b8a591f2e4850206c28a63ab7cf8efc1772c9ab2357164537ef493e054ce8652f9e1436f16d6b9e299f553c2ff4f454b38cd3514ddddf2bd2f1bc2acaeedc092d08a05645377c1577c23f5ab29a0a8e6175d54a6f4fff814999eddf2676e7d3b952eff3ca9fd75046624bb4f53816949dcfa29acbd)
(br 97
(pk 8 29 0x162d78975f4080c534e9bc3391ee93d92fc2bf226cbba4243337515652d9839a0aa91644972b17ed3c37d7dace9d786749d4814f8829ebd0ddc20fc2e5f4ce0351522c896c0f5267d294a0cfd55e006b3cba910cd4a0733ca5a3dfefb25f8c102e35ea515a47fffb25c56160a6bec4734f7a277fcbefa454492e5f829bbdb85585edcbe2fcb177548d67b17e8cb7a27a9de789314caf2fa5d6eff9f1df5f1adbd52548ce0a73eb7d32941637e553807d2ab8a93dc9b5ee25f5ba7cee8f4e85)
(pk 9 28 0xab37dbc6f02e51673532c78a657adc6f31315b9be99b4f3eb85af7060a6b8a9957c179d2ac2742da6a76bc1335b79f9e53df1562586ee37dd86f47adde66b5d8597ceeb40b0997883649be18a3c2b35e495e16fd3b99e65efaec2b5f1ee8ca35bb0cee3fa3847e6b24c9b1caf320d7e50e5f9e17c152e7724b88369f77c7b14d6ef45b64ba59142977c22fd359f4a5867669bed34bb5e5f35a914a1652c149836ef9e8d73e7d54b8b4c0b19ccabfd46f0fc0840dd75bdbf9b389bfb94aeb8a5433287ede7ae7fe89f4b89a65e7fee518a4f5434424371223793f5f82dd637adf34cd1fa963ae4a8d3aa3ace6913543678dedfea4750d9e945c42a48cb3a4c75b7c3750dfa26aa52f8605f48cb732913baef816d6312953f4e37db8b7a503b5e8f10f92218cb94fd4be29fd94a9f759ba9741668a1be8ad4a97653b747abf06213babf6f51c43110c10baca3b96a8d043651a8f2ff61670b353d32cf8de1762397d4729df40297f08dfd4a201654bce7cbb0cb6cdc9ff)))
(br 168
(br 182
(pk 8 24 0x1e48bca44d5e60a8261ce197193150e3322e52c654e1679e4926aa15cd8374aefdb604d2e7774a26a5fdc3b0921b047fdccf768e103715679e6f094981bdf80c77eabef1a4956fce7a4f9db6692d44c9a70b7e93fddd26fca5b7437e1b41b85e45526f9905564166ff9da2e19910bf774abf6da5628f2fdccb2d34bcc21036db73ace1fd965cf1343f2fdd0557b9a7bf7d8dfc570bc95d89ba479f4d61c52017e7a29e110786e462cc090677124537b827cce77a4ba96951dbfb82174cdc0d64d8bf29aa1ba6e6ebcdb61d8dccdde65bfbac8901317ab9ec97defc0db6f0d5f9674d6c3b164ec57c21dc55cc9761a499e4a8cd37ff2c8761b37f7bb84d4418cc6213d29665bcdcf071960bfb17986d9282a89ba4b33a20de4b12fbd65fbd59f)
(br 206
(br 192
(pk 5 17 0x75dee3f2bbd7bf32cb40219b282486592dd89ddd22bbed5f89aff)
(pk 9 27 0xd45705693fb8a5a61f51671220ce260104252d2bb64adee45219d859c33b3f09adb19cfb1fb2a27bf3856448a9a38b32e7561ca9b6ea59df6337109231bf2457f460a9b959e12290ce7a39dd54ec1c8a7148436cae31957230188b2a77b161a747f655f843c53b09972290d956c7d9d92bc2049aafc9da5526a92a90d5fb2ad92aa59f791fdc1dd1bf8a89cbdba4a596869b16bac1b81cc8fd986033f22b4728414930bbbe6aa94bf09d590bb9df583b4ae6827ad2e6456ceb1992a0e4b95c93afd62706fb03a5ce2b6d30554b4df309a2c64e8e2e96215fc9dee4845a43619d6a382d640224a39f9d89361a5dfe769d20c9a777a452cfda5c8b92649bd4b548c5fa451340c5918fdbd115ace78fc023129603b3bf2f764bde4e8c57bac94b094bd524ccaa5d1c2a892d33fd34cb6db0ca5b841735018fcd6e75936e8f8150d50f26fb4ebfdcf649be66591fb0dcf2d7d9ea8a5fa48aef6e7eea7e59493877f25a9774a8ef320c7eb79ef2dac8242d524e9102e8760c2db2890094b708ad866b5195eec8b7489276e01b06e94bd49662f03926572cf3ca44fc0a6f2cd4b21623a733de52f6cee7b))
(br 192
(pk 5 12 0x9899e4f359fb1e424fc8b9203f3efdd6bf2afdfe9f)
(br 178
(pk 7 22 0x72320cebbf7eba5cf09db3557ea3ba47ba20112466f59d826013c96fdfad20cfccf404c022b9ba5b4a85d73dd26935013fb0d8dbeb6fc027e0273e348dcac89cd5100fa686fc662bb9eafc02766a9f25525f79108bd2b45d4f5e6f4d749d8fd3e1da7f34cd97ae8ae805869f3f03274ee094f9ed9558999af31a6c5219c28a5df09144d337d8c4204cee9dff)
(br 157
(pk 6 17 0xb13b1173c9217580d47093b026a3089ad47019e5cfdc82569fa4322a7e75a961fe51073e77)
(pk 9 32 0x385d67a2af59552f6ca67f3026f70ae67699e6a246785965265a0b80c8373cf443552acbb0d6c815cc132baa581204ebb94ec5be54bdb250dd2b3e551743b076df894be52bb3edb0260b28ef4fc438cc0358cfb288bcee2a7f6d2efe4f206cfc8bd24e95d57ef4d9f69036b457737224cc7f97ac3f66c4c5ab16195c66f5854edd16452ffba2739952c30a7849d9db4ef0915511f7a5517a5d2f6081648cc91b34e7a32d3b08927d35910ae7e0fcc4c6b97bdb42679e79b670aae5a3ef44d06085cf7ee253c674554f2aeb7493117aadc4d0fe7f6d1309b945a3bc892ac34babab1709b926d92c6a897bdb7564517aab756718619f09667cebc8a26cb470f2c31356259e7a8c99217a248c3e13849aea766aeb644b513ff22892285d4178a761f94ba8e599fdb27c8b9e4db5a03256c594091033f0fde9d79104c7536fadfb829f5d2e9b9139f398b6d27a48457042c3219c8c5d0661aedb9d09f5969e5621744d19ceb61a5c430bac886715fcc136c92301aa9e462517a084e7ac8ae1b2d8632aeb51833b9ed2062766b51acf3cb945943b8986751b2410d883bb248cf7b351318845460d8b347af6c973c8213f28f98b17a3d3f73bccb3a8b6fa88bd487bffb))))))
(pk 9 34 0x5b94f15c203498ac972fcd61ecbd082992e77546fefa3c5bcbc2951c0bf0637a5c94a4d02037eb02ad1711750848fd3aa3a3c0ed4578fdfe8fcad697b2a2f33c76c841b32bc96356653c891df14ccfd1701845e4c0a5f8f7f3cbe17def37b45c063177c17fd1f8778a4ee51f93a298ef4f0573a15bdf331bc6b4bc15dc176423b7a4a9be5f17e8528f2963ba101bff6dac4f2e7d99627937b6ca6bbea3b90f6cd451788eefd73ca394dbeb274bf49af710c247f5fdcc358a6f77dd6afcefb7ca58c52e5ccecff2facc7e53443a517349e237d13297ed793b4e7fd1c168cfb52a2a14881c8594cd8a66c37559245431d87614818bc099455f816293a833c8d595ddfaab2acdf669dd6f32a2adcdf4cf89c51444777e8ca6f7adc11ccf4cc76d4098fd4659c8a22a12964cf8946a7af8cb17a268f668edc4ee8a5fdcced1be5c2ffbf9253b24eeefa8cd7d50eb21bc5343750ced0159177538fd274250c3a5448c873b0ed0ecb425088b72057bc06491e6ac50836f15b9efd24e8b2150b3c517a0b0a4d664248c145f95492f799fc18b276a1668fd268f1dde991ca172c82d199417a39fa433d876e16bca9ebeb75381dc182e577a828af55d7e5cde9b1e87d3)))))))
(br 106
(br 116
(pk 8 28 0x7a3d3698f920a77cd417cdc46b1ecbd7c4ecf97e4f9aaa415cb77cf6ccdd094c94df513491b151244e6977dd20b97cc9b9c51240676498064ec56b2fabaa3ea0f858d324e49935fbfc978faaeaf6439f5ea8b9624b8cfdb88337222f52364aaea261d50a8d5ed571d83cd28731ae4adc36f2dac6bc77482e085ba4feb7de0daadb923422484497a5f3bfc47692a8de4455ada60ad7a1cf26905a5e5757d671611b3e952da843a826d696bc1b6e58eab37c76e5b292fb35151924b392f43bd7175a73ccb65f44dfe0b65518fd1b64a8a7aa32ce22e6f894f50898d2d87d137fafb882dac76275a20d15994eb4b37a7b)
(br 113
(pk 9 26 0xd236ae6c687c4e6ea2afb7bd157c762bf8a1f71996fb1b6a78d31634b3d0469aa032ba8af3296ff5186d1f48e6e87f0afb0ea0f7c4528abdc1634c6274bb1dad56711d375a85cd1435a4394062bf883d2f3eab63b55549738d2fd554585aa4fb20b58927fdf9523df94a46096f54f42aee229fea780ca9414543f7c5f37c8151df061be7f51732cc76520da99515652bdc6d555cd0e58b29febd8f7aa4d684a928cc472ced552bdf729cd02468d4d378cb62fb7d57229bfe65111019578b121a1df98edfacccb5098e772db2c10a1435bee47f82a8bc790aa10fef3c731e097b8f96e3c7db1d2f6d43ef334d37d264a0525c148a81b691d4a96cc7b335e2630374c69f15f650da3884d9b4a7c36e53974a5dcc3686def8d6d524699267cc60b0d26d8fa154f13fc49287554ba8628b61fdf86d3bf3f8d11ebf2524b532f)
(br 114
(pk 8 26 0x25e7f82f04928715f5db723e863ed492fe6b99ac638eaed532f3bbd0dabb58aa5a6835ec0b8423f5dfff3f92f4169038ff3fa5ef712b053a0a633cd126e899e947ecf26ce085765789a1dc743d628b5ccf624bcc0e591dab06bd336af93a4ba2ec9538eb125d1e7b23cd5acb3c4693558af9fe9241cd2cd58fe3e3d16429ed6457235ea8417fb698757341353729270aa46ab21ef70f7147d9ee8916066b21d04fbb33a0fa8a7b4d44d314c766536b7134f8c46962ee1707f2259dc9911acbd24da12966bfd3a1d411f9766d5ccbef545b9792a80764ff3e1ea2d3a3f8e8da07c10faad4d)
(br 101
(pk 0 0 0x0)
(br 162
(pk 9 28 0x1c6723dca85a641df7942150f646b972c8293b2151aecd4f792324d02a324677e2d9a1675b12975df3af73f4f36ee32dc2bbe5bbde3baee3ede5d2c469e3e1538564cb7453d8e1505f35befc3d77ca70a8423bb510560905a69e7917e8f38e6fa4e1ce59bf2cfc6513fbbeea71bd1d34a8540547d50b0634bbd937ee153ba1e5e58a5eab8773d2ba05fa085e5b67ec5e424370fbe5348ba948efcb3df3975ce93dc957409bffd5eedb45baaccb17a6fee9a32949841bcd74df839bf979d5cbb255d26c7f337fcecb2040ecf5147f75830f64b1d79234bc72d9eff4297063ba3daa4ee8348903ce6aa2e31db7520abb6fcee7a48d2f20b573d7baa79ac51641e32ac789abdc7f0925f94abb955d4657b6b53406093ccf2e0d2e2536e3ce44dcd94596545d399652e109bf27165cb7d71aae48d626921f29a8539abb2645916c89aa26ae6596b51bf5684bc3b836426f945daf1ddaa0b894b57510ed7d57535815987b933aee4f3e152aba9ef7c4d5cc7797a66a335a4857513b5cb3bf16bb71a8c92af68d)
(br 187
(pk 1 0 0x7)
(br 93
(pk 2 1 0x6b09)
(br 73
(pk 5 11 0x457125c570bc78f697510a8175289fd52b991fa649)
(br 111
(pk 9 32 0x1dcca01fed265e5ac686bf705c19059e3d3f9be0ff0a893d477e583b2d7dc3a2a9d2f4cceee591fafb220c38877bc76ea8a7d9799efd5972cd4b2a2e99f12dceb0e7bc7bf8b96494ccee24b5dc8dcf117e8b271960a28fe7922dbb9cb7f31df45c3e4397e81138516251779aa7c294cd7ba2c7af781e2463a21bd90a76a2829cbdfb0e7ea9a1c70f0a7a8f2cf1df963edfe419673b43ed28a276a0ff0f5ec7721482ee76cebc2a396eeea933e2bd902aa45ce6fbdea6648e094b1fd4edfa5f522dd3f0efd7568b8775ddcb3f5f55720d4e42145dea473cceedf78e9a86e128a7d2ae26f9c38452684d88e97b02aa85474d252f4df7bccb6421ef8721f2137d8f02051ef77dc99e0460b21a93735ec54aaef797e3b9dd02b72ca43b2d4e798b125c4df439b73fa3d7199fcb22c3baeefd02f216d8efc2ae5f7c039f41e5a43c5aba8b05bef54f02dbb96f30425789cee548f90f3e2bde81788bfb22a61dc2a277066796d3ee2b722ec8abc3bd53953cb38bbcccf66344ff2ceea29c2a7f397422af65ac7710805502774bdfa48cf215ebb138fe52e7dcb2af65e8775be72d961ecfacf99cba9e397c5f43cbd7396a4d57c847d43858f52454f9f6a214cfbdea9a1)
(pk 5 16 0x6e562908906744574266591fa76566bdc0f01f65a71e4e5109755eeb387029fd90923))))))))))
(br 103
(br 122
(br 113
(pk 7 20 0x1578938d6e6b72fcf93ede1a93838491ee3d3374eb8a84e8fcaf746512aa05691f288da0a7e2e60aca36f18a653f75b928d30d3aabf36e7d4d22d5c63c558b483c409ffd84e4d029bcd7153c8ebe65baa551b47cdb74e9e69e0aaaeac7cb04ef9442be7dc4247f66a388352db6ef808ed6a18aead4ea126d49)
(pk 9 35 0x1d6d35987b6347079ab2b8c92698904e38279c49051b6a968d67bb76eba7e957b34d45f91db7358ae0d44c43abd9a899a8795421074df76713694e87068765e5f9f1ee340aef524d565766f63a5ec627d57ccc6c752ade3c7d8da8a0b97d13354798e7cd6075b6523c480ec6a7d94e5a4e9893ce5bfab9847877ce7cab898237dc4d58e5f699acb49cb73ec1d249570ea42871eea906b34bcaa24b5b72de289a6b0697e7c95ab0d33e149f630f36bd9afe4be4e6b4be555636a2f20c1a6324c78d37327f4d9438d544cd6d307b4c173966978d2f7892d63bc8ab3e1249ea0d43d2f0575d537a089c6f0d2d63b2ac42547558f9d279bcb34e9b11e4481be72da2acc3ee3379f9d63f73b4f5cc332344e8f559240d8951db34daf27da893763d9f4be8701e282b2259abdaaa5ec7b71ad6c795a248f86a924d5cc07898215f9c4520e7d05476c5a4e638b795cefd7537acaa9e5144f1f25))
(br 117
(br 113
(pk 7 25 0x12c7157e27ef3029b47e8b0ee42742a8f2353e0f39758e77e2f69c102b48d5e46a4197cd224f3d4f1daa12fc0a9fe904824daa2e54f8a9e649657bc7bd03548b61cbcaa7f016dd3324a54d6057bdc52fb3)
(pk 9 24 0x5aa2556555af290f8fcab57bf2296dd02c549f36a88ae136c4aa0ab3f322c3b87b2106d6ba0ff94dd455bef48e2b350f89d7c6a7be1b944b51e5f00a9efe59574604c5892d44fce4116bd6426a8159a134f2f96e7d3c15640f5a1233f99d66c472345f03d67cb005673e2436d0dfe20cf916e21135fedc8aeb32de5fd8eb0782968da7f53c9dbb3dd4fa0bfcaf7d875ef2770ca2d359946a7933b48776c9243a7f27e5e37224a9e7f3debb43b0dff8e0ae2741639a429a8d5240f3d87f738ee923411d594bea8136772bfc763d87492cd336aa9c8d717af207a5cb7ca35aae72ee84f3071ce1bc70d6e7e5d985a1ef255c74d7bc0f952efbe07fab89aa2b5eeb281c28ca1e76bcc56a147a1c0e954bbbe79358239f0c5b45ee8e9a84d62bb34ad84d5dcbc7906d1a2d38350e5619e57607557a3d9f02ed537481c730e6e349e76f663d528f93ef36b07cb66ab71e7cc2db75f699b45f1fe8c693c95760d8e4d03d3751639e79d2f1325))
(br 114
(pk 8 23 0x4bc3bce7cb27e038ff861eedc9f9799e43ca87b0f7169ae677de679826aea1307aac10e9e7ce4bc1e6d3592f27c3b085152ff99fe5fbb3587b0f076c96b0c9f3dd8a5f3fb4dce1267d2f3686f8b730347f591bfcc3de1c1fd1f72f0a1b7e19179255f914c67f9f0af0984e9fc137c3b2ed3f748b6e053688a575f3ade715097f99a51ee33e0db1dd755cf9207bf3596f738da3fab27deb9d8e6798d7369add626a5bfa5f3f4daefbfc9f3f9fed6599d1f9439344fd4f92509b8ddf06d0dcbd625be492ff302a0badba24b5e6b546f3daac7c4927dcb1f03f65e6a2de078e94add2c6a8926ecb8971f3d7bad6e72ba2c65cc6a14382cf9b4a203a5fccae2947c36cfff836ddcbc53)
(br 104
(pk 6 27 0x510777dd44829ed33d15df6550f57b01f0c14d6c941089fcdd64bbcbfcf371a889a277f98eec8f5f3ce732ed923a03d58d7b6b23f)
(br 111
(pk 9 31 0x15e1d0049dd624c798c3bb1331ba796e299831a43608d13cc2103c4cfaed8e0387d944aff8da1133cfd0d3d1edd9421b286667e8f83e150224b1cf89281132f25eb4099f454b5f6ff8248e72e86c87db3d37654a8cf650f28b9ef64a477eabf7143dbb833d37c4e284cf08cbef0a99a1d2a1d1f7b25fe65abf2bd9abb15c1a82db659f2487cfe7d90292593d248e93e6a3e59825bd41fde48a4bf9a7d9544ca7fb732e44ab969e52125f4255cbbb72ede4cb1ecf9d807f9891dd77d8e3fc12df6cea825b64b24e6fc9413ad3c95eab4cd8eb32aedc7999cc7956d8343d0dcbc32dbe0455e446fb777db6cfca57211e5c79671fd593da26c71ea132d94fe05a1b830df6e65c294b80ed43a76967f67abb2de1dfaea952843c7eb24f2eaefa3d255eced45706679a9d9456c1fedc1d14c7741b31b834cc6fa1752dcedfa76924496a24e52dca752e2cf81569d6c8a2b60f7d96e0edb4bc944fbd270130ffe61fc570f01c26ba40cdc12ebb6099280e3f86cc72739f8f3a836c87f5b04a77dbadc18ecc68a274b8775df496f96e7060ec17adb2d249efdd)
(pk 9 27 0x228368ffb90d2286b7f0a61132cae8b71a7355df6909bca2c910feba68531b58deb23c48373e6ea2a00e5618ef90649356dbaa6712c7374577d8793a9fe2bed57618da484148be74412093fb7b2997250297c7cc333c77c45696f1bcfe0132c8abe20523ea45db6b1c6d7e69ce7cfc4f814db1e3550867e9b6e7c1e0dbfc99faa48b98fe7da6c7494ae1b47463b5753e8360a812f8f98e69a429efbf73de4935d3c5cd7cca3eea754916c74d788810db1c4db397824cfae65b49414a5a3c7f799e4dffb28449f5d43f8680b155f1ac053583df34b29a840f08e8f0281be67f15d27d1701eccb607f0b04933e242349fbc8c7828f1bf6cb78d1bc140a6a7624496f9d6be1ae6926e631a8a5cbe836e20a5f0de6b997d2a2b9ac4eb33cc9628922b8fd2e6e81af3c397858cfc13cbadd41eb31aa4a3c0549414e95a626f7d7350acc48df2f2843f3fa3dac1fd8abf4dd2e0f1389a952d8532cf0cf297a3caf97dd))))))
(br 117
(br 162
(pk 8 26 0x7ba35c12c9530ec93ea14b4cf7886f745f43b967a0a5b269248159a18a814565f439043dee81c5fa38a7a5c4a9243e2b1ed5315a51cbbdf007b37a4684d0a6b33d42ef8c590b24bf3bf469f3501c930f1cb35cdc14d52f4263bf9c897e67ca15b26fdf31c7f1f07f1fa51420e5b0fc78d5665a0ac8a55052e8fa309b2fca372c78b20c43f33211df94f5345b65a247a0cdbe15183e39923e38c1ad3bea2c724c9f3952d30ea53c9ef4ea05433b52e409ec97956421170a7d1e50a947b7ae59e6e744c7f08cab99f42dcadc93c90a1f2ddf4a14926740b5aa2dcd63c69d92cd094b248786947b2bccd4b43e0a97defdc5b9793769ac72dd332d9c8ebf655194b0bf1ec8f7c8b3535c12dc56f452ea42dc147851f0b66b27ce6d)
(br 155
(pk 8 21 0x1cfdc0e3e699fc46853ae1b83f4a194ff6fa2e02e9e8c9cc0ea531ccc970fe161c1f11a1f4ba66c91b4563b4385d5c075ba96cc6fa1ea81457ce4b92fd78d02d1573a4cbe97651b4df35d0994162b4ccbe59975559b9d1350a1d6e7b355b3f87b219c981c33e971c9ba425eef22d8ce7390e1619c3c6ea4cf43339f8c07368879103e5c872b31cd2c8a4c336423f623a672369c872135b4ba6f9469e76a752cd4b25393322f3703d9e2b03f22cd3517badc4cebca07f39c8c21f2d3707b716ccf3ce4c67bc9e73724c6699cd6a94881e99c54d25507509baca07ac6262ce7e51085ce7b39c0b8ceaa0fdb32279d281cd299964ac59e5ca719c6d699a8fc1)
(br 113
(pk 7 21 0x89b50e52e550a7c56419978b6c79f7c23548ae9b4f34d1eb7715f1560b0c0ed3cb7ee814f2ca7f16ea30b65514902c3e8245d55225f6a0ff94b181469c621485b2f7d670149222abd9853586d3e0a85a65fe7)
(br 92
(pk 8 23 0xe5f136bdd67adc8d38be8a2cf234137f26fbe14905a7a9e1c832e01b9ec788abdc89421b5e9f93e493d867e9aaee7552d6e5d885bef711d8eeadd0f9087d823dadc6d23566d37bc3e9af4dc5ceab8ed550e27dea4a2cf7f06093f29828f4b89a3daec837a35888daa194fc42c7bacab21e3f0db917ef3ae3d8e47d9964f63d4fa487f2ee70b9c4ca3b9f5f1247ed446a850e4fe42e71d87e6d397a6c73de14ab2f)
(pk 9 29 0x20edbbebf27d2d9a533f75098fcdf47a5e05d24d5c497a3f1a5f0d60b2cf8d53f0dc9f479adb9951e6f97c3381d914beba3d05cd4832f81d8e0f36847f7c2e0aa15de9892d3051fabb6601feebac33c14b8dabb35712faac8359b2297858c6b70ff3e8f5982d4326e7b1e9ef5517e0beb0439f369a87b47a488394dc82eb58d3afdd713524916cb445b2187f41319bef756e6b519a97def2dcc4f3ab8f7d9964ab98cf8c6db88689a54165bada1b9f54263439a9b4b224b677949cb7bc877d37c1f5f21b89bee995068cd674110467516b3a61e2840bbd21c2d94b7a728429468c7e3ef1826a653d355c50e9d999123cb73e6d1e8f56566172b0c6a5b8a49dc9a94490930b82cec7b2214bdaba0172cd5b66ce175179e695651fa2f0ba534c6eb0f11fdf19d8e3507427052ea5e7)))))
(br 116
(pk 9 30 0x5b81c62790f7185d397fc8c1ad05318d98cf9ba94df8380492e396771029c955d008f83403a964aa769f520b7ea17197ca2dfba1d609e49297f74b61652829efd7369a2f34aba9736cd2820ea1badc5ba3cb29ec18e5599ea130c4ee8edfa5169e7bdf2ce656b7bae3461ae2d8d0fa676239a5a780555708a5d3e9296772fcc79599453e517903ce947cd5734a5c156eefb88f714f7469ef9df492fba94d0fe481f49b4de52a7798350f3e7d5cd46ef8296b8aa4b6ea829cc49417f2f4d5752e45f9acc0227402adcbf7a8b1a01935aef883ea24bcc949707805d66e0d6b649db82106cf32544d734524b4cdf7150c6b82ebdf86b3e763bf25c9039b4d30da5bea548f84f9b78e4816760f3887dfac74941c8bb7017d46269575fc9f56ec683c15730fa2ff78f6947b7bb2f27c971ac1522afc6aefbde7a419f9281fc4ca63e05978d72484dc42999854d2a1a7dd6a7713d071aa48929e98b24775334bcd4df1341b4200f064a18bd0c5243ec9ea0fa08594a496096d4e0aa19be1f75d48f4936fc879298a5e9f38fe9fa3e7d3cea4899b91118cce7b12f8e7949a7ca1394cbc97e42413ca4acf1254b4330644d68d542b7eed5)
(br 113
(br 122
(pk 7 18 0xd6283552b76987c58c10f915a5a7bf556de0ff2cf925a2429058ed56a1491a65e237a9876677c3fc6082b834543a898c2b07022933e4192b4f32a3d7d6e3af7d455734b4f2f9d647055cced42a934ca6b0dbcda69e41c33be92ab6fe4530e0aba9f694bc6fb31bfa96fdd)
(pk 9 27 0x3c3efd2d9a46fd082add5277da9d5df37f720394a3f8e05b4f5482b8c2e9ba97478a36936ac4d4c84c1a0c3f9f8c1feba80a7fc77902845faa952aa91e90a8cd58c3f9a5370a6b15f155028ab8382c7522b99a82cbeea05a49211fbc783cdf3aa4b1e4a34fbe45e15d4fea85469f25a13b22d0414d041edb34aa15522afc1f4950844b76f9a9df758f9289792af853c509b70ca2e0853df0ab73f9e6a57e8d4a5c5653cede08168492afa2a02954ffdf45594d42ea77da917cbb791375859df0fdab11cf7a843df1799e164bfe9df65d3d248bb99956e91cfec859ea28bcfaa854c73f053cefa0c6f8aa8cf79a97ca3d416f23798e0d51353e99e0d5bc231513825fefb4801c2cd60a5d1ea1f7d6e5f2d88150c52fa66495ba914e9fd734570c6f05d31bd5479fd517528bb0c7f67ee946aa937563f127d66e2388a669f19a7d4109a65b1dd09a4da34d5451a45bc3559286f815505837dd5481608957be46acc77d41b5bf4db6932f))
(br 111
(br 162
(pk 8 26 0x2b74ca5b4537c1e871ecdd3cfdd936340f7234841b67e54dfa541c6b2e7381fbf44d9aaeb840ff742fccf070532982aa56c99deeb96973d25ff5a7a7721088f0e0a73e22f6f8a656b6e7232dd057f79bac6a5c7c35976452aea542af27a509fdf479a554d3f34b658e7bcf21e445dafe4a9f32978459a1e590f3387dfa3c9ef66b29a5edc7bcbf28b4f7a6d96fba1d9cbb7c84b2e590ef5f43da17ebce2924429315917e52d2399e1f5228b45ea79b5022f27bdfa35972a15816423e97e69ef7be4b876f23cd13f414f55772cc5ee9df18bde1da29e47f3487d8eb29813cd6b7c1)
(br 157
(pk 7 20 0x3cea5bf32c123d832d045de4ecd3d671be040ee09174cd521fb269e67a3f830ed941cca933063bfd22c605428ed62076f7069f4cde952cb2a4900d8f9e47b05bca999ac8580adf14d3f88707052406fdd24846978660e5b33c07bd9f26e9fca411108381e8f9f3ca95760d0a078620f522d8f3c5529798350d8d89c383b53d490e972cef35a7a7bd2f7d)
(pk 9 30 0x67ed9fd9e6fc390faf0827f02cfb3de52a439db7ee71db5d50cf74f21e104d29f2d67b7ef34a20910a95770e0e593b50a7a9062a5c8759fd3ac31db1fc77d1f05d54243b3ec968f27bb0689453e29c5e27dee850a699bacbd87ec3bdd829719e41a260d8efd0a641f740b1e9750cc6f21d9b46787f0b3e37ccedc6460a559aa1038edbf9bea54bbf4833e6937b5e18968a6ea8f5b19e7ba109a6904872420f793f969bfb120ad8a3ee8a7e63f51ef2f36a43a088342657be7c9f14dfa9775634b73681cd78a5e1885354ee59e97de2fe7d0523b85b943fe94b1bfa2e7bbc190fdf1ec7b5e7bb0a40f0b28618bd21eae97bcd3303a7dcbb70dad40598f10f3179a6cea480a6aa5750f1888f636f0a63ca666a547bbfb91f16962f214c76d176bcd5b94525fc5c181c1feaa17d208108042999e28c10f3076479fd4dcc6a181d2fa9)))
(pk 8 41 0xd98e08cf05c62b62f82ee4ed5fac55d3180f1e9b92520ad6e43f7f640da92a42c19facefcb9a96e29ae6e249db24bc6a54fb28da54fe835efc18acad903df8247d39c7d631ff2a93be923fdb513de6fd628a19924d6c349545bcdf1ef5f16e5cdcb8578a5eca9f02cdaf352f52a53af58d24a6df5f7424ec9a57bb8d62a701babaeb826aa924b8a5f4620d937a5dd552efae6592fc168f7f2eb8b00f456ea9539142a8cc6d37182c06efe492e2eb3f8655b48e9b9a94d24f509161bf4144d5cd6ea2691f2a6ae63a5f6679))))))))))
(br 124
(br 157
(br 155
(pk 8 27 0x21875ccf542bb2a12d235df778ef972ce1fc76ddc216fd64302e95bbdf6a566b22e0c2bc7009fc9b893acece70d94b08796a87faeb848bd5fad9022b4dcbc12098156e456d3c50a8cff42a22e7d08b29d54bcaf08e9c35d1c1acd3eb1a10e5e57b9d02b23faf8ca569741321f6a8646a8973dd2e757517046173d1a0ae567f50caebbc1c55825f6552a26c74952f2bc1b7081ce4458388124c4a261daa8b74c12d9564a595a4955e011e0d53f904d336140a827e2d8360555a340d98441cc46b5b8cbe5dc6c14fa73ec8e9b2ab01d1c30a3695032e53d508d37a958e76a96cd75829f4338674c10711a70e539204435559c0474bc2a66269be7d14f4a0a8175a0cb860e098443070d9e957ca5494e449c25f05038e5faa7058cb2994b30a5e3090d566c7f1f)
(br 162
(pk 8 23 0x938d274fa2f4ba4727d8d0a45418de3a25d332b6530b7c9f0ea5ee13b127be27c3a9749d1c07cb096e77d2d84e7215db92f0ec3914f2e33deb2e584dde57d634f79e4e382811ddbd3e30cb9592ec6b9cdf2745925df15e4563c3ae70a308dc87dbd9f2f0740eb74147925df95aab9839275da7c142709934bc3b4210474499f0aa135a8cc25a974bf9e3bc8b3928a3df63f8e47d1b5b88197854537cc225afbf776c9937441f120af306ccb259968e7973c1fa9e8a9671608bf5e6e3296c301c6c1f46fbe5d896b32b822b3056fe52ddf9780a26a926922ba4b4554746c1490d09c23a43)
(br 106
(pk 8 22 0xe91f5389dce30c6d1e308eacaac5f71e584eb74381dc4fe33d16b3048b9f396ab2fd090e11598a49388498771c85b921c44799f3de05f1990f0645b08fb33990a1db915bcd153f650277e5e39aa10cf210e2e8c5f457124bb90227414fa5f3606b1e7dcb076cabdd52463cf490f36439dc9f690896337026e59e408f3540c01c0f39549fb3c610de7ea9237180dce79ef9e6659e71a554ba2f6696cbe1f4dcbc4fb34fe41f32bcbeb98eed21173c5887aa720d2f38b04d1a3ca2e8cb2b42fc72872185)
(br 166
(pk 0 0 0x0)
(br 183
(pk 8 23 0x256607aa0d954451e24cbdfae94d96905851603b052464ef03ba4c8925f60774a5ea57e984863ed25d6061dfd71608c9343ef94357996c904fa1d3f994c0656308ff142c49558efa393f2f635162bb179da972d92f0b668127f824781f1a57e3fa0846dfdd675c7cfd520954ab9ae74bf596706d4211ac892563ade2a798486be2bd04aa8b3f98315ed23f512d1834f8938e391fce06f488655904351b44d054338fcaf3b576a391b9f74964360690ce9971d15e3f9d23a6903a6e3f7727e5e01eaa5e8f2f836abc685)
(pk 9 30 0x1040721a7c7f40b964131a82a8b0322eaa8a057337d8e6390cb9cdc9c9f97917ac55eb1d3be556f51a04436e556c772d1b3ba487f5f3a536277398424b6778c41a26dbc1aaab397661ef9f5422180b3e7d3bc9f8abb5cd8d3cc8647cd905acaa559f312593e57628fd2f324d9840a4b3f8ef5f2a8fb3ecaef8c9cfc4d6a350a89571cb4b3d2b997cb7cb2a9bd24a72299a4e63609dd421d19b167c2725f3fc24ba2f5b7916e655e23090c10e0aa82c233ae9d2e4fc7ae6578fc3a3f92c77afa07f4ece979ae648c8301b8d020d518aa56550a1d99515cd6ede7bc0edbeac502d091e3f508066ca1a383b53c4307457b1a2423a2b594cea83a43050b0ad42597485e585f3b203574df05ae632e27199a84fa3e9593e3391a5a118b628fd46456124a8e4140afc85d3754241a8d7323e7c33a298448df2f1c731de71866cb70e90d9e5f79))))))
(br 154
(br 115
(pk 8 20 0x3c7295b76efac51eca6433a65f11456820ad781cbe8f279b029d936634797ccb5b8c5c61f679063bc577a07d265f6bd6eca41ad55a391eae95ecaa518bccd61f0c93aae38768247868e84aefffa22eca11757848ac3e0b3e31cef4738a297ce91b3c7bef1ccdbdd953e37b088d7700804c755fd593f676491c1f9bcd83ec75bfe03faf1dcf956dc065f19052d07a3da725)
(br 117
(pk 9 31 0x550783eeb47a1c92074f8aeb33bc761d7f91be90375651857a3d271ed13fd1a812ed1b4f9ad46790f428915da6275f02c94517b3645b2ce9cb326f1c6a83befaa7b0d45d2717a14d3eb1ead38d5825d2a17d3a4b58e0a3e3be8b7ade9b02ce8164a26c768fa75427de169aab5f02495c49ca56395e4947d1e0da4c92f998f460fd75427f82939ff56bf648df2c3a3b43d0b11d5ed16a315cfa469acf787c4e5f0f25f8dbd4081145b481d9a276551ab95674e5d91839b27d4adeab03f2534c9c926f8298c0f7902fd8f415a58e12b4ca59638751fffd26bc6e939a6929f71125e49faa710b66ee1e4d3fa6ca2d33b4c27c702a9671678c89b7d45b4d251f249562281397547b3a02d9a9e38f4f7cf791a6f0308717ffd42f357b1969b29e734b4af57545d603559be1d55b2b7a9)
(br 112
(pk 8 22 0xf257f3e6e79e9d10f06040f6554e99a65789d3e14d34913d9e79ebf73eaa4f24ac94b41f263cc11844669ce84eee49a495ea5ae8be6f3d7f860df9e14e2b30182bfc8ade312738829969cf8ed3eb8a8cc27aaa8acd6e82c9f0af4f28934b1e2a5f4cd9d77c62b15b9bee2412724cdc77c143cbea93353ef4319b8c2de59e3992554b354aff519de730149d680f279dbb1f45a6149a8cee9d3fde87abab16547a0b9e3d2964a0264d9f57e194eac5024eb893dcfcd19b3e578053752969140c291513f4c7d4105a91f)
(br 114
(pk 8 23 0x2c4419f1567d04de91db91d984750245bb4596b4c8dafbcb8e6155e4be7ef8b0ffe81ad69d321854b5370e9372b879a78e812f700c340ae2321ea14501be39c09c74cef8f07c3b5f9cf06cf9c732d613960cd5ef943a67a478502e44ca573fe048f9f3bc0f5298d02d34f8f814be8a6f4f968aec782a66828e96e318eb1cbe32e8fd7ed9c4395867fd021d3bc32a5820a76b86a6c9fa07e7f8835374573cfafd5387d29f1e4787e94c752ca9ff6ed3074beef02d4d91e73f2679aed86658ae93388ea052a4969879fb624d03e32c4de78357645fd7196edea539e0d9fb277ea80dd62ee1dd3ad68b69)
(pk 9 34 0xc7059bd3a768653f1477f8adcaf07bfc06bb27e94b77d1dd23e28c2779289225315be8124b165b9d692cd413183d23bfc063a2ef969d45976de64e27a16f213fc42bed04c2af6a9efd388594b23ff73d510f9424f0cce34a6f9043aa56382e541e6bd1e1f7d1f43e058e82a853e12b165599df6e1f405160b194cc2168760dc1e579e53ee0dcbef9916efa0b251c362e349566af6a177145e4ee3ef48eb7639ea4a6f9f59553e2d92dc9295ebb52b1dd61db265321fa938a7c743337c76c34dd45430389cef654a93fe68afb162b39cdf61f71cdc612027e520560d86f38f7f21f6cffc8b5a137f48ade550f808c1d2814cd9549a58f563f55ec0f33c9e117f9ea1c874dc576ed3db92cd59efaa4785a8cc25ad30f98964243ea934b1d7c2fd939e3e493d0cd480cd28a658c4cf63bf51a6b)))))
(br 166
(br 155
(pk 7 25 0x14e6152cbd5fbad5ed94729b7ad3ca532e584410ded15cc5a618b55afaae19dc66f06702c19fa40b367d0cce5d26e894e4f0e92edfe11ef948575ec06d30d33e8c604de97cd9ec94c20d2c79e03991474bcc3c2d7a9c4852ccd5826bd1ecbd6528157b5226794b251f5be17e5640bfc9ed30f65c5afa73c638ea203958f56c12e18125c7749e297afaeafd91ed5)
(br 162
(pk 9 33 0x3933c97a7c6bc85471b089172b852f6dfcff2795fcdca27265a6cfd322d457e992232e7ce90d1e30b4c675f26cfdd1b21a3ddf4bdf427937151e2b6f90e63086da8a36154f23772d78433de593632146adee31bcd456e7b8d0a5cb05415b8c5dfaa1f5ec58720b471e96c15c189e76b4c6431651dd46d2394734dad528caf8119b49d1081a9e7ad1737e6c65cb5b9bc25ac0605aa05822d0527eaeb7194b9c2be5bc7a084a37144f9eadc0736978c82a36e372d16a341e78be5519d86c85bd1c0b651b38524223527455a65bf554e13f547156537652c808d5f44e58852ca8eb48159ab9fa6b54b3a67eef66ca3aacbc0aaa4e9232da2aba8cf51b15d2f45b96e3e78be5b9f5568e25dc6b4d8a2abadc061100b2ad07a5d862880b58c45a65624377d4731b6421e980221cf966a995965889c5af5c6a32290d17a5eedfc8b47a6cee3afd62efa8eb29f32d54ae0c5689d0604f8d00b4c4f5ac355692c4caaa326271d9122d3d8f0699b59aaee4b)
(br 106
(pk 8 26 0x186282d62e2c72196b8d16748e2fa7165d054535bd3a71c65de156e4dcb0814e3b7469949e32a30ae7a8afd51b96e88e729514f4263296e4c18fd6d9014b6caaddc10f89478e7147a8cdffd1ed58f40cd67702d2421888fb3a11a52d847b3a3ed393a928f187a43346778a3d7e844063de26f8c9c67cd51754f788e5af0796d2e4692953ae62b6423ba8a03088233a6b249be320b2781427e3aadc6e233665e0d6fd658e55755b213ea8cf674c23f4984f4565358d7026fa5d6e3fb128aae1610d681443d31c53b3ed351033f43bafd16a712d3e8f7c50559323534ecee46902d53cd6dc88836469a9ef498166a06e2779785fb20b7eeff079234bd464bc06c3df091845575b985b901bf4d409cfd59b)
(br 176
(br 117
(pk 7 21 0x6f53cdbacdf7d4994ebe70c781ba335e5f11192ac5f97bed36d7bad1eafd47648f768f504be6a3da7e21c9dd645d5937a364d37d1ec751a0422326a979dd1a01ef7881883c694931eb1ab49647e993697addf66a25b4d967c03159a85d12c8d37b5e49699c4c866b738d29db2e3ea0957c47b65a66f3512d29)
(pk 9 25 0x1c4ca2cee49c7a4dc3d2fd4098d034e646a749dd313c5df4c52f84b553263bb88b0eb4fa4367492969b725f13d468a32776500bf5098af867145ab0ba74835273f645dbd1264b410d20cd2e355969253a6ac2187890c2791b1349ec6a5d8ea521a1491bb77a7d23776715bd917c44b771ab02d248db517e2c59b76bc566ade37aaddc32e93ea9c5153eb26427a28362b712496e9f45a9e2fc98f5841a2fa290cd4b2064cdbe74bbb296ee213dbea8be37b5334e1fbb788ba66d7ce933b21d519f5c4b2ee4fae71b01d1094a1e3bf7da65bb865c457abdd4e77a7d6f5437bd712f96b0c7cbc694f8072f25e1b49a676980427989151a49d193bc23d2ff10042dbd5ee94b85460da4c3de2131309bed37ed909189e9f6500a081c5bbb8ade4f5b9ad469724882394d4ce6fb4c0632119a483513e927be6985fb24f811bcf49f47acf1205f6a8afd7dc555a87a49ad2d85f93a321b2bbe4bb54ce4180d648faa6f4faada64b25e9d3f5027a97ad779b))
(br 71
(pk 8 30 0x144674dbd539f78a368b4e8665b13da639192c85551a6b7c32431f6a7bf4de1ef4aa82c97817366c19df51b409371ec6887145946f882cf8cba279f79613efad3de8668f1c967699244e8161a2cf79be324d88aaa74df471c5052e3ed50b0cd16634f924523823b7f2d8e44f698460bdf11f366113dfa49519ef1cb8c431946c62efa2d4775a7d1a554eb4d468b51da8b54a188e435a0a7aecf5447ed6356f71b1a110cb0bad1ed326e7cb3548a71321a4b)
(pk 9 26 0x4bc97b1a275f1969aed3ee3354cee58bfdf13d44e27ad6308fd76dccd822aa919bc51f889e268cb8ced3092faa6221bad5b8c9233789a8bd23ec590dce3554426f4a6c6267e49ed79542a29bda6058122af862e265da322b08c8b47e4f6455452d9b186882a3cf4cb37977646b122da38b7a421f1824fc21cced3258dea345ac8961a8af48d86d0dd4a6f9a8c282d63de9d328f75ac8b79646fbe13f8c9f6f2cc58022427b89a8c967bee5d52a9df5f310c4bfe52049ed551138453a6b7711eb564961862a04f68c43992c417be2aa8c3c564de190cb5aca0a6e4e16c512d871e12e6734cfc5f52c0914de813e896eb3890de843a31bd4613e752469553d37a5ea312dde6c65d48e5ae96532a94cbaf4321617ed3458f0c41692059ead84d1d0d3d3cb22b50368c67fd))))))
(br 175
(br 156
(br 106
(pk 6 16 0x77c1416f39b3bed63bb551a361356897b1c6b8c4fb090c10d1f36e746cb5c6c6aacd2f58e77cf4d69ccfcb2e31d)
(pk 9 29 0x5b33bd04d49f0faa17e7cdf356983e6d45e659abcd2258754726cec168a8f1ac8b9aa94be8d98546aab33d2487f386112c3de66adfc3a6966a2ac5af0cee597d45473f20c19c628db9c73c98fc028d879acbe690d14712c3cc87a6225a8ee3112ef1c9b27c64df31a6e65b8d8e778764c8606526d7afca6e0a4b698ecbe8f2ce01bd1e896a3d90687a3612d8433ad3b8a1aa776e5c65a074676127d424b033a6ceda99743b3ba7bc7a87363bcc1a4306bfb8821b258d79a1e49b18fc1df7ec8d4671863d8e6403c36a8fd4655e73b9e9ad73e585a8263329f1da6e19c50cf94355f6ef8cb087b55447419d3612d6d19579613f8d1b38c699b770df52b5718968f3d51a3600bbf38190df3c72a867966fe8f2d07b1d3725a2d995153e553e7d991dd351daffe936b27b562cc35995ab2932582a361c8cd57182590e8c12cd4166f9cb20abe07b4d3f1e188680d92ddc338e49a3dc6aa3146d644b20c775a0734b1de84b7d8863a0767d36326ac72fd5876a52f8fbd9a6335189ac3ac73d9b83675a0fb28daa81f669f096948863d31d58744180407cf47ff))
(br 158
(pk 9 29 0xb74fbbe6f8ec1416ab3c984561173cbc5b857f8f7c78925663bbaa780e6fde33de9f7aff7068f4938cc427e530edf47b338211f6c497e42dc876fde592f3188bc942df1ef189e450aaaeb126fe667985fae5f7c3ecbc56390b073df03aaa30e30b3ee5addfa9b9baab06276635b8ac311e5fef556f3e34dc2bc290c6c5b9aa3f34f9787be63f7dac41b8e7713fc60a9bb1d63cf23c853547751b4dd6fdf3ff0ce36fbcd3456e1513d4616e700d86c82b24d50add64931bc8f2116121c293fcf5d91ba355d4486558056e637d906693a71ca5a86e583c223131de49221a8cc75909aaa05248a2fff1b2bc8db480622bdc94bd0f7fe7c7af32f1f965dc77e7a383c93e7cdd51d467ec6d4416e76a478c6a3f3ac46207b9ea8c76e0af57f4319f5113c43258c68f08a8e6a6686856436b164e951c0c7e59efb72a308a5e419dd3e141a6afd39d84f31a68406e925203c0c31e5d900d84498523db155b9c6139cc267a1c45d33d0bbedcb7de03186cbc87a098f4d3c0c2888524ec69ef4fa03509240f0a7bcac632ece5e23d09236e7f42b509ef28ba737713ffa3b28b8acc20b3deefb5aa27f966a3f35a1c162b29697a5d46ab7d93c67)
(pk 9 28 0x2c558755bd1595e4bdd6df7fb4cbe63834292f04997bd7fa2c9a944b01bf486ef4d9fe8a659a7d35124432bc15d625dccc6953c9470f73c4f3edfeb99738a2fa2d39fe56971ff2606c385035e48f950ef37cf029f91b63190789783cc9a4d6a4536ab2ab51f9ea28968775b8c9e2aa85dd26ae99e278fc0b2f1feee1a8a323120c06a381636613fceb7fbc8f233ac4a3314510a6a93c8318cfc8acbaf47aa3987831dc4f3f435aa49cf822ac06e3e7897a628e0dff9e4ff0f092037a62e5ac5764bfcc97d186307cbc1a89aae240a2afddb98d0f266b02cd9df31990f6aa2bacd64f1de4b1feaf25f1bb99144f23747cf416990e7c9784bff5de0b2f896cd3e9a8c9d8ad6415cf7f839543cd52e879f5b96d563d4f985266b0ceb750c7a26631f82cbe55e792f0ce0b0a4fc5511c8499f51992bcebc75912c0e82550973cc2ae95e0a822597c878d)))
(br 115
(pk 7 20 0x3d22d89da8e559fec2069b2cc940d453d2709fc64db51043417292500c9cc43db2326f00cf594768336e317736ae849061d92d518492d57fa9dd6afcbb8a970329761bb6971b2ee4063129649b244d7d0b8cd3ff46beb51b96a7b316736f4fa65bcc3a278ab989a44f439af7008ca29f5c60371243)
(br 103
(pk 9 26 0x26cfd494f2e7a4a7329a4eb1906eb125252bdcf359a93a08338e835236be5ffe3be5232ed7e0eb495e0f12694a160c0e9dc6cfd72e92f47876867ff06630073490ad4b0ebf4131243381e6bfa7f8ebbe82a3936a9d647ffc3846deffb9e0d4687e65d7f95e0fca5b9e52f0ce2fd96e646d67a64146c0981daaf4d6b34db298ccb7328e4e46f4df4791cf0ba6929bcc277a376457925978af15eff97d53e90f4e6b24ad48d95f7339f049b2728fa6b251cd39786723eca6dd2b35cc28f23b7ea6d25439de43b7c07c968e6ad35ccd6d235e92410ab9ac86774879729e78df2f4e81b77877fa55dac3b8731fd8d3e79f8338fdcf3eecba41a3aed2e677a4a8b24bfe5ce36eb206744e635f12f008a6c94837599754699b2cc6f9b2735ac925810577abe1beab51bdb3833dcc2be4a270a34869fa5dcdce88f6e66d564ddcf9e7f8af9b4ebc81b58b5ea14ba9c153619d650fd2820d65f55d241a056292b9e9d4d8d467491fc5)
(br 158
(pk 6 21 0x7bfea3886e0c4e0a21c38acdf69e52d42b29286367f2142b138460ad3cbfaa6109dbd731c94e4f6bc67bb4624935)
(br 97
(pk 7 26 0x9b054b9f55677ba43be7bfc8f9d439e457c9465d97aa78b71b8aefb960f0afe6e3d475522d38ad2e7d07a4a0597b5e7fc38776fc2309079e7e1af7f93cdba5cb279152e64a1d3188e7bbed3d0e0f7fcd9cf793bc02eb3a42a2dcb539d2620d1df276146c2709c9ee931bbe77bd5f)
(pk 9 33 0x1665791eafdff2f06b9e9b72d56cd159fb734e8e4d2f5d63bd8d2608cc8fd2ed7843d35f2e7f67dd5c5f30bfd36a3aae929dae10e7ec9cb733d4e874131d52489298cef3fe6cb384424338348d53b960ce4e4ef5aaddf274fd7dc6aa494993cb9a6c29bc9d0de9b15ceb19cc682b732dd28739d091bc35024bf9e2ce7425d2f3d3ce79da0d32eb58c85848633c4547fa0677bc599fe4ffd10e6c760d5399ebe3dee79de0d0ced7a3d627901c98643b3c95fb864a979de1dd668acd52431d7ee0cd4cba27bad4e8f349247759a99c9d276f89bafedc97cb99a65af6f2cf542973a66990a4bdf473c44de2755a8c766b3f0d65e69a5b3e8ed0ee78fd732bc4e92a082984d71b2ac494c2be4ea972f4e617d54165f9a47997443692c4cba2d90dac92892cba7db70ee8c6695cbe5cc9e2b32ea8de529cd4269139f4fd06b9e27fdd660674db097397b29974fa1b55abce7a4b2e47f586be78ecfc7d80d2e7d66cbcdeb13ca8c241a0a494124bcf758764e3f47c6c7955c0657f54df26f409dbcef6170676936f78c32e2fc9454f6b6a0a8d8a09c4330a36cabeeb0cea3aa9bc52dd6560a82490f)))))))))
(br 154
(br 115
(br 158
(pk 8 31 0x50b5e8e3bd5426cd2522bbbe3158aed66f34983db655d18fce2177eb24c2dfba8347a7687c176fc1aab6fe2fca591e9f556fc3ed731aad6edfde7c4abfa79957f66e5bbf51f62069c6dc14337d8bf6fd56eb031f81a1e41ea4f8a670b5dd4ef3b696c965bfd32ad55af414f93e77068575f74b771478de171fba4eb0f02eee1db8a7c340d55ca9fb54f65901b3e5b7999edf98f882d23ac5371db4c9e27c0b54f7cf)
(br 165
(br 131
(pk 8 26 0x1aeb4cb70652cc3b33bd77251f848ed13e7cd7d79bcd71ae4d13b0c7ed7a1baae03ca133607c4eeb7198d040e52cb69fca6217e85c66f69a2f936ee3b3b4deeb414f97e1ae5b2574a7c3763e549f8a427a7ff75f1db8cdedf17e9c266d62d6f2d98c1a6eaecbeed7ba772b0efae6bfea4acf09dd63f06f9813434739e53f2571503d250a3a7296de6123a7f5dcef4131a660d4ff1)
(pk 9 30 0x928f3ea4fb59965a11719dc6b27add250af5cdd23c7c6b35aafb93b406563f6393ec67bd9219117571823a73710e50cb3656630955cdc093277599ef6bf7f9e1db9e14ef0cfba00dafac326274d1c3a8680c7c7614ec82b32ef94b0b446f550cc9fb3e067693359af8b3e7cce3cd6a6c9e2ef9e7edb5594266d8f9afa2a76bad133a9587c1e15f291f4e9b86992037e99eef8c6ae77718cf6f11537d4ea1e20a66492208eca6eb3b4bedb3b8efd6c80635ac8c4de6f95a86898239daeb0f99e77c738d1dc226e3c56e33b9cfcabb70c9467b841a2bd789f07b35473bb8d37e2ef87dd676b85af822ce54941c079951cee9f590a4e51c1a059f0124a33eadc2a16bd9a0ae34dc3efd77c09a8619494af4ddc6c975778ef27965ba0a73bfcd6cca6e6e9dae32b04eb996594dc3e49691ca3a99271678b5c0edb6499e65e7ba80f910f824660829fa92ac93cdbacb2ea0d5eed79d5de75e541374cbafee864be92bdfbf))
(br 172
(br 60
(pk 9 33 0x514d6692954f659ff2ab089bb21707fa4ffdb138d73d94315579e73c34be22e73e666535e49ae8f04cdba45f1f53b8df64f14bb1325f06b29bc62db4cdc2fb52bf54e8a53829da8eb2957189e4db9f2539e4e0f9171b677fe7efba04857da08623e2991e276b8ed7e4023137ac85d0edc6abb61273c3471f3c147c1f929ef356e16629da66e947925dfc8a3e1d852878c5679db83e1a1172737faa5d8a6fb7bbaf0299c7979e6d9ed539faf053fd64a94cb250298ffd9afff3195424c86b321ee2bec9cab6e190eff592e16bc8f8ab7556440277f6dc62da3c07ee869159525008ec0ddbb270a9f974bed94ce367836c901bf4a5bfce18a4f8bc3b6498c4e3d3b8282e032466dddaf77ea8dbd9fad61951af7090682e49a79e36c762baed7bf3df6fdc45d560dbf594f4060139fbdb2c27310ecfb557ee0befe6900f99fbc637f27b25538e3ffc7aa33cf35fee15900a95f61255f18f87b15944eaaab14c3ba3f1)
(br 53
(pk 8 29 0xdfc7b1a48213917b11db6c8993c34ebaf7bae30a6ca929620ac57f1b14153991d9c629164a45d780d4cc11c567bd3999ea7b14942567943b6fed2799adc2bb51b5eca69598a6159acf613d076c70ab5f1f3c15f1450f677ae13c6476f74a7ca03413cdcf9332cda4a4deb8cbcf3d8d62703709c53125e7890537badfc4fdb2287fa73422e0a665954718ff87664f3ceef754718b8c28e245fec4d84f199a2846a714c91bf733dfee5b284576e7a4afd387dd0c336de599a78d47050adcf4ccf649429e9e35fbfb293cea19b2e35d82a4a3dbf4c6a9a2efb3effc3e57957f5c6f7484f2963ae32cbedec0692f3cdfc76cae7af79b38b9e8d016c91707d3671f3dfe032784f1217)
(pk 9 33 0x494def9eb1528158c4ea722ca863dfc9e73cc99a5899eaff0499bcf14c3245deeadc55b252d663f6bba90613f9eb7450ec3462f7429ebcdb39f62e351d6417551dedfe54fd317f9cf09e29e8a7c4120622728faacc69515dc622e3f19e1af74ab196b85196761fb48928f8ecbebb23547fa7984e4829ff9aeff1fed8b229a6daeea929ad923f0951c76ee495363f6b87d5445dee8485c048b14c61197d1347b5e35db83e4f5984b6d29e2718d136dacced70b5eb71defe65a4cea1f71b251a4c2865ef0aff75dc27ffb8c127bab3499fe52667b0d0ccdba458efe3b0a609cfdafec47612cd4132196d7b6b70be4f92992359976394273db8c179e5896212e31f329ef5c8bf604a4ade1119306a19de6313dd2e7b96fd1beedfe0d7524b947b3de32bad8853e2a380a7744fb237a4631aa5912614edcf1910b251da7b0f60b54209db787be791a279964a1dafbfe286f0a06f742fdf)))
(pk 9 29 0x2fd4a5782a8529e9b812156cf6fd714aba8fbe21f0cc565b08d2384b3415bf992949e058983f471d9646427a283dc4b47c76955f39ea3ebc5f71709da8a37c9e3b71a6ed78df05198647ffc32124affdb8e23e0a74b5d03936aa09e7eb82980c1f03943ae7b0f76ea513fac0f6bfba75247ff6d89e3b779ee90424fcee3bb5904effd0cbde2de9789640e71aac907b5e59ff3bccc14c99adec8f994f78482e953bc147e3b079de8e669cf0a625ee926ef1defbfd1f8fdb3d67fbb9cf5787d43024b67f3e665fed7a8ef7409cceec7166bfd23996bc9d1e28e283406eae16bdc4156e2288b992fb8b5d0415460f7f9470b9947cfb2720ade67640a2966423751f9896e679be0b45717e985d41a07ecccc66a88a1b920238955c0d2b915acfdeded78282d6eaaa371ba7ccbdc0d778fd94246faa64853ee8cab337482fee99214c1aeaee22b5a8dd2bdd88e7989e7f7cef89c5bbb52badfe7791ed75f3afa4bb679ef3b5af457093d8cd75ba86442957fa94ff0b915de0948e64060af6b5a4e13f3c095b6bc12144e077ba6dffe68be8ae149a6657a263dadc0e77d7427195babb3725))))
(br 112
(br 165
(pk 9 34 0x1024291da843211dbda8e6d781dc49d6ee92488eecf168776576791f8c4ade61f96e3bbdf5984b216baac57bf5f37e20ca7e7a477babb267bf1f60969dc7718c372068427f9959230b3cf6fcade682c924652d7deef8444cf7e8713d4542769f502c9678cf09e4ffa09ec847ea0f96429829a34bef1dbcd5626aaea456ee9e26b6f6c9642a3bf40c01d3eb77ba99af8cb5c3ee93c964ad0a45f67b7b01aaf53e748f1bdfeaf8e7c7bb89e92bdd0fb5e9d4115e27cf89526fcf452122d341ed79f47794b6dfafb345649a578877044eb58edd20349b7b1f97e41bdcf20fcfeb93e7eba78c389ba4bae0e2dab96617cb38f53b5f953e4d410391aab827be08e656eba8054b148ba4b63fd717e75055767aec35f3c2248d3abb7ba27a4c064a46292823bdc54f759a813892b03951523f22e943bbeaba66278addaa385c4fb5c4f4554881d0e01ddd5631019adc18ca4dbf4fe564f170ba4ebbda8eb77ba814ea4821f2924592bb23547e0c11de66facc4f2da7c3eb733f8492de0be3f65b6287f50e32b74155b877b3cb7e65c951cde67d48e9385ba0cdd326d701d933d929f3a7885)
(br 172
(br 175
(pk 9 27 0x195f7f82d11fb8133f7db47939169c27bb37f5f19749e51ff0943f51bff50fca875caee504e653b18ae0c6e7ab5d64c84e4d22925d37b8f781a8c59eae908ef60f8b7df44e09161cefbc867256e279d684935bba428bf979e1591e4e57804b11f37f0aff3aa491e7b308faeffe9426ffd77b0ad65df3df96a9e48d2523ce531c430a56ec212a32efa83eb74505efbdeff1d8a77bc9ccc2cbaa17fa884d015da4630aac39848ec6ac0da8b91ed713ef739ed7033b108881f1381d913380dd926c9adc835155d66d735ba47eab2a8880de6a35d98862ab47266b71d82af826f7c11aa03595babf2bdfe274980dd447e0730f78fb5df4bdc932f72b9a2fae872f82f3cf3ea5ee026ba9aa335eace78f8144ffe73c027fbdbd22b292564ed15d1ee95222b0266f964822404f9e724735d22b6deb8fc49579d54d15f4a53df91afcf1f2f87bbb2c857f926aa4e20ebb6ced2faec7e57a3dff0e17)
(br 157
(pk 7 20 0x3257e37c5273de119eebb87c8a923d61003e7c787d5daa19051db34e78270a437888fd15cf3d6783e73d642987c7e12f7283e0a55491f8f49cfa3b35a85476dbb4db0132bdb679e7849035f8fc930124aed1e68e170531e854373b59a3123ea8c82ee7838a61f1f8c95e65a540ea549462b2535b6a2b37a689d6f7602fcf655b9f514cf00a5464a17a313785d511d9be87d7)
(br 181
(br 97
(pk 7 24 0x4e3f17f6cec821717d27b93ef88406cd4eaa9130a97b09d5e7a59895274104cbe9d3d554bd82addd21f94995d9139fae13c78cde11f1ae768f2f8482aaa743e2bd785fdb019eb2b356ec8a74f3fe5136c9c4f09e3d0e0aa52bd571f81705008f83f6eff65d39e418bdb65f66adc5320b6c17dd)
(pk 9 25 0xdeea3f749e40650d8acddf3ac0814dbea80ffe7f81d073465d1f04f1f5f3a97c9c668cb5eedc30dc3f1387ebf2743b5be775df35a1c67995b9d20b89d7c52e1b83e3fafe671e4a1234fa0bb29976c461268c3665081a8c1dafe48179d2dc536baaf9e6507f355f94acd5f7ba49050d7cf21e4d974bba33dd73c6bbb9d01734b397def757ba4d4505453057627e0275649449d2cd0737bb72dc119da8d56073b55d0a658b08480544d69d8bcdecab3b6f12a57589bdaeb759cce2bfb7aaf5b6d7802ef942df708df6f749c2f492a559aa500b24f211accaf7f8cba4ed77bad61ad24d7f7eec52c299af82150e23d7617750394d65649af6f0574849d9b76e68bcab355d7eee0d910908d954a79d7a4a14caf53a1c15d2ca6b75f36c65d59f3d42015753aa28128504eebf771964a27412878492b9e1452d9e8724c41c13266838299af6b5f29ca7c89be5f04c14ccbaca63ff3525e9afb951979ea214c24be578fc9527790eebec21e5975b6cfcaa8bf37991a117f85f6aba1cc2297047960c655f7bca10a3ca75542eed3ab6caf47b2255c9e6b0ae1728c28df60cf4817ef359e4fc67b0c5e5740bb6ab516f6aa9d3d3c9847e812bebf11))
(pk 8 26 0x384d7c7aba1f278532bdfe7b650e15dd7b6dfe14cfb664ad708c8d33c57f2a82ad70ee66dc9dd9558fc9d4afdd9a1f0ed1fca75a32af24afe741fd7877fe4eb2e93cff8737f3c82ec20ff4af83f6e8210eaaf5f4dea733ca587c8d192f958fb7ba3b32e80daf642924a743bfd131d82fc284605278f0381f0a7c39437cd63e14c0eb2ebaf57eb70272dcafc289c5ebb0f9b381d5d66853578ff494105750bbb643eb873edf5ecd5f77))))
(br 193
(br 175
(pk 7 20 0x19522162b090450e8a1381ffe8af2ca6fdea2fbde76ea113de2b37d66aa5f0585c2b05dda07c9eec2942edb0151cbe14d6ec9771fe751f457eee96ff4afb15f064505dc1bec4d74adc165fa10038364f78b57d55fbadccaa5ded56fb7a19e79b60e8f107282ebc9befb4794d2f84994caadcfd7)
(br 74
(pk 8 24 0x28aa83c24c190f26512b8220aecbf2b3994d24a87ff5595729549e1ebdf6e03c2effa91f9fe4e7fba8acb3848fccf08cd62fd4709367f558c52f992a41ec2eb11f84d959b0d76f74beb729a40994976c0b2a42e875b8c838f29365167b72c995481cbe7560d178ae5780ed70b8cbb7b914663f55ef64ce81598ed3315bfdfa6bb5e7a87426556513ec5df193293b0c7a3ce0dffc7b6f64ed1fe6552d7a1d6e7a3daf841b1ea7e59abdf86dc0bfd5699b213dea911093be48a5658a5f0cd6e5b990aea47e809e54508adff22e4826f72a6ad76455bbff0c8ab1271f)
(pk 8 32 0xdfbfe54a5256296c04ffe4a6fdff523cbb9bf256a9ecdecf37e4b713c662d19270bf3a7b866fcac64be6dffb0deeaaee10cc839455a9d7a94af1bfff27a3cdfeb864335342018399676c8337bc5f6fd5eca2ec903b5fdf2a59e1911811a15968bb29b222b7065789ecd7fa950e7bc4d55dd273cc9a152a1c119d55234f7c170c50766780554547825f7f90e4f54b0c25bf7a528dfd4c16b9ec3213e8432be7a4e22bbf62e1478465f7f8494d494b4f53aef026684e9d7e990b3a994335f09e4e030be6674cbfe0b53a084eca26aa79ef77ccba0b198a2942edc7bf24ca09820b64a9ea5563e439f66ea2b2a7933c22d74a786665d37d421ecad1ec35987c3daf89eca1270f6594df08d665fa90589d4e8a17)))
(br 200
(pk 9 31 0x95508cabf70bfe28acf43ddfaab7a7460d9e41c108caf47a95af494071ed53d9bf7fd48cae979af703c17f9da3f237866e84c22a10f656579061199ed70b9256520c577db22e90cd1529ebe495fe4f0f762eb89eff7060ba4904834517de4034eb5db7fe148241c32c44893fe2083852fbb864928929341394f52af7574af37fae02eba9cf6026ff575872a1f93fd145d35e730ad259b9eec39860ab607bb37e0269579e2228ee082c4f54a9cbe8f26e1492770b224eddee01953bafc828214a78162f59ff8dfc1051f98554333da948a9cf28b1811fb5dc8cbebdc33096dc26114489ed71ee0412eeff41893c5ba11609d4be64a93d9257b021ed041c1708c795782cea3deb905dc791ed2479a7228f65f0a6bf1e78e14524abe495ae645f0cef71044858105817fea7711f)
(pk 8 29 0x5e66bf2950a6b3c43304fd4c83ede27aa4bec8ba4c21e0fa6faedb36c4ee150e4a89a1d6e00b8a331597c8843d398932614dbf17c57ae8722cab6d523ca6e1f0a72501714bedb13c9ca543f11e41e199bccff8b2c37b8e383736e4a04ec43fd66db19aa417e7b334433c4173fe4ab637893b6275b826b7b8d951bccb3dfba80f0c71528ee33126550e2b618530f6d95e898dd92aa56f05416ebb6c1ea77097c7238a5f92caa2682a94f5eec305fdd)))))
(br 77
(pk 0 0 0x0)
(br 103
(br 117
(pk 9 25 0x54f24a67e58fd0ec91458c7b6450428794949ec96545c630ff961e6c8528b9947d92497fce9cb2fbde4e97c0a8b3ead1fbac5a1b28bbfecce5924be27ab02863bb4fa3cdf55a1d03424fe49cbb31ece23a7daa2a7c09f44e48cd6c3a1c94ce8dacd56877f9ef17c25547be2c3a2bacd86f2050d826ec268d21b5a05b38e639860b93d20088d8918c2a1cef5959a54d7ffc7326a89fbe74875a634eac1b40ba43fc94902f0663b1955684d55706821e69829387cb29ba3ffc52e740b256f074c65f1f8be3d8fc0492f7c51743bea0576ff1eeb79f43e5172ff49d63dad0164a74aaffe6313bdd8b35d169ccde1d9d0c67d13bca14f17a092fbabc7004d6b36f3be269573ef48dca947cc55e3e1892fb0bd9f5e43f272ceec31bd05378d38eb40a873ec08bf6459635753e7d49557410ece84e1f8fbfc3dcfe503b56afd66059f07b35e6efa04fb5453)
(br 111
(br 157
(pk 8 24 0x4389ae2273bc8bcd7e7985fa01029ae17e2afc95578163615a27251cf0b9be6f1f07f832ef6c1f7a1b85ec9b62bb5fdd20ba72cf944f2929cf270f21b94eb69fe785c8fef83d6e873d46c79c73cfadd273c1456b328badccb3de7a87e3289e58e1f07bdd6b997e52011e694ef55899c2f2cb3b6706de3a0ee9be1c56ae969bea57eb8c2b0ba2c093e957064fc39656cabc5039676ed7494df77dcb7d)
(pk 9 29 0xbb2baca6f0f82977d60a63a5b3bc0f6e0a60507429bfe2f15e1a5b813f2918d83287aca1288ed7e0a79a3488aec63126bf5de5d2db9f04f8a60f6b924cb2566f3cb5e4ef0881df65703a70a49696f25793bc3eeadf00b6e497da362fe7d9514fae31169deaed9aefba844173be4effe20903449633be3a6f89dfe6bfacaee68ff9f7d2ac447d92bc81e94015cb52c8a0a6a589dcbef8c6250e1ddfd9f09df41e0edbbc81e3c496ec3adb0696e0d654171ccc1b8d39aec022b9cf1d0fb6e7c7d99ba596810f21d5885d1556eaa20fbe9c47c27eadb50f3c3a05d834e60afe40bb4bf5e6334a2ed3ccb79bf49a32faf1877453256ad6605dd434372d2172426128b890f54ccfa01571b2e8f2b39d9f74968e3a17061f70aac17052d66bf43a027080b258a0d717571dd8a5a2db87d9de5d931d338f33de10bd8ac3a29933ca83a1ed702bc8c99f2b805db6ba47246b330a541e1d52c14c34447965817b245bb2dd7605ec8440ed70f36556161ca1ea458135e6377a4a1275c6377b5eb70eb7fdd))
(br 113
(pk 7 21 0x1e4279795e635c6c5f9ba8aa1d14ff349e43e1177dbc7903f3f957c8dbed868a8527c5f8db35a6ca77b0c5f272488bcf0a50fd91b598934dbe4a2f94256be11a1d02610fbbe8acde7bfc9251e933c2414dfae59b6c1a13c97a91b516550b96794e9ac1a055f6b82f83fbeb76b84492c66fa4a7786f75becf7847be5f9f1236b206746686bcc5275f7dd)
(pk 9 35 0x12c493d2057d3a60d08cef2cc509a3e275f33c4934d7de42bbde31d96812f96a55768b0b87b873a43e4905ca17061d5db34f6d7a04cf6f02e491589d6e874ce67a54e521bfa7ccbe812422b98d9a015d956f32da096731b3576b3e7bd06f2baec3a6ea2ad32fb2b5c8b67a545665a127915fba0b26e5e636d745d59d31502a3069460b34b627e7bec296e5da2c6fb27b0f2cb8fbe4083cb1514ef3cf4dec35db5814c3e93a57d02015dbbe73daffc7993ef332c573494d0bdadcb61cd3410e82e19d7655627cf7443e05ff28b5f489cf2b32cd8bcc0e59d4533844a2f563ca469cd023f3a5e6cb3d05ddf5d84db35194d3dee315d8e6b2de78486c17c7b797ba7bdc66f9f4e6ff528044e1d14c59a3d4bb1af9e2706b1cb4b1fd2cc5ba99e7900b0a4a5b9df2849cbe3daddfe1d5d9de6f0555d905328acf524bc1b85fe5f6b18c159a1d69b831dac97dd4fbee87be94082e9ddb))))
(br 157
(pk 8 30 0x1cbb7f365588cb8258bc816047fd299c222771805544068ab315c4584d798dbccabc38489d66f4b6db236276fb348b35fa48b820a5761db611451b92342cf956b605cd00c173302c9c17b245dd827dbdf85488f2d6e0b2d17e0396e8bc8564dcc947b026e5c1c122f5c3a159054e1f19a913b5dc28b445165b75d89d14f503df22a0f0a8cf15cf8168f95bd4581d3e644132d8fd7b6ed748eb28733066f8bf548cefbdf414059e68a4a8a4933c642b0a89a3d9a4a84f0670756706f594d72ba0b16b49282bad832af89e679bb0b1c842846a266f145659f870ac6793fb92bd79753315969e69d7622e49022fa5fbbee2928285ea8f209a642ca71be5994ee82d8e5a5f2049d14b1df9ed909a0674c3aec17a1177d263ee516d6a3)
(br 97
(br 119
(pk 8 31 0x3aa0b296cdd17e645f8a9b87d0994b01f7d42267df277082e7a22baaba2766c082f2502eefebc1f3be649e2fb5ea121d05f6a48a320cbee542683ae1f55254998b0fa2db8332f87d550f8bf29666a5e6e1755082f448a5f65334d296ff2dadd0e790a66945098ff583e8aed2a7947a8b3ebbdcf282275bb8463a905d338307807a6a10505cbeb7e23bf44b7e2769e4740ad338ee4d6fd0f9f50231badfe1f2f77121e087c5714ca7a6453271852a1ea46f8450f134d7fbf4faf213933c522be87c3b0ab722bbee854efbcbd21cd70a3a4382c58b67d7ece91504148bc47e1f07c9e0fbb4fa1d0b8561dd576c43e9d799df273c82e0aff21c3f65d5087f9a7689b141f8b5f9f)
(br 111
(pk 8 23 0x3d4387545a2eca6a12df8b34b7631e93dc182e508523f289c45ac48b79598fa22fd0b798e9ae0dcb50991339ebebbe0b0207ddf3d637eaa79be0b05d6f1447a07be1dea40805516ed1f43a41e13b44f7f9147dcb21e84a1273d15906dcef99285150dc282287019442e34477ee951a61ccc2af658fe9b97900ccd0b9161fbe65ff37f05f6c26a855632d174cc0be4227baabdf2cefce677c533de33e1026416a1aad958dfe57b0ee534dc5f9be0b95e1f6bcb39ebaea48a70abb0ee58add4e5d0969bea9193aa1c56a93c9c196a7e0a2a55c27a45f7d53df4d7b09536f25)
(pk 8 37 0x16212b7417582867bf02588975a9c5fd78230a4d352dc19264e82dc829ff6e5a69d58bf7ec6c5fc737eed3fdacf2e3059bf1d17c2564a6589d7d57df9e550ab832a7c09da8f4fbce2c2fa854636f96e33c8bf4130cf96708c6c8b929badca0595fa6b13ddf05a1f84eb9d0318550edb838d969e53a6fa2f7e87cfa0b8a642063be1d01b4e37c4dc9625124302d332c565176e5c5d6242133e32f1d1e6fe1ccdf79fedb8c061dea0b8ab18ccbe94b0f829dae1a93d07c320fafe5559e52a3ad7d1fa61f63c3e3a1effb4f89ae1f07c120a05fe7d37c17140a3f0ad7cca3c9b3e6abfe257fd6fd22f637f807145f051f9fe9)))
(br 110
(pk 3 3 0x8ac97511)
(br 92
(pk 9 27 0xc619acdaf13c2529e6faddbf50aad5d092e689e57b7ffad7574df5bb4d05d767ecfbaccba62b11fbd938324ecd97b0c9f9df0a11b92aaed74099b3ef566a34793f92d36bc4f05946cacd32272aa7c298e84e7fbd69d5be84eef99a14177f9bed70c93b6bb5ebe4902f422ca57d974a132ed5050a73e77e36327be8d17edcfa0b0237be5565d43add0576d7dee7cfa134232505204fd3a617a0f67d77fa7d01ba897c7e0a33d27ed5c501fdf30a268aa9c0699c56955b84aad9277d7d558d0514ca84fa33c57a60b82942373925f69019830cf2697dfe2bded151b1ae4d0a55358bfbdf7c4905415185cdeeec3f5df8f0ba2b7f98d5f95e48cbe0aa85414f7109acafd211fbd85d5584ab3de0a29914fe7c47a48537fb7e631582a8c766113cd60b1d0746bf4a9d04611d138457b8653563f5d8533484990d59f2a93c5ba522763b7e0f66b2a08758c410eef6e0c4f05b7ed646d7def1)
(pk 8 25 0x1bd86318f7b9f0cd669b9242505c21da4ac954f2d4e80d8e12a38a270afbf05d521dfd09ce8cca2c4446e7de8be160367dc7a5d6248c7928a92ebb0ee56e268f992df07fadcb2dfd15b893b46be4e85c1665a9753d0c8df7c09164a65d71fd0451a4edd9462c7d7a1d758d3d7249422fb2e8ec7e03387bf14b145323f62d13965fe206bfc563b24a77247eaf89e2b45ee299f7258b720dbbe2b0e98533acc07d40ba34d38b9fdec459f158be7a45fd37c49cfb8d088be2c94cdcbbd9bd857c74c58cff09bdc5846f18520b3e939d48132e375a2dc577bf096b389e52c94e60b3f5609a227d39752aa20bb9613837be71ea7aab1dd75b8c3ab745d5)))))))))
(br 157
(br 112
(br 116
(br 117
(pk 8 25 0x84c0ebdf5c1e1da5f4b9a576b74abdd20f5c2feb80e4ab4b399c99de459805075c4436015eef36181c22b35897bb5aedee8d712f248c06a31ecfd102e5da4aca46bcc02af295ee797b570035ab3aee1c2987bae6ce48c4e82b355cd2570821e14d256b06c5713a7c1553d5743ed8be0496aedaea429a7c4e6782a1cc9ee9ecbc1ef791120cb3aae035d80b906a50e8bc4e41a4abb81059e56d5)
(br 115
(pk 9 35 0x2b03e67934e6f740e9735e4a6d81b14c622ce92c9bf9349377ba1fbdc358a6220534968fcc1f495ef19e59c29879aea2f44987d989036d7c84d72b9260242746f306c1402a9ed3c226153df267a6937c6bd70ac5ec07c99068bcf7837fbc2b34f5805493a2652b9af6615d2a5cdb4949deead157313cdac0c6e569ef15ccb0a616d0988bf4a44bad7980ca38a9194af751504f296b713dd3227518ae078fa5ff4dc81d343da7ad50d94d627a62fdaa37f9294b6689d2a3b7ba497cd43499273e6b8a601bdbb09d254be18565d98aa8ee83633c4a8863fa07e186366012cdac0a74602a329c548c14d5566014cc7259de82b643663111717e9706cb3b7de45e7206c25183decb247460ab71237b3e6b2af2e1efbb612841711c9f3907e664fb85729a4db227260d9a43e4e1382b5d3706d2ebdc91aae1ffde6bbf7d109c1fcafd4a8662617517abaeb5106d68df4f9b7aedfcdbfde1f1be5b44a30dbccf52f25127b6caa267841d5d46b4f4c2b183cf)
(pk 9 32 0x2ce2ce3de498885c623a6804930381242b70285ad54f4bd6206c7bc45e862b70716769f5ec09a9016e22566e15bee7f43902ace0dae9ad3da2e4097e8745e48553d7bac56e0b3dc84167a9fde1503c9f8754a4a48431b702f04073386224206bdc8108ad084742a0bbf45a2299c570c6f71dd01b72e1558d5c7a03e0927bf348945e09a1823250c6ba4524e3d9f790ed5740902695a4cef2832dc69abdd9ee8ad9406aa7aca6bb3cd18f7ccc59cbf1d8930e39046bd08bde91859760fbd01847494113dd7a2dc940742139ee8384216703246390fac525742a7ba9282172e8e9a04202a7ba833dddb1ae92a5c3e49491d12ce652b7a08995f1e80d90a8b8f7945e89d94b39fb2f55a9e3dea3642d3d57710b29aa80cee84991afd59dc2a10fb833ef589dae78239a553cd6798243b3c0d9e9947abb3cb6ccfd7a241eb1ef2b1ed5046bb2fbd0e076fc90b0cdd33cf22b320f9dd209efef17ecea43de8a998ad6e54a35423b711c8583f25706678774b37bd7c39aadf2731673591aaa3a6994e85ef3124c4ad080540e3b33f5c1e8bd2f026ca039f61)))
(br 172
(br 131
(pk 8 20 0x126aa497f4d61f6c92c35d9550feb80b262b358784d3af5c652f37a8a40abc12278bc832addba46b15e27794e615eeccb408563ee92ec762b749ac3ce9ca74c7bb893ca07ebd1c8112c1e7eab24c2fc7c07cb2f1576b4bc97b736479ab0915da3d27ae8f6557b4e634d92526596772934bcfd7d01d51f9764b0fcf2bb01a4649b5c4bbdcd77bcf1258a4a41edc9ef35e4d023f4bd47db)
(br 115
(pk 7 21 0x3c7a164a095993478fc12f5639465e657b72ab3b8fd763e03eaf583ffa0791700fdd22939147efba4e92805561255936bca9d63eeb8a6db2cd33927943bd72c4c962918effa57e3eeb33c4e0a6ff54bb0379af71ef7a3f0d67747cf)
(pk 9 37 0x32bbb5d24e7a2f57e071cfb15992506c1ba4a76a2f47abf0795e3ce5610081e846f67a881f7e48bd6123f4bc117678f8eeb3bd1aef467188af0ed1f0e89b2b3f211aad6e12bf2979947cfa3922a49ef1256f18b298556978bb6f794992f032b2c79ee3544198459eecc8f45f9bb61018f6ac8bd60a63e247cf499ac7e55979f5b940d4f03ef5ae2fd2e313cb9eeb3bd18bb49b29da6b5195bacf781e92e2d73ae84bb323f09a3902328aaae7d90798a1965337d335dd3bac57cb9da2b6f30659932283b225d9f8f27af788aaf9287c089ed5519f5c492a11f879579e4e26704c3b17e56442b295db5dcf35f8ae6a303dd74219f54c8de14ecc291ddafb624a87b1451dbadeea8d563f5ee9339e3d5db7d91ea8ef23d1beed26a370649145e0735c4845147e298b37bd94bf3ad44a69063f16ef3cf032aeb732f4a4d24a359db0ec9c1d95f643ee924991eadd026f410f81bc8995af2525293019621340526690cf640359cb7ab35ecc8bc4d507dcf75af73caacb7b30ce0104d778213ed9168c063f1949a461ed9479575caa65d6a31aef604824e139f8536d98962b9ba50eb32af3c32dedb9785)))
(br 102
(pk 8 28 0x55cc9724dbe5b35252325359246448e04b36efd518f46f812489451c9b925f4f4cc73547ae0d848a05c4b3c496c5f47c05c7c7ac2a684d090f9251dad92f8617ea6f73ddf9372d81b399505b928be5992cb83c0985344c024bedb14f2439a5f794d07154b63fcf254102afea6c8f94f55cf0df25b737fce9507e29254907a1c5be65539975cd66e2551ca1baf75950d14cf335d065b2578fc9476a724bcf094381d42b9b6dc415dc9293719b251f2bf29dabdd2a695742f8366f1f6da54160a578ed0f2e650773c92bec78fddf9dc9bd550d733f56c9b85125ba0b97b94d07f740992b7e2bac99e6ea9c161ce5158e7c942b9c5efbf326fc1c07a55cdc62f04d9704708ccf3755f97d668995e8f4524bf4fd323b529661dc4a683e15cf5cceeb7ab)
(br 88
(pk 8 24 0x25e0aaa56efa5f379e52aa143ae6492cad80e1241f9d54f24b846490f9bd46dc9b9396ffbc9427b30fb2e270b25c284e6404c640ea24913fbae23dd7907dee97dc492496872e1982a8eb8e783e5c0fe171375aee713f58928bcf741c562575d2f6eeb02ce7d51f096aa644ee2a582d2724bfb8cb8b5c96813c8e0def1f6a8ec92e20773acbd759847a6fc9603f74937580dce7940a463d0faa8507d7c4b8f85c610a6796f8aa3d72de5d3396a8e771e6aa4caa0637f450ec33b8ad3380de74250af897d79284b39255ba3bc0973a537f5237f250b897b287bf94b0788bbf5c2297371370f6fe9c0f499749853511c8f96e54eb83f7e45f96d4289ae6953c8ed0e8a39eb25c5700eaf3c258ed4e8a934a8b47c9792872be777082eb9938770fe2df)
(br 105
(pk 0 0 0x0)
(br 193
(pk 8 26 0xabaef4650e2b5eec3358673c9bedb6e405bde4eb23f6a9dd28d58efee8f7d082fee52e4b3ddf81e45fd286975583f5c0eb98e44e1f0b87b0416cbd51f6fc7352551043c2e593dd737caa3ba0bb5c7c159ec1e125cab040e557a796db7ee759d48d7dc92a1777009b9e0910bdd17ed739ef61d734509d04c85af68e04aa829319b25b438e6a5e68a6b24a4b02ef45597dfaf705befc2ea9b2f20737eabcec307fac7ba4bab1e93802f78726b897429281f7a56327bdd687a3a8cb3cf03)
(pk 8 37 0x7cca8f43b5d1517833f5916baf322bcf16365cf61ed8e46609ce1249426c883e7d500c14e0a66e757477eb20efde605f6cdbe78099ce441f1905ff40b663b5c27aafc29b8348e49c891a6f846322b1f4cd0e392a90df2817ae8277e092cfcf043b19bcc2275bc82506fd73d66db932942594174b96dcf6b8e654a93b8de65ac1f49a1c7232be0079c2429b7ee7987e661d9817db006a7839268211039acaf6bacd3343b6cbe2fcb9e4fc3b3bb7e1102c502d08de65ae48c2324815e8e40abe37ca9efa3106012ba65a5519231be4d15d7e4330780c7d7ba54588fcbacc588950c0697248539cc93eb798173f166b10bed87ef34708baede1ba17722974103852cbcbf47af7954e4172f883323cb0c220b9eb5d7b92473bff747063f73)))))))
(br 106
(br 116
(br 125
(pk 7 17 0x125056bbac0e52c3aa94bddf7124a7f216bb296c819725e7c14c864a2349c1d3ad3fe70e79308e95f97bd1528d82495e65b139bd9f2523c95c3dc849c41c117cc353c5f978bffb420cf9ee42be15)
(pk 9 31 0xcd1a96b77cbea74bc2340c6b046652f00ecdaf5201c524806511e51a3ca0d398583f2f6d914575ee99b7f7133d7fbe0152cc642da36b113be97c3abf0fa4a27718bd26a4422c72d077dc62f0b63b5d7320c0dadb6bb023c39807168525f159cb09df1251525408acd6112d79ab86b451589d055ed5248425ef3caaf4218d97993ca5e40f2baae9cdc251e35cc97d0d4f4f805d5dadfa5f4bd4ecab30b9442a670beb33c8e476c22f85f46a7d90b7de17b58a1cae793a155eeec428b74a46814ce0b80d15186aee37a32a0d17ef01bae60300c4d05d4e89f95eeb988927df1a6735d8667d66135eb2c0852e9289d3ebb1922f42241f99440fb594b5bbf5441f4844d05716348349ad09da42d0faf635f58b4698bae5080c775846bad0fbad73514ffef559c47ef0313ac67d88e12bdca2eaf7666e4b3a3a70be4988accf795c93abbd18467be2af46092d426928b7ccdb0f4fb58ca4fdec27b04692aeb5560fd180bafbd1acf5ae2d117eace4a51a5d13656b83dfa9f4e6db3d822ae9310ab1dbef5ee49d1bd19516e5fb76cb017043ea32cdf7e644d6b2984f577c64b))
(br 114
(pk 9 33 0xa71f374331929a6135b5c06ef37157e550787e5cd23cfaef70c7bdc75160f8207e5d568aca109068879f587ea9840e4b8cc65ae8aa26bbb2ac3a5f4151042bbb118492bdc29b72814549091a8ab115cfab28d9beca32fb6ba5ef226e1e75c5e828da2d2f7d81d95ae325f58a2ca8d2b18daca472e0c02a48d148d55d95ae550a6a70ebca5e6957e0b91b977a09b54cb456bbb9ad7b8f31ef7919419832466b8b22cd697bb108d7c6a2e3ce2cd75ec3d7915dc6a2321e3bb8c7e9cd2f77dfa05cd6d7695ee328d99fc2a2bc57367759ea2af73cd91c6ee3f4bd90aa78cb5cd6fd459c7df155a6f73bf1b3cac8423de01d2332ce531b0426ce46b720bbf4d6a23d7728baf723716337638d2456328b75ac9ad7ba887d84268abc6d2615d92e7c23d7b945c5772332cf29ce5c108e866a2cafb1340e8b367e7)
(br 115
(pk 9 28 0x1c5ce717a1387d8d6525f5d05d6242109a4e52b401ad0a6ca6984cc6d116aec49766106c2491e6824e521f6bf1977df28bac751e15856612682eefb889ce314646148ce3dcaedfa7b3e4132cfbedae6e6bd985bf22ad31ae23934846612d49a8417122d0930dd84d29abb6e5bfb327c74bb7b625171efdcb08bf54e3b0571642033bd528b5834242731aa6d9954aa8a8eb4945bf0778fbe0a67b147abe7e9938dcebdc4a407554e77bb1051e6b668ec8bce557c67ebde15d63571578d5e027b911701ad264b114c3206a248c118a58dd9c77bcf8fb0acd3e8e52e27495043ebba316cc6891d589dd63e28cccb925390e43cc6d09d73720aaeba494ec0f094149f3a3d6f99573726e6edac536cc42a5dd53726999c99f9624641b12aeb4fabdc06e59349484dfd1a7be635967307f620dd7b23c9fe2829b9156d1904d769512d59aab2bf47d030f1043f9c0f75aad66a2ef81d1e51829f73af7f32f758e69d7bf3211f6ec832c6672fa8deb2c7a2df30eacc61a2ab6509c7)
(br 93
(pk 2 1 0xdc9ef)
(br 87
(pk 3 5 0x4944ee36e4727d)
(br 187
(pk 3 6 0x1cb77cf502d763525)
(br 102
(pk 7 21 0x9f38e26b61705e33ed24fdd8971fa907d3ea2e93126d28bd02909330587524fd40d7b07dba40e683a0ecbefc71a2d0e939fca77c164a02c75843ba49ba2b4549472678cb2ca81b3b109c7773e27f8ad87de9769f2bca96106a5416ca8ab883916c7588c8f5243e068502ceca7a9c6d5)
(br 105
(pk 6 21 0x7e9ef5ee935157b2464a4061177c5f8216fdc2a67aa43d7eaed14777bc229ceabbe55df9bf0e6380ce48d5098ddb)
(br 103
(pk 8 26 0x1a799f41574df0f77de14c1accabddb96f7805457ad2afb6e728b8ee8458e1eddb1a1167e4774a2e60d33b72b3e30abf184533b733e65b6dceb3639685cdf1efed5079cf85cb5256bb1b555737c8d72db6efbe85df18f5e6a815c78d2d6d93f67c187a1242ed73ea1dc182d5d4533976cb28b9e6a68f3df321e58777f58e145def3d520ed8e877604abb9956794dcaf656ba2845fa7bd2aeb0796c0e92a09563b42026bcc2ed75750515194b6d8e6f96b483afa8acd63502e5d5b24378b)
(br 203
(pk 5 22 0x1b682df92929ae724b1cb5c4df55c919b6220b43aa5fa6fc0cf79e5771b)
(br 88
(pk 7 27 0x4ce27d0e6e21f372f8ce5962f7a4c22c709ae59f5098aedf7f18729484e2de35255a6425ab125276f4c84e9a2daf646d45c6ffcc9579396b605442c76e1538ad15255b8cb830387c4e9f72d020a92438e7be397bf4524a7ca6b2157b77f8541154b7dea72d21c2a7dcb03204a977c156e1d40bca7ca6ee4393e85c3b2d8b21cfbfb548d)
(pk 9 36 0xe83a72e04150f1b3de0320d8d1c9e40b166fbdbef5eef416abaa4c180e6c4743984d111da88eeaa782fc6e5abd80c087f5c4208f7c7be0446dee420ede94e7a3971b4a8c59c713f25ac70d27ae21e3089837eb9681205690316b31ebf4355e37defd538cbe8e422c78a83afd37efa99c15cb6425bc2a2060b1aa77089d147d410b90474833e6df2c79a2b0514655f95ea453e5bf2d90f0a9169f79b45d908fb0445c0b97ea39a2a063c36e0969263a08ecd0695f0e140e85c066f8c94e3216872d9983a0ae582ec8788c862de8e10bb8cf5df2ddfd9162043b999dbef01a2dce0423e85ff4dbab9cf02348172062f6de6bdd94f4076402ffafa15bd3de0308b89040b7a0f6dadd5759c862a45acc8b7a7207517b78e49aca2cc85e98d824189ab5964790e7a8357e3074ee201f5883ef8fb331e9ca04579065744fc9046525dfb1c419e6d220f211171d11b27f8d06ebbcba058d21553b902ce346e1d53d336554b960bb720a03ec42028fa179f54b1bc2a4fa66ca9289cfaeb47a0a2acd0ea054e7a8b0f0741d0f6bb3594252502f3e8108477c44c85ea04c6851e91768b99097edfa7dcb05d243ee35255af35440874711ddfb1cf6c9233de0320cf2058b635fa8d))))))))))))
(br 134
(pk 8 26 0x13a8d1275a559ed58fb49eec263dc37f20de3427bb14757661387d767e02938781e3f770ff3419635043f9c2c6c968c472e7036103f3fd27587cb63a39cffbe15f3e8292ed85f451fc7194fdce0f74a7db60e0b6ed947cee03994d3ebcdc66b37c563badcbbe24123ead07eed7b906035980e7e7704b08f70d569507e7db602004d2611d74699c4994e85bef1872177da78b313b91850671f998862a30ebf7bbe2b51932ac1526e22b0789ddf7eaecae0460b3135d8411c3aa9e03495e6a32aef448e91dd89dac61c31ae086b3151ed83e7acb2ae290c52af8ac156e5dc561860c10f5dad64a5a1892d135447ccb59a3c6d96c5711ca3d9a4e0fd587d5bee9563a3eb0cfd0430ddbdd61a543a03bf)
(br 162
(pk 8 22 0x5bb1a975a826eb34eee737e14c6d5639de452736fbe03c2289ddb1acd63a5566269de02ca09f1a614787dbf66838fba33e738e83e59d5c22fd30a099f1542b4dd142c21fd70ad3351dcc52fbe0a35b2c798f96dae0737dfaefd516e52cdaf3e28cb36b03a8ddbbe1755fa0a7d576c1ffe4865da0d559c69be61478b697df976a685377f423d419b90547d1ca3b357d730a6efc836b02a3dbf452685de3428df5fef8aa1fc6d16503e0a6b457a719dcf926b3284f7eb8fb6bdf9f71402ef894f191527e6799e9f5b9aa43208a598a6e6fa8e5f0faed428ab2f377d1e24cef21a977e6530aa1e389)
(br 190
(pk 8 32 0xb214b197d53a3d0594bb0e47c826486e26b8507c8bad1ee9e6bd08b5bc51d747acd98143e4e10f1a590777c3969e6f61668431d04eb4195b2ee369e6f6559b341aefb1a7e19654b87f04aa3ad74796c17e714b3b9460a5c6f8ffcc2d10c62afddf416579992747adcd7e203aef1a6b9dde6be758e9766fe8f7d69e771ffd1c435ae7d591fb213671892906dd201d0a8cee0b3edb0922c55956865ac0679d57f20d32c572461d5971bbe6f59ba4c2e48b9c020d8fcc0a80dcf8d07c9c83b636c48ae10f2bf5c6273084f55667ae9798fc0632c367c1220cf8ae65ed8b47c7ecaa3bbe27636884ea2c6b6dce3f5f09c7a1adf97d1472b70f8199f61b7e7a6b311213b09152307c043090db7ae06819d7d23f7384f8dbb93)
(pk 9 36 0x15cd2069e8c9c6acf9693e0beb99404693d5894356827d2d2182306c98ef90f1c076366e4fbec658e21967ce4e10cbb07df87197eb1d034ef1e90cdd7597d1e05eaa6ec7050f1db1a435967c9f6d985ce5a6f2f9ba5b55d74dd8e59c496d7bb0cd27ad3d8e48c5765719b9aa614551069690c0873f14569baa7b1cf5acfb4fbe87aabc63c4f828acbe6f61b2aefed1ee72d85dcd0170689f3930df9f972ad552e0b2f9de5ac77593e67dd0c38e73dd8667c1ca727f4f3e8df052e63d58435ae705030c5767e087ae49d1158f30390dceaa0dc10524e7caf1fe3435a66eb5ee67a6e8bced2fb8abf08d4aa19beb994e0e0d90ccb04704e69055f4152e8f6bac9bc7e5dfbbbf1f55619056d8473e6e848adbf10c042b051c4ac14eea148e6ea6f4e8f27d433d1582a87acaf059f54a71976fc7e3a761f))))))
(br 117
(pk 9 30 0x6352eafc7dab35519aca38600f4b84019b02fa6ef87497348cb86ed9a5db6700eaa7c933d1346f97091b594698482dd6b63c6b5f0667ad9ca3e63599169940c651ecd77c3ac6d54f9e613861104d18798671dd8fb6eafcb66cffec36bd26636547b856926be25356368de645a15a62df30044d9169f8649cd302568ae9b5d8caac98f4d69b4f8ca675503311d2b403b38eb11eac803a68f1666f7f34d6dae69e196f8d16efa644bc7a0b2a6df6d7556a33c5ad59546e1556bf1869c789c727d8777252c5465f7ee9b92315df6c35930d689d8ed77712eebc729a92a95623219a8d1e085765927189d63d2af7659c147282fde356f2709f4c2797042042a26d2892ef404c6e1ad004ef940b1b59a5b15d2555c5b9504335b9c4c8f63c9a13cf8733679b8c5aee9365378459aeb16bd3184d9f63bbe1daa2341659daf4f9e88d3927fa40b0a27da49189acdc88f45367dd6a566bf94bb18d26367d8f4327f4c9f32592d1fdb826d58f005466eac53)
(br 112
(br 116
(br 99
(pk 8 26 0x13db3cf999282c41ba6ecb164d76276b80dc14e5ca9e2ce48c564682995e4d14c9a85459dac0762246616480d0e66ce2b18a676191a7ac910049f2b878fdb1079fac2e5d1ad8602a38e613b675229989f27fbc320b5dd50d7af040b0a6c987bf4f546bb32c5771cd6344fd057469ad837efa511aa30cc983d53cd66bc1ed37594b5fd130c0549319fde19aa49c138d0f7e2ef7f01b9252fada88047fb5cb92f5d415a499847a59cc1a35338b491b5927faa316ccc4bb064f1832d794af751bf4570a6109c7309f62b6499ae88b1a3079e188ee9ef5189)
(pk 9 30 0x645abe27414cd6e9b804a337248c3357252b64a33ea85ec60c02468c5c731d35c8dbf01524ff785bae01bd5de6f4125b4bb35549e1352617b307447aa33de298010f0a657a8b0825277b8a31205a0847cd14926cf6995e48c6217b02989ab996ab62450b3c996caf698795cb118e186214d628aab92300bf7798ae2799eaad20935a572bde61e7ef6b0422785ed457b996c30a6aacd58fe8522b41341759922694df5d3357e65c9bed86aaa509b2511cc93122498a6bdc48d7be6814debf4052e9fff01e0115c534b968c1ca78c3c8de69313996c318688b5331cd525cdfd8a66a27d51bcdbd83e4a27dd8b5fa79805ad7660cbbaa085627447c30a60617d6e4996caf69878f7b06b45b570c1bccb6afc06eb53e2dbd7dabacd6b1aed65b197fbf65c5a0371125d6e60ef7146b6886ba3bb1ac0c07c26d22f9ac530f7bec0727621e80c9a13688b7626961e7827a8a9465573ccae9cdbf1b3c9ac4f35ee7bc4d1b0d6e4680cd201c9))
(br 165
(pk 7 27 0x16cbeb49aff3759214c620377dd402df84ecb26c317eecdeab1f8dfe523c534ddfe6b01968e1ca0300c96c8dfe502d93b906975eeeaf31f9acb402c9121af2cf93e7fb5ac9cf92b7ea184eb81e0b9ddcf7e9ade61227c54cd61a89dd5fbcd1509b98cb3f047703d69bd7bb0d568a8c545e614d67a4e782e6a9779b8a7dc277b7)
(br 172
(pk 8 34 0x189dc37addc4fbaeab053311cbad1ef4af0ee2984217de9dcae1881810b8906dfc2232278e4af7eee420a4a973bd913c727adfec556a330f50bef7a475aa01f30c4b114dfa32694b9beec7e05455b96c4731c8042e7db29170d217716bc72328f51decd7b15cc7299abf08d2ed6278ae4a56ee212f806cf5ee3257904d7d40733949d5bdf7cb122e7e9f83b9054ae4d723b10195eeb32d2f76794c9547cf33514be5b478ee3ef478ae0a0b8fc06ab7553c3757e971902ecf02f25553a809d44a8da8d78639b256fe8f1900662e229829ddabf2bcfd6aebfb9e6decca177089e5db78c95e6ae7879d4f5cf07abf35ff1d4c4fd24ac1d89bc1e4e311cd6138c842a205330ae9a6b043b9a3e78b3f1089e12ff39f566f4e60175c9)
(pk 8 28 0x15deb7eafccf0788b9dc29aaa6ef34984d51b5e15be8fdbf9b399e930b4576fe930fa255ea14eec75bb392edd79a01bfcb714f0c5b560a6243f273ac5b2e2766f3c03dbf761ad6f3c4e12647b949735bf58792053016482e2725f9f5d1d2dfb2a08e44d2d907252efa0b89cbbb77d829f3ec43d0920d2626b0c066fa8b28faee5bb2efcc2025742ee79489396dbfc951e0ca4d19308216bb113859dafa84dfd28e1bad5619589f9944ec31faadb95b95ce79cfc9bdc135ac2e3f7bf56eff75967ef81829a5eec6b0dc935ac064a50a5af5bd5dfbd398fde62bba526ea4949d56afdd6a2b48a772d1fb7897326b65414948d3f569dc04a4459dac8d3bb25460f750089024ef570795ebdd2e2775aadfe99d26e7bf445bb611c80c83d6ab5))))
(br 97
(br 162
(pk 6 24 0x1af276bdc2fdc19c797c46e23bf79ddbfa66b707a6f8d00f4c13bf30ffd9a41529595464c2c33d6fe5c2d97051930e38df09513d13828244efad366dd88f7dca05659f)
(pk 9 27 0x4e234358e31d53d61b1a1d04e987acf4bb729b819e631e3036ec12bb0eb5ed3df92e58cfc51177f238e907ef3e9cd454677f0084d5a6fe2b9708d329791ce3c31d33faf3357c79f49680e3c5103ea69874facd61bacdc0d270061b7ae7dc65f15dbf7dbf92d0ff7f47e526e79f1a7c588595bd23adcb4d2243c3ef48e9fab0d2be928beabf1f62b348b2e16eed0de9cbbd79da06f096ebefd13c4a78b4cc6977d33e3bc1bfc81a515b864bb8b85b915cbec33bcb5fb8e2ddf8d29f1bc0eacc69f5560d66bbe9f32758751e9f069ded9c0deacbff768f0472d48e19a2a9ba9c0f2b0ac7ee59ad26e932d040586ff51650075e6ff72318ad7c13562713383c97a9fbf01aec7e27510bae963b874c092fb0e3cb463ab8d38de899d5556e95d98c317acaffe224f5e08edfc7e8219b2d1104fd0a4ee8e3e26369e82e92b1ea0b78dcd593824d2d71fba5974c31b71d26d13afcf8c3bb553d3b5af711571aa2cad7b1c7efa634ccbea3748042c97559564e31751a58463123ef494e7d2fcf86936b7f338b515e69707b96e97ed51bfba6ed952f8e6fcfaa9e0b6189c0609aac7ef9158e316507a7c5ade7e64511fdbba47453))
(br 162
(br 87
(pk 9 25 0x5d863e812b7144f03b7fdfbedae2d30a282e37cc923708c5f6fdbbdf9140d5fbbf2e4b8da27a516ffcd3cd3d22f09c706d130483442f9ea09da075b86d8a60c480daeded860be3412975d82eef8dfb5e34125d058d47b5d4629c6d72d2b9e97691962064527083df6a61c909f1c13c5decd7d309c9fcf0dff5d57e78cbf9378266723f1c0652315a78268a08245309a5b860a7a6decf72926652297cb66de780c4f379eb5c6277f7b057deeec4e14e7cbb34b5d3752829e57b1a0f134d70859404e398ea8bbfb113b1aafcbb2e9aa56113b6732dc6268cb03728f1cc6891b389aca36b7b57ec715d683112cb0497b1b4bb32d313c511dc731358614ccb5babf4163a7e5c13c7d32b5c68217b0c9b4c695ce1dfcbba3513df304fef3cc8b879216c7b29f26bb63aba6f626b0615d8e1cd8967652c49ac23064ea265897d775fde1dad4ff8b045af351bf7b8d4424cb0879e43)
(pk 8 22 0x240369bf5fcefd45df00aaaba7aa3176c2e303d69e89aab977fa09e5ac47b8e2d96b8dfa277fb5c12c32607e18dfaa4328c67dd9bf341251826bef73e1e895db49a60a5b8d27cd2936f4dc4a5cdf8a60a6ee73f24060113bf4df90c138ec35d9865bc17da6e013974a0f291275198d57a5c21b7f178befd3b4de6255bb69ad2dd54629f3789ec366a3de855d86b56efd21b358e9f64ef7e630fcc24e363b09e7dfea28b4d6a5dfa28d7e076bbfd9ab1218b71d86c9654f9dc83d46ad361b2bfdfac9669a77efe576cb))
(br 167
(br 87
(pk 8 26 0x7eba8377b21b0d92348b7cf7ebdc01f5a22d64d18fc7f90d677488dca8f2c5f652ad63b0c0f8f12668873e3a8fc277e187279e4be39d70cde7fad0fbffbd8c2ff0315ed06e4baed6fa2e1e17deb592deff72bf6a66c79178ad23e58a3107263e490c8a1a9f22b7bfddd257edecfc34ffb9eb44fe48fd48b0d94d8eb11882396efe73e6722c784357e19b3457b189e8f350f1cfdec43f303cb449d2120f35e7d339158f1c9f523bccc6858a6be6b338a6c9a459a28748fee4cf53d460797414f83987da18facb27f1e5d335245e854ac327e40dd7f4d737cbf0aeca486e1395e6afa2fd53c8b8567d52b4d0df032792ffe3edb8d43cfdd950dcfb149f4539228e4e7a86ff13daf0dcd34d57de52b5c2b632fbc9997e3eb36a791095fb4d1170afcd6522783c72be4371a6958582b0b8af1)
(pk 8 26 0x434bb7e48d7bac4ef13846f516fe8681ffbb347eaa7551989d5a80db19f0071c4bac7aaa8c6ec8a9fab31dfb8865a25d237b7effd15a8611026b71a6acd4b92e431aa462dbb6fc1e6358316d55ee1212535ef0533c57b4a67026074b83c5ad491a3d9aefaed3e3badfd19bde3ba79e3492e9f117016182b06b885908468df60323588ec73490cdfd57fa10f9e3be3c120c7c7a9f42345519a434436fc27e782f7cef8077bc91bfe4992d5bc1f69d2e5f246bdc4e4199603691aa5cbe6f7ea8ad71752bf930da7e4befc6b8e4be194776026c321ba453))
(pk 8 24 0xda696f60f0ff7fc918b8c8ac23a9b64cdffec05cff5cde336c4435d93cc906bb806a09f87e50430f5eee31230f4810e67189b402a9e41b250412c2e95d8247fd4f4ea0610f287ede2714c6a08ddb2853ff1a49a11657eabd9a636ee44ecde2c916734cd72695a8a2f09b9491bac12c474cdef8b12f9b42e08e11992523c5b927aecd30dbc5d5959a1157b05c11c231389e431a443718a49b244186f62123f38e889c22c23f790d62c9138ff7b12323576c6b880c5f7d7bcf)))))))))))),
(br 134
(br 163
(br 126
(pk 8 33 0x1440fcbb4fb13f5d9ef452c8bfc5747a4a071fd26f361a55f6d7ea596e5e68731f805414f7962d497d39b004d662591fbd24ca3b61182844d4f5bc0cd89fa8e34359baa269f634f75bdd439d1105bcfcac49e1d93ac2c62ea0fdbdaed6e213fcb66483c4637cc82bf60f69eeb7f98cc69fa0a3deeb5e5c0ffda3d257badcac806a9257fb5d86f765568024dcbdee4943ff771c97b3186199bef3971d)
(br 121
(pk 8 30 0xdb2d495aeff1fa08fe6a1f669366db78d7c6823248ca68c42b03e56e26a6febb846237992af6459f8cfb6b6bd68d6f4e328e9f506344a6d980ab7cc94f0541593f03f62db59d5063f77bcf9640df577066fb85d67e6d66f31904295dc9ac172e3ac6232a77fb6c1525bb588fe974159e181f928b19537f5d4eb349415a6e48a1335a4cbb65a5de63f5a3375e6e7dee92eeb2fca292b74970b066edb7864bdee3f809d53eaa3131a558e771d29c163117e934ab8d040ebdd3ea26eb5dd4f5571a2098cf335b8c1b29aa2630ac1f32898298c11bee8b7bfe7c7d82a5e7fdd0c865aeec97192fd661992b4d692b8e0b6181c7f5ee4d)
(br 165
(pk 2 1 0xff1f)
(br 88
(pk 5 23 0x46da7b1a4a11811e9c9fd7715984f8ff1e210523723953faaf718bd37c223f35b9db67719)
(pk 9 39 0x2410ae2fb35a542f80acbd510766c71772680a7f3e3bee4059f8c71a0d3c9f7d1f04de3c431b55ac9ef759c71a1ec2c62f4df359badc829dd686352e56e2cd2af563e5b03a470526c74df3bb73ae55804c93f66db0ee923097fb1f35f3689bdd07df51ec88566f358dfe65341b08dc733358c5af50a26a441f821193411c268ba1f65d4e1980bfe7c6bc7d36166e8a76bcf96e54fb9b88f821400bdd27f8e8b1ad1456d95ee04d97056f54b1ad7aa782d9a7d31845c49f3d634c425e6c168f6ba4a873194abf288fade31a6c9deac59012f7f3ea3674fa5d04d619af77ba2d0c75dfe8bd3757e6ce025b47f58269918292b5cc66f46d520b5aafc22eb09ad64c4bb525f1a3eb5bf9088de1b6698c0145e0c1f18263241936d66351355a0f98f5dcb14b3137a3659cd08cfaf775dc83ef8c173f27fb79ace32b3ae85c2a7fd928f59f3fdab1a1e3b95765263a3d718c5d41cb2057af55b8a851be318ac688b5add55ec0e11db3cd471cdc94e4d056b82dee876cc26c76acff543d6b9ba0b37dc43a31478f81ceefb6daac1bfec161d7baf4ee4d0753ffe516b19e931a0728934ab560ab2c3598363fe7)))))
(br 145
(br 158
(pk 5 14 0xdf8adf66fb9c22032cbd598d75d3e0b50b4d6d)
(br 155
(pk 7 23 0x54f4b856fc1f3f417f231d1196832dc580541911b5a6722dbf0318f5ddf37efb6a02c5a8a6d426b1fcf6c698695636ec45d2291d8d52a6dd556f40ac88666f8fca58ed4e320f4d83e7b2d9bf6382a6d7695d1750958329528e55ab2cd0fd8c3356ef957d659837ae6d35d7c0322e0b1ab29bb7)
(br 167
(pk 8 27 0x9fd37f8c704978f7db5c0b02eda3e47ddad1687e6c3f16a5c7c7b52efc05b79f4df50844d607d6efd264df53babfca0ef6d9f52add952e635db7e3103ca92f8e47adb66042d33f9471a0b1e937fa914ab2abf50a093e36e98b41b34a577e6326d424dc15bbfd2744224fd181516e58455f9dcfe1ff1c3f8f7660701b9fbb26af7208573e3dacb1aa375db05b2e6b009f4af05aca8b5cc69552a85a6826d03a6fa43687f9c6347d5f91afe44d6d8168836a1a3d4269039dc8b5b4fe0137f76b374b9cbb9bc33fc63a51b45ba2d76353e9bab)
(pk 9 30 0x13ed76db7eeabb4d96d2e4fe3407827507e9b9725e08837236336b92f3e17ed337c0cafcf6018fc7b0b02f0c41e55a25cdbce45d58fa85238d36b1871f6d7d8d33eeff1aa350f09427d9176327d2e8f07bec0ee0cdf6345641a9caf4a83fae51632db76414bf4acd569b77528565b545cec761c5948bbf5b2a2f07ba54acd4d957ab7524c2fe2cf4df70aba546564696d45bb8f86d9727d5e74d095622738387b00a6d44fdcf56d4db6e7ddf50c124f4c36a3c775569752a8cb3858df07d1ba4456c61b6471cf1e631b57baad8ea252cdf2ae9543c23181cb6a546cab9ecfaacfe146d3b9ad4abb2d8ed1e3a42cf8f8d4055a7b1a9703863858b27dde08770a9bd71488fb6ccf511b6da91d333e8ee2299cbb4bf082c56a1d78319fc56930a3d9a78d593d5f1a68219aec567d6fd3615bd01b282b55394b47a475297d3ffe0c74bb55a05d58c4df28eb8fb281cbe639fd669b73957a6b29fb7))))
(br 154
(pk 9 29 0x19aab3d31a137989ceedeea2b98e7b66509bc8d518b5dcf67c2dc30f02d9adb7508a08ae7db19f93ec7bb02f4caa13d9a7d9a0628546dc83d865f1ec16b4aba8cc6773d8b77d9ad31dcfdbf234071b16f5642754c6bb751d13f566c279f55c828bb2015741e41adcc6c36982ad1e9884e7b8ebdc3fea4cf6c8b050b1e89eac0f64d5aea3f0789d6631e68b3b6e9bfc9ffb77f29b65736f7e076c9647e6c16935b99f37c1e4fedb1d2380316348ebbe55ff237fcc1f07cdb36a863aa277f87c8d9f5a115ee9361b1c95bb31c07163bd7eef8b74c3d8e8f577648bfa83d9a55a84fcb3db2577f1be222c63d3b6bfd46ea08ddca522cb6ff1fab1c4b7a63bc58183f27b32dcbe0700a95fe934148e2d63753bb6c291754715298cb6b57ba2c22a3378051b1da4c14b6edbfc3e1197c7f3e3ae1efcd39b00367f169a6c04f1eec0a0331baa8ca31fdd976ee37c596d1f2f9873613d50f3218c9a02b4b287c1b598030999692d598f7b9070c3feaefaedbf4d95d02b1ed811c174c822698e549bcda9)
(br 157
(pk 9 29 0x38cf9deda4cf1b03b33645f66e8da1f73ba509b0c3c91de8cf7d1c85a4780f88b4e59a6f80756db9f0db130dafaafd4ee7651ac7c76c949c538f9f7c41dc3e7cdf8d81c74d2d953d427d4a4ab3893a3606711d1c9580ebdeb2d83f1e9b06dee81c7259c22165b536a501f967c0e1d1a75cf416e90ae36e782119c41e66fddb83e495ebdd6ba08771c37a8dc5256a7acd4103ac89c7ebdc3a114defc638f9ea868aac8da0fc6c1fdf9475c16be522c8a553608e91d5fa4d866a7bbbf1adf446ee6fb884546df8d7a54e5f9e72eec8d67e1e4fc4c29a6b51ac87c138c58d543436557e4e6fd042c274fa9de63e0f85bc45f9dd13656ba08467d37a4757ec3738196c0f8d3896d647e071a8fb5e366fd6d418a103e9d26afd56c6ad369e6838e641d7e61619058d4163e1e45c9ad74a081dc436e68b66cf43a3d07c76ac03efd076c5a47a0992bd666f832b6367aab66b6c33363de274c98e346de7c2f87a0976065b05b5d2503b88dacd0ea6f9c29269987e651f6a955b83fd23dc307f3505df2ac758d03f9c95bb31bbf6d83f3655f1a9)
(br 166
(br 155
(pk 8 22 0x3d138df25d16f41eb23d4bb1b4d6872191cf15159ea15948d7bca66fc6f917e6b45b1743abb69a7109a6d0e40d8fce291d3d33aa2d3185f95d0c5ae2323ba0334967469c4a5bb559b3a47a635fab2ac2726756f4abe45e69b49a08665155f49169b3f2c4d21927026cda1869a1e184d77c6ce26c5e51b3b344d2093f384e998c791356996c334d94b043d9e1aa8bd5913b0dce59c11c0b49f91f84df38b6f6bcbe468ded6054cd5745c014583d7659d9f959699acbe6fb5e45caa721c9e91bc5da0d62d696c0e1365c7bd219e23b69c8bd158279e69d356516338baeec041be9eeba76bcdf1915c59a797e4689ce891aa3dcaedc6c827a52ce69c88374883e3df24c03e93586683a63d9be1)
(br 167
(pk 9 29 0x3e9ae50a7ca1716ff349373e31addfea73f6386de90b69298c666b5f93f4a2d8f7481350d09a9415954eb70f2f90645efc06ea331863afdbf9acbecb448f9cdfcba8d53e7ec72730c0f7990684d8e8dad4df388f0bab04eb4274fd5e3427311c99d57cdbf619aa13234b4475a69a05db46589a6b61d7b116b5571dd5fc98c6febdada7db1a7cfcc3e72ddd2ab82cc636d58b5566c11a8b8df4da66632e1f87dcfb221e07e181f94c2fd3f1796eee99a36d737f44c9101b9a4835a35b96a1f4a916fe4fcdb1eec8f03b5c166309e8bfcd4774ce5c8bca45878ee58ad61808d47e13e35bf5161b484fd241507abf234f3c681334805fee97d25e6c77458c4c3b29b1fd58d71bed620569569339724e9c5f8448d7522b6d31809a5cfc3f31b84df538ec4dab22fa67c6b27d8ce4df88f4f8c61e6ab750d4a3f275a01bf48c78edfc8bf0c63c5fceff4dddf1)
(br 171
(pk 8 18 0x1c84f338ac2d413689ebd8de2b69a74f106d7734c0d9a2de2a31dd08a346993a67511c51b76af68be72ec6cfce3f58a5c7726b0f1cd30db3f5638878bd35cd546e73b9bf3627dbc73559abeb55637e5e7ddf738cd41b539c7727bb1ad7e2ddceaa0f49b0ebda8e2cc745b8cf557882c2b17ea35db4d02ce4e90584536368e74f84decf1dcec3797f1e6534f98dbe3ba3417f16aa5f3b87b8917c222ad174a46346b8cdf2b5db189d3e0f37c1de44168f253fba53c67aa9dcbf69e055af750da7aab81f554416302adec6d3716bc8dc84aa72079f73ee71d16c775511713e448d31ba977d2823969b576861b2c59ddaeb536117115c0bf5aa777cdf63b782db966874c754aa72eb6d)
(br 175
(br 172
(pk 8 29 0x69e9998d1783eaad116fbc6719cb96556b1ecce1ed10177c8d0888b931a78ec9dd9a0427a113b802084c19168334d14266b71d8ba8f4fc31ad1f9dc1ed352e52af6d1161ed57d55cd441b91adcbacaaa36533ad29a4195716d135752f91a41b4e37e616adb54f458bccd6b5fe7a65b68218ab342dab9abfc10fd8445a831575ab777c3acd35abdada4698baa36061cbb132d1b5a596ce695b8099ed1135266acdbb0d7b491a2fd9f91f754acbe516315676f56976d52e6b6566eb962335fbbaccfd7706a777dd6a83da6b71dd234229716f232dbc65531650abce7c8c3a31235df00845e66b935d83af4aa9753adcdf1dd01bbe31234f422bb26964fc7b57362889daf6feff0ebbe974cf6472caf34d94e276b88376bcd51eff5a77e9)
(pk 8 28 0x1635665e39d3c2e58b78c621135a2cbe4e5585b5dd446aef9ce1972367e4188d8f0b49f7e51aa3b91b364591a9b4b9aca3ce4d02203457870c9bca5549aec57618bf75aaed765b695722f236832efb55cd415c572ad32d14d947acdf8ff0c45f6284d868d8188d93dd84e598be91aa5d054526ab95686314db0f9fcc74976b44d55a88ae24355d5f42431b6baad1a46d7c46d9488d3197d9e17e86e3887a62ba79f6a73922cb376eacaf34d9f694c6826cb9398d771e34fa27ef40632bb28f355a4e3908947ac2b5133f289a2d2cc542386455966c2b0ace42c5aee22c8aadb36d16ac75c6fefadcbbe1d45ec6b34a3d663aa266bb27189e6bb5ae96bdae5f2afdb06e9b6fe3fe70f))
(pk 9 25 0x9f3fe08dbc25f04731f0ceb8f538eaee233d1584fbd6501ad7989c7b76c36380f27e728d8f9a49f51aed356328184ed636e994e01a9dd557a7cba342f99ecd49aeda5a60f657f2c31815369f9e91ba22379c175ec37a37c3bf2ecd23dab8b0b5bdae6fba9ddcf361815ff20d6a2d8ee76239af63bbba8e6a92ee92910661670cb8d7ce539b4853d6b497d737ee9cd3a4ee806a3ab39e6c46aae31f369101baa6ddc77d795666a0dce5380e5c1645d7e77fab1cf41e6bffeabe90469aaf3752ab5ba586bb1af1cc751468d7bf1ef3791a3ba3f7a3d37ba4c60852f6eb0eabf00b9cbe3f61b4c8dab046557ae0d4576c4779b9cd6d32fba9dcdf70bbe48e2dda4170a080c83235364d2bd9eb59bf2ee5a4cdd3182c9bc329f5c9beb157cf2bf927eecc1befc5bd4bb55d36c315dd4fcaa4f6d)))))
(pk 8 28 0x9da664fd16aabb59a3c6226bbc155c623bb5a4cd3637fbecc9c5a68b3f008fb2745411d94dc6d7bb285c5a2e56eb18d0429d4d669dda950e65f759ef3934df6ed0fa4e77d7942d7905f4ed52252c7241a3dd620dd74fdd01e4e53997149bed95a8d4ab1549823bac23318fcdeca5f1b5ae2b999a63282d759a544d975a5db5d17a78456caab96fdc178a9130a9ef159a8dacad766bd12e6d6daca2f69e313d1cb35a72520b5eeb05254d682971fe9a66fb3d7f9a7259b2c47e771d))))))
(br 155
(br 151
(br 163
(pk 7 20 0x75eb55a94ea9e0e2da10d7aa672b3ac9ba46b572a7f08e70f83c56c6875ab580eaa976307dbe354d87cdf52ff8dfdbf53aaad48eab26c4a88b7840e647dbacbbac5f94b3b40e91d4eb1719a9f8d556a17a5525fecdf24a6546cccd07ed7ed55fe326fad8dd0a5a860b1a03d223f8743e85208ff64978348e6fbfc5f8cd91ceddd3)
(br 93
(pk 9 29 0x10493088fd9d4f332d95f9557458d1fc77e0b4f693de63749065c3d9a8381f99ff851cab425b76e2663be2c88bf08cd47b2dbfd2ee9288e1bf5a41a4d8f44d2db16cbaae4a4cc99aacc66a7bd2e3ee96d95c4b9bae293a7047174a7597faecdf43704708dd26915c7f4be7e43f375379a18549b53958ae6fba83f5697ca7bdd2419a56703f8e65a2147a5b851fca797159ef37c7b375d4b10d981f8e5da241a42c759b7deb402a3ba2376ca3568b04637d33b72af1bd9c236896708dbfb220709cae0f16efc362d9053325c46b5d241ea8b558c7722d54470528f537256ab6d8b62dd2073091dbb8427a708db991c41803453392e0f4d866b12bacc74d00a8b3bde3ba2d8baf60b10bdf8f6489a2c15ada5d66b56556db3dec73d8348fe6379b4d6385d5aea12b331eca666054835115bed1a76641fc1ef30ffdaadd23f5b8e88241a71f1929c656c832a2db1808d6e0850e995d692ff80a7ebdf1c5b16e087c3a92866957ffd826cc3b18b1d66320e0fd581f5bd26d)
(br 203
(pk 8 28 0x381f4fa71fd662775aacaf31a5c53f0ae98463b14f2eb43a6f8414bf38ea67c44db7d2e22e07699ef48ea7522ab324b8d3c604e3bcd152d82599b5222d2ce3f48776a78afab7109230a718e7b2e91dbc677464e157bef2e8b5c5e82bb9f4fdf79c4336476ca3da4aab1ae09078da64ce48c2807bef3db134f3ef8d662fd15698edbef19db2ca4cd67e267d3c65a60a622c85437047194cc231da9cf4327bd2508c76a75b5471f11575a12970098db6e74541fc3af4c5d248429be2bce34dad5db9c26a9c63b4dd45547e5aca076b07d853169eb30e8f6aa077a6b559b420f108dad954e359d9293de48d56644978f4f21)
(br 213
(pk 9 30 0x6baa8b388cad0cff9541db6ab0260f52a81da9d65ae907aac24da09b31e705571d866db55bac233283b84fe4376fa6eaba88c5434578abd83d4e22e756854331a15fb22c0e6539ec9be10ac46756a3b2afb38f904b13ce5cd21989d047c329306d8e4858d33c48da2efeda8620e1fc2f0cedacd568d1bf9903baedc1b7723fb9ca56e5d23daaa6c7c7470a2c52c8daf6b45b360af09b0ca5f53b47f2ec3c2d36a09ecdca2c1db618d598fce73dbc945a3536accb3aa0774b6d56459f907be69a759b0262f88f6b773efbc3f7f11ec0e3f356b252efa88eeb6d55567bcefb8c583dd222b74b7e45d7b1f8fe517ab88da73a9c5b68d45aad575508ced310d5af9c53c947b75d988d77d17bef16b9c254ee1559a8eef0a890dbde5d15e1ad69b566eb7f20fd5957c45bd562bb0ebd)
(br 223
(pk 8 24 0x1c1a9614b084c3fb2dad4daec0f27b201821ca591d2c9f943e7b722e1b8d47c82ed0ed943e17494aca4ed1db0dc56f41a62d339a15b711907a9be523c25b9e83c2eb347bd2ea075296e4e12c6b296406437ea090841f0445ad05c0641aacaf37dd4ffc4e23b533c1494567bd2eece6257eeb0380704da458f78ac015639da4ec9291da62b1254dba601ceb0bf9cea24369341b588b71c5704929a27384993aeecebb616936cce27d8515bd2a7d580ab3348ef8ce311b4f15b83047454f78cd5cab02173f1db8bb5aab0475e5d4ceefa8b1c775b648ee32ce241716defb28d)
(pk 9 34 0x63ac43db31b557515a6ffce1fc4e36a9dbe19d32ae140735ee5b60fd58ab9dd01aac5bcedb2dccf0bd9289da41e2072095ba9bed353f18d42d3847dafd87b383a7209af0c9455817d592bad14b22ece3f0cc7fb749bec922a447f6369cb607b3cdd7fbacc67df08da291e14ddfec36551042d170ed96dd0a6096e3b8a892d3810c13d82bdb8e9054f88e1edbf648202a2c8421f638aeb128b8055b9ef852ebd9a150eedc7b454ed37dac35cd215046768751533d4e6f904f6ab338c7823683c3a35b48fc3edb25dbe7684608dabbecd2cf3c39834c9c95d29742977c92b59f7043592ffa4737c5d29d050dd0a51508c766ff5063aad4a7829b55ba47ebb00aa2ac32ce91c5751019beb2948cf73a675392975d31c291e9c76a09dbfd6ef4018d5ae08cbd6bb3755ef0c7f15c6562df86b1f6452f68bccf4998d6e619fd686505866ce63c98485e1fd5eceff1d99676cc705d1fab3cd25a20928e63ec303b4f1fd2920a9179d87be899ea054104d90eacde8e7f32deec7f25fa87fb32ca521ff6cdb07129df865c7377c33252191f0bc4137c1be7cd16bdfb46917))))))
(br 145
(pk 9 28 0xed4ae7092917ab268bd38f8bf6daedfed76a633bdbef0a5f01576de64320346b1a3d1d1de1f2d35e0a5fb720eb5511931b1a5631c8e0f83e5fb7c7a622dc84c7ea0f81fab756dacc648b5b8e59e8ce21459da11b5e19a9e72eb8331fab84b3adcbf332dd331ec76459aa5ca583f056edb06dd71cbed633d2e0fb1d661d77fed239161db71ae6cd7b7c07ff1be6f0a02dbb502f5f273ad4e3effd4e3f1dd0918aadc42eaf5af17e82e1192cf1b81963159be0f7db7deea270aa369e8dd8da11584996bccf53a88c651c5bad2bae22e5c9a3db6c8b3f97c63b707fbe04b5c7d42b7410a1583907fc4e09047158908d1bfd9e8d6f345ad0f74361826eddf33d95fe16a3712ca7e0f15c4f8d08d97f1ac73731670fef6512012ce658af9a2371f1ed2a0763b6c4eb741117709179415a85747f951b8f6b58619a541f972fadddf6354aff00ab340e0f938fede6bbecbb32066dd99b635eb363acd8eefc1f03f1607c8a662fd2e2722f5c5bd245a66b2069577c7657ec61f8e8145f9ac100e471af8b07d048b98dbfe13ec8241a45aa4754f590792447b038239e83e56d65f22c13bf4132234d45b17d433426d)
(br 154
(br 131
(pk 7 31 0xb5f62fd15db2ecae31518ec11cbdeba0122f5c067ae379b3434e9e314ce48cf5aea3234c7ef8f64718c0545a02e3123bd17571dede38c496a4a03c31680666019ac398bb324a22e9533426272882d3a62a8961b29a73522ef8ae6f22dfee25b15d2bb62d0154f34e091766ab9ea67fbcfde7b367bcdb75b0c745a6b896d9b7573f1bd1645e5e9)
(pk 9 23 0x9156c6146f2fbbc098b55a556c03ca01f5acc31c5aba7745702b8ababb33d9567df0ae6f01b5d66ab1d20848aecbeca31f11be17ff80bc24647b0a67e6853c5f498d04274f0ec630ba64cd5d9284a913bd682812b4efe270f195d6f15ce25a06b322a5bfe31d5a6c45d91d1dfd479b5d4a3da4a5f5bc5e51c58c3b23bd07d76cd7507f5c3d9a691a89adcbe126332b318de833af5d77d36db119647a138e3d5ad634f0ee38c80d66dfcde9b18f6da669ad99c1f3bc75a9c4d1257aad6edf494395d853ae0a662d19001318db2ac9ac3b4e62c48cfb704bceac572eddec64584dbbff1378b3ef1c2f2acdb31b88aefbb23a05650e83b6eaeb5c2525b31949bfdbccd20f802c71b0512658ae030e9bdc79a49aee6ea832dced9eb851635f194ab331f11acdb8b08412d319fde3d04c58c8f6b304754f4cf5736dc5160245b791b4587cdcbcf2accf5d4de011eea877d195ceb366ba36aaf315cf47407bf))
(br 157
(pk 9 25 0x7e9cebcd44c1e5f3d55d26a44b652d2ab726e4aa102fc40e71b7dd2afd055914aa91296b40bdbbac7216edc56086098e71b4839543eef07c36c94238561c96ea84bd14e92a085f0c66d5e3160f9c4120fa75b8e504a5872f5258b01f6f86689a3746d9a91fad4211c1f9b1bfdfd720add8692a9cb536e2a445bc583b5c11dd220c5a9d44f4deaaafd563207ad4dba411c7d42149296efc1ea96a35acd07ebf07e5c57e0fa7496663dc329c166cb34d9eb58b60a0e29dd295978dc8dcf4af37cbe5b4bd286f0b6e051b52ab73916aaa54fb12b303a6f7e498e5466b4aadfac6b07dd60936d521bcaba56faee2d5ad48aed6e6a078517ee920de63f02f1459678e8d96eab3daafb18e17db0f3aa5b9777d641b558fd861fe703dcf2a5587dde053788357ad16b17487d56c306cd23f0bcab36b7e3a358d76bdf94e6d34f7a35b5e371e8dbc6ca6f34f2da4d466b495946d5a09169b4fc8364d76fd94c8758625eabbcaa36839e606158dac8adc3a3fab16f3956193685f8d)
(br 166
(br 158
(pk 7 16 0x2730f9c4d157ec2f7135a666b36f4ef1dfd24dcb8cf19bec3cd62b644df3674cd2e19f526e8c61f3b1c27f4c587693d29f6267b386973bc17b1c6d468f497e2ca69bab294ab749ad3b4e37)
(br 165
(pk 7 17 0xcad3dacebe168b8c5d553d7cb425646236a2c175fa44d3c7246b8d36ff13b3c5f2fc623c5efc9757b0a70c131ce95aaf6c355a2c629b05dbf35ba819041406417f82e8bb84d65605ccbbf5963a9cb6198af274b99eab928be2f85d9a9774bfd0637)
(br 95
(br 205
(pk 8 23 0xaa0856234f49ad26bb61bcc6fe7411bec9543c83a2eea33cd456d7052f81cc2a2413bf2837294b60a2b3857dfe2ce6ac4710a9ac91b7c6a2b92963ae37f45d6b8b8c6befd04f4b2c7559be13c40eca605f84cd0a75b52ace183250472f9c9d252ccc17b6f3cf4f3504b84134a5aca704826befe4a748472fc9cdce7a77aac761cad35e1469a44be66934b6ff18d4bc4d6e938d7e716fcc60a4e4f)
(pk 9 24 0x393273b7ecb6b88b8bf1b5573cf4f0dabf88e823b0c664aa25c2c36bfd8242116b42a9b8ef03af63eea85ee955996ea90897f30baa1aadae072da0b5e3b2fd741263817135ed441209302ab6bd95eea95eeadca4c7f3334aa32a7af61ed76bc77ce1af6a2dfbcd244af61ed7a210e55ef8a53c0f5a3b17e118c5bf4916bc5d19b5ed7caf7432ad5d65a0d28e5202a48b7e24239b95222157198c56c32d8460ae717eaae2c85be5594eb46d557a13c146f1589ec6658c5d21df15227137a8e6626988e40a988fc4c955ac3d0cb182a42e35ecd7c169a0298d0556043d26b6f1f7c202e9debc5a63a5a44976f9a7a4899a147b473190ecbf0cb4d02c548b8c8ad079ace1eb38609e98ce47a2da445fb0d9a08562ca5221737d7c528cad0476193ca752a53d2e0a6f9549e5289d2ec63b41e3641241aac76fc4e09c33d7524c725b5a550bccd6b386ace179965eb0d29e59a208e0fafca72a7ccd957e4a0e533928fc3373b8b5))
(br 88
(pk 8 20 0x1235bdcd54f55d458e0ac2e357b33190c5ce73f1b1c066f0c6aed3c52225ed529d5ed680a240346234559313e6f524cfccd38c4efc183a7719aec9696515e24198f463f6182e66efe19a89dfd25a13c677bac64aadfb588d31056b8016fddb4459e8c7e55ea79926271ce207326cd2a76382b5ec8a553935488ac14fbeb3527169c71c17359676fea3e96f85b29ee1079f72e60c022696c6b8675c522d17fcc9c02f2ff67e04cbefc7a76b846456b11359a37fd78af8d29573d1be565f7797e5c42351ac4d4763f452dfde7d200b7e3363)
(pk 8 23 0xa5aae2c315954c9df6f2cfd80f0170b58024bf9d194a5a579066b4bb0c72f48d94a023b5f19a022794b554e52990cadea009e78fd23ae94909ce5b6689d863f74f983e291634ac34bb1eac326bc5677d2c6e4153828ac64eb8dc3b6ba422ddf8cd0103afbef222a8ae94b677a5c06c32fb7f13bec6fd7e32e955803d633169e7ce77cfdbf96cae0ff9c6d3ad054edfa6c24046ba37516bd46e4deba363b51bd51da5637c6dfb125aa68548d107c257ba5f65f37cbf12f337066f8e54ecad7aaa674376e4d0abef88acb6a7ff13b0d94a741a6de6cd550784bb5a0c4995be20c6665158bf37d2ea713af9e62d46a6d1b9e933d50cdbc469c44d18de522f456e33182bcc33e918eac20e5d33413b26b5)))))
(pk 8 31 0x758ea2dfe99b7207708c8e58d26c82ebfb529a47eb35589ee12fb7233caa884df39247320ef7cb4abc69a938d44817a6c5b1d13d4416fad628bd25078e925975598c0e7f85ea21ad2bee092eb46a631231990d218ed80564f448ae1d7f8020e09ab7982fc6d52ac4f713f2c89ec718a36e2135af87e1929457aee2e12fb5ea74b8b7cd4bf66b879d64f45e25878d0fffd430ae0eb34d8fb12eb2530c74dfbf17f4c66c942bd31f87fae2df125d8cd7495b63a495a6d76dba472b34dd131b56f331ae70716da7045535ebb85af03b1cc6f1987ce27accc335cb804d74baf89a3969890bc6e30d278d2d804fb326368bfc178c7aa0e5780cc6efc4e1d9f71b8ea2da6efbbca1719a5bef588fcb58e59e15094589e146d))))))
(br 162
(br 151
(br 165
(pk 8 28 0x73bebfc6b668ecefca5f517a6e8debfc88c8c7bb48df11cf4d52dfbcc8bb9ef65320aa3705fbf95fb3c7d499ef33d94e91148fff084730701d1e7f4f8234c937caca6c84ee447106c747b491f9b6e7fb294b3b4fa8f16dba5b8cc9bb22703b6dd53e5b878179b556af2dcdbe7334ae57e8f328dc6d972c994cbaa5d1b81f7e0ca3c6d82aa440e4ceee243c66795ea29fa1329b28527d9a32ff53f26946e7d45d382be516c07db01f1c94f9c0bffcd247c99ff453e1f72db8ee1fe85d4aecdbfc6b8f329d22640bc1e6d95)
(br 200
(br 146
(pk 6 20 0x3d82b1e3dae8134dd914e6352b296a11acf83c148fab8c9623cf1da8f60851e97df891c6d3663dab06449acfa97311ab9d134aa5c56ff3eada8bd5d34d6fc1b197dc1)
(br 104
(pk 7 17 0xd69347a0cca0f47a4ea863bf9275f927420b80c023159b91b8e6d65a796e172688deec14f6341e99c95f3096572f0c8fab03b764e0fbed1ffe09d2e321d61c7aaf1c9b4a60c557284d970182ec30247d2e0d8752adb9b7fc1)
(br 168
(pk 7 22 0x1f17f1694cdd127a8dcee00b5b8ea8c98e7a1980cc1b8cee0e039fc320aca60cee6b1aa535b5e7d44a8ac65df3badadb34a4c493432dbc31eb8cdce59b7fa8c59489384fa644d2ce45853d71a8c13947bdf9b7f61fe7c4a62b32dba7c7648e60c2926064db6d4e8f6fe037fa5cc9958e9f0bd9)
(pk 9 26 0x1f6ab375e659ca6b36552ad9b0cc19a5644a666b191ef504b2aaacf263d1983fe649fd825ac5bbb2bc62050fd5957a93999b116456a75b8caacd66ffcb12b825374651a7c9c01373548d7dbcd66272ad5b0c4a9ad67a31ed5cf32b8278ce3bb418b13cea9b9b2553d82825389d89b3b496ea37bccbc62426fd87b2c89375d70cb2022b89f7e29c69bbf718d7556d12fb15d231a8c9e9a526dfb0c7f5d91ad3c6206190cdba4c574e626bfc4eea4a6b33afd8fe0ff567cb356107460a8dd56ea0be1ed80a3d8f7d5121384cb5967a8916d13099870dcdfa53372ebe62b8d2eb662d8f67d2428f7987e5dc6235e92f76a313aadf603c728d8e86eb6bfd90ba92355d76124db0d6495abb591b9fc572ad7612ff01771bfaba4d94dbf957b70499383998ad3e5524f4fa70cf50cadd3e99b4fdb3dd55e19577a349576fec55123db2bfc4eab4faca5f66eb0cf45fd95191f663f8b3a30a778b))))
(br 180
(pk 9 25 0x15406b337f7db6c56d27dd965284da07036646d3d7dbfd76db1d35bf15c9be76a6423b91a76cab29320ca0e9c6a36e9e26daa9c0846236a2d4e66a8b353b526f9c653e564794ec84c81c56ff26f834f8233ba9e3d1905de76fd64aba703166369f7576a852118d33e7b9501b8dc59df5f6484234f8daca03038ecb3739cedbe5b5396db26ea799e466526cca36ad095d89da80764fb8dcc757fce3139672dad386d2da2f657dd083e640386c2d8933bf2ced9c19361f327d15adaff6d9b6ab79c6e46fce313da9f3326d1b96765079bfd981d653eaa368ed65207c2666654fd4320b63753d9e5863549f3d955a92b16ead3d29329a9c096b0182f0488d1ea75f904f9b0c2ebfd8e64dbe74f8fba77081d36a1191ad5cd67daa0cb599f9aa1f136d6d494b9c6b03e0e67394f94f28191756d3e6d01d646d0b955f62fcd67b82007ce762cffe8f05d0a513349c1e0dc3ee42a765344deea6e22edfc74d3bd50775403fb91c4cf7f34bfda81f99958eeb30e61adcb1f57462db078d7bf2ce57b8b591ad7deaa8523a69914e9bb7f4a68f26f7f94279fb7)
(pk 8 24 0xc35289cb6b337e642dd3f382f69e0398a7c12f4f4d375bf0f89dceb2f754eb47f38c65543a3b657bb04826ffec6d1a9e81cfb9554dbe708cf673994c48547852fef2215ce8dd76128731edb6774a9da7d159061b84699904669c2da327079499f50582aa720aabc99c6edb5a3ae505c36a13a5507ddcfc8a3db3e9dc06658bc7f2bc3f6e59322274cc6ec15a3f9918f2ccab0dee8b6a0ab74331b8776423273f754e634131aecc6a2ea88da1b67d3312411920ce6f359a6677072a817fd8244f64062d0db6edc321f01829aa0a805ee89c0e04d4bbf69))))
(br 163
(br 168
(pk 7 17 0x53910d3aa9ac2304dfe02c1bb7f594ac8011f0508d2a51a12ac4d6d1367ce7e1023359f5178452384829e83c9bf61a7fc1155970383c15ba35321ad645b5a89d549bfd860bc65f6b69e937dbc68c19cf8d197db0cead51eff6d9b76d2acd936176fe099f05cd)
(br 204
(pk 8 24 0x1a81dae35bb529563a0081c7fcdaac31341d8d8ffab446b6524370f6fef742b53e35a69baa6b35757d81d8e3f856b63ebd08c97126184b1d48a9d2635d7b4d65d5a7dd8e1279345a640708dfe3fe69a66b566d8e86a237fbdd668751e9b81dd47f7736f1b6d0d4466f6b8c9ef1a8ccb94e325600cd8576497ff46c3bbf38cd637857479cc3cd189eaad64ab6db9f1a1d0885c0ed5b6dfe22e8db84179dc24db15ad9f)
(br 213
(pk 7 21 0x16d6b0fb5b7e35d12ec46ffd731b4892fc2c759483eb21d08fecea4f18d2dbaea23a6a7c6a56d67ac727c9e1197e4d84888df95c6c6cf56e7044e711ab58d516b0cce7930b8544772cdeb3a8b45d1b6fcadd5291bf97322ec0db54fdb58d77)
(pk 9 30 0x25eda3e91f9a3fabf1f05c3a6dff9ff440be9827dd1ee347dcdb5d2eeaa19f02f575f6320750d9a4dcfa8bdd1358d33695511da2eafcac498a57f8adf63e8999a171af6e6cf67c9f5f04a846b9b6fc5a336a52c79f6a5070acc99a7fc5e328f0ee18d4a58135734abc25576b1dbf4dd8611478cd39bfb874c3537ed625f6c68cbfc128f8bdbf87553dba53b1c8fabce0969c6cd7bfcd4b5a786b553e1189ed691c651b0be9103feb86c65d51ec363bb89b8442edfb1c17a367a1556d7ca7d3acca5a867d23abf253daf26b1c2eb7e0fe990542e57e5b6bb1da7640be2f0274dba2aebda67adfb1d239ba14fbc34dcd727eaa47ff3fda69f771b908d769f6ba183593d78e954d3131b34fdd16dfbc1f0a1754363b7e05bb21b88d3709bfe35f74bb6e91bc302f1dab96d3dd0e9e836d72dd5ab15765766b096bc9335db419f08c8241bc713713b661f51ae2f04d50777f29ce326b7f46db73e63bbe68f4551f5aa7193771b91))))
(br 131
(pk 9 33 0x5a720793c392d5ba0a8d4899b5fa3c9ff36fd8ec31399a51cbce656fc665bc5e01a9eac7d666bed82b29d5d15d947a6761b06039b5de6c474ce2715b8c22c373cdb1a4ced546ab26da6ada3e4a41b297af1565a82a73b5af1f5bad8559b22cc88fad9f1cacd6ee703da917467d8e8506b46b4f6bd46278447c9497db6951c94b3b41b5515cba84e3353cf9cf58edfa8546b30507b6c1d238ab15f3e56e0d238dcaa9292d9ef61a88bf5a0310543cb6073d8b6391756f31af96e364249d1b50ad4615489e60fb1eac7220d3f364fd7e4fbd07e8d05bfcd19b563a4cd3eb773a0a9148e335bc2a8d36110adacbfb61af34d4cd91e84f64d8a7e705fe458665a443345e275a036386d7380d9e2beed2e3edb4a96c0e52d421159aad6fa66d8ca1fd7882b429275f937fbe7c45afe99ef4ccfe4a916aa2f879a4f566c848d5188ddb6a8bc5b5b604cde311fefc85d0f9ea2f57e76cf9cf64a27207e7dce8bdf66eb1dbfae93eef668b4726a4fa2df6c6e6aab5c3dd0d58b53e2a89a9f6bad53b5970d23f8c42246a8daf3e45ed851ba3a0743daf3d2a80b34621137accd9cea9edf9ad36b76daac0673c5e9a53)
(br 167
(pk 8 25 0x37e6d80e2305593baa7c58174c54fd323eba4e08dacd3b703c27cdaa99bfc0f16cd70f08dfebb2ec9cc8e57d05edfcb7972de9c7da446a5f4bccd179bf3aa368bc4a889eba09b1bab1339734d6bac99eb79b1fc558f1b44ec723c6d13934a7bb3584e3ec6f9cb6ade6e8d266b5558927d586e59a6ac85d07b848d019bc4ebb35df987bf8b6d227fcd1f048abd58d8db8d0739a11c1)
(br 179
(br 142
(pk 8 27 0x1572ae565f751ad2907b5e4425f82b2d6b373162546a750c6c6795c06e2d48b7916124f32cce158181f08f29bccf4e7c229deff813bf9b0247c4f0bc97b304bb86b4d81bd78ad511d4e9cdb945996915ad31ac3c35adea4bc166b976d29113f6c669353e91c3a27b4d17567d83dbf159e946778db845781b4c28069555f39ce59a9cd7458eea28cfed91b3e8108fba8935f420515879042f03e5f9bd66f4ff278d78903a137f96c1b4e669078077e07836efbacd801e749a541b1a77e418271d66db5b5ff9a0522f36acc1bb5e0f16c469f4150fbfdd65ea8d7b5add36dfcaf754fa4d4e4f84a883c4f53a4dd6a98eee4ad989b5bfe0ff381e9755d91669dc10db4fde14c6d580277a1d7)
(br 168
(pk 6 16 0x22caaa7ea4bb9d6bfcafdce7bc25b5bccf29e892f6205553d34a7e361f4235b4198396d9bebdfe7afb60548da440562036537b9cc19cf8e26b7e6961a7dff9a3edb)
(br 157
(pk 8 20 0x7ee5a55db4585fa3cb43ea182a65e703f95b64e66efc090f6fdfb95eb35296cc698844e9f05e6d285368f09edeacbef32b0c36ca9bd46ab5d80c4e61f3e39b4832d9eaca436cf83ce0dda67e57c2fc7c03fb07f2b6c9483bdb5ac8353b0d3620f2aedbf6dbee661bd4ee5db523023e432e26c6d3d00a9163a8890f5ad2f5fa8df64da4f9c8f0bcabb6a12aefdba14b6b256ab4f5199e7ac8a851eb29538a582b362d6fae1b4f58e9f24691d2e23c4e9e0f73a8852d06358d73eb7578f6840bd7c5787883975a2ddb1ce4e97c3026a8af7f1b)
(pk 8 26 0x5782db69b5e9ae586d17493a2a724c17b4f34ebc3dfe1d1a6ac52cd6a749eb8bf2b55697db26f34f3291030d9c4a62c06b472a3572afce4687b5755121f691a704e9ec8546ea2aebdae291d78935f458671e9813579c7bc22d9eb4f37ed2dfd1ec363b8cdea3cd286ca6e8ed9ac6b5d1ee70fa45ce48c729f4e60158b5d8ee5872f48d719bd467746bad5b40cdfdd9d6672628c99579c244d3d6baad2e99a8e6cbb57e6466c258e8b53a8dd5dc2dc6a865b135863744a88dafb657f84f3ebb2672ed703cd797eff7d9afaa973d6bbab4e6c8f4bb7f009ebabfdf6c6b0d760337b5dce27cd6b04e6344b4ceee78d83c9fd704e39af3601b5eaccde139d565c117e1d7db8f89bf315d448856526eb0df626b1cf47b1b6b94b5083f4e09dfa4702fd307acd2adb07))))
(pk 8 26 0xcab5562d3f84823c4e57fc9969c9a602248cda8d427383d96c5f87d269bcdc8b5d44efbb0b42326098bb69a677a6d238f6ab5dd4f30ddc5b0bc3a16e4422aa9b7f9dd17b6c2556a5654a62d02e94283aabb45b843f269b023d5a53d76b36dae9ab2de55ff9363fa349322e45d4f519629b77c89afe4608a2d5677b69b74a0b69d365620e2d420325301fca1ef43adb55a3677269b7441f1fd9ae13d1b49e7c0e70875763f8272fc1e898edc23db297c3e07bd2ae683f4887b17e573e0ec8f6e0e8041b588f6d781d1b37b6c6d2d9299dea20bd360763ecf2968d955131d9bdda07b2d7e551bedae1930a2b6ab851b4a609cd0e927b636cf87712db01a132532da89df8e45f3c1))))))
(br 99
(br 168
(br 110
(pk 8 31 0x63802aa99a5335ac8c96d8d76745875a65eeaa0e4a686e8b5eefb06f1ca6b4f2884273cce47ad96728f673ecca8cece7eb3ed0b70c626b71a3499a377bac6875af69a36b23299d2eece1e2af1b0d65338fc22949449c8d9ed0ea67544e4a4fe767266198fe908ca43ffdb886534a0907394825de277ba03d1df86371127d25335698ad1b8cb519540526b1234b3fb4253719accb2341e97e3ce46f0c7e27cd237056328dd7bd10ed7b8cbfec8fcbde8fda3f8744f361587faad333dd9c7fae3da8de8bb3956cb5d1b1fe7c3571a7d620f1d80bbea318dde77c9ccf1298ec8df119d32c4b3ac8e936342bc66b192cd18c4d59f963fb4a259b1aa37272e8bf643c40db5190551c5b231eed51939)
(br 100
(br 218
(pk 8 25 0x116e73cea94d51273e336a2648d54626ced703f16f3dcefc351f73af715ebca14e689853728b3223c6df686cf4e35b70ce3739c76d60cfb459eddc9299eadad73f37ee33f8c6f105779c6e78dcaa3f0fe2d45c1f929a3d4a0a7b2945c94b8cd60d94d61c5b0a9453337e625353e3fb4d1bb0dcee33d8d835a319459298d917ed7391755e6dc8f78c6a7af34da5daf65718ef0c48583011ed633532a9c227b7b3d29133f9de4843e4e64cd29e45a63ba667614d84cc9a62dfb63cd3294768f193bd8c7f2deb9d61f84463e2e155283eeef6a532963f8ce691eb2a2e5db43bee5a79c9f95508b29ad44621b7857ccdcbce2c8bfbc73daaa3d3f5b7dd)
(br 204
(pk 8 24 0x58808ef28a3607991de991ea68033659aafb52b23237cd77cb69fc6af47580cf8038d45867b92af98ca7ca683c46c781080916a2e47b1ec4f38dc32d625359d467a3de6e71ec810d12c98fcfc605b9c65974c4a6b2c773e1fb4d34bef639e9ad4646af7373627bc2377367da592b6345b59ce3c63146dae3dedc92363c6ed78e43fbbf7e638d77e49102648c330460b1599eece5b49c7805aed78e5f66d)
(pk 9 24 0x1e6fb3367ec5132ca8b94d27d9404c2a7daaa2aeba516293b289a7d95e7b91f8c881d238fe0b22153b5ea5dfdd63969b2eb91bc788dc66c7a7d4bedb128b8fe64e2aa0adf9918c8460fa94fed38d894c07f6fba32371aa9745e3e5518cf9676528e3655369b95194b0b29153bbc6af4aec8e00d09a664237ba3f8eeaae2368c851aadbd9cf30149d514b3b9b5908fe9b1ae9e1b5ac8d51b0cf462158bef33a61b58e143163b2a4cd62ba20cdb4f5455567094ee4a3359969f160516c8b9f417c67188ddfb1da7d9f69d8e354e248cd48d25cc5c7ed3da469b4230dbaf508e46af68503cc9c5deece8dd33f382fc72cfc8fa4711754fe45990fe32aeb23509ef38cc7015d334c64f7b8daf1cada52d94c7b3e563bf6734df4328b6bd1e9b8da7bdd9f1a73b4cd3e2c7a2be3050ecda3df756d190cf676a63b8828fa62c84e233339ce8d22f4f0c68855dfee516d4dc9cb6e41bb14a40745fba31ccb9f4cf74a2e6a327bd6386458068ccae7e305fbdea30519b20cc5b727e0660e69cf93fa799187c1de6b51af59b7dacf)))
(br 112
(pk 7 25 0x11e559311e936ceb42279ee431d316b584a7470cefeb95734a2d4d3e31f8ab3f2e798e9276432936462dfb402a49ce67bc94d37056fd2e7b641092ffc8f70cb24e5a5189080b8e8994cb47cce2dfbdaf31d1af9f7b414d3ce51b9ed48cb6a8948d744a2dff9b50cac9fd881eece32b2c36b987267b5ac027b52991a8dcc313d1e7)
(br 104
(pk 6 18 0x1c42ea3d9bed3ac7c4e65e386060f123a28b29bed3bc7b71ca55a324e45d53731b9e7df3cd26dca371947aae35b39869994d252d7499debdd5404c35b074f3aa8f63cb87ee3f2e6d)
(pk 9 28 0xca5b711b4a2e116d6898fed0429cc1bb12c6453c00fb3d1eb478aa94e5c4a7fef7457fc5de33cc806f1bbf70cb4a477f674e6534b10da13196ce11b2d8f890ce66ba53b11c5a694ebf7ee97391c783ec1894d464e7c4e639fc9f31ef73dab687de6043163fa377ba3b053c5ef2fbf42600636f4bdf1c0dc84d7ba37d71ed353693e643ee28d81529a37b11b9b1b20cd8bac0e3f939167ef6b92959138cf7b433332526260ec406e2c06e10a4cecffe58c6deea37a22d07c215effb9f84a6dfc6eff47b1d6d45947dd192db4dae3689c7f951e64a6fb2c47f89055a81b79cb9d9da71b2ce22c361f30677a26dc853da1f368f6f99937f1b92e63529fee3fb2447b45b74ccbed237ca60b44d38d9e7b907cfe194f9381b971fad053c5545ad591236fcc8e8cc18b54d13b8c22fe791b34020fbdad782adaaa8f0156bdd7b4f38dce463f328f0ecf87f2e7b5299c4151bc6c84f344ffb59a1f5b49c2bb25195323b10f65f687c0ab3a371c9471cc6afdaf129b5644f29c6bdd48a796d1e274b8fe1fcc8fd9a19b177c3ab201c3)))))
(br 78
(br 100
(pk 9 25 0x5131f5cd74c9f0a508c8e44f3536aa9e89faac77f2a2b6aed8d7b5369bc6edfb0f9f235402a56ba6d1ba6e60c6b3302af844d3cac8ba227899cdf8809a8b8b5c4698993727ad66693cbb1b08e347b4c41546e591a112cea24ce04f7ed33de77da8d5e8f793cf6e347398967c309ef6e9ecf3720f02aa9889eb213f4f2371bbda33f9cb6e354467bd0e5ab19943347f23426f6bed5d3247ac108fc94f5b1b431c6967510c79c69e326bc8e2ccaf34dc3335fde6398570c5b1f58d8b619a8d7f7a8acefcd700cd954f67ff727c2be26a6351bdf8b3853d1ed91e8c9b448e89648db6b1ce23ba59c14d491b7e2fea9af7b74f1ac9e763e4e669f11928b98e0299cc669cab0d76d3cd31c805299e895e38d1ecf817b391b71042247769f439c6eef11b553217fc4d3d1b8b077c728630cf73ed22c4feb2baef1ef38fb56d9f389c8651b16f727697dd6394f9ea6ed7ca8025dd53dedf9962ded4dc72b687954bb8dc6e6e5168df6c0a4cf1b3def6adba67f)
(br 110
(pk 7 21 0xffdfeb3be523c4e215de3bc210ffed051971356465adfac5ed4aad9d6a69060367d4ceefaa17b3da1db8d64642354646a69a7b54ce5b3e06d8ffc8eff230f166f74ce0b7393e4f1c8c92a7f426418299233646e32dfd138a6f0d8d)
(pk 9 32 0xf189068dcf40d8cb0f133f6d127c21478d9cc911f0647f0c1b68ada4a68dcd67baec6ad00df357b8b6361d145686d31b30f4b55f80e7d867bd7ba361d7f26ce0229a69d16187c836378cd3129c5bbc6ceb3c7323020db3f58f8c8dde4cd92200c6e3251078ba0faf9b9c7288424575d9a0fe34c31d1b5661a6c8d29bccb31d1b4d3e8b0ef7e70b43cd9d666463687509bfd7befc3157e7bd1b0e62c5701b8cd30f0770d2a07b67639de7f003c3196fd099878d0f3231fc06e9f59dd829b3f6d1b462bdcf48d01bf94785a0fb6ac8faabbe657f3bf0eb1d66bb3233bd2b621683d760fb8e68f3dd744e7c14d682ac8805df69874166cee71b3ac89ee3c30c87402ef97da60b13c32d1bccd91d75293ea777cd6d3644162dd7008f8af623670f83d6294cb184c38d88c484cc8643d5484da9a6b4d327b9c7d3f94e303f9e89fe3679f2a9e94d592d00bbec8a2641d887186c45c62a35d3406a5738479196d239ebbe9bbac02df87b2b0e578a9144c1ea52ce39644226b08c3313d760b4a969c8cc97cf45adc8c8c45735846376fc151e46ed3644d43abb44c7ed7ff25373805948dd44067d08c1617494d9417db660c42eb5c3eca5f9f34e135db0c1e7f9b)))
(br 87
(br 151
(pk 8 23 0xdf8c47dee8d66d629f2549cc93e6a8735105a661e1aa34fa8f73a55909dc4e190769eb252d8c1d8ff5867fcf4ff0796d652122b4ba1b82c76998773e0707ee7093b53ed4cd0f39c9cfde6c0e4fff8f93f66597bc4f3e715d627a4a627e29f1f95e8a9befb4ab7e63ed9c58d4a3a3519039fc85846542a31b3123ff37e1e7a4de88c8ec8d537c71b9bf1f9c2a24da191db89fc1f2d1922ed16fee75a8b6cb4873973233b878037d3bad11c7715e5307c56164b86d8f3b82c08568fe9b20af1039a15658dd8dc3f2dffd3)
(pk 9 23 0x1d9cbb00bfe6d8e99d8d2d5915f7e08e7d57e65b0d33a880dce659b4f9bf27638f8fb420058daeca122701a2d3ed33f83e6d0a47b397d6b1d16d33ea6759b684f39cc63f9de12db4bb231ee38f77e950589ce2138849c7f09e0213a7f72636945ac601dd9fc97e3238b1dd22592533db1191e987f2b1647b97f98c270f5d8fcb4241ddfb1a3911bdf9b9c71f96a7c2fd3e4e3e40a8faf4ac00aad094da8accfa07a34f5a61d00ec8271a99edbc427194ce5b03b4d86c76e425a798dbf1c73f3095122165311a76710f4f857b68f83e6d0239c5f4db1d075da4dac41e5b318f933892964ce2b47e98246db6b231232912fc6d30eda91c641d7d6fd17d9c46bd6a15b8cd58600bfcef1f1915c95f7459f38e8d6896986631f9683fae13bf1abdd9f0058e1d27e6ec454f5ab1006cc7753384db4a2c30f13389511f9689ee373e34c686202f49537e279eacd6b9eee37))
(br 186
(br 42
(pk 9 34 0x6631abb5a3fedc68c56554c8cc698d5a19a9e88da89d887e7bc734792987ea2c187e7b17cfbf915c8304f2da64fcbb8f7ba077f9298c4c8c57591b65c6e4fd1e071b576ebf31696c2f6fe4064a60144dee8b68efc51c6b6738d3eb1ba689ce7e54b11d35cf35d8fbbcbb1fa8a571c31cd1fc6351eb69764f66bacd9c7dfe2dbbc94c3a071fc1d7ab23d8d804c8f0d7b9864bf9b1c646ef16d6f392a1fdc8c3fefe363b5b4722530ae70ffc61073f6894cc8c7c3f1ed4a68f959f0dc9f8052bc8d1379b358e82a8fb138c9523794f8d8e5624a91b0f9339f823b994f23cc5c73e0f83d6dce07ba688df596da9ae6bcf9b48f63bbc8d929e320107dd37dd0fcf30cf7e27a269ba3cdfcab1c17b4a619f74ef1dfcf2e739fba537da7ccf4a8ece3ed1c47d7ba67738053e8da37320f93cb18f3ca7dd1bf32ef1b71a7ba32c72da4f1fc778d9def33dd646e7c31263b8ca68fe16d2af6e3991ac87fdf8935e0a894cc8cd65c1d3bf1a2b9ed3f73969edc3db)
(br 51
(pk 8 31 0x2d07cc19df5d9ff230e9919299c8c7a7e1b4ab1ce47943f18cb81f9f8f169fc4bd889ce8836ff63568da95df8b13f2c4b68a3c3f7fbdd0e81f7e6463fd7e0f4a23c279a723516ce77c7b78836ff1cb5c143c94d1ba5dc603039b38fe956fd76570ae4f86d09dd3431fe43f9cdd9cee117180c1b213b115c0ef74a3766461d2531ff9193f2aba6a2f1099fb7e4a6f696755188af2ecd63962c19b38081fa20d9444e1d478fe6ceba6b7e0a7b06974aaefcc511f1f81dd9cc8c94d1e9506c7f7986dcd418312f8ecb41b60d76cd46e646973352f0998fc8ca294d1fce46e6fc5f3b1f7fa540e6463fbb3bbc311b5c5556d4799199a7f6394bbf2354406e325eec9fb14a9b3983bdc7194da251c71f83618dee71271c74565d6c8c318f3dab4b1df97b97b889fcc74594de7db)
(pk 9 27 0xb4b169e4a6bdc2423c8cb15dff209afcdb6ce2d6bbf9c716b6e0a8b4ae5ee09b15d837e6639fc1f0623bd16ff4fe46723fe4a69bf5a69e7f79a0a9f877ad0b03c6a1291f678e44bf701b8c576db1c3a77bfcb78e6a3032e211a307a67df89ded5b55406950e71c3ffe42da3c190a8b79cef81fbf28890387e4e2792986a271c332a5dffb6ce23227e35ee8158d1581dde36f1b1b9b63a35e70ef89f36463573b2b6d629729db665ee864c8c9cf7654db3f9ce3bedc31c8fda5b49dd6d71c89e8f73849b68efec4b4a69a83603595d82c3f07962b43a8fc31861fc618fee4cf9a5db6737e6189f301eb5625730c1f138e38e6251b8ca9d29e77f109c8ccfc94449b382888e355f66a676563e190a83f0f08556805413338eeacac4c8dc434627cfc24da15c06e6cffe196b9de1d35085637953da1251b231fc94ca25755db16b0f9ca238651e511f28efc33ce072c75cf6ed89ef74db646289fa531b391ae31f8903312db3f8da2d13947da13d501b9c326d32322fdf9298b47e7f37e4a6f753e243cef38e6b13bd764ce7e3a1f848c576458ffcdce618183a6d1ee879863e778dab7f7049aa85fb96cfa15ebcb15f1299c89e075eef743a320fe3eece4e093ba36a373bf1d83)))
(br 195
(br 51
(pk 8 24 0xcd07d8822f46d3232ce2f73ff680cb1aa13f8c4d80dd9bf0841d8b3ccfdcc4469b537ce07f88ce3cb9ffa64db3c311fa6c9bdfbb3ed9ce03929adab163b7f7b9eecdca92a8d9fc3f26c9b3db179b1ae784f286d0ff0ce5c7709b1aafcd9c7c33ee89e0fc583fa63fa556f146eeb635f608bada52f82845df4599189e79f3b1c1fbb1975cc9a72a2735a6d26c1c077b7dd00f7d1f46e711908c6df6077ba7e22d29b5f6e89fe7fe3464716efb4c762b053cce3457b845d9c1b3232d8fffb98d08451dbd712eb477761e9dd898e3aef)
(pk 9 28 0x5b863ef752387e5d83ec916370cc874978d91b7ab22dd7551b477d1bb1439bfc3ab2914fdf8113f6fd8d5dbdd7981b83f33c73039918c37b56d2c4fe5cc8dbf79aacd8c76151d71b30d68783f6236bdd03991d100ddae1d6fe54f35101bf386fcb1b68f94d7ba3681dce1d32301cba6c211fc31a7d1f5aece0aef9c74dd6c30892eb15b12eb6ec0e6463f875de3738d0fa2c021106ddf31a0fbb323039ff362dd71b477fba1d668fed9c976bb1d86668edee32331d298b5de3f8fcf68470f6c8d8ecb381f55445f8dd1483fd6390666375cc8d9ba60fad8766d0da2672e5b1b51e394d8fa373271279d68dfdd38bbc279dfb613f1cc68b3c446993de3eb6bb39b94a619f747227b3cc31ec6d55b96b9c68d9c56c331922e2f266d73b16fdd94f1edebfde779fc323ed782929bbe6a5b1fefc02aac776707d9188db683f3646ef433ee8f31f368b645e35eee983e6399c30c93c0f8cb5234227a3ba0a89a370783f1e2796f88774233d71bdd778ef279773414f61bdd6b9fff719191b3fb7e39159a71b91f8d1ea537187f71fb4d3369aca89))
(pk 7 23 0x8dd4a27cfb358d03ce62bb293e4eece46e94d8e5100dd21e71b39fcafc53a535aece57ec8c4e111fdde1298432e2af9dee5d92ed79f7f2071fc94d9a36b9dd9cc8f9191e9b723079c8f1d1b9ebdd4f8ffed0ec746bd8916b77e2ac6e4a6d37f8da271fdfcb1d7bbb3991875ed66b244c75125cefe35ee99c8d38ca683dae19ac58d8dcdfd938e6c7271ac67dd9c7b66e8c4a6b4bdc227fdb))))))
(br 176
(br 64
(br 142
(pk 9 30 0xd3708ac4a6a8e197f69a6bf3667b59e4a98854e634f406b6f6729f2871dbfb4ecb67db4dde6357cf68512aef9f1adf6f69eaaa0b534c8de5c1eb36f5a2732526f1fc6e390533d7b97c9e55714dcdd7db2a54d60b6bb0c1e5bc11ca3777cc67f0eb345a02fb2074dc5a17a659f68c4b37a2dfb16c74978a8b49e2d6baf72dbbf545b94bf2b76ba53d2a0a7f34d867f363efda6aa725e0bf741547b5cca7f038d5a6d71cd99debdddf0098c3acdc7088fa117d377dae0abdcded3cb63f4f86f0a3f3f97c710bc234161b4f05dde35d6b51a93d9a1d8b126c70bd912217ef5f905d29eeb32dc605e93e3996937662d778c8c214263daaa179de7b62c82d4ab1b3dba6278747782f63a9d156464dd98ef0b934d3c6277dee669f81f979c1f5682f1f82bbec698daf822ba36396ba7ce2ef5989ecd350ed19c5a60b1c9a6716b163238dc0fb29f38a549ea338a2cfe511111badaa2ac6e230142cdf73a5545a6a72fa8d6e40a9370bbbc71954fa2ad334e5fda5571956370531b0c7f519647463d5f698fce639fc1db)
(br 172
(pk 8 21 0x7b5a43a55db47e7672705c6d1ed3b05cbe8df4f1ac02d4bb357a1f8ef67367eb2a379482e8d99182f1b4f576690793603c61ff29563f46cc4b3443789e32a299c7eb68da086caee4cf413f6b4a3705daf0133f9ed9315f44c6013afd1b13daf3691b957f68da1182f237ab1fe3d398f464e90305d1ba3cc693654a796d443cef09d099f7ed01b991ab01cc03328dbb3b28da77a8c5e01bdb4349361e067a7720c27c6e7b42e4ceda34dda882f67f3bc9a3b39910af6a3753b4e3c8bc3c0fb724ddea366b48dd2a0165355382f029fd57267ed6341884fe4e59bbcc6b709d5f545b5c5681e76196a2cd681313d9a0f11708c6e71e98d477d9c8a8c8fe07d1fb4ab1bdb)
(br 112
(pk 7 25 0xaba6e175a7263f2a9fdaf0519824784fa632cad781c2f37847c9b223f827d197596daf8dc6b5789b9fc042304e3f15e982e8dd9a7aaafb050471fc3ccd0795ed4b3bf168fcf6991f1a8d6611db13c720cfb4d544af1f82edb5b5bf05a4c720108cb66468ddbe69eb926e2713fadcb3ed6db4f4554646e036f13c2205ed601bb8c4647ce3a5f)
(br 182
(pk 8 27 0x13a377b4f5683cdf46e1d46ddf49af76695ec3a71f6b35df01b9dfa42777d2754f69ed5b665583c657bb1d6ddb3f8f687baf9c4549f4c3feba5c05cf4feef3acef3baadce07319f446c68da8239f1c690545a4d6abf3beafcaf3e9df661d2cc1df69d966037b6da3bd1917565931ab5e83a32de2dd68fe9989c3aa715b5e5f699de0a6f77d6477d9c3b070fe32f6c6e3e862132fb34f7775ac89daf3d1c97c0e6d09c3f857b51b8ad8d1934d539caa140e7177814ca3709f4dd9d058d1b6365b43a77a09a4bb3fbbea33d2db5636f185e718efe705e0f1f7da49990179df2ae488e996713f84da30760906df906f734905cedbe924eda7a1fdceeec355b23)
(br 202
(pk 8 25 0x2d6d9fcf6ed7ba5c7b43caf0bcb62bdde7d6bb1a1fb1a0bebf09fa4db7b4ef6bb1bdf0ff9c326d31ad4e71d2bfab38b1a0e6d9b60f443fb6c3ac8c139f8e4f51baaaed662789ad7558646faef1b43fc68bb0f5a6d8f4fd762ff5b2aa82109c9a6beadae779fc7b41f9d960ae5bb7bf03bd6825a3681eb66df7c05f07b38175c1d4b8cdd9c49c8dc9e5defcef168b6ed94eb3f09b56820bcfe31cc4f47f519dd56c8e1300bed8e8eb079fe35547232072ade83bd9dae6dc116d11b4ef39c0f5a17b7e237b69761aac83d2dfb233a4571f82149957c60bd54fe36eec3adfa893521)
(pk 8 36 0x19a7f13a08da57937f6976c8c3f075501f9dbf0fe77b5caf1f87f3b0e91b85da61fc3a7789e8df88daca2f829396e1df68bb3f87fed03d5edb3bdae369936f7e32306da3d6bb65739ed271355603bbc275984eb43376dfb6d1b8050989ad7559de7f65c523facd26db74878fcb6956bc4f159aabf77d8e0b805a6caab3b4fa0cfb4dac69e97dae390feef0fe3bf6d918b63a1ec5eab0feef8dc3fefc699faac3f2713cef01e6411c725f02b7cf4aa4e0844d55b5cef3f9040f276a2f9df1bb2c77b6ce70bd3981ed207f5905ef09e366d8d2b67f77c0bc7477b0c0fe764615e17aadce648bbc2791))))))
(br 57
(br 97
(pk 9 30 0x37f45bcc8feb31dd2967697c7ec3439865674583eecedfccc6f270cdb5370cc8eaa2da0bd04ef69ad4ce4a6ef8eeb6c46af71fa2cfee5b0d1b642e7e207b45d545da344e77a0a7d87c42e1fd3ea20b3232ce05f54f7b9699dbef3bd90b4f5e2f8067f0f923a9645cdb018640fe6666b557b94157b4d8fd87ed09cc16974995759c0d908fdcb3deb5043aefb0c77455ccb5982f415eeab038b1ef01a35ce41739685ce2be19416fd91894f5efa5d9bd90aa97bc5bd0174f9d2f588eaadf9ed4a7c4f693b5c7aef6054b399186d375aeca76b0dbf4f8af4cde22e37c28ffc61298abc5a9137d2ed33b0a59db23718f49f5a6f768505e05b3c3f990659e3e48efa45ebc019387c3f83ea91a4aefc852f5d2c31f9576c91cee8b56d553e997399adfada278be24f1c5868d13daf2fb02a22fa79573d6e48200f2305e2cf5709ad24dbd72d866be8857ed02f23f18b3991e5b8aa7bb3acdc420152f82ce9a03f8cb3ada0bacf7de0ad6771e928893aa7aa336e27749f7bc4da0929d559ba6f72a79ef323f2ae9e4fa0b35a60f0e8eea6e22ee21635af6e5bce3ce0fc6e37)
(br 95
(pk 8 24 0x29e7d760bdf56d1f64c146bd9cb687dbda784d1a67cef2966a0a4f1a4f4feab005c637d0603705ebdd66935db7e7e5dad3d499de639f37a0988e645a7f056b9670eb7eabaa49aad918b39a588e0bc8f6463f76709e1f7a72eb4fc30fb663f2ce6f26627bd1fc10874ef5eec34a6133e259d5ecb66e5aed3055b4c6eda79065ef26ab169ae18fbd9cde20d04fc6f4a7b61347f759de9f619c756084ab3f3885e328d889ed052fa7332d04ef619298fe1f6989e3f05fdf0ebc364605e3c14f411a783c31abacc830ccd48fc3646c472dbb2efb38c8c0dc4cc2e32b39764e3f32c6de7)
(br 79
(pk 4 9 0x3d46c63e34daa89a0177d7693)
(br 104
(pk 7 27 0x7d6348318862e26b7603701cda78a2b43a016f9b2d323038eea0b4f01cc94d4eb3a474e635712af191bad2ec0e6296e30b95864776062d019ab8b6d908eeb4fc300cc8f11c8debd856ab339763bead981f6468dd1a127775545a791ab325348e5f412d0bc6df1f7c3237d2d322d41368fc4e018ca0f67)
(pk 9 28 0x3d7b557426a2dbe3135c420369e99c3d8ddbcd2c6806ac6526288d7b3864fdbf416f00c7e6cec35dada279dad7b4c623e4a63f8061707ede0b9aaee3702efa46f2391bb491bc3984a7a7ed0d700e6160b97d6705047354fb8863713de8d76bd15654ba363689c065628558151176d9a44f48ef6e9e1a78c0a6347d04ef28e980513f206f692332131618fdb96fbd1bb4f46c678ad0e214185603a2009edd866ae050f196629309fc4d207e8a3705f6ad23716d5a6ebdcd448556bb0ebbe7d7b4020631324526e2694de187fdb1c42b647010b0d6f2c8dcbe72ee9e3ba8da347b416d738874dbef019ed0a6993c7aef00cf5577109ab7ad1dd14f76643a1a4c5b6e1537da6320109adf576604f354a61f07e5cc60f6b988ed34b62db5c1efb1b8a58528bbc4a7b627e338c9bd782382d054ef69fc9f7bc918c8c6bb4df78bbfb522828f4f82e371970a929be988e3e2320aafc16976e4d34a58fec475b40c7ba7876d14b99e0b318dfc6f76dc8c6273bd2f6d36cfec68c9a6805bc3f9ecce0c689a4d4de36b96135ed9ad05eefd5)))))
(br 71
(br 104
(pk 9 26 0x67a6cc74da4c0bb5a34ab3a69c294c70ddb8d6711a17802647c4f0e94b5989ce94cd944ecf0b92107dd2af07d674b89e5b48e77598ac0e320bc3a1e7491645865f6ec178c5fbd909c652fecb3a785694c4e61f4172c3ddd9e13817c581cd4eee250a8cf7175abf59a5c4e2e84f362ce0f87a88fb5763833323ba6ae20bcd60fbbd0ceb652ce271905e82285446f0a6f11c821de98210ba5da8994d88d4a6242d477a1e0dc2530f5589d2e8f52a6c9bb71d24c6566274b876f7f6817967599bc8300b1d44727daa02d6864c493a2d713874d5040e6d129967da310eebb2cfed378da0bb5d1a390a15ef1d53ddc82d60bc4e3690e6d329115c7c160bcd67789d68648d310d7da328736b829be6cf686d0b641905fed0eccfb381f1e5b20d957baa9be4d86ef9dfc701eefc995ed7426c76b0ae930b83a1fafdd6235299760277e671ad1e9763828caaee5a9cde06e09aef0f9a7d7e468214cdd9cded7a2009561fc7775907c3ae39b34cd4eb9b3b9d61e0bc3355c1d99c17b4dfdb5c4f195da96cceb511936b23)
(br 98
(br 175
(pk 7 15 0x13cca279389739a71d8c946cc9cc017b3618399c9fc8d3843b0f07dab1a4bbd051fc9fab15e8aa4727094c2f3d9519f05a4afce9697772353be93eee69b53daf477ab8df39550c93cef0c6099a4fe1fc9c2536a9f4990543ecc5d11ee13233e09dd38798d7a6afb479967ca732199731b547a4f09e0fc31f3dab64f8c87cff33)
(pk 9 23 0x9f3500b0c6d4b92982cb64f9f58d1dd2f1e9b4111b8e6f6fcccbe59b9b26cb8083d5f82f3ac690b28bb282f67b221bc2cdd651b69c6342cafe5c0ba73e9929d54667cb20bb295f996ce3792e64f6ace0babfc328b0c1782ee356c7c67957f682e27142a8b598e9a9f4ccfe511a87eb8836e01618ecb7972db5c163fa9627ccabf278e9550582e1e1fdbc06e07cd87f2793eb636b5c9f4a635822b129bae5c27afc28164fdbb5c568291c4e634b9298fe724fbbc053b85d71cf86b16c3da53737416c703c7c771a5f4daca34d1412ccef361173be9fed2cc69b2e33b8e44f6fd2986bf6acc14cf4da912530b894f5c679dda815d22352ed4b3ac8cb7e9822e516ade91ded458c47b6ae778a2e652ad300ada7b47c6ba7b5c6d771dcd5ef1a8cbe9ed029177a2eddc8d37a5526d216fed69e36bba9da63bb1a67188df648d3d4982cac7d1ed19977ef48e45c6d34865a61789c7f306eef3db3ed63b8f60a4c1b5deae34a34f691bc42196b02b4c56165be9e699a665bdae459bcee2705e7b8dd17067da193fa7c4ea799f67))
(pk 9 33 0xed376f45936d5ed711be66e5a36e212420b719368b6bb96c7bb3d69ea9e6335a08ee646ef99646bac26f1b2ef8ac4e778e5a60a7b40548f323bace4180fb2d2d746ce1056fbb2ec17a3646a7d4ee59bda7b8dee5343d46d6e6462bd9067a6bdc4e9f07904cd16511ad4ca33867b78ce39be91bd6e6354f32dcb55daed3c72279de1f4135b8c3f9df175455ec85c26989d23d5157b34b72b7759dce3a78ef394d98c8f238e469666263f2c01555cf469b329b1e31e3cee8307c664787f3d0f9061781f8b6918b1b86075ed9cc4d1ed16346b66571d3459622da67cc3348efc42202711217a268447f18a7d5784c1d9b18f17546925de87b3f663fb798e426a26529f1fc02b318ef6735b537c602cd82eaf6e27a32d354f34b960c8fb7b4f32d1bb3563220b8fe8b1b4e9f6b4f13c9f32056f3a43ebb1cb882f13c6d69fa677817598289e778cd546cf6b88fe9cc8d5da132425b253c7b2ece6ac3930269ff8d27bf)))
(br 104
(pk 8 29 0x11bb4e730f2d80dcc6bb03f8d16238214ab6cb2e3cd59894c4d8cce1a771a2bb6449a51c695fa0a6cfca20f36946860daf69f4de5f050f09b1b9474c4a739a861794e9b4e6bb63588f8605e1374c7df6acf2859dd6c8af7aaef8fd39b0c74478f8fd3683041cd8dd5fbed910bd4edb59b0d95d78e28c6e6a8dacc568b5db5e5f1953b5cde1d63b4c7b4fa8f253042cacdeb1f05ece6382e9cdde33d361d2da9cc3cd1971767042b33bc178c4a26d19f8e8d2f745591758dcc5a3c0dc486733509e1720c26a9aca0f2f7a275b8d3b9618f183347bb38ca3753b8ebf3bf8eb312989b8618b784d61a3d39a9d1b99c75988ca8a9dc5868d1d78677d934ca51f0ecd8b3d66dbbc3e0f65d708d3136b23)
(br 98
(pk 9 28 0x46e8dc3d4676d2a54f78d75e0bba4573e9cd860b5b92994e0bd86469674e68ddd653864da4dd5652dbec4f9f1f2dfb386428aa36994e6c6d7094c6a4d010582129cfbbc7d2cd36696b37f64cf76703e567d33c2c9fe10d7d9dbef13d8e7d32190a35b1f8e980ae33e7aece0b1fb0c1ec73f8a3a66982f3e05ece3489f320bd136771623a7325374804a217b28f8b6b49fc05d459169f5757b3de4180dc62b3135e94494dde273ab8c8fe016427aeced33795725359ca2ef1670bc67e9f642cf44ef20c7edbc38b0333e36b4c19beb4a53c9f27f4c2134f28d4163333266c60420255e264d8fc293e0b1b809b281fa694ceb0fd943c334780294e09d653ade7cfe598fe8dd0488e0669c571b49a9cd1bacdb60cc2b4c1eeb318fc5d2894e69326a51822baae51b74d947881e7f6528d994614331b85e3ca47cc60a5b191fd5f82f6988d28d947a73268ff0fda7671a5c42bd30674e639f1a654eb820133d26a6e17869ecf1b9ed9cc6e67cfdb6cac33bcb78d)
(pk 8 31 0xec3b0ae3699c6b61df16c3514ff14d93fed0abb963a67088ef9bb23514dd9953c16364d95c0f46cc9b91915fb3ed87f0bd1b8d62366c3b699f09b446d6b9b9e90083ef9fc892b39b1bc613401b685e71779d3462acd8c9de9cd33d98d75ec54f69b885ef682e99d5edd2a2db2b8cf02f3facf1c01639b6574de9e749b90519711fdd9f6cdf1600ba5cb358ca2c9b0bcd9cdbd3d662ce77bb3bda3251759abd95cdbc734dd8de1670bbac1789ee23ba6b72d8d63f1e198e69fd236c6c26efec916010ab64f68509ab6136db91235c4f79bc8b0b906c68458fc645b6738f7e4dd19a566317a34ba4621084ab5c65919553eabfb5a6ece08586b36fd453992987cf417c5b501417b2324a63fb1a6af6acf28b6b2f182f196fca6906369e8213546c62b3513f))))))
(br 79
(pk 7 27 0x516ba7c7f00a67126dc6c179ea37389e96c720a8f35bcc91a7ea8ae6dcfbcd8d019298ff2684d2eca1f1b44e0ba373d05e12dff19b613366db7916db5dacd6d1b43a0bc171ca7c14062b9bd360db6718ac5ee8dc93516bb77)
(br 190
(br 71
(br 104
(pk 9 26 0x820e9385d0f709b0d44c7c4bb0af8804cb854b3adc3d991275919234c6310a15d6c4f02f2737d4266f72cd52ef315c3245b7c14f3cd3502ace57939e649ad63154d7cd76e92a851d13739808f83ea2313684e052bda8cf67288f636eb84e0a0e2dcc3e94e64e2ba2a070598d45ae931da096c27416b98c0e0a674c660bd1ee0e620dd94d914a91e4e9722b866f3b9360219b21356dc6eb16e3afb64526392dd99666d0283b5d91986e2aa82b7c68268e9c5c66f0bd440e3d83b05e6c6a531918df25202e1e6b4f6e40266b58fa390ca62c5d0e48d6e4dcf199873cb15700adb23e416983944da3ae0a531a66ba3ae11a3e99c7b03b4f6f0299199e4f0b8c31d0749c0e820a8bdcb38a2ceeeb49b0c15cb38578da635ee61cc648acdbfa3542715b99181de37697539a81e6670a91fe605bb69d916b8c243b970a81d6646cccc46a9347874da1ec873e3a79e6d3c1dc332342661a093565958d2083986367f365270c55eecceb36e680ab39ac8553c7b194594d059690e7cb094df45d22f724199acfed)
(br 84
(pk 7 28 0x3a46f1ec02e1776518b455c4b7d30293d62011f07ce47d8202e88363faeda7ed34ecc67e7dad35989e94c6af6a665b4f627f756a363db7e0db96d305714a9ab2bda273239f9478ee3dcbad06b767b7676f669a4b7b305df740e09ddcfe646643a59bae6d8d3d)
(br 98
(br 131
(pk 7 22 0x11a7d35ade0a6cc66a08bcf9393fa63569d9aa9bc82f746a7d3d9bd1e630b0d67f844fb4dd9661ef89c8df25313853ccdae913c00cd85726802a575d10ca47ae3444f37f48e9a2725137aa9ac14f6fc574ba2cd3bf9bfdd82f6695b005466e27e6d83145cc1927d394bb3ca67e3c00d1f332938f80a4e439935767dcd95edfdae7f)
(br 151
(pk 8 21 0x5d858c9452765d205f627a468c4a14fac9651a26a1cdb91b5ac36f183e3fadc15a6c854464a2390e6b222ee3e58cb2cddbb8b7975105e3f89d1319f043dd09ae9e4bb8adc4f570b6e3046dca4cd3fc47f13b45ec91a369ab4c64627a0ae5b8c17bd3d2913e8abdd690513f6e0b193db4d9155ecc273a4cb2aae1982235ac7de227f96826b6314b970c6cf1b7ac1d8fa0ccc3f99131e98dbc19c4938f411fd4aa74bd083e1df7265a94250e4428ee6fb83054b89cf79f90bba7509959a667d27ca18aa6e89f13729f6a0b650da2734ba65c6f96772b30a1a65fac588f9ec3235aee7fdd253322caf37589cfde136ae17a264ffbb045d)
(pk 9 27 0x1ae368f335eec5edd66b8098318c2f748fa943693994765136e984ed715edf4a592337a67ab6e1b4b69f3907b6ba9d2e3e277a09e7c1f5bd509eed94af17f6e1f50b7cc8eb8d42cc89b4278b09c7b058e7720f85e310dba605ea25b1ed172607e882f4fb1852731c96d273874d2393c02edac8a7f5c15298b69edaeeb13da7ee91eaba4d4ea5058ed098e5ae5b3d3182f3f8df8f89e0a2a045e7d2ed353c549fd71f41b62a4547e7dcb6ba89afd9d6e53cb82f7f48e4fb565345d94c8ab3d949c27821838afba1de2ad33f93e1fc9c28aa6bb1ba47d368fbdd411fcd17b694e11bdd72cd6625b74cb68596d6a70b4d2da278c4312707ec5e855e64f9b4decf1447fb3ee4f30b63ea5a2275b77e22a2be1bbe846b69dc7d6f8283e16135a836cf84d2705b7b7e13806847f07cdf4b96c02d7055382c7fbb3d9911e9f2722a275b405db5b9318df27350bc7c1f2db3f049f5b6a84d18fa56d15c5d0b1ca6a3e9bbacc682b32bc04196307dbe7f0a28acf98dd6ca3e3feb84e659f3523c7daea26f8ec16139931adf4c3b4dcfa2b48eca6a7a94c8263138534cbb1fdf84e2b253134df4584e6472b70593f047f4dc15bf3df1)))
(pk 8 31 0x1a4195bd9874abf10faa7b4f416e6ecc8fa6e977f2eb3d15c1d05e1544b6b483b6605646f747f0664dbc32253c5949c13b7f7f642da026466bb11c18f8ad2aa326ca62715c5dd8efc274cc3b665dbd5bb22fa41710fbac147f71b2249cf82f2549c336d69e13b5e982755b36b368d9547f55e2cb3f30cbbb6bb2a7cd2e5ac5a780a1d3297f28737a3bd117765bc08e7ad6e338a7da682a21d3b89ca6f59c5a9a632277115de61d359b1b7a58d3a41f19348da827af349bdd3582d462c26f1b2b7fed01d939b59bdd05235047f26c9db969e13efd0989e3903ed7554273e36b2a889e2709ecdbf7ba4a76235b7bcded356985c3e9931))))
(br 100
(br 154
(pk 6 17 0x26f160fad1ec8b32e59ef2ecc51bd5372bb012cf23518eccd45a6718accd67bd94cb5e99b949bb29c5690a6dc145ad28bf681745933b23d3)
(br 166
(pk 9 24 0x1a7804ab9168d9ae9ef5df23546322fcce45b7c0042f1646e99bf267df4145417a671955cefd1aec8ddc9df003577a46859bf32337f1677427327f7ded2c7be0169f39a9c9cfdb64ab9b50e634f8b7a459a7ee66e3dca326a99c8db686d13d0e6d3c69b1af69918da5a8a97d7699c66c6cf2c8b51aae6ad346def02c0f76d455578b9cd760ba6e0165235cb58a6746d230282ccf23416acf16b72fcf79be05f6b4f61816ae8dd33933f1017169ccdf8555cf7b9664c44cf5ecd736991b7e4cf6d619638d3577c331b28b963768b6b116d3cc2a177d82f0cc769b6555dcb2349b6b3728b646bb18a37ce183188fa3259eaf164fb1ae9a84c8b26917ed35372ef8c5ac3158a6f761aef6130911eac4d57604cb67c7b3646d1080bccb1065267723146ddf05355dbccf56c4e6b40245ee5ed55dcb3546d62919b9351905dcb7bc194c598cd59505a7aede69b72f9ea8f78a777d578bdc9d6d4679ac6c3324632ca4a45b364db58eed1)
(pk 8 31 0x1467cf5765f46ed334d236b8dda6b31937fa26a013de46e62a335d16f67c33ed5a0918f669badf9a616cfca78179340dc7841bca9baa1b34da3acc7a6761ed1baed4afb19e70f60a3b1991c0ad38d9a636a37c6a6e0c555ed29f4d1e2db2a695d9952957896d6b3ec3375430f64afb529ec37125346e6ee683b9fc6a6d376fec44fd102cda95618c51ee758a6edfe52664a9b4c691c1651ca7a0a2d8dc3dc7a366a6ea6edfad96d4582cdf96b58c48b635e96dab8d6b3ce8d91b852da0a6546514dc2e9298c5d6aeb7e63aa16e985e1ec2b05c8a6470af4d6de2195b44c0b8af225bb0a8b66e4a7bae94e2c634855899a698f16aab29d6633e0ae6eebdbf6c12c432aab5ce9b009ef2bdc5a36c32536fd467a4f389a6d3e0b6d6d2f9a8da416b13d66bb519e82b23)))
(br 124
(pk 8 33 0xca53659c7cd4b6b322eec624a62d65574fe07c294253e44c8663d330ae575ed31ca54568f050ad8cdd8dc0b9a4d8583e8f4a82f29378669f677103eb5335382cc68f34f58d37db8ad45a6f0494c8b34b3594fe590d23fad27c9e8265d62b48e9bb28af150cd9bbebbb68b689eb5d64cfa6ece6d07cf68c7193e16ca372d8ae6a8d8e86e4a7bb1f0e937d666992534138cfe8aabdd969e6929a3698cd4626faa2d22cda6a9ba22d1b4d402b153b0dd20dab62d6e0ad3718aea22d9984a56bd1fcb69ed9aed9aa30efb4c359b230c8d335b9af89a9549e17411c2335e5659cca641f8dcc653a531df8b823585d15dd9cd5362792992946ee3a21918fe98621d1f9acce0ba14058f3686db26f0c57f9d8d)
(br 84
(pk 7 37 0x145c4add611917af1f4e5d9d4e6f37d6e5f13d1b8c87f0a45fd8d3a29cd6e3e07c2e99c41ba132de44eb633ada80569ce7585bd6177f2c91135df2dc79e68fdfb34267738ff9a880494d9a333cc7fe93cde9e6e9bb2cb2339c756269065d68a82fa63daecd494c3a3fa8c63363cdd6279bd09bed698c5a7f669a5df41749eaed1b0e9f9043bb609bcecb8d)
(br 76
(pk 8 31 0xca4a64a54ef33de48c5737b7e69519ea36e3294652b6b4feb6bc7ea546ee58ad552a0b046ffd89a4abe848fda949956c95320f864ca176bc151b87c1b8226ace69af914b18bed568bfd205cd4b68a8ae32e27bc91b8d1ba94d74a6953231ed54f547362db339cd6a33d6ba2eec1add9e8f8298ded2d02fa6952da2ab699194b50b7e3f59a9c666b9a8c8298ded69a54da4ded882e3351951ace9ca6916b3e2485e6ca065bd54d66cf666c9b7a369e61f55d66e2e351bb38f6328a864174146ee2d3d62154f17dea260fad98cb345fb45bafbda36853dbb66fe1dedd507d8bd74aa948d1348bb20bdf18b7edb68e59b4f29b69673d557b5d68dcdeb3650dad372748178aa37699d3ed2a7db45287cf4a6b24491a2ac65b5a633056bbebb599fcf8eb838d)
(br 104
(pk 3 3 0x914f1f323253)
(br 95
(pk 7 27 0x5a1a7b4d333be46c8c676c36ceea89e6f534517ef8d7696a5db244647d9c7b1918c8e2ad7eb2666d0f817e922a07d69356d0e991bd09b662d9cc94c2ddb4625f05cf5a6c6836ba6aed66123e62d190f8da37d967e07dd6b424555e64a66479407cdfc8d39a8cd6ab9ef252ece7a695af6bbeb33232535daad8cf8b67f1bc3fbf)
(pk 9 29 0x16d3495963c5cb77d33bda369bfd531b4f359ea8c45ca69ef24601189a802dcbf797ccb02bda3199369edd337fb26f05d3326ea9626d35235ed72c5fa3dc9620200bd4a9b396294c4a6d3c8c4daaa131b54699de7b935807b1086e6dae338eabdbc8c8d72d467af32da7bc648d72f4c0e60dbc8c02e3359eb94ad16a6c3dd1ed81f1907ea8d3ed359e9c7d2bb69f659186e66f4d541961b5ed84c94ccee20b909809f81b00bd037546ff73e669cdad0feda26ecf7d8dca6e4fe6daa8e84f1a64f8f874dcf146e71550b803bf4e6898179548e69cde6dedb26df4bcc622b9298fe6a368c47f34a96d1567def71864da4fcab6d6cdfd6dd327eba1b6bd9e7399c2e232e3e91bd3ea58f50c16dbc1f2b199f1d33e174e6ae8d3a69507e0cda264f808de999fc696fd1b8fe1b32a535a3a6cddb1a4d04d0e3e476495327bc626f3514d00ad3d9b9f12b3f1e1352993e3a0bb7e3fb3))))))))
(br 151
(br 158
(pk 6 16 0x1574fb2b7749f5466337459e27dc13d5298e540be182c95e73b40b4fb536fb38c8d0415d9c166ce6958ba53e7aa30bcece6d)
(br 154
(pk 6 12 0x8dcd096e6ca6d66c841405134266d19d63774cb382848aec3db048069f5a30c21db02f2133ca3a128cfc14dcc599)
(pk 9 30 0x3266856b7e2e338d0cdd3d1f7eccd5b3afb394bb908c7199858263cb72de3c8b96ed39f26754d311752e9e3e0fe50998cf46f10596d6d08c3fece3e05f1a6e0f91744d1e2911f0cd914aa6e89acc65cbd3a70b6accf8ce9bb3991b1df689a6eb31fb9dbf4ccb6aaa54a8467a0b36805b7e66668f3eb6cc8da79da36b4d8ce2320b3b4cd7d5b499b1a95b6d45b67c2853858fb342d0bd91078d253478166d1695c1f3159b6e8c8f71d08f5a40c77474d58b8dbef05d42336590b1cbf6e50e638888e65a6a54dcc68f7d1684e5372335f9c6db4dcc68f459ae7e47d0489a10f385b32d35baca84b2d2a7252e33d22e348c9a96c25239cfc67a6d29139f4c2bcaed2dc953753732357ee7a46a8281794225b90b00c8d16dacdb633b10efbc457898d5eca58587eb381366da19fc6a8ece6567965b4e2d6625b48d191b5a8b6dc2b5bb296c65f4194a35ea866630a96545a4a6abf32315ba4f58e9b2cedba304abaeb255108067d17eab8fcf5aa7cb69b49f323e82d94f2a3c7dd3318e7fb19455b6c7b738df699b29a9cb38fc5fb2addc29f189eac82c8b856694f9eba56d6da34b2144fedd1e6c1)))
(br 131
(pk 8 31 0x8fe214b0a59e25f16d45add39f3d51acdd2253e7169299ea94c6e973b0cfc9f25334fd7519eaa892dbaf3885b842acfcd8a7253719f1a4661366c01c1b9c51af33eebf02142676b7f63403d66353989aa7a27a650b5a2d75e1a8c7b8e58dd9af26dacefd972cf40b4696d234d7a78d74669e6204fa3a7e989a456e5f698282d3332d09bcc31e59a8836b048049a3ee19651a093f22d868f69e4f27eae593696259de9571c45f10af4c14f44dca6f0040c5913586b6cdf1a8f341b562afe7d4ea53d71058b72a8d9ac3e90831215b8689053626ce6a726ddfaae24e6f30338bed91aae59e59478ccaa699a20c4805c664626a9d39e195f89adfce3e0293cdee90289e6fdb0185bc66ce3a78bed67f)
(br 171
(pk 8 34 0x7daf8323d30ee8ba2f8946b383af49f71b696d22e191c5a4727b849b32159b451f18222dbf6380c33c9eb46fcd9c28b8a99b4735d8dee95f51d933565cb3d4f969be313569891068ce1b31b0262d367ad357e0373e539b7dbbec31dd0e906eb79aed8e1b79d1b09246e5b8dbef3518b2997d468d345c065608b91ae74de68568bd349107595054315badc2d34647af1867d894f9de0bd44cf15b5e2dce9b768fb4fb4e2c34b782daea1bec24f5575ae3234563ba9bb68d32d73a3788f83a13f3456a7357eea1b7dec85b951654f9de0b715ba0d51df0778cfb4c1608e6a6302f6fa9148ee15189e418cb23425b4779beb35b6c9fb98d4e253e8263a7dbc32179e96d18dead18e47145cb40cdf9f8f66c5a59d1a51f10b303b3427f)
(br 153
(pk 6 29 0x25ad335320fb5b9641a8c231f94d5101a2cb4ca84c73ec36fc950b6346d759ea3c6463a77b5e91ced253)
(br 167
(pk 8 20 0x2fdbf09a709d7ca6308cdfc6631cf8f82391c4fd3d7e3184b0d5fa841797fb381f8b15db82b129f05f445ad4dfc118dbfd338b7eece3fb4dde5b8d6247d9b29f6c621bd6c7f8b35eec8bb307f9c12d4358f95fbbd4267a08d7b7c453d9419f208570e69b6dd1916db237466e66cdbe7a9ec8c8234f5d6b9dbf36816a7508fa32ed11c7cd513e2828db856d11737d502d6ee277816c653d7553d4344d954282d76db4d3eecf8d)
(pk 9 31 0x3b3991e98d9d76e3553b3ad13536767b6b1a5b589cec8c7c8b9559966e7d70b63bb616db56646ba4066462decedb9f0563f462dae59f66eb5c5fb8337d6ea7cd3b5451b2fb4c163e412b296ecec842350a8c8d125bba46b86ee14cc234a96cc609afc16a516c104d1a6d662d3f2fbd3ac75e99aea7559f05a6e0e9fd4b6d07f13bf1aea76df59ebbc3f8ad1aa302f3bce722df74ce79982c99d383b04e7e92acd8df5db4c49ce8d22eda3f857466bbd52899d5412354ab75b5a6fdef35980d94179ea6e7d918b28d653bdd616dd32ab7d3e6a7a25c63f3582c5bd269fce35998a7d3c9a19e06ecb8372fc469076217e2db174f153aebf0b3b4472fb1c92231235c6e5aa7cccdf1f9a6933b69ab4f0eb9da66bdc9ae00891fba4be41a2ad37d04991b4dcea55b8260a0f0ccc918917e5f5b5df01906d3c3a6faed4e64670e98fe3f0585e654684189c32149f504065f159ab87ac558b17e3fa2aa9e5f33caad67ad3c8d20cc8dc6039f02f4fb2f4e68571dda32c9651abb77c77482d35382c836fc7f323758c77248de6c30047b6448b4ae01aaf19c67e1dda25541e70af47363e04ada3e778753edbc6f1))))))))))))),
(br 125
(br 126
(pk 8 24 0x9d306287354f2531645854ce65fa69f7c0619eff5b8aca5b4f378bf7ea5daf8baa71bb47b4522cfb94a35f95fca89117283705412641e79e6812bf4a078099a332e04a676b16f1bf5478e458059586442a20db1fa87d6e41ea1bcc4f8b7e9975445bf41b15c41bb7f0cdd41eaea96bf4badbfc13a6d46b1a897a04e9a2c8b0a6b4b8670ced669e8f68a0351bad902865f77b0492fa62db2fd6f60a033d558dd9202c592322c178c6a0b4635aa4982988b63d9f40c12f3411344454f9305dec6bfa45bd1ac6fcf)
(br 84
(pk 4 9 0x116f4d4c7129304b7da6152e7d)
(br 111
(pk 9 28 0x10484f5e5290984c52bf9f14b25465d7f146b76c12bf41b2907edc1217b50d2d5cf7384bd45e6d8b5a878cf3e88c2963b4fbef423f783ef8a2018a773e9deb76f8ed9702dd781da9165d4b73ff87dc3eb71f78a0707a845afad43b4e2783b5377dcde7759b9db60bc1e57b53d9058ea70fa2a736e4dbc6b7f1456abdd5df33d179160241977f9903d2e0bdb6e737224b39ea7dfed7bbe1d3b47b310e7d7e127695bfc4f1ec17846d79fc829f6d9b72e17483370f9bdfa51e7b723ef8e0f891ae56071fca5822d97357075716a7ffc9f09b30485e35932cf9c3b1b9043ed76441eff9f36706c656862828a8b6b98320c4b9eeac70c6cc319320bbcef9be4fbee7f0fe8a0fb71dfce168904c13d915aeea4f87a0805c618d99dc138e41e79079f28242f0fba08f6c89aacdaea172ca1016356ba9471c9fe782f097a24676d3882fba7e370a6354e7dc3eb504c6e65b9e8bc779f8213c4615b3cdf508fe0aebd8fe6497ffcd)
(pk 9 30 0xeb1ccdca3e9f4aa5c17a736fea24a4cf5383dbd93518d6d2b30f645bd0ad45b6f904f5ff1b856a58ef420e88814fe0515dbf94b04d3bbe317f8fe694aacc658c43e84d15a78ae3bae5a8dd417eb402b36b07e5c121ea746e0f88a859ac97afb93e77bfd2e7d46e0848366ef604b9d5d3e845a6b3afd9a973273b1c0c38864da8cdca8bd23a5cee120f0f991e753e8c3b5be315185168ae28d4741d8dc6a0a2b1fdbdf2c5bd99ff1ba2a896bbe6a82058b0f8ae7c1fd4e6a569f46e973bbff4cd37fa2c932782a370e9a9ef52371591bcfb4dfad79be53d1acd6e15ff87b5fc58b3b5023a28acc8d78c95b1d46b353efe459ea8cdf0a1245a8c8b2b237118227c4414634232d05e6ee2fb4cb33295cfa2bf47b097fa373f98eb32131ed8e9f669fcf47b1b9263ea206fbf3c0c88946b4c7eae31898e561fc11ecf9e6969e6bdb))))
(br 165
(pk 9 30 0x167da9505c1e5f5b9a81b2c82fff9b42626f9ebf30c9ac683f4e2556d594e259a375de669df4273b1a5b612bf9711b9597c9bdfd420f4a85bcf6e9469133cb60cffca214a1bbc35f3c4877b7c5b2fd4b02adb17ae3f92e0af5e37350561b229301fdaa277efc578a19f5de57a2659e1b9d36588c26fe66b54e57d5b6c7d22e0676d4cdbf3b11761efce5246a863ef3756d539dedfd5d2be2f2cc2f5b0be56723bc147f0cf5c5a0b8d0ecca6fab728657d39ef4cc569b0af7ffe16933ab5b05ed4e12dbfe6fc2839cf6fc3ce115efdcc2a7798feafc335f955adb5d425f15e7d7985d5097c7f57e76dfc256e0707ca856a18fe0f0ba6ebff342d5b0ba8995fb74b6efe3907a8445cd4a581e5c3b4d9f4af2871373c1b2875fa9d44a58a1ad2dffbcd2e17542116b7333ee6b73d8d0aedd66a74ab9caf3966bffe11c2b56e0bc623b3866d4350a9d2a174999ff7f191e10a37e76ff35b1a0e37fdf866e744c7f7fe692e2482acd49b9c24140ec8a542eb7e1fed32322df9a69ac5fb5eb6ab2adf4ed323c2a144c7f07b5cbe39094bb345f9b87c9e02e2bd70df0adfd5f8df52d42b7189acfa0fc6efd04f05f9e7dd6d5f5a0bde646e1f12db1f7b35970bdaff9f)
(br 185
(br 104
(pk 8 23 0x26f2b22aa1d634626391662aa2b39f8d3b89294143c4d89cd3356c522c71676a246a8b943b04312a836258e52218fb7282c26553cc4acc14b42f0b417a082655f29eda728b6716f2c14cb550c6cffc4d84caa9c823315d6665ed814823aff77826b1d6acdb7561ad27e5368dde60f59a2ce5d32e35b64a5fa20df0ce7836f307a13358ad1b83aef55ef659b6d9a0ac696f4eded86af08aff59b35abf4ef18f3dbdb1a0abe7dbba372fb503a284d2fe34c6ef62523301cc6f7ed3b948b569fc4263772ef9c2c683684d45dfff2bcf687987b622b2b58217cdd0cd4a0752dfec32bc2eb7b634c6f0b6d5d79c59ed634d4042bbbc26fcfcac741cd0b81355f84e368b7b668e57361)
(br 65
(br 111
(pk 8 19 0x4177a8f3cd235994fe242245a5232f4f237fd1bc2f0ffe6145bc7f125b4260d84403bf0ff56252b7a704cd9848b14de7aad3661e339e616d95c37a2c2163984fba370e988b69cce7cfaac9f20cb6ce6c730bce89428a2228ad8f9ed9b25c1f12e5a673dbe6e2171845455677d74117ef1dfc602055babd8ed4a463160f827eccb3bcfde253c745e78d1be61008458e8b51cd0a56ef781f7dded68b89e8dd6d55dcce135bbad)
(pk 9 23 0x2969498663ed08b1cd67b66ddf0e8b5bf2d9de974fb1a1d63c528a7cb39acef08cf68908aafb637e7d82f51623fb53eb4ae6fcf6fd8f9c69b31a22c76479e46eb99ab7f56358b28d2e38fedbd9a9f0b97302f8d613daee30cfbaacef4ba734cd04029f5a91cc2b9b9e39719deda08d392979844621889394b35df04cd917565b4b6fef9f22c5bed63bde2dc69dcc2de558ae170479e091dfb5bdcb15ddf089df08b7e0372ce13cf3f7d89566209c379804fdf8e642b99bc177bcefc5841cdd18f7b08b4c2ef442d8ee1422cd45d22999a988e8b27f7b5b4b6b5948b746bfe50c552cf6f096d3b8948586e296f69dd8617284466122fb983b0a8b565ccd6ca40a2d6057dafdb73dab998d5f283f98fbd8d6b72205d291296a0753b3408857dc6b731a83d428a0bbf22848466f5c37e0117eb294291dbbe0bd4586ab8a12d516116f616f7ecdb997c3e4f))
(br 78
(br 98
(pk 8 30 0x6346b8fbfd6764625b07b7b73d6d359af88ea1bf28de7c9f729574a2331f784d364ffb4a2ca17804d77b49ac32bf77936244f3e93e7bc99ec42b935bd8dff68df54d6b24f96c1e6eb48b36d0bca36631a9f697b586cbfe415778f78c5362482a7ee0f41573d1359962442b6acc1f91226dd3eb7f946eca92ab3ff1bc3eb289e346eb1adfadfefca60297ea1574dd2fae63946e6bbe87d9fb248e4a6283eb68080bc5c6b0c8bed1f7056fe17958cf08c41fb56d1bcc4396eaccb6eb81e177f8ac7b6da5b4bd8acdd3eae6a581e9fb23f8fb1bccc450da54beb71ca262df091624950f15b5ca34a6e87c625cdf404ffd5d17c25de0785cc38dc0ba3709c6824fe4156343fdb9a9ba8dd661f52bfcd3ed167fec6b2a883c242ffb)
(pk 8 29 0xf6cda0b1b940f892da0df946e2b3da331f5de9f31e89ed08413bf26ecdbf9978c84ffc8dded51591f79b0551ac42f0dec73e90748b52f8c2659bb698e099b3f9642edec6929596ab1a27b5d3e6e87cab0553c230c4acbea32dbf5fe0badae36f716090ff998e09f338b718ef09fb37e9f04ca25666efe7dc9f09310c71a31f2b5137544f351d162a31322716451d13c3e6adec211443bc677a7c62136c5c8d8d416f671e383126d8572d18fbb0f94f3c08811cbbf00892dbfd46a24141b1a615b417c30fbb351962c718b084dd75513c9f3fb7e18b2ce3a3cf59378058657))
(br 52
(br 234
(pk 7 27 0x9f15bfd42df94b5b4c330b9ff6c72adae7f2bdf0869c305eb69dec773dba91de631bcf63bda2547da7dd3660dbf05e1d1dfb6ab668e9a6690699fcd8d1ac94808b44b4f77dcb1681e123fbf977d290e9577716ac42de2d612bd9f4446171e38b4ae094cea2e59dcc2c68740291db62bf232adb7fb541d16f7e4f)
(br 247
(pk 7 21 0x5b7f95754d6cd1056acb9fe1792e27dab16b94e5fbf422b5fb9f4728ddbda66b11179f1ac74f6bfc3ef377cee9b096fdc25f73cfa01a328f1a6b9ed0951dbc8e7f8b7f6b2212decd04bdb3637dcda954d43ab99ffbf279fb048dc562d1f61)
(pk 9 27 0x7ea29dd6d29eaa0b7b189847791c8b626e98fae308095794a3f3184d671cda08fe6595705e8d15bdf3cabdf956b685e2c7daa36bbec6fec629ae15866ea372f98e534d5bf6f38cac4933a8c3eff2781e3b5099114bff6a4e76d0eed4ffaafaa265c71ac03bf02f008d67c8b9b9113fe9c12e7adaab9b2372b09a6b80852376e9fe35e52d8df268af0aafc6b6e96ef7996e6a527ddd4e3795a5c4a41e6eb9e6b06c2667ed0c4cb2ab59deca111aeda7f86cabc52837196be555161197e6b1184638e63d188b46770c5af9e457b7f5f75a32f19cf77799bcd2c315888629149e73ea8446f638fec3718acc7f6863cf12090bc55bb84cd9567b44efc7751b1c9be3011bdc658b5bfc17517eaac3a0ef3d2904d39a69da4fd105cc26b4dbec7fca8a05a15748b1b802647da6b37ea9422246efa4faf8720a5bb980b3e37fb4176fd8ee799229cc41cc5727e8a9cac12058a0f1c98504ef6e8aecf8fa57ae39eef58b1c3e73eba45d716e08b61e2dfb497011047c667b54595ba450bcab9844914bffe18bee377dcb993d6e837)))
(br 234
(br 39
(pk 8 23 0x14eb5bf559f26e7f078d6f6890fa523087d56e5237294e238f6b49dd0fb806e94ad3751b83d961296960c9bff2ef84a569573e3efc24a87a8c7f089acae05c6151aa5f6fc04aadecab73279ed6fff4610bc642c4730805165f5a6b088eebbee159b6954d665aacef2a8946ea32dbfa3f89fb63bf1cdf84a569dd4fed459f709ed42fc28b42e41a8cbeded6d63bf7cc32c8345a8d555b7e1fc9e55d38b494bee66b7e7df961df54276c8b05c14fba09dccbb1385468c5ad77fb1c949de1745f8dc27eddf23705d848b5b47f522cd41f302ef7cf)
(pk 9 27 0xff698d2d81c7f237ff1c9de9737e17ecab1f12e948082f1bded122da0cded7327824dfad7fa5c13c8cb625336fe48b419967782f01d6f562d3f8eea87f03b1a5b2fbfc173bc1fae07db477e38a2df8fe5f08c1713417b0cef4bb1d6d5aabf30765f95adfdaeab1fea91b93d6d9f7087f46e7783c67cf9ae25df16b582f0de3f84fd874c27d3ef366fec9ae022d1feda46e123f82fb6306017f235b498de304cb996778fe0bf5b3e0bc12a35655fed51677e1277a5d53d6d413094e9b350be19564f156b5bff3c85c73e6b4dabf0880dc9f268b62d9a9b8d66ff5c48fe3527b7b0560b82ad7f2f297b59a9bd885d2a8e8276c77e393e5a3f95c0ab989edd169dff635aaaca4c771988fe5f8dc3f84d184f634fb8aea3f3e793eab7ebfdb66347ffb5b5bf28bbc1e0bdc22ab7890242ae67796c3eded466132d62394bbfc09ab1b8277e5f05dc2d76e91646fed1fc141787c02df9de0f0ff6d6ba7c243b20c120235b2c77a7f8dbf04cd82f1a5f7565cf5ca3fa2bd50a2dff6df84a7dae426fc9e07dac5b549f19becd7ab27dde32e8c77b743f93c279e091fcef46ed7c7615))
(pk 9 29 0x3d7e3905706a708cdf1d97ddf32c05d79f074fd2aad9f4ddc2dfdbb1dfea53edc2d79727df6d735c9ab24f8cc7f516b05fcfbbc9746e35e1511fc1eff00cd8b55fac5421187dc23faa804565f0546e1791b83f2e2b05e3fa7e6606ee61ad7303b8457551b8e414d4481f8ddbf278b51704613dbc7330fb74a9c6fba09854651a085c227b6e65cdacfa5b57c5f214d58dc7fcf9fd689735aca3707adab7f400d955dcb35bf4b6b49dfbd85abeaab9c58a28ab997cfa8dc9b9fd6d894414f4ba37c722efc6b28d56f6a33b8fe8b2fada174836ffccd42523bd5fda41b9a9cc720c29977e1102c59ed6ae594ec878c7da3237611293ef7f3397c492a6a69ab69f5239f71b845bd87d0a44f37d163b852f8cbbf30dccb9a7d965199d5994b677a5d1612a22fb09f7166e3052bcf8c23a6a588b78f04e58a0de8c334120d572af5671a5263b0823545f8dc5bd5daeaa7ddac4f5bcf16a37aba471da55af554efd2f9a8132fbf51a09851657b1fc2ee12082ea735ff5b5bd916f6bccb6e1b9948967417f9eda17082e611fd6d0e8e5bda2ec876827fdb845465f0a13445b5dfb1a2df6a6609beda7296e605d85df0e91bef62d3ffd8237f9ff54cf0e93e8e7c42c3))))))
(br 176
(pk 8 32 0x614d8d4fb92f604ccb7eb69f5ae1f5a3527852ded7d5937c2e817acf845a0bd8f145bbdb856914a150189eb68ad92ea3971a2f45bd3ed7c5f952e3729c1082f6dbbe8baa46ec2538f89bb50fb84c2a76f6a345bbecd45df8cb4453cc2e34a8ee830378eb33bcabc587c61dedbf77c8a3bcf36d0982f3d59a6c5bbf3087f0d673da3eec33bd2a38352d4a2797cdf08c135a3bc17b0d66cd77cae456114b1dc1b8769b197cf4dd64e7c453c0130d8670fda013bced538462b351f655375b04610f42f31f9ee59ad6709b16142bb66939f0401cde1b7f8a7cba4d45ce6795e559f)
(br 190
(br 126
(pk 8 27 0x355bdbccc1526c0aada8bed357e9ed498468909eb96d5f5a3f402b68c3fe4991ea352ff7c73e8a5c020734ca84d35a542f63f98328c99470cca02fe4d31606c013ea5568e45b5d82116daa2b5cb51cdfc8f62bab609b39a6a2f25d95f43927bbfe6751d72b59b06695a539f9a1cb5d4e8bd375296e140e8a655f46e16fdb502888f6c4cd65cd35362dc133d89191195baba37cb83627964f68ab45afa0ad6b577d363fbab5d9ab661)
(br 106
(pk 8 26 0x4a8b5375986c9bb2c9bcd9af13010bee2fc4c426fbeb8b7db9457b7dc7bed1225daf7c1cf949a8998382ab3191cb5c9557e8bc218b1af130c432a9086be57b8d0aeaf16d05d1bad7b77f9b5afbbbe18c5b7f72d09b5d66122b12c536dd46e65f6b6cb1120519a2fa23ee32db7b513355b26dedcd35cfb9962ada3964968cb08b6fd3b56d4dc4f1c8f6a7450ad7c1746e0a7f03684c635fa6b4dd9934b4b14269b93266975b3089fbd851c6b9c7fcadedb6a72d8e5140a64f6efe2dc268de09ceaa278e96e7732db5466b4ba55178177b30bbe65827a55a77e8156cfa2d2f857775b43adb599f4b6d4778dcdece44f9f)
(br 76
(pk 9 32 0x3ef660bc330915dcb37265f74aaba2d8a197d3539742ef9b63a3ee82dfc3b4a2fcb5db6b70a1744f4acf917e34b372cdf5bd3d50468d86930cb5852c149d5ea751a8f68a692db85658635935a820ad6cca9cd745e410bddf008747de6db6eaa772d658614833e55c6db40a636088c4dd055accc02adb69aa8d92770ba35a509635b69f73a857c9b8c9042bc687429f445cd5338dc656e42a28660bc8a25ceeab304839b9311a6c966548b1b8fbbd499a9b96b226db094abcd66e70fc8c4f6dc2de59be8dccb9f9c31a483b9a70df356fe19a0afa6a374f9bb3329e945b964df998af281cdd0cd154e694aa4d6641db528b7ce7b10428af8b4257e09829f6505f8df68b68cad093d58b0dce11a376136d95044a5428a390cd2a135aa0abaa56baa8054eb45b3e350701de8b584b26ebbe6b426aa1764c5a225bb6cbe1169e693ba8c958b634775df798c4d69330d994acb3617)
(pk 8 34 0x120e26956dc1efdb2e39456180c2b3da5b04fe6a6198601db0b8fbb1abe05e59cb89e19efe07f2bca827a278f644e281c9b5f46e0af942b6d8d529af9a05e3a02a5cbe1181d5d0e85e7b70daecd6377f19e33ea8627a278469545594cd86ded6d30a3704fb6cc3fed8c6ed85cb3f316d6f551c81b12fb13c2699e08f9412590bde92e909bfafad1f763409821d8a46f2e555983914e47b4ff6e5b66603e68f57cf4d61fd9ed3da9e550044ed8fbb516eab2eca950eb1acd4130a6c2e2cc2f2a9f75a8aea6a0627d94cde7349a53861172c14f5adc822064847743a7715d8d36c05fc817b498709bbe3132b2de61fec45a17186b49a357a1746ecd9b642626e5e702f46610d226ad6da94c2e7634332da4ecc8b539f472278cabd9dddf456d9a97c4a9a099f))))
(br 171
(pk 0 0 0x0)
(br 180
(br 55
(br 151
(pk 8 26 0x66a6c4a77ee7b852f64defea88e85291cdd3340e8dcac5a76b31af1091bd4f0af25d47a3ee546e4ac54f87b46fbf8488a5abf84f832a9131dc53586e22f1adf6a5baa1e5d189d4ed641fc799a29919b1b8d6647b59b7f6f86f26953cca2865befb69ee0dd5669f55a728c6e87d7e5bfa269bacd6848edea8dc8af48b54fa379edf7228ca94df72d16af6b6bbeea3ef3d3e1fdecb68d5f6073861b990f83ab6b2916d998eeae0912b0cbef960cad73dcbdecf4e5d95529d15f71b915f42b3d8f47d6837aab2122dec3ee6c6edbe0e08df51a4771acbece7aaf343a03e527e265f96f013124da66560fbf7f14bf36639f37b6455565386229e91d13396566fcdc3ef6d8ed179556cfa2b39e3e61818048babc7b7)
(pk 8 26 0x46eb76537cbf1bb5dfcb1c613d937cf135166bdb4b66f2f936459ef28b6b6c52b77c9fded644f7d8d4efcda2f026dedcf5b594131605d7c8bfb13c0f370ac0e3da3777f7e1dec36d9685cbedd1cfd72dea9afbf657d88256395b5ba27a9df457b2b320bef63f2346ea515d378a6aaa9f6fefb9f68b266cd30eb9ba2793f1404edc61dec279857c2b3266cd94e04c57412d05e05e332fbee3515cdc0bc7b79b9eab5913dbd9be327d2f94f8794d76182f46ea7309f74db1f7f1f))
(br 172
(pk 7 21 0xaa833e9bcf5df7e96ca69aeded5f8ecfba08f957c28bc8df6c41db40f95abf4ab7b0ba12eb146bb51f637b307d16dc8dc9e13ce42b46e6acd5f228b637b22da29b6d57e5662b44d42508ed14d5662be7877656d6f7ed)
(br 42
(pk 8 23 0x7cba04cef6fe5f3ee643e5b7d88ba47719f79e0fb0a8275cab6a0bcc3459de3bebf4a9d5ab7f3ea736bad31c57ef9cf2556cd8b7131a93db6012da73e287dbf1f7016f68dc2bcd1de0bd565707d1b8acd45b7531cb5d4ecfb51ce268ab69952fb42b452c585bda26df18efba28075c6f357b7833ecd456b72557c11cf5ae6137c465b5ed7d1a93c6f0b9ed378ac3ee3019f4f4723efae27c5942a45cdc35fb752543128dcf6ff966fada65c68b750cc14dc8a6bf645b237bd52fb475955b5175c4f30d9485615fda7d60dd1bacb7f351d)
(br 29
(pk 8 29 0x6fcf66b5645ff6ea15db4a70b8d45d1c9563705e5f37f362deabecbfcf3dadd0b6dcb72b7dc8df5cf4d3cf7eaa6ab685d05e538af9e75fb2c4571b916dd3cd16fb97cc8b78b30a8b5f7798af660f7ed3b8937f73d863d2366ca78dcafcb7565744963e634beec716f347cf305cb161837ed091cf7c6eed80845f82faa7b6ac7337009bd87b2f8adaed504643f568c5e6efa370936ddf9672e0a2c321dccd5a377dd4f287c19575b824c51bd52a9bc62f43b669839a0aaae99a09baa115a37b3ed2aaccbe39b6904cafbf69da3146e327068733bacccd6d2fb5c7c33d41f4dd5fa9dbe61b292a937563a46e08e6d729f7237d72facdf41f27805e8cf6bd6e5df0082115aaabab337c26ca51b8c70ea0ddf6f6ae8ca8e0ac99283d4d61f5b4fa1dbee50afc5)
(pk 8 28 0x4d36f83f6b7b1071620f7e05f4f22ded7a6ddd340b88cdd018d5ae325620ea781732fb5bf2db4fab8bf6d2c8e96eb6d5025cf41aa8462b2d9bd65165b555659bb63b476093612b25f1f0ecc3fb0ba0bc33c205e3e5b3756d52846278f6769de898e4be8de2f1a92a8dfdadf007a9842d55adfda45d9aa71ca26ed574aead98e0e195595db615b14faa1afb6fc864f6839bea5574b6aaa73b473663848b3276fb4df669ed538c9ad5574ab5b1198a7af905871b8b45af6a2f5f90ba5f598b662827a9be7bee16fbf22f5abf22b4118baacfdaefb6ec82f0ac2dacfda64ed574c32bb1cbe048f097d6b6c073966b74aae12ac6e6a392fb14f9b8b4c53f0dcf638f96e8dc17352d8e88b6a042fbeb86abe4fdfca9e411dadcc2e10fbed4a898c9bf8150ced97d6d8a7d)))))
(br 212
(pk 6 15 0x27e9c7be7eb87cfaa56dabf1fc723e838277e73df6b232df8e6080b8b9f9efcf566e78d4f66139f4f56db49ad98d6e9e6b30182e5be7)
(br 168
(pk 6 21 0xa50cbeb51c8f67da566ea539f09ba906d4623d864e44438d58b7fca73eda094a82452ae76a109eddb1f73f8c687edd5d05dbf8fe9552c5e1db7e0e7da2f1aa2173e37013659f)
(br 108
(pk 8 38 0x16f7e773eabf1c92154f1913dc2b26cea12fa37710ae6ab99448d6cda799596db348f7ccb9a2f7258b9f36a5738f5168987dcea1189f54f8e2d8a5a7ee6a72f89e32e7799ce3e5ccae0346fbd8dfb1e2ea86b4eded36dfdb4b71d0a1be994cecf4df08d6c5b0b3d5f7ed42d9369ccb7346e598a1bd3be52bc6456a7596055c21347cdf86d54a584813b732cf8b6b39b1a8325615f736a11ad88363db81b952de9d1b82ecfefe794b1d62fb3d345eccb09026244a1a7cfa04ebaa508dc707de837cfed328463b53a66e75b95eb28bced50c9b63848ac1c72aeb7f7d89e8dc3a1f9b8399f6107c53f9b5c279e6907dbdb63ecaf6679d9328bae732ac66e03d50d6cedb8d)
(pk 9 30 0x635ae240e6a1da7cd6a82f8d5520de6b363bf79ba9bbda3b32dce6340ee7a513e3ea726b7f50bf4c20bbd09bbd9676d39e7f0d7db360917f1b178bfbf2d802b696ce71676d05cd7e7a73599b268d684e79cf7dc216f6ef85be7d7e73d506bcf26b9223672d9bd8c5c24de726c1fda0f79fda1f2f81c72efb5d6d3b9453df700b4f555930f2305b2b32fddf61744f551ecbe9b82e0708cfe1fdaea29e2219b87e2c610e4fed7df89b7dc9bf6a9cc76bb52f8019b1c8f856b76135ee6194d9f4d527bf124d996e75780a7a6fcf0575b52bed7e47b0bb5f9ba07c68d7e78727f9f2c77fca2bf53984ee352693720e6c120edfc7f00e275cb3026c8b5c21ca8bcaf44d3e7381daf4a20c07c73ea6cdd73c2bdfb1b546a9bb697e4639379e27bf76fd54d21d5b26e51e3985130e9dc83026b26cef36fc026946eaa6e85e54559fdb))))))))))),
(br 151
(br 165
(pk 9 29 0x28a7d1fa78573fa132dd2931dbc909a43bf754232e0a6cb77dcb3124fa0bdd378368c55bf00f377ba8b31d59cf26253d43bef856f74ebe74f8660bdac5b9eedee0bd3e4f95d987fc744d42df98c3e63c12cd0689fb95ea144d8e630387d07882eb9caf4dd427d03b7e19aac3ea2632befe13eeb3b66b1d454207e26f542a484d2c6b7eaf69b3e9c47dee8f748af5836eb66c74d991b7ee7a6eab45849f43f1e6e97e63482e27612eb2ce6e59fba099b26e73ffceb1f23fdd15c17b59d647d5efc13d42d2e2bf9f2ce3dc2ef87fb74dd5ecfa0f635433743344dfa1263048fa5d06c475ef8ab0edbf3e570af36c6857ff17df04411fc57bf98d134abfda69bf9bdfa05f1df79f401838d72e58c7acd8e2bbfd363fd7b2c58d7f98cd74898e633eaad1307a8a0a5ccbf7449129116ddcec161fda155087781502e3c836e1dd7b00f1a7569a2ac241e7ff74c67d7ffee59bdd3ad5a7349997bf3205e9b09e3)
(br 175
(pk 9 33 0x5b4b93e974ddc693437358a4bcaa6637c35d4dd12e8b6e07b230b1d6e48ac6120277f9f256dc971f0cfb73b18daa91048593f44c96e95134b60f9f51ee0ca5ee54416b34b9339f4df298e3f07a8acdc67a8aa4c7f4f834b31dff32a5facea65aac10acd7b84b287f9c6b094b83bada74f71a270a4bef35b29a9eb836fe8bd3728c8e998eecf22b2c54b365174eb6e8f5d7f6457dca9f49f631ac7c8525b0b2896cf79cca9f122bd1552c0f732e60b75ade94ab0ba52dd65bc53d83b9faf74f80c1ffbc4d3d4584b934979f1fb5b91af719727cf07e6ff9f94ee4571cd344dfa4d45d58f2a51db0fccbd441bf393e51653d8aabb35c60f32bb9a516a35ba5fac6b1f87f361787b449b32e71251196ebceb98ecfd9334b1d163d121fcbaddbf51e9e3f76589adb0eb7f0263217b7ef4a8677e759f58864486c1)
(br 200
(pk 8 25 0x1a7b73034db8a35f3c558d4a7a2f306d3cee122b179866db26b9e378939e9b134247be2e53ad37bf1dd37d46f9f8237bb995c636ad4a367e739ec655be9ce24dd1ae539caf3cdbd8df3756690937515b98de47e534b9e0d32efc6919a6caeff39c2e84a6c7b0bcb9cf8f863edb7849eb9e7dd3e2b9cfdf86a7756eb2e3f63c7e77173b7dedfe4fd2abd9bae77d9f5429b6fd2ec682ecc1f1f44c029ce6ca471cab646db73abdb9e48ffe93127372a1da6ebf25e3c1a6f60ff3f1a26ef70b61663ab07acd8d2ac9a1228f49efc1fcd98dcf7383d1f424d85e6fd8e0112e8bd4fc07f3235179bc6cfce751982f349e6ee4bbdd75db0683e098d7ba4dc11225e084bdd650baff32306cf99115bf82fb15d1e5796dfea50eacd3e7f)
(br 154
(pk 2 1 0xeb6f89)
(br 180
(pk 7 23 0x1370424ee07ca8bcaf6daac7b017b67adfa54fbaac9bff6f25ee7dd56635588af78e26d8804b63fdb79995de09360e03892c7aaad6673ce47d557bd9fe7fac58e97b41a84d6c6b9e5750c45fcf3239f39ec735804d29f57b097f8f904230fbfe3c6a1ef9e1e412d81c8d4aa26e787cebe6012571d660fdf9907d36b31d)
(br 192
(pk 6 21 0x1a848596e9b8aaacdd37d42c69d63cdf8563e7b44c823a4573b1827dd09bfeca0fdcced4faccaf)
(pk 9 30 0xc698d8f6fdd616b9bf7b4f3fde81fb735b4f01b7edee703eb736e30d356af6a10784b6fdd15f83cc8d8d32ff0382f655cdce7adb0969eeb3fe3d8c3314739b6cb4dc555c2545b6e77e85825b7fb8d3df32c0b0bce73bbae53ae2f6f78d1cecb28f5091afc6b7d1b6937983d8ea30b26fa9d69f952231a17621248e3b0bdee9932dcc1962ffddc8d489e867cf0681bd63fdf9bf5103abf63a6cca7e776d8cb0bd733daf63e8ec7cdbd3e08a303dbf6337f8d37f2382f479ddfe6573452b8169b47bfd17aae2ba544d559bd731d0237544d88e6305e296e154a51e3b5b9d654dbff36f9c1e6fd0491d8da29b53f265993be24df9eb1b5607e1bdcc2c636372897bc68ad94b6fb7fa4731b227a9b70735cdbf111d57140b1d6a32da7b834cd2a6f8756f3e635d5faaebcc331edfa6e8a0f0ea7d42eb69e7b6618ccadd2a2239572f65befe0bca58636ac2c1c0ba103ed7adb63db339f3602edc74ff8f454fabc653adb619bddc6a3cca3e6a164783cd51348eafd96dcc685e77c4883bf03dcca2079905e89849a917acdfb1beeabf86e0fb7c8ba781aaf26c25ce0dbcd16ad661d3d841a7e4ab88dab7b65255943c0b1d15dee8d4f66f95e9f1abeaad66ed)))))))
(br 136
(br 167
(pk 8 27 0x1aefabd9fc49dc8b5f96c0ef7416ff0fa8a7c638229afa6a2274594efdfb7b1ac0d8f6f63fb7e6ea09833f69c226f6939f2e1a68d04d5cf3bba8573fed9ee8247cef1fdcfc70d2f767dd6ac3749e3293c0febbbf7e5eea68ef5ee7f3b86927ed9451b07b2a7c4fea759705e158919627d5953d561f7bbbdc58dec7f9c6a6b8fe27b9ea3738ad05ae6c47efd2a09e3bca9fdfdfc59be6b378fe1aa701acb799be60ca6bb9172e034acdfb6019beac3f890346ad602a1fd62a29f4ba0844ef896dbfccb35f52af9c2b9bd3)
(br 175
(pk 9 31 0x6d857bbe7cdbc705e6f86b0894d20dd5cf9f499062ddf63c6c9372d05df7188377f906117530b1d94ef4445ba985bfbf7aaeef12035def5569b15dcecd3194605e1ca2b3e9ba3c340d6137f178cb7a35f53b857e7007cc66b1e51a71c9f7799a1277c58f65c6bcfd5bfd363e413fb9f9fbe86e8a47c765f07e6e0f9c9a55f95edb07a2641dfc4d15f168f2083906fca5cabd5a94b695106828f44d2a20dd94eee7b6e7dfeeb6a068a45a79b900b5eb959ceee00a888a6f98d7160d3711cacbddf5df45b83997de46b9edfa4d48c6c01511ad66a3b3b4fa16fd148bbdfae5985d53606d105e49802d60d30f3a5d56236766ae133da7b96e0eae19e1a6854727d53b966b7551ccbef15d3661738589225605b5c1e9555a5d1bb70cfd77555cf818df1d9dcb101b5c5450b58d6fd5221a8b51cc25d4ed42957b2f93f4c3d799dd12a570b09fcf09ecf2c71c228bc4591c2b8366eea8b4f84fe3351e9dd5becf34f9ea2da7844eeeb1b09fd62bcf42b869ddd5d7ce73c67b9e48c16ab91a60e4cab13de81b62010895716948ff22e685e952bd3e2b0893fcf6b034d7b633cc1a293fd7be1ea52e7359848dc12c64c1fc37cc2269f5773dde9b1d)
(pk 7 23 0x3923d048dcf9dd2e79893acdadcc1b8e92ed609e722f7e3e269d43ca72781fee8d750a80574f37c2bf42a08e0728ba84065bfe8bf48b848840327a9d0417a6d406baa8b9c7d1b0789e1d699a742018598553fbe105a9ac179a4cb06875466155a7d2e3e0f7ba27c51fcef)))
(br 126
(br 159
(pk 7 28 0x54f8b08b8514f5c635e2070f804e7c13181a71b4a73eb34fdd167d79a598ef54f75c5a0b96013181e2f247798cc084e3d32f7cd319dd09ae59df940d39eef84cbdf1c45434ae0adc2f741f2152362dc60d99a5731bcc015d34268beac8b00b348bca77b5869eb3181cb6f75959a66d59f84d1565716b357e57bd30ae8603553e2c02e377b2b8837b939e82d39b104cfd361)
(pk 9 33 0x2bf0d58d147b5c1ea1b354a00ff81a1080708c5bbe51f351bbc7d95067f63be29bc24cd6ef5b88a5a6efd76683dc28a6aa31ff1b322b4f1cef834df098bde2cd65ceb11ad37983c352a970fe08ef8a35e38afd4296e1e284c020f63b372915c4ef15d46c7dec15f4d433d7d83d2ecd37a2b2b0850e2c90b11c775447c65f1708ae84d15e7563d0a581cac1b33c8abd2dbed9472ff6683f8985c26a1198c3bf4dbdbed8ef337b29ae0a293435d130a552ea335eacde26946ce6c636994b1d89a9565452fbfc9e7083cb677a2987dd01aef7baa57f8666f7db3594b74a81dfea531b5c8dc1638355659dc2397d9be2c4f4507bacfe28b8eba8684d17b9e2b1fcb66bfba974daacef4108984f634dcf59b5499960d2dda67a469b39bc1eb32f73da2907ddeb35c9e6993517a5594b1779871a01f174a5a477ba8d11ab3bfccf2558cd457f2bc2159fc79abd9098ba65bbdc3a6718a1a4546c174620b4e69a6010f1ae51de12932e362b0ffa605d4f8b4530915c68c778adacafda87f0f22f379e635a6a3348058eeb2e39ec77f9ae5d3652cfa6a750d8047b32ccb441a2792fa63f9f87e32e2dd48b6a1f51a2d599))
(br 106
(br 191
(pk 9 25 0x8294bbde8cbb98caaea23ba2360c58a6f2ce36137ce34e3095c8b3f95732c61030fe22c738c58cbaf63bc13362b8c2bb51ef72335560b8b0780f7b08bb969f1319be3bedc4a77b4102ee6e7458e96265927c6c76f660d56127b0996e933184b1d56485c66a7a49c581a1d6f939dcc65c1f31a7563bb55ee3f659b0348b1ecbe4fdcc03d3b3016d3e34e0359704215631dec19af367f8753ed49f26e450be2cd48e9b3538e51ec1d699feac9a7f8c95e8b07d96717793f0475cdc9b135a9dfa637d8ca265b2bacdd2bee61decb84dac70e99ea6729676b29f4dec7c3b45a6e91cc6cbc482d4168da2833167b16fc43b8a8b1d970d52e3e77acdc6769eb5c1f33d7dfe9f25c746ba60fc683a9f34cfe0fc1093bc7a1aa2598e4d6ae08f2cb16352e9f07f29de7a2bb5904ff6b0f9934c2bbdb98643f1d63b961f0682cb163d13bc3bd3093b585f7)
(br 166
(pk 8 25 0x12e1ffe9adf708a8aad62e73bb8e6cc64278d31bbd9438b17fcc41cd9f1f76f6353ee577a3357d2f17848b1319f7cd4b94624ed63b8cf58432de97e361f9e61166a08df13df14d456b049ab35afc422fa8b829e396039f236bd82c9fdec1fa9b169b52270bde2711acfa86e130bacab9b28e366ce02cf4ff35bda2f739f71d0073e01f9a3c24bea19f70474de984f0b3bd8b73a8b4c75e6bee1373)
(pk 9 30 0xd323665a4d94d39993e7f35985f7c4523c7ac32721056553991bc47f309cbab71d0cb0e9ac2e82f8bbed77781f04e2a721506b4e3a82f459af732d33351cb2a48b5d04ef3b5339f65c35838d14e91f8805533b5c72a452eb745ef60ce98fefb8647f118ef714f9e8e56ebe0187e0d0fe0657beceea3358074eab32eb04bee9705b1a196a1df4e085378bfd2ee77d82d9a7dd047467a0dcc6bdec3fa7cbeab3b52e6a0b5cc466ba5c765f093eecac6a7dfe8da08fef4d31fc60cc9ac23417fa5d8d7d875858c9b00f4cef08e306c6aad2e08e3bc1ee1118e4519fdbda2c11cd611b1a4f03f7f03da616236827f91cdeee6e33d4dc3aeba9e3d83b1bedf66b853744c1f6e3adc96efa6e96eaf3727b0ae9f970b72efb6b1c91b95291823cc77be3bf5c9f15d8f892e77bee0fefde61517dc3fbbdf6ff4daadbdb884466b8d3a0a5e7cfa64320f03d871a17e3bce1ab094bac47b488ae39e291dae4dbee1612e3bc41d6f83d9a0b1ca6ea1656b83a827f0752ec691cfb967635da63463e29f6697c65aed46a1baef0af5626a6dbda88ea4757eca6332cfb9d7ae60c7de0dcceb4fb299baa1a477fb6c334a84abf27e5ce21e3b65635ae5f27c5)))
(br 112
(pk 5 15 0xca3f26afccb03daa2f7f241a5ce399f822246b620e93566ab)
(br 166
(pk 9 29 0xd2d57379bfccb009ad26e27dc3b3ee6b798a23b88539f53673379c2b2fae62465962262c5ceada663193532f3bbe9334db3b8cd3cf7a95762517dcab8b22ef73fddf32e5cef1ea2c2f184d26ceee72c33e0a4cfbf7c4f059eae632aba5d56af6693089c729d561fd7eb9c546d7b82dce6e9de7aab7557b29483720c01cde266bee7e99759fa06ed33593fdf7f93e3f29a58bd22c4a14ba8f67fb59c4a2eff45739f775efc138825eae6e713cbeff1947c5e106c54d7fa878e4f99ab11c8ec404255773f102f1a311ccb5ced7dc3fb9aac46e3b0962128a5567583e65b8dfcc7a72f8ac2f5cca7ab22bff894ffbf340be94e460af3f56c6eb9fbd4e24a57786655f58abe28b08cfba9cb3bb4a54797c8b4e4f0caaca5e2c775a3dc676c5e13cb995c278ea2f3b4e2560478aa2de8cb3af1b0455d96323be9cfba2cb6c6d7e53857c50553d1fa613c3aafcc27595efdcb61980cd75ca58a48d04c6893da2558d4c99612ff713bd735280415dea3c855a66360b5cc693c6afd51a2aa7d38f5e7d61602be35adae8b6ad31ed178f57cc69931b7b904663ac2f8f799ae4f99778a1e35ba05a2f887bc49e0f6178cb32eb22df70cc9489fc8cf3131b690d)
(br 201
(pk 6 27 0x27c24025352399af55f8d306e6a12fbbeff8a77a66e16fe8d891e2bab7f7ba6477c59dc7dcdf6ba84fe2f95817879da1a97)
(br 176
(pk 8 31 0x16f663d252fd8da282c9f6b3de26352adc726f3ee8215b4f1a35f5017c59653996828bceedb3588e608e396356eef1a6698d82d371cbab858d52a9cdeb7418f08a57411d3b9bce3a6b7610dde27f38f7c3feb94e2527f36c2c632bb8553c1e49a9177c7ee5905ac5b8f196d3594dc2a191eeea73787ffa6354ec3a67e92933cd70e633daa674522c8e6434323d34cd67f8b4f389fd46ea973b514454548b4e768238f69100c2cb3a2c9f8f27cfe3b699c59e1a971d2791e3f9f72f7034c6d30bf886ad6a9ee462151fc5b6dd5a798504ef035a627b2d452f8e34cc2efb34727d31bed4bc4d3828a69e3426894d383d66778e8073d3ceb27f399a0b047709da0f1fadc726349e6a975f0777b65)
(pk 8 27 0x173413740657bbec6b856e6307bf7a3648eb9bee356f984f7504c8ebb99598dafdd407a73b4a26354ed4af59b34df5b8d42f2aee63a0793c1f9ad04de34fe90521005ea379aea7ebee5f50a9d45df018fd3ebbe6b46dc39a3a309929a76cf9d615859854232f377d3e76ae6ef0c8fbd389e7f07e9f759cba3ab99e8df55807cced13ec3c8d09817803579eabf5b479ba9507804ae2523b6a5cdad4a4fae641aaf5c69db077a99abdcd68db5d4ec637db966a94c62bb5cfe0ffd58eabbce093e6e6e6cb1a991e9aaacf63bdd7be1be7de37da8d41d9f094aa9a9b8fea527f1))))))))),
(br 60
(br 172
(pk 7 22 0x1dae23911aa30a05b37b4199c68dd38e9a87f3245c68643ce31b98c0b94d4faa1a29acbe1988bb232a3b0544c89bb41e1198c11a56370f64d9193c395ba2a0a8fbd1355c2332c64d7342dbbc7c45c6dc6c68d6e353a4e26630f86b01a9dfab49e61d3)
(br 164
(pk 8 23 0x4dd040b4bbe9178ccab5c1dfb37c230cc0a323e2b63ed0dd9d14a37a711f075c504fe59b8b96a708829e9dcc3bd8e2df5f11ee23ad36e43e8ad78ac8be36b97c2e3ec2e372a9e8cbbee599618d1a0bf47aa3c737cd677069043ea19e8e62c7d8372ce1980dfae5a8a0ab5e6796c97828bc14be6fa4d69d9c32a5e981659ada373fbee34df5ae823950cbe9722106c45cb61f1fd14f51befc412da2a322f327aaad70f83b14d78dc65bb9af6606c89b2e5c973ee575f8d)
(pk 8 24 0xf27d983c0b27888e13f8e532b184f4854e6118d13d31851b4ce6e13ef7117977e8f13707a9d2624f1a17da122bdd74d31a1b28eda3dbf8215e692aca82cdd70cb6f9f70697db6cd0cc42a0268fb313cc60a7f31ab33233b515bf32d437d97dc4141e3fb2ebc2798cfbb4ce435416be51f0c6cab7b7131a0a53e883e370466581b44daeaa297c6b3a9d7bb1dbd9eb7e169ede33559c59f1d7bbf45bbf6f71b856279c9ae27adcc60d8fbe985113bdf881238e7b46386ce2b6373eb298dbdb7f2a45f7b8e414cbc1b917a9da67a84c5bc71a11f1b9f44f31b5d4e8b2baf14345f4e3e0bd9afc698d8e1f5ef065c19e27caace8a0834f59ac760dd05495718bc1e3db179210cd051509a869b97051d)))
(br 52
(pk 8 28 0x28929e1ef69aa73319e9be04ca6bf913ca32657a7c6b4f8bee70f51b1cd4ef3ee76703727c1e8dcef645437580dcfed7658ae13d3ee777c3651329fd06519edee45fbf16dcea3fbca36f618cf9ba7735b8f341d639f813d462682d71fdce19879dd1b77cf4fb874ef0d064b5a6ded962bb1c6bd71c87c31ef984fbabd6ee2396b81369b3407372ddf6f669f194d15c11e38d75a3e77d95c653423453d898c913ef7b9f91ba8daed30a0fd6c12664f0c77dcd6898fbad65bbc0db18244765cca93750c3478ce77a2b9c61b6fc8301ba8c7e1db8d947e2bb9cc49f0d1979b8d0342ceaa777dded6583c330fb98d115cb76b11b82b4d1b0ebadfc86f19d60d4189f5ad469b2cb4310dcb81a29a3fb2dba39cc71a25e261d2d8fee373af79b7efdb)
(br 68
(pk 9 28 0x1a628d96eadfb1d165c0ffedae06f0465c987f199bd9bf97fde0167e62570d7efe3aae57b7f2a19716ef0c5d5b398e9b2791693aa1f74db2c18a2df73f0ccc6f6a5526f4c889e57cf81085ee8895cde706876627bd5ec0a7f7dcfadcb8875df048e9a7c48e626fa3c4f3ea6e230cc2b946635713e62ef8fe27b8875a71b0f63f9cefa9adf83a9fdec9b86246c7a7ca6b1c33bd8652dee364fbee7a3233f827c78ec59bd87ddee3fef29da8171de15c2e2dc996322bb7e04727914adcdf04715ddf70bae9957f69aabc191333b8f8b46d45fa2b86d9857bb3312cff5ce59f12e9a7e11196fde2cd43bdcecb514a8ff043eecb4fb9d2122932ddfea1fcd904ef7522f3233115c1b4dcb966537f7827a3c5732ff505d422a21bb66fcef9fcc5a4737c3111917bf70a370a6f16a6fea8d4ae1ffdac7b3242827a9be3)
(br 44
(pk 9 30 0x4f88b08d96fd359aeeba262771f9bafde0d0638d06bed6ed747b226ea53f8c122194cdc57478341dd06e119aca9a7bf31a9f7f2484832da26fde3f7b52ae3068743e27c5e4f93f5708c4f6b8fcfe1ff340b7183d17adc174e65f3ee323b77c572463f669167d8465857a2b4e398652d5c55753a3cf7adc62b51b019b9b34e6cb0ebbe59f18d43f3177c22dfc587ffa2453d68fc3fb3534c2227a68dc570ebf5c61e59ff32e35a7c8f4b8eec6bbd960488e902a118cd13be0737f25a13c7f4f87ef60d5c45a632ee155ba892ffa039b2c7f6fd5730a54a69d611a54ef0dbf906a4c3be3d2646c130e9164a43603992e8dc9e45a9a4bb57f23bc3457b3037106357165a9dbd82a4d66a44c2dfbadc69f1ff28cb11757657ea4740a8aedfba99190632c9f75b5cb6ca95309063fd99add46b5a8dc461df161b113d32db5c7f0e8368dc3cab83ce52039bf90ebbeb3fdecd356ce32e6c8bd29e0de7)
(pk 8 27 0x6d8d62b8af5bd9aae82df9e87cc2a30aef6cb25d680a23c7b2d8d15c2ed99295342b8e9a78e6ce18ace36ef4f9b624fcca8c6d404f1a20e08ae032289fc632d056b5c534b34f906c69896b6736cb7f7841c11f8cc27d965f0baef0ccc6e14a96c314187eacc775b3c58d9cc4d62ba6ee3c684f3f16fef8bc57b3b6cd846b2ae77dad3e0a3b31ccadecd04b77b0468290d118db622ecd8edb71a5504c6a9a1d77ca2909e836256cd74d06db6efa53dfa06eef2d0cc7efdfce06c95b39b3da8987c2e95e634a836d77ef7948fd37ca29ac7930b5662bd10d226174dd31a093e8dd04573ac161151b7b998371aca5f27cc824517a6c626cf6673ed93eb6738cdae1ecd)))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.result
