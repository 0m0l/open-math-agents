import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4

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

private def cellTable : Nat := 0x1000b1800351e879e001ed000ee3caf2400370f1bc5000d63c2f0400340efbbd0006e3baee1e676e001590003f800701d875e001df000f33aaea4000c4e9ba5000e13a2e8400354e7b9c759cd3b2e6400196000f2729c9396e41da71e0007b0004338ae2400328e1b85000498004e9c06fce0b7d000ba8002b1bc6ecdeb750005b8002c9b86de000e1000b536ada1b66ccdcb64719b18005b40009a000390001180081400040d5b546b1a980089400028d3b4c6a1a535ad21ae68e00044689a18006e9a067e001bc6799d80017c003a4cdb35000ec8001919865cccb2d000e632aca19c64cd7b25000b98006719063cc8b1d000748005c18c62e000c86298980047c001dcc3b0d0008b8005298460e001f7000f9800809805fe001ea5f97d302be4003e8bdaf5000302f2bc1825de001ae5d97530aba1885ccc6ae50005f8005e9705be0017f000538006c96c5acb6ad45b969800574002460010d0001e2cab2400394b1ac5000e8800794003f60002e5795d80009c004460001e569592b6ac15c55e001e8559552beaa16054cb0aa4599512cea84001d600199000d829aa614e52ca7a945a1492e2a41b051e000bd000d228aa240030e000f5000e48006d9404fca0a7c5093d2869e4002de000ba4e9398002c4001160003100105800109344cc9aa65000128000a1304be000364b92d262964003ac95a55000e78001692849c94a4c4d92526e9213848c9da450003e8006792047e0012f0004023a8e11e46e00097000c82328c4001348ba2c4691580015c000a889a250001f80084c0003887a1d0010321a8611042e0004f000192128410a41e00058419052228240034481a05000bc202804001ca0008c3f8fd1fe7e1143ec909f5000a98005f0f83de000c70003780076c00402001fc3c8f11e6784000a2000343b8ed1de760f43ae0006b000e21d2740ea39c7a9cc3d8e580033c0028e00197000891c2700e237c719bc390dd8002d40032600077000da1b26c0da35e0018a358d51b66a400172000a4348d18006a4002786799d0005019a660d032c69994370c91f26414631e00177000478001d40023200040308c1800120c02fc6197c310bd800620bc2ec629750004a800500b82de0012500038800510b42cc5a965000a4162580b62bc5c95d000cd800610ac2ae00143000368004d8a829c5494c2a8a580037c001c600130288a1146500a427c5693d000b28003fc001084d934270998003c4003f20002d0010f8008689424e0013f000071224809223e000050000011a4640044c459142388980005c000244390d0011510a4208820c4a905000f8102400961fe00047001148008807c1ee002190010b0f23c07a1de002150000d0ea3a400410398e41d87180083c00418378dc1c06d0fa3607e1ae000721a8698002086819c4b8cd000730ca3209818e000ab0007d800224003c6001e01785d0be2e06016c308b50004f8002705815c2c8ad000688003685414c2a8a41885113a284001820014c1384d80069c000d0258950004c092244001a42388c130458003340030021885000c680071c00056000180f83d8000ec0001200011001160721c03a0dc1d86d000ff06a1a03c0ce000660c83107e184003a81785d0002980012c003de002100a8290561402c09e0005c0982505a1204008e00156088210821004407e00091000df03a0e4001500d835000b40320c4002ce0014e0581502e0a40014600182048118003e40031c0781c0400d800584000f200134028090160440015c0380c030050260201e00c2780431801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x30000108000000000000000000000000000000, 0x1249609e40000000000000000000000000000000) :=
(br 159
(br 140
(br 146
(br 127
(br 122
(pk 7 22 0x21ffacc38b769507679bfd2db35c39d271f7293498acdf46b7c4b2cf2205a6c2969ae35db272af46b2c90ce222f882df59f44a78ca2c3631545613996f8b46db389ed4d1b2652928c4a85fa20b3bc1e35b6d8d34ded34f945888a0edd3ddaeaf02ad6fac6d3fe2b1cb8ea944b6f89c90dfec31a84ed9c79a5dafadb01b5347b562a9363fb)
(br 115
(pk 8 29 0xb55c73099d342b4f05569ab274429317773aba351dab5bccb5688adc46617d109ae9a632d3646283fc4bd9263d7a359e39dcc4bb97a3b3ada341cf713a62a3d13d97423c731f255e22dd35c6e9b8aa1618f77d3089d41d669b09cda52ed62dd24cc2cf5bb46ad368dce4f7ec916d91e8b0639499850ec35bc9f8e112157f92bc2130b54ce17b97c4ba2793b3e033ec8a337ac235a233ee88a2354f154566b888d7347d4d8ad5e9e79b31570d4215b1daa8397e6584eed13fe9d6c19349d1096bb713e1c3d9f0d5ab68c7a237da0ec96ab0eb451f7932e8c35e27b25ae23149410be89f3eb3f27969a22ea09df828f)
(br 101
(pk 8 27 0x268144bb3e575dad6e72c77dff32c27584d7d3526c74f5468de967964f342728e5f36abf67d81b0294296396f88ab998e2a1c61542c50cd7dd30710a55631569e65addf714ff5b8148b6eb43952d8cd760a1b3185ce5fb189b8c4d63d3064c4b7d817d38e13a97c46f33ad8d1c58d868a4a31177dcff6493a13ae4df8dddac122e3951add5e0bbef24725f76b1c22bfd30e054da68e41497ab7e51cdadf4c71107d339494735a4d6fc6e6c80b8e1548bfce56b7d05e9d5)
(pk 9 26 0x174acc0b146e83a4c73aa2740fc709dcf7089f8c7fa7accb2af15828aac928b0e1564eb3d1ec6838168b6c7a6b94d68c7d31e53d55229b302c9cc65619d4bfce484528fc34d8a68450adc293d360b63f28ab70a63c7bc92d3d1aaa64cc205219084645f13398f14d2ba6eb9d184f526e0bd0d276215bd1b884cb7d309869e0399df105b1dac0a31b591ff456a3bb47a30d796ed711ad0f3425e3505a6d6647a1aa31ba4fc2693871e78b72e89d33a8e7261d221ffb332dd1f8cf722052b08d34587b7a69fe26ffa1d86758f4f6839b55ef2a1526fc2f10fb8a55a758d69688c7a6d25a8c78d24574c933ffc5df7b734be9b9aa9ad1c9819e4b5a8fa42d3113aad67c68de8e58df22b56a4ec58d1b2362b562d9aa94e54f0d4b61646b1c4df2bc82b13cc576adc06d5e931b1c17b14e45e67058f13cd31b8618fc90d92f4b2c32dc6b4e7832d6e34e2c62b2780d866ca8eed6ad6ecf1aa3f84f271b31cb48d5ab5bb6d4444e2b32cfc471a7f62dccf72c77dede9658cb70ea22b5469b4d1116fc7158bd8daaa42ab5795f6e125))))
(br 112
(br 162
(pk 8 24 0xc9a48d4ff2c4270afcc7a8ca53557a77829934542512fc42df90ca2c60ec42f8877178d4abf7520bc8ed92f52d3903c0fa23d89b35724f50a2c43030a0287ae8e6cc0a83fb8d39ff469459b32cefd11cdf81eba0b28f6a1cd3f49e1d916525ba61b21f518f64239457bc99476edc53ab4076ffe0dd2da5b96384e4b7ec6544d1dbb431879190e0e77e4762f5f851723524471cf6aac77e78a856fee243e25ec71a9186bda492f47c4bc665a7b1856deaa7b8ee46d5af7438851a1da82b32a368e70c2ab6358da734c2fdd02c59f10b02ff94dbb36768cbff19b7673b)
(br 122
(pk 4 7 0x127ee128397ec93905)
(br 208
(pk 6 30 0xf77b9df9efcbbad60b957a41992c519eca4bb46b50a28961b7435ad37e69227b9bf2eefa5592d47edb62a3d3680e62e1bf230ee779efcbb9b41afdfd7aa8f624e5ee43c1)
(br 114
(pk 8 32 0x29b254705ca62edd439ddd66d27db65261405521e050ec0b6b0156bfb3bf2ac1ec9109a9de676d8a1c1b72650b2dfe98297a18ff7ad7f6daad1f6c9695267438854159b9c16c6f8a5aa331d928759a2951bf696eb18d45eae5a1cdac996854ff7c547ed746c8abb4420f3fe8416ad2ea5a442ac359b19b4bb96d412aa353bdc2c9638d93ef84fbe73adf15469a7fe915532b6cc2b0e67184556f4b15cb4d1dd4d441de36da91fff6ba8bf2c0f31e4d9ea3ad65b1089)
(pk 8 30 0xa7c7f76d889b486ed2598e46a160fcb3e5f299ff79470b3e5cd59947308be63db8a6996f6b307247d8ee2357a7b41c16c93df9f61d98373c57b9df90fe9369688b9c3cc1190337d9bf2ee4642113ddf2ca5c74dbeb248d6b2189c6608a77d52036488b93d154fe59ee24935bc1983d9eb305a2451c8e9c23b7c71bf64b1c28fb520bfbf2dc150d8a4467be4b1dce2f852460ec1e7b0be0a30c6d5f24c839bf233e5fb9844251753b90d5b831bf11778fa0be23fb0952023a2ab4afa0e3555893ed0178e0ac277e7784926fb82210790d2cf70760ef8f51992a088b92cd97c4af95667192f89199edea8c42f7141c712e412b7324d437f075172dddf825ec43558270417bf72dd2047bafbb84aa321dbbecd93bf5ac42507053697a3041e4f7da89bfb70eef75d15)))))
(br 124
(pk 8 24 0x7951228125d328bee57ab767d79de2748a561c438d4ef324464b193b340b2df874c7b91516fcf72dea7e4b26c8d4974d8ab97d6194983c43958ae413b8d0e2a158af5ab4dfa995816ff3244ea5ab67c3ec58737053c8c18d3fc28dc7a4ba6d152622a3ee254304e9b84e9ddd866fcef51092252de14b7b170ac896dce5d4d21e7cb796e4abc2ee1b9d3e252b16779bf52fa9b546f88959e052a9a8395af2fa5b8b35cc9af7396fa6618922d377a399f632580cbc8dfb)
(br 177
(pk 8 30 0x4dcecb34f945c659e8ae4725e21974a2e1df750e024c1dba6ab78929b3c4d741d2d35f4343bd67bf156af88c733b211aea2e01b956f0be729f611afd9d24f992429b01dab11de4f5c5987f652084ef56992bad5c5a6d1486f779259e5c9ae59966f108589f6eb5384e2ec9d2d1c4a4c5ae3c6b40b98bf649f72319a0fd2294ece61c6b80fab6b13bd2037b8b6e461b46625f2751511cf70858a5a4fb97ac56af4868a5b70dade49f2ec5936b2fd96b8729fbc738e27df6a38855aa2b2b56d58b5b92cd72ea6c0672f7453d0a12fa0b)
(br 115
(pk 9 28 0xf73963a2cb6b280c0b57a3931059b2af6298e248d66fc21fb3eacaa2116317863163bdcb65905372b4430704905cdd5a5fbe22fc3b8acf1931d926fcefd83795acbf8b3399242032dc38c48b2b4e59e4a4eacaf5a8bed5643b75361efdf78f16da0862dde22c88bc0517919491baca4fc70199d45f63dc8fc4ad9b31e0e6d3bd6e7a63b0c5e4beb7393bf05d655112fafcf755b7406f58bff27787386db2613a9337ec19c80be3f97bb4677a8a6d2c275ce870514f8e4b7d31058962cc70cc256e818c7ecef3ea684a8e93a2a49f0910b247af898ef7e638b6c277e558f5652597ef88bc4316ad313bd46bc72ba4d7db5c16cbe5a37e4277984d91cbde2bd60b049ab77545997b74da0b4f8946a5901b3cba7b6494b0c1eee4282c0b415333adcdd6386fa2dea89439126cc733e599cb2746aabec97b8909586b368cf6226b1bfaf3de0e2b462965e6fd5e6d1b9762cf76b8b66127a8e8bfb9d98e0293d444b165d119efd5e9b4e8be3a4c7bffa6b98ff663b922e11f0c27c395ad5472c8bb2847dc72969bc1)
(br 187
(pk 8 27 0x18e126fca55a6b83bd25d7ba4d82593c8e7872d55bd9f0c5cbe765d60c5917f6a2326760613aaf4322c6b10b74e2c7ca4ef5487b288b9d98bb6dcee121bdce29e6ae8c27a94ec9d98b88b062ceb09396dc4f93599c4b7c3bc8529e86fb21f3cb7a5f495a4f73b6cc5c449710f8e0edb6d565beda3518a10b9de51487874d6f4d6535dbd3cd694e2b6c4a2f7b974d38272e770a4e4f516383dca9330b3e947bea89d3567d92c71aa82b79c56b1149d4a256372bcb9d159eb2b0e6c317624eca31ac9707603a4c6a318b63b0d9e598d)
(br 109
(pk 9 28 0x2893a1a872f74337e22a1897365dd24e8f56bb703d88870e62e6935f04c131731294989d213c82a90e9223481eea1f045ec95983c7a5d3bd368aad34b9514980ee10c3360bdc93c2fb87b44f4dc984e695d7de871093a7cb10d36d1909111575efb78c163807365d454b748f5ba69f3864394a87036e9a4450cb28a219a8d6d54db88e45e9364b0cd72eb04c5d8e17910365adf79762c27476e3a8987165d1098bb046b1b964d2e29b21dbd15aa3058f6ff70bd86a288ef72d8f489ee622752635b758eccc2162e5b18db8c58f0ecf708196f112b6c8d24f9b26fb56b1e9745b93b26d1927167b989118d6b04c5e7c7de623123a4863d01b5992f80e60c5b856b2efd8a2124c49d4b4064316faa5e17b8948c5e28394bee88e18bb15109218689ca92023a0e6e91291cfbe914445d6274ab36adc9bc968cf651523da6f0ddaa74c5d836fc8ec093efa4f677b4662e4301d74314de9fb148c5d888c580793b46bc225d6bad73b)
(br 193
(pk 2 2 0x1ca768b)
(br 88
(pk 6 20 0x10f55e1b01df151c9d12c5a36da882577087255e3162ec73b08489f1e134b88444ef905735aa649de193bfba68a8d)
(pk 9 32 0x9313d4afbcfbf951359856b62f678262c13a120665f154120190892d1a92551ab59f348bb7d2179acc759135e2e2394b69a32e1275493e48b8a6a80f18e459bc44a898b89f1582861c5aa0f56f6b75f2d667bdeb1ad6f70a2a2c86cf79632d9ee274e58e16445b93a036a9bf68ce24f637b9e33e13a2a8cb3de55b862dfdaf7639c816cb1ad9e018c582f2ad6db3df2d51a9a3964b7849b26bdbb84439f087ef39e2c7b8c8d623459088b855af118b9c88ab628444372ef8721cd1a9b587c6341eb7349588514c4e53e33eec35afec0581fda6ab97db0d8e984eb699db66b9a54afbd20785a7ce472a5f899993a69d553a3274b5c62f8d874dc20798b889c9c5abf784e9c96e1d1a13accdab119ac46931a5d3296d884e26bc4704d784f0cb78b246ac343a6d2a353eccdf79c449f6e447dc275aa8b31738abd1ab213b663b4e58bbc29b9ed3bdb66bbdcf138a351726458850e9f5159a3534655e93cf28b558325b3d5a77b24a6a4f68399db6af35cc5c4516df94d0e8635ed73b16e530e7a13a72c946a1d6b57a4cc5c87c15d))))))))))
(br 122
(br 162
(br 111
(pk 8 32 0xd2a501b6aa3ccb1113e368b7097698c333998c322cbc4bda27354fd270d24fa6ccd4f4a2213e32956d3e8d7f95e19219f69a5743ca2e432f5e669f04eb6a77f85186d2173cff568ceac3e34d8c7e9312b489edbda212dbfd1b36539a43dfe126d7b9ca7d165d12d7a697fa34ff2afde3e29308f1b4a369b3de139769a4e15d2b0d9eff4696dab03c842ccccd3ab6a8ba5526fef333a505b18fc1e5b6105c15e94f465a0356856af0c72c3a8da7d0730cd60b23635bfc173661e7bd6516ad330c943bbe1a7d265544aaf62c7c4cab54e35398f26cfca99cb22536f6b18d6c9265f2aa345cf790d8ad1b32c173080d8f78fced2f6310b4a4e7cccf85fe76954f736ae9c25dd581f1e12ab4a94d3ee48dd292d27c69a73c57955bb5)
(pk 9 23 0x768c8782a97cab7d768a62a199b2c37d4f99044aff83f1bb244af70f49db91941f1a2db3f8448695712322b5e9eeba0174f7687acc44976a1269624ba6107b4bb5ab5370d39ba07a7c2e87ad4556c5793bd55b4c42db6c76222be5e28abb754d41598ca59baa7a45b02389b353585537aae4622207f6832e16797974d59b7c5ab0d67e5726c07a8876f555d6abfdb496e9223811dcbd6144744e1a095cf72f129474bb507648e4ddf432c4f6d5290ea4db6df636fc0bc3349865efdf7a6c331aff16d1df0a7c37af44974df9856acb0c2227bf0882fee31770bfea594dddcc945bb5644b0a371be6ec93b4a76e0b1657235923f113183867fc52d23a1e15cdebd08762dffa375b8298545bf188b296544b236af8c269ed7d7f83cae45aa9f16d6404712c1d9ac0fc19a77cd53757b9ad))
(br 166
(pk 9 26 0x3ec144455f45ecf23b25aee62ec42b2d3bc57c15ef34559f8afbec147e31127d878047a38960760bf6011ea3156bf6eaa0b33a6b0c492039de35e485e7682f9a3f2a937d59bec7d2b1d98bb1234643c3fa394cc3be4eae67a68552db49a3a0979e25cdf89de9b2b93425be559de9948b808e57c2efc4740ba8b24bf1b84bdcab57add8ec59e795deeb5b88e257c3c320a4452d32bc2896aefa768788978166a34655a5b618bceb6f8969125af17777adf5bf30c3cef1b20fdd26c9c0f4db8b111b2ee7a4e57fb0baaf42bec22d58cb19fd25a833b8eae999c9df41e933191de548638ab9b4574b12cd75e223f3513c3969b4b3bcb66e9789a32a3b12d6870ae25a87a5a4302927a560d1b21a6d4ca49bf7c52dc317703817840a6a359b4bb411275719eae1eb2152cbddbeaf56b7a7c4f7cd5ad47468d60f269bf1acb214d2af4b60b4f9c589b47c66a4e2b017473e8d8d67bcb305b7814840b1a4d9352bead60f08e90951e6c2eed336f5ad74cb34318829f8ed2246c0397e55912a27d31495902c7605c9b2ca5add44dfa952dfbf2b77c0b76bea946ef70f36b4ad7f7aa8f)
(pk 9 31 0x639ad2a42f5a33bd3ec9113546b87534c222a40f9f54cde21e26f0726a9cc2df3bcf65dc44a827e9263c66b4bfd8dbefa613bd88c28d6fc2912df49dac3b454aea3866a99849127bf31fd3bcc26b86e17f6b18a7ed2b9967bfd24b348ee1ada75465cb465fd3550c2a4af7df3ed119635c17b58b85e5be921bfdaa35c1edd45e338815ef270dd8b92ed626a982fd32d31dad328d6a3bd67baba4e01a585eb2319b34cf8ef4d0a2a0d73496c7aa0bf46c1a35a41586db02c9d478b05f5bf445b462335cabea8ec69b25df516fc62e8ca6fc19a95b6194d31a947635054da2cc2b5128ab577cf74d12096d61e6337ff46977b1c9c76bcc91b848bb8666fc0e15ed57d0f18c8ed7ee373175380e77a2c96da3490e0a9a1dd164d8f7f4ee96e92d857d1afe27b81a8a8e690f7ac57fcb20cc4ae121d79bf3682c7efb498880e375d)))
(br 162
(br 114
(pk 8 32 0x135fe0bc8cab36a9c4bff9ec19bf3c55e889ff8eb78fca99e167fd093e2adf1f9bf8fe46f92ceb61372850df4afa6b707e11a19f34a85369adc3c159ad34415ff447296db7cda78beade0a7d50cf9369b1ca14fdb8e9a414c79f6f8864d0e158f298a96ecf8716d3e2a5dd8cb7c74f3552f855abfe09da59ea2c757a6583d423dfe1cd30d6e65c98ed78a85f4b6b7e105e0ce9914ab0c862559b4c79eb8d125107b7c9ffa578eaa33c4059fed65cfad2244a7dfa9dc198ef6fd5e370ee039fe964d1d30ecab7166884888274ffd16e1cfa3c77fc951b74cb60f599be0f0b698fad)
(br 102
(br 111
(pk 7 24 0xf9664ba4be65abc8db0885421ee715d4247a9b653e25ab14224aa4fb7e63a7dca0ae54e41c0b3e135a00c282485becf2bff942090553bfd5a072d356a1198a1553e11529ef32575092eff6adcf5193e2ba9098d045cce7794b25bea8dd98cc9b2f7392e2ab563dfe39e6991b4e5ab7e738916a173c4254eb46fcef7b1d1cab46483d7875ab63aa333e2a36573384bfc1797)
(br 101
(pk 8 21 0xa149eb5ee44ce83b6c0f1d287fc9bc76f9ceedfbc2a8a10ae41e326ffb27fab42c72b1c736ed585450ee2abb2ba052dffc3adf37e65b9ddad51946a1ebc07b98d8eb7f99c650e57b55da9b438cbde5b46c841be792fe90f8c37fbe5bff942e4ba6da5889db8e56bb4af4b6587e1d0b937aa49cedc750996af63e539636d4a10bed33469496fb6ccb01a0ec719286366fcbb262589)
(pk 9 27 0x3c07ab6de2b940f2103e4cdf81f07290c8922fd2b63605220491a65bd27729f48b2eae07adea76a158126a7e098772b5622a771ba46e86dd277397ed5b92285625caad49cbcb7452a824b60f4b91baf02f9edcbfc28249b390a87a1296dbdcb5625183befc5e438957db88fac72df88ae5fe570946ce5fa77e220b37eafcbe78b732228d84bd6e543a37eee07ad4ae3f25ea3044dfcb40ced72a299e27ef0ef8a5b10b9d1b37c3be2c653575f9e88e450b37e6ae854c45ca3a5b86a05c48172f9eed5469333c26991e0667a3d48145bd8db94b7a0346d396fb50ee394cf5e78ae9ee54b55190c0f9b1dbeb6a90d36e772fde07ed5a7daa9c258f2724d2e569361e14b543d28b7db8861628b72dc3c3a15baaa6df4cb73aa325c243327a13e936172fe42b4bc9e530ce3d0eaf2bad5aa8d72e30c9b747a8a9e385f25f7c4efdba4b3e3146437212adee077fe7b286bcbf5d)))
(pk 9 29 0x2d6ef117a7955468edaf9053656f535088c5be39513c468d09e118cbe3c8f153966ab3d0c08e3d83368dd6a52d50f30d13c819c3b842490d426151a72e84f2b1946b84bae512fb943c192ba10ae986eae396a334b577b2e150d4b71ea65708c5b6789e65278f7399eae509b919bde4a15d9bd60a91eac8f0a2a966b2150b2e509cd41e2b315073d1aa76a15c162f4d8958e1a9de6d49b9c5b8cdcb455193e3deb5308b95ccee57cc54150a9dab57c23b44f2b98e6e12239e677bbd66a2545870171c0b2df1ed4a54d9883b0f0a9094bab110902d6fc9ee7fa8bdcc49e5b8f3871dabcb867a2aacdab7b745e45dbe6286164c255caa1708ca651ad36575365e68156baae46108b86ac72a98bdc3b8bd36358c83c779ca82117876f94a26f72ad353632b2c69e2d4ba5b72868385449b74c4f1d03f540f2e8533c169d1aa115cf8141e139151bb76ade5072c9e2659f7fd9776472dd77b18e66886c1e77a6949637932cbb8dd07616d9df8548744510f523bc221e6a1f7e9a078a0fc90dc6a2f7941caefa50da92f9e29b15438e8482b1477a2cf95c2b1a96848171d08b6be7240f8f19df5aaab134ad13ea9dfad)))
(br 80
(pk 0 0 0x0)
(br 174
(br 114
(pk 8 24 0x1473c44b04e34e1d6e5d5168c5e228d7f8147a626ffe85e0ddaa75b9bf3bc0baeabd3ecf93fff0e1ed127cbc1382b3c8950ab08eef261b22416a3985152757aaf65c5d9fd218647079405c346b198add6f76a4d4de444cf1113f6536fbea8a35a317b9444c2937fbef84ed15312784a4d1afbc16ff2eb18269cd013f74701cc470d965829a5b01b6370a7c7aff2e8287824db6fa7865e7fd30d2f4e5e104f689ed21d8c12bfea383a3d6106b9a937d76a8e3badc3d3b41d3d125d0f0249e2f05cc2b77ad8f3d472d894ded9a65fb3ecd94cab2bb56f61858f)
(pk 9 29 0xeb0a57192bfc83b1ad53cadcafcbad5da9f871ec5339692c994dca659a5cbc99586e746d14651add43e48ef0ec78af7b25b25aa24ed09629a3bcae7b7aca50e608498c1ddd0953988e6996e168a9bd39e67850d6547cb3bcbc34fadf47af693a78ef1d2eeea6c091cb23c66eab4463f96d35e8a0e3095260c2e791b08f18d4a305966563cb55902cdc2a5b83b0e6e982dd1ad36a65239b7da98e78c7483dde39709796b8c25c4250e10e919c536e759929834f1bb923ea31666a35b2536a0b062773105952c9444f35778a7189fee477be6f9cb6d0cf72af976a857c18555182e62db5bbb4e8bb076ad18e69c7af73243db4c1e90963f201d0f350d4e2e472ef6a8b38c879b1b42a7a9cd931e909531115cf83a2a5ae39a7e3847cba74e2cbb7dfe7bcbb8c14b225cf0cf0b13e95aa5b1553054d9efed427c8567d862ffb))
(br 90
(pk 0 0 0x0)
(br 192
(pk 0 0 0x0)
(br 204
(pk 0 0 0x0)
(br 110
(pk 7 28 0xdd65c3a67476ef095ac6e55b7d5e88b9838ba5ee6bb8438a6c72df6a73ee41e5ad3af58552207e5c2542861c916da4fc22a8f648a1119ca1d82e970ad6a8c55f7bac40f6d5ee9fd55927cb2073ddb45abda23b55bef7f265877b254ea2cba6caea62a2538bdcc5cb866865f75cae977)
(pk 9 32 0xbafa0f5b80a3a1d19aa1ca18ec03e87e25d05a95477d43e5c8bf7e307743b24f6b23b19e823a67b896e1da8dde33f95ab6199df49746a4e27773fd81fe5be3709064321f1402e5ce7fb3c475528c24ed0f12fca18fa86447287b566ffd665c0ecbf058f439c46e5bd468d7deb5bbd880acf4d82dab8a6fc3a14742fb394eaac31925c45cbb3e04bb585433cd1d4d366ff54431df970964906613bbed1ea16999e31435d51f48886f137ea160bdbd61d2eaee174f68efe2c19a3e90a1c1e4bd0bb56bb721e3660fd65248abf37e4faeb7c8ecf75d14286c3c463a1eb7788c2a8d38ef457f975f50f970ef27ffab44665c3a1e4f986cce5fa944ffc6d5440bbf347ba92c437a8a6af2f5acc298a35f59733e1f7465c3c45d15baf5a8ab5ab2d93d6f195ba35aa9b32ebad92841db5d465b8476a45df19e4ee0a255992fee969e59c4f721b3bdda35456fe5c87dd4b12dbe0f73b959ef75466cbeb74ba02fc67d0c6fccbaebcd1cfa872eab9bef7a637e6b556b135ee7480e6d))))))))))
(br 143
(br 134
(br 165
(pk 4 6 0x1be6389d5f7f8bfad8775cfe4391)
(pk 9 36 0x16c319f2a1d4c79f8e61608f4e42b35b0cdaaf2df999f52c5bc4e56dc21bfac409dde724243add7e43bb4bf8d965347c32c7e504a2fd8ad621e75dd55c1a774167563367c96f87320f0f51dcd349fa28f83ddd5697ec14d72be2c654da441ec3ab62c7af4bf9142a8713885349657793ee38fc45a49a1ffe05e65ee6709d0e0ce9af2cbd63e9b75c16fb1f95e871f96419b1c6719b46a7fdf19e07bda7bcf19a0f25b14ad5727a7c3f8d8fadcc2a562145c3ffc9aab1158c390e3fc61ffd965d7459fd0c0c8efc7c12fcda3734c6c86ea83bd66598e2b14b28b31faeff03fa55c7f6e9f764570f1eb7cde7b82abbf1a3b44f1c6e711c57e60f65dadb59e915439564b313e84e427bb08fbfc9673df0c7a1ffdcb2ecbb4547a672b884bf01cc69ca78385677b05b4c731cde625910f507e68fef73382c7a711fa69b58cb21e2dda37093d66a75af9c514650f9259368afc432c161accc41e5901cda671ed118792e54d99e1f7f6be717d95cc5c203a1c54da3d221bd131e9c5350ee13093d0c2a057a375cf7be24343b9cd1f0e09b2d7ce28983cdf163e88486fb50c390ec4aed19fc1e21e7b95d))
(br 162
(br 157
(pk 6 16 0x2dcce4b3690d9fcd2aedb357dcbf7d39d0ceaf619c27d2f73d8c7a9d7570ff68b9a5ef218ae78843a19df)
(br 121
(br 110
(pk 8 28 0x19c3a9cdb94b6cc99d5ba59995b1b34bdff2db6526ee55b56eca9d3ee5709ef3383b36b2c3a19639ef3fb9dca9b1978f54c6b203a68cf3e9901cdaa2c5eb2cb1d550178fee02edc34313384ec93acc2dbad0901deb72b841a4454d516ee4eacec6616d9ef31fdcafa445eb01d74fa722afdcb7f2db6f884c236d38bace43111ef52d68554ee3870cf279e296c5338bd0732dbee77be926cca82c60775a1b57489158c773e5a93eed81d977b2121d8f)
(pk 9 31 0x1fd6ececf3cb2c956f706b7d30ae9a79d44f7fb9ec45f5be61108d6cf3146f0dc8ce46d99b6c4262df51679918669b816c74dec814e5413fd39cf0e3770ca8cf5d61889a535eee457993fb7add73cda9c54b24a0874b3c459996455cf3e1766a786399c673ddba4422a594db7fae31dffc8e72892db631f2649e671366f2dd2590e8a262ce55d780e2bcc9aedb76b33ec8bf39a703b993910b7d9988b854e4f25158a690322214eb87635b7c22bfd21ac94a455cb3346dd961c7915f4d712478b71d6e5bfa5f599964c80eec8482c5427539791b28ba82bdcda6bb858eba47b130cc9abccc8d8917668fe5e591a57488aa2ab867dbbeb6ca5d9329f27bd69a5915ad00bd2655a8d84ef73d95605a78f7b1f9475cc8ad7462c7229a45278379f546226bfb9f551ecf4301d9f6bc3b94eddc86522eaacaf6221d27be3827ec98e54b27bea9a77c3a226a9fd35d59edf1203865be69d50e8488a1cd74d2eec9128ad6e3))
(br 115
(pk 9 28 0x1d38173d3b0e6dd6c9ee733d5ca78ca296ee8a7fb38af996a9fed57b8c94d78ddeca3ff68aec42ea3d3c253f8feab3133342ea78ed39a20b884cb1d65ec94ecf5798b9c5576bb2d51ba1cc24f2963a686e8f6aa1e282c59ee6f8cfff5e733e6ac6ec724cedf3c5d524cf788250ab281bb5befe678668ca67c78e5bb8e40aba9f60d1b45310391eae6799065fe6b543fffe31fcab0e88dbeed5958dabd93ab393dec3d835dafbdd94d53ad57f438bcb7f7f22ba28238f4d2aae45bced1eb67b8519f4feb6be9f79439f8ef458765b292df1a6f52fcb7af769be96d51199cea9a5e5b92cef2fdabf455addae25324eafa5b55a6b90e8139e36e230271fdbbbffc838bcbf0e88ccefac652af35daa25af4eaff2211f73189dfd1fe7923acd0e29ed0549cc31fcf84669dbe58864bfccf17d496ed3db544a6bb7def83ad33c969ad52e8ca5aa8dda3f9094161abd2d4d9646ad5128bd99bcb1ee9868f5746c6b2decbd7)
(pk 9 32 0x2ddc90da6cafa9d6be0b738bc9ec62b33bdc4bd39a432fd3f5d14d2924eed3a5c86d77e588cbf0e9ca55fa49252f8c245fc7fc63d95f9c57ff31d3c4ff2670aa232c95613890bb3b02712fe6451d58c83442f735c97d6f5e3fcaaf2a366745110b8fad5bfcf89f373c73da31d351b4ec44dae1338358d869f4519cf25d88639e08ee92e4ff968a67e346c725627d2a1cb618fd23174c89fda1fdccb424bf4d0ec79f465b66746532d5fd90967f23f1917493cab21abfe91e453497c174f8add909eb4af25f547f278ac7f0fe3fcf43aeb84e54b95ccf2f3ad68e15d7562c263f91867c611ff96bc6122184617fe59a5696e7eaf3771ff947bf896c3ff206cf8279b99844c74bab754b73ab932752e8c9d5fcaddf3553688635a8a7e109748bef4ff68436c243dbbc4ad16ed73224096bb6cc2a7ec85145fdc20b1acae873de4375dfe8f32d6f5b8fa068db069b4ec67d39f733d94ed6397eeb8ad5e67765ab637d1084b99613bb5d933b4bfaeb9d1ed5098b))))
(br 122
(br 157
(pk 2 1 0xea5d)
(br 166
(pk 8 22 0x2770dd339e0a25e2b107a1c0b8bcfcfc44226592456872dcf59ef27621592758a05af1f87a1d1b3c49622af7d6acd2749f625c22554749f3e9d349a85515278b22c7eb20bc2897471baaeef1aa2a1cb28bde9be45acb17188fd1632fa35e10c88a9cb6c183c977bbe95cc5ceb5d30c3732389f97425c21383da6688ecc8fd473bc1e8ad198b975411a84e576be05cd8f12cba51dd67788accae0f7f)
(pk 9 30 0x295e1e49c0faf2b718ffa68e7d85e1e7e1ffdd1e4bc90aea393c7e78b250e8f1925bb44db8dfc6544257b5c12070b7f747b74dda380eeee5595f1b8d5af6b8d6ef05e62af6789a267c51fc344b31389aea2c5c31efb172bc64cf8ac41676e92aced123f34bf83dc33469054df764a892cef37eed308a98b988844d2bbefadd520a4b06651b2acf25d45662afddafb75b4df0b25425fd9a357649e23f7bbb2615984e57c5c667cd33f48c42d6997d49deea2a768cce6592e51e1ca22701b02e662a82eed2c8fdd94d1218e38f28e13bb2ed10b46617ba3cc5c55561ba8e1e07bf9475783caf2a870546cd3837b834fa63fe93966dfa81662f51ab7ab321b6dc29ad2fb07d68ea144a3c426d8b03c27109fdda6168cea65aa872acda7b8922115d)))
(br 166
(br 102
(br 145
(pk 7 23 0x3b54ed332905efe1eeb93c0b3f0f8171b37e21cd828152e05af22c384befabf1c7b2b43d14af94b95ba713c694af63a2f53fcfe12a2ad327f83ef1699c4c3f87fb86fccffb0e83dd4c6bc7edd60dd763b251eba8b)
(pk 9 31 0xfc8f46c047699a26ad7b8adbd1963bb4974381fd74f889da63c50ebdc1e3ef6218515e69f52c6eab47dda5749d366efd07874338ea115cefc458e9b0a1395f18bfc454eec76484e57dbec18750e7e06ec4fcae13a18ae971833f60b7af650f97d1d94bb44237568cb107caa89a9c1e07f74297e5725c271a95f5587f3e459af7778c4871f16e4bfad182e7b2960b06e92d3309d8e1d888c65a0a14b10f04a8a9c6ed590cc20b18abbebae77e2b878446e7e13b0583ed045fe8de7ba4bb53e9a7d788ac1e0552969f4dc9a22555984e12d18a72556f70ef51ee3edf7fba2eec985f542d337ad8e0f3fe6d780a7e4b92df68b163bc6267993263c1ff4610abf415ec0f9699e863107bac62968ccd25c7bf71842770650afb6ea2b2497af3e83d6efb3090c96c7f5c67fbd98fbd61c0779e221f5715c27438c4eb3dc4c975782985d907acf1c3f8b5d14ed59d67b68dbac9111d6643e8f25d75e4ae64949d66ad07a3e5a236fbfc5dc74d4584bf8c7df31d4b17))
(pk 8 28 0x10fa9ee3c7bfbf22ff96534ba796e288e5244323b8f2557a2be3b061953ac1b24550e95f09cb29f4d779d40eef644a4bfca121bbca1796439469b5a2bfbe753bcd402bea3e1ccb68df37f3f0cdaaf058e5aa34532fa9d52846b54217ab347bf99e0ef8e9730c67e20ba870e965c4fc97192eef8b06c761b7fec31f3fc90cc5d66ed3c91065152acba561f97845a385624cc4f90a9ceb63fe7a1eebe4f93b95c350bb2ed0ff9e270589bcefb4b4242b7f259d6d7d6651c8d271108ad9473feca278f1c36551c28141339f51dd78702a293c1667ead3e8789814872a8f57a8eb763ae88fa39746eb2879862cc3a8e1398ba690d5e2776083dab7f82eb422a70963a883d9e7bc16a3a85fec19f8225b2a7f0ac7bb51309c1e0b5950e3f21fd25e2c37efe7d91f7))
(br 121
(pk 8 35 0x1baea0b20e037271c83addeceb18fd589d4c77f48f444d6fd47aed2e884ef339ba4a38d3b7e1c2ab150e3d2ca6d68067a5dead09516f988067a5df47f71e5a5be7bf1c39decac97fdc35edc4bb4cead7f03dd7559a43ab77ba6a90eb5d15791d747af3dcdf325dc32284a19d78f23c3ea9c1a5245df4dea7e1d22d1dcfa5824b0dfee597ad5e2b6197be20ba8b2d7f279c75425fadb2fc151b4f9ef44cc4c2d1b7ce2a7c707b95f12795daaaf38434966397a6a8b04cecf21a3db43df1dcf0ee57ac19c72eb74ceed25956b738a3c2f63fb96f8709982cc748359f9c5d663f9218c73f3787eb243b6b55f13dcad866fd7b07182f1e9d497c48841e5591eda677bb160b46d52e91)
(br 114
(pk 8 23 0x19e01b052cbc2b71f87b470ba56eb633796f4e67d7bae1251d830e31226ac4c07a8eb72938a266f4d090b1fc153e3784868fe6785d21ff3d2e19e2342c71fc4e3f3187ae82588281f5a31ff19ec4e15de733c2c9e56c392e4d8f0de1be3d5eeb99caf71b29e4442b45f9253eb317dc7b5f4f95a9f871fcc9870cc877d852b42c4dc90d1894ebb8e439f98e0d3707a67b7317f9bca830c2833ad7d95add4393c1dc7b1cce54866c8fc6ed2c5dfdff48f54eb9dc20b1ec258cb78e03f4a6de7aed7c37a5ce267b496cb2c7f6219f9ff65439f766094f1feb4ff2a524385a3f5)
(br 194
(pk 6 24 0x165b75d2971b54d1a5c35be2e8798e8f8ea27dff9a36f990cb1711dfbe0982447a677f389490d1e8731)
(br 94
(pk 7 31 0x5d2ba382f49838c7efec331e793cc132d7c2579e11794e4b666ecb24171fb7d671337c48167c3feb95cc32a159e8c37975c7a89abd4eb37fb29a58b8b2b0dfc8e3ab4e26208b8a18635a35b06c775c8637c3be28f)
(pk 9 38 0x2f793dcf2eee7bdcef32d0bd0cf2947b367a692c13be09e11fbf8fe5e07d94c5c7b8e02e99b04ee9d5883f9bb7442235b278275f4d31fc80e33b1709d62f3c99c97e5348fc2ab83ffbb7c2926cdbefa2305bfd1c17d24b98baca3d3125003bc89f2da95ce32592ba08bc2b030acba0aa544c2b4ba7fd62cbe42cb2bde5714a1fa47f8e2ecd7f1ffaed7cc4ce6f03c22e15eeb71187548c1690cacae5c37bbf99d3e12ad28fd74d34b172aca4c7fc2b7aabbfdeee21bd0c158f664177395dd76be9a121fcfdcaaf1905cf1bc6967b0be8de9ad7d86bb8e52217695662ec915d88f4e21a56a7dca5d3dc2b846fa103f07e91e837a99dc97dfed18d42710894c2778de55b0c561fd94ba61fb91374b7d2d7cf6a0b94a4c5cb7353bc0f125d5954e8de7f8f1355ec117b5f3175f1ca8adf23742e3bae8f1bcc61ca382c556efa6b974ae05094b8d2fe645d9f4d75ce57f82c1775dba1e75c88de3d6be6271d57c432ad2b4aae14f91e3a232c8c9eb86942248ff72b5cae12cb7c568e7537a1c1756e6131751ca537b84af1c0ad9e3f281969a52b0b28386f890ccead47a85fca38a95f543dcdefecf6e93ccead7c50e432ba87ce3)))))))))
(br 162
(pk 0 0 0x0)
(br 134
(br 102
(br 155
(pk 7 21 0x72b8e74feebb7db6b7214ddf512198b6cf17de6dbf906a7064843244222751ea087a84ef6b776845747c1fa533bfc11b1c31eaa5b60ef92a12e9d4a48992423ab1ca341b7b18b3becc8ff32eac74bd1eebd6e1e10b469399c557dabed45d61)
(br 160
(pk 9 28 0x3dcfb3f9124edc71a24fc4cce9bc0effc6491abf10fba854cce959370edd1de7e7fcd1b9f1504f622ff6ea657f2b96e1d99dfbc108bfcb5e0c6500ed6e06522fff7339831953ea17de48ac899b9ecfe57ea17efeea218763719e32c1c728de560ee2c61afd195ba0765545ba9d66e39f103d26373176ead6c145959a99d5a88824e38ee7aaf5c2d567dd907faabe58946e5775f73256e6f1fd7f821fc4e6a63f5d347f306d62c73bafe1cb7fb06a881a358bf65985ab22375fc62bf451fa1d19a68fe77babead62c5fd106b398e639ab1f4bd8990e5383f1e0e20eb7fa870683b7db1e4f3c64f5636798ade43e747c475adc3c77e081f4c96afc75986f240f6225b8ff4c7cf03c5e993d701bcb8dfc21753171bb1e0e07936c6ce9567cc901b1e683043c6b3792dba67c943988ce9ff2496675f8f792fe9ee6a1ac0c72e0f541cb70d03e896f06b170de75a33223e3f8eac43d82ebab99)
(br 165
(pk 7 21 0x32426e65b69f0df7c335e41b054e7d610be57845f5beaf4d3243527d19b70c868fad4a7315796fd4833977cfece44dd6d63f99d57fd2b2d632b5fb26a188ad46b1f32c468a320fdbd1675192fdfc459fe08b503af2d54afa29311fc61e3f41a232957b047fb7ad6dcc7f62dd08223eae41d69359d93)
(br 180
(pk 9 25 0x26abb9471b783dda38a6b3a291684fbbab73de1c631f9f5a8cfd4118a436496eb1a4e9ab5ad51372e79ce03a600e6d68434fa6b252dad7b89eee1332929363b74f60d255a557cb07a5a236380bda131dabbcaf9e7aab395b3704576ef927c2526c7114d7ba9ddfe7b6328cfc60fd3384bfd35db9d33d6bfb15aa6434d4f9f99c262c0ff380d6e15f2b2488bbd673c6cf2ce7f969688c458cb7ad807137fa35fcdb4767b3776eadc96f2c7021cf5304e0f8daddfefe246787adeb4ff2f3eb3df6a6aec6538733cfd14110bc1e2167bfb1bfdee534e680396abd1b1fa85bac652b7e51fd9ec6a176a2adc7b3f43a6e087fea523f83c9642af1ba354ac75b9d61def9d18c06cebfa368ac74d1f92f50e2acf81fbe55a26077f7a9d6877b8ab8d8ea1e45b6a24b3dd5e3fa84f1113bc4ea26f87917e8fb151b1b3bf1d892b40f8dee857fadb078ae978e12c8e081eeb6e1ffe9ba078c75239d2ddbefabf23b092fdca7df96373073aa4ea37d9eb746d966fd46bcbf25b058e7f729db9d3a487bccf8f99)
(pk 8 24 0xcfebe30b7bf83e7fcea7c0fc67786f0eaf07fae38fff4837f99c42186c3ea71a9a36eb90622e36925e7535883fa0d6f6fa4bc727bfcc6ae2363f5f8273b98c3c49933cfe1ff58968fbe2b36be1ff1d93d757834c6af7d87790cd153bfc0777b4766cbc8ddeaac911bdfea3625cbce318c7ef6f75c0f354fbea3b33e084a88a31b835071baef3d8d5d7c707763f510fd7c9f87e638c31941df501f8283e331d7e6091a898e96a13eb044bfc77dacc7379428303ebdf7148718e9f154e2c77b3a0d20c96af93)))))
(br 114
(br 127
(pk 8 30 0x18e0f6f82dcaeb9e68cbc3f9b49c22f86db0ae30ad6b5663ba8dc869b75c1dbb5b61f8adbb7a9382e1ccf0b5f3ba788b88a8a4e6af3ad7cab1db615a57062f423b0dbe6b143f05d023e789f861fc9d8d4cb22b17b3a6478ae25b8f6d1b5f6f51325b3c57d6d83ddae5633096b2e8a988bedc5dc32dfae15df4f439081ab30fedfc2674cfc655b0d27521fc698d36635d6ad6b46bae6ae2ad82525a7ef8bb4679317b1b0cba1fff88a89546b84a5ca72d35473463babd558cc6dd2d0696f529b547e4c315306a3d45a07ece8b6f4d2deadea2d9562e0469e79850e89bfc9bceb182eed5ad27468a993145ec333fca4dbe6f)
(br 155
(pk 4 7 0x108938abc130ece7bc1edf)
(br 115
(pk 9 27 0x1f1b706a4ed59480db75a3728adf2c271196dcf6f27cb65516f873f0879f6c82d3d340d3fd996f1f91452decf16f32c271f92f88dce5bcf23bff87087467ff2947b565067dbe7e1cb5ff9fedc9a8acf2df0ec153a0ccb0da4cc7e5526b3c898ecf0b298aae55bd86877bc129f72aca6f02fffdc84c3bab94271bcff4de08c4bc62fe09d8e693cb793f3c5d3109438de444f18b0b47261118bf93c6222c735652fcba610d2b3d6f8c4ea5d3125a3b1c5cff99dc131716fcea6a918c9861b1cfdf68cc931293d9c47e935b8fe2544c3ff5360919865d31679108b827f5d1b9de09faa4c468776a89844424a5be6f0c445baeaa6ff09e1c87129a7f0b670ea38e3b067cc11e9fc3b75cab32289d361bf3a7f19d8edd46f27b742768cff866386a698b81dd756531226be37d10d6af6082ce46fff1efb5b7d5533cb28cfc357ef96566fe4f01c7e61cf86105bfb3c7f359d531bec527631e9c4f662f1400db789cad6dbe4455ade039ed6531720c46223f5357b04d6308663171fa7d27456761c876795e1b6e0d9e772bc4ea2b7756e9c70c463753edad)
(pk 8 29 0x239eff08b9ea4d6b39c342e8699e44b69ac54e8567ddc06ce5ca6c97eaf11ad69f174373d27ab0a245744dcfc1498348363abde719262467384adaf9bd9edea9c16a293390df8eb32838c3796d66f7ae8ba9ac40d0f622e5293119bd0d8d454eaf3967424cf63ce24cfd3c4d0d138249f5d8984332dceff5d0de3850db69a2eadb1d96139e2d89c8d30c300ec75b72b5f4682ce2ba6f0694abc266c092e86b055606f633d5b9596d66f8ad61e86d940586b1718abd651bdaf8273ca77c6fb170b97d4e5823d7de3709530662187965ed308aeb42fd2d154cf2b05965d56f5d87))))
(br 96
(br 180
(pk 9 38 0xc60cfd095796c550cdb9b243c37ac5667608076517f5b0e02e1d5fee678aa43e700c255fc20490bd64b2329197e9ab2ffd37c4fb660f728b7d38a0194dee03108a72d0c892fc898bbb4eb5a17cadb2b870ccf3acf2fe2373edbbf8bf3ad9599a4eb331757a2d29fec2b5a4ceac63d864fee7700d7ea2cf3bbacf0d14eada10c23917e23fe330fdc892f5346784acdee738ee5f9131772b5611c686af1f14203538763b3a93ad60f72a6cf8b28cabc339d0cf6b1acc9e93a2a7d2662e6187fb2b800c7d350d9d09079bf0f7f44617dd41ec73d15eb457f59ee5b7f22617facab5a4c6634527e2b95bd4da21c4df11e9f7ee4f15b3d6621d3638bf1692dc67bd782dc35b8176f18bc39373a7d98bc51fda8eadd598f4dd3f08bfb1df47c3ff5985272bdd59f6b04e333e98fe215aeca196fe108fc987fad32c3e63895131d2edcccd4e1cc707d99abd8c4a6993a90ed4b59b7d58e6d092af17bb4df894f7b754a5adfc8d0b5100f3cc761135ef6e9f85f4d26b707ccab857569543eaf9f0d)
(pk 9 32 0x678f88b5a45632fcb26d674e6dc9672d79d42d276a3170d3f8fe0d51755460b369bc33fab1bb2a74d3a879fc24e41b4df3d07765d753848aa2363871ff05da52931e9fe3a98ceafdd71cdf99df711906a26598bbe8486e1aad5790e0d3d33a1f723df0484aa9f46ff8db8418fabcc5d9d8a93a683e1e1bc37b94a1c6a62167527b78461e33a6f5f95837dbb1c27ff32084c83e335a670685f22307b4b7e74eb5ab700c493042286f5bebb48363a9ce4cead57bf80f378436e5243b90df4b860785c7f935ac37f28876618e6f7f9b1820f33acd6b57e4907f11d70e695a7f0d1a32b17b7a93b849eb301ab41eb5b9526f8fd95b1a1bcfcc5eca768b7b896f539ee3a8b6cc221079fc87030cfdbe238a181ffe04e39c21262edb5152a4e5b5b93cc2b37290e7e9a2ab8804f0ea48545b6b752b94c8cec4d6f5e0fed7fc3773d0c912cbd61e61fc40305915c50fa9d5fe110f670ce1ea152bb4c67a1f418b4b5609cbb5fe9341dbaa6ebbeb183c62e44ea7eb763bdc8db296e6f2d73caf7f1957))
(br 174
(br 84
(pk 8 24 0x498d59d872cac645fe5f83caf14a426cde5736628d5d4459df599d2955ece98baa31a93c7c065b7bcff9a61e7934351a31abb2514daba624f5bf5f18f5708bcd7cf4af352be1c57ed0a8b4d7f0d9d3acd3ab64c5ed421cd9138fb24b3cbf1ac1e520d5332678cee88db5e521cdd321ee31acf5aca261be996bfe21d6aef223cb9f1debb95cda09dba1df6b9ec64ee397535037dd091ae7a7da3630d3040f772c88d653d98bbfdc13b837acd3f)
(pk 9 28 0xfe547f594de9b290ff28d65b8ac51fb3c3f1827e1fb733adf62ebb0ddaaf0b4c5ed50ec357987befe618f847362dfac117c3e707e1c6b498b76a0cc3b0ecc2b592796b1a1ee649e3ea7115a9f8659dd7c3203ad47e22039a4da937c7f378d64f46acf942e99eb87be49c33cb4d6ac9ec16745ea75eb4d964a47eb5a60fc57dcddc7a7b532ddfca0b14d578c88b7f3c4e6eaa5921cd60bdd1f772c9bd3e60bd62cfbabc1e536a1bede1204e64a5e5f7ddc2fbd637b3f7c7f5a91570c8baeb8ac2b0d61e6c5e3bf9c331477d98a51dfb8255cc3ce897a8ac4322d18910cd7b7c4da962e3e9a2fd260f9eb4dbb47e530e43ac89c5e5715ffc32e5345bebe2b6755e4f1931b1cf13714887a7bdd1c96e6feb8ef0f5b4f7cebaeaf2b9b8f637b6462e16ef957283460f9f3f1f3975c567b9ea2a681ec4d7d6f9d0ad79ee6a0fe26cea97685a62f6a4a0af18ab942b5ed1a8263f71bad413347f352fdd9769f58b9f6ca5d1bcfa3f1f750d))
(br 180
(br 84
(br 127
(pk 8 29 0x57338aa4ee796cf59f5452d8729554d5cda377692124bf393171e8944bd3f9f16fc12d98b85a2553a1246eaf4e45f42458703b309558c7b9555c5d72633a9fdeee4d5f849226839f3def8b5f537cb286de9696d661fadec6d58a38a8711a198260bda899dee3d09296b24519eeda31a795e6895663f3972a84a82acf8d1589dd6eb30fb94b6a6b7934546b728f67d0ea10b6bc3a8554d9f433f150ad7b64cf0bd8caacd0e6d1290f0c2527c2d27b3cb6b30f8a978da7ec3030bcd585b173a49d1a62eb5acc962b2d97eaf6f53e63870b422e531cf8dcd95aca87ec74d9dfb)
(pk 8 27 0x3a951197e7b1c96ddeff70a7d668a514fd79b4aff714e74c22edaca10f21a4c3212bed6ffb9f427dff9bded27821376e9de6c9e3c24339e28b7af9f0ca869477c994eb4c231725e9bbf2cb7c54990c439f1f07ecc5367befa175569b5669f27fec4654fb59443a15f8c32149df7984b67bd4a4309c6773321b1c5499561c05e74862f10c7dd51d8462a9443cf1b942a76b49cd2b83efb198d0ab1997cf7adeed309b526a507b9456a15310dd47c87195995c062ac65521fddfe099ab5a7cf7374b4fc5ac1247ceaba939fa7c3dfba54578d0f669b4a76bd5795a5e27710c4d572b8df1017bb0ec30d))
(br 90
(pk 9 36 0x182b582c2ab7a36a8cdf2fad60a9d6f4ad9388adacd4a15e54983ce52173b84b5ab41f3e155ac4bf8167f1f16bad33c681bba61ebe3de4f8447ca70db69a649a1513884441edb498199d094fb05af80c3e529a861925fc553e1a7e045be2d24468dacdf7e1a0edb6fe5bdef0f95d3f9e0addf5bd6c77cfa4db6431de13a4c7770934b6436084ab5f78f54a55117f09aa8793c2bca1557991ca4469aa52eb873dce32111f6bedd2b1be62ea25b2bd9a3171f19111ef5f6770db6cf8a33a2212ad0f83fba9f6bf869367d0856045c06a55e3e2756b843fcf6fa4db6434fc385b1513b6cae6107a4cc5dab6f5cab5a7dbe7ffb27cb5b7cb77d5126ffd782c8d226775f7295357265d16f00f5b5ec5ce5b36d9f6a54ccec39347cfb3f2342aaea6709f87c0b9a15caa2a6a8bfcb0c5c7c063bc7e9acea9a867c62fca24e7e34a70e5522b0c8a836f90c072db5)
(pk 8 34 0x3172b0eb2e7425ab297080dba15cba1b7849efc357a7d66e16db56a51ac7cc93cb60f49ad66af3ccf9a27727d0c5e4dff0aef9ba191f57b046eaee503f0e7e43ad6da269fb3a1694b5645b37296c1fa68d62f9f5715d6f6d0ff3c2a06a1b50fcb5a74063217a2f61abcda870d15f5ea844460cfbb5ed1333a9e1c425b6db5662e12a57cb09c442b66c92b7a848732e55ac460f7fe74aedd21b7ae1fb)))
(pk 9 36 0xf8df2a230fa6a7d4cb70aaef3fb57aca1c315c4be23cbf6ef76fab4c8ef7da0c0d556ac5c0df6f82ff3bd359d096fa191b6505fbeb5168543f0fc46a74696c4eb35321e0b6dfe62e4185ab296a960fefb853e60b7faf0e1decf872d59d1aeba11c7112a74d2149b0782153d44c87ad305496bb656b17308ef7207aef2a968d5f112b06372901a26ed5320e883c57317ea438c66424a8a6b95c4e5f69330795f0c2b5f627eae53190842322b1a945cdf895d9c122b9319865f8ca7cdfd6b173083ffcc624f04106032a2bf551b553a98cbed86e2898f59d0fbaeab07fd0ab2a6783e65bd2cb851ab356a7dfe1df6b6b123cd2df3a6ff19157e0ae77edca2acffc172ade9bce10ab8aec3fa09932d688252cc22d4c8ec31aaad1ae54d3d8f4a5c83fdc5356b5f6ea6ce44b0e0f2bd943256da9876572987af84b3defbe2d5c566614d0f83c8ac603c31cabbaedf169fe56be255441e9316b797650b4f63d7faf064571fc14dadde5749beabd13e6890f7b4c2e5c609ea542b652ca28be362e44dda13be2caae4b5e569f8682130beb17225d))))))
(br 122
(br 146
(br 120
(pk 8 34 0x3d872b66bbe8d4f74f1adbaed45890bd3dc96bb8640eaf20c09debb4fead2eef59062285b916c0c5b435ba2d27374bd89c445b17bcd817b9ad7bebe0c899316c39635a5d7d62e12ff93d0712bea97dc649652af37e2de92de4e6d1a8d6dd7de03179ef36436496be8b38fc46d0d62f0a4345ade4dbfa29c6267b8e589ae0f4538a5a9716c5662e12b7499ba5ed21cad98a290d274a030de4e4bb38d7098d2369b49c09f7314f18c5991c5e09dd18d785ed71f7fbae8f7267b80d06d7ca81eff03eb718b22f4da94597fd3b5)
(br 114
(pk 7 24 0x7b094db2454b64b188509c171195f46a28dc5e4198b8fac54d16b438fdb392e9336a3cc5d0ec32796c14427133cc36c4cfff0ee558ab88e56b7e695d32446ce534b878b3ab4978a290567b0675950289228b64f55a6d1d97713bb3d266c37d829763c5918614b66c9666e822d4dd4138a3cbba3b3499d1e8ed487b9)
(br 112
(pk 3 3 0x4693f968309)
(br 102
(pk 9 35 0x871bc2dd664f7a366f4a35b895bcaf6fc70da4ca744ad2aa4e7549a79bbfe31720cb977e1935693fb57a82190cd2a8224a4cc552b1e2eac5c2b5331712a8293a94d2430de264d40a67f657cd9579de0239bf35c96f564a0e7149ccf6833fe933bf3171aaebe8e2a518e349e34728d67a4d13278064fee5fde14a426628baea75bdc1e325367b91550764a823549a5c25e9b1bef6ad4a3539504e28a8d359ba4b9aec31ac55292f16c57363e9b872ce75a925dc63ee418c6349680c4e4b64e8ecdd2f15a236eb93bdf5fe62f869b06e122aa6df4c5c13f2d8872d7725cf7e6ffe21de57d8957d4a24bab592441fe3d4d911bfc8316dc8c366eb7e034de485623468bd3657c5e83796a0edd317752ad740c9195f625d05d5a937b7f18bbfc97148dc17ea31ad227446f3fdd63bdae0bdca1fdcad839da7f35c6235f51fd45c35d545635add56586c639e194db9156171566a247239f76798bb46ba099320e04bc5898b8d652f6141558df74a52858d5365db5)
(pk 8 24 0x90a99f73171ee7b90f5b4c4185a8d2a2f52b71adabea35c54f7a726317197b5a8347f653d5ee6ad0cdb5e7b3c5f5075ab88dfb746b5a907921bf32f75d4d8dd14e4fe7b7f35dafb0d6a3172a15109fcc5c62eba3fd2990d7ada63176719fd64df5319789b1094ffbeab54fdcfa533fb17418c5dd425c46c3665cb651951da95928a9b6adee2a49d6cf60bc4bd672ef356fe0912477ae9bd2eba961b3ad6b170b072fcef453688d4483756ace2b54da98c5d1da6ffc32f7517097fe4f15756ad74e7e2247297bb3c46b7051099db610eac9ea25d371ae19ea0b1a49ce465f135c6e5d534bb11fc710a9b094e20f36bebafb9bf498fe832e9dae40b0e8d25d6b4106459138cc5df41eff4d92e8d2e894146e72b535)))))
(br 161
(pk 9 28 0x59bf3c536079bee425ef851b901c39df376e9afaac3592bf246ba950602d6414af9e1e316577d1901f09aac4325062dde5301d6a5dd1ac9197d03d5dee52838aec4d709fa8663c728d9f95e7d8782928b52fd207851722cdc3c071897bcbe0bd5071a43ebc4a1bea8b217d3d7c538b1fa350e2a8f797daf829c7248b694184feb191c9ed2193dd5daad219a7af99e6476103335145f84fa71158ae272796df68b16dafd370d785e33fe9de2518979efdc24b11d79d5841dd49d58b8fcea199a688d7743ed78afdd32624f154563f6945f515fef3173c5eefbf1ab8506579a4a477d35baa660cc57d4c5c5705890bed4ea7e62f74db55f6d70e5feac90776278906ed119d6257bb7c3f1857cc4dcfb25abdcb84243a075a4af2d3560ee157c767afa48c7e906077d41d778723bba13bf87f924c486fbcc5df5bd1a8639ed2563f2dc5a3b3d85ae7b90595c7e12fa96a3b7135c62831884ef86a63ee67a5ceb024df547102e901e0e7b82b24549462e2fd073d9772192ce755fd0e6784b443a1251ea571f9ec8b2e5a0ef74766ba37c2690ab5f1c5)
(br 166
(pk 9 26 0x4599cda8f3ac67e10925dbe236e9de32f7389ee3746762ee29633364c4c55993efcac977bbbd883ad2fcbe2efb916797f48e2aef777857715319e111b4b038a2ba2b45b3360c3b80e0b8bdbe4bc775e2e9bf7da5a396f7188ad931dbf8ba25bbcddbe375abeca207476718b757f896ef43b0c552746bdc64ae3f3fac8fefb08b95cbd5e0b0e8cfba3f459643fe119c0e7d92e67abb89171e69f70f017a37b8c96c78e918889b651f176a0360f175a69b2aa62712d8c36c38b19e13f98bc52bc57cba15a4f5e9b7de908c7701c2b8b53097d247c58d465da5d01b4b50f148b648aceb3fb7a6131709338771ab4cda301cdc18abd17a51d95da66036d58770c91702fad1b02c0e4571cf2d98ba7914b60aaf49cfeb22713c0f03f77481e6eccc462be9603a2ccf33ac827af521ee96b5371dac8eaeaf45bd62be90509c6d063eea21387e67ec5d57cda236f9b8563212e92df7f84f1d8a227af7f16c1e7f7785b0f24e65b215991c16284b573248a991fa6f5f1de0f71d5)
(pk 9 28 0x5e57dde0f21a0f1a07fd8dc4ac9158ae7ba89969685b8c1e3733c947107e182717fd9919693c398cfc0f2bdded2f580ecccb62b1f90df7aa8b127d2377da2cc67ef6578afb2e260798a2c5544cb336190754435cbfdf1864ddab4c17e90bebc28ae2bbbd4c6e9b3a9fa1d17c27545a9ae1b15cbda33dd49166e3debc6faa6ba5896531e15e6eba374eb18fd876bcffc9262e1b82c01c762fdf757fb743a5d0f20e3575e3a936f98bdddfa453ae87682377fd26124d8e92e6a6fb68b67b3176da58c5f17fa896ca2baa70afd60395edd778f6960b15e62f58fcbb87b640f37375eb055313aa11a8a6c5e03a0e779b4963f096a3ee039de6eb2fe41cc901c3d0629e9b3fedfc1e5dc0725d869b41c02dffdcc5c3a838fd1e25d0471280eb66ae49024aec32dbd6a2fe1412ef6e827250e32e1278d51605d2c66b87f68cd741c1d82e7b48c974c5c3a4bbdfac5))))
(br 146
(br 157
(br 160
(pk 6 25 0x6a98b777a75b07fc62066fc51beccb60cf789b19ab6e83a2c0b5c36f2fb0df66283b05aa5935dee5fa5833e9c90b8dddb47beb9ee83d101cf75131ea37)
(br 114
(pk 6 18 0x44707986054b1fc8deddad1926661b160c9764a1cf42b650f5b547e582cdae72fdf66ebfa4cd1d9cf41058f02f91e918caf571cef08dd1773acaebb6d45fe779b5264b109ed4a2667)
(br 174
(br 112
(pk 8 22 0x39c0b8bf7b49d9e9b7fa1d83a51403692f25b05b6c936bdbef7294e9e83c76996941b3b4f5148c23b86c6e9945036ff33df7b488d1b2da4efb450ec96be9851406a293e4912fdca2f77fadc4f8fec46b7a4ee56180d82e322a5b692beb551c24653bbd5ba2b0d4ce59a52d11b951dbeceee0601f6921180d657b8329ddcaf97806bf1dc05e95052f409e0e09c8b83b6925e92e12dd365417f05)
(pk 9 27 0x3d82aeaa08e5815c4ce186586fe51253d9c427769ae936db5f7d0be46b730a1f482332624b0ca0958c534bc964557de30c94a1455ef186c4163514611f19ec0af7b250e7a15b0f065167a36d4253ecfe622f08f49a55f21b1844e49eddcef9e0351f582f32f5a8ea9f66a857acfbd21f5aa1d1ab7523f9f663d2a6f6328f7746aa695f8259286cd206e13cadd1eee8d547a2aa603871e5ec7b7f0a02c38a748bcfe4b718f4b246c8cf241dfc7a7bfc9006fe0a247708c15c43220e3b858de28ddcc20ee86ce20ab7546b5d55102b7f611868adca23e3c4bf3bbb05073dfa47dbfa28f42a6ff4fa258fb859fb46dce527bdeb67b5f531ca32847292b178bf192cfda6c7fe745f26ad04f26a7da6d276eb259ed545713cc693615db8502b3c9b62e73de1c759b81f6e7cb7bc258de902f0697))
(pk 9 30 0x215117aac55f6bd6eb85f765a32885d8332c75d4c4c3db55133296fa516728c6652a2814432942bc5d47b318773b3d23919929d4c806d5c633fd9f71a3a852f7d0e214fb2fa1354c507a24528f97d98be95048e42c5ffdc626b478f3ee08f18f3928f7bd234a3f1bc9788fc7f61187bd308e4a2991d4cc679df93b45c7b43637af71d8c7e41952cc60ba8b8d2173848d770dfb27c89514fb8f0391e139de432ee7b1cb7bbbf282423b4e34767bbbf3dfb88a67f76e482eab07bf7f36531b25e688f6fa5f8847a7784b9edce1eed0beb7097f88724fbc667709cce11a98dbcf0952efe8a32520bee057db746771f596c7dbda5992fb21d10649746ad59e0a467df69ef7fe9638267691ba93dfe9c5c2c633a592fb68b9bb90d82eed1462337edb68d6e0dfdcbf37eed68c46b76daacc2778f441dcecff712949de534b0570d13ac79fb2ee0714b55ae516d93))))
(br 127
(br 166
(pk 8 24 0xeb531bf633f5296dcd5ade2e9128b7c3c4706fe342d416add45677e75c37088ad5fdb1f27dd467883c96ccc4217ef1670b7cb2cb0ce2e115a8c58b7e944d743adb8ab0e6fd441e72aeb574c8b6945b3183d2e51099ceb7b9483c56e1546758d22d9a98f816ff75eb8c94585be59c406c3bb3305f6f4d266a0acca2bb1e338dfdbcf75dd51e204f1f6eea3760a892caf98b554b8e6ebbca41db4cc2fb466743a23b242747b75831ab47fedc96f760bab1c618d75cf42516fcb4635368b6d5c591ab752c960b74cfc731fa8b623a245c795)
(pk 9 28 0x13febec0b5f8f79575caf85a6d25a9956778c2527a1e9966d535782ed51b9ae8323f6cb70f790770a82b8f6e9e72f931ea30afadbd31fd8dc838792fdc0629155b92c6edb5460f01b12dc84b76722c2b1e712acf7d575c3e47dbbc9df80ccf44313951951f6e6fdd92ddae1c36548ec5f17e4b5985cf3bd0af69f61e30d478e63bb699de3ee39e9df99c4252f634fff531cfb43adc2e9df6f1ea3a551842d3e451f254f25651a60abd81fb763b7a0fc98a7bf531d14f414b3bfd0e5b63fb89643918337fbdbb4ef745cbadb5bb841e3d59a987d458e096eeb80e2646baed58f46e01aad41106a175ca2e77f076482c05e0c5603968f32d8ae11a7ed890eef18edc1ea28b4c3dfa49ea8c4f8ab78bcaa3243b3ce8d44ef438aa8a5452622f0766fc6e8d50fcb0a5f2c77f7ad))
(br 117
(br 114
(pk 8 27 0xed9c8d65157fc6ea0829b5f2cc5d422aed2597e6156b1beabc71693175685425bd0531778854b6cffa53ff02a29e8bf5984986a33ee858a4c8f08fd6af2be9333c97f409d2ea44b9b8faf6c48f5b8a98b1aceca23ca8148c6eff533d23f7a3d89c70c4a82757c17498dd6530bd6faaf18d6bbc7fc782a34547a93211bf649cabd2677a3b6975c426d3176f57408d8fd95f10a266729317568f4efdb)
(br 102
(pk 9 29 0x294a73a8f8158ba3cf73de3f1cb66d87c5a250290ffc0c8f3ad9dbc1f751905c92108496c4ac32eba8b686a557a4e0a6920fb9c4272125b37126060bab6dc0a1f2dee73ced019194a1598ba29c4e5fe866fc7bccb059fe403eb8ed6db3ba9ce4ea307bd8ca5391bb28ecbf769567562edb57c726b9bd62db7f9efd46b47909bd25cd2423cf00c7d829307edc157af5c7f81ae8b78240db62357c3eef188248462ef317391add72db3cf75d2bfa9b87b81f5377119cd6d306e39c0c2e982e3584b9e056cbfc5b76c798ff5d72dcf974c8cc10967bfd5e8ca0bbef7d75506de1555a8f23f9c2478d04b66c9bdcf45637d4331caf29eab782e1addeeb8f9eb01ba8dd74d40858bdc2cddcc5c1942d8cd194efddab702d8b935d8253e38ff3d8e58842c3bb07b2791211876048e588589dc1db6d82ff30c5612b749cc38f9e02f1c2e306370b9682362430be3560c3b83b096dbe9ae96d6862ec5da4b1c0c968fbc066e96afd492a6cfe717e0ecc2937d6d9ae55f5c52ff7bbae3203ea0dd7eba294b7187bfde067b4696d66c129698c807d441aac6a7563bdcc5ce32a78d866373e78dfff9cfd73ae75ffd76bccf6bea68ac3365829396d663491a85fb)
(br 202
(pk 4 13 0x16d143e8d2eea60edb6ea37396252b3)
(br 90
(pk 8 25 0x96a3cdbaf6f4baad0184ba9d7fc13b75cf4d073ec2cf9792158a47e18c9192db6ff30bd6e15308eddbd25a0612a57523c67ec96b5d5e2a9671cff24c8d6ef5abdbd1094a24ba4b3ed69f6532367aa32cadede84e08238fc3155d7dc622a523e12606353176eb04f7499192ccab4b67bc57ae847df5eb81675ad06a6342c7084a8a58fd4dbad323ec54ce652d5ba9df7a27da617d75c49fec171a7bc502c35ad2af9)
(br 112
(pk 2 1 0xf70b)
(br 116
(pk 4 5 0xe7efa99c651a75a1)
(br 198
(pk 6 25 0x22b07c8280deb1ac971e96c8b8eb32ee1255e7f95fea0a23598d54133985f7b3d428d608777d35d147212e1679555051a1641f91294ede867d1f)
(pk 9 35 0x3dc32e2596d98bba9bf1a8213957a146bd984a6ac1bfc028aa9256398526356d824146af673ee639c92d82ff21b07ba6fcf7eaa09df82fc986435b006679caf7e8838d0e54b0526f58d5fe217ba5b4c623e1654805f0a5c030aff2d96aa7bbab1c0ced7b2b31d4e8182d4a67123fba95bc0ac0d4ff8d98470145601b6582a6238d977ea4912eaa817ba12e67060acca5ec662905fac6beb31a57a1a4fe452fbb6dfeaf6095bd4973de8dbb4cefbdc293d9449d0baa94977def5b5f0cf91ee135e6d128cb1c0c0b329db2714858171a43710974c7103e70c803f719f254569efd7cd98933092c0fe2323b1c72e27084b3cc8aabc145fd9857ef31dae10ffa346b9f1f34276ab5847953d58850f0b3cffea13bd2bef7117efbc2d656ea4e059546aacf73fdd5da6b97e37095cb15d19f1ae7fbf60970c7962e15193175558e5b598570d4c371f757fb13cbb5e5b0663b6417219c425dec522863ee258ec1886a4bb98e19974df84a24ba9d56e831e495eb1466d2ebaa352d0f9bf638580ac7f3bb07))))))))
(br 112
(br 204
(pk 7 24 0x1bbca96bdc6123b73ef6417546049233d18446a71ce50fc6f8ab43b88f1dbae53392cc5d141d9f2dc4efdb6b73be4c2486ed2497a5f82861520f04adc46524eb33fd2ac0ef8f927f3dffd5a0a62fa4425d)
(br 160
(pk 5 13 0x3db725ff96e273ac72ef1cd1637cb01a4d82f7)
(br 228
(pk 6 20 0x18799c42558f40df7956217fa2667508f548ab62e77ab475c98abdb14957447b122838e210929c128bbf15677e1dce4ef3697e63b7e713da847bee4595)
(pk 9 29 0x3246777f63a082ea36e5be095f3dcf5c275984e38e77ab4c7ff2ee62e60b0655b1897d8f6f5530b94248b983f109f8242504e2da04e38b1cc12170bfcc87bb926eb08794860f30b240326c933118a364a8467e721b6ce7b73d0776ee293da39f1fe9fe427db7982c72db84eb76d32dfca61c7f2cbf18b8b3faf75bcf75fe3b6d5a0effe31ede75b09de7b9083c21c1d2690a3dc2b1c4a900cf739dbbf55a3d07e309051097ef898f829608c5dc49fcb59a8b9b542db7fbea97d85fc64bd0aade5a1e966a4f6fb3ef0497a6764a5aff1668b8ce2d7fee49052fcb7152fcb6e13adfe52e70561108bf123e948f4eff198442120a5f9fc31f3fd499df848297e613fbda59565093b9b27781c0d4ab21b0760ae776e4949ed9ef728bb85667f1e80f6e08f4967ee7ffb54629638902c84fb1dc55c8123a95b87755a328d2dfbd96efe7492ae4cf0ca2ae4c0cabf157da77ec61ec8ca414f55afa7d299499ed7ca918cf2bf2cf9751846c7445b0ec11bd9a847fe3d8aaa34bd08fec171cc1847927b290f1f6b86dc9cd5484e50abffb705778b7c7db0bfc71204fd37a46ff31dfd66968289dcab3bf4b8b))))
(br 115
(pk 0 0 0x0)
(br 102
(br 177
(pk 8 23 0x26d9e213bcc27b33d74282df4fb7f6309eb3cf09b799eb63f94b2566b7b184a2cac7f0557c0b1437a42fe5d32174c4ef41c165213eefa0619364c5d6f633ddfcbafbaa09eb8de8c80dcefab302958d49e243572b72dfecfbeb8fe163162eb7b1fa8adf632e5638e1b31700cf16215827dcd936eb73832f77db56141ee711d33ac57c5660b5bd8cf6fae275cfe75cfe466bbdd825bcaa12d504994567)
(br 197
(pk 7 27 0x5b8846ec944d1a32cf4d9f17f4b5c93cfb0a0f57b559257d14e2838fb613df82abf1c6fdde63b5cfb3fc472bc43f7dcc64f62e63d10f7f6d5764dfbb58341d9277b6cd707b194d687f0bfee4ba98292fc981dfdcc5f149b19fcaf884ceeba26ad03)
(pk 9 29 0x16efb226fb75b6cce5bb1d9283bc4ef0eb5be3bec6e1e157f63975fde5bbf8377f622963d12dcc511caf9083b94a0e7f10b94cefbea17e6e614507b6da360cef2ace2c9753d9bf35cafabc06ba0501bfbef179de716383d9e0b18dbd5a352b288dd552dc1545c5fad93d142149c69f65bdfd4515cabc15d2ade59bfa6d8faa3c46c98e277fe7733df6d71c8ab2fea2dc2bde245789c8470b823ef3c3e033bb94adc7f296c9f63a8fc69fd66cfad03f1a52af86ef5acf7968a2118b9d4fb62f1a7f4989f8e0f9291b36938cfca3fe796c2c937d8c75ec95bbddca56c1fab058ecf352356faa3fbecce212eabd5a62e52ebbab04ac789967783d929363ade2cf77dbde3133cff8e3fd6974d73171a8c5489faa1ce9ff67b83b6aa826e1f6adca218d0ce255f60baef63a8a33ad6f5a2b12bde2607d07157a94a2b0526c75b9ef51728ade52773b3c1d89406128b713edceeb95f3ec0d9ec14bfd)))
(pk 7 29 0x16f2dc8357b04862f0912e7b1cc73263819167aa663f5065c89566c15320dd55ed7ca7e22bfefae33a871877ba897dacd15ab7c5b63563fb82b8aa10b0c8c5fa8d975f7505165de267590dab155ba251593cb6e7197c566a13bd748b728a67638f551adec6fa0b71)))))))
(br 158
(br 127
(pk 8 27 0x43b7af8acc9ff5beea3071c7ccf0390cc41f0f0e894284d4d97510e095f22e8d451a5bcfbc7e3c17a417a8e78ad4ebc6e45898a477bc4c90f36abc5603a3cdf8a965c81d0f0322657e115c1ea63f457c44a898c7825fb7c426b8a31280d1544daebeff631e97509d1341deb57f5c1f6315d51141f119fe0874062531750baeaf393d2283a7a02f9ef5b187a3cc5d8f162bc6a75e9013a9ea32fede5f1ded74b4c5c478c50d7becebb72dce7248f46b25f6e1b78ef78813e33bc7e071d51a65e38396edf250efc6df593aa3589660f5346b4ade2c6911bbc5f03c0fea6e2cfe98ba1ca81e73aa01c62f10785725b675bdd0735cef0fa4e41dbe373139d243ef4c7f6d52cc5ad)
(br 117
(pk 8 30 0x8a128e463d487e7ecad710afe70446f9a722cae2a3d53996c149c1542839a91aa6571e8ad7852c1f93f46cafc72bf3c29fb03368163754d87d43d5695e46db189ad6e67759704ea06c93ad967df2fbfc65ab77cdf8b76b8415f28b8a931495dae1e94ff71f195a478740663f9c7bd04656a97acbf306bcd9cf7c54d864301aca0a3750a29cbbc023faf78ea156bb4fb8b823cd6f533c3793ab5db5e57b901e90075ea72bec137b1405caf7182c4a6773177dde80ce7498ca50c354564bdd4e83367894063d22f93c4c58262e726caa3ad19cdc8f039a55a7e3e1fa656782dc203fb3ad4e83bb52d6488fc87479b2a9dafef8dc7a6d10d8dae5949459a98d98326f8a2cc17262e47ff9bdd3d7)
(br 112
(pk 9 35 0xb7acb82db62066525a314efb827d633d2a3fe9c7349098b98fbe0bf3177fe0a9cab3bf37e22ec5f114663d296828bfec21631e81df58facab68ccee17b9e277997c51bb5fec933b80e0f1f9f4469e2159704c5dbef618aca4adf4b4f6c7519f6862dc19a85b6feff3176fa11cc7fb10a4eb282a5ac65240c7f0fe3e0f2fcef12e39771ebe2c13d8e9f4c5dbe6e87d680ee19c7c742e3bd3c07237455a6091aa30740f190c28feda51daca0f521a73c3a2ac77099e6795c621c17114e1d68d6f8e658a43c0f3f8f4bf8d96e4631c3dd968ca4b60622e31fb03e4eb29c5b4520a30ffb0e9bf155947a6d721507b7deb347657d0ad65ad2cb2666d6398e594ad04df7280e93109b5df87a0f7b3945bad60cf66d1083dbb8cc1ab548298c762c8ecd22b87acb1d01c066d2fd1d83d49b3d7)
(pk 9 25 0x62359b5963cb7f1e383c426f928c7ec7be3779c4c13957bc8560b2fcbba4cab0195f3141c0fc77f1cc5076840f35eb54408c74ebaf33a0ec94996e11e08646efef38e0798efe1f6244e883ac5cc75bf47df5f1d5e32fae377acd92b6cc7de4ad939158b98f048b42637f01e3e2f44cf1019fca7c710b17b8fe97d1bea3db1abcd715ec1c6930798b8758e49d2ff4154803321d6fe1e62e07e09ec7fc745304fc7fc61a98fefae1cbbdd627fe3f9827fd39cbae0f35c74ed397975d49f6ed796387dec75f1c470a33fab58237fa1defe066386608c3d0c77c507cfac76305d967783cab05539d752c1ebbfa4327f67a3b7dabce55a93a280e3fbfd43e564721d1bb254c070fe34fda2ef93d4ddbeb73a847eccc3cfb432c8cf5357a5f1d131ff18f62d65))))
(br 166
(br 114
(br 102
(pk 6 24 0xc939e3a57e7ffa9d441ec760c14c4eb43ee884ebbfab5e4d7dd73ad0ead63bc9f99e6e7f9788dbe12fb29)
(pk 9 27 0x2deca28fffdbca28496e46d7cb305594a915c4963dadd44962f31c728989ec3b93c1e18d94e707b460b6e788e1cce9919cfbd22e78fb1dd74e513c2d366eae92c74627c4777c6ec525890ab17a624212c9e8ce2b7cb65d0d4b7656be563c5be18ab353ad1af2b32e9df8dc7b2e8ea5c7fd980e8a2efc5e5266b20471f8e63a9d83b2ba96533ff98367972c76c78791efb75430af92cebd75d1aa63f1ba91868bbe07a92c8fd446eeb5a1585660c2b4be38aaad3bc8625e834cfb37c5e9f8b7092333f1a2eb3c7e761802f9f1cb72c6a6d317ccc4ee22e5b09d66dd56c79f622ef8a6ccfb338854ff9dc2df4dbaf23f30e0c2f456298e1ae7ab56511875cefbd3cacb5e83d5925853ab5f59574f31a0aeca5d46b0c7a122ce7f5e1ca0856671e39e55898b9e7fcff13b750e0ead90e298f51b3300bff1d3168e985689bf1a33f1cc7df389de433f3fc841faca909ffeccd925f7886ce3c68b7ae128d6abc42526a2b474cee521ae1b0f166dd0d7e2622f2deef6196e1d7f88544a99e87141d6757b95d72970f503c2acf8b1e6fcc345095925153c8bbd22b888b9267d983cfc3f75884ebd75d18378a988486af61acdfe13a26c7fbb5))
(br 110
(pk 8 30 0x522e823715048f528ec13441383439a4dcdf191ea78273d88dbe51e385dc70f3531e281f5abed83094388cdb1e28df6345d831b84a1c273da839e338e0914e38784613f483e11c173dff813e38499c65f744520b1e83cda5e2959dd01eefad071b3b51b92fab47a1e914355d5058e0fd29b7d96f24641406c24378770967a8679182bcbf1ef5533b8d1751476511393caf8daea7a2771909324c38dc77d7a88ec181c13d726d45fdee07ede86369daef37e9b1e80e5a90e29758e7fd506b1e7f5327acdf689baab5eedf21d94ff08b6a3dc1e48570e5233d95d75698eeb33c8d44376b6d4ce321e2d58fba519fdeed56ff9)
(br 194
(pk 4 10 0xdec7b7cefc421d751bbdc86af)
(br 120
(pk 7 26 0x3d865ca93bdabd47dcd905878ef4b8bdfc4f218f81ec478c51fd2717a6d4a32d7c868aa263e459bf84e38430f5224efec7ff04b8f5fc445d36566e6cb5f37e0cd44ef314527fbb1d5eba0777fae6bf6a7dabd6e7bc2f948a50d6b5ba47a7115)
(br 94
(pk 7 26 0x94627f98b7c3cae5d44cdfadd23fc531fc9bd1a71dfc0ff2ebab4559b90c8f8af663d94c74b175a5362a3f9b9bf178a325bcfb886199d7b531e1c33ad5d7ff59496c37b98f5023258f039fee203fa956372fd5a0a43525902fa49ecccae2bfe2375d6af27fe39492e1194a26a77c4577cd2c45d4324f0e6ed6b845e590ee0392d65af)
(pk 9 32 0xffb791e638c78f3dab774aabc7553bf0909c639ecef1184ee564a265583d89e6bf7c8f2131dba63adcba77e17c4230d92ead52dbf499e6efe23edea447dbdc47fb4a3c4a538616f5fa46e536ff7228251e212be9b2edbe1ccf2957da915da5595d367f7937e02396407594ba4b1521c328f575798360bd824bd6a5d258f4571ce26a07d0eef7f80e4b2907aca191ee392e1ddc2595d45093c40702e383c533594963733ab51a338f948f4970de1dc259389a835b52f7ddc06c1bbd574bc8bd5eeb9486a67b50ee2b2cb64f25551bdfa8878a692e9aaca3f8bc0fb18a5d0ee4b595868770bc966de79fbb9e40d9e6a3430c7f5abdba37e63bfc9d362bbef5282c25d5fd66a63f51495f0925ce8ece2938fef705c97c5e7107918ddde1a8461eefc8f26c2e29fe8f3f8196d56e0f3adeeaf5d01e4be787ce59141f0b3242a828f4f03c939aa6ca2e3be8278d6bae3ae32ba1f795688c9733e28bc1e57ef91bee63bf8f8bbd8f27174ef8f12777a96ce91d))))))
(br 114
(br 174
(pk 8 24 0x324b53d08d44de6ef082c4a2581b6f46dfb8fa705d45653ac151a5bf59c215adc3dbf866ee8cc3f201b372371bf91e63c9315105468dc4e2ff7ac63d86df1d55fdf771abedd447bedfffca46e7bd6a5e5bb0f5f0c42fba9e237bf81ed330beea0729fb21fcde7a528d1bb467bdafa5cc37d92e1ea973b887f478bdefdf2d446e521d1abb2d1b06e738a2e911fa56b663f92f5e2fc3ac1bcbec3753def265be875b5544c4dedf4b11f9e8d23fe84e1693cef769ba7a620f7b23d8c3bb54b2f27ba702db8dd5e79179ff48933cfb47b9c151ae8bb842fb7cc69c2d5b9d6ed87)
(pk 8 34 0x7f83c8a872d85dc743d85a583b8cdf9583537ebe0742ed4c4635ed5b6d9d6516bd75d0fe5e5dc30770aaf6533d07675c75ce0ed98282bf5bfb56db2d40a241edea8e8d4e0ed786589258de1c3d5ac537f0c37887fb6ac86c3eba89dec95dcf37cfb1bbeb8566af31290f2ea1c7b6fd929716b8d15fe4bb170970e1d02d131761b887e7c4973aeceba28d44cf3717a29c48a24a7483f2cc03713c9636f5445e17c97d66077a33138b6ccf9f150ecced4a8d0c4ffb12faee13ed6d42229c25f6a52fba645c33f829662ad5adede9de8a8d179fd4e82d94504039fb19de572cad5ea657b8facfe19e16dd6d98daacd8d4c5714a56f594b61e67a2b567794abc145543e930ce13f450dd2c1ea749e2f59ad))
(br 106
(br 72
(pk 0 0 0x0)
(br 161
(pk 0 0 0x0)
(br 82
(pk 0 0 0x0)
(br 174
(br 112
(pk 8 29 0x11b7ac4bab2a29b491f96cf978c6318b19937b9e5a3b4ef6782f6f4e4b52f42581b5f813ad97e3296bcb0efb77592d1d1caddcf2d92ea6e7e10c63fc115546f59eb8a28c972fc963d039a803e500edcd91b588bd08d6e1d0ca1191de796e0e2cb6e45c323da8e79d68a5b63146a604b07758e97e6e825ccc6bca72f85ae7533ddb8781d72929b213807ee3d2de892ecc6792a34255b17c253dd457e1d29f7c48656659e346b9cbf1f097cf6f565094b464b6c65d7387c5bf2c6e8225a463db15982e0b019de6176483e8caf8948ec7425a70b42f91ae71f007f44e9)
(pk 9 27 0x4f923b12ea91e337737eeaed794984b0406a23d2eefa7798627321cb82c9260e32b0598412994696d4c3daa3d8905765155aa15892c82a4e324b0ff951f737817ba18c4e0ca83a3b7288ba82356e987e464dea39e3ca98c3f2e1cf50425dd1ec2c0fd5075d615f28578c7589ca63e6f57facc1304172595f513780d4e53b97cf237bacf35e293bed5ff228f714efafc99e062f4db0cb2a8c0b8a1f37b74ac2ba0b5409e36c33eeab754445d99996cacc6f59ed1b0c0add62596936d579627ac5e82e8d326ca649a9bb95c3cdee159abd4e9725a0a0ef5dde5ac112abccbaadc8da88923693959e496fd9bba8facb78265aae7b8f732d86c4818ae2f40b187bd64931093203c663578742e2e861ba2f5b185ee78c48d986d2d7d6490f88b9eebaf594b9e0a158bd6357c938563047968d56f67bd94e2f4dd573ec9483d7a5c323dd78b432c60bfe25c7acddbd3752e1695d9e9))
(pk 1 0 0xb7)))))
(br 120
(pk 3 2 0x368f43c466f)
(br 174
(pk 9 33 0x13c1d6fe337efb3d82c8f0f7f833e4de5aac8647a71872d48713d4f28f2ee93691e5d0261f74dfa885d417d691546e59193848d4a43ae83d3536ff84bbe094f4de08c24d7dc121e57dde0b06fdd3d61eb88d5a451bdcceeaf4d77dc1349b9b416f6037d827c8f5d297536389e96f4477957d82c4b6a1dea6a7237b95f297d6124ee4780cc35a82df96e3cf5ace1cb2f716794d7c108bd7a3964781983f60f02ee7f205cc855b48737efb32fa11cceedf2be73b893de595ab9dec5dd38c3d895af5cf0d35ee78a7797d5336b9ce205a959dcd7423bd949d6a3ba0a46febe544f2c4a6d533d01bdc3782f83af61225146e1cf09e3ae20efb8f672c7392a9b69a40cf7a22b8bba4067b73c79a8f6f2e16e9b50e4ee1bd44a5e5f41d871cb2cb8406f7738c1d29ea613dec7a96b84b2a66d1cb13fddd6d7199e4784e6bb954a5943e338baad554d51b9cf7f23de37169eeea01e379d26ebd991f)
(pk 8 21 0x16bf2cb32f7b8498b9bab2a76f83c0f379f76522aca7ac8a93b2d518b21735f5682c420195b85072bd961c592b6ca51917b961b879652f33ca50b59a4e2f2bec62d170f0dfded7c9e4f21ffe2b5e54ea497a5d0e83a57b2f5d1424351f066fbb90dcb074d941c117915c4cf3786a1782f24af272deaf46495a94556e8bdca939a95c17c9492ad190be4e07ebe49c2c05def27a8e78d68da9b641d49c0ca770181996f0e807412f02f9f9237e30494704cb35c14c1ad7952679923a378abd703a3e38e0aee9)))))))))))))
(br 165
(br 140
(br 146
(br 112
(br 114
(pk 8 30 0xfb03349a885717364ceb59a302ad30b6dbf2fc6aa3a1d4b06fad25aedc5dffd3b09058dc27fd81bfdfd5b96d86694f7c58c1273fd5acbc6fc2c46a4e78ed350e0a6302ede9dade9ef87df8fdacd356ea2da007e9cf266760a79b586b32d9ca6a0a658061c3739d8d4c972dacdbac3055217aa0d1c37edf0eeeca9786cda65bfd8dda0bf651df6c26fc760088d92a46e7a1adbe38016900d3076bb30fd3e9194c8b8b94c27b5fe05db8298e4c7a6dc7838fa278497a9d5b4ccb7f9852725ca730bfce5def39bec75dd6529ad93b012d996ff30cd396cced0a63e1992da49e1d424e9f66d5137eb73074ae9071b8ab2fd924ec5)
(br 162
(pk 8 25 0xbcfadfa6d3ca47c4272ae486b0343d337d6d86398a717612fc7326019b8e5020b3e36f5b94a193b0194a0e3771750a1cda5f9939c325e87729a83253adc67e3265fd98e7fc4db68513d35f79852665dcfa250e9940b968dc14e71c32218500859f71c0741148552348c65f78656fa6c6938acb624939ae50ee2b7ef6f4237d3ef4f2b6696c2ea77030bc3b0dfa92ad92728a4bafc51030a26b8bb7add4f56a9dfee54696e1409264f32c154d5a22a2ff13e3317add0c458d0196d3295f0be83ab4c2b7297de320a6a0587d2598424361a94baa10226f9d86c94d63b945050bcc86ad91f)
(br 82
(pk 3 3 0x37526d75)
(br 122
(pk 1 0 0x2f)
(br 166
(pk 6 24 0x4980b67375be3accbf2acbb33a88bd4e17da3930d794c38e1adbbef3d957f4b7c12d70ef8e931ffcff21476c375)
(br 160
(pk 1 0 0xfb)
(br 204
(pk 6 22 0x2912a38240aca51da61c3e3bbd9b94517371484edfa2fd07edc5219828450e412dd871cbf10b6c7a06fdba277170668d5b984871f1a8419aff72e38845ba15af1f5)
(pk 9 29 0x1082985f28f4edfefe950baacaa747aede021392699332482b76184fa65ba160e357a32a74a7775be933364eee5f82bec6fe652f00c410bc08297f34b2aedb469a6a3b9c3b809474ba847a93179b42c29bad0e49b5a5e59329170c7be517365cac9095bade9311714ccaf84905e9a08bb882935b945c266873688dbeb3058f942dd2fd5e82dd4da6a1cb3752534688bfccb52a6537efbc7685c0b52a651153beffa7da38914bec0c14a39419bb304cd04817f59c05d1f246d3ec49bd7de05d37646d1246fd7702c4807eced0ccfbc8cb7d2a938bcd29705938c007de80cdfec51dbe1612480d8d5e8908f7445fec1368be5a0596747191f0d1811196c654a5a7b649043194b046efbe70960456372dd38c8bc97a394719e2e1f0532482a5351bea552c95dba4b75fe7380da43ee922345fa0ac11bc398c4f43a8ea54e8a9ac229fac6aaf5f60b4d8d6969b4f4fa8ad27d2f7ddb8e2f1945ddbee2e438fa9649c5e826113d92128d666fb3470e8a437f4e76729cd299bf64984d601e51ef5c7))))))))
(br 124
(pk 8 31 0x4dc6f25e8b2fc8b067b3692c412e82d0e274ff1142c4aa659051493a1281c3a6d2d5117c389d5b9646a5f8ad2d7296dce18e30b1782629bd9f0899468c62c8b0a0bfab7e05ffc308c144a1788c56ea45fe7bf3653f8202e9a6843fe3d21fa8a6dfe090e1985f3e63a382a2816312f7f89d2225023bb80470849d0b7fa8e3d608c82a5a6fc248bd2c87af08abd74758720e48b78709d9a4ba4dca717505468ca9a7dc90c8bfb)
(br 121
(pk 7 25 0xfa62a62f61ad6c96d8e56e13b5ac62f9f319e96fa25d0bc6f5e1bb8986a7c731c6e72356ff515ff143b653e8762436fba4974f6bb30a9ccedb3bf5137e2748b562bd62dc9d7ad8df19b5460308b1d351a20894094c8620a9)
(br 139
(br 109
(pk 8 24 0x8a71258f56e0f5ec649e4b5bfd9878ea2c46a1040e6d3ed6b3092cdaaf619be5eb72cb1d37e468d888cc2ea97cfb2bca749e5a77dd9308f5866d08e3ff9f622df8b5977626e61863bfa5c88b860137e4b29d2f3922dfff55cb1d2ff76526615d9b2221ebd9b56e6fd8330faacc2aa922c82b58d55e5d34efcec13f49c9092ec94f80a4d135db1cbb6fbb35a293211b0888f1ff0979db68e5749d)
(pk 9 31 0x8a4e861dfd2d3373b0c454f38babcaca46c65681369555bdf56e7d0c2ad60add3b25cf96d2d8b12fe4460272b293fece7d53e92e73f2ade4f61d1cb7a8ea527b9daae561ac8a58e236da8a0e3d2eb05148b62ea27405ce65f72b25f78aad52201b0d6f5b94a94259559b27ab446ed0af9421d55eee09b7a8adc4b912fca4baa4951f48f5d4c85b51f4a188b51dcbbe2220a0ec72eb04e2f2af64b4ba9c93c4ea9486d545b30575a3ec9de48dd8975b6c113ed1b7efb1adf132f9772b4af7c2fc78b739929e27819e66cad3a818a71196278ac24a56f28904638e7668c8abdb6c7d528ed98ab5be57d0763bc9c4df49ab40cdfd1a6c8c4f020165f7d459f48cd3d4a5d6fb9dede222fcac2b65bef480952a788ef53b2ca188b319db4bc90d16dcdf37edd2eb28a59a5d5bc9a56d5321b59252c714e938b066e180b1049e72fb9d8d50bd25d52a6ce24337d2ef2ea8ac319a3d328ed5abd8ee7791130adc7b2eabf493d9272ea9a2749d90a296faa43ff))
(br 109
(pk 9 36 0x1df5dadc96af104c27bdba5915bb5f7975ab01add3e4bdf51dd976949edba08756b77fb0c67ecba8384937d8582bbd221d052636d1149aba8eac46e8b499655e9d7ed76a3e47bf30bab8814976f562df4da9cbabb189efd9e4ab2f51104c24422b76fcd230b17fe385aebc5e4222c1a0e5fbb4df8f66fd492d8e611e9b4411b81cc329c37b5a897ebb093a5d5c84fa2cefd077de22423d01ff452fcdac77654aed30549dadf92cc229dcae88261f53498d789b02c3f2753910706791badc8f24b59a48883aa3effb649cb48dad33620fa40e516fc23bb0bdaa6fe96c8d53db7289a86336365664ba2932911712cda5bf6b12c826fd7974c37f88a8aefacecc314bbec737f0c425d60e92de9e93353ab7049459a8e366359eb59013eff220abd3906e42df394b5eb0111434575870df91a6fe766fdb808f1ff36a4e9d92bb0df1c53e963b24c2bb36a939dcc4daad097d3cb632e478db8b72102a72aa39ffa29f17763910e485749d)
(br 177
(pk 1 0 0x7d)
(br 92
(pk 7 34 0x16f0927129510b7ad5a8d96c9e03ed134744c2d13a22b5975b6fa6593c735aa2b70430fe40748d605cf934cbee992d5913f94d3269b1a8165d36b256e3d755bdf53e35becd36b49a6cb2a09c46b3b0d9dd63adc04aa8aa35a367bd6f05bd65b5ad3e76c55954afa5e2509ff4d98b13d8486698d)
(br 193
(pk 5 14 0x38ee8af26fc4136974967253e3b05d48659)
(br 88
(pk 7 24 0xc89ac74f73ab4972c8865edd34e338be2f256815b824cfba98df6889d011556ec6c18898a4c86afd517b7da4b73b1a77aaf6fbaa9d63178cbc80d1c9dfdd35bcdf8d235a44ec5)
(br 103
(br 122
(pk 8 27 0x16c74add3e83a6b7444a3818c92cdaaf22dbf2cba85afec6b8b4d0cf50d6fb5ad773efd2690bc611bae48825d12efb72058bbb246f1609313953ab56edfd22b0498b7cb2c92ee359b40cba31224e84e859efc5b7e45aee313749975d4e417b94445717a4c92080fe96f24dbd4f56996a38f5b635824c718ad4ea6adc44653e20967542f311befa936d997ca6aa3d1b88b7ee5318b37e8e209bb974dfea72d2fb02755b0a3b74c4656e9fc9c70e43)
(pk 9 32 0x5961c2de2aa58bd82233e5b3953d5a058ad87faf96b58331e974bf499269e045da389e0272ffbde54e5b3edbc09968702d5e7bad0be8e43f695f6b31c4911df8b3952e63ba9bf3456b72d6b656cf82387dd02e4f56fd5132442fa56cf91318924b90e6f1413a5e0601724568d6f73a8e55a36524b602710a3c56217d1d8c6b5c948492c8bc9eaf116343193c856e30b7ad99a4cd4a5f8dcd95ad47024349abc4122b938ea8f113974e582c746dbe5be650c3610adfabbd6d9be97d3c7d57b05453dbba332d6ed5b18892d437915856b7c396b6f794df29edf4725c4cad917993e334a3ade9a5d5b93dcae212d124ea9cdf873884ed78c54f8edb24d4e198705817b6dfa896f192227fd0afefd690e43f917d1c41e1d44444ea4dca4f1cb433c9bf6aabce21258ee5b710e4f72ade126243dfb59740c4d32fa924e53c4fd579113890cd5e551c0e9046d884f25d6ead9974acd9984cdf173c5aca3243df4f80e71634511fb))
(pk 7 26 0x11a3118fd05aad138b639be970afc91b5a71018031a4b89ff7bb48d440ca426f98d28c5cb04bba4a500a5e28056c93322f0ea217ddb09515396d8d1ac5162dfde5d9d91a8a52864559)))))))))))
(br 154
(br 121
(br 110
(pk 8 26 0x2d6993dcae705192b8dfa6633d569e4dd4257021849d3180a933f504ef95540213bd464daf794af28aa11e8c92bcc2ca65274ae63df058915c65d4b7e38f0c81301256c8a5d58c7a860cbcf510c488a653699e0e2787af2465de8d5a3736c38650e02a63d1086eda6172630471dbe87546eaa486d710fd4454e796ad08d12fcab369afa1dae434ca72e2291afc5d8f3e2efa948e8ab01700911d4fa93644a7136b7cd7db18d488b953416db05294215937e9894d702534329db20ec5191b76b3ef3d5)
(pk 8 28 0x8a35a3df2c52c56fc52b965ce8d193dea73ef136f3d65cb1771ac7825ddc8ff978e534790bcc4509b7a1cae167ad0f4247818064a13b8967cd18953eda1129c3b7c46359b4d71d2344fc7438953eb321d5d1e0468e28260389d392681090f10901c2e88e3a639e8255613a4f8f35c04dcb18178eae75109d71d1c058269392d669f2bad7c9e68ea42741309d0a8f799af0706fb6ed2ac7a7125a0ef3129c849ae8f5f853c7e31461dce2720a9f45a10756a45547d5a32285012b817e5a8e52b931db23d79a86bc7264bc64facb22524c2c9fb57c5e68baa1785d92fe25e28cefc0414df5fb06a13693aa0a0e527b46a1c44bb9c5aa2543))
(br 111
(pk 9 31 0x9b4632af0c8175a0351082384cda30be3963ba92c3a139b02645c78a927c7ec69b3f5951b4b45e04058bc09555aec8c867d575579580cae64b887172b13f90cb7f1e98132ca041e908e9c5fb253c6504808f55a2712a34d91a82e92435a362748864049b09f687e09b1ca7fc3a93b4cbf539b5da717c78f23cc64ed08044ef289e1100d109804487412e2fbe51c7346cb2be9c035a8f0053c468403ca8d7fbb62c8f538ab13262bf8b95c44e58446c0914c7a66d1f95a4b3e26e2a7e34f34a7912e7f943f6c9e55a6d35d5edea28e9ca4f8f4e28aa8d4a7faa46a7dc945eb1bab4e4379f3509d5322f946b556c731e6347bfd5a6d12b56d54681da80e9793a529b2a111025aff8c9922766c7c4be3cb5712bb54c939c76be146d534f99d5a8392c25b613a251f8dc967bdf26d8478b5c23da4d9e87ea44d92dbd9fb52b97d5ab012552789d05d999b2358261ff172f0149c4afbdcaff2eeed30c594d371e53031374e4c9f7109d333b)
(br 161
(pk 9 27 0x13b0eba98d48a78b92ce2876f9fe4e853be6b8f43d0392d92870cc52274069b2ba1d6a717a082754d737319a84eb56577d9280a648df577c13a7fd4651af88b5c70e0143bec162c2211ea8646776050171744d76eaa2a56d8f4f5913dfa33193261c86254bf216bf7aab2aed0e434ecf24eb90443ab55250b6401fb149f96b8f7c37c19364f05d506ea50c3cfde4b6d08e3b87e6f916199efed761d5a95d373b2d496070467637529bf367bf466359c51a3243319fb565743ba9edae534682aec65834390c7ee401fa1fd9be23505a6cdbb56e92cdfb2425cdcecb6a50199eefe4ae123d3c645d0865f4949d59068fcfae2d36a546ad46486a14f95ce6bd6acb2587576e2eb28c8a30ee6cbd6357d8ddf138845d42a290d3b0894febec9ef2533f12df5763da384b37308771ebb50c0b44c9ff1964b2ee8ea4fb8d81474fb1d91f431623d481cfa058f00e0a7e5b0fe6d3e1fa9247818c9d44921f53de2d580ddab379594653e61050ccde495c0493f544a4c2db2baca0bd445bf12fa7ed4e2fd173ac6c9d1e724653e7c676bb1e9c5fee4d737c8b6abb09508cbfce5477daf2f)
(pk 9 41 0x46a1c23f1c8f839495c7a6b8a3750eeb34f97b244fa6294c369edb79a9cc91d8f32c3f322997bde9944f2b23e8e479113d64ae0b7ac7a9bc613a6a01ea9c55e27cffc94d2e8d0fe8401c6f92d1a5a356e8947a1dcbba95e69351c16596abcfc4c90137b3e64d1c6e8f8712e506e4eabd1ed52ee863e89d2f4692ed1a9c46023504dfedf059647a877949cc2e2e224b5980ec7a8997de5b6af7d058b64e8210dfee8c870e179f84243578f53c8fa38938ba5d349b962c17810a46b7b6a00efb7a59453d80e3d35c4ac6d521813f177d32de6a54f8ca8fe7ec4b86753c9ad49d72a854c04c9de2e0a79fc4c23d7fbece22d48a6709dffb0265298e7fbe057609274e2edaf8a1fc853daef4ab9f00bbfe44e8c96b3e0998f1a7179a1d2c1ffd5129247a5a3b60ce2ff369ec7a8625ebdc812b57647edf1cf17439c5d6a575984927bf46fd01a2c9d30bfdb61d38bf538bb685ecb2ee839ae7b2929e8c134e192247928f4e253fb6aced65))))
(br 122
(br 166
(pk 8 28 0x9d7d89d3238779b6be870928d3157abb4b46486dd3aad63d1bf368f6ef0ca3eb2ed6b7fd99e64bfb137370614d58d8237d60eecfcb58bc7fb89bf26fdeb5b06df0a05bc46add7d8710b3ea3e91a412032d04c647aea5b9a9f18a88dfef89d7dd509d578ee34cd0238bc1823e92932d75c304e85b690c2cab757edbb4c4d05c360d76b725abc9b36fb4fad627b947e712d61438826ff9ac317cd9ab38adde73e5afec6ba43f0560d356b7d9acc36d2184d2766cc3a6504fc977dac8f49a26cbfec51591e98d314699ac867db894fe9344816ccff2cf96d6179a8145fa5e7abc5c6d2896ab5a9a5897516ff172edb6bc6e516faadd55ca2a6a760cc23d43acccefab77509db57f8fc865756b756b7dae8adc32da9a82578f)
(br 162
(pk 9 32 0xc8884f2f297acb617c6dc5c0be91b39242179aebc168d7fcd024126ba6e559fde2988b0e85c62dfa7cd49f7cc25d087cc5de4c1ae6d394ed44a057174985e24a79967c53b7e8d64a7dd944749977192eeac125b26c125e5d79adcc69829f82dc5b969acc4a539b6f51a9f38b8cb1a745dede350ea8b0ea4e692ccb04d6e5b12e55787eccd4f92c32bca4889756e936fc4ff330ade255ab568d05590cccc8d4b2af5b89499efcdfabd515bd4e3f72a356bf4d2533f572d4e2eed51a66fcf101c52457637e6d892383c77e9a78d5e2ebbfa697d513217ab93f1a11691bf76f1730a8bb2bb1ab24b2142f023a6156ac1acc06c68d1961be8279fea05615dc9b251c5ca496a7df36ed5863501cc2d245fd27ede574685d687eda15d5b3f0e09e2179a4cf96156f5bd3618249928b7e5702910f885ad6495c4f0b88a5f056a7e3108889246ff5275395a7e8dabd729795a9a7299a75410fcd44a6d8f)
(br 160
(pk 5 16 0x545a9a7c136dbcc519ed83111e964da6fc7efb)
(br 194
(pk 5 14 0x2a67f68f25c59ae7d833c6a26227df7d4f4071ab554e71725)
(br 210
(pk 6 19 0x5ad3e37e4fdac7aa56597fb29df0d93f410b2254eee253b073ed8abfa8e23f9a13ec55fd5ae0fe2c0cfed1d98ef95efb53b8f40741d4e6b8495cdf948e863df5bb7fa44a35)
(br 186
(pk 8 27 0x13f1ad61c5e0e63d5be524d764b17dea226d1ea1d18a92f313ed6bb46e2df46ac325cb3716a9789708cbcb5efb0c24b1cda1d1a37df50e3715d33ac59c5868d121db35f69991896aa2dd6e8d36fb3e7f9c5d88d94db0f7ca60702c9d3eb50493bb8ad62f880e61515adbf3df8df8ecd0bd352c9bbbd27d05694f98ce2ff75b5ab8df9b38b336a8d6ad5bd0ea3b1b0d16324d9f251d78b849491ead6df6e9ae9b43a34d5b3619c4aec6bb43)
(pk 8 24 0x1355339aa395bc5d865b12e7d66df1ac869b38b949f17dabefc9b6b0f6d56f6fbcd0e59512ef4d36a390d8346d1a1629f595c3a2b4f5ab5d8098ad6cba3c3bf78c12c36fa8e47daacd1ae50557a4305be2fb9682534dca61e8a53e19adfd12a2c310828f724c9b32b7efc1e2c4bd77219f446cbc1f8b82fad298660286661515255886b7849ebfc1343885f4882312e2e17d1d1a713082a1df553304b11ea5825bef881311b1026cb38846147a6e939937609e2583a665f6668dabd7de2b72564a7c5cf7a4ed5970d989562ee1667649e98586719a0f52d4765db67df17f329f28ab0b615428adb74eb42f126179be86e86b37dc785be99785efb22bb014bd76c6065fb3f4d29b469e7de0c43c3019a99f0bc6ff55e9cb1b0de1d1b6b8b)))))))
(br 162
(br 114
(pk 8 25 0x13d4429d161a1d976d84fd6b4bf0fe9ca7a44d7684de5feb75bc86421188576a72c8edd33e44dfea2215db6f8baddd9089fa1cda142fe528a9e844a53c70bbb8ba9d2cb26b4621ddb6ff75af02f646e87369c5cfc9bca2563b093ead5165c3ab7728a34fa8594d3ed2af4f7ea772c87542af7fa34f797e217294fcfd1da97bfda10a1896f7bb235bc44f65f4fadec7791105fd78b9199e2cba676c388ac71188a9c70d997e9a1d6f57af2e757fd31edc9aad69a104d1a24a75d22acac36359a4ef5b3325cb21dd8e1c5d77639788ca497ec1a36a121c2d3ed34c15ca2565cdf94cffcc27d37d37e53c71f9555b984133698bca8a35ca09a10593)
(br 102
(br 111
(pk 7 22 0x426744c2e52e52ff7d1e092638777d444406987e137fad412684c4e5614688da945ea76a09bb24b8ad1ea1a70c92150a9c3b5e224b94fbec70a1126c154e31b52b824ff7d1982674d435a289f9bf055312e864ccb93d749692664138e49d089656e526df10a056225cf95e8132f5aa704d1a5153a3d8ffe7fa4d84c704d5cbb46dab9)
(pk 9 29 0xa2cedfb1116da8bfc439737702ef40a05f79c5c0df437ac72fe64dc994803c797e1bb55f7e0cc3b97e96c9291212c4c1c47bccc20ae5fea2620222035b94e3856b9109480ccbf642a0efa12c75e3963b9c97148561867e80c0472efdf7e5bebd5c62057283b1bebcc24aec7a70bf2198e7e96888904dbabc977ae9813c5c147e2179b1c74df28b96daed8c450763875368dbfdf6d463895331099e6b75abea9bef717e50ca6c1085798972a30bc5c9b13e94867892edc0aefce2fdae52653f2be80bef5306f8efbd4eaf530157019490e0b073fdf474b7877eb602ae57ea9c5c85ce933553c932b15fe90c32fab7154aeada6538724f1a8a247209add0e5f90c2da5c43e6617d13e4dcaa75aa355ae70b005c92ef35461d24c4d081fb1f8bab4ae248f916acb82c56f9968384baf05e2e32e16b450c5ff26d42df11596721526b77da72bc5f8cf3055d12d36e2e6705be93f1c0aaf7172ad6efa328d6aa4ce2e72f94af71705db1bf5ef31d110d25e665cfd1a872fcc7935b899f))
(br 161
(pk 7 21 0x1b6a43321b0c30767287b20396a3a1113add76a736ffc0248ea613bb5896a4f00bc487f462bf13ff576131a5716ef153b6cbf2aca51abb0a71709cb553bc5fec938b8e9841dfab7291e31bbe141eabb9efd6efbf2baec6e5f94a92755a8337df8285f6da6a9c072fcc56ebba27176480bfc8bbe8d00cd0d4ae0a1dfa94f3e2d58a92a15db9)
(br 166
(pk 8 27 0xbc55ddf3e3a9c45c7c077d5995d4ce2eb215cd12610261f6d7f82fc76209298fdb96e1f1178a2de3feb2d72e1afa84a79d3cfa34a084a7e841cf0e3f156ae546829ce6413666d7172d83e57450273ae8ba8cd6a4f1ac5734b5f580564b563e5d426fbfdf54f3e0bc3e0557cce7b374145e9653ef0da828d292c75086560fa9a864b68a190ab5599369a7f548a43a7b8b90f970532eeb447fe5c9e8cc098e374531f58372fde6da876c36597ac4ee5bb1cd5be3aabaabf9)
(pk 9 27 0x29332cc228946690c6b0b5d974c27775f885da32a635a29e229625d1ce6a528a9bc7309b843eb037a2076c45e65bef98e6d6fa8b8dbe2efb3e3e5b9eb023529257cbf37744c862131ee93c44a5a23580e5d0dfcd3e0fd08660f86f6e22ff311245a8336fb8b9efcbf3388445b63eff1d18a820abb2ac72c9e3492bb7cba4341d837171768f516e318ef3bade210777c179b97d4b72cb72e8840763a20e8bd1f4fa87b24d9e6756d99f8ba99416c9791ebf05efd31cd472c5b8cc9bf5857e405d34dadd35f408067d1aa1438a51e1243a47f554693a3308b9de1cf7847c90fbe47c68d99a6d88fac09cfa998cebbedb499e2b77d5087472d3e047cea9f44dbaa75ba894c44bca6fa9f52a1033257adaa8637e1c43528f04dd4055c49bef327bd65d2ca7c86022130b956a0b97)))))
(br 166
(pk 9 29 0x7a7b2befa5d2fcab4763788e6490fd5972ac13c19d6bd01c17d493cb56ad6714d3653e436f80ad2724abdd085764b53389972d6230a67bf6ee749ca5324bf904df40bf7a346fe5e696f4ee65d5604fcebc299b8bad526675392d82f363cf84b04cafa2f921e8534ab4fa6d1e241ae49f8df489f4350b754d6e370927fe833284267171f10f7c4b7ae6d1e6e90fc8e3d469ddc7595888af26fc9b9f63bc36213bf2ad769a6f48bf13cb2b8170c45f3ba79b2e79742fbcf38e157c5e655da365a88446df33826033479058a865adc5c4d7915bb93a49f793731e820efebffc24af098dd820557a6b75893e9b8e57c39649f1f7108617fcaf9b46c0b35264b798177f48dcdfcb84a8e099649aae3ce95acae4b5688ba4e5d594b30e7d5ac2f85a9f5395f569565d1b8f58245c9b50f9c4d48a71530b7528c6384992130f7aaca4bf29f25d2d2dfe2712ee2561a3dbe6f92e8d3a86638be902250eec725acac347b1fb013f21f6b217a438fa82a69b8fbe7179b05451e677521b682debc28267f66fc4b9f149c7d231ebc332284cb29a1fd51971f10b14f15d9bf8e52bfc0e4de49fee263b7c3318ee9febb25a7e84d5125784caffba5d51efb2f)
(br 114
(br 174
(pk 8 23 0x24e98893de6b3791f964cb5bbea7cbcfa8f7527bcc262447a892cbdf5daeacbb0659a385212b709d38a615d1ca3a4c46fb1e5eaf5834fa35e7beff0fb1e467f68d29b64169f451146c49756661d213e13111394b4827d3126ddf2e9851aff9a28ff786599bec428c6124124173ee76ace2d34d971a974c253858727df5477523c2b7f944d09717a64fa1b2889cda43fd299e984ba21e7d664bb2fe679a3b0dfee557a05c1af)
(pk 9 32 0x36d8242af09da32586b4f85a44cc1129f7292d5fbe044b04d0d5a25fd0bfec09dbc4fe8c9668c8db6157e82a812130426449f04d6b1bb2cbb4cc2c329ab53e108b7909198d54b6d0dc11cad4361545943df222b7ef0c10fec8b0806dc2faf142c19f0989f37cac267bcc3378b9beb5a7ffc084484fccc9067c5de6b587435ef88b94bfcaa9790cda54ccf5410a6b69aa11082ddac65e042fc149df16ebe8262d617a1314ba9a9ee56185ddc5cbdbac137e1dcda1d0172f3acdf6219ac796b2988486e71a8585eabd46a847f0e61add444635bef6ac567922712d67c684b5ff87b1e5e23cbe985f6659a19b42de4527619bf6553b5bb3f65d96b230e0ff022ab1514d25f50406d665e8d0aa9ec30aac9f22dd08461eb408d0e19f159809650cdb3e478c5f1df4d57aa28d59a7d8379389b9be5ac62db30d6a1d83221eb564f51f243ae9f8501336e9b187744ccb4561a8895d9930e23052eb95ff47))
(pk 9 32 0x218a4b2ec84ad635adccb82b5b49a77a74130963be1ad36593db56f961b14eb497653e48e838ad6b1574ee7b466fb54cc7a9b21adf7552d61f194eb646e1bfdf9686327ab69dd8add0e591b8f46b9264a5e87b831171fac624691b5a8cd6eaf5e64557f7c519b4ad52a232747833d6ddc1fec8623e6e3107d6b4fb476a9aaf4da7a0f4c46ecbab55e9b5376b0708cf26d4cea8c5579e0914496aae3d644631457eec5cb46976aec187f22b8aeeb6a4f0ae1b68dbd4874f668c6fbe7bd0e4394ea26a9aa609c662d549ef74b504dbfd4b71e8746e354537f9d35d94f14aee3a9367a1db5279d426fa52376ffac79ea0ee32d4aea7515252451911f65df639c3da784c52a6965369ef349d4e8cf7d44440209b7c6b52fac22647c562ef06a3b7d9746de6e7fb37dbaae0bf1d31214c48dc6bead90877993d4e313fec6a372d54eda6ce08c69e6d498f5354e220aff608ad6a09cfe38c7288910a4deb56bcc6fc5e310c47c8b8f472c311acbd57d41de9ceb414d80f6f3a8bd117a9bfdf2e82fc7c103e19b046a9b2ebebabd6211d07e9d16fe7466b353568137ed60922dad0e13ad5cb97c65714ade5753b2eda370920b7d96b438f0271a6e9)))))))
(br 139
(br 154
(br 162
(br 161
(pk 9 28 0xf39205dae28c0b57cc96fc45a66e44c74ab3aa926a769e12ed7a7715f45238cef27b733b495761161259652ca069d95c57123c4044a3df912a1efcab9b547f2981a5c792a9e6a990bc51b5c0652f3249eb30948e57399658b2925e3d6bf4730e9134b4d129bbb0648e0ecd70be6588c7f22bbff299bf298c8aea4a3c4b96e764ec16f206b5fa1e3e5773255f8308e37be649e45f01811f216a3032d9445735792c6e52df0bfc96f2780f748f3535e99e6d48f4b8fe6bb7dfe4f2ee8f6494895150daa28d7e29dc0cd72ac2f80e6587dda9abb3980437a69f192aa0bd1745cc21bb3919a92882fb98c9962330eac2308cbffca76a308bf230be55910b2d717a0e370fa7ca4a300ad547c8f65fbf98c57d48d7a095637066aa5e9f73088f99c5b7f9866891c67c945f6d4309b95f0a36b875be7f5dfa9f9352c0a2d133ed300aef249dfadbe64956732fc075946427f8bb2230767b13b78b39f5553ebde2929a2f2b19346de04ee92f1699a492836ed076898cbb27bc562317cc9151195d133fff9769dbe28b190be230b8575e1fe8cf8ce9f0be7b5d88d5e7f7fa1946d4374b94b9)
(br 105
(pk 7 25 0x533b5fcff72b7bb963f053f26d3099be8d246a574ca01fe2af396aa284a1653593def246603364aa9ef3a899be211b900ea379517f1249c9f06c3f6ee0ff45275d88b1950e95dca52ea6ee3f09936a8cfec6af2bcfaca1f)
(pk 9 26 0x3f978a9849e5728929776a8a3e4ae731239f9770fd3f8e1bbf8009fd046a6fd44f59c78f889442f790b88f194ce7fe9d8173195d3b054f02e12808f8286ebb8d79b0adbdd48f23c7f18029e5b48e01f27e1f9aefe11658275bdf164abd3e6711889e56c14cbe0aa279a7fa624af084bf1df9b82daa059f95653440665984a3fe178debd00eaf3380ccb5d98496ff64e0cc96b82773114edb4178753e27ef486b51163965aa8f25d45ca7f13987e9ff6502f09d31464b76a6c0b8ee6ee6fc099b98416257d638fe2c6d1e33b5953eed1b92d130bd56a55737e1fd34f8283eff2a7fc53ffe22aaff9b0ae482ae6570fade350fdb75455d782f5ff9049fed5333370964824abaf46604e52aa69dacafe6667964557d929b52ade010bea73e967fdad12266d2b28b38eca0d9bb84956074f92fe948f125daaaf515831283b05dd909338fd5e1f8fbeef8143eff3395d3e538e307462cec8572f4ed832fd3e2ae687f149ff891724738b26ad8bba97c8579688cfbe2ac1de2ebc9da58f23e5b59a9bb2898b73b15b953efe5139e38e635e727cae9d8fd66a573c987e9da909b9)))
(br 120
(pk 9 31 0x64b3a6d7d8ee589f5a8cc4ff2253ae6b4d35f7d8cfece911cf4ad1f8f474dfdb0cedb3f1b9c82c7c7d3af65390572a687cdbbe8cd238dbdf4b813061344db04b5dcc097967235ce565358cfe0392e6d39b6c7acebb2561b4ad1d39026b9cc7bfe3928b25ae05ebf5a22db7f937e34dba1d399340bbf149b2a0349c9ae2968438a4a5309f4c4829f9bff6537d04b5c6e7d83b6cce612ac67a383adafe058bbbfab9be6bdbc3739b314537ff948a1e817934d352d29abe591b9df9355611a194dcc5b8b26f5f00e24e27f851b6cc9b527d6725f3b3b1b446c6a3bc92e721faf2687fd77d8147fe49a6b4668ae707be56cebe31cab4acdf2231811fb513ce7b5930254c092e610fc293cf796c062b2bbfc5dc13d7fb44c546566ce9fcf2eb8fc3f120315158c914dc7)
(br 114
(pk 9 27 0x7de52221f91b99d762feaecb3a9a7d419c8b67ea79d17b3ba8b7e5d74d16c851320ec24328ead1282cb63ffb02799f0fc282aa3303ca53bb2499d378f08c96fbffbe397a95b1e9a372920d9d397323c15475947ee772bae9a13bfce688e563df15544e6418fc86ea9f4d75c45ffb6091d7d7e4f4154d5b4fa8268885ca7e65b56356f40b35f16492c239d08ca5c9caaab6c67795f4e6df757655bfe674a6b6b33fcfc0ee7c14aa952cd84db05dca0b35ade95b9698e4bc8a42179f92f479d8b2e8dfe8367f479bfd47e2a6ee47d1c9f7f95bb2370dd1ea3894d08dce38de9f172529b4d38d37da4ee747a28fd8d66611c95ab43d0b6a1ffd74db56315ab459f5cb5ada38aa29fca3855953e135e1d4e62f7dd34deb906c733948a883c6ec94527456d8945efac773a6bc87737a8309dd2dfe7391d79d73f0ab94559fabcdc5aaaacea4483b31ca55e8c458dce52db764462bbe638a2964fefe4a2a68a77e2f2dfaf276c194b993b9685ec7e71d7dfb30ee63bd9be7e29ff7213)
(br 122
(pk 0 0 0x0)
(br 174
(pk 8 25 0x7f1798c7d927341b23513ac1ca75485f4c2f3730801534c9ebb2dbec8f1985131be749716feb9f73a4441eedfc53c66a0bc8ca4454d7e17846fe5b7d92efa4a9b1e4ca0271c7d325dab1fbae9f4d579c91e3ea3faca6291291579ca6ff94c3fc6038adfeeb97ee7f2633ae4513532fcc275f3a12ac98fb21fa3cbd92091dd5efb4f9c84611abec9f21199cf157ace94653112b094dd377ce75317b1a6abc233067fd72d992143fb347da99d75c160940efb75831481cfe7d914b0cefaeafb5360cfd3e318fd127ebc64a6c1f5c67df3ca587f662be63c192d4ca5f6441bf5f2401c2ae32cb7ce4fc96ebcd282119cef9783f1e4fb24235141f1817b33ca5b9d1e22fe13)
(br 112
(pk 4 12 0x83cef57f8331f895f67349b7c461d)
(pk 9 30 0x53052797735db62351d36cebfd5a9a1bd268bf76a63497de9f1fd067af95afbfc57dd2924831f27d4d78c1baa8e6d7dd7bfc3e7f41fb26eaa7e2b826ebb6df53e2b5954c16fb2ac7fbe57e74afad07c893ea62f7d75ed47d8ca7d14fe45306fe13183f59e84afb35aca41d78d1c472f11c9c6026df7d7fe31bb3afb179fc9705111fa1804e2a6c6415ff45c86b60c4448130139cff2584d3eefc78bd8771e3b60eed70efe8b6cfe44e6c603e7a4474228a437f8a92e7f3966f50892d76fa4331cf9c8dc3a4b8cd694451892b4e428c6e5f92e0ca7b04c098a5ffd9ae6dd196a26604c2c6c8bd07caa3c4943bfd1b1a1ef8bbe74833ec720bf66127e6fabb56c94f99ca8fe26f85f2a6f9c84cb5117fb95ce6471a895af87e3e35dbe1364be2167fb7d4669f622865a8053e129b3f1504f180b039d18e6d312dc8e641210f3a452e41a91cc999264814d9799c1a2e0696ecb6c862bdf423a88066e633d2ee1b92846e65237dca049e571911a7fec17c9fa8f91cb5fa7f0bc12951d1b92d4457e472c9b252a185406c6159f24719fb05f6d82fd11f00dfc7312fed8c6da26b949e84c37723becff2611891bfce92e41d7f9)))))))
(br 161
(br 162
(br 119
(pk 7 30 0xa622a8c27d2c949c4ac32aad5984040223369a9f452b806579d90601a7693a95aa5e1b95d99bf861230119dfe3624732095ac2911c16ec43a1276bb15e7dc95ef2dd24746aa7f191fc29ca77d46fcff651fd4d86bb7539b568f8b)
(br 86
(br 180
(pk 9 27 0x20dd60e728ec19919239da7327607146fbf4650669637e26f55399e59239da975e57bb4e79714d492be9a7d734653bf2475f804fe57598296d1da32abc3b3e9e2eaed69745d1b39a6b7e1778980709c2bb4199bf2bb0d4a3f32ebf39b08c351846fa57f50b9d5976585513675349665a76ce17c1847705cb60ecfe030734c5227164195f25cf82bf41d9e2ff55913027124438cade923d374912f84f346f91d783b49d973ef685f2ac96a8cce33a332ee5f9560ccdf94f77af21b52bb4b45c65d4a5e9203a6b2e1732cdc03b50a93da4b60a9da7dda012d93d2d57829cc069d8d68f5dcb2e1b5f04e2aa751944f9d8287ee4cee4be17cafed02ff9f59d6b4c01f6a7c14b734a6647d4f749546cf77172d6f465154ce0b85f3fa365556a321fa5a220e54ebf4fb3b32d976b86e8a57c06c67f7df9bf35ce6558062622624824c7644d84fe30afca5559df9a669f42e44ea308c5f057132d93f2e3b8ab1cc4e17e9eee398dfb4fa44c0b38732365cd72bfd17375a5971ba58611cc8cae75ff6b27c54ae3bfed1fb4851e5c4b670a36fcab2762f8af8198ee039bf5aa9d1ff50aa8ff857edfbf017a93b738991)
(br 166
(pk 6 15 0x2eceea735797e0385f4dfaea733ab3a7c647da69a555e6bfa688afdf3aa58dc8c11951b92ed61ce8abffc76815aeec3f5de5c6fc5ad4fe572edbf096af9aca216a742b3eeb3b)
(pk 9 30 0x76888ab9a0e0eceacb44c3a88e559fd1947355f69df93b17cb56ee419dbd59d6a8773a8250ca30ce7ecb1cd2c7496593cabff1469f6435ca3cb8ce6e2d8070a73094d46cce8361f278ddd25d9230dca3db5e0ec39c1c0712ebd1b33bb2ed2ae262cad7649cd346e55bb2c244cb5677fef9131f8eaee4ec231cdae9a033f3fb49bf3bf674673709c3fed226ab0e8552c1d819b0abcaf6b28dd8519ae9f2780e77e146249d84a268f1dcfe09ce90611aac6ea23085189fb43f19f7cc24781cffd405cf95c836ab4a2d1ed5abdbe2b79b515fa50732d1eb53f8ddd905f611d05189bb0b869a2038883312659da6e898e654461ba5abc4557b6507cea239a5bf20eefc28f2e1d08c673fdf01def8d56b9fdacdf610fd45bffe21bfafc4ee99a5fd368f06f4d2dfe57a6fca8248e8175943ab3528567c649dffe6635cd5af5727625891501cae456b7523c8f4323e2daa2a01c6ece8f9ff6b73003a74fc9f8b08d4eced5ed5298a349d5e8f2ad868b2a1b94c4a596b1fdf008839f535bcefc96ff4ed162b21dafd)))
(br 218
(pk 8 24 0x116799f22ca6837521b0678cc1d9a94a641ab835858166e61759a45d9441ba984d757add1ba4e4f594ae861ab4c45fe6fdd976a689c19b7f3ab53c8f8830a5fa842a4ecae5949f55baf8acaeaa17972324d65dca6535dab7654424456f322ee6dac739d7de4da17d32e6f40ea85b97abba18eaad73b02f91ab6b938162d3fa40ca1bb164aed2d3086b8eca41b8f89e6a5b0d69acc69cbcf9bf533838d7d51aea49453f161a9af420ac4916a023f8d3416070b72f482d364375dd1494d4f8d693a6dba621f5713d8d1b01c2bb2a84c76a3749c65eac3e0a9b2b86bb33199590b96349633c4560a4fda984d3d7c89f4edd4d6c90b3bb45febb292a1796ab93f)
(br 229
(pk 8 30 0x16b1fb56ce87cdd86c677eaf6a81713a2cfe5723dd43ea45944eea54df9d8d3be9d8e99d6fc4c7f1f99fa2ca5725bab10fad67f3eef8062dd90ea760f9db9d186d6ecb243f72af751920d3de5863139a5af2e0f8e7d489923c4d50fabde4568b21b1fcc85d3597370bea11cf06224b2fc4ad4ea613a4b10a30b2c0e7153c0841a77f4bf754db563f1669d79a615554c34ed5c451667749e47cfe015942776423daeb270f2fb46e3537e7f64abca5d96be47f50a398a4c626c99a30fe9902dad112c2f9567f49256a6590722325fa687597ff)
(br 240
(pk 9 25 0xbf02fbe1f192332dda116103bff00da59d295fcc3a10cefa47dfff430910a05ce4449e33970fc3e21b01c4bfe4c245ccdf02e45ffd26d6c3694ec2f9497e9f54632a576a0e6122d5611c1b1b996e9237ed6a17695cce7f190bf643f153f8fe35222dc656be1f192781385c4a9393ce6e4534a39cd088be7dea530a537f955ecd11cb2eed30beddad43f13b87ea2e4f0195c9f13e68376336fa75a126ab9bfaa8bd24dfc4695b27c78b59fa949e8f7c4aeaf4d7966f5d7743fb50ae4e4789987eb239e19be37f55c80cd5d2251ccfcce610bbcffd3ee1cecd2c30937c747c9d8d5060d4ab565172df52a7c2bee66c067dc30fa3d42b2e74d60c80d1e4ab3317f9ca995c3a29b97d236b22561acdbd31119d9f43e7e15a76fe31938272e4d2779d1fb49f5fc09f47ede87ede4d7fb551e1fb5ad45b279cb0d9d3ee9df0fc6a8ab50ff49ffa8b261bfb3b6537a594d3fb0e2e33)
(pk 8 32 0x22d4d8a762be9e322eaaca320ae66b95ca7a463692b95f739948f6133a5ad349cd24cea19a464d33f42532d67d0631188923e69649a93ba74df50ac822177550849895f51338b2e605d067e4fad5feeacbb90558dc37836797d5f13b5a499feb3ac9753e87609f4cc97c39dac52172304e2f90d825f9aab16132cb590c030cc27fda213f6415b588ffca26409c3b27e5cb58e6467bc0526632e92610a0515f8b02e9191f896fe05f3a797d611ae6fc3b9777f9ccbf33ac55644797c2ea207dae27338c84651e92e611cb822861d95dfe118528b932c2a3ffb582fd9e8b81d86aaff2fd4c543a9f33b99c2f92cab60ccb546530f85ed6320fd2ba480b6b0f8113f2e33a1b3b22719ccb050fc8238ce0f8aa9516de8ca9b2e4613b066595706cfa1f61df19ccb3088e6816d756bb))))))
(br 122
(br 109
(pk 9 28 0x20cd5889f6ba6135cdfa3c8333b8661cd3edfc5d8ac4c351c4517aa7c25b33953019188a8addd92bef89edb28a364bfa9fc2962d75d984520729d9874a28329e0d6b39346734d59ad4c2bb5baea7f485e17849d252bb1cc956b6be593f9f863d444e631386d5ea8c83674975ad4d9996535f161e4862e29ad588bb2b5aed4caa09f3451b56222f59addf1392d951fd847970967d88fd6b2a20c727e5d1545444d41fd332ff6c34f96c73356a64965c24087e4412553aeac737637cfed614c8b11fae9f7b7ab58ab67163fce5be0bdacd5bfa9d20d3e59571bf18a6b941b1cd10f5741d9e24bb2e32efbe26ff2eb98e6ecbbb59fe736639b09ae08e2644dc83b25d6fbe326d6dfec87a01c7a4624df09c18bb6a0bd9d732c9ae611f8c77c6a0b9fc8846ff1dd5)
(br 101
(pk 7 21 0x6b3f17d32a4b30874ba7139139f43b8d96215591c8baf3cbe6e31710eb982ad70ccc63f02399b31abd5da4fe539a2ba5c5bd33a9121b09cae736b02e3768c6c9f9893cd722ebcb5b90a928556b9a630222e9a198e6c3fd25725f7c116bb7c434dbed8acc6e720b2ebe21fe93075e57b5)
(pk 9 33 0x5d8126b96747ed2b7ea8c36554f78ac9a5efad58a7aa05764dcbbef2c8d59ab7bef1cac8afbe4d836a38aa6aa6906ea7bc2ecbb57143f17b8b0c8b6625a7f6b2286b9a418fc9ac920c7eb253435ad975de3a60235874d77557abd6eb56036fa825de32b8bd666ae5cc76b02676b2b9bdb35228ea8d6efbd6657c678a0c7daf6a9a8460ec6a728b862c9f95146bcc47e41a8efac32921b3ab5b4928ae099d3456182ed7c5ed25346ca6047ed2d7f57ecc6314183b0e8de3d3c970474e2c02fe2213d67976662b05e55aaf8bed86351b27e2c95d31be225f361f9c9ef65f494da4b2048b8a631647976fd5de98428d66f88946a71636ad0c7deb297478c2a73451a6cbe65c034e8e517f888fbc832eb0e99c8bdccd54b9466bab7d7625389853653fb12ed5d20ab569a6ccebbb3219171e453474e8f9d017a38d79ad5b2edea988babf9aa72af575b)))
(br 146
(pk 9 30 0x62348531e49567b29515d8a486fb3fe8360b8331fe8e3f92ca57eed3ab08f462e675cff19d2e47f75e9475fb5e532d891abd3167501cd27ca6bf4b86fc2863e4a8494d9c8dca404818a4a450b1972380b8644eca61d1e2c8a86010b604a8761500d3fa631f3cb0d17d72996e8bf2d582c86c60319fb25c89ba984ce2fcc8156e524bb984ce5b279c92de26fc89d1c1db5629fa0181464ce252e08c0cc7d732dfe6702c4c9f059a41e2dacd5c5e922c0a05a68b52e93c7b3be757f9d4a7fd8a0e5f9ecdfbef93398454d33669f88947a25be70d42058a18857f3a9e49725d734948f88b3e6eea6a75fefb6be43287ae7f79c6690fa290d9201b9b882b3e310a2a82cfea6a1698b1cc3ea221bbf052acdf985fe39f55d05ed267630fb751dbca9d6223b0cc12e6a40a53fe6bef3be2983992251c00a905032d8ca8fa4fe6911fb10cbca3b3aecd2c275733a9acdf8b2ca97374a3accf125d8311a0c6b2fc14fe2f1ba0eff3d00c2592963affaec789e1aa8e52f96a74df94ebfebb5650519308f412e67f94725cefc7a73faba111f02954d03e1a810192e13f52d83d5)
(br 134
(br 127
(pk 6 24 0x7d7957b7a7d627bd2727f4a956f7d80dbaecaccc71414037d0598f56ad9703fa41f52199f43f62f60564a364462af4d6acac3f8b)
(pk 9 32 0x4362158b792fddaa13f88399f7c467b3fbc9be28c199fcbf34c5867d2b2fd01cf66fb5c63861bf902f10586fee95d18b4d78c91d40e978d176403760062d65df46cae6b80ce62b1ec3f4d3d9bbf502ffa2c0aba01fd886fe1fde5abe907fa5c4ff2bdf6c5167b3f8e76eed309ae7fae996693fc631a1063d74f91d6268b7f9a3ecbc923adc072ebb4d72fcf6c1a84c2f15ddac751be3ec4df52af4db5bcaca3212710afbef15da8d28c42b1bea28cb2456b28fcea62b2a196416699b31fd98c94faae75c3df3f934ff16317122fc9d5ed7631a25d0b88a2d69ac486d65af149297e0cc31d29a6e3650c7e158b61ef80e6fa683335ce2f203bc576a27b2ec1b1d428fcb2dd75c5536ec8d5867168d426b8c71bc9ecfe5d45aef2e15290fc3312a2829d78b7935603bd9f584a262ba697f1cc651639ad8237335d11d833fc46a45cb3bf7dfa88a584517d18fc2fc9349ac28e62ae2648fc333ae1f15a134eff5223c815e62d8d66312f1922bb1badd5f822183e7f028b7541805898b7f5d94facc17515db2f16571922dc54a03bcb9))
(br 158
(pk 8 28 0x13a67072beeca2c14bf649cc83bc4ebf69f0be51b7d203b0ce47a6ba6b04fa2bc567d2fd221f5632ee0a1722a3c4a3d7c4f60a2a2731e663fd334e18040bfd8b09ea6578f710bf5f2263d9a21cfb13aa3d44b29f45b0c073935c7a9ac1c18838dce5bd1905579c5374b04c5272db0df68b23f19653ea4c63ecff5dab49c17e6a99d4435265b74fcebd97d9f5c51e75d1e5629c100c29f62c1f23b50bfa527817a3b5f45a4ede9cc57a69ff214a3dda3d12a247c5dd9a457f22f51c867f5b866eda66139ae8b608aa8d82aca97)
(br 186
(pk 6 23 0x1471aaae2fdf14a5c4c1d9ccab4fbabb4c2037dd2b537f2e6bb0469b53fa68aa7c6eed33be94d1092d71acabb)
(pk 9 31 0xc62935c46023bebfc146ea2736099d3431df63297adfe9b29757e5dcb46617db8119217e3631e634d43623ed69a6b151b56a621d99105a69f62d9fa98b2ba05b34d6181509154d34021566546f81121525d4d9c3f15a854d3718f27902449b6b5092c567c9add058f08c2a8f0fc9aaa7c97be6f160136414150a8fb5fc45b89e6ca239bb80e5e0bed655a26a77ff327ae75e2c1f5217cf82b0be46e08d0fd007eb3a683e0b59b18143e034fa0e1935808ad8c8b1ec54ca5d745ef9fe90fc8b00f905293153636bec3df0fe26cb92f47008445ef286fa376951dfc7f9aa31b74d7fa2b2efb05433fd487f3e7d8660cfaa519aa8e33a58201fbbe3d619f5485f25f76566ed44df1148f43bb06789cdf537fd9737d6bb71551b3fdf4ac73bb1be1704face7f82e0a15b5aeeca69a27d9f51e2c61a6a9ff85f29225458dc96675990daacba8efe2d7a40e7f8b5f653428dc1733a8833eae4317b179bb9ef6e88dfe0a8b0bd161fd346c556f52775c16fa6487ac67c8a882f7925857f8aac1b0c868da95ab1bb7a5d0580bb2fb2d3eb38175f7c40fbcfd65dc9f7549f5727da71a69a4fb1747b5)))))))
(br 119
(br 122
(pk 8 26 0x3946aad68b3fa2954a6b7e5d18fe3f8517a337d2d81006b6c22d9a4a0d8feddc4594d6d14aa659aafe275a77a2988cf782dab72be808b717467f7db4fde1fc6aea128fd1894e2c36930c6c12d203368fec2a6fa5b2b16e68fe8b32fb6d356b35c24fb5e45ef94f06154897457275a67ce53fa6886fa5774973bb4cfa4fe61bd72bb9646042f627f60df1836020bb2519526bb35db614836e5fa26c2a91bdd3163fe1a3c7f570479d3d15caa45c6c1cbe56c34668d8ffca46e771a4d31ef6ef47)
(br 162
(pk 8 29 0x26972c72d19b75f4cba9aab0cace6f3328a4313f5e8d96ca16aa4dab3de7f319b24f3a61d2493e87a47ffbc499f67dfdbd554019fdf7e7bcc4c9cc5e8d8d66d34cd5729248655286d60219dc19ad6379f508fe6daf1ff0c7ff26756b8a93a9535aa17abb0aca50b3adf39b75f7b7a2a95d6b21f29362e9bf26bfa4d8b1c45b612c3755ac2873b8ac6aa74ae9b05bd606292ee572af0d92736f44ad6fbc5e9f154874c09c48d296c91babcc565057f1e646d3374905c1db95be52af10a7ccee639712c13b149df55edf10c4c7f7bc21ea694304e5504e7497cda02e430e96763c72b2e72fe9b5951e131669395653283)
(pk 8 27 0x2d7a4051139f457382aaa6fd1d42a6c4d7e3c4fe9c960e7497c37ae502e7ceb3a6865f05df1237b1e8337c832d71fe67d8496b8fc3126673775afedbaa8d5e65f1ab2ec35d88424df5553e6d20d82ea4593e0aaabceddc8139d594961595572bce4925bf497d82e94dbe27bc56e57991abd64beb754e8d4b27d677ae4d9c9bf1ac166752bcdaa5964be2e52bcd0eb04ddc53eba0cda648b73a8ef2e54f8c82954d1d1d4c860212b7fa61796a93f167dfbde66d4d5ac7ac1393ea7f3a8d8aab2b9415fc19da60a210ea2b9d8e571591a3c0a96556199dda5d70c73afa6b9bf64b6c29e74ae6efa48dca7bdf14f92cda731eb04c96bb291)))
(br 112
(br 146
(br 162
(pk 8 36 0x3e2094b00c36e380e35bc25eab45264d0336536b59746e514b1cf7c2fd20a1ccbd7e271b5a6829e6935349cff58516537f13fef28d082f30ade2b594fe0aa089d131aa18059cdf09db04e2b0163bec650864526c162776506cba93a2d2a52900f6cc2c34f13d5528851586fd3d8f7cb5d946a674be639108b7dce0a29894b6598e8a1b4d2c744c243259ed3d262239d08f6d91af39742a73a945df2876c647cde94e8b7c44ce0bcc2270653ffd32e760178db4eca32fd0521b4a851319594966eec7ff)
(br 124
(pk 4 11 0x2dbecca8e350f96c554d0597e4b64a9)
(br 114
(pk 5 16 0x14dfe2cda40b68adba8cf9d4c46418868ef88b7bef5b6eaef18b6ba090ab739ecac1)
(br 160
(pk 2 1 0xab11)
(br 176
(pk 6 27 0x26e8caaade27d9a82659856e938c87c1514563518c42a6fbc154a28d74718f1cc2bb5b92f9c6bed1e3b28e63d2f00addf621ff18ea5b5329fc6d4331c8b7cbf)
(br 204
(pk 8 27 0x63803cf6f0568c326ba4552fcda63bee3a8bfdb776211111a688693099e92d8d41aebfbe172e28b7a7d313fef1bfa6d609338cd20b99452c70df268e31d3d477c45e8a43157ce6396bd3be5f98edab731dd42e51ca7cfd739cdc434b0503663bf8df96e266ae59bb8aa63a95da898c97fa9a5c40cb4ee6faee63afc7a6d1ed2c1332843a76621b386ec7a3926fe7563978238ee60629115acda3d7aa92f8dd92ae59fcc2675b94910a297e4b6f9500e2f2fc064bedf2920a7f33d953b)
(pk 9 31 0xb7833ea138492fc6a0aa38884637ec90674c91c216d6d90c247ea04b30ca674ca0e67b8c4e1e88cda9d90df60cb471b7fca644245ad23ef944bb9b5da1de4cfabf1c5f696750a38b7cdb6e6f90cdaa2f592d860ab282d92b71b9e58f4e22a9aa91f7a9acea22ff2f00e75d22a3d36b06a0809a6270cd5746355b8ca4c567bf1adf4dce77701b1592cd9018d4e26146505195b97ea463398773dea68e1bb5f4766737bcfbe75a744f3099ce2122f11adc15a32ffeca398413ce5fb7c8363eef42fa4e66313f49471195a26b716caa179efc2926ddc0ac8ec1bc4ded3a33e49027d01731892ed754fd2017304ef8d7ae0bb03ce0311a4d3c1b9ec46d7d45da8369e9375d29381736692f39d477131e1b7c14647c4b691194705cbfa2291211b08277ca3b6a27f780406351e984da73994033478dce61369ce54c7f797e19354ca679a01aec7338b4d134d991ddb9b7fcc668ffc88461f52b334d1544cdab7117f92dd4c23d7fc7)))))))
(br 162
(pk 9 33 0x529d48cc7527ce1ac084654d2c534a24a93acc2528e945754d1520d669e6fa593f1b6dd49633bad177989ff121824a5f2371943f673ec9cfe52481085be1d2fcf795d3652c3259a89f26319f9520d82ff7acc24cfe90da94ce93d28ac3598e58a8c8d527111cc038df1cf2db611c9803a4e65e6fc500ab8df2f55888d29e3a7e27a5896fe3e0afa7a32806c4e4b339fcbc23f31a982388accf3b78273efde65f6662251b7b5f49a8235e746e9876ba99cff492c929b15406554bc2f531a955154b9665f7de99486b78e5b2e5613c2fa6277525f2921997d6f046aaf99ed6cd2f89d47c28c6023515d32d9fcf60a1f9a12f48d4937fa10aa997de435bd42529315a6b2c483e5289e128cd4aae434513b82cfe9b2da4fa4da251545427fdc6639a1ae84062b32c1565de83a5582e93016ea4e4b1ba6c35818958657455982996554ff3b7f81bad9f83346cff2b6f44d81a999caec65e9a03a13363648173fd2ff2f369564b7c5410595d868cc070bf7a9e0bcfcba5592d3566178fd5d868ccda3e1fbf949fe7f0494f2925951bf8d5ea9d1aa366110a2acdf47e7f2bcec1ff56fd96d63ef998456ff058b)
(br 158
(pk 8 35 0x1095c26a66715b6ce6d18fd358c4addbac1218087f620631c276f024266415652783709957d5448b09516d1bed6e19b7843472bb1278fc317f1afb1eb8c7f06e426727add6f752b9cc4bccdfa4d4907f0ccbf4934ff9222cbcfe8646458332ac867375c181984bcc7a7160ce60f48ce289a11f1dd40e27b4a908d8eda2790da3697b0c76dc6f339886b768d35b63597ea15332c48bc3d63f51b83331b1cc7ea5fbcf49a5fc3da3f5c9b6a0172ba7bae89874866dd1cfba3c61ea4d8e023bd6a503a7b06c21eb9afa191495a34d6db248c1ce438d667a521d7980d3486ebb6df5b5925a4d934b1874c78efe6331b169b51ec13a43318e1d39948fe19e9371f7a8b98d48c47f8eccc1542c321b04ffd47cc631b10998753cb60b3b)
(br 102
(pk 8 30 0x57c737b0ce5ebb83919856e0ca04c5e9ccba038838f8ab13f40676f6ee39070bd412272fc31c2c1980cf7a6c17a9e584cc4ee4304e3c181fea44c73a8fb108d6e615d99c42fb6b324158e3a1243dd1d8dfc2f04d478b39c16d4026899ff538a8be2de92cc517fe3ae75ce7d4ab4990cfcce7b09c14bf7dfb7a4b310e8dd6b521973d9f8d7c8cc2fa7b72fbfc2f4f25a994b7ac7ea6775c27398a66937c424949df4d)
(pk 9 28 0x3cce709895ac3dc7d54705594731c416696b04d8c9b3b5bd470522d9567160581c5a2e6355adceb92b54d90d44fcd7d35ce32437df8297f512fe202897df95d67bd059ed4e97e266534d6d0f45edd2bacc1d8289221ad632fec408c138b0527ba917be1bfd6eadca49ec4926a3bf8f5bf8fdbb8322c7735f6dc71176b5d0e85e28e243a6d7f27a77f6632d6b298fcf16b70e8fd48c8e05f31cf631c8c2f54a1334667bce7f3a9d54b238550dbcf1a295cfc96639bbe2435ac7cc73d8166a9d2e8d4c76d24dfc2336826ff5ab6c4289d1c51f1d2c7fec8a3acab561b1e3e49f474c752594ff16fb5090d6b251c48b0334d1930add887c1eb149aed6efe5309a38a619bef4f298ee398ffd6adf04e1246aa67b5b90deb7da922ed6f8e08fe4d8643e9b1173e39affdede8e62582f31feca0b5af195d862784a84c8ec92676be5546a2b04d66997ed35475321be3d7)))))
(br 105
(br 137
(pk 8 36 0x3f3494d8f4966b9744a7b0eb04c5ce1397efb152cb1d261a4851f1c47ce24124260cfdfd924039f34ed8894e69a4c7eb874552cb047aaf3598f998feaedf3a9cabdcc7f7c44ffb0ebab0db4c929a28eff8e3fe9116dea8f7baef209d24daf61be38c5715cc55e8994b9de5c95e57a693027127bc734af23532fa924fc3f9f0e66cda731ad492b24d1d63508a81263353638573333352b912e4c933961d04227034f93e8ccbfed39d97dfc9fe5274a62b13ae71fc48fe579aa8c4d2a9e093f269ff043de555f006fea66e14e913ea3723fb9db6a7f64d2bb6e7d06109b4a4e62a3578e53d775388dc93e93af5e09db764ebb6ddb4a3c90b91ff9ce79f15c57a531da5fcaff89a4d4af77cf2d931cfbacde47)
(br 102
(br 162
(pk 9 24 0x433ebb5082752296f95cf110b39ef1f6d8af8e9d75f0188a989fe77739238832b7fa847e1d0595f9a52bd9e6467f428dce5f4d273def27e9f529466c539a9b030fc3f9be8b86ea619e9a7d769b4b3ad13555f1c01d3797b17e1453fafe79258474e4c049a53f01a69fce589f3589726f342243f0aa9f85c44e6ff04bfe5c7cb3f0492be6d33776aa853e7bde4a7264fa925360d8277b2bd97c5fa98572a2679ff95d3c4de5c067f295bd3efa0b3d95f084f652cba682f9c1380cf657dceb7ebea50869b55b622c45aa8fe6937e4f689b9473bcdcb85e4f49dbaae4da106b345e7bcf6149b057c4f8e5cdddcadd2b8c5bf5794aac4b73bf8f39a57cfffe08e32abd76fa27bd99d44ffd40915bfe9937956f28e5e3330d45345ef27bd36e5546a53effa8f8a1e74db2f3ee4534da2bb4738e24ceaf04d1112e8270529df02dbd3e1f00b83a33216ea2adec5ff9d)
(pk 9 26 0x531133def134915a4e68dfcce99d33bd7793f97e2bf926b94791cc4461d3492133b8d76016dece9e24f3493de2b49cf3d7d8cd75df3b8feaf75f2495e52c7637239fd9d258ab44c0c1a81fb265ce68817243b34a3edb9c09ea00e9abd062972733c442559ae1d25b6d6aa2bf23ba896aceb925cbd729435a4a0e8ee475b92c270b9cad54ae216be3d9cc57bd92b0ce2391dddf187441818e62105eaf9ce77c92e51f7d8ae09a3bf85bf9dc7df67f4db94f783e212593c692939ef72afe7c2f75c169b2bade677907ef6675163a6127f6494fa4fa3fa313a96feb9f83f7b019dbfa97e608e253de21466e51f017a9ecdfb6cce5f87f3a508f63e6b3aeba72382babfa7cea3a79572245054d04f50cf5f8e39311f1cbaf5c31c8d8351cbb9482ef9665bec91cce224b12af9d70b391dfea551c9e4caaefb530ee32bd2bbec161f82caefbc77b26c4de388b91c9b8ac4136ef8b1935bf2274a5bc1c8a162bfd731d2ca57b07d9df79ddf))
(pk 9 28 0xbbb5d8e5f9c8747323757497d3d87fe44496259757a7c1fc6617a58a7260657f64692cb82b24a266d6ac11e3b93119fa824d71d2a39f7f29dbc033c5f5b622cbf284a7212e774f8893ca93714759b4263533c854bd8ee7776576931a8bf120972749df37ea39a6adbca7ce31db111fe7d65ce8555e35b1b7ce6b78e79dff3fd8c1332749a54152610e31cf6d364e84a7a1cc9d5d09d6fdd712dfc02f94d87c8e384eff9a3b731a6a7c963537ec75949e7fc1ce83d50b560a63ff51f3a12274cec1eafbb98e57fa19dc9d79048abfade9f16efea0956577c4d5d709dcbbeb90b22113c94195ab315b9505dcedb145e6c154f7c08c6626aa38cca9b2b77f4fadeb284ee5c6adf7945129783fe367592ff626acff8e9f18ea53cdf35751d4420a2f6ac896f0302a907f94d1f5db6b765d3e9af308d0bb3e4e70ab10fa7c25666773c8e1439d1efab1c6b6ad4c8a7ccecd15713cc7bea04cd03291198a360f3a547f9f00e266acbd07860571db79dfb)))
(br 84
(br 196
(pk 9 25 0xa62a7d82f62c8bc3093fcfcc244c31f4d0fc8b0953ea9a1f01f908bc13f2e80d86a387ed4ce8487c15346758e1fc401cebfc063735c3ab379090f824ffe80ab9d22043e37d50a5667ea6f351c9eb7157d095ad42ce875aafb33bff8cfa831470b5a85277396f0d9d63fef21316b31f93c3e5afac51a7c8b41b94d8b5093d153688ed52c8d5e5f618c5a5a2f5afaccea41934b7cfa959893d6f627fd6eae5c64f8f879527ec6a7ba22c2d8dba4f7387c06d51f9788b2315744966472eb549e035987fe204b958b5f63a5aa38e62b754d664f790fe184c191e9944973e53b58b6e8b3fea14dacc144a0520fed9d5ac3f5e09a4a2f0964854fadd6675098e6ea2a4526c4af1d3ecfb0a8327d5eb30182edb6ac5ff43ef9f6ad36c441be967ec96318b164f8abedca5b5bcfc9f27dac628ab36ada8b54d3ec296c150a5eb33ef3a4dcbb116d3e0bd0a05fc42a898b0156c55f49e52e53fecd9d4dd5136b5855a826b37d2d67d9d8a4df372314db940b15afad58e8f3b)
(br 203
(pk 8 25 0x4f9ba535f5428adbceb1b54544d2f8b377ff5ac6e733ec2ab0df6d2db0a2cdb89e5e6768efa676ccaf3b1f5c8558917a5367cb58d1f28af53aae93eceb2bea8bfdb64b2218913cb146f31ab6d4535fe08d0da7c75532cbb9ed076d88bececa4fc7dd2af1d2cc0bf3ac489c8d6b757a945535e63e1fa2c440308b4befe576a6acb9d088fb1a971c27cffe974459d15459cf2380a65a8eb72bb6e76c752bcd4de45e8315f348a548bd547537285e3563b74fdaa531cae45e9490d8605ad55ebf8906e476dc58f2af2bf6391ebc83767185e21cd2bb6e762213)
(pk 8 29 0x13e7239cdabaabec1258f968b90d8253e44b5fb2d59609a39472b2dabdaa4fcec434ecaa11ce9062773e2b51d15cea12d7a56b160ff04ab4ed9d57a2b081fb569019065b6394a76a172bef0c9d9c87ca98272d212b5bed307c733e2b6e2a31f795332d9253e5b15b0e696b63d9411e0983d496b7a8eed3127d14aea6ed3152996c13bf5b92d4511c9bd6bc3f5d22fc9d47c2104247d49a8321b2b9423f0ccc760afcc15de4714f1daed51d4fcc5479d89f1bc593f3b1b254a7af92ca645b157cd23b7d5927c27c95e9dee9ab1fb550c9fb7167a47e3e1894611dbbd8c56ea40b1f989ef1cc73129c108c42b7add824b4f9487fab91f5a3c72213)))
(br 77
(br 189
(pk 9 32 0xfd49c90d8eaf172d87be2f7c67c836753b091ca062cdf617d1189d2d6b65beabec7499f2a5bd948b224fe959810ad6dd273e61dacce910120d9187e4e9f2ecafafbc5ae7dceec8dc7a50e0abd66eba761fabed437754ef480b0865daf54275a47aeab3ecbc5a76b56a9ca9ad89b9f150baa89b78fa22e763b5a4a4eec954045566a6a5524a4d06dbd097288da5fcc79a7642259d3738f6de11b55d9e5e24f84e09cefe1eed95ec19a051c4e0d97e75d551aa9e2fae7764dead535b6898bf13bd925f345c86dd256e0b888493fa664213a392eec4d76ac7a6f6ec3d39ec842a475c1db63be8e647b44f9f2fa4908f975fd176ad6e6adaaccfbd922c52af59bb265a0e6ddf5926954c16b8cee4b3d1aadb8e1eafcb7bb1107e8bf96608e3f816bef21c88bfb9dd8de4077a6f7ae8a32d6fd90fe171f9cd8205f9de6806ccfa54489c267901739836e8bef47dfa2d66436a561b4bfba499683625b641b09cebb2cb8fe4659a90479d2588a962597df2333f33a7fc10bed42acba6b9ce92ced413eb8466fced8e02c32ac9de93f826c11f8db09a0d13a747)
(br 137
(pk 8 22 0x638f2fec71222ff6a88b8e7650b7ac77fbeb0652e4c69e13fcee81727b698ef2c70ba85f66b9ca0d6e0bfaa9f6dbfca4310bcec56bc6dc11fc0662d5399b4733b294f9b8e4a3e3b564f50996ed44cdaa66b8fff582db117fa69cd2c7dc73994b0d4d5ef5cc6639aeba998dfc963739ea64fddde58ab3db6451986dadd1ccec831fa0e8cc79c3622de765e1ba91e2a11ffac51f1cc7d5317fbf9aa73117f868bb1f8970d8dea8e242f8c317da0dfec76a949cc20c2f3baf1772939c131ce4e776d80ad4fc72cfd304d1ca7349babd78b)
(pk 8 33 0x3c9858e028a8c6682c06b5b568aa63cc5bfff8c40e177ff1dafe1862ff754d8b6598615b7e308bc33097e9b05638d251943bfeecadefafbc7f9f2a845e5e6a26b30565d55cee349537daca97c0a9e45db8fe6f454a62e8e7f9f96b791fea84abc833549acbadec5d96be7fa782ea398526bb59be89e2472fec9197136e3f818f8f5c1949348a541749a8eb7b25f56ee57daccfe4a7551f6c12d726ae8129e3a4d419378cd51ccd545bff7a27b7bf791ddbc8cb1aa8aa46476da797fe90b9dd51a4e6126c4cfb22e9a9627dc925a4d7628ec5f583369492d5e5ddb26e359993d95bbae74546e5f47f6b16e61620bba9559f9d98c0a4f9fa8fd4966d7d12983c75b9d7af316aa6936767656e254d63be96f3b5db9b5)))
(br 137
(pk 9 33 0x1d4a252217535db6633413a7eeafa8afb75c025542243f793680e623720d8efe3987edb96256f75c5754382385c49775084e89a89b5aa6b974ebbfd9167b4eb98fbe3710825ccd74ecbad5524bef3175d198ee72ac466d5320de68e2df1c3b39df7b6e5b56a5172daaa39e4a6aa6b04bbf3da76f259172c2ad35a89ca4121390897f78abdf20c28db4299fb9daad589c86c8cdf1ef64a3f528fb72d6c1cbe7a4929597c55d704a12a9813689cf5537167ca49213a26675fb2096ee01fbd167cdb965582e418dd471eadc3b1640417367b4e70fe7d3b2bb545b7f75c372a4fc9c9fa2d5bb5afa97e865f028da925bad7d4a2aa8f13054bc05ced22561a95272ba7639fc9f98e3feb9d7d54fdbdc8c5d469ea1fe39cefe5751c8c9aa4b7be2fbdab6965f2c80d872375aab7ad3cf51bae3f81b54e472a698d8daebb9c4312b55d88b6cfbb9098eba6b8db6d4198fd45e392740375ddf934d63abf89dc618e36e9747e79c731dfdd791c084ad25232fe38feb21f8949d0fcd6076212a2cc59f1f)
(br 121
(pk 8 30 0x25c8f58ff5ba0977e2f63293687efe7e6e05eb03b13352965ba63a58fe434184b140336c30ffc941f89e6d549f01d23fef4f8b0cbc7fc64e87fd2352593e2f1aade52e76393f8c9dce83f1edca84d712db368fec4026e05f7ad59cfcaa59a09e47095a40cc67dd2a38f4dbd463a5bf59d509b4e5c8e3920d4bc844fcb22af5d6e45189ce7fd5ba73b69eb27536394ff465bf0c3f939cb34a8e3669571c91b1b89d0bd3f391e287e30d8dd17473e75c4e979371896f3f64274f6c6b2369eda83f112e9b5340806d4024eadcae93a2ea801274fe0375f9de5eb452ba366ae7c8bc8ea395)
(pk 8 26 0x27516013f49d8e67795aa9315e693b3d5293ba6724651201112326e1bae276538b02eaf8888afc8e01b5bb2274e47c327f3bbe1fc8b2cce9ff9c23675d16dbdf509be70dbc810999b2c39f456a9fc56dcd1d2493fa40153eba4ee71eb2e8cd768ad54ed16ecda94c4e88d940be9ced4a93a6d86c65af4bc8835745308df34646d665ad85b6176446c337727549253e7737bce45ce839eba763fd19966173da88bb5bae65ad47f3e01a7ce74f9fa4e2ae770161a925d75b89b799d33a7f5b0eb8bf9544277db920d26899aedb7692ee5b0d8e7f01a66749373beeca92454a625cef47))))))))))
(br 137
(br 154
(br 166
(br 174
(pk 8 17 0xca4e9f7250eff338bc4b524f990b42d130f3f48cc189d790f1275499e9c671697e873f5782f9c47a06f91da7b37f4e4e94e2d7f97eaf1dcfb3efca687d134fb994e2ce9cfc68ba262328b8167a13aa4abc2752c03924fb9a3e89f715eb12b77c83b9bf4e252f22bd85f3285f1e17f5c0b4d5789d7ad1edd179a85f693a2549bfcce0d75cf3444eeaf7f0ce4639d17d02e9fa482d17a920bdcd480d3385acd1e2545916f6e21cca49d2881ca572f8e6a494e7a53cd1480f1379807ff08fe846ce73c39f95)
(pk 8 30 0x7913a577238f2306e63544cfe4e95de6f136abe6842967fd98de9d2701cce9322d2751c64e6018a4d2f478df8329eb1462f17ecf920c97f4b275a333a3cdc4fa581cc93d4764d4da492256d3257e374680ea08953e4e8ca84277aec1a3c96e617b89661ec5aee09dcbd175e13bee9527c4e8ff5e860949d4f91b35450ad98ca3ce2ae0d62bcf2389aa71cc09b541194f93a673f1e2258566a4caeb50c83b9f0274b9693a2f1e27a239d8bba11c86e52ba768f59b06558fd1b2be2fee88d5a584588cbf77e2f28ba77921931696ab22d77728fcaeff0ee79afa709d09d4b768ddf65251dac95f27df3955eff0ee39a825703fd117e5f6af13a8da4e231b99d2616bd8570de6a856a8f194ec1a1f13a96ff49a9))
(br 121
(br 162
(pk 7 24 0xedf2a615736302ea50e524bf326bc5faac273bf24c84a76d0af64a1db2199c9a3fab94ebb7adbaec9e38d6601eba84a5a68d1cc4b14579f06f7686399fd2c3749e394a591ccbfc731c57294e7dad25329fd11113444ce17d4a4b14a9e3a290e9c3f7f1a917b2c96b83fc77911956eba2abd0e6d764afbe0af44465e5d9f88a87a86df375118858cbb9ae73111d)
(pk 9 27 0x68fae3799061d1ba914e6bae9f3fa29cc46ea8fdb38cdf28d0ac51ed14fb9c8b6a9305f75db1fe4e4509cfec1ae1b118f5b696631dcc9d331168425573f8a7c9c8e249b296a6bd6795f90c525fe6119924b29f5d321ceb350651c2ff2451ddccf2c183486f5875d45e3753ebd78a4635345e2347e453b62bfd5c8e444b579c5c8e251bb46a77b0f7e471c96b9e53e6b9f9eb068a30eb6d4be4aefbf0654b2acd7753695e5e25f23949391d4a3b2bdecaf8397714e6ffcb6dd50e8db91c6b24722019b8ff7c9a53a9aed261bb388a89facc3f7f06744dcf342711aec45ba255bd0e9ff28dc90fe2846037ca6a28fd477aad382fc9a23fdd803d7e4c3f524a7671143951fc03f2526a33a1cbbf53d7d70fe3c15522f4506b0ee55d77c6eaaa4fcdf0b61c3f32549e8073da1d9267418b36f8d6032a7f1164cd2dd7791a9d4eaa49a0d3e7959bcce29aa6a55054fac4b4ac7e3c7))
(br 116
(br 186
(pk 7 18 0x3c7a7a3fac8b1d36976866386b7c5f8c8b1b4acd28f0e31b1c774d43f986478b371cc5dd10d3693a1feecbba6fc4c65dfd9fc64b559bedf4bc3343927c516a16e95cf3f67fa63cfd63bbaa4d8edfc65594bf13ed0c64c7a69a3713a574b05547e2df1438fcc217f364f3eb7d0add8dd1b75e47)
(pk 9 34 0x3e3be6d399563cc9d4b7d16a03be6d51c454fc9db765f9e4f463e4b1b1fcb6dab72a89567360d9251e7f2ba59496668d96506d3e0caec8dfec0d1e8328dcdf2f3fb91cbb9493da36a0bbf36c7419ce5fc7a737d1bc936dcca64e80719e58e9be631e48e84ec994fd90974f478b0de3b37c4e95cda09d636e9bbd392c843a05f275cc9f37723c1c210f26f8e4b2b805b78d764fc99ffe6a397f4e63c6529210f4909fc94b723bbf764fb1d0381f9ff1de6213bf1e97efb4e6389d2213bd925b91cc7fb64966663c6c1fe389ff4fe6588a695cab368f4ce51c7b4496f984e9094eefd5cb4fbb2df2938c3a54591a91b2a37058f5c8eccc3afb6b88b51d7743becdaa1798a8d5e1b60d08e7960390fa8962ed832a3f3fbef729493067a5fa69bf4f1cab07f8e572acdca66372fdc5845c8e232ac7a1dccb44dd91b80ebb5177e06fbeff01c3be490809aa95df3f8f41a8fc91d1e52c3b4712c4fc70ec6cda7f834aea6a3a3b47be23710875ccfa4b2838e6d298e9f155917f7a8e63d152804a80fd49b3fa2c97d346486032ba99df8dde4a73e1d1094951ca70e677c5c8f072d58e53e50bea3875454a8ec0706ac82a7a57476798392fbe2559ccefcda2143c9945afa3))
(br 167
(pk 6 16 0x3cd3524b339922716b4f1dda6d18f6b4f35f4f36f08794f21714e6d9a5229c5a89087e03b55bdca78becf8af9775093ae47)
(br 111
(pk 9 29 0x32cbc7e7f3ef252741a42c925701c96a2736be1dc610a47753c9e9afb885a10714f37f4efe26701dc74c01d3364e7e41ae471290c0bf527cdca5ab738ca7616e48c1a8abe985ae733c598c7f4f93e7e9d8ce069c63a60719738a45aec95de209d63a6f2579b2bca71c3c77d4407d1927bb1e7444e8f00e01857c4effb91c6ef13075e6d084f1a22fd2cfbd49246691dcca2af259dfb5f369c6361fbc9c5af4e2fdfe6d33a36af3d2bfa89e3f19e2d5ea6022d15f4403909901a961dcf144dd4cfa3007af13a3f4fb46924808e789ed0732c3bb7d928b1398cce27c4f1c8ca2fc1ad19b43a89ffba92c27338f4d7639580362713fceeca83cbf5e02c7a26d3cf99489d73a7c7edf09d17768cce0dc73698ed705f8ebce6e470ffcc274ce6d47b5fa2457fa72bfa952198d4aaedbed037cacda4e9c8f3f4e05af8f2052d27c9d52e33ef1f9ae2f2471ba2e98a5f26a4b7a98e82247d5865ff28a2d4784ea36761d05af254ed3ef57cf818a7459fc6caf2a80d63fbd6caf2947a2c554ec544e9ae036ad922b138ea7a5bbbb5)
(pk 9 26 0xae01da8f38d6594e5920c6eea737d0ef4c6779e38947d8952c06fd09d26f3278ce6f8e73c6dc8e0d52e844b572894cdcc696a114f43c8e7d250e34f6a25f3c52a1532df6c7938542b8cc94c03fd6f404cb873ed16575a8c86e97b610f238de89aeeadb2fcc7eb2ee8b07727425d35917996df18cbbf93689419583179648d8b498b49f4331c6cf2a28b01454fb462f939261a5131c9e38e47a2ff6f927158e570b86fd8e55bb344c70b9974711de3792bbe22164956c92db68fe888e03ef5837905cd773b1c21f321acccec913a93084f78af66ec5737c559632d423f2748d9ca23c93249d3cf193fc8e965309d2af349be9650720cf6f10978c5e995d97d31ef819ce79e372a360cadb2ee3f107267bfb289e9b6da1551eec275ae45158f42b4f89d72bcd2dd242189aeffc2743fed0afd46c37f37da8e05d54dd4a8dba4a288c4ee491abb327947af313aa78ca3b386ea3a354f9f1ca73ba77f))))))
(br 112
(br 174
(pk 9 35 0xfc3ee720d99a9befe527a4ec3dd2365e032ccb320e94e52a824a5396419ef9c5bbde6607edf6a179bf79bb5f748248a9e306d2af33c42737e5fad54ce2376083341949de80f82f4daa98e7ae34fd1e99c3b9b4962b3149d36c32d82fa32d43f8d1339eec440611125db4612e6ccc726b2d4fa250673a9eff51ce69272f57a1dddaea16b744576b57d49b0615735b8abce554b6b7b954108dade5efbce9e25283865bd36986eb57b006c2c0b126a7398b9749ce9b8d0eb38b2cce5d2a397eaf5ce2520ce778bfb0882e0cdbeb301974f6ea356972a9ad534c63e3a1512da5e5090187f1af9611329396c93d26f43b0895423999f6bf29edca5f33968e1d04aed328dcdf834bf066ff7685ee56ef30b4443da76666d0fc7dbfce6fd316fe71271bed24562fecce7f962a94753ad96e35a641c7412462c33efbb4b61f0ecd0447c3fdf5334b94d0ef57f)
(pk 9 29 0x2682f5d8919735a343a99188976550ee29cd1d26f6bead5ca27918ec582e3594bce68d9158d6534d2d3d85e6eb35049ae27f28fbe359d82b16df9743aaecbf19f86e8a3e09fb2de0f891a4acd277db7a9a439a8754cffa49db047eda251167b4e22e48468a32e2c8bbb05dd41afe090cc62a53b36810b88478cabfc2bd95d8cbfb653b52b98d0ca6066bf4a45f994c7413a6684f8a435b9b2dd72acca46e1d066d333c592573ae91f1d241ffac47f930eae91618b04f425fe0dc60ca935b96fa47efb7b41927690acd1564b3106e4654b61a3b2a5b09c555a9ee682dea258349e8dacc7712d4f6e64f2c58d91fe681c4b459a636256f4e6570666d3d9c6de179f9a7ec09e11c58b192b367639c5f14d2fe6d49c7c29e9068f4dbf54e3f954ed74093ccbe2deb01d665726e972a847efb6ea9722ecba9a7f498343a4bd3d7))
(br 105
(br 145
(pk 7 28 0x3f17e9384e83baabd06d823d2ad136669311a898975fc36a59888c7e88e716194b1b490873a589692e8f4ae2ac92734568feaec49b1dfe89aeebc1b9093f0506084c769a3bd44d0e6ef4c13ae874832c9e27b6488dfe8999df5beea0b9966eebb097f6373ba2b5f9d812ffb6396da9f6473d7)
(br 115
(pk 8 30 0x4562273685aea31c34d95c835313a391d3e2b2789ca2da5127719e2090d2fcc68b8e27f90e33b0972338add92feec5753559afb1cfd0f19a836c64b2472eaec7a53a2fafe3ff2816bf84b91e9443976768aa50267657b6816a67f6f95c6b625fcd26927a237ec37f4fb823b91c94b57e98f943df225a2b1fd996277149b8d6e6bbfdca635d4184b49c6e55a47524997dd25519b56eff72a8dd8ff8245258b451277ae1c65a3fa683b6e93f1b95f663a143bafc8e426f47f9aa6359cdf635f91d8ca4cb5db05d76fbc85fd1c70e66b56e575c7fde93a0f48694a706ddcb20fb409c4885d7129cc13aa522fcffc8ec113a44f2274e66f54e762f456084283306ec57cfa850ed7d4d742771dd793)
(pk 8 28 0xc65713a1d3331ca72e3de99d66df63fd298f6434afe29bf978e54def01e90bfd273c5bbb7df657fb13127e5f27901f39968a75bb0b4c7723b489d22110b704f3d9276274722368ebdca6c46c36665b1e95fa909b4c4b22925499dbc87ee25f84ee3d13f874830b6695ea11fb91dafacd8f3e31a6a763d2bfcd310782e47db090f4baa6c6db608fcaf5341bb2d7dce121ad28e5aad3e4c1259b5962f04dd9afa9628d24ef5cd19f613a7d4c2e2e5997dcabb29c793)))
(br 84
(br 196
(pk 9 26 0x19a1b19b90fd65b59a7cab5bf5539e5b04ba6e975c98eb22939357d8e75414cf1b1c6ed57d97835e417a2b358eeac36c93ea76f18e08a564e7430771a6c1ae6e490fd8f0e39fb0feec59dd07794212196b37c9168e39ca2727b27827eb3e28cf93cbcea7e365564dbb4d90fe41a548bba431316633163b698c25c5cf834d779a11641a45cd61b0423531fe32193fa30fe348b27cfed4faba3c4072eb901827ec3f457df931f28e68ea141843c5b23b74f5935162c2d68df693510f5b23c5d32a4da5107ca8d12d0c9a398b72da80d470be848db3189ca6f92e87ebc26e66b517b18330fcd603012becca9d4744d6c93f0caf7771cd7a4fa0c0867c5eff18f549949b4a80aecd76e8748a830b1656c72d5888ffec9f2dbed668625f2a8f3b)
(br 163
(pk 0 0 0x0)
(br 203
(pk 8 25 0x63b17278adcba2e936bd6e42ec8e55e2ac68ae525b1ffc27391c21532ba59e2c7219c8ebac63fa210da88be98272a5115216eb97a94e9b3b3aed856ec44573ef391d16c79f2fcab193b4b6d88fd0a8055c474617872bac79f2bb6c2baab2d7623f63ab4cd4ec9d94ed18ae6996a5116309cab1dc8f367917f5f425795d7622a2fb6da6cf1258f1c9d7cacd4559a6df6796d1a1c176d97645a7a937b24d50accbf7db4d28423a247146d2fb4572b731a686845341aaf52a9f1c864588f9127539a38fc96b77d087a6290d8777283b332ca4e1f40fd586f210868968635934a33c791c13a903bcdaf4e47351d5c97ef312a9c6aba15451fee9d421af4fbe975b4ea2fc657dd8d3d5b6a6f2fad197e6d769748b543a7d1cd311539e2f3c71f)
(pk 9 25 0x1716a9c4203765e50e6b98e8332c4d2163a884e6af65e4e47573aa9d965421292b9edc8e9d84e39eaccde21ae97423490735749b76723911b76c01c3b46d513d7e75c70be8457f2b726885c88890a86bcd3f79a51e2535d07f4da4a5922321b4d84e3a8455dd88b46dbfa79313694f8edb08d5e1d5bdb663d4a33b276d77d0dabf60b56b70684e4367b2931108ec8a81c422d509d4c7e93b59027836d18bf78a9f1c9a5eee7ee475d736a974f1c0741cab369edd91b7041aa13149c3a09eaaf32db6419aefac69d9768e723abc13b9791b82c3fdd0217dd392af43027241afa22bb01d072e94b1dd90e8dd5f6d9c8e2131ea4d09ddba433f6311a65ba2a7c6ab7a8e2f1ace47096088a9d762f7694e38ab186ba15321e19ba5d391fc9f71b68a7d5ae39d51f))))
(br 77
(br 189
(pk 9 43 0x96316fbab6fb403f2793113916de75696f9cf1c8ad3f48b3c5f5cfd9078ef90a76ec842e56edb3984e4e93b6939bb2ebb05744b26e391117821e34fbe0956f6a97f4eaf5b8bc07723ba8d176998962d68c84a78e09d2122bb1d1721088c1d3e3ef8f4c741a767238b413a5fbc542ccdcba8bb5ffded18e44f17d6a9069d9dae44e8d253ee60bc8448446334fed51ba9bb268c847a608b4834ed7673b1cbf4eda3016aaec964f1be41b1e2b1cd39feacc443feb87ee477f12278fdd246e836213faddab75d4d42626d7649d139512f8db9a57952efa8079fb4bb78ae1b5996f75ec8474668fe93597cb3fb08b91e7c4778325abcdb96f1a7062422ab757d3aec036b8dc62ba73752743b77db735773b29d6f3b22d725d988fce4c1391683d16e8c2122ec89d13da825c51296c18dcb4925f6795f9bf1d542729209f754ddae92538e2cc486896866faac4b93896073ca9f188b01788e94ae701a1d66e9237291fa492ed53658f6526ec28ed453e3ad6bc7880e4253b6896c4c1ae9e7494f1331dccd729d6aaf10e08a567d722d8e7262a68361d36a26d3d43fe39b7e8a7371e9cb050660ed8bbd9048debfada9a2d8e7747)
(pk 9 32 0x2bc24a98a6dca0363068741996c86dd36b9de7554a6bb6c45821be387e2a8331c461c2a12f8a764b3921c993ba3947196c5765d0e9ae9ac1157f889473cb1947de8972bfc0b8eb334f9e79d863540953e914dc718e4dfec16d88a68a9f856763ce35dbfc35fcc729608d5e58c4534736adb49f5c3f3d641953fb955e4351db6c126ced0e099f39ea0b2fe3fc54d1790fcd30fce684e529d1c97ca48755e8da4e8a836d1996bb7647f9310adc20f8efe63ea8355e899561d20cf79cf3eb729398fc4853278232d894e7610cd12daa09306a3d39ccda4fc732c3a9dbfd5e418a4b137b0e25e30851b637380abe0d1fd8f7660bb209f337fbb46b9a5463b61fb465250e31dfce68eed75c9b4deaa52ff72f53ad09daa737bd712f05f4de89509118d199fbed8663d98f14d2cfaee47272c57b94b1cef5ce60983c7f20db58b))
(br 121
(pk 9 29 0x63751092d76396a8c7aa2a4ea4e13b358e242163625975cbbb53b2d563a2752f106a2b57d17aecd712b540e3b5aab73da2603956ec9aec6c920f49d7e80c3a255dae89be4f401b78068e69e70268f4e6328b33c7a67389d4310e6947bb764c76b82744909473b3cff4fa28c428473901dd59990cc7129a83144084b75ceaefe39259e71c62830e94babead5b46fc9a83107d76c28c3d7d17bb5aa52b55398e3911a5f449bae4ba371e9b486bb1173732e9ae436a398bb4dfb4603824dcf63d28ad7247f89964a479372915f1243651e9d13c73b4924d16d28f6483324fd13f150c9a4239b1c7335a88a37d1e9fcdb762189ddb0a3e3d120c86e7311084b6c5ebb451e9b4b3d412a7227e3cabd29c71f67f1a6a295cf2fe2120cd77c5b679539c8a71c4a3fb6b112d0dd975e47)
(br 145
(pk 7 22 0xa6fe6e5c5897651335cea426245964f67f35c434e7acd653b698ea7bb49cd55d02737e5d768f71f1824cb2aca43a3f35cbba4d5eb945ccf22910974db4eebb1aeed4ebf5b625a2a2ce6c73b0f4427283)
(pk 9 32 0x1774537efb3bf7656e6b80c075bcf63750975a5922b916bfa2c6db1c9e9b4db418e7a8e45a51eb94e448bfa753ab953e39e4fa169e3164dd24187e4e947188bb2271449e5221ed31c5adf7d32cc723a318e1e2eddf50a9dcda4ed38dd6e1d5d935ae4d4184ea2517302173013fcd6fadc5f3b37fb2723f5c45a2bbea68fe9c11c7943e3b7444ae6ba84f2789f9fcebfd139f506a737d924b2137c7fd921ce641f2389e1f93a41cecd1937ef43f53185f2750a1cf2c7369244813a1948bf22f6af7d44a71dfbb2528b44dd176ea4e211ebc7b4da7b5b9140e76b1228b4277a84ad5fa4d53a9be58dcfbce8de3b92a2c8bc2776a7ca28a4e9493770b43a3722d89ece66d26b2c0749ca2ba31fabb1104e5bd3a7cf6039cc457611fdc76d87e39b7a7c93ea9e9147fd4f38ce4731c4abb8bfb0dca34eb70e80e4367339c5a22bb3a908baebd926f6b1b6f487a07a279f61b74b2ecb96ac5e8d188b43a436213efdf0f48947aaec9fed22fd5b94fb6a495be7622ca251b25d49a2d3c44e215bb7ceb9153a9251ba3b5))))))))
(br 134
(br 154
(pk 9 36 0x2d4ae0d146689b46d4c91596d5f1276c68fc86c2f885d71972b465f99d4e296d221b48e302f9153919d756ff825a350a7d1aff44c6eebc38ed12a7658d78a43e744397e77e2145675cac6ff6da266d1babea2b53259d0917d0753a8508ee607c6e88ecebaf45d5fe967564b46ff1ba9d9d25b0f90a1cef943894e263ad09fa4d097da7c3ece8fca81be60afe61f0d157d3bf2fd8341cab07daeb2baad5061b4bc7fbe4d7293135ef0ae54671b943b92cd71d9c7fe9b46985b68727fcc57fab36f8ae65f5ca12b1caa2db1aa36f5a4e6ba1dd5befa72259fb51ca1c3e9a4ddf3e3427ff9a6cb2578a2c90f8dbff60a0433e03b248aa8d25b94049311d16fb6cc21a1f79bebf8a31ab3118348d6593428c9fc242bd109631f09eb503767f84959cf140b0e2d7ffa90ff450e3f3f229df5518bd26f2db50a8e37f829c73a26ab419491c56bb0b52654efca46efb27964e44acea8ba98415e765af)
(br 161
(br 127
(pk 8 26 0xd7df7656b1193e1ad58ac0397b146c565921acde4b7876ac3e0a2a98cfcf22aa241b0c3f6235f5318598f0631b157037a7afdf02ab2de82d8e1dab1551b5bc1945eb78b8a178a88c1aa47b0bebc56b5b56eb81942a2789443ba182cc1f501dcbd85fe236ac3f6b284ea78b160dfe0ddb36cac57818d403ea1428cfd795196c71734031d42b24eb1a3bf879382c17f52b1d635c44a64c590e542993a1f185e02978add7ea87374358d19d985f22188dd66995ba59618a80c2804fcbf509c8ac4a6dc396b7121f18b3f49beb8c47e9a0a939cb05454e0ccbb888f8a7e8badd11cbb83360e7c1a63326cca35d)
(br 151
(pk 9 29 0x1fdfe0ac3eace935f588180abbf6733ed78fef12681ccb45189f9484dceb149d666745a6df6317f10d96fa8bbfa576726900f7d5e4a69a105859c5a7a6df6c95786754a29662d76315d01cf55af6be0bc32fd423f3de2b35ca8fbd4cb2c82d4ea2abd7672ae3dabdf68b33b427fabb895e0387c11362e66fcab45be895ffbe61ceaeccb34ae9bf3631527b7d8c5beae7da13ff6c8b3fc608ba4b7ceaecbf0a00fa58ce6d7ff39f23164a94aa9fcb6fb159ef7d4db2850ff99dda6138e9578dcae52722ab2bae09f45dd195cbb8ae073397e1aefb04053d9aeed2fcdfb2457cbbef49e634bbb0d1588ae161ac1f9ae22d8be2ed095f48bc1946a77ec17c4cb76b065f949674bbaecc2a7338ae2fbf9becb9f85214af6514929f60663ec9451f9fd97c6310cb03d245571aaca7577e5fbb4c24ddf2e9d5c4e664817ae5c4ac7073a94c582f674e2058b2b992feeac5427548e5f95221d9736b9e4862f57a7d88a4333fa2df48b3fbbf00eebcaef857627f1a964cb6d8aa2cdc73b75d916ba5db90d)
(br 121
(pk 8 27 0x7e2bcd2beece582db3fba8862b85e349456eb1438d5360657f1460b05f6f323f1f5ecfe1be4544ac122755d188e3173a3242489e47e4f52a2b6d35d708e742f80d6e5d4f9492cb98c6bc199078caf18992fe676bf1a7caeebbe313db269dbaaf4f84e5bbc534376138b6c673a6b9b7d49a24fa8329d348303b0412788695cc91bb3aba06dd8246eeacea2d10f7993f984f16f5d700dd7028717f1a013f1238bf1887346770a7543e7486c8e9)
(pk 9 30 0x7f1da1ac5521b2e5704e8e6b57a77d45b63a97b6d4ec31469b1ef14abe950b047bcc8c4d6219fc34c9256ac8845647962258a08b1693f1eeec79230e293a9fd27609ae7364ef837b239baadd749f2ec58227890da95d91ba26a761184356eaf6bebb513df65051a97545ff8246c9962dfec397f4ec194bb41334e61c4f5e0ccd7594df8dce5923f30dfcce811c4ee3526877f9d1a4927b28d6c74e4f85c5863579fc08dce588ee1ba6984aea4a76587e1ae7313cd57a94bf22c3aca65958a7af0ddf0bb8ce516e26ff526e0827459cbed126a9eec8b0173a186173b167d7f01c0bba5762bb3b5f5ae19dd5b15d609f6e245f502fde612cd9d3ea47871ed7e4d75dd4fcc3a118869113d162471867e1cff97022c5cc8a45d397efb192b80e9f35cfeead7fe8e7973ed79f54ff90edf02a9ec95))))
(br 105
(br 152
(pk 7 23 0x6f919c9ae4b33aedfc444a3508eea84e2f31201f29b58c4d26ab9ec49cd426d6e8dce43e2bb89505f8f916f9cd650beec8dce55eccd8de63f95fa092be67368d5f58f6cc746d8c55e76e155bc17390fbe8d67cb796f7f635782e22db4de7)
(br 117
(pk 8 22 0x3b5bd3cb1c8abd150a0b2473911bfc856e35697db574263b578235816ef5ef3ffcc31c5cb94b565d6397ece8aab705e7c2bf40bb6e70cea4fe42321123f739c9c58df62adf7d65e949f9b36d4a03949b7766de7421df2e9d4d74da331ac88e6371fbaaec22e8a93b1f920cba3172af8442454ce9f1badde6fa11df36e38529082fab1b059de7186d9637d1118b1b3adb2fc2c35113580b22a759d392fc6e78b7a2a9fc70884a9279dec25b9c49bdc30845adb4dbcebc62e73c56e9b5dba9a54b5f1f88d820589639249e770566635f21f2271f04461dbf1d769f6adcef31fb6c7d8cba0fd7a4f31e6cc327a6c27109cb3a5d6f858d7d7)
(pk 9 30 0x189eccea1af5d8483f8913cbf36e757655976ac4e31d3d43d904f69c4f357a0d9ec2759bb5766709720bfffe89e1b66e3f5c79bff91c8fe9bbef79bec765de42825790a1713588f98cfff3e71efdb0a3995f442f0db5f772df775bdba0d546b29092f89b20365df6c419401e75c5d46a093fe38298e96829ccb7859d5f4f1d1a6843ca316d0a3a165c9b9df250f5cebeac89975eee768ed2211796c31a2ea105bd9ea3f1484224e6345d976d8dd8945065d3ae0bcc2813dcb836a52264d57a7d06c49aeb7b95829b7d935fc45d70253f3a3fdf02122145dce82583be6fc1cc1525752baef7e04ec47f8caf7102d33a312122a12fde63f68dd95b8c7fc2abd4fb1baeaf84b2e8890b9db657fe822ce84b1c2abc7eec816846b4f9aff5d4ac6f6091ccc642db44fe9ec1e59ffc832abd3de3feac9634db7cf257128bd86789ff1c7be366ff29177a4413d920c45626e1bae9a3357bf3462c74d5db9545bd52b56db5ba7ca70403b1cc6bc03ce8f857da372b053ed5a69067d211ff7cc7af1b9f7aadc7d9d7db3e9)))
(br 109
(pk 0 0 0x0)
(br 189
(br 70
(pk 9 27 0x392ea922ce8f996615b9773cb90869c562ded56c72dd2d8acfc9e9f33afe5a9298d4e73bec4cef5c4f88bae74038c73a5d115d8fa34b2ebc383e24511f933cb18dd26b76db7c24341f0e689ec6eeb9841fbb0b58ed597539e44839f91f22295f86b2679dd16a538ce41fea375384a4c9eae0db8caef914a72adfce87e1a06a35d930baa7cbf15307becbbfe38c645674a4b2e257d9b4883e6db562faeb8fc6e5ab937dfcc6d71fd74df0d09188c48fadac73397650749add6b6dbae350931ef8a88714399175d8325a8be848e77d368d72a4f3a5d20c62311fea790d0844455f5befff10fe0423ca8d3ef39cc3fa377e4c0334a47e8a00965d78d2eb1bef49d1b158959715453cadad76a22e7404e47ee775de4868d870073a9e799b8b)
(pk 9 31 0xce99dfa5bc4f1849ec1118fc84f14d30f958cc6d732ce7b76be54c65505c63976d862fefad33649965215fbb5ef94e9bd5aca5f4acd8c50c6342f218ef87bd196ba1fba46d189975e69594ab30ef9cd92528b39638fd0e4f0d18f3e0181710be80c03b7af68cb5d99f7273eaedbcc118dac52e5767e18ebd972be1fb9b7967d761b7a9b524e49126fb6f2dc5a6da8150873a5dd1835ce43509ae1573e08bedefb3f857941389690fe12035b2975c6256d63fcd0ad94887e994ea87a4f2d42d5be2db1f5b8bc1f0d0c687caca5b59b3302635d486ae189c8e6bdb63e5d7c59d631a9ca2206b296d974f93dd4c3345707d0d642e9106cd846885b6a7d23e2ba8cd50c989b6b2b0b23e529b595271f47d9701753593646739107f332dacd1b0e0f8421afa57ad245678621d8ff45ec36f5ceeccd6e354d9654e9ab5888ad97018a3932f8d610cfb949e8d5ad3566572a3ec3c587e87fb01b3e4fb1d8239232c9d66975da390d8d27ed650bed368b59a284ec3155accb5b1653ec706c3b6c2a9f29b72d64452d206cf8856eb86c01e33f31abceaa63db6e9b7d4ea6ab327f0c43635bc51fb571))
(pk 8 32 0x1795639ca8b6dbd0d15e68d486b7751f8afca9b16b8df21502579cfd349cffb242b668a5afedf10095843f34279c3057552a594da2bec86028d1f95d6b9f27c45362c06b10a6ebcc74e567cf78fd1ad25bd98344602db1121a94261c00b4abd7a351cded364f7c47edd6dadc03d4f28649c061ce5b310f0c43c60695186732727b4c54f8d1f5109d5866e58d653e308dac1a593931db4212ba92fcc7affa1b86a1aba3e4d04e9a9f32cc2c42544eb8e63cdadcd5c57d9ca2dff9d))))))
(br 145
(br 146
(br 172
(br 163
(pk 8 25 0x318a71f1bd8329df89d3b5c3696839f5b4ab3ef04536be27d233c1b1cfaff97d4a7d08f4d384b6775ccb3088dd936a360ba0dc5863d3c7b5f529482acc67248a76c6731c64c27311a76f6c16c873a4f688e6fc654c14ffca22c5f8914d38aa6cefcda294b63c7827032be73370ac6768dd94553bae8b8702c0984e64319f48cf077d60f919db75e129663215d3b9fec045ee54db7a7f47ba49668f1908f4b38ff3b0be97)
(br 171
(pk 8 30 0x5fde2960b945c154d1f8efba36bef8bb44b370a2f8e53f27b521bc4c37db0afa8770f696e629d222cfa410eea5f153b6ca4bcbea0b5f5581b9069da51e0ca48e7b44e0e293ce392dc6554f7896e617dd91571376ba4a0db6cc91f1d94e67af36d894a7de90bbf92ad15f69cfe789d4cf07630e92f102fac4631d8028762fa2a673da0e52b3197302c6586c62f476b3e771f617cccfa1b92de22718f4a0ef2798cc5eebacc675f12e3c7b0ee62104fb89a2ca4d7883d3b994e0b81a75a7922e9c1)
(pk 9 26 0x2362ad7c4630e9733b0c2f9f73b6320d85c05c6a9548538f1e12ef8bf99d0e17c55a9369cd8e0e4798367292a05c1bacc0b185f2c9194aade8d6470af919db259a77ca7f7cb298b34625eb4b6c341baf1e24583662f24bf398e35b9c7c6d1bf6457bc97e8f3f9568b5a57c16ff44c417493648ace749c718f1ea53644a63d2fa8994cc6a62be43e83a3eb4252095a15498cced27fe5008970ee920b2adf58e6e1780894e677e8a9b458a60be403374dbea3d151a96a2df12ace7f6e92e53f85f4ed2e451cb915370dc2dda6de92e7530abe92eefd8c586dcbe430186ea4f246537308e5e277fa4e92af8982b5a77f0ee53a49a54b39164b9fd136be57c37a656e9097958667639d84611ba4810fb9cfeed7d44c145f7fb1a7192cc1bd3a5dd242fa6dca4be00a93b2f71e1947e31edfc63837d4c68f1f0f706cfb32c48b69312ad073f9cc3ece69532ac2f129bf57d38823edbf6747bb33bdb)))
(br 177
(pk 8 30 0x15e3d0ae1df6fa050bb5fd97d72c4c84c9745c19406c12588ed5f3de3807b6898f576a283c79f5bb8e231f18436f8f167ec8fd253dd9848f155764b7975daaaf31fa31851728fd78e38afe925984e63c3d537b6abc8123cafa27b647d0919582c731377439c9952638848f531e8b3ce32611082a9ce549fc4a43796aabc8229d396c278bc94380e6d30a0e52bb61beca70a457f129c4d508515c4fe6eec40bdb0823d4b0a73d12aed45f716bad7c71af17718e3f5a42ee419755e7bf27909bf44ca3d9258a7bd68dcc4105cd2e4ecf72cd1dd951b7747999d9a311f5)
(br 187
(br 122
(pk 7 26 0xb63c54e4bb4b0db624e55abbd3ed136952488fe28cafbcacceb79ab2d80c9628c5efb44d8655fc1eeaa4edd4f3ee2c5bf9643a1b121f5f37b5e7d82e03b1a2c54cf448b355fc48010b6725f9443b105d5ab79efca42545b68b1a480b89d4164f6663d151077f4bc68828f)
(br 117
(pk 8 21 0x12f64ea72db16f4adea89acc05263d0de95ab4e2c46a33beffb2e82edb0902ce213a628f10a8f92d4f8e7d9044563953ef9cf7ade8360b53abdb60ba2671698b14e0684638dd88d4daebf78092de7edb6a75bd2c94a2d4159a5c7df5eb8e7d212028b21bd64b53ade98bae18817d896a713e5663d8d09605f9da349dd920d4e8a01371194fa42a3e1bebe00fd9cd2f8e293d21884badb8f)
(pk 9 30 0x1abc93f806238575fd5133de7da5c4a41cceaf2112e2fb55164999f7454a9cf61e7ed1a15bfb5f56b38bc459bba9b2b333b9bbab5f134603599bbab7ed2e2359c3f6f19e8a2627b9cc26ee77e17dca034e1092eb3738949ead01a6c24a2d92a28ae2c413b246e35a4c52bb88c1db465580e83c78294f59c5b98a4821052c62af104ce24fb12c53b75071ea8baece23525cbf0653980d49ce026d1ab4c58db925167119fe3c05816e745e94f67258653c41fc900c9aa945cc97b2c9a4061f41b7f7934b9d4e8d259b566970d64a25d88cfaa3d104dcc1c51ba009bde72b46a5bd62d819afa7aec6f1e671214ea63c4b127f1e98bce18566367ea25b7a8b159b28a5f9066d49cce3ec09196d6620f8d14d96bf44c6fe031cf8cb66c9cfaf8d682bb28267372a05d8c5612a745a5c700b38f53f8ad14710998940693516ad17ec7d95a5c67bb2338fd27512d51eb0c414300d989edf64f3ac575daa8b0be933aa5c8bc322d76a462246febc7a733692dd9db)))
(br 192
(br 117
(pk 8 25 0x78b3b04a6c4b20a97499867aebab4b7e099d1a3185c7d394ca61627324a9eecc16129b05cc629da0dab76cb7b6cdbd23e4594d4f8ce506de4e6ad44c72c4a9e4f2c4e6613cc9a3e84411f64be0a9dd7155680c6e4197e7345a263d106bcd2c64375c04b6e71e8d35b4d669d9763fd42b0ab4ec6eaf4b17e1732db50989eceb8263b063c7163d38afb98828980bb6fad689)
(pk 9 38 0x149212647a1e81289cd13118c7bd72964466455a656dd871ea561ed3984ce259044da9d8b93a9d6894ee4c3a406516836fe892cd4ea20809f2c9611ab58bad3db2b40421a74b944c55ef899dd5ca714d93d8c97fbc09a78d119df9cbe52508e6d648332180482e5a2fb59a266705bb423ba2524f5135171b9da194ab3d8772fd76514b050914f8e1ddc803b1d92ec97e83d144d5a72bb0eec199655bae3773053f3b462372a9811596ca665dafb1cc4e3084775d9ecab055048673826be97002734ecf4f61dcd941923bb46e4b09104972ff6c6fd4fa4e7618f31c73bc7a35d241f7bd4ae7c60a76e934aaa7283663157b28d998ece60a76592fd4a7325b9d67b6394c7155db24a0db0d3e3c2b66d1a848ffb39e34144a63e97de0463e90f4d497ca7671794934260d345b2482accb2ebbef6d959160ae3f4a35f12cbaefbc4a32db4b88f6380c64f696c6ecbb44ae92d2c139b6c49b7aaaf9379))
(pk 9 33 0x458105197d882ed31dcda42f9ece31e6d3ed2e61311a50e8ed5a83a826e5f8940b3d2ac452a1f6217c15e39899f194fc81dcc5e46a3d3772a5c670bf86d523cc40ce2399069c17d2c37af0f7b1259dae5dfa263ecce029b17b1abd1a4767a46a5a993dca7fa7498deb153179bf44d8c64064b6957e186f070fbb2d5104832105dd40434c0d271effb00c7d1f0e7502a744a10bdb554ee52792c2fa2d476c6494c15ca0b53ad7d1317b484264e26d477aadb41e889471af30a1c5414ad2772ba2e0b7c42bd28d33b9a52e6d17825a717b0c555bd1ae56a9b4e5fd998e6723653d860227b4bed860242e553a364bddcb34a1c16e534909e99a4175f136d7df2c2b89ca1d914cf441ff6c86ce5f0be0a2f2157b24e4efc2715399914efeddca725f4605654a3bd8a349666d7d0e6773695a4bb3305997f6e5fbc1910edc4d894f76338bbdea3497c9743e97de6eed1f537a6ea89529eda3f195adb0ac28ca587232db476376336abe8c9cec25d4c551f4e3d7659247e3a8992a495f76db3252632f8b6c5f75c1)))))
(br 174
(br 121
(pk 8 26 0x1619ed8ca79357baa95afb4ccf7848651eea2589764af9ef61b46a7fa57bac390e7fa647bea900a3d830cee074ba94b91fce7698fdf0961d2938c6e1272af5329756a9e8f6e26329b506d2795c602e51babde78f3cb36415eb52a2bc8c80cf1e90cfa4af9cf5530d41b97d5c4576d0e2db1e47bae3b50a869454e47bd834498c648ffaa8f7c73c7bf9f8b523098f01092fce6611ebb2b30e5fb547d10fdb206bde11dd8ca90bc1a6a0953aec7a06d3311ea5762739c23a7532a2911b194931dd8f566328a96631506e0c52c1f507bca848a6d4c34fbe63536fbf87f0e41)
(br 127
(pk 6 23 0x378ba701cc44b1062a94ae25146104fdeb57d38df20fd8410df2c10822fa2458fe3c2ada189bbd867a3d453a4e5cbb97d63)
(br 106
(pk 9 26 0x6192f5e34893195ed256c3face09658976d311e5f05c0a4e4bb24cb36bb4c2231ba58da25d2dc8464102bc936b195ce5f0e8059c2aa177d2ba3b25b18969df3df9ee9c1182cae372dd59eed4420ff916c6198828b05dba459bd39f44acdeb18e9c0c12cee37e2d2c0189ccc12a76ed304991cd10742095ff0c8ec6c934e12f580dba8dacd449402a71762c5559a5c53a991be92e0bd0e9762d8c06b37ff2c7992d2ec848ca0e3701cbf799c975d5a35d9b5472e33b3dbe2d5e4188c2b6d61b4636bdfd7fa9824cf4e53e5c15a9d9d744789ed04fe622d9d768d0552bfc46e9213b0c2f82d843c42712e47d107675ea705f03a5c134431898f2a5153158028395abdfee928f63a7292598be61119f52c972091e126109d4497621a14e9c4a030946b94fa3a15ff8f796abab2eaf3d01dc6252325a4c973fc5f289bbcaccd39709c1)
(pk 9 33 0xc90694c8b29d458c783407599c449247e1de9c07599cc8228c20a924781040a967765765f80e62e74b5660de920d74feb01aa74ef78a6bc1a2f4e836038be5eea22c2e105f54c45f946d8c5434e60149263c15905928f7111e5749dba28d8cbfa4d388b027115ff3f623b52fb146af0abec151fbe7372699b2c038305f9db5e05d90da2116048b8f1d752b8820a722729cce7d8cf4f7d1a0a737d4b124794ee749d15d58d1a0ec789d2cb82f8b29f4a5c0106a947eed122ae50565c4114c369dec638f7d9654acb9ed4daf82c8f4be180b12e730a9d599ce2d36bb0683352988e5ed5e0bba92e0365d9c14ae7dfb19fbe87441870c61c2420c792c3a6d32753dbb2a679a7ff057ca9948626ec9293d92dd4bb12cb92ec196439a61d878b6a8554f19e6bc8ffa209e91e8763c121c7a83))))
(br 160
(pk 8 39 0xdb0831fc6e7da76d9dfd6d79cba49aadb44565795e83ff31b5cb373041d065dd422a1dce6558a37fd780ff7a8fe0dc3067d241d7bd9ff92875a8eaffd2f5a6d86fb6e9b54e431e92e7de35aab4ad2187437ae4ecfec979b4ba9aae4fd8219c1a83438f58272c91f0e73b3f9b4e4eb907d47b833043f1e3ae4ba2e9152b6d41a937654e3d02e8bcdfe398f16e77160fb894e6ebd55fc9dd3a57c7bf47fe923fc50a49ba11cbffb4193b349bd11f676161bfdf8fb15af7bf113fa3dc33ec3f1e20d0c7fc65386620d964b13b5325cbf35c868328c8f158b0f15372a4c421f41a2cc26592d772bffcfb7b37e226fe4315632472795f1e833459ec519960dc929c42da3fed865cb04e6cb91364a99966d10b2e73d50eb538b1)
(br 104
(pk 9 40 0xdf16b165932d971eb6c4a1d7d9fc277d45edf5ac59fc2f83a97928ec07515dd683b4e6ba3c6a8125babc8261de6a26b8bd3b157d25da48e8992e0b537646e8769987730996796bbaefb6c27479cce22123d66e71090d95f0be0b39b6c8f12874ed426bb1fd7989744f33dc922cff76123964cb21a36c19aedb388f54725ab6a514ec240e4107d5ab7e2cdb09659f677d5aa03a8aeeb4d753a3e0e49cea411f13bfab53aefb0de6dea9daa8bd20438b53bf52744d9712b49975a211947a4df6a203a9c3ec47901cfef14ec479084aa74e2f251729228cf6a12ba95ce324ffa3fedba9f70ed21fde5d45e547d26c5762774ecb277aa0fba80e65a76215dda9ae1d79a0c37fae4e088f1e98acdfffc65d4ed4ab528a361bcc6a139ed36573cddb0421f9fb3ef487b3123ea43bb35a1894d9749d1ab52a35192b90de6f11fb4bed831e4786712d390dd58bf8c98b5915a1399e2c1744c51babed2c2081c03aa28bfcec232364b2a1ff57edd174399c73d592ecb820f93df95f44c2fb2e871928c673f6998963b94f3b09ca4b49ef7cd245d6947a88b917fe1dc07c19763e22d880ed29dc985dd5645a59ec4b9)
(br 188
(pk 9 31 0x6f8354425836eb0c87093f8bf29649ec6cb0c19c0891392e378d8e6260ab56def874b3fa6217b2e52f325c340d25a5f1e3d82d5e7ff58254576898f47387c71617bab8bfcaf3905debd5c022ca2614af3933aa065ceafc47132e405ca1d35dbe4bbef1ec6cfb9b2f15a135fd405b1c30c843d4df9cf1ad4af871cc2f296a9abbf5b4c5685ee5cb5e371cb7e433d82c04735d07351f60b5a57e3251ab45b47c4adb664ab47adb57a8bcdfe626d3755fd4c8ee5a67dfde2c9ab0d1a6fb2f9d5c4978b029cc78fbd500d10904efb0631ff41c3afa7b757f9d83912839773db6d443a62f5813d6b49e2cefb9d86097318fd00bfc59f7277f8945e3249c37c893868fb042c9cb0c7a1d8b3aa8da943e4ae8f7d6a8cbffae536f94c8ba2fa3257509cc0689aec42f3756dbaeb21f22c34b311b5a431096dcf44f3d7532b9cc650edb79e311a63df7d2be7335d1310895762b25fc8c95db60a8741de727097ce4ce7dc929289993b60692baefa8bcd077f29c1aa2db5a9cce253fe5101df4aef37fa0e6d3d87739bec6e3269d077f325cbaf1e0b3469b6e7641)
(pk 9 33 0x299f75ee76d8fd868f690fcbc4989d7a716cc5cc528329c8c636a6da3f04236d03da920d11d430fb6673084e899ef5a90ef2c46d58f797b04ddda339ca3304f41243d4db3a982832b7f0c95cc43a6d53bcbaed2193f72834fe8f5ae5c6d933ebcdb6ad1e92e71057190420ff90f8249cfd420a631f0a7ae20c7967163ae8f60bec86671f9c6cda5176a690685e417d92ead43a3dc83f8733b86b9f906db60ba8acadfb07fe9f7061066d1ae550867fcaf8c638d4324e2bb5035f56ba40d60e1f91438d8623397db55b608247d71cdab04ebf523c7c75c651ed3446eecb6d8212ad45874e7071b22dd757bec9387618ac20d392e06b39e7f43a57b5db651ad0af025720baecba9c1ac3122238830e41f530dd70420a1c7d640d33a946e5588d973568a361eac856868137e6d157d88d4e1d799f485175e4bb6c49ebfa9a7048bc37f0bcfea70564a26ad72c6320bb07455ef32b54b3349b2e4b8af6afa156b8fe4a1d3cf6d0e3f8c874e639c4c2fc94795ea7ad02905971204be8fcfe5fd46d8672efe4b874e66b9498c4ad55ba4af31acbd824a60e6d82f29593f6f49772ad51ed3173bbb))))))
(br 122
(br 151
(pk 8 31 0x2f274ba039ec6aaf56a7b56c315855cbe293895923d2b47a17e3b3218fc3f9a59c58af6ad522feda49715c720d710aee6b4d1ea84e9f9867a38d984eae9be44ad8b2cd86c1beda338c78510c1a47b91fbf800a78588d1e7e5baedb4cb30ab5a311670ad4f12ac99d163f6913d5e730fc944643757c58d16d314cb2e88a9d7de398e24ad2110a3f39b304e9cab9ec86f8895922b45974080a5d8b3d22fec9787)
(pk 9 32 0x57b9090fce6ec2aaff441f99439b5a3225055a1fcce9114390cdbd42750ea2d1bab4c5034daf6093d3e5ab5c4598b2d54ea755e12c428274e4bcc2f5a9c7a10c2d6a368a5d27a2e3d8c321bec2bb2ee724ed6a8b547a8b49d1e7146c44c41946d16e4215b5999c61c6e50cabdfcc63244bc61ec84ebaae95e8b316584e9fdbe223f517dacd271e97768d8d16d5318a544b834322372d2360d367bdf63d4594a3c138144a2c7a1a57b8832e589168615e774b278e7a4b18fffe8be6389ff1519a36df2911856f975f2d19a375accde64ba3c5e2a96cda059fef8b909d9955e0bb466d0e48445c4c88a9e0baa190d1170cb2af51b018bce3ab1aa13b5ec305d3ccbe994c2f588c4a8a2eb96ad9988a2cd6069882c0ae5ab47cd873d51550c156a997ac16615395e230a829bf6205596f8c50c5e6d729be53fc062b4dbcc1672d5b97ef0e3ca346ad45710913adf172d362b5b0592e036ac0b1ef78b6041ac1ae533a2cbb98ab599b0cb6f5a6cf7d7bef53b568fc661a2835fc68c61f55045ea24b9cca5cabd6fb6cc424f7a9ceae22214c29b017f827ad3382d8dabd2339fcd))
(br 162
(br 114
(pk 7 22 0x16b3111511fc15b95b96f7f2a157bc14045b05b59cf6ac6871fecda63c0b590af931891febdd713e55832d4d68db4bcb6332fbae9a17cf93585a5ccb5a74d3b64316445d96daec29765527c9a2217545b4f90d1b32db6d3ab26cb64f5bdb6f24301690a89c2c452b1e5a85c72fe135a1fed697)
(br 110
(pk 9 28 0x45055db1c44050e2455fe21309edaf965e42a3593a9506ddadd3098d153e3c8f3deff01ccb112a91e5561cf3eb9a6dec1807c8aeb247da8b7664396e6c8a93852d5ced634b2e7c677f05f6a8a28da4b659dbcf15d9fc548b1e5af7459da97e52df39a4e159f75cb259aba6c437770e5ad287f121148e14df5d88bfc54fe45b56ac2fadf49219c6f1424f6bbecb156d9480e134e114bed457f22a8f0d622659ec7bcd24285ec2c421855d976553c752276b16f80b5f05c6eb4b52dcab1b82bb4bf1131f99276d6f949893d44e71e05836f5a3659794f84ec7e505f9ac5292c1a36a2736f9888f219b3a445c6abb6fb94bc0baec2c8f7b22bf949b43493fae8bbd71867c5b05c16ca23f74dae7697ad1b44c5e9f315ad048be58ee4579a0c5c9ecb65d49c2b94a49ad7fbae9f4d3f99)
(br 106
(pk 8 28 0x15ac319639a4aadbd999a5552df954a21153279acaf792384212edfb1c2b9c162a56a7183e561067cd6fd58af14b757d68b28bccfc45b1979ffb90e6b40965356b42e0517e640cadfbc1ab32c75977c45b6ff2b79b69aa3dfb6b6c25d5eb3c45edd0135c6bd69a40d0c697222ad096d8cabd10fce3c2188617e6c704e1491dab57a9c458602f3444b8b782626a2966fdd75bbb24304c783b41cc2e9263d3b6c73ffe609ed12e56af226ff2b984275395395ec4bdac4b90861c76b8682b0130977452b4741be53e696fc6e2f192d6dac767)
(pk 8 35 0x31c38cb94c60ed8d97a5b186b01cc462861a2d9132c035d0d70e8b6b0e436d64337e02bb293384e659ccc3ca1a9fe9ea2c65582ce65d4cade80e5a30ab875d908e9c255a8cd166ade4de718990aee56f53b82e838744486c62ac37af1e4df2d50b7e6975780635bd6994574badc4bea93406af79110d11e5ede95de53cf26a086d714524dfb91ce3934939ef06e8bbe59da232139dc6fdcd79db5a1efc8c78cd620ae68e1b24731c71ccaf2f3dade89868c55511320e4ac06b9750ec7cd5accb2aaf5b1c0447941c89e69363d4e22b75d2b61c285e3de973a4f98069e4372bb221399f1849f00c2d6a886bff2d76e4797b56546e7016ac868db97ae0bf950eebb56f29f72c7b5))))
(br 166
(pk 8 30 0xddc30d12fe052159b5f7c4f790d657294b9c160263b88b5e95702b0bec335a69f3034fc36f9ff9a588af7156d096b0c5bf14daff73f975d3e4350c38ba22b13fb5188b36a5dc5e5aa192e2b79be26d61abc3f0d3d0a61c71c72ee0d57be22b61950865ac075b8cade37ea11ab937fd0ec1835beb5738bb29ea7356e48fc1f80b9d89cd0eb56fc51ed774896a1eb875f4dafecdf7f59454db1e21d8e7a7f5689f1e8a0fcf53e9a43d68a428a52c231facd5a43bc6d51b1c434ff453992ce7525d91ad50f1e5a87b0e0dc72a7f831b7f99e734b7bde158aec8462701290c70c28b76b06c7acd0f652b4e2ba2d71e978b)
(br 119
(pk 5 20 0xd0d1279af7f6df9bedaf99df117bb44273315090c04a50e8f)
(br 106
(pk 6 29 0xbefb946ec15da89b47f8eb33774b56c930ffc45da2130ad6f59ef7c404868b31c04f4c76722e3c8ba1)
(pk 9 36 0x5a8ac1215136bed29f4d0d27e025e0cd8603a95663573ad565368358b8713f048beb867c73e5934cd088bd355ce7799e96bf88d7eb7c85ab12792cba5769ad27c2fec1fdaaecb29ab5a91d78f6acb2022127a6bca95afd082212039492c5549c071e5e0bcfc252735547a43f1247afbdbd2ca9d22fc851bcbcc7bafbefcefcdaf8b0535650a1eb49931d787f8e59889ef10a26a11ea3d35a4253e4f7fb9cafa8230fed65763f516b3fb5290b529692795dd9ad1b92d44ce89b1c27abccdac353b0599b567ceb5e32011b5fddfa988d66771a486b1e7ef8b0d4ec10246926773f5943a3736a9d82b5a957851cf1ec6d2571957cd10dab4ba17d51a9d657990e94121ae24f8d427539b479eb929a1e9148d65258ff56c3c4d76c779a11d454e56a7d5f82673647fdae3c1fbe26d515387582ad31ff9b160f4c733ad6e20a3f5abcc59ecc75ad7c16574d47a900aecc3a9de6a2215dad69a5fa9d479b47e5d8b6ae0c3596b00f6a2f35d832b96be551d682f32fd698e19174e9e68487c12d4ac9fc7197e696b4d8f21db4ce44ad5398b1ef83465d72a044cb2ad834fa263d2cdac71f238cd1b9a574a58fd48f296d19e5)))))))))))
(br 162
(br 139
(br 160
(br 146
(pk 9 28 0x65ea9eec97d06cfe2705c3e898c9efce4fb3b6cd29dbaccfa132f53b192a6da18563d4c15324397af732f7efccbd17cb796929b41b33a7c1be91f476d7c5b5951f9e2d17e13df545bdb44cd5c92413bad4c08bb1ad2fbdcc5ce39d3c5f5bceb6db553e8999c9f1f45da8c216923ff68a356b32c721cb573ba2c19966ad469c51875fb9a9ce5167559eef64548e7299c68ba26e75d959767b4f19d0c146f735c4d5676a24bee7a6276c40c2ee675d989bb8d628c073da262539b6d07309af3b677258abfa31aadee83b255e4b46e5e8aff744c51b0665ade8d7654f4253bec78cacbfe013391547dd329567be998effefcbb9aba137e4fd33d697cda1946b90336776a8616709c553de3497c17235ca9bd73b1f5aa42e630b2f51ed5531ac51950667c032a9dbd66acb67365a9c04836c2d5196170fbac4ecf78d3bc97ce6af82e1d857d46760b87ce7b60425585f6da2628cc26b80fbd33d2fb2f6762b0840c034373a851e33fe0bef77fe491)
(br 151
(pk 9 31 0xffba0a67abe75923d3a684e8d1464b4ecb5d140635eefddaa3dc34abc62fcfec921aec730d4b09dd306959534c78540742034053b01fba9dd1e35d5683b54073fff0f82eed034157cace06fba285f6aa34cee3dc34843f8f3dc1a97fecba7c1750b2c0d3dcfcf7a165d6505ccb2594efa450bfb391e073debd06d84727bf2fd5e0fe76cbe7a0d84e61054fa34175962c696a80e677ff11497feafa3c540301cfd6f458a365d3e0bb1177fff49723cd29705cbb99d4e8978b2fccf25508ce8f6206b9916b233a76a77533b92e2ab282eed25beb93a8f9ab153099c97138cb2d81bfe5556546ba84e7e4b44b8a7d6b984d34215951c9f91b65f700bfc562a8dd52203b25f0be214652d8cf4ea771f80e83b5489ef1a628b27abdb4224bee923f693ad65309ef1aed5d8fe616723588cbfa35f549eaf09ce5362637)
(br 166
(br 167
(pk 8 26 0x9705fbade357f99fba3fb116928ec148a7ecbd1fcc8ff2d25c86b616d973f250a39eb69f70810c9502117fdfa89703455d15b59496cb8a95579a26eb162884d4efa4b6f5d40bfe7f1ff9f169692e8d190645f3ad3ec9cbe91879e1ff3e768ad7dd457c2e67851fecab78dee7bb4eb33b82ec93692e2df43ff33ae5e92ecb8764f9ef971f034eafe8a0be172b9b42b650cbae5dec12e29ccf76d9d856546b1fe2c863f69d5)
(br 169
(pk 6 19 0xa77f3a4cb53b4fd1f71b6262bea944dcc4a712e274b2776f289500ea73f649a71c226aa80e8a63975bcf79db242fbb43b04e3f991f92ff4af7d318b226afbb32f4a7f719ff)
(pk 9 29 0x15a47213af38d17146c1a26fa678af89f519fd55617c89f64af0ad573b3dfcbe4edd66789c73e7dbceaddc55b9857f4f728caf750be7f156f6d5a760c34de8ad9dcf706951fccb2f4af155ab73b84c4e6bb22a5bee2a1bf9dadec9677276d3ba69433d8949a0489e5ebea780acf7fb299e05d53b0cf8f3e7ea0be243618bddd9c576784c777f757e933caf924f733adf4c624ee6acb141f9689e1454c733e6817eefe639fc3e9695501c5486f893def4e86af3c42133ad5e5916920ae573aca6ee65f5d8a8cefeb6452b8aacad2e505d7c7284f8489b4c6897975de97b82d2d36a84aefac334ee99cb2e11e2421bba44e57d9999dcea17f52a98a82667f5322359e2ccf0fd1496ead166af851a0a67bf8feaf3b151963ffadb9dfe57d655bcdfa4edd6f542a6c34b4968dc9b4d97d23fe7614c71f0265f8d6596795dfeb7a9d657c5864a8d1bba5f13263a68852d49dbd468ca6d4d860a5435e13e3143f4322f51668397a338aefe1df85a6caf356f15e3414647f4373b48aa2c3fab4497)))
(br 167
(pk 6 20 0xd206427bcecef2acd7287a94fe9bd6d7f12ca80e1fc0675a7c51b3fdf18cf16258ae49fe1a7f9f9bf398af65)
(br 121
(pk 8 27 0x5165ca23f816becfc73541d14dd861fc786f417c5a660edaa77e65c67016a896f7cb9b945df86bd96be2b27dff4804fe070953f97a3ac17e7ccb98aef3fcccb997a8ecd31ec970b4cdee732fdaa0ed766e77e2bfa34b3df599b852773a94b2d5259b5434526645153a3d3e627f3f6abe2c36be2b2a516b87ed3d4a232fa4cbfd32cab369aebb6aa6dee7bcc93cae15813cb7ade6d7c55d597b5e756798f3e3fd780e6d15c61b94ec5ec7b86b692476a82acd34968f01c9e6db561abcf77f3d9d4ac9f75d3be9493bf01db)
(br 186
(pk 8 26 0x4ba84153b69995ccfa2c6ce212ac3b9e7ee022b27da588d2c4941bd17992d2d5dccff58b7141ddae7c456da1592ff415b3fdffc6bea89765f25fc3765d92faff0ec3dd2e4bf37fed89f49a8fbbfcd5996a9cf843fb3f509fd2ea97146559b4e6a31651191d67da2432eea74f2cdafe3ffb83b6ab5f25e263df832422bf74f85654f7cb865e8e96fc6932d33372894cc80ee10193117dc6427e9cba4cdae75095c86d509f3b12e315d7c3fa84d753a2f2ced04c6e6b87737e573093b30c9d3a277ffb64ed9e5099f31ff2409f4bfd92db73349a59ce716265d21d7efe6734b8ce4b24776b851a610ee28c9e32cb82e836a255a9d3cb1b92fd669428b2b93ba2c60b9cd2d0cd3339b5924effdebcbd)
(pk 8 22 0x36cc22136d1e75a7e899cea1336e2dc201ffc353fe2ca8bf33a3dfef73fc777c69d033c60d47ffe4b9b5ee370ecf7679429715f36a8a77ffea2a0ba34ae9f3deb53f3ad113cdc3f4341df16ab2e9379ac92609dd6bb15258354cd7729137ba787f1a05ea0edb6692c8b27e35ff33fce76369d41370a4defc2bef636afcbbff60cff4b35d650ffafbbe8eb3de89b821769aec5d5425fbe8fe347bf899c21f8dfaa771e7fe49b6a689a3df51aff51c7234c2faea973dc6fe63cc977584e7b478ebfa0bbb42f92fba8aad11082aecce2bcb8c7f747957f)))))))
(br 125
(br 146
(pk 6 24 0x27d352db56c7b56372c8a785ca29cf14a5cadc30531391be5b2aafa21ea8ace45f5be42a4a0a8504e6153160519cad991e310acb0aa3d26b38d00cc815f58efeff)
(br 106
(br 143
(pk 7 29 0x3ac6dff33ccbe67adbdb0ffcae1248655470dbdd6b25cd7a73de88ab104887b7289b54eb7d77e67053fc2af6a2f2759dfbb23715445f5ce67611c997c4130ad6e73bf0525dd91bbef0837773ff7619e77b94b68f7bff2be836ec8dc5544cce4b82be94fe7b633cefcab05ea5fbb2f3658f7ff25de75eed199b3dd9722b051799db6a25547e3747bb4c95e17)
(pk 9 29 0x2333506a826b8e5a2c3f2d904d58a7ab350d6d60d1795559a2dc25b57883f28601dd6a8aedfe6bf4282f686019fbb45e1e6db10d71c620d3ca18505e80e0f0764b06b1dc8061ae32d999a4e0ab35925c5e53e39886b4145bde1fe0325df56b2aabb3bded0cc58e1aeda2fb962181a16419140dcf4b4413f31d88bd171e5041f81c43559df9bb413517855c710c2941625adef2831e8b6c85e4bbfc64ce0d6ace52b2c8476d5e5120b1c16a30888c67ffba92384908bbe9c23998dc171fec2e505cd725d4c676c8ff33dd2d2ed8325f6a9d6f30af19831132554b260e4ee53f7098e34b5ccae725c3c115d9d6328adb5465614b58e1008e64d77537ec9117f9ff4e568d7b799fe75d6f9056e70ffa7fab883af1d03b83aa30e9b4bf3a86a264b24737ef641bdcffc73ddc8c3da53b129d9ceb5d8e1a73ffaed8e496620a139d62363ad661373a98bfebc67fffc4ebf4dba29317c4535fdc0705156e58e622fc31c84163ff79750cbf5ab68f03b0b9ff7675125da15b13a866615ac20c6bcc5b57510177d6f4454c068ca590762f15d688b9e582de54ec62b9ae198614ccc39ff20e395))
(br 114
(pk 7 23 0x3f1522af6a8ddbd3cacdfe0edaa06b486e103b25f7f852b60d81d94bc452eb1d4287b6cffcb92e00adb2eaf7c4aabea26db32dc2e57992e4329b5886c38d3c85e56dad2641bcc1e013fcf05856b2f890d1ab300edbe9556ac52379c1e216b4f7b2e0b728823f3392e256373d468f)
(br 92
(pk 0 0 0x0)
(br 120
(pk 4 12 0x17d694bc8754a5729e36f55ee17c597)
(br 72
(pk 4 8 0xe4bcb2e13d90c1e5241)
(br 186
(pk 4 7 0xc6430ab91b97ad6f2db)
(br 192
(pk 7 19 0xf2cf53833638bbcf04e866152bb455f58ccb33c0a8a3c5905696cccfa65b7915744270785c88f7601fd3989408f2c1a44a0bca0e1d2bbe8a9d54d33076147bc56641d1da055c863262fbf0547baeb5b67e106f35a9363b6f7ae1)
(br 96
(pk 6 26 0x15a2b83a0bbd955ac45d41d8492cd6b4cd8edb49cad0f308111a884eb5996db7fb2e125e693cf08b6e9ca54f728d5f509dda17d971544c1dade5558e14fd97a75328d7390d4c97)
(pk 9 39 0x4795679ba35b3c1d8b6bf2aa7b3a86a86677b76a2675a4e6167aedf4cb119595516f6c15aecaabd6b7f7f6b18eb61e17c6c53a6f9ad6b1817299f3283deb7e67b4662b32caa92d8d6e875359abb54a076fbf07a3b7698955504a4dad9e736ed6b1e3cff2b5efef0565e1acd69dc0bd6f19b20b49d329eca6036b0386acf2aa6ae829e1a85bad799ccf7a3532b956f2f368a93deee40bc2b5b31c7d5ab0ab92b5fe5b278a812aa75db8a534514d276edae3c167b892731d06b5ad9ea70e96b355b33c542c15022fbef637290c9e724a532d66a4f3c5da2adb2aac70a7d4502ca75acf0213b958076caaac81efeafaf6bb7b8b2eee6a730bd1415ee994cf59721a8eb184923470da18b2aab6ecc15acb3c1efbf6db1cc9f8541501bdc441aa2ff0549eb597a4b93c229fd6e7816e988548bbb2a737c440767c78bc1ddb2181a81ad7201c75711f6b2bef433c2150bd4ce5413d9642d95533ae785f8cb27e0865e251bc5de955ad0e40ab8f6731d4987e752f0f3af08571c8216dee2d90ffd1b5bd2d52b6c5b4f23f1bef2c99cfc2aaeeccb30227b09965ac9f14b5856f49773b84645797))))))))))
(br 140
(br 146
(br 122
(pk 8 31 0x694f2aab6d225fed0a75d1158aae132d1af70df85610c32b46ec6ad3f94a61e5be94a27326539f33986d20ffa3e9ca72dba8d7be92b55f7096c1e9f41cc4da35966d46accb3098a23e94f83f3ca24a2d8359fa086b29ea9868894c5a5ef363de9b851a9f26efe3134b7441da4cc2bb3383dee554f6358f136e11adca4fdf7ba3ecc01b70bdccb7da6bb30e7ce4fa1796dbf4caa34a5cf3766c49c2a6d2311d9a74425f5669fb60869bea6ce4e10a7094beb4d102b7edb7b984e1e5225a8c66abd399651e3685ff)
(br 115
(pk 7 23 0x97bb9cc2dd0fadf86df7d1ad669f179ce9f189c829646b39e1acd4c25f211fa097e69b2c32ca3b4f7c444ce042b6f858f7ba6487714092b73888da146e8ae58b0462b7d66a60af896de66c6d45e38325e1791b4f63bddeb02e52d80c2fd582d366d7953d55bd16deacdcec34da26ed2fc1d9edee21117da6dd291a9b58e4f8f)
(br 171
(pk 8 26 0x399b578aa02c6d54f32c27e949d4afaaf154bb964d2871a6ad69f784696a89dbeecbb59980c55159cc06cc2308d8fa4f6db8f117ecf8ed25c44f676b3c1e52590be3a2be2dd39a0ec68f3239f9d267f4568cc4e9a48e732ee7d011c56b7fc42f6771774be65b331cc5fc26916f238f3204f8e35b7486e1727dc313c43d54d8a19f2459f08c652f4c036a8ca6abd7ad1ae1399a682359c94e2b0d3e05cd4a5f259678957e70bea3cb68d8b009b6c71e9b1aabd3e7b4d269271fee8a452523cc936e48d4780cf69aa6320297a1)
(pk 8 27 0x9e530b017a62ed3fe91bab31d89075bd0ce701b69be8db3053499525bd64a66fc63dbf182f908d0b3cd2a9c328b1c6417b46fc37efbbac907bdcc4b7e3a94b46b6c86fcaced05c1cbc6d37f365aa6c94d2678b394539d344931110bee53d87deb21b6dab1282f1816b64ba6c6e8d45937ca29cd09daa146acdf453bec7054dbfd14e4d413be87cad73a684e25fa15bd36fa7599d1b051349fce3e7d5df08b71744454d4f050fa85c9f54dab29c9e381f155ab33bacdf53d8fb6290522e51f63c039b50ff811b4e58e137e71d4c1f2607c1c032222fd07a23d69f46e4b9acc77d8b05f5a72616d817c7019b55edf80322afa19f))))
(br 122
(br 161
(pk 9 26 0x153ed2cf7505a34b39b4dabf4a362aa51bfa53f9ea740b66f5b84165dce617fde37faa699692d8d3770d8b19f7b56c6d20b8d6598b095f58c162d9782f1e0d7eb4ab863594d828aa3c198df242480cae6af48245b6702eac9e21be13a8be7529f7c26bc0bda2d92dd5a5f104ccc3de65f96fd2fa5f4c39948ad16328ac99d3e15229b0e977e66fd3b977095ab3da2d8c9edd4b5881ffe4fb4fd29d45865cfacf51cc9b8dad54acf6302e67a62d850dd91c9f48eb337cd4ae067a459323a0e35afc33ad95518cfa693cd217648cb48e7aac99a94c9351cd774be59ea8199bfd69d7d2f3f0d6a6504fce6f37f9bf7557989c272c1056f545bb30d635cf0fd49136b6eaaf11760dc26ff74dd1ae180bba9ac1e917734d21455ba8d75258832d01da5b4abcdfabb9)
(br 166
(pk 8 26 0x67ccadf9b266dfcd9cb59b842f4c8e79622e299a99491a9658630c3c15eea2ff79acc2f445df54aa6da25e827fa7ca934ed26cf541aea9f82580e2a49d9a89ab06a670d2a4cd9ed5cd904057f8cf4f0d6f5abcc6b49d41105aab3969a414b29b4b45541dd0da7ed2d5a5aa60afaed3573e2a359bf572cc107fd864be4f0a9a04e98afe64dcf8dda60a8da6d4ae559b3d3e7772ba69f9bba422e6b3cd2e15d52f)
(pk 9 34 0x3f03676c58278d4ce7bdbea7d257cfb851b6aaa50126c9b02e0ec13637b8834cc7d53cebc21b54f6c273accb9f26eec4f934681b7fcd5bc34d132dd4451bdaff458fc2806e3c07cf87e0bd39e1ea576ba8e1b1462146c9f35b3de67599ca31a34a998b6e681c9f931127e9c9f6581f6f22c26e126fff940f29c07d3036516732fa35c24d859a436e50fffc45e6b6ec84d099366ca38e9a349f3f479342bfd7625cccdb4f954594f9ab4ca82f9acb80c35a7b33765ba2b8675510be2333b8fc272684d1a1d278abfc6fe4c4756151fa9fd0d47eae27d9802fbef14997e351ad6652ab83cbbf3753f76b0c1793d6e3c2fd56f55e4ba2c9a549b1a5926d3586c6d2cf25d1665a367c6aa78aa37e91fc20d61f8ad9edd2f6494be2aa9c9746615f3b99dceb4fb7a22649cc4f8cdda278827b5dd3ec313857c2fa15445964374c2daedaa527b533f4d05d11ddac32ba7df5c39989)))
(br 154
(br 110
(br 161
(pk 7 17 0x3b5cc54243aff7d1f4dcab2354ef8562fea75283be52fa8d0ec2dd065a4f96e2c25164095d3653349b530fea9be2941fa9777dc64fbe9cc53d546d40a6aced7963ecf27e6c036025e05ab89e572be4ea5b8f)
(pk 9 36 0x3a8f875e72b85de44af7364da1e3aa329b996233ad4d133cd39b4eabb97f4a3a83d198153ed9d56a039e75369d77cf38ef746ceace0395d35660a5b19cb81379db32ceb2fcef109854a4349d9e5588dee513acab11bdfb4973a2a9d8da66ec99d1b191f789d4066c9b3c8dfa9b4a4a778a3dee3a02c7c883ec79314e3e0f9f04534047ca8ea9ffe02cfbce58bdf2cd90235b1a2a33529cef25601457b95c1e9e73c6d6663a647ad82ae7fe39ca58c7caea6ff2da18e6f36f07dff9e2adef3615803e47c2b2d12fcda98a63d17d49a0bbca999e43cbb2c8f4d964a56f0fb3c266a49750be827bde4c9d44f1f9f13e871a240f0c9960edab512f53bfcc3f42d814d09d977d0e7e45ffe933e878b639cd122dbbdee11bfc245199d76a73e9be38e6a2efc5b3d6ae9b2c90f0639d147c154d665b7fade129517965f4efde48b83eab164148604f96ad1b05451f4dea98e65ffc25eeb783f3c2b1a29959904cfb9))
(pk 9 46 0x7915ed285751951a4702e28fb7aff1c36d7fcbef9a93a36e1364db9f7280ca50aa8ac91ca4e51d7de386d26d7fccd49d3eb7bfdc36a591ac2fe76e96d66a08f23e659e99463f22a8a997d1b72ade5a89232e1278d74cf2972d634af42802dab25c2e599be56a8edee08f1e380cd809854ad0f82d3e049705638c9bf72a6c604f6c729e5e04fdd36dd29571e51beb5dc2f8f36c358f7f9855a7b2946ad7e8644d97b564ba9406739a2a1a82dc96cf652cf57a59054a64d2ae5f79785f6aa50bfcb75f49757b14144d2f6eb3d5ea9c15c21f1ac7816bbfc4c94689f4f54027e66a7c6452f94f466f96b7a652cb3d4df7be9e52e25e82790a4d8395ec768f3cadafc5b4d004bc7cf2025559e9e17f4b6a4de126e7c64c960c96f71174b5c203f109e5e96acdcacf1172b3642ffbca7fa794ba650079a529b6396c19a9d7de0f21b1a95d66a76787e3c165dc942fc7d36a2cf7b93cdb8f3912a828396d4cf28f0a7b2946b54bba19ca10826e5079d5bd9f2fc5698bf0aed03d5bf429e18f12c59bea246878fff35e8f6d))
(br 114
(pk 9 27 0x69a13cca5ab12b4bea6a852deb2695fa47d04cbbb9dceb17a588b4b1e9bfd9fe42214f3558ab8cc73817c207b7a13128fc5f3e8cdeb2aa5b4b398130b92f9bb9ef5d82a69d58443e51a05ff27fcc9339e7f3c9f79d785fa73ab0c43440b9ff8e462681ec96912d7b9d6622137fade433ce7a7c4f84dffbd050219fd6bf2e3fde70d668a098fc6ea6f35bdf444a91a9f19f1a25cfd093e05fed5638139a5bd354254f2b7a7f0c679f9788ccfcac8dfa21f0a6539c97ce6c71505c46d2de8b7e74c48a3c26d28b1050de863c1267abe7dfec659055db2eb78173a82bb58a7dab022527f49d49a0430b172f94d64ea14ddc4adf8df8c7aade0ac675790be9815d8a20ae66efda6112aee0c4036175beaed7de8eca49fd225430054d341da88297b55f145292bdf2549f69176c56fcc5b10c2e183840aa3159b4d9e25598629a5e8daed275982adb7586124ed43698f27e34ea4fba95bd6d7dbd7096534551ec6c316c951b423ad4dab1547fdad)
(br 81
(pk 0 0 0x0)
(br 102
(br 111
(pk 9 29 0x15c7e3df8f7e3b5e4b03f1c0cd84cedb0b956c320eef5dcd95f5e817a77398c703c4cdb927d0710b1062cb9cc6557be21d9b0bd1a9cb008ff8ca617adbdcbb18fd761d797c46b1419014f80dca1246165f1d4e6d5e4d8e87e2f46a4dfc445ca5b20bd3124c494f9cca2e350904b9fbc88e7f849cf1d5a6146884a5143a17a08d3d1a127e72cf914d42c31e5ae5b63f1238ee4b6b41d9498c08171d197ad625dd3976c209fbc14c749b6c1701e5788f78394a2a34efcc2e5316ac6e3bc755ebf02e73ce568319ba2a7cb89e05f78c3b619c736cc33e4fc98afdb1d6fc00edb2305076e92bb339892d1954f8e15f51a7c46f726d3c481f8e3525996094367798a4d4f0704bddd95d996932ac7e57ce5df93edf826293e13006d3c098ec2535101ad184e4272e095798e5f87b6d5aa7b49373a360786a24124a9e24d3e95bd2332b25dab327947bd7a350227b10cab67cff3161a1)
(br 101
(pk 7 16 0x458e8a1d1f80a06eb40ae4936db7e468903a7fe656e7b566ad2e728ff9c4b65cce6fdda57eda4dcead728897e64613957adee7798c997dab0ca5fe8259cbf34d82e3f5bc65ca31ada1)
(br 124
(pk 6 23 0x126331227fb9892dcf9e0931b24c265b158a519d699f4e6def55180961b6ace4eb578de8c9856d2ee5)
(br 96
(pk 8 25 0xa5f33deae64c2974696ab277de192b36d976f53cd5ad2b537ab3101006d4a5a7364988af5a2f02f8e25fd598ee51a7e092b8262b0132e5733da0183c05aa5bb507e4f573ec6817e679b957acb8267bd316a8ac65f7f3824f8892dd539cbef5bc16f5b7a0980b56ada614b775a4a95bed51580897a6cba191a07908a4fdab0165f943f8a1465285dab5692eaf10bef728c80a6c123aaf4866ff3c1956be2deb6d4dab9b0e97e078185)
(pk 8 40 0x25a3e5a5f8f3a2e4f159f92dba1d07890ed733bde67eff4bedb3146c456f3932af5f7be88f036a0a1976f7b7aa703b36b6199389efaae12d9b4541c3afbccb12973cecd6a7cb29473c725f328cdf7b7a5b21ade1d5aad308ca7e197bd3392fc49f4748476a963c089bf965fb74054d2d098c7721d5680ea8638772e83a2cd851367eb50e90c130192e0adeeacad02e633601b43006c48583b11c3fa609fbccbb6d8ea7f30775609317b83c56e4a502390a396fc7297cf008d910feabd08d5501b3c997b964cb19a360b3efde17c985ee4cf351b2046ec7b3dee37374a44ac35301bdc6e933272bf3e8fc748f8a3c4267589074ac12b62dd38652e294e64360bb246aff2fde98b551bce6ac568573a95e65e1d3cd2e52679f66dfead278976a36bc052fe5)))))
(br 161
(pk 9 27 0x86154a5284983be82c023e5069d0d66507de59454916487ba67acc949fa1095d6283f34540232e7de1b01dba1d27a9515af965366ca2df12ab816eb2d00a6f5402f58c36e772c827552d7d4da6679be6a5b0921d0bd64a6886b22fc63226a7a3b05ea856f5b504a4b180bf527bb2253098bfd99b56bb0109cf6a86aa4350a27d993564ccdab052c80b9dd11c45437b0599e65d3a6ad542a4b3e2c82a6c17e7cc9aa9f50a28bd34a0cb6995853979841ea2a50141c4542b6bb7d3983a4a1f01cc4a10ea908ed6cbc45c54151a4f14ab86a3eb33708bcb46796cd4eba096624a9c7934a488854dd3a8e9c8fa9d0502019b46b3fc8df750780807ebb23e8d8b38ccf5759a9873df03b772ca5e7aa6d433e59b3d2d2cade2f1cf33536ac8897dda14ea0a5526d132faa3b5ab7df92fbb21d85f510dcaa44c3c61b554f0ab8d05ffb5)
(br 166
(pk 9 26 0x26de4ae2f233a226c53ae7a6c03e566011381eaea69e1b536f275ade054caa1a91de78950cea2bca01278a8513d9e13f3d0cff3553be9e48a3601b782e5c01359f1e23aa78ddd9f97ff50897e7c86cbba533da94b41790f7381678affaf1da6611c52ac0901252adec9af78aaafc031d816ea52e5c6b156d414010b2ad146b6eb7da668ecf69b7d5732e9b508effaa333de2a1d89e2b1b2d44a2b9f1159e4a9b7546dba6d430abea3b6493d9ef1d5486d3eb552eac7c4307f1c436d46cfa6b04ffea8a0adade8a592ba9b943ed512f99ab1a466a8d421f3688a7cc8f2c05e6d42278fbccab1277e4d9083b09e0668da1f6e8271ea31363ee527b1d4d6622f32a26c0ead3e19e2a858e0fb6b3c019acf7981c9e0f23bf73de7cd467d38bc1e674f8f6c4efca79bd4639ad6baa06effe936d4f13c4bcd3e22a733f90943e595468da824372acd4d9e2ffc99e6b3bf756ea87d613)
(br 171
(pk 9 29 0xb00813a7e7a199c5cb1c369ac9216f3d35f7fc355731fc806de7d757f951cee2af77f82f69aec869e3fc3ab34f532fc0599a973d924552b0bc2f0227e7a9b1a856f8d9eb0d903bac69a57c6adb099895eb5939c2d3c9b4e9b1cb08a9dcf519e6944f79cf10da9def094d66a895bec66cc55082508e8273e74d8bdb602d54300f0b31fa90cf2d8d9ea1028b44f255519a4ee73defbf53b3ca55c83f9806363e39cad51ade93a6de4b61172aaccaea6faff14d099fe6cbb2c93b19354d3de4c80f9a8172f530ccf7e5fb6c3314860b1b835c6a6ff02573982be19b6c6a649566756780e7bf219cc16a15b0864a5603f8e19819997ea6a31c95cc72cdf0b0955c5e8656624c786a2971e7a295d665b2c80ef29b1a399ce7de04aa94cedb1cfdcd54309fce59192db190cae158bbe31f7e6c139b9639f642f008ff50461716fadbc0d48c2e7339ede1380e78e732c2e758bd1993dd9197f823df2a32f6e328171e38f2619059cca43ccf5284e17dd4f229ea462922a8d36010f46553a471b6bbb1fcccf15f739507907f322fbb7cf3d55f94e02e7453adb693a10983e13bccc750fb9f4744a22a707ed556f10d0db9ccb15468cbc8262b9f)
(pk 9 30 0x7f987a865fe53358e6c9cdeebb3bcc51b7d533cbadaa4d3d6f3b5f415ca3550a6d1b02f315cda27f9098f23a79eb1a3ac66251904c35f288e93296de7ac0bcf3c3c0986a0269e76a5f72811979806de1e17e89ca75793a80a9b9b3cea6a1e6cadef32f13ce5a3c86cb805c2785fc8788bcc740f3648c4f8cc071769fce753966d84cc686252ecd334f6ad1b0be6749dbc0e8790ea308d6fa211078503d5c8da94879702aade2bc6469b6d80e0364f2aa6caa30546caecbc78ea1d05c0d806f9caa88c42a100d955396cf33a36047339c127cb6ce67390a36d5827459e431472e8f21ab8f1638851a8da2843da6aa118306541e8f50da2f0d79c0a36a70f0f10bfaeda23a840bfe4effaf7107eb1435f3b551e8d8e80bd13099dee6252e39cccb0e83bb68da8415daa4436ac13f31e2a146510a368af3699c99b81ea0a6b2e47a901f1e3a1bbdef2a8cc8f8229a6eeeca4efa5727872ce604f798fe63e1bc782a9accb654ea9b2d90d4ddaf71363e0f13f94c7ed07d0ccbfd00954d584dd919db32e21edf99d6196735726222b9f))))))))))
(br 180
(br 110
(br 161
(br 120
(pk 6 20 0x4667f0511513979ada6a2b1be9cd4e7649edeed29a785e0b6a2eecbf94689e3e055234cd99)
(br 172
(pk 8 31 0x9f9a6e5ddf4efcbf4823984ce1248a32ada6aaea779341ae68a9ab2ee55cd99d1f072b86605ed59965dc3339ace0e2480ccd604725a5b3bc5f4132e730bf1d9fe7344d37efc1bc1ded4ee2d7974d9e2e40ec9b2d3d9e5befc04715f253a1e3353b25095edf7e3df9076155e73ca765a55c53e990a502b588c2e4feacfa5b4fbfc97c46320b4d6799cc27df2197882e5c41c08172e0608df72fe63c5f67645059de4b45e849011c72c12483b35829efae91e74cb5a771d83b6919736f28d5a9d42856e8ba769f2b161b8aa919c4bf130be0671d9defbf3d948afd17d7f9e4a42f8bca32acf34eed7)
(br 224
(pk 8 22 0xba26b529d137329c2aec9a271aff7e2695a27dfafc510bee633bd88cab5ad77da51433aceafffa3ac2f2fc87463b1136725f5d90d88d6b3acdc169217dccf65f8663aaaa9a6b814eb5fbf81999c6ef2f744c436efcf12eebb2fc27769d61d844c2ee92320a2491692fbf4767692f8766b8dc4a5f9d6bb0f2265584e75aec6e73118ebfaa483893a26461d8dd44a1fbf5335df45a493eab0dd4f981f05cb8557d535ab56691f358eb25768acf322cc373e2cf2f4a69059d9fc2acd93f423ad480b16541d5629489ed94d8107c5fe405232dea4f79fd45e4cb9)
(pk 9 23 0x5332f9eb617d422ddadda452e59761472564582befcae549dc694e35e8be942e41ef344c8b20fb67c399f7b09435c967d8dfc6ac05ed458c7c8a8b6e8accb20fc855f576a10782e72ed5232ceb1ba0e17de6eaed44ca0aadf45b230e56d4275a2655534ddf22dcb44af6751151151f10d95531cd598a82f854ad975107adbccabfd451b5aace5abb87caab56a74e566dd021532fee4a79beb2cf333bea27d45b3fc664fa368a72dd9d84367fd5a3dd56a72f20ba3310ed69b1b1aa8cb00e85488d54eb4d6c9da9076e7746d6f0d179b27e84438d5ac58b5bad769b7544c75876ed0f984ed521733690dcfe9b67a366b8d7fbf2470c37a46b6ac2f8efc3b14486d6e3327653fb8dd96453cd766746df7e1f377b9af970c361165aed4cca4b4046b87d153de679cec333a2175353aeceb4ca615bc1ec6f35ad6cfabbcb8b61fea46aa9951b340365bd34a6668f12b564f33c671f7dfa3b3f8a15fcf913c483e5c6ea9d265e6a999))))
(br 151
(pk 7 22 0x33c2a88b99e5c8cfefcbf2eb600caca8e6681ba41ece2be2f8f2334f1fc282b6713ff9a4aaa6c691bf4231337f6c1cf6fa8f9840aab62b1e75d29be66d93c5b8d30cf861f365c2f2be3f81d38337d528ddb7ee07b2e7261d5)
(br 166
(pk 8 20 0x7ce58173403198aca27f7983e824d8984aff0794a35e6b7faca7eafefe4a8d7fbab7c04c955f79a88d68b9e2850dcf99e452da262f4fb7dbac71ac953c55a8990be7633d5f72829efe68d3a8f9146b2f02e7c8ddf0bd353e1f326f808cbaa76bb6ea7e919e1f113252a75dbebdcfa511fc7cb99ee522e5cc7a2a52ed3fc81e5263cd1ac3faa04713cf2ac8ccdd3ea22b8b)
(pk 9 31 0xa2049179de994abcbba992b9e408a84e6e4f1f7f8db0b7b0ca9c9e617fd3a6d85e523e3277e612ffdc9dba9ef63b332fc15ee2a02fe1d7b6521987f13c09baa66a77232cec19c982f3fdfc3f4ee7666d529796fb1d6f53ba0d833757d013a7db19012b288ff8d67757d19d7c431975f316cb78db5bc52ed92a4e525737cb8a9ece70217c9805fc7dff1e042a775cbb18fade033de765be84a79300ffcc6feccde79e0ced83f44a3f4c22869fdc05d153f68aba8afe73e288d264a54e6babe345c27150767b1f32d34479fc65d4bf3bcd71fc7308ac619f6abcdfe0705485bea14f9cddaea6147be82c4c0d6a910136f817aacccdae573adece15ad8ce97caa984cfff799e6f29e158848379bfc41bbf2efa9903bb54dab78c85c88eb3cb67804578e5b6aade0a302f6522854809ddb68b9cbe5dd0732dd175373a9c44420ec97c51f5010ccff03803899e595df4f7a333f809794e27219173b233a99c7cb7897c053c02fe038f0f))))
(br 120
(br 122
(pk 8 26 0x14eb3a8a10fc44fe777d46c1275f1fc0dbac63951734d7aa771770f398569a6bb74fe19856d26e17ab80f2b2bb18ddedeee506d4ee4f6ea2dca0315f4b1a6ca79d15c578b6a2b6f83526390f1cb981332de69b6f834f62b6d9b8ce5e16039ee6fc2b735e1ffcc239d4d4b8d7028bcb6736fc0bbadf0580699be397f8a453fbcdba7bce1fbd764f156c8d2166cc59db6a4ca708938c7faf4af15b78b670d34d4593d6f5aa36362bf1828a808f2ecd977d1d54cb2dab83cbb38b05a994e6abdee4f7095ed72b8dfbfb766c538a666fe631bf8d5745ad69dad)
(pk 8 21 0x1eb5bdc6473ce9fc65fd9ce6b582e92ee5137638fe32e1598bc2f6df70ffef8cceda81886f71f33ae4b5a8b7cb7f98eaa735a8a49cce4bc59ee8b0873aa77791fe7f676f9fe3f8f912b01cfa72b583dbe6e676bc1f04f5f05b9630dc5861b7ac5f15ee45b98e7b4dcdfa4cc37d26bb758c709bc660794ddd69c21bbe8d1705eb52e04ad02959999fe158e598fbf9272b5fd14f7be2e58b0565e4fdd0b6fe217395c3e4f8cc2b0f9ff19fead1139bcb1c354a2b4ac429abb517f991fcaee527b9d6603abdfe32132b75f0ff5be654b5857c563ef33de22ff3da26a727e957de4865b27aedbd45a2ad566fbdc20a9a2b5a4b7dc32f3c726e30ad3b97))
(br 115
(br 146
(pk 8 24 0x13b1cdba6e9aeb609260e35d4d6844c8d61d677a2661538597f35bd1ad1b8651a69fa136e582c651953786211ba9d9a7bd3b055bc0245671425054d02c0acccce9df23398605735a0590985ec2233d6fd0287605e670c3e8d4ef5f3d9def580cbf2ad131ba822f364028be40bf893b83849ad03b4b43295a6b10816eb19ed7be44c22649e0a0bf6b5bccee11139342fa7cfe323e4dbb3ac42115222915db1a26139d621f708fd19d84ac1930bdd4c9ed7c4b878e338883b27603be7581dfd2fc4256b7ede39a744dad138e4428d82d119e26d7dcac78b)
(pk 9 31 0x14e87312d68dd6c0ac316cad1b9a5bdf7b7ad595be514aaa7dc87386a435a7e26e503b098e71c5beb56b59c7842159f7f47dc1980e6675e0a01227b9b9351a476142b055b00d3a32faaa0b3189786ae1e5850dad02cf779691c8dac966d35c1d891fe84e9a09a2661357fe75a37998c214b5866039ef4e05ea0d1bbd8a799c786167c77f0f7c308ab93c4b5a8f2923edec71b95f57b7fcc55a0e5fbb5130767b7504cf78acaa83e77e898ac1dbaad60a5fcd3adee215d95aaf3d83bfa517d01d5e7bc42b58262b076fe7dc74195a059a8f0febe0f7a72128badeea6bb7d4ee572bdcffc2becee42bedfff2789c67fa33c1b0667b9ba7de622039fe13e9a2d395cceb315f2e0eca72d98506de6679f16d3e5fbb7e915677653aaa076a74d533564afe3e2e5d5e6616f99ca0abff7e178bf41d6c141646b456cfb74aef76317e235d81d4a6d5257ab49e45b7566573fa82e41a7971315cad757f7b3fcb7979fde67b452ba363e7656986e549d662b15d6cf8853db1cf2c571f757d1d60d2251a67989c226922d9095b3efe17ef9499))
(br 105
(pk 9 28 0xe592c3c1a26dda67ce83d26db01ece919566d399bfdf15f28bb6d4269f20d2adba797d46fdd526358351e5739bcb745fc23fa3f3c4daf675065b3caaa20cf78e06578be0781e96c72ac1a0708bfc177234b1fadbc7f15f1311b3cab52496ce491d6fff0a3675292e398be07a0df6b4bb111f3565effa54e894f7afc97a031ac03e51fc2d147fcf4d95c721317f420d2783fe4a1f881ac356bc954cecd09e555683f18a2ad4d27a85bfa5f4a22f94434e709d78af0f03f6c2ff59f28825f05c4246af85f44deee4a3d24f7af07eb4f60fbb59c9976cbb6d9583e7b27846e4974ca2157fd1cae55ffe3d83ee77d72db63835276ac8816af4cb3e7f9ff1333befc2fa3c4be14994ddbac76de7e5c033e5d09e58ecf31c0d9717f3e639972b568e58eef3e5f85e9ae5171f046af956f77244d5a639cbdf1e24f8598fdb9dd23491a9dc62de0325e84aa33ac743f13cb699d3cb0c7c24a9d70a6c07ba675e4a65505419976192e0a01cd36a9d70a7d5c11d68689ba4442615ba48df2cbf05018249bc7a9)
(br 143
(pk 7 32 0x1a2e0b956cf57995ba517638d24169a9ed69257dab1329795f37010881b8f63a9c2fad6ea82d5b0cf60a3e2787c5e99c8f73dbc575b23c0c67abf2bca2b19ef5e9f45b848b2b4ecf22a984862f4d72a7db697)
(br 112
(pk 6 22 0x3380aede7d47cea9ee112a2ceab6db03dd422c3f9cbdb6935179cd1fc7f0200f3cd371fc493a808be27e796f75529d80700e9ad05319495469036b)
(br 95
(pk 8 21 0x34c6896b98b49abd9ecea2f7675e63dca085bf8bd1a509fe2c07697b9e6f4aa02e44979d0cf9f447f0d35651d35ef39f2dea77f2b67bfc07079414bd17b1a5a232de23d4a35eced3a4f877a8c9b2bfa45e554079be3b566119ffc0bce872fabf834d35e4fa91fe2a3327812bc0d022327a8403e40b21536acb65296819c20b0f9c997c212b1bbfdfd1604c421e0381fd45e3fcaf18100c96bfa6d1665fa70a1d2cea41cb45b953d108363702165121ce99d04c4a2f45a6e7c4999dfde4f897a2caf4e8cf9ef39a33b349aae17ce5661f45458565bf3faa980ebe4f8441fa4a45502ff9f51590610c72c2673f164f806ff2667a9a6cae41b86de0781007f4f1ce8fe1a97)
(pk 8 26 0x1af3291af316c2dfc0731dc9a4a0cf92e0421af27c9e8d451f0dfa7dfd4c6b4693cf2d147f4543619af5a12e16f28a03a74638110b848327c956635a6a343e4f5345cf1ff74ad02c0b493d4c1515e4972f282a74974de925b86938e5998172a7d666df09e5bf8a6656b85b6034da9a7d4934826e527b853e0b6d9792d157a45e83b95b6a6ce25da43c17bfb685e0502f0bcd375a70adb6cdbbaaf0fef35b04ca2ee5cf36cf6af6ba2cec7aae9795ac973cb12a9d532d615159e9ac70fb3370ebe28ab7dcf79d88c0b7327d2683534d1fce5b5a993c093bd7c21d2c7c625c8d67b333cb3db8416769f1ab9de353af263a68a1f63dbc796b833678e5bdd3b31d3b37276e46fd066f43fbaa74dde1634f9b46ee936a1a9))))))))
(br 120
(br 205
(br 154
(pk 8 26 0x138cbf13c1215b5fcb956ac651e73bca336521647d8df7b956a03ee09a74adb3166767e0344e49462c370f8b186fb8afddf14da8990ffef035cbe240df5a9dc375dcc215fdcbfad0fe760b9bf64bf81a3ffbd789e3ddfccad454ad8d0cedb97e8fe3f79931ae1f53b8cb6c56c9579dfa4ca4146242e1e3caa30bea73f00859def594b841f0feb7dc53922a158b7c56a56cecdb0d2207c377f4ed9232020fa2af6d0cf44322ad92af1f29224218d80e598c80564efc07793f0cfd0cc9a7615e769390dbc8ca9d5e73ad008ca76549b524ec1f730f1c24f56cee348d28d6c5b90c82a9ce54ea94ef1ad3627d46d59445f36fef46dca199ab31c3ce8da8b94dd02f582c32069b7f24eae6107f1ad5168dc7)
(br 161
(pk 8 25 0x450243309cd5e3580402fe0f46df51ae11aceb4b6887e066bb18515ac0855a9ae5a95df7acd3c3df840aa3172dbd11a9cce4fa626a7a9accfe6717951ba6b9acd8aa1d7453634f74361acd7052b9770d628e78c8cec399d94d3c73364d8187dab13f4bc8fd2721f987f1fcb8fa0de105658e54c7eaf07a8bccc8073f052bbc83328c64f9279788cefc5fe0c5330a35582ffbfefcc9a24d147ee0ca759238dc8cc8cc29aeaf792bd0db48bc023e570aca8affd731aef71ff995e1a240919dd7b86ae444960f08b5cafa90e744a278ceccb028900a5bcca455978b)
(pk 9 23 0x69f8d69b6747da453a6951bcbfa28f8066cd39732cc256698d85606010085997d160332f94e778d03da6d470bfab9a4ae7f9d80f7f0965dca2ad993b3244d307e3ea8c4f6b9bf369f71c1f0f154442206084084c3f5209ce826764ec9f4cc2319cd327736ce9969380984131795da4d257634d1f1b406e56317b3b1a13c25a556939ae4b46be87caf142c368adff2e0f8d72971c49bf3936abcfb9d26cec1fb509e2a84964cb13d3276ae07c1f6335df4d48dce99cae2496098173b8a4ecaef317f0ebfee1e42dfd4d3b236925afbcc6adfc1ab5ab8138b1ac14a9a46e0b1f1f93f2e836ec9ef772cd74994b3ac70887bcce47babce6fa638140cfc6b6e9f43472cad1544ae7939d45fc939b49ce62f1fc2815c8349b35872c6aae0e5d4652f39ae3e27c5d23fa6c14ae2ba6d3c73a617e748ae5564d95c15ee6be5ca67f45f88900d2b7f7de115d664f2a510999)))
(br 190
(br 151
(pk 6 24 0x14c141da9d1af2526144c973688435c294910ebe83c5b0b816ec33ffb9528e54cda0d674a89db3f281a5fb19b5f47e3e050f8aa98fc23ff12db)
(pk 9 32 0x1fe56858178a296ff91794695a45f8f91a1a51930eb1d5e03ae5a668b82e2f1f84a94034549c7e122f52dbc3e5ab6d3c438d0c7671f01ce4255e8b3bc67a7a4d3ce3bc2f84a2c3aeb6993dab6db85fe565699eeca2120f73b951a07b2dfe41fa39536755a4be8d8982b3941d2f547a47c066c965c29a20b3a64529921b3a56ced2e11ac7fa6728b94b9597049929c374809b4b2e134d33904d6a0bfe9b42f726172abc1ed24bcec2b677f54b14869aae6f8825687e64a673ce247cea34adbb1bbf2fd309f464ad0220aa31f31cd04a34cba34aea6fbdce4be2f8266112f99c134ed9d5a985ca232b1cc4ccba515d3b4b95a30dd96c25c21f9852f82e6b8dcc2a2fb5a898759701a4e026733be45e53f75d8265518694e104d5c036a8e3433d3e569235ca9a97348fcc82ab4444867edb4546d9746b7aa534fbb85272bb18024f65d1b219f98e7963746635835f7765c2ef72ba35c293905ca65ccb3a3e16f10afa5f0a536742f1345f97d69ecb2dea96761d29ef95b1363a794f5f368c94a4ed665ea6e72bb1dc8151457164ec8227a2cad2ff2790b2aeb39d868b3c63e394d0995))
(br 195
(br 154
(pk 7 23 0x571171f939d15c914f5abcec9dda9c3ba5aa1916b3790a791f190cbe73361f0f11fa53ca470047e924e70e8795ac221dbc9be559888f36644bead0a79fa7e0f815684e2b01dcbb239af7d73b8528972a264cb01a070953b2eec88d5a57df7fcc9578e8252e058194585b636a8878da61c187e6d0f8170f5780b5c091f930dcfad739c77f)
(br 119
(pk 7 21 0x2df6f52cd96c86e746f480c140473c269f8936ce95937346fc57fb3b33b14b5b69e6615bdab56b6dee430d26f940301ef3fa32ff912cba360189cc221854edab0cb938409c269335afe79a34fee78b)
(pk 9 37 0x1aeff60c960d3d80e9c4ef24301d5ece948e4a8dc15dcade399b138928bbc65db4ff736b19d6b35cda3e511bda95e121413a7691cf709259b54fd91df85f12494b3dfbdc066fcbbba4b2ece57d8301c7e526b8dc05d16d32c8472ff04cef35d6abf2bc676fcef292fd4eb5c4c0fe1a246e423a0fbdc5f977119b43a5289a889f1c372d656c205ed835fdc6b8a3459de6fcbbad67f87deee55eab0adb59c9e1d7297ec730b6d6bf40ffdc578a160ab353af2097f7382edb933dc2109edb11cfc7f48e3fc4df4c1dac48e24071ed48242e36afc0221f233b90f2333c9f71c2b3f7f03f6c2b4f6ad5e36e74093fa2f894ae42b358076f13e4c397f0d2b80f03cce65f12b794d2b561f65ccb83d27af96fce8254526ff3fb6c84a524dff9f486acacbca99268f7d2a27e62d6a7292e496fa3fa77fec1b2e51526b87587984749dad7e602a965d0cc97fa892da5ee0cc14d74823891fc025486cb94ad6516fcc9ff1f95f3fdae1ffcc4896fffabf02e05e88dc96f70fceb0145fd3eaee05c747d0b87829f6d64edc9461f9fd445772af7bad6610dad)))
(br 154
(pk 7 23 0xf7f77ac6e4be8ca0b8290c4bfa9dd4e520398db4ad3fd78ffba6fc0b8b0483c44ea77de23050125f12e522957f27b902c8d8adb192b93c6a6ddf0cea2e4ef308e5b405ba0b35db64f296f8f95a535980d14488cc203b758cda93116db2e5aa6c3e0f81590776b94e09f7186b44d89726d7f2b7eade7e22a7a95f444ae25f17d66539311b6cc230bf9973b)
(br 119
(pk 6 19 0xfed2deb3a2b3cc97d1bc2326139c35342dd319ad34a2cdfa91bf0a3fc985fbe6fb6825367f6ac56e570ab465c8322f126d6f5c28a0a5706a776f0feae79e9cb99d7081)
(pk 9 26 0x6f9aefa1f8240ce7fcc1dbcc2d2738fc7c7d13b61fd6df5ca2dc552a6cae3fad74c1273c253b79f4a6e514a9fec2458d1cb18f8ffa42c7f25a4dafa89ae0b80c543e61296d9b4bf12d77ce8c1d10b9d9fcc2fadb3fed66ee0302c42afb4a4c1996a936de75971ca9027af9ae1f6fc2585b24451f728d37e7da261371aed35e16d8cd5fd5a845fed256c198f9c46656862bf9984ce8097a4cf2e28e526a217bf8937f32dffbd02c7dce4366ee0306b2eda453f8660581629c1ba2e46e39f360dce0cdbf07c7cb9d88405c91448e4aebe091f9d9a29379825e6ecfd0665ddae7d5179bfebfdc3f27bfc7f0fda7eb85346e5717e960aa653ce897f12987de6f894970827be247f2a6e869b435dfebc05533fa9749b40d152b72692bf754990fae417cb2356344c4667df0225890ce55bf1d7ee7d030347ec27d30911344f98d5a3303a43fa5f6fbdffcdf21bdf2e3cb7b9c949af0fd5ed2cebdc654835127d7f579847fba691f857e85fab2ee19cb98dfd6ad7ad))))))
(br 115
(br 190
(br 161
(pk 9 32 0x82aa359adea62b2cbd6af7c5f4bc25358cb0d2d2b8aee5421ecfd425709ef73b5543f5315abdf4c2a10af192dc38b16fc8efc59282b73b16f1a9be24773e46ebe1f977466359589ea7867c5c87c6762b2f46641106fa3f6be208adecc35dbff7a528f84a8a61055dbebdf3a6768402eaff0f74a7eaf6bfe48cd860a2b8b19d582fa613c783fff7552a4ef761b1857a5fa70cdbcddc17053191a9413dd999ac9fff49db0ad868453b3ca9897f561702e2f98c0882018b1aef7510eabdd68597391643e7e6f986d6637d110d28dda900bdd97b3ad7cf7a943ec74eafe923a4f681158a745492582777e8b293cb1a2cb603d41053e4921d3ff2e2efffdced09d4ed73dc4f9daecb61394b3a6ba2c8cff05b582781a257533915c4cc2512885d9caf5165c552fc4a5b19aa92cd7276c31399ce5ee924874c33e0d69e77e279f8bc023e0fe295a3cae0aa9e2ba6ee587f1987f428b04e8cd6cf21448532312a2ff3219c7c5541944e53ad8cfe4f267d583e46ff308c82efcd)
(br 171
(pk 8 21 0x139bfbced6f3dbea7c151a09b5f339c87d424f86e7f978b78ce7dc2322e2d9ac17b1e7e468a45e8d50c7b5f393392fe74a66302a954c0677f349b1f9d7f8261f320fc3b1e0a9f192b8278e6749a67c83e0f8950d9fbc82eed30d91f4a7912a9516de09c3f8cfffa01a4723cc7e57731c6616cbc28c74cc85f1a79de824a3ca4f635b7ab32ba2cec8d9f2085e107ca292d1ec3294fa338b)
(pk 9 35 0x135ca0a525b0be39f2118a7eca9d0db90c364a2b512ee02c1936292c8279b58e47337ddbd3cacff9e430d9c810be65f7bbe2523e7f8ff1906c30e5d93565b452bff37712a9dca0904198ae071b94cec0fa9c0aa52f2919d0d9042f2b1f120cec0fd389c3a53f5259ae05ef9ff8d86b5a5f0a79aa136957fe4b451cef4b2b78dd19b0d6b8b08261f95ae346753b08c90de897e7bf0f966695cc71d85e1d94a84c2df5ac53169dd794e33b56de82b17aef34aec37649d85ff466a519e345357ff8ac4e521fd7cf7579499cc3131d933b9293da27f412faee41155f51ac3639487cc275cf853a29e2aadea130a2cf63f4695533be94c794c0f96f1a9c79d68b72a7cceaf0544de73a05ec60b9a5902d552dbfc6e09d133b9258eee58d253ecb804cbcdddba5b47744a4aa9ef4f8ad42592bb931fd32674f265154c1a0999d2b757f95cc9009040cbeea69f034ac13293f0826bb0d13639d74e2ba2b3a46dae7633b3b160fc791)))
(br 195
(br 161
(pk 8 22 0xa2bfed2b9dff681950db0ca5c886ffd6f05c4bec9ee271ee9a196d62d82b5c5b0bf025ec21eeefc328765ace47fe61ceadec0ec7e2b193d99dfe4d6b9ac1f76984270bc0bc9aef37ffd008bce5f14d8ae411915f19f4e4c2f335d5e2e5be241f917f9d0fe3cfb165198c28cfd1f422d825e29adeaa344d3b3093478984094d108fcc524b011582eaf44ed64dff2d61f1398c3f6b8df8e83b578aad17fd38056f8b0d)
(pk 9 39 0x29c6b9bee2f45ade0a65e9c8b77a9dc3a839566ee4d53bb2f72ad6f0d1cafc9606887a80bd55f09c0a13bac4d4216dcf91cb38418f1bf3ddd97290a9c0677843d4a7676f4976b2ded712c5fb9c7ff23cc65bb5bcc68fe133dd842fe9d1a8f3f9b88f4fce8a2570185e1a6eec71ba3c1309dd99a419aedd63326746441525ad37cc199fc66d120ca3924dd3345a35d96753b339856b1596ebc2fd6f79d1292b8a44e67308073a4d21082d76be1099764012099d9d5bdd4427bdc8fe7bebda662b5acf63efa2683e7e4210ada95e61fc6accb7c503a8a83fb82eecb0d5c3f9d98ebf15deee417b186990ce745bd3b067ee575ac3e5bcacbf4f0133f2d9ad16638754141c4a46dec7dccdfc969d948fe579af88278b26ef48ba1286d613f9cfe339d8f084c332575394a1be432143c4b6f20364933bbeee35bcbe46f9df592e774dacc082f029e25f0fa36e71f96f18a59a257d0bcfe3c59f92bef4f3f100c9e5663798a4660d7ac0b955e45b52d173b80dbd7d7f3c8fc28a49e25452fce5e4c8b71604e9f3b20891feb6b584ee73df0c20813ff1cb5c6a84c24f0fdeec92973b1d1b015bc41758f083e4f3098ddf59d5787c3b))
(br 114
(pk 7 26 0x164b75aa76be2b37de28d884bcbf36ad647ff9d5fc5b33b929c444602410acc215f433bcb7ac831bad613a3e3b02f9409677f84ceafa5b0eca439ad7dce81305291051efb132b4276ff985e667f1af)
(br 90
(pk 8 25 0x3f8827bd794eb5af8c95a56098f0418f29a0d6ce5798268d9d8a546c3e17dbc45e3c3bb953e9ad5bd6591048a032b07c094e133f8d79826104cbefc5759764237b0779f46523c3b11701c048330b5627c4bb45689985f5442fbfcae1fa5f01ad3681241af4ec5b46d3b53538d641b25d5492fbd6f57b5f0115a2610cfb96d61a23fdde617b57149b5e0385e7e1f899856b2ff23e769e6ac255e17ef95f5b9d019fb80ec902e3c77ba9fa9)
(br 192
(pk 5 18 0xb58fc6e12b585bcc155a2b0de0edd543f5115facd41fdd1b70cc3f8b3a324ec6f1eaf)
(br 66
(pk 8 26 0x2b868023e1590b9d1b0d683ac849241fa81fad7f3f0fc677023f95a263586501c0bf1008acb68d209e605eadf418419b3eee72643f6f81a41098208655683f074687eb6a0820fbfc464f7a7d5193d149a5635907df4d8584100c3e7f1e0ed5a6d35dbaae30d8d70b00ebe838416c83f9a8ec15ce0626904d6106cc0ee825684cdad549b1e0d6b7aa3514766d4d8f4fb56a0a6ce55ef5ad91e649f23eb43f47661117d6fc57f958ad0b01c6b41817f12f09e04161ae3f3a019f10b159b51e41a9999fddf0c3d84c7f672d82848e4b71a2ca367cff2b234e6d60186896c6fd0858401c492f937fd3c7b08222b627cd15ad6610771b3fc462613e2e74d7fcc7fd31fc78575f3b)
(pk 9 32 0xad015bc820352ad94d3cadf961fe0c4f8d8ad60d1b27c77f7b9c6b0ef2dcb6adeb3f3f8273ede87c5b5906b5b22e1f82f726d259ae83ab96df094faf775aa88bb7a1f20ab85e9d8587e4d80dfd5515f5f2761f95d987e15811bf070b6be20bd8ad3f179b5afa33009043b3eab5fe4b05e4105259851320fa81c1075615ad990ada672fe359066d1fc0f86666a509b2d86bcdf54ae50facd3e2164a82640a09209582d984856b6adf54a1fccc2dfc4df7158c8284e19876f19cd6269062816b587d5ec93ff5f0ec7ac7b9042497d0f97b7a93a34060ed3eb361934a0adb7e8afefbb85e164f1ad6fad0fe7213ee32a7568f5bf851acea417ddc4ee0353b80ef64ddff88fe2697905bea095520c6e2d9f87c1b1e0fd6c1536af0beb5ce8a898c95cd582c833572d5317864a7208ad6cc3571c86bf8b6575947ee88fa229e665bdc92fe2dd1ac0a5b12af35c3296ef9353b8b9d)))))))
(br 110
(br 190
(br 151
(pk 8 25 0x79851a154bc17aed6afdc0d11bb497d375f3ca781951d9b823eff4ebb67b8f8d3ee8ecb6db3ddec1725f45bcb3c48cbdf19dc806cf1c8be76eaa773dc494ee3da3b739719772cbe197a66b1941f5847160373fcff9fe233909038bf54cffc83397ccb2acbc1aa129c2e8999767790e8dcff0a660f85d2f90d0716d9fa9ff3417d841d75fa17fb89edf054f9497bb90ce4450b2e9c05d24f1764ea17196d3f53422c268b8ff737613fa4194040d8b799814ac8bff00f45c861e7b9ae4fedad)
(br 124
(pk 7 23 0x277124473dfe696700fd5172019a39a8d4e3bbcf8e62c731303ee7dc9f6797e2ab76b44fd6e315b8fa9e1b1d00992a2f3cd749c1a5f83b0e849754fb9534adc6266504243e866e9a5c80c52b40c6d995303f9fce4f0c9cf34ae595b367c2ba8cb5d5813a78ce76ac2c27708995551406f3874049489a6c5ac80fa90ee0edfe2480c3a258f)
(br 223
(pk 9 24 0x41ed15c5f97732cf7b8af4aeafbc91c76d304e416770cb382709891199636c82c27df936888d6bfe1770b2b82eed052289945fe26a8858178e52413fc132b02decf31319f94a3da36b4ad7dccb9904865efa5ca528a593fe2e99458ef765ca4a66489ef1ae4ff1929116d9968d5afd008dc2ad9ca5f7127b80e907633a924c8ccb30802ce617b9979e28e5e9c5dc1dc49489c12f665cc944a5ee6d0688c75563b5c12673d8afa84361765d44a75dca4cb0acc910672e13f4fa090b1d04aedcaec8c99c6fb63e1b83e243a89b7df54427d22504e97cc22be5512f83a3fb60ec698ed4bc1d9eca2b60934110712dd066c752ff8f28bddfeeafaa62a827d332477691ecf7cb5aa99776aa9e797b1d7cb380bbb4be3b008043af73ac2fbb395111e9468f8a51af9e2275bfd27d2a65cb3ef678511fa4d39e1f3d99008c9cac8275329893ca88f94e3a2330816b5758e4c21dbb20e1f3965d0c1d6fa355c65a9c075affcdad)
(br 205
(pk 8 23 0x8d07609158bbcfa94cbeae5ad41315d4b35ab208b220f288b20954126403cccd13c1313bb9665f2ba269d809edf7a9d3f4c0ca2094a0e4d2b06633ee690c8825e2513fca7c151ae4a7116598ec223b4f155f78ac5732e7c64a5b51a5b21427d35af516464cb522b93cb59f198d87cbc74d1a634327d5c657736b47237094765fb2e45f741c0731d4a9c52e96ac6ae940816cbcd19981535a02d6b3e13cf888ad1ae58d84aef31c77118af2d05117048262be702c6e5ddab3683ce55aa50215ff3d4437346dcfbca0e5fb9c474e01c64771482528179763119641a15f53de647c014d68a4513321b74138fa4420f8bf4fdb4ec1d979eca4c7418f)
(pk 9 30 0xc8f336b403904df6719d13c19e55bab02dec178998d69d81bdc19a3ca0a1b1c26615393d1a4be03961b113df9b607814ec2f2b209962dc660fa89944c8d9347eb41f8a092f2060f88bb2a3ab0bc2a81d8ed20ec4601d84d641d9e69ad291963d31641d88d4e0cca50c0390dbcb565221e52b4a71f512ec3ccf6a698f0b80483efbb21d3727d5a0bf3cf6bb6acddcb632177f85ea773cbe6e5335393f5194c64b7344fe799e6718654d3e03ca29f06adf2104231289b6c4484525dd9255a0e03aed162b105131132cc2e50beff3969c2679104138e9f456adca79a8c9a7920d3856833484c59f715a5664447cc71e91cff3c9baa4610399d36b417c740ca6ec76d8681d555c59a6172eea52919656a782dab7f8b65e862367f9472da8ac55f221ad6ec2332e02412793e279c129f53b95ab6d908026ee5f99ce44665ad553fa4a7d5b9cd21d0f7288a88ce039553da907617d8edb1f1776d8bccb8994424e53edb20ecb56883bbf70ddc24847c9ecb23e756d8693dfe0f9094dc8338f879c8344424d97ff3990dc120f53012d8c979b65507597ccb0dd4bfc2f5a94d6c7fd)))))
(br 161
(pk 7 17 0x1e20e1e72fbee395597e615086eef799350dbcbe558905c9d97f44a5fbf02e2d245f052684812823a146524177d7b80bfde6d6692922b5ad41797df94fe617f56066f217c143a616ad6b0781703bd828c4e5dae3ad4228caf8bf839e7f483f945944821843c7441a841dc2ed704e2315bb2ed017d1b83b4fab037dcd3973ddca9)
(br 151
(pk 8 21 0x1ae83f56ac042f9846e1dd2ddfa4996613a48e8331b9d43421cb8e69c3fee0173b8dcc2721ed2725f8dccb53b9dcc2b78aea3672a365c3ae93e5f44f135960f0283ffcef25f3dc4efbd241391acf11ff8dc2f92ff3b9a483a78f83a6be5c0f09d9c6bf91267821f7ffdb1843e7d1385c60c3e2634a7a37cd1bd4272fcab36a26cba9cce658b62432f819070d1197ffe65c94755b36f98350350b3c09fe14632f4f048f86a15985d905e87724ce125e75f302d042f8d36dee3e20fd4332ff4c786d17cf30bccb6fa02ec9ae89a788c3a7fbcd136d87cbf2b8ac46fa1a75cbb567584e7207)
(br 166
(pk 8 19 0xcba789fee7b032b38aca2f764a6cce3e0f995bfb54e10688419b28ba9dca2efca245c8bee5055603891e441a27f0f83b639ec64cf11c77e67a13dcce3daafa82367ad177df9b5d58ea72ad1617d13527699c4277e6d3bc17790eb20a90dca71c0f5f94e1b26639a55653f40ec9b108672edaf235997c9694522716034083ba12ac3311c55fd6388b7658e321a0555f5ff20d832520fea9d9d713f3)
(br 171
(pk 9 26 0x4f04f971b8841e1830ff7035aff7eea3a97dbc1d03a0ef2a53ef99ef4ee1e91df417508d677a9e0e06ee9f5558cc3e0d107eafbf539a83c6b33b9df4103c95832fc22e83b5ca1c93fc0e037af91e2cf53c9941759eef20a0f7d76a8506078826b8ebd857c3a640cf38494d828bc8fa8474e3dc983aeb339e409d41ad330197efbf8f20eeafaa1f7087d4ab7b82e5f481ef33acab0108cbf09c7c15da1dc56ea7b23cae0aed1cb2befbf41a9c3a8b0cb5c508ffb8f7ed218aff52b974222e7df85906079bbcd16b20fbb5d482792afea91ee1e67695996c0f7b93da4c8179335cf21fa707fe907eab781e7584c75039e49be83c138d2949ec184fe63a9197efa0ffb91e832c9ee133a8550bcf0e58343ec199e6ea737735caefe4791ebf2c80d115ff3e70f1fa1f1d1ee05d464ce7be9cbe3891caab1d0707cc743ee2aaf139de3641c4b364be5b29dffcae058270795bd54cb7f81eb6fe07e411ccbed0b6cf3550b9d2d52a6cd7f1a2e348d81c8a4ff200e7f0f524949212384d4a1f9e691f7694b4273c98eb9e7bc986990951b27b1b3ccb7f9ee6413bfe6c78ad8cb1d14a0fd4ab459041f6383cd776b39a59ea52cf9cd)
(pk 9 29 0x4d76d39ed130be8f0ddfd4265bb2617f891c65f0079fca1f218ff41297686fee0fc791f4401ffdda8d0fa8f9123bb544d6b505a7309b6effa8a6de479476cc204b782bb27597e1d3235dd59ccf23c7c27277356ff31b484dbfa60dd5e68399dddcb3bc9edb05cbf64842dad23fbddd24bf36a9ca71905d1ae7223c7babe99e9e3a75d2b5c71aca728c5af9753c8756ae7c7236331ab4978b627bae3d1233026ff7d5ab48a3ea7581c79f96b80620baa918545fef353a35b73b0dc48e67c6bcb73897f94cbe3acc85613289b4d77f978f336a14f28409ff8cf72c75f691a48e88edb2952bfe330329aca17f841ed28c374ecda0397e7b19c91daa552123fbb0a34ceffc70af8cff951a5f3082ea26784c32a47f20e6e6151067ee22f3c8267ea33d3d47ce68467d3a82efa476f3094ef784735b62103bb53dd1e2be6137749797ac74252190427bdf518172b1efd441098cee86c50d17599c57739d6f2cf25f3389e4d3ae394a9dea309ccecfa201b2f0247f98f878a76df536a265fb5f51a745befc6b0bec1a0e6d2fca2d73bdeec73accee43613b248c9043a610dd9cebfe217d7672e01e1fc71ba92ad3b93))))))
(pk 9 30 0x2a30fe32abe58ec652d5885b6e74ca3e3968cc9ecb8d60357ac32b03587ba63257cb7d469355c970bc31fe97b3cda0d17e1dad50482dd0587ca63ca56ca840f5784f17d315abd634512b9ca14b9ef02f5b31e25ca4797e5eef5e0b3aa5c72c0c65ab872f3c8fb789aea83b7c24dca1f2224b8e95aa2220b5bd1e1a2b57f971caf15bddae476a8d6adedf8cb8d2b409d97c1eed515bfc9cbfc69256c7b97e8e67c3de0d794ca25fa3bb8927b4795d8d86090e8595e9309c1e13f2ccb88a4d44fb5e0f25f3a897691896fae411d684bc496997a5197fa3a78889c9e59707d4665fb5869f5f837a207d7a4dd5e4db67569e42488078f3dbdc2308f9dcd08fe903e1639c7c4f9f1babdab01d0824a63ca115d2e74cf2821f109edf2d5e3ffa93b84cf4b755e83c4a6af3a675772c826290657369c85))))))))
(br 140
(br 146
(br 115
(br 122
(pk 7 23 0xda09e6bdc2b56892daf294485b73664b4b2731bef986c5eb05814b34f9b26ca387ab0d7e93672c39c39f1f53d1e6ae7cd659fde1594b56b756b554e9f2d97eb78495f0bcd6dfa6533e97e5f071f4bbd35b8bbada5a17ead9e17afc44c20a5327b113eccda378b0c8c62d663582c4f9b7de4a2cc4b869f195387)
(br 120
(pk 7 27 0x5e77e5b6486b0275b9d66fa1f53b565f44e41f2ddb9ef3e6c955468e4b34f4dbb4c25551a5b4fd68ac64639909df4c2e72aa451f795a9118bdd6e02f789e8a0305a3536329f79122d4248dc174424648ae5ee03f89b496d3)
(pk 9 31 0x28bdd3d6f0f9340447e2329f7dfb9cc5f791698dfa9c76b309f34d67c70c723512535245dd0bb9abddbea662d5cdb1c6c36afa0efa0b25a04f796ab7c54d9177c25f163f93e2f2b60d24b25688c39ef7c54eb58a5209cceeaf18910946e68471ca55be88a17d6eb270db4b54fa4d4f6e0b97146e61b692dd46d6f6380cd93decf72be2f3363386d9b4424f78a109c322c730eb56e2f529927d17eee1902e2bc812e6f72eb7c42fa3725a9c5ef7987ab0183f3651b730a7df7a36b2bac3141df14f88b9b88ca5127353beee1f11179ef4d9ac1923ab7de7bc64ab31d3d42358def86e6d27648bc9b7d63a7feee3509f266e2788fdd6e2aabce7195b898a27a972b3cac05a1cb2b7f94f86733158bc6b5b1170d3edd5565316ebef73b3c9ee51780df11598f36124b7661c9d714c757a3535a9c59e71780d9eb282dca9b0f96c09285e0b3ce1fac0ab347a6cb741009afb24deadea702376ad8e7bc2acd0e43cf80b36b47d4f59bef2cfc84b0e49cdf7c612df38a492f158dc1da1dab4d63d30534df4aa8dce7c74f30a9d6e6d50a1d671e5ba3c092b9af2c337e1d4f145253beb0918b)))
(br 127
(br 122
(pk 7 25 0x3e34e5fead5b91b6f37d45bf6aa0eb7d22be6a53dd36ffcbbb7a79abc2af46b158062aade7d4f159cc78d262fbfb5fee11ac6a5dd4a7214d20b7de30917fa0ec662a55b29a6e78fbc4931d331c7d985e83872f4becf8c7eeda05d4a35679b564d59286dd57d3126fc5bea0a3d8d9e31b3468bc6d25699b)
(br 101
(pk 6 15 0x1f526db00c9f0e27b64fa165d4da36a61f1acde9b63e659d6898f6dbad2b48a4cff9a0b14a6534f01a28965e722adbf1b85f5a0ad3aa21f6c455a0f4982d09bec73ee38d)
(pk 9 31 0xa2ff09f15f2d5ee1728fa6ede8f076db2db3cb22df909f14bd0e2bdaa9ee52d90d0ef580c6e6d3518f4ea30bcc76214a20305ae9e58e86dc2f6abcf39ba1f6380b63dbc43031782c78777a7aaa44797a6ca6682a96caf4f8a622f4db195f70b95cea8c06cf253e2876aa3c4ad9097b27278df352b64f0e6f818bc8fa61a853eb118d79146a0baa17e2fe3cc5f41eb7b7ad5394f6ea2b3c00dd17f81853fc15f7a95da6fe1c6122420e5a7a1d8e27ea8b6448fe537429079a62a748424322854d96cc4daf8a854eb74d5a86dc6ff559e05a65908617c88edcc391ed5c65b959ced2a62be50d94f693167bcacc8fa53330a5e536372b9c178413f4a9688adb6ccd8e937299dc3344f18e63a4da29e96780d5b32965cae75990e898e5f9b77de45f9b4298e84c70ea48a595baccaa83c56b7b859ee501948bd36d24a31d6e2f8f0869989b2594d8dcbaa567894e4147c09e44b58eddd2594d6780f218a0593fc877ee55e5fa1cda935d24e842f818d)))
(br 121
(pk 8 27 0x6bf9e7b128869e52456393ca63dca52d9db8c3526450dd82916d8df56829c9ac3a348a334cc33dd469ae707be32e9cc7b94964305e9f8e3c86b346a1cc58ef12c8979d36396f588d5acf284dd6e0aa60402d4af77365519ef4d8dd6eb3119ec14e71f4114a2f3c5b6c937ec731f1db914d445f794d48dcd972aa34d914ad1a9ae719d524c4fc710dc9b45ead2914910ac4fc7aa1288b54e5ecc74b9f)
(br 124
(pk 8 28 0x5b1112a8245450efaaf278492da947be2860b094767b6d8a58f72b564b8898bfd9e2b61a1f9c2182c9c533e684a6a6fc8b9249a6b926cc915e67d4c0327817cef22b3dbd65b2e98445ab1a9899f3e8d7fb951534121dfcd4f46a2add3e2b930471e8715adee50796cc9264b8c15a4c9f3eff46992154534df9b20931114d357fedb3cad9cbce11a6040b1e258b)
(br 78
(pk 0 0 0x0)
(br 112
(br 122
(pk 6 17 0x1174d36a5a4d03572dfe554e7e2c3598b3726a535b308ba269acdbdc289a32385be979552d984739316f3dfe3736ace2c14e4bdd26df3d96e9e3)
(br 171
(pk 8 27 0x738a53291ba6de5be32b0c8d7bcfa550be8def497ccb666035bc998f1631ca51d92fb6e4cbc6f64cac4ffbd3473a7b6ce46ac79e39feb1cf69bc23b64d9e64232dcf11f2ca481b6785d5cb4d61b6c4215a5f05513f3a7916cb3dca41e736d991440eb7476f8b9a63941d4eedf5b1f5ce8b7b808c9c9c35a73a6215046a4f870fa0b146adde80c91c9729cd43e91aa4e5b708e73c6b399da216f83d9e5dc6a72fa5ec315f41ca49075229a68a86bf)
(pk 9 28 0xe61a8a53525d6561b84b656d393dc8d9a60b29e302afdc7034598db6dcdd3383c3b9cceee05c582fa326036f75b8f96060b88f1c14630b6d027a2617b916bf7292f8280d9469fef2980621fa53a8c98061eb77bb646aa46fadcefd23e9f57fa54bdd4ee8a732ee0c9ab957a6d3702c0f5141c3b292ddbacf109ce92de5981fba1863d31797725af9617031db6f00db29a5d4d89c03211a84be910a9dcd4600e4c37fbe3507909777ddb14815f6de1c5bbeb490ff86a0f72ff638ad456e03d2a7586698a10afdb65bb696e934561acaa2076da6c8545b19f4bcfb4c1782a956e2abfcddd4f4a78c905d8e9e679a01b73b97ef2cd15b60a7b2fd35ce8de1116dba6d28d885ce36a5f4690c14faa688ebf29addbf5212f879c97e675db6dfe17eb4ff87020553108d5c20277e51f717e325d4d984b61e7243ff91)))
(br 103
(br 122
(pk 8 26 0x3df18aa5b018b13f3c458c8703011ca4896af817ee05cd3ec9817bba40b2f088a3f44e35b245570add5adf833ee376d3484845cbd8cbb8d61980b22ed62084bc2f0f72a9dc262d59b6d5fd1ad6f0be4c2fb732c76d69efd1b10bef2232f736a95cc930917a9c44cb07adefadd43adc670c45db8cae82b9ab74fade5b25dc20a0ccf7e5259398c9c27d4f1bb483c5bad3edb85f1dbc36870dd885e6b3df9b3166ddf1bf17b843eccac96fc960f2bed5d2e4ae5b8418eea796fc21165949d518357cdf80ecf57b7cc6b4f8fb9c3ab3d614b62f63699b)
(pk 9 33 0x70fd2cb9d08e658adab4760ed92b33db3d365b7dde2aa363b75eb37a972903845f57dbf550c1d9ecf5ed96c9f4b951fc49fc7f21e65add2cb3d3ef966c9749e35a1be2125366fdc2c963819e443066cf21c4e9337edfc69696e4245f8974098f0d34459ab75bc069f2f05eb7a7cba861464930166fc849b32b3219972d6e936972d8248cb3db70e12d35eedf57b7552d897c4dfb640987092e5278bedcdf0780c964d93317dc724df44263a7807ca9a0665f991bf8e63c3892a403116fa9dd8e5bd8a6ce429f42fb7020143a685f5bc26b748f889c7285958d6dd385f6dca34e9cbe417a5bef27cf89e5be89f44d683b5bdfae53bf13e96db33158d67096d3e636e013e894fd6b64d59f6dc13dab208cad53b496d2cadcee537e7d2ddbd9615b3cb6e7870093e4ffa93078335eee5932dda125cf8ce100a7885346c80a5f37af793ecb2d96e22ad878a515d8b))
(pk 8 26 0x28809896e3bf88e7b7faec73628393c3cbb8370f5f984108d3458bb2f14472ee062de32a96de1556e8d675d14d86b733b354c37dde6db40244721fbd1619d2d569983b0be35a9ceb4d83cd2e4dab31d75b3b1b90c620fb728e3f683adbe35b0deee55f3b0136b1dbf289a5e4eba55bb1cc4aded522be124029e393085f41c42ff13fb4bbb77ace73b4545ae842730e34b94517aeccb79309bf0be52c77b98744466c86589db5a6ebdd8ef296a2cd9115f2976cf876bbfa26d2e83d669b1b5150c1bcfa88429e7b7239e130ca41f1a5d8132c119ec2f93c96e5450729b705fc793))))))))
(br 122
(br 161
(br 111
(pk 7 27 0x1896c6aff0785190189faacf75058943cb6780c3ab69f9b0ac594acf0cadc7815a7950bb181e07292fdbe8366732c9662727bc1e759c2453e2fc086b9b53f68456d9e45ed82b2dc30ab8e99c2838a93e4a525b6c653879b7451a2cc6d76327bc25cf391ab4a94c27e5327eac530b36ceda6359b3952807d17f984e74a7d3c55750ab1e1ac9f8c0fcf15b5)
(pk 9 21 0x7c4e5fe0bbe9ba0667e64cfd09df798432f12d8ac9e5e6798a881c2f0b12b2718ae066c9016f4565b1a9849e8dc7eb14fce7c8f6dda88da3fcc9ba62ceaa2da4a68bcf0822f692470512fc4c969c65b9db4d9c637bf4695c6ab32ee72d28ffa962d9b664b2190a532cf6814667ca6db19d5028fdf11d6d54fd312e6641d889fd5fa698d0fc3f4f4f894168d69c66931f68cb9f75313ab97d27e36d4f34472905df42fd262c7766dbe89576c35bd9f161897fb675bea9d6a17d34682c780b395716e6ca7eb1294cbd862ab165deda3c5732536d96caf8f843ca69f6195d1654638f1c8d7ccedfbc8f9b1adab6aa1ccf39e90e42f4bfe6876ac7bffab309ddad5a66ab0d0e9b355365fb9592980ec3317d1969179ca0eb39f1e6fa592a83d660b96f012db3f335db56256943b0cc316798f36272c9399da312acdbeff96ff1dbf2fab48c9072fde67b29196473aeac299e17fb60396c0635d300e5fac91f362520e755356c9a770fdc984ae87a74a8ca7365947845ca67c8bd50fdfeea14ae61b568f2b991ac62577b2a7c5661b6553f25fa60559129bf27ca9c93f9e6d9a9da4be0b8ab7acf07625398f2b8174da91))
(br 166
(br 100
(pk 7 20 0x3b46c412adc2cf7dfb61b097fb7c1e05a3b2adeaa3f6d76803f0aeb49a9174f81d9ad270dacf499c21ec3011c194eb115302cd6059042b3e1d86ae1537537db75693f86c01eda077996dee5581f1d888bc0ec15f78a96cc8e410892c256edf7def76998b968ed5e5d0ca1bfada4d52717a00e45bf)
(pk 9 30 0x3b4761552bc3677736b741e93b569331904d92bb53b3c25fe619a93b2eaf566ddc3f88b697438b71ae115eb56da22df75311cb269ad6ef3082964dccc1e5d6e9bab64df585015c33330a05c965e692fe261cf95f7ad9e532082ed1db7f87f12f1cb6c36dd590bd26a7d5e935970ab322e11d955b1acaa8b614fc29a6c6b059a628df8866ec5b9389dc0aaa841cf0bc3c72cba57cdab31fb0dbb1e16ce116c4429041dd982602deb951e93bc36566d0e17a22e6cabd2c9ba6eb3c2a3b0793de1b49d1b2c95f28cdc3059262cf08bc9e2aa36fbd5eadea50585ecb41056e346d2d8a882649b1564b2a225d7d9f1cb1b51e9b4d499b232fbd4afa17a0b104d617eac8f3f353e22ab70792cdadd52be97576d5aced4599ac412cbea34da1146c5e396af67c7e26854fad852f09f8ca3325b7a229fa6233a61669a78d6161a8bd66f5abd2dcb1ac5269808e968c98fc419a2df936591ac23664b31bb054bed7540b26d30669e7bef6f414a5679cb2682fc43969bca2be6a7c64ccf3058cbe25d0af95f46a22f5e94a939e20f46d920b3cd5f2eacc6afa7dcf786c047c315e9b29a5e0b25b6a5d25808e396eee2bfaa5312c2d04df9b08cfe9))
(br 100
(pk 6 20 0x3ea4c4441538dc96524dfa1ce6a65b17877485e3bb9a9f9078f4684905c064f1f8de0f0e41db62fe10fd64cf9f03ba41d22eea04734a9239c9844a9ee411ac49ee0b6d34cb5ab)
(br 117
(pk 4 7 0x899a6bb5284bcff3125d05)
(br 171
(pk 9 39 0xa89e2da2cff3c251fcd690df01f96ee59efd836490ac497b87adc0d8b96eca4c423266954f88fca9ef1a49373d3d9999f1b53a6585ec68db3ca09f896893a4c91b5bf98630f4ffa22cabdc3a20a4df5e65b476ccd4e99641cab5051db0df44101cc9ed7700dbb41eccc3197b4cd32a777a3332f234c3189d3c179042f6e9fa5f49d1b2aab55666b30bca88a9d32c2bfe2bfbc45b49965544a7bdfe02cf2dcd2945636939f71827c5d3ea41c3b375e23cfd86c69b3513c2647c68cb3b4ca361ff9997d1a020fcbfa69e938658e650bfef29d2aecb625f269949d9e033d80add4a254db54aa8d4b6bb0f29d9b0f84151369afd27115da6507a4d6ec6554cb7fbcd4aaf59e8d826f72f08d82d3df7bd62a2aa94f7a4c03c3356eff7999622939373d5cb5d9551a8267e1781894532b366db558d27115d996ff1ab87ea3586b207f3461b618cbcd8c1eb76d9864be04f7b3d3d3298f7a1fc9ccb111cb699f)
(pk 9 30 0xf30df7b4c049d26d45b187a6caa806ed59704cc3c056a5fd32db3dca32c365f857631930cb1895a526b5a22aa342f51613efff9a0b6134fd31936bdc976ea344a9b59d3a6da8ba82eb7a4de6b7ec8d49949f02744bf317b99c621e5d6a993a5374cda05c740ba9c4a524ce6ddf3094fcd6e05ff65d775e2d5a43b4e9388464ecd15d974a2dab7117fa4f5617845e74ca849855f9fe9317f6aec9771a57e6199634d82cc689b7ab349885c0f1d759ab322c2efda0b8c97405d2ff522cac0bef80fa20384cdbec9aa9b139459cdb2081ec40f1d15527356ef3a603f48d6c305c5620bdcdaea9b6305bb26718ffa4eec6dcb89b6190975d5ba8b0eb7cc2b77984b972a9e3aa4d6ebb4f20f454e22f5bcdc2235996c0393c0f27d103d962aade753201ba09464ca2449974bcd6edda60acb9f8ff5b8792eaf5ab19468afd01e625e6137ef71072f0aaf46d252ee0ccbf09f4e2d86c6358f))))))
(br 114
(br 161
(pk 9 28 0x7e12cb8b7a6c30f2cbf79bf33c2dfc36e0bd3597e9aa39892db56f353bb1cf83729d8ad34caab0fb45269ed0bcfc06cdddfe4bfbf34aca8d49c7ec3454fc385e1ff9b482e798785b0feac312a1c3313cc5842373f9ea744a4f33c4a4ea8cd36f666fbd1a4fad94f858e840454e674f97f6b4b3cb6dba62561a84c2d5cd017db10f5535ab632da848b0ef32289f3e9a46604aa94fd6366cd1a873f619844ab20173ed5db2ea70ebfdbec6fbdab6d96c5385d43d402dfacccffaf30bde6c4c2c32853fa50e25af10c07a7cbc2ae4887159e9a96964cffbce11249ff89ddd427d26f6adc3ab7b56e74cfacf876194d3fa4c23ff249d3edb28564030e2cbcf2e7501b2207e181eed6ee2c976e799b2465d4ebb6231ed33e2393cb25e2ec9fe6a176aee01b29b62c83faabc27015954447fceaa10bfca7c3b34029a9f1fa1e98516511f28a59415422b4f93cb696e1853e7e22d8c756a24f79076592f16e9a3c5b1fa9bc95529a916c48119387da2789f860a312b1fa98a65ef24f9f0bde4b2b6532d8963e694d153e53a4565fa17b06af4c2df01790ac2ea95)
(br 171
(pk 9 29 0xbc453f2ac357964c8e128a82d5eff70c3a65055ce7590dbcf1c424be0adf53f6ccb31d91c450f4c2368b9e9eafd22784d1a478f1164ab7a65bcc469a6570826d2c343ad8b2bb0a84e5bfd2796f1c2a53c7f349d8cda4b484245b6af7c94c1338567544b13cc36a679ef586d265b2f3e3fc13295d997d8e20a3d268d99dd54ca9fe3f4992380a36f104cbbbfc044a0b4fb9d5e89ff789fe4cbe79c329904a71e2fe4c3f359513854b254084912a656357a93738a6171e2f5784973a335da6557a252ca7955a58602d3fc89f3e358b7998b2f22b09909e54def04a9ef8b4817a79e65b851b3532a2be2155926c79ef7d296ab6cc7b71053ca76f21b61bcaede60dd6e4f47e3c393e15cd797de11484eb793113850ecb29a6b0c452757e946f69142785da5444f8f6d9a7b42f4bedebce98529ff123ea311997b4b19f89e3f67b4b55b6ff738113cb86c2ecf6973aede66b0c1346a7c3c27c553aea5b066871da67adb6ccb32f8aab7a1cdc52e7708aa9310bb5bd731b315aad222c74c4f9f4301ee733dcf27d25902deb8d478893e55c2a62de327c1274809f89ea6d27bd9e9f29f099607c6cda1)
(br 181
(pk 9 29 0x445be53de4b90d27e4ea4b5eb02fa75a7c6b25dcc9ff32373c9fe76a9270a444f321f3425d0ad426e8d92fa409a7cd9799751b51756793d2da653c63cd39754eaec9ef330db545f58d9effc71f779f8a2500a7ccfea7e0294f930d77d5147ef3172c0ba51b12f3cbcf58efe9a7c7973146eae13df9de448cd3c63b3e7f6c3cf2edbef36bcd8e22148ceed651d478f10ba9c468993dc34ca74be13b0d6573b94c214675a26ccdd909d4e8402a71e39f6ceb25cb661052114e13a8ceaba3253f423fff286ec14d6aa8da5f12b7aaf4082cc20995573bb2e54fa20550a9bb4e79f22057902621112e82e8cceb09da69bde1923f455945e07fc9e21293083a16a65d51cf09e279311b67997cf2d4eabdfe936660551aee3668f59cc96d5a62f63bb4ba6c895e64f66677ec349a0db4942a214da3f27fe9a52e3c8ebac0b768fb7)
(pk 8 24 0x152d4e2aa16f4a7253fd96509cb0a9b5f72e65dd43a3749dcc9714fe4148834fe4c444099f9ab1f958132a857da0aca69fb254eae536a789e099b842511551b056972f693e9a7e9dc0d3085ef08d2399cc20bbfcc4da788130b1f987ca5ddb0569d1a257093da68429f0dce251794e563f46cb65390bb2372a4f696de78ec9b542d34ea6098e8c3a77de0b4473c4ba6fd8e65bb5d91bb4b6cc3a2023f70e5e6adc2ad28d532993094545e93538f))))
(br 154
(br 110
(br 120
(pk 7 28 0x2783c6e1b94a023746b94da6165d646b07acc67b41262395180a950d2614f971f195996dfe1443723905adad0930bfc6ef7369c83c56d5a6b7d15831ad1b004dc25bead49bfc1e9ee549cb6430b0a52b01739774ca328ca039de226d6f8fb18e814e66c1f568483e7c9a3909d36041e658c8755ab7a7e98adb54ffd03e256ff3)
(br 60
(pk 9 26 0x3388bcdee93984a3fe179083dc2320cb931e3d0e3def90cbf7b956279ebcf70ad89024bc5e9cea7ab3eef8c2485427c80f2f6782ed98e13cbc4ac91ea121aa30131978aad4154852a1539770cd53304b066e50f0956d5f5008243d0e3a05399f0c1ff9b4462131d85ee1232ed4db9479fe55e65aeaca5b665b1e5c2ef9d0e25db02e6ef9c721cd67563eac6ad645911e39562f3cb4f08c3beb1dddde49d0cf307d346cae5bae31960f2b5aa3d26a62f3ced8b204cfccc861712a1d272ed7e29565b40f1590dd5eba146cc765f1a91ba667e71dc8c73ae5f74e54c6b512ee8d910dd8e0f3949c042997323955479913c458f3e3e525b2b30a3c86a602b57d0be5fbb5ab65c54fa24eda21cf6d533792ee29983314644edf320e05c77a891c6e5f9777d5587bd488a0eff0ebbc5fa8b916c0b2ade64fbe6de3ad)
(br 96
(pk 8 28 0x1b8526176b6cdc02535b44dd762a8ac6df247146f75141ca7a84f2bfe5afd0de4de60ef3e2d42dda2b6f80aa3368cf4acbb92697615754d8b6a45398754602e50ecff7b2d8050eae7f9d60e5fa8a4c42ed79aa37d0ebdc2cafdc9119ef625ec1c073983ea4528fa4e22eb37ac9e2e59501dc7e9dd4afba9fc726a7c44c773361c3611451f72a4c5972ff55a496c5e2908d68aa7c494db7c2bc70a059ee546023bf2fd4946f69ee54f7cf31d5331d6249b7bae605b914f56fa88f89f265b21e6c870fab937f4c7f31205cb612010b14e0b895e2df00e7a3544da084084c0b80b6fb47c52abfde059b08402aee40b3ef37d0f)
(pk 9 22 0x14e954d94ed08cb2f353e4d1337994ec390c8b6a8f00e52a750779874bb9ecab117f86fbf5a3de3b47b74070bd0df7cda52559cc64ae3fcef32aad58754e9f7d4505eaba4dca9a098dad86c0809ab8786e862967a9d5a038cd0a6d64097f886e6aedbe52545463f4ae107fef0acd854a23e22ff7bd3a7c8f2947dc2f74f8780334b62b6dbfc3adf0675a31cdfcc4f56fd31ca774bc1b81d4ee0ccaf8ca23a7c57d8303b3730be99e3b09b97a29326814f8488beaac2be2d895385f738ca117b3dc0387aedb46d1eeefd54559b77ca239e0dbf8e06e1557dcc0e559b5eedf2323caab56b780b9d66594fa2afdc827813ad304d971596b5a7533e98783e22f0e528e96bf5644db5786c24da1d3583eadf314a19ef148380f3675066374bd4ea953b96ccbd466d8f1b612535aa9e68d6d5ab40cfaa6d64b683d0e3))))
(br 86
(br 109
(pk 6 30 0x65c572a5b4fb9365e6ea034d8b7f13e2868394802bf0eb4cebceb0ea0e17c46c9154a4656f2db7ca8ebfbccb25b1cae2b7c5e6224543750ae6fc84bfe6998e52db5dab682010f)
(br 112
(pk 8 23 0x199b13bccc2ff117c72185e8d97c53c7c79c09373c3b9be9b1549c2f8841a8fb3c0b843b0d4c71f15728c8022b2d30b3c3ee59add2193d5dc9eaa6381c9f328758c4b43aa7155cae15280f355cba6078ef45112590c2eed7f985e67bc995aa79e8d89f35caa70fed8c7343e5546a438383aa6e549d5193c93f3b3df7e8db1a68330fa900bd4f2a03cd297d7de9954e0ec0486a6e75f873e6279553ba6b942b4e53994c2b53cc3c3563fde4375635b)
(pk 8 39 0x3b53c04c2c0b5fb567202c6017bcaf3565c7ca5968049e5515a9e55ff340b9f79bef5bdbae113f349ff215025379788958dc2ad04e888c3aeaff4984a4cc5fc7639b2817ab63793083de6fbcf7b1d6f4f269e5569216396470bd3cb3646a05eb92d57e9e04a7ad5beea1d22e253ce31f14f2aa93b1b842688f8171b27c1326a7bef63b6cc2f30796a9a2b0e9568ec7d8ebd8a2787c57941ef3546c0656cc0ed31cdaac8bf0aa364a83d11dcb19bf7504cd65e602fbf3c6eacfcabc241ecf539b057158ff42a8ab659f381f37c8d81172ca84b1c9bc20155402f7856cacba9b94f93e295ccd0eb6928394bcb942a9edb7d570549eff6da4c1ea8d654b54101b9424a995b3d36c6592b955329947da69701bcff946dc2b325c04ae8edee4f398a9b7d43)))
(pk 8 29 0x8db5537515b7d5acb9d602e1112c9b5ce87c953191f0962bcca228496838756565e9cb2d39a2232877d79fb9343e6b1e6a75e32cf7ddd5a1f26e2cf9144aad1927e1d5c8d1bf1f930053f4c866d46a5baa509eb1f6aa36dd568d69321bcc4fa6795090e295ca125357e9bb0e161d40685b7e43a934f83e646d3590c9bd52ba9dc8dfa0b8781ef75bc8722e4a7d4c7ca7f42b32f322a19921f8d033799302cd664ea890d4a740f1e1db0e9954ee43a7b3d3653faf31209a3403aa53b529d4e684f9ad57b878078fc7)))
(br 102
(br 111
(pk 9 34 0x57a52ff01e22a2ff2129625d00c2cf71b9a8a7b5196d88ab5e66c4f02c1e7ca7148c93d88864c2b2fe28171c3af562ab95ceed618167d36e409e796a326128bdd3d5b423116a9ee715b940a7cf78cbfcff508c909437601b08048b3c2e0dc3702c73bf0f1546a659854ea126eb63c028d397f8cab94a6c9c948495095cfca2022fcc75265b7c0a44cbe1ea7569ca8699fe0a372847ba6d1ea55476a77b1a85d94f2b69d1a46ab943ce509929c2879435e26c26ada66fc0f7f8179b223a1926e94066445f17acf7a336f42be4d572472564dd79e49e6c8fd7e6385809363b4d92401b4669ecbe19554a79e546c3658a257a1e6427998cd1b25ccba115f49daa907ad00dfdee737add543a9380997c4a7bd5ebef0594e3603284e58d4cb15954539b57233ff20e134fa3449be185ccda9df2c62446fd5ca2ba4ca5d7cb011588ccb5688875e57e30bded58fcce12ff05c1797)
(br 101
(pk 8 26 0x9e25c05862b36c1e14d7eb6286445c22f5a44224f67dbc1554113f56141605cf0287beefbd22a8532942d91284905beb7e6f59e223a06c055eb79740a1e01bdead54dbcf46b5416fa32e79395e724bcd99e0b92422de92cb74b9d71b0e5a0e0611155ee9943a432e8dfb9cb865add414cac3649194393d27cf113ac485bbcc656aa2f4ba35bed54b0291279e6ba456fc07266f43f35c61a996f23f27bfcde915bb6c078e793fd6f42cbb54ff4f598fd26fa671963e50fc5b87a843a396a746abcd4f7db24e86cc7cb9ff0e65c880fdb4b1fe969363b2c57ade0efa7fc382c0cee58bcff0c37f56f07db82817b46ff54ed8dadb5)
(br 96
(pk 8 27 0x8394f74098eb955e8fbc7e72ad0a0265c2c9702e3a441d119b394cfdb4f09ba628cd88b6dfe7330a4c061d2918f9851f87e1687f5b9f1c53f5fd09ba63ff5a4daa8d197390c480fc3df777d6ad31e1cf585086340b376a61a4cc094ad55ebef3dec3258056fcaad5313b8df92e3a2a82fd61209873df92b4943738cd088385af529f44b9abefd8657cf34f1598bfc87db2869df79bdb7a8ab41244f33f65cf325d4ecbaa3311fcd8b78701da86bca397d311943e380b54f35a851a7c6c9c0f397de4b82687468952727b3d86390b075fe724b8143df455a173855023cc2b55bd13bb9df782df4b709a350cad3f2b47ed5b9ccefa4f0596c579733c4c5)
(br 91
(pk 9 27 0xae7989ffef7233a2515d30c781da982660f3949e6aa67e279cb1dfd28ac572308e367d6fc08c264f3f15c513cc914515d4da94af96e3c3f321a4b7e2bcbdb8a70ee1c973febcc65bbea4e222121c452f42e712e550c8aa872fca30ee02cd4248e8640badab80f8f0ee2ae39e63f0925e7d3961a339321cac0b95df44228c5e4303aaf62b763c56de9bd8d82669647e38ae8fe76198f0e9e438dc63c6cb6f8beb923d3c864d91a6738554ba2897a75e451f91b4fcb88b423503edc212a875276f4455e2f6384c494e11bb2118275558fe6a7109ef1115e5d26ff0a1a88b26054504c0bd141b10849437625e361ecb87f6a220291987b0c858ecbffb91bf2f23dfff55ec604db5b83d48bd5ea6c2f7302efabc5519058e83bf5449652866282dabcb81eae21d2c8dd7b25be73158923d4207bccd5f55f8c72353091076d54cf36f5970e95cc2c1a9ad55e2bb79141ddb32ffe230ad85f544241dbb2d51ea2bb1917848742e0ebeabc3d4caf6de9e052943d1e8d83bbd6be05df72e5bc2c440376a2a87fab0769942240bf7708c3b647d3f0581ad)
(pk 9 30 0xa514a1e7df17cdba22e8d88a4e5b12626f40ad63cb76fc455ad2850d7941ff9bfd6a12d584902a18e66c73bee51d9097239f323b6252f2b7e5a0b9cbf58f2e39c1c57d484473141e07b17394a04177d37e52838274e033199746e3dab2d40a4eb31588addcb88bef6accb90db652f59a9f1b780ca3071ab8a9eff0a32ee4521e644b6942e12fb5a0549bfc1372bcc27c7879cff412644f839e6a4078e1cb7c96524f0add0946d8c177d728263213cfcf58563c701ab83758e5c370f7f850185f03c4a4df483bcc24062b4ca9307bef04fd2d9bf02913b69c5be78f29465fce3c869307bef23c0a4cd868ec0785a095deb7252f2afc034b5ba72134c0af37cb7384904c42296b5eef5b1de69e79ab407505375e9bf538269b947431f30149e9b6f695cbef2df1df46406e5296e874258f54b515ae54ad5e5d66db739974f26c8465dc9abef35408d58beb18c1c0a1ee505ca4068d95d8d4c3a12fb5e15ec7315bdbd6adceb33bf07aefcd26021237eae6cb97de0b9e7f40615698248a3697)))))
(br 161
(br 117
(pk 8 26 0x476e6ff30b7db64344775053bc46dd4c4e715e265a6d4126cc8e7665b22f08595bb9f91154e13d4c7cc1a4ac95dab2df3b8f1076f3296d96de4878cb5798d08cfcd28c83b6acb69f0d61ddb318124e540eed80852b893bbed47325cf06b2926aa089425fedb14a281ceab26ef9222cccf9f65d6e125b1535b74a5f7e3701c379b2b9bbe4f3bb0b67d93f516f1a3b19fd5ec2592df023907a999078d37e5a39524a3)
(br 127
(pk 8 18 0x2366adb648550dddfd46af1b14b42a928e7e473635b81cdfa236fab7c073989e4a51f2e1533132de2756fa8a91f5ccc51b0e806894ea879744525fe83f56d80fedbc491c7483a927d89e4a84b4251a734733bcf63bcd420f443ba9a9c2fd4eaa4ebbaa10ddd4f673294d1d07b44c6b036467d45e17db008f7bec47322877548bd4c542256c8359f01c5e0a59314d49d1ae164ff878f21a81ce65bf562a844503eac62a48a4eea7808a82b85bab7a3b399493152a84efa21ae68ff55bc85f5164a983ca49dfa87ab9115ccf115a883c6a17ce4e101dcfe66599554de4359ad5f527c290752454d2a4fd091)
(br 112
(pk 7 20 0xe117819e5c073cede53a2f520fb64e404cf5707ca84905e1390e94a9c5bcb8b74a6792bebb4039c9b78c55ad994681e0454524e3450763e16dd40556520f41d5c075deb68a53be6a05615c5350aab79e0afbdda2a4f4ca79693a5a6789225b336e98b6db1116f2e6792a34549e0a0241ecc734c233741)
(pk 9 26 0x4541ce662a66ea94328808880fb6010b22c6d2d6312821a983a5a1d6eb5443a6038bc14248f9eb67f931949aa0fed811aaecb7f26db5576521d528559059d5028b364fb86846408a4e11a17ae82d5437652d12b1bca2ad8b6b316ceb15666ea2d3021ad08c895b222bbc8bd5429b2798e9a896c8a0217cf35b0593f4d274dbeb2e4465e422037603eac521f014517816a5f2b3195549b3563b3457d076e844d4db1d2dd493edbc5b7d53a129bb6364fb3e4e5bc6b4a25ff273b9286a45a7348b8cdb11392aeec0a5d879899df4eb35beed666c26a8919f8cb2327d22e78952d2f1ab3f3611b7835a6e2d29346ae7739114d86bba62b794a653fe44ddb6f98adeed5bbb2fa79a54f0527ceb35aadd12a85b26ea958c159e8d812826aac9ca685f0921b56b7a2d31f2b3eee33cc2453e6ae299e25092cce68a4f1df1e21f29056ace6a152a6e4e564fd313d27452cf92a02b3c087c55d4c2f30dcd4ef2ac0581df0d5d5ca98d6dd57))))
(br 166
(br 120
(pk 6 20 0xc90c35e72dacde5ca3ca782dab4475370da96f79854535b33218851a88ed58c96dcab346c44da597684c8b3e5a8f2fe9f4d4dae505bc36638f94b3604b3008509739c23e9b2d9cb)
(br 66
(br 143
(pk 8 31 0x7c6d02f1c8a2a77aec2aab25fa36a0aed0d27a86eef1870c38ea2448d914a2b3837d52884443e0aed11e998a5b53ac15ef3a86db53bbffbd80745758f164ab22bbd5f7b9c24beed10d15d9840e329f4543a3dd4e157d924f7b25ee55ae9ee6d1b40ebf3c8aeed46dee8f6d124c95125f47956ed3def87d7543bb43b2e9fef61953e2f1dfbe6ef86cda5f9ac0201dec48156c0ed17cc8ac1845fef6f7092862be3adaa7f1c64c7f26d3fe1cff4310c496de667c7d043bcab53b565f884c2c9015d3bb8ca7dfedf3efde6d6493d8bcb612bd67bc15ab1787ca9ff0eed23e94c71209437bc7627cd)
(br 179
(pk 9 25 0x1d47de40f876548cd643bf48f9ed591542d3393229ac5b2106d5750bb41e046b70fdf99e765e2837c2010f3ad088de62a7596a140f5b0ec571f3cd29ded58b6436e46c48ae02017572bc8b22aaed14ae208e2ecde35e2ed19006dd7646932dc2ab9654a0b6f832a9c1776aedf773acb70267c6950040ed59ddd266df05802559eeefaa549dd7c8d68f19bddc022ab601278909e04144aa500f911738c8555500893cf523cd63f8e150fa652948d59f2124011f15573cdeee64d08c96c8d0f891ae688a04543e8f12acd4123c6b5b196c8155bbc4d959adf6a07ad9379415e6e115c7de1b2f777770926e92f68455fbfac370f82b6af32ee79b235859cf5eef6627ab99fc21673d34396ae220f364fbbc5023ac8402e50924efcab6499fa8da3c6ce3b03c0763893768464575b098c98a47bbc387aadec901c54043e6770ed5663a83be014f6ac27812dcd0aacdd445416e8efc7192d84c37524efdee07602bf79014d71d97914056a5925e9df84960d1da82121f43)
(pk 9 28 0x370f3aca15bfd2ad26f35509248643b1c14b60f36bcc87760bd5f88bd69c03bbf31f7c6483d1eb77dc72acdd039b4153aaaccef7011ecab0bec933bebdc4a4c9abf0ca2cf931c0e49dbb7e2914a70214ea933bd4f426392f44bdc1bb38e75be9de57c427579aad9267306ba5fc5306a4bdc03b680b4bdf201e84a11ac4902f7cde3300e1ac255644155a90d421f8ccb29f7911a083e8d2dc5cf53a27bbaf777282a68ab75013bf2fd5dc293a4cc02e14310ecd32914bff2df092790fbbb811c56cf86c0bd0403d081eefefeb14f8e094d7d2180e5d3e80a35ce8d8b7421e672adff198abdd4fbde3b0cf8e7d7399c97c3c3d87fb88450dab1eec0205ffa5fa2975ef6bfe5df5114bb6a8d6f9e2ab0efed42f8d67d07dba8232f29f11885420b130937923e77dfa26b73c5eb156052769988405c52a592fd428edee24b60a958492ea7d135d9846b7295527ed542ea7b84c13ff3412b7f34f)))
(br 248
(pk 8 22 0x365bac18f2e6de1b32e6bb701cbf44c93d395607dbacf6493db078e4677732e72ccf0cf0911ddd3c2f535a99e3f1b32f3ea1078f98761162cb8268fc750bdcab6ac09876f595c8cd5c7618e447de6552dea133caad8ae4d955acd03b089567c12077bad5afce53773df770fa7d346ecb812531c03eb108174e2aa4cc14efcbf2d89f36938b6cb9131c4511cafaedf77179df99fa846cbcd3dbdc24f9)
(br 60
(pk 8 21 0x1e73acd6a15983666132a8d96fe147e38575605f66f587d3693a1cabbcd5d3236535949ca259e73215210a8bc154d428dad983313cfadab3757e559131d9e065592ac323e679508979ba72c5943f950f50b6cfc7791796570db565b9616e953c93393e3a9be8aaff27bef36472c5ed59671b49dc249e3e33047ba45e1b16e840a7c6e80b023e2a594d96b3ef305c73875636b5686116ae1ccf015b1924f1f97)
(br 105
(pk 5 17 0x1103bce5cbf27885d53e17a7bdab15a84132c951854d53)
(br 180
(pk 7 25 0x16f0ec46f2a6f3053cc2730eac5180ecac9bdc8cd7e5b0aadffc0ec8919aac222aa12fcab8ecef079bbf7e5baec4446788b7f7e7783c8407d9e4a86d26b7529de0f7b0a314d93de22ff15a84aa6e6886cd973a984bba5b4da84869a048b3e5af5)
(pk 9 24 0x1ba8ecda5b7349bcdee5f89e7391750b7d1d9cfc2573cd6c2bacec3646de590cdca113bb74b79e21b74088ec7dca9a8f50fddccf49c04eee4f50f86c53a07117b315d84b62b957d572c3e090f8be2f49a1aa8aeaabeee1b8a87e9c438bde700eacf69326b3deb508aa4ee503d3c3fe1b10f8e5ff998f674a9f31c6d79e5c22ec7508262b013bbb779d36117b332e5e708572eb602ea48d61ad61b9f2d4571ba6d1f972fd67e1b16cf3cb99dbeffd5804139a045cdd42220f3db1d925f8656f918ae5b786d42ddf5a1b17e9b2d8b742a75f79643ef76f9569a1179f786db2183c71cb53a9b529550bd2d944ab578ecda49e1bf3557ac466cc9981f9a0f13f16d4f59e59644eedd75c72d46ef6124f5cd80ef755ca2570a177975ba9f1e1c2331fc7053da7dab2b14908bcb447753a89e1ef5b61b5db7cf2cab493739e0ca557cefdee5fa68118eae4395453bb8262b5b16b45260f65d0e27812dbcc5d84ef83a55aa90d96e2af3438ac05ce57e33c74fb6f9)))))))
(br 171
(br 143
(pk 6 17 0x23c0498ffb9e5da1d15071973c73db19966fbdf976248cb29f1d7657ea7d3c4277df99c88e7aa6e9bf150c43f31f4d)
(br 179
(pk 8 19 0x1cd1e57598c96caa8e71f1a811ccc72bd90b60f81539a8cf50089f1fc231caa5f88425021509ef93483ab8c88c1f098a57e04e8470e7ad8794a22db2ba2acd0c8f2472ee8a29a53aedf98b66db1c0d307f1fabdcab2ee2141cdba13075332ee9dccf5b09f4e6907f30431e0716fd609e314c7d8d1ab32d8c8d5362fc27aa4d678549e6ea94b257c7cddcf4dacc09eb018a52f9f9)
(br 89
(pk 8 29 0x4eec67789770e7bca4070ebe914096ca9d5fecf7d15cd9351626db49c864d45f73dcabfbf3543a0179bb3ddd668e60700f1b15f93917efd3edf1f26876a3035f39aa6a7dbfc26d9480fe60f956358753edf01ca59a89e30076ca63c6bf15be038094a4edb570bceb3699132adbe83a7de4a48a07b708d425545635528751aff172cf7bcb9c3c79dda05814fa9835c768a8605fd605def1f44c657602f153e32f36e3df9c879e33d0dbb806cdb1ad0bca2613027e6452db1c79be430eab879356ef29f10e17c2e7bd765284cf15b80a7c7c0e8fc783eb701f6c7548e078e9b9ce5ba35273cbc47fe83e05cac981389891d07f7269be099b9857f42ef702726e136c3d1f9ef323c2ab23702e9acf2b31f380626477ee32f3a647675df57c7)
(pk 9 31 0x21c4a3e6a2963826596de32df4243a281b23db208b3cd58e7bce6db1b8262532096df360979d8c08a74f7a6c9473e79a9500e020d70e09aa66038ab9eae04d1403ce3334e7715534556c2b9bf14730383ba941c21a083e874e21954a70acdf2450599de69abb1d1cc1943baac570245a10e63a09878f7f5563bcce65b15491c1e45a1b7333451f15576b76dbfd1a328dc38b334cf0990e421ac983e8ad9026f7854bde6155b26964082b738851b192b8fba2e5b798781e9b420d79dbaa5012d8bcb286154390de4b6ff50d048cdd450ea943342a745ef25b7980e38cc026343a601d9ae72b63534fbebcc863e029bd52286a5b570d40a82d5026029a372eea8fc83ff52716c023e566780457e55f02f8435e333caf6606e047e996e936383f15aa3bf374acb657f22b9bbe4b61e0e80b54cb6d88be8acb6a8ecd8cd563a61733c0fa28674cae865046b43eb))))
(br 101
(pk 7 26 0x7d350f0e9560385f4d21b1932c97ceb44d0ea702f4be1fb52ad137b9bfda3ecf73b56fae501cba4c5ae5c281f4c034265caa6fb2e8612a9d0ee57901d660acb708ced90ea73acbac701c1fe6079ef2db68b95663c3b1a263207c9db84acf4d4d96cf79756f798a8290d0ffe03f6de603884b65d7fa269a1312f85a9ba1dab4f6305508fa9c132da6bffb2222b)
(br 143
(pk 8 30 0x111ca3f4dce7ed31fc8208e198fa625dd0737b5c710a364325f41b47bc40cfdc7330a2bedd8fb44c21ddda9b2fcab39877c7673309bb25eeba04eba5161769ef1188437734790ccb453cb12adbb873371d1e514f6436e949399bbed9495ce6abd44f9a6adcaed5da680e3174fb0e645127b068d9bbb47357630665163b08ef8f439969a0df1ce6badf193c56e21670eb8fe477f398f0e659ce8aba70e78150e67752a8cbef79150d1ec6bb21cca6f64778709bda9d68a236ad8de534145d7902334453bc4843aec81cd57382b1de467cc7c8f2a22ff)
(br 121
(br 206
(pk 9 25 0x16e4f24d6e15a72505c4f0f14daa8ae4ff590f416a9ebf22de9f6a734d2dcb7df210f61ec70bd9c2f86ee1e377c7bb03ce5b5607efa3c74638ea2397e55b7ca42f733bf6cd5a63cb0746a254f3dfb3cef5321a8409344f8a02c43e9ab6d414f539f79c86a103cf26b14ba5dc1cab29fcc8ac4fadb31639cb31e9f5195adadd8c895261e2b21b5b83b08ea8cab41b03bdf0be49b13ac2b12952de792a131cbe4ae4f195373b543be6150d7e98a361d870856f4314efa1e7d53956870efa8f175438073cc53a82e038e983df1ac0b6d2fcd4c41d521aea8ea6ab7293119505ddc0b9b5493cc9425a12850c2f73db8cc4ca044f1272ca79554db5f22500a6d29e73c4f396107ea5d092f3358d85d5a9aa4fce3bc4a994162f1093d36a0c796a6b508ea7795546ed4ebc29a6cb56fbf3ace7154c35323af929118cbbb86c36ae049e8af2a6a52a79398ca9dd2d1ad17542a026ca85eb27805e6de67bc9d6b510a6dc3140135db531668201d51dff5099077384b146b5322eaa1d1)
(pk 9 29 0x3d6a42e810af39cc154c8744c7538a63a2b38e67794ef907293da1da667783b3390b6c1aad4a4f7a1c86cf46deb0d62bce315f5013015363a2ead529f71ce796554daa93b1b6ca45dd102c421752263046eb2be63eff6ccef31d0e7832be88e52ea93b7097e336d9dfbe919ccba675d98808053c8ce84e783f53a9cb7df80ef329c5dd4cc2edb5097e75df3bc7b184677377bb4fa7708d8e1980ccd63c7781c746396a02036f14472ec0e11c66a1478eb7caf98bcd4eda7580b92f91848f8eaf94f0750b4d554c03b2ca7fbf3398eeb017fbf769d662df79edbe9f5767790d42f353b68ca93945f919d6847f70052fa362f3c9a94fca0d7d7d242b67705709be9e7d938cdb8f2a5e6e923277e8ce4c7ac3342a43a8af7648d6ea2f224986a2abe7d75183330225fe77e1357ddcea06dca2dd2735f58b7025df5a8c35b7b54b86c06dd42625f01a500bacd5294662223752112fb64b52d540c6c7536ab9d79d4ef1e047851b4d04cd536253adaa22f5f2aa883b0653d51ece047d4d44275b7ce66729432ddd4cd10f))
(pk 9 36 0x166d445d8dce254dc503b6a034a626d2911728a53fc098fd5dcb00875eea510fd14660e6d3cea031a63e4cf2313ddaf7117bc355b192848d8ab32dd3942794f93004a2613bb9a98a79d76ef31b40336a57998850b2ea9b0f1644b42d9042257f9ed35ce7bc1746c79352d7ab6c3a05796bb4f193ae31ad425bad87d464ddbc72f959bef739340a360ec681e462abcc5b4d46d146b6e9ef1af088ccd5eb3bba6c45cb61abcb79a7adeae054d3951536c627a682f9156d56f67bccd92f15c6a37279cb1d5423d69b518557c85fce77a9dc2a135b52dade1e9379f64c74cf27fad951c28d1555cc53637d5c958c5763ea32e72d81eddf2791557c15a369dc3fe07911d73c54cedb6e9b2463b7ca78a735ec9c2a59379b94034ca5b799f6ea109a3d0e43))))))))))))
(br 146
(pk 0 0 0x0)
(br 137
(br 154
(br 115
(br 157
(pk 5 14 0x2edee730bea62333b4ccf61d6fba92ca38ea1)
(br 190
(pk 8 29 0x16a1f857d9129cbc98301c855f34bf46ade17c96e5ff35def4e108763269e330f848fff8e116719528afc63f06a6cda124c7d759a841fabb9542eba9acd36e4c73af67413aea10597ea09cacd7726aaa179daaf895babb35c9617d8c03b1cbf2585fa7f20bede8d84e8d019dfaed272331f26e31b7ae4b0eca63592d36c6e559827a78b0c363f9f31c2f9a6688792325b066d2adeb3bf57b97b92fbaec6226baec0fe3a361fc656acab2fcd74f95cef4592c4497d5ef7a710c98463bebd13076bb764d737733a900ef5657aeceb46ccf353e5d99a21d29f575cf64d4b371c88b959ea69b0c36a56797a4d6632032ba826b9ed773b)
(pk 8 27 0x23b7b92c4b8d75c3ee54fb7a4dd363276bb82e5f914fcda1d8b491df1d9e69f3253c4f673ccaa79baca4573245679f1c6571ac7e68ed7267119ab5f948364f44d702e53d479cd26f69e20b875d47e1fe3b5f738edc74d3a8ee79876295f84b5e4dd598e9a4beb83e17e4cce07792a1a707f443a1dcab49cce7f6b95e25d38748ad7f707dbb99e251ff66ec53f9aedd92889cd74764dc73c4ce2389809dd73592798ef5d82ec90cf6a3b0bf46bca75d87629232edae29df339093e8a3f50bc9550e8cee5ab73ba9371ed4f728947b66a1ca4ddc06ea6b87f76ebb1c886b910df1decf3ff)))
(pk 9 33 0xeba713e78b99dfb181f0399d13119df9ae5bea39a929cec4d1f21a23cd176ab9840fe3c99bb93b6399d6f5053e52e42ee9f6cd744cda677b6f86dd3a882ee64463aedcf6a2129391167b7c8aaf361cdaaede4efca74d90ff8c7d4cef27794a7ca2e576936ff6473b3eecde115d8de53ba83451a9dd11cafa3b41cbf3bf3777644af773ff8dd1684451f01b1fccf237b9d66cf79bfc44b6c69dbf93e649d83e333cf59d05e60fbfa6cbb9a59c50965a3fe32830749a29b275a6a6c16f36dba49ae537637e3a3459bfa354bca31dfca5368a6746f68aacf8c9f8b33f2aacf01874429b4ed8e25454f9ca6a7a2c0b8c8bd3e225dd26db745c861f282ae6d0fdc93ba5a6f88d453a93bf6f44403b6251ccbd5cb00cd1a857bb031ff3d8cbb3c4de51210ea2c86a7e45239ed8e6ae59cbc8d4fe6684026db1d3d36cf7945458d51a9a378853e1d25b7a03110fe99ff9c3c9a511f630ee5dcdfbccfe516d07f15c87f26659d4de938e64439736764822e7dc966bb7d5651af))
(br 105
(br 171
(pk 8 28 0xe64ed0765f1c97b9e95ee528aa7739936e74549bcb19cfa4fc3f5f9d74f2b9a77a75f5f3afb63fea8aa913de9a5dc4f9d8781fc7f0fb74eccb3642e9396e95ee9a91c0467fced7c91d3b6f5aa573ac3eec5f847268990872c0673b9fb5f4ecb675b54ae73114d138fe6f1164d6e3f5588ca9afe13b0d765273450e66a78a494f1cbf9781aef26a0d8e22c66ea2adfc9bd20e1c6f5095)
(pk 9 29 0x530e69a3b2dae874633ec66907b98fe5418d36ade748a9fd1b9a509f8b22c87877ae07a656ac7e670af6ea896a990aac09ebc13cd1ab1b3c77e4413ad934dca5934e7653e559934634d66df7f0bf547314537f9b04dbfea9512b4ab8fed5f239e1269fc42c79f3b5a4fc7fa134855c94a7d8dabd70bb34d57f5bbae52f929cd8478e76bdc849aaf36b546aa4afea9f1a6de859e1f4467ef58eaf70bb223398fc064fe332c37ae41f3b39b85e47254d59f758fe73eb9a442ba1ca2ced2f81ed7d5ea6034fdbc994d6e5f947ca28bb426d0eb7dce7b751cd8884de28bf885d75096da4e66eee11434599a687a267b03d9dd4f7adc3ae763bfdd911bb288bf26d3453ab4aec446e6d6e9f948d43a9d8feae2be9d9ec7e9372b9a7c57eb8e73f29108753bd50c699069da7d27455dbcb553cea1d2774d9c3feea7c358ee9325a2370bab154ce843cab7b8c713b7db))
(br 91
(br 110
(br 210
(pk 9 29 0x397880eeca266b885bea662c65baedfdd5d77f8bb7fc7119cc069f752effccee70f6acb72a63b08341b6dc1bfe420beb725f932dd497e6b98e690f309969940feac69c04e57062105a4c062a97e1ddee28d140f6244b749b7da58c7feaab0071d765383de249dbad4a7ea4be5db381f4c677521764c7df3ae447c7f93ccb09d4cfe6735c1f4e0788a1fd6ec0f032ec8cc41aeb8463f340bee40f62216fbaa6bae1f5aa2667a514a1e6f24c89a4c3c43ca19302173af4e05e3942b20a6ece6c63fce08c7c845927f922ab977344190d9cfa98d0755847f79be2dde21e6bbb2e74fa68841afe3bc3e1548d06c056aa28cf96e7659569a89885feeb19452e394f148b340de722918e5ccae73f93bf00a94429bd714eebe3956a152d041cb351cf1d3453438c8aee5b1ca57389803141f9aaa9518ee6bb2239b1cddbb3789)
(br 182
(pk 8 23 0x930761f17b5f666397d1b2479a0d50dd915c816542a6d17c21f307e99fe0fdd96f9478aac37d5d124dfef3e705f5ddb8a26ec4e55b92f9c8731d884a96cb7e708d9c5d5b9a484c7fca2a441d239b42f948aa7613834e6ecbfcc6ec8a010f10b9dff340260e288fa8da839758efff3a712f8a9103544d4b2c62acd5280c464be8ec2479a3e46d4891dccb779e93ceccbb03d23a781abb570dddf89b76ab391a6de841f1507b1d7e10ad89)
(br 163
(pk 0 0 0x0)
(br 189
(pk 8 26 0x16ab78764a8276d5d69a2a08e55683bc949d77cd704ee63ccd00e3a954224732e8566baef55752d409e48c13427f32fef049c9fc1a3744750baadcba42097f827add8c72a1244227047b7511bd329fab066b9488bc4efd3e6d04a8aacddc733707634e3b96ac7535f1edc129bd93ab1cdab76495d9aeb7ae96e73df31c09bb6bb7dab2ebb286ca7b51ae731b9caddd4847c22a2c439559882fefaedd9610dcb1b45e886b4eef22a525584b9cdd3b35cda89884de2898ebaa1536dcbcccefde56ad20ec426d53988fe799ad2eb87c9eb7b9cc7121bc3b50a7621bb01dddb9d0d999910f)
(pk 8 27 0x32e9d65d26d53b6665ae93bf0d4aa03ba737751cafc0edfeead5cf948755f33a4ba8a9aebb018569ca4898efe392b83c0b9ccede4a77f29d486b0d75c07344628adc59addba1e0bdd835fd0eff25f6ada405eec0fb72471506b576a53b1d763743b0948525489768ab739151b7fd5c08a7f3a503c5dff46c77e45e64f9534b11ca95db84c97f52d08d3ca22b715446eb8e6881db981f8e98a10d01b7d0735cc4b7f3113942eccc55119ff440f37399cbc28703b52426388bcce636add7486d4ebb04e6e2f9765dda9bcff539ff070be232939b183d06c6fec81e5f86bc546d4a8ca2a92fbef023ff9935e74e46dcc9bd9134d5e6ae452b97eab0a91135fef3559960f2103f48a58e6f34d089)))))
(br 160
(pk 8 31 0x762ae4386dc3c97c2fa951b03d6e19532993fe07bfd85e65fd381df64b7af2dc8435227bad807765101a181d86e196841396fe2539a2bffd6e252d9966779aec271ca858e37f752868f61bd3c9997555981e2221578aab700d179b7ae7752bfad4eb817b35e9d06d5ea29b215a8aa0b7646e5b0bef327d33aece46c57ab19d6e3e3969fdd147f9308b93d27ce6386e05e60f73cd2849f7b87289bf495e2be858ec97f6ac5bd0a8a4de60f14657eb81a063781a54697f4308a883c6f6d01d9ec558aa11bda69a34a7871b41a35cd2ce3268c2e4455ba3b36b93fa1d3e540ed5ca2071ca6e9631296e4d2a2de8bf93ebc2a0327a6b5687372dc3c22f65bdd94da50f273b)
(pk 8 27 0xfe7387a4e22934fabcb6febb44c837980a88dec47f49ce46f4315cbcb7b306ed2960f37b7693b193e76308488b38d2ae3e31b49a4e5a3327b10e90d131bd4424045e9d8f66af314d36a2ba2a774c872778c67af639cb941ee67939dfe348d809ffae1bc5e036327a77348a9a7baeca72dde5c8351b097ef7b75d5e3cdbb38aaa374a398ec2b9a22c9aed5ea0b1b746722c5fc9a5e875093c9fd59cc12a4351ca5a28bc57392ace6eaa2f8a281c4a455f9b4bb227f14b129f564531ead199ee6a6b894da2f1ae6cec015b8e68889e44bfbaed5a687d0e4f39e395)))
(br 182
(br 63
(pk 8 24 0x693927e9b7ab32183c242dc9ee755360d1f22ac966a65e53e113d1be41fe50494e9d0e0d07f4b941e434184327e94d468884b94b28da6c579c1d4f8de034d965c252128d15a124d769d80cceeaa23741b53a27da29bb2e9d67b4d34f5109db4c3cab1778e0ff9b9ce5f36db811d38780d3e370de4dbb8371f624579a8952983ffc12acd094c6a9ac514d09cb6a5a9503cab0eed5989b4a64dc91da68d58e3ef1f7b07f332edef4fbc95627ea83f4ab75989b14b797f8e72a12a4563acc1fe6245d9a913f)
(br 70
(br 90
(pk 6 20 0x316a8de35764efcb252732795613cff4e379dff95b8343a15124587691fe84ea4666f63a7d156e4f5d1bf01edab33b)
(br 122
(pk 7 14 0x7e5b5a87974e9e13c3dca1d368bd6f3e2d95c49d7573eafc22dbf8aa3ff29343dab5b8ae029b39891b42b15bd2227b49bf932d4bdc93e2b0e0fd26baf8b335b87efe871115450ed3)
(pk 9 28 0x5d2b8fa2932f927cd5921b9cea80ce70f357b243dbb9403a67912441eed4cabb36b853eecadd99b6d26de83457a51580d4e24d6e49cb5cb6d76315bc474e2b87bfd410e81a06def3896de80c1aa2db311d7aa36cf927a46d6bb1c3a0472b7638356c07d2808ad3055aa5b2eeab5d8de0f6389057342ae78a8df249de68aa2032aa1f6d83f76690f1bc3a2edbbc84d0bf89f27e29afaa1d2f3b5d4c1dd9f7ea56e77e023a5a8ab7498f90dd5e6e52280d9980cd83e5acfc6cb6506986aae532a2da5afe27a2a6b6f9cc78980f29a2f2ec884568996caee77549d29b891ceb6b8efd1b73b1c6f7faddb42969504de840f5dba8e7b6a13124c35137fb7703df7e63bf80668ff4228813078e07604779a1c0f5dd4279faa9b8c2461b868e65d6a9fc17dab157e312f2683404717f531c1ea40d0be29a2217533b5c1535176f1512ea84e6f0da7addb69cbb0a6ecb65d8afcbc5d5e611bf91684bbd508edcefc5f915fd56796397e1a2413e2a6d39e627ea9ecab7fb6a331cc4934a878c5937503edc3c754194a4c45fae9b84cc099a2a5d01507d60d725d9ca2bc8074262c753913f)))
(pk 8 24 0xba6f49362e52ca76af8c2aad394ee1370add8968ed8c35fe5b7f24cb30e1cc6e52eda7ec8ba7f5d874cb2acb75e1bbfd7669a14fa4c9e1e11159a3132c428999ceb1feecb61d7563843ff6e3798ed446d149e211be4f6c0d2787c22c77faec9e1e435a8dfaa0e7556ebb49bfa764f39a1c1fd20f1209048e5a793317fb6c6f57da4b6969674ca7a17904c4d6a3f8ff143e5b21a6c89facd5354bf7fc724fd54db623b69c45cd326e412a48ff42ea498044c1cddce2fc1f125dc0948ed5f536926e4933962ff1cd0a78bb2adb5aa998b1cba6946c7d42ff390d113f)))
(br 77
(pk 9 29 0x1d69cd7259b43c53e70074dfdda5f8869cda0d3f622eb9e94034be73bd54bf69982e6ed58e70fff0fcbb99984d2b516adfa736889f9876c3922ff55bb24586e8d54bf3f39c0dab7fbb2e603fd4d70bf4e43765fe9ddd94d6f31fae5f9fc42ecb7cde0f9c92c275bd7637db8251f1bd99a841a876ac5d22b77fe32ecbdddd4089045b6ec9063966d6f92cc47c12e4aa1f9d514425222ae583f761e5d9bcab6f93bff07cab12294fd4221535abab7c753fa77f96ce6dd64ffaf0e81be3878d95aa7617cf11090cef3d97e6da73c8ebb21beec1a559dae56eaf08ba4e6c6b3550840377e53e2fcdcb1f31c341e249d9b4e6d5834966babc86b7690fae8217f31acdce5b3f00cdbc875ab21a2c0644db1bb7effd50fc292ad8e7e247f62376ac78db96fd90426e4f2ddcc58e639c71f80fb427f0471782ed59d6939164496c75dff84f438936e5ffbb38c1f1d12c4b135e269aceb6ac5eb798bb4ba09bb9d9aac245da841893795)
(br 166
(pk 9 25 0xc718ebf375d27607ea82f9bb988ced779e47eefc0dd7fab921ff503d8e789daa243454b46fd45e9da869c77ed561bcb9d14c20f0e637a38eeb1741ed2dd37e8aeaae1fb1ca88baa4fbfa85cec707edc0feaa62a9673ecad486cb6d2a13f84e434d835d5ce61078fe2c25a2c7eb70a325d3a20f739ef7c745c77e359bda373ad2495bc14737b215a541b3b584d53987a9cf607ffc4ca4137b56a612ab7692d93e4b26ca8b6ffaa939a55e88c3137393b5d295583f0ac529292fbc1fc744de209cdcb7550ade8b4ecb7ec83c484666e3f179ecef2ac6e5b9c4e6d175b83e541da332ee519f3df68562ca425436617525a7f9d8c29f07949df956b721b89bfc372c8d89da623bf7f9897556b70fc346e4b210856aa67691b0be2ea949eb7b39ed4a83e1e6ae931d4454fcb5693f87d740faac491)
(pk 9 29 0x5d9b49dce4317ba876d13f092eac4833f9d631436009aad53b755d03653d5b24eaef2917b6dce5590dd3874e92443fdf18908b515cde872d80d169d874dc46ec2d688f90d42575345b188b7fc821a76ee2bb33293ac42d2c206f1f5d5df6401b21ff354a5e5ce65906210eb9935929d9b5428a4b62c63ba9b8c574a463e4fcea07f1cda22c4c7a201c66bb233577f0bf37291ad8edb1136b99e445bd5120d3b01be27f2b8d4bc9d8fe20f9c0e3009365d7c51542f55a24b20d8f330e6ea6d5d977e4eaa4fc3f2e587f421fced8dceb21d06e2f13e7cfc3710bfa2cae113151525a818da3a52a7e761faee349f3137ea878d516f37e39752706a1dcea75d90db18f9e26b8843adf7fdb8226bd39e2313f97e17cf7e4b64d13ffa9abd929edcc22b9bce654f5a2d869da2b1a1cb629dcb27ec66e585f360fd2ade88ed229370ff54f8a18730fbc4518571c963744722c854a432bb496ed7f21c2f1738f878ab639cd11cde1ae7eb77f3cd9aa8d73fd087e1a39964a7a89)))))))
(br 106
(br 160
(pk 9 25 0x1ae6d195782f89caf35d1e37f71aedb5d94fd24273ac64055f3d99caf3dc35ab2bbef1f80a6bae433ed381bb499af011b6dc425dcc26ba2d147f9e109b47bf0d8fa219f6c1709d6f7df9774d3d80db745e93efb87ed633b6dee138841464daf3459bc8980add59b24876b7c5eb57a2d1507b71bcacd22db5c3e5f8d70d187dc889a5ffb84fb6a185fa7695d82e36e9c34646e21bedb99d6b03b37a5c36d2e7b29c2adc543491cbb897fa02bb05ccf3f158de5fa88bf2bb3d9c671c4b5354add53984068994d7651330a9c72d4eb3d4bee8ec1d8672514b325a8b6e9a0774464056b0fc789a66ecb7694d2b0db417b2297664afb3d93d4d216d344e77a3b10d15acc2a7750763ae275e008bebb22792a73de386455014b4ab34c79b48a1d8647d6b5295f1115baaec6df73dfd31d5eb7054da4eb30173b49e6b62b8b29ca7c92fcab25abcda01e688edd7ee027b076bb754bb9)
(br 125
(pk 9 34 0x1ba15f4fe62abda0ecefccb0bee17929f6c054bdbaecf6ea67433cf0c554a82e156aff36fbdd4a17cce32bb3d92edbfa7d36958f78e1ede4a73e958aa6b88243ddcf2dcfc5e32fb3841968563dcea8cfb16f7195991669ee8ff35dff8f71baf8abcbf7be7856cde64be2f3edbffa94ff59a2d1e5bdb31c29e6971eef6f11bf63849150662e597e2f2b8dcef4b4d71c36b325d4a2085d6f33d39ff34f7ed36eec3444ff53c4f3c464b0beaf756f83299e44aee549d66e72d8c217c7d559b592230bfcf09aaaad84550cfdd6122c1a5aa8c0db30d566f8ae1b2ee9a30bc5e58713ff08f7decaa81a2f8f187dd76b79767b09c28898aba7159555bd76e74657bfdb752bb230f692e5b9ed762b5bd4a22ed324781388e892cf78777d3bf2083445e7ff99f86f22f1574123fa87e0753a571561632754bbdd06cd583b2b8cbb2f7b763f9b91bc3dfa86f0adf0df9e678be75dbbccf30ecf3aa36cd0da6b97e2abee799ecbdb37c5fb6c430ecebf33aa69bdf5771e15798ae70e7a5f0be3da0deda6b0817b4ea2b7292e92487e4675895ee9a6597efa6d70b381a3a33c6bcd61236b)
(br 120
(pk 8 19 0x8432dac71bcc2df35c0d7acdbe41f2bff513307ee3f376b437b6c78ffbcccb01d8ea277abe2bee497dacfdae6fc1ff710b945ad6ffcaf2a5682e6f1cbffb6037de895eda30848fdf4dc15fe8f9ef7ba945414c2379b4d7c7bb2dcef6fb1d15134d4f8288210688d75fbed3813f4172fc1a029a9f1bc145fe3a5cfa3beedfe023a2d162d14ef10a899c14fa64f34ba5a69ee444b85c8a43df3eb7e7b991dae7bb68d72287c8235dee146bdb8d7c908d46a54b5ba450b14e419d935b49a1a327eab12733f97d1544ca5f724f66e737da55e12b37b82bcd32cf9ba1a7bb694b449bca456d30923ab5b6af35eec3f9a2b07f25f4f70d07c542c3f038067c6b912080d120b4eda4455ab31f99ed)
(br 111
(pk 6 19 0xab7455e1245ffbdd8ee40be4ed37bef32d328e585ab23d8657697b834da02a8c647c8621f08a2e5e79497)
(br 102
(pk 6 31 0xae0af88aac8e57dca65790ce38673d5e19037f8adbe2124e70d80ad6d5b958c17d84c70705c6f16c4b997bb7d4a02c77cbfa05b30f8cf72121fe73c36868b)
(br 185
(pk 8 29 0x2c99995db67b73ba7615f46f3216ccd695a051e2be7866ccf2c7f599e574d8679432c8e037ac5e0219b3076c716c2c2bf3270c8351eb361e32b49d99d58e4f798e5601e312d735a8f1ca118572a8ceb637fb57271efc43f4a8e4247b1f6794b8ed595f9c156e58e96b0dec320661d045e338e77956b5a9cdadb1b9ddd9254e9ef2d99c5e2557156b2192ca4e570b02c8b8ce57f58aeb7b3c06d5d6a3f7493a1861e3b97d011bd6b6782e49f9486970e56cc75b162d805c25b72a2e76799e287b3944cefcab7970ee8b71e49ecd2d39c4cbcb9e1bea339f87191e16631f16eb4cf0a9d84357cab510900ee4db77b7d8323d8d83518ec3b8ae141ae30231a3b6f9ae83accaae7a5aa74168f6ae2637e3c94adf2c733c50140ac98ce5ab2caecb6c759993f)
(pk 9 33 0x598de1bd270a051f16cca3d9fca1af6a71bd455ef35687c65f42386d5a6c2205b5bcd4eaf5b1e6ad7faacbb7b9387ec7f254111041422f62f4da7cabca5f3e2b35782a0ab61f283ca02c9cc84a8abeeddf96b0fbaa888ed8bb06b1df78953290d3661f9598be4ea0d284a1556b1d663cb6397ec33bc2dd8542d9e49d8ef2655cb587b55b562099d5a32ccd3efa191f52957646ea757b7c25b63785cdb19153692c1502d687d46ec5e453fda0ab1d667ec37b85793b1d860d0a8f4fb3c3b3fcab2d6ff3f32fa6515486ad2bb56db7087cbb32138c972b5e693b1985da9f8b08215a5076e121808176c569f16c1b666e95de58d8e392b75c3eaf406af09619902dab6d8cf686f8b590a8b75af27b05dda20be21fa3c7d9e7d9f029592ec78a0ebf32a6e8a945c87f14072efdd1eec8f8c80d5ec6cf09e71c9b58d92f735e3b)))))))
(br 122
(br 151
(pk 7 21 0x2acbb52ff1106952ccfc633fdb36c463b3cdb6b78a1560aa5b6aa8e5be563dc077ff5a9e93b3c962ad6fbe2b32c45cbab0553d0e3f7b1be3f3cc28951b17834dac65668db12c5618ceb32dc2dd92c569bc2056793d14225e4b6f53457a4e1db41cab7db73099e272588a3b1a8061d34551e7b368e4232d5bb6c7ef8be9b7dc1ae7b5d745d4b854f3add5)
(br 161
(pk 8 26 0x1adb9cbcdeeaf29504553bf3d8258ac42951888df7631de8af1e2c8186bf7817b40a3132bb237dafbd4af5adc6f279786fd580a651e67fc5364ba2cd315f79ed7603338de9616cfd6e4b5d8ad1602af30965ab27e30de1f98b85f78546d8f543553c29ec1705b1b56733435b1829cdf7e5dcbf4768f5998835997d36c68ca48e139875644520edabfbc17ddbcdbeea732bef776a9d6e0ec6e7e3fc3b8a27bd8b62c9cd3f54678d5be358cbdd3c4bebb0a3796de734a87e5d95457fa3b6dbe86454de0deb22adead815967b3146c4566d30e1aa3f597553adec5631587f6613e2b932c4457e1b5)
(pk 9 30 0xd41045715ca61fb956902868bf0b806da13345e8f59862d20d094782e6b84da650e1646b4dcd709f95ccfb70f8a6ceb9af302f0c107e2b677e7b9f950d42dd10a79c7bdd74cf2dbfd763fb70f8cdc31170ac53bf5280acd6f2d26b13ce82058b0ca683f35ae8af4864f34d5d269f91fff1d8198b375603b5de1184b62e9d6208ab8efcdab157fa2ab86475cd31524471eff37505bef3cce79e78a3b12e42b897c2076ba25bcdeb2f72254768b23b8a7b24fa5b6affa3780a7e8f15a28836a1ef065773ccf2a8ca6934aeb241dcd2689c96b27a827bb0ab99e62a13976de72fde05e1097210ffa4ed7c1a995eb17a362536809ef9acf10536fbcaeb79edc2073fed41957d599670b082f84aedca62b5309968bf42187048c39e3952658cb6cf35ae916e69eccf8f1299cfc88322b3de22541a2a985c2d20ffe83448deb5c622d3c54da62155b3de025d52adee5058fda49b3622c627ab8defab5d5)))
(br 114
(pk 9 37 0x1cc5e4ff35bb9c3269589fc279e39b428824d79c51cd3a61ac98e6e4b999ad8bbf49bce05b7d94cfd221b4bb4fce79b2d616594de5bb388b6bc667ad7e4cf9f1cf5418bac62440297d4edb6185794393c16b62f2138de613f4477cb37eec9e2f8adc2dda368a9a79a582efaff05b1d684156a8d7b565695a150ea75ce569bc0411eb69ddf12b489767cad0b0de4111bcf6ad3e1a117560ab375cf2b075ad11d3baca43a7bc8aca52dd5b9d66a2ce3a9c98aec16d5d68bdf78c365f1bcadce3f2b7c87eea4127f3cc1f9835456cbb7bc72ad43c7867d58358e42e1d6913a2138e482fbcf789e731e47e327d6cc9632d869b42f3ac6b0bc379de4ad378fe69342f6ac1a4f519f054d9656b79798566fd5017cc486d3e8ca617dfb4cd6f2fc17369cc450e75b989aecce1046f5bffe3951173c17bbcab32cdb59679e35aa24b2b48aec15acf11d5b68b9e220876c714042ccf3bc47484f8a592ad76a2b5d7841150a59bce38fa635baa2b58d8e7e20f08479cf2b622ea958b71e36d44b29ec732dc20a2b2db9cdb675db5165e5aa87eb95e56f99ccd59b7fadd9e5df55ac973382efa0b637389)
(br 154
(br 110
(pk 9 31 0x7dd503f8cd50f911bfb50e431cbfce328f2bb3ceab66a9b8bc4a1172356db07637f6bcc45f4d5ad0bd0e894e59e2f7f96dd629aa439a0d7ed6d88d4a3e8a6d53a4e1d12bfce58dd5ed8e390b3c4f6f7638fb85fe08a1b6116c847689ec8138f4a76f298f6a63bb69c6f1c83e4a939503e25db2d36cf13716b44253e2aa74b46ea5fa528af5c196d9113fe9e21146d6cf696d68071ec242483b1ba1bea2365b2b829bb8cbb3417394f4ee376582255d93d90c6f52b9551b9c22e3e768769ce765b1c73daac93ead547ab19c61fee4c717a3df4f624d760c3a4a12adc500b18de2a0d9a1147d649fb506baefbaae6769444bb27bd6b6c65ab7ae516175108ed3c4b23be2d1086c43a2d7d1fcee6c657357d44360b22112a35eb4eddb12727abb1b84f12aac7529272ad58d887e763323e377767e8592529fcb180d665b197f8c3c2fbca75017f96c658dc2010b4dcd1e689566b874cb7575c271905478abebfd360175577296d8d34c26fbb0c772ae5b1cf9b569a6ac4a55144f96b5464ebe3438df65)
(pk 8 30 0x7d27bdc5f8de4d59a37bccd5ec80dd5af1b9cb3c4a4ba1c6a8e4c868e6eb93eafc7fe5dbd935567f911b915be76e32aeb472a23e2afcc7c7c9bc6395a682cf655bc98f6a4a0fab8ab872a07e8951bcc2677fb7d4aeadb037e8e6651177de0327b1bccbc2527d39ecab43ace3c6e950bc9ef23e3579a7cf60b452acae79256af38729a5ed543bcc480d8f3687d5e5fbef4caf2143ec7f382acc06857d29d1fe66379e798e9eae638ad59fefaed7646e5679ea9d7af438df651cbeacc971bdd757b543eb529d9e150e9f43))
(br 110
(br 161
(br 195
(pk 7 33 0x2ba3c143e5288eed1183b32d4efa28d074d1dd146e789db1b3395f7b9ee57ca5f7775f49560287dda026162ebb1847496534ce57c3286245d60776e3798d0e0257c6b0df1462f78f3851f6633fe5adf76cdda515635de27bbeb99bb890d7ff1d)
(br 167
(pk 7 21 0x23670b5cdb2adae02c67c57873b5491aa2914046bd521e5a76eebc876cfda985b6ea93ade02e1b30d50eb635fcc6a8d5073acaab56be5202141f322923183a28d63c352adba1f453deed0d6d414a8839842f9d64be8f3bf7d152f397931f71de625217de4f66105956f3391468aed757be9)
(br 111
(pk 5 14 0x466359554b5e5c25b196793c6a21b0b84a26ff308093de79eb5a4e9fd2d515)
(br 104
(pk 9 29 0xd47305cc76c52978f82a5a35799d655ad5532a335bd3e649f02b30d622e96a36f5a7dfe55566023549cf7a782c0a02354303eecad6379ef2f7fad4f655acd97a425f2f3e9a8ca7d6c8f01cdbe11de6a9f0fe66178d5fe02727b18fdfbe583b0e9f771a48d614b22ac0ec2fa9c236212ff5ade61dd2e1010d7365903833a59c7b0fe660bdcc156accd967979e19e1feb1ea773da6cb6479a874ab21e32d5be6fbae91ccda5a67b2c3a67ff99fe6679bc35e30df3e128d50e861a997090e04b7ab23c3535809b63559bacb5ad93c5cb13f3dda1d7dfab8c5d5be676793e1673e49f05a4e32218518bb5feb721daea8cf4f13c3b33e36fbc35ed6a90eb216f9fa5aaf32d7b4eb2aa3e13c0d81006d8897fa84a1de4d70a76b3ed5435e108c6f7cb43965c26993b54c9e6fa3780ad540ac5aafbdc2f2b617b84b2f21f05c559ec17769a91e67330ddeadfb73157789ab15c9f0eb33de3df93995)
(pk 8 34 0xee34dadcea0fb98d76b49df2cbf39984323e0ee738d8b614dd5246e1d77927ed8f36430dbaaa0f9de6f0e64e7b05a9d7de032dbaf0ee10cbe8fd235708ca6d9e0a8da1d3c055b43b56ebb843e862de3dc2ccc6f35c75850220e0293bbc3a0b6a2d65b70bbdf7babcc5505c076953a328f67baf6605593cd6adf09538ef1d7b98da64e88eb331ff9c96cb57b3b428d67c43ade1f27e324f3e54dd0927bda4b27770bd3cb11735c054ee83874555cdb20e2a6dd3b9fe073dbc362dd3a04bbbf5cb543c6cbbbbc4339696b7452a498fccc6c457dca11cdb1d6a4c4dcc63af72529d0e83a1f37718f7e1dc17071abbcb2f7f5859236432ba7c9f59636993baeef0dd72eb82565a435525eb779e23e2bb74a83f074b556f2075e66bd5)))))
(br 112
(br 151
(pk 8 28 0xe5b685e978d4abc7e69944a0b01c1cc11d2d1b5c927038c57645361d5b52b7409dee0a83689b75dbe76532c04230e43b081573f1d99d4c2ba1bc35f38a2d8d551b5f528aa036e897bca67aca0bf7a1cc60435f5ccb30b2f98d414f21c047cb3679e76532dba0a5d4daaa0c62dbb9444620a2aa654b444bcdf08b854cab552aaa8c550141dca3e1d2efdc2fc90921c9bae9fe838897e1d1adbe7987e29abae1de6fc1d936e0d7bad483b101cbacf0d47c86dd438771e9)
(br 121
(pk 8 24 0x1bbaabbcd3612c68cf3dda03b6df4ca83db8cf7d8be6f763510280891e606e362eb3c5e5536d4e0b09b5531f29eef3a8f49a48bbe128ec17a552fc041d9168824e78295d4ea79b6006f4f3ba5ac921d2ad765d72b33373217824d536032734874ae2a730754f76a4db2aca4891b39b95271bc55be6269049adb8ddec2dc8c3b97e17abb0ec54b44364422e64f10c1d30de3348bd5518e2e662781312ef38398975c622df31368249bd0428eee964ba8bac4af99e08b893175237474c508c761ae82df00c9ce70bb442405bfa4f6aa8eb5200f152743a3b2eb7ca4e5bdc573d94b6b9)
(pk 8 26 0x2cab6ed2ace55d04d2808bb674e2aa1dce320a4f649666939070904abe5d04975cca49b45bb2875de5109bb2cab315738aa87278ca4e37c6c2dc0414bf05dee5eed350a477717b6eed2ac2ad1dad9b24a4f5995d37272caf6eb975a4554cfb2aefc362cad20b9e5d349794babdcb2bbb96e24537645c79bfdb4e5b90140ec05f5c82f3990dd507b710c2e8ef3f49e5a9d1de04804173edc55da7b00d954e072fcba8ed0735177ef1cf7ccec601f6c731d8a17914ff22c9f3d76f7d2796c47de53b2cbbd73ce298cb40c04bf6fb195da5ceb36ea1c649e0a938dedb059cc24720a1c96f3eca391cee80a0eeba9d13e9c5b05b286a6e777b777a5aed310df774102435ff7572836f7339a58417d7435ebaecc412a5b6c66591)))
(br 105
(pk 8 28 0x4db9753ddb8ef5275aedee625d0bc8470daa3d2f249c49155db110bfb49386acaccc0359708de0492825af978c636ebabe75bddcf7e124ba17cd0dce6625d0939e4d0bd21b84b9e6d9f3545fee090d34910d5ec4fa9417451b43a6bcd411104bd9b5eee427706e2be13b7dc87733e90e8ded54b536a762bdc1a2fe72973326f84d5b6cdd359398e52aded50b0511229784949c870d70a6fc86f6f849ccc70bde710a7c44bab253ad38c7cf33975ccedb7f8de4f01bcb3d274de5)
(br 91
(pk 9 28 0x1070e8178e3eff5986fc74be13d13ef51df6edf10b249bb834d71f309e2ff671118d14f1796998d4b5b72d48b396ef734abae9e6b65544f7bd36d613d3eb586bfee1154e723672da1853b3d17579bfcddc44c402b5b58ce5d7f9bb9aaac08f9d4e5543b8b7a297cd70e8fb7c37f33de4369f3bf36c2ecccb655f64b58501cfa15c6a39814d365eb1b96ea0d671f13def057989175c8ced59d7c7292a10b1805f4bcb1891cfaff4c288e5bed8a7b77f9cf531c6111b922378da36dabc96f8ed6154f3d75aca8e4d25bdac532dd7369ab22ab24e10ddedb8a7311790a150fcd0d66eb916ba62996151f639f56b372d66f10f1b17b15c5bd6b577f8179be99c6f457658cd91521d94695abcd412c9de65f2ab6b156396b2ecf96b02433ce366da78bae10a5afc80acbee12bbcc5628bf017edcc2624bf4575653de7b21888fa612ff1ffc0f66b6a1721c5088c3fe1a5221f980ec1497d36a519aa88d16dc5d63f99474cd6f02cf855fa2227ff9e6238de97231d45cad7b21545718f3d29f6305c1a248db9dcaa9cd8c24c2d24f9b13)
(pk 8 33 0x41c0cc88c69e0a2217cc5fe8d956a37663593ce9c872a111546d45d96d2360bef322e411b59cae9e419964743bf1272f3373cc721456ca09c715c8d8fcd1ca4e2ee921bea6db66b989de8a278e802afbe79e513cab1c6122e70ad132c0b8c489dea7728aa8a36c79f3c965b6d519decbb72e7ff1cf99764f4f8930639f1e957576ce05aa796c9cf14c79f3dc3478c1ba27badd77d91d624731de261caa9076abcfac12f78ce4535e8a1884338149cbad52aaf58d68a9f153771290c67873de21379b612f6229b8491090df7e9b7ade748ce51c728a92aa01d508a6acfa437eebc996bb13846f7b598e3a5d96ec4ba732ba9fa951f9914359a8bc8845c8f8355707f493c538494aca62736f93ce536e58d816abca262b342dd7)))))
(br 120
(pk 7 27 0x2f4b955154c27b0688aec3aa2c70ab3e5dfb976246a65f0afa56a2a799c8a7dad3279ab7ae0b96be50c8f34ade92d3290cdf792e98b1d45e69e21bde52853ccfc512d5df722fac5d0d18e8a65ca9f8d98e328df5c27c5c63e3eb18ac8602e51f0692e160290eb5ee1d63bfdd7b5)
(br 96
(pk 7 28 0x8cf7ceaf5abfcb6874dbcd6b53a26c92ad01b17282f9ba8dc1ac929517b8c5c92d833bf15b1cbb294b7b791a5a2aaa318a6853bf1f092056e9102b7bca9b504065757990dcae9aad7282bae45c024ff5802159e4352a5c32ad57a7d6f21b9d0e2b72b3e4e1d)
(br 160
(pk 8 28 0x1f44b2bfd4796da666e57db8c52386434676179886880daf0a7b44c863383eea1dc175ba2c7a274e2b2bc3e8fdb3cd2e06e3eebd17d7563a68ac868992edb9f0c467371f57b5fb50add58e6f2bd8e37c38ddcf33cbf57884c81413b9c7c04dd75b5744ae728cabc3313eb9ceeb93b8667d0e1168c78ccd23d2e2b33c1da3fa9149e5bf5ed457f59edc86e05723acc2c7649ce3fe631c9ac65abf0dd9d0e51fa47da816dc2b3798f3db65ad7a7d417c7dc2137ebb4385f30a26fab507c663c8cf3c6b1a67bbd74fa2b24518a0a47f2b9dc65d743c23bd62beac88b73096f1ee5ab75dbadb25a6fdba524f6af4d07606ed98808fd46f25b0e838bb3ac2fa0eb331b767a6abd3e97211cebed82ef70dec4bf57b39ab8b6b)
(br 127
(pk 5 13 0x1edeec6673fc883e725f82dcf4a9943add6f59e9e224318eddceebc384429f64eaeaf)
(br 105
(pk 9 32 0x2298c7fe92e07edf565f9ab8da6885ca0a76cd0501e6e29171cf61185bddbae688e789bf07eb5d41ff312d49edcb6ae49d1416554f66a22b9bddcebb69996c6b4aff0248ff35695c8fe915f52746f7a3fe5af304f8fca398e78e225b49d6f1cc2bfdf4aa04919140fbebcc5f23625ca4621b73e914d7fe782725bdc157e9f7207ce6e463b70deb8ab01a29cc8efeb1bdebc1ccd01855695ebf2c36a082dbd46caec60b885fe56fd4fa791e9b02c170caf2131ef49b9f1d7136f31abbfc9e93c38a5ad07fe97ee54d67829bc9a8a798adf3393bce6ea7b33918af90b948d95fa2db0d64dc52ba0edd259b85e1a2b36e1c2be995c91135cf38db37c71f295cb271482b995f2e69ec1f0d5b93d0e17c1fdb6385268c74b4420a3597b7add15857cbe2b9c7d0ee5378f6c933e0dc7b725f8de9f8aaf2bfd23679eac45ee1dcfa960bef96ff6d99c5fcee4d0ef861b9bcad39639c70d6ae454ca148b3e4cb2727936bc1b9e17abf1b1)
(pk 8 26 0x9a2f0fab82ceee77945c564f6adca7b8389a22ae17a6fa5c4f0b2655176ac564cae7529ec564f058fb95bf15f749653e38a08e46f73c5d4266af89e0f85f7f894b6d5f9be9ee733bc96bb30bfdf4bd9e117b52a4e1ac9a17c9e657290c9e4b571dfbe11dd33f1dca7c1bb9fd701a1f0163a5b56ad25d074ca431bc9f1b7b8979384bf270aaf6e1ef8e356f5f5665b21a955c6f5ae1c00d9556f9d62b1f4380b98a2de3ccbe0b1588ab50e93a7cfa6a064783e9f47c27097fa7a4e5b8f572bec71bd9e06f2a651a83f0e6185db8ad364345c6af)))))))))))))))
(br 174
(br 134
(br 105
(br 102
(br 155
(pk 8 24 0xce8562cebaf06cc6dd28c37d13991b5271319796ffe3595c64f53cc4b3b3467af0f624c42d30d1bf9bdaf906af39a69895d15e7e43f9bd74df0963579c49f363fa94e6133cc6fd59e5ba7e346cebcccf4cae8369b6aceb9fa6989104b3a623f1589527278d25a36357a5d4dc383708b8930c13371b247637640f5dc39cd8bce2dd15adfa3048df4a05cf117c46f7edc12033998b1ed84663455e61a6e1e98dfa68988b7414aee557f99bef309ce6af33aea9aafeac00dfcdef61bd06c275175316ad746337b7c4a779cce29b3f07122ee5799157f91f)
(pk 9 31 0x6ee248ddc7d8906ff4faec1eaf41255d8c26600320d0727713d53f341f778b74d069debb01d06995f5076f9bb066b9de24b7b7f24964dcb462130a322ff4f9b2d5b2efe63353a93efe0d76424eb34ef36536ce0fbefb80d1f43b2efaf27dc6257f829bceac6e2fd70277791b7f7905310ef824d1175c6a6b8a5c66f0c44845272fdd91bb07e83dfcea37dd9b2f67d3ae46c7fa9d61c0fbafd7ca7c1e8a2be33e869e2059b3ed7a3bbf174d7306a1f0d7a9778d36ff39e7cde9ae2e62af5e4fcf72986e3ea51541f5767fd3981dddb8b93fb63de5ceb34b7eb9354c22e6a0d7ba0ec93acc75f03fd77783f0e1bdee517f4d3af6e9fc607883bfe8d7e3a9a81afeff0a3d8f6836d587709c6e0674487cba6cdeb77b8284957a2981d97769dec95b98bf997bb4d07e7f0574a23da8d3ce9d41a0faf))
(br 137
(pk 7 27 0xcf1bc7f72faed1fc7fb7278c5c8786c878b45bbfb7bca1bdee3715bfdb67599dda1efecf1f9b20d113139a6633594d4a1dce46e9aba3f8debf0b772379fb89f2e7ccf3769f51746f0b4bf1acc4a8455eeb1426e5b8d5e720f753cd373)
(br 117
(pk 8 25 0xea2ffc8939d733f23512a36b3dd04e73ebbdc2fcfddeaf1c4666a7af8cc6bf3985af37d01b8445d274b55fe49b352e8ae1835dd544bbe0d4ccc2de625f27bdee9b46dbe778e75e5d124c3ce98dce732febd097a7e796713641aaf619ac7c3dc486f22375bb569f1f65cba720b4e576235bb9c2a473aff37f6c2e8f8dff41a8fcd82d117d5f865c4edf1f3646e5fbea354a72ef31f983fd4af367cc50fc1172f301906a5232e8db5e83f36c30d7e581aebbc8c36fab285d9d175d7c6794bd57e78d939a4e036747eaf4cf3586b365d0a02dd5c9c26fccc06418248b4736d79acaa567b041570dcee16780da9551e30442f3a6e8661c85afd5fe4c7362958cbff29b15019a8125ccc42b7c6b2ed3)
(br 92
(pk 9 33 0x6b86f1782db7d32dfeacabb2e8f61afee2f8cd90923593d365fb3dab3fdc8477416834e6bce6af4d5cd0fbfdb6419b48da93cebc441e17d46e165d3e0d54ba4fc66fadcba62dd722ddcb61b2e9ddc24b2e37abef73d8e7c360f9371fddc045c92ee8de22ea0f5c525fcd581ab80f04868f57bbbe82c3f88dbdbeb28debb2e89cb78fe37176e9b212536d593c6b2fd9e72526a313920c6a9b2eaddee0f1bd9e391f8a279cb3a15d4127239073a0b101a8f5189c85895d73b73a39b291631c9a83ef33980fea52ce89dd93cdca88b4ea5283073720bfe12f30785b6e0fe5d3e2883ee72d07cfe55045fd97c0fcb57ee102eec7b4bd45728e6dd1a9ed9d3f8529b85bb9e08dbd4eca05d7cde18b2f6e23efe4a6147a80c7a4bd2fc4a52cb8f9107abc837bbfc8a6f6c36af40b2a5d636eb946b71)
(pk 9 37 0x58fa5a5fa65051adce5b728aa6c620184589cee247d9e27f9adcda8d765eff23fcda7c6f3a9559457731e48e8d343437aee31f73c8f657729a9f51af375de0f8ac947fceabd0e20a9f5d97e1a25b99771557a359de72254d97814b2b3ad7d2d2fd1b49cb6af46b796e538b9c54ef16838bcb4b5ee0d054f80a6f39978953454ade672cf1acef2babda083fd9445ba2f57a2a359c4acd41202b3aa5534f9d4bc1a1f2fcde756231734d279c4ad5eabc7f7279f3153bdbad936c4aba8a08efccb5b252e12da7d4c14edee6dcc576cf6d8c456b2912fc6b3983e23a31ce6a88694a4a3fb68ffee3ff98e2394db5f1ace622ea082b46e10b5fe5547a0f608e23fbaef06a721aba0fd7a7e675ba756c8d4bba365d729de7f15eb807d483309d99a5a6f07f3f6665277b741a6f1579656e5717531ad9e57799e6629a1a95158bdf2cfa2b418d61cc7f796562a6f1206ae8b737fb80d3cb2bf55076af1e41a57ff8ccb9cc15bf8685aea72afdf)))))
(br 91
(br 160
(pk 9 27 0x1283d3293d82a62a3abd6ef2aa023515b0535660f26db4fdd73046a3d75db21bb6aaf410abaef6164d4afee2bd6d871df14fe155ee7b57a0f4d020edd759ade88e2a8f51a2a353da6dab9c1670a9b56025bedab94eabd3982c7a9a4d2b142ab74cafaf307bf94c2a9f9147f3f41d410583f4d760402130fd644cbebeb917b2530f3787bcf66f0fe238aa693edbb74983ec41e560c4096cfcb3bb46b9cf6a60b8706e33af863467504c0f5c24b1bdc3bda3c7823e81b7f3ae61bfbd8ebad9b6f73286eeb34b7530f1de077d53c021f0d07d6e9aa707bab13ac3889ee9ab44dfce61241a871dc06e07d1b05de7b1aafc779fc2e93747ef359a7d3586623d0503c3d2ef45c5150e353fb934ad4a09bc1e4f0b3d7b7b2ee2e2a35050de67348cf0ff4dd125975b8f6126d47b591aabdc13561bfebf96a0fc31de2a5dd971ea7cfe0a4f3d985e6e4eb346bee5c28d27a3287715415d9154fbcdb67b0d8b)
(br 125
(pk 7 23 0x36c168dcef9304d4db0f30fe81699ef0695c4ab31eaae2ea65779976a48b90dec1418a6a589c5d6ece7173fef8e103c99924616f84f86d7c1ac920ccb7b8de8d27917e654220d71056b7b462aa9d129cd1a7bcae6f5379a6837196e53f387)
(br 180
(pk 8 30 0x7b4ca8b28888a6e74d778f426a52ec5489fb939d773684957aceb8828bc43b907b84170cce80c50185bbbdcb3a12ccae7505be0317f28359fa2e304b02e509888c32ae532bf8e461bf80a26ceb19143f93ccf644ca803136b8436f61f666bb29fa153704eda887ee6616fadd3e670d29cea2a8d3fbcc8b0402e41eae0a985c8dd3e8acbadd4a0f2b9b410db94d5d9104cc2b74f8099dbfd5b6c76a0af9fbdb9cceceadd97d23fa2de41a4589149eb04a70e15b539f498caef68309417c462ae3690910df965ca56ed18dd9df7)
(br 185
(pk 8 27 0x41983d764b9cce0982a1cf2d20fbca1cda07e37d07dec69eac6b553eb9f8d2cfce7df30ae1efe1fe08f614de3f8ce833dd3abd9d37c7b0d123d99dd78b183ea5b295fcda88e3fc67458257dbe30fd385ecf7949fa9c04c04fe7e247b0799cc2ecaed11dd56a56d5877893fb7c1a75a28be74387fe66fe5d86e4871f44b909cc24394e574fbeb9898fa041a89b466f19c6f59bea1d4f6a7dcb8ce9e0904fcca83ee8cfcde0f7175d93c245337aba9c1f6d67566aff7)
(pk 9 31 0xc68b04e9717309e29adb0267d37a6acc06ecda350275e83d931386ee6fa2a717e93374f82bd3129bc73a2db04d11c0b9b9e29a0aee66f3c4d712e2ea7671826f6bea773a7c6f0e19eeed43dcb9194ddc57a2a744a2fdee264651e83d8267521a5cc28db25707aef9b793798328ba239e2277690cc730b1dea400eef37d7a6d1bb849831ab79b2d1a9d129e288f16369a9d717d974d539108b38bbd814477de6d227176cb2e0165df6d53e09b900824a5ced580e459e9c46dbb37a238e2ef11688e039bc37a9a08a7480a171334d1c42615dcca54ee2e6bb38e6bd0de6bd46d0198f88d3582b3504a56b8fdc79098eba925c38c2be737ba9cbf80b728cadb2795c3ea553bea4da77c6149f98ebe438911229723877495a437e31cc58e7cd4db611637d30ade349055305c22f74e9f7b868442ee36d4fdf78de8ca13b24378932d2661f8ded7d839335fd580b37e30dfee011f0287c270cc73283f1f257991a8327872c201c993d860e6aab0857987f8c8b9f7b9070e45945846f674cb53a343e6babdd709d15072bef9261d4fcff76f6398fc4b8d3ef320c9e9aeb9c84c3db1dd8bd5e04dfc837982a7c637b577b8695)))))
(br 182
(pk 8 28 0x1553b6dcade8561c2a7f35708bb9b829b586b2a9ad5a4ae050f7492fd3e633d9a39f1bb94b61fabb0cb77f1fc482a9a1c0f9f951a3db067822bebed239cce5b5b8461e573f72bb59731dab5f46a1d825fa9f902bdbf365379766d9a2ddfcda4367b4d15eec3405331f9b1de3faf4a48e25193f2622b8878b245cd7d5cb59a0dc65f82c2fdc42498336da6307d05863047f48199def60a37141d257052fc6e3f06a9d1dbfae80bc627d9777e0b0cf6f228c1a4fbfadca43d371fda448ffbec41c4df76f2a70bed279b294b5f65cc624884dbb933fb4b7ebc3dc394ceb53a68ab7c9effb2856dc44c4e2d39d)
(br 189
(br 77
(br 115
(pk 7 22 0x498c46be320deb393bdd6298d656600a4ecfae1b4e6c31f675d7379359731accf8c3c75e43b0d3eb67fbf86be35946fdf1baebb3adf17b0cc4957e1fbad34caa0a2a6dcb562772285b19fcc6833108c9b2e3fdc45f4cba094f9bc609bcfc874f1279db513c24c3ff49cd1cd765faddfe39168de138b)
(pk 9 32 0x5d1d4fcfcf66205f51ebebfd6f27b7c220b9a9f17e119bf9c73ab0dfca397fdbc59742fedce6f2621a79c326e91cc8b5d5be08e1721bfcee8e4d1b84137fb7d6f8b609b5d5a4070e07d7d3022e47e93a76527f1b3a182ba932588a5a35282b26d20c41e18bce416e701abe9b1aec9f2579eb85949d3579847e0204feb331194c0b79cde3fb796fcb8babf0de440fbb1778b9d46ec41bedf6e2e8fc343fdf036cafe0fc045a597d5db7d6eed6db2e9b4f83ff29f2db56ce9bc1a1bc727e78beaee4c0f67582af05a69671934e40d9f1c4b20d61baf4c4a9b5d1260597306dec6d4419f5b66d71772ad47e3fe09839727a6ba83d740f1bc261beeca42eedb0cc5d4fee55bca511c9f6edf3925834b7891766f093949918ceb1223c9f96e37e314cd75675cc1fdd7cb9535ed4e9b49e1aaeb18e7be1fc3a9a292c458641baeb2af1f))
(br 84
(pk 9 28 0x8d577d06abd6572894d95b81a55049fa2da50e15f86989f5fa1c251ae10989fa65db787ec6d2579b1c8aee82ed33f0be6a28ab0d0e6ee90f7187e1e1f890ad7997223e2e8559f0271687619265e419d55c3f0d0a91578542d5b890fc8b9f619e5b90de73b95873e1257e114eb04fd5ec3113646e124160d391f04a6a7d862bf293f16033970d7a29c58ba1a6a6b174547eb25a8d79d3a851a920cbbb04da0d2d5d588af5ece96fc329d97ca9cfc58a9cdca4c8307b0c8b151258222c1b6a93269122f848bc30ac3b05b24f9540324dcebc05f9dd63186164fb1bfc5477aed329abd0622cb80c514e2c555e41b04d6753962ebd39473f3362ee92de9f12304a9bc3f00cd69498de12de804ab1b753eae2ba28d516c60adab1cd20c77911bcb7f22b86a6d643f695bd4d2d0de4b3179090ab907f5375ce8a1b97d5a57bb9758c1e6335bd87eda69154ea046f45152d71ab8af408de8765d3e2a796c66c84a4d146ab23d9baba22731ac249cabd36afc73af1f2d73acbe177a9445576e52ca6deb60c5abcbbff15d49471b6c83618ae1fd239123122ce85b8694a9b3a5dc5dd8b920d86aff2189bc999db2f17)
(pk 9 30 0x5b170ca4f67795cba2bfd36a6bfd9d1ea920d55baabd63aab9cc37f4506f7f01f0d85db54f2d56f0a8b597221165d88831bd488b9d87c6452fd76724bd43bae17a22e63526a06f13965ab4d8ab5f27a1d34b7c51aca719cd6a3735dba5f84c2bd84750536e52da1db5d73f15c0f62ea3514b5c44e60937ef8fe1a75c21dab68dc34c04bf7b3adaa0d93dca9b398b441b1499c87b1b8b47b120f2d93d35153ee54da35c5c3f08e0b4f2d7706f04d0e0f72baad7067e3a8a3539f96ee496419b54d1a20d8868e67562225fadcea7ea4012927a6c5a7375d1a9abb72985f5c5c3e62b549837189316e77c82fa643f399d4d04c879f114993ca8622dc923975c7e65fdd39eec2bca33332c5a3ff2155dbc85b3601008b5fc3f0d034feb54d5d1769b75cc2ceb1b853e5d06815a9fd97e2f160cb75c5a3f384264f677c8a9dedd016f0b9416f9a69a591f9349417aca78567ca70e1bd0eb58a0b4556a3546dcac19edab1fa1c2a4a6b026d1985fe252c8af1706c5872bfad45a0caaf5ba2a77e18f2ea7e3e2d62d75b209d0e571cbae1b84ba4190f26ceb7c1f65)))
(br 84
(br 146
(pk 5 20 0x25859e9ef0c5ad235a6b1a2d3e68edc734a45f29c224b29b46aca93717)
(br 196
(pk 8 31 0x1742accc19a958e29491b9b4b60b416a6848df2649aebbc04fd55e8b8a0f93eeac41f5d2dbfc6b579d6695c306f3d956c988aa033e8d4d110b4daea1f12f42cb2a5731ccbf07a96ec48ea575b324cc62d5388e2bdcd4813dd134a827ca11654268d1c2c42a77b1abd83161c6f2ec7c1e6eae86fe5298b54a5925ef38b6e77f9778b86316c637916ba8759b9dc21a8f8ef59291adcaddb5174553e736adcadd3666c06534582443bcc3f4faabc1eee133155ab0d629369566e52ca6cbb8b7c8291f398b453167960cc22c115095bce6f66ea9b8bad54ae515399658296b5f59b65346b2ee4cbb94f3e059e58efdd792eec4dd5d368159abddc5d9f2cbbf18a4d4fc019b65)
(pk 8 29 0x1deeae5baff36b84a4832f28a2de67b0953b6df4067c27d0da2b922c257761d34d8871aa822ba7e4064fa8bfc8330bed783ff29f20f9439bbc3c730183b2c97e8d5bb947e6f2cde434a623a429579dec3729f17f1727f180d6eb907b849f8d1103cde46e9575941fbbd160d27d77695d27c72a7162d75f709cc1eaf7a89e46750365c22045d0b56515353a82fe93a869c8acb4595ae31cd65af08a9899aa637a1c026ae12d53c03ac9f8c64e0f0366a345e1be2b943f6d59a7c87451ae19e7cc9f452a1dfd4f69f6183cdab32eeba3bebd00e151a9b50759a6c5a4b4f9497718d6438de222f79b94199ec1ac63584bd125774853e5a5157e054bd66257927a9b68fdeb5bb74cb6d83de675122cd0db936c6fd2278b45dc6ae0690787af1f)))
(pk 9 31 0xc4b7b9c16cea6c064ff5ca718f2cc5b441d784bbaea37574d493675d7291be9409574aad8fe74084bce639aa50276abb70b6c1e031bb74a4ce949aba854de6d0fdc96dfe2d3ae75f1a6f1719d630b6df661065564af4638f94af7ac3f37926e1fbc169161b56ff7f0c62b846eea0f59a946f729feca3957a154c397f7539a7cda5bc6f0be3ae4dca3d9ba11dfe1bc38ffd5361bed43f9ed2f526028ed08f141f091ef06143462775345e6d04d1d9d6e675097afec903cffeb3cb36ad7067e23b7f5dc5a1f91dbfe30737fb8592524062d6365dc5e11d1d9d6617d5d8dd82a44389af05afa37019af9bd8dc5d276502faeceb3f86fdb0fe1e13498ff8d345a5352fa8300fc35a808b5269f728fdeb2ee61bfb1f23d67e3bdeb3988d11d832a526d0e42615317097625e59763753fe8ccb309118ed83c053fff385e45ece9fcde154d07b6cfe93b29656317b85d707a682ba849edab27bc8932ac4b21537a6cc6ff8673ad46f1fcaa0c14ccdeff395d8b))))))
(br 140
(br 146
(br 163
(br 127
(pk 8 27 0x6fa95ef14f3f5be5253285f739cb3b56c330c0ff61f1d6144f45b35051e73860d9e348de727b5f4f9bb0d67a47dd2c37b93c3eb37113e0364a0a96acf544695dd1aa55e4bc6660bf68fe13c8464f2a7de90f8ed677ded582f1a8f520eb2be42a142a25155673e1f6a9e6684bba8f6d00a3c556939c5f4da687d66d545c6768460b79479ddcd96959be9cd4bed367d9bd3)
(br 112
(pk 8 25 0x4f138ccb869816157ee8c53d3d24367ed04ed00cab475461dc0cc3b25e8281663fa047dc6a3a99ddcd96f92c28be30b06ab2d09e27e952e13239ecc72d17a3bfb282f79b398cefae5278d24654ab79760b83309234932d4a322566a8c4def698073cdc037d89ecebb292af4f4ec89fda0251c2cc24da5a22a26d25827b2ee03c60105b19efeced2f399f67a2f95e9f616968f536da1ef0580da9d6e8bd45834702d2cf677702d48a2e7a7d6c9b54a6a2a01b04b1dbca604dac36fa28a3b48139e9b0c031412cbfab33bb984237289e8a5e548a97a1854b49a45e804329ce54468efec01fec53e13e5e31559a91b8ee1e85298a918b37cf554b4767381cf6c11788b9)
(pk 8 25 0x59a9a682894251a9b7bb54a6a393766e526d1ab793c29368984ce268913e8eb35125984a38533fb814a5e48875bec277dce902bdcda233e2968c1445c44073902b89b4f72579c30cfa5352d03baee8ca8d05c9ba3892cb55cacf35409a429b694527a45a9d826d29fddc2694b991c96a748ba6254f9a757e8594530a5af5acae5158493646b25002268e4f095d6d5985e62c073c858dec682d4c9e2572b0daf84ac232d5bd7f613e344e8d5db46b336923d11735f0c96b29b2f5a0e52f7507066f85e04d1f0caa8de2df665a34c24581b37e5a27d0465eff2c8b1b3c82eeb54a84f295111b745eb2b84f785f15b3d1407471bf174c64d3aac3c6291f)))
(br 166
(pk 9 35 0x22a7d11d83259b5daa74b3be4ba6bfc651d816c69bf76895456e9f15804fb832a150bbe60c8b0467ec51597bf739f7ffe445df9b2d40e0af94f83c25c5dfe321f4deeaa2cd14a83c6e12cf7f92e3245c737908aca9d7f8f511cbb8d6cf87029366544415f0dbee289f36e16783dc5c2a123d5a8accee13809b59eb707cf93ffe3c954fcd2dc099893e1b1f257ad65c319fa87325a6fc8eaa353d5725d47aff2f09bf5a95f54efd87c9719439861601e2b880f92b041eb77af0cfbb55949e4b4471792eff4682a9ba8551a6d292c9338492e8a3262e7438bfcee9374121deb05a9ce2dd717751580a683dfe4ba34154d36f2c1f057ec888ba82ff43b651e5b8cf191267bea9d1d99dc5edfe585f11bf79c12f67178d944678fa3984e2e51234499cc3bec4a2fb6a18985760ae573a11cceb57d370f046241eb52d40e6fc25b469e0ffb832dc2311bf4dc3c2f82ac7a696d47126fc022dc9046a389874f83224893ee2ee75153ff91b3dfbebfc453ee7c1d25a85ea69b117fe9d5)
(br 101
(pk 5 18 0x88a84ecf87053083dfeb56a99621e2f045efb7b8dc22064f)
(br 155
(pk 9 40 0x385a321caa6d4aa3944bb83b0bedb60cf6733688cdfc7d1d1a32375b8cb04a3e8e51edf494e2917e4b201f28a2db578d4b28d15a6dcbdaf3d4b7a3d378647d28a5a5ce62f227c3a36d4a25159c7a9dcab7792bbe478738723dd1db1eb523cab6ce2d520826895788cc74b94eb5d8aa96b9d56e8b1a3194d919e2357398bca2d5e596aa344b243c4f16f5153955299dccb6370adc124c80f7dcad2db0792896c78c716dc7c29d27df168736850a38eb28f8dd54a2671e2da5dab5336497a59051b31645e19a6cc0b144a3ad6a8f2a53307a4c61fe77ce3f647b3864b474e1dca55468e9a90be75b56acc4b5fb09c7321ede54ea8f151f0af7cb55f655368f693244e10f8cb465a951abd66352995ab056a9e805d6687df5ba7b940828712c6a7df72b6d6fa31cede6fb5c2bd4b65b856931cd99dd4ae112e121e1d6627b59b4637f6e29126d79450a88d452d505b69b7331b5c0ba6c94dba508faef99c1f471f68f12878d111e811eaa12b4b1cd948b587eab3df1e9ae0fff)
(pk 8 27 0x14e915da95f50e11a27964f25f938ba8ee50bca82becc24b518b5042f030b3f78321c9423367d8ab1da812a6f7a5472df6f24f51758a04bb4c23275b523b643b647691f70a7a92d02f4ea5278470513517b94c4ffa4601e6ce62455328172929985d79cb663a3828c9079697824a56de33d9851d95525fd87d0be33191a9455362f01acaa29a4b4ca6a7b05d9e9952d118c890bedd2d9bf39984eee6ca95d5341456831e26a2c89170e8af77122c8f53230f0161ffc0bbb544031e12fb9c4dcb545a8edb0793c6effd5)))))
(br 154
(br 137
(pk 8 32 0x33cc15aa914b07cc38e7d30b5c1525e328729d1675a999fe654935243ec9e0a9a8e48ed1a1c3bfb8f33f6c8e2ef4560d1e450a9e517d64b758e6552d2f27bb4b26b92d1303984a61e59d16d89ea7c227dbc6a8f64a1d8cce3e2cfca28ef67d360df6c6525f4a58f1979a2c5f05a59a2d49850eff33b8bb6df6facfdf11ef30f33acc540cf279f3af32404547f341f8ff524c933da9ce78289bdc176fa6abe7c02e3f52ea47e36f47c4ba70ac59173e1fe08e2060bff625fd22327ec5dd144ae76f83b2cacd4d3e8d9b8c9cd83479e774ef0fa68bd0eaf0ef6f876224f118777fa4cafbcc8f3dffd11e077328e0c73794b1df5e547adbecea70ff061553c519ceaa79351defbc139abc254b37d770dde66d3e04499b9eb9)
(br 127
(pk 9 29 0x6e8a8f2c8ba8d44a4d1e9ff933858f98cb6b322a5327a98e1d9ecb8a84b233e31aca6a7c17f7702a8e87124c66a27a7d472dacc549423f43fff521fcd83e2314c13ea6c987d154d474ffb89b3f4f88a3417ec07d820bbe9bb74450e7bf65fc83f143f77b18873dea4dc18b64beb0ce3e1fcfa6c558227c5678d4b6c94ca0a8751dc2d90673ac077b8fb9415c2b3524bd7acd952a6c44e7cba8efa2a377dea81685f0898fae8c7c9ed56d8dc0597157fbebef7c75c6a54d279b29b7d498a92605f6378f12c3fdf7d65cc2258eeff5d911decd96ea3c6a0fcdd922a0a6c80e8ffb00e0abb807730ae082330b88ee92a5f587e2f2ae217cf8124d988efb1acb2968d5e1b11773a7cf403a1cb69ae75053e8ac9259671f8322bd68edf5de1b80e1bc51ebfb73a652c9e86e4a7f95d57239af)
(br 117
(pk 8 26 0xcf33c75812a249e51d64f3db30828a8f0405f583738c9104f0b2e709d6b2711adbed1a26f59eb27f946c8ccc817cf39e28bbed8e2f39712779840f707973c90dfadf7e456cbcdbef7609de447c5bdc2a8cebf5a4e9b6bea50127c78252be13bb2ed1b8fb7d9ef37bcf81f07f6d11cf112e725808ae443bc7f04c1fa613c87fcd365bc96f36d857f2299aca447bd422f75969aa31bd575336d3e7c113a9189cb8251e22e77aa31bfcb9858216bcdf53611e79fe30173ad833bc7afabb12b3d97196449627dc46bc12ac6593ef09e6151a5bd854739e3e2c3afcffc221571794f93e6ec1b2e616fb9)
(br 112
(pk 8 25 0xb69e5e01e1120a5dd14d1cd59abd24c6b0bc4fdd09ea544ddc2d60cf67ef5894d0173e81134c01121e678927ddd4a6fc24a4de63e2903c67acc13f534d36406933099a65151bd043f1ddcbdf7eff6f92def2d144487c1e6ca6d4a2a9a37353900b3c1ee12784f2d91bddf54e87c05476fb062406522ae77adb41ccaa37deb294a4e0325cc6994085f2d72824e497a99406dd595ca93bef67f096d5c1fb32de2a2796c0919d38aea48cf3c51026179a9c031983ca6d5452445bc8d14231ff583e4f969f87ee1079b29b7d0ab9386cc970ac5018c8760440e54aea57de5334129b1651c198ec758881dc93d2dfb2502718df825bec97f88e32f2ee357d1bf5)
(pk 8 27 0x5468e99472a6b96d833d8972b3cae52a5c2b1a05c1e147237af13e6a7c0af9121792a7cf68d6a8f81f8d15f71d614d5f44e9ceb833b53c256ba3b306fbee27946249fcb86e1bbadeaa8ec1d93c7706e25a32337e7791d87decfcfb02e6e960aa784f2be497539d6178568e56157944f52cd0af4722d3e1469470a2d03c1bc587cae9a5dce2e78bd9cd54971273fd4f82ed80bb945b19ae4b293cf557ff82aa62352c6a677b04bb9e4a9e54904b641eb395f2e9f7529d39dae7e13f1f4545bed3285f0972a84b949a13169f0a8f98f744a63154592bba8f47c2a97b2ee128dd85a9f3f24fef4629dc170b9c2b4fe8e69a96eac2f1fb84ef3d63aa8f9a3a082f4b4db7582bb3d8f4bbb066a64eab937a26f078bff91)))))
(br 114
(br 155
(pk 8 35 0x3395227087b0da4aabb24f1566a35477d8df5947b483dc2532aed291bb85663e5a98fdf23f9c2aeab204d6cdf51fb268d1b04c561ec3692f0c77cf1765a4e283b06039b68f2b5bb0c4ca5e4f51c16d25b7084c1ee61500d33c5863f697bc3b4ab85d5d9155860fdf57be46fa492137098b0d4dd976b4aec4a8ffb16c89afc689049e68e0909d78a267ed6fc64ef9d6671bb84c51aef0f78ebf21347b0fcc33ba87f2825f64d7d82e6d8f37ee53bc47046ff90a154dff01b85ef855d68e353d64f1251a24ccc894fcda437af4161cdf05f47438053d6eec9b4077f8dc44a824070f29f94a3d788f0f1f88f0809cdea7782b0474708a8766a8e8d30427265d)
(br 169
(pk 6 20 0x8f6799fa5cb1ae57393d9fe4148f2267e1824ac98a6137d9f3b77dfe60a3dbeff618888c5f3cd949faf5ba1dd597)
(br 117
(pk 7 23 0x9e988aca4ff2138073ccb30aca3761b9d4c9e54da4b65da56f2e8e94b7cdf9deeaaf2aa09a349661a70bb4f6c6b075897351c134e53df59496cb8dcdf9de61b7764278e782023a8edf2adb697088ff82abaf21416ed)
(pk 9 28 0x7d84df2cef3651edf03d4ba38dfa392e270172f5992ecfb789f8214d1dcf4ccb0ee1184c09ea9473b69b056409c689305c28f07604ed2248d65513bca4da2f8280be3d2d820977df426d514cbc8c4982a67599fcacae5052a3844f8ac71ed2c16ad8661791f9968d059a4d04ccf4d2a44df479c2e5154cf8f12efb068f44cef49d3ccf3704e68c272627dd99ea7b68d597ebfcc2278170dcbccfd28399627d312613d826dcd28fbb7fd1cc151c1784ceb010ee47c23893daecef7f9e8272e09227d08f517a3aecddd6e8d1225369dee57f9ec44a7834e68c129785e8f13e99ef7c7ef222242f658f968db9d1e24ef3684cc228fbe3f7d766dccfff2a530ad15a4cb739863c139a1564851d04e7d690f066af5d93bcc2b74d7f8b62b4d30b04ad794e02eaf3127954d078cf4ca7b615ae5a284c1d2260a5adc27c9816784748543a15977fcf8f2db7aab277cb7fa0658f11ea4d3fe7c9a14d34cda3f5d))))
(br 94
(pk 8 29 0x4f19f41dea49a941d295ba2b3deb0f6f9143bd403e5ed4ea249328e24fb82db5b8ddeb1509f93a9ab2612a71463962b38cf9e46dcff324c8857ceb11d4ee0cf253e8eca49d66714632e6bbef5537432b04070931364e2e4f5ae8a382396091d8f3f12b0cd2c63efd23d2ee49e30491609effc98f842ada63f74fd2eff55305314ca359653edb76a4c447af966c8abdcd3826eea87ee22563b50e423126c9fa9a7c6edf15110eba84c72394cafbd4eabd36fd3cb4b44adebb46e2a3d0e85aeb1ec32ebd80fdf2f)
(br 110
(br 178
(pk 8 28 0x5a81d597d7facd3e22e839bbb4687022dc7ce1010b44677768ca75ae33159a1c3537df03e7fc8fff27a713c94f834d05d4133bd54df8dcc1db83d4cc5c8721b8edab6c5e3d7783e2ef6ad90ffc62d0996a9249cacc7a83d121c86c2fad487a73bc438f8b4a4accc45e6c98ce5a7c4998f4df8eaa87f58c8d4a4bd54ef311cb7209a891792254e465456f2ee788bd4a6c8068e9aec8b4e2359e44486cacc6130261ecf537177d120f9de729f3c9165fcc122f7fa6826792243b8ad4d9522be352ca9dd0e0f60d071bae944ceb76d81f168790d8d65077ca5a74ef7fb94c2e2efa73d35a8172202a8de65d8f)
(br 90
(pk 9 29 0x1dcf14a3d8f4f9e5824263e0f88d4b95eb23f492651bb4520d56d46135df53e28ca5bf035a777ac8c6db7e0e86aa129fbe36cd88f679bf28fccf58fbfd6df94910a35d2956f4402408746ab72f4fbc965be9e5af28299f6fc9848751f4ce2eba2249c7c7fde590be098d6796a67cbb53d3755ec8a5ae0eef9ef4a2d6943cfbc8826dce59f0a3fb8e9f7c9bc40f6ff683aba3e090ea1c131f9e07bb81f8f016f8ebb41f52b72df4aa75c2a8c939a35f582d69f31be597b88a9b85e624ba1e8eaa34fb05e66c3d08c6f85c2d025b2944a91e244526a358b3360fbbb847dabb3094edc1f5da21994eb509113d9ddc6b798261f2e29d3d7279e4f8d6777a6593fed4afbcd972d53dbe169f4df23dbea64c16dba6ce75d798887a5203eb2d72e0be4f098e5936fa9c5622875bbb536f313d767c7c5acf80475979aef)
(br 74
(pk 9 27 0x19e79d27137eed4996a937f8268760a3df2cfbe369ea8cf21275bfc083aa57d11fa4ae248fa748f93f59f78af1fc21a4983b51ac631ea6547fc79b235a11ccee758e51e25b679931b245d518afc26a211d1ee54ea238f4e581df2c138b94254dfed211c78b4151a84a9df5ac8aee70b43a4f077c9c47c7dd3971c8260f8d54b3cdb1d0250f53b07cb3ce261398f46a736a0e55e331cd9c784a72cb5cbb688f697d73b06ff193d63e6aac85ddaa7014b6e50fa23a987765fd669c134c798919ebe1222cc3a578f5d1792627ae888aa88ff112be7a6cd36a2b4782647819e0ccbae99f6b6e17889500dfdee48f5053d1a62a8ce222322b4da3dc808262baf99f4e9268da9d52599a43a479b2e2ea55172931129799a40e78ab2e359a98271758d23a38d1671e919996db1a8ca6cae3e4d8bf543fc773ca7f36d8f59787089c874388f8759c521e234660f95d518d5ce2f19d7c06ccf27c3b2eb21c6d5145e0aa6573cb43a3d51b2e03c2ef)
(pk 9 40 0x5eabadec93653297bb52745720a8f60cba0b306b32cd740b0d25775f79e789ecb82cbace504af348ce1cdf2b87a570283948c8b2739ab595ba7da3b504d11ddae51e8aa4ce54e872066a7b3b8b9d613ed5c5c28b54f65c7baf83aaa89ef780fdf63e4c1bdc8b8e7cc1681c520777ca54e75997e4654a9f1e82ecbb6def0e1e59cc77deec13cb7985a2a797bc66822907f7cac87165359e3b52f5c22b6ac906aa877d2d42d48d65704ff2ed3c814fb3d973ce49ef504f366528bd72ec857fc9b8aca47972d18dc17598260b504a64c3c5d651c9168ce39250f14fff0e43f9ef8a57707c49a7f92bbfd450edf79fb9a974ef33cb32d8cc667775293e3db4fa6c8eaa9335058307bb5e6f0da2fac522ba4c03ad4f5abebee107a0e6bb0473660fa92cca488ba118b61c3652f67c008f8bd359eb34fda8c889b2571d3d64ff31c9d17cf078f3daa7c57c3417796ea09afa333cb1cf0897bfeef2ee35fdc450ea99a5a165b8a96e0741d0e1d1bb2ef6148595f61b710043acbdaa3472145639098f5e69f19d509))))
(pk 8 29 0x1358535da16aec1f9272b38dc2f566f351ccbabbbd45f50e735b84b975ca8db9c65def0d85e9c4162b2ba6abd2ddba9f87cf3742faedfe1d02dbbe93ecec193f5e9cdaa96f17317925802cdff9b798263afe9e64cc5db52d5b21e6d46bafd7a1473e0eb389b7d7f8eab99717a5b85b0e3cd5f7487cf2d42d5173b54af675e151f91d25b9c9e374d12f6fa61f78b9eba6a3d79890f9e9a22c91b826244d8ebef5bbccd7f2efac126e4b9daa4b0cb9a9ddc24a7c2d9849895edf3e893ee4989f55f1b92d2e5e598558ae71f68bfcba5a2e4361684a9de616e479ee717ca7bddd2dea30bf7c67ee8328e9f4ef620b02f47427ef3d6eee799b2fa9b7969a4b8f))))))
(br 139
(br 154
(br 145
(pk 8 31 0xa70a86eef6be7ecf53abc461306bfce744a717cffcb99ef7bb264dd9972ecded43f8bfc21ff2e564198403f409b7f6c2b1e3f8fd071ebed9d032ed9d7fa901adf5a9c4f68f1927a2c7ef7dbb311e7b91fbea68834f78ac1321b0ee7bc6674c1bff511e47fbab8ac0186bf89dca43679d665b2ba981a54e7fa9b39fef67ba8f471724782efe7ece8aff629c78af8ffda17c2753025901dd5071e9ae15a3e9d5f8c01c71646505012bf900425f73f3fb06c68d458585715f6a98bf72ec9dfaa6a9ae3b83ed19e69dd55edb7d00b388fa7437be33c3e3dfe51a1e256ea3d679bbabdfd4d9d7dd3bd8a4eb0553b98926c3753b1a0e3afb437c1b7c0bd1098eb3d25dd9027b604fa9cc52c1fd14edb0992ef7917766fc791e2472f8df048f1bfbb2eff0f)
(br 137
(pk 7 27 0x15f52c10fe4c3eaf87725b0486c2fa920d27dde5a87eeccfa69b7087fb94fa4fc9783f1e799a39f5c1f8e54bd6e69373b845e8f4dc587260d8cfd26e679e70ac7844c844bc73158b29ebc3f0f3b66f491aa329668b371d61f7129dcefeea1f83d06df)
(br 172
(pk 2 1 0x3fdc91)
(br 158
(pk 7 21 0xa544ceecdda9dd4f63757b6ce224c1fb6480e59548ddf7a6553024fe03b6cf67e9a4b1e7699e1f1953e352cb1606f09a3f21902fcbc4baeb301ca53d9d75533fa2ccf1e540d8d3476a1f)
(br 182
(pk 6 33 0x7c3f2471f60c972eec16f5f43f3263ccee9e609926df5641f2924aacc04ac570b23cd532b3d9d1078f35d837f0cfdabc0215c2d5bb1ea3449776ad597e0f9124ecaff53)
(br 167
(pk 8 36 0x5b67857ca6c6ac64b9e4ad1676baefe5381857541f521fcf87ed18919ca5b6a2b3d52ba6c7f2a247e525b7ae928b17bedd42ff68f273dbc2d5beb3c0f954a457e105751a92db65bd18e6de3de0a983bcf5f91f65d66a67e5b595163bcbd9ee10ffecda2fd4c16173304e5a315533a2fe45e7fff1518f9867c0a1fce811c9485e68c67151f3f4596ffb730047e328837f7f490043e7f3e1c817b0f7a85f184ed308132fd94eb9d0f2e6778347372017117b3c7c485c7f60965eb848ae3f1e478e36515792ee7f6aa2c6a3d8d07c17890f93fd76ade4aab54e5cdf69b3faca3d674c8ea6abc9e9cb3a3952c173b5)
(pk 8 38 0x1344f78541a529e9b3f8ae4a9951672f20fea91eb647c1c236717f5eec81f53d402b7b3b82b844a2633ff9ae3d39ccbffdabedda34183c71e60cfc7a46e123c9516b51ce57c1baef3fe8996baae60bb279c41a83646f554d13ca8af32a32828474e3c2335796a893223e8bb2af35c7aebbec86cce08e3dcc45dc247d39fc4797b46bb675c2329f3ffd1aa2de5ff820fa9be8fe640fea9ce53dd9fade47e345868ef537dc13059dcc719417f8473ff5aa26564b3094a192d47dd708c49fd4471fb3f459ceb3d50f6994c5dca4fd83e417e7ca6ae4b931ab6a0689db08cfa7d41eedd4fc538289a9c6a8b7f878e652936a9c473c765)))))))
(br 158
(br 137
(pk 9 28 0x11e2f60f38345451bec4dba267d1e85cb7035a976f35aba2e84706d399eb700d4879f99fd54dc2018367cda67a4c5b81878f493a7537adbd1bb05fc0fed1fc8f03dfcbb27e7f3b054d262a9f1e9902e795bb0603533fd2091fa3e2c33b67923c3d9ee7a2c493e3f67e09ee07b97d86e553b047a8b15197f04a274812cf44cdfb04fd3d896e0f79af04fe772e33d8953e371e59e9ee6a63b32cb0d1a33cfd13799d6db76acd3e2f1569f2af034c5fc0f09671f04ac613989ec3f1e02af03f6e8df7791fd9c1f8fbdd9ea447e3f30a71be9ec5ec331338fd4e373d03c758e99c1a4f5d8fd1e5264a75798adc7bb60fbec7e6952fab7798be3f8f43757b3f50fde5868f70beb6c2fbab4b88a82a8f7f8ba399e011f94b13c454bb7b37e1386fbeaf2ed161887bf8abdc3e07bd87f8c8bdf5789197c55a4da7f6dbbc636a6b87fe73460f985f1f817af0fb469aea32675d)
(br 152
(pk 8 26 0x53865b633b6f3d1ea77bdb91ae2ba9a7b7907da38990d877769efdce836071192e7b7d2bfd46fc3f1fdf1e6dc655ef75bc976f85f09cf6e9347175b7766b9493e1f01a69c497192efaa8fe629dfc567145b24dba396eba6e515b9b4f68b620080f6eca2de3d355e7b159523c322760d4e84741b0c9de5729538a31b8bf7ffa0cc14c7be3ffb87bdf06aa0af70663f3fb157a2c9700b8c91b180ec4a5454ec1bcfa8bf6fb389)
(br 127
(pk 8 23 0x9a47fd7d81fd74f8dc9f7173b3a0fee91a0fcf03ffacf0fbb578edb76b8dbb32be8d05f03a681ec6ceb0ca58f536d34f6a77d0fc3cf47db18b074f7149eb19303f45baf70529cd1e33f4d269a83e567bd79c413e08f43a0ec9944dd16bba68e7406d7683663c115accced33655e1ebda9c6a678f4fc8fa8d1a3afec5152bb57ade62b3293ee0587c57edd519c76c2f8741feb47)
(br 112
(br 114
(pk 4 11 0x18e349b6d6edf1b8e5f63470acca129a5d)
(pk 9 33 0x1d25c65fdc2712dacc2f9b60ffac325368a8063e152f0cf995fc4bae0ae72b846a21213b5f013adf402b62d950f84aaeebbedce7e28c3f7b0acd33cdaa46d96a9ba8179d08cb31f7b8b61fa701c32c4f7948a4bf03c0ca2edb01c5326eb9d33b9e37712199a675379c0f7d7b29f5cea7e57d229475231e9489313dbdcfc01c07a47a2b9d33bf675eb8e3c2674073146c550501accbaf7708ab0cae3e699a6d4f0cf4775312b8aaca778fcdbbe0794e3fa8e1edb1d67a82f31fcb7faba3d3880e7dce80f49bcd831e80c7d3cc11b4752d2799d17c0738fd96e0f62078f7a944bbe7529fca89e2eda31da08ea087bfa5dda30ee0ba9767a2bae80fd703e68e73238f68e676ca0f992de7e2799ddda531150deddf5fcd9e49cd75523859f9d1579a69fe9835ee96e6eb10f709f73a7f4d2973c634dee53015db2380473da238f474a6b78adf4559994c4e9a03411c3af763d3f05a11d9d799ee4cebab890741fa212f32eacbf79d70d79ddf0efb72df3a5db478267bdbef28ecf1dc51e9d1ff6945b451cefd19c2facbbd04952e87b12c431527b750eadc93037def32e8f8b7806dd3d652ebefeb89e5d9bafe3))
(pk 9 37 0x3168edcea3ee734716310f7d29990047e8e51fb23702d9f4e67a2dd744f3a19f473de7ee76754cae372782d9413e604d10f9f664a8246d61db9ecef594028dcefb96515fed2e191925ce27b797b9aec90f1180eecb467887f1d7585f0aedc159e930769c37756301d0735ce20acf0be320be74677b82adc676e8e9f0cbc890a0fbbc81b25e980f252b9d6299a99f5ec1ff26b82b3d26c437315353a4d9e0b99dd7432ce8647d4ef74983cae19b75d8482b5f67d13b4c52637578495de6b745a98280ea53415d32abdde7f6333d718faea380b3d4d34153c2329de893ca407066eb8bb4ce27bab82b3d167e3ae898dd66fa0fb7794596eeb949ea79a38a48cc694e687f11c32143a992febd67bae0312b3a6ca238f8b7c662ae0667dcefb941738c95d2e1935fc68bf3dfd23d)))))
(br 166
(br 146
(pk 7 20 0x1473d94ff9342f0c19541389fe7bd2290f03cdcdfa208ffd46d40bea9f0642c489ba2465124b8f5d4fec4df25c3dfffa5ba35130fa8ea7594c4f7951a54454c91995ad5472dbd72b9c69623e19e134c6bd6ff5a9108dd2b32cb3805c4ff9b29b64d2fe5ac4717826dc22971915d5)
(br 114
(br 119
(pk 5 10 0xd31ab7a79c5661d1dd765cd50d5b9f5742365)
(pk 9 27 0xf1088aa7dcc09c998aec6ea99846d43109a8e22ff399fea38aa7c135dcbab70ea7ac1b55bc54274f80b2eb725a916a22d960bd8d7caa8e277c3711d63991c18549b5d5d8687fa5be366d5daa39baedf54e6d2cb7ca66f81594a86efeb3349587f2bc31be13b65863769fb18b552c7fc10fe0b1fdb9ed657d0d009e46ec3a38337f88df5764b313df5174c67cb504cbf36b043c6231377a7521cd48de4c3117da31ccc5484e698d5947fff22ce398e233d1c3d733dadc7fc3098fe67fa15e960cd50d0c36709aed64a3ef8847671bbaabcc42bbe7b0eed2fac1aefec2dd4eaf5bcac34b6a275beb467311b481bc2f33111a60a242e8161aaedbff82e733d8ba0703784c4a717c6e7fefb2e9f01e9f67154e7e146d137c4944ba7a931cc86dc27f1885913ae0a4dbae5503df7b9dd971149988495b7a2f0ab3ed5b8408ba2ef2a353e12df59e186184ec452e645ce5d12385d76ec8dd6e7de9b1b94923bb2bb2e868477cc30f49d9489adcc362af09f30b7b5709cdd9035fe0456a72585f0f13f12cec18270cfffb306125d01c05ec3dcb8dddfea4b7b32d43c02370f6f113bef319e4c936347cf))
(br 110
(br 105
(pk 7 24 0x2dc2744cce52737984a1abf84c33e953e137577835a8ecf12a209813ebce738d41a13fd26baff82bed6f5297f6e73292e9e596dca0b3da6c994ff0b4de7a6d33cdfea29b0e9d42e5c06bdb2e3693a445f61b006cd6994135977cd7db40367d13aa3bc13751eb8813056e34ecc711cded442fb2e9b79bb5aa351ebecda9f75220f997229a9f0484caf948776facafb60b1)
(br 91
(pk 9 32 0x2df941a7f0be8d96d65158aa44ffd1a51d1a8db9c26a70354a4c4404770dda8e71d1469b0eeb739bd54ba0b4e530380b2ec1ff2d41b5e8ef3d306da0b9ffbe1de271eba828aa5558341b1747a3e0d016ceea3dbb4687bff45e6933fcc973227f03616e05ce8d73b94bbca3fe933988b88ce2fed56515809bf68e26ec9d7494e2f83b09ccf6efbcda3d293982edf52a8e34ff80dda3669f302726539cc8d9947033bbedd833f9bb8a3790d7de377883b4ea215f64f24633ef83d36ea2fd48f4e622f3127383aa7ffb4667010f92382713b73fc77dbd396fe6520f00f67054d6094875ceef79ddaca1dcff73498e625be222ed9db4675df93c8d4f434d1ddeb572a680a268ecbf5da9582098ce12bb7f878f4e6df37db40f93374884b657bd7cdd197dd28c97a8ccaf8f56a08c4de63dea697b054696a5508f96fb1)
(pk 8 33 0x26595fe441674e874bde43f6e8da11da4cb90db10d574e62bec10e9e93711c24eadd5229751a91710d36a376268cc3b95f09b894a23a82ff1ab06036398a36959488344a16796d57ad5026fedf3ae3fed7a8ae2a7316e132f3bddabb2fc5536fa0995e8bd65d398f98bed665904cfb88040212ae2ab34f9cda5feb2bae4a51af4310bf217e4604edc7af601310f60b7ce770179595b4b51bc98122a166245aa0081cc4da22937f0af87edc19a11d518a35bdf69f157491b81a1741b3ad4e06a97d44d82b5753d61e930348b7cff6d3fc3e0f3fb5582936f88f5d652b67)))
(br 94
(pk 8 26 0x32eb9d7cf0488aca15ea84c7b22c13153a93670ff2bd2a754a59325bb57e822c4bb86fe6a9e860c2622c3524f64a04cbc7932ebb3e11c7f46beaca2a0b112e9a833fe73bf8d469c182d1d651534facd3866472b988b7d3f54e9a4e6447bba09d4936f5b3f7c8cfe829cdeb7dedebaecf39f574b95652eade5befa8ee137445cab2b8547251fcd4faa52e7d2e826e204cf6374f989488a6c3319ed4a380725adc261dd76524b82be9888ad5d7594547bd4256d)
(br 196
(pk 5 18 0xf6c360c269f750acabd54c4d55dc9b778ef323dddaca5d1292e357d)
(br 102
(pk 9 30 0x15c3fd86fe0d49b7c44e6f6d5b5f75c2decfae7305754fb2e0ba8a8ed5b9d74225d79adecb94ad5be57629b1747f3c1d8d006c25afbd9cd36570fa5a8d3ac2cb30fe1aba2ef539ad4b3577d1ba34e24b6f988c67cdf0f49889483d86d1c4b38ef57bfc133d9cc24a5bf3409de983caf5401f5f0ba2f8e6b75165f5f6a90da4de75e579aaf6fe35fb739bcd2c03974ddc1baeef2bd132977548d7c3d456f29075dedf499b96eaf80fdbdbd9cb79f057fa0afe7d679c5365779b2f5eaf457352914b98f7be0eaddde04e1b4728e9b09a69da4448e6a3a6c4508e5d7d1aa8e6744d3edf2be1d7fbd92c7384711054d6be9b3fd76821fdd70bf20ebfc1dfadf0688a8a6e3b235c4a45ed5c914c22fe243dfdcb93ca33e52df625d88948488473648d8bae7fae96ff7a99197571fc3c04b68d375f6de93678642abcaf11d51cc1fbe179a8fe1a07d1cba97)
(pk 8 28 0xe57383409824174db744a3b369d61a76577fea702d2c1ec1a3a7c09b5455d576ba936733d5c09977061ef3f0c2be78ab0e260cfffe5ab6533c1e937509626a99f6522096cde62aa3416e115a4c1e2364a8262c304def289d93544add45e60a570d28ebb81af782668f7826a2ff51ca82489cf3e05ea7973be5c5dacaa675ff88826a2138664c352986cff4229f65c256e6297)))))))
(br 146
(pk 7 27 0xe629a90169098f1bf3736323bb085c792e6751377d205ee8bc4b279bb84b0c238d59a982fd867d2fb6c9a497fbc52fb73003f70a4a708287741cbf19f7e2cdf37c49bf7b12f4a53945d6524ce7a23c4bfd1cd26905ddabb53ab3ef6952f900b029d602062301c9717ecea3a5c23d832c5916c8f4738947f26e2213c9719d27f339ec1768de4e6711e9b754036a9f)
(br 114
(pk 8 38 0xa70ce57cd15f9fd70d61989b43fadcbf1fb06a2ebff989d667db34b2583765d255e73309b54e26cbf5cef313384e17c54eb38e8cb7f35d1a3f34b9b6f3fa3fde6a2ba2a2f631ad6f39c79d7524d3d23f04465be4c14da7973d34b68d15ae9899f1e3d1b94b2efb1745faaa3da8b7c9f92ded50f0a2ce1ac1078f4567c1c7cc99cdf617dd76abaadc55351309926ebef84b7994e137da387baaed1547e6f9891868b9560c09e0a8adc496507aa53eea75cfeb9ce241254e268f04ebb991)
(br 106
(br 160
(pk 8 31 0xfd5e591ed1192bcad32b9c75e66d5a99fff4f6cb947db19f7619e501cc43534db7bca2ffc323d5fe62bc3453336bd61d315715f30426af75d45872667bddae53a94d33af7fe7b94e5eb9971396c6eb97fc74af329f0be1a6247fd4d0f9ff8251cf4198ffaf4fafc8f3728ecf5b834642668d4e51e3d5efa4799a22c80c65f60991bcf0b02f9f95ee753d1cced5c99d72cf3cc43ea257b3bd6ae4a0133cac646e1436cae8e1d04ca3d10cab8f7f982a4f54f716eae64ea322de5e8ec907c2b1accaf2b07dd7898a75e83a829b649de62f72be78aff77b3946ec95dbe8e81379b6e6856579933a682d93fe1663ecfd1c79926dd1c3b83bbad2d05d448d5723fe9aef31ab44dc8fb33fc29b6c43dfbc9d3e90a7a69d2602e147b04c47a97)
(br 164
(pk 8 30 0xef0f0cdba826d7de995a42ba6d58490355de5fe2dc19b712ff64accc25b4687f48fc9fccc633f8f23db55edbfa67b3db6e922346d4afac275b95cea64b87705d1a32b73bc34a61f6539423f20f25d2d50592fad3d43feecfcf40d25d1ecf0219ec21392e5f9ded21a146175632a0aab287c4ae14cb1eb39301ff424bef06985d47adb499b6f293d509803058e587c092d82a731ef5baa6347ee3ac3d666106573abd4c323b82eb708c038e3dd4c6a7fe7bd394175c9d239c3c75ff9cf26018381ec74a2585c15c1cf4e70411c0e79cf1e5059f4c26197d49985fea71e81c321e8c92deb09f9298acf704cc84e192330a4c098f4095ea764ff9ff6ee1d504e058be77acaa76ea0d82e57d4a7bb0b3dd4344787a5e8e12b191)
(pk 8 33 0x2eedd977535df5999efc25e732e16345d06daa3774b14aae544ba392e24da5b84d39071b2c4d55fb249b5ca1dfdd130cb48f8643e53890fc780c7a4ba359eed4d765328c8fd5e31a70cacd4aa72377a4b8cfce019f9ae231201eacd22ba66df7348c92d3ef4775c1772f497904e33c4e1ee8e8e3268f6cc20953abdd768c5f3ddb4334cfb2304a9cc77633e9c2eeb9b5f6f27e191b817cac0f684ce5570d3ee275451c4b1bdd1eeb9b4478604c7ea79f096cb263ac566770a4f8f41e8fa8feeb288e8837309b54efb02f8ccea28cae929f3f594c43dfe311ae259e3d3ad95976091)))
(br 160
(pk 8 26 0x3cc0fd78f056137f9d747b6dcefa04cfb5c633e3d6a4bd3cb41cd4c711c1663f7388da09cd36439866af434ebe923dbae505a6c94ae37733d741cb571317b96ea744c7a1300e2f8ae060271e546727707456698c579b5e9d7cb87f8ef5dee02cbe97792675c6dfbe0dabcca70d3ecc8133d305b2d33e04dbec0fa38995f5d99ce7d70653fdc4da01a23741cc7a86ee799dee710d325b23760a0e6d7ad64dd5bb2e0afbd51926bfee6d97e0edafb39b5de96989cf4e964565135fd259099bbaa7be09bae25128c09e7c561d36e3ca7e779e336d97013d3ea3cc98cebe91bf505fb3ba81997fe6c977869ee1a82fe37780dba098c8a3931f)
(br 164
(pk 8 26 0x1ec3e220d4d985d7dd7d7d806e7c3efb30901d9230449d603fd33ffc1a23ba6be6791ff4fa3e7b12f4f44ad4df88bfcb547e0c79ec441ab546cae02691278bef278f7ae6a01dd707a6ceb7d06ba4cbdc9dc320f9f7796b34df3ae1e1f4d51c47a83ddd34f57bcb4eb9763e51d661edf36a4ceb608f44427c87a229a54b53884adda7541c7a2ec8e8db04ebbbdf2eca1bf34c784ee9c41efa6e992687fa82253bad50784a7d35f4da7a57dcc07990fa8e69f73ea328926c4eb281ae66d07c6b764075384baeff3a868cbd99f4c592a06b8bec73068ab55ee44cfc126cf45df5ca5cf4dbfcffb707daf866221a81546a6a72ee34eba78a8267f78e25e278a5bb1f12bfc198bd2d8640cc7afa268e67a6c2f704a6fbdbaf966e99b2c7e3)
(pk 9 25 0x15ebadd474f98e8d34469f311bb75ce555eb2ba9ddaebaed06d4c0cdb98bb5de6df5c171ef2d5033d276aefa891c45fc4c648fd2f76a8f805c04f6131e0fe91ec7af733bbc8fed790480d82371efc8ca9983662f02eef7684e8e4db51d70cd9e47a9cf5e63063e9c046406d257d4bddde7bb398da4f72317c0252a733947f73733c7af626f77c91e0323c099db53469278fbca6da8a47a7b33b7f760914b1e32f204d284f18f6d9048594fa5be6fcdae60f7199ce33e15faf65008bdda305480c7b7cce478beb537ca4cef7191f1ee06698c060193deb02333e63d27acc1a24eec43d51dda7598ad4f31bb9eacbd702f84decb2b38277daa04ccbdc5e9f38fdc987d120254ec7c964cfebf504e2f86754cbb38ea5f1e75521af71eb05f69f1cbe299a239bba2623530beff01c534e7b097d79827ab2f8c52da65c058eca3895009a91)))))))))
(br 137
(br 114
(br 112
(pk 9 25 0x3b47129ef53a8a4e7ac5a0bca62d51ccd86b31293c25890bc75830ee73bbd812c4ddd6282d93812a7a3a82eac349cb6b344d444636e41ead579fec1d09d23945b82012e6a39997a367b128b0dfd93c8de923741333b37ad275def40360dc629c4662b7890ee22737ad19a8b465be981a5627fdb0dca252a1145e3de66a3471149dcb4b042d350a8c434e7772a6090ea4cc550ee6d3dee55368edc4107932a98b42aa7f794d27455da6c3afb59f0982122aaec41079ca2b16bef19f603589bd6c2a92c4a4c831047ae579985fefa0fe71ecc6986e8b526276c23379f2c5559b9447eb1c8e79c3b37bf6058e9cf8c0f7ad26c97fbeaece7db1dc4bd7cba7a3bf936e73efc6a7298753d7661798d51b090626d8d8ae6ce2451bd47ef1a894e77f35f2a8d61ea9c46ff79a88d69b19513f0c4f0de9a3b324e309cc2b61be461d121a46def39f4cd)
(br 154
(pk 8 23 0x3ab9796fbcd2660e9b1953ccdcb615533785f66291486f34a24b278dfc951a8dec1e08e7ecf2995fc733979d78e63f87299cac8e7841e53498dfd70dc7af84a6fe6f19d49d73d633d3379c983fb1a86fdf45b52d5346f6c92637af1c8ffcc278d735e55e7915d993719837f19d9272f34ca98338515ce1bcae993cd929798794c27299cca4ce1ec936577d46f5272a7bd76ff756dbcdd787168df1d4ce2d3ad76faa2fe7793c3c17fdb91d5fc5e17fccfbb531a9299fca46f7d5d8e409503ecd5e297306ec1a9dc983079de83949777ac5a65aec6f7d6dba9f8230eee7365bd7f0693ca47ec18dd074714535270977ab3439e53cab18a565b64b00fcae79f)
(br 189
(br 77
(pk 8 26 0xf169fd36fb11346e5be1fb98fe9f01e70ea161e3a44ebc16db9a3a73c424a7f58d76616a80f53d37ad0ef2b71fd0678b7c16ff80449bdb318c4f394c2d759f2eec7f06e830fdb1c875f2c2d4f077e9b6e737d1c0f7392df2c6f1f9c8893ede1bc02de9eb374d6e92d0e24c4138209a7044277afa3d9bb75c812fe0b69c4416e0beacc6c8dc25c8250eb739b047e847452bf831d7271fd4c6e97199348b477fa7950de7275a266fd3e9aed3094e9df47e1a11531fadc07f516b181e16897ed6f134746f9b05b4e60f0472543f0ebed36b38d9e5179c3d1576b054eb7af06da83a5d9bcb7a7d7)
(pk 8 28 0x1f67d9549c5b69621bdf7af9ff3e1541b847278a8a681e6f60a7df4f9655a699e5353fce6ad78c47f0e18d31bc34fb536943a7d363a4393f4f186f4d76ade7b2caedf61d0b48934b7f94f83df44bec277277b06dd07aedb69a6179110e8defac65b7ac5f89abf3b45a05470ff7c9b2aa1c23e40fc6fa2ae7a6798d057d714a70fc451b0b5c276cd72611c9c49e59098a09378738bd791be9adebb0f3efaed56c9f2f487b6aadcde7253a9a8a46d3cfc0fd246f7cb7a6a2a4e5b27adda54f833ab54742ff8473e536d2378968e29c646c9e54c6392fe7b51b21f8e655aae425b6097df5a1d4eb775c1ed33e1cd30d0b28ee7666fb704746a7c6a9a027ad647792996938bc3785b8c65b128ff437a6ea82d224d012a41b6d7f))
(pk 8 27 0x27b068998463829adb7f83c6f0de6e31bb1cd2c933907bc9b4b24b60dfc555786f1536abd6f7f93dca0fd50abd6c127bfdb65d878e8f5b11fa0c9339537f83c831be8e0fdcadeeab73868e384a3e66e483110e9ec3d37a821ef285ad34c3fd50de16c2d11513f69a62ab5668b71b1b3ce08c566f20cd7c35258ef5de896a2d06b91afb920e9ca9349b4c1add46dcb8ce727cac383d2a5a8b5475369af073153ee71f95530ee081ecf950b54d4760fdb89f2cbfe959ea6df79ef4393d4e720d20db6934f9888a6b5f799cc7e2fc3fb100d1c63342be7790d73e4d4f3193de50e9f4b51333232ed46de39c189ff58bdbae63120fccf4aadc2d125a8fc3f73d7))))
(br 154
(br 145
(br 96
(pk 8 27 0x14eb5579efdcbcc64561575aedf58c17d060305f15155a57f1fc5603a60fc9ee5f6370e153fadc96527579cc06c6237d6831fffc5abb7b813191be60b5c9cd45483720fed82b51eed8e47e14bac9e0349c3767a743f039f68b927d993df8f785afaa5c60eba75352fdbe8924a75e1e7f98cab6c1ea7ce1b9c9cc173ad9f0e3b43d44fe6e85a1fd112b9d4a6e93946280584a36a17db6bb1f1b6e10ffae9835eeed30bfb95dcb128bcf781fa53f6f40be78fe65af94634068fa36d453db0f8ff9c011f5329a8bfa341aeb3b4cecf68ca9eb46fd33c758a92da315ad42d5468cc0835f6deb94b633766f)
(pk 8 32 0x16dce8a4ab3534d9499c05a35360dc8a854a63f44f63d35dee617f84b4e51cf6dbeaec1b24a46fa4f7490be3d5359982550633ef80ffad1e0d53b7cddf5eebb20d077f1cc3857ccfc1f1dc29fcdcbfd766b985f5be4f51078dc6f6dabcfff60fe8392a0c1f37bcca51aa61dccf3f1e8183e7f92dca9c2fb98ed0f83c164b38a34547aa66f57a9c0b72fabb20de639fb0ee7301cb420dfc6ebd80cde2a4f4d8ff15e6036d7d0e727129179a81bd4a202da670f3a8b3c163e138a9bd76e52daccc232fafb7f857cd5e76a9ca7f36d92cbb6493784744f30d04e64d3ef87b4a798de41f2bf8a63feda8bb54ebb2311efe172be450df77d4064f3af987e3))
(br 155
(br 116
(pk 6 18 0x3ecc659bcfef7deaadd47a8215c1a1dd4fe7346dfe672a60d1e6f23d4925ebaa1cd72fde66cb7ce4fcfb6e9b8b6ef)
(br 96
(br 95
(pk 3 3 0xd4aee8739)
(br 232
(pk 7 12 0xa746a2ff6def8fe7b938f4a61e1921fbe6c9bc5382151bde6c12be9b53259fe68517649fe69ed5e0b1177db74dcfb2d6344f9ab34503c93531ef8d1bcdcb69a4b47dfd0e2f88a4c93c17490ee53f98fefb720f9bc53813f4d2beb)
(br 238
(pk 5 15 0xed7da6f1b048b35e68708312577364bf0ce065e7f3d9c877)
(br 251
(pk 7 21 0x514d539bc32d135db6ffdf5a8a4086f290f6086f5e0fdbde607c0cfe735f8e60fbcf7c3552cd23864bcdfca4efb07ec27705b914d4c3837face24f19468fbf5bfce27aecca94fe693529daa486472aa4c64a14951f319fdef149fc0e538714b8ed577134a9ec163c4771bce6b56c8b55222df01a68f595116da1cd91f37fec5336f3079befb6e83cd752b199cd97f3f)
(pk 9 25 0x1ddfcc63e22554e8cb747e1fc7cde6fdaa6c57ef8fd92671bfecdf07cf4966b86aa29d6a223e11f98457ec933a6c654d495e1f451946878555ed91487e1c15635db6c6f11158f80becd949d1536320f87978a406df1943bec37889507dbe72f99d0f4c8d0f1775280c0a6e11ca6324eb1f8958e954d6aa4b1b29e3e021517b7aa76a25c50aa9fad3653a377f9a12ca889cd08e5dc1ea26757b7ae4370ffbe2eaa9b6e8bc54c6a47aecd1a7597705b56e11bd6a2b11a4e223e87194d02dc451df8a148f9fd5a4801d99560a6a9536715aa2983f63fafd0e6fb937db2046a50e711f609f85441819f67e9a6fc55ddbd07e3e33954f3749a8d59a1cbb8fbec7faf37cf7723401df7f1ef7acbc5660da8de17b64a70e320f9f8527ee29a0ff7d5e0f609ae3d39c5647148df7f1cd48461e3e29af0eb3799d0eb29b1fc09e60ffb0df6a0bf7c7e52e4a757964e404536a9b7d83fbf08e578a4aef82249)))))
(pk 8 32 0xf94e849466a8c6404b2deebe2f0cbfb045dc06c1012c8bf249267ba6ff3b97197e734c2a6e177d47a6cb74bf35cb3372db9dfc8d29facd91b9c5c2e515aa31f2ccb65e2de0f250f964df2cb0718cc663f91b025fa0e5b19031c8de6bebba26b8c96c4d9dee26e19e2b65bee79a7e57c5557b56329a6b96dca796a0a6c16a2c11464b6eb06de9cb9e98dc5e8f019a81f9bc6aaf397f6080ce68380cca0ffaade722a9948fb30ae4b848f0f8198cd53c08caa3c7e1c2f2d4a5388f9f8630b9f82c055ec13740ce6b364d331c394e6c72b6393263355232491d9f97e37397f179b21fa90fca8e31e077c72d4cad593c71876f40ca6aaffb)))
(pk 9 24 0x2f5fd9e6e4f3bc8d8f8b3021f0343816e707bed4a3c538e4dfe2cd4f999d440b9108cd07fa94e1e4e71f930774e7e79dead5344b05c88bfc91fc173c7fccffa17a6817c75e0fd10524e5f027e794f7d5ab5f6ac7f9953545ffa309b4fe61a60b38c179579d726b31d7e64199dfefadec3953ea8b6c0ba1c899055ce2368d6a7e72f857fc83dee4b06b4636cfd8dfc7c0f8f64b94b667fdbe9b665329bc0be7a9a0f0f9ae5fbd55413bd071770bea24b790f55e6ca92c93395eef752a79378dc3786f5ca2b5539d6e10183c9f1f0a91a6b243f60dc2e72ef140f91c382f3f220a48a9c1e2f3f457d8df1e67845c990fc340ca96457d84545fefaa73ec9954b4b60d63e4b43bed1eeb4c522b35ce60992987d4e1e43a98929f0fc3ede92d4e9a77ac856bc9f2929e0dc60fe3cfb4f9bc1bd70446f499492eedb451f323be9b27bf57a6df6a6a70eaa2be4f13f1a68067ea464739fb0eee7364eb869274e06d79525f973)))
(br 110
(br 106
(br 120
(pk 7 26 0xdc0b67a3bdccbe529928e06099a33868b3a52d8ca0ca3fde1951fe8645f05a72dd7bdce39d9cc7ee3e22f30ce3f3e1b8c8f5e6220de51ed2becd75db75cee2a84e8d9ba1ee13645b0b7ef2a30b6924a5ebb942b026f808f867e8b64da497bd3e15f382489bc0932ebb9deb019303c833951546ee5ab968d94a6f666e7770bcdca1f73a7cf7a4ccbf6f)
(br 96
(pk 7 23 0xf4933979906239e320560b6e9b8a379c539288185a15ac944c8018b6f7767cd00dbe47061ce7b108818b9e5254ee41b06dd0bbdc49d3b74166edb54615b9445e641d9819d11912f69416cd31b6d3a678938aa54b40a6b6c2d0aa65ba464d01b747c51c3e6f53bcce434a5e7)
(pk 9 30 0xebe49333bb00e789bcf47a65004de16f5c75e3c1bcee154059c8fe78d8bbee59b3e8805998a8073c231ea69a0624c5f1e41809ef0b4064651cdb7bd4cc9d74caa74cce3d4ca703009101dcff61bd2629cac6f0ee16c767dd7ac12c361be8af7711708c27a99b61b324cd906c1854bc2bdf1ed1e72d3285313b9d831e2201bb15a65b7811c6dbe5d518ec8379628dda4cf6a7457ef1411c78ac832eb3d4e158186f2a96c1b4a0aa49a965a1f1536d6f4f1e0ed9e2270a6c0f28bb2b798885a5d1cb14a5617a1aa2b259a9256f6e87c1e932df9e52f294a54b30ab92233b3c2ccf06f391b4db196e68e5c25d53a13eb069557df9e2f3648cf9536c6f74d0f8aa5b73aa32ca2811ba0193cf7ba2b6cce07a4cb68f4cafa0d5d20c3716aa339de36010b66976169173958dd2e9557de39665f20c1a12c6ccf3de616a3d1b23f6d6f0f9264535360b031ef05b4724e95da22e5323d64526e704b9ede5900c4d518cb6e7c329a0911cf0c2463ccf6083f74b7bad474f81bce3384810cb9d1fb66799f1e32e793376299e7acce8fdd73b8353406566f25)))
(br 90
(pk 9 29 0x3cb5bd362a8d96f39ca93c7781a4c6a3ee526e7cf64d0d004831f17a99afcf99dcb780cb29e9a57aba094da24d0d111de0d119bfdc51fdc46a222168de5d7ad83f6eb8df49b94b5f74f4f89e54d57960bdd26aface77107de454b3362ee096a018946dce22ea5d15fb13e543e43c9f5ca3ad434f2e72d83534aa567ac6326a726e5797dbcd4760a9def33806ec7bc48f213f7bda949b608e2527ca847fee739d4e686fb519c4a5d88e696f11cdf7bd1cc11da5ff440303e2a85df68d72bef37a687b82f353913cbed66d3d70de1a29d00cda20d7d2cbae937d8b33e1bb9ebdf05773c0f66d3325b80c3e2de349b3536f9515496bffa9482af5d44de35f451f53fbc2af9837f5c545e84733b9498a8a9c89d77d8bc5b03e11147f3c25bd737945499ddf62a4fc102db71bc3c788a93d4707bcdf5260b43ea779a4e94a7e76db3c485e397a8fa0c2a8b52af5c341f5a80cb59353aeb9145a6937b6cd7ca5eb9936d6ca75b6a53880ec104a0feccf33c7fcd4c0b473e127ad554e8faed822fe73ae0cd4cc2b576a8e730d238f)
(br 178
(pk 9 27 0x1ba5d75c350b15b9ce63e35aa308dcf6f43a35669f0cec489ae9cc2d4f2d9d7e501e5be791816b9b52e8dea8d1ab305adb3bb82c6b0785e8ee5b0e593f9c72463c8f05f1e734f72cb47209006c2d9daff5ceb9a906fbb9f2cac5e8a5d91268b5ca046e8bc6b4696dceb3a08cf15cb473751e063915fcf6c369f4b50e2f6480e5b9677704c7cd8e4cf2a988083cdd677387caf83e50435e793fae3962169685d4f52cd4d8be99a33743cebc799e255ea7d474d990d41e1ddca3384d1779b427226169b94157c16a79b6131943b81c13e6bb08d8911dec6751d4e12f33da69893e3737869e63788c6ed1b5c51a66411b98f23e0e1a9114939c354dfe88e29c4e11df636cd9773fe3c648f0f0eeba2880e2d01bd6525aabe327b54cc45767a29cd4778789f6a8f419199ca7d45073d846605ce2243613b903974674862e52d2902f47c346261b25b6f0df1eccc9b5bf5f29819f2d2d5eee324f2d809ddc2f5ca6a05a3e96ac99e1e85b4eccb51b73ca86f07773471070e0fb9c8fcf28d1c44494c4fe76d88aa3e1dd71)
(br 94
(pk 6 24 0x46dce5f8b3836eaa88e5dc9eaf5b5bef71c54549edb45189ddd177397511d5ebddbaab066ce0bd69680c6deb865eb75f54cf129f53)
(br 120
(pk 5 16 0xb5d2711f450cfcfc2a3a34da9b059c56af6eb8a31179a6d27e4ebd996dca33baf7)
(br 74
(br 96
(pk 5 17 0x2cd54b2162a3ee700c8906c18254e4186bd86ffbde667d2846616b2a75cea41f158a9b19)
(pk 9 28 0x72f5db69330152abd36451a280c7b6632fbc169b2cb9d4cb62de3d45417988a4c65ce39a60d20cfa3d12059bc75c56e4164188c6f2c96647b938a26623d6d4da2834a80f3ccf46c4a933097ad83738de4f04868a80855b25b4501bae06b7e359a8f5e7824deed0b483019d7392205c6f48ebc78a978395be96d906250b5f7888de667ce8a351eb016da0e41e9546e131019654c6f72b9e94b71bfb48f6fdecb71ecdea2168bc9e53893e869bf4dbccbb1301bcea6548f3d19d1ea28cdd7523e08c2544e65d11cf1c54de60dcf539d62df46ccbf298b4a751a1d4b6e9b1e8cf2cd34db8408ba9e1112e4679a93d4cc85572a6c4603d7048194cde0940402f962a974c5ca2e7b562f1d75a88d98bc1a560b7de46d6459b93de7b1585a0b3d4da947167a789f4ca89e151237f38559e030152b946a154f3dabd1ac1bdc79ca741147716ac1635a4c7a8da82d91c222a25203718f0361ce70363e3cf3d6c5aa0db6c465d60bae0fcf0587cc41fa538b6cb603746dc671682d2dfe6a45a87df5b6a70b6de29151e5e2903174c91e2353808c99df582243707726092233b9750600d8f9bccf13c7c131b117bd2ef))
(br 105
(pk 5 14 0x23d07a6875db7ddeaf5265b81a8e2774dbca7c1689)
(br 50
(pk 6 22 0x2cbdd7bba4cc6b055b246f735dbe72c1b062b957bba4cc2fd25135b9cb64f9475f33bb84ba0360bd3158b20f8de41b8b4689948a807a61aef3575d3673f9)
(br 112
(pk 6 21 0xa51186a0f6adbb7539ca2d1108a97382d0ec75d9f6eda03b45cf2a0956c2ce507818245bb7155373978251cc5cf01b947cd43537a5a1dcbf)
(pk 9 33 0x546ecf4f98b956f11770a7f905496cc878d9ce6b2966513cbc566f89fee9f39cf72af5ad467378ac06dd9c8dc02ba0900e02cf9e739bd6ae2eb80c378ba3e13a4090ab9cf70d981ea45a8aaca35546573cf9a4ffc1e57784a521707344a22f857ccd711835de5241b7c1edb11174de13131c519bd60f86b0651c4a32b968d76faa729ffd0775d820f11b6cd19bdde1bf9c36c941e12ff77fb8db1ff33cd44d2ce3794629c060bbbd156628ce2c17f8aa0edc6d3d62301a7dce0d75cebb71c836266fdda51d9c126f1dea3ed8cf1f9300cddf2637bb4dfa68ddd7bb0de45ecb63de4fc9471c6d427b897b85d70fb7cb6d22d3527c4ff3363d62cfd68a47672b21be682c8341dc47b9f75c378c8eb22a80c16eba8e935d6081ec11b8aacd37dddf4c0de515d2ed3c37168db470105a468380e7083e246f2db3c45ee7d395d369ee13471667e3b05c6cad5064d0377b88f58b359bb05c1f6ca8eef1559e032b49982790620e296ddee2a60de12e3198e580d5330b025de034f8dce5edd737ec1abd3d))))))))))
(br 158
(br 106
(br 152
(pk 6 16 0x4e25cfbe1ef6237e78657eed0f975473df5412b701cddd4eced19f7fd34135e51d5ef3db)
(br 145
(pk 8 24 0xdeba169ee7d5d25670ee6219c7f55fe167f4debcf7ec607dd80f05dbef75db398b1b0dfe640f67700c1d1b9b664db19cdc5ac6e50cf50c9d7761eb703fdd5f15e57dd5fe16b75c267327b8f919ee3715e09ce5292e783707cac0398ed9f6bdfeb77bb399dc1f2328b8cfe5f7281f76cf0af07d61398220d99af930ba6e63ea1b8beb70dfd61bc767be78ce46fac93edd77d82838ea6ec69cfb1bd9eb78ab48466d9bf7a59d32fc37954a63a63e78f05ac1abdf54e0b150bbb06162b0af7a6aeaac388e2ecac0c64dbf70763f18ef7773d)
(pk 8 29 0x57cecf356954edb6ea68cb6dcea77d36b188c51ad55da6eef5eb0f3547c33caf33de4c01959eb3c4dcf2be4032bea75d34b758c0c8b6959e6d6af946e4cc5d8f0afae877756d8488c6e01bec5bf794e09995eeed44cd5db1cbff4f71cbeafc99e4f4cf0de932a676db55bb9328bb1e3d6f87daa1ef9169e465f0337d497d76a7d8237321ba828bd588045d31b19949977a1f26503237411b8c5f64a3516d865299678aa35ce8a898b207e461b1753d0b006fb61a9d15935bfe4b2cccc6167dacc776e98e28b5eecf1effe802f72db1e961a0eccc659ea770a7d1467649de0ccbf6669341d14d71e85d741745aeae145630f666cf49a7d891ed3ce49bfcba16a3cad3)))
(br 194
(pk 7 22 0x7f7afb1e66bed4d3c5d3717435d403e6874a2ef37fad5f56efb6da9f18d7c7f3dcabb066378f2698e3ce2cf51c656ebb26b54a2ef759a34659eb751c3cc64ee63af18cf934346e352f478f5518d4050e2a7796c1fb307e34d5d1ba9ab4efbc62b57834e23719dd)
(pk 9 29 0x13402cef4d0ca3ece6a1b897b8c84953a7be08f4b2e1793c84fd535afaed4d1e47ba80e8d0682f75ca4d37190b40605f97de923c4819bcb1377845da74b23d077e084a6e9717b13f540f8071e0d51ceb4f4895ee3d60bc82cbcf2c15338974a90e0b85adb3ad668a9337290e671f46b842fd5027ed6fe44f7da9b6c3cd5b52ed5ecdaf0e7afd2355b84b6d4c5e3d314d190495f2b3e310b4ba02e25ce994f26767b1190ca3d161cf28f4f2ad1b6c3cb5f618acb22f146d32677d3a0dadc6f0b5b7470263f84d3ca237c8cf12c4ef1f63d3c3c2acf17d313cafcf94ed5b519e24baed7568d4c77efa3c3423cea270f2d8b5ce07993de6f9523eec639edb09e467bc3baed3287404f1579de24dff318869642baa147e6698667c528e51c756ea76dc798b0425e41560ad5a353fd29e4ceb76a6bcc8fdb19c4a264643b9ce715de983662d2c81e79a3d79a447aa28ed7d9e46f31e847da0b33b83d23629f2eacfdc77abd4239497dfa9a7c6b2cabdd5aac3690301d0f53babcdb66e8918c568e3cd1cd22d3014fb0c8baa5928fe4df873c95077955e9e01a69f5b69e27ee91fbd7282d2a594f958fe3)))
(br 106
(br 112
(pk 9 24 0x63bd15b8541058d906a4e643eeb5382d49d6cc8e667ca2d9794b14a3e794e1537f959eed27ef0beb752b85f526322ab3387072d22f6922a8b352a4cda0bbacb574074c45a68d92dd70f8e94e5d0d0903a1f2e9ef49ef59e8b7628d388d26451d1bdd41ad1aa36084a36fb5db23e30de16cde9311741c7abb07a9c1dc7dbb47757986f75c343aa7b602433e7b96492db19284bcaa093281b17526537bed76310ec726a1d53226306a9a65504e51b2366a0319366684b06aec266fb6f4a336f38641a5b2fd9ea394f6cfbcbab76dacd6f167eb15adf4cfbf1b3cbf068068dd1f94de9d63612e775b85a2700cea378751a8d9557d80dadecf6d8cf28bf7407bac2d9383ab7bec89f6df95b637b3c3a9353176657da8238892c4caa0eeb1179ba06018b58f9c5d9a51ca7ba5351ecc5e68d7bbbe5a6506bed28d18b474a55b292547323906c9cfb124f5afcb7b973ca78d9f645372482d26e8eeb8473df602d2f4cf2ac9c031d17a6b6446d67471d6ba0486f3b46b718f9f3c1be8fb651df62d0f88a6dde9)
(br 105
(pk 9 25 0x2ddceed37df5ee13a364472eb4d5361b1b48e7fc139879eba7f892091e77e69e22289aedd72e9d611a6ed378a562f2c1578f5d4f15dadc3afbb60dfe55e722dd2f773457699f7da1bd8a36289bf7a5be66e70dd9d3e53ea39df174eb6a8e9bd3ea9acd13e50ec75ff94def11b63b6319bd1b097ecd2ba791d2cd4ae46dd2f3ba8b4e779bb37a378c5773c79a56eb9cbf3accb44cd93bca59956ea21d61bdcb7cf33eec49e54ddabb619b2e921d75399a1e0188937d71b25e17cf9e73c79d5a533f9cf2994ac638625a47482463e5a54b8c524c4d918e976bdd9f4c7d75a9aec985ed502b8cb60b75932fd951cdab9656e500dbd3546efb1a95ba96e94e771eeeb3d1a15c9c15b23f380605aa32b11732f94bf63acab3dc2c6ddf2197c94b2e7666ea6a8e9999e86f8273b9189784ae767c9c6664b41375329a8b3e5b20958c1a56ba05a574c2360699694e5352db75e4d900fecdee336d97c968071be70de52f3c9ce731cf14575274f49f2dbafb5367aa379156678747)
(br 91
(pk 8 27 0xd95056f624cb6e02159b75d4a6edd82c37b328de9b01629ba4af539ca6bcd13510139f845434066f54be406956929c3aa55dc673b488bef46dc202156d19dcb0fec3ef2ac40bf20f37dc8756e7ad7628ba1d01174aaf3ba941e39b7696662a807947b7bbcccefa1d0db300ffa02fb63498dde637a8a7dc203455d79a629fc9c96d411171274f1a2f1eb2bd2c3282731b00a9495276660653c8963323b979c0b34aeb0c6f075267792eaa67749c1a37bdee80679dd3ec9d4ac3e134b1d39b6936b24cb2fcef3083b5dbe97406b7338e43ca7f2f8268927e5e60d1bc93a6c479a7007237f83ca70b811cd17994e9bcf75d3cf3c51c2c11c1661eeb9caf727ae36a514e96248bdfe7a00cba0d7f9c8f5e27b46d14012b1a4b3346dcb8da4c54de76747)
(br 77
(br 189
(pk 8 24 0x1f05a04eefb794a1ec3727503095bb32872546aa501efb183716aedda22b73c7c94adb095b9e45a2a6f0242d025b5982b4f4ae71ca58271bc805ba92492cda61546373bc74691d079deed755bbc5bd2fd1da335bbcb0dc92cf13080c375d7582dff2940f5dfa59809f2e9c56ec4b73ed81df202a715755d536bb4c5fedbdf0f1020b84e836e92659b56e3bc5a3c64e6379e70a819abf473fd1d12f04137639f6d761696dd66fa386f3576dfe2212bb6771aaed73d70de096fbe9b4ef46dd58cc2ed6d824debba39897434a394729c0d755e9ae735c46aa6ff26d8f4747acb217579e2f73ad144e0b57e51f7df445998ad3)
(pk 8 25 0x72c7eb4da9cb696b9d4b4729d741dd8b0473d77dea60ef903329237a5aea7b0ea4d11c1681a99b94af297a03f54d9fb1f7e4d48edb41bf9534d4b5328a86eba1bc6c6aeb9d7c677e0cf386174dca4a269f7683a7db32ddd86ec49945f6fb4618c984a02df07aeb9307993ce62a7a39ae243c893daa37ad2757dd1744cc54f6e9aff0243fceed5bed926da316da269947902994cb4fb9c2fa261eb11231c13ccd2e9bc9322498de324bdaea6888ad3074a5faa609db5386fb911dfe0aa4e6fee7ba8e6f3ccd60854886fb704a0bd1c74627bd1f9c6ad1d86220b9cb3cc4cf7a69946a85dc877bc3747365e54cc582c1b0c5b14312fdcee969b532bc88eab9c72c6ac360dd7dd))
(pk 9 34 0x1aae94c7ca0e8ca381dd7d29941a4b1e9ae6d7d28e0fae96df44e75caa0ff94d0ba0ca07258d47afae439a3ac83d1be8e462e9bbbc86ffa3bc1ee5342d32d8a7c631688df56e51dc891471252b97fa4e9f46d34a8f58f96e51dcbca7db64b4dd2bf3ec9b1b45251b275c2d02012afa079bc8bc29a9fd505eb54e75d81eba9ffab7354e45a39e369953e6ed2d0403d316517ca6b6c740dc49b2bba3bc94b4c8d8683ad2bf04efeb5d36b744926b9d8df7835e5c29fa4916c05411ab9d8696bef147bb31c6390d53ccc1698ca8de256a913ca6a7d2717a94558dce46f0d411a808977c2a2583c7a7dbb00c988e8eff517697409a39747b17ccec97f83dbe9fa728e23b705f293e653b6837933bcdab768c7a36d16273ed9a5ce1da653914d048279c553e8a6222ed5b9b4baa69a6f14a6f31f9bc8685403a52ee29b2590e8b2739bfc94a121a6d1ff7)))))
(pk 8 28 0xf8755e9c45a3257d353eaf06e67dd3ae3a03c76bd349b9f2bccbed74579451ebaef7d8c8660f8ddb78f0328e84bede4afd1c15b3e9416f6b94ed627f99d745d1175d3eaffa538dd8f1684c4c30fd6c18895f2fc7df6cf317d2e983eba7d342c46cba23baebabcc53e65ec7283ece1d4b46716b25756afb4fade1f5bb3b566141b60df5a372b3d66f67de722a9e8e8725948a70f62f3086dd75d3ae1ea388ffc32169107c0660f79a6a963d889ead5))))))
(br 145
(br 146
(br 157
(br 127
(pk 8 33 0x63708be238976cce467a4b6458722fd621e2ef449f4b97cdeff84a63ce459771e9669a0847f3a5b9841e1ffa6df076615b88cbf1bbb63cc11ceee0f7654e8eb1f49c06c64bdf1c51ff8cd445f0a2b97ecf72522eecc74122d1fa48b63446fc58ad41635db7a67317b89487d3e4a522e9bd652d24b7087f548a546d1192e3467c584be78f39f481723529a47dbd02ccf1a533d6a8f7e55ec147b49bff32caf9195ec3b97ee50fc7f38ce55eb41b1ba343dd18ce1e4d83dfea3e44ad51edd547483f761048fa2d50947d8332d1a2b8a03e9918718f692991a9455d41ea36e2d)
(br 183
(br 112
(pk 8 22 0x1d546a968480db0c2c3feebda3b292328afb2ecfe7bef825074b20ee2c11840e2931d9154c38eeaed070b57a25bf817ce7a6e9cebb0babd7d9fdcaf5acbf41dcb964505a4b19dd9b1656f79fefc61d5433d12ff75dac19edf496bb39fed156ee6299c775075d9fc0c8d9d252717e977b73a6dbe4187b17f04ff0315fa216e904be92338bfdee4b5123b38a82c1addeb6eb7a3238978777312c0db22333beb25c29b019b42c3ebb1ee0e8ecbf1eb06a75ba223e4b06cf53ae11dcc8e2368b41dee824b37)
(br 106
(pk 9 27 0x22d6c2d36a62f453d7e413863d1cfa5879e7900e796d4f84cf1040c7281d53d66701a2daa97304974473ad36d1bb2131b49cc9e7d2f2a75febb41c4ae1368f5832599137a40406a8df68ae7c6292c9339ed8c3de8dda3daeddac946d836ca58eb838afa0c76b7d9e1283ba48f7dd76c48b6d0c2ec84abe039d6ed8ec8376e7df82ea129e698f39f1679014b99ca55aa996905e897e5941ea00fcc1c6773c4aaba4b4bb5c3f79e5cef8c4b682a530c0ed5b55a45ec7ca3dbb4066feec8c35409184bb211b65f625237a4dbba3b588b7697b72aa373d046fd410b14cc25dedf623807327ac825b84b9e0e197394909df368f48db9fdcf70b40777711980e7dfaad96e991de1b096826aa981b547cee68cc1f6adc7a01dd6df4b39c968d819b959fe25d895546dd90add68b0af84f3ce11a5ad572a9bd78c1dd94d2a68ec320b7adbefbddaeb8dd937a05eec15998edc34a64700b64d3ba939364a01e7451f)
(pk 8 27 0x8cd2f2642085696c9157ca2d9e9739da61cda3d39dc41d80bd4b8f589f72d60c06c2f8978db748c3d034d4462f701b2a4e15f41b05bdc7acf0970b75ce1e8119a65ea0a9d4382f43c244146e99ffcedd7acb2fbdc2fa9396d36cf1e80819f602b2a4e2bc669439286472c447376e9cda61c5e35678a66ff38b1a88236cc5c51f70e328b86633dd0ec6676e9efd27b0ac7137a1dcce738a65c38615904059bbdd835b9b4e69b635101f398e4e590674a1f3deb25808f9e5c2c36319e502ce12b339e4cb956512864bc97d5)))
(br 155
(br 119
(pk 7 21 0x2fcdf3f8f5a582c49672f9494780fa373bb4327311a95ca020ec173b21ed18afc1b6a98b38adbe37d1ba4bb491c36036555a5a668a67746d6f7383bb719c5f07f479598b4b3bac01b3a99e23d377018705)
(pk 9 27 0x3f9fe3167289ccda372fe3d167fa58f117f9c131af59ef6a81738b04da05e3d140b9c45526e1a2b7118ac09dab78737a140b8f85667097fa6dfd44c9483386144d96dcee15550f5fef79e7d6ee5986e21533810ce90ac5415daf5b56dd7de5b4d9c5a54a6580fda2c328b0e2285ccc2b43a2f5f4686f514ad9d0e7df1a0337719327856e13ce24f0c462b3fbef4dbb54a8d5ba1dce3e465012dc7c2a8df85f6b2ade1e8a95aecd2b673b4aec3e3d7f38456c19962d85e290efbd6f765656661f15d7c7323382387673c68d2fb6eef41dabd5bd36645bb98ee73afca0858f7582fcbba2eb32d823768e3c466f42895aaf27bc75950e6eb05996ea6b99c49825dd1836e522828485c8f6a829ef41b797c1743990ad294b1a1f12c3d6702fd4eaf16fbf8048f0b879042fc1e6b8911b24e66d1e8df83c26899647f685f0ad1f2668c17691598f07fc0ed47cbe7083edc0f258f446d5bb478dba4dec6c8f4cb76add158f54090dc3f462303e89ff0e41048e60708e0d9ecf7b49b44b873ff24870b98c5d3))
(br 163
(pk 9 28 0x5f877e705ce66f48de4146d32767b467a51e306cd1b0a883b01741b19524cf7673f97c0b906c1de31599f3cc300ec3397cf6a5c6077c27bc05da2b41ba63997e3752cc84b17c7a3b459fd071b9e91954ba487353b1e351bbcd141b00718aa5540303652fbdafbb2271f633bd52a0ddd91ec2d211b5ca22f0f6031582f1e613d46becd75d8dc4aa568d06cfed2f3f4bb0cbb2965fb06f23761f39068cd16f5ba483e05a446a568dec7b73516707ce2e1055319d514e8de3c4ad509c6477758eb1ccbbfa1746aae9217de5f32d4a25f3a0dbb4ce247084b46d7fe906b7965ab67895c11c65a58201814505228fa9c382f99c797f9ca7b54415aa2319c08f4c2bb2ee0dfb8e6d2023fb4aca8d45b9decd1c782e6ee0ec06c7bcf0be4799c968ad18cbb44b7387348ee6968c0cd1851ce98078366bfaa97)
(br 171
(pk 8 24 0x39cce21b25e09ef4c1e05e11dda5fe0993ee323c9df5d9749d1aec7684e06ddc0b8174b377c19a4f725d3f59ee077297889ca2ec15db2c78a99b9768fcf1edee3213bb2c1769db4c1e25b3bf87b0b8dd073de983ddbbe23f46cf7640bdd8171acdc6be0f97c299ffdf24a4f76eec32fd1e028ca0b86ecedf5dc1b15f1ed9d771d87f6f99529e2e72fccb1efebac3ada5d537a301882f741b47853a8971ec9296ec6e47e917f6f6a9a4144b8f633777b8117fc2156aa3fb4bb34bad8d1)
(br 187
(br 115
(pk 6 15 0x7dbcb1b0d1e359a38b439ce7582ea28f67c51fcf3d96780d6c63423e78be6ee61338119dd67bd861f1ad4b1a33c0a2f5f)
(pk 9 31 0x119c67b380e8a1725cf7208dcc8efe7bdc2877db3ddc7ff2729bd33c94c1f7d26eec6b73694bc8fe8b86a205ffaca4be712e3cbdfb9da5655046ebb228fbf8d58cace78d1ac4a2f6ad410199dd3693b9497d27315b84b6c6cf4559545fe4b710970fa8adc6e4b78a5a1258c17595afa34e252e172ea915f61ea8bf92d367da5c41c39cf6e517136bac3134bdfb84a2b555979d8dfca62c235ee2545bef70b46e703f66acb6cf73825b112aee8d13b82eab417aa82daa6f71bdcf7969efce1f02fe7bc39eef78054d3a1bd0b25ca4b46554b675a2dc2ff3654be4f71046edd25cce5bcce4b95f41dec7b159d6c7417f9eb19d2ee78b08c4bfaf5402d5b551d7657f318f9ca8b7bc8d87c18f97a4cf05623d2b55678f9c5275134a5d6570a2c96ff439a56d4e991d8302c331b4fd9cc3deeb847a17cb0d8329480ed21d60bef483083456ef72be46717af90e4387f5f1596c692c967b1b842f817dd02fd971037717c2ee2d3315b4a5c1e2ddd706c7fbde08075c36a2ce6945b84837b8775bb04cb25c6ee1e837ca059fc965f8f6eee9b53a6fce41d16dd399bb8170ca711bc58f))
(pk 8 28 0xa77188385e3297f1ea7ce6259119557ad06c88eed709b21f7f9fee21dbc8946ee25d2739505299da530f85a6f1aca8b2dbef7d9e31944d547fb9aca39ad954a748cbf8f3b5fc8b0af209c945267d26f467d24b62095cdda62c94d8828db9deb2d9bba9950692c315e741b07dbbaca7aa07f495553678ce65eb1054e92e94d21fda4c96d929b7dbd68b47855c6318f950cea8575f105d776223e660fd28ddcb655142087c291e20d307afe5dc787a15154de247b8506edc1eb8b12dc1730aecce1f31cf1bf1bfb81)))))))
(br 158
(br 120
(pk 5 12 0xfe8d02b1f67372cc83fea2db388827f1bd35462a0a3293)
(br 127
(pk 7 20 0x1f7166fded454c0658f23f7c6a160592bb46283b890f4a36e1c02fb8ff7fb7d1589dcdf8bdce3512acd1605b1eed0784e35c6a5315243b5c7db341cbf5789446bb6d9ed14d752a98dc82458a409e8f70f3105b8ca485f45c6820e3317289dc17d451c61dcf66585f5b95)
(br 117
(pk 8 19 0x1ce02a64b8a42fd387b447a73711e56cf15594e23b8a71e9a85c25eeecc0b8c604654c8f0453951f7fc9a95277380dee3d59aca2ade9164502378f24d4e028d4552b7aeb0aca52ff51e6e46a57bbfcf7f5abdceb289dc6b81fd823fba63d0fed820ed99ce2ed14cc7a4b949cbe6d37753aefa9f67dfd76bab129cf74799f6cd7b71b28f06fce76d35d864ceafd18cfd9fb29dbc8f750202ece5467119ee9c14db1f19edcb74b94e236d8dc6aea7a2d)
(br 206
(pk 7 25 0x7581dd7657d83d2af1288bfd86537e517755ba294588c5efea0e038a8c8933385acd4101963ca2e5dd66e1529894b1af3f41454dfa9306d7104d2323cb4a2a5c7f32c4541f032ce3cfb3ff083b9077c6fbd80cd43fe9151051f163d)
(pk 9 32 0x19c0a8a65b1bfd2623155382d208a68827d12a290f72bfd9db6631f0a82c97a601129448265bb4da83bfef8ce52ff3d991e94e598bee15bbb262d1863459c2341c9e32c1ed83dfebb29f738825e342d19fb6d867fbea6cb3d6e7bade0f49bfa88cf161905945c3b8d645f71f14fee6ee7bcbb93caf9aeaf296be359c5f60675ff18851ef6e7da37ebde903287739c647a7592e0ab333a6517a9072f18334caa48bf77736453bae927f13c0736fd8a75f4cea5dae1a203e7a4744ced180e75acdc23d572c2f4df768f566a2e692a9b251bb02d91c154b04a71dcbf168a25174982da549b5ee232debf19619fc97a08faa4072fd92f725d76a7b70bb952fcb32890549b5e5869c9fa6dff3e8a8a4bdfb5925f91d9ebd82ef66d22f10532bed49b48b8c601c1632a655d2419b864df79f7fd456f2d1f4a77d8a3ed51706aaa999efc19a3b6480e0b4f404fb1dcf629b771306fadfdb29d45d25c2b37dea08bcfedb33aec7a7df8c3ca09f2c72d981535da2855fc1e2ab6d6f8c2abf8b8f)))))
(br 120
(pk 5 19 0x1eea6a2ff52b553aa8cfe7b1b8f454e22092e2b0b5b67b89)
(br 163
(br 117
(pk 8 28 0xa60216e7528a059640c4b9c44a0278beb19cef7d2065673193bb04e78d598a7e40c0b2fc46dd5bc4f77365a51ab301b3e3c2352c2d0b3959b04c829f77592eb30ce8c769bb3b6c173dfd2fd86f9b9ae4b4bb7516d2a77d5280a999f1be51db04f24eeb2acfecfada48171e711ea0e9337b3ec6e3d092566c13ef17c2805f45a5cebfb47a29140a9919b56647fd3ed392dcc23346a58640ce7b300fb7ed8205a97d623e9d824ba676851263619ec4aa8d14536f1f3dcfb2b31929a3b36be535946e2ffec071e635bdf6d7c2e451f3ef3c0b8eba708cf5a3450a05b4cc95)
(br 112
(br 114
(pk 7 22 0x7dbb4b6f82e4f31b68eb3746605da65896bf1cbe12b31e9d665aca739331cc5a769ce88e61dc2fa5e8e74f5337baf98c2e53891a9964bd595446e5453b4acc2d258111b2b8cbf29e4cccb7b02d8c2a37a627e9499919c252b338b1d047b0ee758d254c1dd4bb2cf1d6e6c6b3155043b0485)
(pk 9 24 0x15734b4a808f4e2339575f017ecd15c2a2ff4290376f73ecfb29fe5818ab04d7c03769e5db0acadb1df18524e1fb8d44f960b525f8a49e94f76f70a8ee77764714b6412517302c55146bc6152ec4fd4d81671352f298a489ea49be17d1599cf15d8c867edb78ca6d9052329cfb29c920b8271201b646cb9f4908c7087c648c5f3efa4977f48ca83893641b967ac1bb2db51308aae17d338bc9613ee5ff97c25fd97625d243b8462d7f0fe6fb05ee2413aed2668aaf46b61bdca9ee15238ece38c12d97b3180f282f149d667231548bf46d22e73fcb14bed4914858e6e211cb441feb0627197e7fdd006377eee350238b7deaa0ee5ac3155767f7b8fe02e10593f249ce647f2372b6f197e0b411b80b3711813353758dce2e57385a0ca7f6f8060e0605a783b817233640e33c999ef661485b06db3f9ef7be30bf37338a42e2453fd41c17c4833764e5dadf06a6ff65fa9a4cdec097bc114c0ca68e9))
(pk 7 22 0x19c04e5f73259e7dc2d19f3c22e177298c4e61a8b9eea4a0e6188c837ee0175a9b6c96321d6edc3678db4b73b3897b1ed860bec309065c6b341d65398ee05817e4dcf2321bbf81817c3ef632f786ee101a5c11bb59c975219092907c2475aecdf95fda6e11e32ed3c3f81d9a8fb82f8f66e5216b38f716057eece9707704f2bf768ceb0b6333b9b646c1513dc0c2ffdd23d)))
(br 182
(pk 5 13 0xdf9338f0553792fc6a7d85ef4ddce247a78dc8f03)
(br 166
(pk 8 22 0xb7258f456f5823f0edc755193a4efd160c2fb99fea491e6e01ca66e2b25cafb0617f4992a4b739945c41196f87ba94473df5b85f7525d8837757fd38ee19e9c1dd5f8714eff39bb7065f988f5be2ac12dc5f7b0e68fd1bb405aed1d86505521dcc478d112c02cfe5f096e6bb8a60d86739813db0e9c39c7bc9ef062594882eb1ef4891d76ef62af22082e08d0e7305def7d92325209d8a9c7a2de3c19f28b41b797ca91e6ea56719eecdf15a21ec56dc52628ace3db506773b51e87b1ea0864329fda4a77b19e9d0fb46191edd8f7831cd45c75ef8be2d58f50a9d60a7f5dacdd54e96bc98894647a3af7c7702b9c139edeb8f339c54441122d)
(br 196
(pk 0 0 0x0)
(br 185
(pk 6 21 0x39b4c7b198a29b202dee1c148f637f1fc6a547b120f00c7c8b44c69ea70eb526d41b1192ee50fa9c4e3dd2ef99c8f7175)
(pk 9 42 0x60a0e27a2d1b99bf60c6a094b0ee659b48effd06c2cf478ce645c1cda1dccb76a93fd15ecc7cadbdf5d99e3c2afb233ec2a948b6a6fafcc92fe18d4c7879ae513adf6ed529960f35d5e5f8282f8d1a588d497e65bb4d707b6c24ce6141c72e3a7df209be8a675a9b988c6014b4482d4e5b6e984bf3fc787d4ab56d8e7fe2f1b88c168207f16acc6e7bdf3c409b27bdda88e230f82bfc1b9061c948b439cccb6083f3c15fc74e47effd046db53ef9aebb7d7fb3cdbd41684bd1a0e659f66e230ee0f1d7fe25bf90e124f4683d469d73bb5ca6133be82087712af0181de4928a154c4aed3998d38168932d44144afbaf90f6a53e7b07bfe48f3194e8eddaa24f7d80c14f65f8d4487dc2e54def9fc1edb11bfd4ab5753135c4b860948d72bca6c5be89575057e698eb757d996db104bc8f7fdf5d83cce2d529922c2d05128cbeceb2bea2c325bca2b89e54c0379399b4c5d7ec02a541057656f4b811fd8e523ead7c4ba909c0b47bec054e0f769efe89ae3dc38a7fcc1d9837a71263afdf5db24e26760e9)))))))))
(br 106
(br 112
(br 114
(pk 8 25 0xa8d6f02cdea27de3307be0b7cc97a36a0ec9315957441afdfe2fcda5d1d075de20b24836e8bdeb0bd1d074329ba04070076dfb25a898c340cc7a460100b23b9ca81d17a499ae9b59c839b40737174e5c63722e6f85a5be325bd6b29758d383a379bec4c7d95db746e87e8c22f2664b068823d03bfe16b6c6f5d08ba3b9341dece11bcc60b5b61e46a6f965b2fc55a083a37b30df8dcf6bb60ceb2585877476dd30da68226c7a779b86e2d594517fb1df7617de69369aa87725b159944343a5d29cb28e85f01d67fee46f97bd6299bdce021609c4cc72dbd3d61558869260b53dd8c41b2667ac96f62892d89f6288bee8dd535fd04038ce70345e9de758e89)
(br 102
(pk 8 17 0xa0b946fdd4ca6cbec0662381b8d818168ac0becb6995741f097985a72090db337a379171f66c85fdeb3fd6678097897a018d1915567270fdbabd2d8acfbe4ecf18fd9328bd1ecc46f24e2d6f43e160adec48bc06c7ce04e34d9deb336417a06fb1d0099ee75382dbd3656f01a8c6c45c2b236f5eef296d8c5f4c49819b05a653bb8d43a2f7da4e56467ceb302caa0300b7724e4a7ac5a97)
(br 78
(pk 8 26 0x11b320b63155f2c48344bebcd2649e78f416bb00fec830caca0333f7a0b155766f2eb1883097a96d3ae8b975519bc3f6c2b722df6c7cb76f42416ae587e9c01ef47475acd9e54c1e524e6782434fc3edeb182ce13331f466555bd159758c1665f7de0672d396654a77ec93ad8bc089b3780db30277b7c3790413262af31b491d007769c59eeef60e05e855323d1635b333f5bec16dd6491192c0255bd5943f146203ccedf5d8354e93231effb4900c74a7f9620f33cf4b403b329c37b18d8a77edc8aa02318a0b4b9f78a80f378249ae5b7a5f9c9ca044bb2f8040c54f5d38054ebb9e969cb518971be6c24ccc7c658cb741)
(pk 8 21 0x14e3559544960b0a383834266f580d4c45c96a98042f92d1b5bd386fe1018773dd3bfd275b94e2d7d68c7a3a5bf3319c9200b24a6ce5872e9c266debd6035bdc2323e73b33016f5ee2b70b46a7a8c594deff05a3a1e119e4937a0b5bc24e581595c2325b0ff9fec09e70fbd60f5bdbd32481b30ad826783b1b3ee4cd403fe6f4cbcc8d1694e7a46d6c45c37d72cde8f806cf9437b0c8379be85aff749178adf7b60769d45d24a4ab960ec555b81e25c99740bde949105442d5991b538f81f8d8be079bc1a04a72cc0d460e5b7a2f105410581099bd616834486f07b076ca73cc5f00ae872dbd379b6060122e07e6612011dfbbb))))
(br 102
(br 119
(pk 8 26 0x8ec07b11abf59fb41efac1ed984dc37b042e0b7aadc168183040ded80e36f585e85f33919f7cc3e81b6705c7416f64fa338bdd188305ebc036632636d5e06d83971ddd1b2b8ba654d5e07e5c379181f6ef30b5d60781ef5a82f75bed82d6cbcd9703c7527be0bd0940d856066fbbcafb2e2ee4c8c63f4c357be9de9b0182e72fae9bb95de74e33b9d616bb2d1abd270a1bd1b3e86eba1e46f46b700dfaceb0ba6ec17da73eef88d87b0675aec5a0aabb9737c29b75e7df30054e8d6793968f65d7380eccaf3398869eb4999cc231579dec16482d39b222e357da4e5d6ebab2ef35db9)
(br 105
(pk 8 24 0x1971bc39cbae9b2620319715ae8ce2eedd28ba2d03d881b1cbccba5761986c6db3b27ec0d5111765cc926f75825834a46ab85bbd0591b5e94a6927b46693a6dfe5042d6082dfe567de7b0d3284f8c33d059737aae7b09d869942e08b8bc277db1bccca6c9de253bb80c8cc12b388df665364c36c350422fb0df398cc645c3a6e8de5a9309a6797cd930f7ae56496e83b7693ba9f744a21a06f99820f5d04993452779b05c8c6af84e723aebc5a178ac2f0ee2b0bc5ab7cb4a3da481faa0d3182d12bdc3d6f2bbb206078e99f6aa0fc992d12097664e6f01eaf9692624ce67d04671d0d5c9ba1ac7cf1b3055e12720b85)
(pk 9 24 0x8daecc5a33dadadc0363ea639d6c5a0f86a9c46a4900df3b8945bff3fdc96f49f7c72635bfb459eb05b4a6db0652ccb668d8bc37bfe6cb34d988699759c9c0bd090b66563e716d8f0ca5315385a065286bcfe493918a5f2231bdce8def94acbf2a4c57a0d7b5bdeb4d9cbc8f81f73a332d5724874de75bb2de86f524bf4988d5e720e8681b4e3d74fff4cac37bc80d94e04e42d8d0741ad2c68a4e1bed9254c036062ba9b0c7c93928b65bf979ce5ff3043e75a9ca51f33bbed82ec835d246f1ed6f6d741f1d0b606df69b6180c3e01b8d8796678ff9cbce078f6ffb7311bc27a653abdd95985265282384bf46f57b0d4e0b7624e5598bd360afb6183e060525932b0063e65d6db21582a4d45e60d4b46f310f88bb0c068d73a97cfb98caf2eb3a4e7b60b6cdb65ecffc378933dde4cff1bb932e5daea3662b78ddbd3d74c0d94e17775ed160a397ca566322e6c8106566775160bdd746f078bb4c0d8285f65c270c3740db1578772f32e32ffad6f01b45bec72c5e7bf5282c45c24d957a3693928ddc8d92b1a4e72ff9b12717ac6126cf380595891eb4583526fadb1bded4c0d846c54a22ec304851ef9fc9fe65c079566e75bc5cb57cf)))
(br 92
(pk 9 24 0x288c9bb8492c1a0495b7fdc7ba7620574a5b765cec1533b49326f53d042b2df1be5b7514984bebdd416e8df4bb17b091ec9767e0c3e3db39bcfa12bb06a8a9d5fd401b378183db39d61f709bc5a12cde72c17ba4d924cea098b333219191d9c2d25deedd30d9267b8c9bf1824e5266ee16f9891deeaf0dedfa0fc816cb8deaf60aa3196e8f6ea0363376bd492eff81946ff95464b72a82f5e36e9970a33b925c030d236ae2831be12e9a815bce08292ecf04bbde0a367782c649dcd1abba8598ec3cf224def3392e88b8cae4bb6921ec2ffc4ba3741038cf0b4eee2305aea232b08cc8dddb41f4b18b3f05fe059e7d66d7b236cf6d247bf97acda4b74d4de7ba5de63db92e9e8f64bb2e1f3bb81f2d378b264c1ff186c1ac7e40486f9f32657adba6d011680319f24ba0c5e317560b9029ba064ba36e1352b9eb25e825d22efb33ca7516d92d26ce7d8906505ac44b8ee316c360167378595bc63d9c9065d3d8b)
(br 87
(br 152
(pk 8 27 0x1ef77c974da49b5362f1a87edd250becd27468b6a73547d1df712727dff73b3c6a9b0e5d5e26fc13f4c2667fe3bb819881657c0754641bdcdfe4acf2059e4fcc4baff2b969e4bb12a63bcba41d985f7fa88dea8d1ae105e31446e4b0e9ee9ce46f356bc259f1b2ccf6968ded5510a1bcdf6dbe85625446f0adcb38dac65e798d8b1e2dd17abcf3ee67714cd83ed53797d1da897e1dcf7bb0dd76e4436f610dbd99caedd5df51253a339ba0c372325985fe7d51379046dbea0cd55d5bc3a7297)
(br 172
(pk 9 30 0x7f8fc068dd39ed5e230be3c56d1ae13108d1a93a3603529deed4541926160f797c93face375b80bb3ed8547c2b3d83ecf1ff929d677317699e1e09f9c7b8ec6e33d333f6c77b3e9ce15303116face03316a8ddb23d859d6243d82ca7cf41daa3aa9c8dc86c3b8ee5ccf39edd974987ddb445bbd87c3a6d65d44de0be24d4fe483b147677894487c13918f32677a3b11d78ebe50f7e72e3acf61e53db81da7419b6a700c492d5fa3127e4ef3118d395db45cb68d87daad1add926e25d11de12939e267309b41ec929372b2ea20b37fb8fa3a21b93338d331dcb81e720a8d49c97e42b72fbb459525920dba393623ad4b6e0dc3ce5f292c97b99d0668c835dc1dea17c2b36e583d07b608f6cde972dc8bb6f9613a4c5a1b81e1bfca9c14cfdc494f97386da302437a75d1733b83c03d1c472bd4653d14583ea72530907af0dfcaff258547db4e4b721509670134f072888c6fc92fcc20f395790720c53bad14a4bea0e41b3388e6e3384d986f4b0b9a30924e1e83acdfeaf7d397b0ebdb7aa9cbea237b25d4119bc3c1be48a3123b4ddd41f4e513d88f182f9cb333d97eb375138c90f8ec5a41)
(pk 9 26 0xcf6f59d6e939a31d6c446006cdd1dfd6f42e567ac62b6a72d05792cb904f5e333df46cf3adf84189ba5ccbdbb84baa619fd79e6498b7af619dfeb6cc5927a01c827080d91a36c66de507ace5d60ccbb7a72fe788d0764d17b8ce31289eb06938cbf975b3773d88cdecb58d6ef73cb54c59e6ee23c970dd8cf25d15cff51605f1a94eef1a05cf245a6836cee70dcb4b9bb81da1b0965a53e13d78c5a10453b1acee10eeed0be05d9dcc5ce01ba67b017f59de2d053b4ac16edb46fa6799dde5f17ba2e03ba82e2085ff4ce86c3dfb39edee9660df40677bb4c4410f6883dd602fddbb89394e5384ae3b04f1a123cb33fed92536f424c2fa937badd272b33c2d49d887f44ee5a9bea4d465a67f09efcfe43e95f90bf973187b6256e1729cbcedd253c84beec1a5c4b815ba12a68da284e4be78f545df821bf4b3cb3fadf41e7acf4da15a5e9495aab2edee0cef0cf763701927f20191beb28f95aab7a93954396a49e72f11c676c9aa0f09082a34a37364cbb2f8d52df729d463ceeaa37aa832a0e0388ba3b2ee353bd4a20f194ccfa3acad1a39646d4677a4e6ee5dbd365ec88ef3366ee1f9295c570ae71f)))
(br 166
(pk 6 16 0x2c6497e7c82d76e13517a6c4a7917a68d4e5252772abd46f54c1904f3d4541925f9458bd36b3cb84b1d97497)
(br 119
(pk 7 24 0x14ce5f259e293b9c4ace626167846c11ddf7b546dc9223f5068a666e8384a507cb9d167b8c2c6caf63cb5246d60ba81dda60f64c1a5ed8d1918a66658756e77a0e03632eb3dc7b672e955094ef2ee673ac06c4f265ab6a83497f4de5964dc2a75dacc5daf)
(br 157
(pk 9 28 0x33b556e80ec9765835044114ccf71ec473692cf7b6129ecb2dd505742718e823be5b75ebed14eb06325d1b3cfb6630b9cbe79f58f3a330a9246e6719368f54152e5dbbf43d365eb169976302edbbc76bdd30a5924a2efbe99376e5395de0ee72f99df78f5e5ca4add52dd80e83a82349546ff764eb3a4fd64918ee80c6a5df912a4ee5f59be3cb45765ba72f94beb230e99d4f3ca65316882939f79c65518d5db8d83acf49eedb27914be49dc5e79dd1ec194dcf5ae91ddd9b5aab7cb870b3fedff97f70f39de536fb1ec82d52c82e16a365b72a99aae1312eb394ea337f1ab9653036bb8b1c2c6a49960bbb427397c320730c98c1aca3668dbe73b3a58d9c1177258bcf4c1778f23ba0e13bd55762a2ceafb83d4b7bb07d637cdca554659f2dd1663b3acf3413bc6ac11ea3625c5d331e78d5a6a8d4af2cf5aaa4ee7608cec6f26caed6aa75a1b476551abf67be37ac0cdf12d9c34a57da285122ee944a75b85ba0a6f83406a0964654bce0ce31a9b2937ac7bf3c5f21774a65e40d82c99f3518de992f0b3bd6e9b2a8dab450973ba4f1b1ee8a327776494db85ab7ad26a8fc81bba8dd31f)
(pk 8 25 0x44733892be77895ce1dce7f73688d6ff54ddadb3fd7403b06ed41c6775d383a67613104b2e6172f9fef74b1975dbcadc26bccf053ac269cc5ec3bd4ed1883890b8c8771d2bc256ff4559247be504e5cc5b7be0eda71265fe8d5b72c560e7b37ec197e6704d79493088c9675ff20830625ce6d32e238fce5f25fd3d88c13bb5d47e7b3ac46ec9defa4b0ed3984c56e5d372943a77bea6d1b1f))))))))
(br 121
(br 110
(br 154
(pk 9 28 0x2db0f2c0b3d417391694af80cc7c26f39d061bcc8261ce42b890d1b825ef970480b9e9c37b046ea7279c9458c6fcf6a1afce5233be228c95dbe169ce33016332e67230dfeb36d06032782434e437d1318369cdb2780c7867512367b1bdca4e6bb19dca9da30bf6a4adb3782e732239bbd149d1475b97dafb180e4f08c56b56327b5ff582337ad50715753994bde05d474639b6c5a295b6259eed256f39c38522435ca1bc86c51a1cedf76fb387a09526bbdc46bb27e099709723c406cba88f4558c0702ddfea17dee637bc13b68aecd38dd020d6be8741f90de5ae08b38dee15b91bd30ce01278f4a5beec891be076d17ca3601710df6a0993b180635ca4185a1e9ae3753945ee24e42d6f9bfa61599d532ec2095b22301d7616ba9c416788f59714e8b6dbec1ba847c253c611a0ccb60bdc2d00d444a3cde47b90f)
(br 178
(pk 7 22 0x6ef454e36ed9c9ebe906df0697453ad7cb7d06c1b7593a4da07abe6b817a37e95d0dee21bd49454e1a35eec0f20d4d6ed1a9c74515d9bd4e7a0682eed6e9ecdabb0e94b9670fa836753391eaef5f06e1d3953b2ef63d8703753a4f1e949cd76e7767a22471095d9b74ea22d0742b3785ae102d378734ae8e1370d1b27a51120b5c99)
(br 90
(pk 8 23 0x2b738562bd37c5cf1653cf70203728049e67c3ad54ef900d31e5a29ac13f7c0a9ebe2bd03347971ac5ec1510ad64c8ba65dec2ee5d9deb6093cf59585ee260fb8330998562f5f780d37a4c116fdd46c56d22537a9d1980db949e17ebe08d6fe727954da9c9e939f7b88ac1fce7bdcabb6fa337ad1b67a9174c86fdb05a37b6c49ba5bcbc06ca78cd827bd9ebb72a6c266d2323a1cb3efe702038f)
(br 120
(pk 5 24 0xce037ba7b2995814b425af828951a3869a7a4e0d728bdf437991ef4a6d14e5bef7)
(br 50
(pk 7 21 0x8c3a1a03b042660d2c8d4aea6c1729b3ba2be973c66693966e92bd977517adbe0de0089158a9a337b8869bba4439969518cc5712facfa5d12e5cd35e947048cdb5de57cc19b4d76fa4c241a41875e6aa83b05533f7)
(br 218
(pk 7 21 0x11e0b499cc783597531bca2671bc09971bed413991c61dde0b565e4d4f60915088eefa26f0b413827b21d6ae4a735d07059c85a6e739924fc8a72e3886ee9a77c33addde8316f1eba57c7783c6ee6f09292c11b9067b69f7)
(br 78
(pk 7 28 0x1ca3cba022a720bba2b2be2bfb82cdd7133c4ccddaf435a3d3c22e65de23f4b95c2a23267152ee0a9d0c978658257dee7b528aa2b014b50f2723f331de7a15fdd65360903d3708c34d5447102f72b93cb57081b0eb2ef69e719c466af53671e787728bcf2ce771761dca2efbab8656af780601c6e3c37958ae0402cb8527b69cea2d2396cb8bc9e9b8a2bf9)
(pk 9 28 0x3332ead46f36c498e806cdd9ca2245de723db4b7090d2d45a41824de47a295f8429dc4869ae41b0645036f61afda96a3786b859c569bbc67df11e13835de641cbbdc5a3452c82e371de070ef26a57c199f3b6d4e02daa2419a8aa98dd97365eb44760ca42445d2d3d13cfa2eebe7d7b73e979531de5d20c2d0cfaf8e9d76a33a36710d2d41a06b917a32dec1711a880c5e8a2a715346b3a6c152773806c4a3cde0ea3c6a0d1bf61b0cbb8da9555373b96beb3c95a94078445d26c8830b2c8d65a1061d7b65ca48ad692e56bfa472ba9b32693386f33bf901a28ceae33b99349a4806831ac2d4dc38b5a21cb3868c786a06294f08ded976d00ad50e3780db6cba88397ce37a9d6d1deeb4dbc80d8a6ef1238cb4b5c19eee84bd06606b2e12498e83c8ec1e6f6fa0eef21cf48379354471def6c1f7))))))))
(br 154
(pk 8 30 0x2427b2ee255d55c1647c6b9d4c2d1900402aeeb49c5cb53190b7c8d95349d1b6be036671915679582f629e6d41216b2eb353b6cef0df15cc46824dfe46514e68f068ee1e7d6f7b5379480dc246cab9506c20c3b8f53abceddf0ae8e88ca1c2f9ef158ef790dfbe4f59a3dca03b64782f02359c54aaf739bfe4a8acb28cc8f0319454389229b696a751014795eec23258a8aa5972abca5eea7510173856672f8cc23c45153572a0b528ac3ba28f56ae41ad4c095d76cb85a8a299edaea915eb388940652d527bb566570df1a8f390f)
(br 50
(pk 7 28 0xae02f7099b5f0bd6f406c62ed78eb86e7496403f205b8f9d36739549c158a8082a9c2d01a0cbc17874af9658664270153bddcff4d31a6fc553a3901bdc2ce20758c3d6e4b0becba9a1c6f6d85a2bb521c6414062b0be1d739c5971bdee1a6909514985a0537a4e6d178ab2e69328a4a6be097df4a6c1671d5)
(pk 9 26 0x19c5175670eacdaaa6d7c1ad18f0b6d42f8ac64a4243251ea1a19af3a87566d7ca424142d15d7a295edbd19871ed6b971de61c3c98646bbe33a365715c5ee5323abd9df15f78ea6439cde6b2bb95926a0219c15a86a1a6e89980717aba57aaf95e57aefb8873117abf3ca43a02e56aa82036c864c3871b3148be4d7f743757c7b1333c8bd7b858cf8aea03964061d291533cf4cedf33fc8cef2578719f1404ae0317a3749caf74395f0c7533cde67739c756f2be6da79d715ca2a02032c958f30f5e3efba4de75f348173780d5eb5d53e88c68f495f2f7b9f705441181d82f73bc2fe1982a4a2ea06cdf591754a535e3d0f55e54dff261b48199c633d0fbe0b3cb01c56af21ed47ada0a689ce7a3bcc1fa00875de7a307e89253875743d290b1b40c3d7b009b416ec80d4993106ceb36d1b76e9ddcdf9e94949146c92b746da330748055d19bd60345379be52378f6d46d2e82d6e1f8c3d17b94ef01d5eed982199826f1e83108eea1652c13aabc7402ae43ae90f9771))))
(br 166
(br 114
(br 91
(pk 9 30 0x192796a65dca2376cb0c14563269d463cb70f16bfe412ed49f8a93d15c20b0782b7ae7765413de33da8dca2e8fdf3fc0f3f0a875cc051a2b1b94acade841dfb31459c8add5d295db065137d21d7fd75e412aeda945ca3762a52370d0779e97508e0d25dab0620847f673153de2b19f7cb78f0e85f290ca1dc68c568b7cf7b4aec9ee715b0c3bbeca4a36e17dd496c47d993bbfe3f15618f4036b77491041d45c90be2a0db50ee47b681f663c4dcb572fb7c07317b2caa6ecadcceedd1f94e779194c3599c383aa2529b7defb25b0d1e37cad0e53c7a89502e4126e28691d5b87746a88092d668ac378a3c4e0dd49e87ef786ea3d4490e2dd763c41f32d4513da711adc1e7b03bec82bcc247b0dcb91e9707511cef3d8467a08c14ad14a872c2c7e7648f53230977d766fa3ce2f3f63c5649b4ba34156677919e18547f65871bf43e993)
(br 81
(pk 9 33 0x27b9cf2fa88dd6f0901154417cb4ca24c0da212cf998046b36ff79d30dd6c4a298136564b53d39d26970d4b5b7808b27e2560f74b5bb2d5be0d4daa365df6c1b9c9727f901a0ba69b2eec1b2e3d5dbed7425f9df6bbe526c1ab57fd9856517fa9c82140b86051e99eca6f689936e17c56e50e97bfde61e8943a8215cd82f8d9a8256eb64b87728849cf1b9302536d9a71c53c0eed97cbc313c1aff2d85a3891b06586c6ef66661d5d1b4fbbe192e4f7296c266738b40526370e986d761a91bddb30aae525055c32fc46536c875f2de655416711c4bd0e05a7e49145773692e7882f4c633618df986cf64f2376a1af7dfec1bcd769b6492efd8c3ccc281b8bd290ef383a97b2c78ce123d1049ea22f1de871ce7323539c577442d499936243b9763c8747ff82565c337fc9e6b2eacbc5)
(pk 8 32 0x2cce607a3549ed6ea75112d477cdf1f9ed456419d49b83dfe5157c3b904029e15d95830170e97618410a2d4a80a4c3aa71a8556e53651178fe71658f6be5bfb2c9ef3ecac0b5ca35293af3323e893d4e37b99da8567b4ca2d7ffcfb8d37cdf2bf216f45887526358a288fd1e3dd7c820ac57f9b496e52979bb2caa68af297051fe338b4b6fb8f1fbc8f497514681b02f4a3af875925b3eed52671e79645df23c29bffe3f288a94e4c1e51ff1bbaaed154eabd9ce74bec36511ab7ae9217dfe7115a296de6eaa08a82e18410b4c34bd9978e2793dffe5c1f989cd44f7a6c16154f08bc78049eded3df469be141bb3c38b2e233bd8b27ac1890bdf2dcaa6fb579ed83d228890eb064366d11826dda37fbcc3b83be5c2b76a719e36b53d92e1a5d)))
(br 110
(br 96
(pk 7 18 0x1454ef3608ac87cf38861b0d5ad17f83cdfa9ca4a399ba8a72ec9035beeaf74e99983cf6ea3d86b0694a70965d45d40b482dd7b4515f38f66a2be904a4f0673b060b467f5bfc24a7cbaca938704bfcacf4cb99)
(br 120
(pk 4 5 0x14ea28dd3a41017c24fb5)
(br 58
(pk 6 22 0x294d68a5aab81db5672949e7b7425973ad1ba4e15902d9e35023cf3e1c569b22b4a1dc2c1ba851cece5d65db41061ca9a4c9667afb)
(pk 9 29 0x823690ee25760dbeb7da9e581af790eb60836b66f590e1514e59b294160a04e72b0b59c1eff39aed26a20206d99cf6a0edb823716d0d4b9673f991ba09ce162caae149e73ad816e72ebcc25bf15371e2823d799ef476a535a60829351232be2b4db2ff65a8b5b32da982904ae9b7d8ce6a05ef45de60a1ebcce68470ee57df6524f0a866e29b6c360371e0eb756a24916ae2fb2d80d9ef27711e1a1e904af85846f85c4b6b3237af89ddfe64759597505b4b5598296c7be995d414dbec174e837b37389dd6a6736a2ef94ca4a61a59dabfdbe9b2dbed652b06d8fb75984b2e51978aef5834272be025965c24a4e787ea39e3d0eff65cc9ce758d8ca9b2fa401a2539ca0236a7d1b5052d8c8e167e73851b277158ba1ef3090ef068911bce1ce71ef764c2d5de1d5d06b454e54160eb64a7bbaaa17d36208bbf65d8f4aff529d48c9afd2966f79472e44710536321e47f98f78f5d448518f778a2ce1a516d3d94482128db2e04dd930db4ebb09877160c67539b4f687008949ef9fe648ff277eadd1b94be58ef6be05bf4e0a07c780e08fb73564a0db7cafbbe894f0e29fa890d7cca2646fbdc98ae0fcbe9cf))))
(pk 8 27 0x19ee2552d07accede160cc11292dcd6a1de3c4ee0b14f902d47b3cceae1df7c0f7b04b1e321685f25c141ec18deec47a92b08e1c0287cb8eb15e1d4fe60572fa733b255e2bdf3d9cd0e2457a091e2b8515a6c4ee0770abb19f28d29dcd6a1a056cfeb034bd4131729ebfb0594df6e5dd7f9ff14576f80a8b741aff0a7785f6a3139c79742ba9c9a4e5d31014524d270a14bbe3c23b7094d814cebb46c5e3701ca4c51497ea5a87812ef3157f9926645d5bd11ece6624be5f3f48970b5377fa6ca5e6bb150920977ece2327789715978347baa02dfb515d85f027d8928da90ecb8cff9beef6ebcc7ac19e61ab26d)))
(br 171
(br 154
(br 120
(pk 6 16 0x8d06817d9bbabcf7ec6c8e03591d5e2b9eee7db2d154c162bee82d25191e887e0a03ade1fbbb8f5e61f8581bba05255055e8d53a7457ef9f66f398f515e6fa2a7bf8b)
(br 96
(pk 8 20 0x114cb95c06defda893dcf45afbfbeaf0ebb93ce765b5f37c56959728bac16c23be8df546050e43e5fdcfc87af114ad38558c03ee65b054ef32bc69c21fd139beb1a9c571606f2b3743bddbd01d305adf68ca7ee2539b054e01ef47bcba34513f608a6cd4e1ffb95d41a749e21fedefc7baf450a1ef4eb3305cf7e8b515298e6cf6af758d24c6871f95739eb2b530d0329cc7bd5c53a57027ecb8af8c1bfef3322d285736320eebb1fa882e0bef58b4cb3df9a3571ef3ae9c0314e651c10a0683bc5a2b19cd82f719a6e72f)
(pk 9 34 0x6a36a7416af424abd366f91e5d9786bec591e0647cb40b4ff7423df5eeb6cba9deb1ea94f79f9284a4f65d83534584a0d2fb311b8f327685e1a969cd4127b2e1dc16b36fa6c072722cd43d6041a145560a9d73beade36cbd071949d3c6a53c696c052fe157095162906aba4e02abb854c3b9ef7c8b0595b7471c1de88b0bfde3e28512aa99d71e1ce9be91fcec1bdd661682f8f5709ff7047a04035e2360b709cceb68c1e8b53023d32c56cf7bccf068ef8c0b4bc020346ce68399651713da823528e38f0ee3770d1db1fee2a38f8d15def33e2c0ee2d39b045b4d8de3e99b66dd168caef70a6f1329c4a3827b3787f1ec180c3fc601250de3b9be2ff711ec6c185d97279aa5aaffb7dea557666bb1545637a36b782c9e8b7dbcd1a3d0ffe99600abbed1d8f7dcb3a0b9ca738d32d9cc57c10ee0329e34d81a3d9bc5333772795c4ae7cf193ee2ac8a47af34d87f8cbbf787)))
(br 169
(pk 5 16 0x4786c5b2e27608337bbecaf964d28fc6c31ea1c8b5b9b6cbb0da4c5df9eeaaf)
(br 114
(pk 9 27 0x5388471d1bba918ef8040e356d8bf378f65c138d43aa6db02e7adf754b29ac83b5e47e0c0cce76e3b69c065df1e9dea72927a9a1d6c338f1ccad1a8701c7aaf3bc86d4113b8487bb65c6e3f1d6ab38478eaed487bf519add9746bac1f82ce7be3d050abdeb7f237d5e2f4da3687478fc7748fbbee17491be9657e1d11d1eed533bc6f8ddce55a51e151b83d5e8773f91eb2e3a75bda88df61b0706c6f8dd4586b373a341675a365e270538964afa1dd4f62d0a311e146068b5f697960c05e8c23b3a34675d8ff84c97b0517e05c0bb3a59de3dddbee7896eb3a817c19ec4b8473d013a597b0651cf67733c14ddc771aa171ebe8c4cef105a29ad92383dafade1737776b0cc41689533bb37dec310ee8d7d9bb97bad5f33c312fa6cb0d34c67fbf223c5e0ccce96169ef693c95a36876c8154c77db0ac7b6a82bed757d1e9f91bd2ce7bceb18c533e342585c38284b620a169ee3cdcde00bdf78bb59c5f98bb4ef8f28b886ffa790a1582f50d)
(pk 8 20 0xd3f41bcabe945de465a6db65f18ef3d738b6018f055165c94698f4f0dedf2bea28f05d5c03965f46b1c57e038f632bed56977b9df7a36cf1ac1dfa6cc7a7803350dd44de1d13b95f278573c79659ea52285196e91fa5ab5eb2e35c7d1d5133bb4a34dde1a6ea3d5d3606a3c2df65e7d9ee3d0b49e041be43d1bcae0f46e151e8efac1b9e7ac5a7957c0ded37d1e9e1e2f3eb1b95f5ba98342d0ee90f72ef60d2175db851aa9a7d54b26ef4414de7b32c560b4c9ef0df0e6fd3bef5))))
(br 169
(pk 6 22 0x43a3cef7d8eeb75da9c547a5be3c0ef9ebbc653b2a0c4b81df3acd4c6ef2410822d33d0f8782033adb6cbbab7d160d)
(br 96
(br 152
(pk 0 0 0x0)
(br 92
(pk 3 2 0x546f8b0f)
(br 181
(pk 8 29 0xbb8d02a60cca451bfcd969fb3238945e57dce6f9b24f6beb353874dd53a1bcf66fc19cbe6ee4f6becba9cdf1d31b23983fffb6702f9c67d2ed1d474837116d6a1d168b5af5bb3667ad4a33f578ce5a837a0d76a6ceb7538ce3bd4eaa40bfb56f8eb3a9d32ed26f5b9bf45cea7fa5954ecd81d0a3bb676d88ffc41bfce273764bf538745a6ff6c58418dff6a6ed05abfdc2d9f8a773c376795a9b04de2f0086f45a7164f107668d00fbabdce4122c1fb39d60eb651ac929da22522978ebb30de2d313cb636a9d69abed457c5fd7b9067a0ffecc81699e2c2b2084165b0437db874a576cba9c03f536e757803fbd2fbcd5b322f84c111aec3aa78d04112abdba56bb4d99107ee9706733c7577d4e241841e73ad667e62af7bacad55325c4b996357)
(pk 8 24 0x24fddba73876480e620e927f7eb3391a3fb295ea5bd2593d975b820b3aed4adb5b8745a0aa0d5e984e69bff51178cf7b5173e3b516c68fe887f4a0a8aa6e73eca7fc3fdb1eb8d8470dc15f59faee73929c20257052f208c92e1f802a39eb5c60aa62e5a6c97c19b6933d8dfdc1fe7d941dd1417cb8411f7a942d76aca9bfb73ad4fcacde1f46f41a2bde93ec2a2d677f985f496cbb5f37bddc232a0a89cd4eb357b4a4d4cc43ad9))))
(br 186
(pk 5 15 0x2995d7feff7ec9700fb62bd949e693736edcfb4452413ecbd066fd3673)
(pk 9 28 0xa5f7fd2ec7a942b499ae3d2a5a8ef8a6f23ecd4c64f5a9b7a57870de7d8fb29f637ed8195d778564cc41e7bf33b247a036fb13b8d54a37d1c60cc51595af9a9cc4669b379f6608e3d292ca6d4e4c02db7d8f2eb9c37da819d11b51f4e9ebff2894df4de5d7b964a3c67d9c50602f1e17c65b65247a0c6f3d6f611bdef71c64c8f2b119c78de04f7870d7653e8de93499b7e2cb0ed9057755dde371060e94a3cd977a4db69e53804ad1e51b32796593190ef6ec78de2773cb7bab90fce4a0d7f657738c7655040715f85446f1b9b201dd22aeb9e3c133d7d661bed49f5e9f8ba2b86fed5ecfd140cc3a52379bf17526e63dd3318f07ef7504a45ddd310177853752e12413320ce25725c27d98c92e62ef1078c16bd3193d44150ff620c9e5aa1f74ce625243fd87f8d469428e6d97d235646b546bd8f468bacaa6539b06576497378ce5e3521b1ecaacce7079de1bf4cc643794ff8071ed11dee5f14d9b467da98f49705db0b861258f5ee72f9bc77056d6ecc65dc7d394a23b02d7db672fb84de52bb17cbb7d39eca1f883597ed4d6a6f8721cf6fabb7b9b857972086f7acfb4f118bc519bf528a8f5412951c3)))))))))
(br 154
(pk 9 31 0x1d66513feecfc0b1f2ec4e1f8ee7ffd6accf0ff39c2f76a9682fff290fe48055c2a6187186ca797f1fcac6427292bb3c5ab7917985eee73d1ce8d925de30f7308f99dfed19fb1a656ac083f73fa052b1c9a3bb2a6acd1cce5ee676372ab8e572ea2b3f9a31f6782a6a2c717f936eca869fe1e8fb46020ad5accb60fab87ff69b39fe82eeb87f8e1c3d052bb94fefb678d52b7d8f4a99055cf04397d3f99d8dceeabb72b05849a550e3d19b2910ffb20f10e1fc6320f9e98fc80dc73e4387cdc6a1bbdc1ae25105e2864eb0a399a352f5bdc7a7792e5b7da2a7c64bc308ce3ec92ddd996ff05da30f0a3ce234fb3de4bb0d4d8abdcfc0fc6fafb2510e7f1675d3e8bc10d71e9f835ee677d32da31d637524f39232fe2b8e23fe3d1a8aec3f0f6ac547f3d6be46e1d93650343f1f0519fc8a996ff1925b0669bcbb086d14a41749249e7e11387bb2473559c3f0b9137b07e067d35143fd18c996f107b0fd908f500c651ccad11c1f86bf8f83d9efa25bef3)
(br 114
(pk 8 30 0xae41ee66202e1e721cdca9e1dc4f36537985d953b6df41e67727874277fb06933c13edc20fe76339c0a2ae4fc736e0acfae80a22ff3d9a4d871b53bdeb6332c6f2fc27515b950b2d41dfb0552a3f4d37b39c22beb82e9e754556e6f2b7f1e4fecfa43f122dcaf98b726b9637d05b0637f92dbaed2b34fb9cfe1a33bcd5e0f7383f8797775daf9ef379de75d660ac97ddcdfadeb70d3fdc93c37957b1867bca7c6af64a886b9c37952ddc85782fb07ae8ba7a029bd887fc103b98d95c99c3a790d283d70581b8c72f782a9bce5f5af95532c2e4424127e1f8c1626f021c9553a26ec9b56edb079cbee173b18fcc4ce121d16e54dee62e9ff48540ba28a83ca2ba07f3b9338adab6dbae0d17474b6c67383cde3991b5cf1b7651bd3e97)
(br 110
(br 152
(pk 8 24 0x175758de4447f7bebbcd3e4f0537c4b9c54c6e6639e870e7f3d74f9fc2c133464cf19010456fd7ca88044825ef30b7c54e61ba3ddd3e0ec15135d0dfeea71466e8e9fc5df31f16aef0beff30a11c198a31de617b75153ad94cf733acf30ebb726e8cea9e48d81653e78f98b9462bbba2bf99d4cf57354da4e3c9cf50a33e365e0fcf8af358defa4bb0f8de57c273999c24654ea94baf3051ad365917a7d347b1f771ac0e6a22f3594e688e6bb74c4653e52c63eb113d459f771)
(br 157
(pk 8 23 0x19d76c1a26b2965cf3dfe5aa73dbd6e4f92bae1e3af6bba12b3dde15d9f480be7dc719a2a87191ded244eddce67bd8eff701b1ee51670b377bb3a9baea16d20b0e2ad5148f6ef7303dba67f96ad7a3bdc25d5ba5a64b715f69d1bdd883e8ee93681b1925a4c8dace01bea7bedcc928cdd9699e3233e962ce6d3774d129ef1b61c194f2c86c172d44fe4df757b1517eb526b695c5f85079eeec29b72eef32e98b48dbd5c422fee3dea9b86462ddcda38ae8e255ee3be23a68ef7b39b54f47ccf115a4b26bbdf46e75d96f87165c5e63e5bf281ff69a2b8c2df3daa1e96b7c3e9a07e37f)
(pk 9 30 0x711843ceb598e2e6eb9a4ef2d82bd6b332db6d1949a9d67d3477893a9b5c8aaca1eb13adb8a69d0f677d149d369a0b84e0fd288ee5b60f911e5b6825899d4e56ec19880fa5cc72a4e734f5d9c627a3bcc428a2e4a8c365cf2261d2eed228cef60daacf0779ecafa29673cbf73da9d66d29b71b5cffc01c627360cafa6dd5c8f8efa2671baddd96dbfcc8e6121481336ef1f1b42c1fea5bf64b2617d95c556ae4ebb6a70aff8c67c73d71ed9e1c1ebe9afb8eb3e617d8a82b84f2dee00beacfa536594b4c47c3bd473d2d59a23b84b3ba1bba8e93cb6ea9ceb3dee12cebe6be64dda74b5713aad61cdb3d1ee38b38f6d4f79d7db196d3775444d4eeef1938829841e5b3de88e87727b9469aba091505b54eb1164a1ce667317bef94e06b1375dce32ba5212e12c989ec71f73aef8bb0e39911f157de3028e5a35384e52b317bcbae129a236fe7bfc47cc0f7f)))
(br 127
(pk 3 3 0x67c4dd711)
(br 117
(pk 4 12 0xdd5295dce3575dab7dbfdd93097497)
(br 94
(pk 7 30 0xd232237fbcd66e16660a02d52bd328ebef3e8dee1d584b0ce5fcda03f84bbbfc175d9bc656f72be5a5a6adb55e56d5052e99d665fbcce6ca0df65799b4077ce67fab8f21232c369397f221162632a4f)
(pk 9 30 0x2ede6457784988c5ec1e3ebcceb324b01999ea5701d91abe17d764444d8cd3ea5c32eba6a90cef8bb5eff1d6ff53bae0b33b095c04bf7b3bc64cf22c161b4a8849aa5761828f9ae3d12e1e36c377cd51c36567bfc55193d783e4aeebbef2ca1a1e951ef1b48560d7d36b0c7cf2042bddeacde619861f0552bd83d456602124bb49655772f30c1cf3952d94d27b7b89472c9de72d0dea080cadab5942ce1f098799993dc06b286fa53df9206d9a2986c92a190684e30ac659c373ce8d5e0fb397e8ab336a9c27548a05d502192bbcd4eb30918373be07fb81faae157a5c72a72fdeeaf10de8ffedccf19fe61a694bb04ce4f834c99eda30958f43e2a75c1f15d9e64dbba9a7dc170b19ef457b8f4973786592e4729f0f9d63782e89a4f3d19a31f3cfdd826d1e9cafc7df9e33c37746f0f8f51497026ea5ac64be18e4675bebf3336d9e25f48dea2c35d8f592145b996a75953e8a1f79bef70b1fd0f5d7f0bb5e7b2bed192e610795c7d3296be5b562f4ca6122ff73))))))))))))
(br 134
(br 180
(br 161
(br 115
(pk 9 32 0x22d5e452b8fccb11aa66a7757efbec7350d7a6ff526b89ec6cbfb74dfd7c7f22f0d44d935d1a9f27de24f93cb7e5f5db740632b31fcfc2d9f9e5adeb328bb7416af5c4033c4aaba82eae273c4557de22e555329ef05b74065738adebb7987d1ab319717d7c340bb46fffa3dc1b11627294f96df67f1bb5f76e749a9f17b3cfe1dfc58514fde68ede27bde06bd87d1a03668956c0d4d0171a7318c726df3c669482a0d9373bee117452aaf349a7d9e718733cfbc0b0cdf7f2470bfb5bd4d674c7194c12a86494c30a3f8565b0a3f458b25a7f50ba8fc1a3e21b37705675bf0e443f0fce21adf7c4fe57a49bf9cc4a3f9fb2515f1119a049cf8722e7457c450f431d8b68a38d78c895f6af4cf8722a1f3aea6fbf82d289fc32281197b8b6fe1f2333de3df3ef30f8aa32ea6f95a4e689ec79d0e2276335c88719f291161b7ca7ff37779c3d3)
(br 177
(pk 6 20 0x1d7cbedbe9f4d4dd2440a1af8adef9625633ad97e2e30c29ea882d3e4d7f328738ba18affa117f20deefbc15d55c3fa1)
(br 110
(pk 8 22 0x6e3af042753a1128feb85e4e2f1645853042360bbde5f7fee50b8bb84431f3d00bf81de3b37777a85f6574239cc8bc9fcaf956b71bb5c371ea2fa935828b1921b5d9aeeaf3e64546da3639338414365c53e020b9e1281b18ef13b484a714d26cf8669dd8c05c3923bce217abb092d2071baef57108fd486cd77d1bbcd34aebb63f22df8b87d765753bbec98ef07cf4f6f3ee2bbaa69defe1a10c433d1ef3dd43d0a5201138064c7cddd16e17d94be70e1dea646b7197aaa7d2d0501458954ea1df62206e3df)
(pk 9 25 0x18d423591757bede65541cf18f82b3aaf87186aae796c22efe08a5ae2e7172f12b6d270a12859de2de36fa1c6b0d22db5baed5ecea4925dcef290adfcd967bcceb1dfee2bc47e622ce85e17d36327bed1a83f69afabfa8564bbe7bd08161ca650e3717fa67b8b888f69385179f5bb95f35eee61ddd4a3e772deee2e1506c73758ffbe0a66ebf337c94738d3ef2f6fd20f1731f349cfe95fdaf35bc1a0fb8ba69a49dd17a9db9d3efd9e71ae2632be69fcc31fd3f3403ed894fb5e3f8f864b7bfaaa4d8d0d01af38cff412ecf334a58d4537c49117608bd0ce617f526ba96dc5d1a05437bb04dd7f2219469cdee277632350d15f6b7712686bbf9ccc9de4d7b7d80b2e4d1f5983f9e6be8d39b7aa5431fd4ab7ad87f03260fd3298af93bb526eb7171adba147f2279117d07e9a4fd4110a8dfbcbb054fd2ae8b))))
(br 105
(br 155
(pk 8 20 0x33a790bd87d59d7c48bfcdd0225fa491c6bea07cd0a750bc883fd48a4fa41f155c4677acb40bf2c870b7c6de0f8711f873d088519d61fd25b709a64e292ef1e489cfc41f8dbf893b3b420b2521c873f8fe303c14f7bcbeb79feeb7395c42370f9cf9a947f0994c3fa685e4698ff9d7de946533a15f133ac6228be62108f46124a9dc832aa73291382cafcca251fa1c1339df08a987a68d4513118d273a358495b8ae5f8648ef37f9ba137d96cfe5405c3c8ef7ceb439347c54fff3af)
(pk 9 33 0xf794ab78aa7f1bbdd5f2d2d1ef554f3a0bdc6e2f15f0d428afb1bac372db4587050c322bb25b9057d43652875da26d19bbb337687cae37743b9798a41a97d47b0f03669cc0df7035774563f2633cc8edcbf8dd4287049c9399de2a22e71457dfc4725b7c5bd70bc8bccfc651715b242482df6f72531ef856fa1f08a650fbf9351bc93aef85e6b6e8fef6e2ecf4fb1e91d5c6bd186573f83de4b6e514a13ae7b853e9a397f6df173afcb3ad7ad2c613028fc92c09cd15b94509245bfb6fb1b4d799202b3e688d4adb38b83fe87cf6edd275710af0d574e3348fe0987cf113a68a87f9bfeea1efeabe790b08e1ecfe1089f49c454160d9fe690a2b13319e9fe4ca13146727fd338bf96ebb43e57cb40991bac9a09d6fe2e3f9eb18ae54341f0ac5871374935c8349409ebcafa1cfa518f4f7e524f63f86915caee4d157c4d3867d1f0342bec2b0ea427757a09a6506a1c167f3912efa0c871e5f70e22ea14fe4d17951fce1b1fd6c2aa6b88473c710f30f7c0b679d))
(br 182
(pk 8 29 0x1ce3e0faba1add198ad9e936da947aa6f8bfd4204f23f00286e27b9310e84259a22130447e04e36b37f0c2bcd7d932c6a9804fc57f223a40fa18e3354d76df2308d5e06ce8449a7e5733c26db695b8f4ef79b7cdb699311bf8fe2374a69fc7edb93009e847c88d9dc62be288adea529fdbccef33b9eaf40650bce387182860fc95999ec550199628c8b7d8661d7a1df1674281c409bc9b9d86d2939e7e58c249cf5e8731b4bf8966c99efe467170a1a438ddda0b155df2ba4c519ecfea0ad612912d8fc1edc64f18454934960a7ff3318695)
(br 91
(pk 9 26 0xdac570d43b3332d6e0980486f8b25e58c7c4d0be556b5b996d1a0cb5a84215acac761504f36bc222aa7e14c35d87809adc34ae5278b2e2125f6fa1fcc41eda2d4d66c37db8514861f019fc142a4a477e4529bce440a10cd65d17cc1577e30780b8a80456348be9ef27817cca55ec3b5854e2f25b419e6b7db10ec377be8283df68a73793468a2d24e716af39931cbcb0d5e2f07a6a295e831078c4dc6fe9313ee27f792da184cf47f79e9026571cbf8aec73403a15310cd9798a0263457c4a4565559d2d9fca8838b7d8ef7db19284b27fe5f39070e0ef71732d92c10784df4bbb8a4ec67f794594834fc0993c3e870168d349a1a609f96c97d9dd21061a2a4be736b03bf38aaa6b339ede8acbbec06d27f04686d5cddc8d10ce23d2477c456d255b591dbead7a307ba30f8571f0d1ac0855197c2b7b3a870fb9f18fb025709dce8a9a1333f923996c167586871fe2ca8138be0f7c5ce6e9284c881a60a2c548857b)
(br 84
(pk 9 31 0x61a2ad6659ba736aa1f8139add32d868a9f7dbfc2b0f99914734e2c7522d28afb61a2d4a52daeec2fc6ce8212b5e39b70a8132f7921a95dae15ada50e8315ce47255a483732bd0eb720d8e8413a5a4f52bcc2f1ad6e2a7b4584d9d1eebc87020fbc4d1dac13ff8b40ff56310a849e789a6982d22fb4fad68d76add164187a7d26b7155275dabc2661a11799524ebd59a29261624ca857c7c8b910d278c02735bbccb9f528890d770e46d27ba02657868895de8a68a9f57b8ba2dc87e1bc21172654e4bc2210cfc7ca735c5dd55ec6e60f07e553e1f17a2abed654ccf168d1a735290dc20f4188b9f0f96dce4f9ac1e43529d69b85bab5e18c30b0863e7edebfd6b52808bc540f77af07d4f742f15291ad51a6e31690ff61ce3e868d799ef20d6b5bd26a504c2660d09264764895c5d5efb3cb458ffc8a645355eaf48321bec1326cfa4de6843f26d34f906b346a1c5e1438ddeeab32ae7578efc357afb033d)
(pk 7 21 0xc33fb8bbfc1a5b5aca422b9c3a698dfc2f54a3984c1fb596fc5c1f3f045fc340f4d9329428fe418269375068d91f8fe8fc8e74307d8714b64a13719e5c53f953194cbbf921fd8fe16c346e9f60956156e7fd6e3c506555cb299f83c3f930ac38ff8c0f11db08a1c5886a77018475b977578bd5e9067f1b9de558262d068ffce3f9521d87f62503))))))
(br 155
(pk 9 32 0x7f09adcb655daff07adec96d90eff0794334ea3e57ceb09c863f1169c5b88ce44878382ff26f02f060de5ac8f941d34eb26ffbefcbb8e4268eda33bcf409a2c948701e7688cddc97c1eeba2ccbebe48accf27e53af089522c2657ab916573795e15483f33a1d42e27f05d2c61bc712a87393c8fa84ff7f07cfef8894868b26b3a84261bc28a6e3a49aae7d87cae168307aa55e5175095da5aedf39d4cfbf229a92a5541452ffea5b528af3487534f10fd5c42a1321cfc757fa6e49d6b71ac4a7792e8402e77ca36d196cef4d6f9fdc87ef20a247ea6f043d486cea1e13a0e1e9bcfe5704cef6f8a9110fd59d2795e05ce26ba0e527bd6f6e8846f236459d79f563123c385f3611e8d6f4ca68314f1abd275702fd85bcbd4a175b95e83a470a33f3ee2bccae5dda34da4fe42bc9a27dfa6039efcaf99c14f637de5f52b9d6b77f119f51ae8749907a0eb22155f529acea3554385d454e3753b92391534bbfaa843ea3b8a7e209c086f0fe8ceab2211d491bcc43a9634541f9278afbe793f07c83710f5a3452474472eec19de9a22359d63f3f89684e452c1b7d9d17baea521caaec141e9a033f95dff5e41)
(br 115
(br 157
(pk 7 23 0x30c04ae377c3454f9c6b5be7bceb04ffe53d7dceb5aec8332de7164584c3f8ec1a9f95dbe1a1ce2c64738bf103ee7736f456069931f998e0e45e4a5a9f2ad1a2a9551a967b45d8ff1928aba1)
(br 114
(pk 8 21 0x1b9e229a5bd6c4f0a112a84e06c981bbec132c67c4d0e8327c26ff09f2c9febd35a37f96f1986c194a692dcccf22ea1193324d0ea2439104deb2ee83b24fc7f08bbbf042ad6cbbaddda9f3646e7343908e55bdbd64b09d070b13ee2b708ffdacf4a4429a293c55668feb75ca3296c5bff530854e1c87ed1ca1eec6b10ee73c05b9b59f5da4b46560913462320e4d9cb72694b3d6e06a0d827a0adf3472643f6f98a477acd267f71736514090ee23bdecc39add3ea0daf89b869f1faccaf717c64d41846cb31a6a90d0356e6757beb77b4058acfedea7cb7be7170d37e6b5f33bbb4c0dbb087525f7e2f4d96d5e9fd44094a7d35afe083fb7829b2ed0691ad)
(pk 9 39 0x8c073d3e9a2f67420fd91995f5bbddccc1faff3ec41df0f786ab99d0ef864b3050e83106132b59d3daede6c350f5cf7b582ba3464bd4cf63d73a7d9e4b1a89dd361af8a1ce74f9aea72ec4f76aea571704e417ac91eb420fd30d3df167b9ceb43a3434a14f87dda8d1177ad4e9a42ffc6324aec82c330d4b982f57722b9438c2746bfc08aca6c38a13b84d6b07bdc4cf3de7213573cb0d645c7be99b2554b62b398af8687508d506438879f67bfcb2a1083ee20cadf11060445d6bc6c3fb75c26a94c976cbee710a356f04c961a02fbd4dfeb5bf820c4f0e5db9083c786a70aee78bbb441e084b575399f5a1a39f8ad76e0264ee2df0e4f9071a6ad6eb9fcaefff31c95d3280371870ca6d09294ca5f54ee5ddee09bcd6b06efd7914bb22b89fc3b95d4cefc604c948aaa8e386699885e677a58e47b48ec360cc61a4bb731cd31a1d37b4f7ce8e2c3736fc9841118354cb6324b0eedf3ded6099122856bbd5ea655a93d9641673675921f83445764175d1420bf95d6b26c992c0d41867aba91fb24b69a0ddf2bc1a13c70705)))
(br 110
(pk 9 27 0x35e71f170ee5701ccbad512ac86cae0a237d01c6eff43a29c5d7779a5f547040a5198c26b59ef267233ca4b65943a6dc99689a0ead64b4c58c6a4b2b59969338b9bef9921e7f11605c3cef37b8ba6a266338bc59c4ef1ac3d45f5146b4cfa5423cd6a47227170dead29ea77fd1923e77c3806dcea28cef4b51534871af19e7061ad7757a645323ee3fc86877d5bc5b91edae15b4cebc5d48de8a2296977050bd5ac3cb5382597bef9d70eedd35c458d4ee898c9c407793d8f4c7ef070a644d74da1f1904f76341c168b0986f20fa64dcc291fe6f19d3d58d5a35f8b9e55cf7c183ebb837ad6cf53889d48ba9df4a19e4d2ad3d8d65dc7c86e2ee22901c1a6e75637319263d21be6047ae97790e5ac8e0893b1b8b875bdfaa88de687f255904f20cc070ee1af047af357a0ef8c160aa0b717f2a1209824659253dcf7c908c8279eaa107c1c28e4c0a69609149826fa0d8b08de2fe545ee0f7da851d87c8b47644b2e4384881757fbb)
(br 114
(pk 0 0 0x0)
(br 84
(pk 7 26 0x87305347de44527d2ce8841e4b7176185f86c125877f29689dd5ebe2f708e9ea33aaf61dcb98af1f8a569c88fd8af0ee22c6e70721d0607e8453f6e2e9a2f20a344f0fab8263bc1faf0d325901)
(pk 9 32 0x1a434f5eb78b83dee9307dfc96069a6b6bcfa1335ff3026e4df0b4506f38b83c447a9b8326a328dfe47aa2bb1091279ecf2e2ff40bf8a1d4f53bc1137e318f4d08f235e934bfdf786f8a5a750a45873cd0a0c3d4b183f5c5cc614933e95dfd0295a0cb675ff19c3c41cd3755ac663559771351c3af1a48b5cfb57bb46f4d82c96220aea37df26507d0efb2be975054daf4bb1bfdc37b25827b7be74a10569380ce2ff6c6f890fb6a43ba5be4556bddcb1ad3657c52bfae792f2d95d34822830e1167536a568f75c817d797768c768f9d6e8b923c65509ec15366be934bde769d70e3d9110416066eb81777abc6ece9ed4220a9319ebde0e20d15ee43f984e2b31e195c14aa9fcb67957f17037fc0ddf2954cebc3bc9fc41d7bfcd70538bfb9ee77c531abc3748ae1585eec962adbe1e439fda379649e39d21ca79d7231ccaf2af25e5edc46cf3c5e958db6399abb1bc4426646ebaabcb787104130e6af7b92d4d763eeba36f3299bd276774835a1c4edd7935d76f71136c82179bd438c1be856c5bc387e6ce1fb326957b6d26430105bcdfccf8d34cde7)))))))
(br 139
(br 114
(br 140
(pk 9 32 0xccf1155d9239d616cf15153b6d195ffd48a34efc9fed09cd19a3a73ac46fbd6ddb5a67513aa593b8d3ac7b6cfbd5731d4eb1ae76a17937764a75e5f8841e3ad6fd237493bb70c56df68e30c648dfd55d951fa82ccec6aa64c656a96f235b8b6eb33e36b49f15af15b3e56d347b9d47fbbe276024ee68d4a7aa317dce9e70c031f5a0176d7a8784d1996372b48c07312fcf79d656fd57884275ba35ff826f91adf47cee4c6593f5a25f5173d379299f93f6f2cdcf4726b46027bd76ed51c2c9d9e8fb1ffe230880746252ca8e3f09ceb119b27bdfe51fed765fad9478d13b4bee770aed6f05d1aa38871e5fe78df2f7d11b7a711160a2bcbe2542faf20897c0bbab1a294dd7ed9e4edc2b555980d8d5768f4302ee1f23a9112a69d6df7d5d9fd68cb5f8bf56ff8dffac1ce9bf6e19d1f5a658f54e2f0833b37f6c86c6713aab496b62956e7b9c9dd7bfcadf2b7a38419337d9dc33ee90467b674a5f78ab853e93277dafa4edf7aa5321d793b713a9128eafd35adb62565796fcc13)
(br 145
(br 154
(pk 8 26 0x1f74cca59e1a83977558abad5c36672ed0d8abdb0d33eafac6ad0d73a0fe5f3a9bbf94239de758041549216cfeebb1b9dc2071d7921a5344273a87a3c5b29c2f67078076d6f2fe98b7e5f16def35407c8bfe72b6cc0314ea3dfb6147dd9fd094f71e2db9d1e674acaef8c90177e1eea93b7b1eca341c7242386a907f4f973af5cea3ba3ffc1782bd55db6dcef392370d7dd79d47277bcbe3709ca68b6df55aebacdcef2af7339d4ecf518d)
(pk 9 33 0xf1ce9cc2d9e82100aad6c3da75ba3675beca60bc23bf061e958ce6f3b33dfea49da19fe7fadadf48af92399dec05b547e75a6cafae4924534d2ca6cf1ba6c962f2dc23a9ddd257601cf2bed1949bbadeb86de417750fe569638f08dd9c2b0ad569b02f4cebb73546aa5ade99775aab0d266ccd414db84eb65dafb9ecc9dadc96f27f54614d5156e25430d6ffda33ac67d55bd492e7719f8688681ae78d096a7512acbf16f555e8cafbd66b7a35afb3b841454a2ef2f9d637df72fa6900b496c962de8cd1d10355f4e1e3a6614676901e77797fa854144e6abad86931bea2b768d920ac35d9779d9d677bb47a29dbe56a25277eb37962a1733481715f5fa7d0042a982c5337be19cb6d182815380ed57bf29c770ae489d9525d780bdfe1765da3dc9e74ea8a4ef48fcff9746d685b1fc6e5615f9291f9c56f1aa5b2b1f9c5364b7dfb46527a01d7dd71e5f7f53f08042a9766153fbac5b0f5c635c8b32ab796cb2c6435dbcb06736be09fed446eeba35435edb4ec260bfcf6341d362a62527f599e9d678b9d4cfff8b55b609a0d90df5a526df34d7f99261573318f))
(br 120
(pk 8 25 0x15ece89713997d4ea2237d83cf7947fd6c2dcedc5f78aca64b8689712f3bf30b5adbcb3ef9f67d9159c681b6f1c4a81a09e76b78dc9dc68537c153b276971509c176e3396dcec93a5c99d346108f15f6237fabdbe715c3613d362e60f5be995367bf4b4dfa73b25853f99dd23ecbcfc53e4df9329b486bcd6fad2761f955d732d5a0bbc93b73277fef8937766f959fc39558694e0e49ca9762a977fedb0a76aed1b5e05b790475c2b7f0dd0d925e665f4d8fec463afa9d1899dc4ebf91fcf79d76e455994835bee7792ae57613)
(br 115
(pk 9 26 0x3fdc82b0d3fd6d3b68c169a7faecbb9af2ed4f8dc5371b77239673d0f4c42b67312959b466e1bdbdc92d821ed787bd472a2edd1c7c8d66f4891bbb098131ce65f09cd0286b46ceebedf061adb9714fb04836f9976b0a45e561ac3453f9cd3b530fcc66857af80a0cb7dac9677b7d9d052db46ff1387e6f9cc46792215ceefa112b3a8de7c0b4e01c1156a724ec3235099df506034aebd6ebb0237360c96675d95be8e64404621ab79d8b635296f55ec16fbca6ff8561cfef1acab3740a32baadeb6ff6bef2b7a67dbc8453b9f1a956bbf8d693ed1a4e3339d9a66131ce192d82ea0b3df328ba849d6c0bed8d15ce539581aad9f5594d9664704e442fff6bef2739bd2bbb208e72089586bb457dbb4f662b32b669ce1ade80d5b7f02731755b22b58b7e616cbc73adcd29419d582a1769ece6529db1a98d5667f11015bd9d10636b78f)
(br 112
(pk 5 17 0x5465f9a5b27782ce613297d80add459ef37f92c4597)
(pk 9 32 0x8d59a984e7f3fe68945efb0aede39023732d6eaf3eb85062352e5bd239f31ee4c2b098979d0fa46020abbad2ca883db66fbd817fd6e671cc65f3d4486356beb5bb437b3530d4296413a8cd9dbae73acd4ea21a21dbc2d9e99c44a21a0bb9dd776a36048d9f0053b2aadf6e5bd1a9fd22dc341519b7ce62262b552b7268ce235699b6ca545d725f0048a8b9956df49c6aeca88dde493a5f0a7dcba9d36b40ab9e44e31a2375a0537ed7393b721ef3eec05ad46e90b5b1017b699b6df60d85b2b72e9a46ecbe83c42a2a76db4897fb4ad8d73ad6bb57c23670f4f24375a2acdd6b739c99e7fa8398ae76c5d707b6cbba0e3d86c98f20d50857d7727121a6aeca2c5be130739e7a055cfea1aa69f7d73bb41e435bb6d26d2dff315af78229d69cc5d8ad3edb0d73be7b9c750d020693f9f6e0696ed60694b3b061e99d76019dd11275aeb3b56bd23c82e7ef847e61189de7a36b7b139b06a76083cb2a2e7339d6d31a13b035a3546fd96eadfa7569014fd0856cf2dd7e59eb9f61341822b60bbebb4d7c4e83845b6ed6490a09e991a3d41ca4553773bc81f760d5bdbe413f))))))
(br 120
(br 146
(pk 9 40 0x1a30417f28f08d5471a6366dc8ffd702ed701adeb7278c886f710cffa486ca747190cdbc4df6904d3ff5a7d394b26e4ca6727fa51fee146915bdac208e7dd5a59c987f29c8e93acef105ae7de1548ff9ee96b5851eed7052bee8b9239d6237383c428ab59dedd1acdced3258cf6f8d34575c5e8d6d8cb98d1852ae66b8a31bb25f772c92cbf29cb5eb392996ca83c42db012df748a4a630349c4f466659ef546d7dbd49c041e216df0a941573395288668b6154f5332c06146b1fd2e316e92f361ffddb6a57683c42778d6d7ce64bb1979366b9eee605a74f5bd8d60fb312e35fdce17bb6dfe4bbeb9956447f530792e22158d617486b2b42c68433939d3cbd14a99af2632f5c82cb2a56345711c6d615714d749ad6691ae6d9c0382ae9a3446a29ae4c903b7456fbf60cf70b0aba6d79b49c35dbb4c080591d2d0a929477b9c90d2d5b0940c0392df76e894d725f05ddafe76919adc1c7212957316736e227bd90676348ab0635945d5e94bfc41ad35cd326319baf)
(br 154
(pk 9 28 0x3d62cd6947f2e775fec4afbb8f6faee5b9dd70f9fbdd072963325ceb80acc065779004feb4b6fb0fe6c3ff9e138699c3f4fb65873dba32b4a8047e7fff1eff6e78d1fd1aa62af2fb8c6488a62b47af5d9ceea2320af2db5370bae88efa295595d5e2a1eaec0c036c996217695ca4a8d78cb9ce7251a3732d0f6e465b6e70923b82c2aebd6c1395c6eeb84bce072ce0e00c86f67e20ee1f7c67d5787b47c86edb632daccf7e559e217ad1bfd443ba3b4b45182d91cafdd7f0cedb152bbdd560aafdf02f24343714ee4a39ebe94fda6cb7597a1edd824c50ee730ea0e02d36e4734d1adb32c7a1dc902bdf08577085aedda715982a35ae76bec9464becc9edad46acd97a733855c86c5983957ee17767c2a2fb10dad86ca287776befdcaee7752beb768e0305ba3e49ae72032b28eff7d60c4a0729d66db35df47403a5f28e1707ae434f61cd1c17a6fe0aa1d7f7b94b7ce49e713f2ecc92995a0e7b01d1ca9fe3dcd73d2a81e0b7622a781b2ee23816253882a6ca88ad1a7d294c55e13fd4c047e0d5680c177f02e2a2ae5e82a9fda8d9b3b)
(br 166
(br 122
(pk 8 23 0x3ed6d76598d673051f8e594c7e07bf82fd9c36b2b028fd6b0f6cf5f37ab59ac298884d9512c82cd7d6b0bcab8547fb2cebd4a4f21b881ed98aa0bcabec8a947e152107a4c86a393dc634e1386355c51caca5af8bf4856710e82cd29becc9ff11958aa09b38feaf4b204cce4e43151a86f66d7c730a423a787a13d795c4371014aed6d3149b1c55c5335b8431472ce157d9814ac6473f4d167f68a548cd664f7f95c46af514d84e3fa651c7425fd8fd48aebb1f8bd1d8dcd4af1595e9b1a8ddc5f47e9682d64bb1bbf86cbfe9f71f4bd08e9b6491ba4221eadb4853474cfe02ccc2aa960b88da455b73855e96cad352e0292c4ae988527fb38474544f2f2cde5abce2219a88c2cacfed4c867e0ecd69cbd)
(pk 9 39 0x17a4141329157095d36222f1ac16f4bdd35bef2574db383af5f5bdcfa54534e2f592fdd2779ad62b1f2cb845ef2ff1101532bc529430b7a75aaaa3109179cae0ba8808fa6c156b537975ebca539673ad6de95d36299a9bcbaf2d006bc5e9a523a0af4d7a4538a5aafcbd37a593cd7bae0a4f7b8bdc20bfb0429b7982dcefa417bbe9435f5dfea6692296bece25970a6990269a7a07b3512f38c9fa9acd6b2db7a15acb8443ebbc9ce3d27bcacdee0b2f0557a57151cb4b4340cdb8656ed1d1c6e0f28239ce9b6cfb95ff474159979fb0ac2b32ce73a8f920e910ad8a294710a6c2b5b52a6b9cae52874cbc856c40bb739e4c2604c3e1e4368e0f1cb6933958887a15454a77745027ddac15b9c062a1bf8191d4b456a60a0ef399cb662ed21e90f7bb7d1099cc5dba486a48e5a28651bf62be37d619df398a5d25b46e8c2b7db73896e05c297))
(br 206
(pk 7 21 0x6fbeef9e2fb6e3aab2f43aab118cd3deec6b988d6fb11f6bdbe8fd669a0a312a233622f35fb4597daf69732bcf72f76a6b2cfa31a397efe25dbeaf28ff724a39ee4b88fb5f4b62acbd37c7712f6e4bebbf320e7bf1efd4b24fe9b60cd73d8d64b3d10c36b41e213bd6b)
(br 152
(pk 3 4 0x17a5dfc869315)
(br 151
(pk 2 1 0x3eb985)
(br 167
(pk 6 16 0x1bbf6f09ed31099caee676ac83d2abdf463fbdbe87a2ac69f42f05627b33a4e542c8f6b42e2cdcf2f4132acef)
(pk 9 28 0x3eadf7eb47a934d3264cc436ba652b57e2475b8a30661ed1c964dfd2ba9b0652af29f98f43d0267fb0bcfc59710bf192e452a9e5ffbca6534f3de4bb7a6a5313cbd5c4fd2b30fc2f4f8d1168e0aa6fab60bc2cdad0a53da4ceb3932afdc2f7d81cf71ef5ed19efdf7efb5aa7701da47af67b9762351ca4073d92fa11c1725c75de59b4bebecce053f2fc970769815aeed0fdf54fdc861ea93d967261bf199c491c5ed19521bb5f7e533d0f7e95cfb5e17a94aeed6bac80ee61f80a4e1f6043dcbd690c1e216d95d3615a54afa27f98031454e2af493c64379a940b362f9a0995a9ad7e34af7b3ddde054bb10cbbdcf7a64b3d9ae7a591cf246bad6f9eeae5bbb7cc1dfbc35fb4cb435283a624f9b1db5bf453f72c9ef1ad5e9b24338bef145d6ff0afb07885befa5779b6d4b470559aef306a38bd3631a21dc06fbce68ca31ed5294fe936fae8ba11d4a4b798aab38dafe115f470592d07515db477d9ef4dd92bd7e83b4d687af67bab9ee8615bbc3655f25909ee3f0f385ba9395683826779473ff30f43ac8e1f6b7dcbf7de3f3ada4ef1083cab05c14c5ae76a6b394d2e01937f))))))))
(br 102
(br 158
(br 180
(pk 8 27 0x1f4fc57a04fcae83949c56b63433653ecf3dbec17c7c68f616518f19aa1156ad297d9ed9e37ea5adc8bb17c53894901becae21cb5421dc2f7dca13dc7d6e4be5b53af26ced9d0055d9e09a85d41e2b035f71efe5296f5b0e5f3b25a35b8ad3e971d56b3f0684e7b396755e76fb92e7f23c0c2816c639a2d783357a8f22aefaa696fa137f3c4bfd95e4bcf95efb25df2d3e9367a3d429a78b7c4ccaf11b90dcf2afdd4d5f8ea1a51fb4fbddfcdf7de744b9fd4c299)
(pk 8 32 0x977d3384fc6530375d76df2b96cf7a335aaa34421749c8cd2e25fed3e57edfd67445afea0a7f4d32294cb89d4173ceb9fd3edf50829c4346332733e5d7b3aea798add6f5f7bed3ea12194d3d9e0cd7869b25bdd865fce29a5b46f38167616e66bd1a130336fd7179fdd63c035ca0f6ec97dea105a76eace96b7f367dc39730cf936e67a90a32dc1af65afeb7f5f32545c5308e393259d492d672199155a07a779e0a565aca4074ece467faf31cd089cad17a67990b7b5ef949cbe9e5f3239dd5da84070c84cab7781f838d71886dd71149f4ca8474038f176e7dc7db75082bb40cde6a17d3eb99c4138380e19dd068d90e835bf1e559772f1ee8f509cddf5057b7278a35101ee8d4afa287507056ff93f))
(br 146
(pk 8 31 0x525b946b6ccecf8cabb28f11c6eb775c9718fb817b4c97b26becbf0ee7b5b82cec7bb9e7018734701a6bae4b8f1465629d8238d4dcbd157fe4ef7548f16fb4605a3c1c4dd1ebca3907cbdc63474a57cd97ebb6b84db164c650c4cfb86402334764c470626547df7881477efffd6829a8ebff705aec1714677acc0700997a9e0a4b7b4db47271e0afb92fd413bd88e774460f35c0683b1a3c733b49bf867f7768770068edf05d888cbf1481bae72db4f92ee753fa2acaf3175cfe0a02234d347ff5a247f773aec72ce4ba3fa808dfccade11851cb7add772fa03630c92ed718a90cc1cadea198d2226e3497c1edf35ca507579962f6301bfd6f6b)
(br 122
(pk 9 27 0x32f42ccf04d6bb77d504a606dda27818d68a8d15ac428ad313f1cc51782e3580cd79b02ce7ec2f7b884a4133dc2d4ccecbd25cb629b551f52fbd5ac155c571ef9e7e6a399f7e7bd6be80e0cc97cab259ae03015cd8979ee6eecb7de62b401b4ff7338267e628a0cc070742db8360e5682817b5efd43f7b1cad67f9e88ea0be9aedf310688bcd5aeaed2de9a34ea14f64b86feefbc907ee68d3154cd4eeea0b4dbecf65203e329497057f9ecce0996d6b1ce5eb1a7d141d9b5e25dee7b068741333bf87dd7bf8d47f572adaf82cadc901c572bef6cf3dc74ad756bedf35c6b2acae1d83b182f7be49f8563f67325c9eecf1f99c16fb41cf6e20fe6d11ddafa75885b67b316f5f6575349e5e867c90e98b7a7b7da3526faaf7326d266dd7c586fb2ba9a23abc16eaa43f8b47)
(br 204
(pk 4 9 0x17d1ca31b86ef2afbe5bcc3723765cebb)
(br 190
(pk 8 25 0xc98baf5ecbd2be5780a5fe95e97c1ffbcfb4110c2d6b2fc147bbb5b865e9163da2fde20f165ea1946a1515d9de7e3d90c1fbd8a3535d92382d1997761a95bf9eaf7692e3bc1faf2fcf175dbe4b053207c962492182e5fabd44afb1c903aaf38b7c14cbfc1db7338ef372ac6743311c55f520cf9ecbd46a998b7de3472b446247c975dba7b29546098c684ce73f45fa81fdd930c5da028a1f85534b5f6e56e5dbbc0601a396f261dc2f4655a1df72b4c4cef73daeca424e3)
(br 182
(pk 8 34 0x16b2bd761185f19ed5adf51db46c43f0219a65ac28c55de1b0865762299cb40dcfcafe7434fad64bb2f6dcafa383f76ad673dba195c6397abb618cbd80ad0e292df1535d808ecbd61a6d4710d5d2d6272cf34472d76e3a2d673a1a8e9b63f618fdbe2e7499bf9261f03f5e64a797a023f07d0877bdb7d76d195d2d5bc053ea157acbd51c65f616219dabf51c156f1901a086402292fbed28ba23828ca843af64b5ad4947eb5e75885a328b8333d9deb5bb5267899dd446e0d0bd3f8a57e4b011cab2be3b49982dd4afa823f35726bb1b24c9ad)
(pk 9 29 0x4634cdae233ca97d7f9eeb4028ca6a31e733baebb5ac16bff108acab499180adcfd3e1f0e82815fd5e099189e428360b8ffaf2be1f066eb44ff3f1ef065ba9327ae753f997c6a6e11dd87e3a09d2cc87f7b57768ff0ddc919cfb71095657d1a0a7f57bd8681909a954d6bb70cfa1109f8694b382127bae67323706b064b063cecbb463f1692644ebb53948740487f43168d9246c18f7195d51a525f874152e2b9496b7d63be1ed5caf099da560359d56933504325b99dff24537b0f3d6af9159e867fadc2cff219f8270537157d407f241367a2036bdd60cff87d895e9bdfa391a1182edd5376bcc6753fb5e7d3f33d5e9a131b8f376bebed5e9b622ae350c7f8d43a55abded3f6e76d12bd2c67bb5f6a16219e5eb933c25cdd0a3ea35b3ccf5fba2e2be5e9f32de9da09e5e8af45ca3d5ac4061d2201dd708d2d60d5332901c04ce7b75f25778c476eb65cc8f75e0b995ba98bceba3884b719bb0cab9434e7fd11ee0d8a30feafb3864ddd43296284f1b7559147b1ddf1ba4f57a95977532c5da0efd1ba5f99227d09ca48cbbe57d2ee406c68f0d75aef)))))))
(br 96
(br 137
(pk 7 18 0x4d1c8c4cbfe8d8c4a6bb7c641a22ce15978832d24a3bcc3a93116bfa660fec4e6676c7f3f02ae6b71f894c506a439adcfc3d621d57a8464dd279b257509eb0c95fb3d66a630d6f405e3626795a0c45eca381b6ebb7128e86cbd)
(br 94
(pk 5 15 0x6fefa9313f4984141adc86af675d7708ae97027f19)
(pk 9 36 0x6251f3a2b58884ce7b53b9d1a95197395c88e70675c5494e79a05117137a227a18e750c627e11c6db05465238a325d6e37589fa91c4fe4b82ebb01996251790d8ca56e573ae76d66752c6233a3275b6d8916b99dc100589fd92db25c1c6e41841c6f9dad114d8aff5057f3b5a5fc53387f9245b59c9148797a21a5f7ca3f9987263f8e8723732c6a5a2ea753df33c544725dac16748310dcc644a7f5d90443104421d6092d6e529b5ace526c9af0bd6614f51df977209f92ee146814538d2482677ddceb082a4a4c6af30eec933dc9fb1841eba9a368e148eb64d3b180cfc7246222edfe41146db1d534fa692e5614926ba3b7adfe22232ee9ccedb20a89fab947183a39588b6d4454c82f539cd1fe211d9c88d4a412942d2667799fb25b6a23517928d18eab5e6524e59e8ecb228cd73d89420e3df1476d97b26bc960f6e68efe7d190eec93d83f4f192a677c5063de2b5ae717d09c7a57499ddcfe08357af6ff2dc6aaf59afba376f8f6ad146faf59efdbe1395fc9799f92ef8abd88c635d767e22233f906416da89892c41d7c1d863f91a5eebaed349738a18066729695c3ba0e7edf2be43419a37fb70d)))
(br 180
(br 84
(br 163
(pk 6 19 0xc6219fa6a0d36f3179de278558d4f9f7bd2352e8f00850042d1c3c5e71dcb67df6a3b2f486a5454db7acf0525f6cf77b07fef8c05cf3adf795d061fcd9d9e609d7883a1)
(br 158
(pk 8 24 0x2bb7a0166959da985535a32d90c26a113424e31fc782ee17649e2b5adc11c7e300a1b04fca7439e5ba76a6a105afea9dbe22b5305a3ddaa121b1a34eb7d15dd23c1aaf04df542576f5155eb74949de18b76d9f90c056f61a9abcaff61f99e1a8f6ef393e27d6ad6a153054de119eae972696b00e478d5ef552fc041419a85ee63577d92e5e2ecfc77715dd12bed3e3757a659d)
(pk 9 38 0x393f01a355ebe2f70f6f722bb5ba1b1a6a8ef31a32f6675a4f3de7e05b73477bb89dc9b2a82db64dcd618162bcd4ade9669f37a2dd6a69b2154a4d9b5b82c4d2376bea94eb32d275b88545bd46f3326f9951ca19f61e05033ef18476e4fd9988c3d225172b7a91d8183d8df10fd1ae772183c4a0327b0e6a3285b9adbf3cf23784569521a94068d05b6d8de69ba387a737dbd934ad0b9d9d9352e4d321fd087e3d2da853ea6322a9a4bf380fc2fbb5a31191c90f92d4e5581757d769a430fc2ae78bc655e8491ac86a3d6936f2ca2e4bb8587d4341e5a95e6a497702f08e4883c01720a9723bcf9db6c1a397b129ef8c24b043e9a32ae09e268089de76dd5b21945de61fcf1ad6e5bcfa5a3d92b7ae10a4cec1e35abd5bd2d129793b2a5dc4ec865559b7ae14fc6a8e7b8aaba85cee4226586c613067854bdceb48dd1caefa0f0dd77d4a3f9885b73b1b65fba04935bbd0f9ec869a125831e0fc3d9ff54f93e3e036353154795dc28cc8bcc9761dac1f7ecaa0e6bced149713b9ec06c63ebcc979d8f49f2a9a7df148bd4b7ffad65e8ae1353738ca856baf)))
(br 90
(pk 8 22 0x7311a5add65e9aeb6025690cd74f80a6d97b34e17ba93ddec6ead914650b6232adceeb49dcd2b40e06a90ab2f545d9e55ad7d53be59f8ca85158602d732f447f6bbea06bf8b64d0db58476c5326c115a9a55476be8acbd49d787bd3452a9ae14f93f364350b3cc9cbd7fb9c64fedbce97617b3a0d20efeeac35b7d830d9a37bdf56ed647ebe06a3f755e1e8acec3217baadbec3b9ed3bdf23c8b6e046f84c9fc3229ebe2432edfc434b63d26156bebb9d91f6b25a7f0d9a1e847f62a679543d1f5ad3e4ef3a9aa47b1ec35beea3209a77b683)
(pk 9 33 0x2bf9ee7e6c8152b248ddba45236bedeb85f43e2f1ffec54d7d1e039a4ef7c972bb9d86833dc41bd9ae9b09841cec66bc372bef58d6436e97761b7c831ebec977204c3e0cdeea139527bff8d97db75ee52447f11374c90c06c9399ae2ddec9dfbb05927e4b95dbe35a3d0761bbc7ff3147d19ee2a9cc060b88d6dfe22af0f92e9f27d5e0aa3bfd6f1adbe8f0f953ed5c64554e64f8bc867f0ba4d82a122bbc643e7e20e543d8a0ac165eabc3ecf35c5e7f4795c646b50cd028fd4ea6c3e4ba68abdd82325750a9ad13c728f3f25dfecbd79abed64d3f94906228166befad5bc0ca6b3ace56e4d9f2b5fc7de7fad35c2732c89528e863fe7914ffce73a5c2a9a645ba10e66ffb6c11cbd7fdaf3a39e0e9dbdcafabca2edf3dfa8ec947a6d8657291acd73d90cef0d)))
(br 106
(pk 4 11 0x8351d14d764bec86a1bb5adfeb7)
(br 140
(pk 7 34 0x5b0754496039d8abe2c957a1253ee31a7b0f8e668dce602392f50bab9d4c53eb5a2b6fb6c6514192337b9e5adda6aafbf01df55ebfd82df2773e7e8f2ec743eafc6569116f8ed60bbc9e744684f7571b9cd487e4a0fd1efb25d543f586ddcb498a325d48f454169b3917a768a4107e8f7b8479d14c1c164f929effe1f082456bc625b94504c5e4ba18adc9c3)
(br 146
(pk 6 25 0x2b44edcd47084063d9ec17575c4b47468a646658651dc4a734f7a11069321dda7c018fe752291071f920aefbddaeff233220ca8e026b9655eff46699548890467b5e339)
(br 154
(pk 7 31 0x19e5b537d769564f3f4d7095ce68d20c543e5de098286c90586bf6af14703be9f538c2782b88e2f79b2fbc7aea5553632ff3990df17d2db6cbc4d2a57eb878a6d11c16ed7da939be8d5bd2cb84e43e4b9be54ae2f4f82928553e586c1a45153b)
(pk 9 34 0x152b41c4a8690c3f23c3ead70a69d741cc95ddbaf97707c2e1ff50cd30427e994f7bd6e17de2b1abb4ab01156f54cb3ba47a181d1fbac7886055a1dc54b37667baea653b770a7c2a64ae1a157d7dd7a90a5a3b7531fdad066b8590d7b808ad76dfa395bff8c57c311390bd3465fd82b468aa352ee6d690667919d6225d86be5adb0c2e5d9956ed28f6e4f3ed1ab2deabd48eb47a99cdf55c8de117ad78cb79f28ee5149728e3d750a3983d138bbfab38cc76eb58bbc61a4f9f93ea627ab9795e9f9a2b95f8dbfe639b90758a341b10b905ebc7a13be9ed075045e0b068fd4da355813ebdd5647babc69cc560aa75a373945a38d7228f2a7d89faf7693c866728eb76b95af73f0f73c434187f663edbf991bd4d7e3c5b0d2ac753f2ac832cee8e76b0f48aed171855ce494727d6b0be9a699dd54721e33ec288a4cfb72cf6192e8f20d17e33b0c96b164fc3f8f276861f25dd737f9d8627fd9a357051d7c6c37d8d4c89de30d2fd4a85473925))))))))))
(br 140
(br 146
(br 124
(pk 7 25 0xcb95af0dfe1ac556df62dc59105b1a3191ad2990486b725c20bdd5a6bba9c86a869fc35562bef3238082dc2ae596db6e751d9e8d4f9c49f8b115cfbbd6c4ada6609ae10b15b9d6b5e3874982eee75232fb1172dad61688e3058d52d7aa97ead3df8dc20b99cc783745535690d16c335dd56b87af)
(br 112
(pk 7 34 0xdf14df4bc03f6c64b439491b9ddcbf01b754a290c059a32ffedf42496086eaf8841ea4f7e8add01c47498cc62f2df3b74069b11a6a28c83d4d0e43529059213d475220fb96b0599c1ebb5bd6ea73ac6a5257edb32d8d1a696dfd1905c5fd1c198a33db4726222af554650b55a7383915f496abea3896a49bb1db975)
(br 177
(pk 0 0 0x0)
(br 115
(pk 8 30 0x37c68dcd92fa5dcaf5ee292816b6c4a4410f5efb9885ce8a61cd1195603aed1332d0764d6877764bf76885ce9f02173df16978dc6a01208df318717977f243a588716e0c58f8f91aa6a6c79292c70cf620b90944441f702ca952a3b4b46bbe8d08b173b0c0807e225397ba280e9f19fb26ea9354cad1175b4df675beb130e1cdfa3a34fb6a9918908d720bddd4f77208336df2db0cd56b9d86f88a9e9a45cbf3ac96e716fb15f8d190eed547603a0e209ae72f793)
(br 88
(pk 7 29 0xc4077df8ad6e7dfbcb292c1bdd2dd52b41fa56b6f84138a5ca6bb8e35ef2e73549773adc5e72df38bccf8d79dadd1dbe2039492eef77946dbadf57a5a717dd36973acc970235f0d6f67842c939abc415bd4a0f6792ef7324d8a3993161b8d)
(pk 9 31 0x528f78e77defa5834477d10526697b80d491662b35281276b24ed0c65c5750b2dd4b40b5461251b38a94d963678d9e7d251ebe1c6b0b78096ccb62af878a1bfe61edc733e21d3e8652dd25abd4406c9e1384bc0334729e05b48fba4acc92275eca293c5eedad1475bd92028a73e45e032783d3482397badd47d50d5f76fb0547d32637ce483c9b3f4b7550b4e6eadd10445e4c86675a376234ef8b58cdf2f765ce0b68e31213ea1d8dc29f39f69a64c73c12b56b6941d837394932d45d92583d471093f24fb5e7d20c58fa1651c9eb592c86a52ee8ec073de9608826b9c80dd4e2f74f8ca2b1fd82dd69966e7bfdf01d2fbdc2cf25beabce63e917dac4424b8ca952d7d9ae032f384b6324416d3a0938c01fdf5386d627c9e32a64c2dc5baac9f6c9f717735c45267b3586ead39ea8fbf8b55c90c419dd31827516bdce547399ed5e6c8f3150cb7fc46b7dd31477d76a5ac592af7b9ef2dad62ab849ee24d324d5af3c4d72c9678d4e2ea733dabc6b21cec1e93129cf1a8bc3))))))
(br 154
(br 186
(pk 6 21 0x14d4fdc7a7b2da7d5a576583d351a4b8ddba2a12a9a690d422f8b3d6e6634579dd98f54f7ff39)
(br 120
(pk 7 22 0xc6079f8f47c0a765b07d3ca2023764be2f3da2996c3fbe03d1c3dc54ee94236622a1817c63764a953ecb22a77764b916346c9913b6f9fb9c0bc69b9a22a6ef9a3222539c594ede1564cf3fef35339294b5f78ab34bf51df52752a356632bb73b7473f61f45237c95)
(br 82
(pk 7 27 0x44a5f4552fde6777149eb050f4d275da84738f292938b1d54e306edf8b7929238fd97e194352ec227adf2fd495d3ef29da9dc6ebb8fb82c197e3d1b9d6937fa1c7723cf2463b23d8c7a35154bb9c50e11915dc1c3d6b84446bb4983df60fc792e374fa3dddeaa5f8bd3bf729c539)
(pk 9 32 0x50e4bec027e839121f741e3abde1d35822f599d66478f7943976233238707a7c47dc8f1fcd0bd1f19422124038763f24533f593a8a7f3ee22e038b383f121d1a164d117467fe7ac5eaea4a3a84a1cf2eea54663d2ba7cb20b5b23dcecf1ebc8656535660b4fa2a6cac56c7fde3294dc59097fd63f22e67d95dae634d468ccb40143a9058a323c6454bd146e6a7db913718fbf3f224b9f64787f192f92659ee3f870bb9f9f66efbf47abef808e1de7ee5f8334980e6bb7c3f22c917acc1e9a5081398dd3e4ba97da6cc6ae2a8a4a08ecbf24d70bdcce4bb9108d9fa35345ea63302c9536fb3ecac1e8a6cbe235a4dc53b16d4727dbd875bdc2112de7846880e592761edb79a4c16fee76147f596c29a3accec0742397857ca288a1696c382700a4921e8af897743bcc45f7c7522e34c10df522df799641ffe4593992fbc6452c83cfa46ec2a531c56c4b3b08ac8043c9de7bb5c2f29346cd3c9e4fc4a2f2ca6977f78204e8723421475bf9cbcb6a99a9dc2f50e318a668a64ccbd1b3e3153288d31be7583978664563a742f350bf04f611630399f664501d77319e71494e7fb8f8b))))
(br 122
(br 166
(pk 8 23 0xbd5d1b1f8ae93bef4a4cfb2ab5a7c3f3109d260f1c11e9cb46b9a153eccfc44da612566b5b85369f1ac86f88768205bed0e5724d35c4864d9b347471ad2c558ca7c969a525641f8cb12d84e0f0cd32c86668e2aa82f2a9f1ac7a1383ffdc2449f4d8d60f1fb84530ff5807d3111557671c928e653e8d3cb17664aac936fb9382f715325c6b9a53432cebda7544b4765b6a8bebdc41e9388a68ae939f6f8f592c3598d60238fda43a6a8f)
(br 182
(pk 6 15 0x29becc6c45334d793147c6fb0f2b83a9ac69b7d4f98e9075da2a62f6530edac636ab3bc1cd59389f9251d7665d788769b5a991)
(br 120
(pk 6 23 0x3a30dcf8c8c77d26e611fb7c5ba3d01d697e0497362b73ee4e98450cfb2726d29962ddd94ed6190f692b68ef328e2d63)
(pk 9 45 0x313b5beccd44635eae5ade9b0cbcf6dd6d96df795a4a8d9da22b2034d8239ba4a74a3590c639eec86254472637e697e35b751b52b3c7eeca4c663c3f2118b6feb99963996eeced157654a2149fd808bfceb528cb17d43bef733eacbb35a3d35d2c9b2723dbefa1e0b7cc9311b58d41694e30b7526473d877476524bbb25a311154fb84669aed364d8f57ab4c9c6871d096e6ad0b456b1224d6b8d4cb618d632b371074b23d7d35d0e8d5681e7e5dccb648cbcd27478e69637498afad2aad18d586937db4efd1c3e992fd0e2b5ef32ac962208b992d4b853e39aee592182df63f498dd5c188b69965d92ee210fe8e56fdbe9cc23066546eb59471f88bedd9388842ffa112a9383c0ba8888b4a38aa4e6ebb6182b13caa2c9553a5ba6fbdd90b41687885f17f8268d619c66844c41e559475b3d0df3f64b06838f5b637ad37d2df79ef1935b9e1bef463f6022107cfc58258f54a0e53b97109671a4e370dc3d6b2aa71155db6fcc5dd5c0f2b455d93decf51de63987a4eb34392d86718b29dad766bbed7f5))))
(br 120
(pk 5 21 0x70bdbdd66525a47089e3ef6396dec557abb5125a6b901d072964bfdbac62a9b)
(br 178
(pk 9 29 0x1eca5fefaa38a4ad5ac8f9233df37cd6796fa3e8201765f1b168c6e1e459a9eb3be93b9de4b5a189eb60b61cb5fda34a76f3873d864786f0e04f5af14f91f3427d6e1aec871fb2c9a2d2a1547d088fb5a9f64399ac2a87311f89d42ec8965adcc5a43ff2d6877390d4d42cf09db6d18ad3e8d2137c7b509a992a5f621eb76c4b8f12f0577f4b5a3cb5910f05b8bbee1296db1b0d4256fdbfd760f1ed1e2c5316a5cf2148b63df48fb59b24d73beb3dc2b3078df09fdb1e5bad6790dd910beb9c1f4c138a996312eedd8f168168dd925de9d0849386822de1845da2b3e0083f7e8f1601ea46e294b2eefad1b25275dad62b16324ba3fecbc520222d0cb657191507e461c8ce2a8e4b229b9f467eeb42a22570fb1bec6e2d00685f7860b52ee2458a87c52e222d8b0cb69b9a57098179964352df5349d1e7ec308d77258dd142945c7d6befd6b6df9861b2ffc1ea64b04de6b5aeebdee117bb9)
(pk 8 36 0x5091a7b97a697eb592d3e0396b873dc2387cfaf219356ffe2b84dc8e68efb1c910441f920392d6b2ade616a6c795fbe6bb052614aa4abc1943a4f745b43cf374eaa64dda35cbeee3937608a1aff21bb1edf2be71cf0f0199e4301a37ec0f47d1c72dd7ad141985a32c950abcbd3e399a285cd7ac74822c783dc203bec3e22714762af2c5925183c50c55011f7ad66325b08e98a80ea157afb725dda58812b153a87be6b87576091c3c07111af3c2d709aedf0fa7c6f923d609641191f2f665a8a69fab5072963))))))
(br 137
(br 158
(br 111
(pk 8 24 0xc47e0363d9ec5768aaf9e217c1f4b2457351281f3957cf14303cc98fc94a1f88e67d798d8657c50ea36715d9e9a7cc0b57a3528ba32a2385abb193898ea91676067169b95bddcebb7987f9e8f1901b7a318d9a435fc8f05bcf1613c4f2b0fd9cf2651f8cc6e2779c97e37233233c619d500cf2dc46a3f9d8c55ed52fdbe4fabb0de49e1a19ec62bcbf80b3ac04b33b3fa820d1ac6c7ff398c7afe029f339647e2ca7bcc595)
(br 104
(pk 8 22 0x1d573b6fdc639e739e9199e8cdc43f95f22b2a712c8946e9f0fb5f08de79568cb73b4390d42017f0571f919f6fd600b84e3eb1688ef3cf78cd766fbda2638b933c0e6ab39de7e16f9e46629dabccfc64315aec2d7db9ce237d27d8a99348a56232463f9de78b9caa9687dc21d8f354f27b2b167502e79c7aa7bb11b9a6ec1f169c464c654c7f63a9787486fb70c798c093f3b2ed5c02db8b4f)
(br 181
(pk 8 19 0x39cfe5b8cf60ccb735d239eafb2ca7c7ba103ae47e5f96405f6ae630ff900c2d1b8f5be861bcec4ed6e66bc0b748fdb6de9772bbf82d8b2769395efef5ade52c687c7e0ee30ff5f0cb8bcd17aa1bb3b6a84e7f32431c851978277f24d3e3c8f3fc4c33f1b467b5997e7f8f4ecf4753f0ffa79cf63d5785a8d79a133c038f691f3e90d3b5bb85e47ad5509ffd61f8e241b93b4668e5b1ef59f5d6d534bf866852383d37c5b1)
(pk 9 28 0x541d68cb203e54e79d7d99adee7fb38bcdd50e83a7776058cb6d86cf38e490cf3d2151686b15624ec2bf6317f37862fe2a937da1e36153f07e562c627f0c5fd1633a54adb8f3e82f4ef3c653e0394f0e27f90bd4ed7ca7f3661acef6e8f40715812a2ef7be6db3579c354bcaa1c2da5017e479bb61aba1e34f22b6fa7d2d1acc4fccfd28b03471498847afaf3230ef4f3adb63a8b4b63c9f00bcf3b49bd3bd32ab9bc865bd1a6f4c99e7e5b69478579c57e168fecd211b16f42d7d8abc9f7aa158b6da95fc47c6d9e577aa57db4a1d668b23f9c863f18cb4cf1d0755f6e678fd16b273f08ae2d0565417aa0c60ec8e1d7f057f9c7ea08efb0e89d4f3e0c8b55e3f5b86bce2b6a98a2fc8651fb6499273eb7accf15393f998d647ef96ff60bb840e8d4e254f5d79673c6f3ef7961be3ce6f8c885c2fba53050f5f65e32bcf2622a153327498fe844f872f49fc3af215cb4f70b3d6071afe7d98cb358cb01c787e1eeea7e31f))))
(br 122
(br 166
(pk 8 23 0x15e3f3577a09c3259d5011f9ab14f74b54ec5130cd0475724dbd9f1f74a3d457bbcdbd49bf8647457ba4dfca59edefc462c9245a08e3897b3d5e5437afeb3799c75417bbca58a55b219e9f6c95c0486e162169fcb6520f259107407e78cbe99f2757354ae32de9d7f6a7113eb648dc9a7d1749271151e2c0cf1631712107b165257dee67ec9fca85a17ef8d6436784ed20f9a0780b25f47f32ccdf121a6df66922f3498f42ba2b133952cb8517ba75a2b4cd1d948fd4a55349b362a863173d1a7de185ae1192788acc86d3af8ae934b592529fa82f8add4e227f4d1a9cc13c85f5e63f6257119cdf622e6c55049b2d1566a7f2a33dc5168e4d1d8f)
(pk 9 29 0x7dc67f077ecd2c45214b982c74fba473627883bb66493a975451f18caecfe51c86263f2bcdc3f2bd88b4fa45e63eb13d9bc1d31abcca2390d36f3c909e39b1d53fa5a371f8d4f41d8b0ae788aff40b51cfba32ee5254a3bfb6c746f1f8dd9c45b3db65f80ea46e4b1ba5ec63c2a178ae548a21cf1d077cdb6a721b883786f3d0ea3d9e711cd7e1bf0cf137fb2f32a43079fda668211d31a9148eb4a0eafb855ea76798d2d146ea3470bcd56325a2954f2291b2a8d59810aa9e1c8667b49f8cf8a2f6251315b9de43a5cf8a27fa3b3d4e4b37ac41eb7f312f6c15fa44d217d28112f5715b246ae11eb89aa1e39b5cb23f9aaaf14a388d328ff18d54549c5445fc7e716339b847acf17fd9aa866f042a7c6db1ba28886f5f9fe3c2acf018aa0f2913cc96cbb97e9f196447f15c917fe63f9fabda66fb80f117d8b478557f1b67e328a159a4b0fd5cfe0dc5b4701621fa8ebb07a933d0c33d1dd91ed79348f23d88b7cd3e8727f5))
(br 166
(br 114
(pk 8 24 0x97af8087a5ef20dd53d9177d1e01d194950596e8d677ece57d864f1fcaa041ee733319dfda4bb98c51fcb23dde87f8af615d7c8a2d9c52dafc79afc4e8e13c3d4b2a27f3b4abca41ea0b547f26f2f95c792d447eff79a26c30f41b3e797d9c2b7f0dc09fea2e17ef951c7c84e431ac1f34168a99e84f32dece2336701a167af215a10a8b484270accff48615fb05ea2b7b0df6549afe4f6f42770c783e4e33bc87728bb24babfdba4b2dee2a28991)
(br 115
(pk 6 20 0x14a4a3d3da6a6d9f14dc23e43735474c9e6bc364ad9e9ffb46c1af9dd294ef8edfdaf8971e3151717529)
(br 102
(pk 8 22 0x8b7534a5285aeb03f7a190b6bc479fd5e67fac3df61947b3d5c2b2a80847a90f3adee174733c570b4429f938bdf7b7a4f1bd3f87d1c3fce5ba32a3c640b91b9c03477b9f8b34fa3457cf190ff9c53477ba6caf87885cd4e1ba07790e947e70b55f929b4fbec3bcfe85ee6799327a80c500fcf50c5a589b9ca3fb95e06caea8ccf7f02adbe97d644d0e7193951a1f7a13f9d445e7ac1e7e5703f7a7f03e8e1564e0f9fdceeb8f24e49f7aa29325bc95cc8667c4b33c3d27020b69d89f78c951ab8cef719293f295fd3e350e8621e433999ca55efbc5b34af14710c5eab0b4c53c4eeaf4b7d9a34b69f7980c53ddfd3632158c93dafa2a7e4e05abea9ce3f0e83f89d8a337acf63e05eabae1691)
(pk 8 26 0x1b222039ea521b170a7dc42d2ca68d496bf8e3e6294364caaa138845e50b8a7c4347ab96de69a3feab10f6a2524afbdd3e9ac4331a8f62d253dc647d50e2a3aa251de6a0f03c0d85b14053d3e3ac58d919a8a3b4fe78e2aea122ee9aa44fe7e3e5088ba36f32ac62b6594d24c3ecf6ec5f88d54373052bf9c367142b96a4e9b1ac9e8d19d50d55d1ec92dd67b5f7538d1cd551dee31335e3fbdd1a898fe668ee7388f5f4ae93d546d27798959ec92d7dbaea2243fb16e12c09e201a707a8289d1deeaf2cc8ab7aa0d2b85a51d276a96c550b77a6f59e648bce4501d5eb2fe35464f6fe169110c2d6be67192bb9c9e739a7117f9085aaf2f74d07c8a9))))
(pk 8 28 0x50834219eb9d3e638a7a586d1333a5a02a0bb969f1f0ab7df41e55a959e1f364866a150d07a7386b8b6fcc37adaccfc0d4533fc4cf321f8c4b69a6f18c5598a5ce8adb60d8237110be2c5a02d3f2adf50ec9520d3526fc63cf3f723c3e1b9ecc4cf6ee320f8687f4288e4b37a0e295823749c6b1e8707e85bd4d154041f466deb88c8b7486b0055fd2673487b7175d075335ee8a59570e72a16b46db21b85378c1e7b059ce0b1f25a4e5b0be28c94e2b9e8395cc68e0bc6f1147c5a7d14aef71967b4fd8372a1b8b5a3508677b31a382d55b18cf92311dca3fd94739d8e910c89427e25c1c37e784665ee6bbf82ba3d7f5))))
(br 158
(pk 0 0 0x0)
(br 145
(br 146
(br 157
(br 120
(pk 8 28 0x255f9cd6f8cc14b6157328bac7921017d376264e0cbb39bb442f580c15de1b81cdd5255916faa53dd5f09c55d73bd2daf88a452b019dde33f2c6d7e98280be9072a529b0ca533c82bfbd8869d919a2df44a56e20553933de345321fbb6dd712a34eb3dc2b5c05691e956aa02ed7d4da3457de5fbb75174915d73f8ffe5c20ca71499926de626156713671a6709de374345a344a3212bc90dee7885085077f2094c04d3bd4502c82519a53b21829ac4d94fbab5afa260396c15ad020bb6ce2672f)
(br 114
(pk 6 19 0x289de8ad3be6f9ccdcdda51eb78aa35af82ee167d68e6b2899be465730a9e296cf3fd328e495ae25d852b4e63b8a48221)
(br 180
(pk 8 28 0xfb151d6fea1dea6dc2cf3bca5560ca48ef2c617b886e779ed2737a2d0a731fca4ef43b0cc39b7c58d2c536f44ec97394d13ef04ca33154045f944bf0a9b0492fe2adf3984227678dcb768551fde4acc70e3fb9f4a359e0ad7c0ae2016db9fe8ff43198210a38d33fb1b9ca7a4d1c51ff6cbfdca6533fc66523fada32a0da8867b433dcb5dbea6de5f1fc05f65ecf1fe84749797f46a12932c28069d8bd2d2be714dbca2bec15440abf6f9cdda1dfba5dc6ea99b7ce68399758c7277d2accb76a894a0db7a54ed7d8dad02a0e0214bc506e9be8ef0dccbf8164e43f38fe0b1a0ee548379e638a518bb78bebb48a54cfdb50885ce6b)
(pk 8 28 0x3ec545a2f1a5dd92257ac86938ad8649fcb1d6f2c550284b86e75315808150dba63ea1cc0c96c1b9c572d02fd8ad05b9c565b1967a47128ac50e726df758d02f8264a5a0b708ab1b9d2710cac2ab8b3c07339ec21fac55f71a05c51c3924a3b69edc67e40054fb843a316c2e758a79c2a8ad3608e7be296715532468cfc7c86ac7860525457dfb6cbd3b1f7e5d7ae738082def1e5334650a5a8c660bbb4699a47ea213acd1b23b05fc6e932d85a5580c1ce2cf514d92d7968d03c60fee91cbf6f884294774531314979ba1aa8df7f758d887140a9be8b883f528c0a9b738a691fabb545b68a05886768d1efae537533b24a37d6b8f75135df456bf05fb19fd414ab5db9c1efa677d9ac41fdc070564c79928f3dbebdcff8235c1ead75e9))))
(br 154
(pk 8 29 0x22ca68b60b7a0a7293c3bfcef7d6e816a71689a95bd35dba2505dd582730e5425a14d8399b3239ee9cecf3d7015ce0e12bd7aa031163adae7b07965b65de767c77df5fe8edbacf794da85d582fb8a1ce1c16a100cdfb9073de76fe291670f4c4a530a35a2becfe863bf7d22919bf9ed9f3b10dde45a91affe4edcc24bd6a175c069b3cb1ac0f277fe48e2a7b339de257241fa9e6bf241ceb48cfed162916b046b877fa29164f21d33fb5718d7f7dfe1dd1dabdee4379649788cd4e1cab7d21c2e28c0be4a6d668a0a8b3921ffddcb02faa2dd11ac9e0317b88a22f8b032e48e691cbf14635bd551d80e554e2db41d82f78f)
(br 155
(pk 8 23 0x2e144b67631c7c8a713ff0c545da9b7d94adc05c5ae4ee9d3ff5f60c0bbfdd633c1dbe7cb3969528513bde8ee4b7e24f277fe02e76e24b29bee1d8875aaa7f6dafcd2eadf1539c1c10ceceb392fd0f924b7193b591fc0afb509f74e1ca7a5afa952df2153f9de6bb6d9cc89d98c4d8dfe44e6d4a43efb9ceb149501af0176f93d6ea55e620205ffc1113df0ad792394e0e6f857fa2d92ed509fca51cca43ac776d9b9deff2fcff4b579934a7b11cc51e08d6b702e6bb380bd8e614a5aacf67f1ec3c29149b8bd8c14a2e71632cd6735534dc362d917a48603632fd2d51739fcbe8a7fdf1cc767de3731b9c1c73c18f08ab621579c67667d5)
(br 161
(br 172
(pk 8 24 0x3ac142aa562815cb42a1d667b6782d36c66e89bb4eb4dadccb15b335280c16d182fd9a38be4a53252f5c3dfd3bd132acbb84b4efe291fc25a71782915cc5b051dc7fa0948a4ca3588d67633dcceb618bdee018bd2d3df918c1c6b4575cf13fd34785b3757948b7f6f23de33ec8f77a60a31a7479d6e630c2be8dc2bf6254debe09debcd48ca17162be76b5d1507295bdf5f62194ff6939ec9e7f01452b21c030acbe01cd83b9fc2c6f4ab1645e790712da77f307f4ce9b1acd729a089b4f8f107a53241c17bedd779012ac6b27d28183b94859da0b7b1eecc79ed62059b479db164edfc8ed6e83bc6994d5e3d94fda3f1e9)
(pk 9 34 0xa55e91d2733b6cd1e495e1961c25a4706505b1811afa93c4a2f21e3536ec97e538f187930f10bda007ee28dd93db0693f25476bd9dfe19d684ed4d9e2eb0a33adcc7b9d60b6319f25facdb675a6dd693bc6b5b942d717a6ddac4ea29fedc2ae5c39e2c367b3305db6029b1789507648afd054fb745cce55bb2359a7ac66b735e1c5e930abbcfaeb8a5314e9eb83b9567597e03536e9de77736cf675b119057f24c6b856da2beea854155ff4a35aa2f27bb62c8ec1aed2af870509c5ea7a8d40af70141d92e2ec97e3de9a820caef123bd8953605eaa3452d5933abc435fdcf628df6b71add92fd263746894ef052a35523c535f357ddcced3b429cdd629fa64bf8451ba36e11975867b5ccfb8767937ee20fee547594652a0da9d481634edd27d993a4ddd5fd4fbfa22bacddd57f0ef6bdbb10a7c2f12be5dd86af7de4f057d769c59e7d528d15698b9d8c6559cc160ec98f))
(br 166
(pk 9 25 0x9d814ff022a38cefed8b75833bc167ed2dbd4d9f6140bfe3134fdcec3255ee9e4a93b7902fefd6a455a7632a70b93b0afed667b738abca796e2bebf05292aca492f7c2f0d725371e7552a6c4a2a32fb2cf5c4edc4531e4b75cfe67bdd4e8d51ff6cccdf2a72c717f0544c1e730f1f3beea4b57c54c3250f7f625752fd4901d83349d4fe9b63fe25eebae8747cb4325f96432f7666350a31f23f811575d1f44872925aab3bf75529a7ecdf2a5921c329ccd24ace73a3dd77da76df358fb3cbfa32baa6d1a0a68caa76c4e26934cec1eff3382edf67a6dce64ff8f8a02d9e5395df25828853671517f913a633b4ceceb148a66c55ffa8205cb48ca54559b917d544b5f8abb726f496fda38911ffe88af923ef8b72aa9c2875aad6ef71e691176f92d86377f0f79ec62c199d9c4073daccce778a808e02666466d2524072b59a262f029979389ee28d68b29d5)
(pk 8 27 0xdc378b2bea16e82f8b779bf5e47b89be059b891dcc4257cd2ab0ab68cfef2c376b077ce6374ed42bb90e3b8a5c437769953bd9a4afd29d96414dd8c0586712be9b2769e794bfb27677ec67b4693e5a38c4713fe9f6df2a2fd8e3c1dfa947c39ce06de8bc9f427f45f70a5ec0e0aa91499d4e4b2adefbe438cb467b3bcab75e3b38a84076b88edae7f34c538acdc2afd51a44e8f6d1700c5f21f6c2937250dd2f86eddc0acb769c47f29afd42c62a590eecee29d5e84746a2bea3fdc1715193bda323cfe32f73bdef7cf2372cb1abe2c37eb8ab7b8a33bd5f06e1677adcfeeb9ae7145b386eaf2938b98d7d3f54f29707))))))
(br 154
(br 112
(pk 6 28 0x39513bf6fb6c2f196c17083c1383c337b97a9d133dfa8acdf677ec19ec198de5deed48d40706b6dd71acff8cc72d193146feaa7d6fafd0705)
(br 120
(pk 9 29 0x1daf1772c177d6da2ceb398217935cce89a8fb894f2d3675be9cd161e7ba93d87c409459d13745d97ee5b6c7ea7145d63ac087996af3dd66aaff0e813adb64681b2e0b93de632570f3de0d25ffe2a73dccf5a2ca2b2c3f19886c1f273e8ab1bde252670f9efce55ea77bbcbdf0de4507923876337d7c48cd61b7f803e5fcf7af39e307c6b9bcd601038218ccf2d70f95c145417458af8ce77622bf8282e5d8114718ca93ad0714c2387ef65587e0739a2cf43d14d4eeb33e4b7c1edd80c6f229bb7ccb288743c0f5155b75fca35a64a925d87fc98a8b4697e658fcabfa5737cdf0f7d7b1138a48fb6457d6b8e5480f6d9ed8335d277de14693c55fe52e612382b113c1fd8087406a73bbdd816258a9b537fc92b9cfb83ffbada347e03977270ea2ca4e23593ce66bc1e760e4b3a5010bef30589442a72b8563f14a5603275b0b366c7c2dd7f293dc7e7b128c8fdd93dbe16f19564a2d1aa60a1a07d5e6bf083deeff6f452aefa2ac66337bbc370cb5ce6a2a77c407579c87593d7)
(br 114
(pk 7 24 0x7f3b1d637adbcb3ca4fc3f8d0ac9f5cb50acca255bf83d9bd66821be261bf3bfc1460507398e87814027f0e07a8be84ee756bc8dee22ceedde43d7834cbb9c77d33f95bf65781079d4cb3783aaf73c60589e87594ec14d41befabc1a874eccbdb095920095058961ca62dd1378eb4dc43defb91c4c934db6df9dc5)
(pk 9 30 0x19bb0cb9f8854ea63a2ccfd655ee70fc7cb3020fe99bc2acfff3061e06ab83f1a19eb9f637bae0ddf3ddff1a28590b013bf3d90e9390b2e7b05ceb3f3979a9dbac9164d5d707c2df10df16edbe7d8de2eeaea11e9d6f36e996f7191aa9beb243c8615c3438c501cd74b48a1ec13782a8293d4ee75980ca5f4cb06bae3393b65e2961c560ba6c1efaa26760ab96d7db6e7156f914bc87fb219281f5e39e1c878d53179ef1590e7e1a9bc08bfb9ee7ea43fae5dd81a43e4b776c32e63ec45dba37b2c7711a040b2ac515f578776d87e311981959722d13d82e65efab54e37c77c66dabeaf392fca74740f28cf73d5de498c3582fe02e3aca58cc05ba03877c6c9870eb5787721fbb2434fe28c0d7999c427b21ba9b83c6f838871f869ee6f31baca1cb8e34c53077383c83bfa9d8207a9f7d5fffe41aedf517f90c6b868de1fe0abd48772b82c2cd32bb9c2f96df11ab6c643b80e5ec9c6eb82a2bbd3b))))
(br 122
(br 166
(pk 8 27 0x64b6a68d113539e49dfc0b1461b49d60b0ae1c77c571078e31a053d0aad3f124e8a54938ebcbb3d14ca98eb1cb7ba6dfd8865975290d360f017de6638936ae3895d974da9829fdeb15fb15da476bc57591baa470475243aa67f49ebc7a8a6a16e282b173c2b0162f5415b3239148b827904709245a4989c31e3387835c9fbf6bf4d8633fd91597898b6e2af009f259d2d1e8d61a916c281fa62c3862a4ffe8d012337f8a57d5e9b09c863f398d68b086c8f4cfb4f1fc2a26d249df65e7db64ac25c5cccaf29bbca43c6c95c2701228042b23b881e95d3152ba34276938e490dd1d94a94962a052ba995f298369b468c52d7f69078d47fee7095d4f5f010fdddef4f78d63f3bc9e35708b74c3a0ee9452b99d5)
(br 182
(pk 9 24 0xa57623c523aa78cf6c970a0e378538af7a63aa839d68dbfabeaf24c2faf15d26d5c68f7d0bd8b6d4c1d7f24db2838fe09e4e59379ae96066af5328ba3b5d9aed53fbbc20eb393443f80ccee55be37677addb6a6758d55e9324f47487dbfea91d8eb3d4c9617b5c7f0312dd66f7cd5e1e0bdc4338d1e3f3da0e17e498fcc7b6249d329f495eef0a71abf84d3276da8a7895a4ea8afb646a9364935c9e710eb4b1c507bbb57cae83908d5a4fb07c9cd73ef6e0e3f512ac865749c5415368f8a6f3ac9ecf539480917ccef579bb2e1f6a718c6aea65ea998f4593f2edae7b0ac1c3d8a19370506636fe37c87f670e34da34143a83befcc67a5d9f976fe623f82f5bd6d99d68baec7887ae7da1be0d992bba21669bbbc5096df63c92f1d62ca595d4ea82b7f0565c54aea6712365eef0ddca7bb6f87b143a77e365c62963554cc6e7fcf176277697e2a8390cef6d8f413d305298297e83894643baa41dfebc57a98dce79e8d81997e9ad)
(br 178
(pk 8 27 0x2b63778fd669c595538a6cc7f6fa438bd668b474deaa370eec338c59566f16cc7ccdb7d8bcf96e245e32aa9e1bb151b6496be026478be105b8477d8cb6eea2fbf0125833c6f89c58673528d06f1aeb296e31ba89566463fb1b8fd5ccfd2c91fb068d36e2c45ca66f1af4e03a892f1be271694b5eaa35ddad1bebcbef8a6c568d2d9c408b23592d16f895ce2546e1a3bca5c262140b74c96db7d15a1f1a35c27b3895c43e376a345ec945fd829cc6f5b5e1beec710acae65e316854159e2b189bcf34b2ca0efb459386716b49491696633d3dbcc3c0f24e6f7f)
(pk 9 32 0x16464a66f94b54bf01c7afa8dad3242b0cab15acb571f7ed773ee4ce6e1af14cc82ac928bbebcf1894bba34868f01c7aa5aa05d5c15de354295e4e63533f1b8f64344cf33c52d5e9b736dbb442649e99c25b9ee98e4cbbb84ad37a671468fc55b2c0747b0e2c590b3aa3d12b0db60ec7c59776301cd78a05c87ad49b2e03511b9560a01dcf48eb02f3d3d654eeeedc66cd37d3866c152717776ab5bad52cbeab90c6e2592869a4d73dfb254e213ef492c74fb372cad0cc8619734d98cf457ed1cf86bc2770a3f41d1e12dcdf51ed2c71663f33ef542f57c9c598a37bb0a9bc7deabf8fb1510948dea6574b4c8bb3ef84ef4990ebc6f47e30be4e3be280aa77d10a94552749b99961bf3d13533bd6e55834f4ad69476898550ddaa3d7d17f1f5a67991794caabd273ef48eb3c42f8abb4277fa9a9c42af45949de930ae624851fbc74e896fec4c6a207719967b338debcaf80c163bf7c1d8f45168af0c8ae995dfe2bbac4253778e6963a379a5fd1e3779b2453af67b10f))))
(br 120
(pk 7 34 0x6256fe49cac7e8d53476436be4f457917fb8a7ff92ebe937ebd2981c43525101ebb672baf3df332882eb200c58b3246b3adafa2a5b91cc985a323d07f93acdd746a2dc828ab5f2ba4d4de63283b74cb0d38ab5f58c6f)
(br 182
(pk 7 24 0x8f067fb0f1460238aa63a414628aecbfce67b07b0652cba1c7a0dbb752c8de7b79908e51a3ddc195eaa0aee5bfdbe630d07be5fe4f8a73d4bf06f1bf50f476253f04afebb9337c93868e98e0e510287d880c6acba4dc20d23dfd5a37b6cafa84d72cb1a0ec9779a34b)
(br 102
(pk 8 37 0x24e17feef7c4eb5375debdd4b46b79066fbf315b7c7783fb54a9b01c620f24e8dfd8ef1d7f24ee21fdde373a2e1ece02f9bec3e319b8a33c0f537c1f77c3b97d11364d1378143f0706f47bfc3de471f58e515eb799cc150f9efb16011c477c6324ab339fb2c10dcc9c3477c984f3f75c6b3defa4582f8f97808a337e9835f6573fd680d1c5defb45b943bcc3b85a037d49996adaf)
(pk 9 28 0x18c48eddd4ec1956a5f45edf06fd1c53c8786f10f8d48b43be1e0e6eef319a9dcafbeb06a998dd76a70b41e43683a2655bd8a70b61c058344cadc1512adbe1bcbc1e0a5194ffe1bfb9656f98d6150f46f790f7d3899d7a2f5528815da9052ac6e1a1ea5a0bc86fb39d37d29c56be2ee8a452ac604fbcb98d0e1f8165c14e6a4c7b75aff19ca45a33dd83c2aaee887e050e0d68dfe2b25b3988ce86c4b7b09617732b5961ec083d7678b6cdc2de305ef14be733d4c771f75a76a8d36ee0974f7d44a43bade8d898f5ad9e89614df16114f60b02ea75a26778bc07c92914dd992148d4e2fb29f3a58a8fc143dcbc3989edfe791b8547b67df5dc58b0cea4fe2f299fd6da37ac15d72bbc8fd1d87ef61a2886b7c8662af9381ff957e78cf167587b915f1499e0ab922eb215c5055c8375f316da8271078578c8d3f82d69f66f8bc3029aed452d0d14c3e31b3145972799383cfd077c55fd58662641a665e2728b8dc9e2d25f7edd6f81d31376be2945dd1489ce646c9dc8d96cbc8dbfa59fef637589ec6e0d297ddd828dd8ae7290f8b49c7ef58a38f)))))))
(br 164
(pk 6 20 0x3bcf67efb1592e3d14603be2717bbfc7d421382d194ae88e3d057c456fb3f977aa1f86be9047d1faf1cc5ad6f3)
(br 154
(pk 8 30 0x2dd5f2d36a739a8a94ae0f3f75d16ecfe55bfdbef88ac869dbed5e0feb405b614e212fbb74e74f451f7c59201af63ec93dfca1927a513e3fd90ff37cc0be31da443c033611fb7f822bf05d920d3ce294a6c1f3b3dd5c034ffee323e10eede4bb3f5aa87c53e68a77e0b809ec29db4e6367513dc3dffa30649f1f0daf10d3b1907a6a7c3f3d5bd5eebbfdcf549d9c93c568733b6c1a1ed7bfd820b6373c584684f3fa110787f3c738f)
(br 120
(pk 5 18 0xf32ed3e6fb897befbc7e938c489a30bd6bc8504f9db462af6be813bc1eb7a943e0d)
(br 106
(pk 4 11 0x7d57bfccb35c7ead1141caeea8b)
(br 186
(pk 5 15 0xf3eb3b7f99720fc390c33f5f62ac351603635083d6b)
(br 169
(pk 8 22 0x77a761f89f3b7d520373bafa4b2b59aec16f9968ac63ac45236eadcd73c4eb7d3f2767fba91a0de97d15e771e34a5fb8464a3d12c1e9715d3bc31de75894f17bbe9f47ccb92d607bb4073b1ffd845155f41e9a9d82e972f7f893b47e31cb9e2d8816e177455517572c95adfeef7d2ca692cd760b181c1df3b319faddce1f3aff9d6fac4e49d9c9aea10fa59643406b0d8b1a2fc81bb26b4ef5b9aec4eb47692484efaff2973ad707)
(br 185
(pk 8 28 0x1ce64ae022f1cff73d3652f7508664e25dac32971485014ccedd70c777d7a43da87e81e14aa8f664b6f58aa4619ff46dd724e8a6a697d7fb0655bae8dddc791e69052af761c1a0be2efbdc0a1a87a926c89bb58cecfcfa8abb44dee9b508f427765daeb8fc5eb58d7ec24e7e9b77a264b92d1ebb458b724ed640f90cf16fbdcae53a41ea2a12c92d17e50711e8b193d8ab459c549f55dc8f48feb83e96e1609176b2c9aedf41dcc0639e3)
(br 152
(pk 5 21 0x1c2fac4e1c929512b97e3e3d1adc895427e31559dec68b5282b7c96059dbdd07)
(br 96
(pk 6 27 0xa441e75bd82213b93f03ec55f15d2e65b063d41c111da460f25d423762c1b952db3390f4ea22b8ca58e4d43fff35d82df218d36bf73dc0c22fe87fda6773ac56c321b1ad63)
(pk 9 25 0x9a0c91e227ee2dd41b3a948fa5ae408651a69fba8e36b720f4b4f49719f3bf70dd02286a4a369ae2df729d9f82372559ae83b461e4b61b05ec292e41f8a29992e6ba0ef7779963d896840605294ed3f7150d6937e25ad343f0f80a7fda07eb4ef7f81cf6bb1cfae3525fa92c9df641f08b06353dbb5d725aeeb7e83dce259ba039fbab3dfeb5a849721c97c47611a477b3b626476af8f83fbe2586eaf8799e236b03ffc1fb8fb92ec41f8cb13992e75891f75486462e74ca57d836f8fa849eff09d4ef725ebd0c98f53eea6b06431acd452cf9d93438847aa7637621135a9cb0d81e35a5abe38dd8d4ef051b1dd515772c11ec09e76e775259d40e13886f677abee5e5f3394928c1ff750886973aa760373a91ab050755e9199ad6e51b4f93ccb01ab471ed172c65f13ea5a2b745d8c83dcb04069fd2e71afd807d8978ac16434d95a284fd8e799dee7b2acb2348fc66fb07ccaecf2fa83caf8c1fb946cb287454ec0a67b46ed72156766599c56e1225acab27a9c166725d45fe9dbb20f7d56dd92d82c68f8b))))))))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4.result
