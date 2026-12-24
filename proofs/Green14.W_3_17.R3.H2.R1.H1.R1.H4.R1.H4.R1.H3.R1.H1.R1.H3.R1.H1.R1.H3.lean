import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3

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

private def cellTable : Nat := 0x100078800249f87de001b100033800341f47ccfabe5000983e2f81f67be001690007a800211ec7acf6bd47b9e98006fc003a8f3bcd000d53caf240029cf1bc5000f28000fc0005e00028779dd3beee400068edbb4781d9800721d875e000a4759d58002e400160e9ba4751d13c2e81e873e000c5000448006dc000a4e5b94731c98004d9c871ce6b8d000a5800649c470ce2b850003d800241c06fe001b26f9bd800519bc6ee0013f000248007e400048dbb6c6e1b5800139b46ce001e06c9b18006f1b06bcdcb5d000bf35ad61ba6ace0b54739a980031c002acd3b4d000c7800524000ee0006c689a1346d01a467cd2b3d0005b8002d19c66e001a90002a8007c4004060002a6599532eca400084c9b2466191332c8400340c7b1d000438001d4003860010c62989316c418c61cc6b0c6698533ac2400146001586098180069c0011cbfafc6017d80061c00308bdaf45f1798005c40013a001b90002c8000cc00456000065c971800081705be002245b96d2e6b64003ecb5ad50002d2d2b417459cbaacc5d9652eeb24001020008a589618002516057cb1abc5e15d306ae1a856e00165000c12b2ac40032e0009a559558003c95454cabaa5000978007015053e001765394d8003a400178a5a94531492a2a44002fa0015e519458003fc001f0a1a8500046282a04002489fa7c5113d8006ec0008e002150001d800051384dc9ca6c4e935800761344ce001e84c9312769840031897a5d0005425a964002f2000c24a9292569413c49ca3a4d0006680073c000ae00050489218007292047c91a3d0008b23a8e12446e000a1000d22328c11a45e00097000b522a8a4003360007e449118007140003e002210010c21a8640005885a14439098008010841e00037000fd20a8210640e001eb000202028040027a000383f8fd800820fc3ec7f9f4408f921e7c4003307b9ec440f52267a1163ce00181000701e2784002e8779dd0006980038c000d6000823a8e98001c8e839c759cc3b0e51da720f238c929c4568e180039c0035e0010a378dd1be6e4002c2000ae368d91b66c4002de0004b000221aa6a400398699a5000ed80079c0040a0001d0010f8003f0cc32e0001300005192640ca31e000050000118a6240044c61984318c180084c000205f97d00006800000bc2ec5e974300b919a5c0ce2dc6796c340b5800178b42cc68964358b180056c003385795c2c0ad1ae56400192000eb0007d152540aa29e000610008914a5240034451945000531425040017c4f93c2989d1564e4001b6000ef000a91324c09a25e0013b000e38000f4003bc49925000311224809423c4a91d0008c11a4640032200140228891164409621e000cb000378004788420e001882088110a404002e600195000550fa3e07e1ec3f8f4218791363c4000d200071000268008b400444398e500103800020701bc388dd001148008386c1ac368d5001058000686819e000190000b0ca3206618c348c41d0610ea3007617e000781785d8003b05c16e0009f000b60b22c05a15e000df000a280074c000c8298a4150518001f4003a20020d0001109a2604e12e00210128498007884811e001d61184509e2205010c2a884158418003540036a0005d000f98003383c0ee001ec0e83907a1c03e0de0018a0d83507e1a4002ba000c00c831066180400be001ad0004c05a164002f4158550007b8002b02809c1484d0005d8005082408e001620882104a1040029a000dd000f78007fc0043a00026068198008581805c0d82c070158007f01404e001f5000ee8000c01003c0881c0480d03a0640033c058140780980059c001640380c0200503e0202e00c3b80438001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x230400100000000000000000000000000000000, 0x49201e00000000000000000000000000000000) ∧
    ClosedState 279 (0x30400140000000000000000000000000000000, 0x249201e00000000000000000000000000000000) ∧
    ClosedState 279 (0x8030400109000000000000000000000000000000, 0x249201e40000000000000000000000000000000) :=
⟨(br 126
(br 115
(br 166
(br 109
(pk 9 24 0x59839149d1645cfdb48ac78a97a926f33e0a9ca541cd1d27fe3d8d37a3fbfe6d88c54aa7e2fce836ee11e65a9d99494ac5833ea7f8f786d1639677cee6d9c911ccc97b449bb4e7c37ce7c44ee92d1029b60dc7adbd668c86e6c1be238e67703a4f192c244b4aa2c391b1bf9329c8f038bfbfb3245f199653912144599039962a922762cdeaf0fe9d59c0c8decc99671de88a4abe28a78b1c99f7188abddc8a450e66644cb7184776923eb268b2792abe119f9150fbcee22f19bcb9af6df5d1be0dbb9a64964887f4b29c4a3249be0717c679d0a936c239936f8536faa49d33f3f1b51bb81667d5ccf92cccf894f60549667fe01ea95f4f92b9b69453a3397cdb120cc6c233f85c1bbd31e63dec473a0a9122d6626da9ccbd4f1262d15df48360d832cc923af76a58339ccf6928a429bcbdb508bbacf18df010a924dff429fe86138968b5c0a0b665646739e6da3337e69478b6bbbd7c2ead52882ccb09718428c39bd589d74165f5aa469e39abcb70baff8486e29140664c9edcd735a2f9998b3624c6736af918dc4a9debda76657ccb11038bf240357b8c8d146f2d)
(br 163
(pk 8 23 0x77abc7a074598c270b2bc150d06ca0d579ec7ba65cb27269152d64b9c99a2f5f5bfb9712b7659578064e6d944ccafff95ee20d1c88ddd6cbe052dbaf63cf94174291af47a5f5f51724af19c25de532d651178d60ed20ddbd646b831457b0c23af9257b88f6bf932191a2cd6b716ef4be7b37834d7ad00d5e2fb6c96994564b4ca467c8f40cb73288bdde774357866c67166628720fda69cbe12d325a490cbcf17956389bd5e18d1fd78a5cd924bb88aef96c40dd98d70c5e77664356a3e7bc076304e4ce53323bd1f687c93aad65ff9b)
(br 100
(pk 8 18 0x1bc95339e7ee62216b590aee117b117323d47cef8f0b69cf47d90914e4e278bb2e938e4925df3d1e5b1bc24b4e3cc81293177a3df20d1e8da14968c398e4bc9d11f270068ba1dad65ef8bd14b711e466f3b8df24c8c49d93dbdf35c909d24493b99af12c1ab47593fc2417ae7788c933d058bea346e9dd17fd650d11c8f86f4cd3852d7323e50c8d660dc0956133609dacaf5a996758f1bed64d542a34473da288cfcd70d16c3f2d4d93433a591f2f1169b49e532a6ecb8874fa4460449c78e6a72fa8e47993489b1)
(br 91
(pk 8 21 0x9b013bd9f032430738de6a0d0c3f1b277320db1848c7a40d07455cae19144c0c8f41a6fb32ac85d0d64d72a110191a779cf1fa0cc6d286b2070969e3c9b0da3e6309068390b9971872c9cab69926982d95069569b53bddcb74d80c8d4a89d898e53a6b5905a308d964de94161fac96e356a233b0286552e198556ed35ce913b6f36d0ae318e8e8f9e2727c8be8738c1d648f9d8495622f1e5f9249b39a44cbbd899562634b)
(pk 9 26 0x5acef5e0dcf1861f8f19579e853d86b2a23999b2654b1175784ef7662f3e7bc077c50bbcf719479ecf1659f90ec43c5f2959b37f258a92a4aabc83e3568bc9cee51eb29faac4b03a7ec6ff86f5bb44921a53d8adc835be9bcd17cb43bade0dd1d20776e51323f93863dfb79523f898761b0109ca454b12a73b259a37ff834b769850151cd23651594322e50cf1324e6403db86e55674fd8c394ab8d9959d6a9188af589b445adda9ca25b34d7dec56ce96d64b777af0ec9daf29ce45a71110a9efbdf796e5f79eca3be4c8f84a377af4f736113b86f7b1de192d9565ef9f4634fc2f4a0947c8f87eaf020d3e837e28dcd3723de8ad4b5ca64e1a9c1a73069a7446baf2cd944b8c076317996c446ee57c3b71a4f4b1cb11cb70e7db806e34a8d432f6bcaf6b01d8ce5867c9d2ab37c4b112633ba4b6c0d6884bcdd3ff07e2640e46961c5acee851c8888f2f86f791f02b4c045e157fd668c86a2399977e52ac1ba1731cd90b84858552f911fde67c72461740a1ca4395127bd4757321f9a1a3e7d1e77dc60d636de0dc1501df2962590e16198bde212ffe26ff)))))
(br 160
(br 125
(pk 7 19 0x77b32d728ace2fad1eadc45a61ec11b7488bc9d30ce35af72da66d235de8b638e537b988243992f7df06afa04236e34e0bbd5a6de34675eb677a0d95a9b4adef696b08dac7a3125ac50ab24f3f8d2ef32d9957815ef5)
(br 59
(br 213
(pk 8 21 0x4b5881c35aec78d7227d31e935a41ea389d99544ad2d812085944caf0111588e6a76d6b92e45459960ad885825b32c4a926d95c79de7635de88192ea71cc42d2bac2d6aadb3843afb396e74570d6558ad572c7b32eb067d571a5736d3c41bb4c0eb3592cafa04af3b41ba90603723c86ac8594701bd2497926b48b6a0335d3a1d451164de924bd6ab732cadb26bb8834975bad45e5beb433bcaeff21b6a331e21b92e67e6f)
(pk 9 26 0x8b8f31e21e762e32c57c4c1349796341bbf9457a63d2e63d64bcccb1e6c392893cef6b33089df3bd43975a2e9d9f8728b5eba93c57b14fd4e51ad31e13a4bf18265b324b93a5e019b28af55a1cd056c23ccb378bd1a967c57a4b4663ed436e3c8d899972e28c5a28fe132b7acd066319f1ada678cf9cbfe33437505ab53cb112fbd14631a09a6c5b8645ea472614c788f3202c7c7afa31f6767add3a63c84cd6ed4e3fc356c893a46767fc7d8a108cdd5625b592339274bca24ede85e732783b83721ced42d929d6424db34cb04c1b14b3d96ece2b51fcc793b94bc5b63c5badb9920c97a23c36c732d24b72f5cacb73588667f2791ab4b75e31cb62153c127f16c4d5a2cf04cf88436853fa2b7f0684aefce8adeb1d5a844de4ebaabdb5d6a756ac4bcd4b2c4edb96c73393ac82aeb945a89162575a798f4e9992b91430e4e3e5bbdbf962712f0884cc7c592db))
(br 48
(pk 9 33 0x12a2d2608b98bab926190c96da1bea41693f82c1d9fa6c03c595080f722bb6da4d26d1f9df924b34a09187496eb11f8e6985c285e236390bb71f644d90de98f1fed45b414dbaa8e86a7588fed705adc453a01b2096153f11edfd9920a3388de48e495b2f2c59a215386c6665a198f2a48f164adb844f3fd674823a33d3f1e0c99945a4b1d3a63bae3eb436c430482d2da876526bcd6039723d9788c2a2ccb454aac5990e89447e3c09aee7962ff16722871880ec6699d1f4931d843d1cc7eb874a20dd998f9b31edbc2e9188f4d812bee46394965c9629d2f51c3649acc7d1d9cf259443731e829d5b91af4ffa4c97d4175726505dc3abb4aea314d98c1b926ae630eeabd0eadc8c6394ff5c81c963b6060dc840bac330ceb6a4117d9254cb1296ed2ea8cc732c44af8f590ff6b8b0c7accbfc90e9c8762b510d1a792cfe49235388f75baa140e40c829ebea8ed748e3b32c4239b32bd0b1b71f5adf)
(br 37
(pk 9 25 0xb15b1bcb19211ea0b77a6c2139b32515a8ea6f9d31f6453ce91db9255a9e4908a30998ec381e54cfa48bf6a4702b1c0eeabd1d867d2427de63c057aea0188a485dd76e625fdf36827b7a0c6dc7d93a9df24fe656327e41fed51cdbc1c1fc5af409e38a3c8ce409b9fa4da8b889f2a72ba6c3a07ff9b45217041f9d47f3d433adc8513d025c944074cb9ff8b69d2f1956d3c162dcdf5a3adca7406bc3e48dae573bf4ac53705b54756d90875e393f9df360d9e51b6f6d4e817060d9f49bca4e9bcb7ad6b0173a6bb52ce6645e72f2473056ea714a29e7e7495dfc9d63ac8ead49e6b4de3dbe6ec453666a28738f45bbd8ea72dc73ea0971e129ccb63b59d4e579d3769e4dca98f9f90c179916c744ba893b5e1089762ef84e14e2f8a9c4796fd60b45253bced2384789793a9097733aa78139f9244239c4c859b29c74d325a6dff75cc9aedab14d98c369fbbc7592ef3f98f656e91c769d2f3a8724544b2db5f04ea3f93d4f6adb)
(br 84
(pk 0 0 0x0)
(br 202
(pk 9 26 0x2cf8e0b7caa93fc9775626dfcc6da51e3be6598facc72539e45b52b5523b97334521331c4495c3a320c5074e403a34f00adc335b1fd446671c76a73dac5b4a3dbf919de1348e25334cb758e4bcdfc3793fe210839479170e6591b735ade8cf835f217f7b68cfae5836e6de7d72f7f26d2e6ddbc1132cfa4469b18bbc5e7f2284c1a45cdba6098a71ed116cf46333eb3fbe1fc844bf588e28f9ccb806f608050da2ca0b45dd5a4ad1a4b9d4948dcf922f53b870b65fbf97a4a33ec328b7597a479961977aa261d50987333e3992b788f1ea71cca85d64b96c88e2c798fb388ab49743008355ec4d3d41b365ea79de4a4724b3967eb589961d0d12a2db60bd25a78f5baca6cc78105964feeb56e39cf987664160c71ce7c7fbc4ef84aae0993cea45c639649992bbd13b380f360bd361adffd1349dbff)
(pk 8 22 0x1a661f5cc651f695bb780e3f01c693fb213fc3a6c7f12efebf3de430931bd3b32b4346b9d5a8fe164fcc60b1fd64daa3db7989e8f4fdb78cd2aaa40e65804ba83f2434602bf27a3f6ab84a2f24ea4eb4f250ce906bc8bb585523162e59e7f4806f8ad6f40dc5d621a0b751328c86c7ac5476923b24fdd436128d1f8c6939973d6da972e8a8b1127b73359d6a23908fbd79f06b2c6319603072f58fbf9f163e64d2c73cbbc746ba639fcb677c0e8cd33e35e69c70dcbd00a6c52beea4ef2f1fc6b0b189368e4be4499a5971ead43755905a0d6a4fcc439f95b73203a48d197473aae4ccdb37ff)))))))
(br 162
(br 179
(br 159
(pk 6 19 0x13cdcc5138a51eb21106409d5595ee0b916484c3a679b651e67c9759c7d228141a4ad87b8aa20328c7b4541bdf288fab3df4d759c8c5f2a1e56d671c8fac8f4ecc7a7)
(pk 9 29 0x7a7cf582269428f9dea3c4791a543f30f6279fea77cd8be16654b9d60cef0ed90f74887ff9d65b6bacadc977558bfe312faa85b2fadece2f09d5447645b9b23362c4c8fa8ed16fe7ba8b5a20505ac8b76217bad7ebc270131392ddfd723888a43dc8e3a4611d9b392a2911dcc4b868fc7d09c274a9ebadb9826236e1e87b6e5e1786c50a40b6e64f5e12f645f8e4588f6947dcdde1d0f469a6e3d756f3bf44ff97ace59ec458dbe53cad8102f91ede9caf4a95565d64b7fc62762dd8d94e206fefb974a9efadc75673ac8f11230f49546b73a47c91c9c4bb7c11311f6edccdcc063382ce3a65cb715248e3a8fd78dcc69685b25db413e32ace32d16f5f05d1f11edcd47905e49c6f60640996e43142b3cf9396c3ad7289b6e34ef585b5bf5972aa1a2113dc63a353c68cf3f2455dcc5f7d2e423ce3b38bc8cafca426789e5209923918d2df733ae482cf7cb83566b775e3805d9c8434f2f5db98b6aa7b076dcebc728fbe5c88444174e3290ab7ac45ea70e91b4a0d8eeba5ce94167607dd3eb538df04de5e3af9245b797c62735d1b1db980eea5e719d9e89))
(pk 8 41 0xc3d7e3ad55910b2612c781932dbb6987639586af84fcb95fb995fd5899b9f96555f404bef096d81d0ae5de5b03dfc7addace74422d79f149ed7d37fac9704c5b277ac34c72a303af72e4ba14523d79f1db7304cf612c79793ae20849d1787a563f04ce36e7b1db738b04d88093c0ccb56c5baf16d5438640b972bf1d6a8b23e3ae38978bc9e3c14ad93c5fd6139c5373b24ea3a750d5f572715aacb7314884f609ac4759d16c86cec739a47167af15a2cf6b753a54398ea4763f18af68a0da516ca955b511942f5b63e3dc6952887523b76a757bac9eb759e28db6227c5acba8752ab753a2b1d23b7357946b43fe95c75f5e592caa927bc7a9cebd65b9cc4e1a447b48e18ca99f75b265b58b8d8eb516a28bc9eaf53a3))
(br 152
(br 174
(pk 7 29 0xecb693d8bccd7189d149704c728b116edbf8f56aff88ab62777915ef1ed71635e5ac4caf8245be86ede6ce9b1564e2d6b8e43515167f9edac67b1c5a57ad9dc0ca306714f6b3c298f71ce82cbbee5c4e6fd9ce3824bac6bd14344ba3eb)
(br 182
(pk 7 19 0x2554e8dff19715930ee741b6a48e5b4f758a26b7593e08a246f922e688059615dc3a863f1dd934ef509a2ec0c761b429dd93109ed3a334575ef23ee375d15e3732d0a2275c14ea548c94414fb11ac9e5a64c8cbc6b2327)
(pk 9 29 0xa7352be1a29454ab8ebc1f35fd64396e0816cb20e3c44330dca65831def2eb25dc68a318619bad0ac7d89de8a8265a15b9b1fd4e333ef88ae0e24772fac99667c5aaf41094acd9946c67f524b03abadd95cb88b8cb61f84be23e504cf8481d15bb11ef04d3657956eed763c35ac03752b167dae857c50536558b5d40ebe290be672a4a0f6f942a2a0f7a54440e9424b8be6beb2ce25c64e450ee675e2279abe7882648981f48b6668ef5e5e198e8ee00eaf5e942d78f9bfa8f32a59cbb7f4f7c412ca2aec9b7f25daf1fb22f13826e30e5d471ccc6b75911df6262753a286c1605c125dae5d135bb2ac43ae34fc1375951df42e9facdf11381c243635b3e4b0d53bab8c1a4361c2c4e0186c4fcaea8a7b19f6eb92c94d7964ecdcd6e775b0ecb70627a5095e66271103827a45edf1dd1f2ddad2a658bd671e01d3f778506d66d2b5d6aeb13e0d6295752d461bbc398fd666ab519e5d49711e12b4fbeb7076997538ec0c9b62f12b5ebe10e66865f6ed285c6ca94103888491bb84a7a55ad50a178edff0fcf2ea67adf1f3a2dd7cb60758b8ca72348effac5dc3323719edd6d64f8b)))
(br 174
(br 159
(pk 9 31 0x72c7f3daccb2fa7444b664cc6397726f28d77d0a264d3b8efe7bdf0a26d62964d7285692b8146bc4d818eef903c513443b13cb622b33505dd42cbaf0c8e589bbc66278a4f638f4be4512a6dbe854e888a5e5eb8d7640651bb26b52fae5063d5977afa2545c9e5e09daece33515164b8e405a5032098bd3a2942a31ac0a3e99eb27b796b39be12fb517796396b267d6736c0c99e4f2b129de0856b393c4af3e771edbfd49b23e8c9b5f11219032be9e790bcb4e8cf20bc19b4fa6fc116f2613a3e09b5806c8b647171aeb714da05419267f90eb25e41b117cf351f510535452275a85653a258b22397d5a2f0fccb4525d16ee6f3bc4edf5196a89608ef83a2cef773bd953d8e03a086ad815d6ed77ac8bd676f8ef12daffacee601597c8136a9bf0664db619b50ac731c463e7709329dc355a12b61328ccb0b98e5b07b135d94271b0ac49e5962c56c7b078a1df223dc58138241eba20d9ed50951917931978e3dc51ed3faaa84e2dc11bf163963b0e7b3b)
(br 163
(pk 8 32 0x758b40a25cf60a6f4575f416eda504dcb85697eb3880cbac8657d652a8ad6c1e9bde5919c6d51c837ad9ed045282e2fe30a45fe19120f6df296d69416cba7136de7c131297cb6e5c6feb695aa46e312d304f864daae938179096c49b74c8f8d7be5f7cb14e4c6e60dca245e475e1df37f4c7a148d34cb5b98359add8e5deea6604f58e41252eeb504e3971896b1943bdef9635bb757fcd7378435e779e8e446d75a0260b43607a60fec45f1aa2f0284fb79b437318c5a4ae56a586b73334ad41334efd6c8d637963d6558b)
(pk 9 28 0x5259c8412cf1eb263eac8e2589ed7b9369ace139136c1727554ee64f1d0486b128f111324e825ed07bc131595ccb04e42b397acf8460b9c422cb1de27976ece5db625458277d0dfefb7a2542ac98d9bd6588727b2c7ac48a5369d04d166569bba097af904526d8952e3bcf3e1f9399a09b731daf9997d5959c08528b26a9d77d59ad1cc4ddf5058e8b71ab48dac1be34378906ec5174508ec8a12f0ce9b9637a2d0667d0c9d704f44c0e37daa096b9beebb38ab0c79218390fbdff0af6cd8c3d8bb9aed33bbae757c055a4bb8c4246b65692f142090d9c4af2db99188cd66fdca0c176779623108e58d0362728eb6b860d3b38dd66704b6c9c1dadb7364cf633fbe1096ddeee6685b5a5aa212d9478de8a6f9df760d2375a19be064f6b3ab41bef948378ac858e57569eef459ceedad22b2b909edef9ad0e23ed682463d9ac8475aa0b19809355bead5ee995a823789cdcd6db6c4092dab4c4c8469f2276ece2b38e30e742d867d333750916cde1df4fad4ba8275de8e3e196d3afcb0664a659ec52ebc75f1d6ea7f2f0c895f04ee6da75f9668f24dc6c725c0aad01232f12e1bd04d36b2f905be37c85c64ead63d9af)))
(br 176
(br 163
(pk 8 20 0x1690b4ebed8ba9097945ae6bd305fa75bc2a42b2e5b4b3e219651a4dbb827d317854bdf5a86a5c21af11ab8f92588e171bfaa0db7a3eaa44ed2838aaefa380f65c57b4cf6775c92c1d5600dc6a779a1d3b92c8d36af1b0bf4836e32ac628c92d947bb44307231c86abd5c48ca10ae5a9ca24d5148537d6b94ebfa671fbe33eaeb53bb4c4705eb617d785499fc39d6af2fba92ec814f1918976469af623bf8ddc5eca0696a9cee2f0e81d94b3df5e09ebcee2f75a141a0eabad)
(br 161
(pk 6 15 0x21ad9d45f448456e09e905ccb9b578d2b6c38ee7a8cbed6875bb9cceb7b6d45ec9d609430716e0ab78cfe9590b9d7a6daccb179edb44796c48e5d5368b4ab1d0abeb5)
(pk 9 34 0x25d3acaef04c109ddf0d93bf109c75adb792acb0e64784f931df4d509d2e35ee66dd213bd9053bef873b209b106f93a4771b4a1a74856aa2b733784aee07e1af4e3eb26f93b4ac4ef8e05ab8a39a44825ddb99097d7824f56a25b0e1b25d9317a2c4b7d428d32b1be5aa2559d0638c8ed71ee08f9c72c7ac2fa73581fefe07558713e86db56297a6224e15a8f34ce4599525956cb0f2d743751693ac92cc6d239759dc9d2ac0cbe2eb6a50b8acc6ef95c5d0e5d62a4d30d81cae51e4bdbc3af59788be21527732efa758ab2746429c731e6cd6556d09c6c5a251c8d7077542ee5c4a2b5c88f2ab1cf25731cf780eae37cd6e5d3ad7032251ce922eea8ca3e3be4a79656b86c1655b699696244e97c2af89d6d6b16ae444523d5a884aebe8193d9c62deb428bd19de1d25c5e27591ea291ba835be854586fb16511214428b9d14afb5a058d6b3ac819b55cb8e4cb11e8ab9119dd2e3580c5e59358a6b42f3d11c2906fa227b021c5478261c4e07b112d0f7f01f44a71a416b0e2bf36ad0117e74444246adee35b)))
(pk 9 28 0x4f04b60d2769a9c49f24322138854ac8cbc4d16f2d7d3a33048e84fc646ad06c5f3469fa96c5282e332c8cb341458a5de8665ab7acb4e3eee17c4b4a5565a613f50e918ecb4eb3595bd5154ea222f5020b60de9d7ccb3da182612938755a75a5c8c5ae3018b8130904ebfa619d6919078c4764d3954501b1116dcf2d7c88129e7e549d7dd63b6e610b628b72eb968afad813b2e301233a9cd6aad4ea29793a0effec4d4c98e662fa731d5405164a8e9662f658a4e242a8851eba13091e9d64364b38826cfb1ccb25c1970bd40a02aa5b0ec11d59f411f4664b9f253e394eb6ee42944f6332275215de298e0daa96cdb2cbb8df4b0198b623cb087feeef3e6690cb7341815e7b2ac9ecaa9e0cdaead59112d9cf8369da6516268b06b2cee2525826d604caa2f466399554272a9df45a31cf0fe54a21de0ad6b784e24254b34c8c974e4e9792a024fb10f7962c7c32c7e2d469992c76b22da89c41d90826659c54e2304ef8a651ae0a7833955f36e9877625897c6f8f)))))))
(br 139
(br 166
(br 105
(pk 8 27 0xd26ad5ff13b0e4978a8e606d16b9acb91ba446ea364a9e9a44e61fcc0e3535e969bccee91cb6af14cec5c83bfd54b5cf3c39a7fe79a2de1fb5cb6af1dbfe4e2e8543e61b86a2399b32d42769b3ca5a9ad155f1f0372ced5ff037776bb2ed06ba8d7ff12181c55ac5d89932562ec87a47cd68503af6d5956424df578edff665445d82d173fd5e1a23c7ab959050b286c77de1381ad33babedd7dea3d3c449d908e640ad27fee4ffed47c8b62ca04af451996fe67709e4b69a68a13deff84cd90371c41cf407cd60ed7184742bcd89b68cc4cbbdffe39b)
(br 111
(pk 6 15 0x444cf9b58d7368f9b7bdc647c144ae558d78d6b727172d6b14995fa4d2af9f95e7727fa537ff36bcdde499bd99)
(br 109
(pk 8 28 0x72f6e77c3646ca47940a06597442659b64934454c926c628ca2a23d670932d16a26522a7447492d362e8446db38aa73d30e45176f4394f2cd4c0336692b3bb8226db226cc91ed0e78a8d81e5401918f40f8aef6502eba171dd1badd7a065e7af044e48ccb1381516119facebeaf5c64f493b99c688d38ecc036ed23814b58a0bb3f19da60f579df14e49be7186b450a8a03cd84bbd1702ad52d769c6bd338cf9fce9dec89a7eb759909bc9500d2472bd078db1484d76510a6c5d03ea61ea787b6a335dd172debcbc45b32cd4c8b2472afe19c881fd12174b2179b6d09d9971890e416018e5b7311e12ef96a12339174e5fff17db324ceeda3fe4c81c0af8c59a96d9ff0f0f54446670dfe7c8b1503d15ff2224fbcf3e071b62ad4bfeef6592aff3)
(pk 8 34 0x79a51f28894c8737c6d245fa5e8f47dde7c8d69bda774ab8c6d6914da81e29634e51d62bb06dcf09258156d02e283f6a79be71b6d5763bbe441f9ca1a9b2d83ed277d3057bfcc276640eab17227c6ed19c14153bc99d13681249dd7a7126ae6bcaf9f82a1255a540a9f9dcec5b90ed2799e83e9b34cab03fa2d29033e566affaf6a5ad1d3f2df6934df0902809bc0dcd8ecfa7991749dd24961b37c24453f02808fbff))))
(br 160
(pk 9 28 0x13eda1fabd8ed76e8e52444cba416655eacc363dafa8d6e6fa2d2e1d05e05839912e4aeb2f71c720f810c4134f09f592f6ed781e6fb75664997bfa872c24c7a0feab257778fabeb2819f84f9667eb54ff59b5c7d0d97a19a88679838971f9b6c5e7d89816a4cbe6ac8cddef47cd811fd50cea36af03ff2cc7a37b2b6b19acda6d9b665e7b6f26d0c3607664671a31e534db405181fef27c1ab727ddeca03a49bffb453f5b187ca76b50f40ed20bc7adf0cda47527ab2e8340e92f36b93f36650b2d996d51d4746cb7225988b4a9d5e4b0d93e958a552b3b455fcff0d82840536439c4713def3cf03b18607d67a23c5ed2b3a2e0b65d2d88ad5cc9d7fe57088e721b45b0e220e91edfc0fd55f3f0343dd2b3778ebfe5734cfc9fa6a9e7ef83cd3dd3ad7f6de7631fab29df36576d3bfadff0d8462ace450db18e57b479d)
(br 162
(pk 8 28 0xfe742f2da77fe22e1b2724f63e88c5553ea433b10e48edba1d234ed786ab5b13a83dbb049d1262e9765119c449d02f2c9d1d1a6aa1e0797622210dd284223bab1eabe882ed7033054e679794e1aa60ba7d2db44eb14c9e19a36b663bb71c6862faf63591472fa8d2a439392c13493d84a1482e2b7289a56d8e0d51ac58e438d16e2c662cc13c826468b63afbd624d7c31554c921e7516fd7ae74b2c629a18bd6e936b940d42bce3175ac554bb07d64f671638cd2455ca3b2d907496489d45ea234c14ea3e877d09d3a2f2dca8b7552358b487726138bc765119b74a6220b3db1c7d2dac5724fa724b74e28b47d62213db1d2a46ef0e9449f6a633d)
(pk 9 24 0x5b550d63a66acee5c4a2165d56fca1e4d79b1dacba8366f41272c42a6fa57e309c53cb0a71b2c0e8d554cb4b9c7d66531ac962b25723758aa42c9a9c529e5e7517c51364ef3badded13c8f2420b75042be8dee995ac02e30ed908fb3ec9798c0d71909dd78efb69de7555274295c4fb6e93598d0cf479cf50a5b1f44b7547cecc610d7a6c5b6b00d95aa88e36b452b98d0a3d1be744b826188f6b8c1e251e554da5e69095710c4f79acb132268c1eb645854ebb9b54cb5956c8f44a0186431d5394f7a592229ad8fa2da89ff770d5a4ee76411ad8836512f105545fd435630d6047d588be28773a72650372a359c27b2394595fff2fa1e43c98abd65c8d4de57b581e5eb509f7d3c3258d786a6f29888093b6f358266cc9ecada6b4617f58dfff8c6ae75a197d27319ad7a8b07ad993278b66f85e3024ecafcb3a1e55412ee5ca6fa2132dc69d11f588f1c298233acd78425e2bf4a77fe64e1436d0d6ccc5b45b5bb86b0de24ae635a9dd3cf426bc0b020579eeaf3b2b26c4cf659c9d3a856b94c5e0f6e9ac7a3ead62c9))))
(br 123
(br 121
(pk 8 29 0x303f3b32d98c6631a1e14648cd3923c58ff339e765ae598f9c7045b3fef4bd950debe0a61958ccbf662f79da60527dae53754119d06b227eb3acff1d2bd271c86ea1d458843728ea8633a2d64efa097e4825dd5406e117b2a0bb8495d66d321d8e1dd2069bcb695464ff19d0edc5b8696d063b8ff1a83b901d560d8620f1da57c6a2306c9c241b21ab282d798d167f0dbb3458756f8f1d55564c6c7b0b4869c81e3532c597d073234a0ab351c9691cae1ac22a32acb094c962ab775093b97dc6633d)
(br 109
(br 125
(pk 8 26 0xcca4854ccc50d5febe917af5393c00c043f0ed24809bda61d38ecc2e9084e6f52e9355ef97abb33cb962e62223c7adcce3be8935cd78bc7ce10f6dc481e0fd7b149e3143d731cb312be04d997c7a07c51146e027f0fec661184d4666f8e6545bcaafa2c3a19c517e0b1c03939763d32d1466aa30e5f10a0c99416de074f0d58648d29a6be921d2745b3248d4bec74561121e93d87681e3daf87516bc0f07e5e822a07b6811b)
(br 140
(pk 8 22 0x9c3d5a1ae64ccab76e3dcbc91bc4aeb38d4cccb1f6e2ef1c8bbd209eb5c0f81f4f81f9964d4e6dbd24d699901493548ed7038a90474ad116cf1e0a8d8a65ebd2dc746a5ef198f31e0b97cc29e3c970dbc7910c4d619b46d353963d6515a6319f97a13ab4bb6a41b922518ac87d78db7aeb22e48e5ae868275af4ca4e4fc5d5ca1ac86b254eb71c908f4bdf34f0e44f8cdaef3579793fb336d8e23d7d495f2fa92cc999270e81e8c2729e5010ac924e4602ad37924e4498b8f0f6dc9244e35983ed28081c4e71c15e9a96ebe694395e95abc6ab72f8d89)
(br 155
(pk 7 26 0x14ecc4a249f428ccdab3eb13227d66f90129e1ef382b8ef50af3a09be8ab979a4d33f4ce37b249dda3c4f59ae45d34e2c1cfbbe94441093accd464ddda64fad2f4ee3db766a5369b50d4361d15592f57c7722a9a55165f48e1d4fcf78f0d6dc1b13fb4ef98c2485c09a67c92c1f1eb52133b5257a6d8a121a8284cb6fcd069fe1)
(pk 9 30 0x3b9dc7a0566a6516d3129ed6e12fe46dc7a2cf72449019763d0553bad7a45a1acd3c938e22431124e11ea9c1f998a3bf9f1dcce351dd7a64cdb857271fc56732c6691d2a4b994eee3bd38fdf7580b143c5ed97b1b677351b68b9909f1c35b753267d782786dabe1de193e2f19a541ec7b323a2ba07f5a2a2d8f1ea153f2789666636148e054a98e6a22393f96aadc42251a8fec733c2ea9c45d6392fc134d258ec2f883761d5a7c92c5bc527d3f590f45f049ac22de49af30e920e6459daa7ed0390a77ca67cbcf914853d0713e93a4dbf321fd3cb349ad0d70924cc2676f99a74a5eb0a48880e04927f3183ed2ab75c078103c9a9f13e4caa261f85e0a07b5d1e804ceb52f496b5491321fed3031287f85a5a51b1843c9e220e8e57b5b4e6b9140edd8143f2379f45c72338ff242182ea120c8e45ad33c3d82926c70398daeb54f933db4df226658e67db89e3a6119acb2b273fc78a68ad36391847cd24df0e8d5655ebd53c315))))
(br 163
(br 112
(pk 7 28 0x96afe7cb3273de656a1cae499030d42abd29a0eb9af14d2acdb7ce79dc65a7b758de1d57afa8b5adcd6724ca6b75d8b6be569e8158da083ff379ee4a68f97c6f1ec19e71bcbc5b8e6b62e0cdb5b9abd7d178990da3e2b6676f2b8295eee9f82a7cacc1317a7e772b8f46fd216d916e24d9bb91bd9c5bc435af394cbeb30c828a25e161cfe0a82a738f)
(pk 9 27 0xf0c8b85991e8e45e4d83eb3150b648cc07551a62a3cb1ab7ad2499815e702be63371a4c197aaa57938de0ac32f5668a8649211204f99e97c8bc795bcad330564b8c4e724d9564983c224d6848141e5a3627d858f831c811c836e21d6eb852df06bb8d9e6bb758c42514ff1ebce0547ee48601996b67e599946ff34b1dd5ae353867140ad6b8fcc6f0df84873f1e8cb5a960d988b31b79a7e8c87c87e730979af36eb2b4b47fb536f06e6674c5a1a3d32a7c6b5c66c2eb17b4c7a078aabd876650c35b717aff8a4577ad092190ed7cc5b8f4ee8a1328d4e228ff5eb58f06e10945da6064cd19c62960db2f9c1334e4fa190cb4aa2de8c84806cca2e3d29a08526718a3ef3dc9a6ad0acfcca37b5d142ac3a192c14ad57da654d8547f0d27de79a7e71bd062d2ec0ab90ea7ef3b217a0a9c5aaf1bfc5bd1aa7e1b2b8fe453922b1e075a6b6bd1b27c7f0ff0a651784c53e99c88272db16d17322a014e47a9f8de1d428544a8b1fc133331e63d0c6d8424be3d1bcf96fe09acad6495e578dbbe9))
(br 169
(pk 9 32 0x24a1af4691a66bdf0fd9134917abd6a8db03011fc1b4b45c1361d243cd2c3a6c0a07862a1a636c737ca685173154349b31361fc66badece00ba43d5fbb00a6de7c985248e1eb39b6ddb4a864ab4c54dfda074df1b21d7d380d296edfead16edddcb70d2b45505c3a072be9d2ad73cd0c5bd719c6de702a3e31b903c91f4a329553835266cdf1fc846506f48aa9dc6f3adc935c9de0843150eaf435818c4723668f0fd25a606edd26cde78369bd72df8c430602d935c4471fe25d0ff2a4aca9c36d4e30e8b315b70561ac9dd8c0e7e9dbab4044ec39564f8d967368f8495c15da0192d1b82a3f02a4a9c2b76937ae1eb706e0d0f8c5687872718ff5cdb6738fcb06f4c0f2f9506a2f930e48cb7d2936ab25a16ef35f1462a8504ccb349fc4e4b7185e72b2b95acfc16c7237066bd381a1f5a79ad51f27c0a1aff10d975ddc03edc2651af4d7565cdf10a3727c340d61d6f28ff771feae15dde1d6bce1b02ed073b67e0982aa16af825d8d36b726a9543a04dbe7095ab48427fb4c36b334892f9a49cb5ad2bc306c12344e0a27d257a570969869720b065681f841b020511491559368a70e7e6f)
(br 94
(pk 8 26 0x4b225eb7c5ef369b48749f31ab4df5b216ec5311a7454fc6f1511db8489dc626cde8314fb56cc64529b4c0619b5be6ffa4bd4591c37b5d5616af40a4b27c042dad418054c539b2ddec54873fc20a84db533be91f0acc670ea7f9314da40ac7e38477a395bc12f554695a8495d16c764cf6b383c5a829b56af62915bf99f12ae40466234bb69ec46a62a2baa8dee392696b954d7c2f3d175b8debd64ddc4f84b1d257a4b2aaf897af)
(pk 9 28 0x21e662acc04ccf18758c962727c241a87a564d3065e9b44936fcc8070ad8018ae3cbb27c69a4de12a6a7b41f64cf6210975d2eda63d6966cc796f31e56f1527cff2ba6c26bf9725f143fc18a616848de4fe12af1871baeb1b4c945d4e693ff0a470ec3590514d0e7e3cc0a7eb24b5a93e1d5384b1ddc0a92de6535b61591bd9933c24f631817191033c2f38ae316e6d05662988b04662b991ffd61eade0cc35a30a9c35aac81514f4e1750a2ead33d8e1dc7906aa0f404672b954a6468b5b00b14047ac38e5063f00d048aad4b0f59ebd71ac9102d21979ad92cc3b48290e0fc085b0661967fc85ceb48e280ba116dd212029b25ad9264714f34d91b5cd0c535a3382a2d3d7f98f3308b990d5b555a99eb32463e1846aac2d2b34d9763d5ea9d6ddc690f0b7156f667719d6ab367d703cdaebe3af16c228661fcd042df0f321f8ada527d6c7a4b21c4d1aeb189155c031fd74fd06b20ada96ba461d5bdc668f4fcae5dbcc362bd84b27c056e25914321c3baeb2aa437712ebf2896eb5f))))))
(br 119
(br 159
(pk 8 28 0x4346e8f9ddb793eda9f9be2998a1bd4d8edd14e9cd39d36f11eee7fd4f1731c8b7b5f08f081991c34ba637c9538e5996f85db09bc8ddc864f60f87e77d6ae983d5fc9fc5d2a4d53a476eb1d99b3914dff7cc98ef50df06126ce1dd348e79b583e868a1a69a745e0f45771a6d63d2e6531de377bf94b39fe36e57559c96ee8b8a4bef20f62b2995dc5dd9c6bf3da6da019df48e35c199e650a955b48c728aef46e6d83eb4c759c1a72da5d92e23c4e85665be4a949857f5c3b985aeb4c2bb29a0c7fe4de70bb03e10baf3807d4ff9fccb176e9d648ee92c9b7c77552291e64129ca2c36469face53428a80d6fb5a1a0c52152033166dba83de74295627664753cc71c8decab3b5dba51664b3c95aa91c25772f8ef1f0d3b)
(br 152
(pk 8 26 0x184364f349dce496ca3bc378d06cab730e912874df04c4fb48d4167b3e4e44f497920f5dac4f07da5182191f1e15ba7466796bb5ca8d6a75f06a55a92319e384f46ef27d0a7b2f9a6dcf2c71dbaa89c69d0d2ff59d5a47275c26b4d8d68ce392d1219eac9681bffcfc71435305ad56886ba8ec6b698a75c3d7128bce8cb3e5167b76ec3a3b757794db98788f3bc2635d6f48e850266a7986c6bd28635a9a146a3ba703e1b657783d5bd85d73f1ac212ea348e239f9e5ba9b7542bad3ccb4915)
(br 117
(br 109
(pk 8 27 0x39116b3a7fc6f4db032337fc72a643a218a0ef4e736e7c7df3d99e075ff4fc98db7bd675c96392485dd10adc1e334fddec22a1c9160f0ebbdbf884cb496382686d3153535d3f55055c6c3990d599950ab9964c5383ecf14a7356b90c54df9d11a2c7a2e60652ad7021e34ff0ceb7623b712d16ef1e8a9938a099149def94e9e216f7744f5bf586ac9c91df5988b12d183f85dcdb04cdf491471b59b76099e6f9087bd174fcd4d1eb29c1bb334bde099a50f9f2b24b79eb865c9e79b0ece6f)
(pk 9 30 0x5590de76659d1c5275d8ac3966ff00f0ffe2cf0f032ce5a10fae86a8b6e5441a6f3ccf315f3c4d5386bd847966c7aef0d4ee11e6f2ed1435550cb90eeb0a9f23b9eae56779926c99ec5e9af445e37bad93453dd3ac917dd1dc67860d5dc69446789693593cf33f2837ccd28931a870f5fe6df4e28c312677591edc9e78a34ef69fb4eb5bb0a9f321a9ddb7d399f1988df2b312bac7a6f07854e31d2f6280aa335b74a82b94499b6575a2a2c960f94e73dd67cacc3f00fbceff33ce17054749f6b0de6b3cb4ffe413b5aa86ab393c1c2f4deb76ecf935453b855d6933a09c8ef5256e9d054d7745aae3168cc4ed78e06dac5a51d953cf92a9dc96725ba2a74aac3991ac6b6507ae1b554f627351ca4b76caafe9d75a2934a28b872c9dca921d039550cc37223c709fca2a59d96f477512e4ab4d2f7adac6f9d6277c5944f8ede8e43cee69c4791806cb8422d39df0ffc1b654988d94d449918f5d6428ac935d67074f1e64fb5bfe6d9f89aa2268da379534ac3990b))
(br 166
(br 155
(pk 9 35 0x29530a70c9f1980fa98cd18534fc62eef459d773a1a9d54ed53a94c96439fe9d22f9aceb91447b733fc06465474379a2e33f579ef3e65aca0c8656aaf6ce2f148b9bdf211d68e79c321d9e45082735bd91ce33d1de4247a4f3ace3d277732193cea68f9d7bda5ef8bd0691c8759c997ce21c68c7aa6bd4f38c7a69a71a89dec4671ed77aca0cefd7694974efb55ac4ea29b6358fc9d1f01c9f9b389eda5df071073d1a9663535b692677c4e03e94675038d4cb0d74e186b8bfe413a985a8b8bbbe9ca726aa1b978a359088ca451ecf21af9d536f3e065a44af899762ccf2f916426b38cedb89579bbd24bf667603249450cd188b2107ea29dc916762151a5852856ec426a5cffc77e9c47c64a15397ceb3be59a46a8577b3e2183b5bb8d2f53e4968f97cee8a43b921d063d3aa79067607db636e32b21499dde79dc486d73f)
(pk 9 27 0x2993ed2064b30764d1977c50a86ceffd388e74ef2327e6c10a99ebcf917e5916cf3adb94ecf94e6ad71d8873ccca0c9351abf9f265d37fd063e434f4335587e26c2c9c0fcfcf3ef32e936bccf925c7ccad347137aeb92d0ee16b745d72e34fd471a4f4b7d97994d8706e36ffa3eda138d47e6def0874ab79679fb2a2816f37781672eecba719fe79bbb3c5982d181b94f2a45bbb03705b4a6816079b86d619f69b8d25d7fc969fbbc9f65488dc6be8064b2709ce58cfb25f60daca63b750f0efdfc722f19b32711ddbb76ca904a726b03cfca7773fe1e92bd5f2371b6e5d259333c6d92bcb1a99f25ddc5a45d74aadc76153dee64a8b48f3cda479a2b324b4645a7da05d94321c1bce03f8c86f34d8bc3f3aa7c0c9eda5998a26daedc873f0dcf34daac0b22fcc39298062f0ffa8ef3692f3ffe4586646a633e72b72fa4af77326dff41bce5dacb737517403f1b6f664be71359180692b25a7c48f4f))
(pk 9 33 0x72edfd4c8a57c4a09b2b5d361d59ca7e329e2ceaeac99c978d56707873164199826ca1d28fc60d97c8f4f8368c970d48c1b2fdd29d7a35c717d94ec1659b28ff8643378f4f69f826c76b084d635a319895d63d3dc92f5c4f2dbaa6434d368e5dd145f3bacea23fe10954be86531d82c9a3375eeab7a49fe8aca4f99037deb326ab738a280d97deb74d6dd8269fbe85437c1da703b7f8b36cefadc9f87417d66eeec359be2a9f9c97a1eca75c5139bb8e35af57cffa2d8eca5e2f5adba8b7fd941ec7e33ac6f0e81daef37194c37f968b7710c0ed74577697be530be4a0f450ab6f298d89c8709cd4ef3b6571c906fde89d14de69250ebad3f656e8f5bb33c16c7079ad4e394604f16716edb8f476e32322d4c3a1545ccce8ef94ee317938cfffce2330d7320b6f51a29966c4da36b2284cdaee154f)))))
(br 111
(br 113
(pk 5 27 0x6b9fbce797980814628fb44350c5e2946ec79c444a64d6927e3fc12f8deb70fc5ad7)
(br 125
(pk 6 21 0x13c2d6824bab5a66f88a509354aac71fdba056646b1d5ea48d68233814bb1da3e3fa89346f)
(br 179
(pk 7 24 0x9c92363cab6d664d32f31e3a17828d38bdc9df282a926b695b8ffff1adde91c5ed75b93e7cff27fc9c1cab97d2392e056d7fd990ef599492d7c67d4fc7fcff5e551d5dcde6649f7589d1f3d01)
(br 165
(pk 6 21 0x248ee8d7a2711c6e23c9f0a92ac926ac2396ef3be6dbbabf86a776b054746b9fd687cbb8fcef5eb32270aee89a234fdcc77865f)
(pk 9 35 0x3bc523d92235304c6a716eb32395eb1c5e109fde5be27b13854ae79e9e635cb58ecbb7fc455fc9ad73e4ff896ef176e846d78f0d53fe047c999151d1dc3706ff225bfe7bc99e63b279bc3523664a2c763dba0b0a8f63732cd86ac2927ff1e2f1113b1c7251664f64f0af5ad3280ca87a3f6b587415f309addbf91db5dbb5a4f82e358d72599611394efa3bbf9c98ddb5dbb5b2a2572ffcdbd4be1b51d688b744a6b29a542a713d89cdef3e1cea3b2789e8c4783a2a710dfba12d3c4795cf6710191c52531cb1c56dea889e7f111384fff664bfd6230d43dc28bbaddef36382d2a7b2880f3d4f11b58d794ffdc9d6bfd6b33c605308cec9bbc3a271fd2a157fe18168fbbda47f79c8d0c6b1bc543b5702cfc19e4b6b1ade6b4bb0ed37ff2e7458e22536b8771bbce6b817519f5f664ad9fa1db9b407c169b6b45c8b77caf397b930d057a8eb944ebeb686acec9995356e1e613589db57c3fb1e771d3cebd0d0e91ace92cc857adba651aedc9f2988a482bd4960f26c15ba35ed30bb869e8a24ae117f18c79de1eb9f41563c6f2b46bcc3d0222e325de72b7a9ec159f8bc4ecc94cbe4f55)))))
(br 122
(pk 4 8 0xc20fd6b0ed31875ded28283)
(br 155
(br 95
(pk 9 28 0xcb0f026d6469d539df5aa33428d766252784f0f6e6b6dd1de4736f2775a546b8d81e2209c924cd81e8d2a07b26dfdd646423b99de793ad6f2f8c6b22d3e2adcd713cb69d5bb6f9b8c1f57f19ceec98b3d7352a94a8d5c64faf49e1b006d77a954c30b3073abbc2b1e138c6da75c609b4abfa192e07938528e48ef239ec14a3b7134b392b614ee90c2fbbf531826b91396fac237763c4e5b8220c9338eee3491aa55ba533da09251c591b894ff2d89c67611de2ef4ecad778efb796d36f8a1a55722ac6c4789cc67fbced23a056c635d4fea572d9adde559e89f0369d01a54ab79e9906c8f626d48ef8b0a00ce59b5e7b789f85dff11bc8368b0c8aae5b95d8c27fa95dde7a055c81da4ff1506c4509c20d9af547cebdedd35836b6f300f858db5a43d1d2b83b8f03d7c8676b73e8e3d713d858db99e492763d137ce006362a06c2b5a3a5324c183)
(br 87
(pk 8 25 0x2d06cbd0d61f31e120c6f5c9e030d935686c9f42cd8acee572ecad0223864b0ad8f68ad9bef0ef6df5a633e76936872ec07cf5cbce82256b42a3bb6ede61b72fae4030b6482ab7616bb189e6638cef5abd498646fa2f3a0fa985ec6341ba8294de6d2009178f4a97c1bb4c0746c3b5c5aeb86ef3d8bc2ad22727c24eba490f46e049ae83a554e499f919a321bc22779c5a6116bf96ef1f5054756e7d)
(pk 9 25 0x36bd1f51a54622bb196e926329c5fd32cf8f6e93b6e052a8df5218f47c39b0f8c635adc5e4b6883eb5fe8f936a395c872580a335a31460dc31f4f979cc7b42fae5bac7b441f5b8540fadeada3f0b4b65724d726b47c258f31c115b24e39b04c6691cf92bbacb71538dffde04d98bcaedd415ebbd24ecf205bd505be6b6eb44ea2a793ff48d60ccd3464f95c9b5a365f5c8ceef693c8ed07cc24f56d0f2f5ac6b5995a1e8c86a663dde7649852addd5c88b3eaf8258b1ddb95ac2292fe8966ef4dbcb7921a6d8c865f5ee93a83c5e2968af60bb846bd697507ae46dd609b8c4edd3c8d6ee3b1d02a35889271eff59c45875acb9886519d647e7d6bceea22f1e6d83d6aadcbb1496c5d3ae94b388bac5249bb82af235de94c6b1998dd53da43e9af757283141b568d32d12347cd85a3a5cde96ebe491fb1eea493b83)))
(br 167
(pk 6 29 0x1c8fb4e9564de69366ccb09ec872572a6db43655a3ef39be63419fed72dc43c942a0a2d9904c7f094f22d25ac68f5d6af)
(br 171
(pk 8 30 0x27ba9c9583e3b0ef1cab4535842ea4f45d498e7f0589fb51f1a8d4d8535e15deb08c263fcc131a572f5e58e3fb453e3a8778f45af585153623c6c29e67989fd4d6af5e8d7435523b07eb55612351f6d4d2b44b35927ac1eea9b06ebc1d3504c47a3eb508d6395519d55e57ed75d078d4672a8ec6fb5aceb9ef1ac59f599f2d83d7a175e7b6f1fc04336b57a6d1f1aa746b0b1843a4234da1471a28d4f1d8d6b44f45be80b0f79a3567cf2fac27956d68f94d3a0f1a908d6ebff88d555e4ddeb4bae508dcab078d4d842d69e56f5d2b5551f28b4bccf5047d)
(br 159
(pk 8 25 0xca09a9c4e16cec7d32ca76f8424a46077992d81e103f1db43986dd02b955af394d061f619164c7565159d3ac924a79c2393e28662db6a7ddec4c4ed22b32a68ced34191a9d051f2dd4dac923d550aa8d36d6ef157a90eccc20313bd77439c71aece359fc1a55c9ad69309ad8c358fe0da60dadd3a8a7979da55c55a794c0a0346c47e600e6ccf77a4d6836c6309be098bda665a2dbaa7b7ea08e50eeecb7531ad4f3a498324a7b48a937040d5b492bbbcf3651d613b0ac2a4f358b6c28c92278aa554f9912cd723924d6aa9d29b4a0edd7)
(pk 9 25 0x1fe7fce7dc8f921911e5704d258c63d70f3a40661e32dfcf1fe251b9c70611fde31ed35e1a6c04ee7d475ce9934f92d431408e00dfeafef3c39615aa7f31a1a37ea01c8293d57243d98975fc1b93e8dde7c5c5dbaa18ff0199c633cf8bf96450fe1ff6f3a8708287a98de728fb40186a7f439ff833cf0c6cb31b25ed318f909f30b63718ebfba8370c0f0dffdd6318d67b31c8e152dc518de65b75bbd151bbaff21875f8de58d75fcb623c6a3f0d636426b9af6621f3c359c85774d738c31b5de607158a78dde1e1d451b75de8266103c2dbd1b2da29b6357584a1d78c6dd3d0542b9fc3a01f43b5848843c562739f1ebd132596cdb2ad0a1c9a9c77a04e374de504e8dbfb9737c1336c66ffbcb0fdd63d450d62f3236c2937d18872d4dbbdff32891ad478730d16099de7add935a53)))))))))))
(br 120
(br 122
(br 166
(br 222
(pk 8 25 0x158bca35718c5a4cfa54cb5b96ba3d7e5f11b1c47e4e9169514acc7ff8a28565cab0dc6538d8abc9e5f32aad5ab201b98df8366f865aa197c422f07f48cf22e4ba942df219f45f56e5f7ec35b02a627578745acd6511c1f69c7b6c0dcdb125dbf1b25052db2f81937c7d4186e353127c1425aba884f7e759d8707c310d8153aa7344defacc9f15a141f535965691cb5420a43e79d22618d522b06e23b2ac81f9d3e5f1428feef86f12bab2f9be02868b655963cbf90dfc9c60a9d34b4ef883e0f3e27d2c576176673981bd92fe239d4bf9e7eac9d152211756c78bd167b10abceb9351)
(br 198
(pk 8 22 0x6b1eed405d58e6fe8ef5e7b87cb37ead45e77c225ffa8575a3dc6c570622265f927756ad2ad872582df21bdd4be4382cf3a9deeaf5f9df016ecd62ffd5b455a2f07d07a109cefb48bf847422bb235a2abd17753be2f2dad507947f8da554e73cbed2967d40a0bfd298b3d36a65c3934fd751bdee5fc1b7bf9c78a59fa5606f64f7011f8e6e861819e1bab296abb3be65758c8dbab06dee1f218105db25921c0afd33dbb3ae54b1e7b52acf17eac86787e8f06c1bea38eedd5bf4ab0132d92f2d5ee560db4a7c5fbf4b6af38a2bab6d8fe028b25b1)
(br 104
(pk 4 8 0x12a559444495f392e29c5b1e1d)
(br 216
(pk 9 28 0x1a92d473756f7751fc4a5115acb480ff194cb939b6fde6ba80f8ce370bafcaa9b2e37df2efbe25ab1eb71df9d112d7e251592f95ed63aebce626f94769732847354c0d8e9df148959a85284be1537e2fe29adeeb25f6eccd450bf9c4c5b39e566d7c8a66da6425b159cbe73ce27b5783b3a4e58aac371a90e94564f12c7e285cf6f34561bb4bcf9f20fc581b18acd97d09e72bdb7a8943fc319cc4af18b6c489b5d0dc04871b60c8362a4b2f9477ff907cebb5a58e8436d7c31378081b94bcfdf81b95bb5e23be535103e31b20a365d65df18bce4b8fed4bcf89913a04ba0dd562c5df06e5606f169607d7545a0d6aad92e945642fc974152455e77f395639f79a1bb42ca0fe1c4b85128514233b420fd977962b42be2254ea9de79510f0e539f5e6afc85efd1f57243b130c587ca61c152d54bf932e932bc4d22a46532a5f55690e832ada43e259875aac4ab315787dd275950a9396157fa4b9e2d08faea13e97c5df30e4b06fd5805cb11c86caf72bdad1734ce67b75629da9766505015e241c470bfa96a56750f81f7bd68074853b1f39166b51da3f)
(br 64
(pk 0 0 0x0)
(br 180
(pk 8 21 0x5895d0fbbe489aa9b2e1f83f8b22e141b12f28e80fca1fd794eb118b6a0c0516860f11f39661f83b1945c4ba599cf19572ef87e968b428fd4bdb11c77db4ac39e311b0fdae84a75b2e73f4914bef38a58980bcfb765976b38b9d2a0174fc44b1118a18a562d105b4d9348b1f892e444d7e41ff9a0119f6f3142e36d88887e542a7665e32fe42e5fc5cf0c6576f46431d273cd25cf8e7812b990711c1bfe43f38a55e6a2c74b5558861b92ea2d2a15366756b145a7c33edb45a58b13125d9344ac37)
(pk 8 31 0x6d3ce86753cfb60d65d51b8dfaf4190eb525b1e86a647f75d3be3592ea2c8b21db67b39de74a9890c1b2bea95f9599564b33e7c965e24fc974f69539c2a5ae81b31259b622951d46fcf190dc876225e53abd083e0efaa93fd6a8bc328b29edb6ea7383e1c9c46f45b11b79aa9d2c69c72c65789226b24e98a9cf6308e0f9744c4a6daa94aaaca70f09c88439c88a74611ce76f9d4388e4ef8db354b18a6b4ee568566a715365c2a9430586e6243b10a93c40dd3ead41828511d952a562c5ee9625c356bf50632a5d9158da8b7c99f3112af88947f15ad4a3ee7889dfd3bef88fb95ae9b50c9673d6655aa927ce779d6444f10dc0fa2d549ce957c472d666bab2d08a9007cefd1f5d5875ee2b5939eb388e3f)))))))
(br 160
(pk 8 31 0x14dcd03e736cad59e11b117f2d426aa517ca07d9c2123cef813a7aa904ec494b1d480bf12cf59d653ea03dac09a9c10e26b1f43d354ca1b129df17ffe433dad2617e3ea1913314b973349314ed5059f20d390dfa0e094bb17f59da1568fe685aec96d16bc2737c3129df853b21e29efe1b34999478bb67cbf77c92e97f11eeb1d209b4ea450c66ca0f9ed5ab529f593d445922bf8501e576d3c43acadb343f12a10d84e1f28f03777ceaa6c38bf944e408f5058bf96d067326ae423ee079bca669b124c3a2765431f56be7144a6331c8bb252f34ad4726b350e6d37c442828356bab39afd9d)
(br 172
(br 161
(pk 8 26 0xf765f355497cfa5db474a18145b2bf5b69d644cf9ed1639f0d9fc7c62c3a46e7207c78676a37d97fa014f31e6f83e0b27f8cd38f71837e6b28bf997fa5721cbb07c164f814f1eba1fcced099404e331684b64393e0f94c9e33bdc0b067bf513c1b2bfe96dd5ef5a6841d3117f27aac3ef9ca3bf5ee8dc31dab57579fab02c873420ded831afdc7d51c7897f3cfd56a7302cbb0eb427cbdc2ffd58bb63da678988134f9d5f9c0a27fa809e1da2ad0f8f107f485fdfa3155d9)
(pk 8 30 0x4f8438e8bd3a3502e92b9a10facc86361c8a4cb4586715b4aeb36f80f812baac7899c39c6e17ddc5537a2abd3be717fac63ce6a90bfbdc0a51c2c1fc3865feafc838fd0ea2eeef397c8762364f029cd14cfa4fac827a5548ef87cd272daeb38a54af7e5aa1f1be234259b137a0dee3ea9972d9acab1cdd59a71e4e0d89ab3772fc1d0b8c33193e554afc81416558ee1f6d718cec395df1f4783e89f4a0d5ab17ebab6d0281fc395df11f85976847505dcb61b1780e7f2e5b0ed21df5909b8c3766a151ce257115d613344d6e5b13390269779f45a54054f18ea2ca66f8e58e7525f8e4c328b4a95d540a9d2c93be26220f1e2f8d63e80fead5fcb490c748b2de3cb93be85dcb8faad5975aa813e311777c4c7938ee33ff4bb3fdd40a3bdaac89df138d8e5))
(br 180
(br 146
(pk 7 20 0xd8bdcb1eb4a895067f9eed101758a7f4d28b14b750c96da6a7ead90cee0f0b28ef6697ba1d7877fd5bb6ac82cf63563d5e4b8258ab8be4482af27c960faca0dac689ad7db5fbd59fa5f15ebe74c78de7bad)
(pk 9 33 0x588c7b4adec4eb6af88e50a9e27ad4bbb33beeb162735d69e5e5af9c754f8313c1f0b2d49e0b39abe1a9f40f2239a73410fad60d4cb6a331cd4c7414defd748950673674b1af56bf43fa58d965c4dea625532c32141ccb54acc18a0afe9831fd40c1b2198a146665bdd3add26811566dca3f31ea64358bdca67baddc8d4ea730933169957a1359d4b986ddbcfa1472ca1f9ac6abb21ba94c6add35b42b919f449f3a83dbab96842cca654f2eccb0ea1abda1598de4fb4473734fd04cab0d93eb91cc0eae750f96217cc7af9c1b7563cfa1d56236d101656d8635058ef84cb11882e1707c2539abb154bc730e5ac2517dcd3e873196850ddbc1d2167620fb69666245afbac35ca6d3ff50ba297bda95f5aeeeac0b50ffb9ee9e96af1fb457e44afd35d3cfa12fc859a1aa4f727cbb5ae901fd2354ab7f759dd54afc95e8eb14334487d49657f0b6907c47a8e62278957e5a104b5ed77e231fa212d7bdc257b3dcd4d67ba79a53eeac18df90b0c54cbf255d095612a5896ae1b80fe91541f02576568496578e996c4d30e23d9))
(pk 8 26 0x355939ad09479df2d8bc524bac5c76236f1e734ea366192a15525b61c0c8bf9a26e5ddd2a0eb4227879dcb62f1aa56084f556e6d08bd8f36c77a712ea25b344c3a9567c3de3c972227c975f0ac11c786e1b06ddc970eb0e4b2d856c325f27c5fe2c22ea7738e183aa215b6947974584e970dbb11cdd5bce511847d08d6c322fe5b5305eee1b0ea4713b1e3e52ee31117e55f135998b13a3cea5fc36734d6828b06c3e4899df55267df1d22f8d135b25d54a546bf889c945f34c9c5f64dd6831cdd5ad88b4253148b529f57ea886a055a53bab7c4b6838f3ab2ac510729c4e6ac4748259359520944a62e6ad3ba55ac29e92ba6855d549871f83cb6ad31ed25b1a8ea14be270f84c7ee3c6a82779d)))))
(br 115
(br 146
(br 162
(pk 8 27 0x2feb782274e904f68aea9d0d5f99edd9ef6627afe185fd5605157a28545838cc834ea09cf05935a2b3431dacb2b896e4a9ce2af29d8f6582292ff7657e888bc10d12498a0141868d520df924aaceb2fe27209c7d71c9384ea5cb1f067438d786ac8595f0dd5989b99e7ecd2399655bded4eb00ee22fe678c5197560b26a75bb53a2eab22f0c6675b50dda28cd82dc0bdcff82aad132c66c9a293df117f57b09cf2fe4b1cd139e12030d3a8c8315f5a9cf57b0a8e91b41c12c70e583a88e7d88bfab53a330d57)
(br 166
(pk 7 23 0x2fc535e5f85806e21d59a2cbe58bba323331327a32d643455f5ee1d464b68b3d80c5c27390bfbe2399510a6233ae405b45fc681b95618c31f8636a6d274c45fc3bd455a146665a544ab32dcd96a12ebab339eda29249cf22ebeda9b8637c9c712fe5b42e91ad6af74db6c471c75e8b2373951)
(br 174
(pk 8 21 0x4107a397f65af0182498a4df7bd52393e403d407b10bf81c6807130b9a31913d5e1be135eab14ac41a8bbab39570e4d7161ec7cd1dcbaac341319834e51656c301e7e4ebea8ced076af6601dbe1a0d82338ff7501bf46e3dc1e3217f6db4412ab4580f66aa368db51ee3982b11ee0b825b6517f45d540b7b2fed4eba8a7bea1bcf7eb3a7b99a63e2e272dbab46452be5af9a6d58877f6c1558ec6f8d62feab01af02c36ebc4c3310ab6b4305869cf3c44ab35acd8db0c7733fa93ce29d415789d86e7a323ba289ce2f8b6abc9e2f4ea0f5d2de9)
(pk 8 26 0x34475125517363cf3e661a415b5f7c514c996e548a04317b12e8b00e57582b57568618859e47ced3ac9c351b9efca89482be57099a7e29e27be26df1865c131dd6c99ec66955aaf8135b7c4ab51066df10517c6eac165b0ec6e5f32da45b513b956d6ad093e32ad0cd3d674244da2617ec46fd795f0cc4638935aa9050f9f04b3e2aca95ef618ce85f5524fa85cc8531075a845d05263beaaeacc4aa6159aa23ccb450e8cd6a34773dabcafeb069c9478203c64a391e33da01fac3a658ccef8e56a88e039392b877f3663fc772faa827aa184b5e35b9e04d8f1931e75b56ba44990463dac6f49ab404667b4e9a43779f33e12db639c40eb1570d6b1eb00b2c161cff55205c304838dfdaf6bab0c504271e35b6ac5ecc0c633ab555dfa6c4e8c7a96cd61a4f3b97f))))
(br 162
(br 119
(pk 5 17 0x6295f74658f3d8ea977e5fa2e4a23a4732c954e8fd1709cf17f0c54431288380eab)
(br 161
(pk 8 28 0x63edd8f8f33da5ef99612bea477191764b3d704c77b0598e225263bad261119d65d6039ccf60b7116f17039f26feed931a9c7d385748be3c471cc73348ebe877d2fd663a1b7cc7658bd7c7c8e72a97c44249aeb064db01986a75b05b838f8a255164b6d719b68b8f31e952217f6f82fab16d4e038a4b2e079553e3cc3bab1348ee5ccb5f59416da2f19af804eafdc161265b6e6c0920b9738b4e3a5dbf9678c5ff349338ce604e397827733e5e78bedf437568a9502a45e6fdb82d15cf5e17dc7b9eb43108874bfa376fe88e8b1995665b8d4e5f25e1)
(pk 8 37 0xc413e5d3f565f3e815142d109ccc1669710c44e674645f7ba7416b1388ce75125b57b6cea5caff482fe23cb31f0c679285df173c3e873fa53a0b09789a47d3b3dd260ce62eac69255609438307eb32f850e106c473df0e156620243b309750d1ce927d447ca5f8edee22ca1a7be0516e5dd764b25b3769ec797d161a967b9171acab719d064d69a7416094b820116cdf2fc324d870fd19096ff3612c3536877c52ab233da189ce830fd8743652ac168b5689d11d558e2a92d4e61f77566efa9bb2ad912709b667b1d042a331484a9d14be9d259571e8332cd8c262498ced12c7dd12f1c50cbe2239e092c86e6ba868abe6b1cbf87d7ba0d3a33568bf92d5c36b44bd1be3da519c93114e97d7e832695dee1ab917f2761956dd9555a0e79)))
(br 106
(br 180
(pk 8 22 0x1d35abcbe4f6539b0c03c9359f56a6e65f4db3e8b63a6b2bd3f26bada5761873e30c9cb9e59988b539e3e8d8e7296d6de31f3e8b0e61527086b2f93c62b2eca4b04c7ac985ad6b192d4bc1caf809ad943643acd3a2f39d547380e39cde63f4a328db4462e79177fb68e6a7c322e3be39735546b39b65d59525ce3b5939aead13aa68fe8b465b4ae315f1cd1cd04c0eaa343b63e0868a6f53ab9d54b6bdf39acaf722e5b021bdad6514fa04cbe5e39c73afb68a473c3b5218a58e928a2f41af77)
(br 48
(pk 9 27 0x433e24939f0c7353f090ec9f227d881cc3d47d37f16cdb7bc932c131153bb81f70b6dcbbd8f65e29c6ed4b73b185ad455e459ae0802a38e738cb32826659ddac5eb2e05ce43f74289c1dc7308a98e07922e5ce5fcca6b27b9e63c02d673c4e9336010d8b7bdd9333c9edad2a6c0395cd22b1fa8d651b210ee7925acc40af52890e75ca7fb6ae6d4095118ac4e22539a854963ab9ee867600604f3fa8bf90ea399ed2806dce7b695c3640ce68850cbe22ed7948bdaac9f5be2d8b68b12b0af8e7a79677b17866c2a20da2cfe2fb0a4b2875c4c745d90e7e4e744493043fa7586bcc22243bdf72e1d179c53a834e61498a63b1e2a24f5456de3f8fa4f3fc876d38b28369b6a1292708cc37ad9ed4e2f0ab1d64e23b4100d19b9064288ed9654223c4c95d0bf52268e8c53a2755)
(pk 9 25 0x8a00ca2d34163a4a17606d60db51dfa844050306a869e54e7cb0303849033bafac457a8d91cf5afb8056b727b80b0947130c0245ee5cd2e49b6b4390cec5f0e595dd651444d6738bca21d458fe0ee10758f0bb69f4c725ccb2dafca745b63c35b9ece24f1388a9d164527ad44e099c8543b9f4725e1c8e8927d4324a74b539f0e99f0fc9db47384ea30f54dda855ee57028080e6d05621f9ece24f1153a2d3a3926f0add142a88e91d7e5f10e82719850771c9cfb1c3ac789ccaa2df12aa8607666fbdf4ce2bf2a390e1f5343e80373b1d242a394290e040df5b51062e50fb64ca76b92082ac4a71bdcd1cd26b69d40915448b83877b373abf8dbb1028e6e53ada8066c766db23186750cfee438ed622f17f4139a9b595f928a8e59e55c9340ae79735e18eeedf129340a59735d43a03a89b68baaf5d)))
(br 90
(pk 9 29 0x1cb1e75962852fc6b528a1cc88fe9649834def8a541a9e0d6b17cf2e6a740e12efc0473e23c5fd14874e96d8ead53a8f5e1e2ca96f89ac397945a9d3a5586efc92885497592d9c464d6c78bf8e7dbb1cd91624b7e425b393d3a6617c7b9cb5acc6f14a28fe4ac70ee4a740eb389091fac5b3b31f6e4a37bab6d3e9e6b9c59017344b5f5b86c06fcf2be9a3d3a2145ca5687ed624b1339599962427b9af7c0d8e4583f890a9396388b9c7625c5c12bf589bc73962852ddac42738f2c4beb9569961b688483861f1eb14984ae40e02f7258de1d8597c5fc698f31e39bf01451be0904d6255b996228aa75f57e5ff585ef773402b633e3b331cd853e85f32c94765b56b97454ea8e1273b775eee24afcec16c0ce6989d7989b5a748cb1d3a3935999cee23c82a438b2c496c0c88a28f6b9609af51cd1e2fee74a8b97161f89413d60111b9ce3cc7c13034d55699f3ca9f133ad898a8e73dd96a38bf87e250328b63c1c31ee753abf5223dd62fe0b1732e58943f179a915c751)
(br 161
(pk 0 0 0x0)
(br 104
(pk 0 0 0x0)
(br 118
(pk 6 27 0xb30aca5b920dd0602575f133e23d195970e8e7ccb132b371b136a466390a928b24a7157b69ac2a33038fce7)
(br 100
(pk 6 20 0xbf41e5189170dc012feac135a1c9df135f88f19acbd1f840e3f4900e4ef7091fc4ca18ccd61a156168cd97e73b0be29b6893424ab490dc643bc2ea5d60b)
(pk 9 29 0x1bf897925f2d9ad6e8b85ccf8221cd2f0badc5e4fdfc86227386adc966737ff34028fd27ab32a18139e3be58b2888fcc9ce8bc2799e49946223d5898ef8e36b3e3168a223fb7062ea3feac77dce360fce749756f107e77843939d24260c5be0e1ce722683df9ee6b2acf909157d5a1b6f0ea252a150eabc9b170d24c0a6b2fce5248370b02dc50e17b204e135b9717a2d058e39490aac92d7ecb0fa389d9ce555a91e04f25b219f08961cb287d4292a86ba85a2d6a59719d2c82ab68855e51b2be2384bb2c3b97750d90e040f4700dd6717a0c2f25d20efc095b6bf85ce792fe587248d876ab0770bd1cc39445f0874cf9cf30e962579a788fc076590b91f660fcca25d1c1b8eaeae7648e7c1ac996fe4cfe10c5e239e76d1039322fe2e2fcec8b38d2d7f846ba131f88f639d5c94643f85835853c638fc9930e04611fc36890445842785c54254307851be4f75599987d0623e839ac3eb9c6bc24e3b062c20527132cad145e188ac703ad4db42899612742e7fa182d56492d444d609863eb1f8c272579f33e23c4cd9885dbe2f339b051e2eb2e96d1491f4ab5a92619cd464c4eb84392655e9b39c161b77)))))))))
(br 171
(br 146
(pk 8 34 0x75432ec0e9b798d6ecaa5106f32715b4c9879162f08cb4f993b71799f37c136eb1dd64280f04faa1a9fcb14f6ebf7e65612f8a4a210a7d5a7230c32ec9f37dac29f514ecf8f1170a78da9385c6c768a9c9f9bb50a41edd2bb7327d3a55455396ca35e5aa3727cdbe6575918b294fa4be511cfb8869ebfb759ca64f4507bceb907d1979e8b268bc0fbcf085bc3bf455f49ec983f1e26a59a4be98806c383c1f4649379bcf27fb873946609a67f322f297d8198fb3466d4f325edfd475f76125a7cf307c0e521cb290326bce04f58629b22ec6a6cae1770d14668bb2812dd885339827579)
(br 106
(br 139
(pk 7 24 0x1bf8218abf1b4474a12bf132ffcf8bfc2d487986745f8dacce5cba14355a8fa6f90a1edd1665285bf19e7232dac13145dcec91c83d15d5a267c3aa7fe5b49f1cb5ca74b514d7e5f9ce13589f146cf257330755e85c268266aac41ba7552850e583989c959d153a1a84c671614fa836725fcbf326738e19609df93d67550e5041351)
(br 123
(pk 8 27 0x12a321f8c4b35f823bab038b9e2734bb75d1ff0a5ce9412be4f167721f39e19ff98675f38cc33966a6d08beaf8e42e8a51683a52d93c9a3619c3c310ff695cc22ccb3f3bf86f3dfc86c9e42b9a39f79c6834bb11979d77d4c0cefdc45ecc629b79f42a2d847f3515dfcd93dc363b27e50291a6a4580d141e532fb1c67269760bbf3c6c9af3ea5f98b971765edbd65b5ee13efc8a2e97f285ec744bab379a7cd7369594538fb5)
(br 163
(pk 6 18 0x9b39dfca180ae4f27c90c1c4faa8bf85e13090684c5d8f172e6a48e41ef3b6f6500fa872a2d359)
(br 119
(pk 8 23 0xe7bcc1d4eb2f39558ef2ee403178cb840e5d834ff470d66cf3ede655c84ca3f9e7c9ee9f4e944be0c4f117fc21a6f97c1d3fb6f31d3e63e52fc2604e6dcb98674f90b63c0b799e7e72698f39fdcf9593e8cf801e3eccc790b523921afa6ca225d7f1663dce53b6f46511d724586ecaafe1f9f234ecd64e706f4717fc231fcd3e39d6e7f0a7846941f3be425d8ff24e785c9b79f0e93e67d6e3f9cea7e5c5f35cd171e3395fe9de5885dcb2f32a1709f5)
(pk 8 27 0x9b410ed8f64d5e820f2afb8aa1d8bfd6197239cec47dcb91dd9737b440edc83f218d6de12a6abd07a973a118d91d6c90dd4e706aa9d96da23540de0dceda564cb60993f36618c5b5a255bf229c73a1e3ced159368b09c83f75027b95c4a040ea77961cbea40cf779baa2e9a3b4de3c42b73decedd34d7d14a6619f43b1037ba09f4bf904c7acb45d5ce3f81d44593e8e413134359301578fd4e36d54d40de73ebf1ca1565e70783e576de1be08c5e69b579d8fa1df5154094411c4931d7cdf11f7288584336f25c79ce53e109545b9f347abc37dc25c996c42b75c837dc885055edbcae3e944ec6aff0673e934e75bae55ed2944b6352f8d875432da6c34a25daceb917e3d5fee0b1aa2e5164659bdce42e175e6922fe0759b44161b3fd95cd6b)))))
(br 90
(pk 8 27 0xeca3d971ac44f31fee569bc0bb2593984fd9023bce92ca3b6d3e9723bb1d48e68e6b953ac476265b5c68c8fc7956a481d5e4a2c92df8821cd88ecbb39b641f038963ee84a763eb61485f30628cbfca233a2d8e0a15c9564f811c04e6b45655a1b2fe24c2562530133da2379b563ee4f049cc3439ab504347d51c2cb21fac5543939d4705bad256276a7039fe655c935a221023acbce73404349f2fe651b20866aa36c5fce456df84d8f2f5f5647d07afd9976e8e5950b1e3329e08e75740e09f1813d48730ae5c39eb048086b59e75106cffa115bc23a9c28d68ba3b63d05d63981da1790c7cf13)
(pk 9 27 0xad30eda8b45ec92cb3d4b962539abf0976709d45ead1b0046ec5660aba11a517baccecc3e61f47353b1e25288e76b0267f1db6f58cd83bd08396b5bf7995ccd74c4223b4319e52fc8b944ab38e4fa65559e2a398e0fc5b9712ce38a3972e2522c5b1d4e61334179b6c3129de7c4a72131046bdcfe0befdbfb8c340466dd873050d5af31f5cbed4d84af30a5683b843ed91dbccbf82c7ce193c05b43f39ad113ce655df839c30f897e719cf3b50c7ad5a793c47d4d8382fb90756d1516288366ccdc619626cea64be05dc7fe5b42f1b11156c437c1738940584d9363ab5cb85d35b8ccb20a88e62fe4f2097ec9c89b0dac4240cb9c41c714d9258bf83c4a8b85c6581c5fc1e4feb1ceb15abdc5fccfb1318f9832ce58e894a84c3232ddf1c92e8bc29f6fecba903e3e8ecea2139ab1011f6190d2de712c9))))
(br 101
(br 123
(pk 9 26 0x79363919a4771bac969e7392a0f6d1ca2cb58a22150cf7ef3c22fa0a2e9bf2cc222f6ba7131a53d7e024b63c2984e7434d8e81e8a8271b381fe1695f954d42ff4da9a56caa4b2f1c642e9e1ce10a875a46c4271da8550f5ab73109aa140fe2b5271414649685da45edd4c924f5fda8ccf16ec3c9a12d0b1d870124c3a5b0297655298be4f87993cf6934e84beae5ad931cac39452992ccb2799a2ed1653251163915bb92eb1e61eb5278a96a610e9c8480afa2559b1c7e158429f0479c95514dce59694e749032bf5ab09a8032fd775e2bd8ebea49ecad23b48fe8b34879ce1ce10fe6abe0107831555be3cbe82d0e67a8055d9872fdce667ce19ed1b92a5343bac3948e86be21e1efc8f12516e485fc3878b7866a6852ccc95d6f5e2998454153575abce72dda57d99ea5795c56ccbc103f45d0e2b19a238669641e654703f3621fcc24c75719d5645bab6f09553b)
(br 119
(pk 8 19 0x6edee1cfa6c7bdc374b59450a2ce73e983ebfea07ce70d836b31bd2b24b1586e99a7b51b8d73625fdc6b3f9457c2ce62517bb4536f3add73a68b90e55bcf327b8d54c31e923569fbb768ba45e8dc6b2cd7cf73fa29ce079a8bd992717e146ec53d38f28f5cbaa297f09f41524d990b2542a8a26c6c575a1c9fc1bbf36ff39cef32a8179916ae3c8a6fbe2f763ce7bf6122f0f49475aa45c260b2ff54f)
(pk 9 27 0x123f69c21e5cd861f43b1fb492cbb2fc3c5355254743b150ee0dd71e17e7d0a93d078f0ec117e76ae29b58d62d9f5e74282c872ee6c3b4125baa0ce699e0f2ae643eb4b7310b682d0aea5f41bce350fad663c3d04769a75129f4a7a524ae9b1cf053a512a9057c579515f8d5a63c2a82e34d94c6fcaab4aa4e2bf597f5e1f43ef98f3c7a0977a43b790787dea5575abf3259735039f4b5292eba7d13839f4b133ee146e9b3ce3dac5f28c19d5cd086e6f1947b7311e6f814be09b1e9b42b3261ea5528b4a7fb81ff516e8251c7ec24e7d1244b1f9f405ac1fe84e3d485328c107e64dacc9980157b582caa5ddcb0e3337c450aeaf23ac5f28934f11ab338729863b45fc5e7d090157054a2ea3339d855e792f87dccfb93c6b0f255c3ab89e960217dca377b9478526b335a2f9e6181520b33d56e91c07f332a4282b69f4094a7473edf8a6d66d3303ca62557279e71e5695c0a870764af1ecf32f92fdd6751c9a439d9acac1e599ad4f15bac5)))
(br 111
(pk 0 0 0x0)
(br 94
(br 106
(pk 9 35 0x1ab130a7b1f0c1e0d2d6e9ac3932d7e61fe4dd7381d8ef3c53c7da8bb2f1ceaa0d751777362a7694ff36db99c5f17962579c677505abe187f19c84c2351aa10abdcd17b743931fd43d3600e74052d410b5ac5389d720bc22900c537159d16f88a61e58cd884f645c5128109be9e758e079c962e76e8c2a60f28f1ab59625e07b09fc9d39cbf878f3ab1edd1cd72f3bdd3be7da97eaa3a299c4ef8cc47b4d2389504723df1e37a0dfb74f76b11490d2b97cfa5a9ac3353753cd73984b49e572fa897239834f3c2f3d88739d309296777c39d78f3c2af0f1856277ed4d459c3cb4b11a978863774072bb45cb47f45f54e81de630f52c6fed58e5b39abe5f8a70f1e5f873acf0d8f0917e14f1cd2d45d87f54d412d5545ac31cc1ed629b88be7d03fda85097d04ff21de6734e23ecd89e39c4473d544ae0d2b8168db87f34d7d14bf6b59cb592d0848896a2a69ce96d043a09fd43cd673156bc6a1ccde69b1c3a3917a6f1e2f81757c6b6a7d0549ee688ba9c6f0ba67c737bed0855143c45674138abc35a55c9e74f0e96c6b6216a88096b0c5127b9cb13a8d1a82cd29730ce64301713ddac5e16a89623547d3dd638fc2df)
(br 90
(pk 6 18 0xfbcfa163a8a2c2abf3be338952478805b1e3531cdf148ef3e77cdf6382c4ae60c5fc661af3)
(br 194
(pk 9 28 0x20d271e1c9a8733e9cd451078c4af2cf61fa7906006e3734e72e6bce62d05befd589686352a37d7d8f14c8b8fcfa5785f87ee7b0d9245a29ce532cc8a18e52bd54700ba935060fb2c09176bf2726fe8899d52c7e0dd471c5961a925b86ae4be7542e671cbcb860b6492d89a6831c7670ed4498f7c7f0c5eb2e607a126418b59c515a6eac33da92d4704c3da606b1789d472864dad0cb57c1ba8cb3ead5a14a8953e3301b0d625f53894e71df711f4723f00b424f85fd46709fd0a756a1e6643a383f073e8786120b750b6e777d960ff0c425f1abcf0289907926ea751fd5fd3b6ad084c1acd254f6a0537c62dcc349af70cee69764f8062217c88d511d26c4ea924a10b8873125c8683cbe160dd09d52c7d08f5619c34164da3c2e5b86bab24c834f977b7cf84539bef38888f132250157b449f0d0fd8fd58d4256b5a25fa7639ce924fda85e5368e3c07a4f567316a1f88897dd6e8a823563855b6c4d0ab556187ab5ac2e16756da7d0e6a712a2e12223e984fe5303abc6a69b7725ba4f0fd8e5a8a8360967efd45bace92d16b7bb1eb1839b)
(pk 9 35 0x1e23be3a2f83c73ea4c7a8cd8f12fe67c4abf16c6b2c5ce67c2ba924722354ea2b32e19a5c22ae861923c349e5f6ecf1455a9ad72b163d12e99f1ce24d4f6e4d91145be9d10736d637c8a44fa165d06d0cda7e491317f79a73d721f9cb14cfa79d4447ac474ce54f39283b7e79c73b2d7ed08d5dfc31673abd471a9adba1fafc5bcf103a74aa5cb33e92ead548e8277d143a08f118b5f8aaa10bf6a3575651c70b3ce99ca116ebf12b751666c7088bc877396e2a7578f3dde73abcfd5873cd8d36e3d72b56f84a4dc5a557f23896ea35412ad8f9f12c6b2ba555b9653afc74a851666c788f578d5ba820e6ad0d755a998ab6277c33c799f5fb9c4b898398755a4f63d15ce32c944984e73f8c794ec7cd8ea8e22264d74c273aba353376241dc8b177d961cb5f88e65caa1320f17afcc2a2d0a50b130fdb5fc956540e8c8a31626ccc3aa84b1c707448ffc639ca381997d8b77a8890e2fcd8b8d7e658bfb1f422541f3ab46589390bf222b2f844a1509416858ee323c72629f49))))
(br 185
(br 73
(pk 9 28 0x9d5aa9bcce70da4379f70973241337c455ecc887d48647f48e02d0a6d5e73a7839a9ad80fb9125393cac53821bc9e221239b584e1a8470a7d71e6653c95535cb2eafa1d078ac6ddaab71778f27484536a02125b35a0ee603cb634b45d8e6e681e0bad06fd127978560f8fed0b48481405a22d2db32af114135a895c3e5341a27da89e560c5376be6029f4721e0796f06da840b499bb1cad41f57a6cbc538acbf4404f5c21bcacd75fc1af105624cc81cc4bf984f3b5f39d49b4f98f2b2502ceba117f093a958b4eb6a5b57a88166849f0324b5b9f3841351c8b2fe2de2503ea2021f81c4f2b63c5e79fa27916b88ad2b6855fab219e74f10b0ce6430534d7f16f179b40839d7625721c9084be719ad482535af99e7a48b9975770c47a8e215f5664665726fcfabb1)
(br 104
(pk 0 0 0x0)
(br 80
(pk 8 31 0x2e1ab55fd3a4b28b4427f9d3b4c9a15dcbcf51cf10fc0f6a2212d080461c9f5ce856a73c2cd3afe5ce898e24b51aa381c97d589e9b053ab685cd14456f24d9cc51570bb05894e6020717814f3f560f27d5a2b3c86938a2b55c83d25050c371e684b49bb10eac9c88f6a09436e677c6b442a5e64b61f08241ca3c12071cb768324cb578534ead7ab6881736dd1130e3c531a5541cc984949b26f42661c8b4aaf3435abad1645f3265b1ceac8afcb592af412b1476670bac7f1cb1cefabce741538e6a207ef3f9a8e9a2d52b049dfcc93dd59ce851988d8f515e4a1ce4fb902b26f3bac36e9545357388730b358fa2d289b9a189e9da71bf9958b1cd3738bca36a5aa19471e0d5c8b40e9)
(pk 8 27 0x75661c123993e11982534b7f3a0b74c38f0fb36cc98f39c9c2a4f5381dbb533be0f04c66c71854f32254121cd8e7af3ab23627530f56d25a75622bf6ea0a749aaf2ff69e4ac0e6c78942aa743ea45899eca62d3ab73abdba3ea0b4a884ed60db4ec5917bf757dcb1c9ac39a8a23a322ecb409a7c4fa58fb6a1369ef3024d3cd6cf113742d733cc3e757e7abf8de6b21da67900dca1d6812055cb51ade7d5ab5d4c2d0984e4b56b258ad8f2d6b5e67567d57b321e820a82a4b360d58630b8c9d993af565895b1e58ad44a9e09873588930b9c4f63cfe9b4135a98d))))
(br 192
(br 80
(br 146
(pk 8 30 0xf307c2d8fb5029e2af25ac40e2fd5e2986559547279e125a093416d2badd5944ec9f0916d7bcd8e827cac42a9dbcd0e4bf928b3218a79bb270696a8eb5038729f13e0bbeef30f85537ce81fd8bce04873622d113c2c20e66c50d7e0b694bb0d638350ebd8f111ca7584a2240b3cd3e9a0450bbac3f4afb8693eb10598a8eb57f2498493d11c1f28bcc0fd5f5154a2eb57b752536788944b0b3ced49e75392d8eeb4ae0d79)
(pk 9 31 0x1eecc9cd2693cabd562044e73ef535ad41f68f56788b179f53c6181cf1bd4fa2d27954f7b53c5626113a173c47f870a61ad1c83eac73319418f73e8bfc2dd41569eea79900aeb8535068630f5379ee7ba5b1e14eaec41f68e84f306b76825307fa8de4d58a327887e4c9856286ab085fa83eeac9e8e7ba190b97f87a83e09f39e62a46726e14c24c90ee4c2f1399e63e9d5f9ccc5363d3a02ad1a93c730e8ccadb557ac5a12ab47aafc1f41b1c1424ef34f807a0e666c5d8627d494307c4f9bd5a43b51c9d5aad0621a0d5a352ada185dacea833988fc325d37ce71aafcae956436d8e5b1c92ee849b23d0a667e288e6652c122a4c765bce39f1d06db59ce4ecc8e4a3c47bbe26c9f7c49683c26661f304d1c2cf72d7ab753330a55073c83163c2b420f8482d2424f512397f22aa7c55832ac38e1a386ac24f8fb36430b30f567913416ad27c9657f5607d09386233f33b03de639571bb10f336e43c7afa21738b4db5392c33b1f0453312087b747f1c95eae223bf6a6b27a88625725))
(br 117
(pk 5 13 0x2472253c41f17736da79b68d7a22525ae6d45d9d9e69a6d867904a6d992ab450f4257)
(pk 9 35 0x86863107e1f1c8d21a692c860a8c87f1282762de1f7cf27c550f19c4a2f2c511c6a4b07c73f381ff71e634723535976f243510fa0451d1279cd3033ce66eb45b1d257ed49a1cca141f19c4ad11df5600f623127c375656589694e128c46954661d97f4eccb6c0fc47156fa8cbce3f97fbb011abccc292eb129178653639ce85219d8d5a11243f3219fce0f8cec4d37567d3abd10ac7704eac2e78f128faf44c7f4136c3eb42250f3cbcd0a35137cfee1bdcd308932b0d19bcd0d3cc793d4463891d8d45e821a33289697e2a83cec9e09c2950ee18e40f51129e70af39cfa9a1138ac51684d69f12856d0989e439c30ac69d5cd3dd4c2c2889ff3399cd58a145a21f090cc768532b059474903f1e3030fa8f0c8899f26ba431a79ff9447c215ea46614f0a4c2999435586f63d4fa279ed36a581bfb84e29959453e15bc4299583da8f786eab51f5a94290cc45daac161d82fcc39ad505e7b473e84a381cfe5112b1c66178de39ce6eada93abbe0779b1cd0d8894569f1ceaf288fc5af564f00b630c6a511f5073242e0f956316854e5b411cc66c739cc713a7d0a1bc9e3f7bac511c8f9b14dd5883a13b689cd1689456b157)))
(br 127
(pk 7 28 0xac9bc701515cafc4a3951c9a237392bea330c70e559e212d88a2253b3cad4b512abde73c4726b3c8c45634cc8087c2ec6c29d41fd13ce2b2ecd6391fcf113ad4f311c2b5a21b990fc4a59e728ac4762b61d0a335a9e2559760f9c4d67985c7512022d45a5572715aa1562d10d159ac4a3b1fc1cad57)
(pk 9 31 0x94725f39caff8f1a9b6649e75f33c9acbf3b2b3c4f2221ab9d5e1da68252c3b314d8351aa6cc9ad67278761f862bf9dc195c05a203d3d365ad081ee68358f39c6602d16649e1dcd866f25741b426bad0be391bd6a350e5765312abc7fea73bce734b64d07255ea4b3b0a65f12f36645622c392c2b093115e256c27351761f42877a70c29c325937421d99972ae15810ec7287064319cd97e73a7d894418b32124e9397eefbce4d2888f54471990c5a29c6da8c748bc044fe890d3a4fb1e5b1d944a6227135f99cd3ac192da1c20de3b63f492cae02d114fa8c45e419b04e64a2d09f4d20203e27011c9df851997fa708bb0dc229f2584f8e072bb440f121a6fceebcd2a21844a8b765539a0c43e0905096c62936ec314f6f30978737ae890d56d0823d451121e3ae383c66eb4ab0874c24ed0a7c45c4ad60c61f084945c45aa89f4f3b4bc4ae09697934d8e64c2d33673))))))))))
(br 123
(br 162
(br 115
(br 146
(pk 8 22 0xaeb238c945651899f13ce7b08c48d1667adc595fbf862d99e86beb267b278b6be01afce90f564b4ddd38e202ad42b0add8f2796eb78d3150e6d2b6ed2276ed360273b0996b38752ab97191a2a9d5b5e2b9e593c4b7318b08274f73acea73af1c3a43c7a2d2a6bc5411ab38e50d5581aab69535e2bab3dabca5851b9e265a152a7b7596d7caf4f24d875687e55809ab53999646286d2ad2571ec600291dd6cb4a072d923fb8378213c69d7cb9ee4923ba8f11f993f773a9ceb5f1267c6ac1a62c63355)
(pk 9 28 0x3558243a2cd5b1ef739e07691b45481916a3e6ad56ca9d14b6f71c6e7ca5733e07074143a5196eb29e1cf47d1719ec83396eff4b8d4e8b0c094346a7459b114263d7f643a8b5a85181dc6d09b68aa7dfc5b4a9666d8ef2d672fce66dbdf53a2d7812aaf7ade0480d950ac3adcb68b39eaf559a4cc73d8cbe92219883f21988b5e693443079bd729e0c761aeacab22b4e2cbb5177c57e68e3890e48319267c3aaf5947efd7e58fd21a6f9d233f7ee78159b48ebf6d829116e60e35d73b9732c8c030fd64558537f2414dfc8e2fd6c2771da5f12106db0b77f5e6d9553c3450dc8f9efa4049a558be5b35e2b49965cb3e32acbaadf4739e7b8990ea554e0dcab01888689f64dcebc1a3f1268e4f2fa557e43444ab6db1829bf0a476b3c646e5d16272f87e78a6d95ab1a649c4f11329b39e6b8345ba4a3c7c9c93cb9a5b60fd8da90e8c6da1b84eab356661109cd3c7b76b3ae3966d8f1739ae97ec67baf9abd0e1))
(br 101
(pk 9 25 0x2e907d36ad591517310868c4d58d756ac8ab48159b010ff4257afa2cd3661be66bf582ad7490294d64355ee348e025795ab8d0a55255d06ad1aa6c7765c15342af7e48341594d9aea6468df6833a1d1b80bac34db5a055971d1c572bf49a7cd36e7879e8435b99c4afaeb3a37356822b2310ca0ba9b49ee28c739a4a0cbe9b24d668a6adee245da2e06c509ebd6d8e22e1c797e8aaf1531f2453050a646af5f56f761abc780b1dbb495796dc45beb9115f6e6a4521c844653eb147c39479b59b1cae461aa1da11598f032a356236445b561ad2b48ece661d7e19a54920e84d0bce29cf2ff52cc66a2ed0e8ce8fa6d0dd427dfb9e1cdafe6279a81f952cd8ef88261993a4a23a3279cd84ee78a9b7ac27dfb0a6d7cd5da9152a13fc6214333e4e0f03cb65335aa38c404d41d3301e6b6a458489ec8bf45532da7873356710cf7e3303ecd16bc53455696cdf925f1155de627c918feab2ad7b96c497cac8b3b09c6ba155)
(br 87
(br 206
(pk 7 21 0x2405665982413b27f420c40e27a905ab33e630d5a98ecb6952315455dbefcd0c5598f8aa95b0e8bf3083c7a19bf33194dbb2aacbe26d89c1379ce783e78acc540eebfccccc282126bd903a9d5e36fcd17497e5a20a2ceda44ed3719e2b3234530abd641463398f3bf39e1f9e2273327dd5848d0b436d4692701189ae868561b877f161d36092d2ad6ae7)
(pk 9 29 0x1175f90d6d318094c677e65acc27d98b6b90517a402d36d0dc20543e6c82e0ef7f552714ed4551562d0536be57e38e2e71d449afe65338bab79d5a3b3186ad536d2c72b1a119b5cf1c26be90ae08a62415ebe99a10a927b4c66da2d1580cd81ee25c9c7ab1c5375e6bd688beb6b1420bcc81b26a76a55abea2b5cae9545a0edcb63b550eb6e577c5e7b508ed5abe8098642a55e2a598093de702a0dc422a6f72ced0e634d3b522caae716a31545a334524b18e2af12a75c9c514ae5b31ab5655435d59ec632d1995937b58e1195b9cb757babf2c5d825ab2d9726659c983ea77ba6d4c13a9e842db52bc5af71ab29a2a9cf60fbab1695b68625913a15686ad4c77e20d541ac6c7199ce46272bfcda14da2cecb2d091a2ba80a2c8aa66849fdad3539997d70d5a8bfd72d3cdabc2412bcad1455dfce2950b5ce9b1984e076fe2dfa130e26f2c0759a33cc56d59171c5512e24346db1a2daec2337ba6d4c72ea68507be2dfd172796c66c761236ee9c936a3fe3))
(br 111
(pk 0 0 0x0)
(br 80
(pk 8 29 0x231c1901fa62bdcd094f8c0f678ea1e67ae71a3348d3cc032447c6153ce9c9b1d7962279f4d671ccd34f684bf0c461595349a77e7397c7314cd4d5b8def6a6840379aadd600a8578659749f72e1e22215f5a1d2710e9ce863dfd7e3412f968d590dc6bce31b6a66ac9316c616d3c31adeb93e2120f55b9cec7ad58ebf1a65a028d0680dee125779af357e92bdab219121af8bf86a6eacacd72794de5a8ebf39c4fc65631c8e31b7c636898746a3993e2294c01b1e054929f1895683ae793432caebac3abf128b27c9263e62ef5dee1ce24d138ff53cc070b53ef379f458a4ac9a098f814f3f71a96c7351c34ce38f1e0f0df396e535722d7e1f1d44ae584fb4f10f9e38310445161af739ca656a383e3179b69df4607af97e5fb555)
(pk 9 30 0x39713917243a7b464334f59c04d0b9cd7ad249588b5339dbbea7135c9f6a2dd392a1d0f1675b6d56afa1d436854e4f2d24e38dde93aaac114ce7462b53cb3e1af2ce168798c5282468b2a96707959c489b49e1b3668402e3d584dfb84b761ea77967b29bac66c70d14f42739a1bf03cd473d68576a5ab5631c315ec6d768466b5431245ac6c899aeb32e1d36cefa239ab27cc0de7d08cead21959cf091adf95e4e21973e11b5af368cd0b767391a496ce28b5f4673c55e4112732ffab14c426d8058c8716eb07da119b1c876a2d6d41ea1af72d302b26af56ac7e4636792652444c5bd1721d8e863390dab3cfa904490dc4558c9262c1bee6866cec1b60675cf6eb39caa1d27d5a6ad6da175109af6e8607a79c44fb514e9c5b04dfafa6d874710fc780ad4c145af880a555ac6630321f85d5c84b6ab5a4f8a2dc70a73cd5adb429539bae0cdb65331a795b6a2993dec2116877a84fd72e61b9c5db8e11e69e0f465b93ebc7c4d79b0f15b4a295f48c89ae5bafc6919a139aaa222138bac103cd087ead2ec344ea381d7d459cee34921979c9fc2afe57578add7ab8aff))))))
(br 174
(br 115
(br 96
(pk 9 27 0x165d4e74125d8e8ddd5888aa8b8f2d8b55e4f38993392ba30dec775afce239455e98f4f0de76af096078f98c312c5759c31b01c29c4d7e1b5f1dd1476626bfae65010a9450d8e5566d9b21e12f4039296d7a3f9ce6f9d8e2c325ec508470a299abb43be5c071a64d7e72459b2cc6cc2bd72e3f209c565d5a29b4e44ac7a33ad147a39a0e2d56b76eacb6b39ce9b2361d71183f0683826e364c5ecae5d669e227139cab451daa93914207599f25721ea47f1dc73e5fdd86f5f4db13f2ec980e7659d78b519067e284bf7e721ba472e38a08a564f631554f397771cf7e4627afe18f78f1c75c73baeec5b8a4313dc708b616a79c8b2e2b93bd79d623fcb967adfcc31886cf67bad9cb9c32bf4130eb8e57c5f63cdb1bd5e391697f7dd213d5483eb2b95666884975cb1c3797dce1aa7b59756d76157b4a28d2b)
(br 140
(pk 6 28 0x2b08ba3e3d7e026db7639e51bcd75f6b9b682291bd724ba397cff1e9cd79a86ad773cf258f434bf0bacba3200958b55ab2ef35a9419e20e05602379556ea0dc1fd928e62851d9f263)
(br 90
(pk 8 26 0x18f4314dfa37464c7c3168393b72f0ab396c66d486c37abc525f6ba28c45a833ae195ab4ec362b0a93cb62f46e1fa328631bd636de20c5bafb4eaf4c6d5f51c5fc65260dadca128f1c7810ed7e33f2c7cbd2fb5a5695d6a5676ba327631012b4acad866ba317f4d1f67c418da1828878f65b233d7ed319ed7f3db48c63bd450176f3be9014bfc7bac96598a81cc67b3f8ab56b2a19af8f34c5c86ff47c76b24b75babc7)
(br 60
(pk 7 22 0xd2bd69028b50b80d1da9759358c8769a0d644b1aea2f52da64d21c5bcee8301da2598936b3013c5a46224f6c328e828b1fc5e8f80926633935d8e8342e9b558c7e93fda60dd1b8ed875cac934050c351f75926072b)
(br 54
(pk 5 12 0x63b5669b2195bdc31070c40e3f0374755a171db494763)
(br 94
(pk 7 25 0x52393dcbd19f2a5accbe25bb82b0c1b5e19abcac250722e4ccb36433785fd72d47c4795996f89b6152dfc4cb86a82bd7499af87179aeee12e117d84ee664b12f135977a3db6fc23b3312190ed733bb0a17259c78e51c6a6db462836a40eab006bf6fe788f7497e150fda92ac62021ada7763)
(pk 9 39 0x121eb956255fa175980e862d0fd6615132d38506c7c0a1cd50c5e279ed73b755965198c75c1c6f57a2afad363d723d1de9591387ead657536c7c0463b32b98685c83b1a2e8fabe19a40e1a0286692198fcd7a3c366c54770d59f59ae1a8f80bad7ac2b2f0b97a710d6512b4cdb85b780a58d7d28fa192c4b5f9b49d17354cc4b1e86a6c15d735cb477eb0136c7d185f98f4b3d142a7892d5a1a02272347db4e4fe55647cf71747af3d5a734c25a6d1aea4d92d5eeb5fe549849e556b1e5c8d42e57336aac7624ec95bd4d786d37f203c7c9917e86dbc5ab9d2390d6fe09b0e78809268f95cdc6265d65595d1c3b1b47e85db7b4c768f9896f0ad7701f08e565a7b5951f19b3e00fa5d4355175ca1ac8f514344c95ce8ee324dd6027ba6d6456861ac66de9b4319d651724f29568f828eb7e2d1bd3f2265a942a17578548c0e1f8fead0175926392ad1fc7)))))))
(br 171
(br 140
(pk 7 21 0xb62b0179f3bec9856662501f132307d941364b3d623dac70d964da1a65e3c72c9a28c77e1b2d8bc7a0dd7655335c0106b6a1ae4c55dd6bf596bb1a8ef3c96120fb2a78a6f398ed42bacb1ad4b6463b3982146093b35)
(br 155
(pk 8 22 0xc26abeb1eeb295aa5f3090c30d7dc637347a63ec86be786a0485ad04b3c3d45cb95d8a76a5fb1a2d5e6fab4cd5e97c426ecd514c21fd4d22b318634bda1a40f263186bb5561ab1eb54425f1e97667b261a97ab55c2e44a2d5b0cd4b1ac8bc4c95ab263eb25c63299997229e3ecceb1294e15840d59acabdf99339d720d537bbcf18f4a31d9d2376c7c31092cc64d6134b5a83d43363e6c2b99b5212ab3b)
(pk 9 32 0xc7b9754590ac4c1f45dbb7be022f59066ad5b07f860661589ad5647bae0359f8f591e9d88789a154c1a5759398d2a77d067a50a12c4ca62f4f1a777d44fd2b6531cc96e3097517b760f5e8d519014179f0ae35c6822fc4c623629c5bf09e34b6ad1d873b23d5f4570f0dbab763316c9f8f45c9966ad45650d90a29e334908f5041e8b215156cbf33da10a2d93d4825d518e5d163f9b66364da9da574fe44a631fccb6a51647a4cf88c49285a4ccabc26d3081d4c535b0956a6cc3a4e77f210e38fc330b529bf1796c7a82f765532798d9322c9fd4ac8563894bd076357a2f335b7ebbce396506ef71e92cd74b99f5b34b9c02e24d2366912f51a5170f133ad93a95ad45bdabe094529e0f7962f79a14662b298bfd56a42b3dbb352b2768bd671bad05141e2f79edbc04b3d695619b1917088f1cb21a9e230ad8d6c4f2db1c6c3b9b1940fd5365bda33cc6dd9a876435b2f8bc7af3ce6976bd7507a0a2b1d95b7e90c65265b1dc6eb7bef717ae4d4e9657519c7a69bd2cb6d04e601caeab972dcbbad3692e96dd5662baef8ae664346044c7e4b15d312acdb25af)))
(br 192
(br 146
(pk 8 32 0x15e3199d04a85e194580aa8c67ab307cbb18e6d473cd2cf7612519f5a395aa795f94b938b1d9365116ed6aaf8601405944504f6aa3cca6aac66596c1fc78634f06cde970c60b14124b8530d6a7b4d8f514b453bf06f5ac8478f2ca7eb88b64cf69e82dd96dce5f86f1227b5d95eec78f7e67bca10fcf3c7129ce3d94d1aa96aaa462d72b9bcc73472fd5e63dbb37a2c30de10c30f85533a1a28554f1eb5d14cb5787e0524ce75a92ecd19cd501e245e4b99ef71bdbb12b5d0c45158e73968f6f763b5d15bb1c9ce2d57b355f227f5845bfbf384c2f36300f2d12ca1f8abe68be5cc205fa837abbcd06c75925cbb15dc2ca79cd9c4e76b98f86eb1c954ec7537895d673bddae390ffab)
(pk 9 32 0x707894f631076b6c7129edd5d7bcc3d94d1c531fa90963f852bc4685551cdd5b5cb6ad039320af120e8546a3c535757a20d5e713ce0eb55695d27234f2f4d42a839bd3894c9cab2dbab1209f39cec788e29df5aa1413644ce4c6ed1f5b269e4d55aaadeb3a1889c56a82be92e5758e7b75b765b6a44a8539d668a5a41a146ab559b762579df85e89e139a83bc3273bad54556d8764aeac495e0fdd9c50ab22656a6f106ae9948aea967116a0c21e8eb30dafb46ed1a2859973e57a7136fcc4abfc200f41552586f21657be39ea4f610ef1e1dbe434ab0abd60c867309ec8918f8bae75c2824353b5983c2a44ac37e7981d0a1f87c25eefab17ea6832bc9784a3aa97ba90fde6370b83f01f0acd8cc98bf1b756da9e73b526d1d96c0fad4195a36eaebc1de26c64107b263b5980bb76d48ff0a2796cff2d453ab231da2e3c1b7563525bdd5a863b42967cc129d93d8cdeae22a30b49cdd86a2db536c73756716bed2d46fc78da6fd483facd1844c71af2bd155d9b))
(br 185
(pk 8 29 0xc635c270f1cf09ed7bb4dae23930c33a9eed436e164c72b3a6d6a4988ab43c42125a25eccaac716fac6bad83d7e1246a618c6bad99b26690734ed016fb84424b984e614da84b1dd6ad1c8d2b9bb388e7ab07e979b2bac9764c427b0d752580a72009cde94c09a36a4d24e35f1d5c3d63b885b8579c4e571cf5623ad2cecad7862b7ced446aa2a07dae5730b5dd5954ae3d5b738a6017c229daab452078d3af56757362f579bc6bb7653139195454e78234b5c212b5aa23d4d26f0905fd5a4445266ed03ee45cd5a1a86f7cae9b00e6985d735d0e6c4e571581eaa17a5d6c65be9ecbead4c642464728c2eed5a64124b8cc8de6040502e36c8e6c2f352b68514eb9a60a989bddf578f)
(pk 8 25 0x1ae3996c6a8b956d2abd0b9e20d0fa0d5a3b23090fc4f1c9676ab96ad37d0e6351dc32ffac07eb8e6823551c39078733fa0b3ca3939aeb29318e358f3b11ff22a2ccc725af09455e60adab5fa98f4597c1e1ca2cad6476aa04c0fc4abddfda58e822a3fd9f099b0722ba19ec1a9e825bbdbf17a4e2a20c9f08ae4b5a8e516128c46beea42b8e6fdb50c04960552d194799824f312b522b36432795dae3d0d63cac63327d475bd32784875f1c6e4571b7d1c4eb94361d2460dc3f33e2b36a58c4b9125af54f37f099b2d36f5631e5fea4b9ce1a9103dd4342743b34f13ca505d59a42a3fe1b88576a5acd9bc5f9279cec745894ad470d21d06153195dae01352dae473551b)))))
(br 180
(br 102
(br 146
(pk 8 30 0x6111533094a9c5ef3d94818158e67b4d2a3d1bb458b9b1e8bbb96b5aa763edda695ea2f34948671475530137de78bc7ad314a2903c26105113786f71593a879152a2938a9c1e73e4d7a82156099e11c100cb98c5840f8a05af2bc1ec742af514a6c2290170153b29c5058f2adec8aae5c8d15eaab675612d74815a6c395d8e739c5647abd412290353b4d7a738156f5c1b6334107db93e05eaaf5f43db2570d41b4a180b9c452d72150ddd857c711bc5bd797ca70d8e25b2b1e5da0c370e432e625c15e90dce43d73b1d52fab)
(br 140
(pk 5 10 0x2f8d5abdeacc3a137a0f2d9d6c994e62beb9af8f39d190ac61b)
(br 106
(pk 8 23 0x11469e506829c5bb2baf46aebae02af8bbb2e3134ebc6f22ed32d988c5339c6a093796f8eee6063619d3c8b86f4cfe43fa78d62c3fe53264f29c530301cce7c4c41372cb84775f32a29def619d6c8d75971539cbe379dc35b4367a0c41bf3f0342a2b1e771fe7cc5877661dede03accfe79e298d8376ba598f48637f16339a8e312690307c3549f69b5d72773e5173fc0e0dc1bea6063fb4c1b9f30c8714f3c34f4831cb22fc76839fe7b4d841b8f4346d150ac715b5)
(pk 9 24 0xa5ae0291ccd1fd1633d9619f0d81c3d08a41d16c62f773132c8314eb6ac798c5eee4145f1874cb054c50d093263bb2b6d75c3b5ed5271850c7415ae3d162f6de4f31775e9970a6df9f0c79d988bc6728f69a29c56a15112797ecc3632cc7b770b9431652f4f6c93e332f43cb20680aea2a3a27f4f29962896eac819ab6ba27ddc1a4fc82a2cecb2ca14cfcaf6190c869605c433b3783766da1d98727d6af473e7141a2ab93f26b874e7e2844f8aed746f5b966ad06c4db53f2335ad9703b5715d2cd5babddb131eaf5ae4f2cb88d4eb6a8331218dd81731cfeee2561e500b9669e1525abce7332c9eaf4cae218c5418d5da9bb18f8794bedaa0cb08e362c23af402f172393221abc6f4107bb9d83c458f356f8b1d04733d96c0aad0deed142a5aa795a3bbd419c41d181d12ba16d430216e14362d06b519c1c9f2e6f47b8778518e2bfdd56a3d0727d11f5c8b1b10c670721e0688e265a1389d8d5d906233a35975eb421d01ca0f654525592cefacbacb286d7a4fc2e1a13964d41b6f4a86ad46f1d5906ec38ce6196fe857c4d5999b7840da1786056d37fad4186b5c5cf89))))
(br 78
(br 111
(pk 8 25 0x2181fca2d1322e609978476923786d7da037d3fc8eed38e1e9584b77158f56a853693c7c6dca398ed723bff2d715bab4988dc33470dab048ec7aaa050aa04936958e016add58075c7304f534e7e43be560956f256e7dfc889819c857a647e2d953f30c02346ad3c2d4652cfe4050dd496ca1ad73161cbdda15b5c35953f24b7f266138ac2a1aca0527c28374fe87312c083eb50794c4f5ab4c4a31eaeada67eeb2bb1ffabd0794c44577732a7c72351fc274f32cfcb0bf93287c6acccda7a26425855a9967fc62b989b486e2656a9fbabf9719ab6bb0e4b63)
(br 112
(pk 7 21 0x1efafc62f177a4c78beb7a370b4f43b3335ed56663c08af1f2bd0a2f3101da7ce71abd1f132393579aa699f9aed23639af3466afda6979c063ba1b5d5bc7268f578cfa8d75680c2ba8ec5a395786c663ba7eb919c34b)
(br 165
(pk 8 31 0x5522ec775f15a09a5a66f253e40a5bbd93d6af53a9cc6a230dfe815a68ae3251ccee315f95eb086a92602fd348d93e2d3d0259496b4fd3b5cbab07c1ff484b89a40afd1a27ab85f772db4c7f01651bce68d49e3983e0507f5f36cec1293176348bdc97209cce5b0d07c6ac3b4c6695456527dbd6836022b99fc25cf1fa1b652d93d2b6e8abd1a8e61a3b07e3e1597cef3f8619cb717306708ccf1fb73b92967b9f1feebc6d327b0e0f86c5bd7e404ffa674ab4ac3b4c9f6e1bad45865d8bbf3c1262090f27c0aeac7ad593f05f339586b9619fa760f2b708f5d593eab11ab4cad2ad87b473c19ecdab1cd87278b4360265ad55)
(br 192
(pk 7 30 0x18feaf7334735c9fa6f2da2868bdd583c7f1294cc37a4f7c46a1a9ce76356ae24258519a7e16a7d6a1af857bfab2ec4c4c93c6a5dad4fd272d4de5972d0153e65571cf3f32b88eeaa01f5c56017caf3accee33a7e1a0fc310c489f541cd42fd42e96362a8ae2b8639428d585aeb5311cd7502bce123907ab44e5319ed)
(pk 9 35 0x32c77841e15c4701c349f56a1bad6c1f2dc4eb31a9fefd4b34ed0764bc2cb0a1edbe82399a6b6378d50a1507de9854cbd1d50cadfaeadb709a53c52f394ce78a0de973f27ead571fb9457494dbd3f4c57615194475f4e683feb8b5cf0e7d194d50065d829f20d0dd73a41b712ac85d2ceb1f12f6899759a48e7e3db268ab7615c9355a66d39926531bed5ee34ba669e18634cfdeabe775aa7e19d2c0d1b02e13f4080a5a1bfdc64f4e1958bb6561c4a88eb90147d3f0d2ad5c11e5173e254fc4f275f4c25665542658dc67b9e363395d8f5a2cc52c99ec730d5a93c4ef72993e571683c67128daa90b9afd49f6ac499ab0d9b417ce4347cecccd20f6d7685a24e238476dd2bd47c872ec737565339c9e77d736fb85a967340440f29145ab33b894bb01756f775ad2acca0a2b3dcde3b04e46b91c8be977a12c1f09ce067e6a32da3b56848a572028feb92d0aee039bc5625f566155fe877d2cadaeaca62b1d8de49956ae00db985a4f57d0ba1ee52acca9307cd2ae7eb2c7c1b0cf96b4bec100dc8b66aeac762a016ac5d9dc5637bdd6a319f8244f0de5552f)))))
(br 96
(br 146
(pk 8 27 0x1847e180a0ab78f45f6fe68e6dcc6bd7aa717b2657af88b1e43c2c707f503d0c72e38a606230604ff51886d55a563c1f638a6dd850f4c71fead8e7218c4ae019ce2f66a8f4343639fd27c1f559a6018bcb7afb90dec7b0bd85ffd430eb8c86eec701766a996572aec867d7e90ee69aa9957d645e36dece33903cb7aaec1b0bf06caf75e87514246a71ca1a08626f30e3ff41f2ce927d14bb7106f0be1bc36980a093e2faa89f46055e8cbc27b154e45bd4e29634faa0c8bfa3f556e3d585cc34556f7567137af4434bc21ad2a603c33fe9fabf6e019d6b7908e2fe394d14fd5b20fab30de8eee7d7)
(br 106
(pk 8 18 0x35c35d31c6bc0b817db87bafa60dcbe771775fd486af04c3d2f35d06e57bbdc81baec0a1a3942ec0c6741419e87bd6c90c87d5191cff4f341bfa30d7bbfb95e2f07625d357fe84b7e4d35d8373b8060e1765e6bbf5b5046f5f50d8fea1b14d72bff45e0ddef5bc6bd99df2ec8714c3fa7701ebb69afa032338f2bc4e3d2edc42f0995f5bcaf0dcaff7218388c59dcb42f7d711e576263927cd741b96605dd7cd7f97233fd506bf207b875cd75f12bcb1768c968de5e0bb0c01e94d343ade16e4f00d765aaf7b9dc0e864d4190ff401d6f339ae878f1b)
(pk 9 29 0xd700f7b0caf552286e711c9a6365357c15394ccd455686972c1e22571aaf4bb0b5fa8a1b3909f657d56b1dce02e1fa4a96ee2cd2f761763a6f15e4ad329889c49ebd1ab5c1c4f1cc197a18d965538549c4a64f452bc6894c73f889e6b9cca6a593906ae52e18b70eddcb7eb5e056b889d4d40fca8afd39d5418a18de73b3e0d9c95c9f1dc96aa3bec7b2e02e00ba58ecd5be277d23874e2830d83a2e3d180e4f2ba356ee1b1cb5d8f39c6bc638c27c18edeacc679a888b3b75f38f6a28aadaad13e0f284fd797d562a93ce287fa11eca2d078a445ae5f718966b6477cbd5fd083123c3d65d0867d0c9e7e86e23cc59aa654f8aa711d77c3d7ebcd070e247878ca8647e5aeeac4427f4b657a1ef9c4bdbd199aa23c1e0706f5bc23f8d140953d5f7aeac47be2c988ab46ac75b8dc2e03507af14b5dd5af4cf3b2f86d94f6b239658678d5bb56f148e91addc6a63f51956d088b8ccb038371de3c4663a7e4da729f2198acbf487a135d5665b9c9cf8e1)))
(br 84
(br 122
(pk 8 33 0x3790f09547a4f81404011fd0a75c2c79896b5bcbe05dacd50e837434179f758268513bceade3524cbe62ead8f0794d9aba103a62b5598fe02eac4bc60ef83700aad0a597b379f36a3317711a4caa0566a8a906db43d035e0f8d3318f80fd0b2d5a0db683da641390130e84c20a532cbbf5c56a5522e184ab53fe510d948c35572352ede77732da107c363993e5302ab41eead5c86436d24c0efe4aa026218d970c7dc7a55afcb354cb066a7a18095565c7ffd69e522e2a8f597ada9fadaae698cdda1e614f99415d583e7ed699c075226464fbf929df942eeb0145bcf99f47cccea77dfa3a86f1f18d5c662ba30de9f0c7ab23f06c90c8ac995fa6531163ceef73e4720279cc2370c0dc3699885fb729aa95ef60f95f97a95d5a5b2b)
(br 146
(pk 7 22 0x2189f0ee1bf1d687a0d7bab29954f60cf0d7d24f08ab7a2ed94146c8a0e2fb081564f927deeeaca67759b29e837ae023be5a3b87fa80e762c84b5e17404ef0d5ad318a2888e5d5bdcf6ae1a5b)
(br 202
(pk 8 27 0xeddc1d5eb1baa7e5fc8bd851901e171991b68771f01e28f566338cebd3f4958f0cf6a533dcec1c77c74fd4603c5591980f0b9a13919f8f84b6663d660f875d5ad58565fca175978c863615f977ca8413756b71d1e3359465b56a7a2baaf5c1dc72f4aeda05cda2faddd590dfeae39e343a9f97f22fd9a17231dcae5f351faaf64572346e25454fc875fcab793f1e6d68708f51f3119e4602e686f462535aba8edbf87585513129568fe515c2fe5bd6fec2463b7f2c734263310e5c7c7ab342e332ac9915d7a462f65188ca8dd5d6605ceb64cb1919862ab32e843ad59b5a127)
(pk 9 32 0xbd5702a7e4ff4a1417a3d9aaf3e3d06e5cb0172989cea9f037eb10f8567b47655b7f0e8661ea2a3779c7785d57a276d3fcad2cb95cc25577d9aad0974889b1d3ef3e639397c338cbd1ebd41ca5f9861d838bf2affa1defeb3d08ca67d4e7f8ef132504a2235caad19de7638017ca0579f14919f3a2cd71cf033329895d46716ad52853e5e9397e43e360e46a530eb0868991dad5d50c37898aeca7761d09886aef5fadfc35ee39618f8eaef8ce1717acf8aeee2f19dd59d6dc333a3cb5b2e051e9ae854abdfa270e8090daec30b836b5ad0172b4c257fd5e8d55e33da6252b83d1f1adb919b2e0d99c1f2a8630c1bb50171ee532bce0522c7c818f46f1683e9f21bf469ae0d728c55ecd6106e06b902a180b9d5f9f6805d0cec63ddc2abd578f4ea1e1a1899ccbe719bab1a837856a3bf7116f486eec21dd7874341cca942d714868f441dacf2ab1c4eea8602ec245cc5fc8530b876ca3045bbac9ec6789989f9e3ffcef47989c7cc7ed1783ca6433b7b86370c8671436b35763))))
(pk 9 34 0x1b5cbab47cd59fbb506631dbe212de87256154776338c29b688ec70d5ab07989b2cbd3966a97a4a1b0c67e5f933313738d5b1e57c65b8e4768c31fb8ce0dc1b453b93f722fd38ad0ac7017d20a86b4273b1e2b7563781b2b5f4fc1f5f90d55ca3e6b82aa7344ccfeb8158f53879ceade2f0df7a2b3d1ffa0972f9a1aa3d1b34795ccb3b907d1f00bdf90735da1c1be931e765eed119a856831d9fb7ad0a4c2b55856ad55d319ed76d24cab431a90ccbb7f4eacab8dc06e49dcb183b41bcf9aa732e414b9017e334b5f1c6316f02655514c4a46311eb5dab0f9fd02b0e4f9767b7563d115eb5c77d2563190c0cfec88ffe9b9d9ac808b99dd8e95656ad7a3fa28c6183c340d3b61d8dee5b0d9edb4051586e7e0cb29c4cb6cabea29df5ea55bb39865b1a186d14b671f8b48cb595d8ee9e1d8d5ac9ecee9f8b995b76d31fd141e128ed6da16d2fca29ccbb19e9ec71f12543d26613e196c7f2cfe8d59583c6ad54953b462afab0ec62ca5535af)))))
(br 102
(br 186
(pk 8 23 0x1b434332280e19cab49662f5d65cad4b151c7ac6f22414f718743fd7876c2ee07f222b8e45598699e1d24dce0de3a33af3bee763c3b99e10deae2dd386af0a98d5c8e45711ab854a86639917598fc7052b773a2ca622c7b3cca3b59278fec22b0ce5d2a6a2facb0dd593d05141e37de97a3beee691b656983c7319b5c1b530e9d5857d1e8e6712794c54da5eb335c1553c78adbdc70de22a7d68d47363daee72cf5915ab1fed41ab0f65bd00a0abd6cbdb2738de418a5331f1e63d998e399ab7715a6f2b55)
(pk 9 33 0xbd185dd6eb213a16902a470df0cb682c789f5e8ce2c77c7308dabc693784cc37390d7ad75713e1b6bca90cafd669b32f44bc39491d2a55b4cae052fb298d05ae5b11639584f8de6853622bd0ea54d741f0848c2a62f078886bab389ecb6d72b0af281dc22257748ef5eb32ba0b1dd7145f551a614db79f0e8d43398c6c7102e0ee3916c4d3e07d998e1b337597b5e2a1beda576bde8b7f8ba8127c66b2b531a7ab5bb36c39cbcdeead4e5b0172599656579d8e7531b6b51cc76a76b955b4d592c0e57771f157958796b0a39d5fa1111571c009bcab0a01ca7386f25a0a2c5389acc05c364dfc4cb36dbb6381f5e6a03866567101da6338a66215a783fda129b1dcedd58ee6a0d956e7378715336c732d88b2b76738d41486311330b8342bb54f81d85038de3539d7aa744772fa101b712b5ed7e12286f0fc0eb51dac93e1222a67c75d949eb301f69558e77d05a92be3c57429ceb5456fe444dae125594dbb2a9b6c719f5f18d738b0855a56a9f1ceae7f))
(br 186
(br 96
(pk 8 28 0x2f514e248ee756a9c9715aae9eea2715cfe51f0dd5d7bce0f1dd2c1cc5d70e3a472ead71792dbb2d2f7acddc116dd6af25298738f111ce3b75677752980b89d2845e4f48e25259bc2cd79665b0d4e2f5c83c966ac206d06d28c83733ce201d327f0acacc7773917af35d0171ed6f8f05a3f4b3760e612271a987f82eb03c72d7bd0e4d47739cdfb47384ee335605af451088b2a08e41cbb8ec3acaea6a6bbaa0878e759c19d4a67a71fe827afb21cffa6ad06eb8f55)
(pk 9 41 0x7e985e7ebb5a65da17758b40a6db33f45a34168d8c6196604b50f8369f09cadad1a8bc7e0f1cdd40a17f9e19c5d69c5b32e77c8b048312e8151bb375835ad7e8ceeb6696a3a2ad972ce1720d796a4a1a93dd40a1f15a338dbae184c9880e53a94c9a3551d5abe83e026db5718b5931bd5e313b9aeaab375fb90c0b97a6be12f6b5d49f5983843e1578aaad777ba25d0e7d1e1ac8e17444fd82378ccca4cacdd73f09f154bdd6d3da89745a86d70ba85c06c97a57c11994c5237b1e31c7044b6772ca1accef1b9869c221ef3847ac77af017daf345ac73f8877a0dbb958619fd19dee414fb1c81868deb543148b566752b012aac80b81c623fbae3e3b06cbd86352a9b31991fc23107dab057ed718cff46a0f2ec1f5f55aee4fb1c831b0d02893568e605638bd0c1ee34fc4f831c6f48ae731eee43af22cd41b5d8730d6b557290fceeac75e55305bd7b5a5507c0a4b114107b1ca6c796c86c7a55a6553d94d0622bd179cbab2b00bc7c828a83432ec445655154d436536ac1536fe8b40402b563911299ce151a8dec7c336aa97abb1e90d8f17cfdd586d90d4ec59d70553d9353af4e76d17a365a53bb8d46f1cf5e72eb21557c3d2ae9b))
(br 160
(pk 0 0 0x0)
(br 192
(br 90
(pk 8 29 0x867133c05c5a8255b5cdb31a14ebca8b07acc363b1ce41954679b75a9e5ed96d35e08eda13ad8caf0f42fc41bd7d4110a16f5962bc949e8b5b9b65b2abb82b559f8e742a98890c67c29ab094fcd46deec7598dd5b69734abe21b69bf55a2d078ec2547e56e58ac8ba7450171288af4e429be26db766f99aeac76f2c5e0f435b95d11129ca29978f14e9eeb3f804dddce0acb6e76786f53095531b5698d64db551cef91d8e7f88ee9602ef2c4f0f3563fa9c4a660946f29ea42a58f094cc5e75b562bc7)
(br 146
(pk 7 24 0x86cdeba8ab4e1a574b2f66dadc3a2a86a984feb142ab9cbb5ba6d14a64b5b0a7061a8aad4d9b65756e5b0f04faaa7adc52532d996ca9b82612261770e7c2574ea47762dd54272f11029dce2530e95db317afd04d3cee6dabfac3b8db0a0a8eeb32c1f3a8173916c6feac29bdd3cb628eaac21eb2716edd581f175c77411ed54c2a78f04ee7c7)
(pk 9 26 0xb977c3beabd5bb1db29af36b25ea2b4e1bf429b9eccaf5e8d74216cb55e8a7f15dc72b491dc47afd578b63bee71eadd141ec793d54c3bb14eef954e504a38e6cc7f28f8e308f0b8ef99339045df7c70abf32e1ab639569f29b764797d7e90afaf2d6444be889bc5cd54e25f6bc55caead6eb3b269e2d2dab4620202e395b8882d39350f450b515b5179b03db6dd93639cd4ec57a78d55639f1e39ca763d6e5253bdf2d0b6fa64f768b9d5d78e26f1c474cd503981e85372ddcb51e185cf9ae91133562ade2ae635c089f710ea19ab45df200fb4b4bdaf298de671c47229c5111bc6205f086f57bcd4da293d4e2d796220fb30e515faaf3f873e871c7e17d0ede96d040e7163d36dd97d861bec8724aef94c27c9cab6848f29c6f1da2b1e23cb78ef9486f777c473b2c55eb2f4b68a82152eb0ed781f8e27cffa9)))
(pk 8 22 0x17a37ce77131c9405c6a6db76639fd5c7ca590cbe25356d092d562b9c97a86229b6ec963794c1c5fc7923e1598d4b888e84b7856e5327d04af4373923e521e38fe685af666d97a7229c52ba4e0d9d751f3cee2dcdbb8638ab7d9a08bc5a6d85a7259c517c0611743845ec797f5c394363c97484efd04f7a5b14a0d7894bec7acd14ee2b9c92dd6aa2fb08b4ab17d4e72eb3775eb32b))))))))
(br 117
(br 162
(br 127
(pk 9 29 0x30ca8973934160fa8ed117f3a826bf09db14968b2d51b1dba1a571bb2d0e93416f7418bfbcc356a8b7f2c7368b416f741df9b65667bac2a7997e3e2e77b9597f3aebda8322e8473a7425e7366d6795c3315b3276bcef3b590244898b628bbeb37dcea26840657e1e6a23f950d2b8b4e76e85ba216a38a28b3c3c547acc2ff22a58556488d741bdc6d8a0fab9845fc1f03a141e9b79ba15b63cd7a768ac9d45ab2d083f749653b0a9740c8b9bbdd6467b37cb6f733ed1592245169568b83e4b229151db61167869de2a16bbc2b6a11f6a9b4ae9e2d4ad647645d186badf92a61f7078afdeb35e7a2d47a65abf869341f36cf20b17f79afe28ce7f9155cf11ed2c246d8ab383dba5736ccfad507aeeb57854cf591dc9003eecd7039de5a56bf36dce9536a335639de45fda15b45dd49da70cdec46cf5782d122714513738bd5e8b9cbca95f6eea0b512752c8bb215a4ae55ebf5386a54cf234ffd)
(br 159
(pk 8 29 0x35c7e8b25bdf22e4ae43ac76ea74f6c9c505d464f39c3b29911e3b3ffbc438a7ff983728f4f6d71a8b04c4e4f81d4e338f41f64c96127b757bed35d94e721ca8acf7bb3ab2a18a52ac98ecf6bf26df7632193d5c148db95c2c99ce7b0a44827dc136389f422193f5d1df88d0d36d7796668a4df0ebdf33d4e73b748a5633b1d3ab3da8d7c23b07675241b148d6a234f150adf16dc1e468dcdf3d875c6cab96ebdd441af05dbb7e9f64d72da28db510b62bd70b9a35aab3bdc8ad4ff0a9ed256593550451b8cf6e5d16ef144742ac989d7e08c54339f0844692a76a72fd15953c2891c711ce93a561eefc448b55454ec90af248a4b0763fd)
(pk 8 27 0x4d8dccd5d5369d16f57f07abd26cc9d3d2d7dd6444f13fc25859407abe4adcb5863dfafc233685d679fc5249646ea86ca3d35665d0bcd977095c650ff72d49c6d896df7e57684f17f21e77b2ba8fd95251edcde612461ea994aed48e5ff18d4359b168a6c82db53cd19b627684aeef17c512a77e504b42273ddc8bd4e632bacdfafa788a7f416ebe4bad6e5632bbedd6429b533cb7575f5362d11916d41306e7c95c2469956a33c53fab3c305f6a45330cc69672d22938d4b5290ce2c5b6d85b24dcdc68cefc99fb642d96b3dee5bd795b9c6e6561ab239e1a4723746a7091ab8f753ca23b)))
(br 174
(br 171
(br 146
(pk 8 31 0xfdb2b537955efb2643848a4af04d9559fb7a46756f8e7d77f2072d419178df17826aa4b2b8499f5e9bc55c9884aebdf32d5e6a75c24364c13fa8b7977e9d067de97f5f9325ccd04daec234bf392d629bb048f7c266b931c98dae1edd3a95584aefdb90debd1c918e78b753d165961b4975c63304d162f4e868e4b58ab96e83c37aaafc7a6fe38b39bdae46395f50dfa8b8f1b637dd642bf39d7d6e83de6c2354dad90c0f12fe58f0d33c0ebd6e8e56a8b4f)
(br 98
(br 234
(pk 7 21 0x25bd64cd728f657e52669d64fddad58edd166bcd4e36b2caaa7514c6da51fa9bbd705d96a55fd0c296690e9d085a91a9be668d5a8f42fbd0f66cebdd35e28f7b25cb430d39ccd6b3782434e31cf967396d378f)
(pk 9 26 0x25c2850a41f5eb53aed3c4aa79172dcebd22e6cc7c5097ac26dd62dbac9a14cd8e0f5fb7f718b2b97d61523cf90bf4675a8f40faf28e21b20739a759b35929e7ef403b3d169d59dc66b45c26f0f4e68e7c7a6d6c7881c1ebd64de6ea33dacf207d7a6d3c24126ecd6ea8a0b79a1d7ad42f07b763d3582629376e742a2cde43789c635f5efe39e4c8ebaf754b19379a2cde09b1ce7551ceeaf3c78e784cd9366645c7e890deb5a899199546b0dd765154ec73e3c3b9b3ad8c87d7f96d0e7e51b1af0ea473a6d5eeab36d27a8ebf3501baed673d9734f4357a8bfa2fe338d7b437d9c57788d784d767cfd211572651ebc1659352d43d4fca5ac32375fe3c37dad9311ea3b4d871a903058ce2feaf2bf2a1f98cbfa9d7f2553c8438f4b3f4340e6307d0db497d4fd3ac5e6f59dcbb74df15fe8f1f83e856bbcc8722f1ec211fd46a761aff49e3963dba2115caae72fc6a3707914e686eb9fa1fbc8f26a073f4bf8e6868ee190c3e6bf98eb1afdea2713))
(br 90
(pk 8 26 0x2fd94ca36552299d8f5ea2c4cc31c92d6647fa7e999b74c5cfe9560dc5d3435afbfa35e5734ca1f3f467b1d0caa66a75148d5e0fa2f957234fd0d9e89e659544aeb0d2d97e522f4eaf5ba0f2345d72fcbf33d3ac7078848f1e8aaf64fcc7357ac603ef74f11eb8595e7636848e6bfde6d63b037f4d6420b0ec3c174351b83d1805d1914afcaf4f202eb46eb3129e2c98bfbf4c6d1e7e9ada5b388f745f887f5e6468dcce6d7e9e9bc14a7a2b26da10b266f850de33884d6bf653504f6b796b9767eed17f2bcecdd9a80b6b0f8e70d51afce4af553dd5ee69a9630e745b5a141e3b318971e57c6e63d1bf9d9)
(pk 8 20 0x38cfdf8db6bed5f4f3332796c21fd31de402fd63907ee6986297dcb0a14abc0781d3dacbd1cbc8d7eba64b38ac798f551dcdb68495434d6f717f3cb6f079ee6b3537824728cb68d48c97f4dd91aeaa59c5fc1c79b3067946c1f4db9e3dd3ccf01ed437aa8ed8f156c9a9ca2a95cd6667e6352b337abc6a51eb2e256d2a91e04f59bbf317f1ea6ccf51c86a3d64721f8cc0b87f3593d5ebe8ffb4356402765ca876cdbf94ed1ce79cbb5c9e3557f52c9d80b9956a7f234b3b56663e74355535d6c074ff3116294f0d4dec78d9321ac0a2cf2098a447afaeb0e7c966f42fea3))))
(br 115
(pk 9 28 0x724f4b55917985dd6e36d6b996668ade4f757b1099a0d2d3939ce6b7623afb23f8df8b0955ec79965263e28df1b4e97d5b0388c147a3d700d954cb825b66fac996d6138a84e4abf1bf86c9ccc332fe631af4727b26bf129cf85352256d0a8cc4d5855f92cbfb24f32c5f78169396713a379a1531afdad9f4ee1376d1456b98caeb9656067344f3d5f53aea5e1489fd58371e77dfad51549c078a0971ec98bdbb1496ce50c5b4513895bb39c5fcae862916a3167c7f518f219d3bebcacc2084d2bac6ff9637bcb6d765318b78b7efa78b6728b916e6834891a1a7514aab3bade97d15bdf59c422fe460711ad9d9841259c9dac7ab22db9a4b6de632b8545208ece23c9c96beb6f3195c538f2ca786f938d0cebc59047d1ddfaf231eb1e4326b459cd2516cd6b2afb545b232f0681c3b8b79f1eafa022a899d752fab24f3bebef4b273964696c8863c2af2b918d7678a2d83485168a2f4339c7a2d149bb462d81ccf12a758feac73df419eced7ea77d916d5e469e566f)
(br 192
(br 155
(pk 9 30 0x6be3e2c3d0d67278f442d3132575d623d4093b572ac1df785877e60fe0cc9849ce22857596c6ab39567895c5ec4d06aa0176b5a8ea566b8a20cf7ab0487c11fde33e05ec897756bafd0a5735badbf9176435550ad5d72e6be2615c539ad4b195e31a7baad48de6551a8eef445d981c3b3c44aef2b1562473d5d9b0dda2e6caa35466d89cdd9cbd98b5ee635e9b623f0937de2ad92bad487aafb46d271b49c0623cae8d7dbdebd31894efbf6def31ef6633ef8bc32c4d8e250d0f1089f6a3d2baeacac2b0ad8d676d5586b462bd4824e7bc4dda18d5e5ace6b63dd5ab8d8f339c8d6d3abe8955e1dcd82757b5d0a46290f4f1e6af65489c8d4ba1e4d563f2628fefa6d10b78f8614859ae6a27da83563c47dd368bd4ea12784908c38f7510a69d5ae5d903169e2254d8efab0d4563b5515c4ed6ff)
(pk 8 29 0x8659c307da9961a6db2595728f30b7c46f6d6251c8a40b229d0ddda849e4ae8b3dc3c35acd4574a3d0ef425179ce9d32ccd148efeeefc394da1acf501f5eb62dc28276947ac89472574f2634f4336f517872f69d147b5593536de96b89826fc2d8526d6c0d594f57c995ecaf2c973fccd13ab7ace2f6ecf313a2d6aea0bf71c9ec52b27388a75ae86bf2b0d6239b5ead472d7da017b2610ddfa14ff2b97e57d58dd88dafab8a14f58b21eaa3b3dc2bd73d95d0a1ed923078d607957853c078695ace4c6b2312cd8d68bd58b6778f))
(pk 9 34 0x1f83f4d9bce79ce12e3cf11e64b26c94345b631ce44b3466f27eb8ead8fbb128911da82c1a6a61094cdac9d1a98cd7738f56a63f6f7966b16df866bfb900ee763c6aae10ad4d70c6ba79ac8c5fe11393d6737bdcf11c8f5e6dbd72b52b8abbc4fae7350a213fd6a0f219689d5bcce688404bcb39e7d5a335d34eaf266d17f3d3d9841fd4d70deeafcf1a1733dba9ac36e4162342a6c15ea39e4bef16cbd727b1cfd587dba61217bc1e27109ef1e3a93b2c11d1c34bb03ed092e61bc4ae63cda7c71ebfeac8cb3dab2630cf516ee4c78d35cb50c73aa97e1edd3d8e41656af8a052464bace7b17bab4f7bafac988425459b1b09e9b11094e8d5bef12295bac0ad3c6aeade6363d16afa0dda9184a6cdeaf2ab7477895142bf6f8bf2ade6af5c8d95a1ad50b86f467592d46da996d0277d0177a141ab607f99cd2f44a09acccf849cf9b4f334b5359a8f647d63cd3d6b7e2dc345846d7bb2cad4bc6b7389e850ae115c348a7514565502a9e9b1bed6452b39c8cab8f57e5037dce75f5bb3b))))
(br 180
(br 96
(br 146
(pk 6 15 0xebfaeeca476ec73abf70e06606b62731f3a0f6e851f81bab4313b75bb1cb9c5b7b0ef139ecb7fa5ccab5e7e9b7f565563c36290c6f0b15c5cdb44edd8e595ba0b35)
(br 186
(pk 8 25 0x6132b09868ffaead4e615b0352d3ed742f09bf5f12e61732efe532b96acfd1b798d60e12719dbc751a2d02e23d3cfd3b8d580bd9570d6ee1a3f47f94670173f55c76c30c03ec868964a6b59a78e49f688548bca6632571dbabd7097fb3a2b89c528add1317bcdaedd81dce35d2c938a449b5d3e27d0b967952cd594cbf46ca641c06e5c3dfd190dacda205c35d39570530c4a2e7d4727c2a5665746402f6e8bbb79e3c13e3d0b874a641c478edd41657798bd19552c9a876172c0bbb9acaec2bd06c8f13e4e6f)
(pk 8 32 0xe714a1b76f359757764d4eddef111ddacb61df1d9c6d66f2997396c74af0b651fccb3d9df14771bc3cdd915dd3c1de27d5819f37b76292d8ec1f773d9ceafef23c29189bb947e06ca3f894f60f1127a2e3c1d452c87fc4ef0edd5d5b2a28d1deccd6dd8b5b4aa65a7c0173abbb8c1f3d8bc1e4bef390d75e33dd44add4ebe23b6b83c67ad51483c453a0e5b591bcefde57aa80b86cea737a6d058fdc989e83af05b5c537a5ef542e3f8ef4f2f09f4f6944fdea996de02eb31e68fc6d65c5243dd25538af0f379ee37bf4ec12bdbbe221bdfb3a598bd9610dacdf53de9ec52a647f114e8384a02e65889ba778f0d69e85d4c9b6ef1fdbb14888bd7d5ba744f0f6eb9a73a2938e713be27b279a8966d90dab5971ce1)))
(br 102
(br 146
(pk 8 35 0x37ca80b9983ccf91b4c2ea9f5dbb5cbdc96f2c5e5719d669d64dba7b5a873d1c52dac988f32d0a6787473ad92cf933ef2cf6a719c87233bd848b74c7ce8e757eacb5bd2d5dcea14a311db8efa25580b9af2a53dca0c049a5b8d6e96cae173ef3d9a9ae63d3436181d355eb134ab8c47888cd3add1ceb665a14341ec99ed8f55119dc1addb752a7b350b02ebc61c68eafbfdc16d71a9d8769d39f2835d731fab75c67b1dbab0cbd9)
(pk 9 33 0x3ac227e26551798cd5b682d933dbab7f33068f6f7ca6ac1f0ee53cb4f53b266796c1f8f39c529d06d79942dd46a0d2b8a9178403bb8a76955198f2bb081f8c5b07de9ae0d4f7baf53a55178a61477dd13e19b1c464f8d0a8fe3ab2eda0e838d5c32ba2640b29b501d6b2db0836d58e73eb9ecb535059372dab2cbdebaf782ba9ccf6d6106ad8dad76eb5c799654abaed31adb57d20673a543a1bee2f07a759305af55e151acd5ba7b753382b8fe350694af75d5ec9b2bbb6a151b9ec6b630cbb740d07ff26ad95c64995db53c2ae56e7c527b6bb74ae16eb64da36a18fe0f5aabdd72d9ced32b8ae353c4f4324369f517abc332abbdefb1d5e73bb8a5ba5a859ed938a118265193e1d4f1b07d5487eef4296addb4c2ecc22e1435bbf796e6a22dd148cd5b4ea542556e14df39a15639ce4388a7589b756b14dcdba5e058790b7a3b8d4d68c19ad62a7852c7a16c83f1afbd3e23615a98db7bcd2ad0d81af40e360cb1991b58d5dc9e8aafaeb33781b25e13fc8cd6338553a4f5795d666bdef560743377ef62686d35c835873bbad898bd6614c7eb8ee77fbabd0dfe684c367d58eeae36c868577dfc77218de35188ef4b718c6e53b))
(br 78
(br 146
(pk 8 34 0x2e6423e3ce7337183c4a2dfa93e294307807e5aa964c01da92cdb7222dd2dcb72a2f1cfd5af439c6c7565b1b7f2c79cf953e477aa40e75865ca5e11dcd773ab9aeeadbebf83401ebdf92d584960731e8cce31ffb947507fd5e17b3ab0b12cfddb5e57b563b06fda8bdbaafda7b1d954b66ad94ae866a06bb59e0f63d855e25258ef95c6fe58f6415e67755f56436ee09fea2d8e250f5a2c7258062ba299b0bddd57a57af46bcb11590a4e74eaf4cd45a296e66ee6f0de05c8aeac3d4e1dee8e7b51c8b6f61dc8f0d2d908ebe99a29451c8e595c05d3b8f650de6a3addc52dd45532ca354ec2f781baf63d65d56b3f)
(br 196
(pk 7 24 0x9e8c478f5a9572ba8de0f3ade9953e071180bb29b6afc233dec95851dc1a9d6e9dfaf78fdef6acfd3b9192cce0dcfdd59fac71ca144ef2c456ad73db74776163a149f139bdd58541b8f3ac5cb707a7a54d591d9318fecab36de6dd7996c780b9ab1ca141a5bac8f6bd97cb1395e2a75c231ca9ef3f27caf4b3d91bab3b)
(br 121
(pk 6 19 0xd07ba9995d0a73acb4d3a4f8bcde275e87fdf8995d7a65d7a2c7f3bf08e58f27d0aee4357b56599f86f1ca315d3f0f98f07f29d7ab)
(pk 9 30 0xcfe2dd1a9ac360f39f689dd41278469b623a997f3844e3f31f35407b9ba639ba2dd187c2e72992f19e0e228dbdef05bfbc0b8b33936dbb2ab7f079ac5e3339b2a345840e3668fc4136389c5e02e8c61466b5a844e39b7adbc05c47d52c5e8d5a83dba3d3fc6ae34a9564b01d1996f70b067d61722d3e03bf57aae46e27278537a5731fb618a65193d8f56f6eb8c35899ce01a54ae270f8459bedce682c6a03ca9661e6b5e83e151686fda19fea172b86d8c4ac28b78b917da678d45e4643e8c67bd88dce230b1ae353e5506ebc3393a499541637f44f4eb4c5eda339547ac7571fb5fde06ed7bb9a39a1ef7b1e53dc1bfd9f9fa3bbaeb96e4f026c731fae39615e9ceee02c8f79e77ce746e39f5cf4fd273f52c39bae05caa729d6fde11fbc1dfbce76de33017615c83cda4fe8f63b5d1cd75579d5c239ec05afde5e39d843f654f80d1fb2ed0f8960587e7e33c67deaa94fc05d5c35ddd8f67bf924d8efd65463195c5d32c2f64fd0374fb55eea5763a741feac8534aebde7ee3cdd338bc550f25af47a951a9d744160fa173dabc9f138173f2321ab86dab))))
(br 90
(pk 9 37 0x13c0df1afd4f4627c5ce6abdc68a55ca229d39c1b6e355c8de27b1b1e2181a9f958e8c16c9af46a3780746f77be0f64c4b89826e3119ae663564c654602d60b659eefdaf313734c4facfd63771971e719bcc7fe9ed5fb4d704c8a4cf83c6bae8dab18f1a0f31e4fc4deeaf3d8d4ca734358ed3258555e7bfdef09e1563c6a35f1356da7b36a35c997de146783e0f33e7f9546a0b9f8771fee96e1cd29459196d7d1c83cd7f71fddd3ab96982d931abe2953d8555e1a77b2de9fb3f6ea0cce078ce5e6513a8a7792b2eb8d6b9646bd0dfa65b99c165b64ddc46e3c7b74cb2a7b57869e994bdef097ae23fd57a370d3f5f2cf12e2e258b78d58c461657f18f404d702e19e3ae407d9ed581f02dab9f8d586f0b55b20795f7a5947d58378effa27e4ac4d7d1ec323af6b9f1236e9fedda2c1e4238b996d3f07f1e7b31e36d899bd2ae70deb25e23bd31e2a0945cf1f94b2466a5ef56764eb735aa2f7962d2686c0436dda68a5b64c528b5ea557d6388a6f19b1da6e7fd41b282c1ea76e9de295eb4c872345a754e0f1eb5cecfdb2b9369a8e477c79ec61fbc8ccb07b75932da9ccf258e44a953daf7ab2b)
(pk 9 34 0xbc7edbff58f42e5a8e6fe96eee7b63a74458f1b595e83c395b2ad54b6baddcb428d2cbad3f94650f9182742ed2b6bad54ace52add8471a8d6136a7d81972f910eff3f565cd6b2178b8ca4f538dedd1ab2e0fa1b0345c2dd59a1059567b42bbd65d8f1bc9f244cee68f3e554a2e7fa19cd02e002f95183623da4caa26b575655bf45a86341bcefa14f877d0c282c02f641f45f5c735ab1cd7eb186e7844ad17bb9a0f6ead4d69d1ab1e4f89c1c860136c9fd08fedfc3cf27c0eefae8aead934e996351d3425e6843e250febe9b625059320f139ab42e138dabcf646daefea57acd0a59734eb46dbc05dd4d5956076b99c6b9a7768940e8bacdb7a186dca257351703fe86c6f759f96627e87de4da641fb1ae4d5b4da13424feb835ec1663caaf2d7a156bb436487342633d651644f5ea74fff463d5ef7e3eac8cec6d019d69900e1bfbc669ff5b72d6e486d59b7eb86a16af6e96c7622f5eacb97b592181731f94cb2b)))))
(br 186
(br 102
(br 169
(pk 7 25 0x16617d37deb1c1e02eee358d854038495532b32ec05e6dbab90e72964ddf35a6d0a0f45bbb0e23d2a14db9ab17f639af8437a6d8e73868d9662a71c3b51544f8794bdaf1d8c2dad6058a93c6b37d9)
(pk 9 34 0x3aeb7cee5b5901beadcec212c996dd564931da19cb9dd6f0a5d9669671ca8bf80b9bc73ab839dddbfd63baa915d58ceeb25bdcaa6b5c95c05dfe0dcadd0c2d65b5e80ba2c525bbbb775dd5ac80ef3db5bab2931ce0c90d9e21b7cda850dbd07c9ab2eb652f62c7383237eced4bd5d90d2d3c867f6396a16ad62b2ec16c392f6ebb74f6125ef56eb1dbf9650ed5c9a2bd92d816aaa23be3d5e0580d8d4fca2f1142b1e4d75756c2073eb51b016fb0ec76563dbbae3389f655e61b72c762a278e33c996d7f15784a2830cb582c6c3a0757976124b1a3b076c87fc763dba9d31eee35ab84fca5fcb3ac86b6f11e570eb1dba226f2bc9e15bd31d54556acaf2b06af5aec78170f1d4cf6daa1c519cd79d3d96dce0f35c896a611b7726e9cd580b95c8a1bd1378654d75d9852ccf218adaea26ed23b0893abaf35ca25ab9fdc9b4aa50e38a2333ffac773b2d4fe1fc3b9bf5f1e63f29d58f5531eead14aaaf7b8ce4f2f6d4c7e51d8a8eeeb6637))
(br 96
(br 125
(pk 8 27 0x743e5ad2602d7179ec1e22dd1c9764b61a645e0f8f4369b1581da25eee9d592ebc44c21f93dac7192fdd7a2917b451b888adbb672bc070d11fddbc0da8ab99aa47ed1ce0d50176b579bcc24a1c86f167e36b07abc47e1758d77a0d80c4ff71b5ad5e6f83fb7110d553b4544d12f8305f96b57fd3f75c6f616db25cbfc147f55da24b6eb08de1b06f56072fe7189feeb70d865993c726a55)
(pk 9 29 0x4f1acde795b99e22fd63d3a4b9ceca3f5adbac7f5db3591bf83d8f2788f2e599f72e7f115ae4b0f0978537d746b5119dbac783965ce27bc81e9f1bc57b43fe3807739ad6447b29fb0b9dcbf2f202e4ff589613fb8df0c75fe928757b5643ac36e5b1ea6445dacb62fe5939f3aed3fe94ca7cb3930173901ed673894bb4325b74453aaf1bd8469478fd0fe5fedcbe341976f76bbcfb7dd581c425902ed68aa72da88bc342c8e545be1b59afa2953a28e5dacb2e7159abe31abd757a791774fd869d63c6f571ad2384f6b5f46f3bb1dd6d71487a74b62cb5b9c73ee635bf5443da897b45ba35a58a30c3b8d69eb55b54eb396c1edf57a19fbeeddeba2883c3afd67de85112dddbe3935cbdbad157aa9bb5799eb3bac7640d06ca4d0d12a1803fd538e71462add5e7cb744a0a9c2b34f2dac9dc0f55057ddb1d25d739bc38dce6f1ce9e539c8e7223738aa2b259776f95e39cdec7a9ceb4f3b8cfc36896774343f88928a7fd31ea2720de0eaa0cc6e1b5dd5505d0c0faf4d80ba9d7d0d99ec2cab96e9ac1d1cd935))
(br 116
(pk 0 0 0x0)
(br 90
(pk 9 28 0x29e14fe792da89cd46e2d07c34b316a371be3637e7e28ad8d616d10d738f1bd4e8bdba19ffd17b74541e1dfdc0743178e6df442b745c6c1b1e728d35f7478b28580f16b58173284c3ff5dfa68fda3aea89e94e6b9f90b8f4f31e6b1683cce03f1eebbddd602339affab30a93544da1f4eb4437ab36a0cbb010174fd0cee07e5af0c773b59bcfd27f0cec35b2af55ffa5516b5628b1e698d1dee47a2f68abdba338deeac5a5fc3d2f53c34cf7563ba2e67ce4444a457eb74eb9fa9d445b9d069444a3baf36e52a93b8f1cf8e6ac39f2fe0d0f2b0d77aca6b9c8548676b9353ab6b9d5b3c17f2dffa65e320c7e652bd9e0aaacfc7c7356371c67a5a02e16f169ce099fcbd17f156bdbb16b1ed76ac6acd4fe8372e38399f8557ac70d13f291b8df39f6bb1ffa6ac1fb281742bc89a1a2fe8dc9e2d39d8e9f9ad9)
(pk 9 36 0x1f1a9ae1a068fc350fabf28bf9df759d75443546f6628b5d2bcac523cf84c52b31387ed7f216a6b7a2f36c53fc16153c44f46ed37be5194d4686fc25aa1cb3f563b6ba7c0d390ac2e2d76876aafd1bdd6b39f8a3851bbab00cbb7580935ee252a9178659f52370b63d5e59fe9ae8ed0b93e3b87cf107d9d3f071954472591514628edd5b5c6f4326868eed7026d290e82e58fddc1c8dff4ff056cea91d74bd8dd3f2aaca746f1a82615da0a862edc21d8505fff435aeb33fcbd2b1a81cb4fd0bfa7f6f1d745a9fc708afd237b383b2bac78cfc4e2d31e1e2641fd9da7f06abda651bae4bb2061f9ad5e75fd07c6b0ba2285db78d059af0c1fc6a196cd63506d9bae87ffd3f6322f5790c3e51ca13544b4da37b297a5aaf2b1b06d0c6f1681706dab12e2735a75b78d477bd27c767e97f0ec5415c70098eef64c7072c8ee7e1c81779)))))
(br 122
(pk 5 13 0x2740e5795fe8de8b7396c47a9cf65e2d9d8d4553c9abb2852c878fe25)
(br 102
(pk 9 33 0x1acc2bd5f5175395d729f578e76ed84d4db13e1669f52898caa87a91166f2b1ce3f0de76ee5eee96c6beac26437ab8d89f15e50ca9f1de2ba87e45861bc2c76e95cab8f01eca8a9f0d944aaaf432b92dbfb74738fd16c7759998f0743f33150457ab563c5218ed14de0fc5594aa1dcde570a5b8d4b60a913ddadba7395c9bc77584d98456857d109ee15bb369d2896c672a8a3d5b286d5e6b39c378963d8e39c4f9d5b5663439b28837f78bdba8b4e96c739a86feaf5c8794efc786d661455d6871c749b3c8a29f626f893c366609faedd35deab97a0e80bbb86f09c7b22797aee5112ec8979405cd4d79b63be3acc67d61fe333b9bcdde3dba851ab29d90a37878777564f6e9561222b71ceb66f2883b875e0f53a158f32cac4296c524f1cfd5b135384a284662dde9bca23764ee87ab1ded434a31433e74ead6c871494437bb9edb63bad7dc6d8de1e39d7a7732c5af13b16bd35590de8b8f01ceeb2bd0db28ac883960ef89ab434aae43677dac03c544759abcd60dc2437b70f18663b6eb1ed495ccb0aa6c3a7f)
(br 160
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 192
(br 202
(pk 4 11 0x1d5e528a78ed646f1288a741aee7358f)
(br 90
(pk 8 28 0xf8b132a9df510493dd5b5c346f658a290fd3a951a96b5f54e21514f1cecb0b56c4fb2dd036d66f4e805dc2884838deaf1ab77c5a4b5965017ef09fd5acb74eb37c6e28abd8d1421bd56f42997bd37facbd5b3b05f7b166ec76b275de8e77736caa5111070cb9ceeb6dd1451667a9dba229d1bfab3adec67b2cac087133d8c987c56a73b80bde813d4bcb058bc765cc51eac453a721cec4d44423b278fd39d6764cb642ef8f0de3bd9350d6cb1cd390f1dc2b04f8b2d9dcad9e33f134e9e5ce45cab3b0799815eed1452e711ea76e9ac2a4f2e74df1a9ec341e0addf1eafc714f5e579bdae3b2bddc44b61be744f35677caf3b0795ea2d765ef3e38f0abaf173334c6392b3131cb9a36f1c664a39a7563b9ac69ec84453aaf19b5d16074a95fd67f)
(br 146
(pk 7 21 0x1beb6b6eb9d16edd72b2a71488a283cf65ea7bab6eb1e037fa9e55391b639d3dba22c79dc1e65eec45ddcd8eeaf2d88a6dbaa228e725bc3594e8de3db3cee07d79b67eb5d6ca21691c24ea50a9c37c5c7)
(pk 9 28 0x37abd8f5b9ed9a844a2f18f3bea4bd658e5a7c1339cdb0d97bf166a86fc71dcef650da74ef7add83bd49c8bca73bcde6a1cb6d89872352add5acb1e6ac7e35263ce4745e0b59dbfe383963f792855accdb1d6ee6c31e0fdedd59750fd8e393b9966da6d45df26c5ebbe37b53de6583c364787e9c87e6afbdb7ae4df3bc8f06e0f85c7728923e269b2ad5e7f02a54c8a5bb1e3cb9ab49743a57363c72ca23c7e6d94795dc20d6261f8d47f1cb2ad8ec2b380b9feca7355e9b39d674713c6bca9afb380b95f4e5a0746ed73346b51d25d32c3c5e1694b74af9d156478e75b11147ef6f8d66a35a9ce6f50b8fec7a29b47216972d6308e9b6ed997b321766923c310bd1f285ada74781bbe47e8d9ce78922728491c0b94c8d65a3537c441c6de841bdac37c3532b235e3c4594db658869e221cc5578d48b8f12849f5ce54a9c9e0f07c86359445646de3ceac0b8d5ac2101753a19938a29378fc68435e8473fa0fdfe6ac7a7e9e36651e19953973509bb2251f1e6ba247653dfd0b5b1e738e4d764ba4551c0b966aef7e1086e73b078e71c9d111a92e5ead8bc9f63d0badd15ba395527))))
(pk 8 24 0x1bccd4511638bc1dbd0cad7a939d3e1159c797bd6dd06bb97aae12d7aeb6b18752ee3beebf4c38f638a5363b17bbe12c1d8f758295ed7bba6e18ebbd1dd5c945aa21456b6eb1c5e770b2c76b6e83f428b7a39f76251f8735cbb5888692e91c6f6d85773aa98ec27f15491f095835e3d4edd64ce6a29ceee72bd1156f1281daea7451796da216a7f529b258fe397536c1ec21f83edd51))))))))))
(br 111
(br 122
(br 104
(pk 4 10 0xa23941458994a9cf25c3ac279c76eb15)
(br 166
(pk 5 12 0x19ffd31b4df286e68e6e84fdc791df9ac050f88448e8da12fcf50ebcfdef)
(br 90
(pk 9 27 0x1df63c098738f82238c8ce2913e04c7bc46795894b961cabc6a3d63c6f2f0be2c57978d4540ff788f008ecef0fbce8304bd5b9a1db5d09744effd2ac05ca7baa9eec67be86fc39f95ab09f07ec6eac0b7eef0ac7c738d51b9cd653bbf4a851f3578716e19ff516531adf80919e2513c8549e147424f45dcec38cfc7a0e180fa08fd2b128e445a5428131512d3c6a0a8b8d5bb813008299f4377b9c1d1f5e67d164695772788b74d63507a0d2a4fe9439a0f9c46e70de41fd2b3cfd597e4561f4980fdf923f884b498950c7a46e680a4f530264b39aab7e78837cefd67b7960f1adfbab298ee534f2a856e72fca88e757afaf136f3564a8b23e33cb0e161dd056e533589302b3d192cdb1187847fa35a7efceb630bb461f79c6a05405689508eed580b5a379da132dde35398ee470a1ceaf1277ed6870636c966ace26b0790efcbb6893e0f98de71aa0dde5bcf27f)
(pk 9 35 0x3f954f7135408bbd2abc2a46dbc4a73c099e3d46e69b9398673b756447ea01d10083e9f0093c0a81afc9a4f3c2dd49fb5268bbca05aacbf23e623f79045515623e9579cd26ba9354d167b282ff4739df11e181605aab28ac4abf2862370f81f02ca254388efd6de9332907f4760b2bcaa5627da889fabe350945467e3c2a85a375438f8c4c63195e4f3b97cf8b9d0ce7935546a3b5f95a8fd45c2bfcf51fcf58fbab0560476bf2b517bab7509e3f7247d3e26aaac47faa1a4c7e958c42c3993cc6b926a1b44d1fd34f51eb8c9f7560a1b8eac730b268169e225f30345d7e5d7f56a40d8f1a956156beb91d1e6b1a93d2a22532ec7a028b82de72aad5f11ad1814f95f986d586f0c76eead7c9f2ac67aab420f606f383eb51cc7eadd7cecea6307c6f734eb8f0154c25416b3f58f5c9479c4131d88b420529bd8a66a3bfa9c4d60527bacc70c6acc787c9f1a867314677ba80b1f13afcb424f83e12b9a77f5628fd58743c867b9883ed089fef3b0521f35d3568ebc4305af8264622c79ec6ad17b80b29acee2fda95a5df9d787))))
(br 115
(br 162
(br 179
(pk 9 32 0xaaf34498a4757a542ad26d2704e39b614da9e7583112aaaf61c167630e27469557a478f8c51dcafa91d5e2f11e24034a82da21a88ef3d87651d1cd75d73ad7d42826fc2a9527abc08043b759b68b552fe6bbc8f2556ac6782a7dc78e68fac7ab9b4e6954047d42bdf63cf673b88d58fa31015784cd89a0955d09a12bd8e152f07587bf0ef1ed301116efbc1d07449c5560a9e79db186add7adc6d482ccf08f73a1516ade25dec6dadd96753aaa812dcc74b8bfd6f7ebce211e7b6e65f4595d0abe80b1cbc7b1e97c035f445172d1d6af5c82f03d096e636865469e866c9519e957bc7a897e026ffcb59c5cd1b9ecfa1d3ac376e635c4b3cb75104d970efdcb7c3917465b9ec69bb3d3aadcbc2f712fe545fc5175020dc798f630bf94725c5fdce4639cbdd4a3c2efe5871171251e2f459969504c8da268f6bb0fe7aa9126fc5e3b48e88fde25f698c73e902d724d61d1f28fb5d49c33dd5ece28b8a71eaa6ecaa2feca633ad5ce2d58bf09b52f8996e325db98852ab389d548093c275f8bc97712dd18698ebc959b2b)
(pk 9 34 0x1ce04a3c9686b74292e49125ba197b8e74a8492d6eef8be95eaccb15f42be9cd2dc8b7f59caa5135615758cb6fe1fb7314b4bbdee1ab38cd2ad09df4de38334abaebdd4966ada10a94286b7fe32dc2dca4ac25997178f48644e5bb88b57d6e64f638576abe2d0af9cd3d88b8efc2775884cb719ce9516ebf7bae4be9ebe8852addaa94335622d2735c4965159e470d5d78d5959ed2584ec954d97c5fd6704c76c7114928c595e868c4a9a1513dbbe8c8a39137785177c35724b2930e4cbff7cd5b970e7b7f36e5452beace275faf84e76118b31f8c8b925f954ac739788d3c55032b54d0cda142ff842a91c9522bf158edc71e2ac05a7df8e97e5115fbb7135608bbe956d2bb29ce8d913147acd2d09c72613bd851712f2feb7984842fef31c8d2a21e5cbf1d2a9109d84442346ecc6efaf0d920db2963b26eb72ee2179d9ab5321db38462cc0efa73))
(br 174
(br 90
(pk 8 27 0x3b9ce72e2fb13738262beb0edec77bd0fc448d8e39126260225198a4ef91805c4c6835e1a3197a7312947ef1c7df1f46fe4daeead8e8b0ee6f6b428e56a85bcd3f75c8eef71209051e7e1f1c1ef9e347ca5af9eefc6d17f378f957891f4726bb0e4b5f2bd7d8b95e342f47b78e69de294312d4fbe2d258088403672ff26c7af6b9ecd6eacaf35a081252820a6bdcf3c5b7bda6e71dd1905e50a228b1cf195e5e894478e7cae6174f11320518b520dc5fdb7b4da5b4f2b391c135888a809af02856ba2c7b38b768bbf095c704ee469e052e72ba0520bddf904adf12d515111ed19058e46d63bc5e3c25a19debd7e65b1ce3ef1f4c6d7458e47714b973c8156745e3cbf2f42888b42a7f)
(br 78
(br 234
(pk 8 25 0x23e0a11aeac9e4639ba9ce3acfced75890e7c3744703f6112962b9a17316381f8a9567c873fd651ec4db5e4da55771e2da25c2e88e39f2ba2db2e5f855549e26d8ec4a46c22d28f1cfacb93405d6318531ec613cd9b536662a97f001ebb2637abca8463b7873295f45a02b18c7bf8c62acd53c87224f16d063fe40c317fd2579cd0d64cf60d4d51edd6be579cc5f5520811135882fd61a6688472c99addcea12c1094f20b9c02eb362ce738be0a6efa04af99ed73b0bf1c0b3184bd586888e73df4784a71c14d9cec71cfcbb266b1d98e2b8fef0ab12c78bfb49962504ed35f7f754d8f94b8d63799804aa6bba3c3795547805035e34d3cb41249a6f08ab094df1882f6ea344c9584d609d7c52027b1cb1dce33ea917fabbf2b)
(br 171
(pk 8 28 0xef07ec4c34aa659ace6b6f20e3c65b9d286fd16eb12f79e25fa591963349c92e942dbd94936f8c4c06fc2e83725db7a5098cc4d3b469efc717f20c7cf22a8525fbf25d1f35b8c9ebd32d285b472c7127784e130aacd79b12ed26bc7d05d68c09462fe5547cab71c2e0cf0b1cf2eb4dba932149185ff517f25ebc8caaf711e987a07ac14f5a78fa75b2c72c79ac02c7c58d78477df9b61a9be32b18f37b0825837e2185)
(br 227
(pk 9 27 0x2ab1e663def63d567e4d3dbc9aaf7dae6be137f942616ba053cb1c8224092ffa43867d1e63da45d34c2e77a7e4c66bad279026de9f961bf0991184cfcb4aa942e55d972f424d8fde23c976de9422a69c4d842414eba0df93765c828cab2ae65c38f79ecbe5f99c282d7c863fbc94c6c74a1199ae9a70a17bf31e73b0a508cd8e638dc278f97e3972e27852fd858f15095e42599947a3119cf65cc79320a84ce163e6c2ba4eab09c8d57f934cbdbf6ed0cd6331130b8b1e1992808678e0522ef238f2e25c69efe4f3634c958f31809c839250ab484c1293bbc05cba6c484f27550bc735e42d6d25b1e8dc9d1f15414224138518fc232a8fc4a627de5fc29dec69b189f7a8f11c2e18fbd5de306fbf7b9eceaeacbe249e2fe39caa55408d6bfc78cf45d364a0913af7082fee7954f923695f828e7c71cf6fe5f97c48cc8c033677e1c4c957f93f955212558ab9be32b)
(pk 9 21 0xdbdef3be148c47c0bc8663ca3d227cd9d5b3cc2be3cedec73584e73a6cbec25eaadb4487d13b6b135c32dd9ac67935748fe7bcccaac7bf1ecbf2f44c13b1188b49e12f88f355d66b2ab1d0b9e5b79325fa0e3caf0372fbc13a406fd0a4669150571cbf3335d5633c9900b4bc8a3c2b365f8ab12b2e8bcfc84eaa4a4d9a71f1892c34d6dbcfe71e633f9d25ebc896ef0263c22663f1c9b4112278e68a97cd6c763d545e93e09ed8f358ea4abec7bf1f82aafc76db899cfde1ce27089aa4c8e794277cd803efb458f8502b1c4f57b1e8575b0a311abde4bf3cc2e1cd852ab1f18af827bafafa8b1571e33d364a2fe3825c4c7a7823df2279c58f129be30ca03876de8b9513125fa4c4a75c76fbdc73955ae9b4c4ef88e9b1f86f9cee2dd8bc4a279cb1e7b1f52e04b9c4a713d8df4f2fa6c4df1d79d79970fba49c37825acbeeac7e12b))))
(br 96
(pk 9 28 0x82ed63925813551cdd60b59a9e43d28862faa95b0de90b910d7071e1acad7b5e71314db9766a82f85cec7933555fd64174f39a3dcd97f1422af1b9763813759c44dcd50fc2be5c72788fe277387d1ecac69ee39c357cec73a09cc44e36b0e5c6c7c78ae9c77e22d484f7a2ff87bcbf758ec75c5d8987e258e7c2e42eaa1ff53aae75c8bbc45fd7aac71413d889ad6a8e6379cf2adc6e6f78066c1b971915e77c9c975f56ab8c72089b1ec4de4be8aa4e75bbec7922655a6ecb84f849486713590dce51e251f5ae39112a8ab8f1cf8aa5a42e9ec28c6f82f37fbfac3ae4ccd417be67f792e4fbf1df17291542c73f5ceb78804eb2bc0bd1e734cfef06e3992d5639dd49e3355d7bc559db970deb25e3e75bc904e725d8e726585533c7d12b9727f5a31a26e72e5af437b6d3682dfd142550def72e3f92e3eb1e09b1c85d1b099639d4b6812f539d72089f79e425af35ece4bb09df8e65b6a509b518fc3175bbccb6b771dfd473e3e3e409e5a2430dc8f87f7201dbcf12691b68bfe9)
(pk 9 28 0x18f3ba2c13665dc6cd52b9a321f89909facc7c6e3d16888fe7cafcf10aa15368f8cc35f1e33f5e56788f167a1479ecf0127867d4e69e7d7928aba61c33670ce6c1ef9f7a18fcb1e552f34d261c32f23471eeb9aa1cb1e5eb7dd639f1502bd4e6abcc7cd8689e4de3c0b8ce7271dcfe1ce050c7a45ee415eacc7a78e66bf52ac5ff085f738b933cf7cf6b9df785579436b8e7d65c7f6116947b8cee8c9f2eb15a171998f2fe8c18a1829eec0c81a198ff91e3de3d2bce663c992fcce3ba69ae2a18837465b791854829a3396f35e3e3a9e8509df7263c2a5fc3179d20993fa2e8f885fa8107b7a73d9572afe86251f35e5cb7a3cf121d5202f4e2e221563ebfc798f3b1dcffde19fefc21284e2f3e47f2ff0a0f78f48fa32178ddcd077fbcd62658e4f6b92ec20506e8fafb6f1fcf202345fb6ae7bc6b8baa91d86b6f1fc8cb402ab0b5b58cef47c35b78b4ab1997f4b))))
(br 180
(br 90
(pk 9 29 0x209ce45cb973b28fa2d04a08d435f082271e8c156246a550ce74f3768b42b1ccd5bbab1f45acad11488a2e2513e55267b8ef5f7385635a13567b38b4c963992676021b956636d6ba238b7ae46639857871d1e68f30ef94287f4149872d28c06f8f8b90c34f91cb2367c8b926d0b28093d0d2c8bb561f45f37f76e364ccd129180b1f8eee6b93cf8b4b9c4a4b31b420a0d31c0ac4ccf61dae4f0d8237a2c39dad08ec54f882b5f17cedce8b4a8fe4f12d1855944a7b2f0becf1c9c4eb6b4aa1919ab756e30920a79def477c471884af4122b0dc31c38efe38a3f5b0e316ac33d21abeb3bcce3235651ccd8c1fc5abd6b4600891a06e77d963bfa1067de123fa542b6b5e852d59c5b98d5a30cd8ce7c311dfef19a5811f81b567c8578704c61e1a319f234b1b7f10971cb7356d0a09d82582059499aee0d69343eb23bd68faf0174708de844947a4606e25721fe18776ba05cd)
(br 110
(pk 6 17 0x7aeaccb3568ca147d0e6f7bb87a73748be031cd152e43705b1e1dd8f0ac14a9ed5e7677998eed32adce25e1)
(br 202
(pk 8 23 0x27152dddc157b55233096f904cbe737bccb2e749df8e778e89ecf8bf1763c17b5d2da5177564a055cd1293fe21df4763c2b05a4d2bdb4ce2767f24980b1e1abd0295877b3d8718a3e85c0b4731b9e31ca97a25ed63d8e2534a66b2623d0c4b256386f77ef0738fb70947bbddfc3eb49783f1d31e56950943e8afbdd5b698f15db93c66deb262f48ebe44765f53e2da95388951f3199f0e8c4a84d2ef8af081ced09be2b72ca851f1fc042ea25d1cf8c456eb0ea176139ec7460947ed328f0589c56712ad95ab)
(br 112
(pk 5 23 0x30f05bfabd23b8cf6f88bcefb6f2ac4b331cd0dc3373cd30b9de3f32d7ac21d4a9ab0d)
(br 96
(pk 9 24 0x94573ea3f6d5e81fbe51736fea63d550d19030aa96970948c6abd9e296061a224f0ef72dbdf25f71957d642e8bae4be713f93b75b5d17e50e1717dab17957e22790baf9c4ee559c95e2f11a79dc556ac2a5b4be3b2ace7c271b60b86478cf3d9d6eabe11f586b595e932add59588da6dbd5e9f97188faa4462f8fdcd2bc957e5d581a41af251f8e7c6bbd56f7195e5e024e8c9dc23291ddaf1e00ae41be066b244c0363b5c77ea1ae0b6b1e2eeac2941c79ecacea42e606d75ed70b1bf938ad7a579051b582ce3417b09faf1303703746757ef9aea327775a795e777368e0e8f6d8db31c21d7ac735062e962797ce69c425823b270091e17a4f04dfc8f1cfa17af28e6bbf16b8ea751f93dd5b8c523b579c46f6b9ed476d9797255b5dd64f1d3ab7517bac5f17bbe398eea56c3de7783f0a157ba8d61589d7d54b1e552766206ea3c2b0ad7d9aa23ccb63d562f858e61560d270e958ecde779fc469e15a8f85ce004f6250990333434778f1798f5e4f7797d7a1c9588f47c4f088d39d1739a39c9f5e5e82857d9aa63f517cec8f9593b089a51e2e6eacb04e9e7bed6af63b4ada738aaee753e9819d9d70804fe47e18e72a9587d2f0dcaf39e9)
(pk 9 33 0x694d3cf35cf8c670e0a139a73d11c15a6ab9a2e0b0e6e1cf7bc2eb6f1b78fafe4ad7abf2ef129b785d88e34c39dc091735a19d5cf051b7b3e3e2f4efde759b669c795b289fb79df174a9a5cd47d542bc4594be4a2b274644d12b2c2709f6f179a776667f31f30fd61385a571c277c425c70ad540a4985d69a3e6235d13e23c2ec209cc3947eaafeeacee4a45d873e7acbf21661e508ef82c74e302db43aefe98ee394f1c408b91d244ce27c9ec3f3313c1582771d8f943af3fbdf076db51d5e4f2fef1d494ef8f0bf085d6de65a59b4b4447a734760582f768894058e6c23a18bcc7868b5d593c7a4d75d71fc1631e8e0b311278728e2bca63da473e33cad8e0b1ff8470cfa3c7d12e8f94649a31175d685ce7b0a3039c0b097c9ed135873668ed5e4dd268f525d1c12e9f7156170c5b61b0e7f2e7a3e0b0e87e4986e0565f2bc449c7e33f5059c4d6d179ec3903699ed72052195ce2e15b9e51d5519656ac7784e575e77a78564a951145cef73437b9cbd390acf3fbc4a8f869cf5f0badbc7b12e3c1b996c2552d5a17188143aab))))))
(br 202
(pk 5 12 0x5eb5622ead8f36a78aeee8ce697ba1057089d365f)
(br 96
(br 186
(pk 8 24 0xd617946bc373be2d0277d1c81bb588f63cdd9bdae6d27739d627228f869df46f7393dd4343aaf25d8f2fe4b05635b1e5fdcef88e618bbbad1ba17258262d551ae09ab38c6257945d6d71786ab8de3e8e43be6296da0c5455485c7237b68ade46b2736954a2e73e210aae9bd056576913bab1f4426bbdc715c6945d5d54baa6c52a215c275e2bca12508fc044ebddd1f63c1d4b7c44bda41273f95e06f23e1)
(pk 9 30 0x1cec9b1cee1a73570c87e31e2f1c555ce359bc2ff1f3b9b609e912839d471e250b7492e0eaa8aa5e7220e86bc391f5ae6b2f5558f4d938d3a117fc21557cd6af614d95855af5cec715f58eb2bad7a3baacbb135bb1e22dd8943a91da92a95dab2f4d0be52c39c7e7135a2e9b64c70c86de8ec1b889381b81b815731f8e75834e4768b8cbc74dabca2db0e4396faf7dcf8b131aef7af454873f7a6d9434738a3a90239fdce62af51a2a2572bef476252d0bd2def4b1dc392f49d3c575163c2e2bd899dc621d3522feb7392c3593c2ec7f9a042d6711c9a122da5741ba8e4e77c25e8ec4a7b755b889458f759dd8e616fb562b845935e8deda4e552bfac1320e3c510dd8e3bd8ea25f93792ec7a6c1fe173c6e278aa2bbe4273e572ab73905ab72e011a0d8b8a3d465875dc723ad3c5a37a084c6bc7247c7a6cbd13a8f84af8c779c9dccb63cbef8b0874e327693adce7f))
(pk 8 25 0x6ac78b9c357d6f9128ac1682813ae2e37d2c8bbc8e473e3c68713331ab8b1dc68678e28b1c4a7f2f5cd18f7a0690bb9a2f7545de47374c545aeb3e48fbadab0c4996d368b79fc75b5b57175535eead192553dae393e4feda2d2bcbc63b58bdce1c8bd04bf95ef263cde63cee5c5c02e9259fc5418bcd23e05049a5797f6516b56d237855b5ae738e6f4da63dab05972df1abc0c5ad3015f473389ec5e41bd31ee71e45442eac6f8dc3f8d0fee6aba336a325797f02e1))))))
(br 171
(br 139
(pk 9 26 0x5c8cc7f05b2a321e904de8e41e42c17539cc64f8bd87d610ba1bf55bbc2321df6fc4a684f4667969ab8cd33de5a6c42530917bcca28b1483dc6b5090c1705c67644d3c5fa31cb0a6f261e68c9ed0805c4987a8266d9ce837e31f19e62114904526abeabbbcf2c71a0943196e68f5935eb9717bcb4d885a945a0bbc8e483f4115d05189e9f43758db1af997f2435be829bfc9b49d625de7928ed0afc61ca887f0175e8d43a3948eda8c5edf437ad16718e71c2b879b6575239568b1a87435d665b43e6230e83d1f31bdf685e673df821395ef797d45c91274a6ccada8607eb896728c335581fa108f7e10620fafd5c0516c2d085147e69b6adac5cb2fd5caeb976a5c6eb651ebbc31dfc125c514fb42dd21e38cd6b38c2964efc514b88f75042feeb253525e633ac3a1ad0f7de8bf39ca5d6c7233317a4b464badcf2c76849f28956f336cc6331460b5669356e327d0b87eefc35e5f81dbf72e5339d18d72409f5865e265e09d49de6628a5d160f0095de6bf4f08de77e4c98e6277fa10af8e575cb8bc1e8b6a43a3327bf9799b62ffa4bf3955)
(br 137
(br 133
(pk 6 21 0x2076e8b12b4a1d027bd857b0c9f07b74c20f459984f8fca412a77e27c73adcc61d096394efd9627f525fa5c8602ed0e9070cf7f182518a6d62f)
(pk 9 36 0xe704c4b84c92acb9f3cae1e979876869874a2e6fb04c29f30e8475a6a955b5c65741129186eb9271cc3163f8e517308da8caa1d128a92ac1eade6d8255d8e718fe1287a2c732412cb2fac272ecb1962577cd7e30151eeb2190cafc60bd083fd780cdca2ce7099bb07916b19130c7cc7a4ba2deefe49f685e5bad4c6794d0d0a6f8bc0902523cf03225668f3e25023f07c513ea132d166b33cbb537966f8bd04461e6f06205d5c2543f385dae7767a1bfdf5c2ba5e890e2eaf1d6f353796dbc7f1caf55e04c3d04df0b1ae24cf01741da11eeccd1fc728b02c3c13842ea082223de7d7f30261f1ad8caf8b9be2f42c6e05e5bf065b9d4c47b28f445c6d2a2e0b124fe1e4b8d784dd8bd4ba4bafa3d1fcef8cd5ecf3340b2992e8babcaa3d6e8947f37dd63a82bd1ca17df036dcfbb33447162137894467f2e6bc440bdd7586fc735ca504c3aab280cded9cbf614177be631299e214927cdf11335b4b3bcb33505c37df4ef91cbf2e629b3da56d14fac9f7bfbb1fd7a820f1c8bc37a813ae63693a80b9a5df428a4f35317df97ecb1ad566be84236b330697f57987739bb573761363955d76e02485f48cda9b732d91372e83d4818cb379d75caaaf2ba4b422f5f))
(br 133
(pk 9 28 0x119c66845fd87798253ee746e231ced512fa960ec315cd465afa48ae5e4b88c292fb9dde69a58f5a4c9f960fc48093967e3c3034605dde2534f0e63e375e98c161cfe6be39cce1c805c25257c8cc7c582fac33033adde23c66e30e996e75583f34c96925bc936963c260811d312d1ed79e16fef30fb798d8f691290d044ad31aa684a24c39eab9a55f45ef57795c447ba686b50598d17798bca62507b1f9467e390ceb82639107ee71ce2483a417a1074e77594dbabeb260b6841ebd6bbf0af9335ed51d7d2ad1f42e32727cc3a7b89078e782232514d2c838e18ea4c6049ce9c78c757d08ace33594d6ebe895a10ebac13ef04de83a7783fe598e8c13129df87056ef230660856162efdc0bca39dfc8268dd87058748ccc827629b6f63377a4098aed6fc574921024df36c52eb17b9ccb31e1bb42033e71187cc78dc4282c38264b51550728ce74d8845fdc65fc5a8e92435f07e1)
(br 121
(br 52
(pk 7 22 0x39fbc52efb0ec731a14091bae7514f998e8d1630ef38605c46d58bc2953377ef9de6fc104a18251b1cd4c7e844fb42ab10c87173cf42b38e75fef0691b9ea7ca225a1b2c4b10387a66121df8fe826ad19a58c1a92abaf0c7334fa08957a9263d18bf462463d3e3777e25e78f1d08bcab2490a0a17bcb5458a49a4302ed0927bdee2fe63d26f248cc8da96955)
(pk 9 27 0x6860fbab3cc628d78a3a910bdf56a318d0b06f59476ecebf3078bd168265b52be0d558ab048d212d4d72f97609860b17f7acb9df7a27d2c1a4c9059603fcd19bceaeb10bbad1c3850e7379e4b728ae46ff3d32fc5ff7f99e6e732d7a39d08128ca2147aca6b7639ce3a5f19996392f5ab552a99ed763b8def97635078e4ab10918925c4c8abc21741b9d7a6090b3bccc07d797cfe850cfefc7c91ce39d8f03cbf0469445e210cfbf64cd5e848def88618f9f7a3e633bf48a2ef39d5c678ff24ef2b9ce0fba89af1deaed0a8e46448d5a5aa9deaf45e1299e9e6696ec314728e27bc85d761745e45ddeebe679eef40c2b9f7e1c86ef61f5c79a3b5126c77e6ac8ba3231616de8f8f943125d98def8bcd5a59de7c919ab851d75d6a5ab4abcbfeb0c39dbc930a14d9cd5ae4f3a60cebd562ec24c3a47231d097ed0849453e4939dde0ea320aacd584b427504eb94cbb0a5ce5aa7d0a431aa300bafa2efc2ef1ed09e70a4ff2e6f2498772ee71ca1412c7b493e8c73fb95f19288bec78926f2fb3dbb57afa51822363d2c2f8b2bdab572fce37394ccb63874c67919813d239f428b0bce4576aca2aa3f))
(pk 8 28 0x1ab6d3a8bdb4cf2b0593ca66b369bc47aef3d1cdb0d8e1d31ecf96e7384feb8d4307c7bde43174ef73d1f319abbf0cf2fb1c343a73c526ac73f7df9e7ac29f5fe493688d1cf8678ae4166963765218fcea9e72ed639f1f259d4bf98c71b9ccfed31e3fb4a31d7bcd7d61bde648f3d1c622fe866385b1e4f9e5a932d5631e8da4d5aa835e117bae49ab2a909e714fa82d0ac9b287f361ab1fe192e2f79d84461afe5e711c319fc26ace763916be43c798f0e82c7a4f3e75c464f6bbf31cc30c9b3cba3884d486df31cf5d6616b1aca68cc73594d3e14b5cf1e1af0e4c5597833f56acde13c6b4f8d69ae4d5899ca63c9e6acd62b55f3)))))
(br 101
(br 139
(br 220
(pk 7 23 0x189f5b7f612ae647f0a8d472616b22efc21f1abde87b365f9283c4e073b6fd84a28b011977983e8b82c81afde68aa19cf0fcaa5ab7c5367981757f5973c805cd5a18d5a8854727957332aa27460bfb585febc1e6ac8c95de602f7e39cfe6a70b4228b52b399a5743af30d279eda1611aaff325e918febf617b83eea0d7545c2ebacd58bbb94f8fa23cc939995512d7a4fbaf789)
(br 206
(pk 7 22 0x10c2f460b3566658d37a6869b288284ab0c5e8f4da19e90d0be1218d5ab0637edbdac3d1a1ac54fe289990ecb80ba11192c045eb2e5581736c2ea53356d083e354f82fe2a1a1fe603fa1356634d84cf207f990a999af5ef79a1271d4aa1ad74f70a14331c3e05a597e4bf3154bf80b8aad583f791558e684aae7d49a11a9fc5f8d1f4e2516653e6649fc26640fc32af789)
(pk 9 26 0xaa39614f2bb424f8946bcc973350d7d616ed0a7139b7e9532d16c759c5eaf02a1e4ba2d2a855fc11adce5f9a8d66269f511363519013cc7e05988b7ae4f10fa241f28e51cb78bb27c480ba0f69a6af6d2fe07e2463894fe94d59b5e428a2e15eba3e8426b0c3d81550e68902fcd0c9e390487c961afb89f2fe02553c9ab574632c75b5849c516396a58e1eaf04ca651c25bfa544a8b1ca8875d678c5065523713b404bf6acbfc204ed02e1ab0fb9e9b0ae1ff30e57e122ef6954a7d43319fb4bb7585d4dbce8e13e7f3e825e51a15de22eeb5e464f4aad4351657df954662aa989eaf271c6ce57efe0f13ca78413a317a3edfd0da138b093dde2b99b70343c4ab3b1c8c6f947894396d12add04f6ddb1dd6928dac86e2279781e09adc421ca8f2375a0b2a5a168b1d4c212382e35b9c276857e9219a342a5708dfc9dbb0799a2f38a152b7d012bd57799ce2b9730ffb584f3d0b5a154482bf45a1e64da5723664e71e599952f48c0b8739784c51c720c918d2e5eb42c751c123f6649cbdbf2fc5792464b5e139ce19ef433512bc2617c58e74b8f2d5b1cf37539d5f7e3955e3)))
(br 165
(pk 5 17 0x499b1d476d45c243a6792d871df8dde58598d6e4d436b)
(br 137
(pk 7 18 0x2ce4dbf2ff0eed8e462308df8a8bcbfea5fb7c1bee35894b947042fdf9aef415115f84a986b461f517bf757b8e89bc60fb04d6539259c04c37e952abacaee708cfa1ac2b72983d0cab99)
(br 119
(pk 7 19 0xa97ce79ac1f0fbe6511acd4a618cfa346beb05834f21cfbf0b75d22fa9e67f22fa53565f9afcf5ca78465fcc63139dd5a56d139bb2799c2a5f0cfa6aa3323fabfa4b4a1f18917a3862f30c3e1a0b47cd598ddef359779d8f17ece34f1eaaadeafe31fb9bb213ce37434b)
(br 159
(pk 8 24 0x37606a7c4956f307d84972397fa103ef332d44a6d6174be5fed1ac1ef2ce22f298a81e5f9248ebfcc8d086814cd318bce20f3d91a5497f725ae5d5b42ef18a70c234f9acae86d0935c60f8efa55e671a8b9cbf5301f4db71ad6ef138d6fe8f2158cf3eada0551c122c837f992277944e3138bce26faddde065ce128e751138e41e2fea35ed06a9aa9a13593e79cdbbcbf122ee3713e05c465fd725ff52374b4316ab5aa8e8d67b1a6f3ea4405cea5fc82f724dc6e28af96f8e2a855d56eda1f3d)
(pk 9 34 0xa65fe854713e25c62734c8ed48e1d45d9756a82c4799029c442f31797e7f0cbc2dfa338814f66b4a98e42252fc2653014bc3a5fd7f26d8e53cc8a99911d0acb97ed0bccb7cc892fc7f65d5aa0b2895d963686b5b3235e878e08274665b8c358a9967f1984d9cbf1ac237e2117af447c13ccd4bf659078c2fe2415b38781fc557a2517b1c6612df66648d08fed627388bc42eab7491a8bfb9c67da124c4e559e2b951c0a122b4906b9cc60bc2005c969f6b08a88d7b4cf134844e0e5ad0a271992c2613c905aceb7666b79238a209f305445a137c4b7e5fde80bc679a2ed610bdf93041dadfd63d1ce1531c315cdad6251784b09879b14e18d7a12fc3d24c3c60a94fac46e363adc4792e0f6645ea2699194427aeec07fcf79de679e3faf5d427b19ab7b0bce967f20c82c0a0d6dc4bb9f3cf5cd1736dc8256f0cf3b3896c3b1f32684ae5fc0d83d465daa5f97e57257c4adf8e57a154596e46e76645e2755))))))
(br 206
(br 162
(pk 8 23 0x29a2c9663429c58f273568571bac7d685deb56e9a153318ed177e22eff08ef79b0df89f8f15071af63caa1b7e3b39a1e14ce60f6eb0a89ba5a2791873738b41e5feeeb90d5e5ff53af568339a2d1da680b0ed4d540b7992da22ffa102c4b61c9f3b17f0109c557ef39ccd0b5639a00ced36f3eb87342f7634aaa2b079eca64d4d8eda7a9a17982876f38302cd2d08e676953da0c680ddbceca605356c63bcec25725a02a7c1)
(br 102
(pk 8 21 0x13cdee72f544d5b1e36c8f1f25615e1078db2ac8de68e667da1953ac9fbf97b0ad215e5602eeb4591b778ca6660320f3894d0bbb047f1b1ed2855b9c5160f25b7f4ae390d5e7f31e39aa8d63780b8047d2b4586b758e09738e7158fd0c51465eaab48fecb073739ab27b1e57f5c104f92f7a8c463f0c47f63b7f2aecb88c8f1ad4c4b51ec4c66d2c2d0bbc554ee5180ba23b4235a2f1e2f65d7181ec3de359588f30ca9f163b9c736086f41bd1cfba4113f2a0def615e83c8297796832686feac575e6b96ae3cfe1be1402ec3805f483d05a163c96eadde69bd299ab4fbf)
(pk 8 25 0x1841fd7b1eea466aefcc65117f09f32c7385ffe28c6bc71ca88a205cbddfc47afceb2ab1e6875c55eaef3495a6cead37a0f129ab2580b9c4de1cc68d2d62d6a5177527c567384b238e427574736fc4bef0de478cfb8c6e103be4eef7387ebf11e72da456553d83c8c7f38a99017099c65b955deeaefce37b342cb38c7323c712e1e5113ed2bab418b5acbfc245d341cdf25ff507cf6616b7969b39bbb1fc01b97788f1bdce1ccbf89f2bafeadbc1f0bfab2ac16eb0ce46eae1763d65c9f11b9dae5109d5439efcab07e0d84316878cafd4bbc56394f1207c3f0d2adb789c0f82d73de631506faf359449eea659ab0fda133)))
(br 192
(br 155
(pk 8 26 0x13d3cc704db18b7f0175f5bb45a0c4feac9227739a939a4a27ed5de29999266c13a78cc3cb5851c4d6be8cc4e22dd256fd055e5635ad4660913826e74aa1405d187393a557ee5d0a8b12af7446b5ea8e2f078943dd7b27d59685a635a919d593c73fe483051c61405d5e42a9b422591a7c35b764fca951ca62ec375aa191a54664e0bc0bf7e114c4ebf12b9707e39a238dc9ab31b5de5ad541a1bce270d4ab74441e826ec1e82d7eb8f)
(br 139
(pk 8 28 0x6ba4f5fb76d09ce828530afc9c73ca8a6aec73aaab9d05efb9764d24420f804b9bbcd75bfa476ed2ac39907ed0f962a978d682cb04eef6fec9b0a57322f3b2fdec10a993dbf8e7ac83ba7be7b6e80bafa713593e41274da548ce7bd09e24c69b2ac663b32c94d08e57ef34aa157a4409738df1cf8e55e8486dad09354cb02a2cfec98ae72092aef412f3c27992d3e2ac2bcea20139c73e84d6dfc122f27884c655deb08a29f223f7846240b9052c6b6f9cbe397d6192256f4df6edbfb0df9dec24635df93877c13a91323302ab92924d09393e639baf)
(pk 8 28 0x5c8b49b513563e9cec780b45ac3ccfad7932477b0fa163b26ba87f11dd9448d471af6e10feae611cbe222478f30908bcb58f10afa8b17a14ae2563945c435eee4833685adec47935e8d6e7eac5feec0a211d9bec9908ea5d5e8cf969441671758635a98a246d094de7079cd0496af774dd6eed463c1e93bb28e646beb0d1b44d7827356d6d096ae3d5446ed6679348da68bb1c5e5168888150a924b89f15af5ef92e8b4922eb70d492563a14ecf6390b5ce1ff5c2adb8aba153285178b99c58e5bb3cf69b6d6ecc66ac057e83cc95e2a85b9a34273599745b52272301cca6c4a23cc6da6acd6a60dc7c116a9527e2c0aeb5796bde3f9b4495c95d0945367981176684aa86ef0d5c85b58b5f383414f)))
(br 162
(pk 7 36 0x2b779043dbad08bc40c195545a5482c661f1c55738cce22aa8ad483e73b6ecbb68809e706c9b68353c4f861539a147a141345afc1e02aaa622efca78444dd5fad5eac15c785108f5dd97ebef3a6dd58bc342a7d18eae28957acf617ee8ccebbb0d4364d2a4adf825c457d26de4e4f1c4a3844f8b02877f0bd8c41551398c4466c9b0a997e69822a73)
(br 180
(pk 9 32 0x3935dadde2ab96912ad4c79acfadd22d4c762f158d7a39cd1df4782f31fc9d9585ba6699f57c3e84a0f2d0d29890086a545ad094dce106d0f5687bb1d867b53a9686e11d5f99ce03ed55f6ea6a815f315a09bb5f05519ce39afe7093508be5bcd0a0b753542d1277b42769a1d9ce12d23ea544ef339ab56e94c8d54b96de7791e3fb42cba95689bb753bcad7db4c6017d20df310554192d5dd359cd419edd5d780f554f05b170d39d2aafeb5aa3932d1695092b6d7995e1e2fc6e6ac828c83e76065da1b74440f3e87d39f1e2ac180905cd3d84d3dbce8b1de3fab298d345f76014d5f516822f1527ab8ae02e12552e581faf532574db11b2c9f376661551bdf3564fbac667b38df4af63005fce5495dfd0ad089f23c25aa5e35c5825a12730b9c554aa2c7f6e9d92aa673)
(pk 8 20 0x962639f49a7089ce784e5a8507e1fc4ab95e458ac5c3fa586b73c11598f390be723994ca2c751dd68b0aa1555960bbeaf76739abd725a185aa273ae42d41da8ac7d6b02ad613046beb0d05554835e0a9612087ff31500b9ca2c91c9c0a9fd865482576df38d5c29ccdd9ae7d4589c24ddaabce0f0d418ef1e8c3be35424567d3cd036eb09b461658af56eb5a97cb586d0a08b55fbb11b74e73b4d2d4470cab07bce5f68587e5474190d9e574f)))))))))
(br 102
(br 139
(br 162
(pk 9 24 0x2dcb93b750ec1e243abf45a76cda3d59c7e77b857f1e11a2a99cd0babd73ab6adba2fe0d5f8d506869222dd18b19661ad707bc8639d9ab3cbabfdbaeade7972eb278919db98c44492aa19f5d4c21c1d9bdc340faa82d871f45fdd592dae6ac768c1fb0b762127918bdb41543b328da89e3183b1cf3a4611557b03598894cae021da892a14c75474219f7675d5a97f07e339c608151fafcb52998b1876618b17f41288058fce5a92b851857a9cecaabf59e8449a14e84b561960e8b7c4c692c7d27b6e4f108bdbb2da09c5d65fb19e5deea026ad065ab0ba8878331808a95e248b0ed6e187aae0fa766341b1d0d67a11d704e2e35b876966ac8d16c719d841eb55117e3ab707a0a981603ea76a0dd23ebabbca2025b02b428617f63090d5ab57a4aae5)
(br 174
(pk 8 31 0x189e16a46b2179cf665821c21505506ea790910a743f292e30f1afe1485c99c7672abac4592fc657738a3caa57591303282e2aed64dbad233758557e5e39cdd9551855df0b337f1d795e2d5df878cdd8a9c70cae63696e9e90aa607994be082faf1ab09557e1f95ca4da5742e1f8495d2195d6a574cb2ac1c66d24bba98c4b8aafcaaaf4fc8d9bb36c53847afe4cb13554d36d75f594aac7b521ad83c865b07caac75fbab7cd322022df56616ed2e32d673f9ded35e2dabcb5473a61579781ec61dfef32c495c9b798a71bcecadd41078bdee0df5663755a986fd3c4f2bc8ca6e345b4404e6956da57b19e49a339b6212b8faef292a83cbfb5428b54feb26cfeea611b76aef318fe2f2d95d75afcd6c70939a7930f51f4aa578a373af9d4177)
(br 180
(pk 8 30 0x1dca6350e9d8770af72bfab0a93d1436832bc6a6b2153cef941a9d9dce7b50cfbb8543c2cb8393e6ad899db030cc68fa6b19cd71db8868d5b462cb0aea3ce8b6266f65434f3be6b39ed4ee3bf141e01e54a43b751f41e6b19e1735c08d5f5603a586c03c2c19b7842445da88f42a554e1ea1a796c0505d452229d39c0e12eac6f13e95af2dd4d1477c363f84b1caeaf2abb88b1686290159719b0eb5523b32e772e586f081ed7c3419ac9e776d02e0ec351d86d5a32bcc4c4f857700efeb535a741e3787a2a22c608d3c740df0a08553a91cdf05976f717b75548aa1e4f8fa5b9d8e699d1486ee3d14f5db5d4230de3a9e0e81c36464fe11db74a601ecd94ca37d45ba7bd88d8628f6db119a86b8e0ace8340eee29b53ad7e9)
(br 186
(pk 9 40 0x1bccb9b0df2a31149df17f37c7637d6f0937b789aa971ce0402f2850798544b7c986fa70cddc87ba611bc8a0984d46a523b9d14bb6ea08d52aeaeaebc3b570dfd62de38d77b8bf814de711d94da504f2572d94595d4bc0eb9dbb458cc36951a8bf81405d8e793bb295e7422c36dbd2a1b866cf257a8bdc7d147a96ba5d63361c05f68430de117f6388a09be0c6d72e8785a61adfcaf4ae53cdd73be7c4c4ae39cbf9bfe90c2953357d6190fc1ba226d2da654db4fc45fd65c6716824dbab17f2b810e80bb1cf2d62e8f41c5acbbcf8746624c6d8ef7652ec83d2be984fa0d97f17994edd4032356bb51513683738e26f1e9ad5e0dc0a8a130b5285fe2ca1b0e7d4a7e47d2e5b4baed6380b890dfc9975a7e5661db518950b1c773b4b209dc7d21a6cc224458ada8c5ae0ee90dfb5b71a76a0f9f2e329bace7436d2bb48c42584fa43772d5a61e654b32a6fddac86953599ab2e0f1986e282bd4767f16a7159d94360f87e12543855eeb35d949f19c62120f17f75abc0ad679756d58a2cad282c7358f53a39cd55e77259ab55)
(pk 9 39 0x79b626af1a8ec5e77813a13b1be5e36edcb1f41b83bd4365345854a0d2a553a90ec6f65ad417b429f278ecee3557a0fc866a3d0de8f31c33d0f79cf0fdf179b36e718b7f16f48d084bc4c4bd0a996ce739622b30cfe25ab581cb55b5737dee5c1b86dba26f344b77f8c5fd285e7db42a832e592ed217fd4844b2ecfca8d48bf9ab7c43f3e5e7e474aacdb62c62342739c4974a9cf2587b16f89ab257cfa50b1312da4144b8dc3f0db8d0cf965855b5660e6a5a4ee1bfbdb462224783336c4507c6d255ad523854972e59a7cfb528b3beda95dfc03b42ca979cb65137dbb389bb8a431ab6f8c5328b76dcddea7b727728d58cba77712bd5a0c96d4911ab23c684effe78db4b96953301f0e03e9088ac2e103bef3bad506cbc66a71cef23c2a4b96dfd160f298c467d61986a3a5cb18b7f4e93d898073b4db52b759b292e1d4aa2d6aea830d8570b69ced27f07ee357)))))
(br 127
(br 185
(pk 9 34 0x1376ab4cf4dccde615ed38d64437ae54ccca7986fd4735d18593567178b79ded7f3aa902c0b239b124d823937fc84eeb85bc9ae19f78fc1ee84346be8526120569bce620919b1d7ed3178c49323b31ded769b6cdabcae1a017f3afc12ab26ae74424dacc3f216ef19632eda46c799a88e1f9e566bd11a795d7e4de64acaf6852c6b858160085acd67c2dacc85bf4cc25e0174f803d0cdafc610b25ae49f5fb4599127d05bc489e3dccb1e33ea30eb86f18743aebd3338e6b45e6cab3aa59a2f246576ac4a97bbac7b1ca619a79cfa1772c9b1536c6e8bb5c658cc8c1f59c0cb59bb5e573c96d44bd2894d8462188499951d095d24bf865e10146b76b3639bb739c4d7f393e6d12bd2792ca2af26afcae2fe364d9a61af3ca73db76b71991afd24f5670687e134c35ce1eb59de1f2e54c9b1f837b5da61f83f0c4703c77a68dcc83ee67698461d4cd8d83f02f0a23b6d980d5983c2db70a783f03fce6dd3ea5f8cb256fce779e9b2fe483a1f842f6f919acac9b3ce5586f6dd1335363ff5cbfd338a47c2c74e9af1e59c9e2f51b5)
(br 94
(pk 8 29 0x1d0de8bc19360d0b0db55b97f06b321c44b7da4b6fe5647846b4f2d71c2ad061a2f6b9596ad7bf0288dc44f57565d0bb9c619b6585a998bcac73df8b78146742f241ab525acb9961d4d8cf7a3475c71987925685ccb5ea9c9f15785bfcdea441869032b69985a76a614fb5c9bda26d560a4bf38b338d570624b515a89e720d3ebf2ac35ef5e1ae0ccb1f416699e740ed43a2d5aecc9b0515d495596a341c2b278deae092fe2fd853a4b1e8883d257a6f6d02947a985ab)
(br 87
(br 206
(pk 8 31 0x36e0c2ae307dad3af3b758e15b9d7a310fa8dd62aebc2da3511569e15e8bdca73b42867de28857321ad1b3237eb8abbf2583f48ec79edd6dd3594c1f6386fbd0383cd33b30b2cc3a939cbd39c1ef3a30cbc3991aca7532339d996e8d03e21cefdc0b5fa7944379870de0f841a96f8918d78e0f665ba512bb52bcb507cac2534050d2fe5e815ab09d29e17583c9e2de4d79ed5ba51ea719de850739c2a02e779577e3306e29ce5bad7f993bdaed59de1f17f25984dd5163a6d7ab2e6b42e4f989bb28a37278ded713a1)
(pk 9 31 0xaf0e5e10df72da0c70da907a16b9ab342769d00256db0d309dabc9602e126aefc956b9966af44d368434565fc5aca92ccb63badbf8fa46530562c565aaa26b87907bbcc96a5130959263b1f55fd4928359947e16d6a46657e5cae8c325b64ee3cc311ce5f422769f324b0df8e2315b9c2bbf00e9e05b9737bdc0af38095d06b93e27d30b892ef4d09a16679707d8e46124b2ad7e055ab56418173095ccbd23d724b07dbb6d6eb526ad0ac98cc37b9d24d7bf6662cb538b5cec616b578ccd5ad8e5ed5a1ea5eb32d75ab42a2639de57fbcdb45b5663b25868fa2f4dec793ed46db521bcadac6ac71d0b6812d4060cb51f7a85baf07a8924a2ae288b77a05ed50d5daad4868fadd114e944d673b690bf1578ccbd46cc8d6db00dfa2cc7817952bc9e02e6dad4bd3b2bd452bd66ecd580ba152a22d48c4cccda2d8e467bc9755e95dcde3))
(pk 9 29 0x34cec3786f6baf346bba101758fa51146bc2a2de5aa6f530b4796c6bb365aa1cb5793081c63a8e649f2d518a33624ccb5fbcb20677d6aa719c1f26b5876af0604e648c620f826ff44d71ce4de114f6a1222465b07378175e578295f8e7bad4ec55ad4365405c96c795fd4753782dab15e77d675cc944ae5e83ae73bf324f16d44515eb58e7221de3cef289acd749f4d8093435d41625b5787420c2a6526dc7bdc9f30a7a15ba9d03ed76aeb09028d63b27d0b364dd796b992b8523bd08d635d7a897e5a86e56f8a9c9e07114e9851a142b559bc9302b4263e655e376bd44d0817144569657174295a8de6b01719c189d37a6ce702ed4b56b3429e0f1346b68775e00bdfaba57075194f991b6b5830e70eb5a88cc8397f0a5719918c656d519912a76e8ce229545b1cd6312330cd95dcd1dfe5ecc739c4d65163db456d779e3))))
(br 119
(br 140
(pk 9 32 0x3a0d9965fb9c668a21389ec9f01cc32bd06dce355372e5fb1f8e9dd217b7ec7d2b39c4f62f23d2a198762c8bf10ae61dd2c74564c4cb4c3c3cf9dd147c8e93fa6fc5fcd592f1317cdcccc6a6af7f3cf98b8dd60de3be39f57a7b1cfd48b0b31f3a5980eee6a59a981dd74b0978f45e518f8b4e8995bb03451497f06baeb905a750d9375758eea6b7451eb1dbad5a30c403e3d1996dfc665f31fa477c7d496e5fa98cba53e149d15214c78d614ebbb996d50d5be2f0aaf51c91f139f4a740fd3a0fcaa691c53b713f8c6f9a96724bf9922decd691c7a67ad5532bee3c6f539dce22ce4a988f6ea54be29428756eb925ce71f416bd1a88b08f5bd1dddd4739ac6c9f0e83b4e1abda550a27cc70b4583dd518a3919ad076e32e074db1491add16ee87432d52f9188f25ccb14db6756f83d7a9285459e96a86a46ef941d37d278c73c501c1e8ae30e91bdce7cc8531d32c6646f7c9707c52796ebae67b267b11ed2cca14bf8fbf3323e3c78f2f9ad0abd4f2b)
(br 155
(br 180
(br 146
(pk 8 29 0xe73748f4532c5386a725a146bb5b7633ee8f36f8d11ccb197872de2dde1cb32dbb07429b7a5a98a6e73345e1d8fa739496fb996ee3a70ece35335bd8d6b391cd7298cd4e598d92e2e1066e75c99a86716999f3db7f42996a7c70d63ab7665dbfa54e2854592d18dda9c9249adbe0ec3b86f38a5076ed77782c1b14dc8066a53a2c84779f2337ef429216dd4edfdba65b1d7c861af6f07be782cfa3e61817e70fecc853134f5c86599f6a92e4a7d76e8bcdf5b9ac290b43c0c698e8c50cc70bee594c9720311fde39c6b46cd11c55e98e73add7c42a35b9ac5e66af4ce63cb721eec0363c0bdbccd1a819b35eb4d15b5afd4298b77)
(pk 9 29 0x42bfcaa46279fbd437519c2ff78fd1665bb81ff799981916677c4528c1f7cb41aa2673baa54d741fa30583a6619fcec0c9e7b3d2f48b46da9f0d5b5cee6b9eba8c5a66bb0a630fa3407da5ebcd4a93235fbccc2ae150de8f19c6223db466f3c2c9f22d1e118c265de16214c47e4fa48ccdbb32cdae36430750c63be55d39eee0ec2833be51f07cf5b41b79d8f31b1c741d65aa92176f4e99a5ff2cb967389918d98ae99f241ad99ce5e1f5be63c53d8b36d33515c4be658ccf7f10cf1488f5394f09b6c4c66922f0d9de2c1adc5a64f9f20dce78e86d54965f6f19899077cfa3074ee8a9263bdd2490aa7e23f490581cb7efb36fe29e26bd3bd0aee6e81c0d6baee0b7be916f66831dc6bdc6701cbe6ae18bf7335dd427b7be3dc5cbed38f31c7399771d6abb8cef8a54f62a1bd467617e1a29ae61773e3166998c287a438b46e1b88e69331326ba7cd27727f69ae33847c59ce9561466dedb119d96f))
(br 174
(pk 8 27 0xe345b5dba3d298bce211e41711eefe35e854e38445d9a75d6a3c3ba749b5338c38a22c28ac51ecb30ede5f369a87d2f77854e730de85247b758e7127ee6756fa2acde1933ef3947a153677f09b4c3cbbb92c6636c58cc8f665cb9661f3eeb5aa6fb521515af5186a6326c2cbb41baaa938c46c33a76158fc9dd21a9789b533593cf4575c6d48acc56a9bf7d051f166580fc784661537cbdd23645b8c8c33ddf7647ca48b5f14e2eb55ba29c57be436b1ac525f335ba3ba99f473b7c462b8f)
(pk 9 35 0x1966a515df4e93dae065e599f1325cb4aa176911e03fc5876a4e33572f0a1b6dc203f9f0efe36d6a447e10de2645b74e28a3378cae6558edcba54cc3e70956d277c73f19e697f4e9ab30f7a7c45f1b494f7f0bccbc734d52254e5acddef89df1d83e574d5b1cc5d629dd623f5238ce8e3352fbbc9ed59166ae29c691c4fa15b5ff84658db4de8716aca79d3be6b19e956dbd36de7c1b97bde7799b0e1b27d8e3f31e1acdb29a4baf39c78cf91af2a7135dacf914e3ce3850abe30d8e76bfc4774b5d1e2f8b0a64ab58db1de372e32fcd14c3b165bbe2e5c960c8cb91cf942a8f074db1797d0a2906c96a60f78d2629b88bfb9714deccc59b59c50aef8530392cf63a771ae470328514c993e4bee5c66cf8a74e4a9df73028f33ea3d986db6152065bb72e718e236d753caa99df48e2fe853e5f12f91e22ddf7f1a94e8b33e423bcfb7328fbdc2c76d2b348a60e99e142af4df1d8a8e708a135e321593759aecb94da674ee599df1e0d998bf98f291b5ce1d1decc66eb4294c5fd2a713d14d7a2f8a0edb86a964f22846d075f516265bf8a48b8a10da22603acdbfd973cfc472cf0e5979506ccc77d2cba3dbf92cbfe11ce349f22b5eb9c35a6aa5bf92c75284e2851aa571cc2354a80c8e8aa3)))
(br 160
(pk 8 26 0x35e2c531e88c1f4a1bbcf3e153cab2df68a4777ec73762b4ccb28b088b5f8eafac4dae6f83c0ee9f2d8e0e9fc629b4abe21fcef9fc165fe3be22117f5e8e8366cf2da2641d4d8383b2380f84653d2cb8deb98e628c3ef7a2b580f5eb7e4859a5a48ce0dd4edbc6a6d8a585a77e87992fcbf1d03edc4229388d54e4f96714765589f993cfb1330c8bf9b6b7531999686d34d94585252e5b8767445656b90311794fa294a957848b0c53b3b1dba22c62951d3ca29a7aed60bfe56bb74529548e929e3ced7432ad14963a5744ca549f042b54cd172b1dba92c0c6c69c50cfa31d77b32c73e66c3114f4ed0c4929edf065afd163aa7c2ef3be46adec76e9beb39d83a5336f656dbf14e286cd73b8f)
(br 190
(pk 6 16 0xf5f3cb10bb8353c4f467389f2f13cfee3bd4583c6665acd8edd299ce5f1793ecca889e1e9fcbe9d6b)
(br 105
(pk 8 23 0x4d8a679dab1e8c5de855ee10431673b1d7a92857794536ee18bbe7473c5da4cce52b7a9cef8f172a62eb4c4f4dee8e74edb89a7961b5f796d3850a0b5e8ec855f33eef3cb6acb79d3cb3f8be2fb9fb9675c7bb8c7d3a28d4c36f170acee3b2fee845bba571e6163b2ead539d7a2b79c9a290654e1b5cadcc26a7146612f94d6ae646edc673ad532d4da666af52a6fa28bf6e711ff29f17795d356616930ca15decc8e5a484799eccb571667c3fb9c46c7ad5952faf53efc8bb69441f1fcf25f11cd8653fc58f9495f8cf0937157a6ee74be32d8ea23ff1fa48b9a6e46a80e03e94e86c773f8284be1631f2a163d45552316d79f0bad338c36334591c5bd941f368fccb248cc9fa4c0ef709957cc2a25605f79944f465f268d4355ab6b)
(br 100
(pk 8 27 0x8a2a27142b33e2d7a8bb49e78637d27d3cc32bd445a7844c84713fcf89f7e717b9ea9c9f699be35497186cef4c8c37e8b6d9725229ce8fe15a8a4da25d8c5a6f7d6713ded1b8a71737ce70d8a46711f1945ee40c371e9b0ce3f9456e493579eddd716e56bd1b6ee4f7b9030d1fc52d75f12c8b1ce46d236c3777bf22c92ce74bf3bee98536bf199b6575a911fc65f8a5be19d668b38ce5a8e331ea7c618a6d9be2b95289a4fe5f0b1e59f1f3c9f22d19ed145fccdfb1e59a2b9dc62fca8772921c7a5339dbae3bd4d9447f189f403a35c8491fd1b483bb811da6059e88ccc825d26a116f3c88e743f02cad8f146dc3627cc2d707494e8d4a33300c565fd100fa20b4ec56b08c6dc627e983)
(pk 8 21 0x1e73a29568b32c9b79e4daac0595e507bbc8c4662118599a8ac7ebe102d16db35e3e07e908e9daeca65659a816df22cf207232783c7f9231f271c7ba39d30a9ef465af8f73b18f003c7c5ced72352f83b2bb76ba71858d27d1b0f7cf3482d3cef8a2bf724d6e3d6dec392cc635d3e9ee6a1aee3cec1db5dd35c92385e52f4331976e976295bb4cbef763fce650deb8d34eb71a4c7e74f51d54a29e7ade5c93f8c4fbe41f9891429e3bd1f3ae9a149471347a16668740fc7947d718ca572696bbe58e9df2c7614b5cd74660385b2816934eb1d18ef3b5f68bb9ae35ae4f6cc8c48b4f0b4e8eebec7976d36887763fb96c72f91711daf94d75cbce0b348397cfe15bcfde3597cfa1f2c0f48fbee87bf)))))))
(br 133
(pk 9 31 0x1d90cd48ce6cbb0977b445657770d3081de721c26cdb486c60d052e4080e7f8ed66163ba31ddc60fbadb56ed70a95d7e7a32c8cbf802e5f21d6edb363bd20f70a687bc66fbbd471feeec6f3d872a8d6ae463117f028d66aeb0a9ceda4fb4daed0fb87a2bea6f66594cc8c6bf685a9c29526e9c3a73b68c4ae5106adc3a2a16f79bae4f84873bfd72c25f033c7d0bb9c6c643926645bcaf94573bfb9ee2a652dd8de690eb549f096eceed73d3bc7f490a9ae87eb3664c38d9b3b1840a1d16f869273b69e6814de79aff07c872b877c64f935ee8cbf6500b8749a345bcae438087b36d76dd20abdd541a0dd27732fb93e516b0d0956eec9a54ec3a5fc34387dfae3c33c3a9534a5d9536c6515e9a4ee51536d095bb8c9256c70a93e462ef5dd46c1de6c531b85b784b75b5d6b76393e73b422f5fc5)
(br 162
(pk 6 22 0x74cf65389e8cf037782bae0ac59960905c52433afad9df5bc9db39df6a86af5d04c6c0d2ad4c8e32f79c4be63f7342490392c6b26f7e328e3dd676b31550d176ed04a3064d45)
(br 99
(pk 7 28 0x34eed30dfefca953be9c1bd60d2fb19d92519de67f19e459eeccd4e4b18beff69c5ca70b0be537705dc8196e600b8f79ed319f73ecf21ccb23081a375c97ddf5c0ad9e95c2d48d55edd23759ced75b3b419c47a6f2ecaf516d20f423ba786cd2aa6b)
(br 83
(pk 5 13 0x1aef3d3c830b4519cd5baa0b74ff0135665bcf6327c971fcb64612caee433d)
(br 185
(pk 5 13 0x5f97eeb0a4fe15e84b491869e45e6f4165)
(br 163
(pk 6 21 0x69615b8c48c086cae3119c8d663f9e5940a3d864f90c4bbc7765d09a7cf004f66c3d6acff34f5)
(br 175
(pk 4 10 0x29bd7c21b4dc184907a1779e4d597cff)
(br 179
(pk 6 26 0xee3cef429b5e855245fd667924da66f5b5b82d064b86d943aa73da54bf1575b68fe22af5eb19961db891906aa3506afb7651)
(pk 9 29 0x19c7abd0dbbd67ea291783c4566f3b4a0c8c34f29b0a9c5240a348d303831783dd76ac3d9b19d8e79112dc54c233230d8885524033c98ddeb3eabd530c5fe6badabcf638e54be1e8c6d7158d3bba91b4a0c37784aed2ef0eab791dbbdf299bb2375f032ef199c59e778e30ad253235b5aa45bb9a6bb2557d236ec3a9d73c30c664e18d758bdf97ed2738ee8cfe4586c905636c37e33bef89deff17f61cb3043b7b385c3b421277d5480f8996fa486aa4ac61c05cef0cc6d2ff04bcb4b27efc530a60c96d9e5d92dd619eee24f324af2dbada15f9dcb388e9b342e33cf78b386247f97f01d96e70434ba8c1f8b9493379cab058bfb0eaa4dbaf1a95d03e98e70d119a92b91ad51cf8f45ccd725d8c5deee0b342b633fef867bb879364d99af8d467b8da6865b2fc900be3c292c7ae3bce777bd0cfb7352be342ee5b298d40b8b6531a82c3c5f45c02e2ea4c77efdd9b787f25586f660751db793ed72582c690e2fed27975339bc1ad246dd9853a5f493b93b16b31fca62fc1786ef5aa7bca42a745bca922a76431a1bf18c57aa942a2efc5fcf277865feb8d196bea7759af257a761b1a854aa51dd))))))))))))
(br 162
(br 139
(pk 7 23 0x328b78496af1e9e5d4c6b38b72953b29da2c65466a1ada8739177e3f2ff456a5fa5884bfa775a997d1eadc9375a9d6a8b16da677fa1aadf1c0ecb7725f7f40452175663161defbac07f4f2d7686ddd4b98329b9cd5ad496a7511fa356fdc2d484b2e9854cc24ed298edc513d0f74987dd92d1644b53ca0cc63b115aa2ff8ca648f2d23bdd)
(pk 9 39 0xea351d96a7a513fdaecac2122fc31b3bcb1396ed5944acdf6a6bc27d13ae157d1492ccb2d8538918b4c175e25fadbb33e3d198ad7f8e63908a32bfa35458d5910afce5a87ce68c9fe89d3a19d3e13ae48d33567ed7e3b6a473f44ee268c598e446a9336751add16afb42020e32a618a16ccfef973d54e373b732a3af0595eca4209cf4ac47c8ebe6cc3f2526e6297bf249b5ffd20c6bce1d708d15968c2957592c8d172f8a4372fe2b2da926cedd2d4d53c08e2dae16501097ba4b456e699d1d96da16ba9843e94d8ed6a854cb8eb739c6ae3452d8748ca62d3180b421a7d04f53389eb8c5fce8ce4ec5ace925fd39db69ee5b6edd4fad738d8cbe292fe54656b9ddb856aa2bb5679254e76977849ab17f5f8cfafd0a551eb970ea2c9ec9a31ce76a726d7f3a4ae3847a8acc247c768b2dcdaf8c37e9d652fa5a4fe85b1e8ff9545fe96f84b3ad7297cd1c7538144bc99fbc61d36aac739dbcedd29a8966513bcf7425b9ae4d5417148193357d7bea76ef0b1d720515875c60f86846fd3af394c534f6eb27145b915cb29aecae733c2aa72fa74d74f4907c346779ca7078f))
(br 174
(br 115
(br 96
(pk 9 34 0x5b3bba8e7a7a29c5b43899e3eb2636d6cf2ea226775d0cffc9be1bd1972e68169e778cee79086f2781156bf3f967362d8de4b59c4e391138c7c627843384f6712849c56ef5fe132c79b73a5ce61710df7977d571be7747cb32bb6c4a2baf2295d30e56d9b0cd7353c57b8984de5fbba28ae7f278588ce5ac1dee6bc03d9996da85da57e7fe159d7a9b75398afbf1ced6eb1288a7475bdb396c5fceb4c32e5682e099df5f415e4fdfac33ea4bf5712e75b9c5d6e61f99a2bb2cbfd275dc954739f4ea292517bd69d211b6721f4aab6ee694e90e82e4b99a37bcb6b93c72bf3588b2633f767113b9a69158944e575b442ea2384776a5a4fe1ceef752bb546b12e275795b13119b1a4ab335bb12b1d72214dbb8fe39fbd3a01c5d1fde5b7f77a6dfe4b8e5ae715eb089ced7c9d1be25c258a6bfaccd32cc4c9472ee223e89deb12d9df13ac844e59dcbdf4b62fca6f4aa1b6f3e2b9dea15e15aabe2f9dd3d721cf7e5b3f9b66c21468a498e603a50f2d619672e727905d548feb8d793156751423d42b5f0aeb59cf129166dd5b5932fe11938b96df1bf16d36778f)
(br 72
(pk 8 26 0x2bcb52d4ff14d67cb031bd936a57d45a6c0ce3cc7a787faf2abad1936c7f188cce0a9d8b562857d7e239d0be1ff95ad15ce09fdfd764c73a2d7d691fc52ef5b228d7af6711d526be94bef51a7953c6f9d84e6723e478fc2185ced6bf5797252390df717590e61bf5f00a319aaf8a2fcead4b571e565f955a5d62b2b855deaf23450cf722fda93cbe81bd0cc071b06c671cbac8fcd91959370a017916d7c63bf0ada65f83919162919c970da3fa933d0a6bde8e57279d22dab8333864030b8ad9aa3bef0be66af15dc2e326cad0b3a22ceda93a8f9ad1473dfb8cab42e3c19c577a2d6ae31c9acd7558fe74df9370a7f77)
(br 146
(pk 7 21 0x28faf5fc37e8b01fbd3a2134e6c9b5f884371ddd6bf639a6d6d7dfc57cea2f51b6fc1bbab5c2c9b69f18be132b95e8c469b358b7b28ef1e34cdb1f63e8e469b34d8f32d5ed645a6c3723e16f91378f39c1b6d26a8def2d3ac788709a7d4dab91da6ccf75651972b8371f87a1ee3c086b38e2caabd1cd1c8d95d5d6029e63)
(pk 9 29 0x6fe4f36cd65f3cdc2d4bbc7239f46e5599cdbc609afc9b6104d7e63313cdb54df4563c0235955157e335c91f72e85d0a8ae359abe3cc60b06f63c051731e6d54d1d7e5b9d348dee68165731a6d3c7f3a709a404d6296a6bcd23d7f20bef77119ad8f45cb783f07ed3a685759a70b9875732be75dcb44777887338e6814095cc37261b53180299ac78b9549e034722f1457393b97c66dfa74c78fca19b4919a44ccd8c4d37923fb4d30b00b195cd3ebae15d6a3da397dae35f7f9b19fa4469733e275f985ce4d9dcaf8f02c26e3779d83d3111cd97e57ab89903a6d1fd22726da7093646761a708bab942e69025763caa396a58cd3def9119968b71a282ce68f4d1e3917fa71e7c81dae47c55d67f26cef5f5f95e213d45afa57a3217ea013bafc5214e9b9a75b5bd34c59b9a2e82d7ec7a238eed3ef3e4c7813a9cd2fe5521b81bed3c8e6ab8c25fdde0e61578376301c166339a8b7795ef427779d8c7174b))))
(br 171
(pk 9 33 0x3733b33cff7586c16b91add295ea2b76beba83bdd976d75efb8ce5f9f49b3d59c9e22f0a148dd41b8d5672786f210684abd0ac9bac85bf4b9162945beb9e236bab9aef222e7926abc7d6bb9a044de104b875cf24f75afa397bb58c6c2295b11808ec3326ca436db85932bb5dd65500a6cd46e6e5c6b697d5512216ccf4bebac4b7a61ea6b1ae2dba3ca78aec62bf49ad0a8b39ad3bf16ce4e63acb6396e99ab3b6954df797ee3bd5e33b6a2de5fbdf88536290ef5cc27d3caf80df5e9b0babe33611c94cb6e345a148cecf7c85a6033a5792e217532d0ae31491b268a6b2b9e4e69fc64c378d33472570e4c9adb9cec427923279ad16292aa2e3cea34b9dd663cdbd6a9358e6bf2d5cab95d9d41b89f723b0d9e9a7de22cec8b212aae5d6be21dcb9b62b758f2961608fd1cf9b32ac5fc43848bc78dbbf32ae53ac799dd62ede45d0163364ddcbc23b5c9cf75954df97ca463dd4ded2b260b278e6616b9b1ac5246c27fb5)
(br 159
(pk 7 20 0x252991ace76095d93c5fdb43b2b693dd6ab38897c9fd48a9a279e83feff8f5ceb1f057c6c61fe71f5b52dbdc4a052b84daa79c568a7cb268f8cc2b3614f8c9e055c95c25a5ae3683)
(br 121
(pk 7 30 0x1a837abc846b27c6d73df6ed16bd1ce8b64defe44caa574d1364c6f7be77dd6252729986f472292bd354e6d75b2bdc4e3d285b39b5d94ae39335670694967bb0b4375fbdd7d38a4cd3693d19db986fb519eea0b626535abadaf3a3f98455ba5f)
(pk 9 30 0x3451d728ce36b93a2d18fd1f18bbc4615d20093928a4ca722dde9c7673ad4ce608f6e1055be9db509f472d34ce78db86d50bafdde02124d969cd3787330daa589e3fab9853a3fb196a79d7ec99542d70e56be32d4d6c3a4b602af2790ed713cb4d2e695c246dba16dcd4daf829a750bb5f8c2447095466c9bac2aaf2d53c352d692d57dbbd4379ac8c2466c99557eeaeb6ba1703b48b436576e9f41a1bdcf07f1b036797593890a8c4d2ed399ae79cde5a8f994cccb0a0e7726b16af748736305bc67a37daeae5eda85abf061720b27be36b8404248c295ab68cca7361ace2335faf4cb138a5af84fa1adcf1494c260c37f5112d4d46baf2fd7d3add2b167b514ce71b4e73665d339a1cdcf22ee407ea050ff087a27af268fe0d126101d738e743d0fddeb609235ebcb74359cc7ce16526ae56a2a613bfa83edcc7abd5f8fe02dd2d84b5c7d39aaf654b0e6ae694da2dc609af5d685cae4babc7359c42be8ad3add6316c5)))))
(br 180
(br 84
(pk 9 41 0x1a9d8b7aff7b1e0ddc68afd028882d0b91b4fab44ebb42e86c0435a37789275c405cae3fc0a17ddfaa7e75312b82c77c388f686d6bee752b9ace28a5aafde9d41b779560bb5f38db6a1b4fcacb91d97d14ae1b15a7e0b35b74fa08ddc673b118487e57fd71a29561b5c91f7c876162ff9c62dbae7be503b6adc56a188ed721bea0202eef653d32b6bbc7d0f8365c97dde02eca2468123f9dad4e61d8e7a12147f4fd84d585d5e808fac62d4ec35ba2b2d9acb42f892b8141f32cfdca6ac6bc2b95f4399e85f77ea092731b75a10d19bce092dc9d841646339cf198be0b14b56630cf3f0357cf437e98e63f5ab1aabb427619cb69e452d15d789e698becb3f319de056ac7f2cc370ba071ab03ebfe862ae2b8bec69f9bc4e4e91f4fedd188d898cdae9f8370ba77b566bb1a744ed63dd8d4c6acc77a6b97cd62777a7ecba110ad59ccf75bf9cd098f745701f0a7594685c8fc720bfd0385d0172e7bcbec23994dba1a25cd)
(br 96
(pk 9 34 0x499dce655a17b334cb79a68700bbfcae4fc932e0de30ae05f032ccfe35def058b71a46dccbb21dd75d62cce6e724c169a236996c7767b7305fb9c7a53dd5e3f89d7d0611b9c731df1338cfa056d22fd4bb19c4fe6827350597d85a437a3d72ccbedd5e9685d9bc6c5f3b96c8d6f941a39cded65c96ebe9e8a236119c9a6b2f93dde2d756acca6adcd13a5c93a05d9f611fce25f3b2b80db31fcae775bd95899a6bb0da28dd3b69f191fef3564dc78368a4d5cb2abdba1a772f8fac7bbce6e88acef2796e8de59a48f0b44563bf54e8ec291ae356ef4cb0d52ca7156f7795f1e2b7e3dae276565d388ce3145278eee683b840989cadfd7de698a92b9dec3c61acde566109d72578b9db9c38b9cd727b09dd18e6e50091e57758f84e773bc36ea277c59f5e9cd1d95d7c2f93d0be9ba91858be1978991feb63bb8e23a94211777698b9f5b08741656750ad556f0e93873c75f1dccd31dfbcaeca931def43b95a34534ad88ce6454f067b30105d058e83b7a5ef7894c9bb96c273fb0b5984712f95bac8d2f5ffa37576f7779dc5ba1)
(br 78
(br 165
(pk 8 30 0x1fab3d2696d07dd4be1b3f4cd721f80b996c2ee36d8c5bcf7f38d2ee73309efa602eef3b1dd7a02ebe8f584c6351de509c1bd3015e8e6c22e80b61fd5ea2b441f0d98d3f5f41ccecf5bab9752ec04d64f39ad583d0dbb7432dcd51375d148678bb0bcb17f289d5f17d3a57173b735bbfe81fbb9ae3e7cafc93aaef768b28f45cff5723107c5d0ec1475b56ef1ddfedaf3b4ae42c3bfebdd34356eedcc6f46e95695c8f54c8ede72efa80bafa028a2fee8d4ac33bdcb43b698d0432713b39bee7f)
(pk 9 28 0xe3c7b5c7d7c42a222d5e9ab1a9dc63c206e6aeb79acf73b8d57a1b16af9c69e36f19d594163b18f9a4fe3e6dd36a1db8c7d7bb0b2809c6c61f0ac366acc6effd18cd59cc3b9cea6d77e97c2abd2fb85cd1fe3b7b8e68dcdf6ba3eca34796e3f34feeb3a8ff5c22216de8c49f959ac2a6eaf9853c9ffbb29dda40fa2f6a3d1898c1f3bb693d7a956101716f55731abfd3f40804fa1e97d7a9fb75870cdab734ea730ed6a174693f3b9fcd27e811cc7f6173807c2da3fbbc7d298ada414f6a9d2999e0fdb98dab45111f5ee1bea771ccd2e72d52b3f3afe809a45f5b80ba758c276ad3f6d0d736b78fc35d644f1e2b4471cc8f9bcd29ed761c5a7f33f31ed58738405d187391b2b1ffa1ada8de6523694e88f1c62c380b9978ddc34918fee777071df74fd13f2ca80a5bc467323e1f1dc3539ae46954918b3aa468add6eac3ae41f01771a54ec8f8078f8deb8760deb968ee9fb9a231d8adabd30c21b3e8373346a5622c07f5f16be93482d1f312ed7a9516f298da56efb53f7283e398bb6ba7e33b56630d169cdd1))
(pk 8 29 0x63771c996eb18fcd1eb9a831cd251cd02f2c7d110a97c6af8af45a7c4ec3b73918ac7b9d9dc8cd615cfdaf3a3b8edf10da28ce9fa0c56ca9d169ba6a4f6ac4fda4cd5bdf138ca62291cee6b450d8d0f4efa10ec3e6ac5669464f41e3c0fdce6533347a15a5f14a9958f464a91958e6de88c542b5ffd05f2b1dfbff41bd2250a96f94bb3f7e2bd0a5ab1cc6a9511c183e536eb42630d19c37b9a2dd13dcb31fe12af84bb98cf5b3addd876ac2bbf21281fd3acc435ca814165b2a80bafa8c668a6f41cf81d2797064fd0345268d45cb56730d3f4d20473419ab7343997fce4f3f5de7342e83e1b6d18a2a7e40c9a357bb4a0c3728b4d21ccef421cdca7faf))))
(br 96
(br 186
(pk 9 32 0x114255129c5726f6d168b56c6a7138d4c44c33a138e944c2ee577c58edac9877d66ed7b44968b666b39a3bbc9ab1cf063f8e42eccbae6a288f1af763d3c4f1bc6cebca28abcaa41bca571ce575ed78cfa8f1cf47caa74df223e2ea299762fd665dad621cd66f11f111fd5e9d6b9c4d599e734be9bc72c2d62a48b8af8bb7c6fdcf8d6af1fd7ada9e15f8d84e2d32a86b712bc7ddcb3387f19c9eca9647d3633e94571172d9cfb317f012883b5edfb90ff15a2ed31fd12371462e39ebc193481cb3b26a712a28ec96ca397b3c3171cffc8aac2e246f72e3638fe138aadfd0b9e22b5c9e45fc36cfb8dcf237da53abe3c3f91f2bd79dda64b0b1172e5bfc622d15ea6c9bca37ff939a0b1a5cbaeb8f91f3391f4f3b90fe80c8548a66f8cd38acca66fb8d1b9cd2ddc8a3a5be82a52635328ec68a61afd24dc652578171e5fba4bdea2880bc18f942f365f46a758dcb6270170dee9bbe70cb39d45ba1ab31a86d15fa07766e73792c847e8d75e7179d67073f74868c436ca5c8fc96d4e11457a28f5e39d66b6959aa2127bab6a0cfd574dbce1add3f9a90de37d55d6e76881909dad1496dd3ac7405d8f6e73)
(br 192
(pk 9 33 0x1a93134d8261b0263aee2ce13b9e8a4d6bb283e790de16d62932a78d6ee22f3976dd0d2b26cb44f1bce6149a83a275309e39b5d56eac994c219d1d8fa557b80b95dd6c4c27df4548b5e70ff570fc68d76b7519c7d1d9a84e1a3387e071d83a6f09ff5d70b837ba32ddc3b0a93563ce98769a6f95e57dcfe8bb357505499c771a1bcfa2def067fd27b29dde729b7434163e95de8558548ac9e2e623c36211db9c97356d09346ffba6c1f7536de76ba0c5add511fc3c48ab713dde39aaf02dce5733e7f5acb91a1cd0605e4722e5c83aba4d8aea6ece8e4e10a4738934af0b73bddada55ea9ccf148e7a78e2d583eea832988bce5d868e25a56116cff4ab6bb592ea733c52225307dd46b4f79cbb0d2b3dcb506734765b1cd4783f1dbf4638985a3b39a83d09fa071a8b5360bda117f4ac6aef841384f66e7796d0bdc16dd117c59353827ef6b4e8e75729cd45a7346b176e7afc7055fe939965d82de72995cf20fb422d1df77288ac7d6e8ec6af73922ed484db5e127b753ada5363955a13c938fe0d390efa81c5715222e76eff39172b2ed078f)
(pk 8 29 0x2cc69abe47111083ba9b7fa2d0d4db28d71476a3e119fbd01b5d8ff427519f73e3c8aa63586fe12cced1f1a852ee47dc5ce2d928ef4e1391299a1bd23fa27eb1f145ba4af3b8894d8e2d2b0c32eeaf1bce68b5d54e3987353451589554181adbcbd4b9da1058894c4a8a77c41dee266ac1f95b1eae247fd2a86c05c5a5163cee79128e6c76852c2abb9ac4a6ad36511a8b58f1386aaeb745dd3f58f2f894a22d29ddcfe1dcad14e71ffac13fe97c77a74525b75e707c34fd3b169cd39)))
(br 90
(pk 9 30 0x697779651ea7e65356151cf5e04fac6257e56b0a86ccacf0c53d8e390cd8ecae73f8dd87edfd21fc191cd85fd15bce1bed5eb997466425e8fe9f8ae74258ac0884de1a973b44a64b02395f456356b8df6e172735b3569ddd0fe3437968fa356739d86f3c8552a29011fca24f114e9ad14d5b45063c88ddadce2917f3564b1ce0e4e8e5f24a9cf8e2881969653f9b4b622156927c2fee3c6bb9a27b75ab1aa7e1a658306e3786f9d168fac78af398d4ec1cef46aff506d7111ebceb76e8b58f5106f3bb2b75e71d976d594c34723e958761bc54b1e0277c3bbd0da0c7d1682a7f4fd9d1e7c78e63516a33f5a15b06ffd2b738b6391bd062d356251cc578e3f5be57b1f94cf01cc53ad741b74a61af38e41f3f4b6399568579dba229d6bb9ad08a38e1bffb16351f45a7fe3)
(pk 8 26 0x39e793f6f4347d2ec39af27facc3f0d311cc31b522ea259cb4d70bfacc2b549d8f22fe1659c3e02c7cfd5524c8018ffe97b6a7f815a24d058e60fb563d0df3f1b4d58cc17855e4f1cbce3e94c6f638fe398b57a3b07c63d44776ae238a757a7763a3e3ea7e6acac0f8d9cddab50ba8b86af54742e2fe91c667cbced7158b476eb3560f8a2c7bc8565117f2f74d546dc23b5ab1e3f8adc8b37e8ac4cb6abc6d1f3f4bf8ec617367f942fe5ebc817)))))))))))),
(br 159
(br 133
(br 155
(br 115
(pk 8 20 0x25dfa540fadeff87b0fd7fa87443aceeb3a712d97e8b4ebb89ac28c7fb58eefb789f67dafcd9f6ea4b33eade4d2d9ac340f3712e45a6c1214bed74dccb3fe664b435709ab84bcc21d12c6657bf00f52fc3d0d3665a54eada8cbf5f17a6e2a084cf3b22e0c5e23020d4b85b39faf044133fdf0e0dda0940c6b8dafe290499eff9764d4181c36636d4173fc06459e9f6ef9b11b5e18256781d675c884527f87e5cfb934be33cf50d164179d2efac9)
(br 99
(pk 8 21 0xace90e8b2d917a4f12b8f7373ab7c9f9d8bdba759243753a90bb89aeb043b26877cc9f90d4dac33ddc467604863bfb12c9f92d35975baf35b433573ac915fcc5e151e74d412b8d8bb7726e4d8633d3707cf6f3430d6d1e92aef92e058cffa4a6e2d8d924842fa648c533ee493f1545a9e08d76fa6eae499d20afefa07c25165722e4c641b4dc341f277ede63a46eb54425b14ff96b83)
(pk 9 38 0x13f153bbec5e92d33f4ddf69d38875b587606462ff3a6c33bc4624dd6de63d544dff35d07c8b01cb72ff54fc0a2ea3eef4d137e68141f3c581b4bbc677fe370b782ef9a1b2ce7e78815deffdc85e0f86e19705d79c3634073a8d4d8ce0f9ddba2f0cb8b7b19b53f47de6637579aae6751207c8c9a1aae26f5d0f0c6945bc2aefea4992c6967c8c4a54ff47c92364f9560513bd768cf430dffc9b7883e3aa6befcc87274695c1ef521cab1803821e97810df30a1c6caedfda64d16ebe924a828502679f960d9b6b8489d07ec5b46492f24927ccdfc7e1984c8c4e82b7037e6921bbdf17b4a997e3a3cd7cbf9d494123152d52db59673f1be9b3cbfb432680f67acedd874975b89c5ff19b92401a983c8d04627f868a7ff00a685436b97987a59c90dbcfcfd60c830aec6d71378b5b89c8df6a89a6cb3038fc3b062b94a2e6069273ffedd258d4fcbb6683dfb06886dda5028745f4d06cdc5e090d2336c64fbbf7786de6f3402bf4d59fa8fbb3e987af3c5c0199cfb3cfd45e2114936e42fa32bf3ddd17d197795e7e826b7b06801531a120d833c51977fd875a45f071ae7b465e6a2ed3f3848bc03439bb0e43a7e773b)))
(br 160
(br 115
(pk 8 26 0x61c1ca64f64b92c98203878e467874297f6e789171bde072c767a50a2e1cfa5d7e05ef20e17c84b95fdd189761fae8bb06f9e01b73fb440c8269f7812b99a3b231eeb987831de23ee23576d6119cfc1fa9961c6223db7acdff6d1497d060192ce2d37f8ef69a8edbd66469fa6e9725addaedb9475d1a071768345dd77dc83946c0733e69769cf590d95328448b1d01da4146012f038445e0f51c34963d268d84b0181ce7b4c621bb98075cc20d91664732380ecb2480e47dcda2f7f89622b21777e81845fef7dcb803178101e04475fbcf70f4349a88fff83ea06e7e88eb3656d0e80bbd3a6b8615cff6d1a956fe0dcca7e5b83b08bd0c36c66d12497bc3a95665165f125778ec277ce999f34cb2090e3d34fbc6cd636b3f66639b)
(br 111
(pk 7 18 0xbf63bbc96ddbb41089372916f8b1ece19efe63e64225e31f2b598e5f530f6d679efc723a08dfa2e91daecca0a310379de6862fd6f27ddea76b8745fd3ea3bf4f0994f677ceae94c69b5aa3d8bde69b6febfda1a463d6ec1e5375924db5d0c760532cebb4c73712e667fed3418edae79c68f7b4cff7)
(pk 9 26 0x16e2491e666d6a8143a07ffe264df4127c28ecccdeb93effe5258d306ecf5da5465e67ff532bcc04ea3692eaa68341bd44a65a48e496ea86c7e59de6eac296e87b4754fcdc659d6e97cff4dc449a3d6d3c48751c62d299a5587e69c39f99599496e94e7a9bb181a366317b6a7eff9af0d5cca233a6da864debde0d3aa9fc33b03953b1cfdba658958e0569862538462c7244f67f8cfa508ca85bde6e39367e11ef1ef2f518cec9f8894c67847b21c5b7f638f7a6098943a65b52051d95e6e26fdeda631a167dfd54ed70295db52c330744ded8edd0ba03c30bc8f5012bffc861108f59fb68751823973231a7ed612fbda6056a4cb6d3195e48f39ecaed37fce20cad516f3fcf38d24d3ace6b011d875be5f45f48f50108ffc3ad33581477040d8e824f27d72f98ae6500cbdf5cace3d5387e7e1fc2ebcdd4031b17d2307fe4e93f01d98f7c7ceb8e5ae608e5e65cc9e70743e1b0c07c063da0ae54ecc9afffa60d9b81f79c983f7)))
(br 120
(br 115
(pk 8 27 0x4d80a8382b2caf6023b0941a1a1734ba594af2449826670f171b732663d8ec041e342da312874e201777f94ea2019460f269262d64a27f1ecdb37c1e06589a6c87754ae3312c8e22f32573b9671efa2212f8e63a395127683d2392e773936869b66c0ebe2c9a5929b4b88e100e42c94ba0c67ab92c67e1d0d6436da5fbf36a081dac21c7f235fbdfd2039d8bca277665367c92c6255ae43d8300c3650d919da6dc3db9a51ec08a4bb269cf51c7a7b8498a188806544d24c68366c93b40f45db88646c0dc8ecc8485138bb4836443f5c8a2bb1ecb7808e9a8643da1abe2f99936d45a524f722019170d86cf5)
(br 143
(pk 7 23 0x3482a9da61a40d72027f884b2a6250dca8a2ee7bb1c4a025f07ce872760e58e0187e1f863ba75173d97c777e12f0c44f605014127dee5729a741c43b2db3636d7e6947e62fd03434eb48091a14ff0794425f1ddc4a5729e4c3953888cc877995c9a275faca19fc679344ada05639ecdb64a65701f4808f62202f3f709f2c9)
(pk 9 27 0xd61ad5fda6ccc18a70c4d8dedc35ba83d99836f97e5b22268e878d9e7419edd0e59e13ac932c113a8b776264bbe295144514d113df53aed01f8502c8e3c46c871350c633f7995c0f9dc477e6264fb59952a6b8235bd8ff1b6d0bcf6bef500be46b3b88b0f98049a34574db1192b1d2a3bdf89d17933e20dca22709f3239465d5847f95c6db64706c66b5a1c6b34c0e9a511fc539d9fe90ff4928a09ed876d27c62362eddc053f03eeb95be1887f5312dfa0a2d8e3ab54f103e7277d2396c44df075449f94c664b84e1137cc0273f395fab859bfc3e1b94c24dea5fb0c2997321386e4c1fb89a1e8ee3fda7b410291ba19935fe99340b941fa56a90f5078192a6676957366b2149605331341f18ace4311b5476054148e4e12dddf26652a6b5f9e23b46f1710e11ea0f8d07eda9b4a9ad25be665069b4f8c7caae0d1120c3e3bf713504974308f5132559e24f81f1a65f7fe44d21d4e1ebbe91048a2ed286439bead9)))
(br 115
(br 180
(pk 8 22 0x10e25108d26b4ccf32eabe9483c39dcb74603ca97c1b64011bae12f55efb692a1d88a0f5d1735e2c25f4a4386d2cc641ab8276786cd61d6648c450663c38cf115f0ed1769b261f28977bac97cae1d1a0887ed82129183c350baa57276dcbe956d00eb9ddef9983449078332d99244a8e495f24b47b5d0de6b4c96957f9def745849aef7869207a081249346c19afbdcff8c9ee0f7b1aebf4e3be09eec8c3dbed01cd300d955bf4c1f5)
(pk 9 28 0x31d7dd40eaded249a191bdc63c5a2eebf665d17a1c395748bdfcda45efa146d36e666cc6f76942ba8fe3933384cc3485cfb3da2eeac3be227ccb491fc707b991d3dc16c964b3859a2310f36ade3945c35d4cfce8b3d47cb0b33040345c0e9a2f94486ebaeca943d33fd3a951d99a69bd9de9a6634fac5c514b03d1ab78bdee2561a74be3b3fca27b41b484bdc96397888dde7f3322f233b838a27b079c4b6fb233c45e0725f08967faa9756d26b5c68d3833d9de762f7bc10a267da172060f21dae7b9b231c8f672fd6470294a2060582412f3afb99a3b20bac5c4b1da3e0f46ef76b8fe36cd381f8d003d782da21ce97c1d375723e0f7ec32e88e65b0e67cb63f8f74f360763b091a2e827fb581e8d3b876c6fb7f8bc83ea45bd9df8720c6c7f8dfebae03c6aac832d99aef9b19e39fd47a55c3358a79b3dbaed076b33b83e9d177565d0ec2262f6d00c04460c9))
(br 201
(pk 0 0 0x0)
(br 175
(pk 8 27 0x136368c9f2c3998f3d3453f7755f62de5107fcc14bfcab59c8e4bcd00c1ba6dd96d060db47f8532bdf96c44a237e373da0fbbcd47c8dc4406dcb7558376b19b4142b8afef0641823906aebdf3de9d5fc9b799e9c45bc1ba54641b43906d1e79da85974f3adef3403696e92d3e26f1739724c3a7b555bd7e8bb2633afa4d6ec966f9eca21ca1cf4d38e6d053683e0561ca4fb826d4a80666894968ba0817aa418d7b8469f4d9dca646c90c673f)
(pk 9 30 0x33266bedae4f889184874491f83d85e64979fd84b6e7ba7cd70724f7918f64f94df647991ec8dae5290483af649fc0c7b2de0cfe1d1a087631aca41c9798b791a32ddce9b408ea15c8191ab7206dda0ac806f3a2e02d70ef5664b6a3b1c24cfacafa064b3ae40dbadda9c8eddee9d27475b9f59706c975748cf4196cfbea7fb761d4e80e98b23d4b01d7d7202f7412d9d96e953eced95a4042dafb7cf612c8edda088a75aeea93aa5778528d1ebaa2deb9419b5eec91ab8a73f0891bb84d0a6ce16941875197553a7db6c92b828a50a87ee9c3a92d6f1736edb8072baa1d20d18d75f6526a0cc7bb3ab490e633af96ee128a4a3a311fd9e6778b19ca3c2e1ee92b8fe7d8ffde10eee3a2b98ff72832e49b9477ead91e635176ec76ea26bb909ae5b8d1091b4c9aea874eeb66e9d74e7e2bbed25bb3b81c0309aee91c3a530f89bd41f916efbc3)))))))
(br 143
(br 115
(br 121
(pk 7 21 0x15cc6926badfbcd75f2fec9e232e97fe096796e578a06e97495c8c274ac2eba5f497fd1f17ad5a50487698169c6bc145656069be1c930ca7038f724c6ef0d2fbfcb29231af8c21a02c3c98aca438d3255d37b1)
(br 117
(pk 8 23 0x490462caec708c93c87537045ee749e3423f67f8251965ffc9967592d9c4c6575c83e9cff955450c2501c887b23240338b0a9cca57864dc748c779c7ec8c3a2953a88464322e6da4a894893f226c987d780faf28c50699567248c1b0a59ab926bd4eb25bfbe01da1d7541f7f67af7b2321d8e392d9c44bdfb26294a80e578b4fc67aecf7b907f0a103caeba8dce7a8e075ca145267bdc04f11a6db715d8c11ca9a8a2b84c3b1)
(br 105
(pk 8 39 0x24b68c4cb01268756e5748e6d88a3e7126f644a46ca053ffec7f08e10b7838933a294f3ed46bdae4955167464215db68f8081c7f1123956642293163cad91f5395c4725f71419b73ff67796f650296d14a203a775c92495bc26dff8cf45459108bec8c8fed959b0bc2f17c529513b4d97fc24f35e7da88bb18a1759bfe12d32ad72059b25728be079f95eff01f5f1c952b8af261472113dfb2925b755af7e34edcda38d792554ae5e17e3994e4ca67d9d7e61cfb2fb0a2c72bf02c7c02e1d5c8765696db2497d8cf2d9791b082e9730908df844142fea9f63a4ad9ccd3edc75c926be157c5154c9a1c475ecc8756738a6e973295c8c9a121d6124839e203c5579b7268b06e8dda55c90effb1)
(br 101
(pk 8 27 0xfb3ee6e95096fdb4929ec9ace13e16912c2589a36791f92abc889b1c7bfb10f991e5ef67048eb495c680a2117635d75d52df08e125ec455e356a91f5fdbaced7279c41e5c9796d197e3d914957c1006b2045f51079c89afa03929d03efd65ec354795f0ff2159d9aa5d2fed51038265d023cabcee590afc895e3ce4fdf2880cfd8977db1d1f0dacca92439ef2aab625d27aa3d84609032bf4f683508bc08e7fabf8a26b3bcf090d9ff1ff5e8701166bf4cb76f170bcc3c7c22515f26ef212ff87923266c9263affec8c4b6db240c4d8517c46ab992cec9add64097e5523f8b1b73202c2af1391a17952bf4924be22bf57b1)
(pk 9 29 0x1ae20e9490190c9fe4b21d87176493cabfb5c068b849fe6bab8f23a7569fbcbf3fd16a74a99ed7234ea0ac4c7e59e59fe790bacbaf7d3aaf53b5d9375d5aa8257f8bfb8f3649b232c8d09779fe8185558c906d93bd5d162d4325e47b335148c1f5e42df9116c7233d67ed44179b508eb1f9532289a0b9bed2b4c8759fa8576494b806694d7b64c147ef6e5d2bca36a904a3efb5cef2896263bbebcd782eff95e661b20e91c827afda0f45922b7aced707c924aab2695dfc571acf0120345229d410bab38ae3305db3a2d991c83fdce7b0306ac5c3922f67b549be4c23b5e445ec4db5e476e6992584af153764df641c381f7e953fd6edab15b0878b22fdc036304477e1d775e73cf76320c7c032a8c634ab12f992bc147c957ae47cab38a1516ccb1c7233606c985d7958d9066d3258e7bcef92fb4ab6a6e6359ea81)))))
(br 121
(pk 8 32 0x570ff0f81c8de769a7ed286b48425f3c63e3df59ec4b6788f48c1f79c926e92ae2c4620fbce495d9f0cc392a97b234b66f3532ca7c18fc5e48af359275d522e2accc6fb8fa327894c9603bc90e2fcfd6adbf5cb2f630897b96eaddae46d3868c80ebec988d0e7b29fcc5b7927ca64b1e893cc088733d65898092c9225e67b3193e53464f2574dc14b2d78279d233a8e788f2ae0f904148b823abf8e54e00e91a3ba7c035b94ca23cafb0e2fa4c96438c420bc14b61ec8be43b0e51798ff2a41bf17326b40dd2835e6f2b243b0e0fadcf3958614d27487b0c0777638e457c3afc96ad9dff83dbf21d1902b4a12790d5c8f2d2e9abf94cc60d4b01412083eb72997c352b1727c95d2b5ca08619e4cfbcb21c0595173da09e76a0db2d7ef)
(br 123
(pk 7 31 0x167684487fb27d668fb68145d703a98bda68bae4b99b2060d7f8334d1797caa930c2a82ae52a8a86ae6d26d64bb532fbdbdc24535fb75a62f33cf1334ee552fa4adde737408d822438a4390300dba4b2ed7fae6783ef3d173daccfcdad7b50bbd743b390486d78a5fea92584ee8ddb48d041e7b5a80e5d93e4bad4f7e729e9186fca7930a77e66536d20b955aaf)
(br 112
(pk 5 10 0x1d52212d69e6eac357df99e59022f289e7c5)
(br 119
(pk 7 20 0xda1cbc29be93bbdc43496d79f49553cf3e521c26c97df980af3b2946c8caf75511a7496a705779ddb5e40527df91453f3acefb1553cb37eea99fae49865327c5edd3da755fc9ed77fc8d8e770dbce2a2ef3cd83c5ed253ccd28bce75619352ab255ad)
(pk 9 41 0x79cf8bce0a3926a9938bed5bd4e1a016ce14e8a5ec7b8a756e402bde56ecb675484ef7e678887aff1794407681ca74627eb8450da499f02a0b81ccd4edf869e29f0c7b820c43421d3e2e79faa417c5a62fd722c970dc1a4e92a72fb7445eca67779a1706ebb16f00dde24a7b7677ca51569e70d1b8f7ee41023ba320e4c4f7976f642436210393e5b3fd72aa2fa09ed84276650d8e4faaaccd71a467555c0e513fd725b454eca84f64dd55f8bd1444a27f96c07691b1c0e01f7e9e77432880b753a23e7ff165d5ccb1c8c49db166c921caab5f4846e8d3b245e165eccd694eed0d87a0a2d794e2c882ea709b7f72e532359815ae8b1086f9deed256ffd7d0395a03929e22b76383977bf3aaf5433f5dd502511e76619e7dc95e7f1d56e88b1d6e53798155e4fbdd55a404f3d7039d586214dae66e6391e4c82a7cc96cff45790f404a63fb1df64629eb81c373f))))))
(br 123
(br 160
(br 106
(br 152
(pk 6 14 0x399b8d1392f3599259f26ee790a09838930a1f4a873165d1ebf19f2f42a6e9fe3803f9a441e03df8138503d051bee8d78b248a728c6793eb77549e4381c77672fc131d)
(br 179
(pk 7 17 0xfd237e4692b558e49ea9e6bf8a3dc16371e60ec29249398516dfa6ec55aab91b6a63433f9445be4563ad510abdd51d16715b5720e86cbedd1a576393e0eb3e11caf759f38efacd14cb24132f3aa34eccd7fd1751b935bab2af21c9e16fca1d9f8ca33e365eaf3e4877556473d5cebe60ea981f57a7c0face7f066533dd40a5b14faafd3b)
(pk 9 33 0xe5f2f345d994d14b962507b7f5fabc59f55cbdcae5cb49be91e39cf248e4338b0994595c4a9438edfd866e69e64b32fb24a6dfd7e49ccb091838c78b9f8078bf3e5fa2c3e1999f6fe73e54c7d4b6f0cfa9afc7459afd3f0eb5278bce59dd1e67f1d849e9f3b961b9140f8e87edd1367e0ecdcae4dc14260e6fd9979f6a53f1784967ecee8f2cd7cd74bf0dca3d842bb11c269b875bfb6c5cb2cdc8779c9ab330b3ed35797d7e1e20a79f5cf953246d4c917d939916667e6e3a137b33fcbb02bcfd76126afa2373d7e1970e98de68ed7e4f14189eae60e654f88b73e238f7050dc056d0f84dc17dd5e3263a471e2dbce79f2dd9b98e726deea96f06df556723578bf7dc71f3370e5cfb30129165cdcb339757cf9378b0269399015d50dc229b8ec0a4dfaab5070db9b826ca77d0a46af5f53cd769b1c1f6d9f8131d3380f1291df83e51e4586e2305d8b69984e4df73cf16fe611cb3e29ede39e46c21a5727a2894576fc72dfe238f355e394a9962f5f928f0fdbf9cf39654229cdc74be91c92cccfafc8da90eb7fc71b)))
(br 100
(pk 8 28 0x197f4f3e3916d14caaa33accb9726152615664b8993be4f59c3686715ba6e0996d2acf20b3e0e62a55169b82805509954c49df89633a551784ae83912db69b1b72a020999a2d3e0e59e54249a2c578c9549f909abcfd92b2e77d189f5789f7e3a22e9bce5311010cc8cbc865f11af17d543f3be239561c7eb3e0dca92bbf94c67dfe111c289fba234136ccfb4c3a133084613557c449be41dbf5c81f4f027bb161ccde7e3e36645132b7ca5322a08e8923f59afc344caca1873f47fd20f559973bf99)
(br 112
(pk 8 30 0x7eae47f9d92da54d93c9bb5c67836de096aeff011f5ca766f3aba28b60e454f6fe45444d676129a6e575a92e58371a5593f20773c8501c7f6e6a55edd2995db2e215ff4715c3e428aec561f30681d14993dfa807d4bcc6c331c8357cac5bdf9ae8bf37b917aa8ed4e645ff9a6fd53a9cf3a8e50b7e09a6e8a37906aec255cfcea4f023a375bbce029f8defdb20bc455de7ce2b757b0a7e118b0db6783704c0e3f88b26be36c7f07faa61dfc072ba7eafb38134f01d3fbf27ed4804cd854c36cae73c4a2bf9f3903afe1708a2dbaaf2b30a480e64cccdc3)
(br 116
(pk 6 17 0x799176e8a8207d787467d3ca3d19a7246d8987e617e875d50fd169b9bfafa4999e6e65649bbab0ceabe49f)
(br 111
(pk 5 20 0xfe55c99f5f93f8fd5043f2bc75256729b083d164665b72acaeb927a37f315ced370d)
(br 102
(pk 8 21 0x56c5206d35f4be4f574ab1c5e8a022b115797d846c0e8335d4c7f3282a0882d7699ed3d0d5e3a22d991679a0e3a0283eddcc99957b7c133955cc7b9cf93e818ccf9a3f015f201ecc9f3e599b7199825b9120a998ebe4f2b27e43f03899206b71030644b6d9bed74ad2bc8b2a48455b1534b74537824edc6d149e4d5522987ce7b5c3f86112f966036e45921d2fd3cb72f0c28c72b4ab32530ef54434dd3ea2cfcf90c1c91da64c914744b2b2f9afd50d22d5c5702c19d90737)
(br 121
(pk 0 0 0x0)
(br 119
(pk 4 11 0x27e3c5b094ceb0c0a618aeaa4875371b)
(br 157
(pk 6 32 0xca23d7ce78d8737e4f92d2395dcb99ac4c9742a5516cc7f02bceb38af3732c1bad12a326d845bac4d674295ca704d3832ce487599)
(br 187
(pk 7 24 0x3f837a9d71cafc3b0d155e4b2dc0a28e4df2dc746c1f84c1d4b36c5f82234b90637f5729b8022fd70fc66f74102e105f06a60287c654b3be41a7f0515ba530662f0fc6e19b609a6e2b4f3dcfd45af614597dba43534dc131cf65906340a4b0715f064b64d15a69f1e6a392cc9875c92e4f85)
(pk 9 22 0x12aaf2231d7cccb7bf27a6e3969feab793e14c9ca6e2f0ea796601d732e94d3b3baea2c697286db94cafa8356f03a6e2f454f34c77f4d733c9eadf045f411f8d85e1d5f8081b0ec3074073f41530373fdd2cc06484f0896715aec71593ef3a3cac0c6745d72533fd2c7b08ff72a1854a2ed29fe55bce4f94c14411ca4a794cd1edd6992c3e3dd5e8a37ae49ebf69bd94d6ed7010897d84229f6ea4a09940791fd6069282dd4617d04e7b4ded818ce8b9f9a530c55303e6e1d34a250fcd35795a0ccb490eb5202198ac3a4992d05244ad3fd6bb7c1e066ccaadd16f1bcaf8326bae9a52587e49a2ff43a33896af11e37a2cbe9fa0dbb7f6e1ff7ed337d243a2f41a0a78d2d9b4c565f0e93d51319c0a83011067e4b1321f8ad7e1d4937937ce5b8065f69afdbb27fba4f19cd31d57a487f0c6cdd27c2b33d4b3178210bf095f044599b5282bfd44fad1b2bb32921b93)))))))))))
(br 140
(br 115
(pk 8 36 0x3c75cd2bfda5bebf9f70686e3a3cd740ac72ee48f7129e49d30d2c97fd971322315c2e6b8fc7bc91b232b33d93c3a9b8170e7ba5ce7a8e47c3bc7cac3a5b6945b6b895fc31e28724926190e070fd4ca099a1ac3a689f3f1dedc72eb62564d6ebe35d1f25d6e4f06ecc3b0cc416f134bfaed293e1a0ae4bb0298e5673c34ab8521c58252c4d00eb99ad32ec1e5f2ad17695724f3da0816c97d7b91f0217d3215c4725add1615cfcb347d7c4b018535c9e870ee563ab3941ed8e29011b92494f114dd85990951825a58673c46968b08a1cfc3f26a1567a8618b9f917995970db0e45939171401c25b822680efe669953c0d5984f899bfc299f078cfc64623902617f2e43f9f1f862ee4677e49999bed)
(br 109
(pk 8 25 0x496fb26831780b5c5bd6776ca686f342b45b7f7f22f69ab50a0f8a46697321ca1b336e1d0bf4b56a1bdd048cac924bb7f39e4b5e4fd26320da793f24726ed06c962fca41924ffdc9fbbe26eb8e794d7d2f8bd5aaf14bcdb706e193f6fe104f249a5f9b9b40a31b20ad16fc6de644df8826658568c5fdd411ec2b53924f32a4bdccb76d8492be4f8532a294c29b70fc8f1c42e960fd912df110a4772e09a55bab28b41179be1f9967b42b1c7537f31198ab7598bb07c1379f32c72ca8b88a9bdcccc8e158e88c8c49e477e5fc5114148edfdcbb749f65af2492b099913996399b85639496eb32829baf89)
(pk 8 28 0x45d71372797e7e0dd6a0de942fcfd6c5b27db8d39fc59a7720dab8361f00f995ce18936a5b2b828363bd92bae46967b64f91613c0682f70cfccdfd5d8eaf3cfb679958da142b57c7d9906e491fb3064302b75058eaf2fa4e4d37451897c9be64ee1b59722e7e29a35bb5cb22e95e1a09aeb3220d93fce268113f6187724b464b285235996cfff376c9fda0ac6caed323414912298a7e66da328b48e821d5ba7e8b8880919b25da297dec07915dd23b0ace19f28956edd5999f0e9cf41bdc3bd9b322487a51de7e499ba0b8ef7dd73dabd93ad)))
(br 155
(br 121
(pk 8 30 0x19a27fede6852309298847ffb86976b28bbabcd72065670f3aa330f045eaf6e92e06766dfc130d32ccdfb41044c8cbb011792ea629c5927502a199c29bbdb90b4c8b2a62b41bf519129e2271d22925dd5fa46d9d64addba83160d45017b10eb27d813fc25a52cfe8060cd28ce024f9fe34036f84fb15c53fb006487add9ecba19f7d272ccbb8a2ef749267532691d14c4b6a8c6478a6fb494319d177f3ed15bb5a14d76d364577dc5cdcd28b69519031b31386a8ea7ee1383b090e49373396e9625d9116356ffa59a2e075ba7cb35faddbb87154b499f6da5456b719d0d4c9768b3dfcc868b313cd8cf70ff55f)
(br 115
(pk 7 23 0x8895d72ebe866ee77d361183240f9b9c5144d58b20e4c828a5e1157a33d987b2036fd164a33e6e9b5f1ecbf028317a2db97e7717a080a4ed3a95bc66bf25a087ace13255e9520dc59e1ab73ac1700ed5919ef63bc34517d92b39c5d5148d367b4aac9dd1644da0f16f41affd8be826272493167b5fac824076e1)
(pk 9 31 0x56f1fe13b4c39bbcebf26e86018d1eefa02c640f8119704491b31cd9e745ed427128e886f2dd75e6c2fe4f6d29feb9450d79cd1e0a31816d55a8b9fe577f679c0586036429598bb036e0ecfc012900aed653612cbadaee4d81c9f79f1592eb227690ce2d0a0f99695235f911a505832f96621a0f48741f79a2ccb5357a474137c93141b264d3b427b74fc9f1589a1389a1ea6828a6fabd6e91c91cafecfb1283de7466e72a01052ee8ab719f5f0db51910b7f45b4a7d82a7ed379d0682237e33d15e63eecc1e40db5ddef9ee4a26db9e6566d8b4fe143ba6e03e605696db23345cdd28523a555bca3cef99f11e6595d7be4dfcd79cdf14c1ef359d05da914ecc369f93e6f9107cdbbfb4d7e1732ba423b7f4512958292b462142a0bd90a0240c865ba46a65177bb4d6505d2a8b3de4cda798fdee79810db4a0082c640304434d29cfc8c8934e0f08db01b53b341937ed6e8b1ef4c13e733e598397d41abda6dd5919efc53a642692a2ca47bc25b8c24ef2c4a8b6ec4286444fbdd5986433cedddc3cbb37bc9a4aff5)))
(br 165
(br 146
(pk 8 27 0x187fd3dc57ef51895dee30cc1914942586658c38c44bd5b6b24336e7e19e1bfd8f90c3e22d697dee83594aa1bf4ecfd01211dcb95092ce21d1295b149572e76029cbfb1db1d2da0dfa3b077c47edfbb60f3d8149f450eba84351fadf9561ab93897ffa36a64ed94836c9f61d796ad07914a4e24facee5d81b26d48904a36446dad92e4e48f36752d8049d1447a6d66c60d83609c6faa990ea5095a96758a30cfddfb9709654270f2552e5f95089d6c273b3be9b7c51895fb114d9d40713df97ff6096a8fd415b1293bc325f72ebe99a43291df4622dd84a1eb907c37c97a8b62f6ff14be80acd150537f724fd433d9eeefa0907aa796ebfdd)
(pk 9 27 0x5f83d140f9b93c676e841fb3ee6d15a41e0a4de2e83569a5be13ca41af7250be08530c64e0e520e26668b563e0d8a4ccba268c7b17c5094db627371cb894cd56a787849d9a6c05a768543b4f2d9e4672f07eff4fb4137cfd110d809ee6ccb1284e97419fac60f9fba446cf937fe4ad071fbe7b3c1ec7b3c91190737ed92537612dfed176d0e92f0ff4daf125bcf3d86bcda5720f9033f4149f3753d07643fd6c8c47149384e20f4a874943058e2da2df8664bfbe4956c5c9f6e937b556e7624889395d7be17e488293713844949714c90e86d6e9fbd96518cf8a3ec3a126695c73dfdd3ee0807bd8944e1f81c9eb325bac76f93f1141acc8ccfbf00e7d892307bf92ed5a268dacc9fdea00ed28c9341133c32a3d2393e9fd99b6956ffd50435b57e412ec9abf6783f60c3da979eb25cb3f9c4dbf99fd45e570d3890667c936d3345e27c4e53bf6e59afada27750b7f0d6ea6d07ec26edc712ffd2fc36676ec30a506b60bda43f7d92c95ba9f93e8cacbcdb41f6fe4d4140c7bc32dcbc47cb07f7edb9eccf5f53719fee6309648bc7b97fdac98ebf7dc3532dd4132bed3717f53eccf2fcfe712db1d4cb777f3b5f))
(br 180
(br 115
(pk 9 27 0x85eabf3f15e99a68725c0a023bfbe533bfbed1669e6496636d34d155cccf65b8ad8aae0f0eba9170667a1baaf7d6a14f085574db7961d4a89cccc9af8a45cfaa90286716ed8be1e713da68ca56578245a7e8342e130ed31592cec0a57c9e121d0295cfb8a666dea83c252b3d8bf0607668772b6d0876d01886da82fafa6433b99a1a4b678965bf72ec766d82ea3faf90ac669e930d6f27b3e0728ac77702998a44e7b45bb6ccbaa0f41a0913327b072f2d176f928cfc71be0c81f5a07afbf61bfaf84d7ea81e33e287a896254b81ecb14d78607ed07fd23356d8e3b3138a0f22c17da2ddc124506e0e285ee6b9c3176d73313dc691431716e2c67a19d8ff0145b286daeae61d0e561c83d0a3dc14f9248e6bdbb695ccd6948700b190caebb1dae44dd20521a79b4689eda966d51fad9)
(br 105
(pk 9 34 0x17c5f850e91a28a6d57295335bb3aab742a7fd45cc4a1d231c9c4298a7556d87332ddd52230f6645f3d71172ff9e063cd3f5f3f8be8ad757028db1dccc7f19c4af8918e43a8a762ba7836428262913c755bcbfe69f88c58521d45270eb3f5f6ecb738a196533cb64d231da2e981f1294cead7298edddf114c9d8181f4f0762db40acb642b18d4d3f03b695d17025901694ea80d9314d0e1d656996ecf8ecb629afe6461f5c4aeada4f14c9a2523b5cc356ec0c7f01458143acca2ee832c67e6be2538b74dd2736d945a291814043a458131dccfd804b267429662cb33f1341c238b5f466b2fb36d0a03e78475488e1f03e560dd712ba8ced33ab93299dd291d9ba75c989d7df13a9e5a9b263b6ea50b4b338e14e06665e145756cb966885755dce45f29e53cbdd8a67577fb17e4a767144bc588b1629c213967d47204394f0a4855b3fc9)
(pk 8 21 0x22f2a7baa532b934925718a7ec649d324b3cd261b56505017cc2976c4f1d5aa67d917dcc86d3f454595c96ad227b9a5feee2b5998a2bdf43a1240c0ad36527d3f02115f20a4acbdf754b2eaf9c3a7734a6e6a66f98c455b14d3023aa9b3f2ccfff32fabfd41394c162c969807cc446c17cc25b4d779f4b26ca9a0164da9af238b63a6f9e76e31a0d7c935a3cfae8356ab9ae6369773cd0656b24506d96b43ad26f8428337d6e576699f69b756a07a0c922bbaca784b3b924076682ca00d3e644daeb5c7dc98314fcc575bb335ad317cac8dec9d8d)))
(br 185
(br 115
(pk 8 26 0x213dadc4e07118b1fd1f430cf1c2477d2458ae47cd750fc3a46199df32332662f8531cac066ff217577128197c52a4dd9625a32171dd53dadd5bdf6726660866821b096fe668e5d446969e664ccbab1df64d83a619716cc8cc8b823909c22305787cafb2ba85d99373075c9e243ab44d694042ff346c7759b189aa0702808c75a34630de265735c85867b2367867c3657f98404074d014acae8c892cda506ccfa8661b7508d986a09aeafa47dad92ef7c5bc23bb3c040f7b16cbc29ea95bd76c9)
(pk 9 31 0x663f8e452f359a4703aa614ab9f44704c7f2db0ed285736758b92a5d26ef7e8e7567e463ac5e1211dd1fd724a6fecb301b724866a6c769b135bbedaf991dd3c2f06fec721d428ac9be391967e1932c42a646699da8fc92e0151edfc130ecfe9b4596d87920106adf98a76e49ea4ddf678e647791c394f0c692ab48e3b09c275754a6c727a8e9fadd0a251c91a477d8774a0c82f065362945b0a4733caec3877ae9b96d3f13857993350a461d12adc9ff109df67112a143ac7334565704c1b63f98be542b25d16951293f745b2dcbcb72b12919dc884dedb74343a056643f078bd955a66853ae2595bc5f16b62dab90eea999614f13ce42435c263925e6e292d4cc9bf9aed9367ca14976fec60fa544a9986653841209b324213a30270433017726ec2952bbe6014b3cd26f55326c82cc81965347a99191fd240c8613399d73aa53b526da74c0569bd91f572d5997d9ed85cb9dc8c932998c878c92c09a149772e467fb4ad41f4fc937ccb2e24020f3b95d7d458a44246c99eeb4f7cf3bd8e5d518d4c977981f5bd64ed))
(pk 7 25 0x30815db24c3a9b6d0384316b361c131163f5933e8f965a784be3323e77c1db285fbccb3277df1b28503c9c4267c0a499c4f88e9efdb4fc0e2531215f68c82fb1b17c7cc7d3f0de39a4fe15dc2f7d0a1b04d1672198e5955c0d9c959f6cd039829b35f08a57def81925cd7ed81516da4999a2b0e918fec72f)))))))
(br 121
(br 115
(br 91
(pk 6 21 0x9ef276496c031e802f9830575ccbef7c934eb3c1f75b8935a342f232bca9052c6300ccc630f60d2656c305e0eef15c34036990e5f12ff035bf6449e5)
(br 73
(br 226
(pk 8 34 0x15c929fc9ffd974587e7a27191caba3717807ee56b478cf0524cb3d31dcf7a4818f76a129edf794d22e80ebe015d95e13cebecf3f2518665700a1c2a46ffb2a5897722b873ef062bfdd5a8bb6f2becc02965da3763008158780c08e68f24d7e5ff326575f906e7b8b814bb35d0fd7202176fd1b9e234d249ef236dec9b0b4d47259e8ef2bc5c2afb606f340e836987b3f31989db1f2ed91e97d92cd2c64b8c58597ae825bf52e90c8b98f42ac2850330c37e49cb97d94e23fbec943a7717f323d9cbae8a70f5fa3126bcf903d18e4978dc7b0dc2ed8907e63578addead3ff0d95a64bb7)
(pk 9 30 0x15a2c2a01a4b085b24c5e1759e1d3bc1572511decf020f18bfe4ee9af23e02c600dbe49830adf72dcf56aee592406056de95389455eb961077b00a1c5c67bdcd33d347bcd3debcf70192cf3466bb34c19071631335ff02f6c6f80f243554c99a0ddb79f71b807b32bbc45bc9324c18c4073d2064b028095e2eadd171237c0666777fd6f669d5385d7f21ed3a8dc2ed9d787e0551ce7a3ecf2ed168a311fc0449ef24ffcf4d2da96e8ddeef15c8d0697f5f941c8a837a9caccf1c91625c9b1c5e150668a212f8ca14ca8e4adc3dd7a1c45c957e14a98e15c924c5a143a1a2727096c922b2de21e54af46158adf925dcbf613babfb6970b3f752ea99036bcadbf9dcaf51069fcf72f6795f873ded41a094f6e5d9e3fbec1f5e7b97c7cb7312d52c1abb3de0d175cb28349643a1945173d5f))
(br 37
(pk 7 31 0xd1eb4d8e47248bfba5d470aa7effb5ccf7c0f4a5f21c02caae6944ac814818398cd1ec4c66a769a2e7b82b6f569565d9cf19e7aa392c930dfff3e425b1f6c772fdcc487328a8cf0ab1d8989c973f2facadf0e24e1803cee950d941a02edb3545eaf00d197fecdb79cf47de684906beb2015702e9)
(br 64
(pk 8 32 0xf5e4b20d9d2eb3539e2928f95c43d525525bc3d0507f8197c9b8f4065fd95a8923781409e2152dacc425f03806831b807c0ee47b015d887cbded34a84a45c551921ddb303b2773c43d47d5cb2721bd3af65aabe2ce77ab8159e265ddcb3bee4beca197189062ed739217d9eccca8970acdc4b95c72779ffb9deaf654aa4c4e9595c72cab2952fdb84979b3bee7896d898556eb27b4633d172cd65c1dc23865d5cf95e93244cd1e01aa5a6559cf01de22bdb917a392cf976cbbff8214b68ddbecf138e4a2ed93b994fcee2bcdfdcbeb7632fd3a92b7232be99860f682d353a7e5b464669521fdcaedf5aaea874a23fa6e5f0a8afff1c937ed9cf029e2b783)
(pk 8 28 0x870d31a3e8b2bf4cef498360c9dd2c277432faca49969b9def88cb9679d464cf7b7be3da6a11cb0d524e38f6cd0c724369c1ef5ce4aadb78dfa38639245c086bcfc0c57ab57e9bb97078de3d7b7be83722586f92d1c62d73303f7c1763e9b9568764394545a55db07ae48d261727a5f80e4ad5833bd17ea9a47b072cf24cf1e8f77ee5d0641ae517f7c4e87cdc0156bdfef33d2c3941f3c079fbaa2a22f24f6379c514cc872e4f79ffeda541b949d4677a8a0c31f3c02ab09ebc0dc54b94139432b00e788d00e522defa9f4806c832e498df7224d0e349ec18050624836557af95f0edf4a05)))))
(br 155
(br 119
(pk 8 26 0xafecb3f349f0e85514ab0d21bcb0fe6798f3670607f08869bd9a8ec25f21c1df7d22311c5bb8f7b3be93ac21d259dca6a3afde6bede779f508f2fd93dc14792ec3567ae491e66ed733e9512be2211381c8d853a771dfa847f7640b818c3167dc922ddc775f3c981d98f9a57b9f11a7dd947d0cee5f908375cfb0545ef34bddd507190f159fb339668a5b756e91ff35ae75d291b4d7d159e2fb0547496b29ba32558cf3f)
(br 111
(pk 7 20 0x2492bbc1796a5d7c54ca559e7daec8c3bb3f7613bd8f75e3eddc75ba1efec9aa67d7ec0dba795f0a8cf862275f17fed243a2ef9746e2fdaa69026bd69de6e45a4a3246bf61c043aaf8334976ef2991fd743750e9573f)
(br 99
(pk 9 37 0x119b2e663f42e942a3b1b7f25ccb27c39f15abbe20981da91886625ef798120f95fecb6397fbf3ad03d5d23e09cabfe79249bb5ef88856ac32549c0c7ec4e599e5fd8ad81a9fbcfbc2d307fa8a6871f70d5cef5b16d08e8fbfe7b0dbfb6341bf2cddfa4bf1299aaf159ec25575397d2a336fe46427066fe5719a74ee8249253dbe207139e5df0ad5e6fb74cd109cb826b67b4ebe2852baff815f97f6854eb7504f77e9525c5f4c9f6af31be2ff9f75ad2048fafc3184b2ea3ed719fd9f70cf2d2ffafa0c5e12ee9f78404df03a0c8e7d94d84df4ac5916298a7e7f65b3da30efd5e65b433c5a4fb46ff9e4742a20df2631d49cbe77c479479cbfdd98bc31f32484c5f43d9629ab8ae5313ad95d14c08ef2f6ed78f63a7dc8e6a41313877e232c545696e49ecebf61edba83f3eb54b602a659be277ab8b6f62718862aec5cb3f392262b83967238a62a198e929ba2f16e4c59de6e61416eafd5e461520f4c9d1d03fd4469659c64625796df6ae0ae916e6e2bf78575b3f)
(pk 9 32 0x12ac2058a02f2cfb9b97c57312067c5e51f33ed33b91a7eb326e4a09a9ccb5c92d7e46076112a3adcd1eafed34501e6f976ad13f66063f0179c1f6b98c4c6f34ffa82fb34921cf12068b47c62bea475bb0966f247c3e1d06317ccb3122fbb8cf9bc31e7f38241238312c6fb74bf242a46a38067727c92af69199dccb23571ec07ecd70156f9b4c0380815e6fbf3b4ee4d3ff090422fd329d8b36d81c32190bdcb4f78c9bee75ba68f5aa45c500608e33ebf94cff5b9ec7faf8ce02a3bfed3d4ea53821d124941e1d4589c217729adc537b5329d24a3417915b14db47c1f4118c4bad4a981f9b74ad396319391fd8db77c65abbe24a84c0e23454120b7cbe212b56c86936ec90a9e4ac8fadd11cd79bbec9f56b0301417888b9b95e025342b5c8e4b0a749d5f1f603ea2dc110c18d))))
(br 120
(pk 9 32 0x17e6934d983bf9abcbb39e2b0283e78c92bb3215073ae97c034945436993e7a6903890f716e42cd5f48740a3107cd3b9798aefc0ff4a186e2e5e4df69b0324cf169404d29ec6e34ede0c68ae928a9d51c1f46e2d812acf10689694ffad20a1d87258f2ad41e507a04c907366f27fbb8963a175063b8f609945482792b451a2de0fa32f35e7d413bb2fc3d4194c195995c9f21925997aa9c95b3cea49e62c2997128e44e432c9c583292ddb32fe191bb798eba85672db0376cd74cc274cdbeef99e35db54678a678ceb768349552c393a9f0fcff2d95cf208e2373d86650dad1ed9647011ebc0f1ee4a096cf23953b749f29c5caf493c8e5ba6793e5335cd679d3ce0c4b93eb36e8e647021ea890b87ed253c275615faf9670e9e26783e8c81d1724924cf26511d726df1bf4c8f31ad74ea62532538b1beb645f6cc9c124bcc93a7097ea74145c62cc8a71671612d9d526607dbf7c82419d7be05dfdc75c0c197dd8cc7a15c5627690a93e92df5b8d43077755e83b24eb329286cbd5)
(br 160
(br 119
(pk 7 22 0x232699b8539bf9b4a466907c96052fa1e559ccba626e975b069371d594a9183eb3b4acf1e69badf549521eb991b2b4b146b9ce80b85a545cdf0cccb128265b63a55bb872fbaa77cdc928f763be6e07f5515940a1a0ff534d25153759eb8740a65cdda9465872ace7bdc62d7277ce074515927324dd7cf74b3cfaa46f27ba0d0dae9b956cb3f)
(pk 9 29 0x9facefc1f03b1de6ab463af06367ba2532cbf1d259d43a5303f983a0a59abde697cc6dbcc7073c4f925dba5704f4fb883b3696e95d18f31dcc8210280895e69cf568f55bc664b69b379e12cdaf242b82c507fcffdc975c9efd5992588524bb451ee995615fceaf5f894a6ccbcc4a9e8e9bb8a4645e127fa6930c82f761c3a833e4ab79ccbe6b325b497de4f33cd05e408e9f9a72a2532a1d6a0faa2b9e64932cb6f3e598e98d0da914de25f2be945be231f7614fc733727e2cd0cae6ad693c66e0f95b5e575f8850404af0282692574dcf22bb5eb51b8fe2b810f20aa3afc81b4a23ab60fcbf92be18b697943e7abce0fa1cffdccbe7905faa8bde12b998a29c58e466664568a3d9d3cd191791c158f674742b45af51c198eabccbee418a5b6e9974de7a482be0f994ff45b4c7a91c6745c9d02f72fab8b92b1cb59cbe57ef20c8af78475d635983cafd24b19809bc92cafde2df99dfae3cf92a2d8f3a638e87384576949530cc79d3d4ab9b8f73d3de6eaf788d15c79f76ed0ccf7515f5d2a46bf14e0a372ac024fe6fa62b92609274faa29ba828e3993bc839b8e8579bb4c3a8267d7d9))
(br 179
(pk 6 24 0x17fa89de5ba840496c7fbf727f0665c2d25706d9af3d96ddb1e93ab2ee37d3fc3baa496ebaa8cb0e43b295e2925e4cbae53)
(br 165
(pk 8 30 0x29c5f2d8cc3ad39b8fe0267919f6c79d5f9f6793ee9c869d3dafdb8f2d28cc4efb9253a4a474a97c8d7fd45b419269d694aeeb95675f21f75f62533230cf2e9be49210cde245ed509c3325232b17d245f9b91a373fce3e1911a4affcb0ac08be255731312919be511fc434e178ace5843d2ba9bff6bf61c8d9e3e4332fb37b333c0a953c44dfaab52852a6f90ed302a7caebf01c72fc742bcddba1d064fb27c66bf69a1b0e8ba0dbacab63289c8d4eddc94b8575f291c4a6f918089cde4bca8fee0ae0cc6ead3693cf6c0dcb84a76edefa0c1b67750b73e6fb2ead50c7755fcab3892eb7699d4631a02ef35cfdd0677c7fed1b9188bcdd1f87645b15b0a75f6dd758a15cb6b3fdb753a0f1fd143a462ddf9e265432b3efb65906584876f3f)
(pk 9 23 0x1ef5a257b94d14c68dc56abeb9d57e756a10bf74e8bc9117b7d22bbdde700e0c41afa2ad914d2fd9d4ac8dc0195bcf06ff1af3a2b9ed5ab794028a2b5be99175aa77eb8ac1f09217d25b23e93e62d813cf4f325aa49a7c26103ff36b97fed1b8ff6479ce9f66f81d06dd1eb2b4fa8c4b6d20f8e8d21a26928a8b9db337ccc2badca643899a58529fb656f9bedaeb24659a5d770724dfab33ae531ae7ac9baac0d5b24bb1089bd9da9270836d577944eab9458cf10a98bdefbb89242955b35caeccb09ae312b9d5128fadde6ca2119f2bbbaf98e8c461f69807f35c8853f2b1fedd6bbdcb663bb9b6d36129915bec67923fc57d45715e063f8d3a8ff29cadf6f31a12f8f780ffb8e8a656eb9bbd34389fc5de6dd6b985643fb857a621ddc5395f517f0eea8eeb76a2de9ccd0299e3f9c43a46c2cc9dc8b91b0f81b5ecdfc3)))))))
(br 119
(br 109
(br 180
(pk 8 24 0x3c4e462b79ac8f5a6292689afb7fa5440f7659a722f0a74a613dbefbf39ef9bdec64d3c0333c53fb754ee6ec52567574a7dfea5412a9c56761b7d9320658fceecca9e04751c93d516f1a794ac4ff7c52ad4313456cad3697ce4a9965da98a74e299ecde1594ddcd37d8afb676c4dd7324959dc9ecbe7148a4f49299e74dd719e296edba0f17321a9a2c81bdf37daebe35d546f06ff4eaf983f79ffcfdd33764fca1ebf526698d83)
(br 48
(pk 9 29 0xd33bffda5fa7e89ba754c92c8c562afb0decabe0df747c9b360628f660a9d8b25377d8a4ee53afa25d32c1f661fb74f3c0e2c79e8a4f93c0682ea3803197023903569dc9329ffc7ec92f1fac753ce9ddf62f1d02b24a6f39dcfe367992d541b56a0ba6995a5faf23ceeabec9a362f22e9103f351d64b3ad1bf5c69576a3abf94c08ea727c627722e99ff2f228bf4ab56432d3aad8bae64cfe458c8ce6ba69e6f2cf3edff452993e7725935baad79cf2f3513fe75594362a5306cdea724cd75579c18f394d146277772c9e27bfc7f9bc6c770ae98149359429e4db0373393618118ac50dfe73f526ff9fa5e1f8dab41ba394564e7a1cd888e76d77a6339fa339195551d2cd31fbcd5a2f85618cf3fcde4dc9f7dd912cfd45c6c6f22ea60f3be9468f023bcd47431c91b754eb2fb3ecde5322ddcb29e623ed7d4434d767725bcd5a49c92993d23c53f5140de1a6ed)
(br 81
(pk 7 19 0xef7b6de26a48de9b8144ddbe28f3867a4656ab092c8c9dea1ca259567eafe4dc8b4fa603aaa834f798ded325eb984a7db0de478b7b755132315288bd1524d280dae4ea7b2805924f2b0de0a186ed8d8ca278daa8f7650c7f0ea6dde5333a51464f36720d14a72b57f4642de8cdaa29a6bb6d7fb)
(br 37
(pk 8 25 0x106dfd301c5bb64f33daefd231ef08de498a27985ecbf4c8931411c296bee8857b279fc26c9ad2cc315b17f60e51614df1fddc550799c3cc51d376698f4df8a2f9bd5a873622fd8f7ff3ba89a6fb45d2aff8f66f2f811c8b9261efd229ca9d9749e59e19bb27bb90cfbfd1efdf510035f6b832f25be7fde629836d8d2e9b5ccf1ec65d171eda7e7c7b5f34c96df35fcc1b27cbef3498f41f1db8aea9ec6aab4bb9d)
(br 161
(pk 4 5 0xbf0ac72b6289aee53)
(pk 9 31 0xadf6ff9ff5f1cf5561491bd5fcafe33b5d4ed31507c8a2f80cefa51f6eabdd9269d533c11c3bc5ad0de45c54fdd53ff661899c0a3fbbc2a45fd863f72b5e0c607064d45c0a2de5d81b18814f392f6fb4eb74054f147d30d028c49f171ed11cbcffa7c6599d0661d73b80c1c855174aa75ba4f1796414064d7d9dd4e32e00d0608e15b28693de7d16953d87b929d157fc830fa4720d34a6054aa035f593d22806dd3cbfe5f45de693099736a4e9abfa1717bd9672b27b4815de3c8d7d80de6499dd4e0474176b8969b279e40a1aef6ea8effbcc08e2f756294c4b27811d6aab7a8e0f9dcff53bbdae052de7ebfe49c1934d73b3e89914ee3bfa275a1e0aabe2ac901ac927fe04736ac815ff7786cfd2ded72f1ded2988acf264f49f723a23996f334c3e451a3ff9327bb9d57eeb8a65f9510ffe9a17d845e1d01a7efd32df6ef7983e00dfba64d7b850fd86174cf3bc28cf2f3ed7cf74e7988511915b772a5ec0633e98bf649d864f298a8774d4500d2a9d27db40f1afb6b956b46995503037fffa3f64c56b9aea79d29c818a8f69e7fda54177d86bbb7c67b266ebd94c9f028ced724cdcde0d1fa91f48deff86e9bcc1f6129926fb8339f))))))
(br 115
(pk 8 32 0x25c494f51c877fc051ee9552214a97c05c390d767bb4bfc9a0e0a8af2995e459e5dad73fe598067fc597f6b1ce7917a5206d75f42a04de5243a007b7fb8fe05ca6d1b419ef1f20cf4690641d98150c860e6202868bcff24d11da68318b6949a5aeffa7ed293db4f202e518c640724cdf18b328a9ba0df677512180e5e513fc9ada7c90e791a53cb0edbeef7818a8992e8fa774c3f5399a0733c9e248db6fb8bd47464be789b4be67b1c0a2fe1d8992e2b0ac3015e47779e8b86aabf9be1b3d926516998878ed3d32eb994e78d0145ded43cd8cafb1b2f9e2678b7b5c5e7f9e51918a7e7c9448703b6a591f6b91f0546e79e9e40ca3b7c3566bf259fe0bc141fbc02fba7e73c7fdeeffd2f35a69b0d9efae4f2ed1f07eff9ad8e777db4de24b33cf2dbdb)
(br 91
(pk 8 30 0xc0d3717359c8c9be72cc55def706a7bb679cff26837a1c7a7c8ce4df316f348d53cebf9a45d1e7e75f49f697dd544f13cfff30ba033cde4f3e9b683a9bbed7e0a17f54caf36b02bf37f9b5192729f2ddbdf1e3db59c6beabbda526b7436b4178149e1be79b0d7e677231560ef88c537368da8e9fa23a328facddeed8fe1749f1eb4cf21a9b69679846874df1737be5fa7a6e9d1eb755be73cde4cf135376ea755a4f551bc950514fec1af3da257cf1916cda9f3679b75e7712b5e646d64abcfaa11a796c0aea9e51906a93e6f28e26d029dcd6037d9f1cbde05df38067965d39e2ff0f99dcd69bedc515437a7e3d77b4cdf0a9374ff3d90d39535cfcab3e49e050d76d253726e79e7e9d65d33ce783f3d054374cf8c916d7f4837ec1b94358548c6f1af276c2bd583)
(br 118
(pk 8 21 0x6511f375b26e489da66e91cf31d4f24857324645419be4b69bcf3a028ab97aa511c42a0729923c5de61b0c8a27a2f248d239be1d63baa4b59289674ec3d280a8665f723e348dfe14e281363baa8a5589c8f8d23e7f4d8364e511b8d45289ede692e6e7bc19141c69e51581dbb0d54d9456727b7dac533581d1f7999666a4713f066f9180a6b934e1e65993472dd9e2f751ce7c36d25b5bfddc773ce6e9b1ace588f59cde0ab2af86b1bdb)
(br 106
(pk 9 31 0x14c439ff3fcf5a691d2415372f8e2ee0191ff357f1e63d4fd37869a3fca681ac85b0507fdc5b5d88c9b97e872ad68f97629cfcdf8b83d469f03e3fc9f47da63d4e989f994dacf31973b97f2892ca6f9dc9f0f81d65e7e79956677de6155b9666bfd174e9036e9edb5e793eafe6fb6f31321cdf27db729e2ef6b592ec681befde7a4acaa96951b9be9fb58372c18dda72d8062de548e299c66e299cb69f9c0ebdd4c9a77d6a9459961195ee6eb2f891a474bace3ce9a1ec36d3cd0e789f166bcd6e8bdff2185629ff0d057ce0a0ae5056325fa6f640f9370af9e00cdb7eff11eaa4f8e567c7c6fd3a53219178f366f97173ce4893f16f8cd06c54183ef2de688c7565ffd28f3c5233952564ef995be02ed1799e103151d2fdac37f2ffc53359be23ca40acdd3a6b79a8fafe0dec137fe8c66dd599f80de1bba780a3cd6d2a255986f8881bd976ff9e794050159fbb3cdbbc4c2cd34f6a767147197e6ff27caaee2ffcc53554f32a1f78b692391399a0190e2a6e7bdbd52281ce14ead431414bb13dff1b09ff38326fee5fb7cffc29073f0d737b242f54efdb)
(br 100
(pk 9 24 0x328872da3e21c067bcb147e32e80d6c07e4744d11cf42373d055d80a3cd0540ec9dccba7364b32ac81d457d86d66f65b46e0359d4ed33b8d0fb01a3e6fa9d3b36d731038a49b03d29653a5327f6c4dd034aa148d2399afb35affdc537d9654ed66face5f3ba889b512064b0de40cb63f59727d3f3b93c8ba5103ed9a6bb0f9fef3117ed90c81ab38b4907454edcdfb8566726f64b23541fea3bcd8ba4bcf5928f997b2a92682f95ae68dc339bc7bb5bb80d4fcb14b293d51662ea77b811c346f46e773d1ed46b49a3c4bf498a79fd8438fc140fe942b45c84f31b22ea3e513a920a8fbcd472ac2ecd8621b2ac9a7c8e5f11089c9f370afbc15cd8bdba512326bcd4ca7567d31ae7e0cfe65dbb8ff13c3f5a2d86a9c5150a774abed7eb2f31df4a2dbfd3a79a69a5d30d7253cb339eac3)
(pk 8 27 0x79be79589b4a3d2694c97039767bcdbce2f289ee51078691ff3d9415065673deb43d5324ce7bceafe4bc189a79feeffa69dcab4915d6803339e7c524c3545fbcdf315f9cad41948834d3d036b5764dc57171a541c92fc8cad7f2d62de9d49153cd54f33fe5127dc566b459b24828bd3c8a4dbf1fc523401b5ab7a8edfce78bc96d32eda579affa2e9b56817b6568aca6d483e0541a7e07491ebfe6555ea997bc2cfcdb9acf069b778bde73790603ffc9a3d2ab0a6e9f9ddf6a39cf25a2956d37546f78936be0d79a0579c0f9f6ef053c74a23749468fbce8317a789fe64924bcc9eb391b2b4df6d64bab4ac2b3c7aa00cd61f83ef302bbf0e79afc3)))))))
(br 115
(br 109
(br 180
(br 146
(pk 8 29 0x3d1f94786e492b5cc0a476e6af0287aff0cfafa3924c4af9f9b7fe3b75e3dcea4ad5219532fb53e995a819263321eaf8a3bc0a547a5bced92406ad48e49916bc865a7e79a68a01a7e3d00c9d71fe0101e532c92af21976dae57ee6ca2de2e581c90192640cbeb2c67e4702b322436ebc67bee4d901303b6bfe92d3026e78e7d89754cb777b93ad35903a99097fd240313b32953bebd16181e9d4a93572ca01317f29fa23a2c52ccc1906f7d253ab2cbaaf37d19415f)
(pk 9 29 0x35d06418790f7f7792efb2de14d745bc04b541f05c1e1f06295f430856eee4b9a5c98775f850035f5520525d93428a76f274081ff67972aaf678ee0fea8839277a75328a41b5c0517093c255384a341ef6ed918747b19992ffe127c5804eabda9933cb98a3dc58bf5e3ba4d3f11238234d95ae041e1ebba9c9e7560cbb3fcaa52ab9658a4556a4c85215f7deffb7f6541bdf32da436443fcf57cef5c8f5f695796dabf246ffc310796bd343df781c72823db6f5cabccb2f9fe9269eb878cfc4c3df7a4703c2a9d141b414ff09d5dfc3e7bcc42506f4ffc3919826dfd0a8aa7da0e59e8c83160e5b3c7456b5c931a86dc82f2cff569972ea9dae9e011279436d27b7bfbe26b4d26187a3e75c35ee20636f3d8724e0c54ca3bc3ced949130a49de11e2a4a46f63dbab4c8f601efd731d502050d53806097f0313406190d3c4d51cbb18a9da69f93db7a1ebd9))
(br 48
(br 235
(pk 9 26 0x15e153bb28ef254735cea900c8765eebb30e055fcdba6aa4ff24d9ab585fc8068bffce78cbba6b27fe91fe56bddc84664ceeb9665136bd806075f2c9dcb869e24bd9fe516069d15972bb6bbed0c14da332d742ea383fb2051989c57eeeaa068a6d86070139eca01a2f361ec547b5f023abf9be6945fd3019a5176beaff8189fb0b4a18afb926b4d37b8bf5cd29f91d1c15410797ca34e451ec662afb1450d7e2c67df6074551d7d4a95e2a512b1a64c82994034f1b24b1c5931056b9a61ab431f74da6ef21fd991036067fc09f60b249da64032fae4ad2bcbe1b51c0ad280ca2a77b0050e4a8ecc959dcb28e51a794be01b034903ae405fe11d7a79a66224119130bd9b6f23262465767f8f20415288d8bf3f03a588ce39185516657fa7ec39ee3617cc6e473c08145f2b83)
(br 213
(pk 8 27 0x2280baa5f614902385d16f6387bbcf450131638ba18d940cd35901ca7ba8eb30239126ebf81cf23de927e4d98b0eb89b31fe43173d1734cbb0cb9fe73dee032a275a4988ced099314fd2c022f217ffabc7b01924fe2f913ee542b8a3d8892da68a65adc4a922a12f13c20aa288bec5bccfa4c9e360161413dffe1b2cc06227ba4c3dadc934e8a8887f3f4dc1984c3f213b492ae4cd57b755051649997931cfe0670bdf519fb2789)
(pk 9 33 0xba6242ec3cfc9ac2dbc034731f2987dafb31d3afb69270c472fb63324ccbc90db5f65d81cdb2565962e089dca202b28afb31afefe49308a4bec6f2f97683018ef5a24ace573c00c49676890aa6e46af63a4934eefb2ece78c40826bf9b5243f39e5deb9803f734d8ef73be063cb01bdd472ecee223628b032f8bf8e9277fe457e9844c5f11a5d065e754e658a454f21701606b94fc45870d8149af2e0cd2bdc32e0476d0fd3f45cbb188bddb269cf017f8d29fe0424035c93d4ba0100ce9cf63bddeca222b35a2744b2a0c360da693d261e08cea2976699f966c0d87078a934c0a6c95ad24c24610f02a6e92314fd8739e1b8327f0c1b4d0c6ceb8f2da312ec0447baa274fcdb0a156b88c6c79250483a589a3e2dfe4e93c8744a05769e5fc98984319224cb28eda850ea2dae89225b42847fece238dbe4e1ccccdc24f32d24d015f94fc7479967fc7e5d93fc3add5f8e0948edbc63f63ecc511d95150a8267ccb02895f113b1d992cffe3fa8e7be134a8e31dbe542a89c4bed3718a8e59c4726a553f2ed87d704e627de6485cacccd1c13842b367db6a7e96db)))
(br 191
(br 26
(pk 8 25 0x8047ea8a5170d505d7fb2e972be2fa88f7674cb92de36c6462d70dbbdd51ee2e9a012cf79fe1b73c034ba01435fe1b6b85df71174d57f0d81d66a5d023849fe6f9106db55ef70e78fd140eb3ef07eff00c91476d02355d51107fae28d9ad134227f957bc0e1a0d59b07f66ffa4c8a9e3bda502e516f606696e5647b3cbff661b265c694997b39cf41702b29dd05db278a564b3ad111a04e958716f12b4dae61f84cbe063dd952ebb6041a223da48102a2b3c4fd7048ff050dae5818ac5bd26031cf578069b0d24806243f24c367b96f4fc12b95786d3fff8364915552e40a567fd34126f83)
(br 37
(pk 8 23 0x4d4184d1474a362b20c6a6db4f4da02d76557f855521e81491caceca67abc96df2897d5fd9f34839e92d728bb5d954724d4bada8a030078367c8373c488313190248b48c572afe510141bc82515f65f7f2a742945a5b5ae2f6b9e9873f4df64b091e9760a07eaf2588815ca154ba49b6a2946b415459a6c98564835e5f67dc520e9c835f9d105ae440581a6c0317d92bd06b25d906369e0db4b6abd4725a2e050f53d72d32ed6593f7)
(br 15
(pk 8 29 0x1be5d899757e94be5f63becccc16b9a146fc924d7bdb031a515bd885171eee5a5960b8b92b2f0b782869a557896b80c03815c86b6f45dae77c539f5a211d2637e9c8ba69145609b7f3ba9c245eff97d5ea215bfeca902a155e15492fa74033d80d2e8032496f4f117d300c018d65008497f9728f5a73c5bc96d2ff0ac9e02bdfb9db02a724ba75ed5a72f5fc9305c9ad73fe9d02017724ca20df7413ab14174c5e47548501e94d2a4c0a4d7babc5e5f289fe44da82d77555e2277b7c6660b0a6e46c74964c6f5797dee51257ec5101397b27d900673c7912095f0d32989344456f783)
(pk 8 28 0x7ab2593033d1972cee66bb2ca5d4b65488fc811cfb23d7206ab3faa77d68965bd5e92655cc5083658eca5f0d1aa3952e912fb4c47ae44ad2b320e48b322b45ae4e898371d819d582c21d019651ab400cdff617da501c914701c5208948c72510956b4d2a8ac720e17d8ad5e0433f8595282fb495787314b7bd8ef28944c367ff6a4c09ce4cb8efb45129e406d73b8ee823905708117c4a443de0724154abb667c32e932488a0acd7b7c0d0074ba16f5d81ded6462d351c3f92deca1a308ed7345da623c4a0353d9815ae2b708e49fb8d31aa1972bcd3152302ace05944a8d549bec152b2fbdd4f3a0e89c1491cb539353a774f2bc18e9b5c374e264aa9509915126b9ff80a567fe7e09d269a68be65a545e0964ae587467dc0326a23a47007a44dd33d83))))
(br 37
(br 224
(pk 8 19 0xd23d7ba1afc89635b78d26902dfd5ec3ff43a3bed81b0e9b3034501081fbb6f5780ce89f0c9a45c6becc47fc1ba68f50d874d92df6a2ede06d7345919fb5b9162a33e2e7d348cd2e89b65372cf4833f3a729baa95900ca3471344da71384648bc2a32e274e5f6df2ce1da57f79ea38bc5bca28cb286a173c93c0ad74982e7f1d1554b6f3c92602e642bfb3df49153c4966af3dd193183)
(pk 9 28 0x40c939d69ab45135c80691c40f6ab9f0d36e063d3031e814539e2069e18c18c33f1b19f00ed2472f7ba0cac8c8ac795cc501dcc2f05f6abb61ab753ce9dc6f7d954c597c45766de145a6565f24cdbc0534ca08e544c9a4994503146b44d221e80c31f7da8332c2e07368d16f111c0e1f8bca296f2606da224d8625eb966dccbb0a97cf939e699789bb52594355fcf3edf017dc869e0d0185be0f4c2867f4a4bdc5ec0c9315a7efb37c36cb3dc4466027bc1bec9e8a73c49ee24d060369d784a13b27047f32c72771bd4e8ac2fb16737b26157554e8b24ffa9d6e047652ed4725903606c99dda6be2b985de961c963bed11022143539b628df792196f20601ad135b5445de53df4353fb8062589714da9a93248e7ffe0e1479e9345afd2831514339e7916f20669d70bd3c0a0190a044d4b13fdc18c2b031a18cdd9))
(br 186
(pk 6 13 0x77d35dcf3f3a592f45b97003d2c192b84f74582fb348c45509c8e04df6f882855a01b1cac077c5fc98ef27ba1c939e498a55a019cf9a42acb)
(br 202
(pk 9 34 0x28e0f9026bba62f16f1d137ba1a23966f26e7ff167ee0a09c0ec777d6ea73ba2811d5fc0a1d14a2c05053a4f6ba0c6947b232d345f0aa322fdba488ed31fb7f63a177d9994781d666ba79028bd725526acba4bd1e86ba3da6138f9c3acd8e078b8f99f81fd6ff213456c85f3967c30cbe6fc9a50eac8fe493909623becf8c59164ee7911c55c3ed34d5b4e05415a6b2d7f7ef1bf9381c2a393bbec3f91c2de4fd65993ff4a4d4339edbd65c5f1877c9ca2c55ccb6f26acba323f22effc92328bb6f85c8bff20fdeef291c0e622bfac8de043179177ee5918b9741a28d06a58b79ff2b2692600c630c45d8ea72f828511c0e2945bf96126ffd664b9fbec027b00c11126944eec20c6080c91993149fb0093748a34fb45931690d7d92686e79ae679279a5354e49a0c52c3994c75c07ad249a6b309b15f267de7ccccc959e7afb6ac914f95742f2ed4cb7f158747b17c16385138a22495be11531c157bf73085f253a791597c37f0929856e922a61f1d547f9469fbfd13)
(pk 8 26 0x3abae40c5e8ba2981dc97cb97b3aa04620d8c5cf106030176cee8a3103a9c68f74735f3556e0b7bdae40eea9cf69addae2a41a556e02c9a9d145f3a00c9d83a5d232f74f0cefc8313289d2811de7a9c5e2deedabfa8e3b817f8f76bc903ae54708ed2296fad06c240e2f6fe7fa2cd754728e35260ba3cfa476649e49d9890fcb9f700fdf5ac3999a39998c82e98bc8ee5f57837a6921ca7803ca6fe12c72fbef5cf3f3a51cb312ff208552a2545b1c37fe59a4d0665967ee56188bcef02c2af22e44197a5d5f9065f280748075db5a66ba7d9)))))))
(br 113
(br 165
(pk 8 26 0x2dca23fa6ed20f26b1c094e9c4d27fe3dbaf8694e93230161166be5b430176efc7bf700c36efd2e38addac5b8226dcb99a974135a74be0f9204a9ca2c738bfcd36e86c25baf9ac3682523fc51d228c30d34a5c365cc2934c152efc90ebb6a7085ad3a9e7fd6e8dd0deeedb1c93328698d1f00d87014328bdc2992ff21f08e1972213f4c2ba1c4b0e47d3b0c4f25d8c8656498ff22fb051a992271ee6ec4c128f8aee39cf07e93892609371d158ae8dfc873f485d35a743a82c3a1b283fabb0f66054dbf9188a98f1979)
(br 151
(pk 7 22 0x4abafc0e4b8c4ff177e73d849a83ff4d8cd55916361edb8141a7b169e0553bed194125ccfb09ac7ec67fcab68f0d623ee1b63f9a0525625364d318099f0fc0bd74ffd5200cff13fff87056241ac668f038c75d1f0889f161cd39788c72557909e9ba1d6e088d0d9eb5d1f0979a428103b73eb2e2abce9)
(br 116
(pk 7 23 0x38c331a543505847b0ec648fb9e4e813dc53ebbde3ec3bae9e8bec238e644924c63653c8e019994924fbffc5f224945b1ca243b0e7924a36b03656825f38a188a74621d4aadc2b8b3788cfe2f80fa79237cdcd761c63fbd986c34130cc48ad23fd81b490d4600e17664c62b1510e27e9bfe150d25cf22b090f3870d82e5)
(br 105
(pk 3 4 0x19927978528b92bf)
(br 95
(pk 8 24 0x1a7cb30301b3dafe9e053fcd61fd8189e27cf3303d0c8021f6e7bee609313575ce53deceaa40078e074dc8d5c25e4d21263d701cc4694944f39e7bc7fcf7d8e7bfc864be7b90f942a09788874d0cd04451602a77dab849abb130da30095809265ecc0472d16cd50fda4ae00dee9e821e1bece47db7b031fd044cb9e2052ac0566358918bc8c60384a4c57d3ae1169f5fcf648f71b3fd8e72952fa7456b383c0e43f2291cfa0a9d5c045fb902adc1b3d189e3ff0af956ab1353a74be1aa295b93c0afe51f5c81c624996e4f63132ed71259a225f3cb5c935ba9c2ebfefe51f123d68f)
(pk 9 25 0x1b79e8c6d2c7572fdee24f21d04e993f312e4f29f9ae04ae01124d8f804d7123dade05bfdd8e8b2697ce795662789e7fe3c4f2a200c59e4e94be23e4585d17eb90e41494651f0251d3d26bab9ae0a3100224af245e056b87e3656f4ab5ce21e2f9a6243f1aa577fc6257f7f927032ffaba53fe9207e4d7279563c51979a503c08d96ea2c39e80369668058c59d1a4c20c9c3924ff10e9738bd88cde2b8a925e78d88507afcaaa7921d5b1fed60a9fe0c804e2e0a796679e73e02098c9ad672f82deaf87187575ca2c271c38bff33ff288b65f012ba1709708fa623f257e3d33e178ba027f91f708fa65fd70ff2f2b86cd6bf1ffff951048fab95cd8eff8554e5f45c94ddfc8ac3a51138c5e7dc598f43f630dafc1b67cd79524c6febf4ab3e3e3fffe7fd0eade6be9934e7866455857e9305a6ff9353c0147cd6a77f2f6b326b5ce7a32f2b788e0e3365))))))
(br 117
(br 151
(pk 8 26 0x185efeebc395551d2a6b0259ede5f839b4887702c77d89c1f0a779de0332d9762c7b0cfbfef4aa9903b354968b115d8da5633cf60337c9327bd1e789cf258d9b5031e4cb1201fb5f7c593c4b6d6a4099f0935d5cfb2b3bebd9746a9c156d6c381ce28dc933b80cd1e0d2212d7b346daf611135a882b8125a8f61d4e212787fe682bbd93cd6348b2285465ae498b79454753b18ff0128888ae4b15a9ca207ef3c40fc0e5d33e0ffae99663093d06ffc574581e9e3d51d0a15f6623ffa320f77ab93dfe3fd2e77bc8f6cfb5c564aa2db424cf8eefb2b35810f62b81c3b5cb34f4b29cf66b51f72bca39ad3f7fcdf6d1cf9e6fa772d5c07e4e7adc02f179e25c5c4b43956b54d738dc4d53d1ec5d0055db5d751b92c697e9e77ebd9)
(br 165
(pk 8 23 0x3bcff27f96dcc967b5c86956dcfa2b6a193421986fb1fe44cd007148bbd805562b8d0ee524bedde2946e658be78049396fc5ff79cf2ac9e795cb2b690ba5d93ddb42e9e496a759d64f61a4d4a8a518fbc0c7b668896c0c926c2a723513971913496102b96264f6d334ff7b5f944e5c462879373bc1e8b2438cdd9a49c4d2a9f96ea76dfb19a075124b58d6791d3ed950cfb928c7893c9728e12370ae479136261e43eba9f9ac54924ee50e8a47fc51383c689ee7efc669eccf3c42ac703a37057733bd8eda448c8a3a7959c55a8f9f661733fc6545bf6e7cf23c87424e3b5ec92c65ff9e0d66852864cbb9bcb00fb802ff3da2b3c9367009feca1ada0df3d4e8bf645d67018616fb22337fdaa24f2b)
(pk 9 32 0xda2c32fff4914924ee22b71587b5cc934ec5c8ddb5a3c32c957638155726bbe498ae151924f5e69b52c9e01c0ccf0fc027159c032fd37bc19ab935f2d719e1b1170f5edfe1b613df2249ffc9d49626265c032d8240702f7a519fe68f666494f51c3f01f174b08eb896577900ed1fe4f6560607bd9e5b4842b2b976f903fbfdc1fe440e8daf2a6e71401b1995ae6265c52da4ed9bcf258841e4d2331b32b71143bec7aa3aa930322d0fb54e31a6881bc4c0c365627ab89645d5de4018936bcf65b90060e10307c90e8aed6fb4e8494b80d472197ddf889e3ee3cf59e49f647a992bb732483c89e3de7782af44c369bc923638ad2aa7358563fbbc520f5bdfa74f167ca38076e77e5f9c9183cd66664726967f69b80d6f5bdec921feb9dc3f9b4f8e50eb1c242e7aedcd373595cccbc9afde15fd9865479ff80c5dce80377328fe8b03292ffa14cb4eb0314a32dc8c51276a8e3cfbb4a4eb1b264b3ddddae04689a0117ec0d0307806577b8c605ec7f46e4d1a2df640f01ded4412071dd255c36516bc3)))
(br 105
(br 116
(pk 8 28 0xc3b680bd52d8c58f254baa642ab76bb529bb085db3cdadfc032a339d46e5999e33f75c81431d724fec492b3896dae6783557d2fb5c5cfec0aeba8df4c2b35d126d63acbb4a121b8d36071f24d72056b93213bca8e7d8c6170ef244eb53275c7f610aa97427a64a279073ec49a28075ca2b2c2a39ae44c0ddd3bef8339db717d3a92cf88f99fefb4d64cfade99276977320ee042bb42b3ba1718a5ddcb1bcbe47fdc0a7975d5ca371973322746e5f5dcd69e129263e47d3ca2ca43aca17093c85518498bef8397263e47fec8b770a91b912375f0cb86f9def)
(pk 8 22 0x6b8d7923b9f65f9335ce8933b948501877ffd2e807ffa4a3ed74d007e726678a4e28a5b016b9f3fc2ab761269af4cee5a37019ff8bd3cff9ff2b69a749ed7bf0ada6a5d0327908ffcc25ea21fec87913a9c8d1492b62315a3e970eb0807ec2ff9fda29277bc7dced32494f26efbb73fcbea97fc6e8d1be1d3ab38251ba1922fee2ce2fe69ee9e1362f723df3cc5cc673cc3a78297215a6aac62778d8ae8bbbe23954bbd661b8f93a2b1d0f47e1fbc8763a99614dd2a46559de3668f0e8c52262685e225b8ba281ca450335f4535bce39196f1f11e125d446b0e8be511fcc70263bc9185139201b922ed600e1c7f8fa693cbf2dc0b1d1f15c048d1f2a9d317e1c46bf6111055c94d9af))
(br 101
(br 116
(pk 7 22 0xf4dfbde4efb2638aa2c7b45e64a26395b2606f6ffc923195b32c2417b118a42eae7d19875f20d32237722903fb1934549beedc3d885e51439645d56b1bfae0920602d2bddff3cd7baeca3c7c1f8082befa60db4c142fd79d04836819cf6bae440d768fbbd5e418a457735a781bfb6656667d858e45ffc8c4e51ec9cf47cd75f95)
(br 95
(pk 9 34 0x249ee8fa8e7fcc5fe572a942e240a3fc0480cee4366af2f9a3c0af22cdfe5ddf42edec74066b4dc3a5b5798cbb028c51f39e4672f6e7f0ff4c8ffca90f6be6b532354da96d71764b5f5930cb9259130f654a996b9ad6e770d565d5aa9e10e7f10e96818ee598c3ac77bbda991edacd1ed72796c354968644dcb17769e51f2b83cee6b1fc6b12d72796c5cc35443e382474e7afa032062069aab540b147913d2ebf8be08e116b325ab9f1580d5fc355eef6b7335aeb54bf05c4382ec539e0d5772c0a82eaff17347811e74636b91642f66ff41749866bfdef1b89e43b69d75a54995e5651f5c01ab8031ed2f6f15d67ee360ba26031734995d4c93cf6f72f811d173c90e82e9d820938ba1c0a5d89712ab9f21cf2135e45cfbda8e2597335e370280cd29e4191e50303550e0645cc0a799d103f72170e792a14ef97d841e8751d1f2ed14628ddae057f87fa555da5f646d6269664d3ca4cf69b967fdb91065ca65349e01d91fe45d03b9)
(pk 9 28 0x45598bb096689cf245920959b37326221e11451391bed4c9783f97e2535de0f111370f7919a0f4dd24d69aaf62ecb3911fda6467135ce8354f2b55cb884562deb2e11deef3c5e6fb4d72fb35b264f8261c65cdc8296a236c7b2524878ff5b4a9c42a64efd04a2be00cd4a2a0a556c8224da2e8f24e3da1d653f1e4032b7db1320bdba7409a50890ba320bc8934a5b73cdb11ccb2ec35803c99d1301f93dafc0180e94cb2ec36ae24c5701ca85101d1c2691011f925ff6f8230443bdae481823abf98728abfa2c1236da055ca8e659763f9ff5cf8b60161c06f7cbc49976a390300bfc979d0515b7b37c40e74bfa60973fdec451926a65ef8d64999a22921fcefb9372c9aae7c93b70f2ae269e5f65f12052ec49d1c11adf6e51ea260170e08e15c6e43f2b926e0975ef9edd42e5cbb1097d4c874cd1c3212e44b7b847144c5ec980a1c5101afe075ecbb0d90e6b79eb550487e54ce989724d89a8e8dde7fb89335a8edae11c57091aad39d1f76a87bc4dac438323dad88d44da4421c70190d425b230e944d646eef8ade4512b9ff70207dbbfebc0ba445bce7bcd32cc6574473357201bbcc3edf662ed7)))
(br 85
(br 163
(pk 8 21 0xef8291ccd7fc27bfbd032dbfe38892cf6f0ba4d7b1896ac7c19b8c51ecbb573b632e45af0f623fbc69a67baffb68f99e071783716f0ba4d6de1ad7237f9ee7bbd8f63f3b6cd35c6a3e76d7676ebc8f96f03723c439ec6cf70dab84380d5e2de5b0d2061978a01d030d772cbb57dce92370f425039b00f5fc5e2b2695c32e82dcf8ffaf76c5761d1f0d92e2a6d8c1a2efdc7f57a6d1f6bd91fe2ec5d8a5d53b67b148733c76d76f69b0d0ae6ffb508e593723c9227bc8191ac8d5)
(br 112
(pk 5 16 0x18715fb90537ae512b90fefabb4acc03215efdd721b347811ecaf6493268c51f0d)
(br 118
(pk 8 20 0xee5c5c8ccb0d2d95e40da667a4dae098c9226eba1755d2ebc4b9b849441a933fcefa5d1e7f7e4c7265a470e9180c23c89aa90f2c8d46e7c8e20ed77be0301e3221c0608a2ff1340e8be98935fae7a4213b97179d0e4274dc061e1d1ca159928bda9c7b823dc5c67c6e164072726d7324c8ccefb81fc132d3700d242493594df5447d6487f2c9a23595119b1ba749b1f86bddaed647c01ad81dcf)
(pk 9 33 0x3dfd7319b57824ac0e570fd171ec876bb4d1b9263969b4111956f35bf907e49b4cd1effeda0ce81e7f9e87befae4606ff46e074da0981fbe0326c074db355a678e0640df64d8cb9ef1b927f92373daecff24cf2ca35ecfef13a1f8ae6ddb627d745d8629b0967ffc153dc7b874dd8444722a7cacdae6498e58490ed328bb67f88fef03e9c7fc580ac67bd2b3a33282e2f3d848e433c735e4f79cf07ff7e1eccaf8a512b0c7fe97087ef004570e77bb6f7d9130baeaaedb7887b379a55bae84919de0e96297447a5c142b31feae3fc1cd38dd1676d26d70915d2dfcae5ef825e31f1190e7ba2959870216f8b944d741515947cd3df498c3fb9568fabc1e51a776cedc5847ae8495c6c34d9eed9a3d4712697c3851a38cde588436c0d1728e83db497d95c51ebc92157f27b0ec146e1b10b036790e68f5c80c438904eba68ae678d321cbc72ca201ed9a3ce7a3e47d9e39f5fc8f9eb5dfe00eb9c13b668f4d5c8ff01d34d79282788544bd73e19733c04067bfbfa476c44f63d1083ccf439de56788555fde7a492c68232cf6be1c9a85fca975d74f151c03552d2d73f72586d9))))
(br 111
(pk 8 26 0x30e2eebc17609ac1f9e8a46b41ea9e7ca80d55dbab871e85d75ded8edf789d2bef9f29b67987511e21e7969e94579e3deaf818df635c956461a22a5d695b8446f1a501c109b3c406cf51c97ee464e7f9e3e45d3ecd63792ebf2588a8f1f31847489aa0faf5c9db35cdcb803ed9a70487ef3611ca411eda1f92bcc3fbe0655831d28d0883c2edb8ab06f6da4d6379e9de2292c24637becef90fc868e4ab5c98caed2bb3b6554dda7aaf62551f9b31bb61a559192da4475ced9e26b832ea38de22bf2337c8fcae1530f5eb92ff498cafb70ba76e4720b2cd7952a9463d4d)
(br 99
(br 193
(pk 8 23 0x1871526f691f2fa0379146bc289f6cff1bc34922285234e875f6390f0949b9cbec265f4d16d263f23fdb5067e25d8c5b39757a8c5c0aa5dd8470d42a65cf3c55dbd426d06547054b7bcd7bebb0ef86a2ef28f8753f57a54bb7de38551752a6b6fe42396d04346f079191ffa53cb1d871543a14c607132e1976928bb61a07a5cc3a59e6f9e695e436fcd789ae78180c820735cfc79a2a1cc2aeca3bcb2abb6396e683efb3c7919f255ec28ba2c977d8e4d789857157dbb65142e47c0612d22def3c3f3fcf149359e8ff22fb60f5792e15bf)
(pk 9 32 0x3fc6f45a6e92151cb08b6d682e7be678de5b770cb9db223cf5b17a304cbd7bb74ba2d8d3ff046b2eece0ba8201a974475c1e13607c3a173970aa2d852e03bc83dc9a1da675d24c1d70557664c1e575f85472e11cb71779645b6b0ca95fc681effc0c237dcf85d2f417af13617703137819df4a8b8690fe785e45be0a26217b68648b4c21dae0391d2abfa370391c91790bff65488fcf9e61da5dcf8cc25378c76fca94725d5219701f030882e97b033889d7e1d6d4ad7825639b208de95fb2fd5fdb12e34552ffb6571ca6c357608879c5fe76c96544c5bc0391d29030b7bfcbf42bbb6f5d176f1ae7c0cb85d697aebb7a6cf1fe2d5f3ece87e44331720807c92bbffd74f118efb4a8748df2fff9e1a15f6d9e5fc64920fda7a0afb63d4da542a289a2cf207696b9d760ace78a2fef8aaff92576af248f59ec74a9175745e4ceda08e22eb5ce8cf3970be2cfb9b6f81eb6c28551))
(br 106
(pk 8 27 0xff95e57abbbc0eff22fa5411ff2a8a62e444db7bb6f27ff69b7aa35cffebb6b9ae57cfddb3c68e464af791279ac604cb97c5d3720ee7cd66de3dd9d2a78d795ee217dc917570a4bb2dc585bda3c8ba8905ddae38ab9f1e76f2775d728f8797b4e83e48380e794d2a93d8f44e997fa148b9d6948b04d764df6f57f6f4c1c240779178e89828511cbb1d1e952488f9a2ee8e2688fa6bcd7baa038fc4d45f689a82870f3a6af5fa1504bb1787e43f6ced89a3907afa47dacee21f52f34ba6d15fdb3bbaebcfbe1ece439921b63954c65055c125176c1e43973b5f24976c4daf5f4ee6d42eb92ec975f6974bed1c0f7c8cb8db5cfb7c4dd701879e5d83c06d732de2ef6da7fe75ae7f98c69db135ff3184869f23ddba489bb487d2835b5e789973c45e8b9db1fce883a56f91f23e6f5fbb6ff3d)
(br 112
(pk 6 18 0x1adcab3d598c55ef340aeb9a7e55e96b96dfb43d42e1b28b7c61fb69a696bf803073fc5bce7b5d47)
(br 100
(pk 9 23 0x13a9b1047e91c825d23132e0fffe7a79e2766c77827a26a8865daef93cf570f4968bdb0c7b723acbb030fd369d49144cd6d768f17678bb71f1769fee6235b11917db495527eed8e7c1b86d2565c561fa6fcd24bb668f0ad79170fcd748d992bacba6d81a29d5ffbc85b3d127fdae66b21935cc5d754c9bab172d8a4ed88791c1c87aed5cf8bb03f20cb8fcb6af03dae6176744dee7f4a45de41c87ffdecbe83ddc0f0f7b667bfc417edb328a2f3aaf106e17c9373ecf22eaa76d3aee41853b6ae06ef31f092cf9d2dbaa4477feb88bcca882bedbaabf2f44dff2d954be47a9a45c4e98438fddb6b84abdf67fcadde923449413b8a3ff3c954ae46fdb2fc891bf5f8192d4ba1aaf3c8c7928b5c728b4a955f6cc9e7b27db12f08550a4957c5ceda2f553412132fff1a1343f4df9e573ca4769a28d3cca48e49a121e4dd440ff32212e83ff3df207aecf3cf3ce7ebc3d3df38998bdd533ccfb7f06d79e447b6698e4244b928aaaf603)
(pk 9 26 0x187132e7728c179eb72ec36b94b95f4734de2118b2dc4ee986d99359a3d5e7895f6c8b88bbcfae7da5c3811cf15ca690a82e78f93b7175715f473e703172578b91b80cd357375427ed9db557905f870f7874dc9a6f8ab1fd321cf105087b4b90e9615f6c2680df21ee49769bbb6a3abd5c1c15fb787134e7c2a4ec92064b8aeb6791dbc39be7b39eafe40cf2965d8f661d341d8182a36699a69776cf278873f6f5e00cf930fa6552b9cf072c7c3bc4d29982a960ad7d1d9e110ae879448ba1c2f235e3781cbb7f801f6c5d9bfa6925bd70960339e7fb5cc680301e6fe1d6e45f5cdaef7c0ae9cebe51b866f3363c8d280d7e558b9e2678790181ce7a8e2fd75b95eff4e8e8990e2476d9e1b30e0eb9459a3d17494d868c3a59dca22f19a4865c2b9b12d761a7f8bbed82a4b554b8c3eb9db8a3bb6c0f0e0995d7e45e332a95ccd1e4b39e0ac2a92fbc3be435363f3d))))))))))))
(br 91
(br 140
(pk 8 18 0x7c8bb4a3e55374e9dd6e4b490d7a902679de299f59d3aca4535a141e3bb7e4adcf8a4ee7fcc16e4b5285f2d6e273df1de7a0cb9f1e7818f595bb6ea4add3a8ab28c23da2cca8a5ad256635ab93f8683039f3872ce8af726f0c247a01bce1ac0fa8452a3ce2a5674f36b59cefd526e28fb2a779cda34397929f758e112e6607a93de0c24d2f579f6c2ce4524b6b335f7a1b28d6bf469525)
(br 155
(pk 8 24 0x86f32d8688a32559be7f8ac873c95db4c22da2a19fe365ffd918f4ef2411f8a2a4cfb37d16f8bce8a67e746dfd43a2a33e333b95df7370ac3a49469ddd17f243347060dbf633196251b92f30a99f6e9b51ad9f68a25538268b33edd4dfdf0eadc933a7721e6c7c42b844e9d951de2e7e65700c979e830d53bdfe273bc66274e99e1d4ffe23ba6ecf9f69fa0c9a57f3427dbef2432ac3e3bc957e0fee92c8dac116780d9)
(br 160
(pk 7 22 0x2dd8f2a63985afcccf8e57e12c906a6d2ac28af3ccf5ffc4335f8e9b493951846d73f0b6366e218fd373ca6dde0d4b5979b1fa9de576e8d705ccd25bce2b6650a0f30e45068aa73fd2674b3860265934b323d506b2caf34d956cc95d8e5b35b6ace77c9ea93a679e64b8a835922ee9173711b58a467f969b21c94f)
(pk 9 25 0xea9e68c0cbeccb45823f15b308ae5491c5647d4574b0ac87e6751a159ff168c845d54d1dca644d23e6b60074d863976e6d92d1976db708fe8bf886d669fbdcc6ef1162f6bcb75465db4fbf13bd53b837b69bb09e6ea95d3725a6ace1b62999869fa337e2b4dc96394dbb69e2a4434aa689ce20f258a4df4eb6b3e14fe7da0fbbd36f12fc8a9eb3bb65b7d9f19bee8f8f536bbbc93619f1457f1013cb4327c4f24b9be44f2fcf99f12a0bafa4645eabdceaf559e485bc06c99ebf8ca541933ef2dbaed91914acf2b65724a2bb9246aa0b88b0db536f88cd25669c4a61453bacdb937375f53ab3917aacd0ce08f6c9fb376ac98c9aca01953b679b30393a75d1281d3752e9dd940488d1f10305c1a956d3bc513e02b316f9b0fe22028c024d156342436a3acccf89a0e45fc411f346149668cab57156f1156f29fc36b00e02430d7f6c67c99a6e358716f15a327893e0d1231f9dee0fc3e35a315e7e37de46bf35365cd983))))
(br 155
(pk 7 29 0x16f144ec51a4582e07c5c670ef3a7986dd9e77f914b98892ad533d23b7f25c1332da972e950e89c42c98a56eaf6107d9c5bc34d375f765e611f7cebad607d6ccd08b4fd5fdade7934bb1afbd4cbfc7702f7d9336d1ba15641fee83)
(br 151
(pk 8 34 0x15e7d8bf29d0f6e9b9dccd1ac69b359169f3c44f3c7fe550f74e7f808ac552be9c43e067f95f871affe0201bf669479beb37c56753a54a209b7319a2dff108e4aacc92ec995fb917dd96645a1c56c99167ab910bb94fe7089ec68728b4fda59b6955ba1aa438064b0e57eaf13aed36f385634da04570f890d615c56f602afbfda6d66957bc1ff1b571a5fa7cd62dec397f5e2b19c8b288895f69ff6d77abdfe6d0f9ee05e72af989e8b41c28ee6b6ecab599ecdf4183de73de74afb91984bba4f428d67f11235bbfeccbaaf263bed5bd6eb3a1516956d2aae40452c9b75e76ed4e4fea1449f2bfd955fc9adff07c8b9e9bbef7553f0d3b972f23b811e7ce59dbbea5fabd3c9bc1d9)
(br 111
(pk 7 18 0xc6a235ed2bc6fb74543b95be35de464d6b63924f4f3df8ef2fc6f5fb329e7fe1364befaa7fe7ef63aabf56f652ac347aaa051b8d69b7fde7a9959ccf64d7e1a4f755df76b3bcd5bdf63d3c4ab27cc677ed0d46e77652b9ac89d583)
(br 157
(pk 0 0 0x0)
(br 99
(pk 9 37 0x7121a0fb754ca0bb97d28f48c364326f92a1ee6e174ce1a2aafef7cbb067928184df4a156121957b76c7e5d4240d345bc9b86bed5ff73274ac0eb7333bbdac2be26aa49b941b53b0c189395952a6505ccf2a86a1b75ef92edb6a8b3da6326ad9b4081d578323df56d23791ffae61bb6b032ff36d0a7119adf4dcaa0f2d86a6defa994ebb845c1bfd5eda7b6e96cf21a8dcdb42a2fe78f6af2a9e6ce37c26e1ef3318a90e573c55fde79372069a3d7b1346cf31be1d7b2d8397679e344da6440c0cc17127acd8ffcab38364fc186b79aff91b32f66da15b506f21aefc36f7d6725cf2dd36d0b0ee41b0e8e524cf3c8695d371ac2a2313b75b6470566eaf15fc54741bb3a141ba73fef2f63fc0edadd9f8ff861fe1f771fe4de0f5cc490aa6c6d8185d32a0657d9d9520acdcf2dd32ffd1b881a1bdf4323d03f73e9fb69ffa64ef1703d5ea64cf41737d373ba6cf21e50ca0be4cb787b8b3c47a9bb752443b7cdb15a14ae2de792febccadaff3bf9e5fa48acee7979fd53cda0576742f9a5545afc2adcfa8ff6336bb9deb6ca359dd0af28dc42387911e54e6d98fff2db695e6dbfe7937dec8b755542a3751)
(pk 8 29 0x794d863b99310f95722942993794dca67ce8b0cf3a0682e0f57f3e2af79c867cf4f0190d81d370a8ad99634eabc21e2e3affa9d6e1372bcfe679e28f48ba0618fcfae6269b6b3bce40c8707d0be79e6253dec87de0528a874ddde6ba4f8accab3e941e3d12d378b83569cf3bc48188ddd3cf3a6a1544ccdda2bd3c4f8a13e287bcf29ccfd4219c99bedd07abfabde78dc4326f553ace3390e55a370d52d9ade60f3cded9e57f0cfd2a2e5b77022fddc88520729f7e8dd81a4a6e6fbeee4cf0183)))))))))))))
(br 162
(br 117
(br 151
(br 125
(pk 8 36 0x37fae7c1bcde3277c52f47afdbb26fcbb8d472359d2a8b04c4e29d9e6bbfdd55883c2f7b19f672fcef93e8b2582f7661c3774e3dcd5e05808a41e8bb8d5bdaf37350d56ad4b763d38fc445f194f372947a714bb2605947f594ea2598e23ce4fc60fbf578a53cdd4dd5e68a8ad5472789d6c52b8f0ed0381a9eea80b7605bcfaeb2712947a38c2fec4f5b3ef0813d4b184f8d68c1906d49444e36ebac4d48757f35d3c27c25f838904e3b4c3e76afdd63d59c6b9eddd57f04ef6e34f00c0b71288074c3d5b29ebd840ec709ef0bfef058cf5ec9a1481a6e61d44515d92ec200d78921c77d7839d5b26d4625c6b5d1612d870785b4c24870fcbb5936d3d8ffa611affc38e9f6baa6379)
(br 120
(pk 7 29 0x2722a5288ac8cff08c5ed03bcd6612b3b7678b4c51c21d1a84d93f1be20dd870b0ad6c0bc71d845d5eeb2f21ef540b3c956951e89764f17191a2ca3d81b5207698353d8eeafe9160587cd4f9c5acb45bb1eaa96de710ebf4f2da3c9cb614283542bac7afd3c472c3addd7fe3a731d4e45873be3c41c25935791bb85ff1bcdd616c706e072daddd51183)
(br 115
(pk 9 32 0x902c4e38cde3736949dc774587e1d5789cf12c9e20b4641379a4452db0880966eedd8549b607639766daf5584b1cb1136e2de699f04dc612276fedf158522700c3f17b0369b5267df172e1d6edd5718471df70a5b8ee59a21647adcba6edd84baae3791dd18532e4fd6122972e1d6ec8cab57a6ef637ca57daa904c25b5f69671465163b58a11c030fd65c5e45973606d4b4dc605cdc8d8e2b0f0356701224583d6ef3eb3fb631b6ef1103fa727c225cdb04c56853be2d4e71598471c0b077198d37612351089ae025171b4c3a8cb0be22ee8e39f75566712315ed951b62ccf4f64c2bc66b209d1f936dbb2b9b1c2cc6294a8133dc59761036d97a14b2cba47e403c07deb119cbb4a8be508f682e294a80ec784ef3b18c0bec2736c2907a9d1938bedeea38584e3f5c3251e95178b98ceb336c581c89aeda07187b3dfd53455e6d98ecb9b44e2409272bbf)
(pk 9 26 0x18ccf4f00c2c0b354abecefd75aa1efb9f6440751eb5023f3161af60195bce216dbcb7b32c91e32a15325cb37c45874a9c40b459c49c3a29a70f72acbadbc52e332ea5c6415d4f4b64dbb0114a570845f1950d99a81302e2c45d6b35883fec3d938d5f7bbb445b18a52ad7757dc289f0637c8ddba40dee710785916b34f3fd6223e65b255641fd5027b33561ddef341ac476f7719585605d989369188b1c1f38dbaeb38b768b88dc6a0cc366023c62e13f614910b3754c9b633288a4e29545dbb7594af23cad835ba9e0178edd9b88f610e94fd605fdb7646ee718454a772e7edbfaaceb147f73693910eb8ca7afe53eecf380e991ba32ac9e2377b2592cfd9b459ed13ee225b3ae39661f1d9e506f395719068f7f6d9bf2cd7db1069dc96dfdcbafcbfe32baf))))
(br 143
(br 121
(pk 6 22 0xdefa71ecea183eb958a2c874a90d3564a2464fb2927aaf3698930ffe3e50de412f3458264ac9d6c6ef77)
(br 115
(pk 8 25 0x13a610cf4ebf7b12eb72261db6550c2314e231979de1ec7126cfd508fd859fbe190c2c1e4b5bbfe5f81977b928a86c9927ecb3e3adc49efacdf7b98962d6330f644ae44c27614a9b629ddb1d1455366dc07dba685fa21a44227b1ecbd1433c324dc85bf44875fc2233cf754d909616369ebd86bd276d9d935bb1dd6a3afc0e7d8ea14b65db4d15a2caea98c8732a6a2ec4fb6ecaeafac2cbab396d0a8b53a88f2bf53824b5150d872fc06d304ffd16b2d142a3)
(pk 9 25 0xaf3ecfbdd1153865cdf429e7dd7e132ec66df3067af59d8fbb29f4a5af9d94ef1695ecf956854d1455f14a71a5aa6d9406c878c321c25197993e8a4d32bcac8b475d7a2c4ef890fce4307c924f9633d165a79ded95642c924538d26bc5a16b2340b74b0d6c5327b06d1ebc7a6f9dcb717229e663af7b99f38b29fe4505adf0f7b3cb4ea4d3257c31ecd3f3a299f0384a32af2fbf27491ebc877e2f59758b51a796757813ed4f1496efd148cc6c76ebeca2771348f9e1171f96b8d3b360f8169e45d7ed39205a5ed26c4be2f30b47a049bd124e513c26e9f696b4406c915e40e4d07b4e92d31798c44937eafe27a69e6f30c2d68a4b28893f63d529ddef30b0384b6f452d7ce1a5d80ad557f7b13e9a02c3d6a9be2f38b2794a7495aa293883f72dd026928b57f1146ef759c8d935fb7776b10b56c0b86b73baa94e5a9266c29af3c496f34559a79346d4f5b36a7c340789c4beb4ec924c59e20fa280b26b72d93f670e944af4dbb8f195236e81d8e23ff)))
(br 163
(br 173
(pk 8 21 0x6c506858bd06f39fa478dfca59abfdc7786228d43d703a631aa67cc058d436bbcb11efd37efa328d7e9e80e6061ea77b1ec4f165f457d9b68ebfef3edfcf28b138968b532dd9c5e7d355182a6d3d75dcc7b657e9b68af3893af0f7df3cc6445cf43dd787b5cc38abaa8a51c0e0fb4de6a32f3b5c2a7fb7359babd66c43855ff0bff4cab38a71b8b09663579d06ffbcefceb193f62c779bb71dcf600e283f4915178f68722d269c0bf342321f59bfc4c9562721c0fff3686d1c7fe2c2a9f2482dae8a9621c1d77a485817368b27ca74bf316742badf17bbcf85a3b5)
(br 174
(pk 7 22 0x75b8c133fe7af38cdae2733e77febe27ed89d68b2d7548bca0d45e4ccaeb3f4a6c9c6b12c94b89fae3af0a84eb1bf26c1682eeaf3e67de5bf4f61eefc547beb3895febc83b5421ded4ed738d88e3b317f9d163ad5eb57fbb9c659c192cf65a64c4edd8bd05d6ad75f564130aa2cd43cdfd7e29dd)
(pk 9 31 0xb179cf8878e323864b079ae45d8bce4b23da09817e60d632cdee2853ed4307d636aadeff1fe45b371db8b7f89b67784c544556f47943ce351b8cffc9962ca0f8548d170592e059e49712c56ccff6eebc5e56fb26a05bf756aafed7b336dcbafa1f9c6ff04cf90aac8cce2ddfbbaa3d7ebacda4558a1ed1df882aae95e964507f9c0e7984cdb26b04ba0a9f14199f758265a07ad9985bd5077281fe592e2bc1e8375b75fff8db80f1d58bbd4cb2a4db1392dff03c16ef2d7974e29fdf763e3156286710381f6e5bd3bcbfd08f09dbeb17b3bd66ca3966de1005f98e89fe2ff98cf64b04ccfbcb853aa03d9e7b610b206a646a8316d914cf509433e314873d978fd0b03a6ba5d86aa9133f12a15c32ccbbcf972f6bcdff46178cdeeff9668c3a91c852dc27e585428dc5ba6559d889604d6397ccf2d94e581fdb88f48e49b743a87de756db8e2efc027161b81ca8472d932d934f28561daeb7596e9df7e92e75a2d892c6d96d93389345cc976e6b717bdd646ab1e36ec8b58a287917082f8bf2c8bf3e2db3e71875fada79591ab0eeb25d1675a2c26af07a377)))
(br 123
(br 171
(pk 7 26 0xfdb37899a077b9fa1b0d6edd35cd487e7dd51dba8876318e8e09652b21f19ba8c1a1f10e296c3f9b27c87e6026e5c761d36c66e38af3f193f4428cef77ea8f0fa8edd54d3cd259f16c8c9da28523b9249355f5bb5e450d5fa87256e493b26a8e43918ac9be524c59b43e4f815c9235bf355)
(pk 9 31 0x12e3960658981dbf91a8e6e73779c241f4533d6e4f90ef3651bbb4cb0faa7552a47c66fa2cd4527131333d8e47149a6ef5914886b6e6dca3d4dcb76efd9b5f627c6a2703adfaa67c74b3f990fae5b96c8b947a1d1506a1d9514a6e8b4931a2bfc224931f54aa2964cacb73df6e6ade432123d19c571bef0845dd3fde73569b2bcc1f26855245645b71170912b7a3bf2cefb62667bac9a3d0927c1f14a2c0ddaf31ec5657967163b762279a35bafc56c2f66d437bfe9471abccecfb6ea2a9c567edb9fe66b2855249f249343e5ccdafa1df99bbbbaf24935f6128ca6e292fc77a95edd0eb0a481deb142212b926bdd14338887ea3811765bd8ffa33e6e75f38f16e9d9b5fa3bfb1377eabcf703a283e01f325d1727d5e3f223b5aad9243a8a715f4b6a73abf4b3928a7b22319d8b56aff24c187609fdca9b05ac663f9887553c41a2178d371ff175c16c5024967de6b72cc5415cbb4d745d4e244fa2c6e05b17daf70d27ebcca760af5350f))
(br 171
(pk 9 27 0x20b0d374c7466a3b36f7826ea90e3d0ceb2b70fdb988e9c297da7516470a7be24eb02fcb0fca222461e299c736d37497199f39f2481e243f6893567cd2ac00677acb7ef8c3c677d38781f8e53d91c7737d8ab86475e1cfdf7f40f779be09ea8b2aceb85071193711da3d21c76eb7549aef4f81b5e86c67fc57f505090e9f69a6e71ee98dd504e6c4622c70d435d1269574e0998dde1f5913de6696fcb61da9493ab3e77e99d7354b21292d48996999f065eedd2ac9f656d45d7d3183e9bd71b9d78e3efc51beaf5510fe602604d19a86b249706b378e1f3d46bbca3f5817e5bed141f3520655a8e1fb5ccd745bda569976f70d3cb4d1e90f0c4ef966675159ff4d1990ebedb947d701de6a39666cab25b5fcf80ff514a4afa0f67c53a1b776ad80bf3454644716e37d90e92b2aa0ae19549b0b6b99bd5b5)
(pk 7 26 0x5a59a311f19a88dbe8a7ca6e1a87d5bce292499d1eed35dd571acd953749f379d06864d274d75392c32e0b75e8e51d370b3dbced106f57b937b26a45923ce2dea3a4a2935370b0d2dc30b725374a9e82d354522f50a9edd6b763b768f742aeeafd2a26a3168a74ab8f756f366bceabf90ff616ac8f5eeff83e43b1c9a457d92eadeea9ee5a16c2a36a12af11))))))
(br 166
(br 174
(br 143
(pk 8 31 0xd28517c55992c2466ef2c45b8be667c35277b86a5a6fff12c5ece5c3d0427221dfd9e68bca4572f362e4f76af316f18452e02c76ade7b7b9a962bf7e5fb972d8b5f60f41116892d667b7bb6e1cf3433ba086885a53ce325ebc4ba9c5a7b413b92d66d222f73eb6f7b149b43e82af7b99ac4ccf1a84f0cbf417b8d4870568916a733f1f38d34044f73c0fb8de238e9d1f4b21afc69a68603de3cefd2e5f9d89eaf79e02d2ac4b45f09e0eb825f6939b6d705954897e7d3979b3d1fa6c8b3d789e1e8b7d8436227af96c2f3ff4443d96b8ecaf8602ebd0e28f6654ba181f62fb41455396c88e5f694e9f3658abc8cbda1bcf8f60e2ba970f75e9e41d701c6966db3657ea713fd)
(br 115
(pk 9 28 0xaf82e450ab9725dc6147d9c55f192eefb40a53a74ec221e7f8b76a5f1fe058ee0bac45e0cfb4bef8bec1e5b6a4db225797c247aef59c33983b3d43593b80c90626c4dfc89cb9794e97d73dcb672fb42b3612f4e335fa2dc6fb59cb6415f1e80a18bd368a4dbb9f40b5942768198213c307a281f62410707705677db8c1e7f9dc046962b65f04cda0f264584b833b5bfae1919955142aaf07afdc6f61f486423bc507ad42f5f327066fe44128607913b8fb2fa7653995ea7117b38df13da7e5050ad489979f13ffc8ca0cf62ec1ec4ef1b6266fab27c633032f2d9970396c14f18cdefacd794799f2aac44e71c193b0cffb881fe193d95e2f5f54e575c69d4b8a3c5b6dc1156145b07ae59075257ae49758a9ce38343e5c1ab114a0b82dd5677f1ddff6a5e7c0cb4bcb47d94e2829b41ac62d3c8c9f125c77e3575045509d48f1da3a3c42aa8fcd486e2283ae585522632b2edb0ca25aea58973db8e2cf8abffe464e3133603c1c041ba759971ee2d15042a853b8ccdb6d631ae9f107f3e72e3325cea6db2af4d8ed06cab18cb52d31541dff26713)
(pk 9 27 0xab5f98d36d7778f4528be3027b177a1f18a5369e3e9df6a41a321fa6d6a3577bdcb427f18af2d5a87b447ad2630b62ca71ccd4aa3ed987315dbf532d6744486be6de73c55832583e22b365433dc6844e672e0c8b75e77da917e7c72fd5dfb439f993f2c672f37f6010f53c5a6edeccd0cdc452865fa9cf621079a9df139c60faf11b22bc55b138a9cc7f64bafe096af33da6d3a0f2e6bca71cfdce31a2207d901f465978c9703f6a333beb54b96f3ed4c2ed2825fff9622a17936a66b8f65fd3a0a982a445386af0b65a0d294da2d1bbecd6c4f36d38abd0c3fc4c26e328bb14179e22024d3184e57fc31a9abcbb6b8a41a2d3dbcc5eaf5b779d82c5dabda222861bd47d8a2d4730e75e635884ffdcbbcb59a2c34c68789bcf8c0ca0972c574a69704cffd193e91f39f0c75e0e57f799f79f12cab2bada8bd49c63e797851e7a936d54e5d17f625dff453377)))
(br 194
(br 177
(pk 8 28 0xce1ff6c0b761cec5efb5c4bd396f7d2cbd96e1e428e6b626c5fd0e6b738f794c125327eca816bbbd15e7ca6a75f4f4a73ea6c0f1efd8ad968045b2d14bb6173b74d99adf1a2424f83eb77784224d7865b6d29e0d36632594c5b6676f032c5d496ff8faf759c384256f29dee4d91cefa17b63d1c7df1bef6dd83d8199a86831693e3533ca63e8590cd2e96d25bce3e93e3beafb20f92bae8a6d8bc63008fc01aaa47690b9ca817ae2682c5f14fd3e9ae37e282da92ddfc0192fde0900d0a2e7de69e2090bb302e6d4a05add877b954b6d742ac47d29e51cf1a4e60b6d3f7fe6fbcd173953be7fee8f0e5892580cfbe5bdf44b4a95425974fdff82c5f4e2a91f0bb315425b642c52c92f2c10dfff5ae2f53b350ca93ec392d5bccf254cc4abbf525a535f)
(pk 9 32 0xea3b1f4d1b531b5c9729a0ccfb2e88e188a5331a0d5eedd3adb761cedc399e80ca793686dd83d6e5382e3356f0a63de306335e35781e871988f978a719cec4b11cdbe27abf29c64258916bd4a718e65b299fff7651eab794a5527c58733a94cb752b976ec9e8cf60f5788514bc399ffca6ba96c816e2fd05e3b554d810a5db5c467da92f15566e8f2ca59b9a7fe9a314fd1c76ac92d069b07c9fff9179495235f525db71c44821239523eaa36e2873c8586425d9f711a25a24fdcb627e8b6df02cdccbcb7ea715f476b2551fad16fca9fbff39a2d7883206b705b2e897ca931febce82e678d5b45e6d25ccf528cf29c54a14ad3c1033ffa33e5effca92a427edf4d37cae8f82b72584923d3a4ba30ca478b326ef85a6a0f22d6dbf8cd0d7c8b0ec1e78d391736ff9a58312ee27ebd8158727ccf1a9fbae294fa66ba9d48ae28379c3dfed78166666a79ee2956f5e71399144f86059995d4170e72a1cf456e0fb529c679cd6ca772e5bcaaf80b4f539d))
(br 186
(pk 7 29 0xaaf3fe5ff6d3f454cfbc32fb59a15c629c1958a1f2e112d1e2f35dc7accb8a3e14e5d159a72edf39767c6bab9635d52adc1c03897675558b2bedcbefeb29426925a28ab8dff6d77c2ab7fd341a183eccb9e2f3e51e2abf562835b84d78aa5e9b4a10aacb8d7eff899465173f26a623b0e1ef0459aa18ad485f23ac99a59a97976537d6e6a4d5ff368aa238a5dfcff9171affe295)
(br 234
(pk 6 27 0x771aaceb131b2b1336e2bcdf7c63301e14cfb7f3888a09f2daff972caa1525c59574aa1525d2da9)
(br 214
(br 180
(br 254
(pk 8 19 0x428522ad97cf3b1592472ab8a9cefe317c3f0a130f197fdb6f3050b26f3efd48e16c506e396dfcf68534e9e3e2ba6da32eaffa170fdc6d748ae327bdd95e6834136dff7f225b4452ced47e550d718c61cb2d2d4e65f072ba579d41d062d58ace996428423f660e16ff80e1f42e0a3c7eafda0b5983fea83050a1758b5d940f1900f1f6bb2a1d55db379b697cf3951cb21472cb64f6d1fa475cb)
(br 54
(pk 0 0 0x0)
(br 140
(pk 5 14 0x77ea238bfde7fbcccd657fdb794a0e2bbfa264b96caffbcd11dde8536eccef8a95)
(br 200
(pk 8 28 0x7be1c1d06eab2d2cafd7fdb4db6de02be83e2e6b3166c6eacac3b49b6023a3db50bbfeb2ae84c973e5ab8cdf173452bad748ae3112f8e5afab27135d0b2de08d334f9dee0ec38992bd8dc661f456452f984ced58bffe6875af79c1d066bac38ece2b5688e7dee52b2b8de6b1597fdb46e5807529b4995b9fb15ff0a10ae9e3f2871f798058dc60e0ff6f7fd65b625d38e141105b447ba56af729595b587719061f7fd656319)
(pk 8 27 0x2d8a5f1ebe4a577afcbd1ed10904d52e30543e7f2c645020eca69e1cd39aa29c1ebe22c2b764bbcb3da0e996533558dffb30bfa51f5883e264c6b2ca88e07911e2d98860fc61203471d4fd758a2957c4f69c33d1f060ec3b2899597fe173760f669de1f8b3ef5bac82a3f21b8ac70e07fdea3c7c7e82c45e71f4761bde862d2957c2d2bab677a2c8e0ff49dfc6175ff31b6f096d87eb8cb5b56ecab11325880f5f142a669eebe013357565b7bfe1422d7bc133668fa4779b6b7f88e0aae5873ea530e3bdb65a39ad8ef5fd27b2bc1fcf9a656f1799f5799a0e7f258a5c3c85c4b8d9564222d4558abc16f3bab8d7e5b61cc3e1cffe1534ed61e327f20edfd5e7b0125ccd07c7d956457388e0b755f901d8dc685ce3123e9a4c612db6de821fbfef31cfb5d)))))
(pk 9 34 0x4ead41c697cbcd47eb7adc8bbfb45360f8a3ecc1de6b220f8fc9c5e7c839d1cc8a0feadab35e039db679faaf43ea2fdbacb9e0a90e2c33054e53a09bef3eca9d51eb2db1900767a949d76d6315bb332edf6509903f9f348aec507e320ff6916dc89195a95dff837046bcfd2d59089cc8cabe09b457e97c9cf07c8cc7c8fb1bcc229a466c80ebe1ce748222713dbf4b61a6195329d39f8193b6a3f01f1f899ff8c32b75ab0e78bcd087fd1cd6a86d16d132c398de6a3dffb35425a93a33cb62acf1ca99f19978c87e8f94747c99096d95e2f79817bf88f6d5503dd195588f92d43590797c42574abcb9e607453e4a3c1f31b680e1bea4da14788d6f457183ec3a3eda11dfde628f55597fc3f506b7aca2955ffd26a43edb19958501ff90a84c32eab75a9ff0e2e7b0cea46973d6c5cf80eaeb3508b6b75a97de7dbbdfc47b8e543b7d62b5d352116a41db6149ee5e471aeb4873e2e6529878cad5f3ee30906e4f33e91cccf303b7f5a83e57536d48a914db16b97ef007fd16ad529d4a22b56a65473e3eb286dfcaa157fc5758c15f327904d59425de97))
(br 54
(pk 8 26 0x2643c78d17364d87c958f9e68c88f7bdf97ffaa38d4aa147c45474b233bfbfe1f79afe4a843f7e8544cafdc6a3acd1f39f1ff542611c3bc7da93305bc7cb90c16dfd7479cf3e4aff32321f72e7fba8c239865c7f63529b244cf98c891157eaf16bf49edb0fd1f07deea3b1b4916267688fc652ab73fd3636c486a198d0bb488f9f912c57cac7d9975b96a716bfe9b25572caa1572edb8738da97e8397e1297)
(br 244
(pk 9 30 0x3bcae9de8f98cef5579f23e2d2c91daea54cf8db25e150c5a15d11e15c3d7b7f3ece21525d0afd48ea73b94dde66ccb9f6af3894f8c8fe527d4737c25fa85c0a1ef02847ef34b04c98652de6be2bdfa67d5de336ffc2bbdf7e48fefe7ec28ef8b823bd2d5402f79cf8094b5743f6ba3e445bfbfef3e0a151c24d751f2aa8fc87eb141b4c6425b6f6c6655335e6dfd62affb1643c5247ccdd5ff6ff99722d0447bcfbcccf9559976fe855420a5047d5882c4b96d560f5ac7d191695d7527dff51e541eed36ce3a386a0a9c4b8fb7f1115d8537f551de97e69512ffeb141b4c47bf1f60a9344ccd36cc328fc8e638b247151a8b4cfabdbf94ca3d62861222ccb8cc51f2ba903f97165e1ac5e7088bf7e71538aec8edfd04b96e5cb721675cba4720d8bcfc5a6c856309450febccf30914a194536e5d3bc65fb8db782823fb5e20aceed96e14449ef3e8a109579dfc65a257ddd48fc33c49f719c7e69b09ffaf3af48e5faa84e260bd4eae97e3f07f04869591c552ba62691e55360f852fd6399712f14208a75a570c854cabcf899dfcbf43e338ebd4a16ff516a73894dcba087e77cdb7f79a284543f63e636ff2a153c46fa5bcca7ef219a94c2752154c716d2857707)
(br 264
(pk 8 24 0x8afd6a94af2c525cb2ba55337730559323cee635787dd7e1dff15d8afd23e5a1529b9748e4bbbc22b1430894ac50edc9e5893d2ea53be325c32e202fbff4b72e090e284effb0747a570e82fd8a19c8e51f7e61c8f0871f7fcc61525bcf0e47ce7da5de91d5083c6577f0a92fa90f4d4f987e669bf8548f47e2c8b7786ae8f79a774d99f6fe51eb11119a548f969df0c73f0adb08838488509465b6da88e9b665c5a8651eb172e95e3)
(pk 9 37 0xff9c715e6635911e5cb2a854971b6c81a01eda1cf905fe8d133d3bcee1f3f567dcefca0a957cd1f150b18cb196d3e7fe0a954e28ca3f478b22beebc458157be2e177fcf51f31b6d285470957f9f1be37c840c8aa47b7f79667cf67122f267da47a75784ea46645220950b8bbf93f21f23e5a9b20b3e75b33cff2e3edb62d8c91f55119fb851b7dea70a92edb8738cd1333ed4b7f29a088bcc2a79aa8387dc8eb7335747c58226dd130aa0bcf88f14f16ead779bcfefe12af2a99f1112c96a57d86815bf9df1691ecad5065cfe829dfcd75e6a2a2de3f23f09955897d32a9bf2dbc3cfef4bb312dd53e3bea95b965799c7c6de45f661fbca3fccf3e5f758679d88dfe3154c5bcfa0d5eb14335d3199f79aa12bc9739f1e70cdf410eebcc68a0fd50a177527c5ab351e545af787c4b43ff81f76c9f6b8e68295598b56a61e3e51e8358c65a479fea7ea5c1f38f2bcc4b6c8b070f42b0a7d8cd05142f7c1e7b5393d89b744d25d48e53c595d4281d72efc46424452c631b77e77435888aba8a17d954b968b1557e4781ca3c77c2efe3b6961ab14dbbf5cd13665c5fc64aeadda5c6853309f6df988b4b152fce7d06826ffcbbcf9847)))))))))
(br 173
(br 139
(br 115
(pk 8 23 0x3dede580fbb223d2f9d7cf71874565f51b2840fa87ff522635f4a547c220427465e0d2f82ca73d33cec3db03075f41a764d5652fadfbadc113d295ee1acba268c17345ee5f2941ee22fa76021e9182110cf02220f05927046faecf2e6e2ef8c65eb438eb2ff72d5196ddcd31a3d94df7baf9170588a942782e33896cd28c474e3db4c160575afe5ba4c4320269db8b9a99029765b05bfc492f7be0559cb6a7237180958ff19f6ea7532ecba5b1d1fe79e1602f71a0105a9c8cb6d324c67baedddc498ef5ff73baf)
(br 160
(pk 6 20 0x8f597bcb6eb9745a55bf8741fd5941632f5f70f5df32f783bff1c56e77dff17889f47b688690e0fb50e5e949)
(pk 9 30 0x1e87af3b2a6e0532d7bdcb3c93dc2cb7b33fea64f3775f48eeaf7929d5e9b9e25589d660fb5d472a8f4164dc46eef759e94abecb57b9e2a39547ad705f5afd05c680bb4dd3b8151b9c566a39ff3d0594dae9bb29f4d349888ee1dfad2add9e99e2f6e675082c3c774f1ded4be416edb9ed371a60db546771abfa554f6e28f09b893cbfedd8efadcb91edccf68cb7f4a9bebe05ee9c68c9f5e4107b7edfd2a5d83dde029b9dc8186dbb5c0a44d3b37bd7a1525bb3b8bfb405042f8d0183505be3aececb9194d1682eafe055a83d2a3dca34c77d9d1907dbfafd78469de5a0a5516e3299dc7a46b507fd84b85fd73733ee5dbf8f75ebf4aa144b8b014104f1937dd27869a4c672fd7b76dc5387b76bfad49bbecf48cb7ca5355ea1ded5950e2f8f4eb5380b74818af79d7f4c7a0f82d0bd4a6f722ef71e8d2cd373ba548937d217b894e23c8c7a5f917b9c5eca7352dde60907c6af38994a9190e788d2ac13a6f738a3ff67507dee12d3ae0d5a8295e228ba6ef72edb5e455ca5bd13dca70d3db28c5a25b8c537459dc89b68e0d3dea06d7f9e2bf754e3e85956579db5c8763)))
(br 143
(br 121
(pk 5 16 0x24a37699e41abe75858abde38c12191bba2e03eb88efc0bca4b23279b521b18f1fd)
(br 167
(pk 7 31 0x5e3ac8887d3af2068b2cf4e3e97b4d5bde78068bafdbaf73ff2617c29e7abffe434f32a5896f24fb499a7b0cfaf68b750c2c17c36882dba425b6b87d431093ed39507de63d3feee59c6bce35)
(pk 9 28 0xda1e7b3d396e189ee2022d619ecf41e5513617eeca652f11218d57859e9ebc19e9e4b4dae754bc678bce583b4c90bca8135f946ff5f470be14b3b2b5d2a0f4291e21c171605967af35c4b4c3b0c210cfaf4dc94a9edeee2437b9f6164492a384a9c68c3a550b85a3fd1247b57d3a14a65be952cff122e954df28af0f22278aef783fe82519f65b651a9ed376e92ed4ff9e9143ef3c64ffb2967fd1542f48079ed4e835edcdae1622dd0c514bcfd2bc2e18f5b7b1869cd8e265d0267976c98e3673ac149f5e7ca280f4388a15c6210b01567a71c5a3c8208e2cf5ee3afffa0182ecbff5d52d8d40ad742c302c684bfd7fc27f8a36ebcc5df9de44f02d259371a6e43cdb45f602ca4682af2a8698ddc579ee44bb3ddbe466da72ad819262ed17d16b8241cf44daf36018657b9e6d4303ae8f28f3899f28fe684c7ff47af394e7939edd698f5e73ba18d26c3e04a1a6ece7ed32fb3b874cd26cf34fdeeb433350a5551d162133a5495e325b45a6dcc1e223d6bbcedd3b93c2c38fe96c7af3a49fb0dd51a93c17a4ff80c9f6def1)))
(br 179
(pk 8 29 0xf4eb13a54e33385b5d2acaeb714287bf606e931f435931ff45b8d9eb386a154c8facaefee7ba0f4d4e03c8bd85bc0dcf3062062eb2b4d676d1f4bc47da7062b2581547778fa19759c34355942ebcf9dc7e3b9061e85fb8424647cf0243c3ab63bdb8b60db39ddeea7d116cf3e566da0c1f96c8b2b5d673ac7595a5d11c5eee19c33e543afb08dfb8d933d878c0fdf19e1eee0543df63eace5e3bc5c59c88d1dde7dc2d50f225131df448b144edc081d2108849f5d9c0b4f0f00958f71aeefb20cef6e0dd11d62be782a2b10e98568c2fa7af1c41eb7c3d1f899779a467bffcf7da3c3d04730e6702493b855ff230dc2446120fa70b6075c697dd974c3d69516423d9780feb10950beebc93a56e77fadd)
(br 177
(pk 7 29 0xa5d3da6e950a9c4df459377d0322e6853ddef1640fdfadff3dcbdbb0a92adff3cf7129b9ee1f6705de8d9e9c2af59ed37458550befad425f89c84ea2edeef67a59e18240e85454dddc773e8347996cf5e0f1e90d76775f0dbeb4dd7ea3c27211b6f28b6ffaea96db793e0246dd)
(br 133
(pk 5 21 0x38bae6e1976498bc76f7fd21fc4eb8a154a9edb9afc1f79bce1add23)
(br 119
(pk 8 23 0x115ff33edcd6c75bf619faca7b1517dfba2ffa284fd521f5b38a7108a8e83a29c75150d257e2a7a037fb651e85887fa873ccf3bf26dedd5ff3f618eca65e1fa5ea7f70f0bc9b7b8bdc4e792cf28324de60f41ecae28a797ea1c0ba385f4dfc619c6341d5322bab6716deef34f96717f54f3dd16869517b8dfadbc424379698f3a2fb46718ff9e85baa69bc967e68a6aa5f2dd2a8545bdc1e922a05cdc219ab45d63b552a65b79c46a169adc35cba217562ee896fdffbf5d4ffa722edc6db3eddbcf9cbe548cfa5cfd9b937c67ba193f5d4bc05bcb86b7179e5ae5bf33345b2113c210b7eaa9162df1bac219bb2a5ae4f8a753cbccecea7ecdfd80beac3bcf96cc32791d9550dcba377)
(br 167
(pk 9 30 0x79f0f4eb0da2464bb40c2a757bf73eefceb437c5169e5e82e0b22c8475a6fdcc32e5df13be212b1d4bc3cf70266cbc9b2b7126c16467aafc2f6ff9e3beb3884a70f2898a7fb1783333ece04799b770cef6790e9cf65e4b0db33cf76749754e17d6179b6f2d2a0b713ac3ebc05a6dde0f6d038a7077521f7f2e8519f1636d165e79681f59c442ee299af159be4b6b8f51695389dc1eb6096870b1a09c22f93afeb65693c94fdc42853befcfb9527cefea499e73d2562dae0fbcc79431d50de72ec7a25aef36927cf3de2b4582c69561522ffe7605fd66de99dcdf53886190c86db72e4b6b8f5c436e1fdafa38d32850be2caf75539a794a264340ceaa7137a75ebb328795f2a4324d947bd96c763d8dfd3346af3db8b3688ecb60b47c673acefbecb7ee4296d6e6fb88261fe93c34b74d9586d8904e99be3d7993efb79c6a5b439b85eeb798c41f27d165b37c6a792782efa26f4e8b37d6e7ea8f79db99370c1cf7159ee08ef39ee668b83e1bae5383)
(pk 8 28 0x6f153d2653aedee3387a9933d677dd7a2e05bec0a2d7d1e9ff51e12717fcb638cddbfb8fac93418545b45a718ce243d79eeaf05a3e8a35679b326a73b3e2af5f5934296c76a640516fb259509df59d1847bd84631d3abd05cee9e3bd327b3ab9446777543f2da0fcf20b9ddd54296d2603ded4e82ea6484745f4d674516cec840f60babdddeea6506a759c69a9c2c7a8a9319cf7d44dc5b4849e434935f855140f7b53db88f9e85d24a28846e88479188d1f2eceffb9be69f507abb71a143d57a2fee213c4f2ee1ee88f6afa71d9783a1e97908e460b3186726da67a4d908f2b675aad148bfb3af1a6e46ef0ff52add))))))))
(br 180
(br 75
(br 151
(pk 9 33 0x31b13553885ee2f6067126963e733c7a0b47c7602c521fbddae5dd3bce355a8db27f83cb68a12588f749e77fd6abe5ad98084fd90d37dc65f05becb40d357dbdc2405ba2d4105e88a505a788fb69cdbb2ba5f6958bdc562d689be128a7facc775e0347b654aaf28f0f5b9f0fd1b94786abd7e4960b2d3fcdf097bacc0ed102f79a55e59ffbaa0dd1779fe0b60d6f6ec8bfb2cf983db7da169a97cfb369ada9153caf638159342ba85a442599a93cbeb736f54eaaec7a3bb12cfbf53bc7bd2daea279cb0ee9cdf45cbb3fc421ef05c47aea9beea162782e282ba39488cd520761dd5ee0b63adf440e84cdbfb0f74f717d8794e1db48377b8f92785b8b1df64796e22b8ed5a8ce0734fb9be593b2ec410b2ec5a574568bb320f57fc41ea622107ca9876db11fe45dde5d8db2b69025be893c7f908579742b27b1d6f14ef050afdc4d3b3bec87c80cb34aed7d8485d794eeb094175323d21907adc9667c9add93c6fa15c4b7ea05d90bebd936396ff6b15ffd)
(br 146
(pk 8 29 0x3abcd2abe814e22d7b95e427fa2dbb2c879e6763e82d14b6d7538f5deffbaa3d996c8b710893a87680e819b47ffa3dad9d7aa38969659496c727c1f7579f785f4e05eb963140516ee9e6713ab64ecca63feffc8bacf9c65b2340b2cbd8bdfa6f8086acd1424fa6dd13f47df7820a6ddeeca951f42ad704c7a8563a2dbb53a2bab0c2d1d8e6d137dbb3fcb68a6a755250d6239da892357badc185e35edd620f41afa854ab458e433e96ff5ff0d2bfdcfdb50527e96ebd2a5edd5883dae339cc86ca4fae4b6d741bbfce109a96f04af590b5f)
(br 191
(pk 8 35 0x719725cc90280c9a3b11e8f89fa5af2ec4f0b4aa2c7ba79b6951db889e0b498174e8b89ec9af9b47fafdb805065fd7fd07c344ff3bcc5b398b7d2c38e6ea69f32edb433fa811d7f50615459340a0fbcde77b13e370d06e510ed276418f383eabf6220f4b8c9a0236ff54edbcd276ea2d2f8682ca3f3a5179e9faf33f728ed2416eb1458c513cf524bef7dd3dc9e95639ecb60f8697de6f3a2b745a39adffe3f60de7b517d8ff6638ebaf7b539c5aeb71cc765b457fc1f7db75e71ea94fdea9627eadc527b3b578062f5ab760b02d3dba05816b1ca2af9bbc5adaa51ae7ab757ac60c6e9d89ef7d514ab10ea4a9c52716eb5d1ba0c3f718edd5f398ff67eafd9)
(br 201
(pk 8 22 0x63bf4fd1502bfabeb779d6a865bee8bff679dc4fd8aeafe8fa2d79c7612dd9c5ee5d885f6eabd8be49b55bad96aea87c756d7ccb25f5bad476f343813af86fd1d6edb24d064ba4a2feac9ec6a3baf1fb65a2f38b4ff1e9ec217145437dabd18da7d2cc33fd7255168ec3bb579a1f632ea9069c86b68a16af8e2f73dfe8035916a4d7a948fc18cc830194ab72ec5fb259ca1aa053bca5867f90ebc8717f459fd7b45de60fbce9e1170c135325b14a0a557dee2d16a11ddd7d805b5ff35219bfc62d5eab902a3ecaf74f0ce75afbed1f5f5735e13cf8ed3acee1a0a94ca311ab74051f53904f4caaa23af22e18f72ae32bfec75a94a43d7bffda6c96404ff7d9be862dd7c52c38b5052aead2027b19d648db6bd4ffa73)
(pk 9 27 0x5f504a5450d79392c9704cb9621758af27356ec41fd2d1561427710a84e713284e2cb14fc9664e7ba715bec55f1439da9648fa9492e9aebcd04ccfb7f37f94205b5d4a4e9e2a104c6ab6279be4ba993db7f2ceed6a27972d4a15429bb8a41b72d82268cfc5f6597c427038d5a4e60992c7afd0b3d5b1598df3d451a46363e70962a761cc2cb27d16995e78ceb2311d81ff4fdf782055a439a5accaaaf16bde0a196dfadb3aacb77ecd28aea35d3fce2da8a4ed72dd4e96cafb29c2679faa57c30e66a7e85891b7967fa5582c35649f18b280e260bddf688f061ccff454181c7a0b2cd79655e1a761ce1813fb3cd2c833e9c7ee121f3483e8ad1756579bce1afb2da1abfbc3d0979868359e6e9cc526f96de73fcfdca6ef55a28a87ff06a5b8d7cc3eeec0476373f3dd1e9efdf6424affd16285351dbddbadd9be4d0904e0962efa70d5f7161dc53bcb4f313efd75b290a9ce3ff528dbfa69b16b848f4f3859b7dc31be9d468338a5a4587a2a2d6518c181665f3840c6bb72e8b506dbec9f133e4b07db61eaca186f788b63e6414175b96cdf539e6e22d094552a78ff8d145b29cdf1f3377aa2d77917d4d5062db3ce36a3a5f)))))
(br 61
(br 151
(br 115
(pk 8 28 0xe5b27a5c3f79aeace8fc8372d2d2a61d15ee23ce239fc4c645313bc461405ac86a938a504e25f1cd16ade8525c7c1334a8caf39f0f61722d972bdee0e21cbc5fb11bf854a32b356f388cdde0dc97a5148bc5a24eb1cb4ae38b3372c3737b04c72dbfe9427212c9491087afdd905657c33ebecb9372e170b4bc14c2e24b29e4ac537ffb1ec53622170e5758e5087a22b28b33e6f9de34d74c0fdcab4196e316312d1f0f7bc2d170ae7877b82841b846cea91feaa4624f85c2f59f5256cb8620b232575bf82e172a94b269568ab2e2d12097b84c8c824c49ec395762db36a094792e46b2b73de14712ec62132cb6c761e81fbc71ea92b8e834558958f7ea2baebb4311d07f167bc19d6cd549876d1d8150607951c62babff)
(pk 8 27 0x6d04d8d795eb1630fcdd319e969b6dc05f5398043f3d8f51416ebd12c43f45afa5b41451e9136a94b105229e7ebae6e88f543d3ad887cd74385a5e21c6382760d1dc7c6eebfbcb11dfb8ea730fc8779cab1d8149ed77547af7454145b6f985b0606db90ef70e8ed15d5297fe6db50bec6e27795bde7168dccb4bc8c421adab47680a0cef3b7536a085bcc7b9121c681f799cc79f6d89e7084e6b17fc762daf0d5056a97d6e82e2f5a99ef341baac45285a7d9))
(br 146
(pk 8 30 0x1c60abc8c25ff37cfd389beddb5de7b7595792c036e05ef2307dff64c54c98ed7d7f8af14a5413fd3f609cc6f97c1605c71d7fb24be9fb05ec39f988fbdff4fa28f1d6bce6b3c63456e021239febcebeb5c7d1ed98be179cc89656e6a11532c876b27b216bbce3d3fd2aff8d4a6225a2f9c6d4fd3bcecdf11eaa295e109bbaff71a94dd55b926f3a288ad8227b63a0b85404a611e1f79cfd3d16ae567ab5cb63b7556b625aa3eef7fcdf492fa284ee8b10d79af808745af3b8d6423ff83)
(br 181
(pk 7 24 0xdd5f6c4557b2721da2356517919c705c52ddadc9426dad7ecef2aa2d7d6ecc6b77db896e45196e8b4a5c64b51d1f7784b4b76f77fc9eca3d388bc456c3532a782d065b5bad5bb213cc33ea3993d95a56a0b4199f7fdba71178857c8b2f89d25b5067d45)
(br 201
(pk 8 24 0x2fd9d7afa1e9dbecd109ca64c2604f5699269151f682e715f572735abe4c9a1cab103da207ae5a82888dd1cc444283d5c65aea85b147d3a8b5d5652ad15b47d630b54a1e8438eeb7d906dc521e885168cf7073dd4a6ed28442f6b90097dd7033dcbeeb5bad9eee27d94b256a464871e9f29eea8462822a53fc21dcc7f9b6c9a55f6be37cecdd8114a934514a5fb709d1d7fe8ffa3ffad15ac196a16ad768a55f2a9934f0a89e0a27d79951f398d8471f7f4465283fff3f4f6dbde6f3b6b73e6787bfdea109f581b5cfd3999414c3fd9114bd53ecc9a95d55beed9)
(pk 8 24 0x1cebccd3f62d1f2e193f49c2752a32fbb213bfeaa42ca826c4b1594a8ec732942627813b3e65958da9e7062d6556c27279e707e20436e4e070e7ff3cfc64f7b509f276df644f8a63ade93aa0ee08e7ba3e90e14a76e2f713d9e668176a417d12d9d5fb1b675426ca968b498de75973e4dadf093520c183eb8fe9b45b95a21a715c9763d41d9752690604e35506ac9d8341306e8b6d61fccb361c5982137c454e368fe85a3d3cdae81dc67f9b5a5529c421155972cfeb1813fbb10f3fc4b635b57ec57fcb76575beccf25439d8ad9bfadd3c5b949c44e3527b34b771ee9faa5135626d46f36defb36d8199e6d77934bb719b6f34f6ed93e2b1697992dff79c544f8b5e3a5f)))))
(br 89
(br 139
(pk 8 31 0x86dd4363694c4860ef70fc0aa392cc3c7c52aa93e7f90ecc95b2e1508a0869764b7bb4bb41a865a122c98ffcc39f4b12ab5d65db72844599102b5ccc4ff17b7463ebfdf57187540f6ae4ff2a9765b295e6bebfe8f8fa537b81564e3169abec4adbae4a56ec320e52e675097b8358cec125977bed5cbfe070ae3e588d7d82fdbd594ff88d943607fa37ca52d9f61efd2c4d5bb24dd3f48a4e93b63b723916b8454afb491ab4b2859819bb04a3f4725c960982b90c46854b7fadd20613972d89b732db7504343aafe9525ca8496f8947b033ab0fe7b31be59ed858d4eb1125cf676edc8b9785b05e7230146a4bb761a9440dfadfc5e4652fd8b60b1881764a3da728a56e8a4ebdb5526ec15f4fbb2c0c3f508f878fb4e39f652c9af)
(br 133
(pk 3 2 0x11c1fd0d)
(br 143
(pk 7 29 0x1afd0b6b8d4f961cdf1aeb7ed91d29a53d2d823dfa276fdc7b7ba68c6f707ecb9efb7bce8a318446c58c65974579d724f83fde5e7ee523f623f58d62ef8663a332890b1eda1c5e49b5d1619cf4b18613fb9639431dbde7da61c17e63f62c6bff18dde0b7e9d81edd412da1c9)
(br 123
(pk 7 26 0x47155cc51ebee4aff36bf53ae1f95f461ca6d764faa16dc2d23c8736e8b0300f8a3d6bf52ec55ee5b1ae2a6d01c56dd7d21cafed9d4b58c153b3aaa8c62d1e8d18e3e1e3b2d91985c34e2a39dbf72ed54b0e093d7da1516228a632690e1522edfd2bc9b0c0ec157a194c6afb1d8af74630d07c9f79d93aace5)
(pk 9 36 0x1819ef5e2e6dcc34af26d9fd5981eb67b1ed7d592f3f6dc936ea2c179c215ba7a16c99fbb49f7107c0a318d14c10936e920c501764c6b55818ed5bc03096ed7876b3e73f62e59d70f56c63498417bfd07ad50e926fb6e96c9befdb15fbb64c5e8b5bafab5434936bab796d0aff015f783b660b4a540a556d5aa5b5b84b5de7716e83e2f2c96f54a60f5155eb729f6c05febedd5b2319d918266ff506f988b5f940d03ebd641f69756e81f67056ef33fc5aca8a5b754a7ff208694289e1c5ee28ab782afe0bb5e1a8b9fe5d95feffaf327d95720f87bd4fb5b37cebff6e94f443d07bae80fed854525baf27dd4eddb853f6d77543bb253830df07a0df16ec528504c099be83456b96cbdbb0648cb0514d40f6d1d29b6c747d5eeaade09871efab5d54d91db7b1ff0f830b3fe5cc07e956c0b7f9db05a681eedd9703d051714f891baa7b15fd2df762b299143)))))
(br 68
(br 111
(pk 8 30 0x67c109dec2d68814a6952f2fa326d228317cdbfb18d2c1a4afdc7c5faf3cdf6eaaa1f1208eae1919f6afad1259cc44db373e7d0c58c050ed7de1d0619ed5e655ca35d06e524111148d5062f9684794be7d0e676f7ff905622b92d275f38d40af89b6d221ed83e028e9c4cd279e7530780f2d2226e89560ee529cbc7b152586b6aff83a7d23f0641551d9b56be7d51aeca1f10a2f5520fac4ab46e4e1aa3545dee8fa320986b6a35dc383a4a93481bce13139cf8c3327683f068e9567d04d27f8956ca0ffcf83f09b0e1a312a9b7470752c8c650fc2e36cda4e9f0f88eedf31db2bcbc2723b4189a8d079a561c9e5a1a80c277b07c96c612c68d4c676a5)
(br 143
(pk 6 25 0xda68f6c5e3e8c7693cff5983e0761c961f7dc4bd779873799db1a483de76532ffc8d1909)
(pk 9 37 0xd701c6adcb9dd0ff48438d6ebcd0fd5eeda8e1eebb1b0e26b74498c6727c12620726963ae3d66abecb401aa9b47e831eebc1f03e5537d5f24af1bd4828cfb2f349aec6e276c88c69627866ed13c49ef8c5eeda3ed3ee06934b6f7694190eb1ed918bccd29956d72a9d84e824facc35aea72d8bc3f6e92c76928f9590682b76e8ac54b116855b5ba92d216d7af8d27c7a8bf5e9259a1c8387756c4471f1792cc794e30745bd49eea88b2ffc27fa848ac2a29e93aaf8b1631a58eb82e7d70e699258fb9a728bdff25e89d415255a45cffc41376caa1b9620ec38a724eab32b3b7ff2792fcc7d03a32fb978369cf3ee9ecaf822922fa3d4870f794dd2f86776ebc5ff3f547cb363b11fef3896c65a2c4bf95efafaed8c766dd353498cec3ac12dafadd90347da2f34ab297962f6799d94c7d3ac93b6be7a579865f125de631b6c960f1f44b2f1e91248458d2a3b07a3ef3fb068f4afe32bd3c5a1eed211c3d31491dffce61a6cc52397ba459249b8dd5189b4f487375dbd134b75eebe4afda0c2d8f9a296206da19c50ceb31d2c5baf7357d89a3595166db5ff3b5)))
(br 112
(pk 0 0 0x0)
(br 96
(br 115
(br 146
(pk 6 16 0x419ec9d066592ef2dd7cdbaf2c609ded29e9db8a00c7b8e4941455b17fdc2f9a3070345d1f4511ecaea57363859e7c27a64db04d7d0eb5c9753a2ac58e470c43b1347b7d5)
(pk 9 28 0xf2948a0dbbed826cac98cd7dae5b9d6beef5f41e5796a3e5e41e0621cf7240cbf6cf5f621cbe9e27ac48c912f8bfdb7dfb85a75af8e6fb25d6e529d9239ec736b90ee33a9481ea564d95f64f0b2cc225ab717a30ddaff6c221ee305ae476467b14bee9c5f6c452b607f543997cfa579ec7a09baa2f0b53c76c9add94b62dd3a4bee29a2a71793c2f57d326e795240f49b12fc129c75b44c8c7639827db3d83d99775525c45f9525818ed62a71eb4ad217c16b844bfd45f1a1de2657a78733a3c8185f43b4418fc7dde5c18671445af2e6c534579fe1eb119c44818c5068c8f4f7ead12d23eb7755ae4f2c629560988506ebbf90bbcf888590ba32692fd522b985816ea689acbbec96730b7cf896d285cb968c98fc8260e7c63f142e272586e25ba90e7479e7d57db6d8733ad7d6e33bec39915f5ded77549e8a4d538bfd5620b862d9c48bba97c37dc528a11eaaddf617bd85a8c758222d29a3ec4470da2aa13c175e1ad703b445e05f58f5d5796291f5171d53b178faca8bc1209cc4339db84baffb1d))
(pk 9 28 0x3989d4d4c67155eb71cc868c4df32fd8a3216f6c39829b4ffd1d20fb8df6528737d89752add15baea83ddb413b16273689e9f63d0b3cfbc8652fb9f652b5d5bdbb14ab68a5f3da08f5ee7d259ba4f298cf0f3dbcb2c41363fd9195e29d626707884b1534339b75736e0e61e5e3749f67ae38c9dbb2783c16fb5cb5c37b63d83da248e44f42b34aaf0793c44b416921b146d9a255532f3a9cb140eddb5ff434905b03168731ab93ef5c2ff72cd3d7c15bd8897c5e71ac4f6aa4bedd078bce68a2ff6c1f8276cbe399d8f34037fc963319d0df64f178896a499ab70782c77d535deefbef0897d0515aeef179f7a9190e75e923b2590eb91e86afaef26bfe3e82c46a5ca1697c41703f501f8c5faf35d235f945c0ab70032d18a99564643e1695bcc2b9f5921a4d3033b24e917e1d89ee161da1c7d83))
(br 113
(pk 7 17 0x162af3dced11caa1d8d0aa4fa4f72d32c7c0dd3c8fbff642ac7f5cf32c87c0e6ba76e3e221623e345a82f37fce5827d37e4eaaccd24efb7c9621a22cbaed8bdee1502b4565f62d098167d)
(br 109
(pk 8 31 0x38fa7aa3bbdc6f39147a1ab159bddf6f93cfe687e7ba59a44426c39dfa261c7afbb2194bcb168f541eae9a3de30cf59de4456292fbec95b31f4b72e0abf6825c6491375acf68bc22876ab9a0fc91137f2eb754f979a4b4a1173e489939d55d8b32700da476afe5d95467b2ef39b6c3b1c0e2b0dc3e55d61c576cc0fed812e872c13b23d234a8a515f6e368950a25d6e87eaf7b87a3a4d58ed2abf907d66039cf9b6c3b1ee190442df744ba5dabc1fd9588e5ed07e1f2a8b9f3e476fe4db61c0ed179a626d3ee2cfb1d79afe4da1f0e704fe41c67652c70e7dd795f660283a2b6382b87b304d655fdb60895a5873f3bbcb33e964efcc17c2cf445145f3e99a117f8cdea9760d3b38ebc399c67befff)
(pk 9 30 0x3758eea8871540a827a1e9cc3f68bffa4b5ed96bee1aaf82704cd1db624b17b0e5aaae534bb6ca357b9d86bc605fd96239d79b54a58baaef7b8ed665a76d238e646ef223e888e35defb57a325735f94abcd138c45a05ae53c62b5505de4d68b8c35b52fe50743732d1c5a3e88816f6c264a1b5fbda3bc6ad49e3116b6ccafb16ff20d168881f25becbe2394db1f4763f1b65891c8e4471b1f3ef0e2589ffe1b7f6d7c709f4862d7178547b17a78fac38883c35b57fcd70b1df05f6f3589df5465b17fc7a2213fceb5335e6313687c5222733fe765a93c77d56b8fac3db8af13bed94caf64d412a15c323109c37da1cb9509ea947dae3b23e7d3bcaf4b6d9db1789fe75a8c5875583143b0eb5ff80bdad299511c9c9a0dc62542af36d1f61c3e2ba51d4f1fc712c3a53a788468cfa8f06a3b6225d19b55e02b69123f352d9)))))))))
(br 187
(br 75
(br 171
(pk 8 40 0x7e96b36f24268992eeb0e976124f94753bac97dadd45c96072949aea83ed25bbf4ec3bf36b8a65e6c6a3b19dbabeb5c56a7690cb9f40435f71769e027d636dd6dbe685219179cc8b4d9d6731f496fb63bf54417908780ca28ef2604c561a6193ca472a163a30a2864f6e83c25e63564e6d14a50d26b48e6024b8eca4211f4739b8132fabf21ab586be1cdfa0862ffe356b8087fb5facfafb693ad1f9f17ceb2926e42cf873349db68add527bf40983d1aa98efd043fbd691c86c707b49a9515f31e6c4b8e91becfd36f8c0f8a3c9a9153ebc020e647a7ffdb)
(br 169
(pk 7 23 0x59fff8d36b70a90e2baa0b7757c86151cf28876add3b0e67d0fadd349dadcf65f56f3ca6de6daef6537d15241ea52d476d7834126d3efa7b4a93e7fa08b40a0f9bba45e2b14b7691c670e83d6e9b41a2d787f95f151f6d3c48d6e6ba951903e498fd5d235e1ad66cd29bc188fcc9394d706a0de204638aa4e1c154dce64341aa82a86765fb1)
(pk 9 28 0x2ceb186d2b0e4f937791e72bbc79da0f4d944fb5b8e6679ed95a6d42a1dc52cedd17b4954f3d51d593ae26c425e461da8b683d4a168e67d114f7d518b1c960f5b9e5de9b690527351cf24bd7ad5effa0c6bc967b03202c399e4fa2a1516da0e73717963d54594b25ae3ebdda5362b2af99bbff2d40faf834a99f7c4135ab3d168bae4864f6a3adca51e9fe3f426fb13f2af389f8b51d6e67cfb7b2f1fe21feb3c86506b77994ab56feffe39d6562dd4eb516bff8ef3bcc1f27db45ea20575eb79b45ee22ce730a9ae5bba7e8acfa07c87af62be22fdbddff69ed81e078bd0d17fa4352bb61d23454f05e835f7993e0f9e400a8b26678b5c6fa38a6884af4985faf3396f145cd79d9720a51faad779c3b1a0d3da7804424d33c8cd2341306c38dfb71d877e67e9ccc3e5329597ec4b169652bc5e1d99c9e695ec8b5110927fa7e9ccfd797543c7137d9439e89a4ed24aa2b28868765a5f179e81e8b5b86873211effddb255d692f3532210b629548ddb178ecf2ffa94f73ec1)))
(br 89
(br 139
(pk 8 25 0x5288c35b944a7ff21f5a09dc4dc996eaa0a5dc4e9571bbc08eed83f5e338fa69f73dcec3ce34ab6d7b83ca609bb67b79219695492f9111f66e57bfc22eb3d7d83bc37917beca6820f83dee3d6dcab126e36cdc2b795bbedbfd784f2a529626264d04a52fa2b0ebdd9e57f9e43bf20d53078bca3d61730c36cd08e295f7a9068b5f65129a545e4b1147deea3bfc861a0fb7376d04ef1b8350c2dd29fed2b73bbccf4f3e51dcfa0d589db18b1b7150bc7b58878a4e39bae4a508e38454422d13cbbc96ffb2e8bdb9c13486ca825de9541fb2fb0cd1196c5a543b7affd)
(pk 9 34 0x2e4f5dd241e9523318a3ee8aaf11736af0abed0a2d1a07c19ec7fc7aeb8241d13fd6e1ea6a48cd5e44f7cbfa2fa7fb0341abf83d9437f55e76689542a956541a28b56fd527ca63502bccb2e08f58b5b49beed1579255e552acf72d68934ceb94529adc9f1a81415a4feb446ab98311769dc47b611633b45415f33cd721cfc579a3529b68348be62a2e6ccb41585cda478d12d310f63ea3b19b47796c4158ec9a121fd8a32dad2bbda2ca932e5360afbb687c0a88ff45a6db90fd6e0af9d89d6ee7baa8677125bb7ae04608548c5cc835ffa7f93ed765418d4a62dd20aff7fd8215635dc76f379036c41fed7193eb707da28dce2c98f46af7755de79691d955e6caffabfce1ae44b70d77578d6c5a51ebddd502c30eb3d6ed2a7bfd2aa2b5de7169db8302a18d493299795e1abecb19bbaa5a12423bbda5e6791dcecaa157ff743d458b4fa068fad2d72d34507f424fd924984423fad707bb64f91d89a7ce770e3a4edde3bac729fff32083c8dd67f9c476c0c0ac9a974c68bb2926777ebb6f2a5))
(br 68
(pk 9 30 0x4db44f682351147d5eafe01934db7b92e073dc7fe93cbabff258e613cdcb4fb2947a767da3eb7754ab108d5660538b5d25a2223eb4c18347b67a29e6e44a557f51dae833cfa5872d24deeb77985a76c61f4c6da3d770e7946d29f6d047d799dd9628a53baa87315374e3af4f17c6e827b7442df7755d6ca711e907370687a5a556e856484f96a9fecd11dbb8689ed3b5cd949e4d47cf9698a3ce5a83453bbcda88a1aacf46bc2a4f91bac1a6249318c40a7ca4745c34db2ece7cd80e7a4dc6a22771e826d769f747caf25c49a728130ae1cd10ada9b439bac9e4d76ebc8dae5d9f223d3e60683730f660f81d8d94f947c25e7559c631d9b4c19720a64e8a35142bf215d29b231721ab5274648c5c8d5ae3f234dd11d1751c9ad4957c613be768c6625c98cf49babc89a523ad43a5328f2add678a6dc63d2307026d29f2563e13b8c3547a247b26e6a23ee6b937d306c3969873498c69d85b898355b1)
(br 112
(pk 0 0 0x0)
(br 82
(pk 8 29 0x22884a513b443d169540a071db2d08c519de65d9554a16a377accdd29566109e6538ab71d9dec5de341a97345d704d3b7763fb9ef3726eaf457548d66770abc815b1cba4f376dffd48c4794157919e7ff8bceeeb7194af34f7d8cd196eb1cbbb1179c51b9263d1597c2aff889dd5e0fbbcf13c815966d8720a59142acdc6ab14565d21ebbb44f765014f7688a9b91baf6b74e229bb8ccbef30a9cf7fde79b1e72d47cec7b96bc85bf76a7fcfffbb52f34518b0e4b71bedd6ca7d1a4b4763317abd8e9b85abe7babfed1b8a6157dda85af2220957bdd6bdb3cc7a0a0effc7d83)
(br 84
(pk 7 26 0x124ed26d29faff6a46a535b8f2be0dff8fa7b9e4c515ba069dbbb033dd3cbb06e5003fd35d4647ac0d173c48f44cad1559fbae7ea943babc6a513fca579b5d464f91f581a2e052ed67b41f76de7)
(br 139
(pk 8 24 0x4dc790ecb4a51a29567a2eb6a5c6fb189674dde42d4ba477189ebc3a532bedcb9057d83beff30b7683e71a3294921a294b5ee8bffc2710bfe3159779c8c3543a0dc0ef7b30972d75b6d8c3219ef837ac5ef73b3da0bec7fd8acde6d2b6aa9ff3d1b566f27b4656e0f0d29504671e8fab1ca079d7058e119127352556d48e2f75afa6ea718f5ff66fe5cc1a133eeb79f66628f187614d7963a90d7d91bb81e1dd9c445e8a16908ed06bc8213b770ee1c9fd)
(pk 9 31 0x20ca5690354ce275d9c1ea5d45925f1c7629e462f7983477ff15609628a4427c37717d621f349e88a3bb1759560fa377febda26bb4affabc624d0d24c187493c64682419d704a2bf27fa2b1cf2d3c5e5297d471d9688fc92bfd0067ec37547a2b6946ad779cf60f94c869ef3ef3cdff3ff0e6cda279b9dd041322b6a9c6725f6462b71956ebb179a499a745de27bc95452ffd6e5f14a2d2f9ed1f57a0bcd029e5d6764dc5cd27a3ed7c9e46774134769e78d1ae03b11e4147624d789e27495f1d89b62470c45b15b91a0c7ff443af2bf4514aa4635299ed04341f79c7b94b1f3b911869b66cb1eb07ce36383e82fb41d7936eeca27af8031186c1b69075e499071751d72510769c832b01e9eff06e51e30c0f772ffe883825f3ba183fff0f61e4f2f976f3a0dbaf231caf33fd6eb8cee18a0ec4eba388cc98b9fa973cb28f3a45fff94cefdc836e9b66d0445eeaf11bb9eff61df79b7cfb6086a5ff956eb074d8ee9b3db6b8df683facaf34194c667d))))))))
(br 96
(br 215
(br 84
(pk 6 21 0x209eb5ddb24c349e5298a4b69e47b02028785a7d3fc7b5294fdb07d773985abe17a7fb8f90385b0b93d4e23dd559a3e160d3bfb7a235dcbfaf307dbaaf)
(br 139
(pk 8 25 0x1ee021ad7529ba776d9b877623cd983a9fa4167fb8df611aa86a5740318bca3e054a1c7497dd787f9da3ed2d2a9902addbb3ba995fb41b170b53c160a58e4f0d71a95b4168b9c4be77299456fff0b75cdab729bec52817787cc7492fd8c31f69b94e1a0ac4b9c7ca2471a5d9e676515bbec16f76d65079545a7c519ec6776d6283d64ddf6daca82353addcfa4900d88c982d7fb63b8d3c80777588a4f62f38a36d34d62270b9f18bda949538858e0b6e70458bb8edde1d6ec4e2f46e5187fa289dcff3ac5a2f5f2ac9f6b91b683e4f29b751bb2bcdff3d)
(br 99
(pk 9 30 0x2c61a0c9e22d29b64d6221e5c136fe412f0e89c7b6b878bf8e7fd44774bb69c69e79167929b29fee284c72241461e43b7792056d23e8b9893d1ba8e34b12e4c78fc12c5dc8bbc88917461af1fd2c45e5538a9d24cd432fb5c71288bc3acad3011891c183eda4f88b74acda1c57e0bed142463fef8fbe1ed27db1cbf067ed9c9f3f5ec449eb96e83e16077d602c9c119a0c8a12229e0f193c6dfd8173700e900763db17d621d029188a0acdb49efbaf08c897d0d95936b93c9f579ddbaa52c54c773517d142230dfd0e194f26e3a58fd833fd4dfac5c86fef18348cf41a4f41388bc16795302c7970704be7e97bfe528a527ee9faa717a889f5e2961f2e2955e6f9c48c3afb04ca2eb41718f4a64f4f9fa418bc9f299e58edd7fcfd7cc13b2d2e4a5335953741905dc341f1a94c167d)
(pk 9 33 0x1a64a3e3ca4b746362a6512314a6a2f689b7b6ff9629f1e526bc52abd7c69b32fc136fd81bc7cb40f13cb414d2ee0f9aeb107adcbe51754a6eb109ecf157a0bb67669f34b13d36958a54df78d2c32c54a2af451f0291f3b123f58cd67de496897c6fe8ed96b4858a558f993652e531cbeffb75e60b3f4b476789a3041f0d1a94cfa0dd532796abc6a82772fa472aadd17d2455b9444255754f63529abd04ec9f162761f24c65d6f34b32fbab067fce3833d1dfb659e89db2b13f362f9f487de1df98aa294b42c58ade0ae55480fca6e7f86bb65124e92fbfe8a69bb9a67d1788fe95c70cb115c8e28a943d225b97f442d4f34a8617fa0e3f4ede97f5068b9dbd32ac8e9b81cf163b2e8a483c5e7ea940a5d83ed7107fb621e85868c176c8d63fad2d7657982c1f295dcb1af1dd0562af3b091ff5dc0e7b114d8f41f79a0c931dc6b7f578b7fe7ec315ea5350ed4cb1dd105c56edd8a44e9b9edf686056fe5d83ef3691da0dff0d6e8d4a60b3e81))))
(br 201
(br 139
(pk 8 27 0x795b8ecbe929b9ddd61d8878e7b4ddd6f27fd193e2fe888adebc2d82ed8ff0f937051e566eda093e31da47fec8659bbca2820fdc94a3e804a252ffc8dfecabe669d7124befb63d79ed041e0f8fa55ca1699c7d89c1fa666b1d0524a6229b917beeb25c8cdf63b764f10a181526bdae189dfdb1ca6271157a28462eb2327cc7512cf6a185cf99c0327fb9f609a6e2d1d17ffe59c67e335cbedd07bb833d7b74767f8115f66c729bed37016a40ada5796885afdb2bcf397a8ea2d7db6f13f68cb9c5ae0b6cfdc7f989d4ce40d1f295de0f8faca7a5b967463376d8e9bb8d72cac99c4f7771d9d6be6a45cd898743b316394a8259edc7dfb3ddd649256e46e9b9c71cee1d2478275af8ac8cb7fbaffd)
(pk 9 36 0x208a5a6277191bfe1d10b1d6eca6d75823bfb52f8a08dbcbae5c6f84cb737f6d93af831dfd07fe71b2e88bc9c464de518af838e31f26b72bfd3f7aa7b9a8bfba531cba0b735cb27fa07697b88abc77d5e71e9fe79116bb4b4536ed9b6077c409c138af8d4fd41273f48497154747dfef19fa8dd53f5d78e26fee4b8d4446255759a2fba7410e91ee937865a0ae0a9df6d765345d6d2225a5d83c1f0b774cd4329c507621c2b7b7dfebfed2f34107cd3b4f257c175f95f72ee3028e5fedd602dad1450b8d05c47a8d5ba4bb1ca6eaa2c903b0ef5baa09d7ff3b60f376425faf0ae470535f17f4af5529bb9365cc13e8ede88064b8cd933dbdc5a4f97626c89f4a2ea8aa6a0a4f7fabe3dcb4abae13e5a929bdd05b9353a2bc83e3aa5aedf9c7a6e9d8f2ee4d8d4aa772faddd507c21e497db4ab2afe88cee19248d0445f6da3d68bcdf315728f21ee488b1c4e1145790e8ff4b91b268211b73ed7ff49f07ebd4a1eef7db9ba8772682e91c67fab914bac5289def9034303fadee66a9d172ec3b5e13a9c66f33341f2ed676feeb5f5bbb62068ceaee8af38d5ba534f))
(br 178
(pk 0 0 0x0)
(br 194
(br 115
(pk 8 29 0x1ea7058060994e67db651681f6f6e1fd4a76798ef2d731f4483cba09af94fb42176fcf95e0791172c2cf7e6e2e6ddf58edf58858fe58dffac1353bc32e5e48dab72292d75280b5f2bfaddb5b80d9c72e0992f245fa72b057d69e0cec5543adb9d3adc9e22bf0c3cbda33acedefe55656ee472de295e7b58a472b9955ff294ff5b809192e7615bcb111dacee2e32474569b8d9379f27b1faa1d1c4eb022481b13af2e9cbc55b94fc6454f01fff5397c55f2e0751dc6d30145dd5942cb1c735239bac428a078594a654f492f8aebcade1d15962137b2b7bfe2157be2ddadc07f591a5c8c1)
(br 123
(pk 8 29 0x7b90c73f5c9e7139792052dc9e8a94257506bc8b5bc43af83688f7495e828a831eb454771ab980e52a2e4c042207b762a08855bda2c98e65f2ccbf6e11135778c4f99a0f8ce5da0f544f9e966d3b4575bac993d4c8a193d4578e6924553278f74b8c68eabe22755314e283e6ef54eb24e2f71e86f58b514ebd2a9c0eeba73c2ea2e5d8f41feabf2b73ab0c86440fabcac8737269d57d2434c4ea4f86a2e521809d8be226959d0c567171d79a5ae96715248364cf10dca3f5b28b3ebb4761d1f721d218133218e331da03c183eca2b36c99b0072d83558764f07c42055c808e6dd4507307a086a9f09f225a0e5d809c93d26ed74043d0ff529595b54755)
(pk 9 29 0x2cd5e52abad72cecf335f3cb91e6e559cbed159187464cd7fe29ebd6aa3704e29aeebc6437bb5e49aeaa7105add5f43eb15ea5226edb82dea8aa6297aa1e4d1ed9c59329bacbe5a29525ae5f3b0d7ddc704ea5f5bb5ca622da377db2d3d1b4b435f7388cd9329bad4eb71ba5aeb3d3dca55f9b0348d04b7a752a6c44565375bab267d3af28450caa82af83147294b903852fff481ef7eb5e023c314ae2832d29f5c2ded8cdd627c3774dd532faddd5651ea78529bae5dc70ebcdda72a8acd28c1e2f9f4e203c7d52910e8d3ffda237f9c69e3da6ee39257f5859d7e191db8f2a611579c41329b26da796bc13ac2c498646532aa0e5154f46e9eccd0d64c5253796dfd6eedb44575b5d75f3748e6ef193c8c3ddbc11375357a0add54dbcf45f2983dbfaa94dcaa2d2241ca06ea735d1dea73)))
(br 174
(pk 7 16 0x3dfeb15e42eb1129388342221eb8272fba72e774f137dd6696741dd8b11dc12ec664f3d2ceaf6eb1d4a15daf26e67bfa0f2e712eda96e614a98d5bb639ec2ddd335bf93f260179db98a5ba3d2b)
(pk 9 32 0x288d2cd0ea0d624f2c45bf1436edcba3758ee72cdb7e8e271a9ff41cee3e8d4fd4f58fb9fff3e144b77475dcce6ca0e95749eef2f3689ee9638897eedb1d7ee134170a76df5adcfd7b84d06c9813e3690ec8e755fa2e7c55e33b1ffeb1f4ff956d10cbfeb699e8a111ed49ff6dbe215aab29c6131aaddb98ece59931ee9d9472cdb79a9608ff9078e477e94a66976d28652330b436c6d87be207eb026aeb73fd0b576d494a353356edd8a4883e7acab79b4a285a9820adfa7e85a0da54e396798259a1bacf3ba7ea88ec2d43c706dddbf89d6ee2edfe4b653e2db11bd812db6cab103be3d7fab72948d78eb39815bfb294a3eb4a0c5afd754f6098aa6b3713743539c65a0b20909bbee431a04eb78aba20dfa9c4f275c181d55352336c794b1d7bbdb232660ea7889dceb71877fed2a6107aeeaddfa3a9cc7fd0cfe99aeeca28a08ad948726f9a0da24dc5762108b619db15db13b9a94eb165433fe5aa50f2ffeeee2538a5295bb2a0cedfe9d70488b33f5dc164f9ec6a05e971b285277ea831dced5d03c5139f58f2ab2cc2922a746ee5ca25a1b7d7042229167d50704353b7b8761eca5291b96ffcffb8d795e2b6ea1baca57fc5a5333c7))))))
(br 89
(br 201
(br 139
(pk 8 28 0x3cee3bd914aaa417b298efd59e3bc5c8b9eca649db867c1155c92bdb3dcb41524c6a4177593dbadf63b8070c529ddeec9a6ef7d72ed9ed0dd6fb2e6dcc67b1e4d783bd98676df2a394ceda3346083ca464ffe14aaa8e1516ee8ee53411d9d6cae59453d216b19d7fa41ed9bb2a597ebd8c68647ee59153d73caa7b6ebeca631f59f27dbc5ae4fb4acd1719db486b7ea827fbb6299e9e682b7ff964141e7731c1e8b429e484714bd6553afec271b75e4bbeca29ba0db8ddacf5f27f47b0c7a9d68d5e82ff968836e8b7b8a91)
(pk 9 37 0xea0136d7b7dcaa2ade0bad37087edd7baa536e8ed9eef705d4ea3db27ed79bb3729baa5a3eecaa95edf1be0784e4a1823d5ed4874526071659fbfd1bf24f7f8c869bd74519f4283c3f2b9b44ab411d84cfd57aa94ddc3aa5bdb353afb66d95755e779ba935467d11a9be7b1e60dae76cf69b8d7dc0a76c3d956edcc1f6ecaaff98eed83e7748e3542add16087bfa22dfd3d83cff598d4df654ddbb45af436062b29a4926dd2249459f43134c6dd7a0bafac99450aeb794538b5d373dfed7249887d132bad25d63a0bafa33654b733fdb7a15f609a295493689c41f5cb5e4bce3775f0dbaeabcc7a633acef76db79036969bfe461192835edd1e955e707cfdeab5c9f0f4ede764ee7fcd4788bbfd3e96572793ad284d367215181c92e26d80f974da7d08e8ac907b68aeafe8ec7a691eb187d865aa507a37cf70f595798f6ffa49b760a28fa5343755d63515))
(br 178
(pk 0 0 0x0)
(br 194
(br 179
(pk 8 21 0x1f4735914ab122158a5b135c6bdf3730f162e364b28bd563adcdcf8cb74611fd287baa4b3bed145a47456387e47f41eac7acf21a24bd9128e1b648d8e351f5c7ee07444e61da95366375563ba02656f221d079b6545cdc6d491a2fea0c736ef6c77d695451ccd2a568bfe295d6c87addee809b4acd15c52bdb03c7b8a71dcd8e63f18cf05bfeedafac9ac9abaa332e134abfe356e677c3f45b1d23a2911ee6a228cb4ea39bf5ff349d8ac35eeef591bfd522acb882cea44e5e491f83552dcc72946a830eb97cbab13482dd67ef52d1fa5676c7d4a3e63696d1cb6e96742382c9718c44df1dacc5a6a31b1f8ccafd2b377ac4badc74e60ba294d3fd0b05d465b9585a3f00cb98571452c9af22b737bb4b2ac9556effa2e0b755db53)
(pk 9 33 0x228398751fcdec5c6312d05a2a99be91c8c589ed06b266eb22957559407ac434891a94353db7b4975d29becab112a1f65c56f6db89d797488466ed371a2c528a863e8ac3a47fa14a47fe76c6e61e7ef6d91315bdb29c514cf5f5c6e5c761daf2d50b4cf45657fdc6a6528e352a1ac6bd0aea8a5f1234abb7673a87a221af8a55ff07d1f37c5646736541875d57eabd549b8454ad337ce246be8a47d4595f676e94dc61d76f7629e4c597568bce8365755aedd589a2b2dcce612fb63439ffcdfcd273463f5e628a586657fcaccab35511a981f3722e5dc68b69db937211c36edebc955284752d323e16caeaace4dcb453ddb2657c57183f1c579625a1eddafab7754a54305b75ded2ca43792bcecb3f541962df03c88fa552bc5dee95e44163b299547d65399d514a796555d90b54e76733c52229b650e83ca6b77515a0c168bff35))
(br 143
(pk 7 23 0x3f5643c16448da96e9543addaddd571a6ec9845ba0fc715f64aa6a3e8ee1affcec468b113f6c5d576cb4c982ad2db6e5c6bb160dde647d548b07eb397e35b8d4efc7693f48703c8ffc5531ffe2d57a3e8cddea8c38c60ec73cf5c2c11a59f30cb6f5939ec38efb18749f36fff9e423e6d498e8cc70dcffb6db4fffc6547ea2e082d8ecba5db7f6ec7b9ba1baa351e88c9)
(br 139
(pk 8 22 0xf41ec1dd7fd0caa29dd04d6a91bfea64deb7906bce3354a88d07287a34b30f32abc542d14d5f374aacf6c92ff0683d974165db4a9bab7bdd0ddb2c6cfe858c182ec3a3e20c17c711a56d50792af636c55974bb43b7376a26392a7a4a8aef59b6590f17331d188d55a91b663b7e2ceda547ffa07cdc8324896eaf71823cfdc9fbe7ec29e57211f3747c7ed89be527be1d238614999ef912191a9937ddeb219a84505160dc8fbcd2da53757b8d547ebaac7ac8c3c828b0eab7888f4a6dd04d6e46e36d46e352be6fdb77)
(pk 9 33 0x2b78151cf25f59db8b36d17fd3ad8c7cac84cedf180ef7550d7982db3ba06e073d9e572d15979ffc2dc72cf53f4f7c1e4d6ece2ddeb230fc0f15af8275ca3f5d568826edc137c2b6e579e7cf7c26c9a473c9760d578f393c722ced72b39d609b4496e342957646deb47c13694657db859eb45c12acae976e365d552be6e5794febcc826d8cd8e9b847c5b7304d6fdb3ffba417fcab2aacda2ca636d6ebcfaa53772bc388ee76289a0babd721fb73fd3afaa1529c16ec915ec9bbadc8ca70c2cfdb4a96965dcd4ff95ec6c76904c7146eab727de6353fdaeeaa6e53433ab660cf63d7c5eeaf2307adda9389b6545a6dfe9beeaa0da5e6630a95595ff496ec1b76495ffb52688c3323c592b8e7ff732cd7fe82d3d5522c7e15745dc6fc91a82b6e68e5821db4d23b3854c7b7299ec6a76c3d94df3cfbb9fb24bb3f60dae49bcfd50d376e911d7650adfca68b63a1a3243bf4f392d1377dc291a45abcfdebda79bac1964d486daebaeed857ede4fbb635da5a177faf73761966bcff6b8ec8244173af19b8da90f08786a6169a8a7db5bb187afd15847b6dd36d958f2a69abc0e351db5283434907ffa2b6275afa7d))))))
(br 82
(br 194
(br 165
(pk 8 20 0x1e7f70586817d43a9b964c467f6966b17c94e9b9c58eb337dbab1e31565f4b15d3e447bc35117f8b1cb1f3ddb4da68989cc5de908af9bec0c16b3ff8167f93d375ca3e7c81dde1aeb3676c9e4123279a934790b2596717b6f50d4da3351ce2f399e9e4d295a3c614a6a5fb27fd17225a1a82d653776e0c4df1d051f7fcec14e89761fed25aeb1a22f38145285bbd371db2c5)
(pk 9 38 0xb74a99aeb0eb263eace716e9a57c5ea5b20f37d660354f6dfa9d62fbdc5e6f956499c4f4ecb29e59e30f5c6a668acb266a718580293c6a2f08656cbad4ad105bc89eff14a3ec5ffa3eef0f4529daa821cbe7d3fd8e534505ffc9f361897da2351127ace0cedb494a5f6bb764f269e48775bbce2f759b52cf54dd45111f462833c97d36edcdc29cdb488bdd0639ac97ec41ffea0db2f76d279227041aed52a54718a5922089a81c7673da6836bf54c3f7a3e5f3104db3371cda439fb9edff4a9ba355290e29e6e13017bb5bcdd909b5a6c430975be5aa58a53117fbc5286bb629620b37c7a8aeb14af67fce653159147c0f4dca514a47aa0878d3d5d02620908b99035914ba25d82db49a0d774176a4393cf3c51f2a7a44c9ff3107dd105cd92a9be359917a87ced2371b1dee758a3e8ecf4ffac91a6c7ab375452205bff0658846c9b4d5371da0cdb6bd522ad52c5d1fe6bdc971f0dc415ced47d371cc9626dab1c767c81dae8aab14a294f6d4a0afafe523ad7dca669c9bb633279c49371acc87759e78ad141baa9b7926c5f34908bc7341ba9abfcb49b1548e5))
(pk 9 32 0x7a24c7bdb958ee328d92beccc77fad4ebd63bee9ccb56eafbaa530ee39ac8559321ffeaf754d4ca7757e91dc8a3e3babc47dc22a74a9edc60991994476609f40f5b48ca6f3da87e4f79ffd5f362cebdff59790e63dd72c98e627ff6ad51f77b297d36796ba940559fd82784ed41e056eb1cdb3c52ad22179cf28222af2962a0c7bbb8f5d5295a56ad747c3d8377b2bed14ec399f265051da0da41345a6c43dab5c7a3ecdce32dc969bad439ffc6a2b29855ae5a88f9a293cbbea7721d4769073f37511caaf1f7ee767db2bdd186a3b52a3e83551d6b5ef294ed8fb04fb65323a72cc169da36d3704cfa26f64ec0539851fad92947322e9231de98d3a3ff3c9648dd6057db8c13258c483de399e4763ec3dc646352ed1bae547ea3df720babadd51ea6c45c64ddd69523117b94ad3647c8e6ed91a543f79bf677a09d92f5d0612bee3dd96e61376d5edd1cc6da5bf90fcfb6f83fd13fde6acce799f294fb3b013ef33e1f8ce5dacc0e40c452a4b18eb9d5e506ff937d2be1a97ca6eb0fd66fb454db6a0c971f2d))
(br 169
(pk 8 24 0x79de30d6ad15f5936517bbdee95753b6565abca0c9e0b2fac8fa39873590738793651db5c16b1528a75ae964c43cdbbc5e26f4fee559a4865f2a8314b65d5117d201d89652cea90ecc7cb45d8b48bb2ac6cc1f22f7923c7d6e4df685aeb361dc18829ed29b2ed0d4eb714b760f418ec5addb26ecae81f9b589bbda8aa503e4d78d36a693993d95b55eea16d8a0d248faac96ef55)
(br 179
(pk 8 28 0x1ba710e64f69ca374edde056d05b5d4a1dc54db44af3d8eec40b79c1e8fa6dee52bfe8b66ea9a2b27d0ee0c796979d3677f1abc2f1d9ed4a76e29562c988a5d3ff1efdcb40754a16ffadcd2762b231787baed114bee1cf6956832de3eb1455517c0e47a22ffb9665f7799c525283dc4ed97dc6460fa717efc87ba440ee4f7aa47173cd117c5c3d17f502b28daa38a45ae20322d4f067b9f4e323b7096cfb0e099cf719356effb28c4ec0b0f4bc036538b4934768fd920ba0d6753a994503edc5e3baf11916ce6983349d8ac629bb1fd)
(pk 8 38 0x3c2f2d5ed0a3d64d620b05a1ad56ef1c8737c819fe3e60c7a098df688f41364c525ad71ecbc9bb13ae2ff409887d71d620f8f4e675ed0b4fa7effcaf21d9c1f1f5ae3d58db98eeb2b5f48e2c4f20f92e05af64d6e8b05a94b12fb88eb52937431795edf1ebfed71f57c9742add622bdd03c5ad286b3b6bfe09b7f294e22f95250937dd55719cb8262f42b7f1f5931599f14fd217ddf14a86a2eb96d6ba2c1f48e7eee657a0663d93fc7a2b41a0b8fa92b1294731d8bdc67145a70f23bdd6965418f564cf79f3d9c5c609b26fd17a9faa14e1efe9bee364c3c5258959b983dc47197c31ee2c714b91643cb670b5fbd537f219dd92b7454f2c9edbb1cc5130d3fdff18bdc1f5abcedccdf69755bac7b61d23)))))))))))
(br 165
(br 123
(br 109
(br 167
(pk 9 28 0x3d97a4a25d6125ecb32512eb4a822677fec92bddbcca17a5a292f36db59372e3b6515894126fd6634fcda1d890d9df4afd9eeb3ed81b12fdb2acc6665827974f9390c5a3b0d8cbb34fd93759df741993baddb07de69f9ddf78e27c699697b47114fd935999a3b6527269ddba290f0a8ff110f7db136e67733e75a8e5e330bdd74c8556db48c5f6ddb1fdf0562723db1e61b7b89db69fa8f93194ee2e63313b73668bd9e9366117c8652adbbb60477b92b76f31bd8e7711be93f6919a4bef681319d31e62edfc89690da8eff7eb6a4b4ca49f82b626ff32adcbcfb4a92b481ecc669664b190252eeddfe92075976c49b314978471dee128a96e6f6edf42588e14895bb7de9a0619cedbdcbd64b719e9b74b42b16e5e4e01b1dba153ba4bae09a64f8c5196898d3f196360949e09fbee1986c3c5b06139e6276907e503934c6151bd4c8a4ec5b890bfcd874fc2f1b6e6c77bb4415dbbb9a4ec1f4470ce5a18d90ce9a6d15877e1a49d242a951372a7e7b87cf37ada27732c976649f31898f0c46749df4fcbb18937f419e95976d0c9f1883e5a2ce7ec67f)
(br 151
(br 169
(pk 6 31 0xbf4512468a1fb496afd5bd6e77232b98ce7f8b7b3c273100797439603b4fbf7c176d50b566dd69a70299af76885ab30dd44c67e94b2c62201f341a7ead)
(pk 9 29 0x8a11103270b629fc9cba7c115db4c5e7300dfe243f015cf026cf4413ee11d9d68622bf334def3f2b4ec13065f45f193189fda39e9a158c4e667220d9391b8ae283e14a296f125d8ba6b9b32dd7d7beddb4593568774a6977f117cd3495f73cf63046df496fb41bc06f76d26fe896632badfda4e3396f8c64290b9addf17d92ef7c9ed212e4acf8aea1206632cf6934479685a25450f1660356b7f7b9d88181572b35ab077e5fa7ead6948d8e3b067bf39ee856bf0a5a27377103b26984e8c894181d65a66e168360cc2e1b2ccac1f27c40fccf32351d5ccf32de2075b7eeba7be5aa5a1e0dee9e66396dc89f09cacf7c73fb0487b763717e36d309d101b9603292fc25136659d695cce79f23111fd05256fb7709df6077991f58818fc124b81cdb16cdc207f62b8c8569a68bcd8c77b21684b4d5a23b4db3f023eda4b45d91268ecfb6d68908e57597591326bcc1ebf0216e94d48b48ca854e4d7dc643be44c612bf644c4ff983db66d0dbcd5bcb86736a6bb806c8bf2d83c20bc96ea15aa5a46cbaf7d063107d8e9b814ee224d4fcc666bdde67f))
(br 111
(pk 6 18 0x13b846bbf3688c21fb1b6f79e4f83e442ebcc087ec24f92d374644ed100b1fd9a2f333c5469d18b8bb0ba8be530b45545afd1030baca7d89da244c3fa2de86d29bed)
(br 146
(pk 9 29 0x122f0f1545e40d0ccb72e266dcb9b5465be5faeb651f17f27c91acefd3d8cc4ad50f4f654512bae481ebebb85304272ccab7d3be92c3a54271b20b7fec2ecdeca828a775f5b9f67849db8e6fb225b977a5123890d8748d9504a3c4a9519acdc6777599ed2a5ca79f99306ded0da2cad299e39bcc19cf349b4a9fd9894d1e271744e8e40c5a0dc37e837a60b993862270f09ce58671b11a8f5ea2873d2890e796dc5bbbbcd144ff65c98717312a8e2d3bbf47f8d8cf8645f4d16dc3bb54873f695ee22d13786ecdf16917eb4d15736e3b837e38c3cbf34c36d29c77a40d66774379aed7d413ed66173fe68646dc2deb06c1b0f9f87cb7633ed7259a496f7d09fec5dea44894129e5ba6b4a9f8bf498d966c6d1ad06ccab301e8cceb95389b04d1e65d28061db98dd64f15)
(br 177
(pk 8 23 0x52dda1dbab44e6e9768667bdf0646a675f865cc2a76d63a18450282bf399785f374989f0bd05ba86677be176f4dd66812eea29b697d2814dd9fcdd3ddf40387e63007ee1b690486da46a8d4b40a1eca3fb2f9b699d51368a1db9ecc7d268f0badd209cc078d8fe8add69432d11c64d23f3189f010da1b458eca6ea699e19ce73f20d3b4a2a176ca05f34620a9fe49bee3267865d672dda20524ce66506a99c73138a56716ab481a68523fbad957d17efe1ce1a190257efb2d379c67b1ac9)
(pk 9 30 0xbb39df84afafb46eca8cb69f68c848ed9453171e6fd87b29bf46e3b41a18bcce2ed94675ea0f08feb9b700d5a350ba9211c2ebf7f2252ecc61fb48b55fe0227da94645de98b9974062a230ad696aafe7e270f0cebf4375bf45e8dd25bb5aaad1a8fe8a230f772e5a4de2e5671db283edc7f65d1ec772403d271756daa5331b917fb10653b99195d8db37a68ee176731dc0903338ec5ead376df1fd15f6351bd9e03c4db90d5ad2065d89a2e8c42506270dcd342a7b7fa9972fa52e11d4cbae9a7061aa86464d4cf3380fa6854ec0f3d9a3d721746a2f53212290a96f0db339ce9c2eddd6726806175efa4a1a0cf6378d74a24c01ebb6e8ad2afa018d42b040112f68b7dcccd1abdf457d9735fdbb126e6433e795133986f8652f7026ddc64b26966628dc1f0fdfa8ab38046dee00dbc32dd4ff6bb2ce00c3e08c3b4da040f7fa0c1b871701db58c09d21746ada6e6528a630dbec0359d4cba18e65e59cbdeba49bec8645df9e8a354117b3c8be94b419cb402ebd8d9687adcb550ca6eb3a0becbfad06a90356d382a6a7d9d83394876b38122e5d398292d31a1908eeb21968bcdbf9353f2359d04fe77dd))))))
(br 115
(br 100
(pk 8 26 0x2b4ad2f4e5e4814124bab6397928d2a23bf232e34dcccdbc99572b49c031b7996b49d04971881e056e8c9dc2df89a547e2fc5ac993da956abf6c4f1d0ae9216c5c2f0b6dd675ea9eb51f5295a930b4de2bbb9a92b8159b0317318a9c24b51444cded867c9d307e59712be69a688b54ad85a924c94e1f8d1f213ca84e3a772cbd521b7e69d9fb2f48c035a264541b132924ad399f06c3cfb77413b6024bb8c8afd7a590d111cc2304228d6e7b01099ed934839314e52eda1c9cca2709e7bb60f179f233ac87ed34326f472190f665fab84429864601bb6b33fe3e2fe52cfdf49f6b391854034517e0a6e773ec9532f9652df9a384bcca777bd68be1e20b0f6e57389a3d373bbec0807b73f)
(br 163
(pk 7 16 0xbf1524e95e803f7d7203ed5832dd06524551caec6657bf5a1265e0ebdb2e9c5728333fdc050557b94cb2407125fb3d5bb989273e0dee174cf00e09155abd0e9e229770ad7f0c69c7c52b91bdd75a4af65db)
(br 73
(br 199
(pk 7 34 0x57b2e2511eb4be73d1f4d83761863b9cd15e7b6f69976022d0a8bb23e05362252acd1493ca46fa2651a2ba1c9f9fc03dfaf584453f7d9f64ec6087b32568996438a3bdc844559565c1252acbab98fa7a4133953f4b2f911490e7897685c3f7da9c7316855e78740e2b4524c1ba8ed30fe621ff44ee4baf4d315df89d3602edae4c787)
(br 226
(pk 7 25 0x71bf14bec493824ec75938384f3709ded7c7b021defcfe0fe7716a375f698af4a1d049bcfb4992e3b8d0f726b78e2fba70bc7f13afcee8c7dd3d69ee8772491cf08362871fbb494b2506a73ad197ecd25cee13e1450f03f87a9fdda900a3ff69b61698c517b615)
(pk 9 33 0xa5691bc1a1e2715834ec2b20c5627b67701fa48c5622b6078a8f903c09951f0b409ee031ef1f1a25fc8aee790e2fe980594e65d9ef5a6507d1c02133952c57d10498ae41aac6e3328e6a5eb045f7a930fe8f42e5fe569a298e7e01c48eb1256630fc267ecf1099319b1dc17ad87e2b232bab79dc3aa731b736121924d72731fc5ce194e925f0febd1bc04832b3b8a5a532af8903cbf3f17c5f130c0747cae3415fba7ec6c25397fec2b492977317cee4bf6c124b9e28652bb73653e9c98569781412aeafe152bd38fba3e7b82b7326f96d33cb02319cc2fb542fade0bba2f3c8643439e516a2a94929aabf00bb8541239ad8de0fe5b179dde7c6395663b31934340e59e90e7d9547270694a6ccaa502e97e98a87ec2213afcbceefb6906f0cdbcacd37a0dee5d7e619ef94cb197d834ec07175fc9cf25892bf96af8124321acaa5499f602bf4a87452772316b763169a2937b6cf)))
(br 64
(pk 9 30 0x22b90488ae3e7108db81760cfcee3529fbed7acf5f2fd765bad852c2e2b75a7e498fe030068f8ff3619aa5ad11f5f294c7295cfe771cc3a710aa6eb75ebec6f2fa8e1fcbf3f06e4b8036e5eaf94aa3938025f271bcee151b29c2a935a47cbe4fcfe9b25c0ab6037a76f7f0c225b26854be85c233f5686ccb6e1e2dadd4e174522e6eba5280ab4cf68b8473d9de29b78ac4d5f3b34c45f28c5d7452221d039e22ba6db91f4bbcb538de0516d7e1e0dc4de5d10d80c1bb6b91472956e1b134e6b92d97e1ab9f7a3c66d692c2643f8f9379f92e8ca09ec56f3db7b1afe3ebd7da9d045aca498885aaae1fc7d4ab9176be1ff440a78a8e75a59a2621dfb73f0ad5cc85dd61b8eb3fbee6cdbc7f4fce29b5b15c639f8efcf14a3676ca5538b42de44f15cd693720b3e33f7e2950c8035f3b6e200a948c9aaf7c56a73b8dea3de803018dc01e94eda1c0dd6a4c460a013b2db3c2fab9189c971cd7afb59d933891f5b42ed2926bf51c36b956c316ddb0febefb83f7)
(br 55
(pk 8 18 0x79e29564fed3094188b1b8fe594b0e94b94f7c7f43f75c8453f1beb427599b04f6c5f294cf0c4b4d0d16b4584cd033dfaf8ff061dbd9db8a19e32e45721dc6c3b63ad2fc73110a99a7b2ec562d21d72d359f3edc5f025a21acf6525ae5e7db96e456cb714e45ed0c226952bb617492ab678caf7d4200f2600c25eed35ff9e00d0c3541c692ad9e7669c18ee23974453dbdf1a715b29c47247b2dad0b6adca9b31bdde7acbb65697)
(pk 9 26 0x15c56311640b1d7243578fa1745c633f96c57ad1071769814354756ae4be24021a8715ca38161756fb907fc8edc5d1f435ca33ddf615592bae5a6967b8a5033f0358ca56de73c9a5b56976a89b4d81acbf95cbb69ff9e158e652bcf21da6630ae190d7c036435470a8999b048474b4d0d1f4109c7c89bd2187fd2b2e0285d15ef9b657bf2091b52636536cab7187ea3cd28f9de7e34b2c54028359655c9e256115f8ef8fd3fc247c124ff62b8b38f8676300bc4bef3fdd6e8a3fb4cfebf173b9b67c98c570245f442e90ef714af7fe493862bc2e3180b6f3c53f4dd66ab10d35a2f70295a347f5b80bcf1200d0ee471fd823ee0fdb00805031f7f285da249b6f4dd1721de7ae5a76405106375594a2648742f97ac0212a3a6e153c4495faf4f9132ed815a24ec285d8df613365a60ff2a584e13deb0923a311dfa497e47e4959847e5f8aa5c24c7c27ad4724bc41133ee4779edbc7f5eb0a32b2e85ca3c2a1fcdd521b))))))
(br 121
(pk 9 28 0x1640bacf25d6661e1a28066e03e13b60f455b8e6679ddfe41ac9ffcc3fd861805e787e67a3eae14d92187c69ba1fc730ab6f61f30190f4a01f17f3694cf01ca3fdb7af81b8e7f95d66e32f81c9a2731c4f95153e79a3707c9f4b38c4ffdb4a27d5d870e9f73726e0c9e28667b74efee4301cfb237f8cc7fab9cfb375d1cfd28031d29edc2fc33f8b70715c69340afb5cc7c074f925f7192ce092c1a04b3418371fd1925ff21fd0496431a4fe521f9890732ffb838e6b96064ba9c299b8d3dfcd4644d65438e7c18374c5f37937050e70c1960e836506ebe6fa6e2faffdd721d4640ad37f9957e8c7f807b369ae40a7f7897a5f5fefe5cbdd5c4139e126e2a4dec8ee6786ae537106faf31490e8c814674bacc909febab92b90edd6576e2e91fe1ff24924961d737edd81fee498a5feeaf50cacc0ff90fca7772e66e13e653a6954bc42b15248af282a1f465a5ad0fedbdc6354117efd642abd610107fd74f75bbb9170ef307e24e1ecd4e5f2b56cefb4a155eab893665612d1fd2acfec1fe1a321ffdc9621fcc07dbc2a39bcf1595c14a6afb5a0aedc9b8796f7207df5842bbd15ddcf77d8ad4761f341a4e8c90e4d0ac551f02ff63)
(br 139
(pk 9 28 0x45c3583b40a6d33aa26f3f284e0ba625227f2e90c683feba5d80acaedb1c7727ca5ee0564d4a1b6edba8bbb60db229729aadc6893af894054f4517cb752b749ad2bcb13ddc075ce1048d14a77b2cb0c61b25cbbbb633bdc35595a22d13d0ca0b9a566b6f27de7aef48b7d116cbf94caa571803278d86be68afb7b013b405825bd24b36fb8d289b36913848ce7b529345ccbb02bdd8ef30a8c53ec380a877e79f1a29e7fd90b8dbac88aa860640a1ae314addf679aec09fe27ceec385e8da30cc9f28376383f920706c2d4602fe49eeb6df708f293e40c05764951da65603cdc3decc4c9f229c4dd7f61a80816c92565378c995cf166da041b4f9b4497cfb9bbdd658fe66d36b08080ce78992ec5663fd8cde70e6c0cfb70a8eb225699edeeb3328aa239a20e695da6ec392c621b7dbad14ff2b80cfc1693f1d32c279273d8775a172581f6f450622dfb44e155c9cf16a48698707023b924095827bfbd00fd97e1525c0e350fda7cc2d24947c4ca53ae7e9b847dd7a7bbcfec0b4b3554eae3bb74b64b83ebea2e296dd72da1a7595c30095da5b43f4dd3fb24f63)
(br 151
(pk 8 45 0x14e3cd9b09caef44c744c362beb98d4678d5ae71b9a94f9260f2db8c8eb424032590e05bad2965ecd8193d14b5e78fb6a41eeb2ac030db8c9f6891b0b032796c5c9bd318ed00aba2acac89753483669761560c0eeb07b1d7ec24d1fc1f21cbb00cdb3603ee41b463e4d93d7e3fa6e66b1c9775bae8065dbdc147dd683d8e2202211da62e77e4d3130521dd69b278c5147f61f315c9a02059f81b4579bdf41e890e9facc0a6a55cc2453730fb9eecd3be909a0ddf8ff066389bf6a65fe3fc191359a0b5fecf31d032fda4897f8709ffbda3fdddd69faf85f94ed3cf14a0add353b97c45f1259761aac741a6e023fa7f64c26d19fa281acc5f57176871765a0c6cb7497450dacc0e9f95da4d48a2d3f9e7372d9a2f31aa6d7bd695a2b01964ae2b022bb4b064f63)
(br 167
(pk 0 0 0x0)
(br 163
(pk 8 25 0x4e4f9dc360d1a92ee2716f5f4bb3d80fe78efeebf09cbde597ddcc1a5d8bcff3d87d680f1b21f282b8cf7217ad92708ff0c35f3c862a5b8b7a289f281b657f87e926c27eb454ad2b19c87168ff1a5749877b9148ad4e82e66b26353d85a15addd0339de1a49ef483c4fed21a4d1f189a72c5cd20a8d95cd392860a1eeb638968487b971599a37a9c2d1be48fe5fe12494bac1b38c6a329b38cceca2bfb8c5a77a698216d722946eb55a5611b0d0583033e5156eb8d0de78a44e3fb0cfcca678b5065d8153fb229e0c1a498d5b5d6336eadc3a2945694e30ede856b4f72de33924140519b4e106cf7c6add6e75b0cad2195bb82aeb09eccfe6e8167e433bd963)
(br 190
(pk 3 5 0x24a6efb79ebf63)
(br 169
(br 100
(pk 7 21 0x1e27c689f052b52618c6ab4993ed96cb85aa5067ad570ce528161bdf35cec887d219c25a493e78b6aa4918bb88ba25bc933486fb85bc1443f99a2a54316d5cc25287ec669d9b919c0ae5377b926cdf6775390ed2a3e052946249630dbc154a46a73bd92ce88b733c38b8040a99e1a6e2725b45eed2b4bcf02cfc56856e51478c5cb6138795ceeb2bfdd)
(pk 9 31 0x8641bfc43830d0ce83431121f9ad282af145ceeff20cffd1346320dab82f7fa1f480a8d84bff29bbee0202ba6dfcc235fe941bdf07b7435e61506ae6d57ba370165c4c57453b88a7e02fb348abdd7ac6049370aafee5a22d9ff48255dc6c725bdc5cc7f2acaa51e2f0ab8d8e5abf34b2deef325a5d94053f1ff85f678d52419266363afdbfbdf7d99a0f13bdc632d0b6e47f6e9061f0a713695a78702db76e9dca53c5bb21f4bed874fcaec4d97cf21854f19b136977be34ba468282d068953dca373bbcf1074506f3d4e7771838c51961c96439e2577d82dd3ee052de7e09957696a4620ff9a6c041561d7a82fb0107c4e4b3b94a43e54f81fd5fcd0c1b0212f3d9472c9706cb5193774a3383636b407daa12fa4a5062bd68896df6f7cc724ca06accee2dab8146f6546e22ffd23bfb85d24c3fabfa32439ddee0216f9e92b3b180ddb95d05671792ec3ad8a897f7cb77990e4995dee9f2194b3f06eb59e4dc8bfd85d0d12e7ecad2d9))
(pk 6 19 0x7df98d144ec2c77199e7183c8e4a6efb4fc0d1b4ddb525e6e9368978b7201158323687aba1b74691adda7))))))))))
(br 139
(br 125
(br 115
(pk 8 24 0x347bef4517b676cbced96f0b2fb9a8dc89970d36f3b625265bbb7673446ddbd4773e28868ba3b75bc0825a4ce77809d9de73c032f96cbb12e37cf0a5d100c36c3afcf2b919ce7d7f36f1049e8e73c66c3bacff3e54e2b0d7dbcf6304381ef3ed8d2c3fca5bf3180b1df6ef5396d5c5f8065e66ae434e2afea391a9de5ace2944824ec4b8bcb63b02219016b34476c724cbb5e92ea2c3ee5f98c528153919a3b4fb7b81f08582112b7136fca2afeed86c622f012ff5144513b6515f4979e8bde2daed7e0201339db019a2516f8a3722ffb8ff212dddb3b17dde7df6c2c296dddb460bd7c7fbda9d673b693288ce02822dd1a6f5d3)
(br 112
(pk 7 20 0x50e2b15c26adafc88f6dbde7fa275bcf380a4caedcfb7c3c91189ffa2451297cd7db1a6fcae42347cd3806cbabf9a68e0cfb4bcdcc04ec5f8d1346fa8528125c56d2bea9da21657f0d29452a6c3)
(br 116
(pk 8 23 0xf3c69acbebe8be4adca57f2bd39e71a4e980f85377da326980f84446633a6ef3df602167d81ca519d863e02f4c1fef36f1b1667f856fb018907cc22b35d230b0b34999c8bfe26e4e2ba38f389316d34fbc1b13cfb13665bc6edd8bf3a7baed944ff5d81f77b9e3fccf1110d7f3ce0db76ec45bb0c5d8fc6ea5c3584162f6ecff3efb607a8073acdc49c785de24a7a94c3873a9d49d87ec3f06c975b0104bc8b7b7dcb330f9c0b457c8d2f8c41f59719c445e654af48d85f6ade244dc4ed2cb854446cc2f38508347e0d76c67a3bffd44dc4dc9b4097ac24679410fdcf21cb69f)
(br 109
(pk 9 30 0xd938bc273e57d471b99de5ebe4b37337a9cdcd2e233706f9bbec740d4bf18de922b28a543ae3377ef4c9727b766ec128f4e6e91230ad984f1705e4edd867da683a498fb255f23bf0ce0d3b0da373346e7664f53a54030db7682da16699ecbda545ca2aff7d13d4e09dd5f7df012bef666a0b76e36e889354e86afe2de048d3b1362e511790881afc5f45ccf26885473b23538882cb38d9e78d79c2f5137408e17af99fdc4d3ff085f2f5386f978cff67d9bea77bed2da1b4c935bb2ff77b66e9bbedbdf211d841aeddf4d3a709f1a4d3b1348825ef90cafde7865117c509a09d3f38b798544ff1f766c392c121f038c5852a1fc6449c3218d067f3b4e2e59868284676de7c9264dcb4dd7a1b7d892fffe8b967b4fb17a2acc621b227da2acc3e26fa7a4174369a9f1a77a53fd934976e6152338423e2e17cbdbe26911e7d30d87de0908a0e17be5ef5835191454d32f73edcf3c23e757f7bebf5f4ff04b4bbcec36fb2065f8ecd3fb5f435efa9933d376efb61dc5c5e0d91a8eed84ab9f3ee376ecff3381)
(pk 8 30 0x779189d4706e355fb1c5c80c1c4b75a6f7695f603bed5678a2e10e26dc621fb0e268d28d8eca2f3b1c486ffc8b811fe5e8951cd331344069b8bdb9295375726e3413ee00de25ced0061b8062ef206aad7ebd2fc7c795b80d579e464d5dbc9a71739e1d80c73e3734bdb1a6e9acae8f89a24664de4b7646155fc3036cffe218bc9be99cf795ba328f906f51752907445e84f37921d33e23dcb8cd2a46155fed2dcb3a953c1a84eb64d49119b95d2a46bd16f69764f598557e01fffb8049e27891b34a1a35a7bdca569e1d207e5f2f79cbb28a170d47cae0d437b94adba4c39ffa613f48aaf48ffd9a745de1f1d61b863ff0bcf01fdd876d29405de165f8bc9bfb8cf8cde4f743966161568a7c5b8d94a4f6d69a6e67)))))
(br 121
(br 105
(pk 8 26 0x1a5bc7c0aa383eea49ff8d57ad2b4bbcff2f9946c94522eee75fd8ef7dafbae97821ef694b9182f5fbd05fb37ef5b2fbe3b8be42ef1de2ebd24d4723aa4f7c423a269de4384197d2825cde40d1f5f90d35d51d857ad2bfd1702bdfbe9d65cbca897afb6959b1c1b8bf1f6ec4d5179db9dea657d14af4f379dd3bda48df6c2b75eb4aa3bcd07c0af3b75e651ea2479f74b37f8d41b1f376fad2532f2611086afadd51c46f28fb4b7da5d323e5edb9e6238f2216969587031f651d3b27989ad23cd7f8ff4d1fe9302b489b32a9f7c93840d7fdf4ebc0c12aa7742fbf97fb4d9507e4d74620fafca2effbdf5f54761690598dbb7223c3809d3454ab0e0fd9b497c0ac24d31f56948fd9bf)
(br 96
(pk 8 32 0x206598d45d196ef52babfae4d21afb39e17572040a41ca3da897ddedd8d234f6dd92884df59d47615e9671923718741aeed302a9ca2f386da07dbeab90e281ee97b1f01f70bf66f3ffc20bce9956c2fb7fd95d7cc27c3459fdc2e6ba0d37fbc5bdb79de0e021a5b31b7ef3f52895c62930b9f798931e2374c051f0074f4ae5f6cadda2f1b91b91b80bdd6eef06e4b5c85d02a2f66ffbec93759fe9a692fa2e872cc2c2bbefdddcb148155cf9446ff7bdf46e02028cb9de9a0debadcc1a972301401fb937b677a2db91737dee5585d46526d31a69af7d20bfd)
(br 195
(pk 7 21 0x13763a4aa9127491bc8e195b89ceffd6edba02886c8358c1a6ef5dea16fddfa5bc794dd7afb36d048dfab2eaddc6ebe964bc8f96fa5ee8c8e195f4c6dd9d16dbafd5bbfeef21d65d4ce188d381bbbbde6118db3029dff67bcfd6e0d7f8937bfe8356e7b178b7b74960640af334faef51fe053390e0d8dcdd19fcf171669f22267b4ea6e59f32bbfefd277aceb630b)
(br 186
(pk 7 19 0x3cc2adf79a93667751d647559b3e3722f3f277f428feab8b36af9cb24fcc3ffc3ae49f6e8596c1a7503df9ed8e5fefebd3bb74b22a93a411e294abedc6825b626df6e9a924df45793f4341af243e5)
(pk 9 28 0x2dc699386b2a3e13fc416772f926c37e3b80b8c6f412697a34bd356e6ed97d7d6ecb6b71dc13e9b71dd6f640a1637c4970ad2c0b76d957a47cacf7ff8693fd60d7bf51341f318e9fa63c3833fb86bfe4fbfcb3e77e27cb677c169c200bbcdceb3bff4c6d293ecab92ffd91e34cfdeee33c98dd6577782d142bba7b80b4dd4b6174d20324c2aff98cea637fda4ce799d19f295cbcf452ce9afaf3010eb48aeef7f1700de707c5e956ec520b7bbccb78421f4a7cfd76e74f25fa2f53b647c6bfc3b90f7f8e6110f7ed2ea8a5b4e9ff3f2c84ec6f3639e4a3f7f18167bdcc92ccdcedfd834ff75a6efb1883e8fbcddf6e13fa56416ebba043645d093ef295f4032da2e77f51657d14945fb81f6c031b82e80dc8935c806cbb6679664255bfe8be6757f91f093b206dc1dc0b4c6a9fd94513ff6c29d5f537599a7bab97988759d2167d8fb49948b7371a8fd5b9d0588447f4c933cb0bf408f145fd9bce02ef10beedcf3b0332d1608933c98c08e1d3efdc032774a084bf5d9771af90848711fd31a57695bbcadf)))))
(br 115
(br 180
(br 143
(pk 6 19 0x1668f5a2b4cb73b7d6040a31c307f943146272336c3afe57a85c4416dd8a515fe8224570bdb609edb4ac282bd8f80beb9f9db1b117025db2bb6c249aca18482cafb45aa3a97)
(br 78
(pk 8 23 0x129399b94273397ccb17ccd71b1ccb5c97acb033b846e5e33afa182cb685d3f63afe50bd5c3310996ee651a43c0d72021becb6c275aa00daad319e993bb8fb6c25aa8c257c416224b03857e7cddb2d848e325bacde8ae688da1a3e7f83649b1b6f06c69efe93484e0ec392cc754817b413b1d72c04162407c25276ce2cab95bc502c27dcc29d137c4236ddd84b2567569d33a80c57da05acb6807946ec0978362c1)
(pk 8 21 0x119bfca8499a5999b1c19ca94a4bec222cdb7cd02053cd12f5058077f497d9384a119fbedb65e973b7df3b7b5640bdf6ed4c84a5e66a3e13adc484ef91ae496df6565b927149f84e24f927e12da567c608db05b346da8f0bc88577a47d633436c2fa84eb22b71fe22fb4ffa84e8c0b21da47405758a606056519cbcb702f6a2c13db47817ecd6e5e3100b64097664c0b94aa5fe004a45d77ea1863fc2f1184bfecd640743812ffaa45995e947fb28bc0659fbe0de1c7fc470bc27edb7f11ebd617be6799646b2442b23e0e9fac8c7acb2ea7f99cebc0c465b938745677658237323b37bfe4eda54836e76f44aeb134910e3f759e7fdf3cf949193301d2623b94310c1c8483640d8d21c95b8ce46c3bb6b256189730db697)))
(br 166
(pk 9 27 0x16ae4ca75d86c422234cfb5d813bea94321b34b65aa5ed129c88938a21b7708e1a2b2474a2f22e5f3cd14323778868851593432b91f71f0d93b9425567784f1f2e60505802ef4badc02fbaa48faeda2ca17412ca671f00df6f348c1ba6cbb46404efb2e9fd999735475d68f793277adde2626124b0b24b2bcd7da7ebd4a185c294d794ee7c8371780ea30cef3bedc544bca896ab7fdfe0d43269671f21f792d948b3a47f523e4443748443f3e4a3b781bc64233f144485bca27f8bd143447db20a9403148ff0d52246e2408270dc972ac96bd4351d244b4fd18485ed16677c272522d31bfa945c2216179dbb343292de9cfb34fb68c294e85d6ed0da60c81636d6e45a9011a7792ec895fb43c899f6ee234ebbf972749ad1096dc0a02d300e08228dde6ee65939f923be0642a52594eee3088d37c84066f42f69935bb75088449caa190d35425a640c9dd962f5)
(br 173
(pk 8 25 0x21cafe2974d6a817bea7177a219302a5f7532e19f2e99a3dd4a447fa4c2f8a2941443997468b6c3643bcd46e45d43f6a39470bacf2ac8cdf31b4f6cd1027efb6ca1a33c191ffee3bc5fa87b1201679188d9aa76b006dc44d6b63446a9e588ff5a7ec72f49c43fd8cdd5379525db1adbe227b8d3b6bb23e677f85e6dbbaf9d6d65d90c814e2dd97c1b97be7b8cdf1adffee79fde8245f2847919beafef3dd74ff59d154fa659cffd12ce6b4994e973cf1a20b9c57db5dcf71df4c93ea26fde1d0db977c58e277fcd6953db44c6f73899e4bb6a8e7d8923ed8df11450124d243a82a70d150b)
(br 96
(pk 9 25 0xab3e42afafed04fbe3452736fc5190be1738c4e55874360e03ab91ba3fa4277d80ef97fc4af8bacdb6584edfc370376eb666abfe55b699f6266592e962d86ccc575a97d9e4db37c2a4cb69044dff59a32e322999d6972de38aefb3af1d189c5e9bb35e8345fdeda11d2822bec72d9be4217bda9cf74b8142198bdc99629d424b8a51477657f84469346fbd80c8a862f4987fe58c9d44608fb5f339ef9ec09a425333bc9cd30cffd52138384e828be26558f2ae1297315f6bed4a7189c87bf91895ae49efbedcbbac2b99bed1b94fd49343688148bd1cbc39f464ff3e43455317fb5586dc6ffc85cd9c3665b6f79f012f19c0acaaa5a573c75ea5f6089bf951cf3e47a7e5a21d75018338dd2e054a5f485e0e76d6e75af8925eee432e6dcc4781da4d789873da444197b9267b68bcd6d1567f8393cdc19d949ddb0d9566b09f691a172b80ea50b)
(pk 9 30 0x1b67cb48f6df51cfbca5388adf29417f67735b1d7a5e97a5f4717f2a4caa3c9aeb272956e2de3ff623f95feea1b7dec7790becceba38be55accdcef85c8fa4958a51b17db9ae8f7196f6a285eb728f37d4eb2951485d0ea287e52a17212c956d62fbeddc5f5e8388fe3e9867dbacbea75116cb7fb38996f5db5937ca53b617486a537cbcbd7d858df82e5ec123c2137d6e52bb61526d9dd2e28efb31c2d14e79399ab2451d1654a6e51ea77b2dc6b6fa3d30666b2345d334e4a08a96e4446688ce174254df76c0c9b95cf905b03ebb221eb7a29a6930459c5e254ab6ab7a1b267b23e6789edcab71de904548a3bb36c8dd0c12eec8c95296516e41192c9918ce7f9354baadef734cdcf68a6f3dc6dd91a4377164bc2f52fd8eb2949d9308e395ca3de592c025d6ed15a6a39dc97ed97a29597ecc709ce7c75a96f5ef8b252acc9e6e1484e47b67d8bf97064c77d8a95c869052e015db6ed6ec7b252c7c22db12eee47905c67c1139048becff4522bd964f2c99452a7bf7c47875475b9f78edf08cf7bb02c45bb7be4d820756f59d158e46f7a1a2a47ced916b1efa1b7d3723e446bfb694db51d6e33ad81)))))
(br 111
(br 166
(pk 8 24 0x3a99f2706e4b27cea4b3f49346f59443d1711d67f7e1e3dfc64619d877b89da3ff08c2f033290d970e2906ec0c0b3629e373befe5818e7fccea9702c0b82a74f3a93e0f84b3f335950dc6ee1879f87c96f330f1f51c8fa7d8192e4f10f94bb3ecccf11b6eeb91f89f359457a4913926bd4ab443565dde2e6bf3e6088a9c53b4209388f05fa26fa33b9ada73f25d819053d724fdc57abf6d07f274823d3ec389fda396a644b4985d549a47e7981778ab67349a76f2588fbd6526c05d20b02d3c77d3e55925e692f6c10668ddcd31f0cefc8246d24f77bcee327e7e1386697f6a5)
(br 180
(pk 8 28 0x4391ad579d05b9f69b03108945eeb206d11189f23465472b9870549da2bf9e1ad7fca75293feeb25c34085da36fe2f00f5129104e0dc818580be44f95c43ed31208bc4a575e8173f14814463e3fe1f3cfb6dc824175bab0eda4324399e9f919a485b2994bc2f6688ef5dc3332a55188cadfcb8c47cc2715e7ec61480c33ac1a1f3ac2d940a63a349433ccc7d40bc0fecda2f0bb258c76a7d9137bef347c2917aba173b89408f1a53f67bd7f28f074af0c27c7496924bb1dd6f347c0444ee258263be28c294a89c27055bbff3f0c64e91d285d60fbcf25c72d871292d250b95ef54a16f049d8182c214f92e4f27e3a2abff8ef32bb6a186a4e9)
(pk 9 26 0x29897bde8fa080b8e9f82ee537cc7465e9bcdb7fc4dcbd52ed0d659b4477bb44fb827c85847989963310fa2caa50d5be6d466d37a7c528c649244fed0f8d179bb44fcdede17a8dc6b290ea3b45eef346f4ff9e0ac0b06e9f21cf336ca8ba8e92d173c49d3178366fa5ff3190c9f14c7cd310ef5f65537de7b454ae37f2da7d8fc66ca5bd1c14f593e6eed4a1639ac439a9a7c6493334fcf2acdc47bc7de98d4ab7fcc60b9f939048d8e0f81f9fb48a88729ef5dcd248e02d0eab3718e0a1726e9f6264dcd7a914b2413cdd27ac9b89f8c56694675493318ef92afd8f97d9b62975956548f9e556ff95c2b94a6b6797b47ca69494123029042c54821165bd34cdc2afb067226791814f2d2697df9a8efff50c4c7577fd3e114dd958cbceb02f1ca2f351f1a9565733cd6468217adda2dd758a6f5ff7dbb937055f678978d42ebdc221f65029560b47cc6579f81)))
(br 109
(br 95
(pk 8 24 0x19a55b7855262917ec5623db986c3bc51145e372370b08e889c8dc6d91f3c8c1de28902c7c9678be7e987e75da38ff0471271bb44007d7526441cf85a281f909d456799aee23b9f1199e699dc8d7d19bf7148a08e25910c747b6df1feebbee1a6dfeba7fb448decc22194575bdf92c74dcbe108a94475ec30038ddeedcf8c440dec161f9fe006dbd13e48cce14749893dcc4ebe88927446f6f9033d9feed8ce45233b644df05817a6b753286175e7a2f1b81073e7b234128e164d2ec9633903d3ca2dcce0aedc164f6107c4ac7770082cf63b8ff48ee8c40fec6fb180477d305bfefb437f24b3d8d96a18a2ce291804488f68b4a5f319341645a89f6c8231dba1884fbd171a2911efdc37e093def9fe3d90adcbe950e8f6cd31a2e5bf)
(br 105
(pk 7 23 0x73cc6a38177884d1efe4ff16aa4d4eea1058847da4ddccf00d4cabfe98efee696fadf6e83e3146e9bb1c1baf5a972e67bdda5335e70baef10c84939a3675f09aee5bc46ed10babe4f61017bedd8b7978614d14dbbdf53885eebe81951)
(br 195
(pk 7 22 0x3ce59c2cdb410baf7d7d3b71466bb9444eb4fa858e777be6fad53fedcf67d979a6edb3d37d19d4961138157a67455aa3796e2e8274a7bd3213bdf75bb04d59d4dc0adb05a4af44ec279f75156ab76931498524cb8220b8d8e05d482d154cb76a244145848a0becee49dbb2ead51482e2e76d1721)
(br 93
(pk 9 26 0x2cfec24970499966120503acc487e637fc0adabd23c9d170cb937a3b493e04bedba0bb345f4c9a69cfc2cdf6db532d25bc10979a2e4547c219c243a2979e2127da68b926076134d36bf9ba8c14bb6033eccd5b8818ce5ebed28b733a4c3ddb82d19bb5fca64f6428b86685a6bdc1786d7a19d55d76efb1049b6e462b0cbd9b4a050f34db7ed9102fb74957f45c864165b9141338842f7769423ee460569852f7dcbbf2dcc245ee4d3d98ebea2093ce517d8544637059262945cee582825036d1b6a3a7defde11bbce51339bbdb148bc33a4cb7a898938b9122fa611a383385e8ba5c81becc6a3dbbb77e2b980c0829087e432e7fdb9169443b9b2266797d24223be46c730a6d9a2e057bb77ec33adcf6afe19f7403db04e548bfa526867012dca5db222fc5dee1499a8cdcccf2fbf0ee46eb1799c9f7b8744261eda883205a2edf)
(br 99
(pk 8 23 0x2f76c1bedb4db8d7d3fe746f02f74db7a05a38dda3bd947afec259d37f3b4ab3bcf48e33811cfbae7d7c5fbf0eb8c05edb5eb972ed8edd9d5f10bb86797b77b679dbe36c16930ce9e1665eef5f24c9e1d37dbb718be42ff02f3fecccf3ce277b37d7f2893ed24e379fde2f939e7dd4dbfeda4dcb9f3b60a128ac54db7a4b82e90935842fa992f109edbb5edf9109cedcea317c5ff39dce34d51)
(br 67
(pk 7 23 0xbc81d1db67caf74c52820b33412a22899a4f6ecdf1e6db97a4ca397ffe79a49bce82d29f2466f93dbb0477be4dc5f56fb771b2e8de8267028d9dbf9e758e553e40436a89976e31bd04ce40c0cbfe6f91028be820471499a0b113cf3a4d24dbbdd34ca22f934d3ddf39be03d74655f976dd532ca95f278ff6f8091df411dd17814df8dcee5b76224980c33d7f)
(br 151
(pk 9 25 0x6fce7c9b6f30cb8a4efdaff8420a6139e129dd2806dd22d334ddcf3afdbe3bfec0b8e0e93449df97fa6296ecdf63b75197e13ed45759dd8e6fa7eef72e0575da397e7508d8466777a2934f27789f39e71fb7405dfd1cbf773efacfbc737ce7cbf34d188845346dcfcee455f80c9b6fb749b0292badf61cff99a61b127d8cffc82105c7f34379ff33885d65fa69f29f97c5f69bbb75f6c719e6df7cd3459d0cf4cb767db7c023380dbaaa51da60b1b8158df27bf1dece17fd944f3c74ae997e440a6e9df474d17edb12bdf12f8d15bac738d08e5fd3204fda89be1df381399e9b4a54448b846777be4c20730939dc9f6380badbaef8df0972e3be3bbd3f0eb8cbf33b756731a559f0ef8afedb7adcb3ef32e275a84932b9a3213ca94ba9d42385df9d9a796edba8ecc4d1bfa67746ef38f3df97e9abe7be032291ee97fbb0473cd79c459dd325cd3257bedd9be51c7e4effdba79917fe211886fd302916fa8cdf84514cd5f40b6f8840addb76370fffbeb02d7e7fe388bba9d2cecf7be6688b76033bd7f0a3caa05148931cda5f44ecf0e82c0b3add0dfc94482fef4c9b37)
(br 39
(pk 7 23 0x110444a8fe716f79e9f9dd1774555993736cbd7ef478ac7bcad2fb1bdba240fcfca3a60196644dbc59cdc4b2937a394432fe75f1474a1177b29442ebce9a09afe7da36102f892fd3085cce253f697ce82e4d0cf9417ccecd6eb761f13749a6520914c51f6ff89510cd7fbceb54422fdcc123fe67f39122bce26bcef3c12556da4c6f6d3e7bcd2d7fb7)
(br 47
(pk 7 20 0x1189e93f38676d9e7ff86703a93f3a190ce5e6e93447684d49c6e0ce19e086d193e43a13e73da196e8a6defcdd2196f881b76fa19c2cf3e94139421018673aeafd03750888670b34dfce54fda53be8dcfe41677dbe4d5f0ce0499da67b23032beb4a5fb751)
(br 167
(pk 8 18 0x2746f9b4daa39ffa7d682dd9786dcee38ffa649ad2b758e2675a57a77c4e63d44e6e4e91e91c9d9f881fd80933811c1926a7e153ba1df274917b7dec49b758e275ebecdf668c712a26d2a8bde89aa264d0cb811cb38bd7a65a7de79453f7fcdf22138d39d256edd63ad35efb76526e79434e75b651e7efb6ecbca39f6676da640b6f9a7a528e33bec8184b957b1910c8df0b17c108197a975bb7dbf)
(pk 9 28 0x24c4d222f01b73dbdf02a48069d2770d1ecdffb75aa2125b4c112379badffb751e0db2ff27a261427dbad853a7fb2d7f7be5b978bb111b48db89b6aa4a5c08eeb0bd136999c9ef7d6a884e191b565edc9ee5c32e01a3bcf5aa21a89823b56a93db9f1bdcbbe45ba8b28066e1d376f4ff27bdf1bc9f34e745e6ebc86e81224f7f201a3886a260880a6daa478673fc48670b0c29305776dd9310b4c0b1292fb6582111080fce05976df5f44eb4fce4d1f64e4679c8b093be6d21b6508b6a6ad5126cf01b5df9cc6fb18867f36577edcddbe86711018842112c36d298ce7b480db82c037bebeb2a065f405be3ce672ff343d99ebb206dd1e727bed2addbdf2a90302b4d04ce9345694774d37d6a8ee420a852655b7227d858931df4c061ef4db9f058840da4ffed29dc0abebaebf8444999c037fc0416bef9e19cbd96fcb704ac38a29a45ff39e02896998e9baf5f6a65c0a1bf29775cc81a5514bf4619a47756a93576930885b4a12644061fe025141ea15322f7be0a90b981cff33caa9d36be5bbb70cb811c0361d5fdff028c488442da55aa21dcc19c8e54816a65c6f5aa679fedf5f52637)))))))))))
(br 112
(pk 5 15 0x2717afa5b652f7ec49c2eb709d9e3b8d6d2cd2e333adba152b14ba4b71b)
(pk 9 39 0x3ce011f8062645627da13d9b0e076a4cb344d913199de142f34b3d23bbe4efb2e45f7c79bb6f465fa3c7f8076956a3807d600e033e49cc4013117456f209f4ff2038697bd72d2f2d10ba43c90d4ddcf1e792513bc0b6f98ca023cfa6a52d9e6be2fe6a84287347f900c5cbdb711792f0d2b302f379597132eb42e311586e39ed22375bd4b13598cca521d6e1aae06b016f54a04b6dd16ddcff79462ccf16d3e473e1748cb301967a5472ac1cfbbde7cab79cb63159c936c9a57463f2ae7f25b978c56645d67178064ef35472acef59c2f370bc8cab13b5d3486e1f3ded2b306ee7937f315bc81c4925a67bed4a87c2b151fe4f3badd0b854ab39edaefc23ffec36bf29c67e1185a6494bdc3f1bc792738a2e668a53bf96297762de297ce26c4909165401921b8a5223bb597dba0db72cca511e16e9df8c07eb0e9e7693733b8175df9a57f8e05cd8e4f7246ea14476069b14a5bc05e714b6a99e5b1109d7ce7adcbc0fb69580454a3ff254d3295ba0a14ab0ed7d8486c7c85c34be2fa271989947ce3ef7de12fb75d65c9841ddec3df91fe2b2f89dded74c244efda06e271b361325f8b985341b7e27e90b)))))))
(br 143
(br 125
(br 115
(br 97
(pk 7 21 0x35bb74e5f59df625a4cd1e113395be7b733ed1965efcbf6f8337c8990cba491a373f9de23ddb06e023389cdf2373c63c23e4afa67ba2e4d39e4998cff3bf4c060cc034dfbccb1328f8373bc6c0467613bd841dee85c8cf277eda380751cd7dbd10ae6739e273fc0e5f26b4da2d289)
(pk 9 39 0x19c77aec6364f6bf35b09041e8dc89c4d63d83dbfee51e3eafe73d6a152e8a2633819c87ddb1cdf56f0791f2c361a21ece631f279d2b70bda3cdbb99d6dfd18c3bed857e73fbca3e947ec8f2238b9f2a3adc228739e630d8ba3ddec870d8bbd282cbba62dcf6afe446723319df66b4a391f6c0b0316e0505e5ace4d4576f44d2da68d6d38d133c8861ecbb6b903de45c44f24f59ae436bf8458c87187b221d8c9edab969f9e33fec5eb3cb247497e69f9e231411272b81c36d276f4d734e6fe699243a33bc68f57f24ce79385d0d95c1bad5cb4c23a246d28642922f5acd1aa7b8dbee439ef5a73da502b96993c48c3f9e0d579ed35fb0f79471b1c74a3cfef12dcf9efa4ef4f19c1e77bcfed94711630182243a6c366697cf2f68a0d6308ed52e88403a611fb08d39a546122ef4926d175d2780632e0bb05ddadf0ced31282eb3dde40a9ccd1097cb989aa7178088dfb62b517bd7af2ce7b2268f80a685d1249824cdafe77aed7229cbcf47892de114cf3d8089ef1a04810f147dac6462cc0e92b4ceff))
(pk 9 27 0x6b26b189bf646ef4d90b81cafee3c84e92ced29f0b57f0f3eed7311010cfb6180f4d318d51ee7bfdb76465709693dd3e67678030580a6ccf1a3ddb5d64dd68064b0b02d8c044d1aafe43f9e3cb692caeef015f86c9f695cc6e2f308f20bd22156f6e6c3abfa19b4ce439261a63351ee4d7953bce0f99ee5c870dbac5eadd3134c6b9436ed37a53cf36fb84ef25723691e74c5effbade726c1134d38b9eedc268c6ad338069b532daf3d470d688d4f62de020f21c9345dadbb79c5eff1bbda827d8eb0eb398c7f2363b4ec85709be7ad4dc379633bfe3beb7690f4a2b6f5fe8a6d8269ede05b6f9e6d4f9ff3fe4e7f86f4845adf383de58cf7e6953c5c276956d92b5360b3f8ae86b3aca9cefb4a0b180eef1e7ad864d36a7c93646b668cf828abf3681c66c659d3853c29fed5adccff01da6f93c1e716e9ad1416b9134030115c2c971aabf964ae9edd63047d91ab7337ce20f6eabf9ad149a1bef29de4dd1235e96389fff3445eddbad646aee581c8757f31b1e6da647db))
(br 117
(br 151
(pk 8 28 0x6e88a3711a6efb04f9aff3ed47f57240d36c24b93c9f14ff69b4ff694fef9fa03f775d2acd3f38f3bc5fa34570fafc0433844667bfe94ecf8ff660cfee746d9fa8f2e7733ec8f013cdbb04feefe237fb9b1f647bcf7c779c02f3bf03dd6c2cbad293efb2abcec75fa31fb1bafc031a334f37b8963afddca74f01937f6ebe4db79c9e9d2ba032d60f28b1ca7fd2195fa0be99b40434fdefa385984ae775ba32afe3fa8e074dc9e0f5fb197e75859c495fb7e944055fc7f638ffd39ee0bfd0bb46ffbde77a89df3f3adfb2a27e6cfd0244bf63bb9ba05fdbcefd6e7371e6162727ccd47649b93712a779)
(br 115
(br 118
(pk 7 20 0x2bfa30f5915ef43f35273e7cb2934344ef44dd740f21c919acd3a1a43affde77a5995ac57a3845ccfbc85d1b1313891ec7b274a92e6fe7f1799e32edcef92519f275d9b86b1c880e0fc9d5604c92a0e7f6d6dea3af5b988f009cfab89c27cd)
(pk 9 31 0x3348dc2f07f7910886ee6ff82217b4b90dafe6dc2598bda22701123fc164f4d0cd7bae49a55c5cd1eaa43ac21f8aa59bf651edcc8b93e53760f5f9952eb75521a4f695d749a8cf76d7dde85422722c62bbac4212b3ca223b76e7d5fc23339aece017875751dff6d0906ee11defbf867498bda6cab90d976030c270e9c44dc217bdc33ab9e5d7ffb2cc2c36ccf673ed184628b7fb23c7088781e07e133cf69bb586bc2a23ecef996ae77a69143c4d6305d8c91de8f1058da7221aa668a4e201b1da621269561a2ec049b0c674529ccf0d5b39670b02a41c4a4d2adfef3c7b97bd81a47294e2f11eba6d0f03d89a199ed62bffc0f02d5d3c078da30cfda07f7bdf03eb78bda6110da759c9ef703a5872c4f5703d1aceca6a7cd1389e4bb6f59defb4a3fd5c341c78aadf6232afb448424bbac334fbf9229d9e1a4b80954a9cf96d14db8444f370e8c66d82f08da292324e263d1c55de918443c11b7bf22e0b6515c6909f60201479328e01476706a7d9))
(pk 9 25 0x1b49a02599189d8e67d7a9f81c04ce7dbc5de45da794cb47067f7226e7db674a71a01ccfa6b4fce7d93eca461af3cd8f2fb3ef686b2b18794d1e49fb90ab86ae7b83f689a9318d24ce3fc9ba600ccaff8b87f1e5ed18f777bc86db584880f4303fdd9a577f83e9212ef27cce26bbc8973a2a65da67b59ca34e2e6183c6a90d940f2addd676eddeda43d3d2836344692db7e013cc8919b42bf98ce1f6623d34fcf707cda8e51fbc573caf58cf34f2eb2b88e536ace5186129193eda1d4dd8edd7db8d7aee27cee296ec77da22d37590e4df9d6d35389d9e27cca87f6da02790391712574fd5629facf2ef0d88918453e342dac5730ef3cfc966ef2a6ca71b64226b6e62b7b5a6ace35892e5dc8d1bbcfe787b3fdde9a21a6b4cce1abf79edddb8ae79d0deeddbcf0b656d07c5778c571525eaac55b583cdb08ef4745385939c486a7eb09c1e2ba36d79e773be6d8cde41279bce71bd99e8cf30f9cbb2b7612bd51eda1f825b7bc0b13b0ef709c7ebd36e1779841e1c90170c5e138927efc77cbdc227758fe6d3ce9724e23ddfd915d4e59bd634f)))
(br 115
(br 97
(br 152
(pk 8 21 0xf905093c4a5de1c1b89c8709e969b846cb1b4c1f31fc398d8991f6d83727e62444c58474f3c7dc9fc2e2789ec6362ce3e634b8c68fa179b0f6ae022769e503d914ff0e6b59fad3711e06c916548df064ff6e66391eb34dcaf0b8b38cd4383fac44ff03a2d39678466e260157330e3659d8764c4ed13db8cff2cc959e335873e53fbcc74d9962547cdcfcf4dcd4e576d4e63d910e6277e261d01e83de4ef219e4f57217073c890b2be478e9d0a4dfe9facb3c61d6ecb3b5b088d3c9dbf119ac8a2c3)
(pk 9 29 0x17d2a25c9466ade2e64b874cb3340fc9f5becebddb68cd1a847b097ad669e65d6b0a4cd5f37f117da2fbe13a341bf3c8058ef7d04972799e468a72f6717306e5f7dc904a976a4cb24dee01465f68a8e77afc0304da63eb019fb11272bde8224f3704a42465edc64f35a0b268a79f671763a5f8780dc8be427bd0126ef27dc920bbb6b39d77adf1fe5eafd8c364f6d639478374fe8e11e11e93113d894be2116f2b9b441fde1bfdb45d33ad67412792ebf3fcf28cd322f47112331a3e69e1c85d2c4f1b4de59d13ad6bd493c9be1749727b76dcc864bf294519b671159861d6e34aa7e1bce9adefbbdb9b1d7aca90ba67897649e7b1176ca257a712cab3e423d2a132ab12e32ca4bed06e3e3b7f61b22a3918018da789b46ef7d80c2e59c1c4b92a697ef6a8e1b20ba7a19cb1562ad2d19269cf7c4950727e36144c8a8e024b8cd8f084f2b95d1893707f72cbed6a4fbc22cc1c9ca259d9cbfd29b7288d7abf7be82a762655b689d2e2bbc89))
(br 105
(pk 9 33 0x38bc807ed14c9ceaf48719e4266afc174c39a7b5de5bc24f275a1cd1b3af8055d7216f3274f8e32642b959d0c822bb2e6284bad73b73fcbcb968814045cc47852976fe4ddc4927913a3118969446ff38e292ac7223c8e916f5f61fcffbf00db94e59d7e75a75fc9a15d3b8706e9b7fd2b8ec98753738bbdc6779388c6d7afb679cb81c5e247f85dd285f7e47c26dc9f8af1f5bbbfac67add7e9703570e1774c8fa7ed26b3195f68d6b381339a67d8977e512e2fdba9d44292496e1bbfd6721902b26bfc214972715d98c9a06a99c06ca9e5f8cf2f8a447f1da6355d74972ce4a0564cc6d2bf3f91fb723e1b8afa50b7574aefb7cb2630ef9f7c7f5fa481467eecd1e790226ed10f84bd4fb21351f61029474cbf0dc6ee4ace04f25fab9f669938f206f45ddc9668f95c1c59cca9dfdffeb06e559e43f02a7e2564c9e8a77df9fc61fbff91255dcf09c07c2c642e25d21fc8fabb0a7e957197af2ffafc4e8c0964afc9ac9f962acbcefca4f24abb0923fd80ea2da26a9)
(br 89
(pk 8 32 0x22d2710baf6289814e786ddeca1a1223eef0d86b4b284bdb4a439d7bb0d58b9a7b5154ba21f731ec6ff5fbe2d57b2ef8c5d97303eb7b9768a089f87945cba543a8fa6ebd7d9c47f59c2297689bbedb286b4a0d91be22d611cba37fbd417d86f8ba092cebb65463e41c2575911f24e1a0d84bbdcf920f65ebd93ef967a388fb659dad9e30fde63e95521169ed98767c2e8748d96dc57f23ef95f89d17f72a9ca23d3626cba4b8f6873bc686c43e9425a4063b7de1b696d0912e0345d34925e8ddc932d14886ea52a1f8744a4ba741fbbc9c5de992713198ae4b7fd66cb8e42f471ee450749375e8e7c942e19f78909c0e07dea379)
(br 111
(pk 6 18 0xef1cfc392cf1ef19fee0f3f87feba0d5d29e5a5b63ef357e920640af7d375eb760f7bbef28da1aa4bd16949c27599ef65122d3)
(pk 9 33 0x6903d5cf2115d9269b3cd316e653f6c22361a8f865c5701e5bc4bcf0d807de53807a63fcce7bb18b7f3c970cbbdf10ef2098b91701d9b69b576c23bc2567ee4f051e5226bf0b7c4730f1f11988eb01a597e44465c79b1768f0878bb35ec8be4c12cf10ec3b0f08e1147c73c4cd87b8b8be03028d83657a38bff3d040a342de0066bf3d9eb749ae4b321cbe6375b68444db79cf9df7e8cb6ab887311cf094a8996e623da5930c44ca351e3e08f7b0ba5fe11c03d0ef221d7c672eedc43bddff02a44c7bc7e2380a00c491a8e962baac929e23e6df9a558470e88ea3b4b3c5f47e6c0184a3e498d2dd6a99b72ffca45db434f92e5b5a60775d46e24cf47d4e048b7a1c0a2bc5d3f25a8e73d1f2eccfef3282380349837a4c69a21c23c07a097c4e4b0d9fccf2495bdee748e506e21f0a9ccac6d3691aa49539d6f2638a0cf23c24df14ab7a081917def4e5edcfabfb4a439354c9d645a7ed814865efa0b9ac3580d175397c3a2f26bdf6688ced99f4e123efb6b70900ecfc729e6e33de7de9ad7c57ff737f359fda5b6484a4d5fa5cda3c6df09119f67d112e175eeda2f61cbd792fbecaeeb51)))))
(br 151
(pk 7 26 0x970298738c8847a1fec9cdf51dde57da11f3c04226a7da313d39be510e935ee5759372e2910adf4cddf59c5ba13bac9765d7be42f2a464d5bdf88cc69e2ba66bb89f02efd7c53ed69be2a5d5f8d40c9c4daeedd9193cbc46232bdf97e4644e2ff9fcf236e1d211e39732fec9cf24b9dcdf31b4afa571fe6e02c8b4aaa52a75d9ce20fa99289ec04f73526937775b8bd7efbc7)
(br 163
(pk 8 26 0x28e51da49f2b98cc33f0b0f9bf3503c4fb997ef75e829c46daf5dcf7389781724dfc9f9393e8c2c8df10e86903138d4cf10adc522f38a09e5a41b84fe167c28fa08370b27ce2dbc7f3cfef97ecd2fd25b79a8bcf2631aa2ad970d6bf813a7ef435bf12f0adce2774159749ca02cf3f2f793eff8160a24f79c466f245d8c7fd1f77956fe7e029e51a1c07858fe7b179c69c4fc85a7f0ca76d11ab9c547437f279e3f4fc82c6dbc46bd791e53f87)
(pk 8 31 0x790140f12edcf8583205f5081f932ffb8226b170196f985f60d423cd49f697791c2cbadd7fe2fbb0571762fb7844bf688b87bec5f4ba029efeed9e3cd7f36c6e313bf1e57acb13bee09e736ce5c9ccb0d3c8ae06d50531727e446a887328bd04d5d74f3e786de3319e4053f32d8e87197477706af28c0b860476c5d2435e70ae9f30ed0d3df4c2c30fb77754b4823bb7957f1e5e78dc438d77310eee01375de187b0b47ae64d22e9532e9c773ec9733d2423ddc2d5fd6a8fbdda372e8238cf24bb2260f3d82eeed9744fc2da4fe6a0267b5cd5ffdf1a4d41aeef680ad533d1b895ae64443c3209dcbb57f79ccd5aa22e5fcf3ed2b4fa5185f6c7539189f4b859dc3b858d7fcf257436de2f255173f9844f049b672f5bb7d9be22b39186a9facca0ec169b7))))))
(br 115
(br 167
(br 152
(br 174
(pk 7 25 0x5277b7ccdc732c445714bb8e6ff783f52942f3e12dcb8974ed1318c4e7887ad25d7865b988cdc659ecefefe6383c7e397ca953947b7f2a17864cfb32e432dcc3f37d071301e3e0dcc6b9598c45a55a17eb539bf9edd42a7577501d72cf21f9bee5d05e192f0f677ca85e1959dfcdfdad372718e66dff485b2fbf0678e2ddf83b3371c162917ea5bb07a0b1377)
(br 164
(pk 7 26 0xa712e74c77c87a1c24b386dd9a57f8bcf691cee3e41e44f3edb68f784b3f2e8f63244d36661983cf6224e19eea575191886cf2d4e395de58bd9f0384a110f63e91b66b51e2dc25332267b13dfcb600e9fb2a0ddb59c7577521978f2f63e7adbb72e0f59b134d98c4ecb)
(pk 9 27 0x33f7188494e4e1974d86c8726c8f8352dd69b334a112ddf19f3b1130eeb7baddf21bef0f2cf8486cf98319f1391f187b3f7be44ebc8fc7cbb86e18f77599e12667a3e3285c629420fc8f6a43695f88cf1dfd484a6c368c996dd9619e5999a2ecf9dfd73f087334305a7e77c7cf58f28fadc44969f9df6fd90db164cdbfded1434fc3665a57a98e6dbfe8fb136987e1a1b3bdf204ba5ef0dacb9660dc312df2779f9a6b2e11ed1f89887de767f2b706bfc7fd4219885e2fd428ca0c03059560dc362419b1305a509be5426df786d2be5867d71f252cc3df12de950d549611d28473e9b96dbd65cef1fbfe633bcc41b86d2a113232ea12eb658d1ec4c24b54ee6fa1e3950a0c3667abdf84e25034793b73bf28fea115dc7e473e665f5232ddf2fdbe32e9c65bcade3731d508af5484eaa58c25dfacccf95dcba9cefb521bde73c1c7c448757fa190e9f9a76fd427723e113bf31fcb1d44bc85749cae1bc4dff39e51e3ff7f3bed4e91952da94163837d2cae678add72259dbabdc1fc317e96dbef09496dbcf1d1330388f4abfe658437ce3a23a540e659875421e26665a598cbfc4d5c539dfc739e3e5d7def29b27e6d92cc44b1b6915)))
(br 173
(pk 9 28 0x2f06c270cecf371dc270defe190d761a0d51509489a3e784632108e7787a668bd837891ff0d8779e7622f9478c7cfb3108aed89a9cfbea6de3f10e4e38c1adc76d3057a66fe5426319fda0cff1fe24315736f5863ecc3df8496cf656158d8cfd970955d3eddf259f64c9247e0ff133cfc66a933e0f0d9e425ff0bc760b092b76ce27b2ba5b3dd65fad67132a7273ec4fcb8b555c4393fc4fb09cad254e662a9fb9b96e18fdca9174ae3879eb15b36d87bc5c472afc9ef193e40e73da4f110fa2d36060d56886c62678f1655f942ed27933c491ffe4d33fcf2c3b9e59e7e19d3509548cbbac31944bd94753b285886675d8ff2370bed875e26fb42e78a32c76933fdcec2134417db69954e53b8bd170d5772c439c40ef76389970d5772cb66b68f2ed819d444ce6896f34df2117b035744f643b4c19c96ffcac0c4824efcf2cdf6942da17beefc51f370a9285f78e3ab464b4c7623cbf271a3f0e153cfb9f12b34c1212e9d989cef8db2f1599ab980b438fff71bde3693a558eeb02c6c316fe13ed0dfd9ef0b892561e1384fbf83919198ac497b473ae8343fbc122b69aac05c341811c32e0a157f039de243594f722a380ec3e88443f0dc371f9b)
(br 160
(pk 6 22 0x1986d9f03e9b1cf6b397e1ef2cb76681ff106f6f31c56cb72ed482bbf6d6b0678eef8efc7a70ae1b6dd34395197373cf221182bd)
(br 180
(pk 9 27 0xb6b72dfb65ec719e11319e4790c36ebfc82ca3c11deb74fccb7db76c786574116f5a0b88fff30613d5233b4a072586d348781811d5fda66f869178375154f5fb96eea8fe8893de27698226a38d6ae86d7ad22b19d04df4180c3b115bb3c5a03bcb51c8700e327b8cf9a5269384a67de77c2e3cbb33e5a631fb1a5b3d2696f4ca3bb2c32b2199c7b9d90e66e06044e0cd300fa8765a32c33c74947d478cbfc6260e4b41bdc5a82ea1b0b1251c478ceeb3e50c2b0dbe22cfa85f64e24b3f2c447f8d0afbc1b04572d2cd3f7be8222eb168c4349af2c37da097bba8bd2f3f975096e882d23e59dcfbca08fda0d3f5b9dcce4189e0906f919587447259d4b5fe23f4cb776cb725a382de478ae24ecd175b3b78ee33976bd15ba8df1c5d42c703ad567852d63ad1c48580b52eb35a3cc775c116a993dd54adc48e42777b893af0361cd1e5cd93b04f9409439dacbabada7fc8163b594a8cd6f8d7a2a3b1dbb7542e82bd2dee63fc7fd9a54b62919dbb4116976778efdcf77cb5cd81ac9784e0d43473efac11316bcb3af1ccd37329096084e33dbf7a5b9fe942da33dd9ded647cf)
(br 96
(pk 9 27 0x1952dfd4c9fe4dc941b83fad058ed29e4cf31d44967b15f68a23b2d26e6a6cbe89d7066d1b2ce920e5b99edba47bc92b0c45598e67eccf16060e0ed945a6fd980659bee476fe33ef31ccbd20ec5bee3fe1a0dc8f7a74b2cc6707a683fdf25983fbb4da466b763c7cea13dd0cf64d69a0c522d2ae6e827790faef7f91dff68326e0e86dad2bd2cbe53b64205d7fd117a62789341e330a64925b682b32b270d3eb3cbfb53efe7730cadc1ba47410b7f7cb8df6db49de750c929fec45ff599b625412704ff62b7f2479fc9f7b46c5715b3e13894e282b710accb6a77f3f11a64857fc86d8989df6cb1cbbbe48944e2b33e91df136d4e66759191cf77f5919a7fb0afd6fbbd691b7b9e4e77ff24a108f7c5c275e879f657128d81e797eecad3659deee2d927bd06db9b9783b92dd9beda2d25b44a2679ad195ba08ad8e0dc1844cc72ccccdf3ba0956ffbad0b9a56cae942c4c5747)
(pk 9 26 0x369ee4a088f7db28ec034a96e75c1ea5064d0d92cdfdcba547cb2c2c4bf665fe4665941bb64187e39c40b8275c9033acecfa75c8c436d2cafe56e82f5fc8368b59d63e5b594bd6c16f5251e8fd3964274dccdf62b927dbb9142fb253eedc64d9f37ccb690dbcf94e8f9974cde97a7712b88ef894f236adcdcf978f93a6ed60efdeb97599b64e94233752f7af1e1944921beff6d3896d064e793efa843d653b59c7e5377b09cbf216254aadcee82bd2e5061b2ecf65e51e4b00637c2cff7c9effc944b9e99ee510549071f75d17309cfb86775e95cbc2f4392c5aea0b41710ef651d368f0f728978ec670d26d3f961bfa3f0cff05092c5e6fb765ea5566e5dd6f62def45a0b19acc5d0f9bd19acddeae64323e16d673dff2731ddc19e986e37e099a511dd1ceb00328e68b7c2dd6331ecbc01ff25b0b66e73cd7a6698ce49399a51044de58efcf11))))))
(br 151
(br 164
(pk 8 24 0x67c666fe51e163c93b4b1ceacb27466dfcdd93874971e494cb10b26e300db8a4710f2df1c6daba4792c4e23fbd170db0e21318fedad2d305b1c972edd4b46b349fc3508855132ba68e23df1bec5e1ddcc9d8a4e875a466ee569ee5e7588f0eb970b3edec152761db6c2e7c6513dcfe558a21e5bb189f9fe0c1d9fe4ee25b8cd6bc7691d78eee6d13c51b697a705a2f0211e7653a8d9)
(br 118
(pk 0 0 0x0)
(br 166
(pk 8 22 0x47dbfa8e8f99a597f71c6cd4bda4a83a0d0b86c2c236e6daa453a3e44ee6d83cd37f94ecd4d2292844211df8a7d89e9d470fe8cae6162f2ceeec9adc1fd47db69dd34190ab252e5a9da46db4efe658fe46d49f19572e0b78082c8aceddb970ff4e4e13b89dc2725b596f1fb224c9513d96ed14870a93bdb65581c1e9d08c4e44c61614b8a5cf8adc0b29455983c8c377e389188f5f84b4e9e6880b4d6e73c93453450e778942e07072fbd2a477e14c18058cd3d27dd91fe16694b9153c2bbdefb23539df29c9ce7f52d)
(br 152
(pk 8 25 0x37f226b3e3d635e393c57b74639628aba6a48f8c23fdf3ac4a6272a065a52792eb7a712e358871d4e6653adc534cb9d62a4c77525a74363961cb33278956e1e7ba9c1e6379f3d99e1f8952acb37f358e8689ab93bdedb09b8e0b319b6575bf93866ab19a2936c5ee32addcb727996e375b7f1df68f58a7590e5a164b7cb3479644e7b5322fef28f3dff92177fc16956389d65d1f1a3d5d185a69d9976052be904887d2635970fcaeef0589d34135a0784a546f935d424e1b03b491a291bf)
(br 180
(pk 9 25 0x21c9b963b69845bfde95759be68988f34bf6daff9a6368a4befe165695aae8d42779de87c4c27b2e08f7bfe8f95d2a3f0873b96df274519d191898c36957be4aab9961fd1cef3bc0978d29383895dbf4acc45438083976600d2adf2b9960168a3ec7d3a60099fbe178e83aa3c438f6048f00b6f0382dd47793e9f586989c8f0d43fd8a386b44c16f7c5ed149805a6ebb217bdf6d11e1f95dd75a5a09d81ab4168f96bdf0b48f2dd96dbcad47c1627e96de0e553f61a35a3b0596bf963bdf19bec8745c0a4d2ad3a23d669da05ab807dc486fe3868984a1f7f64cae2f46693ec2d272b91a744bfe01f70b4760c12461a3110b768a3b3da0d1f32c4aeb2cfdc698b9ed26814344a07c57fc628f8ed06f72728eea6deb3dbdc2c0b01b237c8c7451dbe21c8f552577da3e7c849c7d7de4b83613891a3da6b3188870e5992826bf9ff090dc2fb71bf190374b9768f9d487fe55adb2b)
(pk 8 25 0x2c963b41815a21b0102c2c96478ed14cf3689419e2b70aca50e047b44573a334485ad55b824a7cb0492d079740d847ce9442d2ab54276bf7005d45616b72e60d11e466ce444aefe33698adc6124a8db1d5c126ec9cbb689e22bb7c96c7752f00a06e160d8106cad8eea77e77df34d340182680c9c4a0d9756a9760b029f2c9d51345cbb61dbe637504a4c957551e5a0d8a6675df4602f4dc669aadb78a5665728f32c6646252a10ee543ac7a712aae258ce7bd9859a6ab237d114f67d423cf92d3ab6a7eb3778136b0ec677b7f61cac5116a9c521a4b475a08b6c56f5a9cab32dc69547cc6da4ee5c95c7288968c0b6fd9))))))
(br 175
(br 118
(pk 8 28 0xf607913bea3a549b81e51dec499a0b418b39b9128eef938d33751e334469c19a7b41de93a33dd44930c2a4e36f88f83c9d2a33c731332a6e250c1a8c37f8fb8ef5a3ce377ce3c72d8ce74230f19a1937d291c9b928b78758e2b4a9453a1b86fad875248c7f968a8a732a76ab95fcd1fde77a88570f32c541ddcd942703c5519255649875a07bb814a17ad0f4dd8e56ede5100aad0d1b854dfb21ef87a0a0e49ed6e2ce22127b41a194f598ecd128752f3e5cb7c46667f76638fd3a639381eeb9b866dfdffd233f23867ecf2a37d375976de957fd4eeb3d81e4494336fe6a6554492ee67d6e77d3a575747acc0ed229c74dd284f6b2edbdff28f6fec4c445af8a09cf188a8663a7f)
(br 163
(pk 7 19 0x4ebd8cd3fb8d844e3dc975d014a421a73de0b8872d595751ce5dc4661fe7e1d15d3fda14a08b49a8fb2eb4797eee2b8063f8aedfef30cd893ee58687fb2230e7e6f28df5393f332bb18253a56164947ccf0e8fe1509d181b4933df85486705dead537d1b87fca65ad4ec3147a9c0adcd72208fe27169098d0ed20d428c432528f8aebf21c521eb5466c383)
(br 100
(pk 8 25 0x8a18842765120f2899a432ddc8561633f964977027ecae3328f61c279b88919cf84e2d68f5904a4c1cf88cac9f4cdf0249e8e152f43a092b0ee520f417c5c7240dd184e861d9509cd1f8702c0b13472588df9648fad9eca26f83c1615a730ee35f94e232b654938b393fd9e25b02d2d370ace8cfa9d3a3351d7e955e9677fc9c96430190deeb91cb41417cba06f6edbc46e5d2aa24e85bd192c086692ef227c4d24e2709d74054e12019ecd3016de01127b26bcf41711a8807171a3173474c874324ee4c2125a21c266c341a77d3910c0ccf0c1e1a669ed96746c51e9ce37a3c882ebe4a716a4f5afc1aca9fa30107ebf1d29e740baaeca241525fabc3ad)
(br 73
(br 226
(pk 7 17 0x6694c913892bbf6ec43e102dbb46148a8467fa702c672d0af0c5a031f16ab51bac3a13fd8ac2b2a719f1bf75bed245489bcadf13f273bd0cc7841394929869c151d0a911f272b37f730fe7ddf8ac2a4e2ad77016dccb66e5aaa751c9b9499a72e4671656e75a1fdcbe5d0f1df47ca7c23311caa0d8732c561d75a6efb51)
(pk 9 21 0x2b0170eb9f4fd2404ef2215d9a332e1f2456830449b1f27136b7521121924d4baa64295aacd1aa079690d7a432b6320d0cf75a22cd0fe169b0d5e92d722b0ac742b02158074ce532a45685919ed0c88f191f492e5954721c9aade9f82d9755a1fa657f04f061e225b09699719ee9c2daf41e865dc17346e37796c2a58e2d7d8ad7aa21fccd32dfa749d2b13a9c2555c9b7f5a56994543cad0279e5a43090548a9cf60306696543268ad442107ba8496d2029b568a59774edce2c732c527bdfc9d1549231beee5b6e649ad139bf8742b2711e395d21ff2ad10c9bfd6772ce4df97e442190cfb9df92547934dcd56a650cbfdd98eee0ef96532459a37d5b4e7b8562cc4c3338159496197119fcf9f8709f970df0b9d3df6f2691be99940856dbc520726a9c130c345d8f8e33fbdcab31b4b0319c16a38ac9a02a224c2e8ced25acf))
(br 64
(pk 9 25 0x56f7b44b38fa190e7504f68332c8341bf6de149588c4ae5d8e23bf538acbf77276f4a727147affec3fa6f3f08e7e961e7b3505d65d7e162902c33d33a67b2fc898ea24dd6c5a4302012bef02d49f7acd1c47d6c4602b3a6233fa8eb332db7cd8cd114fd72bf32ec32accb6de475bd619847ed7a64e1a6edcc7593ae4b64b28a0c628fa7ec98fe65815b7d384e56c61f13fa4a351c92569f854938e27434dffc228666a3ead53917ef19c1741c5a360f93f8595af68f89c1fd45efb767b22bf21c022891a3847285f858ff1f462695aef17313d3e06164ff81b298e4644a3b4c0b73e7b6f89a510185a6f945eeb63b9df646711f50967e59bed10ff943f86e1fc4f3626838675338195ccbf0249f7c03473d1e05dfd6c321ab56e78a8eae7db9f3d85404b73a0b4929e3e7f5ebec04a727244c02c69d21d477f2532f5a49bf29cf75fbe4ac03c95fffc4307156523eb38a565da63fb6f21ccb7f2229fab43fd39e24b0abfe51aa446d34e96656fe5470acd9a256a4d5cf9343f2d016a205b7c33a323e55c32b7df89aaef818bacf)
(pk 9 24 0x6ff79b782ab42b55887b29f90ffe2bdc81736273bff92179d16833a1d6e4d45db7a7e03061889cb6175176deb97f2a3ab42485c08d17eab00d7249bcf4ea0b8b4cd77a0ca21a0b1fe3e0cd0b01ef47c0ab9094b00249897d85a0c871713a7e0ce1aad124b57217ef47d73ee4eb6f01590fee3867a3eb4fb516324956511732dab48c25490f319a92709fed2a4415df8b4253a53e115c5b06613bed4aca9c89f13e37e2afb1de5b3703c025a0ac3ad3bccb8544d34b0451b8c46965953938af7e61834dcfe0a54f241e7781c9d05ccd51cbd138b4c77e4b5b855c3ad20ded7fd42fe4cd7dbcb6de788b61b92c5aa73be49836f8bda733ccd25ce81e8691d2ae312adcf67f09c7fb224929bebf1733d99e6a43c89f1512fd952dbd3a5b0a971ab47f3c4a3cefbbd4f3f1a992e5ca226456957daf53abf4fd181e7d956a25c81655931cdfaea9))))))
(br 155
(br 111
(pk 7 21 0x4af6f7c0276fb31be3d61a75fd846b41b8769769017ab68f64f7e1359ead10b760f11dcc37e09dc52213883d7f25d6044e3b6e6e33890e770eb684526cd5417dd9c13d9d7e928c23924999aa39ec4282fbc9804eba5c226d1f02a3b491af5de01771124bc88476db0ca3a18048bedb66e4f)
(br 166
(pk 6 13 0x1b9968786a5fdf418c9a5cecf63de0d3c779dc3c35b999c5b56db91442497fb3424ede8e06c901249d8ce7b0859a8311e47bf89e78c32b434677bf5)
(br 191
(pk 8 21 0x19c8f7bf7e4f0ed05fdcf77b17887830295a12023401ade5c124193a6de4338eca47b7b910ac5e8302935a55b2b444b6218a0d1dc117aef6d2b413c8b4bb36c52f48a4c66af5dc6f96dc68a37c685d14934bb028bc932cee3032daf7d7e870356d7a2f029264422676e62db8d15182506f7234f92090b7ee76ea24dd4060d57b12714c89de9760277b916722273bb737197b6e23c2775ada7f37)
(pk 9 30 0x4958da5cceb6790c815063dc4bd677245b75d1c77ea7196c3ac9b6a8e77699b88f0a4b68af20f93b756884b5a6a619c649de4785b452b61db5d40ad117a1a32237e16c8cdc79f6712a0a0ceef2158939393274457a2dedcfb4add926f89dd159a42086f57e3b17bd842929e0ce37cedd6490e4d2b5dfec921e4ffd136fdb26ea452dbed7e67b26055a21d5c772b6e7c67418ec682619d53f7308f6de0840686791ff249aaea8f9a23547b9ba0894190c17c95b3b21ba976ee1dfd8240dc844b68a338ed5a8fa31f647b732ec52f3d7a4b6de4f37c8724c8cda33c9301c31021bbf2fee57a464f86bf9d532e712dbec36d28ae9361c9e475fd368282e4ec52fdf61bef37c341b6d45d0e3e58cacf656e895b37344050c21b92311e292dbc81a49d7f831de9a021adbc1b89d3f2341a3e633bb717e76834dd25048db98293b49832e45f63feb4bb2b781752d))))
(br 163
(br 105
(pk 6 17 0x16eb3254c9dd3ba6570e8865a6164efbe2774c5401adef4d3b90bd776ece20a5de490a75948c4842150e8bc8d7eb62cdf8b6ee7f16eef5a6556c5)
(br 113
(pk 6 22 0x36c529b5ca743a758ac4a754e0f1d3be252ff8c27f0ca0fc97b84bf9f8a484bd5fa32e6d530ad986085a7f118a81e3fe4f86481b439a56edc10e25848416a72d86a918d)
(pk 9 23 0x54bd4eb0bfc4e1279492745231496c9d1508deefc07c26d38fcc92b69c3c219373ad7fa740a1ff7abf37d265c80d95229f3c5e868a4b6c246a74ebdd32228febb2f41a4203148037b4eb340f3df19b7a0382e5bc11b66684395a6ee0d048696fef8b7abfb4a4b9bed35680714f62d53b3c21f2cd290e0921cee9205538fe9d38b35d7504b62de671ecea1061ea101b7cbd91dec3a2d1587b2e80b4e3fd6de59e5b3c7b9d19eee82f7fdd641a158795c3383efc0f0dc5e87a305608ca292138a0f9e770ea17961e68fbf3f95a274fcdb6edc6331ff13038943aad3341130f3fbcb28f71af506fc8c8252a72fdc514efd6095391ab4251387c92471c447f78cd94ee07c50cfdf29d186687cff09858739e5d9e2312b85407c1613c4ae5d9fc46eea73cf9279f7a12636b5a61fe6cbd5fa0a9da7d6c93624c3c1a25a1c6d87bbab466d3919ec49869df1399e66a0ab7a1910e27337cb085a3c33ccee219f974c82e7779666a0856cff79d0b1942349159e2935c8799eff124ae0528f12a89908ff439e48fd38052d8a52714094949d68035c8a7df59412f)))
(br 193
(pk 0 0 0x0)
(br 179
(br 111
(br 121
(pk 6 16 0x2e5bea3867b7cad4e5fcfc5e27699d69afb616929edc553dfb988f9fc5e27612bafdb9b4adc968c05b3d9371895f6c2dcdefbdc52b7690862fbb)
(pk 9 27 0xba51fcf3c44edcdd467028efa391a6b76cf65d0fe4d3e4675ebdc43b4aea0af9ef2c0a0487e55cfa9c1e443fa4cbf8b9bb303570ff3f59710804ac024e16754673eaea6447b1db9adcef9f8e5b2ea55473c89cb710958469d9e8b8cb9d42fc84df5baf59ea70791dbca3919a70313693942dfca2ea7d30059ff610e469204e225c12fd665e068dfdf6f8161e63909bb8b8c70b2720bdba9df7931242f089ac70541e93751386f8ae5d796a3af419e167c9c40e06fb15a991d74048fbe2d248574423b78444e9fe17f367181a6ab0bec1eb77967c815bb0856e454ea651764cbc77997449a7f64c1e23572d149b2b7c439f2a3e06134ff5130ff4c8d28ce92457ec98681e16050e9f22696e92444e6f8f3a546e3389aa3f5d0368e78814e785b3c08df1beae79e564d0febfa642b1fa9c3fa1c0b5fcfc63ee6b72706ede18f507fb45d03d6ea7532c9c5df605889c54c814efa712793c26526a83d7e7cb2682ea721c675c81452499789f82c5a43b3c5ea7d31aa4fcf7c7c88a33fa8e25cac463a53f199663e4c4bde817a6fb610fe0b7bf1751))
(br 95
(pk 8 24 0x871fcf22ea9976e7c5cc2bc95f8acf3e784a995383557e790548a9cfbf7f44f3f2605bbdf612462b53b4674344882a9a7ca8e96b9039e22b3cad89d654399c11922b6e6775396c3c1168f582813e782d845cd4e792ba8ef7da25b2d087f7cf7c4bcb26aad422e64622b38ceea12d9e7bae8158e0f19ce782cb7b9810ac1aac673d1719d3a775388593b71ff09498972115f7316993a704bcae40423b9f68c18ec67877d633c25720315d2624d1a9c49c19e5476df704259c07259742a2b7da9c7ce4d4c825f7ef812938329d076e418239ef8109301fbf5)
(pk 9 25 0xbf5ceef4ccad2425be5d087df606019d2ddbe0534e0c21edde42bc197e9a5a28e5117badb80814ee3962b41e88b716e890e3b4ea0c49065b15a292c0e45fab4426d1fdf3abe487144b4dcc673b948840a93167b94180c2b026fd7af7d8e47b08588a264842756790ecba0645cc8be4d14c21629a70978b82aa38df2d1934995a4859a6762f0b4059349837965aa5cc832908783b704717178af4ee405a4c77ea17964baa26022f1d89329b509931599c30c176501c98efdf053675aaa3d6f1471dbadbeb9029345e427be83dccc20ac1a4924bc5a3b5b195306ea21cc6762f7185d5cd38789d07a36e6217bed4e531bbc0e0189af7dde51ea7881e0a830541ed10b0ce4e1fde4b39685b0f36db8949809670fe499d25e56ec0b46fa55e9bb4d05744b768df88d2709bb19da3c0f833cf2d0102a1c5bb440ed2c72b90fa9532ddbdf71a4a74174e440aa4a9d936ded31fd84b6a645eca671d94f0679169bed730a25671275269241724dfcfbef2cd2f508774e64cb993aca4449ad9d4ce2f5c82aeb3c8765a51538afefc1878ee22831deeda2fbf7)))
(br 111
(pk 7 23 0x3cca8c46cf10926ce07fbe569cb0eade8eda577194799e66a18aea4a7e75db948e59dea3a59def9690a7091df88c044aa84b7710bd5a3f885ef875df1efafc42a74d9d75b24a85a46fbbf7a0dfbf2311edab733496ea1d2924c92d1e77defa9d5bf60781e1665d3b33c0fad7d99a878e37df68646538efa37fd23b8c72cdb4314b767f510ec7f015e90e1d6eca3ceb9286d337)
(br 95
(pk 8 21 0x6616c26594fdfb99971467e91be8c8aa3ab9563ffedd678866b7d3af23c813acac12055adac2bf8a37c843a49dcc47a8e64cac56c5a719f2ae6e64cdb159bef80e46dcdb4371f05ff7898a8fbecc6d201ad23655b09382e7fb2262b758b9a287833745ff6e2f4096d67657568a3ea710fb851f5aa73fc167bb3c478cf04f59086fc904a68e5b2bfe6347d2e3ff49194fb9a8eb73b)
(pk 9 27 0x9bf78ef8724cb5e8c74e96c87485d0cf3f05d7927eab144c72dca79ba6dc89b7a9d0429d6990e293aef524bba733ab857b96f84dee5355ef908e45db9c924f5dee59ef85324ac8c1b629eb0d91874ad4c894b682ec71da2df9d527096eebdd8df0ec936e7ce2f2c5f9321908f06479dcc125cc7509dfbe0ef268cc9d1c7be973cb69774e569589bd49b804aedc539fd444901c98ac5131291b76b73387807bbd3629756d25d0e488fc9944c7678633b33e9c51793df3f867c225e29efd9c2c0d95afd7bf64e97a3fefc96878723108a4bb6de4b0dab8bb4393add9fca5d79b7611bb23e5d8e651892cad435721a1cf282f6f932b487bbb38ffa64cadf08703047858062f573e86217dace0aedd9e5beecdff7c51033d6f2e1ef7c5b82c3c4ace863fc259e5b94884a7a64874d0940b638a43f73e26e889a49bdda3d14652f57e3f86a86eb45bca243db995bec0da2a65ef8847f97b08068b72cd))))))))))
(br 125
(br 111
(pk 8 27 0x351bd7a867175a488ab40b99bc293579e3db77170ded91944450feda67da69b7dc1e76ff9411bff79372477cf789d853e338f69bf675f1925cf23430d50d371adbc9617c67be7eddb0f90dd37a751d0c8f68fe4102ff8bfa7a8db4e46c22273d0c047f56bf96b23730a321749a27d76752251da5fa34da197fa677e39de048dd5c235a5fff21f3497c5f4dc3fef1085d51c8d0ce79d9a6f71aa18de6b8f8c2ad07fedd685c75fb1a862b9fd045602d2c64f)
(br 151
(pk 8 28 0x5d3084b747f25d473c80ecdfa9a9ef4d6abce5b16d7c73e0cd669bf1a60f44a779dd76876838b93702e2edd07ddcb3cb5cd5fda75a36d3b19ff41806e375bec35637799e029b5fa374388aff8e58872775a0d5b7e9e37a2e8f848856a93caeff9a4682b8a16eb04c1887e37ddf9a60b69a720c0605a4c5fa9faf79de69bfc705ca3d2137e832064b9df48e23c5b1d24c3f75b8d8ea73f8f3f5da759b80143c1b581236b721da4cf0d6ea2bbdb547d113712f2616921d3735becfb05bab7537a702fcf634d)
(br 99
(pk 9 28 0x661f66624fb4dc8a2e04704c6e0d9ffa87eff95ceaf237e19ff3cb5833796023cdc49d9d768ea76da67ca3858760cf675c967fbea8dc49d67527791e5ac2affa7cf7db6fc75c1ad80b7b289c57a2e667a08bdbb7fc867669eb9854b6d135afdb7482eae43351e0c66ea36679ecb63503f6b75044aeb0fe247270746d488ef44f95906ae79fbf8ce31c6165b47cbb0d6d5ebbf0cd89bb3bffe79e41ba466f969e750feea83f26f97ed754edd6d431b38b4a6cf23a45c4f1bb359b45c1f37d0cbbb91ecf38f61e836607c181e3667f51377b173017fd0cb6f2f74eb7910717410856ccf46ebd3b0d49b9ba4cea23f6128be83dee6e8dc3667bcb7fd245e865b79e9b5f3036e8ed24049ad141235fb093f49bc6d059ac9a49bf90fc1fc190601c5c81a1a3779ef2d3cf2fbad)
(pk 8 36 0x172c26b41b3b39feb70a5dd2aff6631c51376878923f9adba1d5bd9e3707f18dffc6670ce23afe91cdf410fe870eafcff46f17349c6c6794922e874239e7f2c7fecfcf10e0f84bbdff3c95b252c14a4c46357587e86b7d320e0b74bf8aafe59e37ea36a33188f6915b523319c52eb4915106f3bfd67796ad25de88eb4cf199ecd66692eb7108cfc6ef09d6da40b8a1d0a90cfe354110c91df81edf6de4fb68f68ba28d5e70feff8ba8708487d286b43bfcad29fce7fd6f2bf96787ba5682da68e2351e6c49add317ba607df90e483a372c9f2473f867156dea05ba887cf1b))))
(br 117
(br 111
(pk 9 28 0xb1d69fbb9b66e0b7c4bf1fcd57a273d8548f611d4d47cbac32e3b8d2cb99cecfbf386ba277b8981b46e4ea4dc73bd448ca6cfbd1758f2d127c1f7f3de3b3031a3f9c4a3db4188377fdb9733c2ac227389457a920f0b3bd8ef6d19ba541f6992cfb7b75bce711d868ce3f9344d515edb8c79b83e636d4fc9ec4e2b05d1c4dc379efce0fcec0c937355f45225fbdd23713b0b746bc651cfb27c670b0cb55ea3f83c3bdd02f44ab7fd842b3fa7344fb29c6b4c6f75a7e830ef7603db108fe15610d6f437b89f60c8c76e7daac3b920f5fd7f1e60b7786a0b1a3da68f3074ebf016b309253fa74f37677079ecf2c70cdaf28d6f8adc9e1d06e494b27cf3bbe3be391b8238ac6bfb53b74f3eaed9d4de3feeffc91b9e4ec3f939db358d45e07fe277c56155bb28ae9e2a93cfd18ae6b1364670eefedb1cedb1a0cdac3b1ece7b28a4bdf18dafec12a4afc046a49bafeca4fbdd91bc5c6dfbb75e9f69a0f22f94f29b91)
(br 151
(pk 8 28 0x2cd5dbfbfe4f15cfb4dcdd84fb9fed017783e233f80fe6c7318edd4a7118eb233fab94ff7064183937679e6049726ec77980aa93c11b30128e113f27e13e4e2dd3bb1ffed351d1bfd8fe5151d6710bdf078fb133ab924dba23f329ffe7728f376993dbff53ed8cb3384759cfd370095ecba8fb466b68cd3a51e23dbf80bff36161d8492c5532a9d13b5244aa1113ed09df26ee984a8c1cbdfcaaef09699a958515d8084bc8d4bc9dc566e8da56ef0d512a0c7657f0b20c6c7cf5fb1ac3cee15893c96c7fa709e747985bae38360af03daf707c97759b9fea237fb0b079e4893cfb27db49e79f8cee273cbaa31e27923a39e605ed5bbaa749e772d84e11a375deea5612419f644dfc7bfb6e85877dc2bd338d3d473261d775b8a5bbbf)
(br 177
(pk 4 8 0x573a10a7e86523a7e1e4b9a9e5ba4d)
(br 155
(pk 8 26 0x117bd01e6bee15bce124a0dd30d42b1b4701537abf1a0799de759cbf35ea654c64f110c36dd069a959febea33f60d5b610668430c6ada343b8bef8773779e1b3fd7d0ec3c03908cb925db2ed392ea8bbce78b099a0f9efc914b0e0d5b86f3c25a50790cce1b0179a0cff4d17e273c4c656da1b1ab096cf29bbcfdcc75927933c4aeb79d149a03bdc4e1d27c0f9bb0b0e0dea9fb76765e83dfe1dee629743efa5ea6edc2994dadfdf1abd0eafa7fce82683bdced6ce24df74ea35496eda28c9e2d36e67b9034d61cb7dadd41bce5b5f4fffba701e56b703229465ba1dab8f1c2794924df5e7464921919aaf49af3ba97b14dd91d3f0eadcf2bf4f)
(pk 8 24 0xbefbc66969c3c272112b7f0d4292e92e51e1c6ae1e8dc964d0d9def49f199270bbd3f29ca7467f11ee88c741d492343bf3745b0f1502d24d6153c884ef8f74e86ea779d007d386a8c6c6db0c55f88fcbafe136bfc6e5c8fef241837e7e72189b73941b06e1d1c3df9c6bb445afe233cf7e291a89d7a9227f0bbc6c43f38392db4b3a387f4d8843a49e532bcfe58596ecabf6ef9e5997b4e46f9126cc3f24959030a91481d39344d86f3fa8f13c8908ef41e6d88f6ea28ccef23c20a91d3c88cfeeb21dfbb8d)))))
(br 151
(pk 8 31 0x1e69d25894c6ea8c90e8afb9bb1d471aafd0b93e8cae49a07120f88f4fc09b3ef0cff75fa5749ee9fa9e8e53b4a3e7763aa9eefb25a8e23cee8706f9825e4fb635f38cf714ebf06359ba3efb25a8ef108379bac4af90e3551cf2bfdfc1213bcaac69bfff9a57e2dc1a7ea394ff66377ab81ad22f4fc877bcdc4ebf4ebef4ca7467dbae13a91fc20a45c9bf5810366e167f7d24988e0da65738bae9c12bedd8ee9a3ceeafcf7fb11bcdf7f0579ffbe1cb33efddbfafcbf7226967eec6165f91add14ae8f96c0487059d46804fbf72da748caec381e0da6a3b74f25645cb569dd4048d7e3f9177738b746a3ec871fbe29b9e587759d67ed21aa9f1cbfdd0febf46524fc3ff593e4b8588763b7484b77daf97e3b94bcb72e514abe22761a3d9)
(br 111
(pk 8 28 0x4ad393f2b27616fff613bd90416fb4688e10e2bfb027db8907e2793aea2ef7c96575bf9ece3870dfd613e3883f72b82da4548324820bbd0d48bb7f74056929fdd6eef3f86fb8d6e4fc125d1c27e08fedd0f1de4ebe4b83df15d1c154627014d4bf04dda1e7ee33d81767e5f015ca3728e03d5248cdec392e1a6ab3fb7bf2fda70c0fe34ae556ed25ba0d86be4b8d66e4fc8d85ded2ea30a32bbbc2e97c6985eed2f321dde9f2f66e0ae91e14b7c49823a6e354ec0dbb61d72b2e439fcc20d065fbcfe9ba7e578611e293478d432ea3b2ea7e044ba1ae4f151d7abf11be1d031ab4cab7fda49f2bbecd28d21a7fd643790ff370b00416df3ae8efb43dd77)
(br 155
(pk 8 26 0xdd3b8799be919d04ebbf3757f6e41bd2cd6fc609ff927bc8714871f26f06d29a53e2fe49dc933abd778f9025f09f304809de02dd3ba55e4074b90efcef5f20db6933bcbeebad293e8f907e7f64dd2c86029b934beb936fa7630f29bc95ebed7ed2937a94eb775c218d5c5fd29e24d00c830631811352c9ff38f3fb7789c5ec2be92e7db1b4842c99ed854fd45b46bd0c6ea4991b77249aee397924b235eafaae7bf8716f7f0845b06b3e4808748df67b7f9d6353d8744dc21e5e81eb7373495d7fba0796ceb25045b029d3d91bc842839f8bfb35e8683c4a6e092726f507d5fcae8f84f3f7fca7d227cce552d287277ccfb5b04fde6dbc93fa39258cdd3fc133a794fc4e12adb0e33c35ff7)
(pk 9 32 0x1324cb21a3e66575e9a9ca90b9eb0bcffdebd0fd7d389a5edba5b32c120e5713cdc12774384e2e9d7cf2f4efb7b0e419e7ea9f04bad2a3f89c775b3da085647217049992c620dc1f47c3f2b811c873ae0de793ef331fd8c38c5de7f9f8866da0c4bc866f2ceea3b4879deef7f926dd9ec62ffa324df4bccc6838b8b99a5ae90608e7d99ca2dbd04b3df47df522fd64ea38ff9f8c4e7f871dfd67f10ddcfb634fdff696791f5e9d6579b89de419cdd7a36ddd1f7da7c9bbcb3899692b545e1f4e3c3208e5999879124fa6eff98c1f61d1bc5c838f93777879f7b783fc343a8e9fe503112578ba0de193ed44397b7bcf33d871074eafe43b0e4b2aa7cb30b19c43b38fbfe4dde483827798e667b3f94ba4199f9917d204c31fd7e15e6e662e667f9633c15ea832fd5c3fc39f98e77d673d8fe0b47cb61a0ff3f86795ed1c8f))))))))))
(br 171
(br 155
(br 117
(br 164
(pk 8 27 0x3dceb635b93eae1b25d859335bcdae0ccaeabf6c3a76e9c6b77c3bb276de4866ada163faf30d48beb09edb5d5db5843a76cff08f2bac9c4ef827b4257a228a3b26a7c35abb3e10c90a7cbd49167e36934253e9ff50f565d425ee63434959cdbaf538523bcfc595d3f1d61deda6edcef99f04c4ac98cc457a8a927962bf6d36d60f43368d93411e6a4d4945111a7b9d81ffa0ee2c6adae3115ef5ef)
(br 174
(pk 9 36 0x688f7da43809cba332dc6d114fd8996b36abbfd0a33db7bc678386ac626ed52e22e63f7f36e981fbe4d1ac687bae66d3fc6a8946d8bd61ac9be6f25ed9d64be9ac0f14a18957e4bbad6a14eb75141933ea650a85c0e4db887e5f55c35ef0192d51d9c9bb263d7368f45a9a90b7564463593f3ceb03e52e307f966b9797d0c715de346b87fa0fccb07c0e6103c344240d66cf19f7a33d9a4675c58d41f79feed28ff5da6c9ab53ec56eb1e81cae1263d1368d86786f36ed896a4dc3219ea9da231909e487a64d219ff6217fe80ac8d7aa0b98d4690e1ee35e7d642ee92f6221ec81f4677bccc667c1ef2d73fcec8a1aa33c9356a10267bf67212cefba70d59f3df109d8214644a9dd50d9e4e588f7467db58c3389bf7c6935badb0cb5755fac99fa1af7d7d6efdf962301b206b66675a867868add1d8081ffb6233e15c56bbaa46dd35e19ef5)
(br 118
(pk 3 4 0x1591bbccb4b)
(br 166
(pk 7 23 0x2144a717da7515c60dd4e0388f42c59df091b6f117e575a3db6a41e4b8df216d438a869cddf503b44cb6a62d470f534fd1d98c4a65b45eeeb6212599f9b5e24fd9f3bc576c99965df137cb4b22e6c4389a73c7a12e5feccfb8c0e6def25c4a63437e9df4fc6678ba8d86b1e291d7e4b9a8d8ecefbaaca7ec39b6320f42a3)
(br 176
(pk 7 18 0x79a743b16f77584a9c77cce8cc65ff50e5c64cf8339a98719f1bea2358c47319630a0dd4cbad192fa8b3af9f4b3af54ac25a3b206fa9d46a992364c4a6b5abaa77c6abe908129be590a5707ccf8746af306c1c56fb38a2c1ec3affbc1b9b)
(br 180
(pk 9 24 0xecb261c1c9afb3968be6d1150ed434fc8bde2c8f5aea84ef1a4d237fd150ff4077becf52cbed8745a1bcc3e122322d3f2fd464ccae88bf32afd846eb667e45838352145ef22dd6c476ca5170a12131b67e0e82666fd8214b796f3457fc5f0a7df193f67c57073ad880ea581de6ff92fdb8b3cd1d39e677a1c4467dbb29d07a2a19f7fa0641deab7334fb4d076ae33213ad9f1f61f9f8ae3bb11d7de54223d19799b6dc971a95d26996ffb13368eec62db6259e5fd95c798e83b18ae86d358b3ed0e67d4e59df5d575264053f27df7a7e268e8d9ee3d34ab133496d1347bdc7a1e9169acf52dc6a29d564342933f6a8a8b2bbecd46de35ebae06b5cd562f71e83dd6b28cade1be445edb7eb744236d62121b6e5b8d872c1c6da5cdd850970aa8436c5a58f91d091783a360efbe4b81d0a466a0fc44234eff8492eeb5bbf4f7c081dda125eb16e84c1c322fb5665dba12b11ebf777db2b)
(pk 8 28 0x4c19026568b6ebdf32c4783204d4794cf2e7bedb0b7d8a1474ef9d409a34b11e6a8a3ceb63fc8336783be6b2d377a6916fe6fa0ac6a658e92d9aafe4ef86c1f2840999e4a19ab88cfd358edde13553a91ba31212d386a0fe30ee74ead1259d5b2dd0786cb2cd4eb8ceb6a596bf2c3c537eeef0d092b7bcc8d6acba45b34c0f8c8bd348ec3ed6e9de79abb0e256e90e52e5c3fd9a25207bb318873b753030efbdae356ec25c39df4db76c86db16eda63d31bf44aea79d9069d8cff78b61dba04fd6d1cb31ba8ec248c668946cefb76c3ce896fd31b9704c09f53bf0a6d29c51e45d6689484c8b66b8d6ab7589e6ff6a4f7d33cc372cbb185cff43fd9bbb38da2ddbbddf037e5c09da45d9bf4ae55b76d31b11ab7bbd4ecbadde1cc0e75ba57db)))))))
(br 133
(pk 8 28 0x1e663f73dd1711e338a57a4badd729a49430243fb778a38487c115d032ec8706b7ebd7d8491b0e88c714f7617d98e7e04c0257364d88e4bcc47bcb79edbc6a12e30d92c1325c5e5727dde82d2bfd717d14bec66e375a18f46733db986743b72fd6fefb4a2fe1ce95b086b24928b0f0f77479acf5f0858497023bdd344db1c5ea5aad7109fef321dde5d9344772b72fb4ced7ecf65490ca9941751cbb2067f934b946d110e6724d1407453d1169b0c3ab7e1e21452b0252e8b9b30b582946214da0df4d75f5e20115baa2a091f473a45c0e927f905b5a242f2d0d5cbd015f906dd84bc5f59effa99417258f43b9d79edbd7ff412d2f2da6211a9a6198dee9f95c7737)
(br 121
(br 166
(pk 8 27 0x2ba8cd89650e073cd63eeb30cd66c676ed5ae53f57fcfbef79b5ecbf41e8a6335d44706ec381dff72e67ccb19be4f30f9d49f61c1bd1c14e33d448a78bd277b4bec0f0c34fbbcda716537fc53b56b98c4bb3e23dc65886b4e1b0e3336df67bb76d2026fb4d63d47db531ba7f64698b9b9cb2c9c69b972d0abed397de7caea75df12cfd8b467d9e68c03de136e434490bffc5dfe84259eba42153a1b197ed772e8545a18a5f6c3af83425ee1fb48cba97fd61caa03a2e1bad8c9)
(br 180
(pk 8 23 0x14cf9b25f5972edf6333be7e1379813b53cfef1a95d89bcdf6a840e5f5bf6cf30f967a84595db21379ad29351fd32bf823ff4b3e68751c8b829f9dfd5b67b803b3ff2c86bf406c4b26d808747bf6fed4e9f90bb7af58c7baf81dd448ea137be6192a16ba14a6b2c3a2d11c0ca7409d899f864ff486a6fbc294c9f0eb5c2447bad872c5a643a9c4784b4ab9630c66b26dbec0731a1848741f7da9cdb756b91b80d97ffcc48f0aa75911ee32a10eaf4666db3e25cfc438976516d2130445f6d6a97c52ca90328510bf4ae868207e7e63099cb066254e098c40e0fa0ac47f83ed7754536ceac131b48529733e2ba98cf8bc4cea6a133f62e5c2c9)
(pk 8 31 0x1fa20fb94c497ea36b9777d35c3e07a6892f8bd12d294c928c96356a23b2238b09b386ae46356e972a6d28370fc1f5bb4935e786919269560f5bb8c3f21d2e69dbd8742a2d66c47bfea18692e0187e4b599b8b1f7632f48bbbda61a46ae9fb48848f067d377540eef0286212ff318d64029769ed84bb176c8fec79691f6b9f71a5df25e50c5cc92e63ccdddb11e24f76ea997c18afa8e820f015c92e6342a2d7a0facb6fb126f52c89320fb97b48ae244d215894df6469f34967213192de6027de95de1d1cb36dae3dff73c609241a42ae494996bfa15c8c85f77ab722d7cf717fad0cdd4665d5324a4d6e1d67ddb9d)))
(br 123
(br 89
(pk 7 21 0x537d88f5f5e60721b6df8bc9310fa8ce251f0d8690e2993415f51215a06353e50a8f954ab1790e6dc3db3c5ee5745af4dfbf0d8a6ae67c479df6a407c2eb2e64965c0fd45faba1751cefbada95eb0df4ea971989776cad8cea2afb6553c49f47c36c8c635759b8fbda06efd5c24855ebecad370819eb26b99231848d17675db9860b7b186d9fd)
(pk 9 28 0xc204c300fa3d524d98a76ba4d27a5cfb837a564cf3ed9a53e24776c257a4f8268517ed03a6f3659a32127886a8c4449a57207e789f9f9e7ad5169b92c6716a6a88ec0c81dca7e9b18bcc36c9b43566b52cf6c9af716ac3a3e6688da7e9b090f9b48b5761117187e25758ad241abab7e92a74175fd93f9ba1af58cb93fc03124d173198c5a2f7d67447754b9aa619a2872586c659e869a3eeeba5fe958730e8764ed9fe6786c564ff47ead564c687a27b867ed94f0bcf21895d97a599664423b45e95c3bea08a7146a117e8744a7e9a2f36d848943b668516a5f5311668be1d75a157afdeaa09f6e37549708ed4420f19a2b350a82eb2b088cde61322c92fa5f8615a196a9fe89341371b6f4176edb96a4291b4a7e33a0ade326b7e3774cdc8a86852f89bb7bcf095f709b4e7ae4964f8d462f3ecf5))
(br 115
(br 89
(pk 8 25 0x5632633c5226fb24be9ac975bbdfc26123c463446eaade744b9e6e8b0f52f4d287f8534beab986c96e4396e9a5735a2d25d5bf11910ac3ad4adc0e8b19979d51ebedff6fe068b88fca99719964625615b8a444b249694ae857db3d3423a28a5e83cbcf719c715bb8f4a22473b04216f48d2e492f2cf5467db88f06ce9ade44d87b4cdcb20982f2b3be2ccb0a449df0a63bf0bf0b48ab45bbc1c5fc2b4c512ddf0268cd75bb262532d84246c8b22f0935e2699b96e63696d01c4918d1ff6b277d5cf3db)
(pk 8 29 0xcd05f162572e4b934cdedaf4da570786d180e9304cd19b80725a6ec0f44685e573c92eeb07af53764fdcd192111be259eb2116eb40fdc9a117fa4b0adc0d98db424bda43a461032f2efbc2246b56e6426b1fecd1b63524eaf5d1bf084b32f33d84cd0dbb9676dd41d11c676067ca2e125bc8b117da487a5e1163347bd37599b05243221959d37225ab34b38d19a61755f117f8bf22d61a4bfb7d52af4475edaceea8f41e2f64c0659678d538d169b2311f26c1df625846fb58528c65f5649f65f5e8da1492752f8917baa4395d642e9aefcbf88e3ce1c461326e6f0c59428befd6ec2788ac24f2fb49823af6c3609a75a21b7bee5da4aee136d89b521d32c660995c4b162f4dc56795e8bb925ef58423d148919ad6109ad0abf2ee19d59ec9c5))
(pk 8 23 0x4235c508479bbc341ba6e70c317c5cece434b8bd933cd3785bb5e9267c8d1bff3daf7591a3b5643e67b49a84623f2f6bcf81cdf5fb4b746a8f336c36927c97214df54f3457961b51dee07f3c9b10ce8a39a96709e68527cbcc3370d5ed9db3b66a8cbcf595d845da037574a232a26fb5c9495b4a784bbd74bb7556e53e13522d9eeb298d7368ed7d99e9fa177986bab6479a5fd9d3860035f0d66ce9a7ba1593ba3148a7bd45e91976f75bce8cbed9ad72dbde49b79eef29f6bccf223b2afe3fd150e68a7cf936f55868f29b1a26bd5efa617cbdd59d22e90d5a48747dee2f799fedabbd7))))))
(br 140
(br 151
(pk 9 36 0x1853713eb78dcdb34c1c132ff1cecf7f329b77487603e179b344696310f63e0e66e462461f31895cb612d38a3fdefae0ead4bc73d37d1076c74fc3a46d294f4b5c161f0ec17d5187cc6c09b1dd50f4effe71937d17576937ef110e58edd45817d836ccf8cd2c72c4b84ef3bd2c044a0f996778cb4bfb1b716ffbcc561d69bf03ed21b8db77dc63923e8c5711ef34cd539bedb37016732fced6a131be22668750516391cd6b8e1dbbfab6422ece102657bf4f05f6a5fb1048db0903b1fbd3a6697eef3cf2219979df59c33b76a53f2ff4b26668721299b9738a2d8e77da94fced7db433074db010ddf99a334bccb1d1ee30bfdd5482612dbf6002db04efcac0e66a5c23d653c8ca719837f6391cfb5239677c4b9f803b43723e8c4bf3465918380e03c586dafa46da7e10bff66dc2ab025627111e396577ae99a5f1c9acef75a7f3a0753b44ab9bfe8724e9d88919beb2f20ef4dd53fc8daed17b9a9f327bed626a3cf52c399a09874664bb76dd4e8891b9cb8c4a0dfef9b996577193f39b21c9a967d526e0e299da56fd30b6c71b6c13fb08f77c594e8c5911ef35660732c9f9ba2c6a01f3c722de6ab023fbf0bac664639bfad)
(br 123
(pk 7 23 0x3fce7c31b0d5908f36f6a8e7ea3e96590f8ec67eb4d11212e7f0b8efa17462ad0bbdc96c4c73e6bab2e1b0fccb1295d92128067e8a0f4145839f64b36c3f33c253f59ce7e0ffd3fc6a0da999a1ab31887eb556a48ed64266e03f9924ca7256090eeb46a1d9c8ad7ada5699b1d05166d02bf07c8df68f86d5cad27895c6eb5e97c818ad8e397d888edb4ae8f80a7e9f)
(br 179
(pk 8 31 0x4fc1a53fdf783761c1349313bf06c3a46395eb5f4b1c2f8ac1ed36b9509df0db1fbdf6dbd5069f6da16933765ffa5307cbf0538f85937082c354edb3e4c2a84fd9222e30084da277fbc925e779580fdf9891b6f3ef681fff95cc3a4eb7dbaab751b204b9d935f21ac9e107cc36704c36d112b1dd661dbee4f8a7349cd24a785b983f3a0efb3fa4567ba36398f7aef7182692ffbadd529839b5a43493de05cfd142572f70d81d4a61f314a6a79)
(pk 9 41 0x4dc59c0ce6bd26f6a56b0859d6a6ff9a98b1a6d6fc2b05ac96ba9ea8ae621376bad5a8ae48734dcd411f6abd75a497edf7fcf2dcc131796c253ceaa7ed17b92c73616d06e1b48ed4b972cc596a0de1984e4efb1ceade986495c5601a176eb8ccb697cf69b1d6e1fbdd0c1b81f377594d67552dbc8b5fa94257213c13639cca5ff96cfdca9d30a76d439b6f79369aeb45ae93504bf7e94eccad29f2cab8ac684a9ba2d1f5f93e32f493dff15a7eb534f541c2196a734df4bbdb708741371bad172d5e4d64f0ae4bdc8b5fd92c912d4d44fe8873c71aeb46bbd348d4bd0b27a2fd5f32101610d91cc7afff9a8bec1279724c7e1adc9f6d02fcd94f38b25917ff04adfad09748a3cc3277c4b64619344e47164b76fa5a5f09270ee311f77cfdd2865b07d66f486e353acbcf1c8dcb6133fec27949351cbe17d88f690ea4771af49763878967245dfa3))))
(br 120
(br 166
(pk 8 27 0xbf86296d7e9fead651b067efc4a173f666677de7fa97f11cb3178fecb2d404352c69bf5ee3bc992d4e8a535982067f49299636dad4a44c3359e1c67ea92477c85f8de92587e82a72a13be2509753db0372eff1334c597e1f718392a14b85114f3e455fd6a689bf4913415380416ca6fb3ed492e9625436914ebf00d1517d5db719d5226750fb28672fc31b3ae1cf99f83632f53e63be253c565c7360e6df3be497516dd1379a08a85478d4394b8c23b8c1ebf2fe992e4d75175a5cae58a84df3f9eed2fd078cde235a4733ec4c721ef0b9e2fd8bd48ccd133be4bb0c89d8bca3fcfa368506a36bf530fe4b8fa3b42e1c77eca314e4c8e2f2d166a4065143168dbb0a9149e6db1a95d2ad2e6b34929a96584be7d3f2c4c470ae35fc9)
(br 152
(pk 8 23 0xb23ab6afd6a7a96468495cc9a89d549332d6b477d1bdc2307feb59054a5a88e2d7eeaa08695c77e679c508e2c6a0b298bc24cd3f6c9fa0b2356f53c8621b4e528a511d38e58c4aebdf334a679f314b153cfd5a94e8da92fccc44d666a294a5f9df6c6694e3692532943f1acd8630a93d55488b74e224f5825fe1cb61da99df2fe9cd29f01de4364fd05db72e8b3be1facb2c93e65fab9d5d494a9b5f)
(br 185
(pk 5 20 0xad77d1894cb71a2ca843939bac7d36c0f908ec0ef363a4a0bf5db)
(br 174
(pk 7 23 0xe49e8679e981f5f2ec9a7ecd816d2242b2d677dc1215bfd6a7327468fd9d078a5190d6c2dfe82c4f213f61816be46cd1a76a6a23529a6c8fa2186b166d2b03fa8e45219ad88eca78129ef7f2ca521fe80e6d9b2f01c5f0a66d69fa29021e7eeca3d03b68bc8bb2338a4cd2949b5a5db447d2f8e602ae6e6b3043d3b)
(pk 9 33 0x59d48b9d5f2055a1b07ca669ca74f3cbbf2cf3a72572d8ae6a5fc28173ad14ea2fd12ad8d53f3ace8352e2f01351eb391177f0a1d63a0908ea0f5695c841c1cb85ed8db2fc73459d6ad59513c89ea87abb639604ddf3286ace3622712d94ceb853b64a1cf18ad4fa7639990ad22b9984f9a6c4ba9c4f5b29a146abf17e9748f1664c39a7a2ca7a90e96eb962cce5173a48f7d1177ea788e30cf6c0eeb63a304897025b33e463307ab596798ccef972d3f0781cbf462b72ed4b760f8a4b2a22202235b1aa6d8eedb58623d598e4acae7112ace5b3ae39dbc9fe9f2b90393e0f994da39189590bc675c70d9440e7cda9ac17ffab5ea1cc1112b32ab9df6395a1f2d41facfd4f17e1cda95c336f5303fa476789e4fd17f5aed85b4976da059441fb503f94adca920a8f2b6cb8a231a73abe4312ec88061d92187617e6413ea6faa3972f02feb470a61a2de58ce4d1ebdd4e821266888035a8d3b764ed99668fb816bb4581da440edc206eaa140330c97a2c2b0bea668530ff594a51f4b21a317999f24d0aca59f71b7050cec67cd382b539bf3ad44b69b5f)))))
(br 115
(br 180
(br 157
(pk 9 28 0x29059d4f7c8d9026ae8f95706e4ee38dba7344bc2f41c0cea36268384b83672c2f09a085f3a1cb8520e3b2befa82cae8f958f7ecae40f4c904662164df6852284165ccea1363af86794e5fd42f4364d4edbd9528f98df657d7366a90e0b92091b7239ca48953f6e61faf4478758ed3047d3599eb93ae5435a9762065f05c6dbe8cb23ec39b6cd7e1897949311413ad0ec9a4e486872c8e82187722f889e82f759cb26ab0e1d592595ef439adb1081a0bd8b4a6b2b9356ab20b089accfad4e4f2c3cd19d21d9a043c5fbc05c61f95d3ad73136781da6b1826334f28cdf6b515e1b49d805de5623db9e892642d8ab7bdf4e894d6a659306d5d64c9c1638bf05c42a7106c910a442a72eda29a538e449976526588a742c9d0e4beb477e39b663697d9df6c66ac41e394f)
(br 163
(pk 7 18 0x2c5d74bfe4b4a3fc7e67c0f19d5cd71a82e9f867b21b26879e1b277131adcdee344d9a0dda6124211e66cfdae1633d89a2c3f0130b09ad04f9f69ed9db8a539af0a8cef03726cfc93a433b3cb657039a5ad4e91a2c3)
(pk 9 31 0x2efada5ee9d04dae1ca9db6099be29eda2c6db2c0e0e5b4f6c722175c2b765e1c9db3b75199296c8b36feccbaa84b7c732a4ff1a3eb28edbec568575b2667d8ecf0b1e7c72c7585958cc33253bf26b769ed813071ee7ff6c42d15b8d208acb6071caa135d056eebc721c7da6434cb7336d8266892df65e415426e78fdb0cf65ded83a2e0b822fef47b60b0c4cfeb0125239ed928528b851b61b86685c73be7e15ded8386ff6e08fa79794896ecd1a2ae1783b484bca3103ba8b72267c62c996e7ec7349d9fc13f76232c6612f527edb0fd6618335b9258839704161aa78b42e41ef2b7e1f906b6d28442a5b3e18c1fcb1dedb4593f399a260a11f4d75b7b5fa86d8b03cfddf11c6d86e1b7df24a7fb084db2f8e599624922288f7f53e472d62853321407575deb26b450bf932c478499f128ccdb06fa40ec17898bdb7bcfa5081ccb12f0a8a961139632f483712df62531b499f6c08b2c2a9d6e583742e2a1942334b4351c0fe7e72c2562d27384397783a3c9139f8e528425db198747e9173e1f868c32b3ef5f9c2e302cbe9fb765cb4a1128380e9f95d659ded3242dfbc0e39c203cfcae8645f67c3a32cfe19e38ad7a3627e85d50a3)))
(br 175
(pk 7 25 0x30ca31a19c97799f1cb38996b71107b5c52e3c203c6deb1c1156c5c131ca89857aad45a4811196ecd31d251f0728f2ba88e1fa473c9fc71ed75826c71fc2b67a48e5b5d156c119fdd78e8b7d823da36efc27d9862c047f19c913cae6c0f2daf425f7d51f7248700c96d10fda6ad1fcae9f9369eab037cb8fe77bfc3a6de31299e797591672c3826c7ed855e12d9df3737)
(br 195
(br 166
(pk 8 23 0x2a9238f91cfdf65531668cdb49191fa23d983c635582659f07b5255a2c1c396a5f65e26ddf7da2f8c46ae60998b72e8677c1eef157c6854470969da2ac543b6c93f0da6cd13465cb81ccfa14fbd48e425a4e5867f972c9cb19fd4b2c6585e91caea1bab69aea238374db491c5b977c9f6719c99805084ed19a6c1f83f2eef03f51f16456d8f9b98ccb67f4a1117a4668faba37fecfb231992866252ba1e6de322c3f55c903da4970d76da2b17193f1dacd0b8486a6d655737)
(pk 9 28 0x1257921cd8905c72678cd2fea87a796beb25b07fd89e4b88f2da992f909b9c112ed2767964fdbc0939228a2b8cda53a04f78243d62dbc0fd53f9b9d4ea44760b7d8d08f7541325cab2787673db1d5379d8b1db05e57339b90deeb3adcab4dd7c8fad8945a0e382ed3db7cdb4564cf9de5605f9675d21742b1a6597df6837a0d4b3eef9b60641ecba5b17894fd898ac668b4dc9bcdaca1544f345727e4d7515c0caefcd0e9dbef9b9e69587aed95c42beb77d50e7ec4238749e8b0a22c3aef0641d7a27af5be33c9eb9597befb451d82dd50f2e57aa207aac0758816929e36b45ba588fdb9be8ba6cba920b4e816421a6deeb6a27998137ba22b878f38e1cd97dbb68c7550a72b11a7de30e66cf0eedc973aebcd9b9e71cb12bc5937aa49bac4168b4e88a2936b4c75ba898e4dd5c1c3325cf21b597795cbb56a282dd59263a6e851126e168a34790be6ec4c364ba2c0eb72f94647ef7b99a12aa5b788f718748187e9f86cdf45a3e2f58b4a74b60710a789e1b16c9fee928cb307e27e903b8c8d37b17786bafe386dc6393c9449e9bab81f93d5db636e478648e4963c7de683cc61285dc61b27a6e079b15d8e9b31e153f288493c3a8276c2d567f))
(br 190
(br 186
(pk 4 11 0x214a5964b0e0f12acab5f6c776c13)
(br 164
(pk 7 25 0x255a7907312ae8b6d61cf151d2413ef1dfdbf2cc69f857edd6b6c0984ae5f215c51fde633bc49db1a92db3d03879ea42459e5a968b1d15d41b98fcd2b4be9d1081e18033f13285d94c686075593f1b43b8b9768b92633971cfb8d9472045cb9f95a3b79e47839022e623d7a5d8ece6ae4fd2e655f59b1025b49368a2b9710b4dc6f2d4cb81f52ca93c8261ce7eb661c660f9b)
(pk 9 26 0x6dceb971489d11ed9df718b98261824bce4862f9224aeef45cdf117dbaafa0f4945d29f711ccb3bcecb1bd24bb736495b248b65e9d53267a28ec45a265b8ccf8380872129f9b688e0dcb9623d7d02556e30795adb47c93fb2d95c9b075117633f365f32dc63b2ba4ac71cbd13c48fa3324c5826dd8df3933c768a22c721067a5c72d6209b3e573be2e64295ef5975c6659c7f60756f49823ae9c826bd104ac3c963b6730a31838662f5f1a5133619f7968247cf6fa5d90e013b92b53b62fa197623d11cef888bc961c92f9f3277a416eca260387ad492773a1ca48725e5f59317b1fb63bad2f55a0f41211940e9fa6d0331a3e199be0dda23147d4752eb6b136a43a9fbec730c450b624358ad4a2220f1c97a42b63bc7cc13be6db517027db4ba7e577d9d536fb2276d365e86216deb1b3d51de9647c493dc65b4903af58e10d68d)))
(pk 8 23 0x428b56f4da4bbcdf47c4f0f0cb499b9fc9ff18ac3a334281edcc0e7943464eda8ad4fea1c8719fc2d3d16d109556da22126f91a3fdb0d13333e516920fcef07b33aa48f903363a53f024852563549c671c8e9fe549a75c1b6264b9968f837238973346085632595ae9faba21518cd3c24f264f7be8516a43672d8720c93a3f589cba767e124591e9da198cb851c8df79a8c1b7670bc68ff6c85718cd578445a34def446459fd447536c1f373b672d73c8ac3a8504d271c0a939792cbb84ebdb24978749224cf61cf242a47da5771b1c135ec1)))))
(br 105
(br 175
(pk 9 33 0x17afb64db4ff36e10d4ddae3547d4ad21fc0d1a90e9068d956eb6d187487cc21679b0b6baf130354f84cc5bea9e6330ccfe55acdd61bbec5649b31b67ae4163dc2c394cb6336ed7a1d04d8e6f9e5d6da8cda233fa88fb559be354ddd5adb508d4aef1594cf91fdd507da40a2e3ceb5a68fbaa4dc844869c2337d837e5826ebb5159e62bea95d8ed7bf1195af261b5497183f8dfad49469428be61f839fad11dfab8ad1a2a4b3f7985370a95f86c3f2bb4dafe68d4d6aad1f15a780273073c209bac9ec7d3349fc56573cb5d17b201b1a9bd6bdcb63532d1f188ad5d8405f6eab4acb18c364fa5a95db4663eacbad7f3f0661e4e737ef36ab416530ba0dcf36a79a33bcfe1cf5c1fc73d4a787e6316d8ff60ccffd5309f43fbaad706ebd0e996eb0142efbb22b9b)
(br 180
(br 157
(pk 7 25 0x1ae665817a53f96fa65745d724d590d2ea85b13f96d6e1f1fdb43a3969f80f0a07d4c16fb79647ec6d45887c5d0fe3652105fada95856498558de8ea19d2f9e96a1b4fc62c38261ffcb53a3e631da2e1fecbbcae7217656b769268fedd75d55268a98578eda0f86da52baf4489362bd698853a9e26afab377a754f5a4508669fb4ac8baad21c573b0eaf49e9d69eb9727d01)
(pk 9 28 0x1d5ae06511c4a1d0ed965315ec8cbb50268f8770e4fdb6429c8133302e60e1a2ee105d398ed625dacc8b077505842a503259573534af8e61fccc8ffd8ae4807b102294733e84b3a5890e77a68ac16ade336e87e49f2cb658a96b4350aec290b89b76498a39c288e9fbac5609e982c41d5ab5350fda648cd853abd0e8fa19b6c56cf847e7e4899f384cfa1751c241f30e961c621d2a107426eb1586e2d4e8f087c261ce6330ea77cf84239a2a743a52ab466d78dc9134fc7558f9f6e87e632953f244da6be751ab3e30e90faf4b529f78fa57158d869b2fcf885c6332a10392e2b84d3f257421335238cc4795cbe0996d6efbef30e92c8ebacf3f0a9d5e8afcc30ce119bad4e852695c56b28c3f93f1fe2c8bd33ade95c3912dda74b2a5035b96e7db5a5b15a94a1f90b3a4fc741b336ec9deabdad10b5a33095c9b61b754ffbc858a0740e9d48f16129cd4e8575a34f0cccb0e8b7284eb3f23c7))
(br 190
(pk 9 27 0x619021e3071596a33f5b247dbd24b88ccea2b648cd2853c7d33ca43a14eed142bd68b7deb2a215ccb718ec7d29295e6b28adb1c9621c94ab507eb5e6c3a2944ab03a6c26198e4374fcb1fb2d44f9b9d0a203de85f26b4a606f3a589c8e6f71f434a559f2cbdb51cbcd6885d69f54628f95ca63984224bdd74fc7d1dbddba1a52ace38fb491cc39cd8bc347d1c894eaf9f6ea8e53ad74956bdc356204b1298fa1096e76eb5a0e6ea056a1a0b1f439a5fcb2dc763d7b86b74ae67894cbe792c4e63ead442b658ab5b67e3aab417df360055ec5a521cbeb7595a86b69e4ff058ec7d10a6c5d2b56b3a2cc1bd40379a3e82dae57399e2ad58b69e69d89026c53a9faac46eda9fac8bfd4053aad2b42fbc76f34abd306f3709f7a6fab7b75cb8ac6679298264b768f8944792e028a9d63aca3)
(pk 8 37 0x4b85ad39c425930651f5694a2b6a518975744a193362385119fcd75b352576c4db0e89f91d9b2c42e155885c323927bc8c843f6d01091fdae633c9569b29ac46265a7e1d6a45626511c1ba2f8c51e4a5706df19f285c272bd04d8e052aeb6b8f0a472b8ac3a85458d7da024feccf909665cb9677d0a2b0e95d1984e4adbd638264fc8592f305a6cfe2e70b5c04247fea6a3181b84945b566c4c7f01d2d33c80cd69263e9629db52c78cd1ea1ca4f796b3f24cd96a9b61654b5cae7b3730872db15f8d169258a6d239971f232ace5dbe85289856c047f129996258cdd3a3e8e7ba03fd98daf48b4fd5db48b51e2b46f8c6193336848ac268cb304e6cb69b9b62f4f))))
(br 100
(br 175
(pk 8 26 0x4399f335dbe5c524b45a6ebf0cd5d119c937de1f99fc2058e99aa4d42ede91e785361fbbc56b29e69bcdaa7e63112a904ce3ef5ebed7e04ca3e48883bd51d7375fbe4207369bacfccedab9379f8e3c2bf04c3e0f70368bdd72dbc363085a4a9451f09ab74351d1a1a99abd67c1b76d25188c431446f202d18849aa43292577b874cf996c816f29f5a29de68b817375a4d96e6e6264672a2698e34e2474dc2d2413b261226de930eaf44b8a1aadbdd3f3c944c67314423d53e847db07c9a574933e511594c734db4baa045726ddb4f945d5232794c56d23989)
(br 185
(pk 9 32 0x37307e655a91889cd7253329c40c97239f53d099f3c21d09087ac75473f3af5cf263288ddd9eb40d97e753d4b69b49e43909b8de6a3e0e878f3ba8cdb4dd3c2b06fe9e13995cb5d23d3089334a67931b5fb61e9af5ab6247ea0fbbcaebdf494d8495c561fb7342b2af4a27921ca65b6b813732b6b5368c35efbcc9b43936e22fc26f826eb1df5b2d4f5ae85159d67e53bc95da4c629e5110928e88db1e46afdd44256be4ad5135de6131ff242b1228a4c871ccebdb0866e6a2b4a336632b8e6617582693e6d202a53740c9e23cdc6366d8bd7e3be4667849b0e7d4a61d758e4c7db1b70a615fe1c0fe92b45e5b3c50a131c7857a3f1d6b6e39b8cd5d24b24cc66dfd55a02bf927514c0675d22476d8d5ec4ca26f29ea757ef36b9f468d883fea1a630eb8dd6bd76c133cc1)
(pk 9 28 0x13e2c23bbc036df644b592b79b2636d6ab117b32ff604ddec9a2d6233392a13a8d96c09e9318aeacfaa0a1597425a672d641bb0e46ef3aaa179846b443ac872d611c7330ea84d4fb2a120c5bcc2d65c35922bba5b7b32e13f64b6398a6161a77a7fd443b34c4cd4efaa4e32259150d8fda0965c48cfb18cfd2f36de11d42c344dd6e3079f216752f04c40ec409edef33302c0586edb77c97409a2d18ff0598f0e58918d87253a3350e53a22eb72e8e6ea52c2835caad22fac90366a5299a0b4977b4dea781e2b0ff33f62210793505ceb0b2b75cb54f6d885b5108173aa71d2c4bf4c8d3ebde5a9933958937b656b181f6442dbb269257059a75a5b3506b7d1eb5da54cac43b7a4fcb12fa0bdab5cae632ed649a27c2d93293b6b14e87305c886b07aa05b4d2442cac0c9a5d9f4398a762cad70d21d8777a148ca846a317b9858d24a50595c392b79b48fa0981)))
(br 133
(pk 1 0 0xbf)
(br 117
(pk 8 32 0xb0f5ade5a4bcf575cd93cc6d0a2559d66b725c0ec9b5cf3297087fea7f8a2b69b3bd86d44605ac8e53ad72062936c3624a77cfe507c5fd96b86d67ef313b5088cb9848d28879058758525afdd36ea7f8bd3c0927ebd881670c586a9e79aba15eec7bf2fce4f1091599a35362f3cb769ded86bd965c2f33b027af436439a8cfc4c35eb7e2bea4217bf4f3320666984a53b308130913c8d288ad8cd72c4d59327dde0b2da6d873fc45df9e4ef9b6ef4da7bab1ca314bd36c7240c5ea8bec45a8a957e924e8d2d849e5aeaeb53fddb58a6c76ebd618c6335edb29656a0ded8cc57f2d65d15e696488ae3f09f31beeda293e1bef36f0f1dbb99b02e7f3703c9ee5dbb5e8e443d5)
(br 161
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 95
(br 143
(pk 7 33 0xa619bed0a9257299db5f758729e3bd3c742fad16658d54e257d99a574294dae098848c7f0e9dd9104ff8e1a8070d89fe3b6764383ae6fc35d12ffdc36c76bd4142b44c3241376d3a7f81dee5fbf2da2b1dde02730b1b2477e82bd2fbad3a5b5ce5090da6e9b69)
(pk 9 38 0xd4d223b2297b83c721bc25b2b8489e4f81c8c62b97db5c360fa3ea3ba85dab4cb5352b849244ff3b106f85c5b5dd6c865496d3d9744a3d6984e505a74ce6959292c89e1b5c8d42fbcb2d304334e6bec70d4cb47c36d28849a69b141233f8590b36f0a74be570921c9ef7ed813de0b3dc19c9c222fdcfef36ee90c45fd2dd77d9374d49260635b2afe3d6f967ec851988f5ca50b2eb6f7de99181dd24b6bbec0f6269ca59ab9ddf839a4ba9feb54523f96dde8b976ed9e277c56b32bbccd744b5688ff360f4cd0db4da42caef7659b8c3d4c207d2312b8ad16f335af57d7796c7f4dd36ca44695963bcb15876b3dbbf4da6e5595d3a04398521b3bee36ea4a751889a624b635249d987032b88d86c47f0ac0bbc3d0677fa444b50b63b753a429b963a29b418a16b05cae477e1e9d84917ee5fe52d88b4405629b4dfacd1593344424048de42684b3faf896667f9b60ddf61b17df724871a95efc730d58744cd2c62a7439910a6761661ca5fa7bad3763))
(pk 0 0 0x0))))))))))))
(br 206
(pk 0 0 0x0)
(br 174
(br 157
(br 123
(br 152
(pk 7 24 0x31b529b8c41f7536d8e4b8668f9399f86e325a6c3192e75838d5c6eb0c5fc992f7f0aec77e2cf0ce28a9b72e57023888cd06248a5fca318cfcd0b80e2a15fad157e051eb756aad41ac8b42a85dd614179660e6e8aeb83746e5f215673db1ccdea45678155b2f94bbf9d7f4ae43e93cb0a88c1)
(br 117
(pk 8 26 0xb531afadd113307635f58e67bdf64c93655a85427da5e1c56cf5d42dfd3eefcdd10d3807270a9285a868a5632c7a75dd695b41f59c2fb5419f66a7ec5378eb26b5f74b6d379cdb25855fa59f51eb29d82fdaf3087ab3407c3f273db2bf42b5b5fa7825d5b49eca6da0c856eda9c84e37a992babf090d934c6ead4bac9e09572160c279b2d41ef467a2bf50d0b89aaff36f5afc24ae57f1b1fe0ebd10fe64d07eb3e5049d80e4aa5)
(br 96
(pk 9 26 0x5c86cb309efcf12cf9735ddf198e4b3db0c7a8c9d8472fc4e59fd9cb958c5670ad2e3537a0856bec55da09df1bc5747ceeacc1c660dd190cc5ebefe50b967f6114647a561097c6a8a22b38bc676e9f2625a2b993ae45cf9df2f8bdfc9681589bed7e3119f58bed3b7ab2853cd53ef970b6fc8cd67029d4be4f6b958252d0b57ca7a60c0d958c5ba8a8ca2e2f6d01e1a3eae1bfcc03836565a31464bb6e81514110786f3659b0d75d9693519229ebcf6951702a175f953b44977db2afde6a51d5a472270de932d9a5351407d2a0eccdd8c89703a9505e6ca3d3b2e4275f3da2888f40aea3342ebd0de434f01fc32828a464cd7259c5cb656217ebf65f80e72e7ab3becae37c19ed15723647d4a25dd728afb4ea4f2ba8c9340e3e6f4b3da6d52e912e69b91e9dfe85a552eb2706e598bf40a19fdb280ef93aae5ae3d3b0afccab6d4b)
(pk 9 29 0x14c9e139bcd74a84a52dbccd2b57e89d5d166aeb689c99652f853fc8b6721497d3542df65c0de92515e17072ae933138215c6fcfb1c272b950bcfb0e5592c628379bcf0a592ffd9a20e6fedaf8bccc6575e7c3667c97bd1582a0dbf4afa4b969b967cf8c405d49fb9aa692d1677e4e13b44ae6f01329d6f4ed20d652653b4d9cae7ca65cb4ed1297e53cdb6a3f07e0fc39d2270533c6fbd3cd2fcdfff25f89c1c6568a3ec9bad7e4b41855e6b607754b8fdea2d211cf92add643aca3e09bced772e632bbccaf6f4314a4f756e8de1bef467dc504c99a85f4e757b1d94ffa2d4b5479b45e828b476b619eec505a4e4a0de27c319da3a4d36ad77e8dd278de5e5f6389ccca846be9b242ff669db7e753dad47a5b593fdae3b2b1a63e2e61ebbabec57065fbf4a55f593451dafc8deb2ae23e432946c968b7eb52b8f504d3b56729950c761693215ada0c0e85dd7ac14e915ba9a49f645752b529bb761dc126acfe62145fa5e63303895d6eab2c4c5443272cffa51eeb0a95d4644cbab52bf12883d4ac865e3b0af297e0e4b01fcc870697d3))))
(br 143
(pk 8 25 0xb22f27a2e530d82c2484a707da635012161be21b1db44b77e3317a13b4ffa1934ca161f219d81df65399d69e5a40bf6808fa33ffe1f29c56b81ddcad61866164d6b9ec7dd6887695a4d69bfecad7573ffa25a9e8885eb3b5c45173d935b4fa1b77e3fa6ed364b20a5953f31296505c53ff896083eb35a56a797656bfc7f0147df1699170b3bcec862466b90286cf243d2d72fc04360b11092d9e51609686f88a9c4a11d1ef6908e52ced6fe2f19a1fe96afd56b589eb3806b3c3ae4f6228bbece20bfd07ca6d70286de783ffe86f284f22e7b5a3eb29ad05aefd29ed2d45c97d6b29ada2fd12ede432d9df5be62ccab5747acaad45c7ea1ccdb449fab3b75c6b56538ab5bf83779e0f956dbde6da5312af505af65ff9b)
(br 119
(pk 8 25 0xd73a94dba0bb263b89ec3feec3d75ad17d0efd2b5d47bb29e1943f5a5f7dce9061bf4ad8d3d21e86fabf41cea3d41b6b5d94b6fdd12b5ac14d91e9c405dfb7d1479ef02a13ad7fc6d3d56b4eccdd9d1acffe64516ac9cf757985e05590bdc4de1bd0e37c5471dccf90b4fe2d8ffff1fe6fcebf66c75dd268273797df73ab2713cd9c1f1cb26e363bece27d89facff09f696767cb3a68acd24ad2e981f0dd69e6536b0de5e9d8945e5f7e2dcdf6caf2d3ad2bdf2e57c2b0641becb2bcbb54a66b1fefc793ccf3533f85d34f689df66dad12ad8bffa56baa789d07d1f05c5dff450fffa56a784ad6fb1593a6f38accdc3)
(br 115
(pk 8 30 0x241787a43d6cb75796ef0cba238b987e5d90e6689c5f4e03f9e1785f4ec75ebed93011dc74cd62d35cefc679eec85e65afcd60b3d9fd7c763881086288571418eccd7d849962904d17796bf1c57d1412eab22f79e3b21139acde59178244e426b538fe442132caed285128ac0569b44dcced9412ee61eeb8973b653589713457c071135d9c7f3bc6fbd9a6163c9fdb7b28f921c082a444a6e6bd9b53d90cf3b041bcf50c360220f4bbc04c6da498ad6765828a66844bc02f243b90be9c433366d4e2215128b57ed6d31d80572f6b604e176536a7432b99a128306f867b41072cede5fcea78beacf5ad)
(pk 9 36 0x865a1689fde5feded129817abfe3f8544405e65915a19ebce86d36064f7793572f7ccd0b5a764ff05b0c08d514fb0f61ce8e5c953a856fe0fb4af7e214a9c6abe0a6cd9fa82bebff2c9fe5e7559d117d65e47c5675de5f99bcf321bcecb585aef3c8a4be055cb480ad8d6160f415ada176ba86ba5450f43e66aceb236f7de8dbeca3e01ae4b30cf259631e5d6fd836246bc30719a11bef52d378ad6b271ac2c86bf36ca17b7e42f8b131fccf2ecf36303a6d14ff25c5e9d0d80967442f4eeb9ae24f3d259ff86b8621268d4cd5b110589b94fa79a6c391f5adbb6b97d07d3ddda744ef7cd6ffb282cac7109c57657c86d74f2cb5c0e4a1e9a6ca6bac190cea6bf9acc3517a7408eb0c49653486d32acae8a09f3ad378056ce2ff8f4eca72fcf929a6dd49aafebe8f46a222f012d7b0ec7d0fa47c2bf31efbc3b67a0efcd30b7fc2db385ac98df4d57be49bfebeace25de40a06c86fb4816cbfe254dace792f89dc4699d9fcb69d0ec49a6d6ca05e89ae10f541a282d94672220c260b094f29c1)))))
(br 164
(br 123
(br 106
(pk 8 23 0x490784c2be2ef0a3278be4c61fb6f7986c2fda1192d4f11b3a71d85b2d2501fdf903a2e1b0d2d98cb5ec1ac20f8a14966da13d3a0d14365a0a3e9c972d79e2536d6d4c41d394d7d79ef3a1825a97b90e632d571ed4e8a115b3f8251476d359c9e65a2c4efd1281c5f0fc4c1f24f6deda17fc4cc7bd32d98d14b433251dee822542dd796b51ebcc676d2b9e2396135233b6c099fd66b60f6262a0b5a632de712f8acea65e61f8a5f20693ed0d8cb36a5f6f0a654226ccb325196ae3be2a6f)
(br 160
(pk 6 19 0x18f1356b2b0e04addab2ae03ae59f20dc19fea0dba535aacba98cf9dbc00b1abb6ad565d41ba59b7d98b497614d8fef3)
(br 178
(pk 7 18 0x1f25a13a95531919c21b1a9dab32b932296b41e46774036e58b3a72729c3f9b29cc5e62a90c4b755afd0493899eb02f53eb5684ceea2dbf894eb19611383a3f68fc1fe7c3b29c76a6310cfb2e530fc9c8cb08c5bfbcc670b90d5c2903c8d6b4cde5f4348c878266c7686498a76a07dcab45ed32ce3b14eec5)
(pk 9 32 0x55f3e8a7c96dae63156a93a9bd0caa728f7fa81da4899bf8aae34898d8f167c53956a933f663b0bc02ad378241eb902df5b7934f11b21dae3b3ad5256d381f06aa079beae6c391720c4aacea5f4559689154dead3d9e801df506eaf91a5eb140b7d1e7889028ded17b90e1afd1d956bb111ecd8c63450290ed1154aed3a583829c5da5742413fa45d79b14db4b337917fd319890c43d7087f47bfe9bc5736ba1d97c6f45fa8cd5ead77e9e8c48b8de7e80d56755da6c498d161bd2facf38685a050d1b36ede5733c5549f2073ae98aab665832d595065326869770c5925a0c7eab1dbf4ae9b46f69d9a6c623fbac99270367ebd84fd4f596cab5ad359046b76ace5317db90a5536d336de39acbf45b225902bd810cc5b56f5b69077e4b3399ae85e333b29892f40939f0398fadbfb8db462199cbbe3aff4b67f1281bc76249433cadfd278389965eb027f75db7b4cf8b28d826ce7ebd8bfb42f398bb31a995aaab2433fe26ae13ff4765b258c56a4519b18afa613cccb75a16d5cfe2b957cc31abbcd6aad6e83fac331cb8ddf049295a3f6125dd617))))
(br 116
(br 96
(pk 7 29 0x73d179c44fd86e7873056b9fa87657bbcd5f93f6324352836b5063dff97e8ce05431380a0cb41643793afcc744d285549afb41b9561b5995d2185582de72993e194a296cc7a6ef56b9c5a2aa5de2b9bafdd5a1b2707)
(pk 9 30 0x369cf19bc7e4c602568625e9d2aca3c2a3f352b72ecb8678433b33ece7c331b25c111867dda2ad1e8d82673cf14315d011ccc56ab2ca1a6fe45943b4418b556b267d5aa7330f7b7ec7e83c7337d5a2d073ca9fac9c220887b44f89bc0806cbac1137bce0b37cf6b2e275211c5641e616b3ead46b5293c67d7cf30e75cfee8c3202eb3ada96528f2797ca504df65ef47bcd6ab67bbf5a279fe710fa919d5384b8e6529ad65fa5f1683df26d30cc58947557373c59d2ed11e972c16fd6e62d6b9b6255907d3bec8716d14d64383c17fdf584c6b759cf33559f2736e13ac21dd18657d14d630c9386ccc27e33a8b5fbe8f164cfcf4c6bbfc6b0b6eaa953201a75e72a96ba7baa298775ad8a5ca2789456b7bc0121f6a2a19df39e317a3cf959a0cf235a28c40565d8c11328f05bad196a46f0a9d7faf30dc2ffd011eb4564a7c2712d94dba6fbce1d70dcf0fc34eaefda90dfad73eab7bd1979985d68cbcfa9454a15973186cdfc54ae95618ba98c36f34a1568541c5a7f))
(br 109
(br 139
(pk 8 28 0x66b312633a2e7b8ae666865d9508faa5d7e8b9b4888debe4b86b2f79dfde1b3e407125a3dcbfb9605552d104aa869d7b487fa69b26e9bc7b8a03910e5a9bcb65319b984baf6f270136e83cdb6fe3365d4177e8de5314b970bc886895945fb046cb4de76968b264bafa113787a7db972ec72aa2abd872cf905db7acd2765326fdd0be2810880eef0295774542137444dda647a13fdb689f0c498e9c64d4e82ebd0175afa8dca6e313aa9ba79f221e77a4c22df68ad43dd38d3cfb45f7ecf4dd1529f49a2cfa2ce844a68b0db221e10af9ee9e3cb55f3ef33ecde2cf4ecf8d29f643371fc42135c8c5348ae1)
(pk 9 28 0x550b466e102f6b98f7dcb5e726afca75ec07831f4763dda85a3c97d96884e53e14ec303c66aabe18de6be7905a8bb4c8dc0661feafb45b56a6957a3b3dd912d4e8b6d591db6c0969af476da9d33d7c3c12ddf3c7def37c07ad5a433dbbc4884520f79c5ccdd149ed2e1286cd654b4c864527b271dfef7a5a7ba6886486cd1a29fddfbae9d568668b79dd686276e95af25e569e9bb6a10cb49c7e69157bcf26325bcc5e3d3bff50c6365069e043ee7b79e7beea0c5e9ea61de2d5f452b2868bfd3f4cbc2830f6cf277be3f8fabe4bab4a6440929ca76d85fa286f3ffadd418fa37f7b32c4a8372e2907a2dd6d7436e968f6df0ced57cdd538bc190bec993277994c055bf613c50fe4f299ad7e8a886e33dcb42db54dd796be24ff048d0fa424d6894f6afd05d29d91e97a3b12bec1ec9e987ddbc4f1dfc41dd38b4df1f40379edbd9e3df3b7e935644fa75ab8c4267df157f3fc7a67b0d685ff7830436a3ebf477148a43537e8fae333cdd0f12acefb026e8840415ad226f))
(br 193
(pk 9 27 0xc4ddf6917f7889ee76532d0b58c57837983ac9a62d0d2f25a4f31bccd653f715cf431b3a91fe662f8732d029e6a514dad17ae85a77a9d3a7ee9f73acfa830b6b514548732ca95b616889ac6fb8b7514f7ad3f54a4eda7989ffa832f9e656feb742722330afb9faf3111c826ca3339b69a6c878da676a1ac3fec27d96e8fa1229489ac5513daeb46facf594c7ea78574f0389db9ab795bff40a7f808fad6595f2b77453d26e8a9a6730f15a1f1456febecbe632b53c6b3d45298ed6add590482f68f703a4b3a67f968d05f6907010282cd6338bf065a3e92eda6356b2aca2a74a6dd5a8abe7a20f713fa8add03263799e6df110720c99027f5ba3153aab28543b3342e1fb6bed6be68c602d979bf5a91e64c8c69cf91cfacb8bce21204c441c230b915e42f250adb6b753ab28c8fefb57558afef73fda22f34d92d1d94c1530a7bad06caad7d86ca76a5ace8a64f3d1f43ce905ad594be4f7986aca74e617d3dd6ad3cbecae054e8094d0e1cc485b597c8086c871eab5d612a52b4ad1e94a5f1cec8084bed953a3eed073a756ac91164089ef3c25b1da7424235a830dad554dd8be7)
(br 102
(pk 8 23 0x114ef88627d6ab9bc24876604d5d3bd55b41ffbc443f6e6379985b37e90cf7f2b56a398fe2a16dbed619e115b0cdb59cbd0b04ac9cca66932c1318bade7cd21677cd2f36a56b18a7064215eb7cd0cd5603fbcff109ef4198ca6575a4ccef8a8975b53f231039543c595688ea497078cdbfb08c650bec0e7d653861d9bc37d6b7459eb2a98c875a6677e12b53c57832b6d436ddf1129b099639af454ef25ccb45b696c7e0a8cf48c2d78677dc6b2dfc732b94dac398ed56277cfbbc7652a7e442fdf6a55b695462070f30b3d6ad6f759d7d4fcbbc247317ceca6f3db7814c6310102e0c5e2967567efcb)
(pk 9 33 0xf72f8460cdf1674f86359895aa50170fce430269f942d1ae0d5af3a190d3c0a24a64193d4e5f59d726b37de7149bc2d65398974559d72c4dd60b65299f4ad05ee89611ad1fc0b6479615956a75ee054192d95fb6a01dd6bd59c7d1d1e2e7c626ba4e56abb6f1fcbe7ee10cc55647363309a7deadda65688e60b698fe31c321da813da6ddd0e7899fa7d15e0c7895ec8a777e748dc5a6db52f60cc6253c938db91341b970f0e514d62d12ea62519a9e67a414b4f671bfacf2d6dbf93de7daef3c0447bc36daca833185a311ef67fd5a8ed06636dd4844721e5eee8663f277132cf643f8a823fa04c79cab26309115ab74b61e294edb6b41cbeb4b866b285ccb2da9c44ef98da9c20943274ec4c8c41617405bad33beb48789837610fc36b55925cdd2d80ab6e59479dbc5783319289730ea433390f9c209c58071ca75bf8a56d7d1324a16ee9149dddc4d7a04c72b23fb096d2843f4fc4d4b6f0fd85e7c36121399b2ad565b556fb))))))
(br 163
(br 143
(pk 9 26 0x434e271ec1cf3999fa8ddecb84557901f4f7d05b852e539794ee21ed4fdfd6027d70475d917b226bef9e77f9843b7c5de78d40bb4c385a171bfae3e7f41fab81fc295fccd7afe19bce1d90d905160f7e230389dded2eb1eff6d4d32fc1b87dd057d6b0551f814cf7582c438d17ecba7df64ff07fee1b432b81c8cd6d27a3881cf37ec3127e88e186835cf6d79a2eb203df9eeae59ca593d5affc0ba0b72e264345eb51a7165f5e9e4e30cab6def33becd394fb43f3bfae6c5cd390dc5046a7b5abcd956cfd3da09167ed3cdbcc86161a39ce8867f8b783cf3eb1eb2ffdb43f77839138cf681f8619f9df843edb207c347b0e2f795640f7fa5069a7e707c9a0f592d15bd4e098d03d1fe81b1ac0d175f45a7face717fc5e0da31eb6bce0ff9e21bcdfef3d9e08f2bd8a47282e0f6b05a3f0d81e6c6f824b40dcbd6b9538b7a6de6f3aca7404c66af7e07c5b4c8b3b6a77ce5779a6cb3e14593b05c240333dbb35c30bad)
(br 115
(br 234
(pk 8 24 0xb37b206f2cb67f99e596175b12c5d4b6570d4143258eb81575d8e51ec52f2d66b4ad4146e1bde1c49dcba9c7abd3aefa389eeb4ad465b04e81c13ded4ad41ef2f3aa19b6c5659a6131ab434032d1a6b6ff8b5d6378f1c3362337bbcf64b2ba089b5f48cbd04f79326e0b934aa03539360a59d68eb1c927eeadea652ac695a5a3db589b01bac726b753d868b48753b34053d123ddd75d4367a8612558cc346dbad723379a413797d1bd89365584d390dcf3dd0a6d8ac549625b064310b85b55fdc5de333bec8f77d0d5695ac659ca41570b1d66daf96dc62ef6f37c7246820f5d73666b49ed0c4261465dbbda603da8cdc5955a058d9d)
(br 227
(pk 8 27 0xc2ad46d217908f465ad2f98c2cd2ea9b1f832fb99de0e2cc9d9b03ab5efad55fc52330b2d4bd95c40b125b036fd9a17e6cadeab55965864302c0e2916b2b88cd1a050fc5eea5b5ad6f219e597ab4ea46057b33435fe6115afa2f52e839e87e5742b4a3761d6ab96de7b79ed37865941303d7d178a45a5b4633750d833081441af815a72987a86c4b1a0bf041c2fea9b35dfe4b14926b916b688deccd0d651204edad2b42619d616e15f8f434ae66d9b1)
(pk 9 26 0x33cea14c316cac4e5e21d9a108adec0f4643632c968ffa335e52ca9c2c23a75711a9c685df53dac99f2060d0b06b18f796b48b0b437f5ac9ae6dc409e6e2ceaf68526cde15fdc6f42a31486c183797a74424ec582da6da290d0bd1c10f608e0fcf666ed2e61bdf09c972ba2f2da6d66eb31c1ac94f840f0f6b5650d04de2ba2c4f7f6232d8ab4635d85e7b13f521cae5f1bd96e6ccca3ffaa4c5f56839ad6a1780f661b2b8c51f233d173d47bde29fa9ac3ffdfcb9b0f681d910e3da070401acc1706cb3de82e574d8c51f092d99a6b5a9482920dfd8b3c59ab4f3953a6b538a565de8256f51eb5c68b2b57b711657e818486d5a5b33db983cae1a544f5c032d04f648c9d2b3dc49a7957d3195c0f071cbf780fee46cb84b26661258d2f40e1246caeb5a162fac4615f1ea3e9bd723f64b9466990936b39465b3ad11b5936b3deb586df)))
(br 192
(br 123
(pk 8 23 0xf03c1f378f6ccad20c3d5cd7d306d6c433d8c40a5b6a0db5d7a66966b63456d995fcc1bc48bde68b2bbd4ad753c5ae3d2b837e6669326982166b32e1e39413dae455939593f31426bad853e6570d128b42aa883334dfd6b2698f393a19ec5ed484ca35cd695d7599a5509da078e48b274655a9b412359ca1391e10ae0fc4d050b89c0a25f6f69848e645ebad41beacac2b218edbf)
(pk 9 23 0x1bd0cddc289f08438db0b6bcdf15affcae7555758278675b531bccaf7e7c48d6c61ffc180e07c75b3ef2590c6f4c831740326dc4ae635979e5a751397e7ba3b52b936db03ff72d14ede3ff6a1a0b6d0fc4e67c857115bbcae637569886742d1a55a17779be8bb5cae6b007ff38c33dc71b39b03ef72f1ebccf2daca2406e988dbb5ebaafcae3939c3653c98d061ed90f7cf4e96c23c230a32f5fda906b2462716edf95236da97f6456712b97d2d04c5b6f97ec29d1c9088dac52f61bcf70d590f57e7930cc59df5706b1a0d9bc9aca9178f4f2d757b3025ef0605b1ac968bfdab2cbde7b8bed9c68375c6fda834ae19a9148bc562d7584c0dbf7fc2b37f5369b61b5d95a93d9ad64ab3acf5ff9b1a9be8ac7b358d2ccb3df6185a5cc972dad56585b57ecf87a6a437f79a96ffc5952eb3d8f7ff0696b7659b3e09c288333c3de729ecb5d6a2cc3d64cf3798984c04d0c85ac5e4e01f734ec99ff573dd725d934369928f428afe715f5c5b96df41b589420e52eab9fe138affe4b30892ce6f02c992d09945e52cde43d3ced5ff07c72ca1a6b7bed094d6644e977acffd9475a09efc6f41afa9d2d91c1))
(pk 9 26 0x5bba9b3fe24faa3e24d36ff80fdc34ea06e903807ffafe092febffb942e2f0a83d7ada9d46169590cd216e20b61a1cb3f317c6abe9ade583ccd5c8bcde0d179c4b69b2910cb573ae4eda95c7b16ede6310c394666bd10cb768bcae83ec2071e6f60fb767fa9917b5fcb0cd0d8cbf3ce5addafa0f17b5c9c7fc1c166379cd834330b6b9fe5635d1bcb07c42d285fee3579e6b3782bd4daf381634f79b057a9b6e5b7857e76b5a09611ce084328f295fafa0f5e9bc1af6d764c695fec98b79ecf3c27ce1aadab5318c9c36ebcf07b680faf5a79c065a29d9b3635cb59e21993dd379794e6a6de12a6c3fad5f8a8033ce5f0427048387eb9188696d85b51f2baad883781e6c16568abccab42e63159ad7e556919a195cf479d36eb5ad25f41274e6b979fde594e9fff70d4326f0856275a96bde636b91bac1b77cd967ff18c7af382e324dd915de407b3daeb46b618275836b44873552c957a81e392ceb48d4caf564b305d4b32775837361215aab0d8e5))))
(br 160
(br 115
(br 227
(pk 9 28 0xb615da51959acd89b679539667f4dbbc3c3f9c8a4cd29c0991303113a3ccf926ca110b230fb2f62d113defa607ef8477315d7d7be39a4c197ca3d927d40f5b53b7c04c93229a0fe4644fa06c0ba83f5ced0b74806c80a2d7540c1ab96c42f0fe4585a40b1e8139f07046792646dcdd4f2c7538fe4b87fb229dd822468575bdd678216f3f962f67fb2e9060b99a425f41e36f0918bdc48537c3d2f068f69c8367756510abfce80b6c83db99e8ae16b38710bf700ad8f652598b8fb04ff6ec43a6179620c81e8d7e7b42b732c48589bbce29d8a861187d688c56ea4ad392e5ac9f2e5de4efa7088c7f13f884f728981e72d841a66a0d67132b6fc67817640609e7dc43fc30cc18fba338cdb59655a66b7641f7c736e62115b67c23e9acf7cdb10ab4d77e019465eb88bd6cad0bec629ef88dae19ee3d439d37914439b71b5)
(br 213
(pk 9 25 0x5eafa6d99ab3188cdde394e8055c4ad203e100d92aa7489c5de796261ebf698a572373c3f37a796cf9354cf16f9705c28be913d84ce22deec52111e878b120633cf4e2b3e44d7d4175fb4d724272e7cac5ff650d45c52d73b2fa5e6d329c47f33fbd9aa42ab8169319e4485d1b49542202f3660873860765f0421c28319f7a1ebd9fe3885ace5d99666a196e9c61227b752096caf623dbdf020f03d184bb13f87fbf4ea1c503eb46ec5b0f1ca3778340ef60dbe8724ae5cad2d9488f5c4609c16130a09cb1a95395d32c4ae5d6c67366ba08ff7ed6233de750dd47fb50f8911a67c0f8256a36e6be904d487ad8b772b511a0b595a3b23189097a6dab5c48501fbc7b83a39b3bc85826b32c6b8aad0d5891e112e8bd4d212e2685bf2ce3b436ed045e715f56b3a6f)
(pk 9 23 0x2fa2135b89a3672d80ec60f539ec1bc882dae3b32cf66320ad8f2d634839483d42f3989617b2816906eea20e94de120a33a9bcc38990b7e113fab6c4389b6c608083d5ba6084de6b863bcdf6a69a9c733dab67406475bd0700f7966fa5516ce4b1ad0bcfe388843d2090f5d3d8e7d7d68ab5950dd674b3da87b3990a12b3fdedbecac7aea9c7a962bffc23860afa0d58c506da95d0e683a92093f20defaa4cfbab6f389bc1facce7c42f7cdb6fdd4eb2dcce2668ae5e29fdc04ce49986c5a6759fc218a4538d687f90a6da610fbad966190d6239dc9376b1b867da979f3cad5371bb6904e5187f6b352318448f483a7e565b43f215cb96db70847bd6a616b3beb435d69c8d67f2d02c822dea5d6e4f6860591015690b3a5421bed482db2d4433f23dd1b595df35df)))
(br 185
(pk 9 25 0x39da461b6921e53887f23ea4b8366ad3babeafd943d92f0ab6626ae80c9781fa903f0d8966162d9cb884627943168a4b5d3ba762da980f1ea6c191090a0af8b7489671895d6a4523d216f4217c708bd5a1480acd85188d4c215b378bed6a6c047f432db581e5b6ebadff3c86cb1d4919a7687794ad861a9fcf653059ad5cad00ab9215b1d82c5e3d38b74a657f7b1681363b58fe1d8116c8853276352983cdfd7bc86d126c6bfe0d3b3195ce27d215b98dfb38267153b74eaf62f626695307fb1617538885a9149d9a91b26f2962c28c62ef059ac7d825abfe610b6156d3625dedf13df75758267be09edf044de1be984373af9e03e2658a6dff6531b4a1ab79ec08b6d659d956a6b5f41e7b1da9fbc6de7a0b1158ee90ae258a1ab8d25ec2178b97630b7e0a6615d64bf5dd1f4b67b651db486ce8dd4b8a403bfbcd6a0995472b34673)
(pk 8 22 0x5a8f536c9b97779c5646bd69ef65ac037adda09a7a905e6e5d7a39318f5de86da355f9f47f304ec2de33ec5b78bc04bf355f41fff255869a70cae4de3954e61aea4728325dd45e5e81611fd18723f8081c67ea749a5d488ea4bb5d190b9c95d28f5f9874d885a3f375b40d37d6a6d95d7bc16779f4ad0d6c55c4b9188cfabf8225c6677f5038cfad4664b9c44a25f4a33a86e28fdbcffab9a6fce63610ab439d3b746539ab4f41e8df51c4eb5a6f418b3bbe0e0dabb13419d)))
(br 166
(br 143
(br 140
(pk 7 21 0x5f97d0cb65967a2c1ef3233da28248cd4f3b53ddfad79d3587b1df7918d562f74e81594d6b3c385b33f5de60f910ec84430b7eae4b6f3ad167bd5a574960dcef89903f53a1fe83fad6deb32709d561220f2ff62af52163fa8cefe0f332c6d5f179ed09d94cb5f8851f464e5d19aebed0b81c766bf784a99625891038d4163d79c1f33ca6f361cff1b)
(pk 9 29 0x56b6d3888951f9b36f99be39b58d60a21691790e747bbf2fa09b4d66a198bf5c0feb469a5362742e460709d5d15d559b6fa144ccd872ecbe02f756d88d62285ccf691cf288b899f4452741ddead53b4c33b0275750a8cab79ed7f62ef28f08cd9196266bea75955a4d7b9374e6d829707d866d2f275ec1e53ad8825f14b36d59dac4bb6b29aeb44500d2eef237db29ac885e6d23affa26ed4bb650942e0777809182c7d111d8857ea63ed4e3136df7a2efcfb5588b5227692fd5d29cccbf052154c8ccfb22988fd94d8d2f901ef092c9d86ccc71a2e6ecc0f5eb8cb63d6882c36ef4dda80648fe98990ba9ab98fb3304e67a5c728439e447a9b68acd0e28d427827b9c70c4ad67bac94efc7eb5d6847c1e6c76b2ab2c5fa58e93f536457e588fcc3987a7b27eb970fc5e8738ccf6f8332767cb17da4cf758da9ae71cd9e9e7f78b1a75cd69a4ab123eec61ed2d))
(br 115
(br 109
(pk 8 31 0x14f65ed93833d8a4931f296055c884bd5fc0983a269518832d3d04a5eff2ca0858099a2f726b21e7dc32f4efa7220791a1769694d2be6d1fb6f34be4bbb117c1b164b9df57429c95932abed7c2fe5c972333209a60cf682e877e59cdee32fa37c50be17bd84a1eaded110fb8085f0dc619897a7228a37ce90ed4822eecad41e8b085642c233aca5f3dcb45f14df4236269ff93a044e97e4cfb2fc320b86df8478c6f2c629cc0fad)
(pk 9 30 0x3886f710b5f13285da595de2fbdb4f2655b44344258808682ce61c52e66ffafdfe6938c103c761ec159d54b286fd18a2fc9739acef7c3437c13965b3bd36d61accd12ee2ff0f57f041dc12f9af4ce30f68ace2f9796c58a5e2d388d623bc1daeb438c1dde557fd7e4b98da4b6ff866920dfd929c3f6533e82e499623d8d2c4bc2dfa51596094e8249be41a02d659668342c1a03de77a9e6cf73bdc43f6945c3596743286c9ecb9f7194fcaf448f6f8ac6b444bba63d3585d091320dd66138df630c14d6819c998bc3259f245b8aca09cbb4fb88b9333f2691a45b147b48246331649d4e79f13c12309cce2cefe12dbda229cdfe1387bec4bf1835acdfd3aa75f12910e5fbc1b574a72d9af68096556079b1d96405d10322f011f4b62d9dc1008d1ad7a458244f7c37d9d2e0b7054e46574bd64e322711986f4b8e37e3ec3f61971edf714795d2aafc66fb1eb686c3f695986358256496438d2adb6b42d8cc83bf012fee45b77c72e8b7d99f5fadd3b32ee33968a078b5ef80a2afc1917e1b1317cec97b1d7))
(br 185
(pk 9 34 0xda2d718bc427df2e6dbbd7e669630aa6dda7566cabebcc1e53affe23329decd28c996cd36632129df65e4313aa9a7fe53bceb4ad3b1f56c0d065be56b5886423e8edd505cdf17a9dae8c07b5cdb5faf5bb53dab892e12e0362f379e4d2ed871737be79f699ec989a588d3b3ce1a126358bdf08536b4b55b1f76a86b9d73ce7a1d9783d29ca6d4e5ecc05ae0d3b77a9852f7c86427d3ed36ef230f35cc6d65698de764c42b12b4f5c4de16be221232aa9c975e9101c07637d89caa588b5e7110dea6d9b5997f95deff9c47d059ae0846a759c423e8dee2d2ea4d9188d4d67268faef699becad70436a6a34e6dacb5f7c0459dc893ce4618ef9b32da8d3a878d28c83cd404ae86a5abe8cc44079b36a31cbdab2a32028b55b13488d760f16c69969bff972b10a5626af8bcef7c9314ed5a637842ef37cbb0589d7d651ad327c7a842b13d7d83d3a713b34ba8faef5982c76bf7fc2f22588d8273)
(br 120
(pk 6 20 0x42e5dc31a33b44e613fb87a04eb049a436b2cfcceb3642f06da42f5a361336425ece511b136db504e8d4ce385)
(br 106
(pk 5 13 0x33b33795ccc6211e9aed63b4a16d2c6fcf959)
(br 178
(pk 8 27 0xb15f133628cb6b8d0aef3ddf8cf5b4173881473163c6a64612c11107b598b33504becf1132c4ad6125fb5266326b10977968d1317bcccb12919996b5a58a98227cb8b1dae32b7a32996ccd32c1e33e0b894e233ce26d87eb331a3e2509331c42260a7627145b6c8cf18cdbfa1426fc9b5ff79cbc1378731f5cb8ec35d506747b2332cd6e39420e37b4d972ed7694dd505626a4b5e193e566352a3d7e6f344d284ef99685198969c1be7137b8c2dbea0b9ec86d6223d894e9747d3ed1293967aa74ff0325e0b0be865e73198881b8ba729cde7bed388d4a65b35b2a0d6a8f8d48cdb4db11eaf629faacdfab459d49a91cff2e8c8aa76d9742e72e1f19826fcf3e1f929f28fd88dbcb89485c4a355)
(pk 9 31 0x47cea73dbf9cc45aef7ce2b3ae4b64b97cf60e2a9a85b5a1cc2d28433fd5afb47d650372f695d4a1631b4d9381a4e574447a331dab5b6cc85bf06c2273569c5723d0df367b1df795b6445d6ac895ac3fc626aef9616f5075906d93ac9bcd626769e5844c85132bd665c7f72eb72d36121b044caeb3ef37c4f610ba837369d078fa07d680fed6886967d4de4de5798a3fdc6b7b26c226223b35ecf79646b4599f3796ca61266b7639ac45b7c6f6fc2b769bdaeca121b754d8992ba6b0d6291fc5e220f66f35fbe27b943c614d675324ef3e4a12c4ea73e31f5060b3ce51e3fda80b28f1b6fe73c665a58c7c764c919b219e535d3e4aa8c336541169f25597c3f5fa14ae8ea66712d8fab54f95f94cd67b41428f47665b3de71d8ad617037844e6aa71aba4bac9c61bd6f680ed67c8cc9c0de4fc6da8d95df)))))))
(br 185
(pk 7 22 0x53cae58715c35faf436f3f50adfe37def9ccb9d12ce7d127e78a7add7119672d43af4e864e9d96c877223fb34b62bfb50b7aed63f8adf6239a9afa58b5dbb1f57d4e96c730f6522c054a58bd8bfb1dd)
(br 117
(pk 8 28 0x461ee30d32c1bd447f13c9165d057b5d57d4ead5adebd25cde25ffe2f5a9ec3fc133790822fb03d1ac4e351e33c1908b59bd7d1b1c64b9b4bcde82ebeb766b43c99c61bc8505c873dafa099aefc09c67c3c4ba32ced7b535ef40f232f03cecde793dbef8d7d35d382f17acfd3947a0b8896a8cb3b5b2636d54f6fbe35f5df16702ef9fa81bf889dbb6febe8ac0c91eb88df6e304d7edfccd6b3cf6279379ae5e35cd68c465ef33dba884b6439e5a55e98caeff059f676df03f2ae42123b2dd)
(br 155
(pk 9 29 0x1fe874ec364d0ae211bd4171c60c1345fe8b3f5f507c5bf3274df32d6a3ea0d93428b9a9d16b390b741e06e1bad0a5b38bcefd6439affce3b2fa4ed39bebf3cbdd5907b976a516032b683fb09dfd0cc941ef3b8afc35e6eab3b265b04d4edd1da15659f10d07fa5b4295da4fd7596da41de7595f8ede65e165034e90887d5fad759c6cd65b271fa07124328b9f7efa2c0c9e23f448bda2b37d4d83e63696d3adf67883ef3e4999f31a9db49d877c50a5fa1ac85f936f8831eb6beff40cbdf11434dacb4435e7b54227fbce8b538dd88678846c5e795958a0f4c7c5637e58dea6dd44ba2d1809ac44f34d94e2f6266db264bace4d8db7629210bfe2219bedaf72741af5168ca719f121e1170b448393a15b47603b1a1706c7e9bb101f62042d58bbdd4888daf8c41ad5e6866335d5da3c6719cd7d22d7e744d894eafc9da7fb593541)
(pk 9 35 0x32682e7b6b90ffa86c394e5e289b2604ed42b865997326864fdb540c8f4361af50f65fd63bf8983bfdbf3f5ad7c53acdaf19fb04e20d4f7bdc5edda0ccb7fc5a6a55da5e7ece35c589d62350b4366b7b1eafa092e5b2272fba3c32b34edcc6a3aecfe86bee53bd8bfa517dfe3d0d7440b4cd7ec42d75915f86a9b6933e1bae4db88bed6059ad6ab16bee8ffc58d4cf8e4d69b0d775cbb8f132fe092ea50d63cacc7a7fac57d7be3e8d4b6cae5dbeeb1bf7e16dfbd62b968ffd269ff85ef6bf1a9ad4a1fb8ec9bab74c72d0db2996ffd9ddf5f25c52aff8cd48be5e3d31c6ac996efa6692e7b72e17c138b763971c285e4fe58be6fbf419eb6589ef36b531bcef3432d8847ebd6f0caf86b645b1d9e97fbb0d5fcc59d7ba3d8d9fb932f3adac5be316dc40f6a559eb4198d623d058fad26b0d9be3545afb76716e92e5b7191dfc1ffd7fa6b5381405e70d4fa1b08ff5b48193cacc05e7b55d40abea9cb6447f9fa446af3ac968ece27fc6afdb56ea094a1e15f7f651eb263eb48ec6a8b2cea7695a8841ea51c92ec73adf96ce275ee9ffe3419d14aa75323)))))))))
(br 160
(br 139
(br 166
(pk 8 26 0x1ae020b59837a2096d1538db4db8061e8d0285e4714433ee0cc3e6e2693b6fffea349ed90071b467558bcd26f64eba2dba50b83696aa4fffd0372bd40e6db683e021b2c7457a03caafc5effacacbe9137336d25c650515f11f8210372ff501d258cdcd617f4fe867b4d366184bb745693cf83950a1967878513e7fde74307d475927cef9f2b3473626d64cc1f0cfaf79b401bdca702b52954296e8f44fd59b9e0bce44a9ba54e78fc2f77c2fdfc6a76f5329511e5fadfd4fd344ce5593e0f8141eade1c8fec41c9188febff30f65df3f01c5bb2c66051261e9bb697fa88e6c964decafdfff3)
(br 173
(pk 6 20 0x1283c34cd6ed6ab1d4e667b5b867d62f8cd4c88f36c670d2dcada6fc82e5fedf0a198e5df5e8670defe078966e1ca994ac5ea1797de587befb445fb39260f27e1b97fb785e3339fd)
(br 180
(pk 8 26 0x5885ba20052b9fee65b8671b250cf87e4433bf9a3ae79e661991e906de9ee4fc061e79eaa40ed75ea587ad119c0f53abff14ae5881e33add623368f56bed2c41e756ff99662d32d1404b509bb018db4fc5ad362f322c58a4f3d324fc0ba2f70f5be45f3cbfd4ae5e0db09b1c1bcfc961af36d5ea2ec8b36ec38cc964326f894360d9682cd6050d457995cfa0be7e36ff86bcf9c837a4aec392c136fe23cd37a5754e21defb2d8e23073cf91f598eda572fb736fe04c94170a34829982f12f1faacf9ffa0d96315fb0c128d81db5d6416780eae6f3590cc3d7a014b0bc1e1b809978957a07dbc85a763)
(pk 9 27 0x3dc1f644c6f2bcfdde3ea28b4331f9963e5b66e6fd7030f629264573d873c49627d5c622d2cf796fb4fdf71651cfcbd6ec11d6287cea77bad979d152a19dfa05da2a9ecb4b28b0c75339b93f454aaca4c77cdfcc8246b2957fde76e970f42f6dfd7991775e69679b83f363d967441e9b60649a2a18d3581126077b83d3769594fc1f6336f2b90e63798dbfad14abcf6e53a4db988434be6b1f5ae0b437f801017dfabf4bc5d93f36d139e68b1937dbc6ea34fdb56ed1a3f2f4792eccf38869312b523395cc61795c1fda9f812f884eba2fd79e07acedd16bcf2eda2f3b5c1f79baa1a9cbe21f70d26c7b6405598b7482f339bd8804025a169d60467e9779b616f2ac583526a73dfc7fd27e1f00a6ddeda1a0a63f9de67ec336f0788629a99b9629fa7d6c410825fa94a8e497b716ce7ba92fef8e78d0828c66e78b7b490eff878cb1c91ca13a87c69658cd2a2526aefe3aa1d882866aa6b023cd00c930f6dd47e5a2ff97fabcc35eeef0596d3e0ad7afe447b9e7bfff0bc844a77aab6f4103727de686a313fb989f6b12e32e6fbf804d6415b3af9b442fff89f21f3d479eeddf4789f4b1b))))
(br 123
(br 109
(pk 9 25 0x34a05fe4a1f829e76e03adc0774dd0649faddf21e83e29bab75940cb7ad03ff4fdc27ea4c0f5b9e70554f76e8064b1e809680618673ce9f87edd0f4179edfc266f595644fa7e1fe1692082ed0949fdfb7f198ac1f4e3467ef331f28191fc5aad4dd0cd3ba6a75af45633ea93f615fa99a92cc5a27f758e8303f2b4749a614d239e0af8b0e0759954cd63809260fa2cfc078656bf5156ebf41039aea1a0e9cb26eebb2b45065d80f9a4fd64931e8b50ac66545755aefd07f0a962ba9bb28f466267cc41b72b2f0cc5ed4a7e2b2345b7f2cde719c1ef7e0bcf0ceb77eacd5132dfcd02865be9453695a2f37be4d45755e79fe355ba19088a25692ddd093b7696b4c2bf2692c5615d6d38d97e827e9790317d2fb334d9464b36943e630e4ca5ebd0789a9310b7f67b4a78b0bcb733f092d3731b6968818b5fa7f0bcf65631cb4aaa66129d545a6a615b94e1af9a25f99d650cbff34dd149ffe9fa3f690397dba4dc097e6a1977ea66f)
(br 115
(pk 8 27 0x7f79f5fadaf5bb1bc1e82a706fcd46eb7d21fbe20dc1bc26a7ac87b433ad3682668c58507ebfc398eeb5f86c72b7568bfa2c33f1b47ec76895c340802268d4b2cfa20e37cda9607c141bad3f08748ce379a3c1b5706dafa20df9a861fc253356f6943b7461e8366701fae232fb6f0dafc5acf6959fdc018134b1c338d80e535da3c571ee898e07011ef59870fc1bd131db8c6aa48c0e964281f99d6d1bafa7b9bd7a4fe0881d3b44bec22a81da0847f3397e19786302c3d906ceb079b)
(pk 9 30 0x9fadc1e0232f74695f8d985ae9bb446737fdd6e47ae5be115a14668bbaca60f9be212d07ff3814680e1a9f0b3d19f86e0ce0b940dc1b176189b814663d3fda2c6056c1ff5f0e6b96605d100c350c7f0116fdcd168f59e0c2b06dba58b737d06b7e64dec825f49feb63f9b6fc9bf993e4b013ce0dd6c3acbd8018d87e3fbcd653da6f3627cb300f6e5a05108fe4fe91a3a43fc39f809848c03028841f499a4cbdd0735bdbabf011a61d37da10a1815ae3ff99ee6a4733f5990c09a90f34eebcc358c1b364b5920ba196c0a0f014d86ac92f2803c1019facd8e4b00f3f638535254c63afcc632f1fc9fd76942f211d7bfafeb7856d4a58361c513f0b9a36a594d41b06794d4a2ed4aa6d068607f9a1ee88d4a7f722f9eb85a426bee916ca950df3d375b1beb4d26de8329837758e42bc38cefdba61d3e0da5d65b4634b3cd66ca39ad06db4b44d16c301c373641ab4c3c31c88565a4ffd5)))
(br 115
(br 155
(pk 8 24 0x779768302996d70d918cc3442e9617a30d332a8106e17838345485f5bc2fff8075d3ff70bf483d8b7c4ef8fc7ba6eeaa2bcd25b5c3d6711e0c52e0e8720d261e86e88357d24c877797c46d7e78973ca6ec8037a396da0986dd66d84a669f91df8bd01852ce91e4ccbfd106e47d479f7a251996d05163393f3457facd7b38661b90a0674025fd92386752ced15a8466ee5affbccb7fc1b466306ab9667e2fad)
(br 167
(pk 8 30 0xb5a5eeef6b8b9f65d309eec9b5b9f3ce893a62353f1785e4de7e8b1892c0ec702ce5de638e4164bd727eefeb0bc06658263de7ec74a125bac67c28cddf7e5f81cfa3bf099f64bf688f7df04a667be177fa87f3f10db0dfbaca3d873cb1c0e099df8225b45650bbf96d3483bbc73a90c71f86dd6c33a0700ccb599bef77d2da93e53f57f6de789cf538c4efb22cccde47a1fbfe632b86c8711eb3866594b7c5a27912f1d7e639cf8c436071a75baca9ff03b2accae87e7979f6580f9dc23afdd7e1f9be2f8219bae6cfe5f93f69175d65742c3069a433e7f7fd58e199fc9fce9a23361c871ed99a61709b3f1f8bb633c81c624b4dbac37)
(pk 9 24 0xcd9e028bb455c5a1f8c40ed286b230cf7bc9b63701eb6ff1cb1e41e7f0fe669976e0f27f32c69c87b6f9962d15219609b1d87679076e3977e23c256926863d7b92cb6d1d703615a91c8137c4df0946a3006ff91e028ce19cdb02ffe7e1787d91dff2d8151737c35ae69d5aa4212eb79d4bddf369193f04c8ffe01803d74477e5b07b3cc3828030d3daddae638330bbcb4bfea81318d17f10c70b7e051f8d23f0d92dff27fd58e77d2a726d4180eaeb73d806eabcf6baf4c638f7f59e823efce2254a91895ea1edf81edcb6cbaff89dbfade05e7b7e42aa4072d65054afc130383765d231fc05677fc5a34ea56f1ac380b4b1b836cbe68c603efa218c34f2dd9fda277f56927e5e7b3febf3467e724d0e614231ec6a5c7f17b5d6eea4d0212ce4028e4727e0e6fe147e691d7befef423c1331e148e2e2311ef8e1b304d4a2c9f9c90aae3f9df2f7ac821e0777a543f84dbf9961fccd5a5ba718723c661b3bec207836c7313c4f2ba3d4759b08cf6b6d3be868ccb9b)))
(pk 9 34 0xd779879bacaddeb2bfdbd5ad358cc8cde6ba6965ec5695a158c635317a6f352b7fe3aa6f7908f683e33bbc6c0e0362bebde8cd16bf37bcc8d4e07298d5a55bc315ad635f7196168f66f331c81e6e0c6cbbd365b7bc109bd51fd2a5b2303acc0523a29e5ee1b37f9b05013b2ffa0acc8d143679d203bcc8d050a055b9af0c9be9830b40deb83f33378f40a1ac181cadf735eccdd8a85693d94cff411a20eb89bd79ba157c9b27e6c858dd0f433ad79a0187ba256f68a74a6251cf8c49ad48a965d7fde65680d96e967bcde076963f5402d3370d35e29b5de1b6e14f5d057cbfdd86132c676a8199bbac56854a91b76a74ea0affdc9b91c1f513726e7a1fa2c72bf0cdac77f597d8e56eaf7b241853fc364b9670acc8d145e9d3e86f6d0d51bfe535b8082cd76b2b4f5bb268c4adef2d81437c198da4ad867b03a0cfc3cc56ef2b87f49b693f045bd37359bb41c720c19e4aa2f20828ea633ebce830295481a7e9b94cf25ff7b24386d3a02868ad72de5))))
(br 164
(br 155
(pk 8 19 0x1ce6d06055a23df131b6804bdad571ac4a7b1a0d53ed27b1cfa95a33fd042b3a969b10940e2c4cc33dd6dd223d5a32d5c33e313f7a5684bb2ec5e77d352da85d67362462078bd5a23c0514ad0190316e312ff179f780ef65ff7108916e589f2c72ce326acf55f138cf604f7cd7a9e77bac808d4a6d71e7e28634e2348abd448990fd65b6c4c613fd5e70d593ab4d89560c2d53a2cf231b5d6938b35b3f2b44e6310bf4f39b16a7e3c98db57aa745b8ded6c270483d5b6258cd8a7e735827537b14c684eb2334d92963e61efa9ccb6752f868e6b367fb)
(br 140
(pk 9 30 0x344f5f60f2fac75f0d303864e806cf7546a19a9825fb6a4c439859bba21ca68dd892293b52be8cea768bbc5ffd4e8c49a423b960199b44fd1caf94c6f96e1ea63e514dd6c9dea52b89f02642f226b44df6ecefb20410a74e6c3e63cad840ff4eaf9d68b63d06d97d93e02e33f6b5ac26bdc1e5f39b0ac85a345f7579a0756ffd01c05a5ba1b09529eefd79e74ae7ba7cdd01391ccb3983d4e5f4ebc82d7925ad8a5ca59f33cef33ce35d6b4b26595bde5baf36b0cb5295a67c6f60cdecf3926d12fadc160f611090e19cf6dd01f71d40d94539b29acae5b4356cfcf38306c966dead2d83f399e20dd470d07f06ca55bf49c24daae7c91919af5bfb1c97610fdc70b8c27173db7bdca3dc6139d775a2e329a0c49a20a2ac26754b0701c9d1e570dfd896d039886732c4794cbb2684a0465ee95d5a179896cdb190a60d967e07e4f6433f3b1)
(br 175
(pk 8 23 0x14dfb5ab3bcb059fbb4f24f94c6a7e688b748a5ca3dab56e3127c04ab2bd9345658727ca6ad83166b4a5d72b47d8621c39138e5b0bcd33c838dff49f5f5bb2db7484272c94afd196f22514aa635afee00a347d528af650dd52ceba7e83c0c0b7093e6dfd2b8d1fcf29fa0c242d7e9969f848f52cb67dd68354a0ddd437c94e0d52b8c5cd7d7c58e79011fc253f25b1881dde860569f33cc531a7e87b093e3e9f179d94fce61695a47e43653013cc48b7fb3997cda39a7ca3c94239f18e2fb650cece121c52cbeece168c6fb2765863061cd64fa0104f7867847f2ad0bfe84cb8d8465d9947bcc9f079b)
(br 125
(br 195
(pk 8 19 0x42ec23883bbe6c7f268a51a4b1effbaceea98d6fba2953e296194dbae30fdf17566d06866359d6fe7345fab62f9e77b0d26b8fa8f64994a27f484bba572d8fb120727ddf3679bfa094b21e88358ce61994a076deea6589c8443a0caeef17b75d53be6dae4d8fffa3d80ce1eb6433c6ac9d5599bad2ce7beeac50d4bc1e535930ead4529baa84706df64a17acb8df65957d4fe815b5d51c837613ed4cfb399a21fe91efea76f3520e1d55294f524eb3e59a92b49565ec124b6e98dc6038fd65b7a964840737fd261d5c667fb1)
(pk 9 29 0x17878f6da75c2be57688bf0c87a4d7b72698d063cf9b30bdd91b9f13fa2f9f7364985812f6b702ad3f4267ab5d367f4533049369f26a8fe0559294c68a3ae1d14f3de573df1a4d0cc72cae91c47a0b93437ed5bba0be0bea7359cc677fe9de479ba8a5e3fab4d2efb23bc6bf55aa51bbde575660b568ff3657f88dd0489c4b0689c704c2f8b5f45333f43c7b4514a2855a715b83c47a47458a55426589feefa3a9cc1c0f0e519f88bc4ed104c74794c9133e5b748ae4c9a4ae72c0457c39b5363fbf91f8aeead684bc6666fe3fb4e12cc1c91d19fb072ccf33595f4c2beb2ec3a50b8d5a3f8140ea3ec4a65c757bbf4f6b7026c6328b82ca56d6890fa4ebde634dac87e0dcbad107ee9f07e3d04f63a51768bce588d3df4d7a3d3663398730e762ae6642228335749cab2b928e425e31edbb671cb0f9274dace8a5fc76d09dfbd51abec138bfa514976d33c21985733250cfedf12ba390e76791c6395c9f333f49dde199080df4dd793741ddf162212c4b17c976f38167b1ffdc9f5f02a6cb1ea934b2d1797ae58d6f1d4bc27019cc211ec3473f3ec725dae3e4fe1cedc056367332df8cd13552077c75209fe277f1bf5a2fb308322f5b))
(pk 8 29 0x1160bc96610f3cb68f75b1054e89e416439a27a9d19edbf2d16a65d8e79144d3ab73d8fe58aac1e27032be8a2f8be664275b217ccc13f627299ec0ca74b65580a9d1fd3ee1a0dc6b3e687e1386f364f8da5719bae89a963d1080e1e7b75b10fcdb360b59ad1a9b7cf4e43f33f43ac51b2c74ab791be892d67083736ef1e73d430210f9e3bdee2168f79a05fd806f39e5a2d2249b459d087cc79c5095779f2cbd93e732c4e300d8fc5e665b45952215682df7ba430e66bf9d1762ad2c7cb0b139c50f3cde5ee5280b650668af8730b344beb28356f51f46af3e7dbd9625f595681929c3de898fa6f8d6fa536e8d)))))
(br 161
(br 139
(pk 9 25 0x1b787dd9705bb60fe3fd11e5d0a90b5a44676edc1ffa7d8931815b53f23eb07a17a978060b9f616cbdf76e2176c1e0b8a758b2542feb71e3befa9dbef43459df0442952ba3e3b6f7fb1b63b482c1bda6def2aaf306c251f7782de69b3304d38f71ea2a9cbdb4165b79a6c9a573ca7c45029500c932ec0a0b2bad42064eb17e890e0f8faa779c3d2d43392083602f7432329f5ff8fb254d73412fb707b7653022960b89f056d10a9ec8136b1ffd4f4b7f381495028b82cdf7be4a86ffe1e957edc642f6cd2879eed63ac50cba2e6b5e8b4dfd21ea9476faadcce1e81cdf47ca542bbdf7a22a9df35bbdf764a71c84bf5559f859f5b725bccefbec866d86da51f21e29d7dcd652a6810d9f54535ac9f432c73db3ee548532e0a1886376e4aa329e6ca73fcdb2ba3919bed05dc6b74b08cf4b4b76b02ef6d04930956f4d9181907fe68064b719ac9b5283e2fee1)
(br 143
(pk 8 34 0x308458159091652c042d8e7797318b0edbfb60712a0f539acdb87b607f73ac15940725e6c470cd37bfaf383eda8ba9d84873f42d65de5d92e61edcb7c7017fa396a54721cf20dd8e0ff58f4fb34b164b9e58ea755edb28fb553583eeb46ffa1a28c60e7ea69875380934aaffa2b2a181faa2103f7a76c21eaf9ca79b1d58beeeb4fb07cf76b236ecff1ac2d140ad29f29d4c7956b0bfe439b10997ce63299f61f76d6c53754d7e61ca29fb7ac27d)
(br 115
(pk 9 25 0x2f3527f61308c2e33d6d857594e25ee32c3cf211ebec712ec3653f34b8d3f2dbcfbbcfe7be3fc589761247eb39072ea7f012aa296d0a2147f39eb09c131dd68b1c99866c2d663b520b1fcf21e83be23e8483c3609832f5b35bb59a0c7a867f48e659e5b5ac728b466a4b66d8e52a4d1795d0a8b5961fb1be795945a1d68aa392ed2e659e2e37c436b7c25995368e7acfbc72b4bc5da3fb78bb5718872952311f952e82d8408665502a3e31011e89346290b06697792ee375b1c625761e9cef61335050a2959388cb952569d871cb1d7c31fbfaccf25c0e1cb3554a7ed23378c1cfbbfc71f592e8c6bdfc71d3e119a69b3d47bd3c19ee63dbace668bcdf0799ebe7f016efc251f490a3f02cb9965ec826c718b0eeb1fcda3975bed7cc20e68ab87f4666a6891ce49677de4eb1fceb6f8cd19eb54ee312e3f3c87f23c3f978363f9887f8b17db)
(pk 8 27 0x71e11c9ff688d7063925d0a53e12fba8f35af77dcbea99fe35f55bb65028fa6382da4ab6102ddb17365da4b9db63ffca6ea4d1796ebe7d828a7655bbede6d64bb69f46b0364eb0cea2e66fbcf3ece216c7ed8847af7cf35aca5f6ed4eb70d9fe05754a6aa38cf3eeda4ba15bb1871ac40efaea2fad20c0bccc7eff616e13de9cc2a676cdf2b8ada5ba5345bac73ff3ac3655bbaa3ed9c46754b608631efdad8eac1bd45))))
(br 166
(br 139
(br 115
(pk 8 25 0x13f394aa184b52b2e1b964faef689b7bfa69731094f7aff8b5366b0d198ff07c510e4665a6d1f950bc1c476635a289742f6c5fc62cd52437f928cb7fc4b049c1ec56939effa6d1f77ac8ffd281c423ec4712e8ada9610ac5a286361f4953fe3f29f5265b4a2111e82bfb2ef88692ce58861aa0d502efda0d51aeba7ca2e9b1681de78fbb9f3dc1476e7e09f777a1acbec36161544e7ab3804cd2a050f745bb26c85de5ab4e037272314853c62d3469cd1b7b302dee34b2e1e17c327eefb21eace1edba1c5084467ad489c1e05d390a9326ecbbcb37a05a15de966e7d65c36ef138f47e1c7e40815a9b10374291bfe79a362725929db8b0433012ed7a5b99d15c61a5f93d1141e14556d96e1f96bdc339b08618aabe696db2eff5)
(br 111
(pk 7 20 0xdd9b54a5ff19a67e19c837f4e4fca43760bff022961bcce39b779e69b6b3b6298a657ec4bcfd6e25748fc4282c387bb49c35b780fcfd2c4a93b6b0e8c4b85de613f78a6ead7405ae8f8f9ad4e91c0a1aea23c8d3f1792fec2709d4a6ff3f7542efb61de61baa94bbf9964b8951f7501411ca19a51a1727dc6f336df14dbeddf)
(br 109
(pk 9 27 0x178ce5f07bceeda74244e5fa7da9230cfbfed3b6829d33976013db70797c13170d20c522917b603009146a2edf0cfbf87bc626e9c341e5f37d146a1ff88b7e1246a7211c5fed2382f3e296a50ba4ca7344c521a841a672ff8c9a660143c33dbb4a1268997d4e21b10e34fffe07952fa9fddde1797cb1b7863b7a909949bcf8141e5f7b8cee377f98dcc036e6da6e18f75c10ed2dddbb16ba086bbe45fb3760788475f6f9266d26a91bfed2ef096a6dc0a0783f49a0bfe3d8a09c4fd836dd8fb4e5a0cd765b81206da017f9a6cc3d0d8b41fe707a5b17103338969a0d8d17c344db759c305fe72f884e787e87e6801c520dbbcfff0b7dc861a039187f66d7d1066361992fd88a27dffbc6d2f01348fc4b82e2686cbfae00dcf1347bff3ce1602e89069c4b6882cbb1094897de07fbcfc35c0db97f660f2f8ceeff355)
(pk 8 27 0xd29a94db0a5b18dd1719cb11b59e91df3d114df8633a1c3dc383653f72cf8d0410ac619781f8d8bf5c2f35c3f2d0d2ec7a0e036c49dee02b336d3e04fc6719996a1413898a231a16a7c47ff9b06fecb12c4356715e77db8c6b03cdf98d486de7814b1d285bae2e62135e9d10120f36c384e9f6935fcc6b2fbfda2fb0b0c3eb94e1a9d7e6b42b45f64fb49f5de2fec67e4b))))
(br 143
(br 125
(pk 8 29 0x1fa3dd5fc357e7b00c9331fe8499e5327c1c632543f14c6a5ea73dc4c99b6e901b12ddb50e31f19b4f4038ba3d1f5b4975b9adf646a77b9ae83779dc70c07430b10fef0e5bf780bd17c472cf979a4b9960f2a8fa2bed875b96624ab00c1b3335d0d132fd037636d30fde4fcd89739e4aefe15213b2d04479bfa314ee8f0fe33f886770c908ee320996a3c952536b8ded6e13f32adb4d57e83ea7ceffda70cdfa02ef9871eca64eaa36d0bbf4a646efbfb25b96cb76d1aa0df9ef38bd641f61c9f3f5accfad)
(pk 9 33 0x3ed949a6fe956ec479962510a084f0a026fe4b895b64607e7e3d827dffb7df64fb0dc6aedb68141653109eec8b3b7dc1f656ed054e29f6c2919dead9f8db0defc2411f9f2640512ebdc3f4281b7fdfe66bbdf481c3659630146d1a8f80d93c425940e7d81fcd5ad3622c6fcbfb7862fc35bb1384a4779ddb56d8a1b28d57d3c4cd53ad8ed9542ecc63569630e28fb2342dfa7e679f40b432f95594a6055bb5da5acad2b5ae6c8f8f6bf36c4b556502f7911fe20113a23b1a1a6da43193ca97e0b34af60e00e92581643acc0ec6861b8abee29fb6dfd628543688bceddbbfc12ef697bbc421d4e07b702efcef86f73daf8d2db9ed5af756f032a71b34bbcff3c5942436bf7ba19f402b75b1ec7ba6f5dc61aa7396d609c71a542fec21bf7c40bf701ed93fb1036c8fc1b0a53db8724bb8dde53b524e77c167c80a16cb92b04a75b02dada537b4ed814cb1df6e4bb486db4cd56f434d05c5fd))
(br 123
(pk 9 25 0x35c73c9668839663e7880b2a6dee2ac48d14d1b09a3fe96531c5fd61c4d4f99e0913f83d4b3db1796505975cf778853bf9056cea8b7d1e3364fc0ed12bd56eb2f76d7be53c101c69da9fdb853f679d5603df6fc17d3bd96e7f35da2f7c966347d7611f361a7ee55f181a0af9a8660f42b447ed28a46836ef71b7a81dec257e050148a02a72a14640faed107e5e7e99c07ebb7f538bde7afc24866dd6c3f9478b715d78c79dee8f987d75f2d91b8da524c0f8a7ee8817cd3f434972fba80c19b8c037d87a08bece0be37a928f0d1fc0ae3353a9a7f6c9684c950a15bb7180dfda8f03d08e46d25a2701edc429f80e1b3fc3f25bcda565d4522e64238853fa7531fab39ec6a5ab76feeda09180f0a759f8eb4e966d1a16d681e82468ada4b3aefe24eaa6345b49640c9a125d847a7d0a33eabe3ef693feb644b61d644e8a056feb3a992d8d4a7942644d07f35529d7e5ff52a81dae19e7e7dab9afa2a8912b285ab626fea2ab4fd9b1fc8b868102c3)
(br 185
(pk 7 24 0x5b69dbff87e2d4db4806e302c3d5bc0a2f3b6f11673a94fde7880ecbb0a13b2cebc7db37f47f696e5e2dfd1a7f7fe3b60b16a6c053a053fff58f4417fead99e5bb7f6b3347d6556bcde743)
(br 187
(pk 5 14 0x3f609075c342dd1fd71b03dac393e4ab3de779b2a18fa53)
(br 151
(pk 9 27 0x3a829a72a85811c07f1b596e46e47ff7880ba71a6319adf254d61bd7154e3da276fe6dfd9c64fe9df70a7d905c2d4f7e4a8d8490ef700ca69b7a4f147dc64655e8926007d4f45f68c2813a3de34ca8be68d3f53fcb375f73450e68ffe0c2138c8ecbb7fda026d347beb43feb4289afb3426f686be288ead952091f500eb84fc6250952cd7259fec833769d55cc8c0e3346d0b2a36c8f47ca72527fff0fe9616428b2297198c9c279512d3b523936c269394f64726f9b68533234b852853d996b734748661e8295538726dba9285cb25fb34d9723bf3aa5497225d10a6869768f9eecd014281bea0246853af784e972534a0e754b04a4f5a53c19b4963300e952adcfbc4a77f81b255fa14f66d77a7e85d2eff85906024d0592eef3bc1f52584ba6d25c2c5ecba659a225a5b786f5d540ffae0209f7f7db8c2ce592a6586616be0161bd73fce5dc32232102efc4ad7fa2689765ee0b05)
(br 192
(pk 5 15 0x2193bec2c3677c69eff41f259f7b42d25b3d3f798cf464f94c7d)
(pk 9 29 0x2cd79f9ae83725cf6ca5941b753db973d70b98d9062e0643fbd884b286482dfc0fdac6976bdda16897659a35ac8076b554ef9e14f54db83c72db7bc3201becf71af681d3b2a6d819788cb6e2dd281ad62519bec2cf7c6581deeda835fd3a5c23d7eb74a8961482d736a9ddf0590a9703216fc41e1ad96dfc66713966d9eecffa6b8b70e26d3fd75b9ed9e0b75d3e3f6c8296ed77f89426dd4a4ba3964989c6a7e22712c2806f7256ce47faca67bcfd42d4fcd41af0b66fd2a7f8f4efacc36332c9695d335bfa7e178d4c111e0fbcddf65e71e93ec39fe1b4fdbf8cccfa7433e94c7507bddde2de073af9e5f97abf83fd7032198e58a263907869e3671ec0ca540603855f3cb7d71ef5259d46a32dfcb73f907febfd11b745ae872080ef61659d6fef8126bd3f50d3e9aed601c9dde6d6b9b0e7f520e882cc68f8dbef35ff91fc5bd3764d29b0dbbc2f0787fa14d2baea7598fa1ef87ea1c947acca8fa633aa9c9c259bfb1f7a2168220c7bd4d7d13bd1fb2d2965f684e17fa0905ffcb4fd33deeb72a93f9475095547d16f7f24368839afef84f3bfa7ed52c39faff1a99e4f94c2f5936dec83b55bc178da0dee67b0edfca67893eaa7fec0cd6f383f3f5f))))))))
(br 167
(br 152
(pk 8 24 0x29596eb3acff6b9f1ea821f9964ad88673607fd0cc33124e2b9fbde0fb49be4f8cb1b79dd5e7db3acd6a62dec48b3fe0f65d27347bde588f58a0b1cb203210b3cd1b7419984fff038549ac97f4ef7bbcd95ff16a182d3335dba94b116e4e0992978b70959e9d03b1cd7faf314b5bd4e7d1aca579bfe67a1a0c5a3e88f27c36cb284138bff47d79f432bbcb12b2c5889412950c1f4598de6ca9d067d54eade2f653e36505164fbcef307cb27def3b6ae65f585a76d4a6a32ddb53bf14a3fcede39d65eff9a3c63d8d392c5eeb419cf0fc941e439a3d4e9d76edc6fd9cbeb1d6eb39cf073ad525bbe44b7b35fe83e530bfeaca7b59ff4fb3f)
(br 101
(pk 0 0 0x0)
(br 155
(pk 8 29 0x1dffa256ebcca691c9f13ac8d47c9993eb5095d2a8f9d59acbaade860fb76a76d9d2cec409bec19672d6de589b7b625434a9964e09f3026c77454227631fb8718a2e6d67ecb112cfcb133d068b1699679596ba4727c6a533f49cbc1b0ed978ad191ebcc668514b7ec57d155db13ab789f53b7f42d8bcb0cd9eda355f50c3383fb16233fb7c45e43287d676ecbbcd67d969db77a32956e6096887f94842dfed8243faac84a5a3fd0e8642afa71833b73a0a9bd36a1907d65e2c948c41e79e4a12893e57a070d178b50f5ceb090d0fccd4333c4ad7fa0bbfb219b1591965886623caa27c4d9976dbc3f65d5979bbc8185b07f7d4350da4ebae3b7f67353bf)
(pk 9 27 0xfb068e4e6154dfc23fdc4e66f9ff62cfed0bbdc9a5769121c9f716dfccd32db9b5291c131289ccc157efdf1cbe9ef3b97455b10dbfb13d3fe84fd67f625b1269be0647ac74eb492a353e05ff7d436b7963e70bda44eade9f8f4f26345a55d61ccebcea579acbfe0aec5a3b5a50bd7665a0b8e7f6070fd1f154730fc0e2b389031b21cea553d048e6438f4ffd74105353d8fdb22682e83ee3a9cf48c6ae79ffe0b77ac879e251a0d4f84bef64aa851f6363e2fb670eb320ffc0dfcc0e9d0d848e6a5024a3fdc6d0a9c38cc5cf93435d40decb9f63310e5e0a983de09c944e88662731d884fa4757bb7321929523b6f3318e151f14a4e427b8f4351f31976da12623451f7795c969dfb3a9e81da72e96e6f8315769d1ff9a28fbfeeb2bbbda46364779995cb3f60dc0e17fb7e1386677d952e819538e652ee5d2a86b49bf7eadef334ffd3f6b0bf4ac298f7d3d9ac39eb45839f70d7ffcf65d3cf692fd5dd6d48664e5593b163d3c40b0707e529bd11e782d3ba25f978489dd6d4fd9f754872e7feab7bcd649f83))))
(br 169
(br 140
(pk 6 34 0x2fc132352efd95bd72c5cd6221ad20efa8f9c73f3c4a6cbaf325cb686271798e76e57aa822d38ef436ffadcf239691cd94a5)
(br 155
(pk 9 32 0x27fad9696ba18dbd7dc5ccf2ff938b12fa0f95fb7c6b47549e0cf3719eda57c41318bfe2f755fe71d984d96a9ca7c638e57ec6ce36fe0704d04f665be26facc4f1656cfcfb13a30d14d80ed59bbc5f703d713b73e7be1eb42ac6e0c0a56fea53009b7bdb7a6d1f2060528f3da0ec8c7b603d65de875a832b46cad04dbface9b79647ae4d518815acb10ac3f2bbbc8cf7fcdee2e6ffb4a1a0c0aeb8194d6462793fc68df00f6d048dff69179ccad1395bc67da3298c4f25717bfe39acc48df07a5c1ec6c3cff5b3abaa56dcc97689691ba98bc25e68624f5d6a9be2e6ff966b565c8da581accff418fb95139ae52ea31693d92e2f29a0f6c0af0fdb7fda50dd46733497188b4a6365946e467facda5ff76ce609cc78c6bed4192ee36959299ed04ff75588d4fefc164b536956a5de0a861265a32dda0cf12b9e5056715f554e17cfc8cf7ed96c1e588d21)
(pk 8 35 0x595f9a4c6ddb1798c3edb257039961bbd0b74bcd8e3945bde0bed3f2f66cf2125885b7fd43fd38951fd1762275b35cacb35fa9962a7b38b399e0c01ea87907b609c72bdea82c5a0f6ed69a95884fdb77a1a9cefb283c6936b2bf41adc423fbcb0159c340aca862b7b883b2079fcb4cb6ecb6d617b7f04a6b55bb59dba0f53965ad0a8643834da7efb2dba849f43e97e5352ab5ba0f0fed6c72dffc8c73)))
(pk 7 25 0xa76bd6bb60b7fcedc186f6696ae38fedd1c8d737de9e5676ed950476f44f6dfc360f039a2ef6519c1ed76d8510895c6636507b7f4b7fcbb1eb7679f82163bfb6076519d8ee3337a9a3361cbc8cda72da18f37a2ba0ba89cf17d9bff45295cfa12884b60f5bacedda9df163b2b750472bd2b))))))))))))),
(br 140
(br 127
(pk 8 32 0x1fa07c75451131ca4f9c49e73c40dfacc99a7f93e4bf72b05e0f958fc6727e9527389394e2af27a097d3f5713c8b24b618df8899a78a8e4d57adce72b97c4a242b1df88e46677d6e8c935a2fe4f161c2f928a21f291a2383923314b1324fc7e0985c9fa7cab1383fa38ce4a9c2217ea027887e4f8d90a38d3dba0997d8eca922ff9e562f39d843657f308934f16eb1dee7395d5fdb32b8d8e738a4952573345feba104b0825bf11ca01f34eb3f342030bc56b33c4ae826db462997ae839caab76d4c69427f41f023bf946e55a8e573323f0070917259900c470896f1ed3c25530d51873101abc1299d7c311d3324e2b89ca3d88b34820fa5489524d095fa3229415c83e05d0d9)
(br 115
(pk 8 25 0x16c43eea3a7e1a865901a788954a597c9a5db44d12ed17d283c45c37f85730112d1346ca1965cf2ed0b89f66414d0792dfcf5332ab13e0c95224a312a15d4038475920a138adcad8e18af9169e189cf94acc89d11f297e4683334952c742f6c18af87e921226bb81c6c77158262563be2d4b35565ccca3198f72b664b7242b4f1dfb665a3856ab22d2c6d8fc4e9fe1c49664c57e4a92acef9241e236511c478eed87e2707e3609c6cccbee7)
(pk 9 32 0x1dc79b522dc90a53c7782e868a05a50ce7882afc8495967db1244e88aec33f17c6d2a4443f3d9db1ceaf06269e25d80b525595ddb530f11b14d5f4217e52a89810eb8da666b4a057f210f3fd0bb64b92d1712f4426cbae86d3f0e86b445b022119d2a4211749a010d87ca65f117f2018ff5d8489fa122c1457cc89f0b89e8babcee5f1fac89f0d47295e7945fa981cbe92620bc7b612b2794d06edcfd6ecc95f142bcafe45fafabd9939c9a73ecc8af7926893218c2e105ce597ddbae363acce779a7fa2926dfca6d36647e03e6204599583e5f5f942f0c95201ef6535babc9e5685cbfed87e03caf09861468dbaff98f3664e3b32b4fd7e4be1f83831c0f42159eed10fb8d6ed0c644d52865bf7b9db0dcefcfc95276d3e92071b10524acbb1139cb7af2494f0b4215e52cd7dee3ce4a945314e3236467b6249f93f25e568a32e5d04569212cc92a6cf5)))
(br 119
(pk 9 31 0x611fa19ddd527dee4d29407cd839d5657f99599138cc2ae31bc5f4fc189be6754eeca52e889eedcfc21a7a9b26d3452ed1720c142a00e6dd53b935e64daf8d8727394ceac932df4354be0473ba0b8f64f8d1cf2f9dd0332f6de64fc05bf0aa0b99e7714a78a54d1bc51f099649de292e73919d57b5b6b9a6c0e338ad470fca56941f2ed664d7993eb39030d76f4c02b4ddb27faa73852f737d3cbb43836c9946706e06ebb2c8ce6252994fe297dc31f32fde68d8872ec6acc7fac9dc5d13f11316d36b315ace33b4ba64d861ce5fc90ae54172fb09dc0172ad93cbc7fa1ccabb13ec934354a637f9fa425d767f97ee7a3207e1486560d39c5681bcc5d8a8bbf76d30a593e3fc9ef72586aa18285b668b65e8ba227e5e2b655f1a2561b32b9fb695219992612495df935ec7b5300705c2b2f103dd248bd7cc208e15f6c53494f17f9452cc99e4f9146ddb79934be9322b9e17c857ed293581b75ce6526a4b5cc9eb38de4a968baa33b4ab25f771dc0dd25e61fa2e395334a8c4a59150acbf53cc993b39653c33ac8ba05dd236299ddce19c5f3115a283e4f59c215e2263b9fda64a9860a97cedf549f97e6204724f29db1b30c170fc7b37c1f5)
(br 105
(br 122
(pk 8 24 0x6ddb73fa537542e5f838f16d226d439d587dc78d1c531b5790ab2be29bfd663c742189feb93be885517070e87ec751c5bc174ce26d9ace2f3f46cc44ce77885e8c1b151e2ff57833f53e43f3c4b6fdc23bf6463a98a42a7fadda63f81ccf4557b74bec9a1c8b4fd227809dc315b0c535a122f4ac97ca633e506d2a31389feb96e9e22f116d1c93d14d22bd50ee19f447f0fc0e23b317fdc9eea903d2da9527bae4b30cef7eba56e087dd3c49812fc1c95288e4b2b)
(br 57
(pk 9 27 0x1b40e090389907d0b9b64a79342a5f16ca527828cf02b2b779932a370fcbf0a664efd51594a2b262f0d9491bc56eddc1fed3aa3552a4de136912dabc222a5f2685fa6bbb263a053aa4fca3bfb89a77738522174f77d28ee4bc8e52e91b7aac98897c0a694fb25f8cf1ca98cf7e85690eb1c728b5cbdf2900d932723a554c8bc1777e56922f220e8dabc5f495297e9e1517f7d17ca43a39211dcba0b93c3f665676ec5e2ec57aa2faa714c20aefa33bb99ec739d5e22d2b761bc44fa85bc02264bb0fddd94ca1f8db3226b28ad364f59b6bdc7b97893282e909eef8899d4d3b40b0a0ac0449ce850daacd24f656db2118da5fe8a633ce719f8466251cf1ac854be17824b385530eb33d516ddf17f760bd7d4a91dfa230cfdcddbfc55ea5cb874728b214de3c43e296e4d28d665dc336114a1d235b159dfcc925faf3b)
(br 102
(pk 8 24 0xe7a98cbed07e15174d4919f53082baa8dc9e4a90c4ed8724b4935a161151d4c74434151b010362a039429a68908fcd9b11aa26da2973206a9f5436494a934a787e691d07e1b5cb8c9529218e06029bc20eb0916e7299560ba36e7a1ccc8eec74471dd9a0fdfb7477189568ddba43afa545eb39c40a110e97faa3b91be209c59995fb1f8c8b153ad78be763ff083b38efd998a31fabb8ffc27960654e480f9de53748aeeaf4f2b)
(br 67
(pk 9 26 0xee9b0abe64aec13e6a284e7a6d7e1565d2694d9a4ed0e233c49934e84ab1ce151f9254c438a62b0b80afd754d2dcc22f2724bb94dd55f6226135974bf4ab25480e1f3dde24b6d01850efa4ab12ffa1f84fa1b23dc0e8ad3108ef765b87c9a5368bf4f7ca694f376ab0fc04acea2689b7e7a3c87b36504fb98e2ba426d1f698e4c92cd28b32ca8a62a599395d6d1b0ad560ff423b81392c8ab33b29df321d9a49f72d0b8c0dc9dfa59abc952d087fd4ea932ce1429a6baed011f29a1558690f8496c44eecbdcbcc8a387f0e6d4b3420f817dcea05b6b277652dbddfa653b128525490e7542404713fdc2a254bc43f69837d23610ebbd104e64f709825f214c6dd476b2ccb11306e4a973c12ab1df0e7ba06094b3490e78ac92d8742093c5479b173a5d534d2ca1b25bdf68788fc9a2b4d8133)
(br 100
(pk 0 0 0x0)
(br 72
(pk 8 29 0x9bfac0d11c9e3395cc1bba837eed130e0e155915bf910a395f268cc2abf21d65a2cc81c150b9870d8fe0dd11d5661c1b8fe4d42e1fbc41768e0dd983634fd7bcdae495242e7393cff0d5176664681ee415fefb836cc534d0efe89eeeebf03214ba531ea3454a0a14a5bd99ca5cbdd9623973a62ec0a7703acbdd2a4bf6129ace2260a81b94dd5bf3c4b38dcee29c471cea517d16952c44c6f485581d663f1e3991586a94dd49ab925485408b2952ca5f7544a92b3b96762d9dd4a2fafc0777850cf0e8ac777ea60d80e12155639d879b12a47777d060ddf1cc87cea158386cab4b)
(pk 9 29 0x3bbfcbe0e07c5d258e2772f21c567619d4dfc87e29e849a5c83e04b91ad1056776607cd0bc7281f751feea5747048763f0514ceba8b5c958744a2495bb96f360579a3312f28687ed0b47aa592681262578899993b84a4ae55607d0aa898557ec2a381f2de1246b659c57ee332922b028b789975476499fed285f3b613fcee053c47f12a371cafc56d3ca06e9607755c81fe1fdcc7f446ca8b0fc1fafbaa151b07673b4a530f8a4561972cf56995ccff7e87e09d4a3b159e2537541fcac261c0cca2b3ffdcb3d081b99c3b3b9ce4bcd9471b0b96e1b34b36af615996fa159342e70edfe33a548b97539c3eb27c8ce1f825d58dcb37fb1132e4e725c670fd2a4439995fdc80eff1a754d7e9d5720a07f28eaa174383714b72ea46ef91fc675f96226621fca6072951be880defcd2a1c9234e21fb11310ef11fc0f11c52bf7dc290ce8b4a97e9a7d4222687b36226528de9)))))))
(br 182
(pk 9 25 0x14c3a13f18739d8269f89db436d224c74c244b34ba693f9998e61332b0ad6ef2da466b9c3aef894298da3126b22b2320bc104d3c254c93295b48948c92d2021aa610910ea96426d19efffd14d3e75ca90260c924aebb0edd7489520651bb984c2da1b02a549d5c929aac032ee77c85c77c4444e1b0290ee3d082bc2e2011592a42bea054f8a1d8ea96a3b43944f95c48f768462cada965bd13a9dc9f14571a684024b5700cfc35141b24252a50692565f279ce25428af89874ca12621af74193fc22b9d9051be2092775fd6934a7e0c7a86b483e69d32b08a6918ee3b5712e2c578510ee77c45f2311270cc4ba59cef8888fef7334ae8b7b15e238764a9754871388c53e269748f6e715fab1bfd40182c95d8ee2dc90875727d9a27fdc930ada7515a3194ecc44e3367e830ed25ce15ddd853c43baaf8ae5fd0a4c7fa2c255f6124d15060767eab1bbf00af7d2cd55f919eeaccb64952b70d41ab89524fbf526691f92519a70997f93495e7e2367c4fc928f2ed2cb48ad3c25495b08edb4cf19a4ae506ab12cbe8a2529504cfbdf1c330f795194d1506495293e02558d93f348d8e876d3a115)
(br 189
(br 70
(pk 8 21 0x1a13cd7e76b27703baa0fc6c9a9fb4d4c49cf2742835426c93656ea802873b22fcc12ff0af1c63e852cd2827d0f56f3da7992079465b3a266476ae4dbab450d81d3f76cff79ed1974a087cba53b0082383a0a02b9da669a78bf5e37c19b4a397e96c44cedabacc367715c0bf9ca4660cb25712757360730ebf2b06de1f2a0db73265c72c86aa8e575d8e7a32c2b90399eb2c73bfd02b9403648b0508f6c242740c275f08bfc611f9d82be661852fc1c770ae38152e70aab93f2a26af8898ee3b2f855b4aecb994a9)
(pk 8 29 0x8f089dfcfee55c83e3b0dbaa05334c29edd3113532293dfcb0a54b1cbf03b1d7cc2eac88deaf0ec7f4fc89c361d077094c0e7f3a11507e244a94f8aca3b695d8e1f845fa2a3127b26af2e50327cfd528edd532bb844b7d93dcf7d205dd2e73b687348d52bd2c05f31fe1516f1b1fefd8a39d866dba0774a987fe4c6f773453e14c6c3e298906cd20ba11a28ba5fb72693bbf7aa14f42f7eac2246ed8f17382b84ee129527eb2baa5307c25d58ef87254d93424fa2f26952af02a285d113dbdc0ea396dfa1b0aacc625314fccae125795812fda4c3ac913bbaa0f756535f1a5a17e99a5f738c41b8948b4a95902862241384ea94a8b2571d11ee45f3f98456960925bb8ee0e132f36849f3b8adba5303ae5670e2f8fe0125151dcaf14ed7683))
(br 113
(pk 0 0 0x0)
(br 84
(pk 9 26 0x1dd3f03baab94927c3b87d661d813ab597ca1295207c0f9d93572ea99e0727d03294bfa39652e09cef0e59311347bbfda118aa497d3f27cae775c934f63175457ed8d881817dc7715257a32ff08370fccb24227b37a298bf93287c45cac44d72d326d1c129f116fd2665d082408477fb4b25e17acc561e0af28a8beb22f450aa5481fe573c15ea8937e4a90ab1133b8df504693fb947e88fcbcaaefe58e678fd6557f74fc8743b2715f421893c1c45bb93fb60ea99048c824f843b90329e5d13422549da7c0742e464f8747f120ae472bf93d94aea8d1ffa92b91db08749f342353f2a39d5bb66220df8912a4f2ff74473c9ec88c6d8fc04255e04bdcc5161f91826c8bd14e78093b523368bf934a46364a91a6253e63e84d08ec57a8ffcae3756668a515d52f876fc31eba0f46e5581c9249f2d2a43f0a9e2650512a4693ea3bf92b25)
(pk 7 23 0x5488099ae32351d933be3b3b95cc9916ee77c37a35788d364e2313e1cea930f1d22a7ef567bb4959faaf247745b2705caf08c5b9e0dca9162b8a7b915cf5bee8922a5f5313516153f8cf95ee156de1a559d41da11cf5727dd582a9524387f3b2c890546dd515ecc2fb8eee6d89d4c0f2cbabdbcf8ae0e0deed0a15b493c912728760ea50dbea80f6e770d8a58524a55fbf))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3.result
