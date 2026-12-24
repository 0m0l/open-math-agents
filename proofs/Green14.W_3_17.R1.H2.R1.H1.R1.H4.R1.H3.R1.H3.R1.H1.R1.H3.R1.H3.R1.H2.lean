import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2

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

private def cellTable : Nat := 0x4002ba000a1000f280079c00086001f6799e53cef21e878e0004d00027800851e077cf0bbd0009d3baee1e276e00132769d93d2ec1ea75e000a7000928001d1d474ceaba5000d28002e1d073ce8b9c759cd80026c00130e5b9500059392e4400216001230006238ae21c670ce3b84731c18005ec003ea0002500110800809bc6ee001f300003800059b86de002166d9b5372da1ba6ccdeb6500016362d84003f8d7b5c6f9ad800244003a0d5b546b1a98006c9a869cdfb4d0007f800654003b20005b000ef80081c003f6000266799d33ece1a066cd0b34689998007219865e000710003532aca19664cd1b246919134ac8400312000b46398d80038c0022e0008462989316c418c61cc7b0c701858004fc001060003d000f88000740043a0003e5f97d2febe1805ecc0af5000392f2bc1825de0018a5d975306ba4000f6001d45c97180016400384b7add000e22dab61705ae000fa5a9692e6b4400152001810004980055c003ae00029000fc2c2b016257cb1abc5915d2caae16656e0017d0005d8003515855cacaac569552ceaa4002b60009f000e78006e95053e0005f000f58000040023ca5a94531498008014851ca6a8d000e928aa214e50ca8a8454941800349404fe000f3000ac27a9e4001560019a4e939800289384dc9da6c4f9352a69a1844ce000db00063800291304bc98a5d000de80072c00412002244a9298001292849c95a4d0002b24a9212c48e0017e489218005492047e000ce4791d25a8e40026e00162469198005c4003608ba2d000d622a8a40028c89a24461118007040036c87a1d0002a80018c0002a000330000d8000440001483a0c421058000310440c84a0500107800829003fc809fc428fd2167e10c3ee000ca3e8f921a7c4002dc7b9ed000c68006e400356001be3c8f11e6780f43be000d03b8ed1ea761103ac8d9d5000758005b40015e0007f000451ca720e638c739c43a0e18005ac001286f9bd0005b1ba6e0e036e0011b000581b26c4003320014e358d580067c00138699a4350d11ae684001e200160338cd8001dc000920003b00015192644003fc6398d000f718a620ca30c65985000f4800140c02fc6097d000d317a5e4001c85d974330b919e5c0da2dc7496c4c8b580061c0008a001cc2c8b1800510b02bc5995d000af15a5640017a000dc2a8a98005040038e001e0298a5800190a428c53945000bc800200a027c5093c2a09d1564e40025e001682689980025c002704b92d0002e8007b4003b849924250918006a4002c84791c2408d8006488c22c4a91426089136444001de001762188580023c0008e000210010c1024040003200229001130fa3e400426000081e8790f63c07e1dc3f8ec208758001040006c398e41d071800788701be00067000370da3606e1ac418d5000ba0d2344001ec338cc2106580032400226000ec188618004c4000d2001a21785d0be2e06016c318b5000708004385815c2c8ac1905510e2a40032e00172148518003005013e001a10001a8001804c12e0002f001168008884811e000230000108a2204610c2488500102082204000601f87c1283d8001e03c0ec26875000c80721c40017c1b86c138358002b400338198650007e0621840031e0008c0b82d8005282c0ac178540d0298003340035e002110001c04a1240041811845000298007682007c1083d000da03a0e02606e00089000430320c01a05c1382d000a1800614000da0007c048110260801403c0a81d000b380060c00218058140300980030c001bc0380c0200501a0202800c298042d001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x4030001100000000000000000000000000000000, 0x449400e04000020000000000000000000000000) ∧
    ClosedState 279 (0x34001100000000000000000000000000000000, 0x4449400e04000000000000000000000000000000) ∧
    ClosedState 279 (0x400008030005100000000000000000000000000000000, 0x444d400e04000000000000000000000000000000) :=
⟨(br 157
(br 162
(br 180
(br 146
(pk 7 24 0x1cbef25a8592439ace4b6aa22f061fb24779fc2534fc4fe1fd076d7cce6d58712dcd053ef6c936db7a892ea54e97336654f4783592f2bfc9817841afd15af1a819deecb9d3f7fbae189f369b92dd27385174175356990ec380d1e2aa46381238b747b9a5c4cb553e36d32990e4f0d822d3caa7)
(pk 9 27 0x1a9decad3ef7540522e2f2a05f30b737da012b7b09e398f845daf58d0eed58234d6c263954f0af79a7f3b158b77f80c50a933b24d58351ee643bf504d48205855e7795f96610dc0baf42f4fd758e65765c9ce095fec59cafe86dd7afee353f3941021667e1355b0c05e5846e94b3a55e02c2e35110fce5a33ba234dab16ec36528f48ad9aff13c343605380234785fabf8ec3f6541016bda8f778ca044ca63b45d1e36e533352763cfba9a48a371bce5b98964d9a04ebcdd0517a26136ef09f50469bbfd92d2a3d171b75d33bdd5b6511b7bc3289ad851e9f6a7795938181ac4693019676bf49cd58abfd7416e961ba85325cb09a45607a74cc56272d8708c7602828b9fe3f0dc3402c6348b543560c7ff56a4b1dcbe11b44b28a36f00e148e547823030ad0446b0ae891cadb0a974ca888dbcc6eac76c4966d9aac1898ed148d796017bc2030ff682ed9c198df6a665f30e3a3c9c8735399f0d191bedd42357487019ff04036a2e80cf8d407b47bda542a9))
(br 172
(pk 9 33 0xac731b95a2e2a1b4e1bbe477654b36c6dc8bb35f81aa51381b0ce7448bae8e456fbb6235634d69994cbe320d410ad7b4a9f793976586bac70bb22d1e53bc175fba887e661a94260677b4ae6c71bbab0d3ec236d2ca765f6808f092c775f8035d4fb0d9a5b35b0baa2ed509b6a204031398409c92dec4c43951963b994a4f61985b71b7cb2e537f8b15104af6c49ec98746ea234db8ae1e5ec41a0681b0ce5ed64933bfd8b05406f2967ca95edb98977552d396c9f6b20dd405d948b9d424576d8500baf1b5fc568ae2582ddea20522ba6313f2ba8da2af3158e034654f4b73da029120d426b15a89b849ca36026300b28da2eef05c512d387623648062b8abf6ccb226dbb35f84f0b16e6df0c5d052736d447745768d4ab21db680be593cb80616c75103ca61381c55fc921197d12f2805c860e7eec86d65a4691e5fe919f9adde5280cdb457d3)
(br 174
(pk 8 24 0x5600f670bbc5ba2b891c57355d22f194aa1cf201c70695f9b3b257ef3d496766bc2b612952891a752913187ed5cc6c46758d16ec5a84469e42340b0c164b0a3a9c8ac0a372a5f526347abc9f8119618d82da42b21dcd5ea1753592c46a44f2372903139c887529f068d9faa548abdd4c61f8d73f25e8ae2deea9f03846379565b7658b0a0311ac7a34011a45bc1aa17795be7b2913b7e12b7639fad5d4c636af11a79d3)
(br 178
(pk 9 39 0x9eca15d0ac26dbbdd4c62e834d2d32add5b65c03fd13ebc4f55dc93ae791242c3735c6c993ca4ab68d468c8253735a2e1485196fd1751a6bf67cf3da3ca77392f15c117551e04a049fb486e8af84528ae29036d98c4f0b0df4ce654377bea2ea7e8ba7ebc2eed1501a2d58975835d157347bdb4c6de7e4574e55b46b1aea58d694116e4152adea34a358d7f1768d16346059fdafd731936dde9fa3c5485f45ba84fba930a43bf62bb4c37d74094e89e0f58d29346e4ec06751273d858ca2b9b515cd94e8321b9bd705aff9a37e0aebaac804f20327c51853db51e5f7b31baabc7602338e4b8fc167694ae93d3f074d20edcd1735bbdc6b341637b746c27b01ea68e1789e9c3bc571faba2aea4e691fae72ea90d731b175a86de9616ea64f36c161466a2b8085699a8c8ba6da514e393a3c541d6f8ba29e8dc9cc8ae9f634d1cbe5)
(pk 9 36 0x195872b246c772fa0a665280ce5b5c05d9508d7cda5194fbbcd45252b249e79c2354cfb4871e67e359e4345d6d8a537718cd672cdf672d33764d4db52e64f09d031ae7df23b8532b481bb597d12a66b398c0682d280fe94ba60117549af388ae6d64f8101a2ef6e734be46ebc376996cb2322fc0aa51b27a736837da919339068aee4bc28f36c37af77b4c3f21dcf5f8f2c38e738966fd42e97c6dac4cf26a6dbaa4b7b457c986d28f6949da63bb1c0933e0423397b57b566aef2cec377a44adc6f516630fcd522cf24f638d8072a664b29416f7b46af46a3403693bf4df28f36f09a32cf5f95751b4f611261413836ac9cb2afdd559dcc3f391db2859cd59c9e4ec339412fc79b05b464b1b40d1fde39c1bf093bbc5ba8d5d0069c984699cf9c97d5f87e08f286f463b05811900b9f4a737c95986025401a7f67cb46a517427e936defb201ca8f1393158a68f1caffa8e340c55b41632e652bd939f28713a593ed5046b05e3bba858ae00d15672792d4690f85cd04d46b2a012b7cb4cba0d056d753797)))))
(br 171
(br 146
(br 133
(pk 8 26 0x12e1d72816760544edc771ec5bf557395a012726039af68e94f84118fc74cbc53aa98b774cd454789a91be16efdd21fbbdbb840c5a035f39cf407275a7252ef7ea784f3d7ebbd67714536c1df17386dcccc363f13c99fe1603e58f09f1434b636e080e6df544f20f50cc5aef7fbe422d233d390188eff7c9e9b4e36b42322f6bbaaef9eb894c3f059cbf5674bc7652ca2d266dbbcee55d15fe97b16caef7ea466dace5aa5a1fa571d9cb34a504b787ac3d0dc7e555cbefd03b50cafde2b4bed72afd695c1d3172e2d119a8ec4c9e1f94dbb7f)
(pk 9 31 0xb49e0b258b55d2b9641a11bd98b973902efa571bc12835b4b66f9058ce3ef0c5a4e16658f26610eb728334aeef837b73284682edf5b98606479325c4eb774f69776e1100704d3eabbcb55df6e905390e5b06f58d34792faa97748e4220cc4f04066c825b25c1602ec8de577c1add7b3b38846dd1dbda661db91bdde647a03162f362682978f00cc96c1add6a104ed3306f53a99046ea8caafae196b32dfdbf2d9de6f1d72fc8b63c5308832166c02be6b8fc3cbca3223261365195fdde5b4105ee9ded7031b65b3597d7f7e89fb0326cb7ba9c5a04ad4db22f4bd8b0177aae8890dae6dd1e031affa908d3551ac59ad2f239387e037cb7eef15aaf479802f9a4b2a094c068cc9d1e4cd4ba5c419e607ad8b7b11a6aa27b1584771cbaa66094d60b137c8ca5c99c57797fe65ff0dfa53295116b77d80e2316a294b889a888d3b3547950a8f9362fdfcc6262d582275f7acb439e6a5fa6f89cee17fe7f3860361513d4f))
(br 114
(br 161
(pk 5 13 0x3894cf446c1ea64fe94a1fb74be8af6e64f)
(br 137
(pk 7 27 0xb7d975dbbbddf05a0863f6b4e706761f846e91b22dff929bec324abad74bf7d86d3fb696d0bd128463b6b8c1a0906364babe52919974c7de0fc16cd20e182f22256f77d38edce0daee908c4e9ec50440987ba0d54f046bd2d2702f8f0c6049e7cda822d7a4fd6452b)
(br 135
(pk 9 30 0x9cf5e0dbb8decf6b94dcef9017f35c1b8d37c0f18d48653c4f3314a3f24a03bf139746cbdb2d4c49e5295c4681e075c1af907886419929a40460dae4f04635f00817cb8ba3ba0c9293a24a9f884b5af433c680bc7e3dc3f60b0b7d84d7587ba0b74c476529aa6705862fb0ca57ca5706f782dbae349fd2273d77daef6d257394ba4163649e6a427c94b3ddf0881a2f9252671a0e909be82d6e9cec8d446b4f78768cd0c37b6c69094d674896bff20141528db5b3a657098be9df3ec92f301af2da4f99893ca50733c05f2eddbb833737b36c469ad2b97c97ce4952b8c604b66d82ce97cc135974df7b045e8be77b46324f7658b55c9a090c87174254ae416a5b3585628e06ad37ef4ddf9ed361a94b3e09fe837371a235bbbbd2e5aac303cdf2b7738de0d2db75d3d482749ed9061323560d924f073533433aac4ee0cc99eeedd56586d3b9c6f069360e1120f53e65706cee4e5d06731ad84dac4ea437cbf1b44ad727b748366b0c234ae3b415f9f)
(pk 9 31 0x13816d6e5d77c062bb1ecd26ddd6f315d1dab7a0b9d1982ddf3757d9a6c83b418f7e3b03111de4e4f77336661b0884facf82597d7640f356948cdb04a95d92e346f5aef6e939936a94279f109c6b69ad6bd0eda775b6bf5baab156596d2b846530fc4f04cf5f5b553326ddc4e97417cc021f94a8f7575a91eb5b8cb0822efbb76d758a17f6fb13b9a2b9d2b94c37b4a50fddf2fa08c9b52c8e10a18e59e9387e0b198f15a79b411444be1b610984d3fae7ddf09c50cccc9fddc024e803852bb9cbe8f169b4cc65255d00ab71594af60e0db9ddbd3335759f17c9e21365ba75ed34b46cf238f7f44687e52a5dedbe0d8120cd42fc1cba534782292b893dba5f29465ef0c5d039d653cd051e4e87073bf53a5744a3b009336dbf4cc0be5c4799a6f0be5ed835ce6a61431b41facc3354199c5386d7d75d67c37fe616912e023bc3144ba626f9acb65f01cd51611375d70c9f7a21494a52d19e9))))
(br 178
(br 135
(pk 8 27 0x6e86c0f92baabf9ba19ceaafe4464acf2a73ff03a36e431555d7505df1b2d7f93e5375634f4cbed9d89297f5cd7cf0263004ee015f0b0e72f568cdd0989c5518bdc97487ec644e6c2b2b9a5da5f005cc103f135ce627baca0b711dd3c71bf80762076ee95c1d058ec9ca699b5bbaa4f2fcf8d29389a094dafc4df12feca8ec078ec8e972cba82dae4b41069abe629834f6540f21b75cca75c877edb49940d18d94fd5bd1ba9ae4c9d04966dce26c596afcecf36cbfb5dcfb0ee7c328efa351bed059e1d20b51cffedfa624e9f05fffdfcb2652a72ba4f52b272ff37c6c81dca5f54590e3b8a52cca5f81e072986ca925bf6ba5cf47abfee8c8a73ce6166aef21)
(br 134
(pk 5 21 0xab1c3f03dba7adbb9c766953a21d5cd5b3d635fe270b2f89e3dfad2a89be0729456d)
(br 110
(pk 7 20 0x17d5dfe162b25acf359f3252250cd9a5f17ce5252d2936f99ce09de8204abd11b732b5c0bd12c04e5cd468dee73597d1e999e8ca7bfa5dc40384f40b720cdadc5b440b4e6ba945074765327b74bf3e29438f4771533fda29b)
(pk 9 31 0x3fffc9e7c3f6b75ad712e95d17abd074166525f8907ec72d4df03a4a38b2ad6ef8e5f13eb769d404164e4c4303cd5bbb1f4a3289fa94a2bdb1cdb6ee6a99f12f89c787ba37ca5e0d67afe6d965576bb7fccea4ef936c77219652f2fb4a8a8f4cd7f530e4a59e8a075a1aae6592a00ad55ded97ddbc5628af6e61aa2a470382ca6761ed336fcb7ab9136d452f81da541dd0e3d4128eeb422cdb6fcf4df14c54797c0e870f4aba981f9453b38f6b4ec4ceb3e074116f30c4d67104f8ad3936d9e04be3683c7737d2f4b938ec7e1493ad3536c874bb3dbb7f0edcc2c7b27a532c7e68f47b724be3b281ddb2df45b02dfa72fa3c0393b1f89ab2f8063d46a5e47babaa6fa1c3f679667c5b27e621c5059b2282ab52e9c68d6aae6dc3f1ddaea51e2ce8f044a6dd1da29b65f5b3e01c3fa008ab2a0a290c0eefe2f627e664cf01e8f716ba70ced0168f6ef3415fd9e8ad76fc19c7702dbf36c77cd715137da5197a2d5215fd4f))))
(br 175
(pk 0 0 0x0)
(br 202
(br 74
(pk 7 27 0x13495cecd1d97c6d92fda913f493c6b37bbc54c613ca75470aed3db2ba90f99c42c0e145d9f2cf1e2970cea528153a0b16f64332a215e38ff36c3f19528a5ca4cceaf561f113f08c24ca5744e275d3b9ce421b6862dc2fac2e90fad57cf)
(pk 9 29 0x202fd796a371645e6dda3059f0744f2a2138e3bdb994a62cdbfc98ed76ac6543eaa20eec243977178d51792df2a29c4f10bacdba90b22a15d7890e52b1dcd48a63ceb6f8a53cd71f9d7a46c64529c0d73a884698a4acd4cda6c24e8f73fd0849d008a828cae86d042adf4fa8b1dab3bd3eecbd97d7cbcb68dd65eae758ebd7ab94aa2d2e218583ad21b0775d3b06917b9bab46529be1b77909b73a4869d44e2ff2c9f69470de0a9f47939d7577b69bf5d58e630fca44f2168f3dfe14b469f35713a1b3ccf21fb13a38d5b59576d8067cb066a6adedb3e8b3a948256def0d8cae7c2266dae87e637104e3d7c8f5232f79b60b21b3f984d3323b3c164f4ff55d4c923e3805c5cda4022a4f63b89dcff52f5814a43f35d3d7f2aebad377a8a4a3bb3c92b3c166d8ee247593d8d615a53567fad98c576d6491a1c5605cf145e12fcfb6985de5905b3c8f9feb68ccacf1d87e0b75f327fe83cd703c04358e8f8bcabfcbd98e167eb483a7179b747177cb16eeaffc3))
(pk 9 33 0x1b6abe2c875149546bb2595837ac42ada8602b94e91d15dcad96bbac6bdb33c1e53098dbb642bb404e973ea493cb85e17cd60756f44ac285fd2491366b99ba86ef9c41e659eb42d2a67816566b9be4cbd5ded722f06f168cdb59ae6ea69444cf32d77973b671c2c976f8ba2a9f31898ac3f6790c0548ea6b79f3cb525307531e226cf05e8c437966d9e5b5b4d8e14f1764ba9f5a4774994b42cb06a6cf3a65c262a3288809bee699e2c0b826b974df074d9d48bcc55a5dd388de8faceb39eba94437ca572d6fd3303ba48723a5dde0b194fbab3cd721ae933822e94a6cea52d5ba1754babe5de545f751b0580f30a6563b9908541dd57617831d954cce5c52f8e94e5306b35fa5a2faecf8cb1edf3089c10bb1ea415ba1b17cba36c292a3d3a222b5292514a425288f31dea5012f7be798554a2bbe9f697691e249bc313d1169b49dcc6e5713b0ccc4fa3a5f0c5a6acf078b5cd860bc1139968ab28d938bf1da5d86aea261352390e3a7bfcb1))))))
(br 174
(br 146
(br 125
(pk 8 22 0x47938dbf4bea7e5f3a40eea7950834d4bf944c4ecf193511a1b02b4ca8f530dd789c36b774dd2a27c70f56fb27e48efe48da94cbe8d9658a541d38d86dcb5dc4e899fa80e9b0d03ceb530dd78c19049d6baa1941905bb81d141ad72f939d7335b5728670d1e03cc27c3156389315cdecd638b19799cfaa22ef94ccabef6e9153abdb912dce0b34033e75c720c7a91d5389860f9b8d06bf4d6022df68aaf03)
(br 155
(pk 8 27 0x5b9f5ef9414fc9c6ce5de8a2745c4c7304166a55abd146dadfa99aea2daf452a779cbf58f3e4fc786ce9ca111d517d88c81d331dd5e9f6b702f044ab2fa3d157f348aa98d33babdd4b641806ae439a8c6bf4d639139b2a16fde430b72d58331987bee2f899e757aa3c9c553e8a5f84c6c5f6b010226a9127ea06010bf24e52dbe5bf479d42c6953044bedf5c69dbf5c733f18d271b57956cf63a2f31381dca353371dcca7d46b334c44f672ace64f14c7dfb0e31d395479339f01a915f144e816044bf944ef31500ed26ceacce4182cd6cd75609d70e33d6bbc99d5bc0ee6269cd4966b7eaae65d28b97d9a36ef969c87e4e6fbaab3b88e667bc4efe7796cf8b5046c9dae41a2818b4d4ee4fe1dd)
(pk 8 32 0x2dc377a2a7cd6ca1313e39d74d5e3c84483618f3f2731a71f7e0300f0a0a2a59865bfa13e3b0dbaef01a2a7d1e727719b87a7b29c5fb3c64cfe711d8f04c70704a8f7306a845bb0e75d3ac37e8abd93f5eb4ab3596c524690604ca01eacf69be5857f6ea6675829892cb647d79e4063f728c98d7f7cb6295dba26d34e57fb452664e6c916b16b0e1bd02dc58e8a3665cd21c7656f3399904f1ca811795fc776135bf5a8e6b53f20c6ca5debf9ab0d7c6a438a9a48e4b68c86cf2b)))
(br 126
(br 194
(pk 7 27 0x1ef569717c5771065bb8d18d639e42dd68b434a569b0e507bb794cca4196c5bc8700aeec8b758316f6906bb7a7d3feb6cb4167a3ceb728a30b182907a4df295ae0601e05b2c51a1a5a7a9aad96cf13f6820329a3cebe611a9c02df699ca2ae8833a4ab91ac39178b78b77649c875d348c6b1c3f679c9689d2985bf1aede9fa295)
(br 202
(pk 8 30 0x20f09dfc4d87079a89e7c9feb48ccaeb1502248bfdf4265682ba6699a0fc70af6cab782a26efb7e9f759aa0b35d7293303ae03f8d6cb1749fa407ba5dbd8c271e5289c6eea9a53e2177a3d8456eb6758ed7155300426557456693527754a547b1dd4020a29f598e544b2fe1574567bfdcd1774f89d4bf84b99a46f6e71bc341e4197f2b3ac0b6590d9ec747b7e825294f98549c26a59880d2af05764a31facca0ce6908d20c862652fb0bb94dc674bbedd237d9603c08435382159e75e989e3d3ee6be35d74c279ca95dd46bc3995d92ea66ed96fa21612f808ee6fb3db2fac5f630aa747ba45382713f575d22a6a17fd89a0a7337ab3d250a613575cfc5c650125ace63711834c5b2ddbd3feb4958732f5054794a3f)
(pk 9 30 0x1a546b7e2fc833dca266fdd921969a5d5275fc930428a846bd957fa2de55d069f957a34967381846bd4c48615aeba063609066790c1ae7ce8569b37a51e00e5e6c709b2c502a94528a8fc5d0b5e5b2cd2634b3d398fc5d9f7380d1e3d8ae92962e1519d5f77b3469e7258b7a7e7adfa08a9575d0a8f69b1f888216464f846ae9b721cf27a11beca563e11569f9a45d5ad96a35c8033187e8b8a85115cd330191a1fba4be8f21b3dd9d89c514ba962ee13d48ca51a49e0b7ed41cfb16cf90d6ee4b76f3c9d5695096e539efd9ed347a6251aab8fc0646bcb0832fe4a52f513b882fda32ac06692df601ebafe4971a09f120d0546aaea520f538cf86e21e91a58c287e8f7307f8e1a7ed2ca8edc9c50794bc73be09ad2bbf53ee5854cf65d1c4a9c62ba43f3190e827aa652b2958c65d267148369b9b5c59f1d1eef2e8f67cd32a6b7345ca50baa6167e297a8062a7ab381dbf4cd8745c15b2d573181e3f0165eb)))
(br 121
(pk 8 22 0x308173779e4214b4cc5515dceb5780ba8d94ecbccac6295c9222314a390fd3a5e27ca29958473f2bc8d14a860b2d25e795fd849ff5b1603ee0ce4832182340f4e88ae0d1982d1e998add6e9452a75839d75e1691a0789c53eeb75017300a942aef62c8643a4ae602ea71aeb214e2988c533cf4804cbd722778aba4f201ca57a94569f754181d137581d1456af55dd202c2b4c9a6914bd331b7788dcf1b95ef60b19c3)
(br 181
(pk 8 21 0x72baeaf6b4f4425f75a0b4a37294eaef62cc62159fd84d677951bc88b4d86cba0675d79de36fd08b071a9748d08d0de45fa4181cd6c2adc2ef7a0b2a286982cf7b032455b92201c5af2bd06192b1cf07a8035a371741caf7556fe90dcadb2ca5264933a5d2344f845d612a2d04a8a4956dee34d62d3faae6361c581195ba5d29514967a078dcfd5ec3233acadc6e1f98df2d8baab79a885867962c03c4a72f)
(pk 9 38 0x35360b62d5766a08dc2b3c5ba85ba2ee75f320cb606b39246f17e25c5650dcfb4a67fb00e3c719fcbc1b82b981b2a5e734194a2ffa803da8db9cfca80a6547a9af8a8dc730a3745c771541a2a7c6f5d0969fa5e2a418c1846f6146cb882d951e37a29080a97a5b299e97cfd3eecd789fc5e10343296ea2a75371bd423b95904468d84699e1337dd9979b20c2317e25ebafd9f0795e56477b3487ee34c6c34505b7b979e3a49f5d2644a8b5e1faac1a62fadfa33ebcacdf66210c29867d5e5f85f97525489be0d16e8330abc6e0a7a9118355c3f31a2e9691a08daf15b191c2692a62e76106b0d5e41a28afd9ec5a646dcfc682b579e8eee2b5252aef22aba85ce3b7e7e120ccdfd37dd667cfc1ac3690327f2806ef52810140b02b9a7d1e297a9d90ce6b9fa9abc6c4b02918b4ad846e862740e439ebf523d508d3d21cf26aeb618d8add4926929b88825d4311a9f659fba44252b9)))))
(br 177
(br 135
(pk 9 37 0x1803ef4bcdf02862349dbaccf9d10887ecef378073ebfa4a5d16cdd22219af3bcb2fe41896188b10d64ec5d92984322755ca6aa0ba49e1f9575d3da0d3e0327130421be5b16415a92fe95752896862472f5843bf195752539416fc43033c969b80d3762c46a44db3973906d54800fb24f3a5be62ae9177cb52e792d52676c496f2c161fb7483f636ef732a2adde4f4bc4b4e1169181c55d26d9c88d48bcb1b73e8e1eff542377792cf24f489a9c91aabb253ec5974836ffe403c30a506af7c9a93885cdd24cec5b3a5a360cef2c8ef4928f57f1b820cdbf008cafeeb2c91dba0bc38de39819c8447bdf0d83806033b97a6adc5e41fb1cdef54ef431d9024711a5d20dfa5f5113ca45ed7c677d9b1fd3555d49faec83465865aaba44d44c160321baa479f1e90ca4845d4fd784691cd52eaba44864f2e9c87edf82d86ef2a712af959a5d05b0dba52b98d91c86b661bdf3ed)
(br 127
(pk 8 26 0xba5f2946f4511c4f995dda1b8b86f2a4f8da84db7eb0d23157b0d27edaf2cadeae653f5867d140833b48d33ad18199fe740e9f0305bcb5fdba163d2375a08e02799f93d0c46bcb03f98469b601ce9e2f6cadb21ad20c2efb369576ee95fc9ec39cc9bc8c5b3bedbe20c0bc26e29e1d1098b52f141cb6dcfdd79d09cbc97fd04db6a34b2418348dd3003f368afe216dbf5d2d37a1b6f4eb154fcdfdac2d791046fb01f98afc8ebdbce4f0666c04760362c035a32653722af83408b1b9b69196f58399bae4ff9ded3e4193ffaf90dbd6f955c468edbafd8acd2d13e6059501c479fc23dc308edb619ed10f2c28e4fd2e6db16d34bc6f6ba87acb50ebf)
(br 181
(pk 7 29 0x8aa2ab91d22978914b2343f36b90af548bc519917758586f0c22c198b2cea701655861f9ca5e4771027a016300af9ba0621846ed76458969b51d224197c6d25319efb11fe4c91b8f36c5211bb4966d9f9cb0c1697abf75a4406d4ce8dcc94a21c1)
(br 123
(pk 8 26 0x15725b6b0c4b0d8ec0f0380939ba6ebfa4b3f796fdce9e40450fbc4f1acfd68962c833fa92e9e4168bb4648d393bcb497ae8dc05d64e8e7794bf4b5e5e17c925cefb7105ba49e174daa5cc8d1bde44bd2f164fe464ffb22ead33a9d19a3c8a04db573280f797f4537ce41655b1697ba4f2e24fd751ed4ca8ae6c5a5e8e6749f864bff48a45cecc5317ec9efdda3cc662dab809ef0d1e37277c9620090d8b132c5572adef0d109809ab4797499c6e324ef961259a88d9104925a3b68edfa6b16bf)
(br 161
(pk 6 26 0x1ab1bbbc8d0694cf2ecbf476aff99cf7e4e97858e2d57616494a6d474789f81675fa3711ac31cb11af4f26b3e1aed4320b2a7906f9)
(pk 9 33 0x6c6ee92f89c52748b20d23098161b1652fd5089d6a8d779ab04cdc9f5a2358b66766b0ddefd20debdb3a337985ff3406918177bd3996517fd399b1756c03eb619cd6aae7377a39cc3626f4065b7b2fb8bc02e2f37ded22cb55425d2f9910c88977ebddfed114a7ac8e0d2bfcd2bf36235ef9c1b1afde91c4dcf3edd1b295ef24293d22f6194a97b34834bf31b62d22afcdf7481dceabb7e5b2722cfb51d68e7af200f7a4f01a5ec5833b3a5fda48c51b6c5ce11b5f9d7571ea739898b3b58b473ac4fcec30d39bca584c370dc4c066db40e9186e03024446ea453bb93f6f86f33d6296d1b86e5a0daba879fc27f9ddbde9f10bdb250cab83747019bf93687abf932f995cb09c557ec3012193f6a36456d6181d9a32ef13ebe60ba4d22cd486e73c87e5f25f375a927ca5d24f57e432382dba6a824b7594a8af7bf7c885b657e6749e1ba09a8d9b6064e1b1bcbca62d51bd7f3e01fd2bfeb25dc89e372f885d96e9e407226c5251ba9295ec437b6d27f3ab66741f8193abfe77ce119d8a37395fc27de36d497f4e0dc0906106eb27ba4426bb16dbd08fdeb065b2670bb3e8348bd94a5310a293ce70883e78f))))))
(br 180
(br 163
(pk 9 30 0xeb2e945d204cbc57f25a3ca6a59e0e97dcc5b8987e5d05b74ed86294e0ee8b252e6ac1af2d1ecf4168ca5ce6d9562fcba02eb7232f54cd05b71ca78c9ba4f58314c9ea404166dc662804d869e614cbe3b1bf326a239e2e90a6eabda2ba5c7742c42ca360c4f55950b152028613d9ec37b0fc1745df3d2d5319b72ac8775af03b0304a2433748dfaf60703c7b02c94fcbe439a94c0f4ecd759751e4f1de11a09563796a9751e0533260d3ac679811f554fe91bf4e5a620706bd81ecd2ebad49d47ee20dd84db06b0cf40bb703974868f757b64393dcdc6bc7126afdd3be01077536d281872d5d9698bf3b7a181e6d92d9e559d627eaa4234b8edec14f7d756a34babbd246f1b737391f9e3b6f7a379647aaecf796f6558c8d82c5fe631b4b0ce93a4edbb71aa903cdb31f139c4a589c4b72664ffa9ccc82d862fe09e58c81c7)
(br 172
(pk 9 32 0x1eb6ca10a0137b4a09542cd72d3f3c92d0407fb3d42f391cb0101bd9ed7eeaafe8a8f263d259bb0c0272f1c1348c0d104ebf514e3bc6fb49f0dc0cc750b34adce29cb39b97dec9f0327ded7e658f2bf4b17ebd8605bb8432ca0d6ee9851dd260327e66d34bdee68f274f1d5150bdcd1727ed077a24b720b77b8923d28f32813cb4e57f84dae2afc76d3c731cd3693228a7d7b0c14a85fe60a0b16207152774b0d8e023ca841a3782d2b97c0ec7278d96a8374b20f31dd845ab8e9db44ef55e018f0f3d4ad7e57e372fb4a56eef845a3dc49c0e72c0483d2e340f48b69804d828340c30e0446718db465a40c5f94d0bc9e01c78a36e12c8253cb0c0f4fcf4c68f0593aac027ac76d91e0dd3869b68bb0dd5167faceb08d06e02833f2fbadc69b6d2bbf69300a74506e03b67c7a9faf244e5929f93809506d877dac596eab85fb9910581a469b54c9e371c8ab7965baaf3f85e61c62ceca60303c05ccdbda7a4f4439ef119ca64f27258ae15d)
(br 175
(pk 9 30 0x114e5ed0403c4e2030aca015d245996e811367b1b70ee064d0c3b923a573416d84c6dcc649c27d4add23cd00d787639d7b3dc499390e3bd10073ba64f4fc0632f655933c8b1b4f8dd67f6ee9748a57667694770513fbcadc8748f680dfab97bf5148b4aef6835fb0c6fc3700f37565d3ae7f4b906446c821433facfed1b160673b819ce5ad513baf79b55fbb936490e7516aa7919455b94477410564e68074a9634a92b9b6ddbd36de56e37939cbcb1b93f444948d45cf6e8d225922c09dc6f755256ee95c33cc6e01a21ddb6694296768775134b6e76f6784596dbd36deef6539292b75147b7517d302c9deebf08d02c0a62c3452eb76bcaf4ffd0253ac161a2b3c23433987b5a5479173999fd52cd1a76674aeec9b747bf53f44998ee916ef4fa78c89fa1b4a8f11a6c3b9a51df6cb8a2cf4ba58da574782566b6d7ed445c0c91c893e9caff893f140333136e8cf919b22f86f64f28d7e11a5031ca797483ba39370068673ccd28c39b0fc640ca66953c73cc4dba95dd46fda2eb25a371765d4d24e43ca25baa088199b99f2b9cb3a9bafc01a5b2a904d3d5fb680e459deea8f695873e01afeb)
(br 195
(pk 6 34 0x311bed4a441667a2e0b48b1baa0c72bac2b0dcd1fceb3a0ba5159a67d7807a60532dd00522dde7724f36e2c413f3ebebf00f09ab7eef136d15)
(br 178
(pk 8 26 0xdc6f6790e095ed15c522cadc1a27e29e50fd2d177147b1ca8d1b4e744afd4f2efa08ee8f61d0bd14be53de454f32b6ce20602d9eb3afeefa15da74be55bda5b7e25f3af33ce4d5956ab90e094b23794abd740e2e84db68a1fa2e82ef1b79d6502175332961ce66f95c4068225fb63a7ce6ca0baf164084cee35df95b9e41b937109e50eecf2adcdc80abf346a4ca9e69d78f269073de395da3db1d9e0e956e6dd4b292ea2a330c7c55fb0edff54ae156ede980d3d11b1905)
(pk 9 27 0x289d9cee80f0962ef3dda288ed34ebbcb71658b1ddc58e8f1b06b6e0b3ae49b5b6e743012705488ecf3a7dd2af10fa82ce2e5868f2709e98efc88136c13f8f3e3876588dc77eb0c7652eb9bb3ced1a7c9edfacfd682f6a226558b1355200975ee453f846de7678ee8a8bb0914751bf586f850cc3c6810377e29790079f4cead45781a24f04ebc070a1b773c8da15d1777cc3b0fa942d46b041a4e5229eb0e5e7babcb0a916952c1327ceba80a3c6f4561162d29a7bc33a1aa141291bde59a4c6dd0a13a28bb0a3da5751be9d174111b8eb5f8a0b1b7bf27051b73887d4d253cc0c4fc6dd0c06bf8ee37eb375a89c1ce4c7e6df84e0f768806ce8339749e0897c64b136c5d39f56745b82c06d3ad2badcef69f1bed10f0905ed7f0598c6ecac32eb99cb742933733acc82c8a98d2da2dd958409a5cfc6dc76c395149e27d7d119fec8747a46e46cb078e62db49e7649fb5a263e16b739e227f493f5227c441602540df361e7009c53b280549cfcc77c745c73e799887c30081bda3ce7af1bbbdd44cd456bf))))))
(br 178
(pk 9 30 0x122a44c6e18bbce582f6b62146aca7a97c5f29e6a10de94cfaf09ba8695f97514a9a5052750b46d8a441aafca4546e04db6986eea154f8e3bf69e73a63819c757372de58ea1266d34a0c7a26e4daede6da843be7ba949a5871eb9cd33a1a2eb99c8ee69015d99d9e541521e7e4ff3adfacfee7f34f7a180a0d436a45c2056d57eef4bd5cef0ab0d20dd5b542c26d82ce4d59a599d2f55c8767a1fb62ada5fd0a828822a7953edba298aa3584f6f9396db7e8b9381bd47cb098db15fc3f6ec888416d19b40c9c9e4ceeb9e733c9b1575dcce75afc5d7165020107ea442bfb751452b2ca53aafde827b51c37c75b06e52ddbdae2adeef3df52f9331eed3745ddaababf1d88476da3264fc0cbe6685b7ef7ccd34ec22e94cf22fe5d0d755df1ddbacf29aafecca4c3f05b883f4f699cebd5bdde543733d7628555e7372db8e32f302290efab0a4a6e9ec9f2953981279b7899abe71af3dae9ce28a78f9d175d58e722a677da2abc17edd1)
(br 172
(pk 9 27 0x278e4ee6d376997d14e69ce6ef0ee4f2c94add64a19074ded9339f4a73e8d4239137b618ee2dc76977c96443d3710d36834ba8aea0ef963905270293736c486d2033f06a664c266e275ce5d36b7c27a338b71990ee939dcde914f7be1373ef09f9673d1b0c79973af4c050d695040d6f9efc81539cfa818433969cfdc4e360c420b7978e7c9e5a33a2ed28cb0ddf66769ba9cd3c05b600f62c235d7126636194a4f74b1d84833e5dfedb6269415b6691a5384f4dd429ae9380aed19c76e2e95830105b1d0c03cf2f0e98ae2ddb7b6efabd5bc066c059a13efedf9a4be0b3ab99c0f0108f99331dd870193f9665013dbeb3b375c84fd5374e4559a0337699d61ac70dcd9d5cce398cc8602b8226d82a6ef3d4d883276cca3799f339cc4e6e47608fcb2f930a8079f79144f01c757f39d46ef6bf)
(br 169
(pk 7 29 0x19fdbf755a750ae831465e4ff2e2f51a4ce65dacce439508352dad890e378406489cb0ed890fd4c2db1abc373fbf5bf73f87ee9152acdf2fa72c6edd619a975cdd6ae4f2ae0655f1629723602b850695701e55c0fde798e5babf3d)
(br 176
(pk 9 27 0x262b75bbe5f511bb68f74a2a151b81797c5bd746976c53aca545c71c688a526820670a3def67514a2ce95b9e7699d510d1e9d68e4855d43f7597548f74ac734aa2e2f02762fa2ba87e5d16e0783a45cf0171d963727bdb9656b70fcba27b7d149ca21a510e9edd56941a4e8bae51086255276f026e83d8e4e8ab57b1c0aa50fdd405aef6e25f8c76a29ebe7056d8bd1a7a9968944ab4a33e8d79ccd768eaf38e7b31dd53e746a63fac79d4e7e3529414043f19416c4a3bb6109b751cb10bab1f98a26f60ccea08d94aeb17e32691bba8841405563cba8dd448759c159d33a421351c3945a5389f9c7b79d74852a202ba56e769946bd8e21cf978c593dedcbc56370573fb7515de7a161de5bf32927694d28139f53db62c2872f9f3f8d93753c45e56eb325edb175773887295a876d21b3528d7b6a33290348362d3155cd256e792eb6853add79cdba520a889fd99e566a5295ba46439b60d3ad4f39f818375794aba694577b1d8b39c21b816e69cbe9980cea04d5423babc54ea1a583c7649d6d8f386f0bbebf)
(pk 8 27 0x75869754ba7c725d2205172b733d8e02cd16e036e94ac32e99f9de663fb19fd625f9bbff3b4f9d29ae1b01eb6ee72da535270a25f9a0c79fd1efe4028357ec775af15b809f2a5779cb75b0dfa6a8bb9c64076b4c213df3afe0192975868ad88074cd59b53d8b35d2cb8f24c835f9d60a1896a95bb9d9afd351589fa54e48996bf2bf36260acd73b880cf26bd44fe6177af7a3cb01abc8365667afd22f6738177be5b59d45d8bc202b0a0809a501abb9f39a30d63bab4d8b1377b6c2702fb45c9e8a9997ce7c72ed5cdb05a6b3b7e260d62c6e7a2aa5422701d1))))))))))
(br 171
(br 87
(br 114
(br 133
(pk 8 26 0x1b2d29014537c4e8bf3d278e9988df749b0dc53a7749e772986c980beec03cef6aa70452e6c079dc59e2ef7b540e66ee94dd54c43f450586f9c37761b73a2a626c4ee076467396bfe15c8f05fb545af4368e4f4e26b37dccd1aaebd66e89a74c54f44a95d059abe0ee9a025571789fce47fb86d8c9777ca6d2a57753ca0b9f6208da4efee8d298817d55a0459af7e92253a5bebf863aa1b05ee77b55ba5f4e4689a37c9e5f29757ac0f7b75013b07e8f23e09ed7c07dd77898df82f0660d77d1eafcbe82b8c196bfc5a0f0388d2625fd89bb93366bb8835fe1611af7d51b640f17e64ad18d49d32eff11a261835f4e47a0b37a86d3c8f1bc30a715dd1)
(br 139
(pk 8 27 0x1a571415d7b37dd2ab1565b882c3f06bbe04cfc2ddc0e678df234d20e84d82d5a2cb16c8081cdd5a2efb6257596324a494b42b0304dd0792e0e01f6234a6629c5d26297374df5d294e12f05748eda0729c22e868baf2edc5dd28edcfde7b2d211d29e2822457bea85bdb411457545d537602d3930828cc76c27a4047d7b2d208398c4d38634f25044166c379254fd41be9cd7520bc4f250d91a7a74908a7be7b264c41c117541da9ea6d1aa7046bae975044de148237c2b020d4945a4690ec94e018a496ec5bd40e3dae8913b246f0903b537e7744269d26d85ed8345fa8a76ea289833755df0d8396b6bb77382a4a3b54fecd4f)
(pk 8 37 0x9b042fdae320cc0bd7657068ccdf2383a3b30d34243d02ba6bee9ae4deb73d29a595cd3ef9041d5f9a7d241523d8a6d43aec07362e93175a8bbee1eb4a972eed66b752bbdc240e039b77dd26f89b4d869e679e99e9f25443d02eaa5723bdc873503abf1346652a2c98f0b20fd257a19234792e92bc7a910fb279abbc161967f31fea5389fbe05931383885e9c5bc237589b0b697fa439fbc426efc421895b7a483bae63b3189c9bd89c1cc9ef83bbd357cd7e77c8d13b0cf07df5f3614416fc16dde6f6da5d03d925f03a3deeafc6c3225d537d86e9012b04d09cd7cbeacc44d327930e88d211f31ab9bd00eee39faa69edce698ba428e90a761dbbdba0ac32cc96089822c966f5)))
(br 146
(br 133
(pk 8 30 0x4e6c7695c0f1426236474e82b4081a4e72eb6ecb9df0a14d5736e28d92d412288d2d067778465374b7769c87e1b0b4baf9d64e531da79a8ff59c9fd672e7354ba5770fc0bcb48a9eec4b8585ad517dcb9ca69eff2ceb4d2b1782bb8e5add245a5b87277274df0fc2a285a9e1fa5c166f9eac5e275bb9cf582d0ef1759b21b0a7157d3836772fb9dd57e93baf345ff62627dd86c0c78307dbbd9c899681e1fbbc0bda32705793e463711b6b9d53b37c4e3d7f17f680aec3f3cb742201d9a15d2267b3537c0ac6271e7560872b348cb31ef4ea858d95d80a280d2d95dfaefb771f4adcf4e729baeb79ea013ca29489a22c9390fd7f5da625f47d1)
(br 135
(pk 8 32 0x379c57d1f1991c4697f0742f06661858bb66c3f3930f5c354a3504edb5cc319dab631fde27b9e50df7cef533688c38ebb532018c18f7ac61b3df912411dd2093208f6a8de19d1e79045abf5f20d64f503b5f6a4f5fd8423650d5137cb9ddf3c8343f6d64a901ca8f46f6d16f39c464aeb5422c2ff9259479ef10bf93945dcc697bfd49d5ab7c856f920e263d29826d149579f62f94a7)
(pk 9 42 0xc31659477044833ac5e320cc0e9795ba576e9e41166837a949d62bbe5f18d8604e68e411e7a98fd9b148c252ecd31b8fe8c32bf71b151ed04057c117558545ee47318d88b0d86c4b88262808570cc77f3db0f241b6a468d49986510671dd236195b83a7976f06607ca18acedd0696abdc22d7f77cbe2a36f6b47fe5134ae05bd88d29ad4c5d6cae0c116e8ca2b35eeef9e5e9046d163ce6a204f359dee6364c513414f1457f1b754772fa3cf41a02632b7b16f11ac94e3aa05e564acefd06f53aa2bedce47fb89b75df3c9d42207133a71dd857f2fa293c6f4c49229b0458923d8c4694ba9cd686da987ee26a234d6dd9edd5e78c77e9a572977c9c0e02978351e088eebf97c6d928a1b2bd60deb865c50585ce3621818a758372acc56e0d5a0672617c5697f336ed73189bd9cb895ba93c9eed)))
(br 162
(pk 9 30 0x24a6edc4c468ed962a7d3cdb2da079c911d1b35a506c4c7bdc0b0a3dd3c146ca60b6de6094bb1647599b645dc4c9a55d40adb82a91ac954fe6db4fe9aa2b26e8fd914175c0bfe024ae69fc237f7daec96d32ccd8ac82397c72e20958117dec49efe4f67647184d81e43aeca4165327bbe072ff791fa53bda547bf424a4a88f4452977794c16bb08c8ed751276946dee3790ad664ea3cc0a9743d0497d2bfd7612362a77bc9a66a79038065d257bd99ae5276a277a3e50f29771d9bfdcc04d2c3d0bc235d8c949c8a608371ed2a09c93a4144524761b234a66ad44ef47894878469aa1e7708d3477f3b1e4d80f95cfe11b841dec57f97346ff61b31a8d591a795172551261e51fd23ca5d34fdda3caca89afc611a8f7312783f617fb2a40b516ae2ae89e3f3fdecb2c923a89ab982b6a5d3e632cc3a1bc76503c5f966165575c3)
(br 178
(br 135
(pk 8 36 0x541967c3553137c76a49a72897d8dbf54d45ddd5f133741ca69aa7a6313e4afed25390dea077ed7c9a64070b6ee18cbf0d5752381d3ea2dae5338f74169cf692974ade0bf746cf2a8ee5a07ba9be4938ffb5db0e0d12934c6ddca63b71898c8a82c2a0e7a29826a92874073aa72f89e0a67f6d0ce038babe6c9e27dc7ec60c9e1b039d9c676cd7df4f7d49ce30e9243bb38d7f63b3d396f877f19f8227f546ba0f1257724ea48cd3e14d353c92c9277b47267f039a8da1782d8e3c8f038fd37d1e632c8cfb657383357bb7752264247e94494136ae82c03eefb1d8eae5277f90ee7061a6d2de7a7b55cd24368caa4d678493bff4a8f37411494d9c762f1c90f3)
(br 165
(pk 6 13 0x395d325346cf7c6757a47c1191ebd8169443baf6718a27df4dd2fc76015d108be5402354ddd280e9f0f2299394e49e5321fc6a251cd28b2acf75c7)
(pk 9 28 0x41fd86b9cd40726e7f37515de5913d88caec19c021527a52574ecd0089e9da7046dcf7a3526592a8ae80741275d279b0dcf89703aeaec64d5ce92b349e9f1b8f1af18daca02edc33f93b9fd45254aeba36f6ff6c487e6c733dba427bf709dea391a4c7213df46109d8be9e970691dc6d281f28e63c6c1499218a656dc721677d4cd88ff53ec0413ff1bdbe9489d2a13d293c82415276158f23cd99f1574ff0bf5d1956f01e3f3183a4f1161eca1610dd94cd29c33d46d01d18ac5a55d91cd55743cdb8da3dd43f2982d167cf934aea071b13099a71c9e9c76530751e2a13e3ba993a89c85053e723b278a8ac5547bc755d2e82757232bb17eda072d531cff02f9f7ba892c08777fb6e290e95403c0e94ba2a4fca297fc505f132bdba8be64a29c2fc9f14cb3e83bab47ea9016d3973717accd4026f7b86deee706f6331e1b08a4a71ea0da7058dedf4e5cd0476d22773dd10f34b29dc562a346f5d94c766f9abddb4e48439158a7f29d7dd9e878d29c6fa9a3c9f4427d3a0b2812eb750fd2bd)))
(br 186
(br 134
(pk 6 20 0x17f25524e63739c65e2d8f4aee367489d85e6a217f4cb8075cca3f6797f4b89badc98e974f25f99ec2c0d5cf0d92dc1e1b3295dd)
(br 121
(pk 7 18 0x69ff0c129e6f98d26259f1df4e45b8bf1d9e4a5b421dcb15288958d37dc3764f9970b72fd6e8c31a25e561392d3e5f4614f8c443f222e4e94bcece2f7b497a929fda613894f81e9797d3cff84e25922aef3ca5ed302b9a3cf)
(pk 9 23 0x694f768ed4465115d9be72530dc132a76789a1e1c83cf786265f6d3682f306741758e6c2077b7941272f899b187ed67356ba8bab9b4a542d4e8671b9a09901cb3b6acf0c767b722603d444db799b67f29edd6da68b2cd8b236558ce0cc732e26df1cf689aec658592d331b3d053e2f9b4fdd05fc34ebb1db6a1ed18336115135fd251be927ca6e94bc643f5982dc6a24e271e02fddd97aae37b5fd7060797da50f4ead5a7040a766315afed78f0a6e3ead705bbe5f4bccb3f441ebac1e903dd56e9c993a48fc3bb0b3f48330961c7b8cd9a532f527e3ca6f6634e20bd98d3ebf8cb2d9945baca9f1b4175890cc3298ededa1e32bfb2b9071d20b17e2b4b8eca71e9e1b5105a1eea8f2a1e7d80e6d3fb46507bac0ed2aec6c9e4e4f889c79ca5f4f8597b663732596ad9dae32fff65fc76ef2cb3da62b5d8c8ac44e3c792a3a8675a68c0e92c9e0a79fe3f1cdcf5a91d624d197cdf1b01f2a70a2f52ed71d823c67c0785994caa5ec0f32cf6181)))
(br 202
(br 120
(pk 7 27 0x30a7c5b263195fd772e9e27cd8a9b77374926cdec0449caf913c2c4f119665b9c4bf298b3278bf4d73717b62c580a179bee935697ef97424a7c1e6ae973b5ddfa4d356bb62d2eeb4eead749453ab93ed27bff)
(pk 9 30 0x53ca93189bab160b1b77baf46692cbdb148bbcd317547b680baac5898dbad3e6305eb8d1f496e2e82dc5d69f748da18e90a529a290bbafadc6d4595b202b94eb4fe45ec5ba50bd7f4bc50294874e2f6f2554b8bcd58550c824c8a0e7b8f649be69f1b4af71af35d75209e46f7c93a4ae643b09742957da694432bd6649acf8578e516353157495add04be1be6dea655c4602ba30629e8ddb786c9d0745d2fc529d7f3ac568790e3b82c5bd8e9f34ff964c79e02cea750a765de2a262d398e85e233620b4325da4796dc0b74ff9d77066f98c5dca8e65290147b9b3c8bd6354eff211ec28161eeb4947eb310ecaeddee2e89f30131b24029dd459ecd0f0a7371828ba4c79ea8f6a0deba2ec79b2ce37d613c78ba545de632ea02eb31e7838fb24d9b99569464c6ab87e02ebda0aa92ce3836ebe20b059f078a62cf982dfb140f319a77e8edcf161e4bf181ba5138d98c9a143f028ba545d879165c879742da5e23ae3c14a73e1e6ae6facc0b43ca22f59946d8b6d7b7c5e130a03f98ba0d05acd0c0bee05e8d1c8f21197cb296790d571d9b738e8cb25343c2b32daf77b68fc74f))
(br 218
(br 174
(pk 0 0 0x0)
(br 90
(pk 8 39 0x12ec2920b6c414d5255d9c98dc682eaba70c2465a51555cdf17e3b67bbea226599beb0cb3a355c88cb86c2c97c73bcecc332d31530dc5eb4b3cf158ef6df58e44856893e4e3ca4749b494166f8bf7ea71adc6c9ca8c793a5c557424cfb68abb7aec4c49e25d05a984e143f7bb3d765a3252da2b7e9e5d6d28a82c24849f2ec3c6fb3d0f5dbbe1b9f136949f745f0593e5375b4927be383aca86479c8867395765dd1269744c16219ab0926b3cba0bef8abe553cccf0aa7fac9a7966c0bbad23875574ba226ddd57189b1dcd390fa22d2707560c76e6efb7ed6e5394e35d134ba5c1f12ceaee2d90b0bbeec5)
(pk 9 34 0x9fcaf627405bba08d9754566366b7ee913390bf94877b1e7a93531e2718f32efa3cb79757ba8d77b09ef46eb323c9a890e988adc58d1995321834ccb9671ca82f63626f76158d01796b6c18b2139222f3a9ca63e5cb9d214f58dc5737b0e9d79e1d3d72b09e5edde198a2639493a65c864d470580ee6aedcf20be7d0f7b7194f10d95f209302cc9adcd86cab69bf29cacf730a29288e9c78b946cc6296a726f9340f6bbbc24168f66b4ae626290a05c93d9480b1d173c03d6424f9040ecf730593107f53daf84e0ae32e932c5dd0bee321d67039b0173291c65f51ab90ed2a8df6299dd0f34629cab413d1ed34615e58223c4f5e28a2d6b4d8b6b81f60c026fcb8e314079333d350483de166102f35652f9a3a285e364928e511ac7997d17742a4d50b255d)))
(pk 0 0 0x0))))))))
(br 73
(br 146
(br 133
(pk 8 26 0x1bf18b181baace797aed3a6b739a9df72070670fdbf74a0afb5b83356f03ce40883997aa757a43378afbf593b118c0cd7018fc07b38e5a746f35b27dc78bf8428d20a82119cb9ddf611dd7f755bfeb1efab9cd4199c9257f75ee9676680dd5d2490661fed00cfaf6edd59d19b6b08eeea87e52bf97ce499942ceae2cd0d508db43beab9d116eb09bebfa625272f6790fcbe03bb029040dbf5fc7748d9abb4e3aa08c7a0acdc5f2bfa8b09e4772748dba0b6d4f1bbd6889249eddc77066c92f9ec5)
(br 135
(pk 8 32 0x37ef46abe17da86ab9fde0c111ad9fbcb3322fe4b6bbe59b29c70c0ee973361185a07f116b5dbf7b835dfeab9f5388fc1d58f753aa76e087e72f0618b3465ab9d92da088dec4eafc88f4d54317b34df3d59c37f182434cfee34c66fa623219c0f73ab7846d4e49e1fbbec96d6b70454823263c4986adff3dd14ba846efb987e2dc52b6dae2c97c9eb8d6e822061b362b69c1270ce44693b62d742f37c4cdb29a464a611ba47627ef3d3194dfc249b0dfca5e234c6efc239132a02561fc8d7eaacd87cc54d772321f899ff0d7c2ee2fd9c79672f9548eefa99cd38b6234c685e531d87ed7c2417c818effca331a4aed3be77d7c69d716c10b7c58466db31927362e4f248b5b03bcfe6481a92fe693c9ac3f1a7c1bddefb)
(br 123
(pk 7 22 0xfd7152e25fadf4e4b43799c125f0b53ee81e3927533659d847ec2b2d98bcfff717c9ebb699db3c8e5c70c21d470ca5d68ae6e9058d989422a1cdbae466ef502413cd0e235ee27d317f0c3f2d13b9117acec4fd5bf490b4dbaa5f619906c9ebe52a2dfba81da812bef71e61ed0d93)
(pk 9 32 0x69496ded66790927453515897bf97f59baceb135e22f2f750bd3162c92079142cd73b13be7be6c3b13e4698bf7e32f5af8d7dc22f360393a4bf51283addc6cf101fa44cc6532908d77d50666a03baa45eddc0f77c1af67603fb81de52aad137596d57158766dbfe67b19cd39c53cf512fd57590435d7eab9a5c37d66face65df81d9a177f626e945ea325f8f138eaa7ea06391bba5c57ccaa6fbda333ae6b2567374db7e75c7e5749d67966f11bef108dbaefbd1c839d69e0309088d2f738e51b1aba89fb5ec565b2734f301e642fc23033abd2bf97f0c36c30187e72f647a2bdbbccafeefb7436b60c5e4d6656ef319b66329e2d35266c60995ceece6248b7d5cc06826dce9f8ceb4bc469064396da691b2456e2790901b0dec9c4ee36e9cf28ec4f9a73c32cfa48b8b13c6673f627e227031325fadb4d9e9dc6ac5aae8cdfa0cd15eee377c0e796487edd0196cca9df20d159cbd97d7f2784d161))))
(br 114
(br 135
(pk 9 29 0x6c1f4da7c58ec8f417a55883c134ce5ac90c4770f20ccfe136d916f984cffd26d4ae73344e458461f5ce8797ca611b4ae63b24a6b2db9a3c76c6cb0c861197cf60aec7a7c26dae42118edba4783b4a364a61f9d322c4e65adc110dafb0cc6e78cc0dc17bf2ff92a62c31b207ac5e0d7bb9da50396c766308cbe85e87b5dcfaa77b7e5b67a0822597cab2c4dd53187e614e3483b0da56f8260e0ff99aebfb4072ffb2093862e35ba2608bd83f2fed9f0a5410c7a441afb4a234c6e6118ca7defbe134fb98c817a4a793ab1e4fd4618315f366de66bf136ee95bcc90e1bf66ba94fd878364c1789e1123faac224ad487417491d2ef937ca561130cfb755929cef29487e7f7c5f77d6c77d396faf18eaaafecf75bc0f43dbf4fbfce58341d18ded39be2c8fc126c83f27528b24e9ecbfae73a4a5ac9ea47b5dbf275d13a789a9)
(pk 9 36 0x25d8ceff06b8f5017b09bfea9b033b1a4584ee694919a78e936d3764f4a476cc7922628f50dc66b40ff7d1db1321cc6efa0baa64b17a17dd86fe42de56668c44f2670338c5c694a12ea81e4a20f4f3a71a86dd43f1924a46bb70585bd8d76eab9e1e3b0d53a94c918a88b5df5d9a93c996c5683c6109e8310c67b0fc93a45be4aeab9c4bf496b5cda713608c97a9e1b131e0d968485bdeaedd50c69f24311db9e1f1419e36b9be077c835ce0c4da8a3cf7d9ec465f3584c41d0589d44a888d956f03c76ad938e67f36076694a179ac83d4be11f320bd9374a279f3da7dcdd7699a7533ee1dc36633937244fc61e2fca4895be077b1db7405fdf415d8269c338499c0ef91b29189afb43b9076cf9044620cfb59765dcf94af82349ded11fb1eef35669cb445c5ba4769b776fc3548715977edb4f4f233ee27f6e9483cd74074125db67dae5f16f8cdfbdd25755c68ad198624d2fa3ddf1bf6754e7526a7e89d7a4ea648f5293fa5c3))
(br 162
(br 126
(pk 7 26 0x3460a8232054e7b2a65e606958ba48bce58bfae8eef66951ab3ff399d815acf6598ae3f5dd58e63197fc05ff5b348ad4585bacbc9d91d9cbda94ff1f8f297bfe2897bdb495affaa2c46bb2ea69d33fcf2237bc2747ff8aca5456bb993545bdb24b2919e449b4641554120ac768cd6f6d33dbc9a74698cd24d455165953)
(pk 9 31 0x13ee42b9b4ddf1dd679f4b817620e8eed343ddf7bca2b033ed1d8773365fe459c7bdb6a1fbf36b629fbb36bdfbc245b7909a530ada85ef737dd22740fc33d8584c87ec5391f2321e18bdb0ddf25c9e49ecd50f2732719359a6b6503bfc0f0c31f92972f850977db44cf2f9363fdfa4c4db309b67ec2365e5910f2e51bde122db68cba5df863b2a618ad138c614fcbf48988d136cc8e15162b21379517bc50152e4f662b6d2281ec5935b4c61fa0b0f5c1d22acce79b4a4bb6cf8268b2e321f81e12730f2228e494d591a23b0d469ab5325c771760a898ca2245d4e4fbe5cb2cec97b8c94c14985d974bc12a88ee07a39e746455994ca8df3cb4d4bcd581e4711ad18e44e38b26fb9acc4e0aa23bacc8d45ca05094bd45a5c8bc8f27d70743f553bc77e1a488d136cddf35663d1130aa725e1e5d176285a7ba8d5dedfa62f667238b7ace5f2e88bfe4ff5b698639b97c918e9c144d86aa13b0cbe126d674163c78c797bb31e4605326bbbc6577b40ba57b8974e2ded72ebfc15765f2d89c3c5d3bee7d806eb9ddee0aea822d6e322c43be8cc7c2c351a3cffafee7f495d902bfdc9d955b30261e359723c535fa90fa2a5))
(br 178
(br 135
(pk 9 31 0x1cefe4972078ec72a6cd4138c1cc64f17f18a686f7e322df53dc3d0bc59f35f135d4d4f4c682df073ec6aecf107fab3f639e7f17ece32f7155a4b4f70f3d35328676fc9ea45f390672fa364d4b94dba16b9272cb296d84a98d8ce7532dface7a0743dc61c19ab4a4fc9388224e5f3516b92981c19d85bf27cf83b292127b7d6b70744f5320f3271770b5c83c4fe327c1c9f4d7f922c5ff5c422fc0f72395271f51ea98e4fd39525a7aeb048241733e77a33ff058b91067d481e071b4de27b292b1e1b5fc76079b76b89d29d2ca933f75663197773f6ef38f1b4a189ea1e494f9cf346be54f1cb9bbc9a6a3618b0c13983892a632dfed1d59a2adfafed742f219be320727ca34cfa0884e49e52636dedf9b4664c4e47afacec93fe7c0eda72261b03abe5482a6417ca7cf4e2f92bbe379403f29cb7727e62f83a537f97fd71b1cb8cf5a3ca3297f62789ebe6ac0f649ad3fba71b5cf69aae5ba2f9b7c93b6e15d)
(br 165
(pk 7 23 0xbac903f4e6dae5f0cfb0c97777c7b521289cdedd13fb1d8344f67722e9b279abbc394f8e8a2786f5d2d350d50fc9d4950542a18b92fb2fbea9950fa227070646d938ecd27512ec783936556c4f044543f24658e52a3c663b3dbaf92e98fde8f66bbecae3d290f245fb7a1b02dcb75fa5334b7e6d9109ed4b340e5d2ff3)
(br 175
(pk 8 19 0x21e9a528a717ee509a7398ddcb76a28f415322d3fd472f7df89c87c7be4562bb212edbe36221917ecb388a4c5939530f6fcd5a4ae643dbe43ae86be520f567884772ec8b43c6b9f6ff68e7ba0b4513e3d925d71361effaa4d23794cebb46cdbba291b72732137e67f398dba91a7fcdb04691bd39af14e6a35c8e6ba9a216d9376c3bb6cf9adb13549633138baa4e4d6da65a5)
(pk 9 32 0x7b2ced1bfcfd0eec40bd45b0965252a0cc0eba2da1e35544e38e4be68bb762ec125f8cc90995719c71cbe153b3638c03ae89cd95419743887acfb1526486f3399c3f4c936ba4a82bb6eecdd287ed9cb55fe72d45ecdf5d9f0588eed36151643965741a4f1d8d96d2566a0a8a7dc6c7ca71134426d05ce9fea88f0ced8fb9ec439b1bd8ef7412df30e7625da5d349e2f90f8b4ae36b9779a82419f3963692b08ced1c5a7a8a49e05f1042e4a4530f133a798e5dce21bc8734169cebba10c2f0994958816be6794c53a87721133a9ff3258ef61a71d284fedac18acedf46f639af9a7c511bff723f527e236f733dd3c5514fd13718b3cf74167599fcf589e0f461a152114958892b5ff1b1527722bacb8d883caa85e6c5539652d1bdc3bffbc18ca281b2eb54516a6aed2e50340cffe274fa29b5481e8236cfc3f6229c93dc6bdae59f325157f7a2478ab69923c55ee39f06074569789b4daead))))
(br 186
(br 134
(pk 8 26 0x3a54abf98e529b6d191e859be82f3cc71f866b7d3dc98c41b1f28abc7b1e88e74e0b5d9d6237df25e52815c394f0bc4f13d4ae34b4646c98c3f71079257397c9737ae2d3c84a4652b5ccaf4b6da0ba533d1e03d31495382951ce2607c7a4a47e397c6c165b80fdd0b525159e59edae7c7393d05652fa927badea3d232faed12b7d17e390ab390e2a07158ac5fe0553058486f1cc653cc364e2af967bbea277dd66373c727431a93d396e94ae74b96c739ee60781c07b9a8b1d38dfb)
(br 126
(pk 8 24 0x8f6bb6e6f93a22e346bf12797e2759aca0e98f3e3b151af5193afecd73d2949edf94d1e4e13cccac6929cfe6ddc96829429bebb53396bb8c82ffb0ae363badd4df066adebb38bacabb956f6fb1ed6e765fce90e93ae65fd8c528a515191831da624c53f16b74f3af5c73419cde414d8f12cb9c7141b51e569ecda773f9746294e24ebf94ad767bacf7623ba623ae5e65fcd8bd725ff9fcbfb4a4a63ff39cd414544e8b325669c97d6b7733189b283a47eb968ed3e3f)
(br 118
(br 82
(pk 4 12 0x4e8efebb6681e072789faea26bf1298d9)
(br 234
(pk 8 33 0x1389755d26dedc4e5fa0f6d1916de52ebb39f582911a8ce59ab642da7730283f74b3167bc6417b64b37792fcf849764fc9cd0f057a2ecf6d7e3df58e72df97e6bbac1576e203f745bd04997626a603fa986dacd051937d1920f0c5df7cb4af6c6fecb46ed94bd46e54176f415c60cbeafe9716f2b65a4734455e5dd97597c4ce0f1eeebdb3ae492e53f9d6b62dfcfe35f6211faf9499c5bc25d60bcd7f29bdb5151ae72dc533c8b7bac34f65eff80f091b27aa340ae1d20bd670df55df4f43cf4d23907b689c28879b5f02a256bf136fb1d3317f81f0577530dfe60c136d0561bc1b1ca683b166bb2e73487ec26c8268ecb06622bfbb79ce65e6a6ef4c4df5161ba4c372f6dc5e2dc619b445edb9dab0f54dce97bb7b7d7b74697d32cbc2f)
(pk 8 25 0x276ba178b76faff65bf85bbf9ac3c0ae7bf0fc0a64d277c6d7c3d4f2f82bfc116fa4665f814487f1e3d02b55339939a586ec2ef62f5ed81482f4db9cdf1969b27ac4e7f9b1d54ef95999af497263dff3c8160e8c36ff42f9897c0ae4dd32c329bafa4d18d966efac4d26cd1dd97f9b7e32cf3ca1fb417f468fca878e7fdcfa50b6ea97c656787be505b4d197dfe8f03ce5b4f4d2530ad2aef880f0dd993dcd1ebb39a989b6e3a89eb17f8c19d7d50509cb99a6c8cf50297fdd02ed7b65363a8fb)))
(br 102
(pk 9 31 0x2d319ea0b0c263dd60bb938626b2f94d5963b6cb44a6337eb3cf85f9f831e15a577c87ebf48369df2b329a08cbb72fbbe3b6bf19c7ba0b32816b476dd38cd81ce3929250a3202f494c3a2976975a7fa80f7671bafb06d39ea0a1e4f48dab4d9297158d90fdaf19a25029d82cb6f6636ebbeeb3286f741492b18bf39c6e08edefa91e6576d2f541b7b05badc6ef8d91dd85d6275669b76ee9287e3650fd96324f5fda53d8532d9b5cbfb48f75968488cfa70d44c34e0b17f74a855d512b6aec5bd3e5f13e50eb15a894c6bfbbe3cf20fdb7daa33acc02ba7c2cebfe77c9c4ed45bca6895b4c6bb514fe1897f569bfcbfd78e7528eebfcf22dd96eb3a9b6b8aa5e97279e97c164c16d238f758ab777f97e7adab3898d8c945ae2a766582b822894c64783c53d960519306c328a626303b776689b5cbed2a1e9fdd35d8616056ed99a3bfb9)
(pk 9 25 0xe63ddf274f98d00ef4e193aecc3a2ef8986f1db44fccb3444bf2986f6586f8d12e9dde0a26a25a36b3119c5bcd627a2acd6189d45944b9d19440b3eef8c9d838de66f0c2a363de682eb71b1e631da7d0fd723c5f8ef3c3f06f0cb3e3996cc4dd65a43de98fdf0bfb5766363f3324e51e9cda3987cf859c6ea4ce6b2f9bfe6ef9cde9b75c72d8744e6e424c3092748ddeb39aba8ca8951cffbacebd22638c9d3938cd77507bbe737a5b55ce182c7617f0ca9ae07a730ffcc30567bbc0e43152f893ac3c277a44cd8a661c1191ddd9d5b57f06632bb2f9eacd44540ee92fee44c2fd9859ecece37b879afa529a9e6afbe4877b1b4b9ebdaadf44e8ec161b7189f7d5964e59dfc0e5ff5c732534f3ca7ac32d364e6fbf42594e4a608b4ac961754be328cc14e65f1ddd56496b7e12322a0befa8a1e9e02fb9fdd)))))
(br 175
(pk 0 0 0x0)
(br 202
(br 74
(pk 8 26 0x36e3a8ab2a0bda4a15d757514f9ed76e6c7521354584d59a5af573da95c53e9c3b9af5727c30694e8f3df13e53447b52752a357b060d2ebd663b97578a710b0de7977b9cd62b325495743f4c5f5a835862975dee9f7179442db574d78f13156aefbad8b63aed84f23238f59358b358a0b73272ae79056d355d22a78d46bb116de46dea42b64b69dc879fb76822ac7755d68814850c3c82b0c12886ae9f05bbd251dcd8f5b2a8d717b09ab62f461bed7ab938ee4d39606f5964439e62d5716c57fa4d68c8e4310ef23c8513974237314c114a63416c7656a1dcebd88a5f72710e79c70c6a34851dd239f1fa17bc297dd2573293c8179154ef5ff)
(br 90
(pk 8 27 0x4b8cb256722f4fa4a0786c29c46f90cdb9a2a0a7c37f5da3598747937d488616ba1b743ca6c4dfeb14fe0df79398d059a07a8a7d8e53c5e06d8ebbb36f938b7885d79e38bdbe8e037ec5929f973ba0b7e87b8bdfa326a64d9b4a8f7bb9d9e4323c2a6852ba2da95b5be84d773e2ac72687f5713edfd6e32e35d6ba1e0793453c4270aa516cb984dcfacc637f29c64fbe8a543c849f0b1be5405f5e3a28b3f722f6d649b65c8e4d3b85d75846cf3213f10ae626bb72ced8caef36eb6ba0a7dd534fdcdf7e89e3d9e52714f856d1338da5d3e4e6d2ae64febae92303a646c91a6bf62eee356da2de2b75bf487d19658b35737bf78eeb8351a0e8a7f38be8b55dc0f7c8e7e59cdee776c53e9a1342d1d7f49557c3)
(pk 9 22 0x14ea4b4675a7c15387e0157c3fe2a2260559f99be073da7346c668c32e68f7b497fcd3fa398c3a6ee2957c27d692eb8a67f2879e6077f8c88ceb0b3889b678675d7d7b6ab3cc61fba8eda4a144972fe86d653e074ab1c52babc9ae776ee23e1986eac729d6bba6249495ae59df417d2196ee43be4b2d881d528bded9ab6c48702cac4b2d73b93f8461b372c5f3965985e78e5f59d2cf7b21a7c9dc5cca6ae47b245b2d6efd08dcc64a565074a64a6534ff41352076fc1636d5de4e2fb6299c5beb0be6f3c1bcf43def08167ffc0a0c96ef6f29f294b2abb093fc5e8e71e1854b3c3c8f45741e9f21a8baa2b1cc61f80fca16e77a2fd1afe713221f5843455d5fd458b769917bafdb28b46e58f2d210a3dcca2bb5708776da49415fdd464b272c14c61fb1f3cd703dc54a02b1c77e2f69a7b67135fdb9b7e8205795db68bb23ab923bf814845dd36787e55cc8148f9f6d756394a3bf5a93b)))
(br 218
(br 174
(pk 0 0 0x0)
(br 82
(pk 9 28 0x1a98b5dcf348f29a1bf088bfd6262d4ea4626b589b469af9445e25d915d18d9178df0a970931b1d198dbdc4e301d34eaf6a40f37d075c5ddf43abc8ba14d6c969a96fa97ca1375ca4c63312875cbec6dcc9fb46a0a6fbb232eb4bb3da43f01188b9063e31145392ef49ae7b64fcf2944464d2a52c689d2786dea52eba53e8bba4c5ae445c54a72630fce394ad962c6b14cbbaa63bef6d7290a2947e569a2817ac86ae0599e6d59ef299e49ae7f51ac5a5cd7756253dd5ceaee9b11e75e7cc94fa5cecf7b3f08b07941611750d7fd6c592ba13446eb54bb4a18d1e5318ee5f3963b5ba5dba4f1e42cea6cebecf6544fe647babd992ed3ee6ba05975bae38a057590a8a38f78f3b3d50bdbaf62ae60a75e338f49747be2d332b95833aa9bac9ee61f9a6d1aea90a6a4481635fb3d854790821cac7085e5996e82c5f5d27b8e2914fd8f32e39cbddec8f5d32cfb3e8ad)
(br 120
(pk 6 20 0x718282d240b04c6eb694733e63ed14a6449536e85f4bcfdd817df1cb1ddbdf259cb8b7b75b4ba54db2500bcda097dd6bb6de65db75cc55d2b40bae47d1)
(br 197
(pk 8 22 0x19ed19b451754aa275f4d5ceb6797564f767a998fb49731a2332ed5db46dd4ad1b16d58f26d1773e5cd58abdc8ce29505d6df0bbcc9f7447356da87374a518d078abf5a5d04e64c99cd6cd21cbea29f2ea3dc8975d0ded7bb1da34fd989d3e35655cc9bfa068ca8b6ea29a5abb6a15c871e5e7cb8a9b7891d689c2d8bd6d74115b6b24baa459d6b246c8eda97ca1914b9e67cb89)
(br 219
(pk 8 22 0x3cdf529e6ae8a633ad2488b3f1d46b98c988886d59ea292ac95735a8b096593a31454aedecf438e357c58c7277905d99231273351a9dbb7db702cf9ac44cc62d99727ca6a2b4514fba1574967ab65662d903d3e15db88a7d67a317e24859752ee7f6eb90178ee7b432c717cbadd2944e330bad42bdcd6eb730ced0b71eeced98e43d23359b0cfba7d145f9cf69cc285fae9177777)
(pk 9 27 0xe6ca4961eda2d97c4eefca636eb6852aee7d6d28aed842976fb910d69cd1e4d43dcff044de23993a95486c2c88b89be54979f1be5f7ba09c96b7416e6e25f892e6078be9082dc5bbbb86377d17c4963d845505be43e89a35247cfb982d75144954a122af258f4c5cc3c85eb395db4c8795bddb45f10934ba6c0911785296ff1953fad02f124ba5018aeb7ca8df9f05a291e97679ab37d634cf2b1038df45e158a494d45dbce3124ba940a2bba45ab91e9a45d29d7cc3652aec54b58b21bb7953fcb8bf26acde582dba5d7215da47a1f3f110ab623606d24c6e79b7d69b8c4987893ee0a1b5d20ed04ee9067cdd2ff775aa67a5c16cf5f4d5cfe124e47749c8dbbd92d351a2fa862fa4d59025ddc19ff0b355db33442637323d4a75c579664a73252f842125f089084a2d6617dbc3ce5450908ab64d893a2fa7c76c425283c8f6f8889693b0a7d6a8a5abb98495aa8f75b0eefbe827d61faed145aaddf29be4e0897e64d1c7))))))
(pk 0 0 0x0)))))))))
(br 59
(br 114
(br 133
(pk 8 34 0x37eeb6934bec4c6ce94e6b6ee1f93ceb6182b4b1e73c100914f512b74b4c601c336da11bd8ec4fef89faca62687907a9d60e0a417b1f9d687e97aa5d39c15a69774baa75934e3b61187e268668a69ee84e31ddc269b1aa2d56ba789f338310664f6edbbdd56d9bc0b92a9fdee13c6713c660702f7ca9fc9aebbb668eb18ed3772713f66d26c13a70c33d76ef4abe3db0d2e791bd3a5f0deeaa70ed765d9b18fd9bf8a7644d5403921765d06f71382f5479533d89aec9e3f6b0c6057613ae8d9335d3deecd2d61c781bd39b47b3592bb23c1fac37cebe2abbdb2d6eae9e43f27baa16812794cbadfa73a70e0e1325eddf43c4c765f7bd1)
(br 139
(pk 8 23 0x2b2192359e4b04a00bd75137169b8dba07123ff6eb0b4a0964592d691ed4f6f23cba8923cdbbe0d513344f0c708b4846af2ea016fddf11a74eee633c81ed6e37c37e14d719b0316af45acd67bf5df068ac05ee88984d04cd16f3be04effb63009b0c65bbcb742699c9e52c94631bcefbb26a9882f14b45596f661188f4a50121129cd77571bd9174a8f069e5dfe700cbb9cf21882515bd964db828f08d7aedca402e94947baf9e67c8c4f9201da47b508c03a55d06f77a734e84a2ed92dce73bca253bfdb86f0d1b544e6cefe3380ed44e1980e3d18c7b685)
(br 97
(pk 7 28 0x37d87d597699be1fba5bf77d76f9456c405e9fad0bcd65f39c79d54f3bdcf8dbb9d79a75e941893935c424d61aaddc4eb0fd8a57434bcfd52f848d975b5860409358146676f76749b7a0edbd1ea720d1e6adf8a5cd7b7780449d2d70c424d533aeceb86292672b3c898d9bbcc1d815d3989a7986be6b3f78e4a00cc4a53a80c94469ac6f137b1d97d9a4f0af9d161)
(pk 9 34 0x9dd536f76d6a66ad3c8330c95848d78dd6a2bb37c8a4e6d275aa234d7279b0b6f364a5bebaaacb6f9cf75dbaf846277584a986a4c9d8c9ad91b55128eca5db862dbd21f876f96b81f891506c30ec9c31066ba1bef84e4d5f81c3f1236674e33c6edc6abaa2f7052975c783aa9e3c19be5df068d4b6f18cd538c18edbaa5ac37caf84f0b5f9b00bc66fdc37efc9a1b71968330be14def97e8ac999e0e77faca54515b724779af245f8edbb747baacd08c7618bb227cf6ee52d3a1f8c81c364c08268f36e908ddb9bedd1d94ddf7b55d50443f7a3add2550fdde64854b9e41d66be587b4f4c66f9a939b6edba5d77d1fa504c60cf21ef7e0ae77c1c306be27321da907faee18fbe32524e8569d0b2176aedbf0cf163920ac61aa0e8beef8fddba4a5308c76ddcf2cd138b4cbd37dbae326aef4a058f0f74a560c95f308d61495ed935315d175b5066486f0a242b3d20ddba1781c315da3d44170fd877d8c4ebb2532681daee96e9774a34ab4f419b0a46646ca3c4c4b360088d26ba74adadd6c5ae7aef1335a3d231b61977b94a295a9c6f24f75e9818cbb636ae18ef82f1355faefaa9c330bc4cdb19cef95b981c113cb775175a282b6f5))))
(br 146
(br 133
(pk 8 25 0xd6b52e7ad88188a700ffb772da5efe790ec1dd50231e5302269796c2989e5bb94dbf5fc9f5c69d08f586f38f7fa802047af1260db02b52eeaeb3d1b824780f0469bd92c674bc0bb5ae0cdd6a40ebbe2be369ce072b5d76eb2f88c65e73774136532f9e5d7d20dad052fa78cd0389853d02b5846e96ee82da52795fda8bfb2f5925bbbdba4f23aa6d39a81d6706d3812ed4ccbd628e2b505cebf97c9e669b27dd14bac047e00ad352fd1)
(br 135
(pk 7 22 0x23d8659a7b69c9b7c8bebf8c9cf3137f86fa4a673118ec6b9b7a6def29150993f5ef83af913a395a591ad8c6d2e394e1bff190c99abef92703a5c6ce4f2ffca298f14932cf86ea1a58c9772f43be7ec298f36205cc7e733d0464cbe2fe8f19f2cf26b0fdb11336dddd207296a1b34bbc5fdae2f964967ec9cf655d53d61dd)
(pk 9 28 0x57046c5bc2320ee8edb5ee6a69fc34022de6d05d2d8a713209770d96cb5b14c55961a3b7b9af5436107753f57d8764e6c84689d6f3482ca65bb86ce3041dddf5433676ee4e52d6edf8764dee3c5db5c9faa65e9c30d46e3ca419aeccae4dfe1846e977dba113c8d20e3ab94650628f20e906c332bd066988e53b3592dd03834bb03834accbed15ef447508d25bbeb32fa8e532bcad96826968f1b0fda9eeeb1b321b4e3aab3bf4e56d3cea013714363519eaeb27970ef79caf6b3a3c361bb3a70696cd8bb727bb127dc4fd4edcea24221556c5bc8e72cd5ec1aab845d12b2fe696c545df75ba8093bde18642581d68d5af28d66c478a2387ec5bf594aa1296cefc3dbcc6b374237a9b457b8eddb83317703a3dbb93c3665cc833d9928bdf4789dac3f1b2ddc9e359920dbae6be7917ca5c5d768f69d14ac59fde19ee89509ded76fd132de60adc53c263dde527b2daecd44dd3d434e496dc57641b7e6a18898c8466b03bf5edde5f15ee987eea2738bc6457b0135e1)))
(br 162
(br 126
(pk 7 23 0x11b921160a9f73ff68cb6692c86fae9a48dfd2ec833e72d0f756ac73fcdb47bd965954a01653b258b6e6a2e375295050f47eb9958c2b13b50ad74e5a697bc90f4f98c154c023f4e66097d0f2ea8b06a46c20a023b7c96c96c917565eca536cf224d7013d9afcf466329a3cec8fc72dc92d542cfd961516ade11baaa26901fd59c5)
(br 112
(pk 6 16 0x72ae6e321e4c9e2a9a4b2c806cbc3dfee3e963a70769bece34fb9674bb39404f2faaa269)
(br 86
(pk 8 30 0x1a5020cc52a700b569a713e9464a708b9736c0ae964338b09a382dc0d9f646940b96a23b0083984a501ddf4ea269ca274f0d545db8dbc76dab31325c3c0127d18555308dcf8c2060806ec27eaf50deb351c706fa70aff63babc97f12e9f02ade11aecf22c424177d3375caa69565a883aebbb8655f17d7fef833695747608a8955d40ec72a6313d947e7f94ae4d7276d1b7c751154f98dd70ccd009b66732f6f44a59c11624bb92abfd44110fcc62fc76c7751770e2253)
(pk 9 31 0xaa726ac4d04729de59be29c78a69a77a3d074ae313950ad136cfa1e20e684b9577b4acd6f825059a040ee35f2ffed50bffee4a65ff5b8be61a739f6413b17ddfca273688d2dace6a728f43c1d66afb98bf0483c7b10d4057ce7b5c64f5d960dab391e5963ec0ec1176e6be1b8f0ae940e879389e0b8f338cbef34179050f1b02f2cd64d79773f836be149e3fe3def339043a53261fe05ae6a7903c9f9a5f17c9cf93e059415924dd1b5cd3a4c03760debb02266c4196dac979190f12e3009513a089a7fd854979fc30749f5309addbfd1bdd9259b63641b0c27fc2585470abce1164b332a3c9febbd458ec7facce7f46c8d1b76ac55ec2af27fe19ec4c9575d58e1b151a59ef3cafb342ce68dbe7fbf8d7fc55157bcd596733a5e5162c9be2ee8ce437ff7fdd93b2cd550cf6604a97accb2ca6c65c98d4d1f7a5e8e17c097637ccdf9b4d8516f3fdfa126dadbdfc872be59c781c0a058edf994991d76f6c308822cfdb3057cbbf09d5ea38bdab092da62de45e97a8d64b0cf2a2cd58ec9e5992987454a1b59d044de5b5d869f631ab2a9b2db7393b3fe794fbdaed9476079394c7e309c5f2534e53bfecd5443f31bab1d3e23))))
(br 178
(br 135
(pk 9 34 0x2bbbec3103c6d676fc4cd63b0e0da5356b924051e7b6fdaeb38bb8b7df132fea4540e5f193d9ad634e58bb862496fc961c1bbdafb4dd87b4a6a42296eafe02c62f875fe293909c0bb7b776951e189ab7e97139b3d6321e921b2effec63373103bae2cfd9535f696c5ba5c92d76fd921c1a1e929a8de4303dc6d28abbf6591cec646b7b26f721e0e18fd89f51efa8ceef1098d97f3924adb46d76fdd5194786f6aef0175e677c65ded71bbd5389a98e339044be2af93d37d85a3369e11feddf29938df16fcd40eea026fbab3e131363c525f9f13f1e9e019286f68be54e7069f03b8a6227ece46b6ddd27d4c1daff35d3be2d525d03c9cf66c077229dfb7d0b604ec7c83c94641bfdaf9ec3a23953501c2ef3f1e47fb94c8fea137bdd1d41e5d24ae57f219a5d5011df3111da36c937d3e7adfb089a7e5)
(br 165
(pk 7 25 0x9c0dfdf41dd29eab7703f56fc7b7a0d0c4836fe88b61116efe8f3a99612f9de9769d6494dc686ab98a5cf2e38311cf3216c6ce0d7ea336fc6f7540d02dd2d13e4925ae1c199265d47be26cb6717ffb654dd4f0b602c91b2aba63f198fa505b07da15d9e3d97648d8057455a53dee8a29c77d49f0f)
(br 175
(pk 7 21 0xbcb4dd6a27d404115fd66633c94766521eb4dd8226bf8edb46482835df107064229658f1acf805ac1383c87c4a66ba50de6b14c6777d1ec90efd8620cd04d6bf89809b374d53c8f21e0531454fb7e32dd5d8dae9946f39648cbbe267e81f7)
(br 180
(pk 8 29 0xa5eea57647354781ce46a4208e8c0f18e4256e18b3c199adc6d281cc98f0f329edc48498a609959e3f3aa7caaab8357f3aed25a087e878ab3d4c10a936f1d72b19c31066e3358a80afe85ed96821fb3cd8cdca2973cc47bdf11b787e65211db3c3a257729cac62a82747aee99eb8307628a2ea03e7d2eab843edcf298cd585955f29277515b7149a301da72b3ce7ba8a55e7ffc1572261336bfa1e75e34f97fc710f9883fff55d48e5a1e55f1cd64a23d11ec55c747b4ad263fc80aec363f1c93a0fcbf005cf3b746bcc8449409bb90bb65450515d5cceaa44d7795386bcce69c55153c15411b19739bcd66a6d8524b67e8dbb7f33e4a6781376ae7b8db4d0fff5d)
(pk 8 29 0x2c5bf59c84a9be0738b197d1e7bd2a286f5d9e826ae300cf86dae4ce265763910c3c0745dd0d7abd487904da78dd279bc96b367be5fa5f757be61b702079a326e3033b2815c4f361be8b13e05c6b545f5f4e59079bd9b77436fd8a33d2fba368a27eb950b7356e327d0d159eb236e8ce79fcdd92ae9b4b06e66f9c4ab46eada5565971087413028792fcadd457b26a4bfe10f859697b7cbbf66a379ad1ee31bfeee620d84aa906f2a37e1e45189178cd3abeb9bbed29acd52506753)))))
(br 186
(br 134
(pk 8 21 0xda6a5bd25335ca5290fe731eec275c9d7ae272a05395b06f5b363bf29caee3cf7ba0a56a5a794edd0798ec67b1b6ee3065ac75dbac97275ba2a6347e785fa5e4e92b9c107ce5fb196cd59e5dc787ea43671ae453ca525a976e98fc4cf022a64f90056cde5a6bb577864ad44a7984bc7c3dcc6c37d6d7195d98c13855b6ee0cd76b381da62b77d0f2d31937129156d4f)
(br 94
(pk 8 26 0x752d61bbf45d57b4135862eb4e011cd03b7fef6833133aa79359930cb4d6cb7616d39ac28bb6df4a61e116ccff65407b0ddeeb7ca88ad2e63196d413d956796af8642cee7aa70c4d6bb719e4be827bd2b3e4a2d75519f1b5ec9d9e0f3bee5043c9c6a7ea4e88387fe9899e54c33e4bf499499b3d9eca8b73cc66ad774ace270bf0aa50d54bc643e089cc85fb5c646c999e7641eb65bf8e576054f9b13511b7b3d252d154f1c86ce40e2de32895dbb68677796767033f7c4fcfe6d9713c117fd86f27f9362d72703c0e01fdafe7967ea32f5259d7dd13dbfda4cf090592f3)
(br 174
(pk 8 26 0x3b781412ec72b0c589e4f437bbded8b161afacc2b3df9ec9b6352daaef2f30c07aff1798cd3333f64ec867779e96f30d940f691d65303acf944e8d81e17ebe5b318a53625b8b7a5fc472d346851bb1732f9a5af87cfe0b741bdb349978d5f4ebc2618c69b6f938bd16f3481e97c947cbd2d86ca5a97d84d20a512d4338b654ab83f4665754f5867c5f16cbe379a55718d77ec584fd2b430f394cbc4b64c70ca584532521a7cc65f0fcbe9b2139c8aaedec6dbeb6589d3182f6fcf)
(br 204
(br 86
(pk 7 17 0x2fce70253618c7ca592d17f0cedbe0a714f659c49d05febb0dc698cb5c814ed0f4e025abb75a5e63e189f8cc30a2fcf98654d5efa074a64a3acb8b72f8aa4a1d81391aa5d92cf2b6569c433f95856d59bee362227392fa4a5a2a9e14a2a43d3d3a7ccbd4d200a94ec032513dc9b)
(br 180
(pk 7 16 0x389672504d629725d3c6b5f4e4ecf1a714bb297d23d3c55cc24972c812fc4f3acf97d1351093b1a49c19c449cb43cb2d44fa78b756c94584a2d56d354793ea24f521bc4898f127c9469c37acf)
(pk 9 26 0x13c52f13889e6ce752a89a4d539e49c831836fa97b3cbedfbbea2bb4fe630f8f64276a262ae661d138ed31a7d8ef65f9c54cd893c9783dd5613093a0bf970201752719fd44c36a516d23ca9e525ecf17d6d48f2c9679498e4a7130f6906ccc76aea52cf31993ab0c0f4793ca55fcf652c3da5017a3bce33e4f2e526c56c91e79e8b76482997e5ec8f419d9f7f09a3d4c4bd9fb5d51e4e5b3d4fb1ca79fcc969eb09d3d573b67894d86c27a9f7b1575479c64a756321e7adf8cb6b344dd53ef62a92a90db3d257302295a428e3d4a5135109dfcf4d4e31e1b2fa7d9e046ae71af57b15678da5c2852854f3adb41798164a767501318ac834bb5d05449e615b3d0cb1dbe1bf3ca66c58e077aa8bdb4aeca08ed1e530519e3124bb2b659c7aceb5325d950f1b4c566261420d8b4c5d632ecf1295e8bee68a4be94d381e09cc72e2fddf51888ec8896c8981e2a44585472b353c25daf103dc69ccec129484eb192f9e65da71ebd71114f6ac362ddb4f5921aa6fa5d058ef62de6327e1b9)))
(pk 8 28 0x5fce78e41e3329314a3f4c452b9d161494b4e46ae6cd494b52f75aaec35fd0bcbf1678784ec137c87a790f14a3552fca3953139316d2f15e9487babc99769b7ac75127a41da1f81e2679759b7853d2a8aedd49f0c8f2a0d89a946bda126deb368136c4a3be638c7baa89e5861fcfeb86bc7a7899c809d5ea5a695fcbec7630a5e21aa9f4c4db94df6198d25df4c30e83ac5a87e265a9ddba7c4e8a9cb0d0bc9e3292b0afe536dd2f6d75bab5dd043f394b89d34a028207ca1b9f34b866f8d78d27d3c032515d73183a3be9168a8c98d2539f6cf0df8280a94b3c3db7399331a7c63c735d3e5f7935eedec6dc9ee452eb70749f73f585f6ddb592d31e54a87b7d3d054fb1c9dec07296a9)))))
(br 175
(pk 0 0 0x0)
(br 202
(br 134
(pk 6 23 0x1ececc60cc0e8f197f91d2e6aef1b679ed9ea517d3cf654cfe629ddc2a889ee6dddd2021fb1deca5c5389e298e52d77bb35decf19152fa0aff5d9394a5317de627b7d6d5eb)
(br 172
(pk 7 20 0x34ffb9bb24336ef2c9db5a668eaeeac5a72949282da53194ab4aba9f1b78a14f63864301e9f695a469e6eaf273ea89af6ca6b34f60dd5f2ef00cf8cace29d1629e18a6db9cf680f63134bfa30a2afa39717564f6c529adf628238fac7cb36edf5ee594d3cb5d1b7434f32d1)
(br 74
(pk 8 21 0x36ed279259926aca8a294e34f59d7ee98d5ccb250ecb07255d1c4eaa7ab98fd6ca5d4ffac4a829b7069e5de9f69b1cb07ce92957da45ef7c21e6aebf9d7d5c585d1d6b784b2d7268a50a2964aca43ab9b79d2c731b2e189e82054eefbacc6c36577a4ba301b7aee8c36feb16f34d5f3c31fbb08a9d9879b10a75929d5495d6b62db96f62de18a4aca348bcd231a2de637487e49717e7ff863ab9cd3d1)
(br 120
(pk 6 28 0xaabbafedf158a7f36b56df81cefe62abb77dc40f4f13a2940b1decf2cd6cdd2ca6d692aeeb34a735cb720b2b1c05ecb2929397eeaff)
(br 66
(pk 8 25 0x18cdaaf8e597b69452f314bee2d9532cfbab68cb1f0f1527295c6e62b59f64ecb53d62b25aa0115295c66adf0deedcc9cb0c96fd9a3da7136ba31dd51e9f52a2c862db4a9f77917938b66d74ebce691914b8e49fed352887b4cab3d675809fb3e87b1c237b14af2195237ceb3687846c7492cd64c79e0d5d51e98a94577ff495ae3f1751e75a950f319d3953c0ebfcef3ff3df2daea1902610e9cff66a52ccb7e58461b6d2d9d9cfe4f614314aa42effaae4313a9ca1745d262aeab3847ae536d531804cf533e6b8fc2e8a8098c6cf72e9dbffe2177ffd8646dc5c693c76dbbb85)
(pk 9 29 0x51b45915345fb1cc66f8b7759a48ad5b3d95edbb212fbbf10b57980b25b2c9d1ea59e16e6b7411b1374a5eae4b9addd6a53c97275749fbb2db3c564eb3b8a1e26bfae875eb7abafea395d2632fc135dda751cb5d0e9d45d9ffd1bea512c0eb96fd154b9e5a6b2d98a4c90523c049d926b75aeb6d5c4e8a54d62ce32ee2f5116ebe80ae176ae92a88b7297b3a3218c206e2d748a9aa29296545917b2bcb1cddf522f8deda8a797577e7c8bd51b514942fbd63652ea207731b3cb493e9b570bb3ee6ea92a8b17a325d3edf3ae08a58c5d1b26b34f2156fb4663412ce787e26957219db37d76d7741512ea949f0bfcd3edddd32e1b6efd6d29bba8b098db5c5a5457901dbbc3cdddd2543c9dbca17d52a3d3e5214d289a14c69f6d0d952941516fa7ebadaa196ae5283ae2fd1934b243f6ff))))))
(br 218
(br 174
(pk 0 0 0x0)
(br 90
(pk 9 29 0x26198f35cf0756653136e84e4a679be42297e57d0fcc6ca27a2e9092a957dda0d1e7d5c865a974eef512e89acde58b645f775c9c62787e98dd5f42173bb9cd949d45d24d699bbf1dd8aba7495eeda3b2d5d997998cbaa41763f8c5fe6eb6d26b4b045f42eafaa67c521237b4d676e81ed72a13fae76cba92ae0ca62144544d58ab778a288f0a791be8f2229290c57ccdb8c8fd28528f952ec5a5290fd052502f375d5d8b24b662965d3a7c47e52a3bf462f83b6154a5f45fd5ceba34a2f1637eccd755cbecb9ae26e7ba55e4aba6b81e4774934ba2f81b576c49d9eeab7c6dd60d0d45255911c21e514d746fa22a56ed5d8b01f669712ea53cbad76d29d7ba634f8a91f943b652072ef3d70d8153a5dcdb576d3694c69f4d670603d68ba21f1876dc6da5d1b154957d511374f1087b5aee326b76293e7596c78bed729c530a6b74a9fc9bcc8790a8eee6e9742b828795743c424352a8895aa399b09654fa33299cfadeed282136e65d4669f478bee5bbb4a1464a9436e4c9266369a33377d2990172a7ca76b964786e7cd42b72daa2e93295c3)
(br 135
(pk 7 19 0x1c4d687a3ccb3e7247fb27c86a402650136c12b625962d4ad8a5d29de52d45221fdf1e07326503ba43f39191b4791fde54ef2ef300a3decb69fea796425d7181ddf31ba5b5d45405eeae592d291767c879e737b2e8a5267bea39e29fdd)
(br 155
(pk 7 26 0x6500af9979a3cc6dd679c4d94a4bb4cc911c91ccdf5377266ee5297d8264d5da622c8e6d89b16ea36d9e0571bb90efa16b3c45eb722a983a61d182531760c21973775f4a521e39d67c88bcb17d214135b0ac1e69bacadf35ccba30759e529a5e59956a08d91c27ba97ec8dabe3226022fc104e3e7c37809acd94a4fa980fdd5d)
(pk 9 32 0x22aa5cc8315baa7da6d1a91b2ec846b8e078541d1e447984204dfca32ba9253e4d88cb8048f21630e9216b776cb5dda3765ccdf03f2efa109c72a98d61d025ab4d3e6fa5f5c7ec5016131b4609716291f8f2cf2d2bbeb381f8aec04eaa4ac26488fb06569ded484219732b7c538b721d4caa74c52d5cce45b210890841eb46b0e8e2b7db5c8bc9a6fd830d72a1825453e797b62cdf0fc56e6084ad1ea7343568dcde4d6c2028f51ab6750e5b7aa5dae9f74a2e5dd10cb1b5761c93bcef2b43dd54a3cb5203dcb74d1a973cd1884023c9aa28b3d52e43e2e66f9d4b44297dd01fed9773f958b5832951c1573011ac3d956711ea4067c015f12611b528b62b356c5dbacec5aeda697f6aeb93fbe887ecda87a98cfd721b9bb65a551af6b2012af0f152fb4ae7f558b694ab07adc1bc3a075ab0ac19cb066e6536684aae02b4d70750f929cd1774ec8f3a36eb34a69f01475d)))))
(pk 0 0 0x0)))))))))
(br 66
(br 133
(br 135
(pk 9 29 0xade0b4c4a61b6357eb41336ba2eb757c3b2dbfa5ce0c2317c46b8b9d5bd485b79b2745a3f01f0ce4dd0064d745d295f00d8c52112b7c15daee275862ab925e161ffb13a49924e474f06fbe66bcb4bdde0cd8ce6ad76193c761f82d7f28633624e6d81d5bdae36bfec31a735265308dd23b0fc9e737f3340663269ab7e7bdd131b2497493ce416c3ea84c1135618aceea9a51116b1b7d1d2166c2e8586605fb02f5baae4bc46eb8fa5502255fcb6b9d81a3bcf2cf9a6bb8a91314e419bef602f366b75d558ab2dbbbbcf43b2342356d860611a275acaef7396c5dd77495b99fa745af7fc086bb11abc8336fc796938838f207d401f4b5dc60c4e9b77f80b7e497f91f88fa97822c64d7557f29d2787e536b88ee2278769297d7e030b18c030ea71d206eb10ec3b36e403c314e9cb0f8d0ed49be59c36be526f9c93d74bf94c1d11a59cbecd298bb6e70eda8de6b271b75d7ec36b946ba53c88b916728b3bcbcb5469e9be2ed88d177395dca1ce681c9aeab3c0659d9c194fb8f)
(br 185
(pk 6 25 0x33f34c697a1ebfbbfb49272d7511357ee90fdde0b174aa5a5357e3eafe2fc92979ca765292784f0fcd82f1cdb30c4d9ef2c7d4bdae490580dbf75f5177)
(pk 9 29 0x4781c9d8e1bf7517480eef352a86aba5baddf68fa3df5fd007ee6eed65059c98ce0769d64936cb01afec24f1db88dedfb4a6b0c523fd8f3da73ddb636ba0f77b03b8acf1eef97d45ed50c49e1aa3b6efeae97706661938771e1548e2349f46f2dd955cd2cf16e4371aff7b13ee931033887e0b5fdbb5f9748f6393cecd827ed8e4ea4abbfce5b741aa27259f1cf7b48f366dbaa0787994ca919af101f55a0984681c2c3241c76e5e039c685ebb7eefafecd3becb6732d1289d87648dff6743f8fe9d311099b5d2aabf318fd268f755bf67bdabf1d98d49676b862ade2dbf833444df34abf738e4dbdb28fa632aba5d54e061dfb1ad77a75108c4686cba46cec0bd77b045d537c0c988c626d6e063f0b58f0c095f8e5d257f7f02dad6e1f83a270b6b94c2343ca49e1b6a01f723c9eecba575ba6c49f866d3aa9c0c918d80734d8f7fabd09f1ce44ec31cebf8e57f7f0fc47ef80e1661f79bbfe4300c33362ae7806a4032a86db6ef6793d946d9bd92d2c7826061b63393da58f619cae8ddd866faa91806f4c36997cf592fd77b3caa8cd354379a4333cde52918bbb4bb4479575ad22746c9241603f5497e1f5eb)))
(br 139
(br 135
(br 77
(pk 7 23 0xb1164388d15b81d52fb59ccf11a6dd505afb770dad86de12836a507148fce5ba4940c5394e7ea2fb3f8dde7a4f09eb3fb28620757d4a72525a234062eee9ba54235a77d9964a1b394977e497aa7)
(pk 9 29 0xba4dce6fa3ce2a537967f11c67a965e6f3200930b16c7e38816317cc69edd139eca8f63f29c464465dc36ba8752a76e8ecaa3937899b6abadb7496552794a5dc641537b4db9227631bf5b6339c98c8edd234b31b192b7396ef6e11a5539067278d8baa56e807240e9382c55e5e3398dd908f3c5abde1314b7e9dbbbb852a7e33b20d037d226becd6fd75ba7205ed2989d54d8f1bbc2aa4c63b08de46fa6ad945fda544b0265cd09eee1774e726d3606b18cfb1ecde1b5b2595b8bb8077727a18bc19c129e413748de1bb3651b2be92b19dd5192a130cdc6ef36a8a508dc91bce40b7f87e721b5d06a4ab3bb39e4e77f965a7794a8e05b19c7ec7663385b8fa55649bf66efcb1e11af6f4ee0c69cf4a52eb75d56d1b54ee52cd08d26118bbec0ce7070bb6621f25b5ec5dcf33c164694c5a4271631777476295e8f4553c7a08d92a7031b11bd7c2b1f6a4621774781fa86452acfd2978b16d3207067b308ce4a6294621639e2a9084f4fba03e692f59b3fcb2ce52f54756cc2dbb9d934955bb9be4d039247d67b75b4a9e5b749fa86f65716323cec76f1e2abb732ddc23ef0c9d29dae067a2334e27191f72a9324be8f3d51646b5))
(br 165
(pk 8 22 0x29cb92aa9c5b96c96059db4aea9e90c28f15565ea27ff1a96c773627752a2d17d5408c7ec4f13d3e786338d2d4427ac634ee876c3152a70cf55137dbb80e7631fb30ad8186b96d3aa8a9e8ec52817b13f3dfe4929bf8511b4f075d9297f96b2962f67b77c0da5015fd74295de9cbaeaba80bd92d84d2a27d062319dcf61c18ac5a53579e0eb4672af447d14b5077c9ef34af46bd48d)
(br 175
(pk 7 23 0x17408876bace490587ebf9cb288d8f155a9956cf265ea319c681df974311a740e4a2165a9ec46f26293b62af485ac618efa28afec65fbb24c6ce2eb7c2692495e48e64ee9a8b794dd5288f23449eae5382353bbedd4f)
(br 119
(pk 5 22 0x18d16edfb9601811b59c3f3924bb2ddc92c2f7b0ceeba4a455ca13a211ad0dbd845d5)
(br 189
(pk 5 19 0x7fb3cf20cd753144a72235ce0d356fddbbaab381cc627c71b)
(br 123
(pk 7 25 0x791dcdb64bda226f9c94c9e6a05ed09d7cd9676708ddd16fb216c988d3eae85b5dca59cb60cd940664d926fbd8fa2357cd51176e1fa91c574ec27957978336fd6d9eea81c8e3e96abd88da22787725bf5673481db65eec8fa2350e7b058da58e529b7eea866ce3dfee7b4a13ef89619afeade071e5387e2108ddd099e5b53c6c7d5913e392555)
(pk 9 34 0x3959fc354e125388d13fb355fc2632ec812d8460334f6fe8269ece01924046c8466ab391c8747affc401261627796e574aa139a955ceeddbf6ee1196c0f740c574a5bb88d6fc32c977c9b3416554f1e4ec18a4b8e2fb1827f1b371ace024f943c95797acdbaf646792e7f16e72ba3e91c469549edfbaac7a20771aa66958835316955bcbff13537e16a20e91c8d08d5311ece37bcb74804ec5de308c565931903138cba5672489d67a2f2c7643b8b1cd63c1b731a5503c916e021894d39e5dbb77177755675fcbe297b2342ef4402fe38e490a69e3ce47611b19ed1e55ca17f66155399246b89497476e316ab8c6259c77df32afa7866a5a8a76ee11eead12c044dce5f1699479242702468fa63b2a789d752f23da5074421f80dbf133b092a4a752b743309199ea2f605693d95bf194e27c773b5c8f71b313ee84f66cf7b528384e036eb9db56b339ab88d4926f1f52f1d93c6d51b4d56ae8aa9788d77dbb66d72cc4eff97b6b3c7603529b)))))))
(br 121
(br 155
(pk 7 18 0x308ecb253764f2699e422e5e3cb6cd35a43b689e520e8d33dcde589be4d7f29d2cb25d9cf258ed9e58b24871b7641d2993a3cdbb0da45a4ebf96e3893396555023d4724f6516c9a178de492927528ca364d05cbc646f16d1c877559cb59e7253ff)
(pk 9 33 0x9e1894a593655062645a16c903b86f6b3879f2c36c91589965943ccbd55634e7464bcabfe1f52f0b0aa6d6d981991a14a654c231d86de5909fe5b1a34e468b61d16e2af2cca1632ff82e5e5308c7638d2349e43f218d0c6f32f1db6223487166f2925bee399b058ced0c92344911a3b47a7835fe2dd6a5e876a8a8479e27b683b6da2b3199c34d56fcc9651e6cca92f4938d5c4eb33e966230ac98edfecf11a21ef0bf86cf066b393b9a3c46b34b476c9295bfa20b6f555a5288d42f74823d468c32f288f30a9356f0467d2794a0cc42c971748931eb394dbf24bd4794ea42fb2a9259ab06b24b2d181c8d67acedf99eea3f1cdfc07f95133c22cc6b069191dd9617ca88b70b599b70caab0d686ed962c20d7cb6b248ea2bf9d9b6ff59d87a3383b2108b5fd677fbcb23b0e15c0fc16468469b7652508d7291b3c929c230d32910962ff61ade91f52f294b604ab8e4c6ca05d92d8dbcb0a4a2f26ae11ab6ec90e589b679046956a292b0d5d92c45bf79a3cf08d1576423748b4842c1d0a7dff8554c4f3a467282d867d30d922b2d9a97c5623b6555319c92a8b2965d208b517708fa89))
(br 118
(br 135
(pk 8 27 0x1de67b8cc975ebafa5e8733c98b371afb5668cf2ae4f7c8e27865a957bc35e3655831f48f8664fc80ecfe67cb59b39b93d290c849caff1bc42cf36f6a9addb64a44f357a5307db3efa9c136aef9eb4ae6525f618186eaa9b5fca4929794cf5fe03e22a88aee6de5ed6e8892f59a1887ff1bcaa211a9d9fe7d2380c4f7a6cffe267b9298f19f9221018109f50fa6488b0d73566df2f5989d39cf2a842f4cf0335fb07d3c87797d9b62553901b67ba59e10bfff9e679084d4c762abd1eb3c0c3ca747bd8ed48e7a9d91b780cd591d57c35b06cdde6e701765541d1b791c924359ac19746e9b108dbe52ea78640c03d71ac0e797b357167b5b97426b6f6613472acbc06bb2a36ccaa727d0ec7d6fdd26a4f0754ed)
(pk 9 29 0x8f12329f59edd5988e77cc3e80a71cbad455402726a3111e5b6eb880dd624b3a7fd1574c2ce9d55cc22d9e39ff23acce6057f24bd16e5e0aa9c926deee66b5577b092c648e116f764b4d67eb6e995cb88ff7a03023e81c98d635bdda75af80ee90ce52f8b65fc495f77d25ca7b83b3d5966f9954c5572e96e884eb3b69930481b8b6bc8bfebb6bdc05ba728ff6395fdd25f7551e18b3c47492986e5e7bd30d937e8ad677bb68ef8c1db376c0eda9299346ecb976e43f30660eb74262f99f619530ca70917cdbacf57409da96de5b443eb0b3d6aa1f448134fb17a3dcbcdc53c6d37ee3374f5dfae2dafb0b89b557bba43bcdaa862f97b9c8b17124a78350efccf584daa935eee9b302c79a7a38da654c8f032ae72b3022a809f40e94c6f0c5f2edcbe4e49eb51c305dffd3599649e5516d677a2de18b67d01987ec65724bd747d7b176cdba134f738077eabb880f68645d7af2196a0664e5f390ce56fcaa03710ce1a3dd559c557a5b2b1e8073c9cd5d6ef13a5))
(br 109
(br 135
(br 151
(pk 7 22 0x1ce69d2a5d262ec661aab3857773cbe2cdf909e943893f9026682f16b8f542fb5fe40c552dbd1680d94f297b3cf5a467811a523476c54a6ea9e44e98c07f22eee76e909ae2cd5caa5a470edb4a72ef8bbb74bae605e364d94861b5bd88162543be9d1bb36b042739ee66b3c9935f09666be5348ec4c236ae63712d03a42531ac0d9ea455c3)
(pk 9 34 0x7e61f943b5567f48b47bb722f4bda51f422dd9218df524b3caf9fb6655d1d7472043bb5642f274c612cf29c1846fcbcb23acd646301d97e788c99c516d8885fa4694b58b3d46b3355f9df270231995a0193ad76bb85a0672ddd29a52fae8ba77cbf8b2c311830fc354a8be0e8359a531db5c72bac23207b39f221076feb3174e7fb38f174632349c98f10cdfc1d524bc7d238c1837fb6bfa3dc4badd5ab335d16eb9209b4a7246bb21f9e4a4ef819741fc78d35fbdcb3f96f4b3756be189c6dcff3c8bbeba93e6cce7baec91dd44e3bbdca0bedde60710969648d08c763779aa82777464775f89c46f10234eda7033e70c7c862d7234a6adeacb7108c76650ee9d5bc2366b5f24d7ddb04a89476cc6a4f9174a812f18fa1dc6f1db04a32ade11a9619771747fb3c1d2c94d7d4b0e5e0deb32347d4bcadd86031da38cf734fd4cf01abf1f5d4532f7919efd59c6dce4d57eea8c1ab789d2d32cd5994d7f14f10598c3f6181d95d48e731e66a3c3f755ea1c5d0164e4339fd487db35d2a8855fb740406be636bbbaa1f89d0d580a71b598d5e7ac95fe5055b11db4e471f476cacce3673552afe58a76cc59cd719b6d60465d55c079ff0cecbd15ff3ea669ab7b665d8b95b))
(pk 9 28 0x1a49cd94d9b5f80475dd5afd675fe69e5bbb0d357be11ee9d51f98fa83b9380f36787e0e1cf3b39d689cf7ec25f2e9ba7a4e4c5dbf875409ad2fe6796fc4dc59ea4022b1321059db7fac96ee4b7b8d9afb46486afeb932417bf5d25e2317c4dd577d671b25fb53113abf939c88de26d5510abf0eaf276afdd536aaee9947e19e8323442dd5166d9e4b23b33e894409cfa859f291a4ea4234fa08da2ebf12649e5b5a6afd447d2395479b36b0bedbba97abfc32a062c3396eeea543f6535bdcc6267acd1b8f04e9b03106378ee1773caeb0c24dfbd3aa128f5666c7218a717efe6fa2b21084a40bab0a3cc8b45d036d176cc32ee31a959dbb8b4251f386cf2d23bc852117b5acf773ca30c252b165edb2b9ad86c480309362edb294b0d671774e6fa363bb0dc4e5bf1335b2c79f3444ec3ebc618c234bbc4230fd66b4e57f71b98ac76018e422d749d7f3228d3203dd085e44f951fa5))
(br 103
(br 117
(pk 8 22 0x362ef126b3b80f5fbac6a4c55fad6c0ba2c35d6cee32f25a157acb73c55892f4f739ca3f28c8776b0c6cc476c557392d2cebf1dfdd5516f866e9bab7d465eab74ddd6ec36fd384c21fbedfb6b770c5d6c3dd7551ecf690dbba4696c5ae5d967c9472155c82356f6ee8dbbaa1616d54b77f9a5e5bd18c3b0b64faa1d8444e0c5f67f3aeac55bc16dd13a135a35f8cefad99fc75a1c1c324f5f8f47a6768f24e962725f3819af7f0106f596ee1b29a59d684d24236fe2671f8642c9edd00c1c7a566b1e8121)
(br 141
(pk 8 25 0x30c9c3b4cec61b54c8191fdbace750ccc6726050b24afe1f9c84c8fc902a4867a833e259d7f0fc6d511a0b38b0fabbf28266f02b49c87eca12edc19ba59ef9188066189850583a1fb2afe47f130e5e36a8144d2403123b5f24618ee8be4fdf073df027bee9ca85e074d56fc99d8ce2643f55b23cef86d8939c92f471d845b68fa354311a91b3ccf1259ad6e8be31132dbe53c032f823462e3476e9138f778bb66789e87c6713efe27121d9f5f261f7c07da2fadb2ae8b2350a61f7c4c07f966b585dcf23afe494bc6b2f93e18be9ecad379)
(br 135
(pk 9 32 0x57e189a59e92a703aac5db86f41a2517f68bfae062ea2f4bcefb5dba490c66f22f23e4fc9b4d253a095a75bb9e46d5f06708b24bfc833c9bfbc5db333c035b36a803b48bcdaba0ee338696781bd3889c0cbad610925c434b5c0c0327379f2a75459258c26b6678ed9dafe7fae89d0744e64dbdeb31a5e9355f8d3ba468bb949e57e038601cedb3dbb6c36ee36aa6a8de5f0630c5ecd7592f9ce96d1bcdd473a5eb293c762fae92446a5eef22f598be9a87362ef0629d5fb5046d992db4873c954d43f074765993ba57cb34f3e842e43181a22239082dae24968bb697aaed73bf19c4901b5da9d8affa4e2f47abb9439ab9556c157893dc6924469be721dbaff2d986bae93c06764f9e3b7e90396c76cf3a719cab15fd7dd60cce9dfb3431176c469ae4e9a6fde9be1d8f0469fe4dae4355cb635cde92b0858a2f3caaeece7b7713ecc6db2b088d3b60cc073e8e93789a713b693ac35d349555f9c95)
(pk 8 31 0xea1d5fceae43f7f925633aa3f2f11d7895fa7e925e3e83a12ca3b6d135d1d2dabac30fd6627ebae66808599aea81896abf7c5db77b3cea9cbad9eaa396addc8ccc98c061fba44d84be9c771b543135b6bb70665d1dee83b325b446acfe4ced236ee898cb52df509c7a4ac23b8626b2fafe75b6aeb28d7eb023e83884da12eb4f04c1179ddb40ecf9793c315f1f4ff6f9d6cada6b2febb5b8760e93c310b25edae2a9fdadc9d445864bc9c76dadd7f711deeeba4bc7d0ccd2ea5517774e45fafc42033d79))))
(br 151
(pk 7 22 0xb38047d3492c8eab94829506655278cabf21bf5a3395d08d5f92cd23b35f9daae134f09aa95f835680e8335a5b55d4897d7cc012ee551da46ecbcb669a49eab17a14caf10dd1a565e5b62470a6ebd7584d3c079ba4b473b30b71d29e4e602e3d4ddc3)
(br 91
(pk 8 32 0xb6b39770a72cd02b7c561db795d04452230fc0bbaea8396aba6337cc8f26b7cace5b08ebf39866191dfbe1e7b3d42efbb8767f57f4c6a23456aa17f5fa5924bcb66325ffa6921ba446b25c6afc143f0c4aaef8582dd9d7ce59a72dbb9e5baafcc65503f10a8add252afc19954c6ea2de94095fb4c6bd5680bc96a2793598c231929017b8ad19ba416ddd5fb8bd3994d9a9c25bd4f0b35d1f7f4b615a25575273d57f1e750ee7a8fe6d32ea33eb)
(pk 8 34 0xf273272e89c19e3caa15a759a6d89fe4d70239ae9b6cd015236fbe732aec4b339afc9403845d0161bbe158f11ae366d10a4af59cdeb19dd2722edf531a88468cca6edc6d517771b08ec111dc315fc14ff08327aa8b77a6fb5cd31a85afdce3ce6ba1dbef8b44686919b37dcbe17d39513f58d4eb117a523cbaa23e94c19baa12f911a3b3d75bbeea75066f9afceaafdc9d799cd48c34fc6d29d4a35f833290629da577d86042aa25d73dd5b1bb66273a75c2848074a5a27eb77bddc6a20f6701c1774fa63d5f99059d3c76131e0ccf77928f30d5012a1f5ccc9cf75c5df7c9e98cb3f501c4f8f75544f25fafc32a4039ae30b654354c6cd77df2e7a5005b15557eea3e9493dd50fddf66a72b)))))))))
(br 94
(br 146
(pk 9 40 0x3fefe6f074768bec25d9796895bf2a793189c0cbe825b59c56daf713b6b9deeb38d56ee27322702c1e304a5d259a6d11af72d4f0d89caf59a89cb66a824fbb0ad984e2679631669d6e76d072ccc87e6c4e6ffe5ee6d86233ec27b108c7394cd5b466ff760fc1103058e5b113196fa11bac179aef63259248462b759ab6b485b4ebe7584c53cb1dca6d89a4d6378250902fedf982b82dae2c97189cab4c4fbc4f445d8d8c99a9cbfeb9b64ff2651aef76e2de2305a77efa7857479b8e5029387e05f61b8274adb4d2307f76234db1d9c9a97c9e533777bdf86cdf8511ac9daca0b24afe5dd9e7c271a856ba281aed672987ed882c4c5ad8fb1d9cbdc92ca05ea2bf8cbd19504634e24f7dc6f2c160bdbf13053dadba43626d249f2466f2876c494ecab4cab17bad2eeddbb82ab780c236fd769f0d16f34ca76f73776bd520990b42417aaeef15a7d468349cd5143dda7afaaf6754296c1c7b3bed89b3cb5a3789cbb80c23054fa28e45b0b05ee01b5eab7e32e64e8d2472cacd2e071da22030250af273277b0955c0e828880e8f5)
(br 114
(pk 9 27 0x12029bcd5db4a75e6f605e756c4ca29cde8126da9bfc2749d5399a669b27592597feb06669381487a7965898e6bfc177709f33999e342666a7234127387761134f92bb066ddc230c4bee627826be31e89bbe67fffb3aa4313e21afda7e29d68ad33465b65ae6f914cd23336e735baa9cc977d9a2de5b4515a1ee6eddb5d6c847d433d62777d067c33bf21fa509f8fd9c6ff01c9ddf417ba6292bff5cdb21fb899fcdecf7d5750a75a24ebac15a65b17e2b08df2188389c986f776109c50446bb99bdf97d44739b26c3c4f3e989bfea89acd6ff4a26baeec5f4fb7d3cdf98ce150f25a22ef3d09b7f1993c1986fbe3d320c934e82497fc27d7414c5ed5067d26127ffeec6d95f03427ae4ba23774f817fb25b19d33fb7ee71bbcfed33cc9c756261bb4c5043deee7e893103f4865df73831e34e43cacbf9a513a5ae4e6c49ed25d289d9a41188dbdcd6eb0397d346d075da8f35d0a360b6f54aeed73d27c259a0bc366b6fc8ec93d2d96f7d84a5177d29cefe95ecba4f9dceb257b8df5f00bfa9908fb4a50a08fd5be93cdb4c2ede497464236eee9158625f4113fb6978c9f15d1c3)
(br 78
(pk 0 0 0x0)
(br 178
(pk 9 29 0x9cef89a28964d4e17763febb6b8edc443ca7bf75109aa9f25d5fd5bca74d4b62618e2cb29925674ecf1b645dcdb258ac40e5b51553d85bfdc86bea9664d02c15c4fbe0b2d97dbe8ecbaef1ec2ed2c92594d95668078addd9a5537d953c17499535992ce45ea85d2dc97392e3335139b668c81c5f0aca242ee79a4278cf65d826d519f09c9bd124494e7af776eacb0966d8bcb3d51776ee279296b69d54ce35a2df9df268a9f5d8b61a4dff6bbef8b78c4d3e177a20a69c1117ee5b44f19f28f7250925c15a41c64595183d409c55d069a4965b097b6d4175476cd73a7caa7a92b8c174a2d8f6134b55069b44eb56ea1b7a48aad2148621cb6d892ca6b3ba98cef5389eec1603ae92e7aeb14550a7706d71926a341a472197729c6db201f69ead33c8ea34cf7a67ad73ff89d1296e884e9e0a5ffd89d2ea22e721d341883107821b12109116d906249137551349ea68db24dff2d167ef899773fd74656d9269549e2eebe4bc10349ad655f5cd71776adcf3)
(br 186
(pk 9 29 0x6c5bf028355ca88b728e70c96d72a057ad29b64bedce6a0be14b4aa713f58bbcbd2e302b69917f2cfd955dacecd0667a82ddd3e35df819d39f2efe338ccb3c3f43c425f05ba44cd84eb29f22a13bd5ca9d057038bf64d9cd885bb761b69967c6c4bba624fec795159cec15ca19c9fdf85fdd8c9d29f8235d3b8ce35b13f48e765811c32c5e0e7913360b795cb24b5b44faccaf632bb4f899e49fff6d03a08db5da4b3a09a5ed9234cfb68981e5fa8bfbbd3b3dd51eb3c2833be5ae13eb1cc115b9db5bf192ffc576d963da9e18eccbd4ca2632724236a5144e47a154a0b1b78edce5a03cfb3c422692aed3c7205657f8f65dca8ac4ee499944eecbfb694a69045bba62df5b2c761facfae1cf7d7f4f02bd9913ad2ef0dbf36be7ac5bea6b93c11b7ac6f352dacd95312d057f8072664cf7a4eddc2740dabaf7f1ddc969eb7d13ef87e39ea2fe08ebb0ddbb6b776687e33b1349b0e4dace2a2b7b77b7d415c144f2fcb44e9084f72167561939d57f722b4461ebacdf2655b0de7994c86e0a6a82d45763be6d3986a256038ad6f1836928ac41fb6fcd2a20b3ac1108157dcb34644f3)
(pk 8 26 0x9054f8dab7ecb316a3ae721381d5d26a2bb098cebbaa7bf18483a6356f05accb486db9e726c0adf0c8ed8d8282cb5061e1bfae2e9db392a03cfa798bea69035ee43f8dd555da51b0582a7c7645e39a7b91be4fda05b4c45cf5ddf5997d94a6435143da505ba8dff6693ab94f9b727cd1ec294aeb04f9ae9634a8ba168adb24f8b839f36e67199c30a80f14a5e909b99cdcaed044edbb8dd515619773eeaed929bdba4bf017da081d459644ca507531059697d14649eddaa6ac4596b832493b0f8bfcb1))))))
(br 80
(br 146
(pk 9 35 0x8904b5d233594dff15a66a074fb342ae412237baecb6da6f89a08e59a3b71af6c5f82211a5f285b948315b41d299a8ede81a5aade11b35ae7227cae75d89a0b4d2f2d9e9a8adeea4272a12d1bb72dbddb40e82caf20199ea702c6ffabf1018aa2cb2f2dae97b24a65b2966b9c2327cecdf319141d19da7a5dc14bb16d1954b44ce7ac1d951f9c451f6e70c1c9ad676ee468ed8b60bb279038467cacf92618a5c8edad8e4ddbc92a7136397a29991c54a081cf52f63f6ef0da7132387e20f1272fb8d0d56481cf2cb607598221775f1b270c45ffb39c462fefc630cc644c235075cff1f85fb5dd64ecae4f786041b2f9392409c8cb8d6503ab2cffd713066520e8af49a8501c9ddf2fb35ee23460c5f94c9fbb1d98cdf2919712d0fce44d0415a34f3dc6ccab5bf4b8ac37864b88d8ce6b48ddf3dc15db9cd43f7493f8c12323465647094b9a3551691a2ef5cb64cd96589d59dbe8a4c88edb84d24eb2dffca14e53b1254c5b65418a20c5df8645654ff00a91f8b2f977850ad38970fd3a78974b2c63460d60c3f2d36e5511a26d183a9e6c599b5d80bde1f3)
(br 162
(br 126
(pk 8 22 0x4bcd752857f8ada615f312ca8e63c725525935381597a45f02d961aff8ac92240ee69f672148d02ffde8d8cff023468dbc2319516d75d9652cb1f801ec893dd6628e47eff96eb6f01749c9276584b8d6b8c6b28fdd191a3b65944c6345b8ad93a376546d1645e59b5d6497bcae9cc04ec49451bee54598cb21fa981449e64e2a7b0ac9749c8f24f65a7d15db79bee3574634d232123b31967cb)
(pk 9 39 0x241d1e5c547a6829be011963fa487a6d9be75c54df1d31f3e6bd117719a0597be74a700a25356958cedaa269a6d9c6fcb2c5ff637f7e7fb9046b3408499bfe4d017a77b77d2f8239410c567e635f8d2612e71baef2fa49f1aada476fc0ee30ed9336f6d6e7209ff225e63064fc1d967310622df4f11cd7974bc4759719d386280b736ca237fd53fa5c24a93dcdaecd0eae9e593a6b97e630fc5913f1177c8e0eaea8947d89e4736e594bba534e4721ca7c6fb2a2cb3b2e2513a97b5c4d74f1a2fcc786031b2ee74639ff76f2faf6c5bc8bc1d4bc3b3fbfe4b0568cf268dcfed894ecb96e68e8b3fd1ce98a35e5ec6810e777652fae5bbda2223391d65454a279c8448790535a5133cb8ce92a2ec784e7c4f14c61f8f3944e642a4d12346e599cb21bb831350e39233a2b8d137a59472a51d3ffbe94fe0da68c68b7a8b51a2691a23c44733e978509eb70752413bf48d5d4bcb2c5bd8ba8e7ecf98c3f3b31586a6025244bc0ffa7d596d721e08bf3b672965c6ba4ca54bb8a39f6630fc644609ebaecbdb4bd8b15ef23a7c4dd6eb1a63391305298c87e16f942a1d453b04f2e0085b323d3c97ef259cfeec97d12fd61825ecf24f1bd66b2a51b780688eca6aa69))
(br 120
(pk 7 35 0x9ed52ec90c4beb3822d32db6be4df74829cd19bd69455fe6b810f40b9298e7d89fdf00d15d8b352e398c2fd398e3a4c69c14dba253d6d275eddf514b94a7253e2aa27cf89d244d411b4c5cfe972d3974d8303be58465d)
(br 224
(pk 7 25 0x328acbac937c54c6e91be0a3b318c96433b35aa32576d0b2cbebdb396fd2c82e7b1cd1f14f13aec9d6e226f6cdf765ed348a8e6514f17b8d925313be8e3bb7d76f2708dd2275cd9e6f908e7f23aeb29572134766df5ae5f89a0acad21e42934b718b2de5dff2f)
(br 178
(br 134
(pk 7 24 0x42fca4ed71261ee2023614fe692ca17955ee5dbe98c2338f54dc49d1a50be28a65f8227b3d73453b37c1d8b76598dcf0f73479dbca8bf20ccbeea40cfee46a55fbfbb671d2b5c651ee61de50082f03f52e2d72d19652a7b3d81ff22b18530f0e80eb2248f6571291517e526b0c4d2ddb72f91776951eb1aa2cf49c1d06ae517fec0e7b26716338efa530ef985)
(br 82
(pk 7 29 0x389340b95ac1e2d2a1edaadee3453769aa6ed9527c44df13d759e75556272d63405e969aacf42f268a9be53a690e804d892f6c98f6a4c8f40eae93f99fa4d24a880b99eb913dc65ce2738e2e8728388b286a89175946fe78b72a9a77d29e8c3f45)
(pk 9 31 0x4794deeec198c181c273edf40abb823d4e3623e33bbe29f35d20c4a3fe8d73f8d8cacd2e5aa2c8e2deab911d969796628db93a38d0287560da6474ff6c9f41490dfd1e39b4141dca0239105edbda4a5967c44267b51a2df3c9a0216e8e7b7a61297ff8df0b7739488874414d09e7a7aeb5cbf25cdbd8d25cdbbdb66b4d54c60887e69003fb07554efb95de8d128a84e05c682df58eedffed31a3728e074c81d4f01d8ea629e53dc43ddea27af7029fd967b2ad307e1d192993d04ffc74d14d744d4b91cb25b17885f7b9c8140aec5546bfc9f2b3dc68f43c55c07464d6785b9b77a3d01ff4bcd1b24044fdb05f77fd89e8c2ae82726babb7397db4355cd634553c2fe8d8c64e73943cd2a35313193809949ffc644b1cab946ffa5e691b759648cc50fcd1f1399ccc9c5c8053b241d4787e4f20c56393a39fd765558d2c94e8c68b25b92c65044e9cfe04c66b13f8e8cd2b42a7a12590fd76daf72098cb2261aa149fb2c34ffe9a9)))
(br 186
(br 100
(pk 8 29 0x2c9e419f9acef6cd4bec721e83719cca9fe24cce7ad364acee735f5805685bec28bb7396e68f5deda8b2d18d0661d18c4dbf350b7825f6dce63b7b72f0efb64cd528041c39295ae022ac5963b6e72d2f9a96cbf4e217f30553168ec26a576e929aace277a4972dacdd2ff512759ddbc2fc1e3c6c8f35c0a89e92ee54696a4a42f364e4200a95cc9cf22777d02775c1c0259c78ecf78909d7ae341969e492e394aa338ec8f52f1)
(pk 9 28 0x105fe192a6be96710a7bb25aede827fc4a55c9676e472041d0ec82f4b48735648adde97699b759a2520eb884a635d0fe93902a901510388412ebc70b7ff8f0778e13b12829b75998303b2fb9d4b8c520453f215be8dacd8e2103a5d449dfed70fd77ec1d8f54a5e794c40e63cbe8c97217e94c60db4dba7f131dec9c0e90a5c6c9e02e92676f7b51659052d09075aeda16a9879dbfa4047697a5cbf0a203a1498fb639e54424ecd969d2eb3d18840a1b10a74fe2e627530bef1ff17ec60cfb6d057581433ceef3559b7d513d3903f11b1eb3e5cd74ee90d8df746cf59f5dce68d7c36245f5c86c729e1e19530d81f899e31ab366e38f768e4e759eb3afdb4f1ea62e90d5026b9ef3eb754df03ba592e715b4c877189e1ec71cb9c44d47214760543d3c43f5fd8e47e43d4c29f3da5f89deda8a627202b80bd8d5ce5f908e2e77b6eb4f638ec33cdb44e7a0897d1ee943d8e7ac6cdc5edbb2ef9b0fcecfb51a1d09b98ac6cd70273fea5))
(pk 8 29 0x63a95115a4ab8371a85e6337c9ca5678a51ea5c46c52d5cc69f0abb38a68e5f58d73bc522eee45533772114aad94f14ad276de413b6f4e87a7cd1bca9494231098c0bc4dfff2ae26a7efa2714a4dab93a02712ae1fa8b0bec6b71929f5715011b71748a50eb7dd195db13cdbc75f3fd8351a13ff1e7dbb2597eae88baed1cb84394299458a7c42855cde45d9aad3521e7d991e7b65d638a7c2aedcb0a4289a2b2b1c05d6f6fb21b7887166efd2df4593d90a6976c598d173c735d1b5da2b1d3c13fadca7a35d0fc04a56fa5c1d3b13ebad194b16211971764d24d4bbbc140a965f545accb2792dc4f346054d515993f1650ef985b97e71ff37cff5d14d4a8f2f)))))))
(br 135
(br 103
(pk 9 24 0x2229f3e8cbd83a01b33ff0a7c469f43e85a0eb99ae3137481d113b08dd6e693a4bef93cb773d77c4dfe8325044ab82dfe6dcdf3d210fb5bc02e91ec7ae0f88058c718f7203bc5df1f5fe52aa8765d2a1aea53b1f47246f317483aed6e0e98dc5de7a0bc30f75c725f4b8dbe3d8674ff80e66c7859c75b9c498ab9d7e130d95f1dfefe90584e90fefc109d5b09eee1304eb772fb1b5f3c1c60cd7c31ef5c4cc9cfee9668620714fe2dddbc7d11b1e031e375dde6f8178d79d85b574f9e271a2d2ec2f034f25b412ee780a3c3b6df09f497cec87cc4e6825d23fa4116d36e33bd022c35f837d31a56ec95906736c6f3bbe4e37099e5f419d3de74b8de7187a4ba6f83a2df69840bdb4ecefabfd6e7486cf1a98844ddcef05e6dba4be4c059373a62e2da5d2f91a0d523f34b5fee2306d7619bed6e748388d3776bbbe5f3b3a4220393699f03)
(br 123
(pk 6 22 0xe6ce0ef10d537ca6ade119675f88426a44e84e9741d7f94fbe3907327a80f87ecf6523b3eb7ee91935)
(br 109
(pk 9 24 0x17eff2fc46816ba6bb4a4a4c7cb13b18bc97d7e30ebf11986a64d54794a7630e7d8cd74d5cf108d652935575ee92b62eab9a7cb4993e2fb5e6a8081b5d663b8c5ee6ade988464d37c04e5860b4bc422e9f55f990c897cd535c0d7549ee92b9918bd75e8eab9a4b18bfa897a9716191ef5661199e9297c2326ade0700cc94a71ea011e7f1bfca559992f846bfcc6ea9790c98fa072957ec371d730dd5c62608b3c2cff4d1490874735d17e3b0fa59b6ea50ec0c0326537f82360abf396300cd782b36ed54bcdf3992904a5d6e13190256708e09e4d6b592d6e52a90ec2200ba822761605846b921ef9ae0c9da2264bbec68f2f81876f2f89c476eb5f91e60c0371c300cfa77dae8cdc5d5865f95f844d700acd3132e2a51c5ae06c3318ca991e5f0716de52b8dade11a7a2ee97b24b6189ac234f5925b47c66d733cc95d71558be405d5c226fb9aedb94ce260c1a01b5caac901348c1bbe63260894aadea44fecb753d3497405759bcb6ba17b3c1156f0b1c4164ca4868b)
(br 134
(pk 2 1 0x52b90b)
(br 117
(pk 6 14 0xedaeba234aa5317ebf7f9deea162ebd31922fcb294a696e7478ef358dee733b5f25d09bd2fbbe060887b9f25)
(pk 9 28 0xd7291a8d57dd6189740b6b9d21d9f43c46f13a475609d8b2f55fbbc2356cdf43c0c4bb1839e582c5b9ae459f88bb60bc936e1d95fa4ab783337cba3e80c0e01abf270685eade7253ad6e2b1074e5baa391d869bec326cfa3b8d38b5ce54a713a58ce907694be3952a4a0ece90ce26ba7faf9d50c44c0bfbe4bcc7256195fb8eb81dc45c4aa5b2e5b678991dc9aea5003e99288d57ee2494c7df02f6194a724975de9ae0ec33a7cb6062ed91c035d0ef778f8208d6eec305d2b48ee34b20d73b696cbe06d71d2ef97e0ae924e2d7b393f92749329587458afd8cddf8b0cbacd694b35f0b16974e417d60402211c2dd5a2cf5355c7c4a452e5af1e39528e7be26ffdf8cf11bae6dc0256fcf2e81bfc0152a083aff3e887816329803efafc3529608064d0f3cb25c6a4d7722943ece41c30599046ff0081bbeeb66b8dbf2b7648340e21e08c76d5df04df16e196c02e5aedf8995f866cd7bb9c1a43c1dc7d51ca3c0183d509a3c34cfe92bf5b3ccf9dee202e74c59aef9cb8d92a408da991df26633d7e1138a09ca94522902c308c114c5df668bbb7e43c1ca6c9249be0d4bd6792f5))))))
(br 134
(pk 7 33 0x1605810589b890643b658c696de6371a5b4bd924736e2ddbee3f58f9cd2fcc7234a529846c79d606018781603299afd8062bae297bd440081fb494198a63dae19529abdc031acc9b0cb90cf17a1301717b63a5ed962fd1f148f0177cb2d73d4b80ca57b3dc53d8589)
(br 120
(pk 8 31 0x3de7cea9b2ab4ac685ef631f7c1120bbf312088ce351e64692ca69d5412abd9be4b6941177d0bc0e3bfd75e5c9f195f0466fae8ea75326cb6f62b0c5b5845fb8a8f181b7e0081ab785ace9789f365f4117e22ff1beba6b97e35e7d543366a20b044fa7125e7dc8176c69ef9aa0f54443159d8c5fb7e5172d6e3bb09442259c0604978597cea1199afc025f08c5fa5e189067daed2a480e5f19531eebf24a89a9691c58aec727d3d2a98c6f9808eb8ecb6e7cff9f4d72a9b298640dc403e352897d7e59b7c04655bdde076b9c5e588ca93effc7)
(br 155
(pk 9 28 0x3bebf20f53b31aecdbbfc41ea81da6c977cd71a7a94d0734ea85b62026f818aff988c3be9291a704f592da91834f25b294c7c452af9e580daeba0b11740dae04e492635d82ca7a50cd1b05eeaeaa09770ae36a8c18199a4e806a62f8592567390179d51dc5f92476e298bdaa5359cbf9a0bafdbf299f1c9672ecdaf8bea655107a9917d4ad2c7c7b9b3db4f298bbe6b2dbaa3b81c232face4929b7ed2bfcf2dc86c2cc61101ccd8f066eaa46532900631bb59c5dc8f822e85b7e2399a6c2ee5f8df918070403531dcb13957f84dad2a2298bddce8cdc5d2ab81d84bed357eb3b3cb6c947a7ceaf517e5d8a34c09ff148aff2d1b20ed2a3d762fca65b292a74865feab8e61005749fe21632691dcdf31987344311847affcb17f3c5bab8f7e20d5d8dadaa632bf6dcc26dd0c4fd7e16e65d00e7877d927dbe3b8bfd723c6548938e4faa886a51753fff2f)
(br 110
(br 114
(pk 8 26 0x1b5c53111fae6b749977bbe47811baf1e4c749b252dddc69aa2618b3ca685ef70433310aded1e08f5b817b5dbe3a60a3c31e20ec9859aeef370f1b147c171190c525074a6d771866478199b5f1df03a5ddd3154fee2ff5d90e5a79074a6edca3df16bd648bbc26c7b54767bd2415285e0eb24db0c7b6402bb0ccbb0775b86fdce96efb4bb010b2efd8768228fbbbf764b866c925c1dcbe12d77cd933b70b64d9c7dd7e7cbb2094992ff3)
(br 161
(pk 6 27 0xa7cb059ab2456596cb9783366ba50f176771e2745f9eeb4db9667d0173e0487f19efcc24f4e4f605951323452e908d649e9313af2cb33ec514d4a59d0f0136cf446c1)
(br 162
(pk 7 28 0x2ec9f0dd9bda2ebacb98f2e5c086e1786498b10ef2f37d8272c225dc97ddeefbdb9be41a6a6db8d35f17985bfaed6e2dcf94dec9ae3bfb2e7fa9f3ca2acc8bffc7673530343a3cb10fae85e732e9f36f11a0a874051c3615017e83a0cd9abed2b9b0a1e828a16017f642549deb3393cc946b812f94a36f08c96cd059be61235ab)
(pk 9 29 0x1cc26be43269be5280b55c8e7a5a4ca54c3b4fc3dd2361b0d8afcb02e1e4fdd9be4d2930b6f1e3cb36f66facdc4f6a4522310db710e29177d2a27c9964259e6b9b16e7a52a08134a87a7ccff6c32a5cd7667bb25997b5ddbff2c23412d23a6205874a6766df5b8d729749d8093a72136b8eded9cb3daee0e9be468562211a4d74b98099ae476d77796d6e6f9144629a92fc19c20bfef5c13f602f526fbbdd2413d9587906edb4b1010075dc6e90b10e9b3d294f72f9ae03867c7b0ca94f96205f49afcce25ba08bf760252fb54ec43cb1075d29f4541294c59be52a283a45ee2f764d5a6282f2dd3dbc6346b9df3f95b22dce3e3be84619e59767db2b1046e1765d259ab91cc5cb9cb3572f0a4bfedf28a2dd3e12b39e91cb44694a8256c846a60a2cbf2f48cdf5329419ff4871b05bdb162f2d8b3c9e96a5db714e226de7b43c2fcbedf90ee705ae0ea291cf6766291c5dafb9e7a0a7cb54c6fa94246cf7fc55e5e0eba4f6a4ecff876b46ce56652c9437df7ff410565f6773f892ffb3d3e825bb24967a8cc9a7eed478a64e808d9761536e24d748091f04a50f3df2c5f9cecb))))
(pk 8 26 0x1c56bcb7505846e6f66323dec0567f64b4a0cce2b1783302e6b4ef6af723cdf54820bc02410eeef36e77ef36b23c041ccf21f1709c5cc6caf876e3d40ce2e52f1f471fb0df5afcef2961451f52f249cba4552e71d7ee2eaf21ef8c0d1983337c9a07017a9299d5118bfde72e2878418782ddb88d3795b82537cc672f6c94781c08960d5878ad921882cdf59cd4e5cf4a33cc62347d48ce4094e10d9500609cfc46fa890dbcaa979c7cb1f71c1058c09acbe8894c37d21be336f33caeded8496590f36498bea90308c527d4bc93250eaeb8d929036381c0bd0bc60c3b9898ef201f4a4ac25f17e283bcb97cfa6f87643b3c198c194dc4129e4be80bd8e2497c25f37cdbc1f5858e7a6fa4ad6e241d4925cf49d397fa5ea5))))))))))))
(br 178
(br 73
(br 123
(br 151
(pk 8 43 0x2e8ba0f4726bf4aa5a5d4fd7062fd7c1129b8bc0e6facda60cd332a9a45f36b3996ece56349a7d244edd52fe8cc929edf87e1b807e51d954d5934fa692d8584fbe35eb9b1335773a052ea18b5df9e0e5ec719c0eccfedfbe40ef777b5c867786d10d9691d9d1f7a8ca536bbbeacb13d7d7672badd0ff0eafc42513466b3926b5d74420be22dbbc14c3bc90d459d55caa078799d4cc9aab9547738ad4b9abb757eea9760e497f4e2143f45ebc6b599a52567a45571dc8b834ce96b3492a0c58933965ace582559a66ab837ad3b8e5e9b4671bd11ad6c0a9a0dc12b65be56703e8bdb61d92914bb982bdd1ccbd41bf3aefaaeb3751dc6e4dfd34631a55a8d2aab7822293b7505b4ca6970fcfbec05d16740defc7)
(br 159
(pk 8 24 0x145471d14ca2152733e9ab2ec65177321ae83ba35e35c39cdc843924d27e6caf6b1a7fde45aafcf48aae3bf8fde7b3c9a88416ab9ee8a2e354f3db56c2327db591534f7ba35ef1af33dd9c734d3663d78911e528a8b9ac64c76a0b1aa7b744f362437e137c4d5f5f8cf9f968b644d6290d2c866ae2cb7c9f96b562d4f77e99942eeefb96499462698593c651747872afdbbbe4d2eb876a0c4d8e46d35ccdc7ce481c9ec382561652189b995fb54786fbcf6a441b5ba85)
(pk 9 31 0x3e813ff717a3f4c24d3c71afb147a6b74122ea6bbc8e3607068dc7d8a7f938fad181c1609ef6eb4958bfc1d2997d76cea4a3b7e8dc0ed726b74d63e98e4d54ef124d7e9e4b315676481d661f9c9de16bb4b8991da75f80f5e431ac6e4d2ce2688ca24afc9e431b884df36af6091903b4dfadd1ba5c12fd4bb2aeb244d473bcfa26d989e3ca393138debf09e6adfe3224f2377eb7576d303899748e3eb2c51ab77aed0c2fa6d795e1209cb4451bfe4fcee118e8acceab835926cb2931de44992ba63a3b742669d9e8945ff317946bc13c7afdab9b3ded6829418a5f21ac2b3f6ea887fa3de4e1dde6ae657f5e23839389850d6fdf6c248ff8ee3e992aaddb10d8427cfe3bfb629b3457cb9a4ad3515b0fa28e55ae692f53f43fe7eef678356bf48af6c748b06af8b7b0933ec5d53f557c91e662f34cd986bdd464a75528ac90cb61aa6bfca4289b2e35ce8d43cc51b1f63212974f61a19d2899d3e49b1b38d4f214c7af266afa27b2e9b130f)))
(br 139
(br 135
(pk 8 21 0x3fe3c16f1e470b75b64a68f719c072d9772cce79ce3ef8baeabe4832797dde2b13520dd999dea90ec7bef6869e2928d93d85c733139c930e32ff65b279a4d469eaf239f8ebc1ce4a97c9a93c6c4ed3d20c1a076790c383249e49d84b66aef6babc6c4c847592b62215fc8e5f611b4f898496d7672da4fba374c6d22120cf44c33b4ba6d77cf47d929ece3c9c22e8903)
(pk 9 28 0x2da74576e07955edd5674b4bb6fb68bae73d0179fb7f7b349a88538f49de4979ae7592a44e0e2e9bb97dd573883f632a4b29714ed039ff9d398b89d14d9fa861ea7ea64ba89d6d137e26fed783dfd03a69fba62da31e34d334f8e0ba9af4533e0d20cd47ea6e486adecb8d9e48e1ea67c2e73f50c454f442ecfed34c32e75ada8fc7289464bd47a6c4f4d5347d2de3d35738da5c99c5bce7a34aa4361cef79043657bce49a8f206ada239ebc70619cce2e8c9df0ce3bfe947886fbcd3526746da7d4f7b471338e35019de724b2b38d9fffa4ce973ae7538baaf67bbd99dfea279c25be366e4a445bcc9ef862c3b7ef90ce1514ccf4097aa3d820f577dec4b38681bce22f19b325a99299c7b452782550b9f2519ace8ba08d839c6cf2fe1ae20959a0b61d046aba5500e881e7b5e1f46c764327949ed75ba077545d8cdc632df0654af9174a1cf924f48b0990cec442f335eb3be427c91f587669abdccc99d1c70ca447659d92a49e64859abbe5d28afa2e82dd4cc6dc89))
(br 135
(br 114
(pk 8 27 0xf75223d5c8f72cbe4f5299b770d0efbe2d122ee7c250c82a61d83bfcbb611066e0d03ae8434f2677cbe0ea4aff13c381e3f7d991484b24f4a672c0f368499107fe0d0389b193e37dd0dca75c55e61df533ae72e90c651eef9eaeebc5f5d9b5d49a0f120bda704cbed7038c96c7ddaf92777caa6f9b1575d183732ab9d1e4377ded8bbba9cb03cc264265d3603f8907fc634f19922d05928cc26ba5b2226c27de6fa3c9c83844fecce93c4c9cba05ea48241c2793775e3)
(br 110
(pk 8 24 0x7200e6e3c8f59c1068990799cec5ec94d3586f9426b97c8d96d7c7b134dd897fdd23e7c3d4d0961af0dc0f6bace8b97ce4868226e664c883add136bd3f9e92abdab37dba917bbd9bb66599b135ab986ef4b46accbee41af09ad26a448e03e7d925b946e78fd9fa18418bbb9bf594dd923272d3ebb11d6f780fc4f7ce268dad8f72db7e829137612f93dc8e5af6b248321cd9256ac259fb45dc4766b39651cf339eea08217fb9355cdff9ff39dfac39e64f786ded42828647abc49384e6dec90cfe6b655db0acd6f8c22ffa72313d8bf244eeed199e994dc18ccc9fb39ee6a8188dce7de69cffbf3be9f4cc9876374f0dcdf77bfcd601d6d9bec5b8f4cc13ef7a43820dfd86f053a9)
(br 127
(pk 4 7 0xafe3d17719ef135a2f3e7be626bb)
(br 117
(pk 7 20 0x1db5b553d1b4cd9a5f4f7513c1c07c94d22dd7f055364c37df0aaf773ed8ba66ea66fb273da6b7711703cdcc42a935fdd3758c4f13d7db12a9a50c268f1db3d3549a366e83c1329fa313293272dbd0535418c795feb95ffb720edcefcf721)
(pk 9 41 0x3e4086eced8cec94c436cddb9267ff71bd67466ade1bf342ff5ce2c77f4ccca99b3442ceacebe3d4eeaa466af83fd924a6dd34e8188ac43836ee98f398cf237baab3a920dde757a7baf88479da12d22d8eab6ca67f3b0459edddb2c6cb36cdddfc5dd5bc0f1ac3bbbe2a1649edfc8de4e8ccf9cd4d576eb38e24f7f6339fafb3dccc10615ddd518acebea7622966baaedc0ee264488fa4eff5239f93484885de4929b74f60987416a71dfa4ac2361065b13e13c1b93186f4f94e68312132a1937d9ab7e6e4f13fc425ce5b64887ec6bf738dcb0681c65872730fbf38c9dbf21c24b67a55218359e6c6b9b0395fcfa788677f1aecf4c95b59e5148e60908f70942657a6f95653489ee7a54fe6de913b3d908860e1ae7cf7247a9eb3992b63d3db41c116c7bee3ea0feb8c3d434fe19162fafe7ae306d95aa0b4b5bbaa4f01cb546dc65b695cffe0c6e929d50390886e2cafd2dacc6fc31993ee7617b2ffee361b793cbe0789ea6e53f4d8f27cf5925b263da669109bd2df54166b5bb5c9c2ef7f14ceceaf7d250c4e75f109cb093c6c6f17)))))
(br 151
(br 110
(pk 8 28 0x3997f7309ed61a7e9f59f76a4e60d3cb3c58f781e52a74589e486cf45c9edd03cdf417b5f1cdacee6fdec776796819d6c8bbcd52acb162e7f019cb3ca8fb86bfe8eecde6dff18cde6162e53f253dce60dbbb38f452b6662ee7f09ecd629e3e2734d39c18df0e8060b99a8d2fb7ece83ebbdc6474ccbe82bbc1b4fe2fdcc9b7e43ca38e082dccec532fb5f0e32addd7b07d0c4764f77e173f734c0ec39e4760b6e82541444df7b67486a27b3e6e1b74fa932068beec5f29120d923b967ba6b35396971b8ca080fe33df9cf7c5cc8e35e746b4d1ad7f356138df727fc6b320a6b8b3ff467bcb9a1d78e33083c99fb9862ecf3d04a6ace90cb66ee2075d9acd80f7b3592e6d3fa5)
(pk 9 41 0x3aad489ca33260f6bacebfaec76ea9bfba965bb64e7be8e7d5336fe5b516fab38b6be73ccc6ea4bf877d62e75274ea2d8b9ed7e00fe62ee8cfab8c9fb8eed0bdae733b16e745b372fa22c2a66741c35abf55f9a66e3611bc1154f5ae888eded57ea0bc95f84c1f3f945ae3df8c85fcbb20cef281ee2076bace3b98cbee352dd4cd355f253337a8d6ebbf334dd87d95bce2b5767a073ae757f358b6f71e81ed60775798dde6e4d8d6729f1be1c6b1ee5d29eefd0fd76ce9adc75e3dd942de5669cf3616fd5e33babb6bb8859c4e7ece39d2bf32c2710b3bd54e7571be38653403c6ee6077eff56b4f287ec7193e83d66abf1dd66436be50398c7a0e9316cdc1ffc87a6c2c7aa43ba6692e74bb5f1dfbb058dccfe14ddb33be5fa9164d6eafe27058fcd19946bcf7329f716fd3cef35909ce1dca4bba2d6c2f96790c8e5b39bd39f7836674a2d28d416fdae0794bbdbba66f6e23f34b082cbe47759f55c4f4d1f4f7ee4fc9a69f1bab0e72c1af75795e3b7518fde2e1332dd7b3703))
(br 159
(br 125
(pk 7 26 0x8fafc24f41a4d7f96b7e9aa0cd1757b5c0c53cda17c51f4dd65e6a2cd324f25aef27daa668bb99ebabf5442c32423d233369f59cdb28bb75df3bfcdc89a06578c8ecf5a6fd37c9ac74663e9ae3baffd8f957f1b0efd353d699b6522c068bace9f737b05b74e5457403819bfca0d6b8625f639ca6a9ef341ad9f92eb9a9)
(pk 9 28 0x7fdd87fdda90cf15a06b1e65f2c3ad4f329922dccbdbbe99bd08e99fcdb26bbbdf823ff4cbda8ad23de93ee58f70865063db39efe633115690994d8a7e3c98654f32b965df177d67c767bf4f49af6afc2d171df8e63ad361367f748f1b5fd257124adb96d786957ebf8edbb90eb3b5c53edba36419ea2e3d4355f2a4aaf6fc43cc697190d1eab8359a3da26ad9ed332b7ccb8703934538e51afd2524a521db3febf067f6928e3812990663b7b6e7238d3c63e9c64a718f42f55f2adea0de32f9d8bf44236929a4bec2cd4f81e6f835a6f6e303b8ba81807b98fad893d7f09afa3ebd0bce794165113657eccc9a64b9a4aff717a726f95f3e4f9af4c8f522b1f969d77bf4af436535b76ca4a33e419a84de89f6ee4f620c4a33edf1e4a4d542ddcdf5f09e4dc6794d3d89b93f4cf7b1e3f67cd6ddd873cb0e984cbfcc037195f9ee6f6d392dd84e2e7f96b9fcd6ef479eb090cdf45da66c9f1bd672690edd4946d42791c787d825359e995d0c9c65d6ace59a7ba2513566f8ed5fbf4bae3398f2bc0d9447d15a3f7354944becad7292ddf9c66cf7f22bfbff319f8fde33ebde89))
(pk 9 29 0x4e3dafd68d9ffc6cd4943b2919c734de44956a5d572ab338686cdd8af6cd059b8eae5e64940c862d13949bfc66ad9ed31eaa90d5706f383d5df5539489d718348e791ba68d3527d0e20d57eb4068f454f9eb54d5669383667411bd571f4e3c920c9a91744b60dd370b9c6dd4b2793ff8bc5b9a78d9e615166703d9ad88da45ab0d86955d556f0e39f8dffa2ed138c0734c52ab577c91cf12718dbd1ce944d5e38e338d35fe3384aaeac7006aa69191f49ad6ec555d9fad8b9fd4534423bbd9ab6b1344d096be638ce35d28b5b56c58e2ee4a45a2eb1a2dcd5b9d9eb437afc23c4f9a859a5d14d7f6b13eb7bf4c3769a92a44b4755add6bf23c24cd5d35692a67445dff7b5e2bdabf45d5d8d68a0b4d949c929b2da3f8cd6d89e89e6a0338c12ae898776b1aeec35625e97fe6792777a6806df28a9177de51138e356e72f8ecb5cc4d76c252ef2765afc663339))))))
(br 59
(br 110
(br 125
(br 151
(pk 8 29 0x1bc1b0bdf0d8deca9f45470c44b820dffac26dc311b7a3d9981c6f9c81d04f7bc7ad40a6a917c8ab35fab47ae584f26ddc98ed8703b7eef97d099b14de452d5678b917728a8288bd9a3069054dece5a4a4b998961b0b9a269cb0312ca514a9f4ef7ea193f0fb14960a1f4dbbcb482d4e52ec96e90f8c076ea0d7879d19dfede742fadb344d055eef6740fcc37a66e326b248a4371b774fc5dba471df6b9b6f94985c82532f3579efb88e68cfa0577675c7859a59dc89b99e88e26b6035781)
(pk 8 32 0x7d7eb2bbd14d34e8bb9a335095e86829629998a724d49f976a7dc26a6dd0793643066cd4668ba3d76ddca7ee57e1c8be4a8436961f4993a0b0a5cd61b125de74b6fde334d3ef68226e127d48a93ed6c96744d4709072ede8546b1bfdb259acf26b7e263ea08554d426a4f719eb90de5942b8b7fd7cb09aa7eb34b92d420377969ec49e40ef723868b79e0deb69a7b7a01a9a4cd84fbde8cb25a97a7ef7fd092596a9e52ea11b3e83e93af06dab24b60750bf4e5878caf71a9b74286c360f01e2643106d33d55c8692ebe5233ede35645daec94cd490c9acf32d7956cd491648b93b12a624cc998b27d55ddf44baecd6f8b7766fcbf099c5d76cbae66a93b0f666af4f9adfa3467777be8999b27f5d38364d81e3e81d7c437257898181))
(br 152
(pk 8 29 0x1e4981bce972d0a378fdffd040bdef62a71a586ac9e11ab4920b583e9361dec1a0e65726ad05a7483359fb9cdf43df2362af66b4446de36f469ce06dd2ac03a2f68df7f9af3a3bcfa55fff4c36ebbfc59d31daae9702df5adc1d298a37fd5785edd7b9f13ffee71b04a59069e40e4f2983add7b0182b99ac55385832afe5a631add5951a7265abad85833e9be5b698df23393f5cd66da8b074ab676cc3cb0eba5dcc9c0efd417b390686dfba5a5bcf1566ad0406ff7b9ca1ecf61c9ded1eaf27bd)
(br 179
(pk 9 32 0x3971808051c031ebb1d81c3eb6853fe7c5173fee452666f2435606477bb6aec0e9fdd09e09a80aec6dee4c520237947f89af43ed088f1e0d2d587b3a4b008913adb28280231413605bb0fa0bb5ee010714b4c76abb3dce6aca5b7b91cf24364a5cf67f4e8147d26750be483466b31936ce5898176b4c868a97029e78cff054babb8bc22d42ddb48b6c4ab488cbfc99cdb69899930f4b8b79e297fb8d0f97be566055dbe53e8aa2f9c87fa7fe7426857a649eb3c8312269bf6099a98cca6297216fcf1abdd34fbf4e8bb61aa4eedc6c04a89f0a298793fb48bc62a726d268202f6be7e81768d7fd02396f20197674f6246dbd14938ec92536bb7e4f014d02b6bdc6f29edc91ed486dd022d3306a2edf8dfb0d50164950ac500c1379eee31b14d3ea7c07a38993e82e272c6f790de866c7fc02f59d3289af)
(br 89
(br 215
(pk 7 20 0x36dda901b34db675096c859604d4031e014547c3c6fee891dadd726d0143c984edf9f23e09336d0981eff1526b359e8bbbd79b5155e27cc093b7f8df034f89bcd3300d68067d0fa9f888553c4f72be9766b8abfddf94266d9a6f95f1e57812d95f9e4e5239938a1f67c373372c39ed26128b93a666f8f2da1aa4b52368f01a0a7d5e87fb)
(pk 9 25 0xaf2be1e01fd7b8d95e4d587b50df3e6492d061af9bcc6cb3811cb2620a5fe86dbe57a0b3e7c030fda6d2bd0bf8c05ba82ca2bf8ccfe714c38ed9300b697e39ccfee40adf00a700a94ffc95e42cb01132d587987bb45d1ef7d3219128bf3be764f1b24cc1edd074fdca26c5116ed941c797e9336b904c04db35873943dbe258982bdd49220a8794c79b40d557fb96da7768bcf91e578509abf981eca6f815c95e04caa53ee58cfe0f0759e0ab3935c685eedda6c3b4a8f36b8ebce6e49c6c99c3cdd1dafa261f49d0f6f9040933033216f8c72cd4cc1a5a07238faf94fb9f6a3c27a520c120636af43fd85a77ee9ffae0f6536ee271a790f6f8044a7d1443f9ce712f724768b745a93fc0f7203bdc8e6db755e8aff61dce9a16d09f4268b767b747da2ecc23a689edf397197e7f))
(br 215
(pk 7 22 0xfd35aec24966af7156561dbaf919fb79bd90f47e99b734729cf46bed273c96da6379a9ac4e7d14f6734781af3686c09be878aa3c6ffe99f2e8a51af46fbc9cd1ee5341ad6c2ac19a761e82134165020572c5bc9732eda999cd602d741445bbed3338bbfb86b13b2da0a1e4e0288b5f34e725bde664f9adea9)
(br 251
(pk 7 20 0x1174cced982e6073bf94b3fe99cdc815face96c9812c79cd5ed767b96478e72b383014da09e5bacd61dbe390293f6222b830241abde8059e2641b4d3f396ff06cf99e734d4ba1ece9ec513039349eedcf71759c2bdc3116a8119df7ccbbab93ed40b3336f19eeb2c5b8f28d417a7b87a9)
(pk 9 21 0x176efbf43b64d0f009b2701dfa2787c519ffe6b9f3f476e3c9f479cbf714e88ced4558a6b5c9d3e8b311572fc04da7d648993a3c999aa3c9c2a1e4cf880f988b2914c4ec5b4f30e82419aa664b55c99dc6058f4c50f276fa90162226537fb740bcdeee7fcb6125f40e79396f609e674fc51bc14d64fb514e6aec03ee3f59bb4179933acb12e9ada3ca3d7fc8521487813fe7c8336e94d635d65abde9b466752cf7a077180f11329ee69b6b2ce64d1dac1b75059eedd112ec1d9a18abfd95e0b571ab7c0282e323c1c2de7c87a900a730e6bba9a1eb3b8d1b149d81fec02055394abb685fc5579313c0f396494cc7d55c07cd29c5e178d3070145c6dcfdcca8f2ec2b9b909a2a3c7a1595baf714bfc7d139f73134f426bc7a8309a281ed747b34e487a90367dccafd320dc65b8db76e642f26361899ef56722d784e7fd85db6cfa971a1edd416fd58e9d)))))))
(br 114
(br 135
(pk 8 30 0xd95f358bfaed293f1e0723caf5f6336efd733f51fec03bba666bf137e55988bfd529ba99ed74797c86ea91c0e0eaed3361cd4a69cce80990c7a753e536fcdf61ddf4ccd46e1e77c739a47dbb03a665f6798d5708b1bd927627879ab5d488f2f8ca94f008cb5cd65d9ab7cc3aef7e5d8383b9fe217d1ded9ee7631773e7d21ecebdc1a189a8c18d9074df6fdae73cfa917d3cf6a64fbd69437ccd737da13190debee97de425ced28bed66db8a62ddca6eabbc27ba36f7ed3aa143c0efd388cfb1bed437ccf977dd84d0f4e27c243e3c13e3d4bb275237e3)
(br 125
(pk 8 25 0x4c77d5c777bf1554cbe0784d3d9e37b25d54526976f6bca12fb0e8cca44caa7bb4e3077be4567774335ac08076fb1ee6c809aba9d49b243bc25dfb2f8a53db5167c02af27c780e4f8129baa0798c9e8f138b84707415dc6ff73cbab259d137b02f03c60c96636d6f8675c4fd697cadcc62665f87d26eaa591dfe6b0ec48777634fe4db52256eff75426bc1b2a622739736baa19b44d76ef9479a2e129e3b676ee82696da4f33519b6c2f6ea44dfa1aeca5fbc625b8d3f096f891974d478a3c78609253d6ba7)
(pk 9 32 0x1ee757ea66c90edeca35f0f0445bc5ee75367563c4247e1695cc4b6899b5fa92dd809ece35e2bf0f05de7a497a8773e07edf89c147bdb8fb745077d5ba9f35bdbab76e638f0e6c6b21013abbeddb64a846f7eb9a1e7a5780c14ccdf27949d62edd1e9b1bfaf734143dc7b4bb411f806d16b9fcd27dff873a104cdf6a1698ecd5764fa2268b8db74f714df4784bbdfa03f36139a9cea7deed2af8971fa705175dbdbaa8a2123b8ad22b5896cf12c38760e5224b0fe323da9ede4dbcce3dd1177a6c7bee1cbe3af389e8fadd03b9bdcf23d212609754f70286134953caf2bf8d46b4af6dd6baf95ee3c27f96aedec9ff310ebca34966dbaf1824bed176acb25a6c393f5a7904ae77100dd8d8851eaf6b61ce8c2f5ee02fd3c97da5754d3275404b5872934e8a2bd8a59a6692e25edfacee11ab25a6034402e31936489694c8406bdad3cbfd064b0f146c3d257a20a69480b09bcd62696be47b252193dbac3b8cd74a619f0059d7b929e930ddd9c69f61e728f32fa7)))
(br 102
(br 119
(pk 8 26 0x4f89abf391bdbaef2a9ba2472f750a5ed323aaffef6cbbe70698e6c77ffa884a8b219b7792ecdd513caaefde0cc7aa3ee022acd7e8a62bbb80ff6cf912e72bf2bf1c1b770674fc4ce51cf76ed5d69b197164d325835b46de8b9c76556ea0ad6bc942951129f017392c92ffb5c12a2fd0159a5eeaa8d152c9452f2896879d169257bd31cc3c12d5b9cb6176cb41d7a3dafceaf1995ce7543ad35207ed52e4cfab8e0917e5b51074e354cc9d946af44bf6127b37bdc7be392899ef77325fab614e3ca266a8237b4602cd6fd5e075dff9076abf2a7f4709219fea49ab344a8a3d1f9252635feb8b2db99)
(br 113
(pk 8 25 0x57b46c253754afda8490d2e27a6b4a09c704a930a739718f67cb4be857bb1370b0e4fd7a6a8a60f18535a8b7d517fd7729280fe3365a91cb8d12fb0a053460505c6477fabded9d879fe0112526be48a402f746675b672e343d06359079cd1bd02ffb29af25096133ba7fa35960dcfe7a0ce0671570bfc24f4c96aa48615a502c3d252290f37c61d1b7094faec59d79cea4caf46dc61b721514538e295132d7e36f8e55ebce5156fb87a14c952b326b4d45c6bb197b9ff14d6d2a0c5cd1b4d5e4743ca6f7267de61b3495ae2d8a4e542da969b09e9abbdae023936f70d6a4f5ae631287824c91c634e053551638bfca21c101e43af14c521)
(br 111
(br 134
(pk 7 32 0x1bfca7a928daec153377d596edbcbed963656d5044eb11314eb904be5ae4a2cb27b128b5ce30626365251b356dfe7403dffdcd76697e470a6fe0a267b310bf314e21f7f8a04ead526413b7f1b5d8281c4cbe43668c97f894d597f69496e0c3bdf432ce8981b5f69fd9a7632072a9c85275783c3f)
(pk 9 27 0x55cd62595ffe43d6c5b3b17dde476dc4772148634b62f42627476645a293be1e16ffabb3d4f8d939190ad3e70fd139e8df3b1a7d5e32150f63a09ab1b77e8d92d32ca4816c19b6512a28d91eb92d915e6c4dbf1969eb8bf850c5337ea29cbb7b25aed3132f8f6bc25acd67193d0aef69d7eb25a626c74cd250709ce0502a3816e0dbf197e9cef74661432d5836fb2e63fb8367a15de7b521b7b4e7bdf89f1c038ef465a52ff827baf1e99122d7e9fad297779c828623495191322376d73f53e419c8b14119135d8670225fb7e0573a5c7643193d7b9ce1ca37dd197ccd35c4a6a97cd1a716c169dfdc74403d7c43c87ecb635d925a6a42affccc4c66a93b01fc67fc10345227ff84079b6b80f293db2a7ffdbe899b1ef8dbb7b5c179a3b062bc34b77e01fa316cfd117c07cfa8d3fc69d1a1bb2dae03cdbf468c1ea37db06f0cbda43b13ad32a899921e7465ce99569df26f632fd16f55d92a2cb2971d9ab9299d2bf5af757964597ada4326a5c49723f))
(pk 8 40 0xbf8db24a2dface9d56b39eecb40d2c4f2cd4ccdbf2b06437f97f87850213bce96c832aa45b67476d85a741d69a3359d9a69ad16f9cc698a6687a729a4a168dea55f98d25390ecb69294f28b6cebb612681d87a282177cf7f35822ddc9d84bf3e675df2633aff5287efc0a6b512ca1fc64965c17fa744c762dcb8e0283a549fca6da5f6d73d8ff52694e6abb6d36f3bb7084d8a49d61c767fe52194d5fc534a02b9d46b624bf6d73952f45a3febf8a4d7182d789aafc5fd771a78593f50de546aae8ba7c9f7bee14934e77bd7e3b2d8a5790a4a5503ce4c9842f908514a58179c87a7695336fd055e6492d5eb46c87bd27bbdae6af719122989d5f95296b93dee7a3f))))
(br 126
(br 112
(pk 8 22 0x79f71bbf522bbf76774dbf612676731f7705f8dd84a8edce91f60afb8b808fb83af68ba667b9dcf86ec26dad93e193b6a32fb9306ff7244ede8ff3710a2ec61ecf89b9b772da785b44c27d16f398c37d70b79cc8d5e74371cdaf3a4d7bbdaae5b6ddbbaac7d7ea7ef6acb616cb13a4d6b9ab678ec3a3db598de80ee50884b35e53d5dbdc87689999799575a2137726f65b73a4769ec10b5e9ccaa71aa2e4cd7c649e193b6bbbe830f)
(br 90
(pk 5 23 0x35668a8dc3f4889bf4b7b729c848c93f364b4cdf3d0561cc69f)
(br 100
(pk 9 34 0x1dfea1e7aa4b4fa2e7216ec2437c2254310ad9c7948cccd3c215ff07441e68f2999ac54de3242b684a892d6876f4138e5deee327eb34dbd515ea4fdfec2125da5c1f6d73aa662692f70bf5fcdb03bbe03a0dbb8116b80f3355cd7591320feb7d7b6725b3be6e3b444ea96b9faa4768f3ee1da0991a9eef38fcc3e96b1dfe917b84a7da6c919613d050cc0de17d96d873d69906370368a7d8e7b32f70664e6a262deb8b6a24e2679ea7b194f833357b89b58e655a7f6993b5d3e373d757beee7b27510c4dfef83c36c9dbb76b8283acd357bbdb489277e16269d10aaeb5fe7fc8904b448b5e93ec3ce2d8520bb702f73b581981c376b1363baa4309753df719dbf8dcb7ccf6fd259e984ecbf98c9626eb04bfebbddbb84db41c2ac721323f5761d90a44b7b4cd0a48efddb9cd062673ff36c6f94667efdf023c8038fee12750d6cb54f82ac1e3b0756ed3a80645e98f8412423f1eef9417fb35bb540e0d27e635afd673dc9906df8a9b7f44cfdde4da6ec39cd6cf712c969b0828db12cf6ab5b9d23b424e6b6b3814c9b708dd5f8dbff1af4c37419b71d05bff661279f5f)
(pk 8 33 0x92334c3ad3539751face5f4e2d8b8b608bf2fe5beceaf4f6ea6e0cb975093d03c2bed224f1e00a71bbd9331c2799b6ec359b862ea4936c5bda7a6373b9a2e6a87acebb137b8084443fab63efb739b6f7356131ba8d924b9a8b2c80a444b732d8706071bdee6a630119125f45c4cc39e61e43e57710f1912554cd76d1bd9e46f04f66b017a47efad6e7627ea34fd6ee7a5b76f21a8d3b4cc7d599b72afd8b64c60c5597e4e6a490a1d9e9e67c2a1d008a89a1ebb05731b98f5d9d))))
(br 134
(br 186
(pk 6 30 0x1e68957303906c921bf52ee77f848570b0ed2bbc65ae6dc736cc6828f351309c67da3d2ed731c3cf4cadb5e47b68527e9881)
(pk 9 31 0x23c1e6d8e12f6820ef476351289d0f5b75f43b1c6d11b35b4cdb73a08143cc912262042a255a1df6f39e5d95c86cbf6596768abc6ca84907eb8bf3d1bb0e5f7b81c1aaf15dad363805def6466efd18b765a8d2c94e9975cdfa23368b6e5ffbe698a2e4092df29258d2fc12860b129fd635ec725b46ae016ac163de79326883c0a7b9f110dd0f16e5579e4cbdf6741424f7fc2cf0f1683cf29705723b682329bbecb02699512f24c76a397a0a3b699a4b7d074432fd3863488dfcbeb76a8d5f1ad7744a2752eca29ab6437ae493db2ff8441bb6bdddea10c5bf18336d926b4437a3cdb59cd53319ca15491343c87a723de9ec2b5c73042740d587e3b6bb7a3325aedb2cd3becca146d3b6b4c40e650913039afdccbae6582043d53af0d6da827961c649da6ff02a1b1d950f72652a6e7e2d6508bcfc0eca766e322741db4c449ccaade4ebfa48a6caafff0b72fc436dc116ed535616e7bb566dd9effd75c19ae286d9d00fb6384a0f31c9bb544b81494e3908b0ebb6fa639d9adee6ad2b99b60967b7d32ce9eabdb4a34bf1f90f6386f149c143f631ee6eaf0939674fd1309f68793b4a6f8283712d3d14cc860a32126fb5dee49779565dd))
(br 121
(pk 5 13 0x1a3d1d8d6fc6caeca62456fb794c61f8aa5db2d11)
(br 94
(br 109
(pk 8 30 0xd6368aad12cdd11cad96fd6167a5c6c2a14b3e72186daaf45851d3e1b9ae29ab2a94d872a999a4b542d37cb0bf5a5738da7c1514879d01569b59d0fda6d62da590d84986e2635e7486645fc296ff9b4a14b20d92c3b4c86cf2db0abc4ea8f19fe5b4fabd34efabc1449a65b0537d9d21a0b4a9f4cc644dc68ac2732d96b9c254516bf4e390df6bd138d82856bda573a4acec3c2a16ebf0a4d2586f123225a8b25390f1b9eb3a2d8556f718ca4a51029ba4a9c4e8317d3a13a125b0536d9d48b9c1c7c93b5e2d8979d27267e626cf9b4fdafc6e124192c86a215edcdf6ff2f5)
(pk 9 39 0xb66b5fcd55ef7373acba661b9539d3c8bbbeacb6ba330fc5dd7f26578390d116ee1bccc21fb991e5b50628bbe72b5253ca85116b11cd8b65d9a392a35e71656dffcf286472d4d60750b25444b4a7bcf85b35278e76b8c5b2a50d78bba5d35799beeab4a074f8cdd8ca3586dd42aa9134e5dadff3694432af969b25d537d3f9d16487fa7a359cc143d8704bd33e6bf515d9456c6bc6414d30e5451c98781d23f339c1c5a5b3d34e881d0f92f55fd3e269c03ddf45ddb2ab15fd9a3b279596f707154449f2bfc9ae30ab9176dbb65b094d5415f611b6499c145d0f578a89f763aa9e2193ca10d94ddce6d94b83887c671e74d21ed7e79ff2bd344d3dd961779f706b42f9361e37b0e5373b9aecf55fa78a1a8995eda6eebcd9acf271559e19cdb42755b06227c61bdf8b6cefe857aff32a0d89dfd34af6d099b6ed8de1bf72bcab3a1272a16932c94df75587649eb0a1e9f5d85))
(br 174
(pk 0 0 0x0)
(br 64
(pk 7 27 0x45733c90c8f229b8cfba5cb5562bf8fd1a448f07b8d674248f0737c1baaf8c21abf3565acf03c52a9bee37687903c521a8d679be5558368d2ece84e123d3e556d0a2bdeb68fd0f0cabf2a0871eddd17281ece9be8285e0df2d1692a62bf8c8f5359e6ac3fd74f27757b)
(br 92
(pk 5 16 0xaff2bbe32d963b4f5db3c37d3d239a92817e54171c7938089a1ed77b75)
(br 90
(pk 9 31 0x33a6746e6c375e6bc5e296a88493819853dc648af4159d0937c729d179177c67497149dbebf4b7cc3d7357fba1e5aceb352551090527b388a4d25b0bf53e5b376959d43c5fb354455a70d84443cedc5dcc24df055f1eabd9d09512743d9ae34152537d8745d4c7ae34f91cc6e34df2db4a0a37271cc7dd9c6368e53396af6789bbed76ee9f51372a9e8bf318674a73bb71a9721792f3a87829bfb40757eef94c655e87a8a3caa0a126f80e9ca85dc6ec19850f7377cbe7aa29fe8c351337674c61aa3b6c2bb2a9e849be3b47abe084c8f6d0662c4832dbe42af7c6f761dbafe6733639d1cd3695f9abb61cb63612be6f9eeda373ed29b59a6da3db14ccdf61cb69f17fe48f367a39bb6fd842855a21ced534cc6cb6df9ec94e647d79cc10b745a6c961d223602f3c9be7237b5bf2a0577d3e5)
(pk 7 30 0x16fafb679ca8212f65b7a22c322db6f4bb5ba5e2338b7b3c865929d2ff572699555be8aaa67b0b7a7f2891f69ac9f2c6ad8539bafb9aefb5b2267d524e7df94b6f1682a8c444cea25e582c27b1aafebb36cbdbe75e7b2a0de2241d71277d32991b136780f9f156bc0e8c19612fbdb7e26bf83d8c889ec505b22d729924dcbe36545964737f2fa48bd2aeaa07ecb))))))))))))
(br 87
(br 126
(br 175
(pk 8 22 0x15d6d245c955fa3b7a63b59e6dad008cf328dcabb168513d7e01455dbfcfd91052a87f3e68f9c9ff71ef4693e044e3ccd28d8fc938bc37f7a21332688293a0a1e91b336243f6b9de4e24ef6afdfa7fe53c96f53a8f73736f32bfeb94062e850ddcc99eea2f275058f32a743da9ed15ee8f20ff81dea1ba68041e4f3df11cdec62794113750df7e7be10dff49f94ddc7e1375075386e4e08a62f6bf9ef1e4d0a6f)
(br 161
(pk 7 31 0x15353745cbe76e555961638e63390fccb04cbc59a03168dfda5eadfb46bb131c6f870aa78f9daa1379946f35ea1501bae99eef641ea873a9d5e724c918edaa379e526885b63cbdd92d371e10a997e4bad334e2e5f0187ec2820435f732813ccf9d5cd38b4c95d1dc3c7b732797d17710139625b34a9971f690e36cded322f9215c24c7a81d3e879dfc79d)
(br 123
(pk 7 27 0x1acff4c0e4d48a5e2de8aa359e26ab81ffe7f92cdcb276fce8de2dafc7663a187fe9b54790cdb7790e56e0d537b77fd0fb9201cd7fdbb95ba44f6d3373c90cd302c90fc67093c3e8538b4c7639263ea2e4f052b70fe1e3dbced)
(br 162
(pk 8 29 0xcbcc699ff713034ee73e736a5b6282655de38ba698f1958eb7a9c7841e5a41a03f71745b158e01fb5fcab1768b30e535dc8e4674ffb5fe259af53db1d3ec3766e7b89637e6c94fa28ecd580dd45ad1bfd8773b08ec07043a753ca703f5a45190282eac703a7cd61efd2c93512fb2d739fbf2dfa3d7698924cbae632ed381d3b4f8b609a8b540ccbb156f3bf873081dbf77cbe0e9ac3c4dd4e4286e3480fb89939930f2eb0accaa978b7806d5a8dd3)
(pk 9 30 0x73fb9cb2ef137caec0e0e89669d3756563a3dcd468dcdb598de3e7ab98351e65f6df97c6459754787eea8865e6fc313731ecccfb3bdb51bee143ffee1dff67c5dc91c7a80c968a4d55cba3b64a1ea2cb2d4ca348856ed38d577b6b31bd46aec6ec74780b25b4d5a8bc2657b0fc9f8a64efd170dc09b6e6e3611e52c37b38438e822e9355caa87a180e954770f2d356516f53ae99d63c5d374f99477e312f99c7b73a156db14065d1dd1e374f07e9dcb6deedeabb085fec5beb8bd469aab79863338b19a41d488c607fe1f89d87b299deae77327a7006c97ca1e799f108dcba3564bd575990ddf7190aef72d0dbb7c80f0f362f25f2ecac46f3e737d8ee0eeefbdbf27c0687b527c9ace7b2dce8a11761ecf01ffa8b675763b4793ce41bd97db624fce73e49ae1175ee0976f943f685)))))
(br 134
(pk 9 30 0x1b6e7990ec9466ade6ad57779bedd7b91cfd32bb353cb4ae710f281c0137c23d451203abca86e9c0b538171778dbd6561299e5ba2a075d9aaa99e4306b7eea9be6ac2e7038c8b44bfd7f3923aee1e00c9a281e43bd9e9b6e2c924b35958743ce2ca436781d42c943dcd572a8dc0b090fef1df97dc37157225b7c7cad3d0ab90341c87afb99abdc499241029e88491cc7e9fd19b9d872ff3540345a446c65fe7bf7c4ce207e74cf6332a704f300617bdc655eca65431dc53d899be3fc7098e7d850f451026e1dcaaed68573afd6952f56f28434020e016dc376ac8a0b7377a652ad2f786ea38704cf40fb8965a8e01b2b7c7cad778d8ee9136cd58576fd4bd5c376955e64f701b3d574ba840e87a0aeda5674558ef68663b3bce16bd21bbdceaa3d7b8dc2ed)
(br 114
(br 156
(pk 7 25 0xd7ab5fceedcd04d5924c1b8481ebe3d170fdaedd7122a09ea3daeef321ecb8670fd44f9f39fb3be6da53dde49f6f9d5ec640e9f1b13878d46ce20e9c7ba453d2ed7034fa431b73b4a6fed03cef04cb8130e3b5d8dc1f42ebcbe0781c0737fdcaf366fb1e289f46e045182365f5d8c81db5ee8fef233136eeaf192f81f746fb6e944f05f35d)
(pk 9 29 0xef9d0446e973e4ee37bd4bbdaa6f81c6c1ad343c0bc13c3d25d36b87edfb346cb26f9f4494cf386fee2ae7492b6c86451b1bd87411dbdbdded57c9eb7e24af5f0dded0570899d1be10987787931e2d749574098734e1ecd7ba7c8e376fd844c197105a7c08760edd0fe5c4102e6b83694be8b94cc2643f306bb00b7c17fed15393faa12cdc02f039bb0e8205816badff5b2df437c9756bcdf0dc1e8ba3caf3d45fdc7bec9cc227ef37e1e7b9746eaf125f37d412fac5fcc373deee7caf2bfe44b2644bec6e3dc28a4c6084fdcbe418f21fd45ddf83f9f03449f0a03cf6f4cda27b37778da0aec8e2fbab3e5c1b778a5c1a784b219b930be0f01faeba1345dbf6681ef677cf8db4ad756f2786e14be41454328d7906ae6ba2fcebb2886c2f028c9755707117a2198797c0ec203d1dceaded29fb3e1fb5c86044b48886d5be2eebc4cbb9f1b87e8b8d25f613d361bc50ddde040733ee37c3be17c13731aecbed2b9904bb5e360a059f217c500617990fcfbb42bcdcf5875a5d6b80fe24fe749f6d90be2860d54c38447dff))
(br 102
(br 121
(pk 7 20 0x2bfbbea26ce9c9a7fc0aec54bfd7e5f455a3caa9aa5bdd92c28a8f55d253915a27557e75329aa3fd6e98ea26b5c994d954eb4517bc2dd1925ff738da7346d593c4e5b2e4d2ceea6a8cd1e53039386ba37f8eebf97c6dde2a87ad356af7b4544a246a8600769a8aad7199dc23ff2a8fb90c9a2751063149a7b6ac86c236ef1365c4883153db7)
(pk 9 26 0x21a2934e4b49bed7698accf44d8a8baeabf1e991693448ba267a1504b32bd46bf0482f563cafc86454d0943c07aab295feea79760aa292b9ce5b416efa1e0e452182934f40e83de2bc2a7ecd2491f440b95f2efb5c9eedcedeedba2e93778c9cfb9ee124b2a9175d040f7fb4682b9c89ef78745c0b1eef77f8da51cebb59d163d1769a0a4acd76ef6a2caf93ca1e26ce80fb67ce7174a9a3b3093d77d3e5fd118a4322a3dc683ae32fb723cee9b05f8aa298b34ba269a552181eafcf5ce9ccd1a7be45faa654fabd7613bb9a6a20b29a62977e9e9e5ce130408bdc78173a05354ba3c259bc6354e43c14b5ee0e348141149514d0b5c9382c94af57e79274121b5bbdc9a67a92e27ef222f74fbd1562e7f682722a03f0e9f1357a2ad0cb5cecf6d191c76f7718a9ed5fb5c4abefe3909ff80f5a0b77c079b21b5d74cd377df938b65a55134e226fc1cafda69603ddfb4dbbe80f84ef9311ca90f28888dbff07b0946e980f22cb0925ac6b5c8603dab222aa263bce81))
(br 110
(br 156
(pk 8 29 0x57824295e0a7725acfe6ac3bf302dd917684bda8e735f0e449511c17fc7fbce985f6c42f38bee317ebcf587f704887ef5092fb112eccdb6d2bf9ccfff698317bcfe0590798ec0813a2cd59b62df3f09e8cd34e4b12fbcd1b4ecdfe0959bfe8d3e87d73bdc6f6c5fa7cd7829bafd4bd98dd0a8e02f23952cf340a2a5dd7a5f3c3791ffc020af48a71cbbce1229eca919c3d5e7b704afc3bbc534e158f2bc0b4e8dd8fa3ba45bfc2416f950abd3f23ff4797ac90aaf93c5372e6ef1921aaf3d47853d93cf54226afda30ddf185f9be4f77be41cdf55e7a2745fb9a85440e531da484b1517e4e284c562e614e135173247692cf6087d578137)
(br 141
(pk 8 21 0x115ecd77b8dc7b77d373a84d6ecf696cebb7308df68179fcb7eddc1992d1761298cb99ca4b4a1be1cb321c134cd3d7026def938863b8dcc2051e4e0a4cc2bb73a21330e5baccdfa1b77269aa233b7e43a23683c6cdc1887314529bdb0886d593c64438235e17ddbdd44dbdf2026d95b86ffe976492c240e6acb5706d190bd3f3cbb1f5ed05765bfd78cf1f6bc4c5fbf8dfa2018b97fbb10409a86aa709e2b6bbc7d03cdf61d769e219bfba730f)
(br 151
(pk 8 34 0x3628adf7452c3566a3431376b8562e63396e49ef7e9112e846477bca45b62dd30341c4b77a446798f25137f7145b632d7bb2081ed44b73433343cdc1e57a0e55b81ec38dd690c64caf44f0d72c13371941495227a1befcaf073290f9947460389b52e0eec03cb70e1a512ab201796890bd1d04d59c84b37436b813dcf7ca82df1e90cdbbdb412381f09ccf4872e28ad0d81466bb279be43614bc3ce6413465bb74dfa259a180f07ce9f225f3d29a57ba1ebb1cb5614bdae6143278a8500942f5660ce7941778da1e8a6ac3ce7b9cb3a87829beaf15699e4be1bcdc0ec20dfd092d382f6d735cd976835e69bbf94a34b3661aed33b239ab2dcd3356306c247079ca22972cacc9e168a7d)
(pk 9 27 0x3732bdc8eef0c5675e2a5fd341613567ba1817b34c1be9fb72778b1c911cf702df3dda8678982c7605eb40b74870f3fd66f7438827d971c8e61eaf7bbc802879d33dee97674b4db1b695cccfaf41353ca29383882ef02013e81d149cd79c5fcd81d5e8a6af6246d8e45b8caed1e82f6af1b7b759eb3d39282fc6e05f2bfbb7b46dd3c9a99fee6f8061ed6e7fe15d9b7279ab495e8793562a5faf0086ee7942655bf0793942f7bb1aee4c260f3579e57b5006b975ec28b938093478aa1857d9bf48b36d928f119e51f4d5b3c9f5e03ca987ce839ba6acb59586ae61ef1f2044873caf707a254789d5d94d8727b90555e1a4b1f4249dba7a8bb5e28a63e8050e09767a7966938493d044c1255be34fd93c8ec93d3504d7a2c3e89ae265f7785))))
(br 105
(pk 7 36 0x3778dbf2ab5068d688a7116c4b57f0fd8766bdb5d2587945bed2b9898c3d8c4f0b413d1babf01f953e3d0a29dd86a0a7ad2eea4aa2bb2fb7e32c29f73ea90f26119d9e079bed357e1f9e8ddbaf66d1ec701)
(br 94
(pk 8 28 0x76ca57e2acea8bab8ceb9453bb3b74f130dcecea45c4a68d265a2b6295fb2aa84c1e57e14df37edf9b8ec1d0f13613b72aade59dd945e84c6a847070971935313d0a59947ad658772e130eeadf47345aeb9d0dcc8eb45ee3bbf585b15d90c9b4201e8af99d92b9c2fd5f9345a6f17d8a3ecafe29349ebb7196c101e0dc9d6680e145f86e5dca613b055bfd86a93dbbb297dbf24aedc80e5f0fdbf36d28433bb7eea2ad8aed25394d5133c8dbee9882c9e122a536fe882794dc73046d07b8c764f4d53544a4959c76ddecf6fd057c262fed71bd9b44d5969ab446c9a7a12bb41af09996229f934f4bf147277dfae70794d355d465fe0b21c6dbf0da6848660bd8a83f3)
(br 174
(pk 0 0 0x0)
(br 70
(pk 7 27 0x65064dd5ec76fc1b3cb8d1ea2c72d8aabfb6e37ca1e85737d8759d3eca5dc87c15581ecf68d9a2636e0e953347eb060a92857f9a2795bf3564d298c862cf41392be3f9a7ba80873ca0fd7)
(pk 9 34 0x255ec75fc750b48876ca212abae6bebbe52dbc75ca3bb8d8e372f98ddec2df8aac5e8f61d171b2ade82bb35f5de5771b245bbd467c327512d7015c13458b7357f318d92cc459e2639896bb82e286f3496560c7751ad7758d6502c1e8ad77a6d137eb7dca3e9a7f372b2c3ae70fc279b3c9ac257bd1b04c7a440cf5dc03f2a3fdc3b721fbfcd1f766f85b2e439675c7451e6fa446ebb1b888c851f763c7c2f34b19a09443757858fa92a09e59d66b6cf84d328f1b1d59fbb3f5775e196567d5c4d3e86d3761d5fdba59965770dabdcc986407362423a5b0e1254bf8c96a3c2777aee2ec25e5971cbb1b653e44f18314f934f5fae6ca26bb83142fe671c1ad325a8a62f6d1f5fa4d1d82c4cbb7acd6bb9540f37c110fce46e1e9e19047322fd7b98674cf5bf150753cb6f34fe7d1333a5aaf238faabdd8269e17148bec0f6b9be8b9b455d50f09e3b9026169e110fd4c3b03bbd8f4177a1e360897cafcf4777b9f17ecdcd84ea9bb2859ef69be2631f7daee307682c2637577c7bd90bc9e251711f5f83c7b9ee69f97c4f5332d98764ddf25f5dc9d4a85))))))))))
(br 66
(br 139
(br 110
(pk 9 26 0x7d36214c3a7b7e5a329f06717c6f813ca8a2ee3009330e76d2f1be19cbfcff7c27062122fa751f65621902a4a23ebf4248e796ee12aeef81872144e3c51bfa7c383ddc2a2b11b6ec94da1889c0aec67062e416e23237ce56745d875aa3b68884bbe38f098414b4e5c6c3be462dfbbe2a1271d1f6444df0c427df021f4314fbfe4a5161dd1bd3a77bfd449612dd7a239de0d360753b4cc3cf86f8c36c678f0df11771ae051e01ff1ead6d16d10aa2e7a9a011f58544f2efbbf8c03c429ad37c1522ab91ddf16556d3fb3c0cfd77a18549ab3fb8d3e9e9793028b51fc5c647a4848fac3b74ec5fc763e9315196d20d12a1780d316b93e2ac9512fc5cdf5200d695771857169be4a3b4bfb5d49af17164a4ec3ebfe5e1342a39c62a863c98cf1ee7d9dcef1efeb6a459aab8ecdf2d810b73e933569161f4a9e4964f0961cfd27a68be8627eebde942a1f51e9a71f179ca7cf4a5a82fad495840b3afd27b75fe1f78c65ed661bcf219c69a196eee3ce28f1893daf)
(br 135
(pk 7 25 0x328f4948ef92159c3b249cf11558c7a7ca38fab36b85b7e12484c77f1a7a85be24fdf0049a7eadebf89d7524e7806df39dd55eff2d8fa127907299ab744eaf6fc2492f5755ed1e5f377096d7f39e33bcb603599ea84c69f6e8c9a9e769ba549e7f82cf5ba9a1dbdb19c3142f075173ddfc9232ade9100788ec65ce97a2eea3eb1b5cd454df27a9)
(br 90
(pk 5 14 0x3c8939512f8b424bfc60ea4afd1b4ed7135eb3add29)
(br 162
(pk 2 1 0x2d3)
(pk 9 30 0xc912f4ea85e834eff7b9d69ab2d8121a882498c1f819dd69a90cb6d773a9009af513b7c755b3e17f4e4ece3dfe9c79cecefa88c838967b01ffbc869392ab096d3ba82cd5ce3b6d362706a4496bfa68a4040fd84d2066a6fa7e31fb1b59ddf4e5f24bc5ae72495ff8ca27bba71d78a87ce99e59ab5bf4c5eead3ac26ac91909f8a3b9c027673ac96f1c7b3db359205bb97d69cb9cb647139eb8dcea3c4d48be94d351c70381ffb639cb9c1af206cf8066c212aaf00d47a8f4ec2df53d152feee1cefb1ce43be21c198dde03837252b522245496e0fc640ceff79dc3b7b2a293d8187427f61631e946103719b28b00d167807c64d219ed48a4a9ab8572aecfaf13948aafe72d41df8dde6acbe0b2193493ba13a84f2720ce5208b51ad1ea247f810ee4297a178d959bbdc686a83a3b37d5bdbbb5d1729b7e6a009b6590b7e33babcd486360ff68189d24dd334cd97f17b59f500d25753563accc9c4a87be2b3b0eef9dc313537c0317157563acd4802a522929ab1d5eb338a745c646c555bdde53136bdff3a042e334d3ff9548ee7515ad738dfc275adb9ced58f42c3b9e97dae9f3561219d9a61a4d158f)))))
(br 127
(br 110
(pk 9 31 0x51e6260be4f77377dd3236432760183bc57f09c79bf6eec2124b36d3f4f899b06cf15fc082da2b5407e31771dbbefd338317c6213017e947086276cdb1922286cd0fa0a9f56a82bf4b4d7b728dff31c6c3a7e226c4dc6daa6b92561e3668a89a8b680e784cdf816121cf20980af950c4da64a64fd9cddfbe8f090b12dccdbb248e25ff829a8d78d84794355cda9a26953fff4d61561127717c37f215cadd6d1d8ffd301db64b679341437dac24c4d68ecc1db8bcfaf20decd9e8627e4db49a8e0121e747f91c025b829e59e4e7c246b1acdd7f7b8fa0cc35404021618b087d2a3cb253e0701df90e618f06e792f9b1dd26cabf81d68b73a13c3876e35fc1d278aaae4329b29e789348f1345cb3259d796e82bf5b117cee67ad289db4c4769f32d9cddd735ed1b849456715c2159aa01f777e0397c0cca3136dfdfe0535b9dfe12c23b69aa18b4c578854dd6af0e6eb3dc57f517fa68cd2fd104bc67a205f978c0ce714d363357ccfb06e0253a24347a220b711692d46b0ee2d593dfe4d191b09051440b757f7f8dc1d196b3cbdbd)
(br 114
(pk 7 25 0x10bc26168e3773a4a05eeaab78f63d8d3109eb817b99d1e931ba1836141dd403ec73e690e2e45d877b1f84767b4cf499909f36e81b26d75f6ee1fb9bda2e6764a679975611bf19859d2d7512668bec6f6e37bb5dd310d556f6b87e7bc399d36437dd6173a23d4d)
(pk 9 38 0x2191dcf6621e789f1e5a27cfb099421b2d9b3d3fbbec02f3d7e3dd7fbf2bfc27bd325a2e072d3677c5fcbc65999fba54efb7e5327a3c797b375ecc63b79a8f6b90e0c4dd87ca9aa2abfd11ce89b4a8fc077b258a9bb9e24a39d23c0c63ded257fb0f54f2c389f95e8d266b768519829b667064355dfa3ebfc64a3596f70eed62ee513be967955176cefab2debaa2d8fe677d1fdb8e5af91e6f2843dd2a57fbb98d7f2a7f318a83acf0b0f42c0e915fcf2c3829db3a4c0984f9e56fce63f59c0e82bb0ecf190933e3dce369159b8cb3374f7bc70dc05a89ba6ab7ee71b09155442568f2f4e71980f5bcdfe1f747b1ecef51e87e2c59e0402ff2ab9c5f366b3d298a9af1e7931b1c640ef61fb0e66d1095fd9d2103a530cb1ffe445bf617ba9a2f3ed189f45f2da0fd473a0fc9acca205e2c41d61c3f45c648454a25169a25ba3d1f2be05ed3ea212161a82e8817eeff1959e38078c2df6f22692cf5c61bfdfaf1)))
(br 133
(br 135
(pk 8 33 0x1c548d956f3fdbecf36caa134313ace84d4c9213371854b88ed87bfbaa718f7f8eeef039add5524e696fd9d1f486ade0cc8e0e94d7f61caa3637323dcd65b26162ea786a3b8f238ddaf5f84c7ffb1f46e4f526f94c1647219562e14f11da688f5a6d5d71720ecbfb55fb3bba3db37fc86da612eeef8fa5a6bca7116d7e4dea36dfec9679553f69d34bbd9d0dbd2d7552516dcb1ee69bf13f91ea18037bb42bff96b4711f08a2d74fa197101f381)
(pk 8 29 0x3bca4d58c862cd0fdec06afc86e2e7649547629ce9f2d96cf7e949c7fd85deb3494525577e573bd75024f245ac0b343f57e0ec0bd2191ca601e2e72a82dba175ac0c9e35cfa916095ba3236cd372f805a75bacf509b656e527a41a45b347d2797d67037e6885d0384e7ea2dc726ed0fa51ead4e27102eface536ba2e4f17cdbd80c498dc0a22b384fd8c8d85b457f1b834836b0dbdf7c7a5ad5741fb258f5d044d2a2bf8ba6e0745dbe3d1f9ef74370136b586faee306365df35714784d7dd51b0fc0c6a3761c71ebd8b7880fa84dec35e6898159c5a6c36d46b8e4f756e8dcb572fb9d46e2eec380cbadf934a50e674f6377fd5d190c584da6ce59ec5c8ba6bfd8ef23d00d6a4a07778fa3734d923e96aea7))
(br 121
(pk 8 25 0xef29ff10b0e916fdc63bcaa476c6ddedf8706045b98724e58bb8ac5a51243876cad452f253732789ee637a4a3b1f4e5df61c0edface1f4d8526af225f36fce4168cd674e7f8fa649a24acecf32a71cfb324343b12f2f302c7d3624c2c98f1846d944abf714669281c7d023291d22720d77b3cd5bc8e7fdb654355266f15a653730e337d89388fd1e36ef89997a9947b12a44d648f4f59c8f5304fd97cebbb84c3359c266ac665559ef4e9c46b956a9d54c32ddd3c6b115a388921024d43159c8eb54d19cf9792665eaf6efacc2c3b5177dd5eceaa4dc0661fa975131b318253dbe1314eb25cc5b8913f289e6eefbdb9f709f94a4f732ef71b3a51e62df6530c90b7e2da8accf2eae4ca016746746217793c17c4f7c2035e4aed)
(br 109
(br 123
(pk 9 34 0x9a8b46fd7c884355ac25fef6d2243b4dbbb5c3f61c9d8426879d5fc0abf88545c89f5dc1be794dd054d1ab02053706e4e8edcce40ab35f8c9656b617e82b3c9aea4e26ff0157ebf838fa1afcd116747f8551a1235bc90cb3e4946f31af3a0c5c70ebf955bc91713cb35cc1d109d86f45da7f59c0ee6d73999768dd84e26f0156f37d174d55f05ddc717f103b9a715634787732dbc057cdf45dd54d5698e797fc422f9bb8d03ab7a2508995cc9d39f50efbe68e3cceefc4d49d42c4e6c5c6bdc72244e86c26b0a37cfa218fb662f88335ec7998566c38774373f8dd9d077c847b37c92c59599f49fa19ab03bcc61cfab3fd5c184eb2c5bcf2cf9fd9d6bed3fd84df6684b5b81c5db1f47ffe8fa4364a17849dc266e188dbfab6aa331b545dd87347c4245db733ac5be90c7d2fe5fbdcbf9e4860d3376aac441d9da60c45dc1f2af9b11bbdd844b3b9ac4df177136fdb75cc38db38b6c6646dbddbb09bebe3b69aa2636e2edf86a8314e6f01fbe45e251adf8b5ced48a4378e48ba96b1b67d2687d4b12f99bbbf7959c4b36f3a1209ab8794b3bb0d15d)
(br 135
(pk 9 37 0x37daeff7390dee473c994c5b497d9e13ff340e6338eefe6b9b7314f7c5fdd5d75587298a788b58c164fafd063ae5a2ee6b52e73491c20f62c220fbe366937835476d8c7eeb9d99bb58718ce3bb88ec5ddceff2d52d2c5c668ed9d53bace99fcb5eee752d3ac383954a6dd73ca2cf68598484e6b3617261156b2a2cdf31afe98a22ff48b5dc76369aae65a0b396eb3ca75f81659b901f74c6ca6b0a463fa3b66e35d486ab0ea2d3f35955b55bcc653039beea8db89ae36e2dab2ce81832cd1776ee9aa9880cbe5a8ba914e782c083710cb6a462720c4091c18f3b33a7e00f080968d9bda51173b6770def206b5b9a7117529aa6b012ab694ddf57e7ff1058dc06dd33798776163337dcb5877a1427744a2ee6b52ddc16d28179e293738d994c375d1ef314818f4c3d9ee967d70effa014ff273006771757f69929c754ed0cefc2f1754c3bcc44edf06fdde7f17c222ecb2c02f5dd7700da4da6e6ba69df022fb199d2157e13aebe4f55bcb5aea4377f14c5c5d3773a0301dceb1f1168315d6eb8b91feb40090ad393566956f59baaf4b643268faf70b266e8d27f96d7e0b0884faa71965b5dd9d0dcc6a4afdc417f5)
(pk 8 29 0x39ddfbe5b2703a8babd45dc396f9ea7cec48300dfcbe312bf17d492c7d370dce39d263d292b10166ed602da55fb7ebf883a257ee4a61f97c4c9f98c597cc76dbeacee2cd1bae9cc0cdd270199548f26eea9eed6655f39ae84cd8d3bf3217498631e0fc16423973713b85535ad656c46c966adccd2e7d28421ba901b9cba7a8f1bc214b62e33621b9d0fc1672e2c39348885eed6370107d268e69a1b3ce6b6e70d3abac96fdeec3be49d13f41bfeefd0601c269d3580371e33ba8bbef2097a746d85f2917e94a4596dbbbdc99e5876fc6405e9660252a2d7713c8df28e627fa85e02f961ce795ae791f74a5171131961faed)))
(br 103
(br 123
(pk 8 26 0x6e92ef038ca8b2196d59f8c18d96747d0561c05dd397b5bb93d7f2f89eda692196d92d31304584be73306370b024679e53bf899d026ebbebfb7cf738b685db02cabe323c82b886637d0c7677f74ca16d713a7861f69dd859d4fc14311db5c1c79694870387dd37fb3c18adbdccfc2134e0221e75253b61257cda0ed290ece96cd6ff274459e1d35dde0e90c49b40e4f2757412afd9d0593c7d7faa9b59d7121)
(br 119
(pk 6 11 0x390df9f5539b99a0e5b0349ee87e3c93b2f10dc33bbbf1c78cb72524a12ce81e996c7d778aa1ac3a3d926d80c79dbb1)
(br 135
(pk 8 27 0x1ad9e21b9d74c62ead9a746bc9022eee931e21336a0cefe9def1ae047d09738028fb4d2eefc8bb66695baf45d8b8865571a71b4be3e43a4e3b64c5fc675d10876cecd632c3954c66e6790d0ae6fb3a553d0393b2708068708e03a18da3b5f3483acd239b7c60649175eacd7f6a6790d8ce9e6122e044eacedd1db6baef7c18e339a8ec11192fb0eb1a692a93dc49f28832d9e90c420e90ee2276ac393c0bcb1e1c409e67e015a6acae32789b90ed8663d92262ea72dbd87074c672e29a3341d23c78ec4d9e714eddafc1af690e8ba3c933f6fc864d1b862d8a4a718d7b48e196ae7dd5fcdd7259d7e335a90ff21df26e7445de6a4e73ba0b63381789d47afe7a4fca13210ec4d940f3)
(pk 8 27 0x1926a8b82dbb9c9b81bd7409ac06f437afc9a07009bf072df334b9a47698f4d4ee4de833738fa0777bb76b1e96e0d1bbcd9e0d16e3e9bb9d5a6edae86b35e66f03bf3268ed361c0219e7c6015f34bbf01a05deab156590dc6f70c59d3d35733706e96abb8884776949adf81db13580d6cf901bdcaaddce5c4199ac0e6af3b4afc42265a0d61c8ee25d2d90ed364b19c770c5666ff4a059755f8bbeecd699b8f5b71e3c9e84bdcd51f845d1e90a7))))
(br 91
(pk 9 32 0xdd75752939efb5cc68cd7f359773757c7d038dd84ea3703b5d7f2194853fca807177717834d3ccf272373357f6b81e88f7e6861af9f18a276c8647719e81ebf05754dabee58efffeeec9399cb35b8c7d21b775b3fddfd33342cda3b9aeacb75494a66b7a371ad7d84e65477f9853969b77059961c2dddc07e6043ce33969df719aed35bdd87710c42a0b6b97701c5dcdbdf36c079886ef85285ccc8796996e23a5906a173356747796ef4b6abbfcd6e361713b8070fa5dcab25ee7ae31b856b2c04ddc330a85008772a6549b4292aef2affece9dc8e4b2e88a4a7f01dcd0c6bc5e35f75f0a8772ee023761dcae9b4d3025f2daae6b58d353490ce3ddd292cd60ac3b4a8cc554583a5fb1a6a02f35ad322fde0728be35b5b2afce3fed705809ac5aeed3f8fa85eaa154175b80bf46913924a7a35bf4965b3ddaf731a99ce0f5c1d154f369b59affc677b8a428c90cf405ce0c03c60397738bf74038700e9403df39750443f57e4f45dbe13cdcbe9c13defbb08ab4c9c43372aabf758f)
(pk 9 26 0x337a81bb88c57f7a34b342b8cf7d376e59f0810dc2cc3b5009922fa52f814218103835c6a2eab632f72af30336bbaa1f96be4d407b38f4dc776ef176b946992933709850c32d5dea2f95d017996aaf954d2f1388df0e79148cbaa533c87d8b82faed1456cd2432d39277794c65a66af77571c788bbde6d28348eab9ef663d5a6b39dae273e37c9674eea9bed327e0eef36d13ae1f74522aed4f1ae040621f6cebe075d044c3fb8bed8b57545d321fa92982c9dd443e669ee8756fd9e8987ddc5d01d7ea95b7b87e5305b75c4b3432cd1c72e88b54bad301ce9876bbc869fd75228b87eaba96eb7dd76945b5870169aa85d025b8f03124ace1fa3f98bea5c4df64b4d874f2a0631e6d73ea7e94ace04b39939af9459bee7566b8f0e71bab9fc8e7d41539d74d86bf))))))))
(br 94
(br 119
(pk 9 27 0x10f10fa3522bb7c8defd5b3d2d0de9cefa1abc4e4bab89ad4cda1388d5a6bc89c5a11d334c868baed3ec3c11cbaa4fd54df2ded191b795eb3c4dc39ab0decb131941069bb8503bf4caf205657fa3a4471a713e4b9ca6738513324c822da4fcf511ca555a32f1960d96bf356556d2ad640b712cbb648e88b0e32b1a379552243652ae5c4fcab94ec6d6a260a06d27f9e8d56b62431c6ff69bf4b4df69e71abc92d073ab338cefce946ff92dee2671657a738273852dc94711aa771b3d575aade2d878d41c354e2417787b5661eed3e7b96c532b8bd9ab378260996bc2626f5df3f4662a795db7757ab798dae8887e128ad9698a6aa0b7e07e6270312c55ca0c7d81d05cc9c2482df12ecf3b44127b838e67e7eaca6a8bf0da496c49820ae31fbecb697352a04492988c94d46957fc39ddd0544aa07e60392628165dce7ae1de6d253aec22e4d4daeafdbf1b0c4764e3927bb2ec9faa396bf6e754abbb976e0ea2ad1382e221b6f8b6f61729bf27754b6a22ee1b73ca188cabd87411db95f66693853349dbe7babc1ceac5274820610d2d044be3097cbfc0e0adb9d37)
(br 117
(br 81
(pk 7 23 0x509a9f267a9d7b771a9b9e6bc316b91c6fbf3da1d1282c37721bd9c5d8277cd9ee69324e971a50959eb30a2b77ffe8d79d1bfa2cf1dda577954865f20fcbf4484e179c57edb515b15b86bcd6dbe492997b8d615fa432cdf25a8aefe702aded)
(pk 9 26 0x1f276e5d432d679e5fe4d1b7a4f1bdd8318ba099524be393d0a050d4dc15dcd506f7676c41a5c2476b391dd6ca090d175db29eb639a1e594b5b2dcb3b4432af8d996edfe5fd741653278cf125d248dc9e43f7cdbdee4a8e35ded3534991c96d0454f77e152da72bf6d8aaf0ddee7b0a509dc9c3ba6817659ef3f5b540620dee19a16978c5a6927e5689c67912e8abf553de7414db615fab6258bbee8614f288714d6cd77bfcf734a68c9b636d296c9dfa557a4947769562f09ad75620672ae9eb61903218b7b17b87e35e7542691eeced8bcbb99d452eaf85df6d96ab9c9249f44366e359b65ae66a79c8ce51cb3d05278347a0ad6977eab7b4a1f9b2c15424f4c43bef97f3a57e65de3d364ba18f56c3282b93c3f031baaed3b6f1ea7b8d0c45327e50bb992f9c6924bbfe77c3b992f81b659fe0335a2e6957ed976d556f134d9b4f5b2c6efd0556f01bfd5426d09a5fe8bab7a331777eddd793))
(br 114
(pk 8 23 0x2bc83df20ae6c4fdaf60253f8db4e35c1857f86feee2bb02fb3df4c71a7a6991ac9b3e13c1d39774437275f1efdf43dbe091fb5c77f682d28330955d0f28f1b0e0df1f7d17190f3c69f24a146e4c05d7ff119d13d77c774d0289b9d8717e32cd4e5d99e9e0b5e27c293af88605e793dcdcf771a7e470a12678d50ebca37fcd74d27075d3dc470a82239b87e5f0eeba6b092a9d57a4e0fe7cf627e9fcf5d37f04f6d25f0d75e243f7127a2b41df6a8bbe0cf1b7e15de07fb11dddf61dded3a7aa34bec2ff059f3528b8cde4fe9814dc25c3d0c9282a8b9da69c4b8b9d)
(br 112
(pk 8 25 0xef3cb8c2a10caed30f195f9b837afdc6ce9eb0e4d4f17ff70f0aadf54eac1329749ec3abeece3d28ba718aa78af8b946ede84ff7ca2ec3ddb8879d4c4bb5ffd8cfb837fad0aaf8574a4c5ded0dcf7dcd619afdfb3eafde48b9bbd94e96b0a08c9ab1dc2ea8a87deae7bf788bfba38b5a4bbe72d855ac2f9b97457fcb83ce95ee3123fd4d2e123b6cb1753d05ce9f4d055374a1a73a2f89878388e5b09718ade4c129a86bb135e96baa259ed138e2298abf73a7)
(br 139
(pk 6 24 0x135445d0ee3be7fb6993f474d0eeb64f174b6862eed136cdde2df6e27e7959ae93cb2c2e25509a2af2891dfed4644dd29441dd504e74a897c67a9f)
(br 137
(pk 1 0 0x43)
(br 91
(pk 8 27 0x12f3c875e6ddfa5d93fdcdf0535c9e547ed79ea69c8b641d1039adfa5b362155f95174bb815344b436136bd1762e2ea8fbfb13ff631a2ee98332a8db6586e17fe1be0e644b2dd6f0bf49710dc0ad10d1dd42d7495f2d6367a9159b0bf4865d7fe742bde29bff2944d65b27cf8b6ef2d174b74cd3a24367464a64f3524ace7a9f4e3dc96ba4f34a337e8c95f95b52e72ef0dc2ab7b3ad96557127e3)
(pk 9 39 0xaffdb6591dfab33559c6eec0dbe768fb091ab790660d7ee378ee47097f90cf2c3ecdd66c91b0dbeb2cceabfe26a5dadace492a5feb7854596dd70668b966db0aa7f9e67aa924a6dfb8852bfc393c2895f6365b36b58179879f0debf0dd0d672786ffe1f84b88384cff5face6a5b2aadec3924adeea87edfb3d67248ded7127a7d7ca24fe31b7d9935ca3b608ff5996cd7ec07a2274d5f249194d06e1b75fc76e36891d74d2822efe9ac9fa69545abfe6dd960e3de7857387b5d7e8ae789175b4c946b78653c5d360dc1c37f75db9dc6335fa2e09e35e718d74f83edef174ea9675fa336cb676ec9e4d717a3cfb25b65a8d679577379066ac796dc8756f21a5ca29a7bd761d925b7e9535ffc5ad437c2e20ad9b9c289aa2f91213bde6d9f0bfe794d76299872ad766aebf42a17d857fd4239fca86f4585fa18ed352eddf4f862cd092f82e502c5cbf8dcdb8fb95fa8bd0dece1befc4ff6c134d249ee372055b2c1ce45dc9aff01d75c517f65f61c65049eef3d57e490ccfabc2c26987fc5ba623b590c6ac498d45cece8cfb2ed45354b249651774c860727abf5b59c079f41353d71a7))))))))
(br 110
(br 126
(br 84
(pk 6 32 0xf6f2a7cdb9adde127b188334667bf7016ee0588b0e2a8793560dfece94ea7eabb3fb64f5149272efa2571)
(br 194
(pk 6 20 0x69fc2adf45c1d4f2adc684bdb6a5b8d571bdde35ad2697c246cbdc19b9c056dec39cb2bfd11)
(pk 9 33 0x1db2b41bc2c14fb8b8d69acedb11fd0973a6aa330a6a3d85653716ca81539ec1d6d4467c4bd364814549f7e270338deedb17a20ede620c44be0e69d9c0a347fab3b9eedb7b6f0b6096483469b20992da704253cff7236cb6a23871b5112ca0e6721d573d27c52fc59e8c9ae7f5836fcf4259e97898abff67413468ab9f04a7e100bfec3b6dd938dec92fa8b69810fff6ca889ea2535b9936ec98b94d503a4f1888897f9ac90661cfbb39ee3c4fbd97ec20cd92e347a2573df8bef6df851fbfeca0739649332bdc53fc0925c7dc1b6f48214f7b5dbb8d0d54d54662a4462acedf8d92797e72e28b8ceff9ff4693ce4634924c26047bff0918344ae28bb7e02559256745076a9a8cd8893f261e3ff7e6dc3a3cdfcf8338d94c492c976e87977df731260ace9aa3797682e49e6502d32d90be62cbda19c5587455bf05b261aac285e5f066e70384c2c17b8a99315c5c6a7957d3d6e176a2d112eec969fd3545519a7e18945a239a4d0141d1a2893fed33e89edae62af65b780ab46eef7361718ab9cb628ddac9733e855ac4bdedddb7e2a26db6f14fee7f16e30685ee7ee1d03a9239d3fb6f13f8d01653b)))
(br 156
(pk 9 26 0x1469469e8e53a1e61c09be5f8c1a25248eca75dedba7eff2986a82b7ef64e53a8f73578068c100a22916bbb7df49fc5c53e27ac4df4fca653ae35ae9e183cf38cfffd094ba1e2a7ab38ee28af71a3b4fd3d66df492ef9eb3c46716cb5dfe026cff0a687abc05eded1a5172245796b735bd99ade5cd1d11d9afed89f9e1839f933462776a685ee5afec92ef8c1a2e0bf0adb0448fb89453e35c43d829e7b53a13a2c0403c17b279253f716b94d9f5e362bde84e8b76c81c2491798a14ffd474c9f89bdb29d24808b7516a35c426a6760bff6299db4d142febca7545b5d1771df6aee1255e82530da70d51df46a20dbb67d625f61ce4f29febb4cdf5ae5377d3ff62cf5ef6728357727f12944ec9f9053d46bdb2651bfe44629f418dd1a89567b766ff015d3f394514d66f6d3f1d905c91102f641df54eb6dbcff0390f220518d016db78fa974fdbe8e5788f76824fe8987125b2be1e7bb38e4a93cf62a3727b7c57a79b27e4fc28156c9883110357)
(pk 9 29 0xaf6d57779c605714d4e924da918893fdf5045f8ecb4df28b9d5dcb4634f4a75c73f03a229748acdcfef6d577e8d985cf9c61d2d6c43f8c144e8ce31662256c8b646cae0c259be2afe4f76dcc675a19c4ba2c54a225cc9fe6a98d8a71728b8c3a66f1a6d9128bd7042fabb964dbe7f9e53a17e91f6cb70db60cdf53731b6ba45aee53af6db62af2258353d333dcd1e67a1e8a9d946ffc65e31ed945b269c19fb0e5dc4769a71e4fff9c70f13ca37fca8730cf3f6b93d5775996788b0e29e50bff6e8b911121ee60b2b981d170e62268ffd3f3ffb6546ec88f1a7fe79049abc6c4136eb3b7d95706e346d17df419b5c0b88b546bbe36d3fbdb59b5ba2202474b83a1de5625b95e72d93455770171805bed7735f7d0915e45973f0b714fe1a075ac5cfeb369fc5349d193f59347fe4fdb623e98df3b27a5e7d)))
(br 126
(br 112
(pk 8 21 0xdc2de240357048c9e59405562aeec3e9461eb45bce1b96888ad1b97fb4093b17e48812689fb911ce976266d0eb0b3de89a1103a2a320287a48f55961b7e121c04ea49936ff75d8a826ae8793fce823ae0449d5f85bcbf65488a756997dc65571f7fc5a12f58b9fcf4a3662306edec3bb7197bb28b7a7e97aafc4d96cf6917ea3512a451989d73c3c646f0dd0f2ded04e817a276a6b0bf63fba3cf75df321328d79d649384a1e4d7f997dc1097f2b8dfe4d57ed9687a49b2f89ccd6ae911ee4d3db7)
(br 100
(pk 9 26 0x5577113df5d844c3177c5b9a7bb5c57db0bf3062da086620c444c54317bb4fb65226ee10c10c553f9d877673dd22e71dd7e04d4e4be0e88276d755c765bb5ee6d956ea9c8b649dbba22c72fd60c2fc080745ad9cddaf70b658cbf55d60eecd18bb2ff5cf2b3b1c22075aeabbdffc8b8ee324e9ee2a27424bef6cb644da3ceef5ff32ae5db35697655b3567f700f397c319eedae76cf70acd1ae7c5bcf5b40a6f3bfdb8ee3d0ee6fbf319dae5416e6956fd7c05fd8200a19f4fe7ba302d5cab2d69862e4bf0f2f73f5e97e5ded13a4eefbb7bdb55d9d2ec05eeb43159c679a44e3258faa2ce968b6d61248bd1af5db16a67223eeddccde6050684ac1bb76ee7af72d91ef763102c5c8befceaace5f6fd1722fadc5b2a2ca2d1dd9ac4a99ace84b7ec70c517358ac18846e2a0a04ec075aee6fdd199ab4dbbfd6672f6cf465235ffb308ed042af2ff02f39115f0ae68c9b75d8e6bf2ef8c2775c68d5fbffda8b27deb8c43ee157fa70b49d0e9af1)
(br 64
(pk 7 31 0x1886abf73baa9f89d3db185e2ef489a9ac0bc60c7dcd8bc815ee5b6d43d313c96a44d4be3ebb66ec8f7a355d8aabf1f53131bb670e2eded042a1e692ad22eacf8821592c673fcabbe6b3d4f9aa45af1702a48b50f718aa2e6a55a45eed7122fcf7414f1ed0fe22a91351f59aed917ebb27a76fd9e371373)
(pk 9 38 0x576982d73aed5ef9e9645b45fb3b20e9945ebbb4fe28b7eab79d8093fe72ab3cb24e8b4dcd5ee0ecb7d8e49d089087660c08bfdbe719f0a7f36f02eb7248e4765a6a7af74d5248674dfe3df1c09c67ddb23ec787b77c6b82e7f82b97d175d89d08f7bf13d8896c8438b2c83354f66e2d8fa54cd08ab785b3313b0030789add571862371530647a5e5b7a1e3062badc3b6f9ef1dffa3085b71c7deb9fe87977a30c505b58edf82a6a97e0b61fa369a7138ec7e16cabf558765ad19ecc9a7f87a2e9f4d524b5db5164e020ff4cb2d6eceb5f8d1046cb73816eeeddd56fd04d689560dee8f71fb352223b5db271da616ed3afc43c46ee347d76c8bf2ad8c3dd84f50ff6379be9aa9f69885bf0c5c97db5ce2d0a8b8d372bb43cf53f871d9a8c92404c647c16746a9b2db4b6f7050131b3a3eabf263d0963815c9a3f679005ef6f151e9b83f5b6b726c891e72e29e0837bfb2d9b6e51e6ada30637674926327808060f3))))
(br 134
(pk 9 30 0xdfbb67424d6c903b0e7aaf4143c2a2dc2f57a1e12ade27ee890bcb55736e22cb6ed55c1bfc467132a8132805e8ecdf27429d1137782822ff0380f1a68dc4db5c3f6780c68fb0b4db2ad6fd2db9ddeff0378ef44d6ff5abb36d85fa97193bde812227a43bf4f3ee16a8da22504f6330f1e9b0da6a797b84bbc0bd87066e33f36e5556594de852ae6dd1ebb9014edce55a8d16e0d348173c08abddfe12e437d3038778e0eb7d2a8f6a276c7caaf6bf7c2604f784f28cbfcf27ae4ca8f2fbbeade8b81dae0e8991d5e377f8a8533c7e92057163007881ddbb1c53fac688ce26088d2a6653b16e6de28a634c4d2e197961d9479367a3703a4955edc97060207e20e98c698abb38854e03b0a32e43f0936eff7a077b9a954542a3624a7674ab8edf4c6afe63da9a2924bf)
(br 100
(pk 6 23 0x2a8aa1527720ada7a12746052bbacc53d72e0f460b3f2777cdb9ea220ea5775980b5ec69a36b9e8c18ec1d599c94ebf1662f117e85e55899be91)
(br 160
(pk 5 24 0x479fac7b2c1d57acddbb0f706894dbb5d149e5376cb98d1aae38bf131db8d42f37c3f)
(br 70
(pk 6 21 0x82269cc3deeda23c65d54e8e452aafc97c7005cabf719e41d453b134b6bdbf6b95faf833bbe1db7d7396c3c36725b7061d9bcd1e4812983a2a1788ddcc4dc6a179becf)
(pk 9 36 0x92a3738c65cedf9e5ef14d2abda3074db4c8e5b45d05c6a7d76269a6da88a9be38d12794136c6f7389b5e3645f766e39644fc2534d5fa5b0c9f5175113b1dca09b88a8e5b1563b465945dc69bea3b42a15445cddf2d8956f77a2e25a77eaed2ed1a0b6a7d5e6fb8dafc44746aa47854f1652e48e8c080e94d1ebb7798cdb9e59eb069ac3a0b46268543db457ef74f47a1eaf0568c99765f97744aa6f9380bd2c193e14f4aa63f60e32383a8b89b6a6bf47d4fc5bd572c8bf68d9aab71acf3c9541560d3ca6117f9de1d8e79f00bd76ef759965c607d19d54e14014f2e8a4fa981b03a6bb7a7e47f1857ea2aaed3ff513fc8ed1b8c96c92c90e05fd2fb69abddde536983b5f8150f721acaabb41e7352591deee30740ea29745af3fca9a37925f1c3d4bbbc09ab4a537bb8d440a1d00d79de549d8e7b579a4b31448af8a02a6849def4db69a8c78aabf6d4fe223cf624f4edc69391e1d7f98ec6710a1bed1ed78e33b1b938bf4898c089fcc6dd1e7899568ab4a352f2ad3f2c8bf67b8d6b934df1c8256359f1e5557ee6dad70755e9e3f))))))))))))
(br 185
(br 73
(br 146
(br 125
(pk 8 31 0x762ae5baeddfe5598d9e5b3dcacca243ba67864ccc9df37eccf5f45c59ba85820ecdf30d8ca48259ec21bca9e7b857edebbc1b0a4ceb8e6e82b9b1d869ccf0c4d7cbd216bfcb67a911dcbe4e631db6fc1a820bed174d54cccbe0d9a6a264f73523dee89a891dccf6bc2739f73e1a968c8504afb4c1a05fd77c4d45d51736f7b8dcc9c567a6bfb8330322236e56309999bb76bb989a7cb60b7889d333044e9558ecd9af5e5786c258b8879e71bbc0c15994fb4cb6afdd0c8d8afb0496dfe5301ba5fadd3b86ddbbd410ad3c5)
(br 161
(pk 5 15 0x2bdac8e7a7bf7718f7a87e5b55d14559e4e122b)
(br 179
(pk 7 22 0x1b5781939245f64a4612d32dbe57682f64f140bc6723dfe5c60b865793bd02e52d0af785a6a5f7145c0cc9af3d7fb4c923b395fd9465d73e75939333d9666c5835fee2bb31977d63babe2b344c26b5ec329c6c4f86da9fc7)
(br 197
(pk 7 28 0xd5cd666b5096b4c99e3a2e5224a7390af0c2bc4f7f675a1cc65b0dc11ac99ee431584b249da603ad90edfbd98d04d794f7fd48db4ff35857ee4547af083e606137a10fdc6f8caf9f)
(br 206
(pk 8 22 0x36d37b8a9ee24efe677958068e098a0c19ab8a64a9eb619c45424f58e2bc8e641392ca7b140a9cefb9618edf8b5cf4d8553fba6527137b57a29954b0f99ae7a9f29638988efe2f8d56b4d2f3dcf5b540aeb3d6a5a5555dec7d153fc28ed2e2db0615473ae8c253a9ee1812819ee561b7b318902b2837d7ad8672e668cedc6a5c8aab019830b775d452760f3479e110562b9bdc4e16733eb8c06710aaf00f6bd88e56196d051b455781433155e37d6733df1c068ae36d9e73d1ee182f)
(pk 8 25 0x453918cf117b1357bbec97b9be6c8a2bc47595320cffa5d9eb37cbbee6c3b244c8eaf71c70a8d4de198e648542bbf48ad53f9491b4c874e66763abdee2a562a93857dbdd5e523f32419456aef99666378e823566b446bc13fa4cf9b8caf9f31d540673190a633b7c0a1941a284b1c6ce656c3abfd8fdaf7ba6abad7636f63595c35f0a42b297d8757b743f6181a06c77780616ebdaea39b244c28c78e0b0cb98ac49cda84c168a6cca6bda459f27c6cb75ee8ac38ac0c8af621e39527dcebcc8aa7e99a0aec8e6a0b67bbdc6abc6dba4f8198e4ce692b4efc35b55d455c6f7cfb73196efa8f7cad32675999ef8e054f61cf7862fafe6c47135dd79de5514ca5615121109fcd3ec49f08f5eef273d85bfbabd))))))
(br 114
(br 141
(pk 8 23 0x7b26c37b361b08b0ebb05a2e327b8166fa8f937df02a9273de108c1b27f6775130c509f082a33135db4c36328ece96dceda61fa9d68c3c35295fa1f8c98c2bbe52a28ac2677db58d70ba509b3a438226bc94f73beb73c5f8a02f3991dc33848a7d30a386c619199495e0dbf669741448d4d6c39f39d23d133aa3865ded33bd6bc551ddfe12dd6996cc31137dbf05732737)
(pk 9 40 0x19f85ee8a0d6bd9d437490e554cc7d1751d42c945dfb4465a687bbc269c6ed2b987ba1b250fa3d46b0a7fadb9c509ab3c1a5561ebdeec91f4be8b891dba1b0a0b8b0c5b8cb3a36ec906914bb4d9e4ed182bbdfee6c5a1e557a092eb0bfd0599decf5de3b48c4f3ee745cd6e60470c5df73a992f92e6e3eb4a9a43dcd2e4744477619ebbc247d7b6955e5161f537cac7a1bfb9446fd4a22b3d2d8edce1227eb0f2f9ac5aff9f2ec24b5ce433581dec634e2ff6e4f1909b35766b4fb539c3592271f94a1bf50a358ba906e43ef2e82c565b73834a40f03b34fd0fb3ec34b81e918348e5b73c5c3f717b6eb3a7eaefa985e8c8f7dc5dd145ca2374373a5c8f5e823bae88411494b42356f4c4a6ab98c3f2883934ce9549a85e9729b898f0c26acbc38babb4f3daee33187375c9f078de0ccbbf77393f17175482c5de928af987bcf465acceb0d4a059b2aeef878d6f7678bb765520c477a3d8213e911cd643a85921faecfa1b7eba7bcf6a4522643239b86d6c471f4c850aa3eb3cdbbc6586bb2dd2ed))
(br 162
(pk 9 33 0x22b596a8b9c8ecaf651c28baeca3eed2b99ab16f16ed325ef6540ee29b7b50a692ee42695515b1a84a519f1ac1998178ab28bb9f1b6f92f3f1833bd34129c81e6c4b70dd762aaf0ce16f1980cf3f491aa46aee916a104c565f1624a7d693e2a7627c1e05e57b5eb8544707bdb5c6d504bf248e98f2d1c65474bca8dcd5a85a6c2c5b26896cc9b3da3db4caa8a730cf9cd414557b5c249c1ae6d2958123b02f1dcd04d6b373d7b24649caa2d8538c1487356556115412d9b175340ae46a5645d87a6579878545c6ef69b4a1337269c87e0b2d1530f1d94aa35d9922b7b45ac72ccab4cb32b73b9fba78ab2d95ed477197b8fd06d9be769b51c47d33df09efde7bd139d3805b35f730938d3822ef1dd458e9a517bc5528f6bb454fe44b4aa4d6b977fe998330d257ddde0d25e5d2b117df19958c2efbf30cb2b9e385bcac9298ddfe19f699b5cc6df83c7bf3e70a890a8566539fef71f8570497cf94a0bbffa35166acb2554896b24f91209956b1af385538dfdfdb113355287e1548f7350552824e974c44ca632635d87ec3451b05f5)
(br 90
(br 186
(pk 6 17 0x35f4a266c261673a70dad8d6f45b59835df13bd090a27a210a949405e19b98656052a61b9dde122663296749cd682dd5a5db1e7c366c5257aa105abd8e57958a94f3)
(br 194
(pk 7 25 0xc29a5ace8906bbc99f1b371d0517363765b21fa50df31b85224d4a9ace3295ba6f91c0f414fb5c4cd6abd786c4d4e3764a7d5ec2bb152935851856fb8d72d9bc334de8f415865f62cb6372696a1ece8ab1f688ec32902892d36f5aec533e05096b6940bcc8a54717ed0967907a6bc3b7ee5784b9e746b67bd5d)
(br 218
(pk 8 31 0x1b73ac96fc4c5d3236d6ca0b4cd9e23a8952be29b7bc999b9b74ce46b521773a36d377b2f186bda43d2938395d5a9f8780d511957949ab24a859e23e9b3ab71c6b0551f0885dfd6778515e216be6451bb0c4ea562d575998cba8205ddb7335b3d3477dde0672e9b2be2948549b4c8b8e058440cc6f4427cd0d8663f70dc5f5d619efded70dd38b629337bf329399095e4edb44774bc72da2a8ec94b95807a1aaeb60b55686f971719759d0ddd62aceb994a214eef84337a914b0437a69575b30b5d2e41a665b6a67a5ca592f73b9df86736b5128d789)
(br 210
(pk 9 26 0x9a26b0ecd0f27d4abd144d4bf31539ff441f78db66e4ccf5713e38af6b0d717992b4e77be98c7da5a52d3731b938b7b1643f18a5353b81db41107416bfa687775e1a7d5e2a2693e3816b45a274dd331f8bcaf16ed3da21327138a89b635a6e2f5d656f897e676c4f62883137e4d45514dd1c529d72e87bdc6e2ae6a14539d4956c589af5ab13f57694b5cd8ee3059562a37511df3ce6196527578e70d04a26ee241528a67b1f9ad1dcdf3d4bbf4ac75be4c72b7165353b7868edbab4d657d14137c8331d34e7971222c8b6b81607bf4e433badb5048adad736e27b8ac19d0f22894175b6b6e43d4b74143bbac14d6079c8dca424a8e50539be7a150aed1eebf5e7282d28261d0a0675226b8c153ae8ba7aeb43dc4876d4ba0938ef8b2bd04b517269399e25c67a5237a24106bdc6da56b76397d22c154a1b7c72e94a7a37f75a54127e73293848daae52a0abdae5337ddf29714ccf4ef852139c292bd886c4fdd231afe86a4dea0bacaf0a578d90f343)
(pk 7 32 0x2cf6a84d5c5e26cf2ea660b65699490d158e29e69f3bcee052773e34946ec5bf584b3af019b5935949d8f44e763c3c3b1095159570bbbb9be211963a663605ca8629eb1af98e2153443638349a6e245958934d59dd87ee2bc43a2d6d2a7d95cd1456c767e740ac359a8b2b08ac553ec96d5b)))))
(br 82
(br 194
(pk 7 20 0x2909674b6f738cd9cdcb09eb68f7095281c54a428a53477cdc102ad9e827dcdec2d2835253594a978aae6c5a8b4fcb4d612f7610ae9d5c0b2e47677d8f557357e906d363bad5e97616748e5b779367c5a0aaf63f490f16ed6c504d4dad64d55c6ec22dceb163b7abadb4ce9470dfe72396e7c6b7aba06f5)
(br 186
(pk 7 28 0xb4aaec153ed18c9e9060aa2ce5b35337ce8d0f193e79da6433d1bbf42456a5d7d8d6e761578df8ce3329ea9e66ea68e2b4271c7b73dd6ba4ac272c7268fc6754abdcdd54ae93bcc3b9151bba40ec738fa9b)
(br 218
(pk 8 27 0x1a96c5bcf1516d0ff62df330f5987ddb58ec969a7dd51416ef119c1a1ab8bbdd4f65da26ea8d5cab866c2b46e12d28ee5b2b28915365e55dcdacef2b665c65529f4bcb2cf6e87ee6368ad36bba94a5b22fce8b78b374b60729316e2ba878df5cbb4555f75df0687f4497986bf3da51485778ba8b3e67b74d9b129e603c2236eeb17adc45e207a7d8b0b1ed17748a16e988960cb0715a4090bc701bbbd46cb1b7175d7b1c15edd4a51152a19de6b69a0aed92d29be3637392186e9ae30da95d6294289bcc5d9f7547)
(pk 8 27 0x9a712917688aa7c42daeb02a69449ad62e9b9ef8eea1fd5ce39725c9a1673f78ac714d37c6ecaeae34711dd5ec6c425d2ae0f528bb9d3a857ded74fa4677f382b9a294a5d35c7da375082a7c5dcf0844baad20da61f94ad7522967906ef14ed757b21f8c12df02cbcd36d0871e5c12976b0ad5721d4297b3dc6f71bb4e88f65d454bd5da6211b82d358b0a5ef657b639a8ac925a779bbad05cc4d8aea9f470846bdaedc163743d3ecf57b8a2b16a2ead37b94bd27c6e7bf3299348224c580ee3454fa085817ba33f5eaee094daaf1ba5c17b986a6de9a43d4ae842138e638aa2bd9be527253109914b6b1fac71ddea38d8ced3adf8ca081ca50f4f9b78f7dba87e721405d70c90b5ddc54a873f))))
(br 118
(br 58
(pk 7 25 0x37d04e47990f44bec53df922f492ce8a7040a7b82d376ec961dbf1dd45231321e9d9d5517d225506bdfac87e94ff2aa471c29ac0b2cd5a465249510fddf7bb4a07974a6df862cebad95de27b4b33d51732e9765f732ecfebc0af6cd3bd7487e5618153cbce93be8f5)
(br 194
(pk 7 24 0x1d95d6646c4a2ebb136748ee6825b3584de994297426e4919ebdcd6cebf50fda35b9d0f35674b6b349504ba8acf7f84bf5cf4a63d7827eedabb61d84b68784948d6dae7092dbdacca576c2143659514e52fdb2054e01f668794dde53be9b73bc6356bbd375)
(br 218
(pk 8 20 0x7ffba081ce545b5177e96c24d639f65d0aa6f8c325f77b8c1a724bcda896db61e13154df32cc8ea282bb712178ca9b3d9d0910a2d792f3ffbc55656d79636f79fbd84d388f667252cf2bc48a6db84cf2993ad8e484286d9d35eecaae28a23fb1774a879396c1b57f36394a4687aedb7ac4e2dc3c48d427b504ff4d4b90d66cf14c48beb608884e4a42ecb13f5)
(br 42
(pk 8 20 0x4355c24b64ec743cabe7b3a2ee7e275545d0419c8cc7ef0de9408f503429eb93639cf33cb52a6cf13add7b2aaecc35d13f1137cb038aa111770836f997b9aecaaf6ea5b67b09853f19c6cce42754854bb5f9cef47294518e429c29a39dd253e7095e24db44535d36e740782b76cc6b23bd14fdc5327e9a367653f23cbc5d45e34f965b31f3a7253feea976dc3b8a6b66677a21ca4f41e2aed48c5d01e77b3512cd45d833ff3a2fbff467ff9627ffed229ac18452567a5cb7)
(br 226
(pk 7 19 0xa4fde333fddd45587887d3157ad8e72837e8996d8eeabb69bad87b426557a75a27baad047a0aeb16f76ed37b8ee6ea1974b6cf4d16c43531271e74055b3d16f39f5bdddbb4aeaaf71b1c1a21f4c92f9655b3bfe97)
(br 234
(pk 7 22 0xde750bf437ad9dfb45bf94516d4abd854405ababdd65d6b14fdc10f6b572da98900f557a6d57e740513a47e3639ac255e7a4d13f49c8157497c3ce3cebdf465789dadd6055b17769471c6b83cd8470af4c91203f3ab22ab5d448e7b6622b0dde5d277b34b8fb27a471b79655807f649a6b758b7956553ad1cd729a99784e08aab6ce9cff931ea97)
(br 190
(pk 0 0 0x0)
(br 258
(pk 8 23 0x48cba86365b0de748eed955d6643179c6b6ff759791727522d9a47b85e592f21444e4285d4bdc70b2cbe2aefce799c6445577d1c97cd5840b2d444dd625ea607a927effaf7793f03f98f5b5ef947355918920a29bd395106b3a9c53353d14d4ba567bebac8b4bf9a0b7d5d94c8e75cfd9e12c97196cafda77fd9d784f4bb71c3c97f7897c3dedc6ef90ebb67505cd38d72d83ca67a7ffbb980f6a42f889ed49c85750ce7590682d37b57a1e6782ed13e3bcb25e927225ea6daa455cd3dde92f495e0d99da74e5afebb2fb662af5e7)
(pk 8 26 0x6b7b8abc4d27a1288aed634be95621b9c43f701e0d4d15624abe7cfd9d1d69c6d85ee6b7fb3a695ef78abdbc4e8ba0947a92fd19c08c5108ee279280f6d362a94dfecee13913f7fa98c9ca2e8236ba2a93a2e36e93971dfc87e964603c5deb87e0cd967e29a748cebd19c1adf4b6f645c7099b39e629a2b5cd67a8bb7e4ee67282ea0feed48aa532d93bab25de127a6b25e8e1b2ef48d6cd9e6508966ef25e6c54c87324339ecfc1a0735c85d25d67a189efe5defa2fabdbadf50576e27b5365da6be130f5c1eb37836eee94c59e5d445ba1fbb78222d9a5c54ca42ecbca7edbeaec55ea6be1271dea62636afbff19c85)))))))))
(br 74
(br 186
(pk 7 23 0x214e52c24f97eda7aca5f05411cb893fc30512f0a4ea4640af7d9c6c7af149ba443bfb2c6e439f511c95368ab9f2a0a1e35afabcc3070ae7b8c4f749f29159ad876946eda2a8b97cf415055edde91c7b77b1574a624e914bc4f47a8144c4d29f6cbccbbc33d7198c7bcdbf61c64726eea2fceb1f685ed713638f65ba9059875e97ba78d)
(br 202
(pk 8 31 0x7b30ebb4669f45c19b268ae94b4acabf93bac15ada62e9530ed71bb724a1afee705197c8baa4c6eb38e3b47ee3702909cfcc8bc5d7374b9c9dd62dcd287be46e71c547055b6e6ad0ca4ac0ab623f7914c581c6beec2e7431b9778ef9349ee4209ae8ab1f984323247de71854f814879062abaf763855d714f75722fccc61fa917455ccb647639c5a4526e48f4f8bffc5d0bb435d45c16e95fc6ec710964c61ffbe7ba88371b08355ec97567595decf63bddb48e1fc89de9f15b3affc313b9865ef15860b07e42eaa2374d)
(br 210
(pk 9 22 0x124c74313bb72dd5e7a0a63ed4101ea249ea0b75af639ff739acd557c320904989a8241267704a16fa609374f90f57d10b7df4e717ffc5b8cb278cedf9e079459b1159e8dc1ae768d8b6796fb44d0bff762cd657b9a484b3d45ac1b5b8dd7f68d22aed99f253289a2a7ce4269c2de09a84f3dbe81e2c5575a11446862b7209486f94fad273683c8ad5886df22d082355cb26f90d14834736c89c6126ad76e6af3beaf9e71e2ce6f41dd0ffcab90d2556bab73dc89b160696ff9c74617edf511274cc96b3b2f4e2862297e231257673ae61f7d13f3125bb2ef7d271b9c9be9545c8a9215c102d5cf664acb55c98e2925a58ae9cc7e2d917552450ca7413d511b82b9a66af399508dae3d1f8394ee692820a2dd76f6a4cbbe9078957da42578a9c80ef6eddc5a54fb2a0a18d7990f4e732121fce328a51ea0a01ca8281ef6cf4137ce6e5869f754d15eeacf43194aad7391cf49a87b4a4ce7c2a6e2e85da5795f15d48743decebb59ee710dcfccea3f1ca70dc33e3dd)
(pk 6 20 0xbfea586ca9f2afa60d6386fe3359a6b421f9f24051beea38bb5e2d6989b1c5dfff711dba5bdaef0de3bb8db73cff7a57b6a7c558e4f9d22f5))))
(br 66
(br 194
(pk 8 27 0x17ddf7b36bdc327679fa6bcc379f13674f632419abbc9d489af6ce96ce72df1bac4d878b73d84f4cea73dcf9c6dd13af098d6bf99ffa61543c06afaac4dc69df3ed76fc9d4ae957364996cd855ea2cd69f6d77b3a4e2dcd59a59ef76191c9b2f0cb4a0aaf1bb18cef33d69b0e72e76d1f8393b97cda726ed2a7d86af5d2a8ba9a63497a4e6524271bdc55c69c9560cc259d17e1191d85cf1c71eef5)
(pk 9 29 0xa3d957b8ad0f495175213353955ee36b7263dae9b9941c08795c696dce476959eba0e161bc8cf73ebae72d91c83015dfed19ad31349576ad95a60b38be466d5bc7b5298b3dbf5782f986d0f4ff79c6f7c71cdbf52c615297b51638ad38a4d59ad9e4332f31f89caf1ab4328956d1c49a93be2e71a73fe7d77a471c74d38935678628b682987c6ef3d75b4a879eebc8bb18f7986c1687a699d2657a8b9fdd4bdd2c728966a38677c8ce4be7e067a2cf53e261563a7e2053df368d8ee9cf5506e71ad38f9c19aa94bd8a8286d38bf3779816d453ee731199557d47f8acd59c7ceba524e5b2a92f4d0977968db9416a2126f956cfc73d8a4167a9282b7fc58c4ef63f16b936ee9c4845b0f56c9aaa53cce2370aa193bcb290ae8bdc2334f51b768c162b495a6a24e5ab306b981d8ee9675aee37b84847867161b8d1cb7))
(pk 8 30 0x1500bf8f0c8673a689e88c1a17a5e1927c76798e3f30fa4f72e71347452ee74bfa86e71c7211d5941f9805c316caabd3edfbbfedc6270a86e87ed4f9a69cdbc6ba2fb5dce85eef976df694733e87b8c2b17d86bda2dc7ad5ba6bcc333caaac890c4f443f0ab5f88e3861674afe92b3dee6d1190d465e28a2fb211d2aa658a71da354f8e748dfa9d6f77b7c817f4f456af750452fe65f8b6f017af9c997fcd7e26b5d817be4ccafda467a26eb6fc825fe65f8c93fd25139cbfea2feea5fb7d73d967f8fcf7c6a4423319565d455249)))))))))
(br 87
(br 114
(br 151
(pk 8 24 0x7783b690a6c3f2ebd81709efdc0b253a4849fc387cf7cf83422d92d36bb0975eebe614b21e65451715517f726a89bedd61caa972ea46f64b4322e8e3d0a0d4f9b8dbb25d975a1e32f60bfa10d2cf70fce8826e8a359f5d96b4c961f9f425e1289b83423cf853df0dae4ff3a2e32138ace907ac64e7887141bfb5e6b9d923bdd28e937d06bc0f6b8def91f5ee5226ef2b)
(pk 9 30 0x979d159dda68b9e9a93fbb7375bdd573dc289d76f73557ee84faf3775238b40f05a97cdb16e43bf463f71addbe51722e4dde55258866a379be5f5d83345c4c5a96c3422703e49855fa609ad578b70cba2ef337da63b8de56579efdde86e37c49f4ea87abc868f44467db8775626c7f939f138d5def675cfa39d3ce3e8c90f3512cf12de99bd437cc4b738fa12a1353d31b0ea2c2f7862efb9ee6e9a31a7c76c927b9cc9eb1773f9d3bde9ed3e4f6b87e3b0a02f55d2c4b327f9b9ce7d1395904bad70fc2b33cc19159eb246f5658ee5ff7ee8b86e5a2b277bb353173823d5484b87ba9b6d2a7d9e553089698faceabc1456e79719e4f0a373dfd9aecf27a2d7bbcbb5213a21b8266f77a60bb853dcdde81bf6e533f4cd787eef09c3986127a5602f4e2ec1c4dd689415cd1766938c82fa99e15c55128f51cc1e5c074e73ef28bd3982c9b4e080aeed3eb136c40bdb9b6ea77bd34cdd467ebf))
(br 146
(pk 9 27 0x2bd453102d87ea59ee8eae7af7a1f4acebde15a928932693c6e0af8e38a84becf88a91ddbd2e558dcf44dae3b6e9b3ae7995de15996bc56cc826c4f6ef7c6a49a17501dd64c5f751bb7ebb6187efd4bc962acf15d120a7056bebb09191dbfca6cf1527c705795fee753cce2afda75a8b6b34f4649e3e90d7f1dcbee7291b938dbf67c59bfac1964edf34313a95b7f9505767b82b0ac1898ad04178abb9bb90df3cc3c61b891ec2b815d53997981307bacfdae85eb342bb9b5dc60d7f29989ba9a02dfdb584762b0971b0eaf28eef13dcabc70bb8fc73597b9eb6b62f91371177614c4eb442ce271eddb70c0af97e956c2ff09049595f606b98beca4f34b991d775e82ef678edebd2cf7da652b3dfd93e7d3ddfe4be30772b7bb0e4b74b244821e537b3c27089612f6d89a94950abfd42821a54c763ea5cac0e90affe973fe44563bca27e7e381f51f2b3e894496f4e7d4c2fd039493d1729a623276b3c7667b51abd4ba44c27d3bd1dc663893235f90c9513730daa4f258ecd897444b75826e75b9ca44c6d3c5)
(br 90
(br 162
(pk 7 33 0x1b4baf7738ad7066ada6efa8835c62fc76c398d944c548a6da5055d9dfe638be28aa7e6acc76d835a636b31304d139a98d5ddc2f20a8b7caa1f995c9cd678616ba6298d946ce3e62ac3390b033231566c34d13414e5fb3e69a7)
(pk 9 36 0x1a8478e6dc483594db6ebad76da638495b4c6c9e2b0da5051ab9f19e6da5ed38a5473e18ac64545f8ed9edd6d078efc34fb7c45e30b3dc986dc9cee2a4ef9b95e4b7ba5ec3a2711b93b353f27f0da66383dd6749536c9fd1058c5ab8286dca389fbac6ea787c521e24e4143bbbda571acc47e71bbf496efb62d36109c339fdc47a2529a4526b8dd6da1578e362b13f71b705d7b9d9a9885585b1d046dadd680b57aec4c6cb58f14b10ab8b110fcc7e26f8ab0eb4a0a0595134ec57938389bdc77ba079c91548850c4d7b8dda557a89be52f42581a875ec26dc5881da6fd28fb86f14a3c60a41454d36bddc64b9105fbb41af03934d79c5b9d02897589fd12b06c9c3ce377cc84d4721b9cf45f8ad3177d8703c0e6f82a73919d87a45b5a65a3b7bb8dce0aa4e937c515f456984d7898d8dc0e55a55d39cbb0dbd31b8d9d1584e1a89866e2a4367bb78ed5463147bebf930982c11c838e54d14822c487394d16614b30d51579b68e0591e5e41912bc49dfe70d92dce4e77c2f19df73a2934a6364e15be41151162551b6fc487ec33910e39ee32e397514add6a401eb4ad5ef7050684fef3))
(br 162
(pk 8 29 0x1aa5d766a372ef845f2b7336f79dee6d382e7694b36daf12ccbde8e11c55756673443715c74f9b48e6cda3b035b45b975a69f9ab15acdfe97b5d4c532a7d8c1d83dae2ee8a82e373b16ff4b9a9c8585f1760e103aed5e2923d111c1654aa32b373b1c45afff2094959cb4a9fe90dd97a87e63baa8a71054a7c53b44cc67247730fc285ba8e182dc1a6da45a54bdcd1c9c15eeb3356e71778cd2eac70fcaab27f82891b492326d81ed2bf46c07f7b8c14a5fe2dca14b5159ae9158b59bfd042c9c3f31b9b1c253ee7754d)
(br 82
(pk 9 26 0x6ec38ca0aae91162f6f828cb8d7f388c85a17fb5d98c371cf542f37c0e6ef1e526259e639a7d87dd74f7815ed4ff489a8b9cf424234fe28c3bd82b5f74e6f54492bfa7dd2371629a75bacbce70fda158771b981ca69889a2ea27a4d674bff1f67b9b9b414862b77c1749de4348b98dfa855dd69f0ce432eee6e416e8d5729b5dd4ac149a912aa4797146ee66c098a97a45cce44d0468f890c636df7946e378e4fc5a33ec5890bfdd2e3f72c89d26e162246c370b0b14775b4a11fd8490ca4a8a428153452a24757922244d8fcc977b935a523bd210db21181eb5ae23cbb3a11c0777a0bac9cfd2e97b25850dd237d60f1627f459249d315f4417c60a132c1d1034dc1bd1c2f977fb8492aa29767bdd3492f39042c4a8db9934489adae71bc88edbc873f27f8b6e84f5e2849132c5140ee36bf112db44d23356338eeeb1695a4ac2ef71843f7eece8dc7b039593522554944960abf91d23137bcdb6d21ea5d2c292b4acebd5d)
(br 74
(br 202
(pk 8 30 0x6aceb4ffcff9110f3c435933c9c96da69ab8270feb22cf8ba8ed29c6149fef13b9d345d7b57827fe32ef48b3f3a542aaa2c915742c37ebcf715871977925d7ee7b94bac8e0be6272fe382bff252aee36757064e0782c2337cd59a59e5526a7d8eaf373dd8c0b1f8f70f75a4a676bda5057bb99fe6e712a42eaf764a19efc62eafbb292be4abb509f32499d8b9b182fd43c42c7755fc9c9a3777954c61fb4d3f4409b0b6a5aebbcc64769442c7674aaead32b3bdc6c7c3)
(br 186
(pk 7 26 0x513aa743093d7fb9d12bb24d6fa156d31b7d73a25275aee92b5c610ae357b6848ab0fc437bf9af9d1cfc70c2a3f697d8e3ece29d9e91c720baf482746fbae23652341213892cbdd2fb0eecc3411bce5d6bb48d8e53cc390622b57b0ee786823073f42f6798daeee90b14b7442db57)
(pk 9 31 0x209dbd3485ef7b4d42fd5dd0c5aaed82a2fc9a585fa0b46d31b9e82f3c82459602cbfb8320b909a2a76fa0a97ec371a2e1c198950486df1cb6a2b8d04269e1e2ac54a2e50f4917fa24721ce64ca30464f7da2ad26bc6f9383e8a5950926b9dd647694f70f3bfcc14a26e51e37fbbc277a944b4f5df866d67dd82abad504a2e3493dcf93e4fb27db9c1986fcc9fbb721db0edad35757f83324a7dbb933ad0f4fa71744e2ee9d459f62a2692939d61e5d2e0cbf3db930e7c73dbd05178944249ae73d7fb7d37daee365ae1f9a9247a6e42f8a421393a3ad0f27739bedd4d77c8bed5d09d630fc82e45d55b0dded7679ff3e6d7a6dce89a55d4ce9ab9ba98ce5044c88b8303db4d59e134942f26b995672119ef0c6e6fcff1c28609d9494f9a9a40f22f056bacf4fb9c9a6fe8c5d7faacb2175ca2b8a18867ffbd7124575717688ab34ffde914ab6b90892ea3f48cfcc644a820ea6aa7cd5d2e33b7a1b2403f8a456b1d57158848ae97faac4e3f16b1efa7b8bf0d7b7ff90eab84f8c49e76d42b893922b16e63616dcd623affc56eada3764b8c1443f7319ac45bb0962cea9)))
(br 66
(pk 9 31 0x375de7a3713390b3cf0f3dd7b3a2fc9c55fe25bbdc6cf6742ddb79db5df47356ca6db5dfaabbbc96ce95612736bd39d488eab5d2fe42271227f0d95bba85a628eeaf9b4ca2eceb8c4c2a5f815b44cdcc34ecf5fd54dd619c8468b89956c615e6c5d2a120e8853f23d21f8a24c76b8c6454270dffc468d9d25b4d66217f96ecf0dc884647c71745551cf24545e86cb52ac7a8e2ae7421f74af98b5450f3d699353eda2ad771833b3862636e1a7f8ba42cdd1384d117e3732f30dbf3ce79d489a84655f52482efb92f8db44d9d5115b091dfed2bdaa2ee87b88a425a987b246dd6ade0ada2b2a7fa74f98cabbfc372ea1abc5de656f09ffb4db4a9b6c19ffc647f62eb9c8fde3bc9d4e398e6db3d25516169b4ae361db42374a7c160a87abc6dec7e63aa8a534c711f682ba55bdcf0ce237eb2f)
(pk 9 32 0x1df7292b8f77dabdce361b90bac37e673074426fe55fd0bc138e7b520ddc45584143f6ddd26afec768c5b7b9a9088dbecc8560a6f8dca5d5390f0dfaf48cd0551712d7316bdb903ee8c193b1d0bdd3860df1718dd45845698a4ae644a86eb2f15771531992e3da152b3bfc424e373c33758685ed731aedcc2d9d39f58561e13af0282d873eaa1572b3aeb050ab984bac1782dde9f2681c6caed7c134d11f69ab674db71b084f75de1227e96f5741515bac6cb3a594c52552c348cbc888de28094d5d156573bbeef6b9eb0d3ee62303ba91bd2f155131b9a62124d13f6e2f2d0bdae0b4521228c6daa71c7b1484259d4bc6cafed321935c6cd75829caec4d3906687aeb4a452690c24aa7d86a252e3d21c8dd2282bb5551657482c0be77b9a9465ef2c2345ea39f746e390b6bbafece9ceba26846f4c3c648cbd8e4329cf0737f5566abc538ed6e2ec11b298833730749fc32acf61671ea8a4111ab79831bbcd8eea6fafe3f04f7595edaeec398d9ae73d2ab0da57315987c46e459f1aa7cf428abd5397e49))))))))
(br 94
(br 146
(br 119
(pk 7 24 0x2d81c56f711d57ff5132e1cff123d4e4348945d6124e435a0d9db039a59e82e63b05b52625b664509659719fff75a6f9e81d31fb177350395414132e25c113b26461b2deef13f3578aa0624bde289782b88c07158292dd28b8c9386e622791a09a90603863cd5e730377a293a6680e7c3d82bbfeec098d863df5119e66fba4b58777b7e0c53a2bde537)
(br 117
(pk 8 28 0x6beeb3ca866b48bfcd2a2ab954332e418a8579e1b371afd90e17daa8ad0ad1c9c43bb71b7fb9d1284b165a8a59ec5a4e8407821316e785714367705bbe77d150e1bd38557ddfd60ee564748dfeb63776af6cf091b82dd2c06ff7b5b0b64f62357b0b1ed6d7ceddd650fcc10de9dde14ddb1bdaeef8656b7baae89406b31dc6daa5c98974203d5bbd9ee871d955ce1be79ecac4736c962b1daae5567d128c1af)
(pk 9 35 0x266995bfcaaa2475da466a6e4d27bbcd60e451355caa4d25a8bfcb59acf055dc5dd6123de29ad5e1192d1996b3415c5766426df35cd87645da4f09b5778ad459e361b83c25c4a8dfdf465369b92d9eddc760cccac6f49ec14d519862e975b893c6c2576c6455b328cb17af15490282bc91b258c954e7b8146db4561237a33f6ef45dc7b736a297dc46e0976260cd926dab7a3348cd5d6e903c6c9a4f717793b6cf95fce351931b3d316fd9a4e5ae7092d828df186eaf2ed5e48a0c9b05727357b883360879eb564715b310b49bbc9c3f3d322c9933131efc53f9df06655193557815c3315ae130afb713e6f7e8ae74f02bdbdc56dadfabcd6a226ef413d9ba293f2ebe66abdbe611d62b7a435b8c2456da6db161dd605e370fcfff745c0a64d4b4eb15a7778d65b7e939d35edaef069acf9ee89dbc57393a062db6817dc569f3d0a896571935cee466939ee5cab8d049e9f0b)))
(br 114
(pk 9 30 0x145924b738cc3c24a2d5a575bbc968cd173bb0e8adf9e8989e7c4eaecd2b493f860df37866bd469f62aebb4534d61dc3b93e626b0d7c6f8ebedc9fb8aa7375a26a37b4dee12d295825b240e9c31238c8de41849aa0a470f516fcf4bed33fe2ebb35bdf09ef2509745ee5f193702456e9fad4f9ad923593699e8d68f45ce335e0a25c15448376d39f7cb3c9633d55e86fb3a7a36eb6b4c5de07eb93cce81e3f28ad12e1e1255df6c925b88466a18b19dd64f57b7e4c0a64130abe37f7627586e2878ee9292c64be19866f4d7bb74fc0f066acb1ddc4bef68787ed719c38e9bb1dd34579eba4becf27bbe7cf776e71b2692e2e45c14dffb190fc1980beef4a3e68aafee138a16d46edefd4f60a8a9f45cdc49688bbee36eb674f66ed28b4296c9a8783ed05dcfe77b16f2ac86ff21cd5d2eddb4ff578332aba52ec2f9267fb58151cc923b3c864f45cd5ce884db5ef140ab61bef0296d87d286fa9145fe903ddb9764cdc4b77b9c08f551ce85b0aa2324b7b614569b0e9caf0945512735139b0492f3a16f92865de4f45515d88cddf9c0ab61beb0fe3)
(br 186
(pk 9 30 0x37b3e36ba7da6fd3d758add2007361148f1f530e7605e2a4306cdc98545a4b61c0eebea87b4a1b0a6b5fc25c9c6da5a770e4da459d2dc202ed1584b4e0884e35f087c6ec0ef86112fb4ad3150d51d89a1e216113abfa680dea0a87a7cea9a9c05f53aad1bb08ec244dc66b5789ca93c6de6205af9d67c434471935b56c36f41a27e70efd605bb7f9ac862b19e6ebcdb041d93dfc64db04113490f4a1af68af3aa265eaa5015de6c5bc0ece94cbec3a2e3282fd59aedd974b4a6de357c94259590e0a05365172634124af4365b415da8a8534720a164b8ac1c2b5f0ac279d2a6b33d2e2b3d34f59c6275fcc7a02ed26835a543c65ce391da1ea5bf8acbf8921a7cb482b9ff7fe643c4b2adb442b078e7445bb4650fca0a8df37a35e650deb4149bd46d5b517cb8bd25508df7a2b25b4cb47b3f7f89abb15416b246cc28a9f7d1761c0e5f5fc3127765d456a1699ff3f0b75a36d7598bb9d535c8f65f0cdab325bfda52cdad2569e7436b586715819f986e42259ea71e8536efc07ac8e4489e1e158974424b60a5465fed301d86e735b9a693a7343c15febfb289be52eceb4a92acd766b33f6f1fb)
(br 194
(pk 8 32 0x4501e72e669452d957f9b5231936b590e36c3b0a3952598d05d6358af322fb9cf9c8a9eef6786db24146cb2556d359d30a1e2405b37bbad84d25374e19b415e9cded868a7398ccb2523349ac1aef2d09259ce0b3d9d3d4e3901e9a4e3b43c4e7c069179ab48d8b3555d868a5b20dfbb5ee9f2773674d612ff37174bb61aae8b9a4d79d16bc35b4a1ab0a6cdb8e57c19b28c9176953cdf415d8161fb473d25983bdd5e8a4ee612ff529b5ffd45d258bab403ecc6eb6667c24f16f98b7dc6a738b94dad622d78df386fbc0d77b096e7914a57b43c48c914a079db87b4af6263773738ca704e740ae935a5da6c393ca6ceb2b0b6abddf8665034da2f5e3)
(br 90
(pk 9 30 0x169b5adee122b3936c0bcce744e7942b4e51c221f5a1e9f2889bdc074151196a496d31a7ebc36262b21ddecf675d6320a5abb45ce49c24925b17f29510f89b5df391dd1993b2a7c2c29fc732e2339ae8bd8b2c8acd584e186ad8bf70356b3a02b8ee472db0f4c19da57efd0f273695076caeb3b6ddaa61f73563b96c98aedc44ebede29bb63ba59acd76bf58b7baae2b59a299eb4db0f6945d2a6acdb698be8bed5a6a4e2b7d36a4877e2bb1b6c40f76e2fb7d05bb9ea1e5286f4a2143229779c15934e295c86eaf1214abb2ec635e87a2e03956571a2369b968a946bda6d286f8dce51e3863d73cf9861b3bbbe08afe120ba8e7acf394e82130f6953e9a57821f73de89dba5886d676ea29a491afe93739ee1bebdcfc629b9c574221b9d0e653b736e44c41fbe8e546084d7adbe73f)
(br 182
(pk 0 0 0x0)
(br 82
(pk 9 29 0x3a90f6115a2246a4d92d32c690e36a12af9e9f64947d6255dcb7782cd4d60d28892af950c5121a280d6a8a139eb5a52ae6f778ee6f9596358b67a8b0534b3a1307a2f2aeda0ab6735128b6baad22f14862751c5af60a52b9026232e5dabc56cd77bdc24146c4e8ab1672ebc40557ba81fce2d2b4f899c66e3b9acef38f3c7748c4c6eeb2e765eb1616ed39eaefd62f4cda54e309e603cd6cf77b250f04fbb68b52c5bc6528ba9a6fb167b44bf8a526bd7305b2997bd440f36ae8baa2b44dd3012f192fa8662a3807f6c88fb4d4b53e7768ce1bf8ce0383cb45b344db2e12783e317e1bcc5742345758b4db2e69745ca4c78994b1a58d37078d798db894a8a13326503cbaef3bbac26f46b9704d75be829f09f5886edfb93d807ae931b4157a7dd4a3cdbb9e877e220dc858f794f7cc2267b2a5da4af7590eade11b885abad4f5895b83308d5bd8b1b7ed45414faf83536f03d7576d2a7c24d21b7d14d32849690803d69bb7777997a9e8c95db4b9ef8944482628d3d67b6f934a59658cf4be2dccf5eb108c3f0975b2857894a43e293a873f)
(pk 8 26 0x3a9a69a7fb53ae2957daef648ebb4ac2dd3263538ffcdc26b4ffddec957a8b356da5955cee1bbda293449b52cdad67179efa6f412724234dc8d8afa9adaabe2cef43c546f4fbf41a6ad348d5ec97bb8cdf26b16126ba2718baf66e03f4da5275115baca30f38c095aebc6fb8bd4a71ff9449dde43bdbe5d67a2b41e68a2ed743bf313e1a8baa6a38a20ee737c4ce45586739d34e74b34b4a3b884f73c8a1253f57b89a7d5e2ada137501f5ed361cebeda543db5c4f655de211aabd4a0460eeddd629be4e9fca294076d8bd60a9320839a935873b68b9b73d624dc744e6f4e619917c9738c945c70f2bdcc0e90eca551776e82be157201ebd25de07629053b4a9f5d43))))))))
(br 80
(br 110
(br 162
(pk 8 23 0x4fd8645eb1a8bb169116a5ed351c6b272d3f578adb125a4a8336869925aeded606cbce772411206e11251cbbcb2d62cd8ddb2e1256d1028b7468bb4a86f3e6a7253396c30ac892f0d2ed2c2dcada52773019feec4f6a4496c3731baf47244a25ba5e8ab1a16ea5aedb0db718a93b08d834467d19cbb7b1647ff2441596e3b5ba611e45ae4ee762dfe11cec29256605a116f4cdb0ab50291f085bf1a599b644db29d8a45279702f1b4a209df34d)
(br 96
(pk 7 30 0x1bbbc831833fd1ddb7b3d572b658b24b0dcc9a16e542d55bfdb704e7eabb3da3abb9ac4ffedea6d9607a256ba22c3b8d59a5ca536b9cb6d3679a9b6c361416b99ea64f77b9badee6d7a77f19ed4a4e16ed4bcf8a70f14dc6a991)
(br 194
(pk 8 28 0x87b3c33a7dde87bf517351b9acf4b7b7c184f3daf7e9a9770f2ee7c45472ae7a74e345d3fbf3691cf5eeff262d23bff4c3dccece84bfc836996f6204e7b3ae74e4fa1e37823deb27f088bd27adb04e085bededa4f23bb2126d8de2a331bdbe81e8b8d87662dd9be05f682ef81e761df79161ed7099aa1e8cc0e6fb0e8a0d698db2539173c132e9a3d0dbdbcbf25bdc25de45368bb3dc6a5d353eaf1873f8cee22a39ee53fc4f0f66762dfa4196835d6d31dbbd9e9739f6b3a6d1ba3a7c9196cdf0edffa5e97066c91db3d9d2a16ed4f9b7137eb175e10fc627ee38e28902bd11da6db2dc979eb8c9a0d6cb699ed574bcf49d3fc69ac43e5fce5b788b89d5d8b7343db5ee7a16f76766d9e58b722f765a67af743c9ddb7b65a25455da08b7bb7ffa9)
(pk 9 35 0xab8db130541917aaea7fec5a8a97780ad5ac41f5b7d12c3452d7e90ae493c53153b398b72b3ffdd5e3603aa5efb41b8b7b6e8d3eeb1b79563bb3aef61cf3bd1d2f2f092d119d635c64d2cd2f1effb16290d1d952db119ca558d1d8f72b25835fe2985119c6d5e6b64ac6b9d691d2e14c9e8e295aa2fd156d6156946dfa5937cacb37a14d6fb80ea393c566b37cf4b2764bdb71af1627cbed1485bf3bff8c0aad7b2ca5e5290636ef4b95e7883fe9a268dd5e2ae6ab999cda9aaf2481ee641aae6a4d9e6d89fc6f7158493a7c26a3d1057d8eeeb7b829aa1eaf1b77d3e49090564dc5ccedce6b5a1376d989bfe16f2f083ff5159b3ce7da7ff5b7e2ac943c9e5d93b8a1e562ce0b0ecaf63b16ecf7a1bc5757520ab5aa52e2ddfe6acf25c485ba39fef69a0fa31ce68ffd5e52b28349c6d8b6fad96a32f67a5c9baf3f33cad96d13cab1568ed965302ffcfc5b8ffecaaeda2af2c6c768897d67acd2e9bdbc11c566a829f2724cfd6bfcf797b3d570b7a29727eff4dd3))))
(br 109
(br 146
(pk 8 33 0x2ddb34e4765f76efd783466f90c42bdc526f94f72b16f0e291215aed310c53f37d669f2fb2990ed8c538e6ba477e6b9301506e345dc379f2bb612f942b977ee5911deb7e652b6398d4c726c6b88c0737af2cdfe12378a39297f956f961c316b8ac3b631b1329b7e0f18f0cff2d056b950ad3957cf398a8fc16f6b0e8dc65958351358acf5576b91d149c2b2a1215347efffc42b047958e2a1f98cab62d9e4ec33d4597)
(br 120
(pk 5 21 0x712731abd4454f5b522278baec6491726bf1a6fa0944fa2d11a7cab4b8e4bf)
(br 102
(pk 7 22 0x4185dd31cd5d8aa959b7d14bfe03eb8a484391b5d81f2bfd12bb73d1e83b874d6ef8aa9270ad2b8d5e1591f1cabcf84cfc2dd344c54aedd9414fbb7149d96d44d62b57b9c2b08ad8b239ac5566a2d2a7d5edf8db0ec726ed3ffde5e1d93576078a3d97)
(br 92
(pk 5 21 0x53eed45d87192d29b7eceb284deb4d3e4ea2bb03c124ef7c726846af15)
(br 88
(pk 6 24 0x4475dcef29ebcb76c956ff29a936b1fdc3ebbe293b239e93856fa19b11528b226ff65899beb8313a633b98ac1d078dabc523b669b87d0880e9f4a64757a17b7d6cb13acf2681e2623)
(br 78
(pk 6 27 0x61d6a2bcb39489ac8bd253d35b8bf5913a2de217643eeba962d5738d1096515ae7a5b7a9b3a14e2e7bfcab8b322cf7f89b6cbc8e4d6fa97)
(pk 9 32 0x3b2e56de5b96b8d4bdcee62fddf16c56cb39a09947ddac90ed8fa126b1cadb3a542ff7e5db9c53db142dc7d29ecb192dac3a9b3a41cb0f0a94d0f6765e1f4c8ff557a055adcbb4659e13ee075df4bc5f396b94d9e5f850ab0e6b3d34fe9d45b3a0a0ebbe6ff2a2e8888cc7d2a070577d9a8a1119274979dbfb82985683d480f5defa369790643bf4e787a7c5db7335e2aed05129ca90a42efb55edf8d89bb72983a0f5b78e7659949d37cd229c5770f4248e0f9f9ac469fe5fdbd9edf45fb3a2955914b8e6e31545d5750b4ce7f2f28aa6e0a12765acca3ead8b67d8b67b7d042d3057212a60e8cd718b67d25b9c5587b9bdcb5bf16c4a90867e296b2ef3e445b1f49815e80cea5779d1ed8334e5cbb39908dd9d098a470b7574b8fa77d546db5a6477b89cbcec3d5539e45fadfa1e971591cedce4565b3d14e09adcdee8bb7ea40a762ce478c524e802acebc8bfdee6da5c56473e84c7d8ac38150f4e106da6d9a5316946d9faee63b2acbda6a21921d2f6dc738f3aa500f2a2d8523a5cdb7ba1e7a67894d)))))))
(br 112
(br 146
(pk 8 30 0x76e22ec72ad5e0c3b64cc735eb3df3c1b4fe6630a8665b274112e3eeb95917075ae8226c7ddc8b8abb2e73581f684f37bf1d612ade0ccab9d8ed964e3b6ba483b3282a61589fd776638d5ce8e4f0ec48db7ec5acdafc47f9bf19defd1f4d6379f3aceb45d1dbbaeebc537fb5d224e371db9e535d764b44437f726bfdd929b9c76ef3b70cc9de86eebeca46e66322fff45d3ebb516979b64b649659edaa25b65194edd9992889f48b9dd049dbb9e8db95a9)
(pk 9 31 0x4759b5d2ece95625e8eaba5d706528acab9f9b6183d32d4f7f9a44714f1c844f29f18a52dd11764447b7a5d34db04fb9773e02bb3a374f578a8ede8fb4a2d68cf55dee5936ece9694a2de55a7d8d1bba68492cb4d68b96df3f34c0ed2c5867fc4d411188e1196abce5b3a697f8abdc99fe5bbb22bd8e9eddd310c5ee43cd96c2d4f122a0da79309ee58ee2758e2dcd3c63b65765ffd234b1dd243226953ee6f46b7b849e96bb7d115ef7299b6e69e134ddcf8c5b97d6ee2b4fa8b2938aaecd27d0327767592a62742a9e1aa6d8a5718b76fd3e373b60d04b3aa2d775a8ba62674edb40ecc9545c1ae6eddc6129f6b9f48893a7f9c8bb4dcc9c4eec5d9d93c9cacc969aec56e64fcab6983585ae9789e7937dc24d16f2c3eac8ecd6fae2dc2444646ae978b2beb3affca1b996a438b748d45cea136d92cf2d0c9596d3e87b689d74b658ecab9b6f71db0eccdd8262e19cab3ec8cabe3b76ee69fddcec93a7db5111f6087643e45ea90ec0eff1914cd54453136deeedcd22136ea2e3694ff0eca9cbc2b3b52188a6dbe38dae0d5e1df4f1))
(br 117
(pk 8 32 0xda786dc66b7faa9d6e54a2fc2126d738d4d5d9d6a452f4c72a297dd12882638fd482b8d244939afcd7af5108cd55f8b7f745df26d84b9c969723b3a4eef411ef5f88e772b3dc6215aaa8882a6ec2ab6d6c1f54c44afdce125acea235e5115bdc9ddeedd077712f0ff1c26b66b2a59899b04727c6145207bdca31c42128b9ab3a826c9aafc5b5da9111bba25376eaf133b00793410aeef2a6ab3dbb86a9ea8bdddb81dbf26862e305578d8858c31c9ea53d31934dabfc3)
(br 125
(pk 5 18 0xaa55e1b5c5bda4bbd77cd75f1376f16eca6c7649298a84621)
(br 133
(pk 5 24 0x92e2b1a5db2d34b3c5bbfdae4974b8d36c3abf0d50de5135108c32a43f45c76af)
(br 121
(pk 8 26 0x1943c49c4a93d4a9181995b0e522961e0da94650f26c1298a47e2de48e4a865242fc9e87a624d9790f6319214a5c3c5719dce928de514f0c2aeb12ca5878c62b157483a6a724bda59566659f9b61c2a93c539c4c674b2396cd5ce6df185635467acf8f69ce12094baf1deb352fb815e196ecdb5876fd9ea2ef130fca5d6ca4f13d4ebf09ccb0f2967b4e9b15b4b190d536db5ee2b516955f7629133b)
(pk 9 38 0x35678ef93236d7f9b66b366a0c44d2c87e101ebcfff73b2d2ce8b391c3e31ae5e17c9a9091e3359b1f4df75948add27a199c64efd3d758aca4cd3e89f7c71a76ff0e06f19d942542878bbbfc2862c3abcca94af7b9694bff4c2ccb37aaf0a89595b2ddf4d57795e4dd6d3273717036f3b084bfcf4d8510bd38ee72cdb7eb0b7eecb0e2b75b339eb5d6d9d195289f4c5b529296aa80ed7d7e43d9aa61b1490f554e12fef8561ca4f76a2524b65892c3d4cb310f5f5fba78813297485da7603d342beccdbbcdf271d89b3c422b092694da6ca5287c10b639fe44c288332eca4aa13d7169bf5d66a3b61d041994c5687a974a057193d8caf679be4903a0948fc694762741aef529a9cf2e2b23bdd665a6bf19c70f24b88faff2734ba64d20a957e537271d10d89c3a5402a79bbb))))))))
(br 118
(br 103
(pk 9 26 0x2cc1d34b0ef626217cb3dfe3e848ad0f269b51c772db9c97ff9aecc0cdecbe03261dd54e77f91cb64226bddfed29552309359bccf6d89a2380dedfe4f6221b480193da37b3cdb2aa46f72cffda53584fc858e1106f909ed45dd697a1fde45c8bf4bdb7ef4916193d85bf445edc8535c06ce9e95517af027ae0e929ebacc373cc1db8784954b6e7358fa26b3cc2b63785135e9c7d84cac87efad29d79d4e272ab3aff55c0e89038fab303b5ef65f48cb3f73be4bef6dc734a75ff96d9d6d45f4cdf8be6ddf96cd75c76dc517654c4e5870b30baee20ce364e7c18dbec449929bfef8d6d8b28330875e07715f77c5f03494981d397b21cd4cbb5bfcd17c5b557cd2efeb80dbf4959acbd27300bd7c2f7818a5a732924129dc5bf1d9cb0e6bae8e2be074f13c8c2725afad8bbec4fde6592c3f8ceb1a70e3ef5)
(pk 9 40 0x984843da6acdb1d835f2929a4aa08a337bb084b4d9e7aa35e5257f1a2e09af887ae53674993cf70757bbcaa64c59614df78c552ed90e8942e9ae65bba224fcbdbb3c3ba684c07338e137a135b16d5f17124670d3156f0675d5e91069d98ea2ade5377935d652cf76e7a5b1d8c877985daf1f5222eeddcb6f6ab5b82255348edc65f26b1cd78ba8efcca7a1aa4f44ace90ecf6339be3b154cb6a2e1998e132eee356f37c76cd0572717b9ad1739066dfe1c4232f1779978cf4198252d8737d5bce522d787995c6c761d0f7110b4db5bfd28cf225f710d85661775f7ca8ed158661eba7f975cc0e5260c5d1239558bb871bf395d5b1760ae6dce89d1cb5f0c9fb0d87390293e3ec52cf7797d444d5bdaec3b3aeb37d5e51c3030f577a40478bd9cf518e920501524a5c6f9633a4ac29115ad8ded29a2cbc96394c9816460af1c86879904c2868b624c3eb2c7e99d3097a4c3da6ca8721e495270ef621e920af66f80e3156f77d8702c5c27d27321716502f39964a76c3e89795a490f5b73cd0966bebce84dcdecb613879ad2515aac5e8f6884bc3925ed1727b5ccf0a7aa3be997aa7))
(br 226
(br 114
(pk 8 27 0x4d2dd921c831bd23649349f2ef597c6542d336cf456f745db4761c66f0af76bbbc5677e1e7a6967c21e677817692daec967bdcd2bd2ab3ae6055b09159dcd288782fe37bc8ce902b7cc39d8440ad2c94d9b4dc3761c9dc7a8c94f4426739bdfe91a4a69fc86fa8adc4e744268e13737a519faf05aceb8d173b936d7b8ad251dbab9a91e9396dcecd7f84bdd17736988e05cf02a751e32336f8770efb41c513bb696958e3a35e0511f6b4fe4da6e02ed519f6945d11c1dcd34ce8c6b4b62b45d4fb)
(br 119
(pk 4 9 0x1dff73f5159a5e0de2514e360b39)
(br 186
(pk 6 21 0x1b1720d31d6817ce3184525ef8c8d944a729887edfb62889b0effe6d21e216e39d859d968ba7c14551283a3be942f1ba45cdaecf)
(pk 9 34 0xa568a49a2a5b0fc1788462b6b7512c91c872f3565a669f7da4a0221f957b9ef33be6e29efc527666b9a4a2a734e47219916d79ef5c2a4fd6858c75f4944eb70ce59e1d91dfe42618ab689cb2b35b15bddce71321272df9c50cf5ae3705b3dccb4d8a4f6cdca2a5b7fabc8ece8db0e446552a23eb8cdb3d6d7b82abc76e2364345fa415299173369cc9b22af718b12c8ac24ee488968eab15eb5cf9e2acbe863dcb2ec83456f2db19f917b4dce6ad2368cf7fd779bee6ff39f8c3be7b293cbcd19b6d31b6d30f8d233567fa684ad83ad4c3d5ecf36d932f21fce2b12d6cb5a67a2dda139d17c0ef3f11fbcabb3b5c6e62dcea45ce125b7c934f43ba93b12f2a45d2fcf2ac97e7523699e96c9d0f27f6647a20eed3ff618d90e7cff259228e9fabd459e4334fdd9248891684ddee96fd0cec2aff12ebf3a13c8bd27e97959b67cdc97854da884b3cb49fe5711da7ce64a5112f6b4c5889b462b02cdb444a64ed18677d470afdc5bff57a7cd5896652ac97e82bdc56d3494d5964df73b6b64a65e7d5d))))
(br 214
(br 110
(pk 8 21 0x13fcf57a196b09fff24f8db52368c9e233818a79bb30af79b61e7b71a738f284de9c7252fbda22d6e894a9edee127a14198f72f879ecd66aeb2d9ef325fd23db7d3994dd25520565b77ec4f7fe4759afb6c0b03a2795c64b4327b0ed6e2c557af3d23bbc9d0f092d44689b566cf7f9389c4fed490e7c14b9c5c67d8d925ee30b749b5cf2b0c6e27472d2786f3e23bfc97e54f9ed78978ae522e32af895b49e132c5c69ea7cb5b75321ee436eae3db0ea448a5e90f4716cf9b6bd9d9113f489309ed45d3109846a40753e5f965abfa5251b86c4cb15138d0b03)
(pk 9 30 0xaf45ca53d5f938af3b9df674b66d838a7e0da5764be4f98d4cba72b69bec384666b2390ebf67d99e986e4db0ced132777cd884491d6be53ca75ad066dfabc16c31b23b69575984b0b472d6795fc65112467df75b0e1b154e04b9ad2ccfa97b3a05a39beaba44c9cd4a78a4c337ee1242c844f1f4db8eea25b55d66377648edac361d952273f77fb9c731c173e27394fbacb53f6b70fdcfa89e648ad3abd666db3ada15d113ad8d9e90dfe0b0f22e5920c1a7778361ddf6757cb46f17773393b641cce9b89a62ade5361862af1b6fdd43f05fb27e18cfaddd7283fc731a4a98884be5352dfabdd20b118b7da8b4ae334bac5cc6eeaaf44ad7745c05734607569b058466f8e3ceb1885ef6b52260c8950bcd90b167460f3c02ba9d57ec32c84db41664b1b3c567aa26ac23f2c536bb93b7d08cedfdb0c6c60cdf9f89648e4bd8ad17737bb6baa903))
(br 82
(br 109
(pk 8 24 0xca8b31935ee233bb29889b3d484c0a293237306ef81917df87e726ee1605b2d7e01908030a2aa2e363b5dd1c431094d6f10ea16d6489f81e7abf3ac8824eed286e8e059f35944d6aab42d0aafdd544a4b657f9798588c8dc421952ca97a473a0a2d4bae591058168e05b97967d06f9e67d144a4bc176b9cb6cebe4437368d5721cb51c9f91d34da7d054fb224ff8815e8073e7110e65b4d63b83acea447d1ba95d)
(pk 9 27 0xd95f3359de24efe686cdcef0a2deb9e8164c053d0b47328178e54cb1761c361ccacd4542c8f8e10850adcf5e73eb9e99398df50843f2fd5c55ce9d923b8bd9d38be5eb06779628b95f99f2f7659dd734b689b0e8602ebf131945cd237e9017eee3151b2a27ace82b7e8bb0e36cbc4ea262ad73d6758721aae0b0f22e2396d8726d29eb3a37157986e61cdf539a1e9aa2060b1476d27f5e978298e54d255756ba8b749f41f89ba9346e978fa4f2f8cb1e7c05dac21263675d687964594d3367d8700ebc3f698dc9e2ac77532d7f2231f9a906c6d71afcfc064c1b43488ecd7adcf34a5f4bd22e3ef1b67f2503e9b21a46553436d701b7e0a93dbe8cc92037499c19340ebe6e2195e0cdae7c26ef4f9343b6871727ddf9487abe88ab8df2a7ee2d6e3eb3a5acf074069f52578bfc7cc239acdd9d67bd5d))
(br 134
(pk 5 20 0x1ec6e4f1573674bf291971a56ca7e167db1c649ee353f6753817bebfcf7226fa2e366939)
(br 202
(br 110
(pk 8 26 0x4cb3af73298de13f605e7a1836ea755776ba46b062c5d9437391f69b75b99f256110dab1d9ff357f229b8d386485a190ecf1596c6bab91c92e93d9bb8d232737e88ffe2f3e99fde1f40ad73e36a8a19ffc70f16637a184da8a8074337e8967d2f64396cdb38fe53ed348c7d77e5259ac9b4cd58359e5b48cdb16f8c0d133590ecf2585329bfd67bd6e7b36cd543ccf7ceef1589687d11af6a4a7b053704ffd176bb35b59441fb9f1be2ae64915b29f473fb7f8dc8739b5f7526dc3)
(pk 9 32 0x4f82cbe6d5e4367a1eefa2e2aca267179849a7f1d3ccad205fe75f95eeda9f43dbf61e8994553fec0b717817ccbef6abb1817d90aab3ca3f1cd87c5eabaccdff2c13e69c197d855f6127bbd3e15c703aafc4ccb8e3651298dbbac19b70fdbf366af75155c87c40b30b1a2538dc337e620dabd57349343f7b13e636a7b3a3e924d29f6527717e1bb3ae77937fc514f1316f1dce2afcbbc5b13474f9ed5fe1b3dfea60fa2af179a71dc5c62787b4acf13cf9875e65ff6ba62a2328b82f49c60685b990cc36a2b02fdc23062df369532c5dd97b02a7ded869dfe6e6198e6c3f45c4fccd2cf7b913dc8b9bf507bafe545d5bc4fda621f836f1dee4b508af2a2e77fd8df98cea7530cbdeb9df3eda66bfd459345dcd62a85e9fab7b5dbb8994c283fdf9cfd21bb9f50559df6df13a7a936955d2c751678468bbfc55cb25))
(pk 8 31 0x2dec836f8bc56b4cb9d4f6b16ba226f8ee5b2688ce37239a355daf5f89f9e2a67b938f64ca8663a97f816e3d4b1388b4f53c8eceba8b73c77495d91b7d9837ff67586f2cd5b467fd831189eecacc65c70fcc737cc6c389bd96debe17c0d9ac3b9b1c5fca9c37ea7f9b711995d95292b588150b68dfe91affa59d13e1966134f7200d544c864767594549e6d4f9271c77757fa4a52b3e25f836e52fdac53e72e2f60b45c65116b8d8d5a8b6bacca2c58919cfa530184f9255ee25fb58b28d94c8bc7d163fe59efa56cae80b6d1f5ceb5576b8dc54d6b3218d9bec37108c5a595d3d7fbabb33f0a8b78b994b0cecac960eaece9fe8ecf21ba53f69)))))))))))
(br 94
(br 213
(br 146
(br 119
(pk 7 20 0x45f2e548faa99fc54f6142df567ca1999d51a86a662b25a87cb0ca1763c62d2df7c8b96dec1781798f7b1120507270242c1190f77adacf489b65aab92c257f80effa111c34eb4b959fe7a2482b8c8acdf82733d4ed23d4f938345592cf55d0456134412a144a8ada0d39578edec274acbba2f722aef99ed3915dbb34e5246a2b516d4fbd93e537)
(pk 9 37 0xfda135b3fadee2a626d9170d599552226975125aec775eedc4f12cd392d11c2b6a7cf7358484c29337ada7b2b25bbc9e6a492840e91669ac155eda2a5a64efdd9ee7c3b8ba89b8492b4e053d7f938ac9eef5136c96e26adb046af9cb625abddea282caf906b9ce4b66a8bb344d765a0ae24fc61f86e1bbd4f9340a3dbdcd58336cfbbcefc5c5dd6931ff2d89745ae0221f85e21ec14f0b7d8913d2fd627bdaf89e12f7144f4f9d70574e7b04a7958cff68cd445612eb77b5c378bee1bb5b8179be1880af7dbdceff10de29170bbc0b3ea27b1f86e56156217d96a896c56248bd273a722f5a2e4e8180d8a4eaf4fb8c4e2a0e0a07ba5044d9a72552d0b12441e523a337c9f3b5de0cffc50253283d7f18996ac40a8bc6238afb72bd66cd7cb59b55f2b88e371912517fd7f44a5515b3c9a084c2b82063bfdb8aeec262b5d9353129afed715723f429afd81baef6a38ae88159539664b3f7dadf3))
(br 141
(br 114
(pk 8 27 0xc9dd2ec92a834adb48e91192775a7bc3052d8568a733791c8306a8d489b6ef7c96d7c87b55d8f6b5a4114943243fd9b6acb6bbbe929abfc49ecbad7f70adcddba1fcea22d9456a4512a8476eddeee77333b76da278b8ca2b0fa9d2a27b0a3241bbdb5ee267b8b84452782378bf6d6b8564d22ea9283544d5ee5d053728a5dcee921d85ae8bb24a376f64323b8b686fd4d4320727c53693af)
(br 186
(pk 7 17 0x535615b7fa6632739695b68989eec164675ea20c9956939596daa8496b37ca09a4b4297fbb39ebc77494ceff8b7479832bb2de6194ea20a6e674d44c4e4bff21fce61a8bdad9976f5)
(pk 9 28 0x48d94d45fa8b51a45e356143df219158ef153c5d21d5c8aef4713e5cdbd5c4755ac2243b23853bc1539fa5b661584bd93e740ab6ff2c472efca4ebb7651c5b9b6fd4b82c9acf62cba3bd749d8b0657677cd0c4b7ed111c9d76c595bb9d0f297fc27eb9d06e4d62d335323876370743b5d4b93505df27436ed55c1c53aa84144acc373dc96860a21d9b1633f77fd10d2e9a57d110db73a2773894f10c4326bf8293dceb36748e2752b7c26a126aaed74b91d8b090527516b3f628498324f2a2e730b2f8d73c3b879ce884dc996ed05663d95a711c56123b9b80f279054cd566ec93bda1eba1a8de8624dc1bb2273bacc8eff10e2f156cfcaf197eb3a972ea08b77fb5d66a24fcac25849decb7862e8bbdf7376ed299fec32f60787ace45daef65017f5167ed151cea43fbec2145d61eb8ba8aea3b7782b25b4dc2dc2e60ad2a5c988e0afd73a73ab6e74d3a87bf59d656c40bdd57fa2aed257c9e582b62c3eadac2b625a46c951aab9cb36deefd20c0dc27fb522bdadb9c5f82610a579b8991)))
(br 151
(br 114
(pk 7 23 0x1ac9a66bb4103a2e619f33bd205af27f0c9a7bf977987444b879afa5289b80fd6414f12c9f6b86e4cd7aff64fc5da543c48b5dd93fde511df982677579903b251eb0a6ae865ef88267734a88224b7ba62bb755ecf46e828ba1ed2a7e28929966bdcf7372df5)
(br 186
(pk 7 25 0x3299a4d5751259c8bbbac57f45ddf267a0ae74c454277f4cd233f4aeeacb6cb0f6fe99eb80f0ac1da56bab2d7664275e4de677f3ce704d7e2879cc826b10b62f4df61e43b0b2486d296d5e2a3d3715fb1041293d2350b62f5923b35759344d220d77a8abc873e3567525169b79df44a25dc17a7b2a912df5)
(br 102
(pk 6 19 0x3ad87ee82d282abc966b4b90c6b2a21194b7ad1195fe7e0654c9282d962fc4eaff3f8a4fdd5de9739528869e4d)
(br 194
(pk 6 23 0x137383a2f146b5d5d8d5a9585a57e92d048acff6c325f5d0f32f5508d6b6452d03df25b4cdfac36bb3dde4b2a37015ac0e5ac26a439ab7e92daecf50fb9cf3a9f)
(pk 9 29 0xe91748fee52945ad1443d1c3726f7ccdf410283805f5ed657ebb9ccfbfaebaa014efdb9398d6baa1321caedd86fde1e886775d5fd4a51068b5add65403f98ae74c5964db075bb66950b3d341a959e92dae6bed962c0ef3a274c924ba86ddaab838a169b99e1545bf433d64903d46ae0ddc9ef3c6b433da949b2e2e9ee1864f66e0d75b0ddea2bbeb3f10435545bb9a7f5d35bbe32eb9fa22b1a4fd1781a569bb3c2ae4af7b43197567ea62192534365a1cfdde7299a224d97096771447c30b0739ea9b49c5e8e2a274d67339e2e26999cde8eea35d5726f8233ad5d0ecbf1706a61634e767ee91fa6a5a55cdf3f25b9fda550876d66775d0cc93d50bad237c834476d993ce03a69694e546a46b6f10ba7bcdba8b10d565b819cea232eb8d74cb8df52946220473f8b94b6578ba6ac5675c5613bb9c5d654599829cd34b688853a4de84efee348bf5422f39f990ce942699dd84dc80edf0bbe7970d0f09b155f041dc9a4ac26dd9576eaafe826fb4aab82a1ea525cdf9f4f)))))
(br 156
(pk 9 29 0x3ab9ada85fea24359c4c8e7557b0be42335bd3dcf9ee5c05f69f7cbac1353ac3caf75124ff58edee8a5d13855b48cdb4cdf2ef30faacc0bcea11933fdc9e1b6f7cf5e3f7dff8c214970f39f58b73e01fad5e9f7376e82b3754ff32e7758a3aebdac358a5b057550b3d8624c32f222cecf4e5b16e2576e2ac17b89d75452ea9427ba4b22a0d34b16477f8aaa6b34470dcce5cfe733b7ba2924ba16150ba0e3592799373baa57c5c7bdb848ba14cf6fb4a15878178637c15deab16943176efd8261aa9440beaf51cebc0ed2baaea0f20b90e7d61882bb743d05745d07529d4e5167cf702c155c2a2566416b30e7c27587d47b0f15b82bb7e7f6517544d22058249176284b4a6b21e5586e6f606cfa79f85292ee7ea3a83bbc1407b9044a6edc570c8cc9c56fe274f55137ba2f101dce8275755a906bc43e0b0a8c44764fafa28335eba57fb93e3570ff627452627194f01f4a3d27f303)
(br 194
(pk 0 0 0x0)
(br 161
(pk 8 21 0x25bd01eeab41168e20adab8ef3f452096e56c909358737a377eb0d571521c16c99ffb8862b55cd6a52d9d4f67c0b0391293c7aa6edebaeab88771447c329424dbd7914a5411efbabd19a7d9f66048ec2a9e7aaf71a9f5a5b599be52c3c2a24a57d426f42a963dcf33ab66fb255e5789614f946ace1e27529ad54af0b707b29b733c2c9652a2f49855e118de8b91c9c4c1a8a23fbb24a50913a4aabc3cbe1357f31556cbb9f154af476b03)
(pk 8 22 0x35bdc56279525bfcf42255f5d3168addd779d75ba8766eb389de89ded929752cfcb64908aa62dececfce6f542eb16eea5bca758af4a1dcf86a2164a5c64c5ff9ecfd846ee7f4fd78a575ba8dcb26b16cbbdc8cd74a135fb25ebc374f2d818a794162dcd596476970195baceb52865acca96348858546bd169ac069e15bf49fa53fd6d3eaf550a62745565eabbf64e919a9d5b3b4a1dcb6372f89d1544a0be61dc132a942946f95cd1282facca924c4a54f0ddee7cf6829f1baed75c994d472079320d1103f316fdaaa09ee7c9faf01cbe0df72bd74e314f74f8199d75a7f63426af2bc0ccefb2da0b58ba752effb7ccb231c8f5ee6e325f37d9d2db4a2a825d4f3dcb7a425b7)))))))
(br 199
(br 146
(pk 9 31 0x17f390390fd8903d66a27a6d0536ad2d815ea88b6da99b5d149ab79b925d69192dde053d954e059f7180e0a4d2492c4c162aebaf06e4312564748bac88e98549b8c2b99a85b55ee73d4f856e74ef7159a0796828463664d8a44b67a5aaa15093565ae72da8accf46c15c69fe2245eb9c246e4b77814cfcd69baaaf356d6fc646e43137b99af472ec1807cc67e057589258c69f6d44aedc1d7544f8bbd6b5c378a5b5127cb25567bbc3f6fda64323b0ef71b9e9f2df8cfb4515917687b2b9ee6e4775d79c6f6b6a24e93eef5f030ddecb45bb41672cd75938d8982e5368288ed4f6b624a5815e80f2e157ac0eb3f9ab1552d330548ddefd4e0b4da702f565b8decd5db8ec23045429989e57362370b944e134477a74ae072bea0961259ad661937514891cb67a09edc37e326b9d953e265537d311b35c296b340f394f)
(br 114
(pk 9 27 0x364f48dde4323b9ca2cf7391c865f31a2eebaf11f0c4d4ae3d972ab0e928cf50d6ef4d748abd74c879552350a897c6491e94b2252603534ba4b2f93cd6c3f6e61ad89ae7519f28e743f73b0f5a2d2b08eba12ade91bbd15c5d6e917525364fa78f568cfb8d6f775194509fb370535abd843558756f1b96fb26be515d21fbacf7c43747174c8477126d70a8789f0af77cf38acb6ef75da75849acf414569fd2873852d92c9e6c07320973a71aaf8315d17fd89cf6e72d89d2cd87e265f278cf5487a57699b6ea81cee8a2470f139dcbe472b087eda65b353e456ab955a64337a509c3187b0c1a6a0afd7397cb7841b1961c3f2e9317cbaaba47e425fac25b6b3bef64ae4fdccebdd119d6b2ebaa464f77b4bb40769b0e4b61508278be4f95f359d51345e2bd8bf46bc3b2569106a8544d6476989a2ef78a895dbb3adaea5b0537e3)
(br 186
(pk 8 25 0x52bd86f878ac9671e7a7ece8c8a5b3779d97a2de521966055b1db3df2ef43dd64d4f9ee95250ad6b4c77c9aaec232632db59662bda3daf027d93d1266eb3acd8982b693cdc1b6cc9dad8457ecdab6b39a934cee9818ade7bbdf23e7d89749502be34fe19389cf53595d2cf43c4c54862ded510b34ce3c62d3d95c54ef72390ce0749495cac5a91da51094d16c9a1412259e9b90fa2354d15a709cac6f71a8a4a4b69b4f5)
(br 120
(pk 7 27 0x1d51cebce5b58d15bdd5e6b616b8d766977596523477c92dee494fb16977786136c39ada5b3714fa7ba8a6f4b6129a59ba93bbf9fc1dde5b0a697e03eae15b3aab8bf6ac0b2c6bbc1e4d3bc9e8ece8ada52ded71a757b4f94a36b326a5dcfe125b1674ef673ed2aeb66b2ce24474d27c8b927dd457a43d912d96e15ed6d3359fba938acf5fa125b612fa7dcfece8b759d1)
(br 194
(pk 8 24 0x34d6a7d5e6d899ced61ceba888eeb3abbd9ad342a3b969ac28966e9702acd2e6b69b28e92ab42a0a6e8e3569819f9cf96da853ed71362fb8c20e2a079be72362ea77c9174acf13c3c14480af7694877ea1fb46515d6ca4f1b2757a945faf7508cdbbb291aafceb38990e25b562c5becb1a6e356376b0dc43a95156ce74d16617f40bee76e4557baa8567275a6ad29acb6278c04f5e3294d5666f9ce96c225e9b4a9f1b896b6c5bac4c54bb9d3abd)
(br 226
(pk 7 19 0x6e97048ddec56971b6eff70de57b43be302503e9d5a14d0e8d2738f4a13a1a580fed0c4af94a4b276952eeb05509dc95de89c6eecd107686ea9a2d69487d13dd7d420d5fdce21e2c7a9dd7a73f494b6b3)
(pk 9 29 0x184f74fa796caf6b13856746b0def6862499f49ee1287d11c953dc153e32370ba8ea35eeb677688bfb864ed44a635d3d759d7b2771759a628b613d48a71d78cf5af7066ef71abd149a66675ecba95d1734bbe1feb9eddfc4e3078ba14cf71abcd86e03c59f6942e83d4a7a174262a4662c9b3c95dea7dde9a1533cdcf4d6ef6b8db7eeb65354facee457c5c5f57a1eba4e6978d94153e153636a1a85fa2b25b5cd66e2fe7457935a543e2892bc6ef4e4269b09f197ddf062ef9ac1a8790f3b69cd2e99677a77f29c7c4ebceb6a2a953c1b95052580fc7d42d27ea6991d34eadf266baf713959ac470ad69b9cf3e37c8ecfaf3abd1d51ceab49af736cd5a2b3cea567a4c8b80e2b65eae42b2a1eebe555e26cd4cc0f48cabb26fa2e52bbee37393f3a2d120a894d0af586525a53d7781639d2649695c69c5a4f3e1c64d6dda47607ea2e89fab94353099b443af06fb33bd4ea247789718789656097a1dd6f06fee8e10cde7c10cdd335d4f32a1e529ac4cba9c37b3a33f)))))))
(br 206
(br 146
(br 70
(pk 8 31 0x73fe6d9e5f6fd174cc83718ee196aa11336c8b5e451966fe8ef1591d9e82765df145f62227d6e3273a88e1a828a9615d0f30b073f47973fc4616f30b1a89b8d237ebbd42af4d0d80ef382350b4ae655ac39d65cea9675a73af1891d51e8944e697b40d699ab2597d42fd512c86f94eaa2b5dfee0d4ca5d4247259b6f73bc1e5a2ddaafe6e3e706f5f8475ff57cf8965f757ebdc167312c3bbdcedac24e9f0a2ae4b4121db5fa593bd38ad42a220b513d5c64f856173f1098a72466dfa6a0b45ea7547130d9db3acfb348a0b420ccea65ce75af3bd43ee7535a2457ba5cdde8361b0757ff82c9a57fba5cf75a45e230e6dba83305ff2d12a21195)
(br 100
(pk 7 22 0xef8a8d6a55b8d48c5cb38b5a9d7fc47a17b9d448db9f98b547da5bab882a85fad348b0bbcf5edcef7da7138ad9f14588cf3f551d67dd6217ffdc629dbcb4f65b28a3b16255970273373195a5f61039d4ace7da03ebc41fb454f828593e36e69c97d7)
(pk 9 29 0xd81bd95432162a25f37792b931341c4d9f06923a619c27371abc1673ce09025e819a95bceb31a19fcadc47ef86366221d5eabd4b3fabcc93126233c4e47b224e12cf05bcb9f93f05a673acfb09ec1656e4eaf4fdbbff84f042098d9881f795eef23a8f330e045f521d9e6edaaf7bb09d42837a205098256eaf7a05262b7ff30e7b3e2ef8f78efeaf69cf6593b01785812d5deff2757a89476f39658f70ce473d754a61bd7c7a65a6e357f39c4093d23f536269f5795e9f0b1dece4f87bed3e47052731a3b058d5b79b0898c7fe1db939f3d830d9057274711fd84bbc47a221f0955ad704b9c3beae326a7e29140eaf76de6f846f91301fd8246d69f2e4096ec37ef3dd122a710ee6aa1ba2c10b7ded02313ce2bd736da4be63b6446c68566abe5d557a7e3b96899386cddbb9b6482e44eaabb37c23eb22bd0bffe971b2d6d9f138cf2bec83259ab6812933d2a86f42ef3fe7c29571509e37f)))
(br 114
(pk 9 32 0x73b8a7dd655450912de9ec8befa99d3f75562f7b6695457c112079b9c6312f9061ee275eb2ecf66e4c6c57f5f3a7cea4ffbe14f63ab0768482bd5a01c2a0bdff85f17d76ea87f189b9dd69f5a9c2d11c98cff8c0f2735617f8b554f5d22df0573271905727579c6bb374f819d12f9dff627ff1b71195ba6091460aec18a7d3bb70eb1abbb50deb797cadfd674c66e720ed27060dcbba2ef7272fb8e1ceb519ce9177cd15602b8d7b29fcc44fd76aba6ae3bd3957eb4c75b9d68a98d8315bfac9d65691435bf1cb9073f2754670b425509335b96aa33ba46eb2188b797cc9b650c12757a75f34fa4535ae6f8e75af66fa840e0da23048bd7a85b5ecff0d7ba6b095e7383b0a0bda38314fddef69626e94070a373682b4a646abe75d70eafbba504198468e9f77d115f4448b4a35e6d74cfbdb4affd306a6faa3308d17612fa88dc476bfb0dfa78c6a353d5161695d25f4fa6a7c3)
(br 82
(pk 9 30 0x7960b9f996bd044f98e4e3e66d762ae971ab44b45e124442b23849b69d5c9fe2c0b4ff3c399f9bed374cb85bd554f2c5891c5605ea3c5844c544549895b9c6569a647614b93fa3944b6f8b44813d78caa7678df662c1bbaad5834f9e95bbbc51576dde7a73cd870b430b67e02dc8fb59ee20f5ad7f2c245a8601f94144326a8cf60cf6df1681eaae342c7a44b975927e3aa7e4fcdd05dbd762ab59e11b9fcb6bb8d37cb2e2c5954879d316e349f83545c56c50b7dbad85ced755ddeca169bd112e2944b771a6f8e4491dd20af72133a6767ea502d343da384815eb9cab3f718253426b2b3cab3f10f34f89b15c6ba511bf976e37b9d51c1982b084abc2d1b88d8b3d8a45bf8f4b4757b07f3aec078abf9c84f31b7ab7c072a3b678c0f528b59d6681e377b91da5055fd9e827a72528aaed3e55e92fee74d22bdb3a074b9391)
(br 156
(pk 7 25 0x3d4ed5b496aa02b92411c305a7ef2cd594eb3dfe13f438624a713143cefea27589157092239495161259651cbff11513a94eb127f9ea638dfeae354314f7d0ebd924a7e53af2cd582cb29fc336398a92c8fd6437e84a76a9b65c5c5f14d97cfe489df865b8f6a355496f2cd5aae437fa22988d956cf16ed76ca75459660ae97)
(br 74
(br 186
(pk 7 26 0x48a62b396454d5cdde269f41276103ba44fc669ad7649fa232bdad2b32a19d522a1219e969cb0c4944b2e30663ba84db8a9cdecac8636e0570b2fe3dcfd69abb2e72948414fe9fbb397fc36e120aca076998d38ffdd24ff6e74cea881c564b6993987c657ffbac4f7f3d9b8a89f9ba46dc2c21fd9090f757266a1ecb)
(pk 9 31 0xea8e20d16d069d5cc3b6f67b4417947b3e32eb1cee61e7b2a8ab4b8355c84212aeef73c49085ec77bd6dd699f577e91d0c36ec3ca375082cdb7e9cdb5ea6209edf69f57bac4e0de702d0ca567884541e033516db06df08edb8d477238774f9ab6e36fed6b3c7ae6c34908f46fe219511ebc4752bac43ee2d3d0a1b7431221b3dec24b2c59ebf5ce0a6fe74a3469a1e9c4c9ff612cf066e627eb72a14522e74c3bf91ca5ff3888e16af39c9f0d7f2f8cbce27ffe698a089fd89f3cf72da27bce826f6b5a687b8b3a0b5795876ded045641938901ea2cf2ca62edea53fe28b5fada2b2fbdcff9899799640cc2cea255e5291d0f8c23bd69fddb2ea4b0776835c6f337dd2a169a1e72c5bfceb16cb6792cb829f61019f688e837f8965bc6266cb71f1a23cc4ff3d37f62a02b9f8dd4f54a35125fc36cade3629b44c5586f60a7b9d91))
(pk 8 23 0x1aed5397c6644c7c6f675e9896b79c2116b6e125609cf02cf8f6b498d3e3f70ca1455d69d1cec9ab0b4e899e92bb2a122f2dc87aa8db6abd6bdb9b4a4705294dbde2aa589f3cd351a592384a892e7e2dc47f77a0e4ad45ed6b0c5483758850573188ce4fe8b054fa84b11ed69979abdd9294d6ef69f551551ae20b29dff06ab53edbbac8720d421221152594aff430284946f550898dd86da9f2cbac5468ce0d73fba46e2a13d93569f50a4688a1994d56b08abec7b2ddaf4da2bd33dd1263c73a49))))))
(br 146
(br 112
(pk 7 22 0xa857a6a38ab620d7127778be97f57f3ff10fdc2b7674f39ff3fd60aa1b9cd6a14175ba49ddb890cfb04f1871d8f5a456647ea4ae0e895ae641994c07eaddc7720ccddb911eb45c5474fea71ad589d67c0399c386769fe4c5c1affb37)
(pk 9 30 0x5613263d4768e4c79c2b840fe08bf0452bb93c15c03f6e22eec6b6aac19d6ccf770627758b5b99fcc12f71b35515839f85dc965a7725175af2cece77a8acc9d9e32894a88e1fbd62db20ab6fb1b06695dceb1275790d3e3b73b093f38bd9db391331a7dce4e3b965bfe62b4df6b805ef9b377271bbb7e65374baa1b32c3bbcaf1589f99ccdbbdce6bed82277257f111c6a6ecf1db9b5c4e6d3736af049586fdc73ffd42b0db99bd99ae37c216d784d11d50a32377fcf89dd48eff36ca2508dd272e26fb0bbc360ea2547b9b8b542252e05e76d4f91d449c03892b03f0bcc2707052bec9d0d9046415cc0a5f367782cf8df2606722ae2534f3a8eb2b35a5c8e758dc54d6240e6ca346fd508c23f584f161c9e1dd66daa1754289ce433399951612fb9d3e92057ce97e63fc49533dcfdc82967b5a6b35e8437d33539f6abcf68e2d3da39309cd857e59e0cc23134939c9d2e276b2596b691d77d66d7b8ee89b78bbd3f7f))
(br 114
(pk 9 21 0xc375536bc9ec23236cf0dad8a261cfaf2dbbda512755113e1345750cd285b6fbae1ec34e2ea8f327c9f43516791caa32ea82b87e8a4c5dfbbaa25090664b61758c9b875a3a68af13844f9e6acaa9f1bba92d86e769cb8ba87b4a0d48dde07091b95bfc319b95e2437d3279b636138780feb192eb0d3173ad052bd2e30991dc8e87bdad1ef14dc3f2a9d64cdf39c9af6f7d74f8f73e419abbd9e82144f055b20bde895e2a958c91dd70f6914d5b0e190cc55d9a8d915766e356329db433d568a7f58d18c4e270570a5526b5cdf432777cb61203c7e1d6207f6ceba25319db26308c0f1b77e780e37550d93f1a21e9c6e99c87b7e11b3419b0b7c823632cde91ab36996b39c9dfe5b238501d3f4ba693a1be246fa5d84f7cf437390f515b17dceff612d74bbcac136fbbe879313774a4a310db4c07188ddcdfe5bd72896dad74a2f651551be9dde6b850db8f5c3e3)
(br 186
(pk 8 27 0x15a51b8bf74aeca69f5115fc603acb3da65b0ecdcafe91589612e45b50aed0cca720a43970da0fa8844b1b28f5191b82b3ca81456d2b8ba455762fd46fe261fe153b4a32af751317f4e272ecf1089d0cc3a2a504b0c153c33c2a5cd8ac6e4351da13f503b69ac149e6d9f7cf58be9fb3d66a169bb2434ba88dbd226b4fbac540a4ea682de1f1933abdfe2a5f218564316f6bb203d7acc57293f6d1a9bd5e1437bb02bfdac9fb6f59c6f9973a891ffc66b4bb9c19cea86258509a106f8f3c3635e750aecb65f59ba89a684332adb3cdc268f314a2ac3155b618ec4ed16d88ca1eaf50a7e6b2cb5c56d339e5cc31271fc817a883756c4650f4c59ebb0539dfc57fcea8661cf8565ba215b685744dcbf872b6149c9fb)
(br 194
(pk 8 22 0xf6d74f93bb7975fa05b316dac42e775bfc5d21d0f757f8abaffc6da520d5e9f9ac4e5d1be30dbfca8df87917162b76c708b4ec5b4b166e53f4cb3fb17ee139118aeba65b48d84db7ca3d8d175d4c336d4ea1bf19149f9c5bcea14e32655b5677c6bd4495e26470db75ad88f5f148b0f0bbf21427deef8d6d962a6f81e2e91dd6ef87a722828ced258b7ed3eb316c2ec5ebd33df54d)
(br 174
(pk 0 0 0x0)
(br 210
(pk 9 22 0x1751c4de750a7dcee6fe0dfdb7ceb94e65d45ed93339589b8b3bd2c4d6d86f44e775e998b1ca3baa28ac2596c686e12230af12c691c4dc4d5dee64d0782157b9ba81e2779f3cd77ac4355d7b930917534a2aed86dc9440fd4d6f14a3c426aea94fd4bfb3d8490b9d0c2eebd35c594db09391589ba56d1b629b95eda99b2b88dd66148b3e25bf5d60ab3f9b6ddb097bb6952bc26899486371a8bfb51d7f3dcee9713684cadb13d11c890ab4303bdc0f22ed2be6176894769ab8e1a79fa2a26f589f8d0f1339f690e26b685108ee371cc9da64b71b93ad346d98a6d3ba38b1bce77b9dc9588339dc6071bb51209fe9ad76e2e6ca8a73124d6d238ba9cd5d426493ab9ea822679ab4c8eaf2adc688850d4c73f35786f6bd812b69b8a8cbb5c7d53e6d2659598ee362566a21136d876d63ab967893aa1e9f57bd8ee13a1108331d856ba6dd33533efe1b84965861fb2a7c2be303acf4671ab6ba261a39db26ae286e27d110e378d68b8812b6e12e72b1dcf6531508789ab2771974e74c0fcdbc73ef3c2b16ccba1ad)
(pk 8 20 0x11cdaf72952e369efd097234e8b5661975aa2acc5919174a26e9e16a7e53dd1c4f2de514e27a2b2b693f5855ad7ebbd0f4f8c94af6eaeba136cb90f511258de3432c69751139e93095b8c2253dd4147b12b44fbb0fc9db4c68ab3698873c21f569b6a7d66a24e0ab609456cb7ac4dbee6f977b4556939c94ac337c3624f732d732934f1153fbc5f396521a2b8f19d4bbd22d4510fdcb6d584f4303cdf1b80f294b6c3b586e90971a98246df37513dcb749a7de6fb0b0cb6471ddd9eb2b))))))))))
(br 87
(br 199
(br 165
(br 173
(pk 8 28 0xe30107dc797afd3e29c82b4af6c33d2c9747a0b03e5934d8a19df571153c4fc77ca2ed282bd87e72c322811eb4c883ea7e92af7b01d198ed2a7008061ef775829d786afef95e0a4e076933f27c7216bba9d4f55fb5cbe4e01d28186fb572198d3588d2d73e8f65ded5eea036dce91d8859e3e8dba1e0643acefd759342fe7ace438ed0cb7037b4ad16908117b1ab80c5ac66ace95faaf9e57f222780cc7aff0a4aa62710b893c060a8f23ebdd63cbe3d4bf)
(pk 9 25 0x55e5757887fb5f38decde6c78bdd4378e63a725b4aa138bde89de878adfa57f43d9049afd5605cfd44344f0df5fcb80b3b692ce0257d127210eeabaabe63cad0f695860a02078569c0daf0fa4f49e310877de13cdb278aaf017b0fc5b8db0f1c0b6900f1056cf4ee31daa803dee42109f15c60b66bac559e5d38fbe733f430080bcefa8541416efbd8d7ab3ebf5a1b37dd2d3ac35781cdb057b9cb758eae5b35ae55677b70dd7e7bd1037f47960442d8a4a3b9b695d1ed2959d67561ec657a1cd40c0771b1c589559e9a2b21b3a9761ace7b370871d38e387b28ec589b6432ab5d87199145692721b849038e5ac301d7e718ac9a432aabf059c6ba63e1a2e03391bcae246297458955860324607018fa552e813956e458f01a6fd64513c6cdba33016687ef6c32d71afc862c4e4aa544e2bf5b8e63f18572b98e0ff257e1403a2f151ec7af1740b3b2790fca8a6a2ae398e7d57f47088f436780c9e368ac35086ce5426dbb7764adc16bf4aeaf25d3443a223d6fb8046ce5a592bd))
(br 172
(pk 9 28 0x61b0b2e1033a5740bd8c89b345601ea47c5c8f77b9308add4a8affbc54db755635d22b35889a5ce78806afcfa346921bf68aa85b723d4d692eef21d3f43dd6f966b0cafeccafc1a9ce52ca11386a1994b47d163a50043b4b15afcab16297a5ce29f1c0b71d8737ebc569607a3c4f0f2e9df86433d27fac37097d2e2b55fbac0d432a2c45a4bcd4f1d6c35f9e8b12e8aba9d4b20745c55949ec32eba4df2d555df24ed44d8b7790c285a5655ebcb3c31db6986afe235ea618538c3f8c36c89abafa49d231592c14926f9d72f21909ec7da235169478bf0d94422d5d6c455a1c1a61a5ed2430cb1cf7b404429158d34a5e35033710de869af263ded1a9b85186a2692981d8721daa28fa8b8c808d71ded2fe30e50fac691f4f52f01974afdc9f45259652e321b81779878c0d354e09fad84352bc3c0d71b092c9d0e7bbac4ebe4c6262fc42c24e9129abf1da1e1405c24b61951cecd0d1bce46ae795fa896c26dc15d5cfec2161e3986f721e8896e725e85e9d6e7163a54d)
(br 173
(pk 9 28 0x5d715a2d0306baa2a7c9204df3d9eb0d3eaf75baab79397e8cca6918424b726d43c293eb36dc2ae1a8f4face05424959a5c424329a7e0bfa21e04baca366d93f79df2f2790f0527fecf73114fbc538a43c0c4501ad12d1e766b12fd6617fd403e7f32a79b70365ea406c8887e57521e667e4892c09a89f0ceb2fc72bdb4cd0af68f02cf96b648f91819ff4b3e78153c01d9feb017cadef453515d7e27c08a91921cbbd675d7b35668bb68086ff9337d9878e47a28d95fb9b55f9741584ef978b793fce91ec24eb39842abf913e55ffb81b9167574d2d182c43e2975913b1d14b3c34f0c8bf0f4b31cd89a52e6f6bc622e149e52ef10ddf3e7a3275a2975395f2313811381fa95e0de369459c74d1666a15177c8153967eef6ef15a1e4bc57512e15860629bddd50fc723d153e1f8ac0602eac72498d4802aff2807f53e4fa70095997a81404070f149c80d5f80a5cc9c652bab4592de7d)
(br 175
(pk 8 25 0x3ac14044d170dfde2a89abd2377a2924db69bf4053e5da16749d2e2ac77031b7b48b3ab3e33a867759b0c9fafc9163be686eba9cefedc9f9fb9a8a4f3979e6d95e67d7ef68a48e7cc2778f1de04bfc3c42f7509dedb57ab71d6574fe995e9f6989c94ea87014d83bc7cfb95a25caa9ce534009de1e964fabd94ba59c78ac4d26ea4e87b3b441d81994bf09b28848761d544bf66db0d1e5327bac560ba5)
(br 161
(pk 6 17 0xdc99fa04873f768f7378b9ef8e9f277c887fac58ee596c5a60355df2dfb3d5ebb0f33bd456c3)
(br 181
(pk 6 25 0x4fcdd5e9f0ca7964772d7b1a49b292356e8621a984f9d8197eaea1271ae74f70ddd6a34b22199675d455c71e4d258869d577c9b788697d9955e588bed9161b1da5)
(br 137
(pk 4 8 0x1c656c36380d3e0a4d01)
(br 176
(pk 8 28 0x12c5a9c58a5eab9540e06b50671bcaf8f36c7ba9eb4bdd2eab355f1e3b95595b49d0f7b019f7533bc666e3a5d426c4720b650d50de422dd69674e13d6a7e9794fe897d603ae86f2ae6df1c874bfdc07033b2772b06fad34724d4fbda5e4b010deebdac712e849ceb26ea2a55370ac40e4f0846eb3a74c55762c9ac7154bdc7848f4f8980c6472a50f270676557934aadaf62aa1750a11465a9b7ee390a17e06ef6d0115757b25a7c53c75093b0a5ebf)
(pk 9 37 0xc35165d57e036b9abf6979543f4aec598c16c338fe5b127924493631a70baa63c28a49e5404fa3f70d229648c5136389cba2afcb6acc3ec9496e2f97678dd9d0bea58e63d7e6d5d27a57038761a2ff0f4e45d946c2919e18964e1f8d98fb40413a93e80a2ace2b94653e97c6c1d133b750da072aa8749f57ca64f0b12e2dd8db45416f7e271c30aa051ef64f213ab093d865f47a281958041a478be9d14ade5887f70345695d66261fb0e73b55f828578614d9709c8ed5e364f7bbaa4a0ae311194fa0af7478dabcab74ae923cf0090806e15d27b6e9248c914b71b0c14ee9f17c9e91a57508d939b7611ed4b68b75571be56643c0f3ab4638ece416b51eea2c52f01b6243815862a8ba7e4b3e84e6454c7c2ea97a7d481487a747bbc96cf5d31d64ebfa4557a3dd46f2593f37c637035c64bce98e3e83393382dfa4380d97dc0a5b5fb50a6db21cb2e7f36e024b68dae43c0dfa978355f956ae6112caabfeb)))))))))
(br 192
(br 165
(pk 9 26 0x184c235d761ea2067221e07ce43d2c4574badf263511b764db035a71a1ea62d21a1c9f934845aecb9dedf2fd6dc37b0aa905144ba69b654f2bffccae28a68faabdee5303cdb7fe3a4473bddd4458ad7e450b40d0c034576595f3d6519f84d0367f3877c651f616291e380287fa73aa8aa8bfe00f5d7e28fb6534fb8b52e84a211f8e7647d7eb5aee68793b3cc2f7758a5d0b6bf0330858b4828cb0c3f45c6ebc27d7a5c55345bc60d538e573963884ba24eb939b7fe13e13ffb2c736d5e1fb0ce5d644ef67843cdd52e721bafc9cdb63a1fce6389f443b1ba893f55531d5f89bcd2c722af1279772b567f7b1ae0c2fc1e6b9d8ab672ac9272757a5bb97cdb47876555e04d594d19b993c7275218edfea11db76e11a253189fa4f7f167a2e3849c725dfe4bf39c77d7b0d9dc517e73c33922eb8e5cc764bea39559ce075f801ebe7939b74527ae9ceafc3f652ace437fe01d72a9759e5a3be32b)
(br 172
(pk 9 32 0xf77bb624b1bd22c54055e9a6dcadd23731564f81a09b750b292d0fadf226c3c6992fadc76804ac0b2064f736c49608afe9a21eb7c9b65d1efe5b6221916513768ab501ae76989be5a44db95b9cb6515a47d69cf7c709f3ee46a351af32852da7d62695156dbb68ac3756e75a7afc6dc4b377b8ab17847325975f243017b4fa850f4d6389b847773b68ac1b2e7ba280d0517736d27011357e2aa14bd86889d45f2e2725d0113142d5f2bfbb20d488ee5f5173a3d3ee35f9cb36d0f0b1c22a2bef0a76bf714bc065dff09a3b27a5d3fe2e61b77c4d5e6da5eba39daca213681bfc292e3b0dabf0bc631db6e26976f4b92469d30d31129a7ed6e0121053b3bd74063b2d22fcdbae0ce49e886e45ca320a34fb38cfbbe10a49b713ed33f5c199617b99ee9eefdae30d488a581bfac47ac88eb713f2ca671ff36e2cfe5c88f614bf25e7ec2a2614f5fad27e2894fe9e0327348292dfee34b9252fc3)
(br 173
(pk 9 32 0x1baf4a943c231b57a7c0d7f2e819f0ad0c975bec8806da87964d7bc25c0d0f7e924c9be08a185a063f2471c036dc97720066569758ed194bf4036df88865a4e5291e300cecba522c7397134a84dbadff13b6be5671b453517e2bafc5d1740fdc42043c892c53fbb7bbcd62495237b9fc4eba5fec2e243516eca8569b727ca019491ea6b368d3e3687938852248e54f07607025334bbc424f63b6abf71cbcaa2cb4cd302afc9659cb897b4d4d7c24bf19a6b35a0157e9c03eb864fb7d35cffe6f769b3ebf27d39fe2dd367f52bd746a962e90cab0f1098732c3c870d51da3cb4be7fb2a1e5aa3b06b3e7c8fa15227b99b777c92bfb5da36510a455f8055455c2c3036bd2fdbd62cebd146a4f8771fa6824fa72e9a75e02751b57f31aed053af155ed1ba884afe32f27deeef1bc0687aded346a369700f5dcf127bc4f033da730f2ba9427bea5d6ee5f3da724a3d48f63f5fc35464923b14b974ace364d57a5e50bb7e2caeac39f27c9780fda5c6c55e357a449f0f3dba442e2af3950a2e4959806a5cd94d7685)
(br 186
(pk 6 23 0x18eeb3aa973018dea1ff679d75f8a50d666fa6e210985269852c76a261a7a7ea2c36b297)
(br 156
(pk 5 20 0xd53e2de5f48775f6f18d73f86beef73f36e36f2f28d830debf34cc9868442da4e0a97)
(br 163
(pk 9 37 0xee03887cbc06a7acd59c9b75164f4fc6101a88eeba75f328b536bfd0e2e83a192f3fd49abaa7edbde396b2b300ecbbc2f5c190ca62a78089c65a5b1068984f08d8dbc4fd65f04485e23299053cb2ab2080d11b7a643e2ba4c674531a17e86149975133b36e694335fb40c2fa9a48063be227b900d9ee93973fae97060fd56ede24c2f22dfc41eb7201c4a0188c72ba0ab4934a9892e5ed12baceac552219d9f3e5cfd68a4e5d2e2f9457fbd80b4dfaef34964529dd96b97434be4db2fb1cb20f68c9ec2a2079788636f77bcb7136e726969a5ed1cff284367b4a0d466bb6c4d5cdb49e4e06ca5d5c19be2adcb46d74be5c2d8aea0306bfc874bc4c6ded5e2ee5f7388463b7b6380d45acd3f27964e696eb5f8db3492e76e97157ee7f36e0796595a34bd66ffe33bdd4b40663a700e880f9f8539f98d30d9a5c6da5b8d2fc3)
(pk 9 29 0x160c00da4be57d16a02c7f77b27cc95eb3bdb1ebf16e79452c53da36f4213558345584db846379156809b7d89ea6889d03c6403afc92978d9c9b86d7b8da3361f5ba7e52cc37a2b38bf6175bbc026350f4f86fda56ed2a08344529d01fba08c87e722fca73d426df5c8a19f77117eca1dcbc846a9c1aebbeec26e53749cb287ee253c60685148af1b583730116d0bdd1525ec4ebf2e8b786a49afc28864e1357eaf4f8536d561ab0ebf3718d06309d7aeda785cdaeef37c86ea76f0aafc0ca62afdd7f249ce78d352eaaf7bb980b898c3f18d1914c37f18abbc2884add8ec3978117faf7ca67abf24afa1b7a6c32d0d8536e7255a1c879b6ef2b761177b79c89d2d01abf3588870b2209aac37a2b980c5f95f861fd7e299781e4be449780cc688b5f9b30c07d91aa1c4bce24c1f949101975055e370f0a6a55fe786dc5c86c525a72e2ca0307abf03d7fe97)))))))
(br 120
(pk 7 29 0x11dfe894c6537b16236c7652dbc8f75651b2cf5edaa1299655bc49635fdecdf3905b5ebf0a647e237c0dae2c4b718f3f4aee6ac2633b7a49be85ed72380cafe97388c5b9d08e06cb2255096f76823afd1e7481037b1b00cf8072bb9ce0bc60d8ebf9c98c9cb6f69fd9492e24759c559d971b7a41103c927d10e31aeb54677e9640f2ab3a85e758956f2dae914b8fb2f)
(br 114
(br 190
(pk 9 28 0x1d6b831b810ddea15ce21474c14aef636c3b7d4aee668096bda5721c4645adeedc76def40eedd2bba33753b215e7c19839e16bd19da42b9c67c2885e058e0ae3d029360ae471f4986e748646e5ad28126b98d8070f0573a499a6da1a61552fa590bc445144d3e166382bd7e03bd21137dce3b42f4c40a7d9ada01faf5bb6f1379b7d47816c398faa455f1e850b58d16bf0097e2eade756f823f6093627c2c224782c99d60bc405816d57e98a333183b71ea2322f54c98300815a2a7d5be22e902212191ddb7ad35755ae4d1337d38c68a36f6e60b1e9b8164cddfbe1bcae1b937a4833e01d302c12cdd8782e6f768371ab9e74a5726b3d76af46641ea4126c5733220a179bec2d773b3f68faa10a4c4dfafc37dafd612ea320aafe3c32120581d289890f37d28898da61f79c155fb9a7d77)
(br 180
(pk 9 27 0x88a7411b97d173dd484636eb056d1088968a3dd66d948ac1aff58bd0f6680f491461c4616528213dc1cc40adaa439a91d2bb3c1d56f7540f08cacbda8f1914ab7a2211aa33b3ddbd1eefa2a597a7f6303ac24e965a3d5e758081bb4dc6c159bd23181e895170d576e0e80ec1e936caebb2b7a574e03cc1804d82baa3182a574fa93bec584fb04617efa0dc2c9c6c15b5fe212984651e9070966e928293834633e8bb8ac982c138a5809b695c872b70661b9ae7b4d8703c320b1e36bdeb2bf086fee195f1f4378097d1c238df68fa1a19217f56d2b0acf4481b0ac3bdd280bd872bdab6b4c4c0f36fb2fa7c8e878adc689d80d4503b04ec5d9d933b7ff22c5c1bbfc19a7ec3c10de7c413b5780bbe95cbef74c4114fc5f7d03c3b1bfd8d807263be8760f7ba7cdc56ff1ea1e9f0236c38580b759de699e6682cec6c02643b3075bc6132a63ac52cbacaa0d77a1e438d8909b68502c6d38768bc50c3bd3177d5bc7d6798d2be224708d8ebf)
(pk 7 25 0x8e9a438ad44a425fad3ef4c5e23b9692ba4634140f1cb0518d551ee8c9ff962c1a8b4b56c9a6699aa1e82daa12aa1a89b6d196277959ae24ec0cddf9e2aa74557e712a3394b3d8c53142a8504a6baa291e4d4443371a66b3f471ef3f26d83285444d47d1832ea273f53a238482b1611d35659f459ed49d9830c1ba515563cb47053e8aa0b22c271ff)))
(br 214
(pk 7 29 0x3547ffa291792d2568cff0a6ac872bfcf1df949cadc64d08dd232ffba59e11a4a6ac9af797a89dbd0d4a8b2c968271bd0496e9191621aaf2d31478e656c28f6a9f5a0a9157e05a13b2dba914cbcb27d094b91c1621)
(br 146
(br 102
(pk 9 29 0x3b6ff2d42d336db495fbc58a8b59e221dfcb7aa2db5469345456a102a39dbe28271c8bf7d15db02b0e754f85b4c64be8aa2a12681d01bff9645e7669afe5833b77a858545171611d46a7ffcb54c63baad1e8922f26bdcbf9346560c14a6f7092dc33fa6d86a77dea113d162c56b27fb1660c7a022c6ec9ca62a15fffd459654456450ea90f2cf2e7d45ce76b7461b259058c193be425fa2b51a7593e64145672b6f3fe8447d1cfc3f5ead51a918da85b76b9a3015d545a7502e3daef4055a2a9fb8c1a3ba3a8b0b4c02263395b1e026ddae8a55eb27029a9edfc3d12d358366bf49cacc68d5a629b389a8804ac24f4471dcb2cb3bfce56def6c5a6ab211f7dc73af7804d93a2b5cab948f16d7b7e5377c5425c67796e39c6022af7479935b853ac8ad544ef2b68db542c59649f47055f0228275d7a7ccaf4ffa126256239da88c93f56ba488f2f)
(pk 9 36 0x97b5be5046478ede0bd8340bd501ea3606cf97d85449f17776eda2b6169bbcf45b3e5eb736ce50b04a44fa05cbc4cec97a5fb6f0c90bf298d62c4b84b3cf42e7e0315a5961191515ac6b342369fc5b1145c4ccba30746c92f9123f3cec1e2597220ea5d2f4fefe25fec567aa4521184459011771b4900b5fe5966359d449716f6f0d80acef64b2d5973fe5a5770c1b1c44f6a4eaa49da7e3dc5bb6f3ae53da7c040f62c60c22e43e9440b28848de5616a2dc8be9ad4bd3f7e8ad9e9762cb100d9f5fd042455cd6a7e36492af6384697a981631a7297b6e1347d739ab5fd224968e5ce75c131f4b46ea2ea593b20b0894fc6113ae4b39f4ca343b526a3605c7b5c9a59517a35daa85d51e5308a5e6dd5413e8f117194e917925defd244fa97964a6d31ef0a7db4b2f6dd626a26e76297a23e525f5d9e0b4fd8b36f14143cc5bd247aa108c22079178d68d68c8f951127dca3c8bae0652455a37ba2e26c72d75055dbda9531b0ac2ffc7a7595a7))
(br 190
(pk 6 31 0x31e7e267ada98b091dd26bf1319c62828b50c76df3f2196ba4b700858ad9139138a2f6993fe358d12c9f0b4c554472aa69aedf1565e0b15b9e3e9d939b704423)
(br 104
(pk 7 30 0xed553eeac5b3ca64745076b4c9b7154b5b5c6e944acf0a4e5f4230f4ec4d1e2dc66f5159b6d3516d156bb809d4cf1024ecd51ea116e6e4e0ddeaecd50f157386fcc56b410b9c39549a9f753b6980f3208876a6d7776f1c96a393cb2c3b8b3f22a7f94307fe1aefc42cbc7d)
(br 82
(pk 9 26 0x2446a7a5f019168cd5d95b953129934912a854bc7ab22dc5911cf22ecd3d05017f5c783a1ee5d70df56e5e9143a3ce82971b1636262afd6ba3583050a428b51ea2c5bf67e514b02c45e9cfa6c2657596225eb8b29a34687b690e2ac713519f8ad11765d25ba5fc436bdbb2a21bcad68dcb24fde8983a8bb8b5bb5d8b51a979354b3e298e4fe3c041bddf46e7f16e557193542d7453cb7a24669d2d1b0e8f62c4cb1392983abb5a75a582b8c9a8e510076922a44c43c506f8b9e38bd21d163c87b8a0a981ad43bb2d133a017b84e215b9c711408f5a89764c7737b7bbf4040f5836742b01a23b89b16cf2c4352c4db695cdcfe0ae7259ea3ad16e71978f53484522c4b2ceba4248bcb416b9169b8c84b3aca1ea98b3f74ac1a840b84849a5543)
(br 194
(pk 6 24 0x1f5426ae6eb3dca02116eaabba4a6a823e829b1a13d16f67ff8a35d968c96f2f0d168f16c50bfc5ffedea53f2a8491d9d)
(br 202
(pk 8 39 0x39fcb48c55d44d7079d6d4c5adcff5321964e7e351238c6bdc9a75c51e583c2f11f50bc6e39b9cdb352717759cb3fb8459fa14ecec487fe43e53568947d2683ca64b7b629a2cc47b9890a4aede67554bea8b2ca956f01bb3aedd44b3d925b8bc1ea49a45e2551f75c8f2faa2d94046e013e8848a8600b9a62f6d7f4145108bf1fff9d19de26c764ecb2a91f5252690ffc8ed74e3ddb71f5e588565247bce8faeaede928d9648e556f97f758ceb2aff468c1a976f1091c7d2aa880f4b16f5164d35603f4c5359149ba4ac67fe7895dca7c49aede5f57f2c91cdf388744223b18866ecf11803be9154ce28675fb92c07aa934d5afea2c215901fa60fa6f60c75cea2affe59c428dba3b3d25e9)
(pk 9 42 0x3bcdb15d3cab4a6e2f16f3589a97dff4949a45e6ac634db9ca8d5082954faa2c69a88adcfd9517ae5975b3a7ae2c590d9e4708c42717b863b3486f72c183c5443c48bedcd4d0bc432910cc4215b7ad56f04d5e2d496c59ea85a62a3723b9b0e023692e449cf37c43d705f5a4e0d76ecd7351abfbdb495315c18227a3dd1568c194eb8bc5bd46a62bfa92dcd542471b1367934df0b77203fe2dca5508bc5d5cca77d678991c14e2b6f6b8c80b288e7e06d63a4f1535aff16f73f9ac4bfb9d1edf4faa11d54cb714f5c653ef49c4467fb7c420c683d8d8b14d1d9fa313fc40a486878a84b56d1dd6b162d47698dd5ea173456bb3c0f9f884df31b0808db29ac59d497f8b722f4962399fe03ac72c1a4b9d4b6ad45e285ed70a6ff9e4d2acfc861913758c1a7dd48e98a1eb3935cdc9be2911b098dd3dbc2484659df7cb))))))))))))
(br 104
(pk 0 0 0x0)
(br 80
(br 192
(br 146
(br 92
(pk 6 22 0x49e6e3466c397ce538578e26ede97a93938f5b7d27020a4f37c5fbd8d824edfa6d27cf9af2e2da2af)
(br 120
(pk 6 21 0xe34cd2098e9d77cef71affb9c0b68ab35ee13df5131692445be8b805cf482239f625c0baf981e362ad3ca67fb1d5e0abb5129bdf1)
(br 90
(pk 6 19 0x25dda5e38d657ac3625eefd167ebe776fd6cf350c5fa26f772ce79f3a6bcc2f76dceb6d578aeba8896971cf9c49b72b2ed4e2954df71)
(pk 9 33 0x3fc05bfc715a9ebc762d7c35525765db1bf4e797a2e911aeb8078c8e15e359a729f0aad27c29a35165f52f2c954d1b5b3d22fd1c523f2e23d648f64d6e36ee3bbf419a2eda5f4562a97b17141cf3ecff2e2252b40344ecc711c5612d74ae45ecf5b3455bf59cb2fd7facc7745cd682552d05e63b22b12ab31c9984129f21d76b36d15f102bb7b92d48848ad35a5e559640b98a8ad3f29a2a3bfd448bae054bcab194894d8ce3eed3f61d8bb4fbda5745d04a633c58e5a9177d9ee7ce2baf008e4a5666b668981cbedf7db3c3b636b7417fb5d2f1ad566d15acdae6b7598dee2a6fa7d8e0d055789a49b8470ac585a6b0295dc6f6b315f1190ec48d7e2542bfe797cd8e559b0a948acdf718a6cdc717e91136b9c827db8d2acebe6393711d059ed731bfc2a7346c5cb84f114f98d9a45039b133aebc0f2962cb414ede52493dd5697b7d14ef7acc88bb32ec59dbc29681019c5ff0ef461bbb0253ebb73f8af96eb4bf8876aa6ff487fb9029f1ba571525fdb1daddbeba4a6af5d98d2f71a5223))))
(br 186
(pk 8 29 0x2f97e537480a967891e35ca62edeaf730b6442135374a6272a532441528147ba43f7313a3559c3f2a9f9226407af0d4e4bf0a14d4a898d1aea5056113aff748c6e789194bf7313f05528913bbeb1dccd4ff2b00c3c8769a45676497e31a9fb3c275ca0a3d5edf7ac33c4a95be899adcd772e1dbcbf52c629371af449f0c026c049b28c3d4a918a986044c6eeb3916c4c42145296c31bf2095aa723775b5894588768a5cf7fa5e630fc1e29d96295cc4ec38edad35d92feb1a69e5d446e51c331a78d1d998d2f35cc673cb8de125b2793452d9a704d113c4ea9e209194ddccd6650c6b620c37c1888aba5d62dc3c87259a9ae44be89850b25bdd94577348b26dee7f4fcd44905ed4c9e989d65f78876f5b0aa50df4c372b5235b0a6243d13b)
(br 102
(pk 8 32 0x346ecb249e6b6b872cedb550aed0f25a2553649cfb46ded1a90114cbaf607938a7fe339d339ed0636ad35a2b30a4acd2f6fd2781e52b9f4c5369efa1a6e0ca527a3877e5a5c27027b1cea64b27a8b0a69f5bbcd47fe5294d2d34ae05f66ae585351615dfd91b75914f5ceb2b39e7ea4c7f74ba8cbc02b6ac197d648ac9e4b978ee92bb252a97184b5d2e5a73cfe6bf49ae971ac549d04155ea65f40bed45345a4113a8f3252f69acec21dadfb04e38ca298c1df3f5bfd48760a47091dfbc0496abdd91b45516f79f8a7f2dba49a01eb19239d95b2b6f36ed72725e1da6efa47a79165c844b698d673bb2eb262254a7ced66ede39476ba5ec6852a993f0d11)
(br 120
(pk 6 27 0x8e7f812d0518d75cf846d77cb8d8e2752acec68db6b2227536d51048f780bd83f9dfea24727694ba2571a491ae0f979beb189d)
(br 210
(pk 9 28 0x9559b5b32f59b9c1de29db461fb4d447785e60af7350166f58d335eb7797e4b1ca84d68bf566515a6d8d629d11251e3075a72d559a6f6f22e77ce29e784d44a69e13974bd7414c12898eebb9ec76d6520c3f4559b4cacd20ad3dcef60ab8a24be3af9eed171749a89b5ac8236f3b7d6731cac4dc98ef6db9d7a31ad3c3575b5a0d8b530878921fce6b531f86b55b9fcb17728eb15968489ae9add560f06aba48f25d62ae6373b1ef9ce49eede8addd458eeb4dac96b910bf48d9a909c476f8ef27910237e8a68073c6fa58f2f9d23c633c0baa4b7b37c49778e5a2e95b287e69df4455231d4a98991c12474e5d5167b4d2eb3529bb897b24fdd372c256359e5f4ddd3cddd94beed4bf39cee42694ce59e13ce97ec8a40aa57bb4c6e2759fec4fb314d11aaccac77d7143bb8ed9064d699ac8aef3bcaf6df3852047e419bb829ced1dfcfee29d3133b0ed42419343f699384653f636cee4529efa24a2aace74f34e5e0157b6d115e05ed2f27e79b4248351130fc6595635a6a521)
(br 250
(pk 8 27 0x296980b1ca48e6b20c96d3eb39017b7654596535c6259bbdcb6f34bfdd7d7bba5835fe416b2faf6765d6ff6faaf15b9ff441ac9d9490fda647b7ce76913e885ff480bdc165eca7c94b5dc2ffb6f390173fba49e27df566cf52869c3c555e2da5bdc837f805a7c616c8e9a9f35b2bfc29c6a54bc76659620e5ea6459e2b515d3b304dc3f393589bd6a5f2e921e45c65288261e316aa5ba487910a0a9a4b63925df7495b2b1a4fe994af901b2315c7ce5f5ed99515a4eb2df3f835c565719cc8be4d28e01a8f226b20cd2fd69fba88ad9e761365e36e3017b59bdb62d1108dfeca3b1ec2bac872693b5dfea5449d2c6b4cd2ff5a97)
(br 234
(pk 8 27 0x29d9b1aa559b658a7f1926b779a94c0793dbf2258d4715bdb6cb7f98d2489d1fb42024a531b853e699121ce637dc6883529664441a497d06b516f69220f76545965764f0d0634fd9783c9ebb5b411939f6b1639c352407a0cecb9fd2bac18eed964f50f5992da4eb58b36637cad481753dde2744cc6bdbb221290fcd622d8afe74f34885efc6c8acc9275a3a6957773fb4e95db27a8b6d26bf4b2f72fa4734aac5b3af688bd69aef15bfd8e35e309b85de6aff12358d994cbf04d31a269f417bbfd75b13e54a6963b691dc847725d5a29a297)
(br 194
(br 206
(pk 5 19 0x45653b457ef3a7c15de4d719abb2f77f94a122de1195653)
(pk 9 31 0x120aa2a1e71a144fd7598634df03d7a69040827bc8a769f0153427a6fe935d1371db4ca421fa5e3f4db06296e648cdcfd590ab55b7784b2aeab25bf6674f835edac2ac2644ed892d930f5990e034ef9c6d83b86a25739b626c76c422d3f8566ef0a81ed621eb6e72ca68db0ab595bb62e776cb5d66ef26f64079afac3b414f93a0436dac6e2da5cbc2a0225eeda08cb6263ac87e92a1fa60906bbc872cacdce8ad35df188bc24a6979d8dc54f682967b593d975ac03ceb62e9ad762a266349e20e187bbc5b156a438e76b9f209adc643b2483ee3c97a73d86bca4b6edba5874131a2547adbbc8735396ecaaccae3b30a050b6d6054b75847949fb548b39a8921d666ee6fada5eaf6989ebaa51de3b74112a6e76cb44a272fd669f5d21d8eda29d33288c2ffa44e884d3719d9053ca57245356b8994ab36d16f765952f34ec6fb873905144fad5e3b7b4d4f9074c72d5e87a7d14db5913a1d2f5d22ed6391484a571a38077ee597ce64aed52ad4bb65bb94c5f93cd62f736a38ab7962a12367a4dae5874b4c12d8d4956a9cb29fd458eeb4117ac18dbd577078287ef6eca2531bb645bdb2d4ba515beb8d7184b1daa5291c528295db6394d8d18d2d1089dff))
(pk 8 28 0x28b2e906a2295b396517ed4291655fe9fad6c920d2ca2fb2417b01f94a574be55edf33d99c99c6c53f9060d1557ec473856a2976b1c36d85774c6d9b42a1c74b5f5bbc6db0959d7ee47099adf2fb6fa7cd1c3c6eddf2a7c0aed7531495d96cb2bb6edbd05498c3f4563ba42314a9442277fc3cbeb8af751238eda337c4202f60ae94d1a935a6cce419563714fe009a70f5229fdec2373815ad257493c6db43f75ad94af71591d6437176aa92fa10a3b6a8b7d31b659343b8ad297)))))))))
(br 162
(br 110
(pk 8 26 0x38f09b6d62a4ce7b4e57f38086db6cb666fab48316f1345bc65b8b2b69f35f4c6fb95ae2dc9e4dda979852e36f3a5af1616cd924db4b968a8b69d2f0e90fa26992fa351471942b6125fb59a2ad13cfc25469646de97b5cdba91ec553f051b4ba8b16af0e857ae1b6f945ad81d4716cb7262d2ccb7b22dea35949e4449a8f1683c549fa372149db0d85a6a24e894df26a2a5ec5abdaea6270a7d85239644543e2e248bad4790e0201364f749d32e1153a94bcf8db2cd362221e6ca652978edb53ef76f803db7b1a965e509e9a6a8f1da5e26b3b6a7ebc4e0ee18ecf4a9437c31aec91f8d3589696ded976349ac34ba3d12b991)
(pk 9 36 0x1235e2456592bcc906637b9b6d351156d0549e72d876fad6ed7970755f5fa8d764aad19be267672b4a019f008440f0b605853f45c9d2bbf55edf9aa1e0eb0e6313150a134733edaa29f861fbd8165541a6c5f5ca8d4bca2e4428d63d6346130aa89f1a7245b6119e7eef45025878d165c27b1a8e57b6e1b4d454a0daa536e592adfa2a92f4919ce53f4bc9a630fd158b3472e6f81622d6e6949056bf4f9cbe58b4bbbd44cba33b30d953e278ab48aa66b7444d24d16e072fba4652e12a295da557956530750f45cc68a23319c796b414651721cdf16f22f1ae8b1b7a7e634949aa37d8a35c680b7e18fb6ed8aa466f917bb2b39ca4a2de8bc8ba44c6b0b651148c0ef65b2c56e313195a4d8a3293957115913833153eb54c916dd2f1c83ae9550b605358188b8ccd0119396ef359f4fd171329935d3a300ccdb81ca2d912a97db2dc60e82ad684a223b59cb6d336e2bca2cc89178b7a5e1daafb1693494a64d797adc5a124f1e2712302ab4bd2515b8c54a60e8c9547e3596cb3816d6989bdc561385e345167da9465911b7bcb77b4dbf43c651726b468f494d43f4fbdc56265524a2eba9))
(br 146
(pk 9 32 0x2d2ace4d8c86a8afcb71a31a2fd2f04ec775b6b16a2ef4937c5fe1e8c6e9104952a91c231d8987e9f6516b5bdcaa37a363bf4b35f318ac25446e2f99167ca0317afb34311917e634e264fb92cef408c7795adc9ccb674444d3f9134665d6ea4a2c231f8a48eab13e18139d5e7a713643939a87e9fd7015253f4665a2b3d0e8f414a33ee303be6934242335b0e14f405481d371bea5fc4ab8638854e6532074a899bb69172151f99ae273ae23958d6abf629512d48bbcf492d71693354f9ec7eaf23b2a998f9e4f8b7da8b133cb6be53da6939a355678d5640ea49239fb161fcb872e7366b513d7b96c558531b6abd9e471834f898bf1db8a78f496694bc0e43bdb62d9e3d4d06bbd3f7e848e74b0935017ea46ef1ea6b172e31a494d95eca447e225b9ca425de7afdeb3a7b27ea8fbc5)
(br 186
(pk 9 23 0x3d96ccf120ae90f54ad27808045bbb2f66c760496f1d0f0b614d6124f75a256fc6442a4c72d86b523bf64d7ca1eb32a3bc2b3a4e211961c1102009b6df88a4762fc9ec7479325e97135ed796acc767aaf3521ca41d133d126945678e055b33bb74621084765bc369ec60adecf54c37aeaf17e3b1f8764f2d8dc885b09d1b8ce53f4b8d7364d054f579eb6a8808bfc3072042922a424138ea2e30d44c3c765cb4af55e68c0a4f5b778b624d70287a5dd62ce07087e72759d8b7a62d9096700e95e9b38d0f6784c7e39c75128ed30f7d67407908eca7d8d61dad80f094e35ef21e5615d9a8b4cf7891ef6d32d9d93b67a458643d3a88855e7aa6a500a8b466de31ac3c8faf1b9d2544eb1c5f52166450f5116c8acec2b6d09675be81e535a4fe4a67426d6f91ba5c2545bbc5bcc6e369b1c4e969b244425a9fb76da605e290e876d62b3d59b5ca692fb3bc24f4635b5c65ac724b2e47d13daa9ca40d3b2cc6343b52e36b8842ddc85bed31d4cac47a72b3a978e5)
(br 126
(pk 8 24 0x9493d0543db2c0f1b96de6365017b73f8f4078493d950f13e3426b6f16debe2a1f8ab8f9121e6a8f22ef491e7133d8104b5b897d76443fd8a8dd22327b721f9c7946be73281139f81c1cfcf6d6c3a327e8f2b3b1cbd97e1dc3f27d4c15ceef93c53ce8a9a855ac9f95a75a09c833d7193d84b66dc9a2a0f35c886ddee9f346964f07a1e4d979c80efbe24be3c43dfa7a5a9f14f6265a2a0220e459d15cfcca4ed98484723187d9bdd9598b7be14d6b5779669648f3f88f4fdc4536db8c49dc13b2c27655a5f93c9ad337cdba8a5e5bc70915b35bdc771adeb3b662b43dd6123b29b1d4a7cbad469c4e49deea263358b59be6dd8e97b096d678b)
(br 102
(pk 6 20 0x1c9b41ea65bbde3ad71a5c04d6397a8a27d101f9d005ea2a890cfdd24d5989a269dacd9d16e5397a22d7)
(br 90
(pk 7 26 0xda39b96c5f8959968ed67132399d23851b96c564de369408c798d3e3275e38244fc89e97535df6b8bf2951ee9c30fc54914448e47bd36ec3119c9a5d68cd3212db96d13d10f2dd69a592d7e92d9d1649a24e95b910c732e708c9a5d122b1b7eb689b16b36996f3c4d5f4f4da47233a8c53ad2f2f)
(pk 9 31 0x9cbfcf00b7c85e76db22f72385f8472fe7ee5de48d39acdb6d9125c05cbb651769bbc6797eda7b1ec8b280b95ac59ed9b762db73a6d69a38a6895df4fdbe38d3efa678b64c8e6f9d804f4198d937cdae83b97c71752416eba3b393d016743f59b5c8ce37c76534449d12c5bb34fd5bdde3b1562dd316f8ce3ce8e75c91a39c6a61ae446b5bb5deba16a9919c71aee8c2d931ee062ef6536d13c4402dbae3248b92cfa377e788f8e630fc1e19d7b697cf2f0f6452f679a347691ca44ca9ff6a8a8061e98a2abc4601402f4d9656125b3b3da994ae5ae396dd9d1de6cd6f70908dae07638c93ae0e298c31c9d6a44067f943d3b2996e6797e45471a65e420466535c6d74dbb8d67634ca9e4407442adf224d8e63190bf7225f14e40ed777939b76961845ecf3dbb3910ee24e442d1bbd2ea50849d119c0c7ed96abd152c236516b6ce7da6d2db6e4465db2c4e93e76211333de80fa63dc5c89d972c71596fd21ca3a5f4462d7566024b48cd6fd092c8b32e457794c24f5a6e7396b83ae367ace7e03cb72470c658e630fd2f4d))))))))
(br 146
(pk 9 29 0x1d92f4467c777eb4c56122af759a8c79ecd92fdf5310151dffd4755252f0fca62675c7158a8d84b0b4664eaeaa3d45ed3f137dc68bf13aadcc6e9739c05531ec2b3517b8ac8fd7289503cab08c5337e7ee902a0a7939ef991e4ce936e2479d26c6455249f1bff7236e35fb9a8a7c664b1f0a0827989aed3eaf1a898db0a2eef35b5c6b7336f5e9f1517d2b309dda61548d1c4735bdeeface70495a8acda6c2f7fd27e594bc8777acda6096ae757bf644d7ea71f63084c44ab06a45bf6b775abc4f36262a8bb5c36770deee52a24ef66e1b219e3d914ba46cbd8bfff8a2bce73de12fa0cf94b5cd712327b08b88dfeb9b09e7c8ed22617ffe144f2b2084bb20d48b9939b86b2ebb8a17feeea092398428daecea9c1345faff55819fe41e715bdc24551729b0ee358e15dd98eea9ce7979ae92e627accd8369ee463ff8575e36f2ceba3397b01f1c3)
(br 114
(pk 9 32 0x5dd13963bbb2bb3e1fa845d23a8b5c6e8bd7b25c4c6e67bfb4538d3252817a8d84e1e054e35e19feb6135521eaf4d738dfa3e8a2b9dfe43d68d38627aa8cbbef928bdcdda533d0799efde5b27051227732acac120fc28add45a0cd0f45c92a77b823fe093a6b97e414f20c7818c16b0156badd81465745b1597d924c2be6412e9d56a3ba2e376fc4da6a25b9f3dbcb1942f44ad74113a43779a40a244d45a6ff735286e9f8aa4578967bf586e7698ac14b65cef915c5eec59cb20cd664bad761bbd1ea252c22e9322f5732bcdc48e881daefd28e694575de32e646714a4324c5f87f04f716d7a5dd48e37763bf0d4a7b7317e529a8d4da72d8c9631d8346caf5d3535bc6615c78670e4773a4a088b689eca35fd516f52dc3c33dc5a90f5dde879ac3f1931aed04a46ba16130be7d9fe5bc526aab14a1cf6cb25290e41a1e630fded863335cefcff7399ac99de8e297a90f414e61309bad85e33a49a5550b4dc6d2be58715b9dae87b3dde5236267b968afa86d3cef19a37cf8dabdd232e3e73594a85042bf40948e35e743da5508ac6f51754328adb9942a25b2682b8d7b9bed)
(br 186
(pk 8 33 0xe3ebc45b6d52b0a7c86216b9d472b69c4c5b4e825f52a85b40b0f16f8d844ce33eaf167d8a686d715734fd666b4ba45fa9a75e38056943cbe9f6d7e99fed2548f3acc863b885aec7735238c2e189e4d293738f4c6ba21ac86d70fc9e82fd3575b9d4939ed871d86478a5aa940bccc7cf33e8abc49867397c768f4fd9eaf732d8d9c8dba1b4625d57656099cfd40cea5852359cbe8ac5247f1eb191b18d1252fc9d69e5391bb659c6ea73864bc1ecfff)
(br 194
(pk 8 26 0x9fda055d75b8ca56d7ef962120c20fadc7b16a26e3b0cd59c6f735bab63a60e30a47e708e7ef6d8a2b4a4a3b85d71d16297622a9f7b89b6b1f086beb1342a467205da3f42f1b0dd56c69a79060d15756d7b6529586929d7dc771096d0e23923fd34f624394b9965c69f9a9b84fe4ae8ba375b296cc34f39649a75a97648311e5e4388ebad359b0f79ce9190e0ac216af3e4b69b5562ee19a7de27f1d15efdcd36d6b1ddc6b46ac20ae37b38e1e27c702815379c8bee19af01aab5a76f38f0c9a9fb48548326f7cc305ef1abb23bb0ddf6fdec54832771bbcb6871234d9dd5df953e1f98d15db229fc6eeb7e9cb8d08db2c5f96c0bebad65e82bb6cb47bdbb7a294aa41a81e5d52f19b277bf4346553a669ad1089dff)
(br 202
(pk 9 25 0x38ccb09beeca099fecb6b3b4a03e7c43e66b09a2a7c9f5ebec23b68261f768dd5fe6914e517dbb827bbfbb4663b776de70ae1e27f9b23ded8ddb54cadf14ae869ffecf59ee5b43699becbd6522b77b460a72a7d5e82368bd7fe92bda8b8c8e87114a69adae3325b5d5c6a4d199175c6df2cfecec7bc5211add5cc6d0f15807e5ff49545c6f643a73fdcd5ea50bea4d743135f2cf11fc54a7c9cafe61bda35fb32eb7e732aac2767bdb29e7137b71211d50d3e6be7fb93e7c860d48a5f6c4ee510fb78859ffe57be5429f759aed62621fb93d744d14a6dfe7bf18e35394dbd921cba6bef1764a2eb893a7c6dd6696547bbc9f8455b88841b3c535a37f9751c285257f19dec2b395ae98c3bea57c517d5327b1db5445d1bf73dd34e6ef4702fb14c84dce368c4d8e75a6cb80bc674f12eb5bbfda3c3)
(br 174
(pk 0 0 0x0)
(br 210
(br 102
(pk 7 20 0xe5b44d4c7771f396bd8ee4e3512fd0efada34bb4812b4d74471a3e98d7e586b3b2127acc4e356b7521cdab5a6b32868a909da5cebb7e8b65be8b768a4481e3b39f4673f1a5c831d6b5864f03ddfa6b32b1065a0afd6497d7b6d1682908928ed32952e056dd743)
(pk 9 28 0x1bdcef90844bf52ee4d6298287bcb1ed0f5de3174a153953eaf75084a6298fd67b1ad746e9a108fc4d10c5d5f411ab594babaeeac719528f643b45d73e98ba1256657b2eb6baa8da2739cfc643b338e74d6ab1a73cb9a4e4422976906c751d19451c6b057eac68b64d5acd9ed33adae0a5d158b64a50d44734310d475c489bce1bed09bae2ea919df4f73989c708676d682752b3157cd2ed31bd6e3f06a9ab373a4adf1567b98adb58e53a304b9d8e52a2d32ac8e92b6a94e4368789a8a0b4a371cf3578a9bb94aaf5d93a5dce273b6528251878e42c790873470d3c355f21fde8a239339a7049dc0ad29285d87d11de24aba95f8637115346e362863baef5843e317449a5d4e34e3761bbc8e560e50c8eeac31baac4609a1b8c31a8713c1e45cf7392cbede8943f3294498aa2a49a568ab678c9559abaabdd686b0609d191c6e6f846ecb0def1c5282343da1379c8e4365755b58e5a1f9c9d84e543715325d411b7878c9b3d1359ce14c7478fdd45bb4da4c6aa5527193476fd511bbbd92eb21e8eeadaa34865836b23fdc5d52e98c75a26520a7ba1b4cd68205f6cf578dce7eb6d2153))
(pk 9 27 0xde41f598ed51d92d4e5a7d8e87f79d7429289f4d3731e8b598559ad34e4a652ad8abfd0ba9b2e390de86b42af0e78b65ba60290cbea8b4bb62374dd714ea8b359abbcb2b3d1888f3da2625b394d211dbcab4d617e94a9763bbd665acf3b9b5233514a1549236fa17ed1b5d74a5638dc9a5b6da22c6a3b99a6d5e19ccc7725d4574b6b0c5fb7d3567979e1be995ee2dad6ec3f73ad4b46d72b18e3292bdd428252ad505578b5544dcddca9add745a64a73b98e42416f89ab621abc6e636515d72094bdf28be519906e9716542cb7e8edb5cb6d4a2d616e3975489a36afe61bc31276f1a3fd6b679c68e6ba7dd7845975f79c656971ab3d44a3deefb1ccf4310f996c6aa44861ef4704964d56c52ed30e385549df446b176d6b7fa148519239a46e515df61cb0a4f62f3c88cb92eeb2bf2c2ceb94a1eef63b6b622b751909baf4594eb6b23b8d2fa64524656da0cd9a895c53eaf4b8d91dd49eb42a0aefb696c642df6c7521be9b9aec6c8e7b52a2977d6cf213b)))))))))))))))),
(br 178
(br 157
(br 145
(pk 9 30 0x32fe5ae43738decf512671f28ee7779ada75b64e28a3a8c8f3dfe788e3f2effd1c7dddef4cf320b39aff365f4cc99c213d4e53278db7b61f93dbacceabbab259c946c5bfdfa536bf35177c5711cf7264e1711cdca47bb6cbeca692ca3a56e4d04a4e326b1ba6d1e9994b8c570de1a3b9e4cf29430d71dd1d679b597ebd73a8844b15cb43edd69d45c1177dc51e8e1b37f663b98f4cb5058bfc42ca6385ce40fa1b75dfeee745cf4a515c9f08a33fc1f71af7c9ce890cef473e5ac51a97381a4b373fc2ec3421ed3afe8ea5dce2ba66dd2d02f669e58e77b0ff85bd9aff4b1f2591bddf8ae6bfd02ebc0bc79a8ddf6c705fdcef4338bda2b9b1727bdd279ee86a405e15fcb297cf49277560e8d96fa08a17a8b6bb621fafe3b2788b96f270b2671363dcd572902c171dd7f55f74117ec115ec5e175fd572de4d22bfb27e102d15ecfeef12d6a3a31d2ebe895)
(br 125
(pk 8 22 0xa3846cb202f4768e5ee93884b6973e51f2ed67a08db7fcc720f8105c9c91c223a1cf9971911c99d14aa58f947156b11d0c4e2d4881617a3d02f423bbe48e8e807d8a7081ffcea2dda63194f82e7ac2c755c0e8f219adab9a3bfe31acf4f8ee0baae4d488041ca4764f3d00ad2c9b603e0769afe89e526fdfa6ac38b0685207fcff3e6bc1ceac59ed4e68b3cc590359edaf24b612a2675a1086556526a2a076bf7)
(br 105
(pk 8 31 0x144cd1b00f54a5a753307c42f2bed4639ef4797cb665e66b4fa3ae708e4ce4758d112982cca1f6ef54cc4ceadd2982c9e72540ccb27b2acd7f899ac8eadc2b0bc72170ee599f1d4ee8e9ac55a71e474cb9e2b9ec8ae92f68fd53367b16071969948997f15b87e77475a34882cabbcd634a5915d64dd24909ff14be24c788e9e4579f06c3e04f7cf2e150578acfed3a0f94ca5d4372e7398a8d1d21a896dde4d73e3851a672ca2b2b8a629f07cf7ce5b2ffe87237a7da33a8cd2fd474be432780aace27561b38ac92d0aed3a72f62532d53db91951196c580915def7e7141f535946fd77a2a444dce55bd374639b02c594ddee24f05d148afce5fc225db1085ad67f0c5d4ab2964b4154506b0a5d14cdec867a5b7e97d3ee779)
(br 123
(pk 2 2 0x77a3acf)
(br 175
(pk 8 33 0x374755a2d6de9d5a419cb3c9af56ee55ff89ef171c40c66ab8852e267d5ef1116d6f3ae2c02f78a4d072f2b4ff877329456aca5ca3b52c134bc38e31ffa7566ad22c833951aabb3df25348bfdbac5b59940514dd8cdce9144442977fb175e75ef3bc37fbaac8ae361738a2b8cd7ea5ebcab511dd15ddf1e51a7839602f720f8a2e797e9af29c6334bb9d224d55dfe213ac4514ab62fd88af94dbb3c9ac5aaeff48bbdfa6b457bb9cab47a928e1)
(pk 9 31 0xe6351b6da597b8ae518d71fa9acdaddfd39ca335a3cb39e6785ce6f6b3fa3dd4b247474d75e00a8e7c8ef782dfdcd6cce366a0b8a71c9e6d834b2ef0a5dfa34b739ab6d3bd0ceab612f9d11bf8aeb3eb1add36eccef6c72cdeb3b77e6525b1973835fe06a8c51fb8eee2369f1cb6d1b68bfda8cb1b5af30d68ac8ffe60b471a9b2df504f6abdacef6d69d4bb1c1f3a85a7ca46581cd7bf2daadde3cda173dfd85b5223ff8e5f11905c72fddec760429c71475e19fd1e792fa3a6935a85ce50adbbff63a6a3bbf5ccb3cc6b9f196f7b4e3ed8d77cd7383347774597b73a2978dbc75dd6dc9e0f9c44be63603c68d93d93f330fcbe7be60f93fab346f72e297b189b5ccbe37a985202bf56c6750b1c7ac79c41c493275ff097f1ea0207da3ff34a38d495fafb9b42f15d6e5))))))
(br 159
(br 145
(br 117
(pk 8 27 0x12c6d96b5287da90ca8ce364455e9d15776abffb1607ecc51fe9fe8baae0e599b228c845d87f3ca13b0a1ff5d87cf2c94bcd496ab9ad1e2166762d4cf672fe49eef01fa142ba4596933bbd1e4b2bf2d112ddecf43022dd24acd1e6b1b7f95065ee9fe6d8e0b2868945abbd1e7f83a3795fa246e955d8dbfcf90f8cb059bf72c36923649ecaef8ae148f29345fa29519ac0b8ae31a1bd44d6221298c6eb9bb6629d9602f1257d5c8ea89626be78438b59)
(br 113
(pk 8 25 0x26707b43fb1d2873c1ad3779b62bd4cd5ed9a566d3b446a863d35218ef2d05e6aa677b7f8df1143454628d4543f2718ae71055218cb46f8bddd8fd72d337b56f37ce2c63d59c5c321706f0b9328868a35134794f75c364644c426f82d1d45decb10db90e786c9457eae2efda9591aedf94b528d3377a8bf44816beb622ee3798d8721c443f1945d76525172de0ce5bb899be1bcd42ef617fdc573d9b9671d7f95)
(pk 9 29 0xb26f44f41f1b26ee509ad3762b9f215b2d9e2c864dd15c8ae432a9797ff6cbfe8c0ad1a854443793d35a2be52fed763015cb37e1a6c8ef8539347ae9168aedf8987ca1151268c2b45a693366ad522d39fcef1653037e2d1123bba97b24d63bf750d15caa66d965f3d07c6585c4af4486cf35bbc0f6b97cb54e58588421b166b5ddfcd65913adfaed9b15c43998dbca5196fb61c19a5722b9962f838a449bb17309b2fef5de0f80f0b19e22846e0d5df85a6f51a542acf07d15d3328ded87ec2a34458b6ce1527ec2abe8d9aaae7a32c1649ff0de6ad3a32ca5de2570b63395637bd935febf92bafea325dda33783396ef84f4aebba28cc6f17fbec381de0c64a2a453fe5405dd84aaef6c5946ef8de05e4b46652863083ea37832ac54173484bfcd849353b6cd77daea21894b8817bb998917ec17fa1cb7b4bcbe16b3f9850d1d356503327a3337bbc0f93dc522dde8eb2d137de0d7f4cc9e389217f37890c0cd4603d5bc85de710fbfc5a32d9aff65bbaf)))
(br 135
(br 112
(pk 9 25 0x18730fb4e7acb737f867f279edfe19c357fd65b9d42bb733d792b2c6c79f6ca32eabb7361cdaf48742b87cacb0c4acbdf8928b45709196bb3dea9b6d62dc38321d92a13557b9b7ebb192482e4f219573f9ff85b115e1264ed7b59d87acb371469bdc5b5ed2f063cee7f1ce65bd94eb7eff36c9ebbc250952c6ac8ab6b376e2b8f22432cd6bb2984b0bdbabd00ff68bb8d355db9add4541704ae6b3b0e6e5dc3dd09ff9567f51b4c54b2362ca18ff51a1d15c6de21ca1ff8ea3334f9cdf8903aa109da21dfb922bd46c96d698568b7390d15c39686b21212945945c57096b3b7b094db5cefd4bc55966ccfd7f9379073bc257a6b1b2fa327917d3d69b3c8319ff14687267b1083ea3123a2159099aa1b9cea6526c969fe9c715c8e83e217f8cbc54632d373dd86487c1f9864dc6a532bdcf1d698dcff791bc67085b86f7e3b6e62447466222fbb12a3fdacf5ce790a89389b39fc1c366e5d87c598ae2cc6f28d0bd330d3dc207d2f03ba8cba1f72b9fa35efc7a6ed89b6323f5e8b26f6a783a16986ca77fc6c6bddea1359530eaf519fecbedce3abd7b3dec41d7fc5726a8a898f)
(br 179
(pk 6 27 0x32a5e693973b4e97c5f245d09bc0bd6673e9966add4a2e0d5474afb1b03105d8b0677ca84a34cfdb8cae7fd786f0c53328df2d38cc53b4f26aef285e82c9e49)
(br 109
(pk 8 24 0xa113e67fe68ddb425334575d9645418fea6abe68483287346cb55ebb6d4573e4dcab86bc8e781cdb59dfca34aee2740f2a59baaac37756c567746dc0f093189817956536cb59c860f96b90985c26bb579adea3cea7ab31b38b0ffd765f923a3125f6651859ea19cc9261359b58557c697a0c43fc44f8b63c62bb0e63193b64db3aebb4cc05ee41f0a9b9b6071af9cd1ff942f938e484b16d1b3c2c5ace59ab5672cc27db218a2f8bab2d1966a667903a454255aec872f18b59a3491648b592d36c33f90c6de43a8c6b1bd667299a45a66dbdb5d81cd59565a067519e46b7a06f39f2fd72dfe66d09f2272a9)
(pk 8 29 0x59956794dde55b4c6ec3a842465bfd76e263653d3fc8e96be75cab59d78d57cdffe9af15f8aece2075337c7cd0b928476172ce1786cc8c79e7105c49c5ce8aebb1909ef1ac55acdea2bbfc3945dea4aecb3d750943df94d7d32336b9acdf457097f958f1bb817b334817cf03ddebf97cab29be4c5f4e5abca65597c4d420b865b7c1394ff376ee99aedc4af0b61da6ef3ddd0073695c6594d94d6bea67df04c438ebbfc58706b62d3091bf51af45964b5fac5bbc86a13584824dd57068b13cb357613e2cf579eed374da24e435fca84379e0e6d371a8da84e6168b8dd2b993ad984afce85b511532ccd927885673d61da6bb31b882e1f1ea9))))
(br 125
(pk 9 25 0x1653dad4993505d674cc189a9b06d3ebcf6338b005f7ff65905eeddeeaf4f6db0abb6fd9ea1cc58a7fddee67bbb7915fec1c8ee68d31b05c05ed0e5400fdffddd8d1fb6ea9ff1fe6f55d1d8a0b9ab03b5db77a5eb35164f2ce101fc2ef6e8961bfda92fa452a0119b2b95b9915267b15780fecbeaac077b62c837b6abb9fd5e7bcb663aa5759b516ec95786ff636c2a1af23ce2cc5e98d5a58526fc23ce7ac8128d63dc61880b0bd4315775039aa672b763b982e158f779e52f5a5996479dd25933c59c9e81d9a452a45ea4563d5cef2f81317ec655fe63ca968c1a5bb4c22d03af4db5ec58120da66a01c7096a58b05cd49e9994eecdae434c2fb4a93395c0bee80577d4d19ae07a6794c64d03ed58e5ad3914cae392a1faae0a5b77955cf452b77459e9fb607e11c58b2365954c4d0bfb2bc563c35dbce88640626f14818a7efb4afb47972dfec27f91402a5de6f51a4fc71ec63d44f0b8c7513cb0817a333781c9e95dbaabf831ef773407756394b50068babd1aa671e05ddeb38ca3c0472a5fe54377be6f249b1d6897cadc5442ff6fcf28fe61066c1703832a40b589)
(br 165
(br 121
(pk 8 24 0x5fcec08d597f53ed46b98c3b89dbda8d4ae5f0fa3c5199647e6b082e455fda82cde6f5295cfd0face0620be4594596e3494ad0fc0e29f0607cb1778b21bda73c9168300f199f9a03ff83ff67b56f4ae07c264f961d9a914d5783059fe645292a34d7a8eb45bbc3f03879692951188b204293219dce4328b356a33a9afb68e84346b1659d644a352275d1a3bfe1941805ceefc23ab5cdca225f632d3304492f07f20b066889c7a87d2255cd5eb9065f1a51d32cf1ae105c559a6c32478c94b5c6583ec2bff10d573651b4f)
(pk 8 33 0x6c6abfad04a37b51125ab7835de718a07ea0df332737bff1abe50e36ad147690eeaf3037beade5f45779bcf66d35e7fa164da0c50ad66ab78dbd266039b2fbbd47245fd94a3714883a7bfeef512f8110837f539b3728c87e5f3af833ab53d14665906a404bff2b88b9b1a91597686ceca47ced03f521f98d50650bd4ae6eefccb9a634932945abdd9cab96802b4de5199ad4927f9bc386c8364b8c782e3aa90fcdb95b96a8d3db9196e2073dccc383158a6abbe51b9a0b9461b026fe3c37e0ccac92905daf1851456ff779a7b0844bbab51471dd16e68edbf0df876ee29ea6337c06fe2d2edbc1a2ee61f83f727b3945ca6d5ace71492fe95cd8b63c36c3b50dd6f059874f7799ec3bbc2e02eea6cc95))
(br 179
(pk 6 23 0x12f21e3b74f5ff95ff96bc176bb6a2c5624d77bc90dd5a2b8359e6f3c19e90cdba2b8356404797ffeb16abbdb286cca315)
(br 175
(pk 8 32 0x7935b0e75a257a9b6e55b5d1515dd5defd26b1662f631eef9442c65f109ec5d7be5fb422796dfce2d2284dfec69da2487cbb47ff84b58d1b5562f3966945761dffd4ebec6587e7f8598c6cd7ba2d21051e31ebf9a4420fd7b6bdbad98fff61c18fdf66f04a6a8f0fcd6a4508d89b3e3eae508f3d51e490e0c9ee28e8ac4d4129ec2c4aee2796dea05ea162c7950fb2927c5328fc477aa3cdbaa21359913c2e2846df8e528689adfec5996ccbb212442eab81)
(pk 9 31 0x1b4571d5b65205885576674cdb145c65b8dcce75263518c729fff64bda4f7227fc74d6698ac574ce7335039e5c7745193385c2cfffa6f36c42ea1bca933b9fdeda3a63b5649ad2fa11241735b3d644762bed2efbc5db6e3cb77ea419aa6616f1262932c45d692cd5abc706357b4ce03c2c25bc85ca10d76ad7b20d767bd7e61bc5f684088b9b7737b4bc56e1bdbcc6a1b3034f77666aedb56907ce3e4a7d95f1417191b017792dcd0e1abaa3ae6ab17d64d592d0caf1e76bd98d9a7be232a16ed82e52d616cbc526ffd3c188542e66b197e93c65b7777c7863f56526d8b287a2c38cb25fa69a3f620fa8b10a454650947edb9aadaed96b4e9466b51a5f4f956ef6d220d59d871b05d1e029b6f0dfecf906ec5a641942871a9ae28b7f5cfe47437e8d33ff9cdfe56e0959ae202a269c7b8e2be5)))))))
(br 156
(br 135
(br 165
(pk 8 29 0xa2d2ba2f7f755bf0d9df106714be8f89d1b24532c54d72f8eda377d15c8fbd196826bf6f6797d19f61b3714a3b1e517227245291dc928f011b7a3a5f47d60dde7a55cb93323b1ebfbbe377831966baf9ca782afcb3cbf2fcc8a03fb5338f51a3e2cf2d80e025b1b7a666dcd9ea09a97f528fba8f6f47cc9e45530f91ee22aeae68232c05c69a4921617f6dd7d614b9a51d13a6ac6595b2755fd15b1348367be3488b6ea763a4567b08c417ed865a5d548a0f2feebc47966a3e82eaa415294573fcbf6f0a77996f1d4624529c2ef3d7c8ef459ecc37f45759d0542df92cd46ddebe2fa0b4fdd229155617)
(br 169
(pk 7 21 0x1bca455154de0282c20149e2dd7517de60a4351d73489b255f60d95568d429125a394680346a4ff81f4fa8d3d297b8ae6155e7ee8eca60ffb4116e4b23a794894f46ff2fa454714ecbc47a1391eaa8dc73d437a2b91f9b177f)
(br 175
(pk 5 14 0x1e0d1edd355fca18a368f8dca58b4bba956ff)
(pk 9 33 0x45478094585d426dd9bbcbfa58dbdcfee2f3182c517669e3b162e68f9876225ee94c15658a3f8477ab8875f43b9c6cdce5e163fe7caa87676fbfc89458ecdb2fa2ded23275c8706bf4d20f94c889f2c2376eff424fe2cf17c1afdb31c70fb64e8d60d22857287746bfe1bdde3f4d3a30d42bbfcd51f53a727e80a842cf68a9129b75fa9c4e021713e3cbe89e4eff6107d9edd7eaa8c6745015d83e6348853beda4658d96bb66acd7093df28f52356e9b6c9e7ce29d2a92ceaab15617b6c5a186ed83a5364a3afd3d953547f893b5db38bd1d2f89a7ca7fe451b411303c5fb8dd722b197d29d2283acddd375c8dd47ea6ea3bcefe39ee98c824fc49fea52920da2f17e9c43a53263d454df38b9733068f12454be85c356a377465a66160693b24a4bed8a3e1f0d72bec924766a7d04d5ce6bc54780b997d36436aba3c1f058cb23cb142b9cd382e98bc5b9ab51a8eb9ca6c5bf4a53e2b8be2a06f0a78ee91472adc69b11dcc2be9f474d2a352255ee8778b28d23ff91fd30db621f0ed49ab14a1a859e559728b36cd542edef92cddbcd2c3149e45971af316f25896be915f26ac966b7e2641a45cfa3aa34d588e86cf77bf4474baa897d58b2979))))
(br 127
(pk 6 26 0x28a7b1ca6e2bb45cf46c8fd314e9513cecef364d7bf86dac4b974890d848fe77ebfc194cf15d5ec044f37)
(br 123
(pk 8 31 0x313676df9249349be52d1c57037f59ec390cd6cd3cb0cba44a6c705c32698aee63baecf236e8b881e5362efe0b699a89c2e4b08e16315c2e691a4a21788afeede5f61cc692513b0a742e60cf6e2c9190fc96a4074a6a11dcf2a236f48a3afd6487fecd917f4b4cca5fa32c91bc722ba8c7864b082f59df2bb196692cf2999577476911dcd4168f69cb896736d8cb25ac4e8636f9e457ff8f8f744e714dc293564b012b739374aacf7e8082c9c6f92a1248ee8f87663a9c32e271ac7ca46ca3cc6c2fd0161d154e9cc527656e4e03199115309ca51f06a9de20d9bcc39d8b7239c95ba851fa2cdd3763e8abe9d5bbb7e32d2b97cbf8147a286d8dfa6a453b1929a894c57115efedd3745345a453a89babe9bae20b0fc3a796786dab668dd87f6510b89)
(pk 9 39 0x1666925e3e5f47b16ef511dd1d7394c76d32dc572961d14bfa3ab1a6dd1f03c96328a3b25d0ca2f8c5761c9ee748b3cda3ca4486c08751315d8b77948edce02f4171eb9f188a6cf5d67c23eff8af2f7647c98e74bbd553bc976c4b65f48a58349e8faac35c2df513baff03ca63b05dc544131495c9d25d492f3339813d699b19f8ae457e713dda3d22e310c8eeec7c973648ae4d87f67545773fe8e60d69a8a3a917b7ea7791af1f0390626c5a2eef25bfdc60b94a3d9abb73b0e912acaafd3c9ce05b611d3e383c833b240e03869eacea2778de382c69c389294aed3ea4f1347a7d760ba3ed416f9862070694cc6a2c04ab7b7ea446373d4760b93cdce7a10e7122a6aec590c771b2465cab05e3acc4d42ff0dd1ce544375b16dea2b8cb02e3069a9e51f27e1))))
(br 173
(pk 9 36 0x1ac1b00e217ea5fe4537f22b53e53c62006c6a8c174d55165f59d198df8300e6e395b84e7187d2253c76e884d682efad778dbf2377e43eff1086549f3df33434f20cc1a121c0cfe6f244152796797ca6ff10e399e6d6d6c5439b97e4f2820b29a3a8b97c366442721f8dfec6b9b4f1466b6737629ba25f6b77e465fe2177e667b07d97f44cfc1f78834fcc371e1a37c834128654ed21c8a6c8eaaffe29cd7e8a52be48ca1aa320b50346d3cca3236ff0cfcc1db8b1e03fba820b45298851ee2fd2977a705e2b8045cbb2416d1ab7e3831073bd933321c834582e29ca362b10263e6ace4f35c2025f91bd2b97d0ae72cf96672b70043eca8ad89cb7831bc25e6913c9163c216b1b7e46fd3a01519ccd342076cd884165f59c8750f347b503e033546697cf26b6eea1f6a414c7e6b68deefe1c8a6a171cc8e874d4a3013c9bd87188d7bc52028f3582e519a73c37737fbc214287e51419cadc2906c20949c64c20a48a0dde05faf42965518ac4383509ac6f23cca2e0759d9e0b05dde999a9f2f49d8499d05fac78f89036ece6b6af)
(br 161
(br 145
(pk 8 29 0xb168851e6a53153751c2a17cdae8baae7315ef7b605e2cddf6b30179262b9ba4b1217f8afed49ee3d15ca9a81eef95b179df2bbe4ddbd88b79331277f7ec3915c981d1719647dd8552c6deea0a7d97884bdd7b1628cc3f714e2391ed9715d22c968572ad3e12a15186dfb2593e11ed9505176388569b8888241bba2dc5899d8bd76f6d9e96267b30b7f12ac385c550759a53ac397cc63771c93d)
(br 125
(pk 8 28 0x45c2ef6d8ed3593126bb1cd78e7a8f538271c6b8f049b4961ab30237eea2587135d80b1d1eaf35f7877c6614398e3d9526706a7cf9c7650af537967f016db8dde0842e8e239b79a7c9b6d601087dbdb0691dba82cd63dd9ec334087db6f6d8b6d77b8c9eeb5e3d819795e210684b465303e3c5347b1d957635d783e7aead416f574b1ad3ad165634b60d0385a4da95ba3351a47cab36c5d483da25bc829955672a081ded8348e5a21af62c26a1ef55c26d67501f6a31126d03e4c095e03354afdfb3465afbb22c7938af3)
(br 165
(pk 8 30 0x64c574ae9168b92d42d8ace5f61ce64122e1d333c1dfc8a3b78307031dd32ccbc58fd4e7354cadfc570735b97a884a50ae8af9a1fb53981ddd7b60d6c4e417f24cc2e1bc17fdb9bccc6490582e32d05de32ed61d2ded897c451869ca2b90ff273ea5f027b63a71a9d72c78b4d78c16e5415948b1aa1c9c6972353b8d5466ed8104a0ba2b3d92f97a41b082904a16c5743a66cfbfa2e6fb5cb26310e3f6130a0d14166afd9b79a458a7524f7b4aaea91c22df2d6ea4ce8e97c659c9e416438878aeef614cc92b3eea84e24f8e4b05cd4a816f1c72ac381c6fc5dcce59585051e4ee34573d4f)
(br 123
(pk 4 13 0x6eb95ab3967d97caaeaef7320c96c7)
(br 201
(pk 7 33 0x65077695d9338cb45c16eae7d332a9e5de6b0c72b0e116af50816db3890915cb296c5ad452bd7d84afe33aabd462d6a0b8423ac57e299b16531e1f26d6a6d92cf2b46b42c90391c8336fb14a8c5b8ae2d6dc5a9cab59e5e63776abd9295d42e323bdb2acc643b16e2c2c3a2ba7c17454f)
(pk 9 33 0x31dedcdc6ef69906c91c9a5d58169d6eaec72c56e8748b08b2d94f5115fab05cdb94c16ddf910b1cf2d350ad71bbc9dae8b906c901dc0acad6e8846582c9dcc2699cab51a755505d152d6630fd417346e2048e8f63b4ce35e0b34642a3ca0dbe651a3f29ca78e66da2bd90643b8d7af84b7537554874fb0eef63b965255acdae7792ca562f7ac49e5f61c9c190e2b103acf8b8c17456a21eae15fc51eb515cab59b16524f20d926a4b456b610d20745f81d07823cc1dc0f560f93c72d4cdb97d31c8453634cd354b1c71c2e05e57346d632cdb6959c3f2db4ebab3565194b4d424b352cbe52b977df2f86926658e5b59cebdbf61cf29fdd09885ba7905dd5b2d76167cfb5a8ab3da0e51eb31960beaf64e0c5625182e4e02af00b5b8ddfcab1ac5aae9883bf5356a2c65804def9359d546abb8d9e0b9bf71a7cef83a07dabc1af2f18f3aed0b3d4a335abd76cf0b509ec858b5a02ce44ebd669e13eee2bd))))))
(br 202
(pk 0 0 0x0)
(br 198
(pk 4 7 0xb5b9baa2b8a8ee0d)
(br 165
(br 123
(br 121
(pk 7 16 0x969d1991c7623a056f14791f258cb7f85ca3ef02f3bc1eff196379e57f23a5da89c174665f911251f2d27e7829916ef28d6758d322c6a4affc49e2919bfcd84f8bcc493be570cc8b7b1960bbfc42734e275a349b0b)
(br 109
(pk 9 33 0x1ae2333abceb80ae04a63515cb4d7189d4dc3bfd51d8aec29c0e96bfe3eb179aed65fdd2fe4e3f35c2d0bc5bb2c3cf53493a98d59641e1db9b0e4e078dc51b259cdd2d78331b9169d429dbb70fc18afa289dd5844e4afae6b1ae2969e6fe6c8a5fe253905a3cc94e02275f7e94799cbf96e1cc24574e438f9fa68f773c956cd61c15175dc36eff37b3387e558b63e6cf10ef9dbeb9ccbbdfcbe02f7c6e5198e0ae8a7553919e1245ab39feee83585dd0b0103f3c4ba8c5ae62fc16dd8ae425fc6df45b3cd5bdb06b7e8bc4ae34df28b2d3b074c621ddbffcab13ee9bba0c36f22521c9377043bbad53a6ee6d5abe3911dabdfff4476fedb8fddd0558d45c1d37c3937b3f68dd5ac6032e0d5cb81fb46582aa7f36e5b22325425f20efedfa2e0d539dad7176c0fe6714b96a2e4e66b98f87728c6f8466dfdd56ee8f6fc6597d5770445f97fe637c1e6ad672d16b1b3d642757f27738a4570ec074de32d7c351f16ff9c75d2e6fa45ccd9521c96b37be17)
(pk 9 43 0x17474d205ebf94dfaef1925a73cb6eeb0b65836cd4f6713a79ff0bc8fb189f7e998dcefc38220e8ec7f95bc2e6c0f02e3f77b7e5361cc625c7c764fcf1088fa71b23b4cf891fa10eff7b3c830b92ca35fd862e37515e3eda166e9bb15ca36d10a865c36658776a139b8cc3b349f24e1fafe3232cf251a84d774a62177eb97c325f3b710e29d6aef347b512f11b786c2c3a71d960b9380f79678170efc397f882e1dace8c114bb3c3b36f7b60b276930f221a85ff3abba057782e6e01e6c9edde714394b9878a2bb5cd95be8472bff7a448affe21024502fde4f1e3753baa278e83331933b7e99a2e6a1ccd9390f1d39bab9285edfa660a1a1df37ba3544e3122939b86fb7374cb5588bba840a3232dbb871aa98082d1fd4e21562b9beab176e72a1610528c8375465baeeb6a9)))
(br 135
(br 171
(pk 8 32 0xfaae51d9fd22d4696c772abe41d7b6ff36ea45b7bedbf0341d33329ed6c795768ca6c2976bc11e91d3dd1a6bd5c1d2aa96103a671f00e828f3902712a9d97cd7cce0e9b35d3c7c9e810b145aa8b5652ea355742b99a73e0ccd3b61deb9f24679a8578f99a6774d8a58a4776a47d05bbde650ee6a8f9570ce5f222477fecfecceef6681792c3e1ddc8ff377db8ea5f5c3ba78bed72128cb243e64cc5a920d7b64328c66c4a040e4f2c8cb6e92c2e0dc1190c5bf066ef86ccb7b12cb21281a56e43a5c1c0ee48089b8f06322c0e91e6cecf471cce023ffcd313d2c948ed6c7c9b7b6e96c31e38a0e63fda66e62dc16fc9616fbf977922de9467b6fcde1bd22daf5)
(br 179
(pk 7 22 0xb632dba6ccf5f1b2f8094be4de99876cee0722e1dd7c0eb60ef19e686f64a5da7d86d199a6ce3db3ba1c37a8c379a41ad4f632cbe1b02039b82c178201fec1a792487064f65352d82ee5de2d9a8cb7a28c772d9f219e3e1efb53)
(br 187
(pk 7 24 0x104160e8a6c3b0e914cb22eb9e9cc848aa636c54f2fa2e1b63233ca0ddea9b8dbb71db8c0f14627226a9be22399af48b948bae0d03b243b9af9a6e3c9aa365f1bb75959a1711e3b78bc5c6cd57f83e5305c42dd176cbe0dc56e97c1f05a496b35970e0cc53907cbe9aa32d48cb87413cf519ab541a5232379975e3eef11d8f23cd91ddd715fcbe327c87dd4f25194f83)
(br 227
(pk 7 20 0x20e086eaba92cc4a0f8dba0dcfd82f35bf37e6f23fde287da3c86797783422ca3ea07c2ed89052d1464a0d6c8f8775a696bb67b5b16858dcdff51d7351f6fc6e0beea2bd0ee02f92fed)
(br 235
(pk 8 34 0x37e2847782418f86b5af46e06c523bbce7b7e41286d0c41b9618942dbb111d68dae97067da0704a438e6851f6673e7ad9754be8ba3d333be696de0da3384586bf97a433968bec56e4304a5b6edb34d6da6fe3e0d37eb4f973474a4b41a8a72fd9f3b123a8f923e4ee8fa587a0941a1c1a0fcf51ea3e9165b779b506438257b6c4de1c6a92d4b9da226968cd599abf969c83c9e36ff299b1290cb7bf91eb58626fe2ee91e179123cb52ed1bc1a668b82c059ec3ba8b5ea62f1bce5b7e66f31e85d1496a3)
(br 243
(pk 8 28 0x1ff177eebf2328b9cb3abd16c14880e429737e8bba37ff22ee07413966e64cae2d649e4d637834e5a299601f064ae17751b177158a459e4d68c5eef906c96d3d3a9bb75174ae72cb79af0637a2fb19b4243845b691c966b4aef06c92d8de8bb12fa3e388f4774666961cbe20fbe1887782d76fdb6e6b7e6fe296d48d719a1f3cc660b27a294fe4e40fbfc22c054282d8b282537946039468ab3fb37fd4b6de37083c95b12f6f3)
(br 251
(pk 7 26 0x24592d1f03fb1bb62ddb05809e41af065a1161c181e41dd505c6632f37999b0533f905c6f453e46e8cbf925b2f361c9e1de3dc41703a0b7fbda6632e284b4197c09b33c6f7fbaad894bdad91fef75187652987065b910db9359f26f3e7d90d1f7a1dcb6dfb76d2bb24173d4537e6f7787779063b135883735f00f832dda037e40e8ae637a3ea3)
(br 259
(pk 7 27 0x7cb773c65845a5cbed68ba66324766739637a28d7bf06fc939b5bfdc4170836b024397cd9f36736863870dc8e9637e6f5220c8b9bd6cdfc7cdbde669490e470582e5b6673968acf34bbe3c5a0b2da3e360f87068ba3c6e5b6f219a4e5a66f4dfa8cdff5)
(br 267
(pk 7 28 0x1ed22fdad3ded20d1724b5d33396ca6dea8c82cb637b7e7cc50085c71df905fedddb4928a0b96c08c9b106c93e4d6792d4d52d6ca2fec5399c920b9cb4cc6f45d8bc1bbc35fc8eea145ddf1e5186e3e0d9bc8f9a7e504f9f67ced7f946efe638cd241922add99caa72d4695b24b45f346f1ba2bd1ef5)
(br 275
(pk 7 23 0x6c4052e917b6abfc9a506ddb08b7836fd141bfb1227741834383509156cb6de39e79207d1f1f3e51c47fe51750a0b5d22db17b2d9bcf6a308328547ecd6dfb0e37bc1aae4b453dc7d49f3de7cf523e72d228a43779a47704a9166fd06f6f437287e4659bf792f9cb3e7da57335427aef05a28de32dbf82010b86dec07db3bcb672ce52b97c65969a52ef68e7cf8335ed)
(pk 9 32 0x3e029aa531ba28de1c18628b83722e0434f5062d8943795c0f8593cd70b41b9a6b52adeef28c967a4f59dc417ba99804c8042e359e46f76e95c1745068d68332c7be0c52f068b8ce1c657a18f500f9e9f2a7dacf9a37bbdd492074cc651761de0ce5b7e1c182ee4679ad68dc8eca41a1658c82edf925d4168b04f95258bc3e4394f352b8ca66c3a2e32ca348b239241672dd496c9778de0bbc1a2ec4e2eacd7b7835b1f2e28204314505d227cee9bbb965b37e06a0d22dd35ed3db4b1c7376235ff8837a324afe0cd8a1f64b778daf999e3e669cb4cc8e843225a8f914eff26fc839aa188179e3d47ffcdff520906a4f93d48a6ab7e72cb60b2380f3b8d7e0cf9eaef726c47a83454d5011960751994311eefde0ca182916eed31e21d1f6fc37e486e292c7b0fa28de8fbc1b48627cb90dcf90f9c8ca2ed25cddf96fd1f649a5a312f110b25d251441b59f29e00fc9bf3c43ff9baf6a377baf3)))))))))))
(br 151
(br 125
(pk 8 22 0x1c94f8306548c41d77b3f9876ef2945cbe0f817bab3c6408c9d8bbbb74cd312f9be49396826b8e1481249a41f63298653cca363f0a4cb246323b480bdb0693c6a1f651b0462a57398f29ab42190fa2eea361b5b0dcae452903c10d79a0c6a966503efc36e419ee87ceebab1cd9ca0bf5922129cd3bcd59a824f450b9b1375ae3b10b2bc1b6210c662d724b9b177f94cc2ddd3979e8a2d7a4185bdd3e435b12f8bb6b3a2807283e8cc643b9774137eb54fb)
(br 121
(pk 7 22 0x18a6a80b0e05e66916b95b8f9070477e5f3e4cbd5edab0be0f1497cf3e418f50315b7f6795bb9605d16b78dfad5ffbcef56f4186f3a9d993decffd1d40e8aef6a648ad73e4863b87f980e0fb9a081e99afe0b8318a9e0443503ebf127a44420be6865cd04c6b39be7830f9c57cdfad3370e319fb22e2518c49e6fe29cdcb39b5247aa251f251b7f95c59e8a5bed2ba9)
(pk 9 29 0xd83e05bbe5c9efd0ef28cb0b1017bbe4bf068b8b43a8cd596abbdaabfb5c8af14ca6a3120c65904d84f828bf3ba0de516f50862c936ce68b625d079afd2997d6764a2a66d18310b34e78ef0772b34ddcf3929a284467cb82d14bf87c081f3f45185dbfd326bc577cb5be50edc865062994ee24a783a95d4994641d0fc6c1168c16cf1ad92720797d94a5fbba53005482ca76735e661b9aa8bec23ac948b6fd07d83ef064cfba49335fa7602adeef73196189a8e40e089b30edfc509d530fd1bca37341ddf6a40ff10d8258ae45703e7b2adba7bcd77f155c5b2f1d39a5f2437fdefc71df7f73c12a2b8bf59c19bf5df3f79a2e18d72d3ac381e6ad964929d8bc73cd28d22823b665a179bf410df3188ddcd1945dfa457e6ef962fd3a820e9464ce48c2f61cd431526bb88ddfdb902168d863bae2c634a2b8d515f8c5bf8e63129668634f61979a49f93d2d51bc3b9ccdffa58bd9a313e55b876c250def2783ef1ac67bb945b46ef83a3ba44a63b826fc0431346e41176e3cbb70c4939a45cdf137ee2ef41353919218bc1781e0ce73368cc198cb8ae36ed71e0fdbaa82b382d23ed8cb61ddb8d8a4dbc03469f27a1df4fe6b158dcd248f063bfea8d558b517df8ab71475bcbd417)))
(br 119
(br 171
(pk 9 27 0x29adbbc0bc7a960251a663bcadf8b71e0e8ca5cd40e3fc4b275b34ad194ded46a64bfcc47aef80ac88f6adde643822d96e48e43432412cb4aae8e8165b76cf4adcb63aa21893c52e63efb620ccea87cdf4e27822d518cb3be5b47465b77416ff9905ccc9bcc91dd7f3b351bbcc8707476ab8cb6ee6acd7c868d2e31e00c5f92d20e374c69d6d554fef90cb6e83877b06ca7f99124ec5b5fd97464ba1945b7d3c1e523f25afc416e4d80951dbf9bbb98b4f6f5da36c724166fd4dfa04a0e147921aff4e1dc12946d3a378a3f0722c245a5d3c74a3ddb1cd676fdb14ea4b39771ed834b2727717745dd2991e3a16ffe6bb962716ac1b6f23ac92cacfa351a1ddfaff550eeb6de296fc6ff74df32cfa756c439ca33822d39ad9461be5ce7fb0ae1dcb64cfedf8b609bd46bf5e904c98e9938c7fb)
(pk 9 26 0x2d31fe48777c25ceee7f39df9ab59c36c73358f928f31c226fc37e41d9f2b7dbb745c659ca3d492256e6ad22e854637ecd392b74512cda8cd21dd4a3b8701a03eb3f8681fa1f903ffa1dbc96bb6a3754d28e8dc621b3e56c12d8b42aeb6cfe1df8e0f1020f82d870ef2818bce5a666f0a2cb32c67adcd33719d14724e6c1b37a0eed95748b1b356a316d2362f19e59015b5bfe45b1b80933a2fe9ff46bd157356c72d834f256e0eb2bdb23bf7e47b468efb10aa411bdd47b56639941d754d83e0ce857239ef11dc377f389d806b1dbeff8221f196dd30ee46f3ff2a84a67a0deec11663ca2e6631d33b34c717fc7f07bb80fe399133b56c9133874167bc5680e98c531d926582c3a5d22a4826ed4fd41639951ec7196c9191bb56c41bde0cb7543126759c19ca9fc359a790363c0c4d839fea6d5edfa648da3d426aa32df3))
(pk 9 31 0xecab9ff1d66b2486493cb461f13f1d1e1bcd59655748a2bc667fcc5ec384b87dfe51b35c66a668462bb90641f27f347a62f61e292e9647bfdcf3c357f2ab2253485ce373cce09f04d641a44d63de92f846e07c3f64b081dbb7615187c8e28f2a62f27c777b0be5140bd22d33c704a6b24a85fe4e6f1ec357c51a58c77397361bc37bbc35a40d1b8ae22bb2a97fad985ed42214669125c1077e61606e2b87d22a156f6672598d94a377b931ca356f0bb0e4578f0a30f81e6ddfa4b24f186dde8ae0f9cbd052a37183e03f8e7a69ff1ea5a2bfc97cc721074161bded42c777f35a0436458ae5b413d2583b0dc2df9c968c8f98f348de0707d84965b1f3577f11f2c93fcd762039dc0f82f35dcc90ca30de05722ba3f3303fbf22be8ce79327343b9ae67e60b25a62f7182ec2cf3d33633dd)))))
(pk 7 24 0x15bca5cc07f7c646594c6c17945906b1c5293a31b358e5299b7bf82e32a91df892e1f31f3ce2be87830d52dd68ce85719ea7a1ac5486de7707d6cd88efed80681c72127dd70eb51467afe0ff3614f15)))))))))
(br 171
(br 133
(br 119
(br 135
(pk 7 26 0x11db3a3c1f396486954adc5db1771bc7d6eeef80ed45932c4c7126453ebcb7e021f5fe32d1d07d7f01f8a3c06092f756d76fc068a430583eff6e9a9556c3cb9f665b328c889a899be7fb19ec2cf61f08bfdee99ab28a718f4d)
(pk 9 28 0xc659c1c7695d2f4705dd1e09115948c4dd737554a61fc2096bab367834aedd0d070dcbc821f6ed99bb101a99c1e5fd1e03b7527b7168ede0c7f06effd26ea5755e2391181d96b489a0f74f14bc1f037fc3b6f271534b8e608989ca498d05fe0aee977b60e2d55766660eeb648e3c6f18de40eccc3f9d982064cc5347ad413647939711bb99a3ff1298d907d1d1e76877055bc5966b7728c0c2ee98b163b6e90db4a6977201f557f3f55568b762418f26034e35689f10d5262e4070347dd9d94b80e1ac5a3db10b17f82635da46da9890c4e86a8bba576eeeddb129b746ca3c4999c52ecff17edd51a36f66632a8cb77b91a4ed45964d5a5c27fd881e8f25fbf13e24cf74b6f6d66977fa67f71a0f8cb023a276e13a3c5edacd2e551d811333b0b1dbf1669cb76ec66adaece4963f8cd7560f83a32c9188dbb45dff6b43b75a7241bab167d8cb6bd1454bbfde4b32abfd0c727d11eb5d5135fc96d77f83465ba566dd5659e499caaf6bb07cd83b823eed18c06ccc5b04ef8331dcd87f3a6ecef87f416c49f17541f0992bafeddb06dd8e60b5c8663533fc1d416ba5dd26c8f23683b447ec9338a4cc2fac7147b6ad5151e5))
(br 111
(br 161
(pk 5 12 0xf6eac0bda4d1d995519d9cead64cd59867633947c4eace2aa0bb905ad6bba47d)
(br 180
(pk 7 25 0x58b377ffe064bdfccd5231c8c0fccc077fd9dd530c10d513478cb308fce2e41f8330b827c43b87c921f8cb97835447d9dfa738679aa9fccd05e336ce0e2747b0b48f42e59dc9ce9998433c673db85738bc1a671bf478987fc4d69736039de503bd1b4ac806e232c4758c4f271603c6b0fbf5ce030c4e5117162d8476160cbcd0681f6bda4fe0a48bf655)
(pk 9 35 0x151c0a7d20bd48caa6b31b299a4e4fe270f9330b91e09de92461f26b28c76775618c3e3159b89fe97219fe9a37acc1f8c7b207d5402f7644febfa232ecaead640383e18fb7ae225599f44eb29ad3331a62d896407ecff07a70330b8b2749f441bfa397f3780bc0c1f1caa89fd8df9bf091291dac6332c3ef833fc1e14d84fe053efe91d7b25c8948e0b9b2674e23a2f77923b3133a1cc951784bf806eaa762d85ec1124ac92e1d01f1dc066c6587ecacd290593f90dfae21a1edcbc59c585756556529599666b935312c8d9e92a94b89b745bfc0bfa9189fd6c4702712f4b28cb9725b24873d1777e90f683623bb59a4972e6dbbc3ead9b755cf4860b0a68d551d3b131783ed18d89fd3303833955ae32d314e08831e92ff1427f606ef83a118ec8394d3b9a5aa30a72cf25dea35ac07270d3e82c872e8f7148dd5b6f387f8c67b066075c189d47a66eadb14c4b2cd31c4a1f8992595143bbb299b7eab88e1f03359b2973cb82ee29c76daa3)))
(br 114
(br 135
(pk 8 26 0x8e6364a5d15df4cc9892e56f78398a398c98f118e2b5c1f25d0c83279b11d25a7f1b2632a9a7fc47d7729b6a2211b8a3e09141e7fee9ed8c6b416ef6c5ae0d783279fe1f2987e4ba3a0c4231fa644a4e0d3a41c2d36dd0790d1fc6931ea8874781edd4cc832db2531794cbf9a4bb7e8f6d7e94c161f93cefe690d46baa1d37727039febeef41264cc6f1563dd52fbbeda4fe71fe1719a8ed41f0fdb5f2d3035e584d72097f699ac6998cb0392fecda6d57f9e557725db4c189e6302f764b26f9a417022925f36ca39b15ba0be41f613e5e4b6960be9b7ea664cffe7575d381f3f4438c70f38e77f869aa0a2898d4cb2795ca2cb225cb80ae31a7b52aa7d25dcef6a3)
(br 151
(pk 6 21 0x1a714b297892635c6a397d01ab4f32e0777459c592e863c9313cdfd66ccdbb4ae6b357b28c7d)
(br 162
(pk 5 12 0x473fc8f918777fa3cb88f332a8365c9aea9beec9540eb24bfb3652fd)
(br 161
(pk 0 0 0x0)
(br 153
(pk 3 3 0x26a713adeb)
(br 180
(pk 8 23 0xdf9c687c9e0e8220b77cbe23f1edd0748f8982ec58fc2313efc1177ddb89d7c8f9883fea89616c2038db27040b17f88e70731b8b164ce4f1f01c9c98d58efc4756f31b9e66466ecb16a318c05e98f105b25640fa3e4cfbac96925bb2d8a0a3ac5a5dd505c1f3cb9d8734e211f35d93d694bb16e7553619bbb1f0d537609553354fee37624776470582e82c594c6f274feb09ddf466bb6e9540e6d317bf4964f66ad8cb7b)
(pk 9 33 0xe913bd1bc497f89223aee5c47556b81edd7e94c07d16ddd925de18f88fbf1650c595d89f10dfa7470d11c4b669b641f6e835ae09c459bcabfe76f54fee35bad706bb2263ba3a55590ee0f2e03e8b1edac90cabc58b066ac82fc5fe26ea83a8e4ceade079bec583e972ab5dba53ad26c8faecd93fd1f5f421c6f974f2ed04db279333d977eb09e40f08b20c8764c8fac1b9764a5e795164f2af38cb7b09219a6698a3c1d1242c177b62cf10dfd26fa391f4ce6c03c699988f19a62f8fc8ceb358392fbf1a6ec8f91f638e80e65992861b3aa32c1f1305ce963059be8e718e9d60e2fcc5e31dda711d4c08b3d77be4db7968e692fa4bc8d1e32ca6bbff01c9d13aecd91644e1b4737a791d2cfb247fa24bad45f3837cbbdb8a464b36dde4f55dfaa34d076ff6ca545c765e792fa9189fc26597b627f7b6daec27fc58b2aa2aa7a62f1b7fa4b3d5b35)))))))
(br 180
(pk 8 42 0x1e9748d256755c3feb7b62cc4453bb246a4d1aabdc7acc23133eb1b5da0ae918bfe0c115968d940f397b6f907499dec8e55738dba187229b464998931b3f59d7e59e0c3a8f84ff94cb76d2279de3c62fad2f3971a0b8fd66eff104fe4cf1e13fe6a46472a846b35b3885806a46cafd6982dd94bf5bdc7baaef8db5f17eecb685708ffc052382c0e4edfbfc77657b8f3fcd933acd4632c8f26bf83ec2dd2587f516d)
(br 91
(pk 5 18 0x1949ffa4a6fd10d4bdc79d6b247d988bde407fd9f43fa89d6a3146361702f161356d)
(br 112
(br 135
(pk 8 27 0x58397fc20face32dbad71358c6c92e765317f07c774d651dfb079f623c1bf938b10dff93c11e27fe2ce35718594dbb5b9a41f36d1b5dedba53718e86c06bb77b4d1968fbc1b62718eb7f7f23e1f20b6c32c22c299c3b9885629777cd76b710fb9207de557e70c31d361bff599671dbaa97b0acc8fed6ce213f5411477fbb29896dcf1e7fa18894c24ffe691ffdbd94db3c93c87c4ff6147bbfae6dba5325f9fac3ea8c47038118f417b541f0efaa7b67d6eb51a81136e20b2755d661b4328dba8fbdac8d2259f476430594cd652d762d576eb9c65ed)
(pk 8 28 0x12f2e4e8e071ddce8e82ee247d2f459c49fca336274b226a18d938e56129bf48f8b29d924d76e3b83e3ab7f18d4b8965db83b973647ec7f2dd8d3671fe4974a5cbb8cd5628ebe77bfd850c12cdb64aae531f59c77c5ed82d2f2f135ffce65613623b267f0722f7b6038ecb771a979670f8d3aee0b82cff53a8e162f0776fc6ec4e83b01fa51e5c97bfd0c68f89b65aeb26fac058f2d1d1e8e98d232cf5b5dbb2efd29b9d3c25e3e6fd824b29e4635760b36d773b749fd652f6c5947b43dba40f93cd28e9ae72705c516ede9a0d7fbdbe26a6d3176584b2ca5bb3007bb998fea235c0e07bd83e274f36ec83a3b03769abf4a67d))
(pk 9 28 0x971f52f55d1d7c90d316e87d591d8c7b135b4c0ff565528c287d7925c0b9504d64355dd5b89552347cdb6ef3815c8a6f43fa8b7e2692e8eff2496c4d8e9540e0b4305dd5bab68d64d9a45f0b81ed2ecbdb47125c88eaa24ff87649973898d484713f81ee77b6c5b9714f10c7e24b9c2fac713d27f48dbf196b32a97c198e9eb07ca712792e4e9a077b6550697cee3d0664fd509fc37d6a3087c463fffd7b1f41b2b3e26fbd8eca31339c5650cc6eac92137898d1c4f727b238ec9253296b9f4eb299713387426a3b9fca5ae6975ff9351c3175505ae6371a531cf1756692d925fef632c0f0b1ed352e51bab1f47e0fa8e4335a0b5c9e1f65ca3044f5663bbdb8e51d5f10ee7d7b60b7f9d5f396d1f3559aa8512ee917f8bc189ea4d23dcdeb3a53997fc59fad6c4f663e8cb756ed463c4b846636677565917f2ace116c948cf27d516ff088fc753339f4d9504f27a5f0edca887f6fd2f7f0be79658869acf2df9550576abb8b75b173ed)))))))
(br 135
(br 156
(br 109
(pk 8 24 0x8e9e98dee36d1f15951631a3ba84e9a42c3f3907dba3e8df7882dba5914c107ce43642eeb661b20f82dbaa7429f10748e908fa53ab33905c3f306751f4738d943a574bc3f41b307c8fbd2094b171d01f97ad87d63bf966c597f7a0ff4d46946e72197f6db097f8207e3a5fd8c160bff8f4e366725f611f417c30f7fc8e3e90d8b12fbfd986ece2cd57474d363bf8b79a5dbf9c47e6319d91f83148f83e329888416295f08c0e1f80b0dd49179a417234687e66130a1c1b6676e63599b04594d9c47ca4458847764bd077118f97)
(br 112
(pk 8 24 0x15351a9b1f4c357126cc172cece319323f04b393a16fcfea74b645e3b3d166dd7f9a6fe8e37476ea47491211c99c2746a35bae9162aba780e9b1919608aae3b6169b2488bb2023b196e2f7b6ab9a5928eea2a8f09163c48661c5821c49bda68f98c2a16348ee8e23ff8d7a8c825486ecc8ff786c491b4e32d6776e3b77e123ef65c82c26b924836659f4a3c17059b0a91faa23966d29789cd65c1105d922df1f1a497c2d30f847697a20a5ea34f20b6ed987971f473566316f058eda4b37a614f0de2c8357751a4b1e2599d24f470acb83e4cf6d6e8b)
(pk 8 25 0x1c8252f2db4d2e17e3b0ef5ca4c6b207566ff4725c7f1e75196119242c737f07c9c189e813fc17ccece1f90fe98cb4bc42e91dbbe04e1cb9a8c3866f3196c1aa31e4a704c79dbcd2e927b2566a2cd5aae45e3b21b16977a59b0da30137c76431f564c3353207f98bee94bddf71a95c658c9be078ed33354bb998c9e8e6b71e909a4bec227e183e02166c75e2f71b2bf93c3f2919699d5aa3e0f932cc6a42d32a105397f10a3a6a3547c8bdbed985422e736530597f986f24738224361f6996cc635e27ac253ba0abc1a09b3f56d1e4311fa76669c7c44a051fc93534c566647f79fef4b34f17f0c792732c6496f0bb2f6c865f4f52f27350f9d9517ba17)))
(br 162
(br 109
(pk 8 24 0x72caede1117e473099a05e1e50ecde61f618be0f81887ec8c6d78244a6322503ff399301f63eb2e0456c18e232e03654757f8a392fffea69781e07c110be680a621f81e53a820e9e40fff81f0d05baa668f152ff14e479f73ae9b0cb3663e7a897f92d8dbdf8ef31a7dc8e7ca317bdffc0f88b3be04ea1d3ab5c1f7b84582e0366329c9e4e6b67b61f05ecc060bc5fcb222dd497f939260edc993ef19912acdf3ce5ff4c54463590e07ccdecaf9552eff093297cea8eef928d8c0f9d88732c34db331332ace438ee2822c08c6f7031518e3c634e988c628c87d3e70c7e5955d5b46d7724aeff4569be4060a9)
(br 103
(pk 9 29 0xd3d1c121c240e98ace11621fe65c12b67b6d42fcb8cb075d2793568f680ef49b492072f06f6493a5eda06f6f338e34de6408ba5a3550f9124e321f59d2f2d91ddbcc97261bd1d3cb69be5f4db30a7eac4902fe4e51c25fedf4ac8b6d31323954b2f6c1d7560f08333196783d77481797c162621d3cbaaee07afe9e1c6c465dd5ace039a75dd226765a33489fb659239d85fc300d3bdb7564f2c85c0f3b42297b249fe4aa188c89cde05eff007f38716318cb9cdb0925d663cff05bbee65497278edd24b8d596d58e8ec4b7771a096378302e199feb6d30f80eff249e54582e0cc160318d444d297473b656469da74951d3af8b8a016b827f1b7f8a72eace705d070cd7016d0f9ae59757cc02325f4cdcd868fdf40f97c0f1377c03b5c6e68f19616ff1cdabc896ff2a55b3)
(pk 8 32 0x595b619249e32c8747955d58c6a5e474b94dd2ff1b6ccea693592c9b53989b7e026f369d88fa60bbcb018b24c7a476490909cb9a7fe69e125c0c50ab1e4908cd2ff4b8eca612477963232cb3da59813180d7c7347d9b903432ce61a720e036fc4da656e6d7935baa3fe48a8f732a00ccb5223d7c0ff3014ba719a75d7033920dd587e4f1db290eef8ab6635d323898039dceddf13019d5c859d43e0bb0b68516e768136fc865c51cdfc029c08cd40688c75cfe3b605e45edfba90e6dbfd1e6b0463b27a397f593cbab3fd156c4b02f6fcc938b288a67665fd579c10cb27e7)))
(br 155
(pk 9 31 0x1a60deb78b2782e1b8a13ad41444be957e5e5906eac139369ad756555fd671da57651563d862a317a7d40e80ca717886d142216e988c01074ae378c80497a282ee703d8b36729dd58c59be605ca9085b1b83ba208d9382ff223f962d1c74de5f53bb9b4ea8d117d5c097339c4be8f65097562ac3730120f51b7145af26f01ec905d5741b496713ad970db4ba5049ecce6b25b6315cec5b252e3237b74e48bcc36552b955d5b0cbfb47c8de978a735b66a3caa7b704e4be8711733a191d75d7097379464f10f3617130e5e5575661af96da64e22569c10dfc6884a3030065e1720c8710c96f934f5450f94917bc39a0a1dfa8ebddcf1498ad012f868d39dc1acd298771be65f21c36db31a8d62dfab6658f1a66f097f2d2a2294ee8cc651b744c86c5aafae45698c89946ab94e87c239bd7d2a80f9bfab022c8722f6f229536e7756cd7b8088fccbe84fc825870cd3478a92df20d7bf5209548bdccc6e759c1a11647154780b34b4be26eb2e52efff)
(br 159
(pk 9 34 0x12f03e3ca934dcb47957eab5de358a316dd7521d68ee6b3cbd0f5685c5a3e5fa4190e2778b4cf4b3ec16e6dd03b29cb2b704aef3171768dab4d5d46d5a2b17b9a15636d59c65940ecd0fdc6a228f04423f6360b353d736e9efa90d1d278f42fd59d4abbaafa8acbae327d8b7682e0747ba91f8a2d4bca8d75ddfed88f7a5fc3068597a8bc5a48b739a5bf59c55948bc1a8ea977a2e103e8a1cb23e37c5ac791f1a9b32c5f8b231017956e9c4b21702ee32f81d576502e6c98a7417f608b074f253acd2d23c4ced5bfc377d577a1b05cf24afc6cd6513493da3c26175aa35e639635bd9babe397cc3a7345e0d1ac6b95e4e2796becb22d5c7b756f2542aeac2e03e888ac52d50744f32ca0b1bca7a479cdda01f6853b7de109f5b31bbed1d05cd4f24782f1f07c062675fe280fa1fa80e8a791e407c49b081fd5c771307c1afd1254899e3c06c30eed4f7d4f6b74c8f23fd8253cbdff)
(br 165
(br 174
(pk 8 32 0x1cc6c4d86cca3ed4439a996e244a03f63503f9656ec3ce6d906e60d3dcae3b8c7bf0df04f24ba48bfb5cce04436af481c0f6675fc8ee26e2821cd9bc091f1a9bc306774a897f2e3c12801cbc7c307ec43c7a9019da8345b8d4de5a4190dceef97caac27904a1961fd19c9707ce6d412d9c21d1f2e7904a0df911d4735229501ef06f0f8d6280be5ec2e0deb7a855e3edb0671bcb4774b8771a9cb8fec82577906117c79cb779550e3499634cae412df97a07c1b8a29869bfe68f758e8eab62534619c11636d19621bc2523de906796870eeaa21d0c7643ef24c5edb3468bc3ba95b)
(pk 9 28 0x3d9eb6cb8d9b7015cf6eaed19cece67012c17aedc094db4b46ddb3cb241a34c7c53ed8d78d2088b2d56d3b3570b54ee7906fb23a196417a095a5ed834df957246bcc045469ea6f019c2507dce8e9b69b6f3c83422d1f68c562f6c439e43bc13796e23a095634beb24de0ce0d3cace3d3bfc8874321e08d9e8d331074379962a7976723bb4030d23cdbcabd8310e4207d055721949b622c01bd34e9bc1ad437e8c668cb031b3900e15cf492073525b9ace0b15dd1e86e3e19c378340e0ce47b5ea191dca72cb88747967010fa8d681f1ac787702796e8a8cb0b8361f68c544740caa4f3c9cb613cb47be46f0fc99cd41980d5bc9e2aca45e02a65c79ead720c2d9ef05d92588f63645e2c51eec8b7e49064b21d85a33c9b63afb3da96fdcc6c5bc42770de21479b6f546ad8ad93743781f96379dc916d5bb6c92b7069d9ab8e58359256edb1ed8d23e8bcaba588ad5b5e5a41dbab680da74622f4f1e43b9b645ef4462780cf2c47d236bdbe564868ffb62fef2ea4bd89ecb106db701a5dd45bc8b6348bf276f53ada2c5578e8b23bf792e037323ef6e7148477b6c6d908f63a41ef8de3b81cf2aa415f346cab6248f31436b21747))
(pk 0 0 0x0))))))
(br 123
(br 106
(pk 9 32 0x375fe5f5d593fac8beef66a039d97bfb02f0dc75b44fe1b49616c495da94c7685f860feb419627f4aed8bdcd70c5744348ee02ddcde3a53175495dcb096a877d3177013793f9fe9a7fb4dbe8a7ff498d9269614bc9e59269be6dbb8090efdf90b7ffb23977c87648d35a429ad9764a6d6eccf677787f0d511e8992247d5981bef9de65d367c33fd86f6cbeacd2f75643512cb625607747775b13193dd26d854436644d2148c65b7e5335bc8df298bf346d96df8b7fc6c9640bc26622b6c4f3ed3865898bfc9fd6636ec8fac915a726a663b2628c44960b23a2b745a21e89b66a518f3c86a8c938345164b7ac5623648bd86d251f72897d1b245e53a724f2b3169aef09a27b961b5b93c8c8e82f137b79bad52f324230b21c4e26e237906eca5ef78491d11244dc5ee8f22f6193857702bba8b48b3fa3a1a8e6482d2f699aba44d1e4eb07b2ca26af22fac32b23a77f252f05b4e9348ea39aa5d988e9ae2ca3c514236e9e5a62b77be54cd8b0a188a8e2b1208cefe197d7b2cd39864fe433aa8e17d4fb109a25364114530dba477b31a25599ac74d35bff1f)
(br 112
(br 151
(pk 5 17 0x2cb4aae791305b751d7dfa6a3ebddcdedb16b37b)
(br 145
(pk 9 27 0x8cd344ff2ed44ea8b61598a41e64a6590c97d1c97ddc14bbec266337e964116eb5dced763b48d66a2cb2dd3191c0f09fc1da85aaa4edb7777efe377b24cddf6248c94c2c2396566c2645fedc332b89b5dc355babf8330c83bbfd236191b4e2cfec92fb16ff3fc4bdc4fe4d2d53fd339ada93bd8df114bb73fc5fedd2f11e5dd6c26475667ba34ac9ff596038d50cd99d24c4bafa3d46f6432162d5361ad9bbeffe200f7f6962c58a5e0573fd392e36d1a3cc65f3b29c76979ff8b0eda44beed98d2b359377f475566b2eb35b17c412d7713fd3a98dd972c85a487671ff03934ffd73ff74a7ec4586334cd2eddd953a1e6fe12e2d4dbff13aa2c76f6c94bcb25bcff36d0c23917ad559a788cfac75cb84fed7727bf8d971ff23359649a9d2ff4bc8bcac5946624ff31fb067fc6de4e360b430dbcede4355ffcd3128c2c59bc8bcc68952ff70dbfffd5111c978cd5725b4c32d5925da2f318c6c9f6e26ef2f2ff12b16fd0de869a467458c9327b25f6bbf4addb815dd2437f49fb0b2d846dd1b308f19a78eca9d26b46f97eaae5aa91bdba58b6493cb26da5ea687)
(pk 8 25 0x1bc23b4f12d52986d3dba430065c95e5dae8716f5d8103aae4d59b5d8cd207b89b327f43f8635f4bc8e0b03aedae078b3c7da71c57dfedd21f6e075d4560943f8349a0b21bb74791de27604a97553316f76ebb049b4bf98beea98c1f538acda66edcc92b9fe6dbf0ac66ce71dd0fea22785935a8ff36dd134343fe984f17fa40e6d2b8bed4a413ede47fb193325d24fe2f87725fb26d3306cbe9ab544f8f036bf2ffe4b81fdbc4fe63183443ff86a9ac9fc0dafe986c1c9e6b779e51d732795c4921cb7992b3a1f5992fff7)))
(br 187
(pk 5 15 0x2b5f04a32dc5b1358c3f70689fd6b99b7e81a25dea2528f)
(br 151
(pk 6 32 0xb45af2e5dc59207b7e32c23f786022116858257567b4724b9a66bb7487edd186b7ac2d61f51f43f390995cbe39526b21bbc9e26b3)
(br 109
(br 60
(pk 6 15 0x30c135a76f13fadf2cf2474bcf2c3a5309ffab8f8f2be8f2c77477e9ab616baae4d121d5fbd9e19865af709f0e8d0b58fb7fff173)
(br 120
(pk 7 25 0x34fffaa3ed6e477ab42f5168c71bc62218ecc1e59cef967c6335f2ccd604445c838bfbf38ccce25f6fddf7ca3e97bab2a98b5ab5497197ae15dd8877577cd8e4be1625dc97e2d047d54cff2cebe4bd8d384e36ddb37c5f81dbf0597c2731ae576d7ff7c96f2892e127955da6978add5b4fe11a575dac5e07a1c5bcec7d)
(pk 9 31 0xe39221fa9546c52567920c8eeb8874d1f443d10108913fc4aefb9756d34bdc6a5c518c44a5ca5bbb99d52fefe0844d9ce2bf128efee9db4bcbff1a0b7e297b8d4b81439d5075da178e50bd4c5fce6252faedbedf92e4cbf83c5f79018eeacc4e253ca17b772fb981edfa622fca7ae77d7f2f81d7626b38082d125bb75ae9aa079ca574bcf227c4725f993bf14a9b1a710ea23937d2f4b80a178edb5d76262fcc69c6a85bbfdc68989d03b5dcc5fa5cf2755aee277742c0264894bb9bdce4231db5c7e08c15b26cea4533376edf97f5f2ff765fc98d85dd3a5e5907e13894e4ddfaa0fe0aeeddaee76ea277dc9c6a96fc724fe77eecd77f11d6611efe87979d5bfcb55c683aede0f0b78b54ccf882b10edb523627f972fe2ee2ded7359344e64a69df2769d2b2cfb7756877c969924fe262ffd5a259fba67ba377377b3f11d8469776e6eacf921aa6d8da66171f)))
(pk 9 39 0x5fc934e442d347585d590c72ead865d354f216fea968df11610eb20f4eab11674d16710e93d7acb4aa0880fea9b60e7542f74791582eccdd6b2cf774cc072fe4e3253cb96a6b650e1299fc1d176d56277f774ae08a3a0be93774cdd2431f4d6195a76092d35d38fc4eb34f0d2df0597d42f7551d7bb7e52ef5129b5caa5aa2de36459a3aeb045ec5db22c4aa2dfba77c269d9117bb7f1348e2deef756ff29bad2bbe46cb7da423c44df2c90d6a91dd77b54162ad16fdd54e1b058463f02cecfd3929b163b2cc2cb5bf4f6ee1b99c7c0496a3375533fafeff7588775b996f5981aa9c45aac4d7ba0cc4e3f6ee4f2cc1d1f1d9b4cced91103822c62ce521f94c9e9cd611ba4767903bac65a60bbb064f28ef532cbe092214e30663565a66088edc8107db3c30c35f397494627f066eb0919753ac49d34bc3f09748de078244fe8e5190cc303d35aedd049516592de4d218481f671cad31f55988eff012b3abc8eab903e3e9cd8ec9fc4490eaeea33066872ffd2d895b845a5cd60b711bc9e06af969b5d8cb0977a8948ec07b7019e66c5699a5749297e89fda6bb196e20b752ff67268f))))))
(br 141
(br 119
(pk 8 29 0x1feb377caa4764a620959a97619384969956c4ee5cc0e51994efe4be4db1f496b61bcbb6918c6d2970de8702511da47d4b8de7a9aa1aa565efcee0bb6778f192e29d46396a3532c477bef21bd53ff6e710cc4aac47a5a79f713391ca32d2aace5b95c3199a034396cd469e25ff7476176d6734a3aef99120e6cb32d1fc6a275af77303bdb62c7d59d10a30946f3d59c6d551479470d2b9062d1fda621cb567ee61849e52b991c8b55c413d96edb631288e5a5520d2f757453837bd4ba5e3b8252a81c9c8e47892ee27093e84e5aa3038faa279e636c86b31b243965bf3d619863f969ce88dad87a5be67ec6ad304a0cc65bbeb3b887f4781ca37bbd9693)
(pk 9 37 0xdbc12bf98c8f092a87ea4be925864785cf64dbf2c8120bc78706fd77c776fc4d7c0ba780dba565b1966b87aff8f4ec31f57f2792e86094b6ef88bd464b80c03ff1e9fe919465f4e431dbe63cf90b865b64f0cafeef8deaa7fad8b67b864b1247b0d2e5f04addb5fcb60fb749e51d9813f291b4c6f59f39acd8f497c355c316eefd21b4c4dfed404f3645eabbdc7aec66cdb107d45ba6901afe267ff7a076121c7df703ef73d62d6625dfe03364e5f62d671e1e8907c2ebb699ac21f0c7f2d94a892d68cd7a3d15a57123e9cfed56fd763b87f19626a2d6ef7043d59fa4b251a5c6f7cb34e4430cbffd77566cbefd8f77c2307cd6ef290febb513fc923b5ffdcf75a0387f35bbec25f77a883e11aec2c95def0c5bba19999c59adfa5c63e92494cb41f1969994b75869c12b619822d3d2647bbcb251bdb4bc7d272385f286c0fb6643439b68eb9c55ef478defd1d898763bfba0f8de4f4ef66d7619ca56f7154b789d6986d4c35b51e67b1336318bf65aead0ec22649279afb8929cb62d895179))
(br 119
(br 100
(br 117
(pk 9 24 0xda43eb09fdb5684824ac7d36d99e5c68f299acedaf0607b7732091fd44467fa5cbf1b33411e8c1d05b5c08cf28ec3eac0f5990c118235971a5359a5701fb44d6827fc2b13fd14935ca64cd25d5acc4dfe111b6cc256c415a791db36f834ae998bf4bc0f598e56c1184bdcf2c7f43877c68dfb20835d68ebfc5fb5c862c5660e8d91f52f3cb68c162d95172e1a4463e9c81e8f7f9927f6c1fc7937c25e0dae1f48715a4c10b7d9e73449a2c118ca576a08904d7da6592bb27acd73624a70fa07822c901e573335d66b66d3516ad9e44b53261f1aacc5fffcb4e50e59adbab6d0583a7fb683d6729aa84fe4b155e45bfe1b1207f07fe9eda711e661b11c9d9cff7b4cd76df01182f29adb5d33eb0b6f3660684bd93cb8472636998b7edc89ca608c9a48bb0d392a8e40deb71a8e6f898250d6672dafb42ded32c2ee1fccee83b7f2ea83e3cc1196c95da66266a431928c4fe3c8f3ec1a1b205b419aec4dd5a66563cf5824127d4b0aecc51a09179547d758ae57511e43b891fc078492d2bace3653a9)
(br 159
(pk 6 23 0x31b7edd20c777cfb13f8ad1e7a0d77bf4be8b7a3a11ed2c621ccbff7b63db31f4711699162f4cef4592b138f18e8834f299b519a02f6c7df6c3da2deb)
(br 103
(pk 8 35 0x1aecd28d59636cadab2d6d5176d8ceab12191ddb21aa5192774df4bc43d742f4e7fbacb4248e8ccdf8f374b3892df4777f56584bb65bf4782251bb73c90f8adaaa9fdc86f0ffdd4e97ab2fbe089a5bb8eddba3ce4179679713190128fcde2089460b4bb5d8c6b896a318ea89fdbf7598d3946791d83bc553f8c99a11e90dab661c63c4fe87599e464e25bd2e1984e25ecfa0f824ddf65183ec332c5b38accb372ab11f4920fba419b5f37680bdec111f41f1da3c64cdc3033d7356d45131972b8563bbb)
(br 96
(pk 8 26 0x6588c0924a432fa5ba1961fc6eadf7f3408a98837928c27fef0aa3fd119a32ca3f61fc3432dba53b1788cf6be566f066ad6ccd0fef225f682f09fece3c1f7cafd92411b5e0833badd25dc7ffb3226df8a4b492e9998c7765115b7ed1bbebf822ff02f190686613f919d9cddf603ca6c69c41e9131a5ffd594e3c37d37df0608effff05b4acb5b7b3465bf209db76c8641b31b60ad069ae20efe5a634cfdbdb3b77b7ba6fcc6dd4e7b519a334ffc2b66a666d8179f319ec4df86857fa5185605fec861fd666c6884953c312dd65b59b6b7e1fc86dd5a03c76999ff7f6e94c92dff7ece27c47a27f6d3c8928f6d6ea5c4b5)
(br 82
(pk 8 27 0x24970cb37ab233da32ca33328c2475c1bb2dad05ad211f56d47945e2d1fce2015c71d1eb716cad196aa013e8f632dc68fabb692a85816df7a40b5b75b88d0bdc69b64b68cc3fa3c1103d1dd1ba45b3ed85b2e25eb4596922feadfa6dd76553d19357584a93db436cb47834259a5b07db4a305ad16cbbef66ac36b75fcd6e92e350bcdf0447d5325710cb66a27f4cdb40435765538c161bacf75c096908c65a5e5f5d67a2093f9ed0e078d264e2aa756b641daeb090d95310e3f80fbf946b4df218a7a4756b45b32e3e869d6ed963e87f299a8c90c5b2758b0caabb748580d2d9d622d92a85b8fb7d90b60d1587f5214ade299aed6735dd)
(pk 8 30 0x13fe6ff0c127717713f9e49ded833ba49232c652f04aa26d25d9ca2131f9a46704dbd66c47f0d2da8f462f2ae69ec4a5eebc9369312412cee872ce8e13fc7bbe2b148f34bebfc8f821fc6f336cdd6977ad3048a3baab17ebab31b6e692460ccd27f19a4fef6e5e2666c7a0827e9cd3197d18308ca5d577c4d07ac29f11fccd51133c8341fcdec977c96ffb31c40bc236d31e689a08cb466b3c675b00832c9fd9a51b19da6873b7daef92ba76fc3337d4793dda663892327fcd05a5c92635fda62682748cb9983e5241bb28c83b5bad568a31e7d))))))
(br 112
(pk 8 28 0x11e327b00e56df965aeb3857bb048364a57132664fe5b11f69fe114bf997fe93adb788d20e036d12264bf497fd73fe46f6a2d2f1db88daeb2d83a38b6da2d8935ede2741960eb26d9aa23a3aff0cc9725853a57fed7019f43bbb367588e49558b694d4eb8827b7a8b2feff97124b139cbdfa04447bfbc897bf9f5466210eeb32ea96db5c4d477430d7363b0febb32196434789017b7ac5accbf87f51478edb48659248c68b17b63e81d2ff7)
(br 109
(br 120
(pk 7 25 0xcb04402f5aa5bd539fefea23b11825a4ff2de07f11a1c4d15a2f6d1f4aa08ddf21db5332a8d27d0885fa66a68f725992bfffb85a11367bcbc9c5a69fcec65129542cd718ccbe34998a363078e45b3959d60cabf6f6d28da66d27f5a36ca98b62b474a339eac5ae34cb1a7dc32c4ce9deecd03957fc31c756645e120768cb2eca0a680fbf057d5cbccd39412d99f1)
(pk 9 25 0xadc8b7808471a7cb03f8eda1d67f475335a5b0e765aa94d0bc9734a96b8b69a0b7f2e5ba325aa998b7ff863498ee8edfec67f8ecb17eeefefe5fc2eeb63e56cee7f9b248d8ddbcff5aa2707b4976d59e081a6580ea34d50f890e43e160dfa1c3ead9e6fe365bbb6a663b63dbbf96c9aff4d51db0f81a1fdbb9e4b2431b26ee1f2b122d0b4afcc1e8b67a3e83f1d4b8d23ee4dfcacb3780ea300f7f85e2250704567059e79a3c49b0d9b1dd39551b068fa979e48effb7eb66ef34cc475cc1027742d5b730696abf6cd2eb17ace99f54c923bba7b699cd20f16bfd2eb3a0858b6ff530eb65df21ee954b6757cd671a54f25fe2ee828734fe88c2f1cbfc0edf8d910f2e045b7b609ff1f52f2dec587ff1ad6eeded198d03fb18ed8d96e536b8bfefa9894cbebbee45b2b8eabbe27f04839466351c976f3fe3bba2cad53fdd92cb8d2694c86eadfaf6c432758b2de13f8b448682eeb72f0b63af29985b12c1e21591d3eb62abbf486b369bab325e945bc99b2e41ede133f32d1db414bd0e413977c8699a622197f0bce20409bf96f18d3117e826c8bfad37c5bc6505654a73690e0f96a876c7ff7))
(br 103
(br 155
(pk 9 29 0x6196bb7898359297897ad16f669063313fb16e60721d64162d0f9a65ae42cf6f2d521ddf733c9468ea5fab22f25c771da8d4bd540701a068317838c8eda1c5ff8887070cc756871d9f3c51d0189ba4db26f376ec078cc0d25c1f34073d7483e9c667e6e20d792081e3c410727b38eac12d66b1aae6dcf28e95476d276f36f47897a301fe25b8932bb822796e20faac51991789eb70c60f89a62d2062a98d05893fee929d7561ca4b8bdb2a98d7d164b13b2d1be5d5965e593a5bd1c4b20aa8de0d16ac74f25a2482ff07c0fcb9e58b474b50c7161ac82dd92faf6d920f8eeede721bcc69aff09c0e77516435dbab2fa59649351cc5a2f11f99d94777447790ee1dfb2a351d121dcb447edeec83ee6eadaec362dfeaab611dc52f2b701c34b6f6ca33cad25d2f71a41bdb04a59765544923336c955d9195a791bc19b5d2fa66bbd25d0c0f8833ccb9b72a90daf1d10789ba07f328fab3748e13bc476c339319c6fed7088979463272dd955c6f0698c76b45bcd2f8b3db01e5d8b7102206d701fab5df4ed)
(br 120
(pk 8 24 0x729c24769783a2d55e2eaceacad2e413e8c7ae410b0653baa0627d6eb3044714e096913cb8c7c68cb35dbacd2b954761f2b79fe9a97aae55669beead8b2d045665903f9bdce2cd6b946bfb9bbe0f939be85f7673399d9be0780c5bcaa08ac5fb4cd7332c2b7563eb252f62c0f21c895c6cc0fad1a6624d532cb2092333491784f14ba680f44b0bc3e9352b9339540f2d030b63a2dfb49daa85e4ce5509713b07)
(pk 9 25 0x3b713f8edbae94cfe0794695c9a3e9cac5ef7466cd19621c1d92038ee3c58bf743e8b6e40dda691d83a76a9fe69392ca5c6f0580fad9466710cc0e85b6de666976d1cff2b2670667a3794612b7d399abb74b8deddde44740fba3481d34167206673c5d20577f6d2dc75e0d12a76aba7db2fffe5fe622cc67040eed2919a9c8fa3b24935670755c8651a5c6fc938c78dd8e9eb5dbf6498dc5199923ea25319c8ec1c339ae90580fbe3981dbe9066abad931dfccb12bb134ee327962de899e3a26b4d8c7fd5da6c59e50e431a72459ead45a5eb30392f7fa17a3a077306bdb6eaccb548ec12b17fff34a0b264631aa88e59965d5a3bba01c11343e6b83eb398cacedffe31c8cab2e3cb25665503ad8b6c9167fe28719756b407d7687756b3f8b7a8c03035b26f8e8b5ffbe919ba58dd6c9d2eac2f154b5048eff87c6f81c0f6b9cbad942f0b7958879720bcb482d69c93caae91a09c90ceaa62728e51f11201d6a8d7bff4bb644eb7d225e34120f03e5bc064752fd50c72e0bcaa593ea7)))
(br 117
(pk 7 24 0x11d4e4ce472987c1d0ad25231e5a968ec0487c06c5a4615a67512d85e1616a393f964019911817b44f768f30c1f32c53720903acd232cd6cd4b412a6596183abb1db68477f03795a62bf9343f9be653b54e4a60b7565b13fa8acd760ee0e91b7d778b79067921cdf4fba62c4b27f7f954651e12dbd630cad1ea227f0c86704ad8654964dbd60e81)
(br 114
(pk 6 19 0xa370c494aea20b44a2737fc4c661d136eecc4989b26d9abdb808993ba5d5ddc4c70c42f98833274929888b2eb323484b171d0263a2da7f6cdd0fad28a3a65906ef30d34a27d)
(br 96
(pk 8 32 0x362d3c5337658b0384876691227f69935dec5acf888e0ee93c906f91badf40e8f3117e99fefe0b4b83f8464c5ac60fe355bf15aec6ea38134597d6bf111de447f6cec8d50398c870ab675adf9b13637f2b135b19725e76a8b45fc2f38afe0539d7b4631682f8f19615933a3d761aa0232c16d73ffab2fa2dc5857664d1f52e42fe931611ed22f38aa9be764bf388ad449ab36b8833b63c3186d32af1154ac5fb743544d2ebb05a17b5)
(pk 9 29 0x12c302c1f00fb607cd2642c1d62cb2c59605f55add45bb8b23353f80e85e894aa0bd7f233364ec0770e62b45b6607c16c60c85a3adf5866f8bf2aba7fc76e1f5999619530ecc363066538f1a9e0fa4df2394c23bb1d387ae19522cf0cbea8b3771b64fe6983bb4a49e80e0486d8919ed2ce1feb01dc3125d84744266c82332c1bd6c531fd66690d20755cf7afb7a8945a8a7fe76fbeb692b93fb7f7f5a30c197a307feb59a5f7f03bbe97fb389824d931bfd6b5dd5c742c86c869eb6d6fd22efe1fc59a22c89187d6be9d986169894931ff5a2d5520dde4d21ace221d899cede91f58b20418deddb4d63a75bc8d5b6b46a8621c7f5981d4d15990eb1d64fedaf93569512d87f3b4bcc611ad4aee2d96b72682caa4359bfdafedf117f8958b1833195424043552edf50bca3869c0b6278849691dfad2e553ac55bd66e9295ad74ed502f7d0c87ce24b55d7f5121d66494e75dd8cbdd))))))))
(br 117
(br 103
(br 182
(pk 7 27 0x25c7ce48e1f127740e3b6b38dbb480a1dd5b9c8fa2f1cbab5aa47c68d1d3c4586b8f97f27c17568e8ee8ab22cfbaaa2a83f95db85924c7dfe079b6d1a5e4e238621f7563ba3a02b66a0f2aa565934e188ea3167dc07fcb754d2594ba3a11637b9ca361bdfd89761a081e4c5275dd5aec16ff075bebd9f47face4b55e3e69396faf6971906b9c76ddb8459a9464d212d1bb946f412ded)
(br 203
(pk 8 25 0x64a3dbbb76c1a6da570df1f3fd6cf22d959feaa2de6e8467413fd0e6f8262530cb70f9063a090745bd1281f7f30c2209ffff5cff5aa2600ffdd5917adb1613887490f9cb5c84474fa5ab2276e886ce0e2780fffa5c9c1c8ec7c4fb39956c472162e29d74594e96c694d1d69ffd1dd591f2b156462de559c9ed77b9fe7d0fa23a92063b35d1ddd26b24aa4f1271a49c32c9ff8b1e51f6489a07c6f4723edb73a3c0fbca1c1f44f05556a9063a21dfe4d0885943a3e2b48caa432e25d0e7fad9658b2a96abdccdc959d685ab60fbfcaa4c6209e5d14b4160eb35761f81e69018277476dd59e50e6ee525e3ec58564227b3b0fd80f8fa6f25cb458965862d690d11e290ec5899156c12ed)
(br 151
(pk 5 13 0xec072e1bda4963e9bb1d28c0950d9a1f75621eb96d8b)
(pk 9 34 0x3e8769d6c5d575618bae5c12d228c9fd2323f04b6375c84c7482325bfba1f9ad1d3961b5cc80fa3908476f81a5e094d1ae067d374b48e81b0d643e9bae5d5a785fdbba660bf74efafe41bfc4393a31208663b97fe35768f755bf38bdfedd269ceb80f1fb0d9447c459bf438ac0f7b69e377fc3f27a5e3ebab47b7eeaad9fe03d1caa427f80c49d350e6da6cba3a99ebbc7c88bb75db38320c6589a775b55c69a34f10f2594dd7560f17d5b06df5ffad0865e8e6a03cd256758120eb92ff71932e7d25f0c8f9dbeeaa8313ff755722f3fdafc693c9a4749e8fb8d47219fe162ab563567d37594d586d7b6a88710fae75ee8d7c19e419cdd32c8323b1f0197087e348ec7c9e64487cde48cb2c3c58f22483bb46b7fe5927a38fa1bda58b0de3e9e4d6641bd1e5cab1edcca0e6a4cff007fe5fc6587d0f935051d9701f6d513c0f3c96d17894bc4959024fb99c424bb29e5adc0b4baec3e4e824bbaa06445179d507c6344c164d4f2d827f49159d67651ace5b21471341f0889759c58425909438a2abab2d0b4db2a9bb97fcb2b620ca347c9a2b971b64dedc8f84403c3f14ff261bf33a5e3b62c5b76e519689fc848b6761fb))))
(br 109
(pk 8 29 0x265072b0d390fc0a67f5658de2ee03e8a99b5cde6dacecd82240bdba09320104995f4ae6d6b0fe12f43a97571f0651f524ce3b9aca34cd99cb5f237efc348fac5bfcb2e77e996d55d1477475f2070fe6bf700bdc34a1e3f6618d09a21063edafd321164c3e728ec354aa364b243755e0cb522db102cd47c31bbf018858b6ea8ad8f948b8f856646f04aa26db9c3f9ade0cb695c7d011af68d7ef762ccac4d232384b35332d9ef76f25159bdca6bb6dc32458894b2b39597c77756876fde0d3317e21c1e299789fd9259ced86a81c3f754065a21132da7)
(br 112
(pk 8 26 0x8f3279f7064378c533267d5477ea252ec664627f11fff778349b0ae2de48c8e8310f2427f08faed0e8218f6ef927a381dce4344a48f25fa1051e3e27f24a253cac88beb01bdaa5e7b7664f2911c1d2e45f1f277381f894bf83f04befd3295cac15b511ca5663c91f5dd0ae45e4ce51bf4cbad928949976b603d9c0931f16f1bc966aa5ded1a5c0e27c793c746ab21fcf203c12f9587dc92692e8632cca5776eea9465b127f9a4872fe325207e0894bc5bc90c90b16b3130211d491921c7755cebdd7e8252ae96d25b4bd22c589adce0893d8b59ed)
(br 97
(pk 8 32 0x2d50e0dbb637845b0c9abb7f96d1162dbbf2918f94708b376ecb69dae4b81036d1c3f1f2986a89a3dce6432830dfa387c9687eb2a87f1f48f8923a27fef002756f24ee751a3b9565dfe3cb4f7a4621c2412f20089ef0cac86554decce47fc9baff6bdd91f432b047697fa5ec347a5ccb502446dda22461f0135c2c3f4751e3b97dd519647f7e195500930fe5b03b86726ea7935448fb76ecb6cc28b217a737c8fbabca34c7809913809f44ef227263b95a88a776015b2c934b44fe4f522d239a8ee9160cecd35bab258b56c01f9259ad9ac5b9fac86022e5cd49625d59ac4ffde05caeb3aec1165a0946f1965b1f4a498493ee19de9766b62bb13292b59ed)
(pk 9 36 0x870951038df449266b7ea888b0c4d77b3324b7b3533fb19df25b2cf7695d332ceaa9cd4e44e05ea303fee1581ecd59ace5a4d2d9c946f74aef9510b196349491fff2d478cb47ffc863bb252f6686abaaead86790fe5a11c8733d6f951478241cb24e9295c47262387f47d867947a4632c566b892594c0e4ea2b614bfc3faddd813fe43618a56c9c4c8f93fa887f2db380d23ab64751122de4a5e5935bab5d8d2f2264e32d2b89fcaa7d11fdb85604b46f2a93bae5c5b11d3292f6c1af947b9c721163ca2f6ed835edb9d2d2bbaa5dd9c8ea78b39221c7f7ea5c9cbbc3154fa21d1f512d8396d983ca3e977c8343f94a89389aec9e5622e6610e8ea30365766ae3e72095d5b9cbe6b7e8fa8f2cde411e1a5c123f91f2623e57673215d1049548626ea8cb1f41283544be6b4b964f2a52b96c4fe5ad4477acdd432c8fa4b25c7d219a412f7bab1270c476b3e57d37426d20aee0ead0774cc4dba555a0f8bb8c86f0906af9b7267d58ac12b5d48a56c0d4af67b4919662b72c8bc22d670af0c2bbb2cf6bac07df2824eff7946f70451d0fcdf5fdf252a2d7392d9544d77bf)))))
(br 103
(pk 8 22 0xeacaa55d6aec474344fecce10a1cd2e73abf91a74c18ad9680bfac43aa9d5121090c974751a741133eb754b5419974d6489b8b2664224588bf715995c5d593dd25bc474333457ec2b553cb1651d01b489091b4ad0b886b610b281ee20b8038234ccdb6d3ff7a10d6522c8316724aa12be4b9d92da705d337b71033978b38b20f5919fb819e99d5bb3469e4d8a066c6df52f999a50bd2e270b9c608daa4d2082e65942b2d5c673257c03ce2920d7556a8c40b89e46f95db16eacdb42b8cb267438d28e98d540cd1d36c9d8ceb62d9249da67cf56417a0d47422d1c212d55193366fbb3)
(br 155
(pk 6 17 0xba7938264998e82ded8672957f9247aeef1dfd2aa02f97713299aaeeacb64398d05ae557f862975f0ffe2bf1499a93888ee255ff088f5feca3251a66e959c99c1bb)
(pk 9 27 0x3fcde692998c8f1435b348dffc5d58069e35c901fec4f3b0fcdf3916447418a55dfe783b361b897d8cf06aa48d33f61f8267ef99e33842756299bb099c36d9333379060949e72ca644d0c328712bf117d251d0b9ed50257a432fb339ab24db6fc177ca66b1783734bb05c82a512be5330697ddf6718c4f2d2c80ca62dee94beec9a432cc2e5db0ffccad7633bd91667c492749338ac2678bdba3a85e1cb0be483a24b7c0bb1bab35c466d5235df13fd8f2859ac85d1786b665285722f77935fe76cca4c917ec9182f16796ce67dc2f9837481e2b7cd0fc9e724bfb653bc846952655502f12411e0d238299b25d5bdc830317ab2c76e3179128c4aaf9474060b391dbdcbe560b8daab178cb03d9519967f99f6f14bbc117551d7ca287067a32d9a8cd3311e317aed51a3824501bdc1703cab1d1db58bcbbca7b5462d6e7560b9092ba1c11064312b5f5aa457b8be9eff91df25bc22b29097caf7e6b9482e99d9c8a9a198920b876faa91a576b71c82f02ef4e23137d677e89bab2ab2a7167d8ad8ca2dbdc87b32cc9ba4b38232d8b2dbb05c6a9a756db24b24268832bb48ecc1721867f162d88d7fc252ea3)))))))))
(br 157
(br 156
(br 145
(pk 9 36 0x228aa66cd48df2370392315569997ded9a49645fbf08ab2de4cc571ce46583e454e31c4a154381767410b785d3f470af362d9ec330c75fa6a14ed7b62378d92cf42b23375c4a75fb7f56f38847de27448ebd9ab390e077780eef2fafec599357e8472e720eebe85c1f25d39335222ef57f0380fdf12d39a83f8612e2996821e57d29d6197d2e151195b817de0fe39ae972908c3f39019063797c1afd3d07d058e53ac33723a6a31a095046581c16724729d6183e433c8deefe6247ba190bbbe5f1bb0c234107c6580cf48e373fff27eaf6193be46cb29773c7b2422f15560b4bc92e6d73d2c9a56747a7ec5a5dfac367a3adb0c7149fd876f43c25f4d44762c780d86a17b732295398abdee93ff6d2211be41f4bcc26aa47a9fa452f29791cd565905a5e911960b8dc1f153d294b1a8ab894b0dacc36309fd2c308f3c031bb486e85ca80d425f6bb9b88cb22fb02f8e6797d0fbf4bf93093171636491bd17daf6bb68f07e323747ab7b1dcdae24c528774490f8f2f67e5fcf49d2b786e337b479a8ab9e18be83e159f9254fffb84ce466da3d1)
(br 125
(pk 9 36 0xa4e4de4725a5c7695cd587dc72f9171662f3cf2c1c9e45cce07d4a0e10379bff3491c479103b771ddfa95c12a0a859b230e40d7aae229505d1e82a1f930b6c273f5841791024b4155d9ecd6b1b73f2442a7d48d9e9736ca5faecb5cc64f57ac9852f21d8691a66ec9228e07791e465e597d9e6b2c83e52189b69f89fff97cdb4bcb2cf55d2ffba60a9b0d1ac8f44156b7ff311ca4641ae6cce4f3c964969f154fd0cc225fdb48a1d426d9acb27910b3c23475a652c5a7efdc913a45041d1dca64736da6a2c8a36f2c94fdecb2a3d41b28c8c0bd032c237a1e287e190f82e41abcaf637b22e4a5e61d331c1a4192f3ccf6b3aa9309ade8f40b8df84d7f267abcc2f5a6ab9b60d3cfe986b3ee3d7e8a4fa5f1493f6542ff3c8618eb1a5834ea8e53735b)
(pk 8 34 0x7e87bd4e655223fcae1399b275a2ceb3f1b2a0713292190e028f10c97cdc584e7144b7572b3bbc378e0b86e7d46334afe8d595bbcb36e533194a7ed1b4d8b358082dde21474177eb0aca89d56d38d75e28cecbe3493f39a80963a597bf708a375e6d92d564e977ea896ca32fb9d841a6a829105dcd8e9e1ce13e8d88fa529c9eeca66c3bbc1ae6410ab1cda286c2e296b02f849e9167a58e6896dfa3b2fa46e74f9abdd426dbc84e4b2ac658c93d8b717c8a32a6c73fa5950855a9b61f5aceab65f47b99d5cebcafef0d71d2dd1008dee66af94fc6d2f28f9c2a19c2f206feacf03ffa8f91942ab00e7e6b3ff99ab27a5e5977fb86c4fc4831ac17b77bf5ce0bb0bdc3)))
(br 162
(br 125
(br 174
(pk 8 21 0x8ee671dd2305cab51a5666950a9b2bd68341295ea1f90de99acb651a50f54742655bb6d1bab2d03bc82a6417913aa082eaff62acbea7e11968eec32f87e72ca0f948790bfb75f71d4060ba5dfa529f0fd06466b17706be4771b731fb67451b29752a451b55b53b2c369a8522f6157148e1fb0efe01ca1bde45f9711c4e87295a638de56156a7bf902e01439e4d9a641d7a08cdc725a8522d1504be6b353ccfe1)
(pk 9 28 0x156324bc516716ca43ace820b8dbd9a917dda6999384c62d4c6d2c6bd3276190e0cd672a52daeaf6cd26531d954218811588bf864ce6207f3522cf982014f9b0096b59edace3b2c87e99b6a45a624f453b2bec37ca0838fda2524f03a0b910ae052f1bdd595695da61759cb1dbfa559651d6ba45155e32973cb352b8d8a646f948b41f62b351d92cfb62cf9549251d62cf2f91ab58641f61be557ee7ebd86e4682364a6324b3f524f6c3724bc8b4e2456750b4e282e2608846f6a26a244a715ec1ec3292b8425a966a3ac5b1da74db45411b3f7e419a467b72c4e07cecd698a3a74e2cab278a49d7cdae504026f09e45bd4d56c47459c2970197dcc0b4cf274ad756d48b12edbf913164e97b60ea3be59e41ae6ca4f5830181ac2599712fe5f5663b6bacf8f33312fcfe405d254c6502114b0ac0d02e6ead1792325d2e7e097865dac014fcd66ce90bbd9547))
(br 120
(pk 8 32 0x1075e2fe925533196efb5c06d34101d2dee31ccd674af8e8cce59a8b98e659d5e56b9a94c9e2aca98e1731cd8d7e2c078497e739e7e639b0a8dfc849158d8a956725362c17c25f01a728fb4789c0fb58d7d5f33280d8e578582ee71963677b566a7e05a77cbdb9a3c558b6909f16b6316b7d47e8ac3e7232c7745cf22a154e477344fce01ca66f7cd441fb81f9f95ff201ea39cae08eb233dc578e9f8a9b0ac7857ec0387cb59af91966a4ce4e8f7b2ad040ceaf2c63eac2df85ef5c7538d322fd5770f8b74fd2e2a1585e8d0cf3ff)
(br 105
(pk 8 25 0xc88e0ac35e4dbbc837644c871e4a9d522df2ca0d7b04d2cdaceea8af30ee042bd35125f9c97c58554915d564fffd0ac892ebe20d6cd6191d26c37f3b5c7737c379ac6c3e9981fca4f058ae5c7f817215f6229505ac97f098e756173fd3f9aff196326670f8e79f691303e6ce45aa1f85c16e902f6a2999d29707c2a6c6587eef2902e62ca0fe66749302e64a64fc7c2ea23bacfcbe8f7306ad)
(pk 8 33 0x4743a089f31901bcf9d177798c11e3897230aff4d5a645f09cc2239fffb80e8bd208fd948538769d56cd6753aefe7c170d2974c5d2ff59cc60bbd934f8ef63ed7ffe864410f8995bf831bd7f0674cc4d439473a7c657f05f283ee9cd14ad81fb397c08d2c7a207d4511f64bb59c81f8be1005febfbdc1d05bde125c64999617d3eefa2efd05804980462cd0089cff288f442647e75e03f9416b3a2e0bb99b1ed46be3cef03369b6c2d42bff4be0b69d4144492e9028f0182ef7c38a29631817348abc64a1f764bd9b6397b7aad3bc25f513373754ba9da61af7b82ca6239840b492fd394790d3970bdded151e171a834ad6405ed7c8ad85ee0ba8a7d151e034f02e7fb35635a52ee6bf8dba80ba49e614735952ad8b))))
(br 174
(br 123
(br 145
(br 126
(pk 6 25 0x18e631bb62970db3c6fe0737daee904aa35d67921bb738a1d22754b62e51af7ba27e62fa9fe79176a48d8eb3969bea14ba444dee3c10ecfedc8c70669d199a81d8745d6747a66723f)
(pk 9 30 0xbafa61bfa702e77dd28b9ca73ce189224a70b30e5d5e05fd89c4e0f3f25d87ae61bdc663087e0d6fd877b4e8ba66a16b8ee793789f83ee9c63cd567f01de0c9c117b17e03eebb646c0f2c5e2fa6b23039d6f285e2676b1e584de29d8ea481988391cb8c65f48ecb9854e9b77bcf0c83a08a3c6d3362cc5f17b9f8c5923bff17b31b75d2a6316776105a451d1b3181ef6973063bfc5bf1976f7b4b9b3141c8dba6c5ed705b0b8e2c074edd0c1c6637bb7afe9726618fd4448ee169986ce9c4c2e1d6434e964ce09587884e855e23a4fdc4eeb61d5e99a45835fa6f3c8d39fa660ced4e232360b8de4ce16278cc67e1f6138f5a3dad36ec3a334fc9206cad0b9b771248de8cc3f15b0a5d5ee919639322f86bf88c30e3b38774ca2eddcd5fa3b92c6966799a3c4c6d90ee93c432165ff3ce2a714e2b4fdb387e7138c78ce39c97fc331c4610e96633cfc696f9333b8674e9d6e5906fd3bea34d2d320dfacf15c8cd4b179316cae50927338924393e126aa7fb122e9991703f7cf2d8e18eac8dac6921b3d1d7b69105a23142fde1230703cca7e9aa0ce2aac44b26dfeea5737dfaf7578358e8bace3608baa1f9c8d216cf47bdf3))
(br 155
(pk 8 26 0x5a4e99f485be46cb0e0881ebfa453f298b70cd312459d1d685a93a61f986445bd21be359a55906cf244840ccad385c3356e788c066259db5a3356e38b7a4605c646d3305cae419560e8ac8757f102e9f96abb202bfa5c0b19f2b85d6957de0593b5e3c33cdcb845a7e5abf81e0e8bf044ab45d334794cdfe60923f74a4567475facf2fa725330caeb4df6bba716f785d5e33d685a334bb5c4f7fdd03555e079060d4afba9fa3ddf4cc05176bbb0e531831b2b398c16e20bc51a6720cc1294674e2cd8cae079b4666dc563a4dbcb34edf994c2347a46efea19a3f08b69a2ec3a7396ea9)
(br 126
(pk 6 17 0x6351a84d7ec3f4cdd4043731b0a66c70121cad1ee2277b7976e012df70f26e72e24bc38cb35)
(pk 9 31 0x933f0981605b0a3f57d94721899d0fc4a61df74f6b3d5c1b4cf9e6b70873bf19f8d6e177b754170bcec8c47650f1d2fe18dea8edb1dcd6734a3a1a61794ea109d788885f4c269fa3bee3bf9e2313fddda8e94fd5680b9b4fdd5ec0ff26689643b3d8e2b4e6af94fff5ae18c558754eee91913518874b61dd362fc16c762d39a8855f2e3904ce51e792732fd0fc169893111a66dd7557b99cb262775a6b5ffbc020ba3302f8e3932d1ecd7bbd8b4f3d4f76397f3b8cbe51d7ee7873a62b67b35d94bb1d391ed42b309e41a518acdf77d3822cf05a66073535a5dae6f0ce6e97115c50b17a59e4d4235a49194cc5085c0a33478e519e1acfeb830dc50e95a4908dfbe5acfe6dd2b82547a84f2419ac44020e2b1bac5c52df70dd29acfe4ce11a8519e15a8a6f09695c8ecf21c2efd61bbec2f6f7456efc91423d73749d144ee457d436dd669687e7217d39696173bec3ec8b2e3752fabf421cd958e5bad51e03eb897e97547a7e5a43c66309a9242e37866788e461b35a66dddd520dee076fc79274cc3f39322fc79089ba8750897fa5a45509594d1e11f337))))
(br 127
(br 120
(pk 7 18 0x35c06792f82d3f650cb36070cb14fe7d80636642b1b197a1b05bdacfc48f99f42b42bef0081df26fa570c4a65f1b157c45585f58b39c81cc7175581c3139656b99f2e04033232cef2fddbdf21ba5c1695c659acab711962d173608fd86c65bdc22d087f9f7ea50acef632ddbf3)
(br 145
(pk 9 30 0x971ac430690645dae5d5603996246ab5f4978f23d84c7fa1234955fb91e60c4e88624f13ca84771961f9ccfc2492ce3eedd55a466c55e68fd4790d84c2d6728e92c4d563065bc9f8368eef478dec58cb4daea1496113a22c038c1a0cd672c6d240f4fc1a2fb4261f76bb94dfa0b11149d71361e2b344e8461fe78eb6176f6b8d862cd3d1305b8bd2728b5569eefd396501dacdc3a49c5cbe1fbbe678381fef669a64748beb06919a0c03fa626530ff09060d633bbffa6798ddf42225779691e2e4185985fa0d77bdc964668325cd93f666f072301cdc4cdbb84efeb133094cd6cd073271238dc7818f7df82d2e5a371977a3d0e75d9c30a5c562c648bc4b44ba7e26472ae66e25a43907deb387e11b346c178e0d60d139f923ef28fadae07c621565306a477e961cb49a109e6bdc49fd1067937896ef28d4226248196bdce5bf73ccfb3f3)
(pk 9 31 0x48dd4f41a18ebef3df951130d6f30e2c038132c79eb74fd03755a00e9f7968c1b94b7805fadd6b80d15d48300bd1db438b798f4cab7d99b6731c83cf1e96b3c8f9f2606593617b5aea77c794641a2d09c46d5647ba9466b62cab01a28e5bdc38ac7bbcb9a7d1eb3fc8edc9636b4e5953e7eb5a7e41b746401cff6f91ae3c5f2b753f40628d636f467be46dbaf6d76f0bbe7a59e46ea67cfd1e032fa0c6e13ca7e7a8f755bee328ae3afd508091d0710f22437bf3375b871d672b71684a9139c348bd3e794ae1894d3100c5dba32e631eee18fcc0f2318fbc1b14e697616b3bfa8171e3aad699af88c6c247f17572359b099f32f9fa031bd8e8f0660b0fdd25361667349ccdf0fd1f174932d88098c1a1be245d4e8925f4c68f359b2ab16a62c583375394780dba558625303bb20d73370de1c47c8cb41ab3865230f91f9ec77ca7dd7340d25c1af236c38b768cd2ead95df15aae9128c973bb098cade6b7ad31af3389faac65d2aba44e416c721cc691c4a125ace557158337105bab4b9463b9eb4d22efb0ec74cd1e43fc968f979ea4fece9f47eb)))
(br 119
(br 172
(pk 8 28 0x1469f08b192dad3ab226dda6796c44e1a8eb98dc0d0de852e3baae91445a66dc4b7a833b2b6024b7179cb31de5690697037981aab7b67645a0644259dcdc59d14833bec41dd461289dcd1e37a336396cd8a33c82531a2906f6cab16399c4e0d2d516f1bd22cd36e916d8bb2f6d14832ac55f36924496abbb9a5cf2eac0d0379b4e8c41b9d5c3cf325c744b6eb340464b6c7438045a9c4de822c491dd3bdbd3eb0966c4cef40391196caa12d84ce9fada641396919338346dc6a3d1557488977f7b28c22c876fd671469ceb9aa32d43cd87f91e426f4dfadef3aca377a84773d2b)
(pk 9 26 0xdd59df29f32b54cca301a290e654522e7a32d15058605f2656a95c83311b1e4a15bee1b00f5dfd876989b18279562f4bb33baad34d561d1983306b358e9f1cb027bc51b370d8dcf725bbca345c167aeb53558cb95af046d19f3208cb91ac5e9aa0cc35ca379a7bc78ce0f1c25d0810f3cd1fd600f58049f79872bb4c5aa303ef7357a0339bb42d4a347bdc15dd3558e4aeab019988b2b8bbbad596df80817a3e2e6447e539765a688b0ee6dd4100fb18deeca572d946dd75646d3369c258df991da163938346963a28efde7a56131a6116b44dee8e906f932b54ce13759e8116c448731d491145e25c5c8af2037ad68cbb2a13c96df241b4f29ab1d15311b34c6ab7dcf9c5a232306595aa841a8bbac831395c720cd42439e5f28a4ce5727dbf98a224e45ec73293ef31cb179327558ab2be213380a3d8ed8c8c5a1ae6f75099af2d33e56c519315fb))
(br 155
(br 172
(pk 8 26 0x2d00cfcd328c356725e394c16794fd389e469898ebe2ff8e5337d2e4908dd20fb282d5bf344ff2dd119a78a72034ccd601702b5236e807330356c02d3278a48dac63726148c1d1e1bf93745c0c434450d2d508dc5ef99f80f94fb72dc978276e99c830351d6b18d034833785b9339a498f96b2d4ceae3589c88872b0349d461b396b63ab4743e3781e648c4b026b7c90e72c659a8b95bbd0069b5a974b039b7456fd571948d228f399f)
(br 179
(pk 7 27 0x654b9069c16790b49a90184581c6f48c26d6739694a449d9a0b4cc1d0460ba664c539504e78a988ccf22cd8b789ace40836c5a77a59c5a6e7c48f1f9ccd9169c6f10906ca7976e56e912fa62368a6a720ccf406999acc8771b4539682d33c9a90643b623780cf48b234ce3e4fc5c9fef)
(pk 9 43 0x67c7c1292c56438964e29175c55ab72f88b23792709fe87e119bec3390979e1641e7478965f026ee5e608bcf9c01e7a33885df91a5761cc651b291789bf58b31a3cbf4decced3327ab382e72c1a159ce8359d1467aae2b51a4362d1d2ad2e9f8b12b791a15c12906fd21cbe6a1242d3f2f9a83a4b97cdf67e0e9d9bfb5e29be26c30fd97988fadcce02f235fd95879a2779056e6020ff5c23919cff4ded332f9c708f83541d04ce0d35419d1eea91eb4967295e46c38984d4605967ad36671af04098ccace0bf7834670ce77933c7dfa790c4432377cbe455191f4e20f3ea9be95ce794c664f58759d99c17698344e662ae7947487eace5a45bf4068f06a2906559496cfdd34c4bef93d39356fdde99f10dd712d9e83e9fc8d3a5cab6fc062627cd2906b2bb77797cd4e407278f9f016d74ccbecafd246f2ef8e6d4ab392fa67dec305dc4c92d59602189493b33834df4aeb3b0edd413d31a7da6271706955d67f21946c5c8b21c635b16672daac12b4cf23bb5cdb9cb2d068de028f156c612ccc5122d8b325b73a3da68bcc5fca2e7a998973e6c06bde834fd9f2325a571bd0ae1572e0e81131b667087cd5748a6761993d6982ee2d6329c8137)))
(br 111
(pk 9 36 0x3087ce4920b949b762c7237d9245934fc653bbdfa094d65b0df103f8ed893fce0d06d9a9c6371039b0de3134a333905c4c3308b7e86f32a70b1db9bc3a0da73908dc5d29982f6713996466693983844eca5aa9162dd2e610674fc1716e9656eeaf9cfd033e17a27ff425068f5fab6d3ab44b5f1585f1aa0c65d0aeca71a6d9a418349195bbeef4fc17c30f47653b620d7ec8d862b45137787c170194b8aac27f2bbddbb4eb63232672ad04e44c6c64d62b7397d871e23b044f9985fa9f8ad1e41b3d14171970ccb625f13a1122c3e03f84e2a417756ef89b0cadc12ad2d97c5586a0a845291959fb3f45359efb099ecb3e14881d8b2975641a7e2b6b89e3b8b341a8f35a29eb7fee1cb5189ff70e3f48f22ec8981b4f2e3798fd2acb1774508c177e97c37a45ad94f708c60c7eda7918cab2c5dd1efd2f959841c8aa421c967e95e39acf51fee1bf3792d317a332b70da73de79c6937e9c86d7c4b31e7cece7d9c1b59d3cc4692753849c19e9ec33825479235b5a15f306999c0726ae15f48d224b069ad1e5ba137)
(br 133
(pk 4 8 0x1687c0c12a2e8a9168f3d35)
(br 179
(pk 7 28 0x73ca669166407dfb161187ecacd59ce4832ffbbd93a5df21c6471f23e23ef7361fc36fc1b8fbe4a348b1bd4e81ffd3e5e42b973df161bcb8e55c25e1e793a0b7569ee619b7a14e96b752f1f7cb2a09e82e63a72612c6f3d48b6697d4ebd81f5a1fbe5429741270315bf7949ad17)
(br 102
(pk 5 14 0xffe81f790defd8f8999456dfa3b14259bb1798eb40615fb2977a2e6b3d)
(pk 9 46 0x23e06f302636650aeaddaeddb3968c8748c16cbcd15332f98c5f22a5d9acb1dc715ba6731c3599d2d571bc1292fa66dc6b8de0b1be390e770cf3958c651fc86ffa7a1cd1f2b91a4589bf63d8b0ee06dce9e46ea8252f81c4e1a5682260b96cf58b47fb2931dcdceb3fb0e916324b5a25899cdc1290c6f479c82ef6d373d0825c8fa6779655f305946e71b320941747b1ce5bf5a6cce0d7c9498cada91f23f9e0ce477cb08da7441d1acad3246d2fd5097c129af7a2e793580179ffb658f942b4928bae0d11466adef98f1b8061bb1b2c8c360e508f64d2324b2c7c87e602b07025fd4cce5aed334b473f33e4447c8de8918bccdc55b1d0e2ad4e9faf22609fa0d2e3a519a9a4db8871b04a6991b16ab8d1aad8e366962c56be916446f1abcbdb4c91bd0ac4fe46d63c3934aac6f3ca9d8f9151f7b6671bd9a6305c4cf728377a5f42b8de26794fdcfeefad11420f75ae0948bcd22de7e10a8ce7982c41fb05d0ae37b9dfa7969bbeccf4264039a98c8bcdd944d4250ad297c8cbc3fb8518e7339f23731bce5a858b03832d4369627e71fa1fe602e0374ace43c8d4673a13d9dcc7492b146f7f241ef133f77a8fc3)))))))))
(br 180
(br 167
(br 190
(pk 8 26 0x870cd971dfa9113f83391ac42d18bc35885d789e3e21e3caf21c0dba07f999a333f23cc287b3867d855ed677327bad4899e98477f1c1b86154e1624b36c1bfa9f896c22a99c0b26529113ee80caf1495e68f3d30c7c05f3f98f23ebcf1977e7b33ceeef2580a3caace27d48f0cd0f80d398e0e56e094cdfd61d1e05ba4f247d6af23facf855a863efc6c0b2a9f024f669fa64e5872be2e07f998f2b9e8984cf1f2a2ea46580423f665dd19fedce367a199f3969f97f0fab793c32f7333902e5719661c5c4dba6f1cebd3e06123cc34772b7016fc4c67aed)
(br 198
(br 70
(pk 6 18 0x3ab0f3c534eea75a251fd7be3986eb1738a902f0e38f572639234f1f0cb8ed0186ca44f98bfe7a8b09ed791e09a7028bbacf98667a70df4584eaa8e3946ce47c7c0617)
(pk 9 29 0x713ae1b09e9395e0712b9e1a62ade913887498987b70b1313ecb3da993c57b6e068fbdc0be7c69129df25774b6fc6a889ac689c1994fdaee4fc76a8b6436c71b73094dbf7ba6312f127cb2c3274a7735b78067c31e1b3c4deda7ef72dbd60d3ed1a3e4f01b9844f2cc63f09f658df43aea98f1734893e8b1d29d3147d481d7e9e58543bbe9d20778813d8fdcc9e91bf8a22a16034fbd8d91672dc4afd0de5489769d73fc4894c18eaf5bcb0e9d653088f47e2d91869f2747f8a468b1381712a7cc8dba89ea662d947b0d3cea7acf4fa8b7e2672d2244acf0327d5c06dbc7aea7ed9cb675bf67fcb03aa7c460c9e269173bf9c68547e0ea92dcc309a8837f4a73d753da93ab50b79fe34da7962dc96f72730e225973e3460c9e91bfb5897f2937d11a59608a45c81dc969f954e119ab08f655b567a203479867c118a9330c227ec7c9f7a171ed45870dbf350ad798696fd186c79e32c3f02305d1356159c3f6fc65a668f6cb0b91e9ef73df31a81cc97f2675c7cf4eb5230819f3b))
(pk 8 26 0x72db41af72cb4ebab21c22c1167b3b9c76afa47d1e3a9df75a849c757b98cb47ec40291a2e26d3247eeeafb789c1ff2cd620358603c5ccea9e89deaf4fa3e51dd089def7df4a26e938db3dd42331a2632f654af657b2fc6eb6afb6347795045a70108c4d3ef6cf6d7317fd533c876d4fb29cb6fcdd6aea91fa2d1fb636f5133ae7d2329a3c068fbd83f2aa41b3d13e2cf668cb0d1ecaf60247cf85422710347c1f0b9ba13da57951961bd9a3074dbd6f65959c033e29656a65533ae6f11a32bbe8d5b454f49d3ebeb3efe3d9bb94049e8fa7d8ec37f151d78e6ffabbdee8ba576ee017a6526537487e32c21effcdba014e6e9527d3d1f52374a93b99ea7d1f27b1cd8a63ceb270ca3f8523030773aa9f744c0406d6e9f7b6547d1e7a1791)))
(br 169
(pk 8 29 0x4bc361a31e33309ba96d05b0c6f01cbc917d417246fda102f7e05e22367b71e08924a2dbc4e21a3f54a459cb7b68883a0b9f022892f272677962dd8775528572457d0296dd034eb0272d849ef64b8b8f6825f5b5d2051d61a3dac4b14ede639f56a6175b7e367ec5de80b3bffd4ae6e1ba585c659867ca4a60b27f889d86379b27ce615c611f90dd97b24a5705b8a08cb1b032ff22c37c39ec6f67833acfe857196d61b8b86f1e4f06b9ba9427947899ad920bb1c6b7acf6139663fe9b549fb3fd639f56b8b)
(br 161
(pk 7 21 0x349386e4c918993f57a31a3d756db0390e2c427268e396ef35ed50f56c593b0c9e8fb1d17162daa16e92dde6bc23a89b98cb05b1c96e9dac261c595009ad3f25bab46094f23b835dee62c5a6a1155234fb61cb6b50a3d17778d654db8b06b9a3ec3ba92e5e7567ac2e942bb4dd959d33258b747cd2f6dbac70b24f47d67736692c57166ffa22f95cc06f6da68fa5ec71bb5)
(br 159
(pk 8 21 0x1edcb3d29bbca58b1af523e0b95433d9d4abbe44dfb18576865436a8fb9abc05ecc6bfa4615c373542ba45b4372ad602e7a039f817c5a442b9e2f9e7698d7f7b2627eea54434bda99f8b10c6363a27f8fb4db09c8bd990ea333f765ab6abdec056349647dcb69008d63ffa7e8d3d405b46deb1a379add386a11e8a5ba7a4c1f71619eda58bc21fa1f3384a5df0676695b825358101b0e4f196185a43e171b50b753f479e99e4942b8622dcbeb758727a453f3dafe7)
(br 198
(pk 0 0 0x0)
(br 187
(pk 0 0 0x0)
(br 172
(pk 9 29 0x25dd2c74b039ad920ba3dec064f72cca8fbd25cdc0732651dc19e466ff74755782e797b2637da190110fde370c750a5ee92b7020b9748c9e9157b746df7fb60b807d86fcce25bbf8a3e7b84c739626af2f8cb77c92c97504a56ed3a12f85bf02796e80c6ed3a963c8df171cbc3a3c72dea3ed203678b4a5dce25f4a44919bc0a7eef699e497757a6b6ea73bc340f907abbc9f99d5ed835929190ef2c16e91bcc23767eeac6f0bbdb05a5e4f749ad392fef3d98d57a5d2213da540f8d2694ced33b21af6d2c129e7a86cde55c966d9e5dfda34ad513f4b2634a46f450ccc9c4cdb038961b3e20b4c7c75116da6e75af059ed92c2e2583416ea6db9e3a3c31ba8dfc44f11248b1479b6116a13d36d78ddcc08e3d51f18d1628f1b8f6bdba110d9d79b1d1e9f659131d9a074cc9e264b59c068fabc6e8f05cf4ebedf485f78b59ce2d54e41da3b9b607cde277a36e3c83d4998929e7e5cd6edd318dd7f68cddea6191045cd1e0b02fd2af1a71c234bb695eb)
(pk 8 29 0x19e5f04ae7f59c8742b933b69e54237a7ebd22ca0d4105d8ef672c0e4e5209cfdcfc2d3af6ab9fc99c967542cbe0d4d5c761c5aa644ee581fdaa113a84659acdeef8ed99e320d3598e6f396296d98734cbb52232d42c3bbe31334a5fa2ee998edbc195b8649dadb41a4b61e7cf4095f1e9f81705fc939f8ee2364659408dee359a0cca61f4fa62032780464a695d3f02f86b064f48ba40699b4d39e855cc9cb48a5dfa9e3e278f23c1a820bb893a7f1723ed635ee80e81479cb8b754f58c9daaf583412793372c659388bed27a921d6750f3))))))))
(br 195
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 172
(br 183
(br 117
(pk 8 29 0xf20ea2e3279ca9fa3edf94cbe2327e0f03f8e07fdb59c75794dc079b3ab4f19624845b68586f81f2624f5824c4d907db66769fc65818ebf2c034bbb22a5f67f143c88f8d03e3626414f4e0925f7b71507cb11df6ca347c0f6677561f2781f2b64f2cce4f03c2ca60588c69038896c796eac6f81cb80aecce5303cb2454f558f259ef06fd46dddc64b66c19369c658a62a271f156492759cedefe5f7394c65c509917b703d99e0ae27452748b9edfca7993de22f76e4977e51560ccedc0c371289f56247dcb0be87ca759af6ace1230ce6b7659ae7474f243f59068bb33be55628fc132b909f786dd4874e47ccb9fee83aad314232780c164ce01936e8348b8e0cfb7128d3db9150fd63b70fd7ace134198e5647fbcef2a5b21)
(pk 9 24 0x1624eebb20e94d5e25d5eab445b41669638d3f314cce42119ed9d8f937030eef48a039f27f9c26e48f8f62e7975a095e758dcccdc8a162b756da6ea28686c6e9cf6c2e32c261966ca8e93c899b4b86cad5e2ada0eb34a68a5f05e3914ecc28f93f39ca7914a82cb63d784603748ab36f6db791594842b3179e5b0cb90e22f4e27eacecbd8f93f729f4128db7bc97779a42371653bdeb9cbe04974cc97c74fc171920c273cbe533e727b74ab4bb46735f5a2e75a8c365603e6d176ea84175e20de9ce0627f8e4182e7a037589cac41c5cf9378f865f211ba5d5a5e9745d3f27b74f93b6d3cb47c3497858cb13812a02ca9970b7e32d053eda593d4b80f783d4eca9f35815794d05cc8c3adc92e6c830d959186cab5f51703734b697a7e01a6d8e41a84b65391bac7205146582c2301d6f61c6594371986e31c353b2a336edbc9de368b9e48313012cbd0342abe9ba6eeb2da5e69ecf5))
(pk 8 29 0x346ab906ef07e5c2cb471f20c6597d65479cbd8dcc206bc0b957c8db191b55cf77497e73e434dde6578088c191dfa375697966bcf51d55b251e0d654fb9c15c28f3603c45172da74831bcfcef156f5152f6536e47d1773e127211eed00a467138c5014bafa1d9f94d2e7a6da447b67f756895e581f91833228d997c8dc9102ab09eab2de15714bea5c4d22ca7203b6bcb6824bb4637a85d597d052f7c81c2c214e0b9b138b7629c9c40917e44254978be96aa4672cdf2fb348b1712f3f29b4637bab0f86cf29ccce16ab1d9cb289c2666090482abeea5e91f906f756c2ae2a0b2898d8dfb407e5c462ac0f327e5593fe6918feb))
(br 190
(pk 2 2 0xeb67ed)
(br 189
(pk 6 19 0x1d5e956326b0697c0ee6c7151b19f965a74771097c1178459490af33507f1cd58720c544d3f3628bcc21f0aeebab375c9179aac7a76629487eaf1de45963fee73eb27)
(br 169
(pk 4 11 0x45c04d58766a15d924ee2f627c29f)
(br 105
(pk 6 22 0x3736f9f82c06eac597a8e933ba7aa7907c4f8ea46cce027a9f0a9b856a5560c83e57cc375f3af9cd615b9ab6568ce02ba469f4b39c228c845891fc59d722077b)
(br 159
(pk 9 29 0x36c535617901831ac599ea63a9478082ef62cf37b62c4545962c0bb162acd50e11799791d9cf7629c9cd1406021f1b727403d7156591bea62c8731a07e5e57b16ea6c86aab05ce5808670bd290d92afd84b539430ed4060e906d71ae468cd1e7205f2bab084dbab1d9a05c46648ae60ce37b1c6a43b40772c05ecf64afbfc59d548e7149e366ef5292b3f37060c74994f11793a48cd90fca4e495fa9e9b9d5bf3d2905f289c8914cce55b3d9a7493321193cf4451355c787e63e50d63f88ee38b7e438ac5883465c56e87c7a165267e1316b38afd9bf3535632d840e196162dbf8a0f89b75ec2e07613d8a4f7563b1bc6c9d39e1f9cc3e0d05d2f3959c55c7b3410c5c709666661188a67161894817f66e396268f616794c6e45c70c59ab39842dcebc4f35dc0e9905c53a7659bb59609f4c2f59c6ea7eb89fdf18335db11198be238c5364cf62f09ed48236eba63a1905c6c0e1f9c82ded674bc9d2b1f)
(pk 7 25 0x6e8232cbeaf0dc073f3948ded8d9016670c4ac1b656ab1db2a5fd60d29e61b2ac58cf2b29196ea998df1cdde2e75f39d73e656794b58b132c8836f74dd8a0b28c37e94b02e5e27ecce968b87d5e9173834cfa11ce2c8b8451f118d0aa9038de8f7b8f9b4f28fbd)))))))))))))
(br 101
(br 162
(br 185
(pk 9 30 0x63818891306c4a2f32f82da67be39cd4a09d40fddb164833b160d466f91b7387f35e1da87e4185b154999b92ddb06bdce7ab1cc648ad0580d8721d2c1d5a83e034720cb449ac96f7dadf82e7bb7fec32f6540bdd9de975fccbb41a72c5aec0637843996f2acca4cb140619fdced5ec3f6fd84875d82fc6655da2cf994253c03ed487412f8223c1b54731bddb418859177e7bfb22bdd634b49e72e345c8bff8728ad79eec2ef6d74be40b95511ff5fccc20b858b61bffea59fb3340c0fc32cdd5386425998a43a7c0325a29b2456674fd2ec58973fb405c22e91f896c661d981c4742e54f709a581f9fea39dee720f97c0eeac55d6aee1fa90031192212f769b25498c52ab7382f57707e4762c8321dd5a5ffd1df64bbfce58aafe5f58b2936a5baaccd27ffb946e99feb4457361b5e723ae7757359956591550b6fc8f98224250ab73bfdadc24878a0f8225f71a6511899e68dabfd8b4be118db18337d89c8bab527673ea23ed398fce4542742c9ec3079385)
(br 213
(pk 9 26 0x36f36b7074229e6b997781e0b5dba4b32a73a28203f8e2ded0b8f7b38f7b75271640f0ca4762611994cbd46ab35d9462a72360f93f9a7c2a172efd88ee57563c0610f95053ea463a5be5944d389caaf672d849e1d9b5b0c92dd3b4e6f6eac2263b69ab097c1605fa47fd787ded1e7574483d4b3078a34e7fb480f0d68360b01f56ba8948172a154e6b28ca12dfb13a0dce353ae396cbe6b7393bdff85547086d8e0b0fd3f456505c9e4ea31e0ab5bebc624476b81f9f04f515246cc6a11a7e5a129791cc697e717ff2cab73fa85b1519ed3e2fd7f352783a720b6503f666341578ec9d17081f01c0ca368cd25aeac8ea14fd7650846f731a7e5191dd5fb4782e6be2cf7663b7500cd64c0fd79dbf302e5422130992c08b58c9473e72ca3b3180e6b14f6ad9916bd0586130f9382411ea1bbf93ebe05ca8be2a17d235bd90e51a8496556683e5f0be0705d598569063c06e14aebf9ad766a6345c96e4263f1d92d7cafeefa66a17bfb4ae0731b24d4d68b92f284d3843fb1264f399a544fd5485)
(br 220
(pk 9 35 0x1cf8d7bb0e6338daf478aa798b1323bcb2d970359ba8508960f29b700f466bacc065f8b57d3cb6b176f04fc3650eadbd2f04f08875563685df4030b84a29cace68cec0e83c0753cc9e5c8882af63898119f36affa66b2ffde1fcb98603c27525e47e181f5d128ecc61f9c82436140c4c758b5e7d7ff6cd75f4be61abd968922131b0363e2c0d93581cfb69466377bdc55df63b2b0c2e0c4c6d76d7bb29ae6bbed3190e18a5db2efe5f518a1561b6101bf89a5d1e364aa14558e4f0fc36065a0b9d70cc8ca76f2a8b73641725a364298cbe5b5138dc316fa87e2ac72791d8f05ecfa451e939278075c065f73754e0d9e94fcd65b28cc631a2d91d25f8d93a62531b1ded15cdd4a316cb4feb3796d1cb8ecb6f4aee0b86b2ec32281966c62de5b05c77c698e9cb3439d2ab239687c723cbd70facda401b460e9aa3c256b0ed33460db37f2d3b9169fd3103aaa66af82265e9244ab1f8c6b24c539a37248c7984be590307ce901923163a3297ed3f93b6596b8d0443f16e9747ba41f39b30ae628f1c0ef50914b9863b14247608b34be820f87e727b2473728be0429a7d4aac773d70b224e59064389aeccaa35b244aa9)
(br 199
(br 135
(pk 8 34 0x3f300c4c261f23a0f80dbfe607d7d8b00b9328598c9fea059511a3c9c73f34f309b451a49d141f0b8872caac1bcd43ed183a4b8195659654fc026bb31ec088c0facf9806171af502e546547261135d129b2abb298b4cdf61db40c8f721f82e364a74be93d94c2db9ae0f1ae9ff6ab2874b47b570d993326a83dfcbff7c729cbe32ebe18d7a91d277bb4d66912605ca837ed53193b358705ddf7515130b17f368a1fe91867cca0307dce6b77fd8d6052b90e61df8e7f62dedf9cb20dee264b3550e69c933015f09e1c8a9c6b474965ae712ea73c78aa9)
(pk 8 31 0xb38692cc339afe55e519a89b7d6c6ff94160b84c0ceae9fdd27cc74be3965187c48c965f7490e043fb8c0784c2ea9c05cc89d2ca9b5d583a11066e5c2e3796045b97d4ba3dccd5d5870182e1ab4579466b7383a5bd22ddb131e5c634d2731cbdbd761d2f277505c3e03c33096db455d5eed19464729558234bc6511cbb4fe5b79be8a69fca4bf31c2e5593cfc5a43ba5847657cb956da0b05dc6031dfc34fc1d2a5fc469f274f1f2c728ddba8497d455edbf35b9d847351ba811a80ce5906dfbda3dcd6c6918d4887e72c32d93dae554b83e519acab01ed03e35eb14e90b8915f860b8f6e5fa5238b))
(pk 8 28 0xca30f091d8735970466435af2af9a3d140f9b05c618233387680b475916819eea4512cbddde975bd439ff3fc22da07949501ac72479b57190e0ba3c1131ca808d6842bbf457b20caa36ff61738925d388ea5c07c693108a7e5a5b7b7d16e4780d142e30c2e64546a971261da0d90ba3817594bf2afe43bbe12f7411b25a9fb6b4cd5cc54b2ea01a3899a3b37f8b217119add7f44a98ab7b5d1e65724b819568a4ec3913fc6ae4455d983c07c46720b47b4c540588faafe260ba29d93f05f165d92236cd083709855468e2b53b2d1e9922b41181acc972dc910455607ffc4d485)))))
(br 156
(br 135
(pk 9 35 0x28b1e63eabdfc86c9475f20783ee913aa18a459f82c9e36455d85c0be191793f9a27b0c6caa97f2ffbaa49c631b020ecbb353ca45dfe2baa5df7d3f16f64a62cd1b27976e41611837ce0402424e5f05d1cd3af06c32ca5d8b755fe47b97ecbf82ffdbf963636477ce917152e1f92ee4970b62ccf551a7fc9c67c743f4ccd49d15482e07f0c865927e13d9513f8a4c4b1cb35af50c9328e2a1d83f32cc73ba755ab08d548456b67c48bd2394f844f6c24708cec8a08f082e4f431d5b36c4c6c37be70a7db8b743e374af37fa8cf651714438f50b3cf6f491e13353544c56fe05d3c7a8ac67b0dc67863dea15e61acfca1a2d1e43b620fa8ca13cbb231a1c91bd30e8d05da74a323ed4befffb91e8adf9ba6dcef62196429f65f9701009b059549e1b7bc3c2519d2e245bf8849ee611ba97ded1c47292a710b89)
(pk 9 29 0xf923ebc6c6bd4afe300fbbd104c611b7417277a9f2581d921894b0a79d5e4f7f6c773146e7257af7fa896c32f2590682e912fbdc9ee6c7bb3a81af60b67b169177c0e55392f93ebcea6ab6e60471cf7ce57cbc82f22acbf05c0f9b0d8b7417b233af610071d59aacc70bb4dcffc4e1b0fcbe1853d4aae2f6912fb0a7d8ee6af26147ecefd0b24d451e39ee64917b85c3f131b55caa979ee5c76dd2191ca803dffaa3c0632d460cdb7ea11d97fc70111ca8d5adce6ee10de182e0314761fa88eddf06325f35b9dbf668ee09c6c32b8a3017561d87ec7b2a8663a73a87f3561739382edfbd9ee33297a74a785463b551651aae4746def6542b06474b72786ad27a7621e4fb89245b746c90cc6e927a25394759ce216d71d8464bffd7b24f7365ff3c47717a0bb77f1b4fc9fce754f708bfe3c1b63c34123d86173fc0c7ac347a3366955170380c1773a247fb1e90c496c23bfd22d42c96fdd2978a8b9ad8b08c9e273e4f1f))
(br 161
(pk 9 36 0x62d8519d7b0cc3f6820b8097c870bf637b1da3d5723e3f5e0741068c3afc297b741701ad45d9a335870183576b67cf6a2f1c57e1f78b799ec7f142c2b403bf03b8b2483356e82e8a0347aedcf8caf612bd8d1d66a2e1fdba820b80d3ee303b9a78c645c705c069f7b77b9930cb5eb4068faa8b47bd783ed3412bd68bf47e182e6a2d039a92ca355dba52c282034f16cfb9b5872f0c5b3e526a0ba280d1e4f6389a3ee6b663a70e6b65925ad2b721cd2aba7e077b16b7476c955dede90628eec9fa8b45501ebf0c9c170193c55e69f63a3a8fb0bc808da8d6080c42d22fdba01a131d2ca34aedfbd8f708b747c171235986c76692d6987573de851d2acf6f26a97954d228d9ee927259c891db744ca810a871c1762c049fb16d6dd610196cf4c7ca6ef3346af63d988bb9e51516e03017b3773d8759abdd5aeda626c2d2019f4bd6ed0c73ac56512d522cbe9f135793c66a15cadc25d5e510a45b7e2da12db24f3cc9f5786816d6f5ca8f4fc5c65dad6097a09418831fcca8f27b9f18d3845a6957b245a217a037155cbe04f94e27dd89fad2fb98ece4d2a15fcdbec0e97acc4da6af612a375a98f771f47)
(br 186
(pk 8 31 0x169ef0a1bbe0b396cf1bc69f9778f5cd85977e05c30c4efb9ccc056187cdbdf0c4e6832581fab9b14992aeb3c7b5c16851b4cdde5bc2e634fc8103e3a4db6a664f396dd71197a5b3be0ffb02c78071f472700a876df6cf2a7786f6e39b4f68d06d076a5c14156dc9062f505de8e6d4351a154b6396fa807d87150ab46c96c7733a7ab6aaea3473eb22d773b5036d247d22f542155bc9cc2a4f961c747cf5916c71502f330fbc55daa7e8f47d8e41a45bbe3552efe721815e7fc4acd2f756af)
(br 159
(br 174
(br 185
(pk 7 16 0x918e7f6c60b9ae52153d894c8ab7562d0b82d99c68d31d46c7c0bb7f94c382ebbcd2cd5726396ea508563f6e1a5eb4f095ed60cf14c736c30580c422fcc70b8d221e675050702e05f0ca9f27ce3e1329171c06ea2aa40a71eaf5a8f96921b33a2505c1d616fc145bbd8a89)
(pk 9 26 0x2ce8450c7bd02fc92dcec250aac0e5f068ab43b1c7a71ba62ae84c3b121cbea7edd8f9953f1b02fcb0835ce65d329d17f0fe780c87df473c8da6b450c7c870502bd134785ca116f04aec90e2b147da741a4181b8448ca65873d1b2d357864d98d662ac2e20b478630f85dcc85c9106d1a09216a7b0bb619f77f1b2fed6d33dee97f2a0304f347abc8b8e0dbcbbfbdc7c3d7bbfb8a3e8f5780c9d2bcf71f38e380a3d68c60685359ca3d7637d2df89c63e755b7967e9029aa8d015dbaa3e0f81b9e1d5c8f713482e0596d48bf1c0e5f06933e728cd62da11ae1013df1943ccc32a739065b85b8e519afab3e48f3299eac2a17a2d1e90f8621fab1ad0a29ef3d3f284a885bb5e18ed584485fad3df198fccdd2a6196e6b12b84af6fe1e99509468f35abc99232ac36788460f98cbb57ad3b66fe0709619a741bec06dd2250b98e6c196e956d5860ff38fc8b))
(br 176
(pk 9 24 0x1d86a80de9b2dddcc0455ed8e11b748a7a65871653f612d2c48fe323f3433d40bde107a7662dcf1eb680d3c41890ab3cd776e8355d2f3b7b3007b75f2cf69dbb686739a3e1f1c63db5a994d63a579d92bde39b51a8509b382e096547c2a17be4cc8eb6b57b098a050ab5b29310626f724109339abd2369d0446c91fe3db99eb47566442d49f8382e3dda0f9157d840b88bc9bbdd5b4ebc19dba2dd8d9681cd4d8a2bded0ef81e6a293a29c205d3c6abbaf11f27ccf7d428bec96d61355793c6cafe602dd63ba950151f6a26f6e76d30bd3b7b30382f9441b3c527255d44c8b1566ae6cf038e63a5f07cc7c2610bbda4603718e5f56d153161963b6b3dde527203216b7044be0fad19e5bcd6c922cfcbe0f98bf613d88178e8a5b569ae53661913e635614f02e23394b0a3a47799523bd429d2dd2784652e3757325fec17ca648979)
(br 182
(pk 9 30 0x22cf20bb092350ad0639241a4583307cadd1d64c7c236ee22b1b5b16a158bd9e31a795fed9ab38c94845985e59164584666e7ba49e0fb29dbd7b7ef06716ab1a5a67e1914d67964b16cf0b0fc6c28358a142e2918d31e2269f969c53ce4d21fb0d9a4cc9e6d9435ddfb23e178f22b748b76f6ade1166a0b93ca46257811a8c898b72829951e3cfb1ad0b0f9a13668fe05bbeaf45441933d318b618f8b76e9567962ddd27b884582b8556148f8c4068b0aba2d679f9cec385c1b45bf93d94c2d4c2e41773c8b0ab9fb3cd4beba80b1dba6305da74adfab0ab0aae965b5bba542bf9d5ede615aa6a5b782f865089ed59ed30f85a54adcab6fc5fa7e419e58db9bd8cc7df2dd1df07faa1713c9518183d3a72d177c8520dbf508626a3dc2988d984cab2dd52b9680b24be61c727b98aed)
(pk 8 25 0x5df3806458c47f3b1ece73e681ce732008cbd72c5231b16f684f2019ea458b2948cf26b47f08c7d491260fecf5906250bd3bf8ee6ef756fd0e130b8a8916c9267b48a7ea463ede295fdba91b0f3cc7c2ea7b0fa8c0dd519b0c31650d990380785cc558e2cf497c324262fdb31658922dad920f9e52f296a3d3c817ef97c21c76fcd44d8b1575da1a71cf41f28587eac34d53340c5ba448fdf8cf509acc7f3ec0450fb35951ce7eea5f7962dd227c9ade58ae78d2f4d804f709230b89))))
(br 182
(pk 7 32 0xf4dd48815ac113cb0d28b6a0ffcc4fde3de7057cb62dceaf01c921c6fcb64b6a8b17e6d4f05c9fddb48dd48f156dcd7381602e2e403d2523a8febb0fca49e720b8aabd60c0422578a8341774026c6eede66eb6a46ec90f575a0561e302a5815862972e61f5198619c4b8e884be8f9a4f2ff)
(br 184
(pk 6 24 0x547f07c040ff2ec5d5d95a741ff74711ff0ba5681f610a35b0c558fb13abc663a5a8ca4425f4751f349e5fe3d43)
(br 123
(pk 7 27 0x1c42350a5c49c5482b0cdf31f0e77dace5d5fe757f8ecf90452e436b8cf5a5590ea32f8851d38bc8a15bfe2d10e5d9f8467adda27d9edb42e9780ff93ed3317718e84314aeade4193c967b51bbd8e32e65f1b35b0a380ff9ae243a856943fe419dfdbecbec208f5c164b7305c48a50c649eef27dd3ab1c3b521bdd25b09ac3fb0c86d5a6af138293)
(br 185
(pk 8 40 0x1c46a6d42c768faa29058e95ddf77a878bc1b5c16c311c2ed27155807d223f19bbcc699107e42529736a5a6ab7e03f04760b6b98d920ba286a0327b297c16b1a912ac17dd36eac34b8505ad42b580bf28bce2ad6c2479a97dbec37848a0d5eacd02f64a586c2350e99b2b84ae5f650c4db5ca585af186bf3cc8a1a1bc73356dec174bb7eef16ffe614303635ff238198d95220b88714299f19860f0c83de05b1a7f9900d4a15c039167fe17830c4b6c7419929c4a7c4d767aaf)
(br 99
(pk 5 26 0x229ab0c4c6406e975b2188465b1fdd4964f01731aebd8e4ea31097d1f34bfd1d)
(br 91
(pk 5 15 0x7f519ad8ef68f5193c1584a41747c9d5e037fad)
(br 127
(pk 1 0 0x6b)
(br 165
(br 172
(pk 8 32 0x14664b681f51efcc7ef7500e25ada0bffa835420a45df82e6fc0c5a5b8f35bbc75452ae66e6cdc731cb60b35405257db946d8e82e20b80d1fe0cc74f1b77e518d81fcdc38163ff22ce5a2d820b267063946b8cdce4f47cea1f02effe5c621a45ce8f86e3dde8305c0347d1e916d8b8dceeb14419902ed7a191b2e2f065ab398d3147b9e6a8ec0ebf97d1708ce5942b342ff5bc1b2306387657831db2d05ea01c285db4467d4b46f1c365a72e747c3e3d4f228fe34904b7d40fbaed2797c43cceac77382e8a3ddbde07f7ed46396faa7)
(br 176
(pk 7 27 0x8e5c02b70a15dbf3631ea10add149468fca05f0647e664f23e36efbbd427a641739c0c313278c9c8fa0f361c28d0bbf72cc201614f5cf9a99fb6e80c6f270c5c68a0bc8b30ad8cd736c4b6833dda6dc775)
(br 180
(br 179
(pk 6 24 0x402f44b7b67a1c963787f828b9c98d94f665bf565a6641358100d9c3b66c028fc6607cd2f7861416ef05c9d8e5b)
(pk 9 29 0x245f513f2cf2e0d010eda250f9ec0cb8b1cf27f22c36c6ef0de8fa3da82e1bd8a8ceaef82e010fa850667f20ce5f109a41bd874fc1bdd4138e8d8e56f031a7fda831f648d8ef792ef1ad096fa876ddab82e6b8e91d0de6935ea7ae2210580dde66f382e73e3bded12e7a5b8eaaec916e0b9078d1f31d4696087518f7688419c1735f97797f4e8257c93551bb7aaee6dda7557162ff739a4eaff6e94695da74d5b249cd2f5efe46bcd1f2d82f35463b9fc86b05d93f2f51e8cc9cd77e6c44797fc703a87a9d6ae7b56464b819ac17755df1d7b77c9da741288405ce6467f7db5671d98cf903f4c5e0d7f08b59cc7f3ba475abfdc5491e16c301730037a6b1dfc9a9b7788fb8de6f603618d9319f3043e2fa09a74e876f8efcb4e9a91d8f73bbddfca7f85c43f50a29375c686a8edf2f7d4be2102fdf02efcc9518b7374424396ab466dda746d6349edf96ca3749ad42ef9624e02916b23db28c7ba4f0d819d79bfc91a5a3d1f6380615de7b02efd48757a310537fb5a74a3f062ff9eda34c8f340552d63d6d211eb75c6b1c7aa4975705ceac74ff25f91))
(pk 8 27 0x6a61e308a176eb2b523fbf77bd92251a28db34877b06f0c059af59e35e7ab87ad2b54ca6505cd9b659a1bf63d021f80f097f61b7e0ebdb28d79a47a977e9d0177ce1b980a3cddd77b779954bbfe0c28e70c1c74830a48c7c5bc8bde5b463667e28e45b1c656a35363555d8f9a350a65e6350d77f5009ac7d3135162a35f2e77790ea104a2dc1a47f7e466539a012100bbd7dcc2a459386e3d8e7bea358e9d6465c91391b2fa3e56e4382506b4e9cb35a84835b))))
(pk 7 23 0xcb5b49de58170d7f3b70f8354628d850603e07d6b8c96a3471151e5b06b25ed8ea3df9c68a8f63ba99730b5ac097d1f1acd81fc1d8fe8e5272a347b9a0b1ceb9496c347cd636d477835a316e917b6bfb8c0496a32d292f8853552f61e71ec74d2ff))))))))))))))
(br 185
(br 73
(br 162
(br 135
(pk 9 32 0x2281f3a729cd5dc0f915921f0ce60ddf2d81b5c1fc983660eec34f3d6e01f033073e525fc361fc303381d69d5d9834c5edfb2abb66fcd29c8a4ed7079f25d833906d27ce33a1659f3a7467d915cdeca82e39dfc7e578d94bd8ab7e32e34105c4d7c822a0f854d87ef60b80d31793b7e27aed819cb21a58fd8839f3d95069544cabfd39c251e0fd819eec5fcd315aa09a779b0cd32a260bc5588ed207c554b16b32ded16b9a4576e94f9aa282501f51a5eda645e0d51aa2cd5964ff5f333e4b6b5db2465ee7757ee1acb9a4837ebe5ced304ad752d9faeaf97b8345b8b1ff03e0f1067b078a9ec240c3f27531d228da7ecd39936b9ce845f2a73ea4e526991e7caa45e0d156e72d9549a0dc908e831213f70353f1bf69d20be18aa4775209affce7ce2a3612dbf3b106c3177c496bab21d5e2623e9bdb4ebdc26540373ea0952da7fb9bd94b169f6fd6cff290fe9fbe5ee5a0d57a7db7f45a269c6b666e0daa065a374f8ec9e41ca08aec237b0ef5c9f02f97390761f1f86ca914031fe2c0774a096cc62a8bb16f605f8631715fef6170d8a9d2b53e1)
(pk 9 28 0x7c6e198a2b5e1f87616248aad228ae38d449c83726c70b86fa6134e610dd875790e0761b1ddf2ad32759b9cd865146d8fc635c115f8612524fec1bd7f3651c65255a8522cc1b0dcdfbd42480deda46e9791783576ef0241ac7194708ddf2e0db4835de9fb0dec2301b9c7436733597e720aa836ab7cf49f2efead663de18ad782ee60fa8254b4caddbd15cc069117ea35effca12dd5ec31ab5886bfed23b06f66590b9871662e5e65613fe2b0d8b489d585c06a2cd5a5e59559fea10d7ff460bb16b33ff0d46a8b4774cc5a795e0d6b1878ea1e731dcf24ca57ee3f407f1b0ca7a93d1748d8b2709615b12e6b5f3e31c4a08d8d38605d7aeca38b77dae6162c8e912ac83f6238de5c4c130b9503fa64105c6cb5944dedacfd35cf8b7a8b4558952b32ded))
(br 156
(pk 9 36 0x1381bc7c9eb5d9adb10d66705c38367a3a6b21b62bb6a33395c3a84c2cce658b3ae4661d4b4d663acab62f969b083f1f39933338d5a6c237be566ef91ff8d7ab8c06c30d9b98ffa23fb3abd30d11aa8b48b356f94bd3f0d9a9a637c791806b221e155cd38e9871bbd11dff6351388f457fd2f59fb06c951ba3a6961be522a3921dd6637bd9a9ed09439e1afff302ea2d62189f70eb12cd7cbbd9e9105c126c9f1d86e37facdbad32a80d1f7b3de700fce08d363baf58dc9e7c590df1884a4eb91bf5427526377b09615b0b66c37145b120b914b7feb36991f7a5f023e4a47d7cf9c0fe698b34b9f0c0fb0d9ec5b9dbab30ee2fb11463fa017822bfa5e3b367a631087e0fb0ca65f05da897c522a49ede84276636e8251905c3f7793f10d81ddb82e4e1fdd80b9b13a2bf4f4b2b64c399b05dbf2fa386d3bbed71331a3e4361b3ca8f4254821adbadf2df9a8d28e4948b8a4e5513411bcf99a2df3457ea3bd448ffd851d3190c1767a84f7ce7be6509330d64d321fa84fb85)
(br 172
(pk 9 33 0x272b6c5235793c6566078dc7f3ad113d5d84f6f40fe6e0613e8cf83e7ad236c5925aa4382da49e8f88566c2f6b7893f27e1a6c75632a1543ff12797d8442078aabc6c286c561707f356c5846f5981e033d738b85417686a11a4605d7f5ba5c44237b0b62f67adac9194fb586e0ff5e4cce75e324fda43291d5c6c1fe5c325dfacaf15bd39f527c76e61436a9a4760cc646e2a0a4f1701c1485671415e2438d9ab69d4340f4cd66e62b1c7369d92bef3a80f8c71f55b1ba6c1b8a37b74b512b1ca9d6c62aad85a542ef63ada8acc89e0627b98a9b98e63c5716e8350ae4977cb6f99189e364103da639b4ad1067680fbc1b8383745e286f98ca0d9a1b108cf5999c1782e0d157b6d0a4cf8c48d620c5f7ac5887c836aef9cf331eecc709c39d72a8436bb04a8287049bc12641701c8fc8cb4a8174e1bf086f4c07095b39abdd49b8c8ac79f1b8abbb8a7c0bd9a5a6365eb209b96cbebb6105c8a9c6bd41beb2a141b0582e32c76bb13981acc6b7aef7bff)
(br 176
(pk 9 30 0x228344cbe6aeb0debc17362659a725b6164a468fb9c6d8edaef359bfdd361279a0dd22dea1710eed74cf1d8701e082e030cfb02ffa9199eeb0a0576599f08148489472172a66767ad855bb38ecce764ddfa722a0bed31fbc320a2b5224ea64cfd69cf161b75ff0ade8278c29750195a28564d2377923bb47d8413197575f6e2b7b1bbd15246edc072a44a16bb0cbb7f603228ad2585de617a15e61ee1e323eca477ad8546aaf8e873dbad98375e1beb15bf4afbb06564dc2b12521f82c138e63a98fd33d407e62c8ac1f61f647c646d851d1b8b3149e212b9e067108a8b161053d475ba52558ee372ec0eaf017ccdbf1361cc78574747761719ea2e45cd86c286555c8fa98e5f6b8db0867f4dc55cc88436ea8f82f16b87f749ab298944f1daedba91636e20a37958a029b45dd4c39b818160fb2f36a13c8b9377ca8ee5f1b02f35943292ff099563f084be5923e4f8917459184f099e243733f1c3e31f27bcc38186fec377a1724657c66adebb1625ae962c030acf05bedc69bd9931c732f78a6324275084c858658e9e6385cf65a2162dde26bb63b893c172a15b3c4edf7)
(br 190
(pk 6 29 0x3737d632522dffd849c0bedde7b5547dce0dffe381c4da6e34748767a7db16487f3d756af756d)
(br 163
(pk 4 7 0xcb8ee65b77b4caa7bf5)
(br 151
(pk 7 32 0x82059548c1712b33df3ad759ec0d1d197eaecf73673d7b16559065b8e0b82551ad1b3cb271df8aaedfa6b475ae52abbacab62d22af6a4380319474b26afd151bfbcbc73ad296fc837e8dc55d6c5f56265dadb4ccbd53ec20bbbdfbbd)
(br 153
(pk 5 22 0x15f22cd5ed04174f9387e3713b97a036c5228e955a6c241835cdd645e7)
(br 174
(br 175
(pk 5 18 0x3524a15ccac6c31902d09ed4987846e61d302c8ceac2fee553593bbc83)
(pk 9 34 0x18e19214576433971d1719b23af22e140a0663e19157ce38769d6a2dc058a0bb0f76c36b64187b9961b0ef96fcb4c7368ba0b74170fd0ae036a24c301515a8919e3270371464b6b361dd5a98d8efd16e0757bbc9c4cdc36e34b652ef0d9bd8fcc05c3315d945da75bf1301916bc8a15b16ed8b71b73f78f8e3d6f745e01ff7697586fcce29d61a0cc75a45278406775897babdcf9c8f81faf32f5639c9d58ee37eb99561623eafccf14af0596a3ee65bb4e98bc27bf382e82372d907423ddbfa15db097c428a9173765ce4182e0d1b30f6e5bf64449fb48b737c367777d5ed3aec8be1a1337b5c6bcc245dfbb8a97b618b7abbca13dd8e0b6aaf13f904a3e99abded8784f96b15e0e0d7565f73752bfd9ac6b84286d06fd2775953acf8c70d2d5d59be3b837f6f2acdf61e38d40def33b4eb6248c6676a85755868d78c6928d55fc855ecbf398926d875d8d4c98c6f7bdd157db81f0b864b7f720cf9c2ef27439d6eaaa0161beb2318fda282e48ecd95ce0ceddb02f42159b6f01791fe9424dd65985733b8c6f05f4e8872afdbcca1745fee5520c8b849d3ef9d3))
(pk 7 30 0xc748fac147be39537684482417e207d9e4215c3b1663d998f44eb77b7e592a8a98d865ebb39d43d5946bc4ceb822de55a3e7ca1c83001890f82806650ae5931ca94aec4d852f62d66af5ad53e22f10e98162ba86b860fd8cf7a232439efed0417293dcdca2d655d065573a7c9de812c3333f5134f82eb31b80d6a8906e37b61453d5b))))))))))
(br 87
(br 162
(br 182
(pk 5 16 0x69d1a51a8bdd50ae53a2b39d693e48fb7e8c91b51aaac05fdd87d5891e99534d552eda59)
(br 174
(pk 7 28 0x2bcb53e3dad5302e467124b78d98c6cafe2faad870bbe5619399449cea145e3d80d141a6ba64e45fd496698b7613482e63f730c50f6f2fe458b22abd0ae2a4e4b7bc748e97d48cb8e70a0eb08dd2e9a07c0aeb14e41697650de15c0f7b63b99392cbb359f22cfc4b4d09b1ca82e8e32b482e07d1a57a6205caf5627e8e6dbabef)
(pk 9 37 0xc78a0b22fe60d4bdfa5f4a50aed339aab0ef66385df245bb719ee7c4bfb74a0b0e0b81a44030382e9f7b3624686bcaf4770ca15a45578dc8cf645ee977fbf38b4a82ab769ce965975655b16316032acdc1651c305c37f642f118a849456914acafe30ab8a148a559543e2d488dbc22dc60b152ab17de0dcde72da0a0f82587f32e124d8358e5a9c3f42331b7fedc67be39eeeddf94927b72db10dc0cd48b04966d5a452b13392683e2a1f93a9c20b75bd402c9f9897d0bd111515aefa556150bb345f05d444cc6ca531ba0aed220b3b0ef9c0b5a7572748edde72e72d08c9e1f0ad382224a292c1f6119124dc6de4e2b0440c4b1b13e293a7f8e1564d0f8ec6d764e0b0193c6deb1ac7e675f67503e8eb6abd3e03f90f9e714dc2b4e2775d19cda4fde1bddf2245233bab393ab9b0b8c4db55e450a1601845ece2f279f8162339bd822364f05a45458b65d5e59747)))
(br 156
(pk 9 31 0x6a7ee6c39b64b77a846f0193babd8c666782eb4136328fbfd235db8b0eb30fed36a1b0edab629fa84a659f3396e8d63e08884be142a964b8a97c1fc21b019bbbc48d3f36f49c20f36bd437acdd4e4be2de9f9eb9fb47055151c9e823061f8caedb12fa3aef07d85867a4e1725f3c35092a80fd9e985195099ea51f3dbd02a723e176e80d058725f386c755983e8ee761b53d508ddbf1911fdb092f8c24b7416ab955d41762da69787ef97ea3acf619525a09ed10aa8b9d84c2271c05e3ee21bac817f6a2ea3561e39ed8ef9e70978e0b421bcf5a60bb162c522ef51316878445e59cf39c8627dcbb122fadd4d4be8b9d47f25a3bf45f4e592464f2faff2c86aa3e8e8181498c3a39646c8ec649d548aa47a8f9397c6fda8a840a6ec79f)
(br 159
(br 163
(pk 6 23 0x4567ba52f1ed0ecc4cebc4e64210c74e6a4d2a131b682e4ff28ab320884b98d817f6ea862cf5610c75de7b4754b4645abafe69c71674c8b84d37a57818dbc3)
(pk 9 31 0x186af3e587668a19cf64bf4cda1084b4622903718a1cfe648dcb36bd33d649faac0a7a857639680d8b2fb6272c77d31b9b77e8e86c48f406d4c3f5814999e12268a5aa6db62370681ce38e8ef50db8f8db1d863c1c505475c5e69e2d47566f0ddf13290bba2f5190d9baac5f98e5b82c0d56fdaf30c71ff631a2f1a85c45ebcf7c6f4f67a9f8d3c5d43798b62e7192f8ee0ceeb13177d3099255e6322b53a9774c4ea166fc4d1ff6450bd080bd080c1aaf712130e3786a671dd44ff9a669a902de82e69e3a299434f9126adb52f67bab77e10598a32c38a407edce37b273c397ef9b89ede83f058f709338f5309671cf6cfeaccfd319724f59e26c2275a65945e61649eb4e4669db3f98e17d662bda470ae1ed8ebbcf590fce41f25f8594ebc5fe0307f91fe864f355b09841a0b7fb4ebce3d7ac8b8eb8a450a7aa9fc175e364a63732f51922e378f91f5204587e0ceab2ce380f1178f99e6d40dcdb1f25fa241bd9ac19a924424f7783eaf1ecd4bb97dc55e1971bb17c76ade91bdc5c37c5987ab156586e6ccb8f1424377a057b265985ed11fcf64bab7f9ab4d8701bda2eef89b74f42e863d7b1b80c177ea3ae6c2c77cd1))
(br 161
(pk 8 30 0x18ed40d0d79c7c3f90474aaeaee216e80df20b817bd89779c6aa06b66b456bc3f84a7c1e8e351a8fef52f6e8abbcd51d14e4160bb0cc7a162d2f6486e0bcf53eaf1359ed00dc41773068059660fab5d2f6d47d8776750fe05e52f92bf98dd1f05c55b587d58167a2a0be78547e4e2856a583fe9bf4e6b37ebbd14066306b3c176d35638ab0da68f9586e47ca87e8a4e524b62caa7ae315e1)
(br 198
(pk 0 0 0x0)
(br 175
(pk 4 10 0x36ea3f9583ff3a45b147cd46e0ae3)
(br 120
(pk 6 23 0x36cd7ff28edb455fac2d750aae6bfb2ab48ac48d6452f4b938279c7375122a97a851f57f5a7ed3756b3)
(br 141
(pk 4 8 0x22fb0a0b938cb9c86c24b)
(br 172
(br 182
(pk 5 14 0x23ec71b7798f15c4542a1731b698f5ef6eae735)
(pk 9 30 0xc3994498aea9602d2d1f6dd1994d81654c731eec2e77b6e73ab80cc71b7de65f239e56d19557b1bc369596367eff4b9262b282de0dba5a728ba469fa5dbacad4dd5a8bb0e1fdde72450b22f3258d2dbea3882cad3c3bdb419885ce0f040ce6edc6f01f3f229dbbcbe726e1167ed4e581e0d78364bbc29d73471c7059be72546515da8b80c6414e74b0b9cee7df0ac542bb7d841f945ddf1bdbf06614e58ac54be1dfb66b2b0ec71b9b1231c64ac4c3f884b5fe3769b0a74f8e9bb038ee7201a7e6c1fc3e2285ab8d20f15ea11fcc83fc5c1fc1569770ae2d03c98823fc8c5a4f1da5c16bb0fe3291a3a960d93e7c2e09a5c7c01e48992d94569c0593c3e06c51a839dbaa9162239613ddb36ffc6a2327e61bc21b3e7993b0e2b50a3e421dbb5069566342b82ec96ed87f177565b69cf7777d172fc52750b0e246a125ab255ee950b75feb52225b932f33992d562efa2e63488355ea161d3f140d45509c8971d36a89f8b0aed3168928a6f84626c3dfdbae6033ab0b39988e207692adfeec8ece2961134d3f527c07ffdc45dc112fb6c9fd30b49f52470ae05da0bb0e134e6f229234b7f81d42af699b61fcaff9732a969c95eb))
(pk 8 38 0x3f63eea0b93f8acf75aaec2864e8e8ee50e670680c559b6c7752a98ca98fb4b351b5e694b86f27e4fdbb75733dd4ee751bcce45753793f212b17dfd05ceb5af91b9bf21bac29ae1fbd99fc54b82c069105da034b58f9eda6324955f2545a0d15b1f08910c5bb522e747d3eaf04f594acfbc06bd946d78ee0705ce599d8777a46b3433339da453ec9739ed68fe36ffdfeca364f05a3a376120c506fb20605e7648916e1c1747d5ebb3fca964cb22fd55ceb2e61f5c6f077d5ccab55d2297410446e212f93c3f73b083e0b8d8af1c0be7b687f4f94accfd436a1575afe0b7568dedde4e4c61ca6fd474d2da965539d780d2eea45eab9cd3865ab46ef73cbceba67b75abfab))))))))))
(br 94
(br 119
(br 161
(pk 5 13 0x4eaac39b6da8e6a5b16d68aa2a8e8352c5b9e65f702ab406c995dc9d15fa4b124d)
(br 159
(pk 7 22 0x3d42bbbe45ed36790e18a4638defb3de1cb3631503914d3f66e65a10d80f2ee13f66348d312681654094f79523319e926294297fe5659def4476a977da2cd0d2350b0ef6632581fcf5a7b3981cdb0e094f79e8a15432692c48073737fc54256e630dffcffeb2856aff5e0626d092ac16bb299fb7771433d516d88b2b339713d177ca08afe0ce69474ac509aad3b)
(pk 9 32 0x1a4c950a7c1f7f9ab2a5c76eac1a5a14915fc82af156789f33996cd8aa2aa0f76c477fb50151fab3241296d22e2cf7f8aa3a52b5de4b1aabc37ac1fcb7c66d8cd259aa6a7c6476af1b61d9505d596ec4ffb31a96c5b0fef62a56ea148caab4f93b7e9b6d8a3a5297d33acb686759fe4d34abc254aeeabb8b41ecf258d23f9d7876c52eb37b0882d0716ab525db69aa6c6f50828769fb3ce46f218db5b4aee09473f29aa4f0594960ee6c0eeff1bf4fff65fca8d5d61a36c06fd157183515ef0e241fc6bb9b11daa6bbde83182cce5571b3592355b390de5271225a1bdaec541a26fd20c871bddec3a7d5eeada6b33d3707f193be553b7263612cce826d99236551d86999c1a0e27e960faff768e59b1b3c5959ad93feadfa090a8e599c481cdc478e9ccca47371fc075d94ac187c6f12ecd0c8209e63731b3dd5949a7bc36ab56995827ed28e55bbc0f0eca73c2ef94f956ea34aac95080e568a2d2a2404a8e1baac5bb11dd1d4520c8750b3ca4ab572456c5a8606cbbab11eeda6fd3d59ed)))
(br 117
(br 159
(pk 8 36 0x15613590d95508d40ea3486ef22f7ebe4ff2adf9c82cb5576cce363395ae8571589b7489ab474a4777cbf5deabb33917aec9eedfab1aac877c925886b4eb1b5dc8e3e03997fcff8f88b1a999c550ebc5905e317687f6086d44d1d77acdd5afeab48be436d0e462188b42b917b58dbe710c59ebcf0866d577fa85de378900c24b25f4542b917a3a2dd76116cf57b33899dbfb06556d729438ab2c4372abfa84d25657d1)
(pk 9 29 0x5b27038cacc37ce1fc1f01aed3544354d6b14cdb349cbab5d8621fb3caa4b058ad7bd947f46a827cfb26b5cff5b76e4125b9c1b14828e722a52ef27517e8904a189a6fc22f3257e675b55ce83141a6d9152c837672ca03487db7fe3b269ad1d5dc7cbe6f1b68f85914295f921376e439a81d6d523ed66c00be2a4c7f19c45af1b0deddb27f20674756c0f80f8396a92d2305656922f23fdb82c5beace40a6f413b83627f28a425d89a7470da296c26b5cf77c25f3cde480ff27252ef16d386f292c48331f756bb2bd627e132cc7db16edaad4243a088bdb622f5b23f99d2c1feae25a73513890681a27f2191310917a0a5d67145b072be88de8ecf1bb6db1589cb0391ce599d92239b1067748b5d89834c955c9c05715893fa35a744255f3c771516e8a96258db2542ab8ee07678ad981aebaf2d9a9db9bd0c36c9e71679e6a5bfd054655e551bdce8e07ef3f7ab2b))
(br 114
(pk 8 27 0x3d891b5a419a9ef4c928f9edea2e2d2673b5deec197b37430d9fa86c2d33d45c966b1348b9d77b445374f1fe6ed75509f5905767a6d8a8e0902fb1fc5ac2eb5b16c8f47698d635a67ac236e291474d2eb22ff9feadcebe73fe3e03a7a08c9b60fe2d6da388eab5e0fdd64393da33bbd9ed361d1f3d21b689aec1febe5c1256d1c86cd1b84a8a7024c95e3fb89efed920cd198d7681fbb133d75938d955de8f835ce562d127fe7c9f4d)
(br 112
(pk 9 38 0xbf89d436d89bf4a9ff199061a95c20d25b3c6a3f83226636795df9a522caeb0a4ae9859f7092b04cb812333d71f279569b25941af612ef473dde84c2a27eeeb01fdb883fe3a57dc355175235ca0baf91f154fdd97c8adb13d01fc1a8fd6fd6a91258076a3b64383535542c922f9e63159ea47dc2b3710dffec3b6ff275e35edc6a157ee6e919ac55bbbd8ab470695f11247dba44a4d223f59eed413fd2e476eeda821fddbbd9eb2dd8f7af5da3a26edcd6c93d6d0fe827bb69ba5d9e142a45c0fe65ed94db64b4c10ccf6cfac5d9319b9173dc7d9e0b132f95325ad7f3d1a6f5d90a47c8bd787c37912fe3bcc43d374c414d6e24205bbf73df6e25a3a0d995e19f6f0619bb35a5c8fc67b8dcbe8fd10d65c14f51f35bad22e357b3dee7615e0f8b9b672c832fbb7297c84aec0e0b9a93d051f15f39feb60975a739e7c7f8db6a4b699a566192fa39505c4e9ef7e7b8b9c4ecf686e72fee7bb5176e059f27d6c9f7a16efe4cf70433c64f274d)
(pk 9 37 0x3689d37f717720da636c3be519a843fb7747caabf84c87ff26a5c8e6d2b0c62dcf33c2feea24b28b2b35248d3f711f0b95935928cc983f013b931f2d0bf7cd4d837f75f1365c7bff8aefe02fee14f6c20aa23f8b54457b4a82dda1887f6bbe42aeb4d691dad736f3cab4b934f9c2a26d05418dba11af43fe393651471495fb249a8903f8ee4cdf051b094f2336d3569aec6c6e26efa3e4f23e26da6ac28cc27ddae7bf786b3747e887f07e2e05d849205cadb544aa8cd9e47ffc242ca21fc14f72b466e2cd45d2e4d7a6fc2b7fb7729afef923a8dd81e8b9ff9a8cc6f28096ef9cef8df5812178c59bdbfc8cd4b8fdc96136a091fdde1bbd2cf286fb40e099b9b16636fbfb699bb083eca694b954be3b3d1b7795857d677c2c4fcab09eb6828483eeb473379cc3f132038ade6c0ebb132785da65f04ad3affc1319a8949e86dec2b0ecae771a704d52156c5b2d169bb9d4609fee70c5f2dfbab4bb2834866b611b512d9f35cf4568eb08b25a868cc2b0fa5ca28e9f18ffd95c6e719af)))))
(br 106
(pk 0 0 0x0)
(br 80
(br 112
(br 156
(pk 8 25 0xecc97f91f1c6d1c963ea8a3ac5f5599ad85a625b9c7dc67b9b9873c63baa38faa2d36111cd652376113048fbd0dd6cff2604f5b9d08375269412d8fa472ed1fff4bfb2711c3f93bf4d63ea8bda84b73e166d7a49dae53130fa26a58e23ddbd8e98ff11b7894eca7ec2911d898da5e6b6498d575db4d1df73dc9744c39e546a1b1b7ec93ce73d09cef44d0450a4ad845eebe7978b784e90926d762ddd7c4bb914fc9d1cf7127f9fbce12c2a113239f47b0facf99577349d85)
(br 162
(pk 8 32 0x1f1b875929715a7d5e0d4daa657cb6e722e6dd5ecc3760d7317d39c6a229e4bbfc48977bff0942ba2e1f167c69dbffc9c25d192c2adef46e2f4bc1e3466e2dd6355772fa690ad17aecff0a4e446cc2ffd9d331d70ab352d81e12e64f2bb697b17a3532464bb9f46c21253a2c1bcb9d8d6ff59b6e0dd7d077a3a2cb66b158d258bf4fc9eff5984b16972ae44e92ac6a55b249c91c2a46dcb9920ad20342d98767b0a0d2727b16a6b20dbd481e16cb5bc75634b1a8bdbe8a43a29692d95618303dd249b3157fe737f87ca7940f81e717f4bfc558532bfe44ff4e717a7bdaeca63abd87cbe4b61578a8553c1407e901f5bd764f1147)
(br 172
(pk 8 32 0x1d03a2e1fc5f81eab6a0cdec2abe4e24a6c226bb063f15f1b03d56051506b0ffe9f8558d89150fe4bea53377bbeb0abe21fd7d05556ede2fc09e292058b93bc194d844d77b10d9a92c24bebdabcf5de4233386cbcc75d8dc549e881249692adecb6ef51e6222246dc33fe6b7b067cd76e37787f510f86496f935dcd9b725ed60cdc5174f9ab09fe54f4b65f5de0b1f02442e369e701d125f5158d17e53045cdce2cf17a79c47583ce63f89b1c490e9a32a45ee35db4822e92796cec6ef113affc76af10cb994b212f6dfba8a97d333aac0b3e0777aec129eed91304f6412b67a697194d3f4bc883fd99c5de1fd1f23edbb9dccbb3b2cd3c5da589bd81c6e4222f972b)
(pk 8 33 0x158fee65ea068503edb3186f439ee8bccce0d8eaae9f156dbd1917bf5d63ba3aec8346e3ef61b7424c83698a18fb28dda7425fa829f20c6dd65b9398e63733588b7bb00ee67f77345c1a2dc317b20ccce0d7b4381d3626bb17ed37593953dd76f7cffea2d44b27be788f82aeca5c7664f474a63719414f947ab0b9dde4eeb7a1d9ebff76f5b1449fb57a6b7e8a96f6976f920cb2df898ddde32d3357562cb64b152797999c37a2d33534bf52f06b9b9c9c547f3ddb4d1e987f2b1d7fd1d0ff2e3b))))
(br 109
(br 102
(pk 7 23 0x1129db0c684875d8db0906af4fa087f64b68daab3dcb77a554bc07b1d1c7ada41be48fce14bab1c8edfb0a6b695636b62ad57390c5dbb5dce6b4fd048e2ac576906fd2a93584483f9ef66561b7dd68b56cda24ea5b553d158d2ab1473b)
(pk 9 30 0x14f46425cef76d0283b08daed0bcdf1d859e6aac5b2df8223b05bcd0ba3738da0badc1d71dd8c80bc129a32fc0fd707dcd7bff9b485cd49d4e7b3578dca6da5608dd4428e15c7f288bca6ff3fd665dd8b2acaa2332b71bb2ab87f750914e8bdcf7ff527b8ac3fa894cabb06271ae5f9f5fedf40f988564210b16b37fa88bf5a132d058f9b4f5849cab7f8ad1dc8422921d6b5d5744affc71ae477fa5e1476f710a6b3c71a53227fefa889954d8b2acb22155c9acf631565b7f8eca6a2d8463f70a69f564899e8ac236d516af0fb2e1f4d9efcc3d55f642dff8fc7679bfdeedf4e5459c6c46cca1699e8ac76e7414fa3ac253570af3c339ceff0af9a39851d67aae7a1bcb8774424b6ecb6268d9e8b9ac3fa7cf5b79c3effa0c0fa5ddfe690ce1fc6c2ae8ecc3ea384a8abd69ee5ada4e97578ac8e3bc70b768c2fe7e3e954ff693ff7d223dbcdb16e5e7b9db0846974d156e6b33d73aeddba5e3b63a8a5c8e1fc5b5e362b210f4b7dcb62b514b91e3e1f042e4325adc8af691c2388c0f2af7d3ff5d2f71a0e98c472d3b2a08cb612dfa08db6b162b5d8e7bed72ac9d447dc3))
(br 117
(pk 8 29 0x1f668922b1f55eddc190fb5ed2554b87c83665b04544a49f29957c08c5612ffcaebd70b44b03e651c83fe0c56d1995f1727ca3640fd40fb1f7e15857d63f1b60f8b7d6af19046ec3a9351c311916c9dfe72d6faddb35f5970656159f523134b62412ffd77187e35d79c6dd9b23ed51d16ecce9fbe5de5975ca3526a2dfa254bd92e70939cad9eaf5dfb91f23e6c555b0fc554eedc552672af2c91d8b0a7523a44aa8944d05764d07d9e5b62c3311074ecabb9f28e9111cac0fd78bf04423298ed761f85b4d2384850fea2a17b964a4844172e35ee3dcdfb3135d94ca4230fa788896b9d051284bfcd8bf249be3b2c822a129847860da495)
(br 121
(pk 8 30 0xd22595877fad48f5738b67d0413d5ae4921da6cf4b88bd6fad8b48cd80d24a5ec5f16a7c80ed78c73f1fd35db6ef34cb7dce2f73fc4a90e35387cd59abb69d0c58ce0894c761193f7e5d9300fa37796cab74b3d22c594a5dafb471bef66157ee26890dad8edbf6d77a5f0c5a69e195125ce5b13651f9ef5e0913ddbdc1b4777b3d1d2dbf59a4f73aedb7298ab0dae2169b087e56277b848ad1)
(br 92
(pk 0 0 0x0)
(br 123
(pk 6 21 0x27c36d6bb0ebb42f039db8bfc491aa2496ca4437be87660cbe2fdc9becf47ca62108ddea252264f)
(pk 9 35 0x12f665a4d03c8e695d98dfe02be3507e585ee32da7f8913efa6b279b77c4d1f425ee1aa72da143e9ac3f84badb5cf2e0c4c7763b45c3e1db87c9a6f0e0ecde5298460328fd4da7e4d12f77eb087f35a8bbc1c1b4731bfd45de0fc5c3766754eaf04a393a5ec969b4b096d8b0feef59bdcd6633a9f20eefff5128d7ad36b0ca77659f386b041f578daec9a7611c6d5ef72d9558b59f56b917ff3a8526814edc8157c1548fd5fe6cbec26b5d8beea178cf7c3f12cc18ffabc4f82911f4c60e94d94116f9441ffadf26fa09a862df9170abb61db465de3eb3e7c0745c984c60865236d15867dc7d03e4d1239989c7466f8834bb16b3679358ce3728e3aeb26c335e37d09ff714bd5eb4c59d8c6bb6d0386e09d75e6af77eb3e4412ca1d06d1c7d2dcf904c787d4eacab30fe9f4897c7d2773bddb55e144c9fd27bbfd2ed72d758ae3e0fa6cc659a7934b48fff822e9107fcab6bbf412d41ac38d96d31bdc0fb903b16910653aec768ba081c5ddde98b16c3e93a4e422afea5f13d8b26bfc8e1d2989a7c233710841e2c3b97bb35312686a89b6a9)))))))
(br 214
(br 162
(pk 7 21 0x3a80bc3654f270dc881d648dfa79b0c193c2c9dd6281731197a93b930d3f30ecd7c8a7f88f958e1f898acd21293ccc36b71ad3c0cf8bd310ff8d197fc9e1113d171ca72f83ee608860f8d34a988a8e492f955d5acd86eaff34b9950e714981a9c569f524ff6a4465d728acedc4939875b0c1c4a2f87429e563329b4c4540fc52387e0b3961fb)
(br 172
(pk 7 19 0x599663f87c36df89328229e05f171a7c8a540be9124e75e9f818542be69c5f39c2158dc7ce6dab615bd7fefc9ee22145d8455ed9a5f3947d5e7ab34f89938509be4ca7ca8b21e6731fcaa47c069136cab3e3789ee6f9c723ee7fe2a86de0ef121822717bb31d27a467e74b89503fd7bdeb)
(pk 9 43 0x1b126b39293ff8b0e501a856353f3b28bca599db161391b57b8a464e037b21c1a4180aeecffa89b72b7d1bbc961fc9ec351620f24b2cf146e4b8bc8336c6677bf7614fcdb20c9f94f7590580cf76b3de8b28e7badde4ef4d586b4fded1f6c4064e419abaded5d2f1edd415a75fbee98965d2c30fe35297a21279060b157593b0f56456677b47c838ea7c47fad1d4bdd97566ad4593cb2cf5b3de44caea7ae2f6c4641215228f8d8f7ac420361553e4d768634b7b959ec1ac914a5896e66c6f48c0dabb6b8cd6ef4530e8acce3793b8c6eef1510995cb982bed489350ad66e93536ee2c28baae0d77828ac7c1fde887ff08be51bead881f03648ac1147d8403372f9be1f9c9487267980aebc4a476e4c3f3932f13b7d3b3f30a1c06cff601a28d961d85d5effce28acf1ba2e0756f7337c3f74987364a9141d3565f29ba4a53ce28a43ee2cbfc3fbd865ff3f22f10fce42b71ca73194f059efd4377b7515779acaa0b19da01ba89f8464162ae7d75e9f43)))
(br 82
(pk 8 33 0x126bf6cbefdddf61d8e2b739ab9ba9f5d664544c42a5312fb891535bf2787e75a3b0ce41609b1454a75a6abbe5abbe912fb3d45cd1f368fbece6b413eeea31e188f3e736d05bda7f9c23992b3d98dc8b6bc783f68fb0ec76191d3eef05832a734314575510a2cfb1d2b3be1171ca2deacf77ad23280ae1dcb2d361452282dc6ec935f25a268eabb0cbe45cf49229089af45691691a7ab0fc113636e6dd1aa85575456dd0cc7e9)
(br 202
(pk 8 35 0x56d71aed187f2b359ce4339e848bc87f7e6c2c39347387c298db411f5a7c494e530b28e5503ea2f708d6818a2ef131b2735e67d01faf196d1f8a88e59197565321d695560c837eb087f3507595deb3697b268a88e566ad442bda6b21f112408cad3ea261afca9115019b80bf768cd6637591d843f9ef451d55c71b34d48b5ca63ec53dc14d64326a8f486399c22a8fb8b99ae15f564b4326b9cca8ef59ae26e22a8f93492eb0a07d0bef685943033ddd580dd6435a45739b64b68c3f59b8b1c06eb21cf9b68a91ee0ac9dd9b33ba1f53ab887e35b332f37397d84069f0913e87ea5ce6ada0b73710a8a8f8b7ac6d6c3e853a9b662bc3)
(br 70
(br 250
(pk 9 33 0x858ea2da367aaec22bae3471557526f97dd58996abc1ee6ca99fe56d3fd142c7fe51088ce43643e109b13a2f48568ab231c9a5b2fff829fe57889d8c4d4fd1c8a2d5215a73e8a58f3e14965b72877e20b5107fa942712186d69cd65467e02ffa3938dcdf6b98c5b3e0588ca42b36e889ab717a896d576ba7ca5d263162a2dc6c68188f9ff151c0f8920c47daa169b0e23bfd84b24b1bdaf5e092b3dfab0de7815e8eb471fc2b5209e339a718d146cdc2ef3e23e8f446d472a38ff9145448af1c678963f511d3e0aea0b31cabfd341346b488b81f6b8faff9f87a85fee5b512390b1e298dbeba43f71276689edf83e0b028386e2e4e45e90fc0be20cfbb4a88c4a2d6118b57cf70fea28bb37283714b6af9f0ac99fe1b472a727b86bee41b1cd2439973942564d3fca8568e238ae896f9945fe59164ac7d2d9ee43da2ca68af5b3)
(pk 9 29 0xebeedb842f5ce472d9572b7fa3a2d8a76cc9a472cb0d45f64593e949ab0c8ac32d45bb4a3d4ead48b29cca245408b233bd6273fe2183eeac9dfe6c9b4879e459f22966168e15c39f945f488e93f0cffc1d0597d577356b1aa2a2cb2c3e26123f1793f3ae5713907c6d86472c42176413fe2c511717818af31fbb09649c75a6bfd1c73f7c71bb0cf77a7b8fe16f5cf95e5bd4472a3dd73dfab3df685a06db44c39e75474eb8e1961c8ffeaba859ed700d34488e5603e16ff3eb48b221a3e3ab692cad7ac49a8e98746b5db71862b6711c9617569f7e898abad455750a2a3a2b3d26b5605acfb210d6ff9666dee9279a32cbb236e4673b26de12c22a36f5761a3a6ad4e9d95234856f4d6eb5115613244a3a5b27ba4a47da2c610b47c540fff934a7594b2b1a1fb5d4693d148652ecba78bc0b47c145ad2a10fd864e2ac26ac6dee2f2784ba4a73c3244ad69898adfeaf0306f2dff6674fbadde4ecf27a8b619ac3fb696595445614e3892c55db))
(pk 8 29 0xa67e6d4fa9319cabc9fab14f51bb8bd8eb0647ca756b4359fff9ec0ccb2201d16298a07e22734f3fd5459c8f1a2d27b8bcd58b11b273d20dc0615ccb27be3a28a93dfe42278986de26523ed16912c84f2911ea27e902ca9117274884a629edccb10849a43358a229f6fdd4162c40c5927ba40aeb4e10a6ac195eb4d5848167d3aa97178b113c89cc57707ec397ce4ca4cb4d580c4631def2b99d42ce51457fc2fb7e26b0691018621ffb45733affabdd62a722d7f859970e654f2767cffb7b0cbf))))))))))
(br 94
(br 213
(br 119
(br 180
(pk 8 30 0x3f403662916481d1c7fad8de2df1f6c0d16cee19ceca18aab29987feb3db4e0fef55e320682dc8a7fcc87477e93fe2e3055995ee25b1fcca9f1b2daecbf8e0c877562c565235185beba10256d8731d8b14ffcb3293e6bb7131dd46a11bb62ff21fb14696821b04a7c9ab4ead92d420a37190fe998da6d8eed609d65b4e208c4b6daf4daa112307c1bacb65dc6d0d45c6f04a999e87f519b5bb83fa1cf46f2da0fb120fe0fe8e37954add424e824b1afff789ceac9aae5948dc4967a337696e2e2795c5ba113a1d336798c7b3e074111cdc268945946db75499d66918efec16adee68b90c8edafd5d925fe7553898c9a92c37f5bbc3795d44a8e2a1ca8959e03732841c32260708b28cf41597d99688a98c07da121a839bf7)
(br 156
(pk 7 27 0xee300e03dfcd9ea664e25ec4e8311ca89887fa6dbbc4310c4a8d667791ffc6d92d66ff779ecb8831535320c4aa0b77d1d1d55890c475925a462a97eb4cca6322627407af7b779b683cceb5790cf7dc728e835f2fd36c96eb77acc245b8a2ae7c5fdc9e9aa8c51a77b8551)
(br 161
(pk 3 4 0x9fca5b7309)
(br 172
(pk 8 30 0x3f95bab59a5dfe91835c8156c12a319146552daec06ff57c892e6c2b6d8b62b04acd5789b8c0d3695d76d48b93a47bc7cc8c1aef4b03f92c233541933835c6260745d9a51f376ed52e2b2c90ef924a668b946e2379ff571d8a8d46352e4314d54a30d1964a844666c4a462a851a84c4a0da2fcc659291a59e80e5b3d090fe32554e2ecdb24aac63515d7f58069b07466374c4e5f22ee2a37b2bda0ed)
(pk 9 30 0x277b2d8cb33898a81cdb7787bfb15372ab25049d42970dbadee8aca24ca399fb3d9297d88edfddb49cc9d96c734d88dbdcecca888ec3fa5c3e32fb8d9563a04e559856b2b6864bbac3f8dc961a36d15eeaba5701a087f2734bbe44f76525835049cb6f60777b6b34d208a3bcc2570946f4150bbc77431d95545a5cb66d1bca66ed4691b8496cabc63d057ec1a87ee76ef4d51713259caecdc1304e3d6249aaccf4972e59c740d4e369f6d1656d4581fcac22fee866ad1d1d8d9a5d6977a7b124b272cd6d3edb942ad2ec93d4376f16f4889b349dd66a8eb3d3e75ad8db6b8ddea2d575dcf706f3d135dfba3ae65b714345d574fa0b62360d2aa84d48296ef71b6f56191320c9cd4aa6da2e5b038abbdedb9835237f3f4cbd6a31e8ac7a192b01cda080ed4bfc8d9448d4572e039520dd8e7bc7bbd95c50fba58e42b369c2a5dbd5189d425336dfacd1357a3a9148c541af651f301cca56b61a95906911bc962af32b718d3a3a4fa46e25fc4ad82b53a5b489541f058552b2b79f8994aedde91e79ce2917af38a461237fb89cb6f4362295abc346f97ebff0dea11efdd423fb249caa4b412d85)))))
(br 117
(br 155
(pk 9 29 0x17c9cef34c7cabbb24ecf21a577797c8b5ea2c9e0ac92bd6a44a82b431fc5193085ac8f91f4ae91ffabcaf5bee24a3e519a46d645590e8fc75ce2dda2d5b13f1dd232b328caae02b80c8367a7ea5f2ef66736d5ec9516592787f05358e5ad16f6aa8d6f921d5736dde4b28dfe2ada86c0cbe0b1bcd2720f9ff5e1be748ca62ae29fe55342aecfff69d1b61167751ac934b9cacff91bbc142b4b157b7474b2da6b2d970d899b28d8ce2a1303a7054cc8f8566f32e74909d58857df2661d3e4ffef8ce50de6bda65277244a6d4943aec8fefa00e1a5a4743e6c354d4f951a46da0a555b01a3782501a462b08c96998996c3f9940ebfc7c5dd175d87c1d39edc37a3e51a2e2ee4e76f760e89f2aac5f273bb876c81e4d67f76e3b360d36c2345d333e7be039887c932ae566703bb745d3f4ccda64154c0abe6ed8375bc5651917b9db55729b8d7964bb7d95170f93f726db7daf03e4fcd8546d5626dc7cb2439c96d5e1615a5704b32d253157c87737aac456350714d471f050fe1bc59536b1fe0ebb4380f924667fb4a571587f06b8daf0a6968bdce135b1e58ab9f898eed6f91bc1a3b4cded8bb9a76c547)
(br 135
(pk 5 18 0x1ce165976e5539cd938a38f8d56c28d37da09cf1d657ea5cd6355a28fab6d)
(br 169
(pk 5 15 0x2b2a8966ded42fd77d92da8e9ab8cd64d2f87f)
(pk 9 31 0x19e37351af6947ee13cd126cc1a7bd0864b59b952a914a12abab4af5e26cd6d155d8d9585f2b28456a3523ff558bb72a8620942ad651b6a5824bb72b1dcd4834ae159355ce455760d35b3416537b4332a8c7f0ac9626c596030ae25058931454d636da8e0beb5bdb28cd2a1da55906c92595f668a0b157eb3c57444b28d94263b9b4e0dbfc8eef08c9ccabce40eda19270f9fff25f29a2a665a6b0febb824d13f3b236da4ffef50bf458b25f2a367e6ddded8a5766729b25faf9439462fa9f93bbdfaf927f5612cca19ab0d86855cfd64c927aba480e6526d42852c6f77a8b279937d5180d923b964166ad2b83557edcac6b7624b58d75e0ac315994237acd46aaeeac9bf512abce4168b8daecbb50bab05950a7946c9dff1db89aecc8662857cfe72894777e89d05917a183b9b7dbfb045886ab593b229d8e90d34327836c684b25088b21df2c95189a05a49ad58fb825a7e4f2b77992ca447739558be46faeb65b66c4bbb08d1d35c1167f47a21aff8a8dbd965926b219548ecd415b1f07faec3f9bb6de583436d49621957b2388e8aaf3bbe4cf0da1aec96329cd2592b0efde0571f4706b3dec0eabbf6cc8fb5b696cb9761fcff97e7))))
(br 114
(pk 9 31 0x1461fc5d97c6d6a5735bdcfa08f452cf612f8cb5d14d449063dbb7e9ee3f85a3fa8ce74e7b9311cb6691920c1f2aaedde125190ea145eb154bf3e1592827ab0618bac9cdb2594577a3ea120cd5ae153e1fc4dfaff5dcb825edee1fa091d1728f6851f58d8ca18f5ee56094f5138cbb6a12d1face3d77488d5ac8fbd13a129982768be3f9330d11feb5a249696477d6bd02e8a6b03aac50c43c901f6912afbad17f71ec82a5693c92ef6ba2bad94f87f7ebc193aec4dee148344dc7ecfa691465ee432d168fec227e8e41bb2c92abfcd21945da8de973d01e461bef9effa19ef21c471ffac373e26fb1d664b5170fef74f5d88f8cbd823ffac8e565d8adefb447a212cd43127b5dc19bdc3f95aec1ada4bfb2d36d113489ff1f759b8d24767aae8eb68d97c9e972aa0b5c966175f385af)
(br 112
(br 156
(pk 7 34 0x8e35a38be96551d07dbba671f64917437cb0bf59e0a3b22fce0593aefb5dc2b2e23fceaf4cd3f2fa5deea135bfc87ecf751a885fe3ac2ade32274a90c4865ee57bae3ef40fe653f7c9a924bfc63d28c2a8eeb512622ebe634f22e172456c51cf9d6c25b4ccf4a37382a741)
(pk 9 33 0x266860d509b9a4d63ba451d7c88bfff5837f72f86d86295cad5ffe8b950dc9e5948bf7093322f5ef42b47d3323ffe2419af1fcf72645c5546266655fc601fdf69ff76820aafe266e3597cca3fecff1572b8fa087f3d28d387b5e8ff3a896c57ffcf828af31fb86e07ff771bd7fb2fb02d08642e7fc890e06f37f76a05bb1654590efd2a038edfdfdbfd3f21d922b0378d94b2a3099ee7f9acddbb9928d76f6edc2a1487064dcd28cc317148c157651a5b9e3e821bd128a70dc327fc7cacfff62682e3652773a8af8156c0b3f6605f2199376eebf8553a66e367abc1aca4f3fd8c92567fb5bb71129a95927ac2b22a2c831d5d9eb9d3e0b2e01c1a4ebe15119f7aac5232b279ac1a12158bbe4076abb8f91f533d0557d1f4663745ebdce77d4657f19d628de8535dc986e9184b243f9ebbceb0aab129b8dcebb28fb718cedc4fb17d1f73c12bc6ef7b41fd6c8fd14708fb4d5ce51bdcda560e8a49d16209994f3ae5cedf8c2a0b7671e7abcb69f3b))
(br 133
(pk 4 7 0x28caa431b57bfc9abb)
(br 169
(pk 4 14 0x2a89475d5b9f0906f97e90cd6ff47c564d)
(br 127
(pk 5 15 0x16accc6c950a5c1f0a433dffc2b7a32cadae741)
(br 97
(pk 3 5 0xa6e35e147c9ae7)
(br 100
(pk 5 17 0x146e30fe8fbfd7686ff739463b84a85c66d5ac947dfaf9f706f76564727)
(pk 9 33 0xff12427fe0d6790cac2c958df7c1b95a7bf42d37d615ccc32a35d943173bf684d348fa2f4451a3e140de7f7c485a6dde258bbb263e4d359df2247e3a15a1b3c33faac2b448c95aa30ac993dd587f514e4fd9ea34f7a164938a366a9cf394cc9c494eb0a46b3c907dc6a10a32ac299fbbf44c1ffab0485c4f76b46c0bf92a12a250c10ea35489ff0b487ee7bffa3e642743a3993ce7e9ee8f9573b08a49d9e25c60ba681fc141f21ecdce6da66bb2d3589b5707feacf7432abfc5a251f7a2feedc8e1254d587f7cb3c176eebb1933de958634561fdf226fd21bb7509b68f9ac3582bb2a4c9cf7eb770d51b271589d0c5ab844e833082a681c1f48d33238971aec0a64f5cf2e051df66a920c6c12b9d336b9eb77158c91c4ed0487f1948835f209c9475d59ad845959a57611588667e6990ad9ffe76e1f10c1fdc91a3e37a3aeadf2c2c935a441ab39704b3d660f90d42fd5a396b939b3dde85615f76107cf42e649ea8666338310c87039b61fd22fd474c655591ead06a87c9cff97bb1b636327afd265fc1f196ee267bb401c4b689a3e566b0fe8e2977d42039cb587f21cf4837eaec9c4daeeaca36cc29bfb))))))))))
(br 199
(br 156
(pk 9 39 0x95d1faf1ee28cb0e72d4237f396c8e3b4fd3e722de6aceafbfa6647d24076a5f7cb7e45262485852ca5c6c8fbdc0cf7519548a57f3bdc51eedb3d9a0b48ca4f78ff58e78a5523bdd44b6c39c948293a78e70a8ab3a6672cd64b23bf4aaf9356fdd651890c99a1b017a713eb2da386783eb3190aeb36aa66d09ac47274759e2aadbbc86b399ea33586d2ce4be53195089025ceb3518289fb00fd71f51376cb2f6a173a46f6dc6cf34afe0a47ecfdf98a3051b0b855f086c7739276b9723f3f0d62e912368621aabac12171339d9a46d30965559cd6c28a9cd43fbd89a46b34727eb3f70487f667259863a41acdd6355256e91955a627fa23a292d849deee614a836da833b629aa41a3ae30d1556c55de1b4b13a25bad65a62699bf41287f2475e9f244282feb6aafd4b8528da7ec07398fe6566259d6b61aa95ca339d9b0ed3057ebbd39ec369c4e25e8268f5)
(br 172
(pk 9 30 0x10cadd67f48c99d421fd2c27320735e317c2e16d2f35b17b373960ee9dec3f9a96d543710e96eb9436f5ce56e2750a158687b7bc62aa33e44cea35a06d78b60dda2f89f87c0cee750e696c496159d3ad399d734063f8cbd788edf986c873561d3f50f54b12cb5e9df190b8960b90e998de6db0b34569181edaa15797c3f951d4f4d83ecd34d2cbe28c7fab8961a47f6676a475570d5081cb61b83ff31bd7cdba462f5873d52e5515069ab8b9d5e0a0feb7bc4ed632cfcf4871d9cb2f9462b71270dc9c57d6889c6bb415d6e7391b61c7cf1a03a7e559066af9258de0aa10fe6b4aef65b8a2c421cd1a499c69074e1d69df26dbe75b9e63d857a3d829681f181db27366bcdb5461f3cf6bb73d28d87ef03436e90b9d5f65f35a85db9b66ada02d7c769759dd90fe95c642f8695ba5429105dec9e295510ac349179cb4fdb7352d80ee46f034b6b45af935b062d4b368a2ac9e662c90fd8f95b6d8915b918289dec86a313f79e9de07c39bf2d8af68aa4325b33bbcdb249a96acedac38d9537f47a89)
(br 176
(pk 9 38 0x1ca5334b958365c96ead22592a81fab824846fcc8ef133c8769d5a12d1f367723eeb6d97c1b47c485c8fe1c8f8eca3eea2a267e558b148c512cbfde0de0b95d089c6ec39681825d4e71768372bc22726d30de2be70641a55157395b6c8ce6d41b64fe6565ac22ded3a07669cb7ea46a3413872fb69a89ad99a2d58f8da47662d25b0b7ea1066268ae777a3e99bd04184a240f868de527aa177baa8a5b04c7d660ce216115a8c730edf536d946e1bf6eda4ae6f2b7328debea105c2b5b0aca305c663e67842a36d5a7a1527c227d819cf66896127939245a17368192cdac3bf02f1f36f399e6ed32d9a89b5819e699a841a567b9736dde6b6996cf42b51a45ce5a6ac3c628e7c735ae315af0c8edd66cff6ef0de2a3a212a17caa7a667a19eb2cdecd812f183e152607ebce3048dfd8181722315561c59aa4129a93ca82cf6f1f0905dfae314f5336d7583e030689abdc7aee11d8ab3756da0bbad5e72cd374900e195f3d47d1993dc5d6af8a265b947b24cfd87653d07dc6160a9b055ad5626efd257eb59d332f9d64c37af13fca07cdc5f8bb45ff61b09151566458bd864ac9607506918ff3f7)
(br 123
(pk 8 34 0x1705699ac2712c26683f82e5f13fea9c94e87e6d931a3a5f6eda6ab33a712edd23f667d9d1f3dfbc8fa5851a3a4e72692aa46cce4ce3bfb56f74baa32fd4aeb3b0eef2492faa84ead408bf2cb55220dcf4ae7bec8332799bc51d0fc72dc9338903a852374a66324b24aceea6aa48f835577568e86e443f98ce90733e5caab3bdc965f7e9b652ef61d42c3d655f4c55cc9330f661df5f0fc173902f48fd9ab4ddef75982c92264f6681c19d1d25a85d7b569cebc8fc5)
(br 190
(pk 7 32 0x6bbba98dc60a5f2901b341bf8fdbbc1b124f1f0d9b92dfa01e130b5833a844cf6090d50bab092f6a7c6ffa80d9a4b509ac6e3fabd68965609148fef40a7b140f60fcd6761cf51f6112a105acdfab4d6d7450fe6a4b71a7f9ceaeb6d7b7eb9d3eaf2587f3d2cb5d15863a2c4cf550ac9f1ffab)
(br 167
(pk 8 32 0x27e998d6e3949ff181f9f133bd48c7cfb125b615a09f7027a96cf5eea29f6115a93aa0601e1c9e198f807d66d159adeeaf756c3a3e4f75848596627eb45bacfee2f069062b75f535b0a7d3865b57f08b0fe596b703d5eb406d34cdee19fc4c3219db10cf55872775641b0a3fecca13d72213ad210777baca468f8354212da418ac036deb16e9a88cd7eacd68980c1aef4fa716ad96612d45b87db0cf489a8947dc566b45b23267579179efd58853e2b61361b0b9d628f722af05c9e6dd1f73558b1)
(pk 8 42 0x999bbd0877a2ce796aba43baaa15c43e9d0a72ddba7e1b47f7e734939657103e1601a5a84df9bf0aef8354222dde617ac3ace61e3121fc5973fd23ed569ccac47c3f9b6acb05320777b4c1a5f35be5c4d437c3148a170286ee6f77e95930adcd3872c483fbd45698253f50e69c1f33fdb4c44235b382eef29508969899ea3fd627155d969d7389be4dacfe7ab34d535691906fd2ac8bdc66da3e72c1761019fa124f47c83731b22f3962af581aa4755555856b966960d9b95a288bdac58ad9bf15b9955d6c3d585f2d9acaaa161dbf01be4dffb12c2268a2bda1ef5a202d9a448bc1a7bc22d8582e8a0cc0a9c6cd69fbbdaeab8cbab6d73a673e2cc28f7377aeb1b1975af)))))))
(br 169
(pk 0 0 0x0)
(br 192
(br 112
(br 156
(pk 8 31 0x17d4cc9a53f3d03d3307d7602f6336c91ff6268ef72450c8fb9f0e57817a7857a47b6623c113f3c99bae7cafe31ef512d39cd66a33bcd47723e55bd0feeb699d63495631c248e3a59f6f1ef9c9d464ae610758df71d852cd1f1901a0745cd4f5ee53719b77f24bb25fe448fcfdd3ce2647d3c763dea5f27758afe85688d5d51d509d7db09eb8d9e242098c9c0d3fd6138f8a8280e7628fb21dbd97)
(br 172
(pk 8 25 0x71a7e4f77ace359732e2820d23e37477fdec19e75ebb739e9591fa2ea0685488be0a8faac373b31f0a9a5a855b6f948d043beae71af37b3aa45eb8c3b7507104db068c51f1af361dce2af61403f53d9551891d46bcdec128a8916273cfc3237af9f3444f68f5b4d49d76888dc762c52ec2261fd5ed639ccc0f61d6727b88492a827a9c762747efe7544ce3fdb93d67411b6769a9e993b24e4c263b3523e8297763b7e607ea36f3488503282b3cc76078843245c2aefd6273ff00f89397e6276c9ab186504d7ce710535d78d44b35e6e7749ccde59ced05d4f47feb)
(pk 9 37 0x718fe65677af6dd961c1995bb894bbc9e6b03a2e7baf5121c4d7651a0939ee2be74f91f2a47c3451f339ed1efdc07af748dc7bd4f7cc964e03946e256efd69a7ed6593a7db164348747d3e8214e30af9cb9046f2212cadeebe16f262d6e2749415cc60fcb8ec83eeab894f5b98dedafa7357a7f9c1297135f048aaed5489c43705d6eeb69a3fee02cb86675882de263a7ba3aa136cd651a7ddb8332fa4f817bd139ee7833fcc48fc89eb1d30be9db6a28e5c7b2abe5df3dfd469129dbefeb836b8573169a7cd671f39cebc8fbd8504bd2fe48debd898de6b69b3cbb57dc29dbfb9defd62ed51244bdb6994daee9daaeb71adb03c2def716ecf03ddb29daadb220af2ea339d7d489d6267fc27fb8b256b83678d65cab4f8db519225b23ac5d2b3a666dd706e30577397c758c4a4b87f7bbb767a7cbe0e35e5cb206ff24813314f97d040e4ee6e70de99d762a91893b5ec4c09492b2e0cb70ce7b4cb2f6dae2cc8852b3aee35970229f3f35dc4e924129eea159b9b542ff33d3f302bd76f8b8dfee63707defdc4225d3d3f07cea92535f415cfdee5d90a5cf58bd30a8d644f4191d6e0abf7eded373a8456522c4125bc42a35fe3b7a7c8c750c2d96d094c52e533db09eb0381ee22b3b)))
(br 109
(br 80
(pk 8 25 0x5edc292b47d76a10dbd718a867dceb2e3a9947d47fe37f72f90e32af61413595bb8ca45224ed8f5c74451b3c19fc2a08f4ad2e0d1fc1fc8476e747db615d99fe1545a453f4b965fa508df122b518569c423b12f12f3b8d5e1fd47983b5186f44ea24b32a48e3e09a1287fc53ce0fe2fe5c21c2c15a16a8cf544128ac2a17685659c7545b4dc6971b7b3c5bc99cbee74fd44d60a6dabdb41b958feaa273d41369bbfd1f138830fa0bdb12c23d1b9585dd8c09e64b9ea8f51b6c24eb47a3f8c8a3bb07f2604bb4095ac13c651af1ed890be5a3865ceff2b79f1a6a3679ac2451cb95451fe99edb474cfa209f714bb2f4fde7177cf3e820a85af4d)
(pk 9 28 0x32b37a738f82428da333f473dcab16f2989b4d421247d1c140bb4a4dc4d9f1464d0fe7965580d057edc0b2c3f02c139d1f2b0ac17815d5e84d7feb8ec569f97cd590c1108c3b6fe78e482be7e1c7f95bab599acbe8f829b811753d0545d8c4d9f04ed23e7a0a1248dcfa9cc3e8f2e06c550eff359078c4d84e7cf391b8547e44a148fd10483ca69fd7731a736be4a3489a43fabc12870e44bd5987a25d589a848e4210c7c9dfed3309464c6bdeb104ed47c774405125f47d879c7f9ac2ba8a8dd22728faccb3f58fb94233fde0ae467849c9fa9948c6248e0f990dd5e32bb6d824c51f9f5a2700e6331b6c6e3e54f7be3363fbf04e550ea1699ead14a99d66618d3eee2dcf613afb89f8cdff6e273b61f8c89c0c139b2b28deeea33cc7ae347e0a7c7b5e7b8548e2769e581cc60c4c6edfbe3d8eb7714a9843e69900cb5fb9e1967f830a8fccd821499c230a8e7c124761da140fd0c248fbd6101e8e4e2b0ac24beaa88edf4c4a2b3210accf12a4b39f27ea3ae1590df209c2b39733cb7fcdc9d))
(br 133
(pk 5 22 0x12f587f76e91738ec9e999ac6c3ba77551f2951a09558576a2da37)
(br 117
(br 151
(pk 7 27 0x6a8d68de43a3a5525a85defd051b279acbeefa3afecf01f95dc6f6eef2623540feb97f279d99e0f291ab910ca8aa0fc75fa2447eaceb260febc0907ce49eefa1bbd1d132fabdfa51bab069586cb7dc2bb30b546692aa3a4b7790eaf7eacc56f7bb04d1)
(pk 9 32 0x285ab5d311db8d779481e4b67a57eb7e87ebf9cbab59acebb1d64ffe5300fde25fa71f3ace6d9052dd593336c0e3789c4acea14712ecc0f04b9107760d2b0fe09a201ad025a87eb367aed42e703d7f395159d34a3153ac03a72b25835440db3976a336dbf57c7c2b26297ff25934320fa3825693ddf0fcd6a295d77db877a72c86f2b4967ba87f511db393576ea15d931ae076fd2baac5c6897181e51abd7f59dd59c89acdce4d0af712c32a31506a46556bace3ad2d0e35934e4969193dfe1fb5d9e2ad423f5f38cd0d1dc8e0384a3799ed68f9cbe53320c8c47d47df3a950254b274d5122388fd66b4fc559ee76d833ce4d1dc832c8a9b64b35a3e2647270a1aa3bbe3ba666d83e06a1d059e37b9c975e1539c1c128eb59651ff75988e4b67a3e4e24b5b5c8bd2247d4628e5d664f73a4655eac4fd1dd6cce120706be4476d8de09e77b8558692f04326e6c63e47c6275f3ff8ebffeac0d6788fc6a323e4b9ddcf66124722435c6f72593c4da959b))
(br 126
(pk 6 25 0x8cdc3f2790dfac38936c9be9881a8a3ef9121fc99d3367b4d4531069adfa5f2d71b082a77564d1375b9ca315)
(br 141
(pk 6 28 0x7367a95faa84d6c2b3b0e825a6caa6bb5711db4c368eb3b0e99a2e265f5fce49ca30a7ba1bbc37ddbab1d5e82a68279c3f95f44bb09218d93b5dcac7b9bb3)
(br 98
(pk 7 24 0x1ee370b7dcabd5661b4e1fd7064d01e036f8461dbd6e1b89437761b27d770df386fd78fc372bfad7c88837d40c03af738acaa8b87f26b5de8b00e8ba0b7d0577397ded87f5d9694e7e3b0ed5fae2b4ea13d356d6b89e331357bf5eeef0fecd5d8bf29b0e8b8462ee3bbf86c0936af1329ad0fe7fa8dae3b4fdd5acc9abf85)
(pk 9 39 0x49d723a8e6c126dbab4b9b07268de41a45a626b323a624b3fc4b28faeec43bd7e97637230afbcd3c384d6acc88e1413e9accadc45b3ca31321d1d5a2a9db8915d08560356a3bab6994626fd1559ed0296a448637a8d2a9ab48c9a6d89b6bf4f48ba853351a4d2a829b60ce24540b760d8670720cae16a3bfc252fe1a51b511caa0736dd92b75dbab4b9c4240e6daed6acc7a9a3ff51d51cea1a1aae34eb95d663541327a6b0f4d853a9361c3fa84579a038797d6eaf8c13b01ad31bcf4b7afb97cf71337c98b94cddf0b5d7acda5c9675a39d61482be75958b5eeb31fcea4dc38a32395456b325b0f7f00eec56bc471e852bfdcbb4d15c7c5f271923f053c48de80c00dac112c3a5721c645dc148cac88d0ac5e4f3a838075e5f0d86bf44e5f3d66b5c65175d835d58ec6ce42825fed606d5476a5a095d5faeaf69771f13599d7dc12543f9b8f5deeb2aa0a3e4e4f15534865191c57ce0926eef9060d45da606c26fbf43f9aca37b8985a6f764f0fd7f756722b16a3e9c83663b2f8ad1))))))))
(br 156
(pk 9 28 0x20904d9ce3e3daf7e8994bbc47c237c0dae15b28f128965f513eb1afbb3ddbc038e9394caa9f0058a3b71a8b20e46a157f38a157c5b33d132bc9ff592c12eb8f9ea3964730a9c0a3b4109c23fceae7a0b8d9a1fcdb01cdb8e8ee3d41852c91d1236df89fb04bd9ff84a847e659b577b8b0a3a593d551bb68e7a6acf272961d05c69f7e89d11a9cc7725b8c0ed7277b36c4d1d2b736fd7780d6a8942325b5dfaef475cabc736675c51ac886ffc139e9fea19ffe8ed0bbc96bb578d96545d66a12ea7ab3fbdfc2387f03f52748b097db150a3e8a612a0d71a7d5ee6b397128e6c9ff5bfd2b87f77a897c4cebeee37eb0b9d1f23e36d66ffe725a6a9c9be8226f77551af509495e8fbfce5ee26540cfe8e8aa61ddfe9fbbdceb325bdc4753e6578a77a82b9c74270651128f89a3a8585faef356f7475641231f3a8e78f401a3c7d38064b025aa7ef65c45e79f49)
(br 172
(br 155
(pk 9 29 0x9637e09ed8c9db8d67e6dc6865be4181a2b6da6a899c8361a4ce090643fc9ed89924834c4b3b45a2777cc2480d4b2be6e76169a704cd9ab68513f0fd789d5e3fb884c6e172cfe2b5fd845f52c3f8497ca81be460d2704b6eb20bbe429f303cdba84be2a8f8342a1748cfc0bd5093cc1c4fd257d1c5fe5acf2e1b930174bbb034bfa597d48bb28bc6a22f4bca03ebc03c4d0492abb98d85a7e58a93a7ef93e6bd1d054c7fe28634b2c0c3e43412a62328f81fcce5334b2d94dba2ebb579d626c2b4ed35087f7105155512cb48bd7f196527391b669cb717fbd07f0e5cdf25b0599c874b48cd40ee2522eae7e72df2f6d23699bd5e1ddd56d474834d559d5e2b698ee2923fe26ca0ff2b917352598cd8ac476c6f0c5df4aeff15a4618dca0ab3eee45f4c5dc3f8ab999bbe1d5e1a0192c12bd01a18d1fc1290f35b20dad3b7f8383f8761b420e568ce98acb54ab20c5a3fbfd9ae6129c734ae6c9c1b4cdb9e9cd3ace41a4631a0a1fc06758a84bff10340d6a094f43fad32d7aaf5)
(br 127
(pk 6 24 0x96559f806bea2dd5761baca5ce59c87f45dc522e71b05bdb68e43473cad33d4aef97b0feb435e71f1505)
(pk 9 32 0x6fedb6ca9180cf9769e86e0682c39385ae68b94be0952b906030501f5452fb7e0a731b8c48adb2b704a2ad09bf418b42d9b048a1702b7fec5fd94b5b59a39f97bea5f2b705f0e358f9b48b1f1b56a3aa1f628fbea7c852a1b5483c4821641a452bbda84f6173fd3f8a8f8252b77a092eab69bf05ab7e9105ce5955958747c6a54eab5df285ebd99271275452f9396aededcc4f8c6a1a8904ad7ae6263f91f0ffa605e737ea105cbe56eda0949c5491c7d2c4c40cd514eadf906a1e68fa3a597b3cb2a55279706ed5047739efdce756d833a57272595b906e304a5f47c177b208515363ab8fe117d3ab25c7c22cbed8a291f6de50aafa47c98874eccee751e625b964ff693f0bbe41ba1df37650f1808f9a5cbb891f714ffd915e84b97031e9ccdfa9d9124dc7f1e5cb857fc342acbd1628422c833500dcfdb750fe6c5ea5b8ded2e6dd641cb55e62aff943d4ff8e91d9f80c736ab227fcd241285f1dc350412bda853f32aab6e4b3b2da9f9646dc7496adc25a2f51fc6da2c7c59e33882c177b1b36caa541fc774e07c733f970dde892b)))
(br 112
(pk 8 36 0x4911123bd950ac1bcb2b36d234f86f8e8ee91917bcb4fd676fd9eea477995b5bdfccf5f4cfa35dba44373bc6d91fbf95acc12990ccfd05228b857d4ea969f6a7326bb1a807b58fb08501ebc1a9589a3f7f0ad7d51a91eb0652452bf95a853f03c4c19a46627674c417558747c9cad33054fbdaef9ceb2461241b8b5d85d54cc4c9665171add9380fea0af63995f386fa62de914fbb7cbfe970326e125906b9caf8c5f1fc6a2b7ada3da23b)
(br 174
(br 105
(pk 6 23 0xa48306bbdbb699b34accb762a95c4cbe8fb8c0ee1a56e5f71a58651fef4891d552eff455ca15eaf99974c41f3b093f56f7185d3e0ac65cc1afd2ab4d3ee7bffb2d05)
(br 106
(pk 5 19 0x16637491b7b9dfcf56f7c97d04f4030a155f42a7bcc4164d760f817db9dc69f)
(pk 9 32 0x650c38389154a35b6eac6dc75331b794cbf22cf97bcbe23e439b0d3bc98eb959eead3fa1156ef99435e4778b8cac50accadd2304abb7147cac5bcc69f67fe824498f97ca9d51f4aec394b88a8538b8de91d1573041dfe46240cfe77ec91d3791f05a35d5abfd876f474c82e3e47cdb8c775786cab3cbe63713d4b02a3a2b579b60607d223b9b6757ab42a36ca9f04b500ebcf6b5420bc21b8de9824f3652b69bf5177192d841bc49b7565ab34faef9c6a146b5474adcdb362ab28397c4bf44c9613ef157ab699ea7ce75e0af2f38d492a61bbb0ad482646632620675655a752a12f99b6e7068eefd7565f44cead546e633d4fe3e2dc2095ff8f5837acd56116095ed8de72c7748bf63ef92cdf2094df371bac65a10a1bf4c49af5db886f032fea159bab9f98cfd7cad18c22dbf5da7e4b47464877cacd22eadc6bfa85e8564b6fc4c0b42af11fe636d7291b8183732129c8bfc403bb06b51abab2d0b0342652d3719f9501685231b848d86e1a150761d5e19633281cf7d843caeb7a8b32932122a2db785d9c2fb9a5736a35423ad08a9ecdcd7db249e856bc257bf851b9abacf55e095062d05035d82a64142d67cff7)))
(br 106
(pk 5 13 0x1569a8bb5a6e3d361305da1e81c747aa3a6a104c88b7ab00fad3e2b)
(pk 9 36 0x3da2e0a031375a88019bd6b34aad775c10fef71abaf5834aa0a5f36f67bf716b6d444c3f9ddfa35ef5d80c877abb227886aa2b42cdb225121d2c5a71da364b2ac87191b89aec0e5f7582a4728522504bef7515d852b4dd469563a0d81a2e72b38edc59566264905e12720d1f4fabd42d306fdd5e053d8173331967e2cf25a0a57137c80c1464823ff51a84a51bb0cbd9b22f1f28a3f5eb43afeac1be419b0ad47e7cf72664b0feca32af3d9ec7ff73913066750ab5ae8baec6c8bd4249373f53f05a3e562a8256bbc4c6d1f4f82a723e33d6f409c26152bb06bbdfaeb4facd0546a84d4165571938af9c120c5d6d7668339de6f059482aa0d89650704cae0940bc600c19c1704adcaaeb7a25afa84123f9648bc13857659a747da6a35ce9f57cb87b5af42d357a6ad85ae2b125bbd1f06d175b9fab05a5f03e7bf4e4168fa445aaa49276116f3b906a35235db89a92ddeaf50b4c3fbadd595025851577d4505d59e01d07ab3c54d93895dbf4756a83d636fd87f5989abd68ac1a8d9ce08b361a24075f46656e1bcf77ccaa499d10ca1c5babdecf655fabb5989ad04bb5469e0e85d5f3))))))))))
(br 87
(br 199
(br 156
(pk 9 31 0x73bdb0b8e8709bfd1dfb66b7ef775aae590dcb954c286f93e4a9ed9ea44c29d69ce702033af9ba87343eb2771a8c13f5f39d6a39f39dfa4f15617152aa2221752971132187e8b8e139f4ebe74b1cfec059e9f2ad8b752cd46972abd30986f689ee7bfb3715fce73991b3de127e9cfdcd10fad452e55158f8fdf61b8fa2a2478f14c74eeb050fe47454340aaa71517e59c98ff263d13dc2c388ec58f829c771ce90a037310a8b2fa9faafce38f1a3eeb1528c1f4fc230b8e26ca37180c046415877e98e22d99c0bfb7577a84f40b1f3a954312017b0da84aa9f96416549ee7599d52da628d389a7d5e1b8de13a938d922c3ff31b9cb3aa58d449153f230d9550f5896c2ef4fc42b36385c15a2c25b14ae5f5425175e594ba7e118eef95989915cfec2a6f044427259887997dde734e61273738bda2f50a09a245279ef9c263fbd47)
(br 162
(br 135
(pk 7 25 0x1660f8c955d5bdc56b98cd5c63297c209f9228fe2a118e713870b7d0ba91eeac237bbe1fc112fa859a2afda3915f261fd599a91cb4c254e59cf9b5e7ecf987b44c24a3b0bd846eba67ebe71631964b422c92da9fa7dbf35150fc4c1f755214e14fd3831f7)
(pk 9 29 0x1cb4965a07c32a81b9a1987f7ee10fd462b2acd5311db987567c7299ce0babd7c1601e315f877f00e1c73daaf0fc165305dc6362b6ba8fb01a28b416532f80d8601f649734e7b3093e39330e3cf65f652585a070b0e95c568a1fc5b1e014e2daf13f199187ce53131979a8c16034793a2a78c3864fa61aad13455792fa8b44f8ee661af7516f07f6a2d4f30b4f68228e02f86af1b7b23ba807bca514a8b23608c9c08b8525de4b23c75a71cad865591eaa030aded9d26ca800b4a57491b7b6552b63f30c9c938d71fa8550da49582e451b2afd5f42a02c30fce5df2731c891df6151b1abdf55a736550a44aa6361c8a49335a71c06f6d7da6d1b75518c6d77307c3f2ac9c163f41d76e08b0cac37cd3d6774986c397e3b731ace02bfb0f146ca817f151cb7a98496aa31fa46f28045416d7da13cd819d5aee70fcab2759fd91288e5c48049cbe4f1b22f6b955420d57b4c96a22de79f))
(br 172
(br 165
(pk 9 33 0x37a2f5a484582baa721fd94bfcc8a643b025184903c62f9b9163c0fe92548a2a32028f7c87f27e916f1aba5949e5a91270b815cfbc370883f93ace6bd40bd0a88b4146dbf7a0d80838dc1d3d488b12a8b7956721b4e8f5129822ca0bb1836e8e95ba496b482bdb61c9e720b00f48aed3a40f9d65e2b3454026d1e0b93a894d3fc739b1dd41d17e2a532780cc797118e797218c694d3f044aa5582e5a4e7aa3ec8a2986c1dd19b67a2def6da43474aa630198d7b60de39a8d42b7eeb15337aaacea7cfb0ac0a3c9eda2f9b6fdd60a2a0527c501adbc53118e4ab2a8581f3a9e8a82a285f622db87f299519d17db2b4846450b28cecd6e089a46ded193f725ab062c5ed846033185f886f12e571492f92d2593c06ef8abe60b0afda851e7b0a7ca8cdb459aeb273d1521)
(pk 8 35 0xf47f11d348228abf93cefa80ca60e8b14895416cd278cb18ad8723e5c1fd561cba8bf27a5dd2b5df07f0b2af16bc8abe7566a297dce1f0379473e55afec3f52781e9101a29303e6e2f8dd1538926a72c3a283e118dc9e0782f282dd3131bdcec237450a6caf4522f3966daae4ee716f1b444abcc0327ace0d0b8172a2d21eb07f13aaf18a3134515ed22b98d8989fe4f4cab45a17044231086f8a85856612eb5872afac1ff99af571b68aabd2c7a370525b6f789cbeaf15735081c6e041fdb4978e07f7a59272fb6d1))
(br 133
(pk 5 20 0xcd62d6652c77b5aea80a8b4d5eda5f23f9c6d1d21b5c1a4b)
(br 176
(pk 9 31 0x45e2ef74aae4efd23eaa1592d1f7a25f38421716237051de634aa0bba85338c7caddeeb23c29c787017a5d60237dfacaaeeca623641d59d874fddf1b2a05011b8a817cf63e6b691ee5d5563b7302d684f44629c9112a85ac185606a177ba915e9be2a9d912e1c4f158ae3b6817965c59e2857b77517e4e3b225cf05fd9876d13fc72b47ce6147a9c548449940fe3ba80cf59e0bbac463566d3d210fd2eab89825c8439431aaa10ad71846e7910accb1f7b5223e5296fd9785f4b1571b989bf52e55488dc141ad377b9ecc2a551bc6eef0856b516e2c36c1adf9de55a4697babd6ef93f0f95bf10de78d4de52ca370de24f5c609e64ae64040b81b9fec379aed1300b6842170904c562c32ab3f79817f61bd78d89e38f515cc4ca458a5eb32b11789c4859a0a7aef19a66cddbace8573bc3322dcd3f0681d1d6ac591e2b63b3549aee2cd61c96368ef5869b532189b856b3f673fd0431e3ba3ad8bc1b4dd61f9c92c3129b2bbe7a3767b983e375f1ff7)
(br 151
(pk 7 30 0x19e1fa5ec59dfc5fa913927acc6acdca8cc02a413ce0b1ec48abf7980c2a1568a33a44b34141254072b8dc95df2b3b0e6350b880c54a7ac3783eaad33f70855fa0ac2ebead155e26a22b)
(pk 9 30 0x28ce3712a151fca4fd18b371c9c2bd5427bbf79d69ee6e04e78575891b498dec1d05a4442b33af9c374b3df56c59b19e4b33caba4a4c6fd3f6458b59ad73a3b1f169d79e534febc1fc98a3157ee991f2b23f442b73a3ea2ef389bfa1298cbf45becb267d138c6c2e59c7c7b33e3cc95fb86fd605cb544bd1d6b65e19e47da5ee249c51f7ba4a42b66c5a454297ad16f389c99ef1d3aa5abda62d05137515757fa2b5111628898c80b8c5655cdba9464ef4be48c56a259290ad2fb28fb9bdb68dde0d155581a09147f2ef63a46324b1302faad1462be7579d7acb20905952ac58a5f2e07c0fe095187c12552347491ac86fac4b03f5133decca58b4bd6b9c9faada6a22b57b50de8f9e86fac558e264b2ad5e2b4bdd5b4d544b954083a53c74ae03087d82ee3466241542058f86daa5ec58a948982aab95a5d198de72f66a551362d220d7e96828dc05cf660cc7c4d14d5220d2abf46e0a02ab756eb09c4b16fd452ac3fbd57a8e116f)))))))
(br 192
(br 156
(br 172
(pk 8 29 0x3d6496acd59d441ad34b846c39d75fd4366e715f5d81f4e735303e42016347c51e39c4a87aab2fe7643698b113a554bca69731887d93ce98f4fd2220a7edff780863826e3ae62c383f3e1b51a3c83d5764bf3137b7966d90325c9c6d3e8f7b7969173806d255191563a178ecbeb7cdf4eca2292246af1631f75a8b1b748be01eb006fe6df224f38abf6c58c444e93c97a59648c1e29ddf455962275edb9cc180c00c4556c71622752f63e20190da7f1b7ac19115ff5ba5ef968ded911e90d87cd32e0df2e4443fcc1ef173fbdb18303cdb2364a663162d2764bcfcbfc8c5)
(pk 8 32 0x1768f809cbabd47f150b0845aeebcf66e6d87e6f8bf1e9d93f3647dabb20cbd4923f3c7a8f8181cbe978b347f5c87a60f8ab21a8b75a3c5bda63b2f9abb297b3cde350d34f1c285ecbf8ae25fd489fc74c6217b51611cbcbf9e9d87784cf4927ccfc29c691a67e0607c76eb552cd1e4e11955078cebe645c71d6f4beb31b61ca40e116fd63a5ecf4f9381e72bc04d303594b96672522a6a9f31bb210cb9240a3f07c7a8fea508101b9915cfaceb366986dea763a8c7210d79a87e492bf883e5dbd80c1718060251cfb1dccbbea4e978ad109ff6f8e8bf61c1131846f6d60dc5ecdf1a4b72fa017b211c5a91d7bce15c70a7709e8849e7677baa59461b4fded0d9e3d308528dec8fa181f27e38d48451f306cb89))
(br 172
(br 155
(pk 8 28 0x25933a6dbe093a842798a7e06dab4832201b8dd95bb9cef9b13c8b13cae4c57c1381cf868bf5e00c3e6f817a46d675fc76726e395524657ad5097c960d022f8855e95cdf20b9e6711babce63e262bf9c846634b0681e5557828edc53c12cf4766dc5651bdb6c7894cab76522e7d47f1c4924f15538233e53731d87f3d0142f749d27a9f8274b7c724e3c48c0684564f20f307f8cc5b8728429cd39cf6a5747bbe24542593c7c91b50900609af324443974f25f9c971b2f9a542bb59fdfe27a484b4cfc58736e079f1a9d236250bcadc9ee7698517dcee62fb9c1c99c4c7f25c6f30e2b730ff1147cf5a6265316e02f759f74bb22c52f489d882e77ca59eabc240542421bc966a0d4fabc4f6c5)
(pk 9 32 0x1e873bb2980dedc53ba834e5872b3b35e9f352d1eed151b8560d78957146edf9d65dff8e5fc1f48c6e32048a3fa4402b406196de650bd0be571e1b65ad5ce15af8765b1516561f35e66f9c404a6c619e3398188eb6819b9d5c78700e440195c7c139bae68768a8f8b98ee603114df69b05711018dd1e7a9108d3c752b36c1a5f31b35c68f278dc64718205b5df07dc8e2796763659a5615e1c6e036df6133b53a87c5bd173927b346ce6364f11635daa308bdfc4c6f69166b989e6cb42339047d4a9c51465ce7b0263e9d007e5e9469c48560493c96032b45c9dec6cab76f146e25849bef6b3847cd048a7f92cac0637ef12f092eaa723fcade96a7d5f1f07688a85df3d633b35efe51e324e8fb98d9cb135db0bfc54847207cab29897b63d212caedec064e24ad00e5e01cfcf6111aba9cb611589a7d5e2a557187f5da5eefb4f895e2a979571f3cb0183e23168544a7d101b03479dafe036d47464826e37149ab8720a7893ab921b981299fbde0d9a5f6aefabded3e266d350fe5f10abdde547a83bf275db4ce5b085))
(br 133
(pk 5 15 0x1145181bac86e23faec864fec1a75f789ffd8e75c7b9c6c0401a2bbda55)
(br 174
(br 159
(pk 8 20 0x1b0186a84be049bc718eaf895d4f40967e62fc2d638f30931866d1e2fdcc663e09966c67bc50bc0631eb8bf3883c635318b03cf0fce7d8a672df18fd4060762c4eb9afe365ad453057dbd8e74c7ce6242b5f59e531337d0f94242176cbfbf8abd778a37c26e2c61f91f7202e30087dd46ebfb980456d31347a3f8e638f4dbb78a763ab38a71e4cfe0407bb7d9fcbe718b86f160d89e657f59c66314dd7d12d301bacf51f6bba4c605e298b165a728f37c3f3263a3eafc349)
(pk 9 28 0x11e22851c8da46b38c9b6e2c3a2e1f06bbd8771191de6395e3c365db39d1d48c7c28e7d65f86546d4e2545b9381fc725fd8a339dab1e844b97caddc5df8491fea3dcc6ec3b35a7455d66d810a3a135ea24411bd42d3ad89a9b691669ca3e1bf6718116e32ea01fd12f44dd5abda60be94ea4bacc917bd89aed4ebe46f34fbc4dd456f6627d8b5db5d94a2523e5b9d7ac7cacdd6feeb6b8b714cd95d98da7f5f4bfbde263a3e2ad71303aedec5b948fc8aeaef5d87edf7a4c7751195e52eae6f62ddd2e44931d1798db34e5c624d79e87c824e368fb986dc93a731eafa718f8189881b7c2ee3e2aa59ac39d4ebd61f13a03b9019ebbcbf00332edd671b2bb27e914a2cc4df00d8d9a291f9d6e5adc8fb3dd2631b0fefe749ceadc495e035f3ac0799d611399d5813559cc626cd13f1abc06520936c3acfeea7a721f3adecf4c68f88e5c039c87c6dfab33d6b8a98f2301fa423298be57838198f1f00dbe3af78d9eb5e3cc74e03ec6e3760107d1e8fbb763b34bf00dc7d8aa11a62fd47d2b9bea159d768f29bd93f3c32b))
(br 176
(pk 8 25 0x1384e254db8fd129725b0a3eb07427a01e739625dd83fb5130181317ad5e30cbc169a5e452791f455274891d84609e3dd4048fa914cd955bdb2a97dae35baacb76123f663b07f97f10a61faadd6af17eb31dbaa2b5cf43e2ac0cac121fd683fc880451ad3d1ba3e2aaf1b4bc842ad8e97c7a46b3aec6ec21271360215ed09260d3c6ad325f8b1f967cc723643f6bfb13dbe262920601e78065f98b1abd47c178b164c7a45db2571aabb1355ace0deb2b38dbcd62d8bf5ede138e993f077b2ce55d99a72f30958486f3515829eed3a73cb32afb7c5f7)
(br 186
(pk 3 5 0x28a3ef41522e7)
(pk 9 31 0xbfb90aa21b13450fd6708b45dd5c62bc6d5645cf0a02e60701e6fa17d915c5cca36186264fdc7f72bd2c1fd391e1cfbb8fe834af0a57e1249fbcc9c379b33f4c7bfd116272fc55dee78f861d7b1fdcf73d8fbbc9dcccf518b579cf6632d51363b34d78a725f7317fc657bdc7f2b13a3e8f03b1dd46d865f48b9bbc14b304063143f08b2cacec347fdc04157601364e51f66e2bd8fee2bda147d59440deda6cf04542e9289c7ab38f4a3a28d3c631f9d5b9105257f0ff5be2c3da8e8a998ea4c5fb667abc8422c35e2f6e277132fa22c92032bf9fc03cf07dd29f884a6327b47d461d92564133bc22bf8d098bc7f708f898a0a4819cac1947ab07da4a464a320a9bd1550ba458bdbede2bdfa7be7aefcb7644df22ac366193d75a0ed28abd8ef72fc18defba0bab914bc05610166fb9ee65fa7be9baceffb1c7ddede9493a3e83ce045a8c8f272d517ef5059e3f904379d71cebecb9b0d9e0300c1f366380c549c6c6a822f601ba94dec46d2358d099fed8bf00cb774a444ad2bc2be77b6c7151b31e3eda211ce57cc1a370511101bbd840263c7223d48f6a2a241ff567b1fd66b48fac802248f36a17389bab3d61eb97)))))))
(br 162
(br 126
(pk 7 21 0x558da140a64543204e437f7c2056a50a59158c97ad753de3dcc618261f6970309a05674ae1fd458769babdd761f01584be2de9f86203ed9a4b7335e722b0a77fc8caacd4b8d685171ddbf1307c063763965de1fd4496033e2b)
(br 182
(pk 5 17 0x2e5ac2c32b72acfffd02f45814c68a2c2e05ff74c0befa052d2dc0ba702ed309ba5c5655)
(br 78
(pk 7 17 0xc8142dae1d87ca25b8ad42190087daf3f0182e4dade2ae69883ad731a481264d95fce66be3ba98fdfca0525a845947979ae320fbae98c75a65e7971040ddf13057bb4d764bfdbaa7ca6ff1537)
(pk 9 35 0x31c54fb6ace26cd6505c0572980bcfa884ad22dfc5a9cc26e1bb082c25df0551298c1b902caa9f6998c6e72cbae35cef0c318c1c440b14b202b8dcdf61b5ddae5369fc0c65ff558aa634273f18dde0448e0379677b5c16764d31cb8d94fc010885d1d12f115fd2cb2dbd458ed60c634115a2af2a287c0f4bc2517fcbee759cd6e9695d45a7e534f89abdeec391428db6b4c8ada2b3fcab35453e26ca15810b85f616a36ca7665593aa722819a3c2e7336ca36c098c8a55dcac3e05c24505d2c9f4e8e05ce76ad31525a88ed85b4b3fa0eb5c444a69fba96b6890178a2a268f0a05d39fe8e4b30e9b5c1d5171d362138da38902e177bdc9614efffe88e1d6b81fc96d5faef1347b350542b29f9b8153642e25c52ac9a02631b657e8ade583b2f18417ff1b31bab4c760e8ab6a8a5e8f2c94dae4f8600719965b9d062b3615cc698bb25ac33947ace306ca4e55cb9a61226da2597844e5c15313dd6497888d1ff98330d68af3062dff73a3d14158c0a9c125657b5dbe73cf89f634557829be8e270b81a488eff939fa0ba69123ab38b))))
(br 156
(br 172
(pk 8 31 0x36e76a2c1f14c205d46dd4dfe4e9229b6cabb98316f1b2350fe4ebe9a331a2dcab4bd22555984608964a2153d0925accf2fb783f92dc612ea97d15136a02f14c3ae37fa0d0c526273d45bc32b24e2cc7923617381c9c6d5f8e3d03c449599c965fe5307c230758c0ac71b9086a364b7b918923f83abb79631c516e9783ee6063901cfc0208cc1acc1f0749dfe210b15b211b463b97)
(pk 9 29 0x33d451ff70459e119480db136dde5304d478945cbb23793c741f23f0465e85f67aec164b2ca8acd7f631b1b207846b39becf5d82f0ebc0e82e6322ad46a00fdc14635fe320b07c4c6de938ae11562155125867618db1167efec9636f59e0307c8ef6476ef412dd2f0ff03c59e0b02abcf4aa5305a3cb397bde18154892efbe4a41f3d5164e2dcaa061905bdf3e71422cef76615d97f80b3f9c9c7bd65f53f3ac60c0c73c75feeb5229d3b2ac03978dd8b8a47c8f92d440789646c9dd4546f8e475ff22971562116f22b5cab01a3ea114ecfc55dfc431d1ae37afe216bb611655a863a5f622474226142b92caba31b6a1f66f9c4b700dd94fd424b06b9bd8f484d5cb8635e58220b1db0c0f4fca64910a8496b207d2e7b81bdb7bcf3dcd5ce2306a570a5f1c8b222429d127fd66a2d3f3d8a75819560b271ba3d8e025523eb2ea979f))
(br 172
(br 155
(pk 9 32 0x32ee7d9407bfb7eefa572d536c2b9c034e365f6d613d10abc1f39c08dd1f5a1bd1f2adb4e79a29c4e5bf652b71377c820361d3f176d668c8d97c9f4e248db4cdc6a0d2b7e62b702047cc76fcd23710d2b17c221af3211cd062a7e350da4cf93f56e15939373b4cedf8822119cc7c91bcba14b00d3548d06620eb9cdb158d97ca851d45013de24f94c1d2b745cf5766fb4626118f328d7ab99cc0e0a8e846b389bab388122e50afa8174cdb490090bfa9aad0c8bf167c16fd4221080e9b7307e283c8f81fe6a60103fd5c8d4db8f03a0cf6f490312dcc9c1f0137c4c4ee068a8e955233fff23a6b747ad25811ad10ac83e7202365942e452295b80bbe1b6da4b16f2ad5b833a5ddf76e57cc2b0d509be633e729cc768bb37ab0e007159799b39baad0edc80fc435ea36ef97c286eeb1e4785ce69c488b5e2bcaf822dfd46c81e98877148bceef957c498a748915c57d9a57f300d311dcb81f22a584b0b0ebb37131e31e1d52789337c6312d9a7a12a168d22bbea2304f880c2205bd5f104511ea07a45a37b6375db9b905c7f11524ef8d97c078a45ccaa5a08a5c42119c95)
(br 161
(pk 7 27 0x650ac78ee916bf80ded04e666fb0d55fd051e036db8dd5b11b6053e1af1bd1aed1efc8426e97893a6c3ad0a83e22dff1c06299bb8d1e48e088b668a83382d1ec716e53948b06b98eef7d40ec7c6a55c7432b54747745ea3747c8bd22caa0b95bbdbe5e8551594aa8fa3c84ea11b282e5510d08c7da0448e35edae67b76091fceae34e2b)
(pk 9 33 0x36d67cd2e459cb4752f22ac8d4341606a70c819b726702e7739aa8dbf68f50c7df27adaeaaf25c092fc665190725c7f739230623780fdf8f7683e0d738d3af42df42db2285fe40fff29673b34db19508de39163e3c1f5396546641e60b7196a3ce237d2304e594165f7cb985007163e3ab1eea37cd1142b34d8b3a2846ca0b190a171652347d870448cf28dc0e5f56f05dcd1e3607c852f8e01904328f23fc46c29f38f14e2030b3923e172d3d25cd5034b58ee6e347d1e0befc8f1fda943df085ce8a0b8c8db1d38e64275b2acb4b81a9237a8570695c0090f3039b782b391d638a7207cd80445035bf8c3785c97f632f3ef9cf34e303e1c19358acce0d36e3e1eccf30339c781607f2a29b6c70198c11713961fa91d25a723d237a22f339e38fe56240ae2a3322ff81dcce4171f1b61545817a86a24923f954132e05f686cdcb4ab4c271ac507cf52e038fe1)))
(br 202
(pk 6 23 0x3bd9e5ded291b3abe26d8e967458b55b8b72923d8a8457ce5090bac6e5947c8bfdcaa9751)
(br 174
(br 159
(pk 9 29 0x638f602c6a5cdd44dae6f80231baa9df728b3efa231ca25530985811c307c0629134758e293ab37287a8d9ef98a40e52febe9cda94cc7c337d010f9a7f03559675fc84c723eb4beaed1e037c9a66b86eadd630ecfc634e3d8614f60a4cf6c7ca35159e898ee9617225319c566c3a7e6fb5d6708f0e620747aab00f58496a8b7a466a0a376b97c6d542b95fcd865332908eac6062ac251f7330617731c791f0ee4b7a9f84bab7c9a9b0bb86ca3e3e170da3c6455f1988ebe202c323f8ed7391b89807291f5ee65367490eaa85e91fef85d19984844d7f752918e0705135da7065d98c2e61531910b9ba85f53f2d0118316f5edf40c3e10eb802171085e786c88f1c146eaf7347bd8b14b2ddbcef84667ad63047aee05c2c0b909dfe207f2865116a0ea62bfa3302e4c11f569fc0f01b5fdb)
(pk 9 29 0x35765d407f997d564ff3c4c6d84af2a4fcc6063515718a652977a46f4170ee9c8a41e26f846f67372d77058361911cfc2e1ec1e08f3ca0322a7e543be1de46540e0d7e857ae2817ef1b3d2fe9c4c0bb908c21e66394e8d87c8a0636d99c4d849d7f2fb04328b95263e08bd94777d31dfd42751d6ab489cb35d40443bee5015579e0d5ade65070bbafa73ad508b36cbfaaf898d5bcdf75396bbb2b4fe0782c1167adbc151561175babdcb2cdf6bb94f0c3885c30175452fa066faea2317d16eade6bdbc1b1b2ef9398e067eca0470dd62a8885c1b0f88403effbe97d1559c233473f76f67f313847850b8d8c8ddd5ebad689aae20bb297cdb0383383473cd58f92bebb8dab09e92b99f1f36daecae31b9b7e9c4a86dc7d05df7e9ed08eb1bb3c2371b5509e8d8749c617a04026da85cf1c8a7bd4197375b8d1d396a3b94e88b9edb272cfd5311f31d7646adb8dbacadfb795bde994dbe1153b21de3ee6d3ae7509abad23ef06e46d195bbcb3d4c47736d1d9f95a4893a8e4a955423205d7dce6a91bdb1dc64fa6093cd769f9ca0bf4e65b9499fec16261b272492a5da715bb99b1cdb71e7b1fb3))
(br 173
(pk 7 21 0x2ec61ddbf4e5ad2edc6fd7a2d509cd1e82d0b0f1cc712ca56ed306817a13dc7f75784c33f56bb24ffab396a359e37c75045d8282e8e837dcc3d5a0a84f769865d1f04f58ac055aaa2de9f35)
(br 181
(pk 6 29 0x79645eb06031bc0be2cb33b8565bd5877531d9cb36c2b8ebe585d64e8aef7a916d68c96552ec4b3765273de3e18d55475f2d1bab610fe0b97ddf452e0d1535)
(br 151
(pk 6 25 0xa20fa22ef8dd8e63813988d22517a2a258b32abc84a618f3fd86df3150b3dd4807c4f7b300e131cbe321aafd5dacddf018980bda7d85d617756b456a1)
(br 184
(pk 7 23 0xaf2d62d226db0ace3b93837a4e212584b1dd6b9fdb13562c84cee6ad853381d8b27732ae8bbc518f1d956c22b12725b1dce3ed1963555d627065a4ea29f488eec2c77315892c6e3fa5d420d15)
(br 187
(pk 8 39 0x718f59c31131b1b9492cc6c21fd86972a897218bf980d112f8851f7ba577ca45892963965de760ec142b9dbcc437fb66359cdb83381c482c1a52032fb0e95d1fe209e3049b8a8160f85c2a0d3611f4902c74db638a895118ea30587d4e336b3298f0ddd8a3051f05d7685771b996a97c8574bb3f1c546c1a961b269f13835125b28d95586ea835e06e089579544c1a098feb0f5441f1b89638abdc7f1ea88066e05f1ca70ad28aac568a91)
(pk 9 41 0x1b71b9463c568a820a4e36f46f778a8938ed1896aa24698a2a0a7e557bc6165ea09258ea23f91f977b6e60d398de2b77181637f07a89cdc0bca21a248804dd6a8dfc1974ae619d60c7944242e3ab282f45c776753211ff22428f7ee492705c663e61247ee4e6d9efc66de8918eeefcf36d1f7175c71ee4b7a0b828fe67bbef6dcdbb672d3aea1dfd955a1c56b8c961fc045becbec703fb8a9562dec8f70856c5a3a6f16253412a9b60de2ec9179b761cadcd5a8d7b6ddb51637be5b17bb16370c45a133bb162c58d85a3005ee78b5b6530385af555cc542d7a8fc743f835df4522b3845a5ebcaf7556f33c2b4ea2a08042e01c27bf19d47f1caa8b28fb281d05158e56ef4b97c546ef6c1ae7422de750fe37019f03fd79382e0a2ae6eaf6d053e97eb)))))))))))))
(br 106
(pk 0 0 0x0)
(br 192
(br 80
(br 156
(br 112
(pk 8 31 0x35c6b855782b890eede1b7b8de98685079cc647dacbe3788bab98c18ad99b72ad8b3f5766320d92a16fc4c5584ab271b51860c6b1ae3f1107da303ea3759a3e76b98b534ffdc7a888914ea7fd94bc1215625d6a65c59a3e5193d04551719271355a5fa4e24ce9fbdc1f7485bd98ab098d8b36ea255a5fdb186cddbcab299a84c886cec9d6349b29b0e8aeea2cbe8a60cd2556e70ab2cfce7b8f8d25b8ab365b11569fc4ef6f5162ad7d6b7f2cef415f146692fbabe45448eb6135bbd92a292a104a5195db3588b76dcf2c25b48dbd92ab28df25f6c6888aafdb1beaac4ec3bb77b619f1a17de73cb69517ccbf88779701fcd3f0ab8894c22e7f37de948a392f002797d68b8a8adf468e376948a894f6f7b9aca309516cf62c9e973b)
(pk 9 35 0x27c6e120abb2fab1af6d872988b1c364bf4fd2f2a9edcb938d19b1260b0fdb2ec9cd4dd4ead40aeb0921cd52ff70fb16348bf045cc9d66365572398155a44e725f992e8e3db479792f9e11822078b3889ca4892ab2912fc69247e17d97a5d9e1f956aa3df71c95126bc0fb5210085bcb8a79fd1d2c954ec724b848cf0aebe723b2f20bd51223ee445aa7c97721f047be9275c913d90b1823862e58b3d61d3e32040e0188b8d37c973b0db7dbb0dd5e421b2a8f89964a4c7d23cb55965f22106bdb357ea898e25ee2777f594c541b558dbc7a927bd8d15660cf7df45596e637b6f6fd69a89382b47d41f39d8e41096cb2fb47113afb60d31da88fd91acae73ba8494eefa79613423d7ebafb4bdee415303e4250d13095690841f76f553db15625d714e9aa962c73bd296eda093bdb0698cb2c735a88ad985463c78f9ecb39f1b358bacd4c67581409ad427afd7baaca58e531da8f884e1f714f))
(br 172
(br 112
(pk 9 29 0x246e7fec21b519a8bf5d97c63896b773259ac5fc7d459642ff7a46bb73970496c8247f5113103b9bda22242fd38b64131f5592fce06fd24973958b64d69f2ad44f6ec8dc926dc3fb995607f7e398c7a9d7e42dcb64544e8c15559c4ad5e0215a2b1a695db987f3fc3ee7df400fcd25a5fe5f47d4c191b97510fe0ff5e6b154f0bb012b88911e25da98a9ffcb51631a42268e7dd2763e44908e603dc49190b4bbdd2249ebb35ed0d51f124d890fee90660773048ac5c129ee77832761135dbb78512e572f08434c8dcebb47d53f976be21e25d8f6c87993cb81dcb89bb20fa5ecb1679183c4b12d56a62b715642d6222ab2fb88a89a2e48f7de900a4255b33a583421e94b86fb1aeccbc71aab3339a5e5896dc889c66257afba8a676e63f8e585fbb0d7640f1aa494d1f37de9731b6422fc3b9ad853ee9973d23ee323ff16de3999051b31eee22e973f9b729a7f59a3376cd48eaacbe8ab7a2ff9673f6455fb67b65697f1734bcfc6b1bf210c5fe6a245f28d15ddcee65f7b79a5c6bb04a7a7e5391)
(br 90
(pk 5 12 0x2edcd22da0aaf137355f12fa46222a267a9f82221363b)
(br 102
(pk 8 32 0x1d8551bcd890febb13acbbcd41ce1f50f592c55b2da6c921c6f1cd4be9fe2a6a25de1fc2dd46b4f477bd03aef8c373f05704552436eb7785055f5bfd9a9f9aaedb71d467c10adaf299425b8d2e46c540e4906f5ac69a9b68e9e5b4c836fd176edb622aabb9a8b7ac1ac8b5465316a46db8b67ef6d2f2fa55955c601daa2e492704adf8076b0477347f275ff9ede48d5b62d7fa8c6af5ec54492b2a89024afbc5a096dd1d779de128a9ea5e55da00967f68d2faca3bb1692c24f46a95e849d9a979460d7b0a20aac1a57a9b1cbe9553f2233ef66328c7f0ad7697b4747a82ab483699b6c255359aa0b7e3b055dabc56ef3d14744931f)
(pk 8 32 0x48c0813ec57d408fdf3038231fcdbde0a57f580689feab47cebbb0ec99d67cd969c2dc490a3eb119776de6dc0f3495403b2cf2ca8b649ff66f956913634cfc11a98b5248369a3a6dbe59ac2f6d2d9607955175d86b981c03c47aaeceac6df4a6c396703c150b4d851704a3beffc971065f7db45d2f50954a696758db28c6fe6426b0432fb4445d69c36426b45d9bd204e3baf1a7e4173f782bf6f4e623085ec9888a75dcf8b4f6bc445ed3e735189abda7f71b2e07a7e9784653248fe27a204607eb13394fabc63f5f5123ec8de72af2b2ced1f38eb37cc971112b126b2df6066b386fccbb8f912eb4188256c7ef0f7aeec106d208e5e23b455d108311eb0de6d67130c5feedded9a6b24887e6519ce8827bc5b5e1bbd0da721021f))))
(br 180
(pk 9 30 0x12a68f8a744f2f8d09077eea2f58eb763948f6c1fb1315579ee6184d124b258e045fbdb36cba7c0238b6b70fc4c1f2950fb4b9ab25d97b6b315583c214deb25a68faec4d3ec715054e0832e72c3764d59311124ec5a3e269f5df586a267e13e5ddbd666c71639c98ec1b3c2cf8d63822d32dc926acf76f08cda1f30c936345fbdb04bdb69869f2e18e5cd62e30547c023f58d2ca92a2cb72537641f94d5de22a34bcc58d9cb8a88a34bbe5851d3cba2e7fa2d6659825ede59154fcc3b0697b5859f963df9665ed93deb14b9e87f31d2e24f2e0805486e3e7b854f80951bb790f2ed3715d82a3eb34e64b4ceb974f949b7c4560d3f4bf9c4e185e86fcf124387cd542bb0dfb94d1f31f886f4cf726699514607c24b7f620f1e91d93dcb7a10db58e912b94fff8ff0fc4b687f325b7dd443bc3578d9a8d92c93f98e3408eb021fcd27ae708b50bfcedd9a43877f2e60a24d4edbe087c4e5404a99d9255eff357203e07a49e591ec4f13d9b0ffc7578115358a8b76de2fc6c94cb2377147c9fee519790853edd6129f04a74bd046c9e5991)
(br 202
(pk 0 0 0x0)
(br 82
(pk 0 0 0x0)
(br 190
(pk 8 30 0x47cc2f63f03e738ac389a8d3166b0cc60465f9a30f833196bb64937dd6e5d29f0c87702be73147d585b147c6f04f5a7cd8f2c04ad3eea6deec85612d406b9958238f9edc8a97c6f4f9acd57d14691b08dd42d3137b2fa3e7243fe47ccfeca5851ffb628fbd34986b2758be95aa9cc3ec26fb0e5f22a97498d1718ca5d92fa188fce5b110e2b4e20f3f6d3ff47cd4e767649ccd51586630451f74b09b3d25a7d5fce093bc0964a37b324d846919a9ffcd8b324d6596c4c60d2f9aa903eaaebc627733d1b97cd2d31fc7b6c2e72b4f6d)
(br 174
(br 133
(pk 1 0 0x27)
(br 159
(pk 8 24 0x706b3c2b9199fccd4d62585b17e8ca2ebb95d42d33d856bb6017a00aafac36e60aa1c30fbb7895c3e6a2a5f759eba58762c3f5d88c4202fb285a78e2efae1987667a03c40abb3d8f8eab37c88405dbc5b9adeda6eb22f3624f13d37d1f29aedc855670110ba4925f8e2d45629e3857d4be2afd808566e76f71a5b9a345db11566c073c95d1fbb06ed7aca163b5d1f2f809c695f48152347de8e70ba6711b38b009a6a12dc8412361881f32d76c54beedef68ef301d765fc50462285730f93)
(pk 9 27 0x6cd453a92358afa21cab2576a0d20fb206bf41297cd2f9476847a3d5f5228a8aee0d2f94ebac54b70de38be8f61fe67a4aed41feb97c95fb6428d7df6c1fb19ed4c4595cbfd21186f0f3c492bf6f31c716195127a37391b0dfb509cfb7c7c29d1a851ac70c6b16393f1a35e325751a3e257605a176fe7136985f51f8a6aea23b14be0247cdb8dd44d240ac57b8febb60ac5eb125c6f33ac4631cd6e8ef338d2dcf7c6243e4539f1acd4c51f38d47daec3baaec05ed9a6aa4be6e03fccd47b6e624d8a89a3e324f1286c8d557d266907adbe2fa3ae747c0f7494ca4926fb1855df1d6636f4e5f5c567f474be1186c5f79d04085f63e54e747cabf63f03ee2e42ab3b5d9a6a82f60224accc251accd4a80be7886fa9a31b3d247cdc2300b9718abcfb78a451a7092add4016d87c82e4bf1bc75dacdd56777b7ea12f825115d8e41e081f3207f0e1b63044ea1b13c4365436e6c3b5b81f826e01fd1c71e3e27530e408dd1f156788c4778fb17c5fa3e6aea6c905bf863b3d46cc391a3e71e6bd2b)))
(pk 9 26 0x7b7387f1879c4dbb6eca468b17ec9142a30fe912fb25860388b011b9ac6f4ffe95b8c3a8724d671d6e71f61f9a74d9dba0c4d564444585fa2ebb698607dc7b85210a3afe74f83fc8a0bd3da28d81c1a28c4582fdeddbfdf9cbe6b15414fb1c6fa62acaf4889bd9253e557a07f7b9211b46d3109497dcc6e82b2051092cc6c7453d48b9c6d0e4fb3d38f77a829f6393dcda310965148ae3462fdc9205049dcd9af6c541a6e5f17f443d8c66ecdf77495fc5670dc4587e61b97a52c77330a46a1192ef1cdf3933f0c14f7f61b4b3d518aa7c87412777955cf1f15648f0d561f846ea9652ef07ce455d16e36b90e3df0a49c6c20716e1f83e52a2defd93b7aa87f4fda6fd0da3e15b3d9718893c72a51437ae3dfbf57a24f330c028a4fc7ce04bbbc77b8fba80b9b8cbf2b))))))))
(br 156
(pk 9 33 0x14f5044d663652490a6e77c9a46dfad198f8b5c4f8e85b926cd4314e79f86d6422b5e3d427c775050f9047e099de9b2592775f63d050fe21970d9b8476a0bcc477b1ce9f1ee2e46ba48ed635d6f6c42c5857c54f559ec9d31e5c5343157f40bc65922829b87e73848a5421ecc86496393feb3ac849f478cbbdc626557a372cb169775d31c7ac55cc9dec237eacca5ac47c476b4b90d920721ebdfa8f7b06b8cc26ed37327031d71ee63b488eb2257a6dcbf47bec7aa5ce57cf87242392de6367924d43f3df31cfd87c4c8f9f2284418e10a66f51aa5c3686e7c703719f6f61cd4a6a17381a8c8f353d45c6c87678dd3f2489847b5ded98ed2f21dedb1647a195e0abe95e92ec83ec717deb38fb1e9b8933f8a3a5ef5164a87e18327b9730841f27f66a33a9ecdc0fdc3df7af7cb3d3f4f6c4aac243bb20d2ce3eef0fe077197d1707ded92b3b4dfa2ac7271aa3e8eea51d111455236fc6f8e07fd87e73a7730dc07c2badd2e2918ac73673308a858f92e415f9b90dc0a8fb08dcd8cbd0d9258e2fb17dc7b9b0322bbdd623f307dc6f66b739380e089)
(br 172
(pk 9 28 0x1fe155aa147c64c629b551a0b6b4cd61fc1b95ef0d40714be419bf5aaf066f8a9c955ec3f851b4bed3a63638a890fe0b9a1ba3d6739299460f827d8468b81f4e32f53e260ff84c71b453df1bb1ed787ae65f4910ffeef2cbd89fc8c76b3f8259761c1a07c7f6d13dd80e9e27c71500e3e0188c0347f89d2e67347cb81f190363bd9ef88461fc54494bff883ef31f6892b0dc2b4fd4358f038468b83ee6c7668aaed855e36264e424139710947bd939ef689fa89eec2b28e3f44697399248fe5a4fa731f348ac2144d2245af2f89ca8b63e2d8225dc62b7eef925fe8bb6b35f25a820a244e6e17d09e2b6a899ec7922c4eea3f9565f1b8aa3ce22522ff4b93e625d84c553908820b14b4d86373a3e0715e2971b4c49eaa274795e55b4f5ac29892431512a623b0665f47b6916ef99be27ba5c4f49d676fa2a88b918c7623eb)
(br 133
(pk 5 20 0xeb5af6c3835cfc44f14d68f8dd049e5f0fce4068f13eec37da55)
(br 176
(pk 9 27 0xcf6489741bae5dc5b13d9ca94fcb51dc91204a8f76c7589fd0144b3e3eb30db8bfce5fa918c9bcafef31c8f828352315debb391357e10e41f7ebac4b1cebaf192d1361a16983625e81fe28db9b52cdc585de32af13155d9ebace768f614a32d031763787d92d347c151e28d3fd89e81faf35f6942d5226d2101a3bce21dd650ed2771c103e5aff6dea97837fe06665c4ff530dd9ce2ab393503303c131d54ff4b8cfb03fb42a4c0fddabdd4ff049b7b59f30dde88bc4c74e127a3f91eaf5d9ea2818e4c729e723fdb7e261fc8376af229b8ecbb5f0df992e1a6bc65659b3c0fad638d5a6368f158abf7d48fe603e6e36061939cfded6659c78edd429cccff6240f98fc7bc249b7583f32f63b61c4c1f7a057c46424d63da697b3d8e6f90f1f31643a5e2b1626a1e9b26ab06888b7976af110fd221d3cd6202f1d4be991080c059615c6a3ec3a3bc459e90d90de4905e9e3597917aac3722cf76f17d22f73b4c56fd2cd986a6cffc5f7)
(br 180
(pk 8 32 0xa44ed7561fca367951b8eee348d9a871904e15799f86ef5d8dbedea85fad33530c5b93f126d7ae3a2678e29c2584d546daaf66e39ecf7f3fe7e84c7c61f6351bd17f8263d761fda64e9716f041fc29bda282917ff51b44b0d049f9c0fb0c0b07987b5eff263af132455c44a3facda6acf4780d0bcdb2e94c4e44f076a89acdd4098f35bd38c104db5498ac9b4bc51809697f8d5e9ad929facc5bf161c7a2e711fb7d1243e43967599e987d4d89fc683787b41b6a4383fcc4927a7ec58994c439e30f865308dd2264f1ba6262d8d76319ac7c643f0327e5f8119eb90298e5b96a849bfe37886e321f36e13be0fe787e18dc4b7033fcbff67b1b8ab0c6d3f39d7d47b3c8f213548ba89b172ff7)
(br 202
(pk 0 0 0x0)
(br 82
(pk 0 0 0x0)
(br 190
(pk 8 29 0x2f589aeca4f69d86ef1947c6e1de4607f62ea1baf509eb4c058fbd9aa3348b77b16fd13395dabc6e2b8407f9b1d1e8af6089242586c21387d8c031f987a43654eb47d495824144d5e361b6a4205759a8dec5bbca5ac1dcad7c12e623ff0d6bdb12ab99fe6cd6ea0bc61cc48c88584d9462ae3857c6c93d3febcff09822af567fd0827df393c7a5f755d89f9c147f6d)
(pk 9 33 0x378448fb26320d844d8708d9aeac3f88515aeb3fbf58b27a2ebb0dce2bbaf756189e6c4d8437f7ee7646e9c2ae3e4471f3a446d462ad55e863f761b5802faf67856646f1432e437861bb392331b0f1cc3de2adf5cc9dce43a09563e3dda47cbf19ec3751bdedb7dda636c92c9ec37861f948dc920fc7f133df52773955e8e74ce87410a351566fb5c5fa3d8735f7759d78e4e2f8bf71ad7278a2fb8e37b4cf5df47ddbdbf2fa3c56281466456edea60fc531f118d48568bf566b5c23748666275031d7ac2fc7bac57dc0f9bd79d63f17d7257f30dc37e3baa46727ad3054e92712493a1e9597dce392ffb97615cdd6c72747d1f861c40c51a74902c51565bb3c987153ac2eb02897562b48dcd2415bde625f8959e35a8c0f112b9a49eaec15ed946098a2ddae1f3163f15db213dcf4a362fa435c31cb168f82b4fe6d9e27a1838a731fbb7a5960fc9d38eb9545bafa6f9b014d8140d8b291262827bce522058fa2e1b6b2717e2fa2b758bf35c78c337cce7ce667af135d9cfac1ff))))))))))
(br 156
(br 190
(pk 7 22 0x3a4d955098d8e1beb08c9e9f3aebc07ea195186fd9153884444d28e18e04de11a3b310a8c36d61f2ce02370da713157ec42e48a3ea46ea4b910a70c7cb206c3e2a11abc3fa8411fb519564ee9c30d7b110bd)
(br 172
(pk 7 27 0x316fd5e91bbecd1d98d4215de9f1513bd02749b9ecc8f43e26c728cd455eb037d61fe69f8e53c3b7f6c3a13cdc45adc0276df41f249e9a4a64ef607f27f58d946f6e35797d765deb32bc978de4e6decc614697bc40bcd3f8a06352325891f52b8a9b7b271b8bf599e828634469f86d652f14f9f5)
(pk 9 35 0xd9ed8deaa55be5d78ad97c1a718f98cc38e756a31f09ef589c0ab6924774c55cc427ba2266b3dd79c7dc233a73d3f0f7f60fbd1acdb4df21164397c544d8eea4ec20d3573b31850e6b5084a5e4f47c59e1c33563bdcc65b0d987ed97c3f278c1bb25374abc769fe7923ebe738bc97c753f35612fab3c586c421fa7e61d9c88cf02bd730975f6c596cb2eb352f9ed8c4dd24f4fd221f8aa914e87b785f2c7734bce6d4be6330a7e76fc4dd455ee6decc2dc495636e2dd634beb8bcc6223c5d4a6697179384aade92f3b1a7b29f96c7ebd8ed426976425d7ce5b4fe44b3c5c50087f039396dd45b59639ae7c3601228c9b08cbe267208fd87ee62dd2f7643b522927391b73319a4b697ba58b8e9cf3f03eaa74e1964286ce4a915ac6a4bea7d3dc1f67bb2593931a45ae53109487e4f730da74fc5f8ec4d3e55a29faf5d6a3)))
(br 162
(br 120
(pk 6 23 0x167e5a5cda7e979558b04454df2c8af0537aee6ec9cb7d6b72ad22e903eaf756b70746544094c88fb)
(br 90
(pk 6 25 0x732f98c0e25bf71cba7c16e6d1d0a9f9a3c58252ee5986bc3fbf473129f2cd1d0a31a6be2ce6762fb969f991560f0287e289dc94c110fcb423)
(br 135
(pk 8 25 0x1ae0fbf433cc9ff9167cd5f30b18efdb0e6a2cf9930475edf8a539bb69214d112afd92c0f6ba6211b7d61d9492af72731fb16e91ce9cca7eb37db19d562610cdbf5b37e4fae2668ccd0f9a49c88b18c89956e611b164961dd2988380f5e1245273eddafc68b65672af2874e97b5f02075ae32126b4c4ab2c826ce95cbe1f911f6c59b3d948d951383b92dfa26eccbfa4634d6d1bda222dcedcbf1561f3a449a36939d4cb3497316cec4f8b8a2d846632d6b965d2acb733f483ca95c964edfb4ce5be454d51467a9d26a2608925bf5658d664761fd2b8a8c6915a5d488a74fcbef6537347)
(pk 8 26 0x27cd3293acefd512d8ac76e3139b132fabc092e91e61b2a4fb8dcc3e6b14eaf18d4bd95223b36e2ac5a7e08fb06fcb7b24b4714c25194ea7d564896ac9943f318b32265e66adf898a88c3987c57bd948041ee32716fa89b4f464bcab5874515d6e1dfb5bf4f819d3e1fdb1519b5a9b4dbd673de1718a3afcae9258d8abcb1d87411948aa993e68c3fae296d1556daee7399951335acd74b4ae565e1c5be3329a42201492f8ea1f48b994d38a31554aacd42229c6f4fc96ea912c97e5cd8771edb5c1d2bea1b4b28db4a4bfd20100a7c2732ac7e29359566aef248cba4a9ec1f1b6e65522d7292595615e130b59cd4674ad867685405afd629df06dc605d62b9cc2b43bcd3a7289d4c910e8461fb189))))
(br 172
(br 112
(pk 8 22 0x4fcbe759393c55c44e6d87247ce698ecd542152c5907f0d5b1383437e3ef17f6946a26b3d488665d339bcda627967677f381fe6ec9634844443ed235491a41e1af6cbd9a788b3be9de2106607964d42fd564f6fae2c62796768f94b5b1bf558c72f1d092e2d2a6350ad641a0245e916035a8efb24e0949e447a45f8e9ea84d6db92e4c5a67e3a4a946eb3db6a7adf8dbac9a4a69fc889)
(br 90
(pk 5 19 0x43c5c6329d453e532f89a7e916d3d05399b98edf07476af)
(pk 9 30 0x4d626a159dd403443f96d2ba62889d46e91158ca88a3e7ed8725c21e6ade912ab0e26079d92fd6730103cb63b132a92cd66cbe00a49ecf7d62255729f14615a622de5b3559d9a36ea244d2f0df586cdc262117e888d83c108487ceccb872fe381b73a3298842228c053f2ab8c6c64561ba583fd139acd98874f9ade9ecb602210a03a6dc1f19026a9897c6c112a8ec42c609cb950b61b37a8a7ca3653ae6a7e2ad9acedf43e10b6b0e6b31b577a62910db900bd2f81f59b2fb3da987f0515045561dfc70426d844cdd87510206c3e25c6da97a45663705653587f517783a7c035e2a5fe908965c929f9d569d4de03e554fe6102df43e65cd4c5ce25c426b0ffb3ae1c249b729f054897c4cc7156ea6ceb9f2f89f4825c65ae935bbd843fa88629f75898b6492ea0a9897d8c0aa62a9c31a5b1580bbdedd43edfb0e2aef8b539ac4925b2f81f072b70af7bdb088f50383ad24e31a5f7b2b7475dfe58764224cb66277a350889b656fa0ebd8948fa8a946ab0f4af8cd6778516cbc2dc79f1ed4c9d85bf28cc6b3796c397dce2a154f94632eb63aacd47f1ec7f759552f05af01bd68f1)))
(br 190
(pk 8 36 0x48a72cff207f6e3a469fa57067279c805398f9aef146e58252f83403427b1fd1f3e6bc75f6e347c9d5ffa616b37e9628da9b498258e630fc9e26ea4e541f9cb35ed1f27cf8ebcd5e27d62c6bb6f2aa7ee625229793c426c616d128f92d429f31fadfbceb48f87f2b23e158ff14368a4eb2146b5bb637b62e735a851f451468bcab2cabce58b75955e80f9a33711489cb8dbe83a4b1ed891b736fa233833bdaa41e504f396515635ae559eb171d)
(br 180
(pk 9 28 0x3d98bc3f6492798f95677348ce3d6267638a8edd62dd87ea7b267b8374d465500d092c274c543d5c6c339737b39602b62d98cef74fc041a6d8ac5cc7748c57d853de3e1c533a8c5187d9e2a263379c092ebce6d4913aa8cb29198766f6024b34b9cd8cf73fbbf4b2550527352db59864f841d814c6fb348d9edc4f687f710899480bd1e5a7ed1a45847f48c0f3d94ad8dcd6033e31c59e68336b38e2d313956598eb662f0d2b81353941fe62a4f75a8dce5f2a9a52f0dfefb465075634f5e5f107cbe9ab3dcc0fbbdbfe252c301c3e95c1287f47c54be727718414ee7ced1519393d31e3fe58cbd629e1919df9e022f887f7b8ab0cbf8ed5a44e7b14812f938a9c9dddea13d02c7cb66a4203e291083e9fbbd0e6a6b1692718d6796fdb053bf2f9d8b775938ab3d86df64424a914c89a9c83e3f278634eadb9653f045d90cfee3358bdb0ee459e2155008a41f212fc2a9081de3d265271b70280bbca2f28a9863113993bc3ef6fcb693517e4f33d54f6a6e9631e83bd9c3e752703bd9546731a251a5230696a9468e8de6b3ab57b7e589def11e8440ead986d1e781de927a44d89)
(pk 8 28 0xf948bf2b186e2ea52c72b4b3a8fe0dcaf9896d4c39106abcd6ef13c7a35813706d578626d1b4c22cd58ee7ee3d1efbb4c22cd54595fa39f855b8809ac9de8c6b4698b4c22c8763a7cbe6ae6eac3fa158d6b72f07f2a1cb7ea455e496fd86f91fdd4646cd6d190e2a02e60d22e79a8504de947d97d3ec706ba8281d2232d315732dc7a7c852d5614f9a9390e25ad9af9c73e6bdc05dee61f93c4d3e368a2fcab651eb5a8fdd86d184594635f37106b1c874f829abf45fb4c634be4e55614bcb6a2ef738ac7c2595b9ca335ed))))))))))))))),
(br 121
(br 145
(pk 8 19 0x9f87c656607cff33848ae6c52ab1e7bc5a8e0ca9cd12e8945f2725319457617e9cb6497de20de6f7c1c925a5977c595f4266f22b99603f12eb86337562c3803a483f85c8ef87cd5df4217f8d785883e03e0fbb6ff77a39bb9e4b2cf611931bfc755687daf76162eca78a2b976e224d1c22cf37295e0bcef30f132299314ff8d45bfecae3425ad98ea335db9fd9d2fa6d96a7ec96551876c59c67c51c39cd27fc5bbbf56652ab017b88586aa542f97eb08337785e3cc248bbce5b62c94cd420d7ebe56363c48e48e3795619625df1e7e44c0e23a2b964decb03bbd1117e5205e7967822491db5ddf2c8cc66537ef3)
(br 125
(pk 8 24 0xffc2ef87cb20cdb5ae05ec582f14a5198e63cc2d46f658f13fa66cf0339e0e3e2accff0f9854661b3f92ddf34e6a91cc93547e466cf51297f906470661fb35852b8c4467ae23e6858478fc38ff28d92474d5678ecab494117553177d9b332f964243f05fe4efbfca3510901d84171bd8db7b4c22d9ab382ddf1962c6266a3e66299aa3e462d33b666a58168e7f91d4569fa4749593de04da4711f09b14d9e360621f2fb0e631db2dfc5f0b88e640baca666bc660bbb)
(br 196
(pk 3 5 0x167262bb6a44a3)
(br 160
(pk 8 24 0x32cfd943e29998c21fcce4cda807e4c38c926573282e49b346665ef9fe546553ae7c9b12c257f6bb4fbc61ff2183359d3161dae5f265fdff5e05c6af5d768955bd7f62c25337794c7899e51275cefa3cdf526532078de681f32c6685c057196b3b280b0e2fcca012775d3310ebc4c0f35d31ef807bca65f41fe205ccb7632c59460792c0b8902f6647f1466d713579246d8c38b96c2632ce9843d3bb03e76c658bb65dad52ec5265df4ae32f29c52bd9c65bb5f4abb81e322dd67998a36ba62635fc98f2654329d717b65bfebe2802ff0b9658b5dafe03f88ca7e36d73becc7e150de652bf3)
(pk 9 27 0xc3957ff4bcd20b8ed334cea1489ab4572c99b92929e4ab6d36eef07e49999e4546576170ccae07d4601d964316ff84e3cefa3fc19c9264a8ae01cd7e90c1fff822d736a8041791e999966b8cb07c0515c3b72ba66498a07cd8c3444dfe02a3557298d9a946963ca2aed1e26368ae02fd0944903ebb03bc80bf42cff136d27fca218aaedbe1491e26db77856886628655629bfc0f73b4802a44c6564cb15c42f027207a57196afda07cdad164b737d46dfc14ec502f327136c962c4467694702a4b37d87cd196adeb38458bf068331ac781d4946710faae07cbfb258759cbe8940f523b1621bf3408070bccc8e02ccb47a3307c2b673880ccc8361a247b35fe18b0bf43f1bc5ac38103d79b4040bcd55eff8a0a945a83381cb125afec3de24520fdacb5a8ae1f0fddeb3319497d676b8eca67932198880bdbe19ddd760b21f3)))))
(br 127
(br 151
(pk 8 28 0x7791cef1243009962e2a6f0485b08ef29d1bd8b4bc1ac9508b40b4a8d21b081e882181ebb456430ecd6740a85680dcff262ecc07b9c6f151a71673cff3cce80c245ae76159bbd74160173c5aebb132f83e03669ac0f779c8970ae21a45b54cd84a21a61d332b103fce4cfe4bb3b630ebf115d45c25e4bb17c0fe87969d359f906c203a706fd2b73580d4237be48e0d396ceaae128bb0e14f961675fa5f31b752b9a9e48ba3848040cdc30f3b881787cc2bb516fcd66626477e82ebc877c43ec581666196964955c6f51430cb0e917075cb032d0dcef253b9418b7e24a18880e6e5109674086582925fa9f80b3a58c5)
(br 161
(pk 9 31 0x10bcf232dc5e2dab1ee41f0594dba2dc8604a72ca9b716cfd8b444d1f11436d5722230ae4672866dbc860fa664cd76dd733907d56f275b299ded501cc381de564a328407bb389964ce3c95478edfc9c77e0620f356040e8b4a81d1f9a039ae106583d1d74e2c5b996bd0083a1523d0b2405f57125a8d70e73157906253b14039a2438bc1e6ad0bc96c590daec20425cd7606095d964cd8f166cc33f9e8e5dfcc9f874b4c3a669a5a4a06bc985a9b88572a1e67f429793384d641aab808dd9a5ac3a3c2a59011963c976d760f87eea839d50331e78dbb16c3b253f30d097d22d2f2d35075bb8d96e8621f9648e070cb0f80e03899cf33bf091ccfc5a22ba30996f23919794398f64b2a459b643f0c40fc421f1612387ef065a076cbbb19e27769f81eea925beb24475f47818240703cd1cc1cc66f1f)
(pk 8 32 0x8669957e92542637fb08c221b95d18574ab743f146c6bf97dcf146871cb67ac957833c1f1390cbbb69a2206799867f1b35fad9099bccfd8924c5e150bc8a36b17487ce02cfc0c431505bfcc7df33c99cb2035a2cd3f10d33bbefd5d2aca6ade5a6345c161f2382ed9a7e0361430fcc79d166ba9fbf47eb083574271e41a9d1773c552516263509ac8fde478923dfe6e0de99d1ec21882550834c21d49458bfc51ad35872ecca84d6407cf23c0e6e2d4703e240855ae91d9d7f9466b778de0373bf4e43f5fc1f31a844189e61e432c0eb24ce197850cd6e7508b17f94c4fd0c32c2e79699d0250c444cec63701e8e13142ac3f2164ab61453087406710271533bc4b3d0c693735bbee66350bd)))
(br 112
(pk 9 28 0x5f7eb3a5251bfcdcb48703fa6c26ac386d7ea1b0e72ccbc827f376b50851e7498524d74da4365716989b081cd819794ccd60bb0e5dc6c6b02c2f4797ca665f55dfed735b8b081d420d95cc38f498d97cab23a84168bb8b2c787a52ef35733720d92353d613794c0e7901e07a131b8a572f90e8f69d1009544f26bb52bbaa0d371e5482ea17fb0b0e8f121932c02478ae2e8cdd994ba127913f917d328ce0cbda35796fced9bb10c0e4c43e7f3d37e32e2b9766b1af6aac6b3c8990e559a9771e4df9338aeb2bb298de57389e57607358eda22fd0c5b465486e0dc1f6ae0d0bca6ffca6d19672c6ee7f7e906bb4afa61963784c2da7a528ae6f00fbf6135122185894b503a2bbfda6290e933c23d12cb1e09839a637b2c790cd6888dc6bda8e359bf27f6128c6f7e91edad416e65bda10981f985)
(br 103
(pk 9 36 0xef37cdd1db675f20b86cf79de03cfdaeedf4efc589d34daca3238def96782edf3bd0e676ecbb88ae9b6fe630fcbbe221b085827f77cd3599fb241a85755f3d3371106d3bdee7f1beab34d246f87c27f0b85465aa1be4dbce37bfc18e101cdbde8e0cb351bcd6bb661405fbe15261b21f5a349560b946702f1f2ae0390e59267f20cc2bbba3e474ae5f351bc4741b086f73b0f78507d6715c3bca1972054d5f2c272d9d5d067b4b5570683960f5d02fdf8b9e0eecbb51a3e07daddbbaa72ff3735cda9f81aae1964cd68ae4b7f8d7c4c67232f40a28b2c915d8e3eb318e3a24b90ef2b3a41b4cd4f70a7e5a7791293f9acc933ff1572647dcb7fa384cf19f113f320b9b9ae0f1e35cc91c3d34c7dbba573581dff15c37aad7f08f1f674b4db6ee95cd63b0567b5cc6ff0f886543f1a42c03d56a2daed777fb3c4e98d0ae5ae5ce37e60a9af3a5a0f88e519cd3594ccbbddc155f0aaedbb6ff2c86be50e2dcf0ac570df0915cb2069bed47b99e81)
(br 106
(br 98
(pk 5 26 0x1b544b48e1292b34a3027935368521d766b4576ea573d30c7c4fe998cb02d0b0e6319)
(br 123
(pk 8 25 0xa3b648eee1fe99e5250fdbf64838091d15c8afde8f26439a7df1bbe7bbd68a3219e40edb6f02cb34ace6bcebe4ef88879efb7ccf3537033fe32cf2590fddfd330f9d6ee1962dd943f6eace6f93f9fe042ebc828c87e5aef80aed3649a9301c4fea3457523770572c3f31b7e61c1cb28891cd6ef9bea145759ecc1bbc5c980b3575bf37732ddf47906889be438df37a204ecd1dde5f4bb526eecda203e2224b370e433bc966ee1fa5737c0fa20d61dc443ce99d528882bc9de6a69bcb7e2fa72cde4361ca44fe6e5162fab26956f779b6889bec959b0e97be4a2cdd220a8e9ab92a2bed22eefbb77fa571959df2431af789)
(pk 8 36 0x860cd336338cb5980635b31f3592cf25f59dfa01a2bb0c7b7eb316ed2197317b9c6f7e8257c5f370a1fb7594058f5d23c25ca9298669b6b2fd779339ad94e587495fec2131e0d4cc7d7d248e2907f99531f03de0e3e844750b0e99bf22bbf4c838331f4bccdc3a8476ddb2671d28cd6d37ff10dbbbe3e2e0978542637153760df0e8b8c4328b93f88e03ef992f060452238102bbf79e4be86ef5254cd77b459ed77b3d768fb74d5426d5d3cb4d2ba2b97c65a67440306cb351d7cacca4f5b2c5dcbeff6782cff335658c4cd7492e4ffca9f99aca663e3e07710102dda4a792593063650aa54492efbf424f201ce9467)))
(br 114
(pk 0 0 0x0)
(br 196
(pk 0 0 0x0)
(br 102
(pk 6 22 0xd3fc790e3f5d67945f98d44519d3323c0aed1700838a68bed77c530fc991ea22ada523644d3131dc188f89fdb44ca72ecb07c0f1960b)
(br 88
(pk 4 13 0x9b5cf5463ca4161fb16079beda0f9cccb)
(br 98
(pk 6 26 0x2a3e2627f3903ca6da8bb9a22ba4719059bf07069ad448e791d82f20d19be4d971703d2b8289fcd4be722c59a0b737f9baed87)
(br 92
(pk 4 11 0x4766ea5871335632c160788ce5339)
(br 66
(pk 4 11 0x1a56575f2a20d69a2ba848ec2cd3985)
(br 58
(pk 7 29 0x187012acd7394dfadfb084a85d57832fbbe99895d7c041aa189e52b9baafb4f4ff8f457059874793f9767905c7dbb946ee55b5bf5da666f9e996b38ce8b5ce05fa8fe53cb5c16124328ce15218ed577fa2b9ea3c52bb32d5bd3305ac6aced761c29c6f3)
(pk 9 29 0x320228cfc4fe0b2a792ffb533ca0554e3c15762c4f20b72ef8048f2a8ae791467169347c15874919b1e65806cc32c644d15d763be61644c667e1b9b405a60722ef227f50cfd15c646593313fbe515c289b34519c7789cfc2774fea2c05668ae1689d59e7e37196431e5c9be41b6dbd18bc72f4daee43964268a44abb6f1bcfd1177d8766b7d1da3c69b6a991eec65331a6a68632d15c2615661649d02698094670a9e46e4fe138fab672ae8962672d36166828e4cbc580bf3fe34ca9a6daa2c93597c589e59a6e28ce5fcbadfab7be5336697f0e1595c5f6a2edd87614e44fe0f259668626a5abf84aea3f94156732c4d1ee6a401cdde2eddcb7f4c5d577c020115df946989b7beeaf832fa251960dca946eab7ee5824816fddf2fb772a2ba256fa5732dd91f533513f86947c95d1f5337c4fe43675bada29fee5290c48fb36eddf1d9e4659323c2c519c530a5d84f3d962ae5d2d196ef8f82b16ff058621219e6655259c0a2b9b2f6bd))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2.result
