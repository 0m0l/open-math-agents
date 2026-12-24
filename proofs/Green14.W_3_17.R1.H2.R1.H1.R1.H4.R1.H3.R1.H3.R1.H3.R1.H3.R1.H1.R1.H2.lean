import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2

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

private def cellTable : Nat := 0x1000c28002d1ec7ae00177000a28002e1e879cf4bcc7a9e5800564002a600069000e53c2f04000d4efbbc789dd3c6ee40033a001a6769d9800309d875cedbac791d580027c00324e9ba5000623a2e84003c60000f0000039ae6400444e5b950000e800049c871ce4b8d0002638ae24003d8e1b85000fe80008c004420021c6f9bd37ede1c06ece0b74739b98004f9b86de000886d9b58004f1b46cce7b650007d800174003be001d66b9ad35ed61b06ae0017c6a9a98003bc000de00098699a534ed240019cd1b446a1a1362d01d467e0015d000de800744000e4cdb35001068008119865e001fa6599580012c0042e00212649918008399063e000506398d326c619462cccb146718933ac44002da001af000ca30ac218660cc3b0500050800689805fe000de5f97d80052c00178bdaf45f179302bc40031a000e1000e02eaba4000ee000450001d8000c1705bcb8add000e32dab61725acb9ad45d96980065c0012a00138599652ceb216858e000ad000582c2b040011e001ac5795d8005e95c56cafab4589592eeac19e55e000e3001018000240044a0021a549512a6a840044ca7a9d0000c8000514c52ca6a950001b292a415451e0005a519458006f94450e00142509412aaa04002f2000b24f93d27e9e400176001e1000332729c13a4de001d90003126a9a4003ea0003900108262981324bc99a5d0007b25a9640015495a544d92980026c000f60019a4992524e9212848c9da45000f88007512047e001e44791d8004bc0008e0003f000302328c11a45c8da2c471158004c11444e0018b0007e2228811243e000e9000438004c90c42c86a150004b8003b10841c84a0c43905242824002aa000ae409018006a40036a001d23f8fd1fe7e4003007d9f4400f98003c4001387b9ed000b41ea7a0f83ce001890006b1e2784000fa001dd00005800008ec3ae0021e3a8e98008a8e839e00208398e5800818e438e0004e388e11da704003886f9bc3b8dd8005f8dc36c779b500048800618d835e000a5000911aa6a0d634c6c9a43c8d12066815633e001eb0002119a664003d065995000dc1926440038600056318c518e624002dc61985000498001e0c02fe001342f8bd1825e400182000be2e8b91765c400356001db0000f80006c0002c599642d0b1800850b02bc5a95d000248007b8ac2ac569550009b152540b629e00156298a5800594000da001e7001008000a0a027e0020a2789d8000940043200125000101324c4004584b92c268958008a40002049925000068000189023c4891c2508d8000c88c22c4d91427089142444000c84390c28885146420a420e0008d000428001f8801fc408fd000660fa3e0821ec5b8f5000b8800640781de001cf000450ea3a400348398e41d87180056c00374378dd000548007dc00080358d5000870d234400398338cc1b0650da3207018e001a1000750c2304002bc2f8bd000648003485c16c2e8b4188590f22c4000ea00058158558001485414e00080148518003c85013e000f9000a009a2604e12e00083000d8092244003042388d0006a08a2204a10e0019f000cc082204001b41f87d000b38003403c0ec1e8741083980042c002c41b86d000b006a1a40031e0016a0c831800390300bc1985d0005b8007fc0006a000260a829056144003f01384d000e404a1240036c11845000730421002c07e001470003803a0e4003640d835000530320c4000aa0002f0001502a0a4003e409824058118005240007a0002c0380d01e064000bc05814040098002880801c0b80c0780505a0203800c2b80433801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x2010010300000000000000000000000000000000, 0x40069725c04000000000000000000000000000000) ∧
    ClosedState 279 (0x2014000300000000000000000000000000000000, 0x69735c04000000000000000000000000000000) :=
⟨(br 126
(br 154
(br 156
(pk 3 5 0x129157f88d2e783cf)
(br 158
(pk 7 21 0x1eea3eb2f8f31eda0757cf5fb02b890c3f6d7bb1e7932aadf675289d847d71b5fc7b3c1e7b547acdc65fb1ec9b919dee79d5aa941fd1533ff0dab6bedeed53b5dc5b3c94944cae7b12e8ca0c479f4a5fe5df05cf25167552e76906355dcf265057d87d2a1db2e3fa2ad563b3b98e810f751337f989cc46073e90676b9c3b5b494ff0787ca2685aacf98e8139dffd725dd767)
(pk 9 32 0x1d5af2cf3cf70ae46175274dff3c1b7a88a80b0b5ec749c454eaf7632c93c76fb39feeedbecaf7ed17a9cf233287c3aaf4b54dd843c4570e22a76d511d3cc78f62e70e798fdc028a994a4cc0e317d38c02d58c95d1d3712cc652c4fee97ab69cf4315cc79af15d153988b670b9fc59016a8298d89fdf052e3697e454d781545ebee73d49cc8e63dea6663f081c866cc8ce79cdc4e7ea8da22beec7bed8c22beefa145d4a48eae2bd7c97f05ac73c64bf6843e17451150a18daf5fa89643739e29632595f333a71ec574d66c9a5ce7d0390c9ffe354a41adfb5e7d03a4ec4fe9775deafb4a1b371256395e0d9af2ea717514d093e3b2597512f497ab3bcd231e44d7349dee73fb672b90eab4da7a2dfec29388ab192ff621c8286d531038044b78259d0214b89ce8abb2e1b91c5933369d47f15e5c8e3336d7c94bbea8374f1f404ed1b41e7b)))
(br 158
(br 165
(pk 7 23 0x454f75792bb9d44607c9cf9718f042c34da6a030ede5fca58f15cdaf05c6eba6c0b8f5dcf594991e09ab34ea6d5dcd6ebfd86a456e864a3016493b01a6eb33cbeca58f147ea39e93bfc9f58f3529146ca2c835dc59ff04cc46327fae73a9f45191557cacd28faf58fedb06491d792fec74dbec97d1665539771e22b7749f40974ed)
(br 171
(pk 7 30 0x37c8eeda546efb63c16acc7f62769483c518c87d6e3bccadcc60b4e0b9dc63519864168d70c47a54b71f8d39a4a97afe0fa9aba5a62a69f29380f3b2087c76b1e6a98cdc2d74323b54a2a5112b54324b6e199daba514b4c428956d9fd72b9d6b6751463532aeb075aea57ae11dfc5729324a938d463434583ccafb495df7)
(br 177
(br 106
(pk 7 21 0x78226ffe7698529851c2f9d231c1b98ffdb15cb61da156dbdc3e31b9e2321a483f2da4e1e41dd63b3aa47298b67349c3e3aeafcf4556d9da2da36f75d6a5b0a9c7b0505a4b54370f9efcf7d9d88a91d758edba05915030ed22a5700f54fea9)
(pk 9 29 0x60b7f1cf0f7f406c8fcf5d1ec0b1f4d9e5f60a530fc34e66aeb92f820fe6bfc88ce78466aae7aba80b1bb95270d1f39a6f8cffc0b03295d18c363fd7ced1feeb24e23296c2fe11ab8280ca47683f029fc3f612b88c865216cdd51fca6e9aad60fb1a2a00f238df55151d8f61d87616769cf1f76d7581529cf6502c768183b7ffec7f792bea457c7e517b95e0dbecca4a52e7a541ec618dfc8a8370f86bec460365295d695ba2b8821e950fb1c0f653c8f2c6fb290d312cfe75b85af581e631a8f60dbb6ba4a791e740bec51eb88afaadc06c3f9eaf88a95c7c78b1b283bfc1253c87818ff4a1dbfced01aebd9e0cd905669cfc10d70bb69b0d2b9491c3f0cced03c8a818069f14dd0280de4e710e07b3846c2d55941f8d47f92c4c23b5de5d1a9d43f6121dfe525ac571a8ae769e41b1159387cca7624ea6f3fec3b48a8768d0edd9d258c3f9a9ec93758ff3b4c67d21a9dcafb2d6f9db527d759d5ea3dadd2beb))
(pk 8 24 0x3d69b738151c32fe8478f80cd63fa1e3aa914dd31e0b7f9be3f35076abf8205e8106e0ff558807854fb63d9a95fe642a3b45a96edb0b1cf265296ce4121a9a067d39e5706cfaab0ed28bbe0a0a6dfc7d07f8f3515cf223c8e329b63c76ab297d836eb8dc73dfce7dd76cb2ab1d8cb35f69252ebc9c0f190fe64a4ca9428d3679ba23c4b273c11b86ab6f1e191fb18fa3f8c87ecd7fbb63f81a2f54d673c3c4f9d84332c60fcd46393865486ad28afb829f71188aab83cb6ca31da4e8325057555980725f63d87f1ad7a620a7349d741e8a9e4cac6bac68fa3b5240cfbe3c463b40c863d8c7c90afb07))))
(br 174
(br 152
(pk 8 27 0x2fc34ee480c827929f67294582afb63c0f8544bbf80c3c860102b1613f78fe82520bfd9124ebb9a028abc7a093ff1fe93995a056e0b76d771e8b35c86a73f9a844170787cfe4d8ed9c02521aa721a4ee60982ad13ebed870fc37c78d5fe426fe431b6013bd365b75c1305856ce1f008694bfca4e357da9d3784742c611cfed50547fd9c9b0ca4c61a23dfe43f571fdbe652b8ef28ab375f672fd0e1f0dc21c9df4c7f4b0866ba0a8e0102acb1c93a97df3c21e4ebf4f00122a690e23dd70fe9cc6d74dbdea6a2c0ec27d5f8effd375baaddb1fc2a96e96a8ff17c798f20b46ec93d8775c3f1d9fdbeff293bb6e787d1c1fb1eff2ebab8b38e0f9aa45481fc7cb8c63515)
(br 173
(pk 9 26 0x8b1c5b9146f4d31ef056e6d146437658705b673275c6bf08d26c89e08081f6d7f88a90886b67fb3c10d4951e79632622d87261d9163c3f318043c9b31866011e64a9a6b935381b856245476817f49c15c1ba6ff98db54dd6d87c92471ae2643ff0dc3ec7f8202be09cdb3a1c73c70cff90991ce643938d9ffdfc1671bb6763a6e6bc93190e0ab6ad79e0d381ba3b119f5b90db557bf249feaebf7d29aa492d9d3f9e61c3f49ffc65858e1551c2a0f4583e478aceec5a11f68eda2f0402a2deb23b51fe8efb8f24b6925fc476278234025206238d26345018093cd9dfc3705a174ce0a2b8d764388d9b39e0de6c2d8e05ed83c537670d3ae632398995b623c527a6d482e0bf36443201349af21a2888458d8e11a74d9d984c6578c3593984e43bb6a3c47b461ba3e3d15)
(br 164
(pk 7 20 0x3fb198832c5b3cb92eaf1a8942a12b1c51ffc11afc74d92edf1aa4e65fb0cb2e938f0e727a2df67f2c6a3d8eebba54d5fa6ec7a5ff570594b671f405c61f4521dd22acb93c9bdf98964570d77cc53745f04df7dc9249deffc7f3c147fcaf11ecf948ed8f05efa5c63228a833beffff3ccae521d375382d7e8a1a014963915b7)
(br 176
(pk 9 23 0x789bc12794a4e6bbda7139bfc0a02ab9dafc5b5b6ff01847117f6bc6bcc8977ff042ba7fd834ae76fe791ff0e8b367c7367030342a92fd939b38b9f66bcc959cb876acdb40f1f2615d7e8230bfecf16492f36110ce5d4d3c135451b40671de4992480c6e24cb93ecff4805928e8a451b8b6315a68657a63e5f08cb915949987b7c78973f851929452afda77bfce6c265389f5e09afa71fcf7866d9c358afec7932949d8c2ac2b0e8b76d1d14066b9af0083db382c7f91c8949af053211c70edfc232e711fc6a2a00e9a2622a0245b6d9a0a9fe6a4393c1687cc69725c3f41648970f0b329fee26ce4b25d1515d1dfc92535155211737f057e0135e2bc9115c249631af52030ec474baf4c61f6101adc2ecdc78b292524cc8a6e3c13ff1af52c4dfc3f24064540b525b87e6ae7cf)
(pk 9 24 0x140885579771f1e4109406dfc7b987733d33837096655d5999b95faca5eb6ba59c1b6fb670d3d628c861bfd806c300e5db3a7807270edfc0d78fc7f339729f9e7913e6ef04a6b32b38a0f818d7a522ab81f224a0b71e0b31bfd8cb3e1e250183dcb6e294515eae7931daf0b8ae4574239f0b673322bf0814fe974567f670afb386fcf2eb1c0a471e16c238f1f263ec866bf9e31e5712ca79ee50515fec26fe13f5b14dbaa8ae7f3d60a94267f22254f3cb187f570c85eb085d874d238187dbf8f6ce010514af05fc3c3b4f293ae7f939b3837d119949107f3308af56e436f97e9e940252c606e9ff606c6bdb382c526bcc85d740db2f91c3c32c6a3ed6ca810defc7f9381e4a7d293f43e058193c06c6eb76f8cc078f37f479e0d6c0ae7a294d3fab9b3a9257ac661eb57cd7894d322539eae47e714d57b7063ab0d987d788e9f29182944a0323af6f1df0f8e6e71931edc32c639ef83f27c78ae0a3f2c6c7bc93ff)))))
(br 182
(br 135
(pk 8 27 0x1cf1d45ddfe0dc4fc659455237e3a0dbe21858867dbf0ea6767783aa35cdf62942fdd4b3aa9b9293ee7af8d5c2df219ae9bb1ce35d0bb8eeacd8e0b52314a193b27d7e2cf821f20930c4ce3c0e71944943ee257c8cdf6d16d8597a8a52fada313146431bc96591bd88cea8d559937e094482c70fb676f8d1fe170386e1fef8967108db54e0fa915c34b2df5d398eddb0b83c14865173caf6cfaa41e3d8ed631a2caf07a2b1c16d9d4d5fb9c0e4163dbe3b3fe0f4084d7514343e6f19896139640ebf059294464e26d57eeb)
(br 145
(pk 6 21 0x9ca82ca628853552e3c4b6ce7102db4c43b1a35fbc6d7931eca73d642602139b290daa691c870f2c98fdf008dea4a6b2b675fbfca08a20a62010d6ce5243058967173)
(br 125
(pk 8 28 0xaccde1337c4f0dcff34b79f75471b7c97fc9a2ab392ae7f854df3d8af7e6cd5475d5c95b55fa6ed9a297ed111928de0b514943f576d4277ec91249cce2c8cfef86e4d0cfb5fb4514f63fc9999fefa35f049b7c8e04f25f95594426469b93c667573b6a77abe497d1a933a55f8f78f0270e64f1f25ef57db394e38643fd0f7d59986be590de48d5773bdb53fdf57ed9dd6493552b9c02bac9e3511afd5f3e94d3a6c830b21f07933ef827d6c72ebaf9746e33566bf6aa9ca5ac26fc12526013288e1edf627f8ea49ff7dab9de431190ea74db1c7562552c8cbe08d4636b2edd64b37d36fb1abfcc41ec792e81)
(pk 8 31 0x12495db0d0f93d7476656ce01292c81d5f6811ec860f1be64a4fa3d88aba41639bc343f247dabb68de6d437bdb40ee05b382d3e8a3611ab1ef918f1f36d7c3215315f873c79ec11ffd5ca47b4a4dff90b931b46ed2bb8d46643964fa071b50def02cf67325776b4098ffe7f89df6c29e141064abc18ae692c90c66353eb2cef527bfc7b68103b5c6d05cda940e62d025941bfd445701bab90d4b7397b611abedb4e675cc945fe14ff595388cfa4ae2452968111b7dfe43964af9b4154efb35e4944514a13b186fb1e0b924c46a76814195f712d9241051ffcf94a85c020b8d02e3989540d6f1f15c2a4c26d71ed45ff313ea6e551185d2a6bac871574d9660c26439a8df2b93430833e52a4d5c3e8b129921b7c8709d8c836d28f8236dd63dec64b))))
(br 194
(br 164
(pk 8 28 0x1bee222f16aabe8a8bac67d1f115e363ab30d62c6321d398e6ab5f4b04550f9e23f047828b73ef9f528454ae864a7608d156a8b6f04fe3b2892c289cf3eb51bfac727d4ee74357c7d4aa5a2c6bfaa6eeb043513d6ebe78a373abe6cf55e0809cf2188c3545805ea62c7051137905be8aaad4fd22a9893eab53b9c468b75c02bafec4a4f88cfa4571e39ee2d555abe4fa9c71431c64e6fa5739aa021b0ae8a8a7badaf31989c6284ad78977e3eac9f6c783874dd35a6e6f10d8c77b5cf26c8d6e7a902f9dab8febbc6e262bf5d68a013b462d5256ce59115514f)
(br 176
(pk 9 39 0x98ed3fa3bedef4583db381f8607ef91404fac0624e4d151146f8ff04d9d3e61da11648c7133115a73c15109a4e01079458f77826e35907b1b3e0f9daac783770296446d1dc60f056f1d85db3aacc64cbbdfa1323115033c1376bc5a8c9ea7d51ab7719df87fa2cb55771b93558f337019777f416a71abe84d29cf0dfaad9cc6233b4fea6e033283c9416417bc3e3552389ffa4c3e23e3dc65ea54593eece1fb7d7e4a9bba83f8370a22f5e0b39fb393142550372f820dc7ada2b97c1716187ef6aebd7e9cf6849bbeb3a93c94a3240ba6e61f6731a487c94ca4ebe13491d84e6e7307aac46a763c6a4a410f9ae51619f79cafbc16a87695249e032584b131da6b83874ece00bff3d9dc51e71a83aca416939cf0a8168a9249629bb8a4521797cbf6b832171ab35a1134739e02d0ab34165e9fcd5243fc319a7f745afd67fa7d6e71db3eab63d7e928460786513a5a149046036840dddcfac22e2fe9d77c4a8882d36326524f027031499fcfe865d52738d155387e7d6df618ddaf)
(br 152
(pk 9 32 0x3e0a7168955ebdd2c3bb2431da7911804ca05637d8ffcf047243c1139f483d4b73c8aab927670fe14020f73c1b0b267d8ed23b3e0d90dcf22a7782a353308eaefb76da26c964867682d2506ba5e87c998f6bc2f815cfa58768384d8c570149d4e233ed7c0b0faeb2ba95f87d03a9c4692ceeb2a24f08634f3c2e5247576a2a056e9d4166b9bc732b95e7d0b675e81bbb9a8c8dce2b91cbd7f21ced115669d83b7c1fb39e48ef2eddc3ac0f7ddd66ce6682d6887c8a8888add0dd8ccdfb20d5e164ed6ce570b1c43d567d8b6d9e4907db290366b9c5e0995b3bed2d418882c3e43739fc8879a705245ce78af7d8ed0bdd4715e9a20a6d9ac2630b83b53644707ec6a794715ca32bf9f2963d7428ae1da63414182c3ede4c21a2a053b42724a40c5d657266f29116a32ce5083ec60a6ba9df60349511442303cfe1fece0361e168b3d7c9d5611d348ec78af0fd5c75f5e78c6a4433d69caeab2935c8816ba579223b7b5e1a4fe82e8ee20b463cd7bc4547ce7a1c7fa7faf8aff60bdd673d5b1e031bc38f3dadb519198f6843b64e18779aeab21fb422b273f86e46591aaeb7db1ea74f08ae3cf04283ef853cf28a487c064b)
(br 180
(br 155
(pk 9 25 0x5d6432c9779b5348e63deb24d1e6f0576c025a889e4198bd38dde6cacdc6c60a49d9c34d592c53aff6ae5d1973929bbd8b60a1ad9e5242c9b367c26f15ccd4b2eb1bb6a41bf4abb67559eebc1be12c93c5229c2af97bd115cdda6141abe97cfa61c706e752cb1c868a9c54b2c62c817271e290af5747e318fc43323ba520c943705b5c23b7b6763a4e39fd82c49f0e3cfba58df7711d28661ba957cc636752476bf3f54821d82fb78577499c223a95dcd2433cbb63f8b8de14834541773c576f191dbc4e09fdcc6139a492b3473f0c1b8121a9673dfcc9e482bd127c21dab948fe14f24176f6715c954b5dce60a6f0be3c173f9cf10dfcae2f9fd7382bb652796137b189f4967cd24173c14e71737858c7cdbec823fb19e457a912fb9d97d8f3df06473f93b9cf9f777c4708fc663571f68e0aeba6e590bae9fcc9f72739f4b1bc3711e0d04df38998aeec9bc371c58c0e592850e055d726d8d8f765cc6b9bc62a8e793fad46074332f8ae4386ec39bf7d153763cf37708aa3baec752cc6175d7d8c6fe794dd8f5ec57866e9e42e9575d370b114deae2ed76495ebc662baf61bd5f9e31bc9cfa59061724df318febdb45f69b9fd3c965c60a0b45d9fc1)
(br 173
(pk 9 26 0x249af119243e2332a4f8f2183ac3b5a91d4dd23b82d1e614548343534a6ece285de23a7f9e63c0c6bd44af8588b6bde0bf86ca38c7c188eaefb07f6715d48af4be78e7e3c0c6cfe0a2a51e31eb20d8e3776492765241ece7f8a31fe0b5ca3c9386e8abc10f9fd14860a22ad7b19e08af244fb67e79de6f918dea447330c858d7b29f6c66fa2a511ad83e73e487f92755715d153b2aa0b07d488c1f5137681f0a0dbedc65222f82fb5faabe9115230cf3658f3e80c173622a9b35fe22490d842995b39158c57f149cfa510f94bc99f418df0be09b2ab31e535b39bc8e1506ecc924b1efa233ecfe865131e7156bc97dc6df78293b1873782d9c16b7aae5e8e7271bd743b338f29a6f0a61a588e3e782ca2b80bec509cd8c571c7c1591bcc6a79e0514d35d7119f527008583b57053ab7cf071e52730cf28936e30086e7d55944d7867b190c168a9cf07889f5b39e48ab09fca25207ffa6f83b57d5c86e0597d74179e7f199cf1dece2b911d757fb08fcf6515d49be52a237dae3b051aefe3345143258c6b85a5)
(pk 8 21 0x3678aaec3bb2523b7db8131e35e9409db3c1f826cfed39f3c7325cbeba6a33dbcf2503904cc447f0cfc107b1e6f1828e0735ee317a94298f35e0632ff3c574a0a167d98c1e3b2081d0c3273d5c0b0a63c88dec6077d8dcd9c8241ab889d9fb28f6319abe23295d60773b88372b98f0dcc614866bca476f2104de14af16c95f60b0b837835d3c174bfaeb06ec65d6118fba40b8f3ed2897c1292a054d3fb7893abc9f253048e7fbbcf00d8f07df)))
(pk 8 26 0x6bc73cd78c1c7bfa0d84b75749e6482a4be59145ea8a86bdfd057c10eb25ce460a7f4de63534d788616c96ce22170dc6f7f05497de089cc7815d5e0bd494a447a582a4559dc0c7827f79e078544673dd497d3661d151d9e0b19de515d64ae2071c48663c4e77bdef15d6074f1a85ed8cbafb31f3c0ffc174ab9cf4a74b780d90e5ed549faa73c0c750bdb4a5f7156191853cf3a9eb2195c07ce25331fe9d877758e77f3fa75927699a7824f63dce7f21c93181cf2354d95c4b22a3fbe8a7d)))))
(br 114
(pk 8 22 0xd7df1ec6f032500a036cfbe4f3e6c9444b1153ec99643d6d2fefb8a9cdabfd53571cfb06edb59815b386e2db3ebac46c7929277c4e018f66bfa8473b41fd521ca21eefc3b76714faaeb256cc4b53b0c2a0ec4f1eecbec76b7db3995eb2e2673b25e498c7b7d9f614927699536d5d021da4bab98dbe77b544703637496d03c9b6f0543729119b42c6b86e0a8f8791c0ec7804ef4dd9f057489816a5b398c376fa2a31e1ea23f9c6ae4ba8a511515e5c96368964b40915bf32b1)
(pk 9 30 0x22ad6263b310bb40b547b37c455ac164d931d87e768df3892a9490fc76ed83cc5f58bae67650ed22ac61da63790edd9c1afb6b309e3807d8f7c96071eca735cb8156d388d23707b6d793571c6b2eb9b0ed9393340ca80b77c6a2e37d154b9be9b9ae97266a9ece2870db4eca0aed616b7cca7d635f525daa3d85c0e2649c373b5ea6d49055880a496d62d9cca3689b1815279e03c2cf67a85dcc8653b5d66fe028db64a6c4c1522a652bbf89c6d131da45427c79a04684454a399c6662a25df25d74d66a7912f33e3cd535a4beb0dc970a9b47b0d5c43da9c99df589c4c6a87948da348ab0c477d66b681c7128371ced0ed4b9346c166d78abaeb63a29bed501aeaeb52ed8aec6bf6cd4e7d03bd48a7b1b427aac73eb66a703afd15ea3dbc9aa3e130f6a4ead980d4ef5e789612f4084f361da4b85a29e47b494592ab31150f1c4fadb44bab92cbf51125c44b59fcf185143eae0ac66cc6671846870a82d143ea49705c78f56d22a258dcacd8f22a7acc60a929b443b9b5514c772886e4d8b78cd3b5160f288961383b46fcf681fb)))))))
(br 146
(br 114
(br 145
(br 170
(pk 8 24 0xd13786a0b264f3890e56c27c611fa819eda710717759f54c30f4b8bf52e5cef7a8d72b6151db8f31e1871eda9ccab7e56ceb8ca414af07b57dc3e0128aeee367da274e6c27121def2794f7e36ab663078dc36d38ec0e73137b8e56b058d7ee07290dcde7649c653b5aeec6759e6f290786ef705f0209b1ea7197190ecfb098d772795b3646e24926d4a5392831f3d382db4b2939cd2ef71db1fa333e35df)
(br 172
(pk 8 31 0x248ff34fbb3e7f9a9fd37b193c230d8747c92e630c956e4ffa7c66f683677a9ce2697a9649e25dab66553788d4d4b8dab1b68dad6e9cd04d2d58ff3ffdd5671630cc8c4a15d336368d5eeffbb925f43af71a839245ecd47254b26daa6ca25909ab624a78389ea63dcedb6097d5dcfea9c4b2ed99971e3ea4a1c8bd513c17b471ae7c3a176aa786ef52639a19a40a3e27bea9c3ada7f89ddc353eaadfed567c946d5efde2f64b8f1fe94fa92a738996770e86ce91aa1ced)
(pk 9 29 0x1a80f0d71e63d5b45cbbf582a6f3186101e34e9a9f48d2414af638495b256d15b309aaeec73185c0ed64c923721c02a553e8065c4ac7b8103c968c24d61b9327e7c2c9af6d4b95b714ddfe3fc9f65a49644d68e3c24fa072788cef2a8044bab0bd0e1c91c724ecd7702350c2ff6b666941b3b2536e049e4d9a819acb5e4fcbe7ac928759490fbde4f3e5db2f447ae85cf58d5ae2ad1eee7fa906736adb181c7faadaf0b3fe4f21d5693df8fe4b2ba1da1cc66f7847d5fab62ffff4407f4a52ee5c30d3c55266a8d74cd32635ad999d081dfad9de4e3c56c480963296770b1cbd186c63a3b4a3ecdc2f81c6856c4dab65935eaa93a67079255e7dc7bf59294869fcc7a30ff1755964adbb29bc782a31ffec6c774b4434a41e436b18c6b0d3adbee1286b1bdf545ecd476d1192bc3726435f9f53773aad9f6386b764384a49677f9ccd50d4a56d8f039da3fecc15b3b4b2e96883cffae22d2a8d8eb5b5342eda7fa7)))
(br 155
(br 171
(pk 8 31 0x530b21bdd06e35e5257a89fabe6696cc5553ef9be2e1de3855df4dcccd51e92f82c6a6addde6929b86bcac434e70ee68669e23cce578663e2787f7c6687d3c48334f622bf36160586aab1f1b856e6c37c72ee17f31fc6a638518e687ce84176906ed71ae7b059f66bef876349aacf31dae74334a1475fc30c4ec25f6bb9f2e96386e0531bb2bac3f1b2b67bee86a56ce8d26c2c797aa5a9a73abdfe451aee41ba57318c68b6f2efd81bbf27337b27bd86920759e93b55be579d337460d5303e3429cf760d521d9501cdef5f3093163e56cc6a5acf765ef1b967bf8d47ce8e13098df1c057d4f4f3176b)
(br 165
(pk 7 25 0xd5760a5def81d25b301c1589a468e7ca6bebf35cb235be93c1c6ed7bd82a74d5933e4a3627b105fcc351641eeb13c48349aaeb6f551560f8e55b1def27b449fe70c84829ccd70f8bdab9f5a8c60c9346fcfbaf8abbac1f1e2a8f581c9e552382a3274c4af097db1c07cfb9c8c2a8b63b45b9876cf9cf1e66893f91b0be24c736d475caf5b146cf8044ff33d)
(pk 9 27 0xd51b3e649ee95b036d6922969047e75f0d0d4afea30cf7759eafa1af9cccf327a57f89e1a9deff2b7d2d519ef874ef9ab168839657e7adffadf23a5ad18fa1188efb9f03b04bac4bc45dd823460f383a0e5d77ff60a977048dd517fe6e215e2367c0b072b7e67acfebb9a2df17239a4661a3d6fa3d6712a9ff9d766a24b046af1ff3fc2cc9f0e919debb55b8103e7da319849fe155fb9d28351b81c661a4ac4f55f814a3cfcaeb633e3c5dc0867e6dac1d97ccfe8de23518a31916f1ef15df9c3a2d9652527294a905758581662f53d6bb5fb5586e73fc169b295fb55acbbac9047c46c28e97583b5468d5748d4b5f1770763cad9cc766f1986f8e1eff112bc7fc2be6b460b63fec52126fbac306eb3a3348cfa3e38bbb4d77c1f1bb1cc40ebf4f19b36170adb1a39efed8810be39cced1a4e096f05d041bc91d9bf84af9846e395ebac8b2b6a40a16612d924cfaae3cf333fbeafaedaa6325fb3d93)))
(br 105
(br 159
(pk 7 21 0x8b53a7d961ac263e5cf7739fd0b31579ce3623ee7c598dbfc984eec73afd13f76a306c877f0dc132cfb9448771b0b598f1dfa1921d2ae9cd4ab2cbb23b359fd84a54b06f25b353b2def6d04d2f250c3fc9f50b2ab25c79fdef16c34a52f36165254b21d9e23836354d88f7f7bd4ecb21d8c63471d8caec2ef7558f5acbfc16521661bc926f53690eda96753ea98f3d)
(br 119
(pk 8 24 0x970ef334f5ddb30dcf749df1ebd492d6af9561d7bb9cd46d6e35358e2bbd6afa542437922cbbc0399b11f65c2bc9358b63b07b1cef411f544494f92a849925be7b0827427cc79fbb7d760155adfba4a38bd0b1acebcc7b264f26ddb2c8db209d937d9052ac709279bdebddb79847de9d7288f058eca6cef163a4d68ebb2c82db353bcdde6f475361f299901b07d251c7b5d8c937a8769ea8101dcfe967f98786f930953a392b1b6894fa6dcb)
(pk 9 31 0xf704945760ab9cc498ed8d886ecbe8e4912d9b1d7731fa4409aa633a1d5965948626ae3a49aa749f2f424988ce34f108ec64d964a134b1df3ac638e87bf8823b578f192cb292cf988e1adf9b6d37d16cbff0ecdae05bd2088f3e83c9dd160df7b1f088e35559259ac103fcd859dd5f6b1f65106cfb373f8b0293564f9709a4aac7c45ef8f4c5e6e77bb0b981c035b58de65220755963a57abe7103887357a59607389666e36b55c6e53b2080e1ad6253de7612cfa2c9ef316c765cd57d03981d8fb84b3ef1267167718c6e314af557c3bf30ecd54fef875eed615e823afa2bc25aa86459ac9e8d81c2441a338ee5e4823eab19adde3186724fe84abebbb661b89e1d4aa68d48efbef54a9887cd60bff035aa52daf3379fd84fa0821a4a6fc32ce49cc3e1e368da76f31d7f9ace297039f4f38b9b5703a1d13ccfddb30dd97d2d7ab7cf36b05b1cde521e27be89a79e13bc79b1964a5d3aa1a8d3cd2834f69b6d39917fe07a7)))
(br 95
(br 165
(pk 8 26 0x252635a7cdacb5d86a7c5d9f350f9f54e43817dafe912d767f29d3d5f34b78dfe653b28daa7072181a945b2b61d83986af45948763e6f69603b68343f2a378a2959f34805ee1e13369c12bc025706cabd637dd8fee705b3e0136aecc5597c3ea721cd39dcd64a9bfce480726556d4b3b9cca4f17e4c176bf8c86a7253175b3dd2acd11676c40ff3fb0d7906fc7d6d79cd8356bcda56cf426652b60f36ef8e63b1cd5b118dabbe513c74259c92ee1524e7c639dc1fa7659767a2e8c545c6d190fa96413995d9a2dfbe1a49ebf319f172ca9c16352bb9d273e88ca6ba471cccce7bb6b18aed2597c9e7ac51f753a50c4d76639bcc46f77af25df0da531da48fbb2b3c1f0b3929dd165fb4494eb66bd7516e6df8f)
(br 170
(pk 7 28 0x3dd7721d67b6a4f1eb8caee7bf03a4e953f9bcc6432ee0b95b27a4ee7e5669bdd96d2cfbacc7a9e1857e5d538e49eb05c7f632981c4c07c7a49c77580ead95c2b7f77417439bdac9bdf06bb3cb327702ed60e16378c9246d070b318dc167ee0b7a93ce67ac4692d503a5)
(pk 9 34 0x17edfa9a6b9670395dce126a8ccd7adfadff24c4f70a8bdfb369fec54fe863626a6f186fef7b2caddd836be7ba7877b330d7476cb3d3b2fa4916d9982a7ac6a6df73e8f4debbc79ee63ea3682a7b9ae5f0517ff73dc9f35df0f48daa01a6bf190dfeaa59749acc1491573e0b6bc9e0b9d22ab7846b26a35f3b55b419c26d29c738c176f67c4f1ab695e540ca94878c60ed25af3152965f38fdecfa75ba5fe1f2ee637498aae949b55d766bc3ee2679abfda8d97c9e6b67c37bac37b5aeb3546d7c6dfb1864ab609f3fb04c6f7abe1f35a2dbf7c2b62330949cd9f23bbfc8eaebf19923568aed5f3e92589952a9b7d83867c6bdc9eafb5425befd66fff9ef6e6151bd724a22b919b47b9dfd8adcd924920b77cc55f24b5e4dd44cdd51443c1a46497acda52c6382d535ccd472bc63734d98776521baf3b4a8d1717666df1a9b5bd2837e7c6a33bec753483b86e62e535e277e759e0b52cbbfb868b70eecc3af986a5b5846ca1dcd8c462de153dc464ee0ce6b9eb67d2529be92bb718d7ddcfa4dd7cca1f0dffc71e683e2e322d9295b28afc4f231af0b73c793)))
(pk 9 32 0x99c4d56ff639bc7a4109deebc2f705787c1f2e07c78a775a67098918f974aff923cc99c7d84e6df2eb6bc79b22680412ca7bd0cef7f9c69cf39b1f2267b194961898643f72be48986333ff0084a6c4b96d521d776cdd249fd6cb1efff8628cf7170ffbf7dcd40e492589ee23e75412daf3316cd294cd21f20aee43ef87a132a84f929db15709702df53bb32e59ea71b65dad8e1dbc4971f63abe4aff03bb2a712cda61e176eeb2eb3694d9692c76cc663d3581cf65d6cafe0638f1a9421adf3596c7a4b2e494f12ce2f727d7e4361368f66fb1bfdaabadf4378ff0963bf989fd05b3e949f92355ddb31190437358c392a7c7bb65263d9434979b08cc4f433f56ab5e186da39937181dee2daeb4ce01ef589e33c2e19fbb1848f7ffdf4a7b8f7272995ecb63835f1b1ed8c022db0b1e49247c636b7f248f612827b9afec638f066e1e3eea3668daf45b6616d883c8e2ecaf8f9d67f2139213df6584dbe4336f9afc0f7db58a2a4175f94dd945b1cc59a734ab8d4e9252823cc4c519249bb7b96dbe4f8f4dabf458f84cb99a355b)))))
(br 174
(br 159
(br 125
(pk 8 30 0x4711dfeae4db7af78fdfc3b86266f64b2f99bd7334b63f878048e05968ec4dab6c62db333d25b77175164d4e0abae3b1d66e3c1eb19f486f53489b558fd19918cbb8f9389214168b641346ad84ba3630fce6011705c7b143f87b28741ad2d1b61bf9eb009ace6411d9baf328d6ae2be2b469385d478b7966585d143f16c1e5db298a9c6bc78ff27a6874bb8fc705c9548ae19cb6382aab0b87eba4132e2895c6a4574315664c47aa74ddef20948d43396ad8573d6b05c64945d32477399a2b0ca27d22a090c2997aa4502abb1cadb1ee792456553)
(pk 9 29 0x17e6d1c1124b568b4ce11ec46da77f9ad5b6199a4aae31c20d1aead9d1c10f157966b8a65a19c68706a900de58ca69718c25a5c5b7f9d2abe84e205066259d7b528489469cac41e059757064281f856338213c2a6b2ceba99ada356c123d797b7faec1e4cb38565bc8ad986141a0ac631a51d818aecb0d8a12b09d5fa8d836436d4da010ee1c12f34e29a915dc60d984e90ca6ff2921cc659c4d49c2ebf63a9c1fab6034192539e8634bdd1d70ce48e9b57e2f865ea4ec223ab9e4bb89a5cbb3a3669cff9202bd74a3b2eee9ce257193054a65da9d64cd56ccc92bac66431dd2bbd609cb8d5ac4a5323e58ceebb904ad97aeb94d36cbee04f215974d0da92472e9335e198da376c6356c3c26d19a3e73692c509c78c79371ba4ae1f86b2ca4252e5353b28f78ae15f4234f583a358fd730f48aea42e65d5))
(br 123
(br 113
(pk 7 21 0x144b61aa72ebf20be127bcc5ef94bdfe269c13e44095ec2f36588f7285ce9769ae30e7abb1e070dbb7e0bee7e3bde12b44ded164100f3c5b0d8d9ac261a939043a8e017bd4d0fd7ec26b296d)
(br 102
(pk 7 24 0x289c40cf25aa675d9557e25263a75b16d8e9703b082be68a321c1e6309ba0a1de51340ce69d16c0e6f647389498b1c24f21d0ac20637b31bf81352068324253cc929bb693bde1f192ab2c151a81c1eeb8b6c74bb0c6c1832e07019491e4aadac09334c9da70e92d32737af4a06cb2b9487cf24b675a3636e1d33874338c6d64138a9d840e03b8b6979b)
(br 78
(pk 8 29 0x184af36e79cd77b3d24c6fc97cda64e8e79955cdc32fe5ff025ba2e9d33bb273f0e01e8cbf77b957e4a33539de177bd27e7a674dc7a07219b58e129375db15c286696416f9e62da9dcf6a31d7293c4791c20c90a5b8915c82c776cbd0cbe8eb0b9417470937d6ee73652ef31dd78cd16166c190f9bddd6d00c033a2d91c9a1ab0e77b46f375ddb73dcf1e3ea9d8ed14bb9e3ad65d1f832af68c3fcb07d0a570fc97912a9)
(pk 9 31 0x1404a5c78bd76ff32c38df019ada3c7be9d7a712c0212d268dcb5a34cea81573092c025264d60f3983f75c262e143e4da5a68c988f4e8b0b8058cb76fea31ce94bf9e68d3c550b65b854c84829cf1f9afcc4a4f8b6511ea671787c0e12c3948960b2e00667345b611303b0e86198987ddb2bafd3761078bcaa53b191c24d707f466b0fc9b036d073c7990bdfec6574ce524b85358e63f07e2433e673d3e48c6e7a08e7ab9b524ff2c64926f32f55decdec2feb91d76c673a00c3e75847aed924283d4b5ddc0b4629d33a4a6e4ce14267528c265caab4b4f9764e0baf7e1f61cab7d2feee53e8c1f8781e7a6173e78ae2492821793c9228bd49e715db6a2595c5e55b6a50f8969f7c4afabf29f4655ddcc5e62e999f223c5e7d1d053d00def1fb8d8c631d6b18de5fc1714e018bd8ccd9dc0252071d3f8d4f33d2670f09ba03bc9778165f35c9c73dadc64a2f3cd8f2c615775d4e0f52d2702e594b1f4d0bbcf369c12d584869d657a2c752429cf1f0786746792ed348261a5848fee66b29c7))))
(br 119
(br 116
(pk 6 24 0x2360761702f532df82aee927d30f3d766929f464b1433322fcc9d9366b47530c9787cc6ff)
(br 78
(pk 8 35 0x1752d3ad3720b9d15b52ee1dc6793e9de571b68b1aa674dbcca717b68069f76d2705ce56d5d019f4e8179ec2539f5be9380d4b65155fadbd7bc76c28b73ccaa7bf16eca0a5d970a9749719954156b2481b0afc0bcf472e82aed5617c90ed381dbe034a3680d89171c2dce82a99ce85774d91c0c65f619a576553a57a2a5c62730329e5a4bd596e3b24c3ecdf9769753a549c1ddf9b495de2fc2a6617a06ba5e1ae952e93be644911efc0c9577639b29724a789)
(br 69
(pk 6 23 0x6d8b724746debbfc0636d4b49cba3bef25e6c17c936e11b71c9b3b02fc2063ae6646b8b209758c3224c73158aeda9a65)
(br 96
(pk 8 26 0x1cf1b58ea731f9e11ec68ea8101dcdfeb9cfd1bcd84368bc525cb63eafd2e060482a9e96070be52ffcc65745920529cb2068e077bdd77887ce6ed8b6c2c70be23f3c0b14c3f6bf0b624ca2f9a1b429ff257e8b52ce6bd01c05176fad6cb2f54b8cf34cd0ab9cca03b9b4bd540978f7b188f2bde64dafc0d140e126d7dc9c5fcb944920569cccfa490a49b726c0a4f7c96b46aed52d3e5fb98241cb78a677f334630d666c0e7d4b40ce94b4515dcb85eee5fa73e5c2725a8c7c7be6c17c0c258c5e91d7e1293b466301d6f15b44905734cd36cddeabbbfc14bcc8c39a6d09f991d676bb4937b23bae7de3a9a23dca73375e135e85d7799b514264e6b329d)
(pk 9 32 0x4a019a2db7268ede8b6d4e66c5ce2385a2796db51788f0cf98519dcaa1547aedbe6bbfd4deb9e648733a2f238ef1c02e9f0b254e6b4d8ec5b30e1e498d9ae798b04e4ab89b17bf0e7259a0a8d4ef5fbccf6a4b6a74228119b358e51398e6546754ebd00e6700db50bd5f092e7d13124eb1d7eadc5ee70546a2699cbd57def0a1d57692081d2c8ce5c956e4f6f91cef0ea6c76ab0d51cd9261362a1d1f11d6f8e1d5e8bc290585b44b88f56b73e86919addb5acef25cec8712f76b7df52c2bfc5b73c06c2bf1d70a0aaac268e4fbda77b9ebf018b645b997f84c8beee16cdae1938df459be9214da690fd2f1724af41695c47927ebbcd8c669563b26c77f9cd1614c38ed5643bda27e65e88eae2bdfb09052716fec579251d85cf764968788f8e2fe041fa8e2df6cfb65)))))
(br 111
(br 171
(pk 8 21 0x64760f795240a1f5fbde9e435d9cb6e33d5349046a6a930e8f582b0e92e97a96754c46a343af107bde6b8d4647a1d074dcb98d5935dbd57e6a2cb04352f2ce3d01daef137d14036e788eeab0bccbb164ffb30d87728e8166cb575ca63b4a17965256da2c6b9d34aee5d259d7e54b5e64f6312795ebd16432bd2e6a85463f13cdae2f1d0bcfd25c9645178f52e6a072ea57f)
(pk 9 37 0xdf3bc51bd44dcae757c9df9e281789ccf5bfb4633bacfbcd6e1f8b63fdd72d58eac25147631fd9cf1ae17ff8c607135d8cc8f375bdd0bac7bf2d18d33a6e7626ec6ef320cbecc3ffcf0f292972e7eb2edff371dadd560cf7e0152ffb74bcca44fdf8b2295635869a5fe596e0556e743a5ea62670fc2d70ce9917a76618798a8ff2d381e51766eab0b7ca1dbf1da2d4cf2521feea3975845b0795e07bfb55cf7307e617fcb015e2fe8230bfb58aa1312ce8bc7c1dbf89428972c5e22ccf3da3630f1c3badf1335d34417f9acb73a4b14137318eaca5caa6bc4a6c419a754c5b1f865fc3a73c38ff2e29b152dd047f632ea5f81315769a44d97c27be2403dd4b988b67f0e86528124c9429fcece23c65d042594d85ac262f5fadc861e1dea80ebb146c9))
(pk 8 31 0x1909a3fda4e054ac234553b3d619e3ec6bd5a12bdbe4ba782ef1f30370c06c54792f167bd48bc25d73f802cdbfb68bc4b46c027bc3b4bf6098d17b2c023386457312dd458e7cf0fbba6549cf0f06b2936062adfb180b85fb51e8b0187e4f799ef52938bcb50975cffd2167e1855dc72cf1861fadc28bb091dbe2f1ebcd160dc7292084bae7fa68051763a4ea6997edd71ea28489a3dff6343e7f2d45bb282fe6128a253235fda12fddd12d3894296e06c665b9b9e5274d57d0691b7f7fa758993b80c0e579884a2c02c720a9abb24a679)))))
(br 180
(br 102
(br 113
(pk 8 22 0x36f4caba84bd59f344af5634a7c3b3acc42b7d7e256b8651b56c432d9566d257add65d697230e875b53b98e4baa5355f3d9c0876baed91c57951743d2a7b1c52adc2e749d49db431f7a5c8e93e39e29557c95270bbd446971eeeb8a35c7b11b7c1cd167cf69d6fc67caf9efde8671abee26fa770d5643ebcfabe0e1d2568b6914e2373c59f36b5c432ab2f8491894d19733f5f7020b85bb1cce2af95b0384b1164635dfc576717a9295f54ed)
(br 123
(pk 8 21 0x6d669d0d6752b6e4cf4aed83c146a5200d289f6fdbaac79718535b188e057bd75a4ea4ae8203e5d6edf25389055635857ae15d2e520a4b24b61b6ac4b252e55bcb7cabbb81dfc38b5e97c72e95991db66d9f0a9c4865526f9c559726c678d7605921d9524e386bb6b11e494486a471916cf949d063718839da5fa3ddeefd0a99e47038aad72d59a2ac184afc1a99097f06a0f6bef80ab8836bf2abdef27b)
(br 86
(pk 4 8 0x1aced1ed2e6f1d03adc3b0f)
(br 121
(pk 7 24 0x33f2ed5cfabe5e96a9719ab31bb4e2bbbdecbaf0589be3e73b40a38ea88c2a1dbbe3186ebf75d146dbde4182aed27093288dce743b57a7139f883c67d0c6ed5667525f427501f198cfe0b493ce7157c3b368abb6bc6bafcfa739aee968aed7e93bda7d2ebc169792ab11b55e2c4bf3c52ebf3b4a2233504625d27b038d56f9db7)
(br 118
(pk 8 25 0x4d828c336dfaccd1af92aeb46aed0c4ed4b9d84ba773559e9b90c236d10d2828db76af876f3876b13a689a46e7aa5daf028936052ef7b41ae92b46b3d5da61093b4cf35e63564cf2eb608b304f3949c0853587e497eafb0e7135d85beab3121a486e0e924303aeeb6d7e9557c3e4be9b2e8f93b6fadb25f570932929d6116ce262abb70ded792a5c0c764356f193a733895c1b8d5af702c2ab16ceb850f2be35c1f9232af949cc95be5909b7765363b75405127b)
(pk 9 32 0x128cd71abe32472f4c4946feb9fe6c31afca9da6bc389dc90383b5a9af25d05e2ba6f0389049ad67b4492767a9a8c9af5d85157547d368dbd768afcd783e63aaf1038dc0f9da63155ddb12aae4a1e22aba4db92af567c23cda75a54dad55d3b5678e60a33e8fc66f6ab7c492a3724db8f95e99a2f927c5d7358bb364a6be28ebfa99329c606c6128d416a540f56554ce92769258aed5da30d5bdef49c3b42505d70ba286eed83dd961c656e23bac3c77d5f4bbe5147cb68466a494a3e55f3b42d92aee4334bb2731b495ae3b4df2a5f92abe23f50d66b2703778abea8d78b557c76bc56fce17cca0701aeb54e62425cd55f147e33db989955dea2de4ea811dbabb6926eb49c247c6d5d61e6a87eb5e2e6339f28a5ea5425ca7315daf054f1632bf759759e3277c0aa537c154aaeb4b9af25231af938d78b83f3e255d1d8518cf067f61aeb34c9d06af186e608db9b5d6d161cca075b9290d4b20a4ab9aa249b6bd14eb855841eec80cc6a47b))))))
(br 104
(pk 9 29 0x4a3d94bed8f53417be92fe82af51fd23256a0495969e2d2e5146bbb55273ab7c56cf6ff1cef31ee5476b7cea165d0712495f37eb729a4e628d275ddd0f1c1975bc4181e55e63db9c6e45577b0191d776f9b291686e0b9f0d462b7ea3d9f21f18cecbe5995c799495fb23f38e7ba56c3ac4acfd66df7985e0c63cad8f66bc54641cd728ed146f33aaace60af1a45abb9bc377ac633ba85c3e0aa5dce916acf3d603b8a045b345acd453fe38058be31f140b9b5a98f035d45829cc3e630280e5a79ab601e38ad8835af391cc7d34ca916a5aba0ac7cd951408afdfb708e23ab62da2c1492f2bad6e52fb63ccbbee30fb1cdfcbe0b49c3706fce9e0b61f7881dff061b97732f8dc2c1ba7b3e66a0cd36ef77b57690ebf7c2e93b1506fc79cd75804a40aadbeccb2a1d5e6ff2916a9a6fb78b3151da3aa0c2cd0801c18ed310538257bfcab3146f30dc5ded67ca9bdeb49c64b773bf5b8d75b94d091d2759f97c45c19bc179f2cf37ae83c0663b98cca4a0b4f3365c697f2eb63bfc8a3192ebd7416684c552703ccaa292c1b1eed82995f6c675d38a9ac71965f31e75d60bcd107173ee8445dbbfc14ff2d18f0b1ed2d7f93d9f5b829c101dcaf3d662ab3cf92380a8b0ba6bccbad8f1464ff771ff7f81)
(br 106
(pk 8 28 0x1cdef0fb46f373d1663f08b86e2bfebce52e48af01155af05df61e63d8cfb520534b9edc96ab8e857fa9a10b1ff5068a3a23b8ed351bb5a8dc0b9c373a2db73e9fd24336bffc618b9a2d453fa2d97dc09bd061b8e95d6e8e34b0cc3fb7bc0e6f79b5186ed1a0e4f741a83d851aa9ab090cfacd2e33a854916e7c5df0e5ad469248b6dcf35dce8b9fc86e1da3fab73f876b9ec319cd9d5375db51a505e486e7f3fe25affbbce2ee2f67b4668e4ead846cd20a7acd16baebbb81cfadd8ce57896db86396b3446e05774923ef9af45ff799fee8d2743768da8c4de6ab33d61bb51faacf119cfe57a3477762c7)
(br 96
(br 113
(pk 8 20 0x3fd52b06522db459f4b4b74aab647256be63c9c753bb1c7b2b6df238fae4e2774f053465b4b7344ee3be24b4facb2df146a686ec7073d55e3515b115a53af23a0cfac37c7119eee67c9446711aaeed5278adcb5ce57ff85b209cd85e239b580f8f35daa1add6c72dbc42d9192a0c9f5fcb8c3399dad1b558eb70ed6bcd4524e2bd6e7899b151408d16c19ac8639b0add5f63efc3996d9ac207df45a811be35badfe4b4d11586eb0f15b630769aadd5f23b6986c223ab61da4b36630a2e6aa51fdc7804a55fff4abcc7b0f6c20d8e83d17cf37c28965cff9696ec20f00a968d8366d63c5caffa8dac78ed6b95f2d85276b7c1c2bd2ebd2541d22d119c7696859075e0afa8f617bf0b)
(br 221
(pk 8 26 0x35e703758ed57c3e9b36b7c5c5e4a385277119af0bebf5d67bc170f63afd33cb9ef633fe0c2bc29ecc33a35e0673c78b72dcd59fc7b9c74c7957a9c5e63db0bfd5b0c78bb18eb1e4e4198dbc9b2eb73c5cbaf1c631f057bdaaaf936de6bd486dc798f638a66a2f883efe106742c6f37c23f50effb55e616bbafc8e7fcb53b89df464dfbccdf125a0b952dd5b0dfea7fcb5fc1a9b228c3735ed46bb91dffd7ef373b3ed568d2a9748b4f591de2af572eb254eb1eff4bbc4d793395e0c6d6365)
(pk 8 33 0x1756d5f2388dcf5dc6a6bc5b74804d2c70ab0aa054d4bcda4aeb02a1e050b3d6280aadd5b2eb0b26c5cc60551d5f61535496e11cad90d3720cb522d0dde6d573b08f5badfe54b6a9af57def520f0a8378aa6abcf56f3f8f31aa5451b51beb61b46916b814b54d3786e0f3f8154f93883f5455ddcf0dde67ae7daab7239baf5704aae4107d36142ca68b8c79da41615d6574714a9647e707685ea82fbdec6299399afe11c5ccfab88ec6ad8c7ef99a0b572973adc0ed71846a0b5d9fcafcf15b0ae70f31f140b8e0cc2c2e296b6bffcd5653a4ca3ebcfbcce763146ff21ba45abb8d49e119dfc636f334283dcf2926cdfc6721bd5855f0d6fd22d01876a483936de03b2aee418aed6736a9957701b4a5c9739a917ac748b6541457fff9c2c65939d)))
(br 86
(pk 7 22 0xd1e3c436b8a7b03a49b56786eed88bbae6c1ea452d7b345214e31f65f2cf6f25ca5e43b4de22eeb52398f61e6bc1bc9c41b3c2c49d758598fe8b5f6c2af87c16b347696785c316f771eb3d9af566ff56cff2a83)
(br 66
(pk 8 26 0xb61dfb1daaf8596e834bb9ecbeaeed816a414f5975c54b48e7d8e61506acc769af173fca917348a7ddb9fca45a62a4abd6ebacf76c370531293e48eff4b79c2dfed36ff6a95d2e3b4e7d19af49cff2ad6df08a3a1e398598f9b26f2f997d5c3a1b0570259e8e0b8a42dbc7ddba5dced67f95bb83a738a6a85bfce36bc8b8f6fa4e52ca3487f058782e15e6d197fcf774925c14fee705b582f0662b873f9bd4b45a671da3b20b08e9a2d05a2817f9375e8368cf25773a3a4e079bde6f78b6831d238dd9adfc3)
(br 60
(pk 6 19 0x3a31e4b07502ae0a5265f9683ec7a5dea916e8c2d2707cd48a0f85e04e058cfe41a3ca82ac331)
(br 194
(pk 7 25 0xd52557cd505c0fcb6bef16addcbbba94b2fb35a8caff39f6732183cc656c14174b6e31353fcaa55d63b5cf7da45a0f7487ccac7829cca4d0b3e6be298a857df62ed5bbb8eec67251a9fd5adb3e0a98a8a05cecd41a399bc088ee7f0d6d6e013e90d24ca573fa797382ccd836b354a4159393c3715bdf)
(br 54
(pk 7 28 0x4105fb35e6301a2c36ce09bcc78f174ce177b27bcd8b8165f3cffc855c78b6ff20ba93c95c7699d97dc77b3ce78ed35e0a2dabe1f71dce847fa3379804d42cbf0fb0de7ce1d6dc2d0c736e765f342f5eb8b717054b9e4ae352795b73b582f9a31c1862c798cccd6fb9382eff2adf063c2949b6fb07905167e55dab3c0aaae79f6d639c6c025dec5cd5cd3fca9e5be5749d06e7471362e15)
(pk 9 36 0x16526853af59eeba5cad98ab7d97ce0b0cc60a2812bc740bff2accfaeeecd79b3ec672dcd4353fa7bd48e7d835a3c8b429d73a653af14827da8f23b196ea81488b5486ba810b4555f858b7523a639b3edfe4d09eb4daebc2ef68ba30d4a8111cd49f772ebd14a525e67aceac4368ecd47b2bcf10f68c94dfe79ac63f3457f1700b7d975e875e9d7bd5c63367c2bdf66bdae6ebd152ed469b058b82ee85eb667db27f654cfd66058dc45fb05a5c953b7775d8662adfa8123c18ca4cefb2516ec4626d1dae3b9d0aee4335e1bb0d5efb76c2ca33b18aadd78b538929cc2d1f5a395b0526dfe579cfb2bc07765f382c37f90559ecd02df59a366be5ea6375c8e22fdc1f0226c94d7a295ebac5cd6833c95dce151147595c09e58f7d82c3767c3e5245839383a0f0b2920d1b35e7049dc8ef53e49e522d8eddb7bd22d20b1e0f05b3cc453c096e7963d8c175b9fd8fd180785829a1951d3ce182acd6f))))))))))
(br 102
(br 159
(pk 7 25 0x6343857cd2bf1c9055763536895255b4d816ac679ca73cddca7738dc3a82159d394556c6a416490c6719994bc9bc826d09030bbd5148c19b5c96b95eabad7e0da291aed958abecf90daa69)
(br 216
(pk 5 14 0xed2f92032483b3e36ba92fc6bf1ec955f4512cd2bb)
(br 192
(pk 8 29 0xadb9c1b057aa5f23819482dd21f6d5d81556676bed376383b77cbcdf924dcfaab1192a5a0b7d95d88576d3fbde3a7dd518928977c9625bf05f6506a65610f9f446acc0ebf6a8ed6d5dd33b1cf20b21df65767ca22daedac4af571a5585e26f55904158e38fd90c5b3295daa2f0f14b7d767d7283cc57e0b32adc4bbac3eced5d60f3cfa82ccab73d874070eaae1ebb2476a6c63f67def8c4ae946d4be4deeb03d9434e6a6f957e6b97)
(pk 8 33 0x1b575d388c1b03982f13c9daab0dc2336a7d389aee94ebc372ce233b5e2019781c97ab6aef86f88ca4ed41aadb437accdf3d8f571af9bea21d6adf8245f2514310f291d119e416fb419957e5fb5abe079ec054ab6bc41d607419d095f3d9f4a139a4aac94062c86dcee06bade243abec57e973b4352ac1c46afa49fee18039265b6c037a9add71ec87e506b7131d3afc1e8a652b81d794556924b74fe87b31a55ca733e9941e575d67f7881ce84243728aad1525a42eb3b5b50ebc3728aad24950f9c7d05cf8ca49118192c7d853dd790c76920b056d4b5f65a52d238d2ea4a297c9bd8c760b6d71521c07d3c931558bdaa0601e3816cb7d008b624ab64b0bd155c3b758e54b6d875aa3e07b718adc6a4a7512ccad501f1869af83c05b59d5b5774b995aadfbb))))
(br 96
(br 159
(pk 4 9 0x4b8f3282cda234973daa03)
(br 192
(pk 8 31 0x63d4e0767deaff358ed3d872f4fec7218c9bd4b13feca4e2ff39dac28e246bb0b74f9b83cd6ff21be8769d16c7101bc790e7d6770a327b1eada369dacfb1db335aac462f3e81925f6235d62d8e858c6ca2b62b9dbcf01c2dfd4e9fc9e50a4e076d4abf02f559dada1da7b21d6e31e571937bd46a7f6d250a2a81cd73e88d445b5fb3ebb7f994f4490bced6d319fd6f804ca7f2501ea924fe7fab62d9aebb03a6c06bf4a9b5cef119ada5d696dc7a4b03b4d4da9225b2794644f0bbf80fc9c79cc0e3a234daac024f90cfe710307d36a4152f31fbe63c7aca32dd663d29cf7e6b97)
(pk 9 31 0x1d2ad80695a2bf3d64382fc92c8ff758a657cd6e6913cbcb7d984f3d4a9a576d61777b9badd2afcae0349f515eca4194d2d12954592465a145f31b322d22e8dd71b21441aced6617f1e674a2234501ced74964f4d2d9aec1d7ad760d86e7f358f692d1fa8a628afcf5764a9e7aadf1c8e491dac79946506510d49e95b32f0c849958eb72388c0db44a235d8f63219b6c068a34b95772506657d0258f6d0395d7592529fe9f5aedb32eb3d9f4d63682bea5bb490e161ca8a9296dc57f99e6fe66a1924fb71f53d5e60e14b68bf1cca2b82a167daf8cabac1e5731eaa0abec3b4ade38d9cd1460bfd182a7f46ae7b15079f4943f48b5b2920332144f58f5d87ef15b64a7420ab35eef69228e0c51684bb1a13d59c59cd0859fe8bae5a3a7d4909438bf438af932a10e01957ac59c1f3d28a4f299dda41f97b672e2dc979e6d18d5b1a6ecfef10393c56cf52e4b076d7d7625927dff)))
(pk 7 26 0x56c5f65b9506d51ecfaff32cbd858d7e3d0787ebac71570e2c65717f3c38d8c5daf73a5c284e6e21b4bced559fe7a65afe5c924b35e015170aafcda9ba9dd93aab56d24e65eb345ed53187ee7623fd7ed535e5e80ee830a8af3d0fc76574a20c923f57969917e7a2fc700a87389b4d7aecff4fac74d2aef51eb1dbcdf2798e76bc87b6b0f4c63d9b5aa35e065765))))))
(br 154
(br 156
(pk 9 33 0x4b9493cc6753fb9e2ff1e8b6cec2793bc86831d964023bd2b54c7a2a07f3cd56523d3897a7579cf1aa7f21dcef759e2dab83ca4ad974152dd86e7c78add59aab53dc3c6d526abf9915be780ef265f30cd3f9d4cf3daf3a0ea0fcd2e2da5ae7bc1fb01f56da3208ec0f35c828b9716cfe05454b201419aa63d9c41b1abc4a455b3b2948750a63cadcb8b7f61d0eb1a1f98b84f511e665f1f1941a9c1e76fce22db3e077da5a6bde0b810b92aedb3b461d7f2207822a74373aa6785d27f31ce4f570dc471e4dece632bc96fd966fce279bed29e7cf166dcd7bc1239183f20a77d58b722bf0dd8cef2b9aeadb54762ceb255baa36608cb271ff676d15b05fb24efb27a9057fb6d972e90c1464ae8a8b615cb21d4542ef6b670efddfa4e2d94944ef38b548c454ffcff363cd7bc15514b9e225bab62d9fcf673c9e36aa998ea02dba539e9e7f129139ed79655f22a97d999f3cc5cd9d5b344b67f1159681dcf199c4d7bc15bff8c79ed270f90db390e56c77877579e35fee220116cfe5922a97c7)
(br 114
(br 135
(pk 9 31 0x4bb9efc940e1b98aecbd68c2ef56758ab30b85dce804afe7ca07f49cb7641c311e1dc7b813d6cbe318dc63d9fdcbf36b1e176c81bba416fba5a4a7f4734b6610f9a6601cedd24a7491dafc725c3374b46970b81fc8b9df345af43776cebbf76cd3c57d741f1935e4f8cdb4fac6a41dbf5d86e7acd921cc41db8d061bba4c4de41f371218741cbd12c94fa779af34874cc8e4668d067bb657669738cdb3f52fc2bf1f2e1b9aeab12c1f3cd5c37ba0a0f3bc86071d9cee24b809498f409ea145ebe72e0bf611f68d5ac81c1e4302f48d4ae6bb67f718e75f430d5fb85d9f3fa23bb1f58c2feaca205c7dce3b5d16d8e6f2d564ae74a76b80836545ea96a67765d3e6333fad1aecbd37b1cf7f7a92ac7f63566968c62ebd09bcaf63b3ecd19b66e311a3835bb35cb3b94ef36446e76ccfe8cdc6872efc13cf40857a91fd1deaa597ae9716b0af2e29f31e64635bb39fd457318ecaf0ba9cb29f3d73e1b8a50ce7072ec04f53a6817d278d24f1d8fbceda15c1563b098c0e46553648652cf86e7d7826b438e27d778e23ffa998dac4ed)
(br 153
(pk 2 2 0x1dd531)
(br 159
(pk 4 10 0x27e5d8f1988d773646acd18f356263)
(br 165
(pk 8 29 0xf718f6cc8727dc6cf88d9a57289dbf06bc3f7289bdea8b68c17e5f735dead193bbed4b67d1bc797e46d9c0b3663df6ae35bfbe6711e7877661e8130dcc6813a43559fdf4233fa531eb6ccc007f71993db587566b95ce674c7be929446dfb45ab615b513952804fef77996cbb1f65b29a9fcfc13409a05fdb5342bb8ec5193e0157d9f1ca46cee171fcaa1719051a1d9b8ab363a9d563cefeec236b8ae02294f89f56cd039f63c51f381cbb38fa8758f73b6857717d10e667685f81f3aa3e64ee57a2f1ed188f46cfe3ee810093e63fc16ce43292565)
(br 95
(pk 8 30 0x37357dcde1da4a660b9195b4190cd6e721d9f1ee6cbd4ae1b93c0f66b0aee7ba7dd1ad4cde6186fca17bf52796464f7e3d53b24afaaae0c83236d0ed071cae32b6d12888c37c3624d86e65e3c642fd2ba572c8fe64e72b6c54173515eb3cfe52a7fcd02fcae34ab9d4c25f1fb869591682ef58fe56d7a41b372cb3d2aba0ab2c6e03d5b4f6d15b7bb546dc7f6432e627bdf2f832172bb0fdc1cde3b6fcf741a5f31ea05f74f35e38bff3317d8d4a596012aa9daa7acb27f0390cad8ceec4f73bddf405cc6015d957cfddaa43718cc0ed988d067d2b75f681)
(pk 9 37 0x2ecf33d96a23c370f905ae25bb0aabe510790da0418d29eda069c13c3dd277b0bc12b8b6feaa31d58dac46333299ad5b0d0b193cde576ae58da76c767c75468715b0715b591c5f41ac1f1b9897ed9d5b5d82ec2f783c76655fae721b67619a5ead5d18cca72519aadaa9e59632f48efe7d74b1fdc01eeab7f607e3c3dd1d3c32d3db5167d0383db39c58b9c474389e86f059f1fcc7e6369eda04d6140a57527385de65dc2c85c467f4185486556cc5dddfb02a8e2b78e6854b2515bf5e71a58e2cf3a1c1779eab8b3e1b55b78a9c867ac876ced024ad98d9474f1d8e917639d16e6df83b31904ae23bb16cd6685772bd06cd7985c6ad02cfe580b50e55748ed7ecfaee2b69e665391d967acdefd699ed567c871b53df456c7b7826d11b408aea55f688da948ef79f41c6d21c1562769a20b95b164ad8edf31ed8e79b16d3dcc6ba6f1ed9f03b1cfbe08da1efb238aea45b3d4cc637301))))))
(br 174
(br 90
(pk 9 32 0x3ae56c6d2b6d7eb4e5ec82710521cef21887c6150bdd08ad87bd785fb6b195b38f282fd53b18d65d25d4565ab8cb2babe3f4a261191faeb6c674c46a9ab7e3b2090c5ba774bd6d33c5995c75cc7834e637615b4b5b4af21c65d2779ac76d565b0db3d5f989bb67634a1952be9e08bada4ac6e9639e0978943cbf6b3106cf7fe7caf534b8c6b1b8c896ecef638bd5b3de4ae934b1c1e631406efd3c4b1991dae1ad5b9735e1c69dd71dbcc38b197b1d3643ba52e0ad9d1511619b5ead8adbcfc12787c1e398d18558b18ec1cdc17155fa93dfac8adcb8c6ca318d18a0ae2abf4b2e90fc76170f83efca2651cd5dacf050c31bf1de38f055f5432173a26d5c763ac749c3563356bef5b68a5c9e4b15b7ab1c6b4f06ca29731bccb23b1af3ad5ab0e611c5e9d948a3b99d36ab21cae0ac7191d4546522a782ae198cece7365aacbc2f0bd5b4bcf)
(br 106
(pk 8 28 0xd525513684fa5b703bd4665e53094da5eef5d8570adf9cf5dc357bf2fd64ef2ed38d9d1945777ae3caf039a316fec3a6db73c1430bd7694eba96597e2ca9ece73d8c71b9c0e2b9b3f601bae7b670bdde0f31ab7e631b54ad8e88b1ddf83f1e3314db588c474a4adb6721b9e2b9e78f5d218ecad876c33cf675dbb2a64acb12efce7b1becd4a77d0c6c40f96a0be78f238c55ca45e8a82be3ce7a89f466cb21e1baed9cb256c952ebad79aa292b6971409a46775c09cf62316bcf36322a1fc5)
(pk 9 33 0x525903aef0c5b00f9bc12394cbaadb2c3b2e1e6a595b2a85c799432aea555bd46656cd9fcd8c4aa596365ea330387978c7ac836f9e1b810fd76537824319855b8c6ad9752b2efcf312dba5d271afd8331b263f321dd3bd7ed50fc6a168677364a5efbbe63b14591b463be1929490cd9f36595b05a334f36bec666baee5d16de904c6c27dd3b45149f03a4e650091cba45c7878153c5b15e53e794b6721b2dac4afa30e5cd5e791494ebe19d22d346ad7874c365ea9e5f64f0b3aada5d56c56edc5e7d3ed280fd5f071c0eb5a9a3579a4eed9af35d4e414585ec60e99a5ec6e056e7e48e96aec16ba54d6500a5c970f3cc536b522e05ca5b314bd2ba2a0294dcf7822d805b3bec5ca48e3305a56c338a57066a6d797a1641e632d4e20139b672b62e2d97a8a797d95cca9e5b68a9cfcb3eb1)))
(br 153
(pk 5 26 0x2ba1db37fb358e651596637f4abd40e51054d93eb3e4f3690c8aa5cd2b7681)
(br 159
(pk 6 26 0x4395c3707bfd8b1f9e95455398cfa517a9cfe733219a4da73aea2ac78c48daacf929cf6f)
(br 96
(br 98
(pk 2 1 0x4f59b7)
(pk 9 33 0x7ced7bcff4a0f689671b2329b904daad876928f60e5dfec71e308df7d2438e272ab6b26b20d7edf8af6e15b51218f61f15b0f358ec463b45c515fe3c1f2ba903c04bf3be61ec5712993b4b20bea1a24659cd2cfa9d6e4a32e327cd60aff2bc0e520f55978e91d151ea94daafbe81bf995f3b4d6cfadcf3ff2995402c78edd81fd770377f1da578a9da0d92967052f7f9ad4e0f1fcf6d465ab880474a58f5bbef4086d68151e56dc67d7121a9c7b00aaca2075d83c87790477121d565107bf8f37f3eb95c6f535cbc474554e52c7beda04953cfb053f9e4948ae387695c657772937f567c1e3a5de3c3b48ad7d566d395283b7e2fd5b08f1e3b4b5145fcbf454c9ae59c2df29f6d65fa78a21e521d791ae23070ebfa1195c1e5522a431dbbf30d6742ab179e5fc754e0f297d9e78f15bc725d032e11a9cef29078e8298d766b55bfd9f15f3b57ee92c95e0149d9f55a9c758e528abd4a20d7fd4e59c8a8fea2c73fa8a38b5aefc11c53c05723dfced4b5d94b94464a53af2ce5e0f63c23e72b622a741479ab0d7ec3b5eafba7639fd451453db43d69ced3d87b22b6e1dab77fa5330513eb1bd58f5bb694abed02077dbc10afc78be5c3da52987caed565))
(pk 7 25 0x1b395b6ce35c3c8e593118e9d17c10dcdebb0afe08d72f7fa1c466cfce116ae973b6bee20efd9cbcadb68bf3b5f4d9d1515dac7ab182f318bf82d9d941dbb39898d15e418ece5e9e0bc9e430f6888c3b5b4f67aa5)))))))
(br 158
(br 174
(br 90
(br 125
(pk 8 25 0x3fdce95aaae693c11b9eb5dc66df04aae47c34d9cc2428f04a2f355dd71bde157773b90efa2b8dc1b31350f85cc2324aaf8b37bc022898a5dcbe09649f01895e0b18064b3628bbc5731be8d7d5d9c1b3990ff05374e3825730b1b674bb9cc5ea5915ccca631b987d9596319ff4fa343ff5da623503c016349c8ce3eaf41d61acb9076718f347dbb8ff719b3fd5e5398cf3d1dd7a9363712486e35383697d9ccc9b05d8dd2577284b09b262a5b670acb56c12cce2cd5c5101ef994e88dbc12557c2c8b32e30093e3af53e92eae0792b287c12c625d1917368a8574555f27ca2635d39f676b)
(pk 9 33 0xa26314d07e63575136b8cd27361b4677b0e3b2b87b67ab4588ee228b2a501de46f87ed9cef4b363c95b6b8a24be0947aa9645962250d895e66b9701ccc0731818d9de094c86f157ce7e6ff19bd4e256d2e820c9eb7892b672b72e7173ae836597197eff92e3b31b7c87719c50c56d04d21b84a766a30f3fde40f32048cbfdb2d1964860f3b39daf437702c30381f0b748219f103c658ab837c22b8ec6497d6ce50dd843bc30b394f3962539f6703b098ab65d3c98d4785c3e0fc3cc476c2f1659d29a365fe7ac8347a5dced7e6077ce2b98ce1fb3f986e078f8376b15ce837a686ba3f2cf365f884b4d32473130b67793483633b6c0ef18cce73260b169f5959a186eff2d6dc5d2ad8b6c205257652e6bbfdd3e08643c7921a36762b63e2b60e470581c90687edf01b46d9d25967feb2bc1354606a755b1b954d6fa03ba7f176dc6afa5de0e59f464068b093c594ab4a0735c299d57454454326b0b85349e091d6df1bc5fe0aafd4590c9f5d0f84a4873702f1f324a193eae2ba88a22bc9789a5b478f9878377d037cb49368c66533a2c1e121b1c4c4faf05944554d310b01e79e53febb2c27ac8738bfc0928f99e4aba6f671b56303d5))
(br 86
(pk 5 12 0x3406f04cbed96adb670585dfe7aeba93b1eff)
(br 102
(pk 7 19 0x22b4d1766e1f615ba94622d3ae6d12fddad803b5bacdeb603bed1b019a66e952ea74be1bbc115d8c6d7837722a7780f0a80f54c8598e734b8c6692d50dcc9159b88ad66f5b18dde496a9e40cca969ac2d156c6cb05bec0f1d01a9cd72e5735)
(br 118
(pk 7 16 0x63d2e2bce21be19ac1cc487e625eed58335bb69d3c1798198f7d30c61e3dd7f04023bcf18f32e7c9c1f81e65153fca7f3d53fcf6944c3072500d773eff06eb390fcdb39e7279275c0e9a86eeabe9397a134d)
(br 106
(br 135
(pk 5 17 0xfaab75b7861f3e90c1f3b00bb663255595ca4b5b01f5dfe0f)
(pk 9 34 0x334e7254d81caff355b2ca5f6e79c5db0090dd702e3c248eed98674c3b9e3e79d593eeb9cf9b26f44510a94b540c02a70b20701f340d164765bafe09e0a19852fa98158f00878bf4a38f2381c1f7731ee7b19243afb097bcc6cd0fc3e7346d8f4591d3663aa4be56c955c268d1f9c975c8601252b9d855db7377ad81c02bb80d3601b18a78f2db56f811cc07135aa0a1f1cff33a28854f070eedaaca4860675d8c035e9e09d875806618a60fe0aac53e78774e0f3c143779ce0752d84ef219b2bf4940ebd4ef0456df58a78f3191c28c3cc5f403d8763c28ee1b46120eb669de3b6d1b292d02b76f80d8f5dc867d348cc8ffe3c11622d4df1fe679f3c764f9cfeb8eb54f3630cc0ee92b74e03be83aff38bd4a23b03b1e7d67ff9a53cfa4f3a70971eabbf463dcf9b0d9bff7ce38d29afa23ae94e773dff5aa8615b9b0126e4df9b6806e7bfe48ae520a0b476cd7dbc119aee5e851839b26d63ca04921b58f68dcf21f3bb9c8671f37a9a4672e1c76edf4a5179a5c2a47ba3c1ba5d30db4c34a61f82d18a5c6067427fddcb3988d9530b7ebe661b9e5a9c4ad9cdea1e6fbe857db679b9e6965e187e0da07bbaf31dde76da4f75ffd714ce7f9bfd7b4d))
(pk 8 24 0x8a8e9a12b61cc0e1e7d8a3fe2a307702590a07e8c1f892ebdec63feeacf8f329c772cf8204c907995d755b817d98dcf3d7c636a931edaa2a3c58dc4053183f1e12e7b466538949eb62cb01d5b39415d73116ae7e18b7b38d7ebe630ce2e322a62f04da436ce56fcc57a987e619b4867d03bc156656c1d66b6ce53eb82d6f9a4672718de6938c631f9dfccff2f3f04e7f5f0c1fa98cdc37d07d4b2c635ba4ead863df3fe4eb6cc43f365c61698f3182d35ce2523183f9ecb4546373f6735))))))
(br 102
(br 204
(pk 8 33 0x3b43537c8c0b4a7d637f09daf50d53c3b42b8896acd0275f6053d8ae0b06efa4f8f6a738edcb51c44b3e4f1f4ed0f99f4baa01837237d839ab5f1e47693c7b92acc08c957b6ee77025a95b3a81c2acd7218948d153cc19a80f273eb2cbec7b1da3298c0e75239fd15833d6ba951ecfac3b5c5272b6797d9482ccc235d3eb039de3b47b2cd343b5f4d96a823b738bb256cf2526531846fee77d867aadf5347b1b94d07b55598501f77a2a2beaae9befe6418cdb5d832b65a90694d909534b2939fc6a07e34906e16046eecbfae929aa3ebadc6520aa7b68768fa076d73ab37ad9adca031ede0abe92e36abd4a307f5c7599f7cf25ea7538aee2b75f0ebe80b598eb68d46d4f1c515159c1a9c14da518ed97)
(pk 8 25 0x558f5976f91abe22aba11cb9d11532c9c0bf61956c6b876a25090dea716fadfc11ec7fd5782417d81eda56d276cf2e59c0774b40f8320edb31aeb556e7167e4876eb0c6b34b9da289c41dcb915f040c558c93ce88cc63da4ad6d5f7abe9ca633bdf65149248524ef876a481814d701ea92a3fa2bc61fd5df66b8ffebe2369ec6e2b87688c7d38e8107c18f6921d632555b16728c060a5238fa85c0b5f5848eb9960c940759b67278710dcdaca6b0181cd74b8ece656c456ac7b15c28976d790f7758739715b1bb342ebac9648e2175fad15665a8280c03793b4231aecefe328d482b73886ff60ef71558e90d5cda973a85c3a630f2905c0ca2d9df6bb99e7))
(br 86
(pk 6 27 0x6e20bfe8ed51e621baebf8adfab093cf2acc0a759636dd602f3c769ae071d2388c1e62acd6ee745407a4e7acb3a6c2cf2f173bd44fcb6cf2e5d968654d8f7d9499a0c2ea68a3)
(br 84
(pk 8 33 0x2d6c18fc157cc52e4f22a3d9fe575d63a3d93c2dfc7fa8133534127ccdad9dca757a8bf3b3eaccaed6018e929154bbcc2e3f02d3f8b6a69482b349e4bb59b5a37a98f387e2eacc16d9deb5b80baccca37698ee3db1e52fb1b3e60e57de0be8fed572a4b3e4392b8ce84f5a5deab727adb690e2fe4555f3d63db8d6d9aa35ad9b4c48ed02b779ddc0584f10fca7673c0dfe653c1632eb3d9adfc3b7eccdb733534a495a05e66a194ffd9d5f1edf6924f5d6e2d525195b48a92e3a92d50b65f35aeef525c0fcbabeff78c922a3dd663f8e085aee7329253f97ab4b40adde6fac518fe4547f572b6c798df6527f2bd091d8ce0b54d1b815fe5660a7311ec79da1d031fd150ddf653fe407efe02fc1398fd27a49b5c5c61e4bab61bb2fabebac7698c8ecd05ac7beca5072775c835309)
(br 106
(pk 9 35 0x2db3f81ed9c7b1fc9bb66aef1198ad8507a487c1b21bf8d02ffd7291bdfd915e739c8ab49371ede08dc8f74137234a6c8f643adcd247ba97dc4925167d6d94c0d02ae235383c9f7ad294828971ec3bbce62d9e5c7f0fc374bb0e9a6f8247687b3ea5dffd4c54d619fcadbbb81e7783821c8e62fe3dcdc375ddaa305dd40f7f402b67143cf332cef15b81c8a9a48b7f4a4942505285a8ca4b3addb3b2df76b6754be119fa5c54d75ffc2b666b9ff94835b742baccd455f63d83cb3b1e9bb8fccf0536d9df60b36757294963f5445451170ef38c28894775dd9dfcc519fe9f5b66091d28db8a2662bb4dd3ab19db3f39fca4e62d56d1255b07c24a2e7b452ed56588ca11f5b16812e9a42a52b722d281bab7d77480e23f371059e78f00974c6c7a2a750304de33b8803c679731b09d93d897f67319d1dfc9753311c1702bb94db55027f2bd)
(br 204
(pk 8 32 0x7a8dcff02c0bff68d9a8371115af81cc676d5b67f223cbaf3a85c3b6b3197e32e1b4168b566e31da6b87d1573c060f02ff8db747136f8211e1c77cda0a11e0e6bdd382cb175b8ff7f7d9485d6ffe435c5cf602b8cb9fc9a8d51da4540e7d0a4f76c6a6d2cf63cb1d99405e33b54d5e05bf9ac23db46bafe633879ff273f9540bec8ebd00565ffa75ee2f11dafe4f6cd9f5b81d6d9fc975e173c11fdb5ef27c0e1b9ae0b5580d9f5bbfce793e3daacfaa767f7cd4dfacc05ace5c1abfddf0cccb6c48f55720dea03cb095bb1e52a6a6928a3)
(br 171
(pk 7 21 0x4322a0b4b944430a532b90625fe4744b47e9e0707a5ccc657d15d2abe3d724d6d57f10c43e3a68c633df02a5ca35986a4b8bba92ec56e28c092b98c7b057f29baea6b2d8ce7f259c6e3fddcf9)
(br 222
(pk 7 26 0x1cf1da3fa9fc135c467d115d503abebacad8ea073b46f9ae188f297db8adffc0afa9fc8340d39f5759f23771719440ed9ceaab3d63d98f3a5d4d56628c3c95b714b7ccba38f9b2daa627cb40b6753)
(br 228
(pk 9 33 0x577b56fcc67ce012eb6514a2a1fa07c1e3cfa0b1727b409ce351daf69d5aa046f173c67747b3eb57da25149e70cc9bece769f5269c43036abcc8a8d4e7a51af84364ed2ab9e6559e0de810ccfa92cb2b91866a2bac352506cea6bbcd75b67f1ff7171817f39705c874979b674f1c42cc5fce70d54973ccda7535d741b666b7fba0b2f4b380dc4c163dc6757994f97ea15cdfd025173c06652cec6741bd54d63db3f394a99f219a948371df8128b8ad6d6d8f64f0fbc5a05ea59d8f3eb8c482bb88ed19adb076b8bc153b3ee307a0ca58f454455f435d021abcd3deb7416d9d960e418176b75985ec86977aaeb06c9f1157f4f59abe262516d5c63dbfa0ca40e6a8c155b64f67cb394ffc89b35d24a2afb7cfeff82c7b71b1efb2967c1527a0ca7271f4a30cc0363c9947c7b05bfdd7f901ffd97cf5bacf5cb115f108cd58ce7c9764ea6b89e225e659dc637)
(br 234
(pk 8 26 0x2e483512b7dab75ed7d295668a887d9cd725e4e12f3060876b65fde2b72cee7b5b5346c8199dd28ff758ba1721f3aaacf07eea4f7ad8ff076efb447b03999e417cb7f6815b93c0f196eb5cd9d4c6fa1d5c0398c7b0cc97fc873a93cc4f92dbd02fe0b54dcd3c1fb350913c7ad8bffa6e3da9d240e59fcc2b9dafe6b5d655ff71dd2e924be3dbeca56d82ab72794d2735ffc8bbcf22aaf87ed5497daeb0b71017241db2d39ec60b6a8873dbfc9748f7d87e21d4cffcb0f6fa3fb2493ab653fab8aeb0e7ff85b1eb73111e8a91cfe57a28c33016147b2b6532b9671fcd40e4f91b6365f115f115eeb02db22e8f6fe3f340a394becf5cb71095356e6237)
(pk 9 33 0x56c63e5e487cdf3b402657bd7581f71457cd6e333ef3bfca4e106c60b6f66521c93e3ce7bac3cf7dca5ab66c78cc5f0d9f719274f00873c5ccc154d79a2a6f9c40ee32505535f4ae1c7cde23ee3c7b251b34d7193d27968e36e32a99abd5a046087f58c33e79f476d9ca7f0525759b39da037ab40929cf3e99486a3cd76ce752388c1b39fbeaf9abe2baca2d9ab90575944d70fc761f0796a8311bc44aca9231d39e4e0b67e705dadb888a8393dc611508ad38ed35fc13965dc446f1038eb8d5625a8a9f476b103cf63c93e01612b98b6a557bdc60f358e8f6ab56c35fc1511c6eb028765c872c81d758ed2b63b0fdfe513c8257881cb3a04ff4e7f2aeb0fd9dcdf439fe66318bdd27b6735b89b3b105cf67cf39a892ad82c6a07539948a8ed310bd6618c43abb885ccac23db8fcdfc052be4187f9a0bf02cbe1f7138c874f63cb3f998eeb5b3ebd5a056e24490541f3e81d5982d87c8e15ef5d6514923383cccc405b5b06f40b19c07939e09ec32a2be2e33e5fc711207149ccdfd97be6cb1e7a9eca5c6513c1d52ceb7316810963badb5347f03b5fdbf84ba7b3101bc414a5f6e27c9443f27adcb3b2cd439f748e6578bb61f713171b2d4de6370d4a3)))))))))))
(br 170
(br 114
(br 174
(br 135
(pk 8 27 0xce10b8b6573055fcb0787c650fd144af6f429cbaab2af9d0feb3272ce05f2f8116b97c6a9acc31700cb357843ab395e60a1ccb308bb2fabef066c66acfc3133e4f595fc60658d360fc3f102b8ca6f149c4984da0e1673a1b9ab4e07e91ac1b8503a92514807466ab0b4092aace66b328283def29bb26aa9c5dd22d9076730e5c3a6cf27194db6a8b21cd9c0784c251a5985de1d5707d8c14d623c1f6ce637f8b8ed978f)
(br 163
(pk 7 18 0x2b8364ec2803b381e5b0481987a40e4a68ffc918e6c00f676356cd9e5c632b69720ddc2d9b3897f82e0ea71670c53620dc292eca6dc79baf1bba4026539a5cad81c94a6924116d8f0bb2fe582d93090385bff5fb55ef12eae766502879771770263fb)
(br 171
(pk 8 26 0x496331ec375ef9b0f85c17651d98caf05c376695be31dbe955bed4b31878c3c7c93a63cc2ad997b23f875af2c067d59d070743e9b3f525d903c594e9bf11c08dc8f1fcf797b6f54f8612012081fc68b1ae48755df6a588f78cb9ef0f8ca931e946324f892bde97d18c53387d84ad92556c6e95fa6def4b92967671fdef29b5597d361b986b26acdd33bb255d3904c6d9c2f4fd3e4c6e90fa2c0f416aa9a57613554cc3332493f60813a576a96a63539043e5ee3cd9c49f692e9209eb2bc243723c9ba51aaff962ba90a1d31927671a9653631ab6072503)
(pk 9 30 0x9b07c0f45a3ae6e07b5cd67e46de3c7f8f8a625db11e170ee1928e64ac32f587670781954630130d04cd0594c0257954c3ab574daac942eba23caf1d6320b0aee60bc40ee96186efe0df2c635246caf2e5dcc2372bcc67e4a2590085c38d5b342f50593c27209de51bf21cc5d21bbfb2d869729a70570be3d1b28dfb2cef092a804fe7631ecdba97659f2f795e93804ad954a4c333f66ce5b0e83bc34a86092b82c47a36d9f540770d977e2690e590674759f91b68bc79de552b8a2d6413fb090db3948532cba16b868b133275272083eff0188f20b3f4b09db39b3b13192ecb1661397a7ac4c821b8503edec480df0c28779acb209671cf86ff09cc71e7ac57b18fed60ed8b1eff318cece1d520391e6ce255c31abb0f88a5e3c74827309c061220bf98c3c9387574c66be1807b53fdf6f129659eb09574a3c4362d98c74045580482de9487c2e62ba26c6c78b63a0731ecbe631b8e7f6adc9007137fb56d2e5b32dd0f92e760f0cc9c1f99c92af2984c7ae3c1cae0f134ca243b624104a4ec616d545d921f0907a5c8655329debbb67a700c043955da5eece177bce6c34d98b19ad770dc56d0c923b5515d82f103ba52e417f10f545753a3))))
(br 156
(pk 8 32 0xc7ece265b018cae8299fff399eb49d4b613676329db4dd795e00c485bee48da74d9c3d2d0ffb389f27462ca0dff97cd9c5c05b6a4e771d2c790e165d4f7640b037f954867f078b6e059f68cc63709fd29405b6a4bfd484f16cef136a94251c7a0cbf6babe278ddfe4367cb2630094ddc3a71e0b9f4b9c4ef3f9640e254f32bfd77288d437df0a2466d2be4dfe713fa4b810ef46df3040bd9c613a1687476af7887528231f137182ffed9dbc1d83368752504e31bb810ef6768c48412db09b57e1b85b938f02c95c64f04b2fddd663d240f126f8e7d2747fdfa88c6e249971773a86bac26a500db417fb1ed5b)
(br 180
(br 118
(pk 9 24 0x248743a59289de23570705423350e88db407124936a09ffb380e9b22a3561b670a6f9ff2415208d48af82ece197a39dd68c2ea5a55060316b737b39b3a96175790665271641ddb1bc0ea47f8eaca489a976fb5197b17b167b3bb622adf49f047c6c9dedf12768236f05791a1c7f7fcda6a926ce26eb2eb01cebd5760a80f7eafb9cdf9b2eb9701e672c80e5fa6cd75db6449248aba52e3b2b9ff361d3573aeb0edf919be14455443a12d1b0dfed9d4b1da1b8188a9fe7684aeb5fbbcd9db71e5f8b25d6a4ae76876fe1dd584b9c52daf045703a75ee772c9610086e038d537c086aa3d36b5b2bdceb3c373f9160f4dbc16895ee736836cd608de14bac5c6403863ac4230edc26f88706d7e73929b05e5ca402512c98838769ac283b8fbacdbf637e6dddbaa6698f3b4c55f5f80f7fbacda0a7b)
(pk 9 25 0x7683f8f6131b518277d7595b29104c6c7c95d0a32bf61dabf677dbdeed95ced990f8043b6eb0edf137f09eaab6325efc860704aeb36486733187f767ff2aaebed8648a26fe3cc6124156cc780ed6bbb7ce8aec7a8f616abec2b96e0c02631aceb81e30d675bed1b674ba6dfacc12bceed12062b6004aeab9203554d9dec794412da63d8263d568a8248cc79da5dcad8edfb0feecec7ff8246d7f39bb6c2bac7476b1076eef15d6012b6e3197cabafbec76904fe57835d67f57774235dacbacc7b38579f34c332f9fcda6cdddc6365ac0e49d9c955e9bc28baffda26b7eb33fc6bbb958cef50ad8557a6a36c86c8fc9c63b8390e6a0788ab18b60a0715bd9c7f0ad856ec46cfaeb789da00ea9ff24baf1e35b675daee4db673b6a92e938f3fced1ae31ead9b5758c55441b71977ca4d80ece35da13ff817a9a8ad838f80756d240757aeb219fea2d9e0c7f0da3e7f856163c769bdac0fb5839ae21cd57601dc66c9fcca9f2a695e0a9cd8f833a218c15151e7f2ba1f156d7351fe6c57e8c9b077ebdf00ead8ed5697288a48d7e63db41f920f5d66ce141f3ac42890d07ec5cbf21abe318ec866d37bb252293b5758bb3e2363c17fb15b1da240e2b6c7826eb31cd3c12b6a20a7b))
(br 171
(br 176
(pk 7 27 0x2ec2dca01b0ddae2349d18cb8c3e3fece7420a0aaec743a1ec262a3da6d8f2095c3e19cd6b82c3a373a2dfb2849214ef394edc32ec1d79ebe7278fb63c752497d3778aeb23b98c7f650ea2a729dbce6cefaf45ea5defcbd)
(br 198
(pk 9 28 0x7d98f6b8f601f1e7aca584643e033fbc5b3c901c8c6cfca0303fcaa24971121ebe54f18acd8d90ab37e5bf0747f6ce240f24926ed3585c4907fb4dafc1d797e0774a51ae0956df65d05d7ee865c6bf4967bb125b2c7ba576072b663eeb24a198f6080e1b1eb3b46d64d58d74a4fa71451dc4792bd6cfeb460ae92c967c79c4c7b18f6233eeeca711b1ee52c9f58f659cfd3946e61056b1b2a11c574b2769d16a78a356b6c0ebc2a0b8f624a6e8ef4ed9c5d791dc4ab31b39a4f7df1874aac782bc4121b3894e9e35b19647b249da55a51ae3bf62aa9c2c0a02fdf293c7b1da455ef25f5dcca4a8631e1e3252a5a6e77a2c063b4c66b218544f0fde378bde469b00def6554bddafc8330c764837e36ce4bbec678d99b08f52652c83856d24fd03afcfe579552a523648c15e208cedda6c073bced1b2a124b19d277a50ad9fa766492e464a6374f197e4a5136ed47749e51ec4b851d2095c243768cf1834d997ef46cf)
(pk 7 20 0x836b8a674c1fa80f2ebac2ce8b7676773ddeeee59d9605895943e05c9248ee1b3ba0c68c9d9c3a6a2188e9cf5419eb1a95b2ce1509fd3767ab5d962cfbb254e93ca575bed96922e5dc1db20bea1fa755652bacff5eb6939b2b6d9dc35e56a9a8e49c4a259d776b8335b3b9672848a8280c0ebdeacbe3503a484b670dd22d2ebd27e3)))
(br 177
(pk 9 23 0x61235fb2c8753b7cedd24d86bc34d9072a5e8f83f754b193fc2975f6d2e1901905483e4165a0cbb4545ca731073b49b20ab61db2863868365b7d8cbac3e6ce0a953b418768181cbb4a6b3295b530c68a8f631f1ba4bbd52b9aa769aad14f05d4e944f71bb6ba0f4192b364e21eeb29cad8adabc0e0f5d4198da2371ae237189f769ba9c15aa83122a93c0e93b2c64a58506ba0f3185c27f1ab724bb8a7492911b0b188f764cdcb173674abac0f31a49d88aea99a7686ffe15e4bb67794446bac2ed50392876854d54f078ff3b5764554e07253b1ec242db25d6191195e5720c8f02f51b4661854ad985044d5ddaa7683b52496e85d3ce31205878ae144f630ed9732fd80e7f20816ffce5e3923d994bba4fddd66ce1f56c56d8c237da514b924956cca1f7d8918c28e2a6b119cd8e9c0cf56c864a17d377d8ad9eefc1fd5d75373153c9789e375cbdfbfc7623c161243955d2410fbec14b2971195d866c5731896eb522b6920629539894f360ce99d1b4dd75afc23410974a5c15153a494c2a42773fe1bac6ca9d5b278ad9ec17bf25575b58c6baebe129dffe4f2c8f6bf0a059714c90a6be0d9286ebf1d9641cede7)
(pk 8 23 0x337d73e718b933c1dbe32b115b21955bea205c8cff4152f6e55f90cb2aba70e81cbf6ce17b773d6df5365f71a1eec05172bfdbc13b292b829a167d360733b9dafb192c90d7e5eae8e80ecffa9eb01e0c6bdf0b0bacebef8ca7bad4446bf0e85a2c271e63c8331e5b92bacc11ae811829e15c8dfce309118041cab63cada4b131e239b1ffc456caf31e24a4ca9b5f8c58fbaf67057abc935949c74e142357c8726eae07009aeab2a9890cff760790cc12a93c4323df03cb22aab6060ec7e91b7cd714504b250805759555663d8b67454f15d6a70503874ae4661b15db7cede7))))))
(br 106
(br 156
(br 174
(pk 8 23 0xed5c5b9d0549c862ba1eadfe45d3956e61d26e3ab3bc06613b7f8af33b1e8b3687f3b4e8a8593ac655f3c579698fec8c6e77481dfea6a915c3f16d2731fd81dbaae73218edcf3bd6e4554e634a07f1e1e22bb38b38b3aacc7ea9573b9ce8768d97d5984ab3db99dfd6c1dc7818b3ff8ff5e8076736739eac986c82f180db473b1a99207f1e0bb9a966300c03c796b367f98c4f347fc98b30a18da1ff5c1d0363f2f83ebf09cd85057a99d134b41e8b5703f3a0f1b56e0694033089d9cb70d73b24b65d896fd6e2659008264b0e4336e8c5d2bceb441e633bdb3b460b4e16c15db6149c2ea683adb380b7e939cca2a6bb6c21725f075b674a13f60fc02435d8e89aee73fff3d5b)
(br 118
(pk 7 25 0x106779bc7b0e8fa6c037314cedf62ce12976cab016a899be1e25270ff4d70ce2115532bd744d6ea813683d7a14c94c773fd10e6b7e712eee83c4df6afa4967bac4a539cee78f378f69b5d6092649552bc35fb969f6ae0a7f)
(pk 9 31 0x120dc63c6f27496f94dd1a0d4c537fa9ad9bcd19ddbcf16c0224b3ce07079b45aa2a4ddd6df49dd726ebd0515b3ab38531296bb6eb87e6f41e3383f0f65763c486edf2c82baec37f200d5b1ede2c796586c6fd614fc4de0a3daa9cf419bcfe4ce3f31bae0a0b474fe5baf0ad9642bc1a9894b6cf0aef7cea60b46ad513719fceceff1d403f57bf5de6e7fc92fd1b68d255b07f9dc3def8aedf25f5d71d7a6b62ba18fe40e3e49e79374187ce60fe5aff0b4f171ac8ffb38fe47f2ad8f64ae7aeb4df0c49e7852ee3ada8f6bac154e2339fc83a255b63db79d27cd18ca699ddbe28129b6712eb9ff878f00bb60a091f9fe1e019d0e936369d034582d347748b1d0ea571891ed5b0e8f6318fabc5c39c496cc6574597a13e7b546a0a3bf62a875749696a5dd9e7309efab62e454370b6ae4b7ec3feab9de2b736a74382e5aece257df3c9243aee752c8da74a64b446e6ee8378b31ea63db9e9273b98e7dfa7338a1ca156c4bf65dbac0bea5f390d84025b3675d3181fcf454299d05a730ec59ce5b0b61e5d267109f3d598a68757121fc9d0fe4e9b41e4ddd05c78f6fb0e8b8041edc256adb8e81d24c32691575cdec293828b51704915037fa9)))
(br 174
(br 72
(pk 8 26 0x251ddb379dcef3df929de748189e3c57d52fc3c253a26860fc7f275db53bbb45b075b9ff615d5fe0974513afb61171cc57b6bb2370ae87b731fe22ee3ddb7bcaf25938f071eed929ff670a7cf15ce808c2023ac639f1e573bd877f90c4c37616a8056e4ae78587af62173f27329baf8f00add3395e551fe83f610a97764e2d0293805e085c5773fb0b7b38017dabf3c737f002d94b89b4085bc7a4e0f03d6a62ec9ccfe173a3aec2ffc798f5ea4e99cfe57ae804aa710315cfb3a7f631ae554b81d37157675398cc52d01b6c903ac1369de01574db54d52817bce693a5d4e0b01bed48fe57e58d19885c5b25764fe6cba4141624f7e26f78b61725e784d4abd760155f971b63c060bcb84d07edfadd4c06cb4baa042ecd39b1e74c7c583d15)
(br 96
(pk 8 23 0x31f3624adc92bc7693805db7bc1649573f83c29acf0595ca20f3fa4df9d156374965f6d18fcbec6369cf63d8752d5b07a498cfe7331e2f5dec3a3b02c3f8f3fb5486f04ebc90a2bbd89dbbd4d9098dd9a13bb915b4c7c9ce7809fc4956caf2b83e8cc798f2ef4777970ad96c56cbf9773e6c02630799a77ecc2eba4ea77da5d97dcf31a93a59f5ba51dee7ab693f18eb74b1db54e33a63d64c6c201c37e08752d01addb42bdd6cc6fe3fb9d276a81b3adb68fe0eff616c8e7d9e7f8b0d96d78259c942c73523659fd185fcb52e5243adf3b9c6d73ad8e954e36d3f98c37bbf4df9cb3e9ce331e19203fa856e6d858f2c98ce2e929782731b816023f)
(pk 9 28 0x2f4578afea0f458ec0292e315b631f83fd5058ade587adf9de2b60201a2a6db73654c3a6d1a95b0d71ecb73dcee331094962a21caa455db1d364c4afcbe07e07f3d96d549382ebbfb3ed087add348ce35e3bbc1399b48ab1e2995e06f5b14e9acbed914d8addf6630a7a8f463656739e7f68fd42dceb9ef04c6fbbf369de3fe5964ec0ae454db7ea675365921ea9e21e3c115bd182b2cae7f5331501edc73430798f408ae0352370bd31c780200b6453e9738d94be4579e2f435bd517b6da9afb3183ccf81df6738c73a2f9e3b115c7988771b12e8d24fe008938f1f0ef67059b40c57b1eef2de5a536960ee3d97aaa60f7d98c3ac00f1fe08e8c7e8cc7b9f97d6e298c71fb38ff96367c7addb6fc3a1365b596a778243d57d9b395b6314d8f68cd5d9ca4068a83ad93fdb60a23553039a363eafb31a9d9f6841b87ddccee2498e77146d02bd458e82c6c875b8ee4d8dc4b96bb915ff05bc7b5527008b736e3dd76ce019b04ccebd0b2caa7f3555e1b948949bb70af6ca9a5eeced5e78a6b73455b26f2f977a30dca69c7886a8f9b55eeed73d24e6bd0db857ab6077532563cebecd9d8c1709ffaed1b456c43b1b552e1faae732adb767058e93)))
(br 135
(pk 7 27 0x16e01fa9babacfea5b8825b5d721c2fce29072eb9b55865d6349cdf73e3cffa739c52c49cce0a4e5ebaef78ef1e1f8d4aa0f78b0ca65f1e1f9cc502a690e527fa36c6ae7967057f96a57319fcbd0f9fcb0d270b9d6cecb31)
(br 210
(pk 8 33 0x76aad5b1ec1e235d61faaf7f1d297d82c07702cc652fb2bd76b35144b95b3b4a20f7823d95da8d747446baf0cbaf3d60d97c373f90fe2f2d3d57a7fe3d4d49c56d29feae52da836436773a9feb27fa0bace0f688ff75b672e859f6877104d5b511d0ed68123036c443df9fc81db75a2e2bac16677fb31539febc5064a59cdfd032d63c2b61fdf8ed1d2a9eb5d61dbbe833f9681313fd78b6797e733ba9c1e010ddbefd699ef0427f63acb63c43b7e5cc5b3838ada5a6ebcdf57ae88d4d297d9fcb1ebbbb88db0c9e7c5d93b71fd18936d)
(br 216
(pk 8 29 0x90be14a171da939a43dd134140b7722eeb749d52771789fe7671d63d962e82e95c6e2f05d2f163d75805963a833fd68149db3e18e85fe4367749c02e965bd4ea3af058f0b04ddd0a4bfcfbbbdd49dc4fee93a83c760165bc163c75b3839eb9f3f918fbf38944ad83d75898c795df77ef04e33604ddd1b0dfac51b2cea26829ce07e7aee9cebafbb5777e011765b777eb1467567d0e7fa5dfd5273ed8f295d6533a13d6cb1d0fc5de2d9e5ccfaf415b0e865c874968133be1bfc2e63deb45cd1872f7725f2f8e3758e948b3929ebd1f394deb7596d9e9a12e172a8057e3a0b1194aeb493ef0f9c7dd7e8d765311dd67ba753fd6ce93bd5b429c7698c1ebadc459db5775e9addd61b2d8f13415e27f2f567dfe37)
(br 222
(pk 7 23 0x9adef9da05f672bbec1210f7e51558ea0e2ecd0edff2bb455b3a2d3fb6e4c3b54c56d67175f61ba1c7f712996eae976d4ff456dfe259609d9de2a72cf7599a28adc9b6a3d89a59c373a989df8f2ec24374b4c556d9fd2c836075ee8b6eab3342d9c467284c4ebceda3ffa8263fa0ed1828f6daa9c86535b967bb9f3f9)
(br 206
(pk 5 15 0x37eeaeb2503989d4ff4b3bff9cbd04db87ed9c37)
(br 60
(pk 2 1 0x5ea37f)
(br 228
(pk 7 24 0x5bf8eaeb493194a9afb2b66f63f7c3765f453a9eb78b8da8c4b8954e3885038e88797dfcd67771b19ce0a286e71f65c47735a8cef1ed84df4a6fe8120c9dd382730dc78930ff4653120195b59c262e340a5a4394a1d7b88ea5cd1683adc7768da8d9dcff4376339c104f7c3f17c301fdd0394d9dc372ce2416da7531e7)
(br 240
(pk 7 30 0x92eb7c6dbf3bc769280ca63d897bc1e0a2b78f296338e3a044db38afc36fd9e136fb40a1f9cfe4ff41fcadbef7d8f0fbc40e123ab726e32dd443f1b73b9671739e56cbaf03b51d661c653e7ba373165825d43f936810b)
(br 66
(pk 6 17 0x25b3843a5efd3696b79dc2b73759f8c5ab9e0630ced521b55b21dde0b967bac53669d15bdf06e535be8103f4d6f7ffce8b49f3bd6e837aed)
(br 246
(pk 6 19 0x4924e11ed6ec787f44930f60e51167baf9dea4a93807719dda958f6815b89a4ef5ba7521c16edbb265a3d6c0ed021b9fd711371f390e6f68d6f74ff527c32ef826d3f9)
(br 270
(pk 5 23 0x2513075b0d240e1adbedd16b1e015d6f5b1d36a5d59b3b9777dfe7fa7531e7)
(br 252
(pk 7 22 0x6f89b43abb476735d7b3bfbedfacc522d65f3fa830dd6e1ed7582c41ace832cf363db0aeb63f40b3bbd6d9a389eb7bd954839703f18efdf04a1c7f6f96fc62e21c9dd2ddc6adb9e3d85f137dbad92826d03771e21f6a63c1cda10ebc7ebb6f89dd21c49bf5da8b3fd2ed679698f380abffab2d27)
(br 165
(pk 6 16 0x367439fd03a5aceed1b40dd6f982073fd78b67e77a8af59843f3ba809d9c0e93a5a4f518123f2194451ab33fd3149da05ea7504ecf37)
(br 171
(pk 6 22 0x1eb490dd67167b7075b670b9ff8d9dcaaab0d6cba2cfa3458ff75aac0eda83adb3ddab3313677fbce677c33ab2d27)
(br 189
(pk 5 13 0x48ec460f2b86e87e71da28d9dc160174b7ee8e92bc163cc77)
(br 195
(pk 5 13 0x5d7e1bbf9becefbe26d03be269b8efadbdee3ba7fa7504ecfce533f9)
(pk 9 27 0x17735f9423a626cf861b95d0e833feeefc4d3757caae293743dece5978828e23e531d539881e264ad9cc78ce309acc138fe71eb2b6f54b5c416fb7bc023a0f5fa0a7f09ab80f71775c6e2a75faad825426fd6671ece05dc5fe704ff559b67c338de259c7f9cf695b5f8f6570dd0e3d78f1cfc16d42a1ec3e59cbfe31fc0596f3bc5c6d9c36756dfc460f1d297db1e2e4c9ba982b62e7f4377f059ba4c27c6f1054925e702be09812e8e311afc1d6acd75b1fceffbdda03726bb539282eb3b40f3bc15fa35b08bcee75e77198a8a0473d9cfe6bb4398bb11fe2651719feb1e1bb40f39882fb3a4f86daa8b4d9d759c67b7895c5f9ece783cb394c8cc44bc6acc56f672b35715bd03ce05f7e5a4b71edae2d01ed5b5f946ebde5f8783ac3d85f384d5c1b9cc28ea3dece4dd282abfcc79d5b6586c9bacc9bed43479dc377eb2cf75e086b6d9ebb4ff33bb7ee87e6f1ff74a262f05b5576ce4acb49da070c7f3a39db3932cea725bad8fe904c9475bec79d57fcf6e02ecef171afca4ae830dd6e6faedc66f78b51a9601292ba0d270dd6f862bc054f60b295b86e7f5e24cb712d023fa954e5de310eea59cc79c4382b8f0adbff82ef)))))))))))))))))))
(br 156
(pk 9 37 0x3f5954d76f47e9cc3720b54e9b58f4582aba5a49c312b1e25487ba74950a4aa0d85cfec1dbb4e1db55fc36fd8bbb60e724eb946a1dc78f92e176f1271fbe3da74052725c4aae6d0a863ceca942df4b5db37928942a555385d273691875946d2bece0fa915efb0fd0623008fb92c26f11dd49dcf16dbe43929ccfb5720c83cbe743c538a5e8c6d40c7f246f6742896e6e0ad9c3f46e1d4be45935aa7797e97260fdb43a9493bf8f120553b45d937b082abf49c76df4b88b93f64a3db9e12e25f99a7eb5bb697e14e9ef4e6f054a47b6ce1dfb1d52b2f92ebfaf84b9e86492dc922453a7345979e73e6cae53e3c121adb898af84434a1371e7dc9c356f10c3c835de707efe7409b71cc7e9753b7ddb37b0cca7fcd137cf39a4bb65207fd8a624aec785f6738dd66a9293ca2072a995db209b57e0f8781f533f9758797a462d5cf971b3f3d842d083cf9b36abadeb55db612f4de3b2fc77ed52f1e2ff1edf5d6c2ae1af75abe6d5273c29be36dd64339cbba217379740d5dadedf9a21e5d6ca5fe5f345ccc2a4bf3daaedf72949941e3e6f81e3e141f04aedf83cae8702bf8123f2b9fc1e0acbfee6163ebe7515)
(br 174
(pk 8 28 0x296579543a256e75c3ac866525c1f5707f9a5bcdb9e35bbd242d36af4205a3f0f8da9dc97171bda96a60573c5b968920ea5ff9c780b2fc083bd9bda67e3c0c0a860ea5dfe55f3287eaec2cd39abee96e2ee3e5fc11b43f1f7741e2d82a8fc781fe098fe04bb84cd6173d22d7020313415cc1fd7ddb03cbb8f1f5e92d71dcdab74a04db95cca8a8c52584276731e65576c9cda9cd743aae020d55e369fe71e2e1f9cf018be05016ffedfe7044d76ca6bd0a7970bc08e5ba17b757cfb2e9664babe698f2bdcf0fa9cab365fa53fce103c2e1fd9c0f29c9c021cfd9c1e3e0a4b8ba2b86619c08ec2e5849e9e49ffb38d40ecd2c805364acb36a4a354d81d5c0787eda62e7b554e454e9ab5f7f07cd5454c3e7a9)
(br 84
(pk 9 31 0x9273eeb1d0f8da06c79f6860127721c834544d8ebedce23b749caf9ec7535d827b5759a2ea99e71053516e6a0e5fdd76e3ae76ce0a712933ffe4d0a4e246a3d9c7573db81e4852939e5e0a4826a0536a58eb2fe3381397dbd0e739de5167cd0aeb1bb5fad2741c3af0bd7d61f3810f03ac49a12959e9382767057eb21f8ee1d735fe4de35055d787f475126879c8749cbd5d379cf460bbdc9cc67170f9bf0cfb0d43ca40ebcc77038af715b6921a8521b9cff2246e4c7d93039d43f968389483cc12bece6ce24de31dc1c9b3b8d0e8cfb1f859bd64327cb8bd0dfd460aeb1d4ba98a4c7cbe8119a07c18494b46b3f677f918ce0722bce032a86e0105292f533dfe6e86338380c86e92beeb3b87c51bda734cf4d6c942e0a75facd9e4ed91152db6d71e36dd64be0a523647dd24ba1c37702b7a7028f6070eabbf83b57586e6bbc14b536e737ae9305e0c6ce595d6af93454e7430fcf5b3b8eff8baf73c6cf759a9a13673fca26abf03fb474356f1836d9b39ecd9c2b1)
(br 135
(pk 7 24 0x2dc4a13b757b1ea74b90c13529707346092cdb452de36a361f669bc94ca35030dbef614ff7f01da30f01f6b74710797e77f93fdd41806f59cf4b07a4e012aba5759ce6a4a75658297ad9d86d931)
(pk 9 30 0x248281ec78460e1fcab80ef2126b8af8443e3d9f3192054d983b39be7b57c1d07bf01ebf7f1d63eeb33e43db9b39367b055f975dbf3932553814a583e4cae17c1ecfe1bbb6e21f6815384dd603ba1ed7a2eb57d9c2cee27d6f57fa6df42e96190cfed92ff1e67714930717b27659a8c0e37bf85c6b0a74ed0deced5d6057f03a9dcf531a0649273e1da7aab8ab25f628e3c994db5311cef6abe6574a6d6dea31da59ce2da90c8d4e05981cf5bda43f380f4ef52bcff74cf89853890caa6f782dadf807e3c76e9c4a424af6d4bd2194eeb02cd76b6cc770e74f7edae3c39f388c9e3a6500e695e73887072788cec675739eeb7a9fee977c16c9ce077d60b81f679716e250535b813fa5a415b8043e3db080e1f8287f1ebaf9ca6e81b5ffa906bd78205573e41f7fa31ebac1e0b4c79cbd6587e6f2095d9ad9c067fa7fc3183276d14446b755b0964e2571d309b395c5f5d6f7286e1710e14a5f661d12eb72b1ddeaab3ec14c08fe74994d5983676986db0ed4a1db4e2b8ae38b11d7f0529a9dfe4a3d9d596fb5677e25d7593c78717b4bb7e4c941c43ed43f81dc41e3fa1c750c6b9740e62753fde76d35)))))))
(br 155
(pk 0 0 0x0)
(br 174
(br 114
(br 152
(br 135
(pk 8 31 0x8630965bd07590e61df6359e17b4799d16f794c762d83ca44b4b86b474e26f09f95679b9f3683ce095ebd082d1461bbfda306a59d4795d2f7ebb288a37fb4657855273fca9dfc3a40801df09d2bf2c2f83a152fd9ab29c3a05a7ab4be38b25dd59f4ceea23b63a5d0473e12655a96de948b655e1608cb21d8c9b0327da37bca61755b1dae37dfd274b95e26ab29b1c2637673344eb1f6fb46d5765b42cb6a9dfee92cf41398502a2b9d68b7d2f4b458b602a8f847fb54aed028ec60d6fcfa5ea5deb969399a26630bfb3e3cacc13e6a0f67eacc2fe748663b86e265fffa2d33b1cd707)
(pk 9 31 0xff25f652010d6393ebf36807db49d5aeb099bf693b3eda96709df94da045594d1cd586593e4a2df7aba4bd83da2ffd146d466086b697ab1ac731ffe06d5982c77d31e07d274b94b1cc14f9b26d0d5f939231d5b079af059069c3513289af497f3a4931e157742fa8dd967cfa2bb057e357dbd78964c475317acd0a804e98fa76399a34fe1b09a198cbb11d9b569201b6fb695724a3a8cfa55df925d9609481c984d9a8266d3835c35304db5f78e0150f3a3503a6df634cd0823e4dcc35c21eb0d6d496109b268e353acf83ac7930782ad7b408d7ff9f55c3ac3039cc3aae1ae11838e036db4e1f1af9b65bf8bf92fb631b57e071a93ef6bb65102fec37159bfc9183843b9ad027d7fb3e63430a0a38f2e6329ece0b82baa0e97e5526bb8f0d7f96dbe9822e90eec82cfb56ff1db409ae8b352fdfca4e52b6c6d10790c053a356ab6956c7bff672fcab7fb6b9a03b9cc66e928aecbf267f6ce7168bff5a8cc12183daa153095bc703))
(br 164
(br 135
(pk 7 20 0xa3be34b7d3c7fd53091e6e38ece29dfdaa337edb3554c7f6b82d9d07b673d6e30f91c6b1c570b48ec767d2756635a3305e2d9de0b7d54d5522fd9fb5b3f8a328bfd760cf630a8fa6699afec6704af294588f6ce532abc13536714567a394d8ee37821a820d576073bd21bebd2bc6a2985acd4717ac6278968c35d9d6de3c120095ce94929ae0f3f98f4197)
(pk 9 28 0x35e7f63849eb27ae99fdf10356c709364ec99e34e99b9951695770dda36ce5530c763fb0a50dc0d0b4acc95fc372fd8ceba9e66bd6cb635e863fe8c3fe8f94b5b2181f3ef77b572992096fb313bce2592aab9066c0a4a8d9de52c2657fb670de9c038d7d3ef85fe18d65d86ee6fc92fc6e27e8c17f67c782cf66ddf1e28dfe1b8659388d4d7612198695a36ce7f0a863ccad7a57d37c9735e5b3e92f7e7f009de250f56c7f53f821de0538ffb953765afcca0a93cd939deb029be9f1a3287b671b383dfc35755b4a525900b18ad85935ebbab6bfab32948746b0c3a146bffc1ed1b672182a1fad65af14528697a0a2ed2ef9487f1ff67125324779442a7112a7b19271c9215b3a0abf968cd76ce43550d723a6e9b21bfcef03955fc151af822a936d9d3cc3e730daf2bcc661854dfff18cffc33511fc1334338e1a855b39342d81c48c6cb8f0303cd9f1e63d774fd5))
(br 173
(pk 9 24 0xb2922ce2bb8c75370cf18e9f243bd2cb6d11d0d9f0a748ae9f361b49be817fc5d0d093fbb23fa396556ff36877a427f3f249d6a4c20ce4b78f1b5e02aaf7e7bcf7a7c6d30c2a439cce392e04e9492775dccc0b9de5395f5e24c2be4b1926fc3bcb32b478f16443e3c6d92bfa7035278ce33bf04316685caf6a37faedd9319493749ff6705c8dab9b4069d9d6584b4dd5da33983594439868dbfb2f8ffa32ce1b86b18cb7f7fa191946fbf08da1b08f97ccb1de182ac66d53a9659cf58af581296e6f796a9b3a23b151fd97d218d1f8133ec7078aebd7bc68761ae967c746e14613b18614372d165705c9b7f24e6424731a1bb18761ee9f100b774774a2da3047a3b18eb082c5798cca4e122c8df1e06a7b1cbf014d8283dd921ece05659c6c6a452c641ec6c231b5e4ee19e430358c8efff11c17fa4d833fbcc7ece4da974bc1268a876634dba421c694ba4b2369462add825e1e7c6d7d0f9fcb5b5583ccf8c559204ba5258e17c11eb7826387ece3188ae7c6e22a1de949ff30cc3335dc3710e8a84d27c1115d17b43afa1b3a7c1526512cedab46e511e5922bd38f03)
(br 179
(br 180
(br 145
(pk 7 16 0x3368a7d7e1fc7e9578aa9f253519d1077ff7eb55e3c1e195d90ee75f894ec60ccf7fe131e0e7fa75e03ddb44db01c040d199fdb3b5e1b3e7d571e4a0a3cfab60098f441aff36c72aab453fc63087984ad829d46c0febc12e36d)
(pk 9 26 0x18f97382172927c3e15e5b08eaf74e085cc32bcc849486dbfc7c67ccd97dfe7af8c1f56c3b2b8d3a15e83b38c795b7d928cd8ef5ebf27e5fc11862b8ae82f5ebfd9c965e3618abbb256d8f0f075821de3365eb6df3d6d1a9652bb0d6d1880821d3e7193b8d0b9498f0f38d5b1021afc35d29325e85fc4ee3e75a309ce6d9f082bd3e4f7f84e0bb65c671bd6520f46d28686e61ece5536989058f630a574c3cd15c7c4f8d3a0b87a36010e86efb096f86ab64bece63ffcfbf041c6313e7f9998a8fd2b60f3a1b9871e01369ffc662e530e5c071f25f673ecb61d53161fcece3d164a6d0093f2fe251e765ab18da3e0b7af11c3caa3685c1ee0876645b2758ec3e7316f1c36d3b84847d466d16c1eff788dc0f1a3689c637f0ec1c7fc26139f8236ece523f8c119b131afdcee313f9f4ebdfebb63cfca5c94c2e6d78736345b1c330df1ecfbfcc7fd81e36092acdd78ec37470758b3559a6746cc6349d63b7f1b2fd647039be1b5999f7ad2896ec13b6778b8ffc28c743e73534373ff28354ab85))
(pk 9 27 0x286363c0c1ebac2f133e14355ded7a138fd6cd9eedeb5408766320987e2e73f580ec7bf5b6721a2dce1986606d9c8e12fd6af6fdb79a63e9eb33d6c3b1bf605153b084ed12927c5185c1be53957f7a129f9cfbcfd6616eeb8c57acf6da536778b1e1de5621a367f35eb03b9598c4c6417f1046fe6db6036bc34bd0b4accc6729c53bfd66c694bbf5b03f59cb81206b3b2d2712e7c2a81e3c2b8563d04cd01bc58494a4358fc71fc121ec46185d29b402c2ba6185c3ecd2b60609719cbbaf1a172bf341681a94c163dce512cf5999beb67ad9ff7c86636d9d184ba2e97ecaec799f3aba0a66b45a39ce8482eab370ed4080ee0b453a8af41b3e84b59c7f4320db61d87826eccd62017d9496ed6c702c32bd2894eff8763718e473d6bf39b6709076fd5dcecb186d9d7a76cd036fc2d0a00e1ec7f29eb1472e0500efd699f59b673d673095f87b7c077257f0bfe55e84b381fe2958f36b18d14b87ab630bd7746f9b3f4bd6bfff0a5676fbfdc6166cd318d09d74adfad86cead83ca49584349a5dc33f9fec699c3b3f8904877858e1b92cc78ec1cd1010eb8c66c33eb676d0307d7ef103b1698cbfc79b395f95eb61b95b7fb14f))
(pk 9 29 0x167ec0a1e0732986d790e10f7e5d9761475671ac81cf580e305b4cce82f33cef19176a2d376881d64ec249e3c74d58082fa92ef810cc0ead87bdc6daaf94433cd09490e597881c8e56c98d1b4b34ecb16de08da02ddc7405e1aba2c6dd1702353d64ddcc99946507091b4685b24edac77bd9f038da3f54b2773821f3b329cc02511b55d160b8be1e27c4c02510b7e0b5e35ead8dbe32e1af2c932921c4fc795b782c60dcbb97763097657e939eb668b656c0e0e878dab78be9e08369330f95fe7d53835bbf1f594dba41fcf876144f66e584c76c2d7a2c6ebd946593ef7e12384b4b9b4ec011f10235ee6185baf3b49e6c6193578c3578383e6d6f4b525d5d1632a08af7d35f8f3a11d3e3fe758343bc363c7a10f875953e23f34321a8da4ec796a0111e0fb3d8cab121911e1651d858c341b896393c636507f028a8704170cc325c3b35eff0a0103f09c6373a0ddf6ac2ecc786ff5fd59eb2622bc0809cbaece8772f0cd4c20e1d56de0bf84de9cfe8a8998207d18a21fd645b4b98f736107a2ac715cec143767)))))
(br 106
(br 164
(br 145
(pk 8 32 0x3aec63571b1c8ea6a2bb61f0382adc37364bd5d5b8d5fe7fab7bc59b8aa670672a853bf9bba5276386e7bfc161cbf6bc4ba330fb39cc39db6973fc930e8613efe5112cd900b8da8d14c4bd1d0dd6ec6ad84bb39afc33ae92f791ddb0dd856e010397a0a73638fec61e1cdfd2e760558e55cd8d09468587d78636d56c2921b95b6f894377fb7c6a97e712adb5e8258de086ad92b31a838c57536978a492b6730384bfd8fb3e3c3a5adc9d5)
(pk 9 25 0xecbdf5f86a9dd22db1c241d0d2509576fcb83c1d4aad996150a2c29ba56195b2db15e498cd96bd16ba4b98c3cff0b702fe00ae1bfd5d295b6fa9c4b09fb18dbefbf0475f0c151a95b06b860aa9aa76382c2528ec7d49289540f771e63dbe1a63d1834356be291693b7d2e1458ddb16d276bc35f7b38ae1a64f3db98f0ffbffeb77786ed50d3b39b3db66ce5b610f97a8a3acfa4e578fe761bb541ecbe02aacdff46677c7825af6dc2aefb8d2597c0228c9b5b9457e9f5c7fed55fa6e1b8c6df23a1815d1863b725a5ee8e2bb6ce6cfa371adc8e939a353450d46e5be3d24b6d0c7fa5d341b8d5b22f405a6a2187afd1c74219deb9bf6d92d1f1ff8f2db6712e130809e0bf9754cbb9a6f8771e0a521b8150c5b31fe08c61ecb6ced79e097f8fd53ae7f346d9d5e66fdb55279387cf))
(br 173
(pk 9 27 0xe9e792d3987ef3cb398db3815010d7239392ae74cd815a73e94b2c0d9d0ef883be2968498cf066dcf53535b382d19312d5cb3b6aa76cecb6bc3670af837e2dc690dc2ab98c2ebb03c2de2d1b6763a4eda4b5247415ceb6adc870dcba3a3b351859273fc124b1b67261d533afebcc5492e6cbc7831e597890df59d2dc2df6f05b3930377e9b84be94909f5d979a1b4fbba6bde08def1e3a25bb2e79cf0a4ca5971431f197a0a430ef8a6e4724d382c9234da8acb7f04e1a57068ae75d2c2bf5385463cd0925a3b63e280fed6f1cd2cd7ad9c6aefe0eab9f5976fe8678b8d6ec784ee9ff22bae1b86a2d4813854a4a61d75c375b83d160123815ff0d179e349fcb3b813ad867ba4e087e526b8ff858f2c988587f31b5b1fc86151fefcfe59a13a9a1a0f31df6718b1e55451dbc4c278829a4ebde529683c251476aeed9ccc30b31c68c6ff49c1ec798eeb5b05d9c9a2a2fc4d02bc12678215c790c9391d15096c65fb6a59c3f4d85bb631808157837407e38d38dfc0dd65262893ebdb4938a60a9d312390dfe010fcc7cf2903)
(br 176
(br 145
(pk 7 26 0x336ce7f9a97aed9cc7f07050ec90487581e0d3a0726ad8158d8046a593985c1d61a477bdfc74af49d8c63b72de2b347f3b00e7f6cead98f25ef075bb60d44b56c1539e10e86c57823b66a9863938635ea43a164542cb0d4c530a9249984d45355d34c619ab78f03ca47f636d)
(pk 9 25 0x2b6da92cd45856cef10d7ed2469b4b55dd6e6bb0848142c3e7d399af3ff0daf459fc248e1749d8eb7078355b059d290295d37b3930c3fb9765add87c13eca583ced38ada98da2ddb4579de3ec24d9a17c0b65ba385263ac2aeeca4e138b0594d963bc783b659d237f6c7c502bc284e5a1fb161f7f5fab63ea5e9ca78a197b3ab60b2f42a61b9a8aecbcd00596ab94d7eba5370f8554fe086bdffb25595d9b241c156c1682d4bc72f5f63b16c2e355345e8255b1f997d1c56ce878d1b3e1761b1db51abef67539ef3a4b14edc56da34dd159a477d82ce257658ec3b530783f27085917e86c0a4c1f7ea7739f59b86ec853f065c8b24ade3ca729a9e780f3a1054af0bb34b3b3b08fe6afb65949cc8bb7368ed14fb1af163d8c6bc38d561b87f87977e8a1402b70ff3c99d5ce6d9c330fca729b5eff6ce051f4539e3c591d8b0e91cd79309cb92e3a1e130791cc2d7b1ee795c758c49d6e74ec13e798ce2734503a9cc36bd49965746cc20b1a9c52e26573b296ce3515))
(br 180
(pk 9 36 0x7cf8b3368b66c87d85270bb1ce7fac060f33eb7253183c06344f9768afcf2fc2cc3bb3c58f28c2ac6e5037457525731b2f9b2e2ae3bfeb35e6d6f8ec1e032771faec8cc4b73d849f52ce6172b68e11eb335dfc4389cbfa6828ccd772ee73a198c6c783ec37398f19d667516dcacda4d09aa31a7f5a4e6c9863a06d5de095b157758c1db7258b77fb599b273cf887567a8c78235b31fce8acf985aebf49c6cd34cff1896731b83a37f5b0af860bbb39ec7e3959bf9cebf009fd4d6a34b8ed8e055715b6099bd97829396ec652346bc3aae382adcce31ec380533a4e3f401259df1552fcc2fe93b3e2b829cf0c354dd9c73016ce616dd59aa04e0e1827c266f5c023b57334e9b4f04e7a5632b6d9c2e8393bab95b1a1d975e2c6f04154d45c5186075736b8db3cb8140b743a970b6145c7fd984df27d2b8ee696ce1381c1a5549facedc06eb36ce69d463d6f7ded34b1c35b28c631b9cf5d6897b1d95b399cf7f454772ef88c7ef8f837e3367fcff005ae3ff3aeafd762d8eb2f97e6bb9d76b3cd2fd76e7f25ba396e37454b89)
(pk 9 24 0x3eaca5bfd5c743e6371bd6d6e53df81b9b9aa32afb27afc22be3c0dc51d7baa44b39ce3739cf9f03af1c7f68b6d8d7e394612cd2ecd7d665faab6881e678d783aacdafa698caf19b8d8e2815d1afb6caefe75cfffaceb82edfa68ccd9038a04b5b19b6731baed1cdff0d9b6c06c9f376b3ba678d798c1b0795ba730d5f599aa33edef714bbe3b98ee33f9a0b78c69167e356633365cecf81ffcb713df876fb02c3c0ba773ce71394c2dbeb2db67c0ee96986af06ab38a1234ffbf90e61fa9ed6cffdf0d63a284bed1d2bd7aac9596e3369495c6bdc6aa121df8dad81dfac0fdfdeb628cd9342e36a8df6c78d7e7c35e56c1e346bf0edb02b1f74cee14f3f6df5ccd31dff679709a31a931e4ff644b1b96ec7053cd56c3e28c1ebb02adfae0ff9e5b65173c769586765b426b18adb827471c21f58eba554555dbb251a5a07c786903f5d848663dcc163704d35eaa66b0b1e4a741476accfee7c515b45521af4592b0e734bb1e59d9fc766ece365c61f82ca4d2bb6f82d1461b9cc5adab3d9c16bd6c377eb7f1236712dfb1d6791c370f81dfc1475860b63cb5b49c272fd7adf3f92381fae05a9ff03)))))
(pk 9 26 0xb71a3737ebed9cbda6928e8494e46c1ffe3a3f54ec2c7b2c3f1b85efcb7439fed6b6fae0786e5f2377a11cd8675d6d9895e4ac7b2c4784dfb1c3f0b4ff3514a78136e59c4d919f1efb5397aebb1ce7898362dbc114a9a1537fe5b81a5ee84e1aa998e1a35e043e22a03daf22a6d0fc276708aa5c0756fb6a8d01e6c031db0b9edf1375c2eff45bb60f6aa4a9acb7d8ee3d5f09c964e534d5455cf7f94d8ce1f6ceb6f408ae35851aedc479f596faa7f9d02033100dcf1fa5d9663f1db3ab30f9fe8a84e1253cd12e8a806f9f4e99e366d28b0fb3b556d9aa9ec2010192499be8a928788ae6a6c0e3287e078f9d36735006cdbab4edf3046a6b94bab2503957db4543f0b87f2c1f35e46da048253d668a9265c4c416083b92941d939a351a35e1b436559cb4ed029d7b67bf6ab1c3a3e14cbff3f583a6dac4b5f3fc92330fd76626b57ce8a30e8dc93843aaa3f3b38cd0a825666a259b22ad5577f)))
(br 156
(pk 8 26 0xf58243721dd5c087c5198f6f5660378db9e9a7125296fb3e1f29b59afc2e4c1527b34a694a0c64f6572494b1e3a7332eaa9db36f84e0cef21c0e5271a68fe9be57bab34e2577d82f0234af45ed66018ea8a92b7db4dfe714854bb4f10e7b01d45744ae9b93faac782a4f1fd69291156d039654e71738ddf587ca2ac785c3e512788d7e3693ed257355eb0eac9c4a487bb8a68bd328a867247b66b670cab93d4c41b6dd62935)
(br 102
(pk 8 32 0x1d792e05fe45185cfaba436aa5584e6ecb345b38a6c14c498836811ba2a26c46a76811bf8202be53612174a8b6cd57cc447f64abb87d64c0e73119d9ac23541e75fc9f4d5a75b613bb8b659ce225bd48a9250e62643a349922a662bafcc4d4627b27822b3388a9d25d553886872cb7c3b845b018afe08d44612a3faaec8ec4652439295c0ec2f051b38b7c3c3a8266891e0eabd58b4086d57d749e4c25e080c945b923db78694967cfeaee7d73bece8d4b390e0f994a93c660a8d75f090dcd711896a71cd8925284bd02711eeeb)
(pk 8 34 0x7e0ce964036ae12a6c1afcc7f3d5f3fc2c90ae8393fe45700c3c7d6afa2c76bf053ade22a6dbb874dabf6cefb07b34e20ac46d11573dbd48afb1bacacc51a0f9c52c3d759ece79abaaaf921f20afde09f7cf5529a46e567c127b57c98a698fe79322aff3d739c2a73a524b40b544579ef0437124d64a435f87de093574f975b88af2770f94b689b5f8ffa6e1933682a1f0a135d7c082bc9df7823d9fe15a04da0e1153a0f0304ef07d77aca6b9da0415369eb28cbaca6db19a7f5ac681baf9eee1322a6625f4f308e99a8a803e099adfc7bae34a55eae05a055ce042b7dd034b5efafc025d7fdd659266a3fa535ce6904cd8ffb775ebf7eb26b6c157a8f6d02353229a324b22a4f53)))))))))),
(br 123
(br 155
(br 180
(br 161
(pk 8 30 0x43bb33e7ca4e6923853ea32c33e4af8ec7904bac667dbe25609b2354dc4ad710d058f49ce31cb4b2f8f27376c14d39a3436a9224d8cb7cfa4241a78546b8d71098cfac78893dca83348bad16b95c67552154dc5c35c9468888486e55ddcea113e4879f1a18fc8ebabb98d9f1b9cd33cff433dd236a78e297c6959ded27dca2120dde1057b9239a84f5c79f4f5109493e419a58f284e621050baed593eb451f364315fded7550519af5a0e05eea2c152a7fb9127a4aeab3e8af068b728571aa429954f31c845283ba1c5e4471abadfcd15e4453e63fa0cc8df2119173943f0dee44856f385c35a4fe95d9f0cf146f691c0bdc8393774b9c9f32e5278a77c476d3cc858f25fb)
(br 119
(br 106
(pk 8 26 0x2bb46924f54dabb4697836cf3fcbb556d18cc93e64743b889541a3366c760da30c6938dd15dc0a8b877ecd12f3aeae1dc70d7170fe192775da23b74d462f921222da69ae88848bc2e36e1cff571acb9bd626391cd32bc1d6205169685c0fbd31d7afb182ae120d3a2d91b735d11f70a335ca10dc3445b766cda3a22ebfa8751c24fea5c67d2d1ab467f4348e9addd0dc45eb567afdbcc2857556734aebba45da12c3ab5ed27d06d1ff06bd5647f24716e4ef9291c356d8b3778efab3d67f4ea551b9da2bb13fc61b674f7927bb11f70e1b9ee0e552cbcd5a3903)
(pk 8 28 0xd77b8e93da2bb55b7a594903bccc4e6550bdee5ef50ddb4b2734b82ccd8bdb5553779aed24bd0ff84589cf3141b352f8e035b52eff55eb8e8c34a92df4b9b429478f9c70dbac4f0720d8eff0b93ce0b9e0a7cb7a031dad06aeb0bf18da4a732395e3a9703b8d3ad759fca4891ca5e173478e3bf9eebaf42569f406e555351a7936557b97a01a3baedeb8d24b576d8c4f69b96eb18c17bd0ff85917623f94aa6ce6c712069fadf05dc176d2a4f2d42c6c8d9bfd72386d555d7faf4226c19072a1d225de538c2ab8f8221a66a535a0da63e7201c4f57a3c06057781f23be6f8dcd646dcc9b833dfdb1d765f65b0b787))
(br 105
(br 102
(pk 8 31 0x193292394a87e2a3de8674ddb47586696187c7d15596a9b76c3fec98e07702a8e877063e8999b26a672088ec615ef2ae6898233ceb83557bcccef8c3f1b1cc3fb9d1277a3a4da5f3d6471737cb66f55dabb490defdc2fd72398dd37c24747cec9d746e6c8ebb310b82e75a612634a66b7dacc74915d88c70e65fab18bc98f1d62a375c172387c49d74a3dd5e9385cbcf78e336ab20bb22a36885d55482ae7db433e60ecdbdec1c75793dc2efa3ab59ef47638fa796893e59ab312ac4d310ebf22d9485c8e1f2ac91d79b4a68b18a5040cf3fb)
(pk 8 31 0x34d8e63866e9eee51a8bdea3e751fe4e5d19471fcc3b866967bd9e19b92770fe31d173fdd24e269acf1f47d9f3ccb93b9fe0a98bed2f023a98e9bbb97c7038f2a73d8a8b3cc4065293abbdb1fddca0eb10936c5475f62e66345c0dd6338c696d178ae6d28527e50cae4322e0325d881f4497ad182e23c9c967f992e18b3c25fd752d1e5d6dca2cff7b907c5b9386f5e54b7f26c0c9586268fe5b0fbaec7cd31becae7b908defbe7ceba900e5516470872a2e3f11b21295d68866ae1c45ce495794f1759f32951b8a597cfa3a7959e1d6981b5875fe175686ee56a34b9b026b74f72b833aeee57f4586406cfd660bba8eb44d6f334cd9049e0ba5d8c7f21065ffee4f66a382e475214dd1f9c0b343eb39e7f67f4f7790c1ab5d4968bccb389df))
(br 121
(pk 6 16 0x95629729146798546bfc974f2378e4adc9a28627a6da2e50559f76cc6faf710906645ed3)
(br 175
(br 111
(pk 8 29 0x1ce688b65febdd65f0d1cbaebb35e6caf320bcb532744b6efeb2ee39361a5b31c3e9b8ea38eacffd9885ddf7d7fe17b9cc58e471f99a5e84bf0c0c97b35f58772f9103a97d5bfce7be3a8371b1ca8c1af907e834f1d71a4def87e6d52149786ca85ddf2f6396b63f6185ec47472fb71f28a4c6f72388a549ec70d122bd361f336e91b1252420bcfb63b8f9cdb061cbe460fb936a4f733b9)
(pk 9 29 0x26c7c176307c8572ed9be51ba597c25767541a36d19b2fd6b98991565fa603bfdeed15cdd182ab344d77fafd3acdbf5e399f7f9d525479ee8e62eb67b79c599f66363a844f7faac0ef69ed7f536e7cd2acabd15da48671b2ebc2f51691b742fa162d0bc8e0ebf4c554603cdc2f18c69c8ff2ed5b0f7dce9b8e5c12edc4179be45f58faca8c031a065f5b8cbcb6750679ffe4da4e837f1167f28d37ec8ed99732ef2bae1226dbfeab3c8e6b8fc9cf1bff4dc4dccfb84d4d9b67058c17911ceedc956e78cc8e17fbda32afb6eb85ec6d1718e86e70ce7b10e91a64e4048f8d4191f4c6ffb9f275311c90bbc830d00c5c6647299531cc62eef9826bfb8d7eb8674d72304cd2a17913aaed33c6b9d2ad3c4ffd64d8661999b92ece744cf9ae9bbded5993d2ad36888ba7d40d7528f3f9ab120c81b12e5ee4fb0c6befba4c1388eb4c44252abaed93fec12df75d364255a55a6f52780d76622152da1982f361a47566c33f9ce66fabf593786351991c2f17639969888f5e8c728dbec0d1149d865eff4abec739f3a80ec407bb26c49b6eb))
(pk 9 30 0xa4eb8c1b961a364b8698d9a2f135ef1d3eb1c5ddb3cc7e55eee5019a201fbbfcc81a8332c62d904d2592f650a6ec77289bb91957975d6013bc9e037d90c60b8a4bf835a2e73ebd5259f23bb6fb3bc021991fdf4c35be96406e93bc841f193fd3d06e51eede93d8e835c8ee1c05bee028d8fa3efb1b7361bd27cdfb883ca27be94247570047ae6f444fcdc57952086adb567562ccc17982485767567ca168a6e8327bfc8eef06bfa1fa217993f25758419efcb3673109049b7caba483394251f3719fbbdd62ae6c9a2bfd8d6b2306547d1110bed3da32e26cbc4fe38b328444d18b108d12ff725dd6c9512d374a4843e634fdc049bfda914bd7aeb108c96576294d9f5d2350193eee5dfbb95898771070bbaed48fe912ecb259caa63357dae6547be55ae27e6975e99c651ab3257fcbbad188547de767ce4dadf))))))
(br 165
(br 119
(pk 7 23 0x63b685b22bf59a122f1f394d6fae37f8baff9b9959ed1f3a9a1a474abdc75be7c93eb435efabcc483358e9ccaa3925d3e98e88e6ff111d2bcc5ee7bd07ca0ab3cf9689ac1c3d6fbdc0f1675ce7f282b7d16fb16cbb75a963a7341b0ea6a54fac345c1a4d)
(pk 9 27 0x2cdd75a0dbed18b0a3292b4cee32ad520d99a0bc1f947d5d4b13dcb759758b8da595ece63a7d0e7995249ff3e8e836bac9fa219b5a3e2f831083e7bab66ca68f1b77ee9fe31c3f75a2628b27a995116649a057e7ffba52dabccda957b8df7d212ed7b6595ed32b4beb7fcc8b64720a5463d31165977ede66095e43975646d2ba901f94ba7d0b372e8da0d8fb7c9efb108fa635d93df68be5291712f9d2ee89e89bc5bc9ee5dd582a7d178c19273284ba038fe0729ef7dd8e7de50b3cd86ce25907fe603d692d0bc8e59190a0eb364bd534d2331decded49e633c339e545da3ca488c1317bbe4638beec19ce19ab40e53db6636cc151afb9f4ea59ce7f3668bbfb979edc9247f0150ea5a14f92907585c7ebb8151aecd6d96dbdabbb1d4eff5df5c687cd5db73ee6931565f41b0d2ad30de307a29d721769de507d48397bf70f745fecd27a0cb27b93dc4425c94aed062324fa1f5ff7c6fa91a69bc87b2a06c9e36b))
(br 174
(br 145
(br 175
(pk 8 25 0xd11c76cc77b57687e175d3666cddef30be0e4912eb8f9bd8e2fe3bda6d98502f1505fb60bddef6b18778db051f1b2c6adda976070fde61aad7642435da16375db4633a036bb58f75dde5b06d3477b1e6d4ef3335ced82f8f198db070bc280e749b1d6d2ad8c3bbe1b766e35594dd376127101eb5e6718ce483f2feef73b67fe640758fc17631fccd8e3fcd8c61f85366bd07fd779863d9e8c5313721927ce6121f85c9e530d491e80e5ef375dfac157f82a9)
(pk 9 34 0x1518841f9db07eba745b0eb94883fef151cd83336666b334c425c6346bf7680d6d7dd307d371b0651b9b77687c86e666a086dd99ac355021fcdc117365f3eb5583e42e569bb22da6ef79049a39e883864f312f205c546c3bcdebc6d83904d26d2f6a4c60a41c6ae87e17045aa6b7a7949e95680f73871e849dc42a587cc609fe99b493a346adbd8e31d626ce95195640860e88bdbbdb4e93c9deda9a2daf6982599244f4fb4554c3ae91d274c6d430b331cdc2ebdef659c8febcc533da29b8b32a9e5c606ace2f77fbc9b19afe92c769bb6ff2417946cff4da6d48f16cd61f0b9b024236a6443ffa1fdf975b238d813c9adfe8e8b37187cfe47f7be850c9ce3e1afef06c33c5da7af06c731a9f3dfd9073fc9f24ec86e1c03c6d875354b2d8d9cb449ca7e4e832ad0730f754d30eebe98a6d627c907e96492cc280b56076f6398db553aec78f3ded30440f366b79b466255e3b6a551b57b2e90a6eebb9e4149c231b1f27c9bc3845c4c773688177d06cbd8fb87388b66cc291b1f01db4c3e89db0fb9fef2ec599b4c4fa59c7ddf799d3268b3ebb39aad725ed8c63cb71e2eddb323335bc9d2796d4d7009d20ea41c66fa54b4dcbdb6a220a9de7933efa6b9b4c655433d))
(br 152
(pk 8 32 0x526385525a8fd219f4fe01729055c0b8768c744d6888f15c0aa6e54d07f4ca6c91f6965dcb399b305cd337ecdeb18cb69be908119b63aeb8abe8441c9eebb0e717498e22a4bb3fab873a75db3e8b304e24f93c47baeba75f635de660bda4f4dc9f66b18fa38abb3eab05799498ee45d532708a1b440f9131ae8859fcb3d14982c38eacf3ec1c860db4469be4f0387d3d22e511f8f10c1ff3a493dfeab7bda20179)
(br 102
(pk 5 13 0xaf3614dedf6a75dcebc75e655a6f47d8f51e09df1d)
(br 172
(pk 7 27 0x238cd6d93c867d3489ad16d5de921cc8fd229847355b66b82b36d1b3ee2aeb8ea4aeca3776991aed0dd015de5b51e5d3422e4d6deb6d52a9a25335de4721066ea9b770665e69109e8e9669cc3eebbbddb6585c445b49c7895482b836ef37a66d121bfd767fc907e670296c19a53efbc53a6860a982aa419aecef398f9f4af097d948bdd1379432021979)
(br 124
(pk 9 29 0x3519cb05a43669e88f298e68206a0ecdd9aee6c68c1cd9c712a386f767a317105482e74243d0f72f8545dbf87a44d2ff67f3bb8c9b3332faecfe42e330a36894cc22ba7ce5f290086a7ae368d8ccf8ccc5766a8cde856771e83af491ca1768cd26bd70cc10efe3d6d091ccfab999f4f42e198544aa42471de82ec63af97c298a97731293a13d6ff7a829a87bc76b62ec74f51b51e7c9048e170ccd8229525761ee591c643355569f5b8c2e4def47c9b5d85291fc7f3d23a1dd67982de8fe75a22568aecaf3275d4b2c2ea66305d9f34baebb9a98a848ae1a375b314d9e9367eb2c2ee63a1fa3e703b31cd486614da921eb1ddb6c7bd289bef41ca5747f75b1fe5a4d8758a6346cf7f5ad8d81609a89a7d1f4f5de90e4fb8c2a16d2ab42e147f221fd8ed97c8fc65bf82804a62e8fce6c7cd0b8a797cba44a4bd14f5e9a34776250eb66bd4ba14f5433a118b8a481d7c6aed3957a69f3)
(pk 9 29 0x6887133c09fe78120a6d96cbe0109111f06c53a316c3dbb8ff5a65e689b97b4927c3d6d05251466696b5183d2f6a31aaec9f317de8c7409b551aedde4d86f7a4faeec79f4a3d98e75a6468e6c02f787ae63a8e1e8a7ecc474029b05631ef2532c782bda7781c5b0097bd10333d2b9493e3e1c1d9a5677569cd2d3fb3447b468f0ae19b6695a24de3df663291d3268d7b1367a3a0a528ea3c02c101bd98b6f5e731ea6c7e8eb453c4f2981cff2eb90527094d82802a6968664fc71b3c7deb19c67f662f79a9cd9f1dc9f49055adbd78494f3406d9a447a5375dce939fccbefadc77d46639b4ff9dc3d23c7f946f5fc73d3cfa779f5b44d931b9c31df814bb375c03ff7419b467f75ca59612fb0c47d8dc547059aad345a0b46bb307ffda20be36b184905f6c783f2d05f0708b9b45879b9a3334bb7f3d568ffea5268e5aff0d66b60d737667a8099ba2e37acd2a8e95ee8eb72d136a71d0ee916804ef718bbfe2db0ee3090098caee57f0c934f9658891c2eb3d4d1f861d5c2aee779284a7e882d46c77d839f4f43d3a420579))))))
(br 194
(pk 3 3 0x1ce4a66e9df)
(br 177
(pk 9 28 0x1ad4ee7075d9b4eb61ba490cb2f51a828341a6d05ad3d42a37b6931eee356b0d7754c45498e79b5b661bbd5ebc9f06e7b71aed967a039b33d9e635257653320f87b799ebbc0d3d8365956a1c3d79b10aaa59acb76db33fbec742453a68d9ea651662721995a0e99b6dd2f0ef2b4bcc5e7745cf5016b4eb6f59b8d47a0fe556b6f5e622f3690ee30f424ba5e355db66627d718f8e4753c5390c7250b0da6bb63b2c663d27b5bc83d055d6cd06c3d4a333eb8cc120fd4ea36d68e79c439ecde8b8a4bee45dc667a97dd2393c24873c9af7c1da7490db4e93ce393ab8de631894cf01f6de773c72f39b8778a988634aef0cdcc61d48b677ae5a4b90fe589407128f8b33483d33d96d0be369b8dbdb12b98b63d69cd25edde5292443d2519be8e66d19aa866b48cd2a34a129790f58e2f2e87e9ce717a5d303)
(br 124
(pk 6 18 0x63989761162f375d566921993192f9671d219a5e75acd1d56424ba179d240fc45ca5225bb75c73cecf98e7b092e85668398ecd1accc7bf50cc3f2efe6cfb1c5c31912f)
(br 145
(pk 8 23 0x4d8686e3f3dd1c8d549cf2a0d3a4f0646e3e37de77734cd171ef1ad27bd044aad43bbb695348e98b181aa43e323a8e37cc98bd4d2a727a558e470b948099a1e86b1ccbf8cdba619921254d70b8c468fc61c6884647494482e198d4ce0b991ee580e659e9ac3f0d73b1de607f51f092f6ec8fa647d391aee731a381ff39519f79cdb1d483e4f1d4ab444dfbd498d8f761e89b3df5210ec92239c36b5ea7a8f94872a66599672af75cc631891af8e73c914fcf76d1d3)
(pk 9 30 0x33fb30f95eacc3761dd763d7731fe664ae76ccc821963638bc1bbe7a86890fc1b2a4f068b817ccf4c44c9baf4b5f652a68e8d73e19e70fd8e6f46fa8bc6cd5b6641c905f3cddec4a3c7d3d213cc07496233bb9cf76ad18cc731fbc319eca98f3383fd718fb623da21f9b5832ac486b0eec85e12d170217d5bcd257662643da77d8f676d5a637bcc72f07e4262a4823fa1ad337a1a2f6a79c1f55bd7b3baecc7945ef44b5b4f14e3a9a210a24e3e1eabc249dda2c70f7ae0a62fb7671f3703eaefb51e1ad30f4c8829b60b44a4c70d2201470d5ca3202b9f31290f4bccc351a47df0f31f72cda6e4dabd2727718c28c79607cbfae0f8d419366325f65ef40a3219f5d2576ad79a6e228331edb0e12417d9d752194dddcc78759ef013af8e297d908bdd15da634dd779a487e39e7523a0cda66927cb2a46a0fcaef5e0d96556d363f5d8f3e8eb35a234577f1a63ec6fb06e5b7c0fb941fe7f54968911eb9a1ee3965e6df210479c2236ee1114b499fd30e6cf638855a33bb6b))))))))
(br 125
(br 106
(br 159
(br 77
(pk 8 30 0x35f82e6ad10562cf8ebfd9a61854f47ff50d4d2b3d8ededb81f8cc5b2bafdfc479ce3bf4715bbfa313dedc1498d19123c23d6e2704ea4bfd31c4222e720b6060d92fba6e8e2635a1c6061519bb223d86d3318b3c17458aeab442fa313fbaa0c609871577738ccecf698d744bf3d2968d74ecb7a523f41976bfad5d72e39efc5f8555a609aee762576382a0cbfab4bba44bc7a7e102621d63cf7269cec625a7f4e55f494efe1d6b8d98d8b5c709af796c779afb507f758a484f7fd956135489a7eba3f5c5533b7a6083620475b50a2afdede8ff338b61e84e91bc7b1c3f0cf1c8294aba5)
(br 107
(pk 8 28 0x37bf6ff68d6d88f61bb2837185cef47587ea74a250fc9a1d5a94a9612d3b8aa3aceb6e055ab6c97c51cd4fd2e57f78e38712bfcf4c36218a7e538d80d6da3acffa7dab8eb06267f7a5f236516f6a587ab5144fb877f3ae668268ffdc2e959f61da7599069f94524bb97256f4f7627bdd188b86d9d0f16ef767d8622bb1c89aad44f7bf494fd74040d9889a1eb8aac4d24ef8b18bdc63bd4ba7f8f)
(pk 9 24 0xc7a0cfe7bc3fd470d289ddeff709fc35d3fc1a2c7e71ecd4b8f4912d2fbd0fd16f7571bd4596053e575a84dc39d033bb419d186ff6eab6984a756af73d1887fa3764c7c6cf7d2cb73131dfc139d2de7e61adc7e66cb4bf1ec598eb7e367c056dfdcb7265bb1d3f1367c8ef74b5277047bdba2d27ba49c974c314b95f86392d4bba369a7e3af7c7878958add566949d161fe1a5c72ba9fbd44d5af73ea4908c7c35bb3ef7129459a571f91cb7ba3f9e87b17f60a23f26b0c7a023abaa56882a7f44f9d7e9b2271294d8e35389a5eafe49ee87fb3e9696b4c3dcfab46949ce4b71c8f734288ea9d2cfc3adbf91cb563fb894a253134eb6ec8bb47ea365ec9f2c09f9921402bf9d70c221f86dddd6e4c72cd7a92e7a6956805ee2e0882701375e4d68c479c175d8ebae369a2ca63d0ba9)))
(br 151
(pk 7 20 0xfe1e2625ff1cf3b098e7b6f84ca2509aecf8b97fea67c458e62f3438ae5e6fdb8638f6fe898f6388ac8693d819fa53766b1d5aa709a54316f56bb6ccaa623d90ea77fbe897f36fc594c61b087e94cfbfc874b56ec7bf5d9ea334dd762f49cb3c197f772c9a44a4c4af33e89aee43cb89548c7f9c58ff4bbf3f20dbef31a9544c19da29baad165915ca57f2e4b)
(br 179
(pk 9 28 0x7b0e8452b5c2f625b9c84c4e31ff6d5ce25927f337df417b1c9a9d16e77fcfcd11ed2d63896b72566df9cebb85d7ea22ffcde64b2a95f8f3abae99da6ff19aec864a49c4e622f1c985c4fa2163818c22a940df8bc5b16ed0bc9f93c71a37efe1dbb80c0f1399f1d79d5ae33eb7c4ffc71e12968d4e9694c9fe3d270084efe449cbdbf742587b716fa3c182e07c6d75164fafc0f5137a7442532ef700f28117b8577dcfe52e25e739cf65d5383c75542afbafcfe47b3de9deb6e07b0d75be51290a03622ba4beecd3fa4393f137bf3896fc9739ff02815c7eec4222e3f0294409a6dfba536a03b704f7e8a17f0096e0a4a4c3afee97a4b73d54497ff5fcfc28b4ca76e5089a4ead7498a5c1fb09468ee6141a5c75f46f42ba576535f80cfac2ff436d062fd4d423a69878dec4caaf713447aff7a6f428a12d9e774c7bbc78940fde86ce2134fce3be29a91f03e17c7bb21f9fd7446f1f165bf1a670503a6743f9030103df40f627f8fe3a258196a0f4fcab26bf765284a7bdd5dc02c7afc5fbd5702e5e7b63)
(br 175
(br 215
(pk 8 26 0xd730ffd6e6a7ad761a99985c49897ba8ee30dd1f866151ddd184fe1a585e6126a11c42fbbea5d3d09cec30fd0e6119e0bc9a5f44c75d4ba5aa5bdd5c7f1ee73cb899477a259fee96aa5b1813abdeed367c5ebb31adcff678e7ba7b1e836f7a62512387e394b9f4c39fbd7986273dca24ee5a9e9ee74a8a7fb507ec709db02ae61f643d3d986938f42ee35d702f7c21e2bcba3f6152558f4f59d4ff9f8969746dc6b7311327c7bbf19f608a33f92885e4c8ebf3bda26caecf5d33d56e6669c9c26f53eb5db4ee93f133d896699e96ebb13c186c95657bfc5ef02685747cb7cbe55e8c71f3ab4d77f9b25e748fcc2b5f712cc506c303)
(pk 9 31 0x62d74bbdc663f73fde7ce7f8d488ef4f8e371031dfa639fcc43bbdc6d11989c4faddf58c13bc86d939cd919c187a7f83fdefc5ffb9defa01ee2c5ae377bfd066c978d4fea0ded19a75ecee7aca247315db477db51eb1c875f9b2f329b9c9b00627849dcb568d4b1341e409b51f5f91cc3ce2d828bf779a103edda34e11c3d4413e92383debca38f31e63eea7c289defebf2d5758d97ee16a60b6a9688415766c5b53b44c7a88ef634198b0df6acba3182b9fdd5c71392e8df19ff896bba797036ab01b837397bcd6e939427f878890e27fdc6cdf98f576d67e3422dedb3dc2a59d9f56aacf7685d761bccfeaecc6e81fedfdd7662c2c3ba223bd0c726a5a976a60759342715dce4b1f5cb9ea1fb64f78fac3c86c7d334ce713c19fef5308eab983b81bd137cff2fc37398fd185f064bbdf1c17711c9d483bb3125a7f20cbc4338f443ebbf769db9313e26b755cfcf74fdc662395b899de83bf37dce5bb7dc548eb7f23afa584b55dfb9a29f3dd4c23862ed7f84f7b19be9f259421d0ea8ed46312d0c0dae1304e7f2eb8b0aedaecfb1690e13e91c4f426fa9f87b7e7b))
(br 183
(pk 8 27 0x114d93601b729ae9563e5d6cccd30fa349db32d6add932f9109e984e6e0f0ff0fb8a24ddbcb5867f8161dd67967b1e4d7e4eecbed187e38c9cd90f2e0983dfe508e70a5a9725c2cfc474b88aedeeda9de3eb0845e4c452f56624fe9f7c438d37e013bc4cc67b25cf52634dbb4c7b638e4ff9fc1b9fdefe96bded3393f567f4ce0db8cc47cc7ffe83e023141dc27f0b8cefc3885a25a8ffc541e6f9d764dab8cd968dfee2a2733c9b111d1f85d987354eb38e19b0fc7f2dbb2d127d2d3bc356897ad9aed8eff29e3c1e0d8e9661d39edc8f37f761a0d4e3903)
(pk 9 29 0x6369acf35d2d0abd79d0ecdc96fb433cef4bfbab45d0ee12cfb9de19ebf4074e5ec66db87a0cf73fc3da2226d5897a778fe6d58c031631f990c3b36833d083f33dc311b2df0aeceaab2852fa29b9326e9b26e7a7b9d41ab59bd23ec4dc7cf5841f6203f08fcf5ee99bf761a0c810fe22ba269baa81f849f3bdc422d37997acf9de96805ef4b9c806e6ce8997b35d3727cef61a0c96130e95fe663538679c4bd9843d2f3f13b89867944029f9ec9f8c39a533f43f4f47b867259ef370c7369fa0eac9b418f78e7bcb44db08f4a7ee7acea39079a4a161a0c7b04bf7e74fd5b6eae4cf1867ee925ad7619368361930a8af769b896cdaad3f5526d57b33a9ceb741d383f2e7b8eb7aa20195f1c7acfc9dd5e28b9ffcbb1aea7f7333d49fe69c84cdecbb2f5a1b396fb8cd88f78f))))))
(br 115
(pk 8 27 0x12a9186eb7cb2c38b83b9adf13074408fcdfbae87e939c159e2f11e530044e6f625b1c2f84031c1baa43127759102f36d7861d487eedb86fe1221187753acf1c10335efe2369516496bd9a99cae0cea72083e749a001bf398f9af21911af577fadd5adf3d05c263a1fa51e89a1e0044a4ee93775afcfaa73d97457e684e6bf2c26533f17e4dc6df12c1edcdd94a3d135877bce7ab2ca5c271d35e9b52d3ffb)
(br 116
(pk 6 21 0x6f5281afd863f9eaed25e6392ecb8e2facbabf4bcb44f1387225712685f7e8045fbfb58f7ba1575a7e831f)
(br 109
(pk 9 30 0x187951ea6d75a5d8e3d8298e1e4330a55769bd84cbaedc7a13c3cb4478152e33ed15b9324fd7365e64f1a8275a2e94f735f4e5905ec9cb44b437af16fee95611ed22d5409f5aee69798d50e4b4c6f3922518d372623ca675b45a6d854e3e490135e975fa1b8b36f933bd872a8339aef334ba47b25d45a268e1299d24b53dd77497dcb2cfadd7ea5d7585eedd9f2c86eff20a4cff2816120cc7ff32a1af96bdc96256ebc63c1d4098fa3177263db64c76909a0c8700add22d37b67c47999ee26cffa84f19d2712f98d57a097ee96d34baf720cfb4a4c47b0e6b2e96e4daf5349202129af29c1b1877a55d64b13c3f4c1f2684da3a535eb73e47bb5ed60fb0c952c4ae6a687e1a32eb2f4a5d67b6179adc1f926cdfe2717b258634abadaf1af01ba0d67b4bdd47209647ae31cc1895610fc5e17adc4c66ff5ecd213c19f23d798290ee31c91d22d31576bdc4d0f20ecfe724b0ae8d4d7a5c979b09a1f936d7bcccbed1dd15eba1f2611c966bc5c2689ef825dd1301dc409af2d4a636dc62687ec617ae9c135ed1b2faeb13968ae7294ba4b44ebb5389a010e6498cf63185c02e3459e8e2d644233f)
(br 113
(pk 0 0 0x0)
(br 103
(pk 9 30 0x31ecd37c988f37b65f098b907a335e626b28f27afd24a24bef82fa35bb370c8db1877cf1e36473b465cbbf73ddaf1a98c771edaa52dc4b1b7fbae320cba35e5d45cbbcc8e3a6341b0f8f7af49c99cc479fe546345aecb552ce631ca9ecec9cc271b1d7118696c91a9de63a53364e7121bddd22716af7253d11b317642723b1cb526f752f085e20e6704fc09acc5fef74ab0f1c7317caf31dfc6ac28dab8c387da23dbd49abb4c36f669669af73897dc4784e61d2cae7f611d35851e666abf384e7fa689a9f81fa94e6976f43e61fb2555583e4a9539be9d7431f60d7592b7efe922db1e36c8303f2d7489bdcdee6717dd30cbb2d3a3ae5e75e7e6bc271caed5a3ef645b0f7877182a558f27e759f68d748f236ece111de635e9f9cd9aad7f68e9a0f4bd4d79b3eb3d9ac7abc11e4ce23c2fa3aca2f7b1b098416a7ed1b98fb870bc7af32bc8f86fe0a538be554d1d0f62a305bb27d30ff74ae9d60a3db089a5784e9f92b8e3f)
(br 111
(pk 0 0 0x0)
(br 91
(pk 7 33 0x13cfd7ebffe6e6649f2f936cd684a813f43353f71ff4626df7f75e6cda2d208058623694e3be05be6638fcf73a0ebf804f43a9bc584c6e2998e7c9cfdd894e3d389cd8ebb65f3eb67cfeb8c666f6f363ca15fa26804bf26d61c6fcfa4a7201898044e251d9f84dff75828f95e25b448683)
(br 161
(pk 0 0 0x0)
(br 107
(pk 9 38 0x317f9fd567117a55249811e09c6d29131473e904152a2f45a0c14c4c465a23d9a5e88137b61937bd058d8834b1d68bba9f87c89f619444dbe3353a4aacc5b5035d5f8f50695fc7ba5c4d29f53f3ada6fde0e093c304d7e05973ebdc40a9e3774fe957bc47a2c5c7c46d552a23c5e38c955896e63de362fe364d2472ab11fa226c8bdecf04c966c0ee84e0bca80ee7c97aeba488137b0884f8fddde94792d33a965fa478974d3f12bf96e4d2ebebb228fba14b501126382fe3e99da247766ea367cfbc957bc2ebf117b9fcbd9c44b39b44fa9fa991b0f88f09d3f4b9c44d383161fee88b5bf212cda1975567110667b5e06a4c5c11b4aad5f9329afd7388f41a6e99d4e0993f36dfc7a3acde9023f744a4b764b54591b6bcc30a128bee94db31ca968b37b7bb0f4d3f134db2540422951e82a3ac942217253ebf2476890cd79d137ba4335975f51683238eb44e66bc4d1f87387)
(pk 9 38 0x18338da6c7e8e9c168cdb576cb80d2d134c79c86e35dffbef32601bcdbf4e12819e82e144d8191e0bf5cbae2c3f009a6aed1b6014d847222da6def20b7d4ed1935fe0040d7edf39b46bd0fd1696baeb7f73dc3f3dd2baec373adc4e09a7babc754e7052a411ca6de644c7bf00806fa975d6eb87f9a0ddb35fab466977b97a130cd24fbef8e1396bae4b47e0191e8b1ec9c2263fbbcd8f56b7c3f134024f5bbae23dace751ec331539de353880c73b4613cb497c3130fd2851f7bf337cc146977cc33dcdf2ec1544980de679bdefd4f8f1703768dbfa8c47a9c06da87eebb4c512da2dbd66986264fb1e94fa71926f9be4d7ef37a8bc96eb3ce5451f8fb700dd0e2037b912bd2a3cd298a5c9a5fdd6eb85c6b010fcf71388f08c59ef63eea9894114ad46350fc9a2dbe015bcfc733661f2065ebf79a5c2266df2998eaf4a11205ef089d458957e478478bbae1f87bc88dece0cceeb87e534b743d0109dd609919faddfc7da24335e83)))))))))))
(br 119
(br 106
(br 145
(br 159
(pk 8 24 0xba7e936bd869177ea3ac9f2d58e3f97be12acded86140bb19228bae1ac70f09bae513a2ee3bee6a35b932886ec7bb3098f465dd680a0ab1d3395e120d8e944faff4dd24c7dcbaf5ab5c14198413b4c1ec67309a86db4d4cef02a470cc3298996c9b0a6f462b76ba4a6ee97b82b46a3853612ba2296bdca68eb3ada2d3385cc3289ae33de93ba362d82b7b14c6883c2b713314dca27792c6212edca2ad37b41aedebc4d8d28356e72364a623d274ce8b764fc84bfdd75fa36dce16d44aa833191b9b1d97)
(br 175
(pk 8 20 0xb7f76f9e60e5bb7c7499b31329a0d4eff704e79d79ef24266f7766a62334962d2deecc24c27063bc7ce67bb192c5ff39b3bb7fadc6d98b7cf709d7e989995b2dcee61e880e79db9d55a62c33704ead370d7f81c5be14dde6cee4dcb426349bb1a4fb9d925b44fca8b4265e30b47ee55b7b4ebd9dd1b6585f284fcb454efa971ed5fb6e7fecc5e073118cbb7cffbb15697e7a73ff4960be3d315b94213998a155be9be4d44266fff9eed3d9868d5867537edcd17fc93115dad72f05f1b5daac1474d99b683315bb0d866e4b5f54e9f)
(pk 9 40 0x3cd7768836cfb4683638eb661bb2caad71e71b0ddb3bb18cdc79cdf9cbb1d8eb3a9a4275673d38f32870ed4c27bf98384c25ee5534a897666ff0ef5529944c5861ba9cab7506bd76e6394f7677989c16981eb46f69689baebb56b446f7360d80e96c6df463799c85dfbadd9aad0dceaff19872458bbfc37348cdae07638eb0b9cfb7e2eeffa4f33be9cbfd1b2df904dcfee2cd6e3368c3741b0d4ead36cb709b7b68c667528aec376894d5aff41b0d4f8704d5537285d23a55a88e58506316b8a3a2c353ac9ee5e06fb89bff45ee2ada81c7d2aa89896446df97669c6d8b330f56f335e5c4b04bcd0698f4d5673048b638c4f85ee735d0d7ebf326e07ed55576ff3cd88aa6b9309868368e699c81a337bb4d9a25975ed962d5fae7117faec1c88e8ab554c739f34f59865e35e9d443d08fd07236e3285564c7f8786e5c09f76d411971c89b0aa8e674f5f4e46d886f7f2435312d58745a6cb28339b0cef0381a83dfa0c34b51d1b6c3b0e6ee93aaac15844b17b4439e88154dd718aaa2d86833dd8d84c7bb3dffcf73b254e9f14e5992350398bfc66779d52e26bbdf)))
(br 120
(br 159
(pk 7 21 0xe8e51b07a672bd74148f9f6d129d935d56bf6d13b706c90694bb796883cd1211d19762adbe39759f4fc2a1a44b1adba996f7724bd5c6bb09d5a354b41b054aa6343894a71a75d84eaea2c145b06da331947dcab0eddcb896db83199dbbd4ea354a973d)
(br 180
(pk 8 31 0x31c630f848ab8e35ce82b69bdd1aee5de7e4b6967bda50c1695dcbbcc305b5776e5db4612a22bcc275a37a8f69f942072897694d40dde8d910336ab296ab57874af92510ef996789f7308daa27d03978c31d3077551910cf2ce685069bbd52d6b83646d8c7660ee83bd8d68fcc77f18b60a9f96516732d4bd89bb6a88e4e706d871b6acb539bcdc612519726e0e73a7e050d03fb945f43ac25e0d55b46c775d842f635da5013ce22ab2abdcded871ce13f9308796e8e96a2c2faeafcb3e5c2d43c28aa2f2d985cc73d198e49e6974deebd1)
(pk 9 34 0x6c943a8da986a6b6ad1ab68835bb69cc5b4d6fcdc636839644a3b7607ce8b63512f3a8825d952cb54b84e7316d37a28770db06d17a96e779ebe906798784dd6076dcf40ebac5b5783373cb86e4abaceaf53bc5b2f1b4e473cb81c4b61c942721c9f05298bceb67316e49ebeb6289f4248727c372caadc641d6aec724bdd6b709eeec720cf67a92796b35eb62f0925f9f95603e9cb72f71964faf5b1ab667a47094d8e90efe6bb5dc2dc9639cfdc3b1623874decbd68c65f46cfe5a37643fae359a7e58731a6720cf4478b5d66196c5ea594c2536c7b3c6339b7ae83051b68db0e77aac8da57647b9b83feb6aef67054b275e88b61ebb964adbac6d13a6c0e5312d16c7239cf7a2dc34da705d79bb349dd4b7b9f93cee87c258e9b459cc9b9b54b3823d03bd6c97d36c729c1897847bb449f19874eb8795eda0d29fcdfe98dae1d67ea71b45bf3319cc0f1392f769075a0e74649f4839725d7b03c33df906b7a5309d256ef71f30bdc95a331a5d5db74f30dedaedaf75d3cead2e7e5441ab7638364a513d82683db584d9a54b816adfccf37e439dbb0ce8f6333dbf)))
(br 160
(pk 8 27 0x25b36630f91caabb2bdd7cf82cfc93773e98a5da3369af2baf5ce121707817ff1ab0bae3d9b5e61b82f9a1aafd2b813484e7e12fff391696b660f3426d3abcd769d79feb19caf23e7c9b25ae624359392d0d45f463ff3ee761d76473153f97995e938744c1e19a3459ffce054991106d1bf02a3a62924c1ff5e41967e712e111349bd4184f0f64968c52a38174a62767091daf20d421d731a33e35eaa81702acda36cd5a1b9d5cebbadd9aff11e0a8b2f)
(br 165
(pk 8 25 0x13f2e86bdcaf35b1a3baf73d16be65d67336b0e9dc4aa7df175efb34357e6be6c2607c3c9ad8be4d6ee9860efb52c07df5155a2d0ee73249f47b8719aa2cf94df6d78aabae6c7f8bcc4faf3ba9bbaebacaf559ee4c8ec39af4963ab986538320d8647299557efb37e6d87305a287703f1d173f2d85e6d0b6aac72ec1a2cf71a13d904e9b7b82775c349dcb50f3cd4c1b06632f47f2ae7f42de6bec26cf0b3d545eead3f5d2606d9e1765f11e4fcb64eea5ae8784c3497f7c9ad8f8f39b9e857ab1660cea709caa9fffa2c4dd45af2ac5b28c90a75c60ef86a23151a1e75b05519df636f649dd3607bde36e0cf3419e94c0fa8df9ccfb2d9f90360d5c7d25494db04571af360f0dba1287b5e2ede6d7df459d)
(br 170
(pk 8 22 0x7d36738b3365bba4dfd868e70d3821e170fbdd3673349d1d7c352da349cc597ce0ef4bac34db7a53220d2883b7cebcfcba249f93f49dd7618f56f7e4feee577b12f5b25f3be0c4b1a33716efc2aa5aeded3455cbf5906cef2e92c0e15ceb99fae49f6a105186eb7a5fc1bae1356df1ec997e227794d377584c4d83ada3767098c9fc19371bbf2e9b631c39744dde18e187bae2b8505c48963daeb8b)
(pk 9 30 0xe701e353f4dc0eff474918746df6bb4fcab6bc68bd4b0bb0c0fbd5d92d17bd360dba4eaff1796e6f64b5e61bb5d0781cebbeafce9243575a3045a1f31a6ec74eb06d4b37b55e68151f757bd5d6bf31ae896c30ee05ad125c60763a96ff1d0a6bcabc387c2f9d0aec4b24e1249131aeb104ed17f88fee3a6ba96bb12c5ed1a7ebad7e63615108e924b17ab60c2d5b53f3a135e071d5d419aec249d06c755c95d6bf68d4b31f6434649eb2ce1f2881cfa740fb6a3683613bc4b7fadc0f36baf7c3a6bc0b3f6faeb492d9bea1249ecdf731bd5715c34eb61f15e0fae8eb4eb53bde1af6b87def765f69b37bc27e46bdb46d2041f22618d7a9e596e9fdf8af35ef7afc6dcb46d7bbfc44c1309368b7d2dbb035b4a3396dd90f0ae4c6b8d16c4094d7e0f5da4989f917ce6081ec85f7d85bd3f5e6ee82f86b2cc5766bc0f92535d39a9df6a26f45a95dea620d09ca7bd3bcd7d58f457bb3b25316c8ea5becde8d8d84c268efb03bfdb329aec3fbe36a36571dba00f1bd76d5d7af7f93f4e16dbd923f975d1d785f2737a3e99d8e531d3f2bb5165850f434f69412a4e196aad0bedf3a77b0e6f8bb347b02dd12911897a96537b8166cd12db467331aeb8b))))))
(br 103
(br 102
(pk 9 28 0xc72cf3dfae932f8e1b9325dd46df5015979f92e2e4bcce63be59a147dd774e2d60c275a2a9ecbbdf29c26b74ffae722d47671d4d0a8d94ed7147469d6631c85f3f23da4a51f2df6f5db2ec19d7c7099f8e9d7ca4cc70a9d9f5e7e52a054fa4eeeca67a53a61c3eba6f6ed9f28363979ce03787267c85f2530f76df318e58894c3ef43dc3b9479d2e81dcf7d34628e4ab0ef925d1b61c4c371ef7cd441bae9755d39d96fdd0eb102fd7c386a4c3b3f52fcc35fd71d0efbc517d02bf23f34d0be4ee1d3bfb25a8ecb117a4b1c7d6f66d4a3a3870305ac9d2a7477b76c9dd1b23b46c3a966f6c7c22380346e9c475af5c0a033e70e4ee17c7b347b22ac1b7a2bf09877e40b40b6eb191b2d4952e0a4ee17d0eea3d8741b7ac6775e4e23dd924ded6e57acf3585f5da8f75cc67830f94dde9f2743e4eb271d68a487cbc6f63bdbd3)
(br 114
(pk 7 20 0x1af7b8a2ded8627e396d16132e136201ef84fa4f72698ebae7e610faece4c329aaf6b1ecba8b6309e5eab535db617a85b7bc8e13ee3edd84e6bc267b1353fd326704978cd17ddf7b0cc3deb09ad4d6d25403ba9fa5be60f806c6973136bcd851b173de1c16b37bc2b3cded3576177b9871cfc9d)
(pk 9 28 0x7587ec8eebd6ed168def633dd0ab2d2d9db3bd8c55ff7676708262c4d39d1dbd25d6a4b42384f87348f57e4acd1ecf9c3134da7524ceb1d75f1ceb88dcb89a3a638e63b4f8120c8f52cb51f3454b1343baec2f955fe2f6f4b50fb183969a5798ab2e626d08f638f9d7a584f2a20da624c775d1b0569dd2ee8c5d8369a5aa598cc4d62f6190efac279380ef79bce25b75db6d1877556751cb3ef57f95ed796f77638be0d22d5769bd89a629384f4d1a8ebca8d1c3aec0526519e5f1c47b0e184c278749d85a3ba30f2d5d4ee5ddb20b42a07ae3d98ddddb3302a5a75ea0696618af96e698775c47a3d852e036698a88f02ae89a969c16c0b46bb31531018fbccfc80616a4e6a55d34c295053a0981b18a815d61d7726695340330ce44e312684f7c13e6bacc376efc8dcb8ec59d7831712fa349dbd11e9d626bb60294beba4ea6dd29747a8ce4ee0eb6f58761135163a2fee0ec185f6f5db37b6771aaeda37bdd73b669ad5fef7470fa36138b60b3f)))
(br 161
(pk 0 0 0x0)
(br 97
(br 145
(pk 9 30 0x1862666fbb9baea7ba3f5b32f4a72d8248f04e98a2663a7d0479c6849e134626a5a99d6f8e113e942a7070c6d3bf4ad698a0c7bb5db52aa0d5a7d4dc66a7638d089b609ce423960d4dd4e1473b0da6aa8363ae8286b6a2addbccc44cd755cb89646c5546fdd6e4f7aab446c882bd55b8ec2cb318a213b1d8b556537bb089156bdd38c245ee970f7b0b73b81d44c2744fcc4b89c4ffc16d55ff761c1266f6727bb114c6f24267d5faf681db53dd44c6cb538551d4aa0c479b622516b2cc60dbdf2e77a6cbc13b7315d9eec65505748bd8596259a8cb51d6d41b038698cc42423cbcfa29cb4d3bb610de48fb86a74f87f92cc5d22f3e8372406d5c9a73f261b5c6a9b4b9de296fa4f7cdf028177c9f13b4d8e4b576f35bb096e14c71a66b7b1de4b0db922dfb9d2fa1a98e9f313f28d9eed72639a54166708b7f2c3bfdd064defb199f4968c4cbd2e25c23fdf9dfaddda1719b2c13e19f411352613c8dd84c29561a234e74cdc977af7398a4bcc9f519c24fa1ab8fdc1cff0925a8a5)
(br 152
(pk 7 24 0x1cabb4bbda9257adceb9274c28e5c0ead7a932492c26618366f99ca349ddf1a134b9993ccb93bdcc6d9bfc479ee970d18f7da3492095e57337fc6393b66cb61ba1ca392ef72d9ca96bfdeadf0e9346de6d1a4e1edd06a9975be2669be96cc32abac887ab7d246e69369e4b9e8364e1b8985)
(br 96
(pk 8 26 0xc7055262daeb9b53b2db02924dbfc5b039f57692a672abc537993d7692ae05aa2938a38e79ccfd714cbe5c25ca62ff0dc5b2095e07ab17a9c519737df44bbcf7fae51eaa66e592e2dc928f28f9277a6e7d531a8cdb56553d14dd720afd1b66d4e7d4ce269ada78f73dc70a4b9502af3ddef461ed3977f71fa1ebe8bc57e397a14adf224b92e4bf28453cb6e909c25634bb6b1c4bd9863ab8693b94c265e0d84729d71b4793625baed1944fa4a26f311f064ee36aeb6339c15dbcd4ead11e7d2528fbc1fa3696734932f08979ad91da309f56c21395a3d76f34939913dda341936a665978e6af3bcf4515dbcc57932d863a3c7a142283c7d3)
(pk 8 30 0x1ef46d8e1706e2f494b74c74deab92719c2811d0a395db4a9054b2d6379aad1a2d98e8ebc75c29fa9566aa045e19e2d8e9445c982ee08f7975334c151c47893b02535d98ab4decaf843a5776c478b6c309c8e93b0e58f44bb08ddf05d2ac7ff3ae9e1d369f9289a3d34d9fc85f67c5d9765dcde9bfcc4bd49669320c6c3bbecb11e3d61220b89b3ae5781c5e7cf2ab468882e9e3a4da6c20b902117041b9623ce49731f31288a4b1863c6cc64c2f88f1226da6f32ed259a723586a76cd2a26db4a2269364cc26d9cc2fa55a6473a4f11ed182cf2ed3702472bcfadea5e89acd61a4e4f1cd32088f68d4ce0996c611ec71279bbc35d5cbc9fff8745c5b83))))
(pk 8 22 0x4e3bc9dd2aa5d2597364f95547aad244c1b4b92cde898db3a6f66194c271ca5597d744576cbc20d615810ea8893bd4be1cdf22c9455924c0e4961f711e68c962acb8634b86dfadbb49f5db5ecb04b93877be36559ee1df1b4af784efc4b9623e6dd2070be579058ec3d71854b61cd7a5c6a77061e36c61117dd24eec2070d2a8ec94d987ab4ddcc25db235f4335afc34b96717a5af70d4954e51073dd4674df48ef251a8364cdea6d542833c389a7796049dd4b79bdc272535e5b)))))
(br 161
(br 115
(pk 9 25 0x887e00a96fb0906e9758f1b31da55981ec37f3e43db969bec99f3601dea6bb824d92a6eae56df96fa668d6ed3f31a4457ebd1f63825ee624e3f4ac7ba251a7eeec56fa9a5545763a6e4eb61dae696d1492b7e48cf8cf34203dd67c85c19f76351aeaa5fa8460911b77c554de497694bafef0cacc95f61f89ed749da60bc5896fc7fe31376d25c71fc1ef929a59317504b9222be1da67ca984f1878e2f2661df8924cc23fba2be6db4ba7a0907e1ef929d295bc61f24ee44a7cb9be9869b7f63baf8b4bb3207e772789eaa73b7cd412a63f9f6964583c4a674c52e2dd72561195704b7c1e8e7dafc4fc7edb2c0f22ccb1d84a622cb1f85592df7994c2936a4295ba579dc849c30f1929617d81d364adb3f2670fc4cf91253d844867ae5d196cd852d2bc4cf931c4e69d953658139f9a47a53d92bc88444ef7e27e6172e89a08270e5d0987e9587fb14f277c190f72aec534f2ea1948044de6df0b905de30eacc97c7a1e4a6b83ff7959a0bedb421d2895af360bb1d6ead25091e94dc89c5dc730f9d33bed365dbf5d67d1c9d59656e99cc8767c9edf6b)
(br 120
(br 121
(pk 7 27 0x924927c92f62d1aaedef64c155594439137d04dc5848f3f31dcc097199e56aa8b726864922c320f057b645851eb8ccecb1c4532f631c51b9b0489ccde51c7664df98e34e09494fc0e204fa7163bb61acb30d8c0f19e3251bf175b8b66c2cb6b)
(br 152
(pk 5 15 0x236355aecb6ba4fa072bc149f4ec2cb5fbed36c70ea269bad5fa0da9d56435f9f6eb)
(br 106
(pk 8 20 0x2eb5d5f98d25e6139366353848a35d694b5175f6e2c3d1467f731b4044d4fcc75d09cbf43134da5ba5c24dd07871d224b729faf067d0d20d8c7dbb8ecd6e12efc624db89c63bf05fd75fbccaf3d0f2fd449b0a3d5de0dbac4d4fce6a45dbab0b8bceeb3e906da26933adc3cbf6b9c64f9f57e9f881920cc5e737abdedfae674a03e0c5f2eb3a50cb506cbd804c1dc1e28dc67dc3819e153508ce7f3d730cc3c21492bf3e8bc958c9b5d638a52382abb1a9d9555231a893)
(pk 8 29 0xe69b04bdb35c9a96a753524e69b13447b0e6d00c18e6274a83401bacda96bb624a62222eeb009b4479f68e139b1df6ea59167a4dc4089c26e636775839e7ca43a4dd1d7ba1435c9b183b21b495d7874592bf9d374a4b512668e69ce6edaee0c99f4621d4e5a8d034dbd72f07cab4bca5e68d576d9bfa5ad18695e731ee18b3c4a9db346d9a1abb00bce758e6ba7111e014abf200a9c9e8e29e0c812ee44048be49454b1ebcc7d6d4ce9d64afe26933a3826fea75fb1b5fb7a0491e472276e54b51b40426e63689dd17e4e2d8c24b88cd2d2bdb3799281306da205277f267bad1b3b8d4e67190e3576399117c26668975caf1387866bf8bd244a3420c4bf8fe5eed91dc59dc99eec12e08c638978cc8ea7222ed777fd98782b1c0f3f))))
(br 160
(pk 9 32 0x8a2d065b89e529ec30b9c6536e1a249f364bbb4ab392bac4fbf0dc3d724d75fe7c4a6a5d6bfad01ad75fa55686e120abac9e690a87361110b904ded36e2bad9f551a6ec7ffb26419447156b93e0ce38f490d76f7b2a9327bedb353aeebf09866fda47fad14a84778504a1c0fce5301fce17284af4581cd3e63ff28d2bf5db34c16103a0c32e57f56a48fe13667a45297c6886bf12495724a7866edf64ca630c3c8b687a855292e321b465366afd5a4f03b668b7db2dac290906c5e6c8814b51b0cf1a945ce4f713af759d76b45925759979b9596f23f94cb7728bdc827241556aed7e4df5c0bd6b9da49b6d1fe98251729de5329738fdf6cb110ae52d992fa6cc66c82a6bb9dca77bee2d3c6d0a0045d0e273081ed26093cf2e52ec984ee473d9942b70381e877d)
(br 190
(pk 7 31 0x77e191418f5775bb8b7def039b46a691985f7f61c3498c3f2acfc863344dd7bc0fe61e445c5caf78aedaa5a0f1c2235d8cd2792cef7a0dea07009cd87261388b36644025741b1b46c3b1c3f47299053631eea914b5879121394c3f5d2b949ad3785963cf5c0cdfc3c4575ba53703b2c2f905362efb)
(br 121
(pk 6 26 0x63f2a5404c9c3bf94a96f78a4c93154cd067331a6cd6045b7e095c82f641785eb85ef7b8be325f5ddd20d9ae43a7e5bdf86ead6fb9d9f3a8bca2c3638cc2a3fccf31df4a6d9a9c27)
(br 105
(pk 8 24 0x5236b9469492190e9b5234240f1706cfdf6cb098d6d40eda472ea93a6969b0369236ef9d336867026952d59b0c6607778f4a613a7e8eb32e34581f4e49b92888706836670ff1cf52f23736cb090bc262c2efb0f4c313dc87acce1e9b9f8e70cd494596fb72a2d3f71fab0ca109e9c9fc91271d756e7a894cf458812ea4a678fd869385d724d28263d5dccae4a7513bd3612e52e72c2ec3904d6fa4fc2763)
(pk 9 29 0x236c6df5b8695eeba9abac46dc53f236256785d0623d4d3b38e13f79b49fd2c711a1cac6da9b8995e8b5a85e2212bf1ea6e83495da9ac7ed9d9dea52e8fcadc385f3664dcce99e19d389bfa978f526c329a2cfeb8c33c51b662435c9911c5cc26a17d97584c681fce22e3f300f19fa94d2aec357734cfc714381c272451bf066634a0cc3cc6e2799ab8cea695dcf44a9f8f5b321dd2a73488775aec277729aac0e9233df3212c1e5bed8e2f31b67eaf37484da53191c986bec49f21b6e9e9f67e9cc33bf12f2871398815f99bac75b508950e4d83c5e446d6903cbf4b3f1cc1c829271be828c0e22e52602ae6b3ecbb9953904252469576381cfa439e66090e4de388f712dd4c8b3ec1e94d292bbab3749f2a79fdc85ec73a45f894da50bda3eb936a673e3925a3102eb88879903d74fad984a8f5b9878b41b8c5c3d63adc8729999366d25571364c682f9623dca6b20e1)))))))
(br 113
(br 124
(br 215
(pk 8 32 0xe3d2a9d44c3d195776516126337ada15cf5066d3ab1c5e170fd8626390f439bfcb483659c1e57642ec7b77bce8da3b2a1ae0d4b31e1c6f5479049f3691ddb28df876e9acc6523d36cedc6cd10b8507b9ef9a56fc0bef46d4b29e914909ee17619ad9f3e58e38dbb468353a3652115b9c8168f1d55a7a216bcb768a8f2b97fcaa71464ab8235bde154b458cd512d92a17391fd82522143097d3f2898db8cc452ee3295dbac5b639d39aed56a6a54fe5a30be41994ce39aea88753e4ffb64ee393b71b7648dc5bde5d17090e9458c5118d5c28515d0563b0d3ad2a737bc2f9f25b458fc16d5c1696053e58e7f3de36da05b5117d5992fb8174bde57719f26084dd65d2547ea598c249f521e90a5)
(pk 9 25 0x5b2a9293e397493775a544fc271c90c0fe6021452c6cbf417bcba9fbdd4916bac864a24c659ef7a96de85003ee46fa5b468a7e7111e1387b2eec8dbbf2f666f4836efdd6c976bdef2eca9bd0a7525d0cf331a53a39d6e33bb1d7b84e17090097acd35e384087189bacf3b7099b2387eae4b994a8f6fc9f04a88af16c38aec34184b5e53a50b7db0b7ef0987e1ba7ef56192adc7a073590c5e145fae96cf91e9288109a58f7fb9f2c776c7a6b35ebac6b97256d1af5251ec7563e53f76cda3a0a4a52053d2111b29d448ddd0090cb6c3ba4da25bacbac4977b66c0fbc6d39e5d7e65a51167c5ec752c2d8fdb0295570f4339498ca3c99edc5ec70b8275b96cc5ee6d7bc4a3262e08db8712a7ef76311c17639d666aeb7a3f02ffbc5b35ec3bcdbd36cb9e641a53d177d7888bd8e7f953a0e9fd6ebb0e83cfc632213172dc4e22f3449f26b29179c986ba42d7))
(br 115
(pk 7 23 0x190ff9a17639547a7059a9f6c089881038ea6e55187a3c2f373002e6a3e9774c30a269770e4dfde61e6c256d7bd36972a866fcc73a296fcb0e01735791b0bd4a0ce47535a612f79a37fc2977f85f3f91b60161e2c6fa52cb8d36b3d479f252799b537846d6ba7f758145d993f9129277f17698eb2c7f9b128934ce70a5cedaea91546af91fcd73d6bc3defcdb752ed3296b)
(br 106
(br 215
(br 159
(pk 7 23 0xc461d5a8bb215167128506259493f27f84e4527f23f344a32e61e5b461ff2cd11a833dedcc461e1d19a341e68ff8e68ce47f31da3c39d6688af862c83275e128d588944252709caf2f577085d9f7ba5d33bde0a570dde81169d6c4d4595c9ddcede988b6741aa528478b1d28bb636d8722dc54e6d4b8b7de98957dcb2ab29631fcc63fe8c458e1d139b4c4142ef73d)
(pk 9 28 0x140ef5fee98bdeb3d4b291b708962d8ffbe61a458509d29d4c25d0d4e0ef54b46d763f9d7d4bb2d82a52ce41f98574a0a9427312c5b2885eaa325fd120e2c17a52f67fa1b92fa2c5b79db949316e3194415a3266d4adab9d76f39f8b767dfebb3aa539145ef45a7595e26b2cebb2b3d566f5fc33d4b344b60a9451da948db61e5cf73b2de93e2b9d62d2613aed6782b2ca5e6dab0f19646f42784a4bb68d44d1c6c7f6d4a2884dfdd426cfb44e415961894ddf361d6e0e3cc47f74b8286a96f7a2c27294ac381c5b719d53f1cb1e9ca596e4d0c0afbd4ce6316de625bb374a479c1c6d2725a2718db5ef63a552caf3a829e8ae134ae74e7668ae94756ed171b1c4bef84cda5845b9e14189a3af79296c9f0e475ef36c1ce1765eee3134b44b0392c6c4ad1970b67319b1cc42e2bfb93b9758c25d2caf3d3de731e76e3d3989626753ac3a6d84d8da8df8ae6692f8eacc4434b65260a9c3f9ef205290c724eea587f86eb))
(br 105
(pk 6 16 0x4be14a61cb25f6a265712f56b261c3f511eb5ea5809ab987516bead96394bb6826d7dd30f16033931caa8950ce9f3)
(pk 9 27 0x18529c11af9d62dbf8965718d7b18f45162f60e5093ed815dcb2c38257ff327d759af09c4b28df8ae2f78727e5c550f65c02bac34fca5e10f7a44fc1bbf4be750f4ccf72598564f707144aae2df2758fc8f6fc635fadce2cb68d3e510d4a39dee1be6df5bddc45cfde6710b9c88ddf98e5b0ee14bae89c9738add3f7bb34ea6cd1cd304a15d7af2ce394ce68e2c34bbf7a5d9f5d67151d5d459c4b6634a16d3f5261009e9ee3fb0a5ab6be9c31975902a75d4a3909de6bf71a18579b03b0adc86df0ce20fcd4ec38d79c8712c933155bcc79aad5a25dfa7f7e8376e155c4c4ecf9ba66c17e1ba2df450cc7bac5d9cff857d197296f9762b8f7971a9c4ea7add376d7a0cf71395e15d8dbe1728b09330a6c5bba3fd5f348b59c2d84e67b0aee7c63382f7a0cfe139bdba1a2b9345b3a7badd3f3ab7adf56bd486138bf2c9d65116eac7fbf79a509a2d7533bccc251bf0a8eed776d5870715666835badb6682a7f4ea4b89c02bf7a8366234747e60cdafff2ff662f6f9e62dddd4b3d6b9a27bd283635e251293319d05f396f8960cf33d2eb3d08c3e10bec706dff43a6bee8bd83a9652d7176e97bcf76bd28bd878d8259d0ce55cb98ef774aaca40259a76d)))
(pk 7 19 0xd644ba8b970f71c0b69a750e44e5d5e975a784edc392f6fbdd3f368c635e4abacc7d1dd2e913a872d6269dbc22fd3003744ff0f8e241335cb8d7db81cc769a512a4ce46be9a3589caa8f6bdd2737bc82125ea4e1f80ee5781cda4a4d1a09b0dd65d6d65d536dc4f43883ba139a64eb5ee25f785c728bf3))))
(br 107
(br 179
(br 105
(pk 7 20 0x1d0f989ee9fa548e251b3fa99af11b1ca56e62c1f9383ed615c823e8bba26c3aacfeeda365afb874fa1f7e42696a94d784d2d1362c27ebc01fbd667ba89862e5f98db0fc61d55170531f9f474d7a4e951201e59ac4de44a79d313f619b51b3f91d4cd64f69aeb7c4cfa6bfb24a8a3f94a13f85da6067d35e35f644d46c8e5abb6412555ae8d)
(br 175
(pk 9 29 0x46c7da6da83e22e36a643031335e07d4ee596ba45bf8e44d9aeb945af5e175d8d9162fa1ddb57045334c5f36c705d6c7f1c827033121898a2d7f6c1762fa99c11349c7c59a1dd479d3dabf21a9c5c85985f7e81c6d069f55b98d789ad403275e190343ba8f53135d88f137b276d766bd16ec96a272a00ceaeb2d06a3c8e618b9ce1dd30889c0f81f28077e73bde2cf6c6dc105125e7775b3dc270bc721ae745e12ff977b53e289ae4b7649a5fa36399f9cef6b5e1d31260bcaef439d4ebab96b94233218de9d4dc669f988bea2c1dc0187d724dc06a7559af9dc1fed83e7e636bb516f60ff8d8f88f2f16733ff7a126b96e1f23b34e877cc7f620f90c8e72950e6e55c8b75c26fed35d019cea22785eb9e75d39fdec5ca8fb89817ded5cb97262acc873f947da1d5a84e5435cb516aa6473aeb87e9522dfdcaae2b8ea18f7798bccb4c727f4fd73b5d104db7764b56f497174188135e9b8d79b68b1ca90272fd122f539424336aa72ddeb27f3828f9ead44facd9130f)
(br 182
(pk 9 29 0x17e17136895d5a413981f07e7e33837f389d6c8e0fef40be1eda69b58277c4703cefb80f26d784ee41a41e993dc09acae53399fd73d711c013b1665d1e37b8d83ea41f1d2f096cb00ae5a26d7285f46c3e1d0f1b5af55949ee5ed3031fc013cafc3eba53c5c1869a2a4bbfe4ab475c83e5e1735f2a03a4d71e34587db535e6b53ab4fabf53f393dc3a4fb9c99e57e431cff81af2ba13a54e2431e53dee12d4c3b96470e8faac55a78f3ca6b2f43e1f81f743b96477f0b8e664391960813ca25aacbf6fcd7a8874644b5585a07dc68b3a735597947827ee9572a0ce2790f27f16473defcd78278cd64fce74c3938e0ca66bb90e8747d4fbe04e753fff106a338a8c204c825fca558ce99cd68b0d5384cbc3cf7e5394e94cf7178e5a6f209fb9c16bc68878cb89ee3372369fc82c345aac5c9b9a77e9c44c7ca3c1d790087d7b5f92c3f22193f7099cbcddb7303cd)
(pk 7 23 0x171ad35d0fb0c4b3e8a5cc25c3b8e9fcd10b93eb530f1637a8b53d92b47f394b506ff5cbd4d612fcc976bc3a273e9bd710fbc88e6296bcd9a02388926f31a532091c725ab7af2ed835489ffe04de46b134c8f30e3a2e3c9887e26cd1f05dc11489979d73fab8af721c95cc48857cd01e3))))
(br 209
(br 175
(br 106
(br 154
(pk 6 24 0xedc4b3d619ef6ab41e7f1a90ecf886d9117a9c5375d87f69ecfdca79739daf1477c6beacb762ff)
(br 56
(pk 8 22 0x26dcff3fa5fb749c8bcd5fcfccdba5212c0c6d5573f1f2dfcd598f5f19ced9a7e4429db9af1d53bde19e29f999b275de99fe1fb738b9d4ecee51685eaad566f33cf8d766273ece5a739fe4ce2bb319739cd19f93f6bca50e0544c871705d6ed9ab353bccc57643b0ce253df05cc4e722cfe8c6f933661b40f7c4b73db90e1bed0939700d4ce2ad5f96fc65ffa956d92ddbf764fc893fd314c2ea4bb4ffcda3f7)
(pk 9 27 0x20dfe22b95f9671fd678622db73aaeebc6afe5aafd573de72bb3168c99766b613d31ef6d030a6ae3e117bc5ddb22d72033a15c7c6791b6fb046c0bbc7f9034f9fa13e3f5b51b6068d9def6a670eabef49f8685c57f705f7a0947311ff46459fce427a616afe9b1fc251dbe4db897a1fbb2ded9e07fbd61b8c2f9d9f7a361384de8b8ebbdae5339368b6f6c675ddb9ee227f17030a25736a0f7a5a83c2f9d3dc06831ff4646d449fe7cd1910949d8646cbd0bf8b8f80881b0cae74377a098da961f1aff78445c220777a933dcafc8b83532681356ffea6265b89ca7d814fdea8b2dce9ef9b3de147fd4d3e4594e36ad0e9a3b745b890612c0c0f3a1f55a36ad7a9c5b4418936066c3fa63de4cf069b7fa59fe342a2433bc60ba869b4de8cf391b4e2259de393653f079fc454e435d7ba2c2818dbd55be66fa0cb526f7af35ca368b75d5c3573b8d4e75345beae4db690ce32e3bca619e6f6ff52d3f3895eff343de342533ab5764f81a2d1d6018f87eedaea9)))
(br 111
(pk 6 21 0x19772e321c8677988d52ae77b8983e443defe3e9568db31131ba09c1f2228f52c7eeacf0fdef4735e4ce3f9132fcb4a6b975c3f8b3de2f83f5a8777a23890d)
(pk 9 25 0x3dc3a4b05fc32f40c177f149cbae953374cc3b9096d3d181d60f8304cfc4f8fe0f09b863fa98f9bb6f4479be6d3d6f74ba3ac0f01d1e8e28b5e45d75b8a706f79db6fa5ce20f7b806a66fb0cda1fe8d6dda149da34180b43daf3df6649c4bde27b17f1a2f7b6f98459dcc31389b645309ce45cecbde133f05c17bf4bb6c9b5ce8eb28f45897bc1e9f97b7251e0f2ddde5111e12265309c1bdfa71b03e2e2252ebae47e0979aeddb418b5a71a25dee26778f819ff52a018bed11e850647f783fbd764e77b816e6a3673f5c4bccfa676d7e24e27fca9a24c6d3d1c101b10f017cdec0dbd1fad349cbd41bb299c8fef3606373637afca7c17e3ac369863e0f4dd33e77278969726ee2264daaca2266a0b93d893662260de88632edf7bdd84fbfffd1e459d1572e8d9b41df736a9d5a1f30fcd76d99881803e718a990f2707e46f6646e49b5bab52ecf94556f375ca61607df4e9513097fa6e62311a138b11c5d4dd2e46d031b7cd06d309e3f867b80dfc177ba0dedb737ffc341db92e60e7e5cb7a4bcb)))
(br 159
(pk 8 27 0x25464d6ff1c956b972b138c3c74295285c42e41e71972cafd5bc6351d6684c7407bd174fc62da7be98035c8491b76da62f9d5b5d709a7516e3359643a25a6c19da67f0aa6e264713465561faaa4381b8c09aa8195efc038b53fb82f9c8b33f1deb971b705d36135ddcaada6f900c0338936711a755a09dbe68d1b7009fd67a9dce8e831c74d3f7938c39d3035ce1279b767c16b0da67f56afd3a8e556ff312f40cd39733636014fc4d44b90da66513a8a33381a2c68db88ad6debf94870dc97e31a8365bac92ed62bffaac6d621fd8bdc45ebd160d95c020fbf023eeddb36adcc4ca2dc403793d)
(pk 9 29 0x1e7cc9aedfdde0dcdbbb4277b4a13dd0cc34f3493f6e5116e4e55b37f936f3623be9c3bfcc4ce4a7ad1ee95b766b66ad539ee271ce98cc055ee62743c6e215d2be6f7198674d5a629b83db226c0c962e4883da6691980d8650aadebca22adfa259e8d1bf49f28cfc5d09c347fdf331030e83a7b85f9b3aa9cc744d1df32da99a470fafceb89aa70ff994e0d81b13a63044d0cbf76669d598879fad4e6225bb32a1352aa41f3b7ee9529dc80f21a674df4dac05f9744f576433e5685db6f9eb12d7fa37b9abf13795a376c5f3de099be04f729737258fc9cbd9134cd1a621e4d98707afcea2691f3537d309a0fd7aa4397dceaebb6259498c7582f9a61f2a342134e31074caf6cb6d533d368d8f816aeb2d1b5c87d36d6076e03edd7e172c82e7abdc440f446619d30368e79cce79ba85f9119965741b5ec7c1443f0e4fa8f5fa22d31989f0d9676a5faa4bf688cceb3707577ccb233290180736df4303f6e752c90cf90efb94ee42183e229b290338ae41b29d3b58b7d376c2728afc1b389646a437a94dbe1734fdf66ab00c03f7627a190f4bbcbe6477af12d56955734cd622738d396d04e3d73b7cc43f6682a56e7deee52ba6e26ab97)))
(br 197
(br 145
(pk 9 35 0x3251f7365a77e1f61808c79cbf9b8a32a310a4d893dc3d7e85c94589487d54c17af7157f83d2a4cf684b997e954694516939d4200d38d78013adf97feee2a510cf2fd1250854f79393d76609a58b4e75539bfcf5a7137787b945dea7cee355db44aa017b4a162d5fa26663429b93c14c65d5a3bcd94ebda2265e5be58f777ef96e31057151fd2e6893199a2272dc4cc466132f323645ee7d9835f77787bfe6897fce47bf207f9c645ec99deff36d7694975fd381fe79b867966d58b544a14f86277fbbc8b7d121c7a9b97fed0794225125fd3828f74aef4b9a7cc288b75ffb996bce6834bae49f5387de6df25828d6e171984ebb4aad3df7d964bb64aac5abf44c02259e537430c5a2755128ce15d953a6ca70e1a2bf7bd16b94cf719fdaf26c043f4dc0112511fc2fba549f6cd4ead79b7cc4017359)
(br 120
(pk 8 24 0xba2205bef016b3425fc3e3ecbec67382d1b348f254bab027f22179b6097b809ca6d65f56aea557efc8781e4dfddde17adc252756a9094fb74f968bd5ee735327ef72ea0d76d14b161101b6d3bc025bf3bd79457e354b87bd55a4c3f87a0cd18fa3877a50967ddb6bc6d688686ea506ed18335f362ea5764b53ebb612bf3f8d32cf3c3f1974a25d90eba13a503fd47f7444b0be7ebb89b094ad78136f7e257bc585e03e6e5d2f35fee8b0085f56600a2c7cfc97f7726e6a7526c1fe661dcddb3d025b494a22a97933de539f47cb53f29b13399af61e5c4bcd9def3346fc7bc664e510efd2a9b13c7b2ef20f9285)
(pk 9 28 0x2e85fcdb6a7e2783f36ae0f4a6fbe89e5e25e302d1a13774f4354798889caf7a3acfcbd5a2735f85e627a435db68649a317057e1e571b5de94ea2e9e8cdead14d95d6e9e3e4ef830643e7e03d290647cd5667ca6c48ae1712991eb0e63162dd2f196e4b30e1ef5a9b3e4f4fcb35ca1f8667d2797afc24c5b4ae7bf1cb89b93c5e4fedc33cb0b93f5d514a3d61c0225ff84fb7797f17e4a7d2fdfcad2f977f8488ca9ee1f91443d1d6577f1b6779f29402dea557252d79ef3b29b1477a0f8bcf4872e7d528a6e0744250b9ff7dd276193436a5c66f5e5288512090ee95ee4d2d17d25f7c62ea3de6edf7aaee9e03eae947aa76fb44a24f2184e4be26ff947bdf3f566e307d762c36a55cbbc368be1c1f945bd6bc0bb695dbe512ca5d876890d169ff9869e428ff1f0ae830bdb65c34f70f3bca295870341a64a17293f2e4fe31eb5cdb972c4441f122e8ca566a4e220f5b84989dec3c596fe6435f8833209b7179821ff755d761bd85f7b937beae5d3528aecc8a3c7d0733cbac4207b62d44a515cc447f77a851ee4be6bc255a691ab693d874cf475bfdebdc621a89543c97957f2e98808d7a9036973ebc93)))
(br 77
(pk 8 31 0x7c177c8947db4d2e77d08f36d2f759b169ebd33c9625717151ce9e5db45b4661db725f4f818f9da867fe05f72c8a8c7c9fc3ee5279b435a6fa2366d3894cded2b6a0fe982bcc1f031b7743a0214a395999055ce1c4a39097eef32cb6a01e330c5fba23d0cf4197b21deea5948960da1dded26c58e25cfbb7d7e8064b1c4e40a03179a44d151b6804b2dab0eef0e34a5edb52aa7590475f91df874194987a5a2c02860d1c975fc75a6e62e48ae90e2593ce6430d14fbb583ada92fa60daea2c4b4fcef1f6f51b002674447736a9f033dd2e96fc7d2ff6abf486330512dbef23bcda3d12fbdcc5c67ca2c874a3bc679052a6f61761c1b6d4eb9fe5c39b9008deb69d0e5e4de851871b5f91ca678e904ea974bee37f8fe32c462f267eb31de2e5dbe40daf)
(br 65
(pk 9 31 0x744fcb84fe0dbd4a25121a4bdd0bfdea53a8773217add1b38aea5c744beebf39a2c3977954021e37a94b7d1f30e5ac3bd7295cbc66685cbfa6432ef5d4a25f35f907caeb65b8cd5af5219f4d6f3df236f91553c477458e37121bde1d970cb68968da535e1d2090c02566db33c2598e1c0cbf0ca2debd0eedf46c0601bbd59972033bf8c039d67b87a53df4675c693d9a382f903dad1c269b4343f520fc0335e2059a623b74e612393e9fc471b2a3e96f7e5fbe6f235afd06731ca7e7fd239e47576f32dc8bf735e5a9352e7c94e98f5034cf5fb8c7465b4ea1386e1db9b7285ed00f6b6d472dc96bb7f988bdbe69b9daf0e9af973dd3cb7358b5977d00cc5be4f0ccbafd3e3d5b45e7d4bb88cd6987bfc9a65aaedbe47bae8b29b7a2a8c837ef7fae46d972dda6f74eb7fa3a187445dd13e752e646d9ee1e5cbe529045d2283953dcad97316f93c86f30781febdcc6d088792a912efaf27a25389bd6d69ae90cfadf1f4685)
(br 221
(pk 9 27 0x1bd9370e0becba96dbb45a9d27c827a3903eb5952545c7d6ddb721bd8f96aeb669bdcc472593ad9c52a6d6ddad7967851ef6d208e818fa861b69fa3601afdf7904efbf1f43edbb5e4951f74c04a43a3a747c1b7287aedb4b7e33d7ca84d2f0eb112d3f1a7e7ee710da665c13bc87a32956bc9573002793d15180274e24139a54c53f7d29255a66f643799c53f369c9eed38d83a7a9f2fd04eba39179cfe6337f9de433594aecf2e356b443ce7bf1b65ce2258416d4f818f26bc2d19c3938a7e9720a963ea1a360a0da7ad3970eb58f2868d8a2143bbdf7801bf7fe90ca28eb0cf52cf2f782f9948bf4c5b52e0a258181500edce5bf39588e49723ca5ee0a9fe883a020bb7686b5bb6989c5ee4f2e40c4b294f860ee75cc566c4d6e318cb92efa5914671d3e51b03359e5c441529fbddaf0dbb5b49f0050ca4f28ee36b8a7e7789623bb5e735edf9)
(pk 8 25 0x4a01ae7de6bc6d4139806e335ec3878d7b7b3dce2b78b0f44ba7d3f12c97d7e9bdbdd29d172da8627ffc2ddb54b58a6ba1388b7dc632f70138d2af75cbe86db3c8b030a4b80d6e60ee8da679acbdafd7af38b6a590091b0a3e055b9c672f20e77a3d0501b7d3f00dc4dec0327e1db52c9ee624f5d9c65c324b16a39279641fa23e87c4a97cd63a1d2784787ac097ead4b2f72e5eedecbb687a3bc96a4f21e87a77a54ab44f26f77e057b8da36e99ea5d2a508967303df5c652cfa3e523bc7af2315bdf8cafde75f98ae9af275c5a5c6ddbb48e8eb3dce81f726f5cc46dfc061f7fa7c2f3bc063a6d83fb98e9952debcda7cae46d87dd6c5dde8e23e7b87865cdebcf477a903f1b0a954b4672cc520ba569965c6f7219ad2e1f45829ccf2e5f3)))))))
(br 179
(br 83
(pk 8 25 0x955ca366bda25260bae5c8188e1f1a8316c47cb5d036555c3a1c44a36ec839ada304c1b0ed153b2ce652f2090f908720e5481806d6f36888175c213a7f0d789c346c57ba01b1d7e8db3574fe3b0610e58fa211f106258ef38426a9a612789a7e2516d19addb04c198ef20ff0c480413a9bae8b6f85c722d8fbdb198f3ee6b68ce79a09950574a9c5e55a8d9c12385ce624d68305c9a2db08cda37f0422475847c71bdc3ea3d4bcd4d76d1b6163849f57ecd3f8e85c6807747bab80f2edc4b403c2ae8f47afd6bc98d7a1c27e66b569c09c8bc6a97f911e11f86292059a09de4797f0d6fe9f9af0dcb0d790a7707f161acf7debf84e9fa55169391ee4c711f74535cae868f85)
(br 105
(pk 9 24 0x192988f25aedb7a06f2ba30f0a530d743c59bc83d59a4e62a57102cbe32e92770135f93f40fd7b7a4b7203fd1b9078ca8f25614a9764e11f97cc29dfb225a139911c4a9a955d8b1ef96bac20f6b0bca7a611f4dbd27a8f0183c0f96a3af3a12572ae9af1c794b54d311c8fd4b86bce2c769c9d2d3fb2d2a53ec9d9df2884c1e9528b1da2fc9876103127d11bdf5cfecd299af5db19c72cbe5097f7313374298a79af2d665f3f2ae342ed07e4a694c9ad967af47095c83ca33c58af3583f4cb328a5cf223c7ca69563bae268d24edecda512d49e23c8e07b0b0c1f23e3e9996fe0d2c0818f2257479b909f03f4585774cc5475b3f59a969bd61533f91cc59623c06643477ac25af2ab81ebaa3dfe6b267793083f95a24f102519c0cecdc8dec8f0fbf211f09bd792f67b87b44a26f667018653b87c324d4b4ecad4aec71faa8478274a1f86b7a4717)
(br 175
(pk 9 27 0xca9966076c089a9f10aeae4dec1e0787d44bf4588f41ae42e2116c2d87c06f7b16aa32ea680336c9aa3c1e41b7b31698be21dfff6ec2b8bf2a5c85ca2ba6c08eebd066f6bb16cae16cdb32190f10d19c27d7e5d3f9eb39edceb62fa7e4716c03b3dbe644451cb4183e39945166bcb728d7e7f6f9969a8f275910b30337a2e0be5da2068ce0bf0ee5c832575393b81dbe472cd727f7e449be420f70451686f61e7181b2cae205740f8b5f96047e93ba8f08986df14c4e65a6cb7bd19c7e48461c580c2435fe6f6258f81f51f46712c24357e8841cb304f06ad2898384f7310d836c889a4e23863baf7ba3ac2f9fd1661dc8fd0d7e1ef57e6495ba14ed79f257adda7842df1a5d5aba61cd4aafc68357f96166241a2b5c20dde9951ebf5693c3e6e49a95570b32b9083f65b4c344b96cca3af0be1715c4c1859836c6bf0f0a5c7ea7e515f9937ae0a8f0cec0a0c42955c81d3e1ee2703094ab9442365eedf659107b4d3f3db7e0dbb95715c972f263e317b8c96a214fd6e6bc25be60afc36d719a0bee0a88988437b60d1af0502938bd9b84c28e97bd0b19d9dc6bd4c5b5f97a11fc7e74576e903a7c0cc2c370493f99930909a2242f9cd2bd9)
(br 182
(pk 8 35 0x63bd5fe8eb3fadf7985f65afd1619f7219d49ee53a13c82138e17b8928fb956972d6004cbb2e672dd072adc212cc8d04f57e5475e4f91c64c719c212c0c2f82e4239569cc7c5ff29e43cb9f33e93e06831f98b35c5ead35e6084b9f8332d1f36b7d840f8de515c7e4ff1c8e39dd0d728117358640625e593cba0fcc9080330de43e2d85dca6bcdadf535478ae421a6b25b19c5e4f5c8be1ce7e7265b8826735cb1c3f5d5723b91ce243610bbb25101ba102ee087817c1383aded5f834981fcddb7905dc642df087dc533c8f861a981a7edf10990ce2d569c44e683c93259b57654091312d3f76ceb61f83178502da2d83e34e2790cbae6d7a86e106fb9843ea661a5b8e19470d26bc8eeb65aa5b96ba0d6b09ae61921d3)
(pk 9 34 0x1b6007dc9ef31ca7ea6d816339c4599cedaa691c5e867e27bfc3266f735a99c5e412512205d4c468f25a35f94fa2cd162588f091f1c41cb7c4c0cca7cb91e5f919570572db7b2e1b4c8495ca041f1f8aeec8d0ca7c5edc54d15e8f17c17c022cddb7ea8dd90f9cc84f3117add38b65ab1d7735e7531326b218bda8d9aff1fe9334dd093cff35f280ec114d03ad5ac7cbe62cd1a1e08b5c6689662cb535356045392c6ae8fd3045b079c40ccb00c4cc8b86f74c6bc84b01f0c5811a476685c3e8777ea8ce0893dc721d088a0e9c257464693c8ecd6387263b8930ce580745b1d06cb712a9f212e52d40c5a9e5c13dc35afb200b0c3ed35d35e6b092109ae8c84805e65d7e55c39d4c4fcc38898e2062bdb2f509e7fcc69af3ebfd775d9e6711028b1090e03623314c4e79a78d78b84f1d5a0d0c818f242cb279ca4dc0d5acb1f15fa64315ba61e1334a2c9fd9f707c138e237cd5a1783084d1265fc66991f84c20d2ff568e78c0251279062704f4eedbc988f38417daf06bf91c830f11e2f398907c830fd325ce64f01b44c135eec911ac06ecb6ae8e7720d1795)))))
(pk 0 0 0x0))))))))
(br 151
(br 162
(br 125
(br 179
(pk 9 29 0x6f2b88b0b1e7f1af2083e570ec848b5bb5ef69bacf12c6e8f12d274dc70882f0c63ccf5787e7f26b8760cf5cb0e990967b44b0be0d9d5d87564b741bf738736f31ccafcc78a1f98f1f0ec2c193b6784eedf1b0e8c7b4dfefa9f2939678313bca87709067b026671eaf1cc26af2b551149eb7c708c2b6bd5464dec21f35dcea51631c296e65729c7459d6233a0c8ad23dacf29a7c87d5e1f9fc6667a2da6e763cb50f1bc95cf72079a664a6730ea0d842c37baa93d55e1d1fb957269b9dfca697a5319292113e524f221bd2ae6c796a5e96ed7804a67f23206ee40b0b44fcb3f81e423faff098e444ae3ab36f8364f5b6c7c52beee03b177727d96526d9fca5a84fa3f4e39c51d668e49ec710b494ae48abf0b19a2c577f191a47cfa5f8acebed06c3a858bb41b298eae596ffd3047626213f95f0c658f94bf92297ec7d34a5720dd1e4a6a3252ce52695bf38567b6fc7e3f911a4c7142566c9821bb3e3a4c65598a1390a1697adba9ed0d9ed3329ded2ca6fce35e5b999b294238f7f7fc7fa07f48d1e3e4d72250f4189efe576584cc81e1b2f)
(br 165
(pk 7 30 0x34ba5cad9aec761f8c9fe8cc4c74dfe3cdae6be84599fceaab08a7cbf4a53964840f96b8f079cc94a5420fcfe738b12cd8564bbe1469fcc5c9086ca5bf3fccdb52c94aee2b34a1c13fcefd729b96556de12ff97ea29b451937847bebb7d09f265094efa4b5f3fd764ad7)
(br 169
(pk 8 25 0x136eaef5fa537fc35eebce34e2d3ee6e73bfa5ba841ba70e8762b94de5087e590fa7cd9107a43fa824c60472d3db61d475b71fc9b48678c0e1136ef1420da9eac5b9823d9353bfadab9cb73295df6e9f3bb85bb4d3bfcd7a6e3d6ea4f918695aef84cfe9130a6c9f11298ead7972b6c362b6d5f45bb5e26da93e948a1f4db1c64656f5c8891786738fcbb942df27df67d4dd17b516a1f3787845286f7ab1e2b7dcd8b63e43c6474ab4a7da93ec8cfb0b0ad95af21)
(pk 9 32 0xff35db521c5981ea585b4df427fa9b7bc769b9fd961834e7572fb6bcab5f8f62362d0cf28477da14211dffb709ed3021d0f6e7b526e6b875af57294a2fcbfc7b5e5fed4d96fba4c21adf9b5b75c997d44a6047d76d8a67b279debb119ed35ea25219c51bb8748b63a4be736bc6bc365a9de2f2afda3d8eb4e1ed4edf534a635f6f6da55d9947b52918fb77210ffbf1f1d159bcb9232907e9ec2252f1ec4aa265221f54e5b9d116fd5cff1f292aedb1810fad79cf6adf0ed3c466ffb4ff50a55d97ed74f9eb1609b6beac7b1d179de4f11942a3d4d4a222ddafbf1f46cb3e5093f56553bca223ff45aee4cb214c57953e5278a8b2fccae400fb56729078844f5fb99b55094fce35c6b9eb7e74ae5277884fc8ec899622d32b89dc2c42b9293985a7a9eb857739abc5bd3b0fd8427d8781e3712e113e4e3ff39f6cb1c8e9112ad411bf3272ef97fea5baca1c4fccf508dfaed6ec71d7d95c6fb92928f26514527cd794dfe822843e517f9de5ed37748f37da4e538a9b55b1e2cd373abd5ff4e4aa9458840ce5631f4e19eab0f833884567506df65974a6f964adc88be6832994bd6d774dcef06d16b93d95c44ff5c89964c93ec735ebf69))))
(br 161
(br 120
(pk 7 32 0x5a9cc3c9e17ae06fd5f1919aec4fa4344beca07c7585f2412834a8a33f94fd72ed1c8dc51cc68cbdb04917c8245f6399de675dc1555abebb79b9dd2c395ec21e711789942079c6fc2f0b4a7d99d7edb1e2c739b061c9121ef232929849a91c41e5aafc97bb419c22d43c0efb3297b8f148a5cf2c552ece6c74d97e469c1b1338bbc39c94f92428d861e65776b2cbd21)
(pk 9 30 0x50ab89a56f9e476cb72b1ebf5d930b49cc1b4587135dea956e51059e58f2adf80fe2e1af9484cf0ada46955c78b240f04924feed94e382c5e9b7bc9ad4ab497b76a1db1e52a627b7c0f26edbc48aee63c4aaeef3ed14a69c53b9154d2ca3ec163265a70af112daeef7bb651279bd3674995c8e2f20b1e54efc9bc23bd494e07bf89ae4a4a11dbb6798b22d9f115dcaf2fedca13a7ec5adc949e4a60b127d9f6d28b209cd4e05befda2b369f5296604bf5bed6297e128b8ff30e692a42537788c82d960d8ec4572654f93726702a4e2b1c8b12329a8de1b55adcfa7b528d386155bc5513245e990fd1f5bc16d4636d84738a1f9cfb37dbb60d8c9beef1bde537329d816fb1cc9f99edb9195362dcd2413b57c69df2382c4bb6b91b51fa9267119f628c9378ec7a983ef65ed118fa7677bccb7fb7332abe1e08e4c49bc2695b330c3c4bcea72907f726504d7cbbf99121))
(br 119
(br 159
(pk 9 26 0x25b5c37a88cb39ea419d16e9cf5bf20f1cf56cb0a4c52afda27fa42bb04cc37f6c85288842ff2bdf622572b02ba65f82b8a2d9861ed392c2fb22d7cd36388dd955bec1ed18ed14bd32259b0ac84bf2215afc4615267f9fe428a6a0470da6cb76d479f2214aafbd50e17a74a62176c2c926bba4821bb9d4e59119a466bb0d22321c257e1bafd73a9e4a6cd72cb4ce9a6c35f1a39e4a889bb739eecab4ab665d7bae59c77fa884d919a528a4b4db4f681e0ecdeae234cf7d84c1a6c4422424cb75353ba4ef26db4830a83b2a1622937f48bce3528ddc1a0d2b06e7cff4ad99ae277bb1090e0d25a733f6e29eec79ff3fedc4b56215fa7cc32fe9cd40fe925434d9e712adcab1abb2dd54b27910fa8b792a207515841e36ecb2c3108488b34151582ca2da0e85b462b76d9621196988ddc0f67ddb159e4426d1922ddb2dd4253db7ef553906ac375d8d719eff10bb6593ccd9c835a6262365)
(br 114
(pk 8 23 0x3cc3cecf7e997e9f0ead54e0d532b8482c0b9537b46410c96c6f49210845b05c6ddb34c423a6f2aa8f6f5a253382cb76cae12328e638986bcc5e531bdfbc0eff66b461d908742f0987c7fe372ef51cb46d99ae130be7596c2109044a4b4b94796cec972beac395157c93a61db687442054edb5739ae5e10bbd4e63a555f251db34da977bc3b2d88fa6f10f2483c4d567e5a68d8853384f98f984259678b7b288da39bcc33a3b0264b463b109bcc33af179bdf85db8b)
(br 204
(pk 9 26 0x2c3449d36418aa74efb0914ce8efccab9737ffc6d0ce22c243c870676894e476e22f99df5f3fc1c4c9f072822d62c5a96c394f1fa7fe18ea961f7af12c35d6be7240f22d4c84abbf1b5272887d2e4f8e4824bdf95e3bfae2f158742d2497ff0ab7f40e3b16d7f14752e4cece38ca45bf6fb0e6d6115b0fec1af27492f7ec375d4ebb9d4a5ff9b4ef1c8b664425b8bc729527b08ac82ebb1c42ed9142c7ea4b0e2d7a3092c56c7194169390586511182aeda6c564c7eaac65970ca56edbcc75861e228764942df266113f33cd94260fb2cb8d1b58665fb07c849250bfd2e6d0987884c9e7963686484ae41779b6418f33abf4b8e45ebe4ef02c2714ab0f3b25d4c683b7e07b6b28745eff7df6d8703b0725fe50a5c1a76bf792dedd27739eff37f98a438af0f538342ddb7f8bc6d075ddf7847bd6ea6fb4f3b22f21c66e77a93caeff315c714c578b75553ac08e9e6a62bf346a6776dfe2f1953c5325b1c1e3e2bbfc151cbb6a761078be2c26f3121fd8a2c0d348292537ecae2f6683cb637d256e0b49c9958a612264eed1a96fb2101c8bdf292335db51bae579d1a7f28b16c245621c3e5)
(pk 9 29 0x39bb11afd4e9dd59632cd1b6bb05b9fcc517daf413be331964e07ace36839bffeeb803efa99090e3cf7ebe147cca64f964463bebebf6cc72330390effb715f1a887cfd44f9310fa63cc4caa0dcb62d48460e9b9cfd612d32bd4fca2d57a438bce70992c565eb2ffeee3303afe49e6124f1b6390792eca2b0e56719924564c535ebae299081fa643db62fce82cfd7346599d3ac33d8e2f0927cef0395eeb8d2502d22c3c25d74d8b53a1ae05db7d8b51f06bdfc1bec1e1f21d5f1399c06abd1b2994f064a99c0f8b37e5d6a77a6c59baefb36c0ca29369afd7989dd281f4e9b5ab6ae91fe83d864a8a13160ce1dbf57f0916260f499d65d8a14a8af50f9655f6594e7d659c720b689655f4bbb63acb7284bfe0cc24c19df6ea1eaa6df28bfe283c7226cafa12fc538b4f81e2634c3f0d5f2112838f5cb49d36c72bc268304e49cbccca2f1366d9d4b8d2fc5ecb791f58592e877f98e1bf615c5976f51990eff2557dbe7515e4c1f77becc8ca4cf7ed992aac3b252ede3fe2c857bed))))
(br 113
(pk 8 25 0x7f0f7f8e514464be529b76c7694d79ce3ad4edf278048eb0f1daeebb34908fe8eb45f78425b29e541abf959895c63ad766939ab9fe2136c71454da08078db2edc468cc75a96731cf8b08228abf29f31912999e616df1293334698a9e5344a252776d9af791cfe8ba62bed7909ce21146affc8a3221cf8e71905e68849f2d0cb4c4241292f0c99b159f17f88443f2be04231ae35f852bcc1b105c4576e2b9b444bf36ce6744a256d10b096e9709d7eec462b1c7c4c22120c2c34822b29f4de3871fd84882b9718785282c7f2153421529512afec522e9e8f1c3d5aee91fed75bdf8cd5695771b61b66d5597be21db4a52c3d5aeebb2abcdbe4f52d2e59211afed129c48c11a538867a0d2aa5a6778b98421f958da445f)
(br 179
(br 95
(br 97
(pk 8 22 0xa058694166d1c847b49c4a3fd6cb7bb9da55e2a7456584f4a571dbd5ce221d79fcc6611690c9a43ce21cbcdf9494797a6f419c74c348b32f657073e83d7e8cded7a88ce2e7ff03cf27546e71796aff15fc62c391ff2c633dfaee1bb7c8949e5a68e1b41d372a9e55f5faf6a9c84325728cfffa66abc5b7b424a48bd31a63af2d4423f2447e56e26a5129eb4191cb39bcf22f847574561c246442792a9d8f5afc8e1b80fedc20f1c425b4f893)
(br 218
(pk 7 25 0x63954822622bf52d165f878f22467dcee5ce832965822a69493254dc75120da960f38216250998a83b9cd72ab2c5b1a3a8821a4deb1068b65948384bd41a9628a445974e67c4ce0aee39aec2dce2fd3129c57773f9914ae66e1b2ce72117e13091cfd6f23c979ffce6b8969a212abcc6be9c7e257a9c85e1d8df1)
(br 86
(pk 8 27 0x394324c334a836983f526f089e70c2234a694b4c16bb9bd2b14831da78227635ee6a588106dce2f5384d54848125279fdd95388f1d8e6a45b3ad8e28a5239539aee7382210b2383f26b0b4c596f098eefc739686f7c88e1a0c281112ce6f5b9e4c84c6f1dc1a4708efcd2bb455356e830fce2520b3c834db0f0cb349e393f8332d7382d11ec671c9a5cc5e39f0c88447e830c8d09e47085361698a37d3948dba76d816255bc830b21cd706d4b16ca616d2abb4c33854e131a52d8488724aa4b70df6e07730fc9472a5836a72104c89e4421fc5439f1)
(pk 9 30 0x2b9af0ec84496715ee4214a8a108799b8ce29a91bc8b4c7f2b8e657cd2ce294a0f1cc9545382f21625af36db9c732f30e4d04d34472211d32e41232f386537086476c262fe69aef2c23eebc889fe63f2db4189e8edf1614c5eb7ec96a6f27739a0c9e01290bf4d4da70d1cbfac2605bb36ecd6d44b15c1625f99e7ca23c577078a8253c2645967390b4ce74a254a9789a0dc2131343f35ea4e2a5db5e1e77684c8bda6c96f77079af608e76bd840e05c530e580e444211b934d38bf2fd01d6f771130fda4c8753817a6134bc549ede0d799af27bda23c84298beebb7a41576f2bd1645c18de945b1ce289a0d0f6112e9b9c212f0869cbfcb1120cde53522529dc972cd1486bc8a642d36175b03c42b93cd2c3cbf81e347f6dbe403f39575305f712d4762d46bda5ce59297a0ff1))))
(br 120
(pk 0 0 0x0)
(br 83
(pk 8 25 0x4585ebd52b14f203ab93b8b68b26e8ae693bb64205aae2d87ef55cff93257ae0990bf86f03d345b6161a0c3ebf4a869e4484c3f0d45bae2d81d2a7f0d96e13bbf983495bae1a1f05bd49ae5969509578e62b2f4bc39afd2127c0e1abf06cd794d39e669639af3cc34a516db53099af304c775b6eb96716c8ade41842e624ff4f2ffcc8a16a43fe3f8916d868379b48398790d38d7e5ba81a15b782c8bd9265f8361e13b917b2dc42f0983ae47fff11c36c32bc352ae75f9e6bfa722388bd8ea707f880ef5132b8cb1083ff80e73125a9b205b2cae6cbd40eda53aa857737d15fc41f614a86bcdea2b789b4fe44217f9813fc0bc728b3e1f86a9cc226dc8a108ad5ca41e95459a1566a736915a4a76cb5e2b9483c56f17139)
(pk 9 31 0x560bc6da671f4a27c51fc5725211fad13cc5a54e5f13e44fb6c34de5a92b7ae2af176f94375d91d7e278786bd2ff9dbb6d16252f0ccc8def21ad141e3845967f54b0fc7eb44ff4657e7135e830786e101d6331f9ff475ec32982c7e8c90b2ce283751af08a50d80d7e690bfdd516bba6e0ebb7348977c44c33caee6965f07a78943671364352a24122211ff3fde4b2b90f59af49c8e99cb58ab922c8848c87ec2399fac31fe5612f2089e71eee02c49e4c74759e9387ede4239b89300f570fa5764bd3a8e796475ca55e2c20b75ddb159e55e023b6d3cbdb3e1b9a5dda2776bcda25b9db509cdce77f47d0d90acf2bde2aa113fc84aa3fc84ad4b788c8425e0ff086b450637e5ae4e25b0f32d638b68aedbb2388798e42617f91e731420721dea754aacc4521110795987c4e42b8de421a245b2ceacc1b5cafde24ae7f3))))
(pk 8 30 0x1d74a6f53f9bae0d86ecb5d9d4f39712b8997fe3306fa8656f5508a8df8de29e5cd8f6df88ac92ed214c4496fdfeaf894b2e38465156fd8e19cc21ab7ae504689a45e7929357f9049f26379f4385822e53e6506714a083c1b65abebf5b6f3b725d4ef538a6e4ab76592e820e614bbe8ca32dbb08975357dbc641e3791639088b26f528b9c55bf35d4e0db5e058c8896e9456eb994343a65159e65c19c5b7985b0eb2e11287b2c711fe710f32cea5194ac3a66d1289e77714eec77fa9ea4c4b6e69bf3fc72b7e5c565b6a63262d694dc1c7dc215fa8566af33168edb88db7d3762d7769436d8c0b2d6e72a79deff61457a91d29085b4ddaf3b23))))))
(br 180
(br 161
(br 169
(pk 9 25 0x88ae690d3de693241b798e2bc8878a5fd553b5e60f73c1b254ce2992bb155de8b3cdcef5329081ee96e27c2177a4942aa8b6ef63bc77e39425ed16c27d32bb607f7b0bd5515d7b27def68b76e6c34d5bc8c32476ae4f252778abed07995db459049f5a85eb496f747d49bb087da220dced56937f31a577d4940e6ed34c4fcdb1cea07fd64308e327f5c9e775d7253eb9e4dd42b757698a7b62b86e3c550f1053e26da486421da44ca152bb1f564f81682ed83c1b10a4925f4691a5f6dcbaf56b01bf53768fa21bb156607dec0e2ad042e7506f99fd6fa19364303feb037da9b9526d8f33c2baa8fccb143b40bd316c224227eb40bbb92b8e7f5d1a576dcba2e24c22b99450bb0e6a37021e0795e44e7f563c581415d109c127caa2186c2145134ba43c221ca987de21878d78f61c5086e19c755ec94472af493e02b1504bb33c432a91ab39def6410bab533caa1b9a6ecabb7fb)
(br 179
(pk 7 22 0xf1bdbaee23038afca0dd0dbe0df8a967fa9c776c8901cfaf511abc573306e21aff8a98e1b72aa84fc76b31d6e1a7d6e55dda6639e46ee788451a2da412b7c78391bb9435bf59886e5119ca941b13ee223bfa8868e7d15c720e2ddc5e4df332f0ed27c1b0ed1b8a372f18e24aea1a624abed13f7eaecea433eafc0f9f05e9e0b5f93e1b836e3b9fe92884fa10dfa75e7)
(br 184
(pk 7 25 0x898f57ab3cbc7da35229c137b1da8833ca37e9f7ef0dc1f86c4aef3dafa070fbf688f0d699f10d2c22fb0dced08a08ca237e039f4a20ce352786ee74dd7e3b5a4df1792ba99f5fb8ab946a4f0ddc675566c783383622514dd543a946accef209a4aa074dcd61ba181a3b442795d0dc43bf1a5eb110ab3e534eaa267f47e61926fce43091786ed371)
(pk 9 36 0x1a6124f67d6e63badb45308a56ecf89570b8ad7239b296e6d8ab5de390882f25caf44f4363cab55dfccf61d8f1eb7573756652fb285cf32d694b9d8b54419c734f9de350ddcae32781ce9295593ee503fb25ec6a7d7fe9544fe7b3e7973dd835044f430ed23308464328fdbb2e510d54a14dcdda5688b8419c9f1da1b93c46ff46ed126986d165da284beca48469b8a284b3eea3ab8c8623069a836e53fac71a3832b8858f5b60d9553cd61bfeb1cedcd1955fad160d9de037ce06fceaab7459d50c51171473e73d5851bbccf10c3721f3690a53d59b9c1a0d6ce37973d66cf9feaea2c427f7cc56755b8346e3ab585429a7ad33d8f0ba88360bb3e7fe310eac567d0393ebf279e61246d207e39ac66470fc88d2cfb4c71332ad827f46a5172b8c1b73dce0ce4313edcea5e109422cc154cf1ab1e335660ce223b5e6cf89ec79ed99eacc210739e5ee2a337f4071a1085e2181dd28b9b0963da4662235b17b550b503cd87e1b0ae0e8a834dbec7682a60afd2a833bd601c4955de3bd14a51c17b43695108c862f7901c9ee227d9f2bb09c43b5fc19d6e0f19a5fdf25))))
(br 155
(br 169
(pk 9 24 0x1f6a5d71a29d33c882e2e566a542c742c69a4259a6500817725de998f1465f6ff73b0476dbc845a9bc6f1afe03760b3eaed373cca5916cf2fb0fa2def17a75ffffa03fe3523aedb0d728a121a3271b288574162e32910879f75cb38ddaf7b1910aac25370bb46085b1dc69d7ab32c86e28ffcab05dd04e9906fe33fff5a0dd9f1a4dbfda267d0eecbb620e0547edab7f985c4ec91397de5d9d3fd8a49d47f8fc5c77a67bff3e945d8d699dee5054baf6a2eacaaff16c8aca1d6f0bdb4a4ba4640dab457faeaf40e3a7b5bdca4aae5d2105bed89051935db79989a2ed99497fcc11fa44120a8efa86dbffec1a4182d771671a6292c37459d7a5dffd2af462ed58bb0cadc7110dd6421e3c78348a077fb49c48615fdb2f6debdea4c7805848e7f05b2fb461b9ac073fd7a52969fe6c59285c6529692bda92071a67d250ce2ae65111a3c2212bfd88b7bda67765fad8e7faad4cf0bbfc0e4aedbaf1441b4f0a952ccaea2ce22cf8b3e16f2b)
(br 165
(pk 9 25 0x1ae31aee8d7ecf31232c755b9ed3059a60b197bde2c773dbc732088a93daf23c447de5dddd9f559d71e3ee89d0cf62d718bb459ab31d5655a4fba4a11193d3709e4514643f0d5b6c425560e39495d1346ecd1231cdd5e2743ae88933e2399ce5fb08f399fcd0ebc7da095082e1acd3cf199f21016774cbb8881d873c884ae1f2d424eaabc78c0ace2081df65631eb22c911f78fd12e95849a2a483328c9487d861f93e78aca845966b98b26a0acc1c7b0ccade87e126f66de2523a732ed18f7d8b87d8b5599cdfaf7c228a32f6b3e30252212315ce6fa148b8e6258f15f186b17058cd3763c65d75daacbb352eec77419d495cf8a78c56230fc1ffc071108ff95dca5210fd974522eeb61ac886e68ab238e7faee7579891ace5078b0886854d37640e5f9155bfcfe2372d66569e48bf6b931e25a2955d2797612eb68b069172f881a91a78fa2355e8aa8459f08c6ef98e2d45dce7f0de33eda655aa888d4fe2b9085c3eb92094e8da4719cd166927ff8d474737d8ed37232f650afc599bde662bb71)
(br 160
(pk 8 32 0x3b46039acdc4fe505419dd72ce6b41954038ff4435c67fb99de06a0e5f56b6c3756603928c7c5c66b39a0c2e8a7b6ac644f9771bb44bb9769ad06abff06e36481a3716659559df7630ec524aa0aab3253bc377101f4c0d4a1b9587d3bcd6d12cff86afd775b7ce1ed077adc775ca75e59cddeca17897b3fa77aedc6bf27c157bcc77181738b37dbff3e493fa55718bdce0abeda47fa4a5f507adf6bbcf8ace8559b9d29a49e1b9f5ff5a558156956a6e3c4a44250d58acbc559abe83f4f15cd3c786e0f837629e3fa3856fb241bbbc410bda5a61f8cbec748e1b9df9f2ac2f6398884b536df63a4f5669bb518c9de35e70b37dadb29bb1dfea71256d0bba97ab687e07399e474642576e30ac6e67fecd6ff43)
(br 170
(pk 8 19 0x2afc48667efded7481a0d229555967c4a744d265208eb947943f110ba48c1a8d62219cc7448344574f5125968c356299dbc173da378c32344687c47c4d1e30ccb79c352bcef3cb9d7e75218580ab9d375967d746d34d5aedc62cfa9a60bfb3a7da7bd8e3c957a832f59fd2321b8cc4aea133ef13118b3ed32eeaa434cf113faaca469d422e75787f1a25a30e85c902ce3353bc86df56afc69e771)
(br 196
(pk 3 3 0xfb7b442b9)
(br 171
(pk 8 38 0x142f13faed8052710a9a8b41bc586d35cd5b1cca17297d84a6e3a4dde2864f34dd4fed23f90d1dc1f9eb184bd8ed12aae4643f23b94d59ac56441eb350dc355d7b51a55373943715a2befc4535ad2302332790c6b6558682afb7bd9565e3272e7c69d46778d79c125b6868e63da2de9f48ee6ef62f2083ec79a8adef65374751d7c5881673b4572212bb04ef197bd94aaeecfb0d4cff8aaab32c9676384aefa859ef7e8afd3a5908b1559de99cc7e38c14be1159cea43158865710cdab304744d4d150ab5bc30565c43e456356d9ac246386472ce6115c50bc5c63db5c8c11155bb6a41b9569e42a587e2c8bcc57e8f8227297e3d9f3aadb5dd4b1662c63f351b6f5fe5c556da96aa1fbae0105d04fe2b5cf88a4aa3a863785e867573bff4b3a2c3eedb8c92ea5)
(pk 8 28 0x1cbed1fee7ccfb9de2443e395fe84582eed26ca30733ec3146bd1cbed7eb0bbd6dc1dc1523ba4d94ddd1cdf41a6a63dde0efb57e9813da7f03a791d78c08e8743cf07fe4914d599fbf4ef7bc356a2ad37302779fd0607f508c520eff097ab4622c77167713a85677bfa1a3fa5e46e9728d3598567ac673e1b82b7f6aca6fa8ff2b2b85dea8ea442acc3767da232c31d0f868495deb361a6acd4528a7f753451dc30ffe56e2091d6f3fc2bbbdd23bf3e609ff5644e275776adb7b528862b0d7fbc8c33038f0de9e11cfb8a9e422372a8aa17be4ac2bba093da762c27efd21954e2f69e4c1ff0adac3e11f130c64d28a122b76d8479833b63478aa8fe3e4ef81723baac714a07ff12ad31815dc865f9f4dcf59e4370760efa3eb4957ea6f5db9eb47381c7ec4b2bf)))))))
(br 125
(br 126
(pk 8 27 0xfb3987ae8464a4247087d4f5b477dce0fc1fefaba2c21c719fdf159b5fff2445c1e3da62888594ba44df55d683f7d97a6bc2ec794b8b689140f2d48e596f50d5cf7dd113ed949faf9be2ad2b0b4516514ce92e6eb976be4592e3847df6b2bec2212883388caa41e75210becd788c614595f7d2ad35257eecd9f77e07eae10ffa6705b4df626ed7dd042d7cd8d6fff6842ca7b744578b11042e55d9b522ca2ebf2e0af372e214ce10d7c571f9575a7369b1e920f253288b795f26d2e5fbfe4210a961def4192e82d337f1e65078820f56b4d1584426529ba25ffd29cd7e3e1061e8b2ce4be5250889cd843ead68bd52437ab5b9c8fb29df7399442b3d5aa68e536571fd0b2f)
(br 114
(pk 8 24 0x62e36bc42cf9a5ea92af99ff37395eff278f793c7ea4aea58e7e3566a582ac2ba0b27e38c4e44a93c62022367c4de33782fe67fa4ace9682c7cff1193e0bc9df37cbc6383f28d9fe7310ec2c2e6f1a99f2499bd637ef9beab4f309788d284d6112ab8bdbe1baee17325f8ed7d564f1d7b5ef28964706ea5c46bf1f284ff8b0b6d79867257179be1f4af3016321fc37bdc64a7ac0b616893cb2661c97b10e85daccb8f)
(br 196
(pk 6 18 0xc76f2134b1e511bc6f577d8b5c7afc95512bf85ca63f387b44974f699503a241311a882aa23e149e5402e7702575c8c5bce71fa90eb72af331dcc7c4a7f2f)
(br 120
(pk 4 12 0x57c952ead7a82a3534b1e49e7257ec9e2f)
(pk 9 33 0x7f8d5f66bc4d909ad1675b238b5322e2596ab410a56149625be38d7cb96e0f2b841216bc875f17ab72d44262732f1eabd0796a745ba2e6c4217b90f972f56f1a36f0bb292457082ab3bd487c1e50dbd7c934b24b9bda43248deafe6651c8c4737e4f104bf7eb35bff459a6e0ce1f7f9488cb36e4f35178ae2ba198ea4305af57d07143e9410ede283cd252454cf5f12d2fec16b5fb71a8bcfe989cc43bf1cce4fe471cd5c3e1fe13ed5fad13e1dbf259701438616d79282d16de6af87a295fc22f20ce93e4bad5d912c45aff0dbc97651957a9b03c7f1f2a378829dc156df1c2e1f9249ff13ba18defedf12a78fb10e2b7c9e0b411d9492b0e1f1d9b1298abfef24abcb7bf2fcbf6f0b9de5928942bbb449e5ff4bd4466b349a87b5c14a49952c945a235317bc825e218ed7e211bd5def2bc1e2f8b0c5be5c5fcd8bfb76f7a95fe6348d5ce7bffce04bc6b9387c57ca9bf08debb8bd84475a7fea37aa2d274a91c3c5b1d418833fc2c3dbf8ce49ffd1c159cbf4f0c5afb761157de4af30af0b30ccbcda31d613513ca2c20bbb2ff4450d68ec0f2be28bc8aae09696999b3da1f12caed8a9f30dbcdf65c7dd)))))
(br 119
(br 114
(pk 8 27 0x3762ff0c505a8dc64b371023b03b169bc665d07d1f7c727b43c1a0d4ad7c91bc959fbf3a1d1927cdf4b16117771de1b35d27ad97c36ac37d7dada311675940f0dcf5b2fb46653586a844122ceaacc5fe1f97248169bbb22cc2f91dea4f2499248f9457e743bef32a5d564a6b68db41b6704de9393ebf7bd5533a963249c71d1b53df61935069785fa2199711e99c6e72c8748c6999d157c2da84c45defdeae373c92cf1216eac17d189dc2fcc1d67dce1707a9a7c8dec78d974a6be4b786ed9db2bcb51b527ba36e39a3c5a639d91b3e5bf863e51c7cdf3230c1c9dc7e9042567b46ede121)
(br 159
(pk 8 29 0x17e92097d81efb3a0ba0976bec20b026ea7c2773a648a5679142e7970b65757c1974842b0ae97a61915baeff7645b5bbec942ec25b9d0931f4c17213ccd9fe4ad305eeeb48a45c1919255a2302eef6caf194bff97a938afc73eb23a758653eb3c1085c59d4bb5a5d6d0845c0b12cf95a0b390855a231df6c956f1bf4c0bcb93ee75ba49b6ee5d573ce1817c2ca2bf3d692326f1c8641e122d8e54b8b3aaee574ba2b13ec757e512842cca25903c0ceaa0b76cd332fb1066eadb4242ec64e91d15841ed376d3adb5fae48ff51492fac95cd2bc64351709621aadc8c077574b38cecc541bf4eb6984a6e632e2fdce335bba55f62234bbc894475a340604e87dfb0bb63b1b4b31b564a5a7d5f2ee6eff65)
(br 96
(br 222
(pk 7 30 0x12a6b0ec17fb7dca8d49f2e4de12ba672840eff6f88c839268f1c742c73a0b854b763141a491768fc415c563b460b58712c7ec587415f32ad363e4b9145cb612da332308ecdfa59be645cb381d338e8bc56c7452106b7b94831243f0c6435ef4d9563e2d8749f5724ca9a2937f2d2558efb17e9883039d37c85a60bf989)
(pk 9 26 0x3684a552e509841de62ba962dc92be427391d861adf4b8bcc80f4f171b44273b51c9087fc6a4f086dc121610ef9ffef1b66caf96c57a8826fc0e4abfe5c7ad2e2e2849721230e886b4926d0bab45b24e42e569dd87442e70b8b6ff56a6cbc234daed5699e92124dfbfcda449e75681c464f054d93d6e505df63a3b3dfe641a4e4b25f4668eb455285eb0395aaf2549ef3922f4f5a5d27c7693cfd4afa4ff856348ba4e1ac671ebf5728d48fbe0d0bb592ac6285dcead8a335d84b1ce71ba6cf5842c405b9e49d24a524a78d4ff5088bfe9b839442b231e295872f2ad84a111a4e98666b2770b68a472e30d683394527cc0ceab28b44ef166bb2a93e07253149bff68c76d458b64f059bc55f3cb9ef320f7d96e243b627bffd241b908d445b0fbf7c97232bef7a488d2e94f7884bcbf616fa2dd74dbfc9f2ac84c3b10c6ae48fb69614d8b6ebf28c57de96876749b7de992a974ce62de69979e2ff7da54ee25d4277ba4a2d1610a8efd3727c373fdcf5f2512db83648d69274ff6224e742eda368eca864bc07cae98c7712af3de316d490957fcc4cf146659458b6bf1d3fdac69970edd929bc5ef311d6981))
(br 204
(pk 9 43 0xc70eaf52e4b1dab96a508fd7645eb29143cd62c927462d1f5660b1c8ac559acf947a6d9a99fb25939c6e55aee4e72fab6bbb49b77927da68f4956a2497fd0381badfb3be764b02413fea4fd729af107b7c0e793f4557386ef567df60a9c96e45c73fea677da846a3b70dc0ebb0d4e86c2ca6c1b20a75bd533aedb44ddb4e8fd28b1d6a1b4ab575a2322b0bbb5ed749deafa55d72c947c928536ad559ff7ccbb02b56fd77e55937728aa2ae3d59cfe6dafd65f942550a8a199c1adfbfe81cbf23971826d2f1a798778e0dfb7f8bcfb1d7985b7fb6179962c0f25d2a765f21f05877349bf988cffa50aac6d7f234ebc5bec644bc33ae31c68db5a06f7cc79576c0dcd8aaca57e2e28bdf656638cadd36ff31c104db24f8e5a95e491adbd5fac69598566eff20e6c7ca5536ff19b3c4b8a19617d87f7c1a0e638dc29ada0ce9317cc6d1b46abef34b8bd9516c3e043a1169bd94b916ac6dfb178d3b22b65458c8962e1d451261492d86d8a423f961da34b9d5768d9943ad661e05db0ef5d16950352e6da2a560c5b1b66c424db1dea9264c7fb119f69b5dca14cea58b6954588587cc5e12bfd3)
(pk 7 29 0x7d714c4a2319511bcd2e6f1d94abc497def4d88c9f209ac69d1f5f6c396506cb5862d88d7e5098928d278bc165f838770c9f7fabeed8345a869891ce8777c83f3920d5fb78762c30af46b28b61277d5f8a5652e5fda255ed9255f9b7c76e93bca24a9724fa87987ec17ad48457afdd73af2707adb4b992ad363aa6a2b0d2d108925c1be7a617)))))
(br 113
(br 215
(pk 9 26 0x15f3fbb6d790c4fabe0ceffd5b6e2824b729d4d65b64ab58375f618e2fe291db494235fbc710f1fd76ac0e92f44b3948a327d560f3824f431076db0c658e7f6bc4aa38e8d6d12f9e676fc431d29e303cbfb7639c117abe5b0d7942e2bf392e65c30ee2821a37cd724f5e84976e23b61c642ed27fd7b4195722279c43c4336fa8d34b1ef435092e4bf7497fff11b47516e5cac2b1b6ac16bb11a5de64fa2e982961f5f6d291c97aed8e9af16f5f4f8b6f6bfd28f963ba5c66bddb1582c396b20cbad7a635b29a65205dd3f91eec5d3a3f38c3294ca521f9adfc874ec71badf981ed32390cfff13151b65ebb6522b52cd3650587f5997493b2c51145cbd24e16f107e72c32919638af461d2eefe476392a4ef7aea960b2af4c07f9bfdacca3b2923848a4361aeef69a54b2ce35798db02708b64738257e9693b1dea59d5a5b87e944a577476daf1b64d0487fc6d321)
(pk 9 28 0x35e22908fe1e3fe9ceb1592a7f1fa0c354b069e13515a8f135a33acc34b22275867f78c2fe2dbdeed869862af42521ba76d74fe9f0ac579d52b7cfe8613ed78d7dfb45cc45228778675867570443d746d25d32fdcdbe4cf71f997e6d0da5c37b4ab70fc24c3152ae315a8f5c8edfc224d0336bd28e4b2bb942f6974ac6bf8c9769176be9b2f669b725c678df4a8622f156d2103d14fee2a29c3ef38c36867b715a5d5c81176daf6ba49f0d4b8db39a964ebcb7bb4b908974c21e32e92868db350ff846d356bc36bffbcbba3871b43fe86eb92b94a0c36c5c3425b4b25ff99a3623fbe4bf4be2196edc6d3910dcc44d11cf19854435e4256158b72e822fc820dbdeba63a2ad2cedf2f6e921822bf5d2bb6b4942c393e59257ff89e2566b6edd76acd0c1b03642c7748378da4c11a4d4212f06727c692b239ed4a6f9fffc3b7e5f92d6b4c0cdf8db699726710b5e25f8d7e7fa2f7892bcd887f2d98f15877bc97c7a13c585c6741b27f448a35ee3210adc6d2710870ebb56835bf32fdbfea22bcce77e4fe88f93ac74123))
(br 179
(br 95
(br 89
(pk 8 28 0x186832ddac2d8e7d52c687cc5c6e702f08164b2ddaf15c1f1a946bdfc5bb9c2cea4ee7acc54b619fdd912db4794716c5bb9c95742e285cc33123b3ee717b1c168a63aeb9a961761211f59eb9a1293b3e2f04c1b9c2e8ae084a6b0b612f45b6191c0b12cfebf76c8f2a4d15987ce2c7255bc2c6b21610f0ae2137b0ae940bd4f2470b991cd2a395db900e8e0ded8957b12f19883c07595f9be0cefae733ed7817df76cfe596f37dac4b097e6306960d6d22f1)
(br 65
(pk 6 16 0x22da8abf1ce9ae47107292bef23c88ef9c7e63470f380e5e37c1cd616058886b9c9e2f4a190685835ad163c94cab8cda5db93fdb8bdf1)
(br 53
(pk 7 21 0x577f03eae76d2884502a685972e08bb6edf0fe2862164a571217418aedea282cc92af2161f8a04255987cd62693b8848e55419e42e32a4454ba6394a4498fa61703884978c4aabe25f1b952d058bcd7bcc666d6f9111c427f54d1fde57e234eb453cdcc8bb3c222e0d7e38dd72173fb4515e6c462165b82c7c4ac54a5d076f37cba4b72ae4945b450fa0c1e17f1)
(pk 9 28 0x2281e3e0b097ed369c4415ba90892ef4cd7312b5e52c2e96a9a830d5cadcd27335e32bb36b7c1fcd38a2a7715ca4dadf196f2dde4427195f1bb9f4c9557cde94a28260c86331ebafa5255d7204239c9eb19aeeb395fb718df83c0fffeb88d3afb58aea6add141a1635d1e21293cef85da08ef4b3389483383cd7840741abe21dbb79ffae509296d3da2cd6e59389b402d796afc80ba9951a36efcb4c34d19da6160d8c12261e77b7cc4341883d367dddad13c9493e736a3278964338f187395b91c6dec471b7b5e27989c80b1ada2b948855e07b4cdefe27ef8fd64dc7cf234a45785a3af0bafc5a87848c87157197f1f9210b77236b5f6eaa2288869a6076b190bd48df2a35ad45796c034673fdd3f8d6b2bdeacf93dce017f91c3f191788ceae8b4549cc52a390cdc8bd4a126fad41eba17f1))))
(pk 9 25 0xefe9535e6d0e2df5d7f4a8bedc7fe322f8a8f37cb622bfb4652f167c2fe663917c574e66229950e41cde7ae135b8151e35d9149b4fe547afce62a86c56f87eba6f7f9581a163e1c82fb6313c44bfddbb90f798685c5e73039ac16edae8723e52316bc1f6d13cac2def98267dbc888a2b550acbd726feb9163f86aea8f21bb66315c61f11af9fe7fc51fc5795aabccdf2eb68937d86de7ff3aec4f625d2dc7e5e16672113490cb39770a975f03cdef30ad48e45e4fe3013177c1c847388657b77f108fede5be1b3e1f3cc2ca47fef958565ef207d5c44b27130aa84b1108834ae73117f5d0f891f3d70b82fcc8a78f382c0eff27b122e38b7576d07cc78a560f9784fb712d132a2d8f3142e224ad5914ac627eb9585d907c45281b718ac940d913e8c6ac3c63e21583cb3bb28a123260b69c879951588a2fb678928afe60591b9094172fdf19614ce1211f7ce63f334fea9a704883eacd540fd82d621f3b1c304ad4b1915f746b5a83f12da096f39d770c4ac36261e30e087e33566958444b25506edabb9cfc6cf83f5295b5e158bde42b1107db4e4227f1e55e63e64276d3))
(pk 9 29 0xde06b8d9f08a0b44d5cf2e6938d3c6ff30c093735c2798cf12ecfb1daf2125ffc25fa98b41c27dfe0762c13442cd3ebf12cfaf7b06dfe07b75689f5ba2b09e4fe5baa833ef89f4b86b164f6f81c4f81edc0719ead38ffe9fef51bed2ffb756aecd7a19cebf6120f89fe22074a250390c44c4825e37d952e32df8b69b46d8e45ae4880b3aff3c50cdb3cf0e1df798e3e5f81d89e632b481d5a7163bfcc47ee103444e877099179ef6121afd281f224a71cb878860598adefdaf0e6c78a564dd169563b4586ff1798afcfe6bc07973eaade412218d3fae574445b17a080e0bdfcd5dce6acc1e60b959f3fcd20f2b2eb78d58e62e733e2b5bb5e4bac8f934f1974de974f0acfb84b6c452833beed82c9ee3613e9546a2b2c98887fe0f2f0aa35b12bd6792cb8c6bea33e0f5a38e6c16ba6ff3213b23)))))))
(br 153
(br 170
(pk 8 21 0xd2d29b1950fde791084216b3c1a695781b37950b31094834164a52514bf4e14f943bed7fa21eee3deb39929dcf77876fe539b49e213490c692bc5b1194b0b8c876e512ebfbde7fabb8cfd864af73ce5d16c232c93cc78ef9d7725f68846ca74237dbf974cbcf3d5de53b49ebbe2e9d058c9dea271bc482e7bda955dcdea7368778f923106f9a1710dc910f565231ce698a3212bbe3d5672f3df65de5a0b195bdc60d4a28e1b4653bbc43a60dc657ad774975)
(pk 9 31 0x14909b584684371efb5f9040e36b6eb6eeddc79440e181f53fabf539ebd7042d79769f9e1679f0ef53afedc3ec3ff4a3172afeac4639ed7ba9ff7708fda73e70fa07b6c152216f4e6ba51173cfa235c83ad7df97f5611e36896467763fe07289a83be71f79efb119cf4136cb8d79765c42f57f90e1b82345e70546a95e7aee73dfd0b97a756c974344a5111aacb2f6ab367dfe1b905af3fabf5dcfa0792128d2286db9fc37418c895671090e77ae5fe0c62a5f53ecd44bd73add9cf084da0dc796739b3e43a56881ca25b885caff1810f8caeebf6488c6bfd47f037fe1a6d28cb842566607ebe124aebf1466d20aca48ee439e41635366d76886e596bc35c6512aafd56694dd773bcca0711a18249b88bde1374a5f6d14dafc228b2e235db9e35d94ef7fa0d3c27cccef255dc62921f253fd0ebb7f4ea21dfc0bbf82cd443cf835226d3e9d576929e0879ecab74531e1f7d8ff212939f143e21c9ba22b1f25cf8b0fa42ef31eae10b78b7af94594ac4563cac1617613f905db1d9e43e6f1f5952e455bfdb0d762bd58c94cff3a13061592e65331bbed3))
(br 159
(br 160
(pk 8 38 0x51176625520a6e18f2a34c15fa6db443f66131559ad3ac1561668d2bb4e81ed6608365db145885b5c6e52bca2d9e3f9c3b7a90d966b27eb3044e8dcab63d0e3ed2a6e289aff80eddb6ae5ca0df385dfe6090ecfb8da27790eee59299f42899e7894a26849f45884237e7d2ff9f2e1b7ed59b358e684370d5eac7c7e99cf39efc238f18b4c2f2a650ea94d90cab6d418c5fd9f35b8d14b2976c9d4e973988eceaff0bb9e6cd68da7d920d2542cda65906dead9ab363e3d2437bb3fb8c5ddf86e779645b39925f61be9b675a0a90e033db6ed5bce609f4eaff73da44353bae553bda27d2cafd576e25719d56ee263c6d926b9eb72b0d9f5dd338d492d6568dcad753eb9e55ecc7f4d9579c4e794cfe570d4565bae5556b1c82bb8e326dc03edd2f18db36972b)
(br 114
(pk 7 25 0x2d0ebf525bc3a528b612ebc730b051337f93ce3b1d6cd2e4f975e0b73fece042a94e7bfa0ebfb9f2a618dc29bf8fc0439bcf2bd2773a96f783df66ac2ca109842c153fb8f2eebd1ce746b125c96be2b07675b5a643)
(br 120
(pk 5 16 0xfb63c959a6d364153a835ac4663caeb4a60b06d5635)
(br 126
(pk 7 28 0xdc0f1bcabc7884e67f2bc2961f8fa7087ed84578b294a05a8915a40ef9cb39a5870f3794b6914f3376e41128ab35d2b8f9cb2f686e1a414cf2a9f4d3246927cfb73dd58f6b2b4ab3e9bc86ee39f66e39703caecbe1bb0d36733288586b5f67f4a5a2593ea4ff9aa35b60a9d556d90da2116cfa1e6f7f9e4a4c2e68a7a8d71a6d2e6a108d7eab7230843671)
(br 102
(pk 7 26 0x6d495395645a71b6ecbb6bb8cb7a596f84c7c92af3836335f586b6d128a75e320dc57a90e03bf3949e4ca7f1fc3b17ecbd3ecb6bf621169d7ff6820d7fbb7493c804cae920abe863ed8ddce72312b4ed26b)
(pk 9 35 0x539f6db6e4352ca47048528bfe7cda2cfbe920b08e7a57aa4e474ab0ba7fc4aeb9fd85fe43a4ef5bb1377f73c8625215f954d72c9f4c26d21a0caee7904fa5968d58426df539ea44ade21f18285fc752a89985c90964a2410eb6b0bfdebce6cba4bd684b70676e9dd36517a9b38f11ba70884f9297ab2dd7378ecc30b4a94d161d3cec4fe7c9489a957aa6f9e5fa0a9672b2985cf752c866a23f9752fa18317ffb6d03ce78586e59289b5ea9bc79a8e7abbec8241b68da86529382cca2111c5055f399b51bd58f4af6a55598c47fe775ca50e3060c327f5a1008c6fd39db25bc532dd42e0b3e96eda1bc902a6ba5a6d295fa9512b9f372aa499a7fb6c4afe8497f4a611d21949e4cb373eafc9ba490dfebb71fb4e7ca964a273d54d718485b42be6e3ccc475a0d761b7bae226cfb8a45834a253ae7904aa23af80b73a6dcad151fcf7bcae257f0b84a286d9f0a3cfbb94e418c55656f3d28c66c331058baf2b742939d39181fc6bb8fead6f67e5c6ceb4e37a99b486d6121ca536c79c41bba976b))))))
(br 165
(br 160
(pk 8 29 0xd544fe26975e07209b476d1bbb468332e3d9a0d53c86e335df90e9b0d5f4177d64a0585dca128a32cd0fd067d76d86aa6c756b3e63afeec6234285444a5dc8d397e43e98b2428b1778f31f56da73dfefa087edfcd1718ea18bbd3314f069ceb79c5132a9cfa4a4336b3eb9419ada115a53a72939ed60ddd9e4451b2bcae8b5c9942654c1055fed98ec078d30f06b29b60ce5eafc82577290e4f0585c437653ffa2f1e3af77e27d1af8da4c7b64439495d1494a253113eb45c6072b10dc4a775)
(br 170
(pk 9 32 0xbf0e7ba1173a70eb6876b9e823b0683e44a5ac2cdd0b346fc7dddb93c9f65d25a7696232997f33844ed304e2add30ed57952b46a0eccf3fbcee31ef51e5a72553c41e78dae79b9cf167d8cf067069dad25d2b888c82c19c9e3b516154d84b7c5928b106ce70793eac5943865e72316473ddd3d7c5dd899a355a508d5c6d939d5a17210d646fc28a55a44424a64f06dcaab57c64d90cb5b760d2caeca64f6d21c4672df8874c454aa5a43d9e171a82a8b0927ae8fb1a1773d4b55b0cae2db8d3623279057fef6f9748989cef20bd114d7e32eb8f1cf2a712d596124f1139a28cae44211175d29bf8bb6d0675b66cb45ed3594c441a46df389425d81f5a235cb94a68614ce62223c3eb9452841fcf7e314ff10a3c64ce72dfb44e26b67cfeb7da33a8ec428b2085eee11b118945a136abe9b6f)
(br 172
(pk 9 30 0x7103ff98f65659bd7603bbae6ad1bd6cbd5ad9fd7282edbc47cf7d95e66077f876d22683b417f9a4fedd211da32173ffae123a5752d078f2e9be9a1499a985a29d46699bf8661d350d6ec353b5064a343302ffcea8a7f10b519bcba1a77367f9fd59a9c34a2251d5bd566a150cabb1b5a1d2eced119a16a33abfcd3e21131ed39f017ff209a94d339bc25363a6d5b60d5f55a768a763eeee968bfdcf55a6c9589d576232eed29e31e0d4760e35a415453f99ff173df67538aec9ed610ca24f9428b166e9186a26a1a83ff8feecc6840e9e7fa980ee52a88c97c8257293786a1d36dabda27db51679f3fc0eca25f7d08dc421ffba8c799954ca077d65390ce3eb6329da7f9d4e35a72867576d9cf1daab118a33eb21d9f10adb279f5ac7fe3ca707a0becc79a8fed68453c3519b2ca10d2ba281da2fa22ff9f4ed1041ee3772b)
(br 152
(pk 0 0 0x0)
(br 178
(pk 9 30 0xd1085c6519a6c96968b20bd6c97cd36d31f5f1d856159fd045b1d048a28a53771c64959f0b8948bf74b2ec58fb2b50b8cbb8f36652423644a429e35dc7fc055160ca25083fbce51ba9693e8b5340259619cd4e5eecc6cffd3d9f145d4de1ad3bf39c1c453f91abfd31d88f399488a365516434d885b373c71337fdd9741da321cfe9d49ecd71b9da4c79f64aa18d3781c5629706c751ef785c3e410bf07e3d06d2bb69adb0085f8a5fa798f9b291fa3bba35cd2e37f09f86425e9cce90871ea7039f589a5a804e6a6b0d2a695d9fdc7fe108665716196868a20dd3fc854b2b5f97e214ae3cbd10dd4e6bb0cf8cc7b8c64a59f691a57fa6638adbf9f563ecaf15a6e7b8ca59777e43b3e7c8dbc7a2c8a767532caefe41ff8c7ff65b4cea43b3e7cb8cde518ff0957608669e457f95856f27f833172b52698cce8664222f383bec98fd338b9c6bfc562122b78e60f8d389e442660cfc77a1d15a9653b44f0383595fe7539e3f9da36fdacf51e5d1a2101d3d8f2899b1)
(pk 8 31 0x1c21438ff41ac771e68169e320a9f5f388a6f655326e01f6810a1cdeb5b3fb9b7221d7a21eb33a86f2e4ed7da1d2a10a57f2e93f940081d6b6c30ba29fc9f77fc4dd0ed14d92ae721d94bbca73ffa2972de5e9753c1afacbad13f94443a7ae45c199daa583c821990837d6cbbca50b99a834de0f713341da3423cee7f7188516e783ca26ab92786a0a9ca9e5e9fdd98016fc3238c8b6fb1d73db335289a2d540965c6c70b81f2a1a80fd1b78eb8dc772ac5d3c2df8874688216834cabd06ba3b90d66eafddca3c170b73ff89e3f14e45b792f3c95ff16c33c413b078ca4245964ae520e73fec3adaf10843f8f344ed2880e4fa79991))))))
(br 177
(br 155
(br 111
(pk 7 19 0x66ffbabb1992be694f373284076913f7c07199a433ad279ec24368fb78d665790cee4b97f8fd1ecbd9bd84da8b20a91e6d713ce4e7925d2f0f7be27a4ff84d57d85beff79b11758b79117528482dfe57cda4a0e6513577284df14522d87c67c61de6561837f87b57bec44760b0fcde6b2b)
(pk 9 29 0x39a7915dab5ceba2f57da6f319b7c1a3fb28cba67b0d66e7db048ad3a5bfc6ce288d95bee6ff4936abec71785cfeebb4c8e33379583e95c61ecad3a88b8dadbe6f995d72b091affc399b9be5e620daf87bf3369bc9548f7b20bda2cd370d527fc381552bb372a9826b90c4db7b596f5ed1ac2447edd72e8affceb9372b0d09748b8dee2c090d6f6767d1e63f7e76cbf1a4d0ee28d195bae3d8d41a7e85dfed813ad8cc3e226f71a2d8729652241418c5bc478ec3f76d7495fe378945bae608ac2ee31edd916df7860bf2c7b39fedff08c3a617459a616ff293093711fb4d82d7f75be6f999870e7f88b4d826f309ed9664088fb4cd2ff7315b8dde1981cde8b2ea9b91ac393b6c4ea6bbd4e7ad1341c59f3195bcf39b0894dc8477c6f6f9ead66603ff872f34a7381619f33503a493d75fe6919df89fc674391986abedf79))
(br 192
(pk 5 17 0x1ea66ff4c50b5f4d7e6b87dd476575c8eb760d9f6d69217b6bfc3ddb9ffbe6241)
(br 161
(pk 8 27 0xf5f95ba56db2df60b294f20e281f5a4f85b35e1248d2fd29c8acd3da10f52bd99d4464f9a8d6117d9a17484ddc9f17b07118d2ea1ba19ea17b4f5c366c76196c888ceaade301b90ef527a1a4b1cd2564be07719a161b70d122b5c0eaccead993d0c9baee4497ce46b4fab4ef01da2237a86dfa4f39a207b66651d87e6f4f298b06973492539039b265bb6f81a525f87fd82d8d6910e19c5599e3fb5c1abf21c49f71465508d3d73ee6c4f8bf30f37f3679d16d9b1cd6f5178ffbeeb97e5679d6856a1194681c9f49ba1d4d7610dad3ae6f092ff9ca636a6b9e514dfd2acdc69e29d1f302c7376091ae37d4655683c0f5d3a9b224dfb32b473163bf1c65279785f24c7568a7edd737b597e29739b072869fd3)
(pk 9 28 0x736139cf1c21f3c595c5572bf1ada716112569e2d10dccc2599d02cd276c87a6b929459b6378de445f0864504e70eb5f0e1fc8a85d3e61d97b7c560e53c13e211c7378c72bb71a629d47fd3068e7a60e3fdd8d66cfa9eab769b68e3d3af96e9b8ac33d77e73c5cec45e73dcb7dff2473a50e8d324e74ad3378ff76e9f37f8d3e7ad7a86ac423be5bf643a076d15dd30cf3e338c4f396c89468db45032dd4be6be727942ffb71e6d717abfa65bafdb41b771b2bb749a49eff08cdabb9e77e251ad72eeeab7177bb65868755dea2f39bfdbe3cdfd2985673a9ad0c9f3500d6d0e1768ae7cc8c6b3a99e7516607e11793e4cf3961cdbe26992b8de275310e6ddfeba5757dbe19c1ea4f6be1d6e4aff0f76ce65757dbe565ba09e3e60b179673057252d9bd434884f6b88d299514d678dd9d4208d29d104589ac2f4fba27dea39b77f8a21aa1886464f8bd76f57f9d49ebf6905cba25b70d7f03d493ebf1182dfe5606ceb5f3cc16691cb1c562193c24b24f9497bd4c7bb35e9cdfecba0b3ce7f0b9e7cc76695b9489a0727dd2462f316f83504563f9cbfcef9b))))
(br 155
(br 114
(pk 8 34 0x1d4ee906cc3d157c372bdef5590cd97bd161f05bcce84f163e8d8b4cf36901cd54ea5b3e2b18b7aac574307ccf941f170bbe20e940732497d395a2accde1bba54ecb3fa59d5f35d9f34aac8697c4aef334fe9de4a63be02d563ec71d68bb6fb190939309fcaf3e4a61f8cd9f6f85ceff522c7548f13bee8d33e0f8ed380e3bdb3054b1f4acbd8ffe2318b7d80e66b135dd945e3d942579de23f19b0ee43f8f9f52a53a95c9bcf5295c83839e7c7159be16fb6b)
(br 124
(pk 4 10 0x3cc151fb1ba2685de2126f67d77)
(br 96
(pk 9 35 0x6857d5766b1adaa325f4b4c34b45948e95a864b4ca4afb7f5d72b8bf9dbe1464dd8ad6cfe98eed082adfde7da9bcd91b9b5f30bf83b81ac4a5e6df3fd350932702a1f496b5d877d6b5e66fd31f7b537a2a78c398ffb78aac833731ed66044914d38a32193d2d03ab536f16cde66ff5f5b0bd8f7881c6aef36a7d039278aa7788d4866f5db7da7cab6c1a3a6f5dbd5e66b6a3452b8343aa525568b69977e6f7904535729d850cfb2f07cc08c7c47f71c6577f3ca85e1d3eb17b28582f3356bc4164f452b29c861986efb7490c9e571a89fe2d113df6332b9aed1c7cdcab21a5f0bf94a6dd9f4ad6a3f54d857be15b9dac1a79c5779be16d231e5482fb1bceb94ef6582cd61d2f1910843be7fbb8c46274d693c86ab53aee6e31bb9def331f4d23a6c82011a6be15b58b9bead1789)
(pk 8 26 0xf1653c5a48e1776def20aeefb76464a4d2950bf33bb2524152c02f78d33612623b639847df714ad1e6ef53bb62f63988d097d81f06c527b28d58e47e718119c78e8762f21194ad078b0ec0e6f689aeab29a492db605eee3bda410b2979a2c464a516437d9989e6f99f28538e8d2294da27781f1e1279859bc5661331bc84ad2f65d32ec9b6981c6a7ae3c68c0adb22ddce7926103b4eb4038d7f6f925a6f30b379ea52d9b1c86fb2b99884df2b6b))))
(br 119
(pk 9 37 0xedd722a48156912ad2bb2d43d4e9deab2d4769d25a27660e6e1d19e0db49072a34d1ebf0d2d79b258a5d851c5350eaee64bb73a4b3e4ad91a5d62126f019e59afda234370b1670cf0dbfb02a745c53925154eecb4afc68fad884a9f992d798bc1b3132db63d55e2c39cc577e6370c8a9e457990892f5359bc84cc2cf27dbe9e3b34a7595e42af9aed124ac9443469f50d6fc4f5fbd55659e1a35efced1b166e97f16d1f99e6ef29c95b3dacc207a8b29106694df925928bd49b128f95e8b4adb917ae2f2bafcd6654186959ef3287604794eceab432b495e9263146905ab5ac8a1d65daade6e9493649dd5a1d75d6a3a1620d91c3c0f1d73b423cc8df8d022f7f28a2bb0f6888f3a4fc30c468d3478ea5a23e5456d5baef52b03d280e113b210c849a576834da2c59c8d61cd5adc5eb6c0f217d9bdd4f307472ed8cc6b2dd71b3655e94caf4d837ec7f264ef17b1da4fb07ca848d7bf03c84bf569b2bb4a84b34694f68c9f2bdb36381c9524562797924ccf36bba364d981efb8a8b4d88464f37784b1d7e07692bc7d62b73dd3aa48cfd43cc3c6b1c9f038bc1f4f1991d3)
(pk 9 28 0x3596d9ce0b6b4181dca950d1784a18161590817158e2dfcc56ae2f093ccc94b481f5737a2b2cba3f059484a558b5069e27805b4b9cb3f36f8e54f3378910de1619ba2f3126e9e5213870c47ef335a0d2af13786fad82b1778b2c216f1929094a9e66f6383659c6695358ac0e3fef8bde24422f13794b2c68360c1b16ee3c7ccc4df7218e564f7f457502ecb2782cac4424c5b5304740e34b5834d6d908f8837b93cc9ed081e1b87390696b0f84e1058364f1ca548e5d2f51e3783e9c91b715a74ca572cb23a0c9424642e3b00904ae3a1fadcfe4a8d57656fab7cc495f31fc84dedb96e02258aed9a6a49b9d95c2b4108425ea694579e10945f3110a4ec232250b7a93ce8d3569495cfe8bce4130c84d78f742b0af0d16ee076dd76acd8ebbf3872a7319512bfb4c563456639e76f9d4b20d98add7ec24f1592ba7c47f699e2b78a15b58d6a46b2106ddc6572bd2dd84692b4bf4de24a4f31689984ad3f30ebcfd43ffab118ac895ea69bf13fc44f2f198adbe47ec55afe28d6d21f291db2dd7108cc5679ab4d62b7aa540e6f191792f87f4d165a94cef9b)))))))))
(br 155
(br 165
(br 119
(br 121
(pk 7 22 0x4a9861b4198f564a94cc68315f57ed0b527d27bd962f316395e3319d11be9a7b474af16692950a14dae9cd2d17391dc08ccb526f76fa29efab63ab424f68538d8aecf7a7116fc9bf3a98d19f3def1718487ce35a916b4682c69bf198253c990e3d2b77c0bff7294df46f2fc682a9c3b8b2b)
(br 171
(pk 8 29 0x6893386c6f1d0be3370c5d965775d1419d1e1f22f145f7845670593babed18bee86336564575175f4c423e212af164b3e515e2c225698b4516e8c91cdef775c258d2a0fb974cf11a7885f5abb79965be951dec57063e9341d90fd9ef0546d21a42a2b59cc5ceb22686bca042b333eec6656a395664e94f067c97b8fba21675f2ed37037de2f75c648b772bf44243e92e9f115f591978fd9339c4c3e50b461a0683cdcb3abe831e9a4bbcfb7c2efc66f5a1df980f8b4072ccd74be22b0e76d34ce8d84bae571d3462df6ca174fd1f765369523a0d5a9b8c83dbac756a55061247194dda2ffad81135e28b7dd3956067e7c7a2173be9cf763307fdc1f07087ec83f3496b)
(br 111
(pk 8 27 0x1a44f2f64c7c73f7a36fa0d55acbd78f91d9cc2a2386cb43a7e8738a2f89eab6fa9834d47ce598e1adff71955da598355f137da1149af6fba0f945dcd2985f316fbdc744d04f7c6998481df71f0d6f1ff7425ad95dd6bdd5f3a9eacf6f92d7b93098d323120c9995ef37958376e6bfc4cff40e95093793c7434c12ac5b7fef947bde8e6fc5bda13b3c59912fd14bb07f6112c8d27d738d4c12eeb2077f8c13f49e31c8f29319f5ef7c6f16cacdf3d0edca4f2f1645dac42bf56e506ad959279560e6f2d49937620f86c91677e8f0b)
(pk 9 29 0x2b05f7cfd1e9b29387a15369a4b459615e20fc1b1c8e74b781c252a6f8d36a16c2a5435a2124d4582516631d8b6ca3ddbe664bed345a1dd679f5b444d0d1d997389e1c1e89b98c16b79d4782d16e89ae335883e535a79f5b7ce317eb4d5989c7fe2bdbe4719b466f2cfa25df11c6bd9bdac3b5f15eb3c164834c55ef4dbfcb50678315ee338d7b788f84465a2d72961f63260848e439aeafab5a2c70d02c59b4aa8f494195817ce69689a11af8aceb7e633e9a414c49e15bfe5ec9e1ef2be95b5f3fefc93ee05109bdedda16c0a9dca8cd161a4b9dd068e6451b2a5dc84b3d8c210d453d096d86887de0b9902c9e21450a3182f0666df0bdb05ed0ce31b7b2eebf1f2618c9b8c7d213ffdc7d2d87c1b4ce3eecc7da737925d275bf2febed71b073231b16d062edfb45a65d29b986a548dc9e28bcde3989345898cb3ceb2aa8c5c64ffb))))
(br 115
(br 111
(pk 9 30 0x61894f5d04c5535ce37a92632536d4b38f43d37f98dfbe5d89e7c872e979fe3a9753dff5a62df358de4c0aa4cc1337bf83f12cb534647a53c609306ac75ef298fe76656f1929450bd9dc917b0d9c6608ec1b146ffa41dc628ee3796a28dbe328b8b4e3afb2c5ed8b4a68234b69ed09abd9ff4e652149b59c8b747e99f2993d766babe2f3d26c1fdc262a850bebb638bc4d4d8f4c42c5e82f68f6f6fbdab3c1673209d876246f7bc7e0fd9af909b955e26c98cffcab321d87ec3b82cf77f94ce7be146f0fccdc3ba051d7b8b32f6f6bde475d668cee40aafdb3118cd9f7fb9cfa0b6b0146b472620b78049ebaa4330cfdd76ba0735db302fcdfb4f7c7179e911ac0a72af4b59b00b2c0a3f13615863b65a3846fd14471db2c1fc551eeb9fcf9579bea61f4d614b5131f7fc1b119657765f009fa13358ef460552652b)
(br 183
(pk 8 23 0x5d7f8cabf749996a57b1c1572321222194ac7c9aaebff94bba987fe5349bd7324199e978561f8ade72f4b529e8e29865695b8f4c0886d8ae859ca31bb7667c22114f1bc5eee5dd4227fad83f3631be41457be07a6bbe6f6b37ceaff25f639c1738bcba6937b7c66c32ee7c029ebf46979092ce9e691bb4d62f7f97b3ab9c465519d087d5724279e7fdbe5615e99a6dfad5f8c30513dadfcf2331f3a633c61826aff2c82ab4662b278393)
(br 207
(pk 9 27 0x6f457f110381dccd2d300956254ee7178cdbe4626dccc867ec22d35253b4c35263e379f6e77407f728f7e45d69ab4d2bf49fbf7bbfcca11bf2ab57dbe7a6d09af267cba3991638cdfe654f31eee2f08f9d9617490f4c9754ce74d9be281f9189197dfc4bf08c6514a6e89ab93ef3426d37dfb4bade69805f6173fb58bb7e3591bf2199bda6ca619ad4eaf8f5be016917ea6f21cd3600f8dfa483ede5f8381b652d7dc9b359bc642f910464c455af74be3f2ba5311179881cde3fc9888f57eaf9360e46df494f81369c59904b2deda74fb291b594ac8a16adee629817dcdbe363f94c44e8454915e2bafc82f809beba6417d1b1db92e7ecf3ef2365dd59cdee2a31354e99c6bba1fae40e921f0a399beab1e8dab537a8ce9b398543ba8f28f1f3954c0206ce98661dd3df7d4e2694dfe245d9edc8d7a61ccd66d7bc823adea68b5b90bb9c022b7c89ef71bc48d39aaf8a76f6d1eb9e2b06d94266436a5f57cf546ff23b8acbdaac4c1440a497565ed5387)
(pk 9 26 0x5db0e65f73049f539ae0db7c6b03b4c36c020db01ba8a7905df98b7c015d35c918c3ec36f9bd24ecfb3ec1cdf725fb2ed4268dbe7249a4986d89ac9256a7b8cc2f8679a26a6cd6269213591ad6ae76d13e5f80bda0093e2f5dd1e53bfb8a96a1f3dafc9894f876fa4b98b2da97659739889b681c546733f244e8e739c2e73bc5b54e7303f29ed751913c43f29a86ae7ff878ff9954ecd1a87ee84b6588df7231e330da431e9dc66cb1bb057ca6611bf1bf4c22d7766c9ada6ab284d721cfe9d49f06cd2afb1db3718bdfe2b1981cf44f7f8f77c7d0a6cac1a94251f75afe251efe731869ed1aac25ca9b3c6eed23333e284af7cf1d461a98fcadf6d025cefc287c648fe61b9ae4256d8c87e3329e31a74c6f1cfc43f4534aac1cf6b943ed3091987edf65f32adb26932305))))
(br 111
(br 126
(pk 8 27 0x138a417bcf7433f9c4a60a3f40a769b8decacbe45cb054666b4b48a07718cd4790e62ad7bbdebf378d2ad1c66858f60c15736d6152cb9e37c581d25d73295e955688e5e62cb6cd1548bf9b32b187e52a6770ceebc52558c40a8f46c154b47eafccacbe6b19b0c77fe18bfd48b67f1db357e63227f855c75c52d9bcc6220a6cd1def1f916054c3d58d39628e58a82319fa45fbcf7ddc1a161db788bab492a85104cd3b05378157b71228286a979)
(br 154
(pk 8 26 0x2fc5ff5e7573b66ff9689ade80496b7c2a7c8e6738ffee1f75dfe530e7eecbe3a7044d3bbf1d19b6446bb68c335ebfca6df17dd0e776ba44c997dbe5df717bfc02753e79407cceec18398fb1ee93c3f1fc3e3efdd9a4f731d8fe15119d6fcdadf4720d744d6f72cf702ff2ba59f039d2ef1c64aa5ddd3ab789e2f7eef33ab589e1df7738bdb3658c8e3fe4115f41221101521793ce21affbcc766f08df845fe547d7f905f6cb6507d966f697b4eb59e5ffbeec3a860afb9ee5db67ebdce6bb893e7bddcf3526d3e8d9fb91d0652bb5a1aff9ebdd4532fb90bf53329fcbd89a6b95465f645b7fbc50def3f73cee5152af259e11bb0b)
(br 105
(pk 8 21 0x298d4417d8ded7c3207adff3781f7a7f73f2b34ff4f318a4823424d234c52287cb27d0d34b16ef80e17742cfbc9f22290cbdbee8eb2ec51bd1636298b0afe94585924af792be8ebc708ae8f9ee8bf78f6faf389a816fa2ad5ef774bde05a959eaf96726e368a2bde58e8b690823aa359bbbcc593f4bb96674a6e336d8502c7749450fc8b2687ebebec1c987047597d8e731fa16767f86f6be5ec4d1fa05aad5bec99ff767d13eff2bfee0e3311cf2073511d74fe9e3e957bd1f6b0c357f2f937987e3949978ccfe6b1fc2ce491ce243038cbec3e1f8897bf71feb6e45cb66fe9b65f4a849bc345b15772643f1be2c4f1f2f6198246b94dea4ab1327989c524fa1f94ca7fc28de6d63be3)
(br 98
(pk 8 24 0x6f4fe1123381debc7efc9917679fca6348d55fdf3a099d33182223e5feec60c6d5a1a86a16c4268e3893fdc8b0629e433ab3f2d05807f594def635ccf0d41995485d99f478467683059571c0f935f8cde67f07d4c8e4f7ba0d67abead638545ab34cb3b41b9fef0e6fe1d29535344f9507fde328d304146c7305ed26bf7294c9f062929b58a51f8c3160bae1944d8211eb567fb9d2be1a1fa54531f75c8ef7955fc1a7b90582b38f33aa5a62533a67cc7dd3adef3509c6c83ab7930cc13e96537638ecf5acf0fc16836f9931c307dc659a59c3f266505b3e3a35a9afd0714195ee92537909a7aee5960b957eba07459488a289)
(pk 8 28 0x1325449fe5253321fcc8497b3587e7ca0ee4349fe6dee3271398f825728ee7b87425fd373287e7c86e683e7eafc0fc1b73bcd1b11989f4b26b6cd0772523320f28fe52f2294f658e70dad312ebe9b4d63e8e8bbebd76b2470fc24ba646b93e45165fa0825175655c51874fadb52209f48c98c5a2cc3f52411a87c09523514865cf38a48972a657cb27d4921c460d9b5ce1613bb13dceb9f3074891c59ba121f8e76db6a8a1d41632a1985be5568491c65141a3ae7f60fb36de8f89bde9f4f91118f2dc9049b0d29c51fafe0e6bfb9450fb484a5a3cf9d0ca6132217f28458e6a97db1d569d675b702704d64771d9cd96224f090be650fc34531f1499145a822cc729766ca7169ac2f91dcca7316714da9fbee157b5f7312b5a44df64d07)))))
(br 107
(br 183
(pk 8 21 0x344f909695caada75a05ff047e2e536b452f83ea3cd4bfdaddc14b20db946aab19b3ec112af127ae49b4ca7c639fff662ef5a69e7c6ae788ae5bc8339e53bbb3b8cc97db30d3a8cbfd166c7925f2b0d45671055d30444feb3cb251ffebbab515883e3111655cafc66d3439c643bfeecad69bfc56233d056ca1647dc666b90f429962e5d323ca79784c791a2b4567dcf2388a6c64f11f051e4f77c268a3d6b)
(br 215
(pk 8 27 0x986de53113fffe205b2a71a96d462aa31ff66131227dade65dcf111c9a5e12926d6cc15fb444a547b11cf628ee456b2182663e243f309ace887f115d6213311acfb78a1147a849a138eb1b6609cbb519e136fcafb8819ec6ecf10ac9a8a526d38fd85257ee09a337b9b7ecf55a194990d565938a4ab57e1213e3135ee1ae78b9f70d3fb7987cb698def8fd8d1f151e1ad31eca8c6284d4b9924e24507ef26d7b9fc823b5d2ce891bad099ac678e67afb0f8530e7d0aca8f178f516bf7d954db4b3c52f9891df446043e26adb3c50e6918d7cd6f35d823bbfb2e5bcafbd78506cb9e31e8dbee11d585e59ad1888d77316d58c4b37905eff2cdd2d4170e198f3fe234315477fef)
(br 199
(pk 9 24 0x1e52a1719050289f73f1b9e41dd7479350b88937f9956785ba6b17994da30649d53e43bcd769d62372bf0de8345b9dcff68a7726d32b2c44f6852e6e8de2684c6beeba1acb328b94ddc790541107de194a88aefd883d30d8a37ac44cb28a0d9c777495f8a66df6561e6fc4c86737bc64f68beba5965857fe45e791c1444ca171fafb35bf9763dfeefc822f7f93e6d3d248b9531e479bf199ef7215b3c1b4786626437505cfd7d8e5f7cb14c8f02a287ec390cac6550850b0f67ca96789ef73a2b21a6c35bc6f135c9949262a6314f942461308c69422b37ceb2759d41bf68a23d96e667dfe62928b74cd1945acf22219b42b7ba2f28f28b264ebe5a136844f9eef2230a8151626a842f79a488fee9e6f1130e23737f18bae1198dd3fabecfbcc6247aed14f2134682644377c62565cb584577f65ce1d97eff1)
(pk 9 30 0x5359f2c34409cd16437d87e52b9f71efca5edf31388dea7eea54753d5fad32fdbc4f65267a4dd88b93873da3f3f602329109f6f6d0f7f99e9bcda921a4778cde9cfde4be0b424a17fbec99c65e35ccde3627f93c9b62560bc4fff53612ba1a15c514fd9cd04e37d8f4b27d95ba8264ff1aed7ec30bcf4c33af994795a4807da179b4f6a6cac8ade127b4e8827e9cdf65f997f0db1e90c266a1a910f5cca3fda37ddb66ff2e4bc2662573ac5ff197ed9368af6a37868f27a6f4ac3d4720b9e176599515724d0ace3be5d11b26febb3fd88e9febf32137bcd28dc53cfae136d11df2131f61cf3cb0be484dacba2f0be53566e3359d5679f243bcc7a7291b90de120d92fabebf79bf8a15f9ac6bc8f262f682ecacb115f90cafc48c199bd0c02bf2efdd24a4dab969d69ca6fb5ab57621b685))))
(br 87
(br 191
(pk 7 24 0x4473ac864e5fb45093c5b26f39d95977fe64f9d4fa2f7181dfe1fe6a0722523022f3651464ba1af89a11d7fb9eda9bdedd12cb8d88f1d10d419f47a6b7fb957e660f9e665565207d31977c83f14a9aeead6debd7e8773e43f1e25e24fb1a088fae58ededf1f62cc1c2cf18a3c744de64f13c597fca41f3f92b73c629e785e33a64c6f0dfca0ee7afda24127c9)
(br 81
(pk 7 27 0x20cc84d38219cd2bcd6195567d5a60ee1b7b5bf3fbde5090c1ab2f5fe3f6127d02e2df89f674a660bae7d650e9d922de32ae86c555824cd6f0d33629f6654b7bcec7dd31967f2a8d54bf3ae34903a9def6d3669f952cab3d2c917ff5ef1f1b53d329f79e43b8ecbba3e6cbf21dbd51e410b87d72325973ded0d4d8ec1f22539ec6c0771a9)
(pk 9 28 0x14f7d768b3315297c3d8361b34078a0b09dc897f6a419dec4adcc59cf68dd7698694a5a7bb5a1c8a077f3ec9a1e81c1459f79d9f60bbf3ecc5c65241650e2bf73dcef7aad2aff2c93cf45ead0531a7344d15945cd81572059d38ab49edf2e5f205dd02f3d063782ed514ff2ca56bed6b66b2dbcee658294dc8f6a9c2bee6784f9e1ad0ee0b0b8614f1ae4e81bf60af79d8177e1903ed4a5973f6521dcd6503263a3f60a95166cbf14f833ce11fb364165211072f4071a03cab4d0e26e15960dfb194b4a6831027f93b4ab9e65269b616c6fa3def78beaec1d14f3d962d85f5d36cca7f02f48b20e55997d78ec7a2af88f8441f955111f0385b45ef16d363793eff5d689fe2846e5e2096502da65461e972151cbf2a8aa9b8fe581f55765a6f682cb22cdcf17b1d361a0f83b8c5f02888f5e6bad1a0d7e17d9605dc9907ccbf13b8d8df0a37a15fd06ba07cca1dc8fa67c916955d698ef6539faa44b548907de28db345b659f47eb28f9098f54d2ccb3ae7556bcd259a950bdc8ecfa6f14e99fde20f94ae9934d976a3343ea76d74d752adf1b87)))
(br 191
(pk 8 23 0xbb19bfc521b7c632f17d8153794dd02d6a05cd9a20e4cf15d5c995768a6b0581f9d96378b24d5f00e4f4463ce4f221131294967d8efb19f260e78f3a2b8d966be53cc666b23c9b0b33e83a55cba63105f3cab1d9a6975d960ab94f36f1ac69941bc6cf8cc229ef13ebfe9c5d0dfb4b4f2520b4d8fba622cb539c4bc78a2beda496932785c165223be69864a5b35cb979ceae3279f40e6d2eccdfe2f3d)
(br 231
(pk 9 33 0x27f89bd0afbf27fb9ace2627d0155a60fb9ae62fe6f47dbe3fc18885422436cc9f6fa2cb3b0e3b35cd6cffb9e42a751992dfb1ae96833d091e2330a87dbe2235361e8883a28150b0ccbb6f888f65a128aca5f86815c6fad23c86ca87d19aeb4aec7a35097da5771a8b6f68052d5d5defb7a4763ae42ebf058493d14645d8be5def910cd89723c85f6b07c898b7c657517dc35c8c5b780d9bc5f809b6d1038b31d93ef6a9a0a44d16d52dd70fd873dde47d1d8bca6751660727ded07c5f61dd7135e279cb6f5742d8fe0b73f66fcd9743f6385845be7d3644a0d1794ba1f1e57e3dc337b9567a8f3e49e691ef726d0adf4a9ee797d8052ad683094d9951416479bd00f4f871ef723535989c5be4f568d75db7483cb32a9a7da6c599c5248bda795209f3217c27dc796b4541995f67d568ad835fa96de8ca28d4ab1c652f07c28bff30bd3)
(br 223
(pk 9 23 0x1f44dee2f45ab357c3aaaa1ba5a20d9c4260b73ab45e5324e767dae5fecccb5fb9d14fbb9292fc2c1b115fa7f45ba7ccb27290c4ccf9e2860b29179b605c911248506d872b5643d6b8d5be714f89f27f168b368e7d5a0d964569b7162f0fa4d7ed3751e26db5c26f717dc99f6538fccfef5e32f4f152fccfb2ab43e435c9ce27e62f5d5a61979a986d8a7e7c6728cc90f4aa4404ad0651416d136efdbe011eb75a86e979d3883fb3285c35366f69b8c32a6713de2da54899614a416a7bb1482da253113dc34d6653f9d4bb9316659c1f305f55f27cd10dab461a6eec350dbcd10fb9d5f27cea3b7dbd78ccdf592a81752b3967be8d6c114d6852b5cef73d0a572c145c96d0c1451ab935b1c6a1be28a3493055a37af7dc662f01f6f1a4cf75ca9dc6353222b7f2826356f0b0c8ccd67a388e282a45267cf4fa2cc524c3e1a0f858579)
(br 183
(pk 8 20 0x3b1f6f65aa83d226433754b4189a8adadf59e7e43f52d4d5d45656995a3d9534f8c6f69891bed61768bde2d91d746401b971baf3669e1c6f8f9d98a346f91193deb5519dd961d0ee75b7157f93d7476a5b4c29a469779caa35f9d6debc2ef791c6d96a6f899982ae5254b19f12e43e438cbd7afc2c0526130b0921866d313657284ffd761db112fbfda6a631715c8bcd33d79)
(br 199
(pk 8 25 0x1e25501fa12193c2a9b194489e1587038c44d9f19b7d253e27f4c4f85a54d303c53da5527dbe83b8922dfd0a8b42a898d52427c4d3320a4761c65173fae4c444550b6f08aa60212fb2e6e8c9f60e9b6996a0b117bd4b0527c97fa4bf1331494a89a0a009ea9cf1495ca7c4416516bf267c76f3728889aa59c548f4a96a530ba6c221424ba164565378fca8b5878b09ae9209951606fb9ac4cca8ae518890fc1a147f8b015fcaf450fdef23fc4f132afc34df4e1f4234df432388f7bfc5160b05209b67b9e8243654430bfa6f20db8b1fa6b87e6f627d05f6f7b10265520caa5368a1a0e1969d2a1a0b2e7ceec8a82831d95f6b3dd0c62b237996f86ab97d93104f40b4f496d)
(pk 8 19 0x22260df15c83f443bfbbf665e9844483f4f4bf2228cc16f990bd5dfb6f4de9b090fc58083e10c04bb514a2d57c608f5be8bc5444e2ca0b2908faf0f8b3112965afdcf84564f103c924afc2d872b77cbf03abedf61d9452e225f32b14f8fb4f8482b4c161f45295c88b8a88153d2c657d868890664666f3de4c2cc2cb92ca912fa7c3e7bc366fb5a488ef47b695a6f40a9f41a8f05f6f21c9117269649afbde3510e9c7ba9df8a64d0bdbff6805bf3166525f7bcabffa10fdcf4176d3904414f8eef617ca5ed7179)))))))))))
(br 171
(br 119
(br 96
(br 133
(pk 8 28 0x27c63f7a285f06188bd8fb21d8d229175a64aed1f538357ac709889bd8eaded9141c9dc0f8d61abc1aca2bf2c2469df4ddd2cfb9ddb0d638bfde7bc4709bc242cf28d24d4eab3bd3e27d1c649b31c539d8e6fad11b3bdc18d245cfb29866f8d4ee3faf7559a524fa316126318a6f8cc129e4671886888b30a84c36b462ca3673e7b897df58e5957981156d2620e1bc2cd6a3bc256b18cbdb0eccb8720e2d37b5cd0bd066511f7c9dd8e9b0dfb1646692bb11f0c2556e95dd9631df53b1c0ed195e4ee61fb30dde8a420be131ac71ea4fd7)
(br 115
(pk 7 17 0xaeb94ce96fadc35794c745791df07f4632123b7874799a530b888c8ada376cd78492134dd896424e5533bd7726e47baec61eefac45ad394e75478dfdb639372ff78ede18381bb78985c5ed182a770e888bd9616039acaf6fb2c749de289e59fb)
(pk 9 28 0x9391c6fbcc2a06723b85d2af55df49bf33c0efbdf554bb62738150a94691b920c7b66b1b84ede582fb337c811866d8e3bd19d6c76c68ac9b5783366df2be742fb28656b3cc6e0dd1bae2d72c1b57d074e1daacf71f468c4afde29b19c8ce2cd9692c65d8f53f5148bbf4e62c70ccb2ebc9ccb07334b28e1fa5e09923feb1c2fd689e92bb639897a8a47263fe8557b4c342ec741835dff793b83d9bb7eb577097f3499bfca7be4e1ee59253c8306ad5ef65c515594245fbef559658596bbaec25258c2a8fde19e1b18c7a14ce5a8520c2fb2cae93988f444fd37d2515271eb2faefa238dacd8995ad39a070c79a5e0df35da48453762311e852bb48ec2d1a4b67141aca41e3893e151e9511e242396ebf6c7c67c1b23fbccf9eb9c5e126fb11df7675e9c5defddc8a74c3c21ae4dcebb317aac8af935b7063e9894f76c2bba5f1826b8368355bd5e6bb1368b16cdc27247d7aa4aad7659ad2ee4abb25f56a6e9f1641cc8199b79e134cecc30a17c8df6c75ca46d97ec573d5be62f30bf9a8a26112bcb22f15ed23f5772771f309913762f31d899679c538deb834311a9b131f0a45197d85f3e984693b9d1de2bcb0b)))
(br 106
(pk 7 25 0x6f8bda61bd470beec7179bcd70905f3b862d7098657cd30c6e1d85937a302f5d1423a64c22d3530b359e7bcb53ecb29b5dc755f56ef934dd4ef102eaf35c763a0749dea63b91f7a135dca7141126162d708d023f6112cde259271637e6db32ab2cea929b98a82d09aee5e238d0f9bc7a8aebb084b1a0db5)
(br 152
(pk 9 27 0x361167c747da206a4c7d5af56582e441b2a833ddbc19857a965851cabd469267dee8307c5c97ceaa84746d5455bd5559a9398eeb6dcb1447f38e48bcc4d61d4d32a2c155a23dd74a98d27418ef4c560f8887f5a506330b88b446ab43a3b0a1106c547158543b2a83e9b07d5a341f6fc22a934563e8b8fa2fa8f31ed48ad3348acde23db02834f91ea4e8a23d966f4a99f4a9101fdc7cbb4dea30ccb2aa1d11228dbb86926075d8ea9af76584c8b45845c5733ccf9bc0cf552c8a31adf1664a2b4457fac6fc56596423ef913aab5062bd983eef9598d243e23c741f6f75da68a4205c354d0a23f6110e8b55568927c2171d8761705538541d0da98f58779ebe1d0eabc7644694e5509852b6cc8dfd8336adea340ee515aec2e23da43737adb45bee0c0b146f210b)
(br 117
(pk 6 19 0x1a46bf5da735ce4f550b8fbb623dd9318ed160feccd99b3d314cac508d4a8af266586d3c51a6344917ec0dc276d4ce9961a3ad32f03e9f094abb223c3bcb5dd763a071791)
(pk 9 27 0x7a81bdf1811e91d6db9c5a9586f8bfdcc6752ca4efbcd0583eb3b9c372482c3a17d9a938fbec5eab95e1731b7c886f1fd330da6938ac14af5372dd718e16285706057b91c31df22052f37907a6ecaeeeb87adf310f88f1b6d198d06a6af42bba55eeecb96283444172dde76419270a472bc1723beda736951bcae3a472bd6da6eda845be337d6f54ead75ddb054abdc7c9bf105c6bbbd2a66a0c7d5a6f630902c3e365a4d9def12382c592a2af5d4d2571c1fc307dbcc60df722f8a0c31d422f57c68fa153ae3e1ecaeb2eda9ac39b568811db1cebc9d26adca07468fa2b78358c9b30c2a2f3369aebf8b49863ac7256369695dee241d8a126f3c6b62c3a1f788b834bd09057ec3046e7427f463557da9a7ac5e926f45b0f4c34959091c8a2edf4b20d47da23fd39ab3443f24c703b8af96928cc68af6382dd7939d73a0d4718b788e0fa5ad05c8b1b2b0ad8c8a1a767bb7d1484764255f1acbec349178e9eb1998ee21d30e62c28345e788ec3b09214fb4c10c6c28427474f6de23e310dcb24a6905869deabb5b13f5f1020f9844276ab68abe638bddc1f35cc72155ba5a29557df7ef164e77d23abeedbeccdf157847637bc262c893)))))
(br 115
(br 114
(br 158
(pk 7 20 0x3dec524571f0f55e27be8774b1c13aa71345b6c632e9f1054d9ca071f58d28463fc925df2531967284f73bab1988d247f1bb428b31db4a9f1aeb24f07fe20b8fe6ed691a363788578f77261982964d9b1d3c1b1d1f4ae7af115caf547c8d2233db91f43e03ba446a7209d0965)
(br 172
(pk 7 18 0x7eaf3e559b342e2f4409d957ee0bbdc942d02c33f73a05bdc766cfad99a8e85d773f8acb23dcd7d52446497f5ac2f4d5771980ef9f189a53c33f4e9e1afd4c63b3535c6bdd8acd9fb8764925fd030cbee031223b9ae579646f7785ebe82cd73d6c22b0dc9e3bab13de24615eaa3e3d825293)
(pk 9 30 0x1762bc262b34f989b78c09429391d647b7891b541587ce2aa559acab8af5f08cf4ab2f6727a86c6b8ad4e6562a5956789ad6405ee2085f1048e6e53ed44d00c7bc579b29ae5aaf53a618cd1cc36213d1c7ede019946c6bed9aa023b3ef4d84f3557524da5ab92bd744089ac3d1a961054e759423135eeab2c95c7cb913fdc657f9f5639e6029b239ad56d53d0d72cabe53fbb7a96563d556a51b2780d270f8811bcd2afac852be27a3f8f481c26691986ee7065e9f5cf84d2f9429bb663db55562cf4e2cc9c1684957ee1ee386f3a2373aac9f7674bdd883737691dc0e739c87b6dbe9747caea0948291bec8c7723eea8aad6610318f6c7c95d47abc627615d05d90951e6320403006b51da9af5312ce52ed905bce874697b8be3e0578d2e48b93580206eca962bb051c595ec359d2c119477280d2768c3e6552dd95503d3deb3faa38a8d27729a4cabb81df4764db188105bbc52f35ca5)))
(br 96
(br 97
(pk 7 17 0x3f979e80525b33b66cf0ea5aa61f0964764128f8a3eb0e0e127fd73e1db53118ddbccd6cb01e48db3558caaed91c284afa61f1c760ad52c89b0ab81446f703b343f76a124a7d45a7)
(pk 9 28 0x7bca761b9c8e266fb10a232b8c87af76f02841cb7988cde6bb9c64d786595536ae712031124735dabd3870ed5ddb35e1c9188c55c5f00732262d4489e6693349e67aedb792d6bc345059d11cc33bf62395c6f3d1d2505bde1ec5c705c567be6ea4c33dd895e31320b59657fec028a53a3178f7993dea412fc89876958e1dab9ef2917cf141105bc56fb7651b76c2f0c0ef95d8e032cb2cc3a925156fced5f6ed8507adabb6c70a326f7d8bd572040bfe45e7aa5bc535b74aed25a330f08240596267bef9ee06294f0293f1d4d3fc80dfc4f6f09858aedb017872b9bdac05e176cfec77db35d93a3f1be2fc275b7645661527785d4b09038f609f130f02378af8754073340eded98bc7b15bc4ef46d4b0ba4e2f9b0253db3a4d6021d8a1e8e989ac0e76ca118333d2b4fa4bee4f2f08d4846d707b564f799ae5ed15e2330d89466bb4f9de3de5edf6215a97ce5f70cc6eaf9b3e71309b946601c3979ce9e17a5451445aa4ef35cab57cd2da9ae77b2cbda7debc08c40cdf12178e8adc09870e8eb1022301c91bdac4bf65963))
(br 105
(pk 9 37 0xefcfef92fa6efa4fba4bdbc559fb996d97d8f6c73df55e67bdc9311bf6dd3aee49072905853aa8db6a7b81a782aa6c27dccda7748264be87bef3dd5c16c7293fa07693dd4edf2ceaf81d24d3762ac1351e6d4ef798becb39d24fdc65fba9daafb313493c06bbaa8af5207059a86e63ba9be13f73abde1b978f7b4ac9846426819ac7a3fc53a95cf72f2905f399a26e9284b3b9c265e3d57d72755381ca529aa263f81bdc6f5715d1c72bf9782ed63f987dae58fe9b17b0c3713f784df662c7039d528037f7bdc9aaa4ccedb0e61cdc0e9211f1c479b7d0f84824bdf67b8bd285ec7a60bdba5177c3f25f638bce5f71c91cc5f5ce178dca4c39993e1da7ab4779d387033a5643e89b366d86621b8bc7a9bfbce51ea6ea13dcab3d4dea8b5af8627d1f8c47787242f37fdc3d6b0bf543dcb2926d64c4a157cc3c95703f2f6fb18ae2f6d48e5277839867783f3d03a52b)
(br 175
(pk 4 13 0x37fbb4cec568a57ba4ea2f0ed8ca44de5)
(br 204
(pk 8 39 0x2f58edf1ee7cbd6c72fbaf4d6bd279de03329fc9c175cf97be1dd72752caeee055f1eb1eebd9b63936f6cd4b0084ff757f2c7be58f6fcbf8df27143b9f0ee99efce699b63f8553e49ab5bcc6073eb55d763a96ed8db69b666565959ee3a576385a76c8afeaf04dbda63a163f98cbc7ffb07c0219b799548534dfeefe24e922bf9658e1bdef959172d24a4125e09c38637f1354d03bec24a4de1fdbb45a8758fe022e35c5e51e092f3b0bdfc8767a0fabc0b1bb7c9bbbd4b534feb9c561773a6aa9f70dc162bcac5e7b8965077a63bfdc565525f354bca5d3365ddbe1e998ac0cf7b953)
(pk 8 23 0x7f61c2467e49d4af5adb16b2c5ee7367e24be1d7bb18c9d876562685649f767c24eaf51c987a6f3738c46632631d091b8182b3d26d4b0cdfc5caf9f7dc6a80cc8d0c50dc6a0217ace526a8cd767d0f8d55d4b7d5f0dcea9219c32ee9cb22308cac49f7e900cdf330dc4650a49f26361a787bbe5659daa0babc5e3979aec014d9945eaf97bf71eeca2f194dd39abd36d9762f6588d8697c7bcde383df7178fa98fa37d4d3c4849533bfdc53cb3284b2f86e6b534463d82db245e7bb8a63780e7bef7230cca233fd52c5e520160927c55f0bd6702e56e84f7355c93))))))
(br 111
(br 124
(pk 8 26 0x23b94bcef6ccaaf3569882a7a6f576866310c0f8e059221aac0e4a4163a9f710df2710f5a52a14cd5e661a8f1eab6e9ac471ebdeeb9420772bf9758cea059221808a41f56b1f7a3a9e804cce57be9a21be42f95e7148581f8500a3601fdde67a0fbf816f90bc768f0f71c291f79ca85ecb4929d19efcd05e7acb493058c88a4ba0fbf9eb29e65d3d832ee19a53e416d186e669f23f3284d8300933ec44167b)
(br 118
(pk 8 24 0xa13a3c260ddbd16c717988df76be09857fa7a8f95fc23d49aadca4f3a9c827ea9427864faee0aa6aa59afb55942131f27988bc3a2f4a922bd8ebafb3dca8fa430d852341c1a875354d8d0393dbcaf6cdf62f1cb1d5f3d62eb041aa41a6ae50a530951f291a07c201c746a0cca4f06c3ebb4972b67ced2233eabc0e5905299adf641293e4df8d846701eee107c2f1b3ac45a50e838fc0707c2bbc2f64672524ceb6fb78c2151607b3c5793faa669ec88943aaf91088508c941b557702f93619ecde3bc1c6a9153327a82f220edf659d4f4056945378360fc888cfacd707e0a8a35df038767a4f2b)
(br 109
(pk 8 26 0x6f459167451ea9b3657e0f94dea384916b4f76f37a647e889b0234233dc8a35046a3f45e62012561093dd8b4bdaec95fe58428832a41e1c15a0c58de649b08d5495371798b7a2f8147c2cf15745e1247193de6ba187c608d1a4d48b715908e143edf68c2f8fd0d224cba2f44d644482f7008fc591662c2fbdc8341299d0e3ce157761ce0bfc9f2cfa29154c0beecbe2b68d04ab55155ef5581c5f17b8b0ea2c18539b2e91d98ab49de88b08f8f73a7e811bd525577a1f91c72c23f4e217c7bd557bebb595a8a3903abedeb28de37bd4d2c70a2ebfd7d0933decf9eceb8dea6c7419aecb31092ec58cddc8b3de57cce446b3287caf17cc734bde289dce9ee5d9a8bcd7314f85e1ec68aa4def5a07d3cf47b9a4d71ccd8fd612bd5)
(br 106
(pk 8 26 0xba3dee86bbe3abb3aa56aaee739ea5df9cf4371eceadf0a8433a88c2a0773e100fee3acdeac01fdeec51de1ef3a84778be0cba3bcf61efaf143be2cf564dcd4d5c2071dedf4a663fb7fdd8eeb6cd71a9eae2bb8750af381a9708970caa6208d2913d60c02159888d06bf854027427b1ee713f41a97d78f79b02d7c96ac4aab30cf78e11b9cdf332f37b2417b8a84712afde28745e2498d19ea76ea6ed50ea998964f73d389ef8e12756f)
(pk 9 28 0x2bcabbaad7d054a05de817518c542bb9c55f1f55455925d6935d066b32c345ef7114935ce20e1756745fbc7506509c4d74771c44adf7d6f45f39419eef20c34fa1fb2dca6f4a61226b0ea59c99ac0e14835ecb31a575942394d67611fa3b37a8f3e506728be6bac98437540abacd3eb285ea710384fcb691180f9f3a9646f7bb7ceacf931fcbc4f95156cfef9aa37aab669e7b978ff5bed7036ba0e610a67dac885e6933bb78cd9f4a9ee4753de8442274c4d70546e18efcbce6689b27be2f1d3fd6f53735995aa34ff21f8a64d8d7ab46337f9069109e45fdbc0e74a57383bfe429be4bb330979fe6e9466a7b82a03f280bfca5e45e61788e7c0ef2f7fff37718ab298674df6f00844bb9b9663b59ee27979ee6b0dfd49dd5abbaa1193cb2f92e91e0ccf8665e4f00bcf9cea7a5d11d9f3d8294daa55b49f41b7d9f7ea92716faed84f68d9884d28436b7c957aa3a344a9e55ddcca12f3838dfbbca05125ddbc4dd58779815b694c4d998838bb6b6f32b57dc6fb79427a11c46752c9674a8abf7552623e8cc71f90635b306ea98f24c59631b29295c5)))))
(br 107
(br 95
(pk 7 26 0xa652dfee5913453e717a54eb72173df2cfe2ce109f0a3e11230288d06d13074ddb3de0afa3ffd869743e5db965becca286667f44264662f35693dce7509b9c6abe3eae5167127cea232f098bf4d2852174500b0b78bdaaedb9d9452b90cb1ff7b092975889ea40b77c1f1718bd5be4a6489cf5a7ae98fab3c9f2901ab4cfa1b9c9e279492b9fccc7dcd3753d)
(br 175
(pk 7 23 0xfb35d564c97ce2f5e779bd67ab5370194cdf620dd373a0c0dfb750ebf62f8ad96b9172c1172b3c302464f44a11e8e5b31eefb27ca4587c2fb11fd4f8443efb4f292e5d43dad2b6be712f)
(br 183
(pk 8 23 0x5691db375d87f1450d18b28caea59699a63e2c9e8ca56cb1a63ead285241fab311186d96e708a7b7cb21b9d4f4c141b440dc2dc994565e5cb4c45772f42e902e76f9d506653d7f0c9519724d2ef6515a23156f78b662f9771fc9a47342132f4508ac8ffaa112b419f2137556cd86f911f13f5427e21a754181fd5cb18bbcd36f0cf5c22568a66dc8b27bdc9d596147bf79ee6f916b)
(br 199
(pk 8 37 0xb91673dcf4c497dd951eb6caacd22accf975c23fedee684fb7f2eb8217e59d5be5d8d32e0fc4026fb79727bf791624f1651b52f5dc2f4f9671a8047ad9964ea7f6fb2c7b0dc3893726f0302e4434eadf1edd70500a0e6c67757dbd36ebbed48d66565bedb33114fb9962f41a082b54ac6a82dd75c7612dea0cf17cb2cb2fb1cab3329af08f7f78cdce1a7de120ee778b3721101b7d4226526f0932fc4c9f6262a310241ddcada9673047b4daacde530915994f7a98a3bc4c2452563316661c24ca4bdc265e205b35dbef4c3205faae55588deabb184bc9f89f272ef9137a0c2f3784bed77b93ab4cd31a6fc50885cac78bbeb33ecbb3bcb26c0cd64d)
(pk 8 23 0x13c4fab342756981b509491ccb3121becf46baf9f7ea6b9ea6a23b7aecef2f7e26f704b5477df8fbc9bda8b37661d9942af9ef7d9ec26f52040335b04528a560b9d4667a3de575a699b35ef0e198a499fdd713cd4bc2682f15abf873acdbedc4c2b969c9106b9c386beda63f911206b7db53048a2c563252b901995882b522f2d4763dea48937b322a3817913d294aa75b6a3e0b3d31370975885eca3d87b1211728acd0a6e92bb85f3a91cfe8a2ff11bc7a922b037e30631379d426e4ad27ae72e8f2313cc5bd56868acd080d14ead35c8b03f6f55d85)))))
(br 95
(br 114
(br 124
(pk 6 20 0x1ee581fdccd17d479f20b07f9493a932cbc939d8a6cb3151e524123b82c70f415ac1f89a02039fd963349c8ede2937ca81fbccf6e87480b79754bed946f019cf86a5c9)
(pk 9 37 0x30dbc6d8021372cf43701dcc4af49d367ea6752c82019b64be6b94bd5051af1c9f0b30707eb79d98f2a35b2f4c7d4a63931f7d8946a01534f70712b05a2d51a358762ee73641fd51369bb2eda55f69b4701c480192fd38f83e022ccdedaa8771aa06b500ee8e9b1247cec01dac7d643e80cfd075a1dcb56c091fde1035f02a82ecbef08030672093e1f9afa41720bb63b7d87e12260a96bb263be0717a497b2568a964dd358e17e2d742c818761a15967a9e87a17cbc943d12e7d97be65839cf24c95f3a7d7b3b9554b51e3979b2c7696b9c35b0217d6794e2a8180904af039965e9505fecbb6fb1bc4a9abaca0fd745edbe4fb45767a9187b2a0ad6071781fb5c92e9af2cc24c95616513c8ede2c8464fe117a4b2c0e3e01c5f136a71d7aeb1d96641f7bc17e6cf71f8a6175787b2d12be693ce1640d3d8e63dd18e8eba953829b0babe6f32b5f492a92493c590717bd5be798779aaf1a29f2526164984a4d5e646bc7028c1c207251e8bdbe1f8cbe60d83fc7382136399b3ce92c97436391285f323b49030b))
(br 120
(pk 8 20 0xbf3178cdcef71a49becd5bc341a1627ceb931f10f09751d8e193b0a29950161f4a91deb6141f1b4b13617667b8bbf735c33cc46137529bd596fb296cd28714b065d8a1499837516817ffad136a97c94fa752188d76e7a70bc1c7a993fa2a0c16fb3d1844c33d51a125d5251e723560c830b95651947d3d31c2b0d061cbfa5d9b0f65afb5344c6a450b14f2c0b6f3f872afab3497bcb3b4493c506c1fad0d7dc66968d6b)
(pk 9 29 0x2c399b2ce47008cd8e5cb2becd68a117f7cec26f099ea1336b91da4936de653ecf5be690b1f64c6aa703a4ab4bc32667af3789a4bd4d2357bc1b094f3ecde938e4587e26fb0a051e94bb26f19a55277bc8e036b194941716e8ca3e20c2c640b526f6157cd2c7358bc9e32c57bc8edf5301fa3cd4c103b9d8e4325055d5353625a390738487ea1511a554d5d94787d4ea6b7803dadd12d2664f55d4a348380e0b243497b76df6cb5f0d5be95178e5aa6232a587d4e0a9286c2ccf9842a1f9adce43255d4db1c14ccdf8a6a99497b2346f38a9a23d8ee74d8f49414f55c99492191ca663dd7f01dbdaad70b3afa54866084bb2e568ae49e705f6e76388f5349575364705491e8ce1801d38d4b572390837bdbc6db54a61705ae82ad2b97288f29a3ca3cbc1a949e3fa3a9a3d05cb3ec3d3422f193781c3e5e80425f617b93a70c53be0fe101df634534d184281c3e6f097f30be84ca4fa4f2d425be94539211c7f3d35dc9f26f6fb08470a3e4f76ca453ba6514e8f0b8d6354dcb194615337aedacc55a4f1307597a920709250fca58efb190d8a9bf7)))
(br 117
(pk 6 19 0x5229d31c9fda2d9a2dd706d7c1a412f07cec3b8a177888915540b0fbddbd2abb0bb95880d96d98bc41528b1574c39eb8ede58ee2d1efb)
(br 113
(pk 6 23 0x1bf862f659ef3b65f76c4679894a9aa4793b82c3b2b68d4b4da0c6f994ad334d48019b8a1499039fc7b62d7adabe476fb2dca8b74df6b)
(br 109
(pk 8 26 0x2b9b05baeed83f74c3f40bc5cd95bb756ffd178c8987e834da5f22ddb0555916c51dc4be7b34ca72bf7bc382bc3cdc1a2bec9ff4234105983233fe90416a593b823c38187e1f6f622ca3cd7592c093be1c4de1c9dd4b0fa0c3f5ea6762d2082883d94dd5bb4ffb1d60517905d730e06ece5865f1fac7c386905ee5615a5f090fc6435c7e9f972e1f4cffa9b837b661f2d8b4a8c4595f594aa961f8286b2f0e3275e6e7fdd12b49b3a4adee0669f29bd96698afae159314fa7a29b9d741f6c1a8226e342a2fde7bc83eda5516c3868287e9b4a32fde0226c9df4c332c8998959d324392f06fbdebc9b6382c7cf783acc87e15e58075414f4c4ce017bb569fa4c5be3baf51e9b8bcdefde7bf445464a3b347f6c560a8b2091)
(pk 9 27 0x1dbb21d8bd0590205e691c97c3bcb4759cad6ad7d02dcb146582df5174b2b6e8738589e1869c5d95687e8bc38726cfb6862188a2d74ab0b321902cfc934a459ab966bf78a7220630f0eeca2c408cd5bb597c9dd1b72a96ba6b3e89a123f2163b25d30c303cce67d67de6f63af49b0114d1de2019344fa0b549b4a27c06764ce3ba588214039b8fe5e76daa9bc58d60b24884f0e8a0bf3536473e58e072bc0a255abb947dd337540b323f40266fbd14fe031a1fc06e903a6e6226d5092295178760b1fa1f95e5327776ee9d316eb9d45591924db3404f785335ef4161d148101997bf85029929c7e8d3888c064ce03220d6f067874a113bcb355966cdef0ecbc40b2d2488655e6d7ae0bc88452e3997149b17a4858011a24ed9db22a72c0a36532684c95c423e385068a786baf545bb6830cecd36c73e4d561896f4124d1c5fc8f87d31f)))))))))
(br 174
(br 111
(br 109
(pk 8 25 0x2be16a925ed846fb4038d6b2edc440b94c2ca498b65bfd723dadedc9bd96691a7fc0292c2a60be07225c8a75dad1b8c6b3d611ded4d26dbc6b6f6359580a6f072ab7dd7450926308fd5a128b37c9155e6438cd762f493116ce2345522c1d72216541028af8a7ad9dda3198cb084b663a1f9bdcacb388894d72949b26c1475d7f687e5ad19cc4b5dbbd4590cbd87a383ed2990cbd868342cdc0b241faf89b6cc758e92704a30d3787f168e27e9363f42d1cf2c0ad26f5167fd6f637b2b0dd034359b23d5cb58e22a6a45a62da90c29a4d727abb402219e83709c4f5278cd941ad3d5f7f8513e2b0869589e2b0d9205e2b0af7a8f96b084bcc024f102b9108e8132d193786a9866cacb56835a5cf4589fb3e3d5)
(br 124
(pk 9 24 0x17a514c1294c33c8b6d1bf9ac44c6650b63f60814c85e5184b866b3187e3fa1c64d4715511c4a33178c9d146e04071fa9bc655809bd1fc287c6a4a16c88a33e43fcb32c7f394946b76969d08aaa9afb0fd759f2ee8c220123829b303e7c679a3fb35771c7d2f0d58ceb9fd7e67dcefabb199902fcf9a9ad6b66c954d2d50edf86abd2fdfc169c469bb19b1d4c3a35055887f6f4e9c664c4d7e67aff0a7ac257768cd61f16c421fb1c8706c44655a7fa28cbdafc941f65aac24f5aee6b348a3a3e48bf5d9a5ca333d1e6d53483fbb3d20828643fcbe5697bfc3d3314dace84b1db5064ff86ab315702473d6090fc7f47d99d26617e392a9bc60bd5ae3199e81fbfab54d43876be16c9f35dfe7784abe4225c737a643202ab6086689b94bf3e7f106ec7d20b1c4cfe8e3fb59ca60889fcfa01ab316f98386322f99b)
(br 121
(pk 8 21 0x6f68e146f4adbd0a9f42989959a179fabf1a1ac6e100a518d6f8906828e3c6c546fa2c2a989e6b1dbaf8f308f8158f07e7fdf32178572d3d0bc9385bd6cd7714f7def0ff29c628c4cde996386b082ce242ac5abf0d3f43bc78e9969e9826906b292d6b209d05724654d3f8e98fdf328bbd98e347b140fe48747d62ca3f5c9312a8cdd24d5f38c6a8b7e77a6e0a0661524b48f425ef4eb0fcc70f54931b37cacd53e474ca7fa19e7d669bd60abe921f09875970afc689e3b57c33d15aac2df209c51c13d82744d4d3bdeaab7bc6a74cdbcd761d531bdeb8eabebf611a56aed57be00c56b6f)
(br 115
(br 79
(pk 6 18 0x11ab1786aaf15b2c7a4f71976ed8e6213ff30829dbe9c75f32c5e0e30f2efcc2e305453787acbc327ea85ecb01)
(pk 9 27 0x1d4d9ac026f95ad6fa6b9deaf976870392446fc6ba49be362af7dcc05516ea9172cd503b7d4c8d84c56ebb2d5e3d2fd8107d7ebc337c4a6e4a2b450ca29bd35b1f9aa16fb47e9be619d03928c82d2237c6cbf1be4ddc9b6a978de4d9d1fad211025562b22356db6fc375cd5c279cb4123f05a1d578bc646f24efc6c9314d56f89b59e7f0fcaf1161c319453a4d95864bc1fa742d28c6b37a3b77b19a6f0fceda3534ef16d1b45358ac5f962bcd62d94c546af9cc0ecb491fac232d67b77b4d9d8508bed4a1dbf17e761fa2e59a48b5641dc8ee6b2d4158b6fc14de323a3041d77137eb4cf7184b1c3a5e5fc6dce4f028effcc5f55f0bcf69d1fef485e57aa5db0ee053e96f877008ad147ddf650bd2f0be47378a7961769d57d7ee930e4b542ed653fdd1de075daac66ff2f6415dc9edf2d49b3b1548e1d9d29b2dbcbf49691bee9278c18f2b7ea86597b3ad6659bdf51b194b5143b745d7d473a7da74bbca65def89faf81cbb4a7a17ad56f2bcac5a94dbeca1b0ac264f02a6b1794dca7ac749efabbdf7384a748e77a1cf68bc1c6baf9946907b8632cd2bd4d17efc3eb8cea29dfaa450fcc3ba6f0f9af2cdb))
(br 97
(br 173
(pk 7 19 0x1961e978e875f0d9a7596d25fd586bfe7a99afd5acb1b6c2d99c4af0fca6742664e545978de8fc6135fb46cd6ccf5bd5d71bd1c020eb4913bd56537c9848e15bc675be487f6f6686644c5feab4d8294d74ef134f0f62871e113f360a6249bb28c8ebf668d)
(pk 9 22 0x4731e5a8d35994df6f54cdeba53614fe223b5d02b89d21667465b8af6df17bde7a63d363debd95f4fafd961c57b3b32a7595e4d778c5a4b5c49a1138a1c8ee1a1ebbc51977be4f558b3179a8ab3b07e66ef44459a5a9baedf845acdeaeb89bd378bcfd37a1455dfa6e71166ad65ae82b8ebfb5155567784c2afd8465c7b9996de9cbbe5d2f17bff37c996db6b241326868b311bc3a6dd7babfe91c5be8a28cbd8e7caff11053a944acbe533236cbf55dbfd14d6653e44d0ab49daaf68a1e97be93bc36fc3a9e65868c8047a1ff18345fef1dfbe0f5fd772bcc49f568bdcdc66e327a4bfd14d273711debf4598e9acdec7995e64f312aaac02cb4941dce96f9cc5e5fb24de8ee2f8d98fe337514c5ac4dec74d804c5a74536b0519d1a1d8bdc77a39ae9c4fd18857f8883894922f65996778422f92e8d379d70a778155ad661650bdc2475f85f008e9a576ff313bd2498b381cca0125382cb1d6cc3f8a3957f840e627799669bb0effb661465e6a054ef45569a4e20d95784d66f155b521dca0db66bbc7a48eaee65df36674ff9b5074f30c648e1f9c4a60a1bc617975cee3729bd7e3bcfa29751c3bbb00b2cd6df3d7d))
(br 100
(pk 8 23 0x2e84d7f1d7aeafd257756073d58bec68e639d9f57df8fc27fe02a3f0d2ce3dd511d7e92942b7de58ba4ce88db2d7793ca65b5415e5ee590efc9e684adce23d7689a65808e7ca059b1d31ecc3985055f655319823040e343bde3c747f0daed009967ad618a8fc65a30906c3fabcd7965ed478a6c69b1ace9021d4db7853d983f635d4d974a31bc99d2fe4941009a5a38b1a575a3458055a7f1e8ac359426ab9b20954fa713bdb322dccac266426a9aec34bdefeeb9047b747f72b5848e9772c735d928d15fab49012adbc7139b28e2bbfbdf)
(br 187
(pk 6 16 0x399567300b8dab246f0a85f6f648d4a6ebb6617c3f16d1d363b1fd9a35ef0578f70cc3e7a4feb68c3f25a021bd261fb3ae497fa5518fe34df1b)
(pk 9 29 0x2f98a85ebd1fc6974bd5a827fecbffcbbb3378e60aab0916d24c66f6771ab1dd70d298ec3b5aa386a0d05499ccde3b239d008c65b6599c4fd02aefbc1a13e912b8c664f9663b0993443af9c42f2ef48535c0e704864be5eceed9dadba4c59dc86302d998ab04aa5daf804e2179df690e1ae73312724baafb6a637700e5ed9aee01219c58e5795487fb3a55a4f8d487497fa6f1563b3a40ef7934fabb930ec3f66bae6b8486dd30d8a8c1fb31236e66f9be105fce0113eafb11bc7e9b2390f161c5cc60854aa43804de8b77817c730a3c3d25ec33c33f511265306cded7cc54ab968e9c4ad926f4e6f797b7d829f4ec92de38bbc878771de0d6f44a17a48fdc2120d470fd5e2522613b2630f7b166fb3c0537b0837ed2f66f636011ea4c9aeb84fd596a3ad9aece20d8bdbda7156f490cded7e6cf69c4ec3a52ff9c7ec5519de71568cc86d711e49567f37ab5843521db356a3836bb7d0d57657ffeee5ddaef8b386a7bc3bc22f4946cbdf18365191f543123dd198d474aa7422f766bb8042f7191bc3218e6b5bbbd5378abbef33d))))))))
(br 119
(br 179
(pk 9 33 0x8b01b994dcaa6afcd6225982aebfc425ed14e922d7b269fe7674b45ff44bdda6f7c4d70bdedda8e85b571b105fb539867da6b033de85f6ae331693789ac9f1cfdaaa55c53dbfe6d8c4aa56457b5fe45126997838b60edbe7fc57e4bdba53745f6c3b1ac2f3bda9ce744f933dbc1dc65ef5ccf6b7bc54dabda0e1576abd9edc5a2b10bd78b71d600c3fbd3da1559bbd2787cc442ebb985fdb45154ad3ef11886dafd55fa10ec8bf1179ac07dda3b716a5ae8fd18fc4766b108b6a2d115cfd7842f176cd62d87c9a176b9de3fe5b645fb5e2e90d0fbb63b68af60198c5bc5b1b36a456b10e8d8d0531884da8bc74c5fe3ef5e0776c063b7d3b626b7a32179ed21267d458c633e235cbd836eed313e81c0c7bd81988bfd78e712320a7dff35e1c0b83b9e3cc9f74aa731b6198b075b9f8631033c55e3474cbcc70246df897773be8d7dfc330c7c981b86d60b8a6bf765565aa36e789875a494c11de1bb61339957da09f13da7317b941c2f37c5875af7a176aee5ad93ca3ff0695ac656318b84033b62426f6b1187faf6a8a29b0aa8c4ac53ff3b6de850fa2c6f2ec68ad15ac72932f79)
(br 169
(pk 9 25 0x1b34730b44075591b224d7634408ea5a0c918b15ecb3a53ea60d15efbc22d8efaf09bc815c3834bf0fabd762dbbced97b7daed870a45f28c4db11ffc5e17a2b0d3c9568e6f3d6fb1d265b7a20db66a729aef7cc5a453460d9bcc65989aa6f7b0907709118f0e2d9defb22f3d94470d68aacdee50cf10276e5a2be6c5b30ce9e76a03b2c03ecc658ae53041b31e90a8d7f770369d155407c3823f4e1ab688ef62283bccd2ab36c74dfb473b9777a97f564c74a389c599dffc47bb0ad4fbe344684f7db303aee2f779d27b7455fb70d5aa9d34e341b5a55c9c566f0ef98354ed099442637d9cfa206af5ce175682a1c43839ebca6f453f6ae986d24756bb7963a62ecc3acb222aba55ab6da2fd699ebbb6a43b949f06df6a76cccbbe5f8881c28dd28a4ffcd3bb6b)
(br 175
(pk 9 33 0x3ba5db379370a1ad462115b66ff68b95c6f51993fa4f56cdc66b97a9cdfb6c2ff68eca39329dbc3e97b18485aa6e9adafcdeeb98c76c753be8d0485cdea70d151a2cc60358eeab53beb7d1633326f8be7e87bdb0bdbeff53afc53c5ae9de9fe56749db2f0718efa192f74a9ddbb3c7308f77a485de7480300dbee977997faedf4c5a8def442fb76f8a986df0e7c37d7f8f44dbede80733bb65e1dd9e6f00d8c26df6cd4eed94cde2e4f0bc1c426d82f0bdfed9adbdf039cddebff13666cf7e284574ecdbe33718ec5ef5279b30759eef56e58e821267818ebede6f5b5d847bbb3c31b64ddb3730c94c1ac3bb961d8b30cec217d8c80cfadec2bdf115f7d3fee50157fb9c0efbe92d6d82d14dd76ad263d783b9dbe28b7fdeae52f2acd903adb6f8bda2cb109826b9db8a62d45a28c0fd997bde2a7b4e2a07c784220fc946e7ff987b30de921c0e112f538f7b0dab4cf7769f776a701cbd3af06fda17cdcc3539de968c081c5f96135d1dbbb40eff2f6217b4f6c57d0877f6a70a1b374ba3a76e54580ca7df738d0931b3cfa9dce5e6fdddb69f)
(br 183
(pk 9 29 0x1919f3aab5de77539d2ab867ada31ded6652ee24c635c518e6777e88ef5a81e2bd7bb67bd8b6a1243b1cde3a8771d8228733eaa6f01daca7d185d14552bc21ac55cd63a28ef0ba6ac6136beab503b8c1b5f90e5edc566e611ac74efd12771564eb417bb9ea273731039a3c63b36c1f05c3876f255a29ed16743887cd33ed28a364e85413370b9881974d2e317a873a6cf14776345d68d14d611f09ac1488a37284995773493cf3d3b338c55bf689b32360fe157c505795b1b8b7e3be9ae31464391c5a9e8071f223bc2d3984c8c2bd1916c42220a4731bb767836744f1076b21dc62b36c2388e13b0df84ef4f2fcca3dbb1bd770e79cb0cf9b635267e4767487a933d62b7fa3d4506f3eef2b5eb840cf33a9c872b48e9e13792af6a74ddcf56cd6d82a0db6a4dd39bcfe4f3ca6cc56fd699e1a55bbc0c9b1253b28ca74656ccf377be67c5e9e7d584d2bb80dcf8ac2ba25dd5432c3b3086b439f9a07c60281d9e61dad8447ae36385cd2adb6ce338f3e59da69bab5ea4c668fb29770da70afd1df2f3668abb9945196b65eba6b27b943a7662b4735e1ff)
(br 172
(pk 0 0 0x0)
(br 189
(pk 8 26 0x2db08870f875d21dd31333bd1ccdb06b29ed1d1fa1574f6910a8efdea170927e113eea2dfe6506c5b05689de74946e5a713e77995fe1a2f8121bd3db0e93ff629df784840ee1994731aabc211b3d478bdde8754c7336c43f28e6ef0c3d27444a361fc455b4d1cca3ef44746c51767476d9708cd86212fc8e217306a1c1bfac3a735fecc6cf347c6b0a6115fe2441b87309cd2d326cc33c871f9deb4445df9608f8a6cc23e1ab3c14e332ff06c6a78e882fb0e061301b0b2ccae57d84ef401e9b2c77ebc320378a6b6b3da2ef2f)
(pk 9 26 0x731ed18a6d540df6eda9c3259bdead1cd3e6f5ed35cbd8ef169b50e63aaa06a732ddc036951e1df11a47c03ba46cf6f3c51a033d56732a33feb6ed2ceedbda790f9e2deda28a651b8412c3160fb347477a36063bd806ca3d7293c3f62c56440d14533257a2c24ffae05a62b117bc4caa1732ae87c260445a342413161fc30deebe1aa834ac5565c268cd61a55fb3daff05eedb31667b73e59d3e08a9e36ef0b32ab0b6a37e1987f693a6cb023bd9de3ae6187edc3cf0d71a0e966135505d6717cf3fb114694cef3c885ac1ad206e7de6c76cd67e8c696a31a83627f6a77a67915dda33d3382eb3dd8a62453e7bf3d213e76ce733b29ac4263191d8530445b87d2af19473578cf0af734eb7bdde61c7581aca6330992a311b7376def1d885b5318cd7685467376d14ef646dd32d1cc3e62adeaadd93798ddb1da6732934f13a3461d76cd1b9b29d2d7143eda91d862bcc8852d31bf20d18d4de45532ba5bd49dd71dbb6173d6438cd8622630d2bcb)))))))
(br 115
(br 183
(br 172
(pk 8 23 0x25a6d6e95ec3d3b0b0c4c062f18b5fe97a327a11eb0fd08de05d981897d6c26bf719cd9bbc35a709006d234937acc3366ff5a0550f56539d026adb306ded1e8c93d2d17bc8fe5d77bfe97e8efe98d8779e53392bf9ca4c749e12760cad476533bd3380cad2f72807b326de47577cf9eaf111651ca1ab5d38d7b33a117a7659c6b36675f590ecf8d777278a73d65195e4f6b660606fa6ecab157b313749825ecef1ad542ed92141b2ad8cab6f0bcde99e7795525e43f2d74e652b)
(pk 9 27 0xc23a1d4ebd98ec8bae26e61d9bfc4d1be9f69b3ba27a9875bce856d8f2d26cc2ba5b32782aecdecee8d9947644fe7904fa5b3f6adb6d5747e1d07e15eb354c3f4893de617f630363ce19a59f7f967bb9844f0aad576836c3b95777b4d26c8a346c02d637e8c2b03395537e31ebe967c4f5b68e30ed5126b67eacc37627ff9870d8ab1b14cc2cd71977e386091f83f32b915b46f21555784129e7c80f9ce339498366d47e06edb63249b87e35c930db6bb9a46bda83f3a3b18c6c619262da85d4ea5e8c6d9b377875e4cb1429eab3e6cd5ea708eaf5d5de2ae45da71fd5e0db3e3a1f98dac7f5d3d60149d2d61ae4d7a32295eb95d23b2f8b8a61d02abf54c8af53828f8764ceecb5b54f58ac411faace6de1bce91dd5607239ae4e58cf9e9b3073133e4ded348acca702bd84f9c4df0d38d40332a1c1fd9e0e9eb9c363d767478f569917b72f84d2956f9366e746c76655cb558c03121b3566261d989ddc13adff2e41e958154c12263a06327c8fc53cbe5aaee69e32f))
(br 175
(pk 8 20 0x3d7ba45277b0c2f8dbc45b69f3bf7cf59322ed4e9d994c4fbd79e2d089b7d371ed73edbfc65ecdde7bd875ec4a28c8f48e5ec3f0beedbfd8e2f2a30f7e84ff61d1b92767b40a8e84874bc9b66ff1fa3bc209dd8673ef37f949d217ec45e9a73945347797b674bd4e507fb3fc7a9e6122edf48ffb1b045a76cc0a9693373a4dffb260ecb4e6a4ff8a7b70e2937ca5153e6f7d8be24e16cdca4f658a8c246da2df8a7e97fb1c0e7fa784bbc732dba71f3a46baec66ffdff136a2377eb9afcef7bd8ee8fc8170e9236d1b0cda11f25e17c536582889bd487f3dfbb9)
(br 189
(pk 8 19 0x14efb4537ae80dbc70ecb3a121fa6c64061f15a2809870a457dfbcd991cca1f1106d363f5dfd23bc82f6cdc23bb9874de8a6d98b7de7782987e90db2265bee3661fda9f3da61c824fa6f4eed82f9b627fed49770ad37f682877c47ec910efd21b7ef6d406ed877ec3e3b3d2ed90ea7491f777667ddfa3f4ed8187dccfb3b3d7b2e136ac27b40c3e7785e6d8a796618502f36d853ef5e013bc8a3b96e67d9ce3661ce6ca4d)
(br 207
(pk 9 28 0x76dbc3d3054df6019ac4ccb8453f13f2746a78bedcf2a995ffa6091dc19d1b0f9bee9e38704a4f193601bbf53268aff1291fa06feddbda925ff4bbc0832efdb3c3ed7bc643ae2abb538a325fbb87a9f184c3e27f01a484dfbde6f7fedd29e3643ba4955720353ed4c11fa1f61dcc2ed49146e353bec1b3cb9c19d872b0e7ed3c70eb50333d69b949f7e4901995db19c2608bdbe1f06d1b2924959f9227897b0087ddb37d59e21909296f8a321cbf5787e9cde62ab2e88fa9fec12fcac3a4c6f790f6e427c60d996be08df97f770f84b0ee36d5de2eeaa229226337284836bb2ef8a87a92bbf18aa3e28f1301526ccf69ea7c61ab5d9a8ff314afdea3cc525a8cb3899fcca3a3d55b8abb60dbff4552b37b0f93ebbba06d251b6127c8e22f7f8984269d27c1b65b783d3a23baed154c56f201924670948a4f433ef2e9587cbb491899aadbc4f98aedb37aaeee78708bbf541f8f7b5e19248e7798a67d53df74afcd87ddb35492e6ab6d5ebcef6f93df9354ef7bc3e7330916d51d64099649d5790f6e45ecd5c39de061a75492455989adf53becef8d85)
(pk 8 30 0x72b8cb393e28d5a03f68f5be60a9cbb3d34bda23c249e968ecde35bf87a5461da98df74018b7e2776841f9794b7c1df89ae49821db5c3d03da86dbda55d53c4874d80c7a3594b8d856cd1a90ee30f8fec6320a9396496f019aa7b3724b6af56847b64979254982df7329cc3ab5678924bdbc7da25faf9070e154de0a28cd75ccdd56e77f8980cf20117a29a1296ffbc3c76a5f934b57768ef6c39d2ffdadf4915aac362789ee6ef)))))
(br 107
(br 175
(pk 8 25 0xc2d309bbd6dbda494382a17388246b6677b9c9b95b311ef51de3ead388a5bbc2fbdb1b71b0979be17e9f151b32f7ff3c17b220db8d5a38f152f21d7efa8a19cb0fc9cccb08fd659f514bfd3379d159fe4385c3596c2bf38a6ee2a0d78b38ae90ecb0d4fc6fecba036134df456f173c2eff0538e1cd315848ebfc446bb8b2df6a45d9d1796dc979864ff924c26a4fb725680c66bf0bc4649de1d1a11619d8442977c5147f171f77c3f8ff7e772c99e0aa4849f58bcfa77ab6e40b549be2cf9e17b97ec57b5)
(br 183
(pk 8 25 0x2f1d2f5d7136f83e146b770fd2734d1c61d9e2e61e7359943d8a07e7af25ddc634651d130b31ade14d8767a6d0ee26d98884bfdbe3664f8ae8471ebc6eb8d142fd30c85dcf9688655930fcd2f22af0bc41515be7637bc5ac0ff8c44bd1337bc6e4017893c2f6ceccc33710e1dbf6ec2f0d6ccef06ccfe8b949e8bce612ab9ee362fff78f797989942e22d9b7d96ff2b37d740ad1305c65e729d5f996bb2d01576ef3b0bf9e78b5bfc92c4df4920b2cc5a6022b4518b28c4d155978eb9cab6099aca78ecc8e8ac24f196fdca1d82e5876ec3b9217b8efa32ed57be61ff0a371ddc6c24f7283f74249bb90d7edf3293797f33eff34ee8ded63cb9dcf7f9319f8acab9ad)
(br 126
(pk 6 17 0x1a2f26f135e226bc94bde6f267793c68c956ed47999e4d8bcbdab43f5526c345c4fd99efbf3fc149eda8894b137ca525971468eaafc3f06fec2f71)
(br 199
(pk 9 32 0x1542cc687e5aa2cded311133a0117e875d7f90dfc3ae629819c7872910e9f2efff4e3684bb0a2aef8bc456ce584ee5c61be20d874b32e79dcf2ac8957d93e848f30a0eed32922dbc026f6fd20bbb47f431fdcc2cc0e48e326b917b83ba49543b733c8d7b53da5980d823c8bc9f9d65fa2fde21cda886aaba8b2987406fded342df61c9e3331558bce67a26cc6fd76d9881057bdfec38bdbeef32dce313a6a7a8f2daa2c761f85dcf5c8c49e8749658d72788157c3f6775f8ed370bb9eb929b66bb4965a184f0826f25fc66d7bb5141213ed97fae9cdf79a054bdef175e86af9f64c6cb6a446cb109dcf89a6c2b94524afcc5fe4faebeb7bc47bbb5e226a2d0a617e359e59e6514a4ff4599c784e33676a130349f6877f8b287409a4aaf184bc837c5cf1114868d514e6cade5f82a5ffd967fa8bd365db13293def087bf433dd5)
(pk 9 28 0x6513773a7c62e734e17167c4cc37ebfcd3921d5c899fc282f8150d7ebc925db7e4031e9760a8a269286bd8e31b354bd8087572c2434dc7bed17b0284faf7867f923fb88f46a766edea3ca7988c66ede52ce35f309bc7bef10d76d997b19b09d5fa5ed72f69c4a5967e416b66fb07ecd73cd2f68059dc667bc662df13e92c10750c4d31354cf7fb5c65b8805be2f3055f1e45e12afafd7b5ce435ed25fe8d86c57c4c14beacd54530596df6d4e219e4f778349fdbda6735d2985d6787acb37ae8ecf264ba00e6bda795685ca77234b5c0ef0aef6a343d6274cb59c1e9dfb10e25ef453ecc66e619277bfefc3c81b1e9cd5f116650c1db498b885c23728738cbc430a135238ef89fed9d559df361e486516833bde6a9b2e54f87ba621b585d74a4c4de29651c6be73dc8bd809aae7926a9317b27f8a9d34f0aac05d51a9bcc4e26082f733d35c1b3cabf3713ddf871ed1964fbf90c5d786cc5726addbd5c7b57dafd3b61e54ddb5df6afb450d081c261dd219cefcbf06c6cafd4f90d735a342b389f36a43925e1cb2434e6addaf38f2552635ded6510e1a60b7dea555dd7c5ed7ebecca6093e57efcd799e29fbce88aaceff1)))))
(br 95
(br 121
(pk 9 31 0x3457e0cf0ef110ca6938ecfeec9679b79bae6ae59363b1a1e8fc4de8acfbf4932e50dbd307edf49120dbc31f0690d943cdfcf5c46501aec4c76bf219acfe4f004767f11e475c87f2d274d846712de6fb66cbe1fa0812760cac16f2774dab44093c1d8d7439a09a5bd78cd12068b7f90b3b92efcad37bc123e23d8e3d693de0d177b59ead1ee9a9aff20cd97346a4f131940c47bae0d7f1025e9048ec745e15319866fe713179986d1923fae7d4dedd972c549691f2fa4ec7379723325b873630ee49a4f32c4f5ce1afd6b1fce9deb441549d8e4fe72b46f6ba685cef4d6ebf4b1d4dff1f47d8453df24edf6391cc3e184bae6b5362c59e3dc32391665854b0fe98d5de9aaf1d13597b0f8bd5f616f930decb5ced65ecfae3304f5d11a1879be9239277d14c8f2d359aa349e4db7ba2298935576b9f33449e1ade6a9c6599f4b3c9030a3b2a67d496f5db27c8eeb87d85cacd38a6d16323b1eb4c064109638981232a6df1457d2d738491d154cd537e88968fe48a6bd638a66465a68649a9)
(br 91
(pk 9 38 0x46f422bc46fc3e2054b45b9c7a2fbd098aecc3a73223c1f4711df5fec724a2f0e3f8296a20587ba61e6c281075a4e69eb9d705135cab3f7a3f87ceb647052d447a8f3d622e5cb32c449f7b40ce4d102a5826a7c7dcaec88f3b06ebfa5eae32792899fc0ede94cfa34818811f2aa4982ad6586aeb78691a4305539eb11e4753574e3195dbb9fc22de24111f0c850147f0e12ffd983f489a2faa7df028348773a4bfc0e1de5916f5ac2282079e1de84c9bcd6a757c827c912bc5c1f2fcc88f72a3af1d9289a9a3d75c826f23a2c25bf1402a3eb3c32f30320b2c88bd8ecd00c6a9a79dd61c24af75c47a28fc22d9df0c5eff6cc66df1d99fb0c85d4d3e96adf65f299ad147643e151d97a5aae9bcdecfef5e34479749a960b9f6fea6b7cfa93b2fa49f664a61a15fe619bd779516129bf108220597cd7193790d249516443ea40894dd71f6f71ab45eb3c3791566331a2a30de462c227d075a4e7f3f22d8054d61dd70fc6f1a877cd7b4d56c0b2fb8d5f69a9a8777b4d7e52185c6db445324edeeb9fd17e2ba166063791e11066a6cee43e88447d4d5d56b4d49a276fb65)
(br 81
(pk 8 28 0x3f9e8d603ff31ff2cc5b97dbe3305dbe336b1f1adccf40add30fb23b221113c7c4cf58b666dcb5ae55ab3dd91d9cd7a11336f493beeb88f4b4b9ba35bf83e656b84589054d6f0f78c0ce1b78917e533d1daeacf32849f3a6329bd3640c69ca3dfb07a6b53197d86b4e282c0b2b358e3b5d2eef5d77af6f95e9ad8d37c17f0cd5cb3ad9927b9417120d6f14dbead7d8c9ebcca731a125ec506fbc659cca66426e432ad6f93dca6b5d3783595fe5efcbe6d424647fc41d990c9acde696f84868f83e82e311ef1459b)
(br 71
(pk 7 27 0xde3e5e8d5e7d292d3526bbbb4d201fe1993dcb57683eb926833a64c92f36229d1e5ca6d1c29cbe24090ad334bb6269f48e0b4d7ce2e414f5be6b7f2e7354d1ae4e03edea54b618b6ca0fc671c6f49a9a0337a8f3109668b66b328d0e786618566b9d47a9abadf35a2d274d91d8e5ca9f88a6b90d17)
(pk 9 34 0x22c8671136889a12221f72a6da60a523c5367ad16fe22d30f80d15caff27994d0948678bc4327aa22d0770734e499603b2ae81489adca5d83f7e0727bfcc527c43d0302a90289ba611059be9064f465520a29ad27b7c13479c57e497499482bf0334628147dcc11ee47ffb29bc4f433cb9e50d4975cd6222e79744f96f93d478483629e20a3e6f74c333603818d35d9687ea76a0bcf5245193dca65850902e9a2868984f7dd2229369ae446e927fc1f3982a91249a06943df788f738b664c175d277fb94d6c75342ef1299cb24bf1a3653ce60da3c1f1ebe575be69c508b4c982f8374d75e24f456fcd84d2d6f02819aadaa91977eca0507d67e9a9a1f85de27c8d95372ae82a364684498477c3d8a6f25a738552130338dfea706b8b2af6689244c2a9d9a5cb7b169b54338817ec7da9071d082be20d3588e14d56f01e8f01c9e7a61dd01ebe21b55c72c8a52ca01becc33dbf32c65528adf57dfe388572815a7762ed95bcbff137c98b3c95ec32ba2601a9d76fd2d1f23d51e0378dcb4ccb8a118b7f996a52a7cdb)))))
(br 223
(pk 0 0 0x0)
(br 87
(br 175
(pk 8 23 0x64bca6e52bd754eff1373d72538cba729e4e6d51b7de7868599da4bb6447c6580fca3e2ef6847c43f07dbd360bc8925be193d3b37bcdd761cc3e16f4562eee72c2cc7cc3cf53997e2142fc3eaf27d764f038c09a13d7963bf7d16030fc4dfe9314698f83f870ba2ae449cae781693156546561593e2f0917051153b2c17d97720fffc7e70a909a8f27b7cc1ddfac5194973ca3f3fe27c2a6ef330f3c24347fe2af1fb)
(br 183
(pk 8 27 0xcd11fb561ae91d7e4f6cdca6f2ae5b1c2f3173bfcef558d74e5798e7af10db3b223c4896c1aa78a1786f5c2249d55258775cdead71f3c22d995547a08f8ac77a366f2abfdaa3fa96938fb7dd92bc93f3c8206bdae11f7af6fb454d3bd0ef961adfd36416f9d6e2822ef61cecad2b4b43b11f10a308c8ec8905142f0dd30ce1d7403c540565b45ef1343b8b67cbb2e7bbc02e318b7a6caaf115b0ec21a5fc51730b4d87194b5742e7f451d89028225ea7639e9f2a3c26e46f0f5338762a94fcf6a8043e3b8b7e456f07ee72c55938ef2f7398bfd870965)
(br 215
(pk 9 29 0x5a223eb2acd7848737e597eb553eff32d3c4f9c4bb4a7267c2aa192381c9f53197abca0d9230e5f18f83e0776d5ae3450d1738ee5a276cbcbcf54b43bb9fb2266f49229d88dea917fb1c9e61c0c1963a9baaff3580f085ec24f6227b1c5c2f0b94cdeff6398ae47ce91fe4a5a26bde6adc81e6707b96b9349de3b535fe62e77b49eed89e45c4c38db411964feabdabf52d688ed24dedcb9c4c8638a085f9e140fe176caa6f07fa5fe62035cb1dc6321b7e051122a3958148e4161db30fc2e8ab91203de7c5c20faa9bcd097e8707deb1bee4ef22d35c62f0901b0eca5695b2d76c7168cd6ff23bae56f5728ad2b7bd479572da24cf241a73da7877bc3e205963212e729bfc3f5c9ab2d32f187121eabfd25ef1376d47b445f0ad2504cb73cc711f9e6b7bcadce61d0428ab0887e12cb32960515d77febb6829f07520bdfc4f9c40e322db087ea44d6687b725c85091ace234b9bffb)
(br 201
(pk 6 19 0x34debaa33317f93ccbd26a83da593ef78f915584471cbb934c0dca6afd699eacd15a226bf49ebb7998bfcca11a75b60e3781f03bc573d26fcb49d8e32121a9b558eefc2f43)
(br 207
(pk 9 27 0x32c4352df179e8486a6c3e1050ee176f5484b357ef173c5cc3b982070cb7fb2d352debc33ef355484fd9aaf7b7abf0301caada8f80996656f3ec0ee24532d481c06fb6f8500615db305726f68802a407bf921885166a5b9c7a9b5ca2b45ef6a9c4711667aa37157bdaae3bb15bc54ebf3280aa7f2c0a05229b328ade28aab1b3f853ec8b7ca6edb1ca4bb338566bd30fccb171fc6849bcf3004ffaacb37990ade35665c532d863e08ea8bca5966b45b88a44c9eff6890ded6f87e8a2bf2cd66add148bbef9e044a667d54dbb611c3166076f5d90324e638f9ab14de1701848cdf869eaf3cd617788815fbb6fb268441fe790e6f0194b7d94268e3d515cce17166eca2b7a17e5c9c229130fc8e8d86647cb2e899918f15009aa521f81bd78060e4114f28a6d617c90affc3f9cb134029b43bb0c5e471499b90c4fd610d7543f26c0d961af346c3eecb34fe32c35c8b87a33e223b79a6d534c99fc48decb87)
(pk 7 20 0xa4be66dd19279bf2da68a33e5e4c3452d605030177a0173bfc8ee4115c902ef81482aa6d576bb93e920327a282e22a462cd3fa9ddda3d45619bd720205699313fe2f7ea8aa4f5666b7fbcc4da1eecdac93ed04d5f12fd1bd57de86789bc2515beca7d864d51a0a93c6aab45bae03699bd0e3b46d76ff37e0ad250ee9b527f77690def73954ca6f4530df982bf45207cf))))))
(br 175
(pk 8 26 0xb3c6ccbcdf6fb66fa4f8fb8e06ba44a7d1a494f4be786990bfae3677f9606beb45cabf71b463321d96df7f9da2cde17b663d459aee55faea6d8ea72bdbd534a66f1f85f89b4eff516914e3bd29c2917ebce913b9fc36c9af791133781ccb8a111abf415f44d8edb57d38efa494e0526a7c7cc38466cd776515d765f6cc3937db05497b5bd59e4715189a7f45120d131719f0997a2c28f46647a97cdcda9db957ef321d97f62b0bdb37d0b95fe9b45b6a1f1bdd3a9)
(br 183
(pk 8 31 0x32c7d60b8fa6bbb7d7e73c8e3d4cedfcb32ff24b58bfcbeb8d26e99eb75d97dfe205becb6ccd6ec9d9969dc3b65d2cc3e53c6e956ec95eebae8047e3591e65b1cd7db51e53e8c8231c2b95e2a6afd47aebb6ff3168c0314c76f3fd7e26e5379a482e39b06890d66fcb1bf0da30fc6a87796c3ed4cb7faf7b4634cb4d805757ef57bc3f68cc9960bcf1aa5eeb60d49530ef7c128e019ac9e2af28d37e5dcb30e360a4ee239bc477eb9b63bf899d1d243556edcdc9b1020e00a09cf39e2f03268924d039d911f0c3205a61f9149a14ac190a0165bc45c378ec885dd707c374675b7151797e178ff3c82c3bfd94e3668fecd1bd8e011a9b6cc6fdf3fd06a38c3851f89a06bf78bdecb0fa2b466579)
(pk 9 34 0x4db79055a34aaffe96cc4086ba32b298ca93df8661f3ce7ccf0fc0d52d522104af7c2b9273dfc2461f0c0e99dcaa3cde3b5d0d15e5847c41c66d4d20a4bb66f1929b0c5fd2a586bc424fe0fc88b80352020fe287a94ce2bb314dea848990444dec22cb52ce20aa3c8253450d09ba7bf7c8e4ce026dda40bfce7a9e9491b63e1870a56e5848ad4b0fcd52211af907a4f6d3bfc78e5abe22d6df49388ec9a07ea466cb45b299602b2dd7f7b940265868fc1bdb7f84936fe1f32dbc83d2156928b2d429aae2473783549abedc389a41030cd5988f20bae8b6cdfeca0599e8a3b791963e74b9e4332070b8addb3cdf82f32cb6f8ada6523bfb0a43432143fd5038551ea9126f7a73d046699fb4529f7c438ce58568a22fb17005f67f728ecd6bf5ce2b4511cee0592619fc341596f21ad48f234fe0745a3c28b574ca2df8cbf7bedb545881009bc246525febf35a8f68d3679f11bd9449137886990b84905f6e51da6e24995dc9f354688f72fb4c17fafd08fd2556d6be6f3941ccb8a6b3ed94fbbf19414fef24dd1))))))))))
(br 177
(br 111
(br 126
(pk 8 29 0x253349937aad2bf1be3613472fcf5252a1079ffe4a14c1e39bec6139ad897af14d6969d711e6cde2dafc83c73bc336b1a9672b65a35b8d0e35f618f544cdec40a44520d57e58af2098c5b651d9860a9502a629511cd29bae41a96cd8e4f3aede6fc506e595f256393f9cdf3d7f85924afef9ae7d03b9cc466ad238f4877f9fcc6221de3979146ac56cb66cb21d2d37834d495ce3d8bdc6331f8699b319fe1476413e9aa3b390e50e419e9aa198d621c899258ba8725e053f75e9f611faa3c463b19ef8476f7f0df375f79)
(br 180
(br 102
(pk 8 20 0x3d8cf791fa1d6f05398e7143cc939310f9ea0a9ae95aa051ef7c6f4b45b051d4c87c19fce73f1f983e6baee074a9bed26a256f8cd24d2350c853c978e61d6f25134c4b38bcd5794a90709362ce14a9045b59e44bf7197b12576857e5a9f2f64b4fd0a4b575bc0a0e6f4f61ca52cfa3c0fcb645a2abe46b2d994654dc507a19b8361520eaa9eb36055911aec9bbf0f6bbfb3ec1cf5d51c80e3e73b10f6bb3d5ae233d6fd3ac0e05fb284f5391bd89a80eafa51280e6a32f52f0b)
(pk 9 26 0x18e3d87b0b1483afc3fbfe95e64b4b2d505314966afd14df0b4f01548f6cd7d904b3ce253ad81614325b453a0581c5ed527c7b3504bd708bf3513bfa93dbcba0393c4a5e3dd68332f1f8a79c4f92757184b167594d23395e3500e37798d44f73e5f01cbda36a8a708a4f61ca561858f279b9d867793e3d858a5549ee302c2d9e2f62f669e4480b9b0175f3a57c7c241bb125149a877cdbe54351ec83e731ebe396f9065e73993e4f273dcb09ce4d090fccd17e1a39247aa5091d4d8e524b2bb8c428f63571990f66fa58a45c713dce3db8cf94a84b1cc1968c12097b792b576e3256a8d4ea62f357dbcbbdcbf838d4d734bfdea332f6bf375ed461bb464ae757cc760bccd52f31cf6134942fd194e103f5dc9ea6cf07c4a5ebb86a9f0dda8c7b57f7c1bb7c7b3041519e681ba973dc95f051c8d58e0fc35d56f6f83f3d9be1d0759f9a1bf7f0c5e61e10bd28591))
(br 114
(pk 8 21 0x7485aec27df77665f99a8bb9aecc24bf0abfce90d293eb1cb109b8e21dfc5e1ec5e66398df33fb66472e5823d06dd9ae1ca52e7d5fe7f92d7c661e97a48afb59fd25be6337f92a9e702cf3bf7fb54669e6a85e642f4af30bfa4e96085f725785e3df5e7f9725f6786b43be42fbb8c192cb07c68968d208872da2c8b59134bd6125a3f49f0a84695fe312f1cc73242cf36abd472693e4d6337fa841769e83e73c23dbcc5b254f3fce71e95e60ae81c7b96a54396b25be6c24aa5b221c0fb08cea905479286bffd25205b587a663bdf)
(pk 9 31 0xa79dcfcd9a738555a5791cbd96b0c79aecc79cbd0be6ca4b04ca39bf9e60b1e93cbd49bb8f5e7055a41df357f0b1d96f5e508ca0b63ba49e072fba396a924d0977d2fb090590e756fb2cf61d2c989be326c8f679297381d599ac7fcb5c999a8a459afd343d907e6e8b48e1ed3dd2b3cea5eb5472439422f957186b9686e650549f1d446f33a41eb499f765d622f2c80752c33fb344d51ec23f6be32ef88a0cff50aef0b61f1a8fd29508e63d472eba4aed1425cc6bcf7e739944b54b5f19be521f7181cef7a8bc74c4cc7d65265d51a0d26ba6d8235e6e35f8f49b3d836e8ca626ac70cc1bbef30cf5479af8337f1f2382c6515f59d080b1aaf8ca2b1c1cd54f6f1a139cf4871c875af9f5ed27c1b3bdc6350be2a32f49ed98e82af535c7ae97ebbf7f9fe5ecb6fa5))))
(br 107
(pk 9 28 0x6ae15fed4de597f81f229e27c5c436939d84db0d4cc0a4c17451bfcdcec279991c94b98d2bdb9c157dab572c135c5ed48d3f326336cc5ef545ec5ceaff3127f18df5f354bdb2c63377f9e4667a1d1a8d2720dbfcbdabe77978266501815d5179aa7a4f0b9d14cddfe4dd8abf870f21d6533378c20a59349d22ff133bf7c6b17958f61271d3d3cd49d5b35da4f39bc2e1ab286ac425fe0d207e6fb5cbfca78dbe0d333fcd6e35f989e44d75c6a332b39cd2355f93e2ad698bfc564cdf21c6abf0fb8c8e9e13cd71252ad6cc8acacb1950e32fd9de6b1eae4f615857be5e461e9be355e468bc5eddec2bf4be0de349073a68ee786a3d8f4579638f4cc85edf3127db637b8ccc62e31739c7f331f0c80d9defe7ca5a6f1d6d4b3994563dea9ab3ac8927fc7f1115b9ee82ed611b97d05fce753eafdc67780ce70997e99a63e3ec980cfa0d9de12ff8a0d533ed3cbf73a1c2f170bee4687667fef8ff438062307d3cbc2fb900c69f6a47cbe910bf2c7789999f6119795a5)
(br 91
(br 175
(pk 7 18 0x4dce2789ff89e7a74d6b8d762efa4f6028d0bb9e1ee6e524f6cdd6ed7c99f5151b1a889bc9e3b2b3eefca7739d4a4e44f17fd3cfe657de61a17178ac7252873ff7c2b179748e59bebf332ec43ef9db52d3137a8225ffee303)
(br 183
(pk 7 30 0x6cb4a9cea355537b8aadb0baeed99d52487219acb2f69823d6d4cd7e6d58ed3bb37fa4593048dc63c9edfee7034f64719d6835be2f11a4a29d4b260b8cf233623c817bead2b3b23549ef6a6e60ba4b216438546c81b9e3480f0cfead7188f07d941fcb32e283596928a953fbc9d0815866c0b29aa24168a0de491c445659d32ee7f619939)
(br 191
(pk 8 20 0x2be9bb8fe3fb48183e3d3329e2c8a694be76cbb95b58d22f6846b19b077dc617839cf1e8af9cb6cd29e08fafa9cde3301964e64f1eb8c76bf6230ffe4c597dafc5fa6352ca919165bc0373e185cea1e80d4ed27f196be21d5f6b06ef8453ce7beeb479e30d5cee306b9df8a4ba5d6961f391e1fc89955f56b8c6f6a514243a5fa99976df7a605474a46a5956b7c9f9845becb3c82cd3328d0cb875209927b)
(br 95
(pk 8 21 0x431e8873f4537f1345e4f04361b65c7aa660f83996de0f83eded3650b865d36f49e350b450359cd397fe67e89a3b3a135cc524caf68bf9c33f60894e662f25f3f49f4a982f6a481c0c0afb23c0761dd1aefb38f5548deca5a94cde0a166ae584b6a47459d0bec0b02d17d91b2557f993100e487cca1a84fcdbc278540e7a81ed42f42e9a44f5e0a232a2082bb27f23ab406cb02feee9d98a15e2596410545995152af26190daac7131178657ac94f5f357da0dde865fc265e37b5fbafb32a2e99f60a4794e6b8e5ed6a9c64d8e5932fec651c81c3e4f80daa44addf4da9e9)
(pk 9 27 0x2ee19493028d0b7191c1af2030f88f06b35946932a2d4ede5d321a44bf82ea9ae3d03bd413e63f4fe4eeba3d869bc8e9b29418a79e0945a491ca5747dbd06b2e9849f4dbe17378dcb00da657c99b03aa922f65807be05b2f34bba346c26ff4707eca296f2b0254ede2b0b8c934320592cb1589e8e6a8d38a979a606130aeb548ed9585be79d7cb7643f1fcca2869c9cecb39c7f592f293a847cccb1a6a934592692071f7f864d6ed84ab57e835d0670c7bfb14d1c0a066f35425768b41b46baf36fbae6f1922c16ebb1ca6579fe0683938811f1e7a66f313e5eaff27b7d2ababd29608122fb41c9c9a69c5089bc4d942fcb025aa4d69888d07ea46a86858883965fd53554f364ee3f4ffaedbaea473f2e29cf9514b29bc53f62f2be97304ff521dfcca26923d988ac1f523d33)))))
(br 95
(br 121
(pk 7 27 0x3cc68266f1a1520b2c155f0342a6f1d9f57eff6a94ecada80a1535658c85a288f291764c27aa06e1460f18172be67d0e7d41b5a3070f4c6503305dda579882d6582b9d4b1cabe26cfd21dd752e5a1f4ce34c18d4aa288fcd3a53c1a5e00614ca950fa0c6b0c824f1c8bd96af94c47b4dfc036de34faf55dbfc9e2f316d77c43887df7184d3c5e52d37399996f33d)
(pk 9 28 0x1282dd955b31d9ae257515ad74e05d529cbb6a9303218d67ae3279d2e749621d8769524bc4f56e580bc72387e27ee87a65fe3b01a28bc1a85933138f54f36f0ea4d288b6d6edc89506473821f192988f5c935860d6534f2c390736c01ea94889fc0ee77157af1e989986a36c6632b79fcc40533da94e977cd305be976e75d490b3ab0c870f8cb2cf5e34de197f2c8693d0dd7e6fd30a79ee42fe634fceb463fe114f1cfe6944c35cb35398a4978fe3d25df32da7c60350e5d0b35c2e65133484c1ce74be64f7f9a80aa5332304d481ba7066b1bc951341d95be4f34cf495fe66b2d364ade88f1903194b60d72d0d1b227d675db55eb364c95aed3d64b76a533e84c0e7981a4b66ffe704ce5ae7991b2caed4188c35a48b36aa5b65bd80e26134af7b3eb6ac7359bc1b2aff45934a694d2aca01c8cfd7d23901f6ad5a3cf33d13e6501b54fac42ccb738984995fc6997a380e620d098553f48f5c67d6d5166f618c9fca4662f87))
(br 175
(pk 7 21 0xe701a293c2eb95f8d44cff2302b3bbab8c4f7fa1cf552bb34d7e26727f88c1c1a030547b539deb908cf7cc224f0dcb3fd76dabcd1424ea52cb7d8f623df04cbcde22cb453bd7e532386bbe3971959fee71333)
(br 191
(pk 6 19 0xf6226514a7cb2471977c8db48ec6fa9e79debf177cc337ff6718d27b265d1332dc8258f2405a5781caa6527c674e6f13090be3b6cd8e3e176ff844d9718981c9f19b662b622f)
(br 183
(pk 6 18 0x9edf43b912ec0dc67ca0dde8a2b39c19e16dde1f0a16348347c6467871acf6055d9ff4c0cf61dc63fcf022723e3dbf38e8f13c5e62bb56afda67549c66e373bfd870965)
(pk 9 29 0xd535466bf1493e870fc4574ac4c26de4b4dfea52cdfe60e5490cdef35fc97f84fad14ac9a7ea6f5dbfc64d58db9c66fb3d0e4391a7f32ae444243ef3355be8f196657d949c838ca453913c4cd54f81c2639475221c0f7e1cc93ec873221cf4f635bcc062ed6a86787b3d296561edaa4cf30acf5fe417db9dc54d5557af59087d57ab1172ef2f0a6a807cf05a49141b8c0e2b43b8c83fa69b7e41f20ef459b9091deca111589ed31fcb1f906785f134759049f1f6f5362b3281c2524bc0371b7a5da194c4f7cc59297aa1766416e797ab96f40b2b698afcb0a17c5e414f84fb7b292417ce360161f4fa6720816af13ed6da85c99cc8815c9fc29becacb5810e492231ba3c32889bc7a3e0fea81d362bbf23646db52c08eef6ec81d3e9bed94833a69b1e98a542ee77983f49f24ea8552dc63574fe1c85cac2b19df1bf2c8ee784da6492b0542ba70acf5ce4d83bfd481f52cb8701fecad6f93c3771a0d757e3ec2c999644bbcf3aed256b4c4dce412a8e5c6438fd51e1293bed9473dd8bb692656abd4e4ddea8c13ad0738fcc4f39527be9))))))))
(br 172
(br 126
(pk 9 26 0xa12b80a855d84519de0cef23f5735c8eba20f3f0e3bfe842b907a66783f10af7fe1a7ffbcff3985a3b3798c5985988e23ffc9033bfa6f672bbc667ac6a4f35d33c7b4cf8f3fd8f10ebe4fb0e890635ca3284ef4a105a5f4522ced0b3416bc4535ab3c5b3fe2a670bdffabbfc8a14a6f0d230b26961d5dfe2b70f8479f13fc8459efd0427f4d2f1c390d7ea67954c54f5b985daf692fab533c16bc482f7bfca3b87f91f0e551fffc889f2ae1bbb67f96308e14cfaf9872f78f1a4b38e9d57afff0a3431a9ae4f3a56457474cf5fa19c78a1b7b1542bff8bde3dd299e519bdca5928b47b1ab55de4ebdaabf486cf8d43739e88211bf3ead691197b0dc8efb3613d5577198d75768b1e5097b2557d25ca750dedb0e60bb18848c6bff828f6d530e8846b229af8c63459c78355fec748514b5c22939d4d72102bc96711df43fc28fca55cf90d0c7160acdd102a4949f59a7910b48371e5d0b2f)
(br 114
(br 158
(pk 7 21 0x421d3a43efa1aab9d3a23a64b04288c67c51f49f22bd66c23bdfd1829e3bf8105f95ed15e48cfc92308d6dafd4f8d432210550b452d5ba5fe336888c6ed2aefd12ace012a93e6094277851f026921965ae3489f9f2c9de7b495ae2392ff897471e5598c42321f3088fa451eb3d8d283e69357449465cc4b8ff1)
(br 118
(pk 7 17 0x1746aff8e8955e3e6a886fe886d7321bcd58f8d8968f2db27be9848c63c14cb51b0432927b13f4d0cc9d4d4f8e9045b4d9367fa557bd49dcc7ddc92b24dbe8d7231ec84570f736c78b6c35f)
(pk 9 26 0x1eb798d497d33d8f688b93e1d927af49ff21e7ccf91877e7c8699f5f0773e1dd51f0e8d53549d55c774ebc3f05c2b1e5eace5d238f58b875fe866599f5a29455984bd3bcfeabe28c373fdff11b44879fd461cf7f8be7da8c93ea8748c2f62e6f4a16617af8646f67936012537a90b3aa87455d478f1f4d4afccf02a90747dbc464a34307fc190ba5f0caf4fe87e0bb7864690c92c79bc86e22d551d0f3f3e1aaee2321b8efe6729faf3f3af05ccd1f07eb3b9f1a645e90937cf59e5a4d99f66be82d4ce4dea311e8cf7b3442c79ec0a194a432c88cf3c7a75ed46193dfd837691f34fe0d57f88d463e242b8f81f5d6fcd0e9b61df79abfe0308494fb8f0844a1fcd63ccd7d3364bded18d936669091da21437b5416aa8e8291b4a2e0be66b5516416896b1b1b7678d7011ec1fa5a90aeb3433119dfcca8b2ee14cd4d8ff882e1f2534b45fe0aa40a4d83387cd2cf98f030b9ed4fe6896cf07dfd3c50ca708e60a3a5763c97ec1095da2aa1f497c864ad163e6c02c6528b1dbb61f3eee87fa34f)))
(br 96
(pk 9 27 0x577fb9e2320867da119e2875485e6f211ffec7ae7f19c21d1e036f45d6dbfc28a3284146f5e94c0adb7b4ab2eee97286e16be254f2beb243155f4aff9896e3cc7ffc90d52d68bccc7a3a9b8ce1092d1e05197d86f8804f7b782e7b0f60b3e8459c94821bef5732b1e2cc07ea8ee08ea4d43532a814510b813fdfc47a3c3447a682e86e511ddfff665939a40b897ec327f2ff55b6f69f78ce27792938aa2f3abb88e5ef447dad7ac8db19c4731f271a8cc69360a9429ed139e57f789dc2c4f13e4a230b25b5a938a319ff9240c354d42d5e1affc477703ffef31991d777d6fe96b613bbd7478cab55f7a8c619f505b455f37cd936fe381ffa68689e3734893bb47f4f037c4c6650fb9e52460f88dd2b23055c162a8bbded1558d478957a5edd508c6b361adfa4f87ff1778212f093fa74854f54f2b82f6db95284686328d2ae2163cf6d7)
(br 102
(pk 9 25 0xe8467b3da95e249c795c29cd8f3049f1a5decf8c0bda57c750c5e5686efa349192823cfe88d207da5f459fda99efb68cd469acd2f8fa23bb8144770b4919925e4173210d5cdb1194d4a3ce3c6a197ab99363e7db1f5a15ebe0b4963daa73118d43ed3bd05763f3e1bd7c5e09d531fe2fb1d15fdeac8d2462ce663525167093492fab5e2e6fe834abab4f26d84ba5a22f7d836d0fc58f256b8ef6a8ebe8533cc6433eb44d71f465e435d18cca468ef6488c0dd5a32ae337a88cf65ad82a507deff112f9e324f934ab4ad7d7ae3d6a4d8c87b8a3f447f51a47d0eb7bf13543e3af10a014ef8b0efc83a16670e9a89bf532749ede46f99e05192f0e8f61f0e850b0e82c7b197bcef9381dafa36ae93b0e470fa08a3cf420ac3a93da0b4a1ec6a325b7e22f00c29294e13082d36e60fd9395d770ab57da533d5dfc94a5a1df12539abc1eebd771d9b2c9835f3e8d3e235284ef1f6678f62f1ae9459c4a753649cc08f6afadb3279bd525cf1e35cd2ec90d147b2939fdaf433ede46ad1555dafa4319b7a21d7d8f65)
(pk 7 18 0x2510b4becf24a6848b5985199959f5c137716da5170fa78c9777f9a55fad029cfcc172505c2994f2570fcde6a3485f46231255b99285c3ef5b3e9de570fdcf27c17b6c862a8ef577d85084d4f1652f)))))
(br 170
(br 102
(br 73
(pk 7 20 0x2fd038bf54956bb405afac95da7459c797433b54165cdfebd6fc0b2aa1ba4bb9de435580557bed71df8f663dcc43f52ee7de7cc41c590921df995f63048c1cef1ec23553173aac151af49d72bcc60a795359855aed6ab9d76bb965d3a234fec3e2be11cd855ed12d5e2c798e8c2ce14123bc639a18d73209f6afcc4bf67c1c3ac7f8c9)
(pk 9 26 0x3c40ec78c4aaea2aaced1a75e1ece7f61d2274e1ca4e90dc4837684bff508c435fb44b3f63ae33bcc45dd65a14ebcd10b18ab3e91940b23346e65b7f62bfceae566749b88cae3a752f6f55fadb62d2ebcef7faaa119fd5f82eb22adadbd488467ac236843559313bdc7c45ab021de86bf0cf1a948f6c38b22c9677fa3592f95d8f1466a21a908d8225f3d9a11578dd211d66b02151d421ba9df33c15160559942aa7a80fa3e90ee1c581c7e7c6918f39ceab245f859d333daabbbd41d4b7bda2015dfecfb8a1f7fe9e4ab5517b74becf63049556dddebef6256ee6ed0f639fd9155ea41677e55925dd561f4932b34f25dcef899fc795f569e5e20df2f96721d7e6bd44989e27f59f0a8d66a2968f1b6420e13ca4e0df9af78c843555fbd4f6227be54d6ae611f0f645d50b364de880b9b73328555edaaed965d915dbc3d91b0e73294cf631770dd4b4dc5b209cc3e0a99ccaabe25fe3c0e669a2f7839d9c26a8f9a214c601dbc6aca39c522b0e3d4d2b311bc8bf5e4ca75f12ee0a90fdece99a5d2b9cd7695190516d4b0b7bd772efe231f2b15d9534a7ec57de28a1f191139b1e3c85039e20b99e63efcec90d4b2bb037f1284d92ebc0e237fa7562bd))
(pk 9 26 0x71844eac9d48cd18eb8ebe0d3e246d10d7a4e3afb9e023d80a66bd6fe57559cc12b3ae888c71ee7c901487fad06fb738d5c0acf0543f0eaa9ac6b75cf83faeba135b3e0a5eb0f34de227596803770f656b4a9075d49b527d954032aa69028a7da90e840911ed8f47734875fc11cbed71fc40e8c5968829fc8bf7cf0eef6ee111f8fe6152aed075a28544a9d83155c6350fca138f44d2cf86b66ba964df3dbdc30a66c615347dd0e88b9e29212c86b6735fb0c153faeabcc78c558f3addc48fe225dd5ee363da36187edeb9f2407255d4bf35689dee3625d938b81b838de1b2452d7d9888cef41975e0e1d03e9738c43b74d621610d48875061571ddceb2a58f62541d36c3bae17255723f738f6790f6642acd9cc573db9d4b612770fdd05caf916b06a757b2e9cd365a90a900f2ac22110cc1a589a192555c3e4428f292593101e3c2abecc587095d305647b2be186aea1603707037e906eb203c99386ad085ba2d3a967375e1bcd4141567d4d34644fe956b11b22e7b3c6f0596804f58f6bbb8d8fd3))
(br 169
(br 198
(pk 9 25 0x2848651b8ee7acbaf7adba852519427521bc564fa1a589a2cc9c3aaba6e2cfffef5d80ab439f0b2157bd86eef15cb3f6e3165ca52c42259010ae86743acdc33dc677bdac7aedf8c47793eb2cfe88ef7b5289f08b2ceed8964f692ff8298f7d0d5b169a28605e7c7b17b7b542e7c93da4dcc72a21615fa7feac8e9bd92f9376d87c57e3788592495abdd5fb45ec2bde7537b088f81b56bbb8d3f8f1eb8f4dcbdf769ed2f77e60860bab8c371d5657eef14260a4e8aa843292b108b311fc57e59091eb92d13ff1cff114978afda241f29671e5f90c4461ff0a7412fa1d5bdd781ab3ba8ef2ab0452129523a49822b859ec5768afcef15bdbc60fcef4a106fcea7154325fb1eb19f1aff4aa77820abba11128c8ad61135df97fa2e53047add41f15808378c35a3ff974d64233e442cade79ef0af1c45c6fb688450442d35232fd5ab5645a92b1c15873a1b85429e7851c90dda32cb1e9)
(br 178
(pk 8 21 0xcf8aa4de7d5cf10a9f585ced908ab9f789fd09e97197b0deee630699b551029bfb48b1b78f09b4745f4b169420b5377bdb1c2437ba292ce7f4f2302175ddef146ab02fd2d323b8550cab0a353fe74bfdffa52173abb3a5c7705e2d9ad1bc4ff4c390cac33f547fddc3fb770a559d414ac2bf10ad775e857ffa15dd1872b5d472ee1adb497743590eb1ded0b933d3e50a6e0d3d9a45667d48ddaf7b092adebca7fd760e057ab1a41fff4a5)
(br 206
(pk 9 29 0x2f69f496a92b44519a15dcfe9146e343ef1e42c15b0f49285d9a42f690de2cd0b82d7eb94c11fd2b94674f18ea8ee55bdb8f051f4afd7ac7b5fea514ff85db7e150bb46af4ff8cf2db3a90dde1b3d33af9b13e0b9460e0d7ffa8b33d7bc5c6c792b44238437ef5caae0095c810e4169a5d35b4274bc959b284495c6f50a8451c99e4d38f549688b4e2dffa0d5fc901c28c5da167f7fc9b41aea9aa41a35481224f8b9d284d13d7e12b9a2a17297b01d3e05bb29267a56a850ba86a1936470a9d223ea0680e74eae3e9689a28674fa9774c95cb7e1168c15284a59afe851fffd8d51fe947d2f51662eef68dc022a31b6922ed1815b619ee52bdf9d425f5edc6f68ae022f619c33cf6c908b1e5ecc7e23fa5ed0773a7fd7f563a5eb26fd0357b5f9c1dfd5caef0686dbc2788813afb728b3776846fc6d98cefd1156e357b5524c6a155)
(br 202
(pk 9 22 0xbd92b67967e3cbd1271e4495113d8dee36980859ac81c450995753544259295098f2cf0a71994aa0c32f796c82637880b8506d12bbc8aeca34f5c939f295113b2af329d1aa1465e27941b4482d3509aa79315d81c6575e2f6687d403e88674cae417d8d2579d088171e3e71b42496f6e87506c3e261a68e30a632f660aedf662a3da20720a9255d2bb2965107678c87d1b7bcb649d8e697af5f518ab0a8ab0a98f7c90487c08e9e2c7cabd4a43ba6558387b012ef3af32c51a304e943143a2e30387f347785ecaa2136c3bcdbc7b55db9b1663a8af367b2aefc28d64a11543a127debdeb6eed4cfe934dfbfc148724053a5a576ffc787bc2f203869dea698275284152d47b61cbaf0521c9c60b10b07ef7ff8b2444d7d94655ea9eb345557e471ecea7b5d3252a6218fbc1bd2598eabd8c6a106a48ff5eda4ea63ca98e5991c0adb602beb6c5f6ae7f9ff56073fdd533df65b68e638f2b)
(pk 7 19 0x14a744ae7795b1e21855c772515c5623bdd30e8b1e4b363a0563bc816ea1d4adfcc3804a506ba4f8b83b36bbe18cbee33addcba16c47424abc9486b6292b088fc1adb19c6c781da2c4940e590cf9b4dcd2430ad3e358d6d861f856c58f2566ab8562592fe97681674277fa8d62b296147)))))
(br 173
(br 158
(pk 9 24 0xd11992f8d477931dc642ee79fdf66510ae78ce3e538d3c4fad0ccd1bb9d09a9c628c7e0c96a0952b9197817d8878c4577135ae67c8392e5569c62e4f10ae41622bb6d9c67421fff8c6570d42d4208b1cd2702e324b48d285ca140afebbea19fb6fa5a2eed3bca10b33d79810c0bbda22d1dff428301fa8b968e7dfd2dbe3186033ee7c9f3bca1f69fc6bd68f68c0b5c9f7769426a24b45eb284ef4f1ae7f57e9429530faf2b8d97f1a93ffe1ebab68cc4fe848a33bc83e37f8d5a60a22c774a02ca4e3731a8b198e72a7f30dd2eb18a48866ad253e9aee321124847e34228d77058cffcafa4a1176a4aad33c26cdd72610a1135e361dd1e61f5e5ec957e88dae58c65062b778447c02eb9f6743fd69652b4cb8713e22b6dc547497d4797b7192b4669729f2bf49377210ac4d1d7bc64d1635b6bb9a2a179f1)
(br 179
(pk 8 28 0x16dab9f5a29e63abc63a78cd565968ddcbb8ac698d161f1d049f58aaf7b27dd169f5dddeab95fbc65dc9f15abb0e3b76dcf0f8e67574fed3c714915c87b2131cebc7f49e476a3146ab15dae37bca286b587b1f5f18e62bbb9ada34ebdaa30b8aa749ec2ce9bb0aa3371e3965566bafd157a4e842b1a7197799eb929191769425edd27b7ace327c25670869eb91595fe2718d13fad467421f8cd543772b341674337fa3fd4f0efa8e6053a079f19ff6afd638ac34a14cf4a1582fe24f2515cfe742c7251f856661e5d2a13fa1f0591dc6e4a91c3727f18fe47f5ff)
(pk 9 31 0x1a2bb9a50c4f43558b3009421578ce573a25df5185651b0e67d5d8b40bfe1a1ff5ec2b0d2bb79ed690e5c6372db3427b1a2563d95d8b5eb2513e4ad1b1c161bdfaa4550d31dddda3acffa82b3deead7ea910bc46786baadea69526a450cf21b4469cfbbc3568be8bb15744246e5dd670ccf64ad467f5ca4f8607d58e7af1aac8638c6aa4e84e795b0cd133255c633113af50dd77fe17b3d9c656d2610ac7f5ccc272b9520bbc40dffcd72b3fd29ffd761a672102ea4040b2527c8eae452b88734d106e06de0b87b27d4fd807ef0166c794f9debb199ae7d2561cae99c683768b8eee23966058cc6b171c90d76690dc17e3337c42219818d7d9dcff48cf8a4ac2e147c66b18ee5d7fa86aeda3175e6699e198d6c15e906bfa23aadeb3c459ce9c6a4bbccf27cbd933caa567b4679752b5c9f5a14228c3ad73bcaa2bb49a86af10dd07fe05fc6b4d1358c5371f4f15ab3a18378c1abbe39d25dc6a3a1e2a4fff86957bf4ef2a8aebd8b3a1a6e78e8835b6315da3f67feb12b59)))
(br 195
(pk 0 0 0x0)
(br 191
(pk 8 32 0x56f682a4f0cf73974c083bd6da491022ae1776d42d71af562860c74fb38edb08f8838567795185edde6bb16885bd7d9813c4bb4ad1171e10f583b1dcbcea39ee49e28c6b74561adb08f58b82da621191130a0cff456d12db637d94a542e351f8d132f15686b6cbe6c8d46b8cbcfe97bc5a8cb9e57eb2382a6c85cf5e9e68497d5981d5ae3290bc6892ce03bafb57e945d3d9fd56628dca3567cd08eb45fe229262666b0ff4b3e1bb80efa03a0954b269)
(br 161
(pk 7 31 0x67cb3bd6c51975e9d78ada8d773fa4fbda6cb8d5986e335502955d494e9fb279841cef0aa1b98277fa854d086a8c1d48883471835eb5c82c5b4a3b32884c65d11e3b9a13586e335dcd2012ea90a955ae7bddd9c659ceb243518d67cd3526b9540728c5da0a8492d6942685246a77ccf)
(br 204
(pk 0 0 0x0)
(br 194
(pk 7 28 0x1d263bbb1e6327a84f6be98ee7d66cb8ee3a1c301cd4d73bda2e72538ef74e73217f022501c2cc6a3cd080ca44b858f1d0c0e8905ed15695f4c3593b662c39273c04bbaa9129ae78331c2e5d797ad464f558bc0a9be3b8048efe1095906c382d688b771b9d4d633)
(br 178
(pk 6 20 0xe36b874e7d0ebc74217b6dea4f12f8a32ceb6dc6e2af59870aeed2f0937839eae6632f1ea5e15373fa6b84bd6c7b73e7f4256db8ce963b9fca31065e9f15817dec9f56bf5db9c6675)
(br 179
(pk 8 30 0x7e15ddc957e7f03fb41bb5c604c11664a1f9480cd644ff4aad3058ac357ed15c9676a3e92c98f2ed0608bb2fa7964d92bc3542f512a7d6c78d564cfcf8f5851bda2e947069bbd798205c66acfac473e1d0db61128cc7743af071f5b64f6d663a171a84c3ea7b744221d214f0845637b06aed3117ad28b6c0bf68c098b1cd92f61f3fa55f38178ce9d178a52c8d08ddc665e0375db17af287da592ce0705ada51fa7b0d06bb3a13586b457e59fa5744ff53d79c667567fbb4e3073e305fab7ab44bc26faf1fa3376d2a6795482013cb0dfa0c1095cddc6ee32a80cfe1f81c2e0b0677d)
(br 221
(pk 2 1 0xe77d)
(pk 9 34 0x3dba2b6dc65a82a0aacdce631de639cbc7771a1d79f41ba271a7c9ee702aef1aea1f687f77fa8c7ab3077ab0417344ab7781c6bfb4fa67e9a4f0efab285fd156feb18c357cfc7704f0ceacc6bd5f1df0c039de51ab35fa5083f9f102c706773ba173ccf869769108e3ed5f3ee2a0e3021ad9fd739f7a218103b45de1427e8b8d88d71ed6bbbfbb47abe81dd4c2127f5eae363b86723a6ee576cbdbe846058b57ebdaf7b13cbb435b3fae71cae84cf9ded71db6b9466c8d74f01d9f2131d5839477875e0a327d5f1916742ed8298ce60aa1d786b64773faacd3771a84ab7d3102ba89fddb6d83420d5cf68d110700d8f6996d8d778af3e0fcd4fe8359f0672f630299e4be0385159dfc67af3faacdc6354f3dab380a6079c070a3f69b2f12a8df42fd6eed278e46042e7b7d78578377b8dae2e4420ef533febc4414a5424186b8df63bf83bbdaab29d100e1a4f9bb9ec5eb4a5e2db0706a222b8c9fd3af278d4cf91097283835b77b9c070508908e696b9c6a222b5711dd3f5608b5d4241f3ce571ace084c09f64559fa83f27f44ea238c8cf839c9d51942e73fad11dfeab5b3edd4bd877c5c634bc116b93e875e7420d15c425e52c773ead599d4de155d9ce719d49e5ec52f483f59358cc373a5a2cfdf80e352786f77)))))))))))))))))
(br 159
(br 119
(br 165
(br 115
(pk 8 31 0x18823c3a6945ae72ce1336eeed998244ea693953660bff4b3a498ce57333050d54c5b64cc542666755df188db78c58d36a582a4a2b46bf2b0881e6dafd24e427a630c8cbb7f823357f931bd670d5cfa3bb86ae53314660833c3e3037b3138f4236aa8a609bda64dac09c2ccde31e97fce19e3128c8715a297e7260f1500c148ddd1e9d5a75a1d5905c3115f29fd06cc6e048da66967d5aa5b4606d5a6639359657fb50467552d14dec4c6260a392cafd5b5f2508b7eda86791dc51982495ec034174988f5f6afaa9f60ce73ab2cfb8ff5515924e53970c8d887d3f3861b188af6a1cdf807b31ea285dbee7be8c8db5964635f25f5e490a62ffb4fa2379)
(br 107
(pk 8 27 0x5f9ae28c9cd1d7fe36d0ee5518bb53735cb21f5ea8d88678fa955601e1cff019fa8b22a2f6a4599c8abf0cf328c9cc95174e0d77ee32a8c7e987762ed310cf06d56aa7c84e53819ae59259b114a7331b2300d754ee79f5a6daa545ac55f84162a22d4a3064523094a2a5ad472f723cce698908dd9652e8699445a71b29c73d71d879754b051295888c4e65361dd761995ca0a9646848fd378ed5c7375c4794c46a585f1ce544dfe12398545a0c62ff2b1f93b79)
(br 179
(pk 9 22 0x5cf6865f40abd904de0cc9ab8645733e04f931f468a13416d6e679098780cffef72b0f2e67b93456dad382e241374a9c46ab72aa8876222935c63acb4557f576572fc790db8c9826c794e3eb8c42f9c1590e2375c3d17f59acbb313939556a77ad60514ea574b455c675d88ca7e7154ac6653cf86092933eafd69a9ce9bb198ad7a145898ce45c71cefd15a6d9d036bd551cd5cb6f0e0fd3af2a7f700dce7912341574cc3f38b616da68a563273ab9a626b41209a413a52cbd578d0683dcf192097b2d158eb8dc703f4c980f27fe092bc594c1195d76aaa73d6326909ba0693739cf4e6c97a7520aed16535d333e8427fed7065172878a73a3587314a91b7330e760d7c867fcd328a8f158994ce6de07890ae2c7cb9e764e94c762d8bb2ca3da62cc88280a642444a2fa10c3f643c5c4097aa729c4d8d8553b0beda9f446c394d1641659cd1b36c311d0f1069c46120bfd097a340cae2fc64fd0528bda2351e238e8795c7e58775c7617cae73a5b1c3a2516f206a36e70daecd9158ab7e7f88869c90ecee138aa22e70da76d4ff2339dac94a2330bc3)
(pk 9 34 0x53a6f4b55abee2a99c461d2ad768dbae347ad98d5c65dff051109c1b74994bb235519883232673fd79c67d91a88c1288f46626adc3a09ae1e61d5fda882bd8bb45919e30e2ba745738cda335a0dc659131c84776f5f16313e8bdd7c4c3395c7d45bc873c571ba4cb7659f72505c462880ae7c3a8a827bdb78ad8e1af5c8cfbe31d932ecc846cff3c8d81682ae67ebe43914afee00fdd17fc357d1ce51553e8aa6a20fd8b31934b664ce45a628ff9c9efb515e750584682d60339d79046124e7583a3228545fe125721c275f6cc7f9e62fb8340d5696296ae0d2b858251c2ef71922ffbd7813417b416af5f6d5c603ab0af14350b1d6cc23033583d76393cc58b3d338ea67bedfeaf88ceb767d09cf4412ee79f745d38cfc505a52ecff3fe280cea331580679a722ab8572b5d3d551476a8badbf))))
(br 116
(br 175
(pk 8 27 0x4f956bf9b2dcea579b22219e177bb97dcd09427e44574de63051d3ac91993f4519fadb828afab57682c258e5063a7d4f9bd85d2d1e93f22642756b8c7b99bb16e332581d38bf37ae9bdb8c66bb1d2ec9784ef27ca217ddbe926ebb5588f4e764c8895c14c6da7b9ff4c6edfeb08e38fdcd09b2333bcdb4e969453f05888f50664ea17ddbc305c5dba9d74a4bf5908bb233887b72bcc6e30844e037a8662bad0ad3f365c613ab47a43baecc1d5a19f9b20a9695f0b706471db355da0eb2b20ee91442ed9a11167e9f0b3df0c8a2e05998575a031eb6ef705896cd0b93f166bf3301ab4c93f1c91ff)
(pk 8 33 0x25e9c5692de2bdae9299eb25270e5f2ea497f46f5595e731db48ebb39f99f6cb947aacc875dca2138d45eb3464d926f4e490d6ece5770e7aeda5666d0d8da66e303466b7365b57773eb45dc821b4fcb2c31986bb663036d673e8f1d2fedd8524da51f713f23a8f61abe93eead1587a8e446bfe7cfc6a438f59a5156ba84ec233115d31bb7fe0ad3f8a4fc5b51f5f289a6da3d0a455b8e5067509d84c6926d19856345c4fc0a56cbe9384e36992ddbd4b3e8d35a92eaf71988ed6ba3954c536fe78da724576f463dc9f5d2bc64ded32cc53e55a75733b6171982e56735d4906dee99d8c23a2a9bb639378eb5a735d7be121114a71a9385cd9958d4e4cd6d5d198592d1c9de6941b8d4e0d84e1a51118d466f203))
(br 179
(br 176
(pk 9 27 0x1d20a633332f9314d0b1b9b463095b7ce138a043cebb9bc8ee7c097a73a992a74af48e6d3fa4526439142c1e9392826e7742e5606ef52b09d2721c16cee327201643998adcc1b222dbe71c89f04b8c6e4c61c3cea392ba5299ce26bb4711c4cc94f843213032584c43818b8a7e71c9c60acd76c6446bb5f864e9339fda53f49fd00ccc26399685639ad791f5d22219438ad7a09afd76e97d66847f4e7ad5d84df51c8e9a19539d28372585e28e57fe936d1a38c6606e50e3610f3ca29ce657eacce5bb2f46885fe304cc9915454fee39e4c221771e382f2a1396b94a23e81837335ad8279c239a09dd422de13939775a4aa1c12ded399d053e80ce3475666c864cd7f775d932892d71e7749d4fee110cfbaf401f3dd3fd4c08489d6ee797fbddce575d2b044bd566d4695366db13298ac72941facbe28c4b250b9317b9a1318cfc6c77921d5abf0b97a6f6fd298182f1b0064cc827d907a8f0b9051c0f2b00c687b2723e904a5f655657298ec28d063ffa2cd08a33659b2a93b94943f5ca86c6e33191094bba224dcf09c4a876d54e2b0bc3)
(br 162
(br 160
(pk 8 24 0x2b9d3b144b99872d8e68b84767976c3a14eb9092a1e639fe160a3b76f0c8abd31c097f386790dcd7322dcca394d1082d9e5da2e98e9348507a1ca7d198e43b349dcf5ff229389f68cb71cc4bfcce7c5790e7949d2a227507b0cacf5304a2509b44cb7591673e28c1696e8733ed2f7b0289b0d599f5d9a48707bfd1e448fae934975ecfaad478eba94ef54a341a05a66897563)
(pk 9 22 0x22e98bb0f237cfa7057f95cd7617f4e7ce7f22d91cc322651b76cc2830f1441e14c3870e9ae47574a791bc65fe2b5d829ff14f6a555908eac6638ae0b02a7c51a5113c9fe0b6155b9e63210b44a7285183d9aeb6e1b975e7aea3166ee0b397dc66baffa4e24cee13af3a9f457ab0e514a5bfeb1d95d76791a5511f1caa312af61ba7deae505bd6c4f95efcc30f29b9a095d908ff05bd582753defd6ef202d8a832b2fd6daac273e076fff5a4e5955b46cd15bd48c1677e127d45086acbfb3cb3f1cbd8258a9f3645dbfe6a3237ab47ef61eaf27f547feb28c3c876fd3746cbd8291d17f58d334c242084497e64c14ee2defecf0c9cb7f8e2ff1d7b17f6e1b86bf22defc42f23042d7fe864cfaf7fe13b90ace63958757eb3cde892fc6b1c2cf534cc8bd8ddca5bdf8679eaf550884b193))
(br 174
(pk 9 26 0x2a81dc75f878aeb3de4683c6d90517bd0670f4ce32ca38b6379097ed65d875bd9adca1727cf262aab2c8553242c3e130c67fc410b8519e4efbd933fded06c9f35d56e70561c429410e9e8c7f8f274995ee60b35ddca3d6cd35ace5f9597fef64c941579cb3cabb9aedab3e2ab4bdeda66db78a05ac60c9d0ee17f91cf21a0a2145123fd09d447315828578e5bdd19f5dafdceaa10876edcd871cde4fd61e49d8c11c32573a75ffe39addeb260af55a5956bd5d94b2fcd7b72f4d2175d9db6c213fc2c93553261f5cf2a59fe1e6329998e619bba30987912c1e512c9d2fd8d91c32af610e8b882c5554258729928d05b6168d5476ba6f318bdc706d872d54b15e374c087941b1cfcb7f6dbfc9f4ff2b20ce6f64a6caeebb7fc5031bc7331c6c143aae569b6618784fffa51576a078ebdaa3cf08722a7c27365c61deb9a7874ae798c5b8cd2f291b556d4da79a7)
(pk 8 20 0x66b75d09ca60bc35b985cce763453092cc27267d6fa609c8d39ce5362d45111262d2dc44162bfd63b5d98d1b61c99863aa28ac1b71ab7f5ab82544bdaac98e87a54e55f390eceef5e13f55f9b2bb2fdad0986ca2390cc8ff96e00edcb78abb76c779c7622512b8e44c6812316e7d549873ea068eb4d688cad6389c6615f9f568cd8ec32b4646e9824bd1d29bd4564230aa95e6b8e964565d90bd7b3bab79c28b69dca0b0bbf5847552109b76d))))
(br 102
(br 145
(pk 8 24 0x2fefcc6c3833929f66c76a5a3af22e38c67e984e83c2f6aa684a2697a8cd37790cff71853eea1dfce351da73dc49cf5a391182e9b89fab06c94d708dde1d8cf30999842544aba708ca208d0e0a66396318efd7b8777e0beca15b782e7d67adce6b836124c416130904ec1e19e2ad043387eb94f6a89caf6d582e46c61abddbd5a02a8877840cec6ad47706d9599416320f0d504668709f353184b339b8820f7b47446c735cd51a6e0d90fce07bbcaba7556209a5e9)
(br 120
(pk 8 18 0xfecb6beeec19ca6592b5ee135b9921dc6369c9d29c753a43b8cfad60c9d2c9deed867d7cec9d9a79b81e4ddb6ace93a9760deacab59d3f26f52ad9ff7156da36df9455a5fddcf568459f7b71ae9e28ea36add4e1badb21d771d67e74a2532309dc3c3a4dee5fb84b25ecbb28dc60cf165ee233a73321da59565161118ccef2f6e33e9666e439a88db684d1c1e7d0a5f875b43f4ec6ded82aac365595655e119dbba5ee0a327d5a33a5a1c33748cf31d4e5b8e55af78b371b5427da9dd37e129475186eef755d38cc7669e7e3527e725f933083db4a236ac8874a12234eb63)
(br 214
(pk 5 13 0x76be6b92b1c8ead39284f23b870a95773498c8225053bcd35f37beead2cd381f7e23)
(br 160
(pk 9 25 0x1eabb67cd33f3dab250aee22255b82a59394db560be712a96fc056d4bb116d4fe9dfac9f057a475e30afcddb51a82dbaadf49ba88bfc7136156d257bdbedfad9f264fcc34acd52cd0addc673a7ea25d92965c7d2d71a577358996466b4247289d7de4750eaf5355dd278a3eb7af388adc3fdbb3aad620eb9db6fdebdea6273bb7497fa31b6ac6d311d9b9ce1d62fa451b4ec3631510bf3a456d229dddaadc6d1919c358e8ed3f8aaf254ecd5e686d68eece61baad9a2b4fcc69c1468f2083db46da71d96d9f9cfae10584575f5f94203fb2731a966fd39d46dc9f9b52d729cea2171a956d2509cdc655b118bcba809b6f3c55b669ad0ea07945ebeec6bad131057756dae33e95fa595fb73c98851cc4704f0a3acd75f9941b3cc51d82f64c356512c865b4ad0f096355)
(pk 9 31 0x115763429567c14560f71ab42e335dba976f767c66eb8cf05817ec24555fa775351b0673423219e5eca1134fa6b8da6d93e652c95cd191dbdc219258c55ae77e864dab530ab4d0944afb6a96fb4a1546ad6d30f5f719f49429567d46cdae928867b092984c96a5dd68ea19c551a8425c737265fa67791f5ce0daeb7ee92fdaef6a9619fb9827bbe866dc6dfa1342195fac8bbbf9f86dad9b86bb6a5265dfaf0679f3b8e5bfe303cdaad35a7e8206e5df39cebfb72ff3e60b8cbf0ce4a4cd262e9af8649429d0c4bf0bd2d66d2b6793615bd2aeb769309d69d7f78a5909632edc62971474de357adafc9f19a4e59c242ee3750588ac6c69c188d6fc19ce8653e797191cc69f918eaad2aceafd65d9ca750618ca82d43c2d598c64598ddada2bbb20afa319ade46bad553dcc67515ab4a1719b5fad6479c384eeab3561d8ecf98918ea9479124c634e1b)))))
(br 95
(br 214
(pk 7 22 0x34deecd4fc6b866261dd4ab9e1b1184eff20a7ef55f9108c426f52c440c03170c484f76f698b6a59f2a74fdcc7d391bd53b9efc93fa588529eef220a96165392fd94e1412adceb7efb3d3e9e44b728e41673571365d87a962cdce334a5392c33371bdf4aa379e5d94dd7cafac88c6f07818e7086157e9da61ebf27df6571cb2846756b)
(pk 9 29 0x1efb0966ab5db05108a2275d456210b981b5308c60f3c2ce79bd9506cf8e7df97787dc5fdda530cdc7fa5eb84625c35f0d446d609dee62ad3588e9c396e90bed37288c82c558331e28294d4e61bae9426ca2efdf4c2cc36da3111a2c42c25305539ade4156edcf4541df9774e1b8e419c46510302e4c4f836f0c6f7e4ff2237b284818661b05099cccba61957f723b9a672951ee6bdbbff46adab3f3f3dd44464d94dce5d8bb69ee6da7176425353bec1472d63febe419c9cc2d648a09d7f1c24d6cd1ebd5fe620ab7ea7157da27d84ae2599415cf7d0843c60b6d7c9fb5c28cd4bf1382762330ca8db85ba9cfd2a6ba9ca20af204f6e06097fa54e6f52898a4e7215cda69a2b789f5d9928db81e1e99092888527a5ba4d92dccc35138dba8c09edd4e153fcfaf68f5ea0db8c4b28aeda66cba4c54ce69431257488c4e5d79b2accc3cf894ca6ae79eb4da2884725beccd9d7c3905538a66442e7ddc26a77329b0639b584cdad22e4b4c707e98ceb441a56cc76bb3988f539440a869e7a99ccc8a7840630db4a21465fb31c643cf22984e42369192ac55a126be775))
(br 88
(br 200
(pk 9 30 0x5d954da59df6a5a0d77a6351989dbbd5fe61b139eae73029cc5c1739028192d125de296e09261b6df4d146f258e506e9566ff4a0539b0c725719cf85eb0cd0b134c3cd909cb7393ae2e5902a894fa32dc981f062a96e0f8a3daf914d9a5ff145ac6dfb2b083b732af81399bb8968a6c8062e39b1d8736427018ed8617119457ed1b0a0cac13946ec8aae126b530adfe621232175b96e675a2be1362ad0f67cc36d03ccc5b20cdeae5bfd8e4171382e148aa61c89952db68cd909d35f696bb6631915624875344c56d989c27860f0638b0653953584ccf9ccfb9da620d9f27dd70cad56b67ca55fa0f611824aab4b4fabf13d334d66dd7716c27d29b4245b05576b0d274b58e2b364fa19e55dd9c85de2b4dce96bfc2447366f3ff0ccd73210c81ef943cfc2149d4d59ead3659f73b1ca632630965f68c729b11e331444e830992d3f79)
(pk 8 32 0x39b0ce6ba1bb9ea598a2a7e39bb0b9378712e8c1b3bcc8e6f2fb0bbfbc24245ab30fb61306c064655bb6d1b9e2352ebe5d69b0c427c9bc1b090bb68a76d458cc7eb2f95fa59f94eb379cc061411c502982e785e6d04233b78e412bdf66209be5a60360878238a22322503053699a1e1b6ad5a0d82e99e8e7afd883380c4fa503db446a2108c9775fa7ad6e336395ddb378287e8bbec246cc50c607ea3fcaa9bbed5f2cc2e25886eccfaac4fad436a7f72ee337eb7d8ac330a12afbfd4e2170410aed8726da57f66451931bfc8756b0e95019cce40dabe46109ee9ba7dcec3319deda89f2bf09ea6acf9aed9a9cda5111cfd643931b9e8a6f6b27e411d8498d2d61b09bc66c75d698ac52f4c3c4f818da4ad35dd687fb5f13b703f9e457983))
(pk 6 19 0x1149a555aff277b66183ef3f3588ca673baa9d9fcee9f86ed98b67d11a0df42511c9d4a6add304b138ac2831eb66511cdd8427bd7d0e1abae653784a281bbb2fdd18195f7b958c36d0b)))))))
(br 107
(br 174
(br 145
(pk 9 39 0xab0689dbaec1b2ce19e1d6f1e80413ab2f6e0eefa12fd45a00dcbff475541b1bb51b633cd8210d9b4cf69855a2fd619ec39deb22cbfcb8d9dda8d7eb441b3bc4268433cbdb0e79da8f33396e86559737e241a19c3b370dec3d58f4abb94ce3a8d98a6e7997052dd56a22ad6ee3bf70774dd87568cc1b053bca2d10cf06721ff9c546ce2d21a92eca529c4556d072acb7a4c1eab2890edc6ce10d03b84420b556b911e8d8cf8c89feb90a1d058a7fa917eb5cbd9ff37218360af228a5698f939a2d74765811b27a138b7aed94c210a30e7dca23cda5135c1e0d91d97cde440a93e991548fed3133d64745295ba52dc5c266f6dee4b6da60a227f0b8d12613caec666b945ce5e94a29b5b563245f9146d873bd84259d289b4f3b32ec43df9b5db0eacbfd94013107904d20daed377faac86712881e25904416f9277a37cf)
(br 165
(pk 9 25 0x5c88b7a965dd48859af79fc04a77c936d6ff4dd2514f791bd319465eb95a4c24013ade7bd5b9a539f2fe46c847f8a3e5366aaa2bf76928a60849c465ad22bf9ca6a4935804877e17c13371379344fef78844cff456f486f214621fa92e72cb66fbe37fa883fd9eaa7c988db1ade4e5924928c92c11e5c48bbd2c8b3b52fc820f55bec872c96649c391b15628b9480f3c982d37b4b2cfe774935dc6a21d91fffb675a5600a6706c5980266011a85dfca69cbf4329da76781e152ecfe742cf3e9b8ff561a6ffec2e7df769b73b3e17294dc59ac8fe01c38871c55fccb76e21542a6d9ef166f255ddc7945ad289e976922cc1b5f90d7e89a9dce8d8fffe943fd2866ad24adcd1a8af7a7f20828deb22c9fa22fbfecdebdead5db912955b33d0ade48a7919b157)
(br 180
(pk 8 28 0xe8ac1f36ec27041b289d378defe0c9d3c94944fec2ff559fe983679ef43369eb3c9aeb5b3eafcdf6ef53041b8a7bd3f2b344fabf2cd546f6f66aceb167ea8cf1bd561db7138f31636977af908ae7936bec28ae455cbfc446a4532aa524db35a7bd3643b873546789b356d2889be32f4da36dad974bd61ca50c35551abf8409e6ca5f6566a8c16d229086785042b94584d5df9ffce37b5f902b25c834271fce3139d0cf16784790d9fe8304e868b3b3c142e1388576de59ea4e7ff3fe297e1db3cbf7fa37dc85cc2143fe1211fe297ebd06a9167fedc0d8dfc6c410b12b92379fc277bd5f68945f69b61c15c54afcf26c86bb29159b4d619e7d73afdcf3040bff5a2e5841b4cf926d56a5)
(br 175
(pk 8 24 0x1cada95cd98ee1b72b9b2938cd5659e0f1afe873bca7b9457f8ef526d2887e42070a1df6c3985497fb506c6c8aae51076dc1442da1084287fe35d565153b9c1e55a910b4cfebf5d867f78873090efe77b7a684a572da9446786410aee12ec3d1b1595d7277a1d5651291388729ffeb4240eedb03d563bd376f098449495c5629cb1f372ff051081e577fb6b1407a8b42e8ab910c6c3ae7519216794cfe19c33c678728ab5255615d33ceaae6c6cff9de1ad3a37cf)
(pk 9 25 0x3ef0960419db329176d9af75556337f87156baf4ca79739b5568abfb7149e719c7f0bdbf6bbd5ce7963394958bd3cc90ceb453c62ca4902102138f2154522d698ced73f9e94e551e4409de555bbf8ff7e2a8671673e30d3b6874afd3b2876146ab370930adfeca25ba90fe870cf56944a4ca7a5b9fcacc26122de4f4c315ca3fbbcbf544bb3fac834ac2b5209d6db66e56dd51facd1cb146ad4ddf5ea067eaac8cd7e46eec3d56909de60832cee333bdbdd568f1842563c8781e15b8d5a60a2bcb3e37a3b6a6d193bcb2341a243626dde7a83651553fd1666f6299d61589c24f5a2cde36acd5853947842d5fd0e9d15ca9f9b2bb2dc273fb785f198ede4436d2674771e5844948daf587545b51befe4e98de009e84fedf54fcbfd48e25610c928b415f39bce743311ea6ebf5117405aa928a2cd5ac3e68a453b59b03d55329d37904a6ba470bb4c1e2b450d8ff1b0e96fbd559cca6ba1d6f46def15ab96eefe78a67f90886348a56439164917edb51d3f2c395c0db7a7f15bc8db84a22265becf5cee7989bdb90e8b85)))))
(br 152
(pk 9 25 0x78d3aaa92590bbecfe2b35c3524dbaec7f0995bd41bd52be7a422dc464e759f60fff642da5375034e9827f10b2cd7492ddd6b43c9d7d85d5f711678359b2ac24c5f88734d4d949c6b8b8ba16b41b1fdbc7a538aa70a4995f3ca6e59218d493aa45cb7d84d4db8365d9fc8cd2721cd235158d2af8d4873aa6c12d255aea8b4f6e6a851e5aa1b03d6ff62253a91a1b4faad21db8de667ba669ecc211594ff8351582bdecfb8d5ffb10e52b93d5e4b27bcacf5e326e5945afd218d4ff6dc6d15e99cefe349c6fc0f7da70e7a761804aebb1a6cd696e61ebe9388829b4988a6b961c69e49eabbd98e3554dadd15960d44c6aee7fba6226c84c5cb726ecf0dcac9235084adfc2bd99a6296595d384eb754af817d46afb68bd6cb26d159cdb51e42b941b3eb2e9c2b92e314d68d365d4a7ff39057ea275f00a95fbde212f59ac31aae4155ae7198e91c3922d34515f5374ffcf25b5fe78840fcd5d1abeffda61a3a573ca2829329b66a70369c46accd94b5b51add87fbfe179206dda1c7910999bc35113d97)
(br 196
(br 126
(pk 8 32 0x7128ffb6a53be90d7ede8ed061a9fc8c7a0fc4e23c79ad4dcdeab97051e754435725fae0f9a779921c85df784daa5072f2fb73d840418ab139fff7718e7732fbd631d988f1ebec342756bde6f520b86386fe447f068a6be950e326963ceaafe9c276cc4d271ea5f4c05bd75939e6f119648613975f9f48b62c2d556bec1b6195d9a29d31d889fc166cad7de587f9b0379613ff07e94c324d99e84c0252c4ad291a9a1699b2bf09dfe3d13259721)
(br 102
(pk 8 25 0x39ca11fd0e46132efb67d24336e7bf0abeab2dba71fdbb7a8f7b5c8331a755a49a4e4afa18726f48b19cca7f6590e33124e5e4e2a7d512e74e792cb616ad68375bbec8ec27f57c642e3942efb3afad5af57515d4ead7bd9622943952496aadc57eed25aab74b9c88eea35154ea97266aadc492ea4c671d92c0f5384a51294fde992e92b02711190e7f7a8674e73e33977739ab10e5a50639d8d697b1bc926f53bcb3e4ad69d46243db92ed231c21e315ba90991190f52323b8a31c97b3490de4b2ebcd84eaca735d563311ab74c22944b960653b4453b1031aabed3132526f547622fb5585)
(br 94
(pk 8 27 0x263790e5961f79652e8b4d9bdb37a9f2743b9f0fc8844f433b71fd955aeb8284d5a330992ab43aff84ef211771eadc877f6914f2f8725c6772135c82bae8b9512a4d48219b5d9943b847aad5b92e942361e2c6545dfa1cb0b3654bf7ae5dd86b75312f72c2bf4282143bfc72af985944c4506fe27042fe39cb1fe0ce6ba48ecaa624a4deaad29b66cee390944f6ecb75)
(pk 9 32 0xa725a6ab7faeca596755ddaa3939e0908cea5996e99a7502536d473f4d2a779774325b3410d4e9998968de4b11b9e394a9c6ee87099a7678cd9af7b29aa023eeef966ac910eb43939498ff2677ba827aa750165bf9a60634406e54dc42524d502bf47f4394d72cb56a519a86bb9c4a4492633055c94d976780da47f49e71275466779c4720a6a885644aae7ff3c397901894e24c013574c9548534b7262d291549b78bf52b34b35a1f5b8bdaea19b2b9c4f6e256a8e79489f5496a512ccf26fb6cca76ea7328f5fef55d8a4e4872c809c9eaa9dcf0fc721ebeb1d5280cca86cb16faad23eb5dc9c21ddeb409269d780d8ce7f293ae4871ebfd76f55b66aab5a43f3224932ca4e3d65bd59a660435553b67a76e036692c139a95f53f3e7c2489c99bd56cb7d867a6257f53b66751eaeead21d772e0faedc3266fec411928fac660a395c86e4bf02c477ddc97bbe77abfd9f0fcf53d659ce62a4531391))))
(br 218
(br 126
(pk 8 31 0x129186c99457e3d09c02ad0d4dc7f88c3e9c0b6495cff227d9d8ea866f9712fa97a06ac65c4b25fe422f4ff84b23fe58427337a9085973f3d44fae2ef25ea9f8349e98922297ff6f5a21a6f312885c282e7a9d4373192722fdcfea9213842494a7d869826f0fe5cae4c534e7aeccdb56084cbe65fb3cea2ea5f6c346c02571058623d7e71398048b3434f2d305611d9fc21cb9b)
(pk 9 29 0xe7490521c3fad998b3bbd79c024721c28e199bf97a09c281137f61aed5b2d39c657692015691c872f575e52cb25d96234905f52ebdd169f2d9ad6da2ceee51889a49c8668765e68147e0b898cdeb8576139104e3708ae67e25c73d2cf7a91a80c2722d99d53f0be474a5e804b27391d2a9f97a13e165ab746198ff263956a50dd3f65c18973500ad6d6d975e590555f36b0cc55a8375ceacb3d015223dd46d30bb738af2e99e949a9cab3d38119ad0eb9b3f0e85c2e7c7f0674e254d708b84e3d56b4d3fbb813139ded121afcb2684147aa734b811ae7cd3f50fc376cc2617702d99c55a66955d846ee69a1c22c53f3fb78c26a1bb9c71ad351845bd884beca59c4337ab121bae35a729ebeab03cf33f5d832fe52eba48e84da277a36123521f4d96574a3d69c28d))
(br 229
(br 42
(br 165
(pk 7 21 0x51ac6ec4506e5344cc7d06ebe7121afc4aa3ce0dcfb4c09e7138cd1909e73eb67da6015306afaca1aea27d5f930698b7844ac5f9306cd2da8cc8c539f646553a1e76cda6220aaee2b3d)
(br 116
(pk 7 18 0x5d846cffa8bda9db66d774fc9b753d754a235dc435da14ce9434cffec8a6100cccd885f64a797f0a5d494aedc2b1d574da3681db827bb92d69aafb668564633c20b6b55f6699c9365615a51a3a92b3427342531a8cc156cc2d)
(pk 9 28 0x8ee4768ea8af82e9994441ba726eace223016360f11afc662bfb26f09366411cd818aa15745ce9faac4677833842dab39aaab5dc474e109288c216d7ac1ae7b9d4443bb16771046b39c6b4fb62a1a6ff406bbd3944e215fd8da0367efd1544e7bc07877f2068e5554e2b939564daa84d2ab667894da1de2b1c9b5f6b3da111aee9df95268b9c447a51199555623d9879f51f2fad2761192b888ad884ac226215fabf6e0116f17d949c8e8a0dad29dfc03cd00d8936153f122ecfa77852734e3335c646afc67c9ab50c422a918351dcf1881862e22357d7e3d21885cf4ff9c946792ab82469a427198953fd327ede3f9e83428fea207e19ce33288d4375dcb3b3e397af3d7e88e4b1f6355f2627fa60cf4b84d393872ca0304dc96e32421a6ef67ca29419cca6ceac4c34aaa4e712b4d7e8cc4c6d695625a76cd271e884ac218e6be020d2329c137f61beb118ccde96b46532b914ac1beae79f664139e80113dcb175)))
(br 64
(br 165
(pk 6 17 0x252225260d693644aa51088bf84dc16cc53928b89c4ba61aa9b340d958486f3b35dda716cc2eda9cfa8d7704ea7438876f5688709c34d710ba856302d1236253b44d7609ce533d)
(pk 9 31 0x4304f54688c42109b74edc7aea95b9c21ab028f5556874e109660daf9c413b7299b22b629f831392b21a7e3519e688ad56430349e15c91b219b9960ba6da6561dc2dec56abe357bc2e2b4526ab4fd3710b78a536659d6689ca715db14acde570ba361dc2fe3d554584fd974e459b4eb1a3d0d8c447cf0b76bb669bb9ecfaa94aece2ab09918197694614a69d686ecfb666c886b7693576a79110eb13bc611bce571f5c43d5bdf8c48c623fa53495c2e71f5394b74a608f5cf3895c575f1eaa67e8716e5b818d6983708841b114fc9b138939cfb1abb86e129fbf582a55305b3538e7433eaacaa51128671df4e1b896e4d226bf00db956a706c42573cb9e5549c02269b2b1169d56f690cab7795cd92ac985cbb319fec85725bbc8779e5d89ce35f085a6ab159e89456275a39f5f5691856950188cd900c4e1a93046609315b78a79e3d2adf6267f364fa94251a2373d5c277211f08e88f3ca3642539f4a25b9c8362373c1a56ad7a90e3d5c80b175))
(br 91
(pk 0 0 0x0)
(br 105
(pk 3 5 0xe7971d73daafb)
(br 75
(pk 8 21 0x5b9e402d31111b9c4fca66f1c44e62194a41930cfd8a776dc444353842da711eb9fce538cf1b45c01ad525d98fda55a6a77280d5f4522bbd72212be717912a954db8abaf84e02252dc0746170f53f23750c4ea6d1d766314a4388b4df6ba0042df7a957d7e7e533959f657c46e5349d0b6a7d64367d7eada729d5afb3d378c4ae5c3325115f68e0f108e2f20a8c69cab68809572739c8dd43b9f0b887259725cac79d5cd)
(pk 9 23 0x9c970b9579f6a8488c990ead4fc28cdd76067f5e7d5f90cef10eac426d06ab8bb6bd6887d52ec72f50d36e58a61ba61b6adcf35d7e273f4ad75286fd62355b9eaf8e49b9f874a44b0a843cbfb19a27170ebec94997453cb4fca15fbd60bae4caad10b10e406fe3fa1c524fc998b34d73f80533b4dbc4a86721afd56cb21c3ba64a311717eabf62566ed33ed0cd303255fc51a3c8a5873a7f452ba36015f8844838b5c994235ce4b9299442eade79a4665fcfda628a1abe0922b1ab39e0657c948652792175b733e3555496dd771290dea6a8a2df2c47526c8da666f5dc6a93e98ea1388c2fcf229ff9cb710a369b3cb2d97dfe402de88f5c94a4e34e7c6a8710c8825bbce227d09cea43aee0ab4d9b2e7a7daac26a49f908ea0299c6bbef2c05aa75421431fc42219fc342e9541c55d9b1d44c95abcf3ec6246bf972b))))))
(br 240
(br 53
(pk 9 31 0x395a27121d839abf0dcfed55d86834952ebd14727bd8d66a4a7ed5347f5b679f334d4fd692874a131722133134a8ac46082717bb99abb9e92e018d313c949a121d5a41c973caa4b91a7fce7d87b74656f46c4b54a2aee354fd8766abfa6391774e495c96894f47396334ea1c1e9d2127e23a574c06af8e5e40789c4d892447d34fc0f3c8f3a6decb256292bce4aff939f462131b3c6bb2c1e019d4f42143812f2219252caec38043d498bcf00525757afe15027fcb4589cd08cccbd187ec346c13245c6bb543b373450c8daf4574a2bceb156b462873f8f2061c9290ee23c80d49a603cb03b3f799236dc10931e9106ebac4de694ce5eafc87d18ec47b0d9a7f49418887e5f932197e2e13794fc4561804876299cfe83392b4c516217d9062e6b9c57e791d9fe6c2552653ca6711bec68a537a637884ea25ad4ff66108f4868a925156cb8424dc5cb2b)
(br 116
(pk 5 11 0xec190ecd0e45caf8d0ad296e7a9736469db88514d33f11)
(br 64
(pk 9 21 0x124cfdd88cfa2ef4c68935a9721da5a2e50872b1b846c112f7693ce61350adceea73d58c2721b910e46b3f1a3290fc57af9591529c42325aa6ad6836ec49bb73cfed55dc46e73a0895cfc372604f767a0ea56870d1d79c75af9f58177d4a0d0add6fc7f4bdd91474d9146fe9cf242b39e480c271b8eae73eae5775a1d4ac3498f589a621290e93128a74cc42e2634d3293787e561bf0aac6d52fb3bd5acd8a4561f9e458d9cf572cf15868e50652120206ba887d337a7e210ba38a77513791d44c0c6b88446ab52d2d73da6796a887c395c56390089c3cd39bc1b1436d0ca4c5ce0d7d9e4e24c4389cfb011889819cc6a2f75f72849cec53f55bed1b29018d109c91be7874261b155c4314e37b26f5f88c8a021464cdecd3e7bec3f2b0687fa5672031084e471755394a2235f86ef6b9cda2b349d43a4c2cdc4d30334d285cc25e90803cf0ea2abc9b7)
(pk 8 22 0xd44b4c9d71a28f066f1be284256baa4d338a7efe25bfb7112df3469ae90ea4c427569fc44cc263319e0aedd2d0fc24c55a32473f897379c43899b51b5f8e55a2e13311a28e734a9f602193a0a0373c7d9fccb955cf217b70f48c13b9fa309d694b690c667157ded73d562599b3f04bbc33ad11e7968c47a635c0bc55256ea04e68fec4217134fcf36f761b45c4aa7cd0468e6abc885cf0cab85ce36e04f4f56198a52b11cec451b94aead2b9233e25f6d98cc93a312b16d4da8b8c48c0bb15d364d4a70d45eecbb3d97))))
(br 75
(br 251
(pk 9 27 0x5987a35d28879c4a0600eecff199ce9406d09fc4b5314eee26238e9871ca2a91424c6d430e5e4e79bc84418ca910a50b2e79946cae7969abb44b531a1368950e0600e9c4083c02e79e4aeff6e2388a2928f4a45c6f298867a29a56a9640611171319e36b5556c38deae790a137679892bd463ef02dba39fd8475aa414add349c4cf299cfe56299fcdefda9c463d085bd2d0193f13791bf4672a1dcf1996e2176c4aaefb49c3ade641b8d44e28da28373b9466712546edcb2af8e5eabb568c64ed190f7261d2708fc312cfee78b9765392cfc17e7bed48648db5d5f21cd9bbc479e5a373d2736756fb11e98423905ae7967bfc5c148ba623d1b3c95d33898ecfe3cbdea707948fe42e782d017d95ba84c7f44c8c06832cab4642e53dc9f642f5e3115ed4ff3d053fca4ead119afdbd55a5228991cde99570acfea66f4ae8db88ada77997)
(pk 9 25 0x259266ab9e5cf10948974c52cd3534d1c471e648524e8c53ba3ed2bf99a0204eea7a538f56401c918d38f488e25d3d37a73c5291088a9db54a15efeb4e70b2e066ed25eaff0cb11c846579d3f0569a1cff29804a472138f4fe7111ab4c42a5d98ab46515a63521c4eee237ea619b5158aedcf61d7422fe258da4c5c9fa4b342705eec252ead3121dbc3573cd38a1c87ae42e791083294e25968c46175d09d48949610819cf39e726b83388ce2cd3fafd5a2c81f39a625033326c06da344b2a5364a1bb9cfebf7d9ae62d1bfc159a4cfb0d475d168a30957f4c6b931489c2eb973caf808a5b69de0157042035657de455afc4ea73bcf26bb10cf3e3bd65d4ff29b4cde9b828cdce715684ea715d2b6a031c8d3a74dc42ab11b6c9b72be0a85c944cba3941bde4392a48883cde4d8ba94b87f5d4457443cb85c2724527aad24a5c4626bbcebf620da43152ef7b7a927e483175908574b23d29fb2b))
(br 182
(pk 8 27 0x4ff66a7095f82743752841bbd4737e8acfaf6804b9af88752158d76dbb94eafcdc1daf92f389512e9ba8944e3afaaec07560b948951f9e231297b512ef5a55ac95f00ce5cf4fc465edc44a2f7f582a797af38b9e23260d09086fed3a2b9faa09c655ca9c79390744e06171ae42e78344cac0d2b4552eac4015389b447218badf9f5370bd9cd7c57d4ae4af5657d0e57c0127cf2c95f01e59cf2921db3091b5d442c35c899e4d728cfc1dc2e7b8842437a8864c43139a2c443cbd555)
(pk 8 19 0x73cad432b46e1abb80cea05c866b86791abe1bb3e4ccb4a6a6f13fb2b2384ed51eb66a7296590f560dd4c4a3d38948eab5b3538e487e703389849453735cb299cdad51d739cfa79f8abf504e86bf043364c53ced9849ea7536cfdcf3880c75540cec3aac95b521c7ad9a9e5c29c5cda0b9b5289c372e79d1479611a3a9063a94999f130d6f39fd41386d68d557d5a4a352d68df6d9bd4d94a8444fa62985cf4391a9641b2ad9945aa273fbb0b95bd52a03cfefac987484a74b8fc06e35179dfe84c48376f3de212211b9084742ea4754bb6417158aa375c89c25b092842566f1bd7a5d9a32e3afe3605762e27438bb930dc0c968a5b213aee034baeeb415ba9eb1)))))))))
(br 95
(br 125
(br 115
(pk 8 31 0xc46b3f7b92b8cd973896269388f730fc2ea58176f0fc88b7a6acf2bc74b789c2ea59d6c4794ce085bec9b320f04bf7258a0d57cba5f6e72325734529faf26d6e35c44db09cb57da960f12f6a25b9b74d608f6f13621c2e2217c8cbafc8edbc5b0fcb7c7040b793794bb35b2543bacf197de182e5688216171d6dc4ffbb7b28defe3787d299ae920dfb888de9fa50896625b9c5b52c228eb91cadf961fbe4cd14dbe28c83f30d6aa3f1c9b1d53f21d2e32fbb7a48f971a4b1c36823e59693aa3792a95708cfe22263f4d756896413dcf7e33abeba4f7bf1c81914169b7d89a221a9911e022915c23867f2981b32269d6c5353aa157defdce7508246669730d6ef55f9d5ce3312dee9b7fa514fd83f8a0f3d)
(br 179
(pk 8 23 0x238e5727f05b2d33c371f90abf15e28ae51cd1482b13896e4355148a4dba7028a498965728f192a460b82a2b78a40c29239f22d80caaff51ea68af16dd72cd14f38b936e545529638785294fa415dc324d38dbd59aea2e584c5cb939d457e5d3217061165f4a97eae4b990108805574a64f96585b6f5440b479270f118040b2a26732de19170c81e194e25538c9b6c5a2bea8967d209c6a216efc327e87e8a6961433bd1754ea43d164aa5c8c023f)
(br 187
(pk 8 24 0x97255bef44b3eab9453f56995ceaf8980d55fe97410b7b912c4d5dac220db1275a2ae5ae20f49ef4e454fc8cb72a8f4e69535c59a9c47f6106288bde1e9922b292f062d80915f63299c956e3d0b08b6f3f239fc46cb69ae47a253301ba8a245411727ef73f817a6baa73f2b7250f11cdeb4ca7c3209e846570be62411100b7a542e6f42c830f4d80e2c53befdcf7227be996e55738f6296f743e5d67e459516eca1e4b8f5eeb75109859893f25d3e9410cc9acc7dcd30f058f99fa54e8b466e8645d0e7b9d40cdb)
(br 81
(pk 5 20 0x11644162680c2ec5a0ce7332b2c8270433d2a02ccb795d145b4da8f)
(br 195
(pk 8 30 0xa9ffb5122955382b2d8eb737a8772fbc9775b16cd665058f5f8766b1d6e28ea878679cc25326baddebd0ee25bdad35383cca27c2e9673ba629ce1475596fcadc8735ce62db7a5da4aa91ee53ef410f445ea9556a6ea7079bcd75342e7305a0dc54a52f1657c4baa2583394d26a736c29138fb4fcdd4eea9b029ffee7bdd8fbea39fdf6e0d89aa9aa7f57dea26e73adbec06c95ceaf9cd0e268bbd05dbbd973554904aa7d57027d5739d5a6334b9f44ca2b723)
(br 59
(pk 5 15 0x83d557d960afb6f60ca585c3a5e9dc548255399ef7d1c544a5c529d947d57)
(pk 9 26 0x38c65cb53f417bdd22dda7bc6a8555da6644d61c07f2e657414e295fb2dc2c7e45c5758114a8e891dcde9b135c69f9f907a1571fae26b80fd4b16f55aaf918e4ad9708f0e0db56e4fb11dd468f15a1358b8deeafa935c6417fb6a9b6134fe293668b8c8dd2ad3a8e41b4bbf75fed2e4eb6e32b82be9bd2081887b923b88f414bb8c7e85c1626b6050eef7ba4d706c64fc8ae6844d4ff55ed1b6c3d2c9436c4625a0dbd11ee57db4c65d2c33f76e0304ba585987653992a56e9867eeb7154961367ea422e7e52f4ccb0d2a1fb94e623c39221372ca5e685c4b9b0f7bb1993fb767c23ce032edf21725c2d3e0f4a29ba02dc4aa3f41b5fa977bd2d03fa5bde345aa62f5ef7fb995d0be1c177f0b965956cfd1c30a0591c2eb901bdcc52e9b29116f34c26cfce6d512e29f429639109c4fcdb0f04fd229cb39e29fcfbba6b0fd8b13fee3ae8bd782a96834e4fce57194f5a394fc3ea0fb9f64cdb09bed7af0cbf214a5df9304713f514fe0a9427deedeb9d169c14361192a5f441968bf2031ab7a8a0fda8c4e29f8e41b7bb4497a411dc8e5444ba7cde5111ba66e52d5c396b96e9fea868994fa2b541e3f2a5d22d8cf08c33e2d)))))))
(br 173
(br 160
(pk 9 23 0x358cb5df482a6b569a4372ce8367d8f8463d3e9843d3bf8985db2c44d5f2c731130be9234d68d399ac8994f212cb6982a53cd95c51851b4419d4e694d8d25acf85cc9a2cfa7c291345d8e426165889ca1f9a6151e31ea2c934908f484e1fbfd2a62c7c27341859fea79f9f607e44ae53c26d3f81532b93cb2c339f38c6ba6312b4373138eedeaf2597db2c32449b171a17a4ce6ad61292a7689b2d998bfd16cbe229509d8e438598ee9025672a94417fe5975d3605b6817b5538ed973f0a086edea51054d97182e4faec86ad266cc623f0b08b67fe658d087e99f8270fc4d3f7f4a45948ffc709f1c9346db24d393fda92428da37727db32ca1816870f6f1b44c7591a1e3b86e7f26a721c4e249368b6a9b054e6c5a438084f936ccd368ace1ba6e7caec86fa2c887b6cd426d14be4ff2c791e49a28ca55ea177d9db0b309a92f8d345c692595cbd4a61b8d4fecb7290ea76b16da184c1d7b6a139c53f65b7)
(br 180
(pk 9 36 0x2ec435503725e432a2fb2cb44cfff8274aa90c915c828c1ecf93e35ef238c828c6e9b2393e44cafb5c83437e9290779f29d334e2dfe6389c921a67d4ae45cfe1c16f10dacdec52ae7110f0e3b71dcf5d699f7299f5242534f58a335d36e566ae44227dfe2eb2154d1e9430c09ae7f4dca30670cd1cc4e5211d851ac8faf5813946146f58cd9a4792613ca8fbf199f3585976933f1a637ac9930987a51417233ebfc8437165a21b3dee411df090f1844423de6c465aa4a68e64216612c9c7d34b2e4172a26fc63d6461f9ae694fc3768944faff67c338a4222e0f3c82d721419c236f4a5419c69a805ff85d3e3310d44f5bd78c70b575688635283712d356685cca0b35c2cfee427bdd9ac6619a189fe30a31b937b95934b3e21fb55d3ef2c37bd87ebaf7a55fea682bed14fe01079c6951a9e4fec3c2173282d9a13e6696b93135f445d9644e6505be84d73f9810656d9954d0a30f05a18d176d155388673d623837322135db46d067e509f434a3ca2be859551fe374f84ecf9fe94a3ca33dee46927cd7e30684774ff1bfde46b88eee33d74d3fa0b457eb140947dc8faf210fb59f0dc7f4cf9649762cb42bb9f4d2f6928c0adb3d75fb7)
(pk 9 26 0x39bae7bef76684d25db5bfc372c9c6521b80586652cdb8960a3b73326cfefe80db7f287a161ec5176276c8fe441e86c28f8dca2ec4efb111705b3437364cd6b350f55a1b82cfe9a134bfcd6333c9948c7919df0cf5fe1b9ef6e8a6b0591dc45f4cb298878e0f2dc687a6a9f8b5b56a18b27aa7389f56ecb03714a7ddea56836bb38a7e230dd068af531d960fb710c19d3f1ada0343c5b89cc9b319e1add8f7ddf288d0c65529fbd50e56adc376396e530dca58e59eed3f7a8cc46421087b5fedcca22576887dcf75318f7e964db3425b63d7d848888cfee93592cd943145a234f7388f55ab7289489c435d9c44652210dd97cd63335087d78cb74fc2f4c0a087dcf69a4176ed46a743134d38a950dc28f1adc2e0134dfdb553d6b341a0b6edc174d0db4ded2d0089aa587e22cd7f5ea9fbfe4988d0b3e1733e12d45b50cf51e43332ecf43321b8c15455359fad36a437186a37f69a1ca635bb10c92fe5233b710e5b9a9b65ba889c62138cc2ce9199fc69fe357498e3fde93302c84f99fa5)))
(br 113
(br 215
(pk 7 21 0xae36c4fef45b7bc6514721c8a6be9f82db92ec3d38bb413d22f4c33cdea514e834a0fd4ae84fe1e58c5961653b58ec6b65698cad38b84831ddd5b662f7b719a37de5be1275d397672552df2c12cd74a392a8fc265b940b588c394337a6153a60d1cb28c428c5ef094cf49550eed35370cb734dd4f5b4cd1e9291708ec237321)
(pk 9 30 0x6b84e21f8dbbb328c387e90d009eeda5bb42552ed64d339d6f8720d4977728a177539d043ab681785ac9f8884b4a551af4efce51cee943a57ba2afd2ab111d3869dd85f0828db0088ce76b0286711e546bb728837dce75551ebf430d5c64cc213b73b12b877b954760b2e1b476972335a2c823931cd10c9fafc9a5c5f2292889fdc65f992e858969a412951e9705cb309084ce943f20bf26125a28db0088da66261d945561d85c6ff5bbd55a736b1a495b4e717c7621053d29c6d07e2fa50b897340fe30f48c17751b6255d5871346daf429d6f715d0f6e22dd90906a3d9ad3108273f9372c269fbdd1601112baeb4c9d6168a00909968a73841462683729453f2a9d6ec721fc7f3913bb00878a374b261cb2df4c439703c8457cd0844d5d668be612333eb763cae181e3891119b52e59659c6647aba190b45459d8e27522b6a7ea71ea5d94058f5771fd0f76333abdcbb97624a816257487b68c92a6d8ccb21b6df344b96d3118678cf7096958ee2aa765b4d7686971ad7))
(br 191
(br 165
(pk 7 24 0x4d9084ec7419a5a61abf2caece2a70de21957adbc98a5c46fa765a28b8423345858a60b7d67718ecc438fc05a28c85d8766aec98d38cca6b8b3cf9a84f9310588b34dcfa21729679c02c84d5ac0b3d10e1f69c42cd0d27f9ebe0f43d0b67c0f650d43bcff1b1cd607f3df98bff4d7510d7cf945ce625324109105c4e59d7416e719a9ffc7d43)
(br 203
(pk 6 23 0x5deb5dda139659a17059a17b4d71134bfdce331a9057eb77a9c435055ced16390cadf5156dcb76b34c369fb686513b1)
(pk 9 28 0x19b7bd49fe3adb1936db82c35ce9b31016de62f568868cadd3f351cb24d2590aac4d6fc996e136f6b1647bdcfcc6de2c31edcda4c341a0b35165ac1b3613976a7a631346dc597b526fc3767721e5408556dd2f9a212fe8afc436e594921c377f4f509d76474316e19e4be4c66e727cc26de56a36d4cf8d582ff2dd893f9bb45964386ed70164d24bbba67e0a8d75f9986b368b2190ebb09b10d86a6ba881d4a459965bc8b3247739a8b36e924c3767721dc4131bf4c83b96584867d7b49f365cec1ad27eb7af8b966931b22e530d38836691abd5d7379676586e43b3ebb35ab56e4309f8cc70bb9c3f19f13b8dfe336f444a6259f50c16bb4528a0ce67103edcf462757498206b7859e5b774ab3639309a6cb27559c8722dd71b42dd3ce13790effc524f86e0d8679d57ee93306f181bcf813b7837b763b8eecba7574965068a790cedcf46f0f5a72c10836877d0161729a2dbca4ca138cb1d966cb661fb9c6613c21b911486888de4d7643b8fd475511fd1bc856e8a75130d71d68276ee707e8d793eb2c44d26cba4e213c903)))
(br 175
(pk 9 27 0x4dc0cd70cfb41e73bfc2c6f6ec0e0967bd7640b699dbf27b4e09b6e3321f25a93ba0dd971bddf9a706ca86446e41b6368f02c6db78f6a89bd6e2cd1d3e0ca7cfe2e09cd9749605ef961f9510a0be9f945db3deddb7190c4b0788a9cdb0db2e45fec89f0a6f097965fb16a4e302cc8febb4b6586989ed1f9979a6982dbc522e27ca5858db29a71459614d3121b628ba42cf6ed43c0f65e1859b213e7719fdee9f9ce3f27ef75e0b4ff73bdedd86470ce58fd0b74e0917c144b99c0fc2e2c3989d74a626a7ee73f84b0ee48b29ce625a8fd31a2dcb61e77c38de321ded49089f53b9e29ed1fc35ea16c89f90f29c0c5da0dec8770663a2c2c0d26eb9fd9a5e84cab45c2226b0eeb94cb51f9ed35d7e2cf2c311b14ec8161ea4f69082cc85ea8b16d3f134ab4c3406223baf18644db0cc18642d1432a4961d90309c8829a6191131c32cc1a3216140d6836291f7b846f4cc34c10a3f541a7ebf2db715304d743bdbb959f1886cde9ae0d8443343fb7f58de8919fb86da18834dcd0ef44c66ffd7af7769d4a5b059f1b61d86c3f21ffb8c613e5338b67e77ae75faf7b7feb3ee321e2d57)
(br 182
(pk 9 32 0x1b90bd472ac9bc85376b9fe947dd72538945359cca4f5b6a2e59a4f9c211543f454cf2fd4728a6feeb6cc30f7f849869695538198643738508e3f7f4d3198303c0660964f712ff7a945c6732921a9c15074d0d10ee5cbe5850636d14354d294a86e4d5c26e20feb4aeecfa185189cd74dc35ceed8b327caf5a1455a879613719c864de035c83c25fea728b2c3487bf0d6a3db4e7268b534e6bf0b0bf4a2bff712cd70dd4e068a0be02336987d609a48ee2cc19c9f7b403bf3deed15fe5db98cc7d0a1b933fa3054e514335a5506ad7931d166b3422ce8ebb95c42139e57e0112dcae739c9b8dfe73751ed59395ee6bb3e4d9dcc73213ff458b372691faefd7b5feda956fcbfa716675e717387cba954676d84dca14ff1f5ed2cce229751669d7ecf8a35b6727b7d4a33f)
(br 105
(pk 8 25 0x1f85d912e66ff1caae38a45cc72185897396b05c16da21d64c5b9f30da619b8827030d29a860de72b5ac0361ca65c0d63cb9ad84728b0e74de69c3c9b71d84a27e4edb1c2d9f45b51b9e7e6195a1e76698f24310fb27f137fef49711bb29f6acb475e3b3f2573e95b84c3818dea5ce2189ac9a6a3eef25572866a2c26f6bb2194cea313909dea3c8e6c206c3b885c2662a4c2760985e5ee47d576587267c9e992e3cb34aec234ea17ad05597a73e889047613c25c81bb65728fb827eee71bc0d678c1f9ee652a795d379eea61b8a5fbe98e432c269bce3826f50ddcc2c5dc9f733a8eb9f73bde7e1ac2cec3b21fef4a6957927f847e40c4d111db2c4bb58581eda3567)
(pk 9 29 0x1c6325dd4a2e3864439a5d7887268459a576d5142203c3ce0890e13ab709484a2b2c968fc5c53cf8e722da5d09c2c970e47e0feb5ea258044c5021b9b5671d926031d9c4ae5eb0e01d2c1e23ca5d75d3cb2c1962ba68bee69ae42e8acb108cb35eeeb634c4f09e5eacb06cea116238f4c4ce52e6157058d308674cf2b92bbded2e21067148a78dccc759d15c10a709842d72cb1408cdeee79f984e226976b17e711d90f0bd4feba17199ac276a3739e52e6385eb49fdc95d14972706348cc4b990785d72525703c84d30d81e571bee0cb8f4c4e15cd686698895cd72e13bf86399c30bad6d9a7f0d41f5c17668089602d9f4366b68f7b6c7bbc84ecb2ce181833ad7545c3b0c664327d72595fb948e62a108b9fe9c7a8c0f59ce30ce61bda4d6d879f20ae44259cae7538df65c147eeda52bb451a5ac164c71b05c423adb06d82d31b837d43a84deeb2a760bd4a26d6586836bb9f861934d6c45729519f1bd576530b832bb26cd7aa54a6b90bad6f2fab336824c722376d54e18b78d4e3328fbcbab4272905a2b16f))))))))
(br 115
(br 125
(br 117
(pk 6 28 0xff02f9a93f2fca5ebfdcead0dc66bb4dc060dafd158bd5ee4ba1a96938d75f9e8e53f57daab7)
(br 92
(pk 9 34 0xa639e5fbb9c9b9f89c51d98967abc4789fa591bc727f2732fec873f21d99154b64b8b8a662e9c311459f697da8270b88c19d3f1c989042be50112e56221ab78582b976682d6785d167e52716d4b0082d3fb1df6f91bee8264b94c0be380958e476626f8a4a7e5c6bb244ba2dd916cc152c931b3995ae8f4956e1e3fcacff1e84ed54dfdc66baaf82dde659b3237159a9fb788aeca63923af22cb8e56ec44baee2d9e8b3604ec5b2360272a4aeda375d5a9facf43936fcb54014babc7bcbadc4b256a31fad53d02fcb8f43c7bbde973f94fe28b63b009ef6e43ab345b8c47fc8b8e32baae118353faf97d94d8aeb9588f639f90094c0117190d488cc2b26304e51c4d9eee6530b4ae41118979cf70105f8cf503b9efd700ef149b3931eb4f7b7136449a482645bc11a99bc467ebaa41895b8cfc8376f2905a5ec1f2462af568f5b31ca6d9649e903)
(br 72
(pk 8 29 0x6398bde65d1eeb9041ede2d9fc2e2236d16736594d35b67dce331bd82ebb6a1abfbff950ee378589f4a6ceecb84197fb08c82ef52c228e325b8081e493121aec26d9bb36f364c577eee71c9ee4d3f3f97611b1358e5ce272eb918f774fc8be5fe07dd16d0eea5804655c472bd9e09c7f65db97612edc66c707fbbae0b2985c44412ec3e5cc7d50c808acf43e66d478c98e63be4fe5ee5c93cd6c5461eb351c5b24e2ea5a1dd678c42ee77f88f8e55db928fe56a5acf190f0c80bef8c92012997a1b90d7e415c82d75d2223952d967b9903)
(br 87
(pk 8 30 0xa8e48f401bf3e802862636d1b24e698fab148749c1efbe58827249d96473f9f946d2529a35b954d09de6b1e9d855a0919eefb363125fb149ea6390e7fc9b72b68cbb9a7bb596e7a2e5bafcc42b523d6a8ec8710e955c1d1680b12f44aa5272b062aeeb94d77157e8fd119f64bed72cb34ba840b1c6adbc91e98e95a326e6d856ad5b919ac9a0ba6c7a7f019990ee305251623c5b05acd764fc8e40626b55d74705a4e494a1e25970aca48eebb1c0f1d8974d1eaece089a9b075b810dc02e719ae4ae5301f192eba270a4bd0dcc10cf669d52d21f1cc77f5cb2c6a55382259b3f293bee7e355c64a3d01dd3f1354a4e448a68df274ecc8a8e7e59dc061828e370b974cc62167b9e88e942b09d26dd27157ef96d51157b3f6f)
(pk 8 31 0x15e8a577b8a6572925311065cbbb5c5b1be2c46471304d5aae8b1d98a8b35c1691636204a4b50f48d89a425a8201f7cb104fd16c6f291706eb7219d09a45b659bd4c4b94c53909b5f22cfcac520cdbe5c5b05ebe9f804168e4940644473ddf4c82b4bb8d5a4a6cb9d27d99c12d4023f4651440a2cecb700682cb5b918835f7fb9c022722fd87f299cbbd867ba5ed52d272992e2fadfdc476293aec465b9309c97334fd16ebb78af2d13444760b464f696c4bf64559e99c04205f91045c478599bcfd01bfcd91b0f495d)))))
(br 117
(pk 4 6 0x455909378832e3d3b)
(br 113
(pk 9 34 0xa44e3519159274d8049ba55f9044b562191b34cbe56e609d331e2c37b05c81534f911e8b4dcaf20b1d27c2e57f12b088ee813362b2576d7596762b21a6dcc479bdbb64abb66b1c274fcfe3b1378516578ec1d6176588f49d759a0b4b4c857a64db54c5a672075948add535b30c3b986cf16ee6633959bd8ee8f2adae2ea90995929fc23cb1d9d794f9d18b713bd5a62ef1506746cda6ba674a7a158951c3c7f2fcf55a2b25970bb1db9ac9872d5f4bb6a6d0a5d2eea90c141e7557d1b35cdad65d0b8276e1720b9db53a82acf2cfe31fc88e6596dec9395b4cbb390acec017058f840be115858172e02c8d6e1e3dd5f05c2c70ba5c4d1b07a525c4d5abb698db6ef91d46527250589c30e6641c80a90cf72a2ddb250788e159a0929c749c5374139eb968b3149d9a161bd8531009f2562ef4693b9c72a6b35cac71182e7e7f0a7a4ffcb3d01fee252607be4e352ad05971f80fd2bf899baf15befa32dce44ba64fdd52e52254b96726edf1cd1e7ccb4bb596ec7010ffee7a0b0baec5)
(br 173
(pk 9 25 0x1865348a15878cceb24e15a3c70fc6a1c6164ff9ffa0a3568c4097b3384699c16151fed702dfd1027acf20ff478426de69eccec97a17cf7e1b19c6fc752cc387751e2bbe5c68e275abc5785cb02840e1126202a4c72f50dc2f899e398a5645204132be516696120bb42bcce8eebfb88f9f13ad64ac8bd461413f7569460ad9f7feac8e58e57010dfca9d6205a60d8e54be304799e2a9628dcb6e45568409a9f5ea9f93f06f3e21958733ac43b710d6e9f8adc623ffcb05659c0dfb9cb6f966226e30ce7288619e7fa37f296e153fcb00a96474387fa8708ba45613f33ce9622cdbb3e19ef51996f7674a0ee27ffc024e7584c8109a18b25edef1353f29b4ded0cf239b49f74aa86d1aceb715298b76a2ce090defc24eb1027acd619ee93dfeaf719ab4b7625bcfc9f369fd37bbc5dc99adfe3302ef5f182ec4ef5d86e9f90e7f5a65323533667c6588d54ef35c33c8734cdd69d22314e382cd7760a857fe1b8cb9bb7342867d08d6e010dd56355d887b3055ffb02f54eb4ce9b989e87791096cd744cf52dc6579b09c4bb73fb34a6c761840f48ad33a6e13ffe7c84c92db6385a5)
(br 179
(br 89
(pk 8 29 0x10feebb2e9836eff2a9546d46e37fe90c2e0b09c550310eb4729382e398f2e4babc12ffc90e3fc8dcad8b99773381449b5b514b658485a29829584c23f878151b65ae88c2e4ce64cd0b4fc94020525c27e8155c4702f3448fade26edec2b7792673cf5c6f60a9f9bc2499dfc94d7149f82d9f391f8617d0aedadcf9250ffb8e17c20be441c2cfadc7eaf5b020b49d96de131540dc6474eb702704bd00edc95855e31159d40b856e4a79ff36a232aadb3c9b43f3fbfc4dd769adc796f050f0291ba58176e573cb09f2013789c3)
(pk 8 22 0xe30a2b958023796e1b959321c26fe88a56eabb63db94d72476588954df3f1f262e084655ad0c55a56722ba19ee245729cb84cc4b5218672e393678ced996a4c1298ae160f3fa2857336b08e6616591d6a571ad3b94b222b9c0bdd3fc273b688f6e146f17c0230852d97e848a6bb620116d4b7c8dfdb02c0226c677fadc2b473a80d7425d73787e1888ad14fe4ebc726738db7ecdc163b24c43a39fc0dd70fdfd601ff85b76d9a431662b477228aefc7bafcc171ea3238490c061b167b1c249bfa053fcbb3fef521d769b8cc0795f1957cec46d5b8068a7ff7ad1c80b262689f522b02e14dc1b73cfc7f91b0fbf5741462165fa2f9f9290ac6b6eb88c24732e668564cfede3f))
(pk 7 30 0x24bd2cb7b1c02e7364872758182d748e9b3fa60a1c2e73452cecfa6e692c958d9c23e8dc15b3e4c2402c70dcef6d056dad36190f5a37b31ff31d2e66313697ac756dd8b2261ffa86ae37ab58d918b6ab445743f3d1d67e2b586334fe6c7a1f904e6e33ebfd33a5f2ccbb7))))))
(br 111
(br 125
(br 109
(pk 7 23 0x57eab7a3f4430a9722879c4c4464708dbc891b79b2aed05456594c19c8a96cba7e258043991a7e562e414e697451597b3d64c19eac1fa1c9515879de07f8e725d88c8a6fafa19964f8e3625657e7e4fc33baa084bba45062731495fee6cbe0aacdee43ae5c62241823738e3f192398f74476f45c9)
(pk 9 30 0x52c2b6f0509f5b11540fdf5b192ff2b11c998babd5caffb7358f629fe1fa6e33c8a921463d2da46fc32498a9a677a959de6f1a9674abfc7ae059f739ad066901066a54df171e48d495ef4d92f82ab39f8cc52e489c491ebedfea5c51984ed08de3d438e392c721c274eb688db0fc920a9b68d2d147a649215b7c58820fba22250d67ca0dfd1d3f4d87e0112ddb9354afba924cc01950ca1c4a27355a10548bb33547e63dd1112dc9550c11e284e968b008ec0dcdcac1fa505146ba22456f1930c5b45de9c40b73ee07e9b6395917fd0615fd9ff164307e8b5a7ba55d83fc30adaca6379e95f568561e14723789c6f0a8cc0f3782dd112ad0652d29ef0ce8a39689c4027d13267bf38c8c0b2421cdb7990e4ff5db8c946a11e2aad0c668b057df66451c6263360bfc65ce61ef447246a25e538fdda215fbd883f133853a88d0cfa4a1cdf866483f830f54c4b76e65c833fd7ea6a3ad0ee5aa8f7bc8603b994de2d87e16cbb3dedcbf9fa5c6f3d8d90c41ab1fd29574b2fc963f8ac460779b1aae0766af3dfec4da9dd1060c7f6b8ae31f47327fef410a7fc9cb))
(br 191
(pk 6 25 0x7d85717c6921df5c9b2ca525c64be0d934dc9f1d8cc2beba09ac3b6f027e3bb28584c11bdb4fb9fbd41b6e31afab4add509b550c713d)
(br 113
(pk 8 27 0x1160c6427198f4e6cfb8d8e0abb8ac0ab23fb58b386550fc1b628ca50539815648a43551b6348b4dcb626caf9646a0c4b8a7cafd84e2ad15b8d0407baafd0e1e82bdd8f724dcff8b96130b06a6c049faad96c3131122ac9aa59078fd1b69f9c5a2ab31028962b68d2ddc60223b0a5494025b27e22a3b8d662cb71b4d496fc1a0f56a6e755f959c9144a7bdfe2c45a286cdc28b64ce1e7108a9f23acf3e506d1ab413fcf46d896fc0f2b97)
(br 209
(pk 6 21 0x439652ec39d48ac4639b65b0bdaa9e416b907b8d16c2924c77aa9f8cc5b3af5db37f9ab96bf)
(br 212
(pk 5 10 0x2cb8c94e453161104f6e6b4319916674dc76f7)
(pk 9 25 0x1ca07d58340b0d39054a2502c2b981e0d3aeaa7201b7016968d2c889cd9a0599d96ff0097a472b03cff837f0281f2d6d25c482fc5897ebbc816796f12c9732fa5c685b65a2d497b5685b835ba36056f54b2f68e16df26f54b16c1441958698ae94b0a8eceead09b7c51540a8a8b3fdac36b767721c2c261a3b6f516ba6f4fcc5d707b8efc6f67b85c218e14decd268a244fcac63152a975666b39807b1c7059c0aa8498f142a2dd716f3f4bb0ffce501e15072fc672028e43f31e2a672ef64bb9896316f22892cfe325e0c97717f22c26e428d2ee54182dea3956ae4de0c1972b2f66d942b761434138c03686641e92614599e79058d228be21da14583297fc920d8a3d21d1c0236066c8b9d6718c8894c568ba588130e871fa219b6284c5f6153ca0f5c8891c65842316d131c2c05c7520923948be052b10c1b9b00a564f9fe9b23509e67ae444168b43815fe120b419251d9a057f18168b0fbd80b241b7ac438a568ad3f67d16f51ab680da6eb252150536f363b684e445930fc72c243b106b088a51a6e1467250a96e3b873ca7fab90790e3c83f0a4b6a0b1ecce06752aa7f88136a6eb9cbd5))))))
(br 91
(br 145
(pk 7 25 0x7b8794c2e5eae9db46a7457496465965228cea5c5ce4746d9af7afd5af72b699ae12323179111a0d52ec82ad9a9d9dcad33a36cd4535c246445ef5f9274db479658fc0f4aed9ccca9b)
(br 113
(pk 8 37 0x19748fe8b36b76ccf58b6139a1f77f911e7caee59970619e66935352767c24b29511638ec565225419ad4d5d9fcea15b2edc6bcd1db1c2587a6650fc74b0d273aa50ce39ac56d30a0ad6e15bfaed1c1482053b0fcd635aed87208ec67dc3bc7328b68a1e0979ddb475667ca6e6b419cd7767c87055fbf4adcd08678ec4d74c5276ab3e73baa5322d9658e2b11459487fa3019f49d5870cf49c47b669baea0dff2cd6522e57d965216239d40449c3f0b4a9f23b5b9167cdb616d0e73ba91cd6e30e6a71cc31720cac159d5877648ea43f0b8c8788e5224126399cd31c8e9bd30c8ad479aebf71b4c459b967391c2e49f1c1e14476597a938ac8735b1dfcd3136385d2a1fc539)
(br 77
(pk 6 25 0xc93716d0ef7d714cfd270cdd852ab1af77f2765ac324574bf4ac76c33b24b966f7a62fd2b11368b83734de65bfea83b103971413db16c8275)
(pk 9 32 0x322634656ed1c939a0db30fcc5416bb6579aea75d37848158ed984d52225552c5224324731dbd12af4ecde374c0f170648ed9bb62387e99bda30fd4b118b009776996c9f8261565742473d34ced1a0dd9110fcde051a3a5a3c3879541a938c8c30529394187e939bc34711230ce5d2336774f8144ee734cc98e1c52c2b1eb35fc900f1dae9bf0e523262afa0f54af35c61e1df91c53b8a7461d94f654b0fe2c8b2d8042cd34fd74567c896d1a5516d9bfc4080424d3a5c500585614e2e33909a4e0b66a9c69d22624526a3b07215bdea9aef791f0e832a9bc06a0d4b35cde47c77be1c4c0ec6f1890e67eafe98d6d38af205034e44b15b0c7a6bbb64741a8f05533b6605aa45bc38885d74de8a0fc19c3a7e6d619eb6d4448e142e99d15599f2f735c1516d2e580b638502a94502d7e4716d5e7c84e4ee13e6d0ad603cd65bd18447e05f5d5a2bf2c238ac2a18a7dc1b0682450e3a6a71a75d4b29a609bca29d9653f310ecb652af918bbd31921bfcc4d36521dc6172932cf212c33953abe4aea02d2c0d0791f5556d194cbd39aeb2c645b14d28f2463c9585f0e55452c99402757f))))
(br 125
(pk 9 28 0x8e23959554b1de9904c5ce8a1fb1c2eb919255b9bc579b614676299d7228cd26f1c8cb1fa544249051fa428d5512dc4e098e5cf4b06c868337b4d6eaa8b11aea7e167dabe629fba8270db09df959cc95e356bdc4d154f4a77f095415d3fa85b5304d75106dd6a1933e98ad7b9598c914451d3a587ad37af7f9455a26f73fa4b8cff312b8d916648d86a2fb7928924351688b76a3acd68b166daaad4e14410648e9c3f52f0f2e3a933d382d5d94feeef0452b7335a0bae45972172aa5dcc14d647a73794d1f816058fc4e4fc86665348a57ee05934071b7629757c14d6d550a29291d072a6f7b89a104e24ae6569f9329c17a628fa5baf2a9773ae48e3f417d043f732537b2567e39934730a13337b856270af4c13b4d3f2ac186dad42b8b37c922c3569a29589dd520564d3adb37f8e55a3d61d4219e6b84686511058210ec5bc41a589a07ffe334a9ac862337a0dd75dae9cc5dfb9f64ec3d3847b565)
(br 113
(pk 8 29 0x250ae2c9ddd91ca67669766ef7a24353aec56ead563c1afc7ff787a767bd54a22191876e98a3f90a2d8c19d611b9886871a3a617131e9828a6d8aa82251f872d64516e95d9450877f7d3851ae76c76d51e7316c3aa553df91b41028e936851d9fdc6bf53954fca0d5882439d63e57e870bf4b6f7557d090e9d653a19a6ecb694e82daa8f36c2b36d6ae98eb7e4634ab15e5b8b66d391d8679fc5635c6d50cc58f5d22321c0436cd3258b0ba7586db99044d1e906d185caa99e512088c6dc50fd487aa715bdc5185c72626b85787142451e91a0883ebc3d7b988adffa1ee7b762b3a9ddad6392ed8d39aeaa1e898e4d772988cf2ed7f5a15a182bbf1e90d44a70a53a597)
(pk 9 32 0x22628a1220bfbd55a9f9b56e2a986390e27614a4414705c572a20887bb8d02c58825b346272252ee81a150605953e575d259c6185c745b6a1600ae9b46d009146d3ae9c0b1f8477f2882ca5bc738e59f7652e9fa0c86ad7f95b6a05d3bdd74fe05b7c50aa6d0bb702c7605e3a9c8ead719bd16437ba5f0e16e72828a24a7130ec2b0eba6feb87f5161d280b0a66481a4309c2c25c63d5b9fde4a5869fc7952e31347a6f0936888ac490d0b0fc62c779399fe44c7550a298b2dc2b8b0124a8f09398f5067f470aa16938d47a47368292c5d525ce2133c8ac143761deaad310fd066d3dedd9a56cf9d7ff02bfa8ae3bb8a8cc276772890ef52cebb1f414e46425b51b6dc2c2da291cdeff1b60c243f5238c6adb669f295618722719baeba7fa71ae96483f1a10139c5ba40c79290453fa771a08b64711a5ee4a70d377b1bb5ef699e6f554e667738c21b8cac34877b8cdea38dbabcb7dea7582944b7c39bd3f0a34b4a76a7920aaec1226cfaed3f1a9bd4eb705a8b749491987d9e989f8b78368f4c8e36aa9cc57b5904ec1500bfdce170d22e39882a9d7241944d93888c8771ae42576a5d4a765)))))))))
(br 119
(br 171
(br 114
(br 115
(pk 9 25 0x667f76ef3e84fc5ea071aa3edbff4ec82f315fd21d919ae3abf028925c4d1b0bb95db17c57b5a9c2395e768d823d5f743bc700e76de5d0b5e69b98e1355f24ba254e11f7c6fc749c3c5797ea67457a6d276b1f18e9b85c7dd96153516a7359bddb07a4fa30ab590ac217c757e6bf7936c722c1e0751e7c84d051c9b238f92ed363abc4163d389b9723b5b08c4afba5d46c4f3b6111f7cf935bdebd0fd05a3b02c3d679f2d379c9c1f7658e74051d3b20bde475312eaf059e6df3a4dae8e9377f84c8563aba4eb269b9dea684d1c4798aa9c3f63666fbd7e5301f1c8b7c917a66f8783ed6de5d03a7595e0f01f7c4e182e9b4dd8e9f98f7765f5341f23c0f0a1673aca68b59ef78c8f65e315096f9f905a976cd4e16b6791c3cc3db37fde11e761d93f4f199780f6fddcf4bb592981762baf35dc1b9303c48274c971385ebd29f283e7cb0a4eed91c4797aa7298ccd8f909ef929be25e6ef13c247a9b8f6637e1be36092397ceb236badf6b63)
(br 120
(pk 9 24 0x1ffb11ecd3b6385ecd262bd640f920d9749c3b3fcabd2711f860dec81ec62361a2047aa3c37379f9493b31b7b6797e0e1dd352e34bcaf4ced187c3d76e979bb67052a532cb1fde5fe591b1f67635ac26f35f9c10949d2a2f0ef1cd674239d8a31eb1e6c55fbc4785f334eccbe97337de1abb491780eeff24763a9a9388fa3cf79ad7ef368ddb27bd43707d1c949f3d7643d877688edd046f0ecf47668495e3a23d742768ddb498b26c5e1a2aacf49d7efb3b3972cdec92c9ef6b14c9f07bde741bd945e106b1c24bd03ce80d075fbd27440ebde88f248f47c5e6f43c32f8db3cef6179641ec6760d6f4283b638b0bee82625ab1a125e927baa7493dfe61791e535fa88262bc7d3f1c8498c1fbd03caf26c9b46136785e7a077994f0c591309078f793c30f84e0726e1b899c165f0fb36e94f099)
(br 107
(pk 6 24 0x17828bafc1e5e99079823d28bdd2d3bcd68e0e51e4e07cabcc23f8a5564a612553782709a7c7d75961a35ef916bf5d0f93e1acb6fa561)
(br 133
(pk 0 0 0x0)
(br 62
(pk 1 0 0x17)
(br 117
(pk 6 19 0x6e5ae81eb532d5e939f2cbe3e7ca9aaf8bc9e0fb7e1459d91732ceddb0b397d4cc20f76ce4a6ca82f893ade88f)
(br 105
(pk 8 25 0x8ec75d9ac2ecd4b8130f8d85ceca6238470f1d9329aed9b4d15ebd37aae11b0b0d85fcc47391be1e26855317aa49d8f64c5199ceb6cbecd0587bde924e9ef177994cc84b2c4c767bfcc470b4f7e68767259f2718b7967e38796795e7a13ad9e7478af4fa75868b45c3bcd11e5931557d27192f42c0b11cfd5dbcce0849bc752a0f65ef49b8f7338720e4a81e4726f31cb58fe4d6cb3ad93e6f4eb7f911ef7bcc72071da0e18276782d4cee56394c9f0384a4ecb378ea791b51e55b5877ef05e9d9699e6c412bcef066ac8dc9358bd764c6bf78d7e625df92bc9f99c1b9631091d4ce7e63af25c1cdf13315d88f25178f49ef39b059c99d63e0993cb29bc33f909c0e9d60b35816de1223c266b95237ef29bb63b8b)
(pk 9 31 0x11cba19c34db7a2f02a724f0b34a09dbd2a5363a75b2ce95ddb3ada8f03c2c275994ddf6748e5517b7d247b3cc3cdecb32c6bb7840f31565b2f904deedaebec345cc71f12a4c9d633257ea757834263e0711e1707c0f25328b3f2cbf794c82bf07c33766d561d5701f17f72e1ede628d252a9727b9482edb2f95c170b8d81fb842a237986926b22f32921917039bd60bd7817caf1ac729a5bca619b9846f7ef510fdba0f878373d097be2a84e3d7f959ef7039be1b659642e536f459d3941f6f8bc9beca6078bbd783fe6cb5faea7aac479be620e794bc6574df11935fbcc7b55a526784c1e7ea9ac727cc765a6f9567ae83e2e0ff988f13acee6b6ed31d4d4d85ca04a6aba3c394d8d311a8f6bb0ba9a93aac40b1c3a5e596125702df264f07fcc57dfa360f11ec30b0f46f61ff7a8f16623ca3c2d743f43c0fa33aac0ffb46c832e7608cf780e3ecbfe6bb309312d2d17a165702d4c929f32e6c5705899c92e575784d4d2ba39d4a9e775ac2ff0b7ad9a2c79a08defde3b49cf9093351d8e138792a6b1d8ef68b7f90d81e3b03cdb170ec3b0f4a133906dd9e40a6d96741ade63a7f64ef))))))))
(br 204
(br 105
(br 152
(pk 7 20 0x6f47e936421ba672990476ed80ee61d9ecb3cc5c76351d699cbd27c42cb20bb6164bb4ceb666f7ec3ade5d0baec5628937db666f2e85ce99ba6ed88f0d91a76133aef878f7a8ca81aeaab02f9c0eecaedcaf3490dc2bb3c4223da67224ecb1f63)
(br 180
(pk 8 23 0x16364f79ef3b8ade850bcdef0da6eaf82ad31cc6cf595f06cfe55af37db0e2f0f1a05b78341b27698edbef53aefe5366f320ed879b1724e423f926c3f4ae214ced35520f5cabc39bde6923a1a8e8783448165e3e0edd78ac724e168b07bec1a5e49ee936426f7a9362e56076351555f659229cb5181e74391704ccf154ea590bd681a0dbd555d2372dc165e21a6820c59b66b0d33b7a8b76d37490f85c5e6f6355b3ed16087c6ed0c1ab68a4b379c0ce8aabd63077c7d99e68ba8c7abad7eb0540aa67ea30fa954dd9f3aaa8ab7d9b352afcc1d55511793757c1b1082dbff6494f04accb8459b8d3ea679de753fafb1793dbe7b)
(pk 8 21 0x28fab1ecaf7da493c210be183ace52f0362f10cdc8ac6d98ea2dda6e228d924d93edc1a2e3193eb46351164f407df37d4eef32c342cc33d94e0d59c211b843f7e672a5da2df3bc93a7978edd18e42ea799e628cb8e886e9914c2edeb44ef59e02fb633869b8b1ef9756b34821bb941b1bf4c3b066ecabad97d15d937517abd6ca74be7dd5b941b057cc68d3332f2b4ad1e9d4f167d1f1620a8faf92705afb4dc8420d19d567e44253f98f92fbe13cbde6ef0f068171acfb9c93e6d98ad3f0f31a6c5e57a555a12f539)))
(br 115
(pk 8 22 0x5c47bae2b638eda69f86dcd906eb0bcceaf7bb65e8777ea676ecf26c9a29e585695f74bd19a7e13a6c7c760f5a8a63f4271584f7dd9538be2c53322bdac6bfd8a6de25cd9a7dd76cfcacf3de3b26778d33b9b25d37bf0ed7a75c561e381f7ab4274fd678169597a9ba72fc1e176f26dad8c0f96a76baed9d3b6cb229d53bec5e6ba6876f1dbcc265be2b0b874654eafa9849ac0ee6b78af177d8ad8e11e635e84cc835133a57b7f082e1605e5ddc3)
(br 120
(br 103
(pk 7 20 0xce16c8c9db7a6f47cdefbc3b8db0e343a3b0efbd276693c47875becf20f461d8b76c3b2a4bbcc3a1b4a93d6e6361d16d1a487ddbba4b8ea2fec5da77fd12f868b6176d6fb325c49a2329706e76ba4f094a9792717bb6ba8b37bff5b37d8364f2b)
(pk 9 30 0x4dd95eef31c89ba41b3187c13edd563daecaf1dc5798988fbaeb9765d862eaab0e511d8b203736762eaab7b06edc51fa9d62af646997252a25c68358dd749c734e0366d4ebf06c7e8fbb29d699ddb4aacf49c6bd996f96a62f4533de7ae5acf4eb3e54d5f8d4a8fa9aad1dbfc81b8327dee19ed15fa555f49d9629479c997bd38223cad3f4d674950f8f9457f949dd74a9c1359d6f03e3a9d714bd5b8b353917dc1fdebb653c726c0e57a7675c086df649dcffa95538ca4b76cf314c6dd197661329e6ec626c837b89ab4fa74fe54e2ed1fdb1a3d26ec69520c4b4dddb6f58775d2aca3e0fa8f61dd77bc7abf535db6cd67b2d2735aebb28331b7e11066349534ba2a4e2426ad7f911e4f090f91abd14db3ba3d3825e098ef6d18766cd1c6c3f436121db1a5dae1663b130e876fdf43ab2970906c18f897265ea8a9cc32587be9d7e9b971f436837aba425246a591d6125cb2512774c9479866dd930b29271226b7a32f6d246b97c58f7995067433c1b2679776d361d8b61fb))
(br 160
(pk 8 33 0x767e879c9cf3a6afd67b9c2fca749bab1daa97ad460a8f67553afd67bc53fc739435ab579e7ea29df3c083ebf3295c76c706f56a102e75c0b1fb22ad68d05cec9d2bab49f9a0db1d4905e3f6c1306f56aaa72ae7e9b5fa0ccaecca98d16d9877ec55b1dcabf1a4cf265906c1d8d970f656d58e7c73190506f549c2ecfa4dd93cbf56555b325fec76533caf1d9d46a482afb3a8b09b0f934967d4f56631d5fa9a6541ca8347527b64aab8f5b4d9d50699e3475f6d99ea15237e6ed8347595166a39f9069e03c6e38faefd8ac502f86270af2f586c29b55bae349b85aee61170151a3b7e13a2cc9db23c950e933289007d595e750b82b153f1d7d457c92ae9c6a2d276cdf656158764981c69d2f)
(br 165
(pk 9 30 0x99ee8d11daac2f8defb25a87bd78362bd8e0b42f9647c692a2bc693de69f85afca77654cdb1d8fd1eacf11ea6bdc4676682cba647bdd91a0d320b5a8345c1f530eefc1a766e94c3ed6741f53b4476417bd5acd315764c75f999b03c4cf4ec71a93f88ba99d2b4ec6079af6657d5a3b08f32532f1747c9e6b5f98f2c5a94c48c30f51ef11d98e2c5557c56ae87a559a75962bfc4768b0931b28e505575061ff61d91a139bca6cd327c9ac1629afcd6193a1398c7c0df71e93d9b8e1d8b0ea08172a5ffd9d7655e83499e6cca41154ecf7e398c3f5605966f07ceab8bf5e89e1183f4ecac7532fd5e3b2d41e3d1b3bf278e9f4a257a49d088de607ba196e8c9bd075a017d1caacfbb98f9a0b19097b9314f7c3b3769d33c64ae07c6c53b19640f36177b1f31cec58115a1fd903bc4419b7bc3e6d94c0b594653b21e7423bf33ef3fd65d975ca23a709aaa7e5dfb95e2bc74643e53925389d59d9c762a03fde2bd040fc7328efec6c5)
(br 116
(pk 5 17 0x1ee3e0fbe5a21729a9aecaeb3bab4685d9b335946c578a7e32778ae27)
(br 78
(pk 5 20 0xeedda4eeb70387436ea7e7555c5069d9fae48478598cef22892e99788ef9b08d75ac27)
(br 170
(pk 7 26 0x1370540aaef649b5e8d7ba8f45947836b251e3e53cfc2f55c7dd753b3bbb28a419b6341d6eda2c1b2a0fb9c9916b41a1e612f46f5741a570c4799a27068b837ec41879d91a0b03fdee9d2282d74ae1712494d837edee6f09f10e937ba8b4fc2edfb3bc0f1e85fb2121399)
(pk 9 30 0xdf0fe8ec7d777ca5b854bbe9284684891169dcd61c375d2feddee705142e3275d94ddd2e05a332b7876562dc36bf576c66f9375d9b235360a8979f0bb3a0db9c4634b750b7dd420d5cc16b85f7653625bedce120d32bb865d5b88c4b7d85c1f577bb5846e52f02a551ae1b093798cf62fc57aa9d99b1a17c9bfd9f7270dcb20d834c79bb7df77426ac2b61874613a45bac7a3dee3158d8d71716ed2adfc8d3191449ce6bb0ccbc45f241d0f32b0e172fdeffb610fbc4c6122f15f6c551ef656aa8d154f6751d6dc4b06cc3262b0c8abade45832eab58e2b5adafc1b37b0c5c6f573ec1a7e858344977c45f4d13693aed6ec7ba923a5a9ad4d093a9945e1aee97abb0ba4e1c598659e3416ab3b3064db183e7e98fef0e95f3412cee10b9143de276477ec7d8d534c68350936638b17ca8575d0bb09d3f9739ff416b8107cb026d95e3f57e05aeaf4c62f574c92a8b364dd76acc750875ee4b31d36a6afd33d27ec937e3d7)))))))))
(br 105
(br 152
(pk 8 24 0x39ee8ad1dde1b5681b266f059b5750abbb93afa5a57e54e557d8ee79a847d93739c92e0e496d517d469ee3d79a98af22d2a93c536b4e3a23f4cbad3459027becc17cbe7b84c175f298cd4d73b35ef28ab4268e950eef4f33d16e2f360b83e183d7b9589de4e159369a2aebecbd497a9bc845957dea7394c8beeaa3313158219b158b8f692c62bd477c9977bd1a7bf29371596071092e163d7a94f2739f66239564dd45195156573aa6e50a4e924c0ed98f447b94b309a4b2cdafa9c9bcab5308a365d5a05937a8f6672acb79bf317a1a0debbb7a6130d699d1f)
(br 180
(br 184
(pk 1 0 0xf3)
(br 174
(pk 8 26 0x99e6ffda284adc9b16749315d9b28e9737fed54933737ce8ef2f0bd1f077a29baed1b3b666591a0d633788e976f45919622cd9e8b491de188ee7af7c32d12f18ebd4d8485c5e5d37a39082ce489cd10f9d2cfa6ddc34555e6b753524408d97ad5adeddcb7fd6fb1f5896b6a23168999bddf2ad67a79de15f39772397a4e1e7ae4b8260a5c57ad42555e6627d288bc7077c413ecd964707ec0f190d3b0bdd27d8ebc51493a109bd8cbb56ed39cc5f7caaf849be2914c3abffd2adbe9406c8bce06cbd76aaafb7edcfb0e50d8d37a0a7593c0d83cc86556aa334c666c33ffa5bc586da518b1e898111ddce629b0ceedca5137b5a7ace74f188c91b0dab536573e8bc7ce55dd7c9261a3bec9dc5e6fcd8ec842ce5c288fb192e478ac77)
(pk 8 24 0xc98eedf5dc9effd208ac3549c62556386e66ac62e75dcef0dadc9b7997675a6b39ce191b8ad6f144eb1b371882dbd6981b3174b9d2e47378ebb24a348b3655acca89eb73d6e76f9671c86e551db61d0d2385c48baaa6f4ddbec60de75db3e8b7bddb4d8347e54953a07a38841f32559be2937be06cfac7749de68516972dd1c1b762e2579dd20a988ed663ab7b5a2a9bdd23711cba347448d11aad11dd364dfda6e63cf9cefa63b8e83763272eeb35f05d3726f8632632f0e8342acb85b4d9a619d9506890f58d0f8b82e1fb6c1a27f1c74251c1314238b990485c17bb63b83e2f2f484084af59eaa6049f1bb4273a8607dec56df30d3de659178565533938243ec627a4e689f4698c5659191987d8c9)))
(br 103
(br 102
(pk 8 25 0x495d956d10c0a8cb9ee6a72b16fadc470d9d71df99ee92afa09b5198b9a63aeb94eaf3df74d957cfd01b181d14be28bce547bf4c2e625791dd763fa8ab36d374a554dda63292176a3ba5ce17cee551bd79f7e60d977339d2df49f5154fd1547c411d8c92f9f4168a9dcb73dfa6e96fbd6be7a904b363b9767abab4ca2f3ad0c7cc6a753cda3cedf24db8aeee2ef9cc5eaad390966edf558fd7b8360ce415dde6bb345554eef)
(pk 8 31 0x47158f46af3315576a9acd75c270738e2e7e416bec1f5782f2ae73de7e08b41777b9f5be8cefbc305e4e9f92d9525f739d07c75f6a76f5db267eba54ef66e99e6cee2b05fdc0b5b262b725f6fa4e1bb9d3f3bd9b6784261fdc3b7724f2ae71596a62a9f9ded36687c811a68eebb1c17750dc1ee1db9379f967c9267de8d1f7938b5c5a5b85d2f87aef0944fbe3b3225de6323911eebc9c753f5b85a281d4fc31e82793b44fe8d5be6fbbd15a661f9816c54c31df788eafba08e5786ba1dfba547261a79875f2cfa71d5dc27d6b7c7324bc170efbc47883678ec161e93cbc4f5de54bbbe8a9dc3dec3e1b1d67fb9d40fc9cac72579672cf159761f0853fdc3bb32bc1f7d24f5da28d356e33315171786f3a7f49e3d885e774c79f987a68bca16695f5))
(pk 8 26 0xdf4b909be97554a8302374a8d1643acd98e433834f6921478dcd0dc2c2dc847e94e6d866fcb08516ee3ee2b6623c43371d1042e590d4705d479787a11ed38ac64f556384bb6e91098809d2d595e121a0defaee27c907a374923a08e54f2f0498cf63a76c129e1609d25ee3d971547b19aef19e10978e89f2482bba5cb316da784287713e2bd40ac9d4d2520989ef770928f292e163a47a73d41be5a4a5d5a3be6748a3e495e423cf2f4c411a76ebe29f2d28a338fa1dcbc410fcb85e3d4bb2d1623c2c766e559894e9e22cbddca72f34c689f24f50b1ce37f31d2ee8eb21086fd89b9db3d7290a6c16eba286aee179fa4dfd8422706f98bdd0f634df55537490374e56ed971d1df16fb1c89a65bd))))
(br 96
(br 222
(pk 9 32 0x34f3321b21b26d1a9d4d4906e3cabfc834a05ca7bfd8d44b2984c5c26645ea0c651cf723c0b4ae2883950b0c97924777c619d6f85c8a8e0b78a79849b0b12cb0ecc64503e54540c5171d8d02c2a7becd8e4ab1ce84ff76f26e2c0b0d5705ca8c955e8c71783178e53f4de0b28e591434c683471041e0b79b2fb0e3f477f66fa6d862f7382c4b3dd45066465f0f132e0b52bc502538a35fe41657418c54cb098dbe147dcfd0b7555798d4f244780b7deeebceb967f309beb09a38c69e1193c5c7bd56c71a1ecb17848f94e9502cb52560d3623d8e531d9d6cebfc906ae15c7c47bc57a477d9be9b3218ef7879d12e1f0675b46d8729bfc97a1b7e29b76c764717a1dd96fb1e8477b4af64df7989aec762049ec71732d8e5a35b9cd09fd3e944270a7e67483333123b7c5eb7058acf4298a6ff274f723dce0bc3457d8241f4f1704845a320c8bed930cac971d6b3ed15d7799f58e84c8b4f78cd3856172983e25154e325460fb7f46097ad8e378caf4b383d25a9f861bb9c567d653452ce7d898b9ad1d96658254ed1bae2e320d898ec85a8e05abd6331ca63d2f21)
(br 240
(pk 9 30 0x3e054a68e57cb8998a4c57d97aa683cfbc761994de73add5a339520fa4166f9e98f2d26fcc4f13849d73de9266992770f51ee71d9ad2a8a5dbb63d688662becaec21306738ca98b761333607e3906df3583c2ce86531c51909798b88be21962ef9ad6e1bbcc3e7d63d059bc27cb0c596172bc4c97658a968f48ec737becacc333b879787bf294e3f2e27bbc1fe925c9f24f39b9ca8a2b264bfd87afb6b059d2df3231f0c47fb1975de6a81451722ace1d124bbccfacb385f2c3b2f08d2eab09d5f6f9ae17c911e9c0b42f33cb25d7a4b93c4d7eb39bc138963210c85e0f27b1b443763ba49dcf38324e131d072a17cd85eef17ad6419d1a21e3aca11f663ab772a0c373fa7d66c8d4d0ba6288ad18bfdcde83cb0cbdd5a0dfcc976b659fd09c2fb73dd3)
(br 249
(br 120
(pk 7 25 0xc64f66b2ad971dec5460fe1cf79769338cf25f4463a3c95162792a2f083d594f80eb0f91c666c960cd689639b02329dcd9b281bcd82fb29d31c4efb23608f3a9733be1da2ca7bd1dd74592e27048fa48784c9537639b37d4ce654a84bec1a1e1d0d926dc3316af05ec63b21)
(br 115
(pk 7 25 0x2b64a5dca5931658bc331b92f9dedf1ea79f65607bfa20c507deeaf25c63b97a4e2b7d9fdd18af0f86ebd0377be1b2c4e378c737de638ef5cc31d4505b46742c705fed3af092854d73abe2b1ecf58bda8c372ce4c3a7b936b0939df0c270e8ddf6d1a2f993706c2f57fde4bb7c4e8a279e89fb363)
(pk 9 30 0x2081e7abf6103c2d960670933b35bec9b79c184d946c82e7d08bdb718ea34909662a14777ee12cb31a0dcd9579309e7cfb65945760f4dcdf263a23314a0b83d4d32bed2a92b78303e9ddbe161b2954c09ac8fad555f23fd09284d5e59d25b3e70c6c49dc2edf255bb66133aad6596779a5f129e9ce4be47c5082340ae5965247a4def83b141fe7d72284afb07867a4964744b8a8323bc468bc57ebe38a3c9994b2cb4d98894b3845e0b491e9998627026b50f328ed365e989ef32c12bd5a0d964a292d106bdd88bbf73128ea3119f499d427bb42351f28c9d09fd3425082cf7492bcd7cecf9299498d735989675359dc2e73b64ca684a72a56c1c503c2a7bef95a7a02a1e5e41b9c209d1a320b0ff99e2c38b0bf6efdc6f4ce0d5e933452f99f7d1eb7ca117af728a4b426f9e24c17411e999ef8e63c5f5c3367c16273dcd6df289f52446b5b18931ea2c66f3054f583c245e18b668b17fbd7ac72e7b83e6f12c57c917b7c949816d5187afe8c5644be2253309d3e568ad2b58c51669233972bd84970b07928bc4107e3a2df6566f8ca4cc612fb36662493bee4a73ab466f7f1334375b8bd254c2f3d24f98f73a274f)))
(pk 9 32 0x7f4c21bf11f0fa4235913d1794cb7ab4206d94ad1a659ed6e30e6ec4b727f5c02d2178b9e6ead0965c90de9e12d151e0f28a6c1b1416833a19065595f9d7fe8368b3185cf5fbc45a3c7d370e879b219e9232835eba75a071ee6c8d5698f2cc349138cbe575cfe9677aaed4d45b0e3b310b9eb7db46939276321f301f45e5d30761b9bbeccb5a914c6cb923df0a673a611d0f13c76caaa07ae50d849c16cd85a232fbd3788e82c5a8798979ee7ba670dcd3ad7d86d2516335b8b38f5fd7a85c16216cd76476b6f82fe98f98b7c16177b8b33ad8bb433d4784b0e9b1fad127a2cb2f17d8f79d0f0bcb299c4662d16fabca75f83855bb3a1342dfeb8d94531becfe88db36f988f4bb333de5e12f10bbae35650c83d370589c8b21007d1fa621f7039fd1ab44f781c5e9e0858c341e17e9bfd3ecc62e0d588a30794fb334259d9f49119ee9e7431416831e9ef1aef8288df7f986a59c7a2734c4f28f7dd9be0e7f4153427d11a4a0c665105a547af36b97))))
(br 222
(pk 9 35 0x7b84b1a9755990cacec3904e5c2f31c88125e368378933fcb598c1d59ee70ddbd1c9f3d751e6c9f5b0a0c3c7bf5e9a7be582c2847cd629fae1eff2c2474188f95076ae2703e341fdb075843de2473154a98d964f09ddbec81e24320b8b3ae079d9f9de2b8e5fe4245eecb464ad3447a0de2ca75c26b3b2cef32bb27d6c20f2b01683fc0addd7158d16711f5ab6cc70eb459bdfe4bd058d7490ae9d6eff20b3b333b1cde3a23e544a98933504e57ccc779cfc2ce56c74fd3c1a59d8e6f15a6765a2caed1a7e3e595074d31c481b8d2ba0ca04646f4d9238d5341d6c7729954e77867cc7787a2cabedbfc88f3793fde28ae187e6dfee7a1d65a4a2a7ef70ad8c6424843d75d8e7d6190ec843b2ec7bf31e6e4d8926e28c65421af97eaf2bec2ca798d1d462df1ecb9987a65f706a7e92f122a7f2ecb63b0d2d2bc663b3dcc9ee42191382c3ac1d76c82deb298d5f65f11ec309c64660b4d91e6708de61777f2e25a486f142eafb7c7a338318996df092177807495dc537add8446cb1aa5a7c83ac373a9145d2a0b19b59be318ec84ac729d2f53)
(pk 8 30 0x9f8a9d69fb3bb08cc76ca6981dcf1eb92e9f84e337ba558e9d6c34dabc7eb2f92497f0f9a28cc277bb169c15fa0da5c478ad8e6375c5e123e788babe47308b23ed1bae57a6c5ecb0b9086568a54dec6132d3c43ba6336385c4213bdd36478b0fd0b191ea4697134faf13ccfa8b6f60ddb0927a292ec66187d142412c64279b2842563abdd5e0d93a0765f98f6971593d8eab5d8762706fb89a7d1d55e76c552cd5f1ebdedf4efc97069e6b7490d57ccdf74be9c51962cf76f19837ae454722c5c162b6b))))))
(br 175
(br 213
(br 180
(br 179
(pk 8 30 0x1bd5e90633a6277a392f62d8f716c392d8d8aca5e3b9b810ea288c7bba3b1cf087aff5911b61914b5eda24fad6ff5986be4b228522b198612420777a1b62f93d2d57c5b0962d9d828769ffd62115b0e631028dae8f9ff436d4b0b888847b31f89a2571a228931f6c78abe344facc2e396208dbd571ec149e16fc4c611a7c4278f6c8b071c89eb79d79e20b0386c231ef1687464d97285cffa0a0b0be2b9c837a2194ff0979fada6bb1dbae8ae7884a16dda630d0f8db2df1c0eff5e1419d050f)
(pk 8 25 0xb704f4fbd6d9f0a8dda51284737d9ec42bb1d7bd9a8e6788d1d876131bc4ef3089d47d59fd03bd4a24fc8c236b846a130885f6449f9ec57be3a14fca23a27cf6508faedc478e18d5a9b81e280c24a10562d5d8ea7472fb748d019dd5882b88cb368867b16993455e0efaba9a20668a7d4d3085bc4f52137ca10527c1c4fbfa08542c40d3d88caa330a85ae5e15f7c5ef1689567557cddec463d9befea7c660cf1a1093eab41dc210978ccf0bc424f9a246109ed5f30227c0e99ef1399422322c5f0cf99c5130ba8847b15daeaf8ce962842706b6d14fbd451e5e063d66bb3eea35cf6afb18ea216f80bbe9f229ec37ec2f109a29f3a5b85e3589567523984f67f4d71d31e96841791989d4667306da251749f58b55f7dcb857abbf))
(br 145
(pk 7 22 0x18b0e2c8debe5deab73eb06bbd7eb7d84258bb27e1b455a27e918f4c1ecbdf8d1235f998a174a0d2e56748e944ab74867f7057844b0704b1c4b1d11b2c1412c650a9d3e37a6bfb94f1650979565fcb9d3bec70db3a2b3dcbc2fe7b9855aec5e0a3b0d0ce7aa3576a5a4f68fbbd793e75284c4ef7d)
(br 187
(pk 8 23 0xe9a7d376439246e19254e9f367567ac92568bee04f3b86a7f765ab5a33d7e679b11ef7e8d49f6e3654e4fbdedc6d982a53a799a0c73390247a2fbc4c3bb459704fd989d84c6302cee833d6cb5b9893ead7a8699dc350e467b9b3bb5b8e46662fa29a460572c44dee10783b255e4591ce71b01e8319457397a75578e054689f13c4e8a397a83e9df60e44bed06a13e8c22ce4f4827558cf0750e21cce5e7e09dee3327f967d316cc62341ccb5bbcd06ef)
(br 208
(pk 8 29 0x5f3f4b83c4084b783c74b529bae8a731784c58170e3109c1e3e0bd3e0f15e62c74da6ecb038bcd761c84db0be961d93e35338766213b189f91516876631c8e84bed33afd510db17b2c34563bd942e304e221e2139e10435627e4b16867b663d35d169b92545a179458fdc0ce51e927efa1786b2c3b927b1bdbd07c4eae05c4ecb4fc5eef167cfc5e03e7f240f2b7183617c58cd84ae4fdf5d2078302773b24ef6cc931450b19d87716fb091092cd9b7d7627dbfee3d944ef3c4ef6fa29feb981c2cc9f3315cef6451a9b419160f99ce78870985249f038f7d222a5e489e9f611ee9627d24679849f3106735cef11bcc9613bcb8bc6af324efa84e7b19762313ce81cf5874cc23e71895e5c27b1922715e4fbedd)
(pk 8 23 0x2884f7659d395e620ac394eafbd6ea5fa56e232b8a7f5eb74fc119f894b9871c4b03d44ba095d35f0c4e7eb57068cd8c93ccba275bbdd3f3e82ad9becec3315a5f2cf72f12709ebc6345f7ba571d942393ea5c5e23ad30c1cf7027c3f5e1d232bc9276af8e45e25a7e426116b24c63a61e2c349fbe945d465dd30e4869ec632ec91d0677d8bc7612d3fa7830c44bdf53abe638495e45b7e9e7e31330edb2ad37c354e12e357d5a514f86b8cc7b5588dea35dfba36653d595d3f2784effbcfead8dee210576c76ad09cea8c83b93f52e6c6047b1184b3649f17c212a32be584fcfcbca73a8cde65776c24f33d67f1487058b60a45dd10ab427e70ac7561d393efa367be053a8d315688e2714f3f7bb1c34ac2117c5a889518ea19efaba1eef)))))
(br 114
(br 240
(pk 9 24 0x12d8c7bdd2122d77c4f15702595da3fade3ca132478a7c7a2dba5e69b84f4e74faf13e641f02c4b689f5efca749903a7ea237e5c566c9454b5db8abd7bdcfabf5d20d28b1879e67b3a4c44b1d8bc2bf4c4b510bdf47b119160eef249ee1e50b2dd21092c2b7b9d9a697cf7e785e515fad103b2d5662df748f63325f27be8e437a1debd5f1c9f2122d82c42324745cff081993e4cfd56e3311a9c0ecc0793e77dda30f774467797469f4761588def02e7f2e4fcf19262970707c7a3b4ff2ce524fb98abefc68a3a5c61832277d08648c7b15cfff5c95db464bfd9888ec32f03aaf24c45ef1051c9ded1288382f499f97b12ddb7dbc476ba3968d3e2782e4f2fdf30a48465e5098c69303c9aedb321c7a2b3648d846a49a709ce617a5fa497bf40e7d2481cc7ee1377926fc1181f7a2f53a7c677f73bfccc30d5db663ed3b7cc2467798ce674a7c164b03)
(br 249
(pk 8 30 0x335586724420cefd55a7cae35f70cda13a66c473d3193cbb7ac467bbbd5f2ffcc5ed18abceefa62508e47d788c6215f8f5ee6607a8cb8317bc93eaef3b92c336f44bcb26eab492ba5a3d88de6eed28438e48f6ab19aef0afde7d278cb9de6213259a6c679a49c92e630a344d9989c3422f12c25e250b94a24c27c9a79244e3dbcc2109bbc8c35bb3108e5ce7a5d247b1a84e4f3313df5f7be61309ae763da670eefc21f1308847b78b44a21e3c486ac572ad3f4b3dfe62ac5e3a1a1e598a10e9661a12166ff7d0ba434bd8648519233798f6ab139a61fddf21779a64f7f84a6de60913b2c720a5773d8c36c463fbfebf3bd5f3f)
(br 267
(pk 9 25 0x25d564f8e88cc653c9331ebd4a762af8f625bcc72ff3334eed56354b9eea25dbe896199e94ec4a10d48c635f38fcc33778f639c32e8ecfa3d1c80de3961ffee639dcbc614933073340ce925e0a7f55f2844b00fccfa7bd38cc7b05f265cef3cc07799d4bdf874c21f3384d2e335dbcd3395cfa6212c62ec57d3897ee12fd4492303abe5edc63327d56bb12d7e7d263e44bef4c1d4926130a723413cac4c0ea7337b896270c44e3a571ec0f4b9592ec6728bfdc1d89de20368df60e1a7293d9dc92d09422319e18cf9a8bdf4357d65d3fa512bc060ce7d13e492c3bf7a5ec467f908d725847247b3a44b5708e43e223bebec989e6840e63f3df02ce4bec9afca5bed861a16972842dbbc4b17e25aad5e3e195ecc2ab7d76de245bfc84bf749443e77d38fa8b78b18c2bfa5942f112de63e9d03a5c463d842f19231bc7b6fb3b23653b18f6ff63a487b2d828e442c21f3f)
(br 107
(pk 7 21 0x12e3937a54e692df0b82e49c34fc877a176f98bfc7af31ca5d7e6432390b88f13b095c8b07958f7cbb7c2ec3799b293741affea12b9f5372587d269715c96a5f3cbb961a109f47b28850df26ef5facb09c357e17b7c2792334b92ea103)
(pk 9 34 0xfcddcf35f0b8abcc5e77944df260b92cae578e4153fdea2c5b23b97b7d84bed835e60d3b37c2ae80c4b0b18b4aebf9b1993e779f71634fdc5e62395d799be4f0c25d2c3a1ec2b89bcc73870f7aba06725f48e96f82ef44b096fb1ce19f812dbe06ab73c729fe10952cef11eba578f803bf1a5faf664075fa84074ff2c09feee3288f7d236c563b3645b1c8cca1c27f8bdbf3f0f3097e0e6c8cd4b3bc9fc58983ca1138e56f97b2bc0ebbf733e4f11933642589c25bd6c73fc258fb9dd2bf28516130ec5893fd7b9f9bec4073127c8ee5155bfccc3b5df6c7f966c30520ee5752d8b59dc0650ae97b2f00c0fa3099bd9f946d76bf4c476579429f88c27288793f1b24b1b246f84dc0f0cf5b9c0e2db7ccf979cf12c9dd7e81c34e83cab2b13f71c9cf9fe13bcc49f9eca1068e836e33117942af944af7bc9f053bdbf4b7d036483ca16cda352d169b0bd44fadf9707b928bf10ece6ed925db1f37ddb4fd4b054249a6c62fa19f13b77e52d8587162acc77c3c4f8a6fa5e0578677d4f9d14246399ec0f9721)))))
(br 240
(br 96
(pk 9 33 0xd98843475e20e0db9eab5398d96d10f6fd5a4f1ec4662742bb1ee34bdc93dedd9dc21c9f06b3bc9f73ddde069cc0f24c4ef6cf9ca279a4ab8f615fdde25f7e8355fe90bc24070617814693cc5a2a102127cc6cef3753836cb3bd14a23d72b449feebf32c8f56bb74988f6fa01d27956e0a8f6f31a83398c1ed15384d3c46bb313fa50ba4fa5dace3ddf0749f14699edff72ba6c157db660d84edc92cbab28956ef11a547b285d23d3e98999566c833236ccaf559eeae93ce7be99865e28f48ac78e1d4e50806a7232bb16f81728bfd2ce5fa4ab8ae25be4cceebb2bafeb41331234cea774a967d4ee1255fc576ab6f9f5f699c1c2f135fb7d5a432e4902cae0f5faf31d658db29f7cf36f90cb424bff725c4fdf26635b89c335b80fee73f988c21972be4ce59272884e97628c93129fcdef7494e8b319708def6319f9713cdc10fbbde1f19396be0bf3ce5232398a57084db5e5da2a71d846756ec20df33cfa4f78a27ef8c6ef3dd3e4b859e796064b)
(pk 9 32 0x7937281d1497cae99cef3e82c3b0781fee3d4dc5e92ed908a2778f8561f05e2b189f2b944ef4d98f7a6f41e0610a5ca227e6fec037b9b29b5fa28f4b1692f88516158bca1365d2337793f4e04677967214a868ef633b395421df3d7e93f3dba4219712e5f25848a55858afca581067c759164ff3709ee562dcd99fc18ae973b4ce318d8664649e7915de10e8e7bbf25d24424b25c48c82c2ef761ccfa7ca27789f8923fd64fc25fd2579c934d27f364bd58ac34d199e4bfd96fbe4cfbb0ef49a268a7c2a03b11255c167d3a945849f90bc4ef2f0bc60c9e7824f64c3b3bc7b0ec4e7a0cb1c92c43e99c960ab662f4cf4db9eab13e25e2d37c8cef26ee9bf37d2f14a102fc5824325ebb9299ee7aad7b13e160d1789b4c6613b7ca1314bb1956fa0a060cdee779f5b31d4192f9d47b7e138e4c16fa5c5e51a773))
(br 203
(pk 0 0 0x0)
(br 105
(pk 8 21 0x731153e3dc5aea6c2b931f3e8facb738bdddabf434116a4b187b1feeb967161f4ce534d8697b5d3218c519493b1447b0f249370cf2e74fd937508268d95189fa5ba524bb7e427049ec31ab2847b0f0f693873a7ec3d979572e4204fb716130f30d1df60f4f0584dfd534c575147a4239942108789c219b084ff36d363e30cf7338432e1a143747d4f834ec7d1226f2e92c46316492f09d8cff249331ef4c084f98f7a0f03)
(pk 9 26 0x1162f7098c49e5ff3649e7ac7ddf04917b60f61b243cc6611edf4d1511187b495084fc5df34fece9f12617b1f4bd3ed352c3415638490ef13174b2d8b45b779842636b409a7fdc97de6ab10efd6ff6cbbb4ef28426facb2495a0c46622afdc46635fbf1ae4c12ef5defafd5357e43b2dcec71d3e84d5e7ac7a6f97bccc55a421cbee5ed13faad364e7bf03d3c0ff35d988187fd5adc519261e7bc7dcfb571ec46509f4c4cc130bc3c3b17c927aecc5bf69b0d3123176bdb7c33826477e5ffbcbfad1f65edbf87ebc211b60beaf338e7fb108983e9624b0d5fc4fa119cf57632495ea32e39efc9e3d81bf37b9a11339deb18c9318495697df10f6e6fbbcc3cb138ff92cb21d6e24dbb7d5e684c2a109c269e2bf98af2e2bd44f37f9ef97233de7ba7c4c9ed9085cf7d18d1674a893ec27d031a6262392fb284ff4fb7d36664b))))))
(br 179
(br 162
(br 180
(br 158
(pk 7 21 0xbcbcabdb518af973e8f98f77711691c2f660f2f48c92ed21182e7c39af64727ffc4ee42078c828843df4bfcb5b4fb3e692d6ded35cee758e66f99842b2aa302c44ae9e06a0c752e8da5aaa33c83dcba23c88455199b3c698f84a9a8da2dd24734bfc42320a3d9649e2f6f2c2cf838e8585d29687c1e41dcc68b2baee95239422221f1)
(br 221
(pk 9 24 0x1907c8332968d2ae794ee7b45ec1a54af678952cc810ed3c3264d94ad9e1f20975eacc371bcf2564fc70e8af07772cf0b31c329f221d37cc89c5352763b98caadea69238f6c22b28445679085b52c289732167b4c1ab8ac271105ff0eb1d8a8561db75ddfe0b0b48305a320ac627718e8f4b893087ce609c7056e6bd39e19138585b208fd045ad198a9cd85bc7375cbd0b413c2d2a2717c4ef062f47c89d8ca5a5c255cc718c4a38c605c3b3c8a730c85668d8d83a058f8516c1a241a8ee78343c8d2383ac5b7353628d1a5b9ebb86f7e0583e3476e7922d9b8b63a235e85613c087e87c8de8ad5a66382b4cae5a99048c864725df4ce62db46b50cf3f0876952386b1c7412ccb05a644bf3d92a7bad4456eab1cf881b6e69b98812f58e0d608c1bbb9e05b0c3e5599534d1790a3da346e1cf51a560c8a1a2deacc942e7ab8bd8e614ac6f46f888ee7b4c560b223d9b6af)
(pk 9 27 0x3357eeb9a4eadf76ff5acf73c2c6d96a93abe4718eb73a8db463904e682c399d41a372d75dcf16ee63d96c12af1daecc9a6a3cef0a5da693afc27f58fd0ecc84675e8311dccf2410ee9675763e19f100b731314399e506a5994576de2c2bd0de8a322b76c4d285d260ee8bfd6f15d9084419221f30e99d22bc8ad871ec3c27dcc5b61c571f1083d4d049bd768af23d8509fcf88414e6bb9a29e0f1bb56ec60f3171c0a7f427c28f8842c8a8ee232ac3c128e4563347dc2704e7c5a88c420a5d784ea69cdef270e8ec2f83c24af10824c68ac2c747321cdd98a8331bb60f6fa4e4739eaf2b157a2238f9cc8842f11c99faf889432e02a7cbba8456df688644e2255d7d2e19f11a73ef53d4b246affe2bcc2112be54b54b4ae1d990ecd9c30ce33a36edb0e611b70620f94e423a60f853083d048e1d309d95cc6413fea548e0a36f7bfacf68f2f94b54d0511078ca291edb02f5c0297a8a3319fd76f8e0b77bdbc8477e41fd662a7456c3a9a1dc746c8ec2e63d8d)))
(br 103
(pk 8 28 0xff36ce54b0cf5dcf1ece84823b3f2950a4f3782d10bcc0cbb28b11feb1ca9ac2ffc33a1d05b0631f0f946f2bcac951d63c50ad8ddb29a83120e92fee64252a458311f46a68b52b20c2dd3394faf5b6f4720b37b4fc8cd76ab28ad69c2cf4cecbfe8c2b57fa53e398e511d8f6ab0a34511193d7710b9e5ebf03e2423c72365e28bfa2782bb28b3a1de8cf3a59e6642363699a3158b36193b9c986f3c257846342f3d91)
(br 187
(pk 9 25 0x6f04d832095caf3a198b6115e57e78f5fb52704a38335020b72c33d776cff1d6384bb2d1a75b0c50fd379a416aaca176d8e8d95eeb8d0ff75976586bccde1213baec61d8490fab1c8b2e321cc58b62cab96701c6e74a5dd43907593e1b8aeea2ed16674c723077bd0eabbcbb63365c7c2db78a78aed8f62316c393228cbe9906574f1ef14b6e963a3361b4d2ac74eb4b85f0f8fd49d17cf0f216b9ec67fb2da65375c8ea731505a631ed858e4225c790773ba417fdaec83adcf289d46fcc2136b4b15e5ddb20c272d8dec59d31f4caa1a578f61f12e6418d29394c877b8579fb2e649e1cd14f2749e764185a5395a9a9576c7a8e74b393494f2e16653cb93eaa4ab51a98e67953bae5146fcc69ee29da46b9e2d93d2d638ed04cf90ef70587d86ebb0b9e25ccabd4d76c9e2b4aff864841dbc4f275845b7b5a6e793d147e5db2146dbc6f4f26f78b08851b16c7664338e0b47b2bddb8b167c52285af70d76cde3b635e88b57238f663e176da653a36a5b08f82d0e61657893cc972cc6864cee248412c631f891)
(pk 9 28 0x721fa3906e99d46de21cb1d0eecd1ecebd731cb62a837395718ed32bcae479e61f3458f70b3f3159bc9e57feb790f274e62a32856782c56d31ca2d4b211f7b60d0f2e6798e469d7b8ad1714971d0a113346b4cf976cbcc6978af1617390e4717bdd2d49d8e39058f233083d15314d465cc92e270706291d8eae93d3435199973cb2f0c45572b072772aed8cd973a8920dcf106ae123f487974f0e8c82d876165bb62f23b0c846fb082dca872bb9e952995ee776da2448a227d738c95d4791c285e5dcea3917967a79cfa3c8e3b6176e0c142775d8c318260c7415ebc8752e5ddb638ec560931acf16dd776c8584c7718e420a5ec2c0bc31a32e4b9e44b6f5cd5665cf028cbc48816123222f103b5191c0b4be188e6ca780f6ef5088c89c50e7c6963398bff))))
(br 156
(br 72
(br 222
(br 176
(pk 7 20 0x2a048d3c1e03b82d9703fa44f333519313c4fdc75297e6ed85fa681f970b95f1ca5f3ca3c2e534711d502de12d6f73dfe56798de7ee7c90e535e9fe753213c49bc8eaf8982d0857a37bc95c26c54646f028b8c89b9fcce89fbe37958ff26538184d6a3b07afcbd39)
(pk 9 30 0x3cd2ea589174a8ac3b74138e0b31c7ea36321e7ebdf05bf34ba9a75ebb0e9e55c53630482e4c2997c3e33d733b8d91242087df9e0929d7c5b931d4b77b93fd6af25cec328e21f2c214b4d2bd0c9a251970d6c875fab4230927d84a2574f3c98fceb70b726677c275f2ee582e57fe03ff580d7e531daedc6af8af4cdf3d87312720cf99d5fe5ddf06cf6cb9ed7900ce40bca195daf839975797e57e98a2378ad6a2bee8af0a8d865e4ba243e9ce79cae3566cf82d7499a446e719ab4472fd13738531dee42573c98cf7cb1582d6e9e1d95016b775f1c0ee0185a739cf74169c73d3c4f7c7b81ed3fad6ead0512345564d2e6911b9c8756abce93d816be1311b3ee727bae5309e38ecb77f27cb2d4d2b4ac7b57f4c0953055348eb77397a792b8c81684bae5e94d7e0ff719b9e13bacb2886b6df15ff92a559cca17290e69289e576bf4295d5a052b89748ada6093d97a32b73955))
(pk 8 33 0x1729c4ad6ca70f69b706cae231cf8dfacde9ceeb7e4b5d082e0e29e5ad9f37ad9e623719d5cf973dd5e4bdd825ef8e2fff59d4aebbeb8bbe75f0dfe6d3e51d97e18fdc1e6cbda217288f4d5f551caf7f31e607cead5db139ccc07afccc2433dcf31f95ce2303e6ef5b7ba78d20bfe3dd9f73fb43dbbd037ff6e604d92f5ca4f05b1d2731175f2e4c5fe773eb3a17f8ad5f0cf49c8e719aa9ec187260b4566ff6a38169c1e12620858dd3dbcf1d795d71cf5d260db5c120a063a8ac9e0f0cffb494e63e613c74bdb3b8a3057281b9e32579882d59826dc8701df583c032b2abda27998d3efb5df))
(br 107
(pk 7 27 0x3fc849639698a6f7033c9fe657e0f68c23509eee5e052a6f67c577713da4622792dfeebb3e667fdb8214f3a9bc5627dd0507bccffe5df0677c625edc62e9b98aafc629707e89d4d767d27159fe66e5699bda326ff5311ea3d5f3cafcc47b49c8e79fbbbb403dab16b44ae9513403e057e828e5a697364494e325dff0576cf925d1dd74a8ad2714c8e247be7)
(br 97
(pk 8 22 0x13e703cc7229e6f28f01d695c6f0b3fd5e1083db5054b58819895dd2f69e44c462a95e0f63df95bfe2b88dfe7931c9f297e037f89b97813315c4f6f7c8bb5a19bda9e0f73c4fe530f767cafc1b03de69c4a8895c555ee395fa30269cc0329911d2b8285bd3556111c07fe7b589a30516e9eefee75cc5a65d7f9367d5b5f02e22113d795d0e4bffab5a78e324bb48158ddc0e7214da31193dce26e04af77f3096939a55db1dae82896508cd777fbda7bb16931588d962843caead1cdb8fe91c144b558e8365ec7f9335caaeb9bc4ba3c4f7f2e514dd54ef315e3aff5b85b25a25a98996a2422e9cb1ccc828184b097562d81c657700c8ddb2b82abfb5085e40311bfd880376fa43c62ff5381e4de780762260b4ea572bdf)
(pk 8 21 0xb86f1dcbe4279993affee705ddca680e3266d36594e07220bf2d00c3326de108cdd14e679dcf99709aec875b6cb538fd6ba233be657ab6dc337b94f9d5a65a6189961bacb25c15db0b433cee204c54276e31f302d5fc08324caf115d197ce85ab81632215691c4814bda9d85db799a59ddd21232969c8de565f9ec2111cc40d9610e9e44032b18bf913c2f7421e505fcc3a124cae37bdd4e0a2b7918f3c3a17be5382ec38fa3))))
(br 153
(br 165
(pk 8 27 0x1dbaae09213ca2b465d6b2eb199a6417e3266195b3b8e7d12788464a66627a2a88b6f9d0e0573a78abd543a826263095664c56a721ca23467d574ce70643b3a60884de12f1c349d9a5dd8d2a7ac5552d8e34214103930ed5debdb528910447ca2a76884acf34469a313bc6e284c766451e3ffe46c84f21da2acf8b0ed8c01d5f9a0b5fe0fab9ca449e8b1bc84c6d6da889bd773482171d8db46c32af33484d5182d2dbc727b4c36d563e09ff3183629c68ac4513cc3b9d731c38f23b310920be851b0d135870edae8b039303f7144c38a23e24ec9d459e44c3aae289d80b26eba2ae86b9e0dd32798d16460062446ebfbd9acf257131df39cef703937511357c23c6c451d188b123ad383f3)
(br 170
(pk 8 23 0x37d1e3c81cbf7dbee9539b0d74ea2ff5a9a6b9d506e739dcca10d151a2c497a955d1d9ff41b478217f26b81c76d906d34f7e9037dde40d15cf0da8ffeb108cb0fa6288a6731dc21ad307ca22990bc4ba1696b0e32451d8300e366d79e125d8b03ea235be70c206f14541a2c827369c5a34fb83a066be50ecdc03397dc826f1941a2c426979a707332d32f61f57c42f11239bc8ed8703b5e8d68c16e753574459ae7a2d5c98b24f06aeeb6d5f27f3bda378baf03194ee9508489b20d61937a8133a346e73f1803e727838938d03bd49e174ac50f1da8d73c42175ddd407e96fb1)
(br 169
(pk 6 18 0xae458b73dbd61adb572e9d22a0caf1d9522f02ed89f76c358c32059d7898ddb308f912e908af229d2df0e99749f2b8918e1c8af24c6be9)
(br 174
(pk 9 24 0x988b7c3e2b45215341694caf6595c136f6fadb728d71596630cabca25775c47c7ba313c79c6821df5bafd4dc59868931c24651663d31adca2cdbd3c8d7fe5d1f59e63a70bb859aebb2ca617c3109acae0fc5399faa32b8d0989eaf3734f6aed82434a6f2513a3e93776c64c61a10b126705a2e2a268afd334d862c63fac6ff5eda833cdb18e1ca257309841a211126571651d54d7309fa1083b6a513a76057c28b6385c764139e189f634527cf088843e5155358cdce9e20b088ebba7a2da22433cc736c0923a60886cdd8eaf1fcb4c4735c366e649bb4c3ac09cd0d1b623e18a0beecb183212e519a9a0b5a32d51434c6c7cd39bc99a23fe4dc1adee697a2a86e38674c1bfacde4f31f5c4f8770e3b6ca6e5cd27b10c865886848c628434b0ab7504c2c63f59663e0f9f444db05f2d4e8bb4fe1c23b913145ff069a5e498e6e5689051422d3131de12785caf49dbe0c976864db3a19d1a97cf03)
(pk 7 26 0xffc26dab98485d773d1423fe7fc58438776c214f90664e67f24cff53538ae8a56048ca281bffa400ee932795dd709c50bb79eb6d4ee92894d1c134f7d16dbfc99982b1d093e8c91c0f6a29e2ba8a6f21980d5986e7d623fa2eebd27c604249a9db50efb4a62b9122b1358d)))))
(br 165
(br 126
(pk 9 25 0x5aab7fcc45ae5f68c66d3658e701b15fa4eeb8d0b54541ddcfcb0ed172afdff4e1143d16b57295c51b2d9f41afc3161eeebfa7da9ac5ab1d1434fabf03b8d9f390d9a73156fbaa8680dd76688f7bb0ea595d8e62ff458b6cb1082c7cc5578d3072b51b77459785cd33b3871d8bd41038c79e01abca7eb81b5a66fbc529dac61c7c841f2d4d6c38ecaf2a308e2c210596c939d70b58e6b1781cafc313c5f963110b784f623133178ed7ec61cf4f3faaad11db2c0eeb99717fee987058bca3d04428b16c8ef5e2082f440ec6aaa8f23b45162dc6cae7907dbc2775510e388d87839578b9bdd702e1f8e75c8ce19e339d77f2e706c9c5e36a66e7038845b7489f873ca2fdc39e9eab74ae5d75ffc27ffb5e1876c6765cf7b476c75110628501c19ba40e7d702e72f5cac6ee198194f97c33d19fd18930cffc266885a236b0997916c3578c5bc95632b91022c47c2eec70d872b8537a2cc6d1a0d157e6b53)
(br 180
(br 121
(pk 7 18 0x3dc0cf972bcdce8a83179787d2a1d0f452542d05536ce6743f064717b8700d6a630143cfac58e34951998cd2b3dcac741a7893906c3cf8298bae4763a5a67e546abdfe2a8a12f4ab9c8219ff8fa95732781f8e3fc2b14597e1a0e1607c2a291c5afb89)
(pk 9 23 0xe757cfa1d1076be2f16675b7d199770343df4d65098cbbc1be84d7e3399ca7d17bdacf9ae59d2a0b1f0369a8ac32098c661f11f1057d5f28bcd71991c65067285b46e9ee55f2ab328475760f739579f38dae061f43da2b3cd63378a782e630d451930c8a34f94ee63d9ed120bae8b774f13d862db7835fe89de548ae66193b919ce7178589de0cd61068f330f93946a0f8cff5a271aeeffd3fd2387c64cc1be2af2295e73419ac8333764836f059cba37474af6269bc9e50b1681c6ce704bf598e339f439a09170c5eb0df30373ed91b21667d7a31e787fad19a4165eddcd6d31d4f1541ac4161767c9e451263ffd0360e0d177cbe0baaa9a245197a33566cfb9eb381bce16d8659e9f770849dfe84410d06719bff6ed3ac83618cc340c5dd56b3459d47d6207c7155a26683e740f22112d84867166322c87941f950ce993cbc8c55b8c28f44067e4f6b98453dd2aa0d8afba446f6aab463641dc2ed06c33c46a13478ee68e1c67fe02cafffbdc9e4741dd23634c339b113cbc6196ce8485b399909a8a122347947b78ea32208df10afe319a7ca0c5e8a2dabf949e2f60e9d6bf2ac363e41acf196357))
(br 72
(br 174
(pk 8 23 0xaadaddce9bf7d0a8ae9cd163b7f851c3a78278786aedff67afd74e6d90bb87a7d691bc5a2abeb15e0cabf4f9c4f5704b4d0ee599b52aa7707687719bb9cd5ab5b17bc96d93d1662e5365a26b2be69b50907d441ce791b2eea2c38482d4dcaf0d0f0ab77ae2bd7af308ecd556b31f4d7e8b07c4d573c4825e359081ef2342d17381ca223dcbff4781b2c70eff0f748a2d116dffa0d9a42ed465ebfdc65e739ccb6f6a2cc42e9550aa3e5adfa14c5f7903cf28234d4c249e0e559e44dc5a1345f1b03)
(pk 8 29 0x308c9e458e7d627b640e28cdcf3e3b9cfc657ab4f3a8113c0ee8339d4e075ddc63ae8414445ca6206e303b8eef6a6e9527f3e68757a2f08d5b6a2aa8b0ed1789cc215345844ecf25737a7ab313f3e579ce66aee0705af695d569bb9c665b5a27c189f2a6611888cefcea4dc17690075a8273fb43b063b107e8403ba28c51acc0f6a8ccef6b65b79f29875ce09056cf9851f322764d9bb8d38e31145a7946900cccbc33348bd7a09bf1a0e8deb8eb761d9775abf56675342e331279c806196386d685e9e1d837ad81eea13c0ce41b760aad90f3b0ec1c1a39e50cc8c128305be621c1e6911bf08c874c4f0d234e91c425785c167d6685ce7519aecaad615ce4d67d6d1018c97acd419a129ab5d73a9b2e7ff))
(br 63
(pk 8 28 0x1c0debcde57ad2d4a6e50e734bb2075a36c74465749dca536c8a7e600da57a79f5c61caed2e72ab588b5b8ebb1e6d6554514e0f9a45334e303b0e36db5797e1d62ad341b8ee78bc0edb63f5e62161d7b031ac069fee458b05e6645690bf94a6f32d5d735c198729d8729c7d8b4fa0679b585ec628dfa6f7af0bc8ca5f48a37e03e5e060e1190e986aa91d065815fa8eb702684de2dba4a229c746ad51b3593c1a3be62d4e455f5e23177b6da6392797834a75e6da366f1b4d458780f29d6a2d98c76b4398d2f2f4a66b30fe637ab82e541a52f4c480a733e81debc0aa7078378728818fbed1195c6cf2823033798d1b73c5b0929614ae78d1ee046cabd7e83c437774a2d89edff)
(br 54
(pk 8 30 0xc814ccc39750576f31c9efd73e527638673ac415a8d0cd5c59c5e5dcd7f9b608ccc8423f6974ae030fd2ce57bbcc43db79dc018da683e0580ccc254c74fbbfd7439a71095416d67483e7e987a5e981a6605c3c47a4fee2d9bc64765794cd657d18e71627b4dfe1783c1817a79fd3366afd760f7f9ade639220182f037adaefd236c76bf7f85f06573584a2e54c6332a8fbdabf56aedc63a01d38f5bad72baebbbbbfd16731195cf25d20f4cc9d5e641bcc48bafeb95c6f3095dbaef77422ec1d341f799d576e33c94e5427aab8c882c29c0ccdfee562018245f9a23e99078e1d9926ec57653ba94fd738ca3e63ca9d8f7e310b1a2a91c1af2d627afca110a2dc6bb35989d5e65375cf97b99bca22d1f1e7)
(pk 8 25 0x15aa746cd67571b0e346be77293d760e8d278895fdc15c6e69d55e120d391cbcec41ba31e39a692f7f851e355a9531b6c23ba5105829d4cc23d32e98909762c2b87fdd4e71fd094fe60fa798f765b6ff445ba302c5fe753ccf34a8d1172b8d76d18beee007746a4ebf3ca2caeff66bdc9f5a79879a729d5aaa569daad76bf1195c68bdfed25d69807ee53abdacba3108ce8bc686d910bf4620e1da62d846428b070ae3fb56f683))))))
(br 180
(br 176
(pk 9 31 0xe30f9cc76e76111ab00c3330f8eac1b1700e5db9a30556f11cf51a0ee1785c48f274575ddeb01b17e51123b0f86d46aed540b81075a5a9396a3a793d60e8be12f5d09c6d46acd27af8471d540acfc3a689f0c547c8abb41d696b2f95cf21cfc36a373d5990e6d4674386bd61c24f5abe2afdcaec3dd1ce9b8e0b4503672e33acf075ccc977e9114a3f68885ce5457180f355f3455f038bc03e339851a7f916ae546a3ab5d9643e5d7b9c1be2e31b8f69aeab04f0a8eb3eee30d3c85a2031a3a8c699b4d0c8474fbbdd00daf70c0a34bb85c0f9428cbaf72c9c5b17a3154759fcf0cc5193d770bbd7ee8a59e03633aa54162eca31bb788ca10596085c47777380da27bb9efd74b8c8a0e0385f983372b9c6aee23b78179e5731834bc4f5e82d14f94a977ff1107c6e5608dff85789e41e57093ff1e554d66a4e5ea28c89ebb5667f5777b71dd6b628cae327cb34c30b689130f81017fcfad272f72f8ac285f598e246414445ddfefac1183d2d1278fac0c6e15bd6182d46acc06d12785f8cf597844031a8a9382836cd3fd0b82cc34fe539)
(br 170
(pk 7 18 0x1cae983750b5defc8ac36e36cbbcf0b99ff72d414bf9535195deb03eaee63eebcc82347e988bbfec874d93decb61f1c1230ef8884d1d325628f732ae0a240b0ec18399c6cd36ff5ba4fd74b36414e8d15e9aab1979)
(br 169
(pk 8 25 0xcfadd3e76567853dad13fa6c88ba53ebb975ef5b159663d9edcf859e9974fa5199f0d99ff556611cb3e31f91f4eacfeb067ceb9ec72cb48ac377b576376b7b4dd41b679749d06fe23dbfacb2e858b5ce17a74e84b2e773d8efa4b55d5eab0c85c793478e470ef5c695c32227973dd716d2d2b8298515cf2b9e4642e9682e3a770f29dcb3f1e54830b40f35919cc256277ab1a4158fa622c6d0624638b63a09c20d8a6084356df4ee47ba112ff945b2f574f5bc333fa23db7ee3618dcb25fb8c7ce30ce059519fe59699f5deace555d6641958defbb473f2dfa728498e7d0ef46a55565edb99f23987ae8316d869574851913a4146fa6af5503c0f55e188ee2464c35702df514fe95612e7c18edc19581683bf4c341bc8e7ab59e1773d7eaed8c0d9e4e95ec5da3e75ff)
(br 160
(pk 0 0 0x0)
(br 84
(pk 0 0 0x0)
(br 174
(br 158
(pk 7 19 0x145ae538d545efda0a0d7ac83b9c6e63a1471a5ed5903f44b70d974b5b0503e69a5a3a61ae74e87c577344d1147a60d990e6bb818ea2c420dcbe32f266b9e0aae35191193d62b0bd9e2a8e65effcb2d1df)
(br 221
(pk 9 24 0x328af11a5e9e43bd716cbf17190290b9e63c568c567658caf6788d82e1868930ee8768d83c56c76f87469ad145b68dbc6b1d91cc55741b8e63d3049be75cc5dff72876ded31f1e4cd3c85cbd75cae743a7b5bd847de2325d2105c66acc755c50778e5fe1e989ffe63904f2ff27a4ee3733ae616b7f88ef4413cbb2c236cbf7334f8cc74f0b4749d399f77ca6b0dbd49cf28a7f2458db1c4a7705817311e931904412ac2ede9159826be1c5a795d3a474427baf1dec5462f844db0c884c6d1591cffcc5a4d1642845843c1f03df95ec0cba8d86dfb4141768fb99befa5dc20fab98f14c7d322958e60a57093c43ee32274266e99af4b39cd3bbafd271119b7cc91b2ace555c53985f22e9dfa3e878e536ce60affdf68e87c439946415a985c6061b6d107a36dece55fb8c1b35c8f4b316aac144d39bc4fd1a6a30a3e3689ce19dbfdda2b847e36fb4751836d3079566456617286778806c13b243d2af)
(pk 8 25 0xa58c88b45cf5d87c2e742f11d454f9b28e6f7285b6b9eb5f836c7de3fac3335c9c8a1937904c64fb9eba8aab5746d875e871feb7882d2bd8e1f19c31d0b598d56ed9fee61104b821f5d8193e8ae7c27f83ce7c26ba683e0a573183cac05327300cbd2d4d67310b78269a63457903ee1638d2f2668f8f38ce3cb9feb27ce8062eab5db0e328a34c3091b6634759f93993dce477315455d87d87d3)))
(pk 8 21 0xf55b85cf5cf9a423ae95914d7742c3eaf0ac8e1688ee2ef119ff06e18af688aafe911544772dd193999f23910b9d1fd67d6efe4d15bb3e67d6e745085ac393eab6b81bbd2edb8ae14dee1a289024065d797afd76e09cf844e9d5eb06468e8347cf6a39bde212f20646af4e6f111c5774ff122f5fe73c30e911ec1c212e95ca1225d7a28ac0d84ad6ffc4770b45d1356f11fe42fe8fcbca7844111768ba7949e49cbd78a84ec99668142c4710b0ee623958aec30385c25cb066682addea6906cb2ecbda35c1caef1688d15cdec19c3e7ac14441b1085c64e6473a036f1238cb19c6829cc828b1084bc9788e8e0d9795e7d6325ec61f3e555b62cccc6fd10aca32caacd2e53a85e0e14616bc423aadb9775b8dc4727897d)))))))
(br 145
(pk 9 31 0x16db5c55e903d82d1289642689f73b8a9ceb3bae03b82d2f57774be86cdabae33cde2a98b49a37bda9b56213140d912286659557f8bc44ac7d3ae825ec5e0a22590f2fae90945b169aede9644436ff071376d4faea8dce470d30cc5aad30432b25e514555aed6a17f1568e99cf3a423bd3f5e3a75ee33a4cc6ed157dec0f6b5de181cdaac82ed55268b2420bff904ff6d5f4df6d4acaccf59af9c394db0f06d88d212f29e17aeb08279d8c59719bc2e4f06c2f60fdafbd9b5fd603bc877a7cc27ce9055462a27911ec2c768edb3ae8a0ebd160d6349cbf27d7a3ea2dd13f6b673f98662e46ff59bc31cd0d49c1cfaef2299cc478c989b65b7845a90aece8cd620f18f3fcc61f30b40f57e1835e63f2c2f349f0c4859f7a5edcf37a1e8b137a462d14cdb06f350eec75dc6315d75d83807aaa2e69156a71b49c149cacc26d7cc55c76882d2bc9f5d8aaa244c20f5b861de95198b4b26d8ace63bd8841b551340e63d30db11c2cdcc5b304b39a74c510f06c33c64146c32f23ce2d147a4737d275ec5a0e3f2b25e4ebda23ee2d07aec7df5e084e9bdc26339e8269a4ee90f09551c61e59510aa457a37bc81fa306d856b4f08f772f54d739e46517fefd)
(br 68
(pk 4 12 0x75c1e473659a627adfe8bcf35b0edf)
(br 178
(pk 6 26 0x907f1d4bba699d7f98c4d0f5dce859dd67b7a6b6f98a9f965bc42ec2bf318ba75c66cb9cc60a0bff909a6244f0b41d78669c51918eba668a56a689f1a2f)
(pk 9 29 0x45bbb0edf3cae8edbc25a6cb07ffdd716c21076420e74c70f1e6961d83cb3086cf2b91b61ca2072b81ef2619d8ae8d9e47c2843a345236b3d148a3fcf1741dcae7f38bbb4efc1ef58790fdf4f08b4c14de8ac62cf18c0a0f9ac29e5743b83ac1e379088b580a225103fa58b4ae07f3ca607e9b467ad15be9e03cde9e076b03a59945db1b60da7915a7373c95c0ae7b4c9a3e7d627f38796165a795d4d5f81e44a6328ad1886fd08448be758681f3ae33ae044a61fa3395cb373cd73a62a1d7e52d46d870e95c9de2ca3865fbef67293b934bf29da6e85fe19673ac55986f14f2cdddf42328ad171b136a3a7635a28d971a77e708bbf05c3d6efa12cf51c3135ce939ccc61a2461fd66b188cbec447a4eeb944f28acd3d6d3bf4f71adc1fccc36f84ee66b771575dbf479cc21c21b7cf6898ca2573c86a29588b0bb4faf68c4a35b7773d62b68c663c9bcae3ad635e994fce9e73c31091d8ebc54e9e31da909a7bd1e544561a3257bf39eff09315344f2b8a1677fa781b0a5df94a76b19090b868393ac4f135dda3a4ebf6a42796f42b609a60e511968adb457297e80be6a7855b6da88b5cdc5e9f)))))))))
(br 187
(br 165
(br 114
(pk 8 25 0xe731c9f3cce4d9de3acd6d98cd3f09da22c0f3ce53d15b6ae92672f639a0ba5f600d54a13d7b493e965d867183bd3a894e0e4dd4fee0189bb2f773debdb307eb9a88e65917c2d87847e21cc8ca2c5a8273cc613036b1ef7e6a18d8e74fdb54dc151a93ca10389e7aa2fa14e3e0b195d078ac0e3ecdce7a85f6739425b5162d7488c7313ff88e0ccd96e2ce91c9767a7f858fbebc4d16071d6d6be05b57bde07bac71d8691db30978bfdee1339318aa3e0579e6f571ef760305b3e439c17eb1c9423cfa54e59cc7bb09ca139cf44f139f9acaa3315b66ff2357db5039f4841f0995d5f096cda64632071cbfdee1923c58f40621ab)
(br 96
(pk 8 33 0xff4bb138d35dabb986247396936993b916decca399519f776e939c0687026ee9e0191e73d7ce9059eb32abe126913882e94cea274ecc26d64673947d79e60e53872f3ba49bfbf341b1ce77424627ed57e976ca693d66b3d0464ccc1cfd2dadda8abec5a68a859f6ccbb6b5590eaa1e955f413bbad14fe7ee11958320b07a88e60e6c9f47d2b10b16ba516afff9363b1080c240f632bcbb1382155329447ebdfb768502a100613aa9fe17c8cb2f139cf5cc0ddbb45b1db7b1ade75f2b5f4a70715a63ff2b05f8b31d33849ee1e11f9964fa119a8ade20957846d6af81c9c6c3df5655957376f64f299cd1b8aff41b0c24de3d4b4f30b1bce9e627157c45693157c42722c2eec1905932304e17cabf779b66ad0365b1d81c7c8abb119bc17c7c76ca454195fcf57)
(br 60
(pk 9 33 0x272ae611994e8338171667d5c579b559303b1c9ea729b66d2119b235b046f135b6675695092a272eeaa119a47d8e8d3ee558e1d791098c986373138bb935527ea6cb59c09bdec9ee68b7db4b665509cae60459c9e5563b9ed99ac7273c4777b513c0fa61327aeccc00b731a939babaacf353b1de4bbaa94c9f855a6337d62edcc6a6b6cc9efa0853cf4fb6cd4e551e777bb11d7c1abbaecaf10b1db32abecae6b198f427438637d9f544f26c8ccaffe2b08dddfbcaf539e60e19ff2975601d5cb31a40cab8b157c44203955b555916f7d3bfca2f202ad246e7efd6fb6cc69c37f8ab338a75f1e69c57e7b4ca751bbfb8bb97787ee4f2ec0cf7367fc45ddf4a0d2a7d0f3ee513dedb45aaca19f8f78de98a2662bbed2aaf9f515fed6289f5567a2ce5b7562ed2771a8365095e4c7fa88af562722d1b0f86999cae3b6196da69d61a2bcb327701885766b1e90e463dc68b29b26cb7d8341396683570e81936c7e7ed)
(br 87
(pk 9 24 0x7b49b26cd059acad1b155aab1d9338f8c82c7a6b03ab83d57e309ba601aac4c4e67cbbd11ab348703b8c7af5e4f7510ee7515ed3193cde1f3c44f98a5d58ab2cfcc3e651fa3b31ed44dd564da668ddbd78f5b57d0fa17c831417cf26eff34fec247e9fec60d6b26eff6cc0e6b753efcd4431c517edb62cee7b2d83bc6c25e628fb43e32fb4d93b964b6cb36d5568ba7236e7a9caf209ac9de28eb4c64c77fb340ca12ec4e7fba89eff0b2ec34eb5a7ba1d54f7b693df6a73fcd16fc8062642798a33f199140633ee3f516413dc845120bda579d976fa03afdeacf3ad1ee766671a4c9b8d33381e5499f0c6f1384c76ae7b9ac729fbcd561389b19563b1f7915c8b46c4882740be4e670c99becfb51318269e174704e120337899081f5d99379e83e2128e9859e7f96419a44ee55abc98ed3ac6c819cad63499c2fb2d941e867e41ff23)
(pk 8 23 0x1c032bbd80776aaafb34d67b41f79ab1e5c6172780da459e7947dcbb2b9e8ebfb998f2511a5ad5633a7a74fd16034eb1d99ac6214ce071e9949ff3cbb0eb2eccf6a5d89cda97b233fcca639518cac3db77efa609dd49f82e7b67e45e7d1015bb8d1d4d5c61a33f2327ef3b508f4c3272cd9e9ef6a136a0e26c761f5755967bc848f4061769fb9cf76476a3e633ee7bb03b6a4f6cdc66969aacd6337d)))))
(br 162
(pk 9 31 0xab5ba8f3b2e64cd727c3719b9cef539bd942da8d47b407735d931c9de570991593da3935c6bd237a2a99d27b1187077268b702392bb4ba8b20b3cf93fb8f6232a8e67675059086ff74388b07f4b9e9e0d512293dea470d116882d06176bdf6add9f2bba4e47b11944eb96463af7a96eed2bbded33d4e77b83b94c3a592cd0663b8a60a8caf6a9dfad33cef2cc8b270e9bb4e783da8679427a83875362203a9e58740e32265341db66589c5bd381acfed4a707733fe8c09b2e7133bca17526f811d9734d8f66b942f683488eb1b0889e670d94a8b3baa990e32a2c2fa96c20a96536e6262bb2c660da3bb8f90d407737ababdc32b9a1ca7630cb2ca10594c894e7bbda166fcafd3a9a60e7bb3ee09cd2a26755da0da6927779a7968d942b2bd29c349b450f3165720d4c4483c368990f9b51a68ccf289d10836367ae58f7d252ce63d945843a440b5769887ec72906f2eca9ca2744cffa6f76d4d21d1b6116c57221f6983a5b2a6744e291b6570221125dc5b0ff3)
(br 156
(pk 8 29 0x630bd030966a9df6cb0dfed7bd9eb21d3c1e37b227556571bd9740f0f91cbe630c633770c1165aebb24176fa4de57318ed4c29e18905fec11b0d373a65732e9fdb7f30fe8ca030fabb7a7cd56d9955feb75101528f9954464c2ee19f582cd90b9d2e61f32f99ee4c760703f665d8188add881f6185c1e4114eef9883b330f2cd3271bc64af288ac16b77f95cabc0857112a83dfead7022669e93932c4de2cca1706f96778748fcdfeab2ab81299a5b3af89b0cb9b2d4b46d277d81b23559aee07cd5f34ba976b7d18dfd3a60f05fba22742e7133d617bb2ef3e3b2efafee5de7734c155b67ad9ddddacd1365f75c827f4c78111aacc65134d7796177a6ec060d8995ca223d1887b70dc627275472be57f2cf633)
(br 200
(pk 5 25 0x74f28d8c0cdca1613bc7b3173c565911a4e697363954150ed7cd773ab5ea47)
(br 192
(pk 7 22 0x73874a79083cae22d6789334d0e51084a7399d3da1529aee3b09ac8b25b09b1aed8827779f1ced9ddbdec599ae076d56d93cd6cf9b50a819960540fffdfddc6074196709d66e505b9c376590eeb9ad9f34bd54e7f468d4fa23)
(br 174
(br 116
(pk 7 16 0x1de550ac84a66cb5a7964aee930eec27dd2de2f3ce78e95656573b14c3bcf05a1f6513e51613595dd2af07d741b2795dd26578aec89741fc31d07573ca1dd265f0dbb8d464f5b6426fa9cb6e53dd94443f1985cf06c565f31ccc3cf1975c5b089d39e33cf2d12895d140eb7ff)
(br 193
(pk 9 21 0x799d077cee91dc087aba1fe795b14571b23594567b4bbad3bdcf2673cc264e7a2c5b5dc648f745c7acef6d58e3a1a7f104c5715376d4e79cf93e179909372bb0bccef30273c1fba35c50d10bfe84c3c6fd73c9e13bce7a2f7a6996c0dc3e6135739e652bc8eff3585c425527c1b576862ff4d64ce910bb15866f0ef2936d41dda8ed9f4549d1b33e0e77f99e6a61ed32531de187cc67acd693a2f3c1f2ee64f4bb0684277965a1e8afcf2b5e82d843cfc2a811d0c51c21166aaa76d4d1f3e29cf3d730ef66d66ee936b1674b5ce67298873e1dbae96e4f099554134fb58a2df3154d7227388f7ed581ac46356ff938f5c37628b4734f9336445762cc1b7f97ef38ac826549d4b55154fd2a0486362a98db524f84ca1b1d64dc6be13022dc7e99445775567cd61fa35e6ef0304f0914938579e77a9cd769)
(br 197
(pk 6 19 0x1d90d2f27b7081f15f6aa94c44d2da9de2acdc1f7e8f3e65fba6228fd2a3a3dd709a897e9e44bec6357538ae1b)
(pk 9 32 0x2e835320fe787c23a61e66ee629e8dd767ce775d6b6ba0d85c9e79088fbfc153da61deb6a5168f9e120661aec98fb216b089848465f67909a7104e6ff31776c532f8f1ba078bb918b43b8c76e711e21f32bc6ebeebfce7b586ad2f137a06278419226b2c097a46776cc2a78645b4dd763a3ac2447a5a26a2a6d4d31ee9154e9601a88151e1358ef617cdec824447885142440a3ac4c4d2bd2d07986fc8f8a62e8795e124f87c8b28c3e78887cde6930c9ab8aae7864de0f69a9774cb6e2ec0c59b4de69b88addcf450b65520a2abbb6e6399ae5576c4c3e3b35a9a575383d1425e6f2749b0a8dd26b6889a7d7393e7795c8b1d6e17a06d3ba7a95fae35e289bf1b9c1b2635cae19cd269933c7e4ef4dd977c085e8cf98640d4c6243b9877819d09cbc67b47574f6a98033b14ebb3ebd104e567cde0f0baeee327a36e1de06bb8cf007c6779a8c476ec2de2936d5bd0d81b00c4c1efb0909e3db84ce9ed51d30674cc48aa821f4fcdb5209f4e608b417a875d68a2bae269cfcce9de4f9a2aa69a7344f69bd238ef8aaae6c32fd6b848362a8bddb81c3ebb5310f4e6907bc8d))))
(pk 8 30 0x395ed73888bb4d967dc67781de75f134597d15f9e2cbcc6784556722ec3771acb11f52f88ca11e6c5c64f8c0955ae11957d45db77a88c1b3bca101b8dcfa263b8ab3bd7ed7dcae356645e7379426bdb6ad22889ec3a623155730488ce6220ea6796772cddc6170194407bbb446135c8a2c2a0bcd9dee79640ab8dfada8c8dce3df997757d54f36227ab59f1d7b4e431f3bbe91d35f69)))))))
(br 115
(br 165
(pk 8 23 0x2ad0e2cc76cf8f472e78bd764f35abe6973a7eff11130ad1b03600773543f2b157c1d9ac89c8a7df3175278c4bd3f2ac4fff39942067315dc6cea279597b19b7ce3af8364d541af29a435261359cdf12316c9be3375d4d2b37ef420d50ecfb9c560e2781c626b97c73f2a9875333d14cbc273f18b8d9fff01b26222b719aa31986b6d9b5846be46278a1232a8c56c5a3a0ce13af945aceef5edab66a721c669f8bf4c02bfed19bd54bb1b17989f27303f7ca703ad098c6565379)
(pk 9 31 0x22abc22c4d69baec249ec77f8cdce06b7be39ee9edf54761849be44b5535766279265be9984ba4c1eed9e5fe753a0188a84ba0d9772b315bb9dfed33ad39be278acd4d23d3aa9a5976dceff69a6e872adcf19ae988498caa594ddced37f856eaa635aee5844bc131ddf21c1ea74dd8e122f7fa9ae75bcfc6fddb9c1aaefcfe91dbfdc6b3c870396499c2e1ebac385ca7760b58e5da6e749bf388e8726e36365ce9fb1dbe761213e8ffe73d640e9e1641b7fb9c19f9f6e45a681ef20ee16230fbce7964455e0f7493bb0eb3cf207ab3d42ad64a306c9f3bdca4de7dea0709df30f4bfc3ab7e75d8e9c2c4557939d3c986faa932f01b7aa7aac5e7a73cc5adf2bce9c38155926d8e8731fd79362f8b5a59eae377b83b97e867ab366749ba7c054eb9d4d1597a4df66d3b737debc9f73b8c0e9bfbdbf59be471209f3ff86f07a282cdc4c3bcf0fb113e1227c7d33c4cf25e07ee4dc5e309772613df37f6a79ab11d3c749f659fe5e5586cd36fb9eaba7f73a8cd6e635a01d6e4c278627f3c61cfdd4d20fabc221b4dc22d6030cbc8d4e5535d7fa9a3d73b4d5a62460dd5f3cab53f359c85e9f93cd67b))
(br 107
(br 125
(pk 8 24 0x8bef114ebdf73bfca137b8ee8b9349cd95d99dffdc69b9be5e66f3fb984967b8885ca6130dff7b737cd7de11c992cafbfedd4eb326994c5e229538f09bd4f678ab09fb88d4eb7ba6f1989ad315d68a27b8bc3f74a172bfd88ad267ffbb8dce2f4f1ca3e870add459391ec22839f8c5ceca0f96a9b3ea8c1f4d96a7356bf27bf0e36cae0bd5f16a75acf22b4c562245170fc6c27c542f6e88db56503ebbef3f433e5c1791bff55aee5d877b44677b6ac27e4f7b11ec2b13df37fdd3acc3b3d3f0f)
(pk 9 30 0x5aef8c546816a9c456fcdb9c8a8e752b468f554f7ab0a22cdd7cad6f9d7662288bfe4cca09c550915acdf5a90e453d02eccf3ef0ec508339332914f426d7a229dffef2cc5d1f3f42d7fc3c33cbb7faac8aff262322b488d9e13e6c2affe6c4719e4ca126e9cf232879449b1c7364cb521cca0f99cbb3deb81e66ffd6cb8952ac4c68ae5c44e402f4670788ffcdc2f86b7c1b1d92e473ac7b07cad8a244b3047ea967b5f97af71509cdcb84efd04dff2e33cdf7f9664f92e25904564f8ff067ae935507b093e136b1cc576ebe0e5bf16dc159e498ec28662b139b89fc515ecc5d59e1aa7328f4ef28985ae290edf62a7feceb25eac13d2a1aaa55cbc502d3a6e57ce42d056d9bfe2d68882f52737b0d9aeb8888127b9d549fb8f613d9036159172cb233ee0f7aaac46392bf3f4b94403c141bab27abeb7119d69eb4f7558e49e0ceb727cb02592ac2931647397126ccf7a62b4d91461b982b3c6a4fb66f55babe23d33e5a29f9deff6117b7ab8d855a4c7b0b9e5be0bb4d3cb73941979ee3dc69a22eb77a8f4377eb8a32d38765ead12c6622236fb1))
(br 91
(pk 9 32 0x28ce1d23e98b6511cb2c38d6b643a7d6795e172b974c91594470f1040fdc73cf0c56db3eecb4d2ababb3a031c930e355f77a8b312da69f8d08bfc1f9ba9d3ac47848f7031dec77b227f465737b078b69fb2c9e5e4feacea19032cf915dd39cccaf6964ea062d84b5527a7e27be4fc8c1126950d7b54e3aa9f4c273f0794eca9d66f62376c53f3d4c1b745bafaad5f61933584cacafdb9d52a650d08e9bb637e6d4cd339e4e9a11da8063b5faf26f9e94ee786a888f372dce45b73872f6b115f22ab1a9d51422d332fb67e134f0c323bef6aee512bbb65eae9945b7fafd4dc9e39cb1cf26d32997869930bcc10368f9ea74dd56e5236de3b09b0a8b32f49dcc4e7cdc0e26d1a96653f597889bbb142c991788f21cded98f5ca075da9f7c3bcb00dcf4f00dacab12a68aae7b4c3c45596183d96ca2c8aa533adf0cd9e0fa78b6a590e2f65bc55c4d9b2740337b2adfa877166d1538d76fdc338b21a012dad3d58ecc40cc1dcaa235ba7fbe2f5fa0ff3dd727b4d42538acea2f018d35fad0d22d9305e0ef714682cf29f9335bae0f11ec8d5964f2b79e7b)
(br 161
(pk 5 19 0x11c6d690ecb72baed1288f419c6a4f6cc5e2d85c160f11)
(br 83
(pk 9 25 0x1741b0b9bcf79be5d973bceab3c8e140cbbe6619f3ab59a959739e567785e334f0f2ef3fa713c1e24ae6fa96938485c3475893e779adea079cf1fdf17abe4b854e7aed573fa705f2e6b0a444b0282caff38ea9a624c259969e06aab7d5f298aed72935d9cfcb0388fba57dd40b4e233b60cea711a543e2b25a7c1acb29c18ffad970682a5e7e050d3b0ad3f0f37cf426976314a70c77ca72f55b3417691a766b423260a0b078189b99424985c26d22b0991154e5221e23debcf7abaaca7ad39029ee063907a5de4ff6ccaad11ca6e6cb9c1cffa6e6b6cd44d1a73676d90e119e8d12895d8ee727566fa9c449613b77a9cf029d82ee7910f5143c1ac770ec5f02f0e13b6cca1181877be4b92c4392f9dc1b7af61cae4fdd044d4bd0195d149f1e86eb76f62015565dbe2d8ff0f510193eb6c27cb91b2c2d9106718d395cbc1edd5521d4edf719d65d2a093961debcc4971a6cadb27c4657ad2ee31452b12d96f20aa4c6a46e37fa9a0d9fe830961db3539d4d672cb7af7a8ff275a39e4c065e112585e7a5727d6e790995b48c4ccab1781ffee790ee73cade7ea1)
(pk 7 21 0x644f9379714f3ee4fe5cf72f2ecd69fa88ea23a0cca7786958cd3f11190945df0964f32bda2f4fedc973a994ef4dd6e3acb69d684b69adca2f71e62b2dfe77a7f5612c36acea4f09419e77cdfbb145945e32946b41e07f65a2ff16d6e06157871d117fcbb126e00e5c5e6b0dc3c564f3eb6888b95c601b15bbd5fe34b4ebecb39))))))))))
(br 115
(br 171
(br 107
(br 95
(pk 9 29 0x962d69c2ecd06de6addaca538084b3b5ced44c5db5c3c5e8bebf76c97317d1546f759b8694f0b9f497d5f5380476e7237d89f803ef84b3aa2b5bc8a1e7042ed53e54b76c4d72acdce031d8064846b95fbec4c1eedb4c02d53dd734e7b8048b9c9a0467d26b554eaf83dbc4c695cad5a6a58ec44023e0ef546f039b0f9534fcacf9d749e4bfb937a70fbcc4528a3d7a3505e9c17976986e7529f3ebf7d88dced626da4955f2f249acdff75f8d4921b633a9c6ff327827be3312c9e4fa19eec389cf74a37fdcd7962d4ebdd525d6585f009b61b66b750de2f9f54eaf864ca0101a2fba5f04fdcbcf79f812fef91d7ba32b3c4dd3006fe968ec7cc24b70e323f9aefb37a1afc8e2e65b9433927990edb0dd5f26e9e35efc3e5a5eefadf34c06ea1f76bc770964dc5fe2a6d57e7d4a57c97d33cbafa464951e1f928bdbe527ca7ec28ad3102bf1d8fa9db8337f26e6b22ed8de23a61132a6eed93e273dc0d14f70f85f5314c46e4f708cbd960bf2eeddd1765ad33b5f96e53ba9b23ab12df7c44df234bb5c22b713d487c461189c1e7d5fea896ddfb3d)
(br 103
(pk 9 26 0x191262a33075b71ac8f04b102d3d12e4dd79692bfad431df097b87e97651fe7e11fdb13c560b90c6572b523978d2a736c7f0ca38487f4c7f78bb63b75c3f23a5c47b4c95aa3d8f4c5456270af8ad87e05bef543190bfda4efedf1fc5e2e1a5fe5dd93b265db05faebbb2f88f25cb538213d8ef82f0b61dcd7ef08f1fe2fec66a4e704f4fcb2fb949efb11e021f5467af7a382f37e5afe2b2ef60af7e49be014b4017bd72cbe23dbe5efb193d09270b988ae8f19bbe270017fcd127db8131513459ee20c962d31fe4e0175c8f14a71ea4e9703ba236ba5d93bf8cb4c478add90bb6043e1fbdeeb8db23b78fe4a158fe821684e2d4624b2ed3f78f959ecbe23cbcf7992cf3df77b23f8bc7c3123fb617b7cec315976f18bb21f76c5e0bdfc8f0dc766f199385e3da5c040b478f64bc2e4a39669db7f13dc109c7046649bd1c6cf345186e1d9077c7f2f191ec328e0112538191)
(br 175
(pk 8 24 0xab16629fbc2fe53d342f7b666212c374a102feffa8f797d7c4f7aba83bdf179810bd1c25a926c8e2f61263de17c4eace5233ecb8535f7bbbc2f26862a7e7de2677907723ba362ccf592f97b539be9b85acb610fbb653cd84b5cba5d231ec72d992f4e13d8bbc778bf2c1f9fc49ea3d0a117cafecb3e447fda6c25e102bae1c3dea69cf72f56b353f619d4f965a4e1789a45f617b90dafd9bc45e28d87cfb2ef51ecd725d1d373161bf)
(br 183
(pk 8 23 0xd9dd34fddaa655c8724dcbb589e974be0bbe42f0fcbdf27791d7ecb2cb7ce0b8eeb9014ac2645a6ba9b942d635b2fd47cd5afd29fdc225a82d29aea6e4f17c697beafbcc3bdd72bf5aa224be394bb126c4f19995a65ebf5caf5316f9d4f43664622d634ea96d97a6eab09c93545fee002d634e9a5e6d3f6d4469c6b072574ed986e6cb9c449e2f4fdee169aa470f89356fc5a8247d4c7b93621e9bee49a0909984493ee9d556968b53b5f8eb725fa977e497c2d4edef362785a65359eaf735abeb7d9924e4473d876052b29e589e3fe984ea8d355b48cdce9f88a5a652c9d43d2c9196ed5921a11ea5f0b9d4f60f6e95abe367a7ee5ddf1d6e4be8f)
(br 191
(pk 9 26 0x148f95a8bb4435dafd6e628b00d7c596b88737164c47aafd5817daebf5b805ea3dda97b2ecf63d0dc02af8829e2b2dd4db59b56bd57e01b11062ddb1d6ad72922997bc49a5ba9c6bad448861fd525ced905ef219a4f7d6634cda2cd6e0a3af1ae269a42fad44dad4248e5eedb2ac0d982b52f04f156a8ad5ed567521b576635b2d1b158c5ab74f4d53564cfdea20994eaed8ea3e9fa5ebe2f6ab5baebd4b76babe3dddd1e158f90eeb30ee2da5c771ea4ee2a12175d5cfd9362d4c4d405b75774e14a0a18593515ea848c4597fd2195baa970f724bb760118a9f9c36cb5166936e29ee8c4cca4ca0eb67dce0166a7e839dc1a9a5bda4ae4bc617f268976fc5aed85598d726b9fb2e8ad272dcc87e6f3117ae57a1fd6a17668db0fd964749c645623ddf105f6e4be3d1ed843e4f1675461d5351658aec2f25dff69c62328925f17aad0434a4ea8c43f4e4109268d2f52ca4bcd2fe25d1644f72a787)
(pk 7 21 0x11df622d3c4c865e7cd2d7e9ef5a334fcab264f2f1f3f67bddbd4fb7557c4fbedaca78daa87ffb2be552f51e65a780cb72af55d51845a0f5fde28b0365e6f3023abbc615a9bdab335a2c4d158a7142b779d4dea443bf07a7d716f5037ee7aa5f566fb5fb12dcad3d7980cde17a7976be77aec697510fedeabf17c52d7))))))
(br 113
(br 92
(pk 8 28 0x22fbca75d0522e5c0b762043d33c0a02cdc8e6bb2c7b4a103ef2c9d87736014ed37204d6d55382d7a3a6e90f09480b4a139fdaa470535c6443df2c94f6d3ac03d0cbc2b0a5da58165c0b76ff2ed96596525ea0895665974905ef238bd8ee759e939675c85cf92781e7ac26683d67ba57e596591cf9614da9ac376c2e56d545292301e773f14e2327c0e32868a52c29b2f5db5d36cc72ee6b09d04e3d809724d)
(pk 9 32 0x451ef5e897b69684a2daa3099c38bd0153a19048b5203bc3d5a52a91c82a70a25170285ff021719f2a1948054ee9da83f5fc0223dbee527a9ac7059f270224a5db450bddcbf119484b6a4a4d02cfc7f6b9b5d2dc143cf783e6e2e8145e963b4dcf92794b4c467f614fc95db2b05c1399054dd74db34c7a742077cbd91cea4f8368b74942075fb09aea74a7bc8ce9d5209ad726f896382cba0a17d4b4babe0123b1cbd848ab27e2b70ecacdf0717584ec15286ad657c460109238cd3ae4693d8a76b93f5417f7e1c1b98769935c9adaa1700bb6f793acc81ca8cba381c39672a9a62c70b81c28482e6e02fbcdb077be8d90424f7ba3d804df36cea320b12fee9bb544675284ac0b2382bb21022fd7cdf6b856f705c70f33434ef9907904258e05972699a32743f92edf36c3d8416f9c3))
(br 161
(br 77
(pk 8 23 0x8c65ef5fa6f75033d290cef25f5ec648c4be83b801254ff67e23abeb1c7dc389fa9893b37cdf35d8743265505f10c9978df2325227156f855384f61691ea67955ef35c64dfaa65a9caae71c8044c440b0ad6279164deaad27c5da99e2988b087ec3abcbbcb4d54303bdeda82a92ddead656bf2bc16c20173b1c643b138bdaa15a92fe28de219bed256c2327d659d4d0fd8613932fc483b235fcfc2f227a83f41552fcdff16cc9e2265aa8ec0e7d63ccf57)
(pk 9 27 0x17457e195ae40a44c357298a5abc2c0b843bed8df09e9c9276d9b098a804822e539902c22473f94da611dd0055d84f92508991ee1e38143ec9c376def539288cd30f046afdf061c28795daddbeb80b248bf20798772d30b80244bd76d33ca6c2639949f4634c9c507a8ede1ad4e0b1d85193e4de8a1727e598e5bdb64f3b2ea3af156d4415331d4b256f9d82afc97c48aea45e0277ee8e58e7f049330e13078909bb6c20fbaa703f6a399207cfc218864fdfa776cac2ba09105f3b05f1ea860b27ef8cc4472acd8fb30874e0f1483cef7bd72babf1ea094fbedaaae7cfe9ae3fa661baddced98d43be2aacc2e1aa98ac22f925f13cf43f5c554e7d6cc9e94d9d7c0e1e84949fca9a5e8284d282c039e959f217e5336e407119f9ce725e0bcaf2c7e04948f1d9b0eeae3b9183489532f5155c2636c3cf513222beb314df4dfba53a5f0989e159e9a47e8be50b4c7f3ad8952d1d6097c8a71607f6441173de4585db08cbb872ee10ba91d56e26ade2a11accbc5babc4dac2ebd45ed0cfebb0f410bc869b8927cdf8a6f1054afcd75565))
(br 173
(br 95
(pk 8 24 0x35619889b1d5a4f07d5c374fce9f51a4aa4634bddac767d02f2c302223b092bcd866359303e7e27e1ba42ead3eafd8e24f7e01b486a3e27bea283c4d5a333598fb8bd8998ab4660d90cbb1376c4b45348cd7262ade90797f3709b2b1dae1adc1dc8e62ba6a35bffab7a961af7e6844cfa2327965ea3029f8fc697b97954d75393ee506cf59a16926e9e1f5dc4f59c69269fae83fc73595b76f709b7ef5b702e72f4f9b66bb94d8e3fc81b1143bff734d3c4311a93dcbc1386e06da49e6b72aee7ac3ebfb7310643711aef96fa3dc0c9ecb08aee9adfd40fd869e1bbd4c4bd84ee9684f406c7c53a7e18694fdda9ae929a6b4314dba3f13dd9225911c9)
(br 103
(pk 6 20 0x37b2f29def458ecae636eb3d2774e68d72b7894ee9472effe8b52685e1427979ee1c446f61f55)
(br 71
(pk 8 20 0xbca709a965ebb5691dda450ac8de523df53fa07e5ef59b9887a2f470bc86593119e2913d76fbee0fe91b48935c1f68f1f27c654b538043f534fe8fe891790cd72992bb478fb0c2a759c15c8049bcd25a162684d322b1a10f9acca1292de378adea8e5c84d6f4d9884be421979eef55d4fcb11c5e927c8cf88862f7988cf55cd32b5a60b4fc66e5a700df44c46bb2b988fa0d964d42ebe9cc4b3fa82e7be771cadeae23ba1ae8d5ea5361312b009a60a1382f4be5327db3729ae8677a75e350dcc4f4132f49008bd7cb2c8e19e3df1e9)
(pk 9 33 0x2b5ea72ab49a464f8679a10509aec1675bd4578b5ba914eb7fdd7b5c26a7f70a7de36cb76cd8afb022ac8cf7239426b93cf73488d5ceb63f46dccf590571e90e6db02509a424ab33ca69630cd89a74aad85e246b70133ef77994caabf5bbd49e0ed76d2ab0fc8c5591a189b23d815dcb0cb0306c72f50cf1a57755131a48c1f5309a3d223b0f596021211abcd94fb02bafa0f9a486120aa58462736e92f26c257e749e8fd519c3f7d45f05accff7a2d4b092ab2c392f7aa9c2ff150f556aed7e59219f5566def0cf3421197ae85f5b82a96e95ec54615c465e8a6f0935b0c051e87c264eb75fb48469f8ac83b87c33ca63b057152a815b305ae2a5aa295eae2b87e961e8bc5f5dcb02d3942f52043ebde5f371f4254b7895e2b97c913662464dfb937ef3a5f43b5a9ef5928424336bbd41661bcd416edbff4bd6395c02f14565ac83790396eb804238a2bd4bc58f33d6e7d9b09690f4a4bc5778d2c4dddc3b658bcbd849f57ed250a8ce2f88e34ab9f4a10a167dd96522baa9d2461e9784bd4a135f8a8465be192099b83e13768f1967d00defa746d173612092f5d29d48a5ac9d62078a97b0be6e93d93de5765))))
(br 179
(br 83
(pk 9 22 0x5d3ddfe9c563b76ca43900ea60a0603b1178272611159d9ac4dcac16e82cd67e91877da714f740b4b5db356e3b11a2c3c7c0d2a6aa3e2cd4d2183dd92d5db3fae9d7892e12614704db879bd9ad7406013f2134e5d5a8ec0a7f1dbfcb08ded1d5e16a440fba3b2bc8e0a99ecbf10ed4e408565a9ceab0acb238ec3e788bf8776c03893a3fbb60a7e4d6f129ae8ecfe5bccd15efec76108a39bcec9d76e9a0513c88eade79ba1669270b39c6edf0464ebb9982683c89589e5dde3ee49c482da8dce4c0f1f5ad4a61bbe58e1807b78471c378973adc0e7657b2c47ba009885816e4205ac6f3b868a8d948bd5c3021814f3dd5e2f3e54e051226fe2b53815674dca4f9b6c3026ff30b9a8d4d726b14cb87d0a0678b0919d26a302bd4ad7612f10f3794804a614d40ab8fedfa5b6c3976bb6862b9f49a133911ce87205f14594bb22b9d9ad4eb91d223f)
(pk 9 22 0x14c13746445f46f17976295bb620486d4615872fa5ec0e6f09577883f0f15987e81e47fba2c7e14097d31d55d91fa7e4c45e57896d46ed9820af107ad4258c70e2bb78ae408af0a8f1c3c3fe1c4095c5aa2c0e7d63b782a96c2247d2b8493e6b8362a30f954e0b518ae40bf215d6a3f4e083c9e206df0c6181bd6d1417c7d3f096b5453ad89a1fae948049dc408c7c3ec937877a7c2a5898659a2586e704fe1386068a52238fd4d4fda6296b02464ff86c753516e84b2f6eda1db99a5b891644b1f3b08ea4447605fcd13726f822b535c69111f09a6976cc12c91a28184db90dcaff6466d34fc29cfc66b909da64343b88aebb66192cec3307fddac2ae1986177ba3b518453c5abd609dfd0cdc3b76985d3bbb611a6a5c22c57205fe92c90c8105e4e59d149b78ba63b788f3fe18478f96730c0515a61f879d))
(br 191
(br 89
(br 204
(pk 9 31 0x14cac6d8fea606c8ae997a6e77d36635af7b68b19f5ed661f47e4e6338d0dbfd09a6bad815da6e4309ddb798bd57afd2f8bd11567e219011f57626bf9705f51168f1111588fdf45a5d3cd91ac6b97c71de72f6e7e6391447b0a9aeb94c5ee587c6f22326fe1c6fc70d6faaf362b80f02edadca6d3668478e9ff44df3367046d9f95351b45b0bae16af19b8a321bd142e23cd6262b3f28b5ed3b9dbf7b0eba1faaec7204973c77d6e242bcd82b11ed363cdbe92e0e0bfdb6100e8c1282090f2ee1d4b9671f5586ebab95f9f44c59f7c9b116b2bc64e07c425ffa6cb1d643782eb6cd674d5ce0b1100904bbbeb1c1eb3c247bc07c47a68456b716edef7acf008e81c6650ab311e13a7ee575d746b130b91078495fbe0b8e8743e4e0ad5d2759eedbde3f9d05bae23d74afcbc3049be44d0b66330dd3f65815bacf9573726f4c1eb92f0df17dbd2ea3def20876cf6100b0e93bb603be8d7a657adc562f65)
(pk 8 24 0x5e82657478c8eafc8a4e633dc849362b59c05f3b8cef795d770fd59edccb267a5d7b4be15e382bbbaee1c3515e10e96a437bd87614d88a503f2f6f8784a5ed96fb3fcae70b8076e13bcd5a0fdd3b659904e562f133e24ef4dc3ecbdc92e8ae7310921bcd856e1bab5940de381b21905e2edbae325e2ceb927f7715ba8393f1594789fbec203039137f0e250c093365e2c7ba5ba196e025b8acd96995e414fcb27d5d452b87f2c6f0ad0dd7d42f440ef8c48ab475e6b725f27b1cd915e2b9709e3e332f25cc47e1bdbfe251fdb0781e744e0bd285eebce209e2de6c9ac3e5ec5e8a353ee58aad987cf5edadc5e0f2dc3fb511d33d))
(pk 9 30 0x9392735cf56a269fb4cae3f44417c7a0f35b9d7ec713693b75f4cf05f122a9bf08446b1127749dbc25f91ae0f010f422de4ab9171aedfb712f80c1c1ebf83526decb0584a2b9ca41e8a6de062f6e4b508f0f13138df3f13f5336c520fd3251545edf1379a6780403c259038af5f2505f6b9104e0180584898fa69f89a5a61dc8fec3b7104b3257e47c018f52edf3f8bc9e4a4413db9850c29d49e88f2574dd309301e7e29bdeafaef6c1e5d4ff3411ed9663f30e2ce3ee7c1d277bc2e36cb553bae22f32a9acb201d0708abb0205f8a47bb64fc3c6ba96986a08e69bd9487d04414be20ace3ee11f45c5999e2085faf8b56b9a6269731569f213a7ebbb0c4782fe6e1c51ed22cd2e9e0f9bf87b70d56efeedb7b29db2cbd4fe0be5372ff92cafcb54cf4b4bd14f0e1a8089d5a7d76c4f22c6714c44c101dc66111731bb06edf2d5d26cbb6e7279bd765b99ab4fac39a159c3d37faa28197679fab58d2f50d24091262dd4cd7a635d7c5b932df4ca66ba18750089c441c22953f9b))
(pk 0 0 0x0)))))))
(br 179
(br 107
(br 95
(pk 9 23 0x12b0b9cfebb6732f48e010b57390c4080c76705fecf178730784d035d28138264968cb5ea963b7f5d0b8a8efc39eddfcba4b4fc2e7d5684e47cd04a26940affdce09cc4b5987c2e7bb9dac03e37dd79ebcb7e700d1c4a463b0768f3f3dc04d5255cb95157466f7bf04b2a311d0d3fc208d1df54c164ec95b0226bda1deae1019b5a73985e4b74880335e10b9fcc3746f78711e732eb0efcd1e39d289b8d88e607e1ca65c70406c205daeec95726135dd1f9a599b147f9fbad8394491c3f4b464fa609c11187d728b6ed337b532f535b3adbc9d92e9ac40b5463ebd6a2629550fb34537b934b93f2034f9871710c88ecdd3bd8fcb9bb6156e88f61d9dc8d14c3846e71d62984b73796f30d3f29b5514f947597708533b797f87275ecafc0ef8dfc4b3ada96ecab50c79204ba1e21d6661cc2decb0fd157e470bbb2796b0a6eb896e76fa28814fc65aab56126847dbf1)
(br 158
(pk 8 22 0x7fc3ae87c5463fc5aee5d3278f6c5526804153af2607ee83cf90552c26904238b8d8fe478048916d5d3098bd2252c2c3b2c7fba1fb6a9b87cbd47ee72911eda90d6e94acf11b2954c4bb7d9dd857516d57f7316ec23cd9faa971f22bdf7d34eb421db8180604df5ddafef6aa85767b6a4336b87290aeb44313c29729d2894b2d5538aded133e896960da5d3e21f8fb84f5309aaacee7b4ec55df13c4fd3cd09aa45b93bb84d973ad9ee25df0a33bbfe130e0f6d7c4c2daa2cc89e7cb0be8233ed9ecb2911ed307aee573f)
(br 104
(pk 8 23 0x12f2eb96a982bf4d907b978c533f6f9ce9e255b93c96ba6f93c7b3d6a5a7ec382929b24c261be9edd8ce134f07f2e61c969fbe42c09327ab5f45327f6e6774a3eb78058476ad1f308e0b98a6959dc9769097747f7d1701f164fdaa7f2089601349f54c87146a8891c86c3a7b0b6a2588f29f8894865bdd1905611291e4b88d3fc312ccee97252789a7f8714c5bb06964fd3d5afa14c9a00dfc643c041db0775d1b96e29b793f3d899d6c1585cc1f5bf89dbab4c628447f08d05149b094c4bf1b6cc306e73e1e68fe15a69f91d841f990b82ee65201acccbef12eb5429be8e079da7e6f8fcdf53db8546408ef61107934a43e0f83d289f6773cc59144d7329c044a476a80ce63b00e1f7)
(br 176
(pk 7 19 0x8b0f2b2984e13c9b792f4e07f88288a26c25fa9e3f4a2ecc30fdc6a74f97da8f5a6ef3009e49625cee03cac4dce4bffbe9ce376f852da9b58b29cbb9cfac29bafd720333155764de2a77d1dafca4664f1fdcc731381fb5007cc0b729738c140cf18bf7)
(pk 9 25 0x46dc61f0fe71c8961388ae7aa1cd14d97a84e0d8e754f74ce1e8e5573e7f71660d9eb6a816a39d55f2f639798021e5dbfa3db580b4138cdfd56ea87b0f56627fdcfca50964bca39529adae39a2dbe22aede247f7378c87bc87d11134bd29945aba4fddc15ca2051607c3d33ed4fc949cc965c0f13d3f730d54a169e403ed308cf1292c0087ed4daf2df8a4df72031877d7b8811357e471ce5371be8815f89b85ebcc3c58546c38781f1d661d0c1389844967e5371abe15ea9c6fae721918d6e5195d9cc446651e739f887ee1811121a509d5f290188fbe7b82ee784df4fc3c5b934fd5f4b92b3b92fe2464bacf08a5397e439a7efca2c6abfbfca36cd268561eb932c665a62a3ddcc737e608fcf1a4e4ce032261e5ca6024ba7ef7658c9731613a677653749c0253790024a79f7079fd1982b794373abe08a55c804ab3f27e430d89ef7259726e0f0325d3f753556e465b9c846398190d2e21fb89c2dff)))))
(br 72
(br 125
(pk 8 23 0x9f4a0d84c8cfa5da3c740d81a5ca73ddf903ba7055785aab514f6045d5ac75afc0771cfb211cb47981afdd93fe9287d3b87e4b53a23298ac82763556a4ee408e6f74fc460be4daaeba4f1b17b1638f54a6aed336e8a72e8b0e9de3b78273d82e4be3bfc6f9380613e338de74ba562d51b218adbd8e73f0f697a591b3b2e9bfdc3c3837445d9298f60b1cef7132684d4a4dca8c7708743c3b4b29e2cc8af1951e0246c9476bf45b5572579aa25ff89dc7650a37678c375546f2086d47853279d51e8b46c6573c616ade1fcae76d451a75b813ad929c12efeb27b8c4d611f38e8da2c8d990edc83edc37b1c3daa560b78e7b57)
(br 161
(pk 8 24 0x4eb39c4b3e4c4a795559cfc93849afc66b06e725c8c89fa6136794b3ea770f2258231d3cc7e70b1a42d3c4afaaabc475f8366babe9b88e95599adc62b7391847fd68b5666971b3ee735ccc1702aa98e257709e2a5ba89e75a72e4d30793dce07d3ae4d6e3379d71c664ab71c85d76ec6afeb5348e4eeacd9f739d4e7afa18254eda8cd7623df5698e3b3a90c72b90bb7d74af0778e93a9d5a241c3049e1e412a824a5e3b9ae94ce30a326f1344cf015731cc77caf40b5789eba6f47128070b2c532a8aa9ee512dd76c65599bcbd2bc5f048953e2ca7df17a4735dce4627)
(br 95
(br 133
(pk 7 25 0x658ec29f2521b7d770ec1caf61c5b52d6788f1828ef349c025f99f72ef392d9f89e5a8799a7959ec2530fc64aefe2d4c39dbb22d88f53988ae8ea6a4e11a9805ce1f83df227896a58b6ec9f9008c8b84d7426a6a4ed596974c95e0b87974a60b4727556a9a938cb34af0fe5c4fe70ed743f5357e7929bf89)
(br 98
(pk 8 23 0x13acf76b57d5a2bb4d8227797081df09d3f3b6fe4af6931fad376c9f9fdf45adb8ae944b8be5ab98ae09dcd0c572d496173b0b53b190b90f080674f2671eabb220460d1ea6911e472be4fac2ec276a614cd77d09da8f1911ec279125dc2640b106295f429d6ed8deddbdabb2766b25aec94e8f13433efc99c229dddb1fa4bb7c8dd921df0e62205841c553c94c79bb5f82f869cf719110f0c7a44ff73092d4d30d1e103d93ddacf751f8e11f6ca3caf2f744bb557eb9896c2612d444f7bb34977977d3b653489347bddb8fa4bbb823dda73b845854c5ec23dabb6e907ae89c53a703)
(pk 9 27 0x434735c51b9d4d573fb4c2e08ae95eb97fab90c2e08e6aec6662e72312c2fab8a33a90dce57ae5db61c4d531f2e6945fa561ddb2bc1ebb9acc76a659fda6175503daa640790d2d386befa5d757e1294d2f9a9d6d339a4e1707b0ea73829e2405b96afc546591021664b05f99c839a269cd5c3e581765db190709f2e23764532783d870edc1765aabadf535fea735dce94a6db895bebbbdddb63ca2e4d91232d5569ace60f2d4041f224654de4b7005d952d961737b382ed96a1f2bccd0f35a4fca66b9888d64b11ed3a3c332e45bfb89354884f9a1126826be47caf3589eb70f19e32dce923638e5ee4f96ef27e5871ee23cd2ddcc4789954ca5c0c22c714c5aa5310b64b32204fc9e5d975cf90bb890bfbb7c66751c89b4c275b9d8447c111d8cd74df7d2589bdc0e23c0c576b1f99fe1)))
(br 89
(pk 9 33 0x398d90b2acb2137d788963793c375bb2fbb299ca64abf6f7cae454693888280d4d05a960138161cde0a4a1e2bed4d37999e00de42b15d59a3a5c022bdb94b0f49e67acf475e0703fc4550a27a5f703c5ea1dc1ede1a5bde293ba82a2c7cb0e0116d5cfe25b3e7e2b8bd61dbc2f871cc730e14737e497072502c1ec75702f6c0bba1594deee047a14d6cb52f47257b9cf23e75cfc82e1ff00fcc220a03e9ffe0f5d3827f5739b6a6b9bd4ddf12e7e5cc0f393cb0e39fb89496011518070dceade2b30e15f44b91eee138e5ce0fcac95161bbe49733537877004a6f90ace47dba0aae3995c1e223925051f2fbc661fc40316a1f678795705251180708064a3ff2efb11c097703fdd8eb70dd3c409eea6ba11dff14592e165701f3f36bbe3f5aab713f4b296f2e315c07343e47c94dca7d3103efaba2cfc85d8e0b6f334d912c0ec3a5c0c27b795c02e612d2cae6d5cc2b089)
(br 175
(pk 4 7 0x2613827a73da3e7346c153f)
(br 83
(pk 9 30 0x16e6f1bdcc166df8e6122011bc8c2ccac23f108101a2d4e73126165b354b23a2c02ae18b7bff43f5d0f8de0e0118f881e127bf890f0e7b84b3bbc53e092b8ad72470f97af22d45b3c87ffc430091ce6b95d788acde5edb927ed8be02ddbb613f12961e535c873a58913e5e85b2c12ba023c44d9a020729a6e2587e26829bcfa446f11c2e1ec82e80f8878c416c70a120511cee6f0fb875fa981f0f3dc0c6f97275f3f137933b82bc5f93a53e7b89bc47d26e1003eec3862f33af2f5d73e4720b6f8de4b279d5844de2afa7e4ffbd83e050f1f70803b5b4b82dcf9dc57fe15a7ef72393cf2167b424799e5787b9c79624cf31df27ebd81e5eb8df41262f13797a53617c8de0fbf334177209058b57133cc55c0f9727e565376c3ef123ab02866c45ab642460e3cbb7d5f79829be01f7135bbae15d3827b21e08dbe3acf71cabf370ad75d72cf0ab75390215bf22796af27982c5b5794f7e0fb1c9a0087c2180b7b776afd4dcf225828182789be95eee10f7e90f27ca15f88c79892651e66a704cdd84535789a25f8816e53f55)
(pk 6 14 0x31c3e74f18ac8ffea743b9bde40271829bcbd27bcc4f081e71b79c614477627a9fc4532ed341429855d0787ce74b12096f6d387caed7)))))))
(br 92
(br 125
(pk 8 27 0xc23b8a29abfdab9018ae86171984e27eae03522f4c84d2611b26a5b6eda8ec0453e336a5389cf6236ae26a5a2d87db5018fd2b15e2c570f3dade13f7bc54b80596fe3f4c46693b8c277bbdada90cb3c51f24b1dbd4fa938f6315138fd04e031d98a1c8da2ff81f3f2b1c94cf709d48560b2bca65745e10ff43dee014b948b856a810bb780675cc66a53fedc162f5bca6cb291ec538e669d14cb8040f2bba1022aa965345934ae613223b98273d85c4aa595d484a31264d15abc269f4de066111804e91)
(br 161
(pk 8 20 0x1ca07d391624224fbf03d04aa1f41e9ef6904bc0f5f86c2facc7c89e24ed720bd15fc7f221dfd092715f642f15a2b3e1bd343feaae4768b4f89ec2dfba64a51437669ce16112b5d0bbf58473eb7579744f437656782916454d0585c8a41297671c22af121785f679542224239f0de9eff3f0ac4f99c86e771be87ae4c262b37c889f8ebab921b8d76a7072dc4f179139568022788d3a67098537bf59494caf6772b89fb99c68610d055c9edaaa9be762316e67d824c4a9e5dad059743c8bdf1227)
(br 95
(pk 7 23 0x9a7993c4a990dce5e82d8e260176c646f65357add52303bfd2e05df83ad4d76c02da93d8411e6ba6e8a6062700c65fc3e81f1813df33e23b2a62316ddb2e56051d6790090cfe575d730058628463b23953b900b1d15e2c33f14d2d1489606ba57989052e44f10f)
(br 89
(pk 8 25 0x7915f552e25b0bc40f3c8c8961f1129ae80584fd254ff51a85fd0c47224c473329847748ba6817da377b139abee71be916e607ae8884e9ba7e7d7d094ce6f6a3b8437f444fd3dc46fdce453994c735ebc879f10789f0ab971b8a85e5c2f754d90394c445e99bd55a7d037ee2389d7ee73c9ee1e059757ff87fff07889cc9416720512829fa8a11878a6f207fb814442ef17182dbefa3c896ae05396200c269f87028477d5ca595c8102cb8fe1e59f840273121ccfd0e6461e0ac2c38f5e97b27bab8966e398c82bdcf70f0f95bc7aa7b89b8df40339bc81584e4bc1fa4b870adccae205d979b7c4b6f)
(pk 9 28 0x12fe84f9a0f23a9a433c804a4321380c2e1433531fc2589db93c8feec26f1f2c2032509c4b0b9bd740bfe5619bdc270093f4e749f237eff89be4f7b402471bdcc79133f3fd74260b7f4d72e5e4df76058afeeb95db6c5e7f537298f33f798f78a576fbcd5039a3f42406971fc56de0b76ca5cc57c2f11c9be6129bbe563ea9a5cab14dbd819488a567a9fdce557998a784a9a535c997ee8e62709e128ce0639302298a657d910e0795d87dcfacb1fc494d7453b9b6c2795a9caa52c2ff212a69fca6b99f8f707ae9750eb9629fb7850de137dc5e9fabe97798fdb6c72ff0ac2d4ce12f13cb345f18e036f8576c2e4580d4cb74b9992e46c2054bdd3092c02450f3be570a25b0a5c062315cd66f6a58bc5b398be5300bb61714ee9592f5f03fc4973937a18e609d9e296b0be015fa367cbfc9503e2ae316f02dcae84616293915d7708af61158fd67709aaae54b29be9141)))))
(br 97
(br 125
(pk 8 22 0x2b229346cadfea1a3c2bda95eb9072a1e30185dbaa453baf7d13f6150b6b3722c571d604ee68a54600ca7d5155f46fe35d50b6bd23790239755d257abe2f315d538662735d56977bb7d284b1b34aea8f7194debc40b8aa2c270086c1dcfdb57b8363eb784e5ca500aea2c5f6e081d52c89a939056e2f539ab3f45a5d377b954dea4110d804e92eba1e4ba7e316f00b9c8b52399d74aec3b7d2a9abc61ddb87714063edd2289fc9d55d75d9bcc4984d6fabc9fa5c94de3a8b0f23)
(br 89
(pk 9 23 0x2f414c8c58a8f0b2da6c38c2cb4a74077d047094c489576291b6fcb41e17236577316e57038bec384673aa59a68e098b612f40705f617047447b54234a442f7312a3621eec9c33cb2e888b8943c8d88d849dd27038ea2e2853d379cd13e231bf9adaa2c663a2f61d29755ca6079118b2d16eba4e532bc572f3eb0e2b9d702390722bc8d7c66a9f40dfc7317aae034bccf28f736111e22073c8bd53c77182fefb2d271f4073fbdc47b604f22f8a6733f52e2984fc623ea83c07220be5307a515d87258e624ea2c5d784e572504fbec44730e7477b3c8494c139a8bd309639905e62da361b83d33b1c96ad5576e0d80c25cb889889aab78bdc73f2c2a588e5e23ff90bc8f04e7a12eb3439476249cbd8d85ee69fe47bf8067ff51f47f574baa911ff4cf9658aa7e45dd708d6b33c5b11e70494559f85f07988894c7e90516938c65d96df6f14c9762d375d16ff6fbc87ce3b7d2e3988c97da627fddc11e3b4c52b)
(pk 9 23 0x17aec0104a3a984ba3c4cfeba292b04b5c2ba594b5d878fe848506f09f1dfd298e53f23b8ac4b31d1d966bbdde67b52ab93f00dfc8e23e11592ff984de2bbe5be0be25e45f3f2226b018ad3756b1c03624fc3c5e26ee67211d7cdf4fdf5747327efcabe8b4527e2f95eba167be122f2609c13e775d4505f2589f9801a7fb6c2a71f76044cbf5e40e0ff70acbb83b6054e0a0f57c1b3ccb85d539d7889c55871026b4594cac46c27908cfc5fb6e59f3b8f24bab16e25862a111959d6d4e797301edf12cac371301dd2d79808dec79f84db90064d5314d5e3c95e142b12cd1cb84e57abef3ba16049e1554130e61cfe7349c82704aa8a176f0b56f3f9bd8df3f20a4ea595e8a0fc711e5dae4d3cee0f454a09c732d44670385dff3435b2c46a5cb4dd78bcd22db34af0384db905a2ab88a6b73790b5b70799aae023f96a070949dee2bc4e9f82c03846914934b9014b86e5ccfc57c5638cc96ab8e96bbdc40a5d7e416395c376f15dfc6f5cbc8078437eae9a98661184b03071beae7dd500dbd3f078177263b35ac89d)))
(br 87
(br 125
(pk 8 27 0xb6f7d5fff6ea7f75dc515eb48aa7704c472f33da7ba189b6a6c98a5057efce3349c266a95d84acc472f373bdd48bb9389989115fc6739ec61ba5e18ab1cac947693aed9a1e451c15399cb8d1c511532e40bcd6598ce562263a900b8d84a62707b2f7342d71dd72b5d876e0816aa9ff96c25702dfc8814b5165349d7222522f9f87f93317b8076ebb255383e2a5c666a83da3764a62f299f8972c274b47fb949dc6224d1fc27f5423f68fd4a268f7cd0113f4e742f5547d1d89a25b54b25d2aa5d6a17209d16dd925a7196aab1b45860cb9286edf624fdaaba0f0b8b68b23b7cacbb270aaba9f4507d398f847b6f)
(br 95
(pk 9 29 0x1257ae93d763b1f90a06eaec0773152bca61769c508d4864278c8af2223544e1dcb02e30cf456fafc40a9675b2773044b208b6ae7fd34ec0e9769bdc2722bad8963329877be4503b889fc4f1266b1502c9f2d2c0876cd452d55c3159688a9149f2ec8477d5e29b91c1277204c3972a44db552d149a94cd17e47455d0bdbbb665c658108d499ae0915e52e12220605ce5cb3fa6e475c80dd9c385e8813b2c086ea7cd05d3f27e38461705ba64e71f5c173b6e37bbb3962da9997141f58246aa2291a087625898b57b81d655c9f9054eff2c723a2b7c0620f65aaf271827c39aaaea71188e7cbf89a3fdc9ef7e09d354fe65395c9609c8e8aeba9d7e4119b4d72d512de412c4d0beedbfcbd482ebbb22cea9d9c3be48e2d8c9ea16a73362cfc37b76f1fc4b0c7b72cef74bb7930b88b9cf2012ec5296b)
(br 83
(pk 8 35 0x923e7ed19ac4d6ecbe57b8d2ef37bb34bd75d2d2389609df1479ec5cc40a0e35934120b7235e5bb60bae5d75391d8ecb6f236ae4fc4dc607218277c725779a5cd6f75c95e621d9ac4cf562decb049bc88127b2f2e4de6b5d95e4d18876256a31edbe49fa2c449f9ed480f3d82fb782b2c4781735d71bd7a1602498275e86e6949dbc140cdf1e5fc05c79f814e47f70417ca6def314d3f0b47b017e7e012bd4c48fec4bb4fc17ce130086e25adc7b438a68d8e3d8bee80f5788f3f3fdfd35b1cde9b93f7ac0fbf09838af0315f5ae700d88aa9bbfcae4b275eba8b4e45378fd3f262c395c6277ee37d884ec731e7ef24512c14165222231fc4e6b2b85a0788a9c2e7227f4e7b148e416ba532f2b)
(br 89
(pk 9 25 0x1fe49bdc0790faa1ed2bb65e8c826fead4eb0be2f4377aab5772b8a7b853a93793e39767079de62f58f2e2a8ac9496267c509ddb3d4161394da6eddb82b19d2d0be9389391e452e57275999f815ee939ff44b5d0710fbe4eb250c8bd8b8ec7b721aedfe559a2dc094c7ed1e51fc65b9290261c1c07a5971c80ed55dc72063f22b5bb8ab2c2771bddce140b2b80c4a1e8a1babcf76b0febafe94c642e79dfff02f8274ff552e795caf4370393ac99e975ab0e4c5eb826a851107a2c2ede13c066637a5798973b827df15fdc3fa283dcee38dbc8047ca292aee565dce42b1bb122cad6a8b717d0eee098e16df3d98eb527ed90dc9fd58814b997dbdee11e14481643b8885d1614cd5734ccae8a585123f8c1a3c9f5dcaa3921b8a8f420b566e30dc0ead3d812fec711eebae5270dd2ecb2f4a60b66be4f68bd3e47f124d74fbbe0502effb813b74be680446ba12220f0334c440b0f2b2f)
(pk 7 24 0x16e273f803fe75c9829eb149794b3faee38ba4df413b1f4cff3fb3f0295815848ef249dbc4375cd23fd34ffa538e00892dd1cd37945261345ef987e722d87ad15e132722df9148b1b06f8e4ae730f163e5fceb3f04d8f874dd7e8a397bda4ead298382775c13eab0ebb4531efc0f7d0394aed39be47136f05f5b6bb6b659ec5784f98de0a522b52cafee9731)))))
(pk 7 25 0x143fe3bc38b68b2d5db6d45a809e4a44fc502a294ab8ae4d2ef645703e8f3e7c4011dea915542baabb6416f83cf602d8e53fe8a55154f6edaf48a4b18715fba2c5b12ca44d1ee9cede98020a5729223f9d))))))
(br 183
(br 153
(br 125
(pk 9 28 0xdf59e7555b553f3e4d5b75f83619ebb1464f833a4e4f6a9d6fde29be66267f91267d18745c3ae745059922b28aa5bbab7d8c2aaee50bfedceadf6232edcb732435d6398b9cea33117493f4e36a649fc65b621c76620ce0b9aadd56c72bc062c863860667dc233f2184ebe6fea9be634a6a95fa4637514c86335dcb29c62c63b05362a173a3b65638c9293f1fc5c26f8cdeab73569d7727a67313dd658e75719ac866561889bec6e739e4e27716c76433a888ccd6c3472b154d68a69134fd5f972db194a6ab977ddea4f218cce93e4fdd43a4fd976a37d88be7bb8dd749d47bd65372c3ad57318bf9184ca74efbf30cc527d185a9d63063ee74064f4cf49dbed99d5d2b227cef1d876aef55c98d1c2b1334cb806df5cd587457472a9deb97bd1b16d67e39ee3f6f)
(pk 8 24 0xcb25a721a5d3f154ef27cd6ca5b81691dac94ab9709df25cec32cbb10f6e44d8c3c92a9f7deebf37d894fc6010cd0c1bb7da6173d30e62ab1eb6b2b0f5a6539115818aa4cbbb7c66ab5f94f3e6f096cc3f1467353b1c66509de6b457f8ad0edcf7455d5595d84560f74fd4ef19aedfe732dc5686198f52857be9fe5ea862ca15fb74386799f72cfcd949c71a1ccc566215c3635018eceff7d57f9eed62beac4e6e0193e1d692babe9f9cc03a7112aa5c9fd20afb5b9c25734e4be9a7e4a263b637537c027561d2ee359156b7131dbdf7c26c4b79fba55f6589f973de6e5741))
(br 162
(pk 9 30 0x2b1783efb9cd93049e0f81e9c6a469b86fafbc5370f0eeacdff53bdfe614bebf08d7e39b718ee472b7c8caa01c8c9e11ef8f9825abc56e9b930ef1c9bf48b2a76593eda94c4477dc31d38ed2876143b3aadb63889541e5b6265e073daca793d84cb76fb2c59833b782c56509d5eaab1671c60919bf4e3fd7cf75b6f6a6c9e0b63a36e965a98ab6fb90eaad28bc7f2d4c2a664453a1e11abf2e196be0bb5cf777fa970792ff9fe7befaed5f1958c5e1d5730cc896e488944cf7cf0aad91bf66a7058c86e7cbae3369928e572e929ca313edb26dfe231ed4ecee332dcb4ddcf1c8a301dd9f131986e6507b08cf32d42e502d7c5bcd83ffe5b8d5fe74d9fb83eef5584fb6f3e1b8fff69981be90cdfea711bdfca1bc2d842a1c6382dca234dc1b7b86e33749d223db4ecfa6e7ff48c08cc4fb6c0b0d9f2bb86eb757dee5e06cff39a786e4a39728984adb2855f32c509eef5b63555b944f3367dd2bb13dfd5)
(br 165
(pk 8 26 0xac9f634506335223307f22873b056fe06ff452367cd26b0ab2b19a1d5f019942b6b3482c0e0f27caf3a81c7c061221cedb3348bbbf91329379f0adac8c23d3be10ee362a7219a4d6ffe70cc569e2ad8ae414d2ff110593cbc7f973563e2cc657907d040fec74e67c637db64f9f29b1dba58e57ad0ad5a3a721958dc66b450383393c46bbd307d5694358d4c76f05aad143af59c625ca067cbed19c63f19862dcf9d06728556ff071a5e407d33c77c8c690a60928ff232b57c9822c45e5ddf187c6ff559c78b4aa35f9312b641ab14ceca110109a844aa6137fab6be239fd5aff0782c651486bbce3f8fede65539377c9f7ad965fe59c97c95ceeb9f28acf9d44d7ee3358d69e5dad37ebe5faa64307cbc627257cf)
(br 174
(br 125
(br 126
(pk 7 21 0xfd17913b27a9c0206b756cf87e979b377964af08a7cdf3026a17a9fda6f87985be5923b7b0d7a437efab857efc51a45eda98d375d73a9dfebf27a1aec52193b833b2f9d51bdded1d7aa05a31df7ea75b87d862f35936df96267ac9172c2e4121c31736f1bc883cc64cf22abc9e0ce63df0c6d6cb7fb9cc69cff07c9c22ba5f7e857e595c5e6311d5)
(br 98
(pk 7 17 0x74dd219b322bb7aadb75c2d70daa1f4dae41e74a71d0d6dc154daaf7c6aa7adc1556aad73963b453b46c43ef91b0318c515eac0ddd806df9681fff25183f6f8e98ecf187761fa79878e0ee6eb5fc306e8ed72034526e3636d4c7f39987742e326a9b68d94d96599386ae367c655619475688a4ed527aec98eb8c5853e66ab90d14eacf2983a449eec837d277a361d5965)
(pk 9 21 0x2e004cdd450f9771c0165186655c1351c65dddb98bfcbab25baef38c095777349ce31a3a1882cb34b5476fc9efe134e78b273345d577f3ad8044dc098e1f9d6c75a332c549e9a3173bfdb3cd067253e6ddaa45a714619e4f09bd2938bd4c4a19165f235cd74b2c9fc60bc9a44e537d8d56572f54d3f8c87572943ae53990455867b7031f271b1ab4fe03196fccf1ae9c4fcb06b55539a54d002d6b5b74cf0986700ea05271d2bc76e98b360bb348d965bdb541a993a6f80eedd23b63a9a5d8a1d318c91c76a616ad5135d76c0bfcffa9b23b1a9a3b2f076649eba4b963463f9de5650bc4dec8c6cb6f8b6c361d376a8bd2732c5dcc0fccb7c4f9d569ad4d3f8ab33362be29caca730ef1d5c530eee8f806eca6daa3a6c0c6d67a4ec7394aed601dd9fc03532e87cec6be90b806df1daac3f66dd9319930db023b5d74b7d948e1)))
(br 83
(pk 6 15 0x7936584bcab17d393cab9b27c3d6b03cb5bb26cd79613ff1658b18fe55adcd65169de622fa71dba76603)
(br 173
(pk 9 28 0x38c0c0303674cdf8cf5c659c6ad2ff5390c6c9674f1bc8661a794f6e22ffd365940db94877e8e3e930253886bb3d19e0f5c687278ecf59adfe535bb4213f866d9c64c13f0d0e0f318cafd1b653f13a8d8c31daecdec4f657a9d6c4d3c94ce89e109b93dd26ca1cb3adcd6749b9af94af67dfeab7bcf5ab87f749d1d98d4eff55b13bc30d3c4f9bb3e7fa0dbc479695b89e5b6861faecf5d221abcd62675544f1a51b6193c76f5310b9e8579d1d9ad728d8ccd8ac4ce374818632b910baad1b3f9ad6ed189e13bc04c310cf4f2ceef109fe3b3310364ca6ff5b9aca307e6b8a1ead90d89b430fae886de57e506f3d3643617298c9d2cf7fa4d81b28cff5eb1455e9036af83ac2ecd68c3f05af51a8a39b80d9e8861f8679fe9672995ed9db66ca38bd53e124e6cdfd15a317ee1b78ded6358b8d2563f805863585e5a1699ae32ce4773c9b2d081b1b28e6f68def1f8566ccd2574dc875db8cd0bfb46baf5a78c353addc68fff96019fc7ac3671fb4c43d4fba4b6da40de5b3e61d981f8673cd5957a64dcaba31e5fe87a33c2aa1d384cf2573a12ced3181348c79dc154fea01ff87b5f2f)
(pk 8 27 0x2ec62d432ce21ddb3ef684306d559fbf49fdf2df4cd92ef8dce2acdc1fd0d7ebb22795b59b2bb3cb8f2c6b1af7e37ef3993e5d37e1b8cd915b66d35ba369b9e48710c3c25ceef0ece5a6d3c1f7e5b887bee75f9ad94d99b33657efecfa6ee77ad6887fe6215402c38eb669b7fa197875844fffea532c3d2fb926e5f876f792fb8d7a1266f53b4cf7cdcdf13ad59e968275a6d89aaa0aeea8b443c38c4b54dc364a6fbbc132fb92e4c37f6fbc84c0d8997b19cd96cd8676d772ee0286ff310fab63))))
(pk 9 31 0x5b8c5a4fb3e4775bf3c1aadeacc10ce08cd8678bdeb1cf1793e0b2cef10dc9f376d8d2234d2db791d6be50ef9575a39e5f743b372ee38482191ebe123361ba9ecafe9956179ed287b39154d376558e56ebb342593a92b7c1cec928ccf273ce7fc453d6ba6f69b71905a4e7519b3ead0ff6d9784ef9e2b26fa3813da77dff0c5bbf87cd6a17488b8c97c03bc77c696b718d7d473d363b9dfe460f96e7ac59c17b79b1186eab69033a505d1c4a3505437e912adc86e31991ce3114f06c9f2f09e22ab5ddfc33a5e404f4faac19c2bbf365d7a9790dc65606c5e34d59293dca1b87d421a5fc37116f891a56e4fc70453d772193e477359d23f729cc3749ce93ac34be1118f8eeb738dfcb74aba71fa9d2f266e18ccb74f0dd17fc4f8350a8e5376384fa9bcaa32847b3d4bc678661b8bc227181a2ff8606eadb5dc864fb4267c6a17dddc64ae50dd1527342bbd311417fdbf5fd51cf39d1ffcb27511b1)))))
(br 165
(br 125
(pk 7 17 0x37fd79ebccc1ea7e55dabe6fdd10f7eff218667a466d486a719affdd5a5c85ce19187b8abd789cdf3db874fc66f757d8b57e4c4fdfebfa7227b9f676b913d16e97fd27fcfc2730e56312192c19dd2612c7fd230dbf7911cdfe3b7bc4b74c6cf7e2d17246ab7f94db526a7c17c430f5f898881feeaf933ff84f1d6bbde4b3da4d57)
(pk 9 25 0x2ac13df6d42682bf25d3dbbed71eae4f92e54e1cab5d1f8e2ae67e5338e87f1d68a55d39ca1ff636c3e39430273ff39d0ceaf6a7d7627c989e5e7b4f4217376f6ab5c675c3ed4c3aeae4b50f97421c5ae5b3c3fb46db8a8fd53d59eef5eff20417de22f4d9ff5960a30df973298e8acece527bfcffe2aad130f630f74fdf91c833a9ca6223bd97b715ab0fdf95c3c56a7097d89ec657813a7dd37f3ed31fc97cc5a0e6609da110e4f6c86ca78d5598f689d0e508cefc2215ef94609c2d2ef9c2fd3f0dce125094a294cb3bbb596076fcfc73dd95d679d424de52fd6cd054270b98cbb0bb9394d9a7b3b95e335cf18bc0670b82d1f82fb3677456f8cd884574116be1bda4c312eef981452ba7eeed2989acb53bc487fe4627ce739eecc45eb913f4c6626df1a8fdb3f3db8b4f16f8399dc3f19b7cba4d3f5c9756ac5a6048cf73db769cf5e23ff1ef27edf3b1e97a9b039189f8b39a962a32b89644ff0b1b))
(br 156
(br 172
(pk 7 23 0x27c567af25b3e59c6b9aa18861b4d8d09af86e3b87cc43d119670927cfebcd3f3eb14686ff6d8cb8ee1f3aa7e7d60a22089195a1c2b623539e3b1ed3662d50a7bbccf9de5093e7527bed4e6629a629b438a3798d4facb39afca08ddea71a9af598d773fa4313b566357993c741ca73103fad9748659cfac4456333982930c6eff7)
(pk 9 27 0x3dd5199f6d5bb09946779897e56238cdd4bb6330b424dcc4ba746677a78e9bb133424f03858d7b73cc8c9b9d27a4dc477eb91dadc2ef71c82e5da7e3330c8f94b7bf16f77ec2225afd74bb2fb2772d4af5c8ecf3c35ba96339b9f621b948dcc7f2ef1dc6e567c6a1705988cc339fea9d0f5de0a87097cf55f61284253f1313ca10921ecd72f69ec7c8a75f35c4414735d9e8e4d0ae93deec10874f5685d765dfb8f777db8aec73d61f27cc7553670226f77abd212db23a50d5eaed1de4d10cac0a0e7988ee4239f9c621db8f6731181d764ce91349f29b9c462b4fc9e2607333669f9736eeaa43fa4f2ce1ef2b42af9aa6bdd8cfeadf8ef751d6e4bb071e6eab75d918b775578cc3a3f75d851b5776cef2d48e2de5ac2eb9fccb464b7359f25af927ae43a7f61ba2be9c7ff7534d98b8ac0a8514bdc7051cba2e2b7bd361e85190cf54d57cfda1c3ecac4b53a18a5de5ddfa7daef54d5333de7e5db963cb))
(br 153
(pk 9 24 0x3ec9f7fb0dd7ba9cc3f48db148b365baeb576c29dde2613e87ffbe53161dbf39defb532ee4e715bdc4ee9b2353179b9ddb69bdacb6346c6d96a761d2ee1e6e1f1e67defbfe9c753f46c0e77898edb5731deff5ba995c330865631b959f6cc66ff21bbf7ca477e9987f78e8a47f43c269b6446c59bb3c57a430fc556d9998b4eab862569f10c40aecd91ab4cf593c3ef692fb8c6bdb6623ac7263f89e9f3bc3f1357ca6573f95367faa399f925a399b66227cef54757e1d575c81caf0f636e9220affc4c769bae474af46cae79b9ba8475d326f456385c57cb298e93f135d523ddce3abf6b8ffdf0ce5b0a6e9fdf68a5337a19f6342a597370303aaf6adbdf30dba7e6a9e8ef4ffd5ce260f58bfe6e11f33fdbfee6f9bffe4379a679ce2b7fa7e8760b9829dd5a9cc9dcbb1b37cb616cdf9606d749e1f93e779bc4ef7e7619172ebdc9ae431bf2b89abc3deef48b63b09a75effbc3098ac3b9fba873f725f2e96defea9ee74bb26c2bf5c9d4a6c7cf)
(br 162
(br 114
(pk 7 20 0x37d7aa5931d9169e121f1d613e4ffc74773dd227bd5bee788d4e6c0c6c3023bff5c9d232747336137ad7c2ba794dd2c2afbf94e3b46d3774b9fee2b8630a3914736dabcc464eec28d8ec7b02ebefe4b91d1dba79c1ec988d849f67cf553f29cbaaff74b9e73bf910efe9a75f7b978b91d83d85b53b7e07)
(pk 9 35 0x3d476cb17954647762d7493ee792f833a6e1efc42376c7be518146deb6e791dd8b78abeca11c92fa6ef105fb50f36a8e4f98772c22e45f3f91caea5a36c24f450f8ee5816a4bf7544f6af4b9805dcb54f3e90907a2b9dfabe72ae4ef63ba5374cf7981ddb0677dfb824072f260e83cc6e97303f9e26b53569c76f1684f91a28c91d964bef5b3abdc4ced8587748473713fcf08d8ce7bbc09319dedf73cec23475358ea1087235c86731c8efb73cac26fb04cbdea1deceb2c8e4611bbc27cf5cb0bf9ca26cb739d4e5d9afd57d727b1cc27be1e1d5cb08f639a7e9c07397d457cbdea07058edcba54c392ac4f7f4526612c2233d6f5b5cb950e1cbf92de9a53748fe93d50874fbec651608d3d6ee6728673a70a6ef32981d5677a2dffb5fe22ffd72520f57c8b0c0d9eb6c715337da6e12d9b2c57d2f687fa43cda9a0d9eb2db474f8bf54fb4dfd4fbda80b7bcbcdaba9beef659483fb92e6be05fbf161b0bcea4f933d8fb3b5341ecf89bcc5eb773b094ba7dc27fb4ea2967b7bbfc3e1f4e748385))
(br 174
(pk 9 24 0x98ef27c4ef82d2dee57e5ce59362f76627e9cff46dcce29ddedacdc73a7ce8fe36a436f8ed33d0e9fbb37ce71b29f0984eff308eef13e4f6bb2cd91d614dd7ee7ff2ed86b4e53da4353dbbfc4d84bd8c0ee9077b5079ebcf49e268a147bec5aa70a3ff5f9960c09defaeccee35039798f727ac3d4384c87d217ac09d26b8bdfedf03a677151d8eb62d5fafd3b71b7b54e9f13edaab768ef68abf66e37b9bb944c646f7bef31be547b02172edceea6c25145befc6c6f65e74df98c7bd0ee546763987ef7b1d36a431bf9d0ec3f57e1fb2b9746b96ebb35c9a9c5ba92dcbdb3b92ebbfda3fa9c4dcb1ff6fca715c9a4fbde77f482ed73836ffbfe5d3f4765d1798653bbd8e6f4315fdaad3b27321b6a1fe91d0f228ed86b907a361ff0c9f13dbee6a731ce98d1b79aed16e8bae61fbde9b5213773ba5ff7cf)
(pk 9 31 0x923b1dcf7b414865d797aa6ab43bcfd2cd27add87158fce9d18ec53f64563119f67b39dfda61edd40e07f7486355aee767c0e3a0fc6b85ba5cf741fbedd2ebb1d37842256e85cf3183f39d6e0aa691ce663bb9f74c6875e9b59e23fe094f68c616bbf937a621be40a5595dd244567d8387b158463afe6327fdab7185ae2b30f3a9a53743d8171f94857877db5cb39d40ee7a6cc7a369f1dcba15cf6edbc476456e5a9cd8b4c6112331dc60414b3845d20d81c47ea0ff8ab4c56f5978e93a4f61c30afd274e106cc17282cc62349d33dc549f3fabf03989d4cc12178488e367308ff82f8df3c8ea68737f534de12c3844ecf929b745c0be2e747f117f8e9fe12471dcd4d8f83e1d8f64429d2b6d16e04bd67c14519aff65662f4f961291d22b6cc3851fc7c7fd182e8de68ffa2fba5b6accd7476302efe4f110729a07118edf63a1f8589f61df4228c6ba78ccff7f4ef3d661f9e753947c28c1c460fcf66f3fc3ec617be56d95828c2359a78367d613ed73988c860b9f33e66e53a82e6bb947b3a9aadb13fda08127ffa85a307b6b9d446570be1667e9a5d2ebc1f0cba59c9f0505d0ce67c8ffbac33e4e67fe2a9bb7df)))))))))
(br 111
(br 171
(br 105
(br 161
(pk 8 32 0x2d43cde52f52a9d482a5b7c2514524dbd457695bee2c582c5e0f267a84e268a03a961ba53bd6cca69b8d4fa077ab7cea3d72b0bec1b3f93b90cc78aa59742c66d60782c4cec334fcd2a5889af2cc31bd16b5a2f5058a4e5960da787fc365dc8eb931d948e4dec79213f470f0561e5e52d503dd24c6ae10bc3c1b30f4b37c937c64de7f1c81d24ed9614dbdc826a5ac7e5bab3f31de3b614dcf5c7086d22679b209ea8e63d34e599f7e9c58715e6b105483d6a639d9ea0d9ea8eabd53952d2f261ae282c76d17afd867d5e4cd62f055aa2afab35a207223edce6ca4fa8d376e525547bd476a6957aa924c1b91082d6323b35745cafb459b24979c896d667028ee74f3f98c3aa246812ea1acb17a4ab363)
(br 179
(pk 8 30 0xf11d822968ecde823f9791c319ead04fea29d441f31ca54c54e2509bc2af98e7810ef1c68781f1b0343c8e8a62ac382ee882f18b1911ee44b4bcc77f4abaa5cbd79d25c1ee71ca76968d91d15ac18b169640e7141191af745a1dc9dc7548341a82b9138e47616890d5a0d8a7cd745993cfa5bea88161d16cd354c973e28d8af15ae464fe47377b7bdbf5878a456f161d88c21e32761dc3b84c74d663be291d81d1b970af62b14528ade3f02cf7a23eaae4b2973a581559422b7881cc47cf12e4eab317a2cbd83fbe0bfc7444712315c27b8d09c5099595af5e1ac2d63b63)
(br 173
(pk 9 23 0x99ada41f9f8fe4cc4f17cdd567d74869563d2c90c76b9190d226211471a9b23a2a5a1aab548a57b2b5bc534d6a3068bdcdf282ed594f1ca6af16ccfac4636e2c9efb89b26632f66b458ccd0ba4c4fa47178dc294f2384e33508bd8abd24f569bbdbe84273706beaedb35b8f4c7d4c5aab2843f075b082d14d2fb568ef2c749eaf7311a7fa4f0926b945285e2b72dd0c4f4707cf4f7cb0d859fa43bf7238665e555bb1c9e61cad9dc1a1b2ad87f109eb2b917b18b27acbd1019d67060567d533d372843d07e89f75643389a3760f858744549ee9ef12ec86d155db86ad1036b266915686afebc55e45124dca54b097dc5f98bba79a2135d95489ab3e7f4fc1ad088e2714ea3568f559cad45472b088498c768a7f2bb4b21222341bd24de3876567fd04bf96908e346a8b3887ec30dc26b24f2f0bc348bfbf10164c3767ca613a7ead1c7cdfd06a5e1ac4f5cb39)
(pk 8 23 0x7bdc9043f97f8ab33df162607f7244d2129b0d099fe29d72b5da08d19f34eb1e80f222bc20fe3607acfc38e849873099ba15e82ba950fd171426fd2342c267f4a82e6cf7cb0ff1456acd8ce907ec39968259095d1d52fdc5e7bcc82ee40fc7fb1158499c40ef55b9284d8c8ebf322f7dd7659de4be7998c24aa4becb75eeb1c3ea103c945bb4b53e896d9ec2635ca1dc0f61d162dda5ad59f66e596f8342cfb9718d7a7de5a6d478e9d80fd1b56f305b2c7a071cb7c7455ef5e63d6fcb915ef9b06cb7ecc63b0fb592eba5361cd2f7b661a9b6f29))))
(br 160
(br 161
(pk 7 22 0x52412b8a0b618ab95239c482af25f5830fc69e93598cca34fd88ce12fdcac51c65a12342ab1c6ae4761f84a980a95c58644f472929ae4560b138fe1a5e358529e077ac5911fc472c4f4b487728b549432457691d8e23f3836342739cea7f238ed9656715f30e2691a1ffa8278b251a4bd73d7)
(pk 9 31 0x6a85f3765bd4358ae3b1349d5e6ad3eaed9f27a0c22272c0a7e45536592ac7311a12f5f103f3c628498356b38c64ba4b1c93ab141ecb61c227611fb7a959e27e83f2d0c869fb8a3b0f839aa12608c192c38ed36957a87eb1df6551da6d76756cda5ffa394c3a244fb24ccf79b9cc68b6cc1a5e97535a4f1af8c98f722189ab116aca15cbc43e0e0cea956c63b533c43e1a332d7f228c552d8b51e434db0955c4ab14d3f27ddd8e96b0eb6c5ec301fe2c72211fb09d963d6298bec44ac8ae255cb86402973b3042a2ac3e4738b2c35ef35889583d85486595a75bf5b466de2474b4e2c3a6e929721ae52a3fd61c1f3b0fc657333cc120956c67881656533a82bd573b813a86e5359d725e63838767ef5c6913734a2e1354bc64c6e73f86ae4d4c139649cb2d3a7d823fd8acc67d9ba361f4da7e1af3225095f71749481e265e5d8e9c40e50ba497cfacfffe96a11533ec339f715eaeba5))
(br 165
(br 95
(pk 8 28 0xc896ec5e75799921fd904b27d7af2964b51e192308f942308eeefb2685aa5956f93c22b91e858473605aecc57e6b329670d27b784e281ea57bef47e847727daa96a9547584a4cb9bb6b816deafe8f37a9bbad9a8fe1bf95ce2f316f93d37350fdbf4eb252bd5a4dd7dee5aa964f8f914fb2ec5de8d63e551894c9955abf08ee45efd783937256084560b7bd7896a5b4573242597b2084e6cb23d3583e97d4b32a9)
(pk 9 31 0xfb2c343f7886f9b0d694aae4026b2390ce52ebec352a7e136f0906becded255b062b1c2f219f4ec72fd8380c8ccfbd79b2356a6ed9bdc232f7d9e86d5fb8053f13fb2382a258fd4b4f90fcab0b2a96a7898c8c24a6608f4de0f291da081f6310e29580f2b1784107f5cc7c43e4b4ecc7259bc2649e24a3b4a904f74ff66622ea5fb092290ca4270708cf48af12907becc4ae2c1a1f1eae40e2b0cb7b1c41534a8c63f2390cd6652bca41f87110d43e25321e89f7e9b9ac97dbeaf9aed12bc258e2f1313ce7279814a8a1a46229e994027c86a55771a4ee0c0137b045ec649459848390419568389c9037b3b46c88466dbd459951506c38f9584611ba925dab2bcd64bedea392446861110d043e1e45097eeabe1134c6d2486f76320d5e0f45b1c0265f1128f577b901c5662f63f8af4448e3222b1c0e461233ebdee6ba547bd0eace52fc9e45e25fc54a2f41e23725ca283cf499d764b5040e6b4508dd6c7607d598ee894963c5be447abb81d5acb3fe994d626754d87e832f44b312bfb7f))
(br 170
(br 100
(pk 8 25 0x30bc52a7504aa9bc7a08b41adea541b558f43e6fa3d164a9b80bb5659736c22af4dfaba7121a969ba2ca49b4cf0927b4537b7154f754ba63926886708d123b7279d5ce098f9ae496f4d3defcb74335575c432c12fc1c259eab49438ba99a355a4abac6741341691ad50593c4085f2ce5bbfb9ca6715d1ea54557c886baa4ca0f0904c59ec2a8ab5ebdd0d7469e9038d06ac9aac21f9ad7e3541e5974ea2c691e92c434a7fd0352b88967ff62afc40e6f1e92b1)
(pk 9 25 0x129b1e993a60def61147b18ed874dd272c928265ba4f609b90def2c5933f609008797749623483f52d327caf43df0278838966f17b85ce3887906431262347107f2c25281b81b6f496ebfdcf7534fca3e546f9681c7c1f5b97b1368b88a77e4ae71aaf920d854d255a3e41c3f7d46f5aa552d12c94687e1ee3e4f2bdf21a0dcd253040e924425f6097aa9b9829b13093ab9cb54b506357dce2de5fa5b6e6122071c529aa29b5d484c461a7556bd4b222079264b71a8de715b854a49ea3d4d73b5cd24773e5ea4f51ea688dce60a98648ab52a5f9d4f40e4ae5329ad0c0fc373211e19829525039eff619b72784634596365a49aee87a0f5c44e5784608d7b1fb71c6fc6a89d0c3d0fcaf22267af633247134ba8761daf61199608bd8384528442773b10eccd12e5417c8865d6c460d9f211de9afec2ccfadc3d0b3e5ebcfb4a6b2dc7cb7f72ddeebbaa6682e540b5b92a91294838c4e5a3e4dc9d))
(br 175
(pk 9 28 0x106ea0f623f55fae8f456f70a87e6f37cf7bbb326d7f96135b6e9e52960d1f878343dcd88d5e2547a7bc712a7b6584c833dba87e6e11815ba71523edef6e24e7620be0dab55f5fae4eacb08ceac60d6ec5eba93dbe135c9797577eb61141f28225e754aae57ec72339cc717ec23111f3947d6356bbddce22cb748465ef5b25f22ee4a69b4308d6a21aea90bb7388b5cc6cfae44f2f65fd96a9b0ebf6bd92f94a3b829de87c8f1696ebb1a123259f4e996750d09184def141eb90a92aaf26de23b430d0919d66e5b78e2cfd235d8b4bd77d706a7e1f653bac619e5213ef560aadcf95da6e4f378ad56950d471307bdce041a11cc6ea7b118f5c5eee50ffec3e3c60f2d723e596760f84cc9d2ac7b2efa47ab911dd3c4641e8da96231d8763e63222f4fb71c713c711388a7ef7455cae89046ad89ce5698fdc446a713a84d3c4f5681d5f315b90e544319113d2e9888a986687dd131d98ca6224fe52dcc66b9d47c2675729d2f2b3396dc5e779bd96bb278463e193a530c9ec264d09b89764b0ea8eebe82326ffd2846cfd4f699c3ebb06703f885e225db70fa96ebaec35ee4f0fdf7f)
(br 114
(pk 4 12 0x375e1f0b6f1bfdd8e1afb6f8bd256795eb9)
(pk 9 25 0xf71bcad751cab1a25906a40d90edcbb8e122931d33b7b378df3602d99e8f26e549b99e1a66e7598e556b0fc63a1a54fe557c906245250b89ea16a7caaafc9e236938a7586c7c96abac735b46953287ea58062cf607f693e5ee12ded1b9b156e835768f459c4d1b7956baaed66a2e54df2b4dd8c2cb1b44c775b619e12e93a94b118a857aeb44ea7c8f15ba0b1507b7b4eb7bc6804695d8b20c8ce5d7fd03662bbe2f69a7baebf8237bd0d6046fdd259c7ec523d4c55e5ece2ba08b533de26b458e22505aa1f04b1c90c98c695dc9e9b613112c6ea85a8d0b30dd33ec61f977472ee7132df3518edb0ca1848bc7b99279fc7725f60d8a07dee6aa45232f9c4d42d8ee717896b6d5f21a498df6cd955c9752a5aaecb4bb47826a99592bf37a52462ecdc2a389fa2919668b30eb5346fc31bdfcd502cdf7468e29b0d411bc7aeebe865725a9487cbc058cd1a4f6911ad45e12bf2edc949ff94de9777d09dd49223292582735c7dba2597b3aef819bac25e756ffd8c265145509d49877223ae7ed7e34ba914969963046d706d7ef71f3ecc6723df1c6be239a3ee3e62a54950b11deb035f213bdd2a7d23948963e2380be5a3ee4692197c95edb9d)))))))
(br 179
(br 125
(br 124
(pk 8 19 0xf34fd293f3fa8fb730c287e9713b75684e9f90e38a7f16356df7a63b04e7acc4a0febebfe3014e73ffe71a5c325fdbb461ff99cf3f6396e72aa51e7cb7a051f9ccf6cb867cd5a4a1d005bd0516e968b4cefe0fde67f57fb8110a743f63029fdbdf709c7257a987e0f25cc8045b2968cf92ef8e8399e2522ee93f1f9ec322583112198cb7bb9bd199708b8e54f7cd089c8f60f569784a4427c6f712bf8cb1)
(br 109
(pk 7 28 0x1d720adc9f25838a7f90239a7720f463acbe3371b09bd5a320de760cd5cb05138644e9645f715ec775d4b0f1781ec4c7953548906ad2d4af11298c85f7bdd18e01d5419978574e395154f641a09843cde3f10775e63952d2e57bddc69f8882904c4566f8b)
(br 106
(pk 8 22 0xa941325ff9aef6adc8326e712d28965ce906aa3ff0805148e8b5dab3fd42719d836d5e834583c83bbd7954a112c75d5ea58962338942b7078edeb85171cd120f0afe67883b7d18a125aaa7b7fe13df34259d3ddfc9674190ef54fcfe009168c1360c83c761805c082cb402e11da0c5b00d589650ccf31cf63157384483f5e17caf6d4a196a5c7b12e2d147e7ba6788168caa0f3f97a8ed1b2de0dbc45910fca67187fee508d1fbbccea5309d7e4af56f1da2b123646c3b6e4beee3418dede8ee13deb3074debfb78b1ed8c9730b1d06011d3196746c99ef6e8b128784d4275c4673f8ccfa250a50bd517749f9d8f6712eb152f)
(pk 8 31 0x33506c72bffc7e9720c2d2ecaaee63cce279799afe39a365abe43dc4a8e7b65cade6df3f8e47ebb8bd89d4627666f5c8d986266390eadf7473faddbe9fb785616d5e834ab0d77799d5d73f82d4ce5a8becf27e553490c9e7163ffbd48eaf85f1ec47731fcabd8ce7cb540d90fdcffdf15e7256419f36e0790d282b73559f263ccf2feee63a78e6b38e6fe0a5ffb8730f41db89623a5266f15ab6cac2bf76fb101e9d6e6260b4a6d1afdaa233acf568b6013fca96e532f4f97b9d1fc99c829dee95a29d9e750bed18a6fe6f313e56db1c516d9bc666c8fcd226831bd8a8defac6ed20eeee7534ea7f05a99c1f97797622fe311))))
(br 95
(br 175
(br 158
(pk 7 23 0x977f93f74cdc140e437b4b6cebdcfb973e20d836f6db6f91dcf75e516b83bbbb52e5aaddd2c283458951f4589f26b7a47297b9ee654d2789efe03ad6debcbda55722cce0912db689cfb40b4310fc445ef429325de25c933b7c1459b083adc33ce4c23b5b25dfc43f509ff93c46e85986da0c867305292bd75728b1664770714a77c5a1ae7b53da2b73a7fc990f547fad)
(br 248
(pk 8 19 0x1fd2e661125a9e3ebb73db5f2ddd44f0708adf5187d72ed464f3aaddaa165b6baf33e7225fc4658472fe3c53c460b67f7c9a7bfd8e57aeb95d2acde643b3e0b1981d5a86397d613b7618b796dd279fc0b4302f2c528e0ac26f8987e63ea911d433b73241b1d6e7acff72668c89138e9cfafd6ef531455c8e4facd0a6e6aaffcdfea61d5ef7b5116f45ee2da23f38b4b6db55babeffd305a24b0b32f632110b5b98cec2783b5c1f6f7a42cd6a5cf89e21421fa59f5faff119fd35c9fd501f8b1d8b69e835b9066424cfdca283f4a85859f8939f99dcfe68e7d2ed1f6836e31ae1471644129e23a1916146bdd265da3c8b5de50b33da7f268290d8b6e44f45b7a1f62d30e7598d5be216606c4e5ffc136e585e2ad19bf03e2f89a476696aad21ae82b08c9cdbd3bf7)
(pk 8 21 0x22059fca6f77f846e4147e14b0c5fba2e8ffc421fb8d77992edcb73b098865efff7c12db25bbd61de3a2c14b578cfc11ff4fca67f5d0f9eb6d4d774afd5af6ea9fe9f9fc3e3b833fcba27e8ffe657ea3d4d30fc4ffd971ed6a893b26727752cbd7b98c967199ac71c93d9dffc8906ff356ec51cc2c22cb0be258c0afcc6234b8ed15063e1373b1de84c0e390895f26f1451cb3ebf56cbb7d6e434fdeed5418d2fdff7bdef506b92f6d512c463b3aadb6d4862effb2d06b95fb9414865ee5c62d5f12eb944c0a16dabaecfbdc1c9bfb49e6607ec57e1d8fbae7bafcc8b7f68290c76336fa7ecf93c3e220b2631b92f65d8314cfecd1d97ac2bf2dd3f19b7c45726c94cf5997287c9ec7059bb433aa27)))
(br 160
(pk 8 19 0x1b025ddef544f86f2ae2e24c518f20febc791cedd82360516e6addaeb616d33b48f28216f7a16c9a41865cda3c6669cc51a55a2fe0b61f07224590eedea968b731d8537a4727a0c6466b99ab6e6b37af2626089a16d158107a1830d07d3d17e25c907fe433171835e25aa28490d724c8b226b334ec26b95f96aff35db8f126ff71a9abf0f88a293f5f88b15d51fe51b8cd2bf0be8316d14c4b26081dccb7f32e5960fc889f940926bf3cbfc2745059ac762384266f54b13428147d844f139143709cfedca6c1916b90708e45ac102fccba9)
(br 165
(pk 9 32 0x14793ef7b35c7c4c022cc4b457af11e0c5b6f4aa306c1d5f5680f3ac4cf9ade90e0d90d7716c8e6b57877a235b18de64324ce0f75fe01b6fdeab5fe2da0ae51606daf63e8347588883278f8546774792b720fa3973a237c5906025a89fde9725b334c8de83c65cd2ce3115d1adbd4851e794fd19d9a5ed4b1f952df40b8ebc5a8f9bd071f96f61dc7e548ec287fee8b2d15acfe95186d68e323dbca0706cd716d2aad6f49e3e379ad3e1ff967e131f98e7fb91ee1adeb945ba1307c6aea7e710bcdb208b68b833dc9fbfa752798ff82d9ea8c6a7eff348a69f3dc48aa14c546d96a418b7743f2e62e9613117874cff73dee8483f3f296c4e968ff92c2604f9514f422be6e6f27d5af97f9467830f9a592ca5a788a9f35def65518963272af6838bf5e09346e87cd1cb451adbc29fb915973f5d5ec81f104def60985ff74ff94d27103f88ec73349c4447341e30ecaaf693f03afd3cfdbca7138dccf3a5ed4694dc9fe58d2f27bdba84e5d413c5d0ab5156701fd78f2f12584b0b13725a29045efdec1b1bfc46fd17af7b65412d9f8d24fbfcabee29f99ef97ca093fa784b477f14a9c445ebc79f2aece211f7e3398f1dea2dbc6f3212dbd0b254ecb3bf)
(br 170
(br 221
(pk 8 28 0x9e10cf12c7c28cde12f45370cf6f9914c2c968503ae29cc6b9bd4876c109636dc86717b9673982acf63384aeb3444f7b9098ed7243389cca41f13ae828584ee3ede5c94b5c85b0417c53259bc7660b7afe5c815bce6c62bcd6bb168f02fea8967300815d2a2d145acdde99a826d4a7daf222936694c45eeba7f1dd340a02abf8d7213b106fd13dabf79417e29057709bfd06c9f6e6c888a7d21371e122dd38df8f73da4dc6bfa33816be34a3b8af2d9ed27faf6a802f5e2da186dbdf9cd55ccffc428dbe4fad)
(br 248
(pk 8 25 0x3cafd7237bc4a6a59b2742716b30febcb77316ca64e8cedaf8a7ee928f6f4a8296a7b45f2c9ed731e52a537b96ac30d16c2fa0ae8502a3c89c65fa4de20d075cb1104bf6f09b1711e46f3cef575479889cc2f1389e22d83bda59f5e598f1f6afd4fc45d20a78bf25b93427219663af0af729661a45ff13f234499bebe07c5b27060bf9a399928fc5a8b08d8b0ae92c5b8f97e2f98784f7622d80726bad119259eec107f8c6f05a6e9f8366c90cc1e51b7685fcd795699b720a764fc732d5747639bc8545344167597e934aa3025e70987714a96febcf6b8efc06ed797c45bbc92c47541f359bd06ad1938c8bdcc4c5a9b83a9)
(br 156
(pk 6 17 0x1c425ccf208981c99f5aafbcae9a37206d88cfbd99f79279ef77e4ee2dae4e85ebc16c36bb94790a71898f97e621f05b979c37ea8ec2533ae49dd4b319c7ca732dc96de85f35e8f)
(br 239
(pk 9 24 0x96823d538bc9d462df7bf5681c78fb9b2d61b33f951caf2bf358cbf92d1d930c9e50ee2db993f52475bc49621b8cd2754a82c7326537256dd13fbf225f97fe2792fc8aee015fa43354579b73f0edd55a070ec966aafd4b16cef65fa7399cc7ef60eefc952982c79418d5697eaf7c84ce2f18eb09dc8e6714ab09bc14a6fe25b8a84f8c4526d65f915d38fa5fd37a6109f8a282ce3aa2d8966a96ade9663fdc876442d7546b96d2c1f522f6258b6e663a3c1a6095e417894aeae43f12d8b9a0d775d5682cfeb7cc4f687f94373a88ca44b07c16ba7f5f8bf83f11e22235eb19089409aa3bb938fdc8ee5dc16c4bfcf931143fee12c1c373aa98d6bba794798b3ea6bc4eef63df6a8639bdc76c6712c3fa3e0b456f295c947915d568cb49aa69052195e8320a54e2f23dedc3b1f27bc46fbf0960f3f15b85ee13535ee388f5fb7c4f29f966379d8de0e732928f2584b6a80e599877a77b2b41b99cc7ef7467)
(pk 7 16 0xe321d7260ae99b752a1a8a732926258fea6245d5f82b6ae92f624d666dc9a41c9e130b1e434af451ef64cc94916e873f7b7297a691d9bafb915faa6bf7106599cd84d705f5ec4b6a98e7e3789e0eba526b5c828e5626b5ca7efe96767d4d6a91)))))
(br 176
(pk 6 18 0x1cbfe476f0fa96afb786ee711b1f08bc3d67cf1bc79473791ee1549742c98bbcae31106ce2951182c37bf3c467723a11397629fd1c4deeadf)
(br 180
(br 162
(pk 8 20 0x1b378c10b30ee506322da287c67dee4f06cea1db042a39167cb345b41a2ca8e2d71bf0896bf3b3b7335c6d9ca2fa75e6189ca4c31db7a54b25c9464cf0d9163b0a1b64f1465985ed3e0675909dc4df3888c1b167fe0e4502d1e526b9cd6a378de968f9fdfe0fca8711f522cb7ae61d5c78ee519d06728bfc546f2fd36c96b394634b5050fd4d23b094a2cfe2f19b6c4717b795f82a286890c947859a2f2de8b60d96ac20a7672b3ebf19b440b7e9a6e439e8b94b26b99f691cefc7fb9f71cc1dbccb506b91e795f6dc6937ae516832e5c5140ad16f585146dafcd264324bf1)
(br 173
(pk 8 25 0x13e57c3ede51e0d02b7bc889ae4ad378d067b91ee46b994502c1f913789a835235c8e35a92bd75146709849b9b64b9537a0d848ec32c0bfc3f1fdba1272c501be5b91922faf09e3e8a0b2811ce9a1cce3ffa7baf2a8d85caf213eb93bdacf7b8c90d49bd14a7868a49ef2df13fcb2d254de520b27cb217b0af243776afd2fd3cb5ca317b3eb454d3c8bb5f719ae320dca04a33992c6bb34f24706bd6c6726fbd5c864167f5dda6b93eff4d26f4493f3f6e1e77a62a35c7c024745a28de7fba95185bfa4ba00bf95e36e0c715d35ccf88a4decd1d9f251e3e7909115c88ecd9538cf21d62937b959f0a2307e1627)
(pk 9 27 0x691f359c4694a2bfc24f1de9cc5b2d4821bdf259cf420a7d0fa9ac68af128a527a85e2d3d4f53d0e5f0f2519fa7169ccc8d62f8648102c15851464a6e9478347da2c316cf26361053b3446476cfa38cdbb160391c47378f8c91096d1ede32126ebc1445679e4162738dce8a6b5cae9ca0f8b6f15e88ce321228cb55c9e376dc37caaeae559ace2ef8f161134ff8f7b5eae96a239f39c5a8df74e279b767d3adcb2d3a4957ab3e223723a5aff5c8debae506d7ebdb6e32c1254519c967e6dd1626a91e3bd2393b9e2b54a8966087c5bcd1fe25a9b6e161905b9c8e61f5e52412c85af8e5b71a36ede258e3c77e37a5abf5d2ce415c83f4783fca3d6336a35f93f9ce35203b583628399bd1e8cec11069a1da5a62adf1ccc9ad4d45290d15476def2718d260b7b35ce4b0de0e8a7929738be6115fca4eb6f07d7f1603bca2ae5ae09197af3151cd1c4b1345b37c7e578bd1f6107cf2de15f479e468774d0a36b1bd8547dd04b33146f0fd4db803b8a32bd7a45ba4316c258df74c96a688503eff7216c811bcfe2f8b0def591c9f7df1f7)))
(pk 5 19 0x27faad6d11ade5ebd84a4d20b4a8bc3f7f8488984de13167bdd2ef39744e3b)))))))
(br 107
(br 158
(pk 7 22 0x78cb917ca4a394fc260da2608041f79389cdfc39b9218123db1b008fe5c46cf1fcb3d1c3e140522111f07f2c41124fde4e69e3f84c9f4a6279df0e567868f67305de9c6f7389cc861f5dc21c8727bbfd9f4fc35749ae42706d53df7cc47fe74a3d90cc54c92e7f5dad)
(pk 9 26 0xf135428e72d098ad741f8fcb9e22f8e6647f3921814f74fa50c87cfe7602c51337be21f61c723b19bb896b4322719b1495d51d47b08edbd05f7941942259cc863230c882a501f4a0a3205c2ff74973c6eddc2b07c289c22139c84b18761f17f07c2e5864b77f25c963aeba5defc47f39b58fe3e10c4b4fcc0a58aad228ac648a4b7187c94761996babf27b83f6141959ee4464434aad33e721589c2be362a0563e4d84d568a2a52184f254715fb9ac1594e2c192d320113ce413a3b85b8cd3f30296fc5aaac2f91c8768b7a15c6c95ee25bae31c8895614437b44625b462c393273970ac838ac2456b1cbc85a159e41f451107cec26eb1b0ecc88fe208efe3e756d5a2346ff144a6446708cfe31625ffeb41a05afe8b7589a20fca8a68e6087e99dca7cab50605baf3b9116147946d2e263d87b324a0afe0091004696a05788cef47f73354b73f9bc159f1b2ea43738f716298759a5598044c539556acf8a46d1708ab79250c9c9d816e9ee4bc5dc89))
(br 89
(br 160
(pk 8 25 0x1a03f0987a3c284e052b0f9fde6059f9fe4147b4b9f21782e1dc71b907cdb3049fe898e0b5cc180b339903de5bd25c1505cc73051239c58b603e7c8e15dafc3e9bb453ace6fd61299c9f45bae2b3f83671dba7e287fc9864261e6859dd0c1912274a10e1e0f95ab43f66bfca60fc1f1acd0b00b2c0f225e84e0fe2c6471078cbf8bbaf07b1cdb3f81664b64ce247cb7a47039ad160a820acc4a6164709c243f3fa7e32f32d)
(pk 8 28 0x2f8372e69f29d69516c9e412388e25c2fccef34eb3e4a6fe3e250f02fc58592a4bb1689b65d0347d338343c4a2f0b971fe94fe645b79f5c7f0f8a6ba5e9cd06471930c683c2f950bf3444debfa2d28feb90d1b64716f8cb38e4b43eaa155fdfe2f1341617c5db80b03c7c5e5dc997acb12d9a2299c99dfce32e7345958f632c7dbc638412e3bbb5b57990cfc88106c3cf3f7219d49f2f40e137da13a7ed54a2070a67388324de7be17b1d9a7e4e23bdcb967aee1fb0eeba789d699c3c0f5ab605ebc2fe57993cffa593830ee6ac589ede63b810b04eac1b72a2dc65a93e99d1b37b584a8d0f7316787a67b938c8ecb5d06d5a4f2f4fe535c8e0e693b81f851747850db2671a620f5b8f6c28b378cbc84a71cb92e65fc4b1ecde01398d197b92382b08689))
(br 161
(pk 9 27 0x158d6e64329a679420a073e9d3aab912e5364e42789dd574e94a2225e71994b05413982aea3ad8e17dbe4ad51062d7e05b9112e990e43d33c4882de475e1262045ec2d8bda6ee9713905b393eaeba42d2bfcebf1981e9e1cd6b45beaa0af1fae0520cfc710598d4a8acfe074eb3abae2aa9271474ea8db16d16df7b4377bc3be84950cdf3335c465d05e722c1cb737c9882269e4b7c4266575c4052772069e428ca0d733f0983f0978271c643520db9496a7709c52563fd4f05ae4984fd475c1396e382eee4f6587e6389c2624718b17e3794730fdea7d5f913935734120e2a9cc26285ec4eea17b1127bead15ebb81d061312138b3aafd733f01ebf73b7d5a333e9424f4fc65549689457f1ea4dc6070cfb432faaf8e5430fd2a2b304873ebd5ed0dc0eaf9fe93ce57572ad2f31c65f3fd0ad1b0c642703ae9d4028eb5fb087e8b41936f04e178514e284415fc669667)
(br 209
(pk 1 0 0xf3)
(br 83
(br 160
(pk 8 20 0x7887e11a2858bfd7e221f814342dd707ef23fa0d8e016f4345b1263dc94673ae011fbe44b4251e2c07ef90f7fa2c795c89058be7a9a425fe7cb1d5b140d07854dc5b1c71d6aa38f020fdf20ffae17c0b728b520b61fa5444377fab47e42a2e3b596e8a2b1549d78e6b0a0ad0c15820be4f9e57e0e03c5b981efe5ea4f2298b75d159f01c2c9ab422535dc4e26783df80f06f303ee42ff109db80ac7975bbd44486ad6134906272b22c8b795c93b88f865bd2d84347fb3e143cfff13c55499e0dbc60d7e30c295cfc8a13ff6bab)
(br 165
(pk 9 20 0x3d7afd0397b0d1f9ac8b74e6e314674f8514a28d2f6314b506050b0f01d77e5ec44141cff05cd2cc5d0799c2291e8ce65f0db0f2f6155f2cc4d1d414026279689f24712cd1c5f166e38cd1a2c7c7947c92cff7317cbf01e7e42b16f0345f39a0ca44809221be256dd0972a5d8a30c4b79cc457e429fead2b0f3eb69689622ff16dca302c5fc0f05f07f882c560a525e33453160d06e39fce0b2f87e8a1e07bc8503f0d050f75dbc8aadba0bd821602d7b27c1c03ef6fccd16cb52963c19ee7bffb58c30f09ddcd6ff3fc1e3f2290e0c0f45ad3354ccd22bf2bab31c63d9e3e47edebae1ecb0903ee81e0a167984baede63975e2af098a07ec70a12f12ae2ff82bcb6cd3cab7c6fc1a37b0c0bca1e472bf56ba8afe3d7abc2bc3f639becf46c1fbe597c0265f12a59bd1a0deb87f1986792588db2fbaeff72b352a57afdc61e3042dcc2b095d558b6c7399f26f8355)
(pk 9 34 0x78b354b2a8373f31cc72b11f75d3d6e722879453fa26896011fa5444e245619f9154aeb8d72450b619e3cffe13f7e7fc59afdcef583378e3f71a57948815d613cfba36bf7187e969677aa5445e2b905a0c7b91ff3dd7ef19f9c51d60d38b79f2aa4c1a8b17cf722b34e243b8d7ead75c8aba1e0b7fc13ff9f967dc972ea6f09e3bf878fbb8c8b52579c6340e7d2ac362790e2756ae4285f3ab131caa6693e35853e51d6cfa2edc6f73380f1ade45bf2459c4f9f1312af8ebe1371ac33ca362db1c98894d75720f4185f2e5fc481f845893d6e0db3cde1e531f216790b6a5d70998c53c6ee7339d0c37b0f17c53163e60c2d87e03f0c3499491614a673125b84dd2ed68159ad1bae17d165e8b6cb5d419482ee4d6788c41cb3826dcde2add75ce77fe61c5fe9ffbe20f3f9ef7708dc84e6e7ba1ab55f2f)))
(pk 8 19 0x25572ff0f7f99a2574a1749f596332bc7f2f0bdeb3dd0c354d37cb97f4cf2782c320b22d2b75fd22cac71bca559acbeb3c9f32fd1ea68d116a52af16189068db3cb7931baf63b0d5a43b3e534fc560b138509824533f0a2f7a4d90084d6187d1c0a33c64ce79364d2bb84d328b3893dfc0f8ca9615c0ab5371359a344303d8e25284fc475d8e4727c4afe167c675cdb0f89a3fc59378804a65e0584f1d67a7e579fd5a4f4a84e014595a1e5652f2ce4792ec194c4b7b9bce60552568df3))))))))
(br 107
(br 133
(pk 9 27 0x17b7cff12ffeb73a9de5b9fce22262bbdf79b5cdf7fd58feab2f13eff451f0bd151b7df287f973ecedfc58348e62fb179185e37dbce9be6413ef4b57987c2f095337df4566f51b1a1786fbc46d1cf9798ac372d17546a979d5ee4ff2cd5df297ef4b851bc0ceb7a3c4d86233b7c4f5dfb8a0461feffc9365ded1c64233d084b943335b12fef15fc971a6f44389dee09c4f7c6ce5869d0de8ed50a6f5bee516635e6e4d8f92c1f45adba45ae899f2df094561b0e136ab8d7e6496b9917e6de9ec4fc775514e438afc7caf4fb730d76fe527faa953a77bfc3f15b8126c13c0b2ded345a7cb7d165e9cdfc976abfd56f3178e47c73ff896df09cb386b7ac3134add03eb6b8bdfdc446f69bdbd39c6cb51fc3e9f9f225b0c2625dd1584fd707ccb46c727311aaffd7435bf160c32f782f3b0622f31c8f92de0c444bcb1a2150ead34472e575b9)
(br 124
(pk 7 23 0x354e8edef51e0a7fa955d0cf39936532f476ebaec182f831f2543f0f9102d049f64197ea32f46ba2eba392ef7a8f0f85e8f3ac05f51e0a9fd172b04e5139cf1798bcc275b9e87671c187def68c7a1a8e4bd5d669112f2c5365a0d9f5bbe47bd478f51c4b799e664b3fae23be4721f0edb9fe87ba372a1c3dad14d2ab775)
(br 106
(pk 9 29 0x8619bbc0d9fb3eeae78884e097aa36e7aedee237f8eae273c8835eb7398932dc27eee775d147ad984cd6c3d7bb9e33c1a3fdbb9e13a1c8a7f3d95f22cf616828cef67c467df68d4444b093ebd4998aece2531996e27df57de61a3d9b2e75682dba11fedcf75c4d7f8277509fb4fa25a28ea5b68f3f9b8138bdf3644b3bcfa39cfc7a73f8a8891b1ae0506c21d1f09869b2331679f2de2b8f54f7459cf4dcc447748b9f93f04eecd87c2f8ec838b1c6cf7f22cf526121a609cc3e3b5d7b936fa28dbd618d8e27b745cf6f5de3d8348b7024426d97aab47f1fd539cf4bc7504678a5d1ee770cf77a7f7bc1af58e23e1d3a8edaa1fc28ddf839932f42645bd299784e9f9c9ef0adba7f2d1b81dee19cc243f238c5bc477bc5f37b368a8ebd4b07a7506ba1684fb06364dbf94b269bd3453e8ae321afd0673cf487f6844e4e782fdd7d39e5d136bb8c964d6dfe435d5f8f47eb7d1b3b2ac4dd5fb8f8cfdd1319bbd2212433ef7cff1f1e86cf9eec4dff7e5f8d2397)
(pk 9 28 0xff0fd46cf6c1bfd74ad17be8fa1169574b7f1bda7e224be1fbfd969b96a3b3e9d1f5be146bafcf42635ca6747677aeef44fc8752defbd17ae9665d335ef279f44da3c3b1f96a534a823ba7a6f236f96f45f3cc9b7f89cb92c8b39e75bab59f5b60af684deb375e5ebaed1b3bb664316eff8def83e66def2d414869526f71a7b8a32993c34e20b74c4537f92cff3eacf21ae8ffed14c961193c17ecffcf8cd26bd3ef4662311b2e1fe5dbe532f5b36f04bff39b7cac7f86ba9be248ee0d2ccfaf75faeb666225bbcfb458d40776fbdca6ba744ffd486e575c43ff4d868ebdd9a46d4c6a7ce5c502a289a7b60c2709bbd46d3f23b896fbc2135d3652a530feff19ef89f9622dbe9e6f851c913db0608ffa98fa26c47c626fc55f89becacde8f506ad11b6af6979750c62349f981d5))))
(br 187
(br 95
(pk 8 28 0x32e0ebe731cdc506baf68f483f35693f4f2308f66184b64ee599cff6531f843f99d69607c4497dfebafb57d5a27f89199b7386389b3e77fbd5c67d0390c4433898fb798594eec7fcfdd7456141a96f50fc0e3d1357c7da1dfead13bbc71e6e2259f466ad131bb40e973eebeeed1a4bae7dc27d2c648e8a99d2ac27532f664bffbc7a45ec4b25fdae745898373613fcd9f418446a7e237eb0cbfb9f88ff9f64b1317aea53776b5cf3621999f10cf41add8589cda888ecf5bcd5f35e7e4fc6a2ea8cfbabfc44a6e9219f44ce40cf8305fe5799fef321c510f963cc33ba988265b230338c9bcd73f4ba9e193faeba597848babcf1aa86f71373c4653b7)
(pk 9 36 0x67e8c2f8ec1f0793e1e9d5cb37bb0593d9f16616c33a6c7e839c2e2c4e4f0ce7e26465dff19f13d1feb13d06b3c49339dfd838933dd0ed7b1675fb08c490cdf35b04c2bd720e29374ce73ff9c9865460bf1b3ffbb65de611a7ef37b8e5e28b96137172dae7d8fe8a6f7982ca6f68b6ba4375dee1f19f8499c1232b91375d8e2b0597a6f75033e7f14727b0875d610793732b71b3e6077b9db34d7378759b8aff3136c0f3ec7619facda6e0721c15eea1f6199c1fcb1ca54e53b55bfbdc239720d2a7e8ea397da0d2f8e12d8848d1f6f79ebcd712ded134bcd9cd1b0fccf4b07b0273da362771fecc34d70937b1de7338b7698bfc65a2823bd039aeff38b0cddfac9de67e2a1ec3dcdd4b7998c5baeeed1c87c59f48ff1ffb31fa8e3b7eb0549bfdae4cbcffb8e44d3f36054b3dc3d8ae2ae57be6737b5f1593c7ecb98ed81ab26ef5917cc65ecd9f3dadc1c7fdb32f5e6f536c8ebaad7b56efb13230e21e391f433add8615a18cd721e996d5d45c9eb9446222d986656ec2cb4398f3c3fd139f4769f93d16e783390ce9cbd5))
(br 91
(br 227
(pk 8 29 0x2f4fc3cbbab4d9f49bf7baa5bd789a43b1dc6834fc72ab3a8ba8e6f0fc74bd52c4556239bf3c9b3b26e1621d75cf1cf2956e79bc76567d9ef741f14126f29bda0b114521a6cf62388efe8b1dbae120b1d37e0d362702f2c2670f729ec69fea43a22dabda7503b8c764b0ab73c9ffba2c7b2f7116b442f393219b7119cf1ed1be3096a435cf6bb7f8b661f3c6ba955b604461e190ccfdd4558b5b67fdf9e3d99119f3be5d3fa56293622f7b093105118e46873ccef9d930e2763e0f84c2f8d87c766f879101e447a35b6c9fa0d4b2c22341f2b1194db50fa450e0594c961184be30d5daaca12bd9dc9f1e90e5305f684487ba6894a184343b666cb95a223310af8c43e93a58f767de59963e27d5)
(pk 8 22 0x354984df9e13d57b4e992effce7850c847abbe7fc51f5fe1a259810bdfe19268a0a62bb6f8cf3fcfa6bba8745fca05e581dbeb8c27d57b80e4cd71f3fc83b859e8f49aa7db566f560d72f5bab42f0f26bb0557de6390e84ead0ea1c3213f4868362ea85fcacb09b0c2c079f6770c37dcfa13ab4308c7f1c8cdc7ea7d6af8f5a2bf487749d3aacb30c2cfa7b096539fa54e69b115d7150d198ac4bd54dc33ce2f316c723d83d480a0f9b8fa1d93fe78f737729d3aa5e0789918e90cf1ed866456e537ba87b79ef9d70bf9ec70979b7c4b3f34b26773e285e8a831c858df96450679d8d02715b2d33a54442774e7cf32e75bcc243516a43ea1))
(br 195
(br 59
(pk 8 28 0xcfbfd72f335e6c56ad3a94ba4d9739bc4466138ea17b7edd767d833ff8cc984794fb07dcf3cbb451f91469f65c81c16778ce6f2ce65bbce2c3241bc4168a8b2df9c8a9dca622f696a1fb5ce7d2ca46d9d016276f8bc3467f7c999644b9e70bc4ca31ffbf6e778eff316e4e28de564625f7a3f4af38a96b911c3c28647f09dd22f05df03cf4197f4385f72a694c0a168a09d48fe6a73cc76f2b02b0cdef35d910a341a2bfc9e2f2ef3bb64e90a3df3426608b5d146ea816af8bce46187b55f45b7be39284b3abee33ab95877adb9c47056f93278bcf7b1af51c55be273302f2c2ddae4dc45ec27c55de3fb95ce2635ca3231c4eafa7b)
(pk 8 26 0x1317337877f799abcf20cb612731fc163214c3b7ae2977b9cf0dfb1ef2714e78db03313b0d9dd14d0b8d6e1a09dfc365245df179c6c736c4fbeb09b0cfe1ae317b67542f7d39ee27417c147af35c9aede6c5acb3646a0ce7f7153ae04fb7109bea5c44fbf7014ffef65b9d62d7bf9c3377dd0370e560d290588ae91c140a3f3996afb09450f08c6fab65d1d7a6b66ff288cea8af5fb156bb1ebaffe16adde6778f6d537a3b61c3f37a6ce70b275d2cdf2d9ceea05950bfc41182fa3fd8780baaa4df8a4c3a10bd6faa4ce4fb30e1476560a70faa6bbc66c5da3d1b6831a94dcaba6ae19fce24f0388fe2e73a6f9d9d2df0f033abef7bab09ba874a6e4ab972dc4daaf34b9189c4d8abe50cef133ebb19931a2d7b938fd9de7329f78b))
(pk 8 29 0x37c9f8724f55be756d48705db81cd5ff19b9dca05d347a713a30c3e5a87e268ece82e5cef05f136e40f883973a46b9295fa7523b81c075ec4d1cb6b371c6d1058ec9ea68f4ea9652143a4fc467f931f738cc0e75b0673566e8773fe3671148be97c393f5baec516e261f364447a43b66ad06dd237f180a4ffce313853e9bb11ea8cdce7b41c3ae2979b2fd7fadca173aece207134973025c9bd1f3b6d4d58ad7019c98e5ef52c2f8bc1f7f09c51d88dce334b81c533707f7b564fc4cd52ff10b3f0cec96f72ebda67d76e6136b9bd3b4d81bab7bc718a23c6c565d8e911572e71390ca28926d2e14df7b487158a10b456d44bd5fb)))))))
(br 85
(pk 0 0 0x0)
(br 107
(br 175
(br 124
(br 145
(pk 8 26 0x1252e3a4bf3a9c4b5dab47af507b2e660bb550e188bcd54de774da86dfb44b498bba05a4d3ce6e79bb2e671218292466ff2182bda71ed924e71b24f3c265eddfee05a71376ce2e791d9f35c76eb54f971bcd264e09346ff223c4d32a4266c89ac36d4ef75c26e2f30999c18336cc4b364c54e0ce1e7eea4e53055e96e41f3aedc60fd0dfe26b0d4e334bbcc4b21e542edb9329b784c7af776459b44e2a75696fe63b0b82b0d7635d8b686a0561b9d364cbd1988f0972e49cd5394fe64b576f37ab544d2e1f9d2edb4896e2fcb3a84b1310d4944ef659c4ea21933c8db41d9d41a4fce134438b82ee60a6f1153cb8353ab68666d626c896e567dc6a62dd0e1393ee27)
(br 125
(pk 8 25 0x1904d639bce3d38aedea3979b3e7bdb8e25d1107fb9885cbc1d22d5079be7592ecd3ddb2b713ee2337d0e7ef242f953dd6ef33eb19b0c4e5dad346ea7c19d7e9d79b03ed1666f64359e5b8552cd8146dce3244333ac5db7704b7711489d763998bd78f61f5dc91835a4c1ccb8e94874c844bcc14aab42708beb5bb94cd1737a1c1fa4bae9567c2707adca487236de26e0d4b1d14cb83c870fcc844be7e053996e65d40b4f7e1a6cea6f3ddc62e924b)
(br 105
(pk 7 18 0x39f0ea597e91fee5ea546f9f9a23a44eb6254891fde732398647c97db55ef13ed555b8a982873693f3dd1e668b32489c871ee1dc335b92a4c874b5ceea09e1ceae730e977389e6b628f7bc4e5c511390f746f3a9e836d1e5149c87477bc7a750fe59a2f787bf451c3e1c91e441328fb9ef22951a91b8770f8b9d41fcd6c7aba5ead)
(pk 9 25 0x27e3465326713ffeda9b7dc7abb3fecf1c8a6565c9713f5c497be7e276e3979c88232e9f8caebdca56ecb4393f36b9d1c8bcf80fc99b4888f1a9c414e4bfc863911cb97aba837af5db35ba7e5e7292e445bb5c0f5a9f47d659ded17ef36a23f68e523bf0cf1db4a9db6f0b966bf44d439ce237657eb0e4844dae243398a61785a1a917b93f23a54cb22e55e9cadd78a652d5eb9479cadc66237f989e9ef47935b26a543322394ff342922f69c5874aaec9ccb3348be4f69b5bc1136d1e2e1beddce2dcc979871714c93e4986643389cd96ff5d88f76c233dd8302a227d25f0bb8c7a4336adb179c46c8cd4e659138fb9ef76624fce4170fd2e6d21a0ce24cc3cad9e9f0524ca36ec321c511711e2dfdf2c9f9c96e11439c4cce77b83def6afad6deb6e5136d09cb96e7a6cc8762273a1c898760c2e3dad0e8271cb6af6db8ccfa1c92bcf2e2590e2f7504e027969d7bab4e77538dc487b749c5bbaafd0ec949cf5a7e950fdf4222f7b2cc73453a31c45c4bf3))))
(br 120
(br 106
(pk 9 28 0x7b6e7a90fdfea3db73ab423949c44f5b8d2eab566bb0cf32c7ae37ae7d5bb32dc536ccf55a26acd2799e15bfaede4849fd6bf1edbbded2eacdcf679c6223497137dab9e49b44d1b4580ceff72fc9fecce27d0cfd4cb1df7613557f679b27bf39371a8739e7520c833dea7d4459f21c1f29dd28bbc1bee5be5899d3633efc5f85b2483288f65c5283389447a4187c67a2d252e22fc8510f5d459d13749f709ce239f5b14a5cb3888193f09c37569c1af71c9976e75e5c97ba07a67924ce768b06dcb7b88ecc0c99f54933f13cd39c26493a3a8a6d0a93f95fdb9f467edc44e73f09ab65ccd43a4e24cdce6ab46cda39cb9c5754e9f899def3f7121311b9ffa967e7c7393c32cffa13d44ee8a3b330a909819b367d3e3d67eea7b8764eb4f5569e8d983f9cea439fd135864fed6cd9b69f4727b93b706a7eb7d52f)
(br 109
(pk 9 29 0x1b40c20e9c34277b818e48aef4b6cf09357b626ecf22d983537ca41b9844a63e15acf8b13e21d9ff61120edce89d7e10695935d0e64fa4e122f2788f67bbdc6bb0eadb5a3bcccba4b0e69ff703c2fbbef0bfd6c83138ea57dc4986776bb6cb8276e2f92568bf54d54972899c92e2f49c875687daa0668cda536ab8c729f869199c59d0613a9b44afecc6625bbdfe4333d38b8d277ad90e23a78273959e2981a5c032f15f831ce8c25ea88baa12c2479f83ebac22b278bc9806ba442efd9379a7eaccda2f1a0afde3d4b9c48727b8c272394e34fbb3cb73a031784916443da104ba700c4a5c1203268efd549cd98da253c8709fa7f730a9c697497032f2dc669753a4bd48727b9ead6abdc77b61134e83441b6b88e524874bb8dee2f1343cfd632fc189265d4a93c5e438e5db6171bddef137ec96a5c4d12cda396a8984e44079325c0d7eb55162f77596717303c5eaf8969212edc34eae30966d6ce0c713920c472e13b542f7bc985f165737)
(br 103
(pk 9 30 0x13f3888c502778f6c28737b76c7617db309452388cecd04f02fe1326b6b7239b45ae17f0e9b60b5d49374e630ceb34720b64e16a2474e6c3aeb670630bf80c8ed984ef78e4da443ab35c44d3992dbbf63b623d1defa30f5b721dfc7b1b174990e3d71848cce79fab4de119a3c39b53c1217cbbd9c6c3690ce68dbf944fba70937fb8249f246d1b593ee765cba3b4553a4b0a556e75459bc974ceb53f2713995877b557f4e477d90ee7629d6a3b6f605ae62216b4e973988c6ddb2362f8c3ef74fb3bc5a9d1ecf76d29cdb0db8d871a77fa0bf74bbef3988cce030b561239b4e68d88d3b552eed8edf673dd3345f106f949dca394fc4daa92566ed1a38127a5c119f349e9701b889e7443b813eb471c5eaf73d2ddb3ad1c42b17dcc7039a3aa596aebb09f4247dd1867e1ad96f2d01b544dcb67bf806238edc423b8bf89a72db615fbccd7311fae36a9e3605f7bf36e8d1f24711f080cf523d97cc3124fe557428c6912f)
(pk 8 27 0xf7bf4bafd99d0b3b9f5b3e6c8adce6cdee7a0efdc07a3394e4d0bcce565cfc538b00e491b12267b9d2360be7ce5a75eba125b7247af7b720d4e56ad0cf7992d51ebb83135860a2044441f29d8ef8dbd6c168ea99eff2c4cf743b11df8dad7970f4976b90e36ade9dcf55bdc0d76acef3424393d9f5b9d4e2220346de66b957cf3dec8c773708f8b00d76494b379c44448fe5a84a2a9cfa2bea70665913782b0e74a58ea74980371459ea7a9eaefd9fb8cefefca118ac9f6e5588ce53d6d0f55a7c93dd1688a3697618e4eafa1593088adef38cfcbc7c8a08bf84828ad167ef780d76ad09c45922b4d937dea9ee6d4fce23e4772ec2732e9d3bc4d25aa4b818d))))
(br 116
(br 145
(pk 7 23 0xbf40bbf99f6d13e5c8b8dc0addb49e976abda3b6f4d911615380be276d30e924b1f1dba12fb7ac26c88a9eea187a2791c306445b42e6cbda36f9b5524924bed827368504f3ad17020be644e0bf9942e3497a88a99a22234d136b7d6e110cf6fa5ca6439f27434ee2219c7fcf52f45)
(br 96
(pk 8 26 0xf10d576b73afeaaddaff178f9d72338fee6f30514eda17cbfbc97e046dad087843eda2f7fecc2054c7f96a48fe4b1fdcd97dbe4ce563ff5c2722fbc8afff1028ffdc8a3536bdea42b03e8beed57290eff1e83f06ceefe2582bcdb21b4ffee74369e6a76aa0d5bef8a343ad575d7e21c7dfe927fcbbdca4a77f90cfa733425dadfc5ebd3e3fa9c7b6afbc4190dea47702ff5a24ffe429981eff907eb4f7e05fe564189ddb7da6c3d17d27147fb8ec27633b7a968f51ca61a3b8630d274d8f9491)
(pk 9 25 0x324b14e7e0a749f84e73232d0d56828a8f1f619f8963a53218968be23e2fb0d7f0cd272967c344781069cb8cf5aa13a673ff7ca27423abf0cadc7d861925877b23d8fe2f6f486ed94c34ef6d1fed512cc8bf33ed09ce6edb0c87d707496ed88a36d98f62f0fc342f0fb68e45c61a7ef7ab49e139d66a38284b3e84b1d6fbd6d376a873ca4d51e6d27e5eff0ea1827204deb9bde66a6cda44df1ff10537f990d053a4336b95860d39c22fccb547f6acfd8625b0fd9d87bdbab49e3d0bbf86dab4dd5a99ce275119de435e840771ad529c5073cd11e22edb7a93b0c35d71fa536a9d9f2e33155382d1fe4885c6d8e4e2c3b7a93baed8131553bb646c2d051f7d94958a4684663a6c93c40cfdd77bc72cd1d5fa25886e7fecf95a34a52f8334bffb7c727fcfca586c296959ff2727eb3914f4acc327a270f516db056271707b33e30767e52ad618adf23fabedf7987a27494b8e4747f9f8bdfef78db1f83)))
(br 114
(br 145
(pk 9 31 0x19a05a5e7e43b6775db4516a7923fc5b086797b54279a7ba0ee6cf9c66bf5478232f30252ee822d0bdb5920f1f1ee3ee09be273549666b689b35d56a7078fcb87e7341e7323a54f90fdfe5361f78971f07cbcfacf7259be273cdb48f3b6296978d9f223c14fc9b47dd91b651e2f9b1751c479d97ea9823c3f0ce609cff266f1eb0c4b36a5d759f1f8d987bfdc103c9bba707df2d1eea709c4b199b47c711f387be7317a9b97297ef38217c6f46136fa5cdf2f09b3c26d56cde613a5c8dbf84d8a9d9a768d2a13bf4de11e07f1b8bb3c0b5c13dc4ee84792cda6d4a59357e4336acf11a2c33c705ce6c132f79b34e082d7c85f845cba2f29e363436876118f9370868762ef7a1dceb6ec9866c1f0a9776ce68b3a07f849b36a9acf4b41fcd6cf3e702d2f3464ca58d3dc479fe4bcec8d68ee9d917520d7fd24d971b9c3a719785ffe45ef8173b9268dc10bdffce68e67093fdc498667a38b9eecbb9b84d289cd2e7fa7d24733a128b24ed47f132f144d78d8d9ff8c08cd7eef3fc5e92436ff3fdc7bc96f82a272fc46515db7fcc13bb6fb699)
(br 90
(br 133
(pk 7 21 0x1784cf787c6d7e924591e11b9fa384e7d1587f547f247146f711e46f343f2711c977cb823d084f8dc952ddb19b35ca4f15a5c19c6fedfe1e61893df3767823c3d1b3b07ce1e893cf5b668774968c5c24a7acf475f8a3728f427c8ee3ac46c9e8ee63ec5e3991c6c76957f90f62323def2f43ea5d1e7bb9d2e9245e194c2e1351c479ccc8476d4917b94aa377687cff25189e13cdc7a1190bdd)
(pk 9 22 0x928b134ce9b2372d7bc7d971fe6977496aea5cfad5f11e534725a8b29a55ef368ac47ba23cbcff27f9a3c2048f3b2e94f7e53945866ed53d920b42574472811ca6b6a816190edf4ab094b4953a6b64b893ddffbe519f09eff639cd0f43d4d6d765a5e02ddf1e98bece099bc09592ba31be5655fb9fe5e19b7d3c8d8f68725a2f7e4f76fe108f10f0e49172a7b8f7c35769a2d23c6c482fcefc76793f17b0a492712137d6734a9778668dc11be4c2d2cffb0be5a7b8989fbe8e3eb23df21e02ddf577b11e6c7ce19360f7f9ba7045da5e8c3bfb6117059f85bda2d9aeda54b50f8ed2d0b9c10f3a0f4de88edc55377af2f5743eda9820fd371ec6c13e75d87d75e6357ab697475461e12ed89a3b3987c2729a88f611e61c5c90bc1e20524e653c24ba4df808b47bb3d4b4dbbc7f86a4c87f726b65e3d236baf299b77c499f84e5e90ec23d12dc0ea99))
(pk 9 27 0x9b9b32cf0d6ba6c6a4fdc246ddf71a7e1e8fcc9f2369f4f93791c1687e3e2ecc89ca627ae8f6fcbbca45aeea9bd1efcdba3b2fc6bcc320772788129e18da6128e19ef752a36be4ff7bc2d1ee8b2ccbc3e1e6a8ede695239f2138b87f89e8a4c5a7e23a1c4787713e3ee53e4c151e5251610d22c3c4389ce4345a743a2f0fdc0b46b3c35d93b78a5cf7baff45d6a99132ecd6dc61f82d0b91c0b574c42e152e87bcc4fa905dea9fbcd0e7fa0b89c345e4f3e65a0b958da3d93e931b1aaa7778d59277a3ac4ce6971e9abbea3d3e3544f7df6731d8bd67a5cac4b9db69fea23d924467c23a14099784b53ef72b548dceb719f213450fbc7cf7d9e0f91e11f366f0fb768f2eb09d3de7209c28a54c0b654d51707c4733447998da8f3bb6ea6c9387d7477b28c5da3cb51c1f787f86739c99a147bc6dbcba6d83ea60fca86d9f45c7d3a5d430bf8d3e6f40b6eb99252f7fcf)))
(br 183
(pk 0 0 0x0)
(br 113
(br 106
(pk 8 32 0xb77b930cf67dce71acdc64fafd5b6437bcdaf70b9782e2721d2e3d6f497b3d4b49c7f9694bcc459d6dfd273684fddef22c4e173a38bda3a8b1eb7ac2f7799ccecf57fa7e723fcea73b456e511ebdd2e3db8b7c418bee6239cdef59e2efe1e17a49dae4d2e46dc48347702391a0d73d876a45addee6125cf5fefc433fcecb77110e2c40b08e94c508b265e5225b9e8a45dfd504cbccd3d2f52d21d84977b84cbdb5335db6d0772e3bdb5c97512dd485faac2743dd184c7f466714bffadb31df05f05f0f171ffcc36bee864fa3aca1e78a44c1ebf4ba0daac24be8c4e56833f7137f09d4be04cd1a27e2dd)
(br 133
(pk 7 24 0xaeaf7b0ce09cd2a9709f17ce907871b67e0d391b5ce47866261e3af7475b8825f8317c833b74833e4777c7b1f2df4fd3696a8f93976fcc3ea9877fb81b3c23cec36a9da38751ebf6aafd41bda3b1363623a5abd36a148d8fdef3dc47aec526d06711afe236df27e28bc8a7b0edcc720b167b8bd1f88f46ce2c3ae8e62edea9627852b)
(pk 9 29 0x12e356167ce374337f20cbcbbbef7b3e2e19e8c6d5d21afdbef7a78ba7317b70e9f39a398fc0fe047641c5930992c2deebf87e3af789a754ac50bc436cdb51d7adc748a9f18d68e42fc33fccc874eb59ef79d79c6682e37ca2fec2c3cd30f2d7b4e0a965d971d9cc9acf0f2912368fee04a44b41dd6a8491e17dd35c974321ded53974eb9e268270a2b7a3b0ef6a21ef78fe9f13e3fb6a6d84871377ce673d4fb82394476fe7327afdc4a54b4eb4b447a28ebdf3f1cf2e3b092eb8c76f725c49cd85ef7f6f9a38b13877b65d45851bd95a83669349d1d68770be9d675b1fe8f27c6db3d86e56abdeeda6dbd52d7e3b2e9d2b628d174cd1e879c1ba6f8922ba8cd1d71661fb21703cecf79b617bdfcdf139760c13f985e721a45a288f4da0c27bec213afc9a17f3d4b76c163627e939f27057e4f4aa5daa52431d8a29ba28fbbb6737bcf794a3b0e7be119a2c2721c5ebd1fcfe93c4cd0a967508cafdd976f8db1b5f92e72f78ec71398d0b3d1b1ac21e4d30c729559e23dbd617bc6f61a2ea5e6bb64cf161d9bd9c5bd6f86a36a5b0ae8fcbd052b)))
(pk 8 25 0x458e4c45ce613ba12fa2def75b51cbda7103dd4f7ecc831cb99ef3a8f9069745d695f2656ea8830b53394ecf8a14d8aeb792e5ec25682fd7eb4beea49d5be7c9747eacdc64c2714e75304b0bdd9739f6a12d7a15f2777dca70789b85b2e65f7bb9974982e717b8be2ecbb12963571b3b92c975309ea9ee1f2f2b092a7744e2be01aea9db8ef68ebcb79511e9b0bb784cf066f7fbdc5ec25623c9a73817c7425fbd2e2f432855a1f538f743de9ff425ed6e82992c4ca131ba6c89c0b93d5134c82b196ac18bdfe7bc3e7e0b8b3e0c2e5632ff39e782fdb)))))))
(br 103
(br 114
(pk 8 24 0x7393ca23d79847caaedfcdf7d988b84933b786574de765c4fcf83eefe5cd1f135c563e58bf84e5ecfad561f706bffaf12ce3fb042b39135aa8b611ec98023223c7f4a7f11dcb85d9f1349795183841ae62fec173a2c987f1d190deee7209d6718a671cb3e9f86edf0be563dc90513d2553c642e269efe215936107b8675fcd99edbe5e1d0bdfdc09c17b8ac7a6f6682e57d56f37d9cb769f847ca856c5fcfb3e82d0baeb7b9a321925b74e83a028db7cbfbcba4b44ea4ba3497047cb89a010e7087a8ecd7f2ce2f7f1d9547adeb090c02bf669acf659e951225afe74c226b7a9500b788ecd09378f79f0f48da7895332f137de1b92a1ebf9a9ef1a67d3f61139ef53a617b608ffa7f24705c4e19af6519e5e9c13a2539e8023a8b4b97b5253ecc5ed77be2303)
(br 96
(pk 8 26 0xc3d7bef8fe5e5dfb96a628be2263a6b9e36d846de25f1380ca7119e87b56532e3f89c58a797320bc765ee4033de5daca72f6da8c836b9036dab7898f6b761f30c51475eed57db2bae37b58bceca93dfc556569ed84696dc907fa77dafc9e5a9bc46dea5a62a9555a2ca65d24acf795b2e2f193348e23993d7d848e856b717ca906d6d182fb78254e067badc745e34178dc23ecf4344ccf4f7b7b2f0bc04de70385ea123afe1785e1b3d88e3fe68c9bd071629e5c4e13d855beef52ddee2413b828b15bb652358bc9e93ca9aa7b33577ca3ddfc991652938691d84d607274c2f1fca7f7cb89e6abb7a866dc2729c0c1766f992e244cc5bef11f)
(br 177
(pk 8 22 0x378d0fcaa953154b46561382951e9d0e53f4730fd706993cc8f3ae9fa92b45e663a89c11eff143def9f6561797e261f37bad7d246d584c111e1c4677f08eb43d689ecdaba944bc5bbd745b5119de5130e3ac91519bd2b370cb87430f8f69c1d7b2868ee2f6fe237a86e5165f0fb0e1d4e326f568926e0dad5223b88d5427c9238f44e5b92745b447a5ea5a0c41caa90ac6986d613fd9066f49cfe309b6344793df6774c9216f269f0e99ca73a23a91eb7c2e0619b9)
(br 195
(pk 9 35 0x5b9d2788f75ca52a1d25f010f7ddbd1dbb63ac58c096ed0984e4c257a65a8577706fbc0dd372b45cebb87e177bc9e5e17ecc2bfb6f86f3a1a751d7eda6bf7bc986f45d3155a6bf2951e3527cc379b692521f85d77158b58af7872cadf7fd0b7d33af11cb349e1fa542e52292b6f89c956185c13fbdc8afb28ab8ad32b6ccd3138cafcad2893dcabf68bdfede27bdcbdf2e1306f9bf85ed5aaf8f5eaeda2c47a2a55d5ee0dbb91c1a725b9325dff4ad57e49a656f79d97f5cb66df6b20c4523e984e8ba7137b85c0c1fc7f3d11b6a974a994bc8e559da0d25bd09efec3f63faed069735db511bed2a47a7d30ac7e5a804f715a4c53ec7a59c4e4b995bcd3378ad495a7f4a8ca3f92ba70ada72e4a9bdfd8fb1cd38088ead033ae642bf51ab9e0456a9f4de66bafcde477d9ef2e4bc516fc0ab3751d29c0c539bd2723bdc97f8113b7cd352b90b89)
(pk 8 27 0x16f0619c27c9c14a88f0f8bdee2f0fe9924e9a69e6bafdb39b85c25a43a8ae73e84e753916a3a8a470b84d1ef781ee9a54ded9b4b9cd75f822d51e47310979f0223b8df87009ee1c8d57c5e37a2931993dbeb50cdf59417fb0ac752d5a5248e699789bedbf161d04cebdd6a0eb4fc955247497037251e8b5c8f5e63ec34fb4dc3ed9e9b4b7cd32f5f91c3962b934c4e45a3c2dfcc345e2617695f93cd3fb3a6d9f6fd22877cdfc4552fb61bb61f8c849fc8e2f7fd7fe8d2262f0d8d31c9ff5c0a287c2e411d8bde29522fd801131a85c76f145869b66425a5ef0275ab0c66e4510d2b3fcb82e99d2a0d3a1f1903)))))
(br 95
(br 154
(pk 9 28 0x6907d72ec9172adda49baeed09b21bb9c6bcb94995f69516f7262f57d94d84a4d6a81baadf36f94e5e333e9e6f56fadc2fe7231ce45a54cad15fb36dc3e22618b9b25ccb94c73dcf2f98b2c466df1399f5b85d2a2f7dba97e3b23a79ce196ef9c51fcf711e6e4f0f9ad5aafbcd480476bf03fe62327cb89f9665911eea7082791a9d4dd45379833536e29adc6623cf8a6ea79cb98750264fb0c8464fd986faa5e08ea83719b9c9e6b5ba98becf16ed6bf7b8bc0771bcdb458ec47b2c867bdde514cd7650f90099584f7dd38bfca9ab62e98e759033fb94d85148e1f4ddb31efe77e7105c8ccb11b9fd4cb4a9fedccbad0272c9161bb6953fb9d5aba8b7badcd08a32e9e7aadccccd627b9c77cbf2c973db09c0276c89c59453750307d756e7d07d3c86e719b7d2e756585)
(br 182
(pk 8 27 0x5d4587ec373b35a12adc80495831904ff6df2ec507f3f17ac232df4d9bc685034e5d2380649ef7f17f154c654f0f9242829940b5c3336750f85cfe29bae5453289651e34d67bdf8cc8f96293ae4587c19c4ebf2387e653889a55860be92557bafdef1db7aa7ba30f245ee4029b6114bdeb932b35875d35b0c028a321fcb08f7c1707c8dbeeda2c3f3e52a12e7137b9bd75fccb0b8d1d596df610d0a0619419fd843e521aa74db2cbc70586c6714b5654cabf1305f19b3cba65135f91d8ceb3fdc0be32af9d4caa5ee191f9683e128af91492b15ac3489c32ea6b569342657c644c02edc95f99575bc3207f0a9a55fc9b3e506268d0985d3)
(pk 9 30 0x4a99fcd62206e44724727ab4fe830914cc8650dbe7508cd632bf223909dee623b4d88f5314ca476ec9c667982129b818a77cbdcfabf3f87f2c4cba3b2fc21489968610345a0cc44d7e3321ae9824b097ee53f6472754ba5a23c5e65cd047b084a2f4c93eead310fdbe29cfc61d360a6c539394898cc52edc974c2ca32e980ee4ab589a7b88d47836751ca5c4d13566033e4466cf78e4fa533b41bb69685f1a0197ecb1f5955aaf8e43560881419ac533632b1c22e38a5def2b7cc4c3e1984e5d8cd5f311314c2713cbe7df7b93df54205fcb99fa286cccfbe997584a7654f5f80652ba471361c5932e10dc22d66853f192ee6b0dc463330e2f725cba8cbbe66c514c9fa66a1ade2ea2c345034e4b54fd98700cff96205162660b4476bafb1ac7677a669662653f980fdc51f25db3e8b37bf3e3b37bf6939d43e49d530d5a265e29fdf2c47237269bb262ba3b7db2f085)))
(br 183
(pk 9 26 0x1c913d57dea269537adc96a36153f569d47c3417c08bf8fcb9be4c0baa19889786b0a5f381ec8171f0deb849977658414edc54931b53846929e1888f1fba752b25c3f8a198ac17d4c3369833c515db619848be4d54b8d2391ed4fe2c388b08c498bd945d911999435d7136b1848ae99029a25eb72ca492f063d3e55a750be6bb930c8d91764021abf4d8acfe494f56b66cb37e9c65d732fb86b11fdd54023fa54ca06fbeed3a6e5681b2789a6e014bed23a8be3593c7b2e55aca489e751ce113f939d46917dee59d9897c65533ddadf23fbdc2fdabd4de5e9d46ccbda41ecb809751c51e97ba6845e393a8467677aff2c6f5faa72229d4c287af72f6cb2fdf7804de26220abfd5036ab25fde0a0161c5eb21d70c91f07c5e010d3fab44975aa5117bb22df54f53ac7b615f8206e9303644721ecb99d3)
(br 191
(br 145
(pk 8 23 0x2681f5fa7910b8277121bb64da9bb63e11cb11eebb4486534185d5b479ef950179bdbb55a5904ea525a3744d911a06b36aa474b82a593a97e9e29710d164d9ad14e8a4e996e52176893328d9ccf7251e408822465566c6678658fa4e10d0f5a7ef1874d49a61b0f4c897eecd35eda269e88d29e1bbd447cee017eb3d4d2177feecca71a35df949684f91eb7edcb7123aa5dbc47953deca62093df6e5b9e8c7677387)
(pk 9 31 0x1ce3e6f090d0a7f17f0d1747c8b0e9b94eca12923f97a7edf3958887f66fb5cb8bbe28e3efc70957163892fa228cc16f440b0e436a9bdbec2ba64a451e45e67afd9894932ad3f4dcc524cb975b64bf38c4ac0d90d47930f92e4b937da909b58ca2192e4dfb8b8a4534f9dd56bd55fcb2ae4e1ec6889aa8699e014eb03e7a272e37ba79b1024babead2beea7bc563e8d947bea8cf786cf7ffebb6d5519e6726c9b4323afc76ed89b54b2a33af61e852e278703eafacc5a49752e24ba55a5f566654928f8b4b8d64d76c243ea412299a44c97d599ace21ba67c5d11d44be6b27d1f8406cc3db88f090d7fe8cda533ce2ad21abe15c968b0978d087c52519d56d2afb44bcab5549090f629bc2b979b859179879bc58efaccbbbd09a3e9d6432dc6f6abef165ffb4e3ab79efbf0dec9e10f65cc916c3a5c86c3f7a6b9))
(br 199
(br 63
(pk 8 22 0x7127f6eaa7311c85de67f29e491dbf6d96a37edb221117f88739646d16a778cb88e14d565b344c3f3785ce20a221a920b40ca704e25961fbec5e2db8b9f88baf7214c25862f11b91d8049732c275c68771446c2b08bcbd1aa5a23a6789593cfbdf11c76059769e59a697526a81fb87b788ab1eda6fce20353a487624c4a7525a8bcbf06c06efacc524bcd8a72cc54dec2d334e2bec03b96b)
(pk 9 34 0x7dea8bc56df3a9accb972be3952779e239650bc73727d824e49bebadc9924eb87e4ff76a82e5e0bba9deba4bbf82e56df566cb52d361a1449c9202a719b9c6a0b414bd618165c627a73cadc96ed54ba4965724105cb0332c32a5569b8061b3fe9d52e925911dbc2f293a9ac9e7b7d8e456950e59df082e987a7b85a9bdaacd87b59a2cffa5932df13e5c3d7e401d6d180516536874edd48a4e4b7b91734ec2016aaad9f279647a756685dd73f86ca975bc4be772f63945a6e69e12b2e80c0316f774d56c2391596b367e573b310cfe7b2e56e26411d9fcde756f868ad59b4d8428340b537cb5b9de26756fae52fe24b8d985f729ce52a524f1e9a15b84dd48d8d3fb7c56c44dc365c933c44e5c61f4d0c134be2b393df2cc265f8be4f125f4ba7ab31ecbcf30a17c86d1b3eafe99eb74436b33e7a5becd776f93c2e3595f9bf729f9c55265aa7e6a809360a3d7e43bda93472a7ba99bde24d8ef524de5959366b3d98a2e28c4c3cb8e444863f81abe3db29e27b8d2b6d3f8a395e8ac3d9112a451d843b173587bb9117557297208ec4788847c5a54a115851a548471ac3a7f7ef))
(pk 8 24 0x13e2383297e5c9e515fac22b145488eb972d5d43e685872780d487ec28d85a27f5415cbb080787651e3d94bbd6288c9125cb312f740b49f46d2eda90c3e46dbde9835e24327853b25fa440c0a75b93c49f4bb2841ddd357d86ad569c3917c766b94e1aab57c4cb5788ac9757c537509a98a4bbf9e244970a3d08a3b11ee7beaa5d6eacc599eb3a9723f85110d23ad48c85c6b2b7888aacc2dc27cf643dd55762b3aa5d742d1fa75f9ae17f2ccb05028bdcb358344d0c3f12dfd2d30cab0c950d4710cc8fe44f1279d45c3bb912f1d7160d5224ebd61d3fb095694f0d788ac33261165857da0c47170cdcafb67c872e3faef0cad5f7513c5d4f1e70e4c989ee26e73a8fe9e2cc820d19a74b51b2fd2b7d9942ef12d5076e131cdc96f5f2f)))))))
(br 113
(br 105
(pk 9 25 0x88e8de904d945d583699daaa73a942311d49ba5d16f9d85ed3af847d13d8822ef7fddb5285cad5289d53c69978fe58e5126d225699d11cd33ad786098ea9d5f5da2c8f867202f4d31c3f3144799915a7e1d7f4588374952a459ad1f0ca7c70a3373b972cf26e719b9d9a27b21abef55b87bdf0f74ed52b0ad5eba6f995d8e817e9f33a52ed6950832e93974e8ca2967c6dfc3de39ee271f8dec5ed849e414b8def7c689d5813dda2ab65f510bc2c312f8de19867bc387bf9b4f02e94a99dd4487a274b645e623df0fbd3813d9c0b8851d7c34a8d683b55b737a51f51c83f2ee6b4c8e59f2a8771cc758f1f791c77aa12bbd697ab44d1f7239312fbd59e338e15e413b0b3de05fde3bc325c7eba956391dac57b1cdecfe1fa4e6b76499cf7d2e361dcaae98ea5ef4581418a396ecc55f34ab56ef53889ef8d)
(br 114
(pk 7 24 0x3daed9a1763942af99ba6de85f0095482bb88165f7984e3297467cd8e95253ad18e4329e37661b4656fe32bac7238ed97d4b0ef4c953a1d8fd4ce8b23bb2f796052cb8b3cec351328b9c869f9cfee3d9869e336f8f5fd9f65f0ece9a74b2f3344a7468d3a58f5842723a9)
(br 96
(pk 8 26 0x2670ba45ac2b7837646d9d2087e250bfa3075a30bcde4e3fe3899c82c23afec3fb9d28e012a95aa5be2b49b7c9ebb88f72a9daa654bb1d6707f9f04e26b76f85dee4bb2dd817e1c2fcd61119c2783316aa4e57a2dee1fd2c177894416deb0adc41927c23a8b63bf84ae5e294abcd67f0cab5b8f5ac419e9160d804377a9a4d695cd30fb99ba3290badfcc4ab1d28d0f3ad106dc7447cab7c3a1268db35b35b85dbe94cdf72dd5e25c93f9f3a366848e356f92a167a32917a3f111dfcdfc31437afe472952d8694cf8bc564f34ae54b00a54a62de6208d3d8cd15bccafe90adaca56e2f02be900b560d2ebf799ad763ab717d695a474b5ea3401f733456d1a5a2f7f19b07163496e7a27d3)
(br 177
(pk 8 32 0x1ae4353adf4e0c25d9315ddaa551cb1c82b90b87fdd36123a0c2e20e6ead2790c7ab91ca520978fe0591f4e4e0f5fc7e1a46ba52b33968979058e939d86123cdd7fa74b2ee122f2aba4561385d8eecace4aae4642e4fbb0724ae12087e0b0bb1e0d49a63b3fc534cdb11dac27ba476fe3223d143f5357705b1d6e119c772a35a907a4672f3a1c88b2a1f9d3f9afcc4ae9a2d06120b2ce17309d11e8aca117b3c087fe94a3cdfc568679aa89696c7142c7393b26d84cbc9552219874ade9acf5ecb0ce06dcad93e98952ac73a347ad663d4fdb33153aec566bdf)
(pk 8 26 0x30f4ce54ab92082c24caa6a54281b7239a6121badd7705a7b1c976b0ad76723f8087f158ee5c4e5b8e5e255358adee4c3fd6b5456e568cb91da659c7b3a10dfe841683329a72aa69ee2700aeec73589f484d2fe669a5e2895835cbdcf79582c66963f9149b3ebb19119673484e0b5377c8aa43f9a5d9a70096768a28edbd0ed8e971cbc587a58c8fe56c67187d331e2aeef3f71a3b28e3b6d4008d3a09d2a2e4f0e9c92b8e6988e572e00e8c61698f6f120bdde6b91dc38b0e9906b292a3f29a1a175227ef81b203e226a6e6299ceca4ec76d5a3a746ccda68f6219c8e8d0f63f27b4d16328687e9f8592fbf14db)))))
(br 161
(pk 9 32 0x59b31799cca7146c349c54f65849dc4d2d41b45bb6952791d2700a48569d52b8e71521f9cbcc1546a085a7e3b1976714eb979754ea5a288f178e74937bf59361d4e524a0d2f29c5c7a1613f30369e61ecc3f45850164d74de6509ee417c7a6470213d047a4a68b51c64bbe165f76c2e24e1bde4f09abf1c3b205166f9be35adb307635bc2995a309c89db5d4a88890e2345e6f06d74954e0a4712ef8cb1d2447194e4944d5abf1e9d5ea4eea5a0c021fbcd3c718ab97f06877bd009db2392afe5691d6788f3a8f4697f2782c0b2a7af1ca18c9d97948332fe91f230897814be769fc9cc5438978058472fc81499c685a7021b4e37a3b22f9d94aa92c18bf7f23c582fb71c4b7693b307c088ce0129123446a49fc2488248a397165024a7a497c8e2f3d46dd1290dc556d9a456d18db0517ab30d772a75e7d6deb082cbf0d1623b3019c393b56aedb3556b08e1af321aae9cd6d188161db7692a8f050be11d999476016fd3)
(br 173
(pk 9 28 0x2bc7bcbf4cde7f4aa8f296a71789615687ec734d4d3918e5e5610cb3db96a2b37887e6ca27ecc0597b113cf5e205dc839c727bcccaf7b4c3deb9bc2572a449f4dea010bbdcb3aed723545bc5b3638fe44988f4de648b3ae1fd34705ec375c3f0a26b6ad9804fe6f1e9a1344a2341b30f2acf4a8af0b4ce4f113fd7bcf73d30c3efe5e6b41e987a39c705e147be2f3018d486de93d2711e951184f227a698687cadd70ba0c3f1bd87c4664d30b2f7980c68853f96e1d6031c49a6c9a7847adeabc0a0b6205c7248bc478e7c554132fb91874c49d9338172628de2ebddef56ed46899d37e6274ffe86b842465525d74aec0c9e329ad4e724b4c91c653d18499789a047b5858f43f7b9a11793c286fb70fd721f23a7ead7b83fe6bb2cec33fa558464464f920285967382ad279fd6ef7190c8047c8d6193cfe4936d5ade25b24d605a5abf6f830db37a5a051a4d3a415762c179aae865a688e9c1483475fe116e5e1f3d0f5845ef7134154e984337b0d353f3e86af7470d6ec4080626bb1aa5b4b04f7e4f02a9c7c0a5e3dc98bdb57a8e5894eca145a5eac709cfa62f7019e8de1727b34c54b1786ca857b2a9aa489d)
(br 95
(br 191
(pk 9 26 0x6557cc38bdef692bf4d2df353f63930fc479fe9c1610bafd3f305774b42c6496f6ceda5293094d6138223c8eaf917bd2976d87a612170b386b7b2b895f34adcd36f4b4e084e3e6ee021a7b6d32776f58661012ce52128b2689729459b67a6990621a9f4c948e2f0b94a286b1cdb313587e41e184996544338dc92d37bf99ae51346b8c772cc4cfa45556f57c6f9707d28f413a91af847632b5748d5fbdeaf85f1bf4c53e6859fc8e69995db11c5f831ae4e617fa0599448de64a72f2541ad662473fb8eee2a3212b6dbe2fb719416a4650be3f0691c3f4a05b7cb5293d0bd9a5aa4e6f3f948d62c520bb90d5275ce18178f7435fa4d2712184ec719bd4763823b305bd2d44d00469d26bdd535bc1a03c20189ef86f6346bcbe886f4bbeb28de1ac3329f2cd5358ec32a359bebe6fa52918e764a5e131f40e491)
(pk 8 26 0x63b347671d844f0bb1dbd5f3b27386d322b711deec79686da770503a6655f36eb4646f01d3451c85ddb6695a017b8ce13f94e8205aa7c71a0342e99a6af8e709787556bb65a82859f5c65770bb358e0320a28d59ccd57c64721395ec46f2dce26d86fa751e59c28f8648f14e7f1a51ea687c6f6b61b7831bd4e0345a965a9addb050fb1cc5159a0f8b8688f950634ee70f914a890e2c2bb06a4226fb929cb56690c76ebee201dd1bc89a784b7a594b57c2a1dced9ac8106995c8ea725b88f01b95535bda60aba00b0915ce5f0906a5c9e0a5e056230dd1382769bae3b51ec745a548ebe5c7c2c4fc2d6e3f))
(br 117
(pk 0 0 0x0)
(br 96
(pk 5 17 0x2963ecbe14de052b0be12c28da293bbb27f5cab5e247)
(br 124
(pk 5 18 0x14b7f0531209d5b317a2d4ec391c1f2611391fcc84948163f25)
(br 97
(pk 6 20 0x4a4785d4b22225e17b885724af128d52c2423eac8311ea5bae126f33a6393b1ff444839a1ef88041111e462b5a9d7a724e140af1254b84bb6327f2d70e118b)
(br 92
(pk 4 11 0xda54ecad1b5bb085c919764fe3905)
(pk 9 31 0x473784e14fe1c9589e5e442e59d6e8a030ef2b2d44dc69b64ad99bcc42e2f3f576ab66a4e4112b67a63ffb8ff4b51e4457ddc2bf4dc4973ff9852db3d3669ae7e4de7e98818c3d3390813cdb2114f345c42871d38a761660b2b4e42cc029e3fbe4ea17452281d383dc291c309e456da9afeb700b7abb08f6793c721388f0ba08162cd30327f2737a2f6408f610a392217c7f2b5b957142e2f56914455e030b40ed04292425f61697646bdc82a813822b5fc16b36540b39539796ad98c5bd1617c396e12fabf4cc9ee0305804a6915216e34bf0b3b7496a0aec82d3e5eec3a2ca7ae3f8af236fe7ca2c271c82c410375e4986e205c394a28ce3823a69737b0abebf24efbc54e08bc4ec047293a2c6449a601636a339f5c55d937aec725a8d02b26c325a67f1c9107219d8efc87a1a58de110b2aaa4a9e6146a3d7bb08e4de2b0de340c3fd3a2d2b3389a080a6f4ba2c4d05ee953fb4d33e1c156b178280406a811cbdeecb7a471a23cd3953585f4b34e2a2cfe1734cc801d3c396a6f6cc169884b1d4e529dcebb660be124acef611eaa9f44d5794b12ede980436fb266ad416b1c5e75e9d16bb817eca983)))))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2.result
