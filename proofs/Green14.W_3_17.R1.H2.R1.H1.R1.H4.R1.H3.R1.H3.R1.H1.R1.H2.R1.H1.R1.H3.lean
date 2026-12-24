import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3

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

private def cellTable : Nat := 0x4000f200190789e18004c1e077e0014f000ae3baee1de76e001ab000418006d40004a00210759d5800779d474cebba5000eb3a2e81d873cecb9d000bb39ae64003360019e729c9800201c871e0015e719c5396e21da70e0010d000328001d1c06fce0b7d0009d8005f1bc6ecdeb75000638001f9b86de001446d9b5372da4002e6000ae6c9b1800259b06be000e1000fc8000540000cd5b546b1a9800069a869e001ff0010f800801a468e001eb00004342d01a267cd2b3d0010533ace1a666e001fb0001f332cc4003c8cbb2c669958001b99464e001946499135ac81ae63cd9b1c7098d80034c002d0c5b15000568004640026cc3b0c62185312c240025e0006b0001b8000cc003f8bfafd000132fabe1805ee001be5e979302bc1825de000fd000a0800459745ccbaae45d971306b840016a000e45b96d800714003e20020f000008008a400440b3acc5a16580085c00428b1ac4591612d2b04003dcafabc5a95d2d6ae4000c0adab5000642b2ac40019cabaac5b1558005b40031a001cd0001a8007815053ca8a9d000e129aa615252ca9a95000c08002c14851ca4a8c551452dea218c50e000ff00065282a04001489fa7d000478005e13c4ec9ea75000b280068c00076000404d93580081c004120000c4c931800831304be002024b92d2669640003a001d04a9292569413449e001d24992526e9213848e000b70006a2429012247c9ca3d000518005e91c46e001b70002a2328c4000f88ba2d0004e22a8a11a44e00171000e480012c003e487a1d000f321a8611042c88a15000b52128440012a0006d0003920a8210640c83a044490123a8040032e000ab000e3800110fc3ec7e9f5000501f27c0fe3de000bf000ab1ea7a0f63ce001af000ed800738f03be000bc3b8ed1e276400248759d5000388006b4000a4739cc3a0e5800488e438c749c43c8e180034400382001e9000f61ba6e4003b20002e368d91b66c0de35c6f9ad000a91aa6a40011a000ec348d11a66840037a001bb000dc19a660ce32e000ea328c9800370c831c6798c380c51fe6214230e0014d00062182604001f6000662f8bd8005f8bc2ee00063000ee800064004560021a2d8b58008b0b42cc5b9650000180004c00426000e70000815a56400438559542b8a915e540b029c5894c2e0a5172524000b051945000ea8007dc000704f93c2809d8001a09c26c50935000c41324c0ba25c5f92d000b18002a09424e001a70002f8001409023c4891d000c111a464002e8459142488912a4440026a000f1000d88004408420e000882088110a400861fe000cd0009c8004287c1ec3e8f41f8798003040014e001121d8750ee3a4000f6001a01c8718002e0701be0013c1b86d0e6360781ac438d5000438000c4000460001e198650ce32400098318c5000230c2304003142f8bc1a05d800614002dc2d8b41705980022c00056001e21585580012400052002050011280089c000142789c1404d0a22640004200016128490962405211c2988c150458006604410c2b885000ac082200580fe001870007c07a1e4001b41d875000a4800268380de000df0004c06a1a0360cc1c8640f83180024c000841785d0005d05a164002cc15855000488006702809e001a90001e04a1240036411845000d20421002607c1483d0005980038c0013c0d83407019800584000ae0000f001118000101404c0a825000fa022084000580781d000e501a0640009c058140580902e044002940380c0600503a0203000c3480430801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x30008100000002000000000000000000000000, 0x249e01e00800000000000000000000000000000) :=
(br 115
(br 156
(br 134
(br 146
(pk 7 22 0x3af30c4a6db20af0db9c4cf7b946ee3997e015f7a5f9f8ef17007e58c1abdc77e290cd33dee4770ac35eff202893d0827db1034c93f9e726d85ce7dbdc1c27dfcb8ad3e3998dcd2e99f722bbcd581eb74391412070af0a16233d21a931c859927)
(br 154
(pk 8 22 0x37b84a630c9181f38c6f934cbb4578c2b39d7e4513b360e12bc634c43f9388cb5e69d1177af73f145de39958d30352738cbc6d39f4561ab0bdc4e3597157e69e7b739c8ab703b5ee288c640e162b9c49f59ae289db9b08af6321adc46128310fd135b042522993a7ce2462f92fe256f5a317d9f5c5192282e897eca32378d7e1bc35a4a3c2224c8306a1836b622588cb18460bf3c08a48962117145951cfad67dab97204bf5f10fc1613fcc503dcf97)
(pk 9 32 0x2b2ec079d57125937c469b480e1673cd85f0d61241e72ac4e957d150996d4a460ef34deea48963988ca2e4f3890c4a52399dc4ea35c845ee8a1a6a303072e5681a69988ca8c56190611639ab0c92a24cb645297d8341ad2b783c23030c813187cfda415bc0f3144e77d70d3138ac0f8d5f7a718c1e9b2932d89d2ac0c64c57d5191424451149419e7237b8460f5bedc5f5ccb8cf0d3bbc17c6e6afc39a44eefae924a94cf228d3d134b0bdc127cafe16596515d95ec99c4cf7ba1d0bf8968ace680e9f2e01b7118e6fd62015fc4887bb0d164467d89748c424273f37582e7e3887add2f6f07d6f7d82b8e6bf4bcd8638d4345c2ea1c2c7e07859b796f2b0ad2f7ef75219ee9fa378196f30f25c1e1a42dc51c673ee4904c513a1d82e703b8602ef98f5c2458cc56f2f97fce1bcb2023c7e82749f892b364a74e7f88b79e017d8638974adee781c6f1f6b4beb703139f9ce01f32689c48afb9e31fc4d2c71a6345b922ba27df9ba24daecf31c7ee91a79c0d122c848d6f373cbeb79a66c4d615244fb92bd)))
(br 98
(br 137
(pk 8 25 0x31cba613f5f8245632be1b900c2c0e0661abb103cab998bac7b78c448a6974225ce389f7e1a03c339f6c617d806ed6e06b7bb96fe339c129b158ef2d692f1a57dee113b6c47e079cfb79e7173597c9c2b30c4a919e2634cc213c8985b10d333035f99ee789cbe87856b73efe2314cf1a613a56d92fad0486986a9216b7692ed6fee21771869810fb27568b4245b72199f867cf131b2cf9bfa309693edb892dcba1d4896e37de9c269b0ff9d1e0eddb198ee91bc7627612417d73c27b3cb9e7037d62312e89831e77db590ae5f97fd36f01e346b748bdba2fd69f87f619ce02be3134fb8ba5bf3b18c736216e18adee1ac5d26b638fc6227fa15d6f3edfc4f5)
(br 151
(pk 8 25 0x6f1f56847d2a5727cfb71b38c4eb7e381ddf2e356cf103a38c4eef9208f972c6d3a026283148bbe9b122c661e7adf7218dc96fba72bcc357d91f6e4de4895645689c4562765c4f7d8904b3a311be5c90e915bc92025d089d25d7704b14e6b6cc6517d0498accb2739c8c38ffd485667b26d91f64e77eddd277d6ec30b3ea90488bcb83ad2f3e88c564f3ea934cfa1181c5fdf6399e34c129b18ee4050c6231c773c92ad9ac049a9ddb66303c6b04431189fc6749481c39b892e4d42e6795634c86090610f1c62fd8f)
(br 109
(pk 8 27 0xc45a6f151fa3e6ea38c9045db78c58a63e09cdb973c2f630c434ecbfab79dccc4f3167cc20f0bdf61fbe2bc4d74be262875cad30ae0b2ecfa5604b79f6d203831df34dbe06e256c9a3f33e2686663df159781ec118a5db796f7730ade4f0582b934089ee2312d691881e1c3981c9a83e18c6bb0ea2e37a1db617999887cb9c7748e20cb23e3ff0d30d34f2b0b602eae15cb7c9ee23fee234c1df81c5f5771cb4cdb6e7cc4cfa2e6301131225ce384c69570cde25db4fb885a781c733c4af38818d37c4125af743)
(br 91
(pk 4 7 0x3ea38c26b74bbc6c233)
(br 165
(pk 8 21 0xeb46530df0e86478338824b48f8914dab0c4b37e4384d86dcc26997603bf21d4f648a3b8d0eccf30a241267cb469a1fd0fa8985c79124e133ec9ee713506c2b52d0def80d124527b098c34a6fa565b91848979b75c615c3edfa8c4ccea7589fa2e88afcc289f3077dba99f694891be55c24612193786e727dd9768945308241892dffdf476872e9dcdd3bf95c774d3e3cf229ce558d0195beca53144919797e27b08ef2fbe81c46d3a6322f0d0e0ac37dc88cbcc2b4b90687ef9351a61397)
(br 88
(pk 8 22 0x39c510bd7f13d48ac4b52e67bdc0f3a97b17bb043e6b199ddd21d03cd2f4e34d3e244680d0b19a25d50d6f62068585ebf7733cd235939748a17aae8bab61d35b043fdf73cf3b784fee298d1350c3f8e31341e5d89d7c2b9bc0362ea9a98a44b9971db38c34a65d83f13d4bf3f3731786a79f50c0f2ed7cfbcf39eefa5c5f6f1ac911be5fbae097efa438b83bae6ffe8fc9e27288ee0f6094dcf0df4e5da9561a249a5d633a53567c6313)
(pk 9 29 0x13aec11e3baae8ed1c6629146f3b85efac6c10494c43e7935023f51a5b348e523fc50e73d18d2894397ddc69ccb3aa288c4826911ad31d12488250e4e11ba94d1eb0cbe2e62b4f87e692f87d2e6e7f70976ebeee79f17b97fd58c4cb28d3db285ac3093e689ec3762b1ce49961ebb478ef6d88cb5fa7727bc462b8666617382c859cc3bddb49f7dc7d83388f7f884978d209cc3c70bdcdc25dc2c038fbe4d30c4f170c3530bcfc78c79f47c12122ba5e16dcf586f7ef816710e8fc3e5dc7af812ce8be9a8ba08e5fd45ae704a5deec611825c34bb4df0d6387e1c3c4eff35a5b27126a0908e6b37e186e7ac3389f5841617b1bbe665fe089709066c8182446bf27c4996adf8939e44be36fb731595e77ccce29ff21cffcac335973f4fa3a3b45c535a645fcc333594c77d47773e7e1fbecbf8ee7b04c626c56f)))))))
(br 179
(br 146
(pk 9 29 0x64edc7d171647e3babc34fdc8ad10cf29dfe1b9db6738669127750cdcf82898e7ccffe0545c8d720accdc5859ccade304e51fed61a6ab0ae8c7b959ade302caf3df45913dc4b6714fc5203f8cab1f93ed589f2c837e52316ea33fd72271cfdc47b20fe132bdc39f5d79e31a61be61e1bdd4607678cb6e3981c8a2bff82607e70af611fbc6f17c54a27505f664293351ddf26ae4526eb6e64cd332f39931c3e52bbdc15cf6e61d26fc83f821a030e19a8c314adcd526482872c3b7ca75e188a4611cc64d739ef7232f157cf1a785652fb08cc9e512ddf8bbef9f6452bcba64c2815dc9a0fd19af1328cfc1f8bfece1b9d72eadccbe0760b6c7e8701319d868dc9737bc8099d1f97c12a5229efe327cb767b5ec21f7476a27f9c9e072f1480f6a70f5eeae71644616456c50cc4d0e0d352cf0cfde5c42c3384eef716485a695e3dd850b2e61f39f2416c3d7616fa95f6e15ffff32acc3cf95af0be5cf955d3e271488a645ef727b1c8cf72d7ab9d2e45078900e4e715c5ee973735f117feefa24fb8f)
(br 154
(br 126
(pk 7 27 0x7fc19fe5e44dcbe839352f8730ad175ebb6e6a514e16885e2b22d1972b4c30e13a6193e1ccef0bc0ed95de558ef27cb5a36e2f8c323224564fae49f6a3edfb3dce7d34ce966a3f66f9566bcba6b6db9dd2c1062281b06fd0f1e77fdc3b13)
(br 118
(pk 7 20 0x3ff941f06872f98cca3ac11f8eca57c49f7780df4090be739c685d2b2d526bdcf763e93948d378d84fb77818931775ef97f833c718a5efdbff6a3ee5314da6bee79cf3f320fb1cd6e7cc757bcd767ca445e273196e6430d4b864f1f56b2a8d14e7de7862477c4e34ff4276e65a5f7)
(pk 9 27 0x7c8eb0b2bbfe2b1f976f90764af9cac71f665df0af2b86ba43e3ecfc5d6334ce2aedd35704dce662974bc6d7a29cf1ecd5d23f5f8bcb5ff55c566f3ec782772995e3ce6074de69c733bcbb631775e0cf289d1e0e7fc0f463a5cf6bddf3786a3d1417891f289c61f8cfa39bfc3f09c9f158959ea33186ba48bcf6e1df3bf284c7e27529fea317794d378fdc43afba572fac76d8c53331ee9dc89f4be8af71398c347e7d8f4d4b34a33650b389224825ac20779861abdcf6e5b85f29978a7fad49e654793c495761091c39f39ab8f5dbcc3a6783e4e52a53eccbe30d7bb481be69587994c563999ac3e478cc0a1c5d325bfd17474b71943b1efc33315f4beaba6a7fce26931b5efc3c7373874af7981cf3eac4e1f27c48043a2f7ed0ecad9128c89adff14a32e9350df139f9e61d7387dd5a1d9abec187cdf81f648585c85dc6eace95219b3daf1121738ae99466033edaf32f734c30dd3f405cdefadb0d2e810e3125d633a6d49f0cba4ce3bf7b896ec7d938fb4499e876d8bce2f77ff350564a075a5fa16d27b99e2705e3cbb451f606c21a277bb3517eecb7c673e27098697de322ad5767fc3)))
(br 162
(pk 7 20 0xb708d12fa5183c701bec0e0309096ec06236939de374bfe696be3cff8adaf22568b764c20c6bcad420acf00c7782e8b8ed8a733651e076e6c8cf064f9693c668ef07048cf5b8e6bb1de4fb44b512a4628de0fc338a94cf1ccbe52090df7a711aef1defb6b2e113d24d063b6bca57e055ae773c0417ca45df468356fbc652b4a82523991572777d05db667824b997f7)
(pk 9 30 0x739966ac23b1580db669269dc671c461a39db6147c8f6339d9f36cbe05f2be1d1d914ff471920b9133ef4ee19346f6098c05ae0729314ef175f87e076db44d28722b357b87582630fe3d2e6d81749cf7e3b45c36e4db1181ae4e2f3193580f9c8a055a05f74798e337148a62b5cee532e69834cff3e6e40db645e5c37af99f03914c53bc4ee451e33f406856d9353be4d4605012286dc8578d5c8d3010e9ac0ed79c5b67383e3f8904877ebd4a0c4707f8e26028d7a770c3abf5cb5d2218e14460c35176b847f40a69f98db73e4d721aee68c9fbe1e44be9a4756628262419476a716bc5269e9be018f82b1c657e114effab9a470684614657eb91a61a637c8a5cc235bfb01fbec5c8f1ccfa38ce7a30fe5c6acc9ce904e78f3157e771ce7e973196ba4059a8ed7e1a8bbedce6f9b647f3b86d7b2928a3d19b72ece7497e75ab86120ed8f91434d2fee5c9ce139744c79465ccbb3e5c97215f3835a97c8a62b86f77d3f3e82b486991869a3d6bc62e79c699f3b6f4e69314769f39d6a36ef))))
(br 206
(br 146
(pk 7 23 0xcc3e6984e735c829f6892ae569b21c4615d5c6f5ce53c6438fae4731041ff3269945c34c73448be1fca0a6b1d9ddb61d7981039f551996310d8f6a66096d8fc14c52699f012cb325960b6482b5119c47dc8935cf2b356b90cd8c34e1cd640f21a9069997b83847ff04e5c5f012f38a978f)
(br 154
(br 126
(pk 5 13 0x1fe52c1522f79b447f6f2d1d8676a0fc7b6cdb23f9e1f0223)
(pk 9 31 0xba7bab63e77c64cc32c7e78bb6f15674e5b8c8f174c832baa486b973c5db7b225aaded38c8b0938941cf2b18b4cf65a30698c666330f274ca65471f8c70b291c699e4106df0f12387319db1596996c2087334ec98ec61c7873ab873197b83624b4cb6c103f238d11a76af2b8afaf76bdb2272d2f10ec88c8bd1e2b216c6c207838053507330d1e7798576d917b1c1a765589c9a8762fa471cd93ff8ba1a29c71de73c941747acb7990e0e3b06dcb0413325cc645cb6fd968068eab2bb1fa9303d18c6336917cb7869bc5fe30698d0d5f4562e6a3a162f34bfedcae608aeade2eb9ed93f175a71c32f8fcc9499866e4b3704d3ae1bfc325f748665e07c57c70cb3eb90cdbce9c256d6f19635b1419aea93e8b6562257404d2b0cd6adba5827486673cc88ec77f88932c10eba5910cf22611c4e64d492a4cf937cb90e80f6ff30c8bbcf60ba4be4a1c44eba5f0b6efa6de31a6436532e08beff1c4ac5de7b190b26a7da6de361749a4ffa5060666185951dee3e640f177a43a870896aff17d8c3234d62e8a15d0ae89320407e63e97c7eba63329980f3d825a1b20cb7f199a332949add2f36896aecff0d2acb71dfff9b18c87a33b23))
(pk 7 25 0x2dec77d018952e37b451e6290ccfa2e5f23ee49702fd92e15f4ef11f2fc8834c682c38c8a5f15b81384b9a8e5c6b2d589ad7c75261b72e0d8ea4cde1bfc6fd96e6406533644b4b446aed594b4778286bdcbc5cda86bc6430989c65f4d20f)))
(br 188
(pk 8 26 0xcf5c2d2f526b8ffe85e049a8d330f384cbe462503a3d72db3288ccfe71bd471a65d178ada225023f10df572e9638fe25827384a699b76e3473814d5cf22596de12b2bed360d28df6ca09cee5b726a07996253665c122bc60e7d3293d85fb688f84c7e4d5b609dbc1f025fdcbc6e790d4f531c525e075c8e76a0b514cc7e2f8ce3c77b047deb7e315dd6e521fda984d3135cf608fee43b97ed8a71c07e77b9ce67c4e5c17cce3db26304ad446ca4d159dc3300bb97b04ff7b82f5d52e68fc7767c0f0d638347dfb53)
(br 224
(br 89
(pk 8 20 0x18e2f979343e027f8cf0d35a93509f389d179b74a141f0e8671c7e524617fd057966c5c9241bc6ca1f3e2fdf3ade23228bcca2f9b3bc2dc8f9d68c60f17cc6a57221d03d465a233a514698520f6dceb79365ce7d26e7ae86fab9b6cc71f13bf617afb656f059232cb3f0898a7fa240f3205cc77273c6694db1f929765d18c97a45f2e8fc3ee788dd3e7d41197c5c5d07c671c0f6dbf61d1421fc9af878c6999e387791174098e34c9cca11d3424cfd17178668619631acbe2fb953)
(pk 9 23 0x14d321bf6b78e734c944eaae5cda9b6d2ff914e78f1f2021126b28ced9b772fa7cb5fae7fa5cd76d87c2835f9ce74fc4c647a1e9b1f80c95fb39cca2e2fdf979ee4b97b6d7e1f44894d2b522a935d1e0f36c6931f9db64a331596e7e2e8fb4df13e274c949d19fe6563889ca648926f98e5e44894fcf3e9225a4191e8ab514bf269866db9739e35978894c612ed8fc3e0ad75a4a17dad52e8903c8aa7a86986997f95484de6b91390cd619af886c663f3b73328103d1e052f0098e56a0a288a63e54d91ec6597cef731c7c8fdcc0f32b59b9bfde60a27ffe654c17ccc2bf667d170958c34cc867ae5d03cfa3f128cb1c665e7fefd6f2fc8c165e3f3851f0bdb623536f7e64661f3eafc096e779f2ab35e02561588a8de30095ea134c635ff4912a159607915e3348454869be55778dfe15887ce7eb52dce769ff98e3277d742663739fe596be43230cb9fcc7fcbf528c65e715d5c295eafe34ba3d6e4782fff1a60ccad49ffdcc331342f3378fc86e607284cff2912d8c7520f1eea375ca23890e6a34353bb))
(br 233
(br 89
(pk 8 30 0xdff20ae708277799a43a06ea21d4c2f35cc8d4b570473bd2e26fafd44b350c8398cc78b9fbdb1f218bc336f0ff63e93a494c71e61446a163978c976a660af9779d38e9f32f86fb044ea1a9d2efe448ac89bf42f35e473c1770d9a875b6e450e35f4937eae039948dd34a6081ede6d8bc94cc3a5471bc9afdfd3b8298c7ceb8263c39d6566f3c0f3a928ff2f21adea4e926ab99dc1763a94d6f34bbabb90472e5e3268b2e1e385e0b21bf631dbc1718f9d82320785e468b868e9db1fd7)
(pk 9 26 0x3a46632fb1a6272926a9b0dea75ad827f9e71ab2dc69f5689ff7628fa8d3f33a5d41d1703c59a699f3d576333bda827ea8b9dc66d25c8771f19e3afcbf3234f9b910d30703cb7b52e62de3303ad4bfd4bc7dbb4518df234c663bdd21f3bb6c9aa8c9a9b6b8963c038c635b7d6254a36f9c5e03f5028bc0bf50aece9d53a197cf32b9c66b983ebeb936ede0cf3cbe1f056306b3273ebe1feb7e34d2830cc19f5bf0c97866be8b934eac617bb9e6341abf229ddcee78f80d352e4ea5f6f196fc07f4156f26d8c34f5cee8bd7300f32192f7d45c3e630d31a7726935bb3ad2958197f9f64d79a6c77523e7c99aaeb57fd12b914c5c5ffd90c1f3bdf8698398e5e7c98d7e898f5331cfa0a662fdf97eee29e28eea60562863bfb9099b98bede0bee4b5778d31dee7d797))
(pk 8 26 0xe5cbd825f5ceb9145cab3448c3a6b03c2f638cb0536a63568a228f8462f228d01b48a6d7f8c860367852bcbed9e3ca4b892d71390c7c34d2cab9e72dc23975a2df2e698075bc7c7f81f7fb5ae4cb6434137dac356fc73be4a0d2717cd3031de05b658a6b0e81efa070f85eff1bd82cdf1793f0be671c323f247f6db3be4a09dbd741f00d8a02ba27a500eb7830fc941703c8ab573a5d6e23f3285f11df11c5d2b2199b052e34d6f5c98d4f5))))))))
(br 162
(br 126
(br 152
(br 151
(pk 7 20 0xca673fc6da9d93eb0c20b0a2fc30682c45c474f13e52e2229fe187cd871e211e244ff4b11eaf25d7c5d252f3437dcfb54d81677c1cce064544ed18a25171dbeb9a03ce2c58f1b595f357d33b962ec5dd5a3d123ffcc0b24f89ef230cff1ead40f9e0f0ef38ce9a112624a3da4dc79f116c72f9eb567185b64a8db51ee94f9981462ee453e9981975cfc7)
(pk 9 30 0x16dcf1e4beb9d3a3b1e6049b9a81f76f1297d8240e297878be4d5e51e15fcd5bdf168ce2d8c32c9df39fcd45ccea5364ce6199e9f12203d4e2f709157be5b2718939a673f62f8a6c7fba611314e697dcbef8c4de3ff9e39b172cad47e799e4cd4c33edc8c461a6d345a02894db4ebab9e77b40526ed15c77c3994bed618ecefb9ab952b860457c499aa7c1a591f7cf39e7e66a61b17bf3e0de3a6c62ef4ef8be9498fb4dcfef8c46f1658e027666bd42779f1345719af7d8e8baf8767332f2d12078fd36ba1221bf9ac4127b8386f73f35189e4142b93431e6a9115fee7c62aeb96f8b1df5370e34ef35df2ea1cbe734c3e92930dc93a4874d2e815cde6ca68cfe9c6e8b66d4f8ecbac914f7f9a6d9b1357cef975b7a82203f966d1bf4eacb00e4bdcc93f3a575237e77c8bb9f5d798357c526351ee7bdcb4e2da615dac8bf61a25363f5f8c339f0eee73c6f2ea88e1b9ae79cba4708b38d6e67078e583c7e8919ab7339de2e60ae910ea6fc634630cf88101e5f1de03c1bfc3fd9cb536482bf224ec7edace339f0215cbff473e8787ff18f3bee91640f18b3c45b7c796499df4027e1fb1402beda45ba5ff1a0d39f07523bc7fc7b2f509f2d5f75b533))
(br 166
(br 179
(pk 8 23 0x1e81c11c7e1ae9f347a856a79b3ec745449c5b21f9cd1667916b4671a33afd3c105e80fc2496cef22cce85838ce8b689ed5c55c1ed50f0879f7a252bba65adcdb79443d13ee335b9158128a5279ce813a572f88af4e0e67cce32ae8baf36cced1592d149c2cd3a0bd2914fb2cb29330f0f0c67d727e19a27dd4e3b9eb09356a01ef807295e1fd087acb74f1629d9449ad0e6fb3bea155f2b80ee23d09227dd48a5b60c1dba51546daefb286fcd4cb74e0385c06f0d576a653bc3b1bcbfc61b38ff39f378e671e4470fcdff7c823d5d413195ebbd4aa73bfee07d45a33815ab5e525bf84c201a52d7bfc94a7e29712afb22da1329edd93c452d55d4b7e2ddcc6cdc8c35c6078acab1de5f6175229ff5a7323)
(pk 9 25 0x61b1f34e7c2e4db68163f2ec589be60b58a6762c9230db6ccb29d6bff5f9499e9f6bb124dd3e6ecf4fcf70ce27db69efc45ffa79b3d3a2c6bdd720e64cfb5f19c7560e637f998dae1916664d071e8d36889dd8e6f2fcd3bb738c39914e2b5657987fc3bbee441d71b9e7d86f3ea9d671b69920bd381e15ce9e7844e7f2230d9be62b6ae3335f86f3f1d234efa9d48ce6aeae769c5422ea6ba96c33e7cefa86a745ddb1761dd216cc2b8cf516060f2e446d39849ace6d73e7e199e8e63426ed7714996dc67bcf1fe6da68fcee7650816f75fa6d8433ef9c4eff48babf4d1c44d8916d8d481aff1d8beeee445fce33ec7bb43b67c79edb91e6ff137ccf861ebbcd3738f10e0b5cb4ea3cfdb666a689d9379e73e39a8ae7de9fcc455f2917c8d74e6df0c37a1cda7e3b44b2b735db8c09b571aa75d2c7186734de26fbab69d0d43bcc8582316672d01f0e6c8477fa3f9e5a976ec16dcd6db86c733e5d50934ec87734e799b699f1dd74084dda7fa3ddf55de6871d80dc9cf1ffb63319fb8cb8f6868ff1ff66e38ba3bbb21cff8b36cc8fef267cbcb38ff19f62dc97606b7cbaab9c584ce7c55ea9d058c58f63d7))
(br 105
(pk 4 11 0x1769b08824717c9cc568b6d52b446299b73)
(br 110
(br 151
(pk 7 15 0x57bc49e08e67ed8c64d2e81004f277268896edb657136c9fcf1e89ab36276889db38dbf088a6bfed799e9b175cfab957f8a84079ea2e9407d96449355729769b10b255967b8866cd4f4082c5393e64c16078f)
(br 171
(pk 7 23 0xffe5ae311c61ea174bcd1e3cb9a513977e05c911c41ee944b37cb8fcc7e508df6200b966f28ba792313fd8c29e598c38ffb786f0dec4e267b281e631898603f4a1c7fa48ffa12eed80b93dd5b238442ba2d7e6f43b245b1e66313b448203cf2cb21d8825946b3e9f1c02be01e30cff7376c9b29313a6a7872a757cc570d926de385)
(pk 9 25 0x488a228f0d88cd6385b112ba9a66a6189a2b9df078e1e875d3a6d92da44ed8bbcf1b5749a89b78171458b68076cbe7e36ed9e82e6db173e4d2ff480b396e19ddd2b0cf47ec71ffb6e2da5f36e851e2ea1d8808e4173cbee94d0b6efb18796da1efcdb0ff6d87a4a2e7db0f77c2b85b3345d3e266ed36d287ff2fcc0129336fc02e9cae3a7e272dc42b85b52bccffb906df4f9666a1c051c6a55ca68bf26b6d84b90325b28ba607378c61fa6d5c27c2d8c345a95ff2c9576734eed652977cbac4f4edb8e6d2e574079e3cee744dabaf8ffbd28ce2d6459338c45d303c636597f8eeadd238c48579e4be71104db63a8c6f4d00b1cbf571cb244f2db28ba4591cb37934be0b91cdb33a95be1bdf17fddf5297de8c6cb7560e0cb3ab6d3187965df7fc058cc70df25b3353ddb03a7f0cca4f77cf4ce514381e8b3a512633f02af8de1fb3e6d62913619cfb9596449c456ff0ff1edfcd)))
(br 96
(pk 9 29 0x1577fc0ed76d1f6209cd29ca1c918a9022f2b9b52d7a90fd254e999725277bf048671b59d7919df64f17dd4cd16c90216d7eb780163cd5cade2fdfc38b7f379e5fe38bcb5dcd245169b75296322d4223a22ff45c45c6379f6773c6fc35842db1cbf3982477a8cbfb7b5134413ec563c55e1f6f14f2d59f1f604bfa16226580f3c29d8bcf69805cd03ba86f77ead92b78bf5f72cba0ae5657973de66614b13ec33a16389f87443ced5e23c8b2c76d30f2af0f3720115c77bfda6d26944794597c66875f8732882b5e4d1bd163c811114b8b591d6d7731d59c57c22688127194ed805aeb41ded9f129ed4239f1efbab0bcebf869b1b75e077fdb2b4af020f34c9173b511b696db8356bd45a198b7e22f3d4bbc3a11b614ee5f110e6b7aef05d3cda8a2f3165099f11844beeb7e3aad279a71cc22877c56f7d942e3d3)
(br 89
(br 208
(pk 8 24 0x1a29f7a7c568e667841149de79935a2b589752de8c23d78cf356d7a9c034a0f87ad6bd9c022d890da07e2ab9359c1204ffc15a1e27c56dd4ddf227ffe097a00bdbb0475661c894519cf795a7e119175e169486af2a71cb3108f45122e6bc8e67fd6824a46ca9e8ed49e1e2b5d11e9581e4fa5e681dfa24f3e2b48c121193d4e216d1118696db826d4b2e95fe24b69f1dea533a8c53adc15e9d49ba8b98ac2ba31de67ffbec2d5691d09e9bcbc477a6c144f23290a5b2894fa1e2b458247313d12d14589ebe8a45d4ab43348b918259c7994a95e2092d4dbc3c1c3c238fd36ae22ae3048294a09671cd463d7daec7aa72e98c08ce23d78b7a8da04a703db216daf21e5f15cb522d082cd72e8f1da26a92ae2d9f65164857528fc0a662d32fb25d2da630fccda92eb6f)
(pk 9 27 0x73e2075e42277e1c7e8b08edeab8467fda27bca1daf67e6812d7a86f45169af5e54e6793cda6735af02332af6f6e7b6a10f31a041baf33d6a7878570b6da6a17f804148a0765711477882b7bee25b435cfadee797d6ada61143bab18fa4316db5ef8634d02ea3bec406ae5bcfce1d4e96a26b174b9e3fda76b93d3689438fc4d635bd92515d368ae038cff48baade3f63f98b4235e68402daea89039a71f969b438c56b799df7720f48a53bc7fe0119a0e2308c3546c9fca2dcf2846248a6b2446714a75181e37b9fb6e45f15c6719bb6b7c5dab8478e9b1b6bec97224572d8e5cb6c2dbc45f38db0f7a711b19b50e02634deb834cc161bdaeda9b754386adec92e808fe94334ab9ae87db538c786da3d0229c7a9fb535eb5b700922531219ea7a3458bc95805688928f0db69b2974a2f2b9df1597d95df6175d243d344d520b6f00971a93b527a6ca512b7968ad16ff16804c65f1bc05b100ff8bfdb415edea5073e2aba95ffa30ef7db38526045689338d4577))
(pk 8 22 0x122dcc4d788108a24e27fc926685b4394bf20cd53a9508a71ff7894814df3c538b1c406ae0cdf3db0a604fc43dcf2a744768a7bf10b083c355d7e5f1fbe6d4e7dbc1bdae787b9f62e5be23ab029a3ec9bdf2950ebaa10c416ef80b16d8c4529ce9b1844767a5d4df3c53b88677d98cfc247963798efc6319b6a14ec6020ba8595cbabfdb18ccf8fcfb2d3b78072bd14669b2d6d88a1c603bd6d30730afb0469a9b0b6208fb3d42daf2afe229fe477c8c340f4202d36a18b0adc4d79e605f28b374ce92be29c15a280457b1b382c5399df6b500f26b1318c45b38bbe491f7cb0d7a159f678799e2cad4b999a9f7d43ed8d1817c70c60b08246174176f648f47da259c2c91a84cf389f856cd4112e35d14ea7df439125933c2c9f86f67114baee7ff1c5df9bfb94f)))))))
(br 146
(br 165
(pk 8 30 0x62e1b748bfe2b79bd2faae47fd6bca54213bec8a538cff1acd1f69e8b19e8f193b8ac7a4ff36bd43763cde96a4eb349ebf73b5e8b4919f72738496e7d2fae310f37bccf8b114e8336e453fcc5ff2fb163cb35225be123de7763e3844f99668b65ce6eaae9f0ad4985f5dc1dbd6e62b249493e0afb39c247708e9ece245e6e7e287e4d2fb9e15bbbbef1b5e3bb3c6444ff9c5cf3cd7c239342b770e7c51c377c98f58c678ad5e0cd7a0922d189f12615226df8ca18c2912365)
(br 167
(pk 7 25 0x62efa6c776319a933fdcee59375f39622b924a7adc678f19eae33fbb1c4627adc4f77d8fc9f43f3893d12c4910889f1609859ff7b9c4fb1c62d12438397dc884537946562d79dc5618c5cdc93c50450c9b5d85646671f9df27999f6b77149bdab2a9)
(br 169
(pk 7 21 0x68a3e25577c5e9c46735cf942f24eee388825f2e3fa4302c4344dd84e1247cdb093c7abb5ba1638c49eee1e5016894f85286d17c941896bdefef2519c513ce293f32bdfc66bc7e38c77d33db84794efa4824a4ff02c0f6a04bfe1f94924618ccff675bb5eefbdce213f6efa3f33da8bc93936293f64d8e275afbc8b55e728cf1f37)
(br 171
(pk 8 24 0x19c6afbd4ded4ff70d36b2fbed905b871fa24ab8ae05a826519e0ba53bee274ca547f317dcf4203b7bc33145933d94e7f9459bd8e0a73bfcb7231f60f1e2be711fe71324e313a7ceefb9e713bebc8ceff03c0b72fdc42fde45f438b2e78d73944461f93f861ec5b9eb8c16113ecc214055fc70466f7f8f41e55f961bce2e7a939c7fee0ed2279e3eba186467378c5eade3cf35c666a7e62a8e338cfe6ca319b924b4c0f69d72230ca2b53ff9f2e3d70fcff11077e70e1fae87f61953abec750fd)
(pk 8 29 0x29323c3878899091897b84f94b8cfc2f244fb93bfe2b2272bab77cbe0e64f6a4d3bed9c3cd1cdf771329e8fca75a9c4564d2f8f523ce77d3c16db0f13c79f33882cbb5bb9d0ebae29848a3981c4893bec8943bfc5e49acf738688c12276c93d97bee29fe714165abedae26c4847471cfdf33c0b3b8ac28bcb88fff7c34ee59bf2af22584cf522444fee269f9658c33bae61c87d7e3848f35ee4f7179e0d78911d9379b3b5ebb3ec3caed6fb2e79b2a516cd9e28ce0b19d341fb3fc437f7c9f365c4facf7fcbe53c78e2bb9764d44b9f16ccfb6989a875f3882d8c3fa2ff3cda6d977ce29114e03e130f14470cf3895dcbdc11ddf27b64e23db52728d163c8e6710386f8adc32791729c51cc0e717d33cba5f5db5eb98f9bb1)))))
(br 151
(br 98
(pk 9 33 0x4d96985a6b43426b18913dc44e0da518cba8673dd8f167e3892630931c120c71ef81c6281527f4c574ae56a8943b095e09fdf623356e23b1cefbb9342dfab53ff3c1ae718b39189bb219a92312702418b5ef8c5335e231724ba1d83cb15df2881a2ca5dc08efcb16857f0cf21bd34ee5d73d0fb6217df449f6e7818164f72c13fb0f228928edcb66a230363b25b667dd25d1be13dbc230cede772bd6fa1f98e9fa5d31edcb4d53a5974ac986a6c49bb09d3a38d9a8c5025c7d35aed1df5119a9bc0b23a166d061be936388c7dfd1f76c49cf762eb89f5b36a6d45b3cdb1376f0c710279cb56a89e91136994b95c43d198c773c9347db1138c4660c7d9bd45d226d9aa8f3ccafb49ba4c7dc96c2b64ce2d974b6be6245dc73a70f165c4816465592d3c708c0f3b99273b137887a6861b189e5613a9569b9e448109d27df642f6c55838d0acab63848e468a32b9bc349271010cf247f3b2698d49b9e870ad14078e2ad6848b530ed318cc8e7408f127095378644a94044f95d0e24b9ccd09dce467fd494ae36e91)
(pk 9 25 0x195cedb08bcf6745f9e7f78cc55b94e6d83320f6ca2a56896bc622b91cf67fa037145cc9232ddcf2e9d9e7133644bab08e1c689e64c4571b5ea3a1c0e8922bc6b565e5845f3772249a452dd1237cc9a7ca384887f8c0e538ce91b13a6bb11ed3cc0cf3234931856517d6bdb4c865793c74965ed5aeacfbe9c56788189d765196e52181998f34cfba4de5bc5d6f7d18b1c489f2252469185ae7fd873eb88da2c99e858ac1704d96773128b7344a8c1665db3ec13a727ce2490d39ec6a4cb592e5a2e51ed8b50c1a1227ca705c768b86a8d38c2703f4fce2dcd5918ad97c78e2ef5abb42d123bd16398ac873eb144b9e3b6db7087456705a2e5ba27265ba7c89e7638441583db6faff81d46a533dc4a78f08f4d2e8cb3aecc63373db4923988c677f08825cb0d1d81))
(br 166
(br 114
(pk 9 28 0x478a4cc65cf23f68bbda12399c58186b0819fbdc68b449348f85bf6232fae75840d88499485745bd1cfb72502ba1eef934bef8a2dff45c08498cbed9424cf4ed0f6251929a4bfc309495c378aebb3e394631244c2c3125ccb1141cb7318f18fec07321de89655ba909318bd65158c91824015dbfe5f6db9e097afd90ea4cd0a50e5fe7d4a15dcf2d2276fb8457bbf9899d23c7f7622f1412c27b16268fd1249299b06f3f479680b08a5e9ef766123129cdefb29cf9b114e7cd81bec63b4cfcc1390b13b6f1ea52245764d7c3c1771412ca5223f906673ec5febb2dc571fb86431882c3bca19f7c6457c45338ffe2513a9470f5d3bece1b91da22823f7c64378c35bed3cc0b4397c0aae17225b4c7dd37d49b2fd362d3a73602ff1863fc0e247ff2203daf52df26fc3c62a691f73aca0963)
(br 118
(pk 8 23 0x159d64a66cbe6cfc98eaf18fdf73e15df25fea314d8a575b24de90a56ed09c57a96e86bfadb8eb6ebc8d148e653fbc8b453af2f93ce2925b9d58a161af79c99af4ddd9ff523344eb2657be2d915b44a7b72fa95f216f3497dc29fdc87ea4d3218afffe31f973ce1e6a737cc7baf235c897f3634a69cd3239a670e43afceab5ee4b942f36e16a9f3025c62bdd49a5b940433c33fc7ee98b8e6c049444da63058275af4e90d13769743b333ccfd36321995e7113ba57edbd4331883fdc4d6309c9a632e8cd7ef72589)
(pk 9 32 0x33cac5bcdc38cdd5cbe5bb3cdb091771c63877991edb6211279578911f6e044dffefc19ff1a7fd13b40cf712b798d20b63856860ca7089368f87279578911f6e04ab2c426e0e0d486dd38577644fb87fa3cae1642f44ff97d68a5f6e1ad452b527dc9ae45b2ea07ff518bce882d63b6632515845ef24316b88a53c53da9ee67a8d6af96e85e56e4c38cdb9f6d375935a96bdcbef9216c6fc43a6948ac93161c58c6662b57bba8d16fb267a2d93292d2193c1c293f3884871524d059e667813ff1e68813ad27895368fff97ca73208b41d46b7290d1590f86e7becf35fba49a0a5b02c207756db32eaeda7c9c42e26e5719a42fdd36fd80ec60d36786632bc4ef7251d4ef42cda73356f71341d480e02657520912ad897a2d3cce7f45b4e26313a8c7d80be4c61726c48efb094e1a529b68bdd0b38bdffb5e68848c90eff479cd15c59a514ba736afcfb049dcc419156a4f013496bddb6e1e5)))
(br 171
(br 96
(pk 8 23 0xaf3960c6432044cec8c7ab58631074484689756cd46afd6bd46880f6c89e721c6affa91271b0cb7f9ad61601ec913ce144f5ff8f9fa70efc3da5b2d3245618e2d3bcc222b7348abf058b03447d4153752bc6d2448141cd8e7c7928a95e308f53be6313b9dff23f7188697e30f1c1a4632f70380f966308ed4943145824ba69c188c14566f29b5fbdd4862a543c36d0e45b772cc62b34b113b87d44a7d97c0eb4314a21118fbe77f9f36c9de62d79d890fa5b39f28986314509ce8d39f9fd5cd0502037ac3b6b9a892d01d592ae30c09cdbbcbbd1466bd4ff85df62fa6efc5ff5b50a3d9db77c8aa573c5e4c3464578b6825a35a51da8b6c32ddf65f0d34afc2f9bcde44a77cdc01c2090cdb818940e8b05e767)
(br 86
(pk 9 24 0x10e67b129051962aa75e63f3c44911d6f0feaedb0d34e55cf4460403ce3ee243d6786a25e36d32281c07013d3156f36eae10f009911cdec2f88913c405e7d47df3d9c7a8900f5230e7ae8133d7cea7895fb47fcce05b59c6c9be28b5a39e5af3022d62ba7df31c286413bd37fd6fbe2a56742cc52f96a2fdc9c7bf3913d5c4319f8676cabb4ef894e2fdc4ff44f52af0b26fe6224af084fb5cf19d84c61c55e1d1336144971c5e5b6f3398bf274bc99c1253b3c675f81188db3202c7ebce01055f1440739c783113b67107fd41ed16d73c7a343fe714fc336f1cc7254d9b6871f81eda53895360cf7224db7ada0630f0d34eb2d61a47cc63a9d14f903a6ca7586dae7819458e3f8f06af8be621a8977c767a0439969b70e06ce301fa71ea9c631e4534e313f01e698e31078ec344ac51b7eec70afe185ea94158af3179237156f1933caf38afdce4dcf9c75fb5)
(pk 9 26 0xc16c4ee197c3f7f5bcd204837a2d5bc0d6a7f7a76d0d0701bfc06647aa431ffbc63b438027563ff69be871d837cdeb9e51c7b6805d568f3c2a4beb7b38517abf51db56f63818041c2da18f4ce8a39de359671314c948566701e0974ac36384544e2024ca9c5dc999e1933d5729f9046304f3813b4be0c073fe88a26769116ab1a0865655a913f09fc0906c733d9351b9de8f5575286bdc7e5396b08ac966c5232c2467d8ac35b54a632f90cab619b508be060109539360ebb08e8c73831194b096a489c71697b915e316da8696d9b6726d4428c533a6c337cca763bdcc234460d578280f460399e15915ec2abf3839a2a6ec7479e7ce15da419e8ef7638d3d2d0ae3f7f0f4ad6f4d98c0b278dedb34a1c4e1cf1c19ce27218199c9b994d8481a5615a481da2e72d09c25c4e7c5792847e6636d7b9e6147f1a79b48913ccde5aeaf95bcc62d90c493e4e63d020a11f9a3c0c9c6df985b7b89c24e703013d7113e4d83339389)))
(br 91
(pk 6 36 0x2aeb9308df35bc49aa7546e774c0ca0855bed64865c496a1c7e6324944b792aed7e0d711c56f6d26f495e15c20bbef897dff45b9ea5)
(pk 9 31 0x3cf24096999dd248a9303c47129fb511e595cb3bb684bb61dfcdfe1cf92f54dcc85bb4295774c913bb6d8eb728fc801ab922c711dc452c703b18ee06cadb6219f7103dbc060a19db288d2dcdc8a4fb9dd5b68b2c4a3df88cdac6f30100c7a68c4318fc2bfcb8a6b2e58dfd4631e71149f502ab84411e6e093a88f2b2462ed09f6312dbde6755bcd6445f4e0907219b411c971c08fe71c4a02631904852718fb4c461b6c9a4f496d0e511cc017a3393b0db817cae32a3804ac7989167db33e451b6277b1772c4e07cc0f6bc0e53b121805dccfb6934d26f326d467c25f373a48a48cf3a38c8072e93b19c4dac91fe8b91e3aaf12313f9c7a42763e500f6ae7d947615a78e1eba74380f456471c6250b1191264b7188ae2405b670f23b356521c8c02ba8bf30cef97f6155ca3d2c71c3271ef4b088db44ac634b68ba2f2912763aaee7d9f0093c03b129638cb6c4a2d570b8f3d403856c404b3949f64529d9232e92eb6596de24e28745b1cc73705799deffc9ee58ca1c8a026dc1727ad4ce8b8c9279d3763af8ab6388bd79e1fd9dcd279c56a4d2e97dcf013df9c28d)))))))
(br 174
(br 126
(br 152
(br 158
(pk 8 29 0x1b7abd39ce0f3aabcdbaf13a27c730b212f4fd25593d4a7130ade52a567a2e859cf460b3d4be1f73573ada62bd39f6f7a2f6e335e71cd8e2217c1ee938844cf298b22dcbf732380fe7320ba873628d22ce733d1230f645eef4e2477fc351742c1cee66ad7a2cfb3bad1ceaf5debb16fff789145d772e9fa4078709d1122ee75589a22f35685d5ae726aeccf529f677877adc6716c20fc4b38ce3bc0f38bdc34ea8a7745c7ba2818e6493eca5755db0f3e23bf08c8fd373c05ee2b866e7b3c4d6e740742714df387322896c4519ae734e6740c73113a96f678919c0b3edb28933c3473276cb169b2eea242b24d47d87d43d56f28ae3dcc079cf467728dc8e71339f5edcce9ea89291b9f3ad2889db5)
(br 165
(pk 8 21 0x735162d7a22f457448bc48b4d48b6b2a3ad434d6e7a79ae81ce78b26a34a17109af6aed784548835cd7209cd1f596f91222b9dd57890ada476ec9e62ea684c923d688a3d87ce0df5a911e24e8d36570d31229f13a8a2d3449a64547f21c624aec1c104c513a4ae136822b8d16296d284e936ae6889f7a7383a8e4538a4eade2c7346a1c76b92d3ba2f12ce13465a84cdfbf51c2b98a3b73c67cb33bcdefb752ae56593daf388ba675c9a65a0928cee0e112dc1961c78cf1633c4869e9d51323876dbd4e7bbc34ce3b506fbf73)
(pk 8 26 0x6d0df5286293562071db381ecd5cb73ae4b94f8797d8b023c59cd03ccf672efe53539a4d4ceadb59bf33572c595d4d1e66f3dd3a33f3c4d57c629897c0f1af66c6b9e9bf11bb4998a0df96d35a8d351b9d9c6488a74c49f3b8f873d893e49f36c3dcfee1a7f363be54701e0df36aea695ec755cfae6b16d3227dc33465d7350c5c4d5109a98ace37c7cd4a6e92215c9c6a127dcee597ccc4e30c51a66bf06bfe8f0df374cf6d36cf9bdc2bf519be3bdafaa11bf244f9b57ee79b369bede22e62ce6487de9b46999cda3e37df917578078449ec2f7b3533dcbf3b7823a889a34b7f52b6678cf676bc184f7a03b38ceb5ee269a7f434db6847545df40f1b6aa4bf7b9cf19b3c7bef4786834c79c1b928b8a6de4971)))
(br 157
(pk 8 24 0xfb1a76152f92f80b08e1d5f9e6a5d2da37467cdb1d727d97dce89069a2681eae579368971134464826280d48ae6103e28523aee389b548998e27dc4cc737ccd785ce9a61890cb33eda611c6280b5f2c9859eb0c2c8e80d8c507cc0c7cc2660f20dc4af2e5d23375a539eee74b65367da82b0c239e2ce9c32caf26dc44ca5f722cafda145c99d349e67d4a08df8ce4d772bc6789866e203526df7c1)
(br 167
(pk 8 24 0x6b2cf8a424153e6ab95b711276c766b73ff4522b8cf113d59f3a8aee76d90f51c077a0c0ff98da3a0c26c4e6ed1324466626b0f8f2e7c3a15d57127cc08bb67d6ed142ce224c664927cdaf7134dd28263136a911ba9f66efd01a122d1422398d35c653818e35b42cdb3b0e88fe94c9f73a68c41302be019744c9a874be5901b4e80e6e88cc49aae64d5778e1e0674ae89b1257319a06ce6d9b3efe9eebedb166e44825281375ff114c7e88d572f8b3c53a6db00bd5c63b42cbf9201808d352b3942c4cf7b88a87038580ff7ae4a6db7145963bb9f41319acf08d34269e2e697c498e9c260467f894e08ff23bbe97cfa9af89240367a51cca7ff8b2074e0724a5710b2f9a14f)
(br 75
(pk 6 17 0x621311c2bcc3e2ff56da67fdac3cf3cb4ca673b3c8ba930e48c25214d662660633ddc23b9)
(br 180
(pk 6 20 0x22b9e4d6719ace6207ab7f4cf165ee538260e011e4cc136342ce9db3e8329877853d6129)
(br 171
(pk 4 13 0x1adb3d7b99d1c6482e9a2c0e52137501)
(br 112
(pk 7 23 0x67027142ca63b73d724d6d87c6733dd2c103d0beaf3da6784dcf863b5b9a6ab62fb1b6461ee787c043907698ab96e7ef188e9ef03e1c67137cc7718c7dc7634eb3ef4e62be2539355d3b9e0624c8b4d4df48c76fe91704c09e58ec9)
(br 110
(pk 7 21 0x6301e9aea5f66ac1e98749c8fc7a614a4abc23c4095e60bd0e83362ccf9ea6e57a24055bfaa532403b25f3cf9114f4cc948ba9c889d0a61e74db2a16315e31f3a24f274be81791621baa4c5c5319f6891c83ce2cfbcb9c7da71)
(br 93
(pk 2 1 0x1175d)
(br 194
(pk 7 20 0x4529c7331016f5b7f50b2f9f7de22d09f4689a62d67cf381a23fa48f226e6509f7f5b60e356450a51c1561949e95e1d33e2b8bec10e86f99f1e44ca16143e39d30d7499f2955cf50b798f23b13a51c9)
(pk 9 31 0x6c5c92e90994dcf7b8a73ee107186f8be9ab9c32c62c588d36339eae3189a2f18b81e4d5b645d8c22d930f22e11f2e5a1fef438ec7963a687dae6db43aeab6e973ccfb1d71fc43133b07ef141af7abc24c1b760719f33d75367db6c9f24d294ac1638ec79311308a720bdecae39051c6b544b64cdc2610730c5862bef7a9be858bf71947308d628f2a088b13a52bc2ed1cd459ff6716bd42cfb6dfd051db1c2603fdcc13ca938a0d45ae9d464d48a6307c2bdf858e7da161885164b4699493513288bbcbe15cf8de1f7a78730ed8c6a74209ae317d8826173e8cb0f826792858c77d43e8342e132d89d6895ea542c76628f2c7db92025b5f722491e5b65d03a862e6343914a422ece798d6f27a4826e9167b0b28592c1111e635244d5f13526b3e63fa739acc7a88bb3e26268e6f9a1667a8ead99f7b9355f3ce24baa08bf425785e99ce2d73b5f42893d09366d044e8dd609f6b34e41317e279f146282b04cfb6d5cc794d3e5af133084e94117bc3e61e6874c44e98d5b33e9107427cb169ea9512af0218a1640f02af866838744cb8feab62e9d985358fb4629b57f8aab8befbe61144ccf7baafcf027b4baa4facf9b54a6774df72457)))))))))))
(br 136
(br 114
(br 165
(pk 8 27 0x39cc896fff47a2c121107727c2b4f8d18d9e7b58ffad15c59ab5d42b847126bb51f8c27715cd3f8cc22127d5b984e0e09f3bcea2576c2f897c1357b77988db6514b87aef73571bfebf73a8c9108875124f2197d84d69a738d0c8ee3a5bc796826791f56bf84f8427d92f9778d17f9cc692752d288ab7f4718cd3135874d97751bc6e709844befb36465f13cdfc9133ca6f989b3466ce1459b29a0cdcd1611c9e5a075de50493031e292233ec12a3a5)
(pk 8 26 0xc94a2cc51db046f3b84ca2c20df3ba6e8711b65889c08a3c469a05b0ae7492525d3b139febf462327756c2652274ddb4cf21d1f534c5b4c3bfb22c0e52334318846679e7d15e6265cfee310aed9314910df596a4dfb18df9447913935ac4d09b9e15c76558f2273e88ecf864711fcc8b6111365ac2335b14dc08ea54a27ea7567c3a1bc644e62558f23b6dbc6c2335ce0787537b9dda5f3ebc67db6a2c9a32a51a06fe18b2a508879b97b991d8643336861d1b522cf88634a20dc28f3141a0399974b5d20652fe799b4c8b6fccf86fd00f69aff6610655f365a1d33ebf0d47bdc4c6b4dc3affb6435ce19fb969394a2736fbaaef90e9c9042b9f29173e4306cddfb01a92d35f1ee933fcf36d7f24fac251218cc792fbdc3a8f190c8d63))
(br 104
(pk 6 26 0x298ccac1492f931b8602038f2289d0d49e8b29f52f916ee21b65c331099dcbea1268cb37cc60aab0ae8c43f728e16638d648b48db627)
(br 72
(pk 6 18 0x11917a65122d89565af7518a7d4c6db5dee71d5ff088e71e04e3dc36cf3a8c12452908d68139cc66ea2582859ab1e43a62517bb1c69fd9207)
(pk 9 33 0x18e0a20c14be57861fb4c1ab238f14c4b4ad3704aee2c8bbbcc67f5ce80a16a30448328aac666351cffb154a030a5603fa369f60c66bf39ae750e2d8f5d8ec02c1e107588c4a77f1394cbfd4023453e6f81cc1804f251051d89333c12bb8b51aef0eba5eee1b1cfe4781eda272fa8cffd573a1a223ea997c8627613fa1687455c88a03ca56b2415468713b865f190344875eec7233a7b60de0e3dcfaec7635fd565bfa8cb5846b8b02dcdd245157ea860891b37d7200abd36e96e7b63fb6f2c0f7ec218153801bf814884cfb0ae11c86aba6d737e5f0590106325763c76b926d167c44d763b55efc6be791ecf00d2576c3b4024ea37b97cc48a646477f1d91686f90e84c4ef75c8d068c865c58c026b60b9edae98ed76e961319697d72621a9a2183993e1173e07f504b9a4d282b9df37f01e095c93585144d2308dab3cd88c7f65f09c9b0664431d36c3ae597c67dcf7630e5f521f99c473317b9344efd874d58d0a0d4dd1f692094dba49b1d1ba57d5c2ae6e2d46d78fb5abb7bb73070a739e4d798250e5902ff98ba67d81d84beb90553e7))))
(br 146
(br 154
(pk 9 28 0xfa9e38b06853615ce226b71579a8f1ab27a36eed3c51faa70aff6628357391464d5a1873ddfc55750a6f09cedd335f182bf352a84e2437c9a65b9144eacb03c2c332c87c352b0a2d4efa3987424734c4e9ce8a1648b6ea342f8a5b8d3870ec7a04735b81db9914c5ef1e1cc9f22f8a4e0d219ff7afb1143b7ecc7f5850e2747c486c9e3678145c78d37b8ac7d8d2283b8efd85d037e19b9dcfbe8b2517998a1a6224517313a1a67332bbcf9a31f69b3196f1ea35de0e00b9cc546f48a7da25af5bb08c86ae2fff4473850f8277eff8bbbf073118aa5123150e07fa0cb78cc5798d1eb1c9cc76a164c50887cbe193cb046f51c33f56588b49ab667c1f122765d28ad45fff98b7302198d79833ce14123990704d49f7f6291e4f88998a94b2d0efce7d4a47b9c9ca43abf6367)
(br 158
(pk 7 31 0x31cac7338b5e51616ca8d4e33f9c4e5a96467af8778d4598e6998e1f56c4e8bf30d78ea56e68b74ca234f911f6861d037fe2ccd912a50aedfdc3b9a70b3dc67ffc1c33c59a36ac6411a67bd18b3e32d49d1e3f4e3bc4eae7584be34c35141a7ce330e07dee072899119a65ce093208ef66a4d0ead5ff10e6d0ece15e3e4907d9dd3098470b4e8f0a6c87fb)
(br 182
(pk 0 0 0x0)
(br 169
(pk 6 20 0x19c5900aeaec5fd784f131e539dcfbff2904868ac2e81738cd12339929430fa6c67d1f7eb53466ef7)
(br 165
(pk 9 28 0x722bafa093ed46b7096d0e3245c7969857b247856f55e1de34a3a4701db267938f5dce19a657373c346be76e6d7a1d1e8af185633de3a313a1d1e7a1a3e2241dff288250b053f3991f0adea1c590e89d78d4a2747a484367b9c9f7662be2f37d439c5467d895b9f6077a5b976799bde33149103b3cfb44c797e074911ecf73b0ec8f4dd099f6091a64e19ef1ae81df2113b8acc80e8a2fbcc0eb97c42648a1c3a623457a3d46ce33d19e8f378a747ce72263fffa2228270d68db996ef19f6492281634c3564487d7879ffc7947849e1ddde15a3f9ca41e37ff44f63d473c4122b5d5c92226f988985f2e84c6f3744ef5573478a2fa1fccbb32527da188b7a1355d5b22b6422b2e7875dc24723d4a3b244cab6437c4970f7a79ee6510e87c265f26b583e0fdc874f54a4d1357cc4bb3ed0c1348dfb397e1d0fbccd65f03aaedcca4afb5)
(pk 8 25 0x11256f70732215d5915620bf667867de196ac7c79ff926cbff7519ab7ec1316ad864cf5084b66eb86bf4d15b2b5f439a2f47a61d1ff8be34c0f0b22d0c331398a8e3c13386c6d48f224c51e43e7d6a5f0ea8e5156c91cbf191a67a4343a91cfbccc9dc2273ce1e08fc318fec3a0cb79d2624844267abf67c1f270169b524d9e87546c139e0e7706f07187994d070f6cbf6f95f8f9756184c38799f220389aae611d71b73bfad83309d8992956c637e9bf72fed4620f9913af8a4646997dc53ed85cf4367))))))
(br 111
(br 103
(pk 8 28 0x18ca2c1087d961f4dca26335fd7a430b24a3342513fa201da1a7ad127f3584910ff3aef31f04b7c37e83fd4ffb1834cc5a86460936b5ef70cd3e1d5ca8e3c27c5925f7ade3aa1e31b57349f16ac2f468daf5ab2cbb90d4c1e722a3c1cc2f7be9a31ed93216adfaa2eb794412fbb63ff6e1a9b705eed913a5582577b6c6429ff6d61065b9d4b588ccab3f89f8f715b201fcc6f13efe179b732db7bc078f18bb9a4851a1fff7522e9f47becc17d7564ab64882dbe0396ee73233414129b87447843786665170505cd65d6ae0758ba80493e64f82465ce196db573756c97badf74c149448874eafab188762320528b1a2ec97996f924fb2476b3e2e6dc7da3ea7745c05b24f3aa1d696f1e31dccb70a6106e70de0e757f0483302634f8f812336f67)
(br 193
(pk 8 27 0x7369d452327b7304adcef03818bb022dfdbf44a0798588a53cd1633df7e4d833b8bb03a74e683bd1ebec3823617ed7ff4865232096e66c839ded44fffd6ef7adf6c819ddf2255f81de976647cfd8f35864a3414dc1f9b14417ab8a5884ada32c63bb0c5d9c7d02319b9fd6719df639818c94fb61580e3671f33e858098b1d6a14677fd3652620a43a28cf840e538148c33afdc345def164473df4105b909fc2f7a82b7df2d97a7c8f54a196fb8ad0687a3691c4a05d8c1f8731190cdb83b7edb3e41806aca3c13ce3a474460b6f)
(br 203
(br 43
(pk 8 19 0x6db8fb09069eedad796fd3decd0cc1812061a9b4f2d40edf06665ce463fb9c0c28fa05dffe218e8f10d43ca1816398ad0b27b9c5bb3d9a07d0bd92bc19997b9a6c67f707008fff40e78ae5fb5ba2ef4ce15ce5bece6e496685f69dc011aa3bde79288696dfdbc90c46014f99a90ee05ef06dc8577ed36ea0d0f7e8259d6e3e1989e3ee2bfba56f867ee3bb5867fb7e28be8325)
(pk 9 24 0xb73a89f67478ce0c065ae7072dd44d1f789219dbd593d7f1fc5a1446e9dc8677fe28fe5142b29e115fd488a8642b203ab23a055a99ddc1a0d3167118762e39c18c59c86f7093167190494ebb2ac675d95a1612989dedb05394a7a8c12b711c66a9321bd14fc89b62e338d1cd3fa1d689bebb023d07c9764527a170966c85ee62786a436e6bb375b20b838ce7a0cf71154841f7fd07f63b6afde90df7a807ea45739f4979f2d79afd8c8f49f53811fe85dee6c8539f5e21c78095b838564a739b7916cffcebf45bf3f0c8e7466a883117057b8cb6c910e928694fef0af7a29fdedb523f8ee3e09d07490937a08ed93301fe88a1be334c9b9d1a6e2ec6bee3fc780e5d99df8fe191f04864cd047ad81e67c33bf06fec0b09963769fb0a9ba3cb37dc1a5119b1ff828812bc37cc4910479f06856d88e247642bd2243ccc33c91237e3ffba6e4acef1))
(pk 8 24 0x33998e6817d6dba99c1f6d866ce3cb73296dfb12ae9698c243e7d7277051be2ef560b8ba3cf48771982e049be48acdbc0533176b7d307dd2b79bae681643ae6057df7067766b07c67cf8194522b23c9d35cdb433c10cc9be25a0b6d360bab9bab6384a1479f32666b749f203b403ef244b770c904280dd55b55c4a0548f4c11596d0edc8650ca42442bbaeabcbb67c2295b731cc46e28c9881c92ff9b36e2b60215c176cbd166a4f52b61f67fe91fb611bffce00fd73adc0eea23a30d45385065b18c5dcb2cc10731a8ef79dc0415722dd3fcedb067d3106bf8288fddc4c70320cadcfd53751a3def3d7148624cee7355b3bd5c77b7bdc3ef1))))
(br 101
(br 166
(pk 8 27 0x3134c3a5a8d65703c8a8f5264f29c2089409d28e8a1836d46c8d4dc945a9e24c06d732fba69b013f84cb5e7838932798b2768fdaddccb57fca72b3642ef40131e1b730ddb0e7ed48a699936985e8b4ad486c8387db9b093cd59486bdf7813b6589d4a13199451e041204db8acf8a695e5f2cbbf1e277845cf02c2271e2af5b8ba9963c5208050f4719884e26586660173e2b82bb597c3798a69e64d21e2d13d9253a897734d8ee1893aa561ffa8cccbdcc2551048694a22eab5320496aa2a408f3e1f2f85aaf68a913e9429f333098cb61361528ae2d27087a6e95cee8bb7334d9ca53f8a256b73129c351cd370383)
(pk 9 25 0x4a030af2c315f992b4aea54da6e2767756ddb9ce0e187cd4ab79e9d96d9db6a113ba93dcf5641596d59111d6dd4e144c52f9feac9d82b3f9edb96e765bda8cfc88b98275d9159d4ae593cb5cf87fe2d4ebffb752389da209c0875e9146689d39cd378cebb4264d02c3578c8a523f3813aabc573ffc5ce734c4d2b0051727434c28934df084ff532ce19c5f2502b945df15094e5b8509b2d80bb21df38ac1c020a39b1de32ac9a66ac653719c05423b73f52494e9e667a3b33e5d73dfb3fb68cd1cdce4d9e9de4f94e074dd8ea1c91a7500a6b2414665799f099dc2b8740d7e620302bb52d362b969b81e119ddfcc7f09ad50a900cb51a14250957ca2620532b7a949a0940938678425a33e3373fec3368bb384982ed04c0c1c7a5a8d7fdb634db44eb7328b45fc672bcfea40a5211d7e7f5a121bc43f9c64d58758e9b78fde0cc34c3a14e7f7afc1c2b060eb38250c433dfceea4f1ce61ef7bc6143de71a23d6e2b07d139dd494bf316d057ea1a36ffc4a4e39f6f1960e810294534db369bb396e63f3b249f423d30b3a9c1))
(br 91
(br 83
(pk 7 17 0x3fc589f430990fdc7bcc8306a68e6d13ac7914437ac256f18156806e27d4370c5974bdcfec2b793ef782dc8f41cab990db93193eb7a6e7d8b866ee5c935fca315b8a51a4c2b06126c1198560ffe608524b39ee3acad8f25)
(pk 9 26 0xe917cae7b4435d5c89467b7c5ce9774d0ae5bc1b9e6d5bdcfea129762babc74d36fc539202958be458245106c256f1848e56488b22b9dcebe6ce3597c69939af4e78710f44579e4ff82b0b471c2b8f1b24927f3bdcd39151e7a7c59dfcb42b2531ade3ccadd6fc677344ae93fafc91283e6d12d0cb24a904308e4f0d673f98aad87c3a5fc95bd8263129d99877032b2683c95990485614539cc1c60a26446399dcf4ccfef7a930ccc1061525a2b7cf79d96b88be191ebde77030ae9c62f834647d1e07721878cb59efa570e60e734ce67e6198988660832bae90e9fa633bd29da32cd2bb5e53cf0a59da576e8861973d9f08f43ef781929f129bf0956fad19d8c27b3851bba09790d4b7c73d7818ce1fc205b65151edb2f2bbcab51824a733c5f7597a0605b650f8a5a6e197d0e7f04956bbd4661674799ed95bad036e5416cfc418f46ec735fadf0730be239b742b9b3ed374dab40b24cb70e6f4a71181ffcd799e4a9a33b65f112a48238ec9a269e8199ca5d584ea26f7722562f3cf1357c08a6d260ad373a70475783bee47c236bc944dd8783ff10ad8c1f1b5702b7a3994c596adc645a4607478b4c1b8fd))
(br 171
(br 225
(pk 8 28 0x48f53ab1995bcd7d301756703b350ea3cd61bec12de14db7102c71acb310c8106031671cb79d80cb3d5ce20c8ad1638de8f1cc767a1ac523d208e731aae57830ae4a638059efcc7f71d3275bd680d4e1964a855b0117495cd176fcbf2fe879f0643bd58834d67a1d63bdc9c536f06d2898b799c044ed40ce5b669733a527ccb34bbf20ced957afcf4a524dd33c04572fedf19dce8b74e10a76cf51a0394fee14f0ee92decf5700cb7e6940ae970c590396183a10d303711c5f913a2bec35965145961dde39ba413a202b38d321e135f94e07adf6a68b38cedfc13095e8ce137f23c9d9bedb0ce4a0f29094194e31ea31bf18aea75066b1cd37596cdf19cd322cec34a719c8d0b19ed4d17132128ecc477a2c35d5ee710e95fd)
(br 238
(pk 8 24 0x279a8435576d968c64ab7e1308aea51ad5e014580234cade4e3dd97c81cf43e51fc44e8693ecec8e3db52963ba8ea04e6fe33c0e1e37a9481d16fe62a9c6113a94af7981e012e6635bd9ddc6b016ca2c78f4a841d5bd9246a5308cff252cf14af6d4db195a99e0753898f33d478fe13673cc94b99498e5f2aea7129681ceed1138afee1ef7e688109ab69b874adb598cf3b7b3835e9d8e9dbdd43aabc57b8c796129315b0f19fccc4f3773cc4a5f1a09bd1375c63cb3bdcf724c9a52b08c32d1e79a8ef92fba43ae7d5b29012ee3d84ad9291ef59c67a539ac5423398b6cf5c327146247677f18aa3a1fafd0e6237d3d27cebceb55bceafe0a77710348c5a6b7b99e173d901ced853729670e69bf51de2cd3)
(pk 8 29 0xfa7cbfade32c71cd37359d79dee193b0b36a6391876c415c95420a388339d4ec20c26e955c3aadade6370de33d18c0c08d31c33202460704cfe4a037fc3e1d6380f86070d47f538d378c28f5d47afec5176a7f739cec63f40afad39dc0780c13ebce63315f4d3969e829cf84ee5630bd478466423625fbbbc6a1d106a2bdfcf3fa3f830aeae31ffc770b9830a5d988187c53ae755e2cfa7628e14dcfa46174ff577ba3df10df5bd7e62262cd64576494dcc61311aaef12ae7ff967d90f27ae98e645bf9ce76b782b1ce24e739eecd43a629c5a20e89f5528ff91ce702f18d31bd37128f416d40b923b114fe07fd3aad6849b835eae729d84267f5a9918a7f14e470989c6f3238e98d371ffa82b38d)))
(br 191
(pk 8 24 0x9d34db203d37daf57e13928ad1eb5d2a11919ea4daf78d38b039ff45067f44b448e37f57fca44e8b711ff7a8b9e2d93b9a711a2c0e45509de4dc31e9ea67b9ac8e7745d72f7b87af08daf1798b9ff3b09b25d4685a512b1dec930bd5396198afccf73ca25f2bc1a56630fa6efd9fc3519b501e1cd87a9dc18635ad781ed84ebfe8b15e024d08d1eea579ed5d845752be2008ae4e67c49751a0ea2c73c576b2bdd638c1a0af85821d26ae4cf8af7a13bef64ba6dbda03f482b8e35213ac3620949363146eb1e08eb939a4e3e58602511d2686f23179b5065f4b6c8f632d4689aa7e41cfd733b81b1012737456bf73cc61a5cef5368cb28227f8957d905db6e91367)
(pk 9 27 0x36b3ad5c360afca4c41709920bab73ea11ad1e9a70dd4cea235d6c620417c97cc3e8b1ac3f6a3fa2f69a2a43b45b3ee99347caf0d03cbe25509ac87f02cf6d2e74e8061d83761a6b521d9cf4a6fc8e345b6542ff89b77af02e015f5f87c49ad3a44c77339684cda4eda6e915b64d6c45a7a7bda78591e5ad901e525a67dab5e735a619d354ac617d69bfee90987cc7ee1589c0d1ee23d2b991e05922312608eec7ca48fea71588cfdf97ef4ae71c60ae26ce26b1878b564d50ae75e19dacabb3d37118e64e799fc2bfb834cf6be164dcaf011d9fc7b7e33d186a6263b53ab88ab11a1ca239b09fcb9f7ad07dd5c32fa6e12fb84ceaa4a3678bf6764ae5ac671a2ffaed19ebf7a3dece7ab4bbc7f7aea136081169ee4a778e9bfb56ed864ddee26bd14e9ba3c62f54245d683c237b98d6ab8d1ed38f4d301f463dde93845ed4397c043abf70d7191f14f4e27db0348c4e495a9eb89e6321979c7ba4ae77e633e47cd60e89804262b9cf0d362c979ad768b8cc8076aed166f2c928919726d626d4d3191ebf176d8043e1d04d8fec79fc49aa59cc262231cd3719f5e8f07cd)))))))))
(br 165
(br 126
(br 152
(br 114
(pk 8 28 0xb9175dc9a3b488d324b7337512482d71e4fb11762aeba8ff1f1a0df79443150f24429b573719b4c5a3834c7dd49bcf83a1a6f88658fa8eeac93f4ad8239afb4928b528d36526a341d3a68f2b9519459287e694151c77a515c4d6ae0eb9a513b9e8f155c68575cbeaf8adede795b15b7c49e1d3f9a2c2752584fb55c792b7df52974c51a15c763c51615cc51d899f79e5f332dc7651e95df44a2c1a9f1478b597415caaec462330fae5cdbf)
(br 186
(pk 8 27 0x225cd0cb72dcf917cca21d38edae1be753cb9e45f34c5658a71226cd72ccc7b4aae65a9fe75e762114cdb9ab9ae5cb310a31526ee73cc4de79af20a696198ab9753172c276f208cd7455cec9f1bc7d9c4763328b6935df757235b2e8f97cef834e851277ed4f589c41df339a7936ae935ae077be3e0ea49df2ed6ce698f3c4d548edcd4a69fe8e704daadc2827ed469bdee7bd6545bb8aba7cee6b2fae7a1da75af26a34d95168b9a89f099ba7fa8ee5b9c4f6bc778f1ae6e734cefa49a5b51123920b17)
(pk 8 26 0x76189d845f35e69bd65b5ca2ad877be0ac93fe310ccc8a2b67be70cd36e62fee5ef2c5fb139666fab56b891de6c91dc38ef97ebbcb6e8f4662239a3a74d15b34d17051d844aded302f348a521d1f1cb8751cc448eb2c4e945f59a85d1db4549df9f47c72efc4cefa8961f9f52e5d44472f9ccc3bdce330b94146e796fac91239e8cc15175f39c3beff3c2c326ec8d9ef8e9c664d422e7bd771f415cb45d5b1a6e79dd7e277be05b5e71176f765c532eb9f4cd473e41105b9c58ba3a7a1e697c3c8ae4e3529357e11c48e2e5ee6a66f9879cfd4b666a766f3144e99be72f862e64d5ef527a75e62d187b2a8c8f3bde67f888e4126b5e7fb2b37c23f4f78deb5a3b24cab90a68ad4a45fc91e4d647d976fd121f7d3cf8644d6fa8495ba8e07655a1bf9d1e06d7c5ed)))
(br 112
(pk 7 28 0x36b3a2ecd476137fdd59356b9ef5f5c662e194ff40dce331e4a20dfce137d39d88edb980d446782033bc1f035cfa70bb82a673c5f3b07d9a93524479dbd45304cde5f75bf3e8f3b65c8bb8bda512e7be6ade9db624770c2442b1d899bcc6e7b64dcf6917fa1e6b63733b873e37e559b22b02d4742dcf244fb6bfbce2ed977af6709f4555c0eb71cd7f120ae2c19c5dcdb6dc9)
(br 177
(br 192
(pk 8 26 0x573adeeca71ccbc8e7c2f7cc0c2de698d247bf239be6ad972f42b8f35cc53bcc936bc7c6edac8beaf36c761d2f915927bc2ab6fb04161896085f737e5ef1e4905123b56c2b8e41f36e60a5062cfaa4adb458d7424f3489578f23b72cefae77c4654e85c07f30ae3cb249a29c4676a08f8ce3269228b1d9dd72130ff99cdd72e8f11daf9ac845cd4a4ba099d94e8925c3d346b3f16beed83668b8cf7e270d36fc751da27ccbae69209fe72d8a0513186379dd89669b6eb947dee6059e6af229d5b6b4db5cbabdf0b36dab32c59b9bb9cdc117f9d7e60836be847359dd57edb07cd7e6bcd7e20b8a539f6cae0a3382def19e2cb960ad19d24b91303a5)
(br 92
(pk 7 18 0x7423bdfd43b5d1da95c6f2fb9675236bcd65124d1a8b735ae0dcd4a35c84c6f08afd41c10de44a4489c253b2a8ddc670779cb46997d0b79bdef43bb39e622dcda741413c11edc87acebb04a84af05daf059943bd431e6d1c677d823677f8f5b999a918d31a44d19719e8c3d16f89f6a1adfd)
(br 212
(pk 8 20 0x7fc7142e22ef5cf67309de8afd47185eacd29cd4faea27491c5c6a6fd6d423d338e60c4d7d5db9c06af618901ebca70ebb9e8da84e99cb8f25b7941a39c749a2e7cb0528eaf346ef6e6676bb280fe8cf16617d7a52b5f6d5794cedb335d3a247a8ffc8e8b0c7351be15c63cb30ae724140adb33c5cb975bf325f41418177d5cb147d7b5b35ce757893cb890cff5d5b6f7ab64881a2d868e7d1bf05ab)
(pk 9 23 0x14ae496f737d3e918a571360866fbc113ca2479898d33b1a5f5d3825b8e373c12b875778d7fbde73da74cfaff0430c33b9c90469878f2f7e6f861e1d89917d3a482d71132bcc9a5fb9045cd0dc917c1db9db08c23c2f7a840ecac973d6a668268bb6e160f474c2468ba256a52ad22c7a462661e29827fb4e99a1a7ef30f03fdd11ef78830cf9d98af37bcf78328f719ed6cee04448b3898735a77ed57233d9ae28f573779f77307635ae5d5fbe2e68f2bbca04df633e51bc463c94f50af3b8e66752936564f463f4135a2efbc3cc5db9b59373529dc9f2d42defa1373d78f4c9cb827d3c49b1208de96e136703985223044f9c34c0e7660e517f6c13f78a6e45ce5c90a40e11c257988f3d40d1dae48c276a1a6c3b98ff5cebe887372ceec10def5476bd6e67060e8ff5f17c29749a8b7041af7b96ee26a0c0a3bc91e21dae35296a8f976cea3fc8c9aee633ba95f12310744c0de8efae0886971f56d9fff557c3))))
(pk 9 27 0x324a611e08cdcb6da8e24766a51ffe559725d9b6be4e3123973658cc7372ca65cf51d3a9729d6c319c8bf7c46cac168958c4cb920cee13d4c9d0366fbdeee23734baa13fd7211c7bcb738ca674e0d120edcf2fa942ef94dcd1db10ef44535cb47044f73ab6e5c5c7ad3aa39ddd4b7b60477bf96c151cadb9b72531da2e72f6f9134e973cb25c3cd64d446db1d874f829bc313cc8837a7bbbde73f14f7f517f9104a2822ad8eea38339fb93132573cd00f97a74e6a4101b29dd9c5c88e3e3b047b0cb9e2992be32eda6c3866ff23cb5c9efc129a2e378663ced8ab6739162609cb12da2e563af2d14531bddc22e6f2cb1167194aea4c37fbd9beee7f8ce8ae45a20ee094e609db9cc1b934eed84e8de7722957cb2e4a6460f1a17c4e3cb5c8def31878f219d96677bda3d78659603a6f774b87969a984b6608894e23753a9d72a9492c8fcb5cb4eb4476db8713))))
(br 114
(br 154
(pk 9 26 0x2e6373dfdc372255cc8b77f2df239ac6b8a2b1bdb61e42e5f4799b699d16bb4dc56213b6de96b840cde643314c66b5abf6346fadb698b6c66ec3caae7a7f3156efcbf1fe64074a7af303f8c628f73c7fc39d9f46f573596e18b26b43922c91fdcf9f10aef8fea4331361289ac6b9e0d32191d85c511ded8175f3cd8837c6310ce5bf7d9570dbba3bfa3d92c21be870e89151d0e66bf1932869d8a0bf83fb51ec9a1d7e321be1d0e306f0c460fa89c515cda17f304a65ac1d19ed8da4f78a3c665d359f6db036d35fb107ca26e651489c33591891128e9573ef2938e1938cb61e330cb63890331a912aec48963037d18fec2b9943b48af8c5f42e44ab6a2526637e2d30d171e53344b73db4d40cd447979874cfa187c4370d854bf434c13b70880bc22b3ede31441d765268a7fecb17f865b8d0c749f39910de8277e43b153)
(br 112
(pk 9 28 0x2d15aee1c20afdb4793d2acfe5dd1c9117fe3f5a2873e8f8cf13715b28b247e453a7d7d9767f323ef73b70acab3d64c64695b9aacffcb72acbfcb25f84c44f91d844869f1176e5a495f8c3d71989fc113fbd51dff738acfb4d47fc9cf173b7314e934494d49f2dfe4d2318752251dfc1c7121797c6dcb7098cbe3760e378c328a505f149326b778d164ea5070947db78718d1dcf18f34fe3c832ba67c7973cd66f268b7fabe2c845e345c17135bfab809c3fd3fb249f6e63230dcee1874891145d162c9dcc137923720f3b673c9160974cfb6915dcf486b945c43d8a7fd706f313187fe9f4c86443fe9b3e6a503a2d746356c774d3eedd725646f862bffd3972fe3ba2e9121d5b5f9ffe25f21825196d31b71d89fbc2941c5f608cd91d718ec3f6e7ad791434cbfce7de79821f244263a707c9d0cb161c8773a18f43a7d84155c7978c7b82e739d14448b157837e51d7e335647ae72ad7e1a87c3ce084ffe2fc5cc645d89cf08b26892ac3a7a871dae4c6332884f6e5953)
(br 98
(pk 9 30 0x3bdb1a1f36f5ca26d15dd58268b3333e6db136d7c689da197431b697f87928b8c3c893ef045d93535b9ec93bd6d170ae2b58667cbe625d048ed13fb13a453ff0d5cc124d5190db6511463b62b6e1cd6c1391438f81a2e43e7196ecf856c4c94c6c13173c9adb0d45daeee095dc7662d737878bf8fff1522aedbb7358efaffb35f7321e2c453584d6a19b854a05b5c864611af8c8e7d83bc35181a2eba67cbe7379e7708f38dfb3cc4ce7b868737965b10c3f05b99cd8b6dae7680e8b3bb65f2ab944469a86b6d84856d1518576e6fb12a2d5770c266d4d461257c94b6dfb28c497c4d42e44918f9d15da288fd03e7711fd05cfb1755cc4766bed9b7c88fe225be08174500f5c2423282fec278b04a0a798424b40e247f048f267add564b47f771290d840e940f928a76b9e6ba44d6db13e12bbf9818b44cc582432fbec3ec12344659f78467745df9cf0244dbf77db988f056e1f122117cbbe34c9e6b0f97d16dcd4a8708a56aba2c778c327a1cab27d4634d0cadfd73ddc4e8953)
(br 175
(pk 9 29 0x129f3f4fffd4969bef3a489342bb73088a74cb6f78417d9f4c983ae7d24e571f1f799a27e2594f8b0512fbb612b6c743e395ef19657a3014fee77bc66516d93e1d126bf60a4c4a839961ffe2dabf5dacd27b5ea489065e5fd8fa4f86b6ef7b0a9469bc64d056522b5c8c37b043ed5bf898894beccb11bf64384fd2831256c76a39228721c8c9c7f08cfff5fb5fe5149961dfbdb5a3f8ed7ef18c152adbec12f79b4faff6e1feb6911fca42b83be629d28b24d6c13ba8e67c791f7e3c8a1f5c5afd51ceef185714e9223ca1c14173332ab6bf7bde3248575044f9967d0d311dafdef5b9bc45c7633f8b32f2b812f99bc9ab7505b4ff127d0cb44fec7f3de35829f185effa4793174b91dd35c890e2396eca7762acb2ef45321d0ca1cef8256e822ad849cc47d89cece47268b829ef08fd2ef1a6353)
(pk 9 30 0x2573ceef32f87908ca6e457204fe88cec6f174f2d704dafb6648b387ae235b9aca2eadb2d290e9a7239336ff619283e6436126879d7bb3f64d5104c92be61144ecb7231e4be4ad612b1079ad8cc4656dacc6fc0cf99e676d6630cb1a13adcc47b46b11b7331b04e69982e5f177f63ca2ca614047a315de70ebb51cc9dca2ad9e7cf055051679fc5933ecc12545cd7db2697c234310cbe8bbf14d891237de0e9f6271599f1e5ef26a5345cee44df8c8a532237bdf2ef895124d136fc6b2764d198cbfda629122e15cee0e3448457e4d5fc2731077f4a22378ce7e24f8915841c6892ac796e794db171bd7e449f6dbf782e11aff998d823eed1dbde7f4d184c5177bd6ed6d13fbe5fb03863f5fb2531d28d631bc7b6913de11f9eb83fdb917c23bfa1fc9c9b1243848fe6252fb3edc9127da2e513f98bf6145582e3b159fe4f8177dafdfb11ad5465bc5dc5a509d0d5e37c41cc2fa7d914a49f7c45d7f11eb8e9474397c4e844c5462b119acfe9aad)))))
(br 112
(pk 6 23 0x29996089b732d3165b4f4db70c1a8ca3a19a593ce1a7ae8ae4da698d3130e29eb944fb122304ad4ed12fbe2628c8deab2dbf7811897fccf0981adc9a8cfd)
(br 120
(pk 9 25 0x1dce71a2b5c667dcf26b967743bceb61bee1a8df614311a1bdfca77a75181cee51890e866f55640d30d52ba936718f7d38f49d31f0cfea3069fc7ce1dc612d8350b8769d16efe7d8accf9ab69d7e1e6d87345684b66b51ee4870ef1a1467e8341ae1a1c3ec7cd339e8c287728a4ad9990e2441abfb4105fc0aa47dda3efb1f468fbdccd6ba2e87ca2abb87c51719ccc542e72318b3e3f9e4317dfec7df8c6123321acd30b8c5cb73b44f4ca6fbf1f6071599f39f79f0cc6539fefd8f6fc64c213d5f284e493ecf3c233cf13d40d36dcb86294369d15837f66bfae447951dce0d33ae06a2546a4cc64d73d4772d0e6b2ff384851e88795f948e68653b2a8eee63757d050f2b8caf5ba2ea326ae5e63b3112db9e3d26a935c825af6c9243a07315bc38ee3e1e4be0903b2a16e7b86a4d7187572491d87f9153)
(br 96
(br 84
(pk 6 22 0x3898aca8e732308fd3edb6bf18998dd7f29d778d63192b732934c8770d7ecf8778cd77967a8cf95846c208b6cfea3847b45663f57e1db93aa6a6dbbb5d16c1)
(br 110
(pk 7 23 0x19bfbe24d2fafddf734a2a3c3974c45607dba9c68b0fe144afd97c657ee69749af89ad47e721d9f28c9c6e70894547459d59f4488d92329a9dcd7a8f725c9723f8273eb817118c99102e236ac51ad972c173ccfe6a51d5e773abfb91315de2b6dfd)
(br 154
(pk 9 23 0x5d17ebfc33187489db56c5f12d82b699289e59b58b9e13b72323f39bc5f0d3e5ae51632dafe3f974ec42edc6987cfb386c5073e1a928cd6223f9bfe96e3edcefe9a8fe62bf3ec76328a13e249a83a0aa3b0dde4e7bbce7989bc7f0cc2a8e3bc9823a84e733a3149ab7cea3c58665de625147d84cd7f4c565ce3b28ff422a55182e5bbed9122544199e5e67d86792690fae5f4cf3144eec99a862fdad8ecd30adf38f3cb66f9444e73afbcc32d6fadb0cd88c35cf0dac355097c8aa56bc69b2585466d1d3113f9ca4323999971b2219898f26befc8e1c2acfefb0ecae639944e312c4da46e78fee7fe8c7867387d8fd6c6a1d9cec44c136b36ed912c639f8955c910fa2d77bab73c8a09fd78cc80e9a8f2798d31cdcf318ad84d26b78c648a3c8a7234497461989983e3373d6e621d050b8c4fb3f9351cc62175f1a21886796121f9efa5d33e398ec3e63039a906db919996222708e8c232b0e669836ef36c69838d71670f9cc835f476450fb9e63a390ec55b53)
(pk 7 28 0x232fb86b9268ec77944c5cf0c553c114cd65d22a849a30f78cfb5306f3afc629e59c6b8cc8bf4716414234306b48f8d61bcb21c3474e1b6b446724e6bf82cd18c94415c32186bb8331a43b08edce7751a9a2c37dc334c73a1bf61d21d471f70db76c2514d723b722622b51d163e7f1fc6fd))))
(br 166
(pk 6 24 0x19f2f8d31293514e9ca96da740e3bdb5f615928b98a57072fa8c9a99ee2ad0aedcf7894694c640fa98737aa708bda2245871e9f6f4ed273f6c34ca615dd72062375)
(br 180
(pk 7 22 0x4949f1dd993d14df60fa2946e25f94624bfc13c69a83e7b6e03fe6a634b4adfb12b69fd0e32a32b60844d39463bf44d7379130b2aee1f8c53a2b37c154707c68f693225a46bd4cfb34c531a717ef10cfb77cd12cb6435fb6b8cc9aa256efc3cd2256d3fa1c7487db03)
(pk 9 32 0x9a9f6b71de0c3e4309b4e844fea31d96b2464063794edb0f97ed93f998c8eccd4440b9f6bf310f80f6c6476b4ce1b183a3ba4fa8ad9bcdd73512c8ef31ebed49b24e58eb37ccf0f8ec66c309aed4522433db72da40c535067db239feb7db19099fd924529c77e9c526e1f53487c22a4764733c86cdf3d5d1743a4533c67471a64488a14763205da4618fab9643b922c6785c12dcc6c179b9667fbc31c11e59232e283e496b099fd76509df3d359c625d58fe0f85f3311af35f78fe6981474be21b2464fb3308d35074f302b155f35226b6e795b3d1d8f869e472e58c8564c8ba191f7ecc48c34d1c1446663ecb727ab25da1853f3e434d43dcd5ef7157650b10f8298c69914657fa9d4642e1190c566321e6412f21abce9ab55960b44d1057fcd5a2cc3d93096dc32ad7634e2e3ed48e63609b9dba8e331a6623b19db1a3fa1c7bb632d1225146b690f43e1b0e4577c566603a38d3028ea8cb4240591ff7993d0ebf60443e35fc8607ae0c97c2bbcc76591def4ecdf66ab9d70d91cff268443a33069bc4e21ed9d40e69834cd689088de35245f1f315f90e1fc145c1a154753e7))))))))
(br 180
(br 166
(br 114
(br 120
(pk 7 19 0x5c6c8fb4c6e79ade9c265244fec3e29bf050f6fc9a0a52c27da9b8a5181e67cd12559abf19ad78ad0b0f985686b6eca10b7a03db84c664a1bf696f932914a982c39957e7d9df255f3099)
(br 111
(pk 7 18 0x1907c9472df7cd6c44dfd97687ad827efb182dd96bf626e1139efa335c27428ca3edc320e5dfc9ef49308ef526474d4f7834d84df32bdd3035044e3e1ef7682503d8bf7570a45b3cc6f1f3cdb24a3263bf)
(br 210
(pk 7 18 0x7bc1ffdb0ba67b71f4f5cf7c5c7f8fab673d2099a8ae0b97cf34d1921ce1e17bdaeae63217683e5f1f75b253dd5b51045106edcf3d6b9989e3d250aea5294177e39e20afeae6b8da0f0fb15e9c66bf1bc265f26a325113aae498f)
(br 255
(pk 9 22 0x5f991f7c8576b920ac370d1e104f89bc99f7ec2b95e6c3c5aba618b49f68134feac09b5aff9f09465346bed6310f7e68a1cffda45db514fda6aae271ac945b1e326d082fdb5c618944f32d78b63c0fdfdf16afccc02c3dd84cc6fd8c8fbbf4333ead98e1dae62196438ae1a0cb4d13d0ff8783bd59669cb6babf38789ebfba71b7e257afccfbf62536c7f0c7d9389e6557d921c594c67efd760e625fb2d367d9350991e9b517ec6214a435ae13eb64a0516b13fcf3f791ecf98c9a27da26bb99366739d09bf88f934db2ea33e31e27ad05bcae08245a7a5d1ef4510b45bf8b5e9716c7b5f8643afc6ba7bc4be1a0afd948e9763373e329ba51bada15c20abc4dab85bb4db0ea385719b9f1d94462bed798c6b2555cc30bec6d793f591797eccf935df18b18cafdb4f35d874344e78f4c0eb1b9d2ecc6e318aed9d0c63c3a85d19944fbb4d85705138f8a60ad62784ea54798c77b735a321a53294dfbd570edef290d059703644623efe2fdb5c9a632ec57cd9f615dae67c9bb45dab95b312885773e6d635f9ba67f8614e6cc865361356cc7d58c71e0b)
(br 57
(pk 7 18 0x2d16ab60ff98a705ef1f6c76b9f8719278fb5f35c74da1773e7bd74e2bab7cf7b89bb2c4c43b3f7e25c65b1976bfab8a53e30e4d53631f3168afb4634302e64e9316e65a8bbf17eae2d886f314b1b5fab18a6321c7c76e9369bca49a8b589744d57db98cbf69a3d2193c9abf6520a7d8c8184f43c2dd)
(br 30
(pk 7 20 0x1fdb765147d962718816cb5e4caf1067efc1076ddb5ca28f87148e9e77d6928b4d67ed3fab15e623b0d26be2eac4a2796bec4e89c0f645a0f8380b36533ed2e8a12f5603a881b3a47d5c29441bb0d47b5c9a9f6864d92594bcaaea3479923c7de4db4d5b648a9b523dba2d6886da2b756253bc4f2e62799a2acdb89d6e6bb55c6692593a304edbfec3445327146a5207ef)
(br 21
(pk 9 22 0x28226832ead344ade49bd2b89a2b86769e96ca0a483b22a4b5c3fef0d5df7c496b2198b9f6d26babf883e2c3256319893b46420867ab35cddbb0cb15786b18abcc6c105198ec3fdf504861287b65f3c3e43edf32e30c7df6d31f8ed30296b5c573cd826b0d319730c4b9875716865b4c3696cc493ee197eda575f9741076a2e6b73c349b4bdf358fbdabb19a2d1f18993e28a27a498476533643cb8da87f8bcc76f4d93e2b63c0f86a93da42dae945a25f729414571fe627cc3a1615c15cf1da69d254ef997c3465ae86ab9e6da62e7cd645a785719b2ba6fc5b0c4a0ed5aba76bc9e0f929352c3f72dd8c6557272fc45ef94c6983e4d73e5a9e43ed1693df6d92fc9bdae97566338788b1e26fcc4e5b6e3ceecc633310ffb9e69a916c12e8eddf0d596624f97137df319351e16db52e27d755d4df)
(br 12
(pk 8 18 0x7b8c75b8705c53d212af94dae62fd88b2ec9d7be1c6bdcc76ab8b7a4c6fc1347c5cad9aee91ee891f7791c35170b999a62f7da5f0f2796bfedcc43f4eb82099a03a98b62e1a8a03ed875f94bde479ea1f5c63eaca6512fff65f0d2fc9ec4b2d7e4bc332381ca20c0735df252ffbab21ad7b9e6bb7bd2f0e4d93d4c32d8822df76c86c58c418fb138269e4d434dbc3a3c4f8b396cac4f06977a18f3dac1e27a3c0c6999)
(br 3
(pk 8 19 0x1fb6b73e956b143b5f4c7faf8a6b635b3e27f98ff1fda3deb63c6b31250ffda6266799ad570ae106fc2cbc14f02adef8621f6beac4f26d96ecb4fb2ef5dcf431ebde971a5dafdd5b9f73cc467ee16b58d77e73fee7bed30975cf73317e9eb0c66f77889abf430941075f9e0fb9f2684af7624ddf90fde70c0f1a27a6c9a8f55d8546b0c66efb9e1586bef324df0c5d36d3da7c6fcbe4d44a316bc78bfd59df788cfd5c0cb1fa51690d345bee2763)
(br 264
(pk 7 19 0x6d36b828c8ff53037b8f84dcf10e3e27992fb6bdfccb7bf0b516cb0683cbf8752b4074d56e334a61a4d6bf9b2b8a7ee43edb05e8da30c4127cb8cf9ec789ea30957ef945e881acb159b2b4bf97219767d99f56f690fee0a53ef136ae13c7d1ef74bb1)
(br 69
(pk 7 19 0x185fb3df8a1c3ed70ae188b69a2dd1136df21c5af55e5db3e27da0d7ecc49b7bd58675709b3664b34b55731196d8f16e0eca3b31bf1b75cc4651eadafdf62d13a4832cc65b899749accb7ec3e3b2eefc615a06abe5329925)
(pk 9 28 0x13188458bad22fa2db03d82e79ffb429318bdf965a16be1eed45988d1d89fd5a1c77df60751b2928a0ae331a9d322d16ed35c788b451e80ede568a474d58de74464a664143a3c9ab28d30351a1aae0cd6fb8af1adb7cdd2056b82ee7c4a7ec7d689c1f630c99b9e45d880f73e3331b9fd5aae21a68686457d39d016e8225241071ab753ad719867ee630c8d21c6584a4eab8c534105e2e7dde468df886638773c346bfd8f3bbcb699281591c8bb45aef9accf6d8f06bbbca79918c2d8c57187c35d305dae7dd5bf6250d63e645a2bd06e74872e31bcb2de7c3da2cbdabe0832e2df72cb3beb495d59b63e01e162db2dac07867ea761c69fece7dae632e305da1f7566df72fed31680f7603bd1d9341054a18872493a8b4b8186a858acd2a3b9d1ec789e647da43518ac698f63c136bd13ab70c6e4c2748a8f5f9f63bcdd158956925af10e4ea790e5abe9b5f9affbbe1e439732de564456dd116e49612f8defdb450b5ded33d15aae9b26d189e669494664256bf564793c8a3bde20fafdb5f252865b9b9dda6fdc26894d6f73168ad1734782948cd0dc98b46a07ef))))))))))))
(br 110
(pk 6 27 0x23deb9e62fda3cfb7997c9ef50e110accd7e29da3febf8bba70795ba3887e9c3500fab990739bd3a47dc63dcdf2b7b64b8a41e3a19044c3ca1934cb769)
(br 146
(pk 7 23 0x44cda24af1998d5b5c667afd4ec20719e698cf0faff5e3d08a2fdc5395e8b5f2b61a7cf31fd9ef6ba2c0ef76be163db52b438b707e85ee5394b8a6c34d3cb7890d3fd99c773ab5ca3d2799c6a770dee3dd143a8e895aa199489d902def2537d4145cce94fff)
(br 120
(pk 6 21 0x1df5f8390d49bf65f64f8603e89c3d743855cb83cbfab90b217c32531ca30795912efb0b6889ae63f0c6bd65291905)
(br 96
(pk 5 19 0x6dad55ed9ab6e6bf9773c64a22e6c131228ad6ed11d9a512c7)
(br 72
(pk 6 21 0x1ab625169b2910ba4d356116b5627278ef7a52b877e6fb4e9148b6919beb4d32b6e1ed81c3519)
(br 158
(pk 4 6 0x10eb7a315a2dff53834d319)
(br 60
(pk 7 29 0x14e2b559baf75b8e6db16c2d769b52633465b01d5639cb8b98ef349c469beb52e9b27442e2ecdf4da5d147da16f722b6d130e36b5d7e57bed367142dab1a48ad9218940f02c0e5f1a4b8ac9707a6c62d2877bf3dea8d1ed3a22a3ce2521a6929da75b64d56e878b19)
(pk 9 32 0x45bdc9ef4a536fd93539b04927db38dc505d0acb7361896bc3dd721a95af3de2ccf5384f7b9351c8fb8c4f44fa7224a54a5f94cdb8917a74c21aa39ab5c6ce369d03cc8b276e6b9a61a81c448f789252b6a72254b9e139a612869f0df635685838539c69abd519b60789d21b1c63c4889fe0e83a8c5cf5dc528e6d1e4dba5ef16b41ff0eadb04c50b4ddb989d1499cd93c73bc6229387aea719a2936bbde5f6e65b8e7304cd335c9d21d120e42c6fabbd1689d4489308a6ea39ff7e2d2e60889e0f8b0d3458463e5c34cc815bbf129b45892e25db56f43dda78b1d84dd42d465ffa797191e8385a058ecf53716433ed12789ba718f3d39a64de9d13cd3ab737c10f892b38bf66ac4ad79f6a38d3039ef4369d190d46885c4a8ee781d362987356321a9c469fb92e0d6ac56c882b896bdee334e245a9d4771536644353560747c5c5b6e2d3bd14279f2e2f5ee3bc3bc19dba17c33221d51cd59fef77148a8b08a6d686a246981da41151f2e5f8b3126a679c49ebf21bf653894fb448d5869addb06db8c9a5a7)))))))))
(br 158
(br 192
(pk 6 21 0x5c72f41970773e1a914b7b146f36bc4c4788e916865bfbb392f4632ed99cd31925d4e6644dc96efdb058e4bb3a9ad5ef)
(br 172
(pk 7 22 0x1498b9aae71d92cb537c8affa2d73ab71ef7193d9c2f95e4dc35334ef19ab0ce3ec7288e669d95ee9b3886f53a933c689099f6e191573a4f34f46b7b68881f6732712a3389136e35e522597dc2e32b38319fde07dee1e4ccff44bfee1a9e4714d13b6b5)
(pk 9 37 0x53cbed8d30336c19f0c4aefaaf6db982eb4264bfa733ea4cc573e34c1143228a0866a0f9a45571399f26f5d2f12199bc89fd8791954bb634d4999f73eab13866ff6f25d340882e15c4e664d79af84a0eade784499a2fbb39b69c633d9633da912e1b592e339994eca0634db6f735c583326a243ae411d311614ba289d35a8d6e1ab9e4e3037bf047f7bad4b4d6a3621a78eb90b8c44cd6a5a93d129b4373dcb0e934d667db6a60de0b35b698ef0d437e53ec97b73062e51c68e6622d4b56e4dc48bbfb674588a0b0959046f7f5194e2d0d0ff2e2233a5cef78ca2c1f7812c4a6d4a0ef9225f6c244ebb2938c8911458e6538cfb9a8f6c074bb28309efb13fae698b76728874663986a936503ace7a742e5c5d8b1914bad19947c11f795144922bc622db877e529d718a3a5d1469aff0f2241877da90b2b6ce453146f7bb28ac2269d9608b05ab0698dc7194cfc7356058a778c69b5ecad9225fb5a8d4ff2acac2bff857ee9745b6cd667531f09f1a76e0e6a64da240e5f2f230f288163efd956b72b31e2e1335ade5a7f32cbb05c30314f6def71)))
(br 146
(pk 7 30 0x18da94ef189f76ade39f113a949ae5b3e34dd3714fb4d9ade65d0115215fa71effc63b2f738e3b456a3e6703813a1e596cacce5bdaa92cbff9ac778bb07838c435896e77e51c228597cbab75cb446999e2c158e1e1de9b8e55b44996da66b165df5a81ee1eb8537e6f8b81bf7e86db73d950e3233)
(br 120
(pk 5 24 0x31e5cf4266ac5972da25397de31ad3a51319acfb03c5c8bdf92f6f295ca8e2519)
(br 172
(pk 5 16 0x16f03eded7596111bc8a2b78c0b1a60b935672dec61ac7)
(br 134
(pk 8 27 0x9b68c488935d9f691469adc77861a3c9f2e5b8aefc67d135eae6ac4b171e9e65d1775c6f42cab2286ad151d73173fcc76095685b443551a8e378f8897c19fae1ce248ab71b5ecb8d30d62e4bafda75932270547059ab0cf17d16245da72248bb17135db43ea38d3478194e455bc58f422c703d44d74bed92ed16d8711e3e588d5adcc3dc337a8e4578dfb29c69a3d8fafb5721a6971f4d83b7f172e4c10792982ada6c0f51518458df7997d7e518bbdf6cff5ae7803d8f8238b15c6225e9c5368f5c6f1914743551d5726e2c69c5d0edb630d)
(pk 9 28 0x10ec6bf23c25bf3597dcf03dc31a8b02c698441b9a9349e70cde6bdbcd71f51819ffb5d59443a094a6de34d76b72659b237c35b4ccc338765089d75c8ed7e8fb7895499fe1ac62fedd356738ed829f6d7e5799c2ba2cc53597dc509826715d1bd854a7497d729b4d2276dbcc4345278e03c3bd6869c2d9ce8d73897cc557c70fb20835ab13af4ce04f1cde39041c22768d03f862e81f7e1be8e337c1ebfdb1b7c503c780f8b8b837ae81e5a6eac170de3ec76d35ba4be45d34c4da071ae7e080f01fae455041337b698ed7319ff6197f161e6a74be8f310d3306f33dcb9f0cb1de1bfa56f3fdd597db4c9ad7638685fa93110f1a4d5ae34de818b99fe8f22b299d73b45f870d3512c3078368e6399b9eff2e2fc27bd6094548e5a539ab6bc5cd7e181d4614dfdc8b9a2c67a38bf6dc72f97ec48bf0db4dd586a24deca639ab5f8196a2cef2e4bad730f19d171e5c9af170d1f1e98e5b1703187b86e781d951ea3a2cceab06a2973ad733972b)))))))
(br 171
(br 126
(br 158
(pk 8 35 0x5bf0b6cc4060c91248c32f245118754731b9f3ec173ffa8163141e03e71b76f31987059ca273b17b8e907130e224f2e2316d4ca069e3147c87e78d79221c077ca2e84ceefb6c870674d5fb416eae2d711c53d7c4f8a9dc99cf76be52f4e62e389e74ccec394e983de674d6ac552989c4b78928ba4171a6382de9e53adaa95c8916b66b23a4ffda11231d3859c175966d2ed5f12750784674eb6c751cdb71b9f0eb6cc3cc911a788a43e503868199d4b167128ec7e867fa2c9cf0e17927444e20927c458b39b94f7a304ec4beccae7b2c874496be83c4fbdc163fce7e1c75875f21d9cfa3a890f93e0c1d13e1a0f62739127da854aef838e665c28b7bc9ce673eda77fc6744ad069961ecb22c164f9de15bea89e7375ff7d65b51149b078efe27db62353)
(br 151
(pk 7 22 0x6e931915b78e078afe9a38c905cf1da3db5161a0f86ba50ee78ece1f2d46079feefa2db5fcc4f5699cff1e937ca4dbe98f6ec07a7512749476762278d19f38c50d6d8e6998ee7f98348967232e33173d473cdacec7a6718f879202cada8fcd1d988de438d3581a85d593ce3162d1798b386c4e23fc16ce31bc766b63b6c1e339240c699fca58b8ffa53)
(br 109
(pk 8 25 0x77c314684c6f3d2d449febf31bd2d3eccf1cc46891123524f3e93e3845b4211a86d41870ea168e5fa15c77b44904f69c49e51375926365e59426377f04133153328edd2bf31db3ab040f298ec34c6792c3069e7922bcc6e338a846397e8c7b67f871c9063d0794f1cb0d82098af5a4f38e3a8e7f80dcb8b05703db3199d86de5d38b9ae92659208755b08e69c3e3cdbcc7061bf6ba66351cff0d3db3394cc4353e798cf597f5cb756504f7b92a3a2dd4e6623eb383c3bdfe4f889ff8e67a0e6dbf1fe799ccd313d944f65fab76133c18cf5718ec2bff3506de5968903d7e2b8348730c9c6d11db1c9fa1068f7e861f5713e8ecbae6938c1a37d718572d5fade4f81e09b57f)
(br 179
(pk 8 26 0x1d594a295ecb38bbef45b9c609e9d0746f3fcfecea3db59bed2baae06673688d7eeace2b518655b37e8e05db4697eb2dee630311c5fd7393e2ca1dcb6089fefba5fe72e8e16dce73e6180e79f2c74a27d37a3cba628e3cf1fed672cb5a550ed16bcf82f572cbc17566c3c2dbcd42629e6911870e2ddfc61e135aa1ce2f9338d36511b04a25305c6817039e443bec7b9f06f8324471f70d8b21db5f58c8744edf5)
(pk 9 33 0x67324761dbdd14bbf40b3fe49fee91a6abafb96a133c9ac388ae21a7df03c710701e247fb56d8d26f7e7d066dc794d827d01e439cecec8e7dbf9b6246827d15fc44f7739fce22ca3e2c7f066d64b963caaf6a45ba6fc22b9dcf6cb2667bead59206fe8f5c7659f3c516abe0d07c273adea7c5d4338d224b51303ea0e8b60a3d92996449b5923db538b05b6892241c6afc6f83e5f69d03c9f1671c438b57fa85d3f4fb925bb4e2b2c138f2241aaec6016264383479156b6f3be715284133a2cea26a129cc6db3ecd601b0839b2fe6284c172988c76fa34cface6363bfd3c114dc3e37b966360bab9da2e18633e79d826ec397c4121fab59622fb94e164e38e73da8fe9edb359d41cfb22db20729d5f2912fbf625d2ff0b67db9ae780efcd67d3b19c4ca71bcd58376b9ca67a3ff6c7f5f65073ec780ec6c10ff136f63b24ea0cdc27f1aa3b50af8969ca129d1eb517ff)))))
(br 114
(br 120
(pk 8 26 0x3284c088698d16d1dfc761878f468347c767fc390e6f04a3b876b3a5cfab6113ed96fc7ac221dadcf15bbe4a3c7298918fe0d875f047293fc76621acedb525df19068e7f0d692347a221284c1d7dafdba6d2707fd2aeba70d6ca1a116bb0a27e91988b27f0df31a6e656f03c5fcd65120735ba46b2547195c637ade231f55d0e2de231fc22f9e4c4b7e99e637be87d685fac21d51868caec92a527cf13d1599ef19fe2b6fb34dce196b14df98513f2190706bcafa64ff57309f6be78cfb3f8ff12ab9e8757f6fea53)
(br 111
(br 103
(pk 7 18 0x24856223523db89234f96740c62f56fa8c63a227f5cffb5cf40c353c12029fd241ceb5708c3eea7d819e8ec9fb7849b704b644624c2d464f99d39c19d58cf74deae72de53275310cfd29e1)
(pk 9 26 0x3083e7a4af74d8c9b2ba4913a7a913c3c1fca512820dfc25e903e4a6f094663c7fd7095d5ae6281b6988cba3783e6724e69d91ec4245fcf26d8ff41317dbff335cfe3f8534b294c3bfac901dd95f85be9d6c640edbc1456cac97db8cf101cddd4c475e92e8de09159a50e171df5d60adec90b63c8de870eab7cfd5c050283299e8ed7621ccfd0cf53a7921b57315f93ce6f99a51ed626ee936cea6475520e91118f7ef981988def96bed3e8d61448f3e122ffdb1d522a21287eb674f04f47602f5c90d2d64df1af5c7f12bdcc414ad9863b0906b63e19bb1f7b487052dc6947db1bcf40c769139f128a52292248de8f12937fcc3a6fe1ffe7b7e81afe9b749ac280cffa5735e3df235d5c52d9af66814ff6189be06fd63cd0d2140c92e7ca6791d5b652bb6f318d26dbfa8c0c566230c6926b76122fee9837a4d6b7887e09e8fec4e99bc7f8fea3f9bcade7a30f5cb79d8d2b7918c6a61f6f79453f9776e9b3463c11247652d1289c79a9d58fef7cea51c0dfd3eaf))
(br 166
(br 210
(pk 7 19 0x28c466e824ff1bc144ed922b261a9f6535199aca094f2494a654f068f2ecd35591594a2b5a04115f99241055ed2bbe2655a324fe2dae3a51162cca4e15f4bf2abdde1153db26789d564925aabaef15a3cd734c0d911f62d22e526a0968a3c9226ade4cb0b61518ac69984fe0da7)
(br 255
(pk 9 21 0x6f22d62129d947bf6118dba1acde51d0e7f1dbfd7ec8fe62dd2b8dac5649ebff8bdc2395bf31960cabf4b637915c11c05f89b7ce1cb416c872df303310af94c307c35cfb5c198736eb63b1290ed6191a619cd21d6babd2bd28d77f81affe5b59a4385195596127d93f98a6c3432cc6433c5845613abc2baec43a57b92396ebb2296830e1cffe605b1b91cea6d3f31965d9fc5707663e7a5b2ec3f8c8fc61d1538c104188a1a233127bab35944873781a8e947f273239cf9bc876e8572bd462bf4b62d62050d27bbc2472bd3a36a8fb4c6d8751bab2e93c64c331944bec2533cc3a763789fcf98f0c3f88e2fa198cc88342a8c6f6b989e6a51bcc494bb094ecc5acf3bfcd55708caf55d4a4f64721dfdb635b9fbf0d31756519d9ae1f0d0c3da055f5f819e6d73edf12d5285b51895577f21db4340d38eb636fc58c87358de7c57c4f1a636ba3cc4cb7f9a81afe516b98c0d849da7)
(br 48
(pk 9 32 0x8a0b6af659b377cdf164c3552393ccf52b5eecffbf957d13ed84ff88d9525b523b5cceb0a28ef2de3cbb3fc5991d38cd12dc243545a94ff778d38707fbf8cf09becae93edae2bb46ed170e5bd2b08ff8f37977c9c62b1a648e0d76eeb94128f68be46999e2b271a2d4ac249a316e0a34e1cd6a3118746f5a190d27939ff12b6d7e8f3597cf7321a37874ec11ad6232851281ebf27186a091598831fce4577977bf8d37f869ade5643bd38ce7d9101e6f0283308c6dd4bd4da26fbe4465149518a5e61d0f938c870637928f892af976631e2afae232714dfe6a519d4476e9b26a12af9766f171a8ffe6799a278307791095ae4f3151cbf9475b71a3f8d3d104adb0e525f11b08ffa398868ef42cde415904254e30d3431854123518682e34cfe62511d990b6dc379a63bc5a461df9514c3)
(br 246
(pk 7 22 0xf429fe0c65eed133ce9c2234786f451f669968ee1cc4561296f56518234d82c3ddb8a491bcbec4f457ba3c11cd9f6b4874d45a57ff0148a8f2d1a6070ec88761f0570cd68f31535590f40c770ee91bcff21915d588ce190f466f25d3f562d230ef11a2817a41f7f7b937d7fe3feb4ac431d84bd5924fe06c8aac8fe87518af447fc7aff35)
(br 216
(pk 9 26 0x35db46afe61b869e0edbac301895ba2b7b88ca36bb7909568b50fa5b55c8f3f9380c6f6d70ddf5fa2d880c290e347a8a034917c1f4dbaa3c3afecaa33d06a1f5c7f94fb8de5184bd5b10ec6fe18f77fe921c8c7569f76abdde127e215eb73d51a82b5d5894f1f313eecdac457f7d5706b4a2785e47c4303a516dee8f5b9bc9ba2d57b4b635b4b62baae6cf7f4ae6d289464ac243bd13dfd74eab947c307fdc0bd4be278d30c3dd73179a2c9ab297c0eabb09384b7fff0d78735ffc3a6d64e8cf31a21f5627834797d7e2d25369ad1e5a437f96feeef9f0f1367fc8ceac182948f81e56c7f82ad03069bfa789445c27fc8d71817dcda677e607e1cde79df81061fa8b4f63cead8a9be5de26c749be1bde8ca4347bdbb86ff21dc30a5189ce9a65b96efe5f186749a68a0e8339f5711846eac861a5f1692937c30481c6f2237aab8bfee3f850412da313cb7a995c18bbd6c7ffc45313d5d38c370c3d5aeadb66211a7a8ffecae43f51febe73cde2555c05b7f71698c7869995ede5641f06a6f80effac9cf0950e76757ae2d623f96ed1ffbb1bc289e0d1ebf55d91)
(br 222
(pk 6 17 0x196b55df252e92f867be6373e3ff6994b428f75c53b662323baa78d169b61cda462b0ed91478b57d7ea313cc8d6155724cd97e26dfe1ff5b30c1a6ff37b98dcfa3cc54df)
(br 96
(pk 5 17 0xa2a36b82894af8715ebcafcdd0c3377a96819889cea1f4d91434eb46fe2d5db593757)
(br 234
(pk 7 18 0x761d9863ce1cde334fe3f831477784bbc147634da6c45ab73b56d930e065df50df7e5155cead88b4761a4f7f0284a7622bfb6d7e62a6f9774607e1f2390fee8fff83b6bc3aae52320abf615dbbe2b31247)
(br 240
(pk 6 20 0x342d8caaee9479ba7f5f8a74e15dea976cfe618fea2d2b8ffee3b3182db7584eb5705b27dd8b55e528b45b6b1ec7c390fa5b065b790b7f787491e832fb7f55d84c49ddf)
(pk 9 24 0x5c6279bc5b2489ef4f3d2d89df87a7adc1267a2caf249ac3ec27a0cb4255a63b8777c4f6ba3cb4a4c44a1a438dfa571770e3b313f8de495aea6f84ff87f562b0b9d0d0826b3ec15fe6bd289f0b13c195b7b93a2c7a470e1feb55b12b916470e90e34eceb57369b1027f0fbbc0b64a49190c833791598d18668a30ea782857368ca8eeadae5a61a9146f74f992437f57b9aed65a3b8730c2718637968cd01c1aae62c88ff5644d87f8f82d9bc41696c9211947aba4255a70eef9ac562b791c7601cebf0f1588c1584c46f5a192ec1076835eb0aaf0e2d2797ddf1d928ad82c3babf9866471dfb90f1e09c61c3894574619a27894d60b5b0608c7c7a074f55c564547bdddf08f8ac8334717e20828fec51d9684b60f88f23ae30c8dea2323bf8ed845becdda3dff0f53a73ccb4c8e6bbab38ca63b0fb4b7c8c384b63182da7985698fa73ccdd033ffbe2c387696c27ead6987a4df3cf5dd6e316b7921d8576f89e21aabbbe2d25490fe0a324f9b0f8b48d57613114bd01fbe191a6187a9f8ac90e02dddc6a355d8ac8198bab227357e0782083196d8eddf0dfc3c3db7f71ec7a9bfff))))))))))
(br 167
(pk 6 17 0x3f8ec3a1d9bcd62360b25619f1b0c92a5033ee1cdb52ef81c567bfcb68ff5a7bd4112531)
(br 192
(pk 8 27 0xd1e6366e34ca46184461e075198249038c3cde7d9b66577819fe52818d37c89cabdbb5d9584289b0a8a7fc33b60f007361584a2078ec4634f823347310d227e981c4a16c61eb0df243d4a50544c509a8c46328502db924f4f2f898b098c76b49b0443bb65a85add922e613315e9c0669944bea39896feea33d0f8ec0f7f36cb7526508854d9e869c20e52943116ae09c2816dcf6de7394a22a3bf83bc28316b45769bb9cd3518ab818503dce2db0c8a0e529854ada60b9ac2a78a40b82291aa37d9c89fd82db62069733103c86f97f80f1e32a83d30998aa570ccf24819f60bbd3a3c6981c52e54f01f361a67a8c4ff0d1d88c65ae9ab9f738d31bcc89c26e697d5b5c662b0cb4c92f3245463ee6e52e4cf43e8f6b8edee6b53)
(pk 8 24 0x3a8be378512815fe05231d9b5ac6f29615d9fc3bb65f2e8698d11ac339cb5b4db82e459a976a5139490f2976738cd5ded75586818b49d69ce99e2a54da28b5cefe32146139c6fc98507c68ad764a279d864ad968942e480abbca03ea57fc83ed3d56322792949a71db0924f40c050305c61ec94f3789fa28b2281e120d4d55711345f2752ca9803f51a527a127f2c23b3275c0d26bd5fc2b193fbfc37baad58627b118c7897ab))))))
(br 120
(pk 9 34 0x1a835ae859182ef181cc4a49e1e392a3bfe52620750a9708464e0534c5f617d9e36281a63e6281eb71afe16986dc177a0940ec91d9a701d74c634d330b3a8969d1ae230b01ec4ff2951c2b0bf41bc29cebe7d948d37d39c74ffc50d35d38cd046b6f19848cb728f7963299434170890f240f7a73ed1c6d70398c267f27f9cc9f5137e0516e1624fb7fcff6b8ef3fbc6e59440e521db782872853ecaf5be20b454a490e9b464bb1d34ca1679f414ac321708e84778b984142df15d9790fbcea2467294e44f3869df81ed124912b4560d42817f232615565f234d3e09f098a135fbe2b7c357d30a9d42bb374cf52d5c03afbfa35e8793d0cd7291b1ff863f265a52499ee440f68f8c55942698ade35048665c21ceaef89c4cf2b60e89035fd24a75217efb3f89fbe325a6f886aa1528e615f8df2e929c5973aaeffaac99effea5083efee99ce4e0729d462b657a731512f1be948c848140afc630d5b43b15470d7384ffc8ecc6d13fd7c278ee58a1c752a24fb3fc923bdc894e74cf21585c0a9f3a6be07b444f94e2301e77f8c7dd6c2339f502b2ffcc2fa4f8358a13b73e925e3bf13e09befc89cbef4fa0ed753)
(br 98
(pk 6 23 0x3fb25823ac39a4fef97f09825365fc71c50ec62e88d0c29dda79f679928d0deb4692d27894921307135118311ee1aad46067f72cb459638976c0dc9d718dff38456f297d)
(br 96
(br 74
(pk 7 26 0x7d0c869c3948e29ed16081f50fee3ae2521651c69f50a2fdf49f0ea6752def7a38e6bf956f31cdeebb0a5d02939a5a25329228880d7e30deeb72294cad94dd275bf87b2c0c8387089647129958fe2b70e56edc69cc9ffa8d22b09b6844a1a090392084d7e4d4d22081691c1058d91ccf0c88513a7820a1bdc56509a69b3a82a6c1f390eb450f3b79)
(br 84
(pk 6 17 0x319352e8699ff534728f8430fa33f947272cb6e845adbc6cd469acb191e8f8ee18528c1cc27f5f861e6196452222ac0a7321d894e47d416cadae25)
(br 192
(pk 9 34 0x62478e7f2242fe113a857782e34c8a0671a30d290abf0681fd324f934fdc1bcb39db73639c6b48463e9b9f27c9190c2b89e779bedc2b942dd18d4e4d48bb4869b7baaea406b70a03bbc3c49ebf30ccf04150e13262b8345b192182a6d5708dad5634e6e88fce8d15223041f8c2c05b733d82ab8572dd3511a6da243644af01afdb6c10d315b971b56e266b460338c4865ff08cc6857608a8cb98c6dd5964d4f90a1866234f9313bcb7bbf654a08fccb7069b2bc5dab96ec882d9ba2bd4be5a72df44e2614d40d37a2a974ae05d1aa72fc2ced37a6ea3dbb86113ec7c44106892df44bbd14237108e6c235f95ead9c4fb22a7bcee73a42caf335a10f9912b67d8e65d26ae922bdd0b509a71a895f88a2b834cf38fe36b119a122bdc1aaf449c57ea50b8e7688b98c869fd6fec93533cfb389154ab72739ca45260b1b75dbe8a5446355b65857e31b8c62fb148e6e7456901fd9e7028deb78cafd0b2e9355df6e1a9499ed101a79cf46695289c1c59661865a70d7b8735082e4ed13eca152e75d9a7d4c213a279de4489c8d367c9882e12181fa9f75cbe19bf2fc2e38a8dee399a63c4e234d36e5a953)
(pk 8 25 0x348227eb49de52e48d34e17c2d1b9611dbcfebf28df6dc1b77b6ce25f9c40a05bd91b6e6c93831dbc4b109e8cdd037e79c2338888bb06be79cc4cf4da257eb7f64cb69e39d3d47047ab85752be7085bc5b1bdc35f9f712f8a854a6e93c1c4db8aec39a799ec2b2c0e3bc6f0894ebbcfb15a9ea2847f1c4cb35165a2da457c4bec26eb9c4f6fd4d2170c9c56ee45aeb8c7662d9488d2cb0a271bd8ace369d7391286132c3da675b8c22d7c77d03b965f05c5231fb7ea6028886f8c3f84d4643da24f048adee530683b888c7313d49eecb63bc4a3ef9cd33e9fc460a6acaf4d83))))
(pk 9 32 0x29cfeb71bdd597d0b04be40e26f3526a3bc46858364bd3914db3feb8171d319b65f7a773d821d318de13138e60764fb87c1bc1d1c76139fd9205d742c1732424278ee58fec46081e149b4d5120bb96f4e1f3211df9a42f84cfb13e09fd5644d99230f39a9ee2344b114e23f4e26f059a9fe62892d071f68a3163b499230f7567cd9685816247452b814f256c0e55b08314f6e03f56bf72d474d7a8f979ed44b86558dec727509a72f90fa91663ee2de8efe610586fdb13e14224900b0e2322bbe2c925ee69dc335b1c1727edc86a72cd4f0384974b9a6305d921486f751c64dd4493e1313a6a099cb7f1da2486699b1142429fa8ac2269c9e4972df61184c942185d71a0c81dba6c3ac76b8949ac78220511c3819a63a90c737b91476340e4389a3cc4f9a388a4e8972daebf53e7))))))
(br 177
(br 120
(br 126
(pk 8 23 0x3f84c698443a3b1bd8e319de1bc11e385098d350fcacd714143cf2d77815fc208d8b81bc344e2e0e0ba698b98d1865a3b3fdcf43eb91752858d5dc8465c846357599653b5e092e41c7acdf5a3fb863bc7a22a3b1cff4e334e5cb187bd226a300ef41e0a03a9fa738e1f4f961d1d826b9fa0da56e637e53ccc7c211922396779af5fcac26bcba34db9875cb79f382e347fa0857529ee48a0851bc5f4db780e7d09bdbf15b0f850e9858d7184d4114839af215cf01c7c3982cf88992415c3efb2843f4109227d3f4633c8bec24f83ea43afe7c4f8ddb08f2e28574483f43f207c682e13a528461a82a5722e7a1d12c4c9b787d8981c3e48df9f1528f2c2a143ade6f03f61956e9ade5fe5f5)
(br 76
(pk 5 12 0x350e3207be99c28c2cea5493ec4b29f568a71d37)
(br 151
(pk 8 28 0x33bfa2e3e7dbfd6d4afd8d37ae2b295bb71b2f457760399a439e90ed6e69726f233647a3456ab069bf8519e8e06ae83ca51ad6bfc1a7fe18f5886f10f1398fc8f572627f3fc66882a1295760f1e82ff119c1c399fd48f54bfb1dfa0c4071f449f6276705d9965a4905fa4f94ee4447461acadb9e7f925fdd3311cd0e179c11dccdc433b07f964dcfa466467053d631ce3f6f)
(pk 9 26 0x9c0a276715bbe8b9f3cea09923a66a6486980f190fb3befa82e631e4768b873739e669a498874cd35299dcd05d6f928b8e63b313183847371a63837abd0cb2936de75bf1d5c35c9ada2dccd30a4c7d6854ab7ca756ac30f0b441a85a8e62d1b92303cc234d4a1dfff6714f9d35e929b8ceb768b1d0e1103d73463e6dd84ac613a44fe5e8eabb7c87cc48c78bd138822950816dc0b5f9fe4d5187a36e5ba2914868fb37cff26846c41b8e5bb7449e2844a55b9ead51a6fcd1c30e84cd33ab387c92cdf1cd72d13a5ea6e078cd0704ca3386dcc1c222b7a15a929c536e30ffcf56ea3673fe07293347a3a3d9bbec138aee7ae9cfe52a3310999c3e1a070ffc35d3925842e643cc0ac44632cf84358e7f1de757d956523c4e61df415de538936e1e20e27505e8926726fcc4fd))))
(br 192
(br 126
(br 166
(pk 9 28 0x42dfe11ca85956c91a65381ae32dce7449b8a7d827b65d37492b91cdd445ba7f11feaf339d3ef22f0996847fb9a4634e9aa45d83ae3754d834ce60653a93ec4989d7bdb99badb0589a57c48adb28df16c8ecd577b1cf3132ac8bf7992b909bbff263449cd1f3285c9a34296705b248d6e679f522ee4b4bf132fd342b8ffe944bf994ba57bded933cb5c566a2fae5d436c33398a2e8416573c9055cd9a898265f29c13ebd2db1758c05b299e0924bde7156ad31af8b2c353b6cba45b3cd9f62695e635202d74e6795b69c180f75216eaa7033383846483120c18b15ccd123a8cff1cdb6ad97ca70e6460307846a4379a147b882f93dd4ba40cfb2d44bd174e6e53d39059a87c106fcca1f0722d842e2fb24ba351219c5702d2877d098a039ba9a0afcf3d448d3e933cebb983e755f4d94e6298c260b8bb4a4d94e2bafd1245a682e931a732dcb64ff35a3c0b6bcab0d7d38b297de32d294eaf284d607a3cce34da3df028e6a122f2a8ca74519d438453a49e99e45a8446538b98ef3f99c67c2617ab423295962cce52cd80fa3039cf378f54e29f6c5712624673d0d4dd7)
(pk 7 33 0x6139aeab90a15cc51d9f65aa3b35e9af9fd7e74d741730dbc3a3f98ae5a9c91bc0f6d84c3b6202e4e085db11305c1c79e4c488975523e7f97e8b4d1922d838c792e988c3ce1acadba10c6efbe1f284a15d4d97dd20d1fea0b74118f769a652681df986de5fc4b185385313d6d9242bbbeb795ea574dc518e5d7))
(br 114
(pk 9 40 0x39faafc6318f057e1f56c19b7371488b238c6c9647187acb7b97c0dcd608768e7f934735357f0d01f8952e4919d6de6dc589adc8d37bcf78ceb8c4de11261f5046d75cbde5f15cc9fe4d5c6057322219f33cfdc32fb0a0d2dcde323ae5e257ffc1ae17ff7a3ff762b81b6e261afff57be28b0d64cfb3ff84b428f95c9e96ea41f8b2781cf33fcd65d7c81d91ccf2693d128b0b767d926823ec6f3d0d458cb5d725c609ec99e1aa2dc8bfeef0bb7a65c2c9aef5c646610a1aa3c6f2d3ec922274861844b40b9304a3f5de64d0b632b7028d2e37f926947ff09770b3d67402eef1eeb9a62d08de938f744db9e8747fc5844779ae2b8bbf23bdcbe1413ea089feb47fb3c69bf8b711cd9fcf1597e6f942c9e6786adcc121ab9d64d946f750ef7da9517764d0eb5cd61fcc31bc7c8b272dd365e516d2ba49367da94927f196ba91cbc8888bbb3ec3504b3a1bcd347892b5911ac221d2e36174c3f72859b265f21961879bcffa3f238641cbb16cbbf3249342627a32dc8a7bbfc7fa263c89e296e4e5bad14a491ec896e3511f6f9307d1efb0de778f68cd73fc1fde137099d3d3c46987dd43503a8c922714abcca640b5b7bc1fd)
(br 98
(pk 4 11 0x17e9b030fadfce7dbeb24a49ad7)
(br 94
(pk 7 22 0x278e64d52068d5aebf27fcb9a9bb9f2824650a32e1afdee1d73ed99744537673b227353d4791d9fe62cdf284fb1a0dcd4eba570e8b6dccba2bb048d7b6ba2ef0a0c519ad7ee74df2bdc471602ad0fa3c8af75bade0e73fbc1a0b)
(pk 9 31 0x34c66231c495be59340aec1ea110d324485c1ac152608fbe75a648e8de3ec7c3bec706fc5bb9d8d8e7f934227f194d42929329ca3850e65cdb2098deae1e50b9c2c64ff26fd6b807121d5f94be8d62eba7e5ff09afb961f0e949f58fa8a4f264f3476051cd8624f88f2f3a858e6d9e706a68c6c4290ff544935cf7e26dbf28ce74ca6a31c6bfa271e4766372321bae466081b941aa7a8474644a9c85b9f5cce85c9cc7662e29355ba91c8cff26ad05cfafe0573dbceb7e07453e8527dff918de0751b9c927d96e9af5d10ef18948a724637fd56f3fc9a070339e6c127d7db48c23473526090ea8c76d102990758daea3ae41d0637949355fbe83cb78a7a868e732e966a5d750afbb6648c90bce9b32e3b446f0e9f2d91bc69f61f3fc9a7f3ff7e66b6f01e1a64756907067a85c42fa8c86fd1b36f4602add427d32bf735ce454da9729343a4d48ca1034d88dee8960a8257be2495218f28682faf7789a8287f26c3f95c0a668313988c983ee6d8d193829be739d17281673ad32dbc1ad22d23173ce63d713511e8c59d63c3ecc7ce8b0eb44d7b79fd7efbef)))))
(br 111
(br 126
(pk 8 24 0x1f01c1bcd1cd371187c0cf4dcf0ba6e9fa3a7f41747e488bb157237c315dbdee9fd48245c3e9101c620d8c0603621fd75bcf313fae45c352279f2cf31f739c59b3ea6a0ff53fe0737adec97f0d73f8afe6fd0a52c1028333ec22b813e06f151a8ec511b448a076db9f08c6e4c3c5504ac8a55825b61a0629d7b65768f29c73504f49b6e60e14b562b5de1a48e071914f5df6be89ae2303283d3fffa31576b950517b796681ae5c5bf4d0c48dd4379d2c5756488c3e79883841cf0eb8c68b8ce2375fbd33eb257e6bb26cd066cb73e283efe5fbea4815172c853f9a90737e853a41dd3f31269ba0b69823bb15c7d1fef8b63bff46306b79747333ee90fafd76116cd5bd414d5be2e8aec9f9)
(br 114
(br 103
(pk 7 23 0xb75dc52ad95ce7f048c7dea321e5b9922fb67d633ef53adbc1b920d31f33086ad70a0270830dcd8ffd3c0d62f797462b414121a9e25593db2e2fc8b4f4c3464f7c86a0e0e847d733fdb9eb08f81c1c6b3467fccf9b7c4fdcdd3028df0ca456f3e85c5d6349)
(pk 9 31 0xf113e16490710bfab9d731069180fd4fbef3ebab5def2d695c9301cf20cfd15c65b64cfb5d8411d55bf3788572d60bdc28145b966937e851fc1d7e74f24fb164fa9e59a3a4d7ccb34fb3fb49ed04fa504d74d3d1056f26a1d60ab99757e22612828aeaf78b7e9f572f4f7bf9f43cdd936dc48f7c1227bc45a0ab727e513d24a08aea41a79bf81e559eba67d62188d3d279ff9a3c8fe7984417fa9b03db6ba0f58fd0fb5ba442c22b7fa3a294d47a03d8eb8ecf786a8f827d74d8c1d35823a574ddd23f81c7c791db9f281708bf6d7245d21f51dc8c4c60c77fe84434760a647f1ddbc321a62ab6fdbaae40c149275b0c9f920322a8eb7147faad8b209738195615e63cb24f33cc299325350e8ecd2bae8930ca480bd3070decaa4c92572b9ba6de2babce28ae1f66ab78b207b0572378f21a3b11e93d5b6f79f5e9f761e19c9586ba626333ed774b96d7eb7c4decd74d34faa0dd9d35045bf9))
(pk 7 27 0x61638c4fe8b9a423c9191a26fd08c1edb3cc69fcc1773abc9a92473609e657ff2cdf93ff411411a2d9f22b8af110718d251f3b09249fa9f25bb9c8f448b984342eb8eaf9b73482456d708a6e9b612682b2da3cd78303a59a357782fd5cb6d78ef27aec35610719340bce45478381a9aa4fa235a45dd5e87f0bef)))
(br 210
(br 84
(pk 8 34 0x432413484cbe4d8b80f379fd1c61d5188dd572ba529b71430d471f59a0bbccbe6bb3ed2bb73748f4243526820e11fc2bdcbbd1492232b6238bfa3f82e5029fc9ab90eb2917dbb7997e4fb7e3d4d47614fdc967639ae5922e1199c6ab6db87f4fe45e3c698adfd51d723b2adb6c1671fc929be70471653b96c773a2edbd71f6f462813f4bee58e6b9638fb6bbd0551917e739d4e09f8bbd7f117f51445c12e345e87088be3ab6e79fee5b6cbec15cdbc3fa92f8a3fd7157e3eb7f53a88c699af1eb79fcf449bf858fe7a13a1724399567f0e88a6f72c7605c963816de5fe0e597)
(br 75
(pk 8 26 0xd708c0bae75399160c791d9fd826bf3e53a9d4681e3b45d4643197da1628f9d353d7bc5f1970995abc27f0495e8a34df3f4d75581703cfe647f5189cabc936cf21766f04927d4d5373ebd1d8cbf6fcd7117efbcf9291fc76bbef9355fa97a866de2913f161d1a60fa6e27deebbc6f98bb39f434464d57e859ebde8badf5648b4d8c57d51b9cfef794a7932f3ce9dc9275c764d43deba9b9259c678b0982eb93fde322a84bf82c95f88b9a67f7bc66b2a908cc9cf8e19b7853f4cfd7443f8cf171ae188c0f22e057dcda6ea37563b24f43af9035f89a9a8cade59)
(pk 9 25 0xfe027eb38d386998fce676dc5c539e9148bd78288c0beff47a67060545c4c1f3d0333a914edb099e81ae6df2e0d31cfea8e3b6db961d5bcfaa7a91e063dfb658578486ac2d91cdaf26b9cbbf8a833673996d565f61e99e5c1bceb79ab51b5c46f1a3d8e060dea1d2c8527e61f9739d74970a670417de49a74a5c509a6cfbbf35e5f5f86b9d427d9f75f04bf117f59c14fa3446e751dae9a8b2fe82ade64f9087b9dcf56dd42d8bb4a578d97608cbe27da6daf30934a4671859f9b1747ade1a8cb9df1d7508cee7bfd119c52cbaee2cf78575cade8beb8d3f3815f5c1565923815f5f448b2975cc8978b6b874b2d37c459f75e94b37e25879bab7c674ae8bfa2c87d47638c86bab24b0f375a6fb9d364d59e3081ebba64bfc4d732196f5df66ba6a7c79c4bebb3cd71a9a45b5f8c234d6f84c2bcba925ce2eb9a4be5879bae7f91f4165cd3410fb3350a8b9169a9f7256ff319a8515cd1322cb5c9705066902bebb3df2af028686f673fcbe3382dc86a3b72d8e32b79a534bb02cb9486a69f72b)))
(br 176
(pk 5 12 0x2fa2e35370eade065abf7d7bc23fead196c288bd5ee228e89f376719)
(br 172
(pk 4 5 0x6485c0f3ded7f56f05)
(br 228
(pk 8 27 0x28e9ae48342aac8240def1bd6f2681423e1bdee451e07a38cfeab2c98b9af6e06c5c757e3ec7c70cd8d333e2779d5281b177a4901da3bf915727bd7235d1dfeb5eeea4d9ac4ae15d6e6185aff03a6a3d6470ae0ec5d7ee9391cd56ef75c9bc7a8b149ead06a2c12b713a8f85ef0775c0e0efc80e2b83cff81daf1e3e6e9c19175b8c436ef2dc29357bcf591f87f59dcb29d3dd4732298cd28f42c699743af9459eaac81b244633a6ab78241bef5baff9c10517c709af5046351675e706b3bdc2b449a279bd6f0eafc754d9bcb95a9b94e3981fd1d5560ad72c86194ee5b240dcefe0778f246ea9ebf316d30aee95b81e3e5)
(pk 8 24 0x75229fd160eb6c14e1b23b0af9fdf25d8b8cf621dfef3ddef09029c31ad89bd91f4e86fa3174d61f30c274ff97e817ab39aedb1bde917e71b6ce591db96c71ba02914ff66becfb3659ac6858fe3ff0c7615d1766aba339ff5ce69fcb259a3e19fee539db6cb426b91477b29f6db1fd9c3e7a326f54e1029b79a8b23b72c3bd4faba742d948a2331829175d0e85b6bbab13e9a3b6b947807b0c1e3b63b963d7f07fa8b34b2e4bb0a6cfb0f827410e9eba98ede335ea628ac6f1e4f4c43ac70296446e5a2daee74d47345f0b2e31c2fd2cd07874ffbd02c58ce0ee7c9))))))))
(br 169
(pk 9 23 0x17df11d39e1c4eb354a5d35e6e2efa513d56a083947d5ab5e1c7c082141db244139fabc67511ae54cea8634f2bdc2709d5e1ef398f5269498afb122685b05bde2275cba27b9f09b3f15083e0bdf3e3eeca3c89e262bd42c4a15f971e87add2aebaffaef39e84d152632e231e949db8b25bf8c0a39b9cc57c4ecaa629a1965f50e6138577c9b136b8e15e466773b6ddf0e6504cf121ceddd216df152f531c62c485dcbf5cd6b97e1ce709e254a5f49396df5e8233d3659c0ffb6a9b90e65439deb3605bd750e482329dafce9bf7864c4f38d38b929d434c2960b272ae4120564cb9a463f4564bbd26af7ae9ef1debe381413b7349357564f38a64bbeb5ed5d4d2870788655e5e6c55dd594592eaba4bfd26a437b8ad3663e54381d16be349140ed768935361f3d0c3ca494bba5d389713a876237109e258576f4e5f02d37d50e0790c3b9bacb26ae9355abdc176b99)
(br 175
(br 158
(pk 9 27 0x28b38e711dfc67f79ab045b2566567cca46ef9cf8e9b3df823fffe60fedf87b2a929d36ab8ceaf0a77f6d99d879ccfba89c452326dd71c67751bca2692acac674d1949da386728f7c735feb6231cd8e53aae4dfd9ced5c49ef2b98b6d63f8ab356a133eb7e7713de03b38d31fdc50ce739dfc8a3fb299f15a8ee707511fcc12ce53b2b0aae4a4d8932b48ffee50b59f5c582d389e1a6b2df6f189f9427e5231fc2e6567dd265b77baf82cbca1d3fee5e3c735b35471920997912897d4c44bfbc634ce703becb2f5ccfb1ca171299ac1618bc6c262e390d9a9ac4a34dae7d85ce397c5bad9d7e8676b8fb6b9a63c6ddcfad97c32ce71a7d214fce6687904cf751a7df3ad5dfed4c71de4551dce077c4a77509e16db35b488ff7666ac58452ea25b1ff912b9b4e8c3e93a48c7f3381ca7fa3fb0af87dbfb2a2cce55da72d5446b29047ffae68ff13df32b3e75f7b6d826b97)
(pk 8 26 0xf41cefd6c1a75cd9dfe5cef9198f724e30d477f0a9915fb33e5d72d5734e7f99df13be77a6ca79703addfb1ce9e07537b86a7fdf6455f08cfe4e316b31da43dd7294317f6c6ba279cbe62b64941a616cd6f47f175f67bd4789fdb66b4d824a75c98ebf2e6ba240eca235c99f2b35d94469c66529fd82313e53d251e8de4baea8e4927197c862711895fb5b8bbd616359732f16735a42e97dd277e271fde29c463b7bdc88fb9769c7a658b5ded1158ef29cd234ca5fb5b9ac4a8b90cca468a02d9df505cc9c8b2953a6b73e4d114f6b64a5f1ea2e7fadc3551d0b8b21d0ca38f6b69b6bf5c4f620719ac390d12625f77c1745dd267fe44cb3b0c8da9e9136ec8e9b12e7f93a337fe1145886876471de058d3452ec1c03bfdfb65323ffe161a6e697e2efe3f8eccb3fd))
(pk 8 42 0x9b05e7b1c9af7449ebde534bba97cc77992081c97ae693a77ec4acd476e9bbe67cce4e3097e7dfd8e67c3995cde9fed7cb8accf8c3efb64a71190b2519af3f94ea4e9bc48238e9c8912eb80f45c3992b5811c4a5737b1267c61a95374824bd083b3be0f7fe7830dea2e9bb1d38c7cb64124bee0a7bfaee21cfcbbfb8667d765d11a2ee97b8acd603f1c4c44b9f2e1d3ba4cfbe22b7ba8489710598e3fd9c2e1c65ccebe4b9aec31eb1d3738fec1313a5c29de94b5e273ff1c7fea3d02cd6c7e7cc70b92ec73b1cfb38e9d79e33b1c1e9bdab156cb2d34315c89fe4d2d36bc9c627c703c6f74dfb5a9fc44973d7be1c6733f5cb26e638243))))))))))
(br 94
(br 114
(br 174
(br 136
(br 110
(pk 6 19 0x74c12a56486588e98d4431d27cee64a9be155bc64d6ab3a9d6ab04ec9f25f3151dce49c995ec919526a527aef518398a29d7f0130e3269d4655e1)
(pk 9 25 0x1259d19098bb875f0e98ac8e43fd21977725b9f71e74d56c91d9bd84fed11b3f20b97c7ffda9357bf61b68b73b37154a50e12791e27e8969fdf60afb348a950ca155942499b9acfac07c98861c9fc9b6655b0bacfac5921119a97a68c18a1d27a1d89bc48e1bf23ae4863b2ad85a2a4599b9adbbc5a922bc1d76a152b4584a3559f42348e6f21547d50ecb0cab4982eaf19984c93cb4c4bfdccab2defe2d0994df020cfd18815bdaf27ec972c65bc4d5bdfdf4565327d7232110eb2225874506adbc86f719337dac9763347e9262eaec5219dbdfcc47daadf63ddc21ec84d8f5f0259d56174bcd7262f7a323d2c039239091fa8355585d3b84764d18e5fc519ac4eb8dd54b664d7994dbc335b3b799108e5bcec1226fd5c61d596eac92911166b7bb990d5111e1238d4b456d16137918b78afb3d15de0397e0366b7bf8353221acd4cd59671e2d4b82592156e748e03824c7ac246cd85f655f384ec24d32bd9a84b5930e9de604968f122a1237bab655b9ebe1f6bf7eeb2df5213b1748bec6b90bf92eb7498aa98d7fb48feb37))
(br 126
(pk 7 24 0x4f52a8487528f770897c1dc3d1bba722c437e806e4873c9f76c77191fbc504f9c1d37e270e279e5dd1d86b6fa86f6d84dce7debb4133ba776e7eb9cf49fcf1dd4413a6e60eb3023eefcc8ff48a4f862c3bef5867779eead91473cf3ea58054bf8ef3718c5c45c39b37f27854d152298f04e4822295fca54f74b6f74eb7d855ee33b79d4a5427d88d37049dc536f22e1)
(br 146
(pk 9 26 0x1dc0ccdc0b6427a33224dd55f64308ec9824b3fd94e57188e85f2468c64a426eae1c783b5fad867dc340de653773865dc4e376109874aa43473aee8769a79a917cee8a12232fe24de845f39c9d73b4fb0cb6bac774f219260fb2ba844c24c26f96bdd7b9812c3017344e13ad8121313fb9ef37199d4574ca23b7503aa96a3d93123825a27a27b2bbe5dd33a1d550575d1238ee8c0dc760755a3c2b9fb0e3917d5b126ea7bb1269e7b5cd13a1be453ec3a1f1c853e45a75b3a35a3fba55b09ea28ef7c3c0ea31f75402551f0deb6045155b0a56f9c776d759cd2721fb8bef72590f5b0dca5d5fb0d1e414654452991589e6e23cc9cf3c04addd6523c91451775184ccbdc721f0ebe9f63cf4e6a1873ce0adabf63008caf371bde6eb09ddcc2fb2481c3e6b264a48aad879f7478fb59a854ac28621a94c366d6308f3c31cbdcd61356cbeeb5780dddcc8a6e65c509ab66573ed7eecf71dcefe9cfbe9dc6f0cb5a6e3c8280b10be863cbd0ee645a876213a04792193d37bf33)
(br 101
(pk 9 31 0x14a04f240db44a273f9149a52ea96750112b6a1d893c5f45dd4b562da0587258de1d6d89f9252a48d6aa3922874cf8dedd02a2ec9376ef0f6ef0fa188a7379e2b2bca2a507d1743bfb222bd67ce65724914c85faa2a34ea328b85d7e6d93d5cdcf09ba9b9f58c3c627f1a5049473d8926313209c389ec943a2edccfec3658dd06c3e9eeba52e9c3a77138657c3e43512cc2e294cb68a25f7f438be87ae61d9260ae4a130f84bb61d85c0966099ea7a903551aa5f9884c43e942a6659884c9e4fd518aa8f9cd52affa2ad286f2559dbc0ade211d6f053f8f97c053d619282e2bfa9ba0627f38f113c489fd7dad6ef8be4131734170150b9eccee04757c78644ac15b229f4a50a9414dd2570ac927761376a9f4545f0e45f5bd0417b32ac26775a508e4af649dd7eb782eea0a43c4afb23c4094f2d6cadf13a6e81a95e8024ea19f4f47a26e73b8190fac2745f0d4f1440b262857c7366432cdddb213bd62f3ce3c42fa25982beadead874ab7987c22359d9e855849c1bcfd25313d0503739dc966e90c68a8f5854eb0b89d84a493330c93c12b752667c9a7a199281b0b6aa94a2f37)
(br 102
(pk 5 17 0x2ef5aa2e152cc6cd1490d27d6fb37ca51a829bc95613e106b4275f1537)
(br 106
(pk 8 22 0xf7e7b6d660abad85d6ea4e7bf759347d9956a1a30ca90a268d9f53479a6b0aab76a3276a145f1d1a39304fa9adb468c9d1956d95086a2b296bc143494a37bdf99347855eeeb25a879c77598574ae909b9ede451cdfa775d96f4b2e8911f7584af12856f658543adceef0ae1ff5f13148a1d5961b1708f6ec9aed417c422b352a848a52e93e5a70cdde1a3bb223587ed46b0a51c79d3ce3591533)
(br 166
(pk 9 27 0x39e8f3f93cf3138ece96f2923dc1346a23112ad2ecc4feeed9849a33faec8a2347e88ee8eda9dd8b8a223e948af7eeaef5a8244e5a222897e23d1748277449a70daca95d346774448ab2cbbcdee78168fea7ef73124dcfba511528c43c9d66f747afca3131595e1bd68b50f65946ee0591457a78d5946d151be1e0993ed4eeee66884dfb57f2949a130a94924feeead7a4776d48cb2c22dce2ef48704816d790f27b8ab3528932bd463bcb36755649f190670ceec8e61fd8a24a35f3c2609d6c351ac3b7e7754aba773d5b0d566c781716da97dcf5d3988cbf9c3179271909dde1384f47eea32d3db331008fbac0e522697c355de0df9e4a70cc854331e59bb85f251d3f68f3fd044b31126522508fee48e3d326ae6150393e6b34e339ce8d1cff75865d187a38d7eb91d8755cdc3099bc245dc11e8d933df657784a336a317babc273a4e854627a62a91d843a772718f496a34ccf90101c94e1bb9f31e52f7315261bb65593b995cf76bd4a57b4df657519a77f87613117474194aee95ee919a1db986b238ef76d13fa28ff173448b8381d8dd1b5024c977929a2a27eca465ee072d7f4786a1281d4756ccfba5ee6e8cd17a303c92e31daeca27a71745851727c3523b7)
(pk 7 18 0x14afdd2fe508917f0209f500af9eea10617fdd66926de3bbdc28656a25b1ddee37028a8a113030e928620cef4a1936d4e106b373ac4899599e83ac4326f3ac80854dc464e3f8c8d))))))))
(br 165
(br 126
(pk 8 21 0x1b6d7976be6df4cc5347a9df28f9296befdd62631777e8a5aef61ec2efa09d0baceed93745f5a33b31d3d789a171e3e66bdeca162dcc26e6e570c3ac93dacd3711965f51d86fb0efe1cda5fa68e542134515b52282a6ec3e4d2cd7c8a9e13c9b7e368eefe821f0d19809e89d9baa4bcb73714bb6dcafa517d8176b8efe63139722e686f135417c7eb257c7d8fb775c98c568bb6b9afaf9130dd526629bf13426796be3c6d9defc5dc2cfbfa1ac97a775f5ae3cb73508c504e55f97faf3d279ee9468f77081d7726a5d6bb9aa38d7f77eb9e07fe998efbb9354a4f97dcd0acccb9870eda7688d067479206f74e43359be5b49ee78e5d7ce19b6866a5f602d4ac4775e229f350be2596c8b5ceea08375e0da3a94a50f9867ddccb62e1dee547bf7f)
(br 146
(br 180
(pk 7 25 0x149e6261a8fbccfb6bc76c21b9884ebad693573f69b43ebe09d30fa309daa25703e3bae56f283ea22847c3bb99b491e984e89c916b97db9bba517a3edb4be0ef14c648b298abf09aa9352959b0a183a26abe70ee5e9c66e7944bf4513cdc5526afb5ea50fb5d7e391e55b09bbae7b58b0c370899d798f2a2455c9562f974375bafd1ce9ac2bf36d7d79de18a5466f0d1c99)
(br 167
(pk 4 10 0xb37d9487c873c94a865a1d6d3d31)
(br 84
(pk 5 12 0x74f6a2eca1d28a3c233b7d0edf7861bdf5e98c37b1)
(br 192
(pk 8 28 0x28de6497c5944e08e70f64c5390871e463c4238fb5990ce5f2d786e2750dde6cd843775825a2dcd9572f36ca844e6c8ff9d36566a3ea519862dfba75bb12425658ef79d186a36e66b6448f228e4126b06a86523c98a47dc9dd138fd04c80ddaf3ee3dd323fa90c66097f9dd049ff778a5d49bcf23ceceb84628243e4313b73a33ad6fe8618df930497fae47904bcc6f321f47f39b47402feb737a17262916ecb309c6a3bd46d7f14498eed9db835aa1dbecd1eb09c246f227ca615265932ce3d5b0ecdc5d1e55b73d72a4c76233fc3a7ac8eaa347997f6aabbafa510e8502b1)
(pk 8 28 0x4902f22a522acb02cd63e7d94226482431173dd3027769bc49beab63911991655c7d4596d13eccc783546645e837e6e0debe8f4dcd132ff0c8a6f951e6181132c5059be7445664d6c230c3594459323e8cc63914665b47ee4c48f228de1a67c434d4a263311d023b49b87cfb4791fd66b29229903be9d8ba4dc336b6d03a3c724d73e30cc6ff65774f4e4434de3ed9f3458aad9b4f24dd441e468e8bb7c949ae6f72344a2226b1cb69140e1d31b263c9e9d98f0c7d2f84d1e118f98c2fa3c478662f7d7262438b81f676629a2ff51992df1f5d3892461ddde5d0cf3d5b07ce4a49f6d0d113462e8f218298d5)))))
(br 166
(br 118
(pk 6 15 0x7575a9768b5ea6597ba33328f96ab48f4d45a19e887c9f21edde995b75cce89ecb845af0d1e4d43577b12dcf43f17)
(pk 9 27 0x2dcf4d7dd529347b9c62282ef8a914a6a1b3bbae529372675a1b7309265f63f9d6d7458b8ffe7487089542f463ab23dd3b65b9a8e840bad1e938a1ee89d4adb15d94ee82b82e1bcd647368885cddc24ed7f9b4b4f4166ddb17dacfd9af5ccf83efe3fc5c6b1b037b5f636facff2d3ed0c66251d22e51ca515df6475504ad689d6c886bce938c48eff0917fb50d935651bd46516d9dcecf306291438ecffdd198e965922b36c86d149a88afb6e6d71f15f8bb5f1e3b8fdaf975e676da3b8e894c643998489d990c8cde617070f3b7f87aba6b128c8ccff113bafe1420b3b6217dae2e289f22ce1e827f3c5b5ae75d298cef95f7452c466098cc22d77db5f1e47bcc9a52ae9ac3bfda2e6db18947f62b5088ffb5699c631e47ebc33cc0bbba5093bb437198b2eec4df250ccc64d6d87d44bb6d0fb3e3ccecc6db0fb6a19fbd73f63ec87dbaeef8eca28f35ccc1713a1b89e4af47a144ec95b466759ea193536ebba9ec9ceade6a105f732edb5e63b0ddcf3b9acfded87d8f99876c6129384ab56f9dd43ca799b435e6eaf5d725d73efdb5e1fe661d6d6bc7c9aff5b))
(pk 9 33 0x6db61d989c8a8eadbbaa539eeebf94732451b4381f536f9a1db5609ced24f451378fb0ed242e8f2d28f375f88c119ffe57e43cf63ef9190ae632fa3d37bb50478d2b8a452fc25666d9733d3285c5f3f9e87dd47c6cc2e05e944efb23c65544627065f65cf2b80eb30d3d586520acf06c35d4c4fe453d11977953c0a1adb5f9f6520933a4f229eacd0c231297d66bb219f6453d05fac318de1aab119aceebb479e988dc2fbec498cafd372188cac4fc209944db871905ca57e5f3fb25473b330ec357ec8e378190e5d9e8ec343761331f7b989cf99b81ed83514ade48661afe14fc86edcdb4ba7d82e15fb06f74bf47a6e4d7740b2de1834148c9bebedc1b6d9ea6e238b88b90dfb43bba0b88db42b6ee409d5b1b8efdd06ed61d1208f8795a56ea94248af8d7fb1dc79da1bb636c7e2e2b36c3eee9ad1ec945d6590f265526e64348a33c23af6c0d848a8f049f6bb05d928bbd3feb80b86f3b31f5219acff19876fe061f2bee7d66cdf032882fd444751af433bf4dd543b8f01d69dc6535))))
(br 183
(br 158
(pk 8 33 0xccfe0d5f1e56f7c8f90d0e15dd61b1e6eb7d9345bdf64353d4331bdd474adbb96f5d0dc521707dac43232b606e6a3e235b9dc3a5d05c9c13bac1755b18176231ed02e7d997483f173aebdfb77457ac3f70c87ca2773aff6198735bba27a1957dd930cd6a2e1d06b1a9886b92f81975d28b98ddd5bdb6dafdbddd467241f172af61378471716bd9fc5ac2a43387312d58c7f06089903eb5ddfbd7)
(br 154
(pk 8 32 0x64468a88ca67dbd3b86a3838cc5861dfe0d187f383486973ed65838c2ac998a51c8e3d631ff1e73b9e7f0d1e4ecdbfd99f39f6809ed90cc536d7c9a94dfe1a225f92d34322feda8f186437ed8549cf5f9287c99894fb1a3e31991efca230fa32fc6e33e25b784ec24503b45ce08e57a7048163b3f9c3db15661822db24714d75564274b34eb71911b12ecb06e345112d77e50dacba3990c9c37db23830f97f33e0749615bc52998d9ac0c7f8cb23adee7b698bedfb2cefcf6d45fc3ba49a5147ade67c4a54b6dab2c3e30f37995ce5129066e7bed7e523efa667dce3c9aed4f4e74d421a937867844ba31954a95b67b749350613df60b1a29a83adcbbe5c520d7dc375289c7f7d8cbf7663fa5cfb1fccd68fb612d25c9)
(pk 8 26 0x7436330fe0adbdf82b1764e6a5ff4891c15ca19ad2df0fb619b597eee1f36d8f261a155189ffb5deb53fcc93789cdbda2f8889eeb599fdb546c9b2a1a3c0cdb6343989dcb799eb8ec4f0c3c5f9bf918b8ec4fc9326cc37bfcdb623298edfae279340ea55132468db43ae6ff5e45db7ee31a28cc45c4e3cf9199ce8b93d7e6296a8ca21fc95bdfe5c324de3fca2e94b19a932fcc633b7a8eda1b2e5581aaa6a6d8dbd7335cafd95cf12dac76650d0a8cdee8f5fb6acb5aa1f249a8dcdb7751e6d8dc171bd7e3b3187c9a9921c644ecd52e621afd9171744cc61ab0bba4d21bf64b5f97d9769177d8637e1bdc8469ab9e5106e661f53)))
(br 177
(br 120
(pk 9 37 0x24971d6c0ed15c9ab74db99f65da784efc861eceaab9e2a333ba3eb309e3ef5d4a2b14f74662b95ceb19b5c9a273ed67e74b4f32496eb36b7f0f62ab72d1bddd749dd1f7e1ee786ae9d4ae56cb97f92d976a50d5982b95d883e4647182b72771bd719c3232e5ad6611c982fb28dedcc3525ae1b73cfb19a94eeae3b714c96c556623c8e56dd60c23295503acc9f87eade1ddf46f2d3f9fe3e2d6b18be83867661f7933581d66c8e871a32aaeb1f63bb5b3ed25b5531fa1b335335bc54283e6b2ec1d92c2337c9ae7de571924b7568c5db64562733c363ddb93cb2c7de756f9f6a509d0719965ebbe410a5ed8be424f7744eeae3c98a4493327e11f7b983f4619ad17cc50fbf9a2876b093d767f56f1d00bd04dcd3c7dbaf5c7d999aee96e74a1ff27f21983fd7a9b8961a67d6f73c3a06a5afdd20da3be50f924d316e6c219f31e186198a34b8c441a646347fa3ee474dc7973d9bee456f03378261427e70f262d67d1909149cf7f615733104c6f8ff6666a9ab78571894df89e3e19997d985f2eb06d99f786b78c8df5)
(br 102
(pk 8 27 0xff8b864364b66befc6b7f387926306d26496d7e6364935ba77d08b86fde1b11f63e0d86aef66f8ecc68e7d3799428536bfedd837b6c36ecc97f01c7db9a9466e7b6dae8764dc7f4534d4271b1f6b5af758a71e2d3737df4c35926ec14b6cc3c8a8c6c914e2e775b0a6270d4fe3b4912b9897c4ea8e37b6cbb0d437f5b9adf1a493f72ef7d31478bbe1d4c9ab5c3751c378d508ecb59277cf75350c5c8c11c5f0864eebf9b8c2ab118dec92f2197f26b6f)
(br 166
(br 210
(pk 8 18 0x7f9af21d154a0b491935a94af754f1b717c2774a56449eeea30172905b29f61599edccd61f2bd46a54fbbc02fbaea53187a8cfb7bb2677697ac52ee8313ca453f20bbd13c3e156d8168ba840d4a4514becd6f70a3ed4ab40cbed84460a7b5f6bcb5cf0b632dbae9402c5be92905f5cf913c92eeddbdcf97aab25ac93ae9430c3b25cf0582f2e02fa4c9b4e77c4e36067dd99d36129ac30b643cd6a330ab6cb65dd99a5d67af72d0333)
(br 57
(pk 8 24 0x4f10e9ef47bb4d4243f75af14bdda09dde9611fe27c5c0c65fc3be6a8bafdd2a1775fb035049ab17b8148bb15093426235de27adf3eddd7baef25f986c0c0587e952a33aceb6606b75080d356dbdc2e777238c3298748a530e62c27aab2d12d1ff778c5cf2f9eb0b5e6f21c6549b69b5ccf9fe4d5d33127b0bb95b0a7741a2ef70707f6e7719af0abdfba13689a4645eee95fb5fa70e0abdc193ceb841af72d6bb6de9ae5d625be49424d27d18b62ff2528281ddd295084ef9897a152fc9aeb4151f69efd9e7855e61dccbb287ba4f45d6e06170b475c3620d5de4f73c0b4a37817528ba282bee3d7b9d7dd57326ac247b878a33adfe6bf5c9a9f67f872d053dc1965d1c4fc2037cbd009d78df0ee6cb8775ff0eab2d12d26a06170d1ecb62e322ba77b86b14e3)
(br 255
(pk 8 25 0x13ecd15eacd25afd4732215c4eae6a1b8cd390e2789d7dfc3fbfcb4144632663ed667f2e52cf4f3bf1ed73329187aee7f8b87f333d4e330f0be4399bf866f45b1e9fe343ed3cb4337abf33e27f9f4c333fd659175ab348bdd88ca7cd00dd53c664e30d7ed8991cd386c123794d6e2dda68b8b5dc0cf576170bee6a78ef177998a844e7f81857c22169e7cf58292c2ba856e1bee83fb795cbbb0e679e98aee5c2bd913bbc545cfb759dcebbb6e62796819ddb98defdeb80ef48be12cb622d23a5)
(br 228
(pk 8 26 0x294f29485a796fbd3ac4d72ce89e922de90929ebe29f53af9b4567ad3ca48bb4e3c823bc8494f2d5dbfc62267994d7316f49d6be5e50f7b9765bec4feeebabdc2e1bca7ebceb0615c362b637a2e6b4f2d0a279dcc8352b20e04dad768f7bbaba49597564cd383bc55c85d6e061bb31f627bf9489abd34ea089f0e75f75763b99478b5ae07297b88d96ca5657e9169f662130dd984952a2efeeeb26ea153d47bdd79bbc62eb73d721aa3ba49669d0e77d0fdd2dfa65beb8b4244f061b65177a79a75b86dfd85b9917c92ef3ba6abbf91890e774f1ddbc8a692b91dc69d6095dbfc5b423fa6a66a870d5ddb90e0cf90d94dd43ef764d1eb7ee812ba7f58250e1a0aeb9a718606e9b8a326b2ec7c87ea8f3fb261b67424ad8b9d5d65a52e9bed91)
(pk 8 34 0x1aedccd27719de98c5f6ea497581c52d77a1fe2e1445586bb6bba5b99edfc9a24d0b7ca564a6db0b6cdee5215298d4d20a321a6ada20947bfcb8ddc3ba79a7acb327b26bb75b442bf744f26bd1e832cf08d70fa79dc0d4150b5ea526ab999105c86b0c4e4b0ae1d2cf9e3ffba776fcc535dd64b0d7bac30e98ae7857333d14ad749bc7f915f1751bc15776ed6e19bd0283114c85709bdd841c7ef5c9a7ac97bbcd763313dc33213a387)))))
(br 192
(pk 7 26 0xb79f2190d33ea6124bdd66143a75973ecfe0573e480b94960cea9a829bc0cca649ae73fdcd3b80ed6db6b9d6ed46fd9d7ba29cdc330d0cc2becb78f9b62a751d016defe068c998744609c94f1b666ea53bf1dc66ea7f8eea65bcde62298ffaeeb6e6ca14534d477b2c0b92b41df53a990dc19777c4fb0987d4cbbc28220b920b)
(pk 9 37 0x68343ee9722a4c9af70a35e298beb5af56e2fdf13f28166f16d1c0d51fbec9bdd6ed39d3b7861dc81aa6c60de78a63706bf86c964d437998c65ce79d9ce378efa8ef7e0d3aadc93a9906a2ebb4dd1ec9a943770db4d6eea3b51c0b73c9697649355f8cc648c3a63bd971737a935c86e228d73c64feb79af2e33644d745cfe7d8ed72f70ebaadeee9eb2414eec7ed9ae2d68d6cd677dfee191492f7315658d1f6eeb342b26dd1e2e3b05de687cbef36bc0b8ba98e1edd5904d74c5d47db77ca79336dae628d9df1d9fe5a3a0d9f69627918a61f2fba4c57b99ae47b0a6b4cc6e0ff3cd70fa3cc84d526cb60aee8cb9e1f11ae43b6f03e0d33530d92c1b0587477d40dd6f522eeb84f193ed497c3fe5ce06141bb221dae35bdb981f5bbb948b94efc8b82994cc764b0a53c6d7e5a13d9ae465b0cd4a3c8a1d1925afd4ab97d89e46d3833775bd1eb2d4981a8e7fae58450a9994d445dec61bbe7a69cc53edcf22b28cc8bdbd85732e358cb6c76798cc692d7297c91101becb2fb08262ed793565ef86ee78ecc881606a4d474b915724b1defc66b79afb659792320ab707)))))
(br 171
(br 120
(pk 8 36 0x6e56ca4c51f7a709974be4b77ccb65250fc99e29b379bf81ccaf63fd51414f04b23a840d936bacc359d089424f799ec1fef875f2b70394dd8ff846b620e98aa8eefcbb0947cb36b232ab5cb49c1d8ef583ed733f4c91be775bc0e45f6347d0b0374eb6c2c91feb4efbb8dee91e4460fe347d841b931e592a39de845f87318464e56cffe674bbe5fb783e65d662143093c942637834ecc5f6777c81d66bf5b88dea6e555f8a8be1f1fb5b69d088e1eab20903bfd843e378fec437d6f2de520b993d149df1bead997e4f4adf58240ee91a5f8c91f5)
(br 102
(pk 8 23 0x77f7323756cc67b9db0bb98afc4bf4f792d94608c96defb60d9dede196f2391a3559b6777f328a2ee62b9e871d925ef91c32db439aca4731145d33a766a67b723f4959c2558cd7e87c649abfbfc2ae8cfef732fd3d9bcb37cff523935a3832371a19c9337d6f37814e565b7eea1219f6ee155bc365a14fa6537919422983ff50f76f775a943b852598dc30dba6256bb2566a13c8a6fa431a1665f7fab62565195186fd3b10e61e0a559351e4deb7814643bfa463ebeda45305623ac29ddfeef386f731ab737)
(br 166
(pk 9 30 0xcc38e1a8e1f6d83ea2278d0ec87644e1e70e5c5a528a8f68bfceae8ca35de3a7c94dbb5db22b4ac86d2ebb68a3dfea316f5ee1e27a71bf8543fd6cc4873b16923b6c7f8ea5d470d65689e8c830ece8c8f45077ac15f628c4e288c3645fc64f577ee1ff0e4570dd20d1d3d1d8697fdde248696ed82e470ead3cd2d139e618cbf946ba231ffd28f52383f76db258ecc4a60a7bc88d70d32269e1cde13e9e0c298fefb75825fe378f468cb086418668d0c95908dc37ba8e7f8685705c96657781991111e23656d081d1f6576d8dea1229885721ecdc32e95b1d988de07e64b5d89f43b6de9de67b1970c1f49031bdadf6369bf946762d313f81876ef615d86e8e2328d1e16a7becd61bdf03e5a15c9669df61b111ae9fd643fb928695aee1f17fa8e50b69b2badaf778ff2d15ddf6d9741464871a64c1bf8de7707d1e5aeb6d34b874ee7627bd166fe323ee0a1a06631bceee188c9c2a3d430693f08465d6d895762ebd32222be1fe6b8703854862cfe2f30dd4a0b94a2a03d86f908f5675dd8111356cf48632a1521e8ec3acafb03293125bf)
(pk 8 22 0xed930dc2a0936f5c4a45611fc6684559188b4a4b9ffe4140cd27c88db2b7b6cdb27ca1da6a6d82becd7ef9242a14ff09c6e0dfab1f77e1b0de057df502e49354b9d588221f4b95bea1b85469d6150b84e0a64db046de7f3b13515ef8a961234f18dd50e5fbec2a7a3b56d4c3d6488c15d69e3edd6bf7488faaac89e9a947959347bdd0c7bed9f6d75bc6bedbf9b7d62b0db7751cabe9aef526b9fdeac3118a7245bfa668bf8516fdb3b037770ac2a98fed25b814f48798ab0c56c97d92ad))))
(br 186
(pk 9 32 0x7b9d2228457a7f610394a7bf63edb655596886e33f47d4b6de4897c9e70373fc76f75bfd7706f7edcedb74ddd4f1dc6e73e48f2877b85115f64d436d3a72718b99a50b7e1e2476bca47786a074b854f60977476d165fa77623a991867fb18efbdc292496db1d8c8c223f4bbd8cc89f46e496df4c892c371d8f2f715aa56c62c255845d21b550dd924aeebf63c84643fd4b12cc8ed977b183fce750f991356baa82c754d7dc873edcefe27cd6f75b996d93659769caa25d55fc36f72588c7dc36486e77d8cc22267c7964c12458b85f7dbba754b3bb840ac4767a095b8f2fd9dceb31038286d941230f26974f63baad94f3c7cbe0747fbe0ecf6de1c2511097d60965039edcf647eaaa77fa753d1b8a58c25b24fe7dbe8c3cbbd43e64fa3e23e64d49fe7b14e875fdc333e8707d8cee4b6486e3c8cbf7ae35d57e9887c53af97221b3ec1b3edcf64a1ddd0a3ca2e2b6a1b6637bae53739f5dcfe299964cfb26af76543)
(pk 9 29 0xcbdc76cd56e8774ab6c996a5c8a1d31149edade321b99f31586749befcaa325a437ed6f5bbac3773c92f743850f7324f2d45cfb291f04efcd91b85fa5944f4917b9ac4e0a4d1b97cc5df3edf1098743f0e190faafeca10feb8f50c1bf3d4c3d5106e9e8f146dea4d472df2e8bb187b7e4d1db9e62caef721a3cf67f0ea9351d6f4d4cae5bc6ed57d4a7b74b5e4d0dc4e0a56ca4371528b2bb5dcf015a9d45d66bec584b5ee94a06c22949386c4b7d86aadc1456eed6f67fb0f3e1fec3b5f5a630dcc6e62b57c426bfb36b9f6520752be4bf4f45db2f459bd2926b5d95dcf319ed54291b9db0a188b8edfb293da956e1b5fab9b6cf4875b311f1240f98bba07c92a6afba7cae6413a87adcb94a557d8fbb3775ae02d494ab4a5bf31196be3ceb2d6c9ad2efd9dd07186433d268c8f2f667ef5c7bcf05124c86708b42ac4072d8f45149949fe3fdec53071a56b6efd1ed705310446b05873179e3a2ecd10d4b547668b81db7552ec9adcf305bba16afbbef321e2705daf0fb9e224503219764d5efbfd)))))))
(br 120
(br 154
(br 109
(br 215
(pk 8 26 0x73d8b24ca370e9c79799942e331c8de02c6fba44b1986fed1cbda4d3fd7232633ef7c0b1bc7f7e7d870fe33248de57fcdbc24bc4f95799e1b689f75e2612c577d9749d1b78d3d0ed113dba5592d932bc0bf15668a3af2d2481cc9b3dd2858198cf74119ed2595e12ccdfcfb5999ebb1fc6fb0837ab283e64f36f48d7edeeb9e7c86b12fc67cb3ba377be5d7484c570cd8c7d84ede0d289b4c3ccf3f0fc2f2e1b72fd56c37010aee7c37c1472e58fff643)
(br 228
(pk 8 35 0x345f8799fefbde592875bd7e623c656af05bb6d30544702cf8f4817b0c3368d99c4862f2bf05c927590103e65be26334e43ca3e8cd3d667d19816b36eed15ed10577493177df3889f95dd6d053186d67c51772bfb345dd4b2d179326f6eeacd5de7d127298c36957560e34f2565890b0605ff7d61fd72bf7d19bb368f94143d95c125de89a2f88ad41614f7ecb5f637455e568acccaf1acc36b0de74acd1c25bf206dfe65bf598163701207f52ab7ce2072d50a5c37af2eddd75b3c7c4ccc6a47315beb0c34d399d77433c99f32ed132d09942436f196fca80de35a62ad9e04a5eccb0f08ab13f2befe410ab25a5579695ccf58678d0f5de4f3c6360dd9a844f0d4acbb08af18a7becf30e6fd931266798816b31ee8459bfafc2a4b7d90c622666f1)
(pk 9 25 0x5766d799e7c4ccaf12625d9a558f6509cf289eb305775af4904cff248960c04bf333e6545de92af124adfb33fac558cfc619867f255817842b610390f13ce6ca4b335fdbecfa4bd046f0ac57218dd030e656f1f58bf975781735f7e0ae7f292ec764b28df1c3cbfb25ecc15cf8b285c96eb0e7af9513df6758cdc52be7cef79934e227fc50b1267fbf66785de315636a16130e4c0bd985d0bade4b50acccf57966da67b4ae05d5ecaead8de4b5bc244f7d8505f6779c449a8585fb5992d0b64daf13d241237de213de2649e2b7c2e3cd61fb43a70aeb79af37977f4650b869f6af156cf136b23746e85de3774927898eb7b6d992a87966af02ffb30bec376bcc77ed6f3d9a71e4c60dfa975fbba9e78cf6cf1764f493eed2ade33e2fb33cf7d604ce61cd3cbbf19f6e95bd0b1b0acf125cdafb25998577e31eb25d87ccb3678361706f5efe43d1)))
(br 95
(pk 8 30 0x79d02b74bee59399a813197dcf73e4d7dbef58a35b3d8d5bc1fda236913449d08a6edcd5bda0ab6b96796115ef57e0d6f1016d1b1458affba06c9c18dd03fd8337da1866289bc89d5bd6fbadc542d84f57c2b76139181afb1de0589d3db090c1a334ff18271b5fb24640dfb0b9b986d08193ec6c9d42c95bc864fd912dc533af18cd42bb617bc8dcfa638d7ec87d20db3c197d84ea27ec08199e186034227a1896c6bf0bf4266b7ba654579686be4dbdd34ea477150b1fcac7fd11ff647d5d7d8f784d94f147ac516305dd22397)
(br 67
(pk 9 27 0x284cb95db43b42247748acccda96390a8fc0a34923a65e44210a4bac2794e9a8588fcb2c1938c432210d9666bf7d1df94d599d1cc574a3c4da0c1b42bf1f8e75e3117933f18157399e104d42e1ae8a3323941577824156ac4605b9c565dbb2cbee8a5e1bd04df7730e47f332f8ac13a5993efbac7f5d335331a3f86bd31fa433150cf32e79f89633b7834c266b973dd673aeaec5d25ebdf426dbf86f19ea9768c6fbb99ddbf1b04e3f9fef8b9cbc80adf64c4de29ab13887ba360942de30988c86c3a2738fb66be365b351bc63c88fd7e587af09de33ab431a32678d87c52844e9656c75d8765afc96b7f0cd584e78b3c2f3658d974a1dcda21ba6781743766390de8add32a0cfb7ce99cc629674d8cbb420e7d328b27ba5db2d8bfe991aef2fdab32d9665a500b277336561e168ade4997)
(pk 9 27 0x313e9927369cc795f89d368309f093c2a1f7859252ed5ffecc27df22eeaed2e33c4e95069b6952a2accce199ca859f4160ead0f286716cb09b243cbd0465fada17a109cbf4b1b9952ee90dccf774876f1f6f4971c397da3f13a575e0cccf6d277174456055fee5418e6da33159f694951ccf6b943935cb056498db4c5f4fe21ca654b2949ef452aa74c40556d3a11739fc149570c223ca1c371c8c52b940cceb9ecb3d2e9a6f9f84b4397cfe7b63ab621fae5ade0ad641ce55930544dce1b9eb69993818aac39d9a33f47972ca2f18c6624b125ed8f2a657f3e99b9c424eeea56468ab3ba34528e6ccb27157dd79d504ca09e29dd275e27c50f108163c76419bc4bfe3025f42ae76cd966d7a52958d823270d895d3733c860db5e49e8873970f1eedd9dddccf46f1a30ddf2e8c3cbeb8c1aa27f0ae951f8bfcf01aa38fdf52c0b322070ad297fab3ebfc214d1f768512ede15a549ecb7ed9254511ffd0d4387e158835b32e5fac318ed08e5fa6b9f1b57c42e784726b9f31f33f75b023f862f105ca3797ebe2eedfb4b2fbe1d2e8266551ecb0231398feff2cb06d6598885a96c68058d7a0d13abb0d893323a266fbeb))))
(br 126
(br 109
(pk 9 25 0xc943b5c7e03af25b699eb312cccbb1f27995c5df5b1f9998b864b777e804565cdfc9593c49e131c9dca57c7093b54234e733ee3a1d658b9d53e592c822780967d36338ac984c9fa20098f8667db5d369d04c5d84684f490ca9f8e735beb32df6259e12cb6beec33eec67d3073d7eb89219ddadd856facc9e8b8e4ee62137f0c835bd135e1bbafda1338b08f23b85cf12bc6605ecb9688e72a35e0b9dd619df1d3279a64f48098a54026602fb4e999a54fe622bc9f9be6787febd9f63fbf06649375edf209e251638e61de4fb8a3964c12b7f5e951fbe46e85e40b5bfaf59a2f3f2c272d8826171fed7c826d19bc4e22f278b3c78abc6b4487877977a2e352a67b0a7b5601766bbd954721e5dbed544e93dd63bc7ed7976a08fafee298c7ec20592fe4663fd989bfd4f179d70ae54e671174bb2b67869f1c3980bfb4478899c4246c332ec67a7e398d923f0e7f36f)
(pk 9 28 0x295f44deb27becc7f92a9f995f2a255ccb326cb631f4e3edb52c09616d345f7171f62a3745f7d808e585df27d9954ccf97775e59b19996790ce547d8fb4b26b9602f91fae6fc27f5be6de36012598c66daabae4f8de073d85e594db4a63f463df69d7a71f769ddfcc8243ca2e5a54a5c90131b64198fe77fc947e926b962eff9259f6c3170cf25e606fbba45d2dff5c7b1ff24d68b8efa51fda27b0992c232593f8e77d5e45d89dd6b2ef027cb8af871c76561630cf4f89f3255e67bbef6632eff91bba35469f5df08a2ed9014ab26fc7f1dc346619ed7b72d17068f66792d92ed66dd00747e4c901199732dcde7d396619edbf4a9bc59bf98b0974eba7e0092d923f2e8f7b43e633eda234a372656cadc39be4879bcadc3daf2637cb2d82468ff6f834b9afd73af00d7dbb7b612564e63b288dea3aa6df91de1de7e3dfa768a54b7efd72d587fb31fc616ed501c9319cb558ba54951131fd38fe8bf4c7b00b76e4023989873d78f61beaebb65979c7dda399456ed3a2574a90f42de9df1615c84cb9bf07a1))
(br 158
(pk 9 30 0x34b995271b964d45c64c60d096d471b357d28add6f32b441fe3bedb98c8564a123fcbba95748d8ffe9c32eeeb8a11381b5e1bb6adef955e774ddd1cca27726a2ed77d112ed6e951dc6cef010bfb9178cd623218d139f7ae4f17c29e7bbe06779fe231951ca277fa7cf39cefb92b7856e8726749bc644606f1877a933122325292948a589ddd7a824f69be3459546d96bc424fe68162b3fdcff2365d8257c8d73d084be333ac27d062704abcf973ca9721a0e14bc62728342f957b5ea57a77d6d1ccf91baa3e2e6b65d1e4b928a9312fb9656ddccbcf78c0c0f9feeed3a516576b94bfb6accab613351be3c8d39f472b7cf8fb4d72c3fa89f995d88d9aefa2206b5eb70e06ce687f9eeb3ec228739e87b91fd6cc6ef18ae62e1ddda37247d80cef2135c0f8df45c6bad0ecac910f39d20fd6d9a8fd732a311b87eda210da1df4cd6f1507cd77997799ba67713b2609328df099af74e6b9c8676e5defb35f5e231086e343be54273eddf15ba576b76bdacd706552aebf389fe34939ca4c66d02e5a8e7713bd38fcab66fb1c126b99ad)
(br 166
(br 106
(pk 8 23 0x47c66621ae7885d6f3359f63fa8c1f32ba770de75b0f671baf5c277c43eadd528c95662589cbf5beb775b9b2b944276213bbbaebf496ca5253ac964213d9bd14aeb19becd67105dd2654f130c7271db38cd648b732684dd202eebd553bb679965dbe5485d737e405471f9b3d602dc326ed4a884ff3becf9d6275f606f5e6583e4a29bf0957c78b5acc747f89ce9559adb2274275f659df876044a0be0786113b99337d2c51c844acd44eba57edaaa3dad99cdc9b99313d9abb5bedcc42a5758abaa2535ebc56ce7bc3def2775213eb6ccb7d9a2c43735daf5f0a5e23ed7dafe198e3c5af031f6bfb5b21b92b8527f1dae6b79c663ca8fe7e553fb65d2679cf29c74b2b6a5132ae571fddf74b2a8e1d099c3c75103aa5b25f358fc977e6d3315)
(pk 9 34 0x193ca6506779699d0fd88744955b4585c33fb1c4e0d58315b5f9308d3ed12d287290c52e5270a40d27a6758a8a4e6035bcdd8407667f7b0368ce64e93df12bd413d93947932cb5a505f3b2679b2f951bf62ad102c43d613a0ebf74885939449a4f5199ee92bd0c43f5f756fb08f895ed91993d985f4342c0ed95fca894d58ade83758492578d5f935ae624f1d63694db1ce834c4a2333f02cb44f6ac2792dbd6570f8bd28f59d7a21f3226acb433d72bd95d0cd721294ac07b2ca32a10e6a44ab37d835b449eb79d3d0afa1ccb07f2b8a6e308cef207c8e91cd7ee943372854baf06909ac7e3ac8edc042cb52f67b2afd854eea33eeec1fc767dddf940701df23bf28ab08a6ed48e1eeedd34a8ec9269d667d8ad56548e674320ed12e32e311219de7f615782257a55441893e7d8ec6b471cbb111cc42256e7d675b2cdd47542b7af27ed6c809ac4a6795bcae871909))
(pk 8 26 0x271b011863a5c31b5143b25df02aa486a133254ded700437318c8d865edfb06f1c239559833c77ec4a7feb5de431a139fcc795218c7aefd89576f4148f8d51a9312848f5b21519bec7587df61a52b3278546c95a4c61e6f23adf64f21ef592bbcfcf6fd977ae432b0c98da930ccc6e5bacaf1ae970d92872490cfd42d7e703976e70db37d469b8ccbbd709d7d99f54270d9e8cd8fb40a58ed755490f8a74c73262356f04c457e5dcabdb9c0277866b7296e7486b1b6792b498c3c0e4af3b69f92a5ba8dc8113f37a1d925bc03b2fb2dfbecad73d83)))))
(br 118
(br 126
(pk 9 26 0x3e6cfab1cf4db170dd8b8fc6ae4ab92a09df388e38ebf799f266955987757e917aff726b8a7b6104c37769443f54661cea8d21ed959ae577a3daf752296fd18a2e3359b65ec55daeb7e1d6ffe72834e77cd56bd72caeb923195a10ae6bf1306c5d92faf8a2cfbdd04ecceb41f704de935c53df58af598f9a138b297924afde6d7ae9698ccd784f641a2dd1b42a0bcdaf45909eb8aeb1581073ab6f3eaa9f75e10e52af383779ea9ec57848ba98f603726b1ca54f56fd727972fa3a5663d872dfa535c8e405afda010d621ca79957ed7b912ffef5009737fcb2ef369ccfcf7950c5afda518b816af29ebf4ab45edf252b9e8f3314f1fdcb5e53c70c473eab351763b5f1e3149e79dcdbc313f7d2ecd2bb8924ccefc5de6654f3aa54e3af2fc08068462396bde63439ade24baabd17da31ce5173da84dd7345b1f66265561279edef37527751e4d47319914715af89420b2ac59e93755d79ba09d9b9e4f5bdd62ba5)
(br 156
(pk 8 25 0x1f22777ee6968a85843e4d79c3f5285886f77a2feb8f5854ab33fcd393daf03323f4e9297b1afeb7bf0cd964cab3dad10ea873fb88bf64d54a6eb5e62c25aaa56458af8a293efbc37311da9584d65af77c81e5115cef189dc5599ed16631fb1f6386ffb54aa7e0221f9cc8ffe798e9a9ee8639c7f289abd1a16bd45916f76e16f4bdc5de42df56f65fc8ed996632d3589da395660301aad6e452d3c7a2dccf7ac78cbfee859bac9b8a5a02452893d85af59977e57ecac63638cb28d1fb2b288a7a4344ea1cab3d22b462fa81ae504ea1296446450b358682e57ec3343216437bdde7bdf9bcc67580c5d16b306b1c1496bf73c6632876522eddaa7598eaa346f6c90dd577a16ff0ff330131afcbecab429c75fa2e5f2b53)
(br 174
(pk 7 28 0x3b055cb08de16f431384c9e5ae5bab61e71123d8ce7bf0e9d2aacd5b4b7245f02c73de6e9a944277a3bcf7ea7395833ced1638ac221f010dc77ba8d45deede4f76e8f6dccb6321a99d64d767bba5ab7145cd165ba6fb4711a7bb64361630bd379d6c8839ad3bc5f88b4e095c3d18b8d5e491e34fee5628d526e9a81f39b259aa161a9150e7ab7bbfe8eec783)
(br 98
(pk 0 0 0x0)
(br 86
(pk 7 23 0xd7c93b22cae7134e6ebbabb3e685eefd884f6731241afa3b5bd7ec89a96c87a3b1d726f14c29d1ad97be9be63aef05755790e77819ae1abb75be577977f74ab21ed17b8ef6ac535a1889d065b9ae5)
(br 186
(pk 8 31 0xa3947772bf69271219bae289fd6320e543a6faec42293bfaa9729bad902cfae26b7ec4964c9c3bceddd219f7dc7dea05f480e7ab4ef7315da95fb1736baa8ef2931bbb940b4b398fa7dea1b8cda21df9304fdcead63dd933bc6af7e5644ca5143b963202697bcab228eee55be55b4525ee4fb56033f7388b99bad7775937ec86a5553986af1e52b26a8b3ddd66b0f82bbad2b95e34e928b59bf6a12181671016bd54aad1124cb5d851687014d79c72ea9cf8eff071eaa0957dcf71b90f2a90acd4a5f004c7d4ca15164eeebf6433995e0537a982fb1b5e6ac9230c96c9c73afe8a6d6021d17c7d9334f17)
(br 90
(pk 6 17 0x1ece463999356bb37d723799311cda3f2fd89d76d76bd1ea11d7289c961d16aa028b9d4373582a2e0233ef)
(br 58
(pk 6 20 0x3e5ed4a85791bde7554647266ac6af5c8a2bfadaf2846f3dae4ff5a494dd1e3dec80fdc6bf2bdd1e494aca6e5ba28b)
(br 136
(pk 4 7 0x344d643d52d4dd162b03)
(br 84
(pk 5 17 0xea331735cb5cff1791566edbe43dd453f712887a9ca5979364ba4e637a6e6acf70ecd517)
(br 78
(pk 4 6 0x7563d5fb959aa2e228b)
(pk 9 31 0x1cce6a43a187e4acb32d98dcb1282938c77d72ba40e66629b23943acdf5c95e4547f5a6e2e631d72b3526e695429cc5ccc6b787592cdf4df69fe379b68e07180630cc4a399f5873fd371bd171734b0ddda6390b13ac9f57b8b99ad57297c3cdeb93fc3347749142e6350e6d3a91fe81d6668e75b89cca62532d82f55503b39f519bddf8780f1d372ee3c87c9fd0a79737c7170ee40aa38e83569c8b778079735193e1b56192ef04d1faa55329ba99f6fcfa0b0e6d38ca6566e6828bbc73ea8ffa9bb96043cb2bab58322a605d6bbf267583f558e72f76cba61c073ea0a6b24aa817bb1e1d44f781b561d5bc5f94ce58e55fae973d2c0e6bee684c96b7a843f94e9d1cceb081a6e37ba4030a355d4ca61ec8ee97227387fa2fbfc3a0e66796036ac0b8e0ae76668b8893e298660a2494aaaecc4634bf4333921ee46b53149cf2947d932e8a6ef6137dabb7bca9944375bd1772d920b161dd1cc72635bd9394cdf37bdb355594dceb85bde8f31c5f1724d33e251dbcc7feb860f8d4c6c905ca2984e92d63daabaf443a8b3ec78cb57a537873deeb053e8e90c76291d0e4e37a7471ba64331f86e97b28874de7f81a2e9ba3c8a5593ed155966ad5977be4b91fd9d7))))))))))))
(br 117
(br 146
(br 156
(pk 6 13 0x1568ecd9d33ea528f0cfcc372d194cc8a5a6b04adff71342ff58d7a0119beceb04b8aa32d552bd3c017a653910fc75f8cd1751a3cb694a550b086e59bd7ecb4a5eecf)
(pk 9 25 0xa32a840f539dd64521f1e7bfd7ecdb7e011d2cf1cd601213e4fd8dd5eef98542cf0cdc41bec8a1199c4a437f8cfb0cc37393c657d554336b1cc1b86757ddae7cc5c69a28f2cfdd465782c15f77bc56f9acc77d31b28aeaa2f4a559295af6c72da7db96bf75943d4a72accff0f6f9ca330af738a7de897ef70104f3867b2ef9ae52cf5a1ce4e0daa0df32cfceb4aef978ca51611345bbb42ddbd6578245651eca79e8cb6da7d6d5f94acb43bac8167152e380867b2678be333d80a9729f22729c986e0dfdcb3552cc4f1ccada243df6c99b4ef2eb0d11d1984769ad546e2f394b2da3f26786b034ad97bad17c371a3654a55938df21122d9cebe48a712beb7b94bd771eb445f21e4d73a9464e783a37798c93529551581da3edb442a53d04a2dac5d50a940944271e2773c9e1bb0bc67abf2915b3ce1bad661baab96326626a3347b18eb555a141b86787b26dc71e3026b31876fb638d2b61ca6bee36c59ddb36111ec8bd0dfe3145f63ed4656738ac3a67c3779bf64d78d9e31fb94f53f))
(br 136
(pk 8 23 0x4fe688559f38165456ca7cad2795ea31879ea873758d39ccc498ede322fba3cf62b2cea87f87555fa5434766f322d72bc9ea3bbc3dba4296e387f4a770ecf7f44f47c58e199aed3f07fb58e957bd8639cfd0e71322ead8ea54a8d651ffe9699d66d7dbab33e1fb3c3ecfcacdb958561be52a042b2f9e67eb0ca6fcca1babe06b4d8c3f52f48159455ad0de35ce037f39dfe31ca99f5)
(br 101
(pk 8 20 0x3ac73ca3f1b68d4179d2d47d52fc840e1abce8e65aa3aabe6d0d038e7a27b15ea32d75b30ec954fe73eeb8154a74d3cf632d19cca555f7a3c4f648fcf65f10ad06eb8368203f3b562e81d551ea32bcbeefa823f68b9d66d7eadb27573b2aa80e3e8f2d39eee5994aee3fb93d958da5293fafebbe956cbd0e659d18179dd335f09b754eb7e8f3d0c987aca817c63a8d3d2d068b9923b0aa9f834567666038134a4f5983)
(pk 9 36 0x33cf61f746564ab196dafcde2dbbc7b467df719e7e3d0d8b8e650f38378b193e77b8306ebcab6ba45619d7dea770cd9e1af702ce243c43f5f3933aabcd39fcd1399ab3daef7bc3decfead1265587a34b4afa514b2a143fe972c67bde2cf794af4377ecbe7b0d2b6b9161af727cdb3334b45e6a471de3593f0506ca969eea8d7b3e71ea289ea4051d95624e5555ef52f8cf7a95b5778ef750493c64727b6d82b9c35efdd1b3ce4f5286e7ae96d3bbe83eb17c02663a7e434f4673fc9995e146e939911435b953e56815480cb542e73d948c868dc138fd280d2af1801a3b1cf6957399d092a64c28ac37715b41c029a67c642f99dfba4509bdce345de66a45f613bea0ed5b051f5bc77bf75b1ca7de0545873953b8ef1fc371b54110fe3ed774afdb5721a33379476448bbbcbbcec0f95f4a0461c19c41bd24a93fbce91de8b10e11bbdd15662ce632239b2b885473a939dcf9775d2222f8cf6cbf9568d18db45fcab6fdafde6a40133ef96bd18c8dc271fb6eb1e8cf61bd50a5076b557bcf652b7e865f5dd1992a0c2b57fbe5))))
(br 112
(br 126
(br 145
(pk 8 26 0x1d4cd8e8b98c7e33f5e02a33bae55b759725e5af08ba517b270dd2732df39249d65deaf5533f69f21fa53868a08a2e45d4c5456e8c733164c72d92280acd1636b78b32bd546e8d895f69ab7582efb3a83b74cf1127e7aadea5468ba958e1b33cac67b5e8bade3915b6badf202b3e70fd2a62da551cdb4cc334d48bbfb5e51c677e1fa54eac70e06ce60775fa43a5463d49a90b330886d14b92cbeafaf89c554a667dce25c5d24bb1fe676ff7)
(pk 9 28 0x33c679994be45612c1ccfff966ff53ed7c75cdf62c9177aae6f998ff1ffd5ab2eff4e2ef5f6d337eec7db56f4e399bced8de46377ba8e1eba7108ffb2d5b0add791555993ea31ffb664462cf0e717b3459bb7b9b5d7cc3c5f2cd0dbb8be07de7cb8ad9077427d999b7b5ee85b23c38db43c1bf8bd38de4d4a4b49f22e3fd05f37b2390fb40e35b56d70455fea0402ff1f9778d9f24d68fedc977b5c2e715aec943b6d542b5095e5aee710b3a1fab7b3cbbfa6941bcbf39b69ddc50e7b6c7529b71724fdd78a45aa3fa077b8a74c526a2b2e67597ea5422b3bc3bb8a6790fee7b999ee0b2cd2b551fe3603f431f7599a726aa98aa0baccf0a809c5ee8e57c795bcee8e574eb7ed68c5b9cd78c3c8b11607ad65aef70dd2f75bd8e2680b5e66bb4fd937206fde59e63d52ef45f4e845dc95737c56d3a2e071cf9c73dc97eee959322513fc0164dc9bc03a756f19a2e45fdce74c71fa2cef17392cd4ee198d80fa70e67d2b711b2b3e75a26acdf3149f291bcb61610b26bb4099a974fc5d30cff3887672011f25857659447fbdccc4db786fc9eafe53))
(br 156
(pk 8 24 0x29b5e665b3cd152e91cd17519a76b8a53519f1645ea8a76c43fac4d4a4ab0635f76aae9e73e8a80ddcd12a8995639b5e3c96ee26add4b706eb2cf9c71e28d8bb7d78cc8b5d164d4cf45ceea4ac1f2fbac9e43e4b3269d170dade18b14cce745b3c5bec473065da90f21b33cac069a8a6b48b86ea81cc4c565ae7945936d9fbbb6c9d2921e4f95e67945165da4956cc0e6889d21e5799e076acb35ba4534e59ab4bb4d593fa1a3662657acd5ddbfb8e9faf4d97d8d134e85fd159698a132ac791de7ae769)
(br 110
(pk 6 20 0x3afa5df358e7ba3225598cdb26789ff703a2c19a6b9335c4d6cc4a0745afe8e75b880b8aa1)
(br 124
(pk 5 13 0x22c72872d088ef19355f61d5c9e8f437dd73b26b7)
(br 90
(pk 6 17 0x1875bc9a9890e66f964a2f93509560724a2dc88de5d7f06c54490ad1ce1f141b5bfba1ff1cff1d8de87716ab6c3ad7)
(br 102
(pk 8 34 0xa265c88c373cc6cd4ff0fa8ec75fa58cd6f0117d7599662b24a49f6b99ebbd0e7b8fc59990735f33fe2a5332d9d011b6bc67a927cbf2ee1d3504aea61bd70ab1ce17d606ecd35d4b562eeb65f7dfd1bc51c646fde1dc6cef076cf5d8e66ac9a8deeb68bdedb161f8365dfb99e0201f933ae794bb4ab39ac41b1ffa37867de1baa6fb0fcef1ba1ccfedec9130771b3ea98f2c91c99fb574e1cd238b99b5ab06cef239d3f03fb4a44c1bb7a2d95f8a14afb5d8cd441bf722e77b5c9f26a6f251c9ab5f1ca5ef5de379583af6fe8ac2573326a6f2490393e399faef1bceba39689fd77f)
(pk 9 34 0x1d576b767894a5933717d8aab264c9ab2233f6c072e6352df8a68b56a33ec621a89a948ef7fb663ec1cdaa44a6ad68fb3bc6894d9ebb356a31ce2c09ae8ba8d5ef26afdc6c12fd8b9ee7bd9b4ae7bc5bb81ac5c6f293eceb66b4e3ef157c3d4669c2a331de1b459d7dcfbeb3f06ca6e932d894a5d6d76c9ab056533567e1fad2878aa5fabbdc41a2533999e379dc77956c9b648a4945fe4fcc881d166add629f14567569dafaf0b78d8cf7bacdee837425221d4d355b9f569f8fbc56ac39bedaf720d4fb35d67c531464a517ef1ee7eead78cc77b5cfb3e935198b9ad5decdf6dbf9e83906ca6298a9ccf7713dd5e2eb3ceb69cb97714e8d4a29d0836379594afb1f7173f1c5e8f7de260da2ec900b06c39fb9f89492450380949695b8acdf2afe9f67f1bc3b95e3a1d77b6d6ed77be8e0d913009cd4c3601a30dd925971714ee4fc561f8e8be134d57783677db14ddde29e8e21c319a9966f91998fdd9137467ba9bab44210d19e8acee8bb24fce29731e94ddf64a8eec284925aa6773f3fccb69a865ab03f3dd17733a02ae61319babbe7f91542256bc6d778b437b7f4eafe1cc36b31736dd1daf0b)))))))
(br 124
(pk 5 23 0x337b84d904dd3dbf6b7bceae57e1f31caf39c4fe6ad930dadc14eec97d)
(br 113
(br 96
(br 209
(pk 9 29 0x1e26666a5c47326fc9f21715652d11f7c41a879f6648bbc69ddf5564f1c76895f763913db8df867161b8a4879f6dcf69ac3321c6fb234ffb22fac9b439a95a04e1ca4da35d64d6fdaed7edd3ce9ab7595defd9fcd67c8cc377173838fe69d4ab7c3e57a2c9cd90d5ad64b1fe4a5138d21e1f3e55efdaef5c258d02bab89288b6416896f854641a50ddecb4c89b9aef6e8c83371dcaba325ce6391bb4b873f92f29bbde5da9a945de35377bc23bbe5e4170d55e51c594af6f12ef5be29b4436ec4e376941ea8778fbd35abf0fbba43da26b038ef169594dc0dce25d7878dfadf7c5d649a0fb892d4a578ecef8d28b6db2d714be5ae6b738ec0e66055dc730d051bea9d4661a4a52aab186e7cad332d7e8734e4b129352977db2d70dff65f96ebe5419edb252a5febc3448219898f867f4e98dccf971b45b995e75f95d05169c58fe4d51a1cb4cf86e5ff4c15b657b59cd0d72c761f3c8d78fed2b99d46ec66d271e6341b99b5e4a4bb6975e6c90dcb40d2bae3de8b57afdb44e6e94afa8b0cefe5c373c5b65a53aa0ddcd798f2339b9ef177e8ffd5b2d7fd81)
(br 196
(pk 8 23 0xd3e5c46671368d37861e73ea7db6c29eab439851c41c4384eb43ec549934cfb5c71bbdd668c9738b24348782816ef6b4dcdb35ef6d77717ee3726d0e6e20c7714b5c0f68880d46ea9b9ac371b739df199f61c94b973e4b9b57d34c9df9d49c198d8f92eeae443752b192fce6658cc4e1a633bbeed9d4dbf419ecf9f18d197ee9f4364a7d0dff625ee4f6dbd719a8d0a04750d388b9b69844a2b91dfd36df8cd7e929ec771b3581c1f0ae7f78af12bab9c29ea6b2581dce7731df3ef0fdf84ac61db6ceeb970c08f9eab41b8cdec1fd768836db5c8098c172f8595)
(br 222
(pk 9 28 0x1f7ab91526e97386d723b2ae4ed3e8d7561116ed9b71c63ae3740e0653fd866a326aaaa5775aee216fd74c97aac60d1d8458e5325bcdaf198f2b903773a8cc6e7bdb4f6b97394c87ba8a554ccea0e29d673ad7df9541aead6e7db5e66463251884e5cf7fa9722a1a3b0940cf21b866c67bfa47bc1fccb6541e476bc9adcb2d73ae4cf826c4977cb748789409b1d7b5cf3da1b826aa4e6d631cdda3b35cdc1bb5ff67d810e6556e99e7d9badc67bd82ba275d78d9377aa5da2329b9bc25551de29bbd856ef957855cdcfac74a8ca6e644dec2a66494a6ea5c08e7b986e81ee8377e47305c9657f5a312a39f5067d2ef7b555a4bf3c96c63a981a332bd42a7ccb9f596c62b4711b871c97d7f7ecd626ec70d2df5dec7e9686e3c8ed841a733f9f5b79354b2c63d76825caf5250e663929fda2da533d96ea4d6abef26e7cca8373e57)
(pk 8 29 0x2564fe31ddcfff5dd1cc4b060375a5374d61b8e2c63bd52df1522e5cfb3764b9c327c8deb7cae37b8f51c4fb19857edae7cbf925b1b3f3d6cd32776e70fecaebb7398f261712a66f3af7dfb240a144cf53f9ac3325773811f376a57719e711b8cf15037a995ccafc14cb6fdb5ceebb73a940e6b6e8cae16a839b2bb1d57e4d663d2b9cef2e0cc96e6e1d408ec9637be20667463aca8e3766ea1e02e3b95097f23e9bb6d927f5521e75a33bbba014aa9bde4e37c294bf95ccf3d8df1b395e544e250395ea35a4a8626439b193577dce37cd58640855374b9dc977f16a1f24c9fd5febcb2cea6570a971be6b5f81d1663d51935e6e81689f201972f20bb5edb199dd0ef13a87dced782ef30dc039233596db2f27735b1c2a871a57beed))))
(br 87
(br 196
(pk 8 21 0x770d254054d7e2bd85e6d7894c6ed920a02a6c7256fcd586a2ec93f34e17657a8a69625577d44e770d331d6ccb54a536bd3769be65b7b0a766599854dd312dd89f9cfe024b3e7950629a57de6db9c772589f45371b0a60e0fd6d9996ca5aec9054ac86c4e9bb0819fd3516662d1bf6bb681c85ad3e4ddb7cfad7a82713e999eca6cd2cd29c7196df2b368bc4b351b1ce27b6bbe443c0ef1a51ec7787b7169b69f8e705e197)
(pk 9 22 0xc6543f154b0d8942adcdae4aa83760973a947c370f67fe712be56e717dea019b83578ca602d786f54d105014d463a1fea565c0aea9b89cf6970fad3ea5c0f243f013f89cd1fa4bf384fae07b4017e5fb1f7522c0e0433bf3e62e1b953aa6a166624b5caff1e565c5a45e5dfc97c912845a9b4df6bb24140e25e751990f64bdde572ac4e1b612ef9def5181c35aa3acb86995c4497aa06496d4c92d8daef68dfebb9cabde3bcee63a9969ac35c9ec35d64f924c0bae1b458125b2e4aa5f9cf9016e87b5b55e3210696b6c5f26a3cb089bfdbb176672a0ce576d020adf92b25b2a90a99ab518bfaa6bf792abbea3baab6b1fe8d5196fad5b89f7f5c97ea6ea0ceab5eee90f5bbd8b5483bca67b5aab2bb0def102d56cc7ddb752983957097790cb9762fc54674cc0437751b9a6ab442a6a345cfc6bd4c0e7f25afd922e99a5c0be72dc1802970dd14a92a2a9bba816aa37c3))
(br 177
(br 92
(pk 6 24 0x16b74793edf11d89d2b2b2d85b9a9b641269c4d4bbe5daf19596c2ef8cfa966f6789ab16acc96333ecfe39988c824d5a5ca744e1a5da74d5b37f5c530738a3f0ac588b9701751a1b)
(br 102
(pk 7 18 0xb35854a9ba8c35138364d5376bc1b157396b8a7342cb4779af7b1ef4492d8d81cccbe72f9a3865f863f0501bbba2fc3617d5da8d4c970e635e24d54a363bd372bc42eb9ee63741cb5ce73ebce986dab459d35312ed79e376f67c5af7d0d2bc9eb60d837e5d4a06b13f9efe80b06aa5bb1baafad8beee56dab473afb)
(br 42
(pk 6 15 0xee6b3ec9a9e21ce5c978b177d31384415ecfb0edb1d9fe95945d8ec9971a57b092fce061b)
(pk 9 32 0xef1f766d78c57d8cf0c3fa5615d8dd0919f01b716d1c3f93a716a95c74d354b81a6f74e42da7008df3a667d44bad1125f443bf5cd7bd897d98b1d65cf6d11d04efad17c4fcfb529eddf6119a986c873fcfe4ba683a04876243993a9932e1fa99edf64b92f67ae19832cc66d70a04a5dc58b0fc6f9c59a985bfaf32d90f5295e065df32b2053f99773b744aef3504170dd4abb6cb4435459ed87730ad99b1cc55cb864b0342d856f0ef79ec01f9d370e8261cf6a6fa45a6a11b2cf78976eb1d46f1b443569beb30535fc55280ad26a0a7daec8795ea356ca32717ecc4497b73581c972ada21d2bd8ebb02e167177325d67b232c2a61f6b70e9f65d68af059ad49b4df00ec8fb558182815fc534725c44676cd38b34bfbc996dec878b0dbb827320a5c977f3d9adafce75ab20cbd1345df05359f6af09c0bad83ff3f4da20ab2da73a8095e330dc2c9709f9d4a3e7508e38e70a69c36fa2adcc7f771a06ed9a830e0601dba7e6374b5fcefd89caf61294590e172ce16dcd4af91f0f1ceebc53e65c52bd2b0b7307f0931d9abc37eb98baae6270219ec8737736561e757ed87be283ce8b7c86f94b4ef1))))
(br 186
(br 126
(pk 8 25 0x6e6048aee9ec7c96d721e015050e3b62553f1e4aa4b3b8fdfc7d92faaef21c043e1e968ba512ca5f374e485faa4b7d35fdf3ecd7e49167f172bcd7f385f6881748556e450494c0ee593403b6554b1fddd22b1cfcdb77f9c015fc92cd93d4617f527d01d76e8fabf54398a7bf84aa99643b3ee292cba096b81dba00d5f92f23171229ecc7a098e7eeac78f4b19920c7abf8b9bde4d39dc77ebda2c27b45ec81fbeadcee3981d0edd1440874e2be00d57d2cde24b756871fbf80fd48a660e6c72470f95e1cc7ef16cb9c39fe1e63f5655c919b351e50e523c7e4fbd331ba873020722b45ab)
(pk 8 31 0x84c7d10c47c26eb93953f92d176480bde4223379d02e6adf7ce0f9674121efd8854c067d4323fce1779dd918a2e760fb1f09fb63bb8fd8c9a721e212bda231b32912e4c22c20afb34af394def32d94e38a5dd7931dd49553199ffe4c7a50dc73867447c14c992b24fe4d75e1df295af39b892cc74d5b6c32a75f3ad73f8c8ccfb7bfe8c4376bca6fd8a92a1905da2d70ff3a94ee3602e3f51cc60d47c662126af92986e155beaf0d81c736bea8142a2f8d62a4b6b9353e2366ac0be30dc0e39d514c33638aadc12fd8e61d43f7c3efe86ca6db25c5c33d91fd17c99cf927d32f78641bd9f52a9d5fc658ed96882c57b180e7f0d812575edd))
(pk 9 27 0xcdf5f2ab3668bb240d0b5db44f61b298c5cf2e1988a54074baedc47c4b0f07d797e33f31fc3395d709a866f926ac91e4777e265c7e625dff5e1a8efae067b139d7eb098d2a04371c433e7327d0dcd59ed411964aec03cffb00eb5e67b030db9a85b5eea7c8fec922be366257089a73c50b38ba226b8a1daef30e5bf813135ebcf6c32e38c58ee172fc42b7de6275db9ca25fd9a2daf2a0298d371d86c66c7e73205dce03fbef9d433ef81b5e1b0dc3fe7256dafb5caf45cdb621b98cc536efd840d921f85f3331ca96637ce73fecfa970aa2ebf7f1b72b7793f7370fc339564adc9a996daef97d34ebbcec80e01dbbce73abc0baf2a9de739292fa26173acca44a062202d51bbcec981935f797df892aae651037d5b9356bdc87d1b0f2d6454398a57874a5377ed8ed96eb26b75c935770676e972dd2ff52ad796e73cb8982fdbb74ef0d49aad0ce2c5af63fb1c36253dbf6bbc96b5ee23ee8b9d16c2aa0fc677e5fe8a565c0ce5ea8452a57b45ceb964c12b72d31c286dac95259aff64aaa92ad7ef0cc940dabe9)))))
(br 85
(pk 0 0 0x0)
(br 104
(pk 6 33 0x1995db7552b5c2ae5b6ade6364829353f6ee0df27bca0588b06e210f5b443406363b958fcfb13bdc667a5355)
(br 101
(pk 8 34 0x2b336d989dc088dfa1174f1aaf64c02caeccfa7d6267c9a1f25b6f440e19f52d0fe35698b473b48bb687584eef333e6ad8e0b9f8b51795368cc3f9c8d0f81a67f1244d585705ccfbcc08c92b1412b05cccd5b445b72507eacd0990f75df803d6da4d0ae4d5e61f05d84ee19fd4aafe1c4f68a2e2bf696d504de2b95fbeba80a798f6f9f44f2b45d66bf8ff547f43d930ad8bab7bc97ed59cb8718f581db46eb6be8082ebf314deec0b9ead2eda2c9a1d7e43cb566afef86675f9dbe5d4a9403588057ec272332fc7d3c9596e829d39e3ade095dbbb5932ecf143c4f9b81a5549ac641a95f4ad70512e52f8afe703ec764c921254153727)
(br 98
(pk 8 33 0x1c5162749e2b398eefe6e93e8726ff6ecf96740212b71dc1cadbe991458fd0e097c4b4cce81fa485ed2d13cfe92313e44c7f1cd3c85f4be3d62de621c9c44eec1733a0903fb9b6bb13e093105d9312bba44eb6bada256399c5ec24be4b4e2a081597d5bc658e26acb50e04ce90f24cd1279ba9b99174aef13c6bace25a43deef95782675a7bdcaf42de25c856fef93e44c7e3f8dd5a5ce8a79a25bef2199ffddd23d8cc8bbf81d5b217ee131ba094ffa36fd639172a4d0e92bd2db1fa1c35ee4d42f6626a15c5ceebe1eb7c63b48781d6f7ca1d3774e1970dd48854a0b71db6ea532ac4e8fd4be9147307397eb01df89301e4c77fd92e12b701a85cb89d2ad49146c77c25f10a94e3dd6c99e27)
(br 110
(pk 9 36 0x75995f8cae7262e61d34e4f51d8ec2f90dc2a7fcada4d400f77af2cd3b6eb798d9212a6b210e9483bb7f612809fb3fd1eb6751566ffd255b4ca329a8525566f6013adf4cb6c905193fadeb7cc6c774b4eb3570c9615cae9b8a01259f549ba86ec903fecd6b33fc146437d6f70f6ed92a67b682c7586f4d5c3fd802bf17327b3551db5cb64857f6e28c697944d444e41c8a8d96f01cc516635bfd41592493facc7f092bdc88c87d376384d6de6304bad2ceeb589aca894fc6535b6f56385d3126adaeefec09fc397fb196d961e6792fa8eb0e67884d6257ce5bf5bcc6c91ce777d3996c6546155c8458e529ab6cfc438cf566fb6c95ca123f8726595dba38fda5465356d850ff8a2ef95b70c32b94ef148dc2c02cd419327f6029535794c64587fe9f46ce764c2b5f473d997a75c0544b1f1dfdd0cbf802bf31edf0c9ab1c151b4ab6728fcf6ee5f887e4adc3577ccf328106e149abe9d6b721e7b8727c27e507751fbe5c43f196535a2cee3bca2b76d89636fbee33)
(br 137
(pk 0 0 0x0)
(br 125
(pk 9 25 0x7234e0c9c814c50e2af7afdf14f21ec9e51f43728d9af0224b5fa21c8f81fca4f6780ad3fb96f0587345dfdd2daa3b1c057e7cf4d6f1b59acd7149e4933cc753616d9f94729cdc6305688ef6d826ed535fa8e39e9ad068a1d779bc8bf4d10cfd714e65bd687f19fa96279359b9cf3f8db6cfca67b615cf5078edd7acc8bb11dd3cdb3b9c80872037602e0b6d968098f5189af8ef8b189e45e4e53be58799eb3e98488159b5e4b13fad6e8b056ed1ce9660b02ecf008df1f8f105b4f45d413935fd27df7bf1dc39fd21c24771a0ffe87e344e92dac89fa2217d3f119f844f03f21afa0816b87c0de51ecaefcdac9eaf72826bc0b2eacb5f92c3fe6d71ffd1dd9e3badd92dd0096d985d279df5e023c47fe439d1009d3f37d1f92c3ef76d33eef0e4fbdf0faef5fc5dfc36f9af8be53cef6f97)
(br 215
(pk 8 25 0x1a73984c4f490e5dc13b33302eb4c71e28729a578af7b9c4571dcbb0bd862782fe6013bebc7be54b504b0c7ec6586f7696fa4265e498c4f3fe68e472bea6a3bb3cbb0e6b7c15492bfe4e9b3612ab112cc62d8c535df3a4570cc6f89a7e7cc5c6339012ec67e61cdf882cdd159699eca1cc966efc9f36f8dda0b8bafda56cf6155986f95e77ccf5cdb64afdcf72ce93f3bbab0e9c37c2bbccf64b6b873613bb2b5ccd41b78732fc3b7d7f8dec43f4b2836ed7005fedd5bd9204d38c76cdf037df1ea966626aef9ba5799e37f98d7259c82736471bf5e688ebb4f797b19acc8bf7398de61876e58de3f3ab29cc02f32ebab5e1bec977c6a4834ec9d7988d8b83a39259737ed773c779446f198fd6f770ef32ebd6f1de4968ba8205869d3cac3959bc439fb836a833f71de7e6e9c4cf1b7f)
(br 228
(pk 8 25 0x3bce6f9047e249c539bc5a215923973d2ea15c58ef6e1c8d37477c25ba2e1bd17bf4586c7ee7dcb0d1c58dd44c1f75f7039dff0dc8b443ce4945cd7bc358728c4223bd370dae5a2c505173f1ce63f19b24cf4ad50eef64913e1be54af3b8693eccb59d0ad66b9ebb39966e57badf0e687b5e2796bdc95b9491ef271c047e7be2c63d7e8a6c71f991f24c50398dc77519fd3ee137537871e27ce10e69e0886feac91fb08e6a08dd7b4933ede269cbbf6b8cc331f2e724c919d1a966486a8b1c1de8b39bdfe87d4f49259ba6798add665b778959ad8d8733f06ede0087c7e4d02c96511acdf18e887e72bf5bcb62e06fe8f57f)
(br 72
(pk 8 20 0x1b6ceec92b7c494f0fe35d27b33cb727a1e1bc5a63f4c63feb9ef2a0366c88fef9ca15a17f44eddbe2d779d2e78a7b655be7d3e3952a3f3fa78650e34f5050f3e2717e52cf706a7a48eb3f27bd049339976578d393fe708b3198121ec75bd92aa956e85999e177b21ef70ace64918a6dfa072490f1fc59679be5df9826367bd045786d169e06cc3c3a4b1e413758e3f3dbf826a2b7c5c7d2ae1db37)
(pk 9 26 0xb3f79f53e7d39869ce687b936839ae2554c371c07871730e6f68b772cc9e57d239f267acedc87c21989f775bb5e1238970e8b9dce61cc364ffb8ff679c5fc5313e9e2757799f547c805fdae730e78492e2a6e24dde679eeafca3189fcd19afcf9b7b7856011cbb8255650e03b2206b6b57d66daa03befb8361ab3bc662b093b7fe5c51253dd4f6d38fe016bc560942ca6bb7539e509e0edd3dcfe5de5bbccaa09ec2b6e6787304b69a77bd98bb497bbaccf6534eaaaf19e091fc1c73c20e77ef77d6bca9922b750171025ee7d648fc663c93cead764be9c4ac331a731975e6eb5d9224a58cd6659959c5fcc957944bf12b7edb2f27f3fc35aef349374ba4b59fbc6572ceeeb26eb5db69e3f1fcaf388699810cc7f84c9acdc56b8ef27de67f61374af19ed15b2acd4f356717e2aaeb38bdcdd0492db50b27caf1261cf2777809b32cdfde6cf07f49d7db98472db43ba8977e95374662b33c67a7d7781366715bb8a1cc0b11f2936f78b592d))))))))))))))))))
(br 136
(br 114
(br 166
(br 165
(pk 9 31 0x5f479acff0d1f8db0b9dc5d897fc7e08e085686fdb29acffba71b42ecf8be921acef74e647b47cb946321951dd386b23a8e7f98bf9f3d4b47644b5e195331647528d6170e1e628de30c34ff722333d98fa86f193b328f42fb40997dad0c2f93add4a6317d34376bc5624db9a263ce6a265eae3ccfcff6e6cad78ec618de636db04ee510dc7a7f73e43138f7044dab89a7629f923c3f7f1311e76c660a891faf1ac91187ae33fcfeef868fdd7f70e1753547696ddf7c8571fbccfb1384c866367c9779ed1acf42f5b21c32775d177910cbf868d1f924bac9ad927b093aeeff9ff24c7dee6c993e2b7221a970391e867f193b0ee766f1352e37b684417c10ec3b877f8f4b73f3fd963aa88c3f28baf336c6e1daf823fb0390dd4f6ca09d7ab47a3b971ebae1199cd73eff91c3f3b8275eed6091e7626b58b78f32a7c337309ea93e3dda1ab28ad4ac2334f661195243cb91ec88c584f56a845f2d4323)
(br 171
(br 172
(pk 7 22 0x30cc7ceecd6a577dcf2e85337e67f01e0c16d8a447b1f891c5646e446b122aa550715fb8198bfc3409b17714c44494dbcf0966a379924720a9313b82e4df08d3603a950c58174d937e7949b286a93dcf28ebee7de673f943b43ce18ec5714384e1e6155272ee2489620ed79519a7088e1eabfb8a90e43db9fe3b3a6ee898f)
(br 221
(pk 8 27 0x12dfe6b2ea8c5217ecc34c652ff0a813dbe70e51fab187cd0c6b2f9d8a4222b528ee3c1a0d3b3f068ecbf921cd530e137a4effb33596d7c9edc8bad2b2d156cbaf791d2ff1e0784f1610d6feeca072e95f76c21c3cbac90d51aecfe069b08bd3be08d5d496faec3d5337e661153ce84c27a43a5aa258dc7f01feeeac6b519f88cee531db11dc763792cc54392212db9f0ae6b2f85b0a86ea5bf)
(pk 8 26 0x1e6adba40f7786a6b70db6c2550499103b86c2db3d83c48ea398a3f92ccd1e986314de64af8be4dbde1d0cbbcec5f7723d7e479adee272f90ea84fb4878921cd386bdd2e890d4f64624708736970aa25c31ddec6688dee558f21d66bf03b09edb4c2a5cea9b7bb0437bbb04bdd77b352ac7818887baab41a57c71e475a97756a50d4498b63eef22691c57d5358ffe6a5d3de1c194ae858c889decc8fd20a61d6aab6990fd36e79a5cbe489e2e910dae2c14db81cba7b8716926e2a6c3b5f17d3c9c60d4690f1270f1ff6f225db9adcf8478606ffccd7f7f8c9aa7e3589c374b7e2418fef56fee2cfde5ceecaae6105b4c1a771fede4c8addb774e06fb9ef13d58c2a5da9e18a0d2e7e7cb9a3f21e06eaefc7f5d3bab8b1fd694a7a378ed16bf4b9dc7f1e1bccd5fe3b1f91b1)))
(br 177
(br 152
(pk 7 22 0x3cc44bab71867b044cd0c3071ad7c1870e4b5b86d52e76c4f734b657279361744afcf7ab9acf3972a8d3beba2ef0c4bbdcac9ff4799aff069fe6467487bcc0ea3b732ff5e4f6572597d344d552e44407c8fd22aa2c644591e8c7f827eea36256c1735b9e5d2f8cd0cdaa871922c6adcc4fc3ff3501e8eb71fb2a1c95926d19ecc51edf879a75ad2eead9ff80f9332993dd883)
(pk 9 22 0x1eef30a6df5e3fd5694157ed7cab161ff0e555fa12a85cea29494f3a7462ebcc37f4c173f3ccff7721ccb545f55e9a2c170cf4f754d82e0592555ec44dcd6e9be91cd1ec2e1bdf8913ca47beb7d834f9044873689ab8269ff3716973349774d28bb53a05b2f8c3ca64d9b0d52be49227aa2a99be62e5347b7fdc674a2d54125e4130752554f32869b36e5a03dedc35c795c5baa99ac8e7f9691e10cf1ba2225219b85b98ab3b9a7d6e290902eb4e929bb866c58e6a7b04be9a758fb6e68faa277cd2985124975a95b9985d7556e5a619f2e905c27a50704d57617c9342ab74589d2fbf67d89e68b0446274cd24d503cd80e5593a6566ad199319e9a2b3914f99ad59335aa170f3b8cfec837a61174227f80f26c57c21a3fd2cefe6f9153af73df4cd7a58ff27b0dc69b7e1ec90d5f2cb27b3e2e9f8ba173235924101e7ae6ba86dd397c532af0b05ddcb8c8947dd389b7e0b98ccd79bf2174f5737899856e0704bfe1aff01cf67b2e35a248c891dc1e4e3526b93fcba79769d0d722ea69d4730cffad2165524d1e69c0b048f3eb038243487b70f7cb9102c4c352df59ab4efc4fb99546e99225f734cfa935cb3503b913d9fe8586a8eea5a9e2aa27e4fb3d93c1b1))
(br 117
(pk 6 17 0x1dd1957b8d74ecae5ff0c4650b22f719af92881b9e244d6ee2eefd5cccfb9aa5756097d0b7cb2b945cf4f613a8d)
(br 118
(pk 5 19 0x2de857cb7bf249f93d2eca7b2d4d93676c2870dcc6c8e7f9e8c3)
(br 174
(pk 8 22 0x87489acbefe5c6c5bf51c6f2cd48a4c1ae8965392551a2e992becf86f33e11c48ef7035260786f5d0d51cc9d32eba51e8b031bc7fb708ae9ee44b26e09f2321bcf1af4b77295af2f9d22aea2ffbbcd448f17d0f76c625efdcf9cfb3eea32379c367bccfb3586b9ef73b01e190ca3cdf74e7f5de3f832441adfc1a944994476b909d4737855d2f3f722c64a10b893cae2dc49acfdd9f054a2f77704fd5b69af8abdb92dcdfd9686b10c9d57d933abfb9a114bbcc929b2d438e1ee1e1)
(br 152
(pk 4 11 0x17d2fa5df35935cf6d974649e7b55)
(br 169
(pk 6 18 0x3a4be4b3df9ead86bbb9133e0df887a3b282be7b0d037718cbba632c8fb9d0bf1f57149d37e2d9354ac2a175)
(br 105
(pk 6 15 0x311db9e23c1602d7c375984c331e962facd3dbb5282f547a7fad2dc26067a05b106e3263129b77)
(pk 9 25 0x1fe0558fed12216f47b552c7619aad87fbceb65f3ac34ff3352c1bec966135092274ac32f8b6d93fefc15e98b4f09fb0deabdfb100f598ec7bd648fecab9498c7b679e55c3de792ca46e076174dcf8fddd3b9f47b1da62fb6994a24ad97db4dd29602dfb6395c73e627fdf85dbfa11e8982e4d1c3c4e890d2b7fb35e9117f2b974fcf2defbb83dbf0dcbe3271fb4dfb775c63cc370b6e9186132af3c35dd7e69c9e92db2b9d8372fc35b989d06f481c12137a3ed6a5dd44b8f5c60b08eef9558b3e7ec0bf57fdbac9133ee45935284e8ac8ecfb5baec55d52e8fa38aaff1db6c03c2da16beeade76589db60799f0abab315e6488dcb325bd0390b2cdedf9cf9d9fbc2555f9edd384c5f4d0d123cf089ba7aa0784d2e8f2e9f63b2d62eed60be767580b0d154b74c8fd90efbe5fb3a329dcbbb896b5718059a3d6efb26d9772decdf207216a4bf8913d68a44de87f954cfa9b3503caa76056ad2629ffc5307098374d0d775c617ddf6dac26fec34a512a372211dcfe1e18532ae6b056ed36d586ad892c411882c03eae4d2fafe3c7b89613874661259c3c35dc532597fd317dcf5fc3a8e74dad72062292dae31d99))))))))))
(br 154
(br 165
(pk 8 22 0x5d0d1e5cf5f3fc5fbf1471a273da38dc35b8e8d13b62876395ce9224356dc30ec38be3b5298ac68f0741d5f70dfc3f6358f3e0d122be6b3fde68773c5f626f18c873b5117cc69733031b5564319afd719eb37cca5f9983311dadcbf5f0445904b676ad9f6895114b097e5cbf28ea2275b9a5e3f6c1bff63336a258c6d1981f8d7cdafe7edb61aacbbf36c661ada222f93e4bf64e5d09d45b67da85e67ed49fb4d126d1134bafe135ff09e66666f9fefcdb8f0cd0c336303a59a9a6bcdaf0193877913a0e323f20ef58b0c9ccd572e8a31e5af6da689cc6f347a884eabb596742be1e4172faede3529451eb717c864e0eb10871ef1adcec432cccf0861e43ed5bb868f158d51c73718afd9ff733f)
(br 171
(pk 7 22 0x28e617f87fc387f491ff0c49ad664e31fc6f1128e864493d4c30f21a94e451ce4f2346477f0e8c374a6e628de5f5d85b5994e8e37acca7fb75183ce0830c8efe5bd1c34597f8c63961432de3c7fe186fda3a70e1ac8e790deb47fcba8f6c1bc86de6628d7f75bc6b7adc7f070347afd469b9f8271af43fea13f0b625fe7a30dfd840cc51bc3fbf018a97f820d0aed36b1b1)
(pk 9 32 0x28afb08f2dcdd5dbd1221c7b5e0bbf67e1e47fb42181b1a3cfb05d489a51f3074de4b072f3608e9cda19f8de8913eec55bec52967a7bb2c21b0422e7c0f25819f8de3cb5e0b8f73c8ec61bcc6f439c9eec307eb0c72c6fd9482ed78ddf3278de219da243fbb3d3db3eca73c79db369cf2b1a1f98aa505de65f0abab21c69ec227da25fb1cae85947a1dc36d80e3c9a2761ca1966cf8473f323f48e94dda59db89197137e50b09a893bca15a93d80f4383072caeb525297dd3435585f397b7e2f9d2b794cf512c2a3ac3b31db9eda4b6bd95b61ad62bc9cda137ccb0ca13ecd651349be4356d39f537e51a884d067259f489a79a9e784d067fede5a11f4e74bf7ce7e1fed8912928a8edae98c3749adcf5d0ec74bf4b0d7f00ce9b86a54708ed17ce41acfaccd6271b9b409e8e351ec15f8dea3892dccd549fb1a30d46720debf5196e0d1e67ce65c1a061d9bdb67b28a8ea311309fcf6b44b0e58d7ea3b0ba439527f6dd98376d314bed79218ce906b2ca27f6e6270dc34e5fe1d272f93f8904fe37c3fd17223d3bfb1574e123d5c763ed7cf652794977e1a5151c7f8f0dc89cae6df713b1)))
(br 146
(br 206
(pk 8 33 0xefcf10cfb044c8271e479c968119151f9864d9509ea94081ca4f226e04470c8be0423a1dfec983bcdc090ca4c5049e9d8043531b9ec21927218722398ac9ebae463a38be1dcdc797984d844ed93f1ee158dbb8fdcd7989d95726290c47e9c03c8802ee1943b9d1dd463a3f318ec4ed3ab2ea86a1b03874268b31448e1f9e50b1190eff6b8c35c8e4f59ad2606eeed60ba7e1fafb64170dc767aca04c55c9fe6b6ba6829302beb9d3edcf3198a133bb29376b42ea855eec986a8b04a8e393fc56f19e8d068e41e651ac9c969adc54b008e4773f2684d882bfb0f202e7989acb4966f)
(br 198
(pk 6 21 0x9f09898ae7cff5d8f2b8c760e9893c76ca279b92b23bed5f0890ed6036eebebbcae7492cb546d62139e5cf0cf05af29448ee3c8fe44770f31ec60e8d02fd92c0f)
(br 155
(pk 8 26 0x650731ebe157b990c8b2e7adc91c5f2f88d26c8e337a75cebcd464d2d65d3a2580d960c9983c26eca64c888bfe7f9846ae75b9563cf0c3309dee390de669b1730deaa524f0481c5cc086fca5bec9951c3bf6cd44dcab311e57786a4e858240ef74d9343cb6afb9c1e4c97d0b3782bfb3d1a2fdf9ac11adccdc9410101d46a12486d667fb08ab07993586f449edf8aa65eebf26e676e70cb7bfc980b9bd7fb21bc67f6190f3c3b90c8e58208e474d00f32027f90b56cde6b1aee11b189b86632bc97c2a29059c31a9ac07dfbbbdcc6232b2fcf4761a293cbf6c5)
(pk 8 25 0xc5b4c5088b2ead5b73c72e447431772fbd225ad719bc5faa1e88d265b9de6e089d8ee5f218d0f2c601737939498c9b1e308f2861385c6610d4df59af85f611e492db373864e13314ee59d1ae76a8bed61bd8837a931268bbb35f2484efc3621837b73334439bcbee986ac8968b9aa86c229b938be9a13d294ac6d794a245573a1addb3771e7e76878708c786ae766f8763643a794b94262931e61d834643a8d38c891194a48cfe1879c2118ec172eb05e9d34a4c5f235b956519ff99951f73a1df222ddb2e703c38ad73aff0278faa30f2794a865cedc62b1564648274f8651e12c84973eba770c593f770f24d1c8ec56f18c30d41235e50981dce2c9dc68795091e86893b94869bcc81))))
(br 126
(pk 9 28 0xa47b08a8dfc22eea51d989adb4cf82ee6ba4be4d43a6dfc7fa12cd49470e26f38248b74838fb7705c26890e99f3f60df84b64b5efe4d68b9d0b098ad0ec18f1fd45476b8e71a1139c7582a398a06bf47a1cc4ff3b81e6606e4b189e3f3fc9ae2b9e62c20786a1cee06da6f3276ce19dc61ea386fe29b7823b9fae31d94401a93ed576bd76a1bf1db8a51e9812c51ec6b44d7e1072a4d65d55d4a29da4d5866294547ca3b874113164f6db4dd2ed0f282a15861be48be3f23ec6b5e0ef34c528a8e263beb97e3ef6c067ebe2eefc761160a8e510d4498b9214bc504d686db6ef1e35935cf3fdce3f2e9f61fb142bb247d86af8e4c4b0efdfc1ad71c8cc9ec92f913b6c6041bdb6c27b2fe486a3c547ff73e43f4d3693cf5126e973a3c945cf0fc479b327ccdb844f019c9dc3ab9d25bf89ea0e0994ab03c267f25b0d4e983c8a901d7cc9d7529ae3f5facd2493d4a676f)
(br 98
(pk 8 28 0x2700466e4a1c9cde0d7725a8c9a5262e96bfec65b2fa25ced78f03c1de3c76c8e0785434c4a5eea3aa661c9dca449875b995f7e21c07aa274099ae4830e1c3a38dd321ee302e798bcc591d8be340f21edcbae93bb35a4c79874af6e69b2f92cbacd5d2155277e2600d5c23bb24661affb63bb18fe269dc08547f0b8599b36f09b626e933eb0c1a378c3cfb57352667d365d748e98a6daf804ec964dc3a39722f897cbaf76306a1c372933e30d65ba59a98a06774d9f7ae07988371b6371a132fb9e30f58662bf330ccd7820dc9da0de4e5536f257cb565ba4079a9d6ee628be9a011d01a5807084c0f3199f43a8843d26e6875cf25accbfb6b0ccf98bab10f7e5f58667cc76b0565944226b2d6bb26e56f)
(br 174
(br 157
(pk 9 26 0x92ce83a39358c51ac77d2a2861d9909326fa6245267267cb4c6432ddc89eac4d844cf86aae65a558f3581a1924493caf80e57ecde33b969924d6761adf9ee5f1d8a8be2bcee724d137c2a6b6e6fb0b4cec792704e3b21b3a3757c7de4fcc73b732893748efb1ac9c39894f022499b03756b35f17b86af327a9136d6090d4cfba4cf528ca2df25274c746b06f326cf21ac18ecaf47c4864fb150c93867d55f558062386435f70ca1afcbfc8e521331ba55b22cbe23c133136d6337c99e1d2bcffad71436557db7324a244ea50ae10a3e6b3511173147dd1e0324a950e7703babbf2584df3904cc5ae7526b7f4e1b0cee7426cd8cc9b06070da9356c077e03dced861993866032d56d723b6d1730d9451e22a4f713ad30cc2694889c86db989d4a9e9b0794ae50ee926b9eda3b5de453936886a8f6472dfd3968679cc89ee524b586b7b9d2b636a361f32cdd659a93f713a2de66b5f7f)
(br 164
(pk 9 26 0xc8e4581d91d365ccdc86e901e663411c196991c0737738449ea54d90ecdcf36c467219b6d849e9b09a909c586132781b08ecd5d573d7cde0d1506a6ff613b6b9e3c036d8cd497d37bf26c35ce3a3e51297462197e5d5c6265c6961bc9607af97635173a764e5dcdc33e94f21879560c4b01b23afa8b3e0bfee8952854e9dc9452c3911c5f13308579f1bc9e9b12c6ae743797dac7ec37a657313da28ae5471bdcf94df123cdc61f32aedae46f01d1971b3e227ec2a47af8e4d77e1e9d719ac91d9be8e33c9fcba6719adcf8475c7d3057cc25b0de7608e8b159045371a244ff9d3a311bf0f03bd3b38cfe12df3e4b1df0c0affc537f441e027ee06894dabd161e4549bc226f9168678c8cb2666448acde6be248d4cf2e9e49ef88e6a6e9173ccb69cf836bc08e6ebe4fc2bb449f63c549e77e7f0fe4e260cdb49cdd5f87427570ccbf42509ac6b194789d18d61daffecfd8cd281)
(br 105
(pk 0 0 0x0)
(br 133
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 186
(pk 6 26 0x1d3611dbe2a534b64d1dd59bbfe1ab04873ccdd65b23b684b62c9f63b60974124e21e4c0e7f0998a078de124f23a62395c86caf)
(pk 9 24 0x9badbedcfba4c47dafbcc7da1e47a1a851219a6c86a5af2241c788531e65248b52a4b65f598234662a1df229d13726ffa241835551f76181969ba4ee3344975ac5a09d0dfb0302efdbb9acf205c6f4d1dcd6c43c991ac6544773b5d9b708863c8c8989a5ffec22f36d02e65f204a48cc31a11352b0d19cfbf6512d7f16b187368c623c8e9a2871a846ba32f8bac923b73ecde6be5299e13b6c3a511884efebb334aa86ee5a09eaffcffaacf32dfa52b10cfe4d5213826ee2f2910d5cf2facc3350cb72af239bcc12ae2246528c49f731bc91bfe4e8b60b23bcccf159567f05cc64d5d893e73c7af1fc7da68924f1245aae44aac33edc22d7b732733a06e7719bc9eddaf4494588b77c5b2112745a279c26bbbfb222d15be41a85cc5b98cc4da55b867165997f9f0cd8c2652fc68e3c195d448c66652d793c738e9387909c2ec82190ef988673693b9d3cc7923c2e4f0499f4613866792302e8f5294934a21e79e1ddb0cf07b474f9a063cb5e33bf0c90f08eec43b2cccf55cf279accab849ca2bf045b6fb2cd8c8f6226b5b5ee7b687dada15f9b81)))))))
(br 157
(pk 0 0 0x0)
(br 178
(br 165
(pk 8 26 0x358b4b2f93b887198bfaeb55b3c8ab64d16b7bb3fc43c1086b4fdd6d45f21b8440bd5449386a139bdaf31935767d8a2b3527ca18f943a335dcf3fcee1cf4de7b4276d2cfc6d7af88677bf8f13c925f33cfb1991264860c5f47b11b9adc217ceeca627fab6897ed44aa133fde63585cccec02e7233495fb4df3121946b51e558ec746b1bdb4690e0e912a2ee0d124f3c31ad4764b9e87165cfbcc06c8fcd0d0eadca3d30f35b16e1b9399e6326b5ea55db6976a63c0ae64cc3ba9bf311470baf865821d6bd7edaa127a2594ec06b77d984760ae795d9457e8737)
(pk 9 28 0x3fc0737b43b7e1ff0e791540f7faa742dba6ee3688d26553b3cccb09897eeac8605a1d12321d0898ae5cee1c7811bf390aa6ef7164a237a8ec10d0ff1ddf9699466d70df351c034d526793180ee37b8c71e3fc9c03bfb91fe63c213e0989b7f65102393816e71d58a8305595d66615981eaea477da0381a8ffb0197e2a6f19beef463bd08aa2a52a16d4895516e74dc796f936921a89cc576b350c480d377228f099d78c367b459c8b86b8d5605bab088ab4f5d988ed4994574e258d9b85155c18de0b8a2721a07954ed77ee64f709e3c2aa470d40c51395db0a6e66aad81b4e03bf0d933156dca478cdc8738243bdd42c628eee4d3128ad2fff76e273c9efd32adfb509a727b9ee7d0eadb355c64d6d055ee273b12e8ee91dc1e258d612d6098af8dc1ad673c96378746686f0d033a4f252497b9c946b489e726c34c864adbf86f1ac23b0981e2235c450c32118f318ff7e2242b831e61156d9c7475c68f5d5c938ca5d21d2d647da66fa2d73ab95c651a89d20c39431d98c55ed03d7eb7cd46d1a8f5cafdd25f5196acca5af37c9))
(pk 7 21 0x12cbe05835b91bc7fdee6f5573ab914e90bc98ab893fea52b739123509e48be7264a27dcb964992bf82139ac9a1ab284cff1bd5b02218beab927f8046e495c8e5126284d958cc8e511dc39b589371d)))))))))
(br 118
(br 156
(br 52
(pk 6 16 0x66b44555d2b71919a8b31c6cbbcfc1ba309bff8da3c19f5d26f31ca7dcb8de8f7946b7d013d1f8d)
(br 31
(pk 7 23 0x509127d537ea31f66ccbdcf7061d099e8457ddd6bd36e91c9357e621b3d518fc3dc4831ec4ca43235f71c973d51a8ec78f17cf52e8b518180cca1cc76f12e66625bdeb1d49afc641bf48b3f03653780f5bc03cf266637c8ec6f7d47bdc7ebf43)
(pk 9 34 0x6380c4ea15f3cbf0f6509fc6d90e786645fb793e5a7383c7b430ea1d0b2a9d89f2d259bc1fe1b5503c7b2715e3aef1f920977ee3099e73870e2f9bcf27bb14718eccc2763ba42e685a1c6f0791c3b311304c3568b0a910c265f8b386624b653d836bf7e1997cff3d956871db86eeb5c5fc2c8e4d25adf315fcb827b78bf7e43289fe4b3143b2bdc3aa39ed8a1384c0de9b99ce5f3f630de0433158fd0e5f5bee93192cc58e28ad3d5c63de19a7616caf7fa25b9eef89c267a624dfd31808d0abc70ce1d1eb7875577bb28ad472598f2e25fd3ef74fa04fb7e630cb112f2398e971b09c9e644b456a34490d54c5ee7e294fd16c20df8ca257b264943be82bc77b42d1e0cb79d85fa33eddef4320dffcfaff1a2f869a764cab1901fff1ea286aa308afdd2f706f8c8b2b3ea95c1b498c4fc11060f316f7159ab51ad6537fbc8f70fd0edf0996fe38230b0ef238266b2c2a113b65af1b1ee4243087bb778268590c13e915c58eec5989ecc6bf628131b47aaa844e433db2b2d99548a44ebf7a05020de0f1f916225ac75c6e184ef6f727d950bfa297b9eb1c9f18e93011bf1)))
(br 126
(pk 9 30 0x1ad796ed375ff27b2b1e8405d798ba4d62f86bd3b4eb966607a8e1376b5e6d5f2246965b12ad1febadcf36a58e5ec5f7d45a8c56b76ac623331bd062c615f56eb91310e8a710fd6f7537827ea3ae3aa87109c48b5ae79b52dcf8ac04720ab71b58adc7202c67dd78b56e02664f65525c61bee36a24cd8e1d51c0f5c9492c6f1d9eeb86d8bfab92ad84f4db123346f5de3df4ea331cf79be0df715adc2e79724612a8985e736b0b5e07e7b38d0b9daf7b853d5f04d14c7d731f2a16a38c63ff6dc9b4ec9622e08d8fa4da9da4e314bc4c4d6ead659c4fad5bfe2b0cdaf892797c079f8e45965017386efc7fce2eb523fea53c56a57144f5f6cb2b9cc7651fa97dcd603672dae9b9356e78917312f76f077445ff3ff73f4d5b645973c59f4ecb963648e512d75bdeec78f)
(br 174
(br 186
(pk 7 25 0x664d2440af94ba4cf92cc4e733ec607861fb4de427c1039d58b74bcc66be86b920ce6ff0cc9f18865678e6c7173dc944f1850e5e32f9549d2436738e81af39cfa26aca2a515bc6fbeec7)
(br 165
(pk 7 19 0xc9b662de6325f59af93dd5dc63791d30a2ca66e223751f48e738528adcaa89376ef2ef2a87306bbc44a43a62512d5b9591f4647ffc4355cdf2ab9d376c9bab766faef44875241e4be22d61b)
(br 167
(pk 6 19 0x66f8efa5ceb97fc0d42c944988d5f0c64117d50b1d13543664450c596b25cec770c640f26295becc5f7d030b28f2d4dc3a3bc94498b1c36562dee9098ac66da63cedd)
(pk 9 25 0x3964d0e92ce7b4c45f9b818de11322312f9b52f9d6619f5f0b214223b218bfb7dc26ed25ec89a5f5c8dee7c9607d2552684cf37b8758e628f45964c709f492ce405aa063257dd59944b64b0d2c5f5a664f48ecc509989491f16662d552186eacd0c5f2744be48b3317de3ce73ec9ddbbcee8d8118b03520edf21cea8cf3bc6a5f73471ede191356f74c587496b3077e4c98f02d29ff5f3139c14ccc2c939c2d51d3cf7786d8e1997c644252d7a94c45f0daaa24298a6bcbe6252a5b92dec9570ff72e60beaa3214cc9ab90c9cf55dd030e945a2b9478ece50ec70bfce4bda3a56f93c664dd50f2d675f9bab649b2679ede53c326e36ba51fdd44814cc9f36ebf9ca4e9aa325ce89537dddbb10d5467dcb7aec27b2056741aade4f5198a1d08a951c6c178d8e451b06673af90d0b2931428162c6f4df440842f393e52f191496b796dc608a8916d1193b17d8b5626d0d6ed7bdd1223edea445dbccc9621dde5d2dfce29136396f5f31deeee9748a5f2196f3366625615a1cc131073ff9e3722eec8a4acab93b5e9c66cdffa0cdd2390a891d9b38ec22b7a7290ea3df53763))))
(br 186
(pk 9 38 0x647026b39d2cb9e7914d59371b1bdd24d03cf63586fa749b998e4891ca1c8a7b244d603b4897bcd8370cae427b4723dd7ca426c23b330d92d372c8734f997c6065acf4dc328bbe67d5b749747903d49b9f31474ccafa1c861e40922133fcd7cb311ec6537f47daaeac9e3944b5c6428996d56cc573cff3127c5978c094237633ea6cff31886fb37739587418f0b6b73269ac7b3cb298beb4ea250e14ab0d48ab95262b19c73d3dc1313b0bd72d99d2bdc55f449a773dd649639efff356a52ac6516759ee6e9baa7be4d72ee8e73dcdd363ed54db5df26ebad931ca258fff42dee8613a24e7a195433122ffb9ab3de72a899eec6393fe4fe387485b23ffcfaf176f637b0956ab94891a8bb8b65a11ebfea4517d1cd94ac433df1e4873e4938ca6f8e5ae3d03b44dcc97f449a629b6e4c664a1829cf36f18f5a3ee014dcac7b0ec7c1)
(pk 9 37 0x6114b0b960797d1fb5cf55e37fc42d7a160f4b2e99998c3a078e6b4a2e97bb6595166218e3763d165923f6b9eaa6dee079966a1e4cb5e5d1107932be43fb8d669321f37de9c365103dd273e872dc8e42c79c132d9ee6beadbe4d087554173cd90ea42cbfecac501f9a90ec4227694b9f1cf98cd82040790f239a857dee3ddbcf7492c8793219d3cf8d94a6a81989984c9ac1c70661f9636ba4a2e758754c2659a81a2de9d8202c639ccc742864792b0a5138e098c92cc543b961d7b73c7b016bd1ea4dd3826263b1a16e7a39363fe3cc48b336c8ad377b8873a63990fd5b4ea2ea90d91d4ca2b4ca1cd6b04877b11638b74419c3fa72dfcdf3dfa3e98968e479458b2d772c4d924c9740f639698a52cd5f4a61477b4f5837239c623c8b6a9d39be6da4d94a2c1216a642ee30e7962d1d87369cf5408570d47258ec5642d1663f58e557ab93784dd1e64c67b0d9e8ed82fb546e6d3ead191ca931e96487021b739f705722b0defc369947cdfc77b73b043af4e717563b3d288deb2c9c6396ca16fa2b66a02b9c9)))))
(br 110
(br 126
(br 167
(br 133
(pk 8 40 0x1d22cb7f13fcefe8b278e4c4796e1e8f47184cbe593f389ab0d9adc377c960fdfc96a503f68c37221d36e49d5fe1cbd3d8596abea3f313dc1188f2399edc89a7fa94c47e7bb63e7ab6a85127aaa2133638a47edb0ffa9efd03f7f218722cc952faab9450c592c3ae58b2da386fe79965826f63b286d72db771fe5cb1d9534ba7d9c50e6b19aa9d22b89b79669f21f83d09c56eb3505d69b739e92516c9d9)
(br 211
(pk 8 23 0x15624f4c409b459653785b18c2dd23dfa3350822796bc6d3f6492d77a85af7f39c1e7d8b21df5ec858593f1b0b23fc75c9947f6f31cc77b1bc097a3c62e5408ed0e5e8ffcb1e8166fb6dff36f28f6e58e6d8d8e25c964fc1b3d955275988da04fe9a957d0d6534be71278b27e7de7caf17c846e85cc613e55be257be4424feb3276d73a0580a9329b49fd653671159baba608e27edb7d07161e97dd)
(pk 9 27 0xba3bfdd9b2f9ad424b37466a519efb1df7da6d4a6eb284752667cff3d90b9ccf1ca54a49625b1ee98e39ef9ba19ec40e9b7d82c9c8fd5e1d27ed5ae422f96db279c6bca3eea80b9bad595e627ded52867d29893c1befba101d2afa52215571496a514d0b8961988bf4266189c8e211cfd9233749feff9d392a10a1e9bd93ba21023131836fe39b9cf66b2f9d4fa7f3f38bb5923195ce9cb97717409baaae9ebc26b11e5af553d649736f01895984a9fb0439fd3ed95cb64a26e4ff861897d3526da17496fa85d31c97ccc313350bfc2e874ffba1c9dfe5b1fca86296493193e9b10c4f519d44d98b2c73d5d275b32f9c5b512077f3ba1cbf8e61ca95db4be8960888e9bc47ec1021cea8323c3fd722cd583161ff2d666239164ffbebf83c6274d12079f6076acfe03ea8240392b3e72e5ecfa66b2ac9017a1e9ff6f4ae38ff7d03ddd1cb25b76c3152d79c536f9047d95072f81e33cc4fd82e935e9b5281f68e26687b9045075e579af67961e4f06ac6ce62b2ac9f0e62c0767be2711af43c37df1f32bca9d4f52798ae1f8e4ef362693de8b77c4af27c127a2b524222e6d2449890794dd904341259349efb134217daf89f66a5eb)))
(br 157
(pk 8 26 0x5d8704cf9137c2a23b6584f1374be17fa7b4a6f9f855ab9fc4889554df69ee4811ccf925b26ea27a7416b8e91fadd0e2f36f9efc9cec69ae93f3fd793a6a5958e1b3d43953aba775ec53c8cd8559fe09365e62ce4774f414f6645419bf30dbd239293fc26c1f93dd9a0fdb5ee7a5f45bce6dac15b1a79362944b1acd1bd825d2fbb8e9553f2f87fef2a3dcbeaa7eda4b30aaf820543f39946d2a609ffcb154fe8e7714b0b644b8b378abc70dec7d70f207057b0f2b8de8f9448e4eacf21f577393c0a921559aba6619ea0ba9fb25825d55613db5e94da3f2915b29dcf5b2fb)
(br 152
(pk 8 28 0x16582cb69afa97d9a934fdd2045cfba4da722ef2c04367e015f19b29fe1472c1f473a8e9eceaca7f81c17768be668bea3a4cdcb13af79079cbb9d22db34614157b3dfd3833e7a3c394433c9324de896b87e0f4493e8b5ceb299737ce3d546eb038c3daf28875b43637aab5c9aa3a5866aff3d9a74def3da6210c4acb7a766f8e9ea66754b0fc4b7bf507b28524b1fb64bf1673e5f7b88405df74f5177d3c39ffa382393f4897d42d6eca3f64e39f4d7c77a3d77)
(br 177
(pk 9 26 0x116b9438fc9a0731b65ee6db2624558fda740ff9775b66efd1cb9fd26df98079c45a5b65d64d679d6c943cc91f98d82116cfe44fb648ffeafa2d3437d499f64915875cb1c955f4fa220722e1c87c1e44c67747ec88bbb245bfdcf367d3eb566344aa9420472c76debc08c381ea398c77db63ae4597ff267bae588cf89bebc09dc0e7a2c9d6c6e73103d36b97b35e3f1b324ccb9439f61bd75c31c8ba04590e87d813f72dcf1e4e944e487e6b27d4d9b00e7e87648e7045d304fcc59e3133ea722eb0dba8163922cfcf6aa4b7c4ebaf33cfa667df7099c8beceb934a26bab2a2dc35c91674f58772204bdaa8c40863aff31f79203cccc2a391773f403fa87e9b4d01e8bc2bbdce7d84c44337347373bcc75a99b21fdcfb30ebf6c44999f67b1cbccf9625bf36298b578114d678c2fb13684721cfbd28aa6687648e4047ebe7cbacf100b75e67c98a6ba4eb678b4d2271694af0443ff91517f24e2b19f5164fcd9366339baf39ee850f205c17964b2f98ae7974db7f874ee8b1bcd67a07ae42ac7d7)
(pk 8 30 0x3dc558ccd3bfecad766f9fe4d310cc2e382c9884ca92acf96f72165923327c9f42674a2e78e572ee9fe7a4d3172f1c95633ec63324cc3ac127c9afae59a7892559f18df61dec1ff2cca998f7aea4d94c55c9eb046c0bce059c76092ccf935aeeeb5e62be37a935c9e83c9543b2b2473162e50b0af4ee5a932598c6f1735de53a8d6e0903a1d92db45be9cf667eea3a7a86095844a77399d27fab6d166659af9ad726dfd3050e5f59a8e6b5cbadfe17cfd345faa156795963355c90f233d763c78aaa4c7e2b31a16be3d27f1c723cae5aeca2cb961b7736d554a48b91159f67b616bd5b2dd4a1db27a3f4481)))))
(br 156
(br 154
(pk 8 24 0xe1f74de62c4d63cab6331c97cac73bf7b90b43008c71ff619ae35b98a2c9452b239c78676f47b1de2892acba4b61198c51bca2c4d7fecd94335a38cbe7e19afc02861d448e6c212df38c78914afddb92fcfdb101ca1998bd8c9b1dac97dc3295c2212dbe463123de15cc385f3c98bf6f9449758ee925ae47fb61e4c4be7fadec60dec4e45499feeeb2acc61b4e9471c2b5f32dc9a761cc7c21117cffe8b8fe8b2e187572075bc4d59df8097c2b7dbdca4c647edbd)
(pk 9 29 0x62774dbdd84861bb352eedb9136cde73c39fe3ce2dce14cd1267d72739ad0b22c265f0a3904fca273c72339b1ac7286a110c0de16f921bddb3ce3589be7e55f19ab3fe367fd4ae12cb2ef9ad91e2cb8cac1cc5a8c7892858de09089ff8b1cfee5c8498d956e1aaade3c56a4d85129b289e9ce4fd73b65990d6c23f0dcc847f6748e92f945e622b9b2c5a716ab6f1b666e456f7ec62363a7b8a15de895552b99f74829ce86f13565136e2ce9b7b0a6cbec63590b29187b37c86775f3ce1646e3c5689096ccdfaae1df85f23c86b973fe76c7ebf1cc6b2b3560447e36bfeeb26c20add27e1f97342daf5fb265792413126544d528e38d67fccf29316bc26871ad7d84fb50b65c321bf62fe53f63a50988d88713b6b2d7e043985cc39a36bb9e5f3269650a2ccdaf0dc123bae7edcd86524ee17f6c0ffca3f19a70b3ce6df484432561d5bcc6bf7b117658b90bf1ed9dbff8440488ae72b58774a25f6543ffcab1cd71b5a3c2252d59b67b08f486ac8663b90899eb8c43db788f7121ab7b1cd6e0955c731fdc8f6cb6cfc8b2bfa19e42ccd6f5c98d7e6acfb15c7bd))
(br 102
(br 98
(pk 7 22 0x36ce6b377673ac2b79fd920dcc6fac97222b7ba7c18d3eee39c723d93ef23bf2c3bb0b7516f79314cf3562b13ae58123f047ee936db2cfefac919b7492da526ace267b96a56175a2c222b28e6a13c38377eca4f24febf6bbe9f66ac66c12894baccf070a5b63c66c11bb926d10c4be9ab7bacc566f)
(br 166
(pk 7 29 0xfd1e7f2acc12b33a1fe6a1879238f65cc0e7fd3ea4d73ab8d926eb6aef1cddf13e398568e7fcda9b8b16fb47edd2ae0e511ccf7b63ff173723c0b2887eec7116daa3599ed0ec3b6d3a9b988438b6d1cc0ec27b33a0f37456caf763bb8625119c71eee0fd8e9d6d3a7920f27d71a8e071cd95eed5816d82e9a1c4e39856a20ad0936cf7ee2cefd239ec3f1cc1ebbc1cdee8ef711)
(br 178
(pk 8 29 0x3f7e67b88e4b0944e446ea12592403cb25da4c78fe1e7de4969bd38594b7fca25defecd63ce7dce3312459b6fddc7f0efe3322a22547da7728a686589fe194db698ba4fe64c4eb859c71b4cafcff310abd83bc78ddd2892f9754721b1cf63f3fcccbbcf662c2331f9dc2c8dd8c67e0947369f9ae721bba4ada8b96cd58244999dc9a62d626854eb8f60ae37bb091e6448b13fcc6c7358fe1c6b143ff24845ef27ec659e25d38859ef9a73c8d3e566a0e62b91c7fcccf145bf7411ac9cd9b2dccd9adbe7ed48647e724db3c8919c728c9237974723ce4b04c660fb8890939b332e8667ec164bce89f57b9e27ce5ce63307dc73430a3694621e99ae3c63ff29c0e2ad24cf759f627dcd1135ce62846f94498928f0892a206eb7cb2497b6081)
(pk 8 29 0xb27b9242a66537c32c128b085cc8b111239bc5da4c67dacb3390f3a74c2be26bfe219597cc5cf1992dfc331c8523dce72e26de449fd9211f73f3ff12c255afcfe69d37458e42267bf7ceca8f870cc3ccdbdea74b78141ec3b43cb2210bf7e70a8af9109d4ddce8647f46633dc2aa31c91622373c635e4a2c61798662a64b23ff362fa25d269d92791c8e6ce867e9cfe19e658887dbcb0cf9c334931bd80f07262daa333a7e871bc9631a13ca8ed732439320bbdafc6b1b98d6f24bdc3f45b2bf886ab3adb50e1129d95462b33a27cf627546ca42638947dde714fd86f2acc63f9d73aa3396f65177d940839749642644bfb86b79d3924d31b050e67bd3867b5cbc70a42aa303cd6a11177))))
(br 166
(pk 8 31 0xfd1e9bb1cd6b8d4999d77d921fed27da6f808ab269dfd8205292692e1ca245a6e0460d59a4719f674731136d3747bfec72e6897b9b49c795fde669c4dbf33e12d9ab7751e7983c4d623086a7ec51cc314fd459230cab2512f8de11317043f2f983dd1cca2fd87e0798bf9ab21ffc2fe0884043f37aadc8b1cffeacdf3d1a74656e9b1f93de9cab8b11675c48551f4981c65a747e4307b2a1dff6d8f7dd9beee057b8cdca8e7b)
(br 96
(pk 9 31 0x51cfef1b39d3198aa4ccf97ca22e664132d8debbc22b91fdd49d0744b6bf3568b0f226e0516a4d9be6331db3aa197c00ede6f938d0b08df805dc02634700e471cb5f97e9a63d549a8e777f28949dcc38a6de049db73e629982bb4be42fba6d63315966bc334ef2d4787158876f386d59b3ce43b6adee5b9c565f78cd59bc1e61ee43614173e7c90bff1ed9b2e2f73563944b9c0a85c3ae336d465dfb2715865f19e490b28fe35c6c933f73a0df2ca23ba2cd6c95bc9c6e7596871bc22bfb93206ccc51f6f75aea578daf75b9e526366a1d28b08e65f34e4fc972ce2368e97d49bc68709d6b1902013300df97316064e68e6b1cce2e1b3526988cd16fe3c6371b10ddd2e98d429b310a8744eae42ed916d5f226d8141d01db6473126f7e75017f8778ca38cd91c9c6625cca26d6d937bf3797e9b82c58eaf181fd9ce1998fa8472e9c8dfa19b792147928bdb1736b9459be7f31afce251c09936ee42ae1dab3b8646cb22c35fade31895264d271a8e1133ed7c398c0be35c864bf9277c7)
(br 182
(pk 6 29 0x142394786624b2fd8a0edbc66359463cc605e7859fd85943ea72f4e9ab224c3cead38fe314cc62dbd7e0f0b33710d7c26526222cedeee7e7b014c667d7e3665aec93d)
(br 90
(br 210
(pk 8 21 0x116398cc96b90dd6f5f854927f89a5f136def74d9f62f9cd928675c482caace49176f5c8082fa19f87e4e37925eeb7ae63c3761320fc0adef3199f667d7219399edd27f86f470120572bf17d6f2189a8f55974bf9ee1761459f9eecdae01e9f526db1cc91439ab3d95ed7458505dbf3f3a811cccf6d6da8e7b3564b60b5c37fd90e3502a2cba9b25896647f0155c02f77c4cf714c86c967e0350a7ec10db0826de26c47c9136b2e2fac5960249969b9f3904d5b960df488062c3505399edafdd3d)
(br 174
(br 95
(pk 7 22 0x3de3d779a70386a79048be86320f481ee598c15f133eaebf5bd163ad93432bc2a62673ac98849d1244ffc0e05df644849d59e318b7f2fdd65a666ad6678fe04429b97fcd6087497fb13ef880f9b95e270ae1)
(br 225
(pk 8 22 0xfdbf615360739775b48b77537c9324930e6ae24473d227a6fac74efdd2165d5b5d3dd4dd3419a9a277ec5d0acf13c434fbec7d82f3ceb8447877ab101d2c9b6315605ea7fe3c65f21cf5eab887840bcdcb7de6eacba793abf937752d36204478179855cb0e98d92078024b893199055f9987f9b4399e4dc58871e505699ac27de22a05496cbdc4e4b3ec9b8939a8b72cc88b32676f)
(pk 9 27 0xd69b7f2fcd6627df573dc31cd55b04d6e18125814cc8902964c9fb5f82b3c3273e063c26b93acea62da639ee9f675e7924777ae6ceae24b3353143ac3023f9d3fb5c6cdf5ca1c15ac558ccdc5bf7e05fa45d0255e6e493ec971274baafccccd57eb0c9633678565f8b0c2e04b224770ce7f5e64c4c961574ae63ceafde1537c2ffaa9bec63f9123263258de67e4dd4bfee616bc67bf61412b93182e89da5a6b0dcd25924649e9b19be7a6ab8251c65f9749232b0c963373db5fc2639ba42a1880bf855cb098defb264cf37485667e4dd304d9626c289be92f8ce83cb0ad9103856737a62cb9da0ae16cdbc19bdd0544a6e39825d2da2e65ba7cee839f6c39274dcd1ba67cd8249b3c8cf330fe9f0d429375fbab27922f37750e6432369e4cf648266fce86333858fe9b82909e9ce631adec942c87be4656f884cfc79b25dc25bfee5f43)))
(pk 8 25 0x3c07f742ad3a85b6f0fcccf3ecc408e4c98e865749049645e0bdc8f0dd7e661cf48f5828b315fb18e6f4dfe02e66630ea2c042984794326c4f6c4499bf8676f10cfda3d6f70c6205e25fc8f630cd0c8f558f60bf77fe47b4e5f98c665590c6a19916ab35601eea241c430e42aeedf92cc67daf8799eb7a2442f7198488bee8f6e592dd5bf90b8fd79b46799e1ea586396d9fc8f1933c0b045c712669bd1c358553756dd20bb356474792cf5857fb58218d8f5b9)))
(pk 9 29 0x18ac8bf4fb2444c9d3a45b2221dbcc3122dea4871e4d8e817641b2e664bf6628918df9d76f1bc544fabc528f7ec15248917fbbee9b984668c6c8b23272f333daf05c89bf2e90dfb19f92c263e9c5f02dbca4926647b186be3c6dfb2bc929ba2408877783cbcce4f3b798a2cbbf356597fc172fbd385c999f326c41659a94eff1ee799331c1175cf479820b65b2d97f828979975cb18781ca0c71b355c6e7a9be0a4e860f0c25b73de62cb35537c61eb8d5679859c9ac3024b0bf93630ab071d0aba098cceb0874c51c65f9b863433328839c49f6cd4c41710ccc04bf2affbd7886d39c4438f10d37efb2057da3ffecc1bf2fce4f3eb1e403d5be43944f48a417558fefb73d3601624d99ee7b88cf1340b5f1e0eb191fee2fe6d0c9673c3ee6c0efec105b79120a6623f502cbfa19c35bc5931afcfb758fd9e4c57fc925f28bf92cba2e94624f763d46437667e7b3d))))))))
(br 117
(br 146
(pk 9 30 0x13e751f7ce02fbca28453f8b5383995ad0fe8e0b3e3a37fc4e81e7b0b5eddc1640991159ce8a2b5ff5cb0fd0f6ee3212db9103d8ea3914ab73eb87f0b438562fbc6dd33e3926b2bb960b26e8376dcb1d99b180694eb1619b0cd8a38e69b45bbaf7f4696ccd48c731b9d16bca1d72e58ed37d71efce6363a6cc9f456d3a6eb96b97bbb89ae7bf31d16874ddf5d7e7285f37566f76c9f805163c273ed42b322a2d849f2d1bc9f93f443694fd39a1c33c244b1b96314fd82e99448f3b1e4591c869ff7394b165abbc9ab1f8e61088eb9d8f3b9ac9e64121cbf3718cacdbe44b2527958265fa16d2be4ee3b612927a6e61fbb427a9479a4c689ea55c6bf191cb6d47068cb6ccdec6d9ec9bbbaf9b66635d1cf95a0cb58cb7374f0663e9485fd308ec79dac11fd1810a7e8c7871c3c833a6659c760bea8e3a96ccd36e793dad65b966d35eb8ba77ccd8cf3511b4098cc1012b3928c6672094ef9ca4d9ac5917df71cc132b9d1126c5650769f9b63f72c05e62fb18b98d0a1c83c85331dfbd5)
(pk 9 24 0x7f88a7c934bad7c20cfaf980bd909e8b410fe3ce2ad539d7280a7e1ad1648c8e5966c336e91e0b1247d1cc32a2714fee50536fb366cc73002b53c0f3d82235c5a248936dd9ba39bcdec16cddca664499116b59694f35297c6b6eabcc922c2c9599bcdb54aca610aeccfe55b74fb299b0c9ff449993cf1225bb2a225ed8c7b631bdb6c135bccbbf240ea5653ee6cc92e639b96f1808d09f3ec9b8b1cde75e31113a539d6b4fc374e6daa5f709e3c81e1ad652559697608d18c31bc3fa1330e64e1ce245b4116c59417d8dd5784f5d99a55123fc7305ee5a8ba5176fb9b6ac211bcaef50ed81c39bad3eb328fc68b0161f912a3b77e2d719ecdd0565158ee2227a6f840cf262c7663292acba35d267d9fe3443bda6f8e186fe22f2b1d9be55a827f5a1865f674e217e1ea0bab36e48cebf8b4cc2647b19937180f6ac7b6e9b5f6533605f719fb96adf3ec9ea515a2c3999a27c1cc6c10e1e04abaac74a7d16638d1ff37c1a0f1fedf316b626e737b324c50d2bd42b7cfb45b4ae31b3e2f9380b048433525fba40799809ee4e5267ceeef0ac0f35a8fd309ff3996a2407f33ec9e27cbb7dcdf3d5))
(br 113
(br 126
(br 112
(pk 6 15 0x1ccc9e285b17f4b7aada5b778b267ae5a2b77ff6c67b567d453ab8ae2010e6cf1b156fc221d1e4be6301639c4fe262a9d37539fd639fdb7af)
(br 106
(pk 8 20 0x62915a2ca613e768103c267b05ccb23f72ccd7265ea012922bad0473ea1173549867cb313a9d945d20781a73165d2f792942ce2679f8be4b518b3a2775cbf9723f08a6e279fce6db60b964b6b9dd0bc712db67b3b96588b857c0654c221590295751faf90f229c572cb160cc7fd48b0274baaf87f72130fcf6db7703c8b19e7374916f67122b86219517f1efc4f553c582b3689c57e4ac58352c95d7a5)
(br 102
(pk 9 30 0x1cb6735842635c57a75b854314bed3ab745b5fb4335bb3cc94dd468b17c2bea1cf1cdf00fa74a8adaf9124b089349e62645fc7f0215116f16393ff4c967a6e35ecdd14610ffcdd715f2bf015f2ac7637adf1f80f5642feda78044c1351e6a0d629f7d3992db1bc7f8e7d09caa1dab1b4f64f198fc0e357b6876396fd7fc3a47bb2c2be999177ed78ed826227be9f95bda5122e6ee5af8ff186c8e8708b963786b057e1f96fd130e6dd17f5c1e749cd7716b37a71e415239bc9a713a511bd6e5a0751cc6db72cdd7fcce366f8f2a398c7edb28989bb2a021ac7164feee0d16bd8dea38a76cf95e4fec71af09bb940457cccc566f9b6bb27ce9c5988efe877357f48445bbb96a38ec7929788de3db1e540a33efd8e953f042175ccdf638f2628cc2f99bde48be6ded0252817fecafe19ebe7f0c82fe4b1d885f4e617345d2991c96d77d3180854c5ec3f9cd48f79468dd33c5f4fa1c4fe3879da7f016529336ef)
(pk 8 25 0x259347f3e76b12ff513daef61ed7cdb0e710a7d77061bde39f25a524f112ef389ec29d3a797d8e342cbab56a536c147b8727beebc5f2af09f411bfb91897243888f20b4769dcbf021ad7058b13ffe30c9f126fec2f79389ab715f4f9ca870480a5f8730580fdd79c5ae3335fd4af10acc9f161fd3c26e94dc6f089ab5c9f3b596ef16d289fc73fe19f1439973ff8917fc55f093e913d5e0d0cc0624841afb048667fcad722ecc02cadb4af6751ccc88c3050381e0dffa6e13616e8661ddfb080b23845d46f22dd7647f2a3f82af76e448cc26cdf3f8856675608100bd97f72d72e58c7b0aa51fba68d1402db63adca35bedc9))))
(br 102
(br 146
(pk 8 33 0x14756da21582cada8b586b2d9a84426e589c642bdae1c9a0c53915fc2662af35f8d6ee35a586549cdd1e0506fb58c8b1dd3e074794e9b8eec2058842addcfb47bcd8e114dd46cf5a290ad27f43599a3d373b92de674c67fd5d5f9f8376d18b875c8f191f837776d3b3298daeffbbe8f268ecbac75106e1e595f6d52b049a6372c284e7e133b9e4156d65050c5c71929d16675cb3b99040edb1baca2a663f1a044cf5b9f626fa33c9c67bbb2879c27fcfb13be83cc793d9ec232394f9bf44ad04c9e0a33608fceec221bb0f27231fb427164ec34a38a32cb6a2df4c347526e457c78cca2c685945c38be67db4fc0d33828f9b81)
(br 140
(pk 6 29 0x7329cbb115decdf03a24fb651d8af7b789f685647dd268914e51f64e84eaaccf0a9ab309f67e1ccf66ad9512a7039fe341916c0fc7085baa32d5c65101e8ff4796b8b287)
(pk 9 31 0xd666f93e358fef63f1cd6ec11bdc36128a91c6b1fafd0ed5ad1aca33f5bc59b71cdb95169b4e2c6ad47db31fd39a7769c823b7719e3163ed95b8b5d3b860f192f637e89f650b5fe950df194372fa554b77d263cb0988c4be663775ec1db78c591565dc7f16e59b63f7f2fcc89f08b081cd58c33d9fe3f1a5de6f6b8a8c42ced8c70b822539c8257f4bc64f1cca739055b7b3a68d0eb2c87cabe3d83b6949982ca557f5ca3e08be3772c332f99f6bc6f09ba5f4d79251d8cc929cc6213f956d11a28c66325f72c0f616b3f067b61d3b666ad945cd59afac336d89b5f66dc48c5346f01fae199ecdb3f1a7dc117c6ee58be891f99150cdf46417254660f08b96cd50e210d1575b6bcceb047e6bf8abb31c591619059e998b868952b44ccff939fd955b151082a376098cd5b96362f810a0cf31288ec7eba764ab66d53b7f46e9642cb6bf86663e1843b4efd45b25a2d7b076fa467b8a2ef0dd9ed12ac79276bb24a71641e176cf079bcfa2604febbee19f6da7de2a1633c9cdd51c5a139cc9f0e7167f8dea32e3645c8b05e329d93b62cb560093ffc1bc78f)))
(pk 9 35 0xec177ca8cf6a56d3756c90dce2db2592a66b2d9a8b2b974cbe18817f45e532afd38cdc3cfbda7f98edbaf02c6b0531afd92c7271a1652b2d668b3fd8207ad29c0a78cea6ddb8554986b9135b960d0a13e38f7723bca8b19ae5fbb477fd9958f7e459721a6ad6e2c82bd9908a996ea3d108a16fd28b5b5c5228fb604cfa9361459888a765172fa8ee333172d84a464543d9fd72e7ca76f8e0dec8ea66be384d9be7f1972cc4c6b90a02c59dd8ee599a35c14047b6382ad531951f0c74f6c74c79be50df2a11028d8719e5ad7190d516c564267f271b86dad18f1a2a36d168efeba98b24ff1e773aa9c733a8528b5e09ffdb991f2ab9749f8052a3b254ca2d0b088685598e380acd166f20bd41aa2c106eeeb7055e3cadf839b3dd5e3088698cc48a7e6c82ada273f5ca2d97445f51e4c4b02e57f1ba1901958f1b)))
(br 104
(pk 5 15 0x1af139f637a8cb49ec2f77ec34f60a7aaa29f5)
(br 112
(br 68
(pk 6 23 0x1b3ba164959a2c4e30d9be64572db1bdf50e558d1057162475cbdcde398c8ad0d9dcfc2d53153abec9ba9b73fc3b95a95668b0dd92b932237b6d0efa224517d4e15a2ffe45d1aef)
(br 166
(br 126
(pk 7 25 0x774dc5a558e2133c6f12bd4ee57dd3fc2b7143b6419bfcf9c8e875c8df12cdf1165645110e615c5a48ab182ab527743b1d9be2907ae4cf6c97c2aa55a2aca54e75d9823548b05476379f82aee2e67135a1d76539148b9522c09727f94e711580a1dab66fa958e89d78b7d562ad4bec5ff710b5a5266752b25a079cc7ec95ced8dd7cbbaff91456f7198aa7322b565c6227fa3)
(pk 9 39 0x4e9f6f72d29c6da4c7f5a678847f477b956859447fe0bde4c5722d15f8cd0fe6e3b1963a1ca75317f49bbb247729a6e1156c6694e52bb24ace2c43a9d2391653cdfaa2ae6d1deaf53a55f2b91777908ec91f8a6fd6d74e2113fc30becf33599925beee46a9bc83cb733d477bb1ca27f44b5fd21239dd16a472aca237ca914067efb6da0854df75548ec945bbb465b969590bd90eec437199ac0516db552aed2995744a570997cfb09f5bf55930829b8deb344b649d927f7a22d4a5a313998a111f65a6d94516732834a53a8d9e43a17c8916515ba97a43f2df7aad922826f45ba23d2b0ff25ab0c654ff197bb6b5e69d47b90def759914ab44aef16f2ab96d356736bd165a2d5397ea62af860adb6de8e4ac3844ffea14cc70ec6566a677139c4e60e6a7a229d28a79be42e91ca7518ad3629a6dab09c738b2cd16a5bb26d4a6acc5f755d48ac9b6573ff))
(br 164
(pk 5 21 0x1725aa3b9cdb49aac9cf6594ea37f42c4baa67dae32c76d81e6ada27a13)
(br 98
(pk 5 19 0x13f0f6ed92700654eb0e6f0e949e09b6a2551163ba5461b5cadebf318acee7f)
(br 126
(pk 7 35 0xfc8b115c8b99f88456734087efb0d9b5fe71556c86f897b936b7a92fc3feac452a21d03b02ab5ba6e8e2692d9beb7ae6ef22c059bea38746fd78a5af229c4561b7343a4b449563b77c720f3a99bf9dd872e6547fc70adab35ef72e6de027d8988b03821dd4d8cdfd4999f55715b2f7013f3de5583ce2ddb00eb802bf5bc7ec76cbb83712e915b9dd4be31f763)
(pk 9 30 0x2daa0df1652603cb20289289ba641aa5a70cc8e3fc735be054ab3aa517b9166fdb6c873d7dcfd5a386f132722d0b13a7dbddff608d877d4558676ef703c972a19b144fd18bf7eb9638ad6f3f9dc9b054cc45bfaf874aa963ec4cd59346e76fe70cb3ef9311bdb60b93ed7949681702ebe67817daeea9b731083648c58bfff56cb7c4706e94b745898abbe5121124744de49229b9b9d68e767f3eb3037ce77314cf248deb3d927158aa261b2d7d94811f60f0c9afdbb37ca239c0d992ccf9568b2cf86dac703c3984e2ff779c72f72945b692dd253bf866135fd7ede2d16feef39cecf19b5e7ddf870f9c08ed7eb78d96fc12165ac1198458a70c02dabe4b523bdd8e5bb154fa8a37515a16ad9562daf1b09d8a0db566bf9d7e45b5eea3b5f749465409adeda8b1b74b5e51bf9904a4de4b6e4fc1363))))))
(br 111
(br 126
(br 90
(pk 6 17 0x1a72d924b7c99b9f27f52adbc36fe5fa684bc9d74a83f7f64aa8505cbfd79ef2bbcadec631ade3355c25f97ec5f61981)
(br 178
(pk 6 21 0x7d06a79f433dac96b884fb8e9b016bd4e278d97384d73edfbb8b4fa176bcfbb42e639981c96d79ccde4ab95f6f8b9944777ab33ec51dedcdc216bdcd97ec47dbf4f0dd51dd2a79)
(br 152
(pk 8 21 0x376834cc72bf051240bd6de19ddae433759f3365af4fb0cc7bb36606a5f3e0a8e53c776d1d52cf4cc7e2b076104bfabf32525ef5e7cbeb5ea3b1c42e686890497d472259fb9f1982b139619992f91a6d5fbecd8af4f3eb1368cd2264433777a0aea3d558fdff52290cedeb91d7b37e27d5069fe14bf19d99ecd18597ef42bd7b08d8e199b6acd599886914157237993575c7a2455b2b7bc86f5a6e857388fd5477d718ed03bfe27bdb65af752281)
(pk 9 27 0x3cf698ebf31ede4b3581b1c9eb1f2c76c136e4bdee4db545fb192ca76151d82da74dbddc3bdf9bc7a72cb5659feb3317b98d7eee0a073306c088a4f3f368ef91469c6d8cf6e5d23f03c6607551bcee4b1a22856732e495398af4f1bc9543dc60dc93466e61335e89fff8c2f4244fdcb239f64d33ea08e7ff689e79224f58130e2b38822f40566777b1f8217a3d4538925573ff84c895639ad1856ae555c569d1da93310d1f93c1e0de9bbd070468cffb2571ae403b730af0b3d98dd3714960d33268f7e4929b3ef69499eea977af2e41e6d5a3f53856e96d18999ad8238ebc7b9b09772a4cb5555707038d573898d4e2d0f569fe2a8565cb6ee3fbffa518453f054ccfb4dfd0d8e4a47b257e9f62bef8b202308fd144d123f26b29b241134572494866966305c4557fd282365e4fb1ded3a6cc9b1992c7ef9b7f5))))
(br 146
(pk 9 26 0xffe9ab518b21a98ab93da9d8472a3836140a72277fa3b014cf1f29e8f263828fcf44ec15cb9133e3c81e34331b8caee313f248b2d103b0434727bfb0ccc6bbc9f7ce7d69d067f4fc5973df8c4f415663f73c380a6b1d9fe5108875827a079dccfbcc9bd331572c7d70ee377348ab324b9f05dae6335f09949c3a3a7d79cdb3728e36629ac7e047b06f1b95a930f61493ce6306e358e3bdf90ff49f1f9902eee529b8ecb2a3a1cb41cad027a150c9b49f1b9d30a5a3d4dd704e669373e0ae089ffd891505fb139355b51cf5b6c1e5814fcc6c703708fd8a0cf1c7e4f80d98ee65037e43b0944cf988a27e3b9d82ad63099f563fe822e94d1c61da9a1b98ec62902249838ff8781760a1c77d7a6c7e1bfec33628c439bbdf98e15a7ecc5a2b36d26f7e8fbb4a2ca0a579eb04420ffeb16384f4dbf3eb140be172cdbae01397dd5)
(br 154
(pk 7 30 0x390fce6feda3781e8727c920d947cad163c2c3f62998c5a30731f99958a7b33ec9a1995e87039eca44f84198ddbc37028a755e498704e99d3da3f6339d93721bd856f318b2f4db3193408ab3dfd87f9f67b7f66fa8d8eb33d5cdf8f47eb43dbf1bc0525b3208ad0e0792cf61a55b6c663f13bf72a75be49e334381c4ec21cd4bdc3405fb3fb6fd)
(br 101
(pk 6 20 0x7b3f8347b2b10b0bab34e0d2bd8ec49b8e74989d3dd51b5df38cd5a5495b8c1a1764bd25fd5c82bce7d07228154ed9)
(br 158
(pk 8 26 0x66fe32089cd6f5279432b7e4b0a8c5cc6f2b4579f8c9fa74da2c93e893d31b7793cfa1cc8536155bef67dd79f45dfb6feb4026b5bc9b84399f865cb124fc2a378e603ce3a7683ea8177d64d36b7d0455b895729946a8cf6fdadfd327988fd7619d5db74a93310d5d8b2b78c81efed7b65843a0e557d6c885e9c492dca7dc2566bd846a06692d719016d13a248a851316ba1c076f5e6e784216bedf13ff6506df5435273fe1ab353126874a7054c873333deed826351b2808d8367b0ff9c0e024d29b302765337d7b0e8de1aa4dcb18f241b3f30dbc04c3fb04434046f7d0e81efec536b0b1cd62c8c33fda21a613f0881d665a37bedc8fe0cb58cf2994558efa5a06cfd4e8a5cbe988acc52d7ec347e630195)
(pk 9 35 0x221cc39b56009238c3749fecdf1bdef2ac265b52394ae748ade86866adf08d267b9e93f76610e7b7a74015aa4ecc4acb1c698fff0dcc6a35269bafc6726a8b4858a44354e2b3365689c39cdb081c4f96a95cf69519bd196577052f7b798f2ad7884046d9be6caad0b2bc6f4dd46268e7847f1a0a9ab2727ca0ad0481cde4927e15ab6954719ac9a629c888acb18cecc40ecd4ff60808cec38f4222bb8c295ce7470e67e0846fecdcedf0ac399eed5a1ccf46f358452b7e1cc39e3971b25ebdfdaa3d1f4e6211ee39f6fc5b6f98ec6138deab5cfdb6e5459a335b9fd03dd9f78a527947b462d2b2abdbb86a7d13f8ea38f28713ef6021a81ecc1b9b295e1525ba7f7693c42e7d362d088376cccfbd203b11247f7f543995b23b5dcb0e81e37822f4ee39068fc0bf946ab6fbbc16c2e54366f26aceedb3d81d47649a77fd96e4c3ce0e29ece6a35f98fb6d7a1d362bd68f748e51fab3aa2dfd9d6671ad7a1ab9d6f09219abd669b6b9dc05cb738e56f0ad51bcf5fd72a71e8681c12e286a7b7ed6f2ac65477fca76530d19fc56e745))))))
(br 125
(pk 8 23 0xfe15ff06d8c323703afd92fa298114f6c021b8861c85adebf61953dd9e453e2c75a2d5391434c40e2cb863fffca66eb45ee67dd29b3152ac24f3fea36ad7a1c8f6e50e62c23d3e88ed19768e6048727dddae6bcbcbf8057e7f5a5f90ff41c398500829fedc2b95368eec2f5e76f3e83c111c96adeb97cadd95854e7dea613f13cfe1af713ede2b13d8d823cdfc0a16638af094e015fe53d1b97)
(br 106
(pk 7 21 0x4589ae426229573dd21a333125b6c33016d389fb8a632e4fe61e8a6e5bddd5414026d0a3f33e619504efc2ca2c2ad74a9ebe2333793561ac29e5ff515649e67a71891d6586aab44043b30cb9773a8b6314fcb7fbbf9d56f4b398ee1ada0ae2b0baa9c1ada72ededb391bf638057ed12b38e5)
(br 154
(pk 7 29 0x45908d3227d8476d98f299f14fb63b72c9a6d3e1bdcc5af0161e9873d11bcfe7d8163f0881b94ac7f8bda08afcff61b2cda04b795915059370d2a1b72c1598e3c897e4f1583c6332e4dbce19f6c5)
(pk 9 40 0x3e8e5d59c52a77523b39d66f996c7e856453a7db1ca57596a4cc82d119a5befe36caf278cdcb778446f0e64eb040f27c369ab135f99e4d259cdae95315920d7f1bc22f69cddb22d77b3d47013cd7e177b9161a426db209ccfea47fa45b6d76712bc424f391bf3fe53ecd9a23f98ff40469a37e8b36c1e6daef0ed9420cd9f66e977dd917a2f895fb526a8caaf03d2a43c227899f84da10e533d41389731d324ed944797a71bcc82a4704acb689fc24ed9730b983d85935a07236ef1731094e7d945470560bd3b1ce2952d03d7e56137db32dde3fdac74ab09dcc53fdb82cd533c73608281ef75be5393d2ac27f073251645dfdc8590496b2611157a2513ec5adcbf0766fae477d70b75399d13ac9b44b6ef1262ca214025246681e2dfc8b079b70a561cbf3b8cc335f98ea8fd930df4166f977db81edeb30340835882e9b25a1d822599837b164ed748ee199bede510593be383c776ac2c86f2b953258c1a7fb918e262ef681648ad8c3c04adfc776ad2ab9bf0f1956086793ee36813bed9d23bba71db66acbf951bd92aab90d7b8b61dcf2e34b10b578af05ae5d6f73c4c30fb462043981257dde8b0395b2580b699abf7f06cdfebd))))))))))))
(br 101
(br 139
(br 114
(br 162
(pk 9 27 0x73456e5d440c239376dd3586870bea23f51a6e8f33ab0c0976a643dc8ff0532175dc9307e5f53192e9a50edb0d3b09301edbd0ee9961b0ec9bb77e750d7f2b6cae450d1917ddfe814be327f7d0cc7eb849a28ac4b2b9c150ab730c0ac8f6676ab698fc6761c1afb4712f12c823b9fe8c0abe3b915df1fbea1d684e898f25c449261e395ea869860d0ada6555f19d5a3f17e1ee9c5d029bc18bb33fcdf12d02d4a270212612699653d40d1beef9ae9a977ddb2a808fd1e361ee5c9aa381ba8282398a6913a8e06a226ae89bae798d39072efadf7d15134f5f465d4c50d245b4e249963f013bf7627054723667ac303605b67675b3158b40435b6eafa973d24b746390351e1b128e7f823f4c143462d2629cffd3699939f2c9e9df079d31fd08ff873e98ae99d5fe0422c38239befc73e621be0ab0c473146574ef9d8ef8b6be77cba70f0bbdf2cc9d6184ec42716ccf449dfaa2f98d08bb4a77cba03a11be5d851eeb9df50a90a8b3750d8df057860a5f27c4f52ce317e1d579f488720e46f52f9740373a3fe6e1dad314d56b829235b167df9b33)
(br 152
(pk 9 31 0xe71b6a203ca6b0b36659a440f51c6681568fc176dcd03cba62b9e7a3f13a5f4dffc3ffa81a6ec30cd3a832b0fe8d54cdb98bfae0e8e5cfa9351cc4bed73dbb9343f0934a73dd993ff99eda6520db2c1d33d6aaac33fc6b891dd88a27e08eb2db4db99ad123c7beba147c22997a8180ffe7faaa6ccd467a4d0fc38777383e93933fd0f7265069ec0fdbfb7934d9cfd50e1c644891175afa869dc5d5f7348962e7ac308a8d724d47b5cc8771f518d85ddb77c1f1865a5f0a7f87ec45664db635cd75a8f171d87fba8a4fccd5565ae5b9df9473128e7fc91c22d72c3870442998b5d682358663f42198d07dd7239d46bb6569d4f7ff336895b9b0d8cd7f80f2eb6cff1aefd4743988306736ca493e2d615db9baddf450ff2d51988299a246906058b54606bf596dcdb6d63a0d8bfd)
(br 167
(pk 8 20 0x14aeefbf10aae429771f17fa60ae153f5099f00475cd4d8ffcc3ff6d34245dfbb0aa6db6643356c2aa10f8749a9777ceed677c0b75a1ca389818471deb667d74fa01130de662f80bbe693bf543e9136d34ece699f5cb732f9ac334bf7d0e4d62038c0934563b3b85536a1c1156bb310cdb6043e39f01333fe0c26db290ce6e7e08f8236ccd835b3be77d417c3bdf299ac6f608ed72ee7a9bb738b87b76db1f95b3360977954a60ee63aa680b7319b13be333b023b6ea5ca98fc66239d66c8bd539)
(pk 9 29 0x1a5351d25b4399e8f1f1f817e224b140a667deb32edaf9f6cc33078e42652ea896089d4a19a7c43bddb5db669f38f2abbf666b14c5708e09d6ce28535f0daa9a0fa78b7e3ce48f23ce561b2667d82ab2ef2f93a254a05360c36251364c555362243ebbdf73472752af9e1fff5ac626f1567562a67508fd614b1b34dc35b1d73317f6c3bb1f339e1ff796f7219e08e75581efa3400f37a8ccdb9944b77fba86fd3b269cf5b8a25613c4a8c29aa88a6e7f8de895b9d9cfe6a8e73dc32faa8d1cea6135ba3ee4e78cf6ce99445782752ecefe83e1a09c7fbcf78ef1e275deb8103e3351134d6eac5b9b9a188abaae866596c40dcffa025466c63825be058aa91bb28bad66d908ee7b0473ae1ffbc29900be868e5b6c1138fc8f138b8cf27868fd82b944a94024eea9b2909bd))))
(br 112
(pk 9 32 0x158bd475d9a71980e032eb718ab433c1b9e5a452e956db299ea95985e0197eb14c6a17b49fc6781956d1758ef3fbb92ea57589d763b3227f1943b6ca67a77391dfde0ac19758267548ebb3d0849dd64534e13e89560313db86a3bad21d8e5d19f78cf19e4ea615bf9f9ef3d29eb8d1270f93546335c50d5ef3b9a52f12347a8410cf3beb1ca6dae3613e0ccf0cc6a691bdc34b84d121b7bca7547fd4c36ea2f0078aeab5921a8842f7f073aa0cf40297892aa25a41b273ab649f6889a5e155c9e884beeb5d94caa353484c78bf85e4e29a5dae155a139699b3fbe158549ad752381627c6ae2979ac261117d4c765d03cd3544e4adc8d3a209f5b651215e4cffa540e52d113b65d639299fd12f4665831386a3929b44ab2e8436fd42f9fc53b7356ffb64bd2a5587fd426275a448e9b2ea2b1b0bccf0bc0a24baee6dbaa1ca7ef00f294565ef78318898a71714e4bac732e59)
(br 111
(br 165
(pk 7 23 0xde354714cfca3957d688bca3ad8c4f1fda8269c2beb32a289c1c9e6c4dd244bc9ac20777c0dff7a1089c9f1f95615830ee827ac36e188e49a2b613b978a795689f0361e71d4b7f614d7653d0559fbce77bda443bb834e4672e79a8c3efa158ca8cbc970a7ef24660bce58d5)
(br 171
(pk 8 26 0x36456538bceffd3be352e2ebd61349dc65d58240b5be2cac36b8bc340e0a078f6a4547a4e696109f64320d5d6c828577343f4148870f73e32165ae1c629df06727fcd61271d47fa17f50561cf131c9c2fe6b24e7cd6b0ce46bd73a8e87c5b0e4d2d705b0ab32dfa131ea94d6c2f174d68761eae7550b6ad87453cfe51e8fcd627053490e0c2d87ddf3b80f2aa99307d6d08347e68d096bbe77d97f)
(pk 9 31 0x7e77c4899146b64d770b3b6c170c39ca14c7c53317be1f798c33951c6f08996d89c8ae70ff0451695c8ee547539608155561845e7c32d0ea5c7f0e04572537bc0eea65d3288ed82d677c6ef9b1fe9e81c8c8fa85cd1f47dacf7d82e7c9963f244d64d139a4f468641eeb59942390489a48af12ec2b963f5c8f9dfda6e1932f1db2b37581cd60dc103e2e073df35a8e488573e1d5732d75759e9427eead0e56feacd59ba6e6bf96e1a150fcac3bcab9054bb1cee5e053cccacd8ec1d71dc2cb6c295737c33940b2e3beef72e73d093078f31381e1d488d1f65427ca97ea0f8c37d7f0371db6951bca72d3165fb3ed089e2e1dcc89cfa49915ce7a8b869fc07fb3f00c15542a538fccc383ffa99d27c593b94855cedcdcb7bdd67f6baa9939015f72e082ca5c475e4173e75db7eccf807292d1baf4472d3f31224e1506949c8f4565215da64b855d49a3b95f5837961c9230e5ec40308e08f94158e16c3ad977ca0cb99f047b0d0e56c17043e3272a1c9)))
(br 84
(pk 6 30 0x284d6eb3566ecbcbfd098ee72d7759acd5a8d0efdadd4e77cd6c17d75217bc2b7a3bd2b09fc1d07016efb3c4fe72297e27d0e513d97c677f9e3fe7b4f5981d7c2b65029b3de4e69)
(br 113
(pk 7 21 0x32347f9d7e4f36cfd95df330286c6820b2d80f564eeca4fe73dadc3645518f9ab6b9a74dc65eb2bb26bf8c034df9c15ae152f97995ef51e89d5943ed10d854766ea949fff0f13d8553d4884111786d618593dbe27f0397cb74f81b287305948a865179b937648ffed5)
(br 104
(pk 2 1 0xd256cf)
(br 126
(br 187
(pk 6 17 0x141317b61649ebac9d67beea153980709fe0a5d0558a79ff5382b61ffb4ae1d058c6ddce13c859e0701f2acdef)
(pk 9 28 0x70cbc054f6d8defaeacce9352a15bbe7b4f0156cab1cc92f89fe0a665e1ed37640347ff184bfce9d3055f4a7528ad8dfadc2b616ccd94acf0bd2ac20e5ff380abdff845ce075bb8a4919ae180ac32ac4fc35467e500e2f01d987056143335b9e1d751c934b27fefdf595df0476c8cf247777d920463f7c7cfaaacf13ef4553994f0e425be15b37bc0d8b38e950d80fe2f61049f4d8ed84067e75dd82c82ddfabff5b8081c33014d8b201ef866ee03e556e0726bac35cf2554405926565506eff444cb64b9e15ed30108e18dff7cabd6b703b3e0f8cc4d058e45914e5613c6cf655924c6fc05e106c08730e65662b31c8fc238720453a8bce9d5240366bdec2aa0c0ef13de0db10cc7336eb1eeed6edd07de64aa68fc35923373d9e7d5caed3668b3db4d7e6e80c38ea0592331c8ef29725c9589e0d8e3f6d8c5dc27b1799749aad965f4f8e88365d9cc56074d8c5d17d2efccba08e6624d9b8a1c871867f1ef87256d3c59eb2824d053b8540eeb67848f7ca7166fc7c6e5f4ee612e63e25d4f331aca9c2e60e67e52f0729e2b0b2668bb9e1f13feafc04bb011313e6c17a7b261ac28b84df43e877c4057e27ddbcebafbeb7dea9))
(pk 7 27 0x3d6927ffd365861cf08445e2b3d3f621648e667a82a53dfdaa29f64b9caf7873ff52841caab264536271581e5d27c220bd43a6534e08cf15d990e0897acc9eaac972c7a661515b2f3851953f05ecf4aa91ec6dae0da21aeb))))))))
(br 171
(br 43
(br 114
(br 140
(pk 6 17 0xf495d6f3752b3fe866413d9a44e5f830aecc12eecac350a96d517c2a4b6d9a4eeff06f204fc1f2b5f874ec036e095edbc014f97)
(br 162
(pk 7 24 0x11e751c9ef58b63c5227583dd3037aa1af8f54b64479388e2fcb89175da19f5415a42fa45b4cf139c3ce7d767a3b6df32d47fb9ff313c491f4a2cd0c4e75db421febe32a574db211e6c5aba939d0475229f32f8ec3bda75e7192445325a9b554b028ec66de6d05295d9e9b4d884e748adaf3eb06fd53fe52725876f150a7cd6f25)
(br 206
(pk 9 32 0x26c860237536578af8f15eab3d098ab43311bc9397cebbb1ed6e81ce94a07fe7fccf2dd5e105e335669d763bcb7bd43c21eaf33c9457856cfb53e809dc7e337fefe3781e1592841297597d6a3b3cc2a9b159debb31156f5b2431978c354f0fa9b7f2f90c6556582e989d66ffcdb6972dbacc420aab6492a53d0d47bf1adc186c257d16977ff27abdd631067b01218481bea690410919a579ac11c552e7a0d6a80c951e4ae1d677bf9a46b4dd53113a86cceb06b667d27bd96fdb8f6878abf19e30627818496fbacd5be2fa275d96eaf5547a6ffe5be9b04bc6765d99e9b7a051594be96fd5179b378dd6250aedc2a4964d48e6747713bd315a1bcad14aac360af5bc61a9ab550498826f6d49d176d62acb494aa868936c52bfd0ee1877e8b22e9f9dd564ab23436fe3adde08133644cb870febfd831e1fc947eb31563786f44f50a05eb4b8fea4cedbc55adfe65bc5459fd33a43c3ac11f8b494ab78c12390df1bc87130ef534b869d84a1af4117d609f13b1bc5d05ea73ea47c6b65675391e97d4c75278904e77e604eac591)
(br 217
(br 52
(pk 7 26 0x8fff9eaef0564d0e43d6fb644ab5005f486767f312594cf42b8a66d682da4818046de31489eb414c6a9d46a26c5b24849ff2900f62bbf34d857557b3fe57db89e2bea8264a5f678af2285b0d56eaa625b66293e86ab5b304b64cf366244a03c955051fc7cb355bba13a9e98bfe558914dd828a8ff82ad27)
(pk 9 27 0x1fc62279e6239282b83c65b49969bfa25dfa2432622a3eb1ea27938de4379fabe136c95afcb36e8aec9035b3b701bd0570f8cb4b84aab094684f9594cb3492786d50f1b34db67e2550cf1f250cdd956eae7fcc4b3ad0b116f664e6d037eaedd5ac3a11c555e0a7ff151fe578fa24ab761d0bbff5f1fcc6cc28c46e83e9e55a6c923b1292daf4ae33c14579e98aeccf52d575257069da22aa96826f7e829b5fcad8aea1031893c4f959fc15490511d5ea40fd513a187fc7ca7cd4a433f9ac641dd28aee733c08ee29f34384fd084c0692ff90f18627fc47f8ec86e7cbaa15f0efcc7b0999e048f624ba6d0ea4db4bf40201f33f96fa94d97437cc76c522bc95365d0997db54234cae3fdfc8f5597c354abb78c125dffc097a1fea06b6cc5fc3e31bb2ac768f1d4feff5f3ea19e8b60e8bbaab3adacd1fe94ba7354bccc4285b6e530d86a95e7492bbceafa1b47ffd127a4e2d1feeab72d31520a063f08e7a3b2faaa3c5591))
(pk 9 22 0x9896896495bfabb252fb9f0472db3074e78be2bb4da913ea9f4b74b23cfc3a531ffd4ea239d4696f273a9912c0f24bb5bc57ac1cd6dcfb04be12d9bcc28fe13620ea8e62379563b60b2437f56d8f468c866de348502848c93b0573a64efe7a636e2d3fc9e532ac140a13cfb427449b53cf178d6e7feec250939ccda1007ccd6b0cbb79a593766e9d6c0cd39baffa5c124b195baad09437e0cf990d54b5367abf3f8ae1284d9e750fff319fa7f1d9e6c52e75b33aa95f82ed25c4f5a7b120efccbb6f2ec642b25557580496b0cd76656c2896a43bb784b4821971262720cfd31756ea392eafc238ed61818c5ace9a91576f3d2df546b0a2a296d308e1f36996c894aa72b78fe14da76662735d30cb4cb1b496b7f9b5c3c23bab2e8e7acaa0a32253c5d6839d31096dcd0fd8627ac3316b1e696b7ac31d3896f360974ff0e8e4ebd6120d875b03f5b25132d619a5b256b1dc7e5992dbc255dade145702989acd2d88e2a13cb79a6cdbacc2b8b59e7fc26855e4df)))))
(br 204
(br 124
(pk 6 16 0x2a8d819782b2a7f36bd01084b7260d888aa5e8664cb422da43ea1fc18579c559d8ebce0a15598094b96da2f1dc4852892f1cc4eea55b70abc6c98ec363421d577)
(br 109
(pk 7 15 0x168564ade9b24808398ba365396ae3b5ea3b82a9867838f25555ec06f4065f83c11e54c434e5b9eba387b6ade77007f3efe165c33fcc05d0968e1e02b7b697954352d3b8691f6e03d4c367b3deb02872fe5389)
(pk 9 27 0x1547f55892982b435385e7610ca8e66789cc4c9aa8edb4a653843134275a24ba1ddb874a607854c42695139de3c15c484c34ee67839541ac78d80c867fc6f9c13311887c96b78686d1e132123fce97db4b7bbcb83f4beca24ff81557a1580d4492271269719a621a539d636434dcf556d4aa1df6a7b4a8865697b339d1213226a955dcb536d5431884804c4fe954ddcef629edc6d897a5a9387f2f4b89c03d4ef1eb4953e25eea69cba398f5fceea53220a3fabc2a4ad09889c0ab3298c90dff758af3103829582b55cbb50ae6e175425f099242b565c0a1f25e24c5370aba89edc01b75564ca74a90c262195955ea6e1d3bc782f2b15f3a5c2215bfdfc2f53aa8de03aabfeb3219735de29dab157fe4315bdb6c97d9029fe112e808e65b8f94e135e42f051502b559d07fcf9a9ff17848fe3a0a85e140588ccbaaff974ee5f64c3af403cb875560d3e2d41afcdba147b256f2d46cb44b2f25176a67712ba6bf2d46d6f64b6d1e2f9789cf603cab4314d696a77e3)))
(br 186
(pk 8 26 0x25cf4ba1f3100bfa942d8542605625d7d44b6784b1be07d0813cacfc9f0ac4a287feaa1734394b55287965e016494ebe2f8fca70a0ff13d5923202449f894f3eb7c4729b33c27b217aaa985305aaeb4304df49752ea0a2b758d8864e7710c17c67d00cb8bdd4eb03c52146c3e5f2ab8a1a93dd4a72e82874134229750713f1209f2ca6773a82988ed6fe33a87d0c3fbae2486f4eb028d93da8154d872437a7fe24fec8e3d219d97637544ef18248a39b497ca774c350fea99d60976847f44975d6e9f9d3db24723ac4a592e26f33ac150ca625978ecb5556d17b110de854310ab73d93955a4d91be7)
(br 90
(pk 7 20 0xa102da93d55366c978acabd675b34f93cf63b64dff756570e80ace5cbb453d0c429384e9727845930aaaacc1814c4120539add42d970d54f6973df3a030ab4806cd4a67a874bf0d540416240aaa5f25ecc7321816d426693d285880ad00bb3ff1b)
(br 177
(pk 8 23 0x538f3b824f62be84a70e867fd528f1d89d4c86c10ead0bd143b9743a07dc62769d7a073aaa70e3bec84b1798fd6910f965543e487f7d0fd535b65cb29cf76d6f0f742433117b648a690a509a56f6495655b7f182f691b18adfa8a66389957e96eb4760dbf9d50d4229c489cf6d4a13e8720857fa97719f428faf67a2ad90f83ba75cb5bc0abe2d3fc79f5b27fea3fb10573ac7b6cf48a622644a3c5e3b6c9743b9229051b97)
(br 124
(pk 5 15 0xdd4d39ec360a1292c04bde316a9148a8441ab875476cf19e867589)
(br 222
(pk 9 31 0x11e5523c7b0d4e64f5da54de477957f4fe2f29ca16d33e88e53259d6484d67f9723fa84236554b976be14abd650ec91e4ecf16a290c2194ffde9b215fffc986aeb01e3c224f90d54185efa253d168112b8079a75a986a320b122d05404176c4eeb12ff42a42d913e0e4b9784e4f3faec0e1ab66e32af2c4fc9b2415ea453d92e95067a436e957c67fc163914d592d3b9151f2e210151c2d8cbac06390ca59ef2cd7e8a5680974bcead644ec85e148905756521151d676f1e8281ebe1ec4bad6c29fa5f1925a98913d430b40a3c65b2eb17d4d92a380418992ee59dc9e364792c8aad9694c5316bd035216c7a86290a621b3f06fc651c0402864b3fade0a7b72de31de1baa448975b1ec794c152f0d95b4798a95e602132fa445a2d85fe30f5484d66eb226a8281de34fca8f4362f29252b)
(pk 9 33 0x16e55b8a05aeccebc7d4ebd615a99ddb67fdc51b26c94b55389f69c21313faee5c0e714b7a786a75898572991eee7f06c9ebb78e85492eeaf184d77be89c4a0a0ac189466876d72434e9e021b3bbc6f629d6f78cb78f12ad21843ffaec4a8f4b86de87309c16d447017140bff844cb6db0865cceacd765bf59d46a8f2ec1c39aefce92eb4a1754f80c37e325ca4ec5a0a970dd53a85f54a4362a1384ca49621799ad4c973ffd4b4a775bd8fe867590d1eaaf4ea7f34eb796808861b0a290775bc6323c6141151c11326b05ea27dfc510229ad2cd0c767b6a2905aa032b6865e1ae5476773acbc7857956cf52bac529ebb1d97cfe493ad3e5a7a3daa0dbb9f1b317d4cfcad698fa3b1de5cff08b39d29c6297649ec380b3c970a69c724f78cb4067a861044bb289))))))))
(br 91
(br 133
(pk 8 32 0x164aaff0f79e0df496e984ceeebe6bb2eafcaf3ac83a93598e140aa7229f427a25d819d53c6d0e74f69922f1a3fd7c05b3c1ada3d836492a1a090d8e6bb2fba6452f75693af38c3556ade32d73ac817f986577bee7a9309f857a98709fd65444f6b00c93f6a984d214966db9e0afa5325eb8ba77f9abe1c9ff6bbb35c16de09bfd5f4ff17f0ee7bb5bc5e1adfec1d735ea82ed0392f528acba23b6c73cbfbe130e92cee49609557c2fdaeab78b0ea9fbd670b42b5ca63b0d81d2be3)
(br 83
(pk 7 24 0x21ed5bc5132ce28f517864247bb7298e65bde8b4dace963d8394ef186d2e2ab3a5c0f4a8e62f0ad2c12617a1b6d81c3a2178c18ce2f3b829ed2ac2c9b4954aa0afa21a459c7329c68775bc7fb49d824353d9fc5619076610e5afe06f8a56b605b0b2beb8b48f68aef6868fe693eeb9dc1206714935bd9de31af097661816af2abc6c2971feb44c1b25)
(br 63
(pk 9 26 0x2f8fff3e49dc7a6693c96d75bd6e534a9ac0cf5673246968eca633978365cee7f95435fd658677f0ad7da4f914de53c966ebce9559e5507109686a3cef9aad6e0840e1aadeef0635a885aa319ae449ece52690d7f1140cd75bb3f4678d583058b4a36739154064e8410cda3041d92d673bf2a4f738240e210f59d3e1a816562939c243bd68b59047b77884067ae74f806576e296b93ecf038179329c5a09d527ccf01de884da353f8a6ec07d964cf3d729c21064aa5d544b105ae2ad693e539587f5aab663d3e83258f06a1db39a4a75181adfc611464fe3910f6e8d6159c2b06c729c7a9f1eb48f4ba7dbbdb25e541f5da8ca722816951c9adcf1f93e32c7ea348ad2e452f1e873557c09b3dbc9727c87b64b41c488de447d70bc94d72293fe314a9e1)
(pk 9 38 0x6f8a3aeceb2cb443c981ce7538843bf18a23621c7b08a2d233a3cd27f6d94eea5e27a658ef944420759aad6c18ffcd08620f3c2f6e9df07d0d842dec8d2ad88e2cfaafc644c16ec30ce23dbc1b3ba8e2c8de3f0d29ba8cf2c3b610faa81d1e53ade1065c7f9b71e5329d849e3f15ba82b5c343cf5cbcee6ccab4487ea3fe5ea643ae8fc798332158539b857e4af7c1f6eb8a334de4498acd3aac8ef7384dd3053fb0b04a6954fade5f02c355fd515b2159bbcc8b9648b9a3f0f84d6f34e1ad529d4673f15996674577613e2b17dbb54841780ff6ab4a180e052b61be274275595da24f5faec42eff22d90d97087556e3bdceffba91414d2b415a1b447e1be3bda576d80fa82a3dcb6bf5dadf2647d9814e5908d8c35406f0649aa79f3441657519feb7f6b9cb49e1be7fd54cb26735ae1965a5dd9695cda1d8d6bd99f4fe489684fb3d937433d455a197c3bb78bfb0f020edd716cc156cd2532f853ccbc9a4fe1f2f93da5759b5afcfa5f0412f25f1f157afdf1fdb22ac4cf56f04d6f38b55790f824b41075c7fccb126bf2a927ccfa1403aaead7eb30ef3f2a93a3f851266b2d2b1ff27cb61f8d393f56ed9fe2739f5acb4942e88e215dab6a4cf))))
(br 75
(br 113
(pk 9 25 0x3338912f64aaab65202b33f8284e27d9c67ff84ef6021329dd4a61b06e5c1b139cc67d53e2a79f05e06c436e9ae8c4176826673b5d8579e2424fa9412f1914a70351842dd656c99db4917392bbdaa94e1b1973acd46656778cb41bd9031080ffe12b853598e7fd693a6e7d648ff67151fc147686310062a4567fa9bab61d60b96c919598ecffb79a04d9c94076ce912529ca5df73e229eccb9c36530ccab04c10dbee38a32e009284b7187e64252e8360b35218515b0b614a76955ce07920e6a465826b2290c17a834528d1f957ff5b10914eee587f92c743954ec6456ecb5256c78a91db96c951b9c74bb891f5ac6691442776c99e062c8d63a8772c7ec76492bf8f9f5d4121b17a556a01970d2294e55e70b2b529d68adb75ff0a6881b3bff94e33d6a8956ec2c9283b97ca0564aed823b29c65948a7b0ded0b495f566154dc5e326782819371b3e24fd5027aaecbf28aed5b7b2df12a6ecbce4dc3aea1f0df01436716ba86c25060783676751313ef64529d94c9cb854e6109eccf6d74c77e35f)
(br 114
(br 211
(pk 9 26 0x51b08febf3157895cbe73e15a297cc8ad9ddbcb78c9222f16c1284bd6cab7f9a6e433fb696f4507cc9697f5c6d195797d6f011f89816ccc90f1d7f33480b9f0f97dac239280bad6663f7ebd1fd69cf027d876deb8c7047aa61a7daa7d033251e130f8cb782a1937ca6b989e96b26ca12191b1ad6f692dfcfd283e132f82a1d5b6c9ac042d85fe635dbe5c14cb98f99e63e5a9bbd8f4bc147bb63ff359a3b2bce7ede129939efe5be5cf3bf5987a5bae4fd28d7b43b9b96f057d099fdb4d6531f00794f5fcc26c4bf674ebe2f8ffaee7b9f0994c352dbd2f2fe6e5731f16a29d5cb9b4c3a970a649fd2ebf05111881ef8f61f16f99ea6ea517988c4daf43fae367ea9acd2e2dfc416c290b5b5bc62e6a053f1d8ff920795b5f01e642619055336c66fc256bade5e727d2b7cf248694c1f3f2f9fec1191d9aeab1e9ec04649feb0f75cf603922acf6f3310a518da6e35fccbc9c17ed66a14892fcae08a29b53ee18cd1ca5cdaa61d6d85e76c10a7b61c7e178d7b47ec114b61049fda677db5485e03d70df35ab9828fd82239b5cf2fe48dac6fc1d5ff5973ada8932daa87dd65f3d8cd0e877923f13e2383b0e2d8c44c0b6f15)
(br 225
(pk 8 20 0x73e7f8c5e65e0df09992e866fc62e48e7d49a5b133fb5c3cbbf41cf3e04789845428f47e4a311041da53282dbde319098ffd7f4ab1bdb43a70df2414dc7a5e3cfac543bb7836558bdb42a147a4f8127551598211728fe07fe1cd50ff955bd2b8591be1d07e65445d22a44c33703be6a41d291499229ad5e617d15015fede7a0efcc141a2d9ac7f391edbcf3db251f0cbcc2a73c15f32f0195ff45e5e75b36cff0164be8bd821519610bc1ef3a53e8bc04de6d17a9a6e648f330c04a6ad9cf53f44fbfadedb60bd1b6d7661fedbcd46f0e8cb1d7)
(pk 9 33 0x1d64be7ae6d0bcc351fe9e2db60a1d940c37c3a36b52dbcc66b043ac5d71fb10bc0d561562a642fe7c55ab64e431eaf82a273b0dab50f75a91144cda21bd1f0947e0a2f218ce48c443cbc26e7c4aed9758babe4374d67d4d707b95c2b452493fff3d9b441098bfd62a055d04c09a1e2a6b73e2f083e61f91437c7cda35e573dd29ae3a35f697eb60f82bb5492e45b317d5b52d5219925f05075887ca432c262f4dc96ec755f7a7190df73e1321e7b0a3b0f3581acae4e2575548b29462b33d4aca776d86b38c37c8af4e1b1905d709d245f975df2d948add2bbee7caf2944aa89c7dfc7fc628a2b33cf625710feb153c3d5b2bd55662bc94fe29f8a96fc22f9874e250233a70a1ed7c04775b5f864945f379df1d39a5b2f9a23e693d56cefb9fbf21aa8944c6232904128f875d377c3a773ee7e495b0f97c8689272fc3f251be17c2a5c905d327dcf73e2702bf8ecc4f486322d8255786c56aa09598c9ed94f0f5217fa9497814a46f4481e531931756a33d1780eb85f13648bc54e42b7b6ea56c28de482bf3b84f61e1f59ab99afd373e52db6f)))
(br 120
(pk 9 27 0x1dc156bfd179fd94146426525f14cf4be7d1559d51e357a25b68e2ad0f185962414a593598545eeb789ff550ad1be213e21f894d0c0af8855d63210a9ea0ac3bce6c2e98fc928903db4ccb0e740b52aad127ceb2b5665f35a8cf65cf1b5e94956d6ace662cabbcab14e94b46b9d0d4cf391aaeb5de44a9599e08f9549ff02d77bacc5cb65f1c85b734243919e2e1e7781cdbc3e6783ebaa30df31188a872bfd5d6bbcea9fc998555376d24a95463bfc663928a75c1cf5b32ded717babade830379ffbd51adef1a7c6689d3fc65a570e6a3eb147ff0d2119e14d75a536559939cb0e7d5cd1ba7a6790b4ae72c6e8a46bd487be22f0fc0f299cceb2e2fbde68c5330d373dc22fd501ee5eb8a73794ddb430fde7acffb5d55d6da2f16c78a6ed7f193772cde5ae67b6bc7661e9cdae3deb27157081d28d8152bc5e0de6859b792203e59ab6b8563e15cdc07d19e94c78c4a5d3e6789faaca13e0c9427dbab4271310d4e1be7)
(br 104
(pk 4 8 0x1694cc4cf2de074aca7895e1b)
(br 117
(pk 8 31 0x2b2f33da2e7b68159082178d73b4df1fbade9fe323e1e36a7c7bce2b4a8307fa8056f0b6b34ff1952828ff087baec1051f97de1e7fd7fdf108f5a407cb6b31e884147bf43f1652ae5d199d72d815a4644f63f1652ab372dadaa3dbb016cb3fe0db6510df75acc2d8bcbe0dd714b672552d130085a9bb9fcd01f8b08e7b4b7f15f6d529ff2fb0a2815f5cf5fb9f72c7e951cb594bd54c021a7f8c8fc034ab30527)
(br 83
(pk 4 12 0x1647da40a9f12b8ad6f19015989daeeb65)
(br 187
(pk 5 12 0x2b6ef9661439b485912b683c2a34bd6139f3513b28fccf)
(br 111
(pk 8 23 0x3a761faef91594f375ad5783e7235d4fa63ee3bb815a43d397f3fe327ff5c0f5deb3759e83086fc39349a72d51818a40bac8a5d6caccbc0daa3be1a3ffaf4647a5e52bb73494019fc7c5eb32b75229a700b2b52ca696896aabd83457ce0f9ae0ed48fabc5e696ced0c2147ef17d2b65e17bfa1d54d6dae7c5b06bab9c8a066b1e21494cba23ab7ff35f7c77f306b6c3a141ca96ac2b2f1ab875f85b59b665c6c88e6b599755b6d1915e3ed729b780db4345e7ffa8294dce6965270c8bd7eb7b24147e2cba96f939152a78877ffcb92ea72fc19470369019d6d3ce07d47fa06eae72b149148797975031db9d7639e51cd6b73e16d7eb79e2e5b310bc932115)
(pk 9 33 0x77c02d48ee06425569047bf158a809fd5b598109adec4f949cc19684fa92d29c87e1439f469f17f345a79a0acc7db29d539ec70abd29cd63e0ade81b445ad2875f9ff53acc9121e016adef2af2a95457adb20b7dfd77b8a43c76054afca6496c9add794642c95e4cb73e326b65b785e25765da1590f6791472c3e73fd4727c6de29151d9467e45976cb68d2cf758d87308fe67b3bba67f0df525d1c80ede0539cd4f98e5dfad9d40614ff298ec347c1047ed677cadd96290ab7afcd6bb72f28b2c238ec0b438fc72a5895b02f503d844e3e59ac763f1b1df0f8beb653611d8fc096fd918f3ccad232b36d22bade21793805b58457856519e71e8e7aad22d9ce5aef928b78af219707c74e1be5392fcd249950f0922b5786dd5e8fcc7530732ee7a1c359262322b1533db5d626d7)))))))))
(br 83
(br 114
(br 151
(pk 8 25 0x31daf373d5b3ebc582ca068f386f8d564ade27c23badfc2f47874225107422f8a8e9b8551fcf60b2473fe84582871f068bfcd6f6286f3926ef65bc7267ed6dfdb595c3a69d92c2e18af5ac1478e5b67b7c40b0e0d32b78cf276b3081f8cc95bc5637a585e870d64b05846f190219164fb0e43c8762acc35473865e4b00e50df1cb054ca382b09ec2baec7225586c13f92d6f0177)
(pk 9 29 0x6d5862b9e74b543facf46515c94e7958c5b784773e7b1596f9bb9e37be9227a6e8ae1578d66b59d60503613faa8ae1967a2556d6688219309fbc42f6dbab258206fa776d73eeac9173d0e155a86f9d75474e0ae7d754b557f8b37acd21a9ec15c51fccb08d12c11f9f6d62518693beb3d0301aacf60c303e1ae9dc50ea1c72c582327d0827597bfb087e2f6ddbc511d9e8f5fd843a97c93e8bc483b4de35bc56c24a03609ad84f8dbde3298c9ed5b21e179a33cf42da182bf87f414b797d9808b42fffbab9eda3d3115519ac7b479e96a58185f666524a3d46097c4ce82a6439ea1786825e8a36f27fac057ffa2ca9139f7d05598ed0c067b370669fb693e2f5bd9e4e688e79ff44f6143f6b0cd1d825a0fdadc89ede379b6c6f2981008e83a01ff8d2b6012196ffdfe7feed1e1fc2ed14e1ca1193b3fed23fbd3e20d857d05badb04d2b79ec975473cff164761a679f1aa2b7f0fede359fe1402ab1bcd1692b678bb956ecadbd832deb0a6e053de5251f))
(pk 9 29 0x10a84350381fdb5a78824cf3692bbceb4487bc6ea55eb39a0a0609759a729b4761d04be8f795d59333d0c78c26ca1ab8a0581db45e4334d51a492dc9caa437d5b8ef0489cf6caeb311cd4c2f29956ca3b311cd6e1525925e74b4ac030fbacadf5b6270486a54a6b7039a54267b44765a9f3e25ad125924af75bce8844a62977a39bb40b33c0c9fd725cc4f4767f29bcea1c35d65aa72a8d9cd0360b45f42c8cfaaa633d3e167a8b7d50fa19661f0133c2f11dc89dcf112b81cb92ed72b25f2678c731b0b21b1794c2f9721199757247fc23a7cc88844a10d57b1e10c18f6a969ec2a53b28ec262578ca61b6b89f093726e5972d922f750399e5ba7ca707d55e837e7413578678d8a8aaf45e1b0e854420c436449231c7e3b68f22435b9e94d73a1307c473a8a9ff645e74a72495b281f64569b40dd4ff0d0494c64c89686c9c178d9ee4c5a15eb07ee58d92acc03cbbfe7a17856420c360d92aaa58b42f4f8186c59d735c13aa550a7146d6651939c88314d0c065e550de11282677e3b5))
(br 35
(br 111
(br 133
(pk 7 22 0x1947aca6773dd95e19665212dcced2653b93e6734f4ceb05b21aa8f033e5759ef685b73fcd1090f244bc7205b7869fac623176abd6f829d657b4892f443caf2115e32c4f99fa60c1cf5dd4a769ce98a24abc567712b9afd69f164152ab7bab24239442d94e4902c7303bd8c7ce955a469bb3ad0f1272d9a3fe42b357607a1)
(br 109
(pk 6 14 0x2127cad6afb2e7fea838ee495a552dca555585dfb56b3824337ac0fd56957986dd667b)
(pk 9 28 0x1ae029bce547ffc2cda984ac7575a3edc655a9de0cde44990887b4e27d879c1f970e59c02ebbb789ac10f6711dcfdbcad95b4b0e98b9f74c36c95e2976b94d54ce0aae6da611c1fad90d0fe6489ac5b087acd6cbc442e9b0872c4d65d3cf9f35dfcf3adb1fbe1c8f37890872251f043afdf1fd9cb402efe15bde83eaded10c5731cf1b3094ba3e94575d5ade059e23e6dbb36d6c39eb6c3c96e98c77d33ab623b699209ad66ba64cbf31e6ce2c9fcf5b0f74c02296cf5d6ad8afcf8eb4b12c7c6583bfa3901056c3c32dd67f1a08fdf0f32e8159ddfba763b6868faa81691122c566629f72d82c71c80b24429505084695b2f332f28ce878ce062f798deca636e4b29ce293ecaa63396957ce2455b14f29d8f1033653ef42b1794cceb7b682e12b6da1a0b0e5df5d5e64814e7c7034df5cb36b15f5b3679f1fc7c3cecdd76d56c996636f96a7336429ffef13ff6a427526fae7f01e98343e02dae735b9f59a181047ce72555bba1065ac672be85a5772d89379d02c6b94dd7a6da433d8e626f8aeb79a405a1e56cfe25eb2879f3ad74a112b64d3766c8b615ec5e1e3d50bc448e1257)))
(br 95
(pk 8 30 0x1f63d7c14aafef895725d439bd81cff83048692e67a9c67f5877ce688d9e22b0e76403da1a678eda414f6684d2e733fe413a828adcf6f15e395de7772d37051794d555b19a211d9a2b56f3446ed4108bd7c7267ade2b034323c43a16d33d6ac992412ea538ac0e348da5dce57b66ec2be3c78a186c0fc612fe213a017f057d404c8d25e3fed3a9fc7f970eadc69b41d7fc9804564a24b9a57aeceb42adfd0f75b0e4fc28f0f03759acf1f18566b33d0d7c7b21cdc12afdbd9c39f64cedb42397c58948a631d3e21fa37b260715b9c5a1431fa0a3a092978ca723c6c57da8c419cef1367e236cc59d761b4a8e6436b0d01a48a7373e99342761681c12b768ffccf0d6cb9cce539ecf124be22b2fd7)
(br 87
(pk 9 31 0x35ed4967d032147a5c676901f064b6f326977552e98a44b84d705d1315c8782acd6779b09a4f30201349220c11fc66bed04a15db52eef88e5323db4ce3affaa8f91ed72139e25e99e6c4251b0ff329f5dac1925721e1fe7c334161584e83b51d90f7fde329ca6690ae5c4703b2825540fb75d640e5a15c87b5d561588596ef084931de4060b186a4244907cc1964a31e787425b34257a133f82bf4d2c7f2919da51ed7b7abc488f50f73db5cf87d0c25835f308a4f554b5c2f1abc15da4f6e70fe5c36038750cf355da3bed6e992867d7758b62bd1f6fbb1e988f75c4f959a70ad4f2d899654eab9eb8ec4df3ef4c2395416c87cdd402263ed5e7c1f10929d306dac23a59afb4c983971b9f74c42a45213109ac96d735d7c741d384296026b656d2458804d927ccfae21030ec4dcf805562ff4c733f8e7c57527988eda6ba58963b250942b932c15acd709b9cee67245b5958f0e8478cd22b99cf6ff853f182643d9cd27b3deb3ac69d7a73acae78c8421a10f8c715cc2f1608f642691a743c6432ce29c78f3212f087a6a4b502c9657375b0ba6694cb5f30a3ede50976cef1891521d3d1c333856fd715)
(br 71
(br 113
(pk 7 25 0x25ebb3bacbe2092f9e2255de6e95e058fd2a8f0d94effad4ca4303e15677b6c82409a34b92a875a83f3994e60dda34fa5caf65aa07ebe1059df5572b9ae0595ea47b6568f8c1ceaadf7529825e329c1b6ad921)
(br 133
(pk 5 19 0x1b79cd3b38ac0b4a94e738d8a41d67b525ce64b8393e0533f8c4b7b108e56f3483f678f)
(br 73
(pk 8 23 0xe9b39e95b723ae56ccecae49aa7231e338ba753b5522448f43c26d236bd5ae4cc2e72de26360d9acd28f15b26527a4273e17156fb5308fc412194642d71cc0e759859ea9d6104c59333a538247303c39959119e3c3981c424904b26c2539ea3d3e0415f21e21690f50c56490fa3e540b16c16c3e4b3d55292999485ec05809482db5cb82bfaeb63d4799f9a55212b7ce1b17f69842671f0cd059f75cd72b6cec703ba9743ee2b6a188607550db6b5ca7095b2ac212f75693eba8bd2e8f07ebe0436219098842eb522905896532a13ef537d7e18cb0ffd524aef387ce69c8791cef5b390cc44247a9368f814a729b295ee58bcce86ca4929beb80222431d19ccd066b39cf5b63a5cad8daa836eb2135d5442876bdf)
(pk 8 24 0x72dea199d2a0a490fbadd5cf86c7a5310874eeaefb9f0de38435373e3f7581e647b6f1ed2cd23d8f4b88667478984a02178539784c43db3eb8ce16f6425131cc5feb3ac0bb2878f47b674f8d775b38abb5f18f13fb2b64f6423ac77b3b483e7a4f9ed94d24cb12a5c1c7a678f3907c366747d52902652ce33d50efe719f28ce92092a8394e3bea65db2554f8caced104f0b485975c791e69f1abc13ace8f518444ff58acd38242dad47317f9cf6265a1bc62905ed))))
(pk 9 28 0x1596aeb01438cb28ef6d8301b1daeb74bda94ce7c965a5eb788e65ad946eb7a77dcd7f578064be12d7286abde74ef21497d9309a5cfe7aafe780c2b7a4a1e9a7b51de2d8eb07cb64abd96ac2131b1496b4b64035796c78b506862ab294ab6482d10f52facb5b7937cbee7c4a292f92f61e29692d5de497c992ef6d93acb63c137ed44cadade2b09b9f64d1ee797cf61f4325cf47a43adb26178b6d92d405df062185bdb3281bd8a3ad9e85b5326e68cbb96365503692d40d880754364a4b9c8d50170cd9ef8963f9bf107c57adc22788eca7b57596659dcd3b44b5d616426e1895aed12d0796ad71b2dfdb298571ed934853e45556fa188607e5de2f604eab5c36f47578de2ca69d84f6aa0fbc3c9297348d3928dd5df0d2aad6dca67b1a5e8a4522f72d46871cc996ca106a85b9725c22771fa545e7b6094d54f4ada25b8e71eb78a8d11a09ffd937529c53d978caaffa19545e0cfa13578dd1ba1)))))
(br 103
(pk 8 28 0x79dbd9dcf6d3590df136f34be2d4c486dbd5b6218d3d0d94cb79796fae633bfc670a10fd188face076ac9050d349d4a61b399e85b152f8bef347d6c7a627d32067f052f90f9bd6cacee722add82eb265b6d616c9ac35349460c4213a86b7dc518a7c5b1e7bb343f8987cd643734c4f49962f73c9102e98427a3e2d20cb50a0d8d19f848ab76516be23abf9e8098f585f020669cc886d6ab3416df3470b38b7d9d0c0d9cbdffc3390c5f2586f517408044c4f9fcc897b4953bffb668406693d2d68dc52d40d9e532d4680d5e45651d61d2a13193129808e547b20333e84b7f08f56bc68f3dadc1c7f0d9bc836ce379519d94c420610bd9d6457e486adf3da6e21b7026ea2f2d675ab6b1b3)
(br 95
(pk 8 28 0x186ad492eb4b73d6f00d0b6828b6ab961a9725d9efe33eec92479091e051ad9c34a74297ef85a7df6d2444dd62b23c054fa3d37670a741adde52ca315b6f50989f531fe032eaf0434250f9d1b08a2b73b9672679cf6a07085c533dd636f105613714e7c61782dbfbd82b5799eeb19de1e8f72c42070633dce2bdf59da44bd085f548ae72986c92eb3d8acf0f349cc670764355f40d0d7c4b6224a9)
(br 87
(pk 8 32 0x293ac8911f0d839d77489a5d4b52be60feb87b4e74bbce9c07a5b552658267a2f5fba64cb6c3c9112b81075add60eafabc2add89bfe0a1dcae1be29012119c244473390f5786dd36c3dd61be6b2501866d52d0df0dad769882bb68952c860576b0577cba13f54d381bab9c35a23986c0eccb052e9e2f3abebb157e317d9c5d52257998d0857b8a75952ea3e02eb34ba6b34c79e0f92cbe2d84355057592121e52108fbad77cb61ccfee29e86d762b033dbad843e21ea152692d058ba01b4b6031f11d7615c3bdac243f32659e6d61be5fb7852bbc9f0b6b78f7e3bb5be51d52d739a5ff0cd14fd0eade693b1a56a1aafdce1b479ed0f1562ad4908e7a95bcbee713e158ddae10b63cf16503b09a4e603bd15)
(br 79
(pk 8 24 0x5636971e39556d5930276a12af98b9e0431eb151e2f6017fcf7d648a27de9f17987c26342fd119d2ac2ad1552d40dcb7d64fe3ddd8f6b51b057ac8a7aa40a2aea8097dac975a2d1efc4b9d0a9e9642c9c9e2c9c79f1d90eac45ebbb50d551db086ccba20ae4db2555a7bf1807f7c77f1c93a72ff33cc74b5e99e62b9cd155bc965f12cbecb5b3ff7e28ea994c41b04f4b7acd6d917cb5064aaf00aec2c8379d64d373ff1ed93e23647bd21e399e22dead27fdb65302b546bc61cc6c5aa4f16c91684062f9568c564530bdb645feb73fe215c5fa143)
(pk 9 27 0x77c6105e6da96ac4efae9952c67e73bf5b19da417cb9edce1b33a6e7a04d632ad5579a9b914964fbadceebb413a302bc457dbc733e213436c9cd3ac0f54ce158f06592815eb7c4e7ff9e914397b01349ce152e3981c67655275431edbceb8f6ca1e338c2ce3d19fcd2eada2b693fff3d8e65a8392eda05a919c0e2ad919fc633b4877ca60e4952ca7b51b9c73219ade333d50a6b628b39c87ead920be974915a9286d92b9db2eace6d1363aa9a40eb78b6038572e458f1f09d0d6d66e20bac92257924d6c21dfff3293aa304c0805e87e6b127adb69b928af7c6ab3855f3a7ceb0519014310f51f8c2b1cb09e8fa91256382a8de365451ff739e95eadb3cb8c9f5aac79ce731550cf59359a7f0992d942b85472534ba3c1ceae73d2281cc89f50d8ef18e61b0a82b4839eb0a82bc60702c0467aa4fa5584f4a6977b5f12e03a999c5f5b2d7a81656d5e1565719ad147948a5cbca03ecbc61ba1))))))))))
(br 91
(br 114
(br 203
(br 109
(pk 8 20 0x3be4997298fc0c5049dc902d96688d84ef51a49a5e0be83f7685edd368ee5e06c9137e990ceb92edb6f3fe0696278a69a6787ddf21cea5df9b4265a13a4f8ca78670829cf2f13dcdbf3e82b483fae4b3de0c45095bd5e1912b22a1c9e7ab783bd3c124f89f06af3448b845ad143c1634828c8e6edfa27bd16dc93cbcf6e98571268775196482aacfa0c482ba09dbb74cb4762677d443fc21793c375c0d2f6e8657eaad77d1264cb73ca243cdd1f8bc064ae494b15)
(pk 9 23 0x21c0c7fb47643df87e72db26e34b7030fe489aa2b783fd125c35b4648be1093f9045e4d104ff945a439531a4a6b728a5d6f78c3af7dc66d2f93e4bdbdac28be6928adebbc3e21e8b9d680c26fa9615b393597d72433269687db0ae1117c7c1c97c5d1e0ad56c20b76f0ae0a64150fa982c8c9c9dc0d1fef39e870d1e97fdd710c2634e9defd134e36d713a4334aed566e93e6415f38ace8a67d29a789f435dbd13d9e067442ae78d0dbeadfc227d1e6133abf7d4793c861dd6cf49fff9589ed14392df11cb08c836e320d29862dd76a473feab5de512b3eade3ce2d29ff79d6152aef1b33a6978def5bf4723cf893af7b093c4bfa21a7cfad2b4fab7dec7d4f36a186f8e49a1350cbcf6d73ee117edec9559a31a46902a797922516570bdba6b7595bcf6921253ec26450ac8e56f05523956f79ede33eebadc1d5))
(br 227
(pk 9 26 0x7722ead90e9bb43fd28d7dbf12e5cf0ae3781e533d28958a3d58455e78ffb4d61949740f28937e8da6a5268ae5d87059cf0b7d582beaade3e5d6b3eec3ddf17c4909faa5d187f42da976ae4a26d2e8503c276cd6fe68bc83fcf77d82e6944ff3ef4c52d7db170df671b239448bedb69925b0f78dcf5d5bcd66db307fa84c0f11ce9a94ceb6dd4fbef289fcba0786ade647709bb7eacdd4265f195befc3d753ff68b2a39acdd2bcd3bc65a5119055bcdafb17611504dd5662e89a379e2bd481e7d2e99134ba8607c57871350f7e9b8b4d45b0f1547ca55b74c0f60a1c26bf11c4d6d8b8262a289ea94fe26fb08244e8c94b687ede7e34445f455eb2dfd1eef9e92eeaede6b35c6baa0b8253014da22b8f5d7c5297e987ed7033596fc15d0afc13594d71b6a5c93661587f6f08e5d29bbec2a2047b796f3f078b787189e2a5b055792769b7be1ec6a19df513587e365bddc0f2993a1f87ea21d74ca6674f587a96f15438baea533209bec15592eb7bdbf39)
(br 219
(pk 8 19 0x26e8f1c86a5d9b045fd9f590c868e57c3916c0d39ad83297cf137334a15fa73a648df7591f39e2a0cdf92c2a5f926e789e3e5fbfc34a2d61c95bbf4306c976f2ccb3608fc22721f4d0fd7e151d94c91161d6cdbbffa2987d912c37d73d667fa89d67be7d19c90e43e353700bbf1cb0b9eb7bbe14ea197d50e41550416e995b77efc34394d1757f6f5203f5b1592216d0f92f794c7a2a77068cfd176de26adfd3d7)
(br 187
(pk 9 30 0x5d89e4d73be22bbb11da5169bed2bb9e0aed3258236f7fc53a322fd773592289f83fc9a0830fe9fd4175648bc263f873be0fdb7b5cf24434d6efabd0e4d3fea215e5d4f43eb8d7efaf22f368a89b6f0a45c7e4b2ecbddf02e0b247616db4a210c28b90bb4ee4b2ecc84c7753ab79c99213bf1bc99346b7038fdefa06518d89e8a64c1c6fa3f3fbc3ca099d09ec56d3b64bbe0d979ef2bc5eef9446aefe273965944e5241fc0d821c672b751afc920719fd3df40b7bca33277de1effb9ef604c6ade5dd05cf014e724a473b0fecb6c95d86d3caecc4d7d3e21526b862c94d4777d847214a26d2bc73ae6d872cdf5ac29bed99f967371842e4814bcc17d3490efc64ecc4d69b47e1fae33d61fa3b36e089b0ac9827264d590563eb3b7248c93960836cd4405fa51017afcf4dc7a5e4dc1f648bf5ede1762efa0abb069ca6e2f1b305ae5dfd2b63ee78bd4c4894cff73cc1d706fdbf41b1c979f4c917130e724089349216d37da1b15fa62dca6a33daed83b4722b3588b9c868886c3f15cc9fa67a5872b79cf608cade7f8ef69ac7e13051512d82fa60b5dfd5)
(pk 9 25 0x286d1b5725f49124b61ef8ae432d17112889b6f5d36efcb4c4f17ff575372cd562e055c6bf5cb4e514b9931e08a5d6f7c0a7fed33e892267d1960a531bc2d869443e4d4dd6f8703e35b60ab79357e642587c9ece9c916c3ca2bad62cc146b6ca2f794cb277df107d0e2616c1f0aa536d6d375bc7ddb8213a1a9a7d322ea5944d747149ac53b46ba4c5d1a6da69f49a11c91bf0ed911b60643648f850e1e1beda6e1acc0f2687544bf01aea8e1a49320af373262e2d3d879545b0cdbcfc26e510d5d3d52bc9e875fade7f8cae94c3f1b77d2e5fadea414bcad9742f174affbb453cf35ade0a5161152debf1932e03c10db2cb7f3cc930ddf157050ca6db2cb0a0a52c9a1d3f2de1434a664ed9fe37a88061321dbc35910286b0b6e1cc91ac2816de3e259b65f83d4b6554d2432f17e5eb78a8767f05046cb32225acb4bdbc9a29648e9cf531fefc7f8a743624c6194c14bf6807a88de3b7bc145e535f9939)))))
(br 117
(pk 8 26 0xbc0d19755bc72e59cf827e0267fa2c13b9ec0f6c8a1ccbc2f7d1cd8654071e0e2ada44203b322efa1ab319f7869f7ad0a76db353056a6c17d3dbded12296a54d214ff85fce533640a56727b79d3fef88443e0c5bdb4bf08c92f8721e3cfa072a159ec8430a7c1b4e3dd119eb75c0d674320a9f0c83ff577959f61c39c914cb2158314d683fef2e7034e4bc3bdf5c33f0354df5ab0695b10b159123fd6e9f4f6e703c1c6c119613d0317828b21df3c6e9fca807e13d17acdce3b692b62b09ba615a98fcfe29966fcff8aede2f5f73548e1be7eda42b93517050b6b8c261f6bab99fd7e85647b6db2525b0f9ab349fcbbadaef1784d61174c82af17aed3eccb6bb96c57f9d52bdfa0fad1d8f584c15f1d84c3746c5c64c2154d6fda298ac6e8df7d5)
(br 112
(pk 7 22 0x2d09877809a9ea6cd9f165c9525305d7de2cc77cbbaed895977bdb64ae2d6919a1f8d45bc69d9eefa1d2ab7c92db10a96cacc4a0c2b7bd6e64f7eb8454a8e76ea66b8d80ef456d4fd27f6884b472ab2951edb944597d4aadd4abb10aef7a51714352d02cac7fdeacdaedb7f2ddf4fe7615b6adcef3e818bcff2e3df780f3fe4ffd533feb715b68d8e2dd8843567d5)
(br 102
(pk 9 30 0x2a4b0f454691a6820ac2dd3fed325f5ab0e6b9adebb6b8f7969bf0f82a393bc84ff981c9a1f2f22105fb5d30fa55a5aebf5dbc3cd106a9eaf0af72cb43527ed25c54a39ed17c2d760a54bffa06fd3ba2ee59e6a2e7a1c7eb7b04659295133cd7ea60ab0beade5319ae7ff0c883a825d33a69d7792595d761044f3bd7e0f82f7a3bdabb5fb4977abc38c34a7b3c6d7b6ded34a5eefefa15924bcea91c13efaf65d972bd4adef54aab2d736e082f26b5ca769837e32377e99d324fcd395e6d4fe9864cbed43bceb5c7232b7828bc927be71089fa336db9452a1f9f151bebd3de10bfb4591b7ebd884ffdb98657f67fd9e6d147f6353f7e37bc1839047bf2f8a8441c66b2fd9e1f7edaec161035481e7f2f8bc966b2d091cfd46caefdb0b5fe9ffc9294c8cfb7bc7d584fbd7bcac19a3527bfec133c170f3bc422b1b)
(pk 8 36 0x1825ebf06bbcac76c2fa1c8d34ebb058ba5d97f7ceb2f0f0f8dd7590e31e80c16c2fa2572ededc5da13a1ca7edc064fabc3d95b3d49adce27c9425d90b78f873b546b743cb8fc1cdff9c3564c1295608501cc7fff2bc1f2ebf99f2e0960a5428cbdebe0bd2adbcf6602c3ebf3fe5627f7c779d1015ffc413bbbef3a02f085f2a5cb4e15affde4059fadf522ecad9d35be23e20c84b7ecdb2e7528d8fa0a52c2110823959837bda2d26d08a575c750d6bf395be2f3227b2e4b8289464fca2c16499e1ce55aef79df4afd25c5e2a072bf2b77cc8bacadf438fe5d499ae1061ad1070849f03e0e72b33fb5cfbef615396915e3)))))
(br 83
(br 211
(br 114
(br 162
(pk 8 24 0x1af95f2b926d7f897270f28fea5dd631041d712bad93c318ae9b67790ef348516a7c022eedad90f7e5a8d837beb14dde6319703ca61b2e835450e02bf628db28fd4b9f8b97d0deb91ec51cea1cad9f9849cdbbf43c1b3cf5ce497b79c328b6ccb6f45c6195b87094e4aabf1c88e1b1fccf8d0c36489c376837c61aab14b06cd7259260a43012e8e4879254605973f895ecf3555b99f1c828195662d724be9908f7f5be38cf662518da6ed7b3)
(br 165
(pk 7 27 0x3243629ec924fb2553adb5c61d18bef4b89a0c30db6f7874a2137c9a87f4aa7b1e5529c7183bd6b33de60c39ac35b6390328b2435b9ea6675c2ef0cf4e410cb56df46fe7c1fbd270cacdaf7247b10ac288fd6d92e79727262265f3e324d7f0683aa3fd3fd82e45c3478fc39b921a6e0ddb1bccfc5c1efd1f312514cc5bf)
(pk 9 26 0x36c4dfa66bcf313fcc303ca6fb69b86ade08ff7f51cc1b79b63a3b36c92c1f79f52cf782992a8ec96320884a98b65c7a62f79fd3765048ecd7db3cc28c8679fd6057e459be530b6f79aefe9b87c152e4d3fc76c1318715565fdbf18a60fbca635851db6d0ebf4decc15259f5e9fc7697c90228732d50551c5632da8e9f59934967ffd1964a2e9b8eed4c965029bcdb4b07cc8ffef15e1f050dacb6928d0cc52983e02dbf0476bf6492c7bdb4b94e2e72fe97552e5d2ac3670c2bdef19ec7ab57bd2f5b3decf9f4eca6596da0f097ab1eb6b12a9ea186f05394dc63823d6ba6e490ab042b0d9ec7c6f2598c5c246b65303c864b51368e43e4b298ecc61cfa64683e0f9752c1f378e5172bcfac457df8a36f01be94cc84d62b6de345d9215c350f12df12a9263262209997666d3e2ba430f824879895ebf48843feadedb45d921ab3195504841158efff8d10490fe21af18cd5b8acaf0a5f83f468b8d8137ccabc911efd4f88607373f)))
(pk 9 30 0x1fc0417f0ce41cb8fcadef2aed856aaf47b870d421fd84c1ceae125c5eb4faa63daa8d8147c6afd692abdf426d1a4bca6ff884f5727b613fe88f117c7829edfb0da85c52e857efaa2582c048f7bd421bd716ed0720cf44a071945d6f186db016ba853e2b65e7a1b59aaa3df7bf7d62d1a8b44ccd5c8e105e96d247e88054cb20315874178ac1b24a20903c2be8c895d6f7a1da213299f1aa0ff917bf0ade1b34b5d3c013d8bea96e0d8437e3085e31799ae17592ef66dad299a729e34b9fc7b2102db49f098d11f6eca4e299f4040236a87efe9698b21327deff37a017f33ec114e2e164391a0c3fa178b45e2b7bfb78f68342ae835954715994131a9b86f9ed5191f0bca6799663c3fb79f42b3f178305f718fc04fe1f804bde81adf7e8606887e1138653ce789afc6c27d729d6eb36481c3f4f95416ff8140700a7e5cd7fa2f063d7d579561cbf14c7ee590f1905c2552f27c0d0cc92189c3a0929c3457d61de0794da2729ad0867f215f81d957265b727db40e842985288940f0e8c96f170044d7496d7179ae4e6b835fb2477e3b5))
(br 219
(br 114
(pk 8 22 0xc8101f985eea155bc322f4d3fc3411cba7f6d8e4d6c45d0225fda080314e8ae96f89f1c13d9885e2a0ca5fd0d73c735467f869967f3bb143847358755b60b24c93918df90cc9b7d05cf1d39f4b0c0793d625d6c15dadcf2443975ae583cf9fec2496c2f1c926c4867d2b6ba0451110bc962a35ab602e7c737e75dbcd13fa8c6d0f1ac0e9d2c238e4f3b7afe82648d75973c0494d1278d602c9608e49537651e2ba15ccf750a8c93fb05b606b52ac34153f3d147de964f0742ac4f88c81eb0fc1052ede0143272fcfa3f021dbeb04c837d4c3fcd4adcb82bafe8e60c3864ee590e815ccaa94ce4bf268ad471db9eb0c3a875a63d866d51a3effd7e8775627d13406b61be391f40a88c8e440e087bfa2b83b0ec9192d696bf0fc736f251f)
(pk 8 28 0x3fe4ad52cbc6063aca8f80d7e875bcee2f3db6ca69643c4327086571e03c100fd2deeafdfbc53a113c86d251b22578acc4498168f09bde335d64f7a5389443b32dfe31a2b38f753d2d12bff6e7b1b7e3aa15830fd558e3b1781e775bcf62712bc61d29bdf8406fa435568bded20d4b40b79d27d6a0742cf12def00ad54cabf4e44bcf6271eda72803baecd70c4af1e7ff8a539ec9e15ade0df4ffe10b36ac9145920405826cfaab30b3ef3dec3965c615f8c321f6a27509a52e3626e5321e3f13b2422eaf7f8ca77d10de88617d509bde25c27bc6ca197348d))
(br 179
(br 120
(pk 8 27 0x18e0dea2e594e4b4b97ab984c3b322389617f3c9aae61527c3afdf59ae4a10bf92e2f2d38b8a387e5ec711c37e8671293c64e78f88ecf8077208ff4a3b3e2c868156ba45ddcf0e80ff67f0585333a886c8bad351c0dd4fe3f856b0c53f974eeeb2f165c3098c8743f0e3aa8ff4725d33e4d45f680cce3b129fd176d0d83bcf3e898272e53020e92efc48edd77ec5a4ac73f6cfb9f38634267f43b9e6b1c8082ac75d0301424ccd670cfc31b35eabf61f03fa1eaa8d6529c2a4f969089f33b0884768b808054dcf9343efd89472873f8e98e3d2f9506c0d865c670d0df0e8347d0e2cbc65a96179f76a1d8e061d1ca5404260a5386d666d5316fec42f198e3fd40a652597a1cee3932909901bc6aa29964b6fcc3)
(pk 9 27 0x3c63fedd516978f7d45b2e061529c2f5bffccaf1a5f6d09e34f85ecd49f84da061205f2f540f6dba82484a63df546cf7bc7d61faa958121d01e79542ad20fe5ce4cad1759a4364e0d9ef12cbea85f2e33e1c1a8319ea70a85e5633d66fff519e5aa67545c5fb4678bd7295030109ba87fe8a62f01e78956794e35fd3f8e40d576e3c34d50bcfb84aad20c399086da2272d7a1787cf6078fd170ffe86c9eda154394e4f8d3682a35cc3da2a5b7a8f4b9b56fd1eed8a74724b0abe7aeda35ea8e46476fadb04a69552c24d7786d1c8f33a361861b550ef69825b62a1cf3c0cbc2773c123a88de065edb3f0cd0daa8947c6d32f1c89661b68d2fa2a061fea25df8e79227b25ba9ac721cc5ca24997f6629d1d35e1c2f596c135ba89ae7dc899f75ba71f9e71725dfd0e29993698f874327214128d8515fa1cf6128df6124dd47d94145edae78167))
(br 114
(pk 9 22 0x4e7c4f8d3b325567dd72692876d78f35c776f02c14fa0b768bafdb4ca2d165ad4f78d950f1c947a2a3055bd0f6504876bbd3e152ac0435271ebeaddef2ac675c5a1be060978c2b9ef270d577410bc4e3927a1cda2a43df83473cf828976f36f5c74e6b8e4056aea4f95f5843cb5d4950e067b2eade07a2e9773db708022f4d5fade39433244dfa6d022b00815e5c2bb5cf0a21ade726d17a596f0ade82bdfae2e96f1c957b486530d258ecf50e691f10c4f1e73e4b5bd96fc3f0de23877f4d767c9a7bded6f7c5d42f7bdb67bcfd2c43f084b1ca1d668ac149fd6fbb4c1cedbb8977e3e8f8ef024a3dfe375b5caf4dcd38afb93e849a31e4365325bc5eda97062096e970ceb8044feb9c56b9263bc79924a612acc90d32c2f0bc9336f5c9c276bfd2ddb52f6f10e34ebb4647d766d07c4e483f43be287f7eb787e4ac229d30cbb5c5732aecab0a4398545effe0f83e962df89f5f115635a08075c3b1c99008de33941bf783506197c4a6867b0c36d0d37437844f032582b92e8c86692986added5)
(br 120
(pk 7 25 0x25c0b0828e496344a0927ae5d5b5e741312a2ea33c4a775358bc07a1e2547dd5d64045ebf212a82c6c2fd70382b5521e86bf25b5de75e9936e0990d6bac53add54669d46d9e2dca1cf3f17bf6c729a1a7c03ed2d1bca2437ed47639fe1a322dc264594ea149c2b6b82baceb2f0aeaa1cffa899e36f238594360c7ed86abadae250bced6e07e3)
(pk 9 28 0xcf038d3940d2fd4d0c9625fbc2f6928d370603c2490ad5097548669282a6b4530d13e0facf792c94497bd72323f03c5e1ab7b6b2615753aa98536dc37582b452ab97507c6bde03f3a2f27caae1b489cf7a9fd2854e0fd6fd1550f754ab0989d64c12ea4fb4bce9f7f63561bef10fac1f7edd45eb79349962472d31c8b26456804b5a24e7bd54dd13a8c354caa962112bd3295745ff10942264f9e3270382bacf4d36e219454d925d6d26e347314d6bdef3a21f8c2a49aa1d759552d6e1fa9c3dd52796e54a84112ade56282c9551087ca0bd99d13eab0602bf5baec7603f7b44215a5bd9e05ca557a098d194183cb804022392c5e6d85f92fbfb2abd0575adfae4b8ade74d2eb1b28262afd6f6ba54fbd45e3bc353ac6dff0b7ebdf54e283bb4593c5a2105d72e75bdef185f54184f83c925d541f0265b289dc36c91322e552f64beb48db2cb6adec933c2bf7a182cb4beb6b5dff27c044e2509bd8f))))))
(br 75
(br 211
(br 162
(br 126
(pk 7 22 0x1d6439873ffa8c1acc676d8d8a77599de80c37841bd936c042856340a67c90c59fe8f55bc713e43d7eb36494ef8da96802aa9ad989ef989ba514381e72f9eca31379240e3310263aeab6639c80724c769ddb0de34392dfdb67008ec6f628c4629f0dfd5218a5963914fc7f8e4ba536f)
(br 140
(pk 6 13 0x86bf44b1cf6a4d243dae70a759c5f51beae46c890d6d3cfe9d3bf2e8ed342194ed5789f6969edce3f73ca62b28b099c54db2fdbc77fe83)
(pk 9 33 0xa38e322436fe926ce55dabf3cce439315f83326779127373e18b6b15740e496254e75aabd9b4cebef489ca79849b3a98c8a604bde59ae15e307e62db6df3047e95644bfb9ee582ad40d48395ad2556b9ae6d81369c956fde8a67e339e7f7acaaff59828ca19e31eed36daaab9e0e50fbe312b154ad7c891c81a93696430ca2c95f8e5cf2f895f5e3ca2969c714e6cbd1b2a8ac0453a2e63bcc44e5313a4529cf6cae764ce5aabeb294c4f1279b22f19a4696731d560a1b191a1fd499ccf8ce4ee7cca9a5a21615c8fcd70564f3fa1bce6c2212d73b2945cfb6d1726a38cc314e969acc48aa8cea8e2b639bf5dcb3be143d93ece75c4b141a7b5cbea90c52ca9b13e944ce1a33a9a481bfeed36d35cb1cdf8ce551f9bc63f4f7cf1ec6778b96e7a8c6c19d62eb3eed67088e6e58fe365a21f881b672b634f65164b6caaa394522c71d8f7f4ce8ceb47ebf0dea6b35f1afdf73c72876db257e3f73944562c8c449b396b84360c75fc5ff59949694453a3972c14733d86dced26d2254a9c54ad9b59a819b6cfae2b7a75514bcf286c7e336f)))
(br 165
(pk 9 27 0x25d892f550f42e5a8e0665ad8e5fc9adb0db69c5c7b7df739b636a322bacc65d5517bf0ac9763820d2c86f60875370dda6d819ecaaf591cd667cbee70d915175fb49ef037d251917cbbbf28cc86c726239b08acf48aa62e982b40c5d973d612289d758acfce7276b9473ccfe1afb54faf7b23b490f2294e272a835c9579ca386c5ccf83e4d3f0fdef3265195c89d4c65531a47efc0fa87bef36c99f4387e913869b2e1902d57392c48a60dabe30a62baa2a8fed29c8a1d64d3730bfe1f95915e89d7213e2b73db64d2989dea6e342d0a7a06dbe72a9eb9ca6f784de350b750c3fbe83fb49333e7d8e373e7d4d1fc6c1aa3af982a607e8f7e0d3212650bfafd92b32f9f87e531efd6d97ef66987224a6a43f0ff137f2e7d271ae7bfcd6a6e55c2123a93259f3a659dc6644d73ccfbded674d732e29a88726b8fb239febf648cbf9f1049a4b2d3e52517a7c4208a2a5b6b375c39b60ffd2511069e75b2f811fafe28cb989f13f16a187f0e53097c65264f699495c28a20f94e1cbe45f69a4f48bf7c1a4a299922f7ec91367)
(br 174
(pk 8 23 0x6670e6134bc3b9e2b21d7cdacf848e34f36b148a468f9c363f4137d757233b13ac4437170a163175990cfe672973d4479b386c0cbae729b61e3393a849adb63944c8aa53b66e339c87aa40d66ff8a7323981ffac1aa1cd7cc7293bf97167f5425ae72fb044f24031459dcf6d7386f3581e1d0989db2ce497ce9cf7af9837e29e9bcc8ab31cc1ce5c6c66de45ca3cb0576b38ce72e581e36f3ed5b0f19d2e07935698fe5b4273d8925471b5fc18c58939f8260a18742ff3d4ce7990d634ba386c57de31921a89e60362330e1c8e757bfeb50397b785)
(br 186
(pk 9 31 0x1b40f9e3270cb24d6d84dc3c4b9a81fcd4447fe7c1ff32b6dbcb0e84e31f73d9aed93424bf8a9934336d7c1353052da9e38ab8717d8851d81e0a9865f0546ca71599ad1c73624d2e9e75b6524a6e5cbbe3e33a9649b43e623f8d94f3c2fb19736c38daf43e864392e5f07b9f8e02a61b151c9204b6fe3e53934a592873b19f238697a1cc0f0535a8492151b4549d4dc677b08d529c363df79932e48e12bab663b113fa061878b692089438dc8b1c6197c265e5e75b25f351f0a051d3d0a81e3b313903e5170caf0a5f74c369ba5ca63b03cc4f58edb826397c2d957e9e84886fbd38fb39f41e0ab1f9f31c4c5f5356c9a34be86187d9cb55372ca719c4c67051b3beeb0d9a4cef768675f7d33b2e218286f675aa5ce42f877b59dcb1cbc6530d83f420ffa729d374bed87bb4a1fb924b8de1329d92b55102b24962e6d0f97ca722bc6396573b6ca60fb399)
(pk 9 29 0xb787fdb6777c36ad8c944a6e598e14112df7f6a2e4d6e79b637b1eb6ef8bea628e0851f03a323ec7f78c11bcc5d75964d315fb1cc1312e87412378518aa62c8f7cb29cbf133972f171579c8b828de3b5f9af1232ce1502c38cef4aa0a28a933b96bf3fcb9b60ad392026a7f57eeb195bd92227294d7e29c5c4398bd8654fe90e77853fb8409c5d97deb7d50221764098c8ded7612953f185bf426b7b25e9ff4529c43ed9ed931da2e2c8257eab269c4e1d78c8ad25de7b0628ea18b9123ec936da79c52361177ae7eba6e1f51dd6ca3ea185615086c7645f9627ea9f549543fe32e3298ec5943b963a2d3ea9df9f4180f0ddbc65936a05799fe1d028fb5c619755492a4ccfb59342a2d4de7b6243a8e3e358d8c7ccff0c5a31dfa0f8378f935c33151c2f8cf79d9ef2e991d84fffa66a618d6145de78f61f047a620a267d0dfd63b7fdb77e02822877b73c543ae75abad8476f794c267f59afc124ae609e8724d5d79a1c263bb78badbc92fdb6a41f7d32039bb3ed)))))
(br 179
(br 120
(br 220
(pk 8 22 0x8b94d7ef19ea24a7652ffa8a676d725dfc0f438947a1bb41f518759c5fca9e99cbad70651e5719c4faa8699e3177375bd1081434ef28f28f4e633d1ca74b8db7236294b99fa839bd0dca8aa420fe889bf391499cea36d9652d25d55e818f435e9c6f0d477b0ba86cce0de8b296b56e725c0cb98b439f5558ab53836c22127cb52e61ca657da45d4db22938e325a314b5c971b035514d9c29789f056e4ce03fab9c3e26ca99)
(pk 9 26 0x3e95cc7db0f2fc5f865ffa45d9d3e88ed87a84d7aa339ae158572b4ccd0a666ca8e60cd274b5ce3995ee5a54ff470309c73ebdf1fcef9f71dcb098d10f1b031ffa908cfe57029f8b4c1f8dafba8199daea21cc0dcb51dce5a672517e1c0a72268f1ef86c28cb9c9d684efad3739ce979555134f88e7a8917a3782b1dcb063be9a16d4c06ebcf0855e0e5d6faeacee9b4114e1cea346703551bdcf7995f4718fff2449c679df50ffccef36573d13f54ef882eb3bfcf5f3ea8cf392d885540c72a3eb821ef8e65a7fc37eb96e70d99d122475dcf134e44deb657153bec71c82a35f4ba7debb4bc0a8d837d4be1ff3caf4480bf4ba03dac1aa8423e147acab29dfe71445fe31db1d0e6448b8667cd652d72facc56ea530da2e6bed4b8e47b2ae5a1c51c71d01f39caa824b9c92a974718fc56421506f8fff7c8554a7290f1216b277c95b205bac72da5e14ea666b731cf9cc3e3b33e2c89303de9d9a9dcce5ab36d489b796298d8fe3a13bf))
(br 114
(br 158
(pk 7 25 0xaa6e6a3f3be344e70f6c2654ef3e1bf9133e1faf818eeba6b25db4081be6379ad72db018b87e2eedc11b62e5329138deba703fa6b92ff5fc79b5c598b945e31f99a738c301031bd82f373ca2a399f1f854a63e2d3928e3fea123aeb913819742644cbba9fdb4530d3f6dc381f8928bab5df5820664771d)
(pk 9 32 0x246f299adef1de5d5cc3a696d89a4a0d7f7508bf7d4cbe55efa990f244f6e1b6c29dcac9824baea1c94e5c7a8a169eb9581978a6bf6b0e837c5f0638c45ce5b532c97449494c0804efdf8f8a60779324d943415532ac152997012cd5f032f0ed32c66875821f5136c5e1f3f0894dda2f754b9df35c997ff288a8ba4d77ea91c7cf8fe2feb061bd60b9f751d944944e128e8fca3ed8fe3e12815ffd07c079797cba391d8b27f1fb6c518fc9373f55fb04c95408e228a9e3ae271c8c9260acb89a3af19f4ec05638ca44e5ea61863e06c113434fc042f5fe785efa73a8fe23f45c721165e82270f9dfbf0bcc8392feb2fc8ba6926186a6c130ee62f861acb73fa9340f139aca6c11f9ddd63343a1f51346a9f75c5c9562b289ac935cf2f3ffd4d67dda4b9c87466887a9aef0f83f7ec11f9868c2be7151b1e945b622811d8e4a6aa015a191536c5cfe9710fe789173c763e0edf8982a2981359357e5fcb807689c762457c2f32c10387))
(br 104
(pk 4 7 0x183421b5436d72994e2b)
(br 111
(pk 9 28 0x4af7c7185ea582ae617ed77db687238dd6fc52fe7bc5fae7bda4528b93e7a55b9cd2ea2a1293b1c273235c37cfe3f17d5010ac7c65b628964fff55c90f169fc5eda2112a9dce7fc567d013f9dfbeeb1ae9fdaf47712bac0542e7c3357de3d6d6b8ac8a4ba9ba8bc05cf84ff8f4adcea17bc1f971f53ec1011fbdf54691c653ca27c5bff270afaad24982fcd421bf6d06c745c34fefa156129945b4a4647fff25d69b25e69cda7bd1348b43ed9539ffca32915a6fbc42a5617bdeca07ae75b2f39aedb13ff40cfb420d1f3ff17611fbde0232ca27d6d535ecce601f53dec78b83e050e2e869785fae12a88cf2c3bbe9fea87d9a922451340f4389a5f2e21e7b3c572f79ca4bf51fbde21f17034549ad26d29e0b9cd91f9a42a1f15bbe0c48938085)
(pk 9 37 0x31c0a9a1d9abde0964dd44a7f45c2a5d195fb04abf411c7cffca85614678543ef88d8733f17efa0a032e2832f663daaf895e7fc722b2e8470106ab329c139aa930454539f8302f5133e5c57f7c2a0a2475a131a5df5f148a487ac61950972177d3421151c9223781ee5894febf09a93592a3e03055d1925409645ac1da051e8f4ef970d4971b048e5cb87dec1b2b0e7d41373d4ccf39f1c80b050e130fa9cab2a29cfc683433b17c71f81ebf128cb04647e97ea63d27d0f283b47882a9ccd3052bce097212f11c2db9e489cb62a1325c7cab12b04e5b7f07efd764bfbdb4977b02834a8c97df1ca16bf806fc56e74397c0f12f9a85029fb6894a60334ca8a3171d1391410982b5b999e0a89d52afbc66ae4150d7b7519ea3c9824109d427cb6dcc6b67cb86a64e8def2151b1686b2d0121977d7bcba2085a1329fa3b057fe4be4c95ea335ef04b3a750ded1ddb4211a3f06cabde0964c76b9754f8511b1d2cc7610f9712b84c9f32dbde2551e4f6402a1b6cfffbf2e87450182fbf3bc7617d50e634ebb99ec7b4519a0916d1bdf9406a709425538b6cd95b5541a2bcf42d7)))))
(br 187
(br 114
(pk 9 28 0xff82435ef0681650eba9cf53238cecf7e085f2e21d4cd6643e0ab06fc55be9d408f6d732379eb0cd9864057928c2beafe7c47c791338465732bf01759eea85e0bc0a8e1a65175fcdc51b17de7d60b6c7ebf0fcb9171ddbc6cf88de257bcb2cc335fbe6bf59f46c07baf0437a8a5ca63b2b7b6176eff5cf28f6956f181ef6d878e7edea1f8df169b5ca25db78ea7e2539305cf77cf630d0e1b3fc35ae5d628d71c99f7d379227fa6e629822475caaf63e3ddbd2e4dc5dfbd65bcfd7f1704553fa289f990ab530cd55cb0b239eafd173f81974bf9725fde4ba45b629eb86ffa5fae4bada37ba9f837a996baacd2e1de7972fa4a04441a62bc6096bb9e70f359ef1a5bf95e306b145d093e8b6246e31f3beb4c7245e38c3907fe8e971f5068e576a20e547245e7d0f8101a393bd6c7c6c08d6c37ed1c870fea87c13e8fee7b263f2e3aed5bd543a1aae62a39d0fc20a98aea0d870eb9e33ebab78e4c3827e5d9afb45ec2a607eec56511f8e5cf3d974fef7b04c85068a6efc5c0236ea971f83f02a207c2baa192e5c6a77e0d45c04bbb677c94396d14efc76647b92e792f6f13)
(br 120
(pk 8 24 0x14cdcd77545d8df5837ff06c412ab3afa7a06fafa9e33eee69f2a9ea18943b15436c913a2f6893f7667f8ecffeef854760794d7e05acdd6da674778ad547a86730bf286f3ae505562713a096578d46255a27d411d7ad664e67b289554561be7369547cbb53a10bd2aea5d7d5ceb69f7ade36573acc19ae6b8bc1b1ca70d842e71f6535cae69f650e9caa9cf425ab79f6fdfc1b75ba8de3effd541857ceb329d94b65c19a3eaa210e835b4767766a953d0e9c8187e64ab921c86fc602b3cf12e152b6f12e1)
(br 106
(pk 6 23 0x7329ffe3165cba10df87395156cb742557f087dee78acf576058e420873856f73b5db5d669)
(pk 9 34 0x34b9e54518543984d6b9d823e2b0f7d3b255ee84722beecfe27de98253f78046d5291d4e7deb612294667a6e951d925d59329c20b0acdd7e36b8acfff59ceb9222cb96133fd46b5721a7dd116c39f71cdbb6c91928ecc144215fbc1bd42ba39d4f4fc2b6e839ffc18f6d23ac915f89f4d0e75de844d7c7115cbea2105599a465e32f3de4c51ebd8cf8f76b8ac114c4cc2af391f4a6560b28262f3cf3282b5225de5a29bd86a698ea08bdf4916b8b65fb04578afe84c5915f2a0564be8d309ec174b616dab19f27dd67b72d817460a6f7b6840ecafeb043b53147b7dab016af4a804b250484ab0d45b46eb0d61f89461a1f32306822b289563b77dcb6eb7bc3559bc62150b0b745a530bc85e3619bd53e8acffaadd5420abb78c0d84d3a9c5517a7da2f786a451929c1412a37575a6e29cf3a0b243e5d5091568b6cc1aead22be71774150b45ef34b9cf546276167a197e2ebe94c5607bace65040b731ca8c7daa67f4c398d0e7a23f80ad06d98b306eb0d68a89c503e71d83ebf455d94e15be99ef48b8afdeb7b0cb9ef02d54b81768bd92bf1ccfee7031eeec34644eb7b5dd6104726910e5))))
(br 151
(pk 8 25 0xe6abe99e1d33e1ca982a1b9cef8f949f4ee4d77c9443063ba2796f181e0082a55e33591d85b1f244ba0799036b68b9349965a6e18edf45f8e2443925f78ff810510ccb584d2fb78029a4ae1b73c87238cbc14566de11cf7719ae1b730d0a97512adfd3e82bbe023e53144045e6487bb1563666a0dad94c3607aa80fbc391dee62e3de0f66a8b87edece0940ca70dfd39e67019225e649a7d191f3ed6d170bede53b5)
(br 175
(br 137
(pk 7 17 0x2299c69943428ea23e6a06fbd8aeab78ec56cea208e4df283b991764d099418bfb92e4fceee7adeba7556c4cc9eac8700bbed33ded2771d8fc8acec21ed9cac67ea5134956aa538e651592899ef4c20fe86411e255b39)
(br 60
(pk 8 25 0x33d1cc553359033d00ae8de1665cdbf4e1dca8f47639872551767cda7e1cc8a52130d884761bf439f3c0256fe9f4ed0cfa2d848312b921a1df724056f40b2b732bc0c73b41bf54032a13648852f84daabcb30ae33385149c496b96b9099a4aa86275090e515945c68e47ee5a93be39063df50e4b21fe4e392efa3f6c8e59267015114c3f1b30be9ec9309b9665338519ea75421fbe86ca791c860d99cec67c9026ce21bf3203338bb2e536f)
(pk 9 32 0x30974fb71bde1fdbca2298699c088e667a2b2510dfd031ecc739b0ae325c74a2140d99f11c84da7d6716584da27c89b4dbf477d4da7e6d8702b9eca0651439c833c4edc90e1e5db7a91b4ba1ac71bee7cbc9376472ceab2338d2989366a8e3048fca71ccf43a299238f167a8c1a8dbc627099140dce0406be87548decec7692de0992e728778c0cee5d6d37c40b1647ea49a03a5701bde6719e362d971fb250f4233994cedcccf68a9816d542c95bdce641a865aca98e1ac245d74b8c08de7d3ee3b9637bd0345911c84030a72299d8fc14edfbcf28e7dda862bc1b03ef14b1c730e77dcfb9e4d0305338e404590d5112a618ba04861dd1c0c26109ec37e990a3d6fee4816de3be1a2ca25e2da6066750e02a397aa066a951c6f26fd0df75091fd38a67a047b9a971ca8aa1beadbd92d8cf972abe9d92efa424adbc8a0ac163a29ab999bf)))
(br 103
(pk 7 13 0x33818a877245e37adef04e2e6b3690d8e15b5ef21a2ec933eba0b6f156f467325ebde3b02fe7ce4fd17509299c645e1be7d42063d5d1fb9eda0419f9f17a85cf196d030d81fa0c8ab1d1c6f4ed2bbde510ea54ba91)
(br 235
(pk 8 28 0x36c9b974c874eae64cb1e1e916d356c14721d023a2b06fbd46ae632b544818b0faa2d1950429413f1b6150f0681cdc0a5fb41c81ef8f4dacf920c90c0909b72e4822184c6b28b9c895d921d245df573e7c2f01e8b94c5fb4a2f78fc42338e077b6040f950280b58c91936eaae46f15d05464d2e30a0d6b28b08852a6d3f0331e5c546db963795b97b8c64904da91358fc5e1f94c971fdc6e58bd8e6b4d0cfed0117884904d753a5c64d95134043a39247a63b99c5e6b69d4abacec152865fbe12b8bc04a6eff3e6dc9bf00d2eb5241314265a73e327f84c17a865acce9259217a1eba95254fd7e5050ede0a3b506ea5af1b6e54ee69509484c04bf1d25)
(pk 8 31 0x19f2968914b54655996ca67b3d75fd28f2476269fbde18bf54744828fdef73a5cd2042779f6c3cef876a2378689bcf829569700f3c0cd2d2b9780fc636a69cf99434a9b5adcb064bce44d099ea8d940dce1d2eb252e957bca26b6c3c65cfe380c7e4a054ca410bc39368e54dfa8c56f797f5495e795544bf252de146d8eb6e48eee79446f4b895ef21a5490415cf8d0732691215d6aaa312bbdfb5cf12920a57e8fa9ab786895ac6d21d54eb2fdb5c9410af186c0ca44367c67f9eae66ddfa8535ef54e89408b514fdda263a72fc33ede152adfb665c4a691901d08734339f2adf8cc48cf65fa73c28cb125178c36b5218cf55b64560ae7a981b0aea87665f5cf0bda453bf4b9b9e50ea68e44a04db1dd48547e32c76ca84866b1a256dfef02b9ebf1321))))))))
(br 179
(br 51
(br 206
(pk 9 27 0x9b1eb5297ec2a5a893f77c6baa247091e85859eef96b6cf6b9349df890e677d91ac32ee1f92b38f79411c42f365639ef33b3e27f4533d1a0fc278f2e50a5ca66b7bcb23d9ae8e148a8533f32a128d34535a1d4b9ac28e18ce89252f8f7f606c70d2d33fea32861d53b99f09d12f4f6f7fd2991e53a2fcb9f44c2fd50a2fe08191eea893db2b1def332a19392d58e9734ba67b651bd1e7a067f8e61f8725555ef033bb299f0db050e13096d4251a12bd2847e8765e69e72e2facc4e13898de874bb059c25893cdecca65f79b754196ef830fde9eff604d12fa978f5303bfb0fa939a720457aa949a225bf6afcae104fdffc1be7eccf0d72bd08d234c49cc0e1ee5c2856068f33a85b3417587317e86ccc7f88f165732bacfbe2a696caf3909a56a35abc6690a8e4737c585b2eb1b17c142adccf18121e07122a5b2fd9464a4b5092e7375dd8cabefa4b0303bac15cf0a9380c23932c76c2eb13954aa4e9eb08efb50ef522b284289a5ad0818a8737b01b48ffd515a5c20968e5666294c78fda689c4b126508e126a541158597bb4cca105d60bb206da89ca1aa391b0cd41af81212f)
(br 220
(br 162
(pk 9 27 0x7c63c4e25908ed84aa06058694e91427891ebe2ce4ba912d84a52e453499c278f1b14d0899633afabcc991e52cf13b299d428924c7a67b2aa9a4a5125788543fb12ea61452b35a12bdffdba6a11086c05f9f50a79a727d73576677c4be536173c1ea7e24ce1b0306a9387f5a96cab6a2cc6f39b4d2c068f5a8854267ff81c2c8e7ac77c5b509226933c3b2968a92ac38e8703aa9ea5d668f45c2bdf1d90ee1c480da76d138ca56a3b45cd251c4f34295377049a9b395542970a8d9125a60f0b2e6b2bbe23b0abf6bb03c69214b21ddf1da5423f5895c7065f5392ed1239452a97c73039ec2a454399ccd569a472c70a9a1ea9552658b9b737fcab3db9d463d275099496954bad4ab42251ebfea4931e9a51e8925f53fe1ab9d9421c9a25c3067575a5ca3aa150552f6a53228d8594a97dd675a268e0df4d3b995f69150f8e63a55b2721de5c97530a85ce3)
(br 158
(pk 7 20 0xb5de248b964aa72d933dd6298136dfc1abe072279d0e0d427e5cef639ab611cc07be8d96805f5fb1bd0e5f138b2a63ff5b525d128a0aba9edb61d608bc8ff8c6d5d7d322246ae40e39798748aea1b51da419da0c0e8fb6c72ea37b916086a1c2a2bcca5d9c07ed54cd2a1031995)
(pk 9 28 0xc54bbc67a26a98ecba1ac2752725c6cbf6917e3ca42ae68da1aa102ea261afaa58ea57bbe77950633e0203650ef509827b4ee1b820b32efe2fb9a7ff79b52e0f1137e3be07a86ca4bf8f611645f973f804740c2a3e1a5fb0227508044de30d854fd9cb094b1c0d2bb614c4b75ad4a667f5479ee5436aa7f12fdec21503c76da77326094c343a397359c2587ccaee0a8d13eaf1eda84385b2b3891546d0943ef038ee0c73c49fedd61f0394d663a2d453cc398a97d672e1cda433c6a556aa467b39fb0ef5f0931f7bd2e7b3394c4e04f883a4e21290319da52ea1552a8a9146c5a22f57bd2ebf03ca67b339b4ddcfdf3c2a0aed3299d54189fd0591ac71cc36b2c1a3ebf31e930125ae4c9ca943b64b8af1dea856251e45738eeb4be131382be323fde1b530931eabcb4d2a313adcc77bde07054e62725c6c27ead0917e8340f7d36e5c72cf17)))
(br 178
(pk 9 26 0xdf965def03874a1956c92e0fe87cef997355fbde07a2f930efc63fbd00818a4bda417a901c20b2d2a11a0d2840b5826398ec14ff34aa8a70c38d2f79392e64c185f84767ad93f30955a4e413b3c72dccfb4236068b25f615d89de373cd6691fce50e1fef8161b1f8a82a7d096cff0a83254cd1a474363b148125eec691ab313bc7d601fa7f5c8de7e2ae8e5babc21eb1ee885f0e29d0e8e5820ea8f2a5bf50767fef0b20d9300ff65c51ffdd6361780baaef2ad6e393eca9ea5f7316ecc7812d830d85f85547259cb96f39ff008d55438e41b2e178a995cc84d7e66a1429079fea3ae87382386360a1a1ffa3fc1434759c13828a759c528780bf63988405671f638a6544d0f81ca48bb496403cb25427022fca1fc2ec81f6705549fbca5307eaa5c68032e613f550697a8c1fd907e54cef4520a8d3d4b89)
(br 192
(pk 8 22 0x75224721afd9cc39cb9968439fbd8453270fc0418e975cf7c4f637b9a4d5503ca6c7e581f0248be2c7138731ccb935fc37bac0c7e533ba9284565db452a61f138a7ce4bca84e91550a8a709a4f64b8303dcf130ed2cc229a5c4cd2f789bf822fe54a6151d81eda775a8def78fcc8425572c7bca075210a592e895ad94797cb52706a29544de5b49540e8f1d842730a82aa6849539e9697065e1f89cbebf17a249a2a5b4b0a804ec1332c16719a94e5dfb638543402cd7aa24ba66a4d35b1cba238672f63b69adef5503379fb1d14e54db820ab05d4c85)
(br 185
(pk 8 22 0x2a8c92c0f1239ac0b0d0cfefc79fce6ed23ca6b55a1086b699f734fc8f45fa3911ebe3f3cfeb2915821a973fbbe39128101fec0dfaaad22bd661b0a8e44ece4a9dd823f799ac3e29af8fece019f993eb483e3a33a28500f2cb347897520229b52123fc66719e4e0abe8d084f52e2c8aca42a05914ce962df5213b3b9da42915fd807909cd52faeada615a592251d9bf610f8d6f832f)
(br 80
(pk 7 22 0x954d217795056d01a172db4ca18b8a15f5d05e9a0f17dd5e1e44bd225ecbf3915684020d6bfb1eaed6a07fc4c77572c14ee1b1f0471c9f63d4cffba85e4a0719aca53758e40c9c018f448fffd9ac3fcd1cbe694c21334da72c2b50f8a80f07deb286cd2ea3b3f6668d)
(br 52
(pk 8 23 0x2d43b64e54a4ce5aed325c696bb48a890bcc8e42f29a24ff1d94810097317f792e6bc11fe2b9af81256fca6152903fa9d4451a3e5190b2af25af886ab3584a3aa7b7bcff2999da570549c67ff887c487a4f6f92610a8df117d9e273346d7775032d497aa2b3d139a40cbc3ec12e48953bf12e5f8e25e2ecbef19e58abf12281a5d2ab5009ca84b5270f99e3666a608a76c5caada7f1c90f01378bfd48be38c98e3e95368c8bd461b2f976ee19b6af88e54c5351cbab97bdd7f62e8087c185)
(br 234
(pk 8 23 0xf0bc34ce33b5f2254c238c84bd342f523fc54065fda0bcde1bcd06f2fca228f94664cb827f7fd6f86abe10d1acd1e8a8e4ce5589610e51e4e1d9de38c238c29aff04377bd8a11ca6b9aa49773408423fabc03cd1f24c1ab919178cd51ca666bd4390703c074578c951de0c1f17e2ece14028f148f8b721b55507c542f9739a17a69c9a382361365de625755fbf65f509fc4e51a5c543b45c7cb57725c5e1f0633cb)
(br 248
(pk 9 26 0x3eaf9efeaa35cb1cee6b2e9fe5a3914e552e752d7e8a8a7fb0562453738f84b820a97cc71f03c280f05e591ea13d449eccef7828ce3e9715f8250bcd49cd392a8a81c1aaa03a9e5c5c530736a212f7bd54cea542f7ed57e8ef94b95f257a997048bf2c3e9a298beceb5325ca5464ea2a02773e97d952b8efd88997e59ce3f7e0471649a1be8924448bebb8c857574cff2d4a81408151e15292f17d1eea4d0a98414bccbcd22f820532fb1c64bdf91e975a9e85472361c86c9cca578f946aa0a2bedcc75ac112b853b95cb61b16997dec4f9ed84b5828947b29594214e93fc64b621eb7cbe1c938bff10cdeb26b2b9277c3c1a0fdaa85551ec72d358879c8a7280624a305da1786c3e9a1fc7c43e2f2e66a1a6f16aa8357c1e2441c238cbc14694fa8533145348bde07acb5f02f53dbf6ca894cb06c6f03cff3b96a5ff453053214c6df6fc6529d01e1704b322f42f19a436bfe587790f7599ef897c4249b79)
(pk 9 23 0x531232a228be4987e5cda37c972c99cb54bacde3449b41d2a67912f60fe08d0931395ea399ccf6b2ec0e5a06530fb96dfb7709333ea8c31766a45ccd3ea2b04ee45e54657e53b2c07229ce03daa455424e5495c24c48b3c6c970339c2a8cf64d550df0de572a96a352e420a9351e955503818680bf624129d0d9c8f40cbb12657a840f03cbbe9546c8a109c8be9766a341a3915056cca10a99c72e693946a666a3781e14b5471a57f65e551365cbe45e857e32349789c2f03dce1ab26770603b52aa5d4c2fc7e59f5b437c8b8bf6a891a390befa5fcd25c4e210df7578c728f448de8b811910542fec270855e3e32bf3a8e4a40e2570df0da3df4f61f531d691c4597035f9ecd253e580d7e535c89d12fa694786cce77c110f0290a8c4d257c555d6b7c1f13b3c275f24fee6a04149a1579af2c0365b1c21aa1f5a8cd0df009cbc67c6fccd46c65b9c119c66ba32e0dda914d23908624390712804cd638d06fec643797c3e2a8f8d0abf66394eb9601187cb8d2a4379c842b4c37ae70497078b85abe3908e717f602138f8beabcb53a9d3b79))))))))))
(br 220
(pk 9 24 0x2dccf5d86c2f7d0162abb2554ea9424b6cbad2a1569c166a831fde8267b2286c3baa33d930610aedb3c323d4e043559ff45f2dda508139a2c9c8a6cc295b6f97621438acb8022fa10a8e40b6cba87333fade31a14ea56e06d92d16f421aaec0e53678cf7a24d5e0db4f6032cae5ef1db260775b65d4a7299e874724578ff62540df4f5d6fdb3c724e29be8186babe2274af6e6b7d76085f10d0d4e6363a969cf64970335aec1c6c83a114cb49c06f895e55ba93e5ab75dbd2841aaed489f57819e94ea8b7c76a2d0cf5354c9836915e07228cd79d0abdec9bacf4d906229de5add92ef6755385e3627c9315eb415693dfb9f38a6322f0d5f40a3d979c3fa07815eb6e717271b24e7643fc41baa1ecbbdedcc2a558b9b2619178afdcf9de300bd9b9fd39ed47bab765a815680aec1a261d8f89f2767853a321513aed821f19a6b0e9150e1b4b67)
(br 206
(pk 8 23 0x22eee298d41f132a8319e3a2e9925cffd0811383ba17c42a3245d3704a1034b154845ef7bf666b95dd599f0eb1ceff472fbd4051e0a876096b8a5aa9bde7aa104e5c67bc6f62d1eda93856c143854108197060d80e3d4357865a8ac2b06030e642b74b84fe74eb1964d45c56cf053dbc6aa5c9ead0afde1da989a67a99514c8b9de5d2a1a8f49c036a011f25c5e140d92cbd0e396387def12e5e4d1ca54fc3ae5830bc2a0a4b32590186c7202ffeab48e7a846a03dec2f52c104c09d494a1e2855da9396bfb348d3cc7767b047764e84763926854e18be7e7733ff40ad25abebfe7a69ea1fa719d5b273fd61305273d84a2f0d1c85e9ac107815e19ea5cd625714f66960a1c3e378742696258367)
(pk 9 25 0x4a8212f5529970e808bc96e5a8eea6b291f87e5d74fe62559ed2269dfe8b7e22bdf1da478a8641dda7236b3c68ea7b0994c961ada1d6793804aab7f6e73a8b4f47f6b2d30f894f1192102965b41b78d7c2f3909c1c2f02057d1c8bc180434740d43aa40c26274885fcbb50ad143987739cbad402e6b9e4b0f8fd8ef792226012c8f496fe2e8d1ea3c9cf7b49552a0ce69cd024be59d4c852428f135dc4e06734e43b6922978023f59898ecd6c11913934962f6725cce53258bc3454b0cc9b3b0425b5514239024d13ed3d81e03d4e6c8336e398e6f368a8a6642c380c3960d9fff29c67ad16bd02b5808e407fb78c97033eca80e1cf302393fc79428f0d8e5e3273e96b4836d392e34690086acdb99ac0a27f32e840fe8e6a81ad6eb153f64faaa5cd3ce2fe2e062e6379fec11f72b9d8746554c994ea1c5be5e498047e145d84fac54e7c2a8b847196cb9a1d358084b61b3967db))))
(br 114
(pk 9 33 0x25e3d7fdf439ec09f5fcb95f889a75a8a795c1fea1d56cbfaaf781ffa4a556b0f4452c03b629a5ce4bfc1044046811027e1ee1518cd759243aea3907204955b6096fa59ed4432130d04c0897241377c1356dd67baa3f3731b04ffe34cdd931701a735b1fb6d0ec90fdf594a20582654378c64a66e649aa150a056109437733ead01ef66e620807aca1f89d6a612992652c3905b7c7f018b90c9c32738ac5c673d6366d9f9e89792010a5796a1d54bc5527d343f7f496df49104c2b92ea14e8b6a10fdf72b836875fba8ed8265b25b9cc8b43e144b2f6783fba71c3c5e9760854af56c3e45e784e0a5d0f8965e02e5d7e1321dbcea1dc391f170e5ac971efeacb19139659cadc4d5302248d0b619a7777c761d1c95e5a29d6da5d82a245ca1fa960f208e4f630dd404574be488fbb5a969ecb55d4b86a2f48e75192287486141a390fc0961fd45c36d3aae630ddf0fddcfbb62ebe857f0047f761a971bd922725cdc259df3c272eb2414cf9acc91d9cdbc5bf048ba59ec0226479912fefbca3508f6057eef89c4ae378c88b374796924af5bc9f2fb3)
(br 120
(pk 9 29 0x1763919ae7adedcc558ad935dee5a6eb35842b4dc6a425199eb792d76eb399ffda15053a72faca6e9b44354dda5727e70555e3f89de9d6cc533d68829bc839f421531fd5028bccf7fcbab79459364be89102b4678c86a7a0b2abfeb34dedd9402bf39d6854eff565a128ffec2675b40b21efa48996d464b2cd51f58d8feaf13a3c53e0e8397fce04c6df1259240eeb334751b2481caf5df9d19f6e5a0dd9967c53d65971d776276509d211de17f2c3becc6421639f8752a0a551f1ef5015febd19a2b05070eca67aa34dd66cbce75b7a18ffbac4a1b504847782b689c0e0117a7c159080b29eba6e75502db40f2e6d179e9344a0a02efbfe970da554205adc924355651599eba27ecc182ac9851eb14eaddb69d7a6187849b97b9e17e4968cfb70306c94ca77e3)
(br 112
(pk 8 25 0xb5c528ea8186afa69ddf2ae4954acea5df58846596caba2315dc011ffbedf368f9549406f42b4bca84239bde2b22a192e0e1093ed1758ac367bff14164cb92ca6fa51a19ff2b5be557a072f0bc4255957be0709914735b967ef3d0375692eca65a3b1dfde1bf181f3afbd6938fa5e97356555332dbac4ad52990b44009cd3e1794e89332ddb90f282261fe5ee4b7eabb349546c5a0e1cd2ebbc365a075d95976b7f18560c29817d5bc56ebef1a555ef7acf)
(pk 9 34 0x1ef289580f950e5997be25599d0412134e867f1cca3eb12bfe64a45cb397d365288ae8c7786768fc61a28f6c7c217d9b8731524853678e6b4430a9682a962d9f486767f06be86aca49714fe5e29bc6faf615842b7de60dbea8f782a1a285e5d0a8758e650ab93fe3b055351997a9140f6e551fd7eea399552d932112cb20a08fbcabb43bfce8a666b8a0719f965cff9e3f793853ffa547e6f25599e0af895ef7915940e43dd7080e0277ea7c5972d82531595bf780d56570e80516ecc2cf13bade87a758d15ff5b5669bd51ee4dd5a45307c29d5228adeb2a190f0bb1a534aa1917de5a55697583494432585492b7875d48a9bd989f7bcd24e2ed3ef8cbf3855bdf55ff0d42627738d8e4399c8fd12ae745e07afcc9e99ec0e5d1424205a58aa0fef3e27fc85a4bbc9c19f79279ce713a7c774a8427e0a2575e08c1e70e7544a2b24bac20885e88667e13e2a11b0cf2bcff81652172d996dce4af587fef50816da07971e327cadd6ff92e15aa7399ed21ad983))))))))))
(br 80
(br 157
(br 111
(br 155
(pk 8 23 0x3f0c93fced12d3dd371fa3d46d12d0af0e29aa7bb6456ca0a364dc3b6a1e4f706ce4fc06ce8b26927d0b314b56a030784e0339b9772fdb5340623711dc46aaf62d554194e2cae4f6f427da21b5270aba63ca67cc91d0cf596a0ee701a7ccab4ff0fc95666d524384e39ab8fdb207359599fee7cd65109ccc4b8408e7232c3f6db8662b6afcc6b316cdb19019f81dc4e98a24a3b389fe52b351d2cb8db57ee455b1643a7f9ac769a358970f7202e4a9350566eb3189cff03b4f5)
(br 171
(br 43
(pk 8 24 0xff765deadb032e9a4298c0a5db341fb0c11cc80fdc16c9301d50235d5d86c572501df9c534d9856eae2bbb8464b02c425269191962d1a9ec9e75166fb975ce0cf5541b03850b32e59cd87ff7520312b141b754f39da4d92339f0d44b9a6cd5dfbacd368f2f0b29b7b391d215d6692e93d54f624c07eebb3b8a874c29488c5eba3b639e27b27acd3ff682a55c996635d4a8fcda3eaa2df75de44993c42a9d27)
(pk 9 30 0x12424ecad595d54222befa3c86059f2773e765cecae12bd52e92525d118efbe77c95d84866978837daed61d7fef1128f0f3f11e4b0b550f2b52b39d698f790584d61e6ccb8d0f02eb9a5791dc566b1198a1e2eec6692c82d9765908ea9d1f124db16e6c5e5d64f895d9d38ee6c83253ada437cbb52041ab395daee26c9cdb34d215c96ce9c421edda927c37dafd2daf45eda1d4a920addb61b31e5ce97fcfc2124f4c24fa92e43e2866cd39c36231a9f2e982c7a4a6cbfeaacae4bae8f93bca8d3e69dd63c8299d42c7e0c0a3b439aed617b1c790621e5710d3e4b228b63d36419492c0b711ab3fe0e6cdb0327c97c71f8f5c5dc2b26fceea2c3c162f6c97566e112bd4ea3ee7690ac3fc184a7e973bfae2ac421433847ac50b30e752f5e477e7c78b64ee9b717e42f430476939ab87793c408e925a72d926dad0b348723e71ca3a64aa5d95930532776675e3f259ab478a938acdcb6019a414ee07518ac368587cf4e59577b29b3e4169bb2bfb9b236dab2aa99d051748c07b27bb486cf7e4d62161270e703a7cda65550e0a4f1fbdc19757659abb7b3ab49669384394652e3973b8fc19f23647a5d44760516c3ed73dd909d66ad15))
(br 103
(pk 0 0 0x0)
(br 133
(pk 6 21 0x92771fb140e4f833f93d923f9b10fb3576b36539b549b0a1b3a417a8f9e90fa88c90fed26ae936e99526d76b37b191f256770fb6c9bffbdd950b3aec93cf6abd597e7769)
(br 93
(pk 5 8 0x7525248305119ae525b2e120a496b8a1c6caf7)
(br 183
(pk 8 26 0x4ab2bddce7f519e90c655d25b24420d5425f52345cee327b9f8c617e41c673e4fa2e5d1f85d06da9e6d7f219b58a77c702984b9e18bc0d3c4fa589efe587b4ff81c17dcb97b3bcb89a4bb2b6a7ba9d2a2775863d4b2417b8c88a3cf93a8cca92c7c5d6b12a0a5a74b4bab6da2e753f7b9ea5cfe1f219dcc94b2dd4fcae4ea3f5c9dd668b87c53a67585cf9ec96363a6d59a0393ecd94a9d0e3137f5cab93e06dfc2f4f2b1ff689fdf37497e292e235ae908dec7a7234325cab9f957770613f5724c7b27dab13f282f3d41c67b178345c0e31b295981c64663c20190d96ae0593d84847ff79b)
(pk 8 35 0x10ec901cbcc619775d1084bab9dfa65e7b34b1c86482b3584973bc5d5b1e4fe3b32544c63b8e9b574776b36e55dfe92b99defc1dd34c2ffcd8c59773925727f31d7297d27e14476bf4d0df5cbbe437bb3e16b25ae2f1f94d5f2b992e98f27774d4e82fc7651f912d052eefae486cac2d75734d2e8cb0bf255730df1daeca5344dca1a9fc95697b925e210e6d85ee6354eafd76788947e1963e01c7b52a1b56c3a78bbe975c9dfdb1361c7935b257e3fe6925d4ee1f4f39a50535924b178fc2b8b61b6bac73a5dd344dd713de225c5c9b6b26cfccfb2477bf0f8862b9411960fa8215c962dbdfab)))))))
(br 117
(pk 8 26 0x28c760e3954792a5eb351cd92aee64d9348e4abdaeda25a691b20c336896b6a97bbd228a2467a70ab5066639788c1a6e5af7e5197de07b44567b5a8bccf82a6e5ab35d88f8a0b42e527019ea9c6e8bff2f4e7b3e43f4adb0cb7140d8445998bf29b63727d5196a90b73867940f06256add85ef651caa7fef3291c718ff1f8645f2a4d3d99f7bd664d86ea48a691394eb5090530b3f6d9fe7768ad594560a3a144bd1e1f358a3b6650ada2785e0f119c8b228c38a74787c9eb5a2b500fd3f38eef6776547713e5ae72f6c8acdd5aadf6d7a11acca354638f6aa8e7b055aa893795ce95bb26d7623739e8dc6563b64595264542d6a2729cbc24e71dd7)
(br 125
(br 156
(pk 7 18 0xdb9739a3611dd65a67bdc8ae706f29baf3165b2cdb26292b148f98c7e4acc2c2d378c589ad725ba974429be9ff8adcedb5a99e85885e6f7375aef479a7e1061f1c983108ecb63cf72792d1747b48c2cf22bde1b16407eed1650fa2e632da50cbab27)
(pk 9 26 0x1ae1ca1c4394194e0a885dc259de6d7e2f52058632fb514a147c6b97b3c25ad41b25170a8285d1b2fda2d4be6e65295a0197cbfdc060879c6d410de3c74b6cc65edaf70394bd00f6c742f1d65fce21ea3dc51ce58f2fbc2b459ce372f9354ab57bcfc2b7e631787f93123b865f937be0e302def610e439e965750a3b87cc64b757bcacff9dc679fba8383f24718aebf87b08add333ceecbb43f18af8ba843cfdff6e6b2c569b4a5963f9b01909ce0e85b463c8bf973b1d922f6d833d9ba21278cf0ad102e501f0b5e1ca53af8adab4ea8a3c4b4dc33b8166db2442e774b1c3fdf6d758ade9f11b7afab5cc55d9eccf3d2db519e773563b95b29a7053de36c27b2d5384b39a3f4f816ea69c1916a27a4529c361ffbd97dc7ca2c6c7ef72313678816e7847799c92c3e3f3b94ef97484983f39e685736bb0ae27f994fd627b3c07ee504bb105d6679ec0b21eb34f1da7496a167b1cacdab80c774ff8a997))
(br 109
(br 171
(pk 8 25 0x2823975a1d6fd536db3afb9f1ca5a7103cf41b2f1472f1fe17d040f6d938cef8e7b830dc2f0a6f2d227ad53e033d6549329ec582749f03b26d115bce90f0e87cea376a6783e4a8f7b9c4f5e25a9df6d15816bb79d1cadc921bf52d45be2712ddea6eae0376a49ea1d72db61b94e456bb29dc14f536f65b86c16abe72addcd47816bf21e5e42b997cd16d74dbace2a08f1ab9e9ecf9131c5570981e674f49f458fcf7760fc5ec5b30bd4127b4918da4d89d04879697e425381957f93dd7918fe27cf7c30f2961afd95df26defaede75cb6cacf18c23be29e08eab8e49318c67edc279d2f21e70bc40ab7dae131269b712aef94b328ac20bcda27b84eec11d3c1050f3bfae9b4997)
(pk 9 32 0x631b6d32a1197b684c12bcdca0a678fbaaa9250e7a710e6e5691d2d4f0d2db956484c932a836469613e54fcb5773bebaab9c5eebb33fcd28afcbf64824ddf34c95df9177a89e5e7c9189bb4e439e79b6d64b4c13b0dcb18ddc138b9d677c9e43d757ee5b9e16c3a70aeab9c57933c1d3b6ea11ce215d739456bb7bac36d72d17039c9dcf63a7bbacbf4f45ccf09ca8dababb55ce23e39b7ea0b6fccca9613fac9671099f976432e3291ab6f31918bb476b374cfe8b85f6a679df5c3f8e6f9ddacd6ab0ce47e5e44ff899e4d4a9dd5712625eefa496697b9c44ba0e571c474c24e1f2b08aca205bacb4e5575056e55d7e6899119524367f03c410980c167745d6e5f91a91c05e13dc1cdaf602c13ca7777f2b9c99e118199eca0e305673df4f368e568d72b2d5b81dee13950ade80e339eb324059589fbb719700f6be4cf38b263b0d426c25a45159fcd83275df98fa82a6d0e8bb6c7e776b8dc4bb6c429506f788cf56ea477c56f92497f70199a2f59bad7678acd68a165a693f84c1ad58f))
(br 100
(pk 4 8 0x119786d547f86c432e7f0dcee07)
(br 156
(pk 7 21 0x1a4b59566d75a93acc69253fd6a47eb86ccc13bb019a6948faa09f2f272dfab6594ecd901b49596e1334f3410da8ffe41b094360d94ffe92d47e9e03c21651e43cd2f8ba8a85eab2e64df25aca7face6def)
(pk 9 26 0x2f39cab328eca2d84b4b9d70c2be01e644666360deb8bf923ab68db5cf4d63708c36776a42d851611a896a3703aa2fb2864ccd76e0d86ed53886f6f1e0bccdb26be15c8274e1423a096eca1185514588bd74f179eac127a7179e20733aefa2db22104fc96a3703870bddc060db5d54bf6c5a2309e7a428b06e336173c2667dc52797dd60acf1b08f65b4fc2365108240ccfa51d29b8ffe6ccbc86dff0c908ac4a67a2c0e27ea91607f210dd8462628cfcb5937f3672998662c8f3a7e46875d947ca3713701998dbb84647d505759a765a504fb994a2b3039dd16478dcd954663bcfe558b11b6d72ea9b59a27c0e514580fd48a19bf88d177f9f2553fd93eb2dcc26234d9c566a584636047ff22e1c4f838b2d134e716d9dc8b1b22aabce99bac2b2803f9e9249c5e68f5d84f665cd91f106135cbaa6cff6d86d170597610dc56092d651193cba55d7f787c885364f8afddef06abb45664f26894b4ba1fdab5d84741b079d332f39f70664ae68f725eb6d2797728749a0769)))))))
(br 164
(br 126
(br 109
(br 152
(pk 8 22 0xa4cbd91dedf2a4c2f9bbf289b46973472fccc71c71f95b70d7eee8ada23f759de13abf34e1f049efa81f19e525bdd12d14d99e712ac7e427fd724fad07405cf93eb91f8963595c273b416b93c111fb513e67bba55bacb375e3f1de5bef2368adea8e3d1a67938deeeaee82c43a58ccf5cb067cbff85f6598e3e17eba930ef3f51c18a3a2d8e1df7938ab565c78963549acb1d8c35cb9f6b8843e56c96f75099a6ce394668fc9f3687e66f4b51ff4ab9e91ebaa0995a7178d3a589ff975d5)
(br 112
(pk 5 11 0xfc5e43aac18cfa80ee4042faa5a89596d1)
(br 167
(pk 7 27 0x21dd31645667f22b506e971536710fecb1dedb1c87233f6a6deceb027fe25a24dbac3bfe566bb68a25f5e8f6678f4b2c9a24a707cac76e9a1df53c1cb6f53d7149e67a25a243fd1d12dcb0df1e4761d29ccc8b5a0bbb4c6ffbdd498fca7fadb1c8093c762faa0f6f6e56eea332322c025d7b6388c77ba9d3c9993fa013331d2c72ce43efa5d25ba59f36c197365e5)
(pk 9 26 0x3289b63329993e735249637e8b219f4b5e1f51c3de1831f83423d76105c0c3f7257335c19c835f40586b20d6eaad155b4eae4378602c66c239f3a7c846347abc80f5e11aadd3cd0a72dfab968a6d6e7b370e98de6a8463527ff1585b33e7c812d33f2ed096fa3f0172d6ad13bd546dfa9b33da26bfa6f67362c1a9f2d2565e8f48c55816e45a27b45f53a9ed541fbc8c57b27861b3dff15bddd38ee98288d49945471d80b3db97a70e4189e7e3d023d9ec585e54e234da2c2db456fd738c12c3faf7b0ef114493cab2d1eea872331deaa462e5ef0997440c064f7a3f210e47a6e1a82ab22cbfed11de72678166d06fa5ca78056972e20d3f18ff6a9556f1216435eed9663c967d201f33965c81956c62ea5b5e617b82cb31a488662a73fe7c31afe7c4bf916c02170c5e58b21a0dfb92e82ee7c71896d773e5d7559a0b85b0d4822e8c5e58558e39798443ddca5897cfb9e482f4e3bec62b023d8330d27cd156157d3cb176e4761bb47e27b869bdb2f))))
(br 111
(pk 8 25 0x16e6be82ad603dbda67c33ff93c4255cb902335265e0175eb36a7cfab4011783c23cfabe5cf919e86294e39c71da8e3f319b76c632f4388ea8cfa58a319d56da9311a6dd5737e553bec67b179a10e45497662e5d2152f38badff0f9ac2c9cb649e02efbeeb936bf1fa1d370eaaef9758cd49ba92de9cb566d711f3a3cd935fbe2b7b975b47b58754017b4991fd5fc7fded36aa4fb8a25f5ab98c69edb199e7f4630a5d18fbe31bbe172d708d)
(pk 9 31 0x11faead72e8cde9c29eed70cc547e5ebf21e3c15b728f732d3e89f2faad10545e3bd957f658ff667749ed71f8fed78b5539f2fa4c8f1c49151cd748eea8f33d49833df75eefabf1fb6aab736896acf6c3d85551fc5496caeab319f3863d747aa8ed47439ac067ebf7d2aed7559b3e0965fddb50bdeef4179589fb5297aaec06d793d74efa889ec6088bd72fe43cb4daf4a57b6bb2811ae5eeada331f85605779ecdaeeb5d7ed380cd3fcb733d2d59aabdd4e1a0e4146ed507191f4138956955719a52d9bacaa9f035e317ee63cd93c3e02d72d714f6c2460df479af0119be8c50aa37c814ef1111837f6c0be9c4f650cdb5948d165a3d836718467e1f00eda3c7d332f2f30718084633da8f518f65ebf1db38ea86b02122d65a3b1088ea8cd668b7c8bfe20097b2b6b157c1f65616d84549ac30e828edf41fdaf90d6e7d4557b2f2f4e1f2e86bd164ff7df132cac8ed7f9c04c50b484bdb617df9671eea6dee606c658636dc810533e05678b2e2d29f5b61ab9069f6ad9afc69dfcb0db41a5822459f8bd1e2a16a5bab2fb9ac2cae705ebe79d0868dfd1e9b8199897b98beb9db6bc2f6bd1ec63f8f8f6b96dfdd7a1)))
(br 151
(pk 9 27 0xfa0f2ec8909c8ca6d516d794e2e849fa9b9499847cf72cb5324baa4488cac5dff46a1eea852266c688c6bceb64cf689ba3bde9d930e82572b705650ad09698e0ae6e7b639e956aa3bc0e4904b28d6bcffce1f07c1a6386635cf7eeaaae3343bf5727d323b72cba4b113d3a1c14a208c74692dfb07cc99445a2076bca70b2c52d0f46d53f9c8471e653edaaac88c120c5cb9f2863aa351fb614f375de8b356d122ea90ef4221f51a3c127f2d024489f8f0f5fcdb13c786aa5ab2b97149ec243224861aa8f6a9b7227b0cf394e551b6f62591daf6129ddd5a956a3a8469df1516b6f930442bd385b5477e528424c706648ed782eb91648938cdb9ae7caa51b79574c75f1e60ea274c17ef96e0f05512c7093fef67980f11e914ecf0bbcd5911dcf1e6dbd062e4bfe674bccbe3927830c699e38be89e68f31a0f12fd399321c78beb8fbe020690b09499232f)
(br 166
(br 76
(pk 2 2 0x1163bd47)
(br 174
(pk 7 25 0x8936d3e9b97c46a119a113778d50838d596c79d746d92dd9e47bdcad72eead4274214b277cba5cd5f9c44b7f0cc7d661505e24aa8b4399f1e4484626e968a90384a13aaa4f6a04fac668675af887dd7a10f17d67a896dbbaa721c29437ab5509de14b08ef45bdcb4ac68bd8f29d46d781e6c45997fca6fb8a5f439ba67d54aab53d1385427a0bddff44f596b6edb6c83)
(pk 9 39 0xd7c488dd6f75ad50e94eb9158464f75a9333eb2c862b5a94b9a6ac2274fcaaa2dafca5b85c1cff0d61bdde9e1c334728adc8ca7519fcffbd96bd61121dabeb95a243598b0f2d5458747607479556e0f224464a51d8e0788c0ef4f6580f5a959980f0b9f528f12b95b8956870ed7a9de5a9546d87338945baccf1def72246d8751cd662b2da5132aac711ca2d4aa6445ff5b95830a5166935685a2effb644bd62b0f99f2d624be3b0ebabd3ae4d6c9bd22f6c9b89d7ec44fec26331ea5897d2dcdcf2fbadaf6122496daa4c63df3a4884b897ed94f62746585d36be6e5b8f737089adb9843944eda994ab8baaee9a40dd85dd02dedb24f504dd7c9e679d5244e2f4be53997dd4a3deb15a2c8c0b9a24c351d49a1c4fe18464ee52ddfcd5aecb51d81e5f05d4adcc265667877d65a9de4f9477b1ef5e3fa9c0e3f702da28b7742207ea29d0b0c3b75ad08d0a728190ed5a91d779ec56b303db66903a3da2b73d9b)))
(br 111
(br 171
(pk 8 36 0x52249e632e903acf9d778951eaa966296b9651519ab0882e0cfb89caa274b12808680c1e7a7e72d293d9b66cd26531c6919cfe4c331e5e6385e961273428063925b1cb4d23b292f150680d7f4b2f6382e150481bd028b3f72dcc32f1e90c6817a617c7ad58c0121c86c71295634630a62918e9ce1fbd1f02103941585dfc1a4e31e109d63835fda265a33d957b526e9f32a9d1e613191990bd6a02e929d4711a6d1e4f3ff952080409e70705f0e0db4d6657ee442db0bbeadbcdd207b1c3aa385f6e1a7b3d6881cefbf87d1e27d939c63024b0fb48d927e50f9a429a28705b70c6ad57e1505eb1a6cc32056d5fac33f85b0dcde577b1cd30ea39ec65336e1f75acd1e7a51cad8a050bc8d68f469c46f796d279562b5fe547ad54f5)
(pk 9 26 0xe97207f382422065128e877ec30cc573e7205816ce4745d63074c7d200830f66404233dac3e194e5471949bd02c1db731a3f680c0f2ad8ea329d6e7a210900c3f0e52252d478ed471911075e635e6406b981dd586e2559ba5ac77c04c616ce4428f7487cd6a3d4ff9493dd29b735cfb60307c74a2015a096d9ab5deb30a9482b44fc397ec6b3cd2f0bc033f17a1dacbab01ebccf9cdf974a5995b62782e636bcbbc965b5ee5e74f3bbf5421ce419680f867f03acc74d205b6cd6b729d1fd40f7347e5abd8233f7ad101d51d6aa53e6b3749a4bc4b0932855878190bb9ae7c0f34db93c7b3d1791817e71d32faa39feae77356baf39a141dc700b59b87baa6d5486539d63142c7d24d81e4da8b1ccfb9aa13189ca73a5bebd552c3d9adce52a4dc303d66eb038ad6bd4251edcf867ae57ed377b9190c7b85aa3649c865d1c90f573759ab43b4456db7a37032372301039ba539fd85d2d793d36520b9f8d))
(br 178
(pk 2 1 0xaaa1)
(br 98
(pk 5 16 0xd1f8344a5a1bcef35289576064f2194ed942c8dee5eaab5)
(br 102
(pk 6 31 0xff9f2a513a8c0e4f98fdd71938d475ab8ab2da205a2ccc225175bf6a11e79486b41aba2921cdcbcd583546f30fa2c2215498fc0f2ce3c8fe7)
(br 82
(pk 6 21 0x346e6e91943cea56e6fdbba0ba2f2a6ccad20da4f5395ced92333eec124dd0c0e3ff360da25aebca7)
(pk 9 35 0xa432d37c8cea560311187add6583bc9f70dd372dd60f97ccafdb453d6bb02e8e069b187919a432149b5ae443a65e77b94eb303b44122e98d466b5b9f3b29b42c324ee732848a7acb539c8dac97eb4a768bdc52d2b303b1c236d05c2c3a3fa864fc2305750780f052532a1998272d6d5adb8ef4dd0b2ad46155d8acbe4f2b8790c17fdc660cc9d4ae9ea7bd8625e3bbafd93c8658602432d5274e6c335d14e1235261650e172825af0394415db8ba06a2332f7248cd78b6536a3739dde9e508cc6142319f58469f0c8496aff83c23b2cf967c52b844096a0e0c586a40c154999f2f89c0ed1599459301691698eb7a104808556652fdbba1943328552607538e7b7293490d46c70a6dc18c3e3cbc041196dc0b5981e67d095666a56bc223927b45fb775d69b13bdc57d56a09fdd42eb27d0b2ac9e7129348f334feeb9d0c7ee1d195c97dddc726fab0bf64d673e6e669e1cc99a7690cf654a0830b389efd58ac32371df51484d5614aad3ca50217e17ec87a1ca365d23b379775fb5b8ef3aa9cb6a32fb8854e4617e6ccaa75aa1994d2a19b810fba6edcd5b44127f219494e7e071a08205f95d4180c8cccb5a28f8b)))))))))
(br 171
(br 117
(br 146
(br 151
(pk 7 19 0xab26b3daa9e98ff21cb6c8792312630bcb5fd0e408066e0adb965a760bf1aae733d13e6017c53c3c8bb7bf1521663c63f9bbe2f3f584a414d6f8bc4f30d2cf697c9cb547aa9e82a6dba26eeca595cb2d5bee256db48a9b98c6446fae59e6d6558f2b67237)
(pk 9 27 0x1d647a8f55f88091eb31b9a5b10a3d48a77386e277889f0c91974f602adf9d2aead98ef886afa245f0d271e337ef85e57c564df69fe3d5263ffd1e2b8cf3d01278251ed63e7e2096572c2baccf627c9dba0b65d59a89138bf5b710db127a3f4dcd68fe694ef8b45cebb9b31d619fed96d8cbfe8f4d80b9e7207f76e5fc85b73c1bed59ab333cdd4d9ac72216cfb9ee2710f5e51267884f11c9ba9b0afe60e7eedd32ea9f888bbb5f4499e9b5860215ce7fccf6065a96d1e46e789ef668b6cce2ec8a536455865d13b8a448f652da50b3ff6d19c76886e323ee27ddcf73f3de5477956169c7c591f931ef55125655b5048473647b26b505e73df6429e6cebaae5b9c6994eeb57b02cf35eee58fc6a3da2e75ab6ceeb8d2afaf4714793d944ea5020c87baa35719e25eb527c37145dc1af73f70c3fdb72db446c70efecdc193171ce58ceb51808b2c98b549e8fc6b5f7398f2a01db1b63cc84e53bd8f66caafa7d7ffb90e3f165eea3a2db69b21c5b74c725fbf25765cb0d13))
(br 118
(pk 7 23 0xfa7ad21135a6e1f1a320c5b9632d128829a2066e8f2c72898db22c829f954fa779447e7a2b6cad069eda85ef60d1d0bc699be702dfdbf1ce2b1ccd89dcf816a8dc9ba3c098e0697fa70531c7c7bb57e1b89b8d321d34e9a7e856c75f829423963179f8376624871a53634e71d031db96178106995f86e64fee5)
(pk 9 31 0xfffdb8cd73bb4e9d6d365a956185605cb295694ac8b44952ef22f599b627e9b689d3a29e45cb254b20207fe95857aeff89f0ee95db3d088bfe8acde58e213ed99ff8972eeea85622808560355b675ca8cfd322679f822550119fa131de558ada2516110b742f3ce2764fa3ff1355ed12d75593587ca2a393a07229eca7113f4ac59375cb3b9a4372acd729dcb348ae6e34bb225e868ca859c6d3a2cb9651109694da98e1eddbacf632c3579c6daec112a741ff4c72f7a77380d544b911de2eea838acf6b56c9a48a1a14957d51cee692d5aa8434a32718b12132918c0e8f51c3e5f4a9f9eca772c672626ea3158e5c373d53d945cb0bd68fc593c4dd0d33cd2d922b27c50451edb0d348344cf6b531437de9cff7147439cbdea8da2f8a551ee591e7ef31c9edee212d6152cd86e978f69bfd0bdefb6c7292cd5a277399e2d458eff90be94e9f2cf13490f4de50488bca3bc525e0bf5c147e6bc7278740af7e739dec51078375593b99d1de7b63829b67b03c5e591ba5645f38569f39cfd7f368f05f368b5aa166794bcd468f27be54bd64d937aeaaeb6ca95e88b2aea4ac12d965439ff952af546389508f6d7e83)))
(br 111
(br 124
(pk 8 34 0x1eea0854d6b31b10f7f945476d8377e0799d43fd39f3118b18541bb43e7b2aca425b195288bcbcd7e62311d18cae5096c5b7e887153187c222cb6ed834914d84e9cae1e5b8e236886c9e558ad855774d1c61d0ff38ebe931957f836cfa81864eb288c63d1dbc8d91422079699d750a07069d9b46e02e1beb0cc6b2ca23c893950dd84143e116d03c1b9602571a97d43efa0afe027b9e6110df5865bfee3615ce285956c993e27014dc236382417e700ad08c9e5aea0d82df2c44b7d0974703d0ee928b26c5668a81c23755bef927c4fe4d360cf6169cd982a6f25a070a5e0bc6c04ff8f0ff63fd08956956d89c652598a078dbdcc4a5778c36d89da3b5372286e0225c781c0af68742c9f2d77)
(br 152
(pk 9 34 0x25c6862f405ebe44ab32ad6e6213d57581e0b8189fdb06cd825f34b06a9193f0ff38cc89b2362dd7fa0da887f4716f39ed94c8e3f74b6bdc6536e18c3c0f51ca72881b6c172d652589f965f9647b92e0673ef459a09b22baa8929e27eb97594f0ff305c2e88d5c4b08b88974b29d9974236f9a3c9c6d5207612780b9c0dae0b89df2a123ea9cb5d59a44bc12dc472a109fcc276292e8a73fa74bafa5ece31e8ad6ece3165cb51ca21d03cfb2e3bdcf9dc7ee7655a1f19c70b2556543a8e9b7b0e8c889d654d99d1b0182e5383c972f2d3dc1b0bedbe8514857039ac61ba61269738a5e450352d66f2dfe38f48967150f1085765f32c3da651f993a55b48279ae9e602d3eb33cf64537e5d488426cfcb1157f9ef95b24408929e24708287ff7c8a1ad79323fd410a505229b32a7843f2016ab5041bf5cff48061c8727c59072b6ca48a93be711ca85ee4b6d6528837cc658e53cb1f09ce89ef965573038f938b52d41beb296d61a6c3ee5874e72da63699cb589c647fd7522e93fe5213b94f6b50394e8f7109f6864355b02af342639b46addf51e076d8296b69b97df0bf5)
(br 166
(br 154
(pk 8 22 0x42ba625e0846da86e1131c3a142f07837016161c62b4da0b949c43e4b12fce5c1f70c1cda74cbe718da149125b9f288c30e8358ee7ca3ff6b3861151d0e2eb9f1aef9ac961f057f9c89f8e7c978e1151d0e1f9512c34178ab11f9b61c17ac523fcbe3c7f9b26ba1b31881048b1258a8c5ace7cc3dd6da4825d43acd36f3bf255c3386d651f29d3f7178bbb49670c147ebf289feb517c38a2e1e380bae8d1b7e5e60581d664fd099)
(pk 9 30 0x329ae924b73e62874baa39fe251dde8f65422a32acb849db8f08efc53026db208ba7fa8e5eb425d8948944bd97eef404ab156ff0551c656eca179e84fd1c4fa486a69fdd942d535380d542cc5aa1bbab03b2387df243d36d9048ef2abd5bd18de47aa3974501c4fd56559bd877f7039e2555ad94b80ee31e7bacb060342cf416d4aa0716d5d2a7889f2714c1e0913ef60a711ded92283bdb391e181e877bbd3be0c7b6a1ed554f2ffee31acbf3d3b2b9f5fae8e19d97829dfaaa38ba2a51c2ad6179909f533bc323704a5e963583b8c3a562a94153229a72587536322543891ee31ead1e9592e0f14d4e29c785677b447b951eda8c418a131f692ee3439788d9d0bcc5a75ff3c4ce8457e07596067b053de92d4a383e52710a8ff4fa6d466d538ec15bf53037873bbcdd3ae27d9056a54f6559736c94045b1e32079c61b0ba2eeca8844c503d470f92c3205f86d63d1d1b2a62f871895be450fd23a58bdd47089ad367703d0fb618f864a7e26e42deaa9f8d))
(br 180
(pk 7 23 0x2a971afe5cf41769d85ed8f71c7bc22b51c05c3e15b6364aa7c646c3756cba71126029b8ec3ae9438364a63bd47a5d7e7e06e7e0f1ee7e97e59b68f5a5556c32da0fe50a6ddb1f8ba5902fb80ac2d2e7af4e9b0fdc65ac7871237e3b03c3706ec65f8172d4c4f87cc6e5808d)
(br 110
(br 222
(pk 8 34 0x59397eee90555010dd2e7bba6fc6acbcf7250572861ef41b03990eafd8ea155d461b5bedbd52ef9052aeeb05079d52fb67cbac0e2a757a01d2f32cea97539412304f0755cc70b3d6d0d9e64a23f7921c5e30fe5941271ab7b0c65d64c793d4bca86dd22551c142adabf03c4602e5ffc193d3f1b9d437cbb217828c8fc562f30b56db44aaa0295318824b8a3b34570b3964a24d6fa1c20be55724113833b3ff02d53a79cf9dace872249281d54229755cd6f3245b708ea422f55c5655f0b965d0383366d04195108b6a5dcf874c6db0c855b96ea773c2cffbd2df59bf229ea9b2042e0b2971f81ebf118b8d2ecb35bfe11ab2c8ee592fef2eaaa7a74b810e9ff7f9e9d2f8e9f)
(pk 8 22 0x18c94142c993f656d614b87f8e4f90b05930fd9053fc0f554bb688c23c2659b26c2e0ab2991b3f20b8a5b053189d37ee064aeac8ff975aa7cbcb5057b1752a28c38fcd61f6d0e84214327fe3f501c3227ed589d0887e3ca8eab1ac09fe7b3d0eb6c2cb9db61cb5d736ea8370ebbef7654388414943f36f5d9045b63fbf36d7f2ecaab909997b205495f9eeff0c3deba4d953974314b97365ec46659b194875c39c23fcf7623fc0f52aef94d92f687c9c92c3f9774d5972c5db2ce5da9b7553e5fd31ff07f290ba9746539c217a581b9679672c94ea3903fbe1d015790bf0a82eaeb0dfa4ef93617da141f34b138e55b2d46ee5974710fbac72c6ff8082c81eba62847a8753e2eb23dfa41))
(br 208
(pk 8 20 0xa3718742d98c4a4b6d2d6387bd54b129cb232166404e5a9332c2e1a24ae872c65e298dc0e8cc2c292abf6d2d2fd0e6c8d6d2dc774cd65c63e16ce7d88c63731c289217ea244f25d1f04abcb18724ae0d2dd71e2f62f2319ccb9d41b4deaf36599e7ae2792b8cb188b6319571fef837452af54c755c2e79ba87cb5544ae9b0ae6305c286749f2d5e5d4d6f302e9e278f8410de845218f1ce5ae0a55cbcea2d86e48a9e13d1953d2a4afca167a535a93e5beb3541aa3e767689f6c978a0909a3b2ca7142c144116a921beb25423ca3f63b2b94185adc2f215aaad5caa113aadcab4123125e86eb431b7c9e27ea968b7fea0b8a3dd900909d46c2e7fd6a5ad15be10487e127)
(pk 8 23 0xc55cc373fca63d488c9ece7b34ea367ce51577ab403546ce533aaa5a145a630e8292dd55cc0a323723037a17c98dee492132b961d5758692a0e0d022d2f0528441f3a082e69cf138b8a4f93cea34460825e492dfd16c9ff5a118cba86e02ad85e7bb357069ac9f2da177c7fedf278b524121b056ced1ab6d057fcb6d4272588cf13ce16daa3afc2a1194f5cc6191b8c6a43a05c2a5a09d398ebb64359c65593d36632980851374d978d8ba233192cc4e18c74717b9616c96e935a8a1c85f394711868bedc3182e6442f4e1a14623bd72f4c5512bb649c465555d8e05988972b90f082b32f23c53d366b6b9d54997cd421fc297)))))))
(br 113
(br 126
(br 51
(pk 8 19 0x308988d661be6115c13bb79d2cdb3d40d00bff398d87fe104c6f34f1ffc3543b11028a80c27f44f31ec908c35694abe508c9e1347fc9cb033e70eb9b56662d7678f897a54c65f3582f062a1ffd2cf65c56d6503baa59cb438fcdaef9d3025ee68be2a754b3e223d113d9d19daa7c76c1967f133ab4e34ed623f6e8e4788f9d695405b6ea3c52adbc7478ffbf2aad437e8cf2efaad9f91f75cbe1503714c6f96ced0c6c5b6e75a9f)
(br 220
(pk 8 21 0x2beb56ff82cc53fe266d5f0bfff7d2d320e88da0b06788b30abfe70177cbb0be2cb7296ee20342d16b30dec85eb516770381b2ed0177c5bb2133566da7cf1f90bdb6ca4b1de1b2839c6f97391629675476b98a77639648b132aa7cdb5acf308ef00f556aca5a591193e63f386d162eb64be8770d8e85fd4f0c52cb5aa1ccf38beaf8522ba594264b22cbc04ee3b1a6d8be3c77438bc0476facafe0bc68344b8762135f97e023a3fc5736ae87c1ad63fc61e1d7f3698c2897ff16c7f5)
(br 38
(pk 8 24 0x5406cf067f051197c5f7fa78b54fbb13c44138b04eab5ca081365e258667e5713f8a278d3fe4fb3016599e7160a529ec76896a3daff4108d84179d12784d2db9f2976aa77da6d89c65e2c85b0d2ae5a8afd42f2330d99d57c67ebb9c1f63b5db5d4d6bf7bcb45665ff8966b56555082629619f93655a2799e5abba098442face4c15ab9a713d4b5ce7105a264d6aed5485792a8eb859e292784c46ad8ff4b6db0b611f492c3431059080bf3a13d9def947a233d562ceadab40ab3d16450dbe25a8e743e2379d68b5f6427ec8697c0fc955b60d4547826cf3f9b60ceb6a9f)
(pk 9 25 0x65773aec520ad7015d8d896bcbbe4799effa7c5e5ce2a51c68964fbfed10d9a752ed1f6ec8c8a55c0e104e23b7d715ff7c40d4a2f42da36a1ff9d0b65745818ec03e2d6fa8d2cfb4a33c56a8c4e91192a0223629ba2f9c1075c2aecfc9da9575221793d1006cf689151f41fa5051ee27d33c02fed04056f54017f17971fd3b096351eea02ffd29081a8dae7d771dc4cba0a956796bff0a8410134e12754528ba4707f83679fc0e450d88df10134e66bce9578a7dd1f93e4ff80ff9e2b45d356c04420cb85b9cf95f3894acf5a2d3c421e719a25bffc519ea5f4a08bdf404f18b35dc57c48a232dd9b304cbf33d3e1a5fffd0e7d5f118edf22f4f00e9eda105b273b3cb5eaa513d1463021b2ab1c8c133b13ecc5f846df90f84b871a5f6b91754e2c20abb0127e5))))
(br 106
(pk 8 26 0x5d584373f895f415ae110d0987c3f03e9aff98ff86c76d35964c462232470fc2ebb31dfc9e0bd4060bb1c227f74b5c4b1e7513e73449e1f8b1171efa75323cf2a1fb26ee6c83f45b96eb576782e6206a527be4542f327a2a46df2c5e7c8c64e152fcbb02a45d15c15f30f9b2963c7697c2f38e7f6b3e70f52cb0d0b861855779dd2a4b097ce89665a24532653a1b9bcc59d42e53aa2db4ee6ad66bb5299d05c426659fd18118b519171e45b208147c8f2e6052308b17a8c794e51c54fc05e3826a4349f54aa2f2e8f2ab25f7fc33d4ce87401eaaad70e965ce1671ceac77d2306f2cef37)
(br 86
(pk 8 28 0x5a3b28a8e3f4a80c1e07fa25053c5a2715d8745b8eb36c984374ab6414cf5dacde74b5979c6df3e4c0a46196539d0b0396be3547794e2fb2b0919550b118c5693956ec47b74a6ccbc5a5f86e025acbce05236b028179d77a3c4ef9118f96b4601d57b3e4697e611be5a275d3874427facc4ff38971e650b8ffad80c1e197d35810bcb52a7e29197fdc40bb9c28079785f0e51051f9c48c4b56cbea09fe6b3740b03d66211fb9cf9d933c9f05c690ea703f5)
(pk 9 36 0x33c07cee181fd40a83753fb6b642b44465a8d08dc407f4ee4529cb48584611a905d618c7231792d8b645e42868c8d28a6efa85e4e2f2e9fc8410f8575be5f3752a858d787a82e2d2f52aec4e0d647d0b55b5d9966eaed6f99e5bb23372617b7936424d92790e779ddae0a2a42c23d9e704e279dfd54ae73790505cb5afe74539d54874eea3be82b5c669bae70d79d5289cb412bb6ace717dde0ef43f533d4aa382b9ce253bce8a5eb0b7d2ddb2ec1fc9c5846f7940a73e4c4ad170cb48a7e054bc14bb85ab6c716eb884669ba5c60ce9918b28b3d99d7140e4f8fc0f7386d50c968cfea77197e76ccaa73c4cb6a7c8e9145bc5015ba6b38aef2f2d95d8854a46652508ccf3bd66070eb97e62c75ca8b096881e7b1fd18045e091de3f6dbaa8dcf37046fbae1d64c77b65ce13758f))))
(br 109
(br 126
(br 220
(pk 8 25 0x165dbcc157982f694169cb5f4c6239dd95df1212ece536caef9f46ae6dc4675ff0bf6c58e2f13ff660bc2fdb3bafc5bf4fb17ff5042f2c873ae0bffec778a1ce29e3c4d5accdaf6211781a6c72ef93ce2142cbe8590a4f84c68348b0677650997185517f405c771033b578b0bee325fdbf05413abca9575a166cd9e10e776dafc193effa56df74c69fe99e24da2133edd9e24904cbbfb0b3ed9fb8f1650d5059c604db36dde3cc73d9a77e8bc764b3d7f28e5d1cb68bc356e6de5386bf3c835c303c74daa3bf8d37ee33fcfe2336858721c354e3fc7f5)
(br 91
(pk 7 22 0x59c5d32784c068f2ffa49ff44f3b2c37a3d1a0993fe48fd121f6826b471679a5b2b158333a8b7595d9741b39082ef93e7a15ffce27b01b3cb6ae23020bcd2ce394fa7fb30fe36b377d0ec73dadc1b2f6888c0ecb84157596d49)
(br 93
(pk 4 9 0xd75d99ecf05d7757479e2507dd9449979)
(br 181
(pk 6 18 0xf706955a83cef7ee9bffd36d759151dce4c7e4f7858fe208ffa23e2ea7a69ceeff66798e72b82b8e58cffad2cf8a01755ec7baae39f92dca3c50f02aeecf)
(br 38
(pk 8 23 0x3e4f729d247bbfddacdf4ab6a0271548e5303cd3accf5161b2b21e42d6857842b7fd765a5f8ad253c1276f968adc521edaf89934f0582492656871fbdd166285bccefd9b0884f70590f68bc4aa674676ec0ecf06dfc6a8eaa5ace3174ff0e0bdfcec63e1b8a178317476e93f0185c757fa083b1e3a9fdf85e5b8e0fe37a89827e13dc2f982ef95daccc7f74b61244777cf948b9e391c29e5d3ee39f63dd32aed126ece7c924f898a9ee33d6a69cbdd321e22d9fb477cbd3cf7493ed98ac3f29f1c4fbb0bcefa7f14061b559b56b442305aa7d45bac782b4f13fa8bdeeda7c6ec4f2101e45dbf4133cf7049690f7fc0e73ecf10b5df1ab95b0dbdc2bf87bdf9745423b699e1be0facb556df7cdb7faccea2b9df631c856044d38c495d9e267e5)
(pk 8 26 0x176aa0d4f1594e473abbf93df6842b4f139a1fc5604c984fde82d8789fdf3decc37cba0b824cac6af2847551e5c5099693fe5cffc50e7773c265ad1551e49e5d74d8cb3d713cbfa09d7e5ee3db33b9d429f2cbb65fe385ec6d7393ccb3f78f3e4f7a08ae3fe2b688cb0ae5af332bced7689e878e9be23911c2c14dff7858f87b5d20a55b4c056a344095bfe04fe72b8a7b2b6171794f0e7bf7605c48f7de65e5416b8e5cf1084715493e44fb269e15d988b4f7f556dc2159a211c2cf15bfeecaaa1feec0c35856fbe2ca20968b5a24243eae0abcc0d7e8f70d6a15926aa15c55fe7dc15daf890f7141629c676aa8203c344c5e7f479760ecf))))))
(br 124
(pk 8 25 0x19e42cf9b71e7f436f90a80b0824192a9fff3ea17d6da3acae8956451c451c1f2a073fc9b06390e823cb229dcac858ac682b011b6f206cbd8ef88693cf6f35b84404feeada07388ac8a147a1c4197a7c678362595056d758dc02c6c8c278f18775f53ab8894154dba979f62cf6951c536566d8dc4fda3e236de41b850bc0e57ca6f2bac564f86e0217a7b2607b966ad6fb6d77a82b33ba55163e6dc42f4cf0547ad)
(br 87
(pk 6 30 0xfc1b2f154586b6dee0aa996bcd3647bdcb53607413e818d825779ec37126bb798ef039c6d41b79e51fe2a85828367e09d19b50dcacb4d14b2d65536eb03d16b7ea1eeaf6625)
(pk 9 33 0x3697607a2ea9e9772a55e28e49b7f1c4f554724f81b5cac7356e1a8e4176b8752a07b2776335c503eb3fea65515941fa299f90f6d45899f17503f90ff55b75a7d094bd76f377c51eb012487f54fa352d168bfe4fabb4f13d77b4fa71751306eaa2f0d5e6496d0ffdc9f165cb1a5da6ce4ffbd8e255c84f71c50fd6ec1355fe5d65da780842cae7cb8bf14dbac13aba497679df785e5230b76ba6feedb1c210304dc4597aee7596d55c9f21e058fc370110e1026464dfd689decc1c9736179d42c42f71791f6b9e86c0b21eeb5055738acd1e3f3ba55e6f12ece274a1e5a7764c209e28b2af58a82f3e459ca463908c69ab124a6778a60f07decb7eb0481072b45d77672c740530c6c0e1786c18a6e20d8add309a5414f6d138b281cb4421fdb8a98f66f974c46f3a4b29adf1deabbcc2b81048eec490be504995ec3e3d88c96c9aec85d64393fc2098c2bbac80aef2ba82058f9f8957150546f8371e26198ce4bbf33a62b87c7886e42017d34b1b13c1cc287812e23e48d689e0f00ce5e6717c4b4a61b21fd6318562bd981577a54eb2b42c779ecde492c3a3d40838e11d571cb2b809e7d6758a9471b38d5b5))))
(br 105
(br 112
(pk 9 29 0x116ff2e85beadc13a36a0836cea5d565f224c0c9f2cdba33edc4fa482f06eccbfa6ed861f9fdcf2e3b1fd9d0bdf76c277c576a603f914d4e06fc2d24972321aa13ecb263fc494b29c26237d6c81787754af59b28b5b8394a1ff065068e1d31b15d42102db45677505f2791c9cf85ceb226360db3c27eb236e5b3c3c2a7768a82d905c5667a96df16f90db96eb38596e523d28ddb7d667745a7ce27d1f27e3653be227e822b42d6f826f8ffc3f233ea99c56f930432e33c4c353b89c931fc7353ff48bea1a8c6a47213bdd8a0e4c4e0e375f236738e8211bc4bb1501d29dc644acd9d104fd42e05eaf5b10866c7c833e91a8cdd68864654323b20599ea5063609d2ae75dec71de1f52a6e36b30d50e5342c847d068b9b086dc217101a7cfe77254034fdbaec35099fc0e2322d4ea8f3a36aa064f9c44685add36562dcbe5e1739543b264a899dcfe173208c37b704fd74102db259af2153896ff10f99e24df2ffa2c23a539d4d6f99d06b3613a49dc3a2998caad1c88b225f3bab09afcc505cff03c3a8762d10e516563b3b844e29b59a165ad22595694261f2d3cf9ce27d2325)
(pk 9 27 0x13e09f9798ee64c87fedac5f1971385e271cb69dc6ce71de6ac4fe4c3f1b138e4286cbe32eab213f969ce212c6c09b1976789f24c24d66a82717c6a8ea5ffd5181cee9536c28176a832e06c127f81c1e27319c414be944bb22722e7438539e55930de6c05f94939df4222f250bccd8e49ba524b64691b128fd54ac2f4390ec77cbeb6655b4fe4ff58a0b124b699f6e1082e50aaa52f3d2f99f2e2b65038b981769b44c75977f0dc4aeb13c2c643e7ae509cd3acc6226058943ffbb27ada5986cbe533d1c9c50b9721f9602998b0f52fd6fc2753e056d088ed16533fdcb7d12ad0845cc4de2fea16bf2984cf4b595cbaa3672830e242da72dca67536bf51c56e58160781aef459eb48eb205f534a1dd6b7017b4e26d9b12afd0b2d27d16975564c77ce00b4b31a8c56d12f9a2c880b0531acb691b55906c394e10db8320bfa0d5f45bcdaaed37dcef9a0af87aac989a568341b697a34b89f6a84e78a99e6be1eab829a7294aa33d05319ba065f14fe8fc0b758587eea11738b2715db966942d553e1f9f6acb9784a34476b342d769b327e39552d12225fa4fb6996fcd20a3723))
(br 118
(pk 8 24 0x17f5da5e64105e7190bddf6dff9246ee116e898ed27bb76c85ec71b36a8dd65b6a0bd6a1cd6028f1910b0b86d93da2cdb6e3ffa36f5a2dc33dd287e3739d3707d932d66ed17d08917a95673bd0dc7ba51a76859d745a16491a2d77dae323f0d109ed1678b65ce9eea2f0f38eb4de50b64d370faef3d9e84d1e3db710a2c64f10d0da98c2049f1fb1c1bfa35852798efa2f271a38de9ca2e58fcd61f27dceb4dac827a16f5a486f54d975a2cd1e70fad5aeaaef93dc4210cb7404ea48fc842d200f52f0959abb75a26b42c7746376abace23a8f9c5e74f33142ce2cae1ad9bb2754f1693db292191be5)
(pk 9 38 0x3137ffda86eb7d95db269ceee291f2a10c5a8cdd67b45f2788d6208355703a56d1b7593e49598178ab11c6c3e6b3acdd461a85f2a4fb3c20acf08cf0742c1d72c1f9917363b680978cd1264f9ec061251e6e07598f11f2b30386edb1e1fc5f1565b962f2546cf6095306c5e8b72c12ff035558d0c6d454e58ab53d70542f38a604c6dceda49b7d4a9e6ca28a5598686c0fac6790b9d16097a3e42643cab7c56f8e4d787356150dda3cedaeb03926dc0d9789631e795586d100bfc06209d4e566da4f3b8286b491e532820dc4217669744992437a372de7476daffbacab0d73e50a71e8b6c87cf57d45c7bde4f49e6213249adb366956551914d20a47ebad06d376b9e86e93ea5249c63cbc19a2127be54aaba9a6e6b3d28b3c5becf8b14f092a85f0c8fda19e4f8be5492d1359e98cdd356db8e1a13e5efe7b1272837cb13e493d3d9dc6e45bacdd55c173d3db28eb4fbfe6b3d0ddc6c21ae1fd35c67a8bfe7f3fe5e25fd1c523b63699ea6b4073586454285becf4fb8af8ab66ac0f6d0386c53a4b0999041772d89324db84fb9edc1d5)))))))
(br 178
(br 111
(br 227
(br 165
(pk 7 21 0x43a694df4e6eb9a76aeebb459288539b991df8f950f29bb29a5d5d31c8d35c72860dff626bf6d61cdf3da511e55713ff6dcc426d0b9f63c7c1b9283ff2032ae49530fdf83e39624a9b9be56ba98a8d2ebfa11fb43c64724887d1ed78957e9771)
(pk 9 28 0x74a93164ff51dc8b1dcd43bdc7346ed70449b327f56ddc590462fcd0ab5d5b7ba6d728e3349fd968e09dd214373f048597a1907b47765f4e1dd75940dc8b1deea2625ca3c3e07a8e1177d5b74bccba7a4323ddcd32a255d2e6b5e871f07f6b1c643f8f317b9171107db5fc8b8a9b46e7235e2e5d2798a1d2a8f970ef952e3a088919514e1d2e1dea45cee3de3f138d8c303a6e49753fcd5a8e7a5343947aa3e6d3270e5d2a43348d0ba723b4591f59ba81e8f63bf62529935e62d622e8a9cee2a3a1cda6472298fc3f2a2547c7426c5e5c3f1bb5887138c87ab8e1a25953f6ee0de19d32e4a9f9d2371883c311afe551743ae4461e7f56d48690fae294dbfc0755c29725d15cf4157b0b66dd2a71561f1c7347d3c279e8af989129d941f4f55ce9aa77a4d7b0eb955baf109e1d153fc340c2bbbe173e5e60b93e84d727dbf41354acc2215030f81c4a7fab648b9f51f510f57e988ab0ee443a7e1f9afaa25190ebb83ffa775321fdc872c872526ee4d0894e629b165ef1736a8e439c9dc6e3b8b66c0c9eb93a4fdcb0df164c47203eaf797bf))
(br 213
(pk 9 30 0x5d05e7069dd4ca700830f34886f8e768fff9bb89eba0f3dbf6e32993a7deac70c3ec2a6fa171dd7e43e5891113e94d4429ffd1c6591dc173ffbcfac477e92dc273ea7bd1a3d3d8314fb834a7197bc867a7f030514df45b5734ea7e4771baa05f6435eee7ec344fbd69d63fd74c5a170510814cb090cff5412245fb04ba5b21a7a85924b7c93af0535fa2b9613fdb83357de29b96f5469f7ed4728addd20ab97bd85b224ebc7ba21d523b26097b1ea1e3f86f53f61ad2028d08b5ca6f7afd72fa771b07547016bbe9dca20dba0d5f9de6c3dbe8100fbc9ae921d88e5ce0601d72fc058c86c735c35fc64aa1ad721e5370dd30367183768b2e75c8bab4cc643638c70e620f814dbe9a4297e5308944d628810d31c287c0cffd7281a05c0bb944f35d6169d4d9b7eb5dd414fa0a03cd0d7a6b6bcd3728b5c08b26b4d9740f057db906fb9ac6798182e636bae432e1c77eac7ff48a6c41d6bbef4c71417778f2e49bfdc7972a89402f44f06033587c79655ca1d8ba4d2558f3665c0cb4d8fe38d2360103cc89a152d45dfb0cb19dc3ea6011d9d2c6254bb1fa8158eea1e46b6265173f7f40afbd207b5cc61795)
(br 241
(br 31
(pk 8 23 0x96bd72eacd27a950312a59723ffa278f808f9fb7e4a9ee3d7b7ed2b54daa75306c741bba610415af3fd72f9d71ab7fcdd2594548e7bfd64c3aea7a694aad1e6b97d54eed38a3e02f959b5d7e4f97313a8ffbdcbbe48bb6a59a264d22f25a6490a85e1756e5495fd8f5692ef33153bdf644781094fc86316b8323d694e7a6397bdd2e6ba2e3f0ae39da016900a3c74770ddc32160c2f975c9a5d52c1d4a8f964557ad7a6cd98b808243f1b193d9579624a9c7dda1f970cf50bda468bfa4c3706e35a9814d8d6643259008d06fbf9fb4d9892cd269e5495216778301d239e643df87cccb530dc1b8d3ff536806a938c762f37ba6e9b34868c46cb405d41bbf2f05faf244a5f20ba6caa64c5d42e5)
(br 3
(pk 9 24 0x2a809acc87c872a8f3d1e8fc74a73493e52191ff57bcd72f023b752c1b051bb2af7c5c55775300c6e6b735cfbe4170792f439fe77050aee6938c7446206e5ae4fee7393eb49377e751f1e8e9549f34fbc7753f71ee920b98a8efda6dd57e0a5bb494ed7ad07c62f72f3edf9c49a6b479ab01973911221ffd870ca5b9606ef32daaee259643dd569c3f089ca6e21eaeb8fb54965e0cf9b5c31eaa9f35f68e2d1d3e82e392df06f93b9cd533cc75d4fa972fb4951d74983ea653553609ea9f9579617f387e3629ea55f7955d4283e773fbeebcab84aaf34329c771e4c65c2f691a0f922da7ce571e49674e6c373e4977e750823c872c5f21abf32034f3e4143e170c90db7cc4a8d399b8c870a051a7f1a7bf07ddcbf693a9390bfa5bff069fa1b8d9d42816dcf94dfb97fef219ef0255dc549f22485c35ee5382a9ec21b09fde51ad168deae5)
(pk 8 21 0x10b7fc1be94cb7c646c974b7c90beacd25a538177a2fc6e5f92a6c39e6a930f8295b0b966b58063706b2a64390f217259e87ca713fcfb91e1b29f5e72eae9b5efd8bdd58a6b4c9a1947a6ec42a9b0cf984fee1094bfe7f8e5ef45c3775367e4d2963a811c8e8721b82b582f4b970fc03ae951f2c8645e5372cd22e4cdbe271344d95025d1886e1403ef0cf563e4170dc15fb3c808c9edd5d52df1d7d2fc697d2f29bde770e4090ce2a4022e61bbebdfae3f6040a1b9900df8c68e51832b602199513f53ab5e77293dc2e025f0bca053a61381ea3f09de9ac3e0dc5d2a77219a41bfa2df2fbc3f5339c1c52e58c94c952c8f4fdef0dd532bddd4f536a74b8d)))
(br 255
(br 17
(pk 8 24 0x6c9f91ef7620bab6fac8e7a26813b8c7f67ca9135fb4d8befdae0dc7ef705cff72dceaa973bb1d7e9b31016b8bd8c3c98c7c7f55dac64f2e9ab6e69349ed7b960a533cd0e25136fd42276bc0805ac6b0b879633de06ea3e0dc6b069b29c360a8b87c966300d9eb97f2e6b9798ebf3598c5e02e987c2ac41b82e17b498cd65329fdcff80ba9a52af7828bd8486a4b21a73ba6896ba29632ae5eaa6ca79365df93cc2e0a0df5c6305e8711c2a9a02c42f194a888fa63d5b58c662bf5cadc2f5a023106039b0879ceb236056900b5807de79ca3a934cbe83ac6752f09d7432d632f5a1143f47c7d1b691f47c14bafe4dde6630b6c4533d7bdc485cb8d)
(pk 8 26 0x4dc6e9aef73d27295993453f4d219d93f6f3951e24255a11b9a33639bb4966374d7f2e14eabe96a553c0bfc8fa9bf31f00cfc3c81620f7eed4d8658098d2a87756bf312f18ebc0a3cd6952a8327ba609188d9e9cd25a5f694ae4063c65d1e27d923cf50cd20f8f2a3b09e9a5b2b46b93a6e2f613486d2e7ad5836dad383e521e5a7756973dd110c43da632c022ce552ef11e3428f3cc9c85a5dd68e555326d0c151966cb4e6b857448f5a47b4ffcd97100cbd2a05c9fdcb25504e36abe880ef60cb7ab35094e36bbcb9a4c4e23454e812584cb3202c5362881bde7efe948646c6e31012959aea5e750718a70836eb669d49cb7d4cfa03ef50f98f1508c7de2f0d837b35ec5bed017cdf9669f24f311794d68372155c0d86ae5))
(pk 9 31 0xfd6e65fb17a6ca44fea213668c5cce24324e8b96c2859685e497a2ddf496a3953d7886cbd950706e8e16f56905e332aa33b8543a1f31a6dd30dc36f77d5fb68ef06757bc9ee0da706ca4d16d32ea110d03a1c5e1410ba7fe0a69db42f1b7b11eb4361a213db9669cd206d7f787fb7539ee296bc85f998fe8281884034b2c84db7f786dcb08437f5c6b6d1ac6fb86f753135af55c69b68415d0c66590b5eeacb7fdc9c10d1e13e85fd2f73d5b54013d7641be9487da2317a6cdf8f7363db566cb5ee9688bc7e951b00fa8414d9ddba70d7fff2d02fc501e13eb8ac26d0bd5278964db1989ac3e4f14efc3ab92c80bed1a6cafc2f6c96434d6426d3afe8bd7198cd78e59bee799c63e5c625255c6e4f1575390b5e17d1c17d5327df70c9fbaa31532a9b254f7bdeef4b02a8fa8242f0aa6c861b809c41415d70fbddf418eed205191067780cd5afcc40403d4749bba98838d361d7b9c46842a13a8ebd85e327b368bc3417abeb5c2f754ab5dcb0dc04c54aa89afa029b13fbc27631886e0b9ede6aaffd08de5)))))
(br 112
(br 126
(pk 7 21 0x177954a71bbf10cfbbdef75697f56e717e4f93bc37962a43bc2e7fccf9b0a75581e9b69d5264f94aedcd2a5a4963ebca625b8a9b1b147f406e5ceea6c9afd3374c54ae12d854a7722da0b90faf79bc487a9536c73aaa976fc1d363718b27e5e1f86c1e17b3c258dfd3eb583)
(br 156
(pk 8 28 0x7e216559aa675ce8b533225157ff0f9ddae4e0275aed17431162f8da1654e97370c9cbb4364c225e21a93e233ca31381e7712a1cc7eeeb5090c3ee28cf85d510d49d6f8957af2dd690ffa12fea16432e79f64aa42ced0fd27d139934f82e52d90ffa436f53621643fad37c4aa4d472d2adcef76905d7208ab30c659eea570f805a423d4e74dffe2d564ab3d5beef87c0436a326cff8d9488517f239ccb741078a7ca19c41c6d91222206fcfae45ba6161ac996b86cf43ecf32664e176e7c8a57eb42d8eb75197832cb991754a3894d62f7494422874ac8cd33ab95c6ab21d518b9adfe83)
(br 146
(pk 8 26 0x1ef27cbad75fa2ca4a72d1757e5f29da6b38bbe6d8b87e7273b3d0db2b71c536fc408cf34eed06599f6f98b64bac732013e522f4e6ea18756649fabae3d43c166af7c8710402e22a813907ed9459440ad35e2e4e0a6aa1a2fff091aa877bbd39498d930ad1c0ed8c049dcf9449a7fa8e1fad63bde52ffaffa8534701004fc4b29db0e9b7bdb28b94e1dfa324e5d00b192d4735934729b03bfea4db9944d1f786abf29ca5d5aec77d3fd17b9)
(pk 9 34 0x276bd5931816e1aedff04b2f45c375fd527ddc27716888b8da582ebb756a087ccf6bdf129ca6abfe4f8d42f0287523b26191563133c1b99aa2affe4d4b5f97efe027e0dd2fb75238ef51a2e16284bd163bdb200d51b70f8a716e4aaf486690d7fc4e45f18b1b06bb0f19fb25505a1d72692e3858cf7a55e280976f9523dd499ea3b686db269b706d0f3e50c8b291dc845eb934b6487fa714a1daf10a94d2e20df5cbbcd5a2c22d71fa8e675c8bde47bff4f8eb45bb80844eb3f179254ef7fd0f4fe7f365c61a77e80dbfbc222cb73178ee5cc9c67bd44b73f51a2c12e2d556fef4df59545e9bf4eff8ef523ad0fffac9bf0f439baab2a472abd1912ca38c1b523894d62c86e9593df4eb706c595beba8cab13e5ccb7858ef06688ff5dea5b9a27e3a02cd5905edd8ebb4d99d6bdb28b3d2f0dd177bcbfe1222f0106d7551b2df450e1d2d3fae4d243e7))))
(br 117
(pk 9 31 0xd6359f7012979d0f85ff2294bef9f71ac3e2f7ed8f2acac20dd4fd714a55b549e9b0778d6ffc5b9685e51fbadce07ba60cbbd17ef3fee732d529c35ecc701fd1d4dcbb04c1b2afd9ec9ffac72694e759d637527d5a1d347de9b25418373901f31a94a21bbd3ca87487b46ec4efda6dbae77a0f4f7277ac66fd61108c82be595ce4f93c0e7b7153653d23852325d27cff06124aa16d62f75ba678be40f27cf64f3d3b85e8593e021f6d65ff835094ed9138bb7a7d1bd532f14aba227a6d6937ce3d1d3ea6c680df50b29c34332a125193e7d74945c5650fb086d550b65ba9beb8f52a4d05715ae4f95632f94d948f79c51e57b29c6b7c44e5d9760227274b0f7ae2b284ead06bfe32cabef3a52b2bac263227297dc135b462d53b08842fdd8e7e43d0d1b9c44e2175bcf5c51d2e3804a74faa7ecaa910e9ec0ddeadf55c64266749afda9442f76b63837956513ff24f4ddb2c29b6ea98c77d953bb44de5c52ac12ca2df7a8e7b69)
(br 113
(br 106
(pk 8 24 0x2abb61150dc15b59372c172eb0f38bbe71f2553d469bbe82ea797b6cb9370fe5ddc278aa5d2a326eb1d47a263eb9ae4af3a5d7e1b810bc2245810e82aae01522cb083fae32255ca9d52c03cb1ac9758e4b6bfbf28ab9660bcfd4ee3f9f84fe18be5c3fda4bcdc97d151f14e71ff4f30b75165e5aef93e6959e6ba9ce8f9679ef4f5282ed96ba2f70f367e273e88cf5f8c81058ca04da3f970aa558e254dc6547cd3e4eb205b68a93df28b278a89d6eeb2e2aed4a4b0dde27c909cd1a7ce50109d2fcb02b6fbc213e385ba0a99d09dc2d58da2a538c894fe02d67bf1c05be417638cf6ed1d5)
(pk 9 34 0xc795364779bae7109f6fe5c974f0a4797d725b9cbcbf0487c37016dea18b5d2d2a1d358293c2f5d35c7c7bfa1b80b3cd906f6ee20489e532e1bbe78aa312a42cbcc823bc9754981e5deb5ce2d6acefbb814fc678139c183fef5ddbb8a073ed19c4346bd7c965f89b1c6e8393c669445c7f49d36fbc62bf3180bfe3b43be5aec76d52dde3576e3744f4ff14e2978184f679886bfe5bed6bb8a0de5a94a5c26df7bd8c7749c363a4496bebf1df3cba2ea9ef42dd40d4e1ee552dd37ec4e0bf55293cfee90aaa9dcb5373587c2d8b5cfd2546e1c52efc4a97f38aa67692a4a8bca719f46bb4980cc474eae7289fdf4684adbf56e6d135a6e1f27bedd80cb79a3d8bdb40c28ee635fb1c5951cc55435d7de4ddd5465a041f0d1798d7e4d0ba15689ee5ae5ef7d3a6b43a1f35b11de8e2fb894ab91d9bae7313893f9a1cf77cd2f84dd584765a065c082960277d4efd949ec43b38cbf2e48824a735925a6e1d0f9fd8e8b68ebcaa6ebe42e45854192ec75caae43cbe0a021d712a8dc15950bd2fce5c9460ccebe5))
(br 110
(br 126
(pk 9 26 0xd79fe072e97836711acf574d49d3e92e7ea8e1f02cb12f5267e178fc523fbf65da3962ad3e5e3f751643e720bd34ff6bbe82e2ea7896c42fbf6307febcbd7c2ad4b9a07bebde1c52da1135e7e770fbd397453d5461d7d0a6d7d0297ff467ae9ba4b0f8e49e630ee194411d73dd7cef067a6f687dd548a75cc4bebf5281dd587227cbd4a9ed938bd8efffcbef7a1d4ada67d52ab087c7b78ca8f7ae548eb742c9f2fb862ca8e5172daed644f8b25f72cbc0a3e63c732b6813df9ca54a97ccf3bb6934f64f1366cbaaa24c92d70173bd1ee1f0ac74a8e5d405ac43fd3e9ed261f979ec6d7f82c3e26af8ffeacefa790e147bba4593f2e98c1547627121cf5f4e20b8e1e215df639fe621f5f944ba4b393ac1fff94b9408482c4f952bbac7e8e33bbeae4f422075261f019502988e4ba1f75016b19409df3902c142f6351d2ae93899eb97387df4d7afdd)
(pk 8 32 0x8b75d68b2ebfe95903f9ce2679af94ffbd2f329731ebdddcd7c21f07e7a377e0fa9c771b8baca7a073fceeb7da6b3fed26b850e9e9e1c05be54a4f389a733d0b7587b978cb0c465f3a9342da5b22482f840ea95f5e7fdf22f61523c728f4ee8ca5889ee3714ae7a48875367e611f81c264b6b1ff524a5f0fca86b4abac3ada7bdd020e2d24d6b9fed3a5e0bda74f6b9ffca8eecab5916223feac9ffda0e813913ffa7fcff9cf1ce502cc72c8cb5e56c0b1ca5873b4dc30e7dc85a8ba9f4286e1f0e6ffba6b3eed1f4374b3b9f87432ba7d34c38aaa9af65195d32f6bc542f34ae9ac7fded97e8cba74ef05ccbd244ae4d55b56fce38611e6c0b51829edd28594b65d5aab68546e715cd738139c74faf41112b0f52564c9847ea6c7c7acb7ffb))
(br 127
(pk 4 12 0x1f7287c05d7ba329545c145e07553d)
(br 152
(pk 5 15 0x32bdfdd1945d473b99428f1d73133ce207552d3d)
(br 145
(pk 6 18 0x1b473f26d9b3cc68740e0ffbf391b3feca9e0d526ea0a1714d89e65bf7efad7811d3f4ee1ab32797f36f45d02b1a2ea3e3944d27d3d73c72cb2a3225)
(br 172
(pk 3 3 0x43a554c4b2f)
(br 124
(pk 6 19 0x7cbde5414c6da1f799bcae495ca651792c457e650eafc08558287f2a556e72365bbd13e165f8dcb75a07)
(pk 9 40 0x35e7bcb9fb941f87750542c0f1f9e968a73a7cd318173dd20a55bfe5a512e8f1eb3a696679c728cb7fc5610d097d373c227fb915b86cd8fc0f0f83a4f7e5d7f34174dc9f5cacccf4ded21cfc36eadff2d010f9c7e8cbb4859dec3a201620e572ff87cc795364b3fdd20a512e8681e3f3c8cf0e79a5d164ff7fd3c632e8f2274723f5b87cfa3602ee6bc7e390179afcf61f3a42e65622127d50170fb0b45ee9bbadd23f1cb8a7d4b2dda0929cc4a31714ae4b551878abca6f231bbc5d0a3d8a57779592d68a6c25bbb446cbc6d7d7b5c8faa7e687d360e02f0b279546957a6717b8e47d7c8097bddddecb90e2f5263bdef72c9f3eb2b97c303cb4595b86c2f7a17c5c1c9f54ed7a2f2e1b0bf866d1103cb5d7baa3e3824b2969c473af177b6ab8a7d6bcbcaaf133c8785e42f35980f9b2cde8cfc2620d013199e2c87c363974d72ca9f2e2565f7681ed13d45d54c6f33898a6fde1beb8b4cee1340b5973c965d3177415846bd58b94aed3a9b1f17bafd664d614d93f6b181ec70f8fc367afaa63d07a5ee95265bf42f1b971e3943eb9010386f2a25)))))))))))
(br 192
(br 166
(br 162
(pk 9 31 0x1a46d3aea5328819fd4993542b91f90d7ce449a9b586b9d12c5700c7ed3a30f9efe110c362896be67c4d1f969ae74c573ef7586a2756eeaaa4c76adf49d225596a4c86a12f89c7e1aba7f89a0b68916c6aa74ffa95ccf9f126f96bd39cd7f08944baaad3a7fab63be96e1e6b2a4f1c7ff7c73fbe2cf9fee7f894a5d5b9f26a94962fbab1ad906974dd06fc9ddb503218bb1e77d7c16d9f14a89d693174fc9b775097296754d448bb4d14d9a94cfa93449cf5d50ad3e9285af5b88d1ea52d0bbd3cfd709bf7e79feeac4ad9291fa95af718a5e7e3b19725d14855b2256b9a443cf7ecd793bdc9b1a0ae150b61a4d5f3a58f421085b2fdabbe7f90d9e63949fe89031feba31bb8442ae7dd333c7e9e23c48eaa26f8be7eb54488c247f92952a58476c89647aef561a7f935df0a990cad4465be608cb467bd29a5d7d122f9f91e5a6ef9a4227af4ea4c32d2e6294bf6ba3fd3c2765a513f645f95319979a318d02319720d425232f30b98e3cf9a63efbe44d67b159177ab49d385448e3f12ee456190c619e9a572233b1de6d5b77cd7ab6b94dbbb8e26d265d31ff61dbffa4d7fb8ee5d318cfc7057de94770b949aabf6be5094bdd724d4bbf)
(br 156
(pk 8 28 0xa404140e4b89526b751d163a6ffba0188b3c67a18864e0384786d3a296ba8ea4d0b2d5deb75f88717947be2516ee9a7048edaf2ada754982adc699c7544373c26b92583c5c8306bd65552c35a1305f70350d36be3d16c2c94890d5c81fec112dd0b7a5b8303c0e55b4512d20ef7f2ea4d8e22c2dc55db26e197fef3756e5a1f650da125c975cb3d719a549aacaef219c4dd7bbfe2e65ac742c07a5eaa25c35bc7886147ffdc830aa3c8a64d3a7fce90fb568b5260cbe4b196de167a3f6e41038d069d29c62752b5e0bbbaa142de66187b8ee45e6072fa851e51e1a8e2e6fc445f79813fc0d8950a3d14892930cd9cfd791ecf05d42f32f80cb96e1ab112ac186b867f914cf5)
(br 165
(pk 9 28 0x47548903f55d347ed3142eed7a5543369fe276eb26c8e027563d9e19f7913b233fba2d455314cef1b54d55dc11a3f69224d2f82b9e7721a99ad5b0dc17aa29fbcd2063bdb2222f88c0d6e53b919e24ed7b1686e538b6dfa9e6450923f55727f9a4221d1a09294173562151aec35f20d6ca25e86e52095b80faf33ce29aea9d684674f4d3bd41da8adbccdaba6db955459171faf23cecf41773c3cdabd7a3da25a7159a2449885c31da9118353c3c76aedcda51afdaeb244f13b98dae712782fdd36b38cee53b69aa8571f82e3b3d5f9712e26f9ed1a57ceed2a8cb90b9cd11818e96a6299e52a5735af4589b12adaaa5dae0bad25c841a5a43133ccec7535ea67589774f3b0cd28b2198d75c89af79dc874347f213cd72ce32d33b3de171f39a5c6227f74ca24d56c15ae271f9a5c1770dcf6b0edcf1b83eb714ca745fbc5aa41bfa7295cc8f4990bb5031de1d34bbe5)
(br 177
(br 126
(pk 8 36 0x1488ad3816dcc3477977f161d78a6820af749a0721eb313764cf7b5a8fd46aa2955bbc6ba45baf92d10b897a3d9b0ef3df707ea48c78813af21eee81c8b165f529c542e3c3d9723faf7599ed97b9732b262ad51226bd652e4d7c599e4893595dee1d653dc8e558247e0cf79d25dae66b268f6be458b62fa580fa475de7bc684b1bcd06918b97b1197fcc6bd2ca385b77c16e430d8a5ca923fe48ba32948c1226f988916ca234781b793746759434efa101e799879ec039d4582ea501dba4912c68461b7202ef3524b35ba4c33915f23ce9521f3fae49a061b499d65de7815e911bccd7a6be49131bbaa128566f95f01d2bdc2f5)
(pk 9 31 0xca53a845fc592cff0d03d71b1d84a6abba73cfd6e759e9258eb98f0489f122d22cb6a8375c1b948caadcc8a8b5cafd93714eeca5f519568412690b8f78b08ee5cd0a852d249492d49be6a99ec991485bde6b5524e50464e49d13742a52d19e7ee29ee8fc0e7ca9423b26d97bd731e2788e242754617048bf6ea66500feb8b064794d8593057ed723bca10647c4adc34feee8275e2ac488ccf77546ce36897f7214a2a8d428bf79dd5381e1a7fc9e867a06f628e79c4ab60b94c23e1817de05c68652c23eb02a6e508c9af703acefc67bd06b4a3fa9955443033905e88c0e18b942934b90552995340eb33d47b91ea75093fccbae7583c7aefd23d35c2e0632fd86729b34644e12246828f6d7d57743d831fa16d9a1226dc7ad75a29b650c44ad2fae4755a1f6b925130b6cadc9abbc30e847e321a7b17de81aa9182a02ef61f05ca51c1971d51f8ffa79248c235aa485912d58fceab44d7abb6b8256eabd36a035c82acd415de690d03914a614853adabb0e57743bfdd48eb732b4a2c8ceaf68f14bd293779b))
(br 180
(pk 8 23 0x1ee9b17c96fdbba69296e6f5427b051ec18be3597a756c277f2e2ff7c52272fa848689d719d2db50fb2b2bbf162717344b867ed8e0543f78efc5d5323e8a3cf467da843cab4cad2086b4d91dc35f449acef8ffb81bbfcf7df83c5a45cb914ef0a7282bdd4996e2b2222d28fde272f9df7a6781c5b6a8b1f887dd26fdc43e792d4cf32a9465a6e7a98dc89bf6d32a8f8b5e79a51e53b9f0f88912f7a84d253a3f1591de07a740bafc372fad5a744be1b2b18761ea5b5c375fb0a24d20f1ea1ad44bc5af87f6efdb8647e2b245bd837d3a2dc76505e9)
(pk 9 30 0x1ea8415ef03915ee3d7a897bc89559916e64b7748b8ea113aca25f53adab4e8a6e40f2e26fa9c49e2722ad49b55b65dd7bcf48cefaf846d28b3de1df525914f4948b224472e7af36bea9d4f4a5aeaa9bfd80eca3daa0a694dbde86752ad46291f1def781eb710de80ebe47a69fc21badea5c69eea7031fc47a4aed501daceb2fa6c866e81b8ab73ff3cb72903751eb3e5d554b2241b36b7251ea99658f58f867b89c4b6bc4ef7eea85721a03525390c4acf0683e8625b51ef167aad97c9a4b83cdd23c4630fea6b1ea9c8bd91eba94ae59e323adb71e9285af4a7e18ce8cea9fde5c8323d4c67ca754b303934a65233eadadf87feab50d2acbd2297dff5b89c4a4329849f9ee75d57fd428908fab64890729c779156a5ff0c129b77c2fa584c1745b23e52d419575cc806e89f9d6d49adcde82bbad70494c8a55a2daf294d8f63ca734a84bf06fd9ef3219ca33c34bea32d69d29c64b70d0796aa67bb5b5dfb6508d51b8adba4170481e5ca5cb81c357fd6a5091972f5df1c57d164d9908c9dfb08d0c37557b))))))
(br 156
(br 162
(pk 9 35 0x2599f750579bbe0bbf6a4c912684bc9f480832f1c5cb1315d2c789227085591c227f8eca4d1e1513bdd124b771379f188065c2bbcc22c705dd277526e7c2b422f92cd2d9653d08e67de615638ec22e7dd3cd31c6a6c25b15d17ce404534189ac573eb97b84ba15f18d2625c789a7632a68c3dcfbac4a534b844ff55c70a6aa9377bf17251d7d8b0bcc62a472112e9dd8e9b0ab9fe78899747828e4358ee7a6ca75c03bf431dd3c4046b29689145ece78f12e6c4a0cff1ee974728f23a932dd4c89019ef4667c7d50e5cf1522862525ff70a646292cbe73ddcd20f16f1e7709d220e351dee1a93d362f9cd5c9da1bba7b2ac12fc9e8305019b29f2e031298a5f68b7303cf69b28973f273bd6501d1c8f3b2d0d2182e4c432c3c5d48a5dd274bbbddb23989284dd218779709ee74bdca51fd4f5a25a43650d6963)
(pk 9 34 0x2a9e91ebe1310ce5e647a6b8664103c927b0a9123e5aa385f5aee4baa70d472d0ea6cbe3b0fdb87b7c5fb26d5295c97d461125875363bfde5533c1cf7f748a5f90dea983e6533ce0eb2b19ee13d4a25ee5fbf6101970b9bf79874220207777fc590a87c65968431d501eb939312d7bd421d4b8b40895fb0a18ee595cf8c3d5b74bd39357e5f010e92cb965f7a3c11251df4e944111f3d063181c962545afcab39c6ac4b2ae1642c9d12c51623bcbef377422bf5cb38f8665e73bb1e157954ae4482536e7c225f137c26c252bb5830a20dce6b70ca576c9917bcacc0e69cab42d167fb737b03c2e72b9cffb7a391ea6d13228fbcca8a7a31cbf5112ee8ed8cc412c2132adfb3d9efca4b3ad094c55890ddcf0881e9b7748a43320a3473b192c63eabf4781b480c3e4481a6824ab39a9665ee9d497ee70e840746451a63c624d0fdb972e1bde34a9229ebdb5ca4c7554061f972987b1f50a3c916b9a5724d526eec2270a77e861a13c7))
(br 151
(pk 9 28 0x218043a3b05f69b79e51526fd895425a9de7bc6e8f25bd39881eee1aea8a41728543e524300b599e05dae5d52abb8ca1536437b2aba662ae536451ba9804ef14c1e1ac86179ccb47509cf6a47fbccba474975cd25bbb722772c904760912874a2028f557a721a8e0dddd8c5f0f9340f0dc6bc43aa640f531cb96b525bde62634b9fe1d1a29bd00796a50d7565f3975b4d82ee91d89c0f259890dfc1ed8c472e6b7a747bde7a53c71131e5f5a94e5a0a92d42e6e50a797264789ebe4629f2c2373d9444b5479c80f527d21c81562bcd89ffd39556eee50a2496127fca6776cba5fb774ab12b94596ad4ff29d448f492186446435a94b5e8904b2b964d0221ba44621b3de8733672c96a4c14ff1a112c535cb73423ab6232e89a963bf42be14b1e79d2726cc79cbcb2e17462a7842776cbbec4e6fc859eac770bcb89d361a8598f7391e86c623d8859628c57779974dc3ce4b94318f2dcfc72f)
(br 146
(br 162
(pk 7 28 0x558f2dd9e4effb5e8b739149ec27b0d23dea6ca423ca2db514a69af7765ccaabfb2a8fd0c6227e58276527a9330cce96b08454ad7b23a6ddf3fc177990dcfb9ee5e383f433da5d936bd721510e3db37e5a9672ebf6c9149b433d7739615650175a62ca680c482a2d8f3bf7ec7259dce424c488c8f4b02f4ad7a6d7e6bd484eee43f7)
(pk 9 37 0x194218e9fb9399e7b3594d57ec8b776c8be4499ca51d14437a7bfba114fdc33140b2799f269ad84727fa8eb91dbdee5f51b8ee43b50e48c0e5b23b85d91e25166dd7892a415b931453dd73e1319d4318f34893f320aafbf61d3ada853f6ee914a4f51e3b11ad033b4c51c97c9ae7038ef31258756a373dba8d2fc468973c96390d279eceecab92fcb8a4d54b427eabe976bd6a3bc277b36c487e0b8e848ed1a3143574a4f9a21fa70fcdaeea43f1325c435f0a4797f9f017690ce410afbde3bde9c8a9709105c9c35558f05296232f54b94918c4beea976e6ca231376df91e864f356ff9baefbd39245cc1744b0d513aca556b0d5cb863bdd5b2093abd95513ef226dc8fd78276aa9148391e8a65ee834a585377bdb2ea461fbb99026d18a03a936d52abde65ce453d13b9a05fba05e3c27a53abbe1a776279919b5947b6a975d84c9abe05cb7ec7c450fc3e3947f5c7))
(br 126
(br 162
(pk 9 24 0xeb37461a932fbfc7eb0d7e7fe93ae2463058c65dd901ee1e02752fa6c2a48b9ec731937299e6e1e527fbadcf0ff6372cbea1316e594fe34eace9620bbcca15f35917cfd7e2d80c06c6bff71d2116281ae3526314080cfc03637b94a4139665077e0d72dcf3bec54af373e1563a931cafc777272dd2390d7b98bd30198c7ebfcd3a4a15f73ec726b9655135d313cd7b912eb7e39ec7a65ca85688963b23097defcd3f230be047abe29b29c92b2cd94d038dfe7707b1ceb7e9590675d37c76bbc778088e3c525fb3e4d0d00d464259be7ba1ba422a3779aeb023bfdd383514ccb29f762586ba391f2425233d8f49af74bb81aa5ee9b5facb1caccee7bafa858c52b174c62be6359acb1f919b87bab39bee1a5a3918fa6247a706188b6b8c9a396472283c077ec75de3bc76238f4b)
(pk 9 32 0xc5c35c81e9b164a4f43cca4697d4702e1bab52818f302c5362c9d475fc1f8ef483acf17fdcfdef96b9315c303518ef0e8b2e97b8febe6b069c8c41e9bae33fc77cd0cf652fae81a9dcf0ed8c1fa240a6c26f700c754934e413af2cf6f7b4eb9a00ebcc5e6c8e5f56d360bbba44839eca772dee34025f7482ea54d94e63775e85234fe6b29b51bdc0c76bfb93960f3ff68a5b2b90d3e51384bfca01e5b9a7a7b230fe7f547483cc653807a8ba15c186c7cd74d413f942b95deca7b06811d35dea3dd04cf4d94ebe13397e6a52e4541a9bb431ba561a9739ba726555f73697236242457cba221d0a1496181b92f82913461d1de3b1f81ef731bb834eee570c5933dd20785b2481dee3f846a8a5721f77513687fd52c0201187ba6b979989f99e1fdfbdee687422778f0fc631c82ef78d554781a9372ceef4e113d259343ebfc7))
(br 111
(pk 9 27 0x3bfd9498a5a69218ecc409fdef18f2d54517a771fcae611c62d648604227551244f677f4e3def33a87c470219da7bddceaa248dc9fb05cbc0b8dc3f17e382a5117b9a62ba4370880852fd5b2df9f0787e11ab6058c62396147845b40286690f9d5fb6d0fbde1106a381e5fbf9eddf09429d5df630f6e7d6e6359b089cffd43eb2c171cbf771d009e6ae60a62a6db5d20b94ae81e431d476fca73483f8e0fc1a886e7a63178484610afdef3d3fb265ac731d8d6e0bd43f079dc3eb0f17fd58fc3f1af29d6d4f47b54bbcf3972aa51391b8d797fc87c7577efe09c2b779212d26816eb6c9a412710b3d5978f879d75e1d161ec6e19fe1f7bcd61bb131c2bd2967531cbcaa7349a3b13fcc8cda14ad8ffde049ba58f60a370b502420b94aab64376392cb0f7a75310f82e7fef9ee7a1d370f271f87c37193a40e362128dc64a71ec476bd46e1e4e321bd521b18079193591c3e359c75bba53725a6c1757303b48d)
(pk 7 26 0x31ea10b164cf9d92d2309ed4929bba957ab3dd48d21ae99b3bb1652bd8c4620dd594e536e18bddbaead1613fcf38320d7ef73debc515f39d7e18df88ee9a12f358a46e0c830825ae6ba4eec73faaed31d7e5a77f78ee3a1f)))))))
(br 111
(pk 0 0 0x0)
(br 185
(br 166
(br 117
(pk 8 23 0xff3cc4c421d14dacaadd64d7236daaaa2c8c538f14f9a318ffda67884eb8f17fe4abd25e47fbc29ba45fdbd67e077579a6b3d9746863b1f594b9f358bdb7dc1a63e595048eb956ca8c778ac3afdad4d67be51093cf60cda551a7b1fbde4f1f010d7b81d549f2da57756a297ae54b0f3aecdb2caeb7cdd33cbe75fc9b4b56a5f77d5566b7c37375b2678ad3c3ef43f268c9fe0a17d4ddc1ffbc6846e92f4aa8cf6070fc2b07b6a564184f2b77d2a6787dff17bcdb5f152bd9b)
(br 109
(br 133
(pk 7 21 0x25932c596aa8f3ba58cb1fdd363b98ab9bab33e7f09a3dcd63be449f7c173a57461dab294cf52e08f345e9b137cd4f35ea8ba7e6bd89145bee8f09ed047617c5d593c0b7bab9ca87ed7126212798bdcd7a58bb2a6951dfb1f084cf19e9ee208e37)
(br 73
(pk 8 24 0x23fdc8787daf3de5cae6e202efbf6da4f0fe5e6bba9e03d7a828f599af9700ca9af8e74e6f489ec67ec6e2cd4f6bc377ec1632d9ae202d2cd7926ba15ba58e2f77c3edb6e259c4b3f762069ddd21b8fd2aba170c79729aa9935a62031b4f17925edf3de93af13eccd7f4bf60d8dd6fae1ab39b953d1e4501bbbeeff8ac970f31e91efec170dc49b5fd64dcb3ff968743eeafdbad941721e4947acd55c8bc5)
(pk 9 34 0x4b43cb4920debca6b721e97f3126b925f342ddaeac0b27cd9af67dcf98dae6bd66b1c26e7cc667eb99b45fd225b5d9e25fecd78f9fb1b801f3e6bc3c24f999ee7cc61f25b5c5b0b7be74a586e4209e23dbd65bfc50b624d85d2210fb5cefb3c4a75fedb0f3ac6586ec4d717b472acc0faefc807af2e9950e9eac5e96e9895fb1912c645e99663d73359254640597f349b6112bf6caeb7c4267c32df24b1f132fcc1f4f3ac8dc17f4b119eca4b3595533ee68346eb5265988af8a7ecbaee068a5b5d0dcb51e67dfb17729e6b4c081a3e735899f03dd3df0ca3f334ee95551975ba703a74bc77ecf48aad88c959b13d9f0dcbcf5a68f310dbe49759e1e0e35533d8e48897d2ca08894649b23639dcd2ca34e9ed12f9f59be52a630ffb936771785e356698ad41a9e0975817a791808243a953be52ae621f6912d668cf1fc7282d7657b87c3f654f74e5c178fdee0b3608ea0a7bf89e4bdbe4514e8f0dc85d7af0bc67b16bf488aabfb713ba5d04b09acadf0b6e2b5d66ca957c93d3617)))
(br 112
(pk 9 31 0xdaff9d62597403eaed119915cba8ecfcd78659e3b2f14ccf178ed6e5ba22d19e02db54d7df037547ecae4510b5d6e692d7bddc1b35e2dd40c3a4b9506db5461f5bef788ca6efb8a026e96acf64191bb893849975af2e1dcc54b6b927a41b735df6c93e712d2572685b5c92569b0ac75897ff2ab7c0b73fd6b3529d7f21ab263340b1d6cf24c959b10866dbe361f8f9d6de57794ea30afde6e8b33f59a3158e3b4b29d36113fe5c6be5cdd8585e0591adc62e23badd6865ff5316e3f8db9a966313bab0f94d412dcc89f8594e58788dd675ad3afe6afb91622d9e7119e22032ed126c84e9316d6287e3e6926ceacf0f80cfc461ffbc36563223118f5d06163ab3c643e62b444eb742c4fb74d32a02deee2bac67f5950407e7ba13ed22738884373e2699b2985421aa1b6cbd)
(br 110
(pk 8 25 0x3a7915c6b775b1089457267cfcee775d2116d33e690a896ff9f8c4ff7725c1cbc770a05c70d25ee442262ba83914d4b2f05ddf0f81fba6b0533f2a3151ddd1f939dd0f7a4cfc733ea398bbeb7c3e6289cfedbae12fdc9409313143e64274b7138fc9e69cbc8c1799e75da6b19eebfe049b15bab25ba56e15f5fec1d0445e3f0992c6cd96be5595c1b2305c1b2139aeef49af25b1ccf7140abaeb03b0cb86477ae4d7bd8b99ab3d27a7c7f054bc779ebba252e4ca8ce22375eb98e7f2b3ac56b93af5ffb085b20a8bc4fa4baf5f6f6a192598c3e6b6d7bb1c261d7bc2e6f7b65c8a8e021d33e5f12baa2e54f7bbe51ee2f975a9ed5)
(pk 9 37 0x11979fc3f6a5ae8bbeca4f33c170ff65546c4b9fc5991c143ec745ad0bd4c7749308faf681fb54b8fd74260fbddac97d77ec1b25ed4cbaf75b264f9694e716c99e4902656be546bfabac24068bea9c4f16cbe48f8a10d183f42d6a4faa91968e6fb84e95fb21e0b9ba67a55af2b1664265233899ed942c9f29dedef168b48554cf4adb81c9717a284675fbbd32b4896ee2980f3becaa0adf2f328c86e22179083f546472ff71b3d46820e13ae2cf73f2303faeaa8b7b14ddcb9750dc173bbddac1a148b32f5692ab7419cad9a33a815f20d19eae2874c46bb36bbac043fa3293770fe8e078ff2f0ecee2f9bdaaa8362c587fb9eed2365a8c7d59492f72599e7151b8a8bee8b0f22d6a282fea21556b9444e8fd0b2493e0b2a073dc3f109b4bc1b1a533b9478e494adaaabba697a65f78625e0fe5b71462156c056fb5d67b25f367095675d7829243a4fa160709270f6d724456d9259d59933cdbd4372f8b97b0b84c9e1d79d598ad8fee4dbd5cd09b087496ef938d8849f2d0384ef5fb150427e973db09ebf64f659b)))))
(br 162
(br 151
(pk 8 24 0x841dc9ebbe7b5267f9145a8aed04ec48cb939011224510bb89f1192d47f4e1a12c1f2c1b153a4f1ec6551e7d6b76d6c97daf8f278288c561a64ee84702dd6e96d3d9b18f1c31ee93d84cf72cf53618f744f6361088e4188d8eda31030a8e51e7f4db1db695565c7a77c833dadcb5544a533d118681c9e1b5384f7592d46b9108c99e0c678466c9271012d0d63fec05e5715884e5e508e231915ac4cf974622361da1a110113dcd63094c6f4e2d98c59e278ca482bd211e392d1e59cda9)
(br 146
(pk 8 29 0x478912fa5847b2f896471ee891da1aca2db50bf1eff08f9606b1e7c9c3bf4e2e516211d91472233886adb1e49159923e6c3127fd9174a18918ac04ff0d1c924c63f195c955b71d369e31c8dec8f0484fbf6b727777ad37af3f623c25cb965aee538d7bba56594f5cd47a90a49ecb7231aeb6a9472e997e5c8f12c9c544788d8961e6eba69b1bbe7ee4dc124dc5daa53813db1cf4460d9b13d576bdc5d52390e79f1557d8ffb43)
(pk 9 27 0x74f53118e6ea32faabcc2af7088c7ab72a3b96493b8ed54f41b156389fa3b53ba23b72d38995a52c32278d8566c633dcc9c8ead79f28b6bca7dcb9d94b5533ce931b51c9f84239d745f63ea044daebfc1ba0df2e2a6c9a7c93a58967f7bcb9aeb2d10d5d5ebc8787ff10c52fa9a472031e174c88c7248bdd4ae93172f687ff77addd126c58e2ebb9d27e120ae79a2d97c29d7da80daf6eaaa3c8f67884b90ec3b52c554cfa3cee7f2fa58a4529f66031f872fe115994fee3dccfa5b29676ae297472034a775845d0ecfd4ba6a5798c6166c23c5914ad36211c2267cf696c252e512ced8e756ee039b2f93cff134e45472c2ab3479779a395aed16a965d4d9fee913daf636d1a3df2b0856c2a48e5c07fb2192ec23f6bdee2e6f93a5ee3f4b1371c17341ceb0b189d8ee7fabcc2b3275825fbbaee42b9752b96a32c7f9914f14b5273e5dd885951cc4347e03775ca5f267bad57c0cbf7430c6ebdd190206c9dd6eea6cb94d19f6901a9011720c597a755289497c0dfc939ced2e94bb13d3e390e3c2893a8eb90e549dc4af4e078be86767740414ff33e247655a9209a486f774865364f73e105d58e6905f311136b93f1595)))
(br 165
(pk 8 30 0x11aa29a8b9c56caf4eb95c6591b87b9ae735918d32138657cc6591dab6456c86768ad4c878688c9e7e614d0ff961d0bf6aee5387e0def14c28179707f2ead9cdd77f3a8c93cf62b6165358742206f7a5c34ee0b2a4ab491e0bb9a6de592e5ae73f81b962b5a9f92e344614cb8ce525c5d322eed4dc170868ca67a6d8f358d9475aeb91e712d1e43a1a2b4bb29ddaec62682e8f95ee92a1a4a2d448c78917fc8a3b3b9eaf9eca7158f5699cd5a73769d72a0dd48372824d6a6e58746b0a06359ea3c8d0dfb)
(br 169
(pk 8 34 0xa31e4a703d37cdc75515b1a460b86e625ceb944ba143a0d9bbdc9b8fd0dd302d1cf5d221af821f5a99fed77710fde296bcbef91dc6e4a06cfd2c0985692e41836596a62374c7836d796aa5477b9a40c538f0fcf21da59881e2e88b2ca9af83474ca3f2574f518f66b354114ebcdd05deea3ba65d317480facb842fa818ac378f2903d54065965df1c96986e643e3b278ad4cf6556c93cf6090dbddeb0b28327f6a3ad4d0cf70a1d02ba8d1f2d7f52514cf43aee21b28791d0f97dd22b12fbc5b8d0db9d1ed2299795)
(br 117
(pk 6 31 0x1647e7fae46ee71d937e5990487ab6a39edeea66b0ccdb266df78244dc6f95d2c701ce4da4673a556a0935b1c916521e131f8e40e340c9a024197c4e8f1daa8f98e3a7a7f)
(pk 9 33 0xe58721f23634d7a918acf87413971e4ada944e9fcd06f8a1f8e4184f2a3a96d8f6a9529ae92a6d521fe8cd872950b8fba42eed07827dad7035f03e4e53adc0dae5227e52acaaf67fe6c8a1c896c0f749b57c8c3f5a928118fb965f9b12b9f03c8aaadbee5c6151b972ee07e5cbe06391867729a5553aca1d6bb96c45a68f15bbe6b23c2c9225106f167164c145f093dadc9c5647855480c2eefca80e6db41b1c9475c6dd7232d417284b0a8440f272487e3e9ba6c9be70fccfea4a9c873ff6d74dae6b1582b29dd4c9b847d4a6538ad54ee951a2f84e912903d72450577cba3914d4594d6629dc35af8e1f9dfde5b87e372493ed96bceef78ac4647cdb1cd608ca97dd3519fadddf33e7702cff3581ec7082711caa832942c4a9f99f42dd35c9afa8259415b437dc050444b0fb5c904e25c88ba96472ef9ced60c2b2a7fddcf7e8914a70a2c71fcaae49677b50c58f5339d6a8b2968e52d469afd32fb688fba0a80fd77f32068f874f5d4725aa3ba4fe6b4d92d94ee2e5d4c83fd9722369))))))
(br 165
(pk 8 28 0x3df1e5f1d9ffe8187e1595371b1596836a1b72d543d4f67a159e4ca26a863d175a81ac3109e9781f2717b867fbde7a8b8d32fec6b2d46c9a171d4bcf7ba39f05dfb65552af6a5f0cd07f5cb3b86f591eea7f1d0bc640bbb8eed6751a5f1da2e7b2a2e4567b70d171da6e5a0bf43f7a865a9563c367a04e3dc52703534267743531ec277aaa1b7bdfb291f46c5f422988e1d72f5c55655a96d08bd2aea53b8a7aeb0325)
(br 117
(pk 5 17 0x5d819efd1f29cb46b535a824e9ca7f05136072af6e58f71c7a35d62f)
(br 189
(pk 7 24 0x4b8dbdcf4c7fa1f8f94eb9049937f03a6c620dd43dd0ba9e928c75ceee531da4a63ee394c0f4dca92e1f3c8685f3ebf90f2ed08511ea70da6ceeb49ed6aea3b72c346e7bc0d54f4a7fb)
(br 175
(pk 7 25 0x4cbe5d1e58e1fbbed95cbba2e365a1ffbc0e1f8d7ec11953454cb5eea6c956929dee7a190fc6cfbfb1e4f7250622c134d8dfd1e4faa645cb31e1747ea3fd29c959b5a9f7288414a11b2992c4a1bd450c5c3f1b33e4b03a2cf5eecab903751428b94d1e953daabf2e284ee2734e1ddaba46cfb94cbdd7b94e69039f63c74868dd53a8d405157b033e997f)
(br 186
(pk 6 18 0x13dde931b05b50d4a6d729c97aa5e1101e0a7ef781beaf794cee628bbba374aa6cf5ee69)
(pk 9 28 0x77488744cbe7ca6713ead4a42e8dc7929991d96a2bb9129a4b5952efd9556aa39ed2efe7dea7a7c725cb436a1173afd916fb9c4ca45b3f545df999f6550bdce2a4429b3a6a1e9117e96508ad5c36e1e6e885d3586239ee4a5e1947a5c0f7fa583f06f7cabbe07fe93f39167cf6693fc374b5c874761f9929b2969bbe954d00cc8472e9ebde5a67f0e96bbe9726a2ea39f655d2c7d716a6796190a259d2b503c363f3ab4b04fd12cf22ca8e3865af563fd3a81ca98e962c8569504fba6e643f7525257f606e643647fd533a53729e506e247eacb129e968f2a384725935d3ae750a2de5496d76881d544abe973758b795ea75c59ddd102e3ca1ca03fd8ef279956946f6759b946a10902e5f29532556e9b9296eea956b96da828eb27553dbf6f71081bd10a2dd2967777cbed76e1e69c0b29dc53db28949ac27fd54f7420b9b3af3fca14f3ad48d979d67a4adbb45ef0525a2eca1b6907696e1a55173fd8e22f2a4b6570daec512fdc4d0a6563d519f5cb96b50305770987565ec53d9fe67c594aaab6992dd6f72a8994ebe019ab2f15a54b4a71ea3cbb1)))))))))))))
(br 87
(br 117
(br 146
(br 171
(pk 7 34 0x22fb95768babd0a8243db4f1fc8ed849e6165e75185fa1d730a4116e38bfff1576a7116959375180b5d4e2ff589b96bc6faa315afbadcf29ecc670039516d648acc0be32e8fc5fb5a13894edae789c572cc53bfd82bf7d012e9468b6b1d9d56899423b5af99431e5d8fd7ea0acc2b96a551ee78bae2130263cddb9e04abd86277a06bda5257dc5d78d4976d79b)
(pk 9 31 0x6dafd6acaeadcf59ab7de36bbdd8542b3138175ba7a5a9aa1573126da04b3e29b7ac0ad45460403375730496874158eebf2c10a25d02b5756539d674ef369d0b6ae630dc575fd16691b0c3d6d1862b03ae3746ef563e577c7c9e81651bd6a714abde0a5a33a8c3a2145b96715a969acb047fd402095a96a79ee1cf18b4e83cf39edb756529c7bf66c48b96c760be8ac5eb533a6c32ddf389b7431719c02954d04bde7b5ab28ac7978ca7bf5f0cff45eca73e6ca29545c37d5cdd5fecbf523294e05e3284f20130c771bee5b1d827a8bbbe0138a1d2bb61962ef561e6fdcf7d1311e78d1fd6e2824f6b565052d7fd66aba68149a1d35a45eef93ac9c02274a36d0e629e46bbbeba3c226b50974b5c54d9421522013f73dd6b35f0fc68379223c99f52814ded1220f36df595573d6bfedcb1b57f0442c0975fb6081e7173dcb4d8f2904fda844e2b289eca76b9dca3ca9b321fb9e876d828e994f601db0fc0428ac3fb52d1be1951bdec1051fa6e54db172cd4afdee37))
(br 156
(pk 8 27 0x3c6689af1f7675bc7f2a50dc4e198989fa37aa1652842b8a092d4dbdca45d157091e5cedd22e94f95e4cd75cb332666d779afd4bd622f35fa1e53cf76b9ad7e091b8ffc5bd1cebc8fc37299b2ae3f3616dcfbf6ead72b0dd6d7141c9dbce70933e6e838c045cd0b3acd29ae3771582f1f74eaa3c20c5be94ca0ca1270b652f71749fcf00fbb365bde8f7f3eb0be9a8b55d663b7ba84a6fcf182595d6e7c6fef)
(br 91
(pk 8 26 0xceb13f16a33fc1464f68f67388e3575d9fe4f27c3bdd36f57bc277860a774695713070fd5615fb9b5497ee7bf65e538ee83ff8e2039c4182407ff27bcda266738d47d3f7568b9dca2e79930a1f0dc6675bfc645586aa41fbd26bde0a35ffc136dd45f9447b65e8baee8333eb835e573adecea09c5d43f479ddb6a329cf687655f957e732ec8f61bafcbc82b5d9c193da72d)
(pk 9 32 0x1b837593ce3cbec119817bba4a5dadb0fc4d7e26991b317c6e06ce0076defedb25203b4916d388403199a72f0dff9166709027a545824a27e062b010dd8ef72944dcf10fbc777b1ea9c33e6a3e82266ce5d612910bc68b3a8528fba578ea07479b90f9a8ce3b0dcb2042efd79dc819d793375922137ecd22129df25d73de6272681e701f49b60ce091951aded3b6469fac77d4ba7d011f3066f0fb4db0303ecff5dc17fa9ddd2a4d7e524d6d5bc15a72f19f29c70bcd08d3a6f4a211394e524dfc6c75def67502b38d09a030252676386ff56ff7e5085f4123b0dddd1394ea53ee127d66f18ac35767b6a1d5f5e302076706ef62f639cb6a57cbde14672f2fdba9ed6a1bd0bfe5394ad28c53d576027159f1789c34f60d1bb89dd147db28d1e1b9f62ece3bacec10ae277a2fbcf9c09e64799adedaca092f0bfa47a78cbd736a0a70b6db7bf400f0dd2abdd978d0f18fda8532e38a13fadec90145de35de5582807ba2f714f566ce2b5a1efcb8eb9f14f))))
(br 113
(br 171
(br 126
(br 158
(pk 7 21 0x2dc70d6d9164fb099c720acb288ff1aca2f06c5933f4a1d8a74c9f2edec05fc93d22555a9c7257c7fba49f5f5a99c222ca1cf25d73eb2ca2c131771857cfcdbf4e1f818e971b1d92e99d35ffa17d681e27ed47efadae77f2a868b206c764bd394be9dc7e5dbf8c91faff38f8feb5298bf943a6248f5)
(pk 9 31 0x7c8312a0d470c32f64a92c36744aa9c101c59d3bf2cb7d0f8fc596572db61b77332fa826e7031e63c52ea652f072c329a2d1e3b7564961ebf748f2e701696eb2d935d980f7dda332c0fb0c3e1335b9dfc2119b46084123f514efcac32d3e728ebf3f4768b3d93e8fa3614aa8273ea42fc704c4cb2165612c3db3996ef87f13776d622909bbe2d293bbf9f76984592da150ae1f673042f3883c9f51beb69fdcb256724d6215f11e26528ecde4ef216cc75103024a5b2ab73830d74f2552cc243bc8de104dfc9f06fb13d9665a071baa4b0f6c92cfa3e6202c85163c423b64dd5d8bfb4ff412af6f916c34b9964aa792adb0da3cb2d6b04feee3f8bd575864b0889ea42fb3677f8ccb0b7556ac77393e3f1772453ea7d4b01efe71278cae5ece77c7cef899dc68a695ccb72c3a1b0d43a3db6fa4fb9d8e27dec7794583cc27651fc8277f245e744a34aa2c779788c5042239797d2c0581bbe9104751fc82defe65e5711efecbb27101b0a8e94c73f81e8f7708f07b17394c35b687259c33c97d94fe3b639dda3b4078f6ff67d7))
(br 106
(pk 8 23 0x19fa0a0988494099fa8e215c6051de56db96e71f0fc966e947fb540cdaa21a3531f68f68171c35fdbf12c6e258fc9ed12f4a8f66baa95305a7ca654b13f08f9aa4f28e2ffe7d1313d492a671c3c3a0972d9044f165575b89d0459de251b3a7fdcb3b82cb7519f87e770dc33d5aff265dbe2c99e2b7c96676555dd30993f9c0a952887ea7445463e509adcce8592db57e1b816545fe31948b2780ffcbc2fe184f827701f8daee59b64f1b957eb1e6e7d178fcffddae31e4ff832ecf98bd13f85fcef1c787b068b51c093fe6ce3e529559c310d197e652f59fd28ece0cffdf5fe7fedc326202113f31c076fa54c4ff89f398ebf1fe09374581b040b3fd2a3ff186768a36773aae3f7f008fc296efa327f42d820ac71f8d0ce836d7d3fc7f5)
(br 96
(br 114
(pk 8 27 0xf909874f9e7df2ea6f2cae069e1d0574bccc40fdf45b5c39dfca6f11f044d778cdce9ad3a65bb4c7892837c69d1535912f0d37aa3abfa58faf0f3f84a7fcd49655150c9d8bea6132fedf86eea25b1095c26877c62dac179a35deb7c5ecae1d5f89dcfdfccb17c376dfaa55f904b7da73b8be0c15b57384713837c6e5afc937d7ab864153c9f2294fe98355eaa9bb0a8cb479a5bf8223e3b17cbcc1b0cc452beb9f3a21baff68b422e7518c31ac4d169ba94377c8b4c9c76f3a2fae9c7c3ceb94bccc430c9e1bf3e1bbd5fcbf1d128136afc53a2f053d9ae2b86ef88c8cd16d5dd5cf854967d69d162ad571be2f24ae3f93805653cb404c11f79df9d9)
(pk 8 28 0xb7c274f60dd483cd5d6944c73b5327852778316fd4a74063a55c29abbb95792d874fe5cc174eeb5e30d5adb9de4ff9561ab4708a65e2ac9e1bbeb25a2278a99a1eceaa6dc66968ab1ab4e03091f1558396e14ddd48bd2cea1269e0383618b169bb9967fc9e4e5b8b7a854e2ccb279ba85b867ba317b1476c90dc61afdcb0113b9f3076cfed73bb86132fc6be91daf92c5a027b42cabc58cdfa35cdcb2c950df049613bd30f223944597983e04170f6b16cdd16a67c4531a868bc2a2e6f3a4f7ca9466aec1c520c332f09862f3f13e2370992ce1b74f67f5dd18f62f6394b8d512a144f8b259ef9c5a0ff509d34e1de66bce86fcaef1283f162d2f3790dc1334f1ce8296e951501a783fce73dd9cfae27d9))
(br 86
(pk 9 39 0x2f8090a32c91f2d0adab042669c8b772facd30dda1596bb96d6fbe202256d5f8cd79d42d828b4f86ec92978c9663898a76a613bad36c371a80d4557cbc0a36f0ba63781e334355f258bcfea8ffed2addf68a547e02789adce092700216abf83e0b4617827771e2acffd43a6113a2bc7f0097f534e7387ec3090bdecee55c6a75da61aa35669fc631c2da85e4be8c372ac78309f3b89f09eaf779a7169867f611911a8bc8f35d997799b545786af6788c7532e9a737919a7f2898b4e826d43fd100d1b24551969d5364a16956d9fda2148f06648d217d43bf40227cbf1f84f52bd2b221eae3f45b4e1fdd38355dec113ad3260fabed427786439dd6b662917e07ab86f645f38bf3f8e8ecbe02c16486edb458c86f94c5e0ef5a30fc051627557296b94d7e64fe437056d04daed38bccd0357cb089fb35b54870ed57b50cdc25fd19464e8b30ad17d573f28ea4a3ea5ddde1fad5c3e739d6aaa8b749d5fee196874a44ca3c11567)
(pk 8 27 0x905f3202a66289c071335f68da13936d89ed7748e1e3b011ffd00bd9f786ce212d4744a03bfb1c0c7b091f2bdb25285a38cc50393ef1b867768bce81ebf2163d84a9895f654517d02bd8163f4ab1c4217e5419cfc374cfe5e13eabb0abce23b1f9adcbe1957f1a178e2bd61e665d04a4ce8b0393df21bef3af30fd500ea614d9eab643a3df8c4227030de6e052df670d65f088542582bf4718658a07b872a03f18bc4a9a70945fd24b7467fea14f9d46d778c0e09c5c78f613617d1fbc6ffacd8e7f10a550b0ead)))))
(br 206
(br 181
(pk 9 29 0x1fc5f2e26e529b04aad7be57209fa553217f8c70ce1f482557faeadaf0df190f86b5d2e1d67011c37a44a488c3cbcbaf36d333e3fb585e4e0709b05f4973fc9165b5e7f9365dd3359dd4a256d87d826bd8e67fa326bcb511f5c18b497b543b04e2f92987c7fd48bb2412972d6099c7efa216bcff0d05b6b0bd17f359af8717de935b043ef33e62e7f296a966be17f51b00b2f3b9d2c7fafd9f7044a10894a4ce077f1e394058d191af9706febc7173cd4c6497eb81bafea45d7c1b6d9340e1a55ca251d3f694faa664cb86fbab5b7595accb98f6a3f25f9f79a6e5e0792efbb2179dee58682f30c7e2574c6c2f673fc263597d0bc1b4711c0f0659e5d597cff1d84c2f8f12f51d37d096cbc7fb663a5cbfae74f6985efa7cbed58b9ae5ccba3d65bcdb4c4a08ec70d4fc3f130ef48e2d787023ba517fad67d3a8de084a8b8f9d32fbeb86ca6588b4ceb9388beaa361afe89728a6349a0db2b04ba2387e8703b916d989ec349a25e906c246b4dc187f9238ad4b7a993ae37)
(br 151
(pk 7 23 0x78caaa67740b3988edd20a537fce28b96f552a3e29b744d1b9f419e30fe39e35b81c796fb733fb1d0ea3039ed6a7d674794d694671478d81afe05d7cb83724554b92a2106c4627619d8fd756f93e81e53139fd771ec93ccc88f4bf7c0f139ec36023271298c6ed4aee4b92e0cce5319d783622152f)
(br 191
(pk 9 30 0x271e9bb08443a1ab2bacbcdaf2bc0e5a153580f0dd463be54384572651b1697877ead45be31ac285e1b1f82ad5efea045dc27e508caad4b7ea45c7e366f23e75178e9cbf44a2c3f3503ce96b1ffabbc6a30d9f9947418771926b9103c77aa252ffd17b389528c19ac7ef78c59edc0e77c6b638f2ef94b76568854f1088d81b3f11c1b16bdf6e075ac5dba07dd437cb5ef78c153745cce178db13790dc240a62322f4dc371a3be641f8b81efda3ccfb65b4c239347e2f851e45e0df6b536481b8f3de3e06b503553cab7050bd4bd41f6275c268ebc531b96853325a6211c22525cf3e3147c27f4d60bff4d6f9529486ed65cf91e26f331870e89a5f65fd8131b3ab15e63215daf253f675060a1bd4d6a2daa2f70c15c9411334531d2de3e54cbcb3de0f8d9f81386d2d8ecf687050bd4874b8c6f84c3e2f9868f79ba42f67cd6379c997)
(pk 9 25 0xfd89b8d9554d0e1d02d6a5abe4885f027f648fc4a322fdb86c26cec719c68351f2e00a9ca84cb9b96999f0df63a5c335225e33e23842d8bcc87fd72c15824dc691ff21d57332ebc4cb530df4bb27be2658c86f99f7ecd6582d7b96a54a8ae09f491ea479b2a8d88a569b04913596bde31672986a68abfd10847268a88e746ee5714e3d7df20fdaccdc5f1967c1375193da2de76ae377f647be6c33f63a4ddd75ea517e55820d99d2e1adb3e817505268755a64bb595f3d8bf17129225a83c3a76c9c4bc1be640dc7beba9865c65373f25c65f1f9016268df523587ff4644fef8087437c2f011b2e40425b128d1dc070561a579f14795377fd2bfb62abd50d9ecceb7c0b94bca94629e194aebd463345f54ea98365f4a8672a8c66f564a8e9fc55eaa3cfed11fad5731711f17639fdd65d9222f74eb50ae67cb5ab8bf6194c63af0cb4aaafd069efb0d4be63e06c298a6e8736f1cc76be2e7f22f2e5f648bfa6ecc91dfa405fb29a549eb357374c641ff335e2a5c80b081ba61969afa358dc5e70f))))
(br 164
(pk 8 29 0x1505291dd74ae96ebe1916ccfbccb557e8328baf8d2cff7b46d5d0989cece202ae8851ebf1b6c3161dbdda3c0edb777e869f85dda79176d7dd81e3b73b6d55d57f69c4530e271769426e7cfb1e377f62506f2cee99174f353a2e978532e5f03accc7322517c68797b19c4cce997ba6bd2e0c67035b849b43bf325fa7e9dd3f4b07d3c3b07634657f947eb0d7182818dc053ba3cae84db794da0b551f987e9c49eeac3fbf3ba370fe092e1a29191286b3954ce70f295af06aaaf81d4e8a4971a3a6dea4b896f31a5ebf27bf8fe3c86f89c2f03a53a59de6179d9b24a1b97d47057d60bbe1fd717c3e3b60b681)
(br 192
(br 151
(pk 8 33 0x17d9aba42a9b969f6d52edcc0fda014d17ceccfbf6253ed572d8e3cbab310d7e4e5df422152f1b3af2fa5bccf31efdbd20fa68f267c0f128bdfb1fd2cc69433dd392c765d0eb86b93bb5ec71c3cbeda636cbc77df7d298b8d74ff1d8f263b4dbf7b7403ce018f36df46e7d0f97ce9c7774794792c35ceeacc4da37c106e5d3fdef3eb3b9cdb6d4899f1e5821d0a555ab29566e29d2bab03c03dd14c6e6d15258f2529798829925c77ea97b69b0465b2b973bde020995)
(br 181
(pk 8 21 0x5f3b7757ff45f29ca84707ff77eed09b7fd4cfb1c47cb89bfd277434ff6baa6e6b55638be7ea538948e1ed90eb9eec793e9d3b58efe19fa5af3b99f3a574796d94c76bf2f2fcee5f17ec3358943ac14ab6dc30dc35d24deac4dcba7977513b9cf68f4a92e25067cb397b861d6d335b0437622e7e86875cec729babab1f14c371df282b6a7d1128fce02d8abf3eb58ce7e213a833aca8f24ab101cdc3f1f39e3cbb1d98a551e3cafea99)
(br 191
(pk 8 24 0x7bc2fb12f0a47ceb665b8dccf8940e2f2ddb47e0474ed2d7bccf8951e07c9fd03e2f81ee98804edb47e641f0dcbec775316db9c95338233b69ec797bda2e5b04c58edb03a3dce3a3e6b9855d59f7a4dd0dc9e5f098ec79bf0eaceff08bfe9b81dcec11a3f604f3952fd9f72cfdb1129d469f76cea64373ed52ff350686e627ddbd27d73e5e015f8c8576112aabe4791d957f7b353ef486a6eea2f0998b3e533574b6b28509d1979fddae71f8741fb51ddac9aff4e13bd51e1a0caf8d799b0c5fea5b29022f31efdd58bf2a4a805acb1455dbfb11fd42a3f5f98a6b26b1b88f026e93dcb6d9208471f9223c9ad8efa2fdf89a981ffa5261fdab327bab2aafacb314ab97c68272a67c5f0a622f97)
(pk 8 26 0x35e00afb0588b412062f33a5d7267d4ac7fa520532b96044c2a7d178558e53fd827d2268954ae917fabccd7a44c53d8ca82fda97e874a4522abfda7df917cbc196b1f84c2a19667c9a3ca95b2d645c97de67983a3c4aabf4f34f36d4e8be7d077fca44ab4cfb823e0deb50ca3d4d7c3ef9586a31accdc9e0a774ebe9bb5eb0ccd3cc758226d2810bf5f5a654e8fbe54af39517c5a65fd58db2e1dd69ca8be14c132011a74c058e8f1d389a5e4afed8dd8b70226cb9aca64217895e9bf7560afa70f00b694854c4329a37))))
(br 151
(pk 8 27 0x36c94c904ce273bb912f21a05a580cda9622b9168f94bf5e6e73a4b5ceca1a25d784fb894c2ae717d9c28e92eed017f42389ddf3bb4415e333bcd95ba1bb041b8bcc4c8977d271968ed89f3b9829dc5d2fed1ac8f8b4943b4799368dd83543fbe8ef68cb913a71cfb5cc7977d82f375662710df699f464967d970563855af12f6497711346ec117c7cb913ff44b770de96545a9b83b4cb0ff99486e4d7ec5f2f6081)
(br 191
(pk 8 24 0x1b7a4fabee7cd62af4948fbab1f7a5c4bf479f8bffb27949f509d2f3e9dd2c4a7d4d3a589cb749d236ea2f1a35ba435b46e75664fa02cbcd15f3887c6426f7ae71c8be08772752eda66b0566a32526349c6d79e1e51e3c1bd5b9c7ea60eee3949b87e3e15478dbac815691e1bd560f8c322bd88221963d51e128dc788aa5cfa3e01e0b18b8af82fb5960d15935844344a387bcc9e33df0bcbe31fa02d342231ef9f4540f7ec1532358dc4a6680d8e1503dc35c8ca5df4370a311d95)
(pk 9 23 0x2f99c53f1aaa3d2e2fd3fe9fb00fd1554dfb6e866df9c557274f3c74abab01c7cf37ed2b4a5fe09b4a3a5608694f48c13fccd7081ebe1e52aef9223e524ab051ea34b8df304ed882faa8f3fb2beebceac021abe7f0517bcc1f55cd7f47d09baaf9f47c64277f6551bef1b11f2051e157d4b84704bfc76b2cac54a3fb2df8fde6da619da1f8dcff6bc3f2d5306d562e310197cb831ca972fe9609b5725bf7189a5e03dd27e2f8a87f37fa3646c94b945c12e7d47165c8bc6150894d946476dac1756b25c5e51c6c59650ffc6ea45d4c682faa712f8166b03f1c2731638bc3bfa47bb8a7ba195317cc46e555a777aa5c62b355c2b97d549a339972a967d259fd82536bd2e5ac74aafdb5d23173b29fdd4e2d796b1c8f9536812ec9312ad3573305fbeac371d)))))))
(br 114
(br 125
(br 126
(pk 8 28 0x7cdbda25a776101d7cfcbaa4d667b6b9fe3b1c35119a1bef716edb11de2e0887429b794d7fa73e08be43f99ea2e67cc4b47d067e26e1387d5df17c067f6f17b2ed02816de3cbbe5f45cc5ae3e326bb4dbddd60e1122d3e4b21cbc87ef85fa227ad2ef2df87e21edd6f51b45ce07e2c7808e96110e9ddd5dbcba1ffd5980b7f8ec5d2f77c77d710e7e7fb5e11bf0fd3c3f8bbf8b5ae52d7a6c9f920fdf43f0acad747c3966d7e78c377c7f4f02c5ca21fe4b587d0584aef7384592ab2c1387a23f0ff077f13e2e770bf28d)
(br 146
(pk 8 25 0x1777c4357c8f4d0535bdc2a3b8e9952c03ae0afed368f020a47973288ed6591f572bc2f154d84437c96f72160e6451a3d931d8ad472413b810df7b96b9e3e17c5404d63723c0a67044f471944ee3cb866284536f70e9ac2f8f03ab987caba1cd6a303bac9b99a1bee18751e04e79456ae752614fc0a15cdc32a2b7d36c12587c376e7d45f18a7e05cea2946f1e047e03ddf0e1f809783e02129b0b307871cb76fc577c32a2d1a301602ee45d9a112dc6bfdda8d60a9e0aad7283b8bdb4a2960b31f709d2bfa7593e4b28a6c4ffecc8ad4b4347e2f7a256537b73d7390b19ac9d196e3362cba7ca27848e1b1527ec6f8be3b8517)
(br 151
(pk 7 22 0x69cff3a33270ddc0a9aab81a655eeb4dc11f0433fb01de8666c32279228b0485b03a8dac6e05624b1fc14672405703b60792cc4120ab432fa195f0fba44d1b96e43d22625accb2925a6d931e244021bfee2e479884727182ee91d774fe6e189f3612eafd58b46f818649102057ced461b77a5e1792cbf6f)
(br 81
(pk 8 23 0x70c2ef51f949ac93e6497de6f76d4b17c74370165b93aca64da269f8cb4eab9df8ead44bae7db5dddf0471905cd7ed02529ecb78742c7b113d77d7e2bf408e023fd34eff588967d6201958c98a8b5f6d3ebdf5e1f85de30751ee93d81a8df20bbccc595ef6e3e4fcbed7bf6da0b8cb24343a9b99a0a7525addcea319a9bb6daf3c0aade3cfc071fbd049ed94a407ebc69bba86f837dc3a0380b5969d3b4eaa776d36b78020a9f82e1d36b11346e3d888a256c9195fbbecbf56f78c78c1cda6edb0dc1)
(pk 9 32 0x36cfe75c9137b56e145aee05ad40403ef1357e4b3f45c3316b30c58f0a514b76164781f058d42ad126fc9b45f02e9798ae7142a6edc00f5054ddb83871fcac02c050b050d870e93fb64d5fe7bcc170dc3223bbe2ed5903d376e624b74805ac567f66aa21f346873baef21c75b67166cba78b92c87076e7a7e032af160e007bfccd1fb35752bd6f82aa52bd2b28b559a35de8b9a474c38d00bb8fe9fb703dd87e223d05126bb799ec4da0be2061d4f14487f959829eda805a7425bccafda8b4d9ad0b050ddb9a8c1f030e4ded90f7e55d442207278493605a950b0171edcc3f35a6c04f4c461a888f7515fcd18a36a3bc9b7b27c021a52628b9ef6c22010a4f03f0c8b27b861ab0a9407b51bc89ec8add0b150112e8f281ada0ba6dcf13eff6e4d9583fb704a890f4a73fe40911599160e627bee13c7f36153d0ae0ab502d4ab3c9fa45811d4574e26ed9cf835d2bf26a5ae9e1cb7ef9169eb536f6b2fd07c9fdba886b9ee2825374593cb50edaf7622e93c9154e86b26776d6bcc561b86f305cf5b609021bec9052f0eedb836f)))))
(br 127
(br 146
(pk 8 23 0x1cf3b8dcc9ea8e6b19f5d38d6132afef5c63b7751dc31dcc3dc882aa579976b9837504be35b749e09754da6bbff40261c9ea5fa3deac23b6bceaab8dc0aab06e79da21ee9c0a7fb9d46caefaa74b7ab117c15324b3b9acf5df6b8d1e7cf0a9ce960a8d5c32f0fd4a4da370d162f1e99a151ee8fd190485e0ef19c551bccc412ba75a178d168506f362d0fc2f5510bc5f3237c3fc3f623d5bedfa558692c740a8773c342885387874a4dcc1dd47d17)
(br 151
(pk 8 25 0x1f43353de813840599739f6ecabfbc6d1517bfc0af3db65b72187f0c793cde30a6d4b1b65efe1cf77fa3dab828f24b6cb68eeeb3d70c53a3c92c15b22a370df166a55cb70f51c350b64f0de7b6dd5bccba3a0e98424febd622db72fbbe5d74b2868c87572dbf453a08c2cc4790ae7f78c96d636857e82bd26d73d741bb5935d58f235b178c96db0dc105456c25aad1e5470e82a1cd6fa1b8444b32c1c9369e6ee2f77cc582090ead62e2f81)
(pk 9 26 0x1a44bca0f5976b9f28c544ab0c961fc1c97bcee627f1d3152f36c0804747e8b84debdea542dc56c94af78ad77466447a0b2bcd234c58f4549f0d42513aef94426c3d650b7a28a8c54b57b1e80e73a0dd4613870de34e25a33fcee0275bd8d41fae9f9e68c3f5146c47625ddb865aa88d603b6127ef6440aad46a7745cf577a8d160b00b4db8d2b70abdbf51a830fc0d16522f357258ff1545c2261b56e67b0935e1b9b6f54abb51b8b549e095aca2ea7f1d8c9cf62025d85ca355313f81a5e50a515e37553bca1c28d4638f866e81779ba4be2b9890e7f0ac2cada0a97db8178b3d3a44568fe4583f24c1702c276f74e1d29051779e17495ba4b551f0f40b3d81aa824b52ddf244d62f8a224c6e076eead787c5d6bf69663a4fc90f6aaaebbc1245b5e267b22d3d9469061d75cdfd)))
(br 98
(pk 8 31 0x4881673a9bb163cd21a3dea6c8843d6f57274f96dade9f1790700ade87c12ef0e36e65286beb2535bdcfab81f96cb0d4af0f17784cccc8a2db9f8cabd53acb697c663744a04b0f55b7df26e9dc3727cc4afab917b7d464bd2863d6516b7c9c567daac101e1674a5c181a7ea6368974445e334fb80e8b0dd564a6f1aa82cf88276eeb78cd3661d6a527033f14fc6058092627ca62f78d1e29d7bd0ee77592f5c3f27d828734aadd9466893b6a34e109b8949c5e24c53a1526b5edc255de0258792c2a4d6bb4df3749d55616c8ad6adcd6facd163bc0eb49e9b)
(br 109
(br 91
(pk 6 23 0x1820984f9164c373bb5cc8832bcf6efb281c7c836569c9f0af8a45b8ab44fddd5d0e75d604cff6e690dda25a1f79fb9df032687c96f312b8659264f)
(br 110
(pk 7 17 0x2dd956b97a8949636e502eaea081f095791664fe9f96e3ff3a5f9ecd2075bddcf3aca5e17bacddf425b5ae4b608cceebf3f85ef62b03cb89e3f7c9a72ae354ddae115ad99371f8112eab5703fb94121ed7eb)
(pk 9 27 0x3689afccc7e8bb6c5ef32ef0b957d78a9563c0d9f4de7eb543c8f020aad43e69fce89a15368d81bdab861a992d46fca79dbdc531c279929f5413c3c1c61132209656b93cdac993e690bc675ec133a0747a2db62b76309ec1c607fa0aca6d153253d1730811b6d406ecf8dbc19c3c78e80473317d5ddf26be5856686e61f32ef59a2a036e8b82e4f30be84ad2d55e6d93d545e178dcdcfa3feef5db09ed6f26f940b1f8447db7349f63c694b1de073d9bd6a1acdaacb3489576c1322bbc96d11bea03313ab9f9dddf42de67b02d94562dc20bb5e1586d3c0927c0e8fbb971ef1b02cb4122d1b83e6290ec21b16ad4ad0f7bedcc232498afaa59b1e7d47957136517dde12e1efc5a9dd9435b7bb5316a3fb709f2e3b85d6a0e0fe5df46602c0bedb78f25fbe4b9581fc78f7d6dc0fd22ef97459ecde4560c8f5abdb96fd203ac5b69bf5689a043f1a257d4d23617788e515ab101198a7df009586de24bcdc2def8574dd92b7bab2592e6678974049fae5db5cf12f2ef9ba5d258f66669c53b55bdf2af3ab68decc43d762b056d7ac3f83ff4371fdb4370cb75271bebbe0fbce1cb4cc15c4cbb7d1e45e3f15b71de2ae261207027a23669f7)))
(br 95
(pk 8 30 0xd582875bc268b2bcfeb7c7799d518fccc2a9e2661164de315b6b2bafbe3761d386f98be4112b94c2c3edd565ef33a1703fb727caff89d3ce3bcdd0ebaa66e743ade2b84ea9bc6076880f93a09dff93446445797177f102e2b82c373ac788166eade076e1178cfb54d2f9a51a2abf12ab487eab9961f99347a9f1ef8d87e16fbf86e3b4dc53ac9f5945a8de742b9984c331b59a85836b0f0ccfef78edcf7ca94b0f1def1b2635df005a8d162b55f89f185b257cf177c37bb2cd52b74787abcaad22f20c690d705a71df335de53375e744ead)
(br 103
(br 104
(pk 8 30 0x4ccd922f7c86a7fa2c4a02db3b96a3e8b8eae1d1e6e0ab225a9bc4b5a6deb96fa7b05561919b446f0f93e1a81d161d13f04227b2bc15d7011299568bc296ab7f0996ef06dafef02a643a9ba2e5a7997b0a987b4f8587eb7def258cd4abbcd396c7937066db0b24c2047599baef168a8a71f570cdbc32ab008cc4bb7c12c88abc5b24cb61baded393725650086f4feb80418a7efb7)
(br 110
(pk 5 19 0xfa4e9417d12dbb0bdec12acfc24f6e73ed50f93d6a3351f0266fae6b9eedf2dda40907)
(br 74
(pk 8 23 0x294c98d67e8f7b84c6c9f3d9956b735bec51d7d65170f836092d72dfbade05466875bc49b14d609ae90ec94b00a89ec330ab2d523d68333fe7ab80bd1be4b436c9bf95701effae7595bf84aaa321eb7cb7df6e0dc361f85c9bebd95f2d381243c6e155bd556fa8dee7d6b3f87de655c879a7a081b3f43aaa2faf05cab9a70155519990e4dc0eb83751be569ee09d5c94f755d6fadfef1f1ab2d7e1b7274a34f)
(br 86
(pk 9 27 0xab787810ccc4cf9f73ccf874030eead78c57c370a8a37521f857443dcb6b402155e470fac956074fceee78c345d92db0d753fe952c4fdbc5baff21fadf0df7947669a713e2e6ea011d00f9d45c871fb26ef0d199d4a36f8518f6b39f015de6b6092d6804a794b8cf68735824d38687577abceacbce314027eb7c172d5be6e36e6ef8eb82e9f84e84996b9e2a545cb4f62b57069ab8256be278b8a24d6680bcc6687d8455eefeae7004cedf6b85174fa3e7f0dc35d5921fa5ade1b17bbe2eaae04033704f5e43eb92896191f45e64af322c99dc323512a2e7e5a24eaef8a8c65bf7fb8b7c176df887c5cc6619fb977bf87795784d942af3a27deca50d5696faad85afaa39e334fb45d50ef89cb7465580be5af28c95cabc2c6bfeac35bc26f79561b657150e75463343a822577c4dd7ca16879936bcab42c3527c0694759a321e4984ffb9794ddd5f2c9a8c03a750e24d66dde3dc367e4ae7eb)
(pk 8 27 0x138404d1adf2fade7f28f4496d709b4df738d9a51e4f81235295ec0201673b6f9ec1c7b297454609758f7943527c6741c09b7da8c2d17bcf0f69be3606de1e127b69c69d3a3cbe7f69bf61947f2b47c4249d2df4f2aed5ecce9a75de533fc276fbddb995ed951835d44146c0e9bd2e894bc54793e6d655a35c6d6f09a3c9f6294a3501fac7dd76555ca65597db613097bc4eb2d88f7c56a2e64f79d7c9a751946aba53292b8a742dfa334ad4c527a174af88d9ec264f8364ed521c040943ad303c9e04eb812c27e2d5d328d46280f589d25)))))
(br 165
(pk 0 0 0x0)
(br 75
(pk 0 0 0x0)
(br 84
(pk 5 14 0x1f53e43cfe4b66990582674cdd45b99852c3c2a99db8951733a96f1be40e9b)
(br 102
(pk 7 35 0x27574ffb956bb0adfd0b7c42774e9cc8278b04ba8b8283f122e629f17342c34375f60fb9344f85c0b898db4fbffd09f13ada1a05a2c4bf4669793ebf86d82b78f8bf370cc3745cbeab27753307cebe47f9b1883b7038a64d83f1ad5b9a8cd219d117f5cf01c2e695bfafdd760a9bd6a29d23edde303a53db5d85c565)
(pk 9 30 0x313f8ac2f3163faef96d36191abf585e5cd6f288efef06ba36e6ea6d416bc170398a5eae53758c40d3302d6f0fdb9f99f06516e7d6f0fbaedca7619669da170e2dfc497f90244449adf12bc61a743dbeeb1282f058662894cc9f9a426a4c337f8264a6d67ce9871897cf96e170647933e7e11bfab8ae1f81b45f20901c6a2ae0fb178c19dc76bb29a59d6074b8242e34f0b19db786c1b2dccd7ee952605817621d3fc14111a5ba7c8f97033ac1dfc1b69a50534b6275fbc7645dda16759290b1b4d9a43e92a94fc0c1b0a02d8a1101cdaec1beb7f066095fdef5df593c3edc1225a99772e9b12c0fac176e7d59f13f88f7fb72f86844b7bb42c0d46f3f4380b970521fadef05fe90ea69b016d2c887fe3f301f7c4b2fb5c03a58c55299b5099acf91f02f8cc9056bb9fb4138b2afb9855edcef6bd32d79c06a5178cfdd58bd0e02e177607066289fa2e0a73c6f6e1b0387fb50b3b8454b5734fb94a3e835a533ef1e0ccd3571a74dbe51669bbbf5bc298f7f5cfaf19a6cd21989b3a43aed0b739dcce8ec0e114ba6df2f1dbe0bb17a3d6f9bca8cce99be54a7e8703ae4d2351d76e26791503e2b049ac5ed73217f3e1)))))))))))
(br 120
(br 109
(br 110
(pk 8 27 0x56b9350e1bafdcb64bad946f79d03c5e17a587f729517aad66e2aacbac12b79ddf29533a178d81214789f87e7bc9aa8abca3df4cbfb93881d6e1fb24ef97192563daade31f86a4bf58740e029bb5c147b09578f893af19577b714c23dace5cf15fbc6126157842bf1912f247e33559c8d590117b2ccacab5c8746f2619810baf10afc72a4a808ccab3bcc98abb37ac55e525ceeaac1caba5466674ab5982bac6bd41f309560719cba6e517bc9f209e2e995e559572ad66f6777ac7583c84eb3bc3df58d4970712b872bf50ff24072ad93947f5cdbfd)
(br 86
(pk 8 23 0x6bc261b8e7824a25e1799ba6c2d145d6f9704a130a8bafd0eb79fc7c3512e5e4b999456f45cd5b261b8cbcebdb2877b0b5eb425e3afc3725cbc55ccd94bad7759c437e7837e9875171fa993e2b6bc12d11edab5de04a9b8b2e5105b0a8d86a27c4d9443cbdcbc61bbc43f29cdcca586eb7f15e4966bbac2fd9fc65a2f88bc08fe10a9cf6ff84dd6bb15aef35ed58f1f3a69c35650164a6ef1d50a3ad19a99a747cf1526152882f28ae9dd6b4c35d2e1b69bca1d373f16810c3aa3de4fd)
(pk 8 33 0x2b130f8289d17a1dff4dd7204cb8f63bfe92ebbc25d8cc9bba8fd2e7894f8566986ae5d89be4779e2029525aedb4657e21ea2503d2b23bc2409bbc3bc561784ccfc631c2895175f8bd375defa97771f1c22b30dd885170170c2bf1afc4a2f6741b9b4963cbcccede3678d3e5d85357a5df24fc354e2bc659bdeb82697d10b31f9583d93abf04d9f55de2f1b551deff93ed12bdae05c55fc03eefac0abb8bc7b326152b78c1b1368e125b5caf4dd5415a7cb827d6ab013eae190f37955d5657beb5c96b9298ef7c52a214dc5e9704bff94f1825a2253fb29564b8af0ad015f53bb9ea7e33fb5c2abb7d0cd7e87e982b943e5a25688d40b806ede37c86e4f75a5597bad78bb2b38bf52ab344f6747b9b8543507)))
(br 100
(pk 5 27 0xe7bf88426ff81c170d49ec21b8aa8c56e759a2eaa7a62bf0143b256f7d1985e0bfb)
(br 103
(pk 8 31 0x19a7b2ac0546a6b7d77996c96ff8cbeb5d4a5de758675764bd8f7e37c8281ee2b5cd5ae47b4df9c2f27418d7aadc5189782e3310b5eae73c43d675d37d77957d917351e89e3f977d6f3797fc0d847fbe26178fa842044bd70ffebf25be540dc23e178cce843d67f330de6aebbf32c03f1b09913ae8db4216b3af65af3251b5f4a3fef8b65af1f5bd4661eaeb05c9e55e944c24c9855d6c77bcb45ff5c864a3863576bcff0dc1a58680b09fc5585d4ad1ea3e2fff545c9ed165b1ef3868ca678f5dec9b8120436fa5b960a0c17ea179fb452a048a8168daeebe71b1d67b04fc6bbc9e3c6abb7c1779d3e765ce217fc6d47947b072d2945599d1b06bd6cb547fdf2664b5bc1b887aceb1ff8c1b52eb8c41dce5a4faabd)
(pk 8 34 0x5cc5e3f4dceb970252a213ac6ab3eae592afd958d784b3a0b87beed864b90b6f756e3f7c92a122c9cfe58e37e674562559a5810ebd856e277ba674c3257ce96fb2084967d63a5566f7d4b76ac560f757fd89d7fee409c217b3ae5a88eefdc9064c5473b80a93fa75bbb7264cb82be4c24b947c8a2f7d7c628d2fcf129fd92675b5e75af0ef9beb831ac267b5b82433e3617cb737fdb5df1b12c1cd74aa6e9764a8db2611503f38bee982576bf1903accbada1bb09e3ca03cadbc0612fc6d72f7d4b86d6faa64a7cb415f75cea30db64b55584ebf1bd0be512f3c63eae630dce6b3c717654a84dd4375cbe80afd0ea633))))
(br 112
(br 125
(br 126
(pk 7 17 0x776d8b0edbd92d72df6cc91f3585f2a458398b047fbf3df0e2f96e05b15f916c8bde4a85c9510cd87e0feaf6ebbc77bfee77154657f5922f254a0c4b1496f1592538b90b7105e45c3ca93ed16d1faed46bbd92db38fd)
(pk 9 32 0x34bedbc2c641ddbf5216b7b9eba06f0bf306e66acd0849c0de2f5cce961bac2e0369e54959b034f5831782e01c5cdadf2a458875c3fe1ba64ad9a5f0849d667fe73a9745e8bbe82ed775a91d669016d2ff53796b84e5eb34fec94f873cabefc5aedcdf3c5326b7dc527db9f8d4a53869f8b5db9b8ab378ce2a50700e55cf461a85e09d22c6a7a711733ba2f6e21fa334d2e2b9c7781cc1715cf36a36be89c5f79f49b0fd7c795bd2a4ded26c7d77833ee386dfa7fef00f7cfbae1ff39f5c43fbf22e2e3fd2a7105d66afdb4d2f187e73e4aa5b5f9e7f80973abe4a85d4a4a897f59117d4a224db8afdb41ade5e22ca09094fcf73e1539e9a644377c82ef78a3e33eafdb45973bde4abb8bdae646dce201a6cd9376f7a17e4958d1ea7f02c8b7517a6cad92db7fce79551dd807b06ddb496c9518fc5eb44aa8e7c80aed53ae2b1d2b0e0d7ace730cfb660ff7c95db6b89f26cdd52be4fd467131c23ad1869559885ce0b9794db8b7de8b945ff53))
(br 105
(br 95
(pk 7 21 0x6ce7bb22d775413971a46e45d2a8c1722c330bbe4dd64955a59d06eafceced57fdf5565417582e1d3749f7f2ec270e45a988be779d1e42b95eab9baa352aa8313e352908b5e55705ea8556f86ea513fa245cb9d5baa35d9a2a45f87b71479305c1c95f18fe02feba86ee7ade69fde0ef1aad)
(br 104
(pk 5 12 0xea8599d4d85195ab8ed765a0f24fcaba6858ed765ed10e94def)
(br 71
(pk 6 19 0x2cd8b19a4fa7d413c5ef04f0463570ccef79d1798b18c5edc4ffc86e09cd99d026fb5465164b282668ba6d7c2f7d27cce8d4aaf7d18675e757bdff69)
(pk 9 27 0x1fd57bc5524c66f3aeaf8adf322f793a25c36698bd155912eeb8b4ae4cc9939f5554c97ff91746539e75160e03b748b1a9d69f2d0151f53ee975d5d790df50561ade37054857797bc4ad5c2e05c4c7c4e74fd5c5cde7442976889351b74132aff548510db75ce24d462b0d4eba0874e28b7f396cebd627ea854e266254772546d89172b347de7fc5866170ca2d3e65b026c65c1d62687c5acd79d0fa820bbde2724cdd00bf884c77d5a50421b69c951993a8cee318ba959305c1bf7dbf6e04cfa35aad14a86dce53757be6cff916b74bbbe717c588b7b7ea9568c7f6e949160e0ad2e872dea9bae7389a52d9207ab866350ad2a56953fcd25221f8add0e8581dceaa24c953bc1b3c95e73b74632e1796266a37cf5d573d4984d72c975348cb96caa3717fcebbe0b9c4efa94aade1f19afde6219b06e97f78fff5add46348d5411905def039bb4a0c1b04c8b1b22fac66b86e9ae4bf2e692989d564dd738373652b4e4bc2c3f7395e87389feaa526ea6d825303a82217ca2fff3fe07379519a4e285a2ef7b04a6ab6f93e4be88a63529cb59d))))
(br 126
(pk 6 22 0x22d54d1bb108ac9f38968937157f576887d768b97e26b7b246d9b7f017e6030994e667c826c56f64a1f6e714c90bbe2b7d9a32687199dc76f7c5aecb7e8c982f66f5a913f4ab7cbea3)
(br 71
(pk 5 20 0x42d4de35269d728b5bc2fea6d9fcd23f7d59adfef3dfa21d2cccd5bedcdff52a8c367ae7)
(br 95
(pk 4 11 0x1d45ef8fc8a6356882b16ccb3b99d7fdef)
(br 106
(pk 7 26 0x157759ff07575be7cf7d173e4cd6f157d178d44b79dc594c35ca9eb6b47e96fe39ab5de6f210b95b7e8cd17118f39fdef0e7ca9f36faefd110b9ceb6e92ad24592651d9a75f99d617199fdefb7179aa00a2ef88cade3351917f4ff6be89fc1734babde06bbe949ca52b)
(pk 9 27 0x39db22ae8b03d46fb2ad77a031a92aa505c37199fedac734e1a80f508babbd536bdb993e7594a88547a3d675fbc01cac2fc6555a68fca2ef32faaa166e8854cf964a1cd121cd13fd2d0f45d4c17ab818ae9bcff4deafd40153e283f53b0cabae3e8119a8710996daeaaf44aa2e33455f9eefa9a56577942f4449acd439fe7734eb7f58cc57b245945d618cb26275ae7af93b90f7f3e26ac4ac5d5198313e14caf3d55902e5eb7a2f2a5875432d3b6b5eae55c933f8cf9c45ada31f76dcf7543adeeb196bfbedc9d361dc4592bd6ae025510f3f4ab6ceea380b861d79aefd05cea43e6edc624d96e5eda55955bc1ff564c77b6f044d8d5ba557f3aa6d0edbe280b38c2eae07060bcd515b46dc9b2fd733a26eafef117541703bab2643fac55fad7b2621179cf0efe94442f7d5d4c7f29c8b51ff8cd482f28b52a59166602eac9955e8714dd2c0453b0d46773ff443327d6189334e6905f9c4b29c5caba978a095cc8a69f3d45f5defb703b5eff968aedf)))))))
(br 110
(br 127
(pk 9 28 0x15734e328aeae7f5d33ee979b1d84962b8a78e331b703e05920792cc4ff9fb1cc20b3d8485eee7a0845e693df535e219ba8de625e398f581ff5ab9ecf5b6b7c12a580b32ef979ff36295df10d5c4c8b0ef7fc12566ad940592385ed3b6cff1865cf7c116926ce1e258072c390f92669369ff4eb651b62e63bd97ea96aec70faccfac4e2e122cc5ec790bd46777af7d5053947ff4f474aa142f8587e36a6ea8ef1f9e8741277fadbc132f393663beb350be6ea8c4293cab944beac111b9b7044b5bb2e48f409b737d7197a8cafa2b2dc0f55d5863285d4b467522c839d610887c4fd5e75475d586e7091d5b20593c22baf32d32f2943cb15782b55ddf586f343875897fac35999b0ca6c3ce3eb8d632a6c79775ad0ba30cfbdce370ab9e4fbdddb178743e9603f573c87ec412d715b0808595)
(br 125
(br 126
(pk 8 24 0x7b8e3f51c70918c3844387df97c14ffed9e85d629e5b9f97b04bfc91f24b27b96c97d610897965f497ccfa8fae31dcf951f07c96fe179933f6492bae0a4ad1c4f5f08a1ede73ca2c93fb580b8497cc5366da682ed1ecd67f5f8961f7b9ee91058fdb5dc57842a3613d2afac94a04fcbe22b5182e0b5383bc5a54c61c15b60b92bdf15fc5758e1c3fbdae510fc518b2eb5ede0e3119307bf5bb2415c410b8e5)
(pk 9 28 0x125e07f2817bba85f921b822ca67d4a7f7bba87cd662321ba586bff9f8167d01627ff414d3a8cadeeae630ddf64b6c64121ba6d97acf722c5e28812b57377cfac4f63c8e2646182b6c3ecac70dedc2f64df9f4beef89c9adb01da7d12c77e51d324fb8ebf6d8c80e087a5fce3d4db68fede389a75bd8e4d8329671ff89af5eeb7989785cc75cec132a787d29ffcd9fc38eec7056d43994bdeeea7a0593c7f0b012197b065f38094ae3f1770b5c96d3b931c3ebf2016125dc9cf6188b3ae16a3322269c11ca3cf9ef72e92cd2eadd21fdb3d174e27718e587ee12e289bd6c4b7a30ccdb5c4d6bae46f33e0e31089d05de8cfb1c44627e73c08138594bc19656b32d963f3c4d27fcd23f51ba809e25e070bdefd3dc6e0170ce238795e2bccd0e9af3fca7dcf6fc3ab2f29e78a2c72e7dcf43ac4e798ec477bb9ae2db9c5167cd60a73c7d821b80afc0e565f97e3f60838c3e7fcd9efa56d37b94984c89a9f6f95))
(br 99
(pk 6 23 0x6222e822f8b13ac14387d933fb258e78b8b577c82456a409bf5294a2b0a55f78c6df6165)
(br 96
(pk 4 8 0x135f85e9e330510825d6b7)
(br 78
(pk 8 29 0x9519bdc34e5e7704549ff2a773352b052d6e4a8f92b84c755bde290a28bde67d7c371c5fc529b12df92abf17bdf6f1372a9e3ddf5df050aec173e1326adf2af781e7b2acffd60be2c7fecd49ee423d848a5fc2202d5638a9cf7f781384b373d3e5c976127935efb464330212e12c125bc61aa2cab55d4badc534e9b5281e6b756b738e482ffa9517303c0e6e8ef7fdc55b9eea836eb5199f5538bd05f2bce3f)
(pk 9 27 0x17939c40b75ac32586e6b2bffef70fb24220a1d43b04eb6dfbf3813933b95785b8a7b1a775a93fe3655f047b99dbc08f55bd563ac9c25b5862758e7b26b05e8ffb67a9ad8e05b260be118fee14c7b7028f8a4086e291565f7f2a5bd50b7db5495c99fc3cf384a37096fcf66cbf55f79d61a81201085eec49baeb8a25cd9ef7e5ec76d14bf8778d4276dc9babff3ac443bf426c5c3e2dc57cb683612aa0482c8b05b72cfe201e2cf6f886d44ab05c3f08ab3f8bd7e1d279176f3bf3629fe5dc7b0389b16d72ffcca0abd379964593cabe4dc404cbf57334d87cc496773d504e2f359a016ff1671550df5bac3332887d4142de66efc477c51f8b9d54cc499c5e74dd0b96609f9f716612f714aaec89dc618b0dbe2b72fb04a32aaa04be409f881ffe713e2aa7153b9de67a55a6cef201e6d6e6eb9d93b7c2e9fbbee73db5d2a77174ef7fef14f5966b7e8cf8849c59ff0925429f209eb38d2855ccd66f597b9567fc63574dafc1655fbe7a6b12aa5e2f8a8c9e715be42d997))))))
(br 104
(pk 6 23 0xc7328badedacbef799c5ee02011b25afc9b3306c55921de559436d15994fb6097548780b49783737195dd34e3bd84f76e2f5de539a237d47e5a53)
(br 127
(pk 5 13 0x264d202ab9469555a092dd4e3f0515acdae07)
(br 68
(pk 4 11 0x652d279fdd4d2d15de073462d667b)
(br 93
(pk 5 14 0xd1ca7b4d887977ffd49baa3b013fbde7b691a6cd05dee69c37)
(br 125
(pk 7 20 0x1f1cbd64f8c5bdd76eb3c45fc382c53b32ccdb6fef2cfe85b957ea08bc3a659b8116f95a725cfc7b4f09f2e02fe7fcb7a93659cb839d603a25bb8a6acaf04aed7ec708bbe33592b79ed2e5bad2b10f69)
(pk 9 30 0xceffcff979ec09538674669e17caa8ec1096a7bf648130f6603d85ffda613f308fd7e8b9cf65b058b07e676f1dca7559b4f6b7a8ee2be4ab279e355d635ef6056160b8ccf12ae427cfc4c39243cd3bd54e75091ee54576e55d99655b96b91593d92eb21eea0927460d5d82ccb26e2c35c51ee82f8b27feeb3c45f54ce9ffd78c7dcd7dc90f27825f4569f14761aa9b13ac98ac0f438fc87ba9d3d7bf82a6472ecb7ea6472f5bceb0b950e866228bbcc3e61773ffee9b807265bd53e8dc6cb7f58effd5dcd93e64d542b4829f6d7ee7ba9b6dec73f80bfa1b0fecd169b9721e2b0a797555da7993950134fef0a3ddd57d5c94cc1f8b5e43d934ddd45e5da2c69559a70dd3775c2eb2de54ea047fe2d5e0d84977bd9d649e4b9455d411b08eda45cfdaf21e55adc5993c6cab1f9ecd5a1c65e27569dd617812bf4434df1730484edcfe2765cf8ffc4214dd6dcaf04e56889775b721f164f157eb666ac552ac9f85f16888412956bb5e29d660971442f89a7b714ece80b8b14d17413227796eaa2127dde6baa959662b02d476bcfe952ad16aaf634cd80bdd68f0f5865a2b07))))))))))))
(br 73
(br 157
(br 117
(pk 9 28 0x7399d6ae58ec0e6475863326c5132e1110faef774eef3bac29563d3763e09b27791626b3d590e3361995e2727b0a161f0d56fb399f295aaed8f9300c1e6974ca4ff2f3baf619dd782f4193faec4ec99c4a4b4f67a66b53ccfc254acacec2cdf5be6922bdd76094781ec773b69e89ca56a67cff1d0be7f7214a17285ecaaa520c7e0ce6d9cf6eea933d26ed84d97bd049adb45951c3522b44db02d9c450a2798fd69b0603052efbb956a2ecbea8662c99c7a670fb266d0ef3048b53687552fc3ae03652aecbce4514aeb42d66adf26d6ac31393c12bf293326b39ce521dbb14e076a4d979ecf7a806617a52f745918a76d72d7117289a19a3cb516771fb9ee2a6d4af7aa52199931f5cf7065c6c659aabecb29784ef7091939b7b97c66037f8649d84a7aca8aa7bbd1572831394ca84d55190894ca92a3af3872799424c3b22b33b686fef)
(br 125
(pk 9 30 0xf95f16dc525cb81c9e4cb3fd36b31482f58cbbebf19f59832c3f5b16f7d4a296cff2965265a8e338218227cb9dd69be54a2ff5679eda8eeff58cfa658cad595345dafeb85153e61f4581c70f2bc4ef925e6c5f0ab33df044da595932c5a7b4cfc65921d656bf3c0bece4df3def2e7ecaa5191dd2ddf0fb5e1c735aef7977a75bb350e82436bb73eb0c9a3acfc365f3fd36961f82c3eefb2affa40fd7c16a574b5d8c60a6ae8f411eb82d6a15bae5c5d78b29dc996272685f479ffb6e6937be17f9abb3f35cc9d6963b9d3cf7564d25cfc1b630a89c934a2919f709b2e269ae0f0293c1ed88cef9931cd9783f5ca9610f9df77229a44643c4203f3652bd76b33ae951e7492e9ef3655a7cbaf6989ca574fb91e10839b00fa442c2caf3b5950fc05e7651b6b9756a37)
(br 109
(pk 9 29 0x59ab7d94b4dd65b431c970fdb5d3252cbc3e2ebbac307ea75d318576a9d6c3c761de975bdcbced1245ddb5cfe44f1d66b6da63efb9ebc820585b2683ebcbadee5a64b6e9b4c92e321ff301bad5cd2af33f177049527af20aecb4c92f70f92de677bf3ac5d27bdea09fcf6eb976096992de6b7d76af0369f66759080cbdabaad85fcf756715be8775a5c0b3bacf5dd45e1b1d3db2e2322dd875b76b6d2063dc2ce9c085e63f0dfbbad97761e083cb643ab6c7031fafc6f748a5be68c3b7e4bb633ccaabce5716aeb79f7cc6f10bcb2bbf82c3dbb711e657d6d6a973b81925f34117ff21bed77597465863e53dba65a7ad7daa0816eb2412e9c53cda3fdc52c5d865b0f4816da4f2e92d32c78b1cbb710fa3c5d4f10bcc964a33d99d379865fb999d475b57bbac767ab91bf696a7edb3ba3c1bb37bdae37)
(pk 9 30 0x44377ace2ef979b735b65b43375b6fc82477e5418469e19c5ef7b6761e6e824c7ae0bf5dd588585e6d91eb76d4a526f8b5ae3745cf68b7594b1ece6975621598191412c2e70cc0d7c33b54a867ff0ff26d90fc6cd1da8dcb55517c3ecff2759b863675a8bcd99fc8a9e617a0ddc46c1d0e2871f836899f1089faaff94a8b2e6db30d4a7065667e2138864cc6c8b09178aab309d2867c1fc86caf6c9c4b442f4aa67dd29b5267617d4a0c42b34b4129b3de67cfc3733a1a8ef045f1d9187bd9d66367a5e40c9c2f2ab3b48669755194dbdf760bc36e72d12c9c0c8c5af407ef4db9e3207950db337f22eec6f638fe4beac9874a567c1b674ff074184e465db24bcaa5510bf99d33b64cf9bb2e348dc1f8d86e1d190ff040e7ffbc9b1d89d93958ff70b7d9c9cb445a31dee73893cf62b0299fde33b486476def3dd529c4f118dba5cd1c46e0dc58d37606214d80e5d6a1561ca4d))))
(br 164
(br 126
(br 125
(pk 6 24 0xce060b7597b2815c4076ae714a9c4f23617d60a8e3f32fb8966bb3bf8a6fce97bf7c4ba12fdad1e19c69fdcb77ca718d4afdb6c147a9408040233d2bf932d8e2cba41536f71f)
(br 113
(pk 7 22 0xc21995be925bfbdb2aa94a04af611ae06cdc507d3c421fe94ba2143c27acded77be47609675ce8fd11d2ff470cfa984fe0c0a6102da615b884ff6605aae8f5f18c7f1fd7aec0f837bebf5c64b529740db755b20f8100d18059c332fd996fafcba3b4f06602d7ab9ab6be5d2885028ab58be119998ea25d328d5298e3e1982c9e67c511879f8092d7e8fc1)
(pk 9 30 0xa02e0df29b1983efe539f53e3fdd85646d7828159c7f1a35e460b8ef2fbb8a037b6b9693d6a0219bdb8b66150b64fa2c7b4947aa9687a9fe624e5033525fdba24ce6d9a3de91e9fc2dacd65f91bb570ad834f6d559f2748937ae227f58b550595ed82652133ed72e87c2d8da2b010f8840b7bf359aeb38dd806153899cdd5d8eccc02dfde225b591ff4463aff2e08b529ccd5629cf67881b6f9996cd32f14f6dc5b8692df7e49275bd798f7667fb92cca477a2f1e8347ba6171ec24ed47f4cb53f8845e3d83019de8f339ab1ee2dc521eaa05aad6f8b4ec7e4f759c75ea42ad9fbb449f29d669c434ca2b7391adcab47955fdc53db5cb49e02b55f09f089ec0261eed79598ad6a4f36ed8173f3a484dadb2f174662f79b5c9ef13698c08ba6df927bfa91b6046615ed3d8841b65ce6b2fe1)))
(br 151
(pk 9 26 0xa139c8e1df4a22881da9fc3188ddf56d0ca56e7d77e8476b35a9fea84a2d2ec7c5fa1fa0fa1b862fe08ca6ee730cd85496ce77c4e5a89d6ed62afde1884a7030ab9de96a521394a84878f42a56156dcf25ae44ed104add94ceaaee79b84ea10481fba09ed7260ceacd854c700583a2e49fad12589c21b55bd504bd05f1ba86aed942fe18f9e33656097c7a867ee6c2a3226c650e6661e7eed432275cb6c227aa219ee9b65a99bf8be2b3d4b671a0476c67218356cba2b5a8cd0e01ed993199f2d3f8108db4c5f1574a844b5a1d6276d4462b552d4b6db9ae9676c82a67ef9d336430e7bb0d442863ac8c9d942fada173cc9da84e3d52e1b38ce0cf363d194a925098a2a3d9b331ebbaf30441bf652a121ae8663df3021ce6748bd186524b65015ceae3036bd6aa1632f)
(br 166
(br 174
(pk 8 26 0x45a1e1389249615095f5e45fb82e213fe9f2ad261a8871e2191886a71a286671592dcd10a3c46a329c2affbd0cf74b4b523df21bd481c352ef34629b567035672323dc44db3ad284467781db9848bb726c1d6a5bb26bc86bbca44e34e0d375194eeea84ab1e5bb638b45ff3d5aa84b4215253e4ca14dbf64352655845376bc9e5a33a929cb7067142dff091b49c9f29d42072915a16ffaeddd5a85427f704d9946b527968ac0e097fd76d950bf6d79280f13e07d5295c46b52d55c6b3b655976a467f45cf344ec67ee453dd2dd546812b52aa1acc468f032d10c1ddd10d4bd1e917547aa4baa3ae45f51c10bc8cf77d519edc34d78aa934dc67525d918ce9e11ffc43ee91e2fb3d98ce47d50383b2c6719f9f39beeda118d774c8bebf25eb)
(br 171
(pk 8 27 0xc234b406c5926a918540ea151a3cb7b514629bec23b37dbb239420e5bdabfe508a9546f43279ff75ad672cc43672b19cf7a55c6b50a9a5d32add585422b11020b0865fd9cab7a759658667111de059c49eea03c2986d418876729c0b278ace255aec865aaaf60d9b0987db22761435bea35a884e2b3087dc9f64c07b70463ca7032d0abd2ef71456c8e43388194e117fcaaeb10daa84b5664f5215948280edcb4242945addd5a6d9d46b2d9bec74dcab29c29cbf37c38c3d9aba6b2c23d456712ed423b1390f8e43b513dfc3208899d77903b08ecabaa50ba9494eaab2cef368edb2eb21a6cd26b1fecb088de70fa6eac2355dd637adc9ce9cdceae23423f72d4ce1df4215f220f286e8d794ced086b08ad37249e8d6b4f147a6dd67125)
(pk 9 32 0x5f07faaca97ee3b73c2ac263f74e95274d08bfb66c92bf6ef90cc7284948625b3e3b73e8773c1713686e9bbaa143f4b198e67d0e1bba6ef9fcce43afae84667c1777dd32e990234af71186e5f4d876a1257ecba4f73c86d675821b3bf7619d3d60bb5edbaa4d9929008d5437bcdad43505daf2929c68a66ea12494655672189baa4f94bd509240f167b3dc2a52b34353a5fd36495095edd3dcf37ec92d7d5e9954677a462bd374f124295477d515a8d6f99d9b0d49f33e6ead4173ad3c65af0a89ca7053d92542498eb3fb3a8ed7925eea1294781c67267590f8a16590ffe1afef0867eb11b6d16a315b64f6a3adf0d51ea124b8ae9948170ad22e47d090f19aa329c0c46d9284476a2b23d687ab8cfff2a447d5f723d0f376e26c1984356a860b8eba52702c9e152dd4aacb8c6705c24f11ad456cdf6d8cfd4a33bcc3b208f099f55d5b25a84171a33f58ceeb055194ee9459560b93c4ef633ad4a5eeea7220c65fcf905d4adb7b89edc2333baccfaa987656e5da3f6a168afcd2b35de0581f0e6f233959567a5de25c5c6f0dca537508d29cb56e7109)))
(br 98
(pk 7 19 0x5529671788c9e53bfe3aea9ab73c3a13431490c9ebb29f26153a88ff6391431799c1804cccc6ce86711789ca4241bdd1ffdc52b42f1ee7eea521159605b39681b6e467b1299f7740d2d6adb)
(br 171
(pk 9 28 0x17cfc173187f05778ef598163497b1dd6cda207053dd8c0b3f9571de6ea3f0882e131a051d64c9e1dad0a9c492250f6069b82d5118685e1bd4607613f1380ef60f9288c870a5213b08304cfe278f1fd375ace037111e058ed36e0d4d86e93b3aedd6ff863a50fa1954acaaa4e24fe28cea559884f102dd67115ba653aa89f076a7e2b2ac921044aa563828bcb4a584d2ff9fdd62721accf61102c9e5b823ee7f2ac9e0ce212508b59d36e282be48f27278cfd651da874d20d41be122c343a76aa69187badc893c92465b9d3c38234a3d372799ccebfe070613836ec0e256393dc8acdd67f3494e125590cf7ce0690c8c4a712d0108a2c1a4e11a6e6938ad5465174c0422c990cb492619b2f26ec7064586e9aeedf2215785eb54a1b89c435596a9224f4c57f38920ce7a317d658443ee79b05c28b0cd25e0a2a3485e46b7756e7f71499c869b0f875eeff856a6719eed36215be5f9bdd629d6aa42229c43ff3893c5da1adc3725854e2b5558a7d9084a77b2d524c18b1573715a8cb721bf81721e1f7ca6cab3d94e21349256bce5296ecee74590ba127069d49ac150bb9d356a30a95e055ced0a6d4a0c232d5d949a7dfae5)
(pk 9 30 0x4428c92f68c7da5131a6ebf2587eab6c1a9198fd5854e2755a8f774553cc5e3bc6b916c9ec8ce960a6f427bb59fceb85dd3aa196a0afc954ec2fe95fa8c9bb951c3e4694895d25a966f3ac2cead61308b384fea3789422140a1ed2c8d7eee8446e5de57e0a6b6c833ddaf36d0af844a52ce27f4db0a942f064f0e2963719fbaa38debf05c14c84a108d192acbf52695c9fc1b85dd308506a197e0f1caa1bc8dd56580521f4c97b54709e08276a17df9820c17bbab2d2c14358c4b6b5d3a8f81f0a040633a59682ede51ee3443677581baf8526f6633c782ddfb1c2aeeae44a7e0990c0c9b82a9606eb01348849e6392fba5b93846b7f704143ca7bd510cfc77ce03712bddd2ee8ad2c4b52ef937da60d67c669446f089ac0e5aa30351d4993db7941487028f1d))))))
(br 178
(br 114
(br 165
(pk 8 23 0x5089db5dd39efa1c897a2f2fddda2f73c0dd32893eb624f9a2913f59b4743197b12b609923f449aec94647a1f3fd5b24b5e5bd2fec5f1955df21d313bbfbca09c6d4128bab17874eee97d422d3fd8c86f8b4e5df2d79d8267ec7ce1af934c4c6327dee85c8f2fa184acb821afc12782e9a64fcdcf976766928589dc26fd90c7bb4bf7e3a613bf2482b04d6511d876c6430bd435b2b63e50876bf2e31b9f29eb2fd5b0987c4be63185ccce1a84664d5ca8cbe74fba5b9964713a2e28bcdeaabf61d2b6d64df044f295a05c7c4f3bacabe3343d7)
(br 174
(pk 9 24 0x1e2ba18fb8af51e84cd723b06d8c7fe68a099b2397934f7e782fc8fb4f70db35438edc881ee90fb9adaeb3dc4edaeb2f0918c5c860cc2a8ea4c0f7998cdabab926a2e1f24886d7bf68bbde4961d19b1756fbbaf721df9ee751b1aedf56de6198a98c1bcf08b6ae49a967b80fad17520d06c28e824df20836fbddb27b89db8d11f03ccebab7592c2736eb3bbddb36e1aa2c3a554d688a63caad582a2741134c4247ee6ffe74891ccc3173c7607e6ae450e1d551a2a83722c2d11122c536eaab4b7c343ed927be41a66636bca4948bbdcb7d868dff0ebac771504a6c346fe96e13bbab7cc9bc4433c41c9b5780f7675bbb1e0cb7753e35612c25a492cc263355764c66f9048750e5aaa1b6e5fadcc64b7729369adf7ec97e8a7abd3e85e0cbe13750df5c9842a6ca4fba7df7169b68e944e2c780d2c66098d97)
(br 192
(pk 9 28 0xa113a5c8632ca3b12935498664b01676c219ed312d898d3603f726d0c19e5691265e0de185fdf2ff68967fbdcf44a4d0d7f067d434744b775c87baf994544e0b82b3666ef934c6255cbde62ee8c8502a976d7759a856b068f8862f3f8658c9d7e6e44ee6ebdeee89cf4c5df269acbab925d2cc61fd7134da0c963b79952d89c604a5caf4d8936119df7ba4f32ebfed7567c94a5d8dfe36ffc09970eeb8feaa267fc7dee137fbadaeae6e9b912e8f455e613a77e1ec9812668f42661a5def0e8d26c0795dd7bdae7ac9a3cdba25a6d1f11135aed60d251ff3fa6f69e233486fd8e9dc7ae6b225359b7de0bbba149b136fdaee7c488fbab5be6de990bb931bcc96251dd191e9b4b87c2ae18745bddba6a4764ca0cda5fdc5a22c26b157dccd15e33684270fbdc19aef4a12551998ff0ceecb703bab19a2d1e1dbf319ac4902d2c3e3e6dd49367fa79ec53952e7ecbe145f250289f5c13a8acbffccab9573b6b9ad7e1f0ea8cf44af75a25b6a6bbfd0cd5b318430a06a4faa5d7ef78ec96b97dc1)
(br 102
(pk 9 31 0xd3beb82ee1b352ebacc5ee14b492a35590b2775fb9f311bd840a2a0782bd25f87d461521a719992d1e5bd1dd59e9aec655cec26dfccdae4d8a80d560df6e5af4b706c56ae2dccdc26baae493d86a0d6deedc52dcf6278dacfacd70dadd577c93c0d747cdb9e854a5371e75adc92273d9690f29780a6606321a6927d1e7ab351bdc3622088971e3475d7e3b218f9e9242b170ccbed76bc860da6e2e7a07bf625196b3dd7fcfdcff057150b1dea3b208954a075089313e07bb653db089f03a9477b09ec1bb173b893b7d13dc28af5a32090d84669ab42c779ed66a595923f8ad71ecd83f96df3ac439b09893a329542a35d9ef66c23526cf7074e33acaf3dd6adf42d946686c594a22e34efee7b617ec2a524335947b4a5d7657883fedf526253754652bbda69b49344b468b20f59e23ba8b8a0a1b650d49222d78f53c45e509309cd8a46c6617bdd889325b06a4a7221492d8d06c35ffff1e93e69322ca0593cc5c52486a073d80b27db4c4669fedc337ac1fd044357e8bbabc1)
(pk 9 25 0x16e141bc275ca4f56fb6bfd4770c0e0955ca585ff4d9ec53ae5bbd27fd095ae9b4b13dae9bf7937460bfba29db2e3deff852587d37519af28f4121f7bd942ffac582038cd3677297747bff5be3ba1937466bfbcad8cc4d7a9b2fdddcf319ae3e17a8c3e63039b9471feee3a3d2cbef22cd4591d94464ee7f99156d0b0ea6e343bfd0247e2e66a2fd22ef9987cde7df79cea31bc0cf477d433c10bc50f59332fae582e787d17974f26def2951fb84347b91198f98bab5f562930d0ded3f8b4a57af706ccc523e0dbb8b57de9fe8ecf70a057e96a6e4945e50171e3ea796fec6904dd8275986c59f46d766bfcc76d6391da96049283efde08b59492e70df5d8948b258db06fc0a5abf51f50f7f65ab31dfba497392dee0fe086dd443339b0b5af7bb2ed4793e5c330cc29911)))))
(br 112
(br 105
(pk 8 28 0xb7332c3cdd4d9a7ea165252f5d5688ef2cf9c37cce96f48e1d1a654624dd5d4c95ee85f1ff6ff5af4da54d3761fe95336d29ea1899a2efb82c98b557de5b8ab6f0b1ffef2abded2d79ff06a32161f8b1fe6c2f771b3a9af6ca2d411b255dcabd52deec4b60cd957de4309d554c06a4aafe6428d507cd65cd45c0cde548e3f08a8c368594ca7fa0714f9c622d303a1de9fe978a6fa52b3d106c6b2a606954da97add5ef60d26033276e0797)
(pk 9 36 0x1668b24b26073bfb2bb3d774a47fcf9eeb4557bed7f584ea60cb3f3bebb43036f5c56c81c92977109d16eb5aa518d7e2f6cbded14b968cd4ab3128fdaf9b5b94a4d318fd2a6754caf289a4e249179486ea1f581c3a1529c9776971ff950600a9c5def1c726508d9ddb318ec9cfaf10cb5d66e818d442d6f9e9d8913746695e4fa2c92a52df92a8fb26f786e4e550be5ce21d0dc86067aee26886a4de92cd6376df0cc7db2d7cd8367a13a998c2a1f07e54a4ead206c9b64eecba6ce36e591eacd6e22e2fb75fd52f8b65c977d45b444d6acb684537d67365ce86e1f73baa2eff34471ffa5c6cffbeebc29faead7baddd1a8dd6bdfc9759ec8f4f4e48d543608d234fd3b97cfed973a6c36970f90ccc524bd23475e1b0a63ed78bca52e0709ddc0df41b69284a465fd66eb116364f9481baf23d50fc3b530ea1d4175a5c322bce3e875d7ef29348a676b401faf45f45b8a29f587c0e86293faedd54a1b21b9c4efc3c3e7a667d3d1ea9cded))
(br 117
(br 96
(pk 7 22 0x8b2bc3be86a90f4dcd243ec9fbeaee8bcf63da989c5b6f94212524587dd46bdc2f3f6bb8b2d32253a165338bac87885dd7b89ca17b3768c016b639e29b56dee0760d5914e55ba4373afcbba9b7b819a79cfaa35f9354738b09eca5540d83ef)
(pk 9 35 0x116320be8fcffa98181c7d06f729a7c0b9b5be4f42ce257843d661c73fe42c06336b8f86e03f4591794aa603fb9bab7e8ea9484fa6c78d28fcf372d57073ff824f0375d53fee213ec20769526ce37ed4a2658ce2dcf22c4ffe3f2961645d4c9eebaa27c05f27228b874a603855e7fdc7eb64aa4ffb9f5d61bbe5ee067127a97a13ec19b69cfaf61dd957d13ef5361106691f94c24fa6094ac20257b5c49fd291733dadfaba207c9bf43a24c355be3f60a54f6d701613ea9775b2b414e940f0b671349ff72cd2b8c7e45d1aef9b2efddd60652d05d3aa55d6955fd6fbba527b0a1841ca92aa7a8097a68b48f5693946aad93d93c371f884b430ffdcb1f829a704ba97807fd065ac129bde6d4e06bcc9ac704979fcff45c65d2bf6084c3a1f6d0dc141ac9151bcc66028719aebaaf46435689ed37108254c7f4ab083018694c3a1f4dd360ad97775c458e2f4d5b657ef751b1cb54d0e3d051de059a76396b666c5e0942d554e11761bb0f8082968840eaa55d6eeb656690f34877f610b0a78f49f9c5a28bba8b824a6e1b693cda3ba5ff9ecaa347f272ab4874dd6c94f147dbb14776a61d0d4ddd6847a7ba6dc5abef))
(br 110
(br 126
(pk 7 22 0x7bc03dd373cbf0a942ce38163e72ed32957d265e738a6dd6013dea4d650d505374e278baf5e0cd7ca16103cbd44bea4d66c128b9ed77def866d6da058fdceeabf759c4544f6bd6e02b3d93dfee13d934f8b25f43a554986cab4db65d62784b9c59a9077a5fbfed731b6987cf96502e7388fff7639ff6387c0654d7dd)
(pk 9 35 0xff7c7c3cd6da4b51b5c2095e1b39c07c2b34fa1249ecca424f9952a4f0dc2c1f7728f4a328cd3c54ee82c10e5713641bb324f1417a82ca0b93e876572781c12c3ff3746be79b1950ba13f8bdd64ee6b5040b388254a78b6acc2a9b27edce7654a809ef59ff0db65373d5189d27df5933bbac9c2f7d25989ba675413d5b81cff27def2579d0bf732806841b4f6d27c0b039ed6671520d43bc5f954754957fc2f7deeb085433c1255492a3a85adcf7dad9714aa4e0138aef293f996d0b1de275b4ee0d7dcf76d08c5adcc88d87fdd6e211012fc984a93832db7dcbd6ec17d290969017ffdc464d602059e25d52b8a6e81d6e4f1ef594f75ce4fb0b6466b33a84aab6bde7e12cd7e9e5d78360de56160a5426fce0de1ff845930abe9ddee7b697bcfb55b41b5217c2c691d6cb5ed38011bcaba5af173bd5164e8fc3e0a156d5f9ef4a8fc5ff4276dc8b7a75bd89be5072df9c9b36fd691f42fdae1b96f78fc593c6aa7c954dbaaef179ec7ea09879f64e71d1d6c7caea153d74a6f041b9887d7e0afa2f217aee96d3ada713ddd6e059e8ff27fb))
(br 91
(pk 0 0 0x0)
(br 109
(pk 8 29 0x5a31bf0fb04c6d10e9d30a68fbd372e7abba49036f7fad79251678979ea540bebb74af04834efca71e98a2b5d61b3d1f395570994e25a024d79a85ae7cbb979d7411dcdbd3e29f4d1ca878176102f96e4c24214396edec1a5d3cddd7e873ee52b7d35ca780e2acf14a8bca2f6039e35582b97b86f5f2e7bc3616d56bc9e5ce502dd6b7973888bfd9509e5e874a9f42ed78163338baffe5cf7478d1c592dfdf1cee9432a2f38baaa99128bb5bb2609a175867d436d7924f1389ebddfc6e877ab95763deb06fef38b5ffb3acbbedc149e0922e36d130e52dcde5b88415761b7722ef6659b8f487cbd4abee3aea9546c7abb858f55642fa82979cd012bc3437c967b77dee217981da2fda4807ded2348124d7bb8a4b7ca1c4f1ab76d97b3)
(br 198
(pk 9 28 0xf86df58ef79ce9faa5ab7146365add2cf659335cd90262c23205c5b5baa6cab63617c586bd9ab8efefca3e810d19c118d8e951f8bdaec15be65f78549f4df5e0beeaea9ec37d3639cf672e6bd77b0a956eb31f895adb04b4be57f3816123daa86d3c6ac1f530d18abc5d151744fff3fa8e4b625decfefa9591dd2e3da9bdf943506a9f15fdd0490f59916abce13f086f8cbde7bea8d8caaa4e93e7b6d45aae05825b2b3b7cae6bc3ef30ddb65c913128adde754dad64f4abf6327f7bd778ef162f1ad91fa8371787c7febce29c96d2b29b839fb2ab5daf2acb8b23e61da327f18f1cfc3f866bafd6662322a5bfd3369f997ab193bf6df79ef094dc5e6692e7729ba4d69526bf6c76bbde3f5986b68e8bbaa1b93cc7976bc22d90d4971564c845046bb7df5b42a1baa1ad9049fc1e7d25)
(br 57
(pk 5 11 0x7fc4f1b27eecf87cb86c2b54aab4553e1fd38ac8af2db706b75b209)
(br 69
(pk 6 20 0x2dc06df2a164f4baef7fccb46274a897c23615f9487aef55dc50494e5ac2b77b32e88155737584b56e9729f9c53fd89e3506c844fb313f5e2d3f)
(br 213
(pk 9 24 0x42c2ff3cb81e8c2a9bbab26254f598e7ab6e25c2bceda4f4dd93cae0dbd8246ad4e1386ed1b8ab7aa9b88225f09fd93315b81c1267573a239b57de13ec23bb1edca7216d59ec4eb4459aaeaf78255e30aaebbabf20ac58a37fd9049ee285c18c6a16fa65baa104fb6f93def0d5160964d3775688bf5e298ab8f809795fadf3093c7666d73a7e859f78dd62eacff55696e2dfe4334f139ff1aad255560b441f935bf716e72565640f857c82e7f17be99040e43cc6ccb093eb26e80aaee2e11f20385165e40e7b3ba17bb0be04f7ad3f8c8bbd42a1f63822d7af0b20273ebf4729af4b8170c72afd8e2fd7bf67f13f3acdf2d11ba3587c2ed7d510956dc53b5e10cba8cd6c70efbc61ca1affaccce94e5342cd7bd805698255b10a792eca29f08744255f92ea8c3de58b3285cc4f929edc97e704ad87)
(pk 8 24 0x1b54c15b7aa1a02c98e9f5ca61a3fff3d1caf3e51ab25775ac8799d179940874b7ea65f784ecab7d6be415b302eaab770c3ae71897754ff6b808bc4aa0c2da2c2b37b15404f6b765bb53804855e65299c5abaf1962def27cb4245dabc03d5fb58e43c5f2159b054a63b59975f2e3745e9506b55d59a27e8b1b0065db40ed7969746121ec9a5d5ef9039bad78af03945786f8a094f)))))))))))
(br 192
(br 126
(br 125
(pk 8 27 0xce7d8f75934fae27dda6ef99f293e85c776b3dd8f2a4f254ef82e59363efcf49c899d3417714f64f0d5b894b18eedd50b2df83e48b86adbcceea538b9627afcbaade573ca73463cbfc12fc2e63026727a8c428b63bfa84b5d2079e94e78bacd6e772d6a234da54e24b31eb8fe772905d3606f7608505df92bddf74b3a3c02a472f9a7731a54a4ff2ebbf7e3bd98efae01389346806845dc739ff71aebe963a6fcc73623e6cb34f297bf3c3fa523ca536f772d8e0172c2ddff98c67119fac1b36da6d777fab2f)
(br 113
(br 171
(pk 7 17 0xdd08764d9da66ca79497ecff23b5f81e53609ed16e72af68dd03ff3b384daaf13cced11de4bef7911a3d6aaa5a82eccaa558f64c1267bb1ce15f5cb7503ed71ded68b96a55e45eb2c26bf27e52a965b28534eb36ca55ac2d35f328699c3fcf95b6b60b9c76c233acb634781)
(pk 9 30 0xf3529ddd59cdbf6d3258bc142e979fc7f4b5057eb3126215df48737eacd94ee06f345b05554772c1694c6ef95ed973baed375ae62818fd5cc765d3daa9dc0bfae5acb2d333e8f17afd477510bab77de7d33283fb5664b756d63682fca54426d6e98d7e6b39d6a6740b3d87ccf766d716cd16be529d64dbae4f09e89ddcb6c961e2fb59b49e498dd79f4ce9abc1a42216c2be210fdd8be6efc8e6e8b19b70408b7d6a7df7ba865a6e06e774b9675630b6c73a4ff68d6ee4b2e47c5e2586b69d8fbef056b203e5418d7c1ea270c09b4460d5f1eefccbd5877d2511740234ce9e9b81e0804bbbf292582b5dd21a2f7f0faee2c86bbf6f974ce213daec5e063b86b05af848a2ff39b4e6b9eff9630af2e93083175d2d7e70a4fe985e674592c0b749ed54dd328ef7e2cba4c72f25b64130b0b27e65063f973f45963aab596f8d0be6e551ff2dab9c0245b5aa93dd2d77c92639c0a3d8eaa26318bc2d97af))
(pk 9 30 0x312cbd167e34cef7813cddc590a85b0f934e6f7d8295638337c97867b4d8c9659b8a4b31886fc4feac2699ecc1604addc4f9eb1941ae2c10a99dd8076e55d695e493c40e77f0b5cbba0accf621e93e995ef3f2d7755f969f341282caf65dfa2b32dc16eb7bc0768dabab33d1ed9c4f5a6d332aba67ab3bb4a876bb0589a1406e2eb0b874dec77adf495aaec878cd11be4064e8f6123dc2c21789962c0b14ecaab22329aa9ab458240b5599c9e717581f5ea40352b73ed98b29b52acd14b56132fc79ce8fd900cfe527e6b1da6e3aefdaf0fe6c058d1987ea4c60e31e16ff018dafe0e147ab71fa6eb7c9221d10ea75dde4b29061f319458ebb0d0969c33412c13ba6e2f3d751a77f4501daf4d81bac09b3290198edd763fa283584ed0a209a23f84f38a40969f280706e233819de22ca89bb332b3f465595dd52dd4e3fca303fd4a977547fa88196581bafbc07531e6519a95661dfd296bcd17a9b23f7)))
(br 146
(br 114
(br 158
(pk 7 22 0x15627d7996fcd8555ccc433efb4b4caa26d09ae448e52513143ae7cee7e13b5452c286365932d62adb9f2e935665e2d7aa6dae5161231f454d6f775e4413769f8746f1a6da394b9ee7de62a513c54a626cbb98a2f758649d545a86494d8b557dccc0a978ffba3ccbbb466ee9ddcd0e92582626b0982e51551781)
(br 165
(pk 8 24 0x1387c9c92e694846b79b84faf032fbad64c8e79ba68dbd684b8cc474c2a108c9ea849116b04ebeb4ab9f36f931f2a5e865d542660d28aa8ed9c67f969ddf593722626b73bde7a499dd73ca4664d7a71bdf4463df302daf50a165e61509ea95ef02d764d1901cb47e627bdd1262d50ed188ed19b4660bd6c322732f56d1303f465df575a6e492d315867b7e05c4d06add5f5d8936bca427330a4ceb65b89c7994bbe70499113fac33a089e7a8a3df7942bbc98bf466575ad2849c26f3694451343)
(pk 9 26 0x6d219cfb9ebf3105b85a2c0e512e9fe2fc8c3ff0464dee70dcdf08d69d5cff9ad43f28d19987e13a397e132fbdc624ea54dbba7a50e119a19c2c0b70d6b6ef7aaae476773ac48f7dcf19bcdd328cf76475afbfc904f9b939e0a86ac61619aac78c52e764be7e0aa6e5ac99cf4f0596fee18be5546a7a0d7be5bf3d91ddcd72a8caf8fddf269dd0c5a64d7b8cc877e5e3ffd47e52277bc768b555c9dc7c379dc511f8ecc827fb218ee0bdf8170457eb62fa683e25ed3359fe43e78154b05cbc33eeee1ba65177476387bddb4dcf35f98647d555bb8c9a5f54eba66b77584b5c89446f1dae582b5735cfef8d6488446bfdb0486a4d72adb9bae1e8bf84fff91266155d794b724d309e8b60b7cf1edf8f40e455865a8585c05c8b76d781db22726f9985727fafd66adbcdd69e5968b09d773fcb47f8387a2349949d1937de2eb5ef35b899840e5af904adc27d309ef45fc21f64705d5cc124b7b9266f68ab4219a0886ff0ab9164c1519314a23b0fa97583343b259bc4bb1acec51157986515cff730938a3ae2cec313bdde99fd)))
(br 112
(pk 8 22 0x272196925d7b442711b7efb91421f5bd1f6a89d7221b73eaecf58202662d28d55a3b7dec98b764db8e557fc9ab917667f4be5e50bba437b92c66bb36b5e372dde837bf6387f9cd110ce293bddd6ee80ef443eff3bebde23ea0c8998865df272dc0886be29b95fca9411147c92b7cbe7a7bf75af9b285dd21942bb2184ea8ed8e628865e4591b65ef346dc0221dbef7ad17dff557a552184cb5cec8e7b7e5259)
(br 118
(pk 8 26 0x2dd256ab7156345597969738275079956bd33aca9f30b528b09acc859d7941694a5eebf67ba18cac4142d9352a4521a2cf6b34df093cb575bd2f96a65a32d3d87c5b6efd8ea8ab761459fe65778b3625e9b82f5bee0d5a8bde938bfe296f6a7d36810d199afe6ff9ac021465cb2d455e1ea5adbe529593bb0ccd9ffbf6bb1090d7ea559a2e8cc72f4de841f9b0f79485e117b1d373d6894bc52827b5a179275e1eadeb328f56fd3fe5a9bb09561f3d7c8c4f44377160d4b5af9b2d5ff65e5d5)
(br 92
(pk 6 20 0x27579ba777e84fb26b5f9ddfd9e2eb02c9e711968d428621fbce7d784fa250956d7ffc7b13aecc429cfee3f)
(pk 9 40 0x10b0ee6f8422b8c9d59a2cb1d0b43650a9ba3f29aa67452e52ad2487aef02c9e1490c9e85bed51a8f7a2eb388f6b42949d4abbe2cb1c7e43df26759313b44b50d364f7a5288ba50d5a24f4310c9a620b93f0bbe619b64cb4e2490ad19776626d0f9c0a85a55f4ab4594b2848a40464863f05519ef74eb3bc24bdaccf516fd839f4040e325a9697bf6a0afd2a651b9e97d4a9b51bab45ce8bb71684f9536b7518cfbc1bb8a0b8c87de64f19a55ef45b2ec819e0e577cbb1913de528b26eedd3995475726e5905425cb1f9968e3da1e55df3d4eaee80bcd7786a1b90f375663da7a933a3db0ec8157399d1fb8a8b64ccd072824f02b5d54a412a0868bd930d40b0b9950d5733ad16c91676775ba6c83be5675b1b43435859dc0b5cb452a02434dc55ec8f7843bdbac999d1ff0c613bacd7795f0b5194716e704b45b23fb70e859210a303d2aeb53a3bc0ee76c949d9443a09504f64f10ad2dc04c3ce0bacc42755252aed6e0e038423e9bd5b50ee53f4c884555462cb9dd4334d6aa2cb6ba8107c68fc67df420517794055dafd8ed745e5e707d44762565efde3f179956d0985a354197b9b8a57692fdbad37af0f4a31343f7)))))
(br 151
(br 114
(pk 8 25 0x1e67f19f785c2a2af7c2dd3756f34d9ef42dddd25f152d8d485b238aaa96c2ecd5361ae91f35e85a6cc643016cbac0eff02e0b0090bb6a6cd6a96c0b59abc3cdec2d369e0fb6ad309689c7b0b038eb15d7accef213adcb5a1774ee8a8f7e57706b6bfc630a90fac437766fe4caeba303fb49e6b2889eee02ee9969555d6bbd66658b0db2b3a21f33a02bb6160bd14af794738c04173d1735a2ef644244435f3cc6e19fe3deb6522b09e742bb21a6c2a67f478885a4455b27c9ef3dd6fa75999e75b218c4163d4d06813cddc339b1886aeb4b39d8cbc2dcd409fda847dda2a19a936ae43a2c8d284a42e4d919e69a0ab117d7277315e65e35a6c666477cd6c477fbdd31852b737)
(pk 8 24 0x7a75a1976a5471566f085f8e5ab8886b427e73cc290ba510f8a17a6cc8b643ac9ae5372d139ed8f9452924da28547d431913f74fa125adb833091620955c8a7756cbdf4962a05c70cc7516c987d37a1009f4143b42655a05f9c9e6b4dbacf4e3ef16a6e2f0a9480a6dfb55d7b74cd680514335265f9388f616e28f53d6673b2e12afb22f8849a6359ba49fdd3ba8617a9c5263767cc58ca6bbb056393ce2e2bac92b313a6e5b54fa0295f7bf606fcadcd5bcc5e6c90b8a552759aed779ed169bd096e17ad24a6e617a53a2defa51ece7490a76b9d694e8b17bf6aa9bebc2daaee925ef3d9b23))
(br 156
(br 118
(pk 8 28 0x1eb4f3be422c9adeec45d5fae294bfb34eeeb09cf4245bab2669d856e7ff9e6cf7f79eda24522dcf1e3d7bc18d2c24e1a6edeea4a159ec84e13b424370c9bf742cf593297fcf6aab41a9e4d993a129d78b751ad32da16210d7394af747885eb649e73d9914f663d509f5e09feddd292167a75ff830185ec555a43196bd6c8647dedcf68f19a294527accf7bbc1b540fef58a5116c84e35856e7119be5d60daaa4cd250f3bdc0cc7a30c52416c96576c2692f0c854d9ef17ad0c8b7c858b9c863b36556eb0efdcf7bb2d348074384117d01f798234062e6a7ae5)
(br 110
(pk 8 23 0x73b5e4331388d62aef962e93c497d486f710bfdf7729947c8eb1389294fb9ecceb04af28beaaec75ba3c9e716c956d21394bbafaf431eebe4ff939efb25210bba860bfa416cad79ddfd86fd665759758e330a509cf2b2e9249e201ee894d6cd4d266a867b84335f8f5a7423f460f74c8d2fd97accee8512cd8c584d61f63a163bcf67a0b5460b9c1cd5bdd778ef553d9e99d2fda4074880e6407fbef)
(pk 9 30 0xef6152ffa933a69c35bb51d936c9df433221a4de3b613ffa9555611229ec43e73ed09d78a3d28b04963262c7508d0b72789deb43944310e3cab0917a4b2e9c4f6e2924a0c7b1c9e5a2deb5b867e6b30ad518f951e5b427388978f4a4863db77d65ee8693dcbea9ddb76c915942b361ef2adcd2492d599febbdce73fba6c8a0d73a858f543de57389354f49ec74da4463a91ed0fba10c7d8e4b28a6dee5906b896fb233ef1ee5eca7b63accc56e156cbabdeeed18efb598b261d290a969966dd6457bbba14152924bdd766531ba5c3315f5d6f729ebaf07caab48ac99242a50943ef77487d4e255132dc2887d6a32fe6daffd9425a1b924e2a33d7b94a860bb648fc9b8a75bdf96c5cc66b09edaf7ec8a17e51ecf7de0a6505ee8a5eb7bc1777492c2b7692710ba174b5e62beaef3fdee52b709)))
(br 166
(br 96
(br 114
(pk 8 22 0x3e5251664f5eb7ab833abf51ffabf4c3e6f255e6cea8a6bc6a4599aa32bc21ec8a6c49ff917c893746082b7459ac9243dedd65ba8546eb6a51a87264dd502bb5d4688aa52b7d46b3b0205459256e27763b808cc193c176ae4a2c151a6c4de443591c16de6667ec4c64f93b074a2c6151d3b4c8e3404763e0d1d98c9a6b5c9bae78bc0467b384ad9ff2496ad5b436ae4e1876da96a92b703afc4930c0c4fa31da6c1d1f2d56e3473fe65e07cec0835457f0541fbb31a8c9624caf75a6c20afc9e0bdd1464a3e40afc96222e851ed483a7785bac7b8b0334e8383e334694737ef)
(pk 8 31 0x1115e557b02fef12c176d8b1f7fc57f74d23d8d5dc96e398e14111d0689d24b99b0a8e252edf70dab4da3e497742a9b34bdcbf4da188bfed65082f46012ac350aa93056100ad51da8b41bef34db8528847d36f77762ce20c2d29fde4526f08ca93086a7ee89dee2e62747791643aab8c43695abb82235819248b16b55c66606a0d460bbccee5f758cc9af79190d4d8a5a5ee42ea85cedc2f838b526555a197b012f08781b56a52280cef03b64a75b8cc8d5b5f92d72d9049140e5ab763866a2a3aec078586d0942763083150b98a36a4e28fb9a206a12286ebf5da1942fd8ed478b0ef45bf8d90746758094a8450a9c68062c060fef30add4251811566aca4196ec6bf2862c9b2568979424b178cc4effad435ecffb4f5))
(br 86
(pk 8 26 0x50f4868b7dcf62e6fdb45b21786a2c6cdadc9c5eefd89c8c47bd50c2c7b0a14bf6271282914fe7a02dab547d4a1ee85aa5a4a147bbe69290df78abd57534b6418beddee9257e5e44ae2bcc15fb335ef5db8a1ab2674f2d90f79820d2a2facfddbea107c083a2c986a3f173617bcd68b5f0087fccd39388797913bcc69e9577bf6b452e89681c27f92df8f055a87ea8759d1f9715d76602c2a0c1a2c981a84124e5ab50aafafc0b775d7f2af6c81407b66cc8e9b02952dd2fba8c7b8cd7be6cdafe51611d869ac9169667dcf9acc6e787d5cdd6022750899ee1a5feef3d47944f6a09142a3fa93ad0bbb1e94af22d0aabd856a168116f5a12ecabb7404f67881c4ab56b6c834fa2d9f747bad542080a8caf7c9f24ec2b550d983bd92d9b3367)
(br 113
(pk 0 0 0x0)
(br 91
(pk 8 24 0x27bdc01c5f48238bf76d0d1de198d54649aa03d91171e227b955ef16b423219ee881ab96ca196b0ba899efef3dcb429c40671519a27e4933a770896b261aae415d45ef7b641245fd9fb03388240e5395649d785e2a458181cd6efb093fba0d1a13432fb445fc23febc9a2f8697777fec5de86f72327916333fb0d99eec25b6f8bc82849e63784584d7ef1851454356a27f062da30c5332df21819a341d2b9f87e0a3cf70701ebc8b1a19b74c75459af834930618d63798c69a0b9b45466f48f044268a557aa33dd695744f3332941ca5f9137047cffa487f84d763bd46110254b570a81832ccfb9eb8a4d4b0f496208209266b06b4e4f13d8d460bdd67)
(pk 9 26 0x7a23aaf7d511b915c956b317885a24ed91de053451754d39fc17f73df5e3d7bc68a0c58d4858f485afb50d355ef2597c4a57aecd586a0bb65af5a83824aa5ad9bcc0ed97bdaf7b23c548fee82f553d7bcd3fb842860bacd4e1794e8a3e446f72f6896bdeeeaaa90bc66771faa94ed93d7740e6cc59aff73fea409da34ed2f7830c89dd4500833ddfcee882d111b644f7789d1de22bd88bef3a44e89c126f2f96c8ecf6b435ef60d44bbddd579ef0b08beed781c59c51de7b5d8fe3568d50bcbabba8b3fd286a24c0c3bc8da227406f6255d95f93169dd85ad68cf715e1727874f7450351ad420b6517660cd0ddd229ba52d784c4ef942e3c025290c9ea2b3b45e1a753f1dfba777e40bfb9fb0d1518aeac652afd2c1dfb999f2a5348cc961559c79d2229982ea4a3479a4b44e89412b328fde4e74b9a0b845544355d7d663192afc2f93a5bba03826930d5dda91dd522abcbd67)))))
(br 171
(br 96
(pk 8 27 0x19042723529256e32b526e789259c5f067b8a887423cced5b05c46e58de52044a5e776086e0351550a970c3fa917b1f9a4335b9c1527afa95169b319cfee0eb1ca3d5cc64e320697e84429b2489c2e144331013f97c4ab2c373bb043a337e2ad8e7f459ec9eb70302e5fed1d3da352f99c2e1173eab92d0b5ba2dacbb0227bd86f4227a1e05e941a023eeb109c442c6a6b14b398c7796868845214e27b51baed4190bb1cc557e73a651a8fb8e1a9694d8a75099d4a130373ce78163bcc3ebf0c6a264fe31a90dd0c11aad8eb734824c1320a8b739fcf6258dceb0b93f5)
(pk 8 31 0x271f2f6e9ad46a9d053dacd95d933c4a57657bad9c42e90dd841ac769168bbc9d9d84d2132bcd6da738574afc8caa0b29c23b50a84e5ad5d48ec2e9065d89dc5b273835f2dd0bed4266c83217a2773d8b373f53e568bcd18af1552b38dd6de922c26067b3b82cc70f8fc675a53a3ead083ae8865afc5e6298ecdd6579660d9cf4dd2902c7f858ece2aa5a5288c9ca72ec771e770ffd4651e26d93a88c26421f8dfdc024f91a0632d6e5e0cbea2d3d3f9ac5b0eefc7a7fda03c9894430305c282d8bf08ebce2f55031292566a55ba9c64cbc771e21818dc8f03711d44fcc13159b))
(pk 8 31 0x129d234e7f295be999f2e82e62321104a320a8ea47d629e934887d09d77e035f4d96e11d5f73acce53dd0c3c44bcb529757160e51fa5954346e26aabd35856f04be1b86e55267f83732b53a9f81837c2627aabb4c2daa50ddcfb5eae60bb9a67cbaaafd89d42eb288442a6b0133664a4c4281a43ca3e10c2810423e1a11b3935c374cd227292d1a4de4b6dc11c40417a83e8625fbb1dd5a6c1f5fcaf372c64371ffbc7bc436505eae9e0b96021f5a9e868e82f07cdf95df47bddd2daa390d6a2f990dc3a218503d8e3f3d7719def757f)))))))
(br 171
(br 117
(br 146
(pk 8 19 0xc10bd156a09144056ad9ca1df394655dc6294ed6b5c1a77538a2f629df24f32d294ace451cf373b0ef1d930ed6946425dc7d09ee9b2acce5ab8cdd2b1376739eabbed121e9527942ab95465a722639b1225db598d42b0c050bd72a8b59e941976f8d65396a949f6b84c23b38b9ab7deeabb5cb5f24f52c70dc76aa1780ae85dffa906fbb69aeed618a72aafcd807dd99f5c3b72dcfbaafc37292ef9954f3027b2d292ab89779347bddcfb7c0b7853c8b297fda202b527bbe713db0b64b50f2a80d28372ad293bd)
(br 96
(pk 7 28 0xb70fd9b3f96adf0cf86ed8205b9b0b543713b2643c9b4dc16947ff70d38842dbadcb42d820b76270de8ca1ea553256dec05c3ce52df8772a61c70bcace273da85bd51443cc34a7fd42cee75196b7621389475465b9b16b855435ced9539d56aa4ebee460bc85b28b0dcdd7bb9ccea54d83)
(br 113
(pk 5 19 0x1f4cebf1782b963f45ba89c377c9159352b64b40da24f)
(pk 9 33 0xe707dd261d72f9ac19c4ba43c7604bd74d7e08e8ddf2964c7e0385995119e243c531e539d67e45b885fcec15a8fe05e8a7f70bcd5290a1ecaf51547e4fb0b9deb05d4159c2b09bb3e88c7e75ca82b099c128a61752ea5476235551ba6bf2f27a9e0917ada134dcd3886ed6a2b6135dd2b573c42a5d5a25a3f051ae5fcec9976cef735d3c0edf1d6338dd3eb3b96f48bae7d9b9f63db5cf8344caa15d47a1bef766b8dc51e10996b66cd1ea54352ae8229c5e670d51ed968adf1905126072d59b9319c249539ace9e19f5dd2d97bb697921e1307e64af147aeb270644c1a73e1d97b1975d23b89ad49f3dcf654fa373e831e86edeb04e0446957b8ce144233932ab58ba910f9ed86943e974feea53bd1a3f0dc6945e67f098acc6bf0dd8ea3b04cebabdc0b10ddb441f8deb1934e953fc352aba62f0f8fcf418286760b1cceb96f40b6c8840f5c9e5a3a7e9e634f3ce9cd60d197481e0f85ef85b174d6be2f0779f331eb8b5147d1781cfec71f88db43529cd3d5bb01eea5ad99501e5a37c201ec62f03818aac6c216d7ece0a7f1ffa87e5be64581898ce124505e67aaf6941ad7719b))))
(br 113
(br 69
(pk 8 24 0x4dc2a22a2b2aac351dfac996c4a074f7389bf38293836673f22c129b94e6b27c35ca4f356eb207868fca6ff8389d77e4cca021f29edcf9d11ff7b64d5768a2c0e6e8fd6ee7a32575c0b4785ea0afc4a8f3f99c3537577a8dce1de094f5a19a5e4a65a29edccebbd467b73abc2bfac8082436d708269c0b47a549f6606f9d2aca69c0b3d89eb584dd6badcafe288a0731f2a8c4f7f5057e8b68adc3fa79d25ec105673d967ce4b2cd1f2cd5e4aeb80ef95a8f6d970b6dc0ff396f66d5cee3344e3753d1e06c9acd0b39c4e7f2dff9d596c3521)
(br 57
(pk 7 17 0x715effe8b22d89562a90d5c213bcacd3ff4a18aa8da2dab7c8675a2f793115ce121edce53aa1af94bdb8d59ffaa53bde54a972f2f9038f6a6ecbb01b4485c527915ba1abbb5782f749dba97d572dfe4fea33db9c42579936ead)
(br 165
(pk 8 31 0x7fcd10bcbece6b0d97c986a1b94e4551b9caf27cb5845bf2b34ff9acb966317be9dd6581be4b442e7609264bcaa78ce3792f13b9d165aab989fd2ab509025f3ae3bc85079fff76b714e1853cc6321f79a930d996e5a39d73b5c53768589d161ba9477955f28659591f4dcf9579e63b2bca69ec107e67443f8d6b32ad39d947730c9f1fec313ed6c197194cfcfdf88215e7fbb8f0c30d975cb1bc7ea093eb3108693c33adb74ab2bb268f0497caf2539a2f154c519e9826b0dfe587cd39a6b3fc2af8bed646b7f3bec43b1d085cf1e3ff985f7e47b2a6e5a4f2519dcd5fbceb6f939aa4326b3aedd)
(br 213
(pk 9 25 0x21ce92aaf3384557ca0922b0b5c12b7b5738cfd644aab9cfff45a3db47f077c86eec67b326e1f1ec3e52bc8bc7665c2c702e09460e154780715f932ba3ccb776e1642a8f9519df28f1baa612d57933af905824533a565c164aacf666ad950bd139c362cad5d4fe5f0315f6ec9b452e4214eb7def29535653f97fc12e77594bb8ab46571595fe8bd1ec71938abe06c132bf52d7269502fff38a121b271d4ce097acdba3c07a32d424cbae21bb0891408656ec28f61d503c3a2c932c37c4abeb7cced7e706d1ec133aa322bab29396b932d5574466593ad7c8ffe15a885ceb7cce9ceda1b10ddb4454bb3fb453713874b8feafcbc8b267754ab264509d6b2be6ae47a6e11082ea4504b2b5c34b4c36bc510b5df394c0e1384b2b261a05676b6e853090359d5b5be4579afc4a61aa7b0b25ac4670701dd5fc5bcb138ffcf9427739ddcb4a9d70815c2be211b187282e8586a255999549672a559ec9f10831cea6ce9f4072f33a1a7f34e9c6cec0a7dc70f97c07fc974524663a990e74bcfb663f9d966a546f9cf974beb3bf974f)
(br 177
(pk 8 26 0x5364c092cb519ec362cb13f55594bc5ca3db3a3383a798e2f5f86a85bfe7f989ecee0c77916f5959aec3f469b854b4c4bb072782b823b3fb1c5e1aa3c5962b7e17a2caf062f990516528f1b13c6f545a7f55c76c2f90342d16338d89d66bbcae15ea5ca15f767372af27f8bc36090d437d715e13ad2dff959db984c2af2ce8261a535afc2bfe584f6bbd6cb92e2d03d512eb49fa530dd99d2288c5b464bb4e61ea4f04994eb6e1a096b9965d494a365506dd2cb03f846cab6e33e50b3769704f38b52e7b02bd31d86e9772f9ae7157ab76271bbd45bf3979d1599760886f352e6bf38078aab615843b1f15b74ef20b19d3ea208febb0498b5d6ec7598d4327953cb4083941297eae58ec376bb5)
(pk 8 23 0x952cb96674cab40e5bb28259ca69709cfce6929542a34ea9b895463b64d7e537d2d210cec403b10df05a392ecabe65bf0eb47c32a2e9842a88b56366616743276ea3b04acc7e32078c5a3714c68e1b0fafdfc5f1901e3f0dbfb9cca051b547fb30b37e03fbc8bac728afd4ecb019ba65b6899d42cf6212d739672efa65e2b4e19c5bc53de5254f294ce0bb9fa495057501fe90bcac98159332d97919a48adc0f843f15bb31c14fe250c89516c703fabf068ca3dc35ff51edd5683a709bea9814c3d47f5a8b3acab9102f7e25ca2096e2cf08cf6e60e55ff14b5151296eab1665556881a2d865473f5964d94cea8dba452abac90994ffb38492ab533944765afd3f894e933d5a09685908205f8a4e132f29958b8a253fa7abc1a37))))))
(br 105
(br 118
(pk 8 26 0xaa1398aaa0696e68759afd6255e9916ce83ffa06c61fa90f85387cfcec060b144abaeea99102c9f33a06be7d338ad4c4917cfc76e7134d9565c39ecd36ab22bbb7994e272ec5f4a062226ec1aad242f2832d93b10bfa99d5d93e07b9d94d231c7248d206a4cb91c261f2f8eb6e75caaa3b3499d519509d9536e7598fd2e67553ec2c3e638d0dc59afb9d940d6ef30a1586ca773b2837aa64fa63b5a716f76e2294cb6f965296825342d897c3e9b28aa99d24b64a568a55a4fa2c0b1099c22e738924e751817765fdb85e34be5bed346a96e374bbd)
(br 112
(pk 8 23 0x2f3394d163b2a8ce952dc261a924a674e2eaddb64b7e8c1bb690ad16671bcd3d4eac1c4e3e86eea7e077cb9cb7c9cb709d9e9433f5ad389f4fb7627aa10ffa33f5638cb6c7318ca83d58352f739f54cfb6f9c5792ab4976950d9d6b5b28ac41b518c65536ce8c64b13855b4951b82e077c96fb74b7a52df267106315d976c121ef903b451606b7c925a6746a69523fcfaea0733a6713972ec511dfd13ba81b640e3ff546a5752294e0703249f4376f9c4b7cac67c9874b4066759a8c6194f6e0eedd5437ce750db2d8539f8cff5540b97bce8222c6c7cfaa37503c3a3b38cb9933749229eedd61d52777f)
(br 84
(pk 5 16 0xb9d7faad2957bf73be413530ced25e22afa165bd9a5ba4b1d2a2165)
(pk 9 38 0x5b81cd90292e5ea313a69d162b0d58354a418c988ffd64529ca655e97aeaa7c5cdcea3294599d1de1655c4eb4e587bfe599de1f0bcf59b7c69f6492017316db72c3eaed9272decd1d66950f2bdf207c9f5b9dfe8de3bc4e9cb6a2c1016dfc16ae1f60bcc767e5fec876cecd96f936a5b759aeb3eaef25e57ea080e6d8354af7c9248add07e45eb2e72bc565569c519f94538caa227f828ef1a7b341f1aa16c134dd9f4314de135d869acfcbbff97eee288891477a6dd54c34ed1b72498cbe2b5da6c34a7931a71a7515d3849f4165c0bd3f6ea32ee6dff609e88a025898b6e0a09cdb2387d827a521a7e01cd888365cff84d4d910fe637e1d7994435cf609fe19047f6606bf45961eab2ffb64af159140e43c62956dc3e48d2be4455bdd947144af5dd59b06991c98c8848b0f42db252578ff79cdaec9b4569fe8666e09cb98fab6701e50652e098ef6f545e55a34d8acf79e717e6e8b1a7453059139c259c1ad9a2959e16ca7a05062102b05a5658d8a5666901d51daec8a5ddb8c9894c161b8292beb3ac25979589ccb766a51de5cbe3f06c293ed15194d5536b7739159464772a25885f24fa8da21a94e076522b9ca6b72fa6d6686e322771))))
(br 91
(pk 0 0 0x0)
(br 103
(br 120
(pk 7 21 0x12e706d37c236f3a99a242711b6cfac1b03e5b51855b39fc1727d46c2ff81d294af33f9c4af6d35bad66c703aa1af269be52e75935a0494b940cfe922f4ab96ebd63f299e1ee5b638b27589adf24884d6758d6127dcef402da5a37)
(pk 9 28 0xb7dbac2c986ec7bafe5cb6d1528e445eb364db2eb1fb4c2fac9b696ffceb4f38824359472d9573c437e8b7be0192436e75ae7f93cbcea1407b22786ecc5a5f798ab489fc09ecb35be4ca559edd879786d4773e77609247e144ffa989ec610354abf406faeb4f03c0d2f7a28e5eb0cff72207d6c322fca479ead3e8eb5caa3bbdda750a2aaf8fb19e9c6f0e9ec364b4781e3b07663b4cabd5accc2347f65288886cf66de44a58f13cd6be615281fa2fe0834049e1654d37325be03ef8a6041204ad036953c0947bd2f3eab61f03c6f31876be51cbcf3621bec11ac2874ff9ace066d5c5b46bbcf1a573993bbcba639eae8a6d55c6a2d8b033aeccda375740d6795c32dd2a16538f1157c5bb2b172db26eb2d52fc92424d549206ab295b47cb33d969140dd35de44997d943e9e2e8cf4ab32cea94b1e0daf94a92f46d1b2d18f3b3a27c8a4dd8c9206c9a8cb75adaab848c02da1d389adae5ae7c12eb3ba54db1e37))
(br 133
(pk 8 33 0x1b048165aed1c4f52eb533dd9ba651a9ec9e5dabc39b6a8f21e5799d2e1f586e9258256f6f975cf0613f6aed32c49976922173e78b0b6a7b040c3513faca2d6e296c1d7cf3c4fcae0cd5e796c69717574cba43c7791edd9772a33df914da4534882137de6f11e2bf4cb3acaec932d4c9771e5fb6a49b576f9248ef2af3acbcd94c487be0cef9b7d1ebf4595e5ac4209565da2a39d0bb71f9bbcbac8715f96f3554ba3f47a55e8e249924f109fdfc2ab86e216b2eb)
(br 213
(br 67
(pk 8 22 0x1a24929c0cbc9ea2cca49126d4bb972f394ce2f0d5f9795deeac9d32f4edc45e5451155e08264495c9ad2d45ae15a612f32ebf34aec8a1b6f2615dba63231e1a05d772e5786ea8de52e5aad15a79848b22e52bc9e8f15f2271179eb019776e6972d9797fca725eaa3cb71b3d30ad458b5142f2078ca3d7e067f74c170fb276e5b92b892aaf06a9e2f3d661985932d5e24f2bc2f3856f2e4538bad3e3d09eb0f6197012571ce915768fb3)
(pk 8 32 0x42563277722110e9ac87cfec73a75b1892afc912ee3cd23fb3bac8dd0e41eb2ad90891257186ed8dd3714375478a5ccfcf97637c39fd39715b7f4a81bd19c95c50f8ceb80fdd8bc65cf2ed8c63d70f63895bad775914b6e2a1e158d65d2c26355942e1e6e9e698c6ee718f47dae6570b99c685db81c674539ad2e2a2d221061ce86703cac5e6a92fc331baba625710f1a80f7e8f657da6d2deb67bd6164d225d13ad930aded68fa7ae79a4c32281b882085e65ccec734ee2b45f20b6abcd28fb307f11ad2bc420b86f083436b8ca2093182e3b6719ecff29a55d55b1f6c3c2f21b0d70b38dc3553d86f8841726f93e0df59025eba6d759827d5fcf374c7ae64cb359244ab74d5b5de439db7e5cba59b6df869c674bac3cd2106df652add44278bacf2d83bb30ff14ca4aeb4f))
(br 137
(pk 4 10 0x2ec12ca1b328fb5c1bb53392c996f3)
(br 243
(pk 8 21 0xc5d55b12effe7c3e04b539a9e491ed52ddfe1f16cbede7b6b9f0fbf8ecff0ffd19639dc118ef2e046485d44fe5bf318ca8f16d3fb5c3d073a296c997f2011fc26b2ad920ae8646e2dfda6912621bf34b64f245cf0fb891667193e9a4b8a78c7816eb1c42b03c7ba9ec6e8f408aea8e3ff25d24364507cc6aace3f92ff54e3391729ff3fe1bafc2237aa9eca77bd66b87c64420be101d94a77586ac21f7fd1e1bed3feca4923020b2ed01eeadd2e99c3e951095e750f8138baed6ec0202f1cee16982e5617a78099c05ed32eba65c20924ad8ba0576ea2322abc4bbf192d4b5ebb4ead2018fb3)
(pk 8 29 0x1feec8f278f8c8bd7e62da0d709a47f0f9eafc4f62912eeb60d3b1963b97e61be1e93d84b4ce24edf34a83c612799cc46ff3ce9cb7e91fdb59514246efe46d5d8cf54b47e37917cd61920ab602d6471ebe68246ed5ec772d816e6b09ac9e3cf82ff338ac2296eedcb6d31674ee9359587ae020a49ef99e26900bbb579140d2cf319d2e04bd56dcb6065be0fe69846a8b095edd1e9502dd64524f3c4b73dd278861aeba61b87d8c613351d9eaedffcdcf86f80235d23e078cafcbbb0c3f93fcd857904375dac3d7259e7d606f9b5931908489a5cf8cb44b40f47b1d7ea0f9ac33595be4b674e6356dd649aaeb3))))))))))
(br 162
(br 151
(pk 7 27 0x7a5c6cb95d8a56e9daf55d2e11616cab60a9c8bd2e9d88ecfe97da7d213baa71ea6c6ceea292405b6ad16e1b7ab527328bf6e1b6bc92114ba6c8c310592f6a710df2c13bd79b5ea5734082af34b3ba01aaad58557156711b9a273200cb9c44eaad7b19dd3bb84fe51259dcc78e2df2acb3312ebd1eb1fcd944a79d9a598d5853daf24a9)
(br 179
(pk 9 26 0x1ee5216c9a3ab1934eea826352bddd2034d1175e26a9eb18e55699df119a4488d01cb9b55275ad0485242ba711e51949ca7a309f5e4dd2a0c377e99f6d299c4071beee28b75f6d2694bdc23eb3dc6d9f9a39add7988c13bcdaf652dfb4aa081fec3759cd2da717b96ea40dcb228a9d6f777566450d9c4f9067bbad48a66e038b3dc16d9047d6d23d5aa940d6603c989db22b1194e71210d81dce4529c20fb9ec12eac536a7d4f94c1b9b84754fe8b1d755a5b27bb88a56d04f72cd522a09e956fb8a05b64be7104a2c2a7bd5f5e298c3030d88af7b714f9ceb5a736d4ab959d2cf7115e8a0f35495e3d277593df64a0f5625dbed780696f7a51ba13f5949263e9ba42b9d030da94a5456cbab6bd699d766504b9d6eb69c5b22be288a1b297ac76e9689a4a27a64ecdb253958f)
(pk 9 30 0x6916f8f367cb51b4a96112938bddfac2297f5c9b4fa6578eef9cdbe4e24314be6950b6a4cff02dcd09c659c5414da5c9a478199c7ec73fc4fdd1c54865dde7c2bd580b0cfb9c4764ed2d8c9c59c67f1594eee934f6f4e5794887ac7f6b279f4c79a3d2def36f921bbbf6ef81390c2082f9bacfe1be6948a465936904cfa5df3b427b31223ac6971bccfe16ce29547bbbee254b126349fcee9547819fec225059b12c4bcb06a54b56a67799229a2cd8d84b4de6a44d828aed149c5df6d5d0659fe4d38974a422c779a18fffdf482d30ffcc769ad789ce6b3edb4a73548ef2a29537e5cb135aca5c08777cdfb02293cca7683bdaa64de69e7af3e8a9e73612205661521a6fa67365dcf859756b8db4db0f6318dcd953cceff35b59f4f3cc3f01efa3b3ded3a7cb77ccfba5d5b1f9a3deb878f58405ac9c5972882db189e9b0393477f6a98d87af215e68e281f34bad31dd77dfb505f2717bb68934bf36cd0644e4dcb2c67709f2b6b1ccaf94331ff6a088736975d2e749ee595e273d9dd6698df2974db6b5e29fedefd6193ab1ca87655c9cab3d3fa6c2a31f74f7074b13c31f5675051eeb24b6d748adee7bcd854dbfbb35f)))
(br 166
(br 156
(pk 8 24 0x5f650ab5eee948ac341bfbf57bc0f2d34b38d71b5ecada6c2efacca2b93be3823c76b18c098e67ca52c67cfcaa2b627754a11a2add8415af21896f607033adee1b2b550186fde08fbad790c0c0eaa03fbcc33ba154d8458404cfb5e774682fae77c863bfbbde85dc63bad6452588dd729d4020cf677057bd540f62b2a264520dd75e65f1fb5c96eb4db6476d784f1e4a12c0d1e5135babee86e631f8ecc5afe9)
(br 180
(pk 8 32 0x38bbaa554e86ad56ed7b2b1b9f0986e77fdc2a022f93870f0b9ac8269b083e613b133e522fa6c049a6233bdfd80f7b10cb4d4c7b2e1399ca5b2ef9e9284e3cd8fec7a862feb8794852b1f36c86bbe9a775575281ef784d66579c3dd27490c6e2d5a85c53cfa5cee82fee2d39b1699d286c7d674ca6024d73ef92d51e3f5f0fcc92e17122015f09b9f513f64a2f90fbaba1fe3399299eaafbbbab56526948eb677593c456b54d92868ffe94b01e2e85dd597c639b28bbae9c7018b47aaa7b749899454b4dc3c7407f6d7b38d72e53807e6f95ba6c9ae938aa94ccfb5f8e01278d8f5549c339eb5a6e15108cfa74a4c6d2e3bbf87dc655d68ff0b6ca973144eb8c743d6725b51ef3580fec36529745d7)
(br 165
(pk 8 26 0x3f196d0d3590e9d5cd41598c69e211756a7a1a71fdbe42fae8dc06fdebceff593f69a3dffb7c969e9ac428f3192613b5ea086e1a482212454be62d352620b8ca62631aa32999f031fcfc360fff632d6075959d6ab4b7030886b286c67dacb44b9a8b752aad96bc5f278fe6829af819c4f68f1088a94c6a39add5bfe652b66a1b8436a1a863beeeaf8be339f888acb354b6411ca7ec683f670ec6b043a9a09d9ca63c62efb6d1c5a61a5d631483ace17eb0911e8886c32d57699f4dcd6a3ab986e0d32f331eb8daefbab7f2682e5f97)
(br 174
(pk 9 26 0xce9b3de9b0af9936be4dc79b416213e536adb9f49d3bab219c42a1ff7358d646e7ec376c936712b26c4fb4367179f099341b75a91487ca3678f4b85463dd1af62d87bd381e4824886a94e2150ffbad33a6625a8dfa443774176bc5f2733e52c60445f0ddaa4c54b60fb2ca210fcc2bd5a8e3ce6c6a09c958cae6266d6b2e3cdf06a6947c13f6433d608dc1bf4ae8a4fdb14ba3dee190bb9f2e802ee4a265cf9747c27eb7ed6a07b3502db0f1265328b10dd7c7ec7dee2a7b8347dfc7b84e995a61ff33ab4d16af71aeea3dc467119c49a151fc7f64eac6583e863cc7c0f0982efd8de7bc8be03f333eabf59ac6f56c25b54b6528a9ee61d7cb84ea939b0de076e047cea74e17183ecb0d01ecf85b3f975c82cdf0de192754c23557b9ef9721ae3479fca7a7768a41bd266719eccbae9bba4d0d3ff48235f1d869358f9a01e64675b86ce27b95b64078494d89ee33ef0de0792384ece956557a4d0d03336a3ad3ee97219f3123accbaa3934be33ae4e20929c32d6a4cb0d62fe3f98a1a67fa4270d49a1310ad4569b254b)
(br 186
(pk 8 24 0xf53c17da2537b291555fb62391db363fd36b7657f047dd9c27c9d54a4aa367f19c16157bffd372a8c4fe151db3a6cabd5b9f26ba44ad213bad8c7f22b882296538d38e2cd3c9b23973a8ecfef7a6c9253816c74b8ce1f31fd94bdce3af2a9d6d793754aaeb2734ece5982c55caa4abee092a8d8f436c64b1fefe7fe6e657129d8e9c63382e65339c4edef3252ba4c6c74d94e6913b2948538e32114f31ee81f3f8cb8a4f63d504915dd7bc0b2ab199f1e757add21b9c50c7b159d484af4dc6b93b6bd6509f0985b548362a10acff66cb08499524670719cfeeb10813fb0c8db1ce2d9b72dc2ac2559ab638244e3bcf53e2ac1539b85d636524903ebc1b30ebe5c0df50dcaf3d52b5ea707d8e7a4a338436e1baa6143b5)
(pk 8 30 0x9ec26bd99fecdf5c8dec71903c9ca6e9aded479a915ba48cd29b0ca9b52f370a18d76754e85b33ee979ba6d6076d44cb7152d5c8fec044f7856a156763d5044ce0b03f37ee09d7fc79fb2914ad11a6e7cc7836b2d169c6cae44b50aa6ea0d516a28a7dd88111b3a83039893eaab729aac1d01e1db5478bb54b535f8a74d748c1d6eab65bbf9fb05cfd8998ae92eab6d7eb055147f08a07af62522aff6c394862ffb984b41fab37471d6e69af36d9677981ceb626b478cfa1addee521b7a6bcb5293390f2d7f0b6b34af59a946bf705cf5865c0fadc4fe6feca734a3c32c8662a09bad7b2bdc4fef))))))
(br 165
(pk 8 29 0xf30a6643a6b05e6837d58f63a76d33105c26ea63b1bdef60990cf506fab313d6702332a6c112d8b8ccd73043531d9fe6b031bdef335402fd5ae659f35e7584e6bfa6ba626b219e69ea986796229bc5321850308f5def5f1ef3af9224d529882ed78686c421a949fe1e9fae331268dee5874cfb079a65490fc18bfef358675f910235f26b9ad7550d82e6582625a7b2a60b49d60cea6a231aeb6ae314db589d6764e4d2910fde770eb063c530ceb7ea48b9a272bc920b9ddae52066bb58a71e73ca9c4c9688f5f17f8a2729d0c1b821fb113cac6bcbdd36b065c79b5d4a0ad7aeb285d52d76d75cb87e4e43317f2948f9533b0495ca4a7bd83fb)
(br 126
(pk 6 16 0x52061ff74c2c60f81b5a6c0bee6391bab3685c3594acb74c177499f31856707f043f774464d3fdaebe2fca9dc968f)
(br 152
(pk 6 23 0xf9aeb636ee9c4c40f1b79a7e2eaf9afb4c170aded1f96da9175e1fa8bac1b9b368351c3f33bbba5fb7b874d243)
(br 158
(pk 8 26 0x6bb1b96fd8371d372aca715a969493d55af3cdb4f0944515f66a29fec4a3e0fd1c319a6542e7b868dc0f996d303d882d86bde167a663b44ded51d4a5d36abccf9242a0576f4d71bdca21d17f04aab417317759c07c9f6945d366a53374374d82e61ee894d2c70a90dadd217e55ee254d84ace17d9d6aa60df045f0fb0bddd25dc714c0bfd936e9430a7233381f599a8b20662ba5cb75ae303d36c1da7ed55b0f6bca4e22733e0b9acfdaebcdefd30cad5fb3048c8a0786b13f043ae3f22bad36f714ff6693dd0c4a19c773e0df04349a1d77)
(pk 9 31 0x3e62512e7deaa4323cde2503cb2147aaaf567b94c0311b13dc6c63d40f39fba1508859f7b082bb32a09169bab9b17437433f0a659ca31c139a7347fbe4ab2b08ec0f4dd6e3783eca4b75adf59925556e62e981e379657215b526e1509bbef78c577defea0ba6ddd3a86e86e98d1884b8f1b90ddc0fcca3c3fb51b03cb465231fbdcbe370dd27531c66c3b8dc5d0fc1e1d2446a18efa88eca6d90f6b5032cbbe5cb1325a95887ef6117ccfbd10def94431d10c6ba40352139fad494c11f95cdf4a85b3154994bdee7c954d0fee4ff1d875cb60bab66aa39681e191a0df4b29dfbac61749c2ccabdd95df0d06b1495f79481aeac965a52eb77c1779f5ee8a74734866e5d277c70a63e1305dac1b2fa6deeee90d956a62ce14c456582e5206b52eed05f950faaad536634dcee116d325374ba61533eb9ae11a98fd6bfb))))))))))))
(br 52
(br 157
(br 111
(br 155
(pk 8 22 0x3b9faef438079411652685b672bc8aaa2bd827b11e15cecdadc673ba6d8569aecd91159c6db6dac93fd823f30d5275d914ca0493831de36c9c6d666d90f3d8de214da93304285108fb7ae5d3902a6b580cdaab06477336745d936ebb03cdc061f93fb8ee148d9f8e9543f1a24951ab285bac64a1ec2d92726c259c27236087e861d0d9ede814077b6a190c9b6babf0ee51090ef43b3f5046471d43184ff04674b2fdb6360db8843993933e1f8b62135ab62ea698c337e3dc1057331d35d0a2adc419471ad0ebf11aec426184537033fd82d243dcf5)
(br 171
(br 35
(pk 9 26 0x18fd2da74d74767f895b4c36febb0ac162100fc56b166af715a4dac7137d761b7502c7e7736b1b9fc231876d3d604b84cec55b92dab124f56e7fbbed9ad6a62a55cb639ecc755d36aa37aee5c3623254156bd7be75aecf68255cabbd43092db4d816aab2cff1190c67ea2f0d9aef6ae4f02b49ec5b0152565aa8ec64f4a0d9885c51260f9298cd59a40b612185b1963a8793be159cff1786cf49b25028fdcb75c277ea8ff83b575702cce9a432d0b27833be2f11a5c36aa16c0c35f7018220842cba5477df3ad8a3205630ade92bb61582bb8ea56d592a4a2f1ac239f83f7f01bb86fdc9b2597e652e6b438ee15d46f2e98c773b1184a5ece3d77c2bea86053ab3bdda4e4050616c4a12bd08d242332e23d0c956772e8f76892abffcd3816aa710533a85837baec766915)
(br 67
(pk 8 20 0x36c8332ed9a5b6ae33a7655cd2466bcb96ecb48e34a28cae28ec356731b6b1ddd7626ed206d94d915946cbb34afcce818d2ff1e2a5b7a83cb4a786d9e59c3645551081939b62ae33ab693b66df2d74672d4bfbc8ff16c5ad20a86a6975b35cd3bf2a212a894a5d61b77c79bf09c9bca4f72c675a2b1081d7e74cb417aa5d54ca365bb4f0c69bb5585106860d969d41d2e690492e0c05a2884337e338d5763ffd40f29fe59da9572d3c4b757bbe110496e7e078ff2b229af2e5dee265b519c9d25fc128301bac2a0ac8a6cc2f2943138a52ebfaa21ddbabd)
(pk 9 28 0x15c129cbbeca16dee152bc0c0acdf90f00c94ff051d69e2a0e561fdf115c40ac95e0d5d76e6cd5c43eb982baf668e2157a0ae297a2102b2772176e7b1d5fce5b0f2dc5b0a96ed2efb2926ec2dda4696ca5c0b1b12f6688b76fe5b918d37e36bfbd957aa3fbabd5a976498f50c9e3883a0ab992b976e9e11a45515eecf4da37c4a63bb8e23e24d66865b61e10f670aebb392189e0ce98ab2b0925df5d1c4f4d267486abb8a1a81bbeca722c9e16be5715ed21b3dacd0cb3b99dd64b3415d9fac5782c1b4fa09e74c14fcae29da3fbd2180bab9ee7f16c0c787e17144f04a8dd2da787b8ac2b0f249afdf6cd9954ff1deccb30521e4f10bdc18939405efac35d31967b44999471064a77cba711f98d0cb31ce13be6cb3a8271128b60fc763c819cba5b44a598b6963fc49bf159b02f4527d04f6e5b7156e55fac4224d53a06582b292aa7acaed76157327)))
(br 91
(br 227
(pk 8 20 0x174ca0567193936eb9475126a2e0de080e54abdf9ea8dd20367396dbfe957bbacb8db6e9ed2e47c06c28626df9f972ca0a3f7f0cb5dd2da7495ec22528924fc3ebf77324147e24d549a4f292d970b311ce4ca9a32c559e925ee4f9ae525af797710ef7e146ae6710b44b4f64f7145e49319dc56893db5245e70bdc49ca2339056ee3f6d7b914ce491f03f392b375b6f72d129fecad75fca8b603329092e92656715)
(pk 9 29 0x5d62ba63c944967f0450e6b4d0a87572088883b2c9e43674e7f3f77c3ff72e436151e053f8c86dac112301c546724c670159ecb31a3c467149192161ca3a1dee1d0dae71c6de48298f28c72332eddf9c80d9d8d175563ac30e4fdeece9c790188e294b176fcff35872ee1fd6cda3b6533876c6aa24d174d2fcba77ef857a4e961219dd54643c8729a7e74d4e9693f2a1fd9c9e7b6da55d64b11a3d170d9eb04c64514dcaa9357e24cef2e23d9c0b92ad89338a54e9a4eb98e63ae8daa4d7444c3b4cce5a69b972554b1094b44b5498da7385d677652182f48b49263717b823ba6ad969eb815d67a52aad77b89327cb984ee11cce4b0e76bdc4dca74a1ba60597715ae4df1cdda6b0cdd241674e6b25a63c84756c61967ae4b7ba5d5e74ca21cf349e2a5e0720b2189bb3660a486e5b2d049fe820af924ab767d274f5c71ef893167cd6ba8c93842588eaf0e5d22a32cab9b58574ee3e3beba1be5a66b655987582bf64984967e6cd05ee61d73f87caf0b64a2696e430167a0d466ac032b21ffcb74510cd906126c8d4c9cae28f7ac455b57135b64f9c33f0ffa59216f0843c2c61f08a25ea335b6c74baab26b73da8c357b93c0effab))
(pk 8 22 0x3698cf669743edabfdbb55229d21e4f81c2106ab1562ef536e43cecca55a29d6cc3899c1af2292d1263b27ea8121abab3a0beadd9d606dcc6c6c9e40755cb8120738bd15665955dba646057a677288b4bc15ca1a914b306aa4d18eeda41f029c87e4aad815dcff10afdfc063deaaa23431ec1d359b7ae9b854c8ea2231e476ce11e3aa8535704151b19ed4b96086cfc23030ff6e541cb6e38c8ce2a3f2f2ec0c1f7f974f))))
(br 125
(pk 9 26 0x9b36cca5e6d966725e456e68253767d719edc78c92450ab3a2d6e2b5fa6fd61bf6877d7c726eeb0585f1e1aebeadbe4baead3708b385fc7b516a1545a7830e8d8399b5aa1c4e8f3c68b75eda186732b0ccfa6e5f2d37563781d0eb33fd8fee116c2c988c968bacd9d4a270e724d11f63ebbdd6827d9c0f6d7ec77bb692d6a237a2598fde03b6bb4cfd403110dcee277fda20596915e34781e7aea1bc10adee3fb05ff030a9344ef95282b093c6cb4fc4f80e45cdba844add2f95bb6a1c7ecb6ff7d251626df8492f7775259143e5044f073f3ad5e0adb9b7b44545adc4da092d572bc4de91df5c3f0605fcb39b40cff1e65215d88b0a8b885a25aeb3b8fce9d722d291627857545d8ec15b8fd76a5233d1c58b279160cf50b757ca94463601cad96d46d4979b26eac9ab759a215d95e6d7cc3ad516059e224afc0b108c9f357e0d82eb75677caf5da2e6df29e01c0d9c427e2bddc4903e93d524581fbcb8cbef318bd16151fbabe406032b34b2fb9eef4e94dad1e74a4e1596c78f51e05bcd4af73dc9e6eb5c0b79aaea51f832288e5ce6884a4ee7a03e9b595)
(br 117
(pk 9 25 0x116ea0a4f42db6ff8130ee2830fcda2ce2c2e08ed7754db15ae8f6e49bd10456995e37b32f599412e7d61badb54ac985b138293e5e65689961dd6655a1fd5329785eba68bd2318266653a4fc5e0d72ee552d37590e72fbc377ada9d585ef1691915c55d80de88a7bd655936a57bc78a5eceb271e65e8f0f9acf6a9540c3349ed80f6d84572ea7a67c9a528f5ab8a4f3de6c0c8ac27f2a65255ef6dea4f5d81eb37589c8a3f025e969ed1ea3bc6d13bad47428b2974a4f49b30c9f0e82437ab857375e679db356f93c4ece599dd944eeb1dfc6a35d81e2f04a6e7a30a8de359b39c44e4f9ec176c2b8f5a85ecac23b14ea8e0a8b93e7b3291d53243e7a092ad948a8f51b698ab51d1c59414dd5aaaacd038ecc9e359ead4241811c2f1875b782171ffd857211037c9793c2fd995d7)
(br 109
(br 155
(pk 6 23 0x6f291433c27b5b995c41bbb598841b9b02fabde349c7dc9b0dae4fcf7aa19faad3dddc677a044fcef824deb9b737193d4741ddef360def8f)
(br 171
(pk 8 27 0x329b40b03b5cf6caffd4ce92452f2956bf7c3578d5421091ede89fd6af0176e1b25cba499b2d796c2124c2ffbedaaf7cdbe02c9b57a3ecc2bea8fde322b685e451f9eb5d2e4627a5ed4979b478ddf745adc36f9bb2aacd2e0643df24790d045af70d8bd559457b392e4233a792ef13fc4a32cbda8c7134d86d6e46504ca9e0ca0b4865dbcd137cb57605a6d6eaa3f2a89e1f32dc36bb4da5d664b15ec62deb24b8ac4755d4101de2eb2fde6eb6574de5439934ba1c465d8ada7dc0bc9426f1f7cc6eb2a0aced411c764f6d84cba2f4b829f2b34795e092565047eb6b98d9ce4326d3763b13eb5134b9fc2f4ba589f2526c19ec30dd642789ff1d9a5a5727eae5b884fe7b6d82a5c0c9bb7f29765e414baf3af92b01a7832c9371)
(pk 9 31 0x88f7e52289af55701d52af77f32ada75aa8fcf5ee36033d2d5b8285d5dcaa6e46cae5a6f71eabd8224dc4e993ed406c94b00fa4747bc37d2b55da6e751d21e578d3ee5a6da034b60d0439258fc87b3a3cbbb73a7de1145d6f9c838d6a57aaa3c366741e44cb5cab55703a2ccae25b81c1966822921375bd826ee0338bd006e2f7f93d2bfab1c52c5d7f970baf197afc72252bc87a1c0e5ab7c51123969a48747fe625c9fcd7558655819d36a9b9ac96992d8213d6bcd608fa3de64212fa557097d2b547cab06cc3be234912516ffd9a7224ed4a8ecf32d45d2abbc217f8dd319ecce9b89df5cda33b6d167af79efab209d736f575bdc6155d0e7702dee720c9a7114594bcc98be3c71b70c99c67ca3633bac9e7103a083beda3db75d41388e9728b3d6dbabdf82609ddd67f2d27b08bcce7e019193c9ac2135cbace2f7950aa076fed651b418cd3dbe5ff3ff574938bac425a55e2c09f71c40b65282aba4bdcb4ac49038fe4931eb2bfe4ae38ae5b62f754786c497b45bdd96ec15dd941b7d48e5a38fc9ba24c92557bb7125945e5d4abfe3f3fbadd64e2bb4f979b)))
(pk 9 33 0x3ad546db21b975669dff308875e335a2ccc6eec8bbb9acdc5248373703733375667f25a6e13eb2cd3def3d673881568371fe671e27c8b237bc6e866631bd553e258d8a74332f13e0dfad69b6223dc380a8dde303ed82990cc8c33ef670e40acb2b8417176422d3ef781d9d8e3397fc87f672d4f388b45e7b6bae0d8bc674b692a8f48c3b4a118fcef821e91867b32a5a9ffb70631c8def14a363302316b743a2e9b235c92a6089fbca567c0e5b993f06aee11978a52306dd4a52fbb74c7649439ddb6f7bc6452d69056360c3f5d85ecfa936d9dc0ef4eafe0ed6f89cce99be4339b26fdeb2db984102d0e5a1d89eaa933e59f2cde9259c2b06d9c0cf4ff7c8efb8d7282dcdecb72ac6c273f7cb3b1c275a9fd0e3fda04d9c741276c9db981c7e453faed662163a5826629ffacb5ef3d754a9eed2032b74a9582714d8480fa8c7bd725b3bde5bdcbdc9c76c717a54d245528ab7bc875a851de1397919ef54670992de750b158dec752bdefe3d9e332c14ab1cc522a94d22a2132386eec0c25108bc0fd536c3945dc788dd64519a4959ab93397ce9556e62b0d914bff258736ca7f97)))))
(br 171
(br 111
(br 155
(pk 9 35 0x6709d979f12b69cf8ae069504e036c88e7aad85b15ba57fcf9fbe9dc4f991239fe5b832659e26b3150b390e6f749e9413dc571c9363397327cc4f106a1251540d9f86216ce463d211e6a110acb74fdc90cbd8f667313d1e50ea11a2299f28a0b39ed489967d653150b3ad32aae495093834ee32b8cc51ee481ed2e33eb39e84a0c671beb2d6194b6df9d3cb1e7b6d2339976d65ab6b0cd6213fcb4a4d2652ed9efd663f0b68f3d0cb1ea961c54a98e2da23190481d95469b7559a695985b14f658542fa068635baa784613b386c9e7b65036123de91e4a16cca3a128d01b0acd5b3d310eba434f1504d216d1fd48ffa3a5c50c03ea6202777d128690c76ab42c60fd8d54a3a8768de111a7cc1dab9dcc4726b138509ca655432afd14cac6dedca1bf0477b521e54366d06230b472d61d79851ec8f67051092b835ed530323d9c37fd859371a0303d1f920776a6d3c0aab9e8cff411c188c96627d6b26c5b36c35c4db3906d092836e6fcd9c9662d3aa1118ec927164be828e50b3235bcc7262b86ca873125ba44a33cbd7)
(br 139
(br 64
(pk 9 35 0x5a9d52ea3b3506db33bad548a3b31b910303ca6eacc6e7c91a396b9aaa87d2e113d59608f4c62113d1ff9aa5dd373f71ab65ae3b6c13b13fd8e341a7e339d9b727e9483fcde1ab1c7f8d4dbab64fd3587c16fa4db54daa63931eb63b74cc932c172db7ae51c08e9813c9b602d25b80da759613e896b2674ed4976ac67d91858a64c1e6a15924a465d66722a6da3ee0841b8868ff5981d65bdcf5ae3174ed31ab63b06abadb0d01174cfd12e0d9366a5a4513aab656a531e8d5d9c835a4bc628c87c6f74c42f731b9f56c721d034bb5dd21d83c673f3486b6c7972ddc63ad3ebd31def7189cfa7e07195a9a65413bb8be3cb57c85faeeb22948c99151cff16e5b81c92b407c8e3b4d8f20a17f46f2f62f2296af45bef21a8ffdb2d4acab672dda4c98f1f4fcbaad8f2b0dc364c5e1136f353fc3a15ebb9675c906777f)
(br 220
(pk 8 33 0x550bdeca40415690e51298a8de0adbb1386ee393a65ab16b0e556114dc3e1d09ce8bcec3b178d0352729d2edf76c2efd0e853e86547657b7f3d091775213811de3d9c3eb39799d0547b1cfe361f5ed9c67b710831ddb6bb0d99cf453ab7014781cb8aa975a3bb39eb5c0595ee1f0ea3d8c1bd68b4be5422b3b96e6c3d851780c15f594b48a03673792a2f630be3c8f0233bfb4835471ec6435cf9780e6d1e5297c90f6d5eeb70d33835b6da39016c4bc7aa41a1166a9564d4722adca638c33fd60ac322a4118f4c04fb94288c7eb1ffe3fed5921b08bf92a439786fac3a33fe675a9fc5d5122990cd5fd9c28c899cd5b353f8445e85b26abbe4156e19ca0c459747f5)
(br 103
(pk 7 22 0x166947aa5eabb055b0e9ac911f86b3d56dec93f42f0bc9265b7fdec3a6b2447e37c62c604155cbc28f7d61786f838d2ab2a3d8106a257035bea1fadb03db434c695011794da75462163bd9b6aec2e59d3c922992ac78f6c92d7f)
(br 233
(pk 8 29 0x19c7f66bf47e871bfa80e00eff439eaa74a2e9e7c23acb56d8547d4bd8eb8c3a87fa8e314e9e9ad5b289209dcc53af59a654c63fa545e073187ec3608ec7964994db1472f5318911f5d9b65e19decde14ea2f3ad0d987159bfb252a63611dfbe391bd2e1be7aca48ac30acd8a38c7a4d6c734fd6d863d25ec15055b1e5618eca0bfb2768c99b59a491cbbe4dbf9c75c13c5585ec723f1da1c7bc7695d57aa758f)
(pk 9 23 0x6719e6cf633ec816378ec423283c93ebfc7b858cead2cde2314d9fd8448ad6483984ef8e2bd42abd6d823d811edb25a9ee842fb714c9e85b1d2eb405a2884bb5be9b7cb6566217a1c86e1ea3d3c56a0733add662dabb29147f1a855487b2b6d9685f948a36abd9d2a665bd1ec682bab6046732bdb9677178fdb61befe639ee5ea40cb6c32cc6af6717851b5e8c9ac42ab8bc9e3be146434e2bfc42fe5d8cb09bf668a6b70155c9e78ad52a196a310e174dcb7d4ea026b73f5bf9ea073db5dfcc97a03c713eecc7630ca995b73e7a113d978ebee456cb8a1ab09deae193789e11d49c98e648d1c8bc065c093ac767f82bce841639746afe5793add865867a6d9711b20d85d6453d3d86ad11093d966cfa973240e0c765ded18a79085ed2a24428cecebad57639eb5c675233b6bb8aa48c25efad23f8fe927a698f)))))
(br 67
(br 181
(pk 9 30 0x8592644ada6059eec4e2da9be988ab755936209572afce80651cbb255c31eacf66194a23c99e9a3c4a52d842ce8ce7604babd031d99d38b44468f75b96aa1955212f1de1b4baccf452db145f83b34db0bf868f3fc8aeb6c8b7cbc8567ae18ac4ab3d79d1dca8922b7598f14e9baad01eec6dafca74951b7705b076ce2b92eb423624d9145423a123eecc621055956eb7dd6bb42ca1215980d42af19d922b9c485d6cb7a9b25a38bc50f0540c335c5efd0231ad72f33a770dbe9fedb04774cd9489918bd0a758d1e17e396fb2ca96e5a8793977aed3662acd8e7726de81615adc927ad175914c6a15d88d8e5a1a95649e4b7623d3b16acd31274f82f67751ef928f314e21b551ff4d66973d52114065e59ce2ba6ff5d8436a2b95b190cdc605b963b1f80f24065eb50f9c9b21b33853ab49f0fd087aa38fce577d65ab296a5e9734e06e26493e43c9c67777f)
(br 133
(pk 9 25 0x1ae73ec54f86fbf04726596e2115bac8bcfadf0ed24ae6879cf9caedee64f727ddc314426592c770c9f4a9937e5a24bb9e433a7da47d11dae0ad92d5860dfbf9b3e9eb5e3c0d13ec583cfaaac36b833b5d0f5ceaa869acb9a1113a54de7935f24378574d36178a6c5df0eb6efc3e2d835766231697489be2af5cfab01d865731d382df4c0b6ef98ac4ff5861d3bac9211efc28f3e2b9cf9c9d35d216f7a8c574cf5483a38b1156b41d3b650198ec96f95c4f334cb7624a91d436dd3624c0b688cf76d93c49ed219a1d6575db3af72e31d9a47919cbd2a18615d297156b74f98fd45a0d3c59c6f2a52e0716a7db2c5cb2ed25142575bef472cc86428c4794f966caba64e33adc55ecd0a45668ca1653623ca6cfb6f9dd8228edd6ac11a9d3ca652ad2414d14bcaa875569e229a59d3edf96e32767dc9064ab7d27d9c36d906d882418ba72db1ea177e80f943a70f857734a6ec4faec15b6a30db2b256e5a2f048c7ad080c34a5d69b7a189ef3492d3a0a27cf243c32bac927124ee27e5ed)
(br 151
(pk 8 27 0xc5278c72f34ebd65230ead3296e484fe9b28693895c7f2dc463ccb90b1bcbfbd0d47f1179d139fe9ba3d9cc363427a1a9dcfe06432782456073be927879e2b8c4ae14cee493d3fad7116a849d22173db087ad03924fe3e09d9cc843ecd633242f6491aef6d992f4842fe5833d5c8767363bb252e7f22992495990de807962783324ac62311d03c643e9b1c98c633cbad9c3d390ae433c4c49118b883782b2624e5e9f)
(br 169
(pk 7 22 0x33abce24f8ce722f518a6a966acc6c2577a55433693e5589f2f21ba68f270e1f4217991dd2a022f64add1f2e1085e32c4ab049243a27de87c1864626965391237603a174a3db47a865e6f2b70e81ea35bec7228cb04457d30d1e4301bd348e1e4faac711c93c020cf5241bdfea031c59d3d9b)
(br 233
(pk 6 26 0x3a1f31f733a1d2ae977d53a070cd1a8f3790db4fe1891ab6e96dfa491282979751441afe251e487acd2558ba75cc4df5da6d7eb3)
(pk 9 31 0x74052e7216ece210396eb4b3557454793957b35f937e982e9193aceb62289d9d19c18211a62335df126eabf7fd0b0315bd02382b8e4ffe1bbebf64b960613b14eeeaba13f4d66acd24db047ea294f81c1fa9022943ccd5895bfa3399008bc4ed6449bf18b6681a85fc43bbe7c15d9adc927879cfbc4e7dac8f2bc9df9b166ae6ad9ea82e9a1c572cc2874c57eb7279e3b4daeff48d24fb88fe3c929f594e22493e0738bc5c5068ad0c6d74f506692e315b95510db6cdb7f1fc68ecdaff08c9402257a5082d1eba04f574a86a69049257456e92906574f45d9529175e3df284851e1157465adf28494a1430564e28a50eec271da55925df53d2850d5cf3a711e256e1e7fbab5d7347f22d08e56faed9c7c15cb3c9755fba55b7d12b845038c86597959f3e7aeff4d6faec85a8d8eaa7a230ae63d6ca6972efa9c86f063f9287c45b347ae2dbee16f669240c767a090386495c9cfe5730fa7c315d35731bc46573627bcffd08c29425abcad2493e4318bf89363bbe13d733d2f295051daa755b7489be32c11dee05809cbd9137dd3505b5d27a2b8fe49ea2eb88b5a47fe6a6d6f87f579e271522e857253287eec69bf017bf6691))))))
(br 91
(pk 9 28 0xb7cbbdff14d9bf92aeefa064f3dc7cf7257597584b674bb4435d9218eec63d091b33db481cd999a33b266f27af6fe2570ff669e55e28cf947f1a9b23fd9b5cea42104f4180d664a3bece7a9f1dcf5a5b6570d479633ff6e27c059dcf6b3754aca91d67cf5cb36b3cc94c679ece1578b0d661f7489486c6247cddf5d169a3e6257109561f2181b6796cbf16cb33d16dbe4f3190c3ebc89e49924ca391fe0906691ad32c47297595b05966bff7748ffb42b1a8fe34bfca2f3c54b2570ab98c5ef985942974693beba2ee136dfc1bca2e8d329cb659d3bdc963e25b2928c9397d77d8e64d735860a255f8b66d0f9750c2f29f038164533a1a824af17952216c8cf84c2b45e50cefbbb28b494c92d38ace21128b62d95d7ab8ba051f4b86ba64b12d4bdc3fa9b7c1fca5bb492e7a1a0a1f71764b5aee2035fbfecaeb2d6c8ceb7c07b2eb0daa954856e5a6d6955954ee7624aae1ab3a3da5c6686a55da74500eae22b2349140c95c4823c855927a627cf27fed5d3be3c8cb087a481823eba78ce4572cb4e9979a4b7efd6e1a86c5583554880eb72ae0dd7ee02c92bf21eeb27b648a21fe62d81aa789f4924c216c96faabdbd15)
(br 35
(br 181
(pk 9 27 0x5b120f5bdd95b6ae7b79821ab856df038d3668941df32d77816b5657f19cb442b3ab977aac7f5224588724a5bd9a039d80b59be6af2a99d9465ff4dc7ea33bb96d66fb7602dd9d5f8a2dc84a0d994bcd6693ef10acd25bd5c0e972d2eecd0f885c42bcb7a62573c566b8ad10d43ebb2dd3e711283484bb07a10569f7a49018c7d435c54b80decb77f0d81c0f7580de92eee24897e8a5d33f32a160607319fce2c48f6555690a55f66190bc95d4f43ed73902b929e8f2da9b8bca08b61cdfa5ca3f50e469e2520d248a9d5ee9bafc0c2a3c9dcc8af74f5c39137dae87957621f6715e10566634ddd43ef3a2bc2442b34ccbbb7140e05d0939d041eb02c0757824ce9c5fc6772d9c5996d703a5e16b7d66b8a1a8e27b063df3a4902aabadf2bdc56738924c999621aa665d992ac9523b81f2c5f8bd66a312b5cc6095bece957140c6c5bb3e519d6e4923087f594941b36916ece3dbf9c56a1b0311b2b9607a1334128afb31ead63fd1d8bdae6bca941bf1ec079484e2799699d7e3b1e5afd6655228366eb6911)
(br 220
(br 133
(pk 7 26 0xc4425133a859c43506aaeb4ab444f838ceee3b086d475b3bff768f0d9767b7a2ed9dff6880f6aea1ba1048fd50b25d59ad9ce22169d1a0392455834f16ebb509c40cabfabf4a80e5e1b752deaf947a65da11c7af6a4b73d8bcd11c8bd76ceca4f692edd605b26b7d2a712910b29dcbb7a69f7)
(pk 9 28 0x1d6cc4a63d09427a35b45a9125fa4d649d3fb9827539285686aeb59a8d1e7af721e9b9ac2248f7c787a48b77f4bba9a4f65acab502dc5279256fb0f9862beb3804c7efbd79807977f16908358f348f48cc20c7b3ab3869c8f6a9e9c64d4b605db9df19b4218ed57625caaf06a77c86ae3fe7a3d528f0d9a58dc5f7ea9abdb6027f4bba9552e55a8c92151e1b033d14bc56e652113e8227ce408e723491ab623cffe6425da9ff852fe5d3ed5967f90f1927c1c91597115ea086d42216527cfad6712502ba486da8f03bfeb73fd6aae0d8927feed85e67f9223c98d5e55dc461f37884632d410af5059c9eabb29ace24aba2e99cd2ab8e4ebdf1a13eaf519fc64f4044f928afb7c3cb89d23636a4897281468abdb96829c44ab7e8433d0b286c04f0f309c9e20715ea4929e0d7501e521ae63e5a99c85bd21b0884a36ac3519edd1e0decec2725b88418ce57d515e4f058b4e5b4910baceb27df6dcab840bff84227fadc52181ad4b8c1c9ec2f119ce5b5b946713f08d9a2215b9fd95c519c1c2f321a843921ba1d7))
(br 64
(pk 9 27 0x232df5982d77b6d2e17a98a7f423ef82b811d6a3059dddf6daef29ae32dd735912966c2910bc2f7d2b017ff11a5c1516d6a5bfe65aefed0c8bac57181ea30159bad41ea0f4adb55e391dc685b47ad58c05b092406ccb24abd1e1cad75b5611a5df4fe773a6556b425b81924f4ef22d4180b1cbd77c05cba3dd6f11e8420fdcce21b1c695c7f47b32e583e4a078049ece50b68ae7d16c07e4afc33d42a0af4c95109dd886bb510f674781b86a3991c0e5c0f3bbadfd66accc90cec43d671a6d970a8cae3fa01393271c1bfea98efb1609fc72c77725df65433cbd7068aa5d1e436381ec92eab655fd3d1e41abf89457f14d795076fdcf9856e420af580ba93c95eb987a675202b3368cedaafd71ed675b07dae9135c658d75a2d8571e27857afe655ea8672488eadb257eea7236e12570b59e842f193fa3c0cceb3e7cab9de4426b8e4a5ab176a436826d5d8a87a04d580ccef68f78bdcfa7feb11)
(br 233
(pk 8 30 0x3afadec20bfeaaadfd128a76ec72ca7f6b9c5c527aaeb340517a3d95659fe3f3893c544ad74921871215049e388a8315b4f10d09ae0f92a4439b30f6f1508fd57c221e5d8ab496aa098a694799d5453aeb59a48a85cf84ae24f59ad36d8e518fa5c5e433d3897662b6922c2923f34a3d8c05aedd643c927878d7c2eb74eae21ee23913e8231463f4a57210104958d66d76742f3d61431899f9f35f04393f30832ab4919ff1a7adc52d018852471a1368f842f4497f00e3f849159f5)
(br 77
(pk 8 30 0xc97b665830569704bdbacc6f4b7652333a06a467e17984fd94ceb8aeb5dee598d0f03fff04743974c6079e9fc5edb8566ebea12aacad5d2238694cee7f3d74c4df73411f963f1c8ef1782392e17bacd7599159d5d1e1912b88c7d70285fafb4c677329c80afcfb1e31b89aefe74b292847cfbdd6811ab98e55b0d6d3ef9abc32cee0e447788f80fcf8323fdf7b8f102abbad66ce758767a0711ceee7c91388f6aed71510f714353ff665a55dc52accf950b7580e9e7b2cde1e635bebb216bf4a8fcb41f3bb3b6c3a6df4c5ef71efa8eef46797479952e56c7dae7b10b1c122f045e8cd7f5783e533d108a6238aa9)
(pk 8 26 0x11abcc2f472787a825581cb452a096dbe29b7282b7c0b2bc18bb668425b420ad69e1eb7c4ae68bd956f3abbdcb605a827fedc25a103acd1ed4377a57149cdf33d056c3c32c35031e7ffb703a85882fc2a3ab6215048677348e5eeb70303ea8c657f58ea736623ba8c3dee3bcb96c0b54eb61e3956cab15f42750606b275cc0b54eb61e3950895edc76a08d24df315f81d66acdd7572ae3fa914d54bacc3665612330831aba103709910f10fc2525b96b45ebad667b16d095b2367d7176eb0f9dd46ce7b1731d9561aaa99d279481c677a55c845131a115))))))
(br 43
(br 181
(pk 8 23 0x2f2a831e83915d66db485669b32cdb25b2a28f50beec337e5b914cea49533bfc32ee2cc19eb1c9537bb55d658ac7e2f1373b1a4ad9a075beb519c2b5467b32d1b26544f31d92834b3acc46215538ddfb8772e0d64bd19c18ff64f4fd019d4659c12dabd2d4bcffa90d842b51930c03925767bb19fa621eac73c453a2759ae5bfc3f096ec7c33bfc422fbf19d6852cf2e777f)
(pk 9 29 0x75bb1a5bab9ecd624cf755fa84277f3ad95e21a44f3bf2795bb32cc4ef3126239d609b342f4ab44140b5be2172d0cce59ad2cda49e3fabcb79736cd3ee052505efe5a975f90eaea5f566f341ae2108b633d08cef706798f23b74d6e7134f486710928394822b04ffc49968bb423d8acb5b53c22b3ba5eedad104b2610456bb3acaeedc257a18614104fe05a411fc6be65a89372dbc428897e8b67fd0cb7c5d0a4e219b5ec3519af702c05b3a2727d508ab547dd86aaab73d42ce2788f50d77919c944ef72d02b20e7fda4216cb96d6e2b27832ec427a06272dab8f966349cbfe19624cf6b772d86a1cbfe15baecc0239b70ad3db6ec69736cd0bb67faea4511bff423b8bdf5b45b0c85b3cad44b81d560c74c1b686bebd0e439ea1f43114e9dbe2ae849cfa175fe46695aa5cb341b8b18858fc6d2e3edb84fd6697bc86a4f2d33a06a0bf4eb2f453b9cdbf675a9f63c67065096fdb974af75d53a9ed6fbd02ba9bca915))
(pk 9 25 0xb66b830f9fc04f63b03a5cd74900e83b293ed7670cf845e1ab9f062175817e6b34ffbcc0f75b68694f1c0fd18d87f1f10b96691786d14524531927a80c12079b966cbbc4c2318955b587b2b8ced661315aeb6601cfa23c233d529a5cf60177f374d7e3158acd3087292799864f9ddb75cc22c3eab481bcd49359fed76712b6d6686aab2059a4674510bf8accfe6bf31665a8d54ceacd5be79f3e186ab34824351083185bcb292566b18fe186cf66329b6ce06297f4907c8dd3313180dbc88449d701d9a5a88a55bfe52ce956530c4524cb856ab3545a9733b6610df89235d9a6e2572c3d8ec2212925efabc14c196ce97551c816023e2507d8d5e1b75acc8785bbb009572486957522802ce4a0612bb9d5fc56eec28ba0edd8398e1f598699c3a772dd49f07c958c3159ae98b0f31f3a5d6327c787dd9a5b6b3f8df18fcd257365d3068f90d08671e6ceffad4aa8c3568aac8ce0e01d9ced952542452df1b32d51cfd0b127068ec4503a852ac972c7f762293ba82b3da2945b6c71fa163bd88ce654975558ce9168cc77531414345f2e60b96ead721e362d2aea9a42affed7038315)))))))
(br 117
(br 146
(pk 9 33 0xaf375fbc6e7828452a78faa2c5a8aca02f0d5c790cb3d010d38a2dbeb2624cce956e7acd5dcdd849e5e5ff15b2ba9af9f2544e9b825948ae5bc65ab55961a0aea7f9ba4fef8673a8502bfc76beaab0c64676b5fa545ee68086ee79c9d44e787c78be7a9102d9cb09572759a7b15bc4aa65f1b88e7d6fb6ad4449eb36d865a3c3473f9bdf1e4ba7879e238a454995d69b78c8bee2ec8a9b2acdd04d07cc552add97766021a7109bd52edde13ae52ab748a2710af8ec5b1ef3a10f7ad9694ea0f7d7fe7fbdc68fdb60dddc7b719471ffd3dcbc1bcb3df68cef73932da804ff3b2e9f565bac7834cef1bbecd5cb2d0c9fb8643db62e8f2f48a8f0f29f19c8c1bd42f1f8aed5b5f66ec6037a13eaf8f2ef89e6e2117910c787bf2efb88beb4c113906e213d869e20938b5842bb75b746b09e8d853c4509e8577e6309c9e2a113e514b2bccd68f61559bd7328cecb76451ff2a5a8f79b05619f5e8ce7acae99ba16d61df90e3f6c99d563fc64eca5753a6ce33825e9a5ba33ae3c872702753d74c7653b467799c54a2750aa974ff1d8d13)
(br 96
(pk 7 20 0x3ada3d56f81cf6aace711090f158eb460c3bf71f26185b3797bad5779c4878acf6b48a116ae33ae8ad545e30d7ebb3dbce6cbb6e9e33d9381bb60ac9ba89c5f4a78d925a2d0fb3bfe799785f4617fb9ff7588456c2a33c6dd4d95752677b9d7778c637ea75528323)
(br 91
(br 151
(pk 5 21 0x1434125584110816710d51645ab8bff4fa4655cbc2b1793c19ff9518f0b45e68f55)
(pk 9 38 0x23c0380f93108168f3f8d7540d5f73cc6f43fb389893a08f419c8f5142bf97d6d02d93e32bbd76a3f9670d435b4467b7141366557a30c0e211ecd2210d2d04aec161043fc6f58632dac982956a33d8259cf7642d1fd3ecfd605707161acf7e88cc67f05608bc12ead93a9c869dc675a15a9ffa54b3338d67ffadb048b7ad935d86a2fdc0ea6eff9ac57750b6f76d0560a5434f5148b3fe427abb695d2a525ae3573745508d5db26739fee55c5b6d4791455cffa868659ac7237019e86a1d64c121a0feabab18f4bd2a07228264fc7846d231ad05a5156951e067f8d16347b26558248a7b690393c7e951558d68c8c69f2f82bceb64ce52910ac1799cf4aca426db7d0388c694586a0a52633ff66db547d07ee19cf412137db3eb19cefb2559519d14657f927db2c9824ab4599352135b57377be00f4a262f1cdaa670ddd49e347e232a8305f33e82b6cdb3da5396ff192a8d1eb49b71e3d08a548c7bd4aab48a1c9eb38f8058322bfe7a05178f2bb0dd924898c4f8f865d52a8821a529c8b7be9514687b39ba338acb765a2f327e1))
(pk 8 34 0x3e9f40437375b2f6ece3d65a212784ae4e1a87bfd3d0dcb5ee0588c9e8b27fed04f13ef51cf5b6595df233b7413bd4a96e4c6745038f52a05b65f2ea078fb30f80eeb52002f5ee7147f59efe86e6e9496be4f10d44ec9926166f52bf4a56a122d04aaf145a14ab6fbc60f7acbc8e5c5671081c1bb27c695358bc910f8ce121ca908c4f1e55d14bbf33e8aea8467a09710d776175c6bdde11f51faedb2ed9d466b9789c0e0a4f3596915d684168993ff4044e1a9b8c9226b3e8bceb7ac99546a3c567f22fb9763e459092bd4158542f19ee942b7b83))))
(br 113
(br 96
(br 84
(pk 8 25 0x3fd97b2fe71ea774a84d5633f8d8e03d5069de768fa66aeae63b69ff0a95931936e94d56dff936424532f9d30a6219cbfd34af53fa78149416eef146c89d4ce63f7ca623983658c8bb8bf6adc471c989577db9b4264e05b25f4d2aa57513978a44f750ab0d95c0e1861bbccbe07b7dae2788d7786ee925b5d65b155129c5577b19d2e07586029508ad554371392d6e38a9ec713b64c5d32355c4f256b)
(br 70
(pk 7 24 0x1996f6b75be6eb96db2110155c2f270e89ed661aa0f92b3b047be587b787afc373c44e253756fadc5e57aaee5b0af8c2eff96705cd9555bfe33226ee8867054f2eedc966e95eb7d9960dc0b6557ea5dc2c675d848a3a7a5cf6b74504b1b090dd0b71)
(pk 9 33 0x19c7b5be0ad9374e24505cc7b73c74a33ddeaf29419922f7d0338acebbdff0d9ac0e6447baa095291453716c82a78f63db4577919914aadc0d4a2d8bc96e5b8b6116106fb75e413761b0330a788cbb7b229f26e88c9ec2af3265bff20ea78444619ded0b38dabe86cd906ab9863d86c0c467cf8e97a8ea964f6129914eedbe58bc8c2af38ace9e6445377993ff0d81aaeb7db274c6a017bb7bb347b0742c2fe58bcdb824966e915bc9f4c570d7e31a78dc5b99c7c9c0be95c76535dee59dcc266a7893665b96c6bf3a36b3b22439d1b65742de36caae13c1c410bda71aece0729817d90dd5778decf193857aad146b5ad294b6e3d956f90dd6ea53a7cb78d57aa2df6755d11a761d6e3b310d9d7978214f535ca8ab13f0b2b98515a2f192b6eabbc4541dcc36d4ac844f16714eb24559b277b1db4d5825936faaebbc0d0b7c830c5ceeedcbb2ad9962304b6b790c35be8581b6b64126eabc57a28778f7ff5b8250b3b81b4e5c657d53ada9552c30db25f6b819776ee214a5b6f96a597)))
(br 114
(pk 9 31 0x1667f27d2ea097903fb5df12bab049ba11459a759fc8cd42c097ff443525c106dcd64f94c3564c668c6e8262327c3eff86ac23225d9025bb8a53f18b35b540c169a7556e94eccab00fc97945dbe59917b21ff45e33565599151845baab767c8251404f8a67577baafd6f956a3530680bd1d987cdab33b87c4aead7784d5b083f27fd56eedc5a227d3fafdd5845472e196d6e4cab9904ce845935da7c4b4692d9bca91cab7987434a6770fb8a7fa6ec98cd08aef5be3538bb261f1826126c82514b706af3fe43ddacdc52cfaa6e2f32e55066bdbe24cd1c9b64b4126c817b3e497104c8bac95685bc66eaef2bcebc5229ec226cb4ef11baea0909dec8a36013f8bcbed10bc29b3760ab30f5a0b0e73469fe7529da321a85aa602bb5fc59c5f18dabe0abb84ca20afa1a9fd9ab4476bb1b1469b82a5eea0a367f43893374b5a3840c1be5c0cee5a17df874d61f1bced190706a7d0517afc2f1aa981adf29038de4f89303cf75468e104e1cb49707290305b7b13848953c1f59aed371ec5357eb9ba3d8384d7eea7fb5)
(br 186
(pk 7 19 0x44abf27ceb914ea3617827f2532ed90cfd0bf5769ae13621b85e76178d94cc824f956459b84c3a096cb96eb8464b9754364e22bf8a6c777186d4379308df4142ec0d50df8cc3d47c72da3543727c12c903915e315)
(pk 9 29 0x157256edb171b8b265c2ff19556824363db245eaf51d54dc0eea8f229c413230c6a9ad2aea0d165d9734b93c3ba5d7ec7ef84c6b16dcb648bc9617939fcec124594a3c4fc2971b08b3dd52d64ba81a3fbe2d4507b97efdbe0713e4203094392f6a55aba94336ec5459d509a3cfeb55db96051b6482cdb1bffcf925d146c4a322307dbc86e4f96a786a57aacba593048857627838b63c4ec2f187b64d3c1ec8f610bfaffb59f5ff078176c8b1b3c65e3e53e8b51b0f4c4be5917823dbe80ff278c2ea560b97ae1b976291b4f04726a825b2ea015df8a4bfd2d709fc4ea308cf9ab6e07f8bb278c256ed0b5ff116bf2fa74c82f18ffb682b25e7d139dcd5b3a74b88b41c044f9525f649f3f8a76a2d6ae4e88976cbe7bec955964d6670c1dae1a9161285ad51ef1b44b5e93c74ac20265c84ffdb95e272d76bc4b701fa5b5a25be488ce2f8dd48a13cfe7752cbbeb089dc53561e56eb5519fc757f9714c9cefb4ef9ffb7098fe5eeaf1ed877b70bcfe7797138849ebbcdce897db41055cbf7df44ec26744ad1955a11e4c4f72c0eb50868cab92f188dd6ec3aa2cba3c3513b0bc7b25a848a52e36086dde34a8456a4fba86c12d906dd))))
(br 109
(br 133
(pk 9 25 0x1941bc5b4bae98644fe988a39f91f96f501eb80f6c6d62d5177e50758419f27e43cb5a2141de789e4955ca665c2af14c6e27aafd646ddb6102a99e81e3f7718bd61156fb6ec496dbf0904cfcd4aaabc6bf03da27f8163978464961ba55d368afdb5e31b389f2b5d60524ebda81bcdfb96e2286d6fd4f4f706db73c670dda713b834672832ce1b4f06f1d2aaa4f8987eea421093cb7e98e20598f577b93db60a27b10929964231e796ff4c9b43ed0627bdc5627dc62ce19265fdd80bb5dc49951565bed24b9ec70d93e5155278ecf44e5c532df071e4aaec9e11612286c957a6db3aa95652a4b28e36654522eef3fe0cc212eb2f3fcee6d1ecb577a2d6eebaa670c32f3698bdbcaec28d12f6d7bb2e48ce067a4f1d92dd6bb5f92a5ec94f80c6e038f69)
(br 93
(pk 7 31 0x3ac1b3b64cb4eb6e77056926decf17c8d3d32ec4cbb3d3dcb8117afe34e774b98f29f24a92eed140991928ef6acab7c42c978dee11bd79d1919a2508cbcb71b4599557f2349d847931e888d5850d4b7aa108be3cf67f3aed40aee7b9fd95d5925ab50886cb9860da162f459a53cf775229ea3c6e7cad52eb7c5e45586e2faba5c97b7e6c25894adb794caaf0396fa783)
(br 183
(pk 9 30 0x5784d4159856b44ab7c923fe3365dfc03a7f593c76a2acdad44ae98fc14feb70486c23e1e12a93656b5ab8261b126630383f88e6309927adabc6453483e46f118e5a56b57700e9e12d6a695557bcc0b3e5369225610f8fcac461b830f91bb53f9a4f40d6e48e2ee5d95cc20c78a79142ebc48c4a0ef0e3b9674d6846044ee1ffa6b53c089e0e179d9143b81b713c184784f921491e25ac769126ae4b03a238dd3794233484cee8b0d9e8f6af58f4fe061a9a4eeb345b6cf18f1a32e159d44edc06354580c242b1b79d2d2cda4955791411899a7ac45ca9a5dc10cb88f280c879721e3c46c9cd9664dcb8ec1c970b91e231bfb82602578932dedf0c76f762f037141dd27ac84d667993c0cdd3181973be123acddeb8fe1b8db4795f2edd72d86a24c0376f90f8ffdd8f692b3b778784fbb0169166239289b0c32fefe115e5ffca83570d3cd9143f1bc0c76b7edc373baa96fb8c8977f53affc3e4504aaa2c9e97714139b611b2ed6ef903ca0aedcf476f908b263dcd892afeb047757c84cee6741725b8bf2c995e4f7343a8b0d4ac22092286d84456155cc6324b05c0e7b31ca253a87585e9f3ee7cc7893e61f2df5ccbd6f167)
(br 203
(pk 9 28 0x116117b9eeed1607298c8f5d51f804f747dbec705773c6824dbdd687bf34f12da0bc3c5be4b7f09824b4572e0d3d68b229e25b41bbc9e5dda8196f9287daecae292ea084dd6110fa2ca6334336ede37b884f48a8f04c8c1243885ff0133bad94b6dc252475c9725cda48bb496570824ba7bc6452d4d9a40c4a05adf07e563b43bab2d1736d3baffddc56543cb7c7fbb092b65c5daf2d1ca0a6daa6d3d69155a7c6127293ef1808fcb4d24624da954426734ad4b4b98036a671fb45b4f1348164bbd7baa9690f27c42564d9292e5bf9419e33384c1270c78f1d2e5bcd7508c7c87e532d51087b9706039b2fc464a0365694f579765d9dfdcd2bbcb7b7c0e3c613f79b0825beb40c21253c65a076a05b8acbcb60ed547e5ab7c878161104c96699b0d4f1a09ec125da9ad40c4d8ae83932ec6e1f6bb2936eb24a017878b9b8a498c917cd87c67493b9ecf467ea158322884f108c08163f27cb421b50dc121b5be1)
(br 213
(pk 9 26 0xb7c0d77ee095a9f292213e442f11253624d9892b576d2b959760dfce881a5ab758a4534b6f4ff1ec18659db633b2f53a94c087b85d52e5e63bb8eb8e072a09a549423159e8dd071ebf74cf19d3638ef7e951d48d574b96b140c4394cab5ab2652983914c2f423f70c8945e1f29b38cf1e922f2656d08f08957e7881a484cc219a659707c8d241fd701b10484d3c9725704f2b9d7548a33aa96be3228096a5c0dba4bb9f7bf4c598981c7e95c557be96d779fe770333aaeb32d010493da4951ba2ed5c4ad731adf2adde96e6c1d4baa914f51ec95f88cbf13348d25ef72a92eb49b2b3c5eeb59535c93d661069f30bc623753d648a6ced72d7b885d6eace2f12afd2a3c6d5a2f74ba39d049959bb7b8ef3d60732096887284667b31d6b49f0d5a2aa7bf2178288d2abf4bcd8271e1573667653d693e44fca9b06013b9ecf5d6bb7b8646a298639fca65648bdd59d84424b9cb2f638c327db60c5b1ef7759a48a7afeaf)
(pk 9 25 0x73ee93a67f02541b7f70ce7e8a02c1c2b7b2ed24e1882e285784130572eb7c16061b9790ada4ffa49ffe295423840b9de4bbcae55f9da04ea914bc86a6724841016375040dc5117e587ac96e977156956d4970490669ea5a9517fb8b4410176a2dc224f16ccff8acd27ab7c354584595bb0dd6a5af943c2d37482c84675a81de34590f2d11976176573db8a691086e5bfcb0b2e88056755972cc0b9b29afcee6ad764ba3c87824ad943b81ba88d65be4a60ac366035df94c354322b42f670bea9b784ee17eb83e166dec0b3d42c12f1915ff1780f54d38cf6f8ac498f597766da1cced028161ab094d7e775d8acfc5facc172a02c84532cc176a085777e0ae78fdb65967a5e3265c23a8bf2da9a51e651f32e8aa8125cd17a23338ec9b7f6534eaa6521f75787a67bb08ac895c7a8ae28f7c63b115a442f9eb))))))
(br 103
(br 114
(br 86
(pk 9 29 0x3fa493e927a506cceb2dd77db54669ceb3e755e2cfe568923d3fe881125562acc45418adf9118ca16645e746ed9a1a9a72acd7cb67ce5396ea892aa499cb64ae24b45375515f66559ed16334d3b296a8dff0d4d757127dc1d47916ff4ac8cd7c9d668c3f199b9e7441550cd02506ef2b9a3d24492afcfacef8b492021f4dc57bd5d4ac9a4d39e2e5b478f1b3463ee1a9ac49f33750f06a72dfca56449aaeda33487aefe29a24f90f5984d46b34927fb5c14af34e7bd05167b13e335468a7cf60978c08f61634f9457aaaad57b7c093d88cab141f77cd5db4c725a4dc09a4490f19b99eb23c1e47ed3afcc579cfd05acab9b766f46e5186eb35534e9b996deec904abeaebbcbbe587acd3d16b58ff1e1054172d9f2dd3c40449837e2e5713e1d065accd462327e912faa864fed7eac57f7caa2ae284175877e89f29d1ff69ec72631ac09b71e3440f62491242bd32e9fd1e47bd2d2f0b8578d613d1657ab243c43d688cf61ae1)
(pk 8 23 0x3afc6a321e93941db316bf9e1e6d6b04875a4e5131f8f37f5988c67e89eb31a9471e24c2c55d37eb13cbcab992ac4b7f7c86a6b8b11e24c2d4d94cafe62d75983996df1690b07c2613ef5bdcab279ac0f54a0b2acc4febbd85135991d94df45e61092cfacc2143a611f28f6b2633bee75bf8ab8f3af283e9e361fd1eb302dae5b6d89304db67f1ca1d1ee5b038936264dbaaab7d8411b775c9f35bd03))
(pk 8 38 0x358f5de3babd6ab93e5a75aac879d7f25055eef954849e78837ff06ca6340564aa23eb2bc9e21d10bca352b96c91732bdf2ff93e5b55ba2d7b5be47a4bc60718874361ad896f8d2a0724ba65110836531b6a5ae12288f5aacf68743e9535a6edb2494a345b1652839e22df19178a7f06c1bd6e23d9e3ebd90367b2308cbc7ed96106dc5167f03a3d2af734e4c5a3f1b7e808bc7e1b6a7b909e1e0db486e7bbbeaa1badf953fefe6b47b6de803c5e64bdf7299181c8adb3d85e7ab8fbe5586de342c5bb414ee7f13f54d2c36e06919b46e63ca85aa6147b5114cedf4ab956361782dc617f2c2fc9296a90bf71686da4fedbca1786c3578cf6d927b0b8a0764db554c36a0c7b0f60bb2da8d81c8ab73d09))
(br 118
(pk 8 20 0x2dde31f628aaabb381e523b88c56b280f3b16c2ddffa178d1bd2de32a9d90ec4ff77ca59533936b46395a495338bd9d1a43feb7a310ac1e7aef831686a17b4a168b057da6f2310659a494a49030f8f26763c370fcc80cb72864c68d8c2483fa507989e2178df74cce818e4b759b3a8d2ce24a32fcbacb5544a42eccce2d690d836cb367d8b0e52acaf1a6c4215d167895e350cea32db345bc6ce83feb7a2ceae0cfb2ebe3cc7e63f582c707ff58e34696cbc649128ed8394671f96816eb92320b247e516397d83547d632e3175458fc768f9513)
(br 96
(pk 2 2 0x5b88557)
(br 112
(pk 8 26 0xce268b254ee8798c05dd84dd4e29563b6fd04cc33ae0b11e4fa4add9e243c26ead219e8dfc4afd06c5e3c8c3aa11b2c6717b3a3ffd58e116d8bc63f592322ced933a3121970de6700f339bc4cce87c7908a98eefa974594e6c7d6719d1596bacbd16be2cd559342dff78db2717c90b212dcad88322db25794a8bf94d839242f18a59b39241adb8ce87fd18f519d4c3b90e3b67fa5f60b1c4cce82f677f1fc636e0cea3eff0fc228d93e5a1dca94b549557fd2ec6e4a9e47f060e59d894adb2dc725)
(pk 9 35 0xbc02fd4240eccb21e4f893388eb2c6dc8b9b9719249fe599d6c88353ad7615abd500f3f79d9ab7db20ac5991dd6514927882b0b2afcb265b8496efe09876fe099ff7f0ddf2c8a2c1a848fe5609d539015eb27e6441cf96903018de5b8c6cceb3f25f249f845b4572e3598dd4374acba6bf2f8e5a2f3a1adb835aa6f23a8d648ef0d412a342da2c8eb3132bd57bb3feb36df0562df2789a4b706d901a4b4e59957694592424d9d9af321e155a5d8fe0d871dea315b4eeb02a1bbe5cf03bacaf798ac8ad11a77f322f3580d913f06b4857833e89bacced5155a56877fab70dd462b179a74f54ee6d9c8b2fe95365f638c5a654133126c1b1c354a77f18aa7582b8e437bb77edcbcbe59d365af326e54e2a5251556fa26e8ad0b04872752574d9917fc128587227765d84d57cc391f8a813b23fe7ed908a1e78a5dcb0ce7f9b0d5cb758b2ae97f902c55eb2284de6b7cabcdb492f4a04ca9ff711b16e599bb2a85aabacb13fce29b128c99d21)))))))))
(br 126
(br 152
(pk 8 29 0xf4f609652cb0615c7a8c4947f7407ee0d4f884b5b28b388f435b45452eebdd1e6745f59ae6c0306ffd4bea84669c47e890687d42efb9e6b7d51c3a871f8459c9f06c5c32bda9b52d47ebc0625b3a3df4db7e6bb373e734391f0a9ad3dd58b927868bd4b9f5ab7338bad66eae931cfebe91ed286745c6ad57ca11cd4f0f99db54a8e0fb5fd47e651a6bfab479e8f66d1f5f397cf0f353cd35938b5e911bb4a0410b8672114384b21e9734676b0e63d4710f72043588f7cc74f7dd7)
(br 166
(pk 6 17 0xce9b897a5f5f96a95af652aa243e872d23226d455f6833bb4255559b51201aff74b42954ed1ed7)
(br 186
(pk 7 27 0x178ffe513db6025de57e5ee9cda1671f9c401ffbbab927acd16091f9c549b49e0b14e39ac4f214dbad9df2ead0eb710acb1fb058e6b38a851715a953727b26464f80baf221b514adfdd124da1c11897a7bd5)
(br 174
(pk 6 18 0xf721aad927a8d0b28e24676db711ad4b78f2af141533af80c0bbaeb0bd557655b04a2c743ae43a8bb648788d6a15a224ad)
(pk 9 24 0x9fddb92ad76a57b230085d0addf397b02e04777e5fdba9b92e76ca162828bf73524b92f157ff6da6d43b4b75f3587c3e9729cd278f945cf36d8c08f69668b14bfb0c2ed4dff4db99ac774a453d7afda1498c96dab73974d98b2ee66c63656bd7655a1f5cdaca6db90ace2d472c143a8e17888cfed1d956a5b6a55997c5214d78e19cf6ce8ed77122977db446f462846a8466bedfdd1e365375715849e4bea52ae2933a1d165e4e6cdaf279c47bb536b588bffd55f8ab576d59b65471e550bdc56ea544baa7c08f6eab945ba90f2ffb2add124fab48e3bec7395297df231a953c4db3ed75687478576af719f28a6df388115c9ca1d46f9c135f746d63878f0cbd1ea4cb49a8e55db085c54a896c9acbeab1ac8736e4f82477accf61795a2ce9f4816b2c4f5bb39d3121f0ad8f1e63b58c7471eeaeb9ff59820a24b96dacc92ceaa8b6ccd9c4d61cafa1c89b552bd0bf52dbcd126b7c09aba856197f1238a89b7ccf5f255f2a3d66b70bc628fd282f2b529ac3aa387d946fd7285cf6d3d59add7c083)))))
(br 151
(br 162
(pk 8 25 0x187e62f8d666ddd38a84a4ffebc3906963592592223897cb1952f1cc72c3d8c15ef80e3c4b23fbfd23d5dba595e6a4d470577d56d48f31c726f7998c4be95d2d554c25a7bcac77a73a4ac44e18cfba71dd31c937e64f77dcd2de3c8c3c9dff34788cbae5b5e0415370f11d42252485b1180c2ee697404c6654a798f59f9a671d99f03c56b702c3572dc3d659c54ad797d0e2a43a582354f3233195446538e3cf2da96f1fcf)
(pk 8 29 0x32b35518ccd9fb6ebe5af4489c142f9290c7cdbee823e315c3ce7851d31b38be2a493357a65876399abfeb724a8d8e463384343cdcdc3dacbef30e837e54b12e2e461ef998ce4390952cfe638918eef08e8463d10a844ff8de528ba16b72f9223fa58722a632a8fe221beef81eab89daf52b59c4fa7d7f192198e2489bbccaff9c44e53dd508ab9bed85f6719ce446630a0e9ace2923feca462ffdc71a08c78a3b2a8cf23ae58c8de196e7a94907f619ef8cea26299f3355f2dc12fe6ac779836610a496e565504c58171d728f3d118307b5578c86a513b9ef93266468ac7bcaa30f91aac819fc9bfdb506b28db6b36d0ccf97d0e630fb3856928f5a9fc08c60de7b5ba2e5be4c121d6724577ed88d8e9bad50e07be9ead))
(br 111
(br 227
(pk 8 21 0x463a623e533e0aa108945cfae86b1f7ec0acc1f05fef54783cedd503cb52d7ebd304fdb87f4fe2764cd3b177a73eed97e0f08fdcaa14fc390fbcd1f599482b6cabdabf12822a3a2e06fe508e409f7a45d6d80a842dab6bf3dfd8c255a38d3f9f2aefa39175adee8f0b6ad8954437674fdbc2062b7ba3c0f5f90d8e7a7f19dafb50dc1bfd14ed19f28facef629a4c3d0bb6c4bd4743f9e6fded894640f677ba6ec73f64633b587204392417ec07abe813a850ee58c99f60fedb79a370456602e5be4cf9779f07e73d23aed0b8d)
(br 213
(pk 8 23 0xea17ebada1fea3786a8f1b68fb66bf328ff27a5a83acfcd36ea9b437c32da7ec74d6ce1532b1850cb175b40f1e4c61f73435479976c2e6df56056df4822db3abeb82073fb0de2abbd3701db638cfd4adf56737a47bb3b2f3e735ac676306aca7b5535918c60b6a7a550b8d02e7adb02e35d5d31099d1ebf358cfa8e14346499667ff6255f8345b0cb580dfd8237ae4a23be6b9f31865bab74fd)
(br 31
(pk 9 34 0x39a0d194ae1e7be615d1c6119e768dc1b8e829fb0dfe892a3a1d8e7f6d30cb38ba932dd581fb836a743cd98a5b0eac6e964a8779895c8a59fd8e4f389a49042ba9372c3aea063c829e6a4abd9d6c0ddaf5e097cc1bed67c59a962a29bf0375fcf8278294ed0cb25f9b5e3e6df91f76a1c34143773e1706ba87cda17630371d7355432ce2e7c3ef90f3e60b81136dac2da603e6bf2f0e925287cd2c79050306e05667dbf0a8358c16c34649eb35f9782e1f897e63e0a524171e437c1d789eadf2bc4b610acda82a13ea7f9acca10a86fdf97ff2631d31e8df30c9398684cf8dc0ef9954f7eaae151f1e86e083a579e6a7a76a9ce87f4dd8e6933e3f89c2da2ebc86a1d0afb4139fc0f3490c68bc140d73b60d513ac955b3a8150834aa5e1550823397a8f3c867ff615cfef36b35e1c865563ca49d64e0dde9d36bdfc23b347f06eacd7d083703b309cd78350d51d586a372536b3ef94b39f0111acea303051e45e6b28f34175089708f4d91e4f52c32c9b15509d53ce6bfdf8dbe62471f1acf5b4c32c2b89fd59cd32715260a1512d9f0ffb47d66bf7c8e6f9acdd30ddcf85feb59)
(pk 9 26 0x19ff627508dc0427635fbe403af1c54811c7938a85cb33ea398c6e2b97e2a0b85d75667d0e25673192cd6e682e3e6d8ba67cbc5b979fbdc5d6707217ea5fd8605f960d08e1dc72fc5e2a00baae990cf80acc142dbdce4375fb58ce5d6bc7cdb295c8f2193f119fc4ec706e343e24a6fcc325ea106e4af933e96a45e08ed6d8724a17b6d53a9725f9a896cf896db0ea39d5acf3c713696062f35ea2196b64ccfafcfc6bd2c0e8df6fec13b3a782825a9f30550acc546afe4358ddf2047b1c8cedbb67a1b9b5af9a6d8fc2e0559496235c86a482e7dee0b86599f50ab64310f9849677519da452dbac0e735e6fe34d5052a85ceb7cbd21823b349c536672258cfb62319c6a0a6df34171b9e64b6b1a094047417756bc7cf878323712a8ea4dcd33e6bc7d8e35df9fb09c5769b4283ee6f3e35ae9b7f27981e32270574c3773e5d0bfd6b2e9))))
(br 165
(pk 2 2 0xdedb0d)
(br 166
(br 177
(pk 8 28 0x388643af88de82ed795685c50319f0971836abd4351adcfdb4ba8864677fa63382cabee33c39875e7b987be0c4375c79162b3630d507e8685b644ef70ffadea85d69308b9fdb81a9375849d6c29e5b9e8cecfbab5e8751a3d42b45861a04c917a8754aa467b7555861e5a4f8ef756bccf6a611ec5dabcab57c227fda94fd86ebcdd19facab06d096ec21255690691ad428af2fc542b9a56aa5526275081a3fba13adc9f45a949eee9a5467b0331412a121a3cb5fc2b0fd9cfe734bfdd5d9e686338d7585646a15a990681cea641427a8c6486ce5c6469b07c2ee974eec922eae3a535e49528a8d2ab7b89c673140c3ebf526db258cf74c2b4075b81bfe5)
(pk 8 20 0x73debdcb5af7edff2dc8c4a39e7ff73d2e90c7b66078b7740881f541822643b190373cfec221bd6dbbb7255b51fb35b5e6426b3011c5422647ed5cccba45730f3e6c15c944b35938bb09dea5afc9044be78137b662bfa4feeef58062e1eaa7a104b446c2f3a0af36251f2cd9308e5cd9c798858dde87f841b9dbba5bbf8223b0ef9e641bf4b3b1c14c67119cf50e3daa7fc76aac394fd89ed48c5f7bbaa6fbe36daca94e2a38ec6f7ed0e6b798be7f55dd1918d9e6d94fe865b8ff8f423414495cf28ae9cfd5cd84ca2e1ff587e22ce4f348ceb595dd38bbea10509))
(pk 8 27 0xbe35461369d08822f7431bc961f22f6eab4572eebaa3c154c9af06039b057e90645561b3867fa7cf26efc232552979e30be84a56a0677a5864065ecd4b50e465f748a4cee9bbcb9ea54b304ce3b5d83a932849437bdf551c439915a8e37aab58388452cc8ecf64f2d66a69218776c3d948ef06bd45a9ad56ff8450b7529674b27aa9e6563b08e95ee4308ccf42341a37b6c46145f034bf2d2f756e973d4a961b87c8c1bc6b38c7523a638bd75b6a4c140fdd161837f21dd41547c3941c8a452bb35a95a738a5885460bfa92bac4f947517b1dcf38a5e88ac67697b85debc55fc8ece22b5de17d2b042f063d8df2acc8c2f33d502cc15a0da3942151f6e17d0daf5bbdddd0d2908716461df1effb44fc3f5966ac48e151c9ac12ff88db2efba86bd))))))))
(br 171
(br 111
(br 133
(pk 7 26 0x74edd56d71bd6a33979b7d259a7e1f8b60a0c2bda2f2671a8929e70ded7e1df39358b22387db582ceb1cba691a514671f9d8daab771b60cda922c968fdd4baf45124c3cfb866ec2eb3e5)
(br 183
(pk 8 26 0xa235b893650fc5e0327d559af7cd92726f290ed221d446b3c8bc498f4b87c3a36c16afae4dd86ce124ff550dbfafdd3031a9b624854db2fb98224853fc49aa23586d734b3a2cdf74b932d957e8a1445f5704bdc9e7b5a8ffeb662ccbcec472ccb26534dd83febafc5ee9d5d66f5859f6c29ed1e7ac75f8ec6b15d2e241e6814d24f9e9d9a8ef5c75658a27e2f1e2461e4239143b411e27fa5897639bec318f545e67e7c6bf7c7c5a851bc1d6d9e9acf4c905d5ac325b9f17f52cd01b0857c938b62cc475da91fe70c1bdc51aa52670e8ff0aca752f36e2f249c2619b1563bddc79772e54e8f80de9dfd7630221e4fd7ec11d8e9c5253e9d586052b01b1443fdc0ae1d677b98d1ee71df6cf55e03b2cdb37862d733bac312637bdc7cab8e032331cbc17a7e525)
(br 103
(pk 6 19 0x1ceda4bf96db1895dce45479ad415bae8bace86af7144f73c956d7259aecd2cd176af95c31fcacd27926248ef2abd7306c924fb6c0dc56c93c352ac8ada3b7b8dc6bb5e10421bebbd)
(pk 9 31 0x9711ba8bdd621877b6ccab0ad82db1fbfed97588546777a0b61f02b5857460b6d392eeeeb2c941218fd146df949368ffe1b5c14e9b483282f901996b895c87bad9ceb0b626585b10915d28652d80cd63a6ffe9259e8ed8e2383b0eed73e05adc9611da2ff8a5b1648787cd6257095eef2b9e75a5b0866ee99246e599244625765712514257105d7c53647f2d6b28c95c5911920bad8e2f256da33486c0e7a0929218ef68ba93e7f9b76477902cee1b87cba2173e2558784292dceb66d2b5e9865966904b0c6e7aeb1752435714497b12634dd9ce559675559a8d61e112d8ed641bacd8c7f6c99e822599cc6ee0dcfea092abceb128fe9224d67ee2bf28ae16e92ce9764c6d1deb6fe3392fc92ef4537605b336e102bd862e13085c1094ec0a4635ad451358301f4914f4b403835392e5aee7562874857f75c73e548f50ce685bc23b30b1d76e2915d6e755748ec3b3d4323ab8db84972aed817ad5cb5ce0b66d5e50c353d9bc4f99c6f15b44ce80cabb3e08ce645925f1cb4761285b56da25ac719a2ef14c6ee2adecf9e718a3508d0d7f36738159da4dbcbdf0db6702cb8ffd44633e530b4967c531f7c5e3f0321b64f0f4f))))
(br 117
(pk 7 24 0x7357098acf67570b6bf739df090d4739c826ecab16ca29d14cae397b363d1b97626fdf0b61c8be6eae55c259437d70cb02f3382b2ebd5cabdd85e4610487ba8fc422b842b375228fd0ebb6e977e66578cebf961788c3369e31d61d9872d61b86591426e956db413413286ef93f8fdd56f9fe090527)
(br 105
(pk 7 23 0x5bcb81cb5665f739dc1b6dd51d9eacd0d457979559c4b81efe14672526c3f2f36e461374177e5dd6671ed988c18eeb703816f19499c4957bc4086df47bc6a36c8935bbac18a8b70a7f81b26f9118245e4e2911e501ba88cb50e6769)
(pk 9 27 0x16aaadd661fa2ca76d82bf872619b6704ad4b51b1fdec5b93cea979b124470486c46b522f98e44cc2aa3cc1741062bcdb2fae18768ae11c121325cfe451ff0b7487823abcb3d878180b216b8dd2bc87b3823cdd5d8edb248ac796882a2d6e1ce1972a91b353a4790ef0b38afa380c24eb6a315b4c7ab979574dbd9cb196d8edfc7f6d72c76235d80e5f5c375e1ef3a5e5f22179937546fbe5a88ace61972ed2f571ba36bf08e1b8188473947fdb59d95a49b030d8bca0dab2f58f3ca7b099e81dae319c8f623b96c8a24db867492f28f3d250472bc932dcfc972102c7cbce8161f6bb2b9cd5c4f5abab75be47236f139cce504041ab996719c2b09dde3228f6f6dc67758d8dd0736e8b0e97476ead0ece7769c3dd761108292516cae4fa82451100fff0da6e1311d5014b769cb59db4b7c23b3d551bc6e1ffb724b3a8de310b6418465bb3b484fb3a78fe59d188cf4d6c27e2dcc9e9cfae2f8f3c6d72d0561b50c92cb35ecc7231bcb52f07d14d221ca75b9c590927))))
(br 155
(br 151
(pk 7 25 0x6451f6c19e65d31411dcf2599f325f269ad93671cf397382dc85ba58542b98aceb4218b67724b676c9a15048748a7253c5c32c92b023854c8d85908969c78150a6f047a4336a5d85d8be11ded1374d998719de91e9bb18640673ef335192fba5727f8ec6f5523)
(pk 9 30 0x9b9947a2ebf3182874f40b2d1f85419d957257ade6d76c3b6196d9b9b5e815378b896d6f7018e8158c515559672270624db982babc7b6199f144c83273360a524f5d8ed84a73f8906761053f89b51dc190da2ec97561d3d748167f8ff6d2fba55c150c195cc4ad53735a2ef326b9e5f3fdcb4d86cc6bf1d918062ed1cc872314a2ba6d179b510b9c1992f55b09dfebb09cee245d6b3a4d67e1fad4f6e7b963b6d64adde301cd9492ddd1d368db92ce4b692dee4be12e25723f3595e5d4d85489f7774bf7e43ea26cc6ba8bb247e8f7b90c4625b5874a2b90a95fcd074565ae5a3ca26deaee90d17052e8c9bc147b0c1ff0c47613b932c9ae79766ce9b583776093adb87474cfd550e67f7139c96990e0fcb0e8eb9049fe87e9b9e5d33eb726874e42b89c6fda019f81a9cb587e320bb4ff01c7f0e03d1c36386e9f511f382703397b1444686599c820a7fa8ed26d0eb9ae7cba1b51cd7721f9bc3f2581e636d3d86ddc15c4e06078de1baa478f61d340e9d9db9ed832cf378903feeb3825768f150e4d66294e4b4dc2a4d0d80efcdb32231dae46f0476e5c1195d697ef))
(br 91
(br 111
(br 137
(pk 5 13 0xe97717b042fd72658475fb9ada61f75bdc0bdf)
(br 227
(pk 7 23 0xc91560c8a4d598c974f40fbbc5c673bae43a5aca97da026dc0c648afe55c9336b1d470dae40d73ac99ed66ca32338739233b6430a3176b1192e33d70827c188584a414515586a28bb90cfe7255c7c32cc2498c9f87eb373769fee96b9acb6c4486ca6124c3f323f851e4c16b1cdc23f1f304659dd5b7babc57887573fdf92e0327eae03671264f6515)
(pk 9 29 0xc7da3b6d99d5b1e572ea515f8c23a7e4be93a524e957b241def9ae37d53a32c10e685639dfc95057277da64c3afd5b31ba846e7338f25175b35d037b437cc63e1f9246585b1e83a629fc765175670d88c11aa63e0814c863678b87cea967707419e93c125924e9875379a0ea919053b9fcfc06e908cfc063b7e12d8366150fba8cb1562ee150553a1be45047bf72d838cc27f7c98d2407c53221965fa79de5c061db1eb9ae7faccf272cadb33a1c0ee442a067f82bab1ca203975c9dce4393175c32cc73a76ce93b7517545729a08e79096520bb5ae3cab79212c7939053f174cbdc25c38d1e3b219dd95ee72d71e58c33d1dd4904d64a25a619626f8f211d2ef756c96af2f0723fab948cb9a4b7b9755b0dbc25e7a6b4b98705d260b9a7e175aee906ca969a05bab8c92c357bab65dc90f2c61f5f82f1f832e8a8329f714ab2187d7e16cd97141dce09292d22d0407eae11ce5fc39650fb5c5e772e838deeadabfab064ed3f8cafc3e654315ec7cd2d335ab6196eaba6dc139a7e774b82f21aef56a085b0ab5c93)))
(br 133
(pk 7 23 0xd72b9ebbcf6c14eebf24b0b9ace1cae9ae21e736c74eeed3091456bf6d7badd6bab1c7ed9358166d85e039fa2e9a493baff13c2814847f8fc15175701ea702bf80e1c0b3256b65761b619755)
(br 125
(pk 8 25 0x2fc32e78229a777bc0f5cc93b948cb5c3ebf51dd5e09b46c5396bdcaf27bcc56c32e0b5a25e3217e54d6d25d5ef71df044d4b1dc6c1b1470e79979e9276cbcb051ef7afd9c38c061c6453b9a70510aed6e8b7fc8f7f2d6129c3bb396e097f571b7079ce94cb17d0d3452af3447c64fc51f0565bfe2b1643a7703da217b05ef527a02e51b77e338226eb83b926ded3197211cbd9c0a3e3291e38ce2f8f022ce06d9c280f295e3b1bc5e2163a2d1e53f3826fafc9ece7e6d96605061fc1f71c534fd603d825fda0a3fd0457b9c8a7e45ddcf4da455b824a546d145aecaf644b40e31de5ae751aecff22bfe8b03b5c153c4f22cac6cdb84456503f704765539413688e8bb9dff29d1ef72397304c12eb9eda3222e6823ef0f85fe63f4339)
(br 126
(pk 7 25 0x1b57633aef038182cb412bb45add7e496513c790e3038c47023871a2ebbdff3c3c2604bff6faed5765ef8cfd642be9397b9946686d72b70182717c27aa0bdcfe22ebb39d745bac1df84f33355fb4bf0ac1269f675d9ebad16f73916abcab9186fe4dac24f7b8f307df0e49bed11e9b7093c77a3d8a6ddd89394bd494e77)
(pk 9 29 0x3256ece876536e398ce45fae1cbcc5b1ef33e5eb27bdb61f7fd8eeac23da13c100d16727e118fd3403674de823ab3b2bfe7f09f5839c18f049944f06610a0fd7cd65735d6b8cecec919efcf5ce322274c115f753f19ffed922fdf2fe1ce4c394c27a3b77308f99446f7dd9573de7bc25388c6f22ba96195e55bf3feaf04c945cc7d201ab9e0a8e51459eca4bae9689695ef78487bb6631903db406125e1f8065b576704b44d75788d1e53967ce1a8bc67178a73f7a59df9cb6d90e314dd984c98557cb933686589308a8ea9d3ab3b82224d9c14e43f41014642dd5d7e5785114b9059c0dff6d2e47e46ca6de3829c969a6e338ff340f9cf9a1845f5c0f5f8ffef1db69c98a4b7509b280cfc742b30728d9b541183ef21967d40e59a93b8bc4b1b05397987421bab6c0e8b22829cbc62f5b9dc79126f30e84d9cfe25f7)))))
(br 67
(br 187
(pk 6 15 0x394b1b27dadb2820c1b155d8272343ad47cd731c9f24ab8bc1664847171792c4a5ab3f72d44ec64baae5d26ad42b7e2699f3babf2bc96ab61aed6a7e11b4812eb43)
(pk 9 34 0xe9f8bc1b11b071c1c663f75163de72c218cbd74fe1345cb9d679ddb37112723e0fe5c4d1d78ca09b6ae26a5bac195701e5d765e17b687cc6b3432c355d07185e3655258b93ffa9792d923f0d90f6d5cb38ff4d1fc2aa97419fedcc224545c76b964acd553e5d8fb1c7f99e5c7f210c60c5e0ac74b935dc1d338d44f8f65dcea716e85bfa8255914f554c64d59ad893939c3673ae91878ade5d480a751d7bdb643c12bb6383aa50e7a1f393b838d55a44bae96ba3846d1fa91302f4d31bde5d7677d740b2d3486ac3dde913cab21a44aaafe5224a288c257bd2bf756119dc9e55d9a25d5c3fd3c7f0b2e07593056d9dd5769b319f06247354898ddc229f8a4bb9c3559a2def60bc61317849ce056711aaacde317b0da8cfdd579b4722ae1f8973bde2f2fe14ec6ee3fed00e2537a4b350f01918cb0eb8461dde979d7541f0a0fe099def1fbddd50c0dfd2670d4c53b82c4a2c6df34f4ee5159a43d5cc17acda6d060af4ec973c3eae609d703fafd580bc23bd534aec8bae92feec178c36322a27))
(br 75
(br 103
(pk 6 13 0x4f8cb28136a1f2d4eeeb178d98cbfae33ed87cc6c16cae996b98eace3a715ae32b7f690c7e89)
(pk 9 31 0xb24b8eace53dd5da1c3fb61486ca763944265f269a5e311ad45615f38b8339cbbbae15326dad331afc75a93f3acbb5cc6da95f9344a11dd63b2d30a9d57c74f36da1b643d2fad43ee72d43aa95eba43da759dddb8289113df33bad6ad8781e196061b269e89adb31ed98ca76386d6a672e58a8931c8cbe7f36e2e139712fdd3149707acdb27b098de3b1184544891f31ce7ebed08cc9c9b737072055cb6c7d4b654126a2e4bdff988beb8a8140a1180ea5965cc27a3e0f923b648b8ab68ece5371bf041665cbf0537b9c36056da6e3b6731439131d0f43675f75aea517192d11b9cd7098a5416319676cfbc5c8e75cdbe9844be044ce722cae9ae4486f1f68beda2a148dcdc1534b6ae58e23f33ba64bc7a1f15e4660f5934dd6c80fce43d041206f799d0ca470c8ea5e8bd16290503b3b9c8ab508d7c535426290653cbb863d2b25c24629120c263a4bec83ae9ed22c55498f50c64ff9a63934be513c5d586d2e1514e7ea3a1cf6328b049fc59656481e3b0fc14470f8dedb0a8c51d2ebde9773c27cd390b6bf79b5862a6854c1d777))
(pk 7 25 0xa3233d8979413d6390d89def1bc12ca7881b6f74d23d909b495c2f2d15307a84c878377647812d2ea67f700c865c0dd996da8cada216dbde43dee11c793b084c2aeabb049a56aaf07d95b50c06233f))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3.result
