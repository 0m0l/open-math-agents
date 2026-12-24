import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4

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

private def cellTable : Nat := 0x4001d2000847a9e9800519e879e000fd000e1800864000060022a789e13c6f040040cefbbd000ef800049dc76ceebb5001128007f9d875cecbac791d5800149d474e0004c749d13cae84001e0e7b9d0006439ae61e672e0018b00097392e44001b4e3b8d000ba80008c003de0001100104800029c06fce0b7c709bd386de4003ee000266e9b9376dc400080dbb6d0003236ada4001c4d9b65000dd8008040002a000206b9ad35ed64000b4d5b546c1a98001d1a869cd8b4c711a538ad21ca68e0014d0008f8000fc003d8cfb3d0002580084400418cdb346719933acc40006a001e06599532eca1a064cd0b25000c88005f19063e0018f000f480079c003a6001eb0010e8008298861e001fb0011630ac218660cc4b0462981316c018c5fe001ae5f97d31abe18e5ecc8af5000a980013c000c60003c5d9752eeba400344b9ae5000ca2e2b81785be0009d000888006d400032000465a9692d6b416c59e0005c599652dab216e58cbcac46896180025c001acafabd000a48001f15c56e00168569592baac4001620009a559558002d95454cabaa5000b68004d4003ae001db000068000214c52e0002f001098000594851ca4a8d0000028aa214a50ca6a8453941800161404fca7a7c5413d80058c001549da744f1398006ac003489ba6d000ce26a9a40018c99a650007280071400072001e44b92d80074400406000324a9292569412c49c97a4c4c1258001b12448c98a444e1212a29016047e0015d0004a23a8e4000f200073000e78007711845c8ca2c469158004691444c8da25000708005bc001f087a1c4410d80024c002e2000ec429092168440019883a0c43105222824001e6000b44090180019c003987f9fd0002f800140fc3ec7e9f50004f1f27c1003de0008d0008b1ea7a4001f6000ca3c8f11e6780f63bc819dd000a1800610ec3ae00197000d01d27440014c739cc3a8e580063400334719c50005c1c27040015200193000f18008a4004420001a368d91b66c0dc35e001f4358d5800720d434e00030348d11ba680de33c6f99c390cd8001ac0026065995000751926440015a00158318c518e6240037a001d4308c18004e0c02fe001982f8bd80050400396001b82e8b9800154003e6002142d8b580081400074599642d0b18007e0b02bc5b95c2e0ad800200ac2ac5d9542f0a9186540cc29c7694c478a580042c001bc519450005f8001dc00052000250001513a4e4000584d9342789913e4c40011c4b92c280951424a4001de000c4248918003089023c4991d000698005e40014045914230898005cc0036600048218858006988420c43905000ad102400881fc468fd0006a8002287c1ee000ae1e87980033c001483b8ec1e07580039c00086001be1c8718001f8701bc398dd000b50da3640021e000861a8690d6344001a2000ba198658004f86418c338c41d0610fa304002be001561785d80020c002782d8b5000bd0b22c400352001d9000f80aa2a05614e00180148518002205013c2b89c1704d8002cc000de0019e128498006b04811c2588d000b3800114003fa0003700111800838400fe002260f83d80087c0042c1d8740f039800078380de000040d8350821a40038c1986410831800490300bc2185d0004805a160440ac2285413029800704003601384d000aa04a124003060017e0882104610400146000f7000308001a01c06c0e8340781903e0c4002ee0014a058158001ec0003a00056048118006d81003e001640380d0260640013200133000380120400a01c0580c0500502e0202800c2f80429001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40010100300000000000000000000000000000000, 0x2069421c44040000000000000000000000000000) ∧
    ClosedState 279 (0x40010800300000000800000000000000000000000, 0x2069521c04000000000000000000000000000000) ∧
    ClosedState 279 (0x40010800300000100000000000000000000000000, 0x2069521c04000000800000000000000000000000) ∧
    ClosedState 279 (0x20000040010800300000000000000000000000000000000, 0x2069521c04000100800000000000000000000000) :=
⟨(br 146
(br 141
(br 159
(br 124
(pk 5 16 0xd9be8d6d5846673ce63800977a956798557edde58c79b649ec2abe5d)
(pk 9 32 0x1ec7df566c8f8bf918a88acf32724b9cccc39a616533d72c51b0cdeafb250fdea1b195b25423e363d0a8aed4f1b629a77a3e9e48f9732d885d14333dfc9aefa2e163becaa3129a626a4ac447cbed0a8337d24f98daf4f6f55f05cfcf630a191f1b6b8a7266b9bbfc3657af3625af6b81d5a5f0dfaeec0d6a936677d8c5ce538f1f6f51529aa066a2894f9b28881c73bb4986d1f1357a2718b6ab9f617f2652a4d95e9ed02018ab6849f6ef0be8f8d899038a462732f8dfd525b4d347bb8d6a2da777da48fbeb16174799a24d54b93fe4627e2a5579652abcd76219ec55ae598c82d4304432426f8af499733f6360b6d15d57142a4e3363f6b8b5de362939b14737d1caf75129aaaa066b83b68dfd44314a8c55ae7b00c0e5ec987f8ada331bb51623d95c6db3352ec48940edacdeec667f2d7ab424d7bd5df74556af51a63677391513995b5741448d836b1189357c7c8b549bb55941333b906ccc1baed841b7abb9d4f5455110ea916aa3f1500ccc9f7e195af0cee2ed7738de4d8a150db765054677f18f236504624539516bb3d7bb1435e61e8cdfe09159acba53cf))
(br 123
(pk 8 31 0x1df669edc0c33bc6710a566ecbccae532c9bad9bc94de66a5dc5c6657767089c6ce60db5257b340fa044e2ea30b539e5e6532a7f8f305a0d6269a5e45298ac84cad68f8096ccddefbc9965d87c03bba9e38e69f6d6ec8ccddbd312b31b2b94de60b2c9fe35a3ee44bd1f39299df768f036745c465787a4553bcce4ca476ec903629070cefb05a5e7729ed9806433dbdde18dce6be3097ccbd76ed7aa71b3fcd627786f71b9cc8f9e57afa8f06ce988b1bdeb2cd2feb2f474c4ae1e822533be0478eb94f6ccd354d28f722a88c7255dc660195dacd4ef2d91efa0b0ae6869b5f9811a333462ff0efc91d42f31974e6c97bd957c85b75973c9ade6421e9a8c40efb47ca3dd0b6be1bc5)
(br 109
(pk 5 17 0x798d8a7fa3a3f92315f7dd9a3102eab3cf6f56ece62a2d91f)
(br 124
(pk 7 32 0x17a5c846e2789d4c677af54f9c462ef87af1b490a45e597e80fd7158eaa82fc806c525f9b1b41f2623fcb4d02f5249fb1660f2f55c2fae0d3153a871eaa60b2f406aa2e05ebcbc6600c33922f843b9b6b24bd5de6bf32bdf472f56a4d45d7a578951f6ed44f65d15)
(br 98
(pk 7 19 0xf277f7499f9e4ea8d1e2132fc95ef44223f9218c41e3bf580defeb34d62e6faac2cce8d916562f459b0a1eb072f4b8019d1e484ede81e3378d2f45e9046d45c7437541195e527beb8fd26576d219dc5fcdf4ebf515)
(br 97
(pk 6 25 0x3dce77a7fe4694f2f69d130ffbcf3df0642c25373b8f7f25c1ea383daac6606fc8ac17a477daaa7b1532b3d8a8b39)
(br 169
(pk 8 33 0x92c57d89cfc0ebd2480bd1dceb11519c961f8f2bbb8afac3d1dc2dbb307c8b3445cb70abd8dc3239819365cce4e2d78ac4e2e7b789d973472dd96717c456771751026797b6b88e2a0e3db9dd8b12a6e2cd0c79bd5342a07a061cfe45aad177663e23ea1505bfcefaa038ad19149273da792acbc843e117703128a24b7e570c7f22d1189e2a4338ab7344fe1c3e308acfcc4c3133bca38648ef549859a7eeac97b0b97036cd1303f64dd8b58a3f599de51bd8b8f7e409864d721b66cce3138b68cfea363c85b84b24356af5c0d246d1339bb2da15eb1b95c277434d653)
(br 161
(pk 7 30 0x6b3e8b32652f50e52a70ca7cc324eead7d608cca79647e433d89faaf2e46c031968f60a99df14af1559657b34a096421d5786504b2f385c953d55c065f41bab26f52b806268a9ece4b81b076283726233d806578a9658233238fc86d4550b3264a4af29e97e13b8cc32fa7b218a8432f79728f134c46a778b06ed)
(br 119
(br 72
(pk 7 30 0x2a5505ef2e989e59148a7b6d574d87cd978e178130ce5958f39c454b0b996b9098c44f74ce2b12cb4b2accb140bfec46039e13c2f2295888ddf18a12ac4cf3246cfb8f7bbc3309b9ccd44eeb)
(br 165
(pk 8 24 0x49bbfdeccecb364e29f668da3c46312b87ed78ef8d9f611aa7f9f4d7c7a8c1784c3621f895264c8a82ca0a7d7af723b4f9054fd2f921490cdd955991fe18c2fa656923e7b6d418a5deaae6370ae2888abb15bb1bf3640edacb0fe8c9c2ac53bf2d22f58855c5f6cd693d865546e6515b6a8facc5e613519bd3d8254ae2b589848de19b2836d731dd94e253c77290d325df388c562523679722641b639b2f775ba67151a18273f11e29de6e01c64e2f229444116bd5f5)
(pk 9 27 0xbd11becaeb1497aa89fb3d3f70a4c99fdcce17f51cea94310ecc9a9e06c13b39b1279b542eccfe133b2d5999e7c937a77f68c2fdef9df65141590bb0886f666f386596bcf92f6ca4bec2f1b00ce724f0a3d24abf62d11ac4af3ed54aae793ef3ed5c03073bfc3086191f8db1201acc49fd6cd620b6b9b23295a714f932e7337b3d6bfeac4e19df26fb3646d7adbbb2ae28639ec48be488dcdaf23d5c73b133dd735e5709c8ddfc523e8c237d1af4c6a53ea628f5ccec3111596e357d2f610ea6f337832f58b6b91ef6a3693f2283f9347d541f999cbf7995cc87ecded9bc70addf32d51567d918a80beaa653e32bef9cccefde0608f0a7dcee23f4b2e652fef267e23577c8ecf4aa3fa1c17b9e2614bbc0ecced70cb3d550ffa67173fa852b3628df928d8adda89b292d7691847e8656f7a267b6281c6db44e377f893c26153de1966432c985cc4d19987dc736279922907efad42bb2a575187a1bf38a7bbb8dcca62eb)))
(pk 9 29 0x96f44e66ca65efb88eae2b0f493a4f5c51398a6e0908cc547abe40dc905b4834fe9c0dbd69ab134db37b988f1cbddecd8fc4657f5873fd773accceb172bbe59f1b52fd73a8d62cd95e7382f282a314a4d8afb765b349f221092492893ea53c62197db1526d9b4d198fc6c199f8694f2bd38362b0b348feae13d47e7362824d5df0ff0bad5466772efacd329ec5461f52bc8e2515d9af140f026252dd897ab5e236d07eef9324e22ee331acd7f50708feccdde95cb2e47abb9700fe5f665157795e233644b4e4bcd6e77d94dd323b526ad7a05de073e849eaef7b10f761fbfce700be5ee55a1a79c25988c5544c1cd01f5354b27ed3945dc190a70b77ea7ed89decd77c35bb70344cb366ca090c431e9fe3dfab66c2c5539659410d66e6f4236a05ed99993e1dc2f144bb253deac3e32ecc978d10d66553f199551d9ab17962b943e5af56a7d8a43144a10e61311a8bcd4a08a5b33e966e063344c1c95d511b5255cf4f62ac52b8ccd4339df09644f53ac4ca62368f819d5ccb1e3110ae538fc13862ad55bd4527e433c80c3f6981cd9499dc3fa31aea824f6da2a658b))))))))))
(br 139
(br 161
(br 102
(pk 9 28 0x1590c6905efa69427f87a0b0fd7d82cf2a95b763bdf76927e43f77e6f1879be445f299fe2b35a3c558b523f107ec4b760947c110fe4dfa4254088a4ad148dd3f43dcc88c11f3793f88c3e521bc299147eb99e5f2e2af37afc19895e51f2fc5d451e6a7dc51864cbea1c497d0d293ce090cabfa77d6954ac5f2e62e1e624fc559e5fd186ec10577b6a9d9e6567a5f7e914662aad05938543d30f1c4a825265335f379478a6a23f859e499aed17c379572c912ecd8ac4e3f697b0653efb9b0d1194b04ca8fd715356a47daac86c3c0a19513f1268fb3d667aa3e89c865775448185467351e817ed09ca1fcaf8d7076992381b4b6be9524735b3c16a21eb045587e28ccaabf1f466e4f5d87d1e598ac558a6561e3f7e82d0847f04bea2da6ac561ef61f9b64cbec561e65678a9ee8c2b2fc8f8ca32644f3e8fa8671086fa5f88fbdbc82d522fc87d377b121bbbcda99479aa9cfa4370c43771edb486be23e7b1eda582da47553533d7fe315b2f32b3ce25b7e07519f179d12c494e3770c7d7c589e9983dfc0c2a51fa7a23e5f985c5b4b21aa329f5)
(br 82
(pk 8 32 0x27c56eed788c54d1213db14ff78da44505790b13bdcd42d94d8a8e3f15e2dc9824772bd7e2e97e233d9abdc16538b08dae8f816cb91c6f8a0729b48acd4b79111f03a3da4ba0b15bc9afd5123af145607975893d89e433fd225322b768b568fe8cf5bc7c6388fabccb5d2dc56fd1f94deb547eabd7c770178cd43ebc1619dcc9662795e2fe8fe273275a9dae5f166882f5e7b172bc79302daa3f14c25fe8902b86386931582cf6f5ad3140947c8c15c99f9f18bef3bd265d55445890ce779f824864c94c5ba1e6b1af9f492caa914af47bab25e0beb3ab762cfa9a8c5374bdacf32248919234647a642dc5922bea1ed9)
(br 107
(pk 7 24 0x21f77ae94d113653ee9b14548060075a5b054f9b2538f5502aaba6f0d166ef4b59dee9a7cd902b5948aee490cd4162915a7dc0daf11b497c6eaaaf36b5d45af555d1b829f552a1c86095e3e2931f74cd969659d65fc523f2605499d6d67e74c29ef4f95ebf0a7932faed0f)
(br 113
(pk 4 8 0x4fb5dad8a57f4cc77784fe2932d6d9)
(br 77
(pk 8 30 0x19e2c78d4690c526cb5ea218c891fde3d81ebadd8af2eafc8f2d8ba8adbe5174aca925e6df2a4cbf2987a6d6a4c9b29f679c48f2d990fa4c51bd6794bf169c329a4c56c3cdc3735e452653264cf1bed27cfc34a953850d48d1f1665bacb88f01ebaa3e56d1ac8a2c092d8bf81174adfa9323cfc66548ba386ed29115bc82a2c5b23b591e1b31e5df2b5ca27eb931f79119f9dfb48f19245e1a14d2eb357788cd6cdb0f90964cb2f2251bca9f6b90db4dc639b2ef2dbe8fafd15b6a445c15ae2db042cf282cef5d28f5c527111864435131f0c82c5cfa0a7fb5de5de7b50e34a6779f8ff6cbf57c60838dbdef6c565885ca8190cd674df4438f16cd9f5)
(pk 8 28 0x18a2bcadef0fdd3f7c5264871e37056bc6ccf8d688a7c0c3163c5645568ddaebf94db260b314f194cfdd62e658fca7ae078b2d90d57406fa02fbcf7eb0cb66333d8dd522bd26c5794ca9f03ea865b6c7abc52a721388dcb635e0e6c88ff2bdb14fa2dfa85b1d6a6f562bbd521e9ec6647f95a416d8b1e09f700c94072986ff14ba2db591e494f90d762c77bbe233582c8a7269a9ccaf254c7899793e9d416279c46e5b556bc8926be0a57522192fa4cf5c535afccb29b146689b0b489dae2b79218d6442cb517ef5ef7969a2515f943bfe575e28491e620b17e145f8b5531408abd891890c6c9ba7d266b396bab5f4f8adcaaf28bae88f01b4b5d21e29624f6933fa30a3ef931c31b88d3e916bbca6b01b1219df1219b22dd0f))))))
(br 159
(br 173
(pk 8 24 0x5ebc825629fd7589b229299cdee14e1e9f28c5af72ebd57c03353f636452126b958d341d50d74f945314fbe5c6b350dab4fdf55a37ea6ee7d73c9713cf2bdd6639c1b0fbb2fa7b5106da87ef287a28962a8b33b3cd67c09bfdc360df7a569329f62bd42ed9e29795d3d4568a0da0c2ca3794f2aeb5d44d57a7b7ab76beae352fc59ea5435cbd438379ec5cd97a99454b605e3f737a05262a2db146bf539a7d4ea22ebd5680f714afb9f6a60daabd7493e6c8244f8b47cf0d8a2f9eb8bce7b06d46524c812e61c729fb25e5ff283796bf)
(br 197
(pk 8 32 0x15cbf2e04382f529a0b122a656a4d30444e3631615500eae1b76fc17afd4a6b764a977228bfdaa3299d44e6a42dee32d502c557f5c05eb9f82eeed91de52737b9b3ea1aff6ef772ebd4b60aafc5227518fcda3653cf06c862d96ea3364525f699f0bec5697baa858b6a7910bff647b64d584996bcefe74f8dde5227f89a7d51f94f216e45e52fdc9ece7359ab6edea3159fcef290c5315370a96c627b13c2b3e4cb647af9291266b6cadce75f98a62b5c89b4eff63ef5c54fcf56ba4584f6a1ce5060956922ca9f3eddc4fe998a912fc5b3dbcadafb2438a7bc933bf14bf365e57daf8862b8627e1f93be9954a6a2644978f4b307a54a91d5bfd142a16394d75f0fddc1ed50ac53ea368f85d5f0f5ea23e776c97e918b)
(pk 9 31 0xefe47e264a67f22fdea628fa8cf5f2a90c46b2cddf0f9846df8a7e91343174c4a53c5b227db9b29e3ab8baa3f29224e7d2c41ea3e163bbd62ca1f66790c4a44e279f491ef39c2cbaf2a0d16be2f90c4f74c991ba8ccaf50db48a85bef29ed30f131518a25a44a8b77b08179fe8369144b090d87d17ce53e266cce73e4f9cc69fdd6c1b82f3eec4be8fb66734fbca6cc2cd33e9eb164cab627b64152c2caa782f197d44a18c4c3d19699cae2d2e9f5e570334dc8ee2fec555463f795a4317a9ecae8f8651b74df68f519744a5770316de5727d15d7c2fd1f9111f9f17e2d5b6ceb45f6a3ca3e372f97546c3ead18ebc979ea47bd4c5dc4e18e11988fe9221d21c31152ca26a3d465f7dd6910e5a3bf84c4bf9c86ad5ca78ef56d29e3365a22f61f5689ac3b339e0cfb5d122f776ccb67c4d71b9135ed30fdee7724d7cba3dafd23166134df69c23e7d5a3f7a9ddcea7bd56d841895d15851f5578e39ab45b656d1df661cd7eaada5b86700df6cb3fd1e32aeb66933d8248f8fca62d85b6cc588f862ad576250c7d42f34db3518d8c3e5b0bcf)))
(br 165
(br 125
(pk 6 25 0xebeaf50d19af776f27553afdb55b1b7d4ac16152d8a974e3c79613bafda85749df54f5f7175fe51c98243a656b3d473fb7bb4869ac5546a6518ec88ff3f)
(br 83
(pk 6 22 0x74df6628b23be08a9cfbc77a8faf094c6e6b127a77d3465d56d5a4ca7dae5b9dcc5498a41cf6e99adf6dabf0fc64da7f97d842697cdc0f61ec11f8d9e36df724cd6756dab24ae0b)
(br 173
(pk 8 25 0x77b9966ad588dd2629264b12cc467da1932ba7da39f6a69f27db27d986aa7cb31182dfa1746e9f77e1e599d2fc193f1b2abd83fad7d97e56cbd99d8794c6f460fd5a3762237953bdcd4fb0929ba7bbce6c503bea055401c18aef40f6a9512f736ede3a9ce23756897f8cbf1b1f94cef2a0b0a68fd4a7037438a443f5398acbce9f7a9f28d4111bbc05e0f9418c7d06531fb15d94f9ecba2b257c01b5ad2aa37c54e930fdf4bbde430488ce26b4f8dcbf6294d9629264354f9ba4b644c97c565ffdf581b94c17f66cab65e59a7c52cce7b06f2e8e92f2a5b)
(br 179
(pk 9 30 0xf52ab5d227dd5443cbcd407b5e7c395a66bf91b359cd267d96cf1f5a0c1bf501c092901fd5969335a8775d18916a6b8de29aef566e8185b018d7dc5d3ec6ddf29e69ab4e6a1de473def53afa7a9532874ef3bdd6a96665129a9eb4635daf2bf0e8eb09392cd438952f7eb689f4a04321d5f8f7ea77bd5fa0e7a9087d3ae1d730d601b2d26fa5d03cb67ab28ca3eca93ea4cf63a01bd7acb6c3d4c4bdd653c111cafacf7e9c8fa74f6c4a8703d4546f5f70f1c8bf7ac031d29bdb7ecd8c75d533a8739351af76d9a9c363904afd06a32a1d7aa8d5bd1eefa1d193dbd4f52a1b64398f9caab69acfc77ae819c8f2dae83c54e285b6d40b5d5b66c5b5d80de4d7d18b1e033ac2429d780f933d4dc6295025b5755dba6bf06554bece31ef0cfa2931c031b975eaa618b1e2be33bdea2a5b6bcbf7de91dea1d262baefb5148bd5d96621fa8d855f6d6049ab3cb350e8321b06a87d358aacce9af3ea4da4fddcf52e9b57e1b5f)
(pk 8 24 0x49e106f7d90c3d1f5743a369f27cdc7df71af8e1fbac12f51d0de2b7658ab65413bec8bc0c9a807855a5d62b0fd99f62a5b3662d8fc6bd6a377bd4cbb46cc6dea2a5d5f1de126c8dd8965995e3abb4f94f3bce81e2af5aa165f897bbfde5326584c3f6a73ed4ecfad3ac8d439265fb28bae26c8ebef8b62335ee66c9c4a8b365735696e4c9c45263bed265f91efb2ddbb6582deaa6d788cfb5dd99ea3bfbb4996cdceb499f87e317bfea5d2fdf653dac6177e9556c105e917b0f966437e9c5b335d7e3f1b0e6bf3aca9757cef8b69f0b6d4866cd577064740e01bdd9b15985dfd66cab4efb991d54d9af9aeae003efbebbcd956b36653d8a96cbf91)))))
(br 169
(br 120
(pk 7 23 0xefeaf7a7786e6930d9ed9b00ceffb14fae753d86d1f159ea7ad382466fb270ef24667b77c8e3115b2df7d61cfd4e82bde2efb4bb7321a715d3de7d467786d461b8a149de5eba9deefbb91fc74f857148facc5d519edf6cb04b5d8ad37ca7867b4f80e36fb4bb33674f1c0245f56a2f23b0d50657a8b5535d1f2ac4cef737bed)
(br 121
(pk 7 27 0x248c7d527e31d2bbbdce3714e9eba31ce58f2f514c28e47958b8aeb703a6237ca18a47bdc250494c5093ca23f8ea6147f6484a574517238e55496277c9a71c4ae2ba062bf7cfd0d77c3decbab56cea189948f21825137da81bab78ea71caf53afe98ad634d5c6e767048eee166ef5d1fbdc32371523e4d46453591c56662f474b6f51f8e52bed01791fd43d0b)
(pk 9 34 0x1df4e2cc75771fbbe36a2063e36ccffd71e8a73fbd24e8194fd58ace7183fa3f1b0bb14becd9431d436347777f862e0bdfd8f7713d5aef9ec3486752d9de8f3dc59851335a1af502536b83d7b7860d6a92a197314987ab1ae818d4f396c16f9ccad91efbd1f1e6f63c43399f84553a3e5c344335a9fdc8f47f508aef89e7135b5e376cdddee231486bbcd71bc503d5e90ce2f713ab5e4620c8546cfcc5f0c1b2907ae65031a2e6298e775eb64bd2da3e1fc5a3e7c0ac8636a060dfa9ac2b1e94c78cabbdae3f0261e86bdca77a8f88ff56adb15168f0b1f6a977c2b3eba52bd51316dde5d47ab7b4037dfd716c7ec5299aee6a209197521a314bb06a38a073e6bc28fabb2ed52f59b6281bfc6adb5d22f49a8916499b1715796d3aa31449f4722bd5bb2e8d23e2c9261e8119fb91544128b3a18a19ee8f9ea6e6bb15dcefda0e95c5a09778944f1eaed967b7567534d07bdc8aa2536d6ecb6abe5)))
(br 107
(pk 0 0 0x0)
(br 173
(br 113
(pk 6 16 0x3f03916d67f824467b7796e27cbf8a01e5bf39f895de2304fb8a415c56c8a7f62b69c6ce72fcd71bdd8d93cb0a9cdd89bfdd5aef0dfa886f749a7d40fab)
(br 115
(pk 8 30 0xe5378e3eaf48e384c5d8b0f5449f23a8c3a23588fdce4ca7cd939c7a8aa8878bbae3c6bd57511b87ad729e283663d3eb25b12f6ec5b10f17715df15d7c8f6ca198a2bbeb174bc3444729fe4783dea8188cf6f707a5a5ba8823364037d8a7c73da997c48bc038f3d97d1d544fc7eb9de533f75609874a39f4bd7a095565b157e01d747eea2988f535d4f90c57bd16c12aa0f00757f0d3e3f2b07f1ec52511ed91cf0f2ccc543537a8b09ec535f495e8ae4a3ff5059bd01c25de5ec5bf1f2bb0574593f1748cd92faa8aac2186fbd0f63d478a2eaf74946bf0535f595ea8cd91ffa8ba6c95b5)
(br 125
(pk 5 24 0x147d5a9612282c5679474f9e55eaa2fb5658be52fb3fca63fcfcf72511824d66ca3c5b)
(br 121
(pk 8 34 0x7b94e24fbc78f78ff8b76932fd5a5d51de8bd17cafbb5269b81fa927df1ef8a15bd452f42418de971eb4e53e2a39eaef85e15f7a2ba9fd47eeac5c8e9fd20f4be28f9c1bef5f69f253dc729c715df6b94d465d41bbcbd2328225178f2297b2624e48945d40cfc3169864d6ddbab23b4843ce81ec783df50b0869f1ef640e38a250494c4357c7ab490e5751bbdf60b14b777a62d8812478469a7c8ec2a22327d5eb656cac7b2f91c7e9316d5b299741bc0370351beda9a969617795e23519eed78f23c752609218035d06f36421aefd8bb477a34c7ec340d5b0a77a178adabc4629364359d15b5c464c8a70cf97bd93481ddf44d4582ad894d92fb50530bc74d356bbf1eeca7cb6359afa8d7ab7d)
(pk 9 23 0x7935c29199f2988dde6ca48ea7cf1b53de3781e7ead124e9a67229ef0eeb8c5b1364d3265263aa35335deb04f1839eecb04455894ff6a40351bbe3d0238fd739f0fd251d520db3045ae3af2bd492dc3d5f1d3e3d4424ef59b14abcc15f2c51ff6a33c8387ed62b576b8939229ef02f6a53391ae80f1abc8eb646cc447e2903a9dde23f168ca65ff5007bd6b932a0697ae8d75da73148cea2e85abb0c886562ed530f6b03c4a6c84875087dd59d51a19ac59073515fc8d7e21a686a3a70e86747858877a05e3a1ea5ea752987b4b4c6b43af5465e971fc98862b1d6139cfc3ad40e34a19a754e3be2d71a7cc80fad1bbbfec7914cfa9c86aac5cd35e9960f8a3652bd4eaf7765e18aa7c7599c4fd52b8f4af53a8c7bc3eb139d2601837bedd3c126a9f06ec6f43a2ab14fa8c6673a36cbc50d55cdfbd5cca269659e9c5479c75c4876b587c57314f9cf4e53bd85d4af362aa60bd7146bd1bd58a7bbd39fb2bebf058cbf37f6ef364af23f818754c6a5cbd6bc99fe4bfd40315f3e5b)))))
(pk 8 29 0xbd2e50f417bb2334117ab7e358b81b6aaa2675229a6653ca3a6606d7298fd22daf755f29d4ebbe9335a9c368996657bb2f700d9b78677d7443e2cec497f8c179ad8a2d94fd205eb254895f41d53acac45d2f5f9ea54f56592797f459165f5e55997037eb6ab8bd21a7c5d22f52a533bdedd33d5b215070fea9aeaabf10c91c5152ae6cb5957ecc50919554effe9653e83795eac596c255436ec61fdf227ed39de79a7313bdb4ff0c9dffb793133e7b15513f2ab6fa8d827e879fa8181f2cbdde1a1ba67b7c502639b2dd95e3dafca662838379b7bcdd86fd5667a854437105ea91ceb26cfb8556efb36f7cf57b5696d1f3be751727cd65b51aa9de7e05fd5a265d6ec2ded7a832954bc3d529a6a06f774d1f3e95d62fb36587d13692bd46da5d431f63cf0c5b4f9d0b)))))))
(br 153
(br 159
(br 169
(pk 7 24 0xbd63181bb857329179f742f44dd18bd8ee2e8fbd5dca086b760931c4f2fd5b328ee56add735cdcdd9f0bab41bf5268f52e4e51998253f14c586230347de46ea34f8562cba18b19b31a319357cf577cbd8b52994773298e10c7f677c3c7fa3cd7ef91f6ef941dfeec44f1de7cf65b)
(pk 9 26 0x7bf2c5bd5ba5fb0f9d4271b228a6ca45934c5091d52245458fcee54777942ec4a59963eabe2e9ac5f652d9ea9f3b963e529197e514b1543bd4ea77152297c5b6a613f2f9596baa33d8a4bf399569c71b3caad17658932ad49a1cb156d10fc0c3f2b7e50d932d58936247bb85e2e9b96214c96cf4d1b3b12c64527c266b0d575a6a871496c66f95ba917914326b2bb4d7c486e648fae53ca3116d25165f268365d16c8aada3d7a773589ad323d5aa34918c3f8bf29ec176d64ca5e1f9492416a25b1de4449f2aa42e8f97e61e37842e2723e3baf84d3f2fd247feeb2fd854cbc73292822a1bd195cd68f0a5b31b1949a795a6a29f491a7a9ea1fee9737515b361058af165322c9cc33e7ab4c2eee0d83673170d7d3d9597a656a5822e1b47ce06698699404f9978e63be2dd97e37d7315ea5b915d31f9fe78c16365322ca91f0fddc63d883710e3bb4cbabe06bedf4f573c3c5f3e8bf8a6b9102f07ee9a9c919950eb16bc45771ffce47e29131a35293d57e91f28a6773ed74ca5723e0b358a86c245d2fbca4ff98696fc924f563ba666f3a69165308bb356612956cf573159a67965e4f))
(br 135
(br 173
(pk 6 12 0x2e8faf91f3f1e2ad2ae51a3f14435d17d9ef51b11ff1c121fb5024437a88f48fd8a47fca67a9f6506c2aea097958abf)
(pk 9 35 0x372984744e4505be2c3d9e3efac79fe7b519f69f00d96a37aa991fe3824f52a23ce82cca2e7fb0f2ebd43b133589f143a3615070173e03d262735bdca63a22243c2f1d2796a1e3c64f7158b03654d6a06f547c3c4861b23ea300cba7b2bc5cab094d879ad3fbb1e4e8a4d30495ca66b6789c66fd177500f2ebd54654367d5f2482b8492e7e38ac5d5b7938837bed7e25ea3f737473f50ee2b0953594d16155f2eb51846627158940e7f82544fa4751fe914be5f977ca3cfeeec94f95e979ebdf66a8c77d749824ae478efe382f351b5e8b30b27de52bde6b6699aca62b33574938a271ddf4f2737865c731f913fdfb24bc8cc1794c16c51347ec3ddf34c4e84f29ebe57e04d787ba271fc92fcae0b3f7be29b9b1427f2b819729a60bce9eb1647c6ec76488c21f50594d165d3cb8b1e2fde5cd3ca9e61e2a0b1f94f66a2c8fa1ab63163de5fb35c3a43fc5ff43263b9c0f04b5c9fc539997f657bc3794ea43298457de95d1882c1b7761e0da3e04919d8ec2f2e581f7639f39bba33c77b62fa81761d9236c257ac4862b1394cbb2606f66f50589af0d624303d7a57a4a8cbabe73c582b2a73bc33acb3dbecaebf0641b9f7d37))
(br 123
(pk 9 33 0x7305509c4169788fad020960c78948e6a2ea3027746bd46757e0763c5ccb275cbd3df2ca7bccd04113a9f5df1295c7dd714838742bbbe7144781d46d73e9fe97e29ae9158bdeb1dca91c560b35691d6b0ca78fc9f78599ce2740f3b89e2903a5e612b1b35c749c371547c212cfdb0f3294f05b09a68873036bc462781c5201a5e431391c54e647dd63223962f31b4bd24ee0b7b8bfc5219cc34cdeccb81a21c527faf8e61cdf7d6cd38bc4991b91f2f8640bcac4e3aa63b84977cb2b9c58221491495c1d460f7cc366addc51ba37a416231462e2d35b66573add1282cd3315cca78a4a697f93c9586423d83d78afa2723e1a66ef0cc774dcec51c3248d9540864ff2990d10e295f598c2f22747d259b02fac5603d1c0e62abd1e1adf4e8fb1950b523738f595c8ef229beceb760b771dc548f9ad2f5b9ecbe5b03af369a549ed969794d64678a69a2c699382bd6b8ddbb1397cbf23fe5)
(br 119
(pk 9 33 0x1cc73b2a1e923bad9e2788d62bd7bb5d8905417a5d88e3c86e63f197a629f51ce4cd2f6a322824ff25da7deab13bb36254bd9e367e9cde19fefb00c8a9304970fdf41b0ec9bec621d48ef7f1d828b2e7d39d0c8a6af0dd6579b99efb2bd62094bc7547e50b242544d22ac475774bc5c366af299714f531caf14bed9e2bfc339c994f994af2a331ed623362f32be2f573a3df636091e2b17eb9037c4fdd79332649a30a9df5c2bf36267d995e19b8932a377db340e090d9ae29a7ca47b143747134665b824ae899dcfaf2f5d6c44ce8b11d48be4ba9ebe531afc3e3136bd8bc8fbcabd05e31058063d9bbed27e38fc608e843da95ebb22d059fe310f41beec17ea35d73e8d4fc128f4709bc8181e95cf4ea1b928acf8beddc5c6c92f5328c4d22931db318b9d66018a8fd9a1bc0b27cdde5c50ac5dfa293d81ee9b9f9)
(br 102
(pk 6 22 0xa09dd3255a27c2f51f9ea625f0e89f93f2e64463470c92a1da9b84eb301cf3a7e213bf53ed22ef5ad8d4bec38afa2add9d5e398cbf)
(br 115
(pk 9 35 0xaf4fa8cfaad9d5758a45bec69f8cd7ad2d7a8c558022d40806a06aac110febb11b5c1a0f4eaf55b119c7c53c3dd9ae0e7987abd698887eb72663c4fb14f61eaab23ea6335eb2d2ecead24af51ea2bddb5e2d026018c20e250cee9bec032bd5b2a5af06dea2ceb7abd91f0bcbe3bef1c56b81bc979f5e70370f5aea3ddae9edee6615ef58f8880fb1f22c667e3a79f7969f47ae9cc8f91cbe63ee9996733f3179cf6ff08c3f628d2645237a1da84d116332cb9dd36a00a7f081e75576a0625513e97c8a7db2c0f282712f9f55e27a22459f8fb97964fa7173ba6452f91dfe00c3a21e07d188f6a251b97d978acf58876f50cd266c5ca71ea2bd56caf00df6793f34e2bb9a4f67d17198c1786922646fd952d78f78a27834a4d362ba694303c8f2503576f41a3b441a5d15e6e278ab643b122d61e0794d1cf21ea5e04c5607ac4fa2551238efb8fbae0d7323e5177090a3f3e3b057e047eeda952ada5ed75d92e98a45647b15d313e7c35dd9feb75891f3ea8894127703c612c917e48a1ab166e3c4cd0378e47b5da98b962ebda997cb60d08d9e1bdf6f0dc0cbf63)
(pk 8 30 0x47cf9abf4bac3c757a3f7a8379ac25e71743f57ac40f3998ee74bc53ee47aecfbec9f3723f2d4639bcd46fb720671fd3141c7f9569763c4643ba431caf25629092ef2cb61aac65dfa83582b1791ad4600c331e9f22d0cfcb13a1dd27975c98cbc3de18a562430d7dcff1419b5938f71d8f2a452a33ce29ae0eb17994d17ea067ee7eef895ebfa2e8ebdc662535cba2dfa193989c240fd0a888e3c12aacba37357a81d87c5d16ee7d859e93a10fd5dc53b113c4fbc55a4c90dd62757874efae4fbfcb725f478d631fe38f31296dd4fb479af761506be8fdea7b74cff7daf9a57e63)))))))
(br 159
(br 124
(pk 9 33 0xfa078b44f2e07d3e0749a885c946bcdbbcd94909ef4cd80c3ebbf62ef34cd966d8ac60591f2a4d9cf1ad944fbe82da8916b7f96e0d9c57389c326b6ec0f47c9978cd45a8b491298b7aad2dd1e5423e168a19f84aed78f4bd967db29a914b7794882dbb7705f3cff23ed495f68f7cdb17a2c666acb50e49d48062d13bc3488ee07a4deab43c65fde45f282e0b74cca37357d96e571dd8d445227a9b2d22cd0d23e273e915b4ff6bbbcac51f2a876589e3723ead264522af62f5dc8a534b313a8189e37356bb681cb1c10f47865d1f442b933fc3753150ba887a6982f2cccaef86b345582cd89cf6c647bed327db5d24561a5989e52151573e6b8585714d6ba3caf4a4a949489ed8913de531cd93bbbea9bb156695ac61aa724c9e7b7941871fbcee4876cd5aa1c4f372ccdda18a4991294d3ee73b2bd73bddb2739dc4f6b8cd22c0cd5d35f0a8d9128b9859416ee296d3589cf60d6a1ab6a819179d7cef3655b14ab5d30de6ee48aefa6ecd79aaa53f5)
(br 106
(br 102
(pk 8 22 0x5739ccf376bee9a60b22847f9e9e886ddc5e73f4c4e5f0991283948a9a70d3c99585d326648c11977c5a3f05d18bef2e0677391f92ff8b5c098b8677d0ad9732ee99a56aa2d5189cbe7d6bd686e653beae32eecd3139158bcbe0b3bb13de5ee7b9f74ddaa67e089cbe0b28fcc4f16634cad121285251bdf9611b9c73932a6419519a89cd6d713e9e9f104c3777b9c17c0c37a73771214e2f00e52726b05b178ae680f5abf)
(br 92
(pk 6 18 0xd93b97f9da54e257c469e5ba8dae727b49364d7738917f3b5dcd84f651229edb3e5dd80efac5)
(br 107
(pk 7 23 0x2f85fef265875ee9fc4a782c5fb98bf6cfb99e862fde9ef44bd6b1cfee8f8bf9233cbfee6cc5856432f8ce3bcab2cd91951f4590c7307b0f1fbca1fc7a9c6c914b87e73a3f44c3cca2f24ef39d7e5bafaa4f257556167b04730b458e6ca329f8cad7746ed5c8a0b34cddc580ebe39de7dd7e7bf0353d2c7a6dd21ab6520b9a71e2b7d)
(pk 9 24 0x31339a4162f1e34f5032f57fba17bbae66ca8c5873dd97e0e1979ea8acc55f01d141b233b9e8a3e0745337ae6bcbc07c25d4587a0b116f44e2af23cbbe738d3cb5b3ce6b986bb9f95f54e795c8d739869b3e507b7a2df89ae4e5d8f30f219588a8f85eb4d2dc8addd707155f8a2a3f2bcdba4523f8a1b41f5c075eafc8fa2cfa795757cc574d4645364b9b3ba698c43d1ca2b0c468fc8a2779974be0b3cc8f435387bb45f8b1b28f8e6fa6e86b365d23e1e9f46e5f228be28ceae396cc0e5fb08a5d32dce7a550366cbdf75512a2d1e7d51a4b588bdd91f06ef3e5539cb0ab40e267a65d122fddef1b316bd571b25b81d4457ef6cc3d3a9148fba6be377bc8a6064c90d8aaa0723f117b20dbb35dbaae3ca4f952f24b67bea22be1077e3f5e7566d8bf749ca25770313959aedd549442c92ca3dbca3ea728b59ee1b7a51519e46b819d57afa62d5368baf804dde668cee6c25d359bbcb2068c547365181f4125e6513546f65b9ae7b265e6522b8a6875fb5))))
(br 136
(pk 9 38 0xcb8f6396ef0cff38ee99c33f21984d43be259b99149f7de771f4eedd9c77c4c0dcc81cb33657ad621ebcf6278ee54637dd523d575cca4c8dd221d4621a290a49c163b95be92f6106f9aa35fcb29ed9ecd0f79a159dfcd9334dd916af4d99394d5b0d53853e353d14d9bf665631bb138ccff66c561ed265f354e1a655e8b5e3635553d04b5ca82f9a310bbebc627a4cc0dcc9414f9aaa9f6ee61657910d667e55548d91eaacd67ed02be6f26526a1e6bfdbc9e710e7994a9eb3c69b5ca72f9a7d1f469821636be358aa0f3db4fdb98c7153f63a71ed789e65732aa59f79ec53ba0222d1b298d37f92f4cb5d540347a4c122a6acb67b09acbb463eaf48fdd2a546daf73bb76a26ca443f5f8b31219aaed7281f4fee3c12aa0711406f88a4993b9cdbbf2834257bf929bc7529af2a330be79e5bad41b7a67ed15daeee4528cfa160d2e5978c2bd693b9acfd8cca3be92656cd4ecd79a0417e64403b3c6cc6be298fa03dc19103a4d4a775f1b1fb09ad1e81319cc559e27698c2c6c12fa44fa63ba6fb2ea8ea857ef3489dae18de869bad525e71e779b88f576977de6d70d492198e9f5d299ccefe5c5)
(br 115
(br 98
(pk 7 23 0x186f5165f13cbd92cd38625fe4a75ead86806432f4315690d9a296ecb704d899aad8d459dc0d6b2492e659ba68357a8b493baffd83eabeb869dc8a633100cc2670c86d7b05e5a689e1a31e6d88c53bf789ebe35fbda9f6ef3daf434bf24dc6384dfb4ca7cfb14b5ed2f313d3e2f80c994590d8a5b8251e92bda33ec1b80d8e5f7869f53)
(pk 9 39 0x6a00c3688cc56aacd9175ebddb42f2227228ae3ec8a1a57b16bca9316ea2c5718cb868f1bd6ebbe8b3bd14b12d01f3f444ed24fb51827f24152dd669a655b04fc56ef9142daaccd630fddc4e4a6977d25e64f8d679dd02436c89f513f625ee2183d559e2d2bd0445c8b467dc88d76c79256e7795af351a7c8656fdb15241789da63c523fdb2cb2dd11350440116a048faabd89135cdaf544f6e9b5e775513a0488e58060e2f63cae1a2e7b48848ae2bbbde59ae7493f5e914b748af83f0fc5c09bc45acb2dcf681575ea378e64fe8191fa40328839feaa0de272297f5c0fd253e6c8271e04fec665cc990348a5ea40c69e48750f386d1271da1f3379ab3d98185d9669f2dcc77866cbc4be03f112449e2903f59c7f39110187f0607530639af2cf27fcc7f8389dba1ad7372642e17f69d45c6621e1a0782f168d4c5ba62c934a28acb75eafc35da079eda4125b8945d7bbb))
(br 109
(pk 9 25 0x3524c932af78b67aa91457c50c4347ef3630c7f67b12ba6e749352dc69e2944546832e2dcbac5771dc0f0c89d5416bd2296e0719b668f97a7d3beb8a3c56baf4320b3b9ecb74581e291591f419ae7ea605fbca6d9e7b05ae7731df7bb799ddf1519fe8a2e278cc4eb94a9aed44a6ada92b98e04c33813f5ca81e0302f147712b4cd97d9a929319ed7e35c0e2735d1554aa0c5253911f4f34908867e32a42f9a198ba48fffb6a4a966928d992859240f5f866d405970ceaeb84a31e682f3c17272a3c9355c0597a515c072dc662a69eb981a882cbae99f6a6492d772494634f62ae995ceecd831af24fc188cde6f1a4f048a504d4a5a27b0c82cff6a44ecd47c47c47d5ae640885fd9dcd9e08d33bbcc9150d392f603c559af2189489e08f9807fc4f8f919c1bfc4fb7b73ab40fa724a9cd048a27431f546fb38e2794cf6976f09a21dcc9664374cffc52c4ee430379de9c8f85bb383911b)
(br 103
(br 120
(pk 8 31 0xcacf4fa4b5c8a27bbd7ad2cdbbe35970036087ad671c4f56b5e88bbc55b1bab04589335844cb4f52776cc6e32a9e0f644cd2e3523d6094b3dde2a7082ed43d68d332c9fb4f89e606377075e16ab5c0c16f7d9eadb0ab5c0fecad97b5e27fc4088c0cb56636022cd171b1a6637b928dd1b2d38e0249966c2227359e20dee567b99fb568d9018e59b65af5255a07806bad77b025cc6092975255a279e7de7b6a1732cd963624117566b260d3d71e9f1199af73cb4fba081cf634c07f88d92607786c5e5bb5951b2d70cf2c125d1ae4d3e3658d7a2b0444f62408f7858cfbd30c881c3d3d9b27349658c7a93500854f625319ab3d3f8a03cd967af53e6396ed73581)
(pk 8 28 0x49a3efb77895c0cebd930695af381e699be4fa66d33946f465f311f2a469df92737ecc497de119b043d27069730f8e36795d1acfa160ab5b2cefc2090ba9ee9bec2aa67d0abbe29141b6983f5ec9ba6fb1dc77f1926c4e69876667b37ed7a6a468d8d95eba600396d78a614997a1b2dc0e7b149cdce0de01ebccbdec61c8d8d97d34f68656b9844aef934efba8c57aa277d8d22f208bf5e6bed1526cb5e3718f036782fc0f342e635ed7631ecc6c4e35e8e2985ae17ba0f235f4559ecd1b798ccd31f495e35e887dee17450bed3582cba0da99a8d7168c9307efa1a6540825438ab69dd7acf23ed7163b9a9791751a8825944e8b058cbe6da79bea04030ca1b77519506d4c1bcd91))
(br 119
(pk 8 21 0x14f3ef91b2e21f78c4fef9dfc3e9f49037e51516397dab6c60b3ede6f4ef9820b2e4a1265d3e598d91f6d629963046f0a19dc16ca0a4c5ff66ce4c6c8fb14179a06cb8c236daca0b6bd188f4f98cca938506278a49c22af44fe44a54776d39329df63228ffd7a8723f5c770b0f71e5c4f1dcc7965ec44523b2175719c52535e323eda2d1eef4bd93304cc194536d18d8277f927ae218d9ec015195cf)
(pk 9 27 0x4f822e253934c6de6faf249c9668f2f7b11a39af48f8067b0da99dff1da42b3a8695e94531eef45cb76ba4ce6ca6bb9c2b77c6de79e3c62d026367b51499959af72eb48cb4a662c5e526faa55e9a63313a3ccad38a7932fcda91ea269d72e858e469ef765b5d268a6bc36e76966d7a54533eed1d4faf1c15b2d149196f44a0b3bf1e5d34ddc495eb3d19bcd9a4e652e9dc55b59e7b8b0ac4345b366980c6786f629ccedffd803776b0b90dfe336eed25295a2dd934f08a22b0191f2727da84efa177ec7db5e9f0bb22de3e27a18941bc537a2a0cce86ef6cf0f8c4c25277eb7ec6c2b179328bc62b2951f34dd92289c167b4585fcdcea7353ef033cc161df1e5cb183722a2933c6c4f33c1b58b941bb2d28b651c989e64e67eccd782ce534c512390bfd9954e8b05e130b5cd63))))))))
(br 161
(br 123
(pk 9 30 0x2a41ca75c4f152651150ec5e088f653c313326eda148caf9cb2d5b2abe8fba45485e0a5f708be8f8497937058a75cd041b089660bce55b65b4b0b69d36b19636019c756a876891566684502d71524abc6c8580fdf5418fc452720b35b2da584d5657e35caabf3e95e7100ca4eeeb15c48ca6bf782da4e5b55b05ec27d66dd63387daacdb0b0f2c8bb12d7531465f4094d9ac3fcab4adef2c89e61f5b3975806e18d33977f951e2132cd4abb362bddef7669b33734ce2233d84663e5309afef6d34ca923e5fc0ac8757d53cef14fc3ae2514f2e164c5b4d55b65791857e0b3a914fa5360b5de5aa7911855a6d76b04f1aebe8cb32bdae7111b0f290c4ff5f1e4dcb231693956c17b0bc6378a01314f789f5cc932ec8afb417d6f28ac84f2b913c47cdcbeaa47a4f938bbd5a296ecd65b08f579086f145983c5795668ba9c57b28afc3caa56556ed7c8f3596c2b35bc36914bca8f7143)
(br 115
(pk 9 29 0x13edaf528d25ed9a3156d82d918ebaad6b94d3e495797cff6a17da929e1b4e29cba63f0fde4e2232bd3ed700c351a19ad5df57ac89c4b8a28daae899668955a0190c7e714fb871e32cf6577bbd2f718eb703d444a35d715e6ee998b46122cd131b235af0d9235904b2f9f13ef5f252cf27d0c6cbcbc367a4551198b2620978eda6bee06f5f1bab8a32eb681ea2d7d2c2364c2f7826ec1c57c5175c4da4a62b684b3c5967b91a64b08959e6ebf0071d36bd64c1f1f144f24275042370c134b3af291841fadfae0678f2f28d7da8ac49c525faf1bb3c04b52915927a65fab65ff20a48fc550ed4be12afc62c90970350ff0c0e986f921ad79352f138adaa8d43dee087d56e065f5762534d9ea6777f6f78030bb24e5a5448bee698f56c8f56f1543c7e03afddc2302649c303cee03faa8ce59e434f8fea811e2cd75967831a67cda98af0900cbaad8f3cb3cb2ae43117764f94bbcbe5b05129a5ed7984e7dcb345971135bb8f128cd8f2313c6e05db2ce31f9e292fbbcbf63)
(br 120
(pk 5 13 0xa5e398cbe3b8db76f0d4e1735f5013576957089dd6a3)
(pk 9 35 0xccc9a6765ab66561218f05feb3dd35300c8fdd8a59b5550e55c53586d878fc1b314978db2d26a9555e2305de101565916aa189a23628df562186f15ea1fc32af90ee36ba1feb9fb1edd83032cd8499515522a4e7cbaa1ddc25ffa69b0aabb9755e71569fe0b658ee867b3591f2db91dfe42da3f4e14ee48f2d90ddfd4ad67ed0b61b1358477eaca96ed4ec5177c91f7aa3c8eda5c4e16ca7c18b51bac931667e90d2614f92cc910c6a3c927e492e218ce711187f5b77832f8b4d39afb46dee3580c625a5de08c913aae28aa071bf50bb69acb60fcd7ef1ba1365443621fa8ac5ddf4582cfd15bd4b6adbb8032e85cb6431fbbdfe16d5cc54786dae6bae9a4adb4791baa12633090c5796d40de336544ea0b2134c9f0bba647049dc560b35a8734c4a86f0cbaf57c4d9038b616d5e4ff9fd069d4993c96d4f1473e1baa7641bab243f21ed31457e13864c91965cbe83f5524c6cba61f5697b81175998af316489d1e590916769eaee79504eb00d0cc209538dc33febe9ecc6476a3c9fb2f1b00c7e0de2866d5ee1a6d7874380feac13f50cae7b156ec2a5b28747dd6635f))))
(br 123
(pk 0 0 0x0)
(br 135
(br 169
(br 120
(pk 8 29 0x16afa2cd914bb2a777625ae3a2d0ce3aa9fbcbd192dcef458eaf5dff885ad9f57d8be556768c127b0f62938bbefb0bc1272ba1b94eee3606ddc8a72adb08dddf359755c7351cfb34519edaead49914ae370df8fba65a9c373ac22ea366b7714731bb74ccf1cbec64f9d4698240bba3e3bdea5d44d826a4bb5c8e28913587c33d4efe3b2cf618fd85237541a096591f3d8952555ba77318ebebe5)
(br 119
(pk 9 29 0x39dce3d9689b5e174335601bc72288df67b14b183f8f10f760916e324ff56188c2554d44c09bdcfa3df693c1307c85fb2218a925ec7b7110c1ead0447b8f5985c7688f6ff0a8f40e361348f022a200953be3d3a073fc5f14c527c6f5c0c8c6dd95266e0ab50cd79f1b3fc4e6e0e984e3dfa176090c8137db765b8c7438a40e7f89e37f0c319dcf67f40c9f5761e9fe23388b854e5f6233643d66d448a7b1989de381dbb631b864ee09c3c628cdd9668c51600c789ddf1581d7a7b511761e7f812de95ceeef89d9a7e933643d51173d81d8dbb1b827dc599167763ef39df63f13d3e5ba2d5aefa3065ae3179c27ecab63cf6f25e8391e7546291d595615e98421bd9dcdd4647dd9c7de409b5c0e367861beff50fc36dd837eaead1f077bc9272367704b1768efbbcfc75ebe5)
(pk 9 36 0xa7498efa73fc611897f057a03dddde504fd724fbfd446cef31d47dc3df5c7faf087e287e4e5ebdc7377510d669edde4506dcb17d41baa144d67efb77117144ed76ecff04902a2a6370d7533443aafda1e61e12a0607cb70d66e1365de21fda04533f06f33832433a8ff2cfb7f9265365b33b5c0f365def60fe4d4ee58af0defd5a3e3be770f44ec50d47f68af4618934745ca304f9403d5cefbb89c12cd8f3ecfb3f27c6c1bda3abd13546ada2d1e6636afa7d5585441baebd150dae8639f6bb9ac1157ebc378e7512b362b17610f4d6bd138d755df2a8d5395cc55f458e4caa73c3fb658a89e18ba9ac5f733c365f7c77c5fed0c5f1a291dc8f7ddef38d68ff1c9779a05c6b62951d2df9d9a8678b26723c4f46ba0634f38603dfe47a9a1e38a0189bcba66f3dbc313c533e7e2feece74f9df2645364664fd5756bd6ed1f2f4ee47c0e5d199df0a0a1999d5a3e77fd56c2e62f1c3d3bfcde1f938cd3faa1851f3bf8c66a7a7f87a2e06633a185dec622d1fe686b144f3e4bd7c2c65d99b44cd823744de3a9c3d77d84e8db185d770ec59ed46273bccd8293289faf55432c2552a6b0dc9)))
(br 120
(pk 7 20 0x9c5106de1e0bd6a89c787f693a1da9a75416cdb043161f4bbd9bbed34f5eadaea302d944a332bba8f235c5d534ceea2f1a8d7e436a37a9afc5399851d8269f8e135e182dbb34ca1da09df663c724cce4e8c26502d4f3b4e3a94e71329b2cd5182c3675f6ada5e3becc6673623d4c7cbad41647589c8ccac51a30a8dcf9ea1b3506ccca877d9fe7b13a8c4a0dc95f)
(br 117
(pk 8 31 0x2f42f63c162682f45d88e53ad26aefa1f4df674d9e7a889b37fbc303dde1a47cfa29c2ada5e0700b388c70bec9372746c3aa6479a0b49b25bb2cd7dc1b3578d7a1a47d5b4bd8ad65ebdc8f9aca66a1fe293871138363156a2d9403118a5f6f0d40ca674d5de834bcfaad9accc618b61f9b0c23330996669bc3433a658d8d7bc1114b3697ae829876f7ab1b00ca06ba03fc334d020b7ba4c5d6ac5aa06e7cd5069377162c2efab6716e987e914b361a8311ab46ddef0cd4a6734bc8f9df7630972b489a3145bbe5eb59a6759ea0c512ad94f12b3677a729ceedd668946666d510d1ed789a6b298cd4ecd3370f49b04ee36336ee576e89a337d0e67d1f1d58db07766e9d13fe9df6cc83f75f)
(br 119
(pk 8 23 0xfc6f081f0fc46b31af7806079e585ae56f739837b13288cf1f0bbcaa5e1ccfc3a86c57d3cc8bcc3ed53e5990c7e65784c6832ece4743f7d0dcacb1ef1b065cc4ffa15778fd1f3ddde47c2c6bcfa3636645e01802734987aa26505bbdee47e2bb943bbdf66c96e096ec0e7f8a5a46e35a3f0c3f7781dbb04b48dd478785339952f15b988d5aa310f4c79966e5b9ec8f6c8ca73def2624a42a231aa8c09b72a8bab044192dfd349a958320e8f1fbc8f7ded71bf5)
(pk 9 38 0x3f0fcc3ee29fde74ae13ae556c019b8775249978cc93a4479d69853da4121b358cd176257cd8c3deec81cd61977dea8b19b4a5f87862d98917d3b661b7aab6ee8bf229fc89c9405d9d1494daf84e9b981cba379f062d7299cdb314d8ab6978dc123361e073fcaef5750fc7436f52b1633e34f5c51d58d82c1aae5d7bbbce6be4914ca7ab61e8c88f299ac66b13f0f5d929e7f82546eff761f06dde750c9b9ded98dd74737a8d10cba0df70c9c89a3377abfe807e2708d8aca6ad82223419a6f2a2d739358cde1bbd96f52a4e63f6cc622545b1416933ad57d1578e58a4d5bbb24da877bc8dd39f740cc24ec506ea83f77753f4cc5bbbfc33147e8e2fa0d878cda94e6cb9919938ea1cca83786d796e7156932290dfa8f52f8c8fc345998bc3069480235fb06d978a6ca18869f0da4cfbc5723abf4242c7083732b0f6bc16f5c286a71888ebe332abb8598fddf437218f78db15efd58418db5fd44e5f399b27ae906c16e4662f99502ee348d869fefb5115533cfbeed1f)))))
(br 119
(pk 8 26 0x39617dbc96ed7b34527b56a4b4aa8926e2b39017b91bab697754fa396318e3ccb3ee17794de2ccfda93fe46caecb21b3da8c32f1c5625351a83ed71bbbdfe27f04564c90cb331bbf76513fdde8f8c7e18464930562571d199b91ec6071be9abd15b44b662891fec660998fc75af3e6a69f2499c4d581d3ed79ef08d9cc75637546cd19bb47de1bbca86174ce2b17dab71fd67247b19955ad223e5e63364b3118a994e2935763616d51d0043d770cae66a39b659e23388cbbb1b8c7072dc070c8e8a86739388dcf66ce5a8c52aa6ed5bef12f58e918e6af08fd5b33c6e1786eea71f350a41d55aeef1b1af91cc09ab7e1fa91e377909)
(pk 8 32 0xdbd5cbab78e29b6543dcc93fb300fc9c55af0c865eeed44ff049ec3454b6570b6a7ab64fae87efb2e91c3474ae1e9b2d2c61369c551b3309ad447cbbb546eb3bd96591d06c37c8d63d0e74e430df53c9dd5a633f017bb9c403ada8cef5e98ec3e53c6ed78a5741a47d2f61f21a8c36ad38e1369981993b5d4e9f1b30a45e69a4d43a3ddce6f51eaee5d3f790b33a01bdc3d791930d514e370609a743d1a06c0d072997a4c7e8300d4c79f535a0df6ef2dc913fe55b1990cf3855df4792ca89947411154bc6c7e737a98c5b6ed7c636dcd)))))))))
(br 106
(br 120
(br 102
(br 97
(pk 4 10 0x4fa9cd5b5a9172f88ccaf3b7)
(br 164
(pk 8 24 0x5cbd2f43d609d4d4be4f853125b4651f98ad8bd2c164574c85130d643bce8c462b35156bb048ed606afb4d6a4d60b5e90b3623f1896087c4af217f8ea93e5ed3b3da955690c7c8b4aa85e6ee29eaa41458b566ba374d9b62f11b9336169e3135dd944b5f737adc279e66b1cb6525b5e4e2ca2374c8ecf21cd04ce68578d9e4738ba62379c040ac12c9c5d3215bdb4e53ec22b55dd)
(pk 9 26 0x189ec56e7bc8e3b28cb8527e23debc463561b949b2d7ba663b44bcd9e9dc60c05d3612dc80bb9ba5247f88324ff1c05375ed97ab0eecbde28c2f14e4387b3898bbd5b62317bdb512429ff69de77a700ecd8a8bb3cfead0bc4f58832caa1d89169ab5901e70d735a8c2fc5ca7c14f8ce49338baaba0b9d249f7c4d6e70d0516de8b6fc3d06e32e65e30f5af7b30329568b5d373d185b891eea82deb9d892dc4e1e869fecb35b5c5a099e30519cad56c6ec2e758a262e9fd217c168cff658b45c57bce6f14bc659689588f11689b3ead73c9bc5e91d13138ada41de604d4e6a729f624ff35b5c569e9e365132fe039ed6f6ec62e98378f75a6def34bf8f609e2f3527f2fa26a2c48b8a9a9953e2d774b12c5e8a3299f1662d0c89ed5836b6799b89fa392966d7f11b35017b0fef633852c703297de6cb9dc3)))
(br 107
(br 158
(pk 7 19 0x2bb5c0a8ba647356ec9f33594b42fa459b86399d7c4cf29065751942a265f53a2d448ee6fe5562f58628b55b2a5c0c626ad43b3d952f6bdfd0815c89ff75033cb2b37cc6ddad9ad7815fdeed2d4908a5e6a5d7195e6e71e2140b3e21a537)
(br 166
(pk 8 22 0xd707687fc716869ed5af4f926f533826e6658ea0fd047f46f16e24072a39f397b4abd2041deee826b8ee24aecb1702f6a1098eef82f6ac13730e703e4072a6fcddadc8b0cae68ad22e6a04c4f33ccad2bd154b1cf2cb70a05512e56bab673a58ea6afe6508f344facca978eadb2d4484daecdcf0b5819e3670cb6745f9822c081f7b8e8bb49a8ad45d05ccc1458beca0e492d35ca8d7e09e36701ef437333f114ecae48132d8e2692dcef18eb4475354207d9e2a208667cc45738a3764278b5e23735e80fae0b776d77f741153e2b7799cace51c55d)
(pk 9 35 0x5b9e7f53a4b6e3a4b56b15012f85a21aad6ea3af3a48a6d10970be2db81cbe470b69c00a2adc3592d5a6566cbe4a753fa02eb78e31386c5a06336aa81f56328d6467f66c5cbf1353db3bc3177baf55a4549386c553882d797d4590e7544ca9c7c5be7cab05bce338c559f9e2207c89ace808ad44bd157516f897b9143c4b39f74113cfed7b58f1f0cdb8ce71038c85a14f3bab5503fae18995ccc22a0b719e76b9e280d9c2b1362f386f8b14e6c714b8a196b9c3399fcdcba334636714b16046518ef0d0114a11d7ad13679e1f3ade7f29fcc2372128ce582558af496f2bdcdbf90bafb3d852f1b9fcb36bc13316888c5af9f258337a809946b076bd9d5a16ed78a70c65731972f9cba817988c2822b29c7c5234f758df975aea77302670de62d08a5d5175e5bcc52d7dba7c3391ce467d0e72c2073fa5ea73289e713c446c5ead6bcb3786b77c77618fb753966293f86713dee4f851b996eb188b89ea72cd2f386f89fd7ab385e78817c088714e77356b5)))
(br 97
(pk 9 30 0xc2cd4932c73ddc58d7497d4492ea53adc6a3d56816622fbc994f1b3f7819fbd8a89ee82de71889e2338ab7c37f3ab779deb763833b17acc292ad05cf832d21e967ef05f4c78e6ef397cc50bd025def643ac5e19af73ac54e5db38d0cbbbfa58de8a5730d65bacca2382d6b5516dd7f73b64f1c9f10c9a5538821b465128d2be292e4539baf727dcccaad22f7d294b8a7263997e39b24975518695caa179e0ab9db839fbcef04dee2eb39cbf97dd34fb3c565adb95d7aa3da1762ac5672bbc967494224a11e8b3eecea6a89b1c45d13174f0b928e7588d10a7c4a63a9fca94a96d5f05abe0d42d214fef2a5b373278d9c4a45d13bfc36d44c9958a8dfc9231f4f5ba62a8d721ee345acf210ce6fdd3ce7a2752fa8ccf13d5338e7a6a1d6277ed35dea5892e705f8e4b0d695eba701)
(br 87
(pk 8 27 0x1b21b9b71bb64d7438d3dd04db8cef0c60f94fe656ea947f98e243a8f04621584d22fd18d306de2fb750a9f14b7b04966c9ab1044f51997a6175fea3ef0cad7f7d9c51f4fad3998af35bc14098ca9651b59e5e9867315e6c9ebe229051bf79c7ccd8cbba4b18b48cafe6dfcdd3553cfca28d676fe9e62ade7f055eb76d73dd6f9aaa9584356f56909fc96eb02d9425ef314a9745a1adb22d19d93d38f853bb6b8c537edd365cf046bc37bd4a7f6eadedbb34627b5e9aece1782b96b4a5815a2b7c574105af5b7099148c42b655a6dc0105ba0af5d6dd994ff462cef219d2cfe73b7f39b734ade2d2ba8c5c732a8c7dda10565297c30bdd3511979c7ba0495ac02edd95b275bd88f2c7f28c527b1baa9c5674b5686773ed)
(br 77
(pk 9 29 0x1617dd67bca8e7c9fc5056111b5ccf5fb78699f44d3e505fa3c551f32de1ef14be7fa89715af48ea77949eeb0168d96a711a8af5c946c581186de7227878fdedebda75139f4ccb752f5e6dd04d22b76cd6b852e29459638434f772b3a891fbc629753c733da2dd375adfb472b131dce73fd05c8ed2f2f186bcce4e63103dbc460517bd65a89d5acb16111895d37591de60202d69e19da44e5f3d96e2b40b75e50adda2d45b4eafd23b6480a105f063afb3ba9ae27a77dc32cc01629b60469fde18b597a01d5275ef35b5caaf4b6e451a7952ab0de64f6005b73d90b5c8a5fa31822a192ca818d3d46d7ef569adb7692d2ce5f0f50259fcaa36bbe204c3381cbaeb22b14f6b72f4bd5f07c732de5da278ef479ea40f2f2f769084a565f3da9a1480b7a1a59f4a9e86751b5db4b38c5ac310734f5ab79c6ef88017b078f7a243967ba2da5e191d5ad7a9ca7ef27d8ec87512b79ce4f7bd35847a353bc31536707b2cb8e69f51b5cb7b2d117b5fc740485b4bd752f95bdfd34b)
(br 74
(pk 0 0 0x0)
(br 166
(pk 7 20 0x3fe297a14be8152b5c5183eec2ed28bd4b9f2f42b484a5cc5753157c5beba88b5bbaec0bd8aaec73bd7c4e5fadd5903f83eeceadd4fa222d005ccac17b4f8baf1ba948237712dd8821cd1dba0eef9ca111c67dc965d004b744d022b0c8bd21129ca3969e221d2a065488fba29e2d5dba8173442462cb2d9c45238b97cc5aa4f90446adf3)
(pk 9 32 0x5d75839a56f88750fbb30366897e61a71c51deb3429e2731cfbb3590e5901dddb8053082b1f6e966555444ba80b76818736177c1bc352dbaf734c04dbdea23d59cc8c414e726f1959a736ebcd010dd1273b37817c310853c367c8a5bbc718faea20d6534f581a96be80901dd65f3974ddf9d9c2f6ce3138e2097524e29673118ddaf6597acaf33c69cd2787baa72ebcd46eb35ba99ea34f99bda2434fea73593c28f9c0eeb4b3add59add18fe6e1803d87cb67c5c34dddea8a025e85229eea7abd6bcff3ab21d45acb3e892f59431888aaef5241c71f732cefe3768e2e655eee8d7965d79a8ce1c5ab50228a8fc7129ac8436f965054a88b1d677550e725f5eb128153b5f178a252ade4acd9fd1c143591e4d5011ab96dd14f96472e232faf7142f8382b5d245fc55e899a1ce2b39cce7e208ea2b33590998fcea1dae71de1b993c502278dd5ad127105a117764b358dd5a4b3e5f7415b9751132f1469ec5e70df1398a932bcd133935a89d5aed25d667071d508bb))))))))
(br 102
(br 124
(br 112
(pk 8 30 0x6710fcc8ecf1d66cefea5e696d9bf5deeac3d128328eecb362e13cef48cbbb12dc876691b2437d195c46bbc6e17ad7f1c47f6a4a790ac44f4fbbd97bb32db263b9cc4f37f91e4e1e3f34ff0356a26a21e8379fdd59ab6683391d89d24a8d2f3756728e8a798687a723ebfed34e68fa7f0aa52021fe0272ef4713d967503fa1eec3d0d3a99485a4a8cb964f9fda9cb6a5996110e52c1f39d9a7f0a1452c717f6382bfc60b2ce6fe9e373fd9e87aa978d45d953b6b4ab62739f312eb4833b1d0b1d921cb149b29f1fc64ea3ac4d507234966c8a44f74c6e0746d541b3621f9f669d37eb2c5227f7897e7a59ebb2808a89d4a31057b)
(br 188
(pk 0 0 0x0)
(br 74
(pk 1 0 0xf3)
(br 97
(pk 6 24 0x39a6f6a63ef4e25b97cd6facd8faaecf43b2b1ca3926021e8cb4acf35354d2feddb3454157f0b)
(br 180
(pk 7 24 0xafa4303672d8eca313ebb8996b3cb86a7321e7cf1a9a8b4b3c150132dfd4b90ecd159ac8a47058ab7f87f5ba9a0514f77588f17f8157d4e70c86cb888c725f799eb4af4cde421997173a9cd654079ac8eec8ab5e94d1f6220b668a9bf087dde1dca921c34e237e27651dfcd4e159f6d3fc6709cbe5ed148bdde2ff9b34162a11)
(pk 9 36 0x33cc43f98c7bc6cda02cd69350544ce97651e53935fc4f6789784614cc044b6c90b288f33d014b7926b9ce414e79179d416719f15ccad99df60621f12a8a26571894f4b45202161897287cd5519501fd15a5e06dfcf9954e159b2024054e8a97bf51ccdd201bd2e7d08ead232a5a881dd90553963017f29414d973b6e4caf48ee464f2c113c932f1890a8b09d55b5399465cd39f3084f9fbc32f5297aa8d5a17ea94154e377a7362787a3ab52a594ae66f9826b29fd130579a0e0233f99ef765456e2022b23815e55c4788a485695dea25c3a9545139aaf86549808ef06711534eaa473c685b425a1bd02f794ae59be9855fe329445672a7037e6cfecb3b22b21f1a82678ef4f34b776d1395c7f7fa98322a1102cecd6132ca53f995ca7078b9c4b73f899cb1ff9c272bed050691aae2b4b7659b7eaa87a256cc62472f94efe4fa98ff4477a1bd202697f2e478e7657f12d5253394048ff3920a320bdeb6631065fcf384111393ec3fa429f9f3084fdcdde8c5825f139ac93b124e77f6dce3a5d59d5df1287a471895d3ebd66dfa4fc048f54bcc146a5fdfa5c7f5eb5777d))))))
(br 119
(br 166
(pk 8 26 0x233a424871bba6d7853b52f2c9fccf8f1899477f69d38fc5e386a57e9fdd33532d6bd83dedb78dde4b27f05995fa19e3795a6a726518bc9dddf4bdd341a7dd4357b56b3d3e2d0cb5d46835b8ca830a5695a41f4d94b23a9786875afcf14fc4222ca156f3f89e3ac73a63295b9e964ad279d371c569f02ebcad6bdbb38e27a7e0d9e6167dbcd7f92b484ce188c6bd8cac7149d80e96623ddb873e08a3c8f19c97ab5d42d5b9fc2dda1feb429bb6531daf8973859bc88c62328efe2da7f16f82568c4ac1c197f96f04d1e2d7d)
(br 160
(pk 7 25 0x13e7f73271dec4f5bcb33099dc4d0cab61760a70c0e0aea9c33fb06225582984c5bacc1bc0ec5e2a2e6ad27f81d8bcaa70dab576f63565a698de1bf714f8feec9f29b46679fb5eb4b22abda7fa656ebc6edb63565a07d6bc89ed12cd2cb5e3d8378bb3c409fc4ad66f0059f66bbeb32ca537b038658be498ee7)
(br 153
(pk 7 22 0x33c5d8925d45ae6ae7c1158946b494417f49fb134b1ca58bc317d34b296232b9c750d9232989c4b9635b238373c57b70ca14b315bb8264d58c4ff74c16cdb28a5b30a979a4650b2ec8e034ba5e5990996597c7f89fc189c5ab0a582192989addab42913dab62f56cc17f126f290af638be9e3b28cbf1164289cf3b9ff9c19b9f12bf4a446c5e53071d1991750ec737)
(br 163
(pk 9 27 0x7d35d20597128e4a99a716bc4f18d206351712b4482f1d5cb3f9030c6263af8e61329a8d1d5beab44a2aa3d4b360b5a8eba513390dca955ea432bab4323a8ca7d0439ad3296ecb6a417f2061bf8e3e826d122b9aab5a91a32e11aeed1f82352cc3ab2a1667196956640d61430bc599f64de35d120d2a1886284c73906826d12cce32d28b32ad046589cbb1bb3a9bb6acf38b6c7e8669726104c598c584e5e38133fd47a91946f13c5eaa299cd2b715650cabb612c95c62297b3c70710c35c31f4d5876b28dd5aa215e94bb39351e209b0822757b606b28dc62cb1320998e39c3bb0d651b9a8136161f195bb2a6963b5e278d286f1399b7e218ca355a2a97604d864de35d12189ac4c6b8bd46aa24f4d286d4864b289887cae797221e7a4de62f756891f8a5ec65069b271f2ad6135689118d717c79e5c31a9432c9cb3489f9026213966bc8131a16ba862d42b1488c43423706f10f0f965eda241ae1837d38bc8f66b338a965ce63a2649a5c2d04c15514ed0644f1710f52c2a2169b98396da6a70d46fa74c20b1b86886623eabb3c4656bd81ce185)
(br 188
(pk 7 21 0xa32c958b66c2268515adecf0c4e8b7c5e597b0ed28d5e2465e9865432de62da329d9dd099e432adbc5bdec7b3b03b3c2f44d4a216bf48ea230a3ad3d01c1e44d65c8cafa63b9c59a3c0565d73d8b49f3a07195085cdc3ae18773c546d96524cacf47281f51129d1f8fa5a5b887aecffd1c8533d8976d0ad34ee12a1188ac1a463dd6c75d467)
(br 165
(pk 7 20 0x7e8ca4962fc24fdbc3132f902fcf0733e4cb2c4aa3fb540bcdc927271c12de4675b47b3b4be958462da6a3b5bd5b10dfa6be42d711f87e6ace23710e5eda6a3443d12294df178431b9cb6ea5c311be84965195c9aaab3dfd56c622b3bba8fd388d3283955e4aaeac3b7)
(br 135
(pk 5 11 0x7b14966efade7d69350505df4685c2c650507)
(pk 9 27 0x4f8253b23b0a7cd9d23129e19bf22694c5ae736e56278179253fe59599c17f39a763ede88db42ce7ce8d56c23eca77dd446da7d44cda0d2cca966a26e0686072c8567785c8f66962f6503bb2279657a540d2b6218d6557647edb5e315e94f2b9736e0e3e91b12792910dec1602d8918b17b2af40ed797a4f3bbb2eadacd0a790b95f6ec10a2b2c87784cde24dbd15bdf4b7c443b53c1b9a057b6d3cb9cc744db524d2e4e9b72a329458bd7a9179df0b2b9ddb36bc2a26da70c7456ea74c9929b6b355b29e7169312db89f3e52238ac1ec402cf6ca5cdc158b84cb566cba659b9c62c277653b1bcbcdb99a157aec80ea787646f18149e21f4bce18a4693b05ebd7646e717b3357aecbc887d2545fdf6d04a722fb62313c5673cbc2b77576917b5eea6159095b5cf6faa27ce89f3ae71aefa26043bcb1232d50387e546e0aecaf5b73caac201d3ebd4cb9c5adda3d9a1d9d50c744f056def635d30ec8d5b0ca5d845229e3eb289f2429230a329b8fab7b6dc421b2e2f035f117493b5bd5b62f66ce22323df136dd4b7389dd9474939a099d935217b343be52f2c8764ca7c756ee42327def1205cffd))))))))
(br 166
(pk 9 34 0x111124ed87c174edb3de64448c62e64b30d28eb4e389e02674d3ae3dab92fe26badd3e6bdb6b12cc53511cd9098b366fa6cd3f8e8112ee6446606279480e1d4fef12b9f4925249599c713c0cbdc1bcf6c3496e1876a34f88ef41605e2977078d1b2ca92b9fdf582d7589f1ad6689e6524396e7f8ccb123a6dbe227921cea6578cfe3a3ae68443382c63bb9b8f65a28deb688cfe77659f8114446fce3e813d57e62a527a533d38f6152d62831d86f5a56944862e4f10ec68734a0b9a148779b1189e653d8ca90ead0a4b73f12cb5b63de69f183922dccd94bb99ad7e70963b356688c5a2794bf87f3e94e244194e963f229a95b4abd11bd9f4c71e3ae770cee1a3e11e49c99452f8a949256c188daf22bbe312b8a6de03c4eb5fa6b452657b52e69af3f9946b9de60bdd80ced41b045589e491cd4ee4b4455a6a467151685af63d9fb120f79c75bb5f)
(br 82
(br 97
(pk 0 0 0x0)
(br 113
(pk 9 33 0x66432b3d279c777f78cb4994f8fa9eeec7f88be2e82cb3fc0e3f2a8c8d93f8ce335dc9e1ab72e20516866f419da8771dda92f8579b289c6ecaafedbb5a9e394afced79c46ba7acb3c47e328cba087a278ab3fc6e88a18671bb772b038e494f6213fb511bcf62b0440e270577cef54ff38a7c7dd04d54f433d6ba84feed1bd9ef2921938d53379ddcf063bc04739b205444b432233898508cafec5ed68087f80bdd28b302cca7b61ec3e31cf539c330fedda4c27f80926a954fee4a7f3294729ee263fb9bc1cc3c6213af45784d930f9a026df48567faa3bc4f7287f4369738e538615e247faa1fd0c62c48875472a021bc3f8ce2be6f2aedcf627750ad540e711a4fb9d5a310afcc72aa81cf3b769138ffbd0a184eea0a1be20751782bd4aa4cf394db9fea87293886770f6943948af62a48a7b5289e9c7b8094e34430ac5ba95568962f0c695e670cf679db89c2f034b)
(pk 8 34 0x239ece73655b1cac4eed1d4a1e839f778943757a910e9d1e15ba8178bc89b866ef3d3da4adea7a9625c04144cadfb75165bb22710cff03a37a4b5d11365ac6b2587b54aa39c6fdb324cee828f65a9e87a7f4b1b9b2b785a0c0ed4381a59fd87a38ac4bdb87a3fb91ef34ea0fe8633b2924757b56cb21a9f73876d6ef88c7f427c5ab798f76f3c6e235edea88e7f6c86b41d5039ed24d90f4fe4b0a7999603a4f89ec99139d47b83a3006ac4c77f4b77d25e633a8ddbf43139ed0102c8f9a0f69476b7bb2833597035b762527c60a27764e54f40ecd1d9b2a551a0d0145)))
(br 180
(br 54
(pk 8 23 0x1a85e259f5e347c47d4c297f229f112d1f2156c34a3927fda67a3ea58a90adb569ed5c2bbe82915b5f1551e8c70c84e9f5322897b63ded51d280d4b0f192575886cfd1be9c4a4d747ca6233287d93f13fe91fd46eadcead62f493547064197e82a9c4ec5efb7a5527c293161f799955a52fc51f368f44b69475ea8f761fd1f0f48eef9955af37c57cf1bc761e80ab4d4caf314d7d4eee202c74f8a480f391c775fcd1e60be59e97a94c3dbb738652dae532bbbebd12d1f0d568faf35f037bb88c47dfdf11ff35c3)
(br 14
(pk 9 33 0x190ef6c48fe1ff4bfb0f31ca92389c6709cc4657709c2d557acd2d11f6acd99af105dbd9e4fbe60cfaf56a185f9bd46a7a01f89db0671fd891f5958796a7d4af32dd4f45280b9bd4726f0fa3386911f7feadb59b10fb81b2ca90fefaa77fabb6d86ce25acf6860b02d82d57a49bcb7a31fc647bf895aee52e6968f7015346aa73a8cb3a81e6aa2f437d576529aed80f1917228337a2f4f7b959a809aa3a8cab06510e1e4718b3de65a45176da18288ff110c2c19ef442ee14b3554145c4f3567f144bbe7731dcea783de7bb28f98963af45c7bdb11f6a3eb6f9f0810d2f72f8df111e9c5c757f304f6d4cd0a169abb88617c0c19c78cfe5a0b529dcd4848a8f8bb6d7aa953d125e645350591d9e2ec12596e194373d1c44519abdb3d26f3f90a020b5e9fe472dcd9739f42253096848e0ce0b7f67bcd5a11decfe63b9c17b60a798c8f37ba314f23c0447f34ee5370c7b5f)
(br 159
(pk 7 17 0xdb18d1966a7a66a3e8651bd8fb243ec9cd88c75519728cf7878faaa5bb2df12ccf62a51f66c462e1929f378fabe2a5dc294871889c7bad6acad6395bd905bc8c76cb9c19f343166af86263c919462ee809c37f)
(br 61
(pk 8 32 0x2c34d677354446bdd88fd2b3423efa4e18f8789a753b9b2cdd286a31723aa8d674dd9ef68c770c7d3595c4edacd62f5191d5a3eb2e241129462dd89e573b9ad46aa471d386a71907d18b35bb2d7935239e2196b9dd0ca4a60b7206f1dfdfa3486d29a9d5473e23f0129fe2f334833b58ba8c744e5329c453107a2b3ea3e771fdd45dce70c4311f19f0f518ef90af687d1f7482ca65723a4bf90984e9dda0925a8f3f1a48c46a566a961e32bc8d0a9f1b9bd878a5cf438f65c53e5ea39f0533edb519ac052c7d1f589228b82d2d9acf405e677298a48ea35f)
(br 109
(pk 4 10 0xf67d6d7391c5a531d40452a3)
(br 139
(pk 8 29 0x1ef4e438d4e79952f6947d463d908ba8db6c488fd52ae785ceba819e4b3fab11f1974bf88f9274a02cfb117af34bcfed5a8ca6db1899be9c19f9c30f44c4aada974c92ae7af4efab82df115597cf686ad1f771b5d3c5d467f0f4aef6e71e3ed467a3edd9fedbf3044d43267af6b37378a240f0f5b361ee74bc47cc4d2fe2e53a988fab8cf47ef41621770c4eee50339ed1f2134cfbe2cf11c8fa7d4e433eb12079a70ff327ef479bebb88ff39561ab310ecfbcc162978ea37391f026af4d6a3c4b7619daf87932088bbccca28d0fc73cfe247f487546bd23f542d23ecb3578e2e530cb86341910da54416571751864cf75f358a5e7f195a0925a9e39fd7be447de74e0ebdc041665adb433fce1aa91f0f7b7e38d1954c47ddeab)
(pk 8 26 0x655973b36ad68d66b2a182dfd3e34bfa38697d7f291fcbaf47d77298fbfa8fbf49977c4f3ba49adcea3668eaab6c5232154c3d656223f5a19433a82ceefe9f3cf9ecc0b2277d2b82ceeff87b34329f978f2774973af5bb78ea719c7faa6a622abde788f95c8e11faa77c3de66db54fb3dfadb55892facf795e8fbfa3adb3ce24793de929738ca7b738c53ef2f367af4ef5708e75558be9aaf45d9e193b8165fdf562f28627aab23a26231767bcc6766b863cbefc55b4040ce690d5165e1e2e26b689e38b2b355a898c4f686cf356dbe20b1a5ee0277a5)))))))
(br 113
(br 139
(pk 9 28 0x670887bb6eea9a5fdaf2c98385ce19dd867512b94c7f9e69809e58e6dc99c3cad70c7f726dfe2b306455db8ffa4e1be2d7acd0661c1dca2abfbc7eac126b567547384d34e3cea9270b88e79c72bdcf36ec736f87ed1d3652f9c30f6c26382daf38bca9d011f915a7c6b36899f07e0bc64d25901be7dd3c24c985ab6bcc7739d3c3c69f1e02b3290f3d26dd956678f08e9fe6a77b738f7012ae7f031b4647baaf27f3a95584437f599579c57eac21bf9534e5580ce7f4329acc598cf4361fc27f05b2954fea9349f97c4ce1e73c046572c2636e38cf987c9e28358f8c43d78eb01757664a2329d5540bf763ded41ac7c67f2aa9e95f3c0ce172229ffab34d3838f3d272312c9d416bd33dad54d2aa565f2abf914bd1e8ff479bc3fe7a4b082c8a67939b7f1cd3e4d34f130a443e75699e72fe6df17856a1932a96ddc36105754f9e6f067f8a9c457b0a69568c4339ace2a672f81c5265298d)
(br 159
(pk 8 30 0x393f649dc2193d52cf2f80d3f64a1b1797ced94e188c1dced9587d137986a9cd462b4f60b66d35a94909965aacd97d876e6ba19acff496d864a60b22b2d44d433932072ab65f1652fa9d2f6bc5227cd1b7152c20eef0114b9af61ed6e2cf9d8bc0e70c2ccec0ee6f6ad013e98f5a0adabce6c8c4e1bca266aa1c4f05da65960b79ca7b0ac44f35659e532db156d5b5eb32192b5ed0cc714a021f5326b0711bf8bd553e9dcd663d68c792e762f83)
(pk 9 31 0x6384cdc97d3cdeaa97d8bca79d8551576e5688bb2ca573b2dcfa89b36e492e189212a1832e44efa2aaa5dc2770d9be6cf13c4310df6b4696acd953894ee3ee10598e0da2276b97c776afe8301e02166fab11dcaa1d9abfbe884647d808d5f98388d9e065f6f46bdf4933e2373b3de680b3486344f29039752d66cfaecd5377b76d81f5561e8670766ef9eaab5fbae0b2b89cd7830b5fe56f3b29ab149b2865b9e2c3c39e73b2b58e08d544c4f059cfaf166e195d4e7f88dfc7e15a833b0ceaacae7d7215fc673e44e1cb36293e9d9587a0b79c77682d7b35e446fe3fbfcaa0fa48a19b797276c21e8c44ecf49bd27e0273a9e2415aca5966a494ce1bf8923113a5e56b2bf94c322ec52db88d3ee98eb7b54be13e7897bff97ebcd017b24854a888cb3427d24ecd13aae06554f9062511869ce3263e78a4437d10b9096038421be82280b37499e42430f5dc05864d931d135562538a1b497ca6a2270d2276b98e7bc4a19f6a9a69d878a4c4c18fae181cd5017fa5)))
(br 111
(br 48
(pk 8 27 0x2b16aaab4a51d9fd5a10fca953e42ad9c33951aa9b65210f0f39553644608e24a72429809f139551490dbf483217773a988657c748f48f0ec645a3f299a49f978fcb2ada8713cbe21b2a655a7111f988f7242531766c4e6aa3405893494de95451f39d53e5a86aacda88137c447a416a1b596e7facc8b9ab2c112989958b9c239f689658388607d46089b2cb70cb79f8863aad6bc4608a0ca912be2537e8bde8843887f15397cfe711cb485ad91cdeb04640f9d4e66f93793e4f3e2f110f5e7c5c319ca68311a8c523234e70937a9e5a2acd3b6b328639f30b49944d244f5bd7a53c62ad9fe342af4480f8bc73f110c7f2ebd62f56dd313d46291939dc3538667a33646fdafc49c93219c32779f04cebca54e72426c5e70cff534180f5a149185)
(br 164
(br 159
(pk 7 24 0x181f398f46ca19cff31796e5c7ff90ef3d2f827f7ede17fbfd328f819469f74d5b39f30b5a97ada460ad7a324b479c9d44e235766adb2130ce08d3d2c69c3fc251a4f379b499538f44b2fab847ae1777)
(pk 9 34 0x3b79a02b79dd1e77c693b538ba3dcfe44f119e5c8370ac7cdc0db356de5622795c354e3138ba6a7ae6f2a546155323a252d556e774dcde54a8d4d4b1d6f47654d809dc73e12f8ed636f03a352db5d93c9d9df056615590eb72d53d7379e6a916eae05b92cb7490ce2e7599cadfe3610f4eebd0b321ade235389e5f2d167cec2a7a1e9dc5d7ae6f07a7c1316e19cd66ac1044750107749d92c5ceebdcb0f19ce97a4b5fe2a994eec2194139f56c5348cb1b7863b8aa4112d51877d338fd990ec4eaa2ce8c1cab21e5bc761daaf902f218d06d881a9934c9e2cc1e3f246271c56c1388d2158aab0ab672ca119cade2061c7c60dec144c84770d5197aa9349773b2b9bc752ca30bab8ef33b179e6b7af9d312e7e0232348b4765f04c47ae0a31b3e27a02b12bbc8b34ca2678fa6ccec5ec3cbe9615d329f74c62aa5f3b9d8191b6f78827f0c7bab3ab6a9dd33cddcb261adbb225c966c1a5d1314e4f6d2cdbcb7af8ebe40be0232793b06e093e4639e73f))
(br 89
(pk 9 27 0x2b192939659fc154e65b043207d89569b2e73b3fd1e14ebb178b46c8ec843945b26ccec6753d1b2c4864a71ab789c19f5c6527bf8d9f886d138b40fe704f21eb73ff5f0f009e1e6ce6c191d9715dadea8158cadeabe3e99af5a86608ae76d71cac5e1e9fe8f1684ce1fca4860a77ddc7714e49d886ff2037a0ec1c976f0ae3c3fa64ff487840d5a292acc278b6bcd5a70c15559b04ce2314eb9ceaa23038ade62ac1339326bc4f378aa654c91c96266489e6c9fdce2710cab321cb45d5b460641cf147b5d4e29cf89ead624d978c5a1113f248621f3b0f3910eb446149ce86ad638fee20ce4f83a43d5aa7a23388d1b950c73e580e322d47a6408c878b9d9b3b67c4a753187aacfa37ba09acff4306bc9539cb8198f08743386248ce993ff9cd9037b884c8ce07b0f3fce73646b963951e70cc77c566499d559b0135b88d3e3eb325a01f43a342604eda7f4c838b7364c766cc3c9789393281335accc263bf87dab1fe88d9190672f9cc3c2dc4ed9976f1ce0faa367cceae8d0c19c9e2ac395ce1118e461950d627f73a0c4629713e35aa68553a865fd3ec3ddf0b6940cfe4ec3f96dbc5707d5a03e03e32ad13a8d1fb686089d)
(pk 9 35 0x65e3c2ae1e632ef90e1064ecd5dc57a30f5547fad38a181c7c42ac4e582ad7395c33a3c19c051d908ceee86491e8c4a9d528d4414e5968f78c4611033f99dcb5323be2f0aa0fe67770c3b2b947e6230d6eef1b68b54e71118a59b51a0c642daa3a08a9a01ddde2050298b44b179c34189e979fcb2f8909a94c7f0702d6852432b9d887e605ad80e4602a1d3852e36f19e8949652727f32a0e8d4f4c819c711b9c4cadd967f91cd671f56b5c9f118a69904c9f71132e19afa24338a67e0e39c7e0ea68e8b43fd1e755bc8ed72d03fdaf0566471703e8f3075c37f6f1d2ddd90ff822d32d6e7e8de339e7ccd7a3321cb7aa36557a0876cca1990e729f73ac5a24cad72b9fc5f32cb8fc9f2d4bcca16bf9c70efcc16a7ce8fd443a5c433b46f52061dadccaf33c53233a0c6ac5a4f0d973a9eabbcd46831494dc328c5243e8258b9db440c0c53e3aa2d589ead99bdce83615708194c52e223191a490d1887a713b92c3b3f0999f538627665478c8b8e9c96f0521364e23b16f3a65259fe3b238d5687acd9a89d468606474ee5491ce4557e33aa5b0f51b3686272dbd))))
(br 135
(pk 6 13 0x154b5066b8584f891fc7ac3c058cb3d947bec812d52d6b2a886830b668516f6b1d41acc8ab04c3fdbc1d01)
(br 99
(pk 7 22 0x2abf864b2c229ee49fd492c0f4bf4839433af8a5e0c988433a4f118c4b49c9d4452f11c4c6809edc4eec827adecd18b6e19cb4aed6169bb1d496dde749feec9d9a90c9cf98467f071a5a94bc10467f1fdaf483708e39a1693e72f754233fb17989a7ceb4389a9721ba4ff35b5d1bcc7491ecb5cf066a45a697f12eb5111db342c79864f18d4b11b9dd94966b6f01)
(br 71
(pk 7 21 0x4b78d466b3f9ac0f25acd21e6268c4a88896c26d765d51eecc87f4b1910bc8d297878c4cac13a1324b437c452dad7a9eba62788d3e4551852de78c752c4b0bb712c1c0b16f1ac3c4f6d65b3cea5e78d944cbf9ac0ef11ac75348d31c62a379b5ea96ff89a8e190d2c59858fe656b8ce05dbd97ad1c55a0783)
(br 91
(pk 7 18 0x13e6a5b52cd27625858f79ba96d0668c62cf22bc8e9b42d45d4d23b830f7e414ea1dd4ab9a49f66c4a8fb78c59ef32b9fec121f1ec9c0b013596fec9df0d30f18a5ecf519b42a1b6e3d94696ca18e12de0b888e30612ceaf755d935b9)
(pk 9 30 0x706442391af689b2d2cd938b344621db85a763929e2575aa39d24e354723b31d66b111d699a499f69ae9b9e0c4b35119fd9acd884ecea023b93e562e6f6789e65adf88ce8493b119dc2ec8751fb43b738ced72bb765b412e9045e32dfb6e7f88f123944f2d0ec29541c3ada960339d2b638d4cdcf8e58983ad4a8decd7253fd1e6d0a69ec8b33d9a88d3ecd8ab2dad0e93887ab368f2775451d6b5e347f8992f3947f1681c4e4ad34cdb573c1dbc496b2192cea808e99fb745189212cbbe258ea0d9af263c924e2f389b223aa24d562f41a9de59b2f2aa2ab64f9ec968311850ce13278c6a58ecb955b791ddba02ca2a9a92cea3d9b22a9d2f1ca0a16b5988693a4b1c82babcf6de31608958791513571ec4ea31966dd2754b11b366925791384acf596076baa219cb6e19c327b32f6425dbd5d01f300d0cf8c75469625b913edd5a8303d2f119fc0cbf832db8d59635504a9f18d75c6bcde3f9d44d2f4b2b60d0c19ce50b))))))))))))
(br 60
(br 158
(br 139
(br 124
(pk 8 32 0x11efeada5eefb3c85df4bc16ee2f3eaa2733ce9648f310d0b8b318e793e351c42cf497861d9f813fc9f7523c2818b1c116dd24b29794f3fc2e74367d1449216506f1d2c98e1ad415776dc9e15a2f689f5578bd88e13cf1db89924598c73d0c4978fb8137accb765a7099ec113fc526386ab65910e21c665f113dc42a67fcc103219ec8236fcc599e33e31051b7a5fd967f9b862f31525ec99f691528454cbc93ee67d6cd4471a679d249aa26639cf6e357f0a9dda40f10e5bcc6fcdc2925fcc90c83d673204f74cfa3cb23110db5ee59a5f7a6df993ee25bb2d021e8b5cee43ccaa289da40f4096ecb0d73829fdf45720f62651310b8c5dc5a0a7a2bc89ca8bb285f69a5fd1f)
(br 97
(pk 5 14 0x679fc63e39a085e7de19a8a8550db73ad09637a346dfac2c427f61eee3fd519656298b)
(br 86
(pk 5 18 0x15dd61e8667c6bb762f7c5e18d4a4eb5331c862512f3714bc321b0f1720b9d54168b)
(br 121
(pk 6 13 0x63a7cbdf1a6a7733e48e6844bf12157bf733c72543792f39d340bc0bd235638e6ee72dafe210d49352a5944bdeca91558d2a65f32b61a470f5257a0de703f1966da6bb7)
(pk 9 29 0x2aea5b4d715c6b3c574513f947522adc73252ab53ce49a90b5e9ee1a7b9a98b3056786f30f05548c3c6edc0ae06f377033b6a8882cb496d94fca11c6b4d2ab6f3c33a81b9833fc459edc19fcc1e69035cc8a3382cf7c4a3ca8f60f7dcb92f1cf6b6669b3de56277059528418d8b9c311a4270dfc05770af123fd522a7db5e6556d92a061dc14348ba5e61e8ce3d973c64c8b86f2a594f19fcf2aa4dbf71b7a44ebd15daf0f1ec0f2105aa8d3dee8f624a99e8661fb71efcc8f1628abbc6476d173594cdb98994fe54a2692aabd36fe22a0b7235b4132b0f77d3ed2e639d0331227a6b9a7b2cb712a057a50332bb8b9c3197e228344d254edc00225a07b72a27d662561e55db86f072565486f896d9dc43e979a9395acda5c6b27156250bd10caffa4aaef46705651771c945e56ae5bb58941df0aaec72a26f35115aa5ac344a0b7e8ab5a7aa970df699f7a53e6f304dafef667bcd7a1ba9a8b49c955edb7f18a91b814a9394944c27a39929cdef63779950d381e9451ec7bdad4be204c7bfd11494c49150ce718edc7baafdd1f)))))
(br 125
(pk 8 28 0x66c2bf205f282d62d202f95fc0aff02efee6ca3fa882c14b615c29fea36922b667b493b6d33de43562daf1ab67fa8ef4a786b77c7f7b228134fbdde64353ea8195ff6dad093ef2a382a257f33cecc3dab56dd95191f5d987abbc815e67c7b47b2855dc7b42dbba39ccae64c76bc34e7ba2dbc3538ed66aafe6b6d22bdc8e04c995cfbb1e7313bc31b8b544d6f71dbfb6a9da0a057aefa269f3a791d135eed989e89bbe70d5b0534d1e20892b3356f744c46eca7de59ea36d23e04ddfc3d4eaa2916c1d175510959f6e9ac15de9447c5d9e1df3ddf2c88c4129e6991f557992ad8e90bcbb7)
(br 115
(pk 0 0 0x0)
(br 161
(pk 3 2 0x47d0c7765)
(br 135
(pk 6 28 0x1ba0b77d9ad9972a13759e53ca85515a68bb0f104466b53a267f6d375d43fee93ccf817baa9a94c3414e73f4670267f398a51f)
(pk 9 27 0x9e3bbf8fe36dfdd755b3c48fe3383382b50b4ee8e055b9550a3c4772a308e1ec7347eb15bc6dad9b9d878b462d4eb0b36dddfdfacf3a4bb1d4f9c55b1b9c9254f7e82c32f76955238e474efe4b829e151f739aab620bcb3f6e1ecd6a2a36d2b91f7f1ddc829ac08f22b9dd1d55fcb608c28824297b66f73a8a4e653352b9dc4f56c8e7b678b77a1e5cc6ecd39ce5f131ce2236688f4c88dec623739aaa9e47d113cea2cf680bcd2cb57f4fb6ecfdd1ad2f06f10fa3dc0d4e5489a252982c691d403daf6a99c55cd82e7517f36cb82d3f542ca051353b9939bf9151e5b19e264db5389ad70bca747d4419c2a3dfdcc7f54915dc23eefb70288a8f9acff1294dae42e473334b7faa307ff2e6dba08bc6a6b228c5b767d53a551ac8a3aee3d909c94f1a82894b729bb8ee209722a3e23fd916eff02eb9d8189d82f1bbc6a76b139ab3dfaf22d90ab6a3bd0a3559d5d94bc5b4902f6b54168f1887aadac423d62e6fead882a74f877b74bddf776deb04d0ac5e23796cc7484e2373f9abf89a899414bc623756cff7206a2aaf21a78f4ce9f1d9442b9dcc05ef6257e8e71edb8ea152ff8888703ee7890eed16f9e1a695db9dd8bca6713fb9dd65))))))
(br 166
(br 124
(pk 8 26 0x1961d37e7b33437e7b0c8351762fecf7eaf5d66a75a5c78edcc4b669b9967b751dc357f7869786497cfc977fa78f64f7885a426648f495eb49745a4bda643ba7adceb723bf382c5e31e72f3786ee6ac92b73fcaeded3e278ee1bc17cc87f32b9837be29302195cdce7f82cae53d9a3ba7cb7553fdf105b2c29c89e3b0d18ee64b502d35d70639cb705353c4e65da53fc327b02ab868efe63b05a748e1df32731ac0864ba594bdfd7c7f8ee9649423b73bcc3241)
(br 154
(pk 9 32 0xacfb96d5e91c77f5eeb2cc4f9ccc744c4f6f78986b4b794775fc16ed82fdcddbd194a7919d68a39473a37416476daf54a6de089a85df0579aded43befd34d4ef2253aa7b3c14d5ae10332f38f13f94f6baf5faf3390ea10557374ffe53c835d60a0b18909fc5d542f1d53867a31168baacf8d720de73cd523506a9faef4d790ed1ab6b4eba5878994d4497375fc32c7864c5a54e74ea1fdd428f272cb67c7a9415bbee6db776986f48a0d341189ca3d88dae75bd2d7c0b3e76ace7d79e269b5a8ef2bcc4742f2d78ac84cf15689aa53fbc377cb2a72179bcabeab4ce294fef36bcc56ff717d46f73fb2c94ea5bc4dda23e14797a5f0a050bc134f653d86def2bbe652de793a6567c78fef223cfa10b7dc4716a8bce390ab9442962437a15750eeddd13fbaf2857dcff3a82f5bdb5e60d7bd941b7a9e3d1bcc7738a8d3cca7f3aa8bcaf32eaa423fa882bdcc715213aaaae8b76c26bddb63add0565bcde52339d454a5d2c9eccaf31d1888d62bd458b08e74ea270b57416bd0581)
(br 97
(pk 9 29 0x3c9558f2347b0d1efc8b5fd1db59e8364f8e6dcf1cc1419f6d2e51a56a59b1825ce50f455762566d4b24bc7837b1e3a0ded6f6f0f74a1b4e6dc488e570f502d4ba7984dceda8367fb9dcb7de8d468232d2b9c8f78b98e73e3fd394ba247ff88a4e47b0f4eed32443fa1591e8ee71daa9abbecd0d6897c48a73e47317336657b914e5dc1657cf0b37f624c765bbef24578ce4d4359e91c167734f1c379397c5ce10e9cd966399685a69e1a7cf86562da47cfa9c6271c735a2089e39efbd966472b82cee19cd45996894b89f13cb33545ab57099cdec206721931cba46a0641e59147b1cc8cf115d6619c69e45c4dbf6c568b18f682fe231bb34a09dd45ce2e3f98b3ca91fdc95aae23dfce4a7967088b5044f1ca2a34a3fa18f93f4276d1b8a90bfbc9c93f9e8e1edfdd5df10817bdbcbf53eef868adce836a2826d6a6dc2e777c92e4efb9ca0e24b15985f3de409bcdfa8c546642cd5a92f6ef88c527770cda84b84c13396be7edef0f746a39884c7b2a392376fd0724cf4e73c3d95a2f067d4492443c7b951482f41a8222e24929625b791cef97ae5084678f96f7716623352390869d88594a31ec7bdad5eea675158941391ed44ea6adad05897feb)
(br 119
(br 105
(pk 4 13 0x33697bcaae7f02ba895ce2d14a3c469265)
(pk 9 28 0x17065af1ee7d5a598f210ee0c59a33a8ac16d7168aacfe42fd44c5ab22a839ecade1828f1190595032f642235eb2dcea315b5e639d45a5201dce819e5053fbcb534878b98a9c3148dfa8d9b498f6b8384ef5548e10f35058443fb120b558b66c4645a3a8c5cd4eb5d90669b9e3166c6e1da39d4463ab5106f68b78634523abf93ca3350c822537bf4fe089351ec482d942b47834db79fded9ef0d4de2d8b053a971ed9b47b51d75c68234f659a9fe2d73bdca856a23b057bb3c33a9ea0c8596d735271462c2c2daa1752a3817836b966b7e23393f8c5ce13d1a81dd47b2d20c179629d4491f8932c0e168dfb2c9f0bd8a8bd8dc4642ab16738ce1da39442f53b61bf1082de53fadedb1708789e1eaab491d0623eb9892d73518556fc756a039486fc672528b4864551bda24e1c591e6fde1be3b66a1cde2426f8ab4b2d78652f218307b54c7738b41602995eef42a8baec08d1841951b88daf045ec5a195033fcfe13d1bf47a396252250a997131113ea242f715569ab989ed7239af06c486714bb82a2ea263b3d4ce257860a738bcaeaa1916a8dae18e5974f3f89faf05e372b5945247f89dd1e7c62c2bd691853629f73b12b7))
(br 82
(pk 8 29 0xef8ea0e5a4aef18ad2cb74534a38eded4cea20438eb5425bdbff58f675c1589a46a477b830595a20b4af550f91ce18ace3e00bb88ebee70ae58e9a1069c56f603ab864c72c4b5e68ebebd1d829d5a416aacb2298220bb82f739ff1620cffb71e0ae2ebf16722fd282c8deee651cd8e03aeb9c5a65bfc071162ce4cad705ba8dcf8add7a3af58db7316af4bea55bda8927f9ec2ba67eb19973a0cee2d4b1ce3c67088858ef167b737395c6645a39af869eea4b2dc73ebc4888947068e0b81)
(br 180
(pk 7 24 0x2ff9a2ddf490262bd6b6d5d865113fd962d13c11d4fe52282a962d7aeb3ccaeda2e961a83a497b46bef7b5a544467f91762420b5eaa8ed9e3fed9b74a794285ec5bdae9b6323adef2f178ea7c76d94db22ca4947bc487bb1495b9d6ee35e7)
(br 112
(pk 8 34 0x2c7cb1efe297643d60b9db5a4ae17f31d9a447977344d5acf139b7be1e9c734c4f7882ec7d8a7c3d6952853eed13af66dec0e2efc4cf59b2ede73850bbb986a89416694239ab4b457451df0522fcaa57b059dc0de5a3958e5927dcf294915d43dc79a94513c69e7891f12693ceaeb897dbd44e48ac495de55282cda5cee7f9af038f29f2b9dd4a54bc4c76bcd32478c8bd9e4269b9ab63c27cbbd99b8f4bcd3c22e3edeaad255073282c8ea53b8c8aaf796e716c1916184ca0af2725734f2ef28d5e97b445891775c8e6a8f231dd161dbcce56f7b6594a296c7cae9ee7393285aeeea6a51c67)
(pk 9 30 0x2e914a48e7894f13e0fa59b11b358913d061fc37ca2728f9b36832fbd82c2fa5de9443d7ba268f6166c465b9fede2d2b4b89f105af3ab494ab5851e5974f29e8377c8abd25908ec3dcfb08ac46140bc17ccbddb16795a584a78ed6f239ff9c03859d1b4bdd13614bdec1afe96cd9e6eaaa4924a595be65f02f7f20ef463e50492fa58670dfe6c2cd18ab6fd69a25dbc760d42f2a517209d924fc596b787a19c098c44fc106f388da8527f4f94f0a57d9b11b9d625ec58b8b44f41bb814925ef960c84c7b17cb7bfed2f7ca2fd338c4929f4bde42f15f9c5d2c4b795dc57058b8d5fc940d5705690addd9b11c083fab91c8af1191aac4b33f88c4ae7cb2b64553c477f490c86b3de54ea51589d7d933aa82c1427a34f65b482f12af4764573b6c58ee23c5968febd6118a9d9b533b3dfab7ac45e8d35215af3ff959a6a605112c62c3bc58297226463b8f730734b77d9ecd1dbcc8a25512dce563d6f20aa5551765))))))))
(br 182
(br 124
(pk 8 28 0x74e91414eafd15a5eaa229735772b9ace416d22a47468cf2d37e12ca8b51f096470577355b8f74b35af1f69cb3c964a454a2ccf4b79b10b1650a8bcd132791dbf69794cb17a0cd36ccaab2e64f26221b98d6cdeca3b7eb18870bb786504b283c229e6e4792751dc2cb1292b9cbf801f4aad88fb79e0aaa27696d229a886f78f1bf02e69c9d42ed6419d9f1528f96ecb3f92823e650a2b0ce752eecb481d1e3a574591cec53d4b1052f32bc62d3de0de5fa75391ac76d21eb36a2833abdd6716b68dfa3e1db512cede874ee10f99513794bc4a1a7553a7ca8289c0ad57a3f83bf48a3b6d5f)
(br 119
(br 160
(pk 2 1 0x13e07)
(br 188
(pk 6 26 0x45dbda24e1cfa02505b33bbcaad9abf544b254b0994e38ec6e71393fa48d7e787544926524bfadef2a94e63c3a6e2d27c8f650788b2acdf9af82da864bdc3038ce1339e65b1)
(pk 9 30 0x8899e31b3b179dcfe924f83249d278e75faaabd3f9990bf52b38b5ae7fa8cd44a7f80a1a8706f3271d94e641b01070c49f3fc14e39ab5d9510ec3c76e6678286a4a8d896770c3f86d9ca44f8ce07373f43137513fa4964351c798084fa1b29dc52310a3738603a39cc74736f2dec3c5bb29cac52f7332476a78ca0951d26027f9675b901d73961eaa371d94f123520b78ce2a366cd44d138e96456caf29cbc9a4ed54aeb7b3f6e3051d67058684b438637a49a205b1db72cfb96f3fed202923292962fe03a98d4a5e4799f588c5b76dd9cae529d125970f289d996b1188a47607556a5fa9794de5dde50e98be4b902fddb589750aa3f5e61e24e9050f56e5bda415e76e62f70c6fc93961ff0f1debcc3d45820b1102605513f8dd5db62913e652cb0fa26311baa952862967a89d05a496dde44ba5e19dc6e757b8267f8ab9874fe7756cff78dd967af28adee1e95c16478e73e8e75c48e3e159566ca953784e4a772b8dceaaa0e2bed057a20e70d96c4bca027fa225badea64fd1888b0a8b6ccb3ef282d549f3a536d288561e7f18d9c11ca8dc6227158a1f3b24ea55b11e0275515504e4a653aaa93fe50aa3087d4c5751ed1dbd8b)))
(br 113
(pk 9 31 0xdbec958380fe51bc5bb0f533cabe1ea58a6fe259bf05944b8e6f49f51a505bc054c0f9c90c13551441c14fe7521bb80e27a259df5bb357a752ce860f086e4fe639c5e35eed01e132b762f199612cd4d940c74b07a02a6ff3dc7559cae0eaa88bf54ad4c49df6e32e58963891372dba29df0782f398434b2980ee72425a29cd94dbe93df8194734d25cb3d51a6cefe6dc5d55a845d74bb6103ca79af44e5112dddca9b76b9d9a902a2a025f67bca510c52ece259714dfdb40aae5e9d9ef545322bbc587f0d406ce0392fdd4a72923b6d38677ad419543b12f3c21e80ab5a4db86f0ec21e159bbd2ceb70f4ae6a612f5cc86296a4aeee553c9cbb95a14b896a5219cbf82fb6073b86454295310465b9bfc4b03ca7edce648fd27d5ddc731eacead01dc86425aad9c66524eeb712c4b5bf8c071997f0a4ef5dac7f1ac4b079c99511568a9a97ece21e24530552ed1e5a3b71ac54e67f895e57ba02f189c5ca6a26a39827257a0addcb75ebdc5eb5a8d5353b41867a1eb6ed6cd159321907b0a9416f28b80fd2275ebdcbe531ce8a0cd726712452db6b669fd112bb5dcc8dd06ad12b126a5f13d2d)
(br 141
(pk 6 20 0x35a3de50c6b730cbdc6b8f923bba8acd46b9611c67a235d50a429b78391e741de2dcc9956d8ed87543d75ea0db7)
(br 171
(pk 6 17 0x10d87a3d2c69dc0a3350dac962181ed6ad2cebdb5fc1959e3c1b4f4475103a3fdd97b625b4adc07658a94f2a4d7b7ab5c323c3555a4caad3a679dc14d35194f328ec91d6f5b7)
(pk 9 35 0xe227673995d1d8793fb4a52b9382af23161f672b9dc7719cb944291630f2654c1c4b264631e13d0c4df9fe218c88621e2f8092457524f80fc496945d425cf9cd24ea2fae1ce7d87b1237e7f8b54f56292cd19c10f5eb16ac84eced7199791050d4384dee067f64cea219cea80b341bd10ec5eb11bf53d27cdc0e1be1f384c06f496be7c62aa2e6aa259c131bf298dcea19e2267ade125cdaf4c8378dccd737a5e8614d3d29cf8a98081bc878bc694c94d46ce3ba4a2dfdac0091e62f19c7c27a0519c416bc12a5ee073ed2a21a69882c2f19fece0bb37249bf24e2f02b86b1ad02ceed2aa53cbdb19a8ef705db8a951bdef46abd6944d4e3592f2fd668a661f6b016dc29a8c4b5bac459acecddb67828d0a614968f8b1ab1325b79f05746ea356dd553ec72f43c8529cfc59d43cd9d87b359b174be7db762fd2ae405a44b0a29c59d58bd96ee59c1a77cfad35c9692a710555e4d4c4ad06f462dffca1ce2c1b8794c542ab7513b862fe0d80b2c33b6eaabd3a8334ab42cd16fe457e8f1c9809e39f24a7cc2659a9ea81851d350feee8b059aa81a5a19b76202a13404fed738e70303d4aaab341b99730aadd46381b983af5b765))))))
(br 206
(br 160
(pk 8 30 0x2d8f0db7267ce18ccbe207210b710ee64b31d83fd0e494a75a18f588a7ba52de8fe9671ca36f12d6f594bccb0a24390f924aa4cf2c5c4ecd20bae1a1fdb6978bc340570982994b316c59f94cd1773ee61bf32d680b5a490579545e2497103a04a6aa59b92b4153e59a045a537b8aaaae132145b748fb122dadc3b27984153faf1857b018f66965e56e91f39517bc758c9551d9fd6f386428113ca6d7055686f0b6c212c15e5039c67e3daf42621905465f)
(br 70
(br 171
(pk 6 17 0x16c0bca95db6c296db99bb7bccb17f2136f6743132f136e4316d45e97882d7bdd1e764bb2340896cd493fd46812b94deed799a8af285)
(br 97
(pk 7 21 0x4f7562bd0a8547f2fbadb8f37775d7a5af38882751baf496ee6df0f23da69460b6e544adbcf36f6f348671512f6edb1b8c8fe923717793b28d51a76cd57ac3d47dc34826f7738b0b8b37f5eb6ec275dbc96f7106ce45)
(br 61
(pk 7 21 0x3742edd795bde68fd2f1bacabcaf70f50245a5a22345b287a2edd66c00aab7561e3f9dade3ff5bdddc65aa3b85a8c8f3ac17482d5c77530caeef36e8b88c541ba10b5102c9477c2167dd65d232d536e4f0516cf381097e7e53cf5eb7b5)
(pk 9 28 0xbaf292622643baade0ad43754887cdd8f2b8778f350523ef291f8789eb7b48eef4f2bccbd2bf591f6e901db1a9b9d3c28823b0d7a7ba88fbdfc7f520b6087f6fd3ceaf0c417e3f24aeb3adc8f2508aee7f95cea2ab3908831611f7b01067420ce6e5b872a59d4494b5282ade8a49374a9bdeb23e54f2aeaa35d223eb7195d6aad24a2b826751962c5e8ce87a781780828cebd3a91fbaf2924b68ba20d4bb96fa796ea2d21aaf5cd130f5e697ade37556cd16d57ade55d2485b77c870aaca86ce12d0bcadedb79516bd208eb3bae85bfc7d9e20948151367b09cd87ace208045e5205eb7882876e863510d946654ce1902f003ba551637a310c30a1c94b479e2219b89faf10a986a0eb392d160a8f16cebbd6bc4112bca57811187345855443d4bc32cadb13cb73ab0ee9748a810ef448a0a5b221c0a8a8fa8c8f6d8b63bf4fd247af45c8fdd36d170f36c8a0b5191f13ceaa20a763b88fd16eb0f11e4389680f943bc04413a89d460b513f90892ffa59a3aeeade3beb08f8553b1))))
(br 113
(pk 0 0 0x0)
(br 86
(pk 8 23 0x512591ea2afbac2ab671b95bb4d7af55ad46e8c4a5855aaa8428c5887d4d01096d56649672fab621cf34395af2d0fa0496c3d10ef3352a15d25136eade5ba041da5559a2aadeb13c443eeb288427ecfe561e2e53c4f328dd165ff35bc76a515208ca209e506e0a0e7f4b1ac0543b75622794e2f0c5bae40aa2f048e5ba057a2083a3cd49627b5e61786598dcf1d1dd68fa6750e1076fc423a125adef3057953ecf6d2b9d6be722f9050c3575b6882aaca354b083e52fedc196ce3b40709bb549666a7dc880a645e4863e472412fbc31b9d)
(br 121
(pk 8 27 0x492e81f3db4aea21e9dda473d4acec14b119ee1e8ad2f2eab60b694215899a97a8e15dd79477259a91c4ad795c16d71bba492d4e225624e88db5eefe039a5ccec423a0f87fc4b0896ca92f29137207811a70f99d3cbad344e4534cca9795d840f82c4603ea7ace58f7c0b8992463f8f8a6705ef88ad45ae6a1e95c2aeee607f75e6f2c0477c4e97bcc8e80c938e69b818ac7439bd313566875fc765b)
(pk 9 28 0x943f1f6526833824b197178a7a7ebb33fc327fbe459250fe66172fe2b67ad7ab4548e4517350395da4470ee903c5516cf59b159d3d9e8ac942dd111f042b07772970f14f329d9efe63985508772d8b90c91df485ba2493a177f4b00e42f1443be2ad9c48697b5e19155683b43893e296f3b78962db91174a25d6bcd6fb3ed98969d712ccb7a0bcf8ade1af428b32ce97ac59e8b2bcf916d2572a5635a053122dfcf349c3c5777dcf943fa64d3e5409098676dccabd202ee2a4636ce26cdcca945a58ed9a49b793e5b1196f3a11d2b5d7a0a81da59c6511dcc31c4ace2b786251cd15eb5e1cd4f23388e62389b0f4f8542b82d2c3ce4fed788e9459c64a49fdb9d1d8d41c4fa134c9389a47611f4af476842b25312ee0c8386af04ab98c1cf21dbc597a3b36cbbcbee2f6ce58e912bca1d12a49a7120de976ad856269f795b66b826082627e26338d3820e18acfe197ad2cd8ae5fdc1d624abe2d218d9c9f296dde5e9e4f91c04730ca89bfa19160ded79c94a867d6f188eeb47717139f8f85901d73fc0b6a0bc06f43157390a1d3feddd))))))
(br 113
(pk 0 0 0x0)
(br 160
(pk 1 0 0x1af)
(br 181
(pk 0 0 0x0)
(br 171
(pk 2 2 0x35eae6b)
(br 78
(br 82
(pk 0 0 0x0)
(br 188
(pk 1 0 0x35)
(br 214
(br 139
(pk 8 22 0x3c8b486e65b756c0b6eeb375ea4c2eb792ce85257a7767f8cb1493b863e7cad3479f8cd4155b4f9a5c4e61a4fa49c7dc4fc9f2cbc9236e4a16dd62cfda58a7e261ad476c2dda5e953d689b819b7673de2db73cf941e0d36ed68c4586b5cf792a3b6ad970359ed35b79f02b78ace89b99265b72f62dabd21759d0695ce21db13bbf8d5e0964a97990a4ba78282c5a8de37e07db7c46bb76d3f9c721a8f0f)
(pk 8 35 0x109c44f893bba4f2cd0bb6a2bd239dc712cdedd9038b456daaed460b2291c14ee25cf0c6ced2bd6dfdc30abe7e1e6ea18b0732cdaf265462c32b3b48ec148e572ecd908aad4deaec14bb5c8e56fd1a2badc2efe45f99e7d624a65e54ab7b6e73786da38a1851b3dbd24a559b365961f3e189184f9e2d22d138ec35ed8bd89b796f7953c12cfd9d441a4639bb89f59bf476234252e1fb61a090cbafeb388face9a6047f16fdcd9ad4f224988ec35fd5b6dde66b052d93e167e5fa6e52e252ced431978ae0e67edc0a461de9fba697727f0983d62c5cc82f9f2cbac34dd3a6ac2e61c4c5fc3bcf862e6eb6dcb605f361f010ef848eb15e84901daf982f12aceeb0f4568b6e9dd7a991b37b6dc022f03b551965e19673e05ee6b1809eeaedbe5))
(pk 0 0 0x0))))
(pk 8 29 0x34917cab7a04769f2929e3ff59a85e8ba95e4a53ee64fe5f1890b54594e027941441db80e9f7861956df1208b9e2599fd9ef292d782800b53710c6f878bf626101cdd4ceb61576475131291e5298b4b07feb2594b6e2e9f53bca95879d04c8bf3ecd58a99c68f64f556bcf1069338794f2994864f2c5826443f3f2a7ca4d619c2759d8ee89057e56d6bd0242cf0dd2c743b6717d862de18f3f294f5bc766b6dfca9c505af1d6dd5b5561794990dc9ef22ea50a62c8279886c12f8eb682d16965568ef0cebe9e4c8b9fc05e0a976f576ac1593e4f3caceb113d2f7b829676a7f8093f5b0c4dd87bc329e28b4822c3dee0a757b8b0ea98b3cf838c3ceacef70544f5e59c6fb43d9d6159faca4533bdd15eb453c595))))))))))
(br 78
(br 112
(br 192
(br 158
(pk 7 20 0x31f6e7bb98cc8e85f3c56cd7955bc10682b6f620e8ad466a8b177d34d9e766246dddd947774db864e1ac4d5f38b84c291865c1f3348b815252d9e17f3239e7e5da74cc0df131dc83b32bd8ab9ce5fc3161e656d0e72f427767bcaf33912dba2585b34ee146b7f1cc8c73f88a69bf0e7112ccab077735988cb47d6788d84c13)
(br 214
(pk 9 24 0x18b57e4c1736df759b5189c16cd67ade84cfda67f39e65e213db770f287b39cea79e45bc6b9e7dd60aa280b36c4b1d780be6460d21828b6b16d176888b426591e918f87b9cccea2c3c625d677d116dd170896f40464fa733c96db4c25d4b921ccba112de8b1898e772ee146f691a7b2c13bd804b3a9a60ac7a78112d99e79678c5ec84fa7959b5e6791bac253b22f9d87a8b56743ea3a2c45acf4843a70f22d14454bd87b9d9eb3a586267a5ade5bf68b975e5bec59a3eb0f9207dce7460c040f9f40e47893749f0d809aadeeb6d1ece8a3a7c66ea13e8da1af66a9617cf2282c1894f4903ede97b0f7996f0a34bda59dca1c8cd23afa326a44bdcc5b58a872cdab2d73e4ce404c3c461ab39cd9a25c58a7857918e734595ab6e7d22c64a2c62b7bacfaf2b3b3dcf463bf016e89416771467d87bcaf325b9cef1645b9b5e74f231d9f4b9a5444b8b2d9254446a3451176242cf61ea25bf9c8b923ca028799cc12330acea79d8889f6d05e3491ca0a2e7cfbe346f18b9a02d124870b79ccda27bb35ce5b19a4a1400f987d4225a328f0f6b)
(pk 9 28 0xca1e3c173519954394f6ddb4ede525876f632d6d13147a7cca1ede6dec459fc8f696dbab701348774485c94391987a4b4b98956f5177d9ab12896df10b62ede2a1daf1cc8c5a519565132b0884965056f6790fccc2b7cfb5e794860bd10e6525a8756cc5ab032f1229474b9167a205a150e231088daf58b6e2ac5d44bad59510cd5b69473e399180313108d5b985c3b25b9e09a6adbc8e7845e6dbf392896daf13e2ee2616e870b7620bd47111cc420e3c647672896db4f19bb6243156256d56f3c2db96beb58e04be9ef60792b39e75e32e69254f56cb3b90ecb6259cf6967db85bb136ed58b7b6e137e111ca87568027911ebda24d582f4bd622d9b5cc2868625ab1d16d1663a8761edb81d672ce7cd42d85a698d2c413794628099fb766a4ace71ce6880f462dab6599fd244eeb23b683d6f0b74b26709e8a8919a5a0fba08aa43d96076b2220132d9c90d011574488a9a12969c36dd6761f1bc196df27a0b79eb15bd5b39328ab3d021f2d2ad628de2b4459d9eb42135123bc837b27b24df91659e8ebc01e7)))
(br 204
(br 165
(pk 8 31 0x1ee3fcc539e295386b7972a398919329d5b4ae66b3d6f0b03e2d29a27fdd9b61ea274499ccad42ae58e5d184cf7b3d1865c2f62229798a4b0f356527987a0b6e91cee72b7edc5295710491961fd3c297b3cca72711efd3329c52cfead598e27b1eca34be9a22d7b34e6ad459fcc26e9728efe3b2bcd2f61e7163896c3e9c63b95bf4831ad38b0f16867c327c4b05bad6f45a0cd59fdccba3996880b293eb3799a9471cc2d59a5b36b78176e6fe724fe1fa43facfeec5f0c33c62e6613148dfc87a8a37eb911399d36559cfec3c738334eb8e7e19560984b589c4717d2a59add5bd2f6bca4dd4bd4ad7ab4c4e4fe2a731a3f5cc967f0d79974f65b)
(br 200
(pk 6 17 0xef89511cc1574587f3a9a51f3658d6920f58ab40cd1569ac889bf418a891164ac51bcba7374165a4ce1ff3f6f69e99cbf587a267f7986a8d8aad356f6d7)
(br 222
(pk 6 20 0x295cab482e2974cf5bda4027f39e9cc5710c739c525113c51a2d39ece197410dfb9cb6537d185b2979b0f)
(br 24
(pk 9 30 0x16f39243a02ebe9835c52f3f895a24ca899e58ec3c01fee3585e99c911cf0b79cb329a5562dd11662d8d1cdc4537a08ae1eaab7413567b444c7c52e9060133c34d59eec70b7ce73852e8f78ad7291165c7460bd829d5ae272d259f5ba77741739c4d48e638b65d2ae7ce71062de7869c9cf010694cfbcc732ace78de39edc2931dc42df4139cdf9749f6bbd93e011cf4dae2eda69a653dd66b799f58a4b41bc981984d8bcb34bd9aa732a89c8f680995e7d33f862cfe798b01004e4feb7f3e116fe99949f1562be73dbcada8b2e855487b8b29e653e92db50663bcceec49ba009d3a615b7223ce16a8ad3cd48ecdade271d75b6ba081f658028b79b59bbae5d0b61a6b29a3a6a659ee897414e729b9e8038b247953b9ccac2cf4dd0a4b9f31ce5e697be27f19af60a2cfa6b10f615952f3fbcce5f12e98ec5924472c7d3f96d87e9)
(br 179
(pk 8 22 0xdd3b80111c4e453b8ee175f1400e9002e25d0025214b9c1f3a6c483e43c29513ba9a3df410b693396f3b95149c7cc5a6f66d15d31bf315ac2db51aee99b3a2e1283c66e2e9005460b981b4f4c6fce289869aa379c33f8b6f63179f0f888cd80129acf14acce2c3cc715696be2edc050d534b4121fa6cf19922835c40ae721ea2638a9fc5b3c6a35358bdce3b87b8b2e7f80fdd153fa8dcf110eb2dbba8d6f38b4c18fbb719)
(pk 9 38 0x144e24fb982f389abcaa2cda5e598b6f63dade14963ffcc737c5e64874266905c3e38b914926751b0fe98e7ae74c2671af21ec71ca9a4f8d0c79fad29cc71764878b7ce2d1cca31e2e7191ffae156013d826716c0af3d31ee9ca687fd3b3dcc5a5d9fb386279d16f331d6f41cf967e9ab54ef2f7052358055a07f5c3321e658a5d32d9742cc91e22ad9f7b1edc55200fb1d4e29459fc933ab4d2e21ae75116e43d8787b9f38a9d891518b0f3294f3fab4e198ee7888b4cf535ab0621a2d9f2c6ccb0fe8214f67329c4ae2a809ca8d467c5a795ba7b75b35b3793fade7327ce6742d6b397992d06adcf19eff03fae029ec5fa62918fe6a335a89c454312a6cf9686b9cff1618fe5cea70d759fce4b6cb7c4e7c3c9461e02c95ff3e739c33894b5cd4804e774f361483e74f49ce5b243ca9fcd0f80117688750e7109e894d1481f3c96da58ecb0b6f78a0c82e321339c9a9a222c078668b1587966d5acea6bc8336f195ec6ac023167de454cae7c99c02a59ed87928a9dde53eb4e24512d005adafb7))))))
(br 216
(br 48
(br 170
(pk 6 28 0x128ae084fcbcca17a166bca3af25ca1dcf606c57b6fda1f18984c97981948bb9a0d44d2f6898c77f40489b910d6a87069e0cf8d)
(br 188
(pk 7 18 0x1a1f42a3dee3e490784280b8f8b79a21ad865736ade18cbd33375e3098abbcb3e7cf82cf9f623f9d56fbca5650bb35303405eccf513db494f786ad9ac0f0a4f9969c32d8a45eb39fc6bb3440f1299036893b82c8a6b3033098abc3039e563b9184c70dee1d08b058a63bb26bde213ff86078f6c0e8cc49ab59e87)
(pk 9 30 0x51994b725b3d2c2c3d2f687d6f15039df16fbe7ca38f8f9478bce98bb0c56c8ab0bbd6f03cff86640c30f613c1d121ee7ca4d9b5651c4cb114a4ade7fb66340bf113ef6f0df16282cee16f44a262a8dec237e1a077227f1587a8c522e7f15386a26cbe2c7314521e4d5e5ef7c452a53373f158e1d05ef6d1277b56ad85fa66b364e1ebcef1834653671ab1eda698e52d7984ce45b315b22a6211670fbdecd582cef06303152492d945c04ce9b29ba3b0eba6cacf05ade228ca17b1d818b9abc10c7a6721cd1e49524160c16e7c920ec5ec5d0f896931310989822a2ec2635f83672ce218367b75ec0ef064b354b44b785cec9653d130536567291d3c62b782d9a5042f7f0c53e34a533c176f1d59cca5bcb9a56f7d1eff5e522c280bf14756766de5173da0dd927c2c3d20d3e3545fa3b250ebff785c7b6fde3f791dfde19ba926ad4ef0cedd3359df6c8effa195dc28151479cd3645cee1677909ab797861a77c5e90cad92a5e3a26f0d4e7f4967a584edd375d33ac53b8a82c21fd252bbd085d2c2b13095f4d76f15b6792cb9099e7bb3a5e6c948b39de2d99c8ac5058a98e979fc84cd59958bcc6c5cc2d8e434d485b4870a2a6ac76d90c3ec52f1930994a0daf59e87)))
(br 170
(pk 7 27 0x8445fb845a4291394a112c87cf92f33214f862cc2fc116743811da75c4cca7f27c044326139f4b3f8c46fc665131750ed91fc29222f192e9ab43e844ac70960d879c86c8ff21ec73ff14182b33d9fe6a85cd1317c5e36404dcfe2009865ef04c7393fd11b45c221339ee7f12c7f9a1f365cca672935a15c261a37e3508f8d878b80983df144c3ff1494665439ca0d454d11d8a549fad)
(br 36
(pk 9 27 0x18e16cd5a43508b8fa5718bb7e0b22876d46aee2ecd6c831421ad5b5e3641e34d58a1170bb64a4cf2c774b17f3fd6feb0d5fc6b6e82d164b1d2ea1610ef48459dacfa674f0a2e1ddb2dd6d68945bbe3ac27f97416ca6ac2f11676056525052f8b04e19941f52cb05ef713914d45d4ab79ddd938663b98acc5625fe2d8d4023325bf6f7a871d9a2e4195cd0d9d063f832e24962ec76ea2c0e78c1e6136d778a5063ad78df9fee60b0c45ece03d1b0f190116c909acc9b20b6d3fd0808b64287496c26e68350e364c7d1221cd0bb0016cb560b6d970c4b1a1670df1822dac3d094842c70701e8c7b896d9f1ab67fb267395174c420e6ac2ec52c3f14cddbc6382c4ef6df84de04c0ed12d0f9ab4185d8a50135916e3e0f12435878cbcab7b366b351b20f8cb467f8b8225bece4a044b78c9feb38b9a403de215d9f)
(br 200
(pk 0 0 0x0)
(br 104
(pk 7 27 0x7bb042db5c5b696c8a546e98c7ef4056f6bab417a784b1b3a9f1b5f0446fd4b5dc33bdae6c953c30279b00be43d967566d4660b59af8c14273aeb9bf336d77b00b121098e3f94df259b0ef25d332bcaf8a8843fa79add956f5dd05a953d002eaaae43c425b07013a1c026d9136fc0207cf7aecb72013d733230417ae45794ba6aff61e1bf3fcc107c267)
(br 12
(pk 9 27 0x3b5acd4bc665664d5b5cfa5d59ce3f795ac73bd95878c4d72a31f4869670e9446a4b376644a70e8d9a0459af604cc0d99ce3e6aecc976ba5e13d0ec3ca46b886ce71f3e99437beb43d8277bad027de90e795745df0cd279b3b34cac79f0a59a97a9bc54fecf0d61e6ad4382f53994e3bc374f448089def62a07d43d6ace71c5263867e24fc18152f6c8ca7f050d3dde3bc3328ffa705248d3105284ec6bb1c773c74e9bd9f0678e3eebf78a6ff1d99d558ea9ccf57da03a4826f7bf899e7f9c7c947641e88744b2e5d058cba48a6a4947b69d71f7684471f2ce7b009de846b1a537d2a4863ba05d129d6f0d05d267ed2ecf8ef29e0bcb963ba25043c1c3d05b48f7b5e3229a509674953d3e89a37fa24b1f0e2cc48a525b74b8b1d49d7b33d954465ec99ea7da258528ba849ef7b831ed25fcfa6a44a0e329fd4a692395c9c54a50b34d9d08c817bcb346247228b827a54143ebfb05ba0a3bf767877165391617ca258b981b280bf48c59a2e7745b58fbd90fba4ca0b258ea2f6b65cc2e1d6d4b1d8abb27f7589c3a7b674bbd45f41400a39147d8de697731cd65d2d849f8b741677ef1edb28de3178663b0f27ece71f2eb9)
(pk 9 27 0x6b8223647b3587f31796c92c02216506ae8df83d9d8446214653deb892770096c00a2c6c92ceecab79ab14975819fe6e82cf61d9d5bc4296692da2fa605e06897274804ee0b1bf669759e3ed11b2d6d71fd97ac3129583ae047a78ec4e18c59167d653fcf763815e56675bc624b3b9ec5c02e3e214925837ad9e0b1d45ed08b692ea8c93414bc6a65d8edd647794facb5167a9c14ebf1d2f0ff179b6269008447b252c5e4fa0b2eb122b3b81dd46fcc71f1b790bc7679ef5fbc07002572a41e7b1d9fe1b06e603c5b359e33674ace2e7b2cfde09c499dac020e005c966490ed1207cd933234f61ec49fe5d04e29eba57ef32a9da25e1976240e2d8747b623985e17e9a48aed43ad96b8d4a5bcad356f66853e2cb84eca3673d2c68b0fd25885832b9a026a0d3af64870590b5ece1eec12f6f189b2f282a487a2db5c427b17794caf1b0f51d2170ba671b34385b72111665ab3fd24cad124873e98e6c8518b2e07dd6e99f4d91f7360b09f5d8932866a2ca4ca921174c1e03d8e624faff7324838b3c582feee60133401833971f9f)))))))
(br 188
(pk 6 20 0x6bc0bd09e572cfc579a945fbc5b0e7a6f64fd9ce9d0e1bc0f040c8cef7315639c1873d0fba601303)
(br 182
(pk 9 35 0xb54a7f31cff1560759c933837a1302559bc34bcff66c1bd09e2b0f19938f82605b0bf9ac745cd43526f77cd5bf513a29f22f3c7f3b61e29399ffaf0b316672d2978cc8379fe6396bace38c509a59670885b7098d2b390f004328870427af8b38e612a1fef0ca262e4b5899492e6cf0da251290a3888675e0b6716c45944378ccb6e63bdd879c5a714072916d673dc35a41ecb044010cacd4d0e6629fcb6e9b74b2ca899c8ed8bc1339ac0f53d38f8ab15b127974c2d989676e6ddcd660b316e4dedd534e59e9c26d12edf837b43e332733873ecd786d78e7110eca4c51ad8a2967edd8944643c5509b64cf446de3156629ba5e18ac040285a9f5985a76638378cc826a36bd09884d469e8b32ad6f0443280b0329eeb81698b162ad2a39f059527f27d8b24938bc34c571c63ebcc570ce3eef237c456f42600864cfd783)
(br 170
(pk 6 20 0x73d33a78a2eb79fce3a9b858bde18aa261af89b26067b398e9b998ef8a021a71db7149667b19950eda4683)
(br 88
(pk 5 13 0x34838df9d4ca9f3d9f1e99ac34e99b58ee60de357de83)
(br 160
(pk 5 14 0x5b4458e741534e60a2a1946f1bf7c4d586a8c357afef)
(br 220
(pk 7 20 0x76391a4869cc1030d27dcd264dec99c8986b905ea316c0a64dee6487023e9b990b3d16adaceb3514453ec70ccbdb0f06f04c53d445ccdb96ce1a87149cb122d222f62ad936e559754631f5e84c11)
(br 228
(br 166
(pk 6 16 0xa7a0e7b49bcff1992338f8ab074027fba688a9a723eb8630623f16bc2d8b046e7890f63ad21a6588d9c5b)
(pk 9 28 0x6505e3b689589ab53d7585d8c3e43cff53d16c00714d61db15ccc5b7801f31ab2a25b423a7a37e1d96f6e7bb8f814b7a608cb3937a9030b6c553d689290382d9ed6623137974e3e6ad879ff3e31516c4bda5eb39990236cacdc86a709728eb3f14ca6c8b5671b2f18fac545887a69f16cf3e64bd253d6a2e53da262b96246c9684b009fd4bb4c1255993f87b1c079d32d86f7c47359c6c86cb9b29466acb9d3c3d673a6639b21a7247b708d8a07a8ce3974285bf13c63c66ce2be216f3d2dfa12d2861c512cf9f7cc31a40ca76acfeb39e33648c3b0786cbf8ebac5dfa9f5292cf70ebbb49d6fedd1964a13c66ce789f2d253126af6b989f3fdcc68008b5b2365ab0a5892cd272aade304d3eccec538e2b50e07cff59c5ba209bc4b3ec118995d36c8b46ce93c7851356f14e59e70d8ecb2e9fe2ee1e1a61e7336596cf297c4d598798f445c0f147a912cca3b733170f12c1e799285348186edd672ad66a69d32c5cc547d32844fcae567d894f638c7b39ec487305b263d0e364f6e436226298a42f7063b98a5a6898bc445a71c8c968b1560bfc32ce74c0a70ce67f88a8c0763ac4f78baf))
(pk 8 23 0x6258e8deb33481803b1e7cff1bf32078a4872e946d5acde19c73d98a62c93e91622c49ed4a4462c08970959f676def1def64519162b39df8ac13e9de22599d12ff27d5129aa7394f967a445354f8b8e8c5a4b3099cd7af0df9267309865439c32e5176893a950d5accb61bc191fe2379cd63665a1f669cb0f0d4f89522b499a538ab3a8729a1961e736380986f0ff9aef38619054043490e6ad627b74f178818a7ebe22da461665b79a5ecf3f9ec551305399d339b68b4b3236bc35709b6462acfaf887)))))))))))
(br 107
(br 124
(br 56
(pk 6 19 0x39bd353338eaf5064332c1e31733a6b715423a07dfa2ad4de81ead9165d8a4722bc821178ccbcb66917aa6f52d01cf19562cd8534e6bccef7f)
(br 79
(pk 6 18 0x1cdb27667d62395d3a91c774ba6e7778a5d6179f18bcccd75238e8c944d9189d48e43e367dcef10f941ba6ad405cf161525066f434156c72a02f312b34feef608c85)
(pk 9 23 0x34b363a28bfc4426a3884d665d3c36a653521d65bd1515d8cda13aa784bd3ca35b14ff73dc1e18944851374126bbdfc9f399adb6622099d7eba60a80ab5673f8c74379bbce7e190653d99cd92ee680f2b49b10e134e4d9786cf77909992d0a798e72ad26453116084b5da9ec097a08782796ec9355de967974c16a25033ea6f54de812228b8a46fb38a81e4cf8c22928b5825efe9a94b317ac7e934e85ebb0c4d92177bf88b7f52bcc4ca1779b2ca5598ac5928b2e8ba26fef0dfa5774aa7051fdc8a5011b219d08e64262959c5ce7a673eddde07ab7178f727e048af28893e4afd289d09b7a0a21e66da86acd9ffc6cf45a88e8957a098ba9a0743af19f2e1d0767e2d1c9f836dc9f174c9a912f8c8b328751c0e7344513a844872672dd97b8e7de7933d92f70951c0e97bc66c948fe52bf4eac5e5dee83e7248725a77a63a7a5aa4ae2ac633e4ca9d5b4593e3142153a833f5dbfe709be5de1772510a59fdef41b236595deefac52d09479ce4744fa5d2906e779bd10c05e7a417258c5b753b9e7cd9097ea490f116dcb32b93ea6932b3bf501cf27e89a91d796520252ef20dc8c7f34519)))
(br 121
(br 48
(pk 7 24 0x29216bd62d0fa7dcec5e83568a865afe7264522aca68ad9b60887dde1ba6ad2dda1f03e86230c7817381ecd8a8fc163a51433589886d904d63b77145ec903d9b15799ca2683739a8040b70d67)
(br 166
(pk 7 24 0x12e29a6c5ea767af4e1be21bdaefd4879092ccaaec730b0a46506ad0258cb9b15df0bca7bc3058ac7f3b3155bb7925b6fc24e2ebccc8cfb7d33997d319a7fd7b9316b506f12de4b2118ab57a90fb398a1959c4604c02f3)
(br 61
(pk 7 25 0x243c1caed48ad4404cd700b59aab5065d1d0132acd32643275058476bc48d77dfd0ec8c9562a580f0240866ce14ff767b522353aab6256767a751582d9b38f81e5d1d51535e6064a7b740bcedfcae69bca7221fd5bde603ebe9)
(pk 9 31 0x1fb12f75888d021ac4bbd539c4809fc74e23b23d1148c81cacadd395bde6fd05a1a9ce27e2317a19d0d9b2e9c5088653743e07f09b210ce56f899864af485e7a458c08043c465c30c74c9b2a733c3f073667c43c5ed7ba640b888c79e9ad9e6e1be2365cab506b33cece29d9a2aeacf48edd1e3622b56d0899e739dc31adbb9e0ac91581e70e02626ab118fd405f6f4ddb3ade67b74dd8095cea365fc6ba23fe95ca6247f6cc4c640f86a643c524cb9c6455840c466a2a0e16fcfd1dbedeb36573282cf1f488c2ad92f689eed5c7cba15b31153dfcf6911cfa899d4d377cca830a9d18fa47fe7679ab344276cdc91b34e3659e07534e7b7bca2319c74f19dce8de04ce3e84c73e9159c344c5506011d314a6562d2443b1ce2a711a8962e1a0e05cc5357a4f9fce2ad79ade23d2349e36b418ab6bc0eb794f137909b9c46e629bf49aca6c87809d7637e487951e22b44d2e1e295a313ee072c4a8dfb99c8e6492a6b01fee3f94927a61585654d75acda187e6b40506adb3392d438854e728982dfcca5b8263980983e5b802812bb03e43c4369004aeb95f11cdc3007ec5e20e2b099c7323d7))))
(br 119
(pk 8 22 0x32a16a6bd1265111d81ecb0c8067349acb79652e67bb25677fca176281eaedd93675267fe98acdab51c16390ff962d6578e21f2ba7c16efa956f194edfaf2e91b2d2c50566de5f71a9192238a542a650b8c8ec9574c321673a8e934a11a9d2527e82d9bf7809e301e5af28955a89aab03bdc145456cdb147eea3f9b72e23d2a02f2b362b7b8288ed90bd18b07d420bca278dbc4a18bf9479ca53fb6465d3cc27e69168ff4455bc3007bca38a69809d)
(br 82
(pk 0 0 0x0)
(br 61
(pk 8 30 0x34dfc65a2f28b95cb1f1c745157cd02a28750b4ab782cb7fe8fe7662f9b3c65b9b6e6b6a4b7445848107086cae9bbcead79cb0952a51dade2366f142d31204025bc2b311d1696e7e847218efeca8995d6f1b276231f8d9750e9882b3d7e8ac5dde323a8e6cb2d1fbe2317e8bbca0c9582c4b470040e69d72e83c2b50b9cb17f3905efa0ffbc991d315bd9ecd79866ce3cb98870972a26713173b3d53b345afea55bceafd35fe208714462d7d6c975e60acf78ee9e0b1d22fb858a123a22f1c864cbfa9496dba2654bdc767166a9de59ef33647433163e925eed6fd3e28e058b03c8b19058bbcd9e4525)
(pk 8 30 0x421d8e18f8ce8639d4272b7bcd9b158325f0886fe21f861ff378a0c8322312c055b66cfe2e694b30dbdccd3b943a4818f3843ba8fe4b32b64751fd2c74a95289626404ff558e432253ab360e21693fa877988ca41895d0a0cbd3a66fcd13f70e6fe2ec5148ff4ef33b187be651b3a477ce7b8ae2c177927d95e66b44de19d4640ed774cd9739f173fa148d509bdda57a39eb809969635a588cbe225e29674fb91094e936233272ef95b6714be2f2f11e5ce0de7de24b58b53e6a5d119b2c53a9af9b695e8765c7f4b0a173528ad762b36c20152cba559c81e236a45d06cd914e2ae2bf995ba44fa2c045d8b33625f7f8c4508f5fdc59da6d72ebf902d3fbe5))))))
(br 97
(br 124
(pk 7 27 0x7af7359c95512f64bab15a02473512b52b39941a4b0db166769af1b662775964d340bbccacdbf5e44b0d00deace76fce642ad7862b66734d4ada817bbf9a6027c462e7613b7d2e83dc51fded9a8b)
(br 121
(pk 8 29 0x2887e4a7b5e8535ef7a961e98b026a2b281a236737544625577a5b97a3d59cba2b3504c733d8adba3387f1a6a2b25a051cb38130cea344486fa78da93bef4a690c990ceb3804ca12d7b5d9acae0b2de08712e26751a9c5dd238aca8bdf7088bdb3b15ba7bd208ededd7562a3ea39bb010fd6f4b2889d4e590f446656689662cf406ce3ec92a49385b5060439c346f7b87a96d7be2624a4a6b5223097243508cbde2b59da480bd87234c41a763edbef413925e3acecb59ee86a05459a6e98902dd05dbcdd80bf9a47bdd7519)
(br 119
(pk 9 26 0x309d5e973b2d445ceac0ce915739c59b47064b8db8733984fc63e287f139f295b2405d59ec2a65923f11b69f5966c8cb7a340ce125202128cdbd9b74f11a8af55a2ae732837140be0252f566c8e684b33ed9e78d9697390d6242678ca9cec519dd3cf6b3bf80d73ba7b354ce63962e7932ecb3f868988c17b2de5fd9e1eec5e5d3c47b38d05fcb1232cfcf6f0fc34f8bf90bc87e3de0d2885a81bcc4bc5e1b9c64942cbfa94d76af4b1fdef0a59ab390c46e76d348f6699fc271a5086e7d25afd315167b1710f822cb77d7acf6d168d30edf0f1820cbdb14a4e2ad11994a2d95e81924b9b1c23517f044517f6cb6e518086946de39de8b95182526ac46f26a6556af48e5a04e322b173dd8944f6cb03e6a54d156dd11044d45b82e774f62af708b78693f9ec53292edfc535ae0889bf9533f9d7bde62138b28e6096932757a4f18c96fda60ba7982f6ad1c4cba456f0c31ef3bf6bf886f4e9e5c0274d13513db6b6e613c5b4e292ad60b482f21b785bce6bd8ab39e26a7e2cb317c31ef6f79447f424cb6eda651a1ef488d451367b6b6ee9ed934deb9)
(pk 8 29 0x1d90c96720b7a7843c7292d06845c7f1b24a0afc7878fd0234736df6634e88c4365e304456dbbc88db468028174f1e85b673c6696d00708fc768151a26b4f59dd3ede5d0ae37dc308c90d5a594b1a50d9b11c046221ba8db7fe54a3b12c7663dbc9f11b9dc32492c667ca96cd62a77c599c46b789a3b7966c62e625c099b1e3fd3c654041a7675258c446cdb0f74fc5e0c9a5cca4a2cb528949f4b14b338ed879f8338947ecce310c5d41ae476b7e24731d9df0d56a4bcbafb8c3f4adf670651f88e495c11005ce46f4b61e716d5394ae55a5d03e2e11bde0708efe1b7acf69f7a32b0f7562e6dcb42fd3c19aac3d6cc7f811d9a727a69750b6ce5d1f8c56f5a7bdc4b823c633a2208a4b6865963ae08e7f17ba05462b3e3a473c49111e2966246506da3bbdef))))
(br 77
(br 124
(pk 6 19 0xe7f2313f9b2474055b06834c52ccda8e901b7e87e7cc212def0fe853ec278c9cc3e647129a9bdc531c627f5158b0a5e3f9ca964c9743d56c9f1aef404d477d6cd)
(br 119
(pk 9 29 0x777a721eadef28b2fe5bf6d5133d0132f4338283f8a7b6a0eef62c542ae8caac2d07a38e63bd6714b7ed48a88c0208ce609e90133648b07b488e260898a2c82ac1f7bbea8b481e5bf04de1ba7ae69487826734eb91d6e390c4288e35facf0133b08dfcf65cc54878feb35a009dea2c5c9afd5bcfe45966897a4a2cb64592308eb4277ba10fda45c6fd4f4e3e7b0ce0881c1e22cfce2f1534d71ffca8b7ebac76c57508b0aa68a87ad219ccf3fd56629fc68375cef3a73fe4d70de3fb90b94d2c91ce5a55a079d8e5e5de7d3fba88c6088dfce5ae84070cffa39a2d8a1a62acab4c72dd5d8ab4dbc11d794446f2cf0d213a89404cb7459af1519d467b3f2b40245abb089b2990eb559c94f60bddae1e9af6f7e9322d170b19f5b66bbe173b5e91615b73647f53c2d22d1c3bd2f7058f6db975ef92f53e461a3ca679db40a7f7239eb028bfe916ea3233c31f2512678a9372e797119359b2c815fdd701)
(br 121
(pk 8 27 0x62974f62312b3382f265ee1935bf94f6d229abf4682d9e835e83e9a82fdd4ecde10226394d7f2f435c98bde11a882c8a08a7c01aac7d4c92f659fd55e9151f446336f3527fad8fa6c88c9934129e7b155b93dbbcb7a9bee1e89a6bb5f31f5d50125e0c863ee7b2e87ab781d43e798602b3862e4eff36097ba414de8d2f4220c80480b49c8c41612e10db13524bf4b640d4c950d65d3db338d5bc8ab381e153f059af0314d1fd187eea39bcfce181cebae1886234d97f4b)
(br 82
(pk 0 0 0x0)
(br 111
(br 192
(pk 7 17 0x2de467f21b9d26f3098ab33d18f9143e91a313a51ca32eba80be434e47369e35ed1b2b4f2e1f15bedce63fb658961e8bd26d18b0f2f7cf39af7519695bc5d8e5d3f9b23f85398fed28612ed459e79c1ff9d0db7038d1b20119c2510131bd51a88ab3cd0ab55b60b9cda5d2dd46db8d61e218b3f16631304fcfe3fdbd1767)
(br 204
(pk 7 23 0x638962fd33f9175a7373aabc25bf49174472d91c8e6def2c3c6280a2ef43fe979712cddf421c85b42ecd39f2a59b2c7f56741b0862fed79cd5a4bd7bce3df9c535b2dbbe2ef97433b5e7fc3cc12a6021cf3b6ec494d0ceaac4ad36f1a189fb7a7ef9a2d9b0a7fbb58d679ebf03140ff688f2d973a5e34f30139c341a62f3534fd73bcb99fc4b5886d685)
(pk 9 25 0x52e647f4582fd7a0cbde716f7f17259ac0fad3644b30fefbca726c9018b1b2feb31b7cc767f0ee2c5c7f61e231759fdc7e1343fac9da0c6962230a0c4b48b0d6936e5272f35206b31ab63a43cdbd9953d156b381d060f1b3af0d91af23b36e140a1731235381b3e2318b36846cfe9a5fc05f31636ee611b1ede4f8c7235382b6fae83077167205315bd67029f8763507ce2ce3be71b2e7af08c2901fc59ff304c317916d5b99481d9d467ee64b7798b419f122dc1d07de84c3f9d5cce5af1cfbcc5e648473d75bce18d930b9bbc5eb98d013ad9c4b82dea020c6de5c5242ef1c8d67a61e0e0cf672de013075c3b027a4b7c585fca027e4da6bb977a2c76d7ba8c3f5c08827cc8338339fb5f167c6b8bf86b789a6b45aabad1cd5a79313898ee9b0a2d6f89921e3f05b7e6be0826076936476259fd55e29acd2338360c1bb5ccf762b8ab4e483f883e043b7c29782a8df16bfa6ef0d386b383bbd0d56d823bc69c68b6802696cb99afad04410f8dd5bfb3d404146b4b74f1c443ca36f02b922c9466dcdee2a9af1)))
(pk 8 25 0x5130ab6cf44de44aaede1bbe7f145ada2322a1a0c4e2d351757604c34a3a451534627bad3cc346707f16f1315a643c11004d911851067f7a1d7a6cf4526cb9de19cdde23678c4291cf3bdc04db2597787a357baefd39c6cb956d84e6ad77af445353aaf4c5d33e3d89a4fd15eab4c774ddea6abb3086f0ab548a33ebd02aa4c40ae73662c11565b67fcd2cf76966b5e56e2d7a69f1896346c80446da5903a6439b64155b65729c30f4a3133928bae293245976dd78222d78635aec8b078ea46568c4e6ef31cb71688d9bae837f))))))
(br 52
(pk 7 24 0x557ba73b993abe2ef4b7b9740ead05b26f7314ba66acd92ddb736e60b6bec08aa647ff0cb3ebcf2b6bc5d63a7de839d616d418827bd177d05b740f75a64021115342f7b0f67d3526df04cb81d22cf3b5e168cef0cbd6d07156a0782c6bd6190de0b564a7b66ef8c44eda003037a0789919228959a2e7b2ebccb65eb75ef21e5e8266d1509c2d46d3ae6bcd98b)
(br 87
(br 121
(pk 6 20 0xe04d67bd01e8d558338f582027de5bc95bd1311b348ef296e7f6e87aefa259c025eae943e916e25804b6f32f474f19e05b202603e3d0cfae697b)
(br 160
(pk 5 13 0x1a3b171690cca317bc84cf59649a4b645238fab786994145b1d8ade9ed9a0b)
(br 76
(pk 6 25 0x25317cacf49625925ac7eb3a9414465efe8ec56cd94df6f3f4946c8f5e3ed03bbd7d272f5147d5ed12228eeaf4bcaef79ad3d4a0716db4622765bdcb7ecf47e6b0f546252291f0416d7)
(br 119
(pk 8 32 0x1a6222efaf18eccaef203a4166959d27a09911e82472f68d8bc59c8ebd26aab74151b5eb94e777d69e209bdc7d87b362a2b3dc14558232de82cfcc1518ac16d20d5b9d26704cb4576e6dc09b5e2b05a9a29a5badf99eed1e3bd05b4a8d5a5bd3d04ea33f0709deed2f60ec8417e486251352f5681d826b94478425650f41513e6de1a1382c847393f78d7ae5f29b2496bfb2230379f0f7f1fe0224a02639c43d77c21eb7ba7967c89cbd65cde29017796eb39841dc952adfe5e52109c21d7929c435e57f11e287a5565a215ebcad93d8ca809e3ae05dad2338c5f1b4b2cd95e855dead329e2475e9324e79736da2e3fdb75c5601)
(pk 8 26 0xf2bf7ca17b23b18b3d529fc73f66de7b8b65d388ade5cd9d97959ec4c235ed12df820b6c17d1e8f7b7bca3b73031e77d16d5a7fef3bf345421306df8a2d0ceb4f1598a11dbd979e85bf14e6ad265dee715a8f04020ffc1168671581c137655bae5198bef7a7b0f652ba3f96c680ec1470b4b85ab7b3677bcaa37bb086de8a98a5b31462939e84ecacd3cbe62e7f09d1c2f144d9004fed9a8d96b79c7d2c683e5d3d9b087bdddf196f5e650e24f4cb1f4696d128700a9c97b64adf7cc3cd979bbecbf20da530428352d7be53dbf457a48a6b9a46803eb7f8c4eccefad710de96bc706af70f6685af2995de0753d6a7ccd7789e67e7bda0b)))))
(pk 9 35 0xe73fabb66dd64a23057675e5912501aed9e8944f5db5ead90826c90a31e9715fb7a18f017644e327e8328f44bd094659412e094a3f8c4e51dd63b2f4ff144749393896555bb3449932e109cb2d4bddd95764c84a11e94175eecbdcb2cdc5832cab70e4ec3dc959b5118a49ce7d2bad2f7e9327f32b64758c89c1e556406bb0084aebba78c0e19c557e33940434f1803ef24994b17ac760b9dd92dd068b2387e336f1baaed06d4b04b73aa889643f5de612ebb6a432fd2dc99405826579a26aacea7f6ea2c7a3092ef4aca2069cd2c9960b36a280c9021d9a3b3aa26f31589cfed60f56f016dfa96238a3df15827fa393ee8ac12a3ba7802717589afd328cb84e56f3bd2ef5060cb59d95ea975cd76eba8589607ae86b6b867ade56f12ef414ddfc7cebef2654aaed17a409632e607bd7bace5bbcc56755565d6945019da919639b2ad7786527576b73a8025c3991bcce2c2925eb65f10bb50e7207786c5810f139bd1e28ae06a73f869ac53a5a389f63d693e8502cd1ce969f35ab485323b4046cf9902ba5b)))))))
(br 66
(br 158
(br 87
(pk 8 23 0x6ebb277ce9e1583e56916c8ebd35e2bf484762d758b944f6d2f9655b217587669c51894c4662d0e0cfb55b7f0c45a5b0285e16edc47dba6ea1fd0c4179c53f37d1f58bd3dcee988d43851fdbb8202f4f64386b4fc48a0b013da13de9afb73148fa9a055f3d814859a5b377ac7df36502bdcfeda7b041c5f28a8b647813ca5f1cdfe943f5f4f7eb1a65238379efe6549ee1b7a3de7c28a9e32d8342c1bb34b)
(br 164
(pk 6 27 0x682b90d104b29f44ce669a3ebd3da2c8540d9e2abc7c2aa917a57ac8e3e8e4b454848ed9a4997f59a811f4edbad715cfa81168825b)
(br 77
(pk 8 29 0x1ad7af715b6b34348e5b82c8ad270c27a2d8177b8b68fb4aab13af48e96257bbb22b1383c2b697f13cbe472dc5b1c975031fcec04f990dc8df4b42beb2f419ca6e9f28d67d3fbc48b7b6587d7f1ec629607c7f25ba64f8ec16255ebadac69e45c489a0c5f4153ef32d99b70ce47d2ea63e8faffba1ad0c5b1b9e245238fad2fe2591cab367b1f4bb75e500816cf6c4a9b2df14591c548a7270ca269ef12dc22173c4eb6b3caa279cb02e0b3603fa453753dcb99611156fa7b0226b470a91c47dacfa08adc057d2d85de52a54e425f66d9add44dd6ad88efe74f751fcecdc797d78d7aa87d9e0b75a89a65f6ebca2ac5b69534d22a04ca689e81517146b25bcabd81)
(pk 9 24 0x14a0c7dd2c1a1fc94f132bc9ee9679cb73138cbe6fa11ff7668825c3f96c5d7abe053ef946d7d2dcea7281059afac11bebcdc33dc15ec47c3b75af5f4454b02af947cb8a1b6945cc51713be8ea3abe92e223b47cf7f37587d0a73f2e084e3ad897df728bd9efe4b7dd7d4440f9ad55b0502cda887d2725aab66cbe09915d90583e9b52de2e6d78379ca22d13d67b92dc30df9ed024b027d047bf18bbcc5b2dc64889f59b17512dd963f96e4566c4a278414b2d9c340911c516fba32df427c10c9d5fa78e960b6d0f47df2b5c0b44daf665ee9978acd827a48b0d25f14efa5bc6a06624ad022516c3df72aab69314952e7c8403772a4a8a05ac165f458b615fcc5312d762f556f882288a05452c5b75314ecd75294ef51f0c53e8162b35facf21538ede7d62594f1672f3693c44ebd35896bdead1c7310f1774a94d))))
(br 166
(br 87
(pk 8 31 0x2f47e4ac15e92cfe81c52f7e25e9bf0ff2d90e2f7179c697d15914fe2e4705d9cc52a5eae98b44c5315f4cc87d789c7c84cb71583314c5888048147cdd41bd9027b1c31997386f0591cb4460b5f768ea83629fc638dfb2cb77d238f68f88c2dda62ae826419a9c16d7991c1647dceb39ec5bae1efba0b3e9822fa923af7145a62a597b8bdb4dc889b5cc7e1e82c3fc5741243982b73179c098a91cf6d71baf83f53466409b5c63c099ae611b6bf9df0cce0e289284f9c4094d0a3f62c1874fc5659642f1692db5ce6fe516f39d2cfc4f41ab43d798df96ef88225d151b9efacd4b2c0e2a5d1b9f47bc51e2f899920d1129a7d608ab9c5b3eda609180fafb66da0cf1044013db15022fa9a62a3e5b)
(br 48
(pk 6 20 0xef6c4edcaa06d26d853151f2f944fc3236cb731d4e55d5d9c3f2ddd423e55d6514b0cbe21e82d897417958a8a289514edb2ae62a25d046fc3f757672c47e045a48716c052ef67d)
(br 36
(pk 8 24 0xadbeab9f128e9071e2db0c837970eaae8a3a904fa26965b62d5707ee796e183f57f7177a0b12e70656e371f45dba3f4934de97ca24a3ab6d15cf8a07ef1409628aaecbe190a97643671b745963f69004322b16ace2704c7d6daf4f11bb14f75f213dee534916818962587fe51b84557c50af1a818ae5625f5af4842e7675dbd4a175f15f767c02c5ade4b572fb9d2484f28bde9024e09ee65b4e34c08fcbe2d5e8dc5dce5d2f4dfed36cfa5b)
(pk 8 25 0x13b9d10c952ebad4edcae82c485514f63d945baeb5391ceadca3fb74ec85e6054bc5096554abe5d169b9447e453a975022df28f332f27a71fc53048c56099cb2731f83f78bcdce70c333e3b13b128116be87f788dfed07ef13da131fc5cf64b1748f82830ca04b60220097151586704ce270c8a5da47dbaf2c580cf44bba8117d22cb4c50b0f6c55bcdd470f4fa03ae88d06e790fd70a20b6d78c87b5c8e2ac5ac5e83426cb1cc6e8a4878b4ba472ded8ba8b19905e45ed239b6fa6def95ac72b56e0d6ba59b7d339b38baeb6ea5e9f0591d9b3d85d6081c868a7c162ea3b9f6c465f6934928ac32c560921c69e23643822e7370bedace7338fb12833c44e2bf70048339b9c1bcb40ee8e591cfc16abed1baf65d05b3d0f45bae794fa0ab792ce5061ae759c3278adc13))))
(br 182
(br 46
(pk 8 25 0x5116ebd15569fb5eb3bdc2bd6cf98e86b16896dd25b63dcfabd15081acdac2abe5a1ad44b74353d7b840c1bfc338f9b4ab16e2a32054693f5719ce3e5bbdd0db70ce2f044375b688761e86c4c878fc5a6d190ae2f3eb6e08eb89f5e82dbad7497865a6b75b178afb66e150709453423ea6b49f5acb5af0b440c3596de88fd3d0b57c5598bcc3ef44ada9f6b840cfc110c46e32e662f27c1766e009e2f4f8edba90ff703e3f328b89ef4c12d690098559c7ef1c5a90f4fd16890956e2a59d7c6bf17eba135341876d7981a0d675690c50ea6839f658e6a25aeacea61470377d23b990ccaad7ba0db74e1f62ca28f82cea2b23b483753658acea0f4bb4af4fec3f75d629af92804d4cfc62fd790d6f11)
(br 36
(pk 6 18 0x27dd6f291f228dd055b9f45a7e0b07d6bc52ce5b44795a9c5046f42ba0d7a7e2ac111bb6f963ba29f7589cd4e2f1b6bcab7b745c162ddb0cb27a71f)
(br 112
(pk 7 24 0x51458f48ef181648ec1d6f181b98e79e80e6fdd905ebdd044f95d9b1591f4262cd9745b416471704c62d1ad0cb5cc5314c5311d8bd13c7aec3c5331dd0587cf9e1e4380ed7009ae326edb89254d68623e27a2d)
(br 62
(pk 8 22 0x28bb2d49ac7e082541eb59284171fc510dbbaeb78ba43d9b2f9d54add795e310c943d1f917151f0a6087be84ac482629a291cd78bee1916eb9955a3f153588fa191145759bb6f11f35884f5df44523fe303f889ac3d9ff72388a4719095ee6b2380316040cf29aa1333df710fb5d4c543243097be887167faada23511e22532ccb6ce1aa19d7113591dba7d2ce2cea7115031d864338b68e91ba54bed7db98a2f91c8a6b17cb8022c97f150cc571f6bd62ae1016792ce38d6767fa2511e9148ed38a3597de55762587888b361e95c33b522ac8ed2452fe2b0f79494011698a088ad892f914f0daa9eb178645a53d737)
(pk 8 24 0x51576e8ab487b12e826932c2ad665deab82c572e659f9968aa52397a0b1105df48fba1179617cb8a659f546ce22eb97abe2d0c97a381aab3cbba6ba252938152d6f00fd1796f4a2d2dd732c3fdc373b6e5756a7146f5ba3beb072f7a0a0c1bde89c5aaac1410327c285f1a026140aca6e90188cf8b3c26bf4821ee1a130c77f371d838256b44432eac15ae3dc94bea21964f5af26f1bba663b449c390f1c7e0df4096946e0e52afadef2a286e45d9d3e83daa6037e294ce680a0c2a86628049f35b2bdd3e89ade3b923fc44be758ff5e39b5e9f4b01dc32f44ab3a180e541a598b3650fd7c2fb2bdcaefe2b8a8342614f14764b568a8024337001c51db75d6089c7d3eb390c4f465de8ab21c558026fc19ce65a01413c53864b59d7a60683568a1f156ec80208ebb518a87b7)))))
(br 105
(pk 0 0 0x0)
(br 99
(pk 4 9 0xd4fd03a404cb5ae5f3e8b619)
(br 198
(pk 9 26 0x7d2993f4457a3454d1f408b56f315f4838b28eeab5f11150c452b095adb70a49eb2228458c457c532db5c9211f7d3f4cbd3dd911b04ae6bf75b70a60d6cf2b7721cc1a53cd2c856f758fa257950123e28f984a8f983ba86039eedeeb6b88f08f7dd836a408fc5c2db580a5a8125a0da8654268442dd1059a92a26a1efb823a3af115c7c3b03381cfc46e6c5bd2f511f187337e6aa796795021e809e581c513dc08fd7ad4f2ee8f1b5059956f458b66b3e89c5c72a4af4b4a204d962ebdc530f0ff6ec48b7b38d45ae608b145b1e5445ac09ec16c9f8a2ccb16c962e3fa25bdac94789f149bc84cf1119c540c158b112cc5b62408e5a9b5f49d61db482d111f3da2945f12a462a7105855a92b3f943f10dccab5136dc55cfbe8a6be444b608987804d24671f013d790f0be47d5c8692a56e8437d1766ade2b75b754a92239f38fa26f8b5d1116c640b969ade52f82204d5d44298ed06753eb6ee643168ab34b746fc3f5346704511cb0e27e1da99c7c5582670c9f589c5e5e924b51104432072ffc41779b34d635e93aadd21edb8c7534339af088ab0c9cd5a076d9e3670a7965b6b8a6f60f)
(pk 8 19 0x737db169329c8c5ee683920de2084179604a27fc52075e2265491f574966bca652334f8c83450fa5bdb15314fecd88d011838a55b66a53590e2d370dc013a67199c158928f77d66d558b456f450face72c8740a0c8aa62992c3b076e6a6fadb8e6862d10e0c75336778a0c55e2c14c137321acec5eb18befb62a840ecfdcc4f1b88f96d6738f81647e0490e20b5ef181e231176cd38b11)))))))
(br 158
(br 121
(pk 7 23 0x1d88ed2fe6a31205137c4a61e8e66eaa1d2977db7334fe9220a7f15dd5b2aa9e350c5dc2c311dab8ac0ddbde83b3bbbe431cd3e6542bd58b6c90f41aae213f98837f4e55b36d57d0b39f3a8eb559aad995b4d45237f3069fb9f3e1ae63ae8969ac5e20bc31ba5e3aa1831cf89885fd7a49f88fe65444a6d443720cfe6312fe527ba8d11c510ed4b)
(br 111
(br 92
(pk 7 26 0x294fe3b554f9ab685a99259cbcc0785144dfadc5b8b4d3c5b9133b44809b2c15e6da5238e43826709643c32a34081f00f73799cc4401e5642cf58ab4f61ee9e44605cd5db6a81832c87445a41f51e24c5264e5e6abd3)
(pk 9 29 0x388041e56278dfaf55c353ed703e667499d878317f7e814ec670ec3700f860cf1bc07c44b4f2b76583b86bc6d2aea265de81435e3f233a8c64fd3ff413dd822b8c928fe2b13bf45c96cb6a20a18ae15c2f9210ec8fb0f7f493285c817f8b05c56fe9f32ab605f2a52593e3bfd7700f026f1abb2d1713b36cb5ea043719c3401e822b86ed079777fc123ebd32fdc2de826d816a3b8657f1fcef6c7f436d1967d4a6da7d2c19ebb30f3b8ca04d74b99829f35c8b21028d02a5e0bcd5c5bd56557b606a59088c0be457a061e9fcca014440d4b0ae1ad9e0bf9e7cda818abb362ea2ece088622333962b9e33ba2dfcecf345d184b373288c821cbf94d199194cdf9b552809851d809938af7a66c5bc454ac481f004e6bdc3f4e288fb4a2c76431581e2d1a8d74b985a3d40866a8eef2aad131718b9c570edddfc7f72a530f3ba593f46e9e7933d3b118bba79aa94e4db037a3fd5194e53e3bd274459dcd4355b329cc29085790f10bb9acf8e4e8ee652795414651a291949e32e67194b8c53219649d8864115b0a47b7))
(br 68
(pk 0 0 0x0)
(br 76
(pk 5 9 0x3c6eebd55732f40a42992ae0eddb5ae6d6a53)
(br 70
(pk 7 26 0x2b804fc302b29e8f81e250a963a629d9aed8d50b9a9e8854d7642be302fc5a967bf4525761ef33911fc5155fcec4bc8712bb982fda70d4133a7a81ed8ec4a07a9c14ae07d4c2a25bba18ab8b4a1d3cdc2b6e5cf7bd)
(br 86
(pk 2 1 0x62d5)
(br 112
(pk 8 23 0xe89754141bdaf3b81f79a9a06f73f7534b52d4f5665e1a3784e010ec83ecd8ce2a8052e43cf3471d3535cb5e0f0aa09bcb689bdd973b1229a5a236bdfc2d25a9804dcd1bf5c4b0760f04cd5d94f8b9b86e542a0acda8e288b23aab5ea2cde2b6e7736e5a531534f1947feca260bdd377cae057c525d313f6e3ba1238fe07da8d2af8780f530921485cd9e52443b90d34b1891db74bc665af68930989e20ac4e4d594e7de69908e1e9458aee55d929b48e72a0f3974103f11)
(pk 9 26 0x14e3826283d0b99ef4ff74b3de88e530545a9770b95ab990fd051152af46289c5c0292db8c5169320100321e1590ea7aa0634f3b9d4a87752e2b505c03558dca6aa06290ae29bf3aaabaad23df059b17017044ecd86b4ab80aae9605cdfc87950d54da288adcc115cfe3b6d2ecdd03153a8edd05f16e5624ac0a44ce62821c1ed10af8c2d888e53f1fbd5566a0b70b8af2b4f5eabb1ca757e9cc56629cf0493796bc6ee0b42edc15bb25b9566ce4ff4a0af046b92ce4e2209bf529a9819cc5abd264ab6e34259aeef820fb48ce0267bb378a07caea61890ce7b954b5eaa88c7615db93f16e98623b7722ca40a4f0969f491766d4e87e63b92cfeca01373f0c3b25a9969e20674b58a5e873e65786e9882e713c1bdaf11be2297baa8b5b702616bbeb8534c8550c016a45d5dc440dfb573ef0d6e0f))))))))
(br 182
(br 112
(pk 9 32 0xcdb2915d955640c3dcb4ef12e821bf5955ca9e80137ec5e0076e273501e3d002072ab84c0083e2aede8ca63ba2c86b7e587743877112222d2d877cf45ab4146e73c516f1aa53525a02daf20a521ce23af0ca0f171351672451d158ef9639d7ab6446a916fa22c2d1897d629509b5e89a022d6a6a4a688552aa8f6e572ae7a66f07a2c02143a648637283cea6782666d43f21e011db38b359e9e83786647933229e80a99c8c0d9435b750e59a43d320de0a83d0cd134f42bd05a9c48b645a220f8ee651774c860785da8716cc4acc6654f59b543e8306f6bd4d1ccdc534a52ce2d802c4cee9bc7555b079a9a4130a68541b411ca16c1f0b7b714e0278d463a2e3952d50f8a96807dbe280aa30ce78d4d2d1b85b9b171d4aa9ebf4775344550f8540fb52a9db16884f67c21f248dc29a96310e3b38e6202615c02f746f23b3d62f5506f038a5671ba0db707a9e8b5afd7)
(br 121
(pk 7 23 0x9f2a48a352f1518831cf697776fc4e0b668a33e9200b0b362a0788657d7b78faa24505c04043a9c7d3b4054c530ea5ee514d40c7656258ef45d492b7ed0956f1db3462a314df4ee2b9de8b53366bd3e763756ca7546966cf877251c772de65921a0bc6219903eb9629966b69cbf82d952b8dd243476471cbb80f94d26dea36115c97b40ce59d35c016a6bd6d01bd)
(br 113
(pk 8 23 0x49be7de18a40207cd23938952963f12d4e8b5e765ae328a854c0f5ce216f99f28189d4c3ba5bdd9b75538b6b716e2d328bb4aa86e549f7766fe962d79aeb77f0025bb362dc5d5c32533b12c14375c13265d3c7390e1e99b190b7a2ca2a1990085ba9c44653b06ff5ea8aea6859d4e883c1cd7b172c36ec4bc3431bb68430087acd882db81f53dc5d72994d4449965c93521059a8999ea91bfb38a58acba50b5a978d011daab14cef5da43c079caec9d4cd83e15a7a373c601056a7963aa9a15298c8487957868de2d43d7bd01c575b8b75515d716e0116b5)
(pk 8 26 0x379f1fb36898bebab9e4eda4573be62698659b1da22cf6f469d113834373b056cd6f107f4c2ca25c90df68ae516be0bdc075177328b7aac5b6935ef5a8a2eea734c344e57396d12bf8ae2da30dc84cc0cd407b8a575b8675c41264a68a56751a22513fd7837190675b9cc5b3a351db4b5ea8b3b37e4fe658b3dc3b2bebd6744c1d3b923103c5b0fda8a72c7f0edddfaa52583301690dc697b6f503511e434fea35156cdc4eb7a2292898528f693245b2d8840469c54f3e7713462c5ed2aad79c8b3d3a5b6899133670a03785292f4ec0cb9c901e572dda516b396c88e29af397f1fd7ac8737537d))))
(br 198
(br 62
(pk 9 30 0x75e697a0c019faa19039e24338ab4c559d55dcb3acc990775cb876e29a4fae504cb7bcbcce499898e73477556ea3b850423b9dbe81f84eaaa039dc8a47f32a8272416beeb862d560a194c1791cc505ef2422db78faeed70263b83a0da80a531d7d539d4098f40553456e648a750263a4762814b807a9a19238b9d7dd9aae7b8ac4296b7a888c1dace22f181f32354c8a7b7c4c61e8513555108ece3a530ecf1e2b3635aa3b1109e62a9b0f09ea9e966008e865b72bcf872854a6065378943a65f417484cd11df5c6707d53925b0ab4aa62dade8091c8acd90c5c2eaed23b851f689d4963b16798a6a22d791921da258bc0afce7f5d9aad104e29210c838a6bfc40a42e9eb1517e8b34b44cf15702b14ec0a990290949e4e44ed49c58452924b66d06c51041c3ea12d98544eed51f)
(pk 9 38 0x8f8b6c52986513445df6bccd3f45d54b2cd3c6c502647ca7e4bd0a03d9590e761f8a59aad995f12a477351d921721d7988a6edcad884d9688c3f6f1098a025bf6e465111b6f1315db64b2db98b311f999b0611813721183237ec57dc3c88904235338faa677358a64db9325be9cdbe1e90e249250b9883d65bc230714f147433b6ca69f419cdf8e4b66a2597a7706065819cbc47dc3c19c7e81628676ee23559c432503c3d55603d1459ee42ae3a213ddab360aaef4884926dc4a5b8959984c50f84f4499e81a43d9a869f1f00387a21cf1b031661bdf110f14aa6fc4141b5ead126fdba6492265083bc316718804997885ab3d1132a659d87b364c8e87aa31165ed874d416f41fedc90ed79945d44a6f0c640cf98e932da1294d11264a08c44d51b789f1dae5556d7212d6c8e1a681edc416d4b16f39abcc9d501eb1c8c125298eb6ab64ace20a7d1189d18f7096869c131d9d653490e4372398ce75edd6f3e8e93253d1b68773eb9851099325b8ded7))
(pk 8 25 0xc8d4fc7d4432d2faa56bcfe076240f1f54c3b62da59d84f178e20b1207fb86554a6b782db431a52394f01d2e7d879623aa27f3b1f75e84ea1fa4b3e14350c82beb0f3a7a9de9627f6d8b031f2cf6bdb48f84fe75172582ab81a5ad7a22a2bd0c9a8b8e9b9878fa5a145adb9aa02ad89e37105d659c0e007a7be929d54a799144ff8daac4144f18a585a0fb2daf1b956703c0ffbc447d1dd101eabb461fee4b12b2c6ea7b6526dd693e7593e37421bc44ea7f290522344c875328e1e1b8821e37d45bad0a89d4a5845e3566f23c91ad693fb7c5)))))))))
(br 102
(br 136
(br 123
(br 159
(pk 8 30 0x625719a7d5b4bd62d309735e30aa25b446efaf959ac5c924ecb15553ef4987dfc3299e7b09825187ad324e11fe56311fd5c4b08d958469e2be6039afcdcfdb1f6ca92f30bc34db58a6cb2dae63b3db73378c8aef82f1df17fa6ca32a5b3fcd84fa612a34eaea4609a6c2cb3befac5d25ff279b34fe79ebd625713b3cf3313ef5db3cf47988de4fadbafa49aca7aab4a027f61ec9ae5f3f9a6cf6109fbe6c94d9a03f558bb68a8585c4e69de8aef043f6b3a94d7a451a754abdf3caf9d9eac5f333b39a66bef3c456797db57b8a808cdf97d17c2ddcd2a3172bbf24dacd770ade9257c1630bea4a9852cd365d331c6e70c4f25a021236fc88d84ae0b1738614af846a1ecf614b13ca7e699)
(br 166
(pk 8 29 0xdb4bd623298b1ce3acc981a87b992cdfce4be5532b99765b4be294f8df347b333373daf3991195fe67d9566dbedae4f1a7767411ffbd71d478ab2d7a961d81ddf643a87b5e2ad96fa6923e1ee4a8dfc3b5f058feee25f7c5ca6a6b60bc96d26bed1ca445af99a72c156bedb356938fb6e438eaf4bd31c53ecff6a5857ad2aadacb6d8d3b67bc55342e27329659e19948c4568f2dc54da5bebaa867f63a62a58fed20b5ebe844eac3dedc93fd1e606598aa7daf1ed7c6e5705af4373133c97e63e9aefe3a2e5f29b8a24eb9ae56753eaf5dc670667f4f9fe5789e03a3e63c91514dd26063ec662e777889e3b9a14acc29e643d94f98f6e1a8c47e227e148668f86762f38e88721350f1c76518b698e606e65d33e88cee121d2b8c54ce275882c7e0918afe9614e78edbbe7)
(br 109
(pk 5 15 0x1a64b51f9aa82c7b47c4d305dde377dce6ecd1d679fe3b)
(pk 9 33 0x2ba3fb60afcc7942ec8b5ce59679fd251cd5df3711f7f94d46149e6968a3cf04b875f3da3fbe8a786382a71d909666cbcc2cc111f11c8bc90edacf05e23f25df3db6c9db73148f9ecd94fb9f357a1398423134c1c272cdc91daccb8182f6dc2959be9ec5546979f5ce0bd9e9a09fdd958964ea80c924e6c76270e5efed86edb1e9e494d72b0852cf61ebb225edc4a2b6a519fdb22cef415e1cd184ec4e5c16519e4abb27536f147287acd334bb6b99f3d277c3c995df4b24e6c5c4ba55b15b34f88dc753b40596544247ca42b9e6923e3d187cdc372b56c4f3974c4614838962ed9edbf9edd5612064bd246147fce9519df2e23ee719e6867a9139e514e9b3ef447f688faa4d2d55b11f313e9f81636e48d62ad8933269901bd237f394f3eced4e2cdc9f6fea336748ac54667b62b3db59a7415696d765a9129d4563b348dca6f3cea70f4d966bf9e7cc37cf6dc1adff49f5663ec05dc1e5dd954f22b6ed98c46e7b13bb25977d9a15b0822db9dc54af6696fe63915f562e1dbcda44e3d0ddf4518ef6c92fe84fb3eb35a96bed334e82d3055d9976c7ed71d13caf11bcc5c543aea1d21f2289c42fe2bd21e94cb2314b5ed5))))
(br 117
(br 97
(pk 6 27 0x1b7eadae932df941cd659ecfac10b42c723d2f9a0bbe2569a50c69cefaf59ea71996f859e8bbc73a91c3501)
(br 135
(pk 8 24 0xa6cf0ef9e0b5569cd33db7189e2664f82bbfc62e02d954f364c3ceadb66690f48fb662e0b18f93342dc5bae5313bbe1eaf5e3eac1684cf1a7c46bbbaf435a4295ee73567899b9e6be2b914fb13b8c526c2d9b9ddf23ecd89d9416bd0d194c742d21e8d7e3dd867b5851df17c73363c67e282c4fa706bc8c4ca53cd9144b6672fa336ab3625391397de45c3d538576be32edc2a26a756ca7f26dd4f29c9aee610b33748dbf5677365e51f3342f0297d9e6b135b627539aedb2e050b5ef7c390aaa5f2bc6e2e34d48cca6c5e7fb)
(pk 9 28 0x39bc0a80e094f1489ec5cd7766c4e6ddf4cd332bccd6dfc65935e23370879a2358b368f4f8289cc40b9b88cb9428141c6553cc59f2c8a44e8f3d9f7bc0dc464c8514b6e433a8fc5ddf3c933ef383d3e964d96dcf6372c0687a385c69e3bd0ca1acfa56cbd748bc3d679e7660b0cb431b9ac99cd2ed48dbb29b3d90b934cf3bde817b65e8d13857391fec0e06eeca9767dedcd7f78ee5f34cdf31dfc634c8c651e9e63bb28c5a913f7ce9e33bd0a7d73964f31b54f2fb407f405df6ee1a666be19d5679ef3490e7db64ca7df7de32a934fbc205f379e7cccd1a15cefdad82332a7dafaacd955f45caf0342cbcf3f19e71eb119b551ed22e7d5eb9c8f8c4b3e58a7d9e2655eb6c7f9e477eb914f7dac55b765e3329e6becf3ec9cd71a66b934dfae723d39013979a1)))
(br 113
(br 139
(pk 8 23 0x377c5b732952e53ef1cd3e4526dc2dca0de4f91b818dc79f37392743fbcbd93cde1d4d7dbcde6be58b48e535e8164e3f7579e6179b6843cf3dbc74f8c5ce6e6d89eec32b3f6ac4b25798e34e48c5e3bc89cbe0b6cc6ff6152ef87ad3cde6d86e57f673782650ff3809ce77f98a8c43d69a7018d3e0e7837f349539df767d5e8fdd586be7ce64c5e663e7f789fc1148fc16a2099e5b6ea2973f6943c55c83f727d703d25f1dd84e7ef148dc4679c92fb81d510d2416db1397d4edb8dfec60eec4aa1efb5e8fc099bbd2753e82b9f54c07c6309592fdb552f9fe5377cb2bd491a608b23449c1a673641ac261b988e7d4ac4b261326513498aca88ed3b61976b5ea8b22ce9fbcef132caeea2237f)
(br 161
(pk 3 3 0x30466ef6d)
(br 135
(pk 7 27 0x13a4d8ba6579b2db8c59a3febb098ac11a4577c43629509d9413bfa4b091f6c67ed66941365b777c54ac93fa16fdebe69f27d86b90a995df3e7d9fca7f22727fbd9e13952f9deca0d15dda10bf8be380e936297ceaf5dfa27b4b525e78cdb956699a34ef3e04c2ad5f661d2157f80803f09ffab3da884f4af778c4b7e8989e336d06e0bc9d58ccfae4a2d5e38ad5)
(pk 9 34 0x35550166c46a7364eefadbbc653df6756282d9a1dd84348a4760b2fedc89e02f33421e421ac2d4d53e98bcee6c908686df964fb5da9cec21793b78ea7505b33c90b34672f229a82d946e3edce7532a03e58a451982d4eef31155c956d8af6223c9138d4e7271b8b3a735577de0b61f05decca6139b5dcc26a3a5f4928e1d959ce7edb16493653ad53142f3bcb3278e79313d322336cdbaa79aec6391964162b0864cb9039277328acdfecaac57b10cd59663bb53db6c7e49352b22321046a988ee13ea972b6437628eeca2705964a8a086ecb9a35e66d4e51d7c97d1532b6c16342b017f1b4c26bea4efa671bbe82f06ef12c8ac17a194ce69d7952573a82c6a888c73f788c6efb773d8349e01ea988935993892fa473bb48cda84e31f07353de2b35017f291dc66c27dbd2f8842aebcb2aee48b71a1da4f9556fa61d249ef9f629e70ef34d4ecbb8aaf44ffd0ac2b77cf))))
(br 111
(br 173
(br 89
(pk 8 21 0x12c84aea70d7434b1b932ec964af32fd9aadc6da59e4adb22dc5bcfc0446f4075226964e4eaead4eedfbb2dabd528bd43392cbb7eb16d53a97ef9c6b29d2ec569f26be2eac10f211b39672a710f9d4d71bcca236a4d4e86cfda94bd4b2e49b14dbcb29b5c21f1b415517756148524ef5d96d32e957562a7d494e74375d1ea897513d1309bb4d4fb6bc754eb2651ca6459240c6af084819ce992e9954eef13c5a9178dd1361314a5cdb6b44a76c8ba6c932460a4a242bf86adc0c84237fc205edb95910e147f2930ed1fd72a5e195fcd4f9053675d9aa9f04784f512243b5043af4653f9d3b)
(pk 8 26 0x4b40414d49d9681f0b72cbe04c11478ad983a9ab2678e88bad478c565bb94ef7f9823380b575caa3b6e553085b71b964d973a95aeda7f94cb44f267ecc11b80ff68f1faab53d1567935215b4ea8f738671fbec4b6bb67db90298695e7f40a5c7c704565d795f14be365b6c56c2ec9a62e6a26a9eb9d6225f97eb6f7896612a89176a5b704e9faa910c0cfe4b9d9131750c7efb1d556937f5730f965a9ea02aac154aeac4a7269ab955bf952fb299965c6b24c7db493d91de5cab2024b5fc502f3c63b8256da621edfbb2da25d28173d309589f0ee1c176fdd952bbf0130f9074152d26a2a7af2efecca0952fd1340eae932c57de0bf8ec2cfd24d562dbf53d18ab64280a94a9738b5e3392587a65791c9dbd))
(br 179
(pk 8 31 0x6d14eb29793265d22e53a26766a1b9282fa5a9c22ca7e02bd77dfa129d8ddfc4d66729c2f55613ea43d405dbf36daeca16266fed30cfed9e84e3b2e0a49589ec866d47fc217ef84e650bfede850edf65ca692ea53f9a87adb12bf7c9f63b014ed5b538dc5dfd4a80bb84f11e4e13f65fa19e10ccb8546f3f73d09ef407530d41fcb9cfc293bb0f9a6bd4b0337f34cb2efbefbd523c7b4d34bca95f3c867f6c12f9a6fd132fe9330ac952a525d51df2cfd8cdfae435aad21be5ba68f2b7de3ed2cff8437a704dd214ed8fc4f3e3ef4e7a53b09865ee67f410cccdd4e0bc96f2efbf53ee993fde037e9c3af34a9c4a7da5aa97c7a129fca918bbe3fe13b1aac9a6f50829f0a112c9cd33294f23dfc5b8ff1fd5884d34fba9a85caa79d8b76bd263e1e9d)
(pk 8 26 0x3091c66cd94f174bcb2f26e5773ec2b7732852d9bec16edddf4817af3c6b302fbe59a9d2c525f66daf7e8bd564c84e2f7a14db8adaf53965cefd72259d2a40a763098e9663bf38a5fc6db69669fdb8edaf3fa1187da90cd9d3a7cdc652582beb85efa95011d9fc3be73a966377e8394e3b172820b52bf53eef92fbc3ec2e08149ddf2bcb235e71d3bc21828590e0bbe6e6b8383bfd850bc7f21f06e8708173e087042e0202c159bc16d97cc1423a071747ea47612feef47de0a5dd281bbfe0f90dc169c7772623ec4e15cde7f1d2103b48ecab55)))
(br 139
(pk 9 27 0x1f78433310a5ca19a89ab4c809702f93f8ab539c8e843ec1aa18e78c1923aa334d972469cbce54e53c466558bce902fbe2b0f4aad942591e42c3d450e90816d3555f0621652e08ccf62ad5cc128dc9aa2654bca027f53b3d9625052287a5f0703da32eb50b0a7f9eceacd972a9caea3e3658fcd60942d159e35159d0e9566a4843d7c59ebbe5d04a8c46db828b397d502f2e77caa743a165721f02f15dabbe2b67b2cba4507348e85755fc15bf9140ba36dc5cf607f2348e3be6590a8d1edbb506a2b3c66487ae99ed90b32d9e3d36eae1597133f1039ec8e1b8ea34e38fd1e1e83428674aa7039ecc4d324a8af309b8abc2688736ae50dda605e93126df4d51fe97994b2072bfa61e8ca3291a9cb26d57847e131887a696d0f5729a94510fbc97d10fe31abc619f2ca729cdda51cc529dec8e752a4ff4782db58915b2cf88cedbba6110df3c296111c4a5bf10d5365df22f8c0b699e4173c19f2cf1af87287b54f4091555056583a64f269a21cb959e21f6d14d0ff3)
(pk 9 31 0x5261358d4bc13b5e68bb661457485415e32b1d093d3afb66b3d048a81dfd5b1afc8d26ad31d8ac5dd47f5d1a657787b27931aa555f05456493370972a266a257036cc2d5148672f8eac54e4533309b75d0b0ad5d8a2482da43ad22b69984a9ac69d57f4fa3b2c7d8549328e8cf3c497da5e789fee49f278dcc76bde46553c56611ae753914be693aadb3cae0b35fd1fe0a6edce0bcc7765962d0b809847e89fa96cd558c417b342915b59b138d384ff0ce5d22bc6277e844d2566180b2d9e158f58a34d7c7469a11a6d480abbb3df10856332a0a3166c4a1a23af8d5142a1a5c332ac2724a1aa1723b583733cf376e42e729253d1366924cd55841663ed0dd24e816e7550d7dbf813e493ecaf6ec98e0b028cfec6be4bf86b9fbc0f5ca483d2943984522b359893aab61af2368390dac3d173908ce187aefbc71756fbc07e9d540427edc295e47f3))))))
(br 166
(br 141
(br 119
(pk 9 24 0x2c9c3ad6bc59cdcf06777cb3354fb0809855eab4b83c70b36b1fb337be0a59303119475a9f6be22147af8305f3eb64c5495ad13af97c188c83593376f01f3cad70c97bbff615b364461830a2cc4384cc41b873e6794d50b9ec05ef09cbd1366b4daa5ca88714954e6deea13d859e42da7f99eca59920be08640efa19e5c75aa51e92ae082f34cb67c919725f455906fff2c50ab0ab690f4b8cc997e33fca785cff7d13c3ce2bc446426dd89faf0f3079ab11189e7db796620d5e17fb3c839f53e6bbca0f145a232cc69af493296614d347b6ecfa44714b995d9ad186b59a843db2bed2275764e1964fb119d5af4f967e4c25279b795a841acd51a8d50a5e5f4ac31e0c5bcbe68b5273f6c0d25f857acd44cb25793fe5a69a2594e6a8132b714339f5ccf3984cd6786b919552757033354f06a8256aa8697294f13d7a6a5499564655e8519b06520c7fbcd66ccbe4cd0b865ed452619e6714bc9d92cb36f3f67dde90852fb2d9261568b40bc5e4a22b78a5d9217d3c9a977d645227b09f55a53d9e56dbc147b9215325d76c83e7fd)
(br 111
(pk 9 28 0x49bff3927e5626566713cb2f89088c11b6ca5faa1cb366cd127e70d62652bd5a278e8b954fec2ef95e3fb8646f2e07cb7e5854f9f893e97d68b7519f9b49f26358768b94105e3f139a65f6676895e9c35889e23797c53ee9853cadeda476589c1526bd7391fc539c520a5b0a714dbc17e13311f912b5dc9798715e42ffe98ed279ab26790246653f0949faee279af29ee65f12cd5a5f13cee145796d2259f31542846fe27fd821e1e3db271788a4c88af9b75cdb2fbecb45f24ff574c2933083b517c35b46693148f417a2fbd3c9fc3d1483769d1abcce655af3a2f659fc341abd57a7ccbe72d9dcdbd212faac0e59fc599cfecb2f466ca399ccf3ed26596ddf420d7ce95382884d3330ab34c4eb113db4e8a79fe42daecbf9dcbf820391d1f1824f478bbc89c66599cff16af432a3369d3379fc9)
(br 143
(pk 8 29 0x1de5af31d6270d3e2d2b9a714165bf0bba9558b85890ce6a15cb94906ad1e985fc612ed21e9764924c52b8f79e19cfea729ed2f25cadaa0b624e8f604d1bc663914a3073a95cff05928f62913c8a2e27c6824859e74338a975893fca35f3f82cac979d91a579fc4672a70be7b1543c3aa7bcd24165d47739ae518533e0bcf7d88cfbf23376f15c0c178ae2ecf97b495e49c2a7391e57fcc28f3d4de830cafa378673ee22cb5e9fb9e44eea293)
(pk 8 28 0x5fc5b166cb94b733c925f7d8ac7e5bb9fcc885e0cb153c0b7205bb9955448ed9238a7f94f228ac16fd0912e52ee6b90514a5ef22db9c3d2deaa4f48db0f414be54c97f00b552fb6570bf9bf47e555bf2fa4f68567f23b3daf6905bcdfadaaa2fb5211fb097282f29e7266bd0a7a895735cbedd95efdb0b3412196bce555b36140a1e90f7d4e15f91fc53ce5f22a4955a9fe0b0fc2d66d53bbf51c0a7f1f8f39b54ad7db860fdcc1b9c9293291d5a92f84eb8cd3f493f89e29418ccae6a2a3ff5c16e70f6447f24c892417b53bf43c5248a4e695a15cfb666c915f69418a8fed384e596da9305c5028f1f3e68f8549fccac257b94fa262796e0b6d58bf4d4b24711ffb11f922967bc9b6ece28d0694f6d1fea9d))))
(br 111
(br 124
(pk 9 29 0x62da721e8ccbe504d52224d2edb484b2fea71b89c74e64a7c17af5df109b5c5227921c1f497d97cfe2e6a33386573bd695a6bd0f63e49cb06654f4956a21f9c08adc777d8226b8b9fc9257e7568480eecb2ddf569a6f288b1f1635ae1a7f990fe63a7cc7cc5a2490e5b8bb15fe3b2eebd8f2b510f2656a4fc49228f7f9c84c921bd81850c815f7063f8ad97d4efe32abd13138e89ee9a7d7a72b192efbc418aabf862af56ce44f5ea7db468851e9f5e9dc634a69739df3106252e6f3fa4ca7a7d131767a190a5ed396e18a4bbeee6b89c563a5495e2e7fb4ab97bfa4195d6456addd350f422b8af10e95b93fce31f0b1d5e8d4b12f9f568f112d3f43c9ff2332b429e799199e6f39bdc739bddf6386ab631dcdf24653118eda91732af28793c63ed72b42409e6524355b7924d5e56b1c0fe893991b93eca548686724d4a386ec724af9c0eb64bfc831f29f69578af91f18ad912c89e31cdc08d391e664370ab7f3)
(br 104
(pk 8 29 0x6585363781163e9135023d9337b40ecf5d964f5ce75511ca113fd2257239aea4c71868cffc484ed046aba2e8263cf9974a4a32e2ee083ff0a9b1fb649af8965f49ac4fee709de32b974d433a4cbe6e1b9886eff3a9b4ccd4d102c8f9af77390d2ebedbadbc1096dac10d7c4098cc1d9ea8a9bd6f2f9d45590f99b07a770589752c7c2ad26a73ff2c5ce711fd4bc6930f40fa3c275b95c77f5ec711807b7bc61eaf8113fd1ec7c163867fe58137321492217f77c3ba58502ae926def33fc4b47ed1716e37496f63d705de30d4b589940b5f831b66393b0426f0440f96e6d9482e72f098a4e18cf3663e13798f46932faf6221fda461b7bcdd97923bf1f2709da09a4ccd2ba792904f4ba0cbfb66de081f022cb4b09)
(br 174
(pk 9 24 0x356adab7d6a138e279529144caf0379b9226adaefac9cca1310b287e55287ef84f625f16246e67a6621fde813b4b1fd765130a12eb4436f2a484c0aca57a26590bc2b5a68872e514a5ebd61765130a5902ed557ed6c0de38e169c426a977e4916ebf54ab1246de25e144d5b78a0c05efd30a5e8562311e3dbf2cd682d05ad76544663a8363e48a9a71cc7109aebcb9056f6aa5e2426b15394f066d2917c62a2efab5f15786257c78d0280ac1119f8ebf54d044325ebc4edf909dbcb78d20d64b7d28a69fb8434ba54965068432f094f44d8ef231c8cb2fe0fef882672ef8b5e490fae5347e5be0cb24791abc5895ef15382a0f6c5d10b5764be31f3f29a3a68644b2352d05ad1b6154e5f17ede539d20ff4efa5964311749e346daab7a8b2c7435b65972197a6841a42b12ca88c476b4efb2cb219608a5b4627eb1dd98f0426c70be4242b65e8443dbf77caf25f5b3f4295277c9e899bc9)
(br 84
(br 159
(pk 7 18 0xd7817f985d2ccb5bb5e45fec8977acb11fb127f9ce72917cc46ba597dd90f4512505a57a2e4e17c1f2439b791f2dfa46619e58c407c9aa1e3aa525f41ab56249be4b2cb4344b036596663a0fc604c6060f9f9256f53bf8fd6544ddf3182db4e7f27fdd)
(br 105
(pk 7 19 0x14724eb0432074bd4a2bce4939efefc42e997e234562795afe2715d6f5f6240cf8d6f2cc355b15f9897ce67ad2a34f9558f454ba9a8947f1912748ccebae3a75b43c330d23e0ce92ea0dc99b3b544b55609fcad27bcd1e7e53811f3213270996b9c3b8bc435aa2f56cc737)
(pk 9 25 0xa315ac4a95eab60ec92b6b61a84626bf9c27b2a87835fa2eaa77f2044967675e51dbd5aad8cc31f2b70fcc3a9d177223e1e3e4caada4f99cb05ba3a7e13c97d0f4f87427f18c42279cdbf0c5fa9399c3a2e3492a1e5986b86386fe29e0b5bc3207bccbe3f1880ffda30b1d12f151d6c5bf38743a6267cb53de6cce1b98ffeab68871f968adfc5ce2e3a66f13d99e0e9c5b892e1d1b5e2bc771789e2bfe20dd1253f4c57bf8d7b44a8d1e6aaa967f14f3a878e6b58198e1d5e64b51d49aa3ca39b188ac522ddaeef8c4b22b19d51a63a4f35e9407f17821f7a49ad3fbb2ba25dbeb52c7eb174d3f1e6391f3b8a1d1e1dad53ca0ba72584839b7e4fd6c42b791f31d444fe0649ccea1e4fee8aa965665bf8aad831e640df12eaa97c96a1e6225ade70f9c0893e1ae76583e2b06fe8ffba1d313c76f0fc6643d04d4aeb50573e1965ab58bcb28f2dfaf2cc2d33f33cde54a6bc9f63e70d2c71d0ac44f35efee710c1d3cbb)))
(pk 9 30 0x3cd2311a96ed984da1e9d446f789d7362ddb03d93d31f156833ccd4c8ade1952817f54f1124414968c2d393ad10376f2ca1e8e335e86e5bde2ba5b81f1e21206799bd1909813659255aa92c9e653dbe879e35b8877404e0d4a41b742eb89136f5c2952f26dd38954a42597e9b6089065a65119e6be6dabcb7926ba8d1c7883e4e2a55b05739463451c9732ef974665ae3173cf830392a7bcdaf79a9ed78c4b2598949f1a5048f464fae91bd8e4961e73995bdaf7382941750179e0c378a92308cd379cb2ef8691cf1e0661a1edd0293e43243462a5f231f147260cbad41675f55fc898b3311abfbf4dbaf739fa9785371e29f1b88c1543dce5918c8846788dc0b2462119997a34b2614fbf509244a336a473b89a18b9de7e4a5239dc6211ed9581645626bd3ee730dbc2b0a4266330acac4fcd7bfae513fe62cd22b249ef97d6f166b6492ccbe3f79337a89ab2fa618fe64602ff3313c9e7be830a226310bce2cbf99673cf8d4b29071d)))))
(br 101
(br 124
(pk 8 33 0x19a2b5d134dcd4d6915ce1e9fc178576463ad817f7c756a79f90dcff4e66cf86fb43230d6c1815c977e908683765d8ccccd72c2917ab6f1de435ceda477e95e7f2fb4d28a79d0123fd7cb840c665ceb32887797c43506e64ea72dac49e29f213503e63c502de92c17ad0975ae72bdd04451984b03143e6aa7a3c57590e0cc4f051ca1eb9907c6d4b092bf5c4b0f71204beccc8dc048a09981f35d7643b8646f096ba0fb1ca53535a626b9d5e390814ac665d35cb20da952af8e72bf34cf279e2424b77ce71fcdcc478c99cf07bb19eefb9c07eb4dc09be2606335fde2339cefb191cde963306e66ad0a19f37706bd693fdf0a23ab4c4f121793f865066abe4b1d91)
(pk 8 27 0x30857320c4e3edbfbbebd488bf9e189fc8f99eee915ea95b4cc5d723aee8dd7f3a66a95b4ee5fa47494a35fa189d057ede1d6bb1fd867973aa778eda7723e5f932dea33f53edbdd48922ddcd830dd3a33933ff38d7678efebaf5e42b9d1f24ff5466a49ed171d215bcee1a5d694b0d72fa3edab79de4fcc0912ea4c747e10f5e13418a4d310f90b3c5f9e3dd3767ce85fccb7a457cf2db60a0d968f510d229ab09cf642a8e30856794663dbde60491cc773b35dfc497d4e6a05cb03ed7275e813b52635d7d1f0d7910522a3e0913a3d7a2e3a936d4b1476f214786b9cf347489a81f3fc97a42563c5))
(br 91
(br 124
(pk 8 31 0x27d06a725a49fe7b15873a9e793144dd966bbab432476d7f0a93fbed2432332ebb9fe7b3b2191bb9cbada7b0ca5f6eddcac1b7e5761836e578e58bf89c19451deae68772b315e84a4d0a0276d3355351882f6bb3d47865cedde6857654af24777f6c7725e91747fdb1a14161cd3b95aae190dc9a53c96533f923f99e613caebeddbcc6ee7352f6cb6d0aa7399317db0aae680a67d90f4d5e4fed272c9ebbe4b5ea37c88ee05910db57666a7614196eda372b8574f67a7728eb9ae6812e4776a462fe6d13a47ec75cb1ffa4348ebd1752f1472913a0ba56f4cc727c9e97bbe61570aa71343c44f33798c73cdb5895d5b13d2f419e257a9dfaea2bf9cd174eff63abd690d63)
(br 104
(pk 7 30 0x1a9013d709362f36f0513b3d1296fcaf6f73b5de73ccf293bf84dac22a5f1495c13e648b6bc94f67b3d2ee088bd9db02afce4da67afd2c02dbd7c11fb1b79eeca396f15f6cb76b824ea65609d06266fe17de6dbb64b2b8d075b5afb64bd20ec8e5876f4052b96e07c099ca2278b3f52114142fb7887ccf1a6abd6597fba576ee93)
(br 105
(pk 6 24 0xcf79ab525ae0577d8475d97dedb0554e5faa50cdfcfb1a6a467a45f0a6afb34f7c09921d223acfdb0d7ea95ae0781f8336d8e555f926f4695be4a5a4ceee7)
(br 120
(pk 5 16 0x1a92f95a963a05fd3fa9cdd788f1cf1fc62320642e699f46158dfb6bdcef3)
(br 139
(pk 2 1 0x3afb)
(br 161
(pk 5 14 0xb72f96fdb13584b77b49a4491d39aec922178f7e48e7977)
(br 133
(pk 6 21 0x34c5e079c331eb49265bd377ae14563a1a6799eefc18ecd6851d0a4695b75b786ff632c7ee84d056af1d4e67bb97c12e7)
(pk 9 30 0x33c19aa9c314bb2f21ebbef6337495a662b764d7ec5073c633119ec74a47db7394a357a7d83aebb2fec6277f0b3cb36bc75ad3eccccf77c3d5ebc98eaac614913abfb9c751bba0ff74ba7f869fd46d70c87ff2ef856ad6ec2977ec12b70c63183e5519fb77124db49ddfb0a67caf6bd7a57187e4bbe639383f328ada242ba69f49bd8beb42bbdf8e31d8dce1b06123f6d495af6a7cd51bb2268cb254a1eb9ddf7929e78e34db7f5f03f679d775c0cbea750f4fb18156266afa9d3eca35cbed22b1fb189bc65548168d2434657f3becf78e270d3f9942270e4c678f69fcd73a4e94ea573578ebd489f724dd53cdd1a5f77ce80dddfb050add915f06198299a44af0608bbec2470555fc9c9fcf27f393a026088ddb0aa9e124539a230f5a92dceacd89a91ddbb20a33dd0afec188257c344e0fbdb2cfbd73c97c66fd9f674cdcf1ef5eae7d922f66666b3cbedb451ce58d7b2d06a5dd1ae7191d97b0c9d4245df1967a5dee9235aa2f106429112ac661564e14f8e7e27c6c9af40960c340df1ce9ff6c66fbd236c4e7f7dbd97d96d749b3ea8a7d387eef6f))))))))
(br 86
(br 119
(pk 8 27 0xa69f99b089f95e53d2f0ca7c4f2c8cde4cf65932de0e1f81f0493fd34e439bb2ac07c1e1ecfe446183aa1f95411653fc5581f66cae750a0641116f9f7eaf4d4e9818fdec3d1697e54291d328154bb4cf8f62f48e24f8908c7e0f5c911d1ee0c66099dae3f1117b90f168154ddb0e91f26311ae081c6eaa148fe4493c483d2adb056bbf8859e1a98bf982146a741d3f695eb76978f1f3df16f3a8a0ad95235437591a82fe8ca7f1afeaa8d2457ff66d8a8daf26a75fcff2fdd905c5)
(pk 9 34 0x1d0447f97f3d061919e115999bbe5d16bb2f2070859aa7328cd10e2b35cd7c515adec48c7cc0a2b18bdaf97298a52089c9d466dd86507f52d75f0c866f62a36f9e0827b5ead5f6b92807332b16f33272dec0c6a57d098ab7cf0dbc545044622b6efc84d09abe7644247522b0f5b76cae5919828b52f03ed46d052712bc9cb0454ae422dc21ae6b8efdbf3fab210f4073134ce66ab5f045832249048b41160bb7f9b3532a0c74af6139fb056d468f8b17cd2f0298bc9c908e5350f58456606275f8be1eedfb4d4b2f1d44b798b9ccafb7321ad7bf9aef31e6de31c91c5f316a0d7c451a17e75a8913a54f37b0445696488ecc88276c46fdbc551d20ebed9ec124af99452638c76d846a76c95af20c6b9cb78e8c5ceddb533d6f4501c92be650d2df341ea5b4d294e799e696e64ff225d4f9e6f66a8f045a51c0043dbd247f95fdc8af8b5e60ad4d7b6b8e8695da4fc0adbcb7d6999ab0ab6f2d795c35df1c86964ca54ab6f2ef9a95b482b9c8af3239b52ff4638f8b5e4267890b3c6644a2d0d6d35ee75360c0898e63e5d33023e6419c39f0647b0898ed71694d049d48edb77557a93))
(br 159
(pk 8 24 0x6133b7b5cb72dbb856d454f627692284e5f3f24ef43f1ff3754631f8a9fefb889ae2d8442ffd969c0c77cd139ab4af41bca9493dc19ae965284e96cd8dc8a57666089a8775f245e966aefeb927f41bfda4ef4aedaf54aa33668efc0c13f9a59ff5e8f837d72faab2f58f1431f9bbed292a55e9341fd9bae7b77de6aacda3e69b488fde8fc92cd88fd564b5bde669b3440c6447d54b33dbbed26ac53fab462aad9a5565433bddd0ac49e9386767a57668945f77ddc5ab78cdbb92ef47f7b09eab1d4a8cca099338cd15a58a5d0906ba97b0fe92f74a577986ba933157eda4ae275d1f853cec5db)
(pk 8 35 0xf66dade2dc7bec1a8e23cec9498e5d4cd6dab6655e87ad2937dd53f49315026efa0c0e7542a510a3f6df7ba6ee2862c7b2f6d9ad71fbedd58b65d25dd2a4ce3e077644eb7aabf8c6a5478fddc14d29c9fd1f1091f2cb81bec756f11f31390d3fa5866a51d2a5f64b3faf87f12c6b75af73b3c66c5755fa491f31cba7f8cc8ac4e2ad2fe3f2fb9032b86bc70cc4747fa7b047f23e19d7e07287c50a79ca52e96c657322a752bd6c16e485bfb628fddd7a552faf52c923ffdb81b36899f6b2570d5e81d8bba0d3d8c67cd7ba657a265956dcecd830cff5df3f6ded4332ad847d52ea6a8ff3)))))))
(br 186
(br 141
(br 119
(pk 8 25 0x920b27f5ce5938a44b1b7886e48462234bc329f8c7c8e4ac3f7b02c181be59ada7b19c4c5118a189e0d2941ed8651f9739db8b7418c51e97b6e2bcf056cf433125790b3cb377e0c592915f6f0eee44666247c27b73f49e2cddf3644f44d6f978c6a8c26a1d2f55119545d8c264f02ee4dec49feb130311a8713c5583c83db1fb260759d692613dd9169094d99df431db16fa59eda7b348fccc07db69319068c4e3550784351217b28e4cd9e7662619aca8635e58443831c3053ab6f26544bf0a0c1452cfc5)
(br 111
(br 159
(pk 8 33 0x49ad9362b6c7e7eebc79c50de2902e0cd7f4c0386fe64e182dc9364ae834bd62efab4563f0d2493d5d8b5ce3155431ac7e05ffa668f213248ccca6981f6bd2f4c8ca177b70078894b148c92be08fae57322b30334fc99bcb329ade6c94f13cf2994bc9227ebd5aef8c56218bc9c356919576e49e7418d64326456aa2369aefb6d06f20bda5949234b6fc1749f286e64b334ca6b94d967a26af416b799b27a5ee729ead77c62b135235066245b650ca5b3309fb7111db9191115619044432d8b427edd5a332832cc84c530c96e287d5ac5418264445a46e9e62b510308c65dba709ab506c56bc1cc20b6326d949c351b5e6986f2dc0bf6e6dc8d33a892488daf77)
(pk 8 25 0x10bcf08c9fa5b3055e0b6cba4656c8865e0d70cdbc5189fa424e6baf9a255eb1172b8c524b647c23218d50ee70d58d06c916f04e79780f8695e2d8ce16dc309ca78a09b259bc53d203cd2865046263e3571f1f0452f30f39265ea85f535518ac88f8863594c307e4ad794979b6d8a6c89e6672fac4ca9789cd919af4b98704e18d2925b79b6c4f365663f0b6ac88345cb2e753b818ac4669bcd576e0d56a4b9ce2423158807f0a8741b1297822cced72bc4f2629059b9c33846d52a9546839b646dbb14bf6f))
(pk 8 37 0x47c57926c2fdc10b7a67b210ca18a927440e41b868f944b62ea310d5be6e4463291fdb98466526dc9e1aeb73ea985e5a95c2db3c69e9794196e2711f2cd94672209c5e4648f1da4e21eb3d298c7cac59e79ed498cf142d99e921506f2be14e5b19afb6c2cdb98417909cedb8fc5227a0d9a2b2355625f53857fac567a48bbb892d2db85c8cdbcf0a3119955e51f5391e260d2cad9b6e3faa32a3e476bcaf2cb9118a5620b62b3c626af2923405491dc4adb86b948a3f7a15e44e8d7169e5facf5396611e896251e70c2992e7168376e74f38a3168c1ca32a6deac0da348ba8541e0f41ae7189d0b065fe2192fc5158a42889e682c18154663ba6e74953b488c0e118daddb3b8cd276f)))
(br 111
(br 86
(br 226
(pk 7 23 0x5569159e4333915bf422553f03f266d03e32c56b9e60c9334c04830ad77ea956f39e7126f0a5b966552a85936288632697fa94c580b5c744342caaf7918a5e6549148cc932ad2cc845d55aa82f44d063a19044ab0c872d3fc5d0c7f8b48e2e6ba4a6690884769c98f3a50106dbce8aa11aac326e11ed37e84456190a4b9c31d13b21c31db1566d8dc524b17c535f41)
(pk 9 25 0xb3278531c0ad5b9d069782ddb1ff9189b20795e24df113098ab3b27edb19abbaa2f8ea0f2dd1e7f9950f9a22dbe66e63ee654a570379e3e414579b66ad2f50f6df34c9fb7add5bcf3626bd6ddf17de79c351fabd62da599fd15c96be59959b9c6884e0c1c39c1432b156c93e62b0d791562e0f29e82166559b22d2be9caae415afb08436f3919bccc7c2ab1ed54792f6a880fd95e82c226d5566ff40ad6148c80f5e9d5d92bc6e2b35aa973f42e352f79392cc6e2b09b85068092d1e0f81166c0fe901f239d1af0a12d503e9f1f1d4791cfe4c07c4f170dc9cd65905aab15e089ba882cd6a6f31f4b138bb5ead143e6d1a7f9a49fb66d89e8601f0a895cea5b81f06fc872982739243b9cd5a8790995d1e1378df98e43c31136829249ebe2fc98bf078a6d05795f995d1ea5404ff3f0c82b4b5bd015393c3faacc3621993a261f9d1d4b808abf487e4c90c1f8d0796852aa7faf80e1915f11db308a42b15afb7))
(br 46
(br 119
(pk 6 19 0x80926752e0d491aad11852cd1323cef85c225158155b01333e27f4d73710c5f6c1a499705b784f5bdfed249e6cd70558af40e43b7)
(br 190
(pk 7 18 0xa90b71ec7f5d52ec926a648e924ca95d23de34318f968f1d55b86ec7e63ca5a9db4680bca96bfc86a4c0416d5711552cd34916dae2a6476e6b8a98f38b6a9ce694d7b79e61ad271495bc1f)
(br 53
(pk 8 31 0x1dc4f194b23bb2598a5559744a635e8cc193fd895f66cc1270df48155d9d5ae90faa6bdbcd73aa8a3d4a1aaac5204c4eaaa91ae3384f1903e2955fd430fe2255e820894c3f18ca693fa493730469c0f48c0c6418f9490d19d53f5849e0caaa5ea91fbe4157e4c18f8a50c55969c5ae07d1bcd7192ea228f0a7a0823b6149c0d0e0cc4974da6142cce2779ade577e4f2be609185304dd31b850dde447ae799785a5583fc21b854bd015bec4a4ff071df0a92278352cc6599555e8a4992e9ac0e08a4c321327edb2305de6c2303eb8a93c49f8427996c4655fdb8ca05529ceca31d7129a993419afe4d72ac6b59a22089a464c2376d8cf69b5e6a649d50ccee6267d2c49acff66fb235ccd9b2ba4d7d7a5b)
(pk 8 28 0x32809e6fd6b83e72c4a870652c5fdb89c2d82b362fe5844e6b8b6a650faaa235f366e5f30f7c5f591675b0b666743055155264665956d97cc0bce6e54789ceb247385b112c4930ecc5db44bbe86932999bda1f6bcc0c1775a7102f3ba74ea51439c4c799c293723eef9275a50f176a2930112c97c9bc98d4a388c9b5ca12a9c8650aa525a49c709097f6e139fa5c84c65324d510f6db702afdbf9bc039fa1af2a92923101492dc1a6df87fedd264f))))
(br 66
(pk 9 31 0x3231cf3612d9d3e029127395bde235c1342616dc311b3619168670149f8be3014b743c1913d2872b317c9cde13c66c9faea20ce9f19a68784f4e6f2b5e84f270657c5a9613cb8c489fe3085e2d974ca1e879c7f441af8f317dd3f196da4c613c65e22b31250e0982b0d0f0b63398a6e2308f6e765a9fd09e5ef1f09e7e7e8162f99869d4ae6b5147b15b6d4b365b69037c19e657695bc8faf79bd4f4e6f2b09e5c558b47f110be6b9a9d25f6d16a58cc3127418fc8fbf7c6e6f09c16c65b69625af8cab947e0b78902fdb8ff9bcd37f42dd3d0dc4f11b8613fa7e67984ec16245fc523fe315a9eb48b8ab168fd0711e061388f19daffa8362b49b6d49958a5b0b6a93f4956f19b2db6975a5457a16c9dfa59864339893f4b3cc192da4506275bd7cd713d90e13d2879fa2223f8219512a490f6c8ab3c8cdf99e666ec84fa4558bb3896dcfcde0b16ca439a6fd358ac7e79a1ed12b7b21d0665c4867a7a860d69404e1ac52f418dde58bba31ca1cda6c9c86a94928450fd74b7899bc2788b365b2e8c719c78d90e6b2cd9b0ced92f8916c8c8a9889756f6da18c7dd1fb9c4361307c3c62eccde4961a0bb5723e1eb525d5eb49aa88645a0bbdb1e62ec9cf1d43e13d15b75b71fa9e98a26f07)
(br 16
(pk 9 29 0x3080f9ab35c7f267173a1b6d89044baaa0702e2a6df80f82b8663e6f0a1fcc1f0a6d7f34054de0d5f1773aa506e985d8d92796c0c93f6e16c0f8b6324323af44e6b171fb05555258edc370132dade63551fc984983ea98de0261409ed0f1763caa447ae2792446ba2a5571239bc5d261aa962977a094833a89d4be49d539bc222ace435890641d82c55b8b46dc5b63e5b847da83e35ec8149c312dcc66616ef51116e110b749a5e28a550f57db35219aa1391b21c2da99ce0521404c435e67119a4af4a67e197ccda960533135256f5f18fb5cf318fd0f3f418225a6b8ab023b60daabd495d1af55b66d492d9d97535c5ba717cca3465372f4cb22406942d86b936e5fb798a46764a609e8ca9434fc4b0dc154f8c0e58fcc966ada25e0f0324d4d226bd2a4926bd2d9c56f5794a610c81f4989319bd0676f6f16cc322597903d191f96e2d11b6e50eb7b1f624af4b328e3822f5e5cea23602498b62d0f44f6d98f8fcaf6bb125bb6ec1920f574b7b1354e85a0afd1bf0eadd1116f2636fb693643af41c194293c290531287d29f832db7ea5e93b7886192ac01ff464d7db6d528ad0107ca6c5dd)
(br 119
(pk 6 17 0x84328446dabd1f9655bb14040e6dd952f0c701f2530adb19fc987ebd298dc16daa2070a1b31e19517414059b05214b7b1ab4346f265bb6cbd1583852a7fac5)
(br 53
(pk 8 28 0x38fa5eb8dc356f18daeee1e8b7d26bb864989da4a9518f349d0ed3d24ef43abd11b52325eb4956c870ca624fce707d0c559d39c261fedc43ad0649e6babd90e2319cd75d07f26d611f935ec441385af83f8fdb36e2703ed72dc93d2bd6d84449abc0f83811530cd83aab337972b040fa5ba6a21e98caf2f9d7147109ec563b9e0c6b510fccde96d1ca63ea7a038c869d75c3d479b70b066f4487ebe298a559aeba0fcadfa5f0ac9c5587a8f5317422791098bbe611a1fedd5b4913c5f5d24c19e72f2a9d5525bd01578af1d711b736ec8cc9948194475232b360fa88ee372658faa91e4e47f6477070163ef457b04854c07c220cb5877da13e6cd6535ec99a40fe4388e03f22be5b)
(pk 8 25 0x32a2db2651104446ec91ca6bd2e8fc69e265fb265f6d99bc93cd8fc2db1c1f550ff12532e9264f287d105b9366c9f9bce6f49edc29b9cb6a343e87f98b608a90311b5db749738336fe6f222147383b6eaa92cda9ee24efc1974924f0d2902ed9b5eb4838b8df87a2b38974c7d43b12e826c89edb6b0a653d772dc794f45d55b75b8b41fbbe376a586f42d2dcd37e97587365f419941640644694b40648cce96d71e8d2d792312e96f4a230a4c2376e694948b6ba6a7528b66c93c5ea13f46a4b6e232e82dc85a616355658e949550672313d076f3a66d262edb0f5444b8f2dc4fc512c16ee53aa443d21a9ce57afd6d528fce8372dd1e754f6f02c3d3bf0302fcd8a0679307314b7a7a539cb19547ea6af)))))))
(br 101
(br 124
(pk 9 30 0x79ab462dbed9bb7984b54f9e6f2971454ba812f37f973ab6c3eefab42841970b4e3ccbab79e931aea9da1a420c45130136666ad282c503e53419ad262690e68bed41b9756a9ccde2f8bb6d7ebcc34d96790b092dfe0f54a33dd24531f6b8ca595a894a4e3ff050615751cac512bb25335a4cdd8c4cdb59be314bb947fb122e452b894154b54eec80bf734d4e956a9d0612f76a2cd19eb8be4e25e2bb253499ad1c1766a9c35e4ddae87aa7aecbc6158c4b3a87a422ef185db6a712b0bf4b34bc96a7a15c863192f89c554e2535a4d9e746b85764a7bc6717921351d188154cd780c8874e6f4765bb3a8a7e0871dd843c7292a89bb3a95819499588b684bfd61f679fa4a5d3953a0c2ba4bfa9195012e30f857e92ff2407b2910ad283dd4a8b4a9f9be3794d5a6eca6926bec99cd42ba44b73eba9cd24a2fa9ab4e42b060f832662f885bb4b176ddce0aa702e79017ef9a44f1f914e15012148bf5a915b05e4639a1e232316dd4f664ad7211c43e3734178d5a333aa895692522207d26a60f77)
(br 164
(pk 7 24 0x62d3ed97087a957a75b55b21b7b05e60a6672bc849c8f8750aca6b3082c0415b7e785bdca02cf4e828ad4e6a6ed465cd633239fe07a4c8feb97e774880a4d02b4c747789af8937833844a0f714522d67a2610fd285a776c4324de5a2b1e93009edeb8a9dd9ad7a052704ba92e1cb28b95ea36b90b3c4fb4ee914b)
(pk 9 35 0x6933c28a69e319d84ac6457c65795c47078cf7611776d2a2ff2ea3c2385e578a4565d03c85a4b40af1af89d2c7fb52d4e57a78c153e34b5bce54fb74a1d9fdf1b588de7f8955ac2e826aca8669e94a4456f337668c6bed97cdb19396cc52c12e85746d26b355eba9e336c9cd3aea30ced02e68e267a59d5a96086972b497060cb9da5a6b3ce584b32bd4665528dce9e30283cb33fce4178eade8f03eda09daebe7fb35c0c75b4178ced2c3228617ca894d4a8c15933a94ae02263f46ff3520f94aa38f7676cf1a8f4808eda9a0d28cbed2973407a5c2c888fdb3b8a07baefd3c68e05ad12f6625b93f5c466534854e1a6acd931011019341eb8874a1542233296f7523d7b8b1bc3b90e53409a10f1acf4bc46ad90a44e4ea59b7a0215c507c50e27a195e751541a022951ed8867562850a68675eb4977f880c983f7480b4833c8bb875fabf109a9118a9b25d0cc1146f11dbcb2745c330a7f85f3c329707a4d010bf99ba8e7763)))
(br 161
(br 218
(pk 8 33 0x70e8cbe2aaec4e2e7f87af1b5dfbe5df2ca9ce251e7ed829f465384a35f867118f744dbdb85d9e4e4aabf471576ca7b48dc84e2a70f4732f28d7c2ec47b469886aa3e13c99e32d99ec661770fc2cd2c192902f176a70388c23db9473f6cee405e58d2625a3e2cc2ec6e6311d6852dbb12bf3c9e52db4be912df37897856cc6229790fe47340bb6e14a29666f3560f16d46073d9b723e5f98c3fcc7436dcb334dd90a54b231db250f8928707dd31ae5cb316fc896f326612365)
(br 117
(pk 5 24 0x15ad697a9db30af2d795ec514bf55b4044f4bb21cd48bd4f4b2b7b091c3d)
(pk 9 27 0x488270bb6cf4bf557e8c5246ddb5548a585c8aae796d72391cbbb4caa77c106fb4c322532bbf4d3365fe050bc771dd24057fc89bb05d98e5b551482f49eb922dbf4cb922bf08dc848e7973ba49b814bed325f137ee684e35cb97e69b2bf4ffd217cb982968e2fb6cbfa7a0dbcd0a0bd132cc52070caa86e794f7e9b52cd3796153db780acf2e5f9d96519768fc8ec10ccca594bc535465777ef562de5cb21915a02f25f99522c105e1a3284e0bde76cd33b97e147a393b95e6a2510f8a5fac2698ea96d490a3e3091f4b669ca3fc6cd32ba615b356c7e573518aaa024b2bd4e2b73caf18e290b81b6e36b5cd3687c0e07984d438517c149642542fa4d49782948ca5f5bcd5b32bd2f2b6dc65171a1ed5e979af9f54aa6512c634eadade2bc69328084f0a314dce1e7b6e11db12c1416b52ecb1429af4f22899227e1aabe417166473cd4af149145ad70c94e35a40f5f82e67d54b49fd087559e6399eaaad916dc34d584b916babdc8788968651c526466052e29a2d2133a7112676e6dc6e599fe6b7b3690f5e05487db02f808f7fb843d81d2f7ea263f6b86b6ebe8e93a3)))
(pk 8 25 0x335842bf5a4e2921abd6d02b6eeeca789ba741dc2d36f37435c3156dffad79729adb670de136d11af52f3b851ba14680f5dad0c7dd4974d4a71669adb5b6c30602ede28329998ca6470f57a1a0f6296c6567b048aaa3b2236e757e01fcde2da4995fa1a96218359a5f994c6755e1d5bc43303312576c1abf36db41d2f36dec386c5db2fe871d34310f6cc27fa7eade19931b58191c1e1b6752d22af0e80de74b5698e91038eeda4c4b57d536c7baa9306053a6f6dd81c96578aaaf73dbd267383c437a051a7eafd674635ab4eada5ca21add6f0819e247014bd29b7c490af49605b0a5db72590b12bd6991124b70615070176c5b299b2e183f51a1b6ea22dbd82a61639766c8a535111af4d969318b6e9e2896bf7f91f)))))
(br 86
(br 111
(br 159
(pk 8 22 0x62a4daefb219329b7e18d993cb1cc0c1f2a8d494f639893218e62ade139c6bcc1ac2aa6ee986e1a7f19ba692d766f343fb70dd85df44dd3796decc9485f7e90d24c76b83e267ecd36ddd3651f6c724994c0cd349966d7d99568dc37d7278ca14aaf3c184c83e63b924cd3793be5658b0335cd34914927e62eaac99370c42215d695ac4967d335f06e7377b7e720bc12979574f7c3728910fcbe249fd3be31e64ef844aa2ad2fad03462d34c8291afd3bed31cd8af8f8cde4f2763f2b3a6095bd9eb33b66978a44f144c1fd8fb0b75c4f2cce4c5e4f3e66c8575a62749afce8349bf55c0dcff2af5c5f6b8446b95663e96ec9ac41ab5a62ad89aadcf8a2655a6c907242b370df9c2e62d687)
(br 104
(pk 6 23 0x7175a7a9bcd41609512bd55b362735126a4b799cb3dcd86e34ea66f33d833f9b263b6ea3a45d6d27b27a6b31f3a637c49ffb66d929e6be3531)
(br 103
(pk 8 25 0x2ccaf6a45dd96b8dcc7fcc6692b78af5bc22f33f8ac03f3dc23f1d0cc98610734e4948c7d0c6af6e32869fc9e37da36e34c463e2b690cbb27eed6a287ad73f41195a419f31b8c727a6dcf3936b1cca6496fd4bd06d750ed7ab5ce370de36eaf56932e71d4bc6e7f01d8fc8949323c50d6f2ca2626acc9258ead9e7438ea0cf3fd33d6dd229372a515e2bf6ab6b7926e4852c924b5bd78f89a97a4cdce995e831ba956fdca218695e0881c66ad99ef9393136e929341a955b74c9e31f9c5f48bb2691a25390750f68cdff123f8337f1ddafd2a5df5bc1a62296e51946284316a32c8bcfd8621ab489a2b7f0c96fcf47ed98948e3479470a957e1f31fda4b8b78d27857b73ce4466653b)
(pk 9 26 0x9338b79a9c9faca8092d5e2e8f1328634244641cd4862adfaaacba83291ddb1498e535113a97de601e866e91365ae66f74c55a9c7e27a0c7ed6f364cde60663966836bdd37ea02f31b93cd67f9cebd15e0afcf69b40e7c55ff621f38d1fa35c9ce196d750357ab119966322b39738226236abeb4fb913697af32bde4d4652b076117139b4ea4cfe898ab02d26b7bcd0cdc6babd665cc9668350f1d13c86e7687ccb4e8f07c6518bef12808690de484660c8226e83fb5bc1ae4cde6adccba6d781b4397dfa80ade722a2593d4cb9d5a03f9808b6c7ec9ebf4fd07418c9497589e822260a5e2b14c83a9cca6c9fcc713c5c74176d81c7e5315b99148c4af01dfc74698e5d79fb74c038de73e35a2f4ec989cbe7606468766b3adb03f7899469c98f974c74c9b55ec48335589cbee7db8721cc983e293ec9e13cece901d712d017c452ecc4c4049e4ea221869b81d9ac953b29ca8908a76e49b68ecff5183022d7488bb74ac1a370781c79173f8d0edb23f85bbead9b72bd5ae9a9db52c93013ca03ba0d4221b6b9163b7b796f1db130603f444b37db1b7011392b44412d71babd5ae990f6d43a5e6c89e1b95e6c9b7871203f4149f9e9))))
(br 119
(br 180
(pk 3 4 0x18fb1475c49b293)
(br 82
(pk 7 21 0x34edecf677067f064e89ee82c482c72e198e0398877131976e35334041e9ab6e2544cc7cbfc53086ebc072b4edb70a2181c4cedcfc365ecaf31c622edbd5101db8fce197294f568cd06c5e7)
(pk 9 27 0x1d247c9a7b242f8bbe0adb817f58a03e03efb6d31ccdfa40eaa1fd23a4d7a46aa955e1a57a593a9107daee76d9ed1e97bf5af74d550632309e78b32fd07c28fd5e9fa77eb60cad750ff5cae74ecc8cc2a5e0c6260afe420feb4e1b9d6641886b4aee72bcfe34d7c52fe877236c29fe02239aa0fec13f6af3ceed9e50e27a50457acce191bcb7930c832fb6790652f67963e278b7db90612949959ebd3faa2bcc27e660a6a99e6dca7ed060f15e2df12293487b22536ecaa0f479438c906f65e9999e4f19b5b95d450607bb20b63e6a6ddfe562f7368307cf2ea6900fa4cedb9fab407e4c337b0a5d4499fc198224f60d9b19844b890ffb03b9d5a89b27a7f81f2ae245b848b70a752b8cf5cf89ec322ac39e0f487bf66a487cb335117b21715ba906c7c5507b78eb2475db855a1da1f12b66d7614944caffb2d67ed829073357ac24205f3f60d0bea5edc0c470bcf3131c8bba96641c98ec852cd8921791175c0e41de9aa887f9b3ab285ccc2e6af239d256419ab35d9738a44f44c0bf62561db10665d24515af45c5b999f64f51abfa308dc53b)))
(br 84
(pk 0 0 0x0)
(br 141
(pk 7 24 0xd20f457abc3d31fed9e8a965d49a4e5e4fecf1fb59e4e9f7b7aa73c886b2324917518954f7e605691895e3b8a79ec8355cda55624ebc8aa9c322bf6e07024ff03e2903b5853ce66c1af8ed1391474bec567bcc19e646de5bdb7797416918b3d15907f6c48e85ed8cc8ebd)
(br 174
(pk 7 27 0x32db81ee774cc7db36cb8ccba3abd0aa963f0a1aa2c53f82f4816d34a335bcf25f8cc34ab17fd923af68761097b6af107558edb975c8966e069b2dba379776c757a4f36c1cc5b323f9757c16afaf584740e578fda555b72229)
(br 54
(pk 8 29 0x36c544eda61f0798e337e80795c845680c8a9d7d2f391f8c76db28d4639b8a40f52bf47e0f9b229e44bf53dccab4b297a49cf987ed513418689dfaaa629e7b47e27198a7afa0c5679dbde5013c8d4b245fd4aaf0bef629e981bc88bfb6aaa1fe6c2e981e3f149546989014c95a6b18b1555010ca2b0dfcaaa21c2b9ec229358bf013be57bcb996107c57f4fcc4f226dd2fc4dbe702bd2dbb62719b3c3462aa2bb7122be8ebd)
(pk 9 29 0x14aefb343714564c8b901db810fc4b1644913a2bd7432fd5e95a27852655469e4b6ed0dd045581f14b14c51a7844159babd4e67933cc82d37d70b47e54320bf8322188689da6db808c8eba26aadd31fe09796bb6e4314a870a348a9ac1715d3026ab2b73d2c32aa054c9ae21a21d2f2cd8ee9984cd926470d6fcf044522676f8912c4f6dd1e2ead99e15af34abc4b1a1bb58af809b7e82ad4bcaf6c26597f45bdb70b36e15c5912b6a864ad0a4cba784c4a3f985414340f966a1d5a626479cc52b41bc8a9cd92bd7dd36bf98a5a456c23afd5f9a402fcf4868cd2d131cfb608b3cd68356dbcdb15a5239b4d3b669913a219fbf57a15a86c72bea9ce143250e69c5e98db29fb74cb933c568dca790c8ade128ca21c37a74bd7c17a26fd74d84344eaad231769a8acd675538b9864466fdb8d66ce78a8149d01121f57b235fe8aec50f44eb7f902817689c4a7f9d4259109464d427d3887c0967b1f7ebb22a352b5fdb1d42ad23b6c26b259fe90f6dcfc2fafd1c2ad6d0e6d3f6aa45d941966c529b76af3a743cdad58fc8a475eb97b)))))))
(br 66
(br 141
(br 100
(pk 7 23 0x50fba6581f1cc8c447f74396231199687c0e6062790988d8e7d88669d99176f310d6fcd36706d78c7ad0a7118e830cab4b3322599a1e31fa6606072b48daf3888fbdb6f08ea832a6dd665889e1abbff64f41bc743118fd41fdee8fe2eef921d63cc8479609ff7891503bcb6ecc9819f6e1966ad6bc691166f)
(pk 9 32 0x3ec4665198152207ccac129b142df9168be320bd136d2bb1c2db92b7f4194cd5a15e40af22d3177d4e425779be8b118be8fbfacdb7883638c48e139f7b616cd1f7ccdb613c23e9c58a2e3ef9b347db7b5ee76ec8b9632827ba725bb2db35cecde17bd36c7d2d8d35cbe8f9e584b283337b6ecd6bd5a2373af4e56f05d20c7c23642b9c620bc561bf607629ecc0cb36ddaf09f5a71337ee8338c2d4b1d6f052ccd5978af8b6e66f16c4edd96f09e457c2fb1c156f6dccde2375314912d86c19acd92a2fb3d066519b1ddf31290e0f524e4cac7cb72d9b22b57f35e47f710fe5b1a6d950a9f79c2996ce5e13796d6de09e7cc1a8f866f30594c8fbc9cfeaf449fb1573dbc156b3286e64c0d5a71678adf11562ee8e70baf2b42d9976cadef8150985b606055f797c5af1a8d0b79e03d9bcd91a7ce33812db7eb3c5672475ea448f86919b66d857eba67dd996bcb791bd8b1364dd1a2b67a44e4fe16cc5e42db74376cb22cc1fd9220d7f5e867395bde4f666f36446e266b03156bdce320d16d662f5e77506b78ac84d96bc46c54889cffa687))
(br 161
(pk 8 28 0xcb2231cdcbf2e5bd23840bb11f7d4e91017f7d946c93daf7d2474485d9bcb210c5d8a8b99bd8916c2ef75a32edc27b2d43f4c7d16cd9e643345d54f52d2271d5b13d24f3af238d997b6e23392c8e384e6fad1c6dee645bd22c7364bf2a36705d31b6b320bb2df3791f614bcbf36429fa35522de31c6ea725fb615b7793888cb922d90c65c8e913f7ee699a53be8ad2dc895a2ed6645f2318fb7337a623fb4bf3195bb6160f462dbc1ba199bd4e0aad4bdb3974cd9696d1f896fd21b4864ad0dd94e25b01de4468e7e999aee4dbf4c7e0516f0be9452f05b047b23632fcb79d3a7248560b3db44d3f52d9abe0a85d82ed9b2e99836647e6bd0e089876e7b23e5fb536cbf23e3)
(br 74
(pk 3 4 0x1fb10e626c97ecf)
(br 111
(br 171
(pk 8 30 0x2338ab45b0188bb3fac4caf13861aa1ee679030d4bde4cad27f2edb36536fda1f46f628ab16b5c1765b44d0c1236713f6d7b9c5696c10edd6fc2834bd24ea7f44c46ad1766b95a5b492cade4257d2c70b6750d0c5fb438f0396666f26dfedc7ed788dcf961af1eadfd63194d316dba093449fbf4343f7ec93a7b6d7833ce18b37ab429d309bdaead73a6dfd385c0f9d33f30334a95faf13f9b72d886e3b99119661fadcbaad6893a6cded7b9d84caac6b0c4b94dae0c9585dd40b158b9094cb64bdceb7f64ad23ef85b7f0695a1446a085bc4817042eece907fdf9110c5b598d9529fc847ed7ac4e25918f91955ae762840cf15bd8e87)
(br 191
(pk 9 28 0x2eca1e38bed2cfe321766cba64f62a4de48838d9c488796f17326dc2896a53fbe2138e37c7daecd81e8f198bb1cb66dc0de7f63acc31d0f43ed781aa707d683f0a460cb2f9c711c5e58edd66f1e32d88c5f16d0115296055d05bcb6c8b959bc5d9c40bce21b0982ee9c6cb8e31f74dc8f0b8502af99bc32fed0d3b18c26c2cb48b15cc9662d8dc26f4dbf03d1ead3082b36db11826f7f478b8672419b7a957a2ccfc84fb2fb19b7bac704e197f687d7a635bc13785184e02a7a1e488d30a630d04a9d9bdce0f8cdb89b6db8b78434715f17159226a429fde4858a2d0c8fc1fdee130a3eb78e213782974d91a6123fb3ed845b633175e159fcc60ac56bf746250cc60aa737174e2d3b32313aec566cae6a2386ed9b666199566dd560595c9c5c6bfd908dc348e7f628cc5cd4c95296c0a8f819d71bdbd7a34c0a8faf4fc170ac60675f7687)
(pk 9 25 0x1ba130bfac5df44cc66177c8625a02351350f58bc90bc40913fa6235385f430a10d8eb1732505d37c4b25986975a1f38f36fc37053f964c0c7fe642dfe9c710f4c46076c9d30d77cd962a95a1f319242a022ec5974cd966f0049b8ce0a0f13c13796ddf0dad02f384248c04c6a77903fd88d5b0b615ce59337edc243b6ed2dd2dc69c4c30109bdcc96666f0b7d356b098167f31b81a8782b14231adbb66419259b17792584f6d21e9028d2d817fa0525de8c73f21fb019fd8592a752b81a87909c4c2fe631bf378920bc28d057b84666a09298226c8158da5f11bb151f029011449c4fdb6377c40e05dbb15a4d9ddb323be80b36db48f7c2fd9dfe06a1e549f6fef898c0a3738e636ed682ceb6483383ca950f17610dc55ba24eff93378effd8f116cddb240477cdc28ccc6d983714377fc48051bfdf7cb3569c48cfb31e9492495f405e48fb747efd05e63593f496899e22f5b2466356f4cfb1b98d0814c267ee24968898186769568679e87)))
(pk 9 36 0x1741468db569acba830b5a14b648761392b5fc5a5d296cc9f7227db89b6540bce48b64cd66f02a451f0290f6eca16d0614d51ed9ab4178ad131b8cc5fa565b09cb2b6d8e0bff60bdb323e48e6852e8af3c06ff7b6c5a52fa10ad2d9b2a1d965d74d969e83716cae1a66f44f6c2d8bb3651ef1c6a4b642c21aa1dcef1cd716d010a058f599fb1398abe6db50ac88cab33b717e9ea58bedb23da85b3fd2b0896666b929cf8c0cd06c56a5f6fedb975d960ed9b74e91470a1cd496140bb657f78f6cdb272148ed0b02c902dbd7a10ceffd94f29b666b2295c4e961976666a7a5f668b88fa3af485256f03fe88f9145f02b43853a8676d9455b040e56bbecd2fb133887c4a574796c8e92b7af68b482b5c9b25bbb2570f4b6143cbcd3568b5d979296c44617f6d2bd66c289dfa89bc65f2123adec6194bbf57e7eade4231128dc4f06bfeab5e137214ecdbcd484db1bc043302ff44b1336e88147a3a0973136c66339a71219bffd8ca3285edc7f5bd0105c5244173607dd15da4a6bd3773d4e2df09b752b19d060cd64b6d3f)))))
(br 206
(br 36
(br 141
(pk 9 26 0x5579a4955840e8fb7923f648b296f6bb6932dc9133052eaf4bc9851395c27d2898d25b7f15ccd84566916c139d7f0b248e89df12c8c5a6de3c938bf985b13af85f0ad25e864b60f237d52a8e8670397d74d209c1f1e6f4171bc5be5b6e5b03866be5e956230caac44c2ec84c9d24eaacd112fa10b6b78bed23213d96746a56f32378249cf25cbaabb6210edb3f9b2078ade7a40b0a5f3bf54ba5afa17479f42fb655c481ead35198599fd2e19ce1a26292bd5ac4b6e5981c560f81787dbce5e18de6dc906428cc0f36c1f02c4c2e6559ab42efba774057d48a89a9662ac2dc787f365f74ade3abd6e81f140b3830571bd6e332ee589ef3aaad3e9220e7f1560a0c83ec52fbb88319b1bdb764f432d788d2607ab407f3d562e92f9b6d48abd47c292aa4df55a65182af436891d1d04b72dfb0ce46f57665e91d13a26db07c7d0383c2ce4cb9bb1e1696e5588fd13f)
(br 111
(br 87
(pk 7 25 0x211974dc0ddf050b72f2e897090b6ee9b28cb93d0ee5b5b8197f057e88caf19c1d658992f4b3f49c192eb7926be0cf98b78881d195ea22f325b282b681d93dd218825e9c22de5ade76ffcc6e2acf3da27db0b8b6fb156198f0625bc509a7e2d55)
(pk 9 26 0xfd1d1a7caf4b632bf5541c6950bf5b60c70ade7717eac33b1526c63ca10bcaf2c626614b23c9673245b05b698f65869f43c6e2fe6551951fa939135624796cd344eefe860700b93eac5b552b8865c93b7bcd44660ffd5a0d4ab7a1e90631f7a6a41e72278c9845bc9e989638de5db7696cc96b78ac9a30934bdecb92b888bef7be2de7ed318dbb010ffcc8f7ea4c9c32de96c3f4fcaf7aaec627f79077e48cfebc92cfb3f3f9711f2b552ae90ae624e3c64e2e3ff31b7e2f5cbcda645e1192ff310dcbe2c513f5e78c6579276e88cfe161949dd90c8b9e607a0c322fd35bd7c2f85b48fc83d7b762614aa7e85498b5e61d19c2d599241c9618bab5f11ff7b660e2ae8fe6da12ac944cae2566ca91524b3fa3c9cd2db2a44acdb90e4b615fa16d7c07cb99bbd2abcd7477dc9d0e8b97c4e278dededd10c527fb40525a92dbc13702cb672aa07159dc8f85a3a3f84957a60732d55c9541eda21249fd66c23777f6dd9d25516c28d2072733194194bbd3043207dd91995cbe5c613b6f1caf715e61c30cef30a433f91))
(pk 9 25 0x6153dad29ff6d1e78eb31672258c986f8a8988769a57e77203fa0a6d2736d1f01f49af91eba2e9dc158c405dc2f06fd6258a275292fdb309dd2c7f5797c53e44adedfaf4b64045b4889db4bf23ec52f81edbe9869dbc20bb898b66377d24bf23e05bab31bbecdbb9157a175e8519e59d2b14bf2bd742e03e5bda107ba15892e9ddb45a5f91f6d8efe8c275b72231817b6d2a25900ffd88cee57b12ad15966636dfe81ede319a5fd6f421df192ccae2e8f22a22bd0b1a4bc8b27a5d624b71681d8a0a934b726e98db52219ea6a9ba912ccfce6f12f2e5b12f7756914d4ac4e3f64f42daf866cd3976fd8ccd36f9bede172fafc8f99ab798b449647e37804aef378f5890b89e4b12f6d5aa288b140e6d8497e47cbe3f1b65b1fc6f168645d85d47a4ce42cc647fc605d96d26c4a5f5407d962fcc85c2fdbf91f3)))
(br 141
(br 124
(pk 6 17 0x1a4942cbfe4a79e41633916d3f9e6532fc917f34aa7dad1235b9e696517ddf3ec192269937a1957ca9e692e4335d)
(pk 9 25 0x34c6faa9367bccae53159547a3334aa9f88fde89c0572577982c4f4944d067f3ed1c418fc83fb8dfba93198c9559e47349bb5a49850c94c4fc5ef8b6cad83138a566159a4662daac2471382cf8c1af4a9ba19d5da3a6ad29e437d89fba898ecee8502f2b3efc89c59bbf7a552cf6cdd0b30a395a727166c1b6fe95a7d80ffe867d90585e0c193f6d81789dd5e9bbb6de329f659c6f1a083e49eb8ab06659e0a8838b301f0396633fa7dd6af4fd2a7db7524157a2ed782d9eea1f8bc181eb351f1767c4ddcdb9c40be55a42cf490283ef31705adebe13924322321bec4ffd14dd93bb75256f127ed26db8c95ae766c5cee92317f0596f273eef483aacfb2ae378b7c6f15b3d1982d7c03e52715524fe213f6ee9acc0bdb0e2fedd77c15af2a9fcb257f26556a490d26dbe900a99290ffedaee9b4487fb750e578070bdf6dbd5099296dc8c6df4ed9b72790f12793ca6524adfb2a4c3fa432fade85f427557d3fbec4f47954643dd2155f709dcae5b87bae47166a6bd4186be9c147af4fc162ccb8cd5a61433083e1f952fc884ca9b5dbb569820b265baf4548677395d))
(br 111
(br 161
(pk 8 26 0x1b8b609f6857226505e2ed8446a7a0bb367dfc49b64cdb93c4cb93cebc4cf4ce2ad2cd0f237b6e4f4593124657ab55b499796e1fb6bf4a97649796c1fe6f16816c6ead3292f4379a1e7e3f224bbc9ea8f378b4b6fc7e96e3c6b81f9bd74aa2df6fc2712a4cc874b29b4b08860a07ccc43978660e24a87c6f1984925faf3dbf0afe06d77221aa411a4f1207dd92197f6847f2794b152e4192cb4d925b01f16da644d70ae4c0e532a51ebbe3)
(br 171
(pk 7 26 0x3e5b70305b5c590bcb320da65701fa1e5ca03e46f3f56b6d542d98e14b0640f8b7fa5535db45b2dea947a5e242fba0fd2259bec965055595bad7ade34cc42da4d65fcc67c75d265317f2dd6cd55facce0bdaf2aed308bd3277edeb102f41c90b75a6d765a977c1f189077a7d932d330fac5fc28963c566b78b38f3758d0886552641d1edb5d)
(pk 9 25 0x72d8fcd7cdb6b5c2fb6271fbfa265f926b97c5b0b1661782d9df48cc1671808ff557a308875637a3e690cee8e3df245876e38b1906754bc17a94965051302f44d0d7a809845bdb88ddf6e98c6f8909905ff659a4c5b50f70310c9906f0248dbbb74bc43831b85237f7cb3aa2305e5f7ea94784c2a59fa0f8d4fdba6d357a5b2bc777124c04abb31f724a240b4195ed991f38929b7dd202a92102b18dfc95437435e86faeba0a7a651326dfedc29fdae83218862d884d5a4c82ef6e7f0a0de21d0f10d52711ffee3785b1de44860bd1331b6eaf0b69307f9c2b2378c989c10ef9b9e2edffd897e32c8ab295e50f5c0ab32116f0a0b02e0af82f938579898157a2be16dcb9b7067ece2928082cb2f2431e4882ee8dd19db07e15854af2976c63f8ca9243897948d50d36a522ee48bbe1666ef54a5b1fd010385b91548d4af9e3aadb5d31)))
(br 201
(pk 8 24 0xf30efd32f9942c287f0b4b2bc8eaa591ff6c5885f8e6dc796c2dcbb36e728f865f1d8cbf02db7dd03805a66874bcf161318b6cb038dd06ad4bbfb08f8b853365d8cabe4731adedd2fe884bf2923756c80e6b6948a20a16fc7f32fcbe635e3e27b34fe05fdb74c4c3ef2b11b6fe0aa53b9d91e8bbb4d7f7c0b595531995c85d8b79792329fc8eaab78c4f34b496d31bed7cf2a1e520282cbb3d6fdd43)
(br 61
(pk 7 23 0x32973cf9bc6ee27238174a0511ffb4b12f69e71e3f0ba477223f9ed8770942c2a5dbc64713c8f8cbe6c602f357c39fb5f83d52bf47eaa634235239cd794325a942c1bdb4d32b964b6c237555103bc7491fbf9ae2e79afc883f7f210fc206f09be2925997e2314b6e278c5446e076243d0bba05bed1ea53fa49fbbaa301)
(br 51
(br 191
(pk 6 13 0x2e47c7e43d23a49cf99a96dd281684dbb78149e5bdfcf19e30b3fbed1e772fa58efb9dd)
(pk 9 29 0x4180bfb352fe072cc54b79fe0dc90685e67d9b8bf3f42de67f287dd0b9f9e6be2924d062ec5428ca6681589830b156dd2405ea6de194ad29a942f3d48b6f1cb2f8981a4de6398311966578dc540e0f8cabb8bcfb418b63d1f61691552f95c0bef81ff7de6e4b166d9455bb6258c8352fe8feb27982ede7d97c7a7da105de7a90d7a1fede65e96d940e41acc5795a40c632b82dfa916d87a2d9fdcea5b716f5b1b906a08e5652485e78bc6d85ed10617e3ea240a2975266bf85b66cf02adde6db85e4adf4ce6dce52f2bc6e5d3fbbe77d855b1bba6e2d7b563cdfa5d6f5e3ea1eef89c848fbc6dd3fb121e97d729f6f31fc831fd5e07c6ecb9a6a7122dc5d8e2545279c916fb736f6f788aa3f0af30bbf9f7b5225f91f3cd7c3fdd3cff4f3b7a9e49877725b1b81eb40565278ee0b0b85f3417a5e279cf98177a23f06fd212abf9fa2566d540e2b624846fba79bf6de17c2c7aea0585c16277e98fcc173b96c43ec48fdfa2756db522bd6db29228f9e63d02ee80b6e856dbc62756db48fa487ab7d28168472fe660587a5f238dc0b9130b9156073f8b692b79b637488ac5b5289c17485ea9457e2ff68b10b774b))
(pk 9 26 0x1a9391957a31ba98c990ad791f34b9fa4f210b6f30118e9eade4b16f2e4b53d52ed9d33b92c8e535bd7de31d4968f8e2cd7f086aa23495bc96db9763788612534bb6edb65718c1ffb36c339fcd25b9118c77f313d014190b4adea5258fb4b5bc4e42a5db12e9e9b722f191f3f8f4598e4f16da44be5bdac483a95436dcb312c6823cd2c7a866a5b4ac2e4a7da3af47fa5404b630edf8e91138ee4b3ccb68319602b7a957cf318a4453252f8bec489545944e14f3328e55eaab6d1582c78f32dfe8d74b0f48ebd48ab4eac48fd11932144a544e5f59947cf30ea97b683210ee5845a39471945bb4c31e91138adfaa505d202b28150de62d2147adec6167d9b7f3156aa02d2ffb72a2598aab40ebf1f6fe3f5bcb7d502e448501016c2617dbcfea0db7727f66c4a1e856240eda37dd)))))))
(br 141
(pk 9 28 0xae3329be8b78bb2132bd9a73545799774dd2a79d78dd92b17c5af279b71ff4c388be9298cd864471cf06891298fc66fa53d7ada5d5bceeddaacf6694823e7f66d553a48bb0b3c4f15716b10c557d23e23fa264d4e9219e795646b457c185163e994459e075f1f0ce974f66ade29679fc4f2bc7ebd175688688e256d0f0744c6604b5976afd8937869d0f784cfecf14921c937bc8a52785af2bcba1b5637943c8f9513c48edc0e936bc659bd70d666438ee9a432110c81abd66137b68e20e09ee2ef1bd892aae9ba5477e37aa8af936bda242ed5b1220f74a886b32e9bf2a91f66ab44d4796f19199dd254416d22a7299fd34956de4e1f6a84fe522be7d9ae50f8defa8f0c89ed12e9804fedac5d0a241e267c717832862e9bf3e252265668303637a4398f8dd4335b099bd8bd43c4f4195db1f1692e516790e34b7e070c76ee9bbe913095e6ac359eadf33ca457c2f9a3f99866d2f2db87a311a9335f5192722f9cae8fbb42f7a5b)
(br 161
(pk 8 23 0xcacf79445f11b923bb044b76bcaf3889e191ca878162ff9017226e2ce9ce524af2d8128fa228786ed58ba0f89bcc6cb13ce22eabc2d9515f89431e4371765b496bc4f3886fe6f1df53d2d8690c623f6795e27acc9c4a44bceacf6bc558bdf1a1e6d5d36a447af1c1c48f379c8c5255b44c91c20dea71ab43dbb04548eca65241795e5b1e4af137b5e2a2a64da4e263436dcb84fe984356a87c8a49c91c65cf203b74bd6f13c2dd1cd08fade728651632fa9cbf6d03e1a9226f65913371a7a7e4e2d78cb439b729381a644bda6dc992789c4caf9e45d5489634e4b73889d5e62f50f396bca93562938837cbdf46d2fd2fc70d65627a3d9b1fb2d9ec2aad22b225bcbf9a2fa9d245672aa6323f83e3)
(br 111
(pk 9 28 0x4ca1be29135607c2ad886fe27ac4af01e02499350f2035af2e0608657c97c5d04cdef2e9e892dda416bd039ab50f2d8d9a111f4cedc5d6dce3df125fddf13df6ea3fee8e256a9e6e23dc58c2db491fae6323e2514ea8fe7e3faf985f65c0bfd2b70112ef47fdd152bd6b98dfaea3442dbbf69c2b8d50f513b82c66536b834809b6d71a9693191fd089cc496ea1e3fc885e025b2379c41c196ddbc2715b1837ebd6ac4e2e1fd8fa379fc780edb31ae886b788e8501199fd22275f11f19a4c43755bc5b0394ea988a7b7871243b66ad6516cb1437f7ea031314a34fe25d38add72ccaf3fed294fe31086d5a5a9d25b72d8598d6dda6de12cc525b338be2b7897b79108fc275568bb50e57b6a9cfcc49c5f6da2ded96f0b7f6c6249c81aa7696f7f52069116cc5e85b70ea872eab9)
(pk 8 26 0xcd23f745b6d5e9dcefe7ba692fd1a7755a3325974d68f15b78feb7c894bb724432fd16db7a71f755fabf0c58c3354a83772d8fe25696eeb5af77c34e21cbf89dfa7512edaf46b86254b96d77d5b79db0be35e3a3e3942774b1fe9db318af54ea1e5b13daf1bbbe47c3bbeeb52ce21af25fcf06c785b77c2db3435df751291f808befb77ce48fc89b76f2fc7dbf543d0cb320e4cfd3731f44f744b194b7b71959ec61629))))))))))
(br 98
(br 166
(br 120
(br 121
(pk 7 26 0xca553315ac53e2eefb3c9203eed0a26fedaa734c41678ad8256a49194f35f9aee3bf9478fa4d3e51a53b91cfe96715551dca7cc2124a5bb94f397ebbe1a4769a23b9e6461acf66ac5455c04d565a4c4eb1539cb691d463303cae9f67bcc2cc625ab6a23959a2eaa756d576f3794b38a3ca3364ce420195448bb15b95252c0777518ebab238da5ca332bd2da98d5b55bd)
(pk 9 29 0x7733d2cb89d163a4265935af05971dccd262b09e983ae277f1dfdc3a544b5bb48d35113995d945b49ae153f9a7baab3f829252da694796958dfa07afe342ef286908ade9e5473f1f1bb5142ea0465e512a04431cb109984f55ad796e212b4afd7943578e1ebbe5992ad45a59e3f912601b2dfca25443e427a5bab62a6959e514b1a7221059bb018cc27b3e0a058163a4b6a1ea7c0bcf12c28cb097532c4f4c15b816e4cbd22dd3e67ae289bf3298964e6a23af21bf42cd0d0b7e8cde5167a2963f8fe4217ae3f8a4349692736915158cc7a59c4f4b72b5c918e4137b549359c9337602f7657e5d9de33de884f4b70df8f4a35b5417bcbe618dfa14967f21493ba4caa2b56bbe5bf6a49fc10d13b498d7a4705bf4e516b1a21fc9754c6a52395d1619c4eb15b85c2a0baa2abb89d25d48ead797cc1e1d40901fbb7777d5d98eaa2c6657589c89c1c03fcaff17a74d2af4601115b37ed454496f45b954e10f4b026517f28babc87a072a85659fef2e28cd0d3fa4af5fb4610c93a233baaed))
(br 72
(br 121
(pk 9 28 0x39668ea76ff5ead39a11d1dd72ac648fa34a7996178d7348f0b17238fa30e2ab75e2300cec9759c776c1d85285dc463bebb5ead3ed6e570442a75a43567dd924c1770d05ed7f1876dec6131ddcde9965eb9ef892fa3977fd3b23b34c56bd6d5f041c53986a9d24461e9a62b8ade9ab6b76007bb3db146995aa5ea8bb874ee560b0eb2f6c5ebe9af731c998062b1041666ba94f0037d3a537bdb362e5ee9151aedeb8febf6f0be2e0b6d6baaa498a5475b76f32ab48e439e5bdbb15b04f62a47550a5dfcc5715c3a4639d0315f346ab67735dc9a6ef91493fa7567af7ca21034e641da924af53c79c94dec3c8e93db7a794cb7959e8f5183ab7763be08b77b2decf0d0448f449330839ccca03ac92f208e78780eebae2e08fca8f2151d234c848afd48bddf6786847e55e96441159d3c729d5cb2be212fb685877f0de3b2dbb06f104f65923e9ca866ad51a3d963a2ea2d24795c54b)
(br 115
(pk 8 23 0x8b2e5b96fc4f34bfce54a0d22bbec3c2f16a5573ec7a936285ef46947f7cfe6a517c59b74a20b05f40af6215675286bef8c3345af4af4678daea523b6b76a381294bd4597cf1dfddb5d16bd7722c66770d6794b4692591057c5716749a6ad5185f760dc3e0d720dcd3c3493136e7a3315ddc7f175f22bbe8b5e9d28db62ffa77c78dd3c46fb56df423c3c3b2468ccbe2fc59cc1be5b4310a39e7846ee96051a97f343d6d569b714c3d2cfa044236be338196707db206819165fa1e29f5f2c6becf463dc7866076bb6cefbbf3)
(br 105
(pk 6 23 0x519259ed5b7a04ee8de5f458dd87bf40f6a957dc1bf7b9cc8441b7e7a5bd7c75373aad06757b2c57d669ae652fb0f62b059fe66b97d87b15fa4660858aeb7b3d557a3a562beed1e7b)
(br 88
(pk 8 29 0x7a04396f31198e6eebd35fe65be946e3f41f6d85149d58284424c1f1a76ad3993b9ce4bdf0faed962b104037914a955d243b05bd19815dc27aa36d9707796a514a4d7aefab5e608ab62b25a81e97d0eb042dd96ec34ace73cb10540ccb0ad48ac117d5282d45bb2fb72bb2ea3bf8e02be8faea334092c7d679d2dc03aa2a7b00a96fa2a3e82207d4a7f96e0e14e1e7b1f5ccea0f4e9b754ddb2c2d260cead8ec4b7d9819563983806208dd26f23efea88ac162a6a26a8e6ee7bb780f87dd93f4cda86fc3466d22ef1d55b95d5ab45427a4b5eb766aa36a4b747)
(br 111
(pk 8 26 0x336fd60841ab24e6cd82f77d161a28e1f31d94bfd6a3f9e7fb1e3ab90fed4cf43d77de6a5a2932b0adfaf35722de66a5c332bdbc7fa75e86aaa47f27f158bade76811fd4a576918fbec4113caf568c52c47a5de8b9e4ec750f688d42ebe3e7604cc7d40cb7f73a12c3bfd609aaa9778d25262b71f288f3a232c59fde76cfdb13b7f87a4924b9579928b8faf4bd8128dbc314b0a551d24f042e142fe63335e4115874ec93c55f0857a07cdb04a2562e1d3b3c6961dfd306def377)
(pk 8 33 0x42a50e972f8cf6d1fbb17c8b7f10456aafd52b3c5ff30f46a84b73760ec3d02b3bb86904e3c033b9fef72dc0ea340beede71f0295de08ee85d4aeb3b04d4752b1dd6fc4d0d1a65295bf997eec22fea4a5a333cfe6615846ff1e304dfaa97db3c7478ab04e843f7fa2a445bbaa853b16745edf9adf44550545d10f466f753a3cd452f23a209fe71f5bf140f5a4fec22b5bc2f16f76a76ca274662942af17b15f6ad3a8a4d48476f361e0b171e452ddec5681715fa629dd100c3a8a7b59cf71a0ed89a697a49ece390995e20b5ea7a55bdc81d50b3d608587a3347bf54ecf050ed886646ef95ccbd23b28910efecda958788251aa1e8fe76fd6a4748f33772fed987cc3a8a73e3258115515b3c5a0b79b76775bd4a155f40a8d878ccb77e92d1d7a93))))))
(br 60
(br 117
(pk 8 27 0x15e94810b613e882c7fb2999caf4295a0b61399a91d7a235286746b63cbe787c0b54e472b3627a257479a9fef723bcb82798f4f3ef833cf53b491d7a27b104e154f28fe868a35ac113bbe47539abcd0817e452994e5e387a18bbaf5faa705bbf9e188d7a7d1e78ab55b33cd0f4d70b34f7c6513cea2694f797cc019ee04ad59d6e16dc956f428e7dc0be434b8141733f3795e90c599a59c2da584d5e5df0d3a39eb2a8931496ecf4f62bea9cd4f14f26836ce759a2ad99d5b3fc3d799dcf358bdcee55a20b0d4593cf3470ebcd7ede1942a7de516fd11bac3a8457b904fa502b296e21c5e478a704ab16471ed4f6f02d6ff205f28ca0eeb2dee45b312de798b32f9999)
(br 115
(pk 8 30 0x1ae5ff3337565494672bddfaa547bbe67fd8eb4abbc815c94a34ad8f4816b8bbf85ebb0bc95e88a7f2055be6ee171ddfe2c198ff16cf8f6a24b7e3aa51b89ed73aed846815ea4917e68e3ec7466febd799f646d76a14dfe61abe1d6a549c876f5ae233ba586dbf8179d923f91ac41a573134c4e697996fc34d3ad915df4f846ada4b3d18a5955de91e9f5549722b44f55039c914cdf69fcd3ec96ee79fe8feeacfeb)
(br 112
(pk 8 25 0x7982cb7e88c2c03c28bbf59eec86bc908ec85d282dbabfbcc71ff745d507a0e3d88c84761eb2ce582d2fd8fcd8cd1eb4f6b8060765882f26ad487a0ad50b0b5af827903997cca3ee1ad53b7ebb827dede26acd806479dace7f34c4f104b36588c6f16aa07b78770acf7e82d6f450665c3484168b0cdfc7697aaba0ba798fbcadebe3f8fd42b79fcf6662ef3038ed1c37229259a27b5e276956b09f6ad2b572c78ee5c356f6bbff591e7dab555af28247d9cf6cd2c4ccbf834ecb7b996f3c3771dc90ed14333fa2df1eabe4eb182725dae2d45b2d9e8cc4f2cc6eeb3adbc73554f28f8cb119944a27faae3c2f6f22d29d)
(pk 9 30 0x56c416a56f19a8c427f475e8ffeeef8ff4eda1a6d52e79e7cca22a14a5058fe8eefa4af4333299b17757bbc91da90bc5a0474cd8f10f994466962385e209453e107cc14fe732bcf111c2f9900baf440796a3d022082f05dc0ae48f398709bccb20b4512f6868ecb666854bf976a33ca93877f35eb68ed443414d7f4352dc628b24a58bf02f3144036a4a79fd10eee33931d74f044533b2dd3c036e53ab520bce5dcb868ec8e5b6daa67810f3a07576d71041ee6cfe5f1882d965b8adbc2a8e65171fea8be1bf3a2a4718de8aafe762adbdcb4909e23753a5e89ac44f2bc462dfafbb2fe6994f2bbbefd679c8842c979d893678cdcc96f0c664e6de3f8fe3a163bcd037a4ce4821bf3076b2d1e5ba4c0195199003920e259047573af0fe036097cb71aebaa9cd2660951c906b5dc35aa2a47258d096ee2da3d85248a7b05e1ed2dae2d90a4abb2f87bb4932a6dad59d555bf3eb))))
(br 84
(br 117
(pk 7 23 0x1f46fc69d9eab6598dde38be84d51e7bb789ead3282bcaf2cf1f405815501fee663ef961f0cd089c33eb205ecad629a9d4ca07e0bc7e6050cedf7a5bce43694aa37e557547ac48ef71d0b2a866bea67391d7ac4e3a9d2f7f43433f3217bd1)
(br 121
(pk 8 25 0x154b0eb5df5247dc11f5fc575f1397a3d668ac5b1d6a896165e8d7575ebe8ae9619d50f76d33bf540d2f18b35a91387aaa04394d479d45b576ad94121492ff997a8e6d5eb34e4fe1c953b553a872874d496dfcf1a583d15ed24be925b75c737ab1426d3b2c7ce6de31f25af8da3b0701f424b3690e796ead1d13cf3aa663b27655755ebc758d177096ae60bfaa9f540c4bfd576cf51a48b73be512caed9b138ade5259ec1c4f36e0b48aaab5)
(br 82
(pk 0 0 0x0)
(br 81
(pk 6 23 0x3eaf91cea9f2d99b2d2cd6f7642d83b0f7701f822bb95e940cac4e039f81e8396f545737ea30440b5d8fa75637e39abe1bdd82cf78e333a0278a3b)
(br 74
(pk 5 15 0x1fc1496bd79a37aabdda70f6d490f7ca6a3b)
(br 53
(pk 8 28 0x626fd02273fc8ec17b8cd9acf056d67aec9ae16c2dbaa37987c1e3f6d1996621cf0f12df417b8595a0ec3ddc16c0f7bbf5dd5589d5582da330447a3b0afcccd9df143ebbc78d68da4d2d73faab2fac5d95291c3d628d07d77d761f67966c147ac46a112f9cb4c90757d18bab16b5207d4a6acf59e33693a275515de8d47d775b8bf5d83ab4257a7c4113d9ebf48ef71aefbe9df4b19b0fb14ee0a276b94ba47d3b67897e6cd57)
(br 87
(pk 5 15 0x6bbccb3569c7d8296978279fe8cc626bf9555b480f54fe6b88796f3a2b95be8b60b)
(br 141
(pk 6 21 0xd7b79948efa77bd59bb81d5d96ecce7fbb24513a5ed21e91e48fa66f31ffc97a158acd39)
(pk 9 30 0x8e1c92cf73a29f05b57d5cc11daac37fd919897e63055dd93f46f7d04d37398fb4e9f19b0bcb3d679154a7214a5cd04457aec6b85b2f89e0f1985b360e3e6fd40cc7c63ebe332d8f8e7904b36be040b679d1f96eee1dd21c82f211996c35a582da08adf5400fc17d13d9e475f7f9ee4b2cd87d9e0be4b3c4b6fd0b77691955be62fed33ea85b33296bb0444e3d30411c50aefa029e7b55c3377529fd7d827218d8f944b6b8be773cd2c8eaeaa72651d7ea944bcf349ddfc0a1678e2ba58b54a57aab2cd9efd5505abb798d0e97d4aef8b4e38ddd931c6620a1c3c66f567f81e1e7e5311b806088ae966be7a2b9e50797cb3fa082bf8a3b95834feda3350305c3cd73f557d0fbae043aab3fc3d2152add5d8b60e3ec78310846a5ab6b7bb2b4f6a5a5e4141bf3bfa1df2be9e57f8ac4eaa071d5e50d5f1f47a1899abb16ef4fdda20b1562b791de55566cfe5b98f8e411d760b4bb233057d38fabb2f73381e3af99e18f47dad8412d9ff247c508dc8eb7b359ef33f82bdd820b6296e3cd5c4b0b4287af21a2bbff954a0b5e876de1d019e592beaa043abba3)))))))))
(br 66
(br 117
(pk 8 18 0x13e114deb36c9a055f2df8218f90599a534b97acdf283516db795d6fb7eb0484179e0cc2a99d1f5a1f85cb3dbde55358bc5b104a67adf3317a38f2a9a057d7d816b416e41a0da53ecbf6f5eb042e163ef996f5b99ab7d8af4859ff66dbf7985d94664cd727e7b8b9639e0b23bcb166dbcc0bb78b96f5f794cde517337977c35a42e1673459a9091cb63cbe645d29c93e0ad2fd799091f342e5b759b76f0b85af42267af48e66edef2438a3a9f5e6b7b7298a66569cde8fa8605e214f4fb5e140b162fdbc8e16fccbdc5017cafa2c42d695a841897f22f9aefab737)
(br 76
(pk 5 12 0x1a466bebd65b490a8a8194eeafa2f96c8a3b)
(br 62
(pk 5 10 0x3db0457e52f85e889c3f795a9e5d73cccc0f)
(br 112
(pk 8 20 0x5c4f730c1423ed1078ac21f37e3a93915e504f90ed59602c8e7dd4bcacb764c7c03c5bb2b7bca63f21e113acc17d5282c0a5b35d70c1a20f794d4fde22ba949259bf43c50b989e4585105e6fa52a282799dbde55343ed09beade796ce46c10a2d9a9fc5342f7941635df48e663c6956f0ab533996030266564ce9c27f11c7c5e23bb22752829ab5265459d5ec7bc871af2ccab1f406eb05bbe4524a39179e45f9433f3ad1f40b1675351190bc8cb3313e4fd88b2b42bcbf647058148ef292ef915e54e1349bdf113cb6f35bcb449428b3dbaca216794b67da3ade45089b8170da20b0098463d6f53bcaa314643c5bd778884d1c8a2088ca2a6b9)
(pk 8 27 0xa210abbfadef34932882f2bd3f0339f9aab59b6288268296f185e43cbefa3eed6785ff43f17a5f3f3e3878ab6581e2b9753403ebe6e03e3f921fb98727edad4b49c7d90e1e8b5efca6d057310d4fa43cb9c9fde6f1a490be8fb7d3f59cf60308e7f6d7957cdb7aa2561a0ed658f2b362b59c663e80d7cf63f35571f74a4826794d403270f10398a6efbae22c5d7d8ad72d9e51ef6b48037d156510735492de1ad56961d838c6f4927b4203eb896c52d82c4b5feb16f1bf5b5cf1033d756b50722a882ebd5703b5f144e470ea45138ad8219d9e079b94d65f94f281e6bf58266d35fcaf675d9cd765b987bf2c59d65b1f63c1611)))))
(br 216
(pk 9 32 0x3bbebecb8e8f3635355b013aac04dfc4e4b12cac67ebf04d467443bd19239099c32b1c09f4f0bbd96e3e80997608cc85dec1e19ed3f1082e923a573d89c13609f92c16470f4566bd6fd005d17d3f03de6cdc3c1170f56cc67e2e2bf28a845e08e86bcd464b170add11d4257eb79528ade51f428fbee3dadc54fc33cbbacc1f33f1982d8d5b21e088f21378ac75f6cf529272d87916665672cecb0af31701e66b7bca61ef67e21295e5055bca2c3d676167a7dd2cb1d50d891c6904e482f63b94a242c603cd4bdade8b228f744cc2c41ef6ead460b512704ce1ec5c16a24e7d0f643c5bde52393887da93e96f4382111a95102c5c8e4e1165b267150266fc5356715a43a95bde5089c72cc08ebca38a9f72398c17d7bf8ce56f63fb628b18d2fa75e54fc08534fdee291559c0ecb7d8c0c55cc7db78358c07d68ae7715353184ce2b09ad781ec5816d046f431e05e5759ec09b6c0e10a4b4a5f4a5784ef63b2392d7aeb0882ef2c08ceda5b)
(pk 8 30 0xeb3e8b7c692e6f2bc330789ce61e8b85e88ee9fdb0cef29d63bb2bdc961ed67aacc7c5a74b3cf9c94f768f6f3631ccc0ca5f645f94fc5b2dc036fdf4c66ad8e46409240ac6b3730fdb73e11f9418bcac748bcb271cc65784f6f1fa2c37ecdb3995792f44c5271ca7b347d6398c34c7db4fbf29cd67231f502fb19fe22f46292b179be89c6af6ce6daf2ebcd79b566c4e59675df1d8ad440e3f5bd6779ebdf45a2ceff5a3bcf8fb162719b7dc50f2767f528229f59f5e2eb7ed95a962b54585df7c4b2c77e85d9c714fd8d7bed3e71c8cc7668ba956779f9437845934fc1bde691795b44e6591d87a2b350458adaf6148d5fc544f6b7bca149fab49656ac8fab73e23322de0337e6bf991abc3d0995a2063b945f55b7957a4b3ca4b9fc52dff673eb16d4d)))))))
(br 174
(br 141
(pk 8 27 0xfd7718bc8ac75aa4778914bfb66a092dc7466c53fc46b7af5021476dfcd47f8f5eade0ac705d477a07609fd6f15849f7079fcaf3dc8e3ca31f8822e3a236b2f45c297a693a2ac4653810fd7acde1d03a8c07db11a818b47fae1baf85c426d76a533dd7c278d40b4bfc51a13c5ae5faafa026054657204be75bb3917dffb42b857949679c9fca6c1613587f7fb2c1129a04123723f8c4e040a153be86defb9d691ad5513dd9917c6ed0d5044db532dc66bd1d3562b6a05664b60750b6a8cd5f47e3fab8fa8e2b87d43d3b62b1f4bb343ee91723de88ee40790d52aaf8b1552fbc57a6510b949350cd8ea747bb8fe925beb)
(br 121
(br 206
(pk 7 22 0x47bf9c98ac5dc422d91e137ed9a8ee97f1189e1489e6e16c6e72ee20c92b9a6f443cf062aafe1630a144fbe048b7facd14748bebdaa03ddc8a6a8fb79fac624bca5b2111b14be53cc6492fbf824faef95c512dbbaf6025bce49642bf)
(pk 9 26 0x3697ca9515e875d421e90774c4c625f2fecc837f4d285b66a77205944bcf2cc8ca3fc95e909bf03c6b2300f937a64b7aa18b4994dc472df54960b77ca758e91fd94ab6657a5f12d09b5664bf61212ba3db6e68c9231808d489a8d848e357a4b28f481a7f2646efa5f6d65133b647b9553b83821b9b7a9c858caabd3bb7618a26d751299ab6d5a434b2d807a9db46bbe3e86c04557f03dd4818f1f8cc90cdd9d487db7539abbe627d772a92c8f461aa5955dc2ca269ab99e437a40437f59a05e1ae68db78b17f6785b93e533cee4716c93e52492437689c1671dfdfa3c7492da584f1ff2555a82dbfd6f356578a59a5f6dd0c34c692562ff4f1309622f96494f629f45bec75c84c52ef82d9a25a15ee914f6f2fb18925307bf474eebd21301fb4c6aac22bd5258bfb3c19bf856ee847759905b3cfe7b7e9fe426b3c3ad06f31c08dde5c43834c6427f83e2bdb4eac24254d181b636772f1))
(br 120
(pk 5 20 0x6b85233886a027f656d61f629ec52bd5895cdbe54913a9c96329d)
(br 109
(pk 7 25 0x48342b9e5a777d4a5490ade3a34991991996f7566e2bc04c42bbfde4f106f66737e66f7b9329271c6e4f34d1763fcc7b382b77dff6647bedd19b6520c42604794c69c2947543133dbd34de51058289acec6409ffb5f4dbdd8b645)
(br 171
(pk 8 27 0x23c4717687c35494d65ac4d7b393271cd757ed824470b3d1104b7b6425b95ca609638e897243c55f465195f8a692acd7f292ede5498124ed1e2f655070eaab15b6cc82fe5bd3ca2bf08963c32cf1e26921ce3bc5b7b11a4c83b6f38ab59b15bca927fda1041bb4d0f8342ede2774342105b40f51d51670628796f36214381e1316dccad9aa9b7255aef9096f20b1df42656778b6ee640f9c75686221f2f28eaa85f3d0cfdb78825782ef1104af6bc099bd8c2bc241543ce3822bf59e6538e26f0ab3b769763eed63b34abb66323)
(pk 9 28 0x426332cdb7359c412a83c158e6ef5c10f6c416381179bb66f6d5992ab5834d2de54e6a6378814858e1dd2ef44106cbb2182b69a952bd599789a61facec71059465acec7232b502cde4798f1bc6b19846a6576db49581ad27f2bd13118d3024cd890e3db4e8dc81aa1d2bb6d16899e2473ba9c343aaa43a262fb88503e443fa55b78c70a1d4b12ef4e3e0709024634097295e471b88259497935bdf2831004c1cc44614665a1f1047540c12d671c3ac720768626e2d35d77d0c7a242456d4098c5653352d84b0a24af56705d88d5654e1a0da2f266e020cdfd944102d44ad4a0dfd0c4343fbd7ba58976f0c47e351a53259a620bf50b497a5ed8bf58c794bd33316b8ae05f44e18ea93196dfe0fe621562d1fc268a04499c82550888727a57016d293b7ae5107bf41be50c4e89214137afaddd18d2bd02dbcd66a050d2a55c658b7ebe8faee63063eba95e4c66be91842a4a94d74b2646eb7debf5f4fd6da8bb878bec4d8a6d98e2cdba302f96c418ef4d6d23592d98556b3516b7b6d9e7f236ecf62d97))))))
(br 190
(br 78
(br 86
(pk 6 17 0x12dca2c4e3b003f2f591c35088397a55b0f628fd1303c2959db72189d82c51d228cf6c16daf7)
(br 117
(pk 6 16 0x759c9f475a2cca773ecf88de7ccdda8c0af54aa2bdb7a2d5acd38964bda779756f19945de53d9d)
(br 76
(pk 6 18 0x117d78c31eb1516c76759e8ac0f5105b6bcc249cbcd9421eef914b63b7b9f5dcb3a985b7962c3b24e8ad2da90f54e97e905b3516daad91d4a07bcbcf0f)
(br 36
(pk 8 23 0x3f1cd8e27795b5bb16c1faf59eb68d03ca966bccfe093ef589f39798afad7aee6df73dce4e67ac8c1ff58e8b6f6bd0d794fe7115825e22ad826ac7e8b3491a89f5ee4fbd96e5c4f91859a5b6f2ad199f4db6ed8e2d9d9b62cb6cf2f9a2db4773e0b24df4f7629fde69f6d82db58e7956e16ddc1234cf91d99035e511c051bcf60b29715b4b31e51d00d962e3f158d05a2de63c58af700f6ca93cb7ada96314fab115bca96a50e822cb1596e6ad8566dad788d1332952cd7eb92f4ef0f)
(pk 9 30 0x75a5ee34463336f017b2a59a199fb15e6a3879e6ee1e52fb62a7762f53d1ab2332ab4c3ec48693079e51181df2bc4b72e6a7992c7b24a26d81ef7fa61e15a5a89a9dccdf18f3e6a9476d2881d61e964705e8b6d6bde5e5e060900c68b9cca97ba4df40b7e60fdd80ed2dd8b927ca6539b69dc545ba51f6de013476c2c3a609e516387a7cd4863a34cbc0ca94930f8de96406b60b28bbb68032d89f2a54412923ada962a0b3bb928a48eeed9a1f41f6feb1eecd4bc031dd2518dedda8bc8deb352ade0bc5b09c46d26d9cd166bca95eec3c168b794f1be9e6b3079d6e6c701c89ad5b6ed98c5af3a597ee1efa6503a8952b7b6837ac5407bb8a9734598a5bbd24ade096131c16f1b6cc3c8c54eeddbcd44c5722d9d8530d3a9964ade3f3b92434974480ebd162d16345c916d2fa3c7682ca7a46fe23bdc3afa07bca935e8256f3f8edb53e6bc1b6272549c5e621cf8f78269639cc84b567712676379cc545b62f36ce4934e89bc34998ebd30cf90c16091d807a99cc163b1d04c6f6296e0ff623fbda48e826bd6090c3a123fadf9a3dc982cdbc52379d8d01e55b407bb8db71f05b2c76da773efb811528ecf6da77794b6f111d99)))))
(br 120
(pk 6 18 0xfe1ad556a028b2291cc672a762897e5f31ad2aa2a6332896e56f668a6e293e74777f46f0483abb83de5cb3ccfe7231159946680a8ade471560d1f582339cb318583b820b3bed)
(br 84
(br 124
(pk 5 17 0x167bb2ff5b05e529b683ce1822ec9d6154b9f011a7815e9b4ed1bcf2c60b)
(br 62
(pk 8 24 0x3cbe5631b824a62a3cab7cfd5356ecb7c915863b78a8ade4e8c3fcfdc033ad5255f18e69407aabf8930272ee5540be8519f691d41ecdf31d0edbc54a9289f56faa18fce0480d2881eb7fd7125dde4ecddd18f2f99aa956f3fbc665518ecee7d8b0dc55f292f7258faa975f9b0f13e4356f03404126545a0555e62a631a79f567b8abc994c67407a05fc0712c6692757b9fd6f75e0aad18b7f5eeceb3b5f)
(pk 8 33 0x2fa5a020fe52a59ab78af163f6b96f333adcd245725bf994c56bb9528f292cfeb79cab9cdafeebd1d82ceb51ade651d82da9e5770b7f8cfea060f68c69a8ec660ecf44f399ef16ae03d564fa98b7af9cbcd8e3f4935ef4070946f0aebf879fa3f7701e8be96f07bdbaeaec8e651a4b199dd3eeca955a80ebb367f49238ede33b8ad5d92fdc3d8ec1f76aac16a251de94612534589f09e7020d3a0ee8d6f52bf50161e71f239fd9b79b681ed700fd7404755d444e1d3f3aded5d9e5531e5d75eba0a4a37abb04a04771417a4d71dd03d6bd5bc0f4594c7f5f27daea26afb540f6c58254aaa25f2b9ee2fe1ecd35fca088c3f818d6ec7da26a7f1dcecd700cd413d6c5e00eb4b16d1ba4aaaf68c1c0f1537e2abea897dbb381f95e434ca32c054aad63)))
(br 117
(pk 4 10 0x6dfcede2e077919be580ab4ca72a5)
(br 46
(pk 6 20 0x75858aade271723af4b3d52f8b68ab43b1dfad6e3f41cb753539012d91d9b6dc84c86aa967517cb89e2d336031d82e7c23bbc0880d15efb80fe53af6896eba3)
(pk 9 35 0x35bd1d688fb55e5163ef99e563bc753903ae40e29eca74098ebe459f5dc452f5f6378a8a7f3db0098d503305a9dca77279d166b5dd5838e587fe86a354f4a32a5d87d92f318b35622e455108c6bac7dd70591ceebd152bf87a0456025381af3cb7db785f436dbcaf1de1bade346f18e46d75391cf6077f29da475634e527dc6e3ad1609e54536dd654a7471d7729d6d43706f96f43dd17af436dcd5d6794977a2aa060b2a58b843adf5aaf4a95bdb95e54597ead19aec519b492d257a6515a2d551bce502553a533b88c2fa5bf4faa5c3c167bda79868413cc6689ab6aa9672aee8d7a2e494717ff46b01298a8a6bba8875bdc034b9fdb0e8bf928cf12dd450279af91def6f00fb6dacaa50cd44625f156d8c76a4b4045f652dceefe515185eec16e1e8161e575bdb6240d9a61ffaeb30fa76ec247e0b5551199dde6513eb5dfc0f967b6d20714c3e8199663b92f8aab53e0e97d6f74179aab50378deedb9ee5fdb66b76127233003bd03b4b6d9bd6751517e8b14db451f5a91e8c36fe4feb79c702607143e7b503138fc558baef72f9c91c1b453eb72f4ef167640544d4db353b87ad2bd0d28ac781a594734754a40bf82c765b))))))
(br 206
(br 70
(br 111
(pk 8 18 0x248fe626505798626523490be629019940b8ab38176e786e257655eaca6af4b10af343093482a58147f75d108dafe6bdb78049c3081b14291b90770867c3dfa38b2bcc466e598fc695e9dddf924b79f588675aa35633942758c40906fd5a89d50d03e621534434b14d72411cce72509ce027ff20491bcd5b328aa2704f32d3934bdda9e37b853175e0df1e007ee36c257a3a2fa45bf0786a84563f7f8b41461edb80c0f8ab14dffae6db5f1554ec79732064b6c5af33c40521af5cdaf30f292df6779a8ce424279ccf13de3cb7dba64db36c038f119b744096a2d1c884cc41169a9f8ee75b1de9a4ac92722331899f194c28ff3fa023f16a49e25347fa998c7fb5f28d27898caea6f36dc4124ce19f5cd780f7311ace208ddab3ca63c55507)
(pk 8 27 0xeb099816300cbd29e1e8b1b8415ea2872c65c5361e8b1b94d3fc1cb7b511ec68ba27594de60196c09a323dd616039fea50ab9944dc2ad45b6931bcab7ed94a31f94963a7751a047fae22e3c157a2d9b612766b24e7252d62cd7923cb8abdc8f8b0b918e846c625858ee84922ed740bcaf711bf896ebb788694f2adf7a1516cdbf37b8baf54b4418c8d240e65154bd47cc652d853ac78a598de572076de727f877df6cec6abda3dd8dda9a6b96c3d171d75bf546f703bca8b5e846c63faa34bfc545b6ba94144675b1a05e53bb0fc53f44beaf99e34b7947465eb3adfec53ce8cd772bf))
(br 86
(pk 8 26 0x79410f7dbd66adedd9d0eaf4bdd255377a7cbd6071e5bdb3884ac7d0b2a908ebda78df48a3f3a795fe7962641066b79daecf2c5841608bba7825bbf70e4eafcaaf29f75c3a3f7591c3be55b9e53ebac79f950145e9573acddf941e55a25101feb13daf8a36abbc9c9e59214f31b941216cc5c8e4b3faf56f02d69e6fadba4994163b75aaaf8c5eb1bbeb78e9f1d051daf8a5470b15bf47e5429027dcaabe104edd67503e27a7d62d27204ebb04c53ebad3e7503e04d292e894514b79533d463c0fdb)
(br 154
(pk 7 20 0x2d9f4c6e43bdf28b9965168099433de2c62db6b6de5db8f16deec739a67e2f04f02d7825d640a59180e797cc314bad33ccafe0c5f5e62db6c632eddf902c0b31adfbf4b940e3098ab5faf37d1ffaddf1695a4631af5df11b3463776db93df6a13ca9f3ee1e05151f58d21e430269300c0e046a2fbe3535a5bb61ef28b6b7)
(pk 9 26 0x62ead63609ccbd3c6bdeb8174f64ce2b6d9af2670f01fbc58b1bd24e22ad40d5a4b2c8acb76dcfa1817162f5dc243c7fa80b189c5526b134c5d82fd5eb36ee7204d6f3ef58f11c7caed93e0315bca517e9b7820b1752af52639f28af4b6829b03b71503b17be2733fac526d78ed9a8b49169454db4283c536d156280b61e2ec76b79ab69f5a50af45c7d2b0299fbeb0f74f1f76d9edacd176396d4b797f477dca22a2d58bdc740378cfe732f7ad26daf2c5794765b08dd653c96b79fc8544cada0a9fd5d98d6feb08780f0b15b3e6dcab5e0b2eee1cc2e962a0f79529cb52f3404078962ed4a5b1ffca05c5ed8c60a6095796a1f05d8ce816773bdd9e530f7d1ab7b9fb0f23b68c59e7f1589d083c13d18c750c09e61fa1a87c0ffdda5b59b258e8250b9861fe56de909ef4f1e3423d101c3d16b7b3c637a18bcd244e549fd9e4b45b34ee1e850c587ade5c3f01ec6dba200f7603cfa0ad0b76271745fb98c2c7e9fa85165918b0f3f8ad50f82beb3c5c74d37adda89d8fe497d2c52ddf059dd7a493b188ff6f4059fd61d356d28967cc765b29))))
(br 181
(pk 0 0 0x0)
(br 78
(br 82
(pk 0 0 0x0)
(br 66
(pk 0 0 0x0)
(br 188
(pk 0 0 0x0)
(br 214
(br 136
(pk 8 29 0x4d7d422bf189d1645678117b2064de6476686ae4de5987e0fe536fdcf29c7ca695c5582281498d3356b30795bbd4c9c724a4d0c1666d9c036dc388c1d98d77f090cd5964997323e9c6c4719783142db59b34c1ad984ec59c6e7893e505a5e6de7859f2f5d6716cc8ecf79b355b528281ef2a2f680de032ba892cf62d36a986b01ed8f61246068c4ae3b22cfa14473e27c6b34f2c912d4f40a4d32510b6d75846fe0da5109b8c4c9fc5)
(pk 9 27 0x7d3cc25263b29d99816debc2064261c77ddb812e290f0267b6ec990db01fe724851bd441616ddc079d803d0b6e48b89a89acefa798ee84d275e5813cd8c2d9f434c63331147cc283b7dbd4c8635ea27621fc37ac14c0e49d6e20b03b7d75c91f7492715b64b5298c16adb35086df58d1705a951bc173c07807be9df9737883178a1801f581c5a089e64bf28edb68b3e8d678c6f2f68c176d47f58d2f58bdc62d26d9d963e399b17530fbfaee3c476eb0885f3c3e978b0ee990459b169d60318e2c86936dc632e02edbde08eb4591d4bb63b2715916777596cfd16cdb9fc08465bfaf68eaa352bc829e3972f5f4bd810cddc4bcf2985e2fca0f1dc93e518df4e85ebcdb6078bf9055bd5b7d6ec4b5bd5b19b997b66a5e172dc8cdb273cd012125b6e4577d46cd78ffa1fed16c4b1f48fac4b036f5f7cacfb3846289d7d33c73295e367db1b7dbfd18cbb6897d616c59f))
(pk 0 0 0x0)))))
(pk 9 30 0x29d5dd6bd27ceb3c0a927f67f941bcd6d716b0f303d129378f3069d4054ab79fcc50a499db0f27b86c5ef88eb78edc3cc2bff6c9309314930e9dbcaa556c84d878befed75bcd675eed8bcad61f3278c5f13709e0b5f835e87d87b6a897dbb3c58a6e8672113934fa8b6d5cb702beaf48524d69b7ee82720f18aeb3f8ec24bec22f59961ed0f90981e9f1554ab7829d5eea2bfbb2a316b4bf7c5260e568c0c6667c37f8b6ee647d799147692adaabad7c9f2a1ba7f6cd73cc062abf0c0e7c4fb32556da8b08a8fdf175b91e5d0f9f476c556a94e50c09c3c371527eb4866b5507904571d6331048ef75761496924eaa88d72d022ebd0415eb5053f2975df5bb0d25b3d04b5d85133aa059a0533609fd5d9e3e976975897257be517c7feb1882c66ddb354f3f45692cb6bb4bca60f5b3e0255794075f8b082b321d93d481b1793278b6fb6264a296370503cfed75e96e404bfe512f5e058112c1c69098bc3c5f1d6410902265822c212fa7bf95af8a12547ddf54ac3caed2cf4160927d2cfe29a148a471724facdb756ecabb57ad675817cabf1b95f47da2575bc76c56b8fc6bd27eeed166efca3ede93ebf2f9d29)))))))
(br 120
(pk 8 42 0xa771053ecb04b48827519bf5224fb03aa3bea4a791f028042c77a22b1391cae1cbf9d1fc917700d4e1a331dd9bcc62b56d665b75e95fadb2a1c6cadc74180ade39eb4f8c7fa3ba591fe98aa370561786ee4750e277e8fd4fb65448ea1de189d02b7b192c5bedfcc12355fdb2d2c2335e95d6f25ba6808698c0dfca5e23105b3e63ba391f4f948395983c14f776789cae16eb25ab4ca8de6131b864e63a5bcf882cbe751b585552ade7f50e2784f452cb2ee996ea2f1d7aa06a74882496a36b75bdbca5f6d02c20f5e298a637f8c2b7bcc357af2a50523e017a05e2d9611588266f02f36dfd993ec4f10414cca872948b914bc4113df7d35bc01f39e7aeadaaa36b3fc365953e42f36eab477f4aa96f297db58a936a0f51153d78da5162d2dcff2a5798eef)
(br 60
(pk 9 49 0x748e1878d0ed8783fecaa413f9a9d67f1044fcb32bcb5e598fe1df0f0a44fac62211d9b91479d274eb1a61ef242cf1bfaa0026fcb954b5cc3ba65c8cb2301b64237b9e1e5459cf8b7b66dd0f80561e1a7111bc36bbc82661ff60f1fcdc7731068c4767f67f5806d788272a06d946f1673e2a2dedb2db766f30f13d5e833f9800f4ca7caea2cf797882a2c6fdb27229a7c01f31045a01796652f2f8b52eb03e733b8ab3c2acda8a2de469fc5ca1437e530d572454554a7b362735758efa5d48a66d1ccdbacaf130cf737d9fd0996b642b9637c3f6d7a0e0fd1cfede5e1b5e07388dc522ad979a7de2a87c5a20b43fb68f86672570cecb75908eb185ba1c0d7b3edcfb948f38d79f0b51b5807f3bfd265b82ce474cbf596c26ac74e2432cc00fe905176cb98e61a3670f35671c2ecca72997862675ec24356bc400950acf80f2ded8cb1d7d8b5e6c3c5b0bbdb640cdbd0f863fb743806d9cca2939b6e921945979fe751b598cff5e82e3cfb810148820d01ea98c1466d952e1e370ad5582f2682cf40e63051995de7967fb6a7c5bdb3ef43e1b38789e6365b3791f4396ea36b0f16ca3e4540af5262af6dd794be5798eef)
(br 154
(br 90
(br 62
(pk 7 25 0x290acf0d6dc97f68b0cbbead329cbad9a33690fb3e8f773aa106521e1aad10419fbd714a128525cff399ab7bec5dfe0d0c50d18e9ab5f4d5918eed261e15d72266a7c62653a82667df596750cb4aab35dd1f11f61eeb7b151fe5b10872c73eeb5bcc3e455a230f4ff053252b9fa3ce4ff61f0484ac62e29a387f2212bb8ffd72cdd3df40f81e1fe58abc3f351)
(br 136
(pk 7 30 0xa5f63e8d1991c967f6be2daeeb51aa9ab79a44622a259b7e986949e272a766a26d0fab671daf79882c26519994cd7a64f348703c5a6dd66210d68c16aa448e2d07082b32db8062d04bd8533e2bb621f8618bbb2ce6bd)
(br 124
(pk 7 24 0x126162548b3de1b6d4452310d66bbe0e41e0be70c979f0cdec2b2c3283c8fa13cc0452829bf12a45453e4871ce0247b1f039ee05d67d95b02fe1abfb74c1700db60f2a522e9824d4286fc628f813a6f680d0e03dfef3)
(br 174
(pk 6 20 0x3ea2e8da478c5a26789ab243b09ab446d7168ccf7b6599531f60418f3bb91f11e7ee756b18ff518c9460f39fc3)
(br 70
(pk 5 12 0x15f4c67240a8fccf351f5b5d010569129cbcfa67b9147847e1b43ee7)
(br 113
(pk 4 14 0x14df52272efb48645a1eb359ebd1bf9f17)
(br 222
(pk 6 14 0x73a22789b5fe0f21f3a890b3c8b3a3ec04fe01db0773f2a4745cb39f287c4fe89f3408820b)
(br 101
(pk 6 24 0xa7468b18fb18e72223094d496a57bcf9088c35d3e3d22daaa209f4cde6ad0251f4d4d3adfe5bc022ad7)
(br 112
(pk 9 31 0x23d2273554ec2533cf6d19e2b144c344671c233e9bf7c44f5694388d5a3131f5b5e163d3a33a6fa63050d6bce389ef311d9911674cd0f907ce8c343d30689fd9e39c41a3265c947625558c4c78f588ce383b5c1a591111a25dbc75f44680909171e69a21dad77ca28b3167b5cb7bdb34e76d2398d01eb22dd6ee74c296be8fcc11f99df723acf517383959928fc33a22233d9e235d61d636b979f052209dccde04de73fa2425318e9b3fcc410607af539e25bdcf4d01678ecfab431e70da328ec48b568023d0018f22ce9bb7e2daa270946954ed1946912e106263cd19ca43beb5c4618c02f7298cda554544a81acc9e2f30dfd1d104634e4fe31eb0937cfa26f37c401a133c55b4609320623516bb37b098a68c0c33220ba7b7083af1af9fda553a59ab46de7f9e8c46d701c130a6d19ffac59900966c2d78c4a6bc4ad7b04b563e80ead11b5fa67718fac348fa1d940a71f3e354ee99947d4237e0d0a66f679ab669fdcc10cb300e016065314cfa991320d725a21ebf3cf9e2b32309f99a508017b11882398c0f9da24993af3d9ae9921c6fc412927dab17602b9d167e5303c6fcf67881bcfb56642d732298daeff19ed7728895)
(pk 7 26 0x18ddc34a633038cdb41d82cd1d0cbbe915be8c1a537320546cad718deda43ecff3946cde1d691534c0e3c69e3bbe882d22ec0779a45ab147a63bc09b7adc9ceeb0d7b8647da32e2de5bf6b4a468ea9466350eb3281171190b5cf63a5700891217d73bbe73693185dbfc8f318faca2a5479c7db3251898ae6247c88bb4864467b8b15))))))))))
(br 103
(pk 7 27 0x6130f560f4be7f30748bf6f66ed0be97e3814fb440aef914f71130c59f6dbe522f72b3caf8b795559f5aead8ca413967b9cbe67a14add245f7c3d4bdbb22391533123e4e81bb484c0f199eda5b94017562bb7db032a29177b076c5c935f739660d070531f5bc55a8bf3e5bfaca6bd)
(br 89
(pk 7 25 0xfd6db5161d39599cab41644d49142f28752d3e13f593e42ad86f9857013dc2cf88ac411d33789efa6d3be3cfa72cf463fc53e0c8387bae75bca2add97b8bb5e4a77ca689688ef912024ef2c4435e3d2d1166dd68a3fdb23af49f28a452ce5626ddd5ea02657dabb216b82dfe6b95)
(br 100
(br 97
(pk 6 20 0xd7c47bc0fed92ca291c3c5c91eb126c0c9961ef6510b1e24ad724d4d0f3629f8f6bc4d7a3c7de9145f948105adedd7d06c047d5f15)
(br 66
(pk 9 31 0x58f9496b13296e27173e9163ff957ca735fb722dd65ade23e7f7836f477ebc34e5ba103c2208bd56ebd13759c994206059f15620b1c0decde1f4e64ca2f1684ccf35efab786fe719faf35f2227acca4de20840db48473cc8b71a2b6231313fd35f1ab378d4358b6d12bcc1c4f1e6d6ab5bcaad5cf2b6fdc427967be7f7a9adb8649f27c3799543d5a2790986073e6384de6550e195e93ed4664e1b1789ecf61e14346bc14163333e8b50f31d6fe70b745f3ade9c26c5e937ab743e863522290f13c6a277b94f13fbc9f6525af987c04eb66f24774a99ef2ad0f33fd350fc218deb4493e55a1f5bd130d1943e9b6cb1165bca79c21953ab7e6239f5e527c9596c10c8d11cd4a9977a0b13e177479f956644ebd05804f2650d29e7f2598e009cab6b105af5ba84d6fef06edccdef115c556afe501d87c5882db9dfd6a3262f8ab3bc36b5b6db99bc417b6b854156f25a2dd6dd081864354c4329a06bbebee72c82ce5bada7d05ec24284d22ad0cb5ce7dbfb)
(pk 9 30 0x202657da05b5d699211e209708cd085c2e8b0b22133e6c3dec0b27759ee7b95be92261f17e53ca39c167bae882ef29e5a31100c4a5345a7befdb49c7807c956e7ebcadd05deb5cbe00de53ca8b6eb0f75bbdec7b535fa8882c539f6ab17fdcf2ed05bc67ba152ade8b931e53a98fc98e705974416abb3966bccef39790dd7944f7b62723f6cf95daf8674a2eb791f622f9582c9fdd0ad757094f73cfcadb75a2dbaae392397c4b8229a4ca37a2deca63ca9f0a58ee9b7deb7b691dd612be886b21c2655944dbd88c9e528edbc66db792c8e8897c411b64df46880abebc4c3c7858280bedccc784e15b758b9d9a899b635d3d5a1e2932b0add5010cfe3e21f16a266d8d8f66d82a52588248f962c3cb16dbb0499db55663e2775d11328e48dbcc4999b678bd8856e5777ad72f838f28963c53645ba47923de1a6edea7c7c27acb10590e0f8a8924cc1510a47247ddfa7f5bca235d740c3a795b063d0940c2db41ab7b05cebe6d8cb515)))
(pk 9 32 0x860a13dd3da219509bda244ff4d1427edc20c4417444015121687c1eebbc5e56e966312ab333566f79167d516ea9de5352cc684a05a2913ebbd110f1ef74c415f6dda1f534e9b379440129ad7445dfce405d3059f5b5ae6380284c16ab5a1f4302e43d11fb321df6f60c982cf3ec2ba54234c284f442cdd56f781532eb15a16eb393a806cf6de60f94243edef1404d5e52581f528060d437b1def65340f0f45a5caad6f22c64a2350125bca89c44195be440ed6f799fe6fb0239a1d1a5bc967ff1bdc5adbbb26a420bda09fdc5d115148be8997d95608def1c177c3d3098fbef21fae1527496fb45bcb6e3158b35130d6ea95015105bdcc1d7450021f5c22197894d078f2df5b32ab5ceb792db7916cce59ab105e7b4044112c74caef6cce5b469fd854a2b6de35fde32c3d012583d0aeb02b0f9ba788a0192882047dc56dbc9634b9820caf92c1ef2875b43b22f7794145f4b1cfda0233d7094752201909b50286d1187c5bcd09a90d61fba3df33b662521556dd3bc9e3145a8be94add09688b8c27aead05c2f7947dc0af77d1cdbc2cd74892c5a1ea2c0f2161516e9a9ec0bc12a122de0a88981966d78f150d53)))))
(br 76
(pk 0 0 0x0)
(br 112
(br 136
(pk 9 30 0xb3082094fb15ca9cae7d154eff562cf27cd785d5f3c6bf6e999eaa7765194d0fee551a222ed4958ee27cb19413fa140d73d679a399e72fb356bc4f3ea131b942b577734d9b29e6a276a427d21a633eaabf48e20f9062ee6e5aa651dcbbcc2e34cbd4a4bac8e7220d6c25e522baacf2bac525d624b98a7f40b5b23882f8a6408265aae4facb1c53eb358b3c0f9fbe4db96956b65563421c9da446274f319c5b66efa3db546911728f54462922ef7cf10479a9f5469883a935e314fbddc954cbd31cfac8b1a1043508413982be8789dc2e58aef22a00a8c6653c4118b5259391775bcc848a7d7b86959551c7d7ba2c1b54ee746bc82478b41226b66cd82948e8768c5ca56730a41e62e5e94b35e3ba648b157935169a098f82463eda2d0495ac4f7330d731d0e8a93c3ac4d57f)
(pk 9 26 0x2a814025753b3c6644cb918ad7008a4ae2e337d12ce7c9964b532298a494b48b348a6064c94fac2586e27851046b343b082e5d678e9678fb1613d327599d180f49759c55b668cccdd2f28e173ae44e275e7932f2057275a5bb8dafa36d18788f5d93b1a8f3aa9c561bbb98c721bd6452bb3cd42177694b0ed1c0d65f279cd23ffa6bcb33352437e6e265944f184fa6f1118c51b9489e4135e093037589ee980c37b320ceefe603e69b5e37171501e166c507c4de1763f508286a646e1db3cb419cbbcb9806a300f82b03393e94d265afb7099db93c3322ac4f9943db720cf9ce12daeee0a535a4a67b551321a092fec83d559ae671cf159d63bda55a334de20737ba2de22a0135617666f3888ce44dee76bca689e69ae13c57f659f648a44f1ffc6cf43d5510496a76cddf119a7c955c8a1f51678b8764fa59fc399ec1bc4f78ea76d7c544e272fecf174f8ede23fa38d24734c68b3b9d))
(pk 9 33 0xf74904c0f87b2de203e86530ce6b9b8829311b3688b21d1bcaa7d52b1816d71f7cd9a61f24638b296379382420ed07657643a2d11c3c96ee1054d32d3e6501823aad31af557af71048e77211b951e1bb9c51305a2c3462f323b364fd5cf082cf658773f222f5e7878ec16daff187eb882da0900d9e2a6bb2ceec1678062a8b4b2ea332c96389fc85f6e9922577f8caa677cec917d3a6e5e26929244063f95f5c07c55af3e44c34826d479d420c8f9854ff54c600ddc7731824fe23148ec01c99c2cc2a6e8986ab627aa9c9f67cc6008a596093fc6f096aec131a9a0aa3d134b1db4a447f4977ce5dccb06a9ab310c8210509a7cc2a00a46a8337272d4ee65b8e7f61769f3a88c4f03e018aaa882a62e563c3cf36a58233299959e2e475561f47d64f954121629195f59677dfe0056600721ccb3b014036642a0f954d5fc466be6c25b5ce9fb9429f4b764ce7f3d8af22150927f6e77148ee9120a9db4766a5cc15351f)))))))))),
(br 118
(br 151
(br 189
(br 117
(pk 6 13 0x1cc868e57b6e8b67a71bbe831c623425575b9d69fee315275ac26980be7f6e27a9cc3f936eaf73b91a6b12c4bf172abc17b9c4f72c3b3)
(pk 9 28 0x3dccdf8d9b516a21f0d7dc030b19b3fdca45d0f92ad6dd5b679cb344b797562e2999ef26e71caf2ffdcf78b2b4378175b3c79a73df1e4196a16cdd387669bfdd9ba2f0fb9e72836685e0591e3f56d69e476a817fcbf66b36db9f4ba7265f8dc678c6a2e1666fad761f5ab769f53bfec3b35a975abb66c567191c1110f975ea0e66c819365badb323bdf49e55aa2f66b3c17ab6258faa20b1591fdd4ce9f373969421fa4ea85d54aa32be69a0bbbee73e51f893f26ff95b8a473e8fa9f1c75d91e3c1c337efd33906736797e423749bcac70ed20dda6b0f9e1c1bacd3922d78e0bc1bce395e232fc73134efe1fc816e339c214de72b72f7c8e93555f22ce3bc6ffb358a5f239f5b73ca14fab52645b2deacde711885745ff7ed4aaf2f57fcc27292174e54aa0184c85b8cefeb401f38e3cd1ce91b085c6a2f1c6e679682619f30d39bb39de3e616a61392145ee530a9cf1f087ab09a8ea7d278e73628f1f533a9f3410dcb8d85166611bcb9d5a73539b8bf2179168dc8e73f706fdf533b0ecccd538bf72db971eec29f61f134667a9f5842f736cc0338ca7e7394b57))
(br 126
(pk 8 22 0x13648ee796c949b495df4adc2adb34dde5b707e53b99dfdbf91cb4d9e9c6c634cf2c68e334e30719bc34f9a8676dce526f75f887460948e72c671a8c66922acf66f8c71852a6731d1ca9d8ea9e473ef2bb6e2a7d23ffc7b9fb4fa86353004d5543a9d930cbd70e637b9fbc8abc74fa8dea530d83307f8a4cf2a72594f0e58b0fb71efb3517bbd1e289282ad6ddc638db3ad95b2311dee71ffcad8df34ad4fbc9b763112cd337bcdbc789971b9426695c8f3a6dfdcfc7c1c03fb9085e2b8fc94f55d187dfab50f51a4ca6719d4f7632c4a657b48025d4989433872aa8c5a319f974ae2ac7cada490999a833ff8b)
(br 175
(br 177
(pk 6 14 0xe4e7599afc2332e646347779df9e34cdc6a23b1b985273cd1cbbfbe39eb6fd117a45e53de31cfbea361d2cd30ba377d45eaa6356ca78b417bfe578eb9a1)
(pk 9 30 0x6cce7ee7fddeaec372ec7ffdda8d4a92edc714fc62890ea4c584b7357137bea2f336b649a67073edfa870b1358ca091c6dfbee525ff38ec549a0d3e0bc51257258dd5b267bca08a5b73196643239c7c71f10fd4de69bb7f1fbea26719bee3955d161bb4ce3bbc21fb8e5739a6ef29e630de7bd178c7c8181bd46a67ead5b28266b9043733de99d962a1626ab672cd517e1d9b4fe107a0b9ac93bd416ddceb4f0b66cf1c1bfbf7dd46bc81bab2386eae61c175b0ab9344986b3272cd43077b7e2eb52bb98e63bfde4a99c6a512725397639207091cc220600532373fd265d38e618d79ddec6628c6d9a22f4bb53392ce70e66f29bc7388dc873f6218763e2e977ee2a058bc1b903125cfef4ce3f3bea6156986cef9ce578ba1b945a8bd3e506a8394a9aabb2b9b952cd32394156ca66339517af9df174efb90fe4c4ca4f9dff31f0ba4cb7bc4bb2a2bf7a99ca0ab673a24ef9b8ef9b9cba6d98d816267be011ca7ea86e734323d4f3c6a24dac59cbd43aa2c97358730fee2ea30b9d0dfc6aba4167b32bd2ecc7ca092ddf3c55b2394fdbacca899c6a7e2378e71d1e9f778ddaf1567c44a3d8728258d133b449c777a8bcfc7e5d9064d264976c7d5b089470eabdcc73ffa1))
(br 182
(pk 8 24 0xd5e7cf92d45e3f1342fe79ac166aedff86976d995e499e1d6d45e53d559e1b178fb4e7da49974e49df432480784efc795c37356cc879a02c698d35d1448b86df90c17d6df94ce6643ae6470512d357669b844abd2ee9c50f69a8bc17bb7ed3469e78ea5d80371b6653c93aaadb0bd4ab439b3cd7133d1ee6ff952bb34cdad94ce2377565f3a99e5f7197544f76a6e53f49b49266eced58b04b4e698a4c350ea2f4bb533bb7ed34a7a2ddf6cc73c2716307eefcd7277ce3b7)
(pk 9 28 0x162ff90ce4a795eeacea251f97e830db8e388dd0a49b361cd353dc497186c465f0dce82f77b0924af721b97d5bd78e3e6971cbb25f2581eada130b5ef874935f0dab6439e2c766ef97e0766b4908429f4953b0c982eabbc0b719ae9a3533d7569816718a97d5b5179a6233bf8497a1390385ea92796ffa9bc649a8bda4a0a8794f74d5b4fbfe4392733be7417ecc15ab65d2ec17e69c6db91fde699279eaec92d47fa18b2b61be6a7d06b111b728cc9625d389a47334f1e9c0377db74fe130b6ee40ed26efbcd3106fa84d55c58a16306157b1a77785121794f4592f38e6b664591b6e25db5920de7801694bf0e30d8b19df2c7c7134a782f756d98e3f0db72643b876798e99c335f22ffe0f0d2ec576684db95e3d8a8bdde231355b144a9ca7331414b421f58ae645600a21debee4b6dd867c42c395735de925f8fd854ee4b17b80669a99d5546ef2659e23075099842af9a61dc87285c6211c74edc38f9aa6f56c9f576dd87be2b98cfc97b344d6cd5b31a45e23765dff1c57150d9cffc19918675b7fc17b3e2cad9cb357c9f61da5ff351f97e719ca9c37274d5d)))))
(br 146
(br 169
(br 97
(pk 8 26 0x5749b6bad99c1794156c56ef134dae443a68870fbc6273c7c269a668b22db4b84f0b05f6649d357c5d9f248d1f4d054e505b369a8b38c4e5f29a9b7fc16499fbd4b324d7454966d7bd587bc611af1dde2ef51b36d529ba1c69bbdcf39dec2f73bc2cbe478d34db312ec43e9c69b91cd0f9335af16a4db40f64b0eda49fb9870b3709aa284f717a5658167e30ed13efe471b935f57bf)
(br 77
(pk 8 27 0xa1e4fb4da72f73536533d6909c599ceacd843843c2e01e7f51223e673a8d0351d26dcad058700378ca269c38d1debde0f527b434c9accecdf20e377816eb735486c21d5a2a4d326ba66e5b16bd2c54d6c2ff8ce356fab09a7d25e9a174dcae34592fef0aeb6a5210f1f1352d99d9b087331cd8761f0a859a6f259a87038ac031359bb30ac331667cc3f624fc1b8a2c866cc9a2a4e373528eacdd27df8e3ad1c517ce388d06f7bc8579b84596699ac2e71553b665fb8dc854074b3665d8712c065d367eaef0fa96d9bd79c1ad9da7897b42e5730d4bc0334db31549b6a87837b37c9e4fa8e2c9b371b929c8b79394bcbf7)
(pk 9 24 0xd99e38fbdfe1239564c0e6ec06c50ddcfbc7c2a366869c697661d44ab56462b774deba47f321c63d8aefcba472fc9f2fbbc011991d5aeff7601896476cce64ebb165df9dfc9a8c93019a691659c25f211cbf8f80371f32c3794deba357cc9851ee3eacef335df85cc8dddf97e72474bfc9bb7fc5a7100c0e5d556297e13c9d38d9987efde41c37cb13cc397335cb991180e1bf7f5a23dc655cd2cc8b577dfa9471b4c27d6a7c1bc9b88e1d39b3f2e9d36f501ca6fbf4f8a5895100d26aa5aa634d2616eeddf8ecc78be49aa6bb02d38e7de732dd80cf1f5e78ea792057235f5dd0e377dfffca8abe3e102abe1aa393f0c2d753990e1d5d79755a59cf9ff4fa9cb28f3e85c66be751cc2ce42253b352f576c29f2921f3b68a94b21843a88cdaf3c64d556cc56c21dd417bab2ae7a212a5c95a14aec68344ea28f49bbd1c2892e0bd37e6922f7643d1347387ca74b2a59aa22e0ba69ced7b662735fe32b1456526ec96fde3bbcba26987fad9ad9bc99a5ce708544e2e2916ff15870b1b)))
(br 165
(pk 8 21 0xbe33632b95895dfa9d2596550b3505772b3062efa91e7d3567a25cd8ae69ed0a7b4cd9d8835417fd8af88e7bf398a4b544955a7246999962167477e7d353417c4527319a49d0e7542fdc6aaa2b09554e996252ca10e2896d588afdc3b9e84daecaea739f214c1a7326f5795f78e41b5004baefcf538deed2a362a5e0bdaa747072f931ac46605f7ed2aa5d1664c9d87cb130eeac5125491cd4aeeff67442684a73658e6ad2a713bf1ad31ce21c1a579974e5236be8a79bc7d1491837d4717aacc5bf692b0694dc95dd50dd27bc4c8aee6578ddb30db4d49352e553b4f9164f754b6697d14b)
(br 173
(pk 9 30 0x18a2d47b1201a4ce59b38cc65335658d9ee5c836a009ea62972a4bb9315e83570bea55b24ca9269877202f2c71c22ee30ba22f49cbc938b0be6926c6b206d64f50d9ccba5cac269c85e9ed3c2fb4c525369c8b25cbaef0bb8e15b185e5e255f3695d068e2f8bfb5a63c771ce44a53aa611ff5d779668356ab6e4932e38f1e732e66a253ae4872e3afb0e9f3a53843cb118029f4bcae59ab4992fc57e173273591b8e32e17a34438e3faa4cd34b11c499448eb2d52698066a2cc83548dd4394f24da671c90c692be2ef7a2f187847d1d28e4c57da175f24cbb24d5319c658952032c4291c9a58a4d2c45935e1375a5e4725916370da94e32497b0cf55f4310dc9264c9664b00c3a873fce1ef1e075566d7c7cea5fcbb498f5f739e1de3b699b6a1486f037af81bda61373437588d87326a4b99264e3bc713feef1d5b53cf70bce8f762d8a4c36019af57e408d0ca6f8e59cc6b4625e6cf24bc3b34e45ccb66c99e3669c873f5e6b1b0eff817be84a1671e11262313d6261e692e21cf2499870eaa7bbe8fe495d9a7ba4cb85defb4dae4e91fbf)
(br 177
(pk 9 28 0xcd5db44b0595c6e75b0ceb9606cf1fd9ab6473905e389732c2873cbf279ef0362fdc6dacd2df9a08ab4c4eebaa128976aea2f13896e5b30dc5cf1f79cb367e184e17bbd55728ab96da273417fd87352b8fcba470be1f8b0ae2bf9529f5ccc361f2ea044e0decd395182f3768f445d903986f182f0589ce4a8961493d653553bc6fd4759cb4d62ad91d8c0727c4b8a94f1341357d40975ea13e29638727d0dee1a93f64714b04a4e12a5f84c77f43d9ac615e7d87c2ca7c9c2f5367890d08729ef1bbf09e4ab4e6cd06cbf594bde0bfac58e3e401ffd540b94dc55dac98dc85d96c382f8bd67213b8d555aefc2f0827c262973912d254dbbfeb3998587ddfaf443b9cc3e3c5c6521babdea470d587c2f578d7e1bed09e94a306ff2f73a9a6ae6c45f929e4313d87cd5e3139a61702f0ed384a93bf92aa073bf17eb499f4ba631c6e7721c6165d66952aa92556989dd469bc9dfe6a2c6ee75715f686e5d3c44f11ab4b95e1b6a94e292822f01754936302dcda6cd38d2ec5cb1058bbcc59e7c730c788af3e6345e102caf87c25271a60b7dd99d)
(pk 9 35 0x15f0e8b1f9c7738ae1299ab6625f23a88bde38e7de7561f78661598b2e3319e6a84d31b4d5f3ab23939df96555876d05e59bc3337c8e7bc10dc638d7dc8a4639f02f3311bc32cdde4797638ddfce11f84d87c4e0b3e9cda62bddec2a9166b49f1d37178e8bc25f53623786269c6ad6cca94b1a641ecdb51627170a29ed79c4963a6e31f582ca8fc97351aaf9c6548d3aa1a8c850bbc72f9d3ca58bfd6e792164b31b8ef905ad99a259793e39dafc227f33b9a2c5712e5d94f05e01a8c36504a7870e616976cf59b13bab6a399c7d9859733730b9f25490ce31665361f61d3ec34d88371d68d35b7ec3ef0cb2d998773356138e48617172a3732277595237739ceb66178e731bb0fa2f34720b739c6ad2ba5e7361fef01ce4a66aad38af84a17cbeccd526b4f05ecd159b371c010bf7975b4d9b4c27efc29de3761109b9a9b23185c45d718955b09f35deefc460b398ddd6e763b1)))))
(br 156
(br 173
(pk 9 25 0x20c74eadee6d6ae75189acd8ab522520de4f24d3a05d1369643ae1be83eab85ea746b505874988ff549bafdd025d151e38a1d47af854e2fa458e385274e538e2e77fc27a23134af56418d7f6eb3ee3c558a5f519449a1faa33b0e38faa7dce548ab3d2f8bf26a2c53e967ff98a4d17eaa9b6971a8930e2fc7aa4869f7922cafee2fbc8abace9ce9f7d53b69734cd622f0193a58a98afe4195f53971284dd20734cd5d4572f941553c72fb154ceada699ad29ce711d7d9513ab0eefd5255a321b367582d69ea334c036a7900f99336aabada01e0cd3152d57c888665abbf77aaab5cc945f2ffb14f1431f50eef51f9569f6018af3a4c0baa355f513df69cfd64bb39ec5f44c9750962f2f88d70b8b14e8713a356159c3f243eb1407ceaae16309a444fb43b16d4984f3a4bbcd667344886e385db0f9538546616ac4299295d7df89969986a8eff5fde5297e5f2cbed279cfb73d9dc8935f2b974fafb7fd258a2ffa854af9c41bcd5b15f6cd732008ae0c9f2ed28be867a8af680fd338bec6a747)
(br 165
(pk 6 18 0x61f2db371786ef89c5665b6c97aaa9c8d363134930658a8b49c89a38b1aa9d28bcefa7cdcaf7af90e2cb4b0bcefc7457f97a8173e4cac4566338fde778dc375fcd)
(pk 9 29 0x1617dfe7b16d21829fe1392743b45feee9ea6745b489cd7a49ca4739d410139d3be97e137560769f1da8f1c86190b5728bc8ebe6177da628378f86bec4992bd962b219c72b92cd3ef94d3f2ec0e5eff1ceacdc9a613559016b16cf0b89dea2f4bb732aabc7cae61d2749df5938e269ab598d99589cbec226b18976f76cca0973b7f84d4b24731e686e712b587cfa177d85a8cebf18a9270bf9c230f585e138d308821cc271aa38b1927be784f9caa373c27265d62b0e6a55e49b379265d6a55750a7e13793a9842fc6178b09f49e1361dce334599bd5ceb2582f2ee1f366c2c60cedcb12ca961ef32db52ec8e08e68714f97ea334d87c3384b192cd3af6bfeef73aafa83738f626977efb21ecd99d45e49aab3963b4c658b67e463cd1c4f1cb9efb5e709da7366f279cd15a8671e0d243358dd585c4ad152ae179b359d4c269a6b169f0ca53bff3de41896e262d29cea71e61caac2b26377ea52a16417b8bbecd7fca94911bbe9c61cb3857e3c9a6cb66c55b0fab86546d98aee266f05b33b3d2faab9d276b9)))
(br 166
(br 97
(br 154
(pk 7 20 0x19af26bf6a8c4cf7d854ed2aa635123cfc631b7f9ae4e66ec2cc35a0b554e386f3cc98d13f62fb74c4f77c032a49938d5ada69bc4da631ca1e9aa8a5da8bc0e5292b0f1652a2cccf2a761cd439dd8fe95e1893f3af3ca9526c26a2b7865a3d4bbfeaa5f30334cd47f1711)
(br 179
(pk 8 30 0x1cf9c7e8dfb5897594d13c037da22aae6f150f4da3637396294a83e761d44ddffdea326da1e0e5f1c3979d542c7385b6b3d50f0082affb98b4365342063703a4df7df9262a6eddf83e2795e63e377db158737e6241901bc305a3719fb1ce1e8c018b5744251b8ca3755113bac4ab1617baaa2cef970be4d4bb67a8bfe72b137716888fc84685c5d47a8c7be48f38c2cf27519b345a42728b511f9e4b89e7c4dc4e326ec84c6e15f06752fc9a9c01a9e8be710f)
(pk 9 26 0x9e04ddca47c597282588595b1a50ed04d43df231f18f97efc2e1aeff3d74f3cffc752fbbf3547927ae6f1b96fc0375bc68b5387a57da12984b9873d43cc2346eeffec019f5443d3a95cc39eef9bb61c0e93735d1872e1a61308dfb718559e85f6a8eb405a0cd331a5d9a89ae6eb5117f699893dd8d459d41663d7966ada8d5a19b4c17935f35eaf26467c98cfbe79a70379fff29d26f5c481a4d25126d2635694f268e7e4a725b103269b99264a0b379e01a9d5a0b8d53c1b5553ce7939b3cc530e5d265d77ee9b349f57bac46ff9aa9c93373cb1835f457da77ec3c593ec3d122e9708cfdc1410b335142335876accd53ca34a16d8966830588dd313ccf61fad15b27df95ae30dda64f16174d1ec38af689eeffeca739e3cfc5d243abca1e4cb9dc7006cd18f9c1671ebc699416782f14337aab8e9f00d8773a8c6b9)))
(br 169
(pk 8 24 0x3e7aed7952eec072d3348e2b3fc035d064ab6291e138cc19e4b85c96175df731f1275acda9cdcf72fa2f9c2ea171ebcd31b92ce32bbf273c5909af491f79ce73750fefc6634de73e909c601a87c185d26f25663ea324c995d1741c01933ff1afefc2cf28fc5003f2a36bf0e0dfbf2d2a4999a9266a9c665e3d0f7930ae85a345d487f89af3c86e9603e73693c01b5e93267179a6e2b0e78e4227177328f0cbcb37ec421ae335e47829d46e9f198bf3c18542bce163616bca95e1a2c320ce1ce306fb392edf61032646e019756778693628b3c781f16a4c3693e4a1e0e75d5053f)
(pk 9 26 0x25e3572b35df1870b0dbfe55cd3c7b1368ddf47dcd987a31cb8c42a969ab656c9cffaf8a569ac42866f2da6beaac648fada51d53182d8affac69c0b4590b6a8719bfe71ac55b6682b515c5125c66847ac528d06a5b355b1bb4d02d02e76bd9a72a3f239a239cd8a3aa140b66d38d366d9ea49aa9ffe53e1f3e916d34e35382a4cb86c17e4206fb1bb1544fa17cd8e6e3b685e9c2fa6927671f836c6719a82d8843e571bb9cefc2c7fd638c55df82bace77d1f97516c3ea22e4e45b6bfe2ecda89f401d6ca915ee46b9a06abc4a5157eb36850bd299aa73e9c633271df3313b9cae6ed0708c316cd51356973a9524b3b9d4a8b6d1a02ff6b38cabbdd1bfc896cdbacd3ca50aaa3765752b9ace00974ff158641c66bdc0e57334bbad4776a32ac5084c0e55ee77ea92174151bec7eff9e6cec58885d8aa503f8709aa68aee437ea67ac3a5dbf1f6a251138fa9bc11576375512b4d153ed85e390985e7c23d5cbe685c33247c777af09aa69af931bf93906b8c37668d91ec675851f13986fc97d4427937a835f4c20d93d606caf2fc997e783)))
(br 171
(br 117
(pk 8 32 0x73f966b0f9337bc3056958a9c1119801153a8f15e50f2b870fd74f25a2bd9aa62cc7a2794e9f5ff7e66bdc662d1553a3c8ee72e908220d85bfc1fb37c9ac8ec55a7976054a61712b8b2aa2e8da05df82c741defd439f956cfd62fd54e3b0fa943d21159872bf97899a2b1da224d3e5d59ce8e34e0afa3ef354d99aaf2439c61ea9544a1fd66cdc4ba233eb9f2c932fc857c29f58954554e38eb2d43c3a0183)
(br 152
(pk 7 26 0x47a8b0e278b4a1e7ee70c3afde3051b1ab0bcf06d5518564a73e58af4d8bf0895a551b128fd1e67b4115f2d8717422b151a11a6962baf9dfa8782a9dce17a359d854c12a12eb9c14a9b417bab0e2d0b5f525af3fe361ee789ea271c34f70b06d9c5ccdaa517afbac1b847ea717f9ce9463fdb3ad0d6118fb8e69b5e6da6cb306759857434a75938ee771)
(br 159
(pk 6 29 0x59d7df6f735a8bb7ecb38e0bc83cd739ff3f77ec52e906cdf50ac3621c3faad220d1ebed31cebe7df1866e7ba8d94b4e41f58be0df7e2569abf0bed14d9ee777e164b61)
(br 109
(pk 4 7 0x1fec3aa566c49669974db67738d)
(br 173
(pk 8 23 0xfb3c506d7a4cc7ddf732efc27f7e075141b565929b49ea432c565c4c0eb44361d24852654a9036672e577eb32b5b7269af288a5efcbd69087433ec9a90e568b2c2789d525c52cefe8c3ab8a9d8777eba38ecd13c9617666aca6427932d317e42a538cf98717eb265844e38ad2ec5783085c73a164aa987768546c712e9ab070a2471c29677edb92c035194d2456d357985af7d9523a4271ceb83aa34c5c5a7521b2cc7c747edb9c7551294ece152aabd4acb2594ce2fbe7)
(pk 9 27 0x717908ca958a99d4db5e50f71539ab264dbb4cefa9d877b9c566734578b25e0c66f7cef85ffe5d536d588c698d8741d8a2b1566ce2a7a55710cf1ad3c9c45c843f7caf1c4bf5129ac9c773b3c57c194faf1c7ad0b0030b1a79aeac72822cf4f5aed9b39ce3f605f8d4665fb81b193a05821c0b534f75caad0eabd4a2fb41a7872cf97329f0855dc55a88a4b9d9a61a21c7dcb9876d611766b9c2f29487c336e716d445e4f09e97a58a5d00c3d03de3c3bac7e8116a8c32187dbf917377ce812eb597e29c2dfe59e889f569d499332cf7efd265d17495913e9216a76975f567d908d85379d43b40b18f9c72ca159c3abae753b6f86539c50642a621cdaa069d29d29e4b2ca0c0b29d644a1d2ecd710ef8f09dfd695b9e924387cc38acff086a82c0b5347f7e77c7ab140a0d44faff963460dbc97086a82d2cb15761f75))))))
(br 186
(br 126
(pk 9 26 0x2e899da6c52473518d4ae6318fcb4c69818b3af56ca911755e5d74e30d50586d7e45947e687836f3e3022a7ef8167ba8d7e140dc26aa1e1b78d2f3a95d22f491344f4a4918687b9ce74e1aad3709b9a05a1143deee642cd2bb6e565296316f72bbc66bc68579a7ba1550b9a7dfc925cea615c5aaa86422a07148dfad8b4a21cd311b6ea2c3e1b6d3ea941a6e39ecd5a6da706bcc93dfbe53e684af284f253aa7e3ef32612bcffc50584cc5349f59d0a354ebbb05802551940837a8c8e0579f76e9e81f514ae6756691c350293572a927cea67d28864aea566974fa1bff0b852aed1b7a52cc6c66fa95cfa193dca9842a8a4cc236796bd2cb42d6bc7509621f5779c4b17c3887d3c19287838d8ead7768568c0730fd3d46a605db9965ef4d9b8ba2b06f66c55a0449d524fdca86d46bfcf)
(br 121
(pk 8 28 0xe628954ba625cbcc6279b54f12f5eef94f5a53edcad50546b288bc0a24b84bcf504560dbfc253d5ad22566cddb7e705d8dc68972edcc8b2cf0979e6e976d352f3c55a27a9b9249628378be5db4e7571ce32362a57437a315e87894c2c6bf0c6662bcd0cd5a8f6913ce797b6ea6ccd23350dce89584ba172e7c912d8199faf31b4d2694e06f01e9c6f855e0dd5273e14983175ce2b135063367d6c66f394c5667c18500fed1ac10f67)
(br 111
(pk 8 24 0x1ee374b592ea0c3633c673693037595744483932a5356cb1613a25928dbe11b9382d573ae6cbaa3cf7a8afee05a49d3515d4d9e8eb444aadf39cec23ba4da49f7212bc8e25e11a1d41b18a31a42190aab66639437da3a25259cfa6b66be39cdc50525869dea9766173b885574a7d3459c3e3c57cf5d98b34653abce78306ed068ee92e479a86cc6f18026980673a0db70d13c986fb4299f67)
(br 84
(pk 0 0 0x0)
(br 116
(pk 7 27 0xd62b879cac93a8f377063952f12a94271d05f93c8d731af59db705fba439ea67bee2b2b8ab03edb8071101655fe2d3c84cb22573a1e40baa8ca67ab533e88009aceed0a86839b574f28e790b8d23af8ba669723d7db42834badb9642ac0366f68b20e3a61f2366d0d2ea1)
(br 101
(pk 8 29 0x8c57c50bb5a05465377d16335128cec807a685a66f0bf8657804008bb0bfbb331ee5e49a950563c76899cb174fa7f2b32f0ca75995e1ac8e6a53628afddc55b6ddaf56bbfb94792e59b4f1877679116a773cf6b51b6e6a1b513880653e739c26f91a679d3a73942ebf074a6d66ac50068de55466e30b9cb8a7b15fa0c6be0ce2431ba489f9e0ebee5c4ab1978357ca76a15dc4352c3b164792f57538339729fc602ff70d61c0f8aa8d69e750da9b2189cd4728dcef91906441fb97459a6142c4021a6aa6f1bad3c8e531cbe58cc2152f540cbc9d1ad5c8b2d3ca992faa67afd5b095858c8b0b6700200c2a01d0f571992f631d23e492faa84f715815aed)
(pk 8 25 0x597967807c9a8ea7175b648025159d2cf24a67fb9bb711450b3ca619057b9c60c4bf3d9a25351d2baabc8cf7695c8e54ab5464b1a197b88ba3676dca67153f3873f25f9e4680f86d1db3037935e188ef703f167bd28f7cf832c749ee14a5794597507463d36a8d242b69e519ca00975efd58cf79711c436fc868874bc4a2cbcd3a4b994f9a58af8b2349788b0bd9b9e92f2716df9c2aa20c8a86dfb3d0dacea31ec389f4836a8285dcf39981a9c3446a3f0cf709d855c4e4cbbead668746e7b3d06d12ff39c5065d30bddc33dc774aa86ca6a6d8762ebc45e7bca5eaec8ba705692c97f697)))))))
(pk 9 25 0xc278d6569e979e79c6ec3ead3be2835649c654986c496eb3be5971daf0164b4c0b79ad95c4b31f0b15e7e6361d279631fc261f3645ae86c1b31d50d59bebcfb1bf3bfe2bed3092c0ad057e17f2471522e531291c86f24b05fea3471bc871a4c6976ec1e83926a8acc39b6d1ca1bab87eea79636cc66754a0aa595d2f69a28254d89c63a2566da4c3d506fabfe15ed0cb11bed2db43762b4f56d24d34bca6f36259538d9e8ccc6257d1a6d5ead085b3d3fdff2e9a62e15f279f539e4d10e00a5e3f05c6be8a38734cfae30bed0fa3aead2f6cc860bc569305375760b55796d751c6aa2782f50f4bb264152f6bdb5b37a8fb373cd538c5584371a2786faf14b6fdf24b4c16360caa8ab0d285c554416935f925095d92d1c61cad4a529f51e5fb0e5ca578e8e05b0edac2343afdb76da9639a112da6af9e0a8e7f58f21a4ccf752bd465d06eab49c629e1db4b99ef8c97659d99a98c8e4233cd)))))))
(br 126
(br 121
(br 120
(pk 7 24 0x18c338ceb40f95c328dee73f03824f65d0cf6925c6888e6ee0b0d89f39828d6ed4d9eeae272c8361ae756d8c166a17da578ee5653b6eb8c6df224a6f112d7a3055ed4d8240f9a467f514ea97b86914f76adca7a851df68d31b3df4836773749854b2efae8eeaf36d0f51a5866a30d8175d1124912d21b98ea872c67e4b204b339a2b1bbb8a777f5fb)
(br 151
(pk 5 16 0x497382792fd718ab486c71f574e1d78f72ab66edd914adb182554e51e3b)
(br 180
(pk 9 28 0x5398f5c34ee63e1d8fb4e3eb5035f5eeb231e156c2a61978506e6d4ca702c916266468a74de7b29d4d06b566b83ed4b3611055dca753569fb240a960dd48a7548b9e1993bb3601035df5d2c55aa6daf2248692d719eec3a224d7346af7052bb362b01ccc6ba90d259df68347d92e61f5ee55b43ea9a222b669cdfe29bd89da4b854c6f1a8b763b6688c7d77229ab36da07190b85bc63b224a6ef8e895d58efd3dce67a199f843b5b7b914d4105ce2ed71bf65924c7620b09169cff493dcb1fb6156d240b9e2a54a878ebbc191ca6aef81dce208a54d9669df4a70b9d2ca4e69ee1634912ecb367fbdea8ccfc1fe5526cd5329cfd44d41a6ad27554333b2282e8ca76bd45ec3e49e156da414771dfeca9498d29c36c478ce37705e25f38b89e15ad1dfed5c8a271c61631da625ac9af30e1f210e34c21bce0dfb06ac8e369833b55b7d1a99e96ad7dbbd87ce36156fbe4fb69aa9cda78f9a6a2f695682bed84f72424838d1538ce874cf53913547749282889a82a9d8444e6814cd5047d61a71d631b)
(pk 8 25 0xea184d6a158f1d8766a41493085046416bc09a4bece68f46fad1cab69c03828a94e05241e40ac9a4b9963ac236153fc36cb29d50691262465463df09dd2401f25ee7be11aa3537ace2e44a9c22552a314ddd9b177b96fc56e300759d4c6bdcaefaaf1deb61eefa3b22ab40fabd46cd8ac5cb3b8dc835cc57f7874269139e1d852b4dd9d05156cb59fd4f53b80eaf1738f524903d9b3929e27915461d552e533e828891b0b86c676853cd15ee33f6a8ec4e2a0b319994ef74b))))
(br 120
(br 139
(pk 8 28 0x7ea2c4e22484b3b6e1af705d7887c3412544e7b82c590bcfaa4c03faa88dcaf4981ff18570513bc90eec940a29aaea7a7e45056b937cd378e97bc86fbfaa4f728df6e52bd39ea09814e48a055769511b2a95e4205ddbc9cfd9a435f63f3ec6c0f9528e33d674082b360d958b5eed7722fb4136a9089de31fbc9be730d51408b526d76912bddd44bce4df1b5106f486759c5dee0091c7eb116a4c0fa05aef225a1e7a9521ffbb529c34dbf6422b6150f0534de5dc2ba3)
(pk 9 26 0xdf61f2a5f6451cdedfa766dee31b951173ec6c3b8dba84ed546330ae30b7c9ca84ec67d95a5dbc333c29d46329f0952a3490dbecee27f3795bee137360572a21a617b832365ffe2b98c2c2a2c73e2c412173bcb5230c58482e569ce48b1a66bb8278bd27953a2ce7ec134e7ab0f416922e142bda791b0c25605afaa89d4892a4e331f1cbd9fe3927a2219171d495bb18ccc33667159c6f27f86bc6cf78e2925e3aa9c64891d53e558fc6c1b15e4484984191b773760ba9f3c6feccd82432753182c3d12c586f84837f7ea157a8f6e46702498680b33637deb8ee1d4bb5da6f7d2466a76134c1b128f5e34598c6319b918c2c282b30998dbdd02d7db547f86cc609a5c6754df067ff55f0c1ba700ffdb8c7574e542e31f9338c5a7b0444a096ba8c67020d539b76fbc87ad4aa5d6bcf83353ab46f69b55ac30ccfbff858fb6353a386bf6f19529f1291c541794f6d445ce2e921bf5fd))
(br 116
(br 133
(pk 8 29 0x1ae0d3f0586c32134fc5c56273aa5d8e9dd273416578efec1aa6f5e79a73c9517477539d47525ee2e7e150b733dfc328cff0da9dc6a20d0ab71be94e09408651151678a89ecd0562ebbf7de38ccc409f91faf19e957c5112997569e07224eaf0c4f3e9c6ef6f84d7937d8c7bbe8e60ad6d4ef25366bbab4a0864b2150e824996a55ef3241c3e95519fead38f8928d2f67a886d03f67b958492af756becff519643237d5dcc36533f082f7492c8af6e29d363671ec63e939de1f69e499a10ab36b3c4f5a7a22754fb3394149351acd0eafa8407a71cd8fb762d06b0b0c563e9384c8a45395734fbebed0219139a90c2e36da350b15a9b2240abee79345d1865436096ed11ef1f6b4ad2b708b4f03c78d4953a8df6538d94cd4fc718b99d28ad33170d85)
(br 100
(pk 8 30 0x5393a2ccd976f0d4654fafb0af7a891cfb1b2486d09dccd12b522b4bb05a889a7778ec60d9d1dedf75352d48c88257c2f0d46751281c6ff794e74a60bc4f7d98cfa0b516a14df9adf6795e86318df213bee02cc6f09a8c36496a68bdc4dc2699e37d0a1d3679e20a8bec8ef73b03a579a53b182b6e25722110f7b0e6cf71a72484e48e978d1de8b06c33f66f9cd6753e694cfa77c7894ee5c7f8d041f2e8aff6cd85ddccd83bbc2246d896dcd73bc95460715b98324e67a87a8d4e1b7b9323309df4a9ad28e63a268df630948a2766ca6d4ef753ab0b094d7ec8b471082fdd4e7729dc847135cc890742c68f7752e3dc686438f16592982f0d8892a27539c9df9)
(pk 8 20 0x16ef94f2a570ee5468efaf13a8a222d0b45486d78d836df14f633c8aa98a6e31e46d18f722479723b026618bb845d47b408d5c12a3da27319a79afb38a8c74f45a0bd7010fdaf1e9bd9e2e95a22a20d536bcc6771581141083b367854af33e7cea0bdc9de4619bed9ee6367ef43a9c73f230e12394eaa2537709adbbed45e72342b2508a31a42cf37de5ded78e37327bf7cb7e572986672872971cc7a5451844558f9259e8cc01a251c09875d3bd8435af5a79c6f18dfb1239466250b1a97545c71bec2252ea058c632d8b)))
(br 117
(pk 8 25 0xc261137ca887d45a9c95be79593bdce34a09f9c6c3977c73f0d18e17bec33e5ae97627ab4b2224fa8bf73be140af39a19aa747b6e7ef0d873ac3e9f2c9755a6f9f5c8253f5395b6fa8739cf42efb82f1fbecfa289756cf5a90fc2270ef27d7c4c392965f6e436a713a5e840da15133036c25905ecde39d48661a70f59ea88a09a6a2f5394d16c266610a611a37c3673a04b3e444b93dcf73f27e889f36a99afb112ee739cfe51c13419934ddb3ead78fbc266cc35f5ee1bf37a3de19867de3a5d84d556b8fd08547ea63ed6c3738e9c423d10d10c7d086d855b3ab7c2519b34e83f6f91cee9767566f9fd)
(br 114
(br 139
(pk 8 25 0x220dce58417a2c22f2588e64c1794df84559ccbbee517c7bd5e0fb268f6efdc1f6b81e19073aef20b3d8d53d31f47b4d49537966ef49d0e7bb372f3bb526a7d43369305b5e7596d4a8719a11b81e196b8865f54518b50e9f2b94cea2ad7c7ddd3de3287372a48ba1e6ac661dd71af49c934dddb2d081982de321730d6bc906f3566be87f32658de8c17813549a427d30d4d882374f98e2646fd3c926639aa4ad2b4bc095905ec2a710b7de55e1ed5441536cdbca151ac5ea592295d4e54a87b0b92a15e35e5eaaa73670f26e2bb106a5ec7cee6f95c1a092bc5952792e95ea32ca2c096795730b13bae8b51bd40993433dde4a9ef550ad394e667229ed2e3682cdd9b55156bce4e1b997a85)
(br 106
(pk 8 29 0xb950be78339737c0fbc7bb0515bec32120099e8604a9a8715c55d04087b3b360ce4ce17dae9e0a84f9012c5e55677902622c48a255ab7d95615d3d8b025dd54d41eef6682adc5bc60b2ba9c859b038aee4efdbbb351cda6b4ba7c7a870a7165142572a3a795009bb0046833cab0329a92e61ae82533dbec19d897416ac7b9f6f10d624a6803bb66b9913c991047bd7ba0f79f62e07c41741243a3794cab09092550ba08dfb3543b6b4d50e724ee7257a7a1c86aabceec55d04087b39d6b82ee63a14a324a7b9721589be529d78d5baf0e805f6d77d109d3e2cc0cd7bea5e7359cb377b5207c1104a7227abb74f76416cd890378cee07d89f71cc55674beb4ae07516a5afbb7d85c294b540134f)
(br 151
(pk 7 29 0x668dc8b925cf7f2458babd87d5faf73105546ed2269d99b9e8ea4a3ad387745e1ce49d54d8820bdb35538c4d53cbb0098bef8ec4d61537a9ce50a6762ec590c72a4d6604843d9e07ad8917c599bc61ca66d6d85e33aea4f77d078f8df6663ea74236fb3536a71b8cca6c39b2abcb344f38dc9d14177d4ded4cf0e975099f251e69c3e1df1ccdd71c6a66ac21903cfaa7224d32c9152f)
(br 175
(pk 7 22 0x5d6977adf8ecd7f7d16a756cb9a736533bd9b070b93473493556d461ebbc4d692533754d9d9c49137481f526cccf6264b5e45fe3e74f9f09a17a9b212a78e8bc27b8c77359c6e6a1aef56c4d6a54e2551aa85835dce4729221d2268ba935567459dd841653fb3a19)
(br 88
(pk 7 27 0x49b13b129d049a5cbc6c4b3400d9c0d392ff65bf199624481ed4bb277f366cce4d30d4955752c91458971db36c5e592295c3b4a6bb4a559de32c8cc449f524159b22e9a24d567b36843d874ba8cab19acf438727b8d3bf4e3303daac2db24aba92c56fc439a0d3b36aad9ce9eea60d6a1dac4dc1d1ad34b2572eaf114257519cbc332b)
(pk 9 28 0xdcb9b94dca05e5e11045595e6d537d5222aba4394dc09469ceed46f190a98d4eece359c02012afa3c482e3751399666998694010490aab2c2204752efcf2b53ee33416dc349904972bd1bccb073990b5200bbda63ce9a99781ed781f162a7392115d37a8719996226ab3c14e319ea708215cfc5a94e81e1c797af3ddf4af0274828aa6eee72532e7bb2cb153b669220a12973c0f05d340965a8ca7844b1f9789f0d30d54ebbce416ce1d6aac4d54eb38e3d49ef160786e0e9be7835f5dea7529c974bc1423260af210f546a639606073a173719884f2cd4fa573bb5e07f3666c6449072ebca6699bb9203e862d9e9df439d3c729b877f34b85e10eef992b6c22e6629b93a0e55304387b51b6e279c9d21cb0ed84e5dc07df4c231cb11a04d55a7acea6c42e6937e3ea32a999c9d2b672532b9645d84ad5e1af39093d8ab0f4014f8d3ca6746ec2250e972b8e554f113c154e1df767b3d7562533cb99eae77dd86d28652f2a01c618ac61977b0ce931bbb122f099bcf1724cdc2255a7a38d445c93d350f8dde7908ad4f7dcf70085c0f95ec7c49a3deecdddb4d1595e50f8092bc2227a740f6bd2f5d))))))
(br 135
(pk 8 26 0x77c7a9ca97553890316ffbc07573a392e2be1f33632a333ce545eefd71ee6e8667f56778d94ea6d2719df75785e30729f843c12a36b94c2c19178b1de26e7887de33921fa91e6791d5b298aa49c9f86d4f5e35187e734e699c6341d2d6bb494c4657b08b9c61910e2c1678c6a8c3697cf84495d4ce12655cca6ad6dddf1b94129e4babcf0d8e90cea2e718cc9ccf38f685c2b9fa4c69e1a98a73ed9b5c4e3ac927dc6da091d181d385ce34f8e81c6c718fca8d043f1929ca97427071775d3e17da498137c416a6a6c890fb7b9fb1c54754e71895b53ee6678dce321b0bed24eadaa2f2680ed759c4efb1d21b0c2a539d408644e2e9fef39c436156d2ececd3c7ab4439f0eed536fb3dfabf5fd)
(br 125
(pk 6 19 0x33dc3af27c7f4e577ee2bb7caf051b80dedff1837cf4215a1e37c568c0a756d511a931beba1fe6c0cb7d46d5a4e3)
(br 165
(pk 9 27 0x750ab1f69a0bcf7b88ce8cf3a537209199b95b351238cc3362ead2f1c943fbc942691e7e721938f3611cfc9c698d84e6fd3873071054db6e59beca672a7f514c37cf336e3da1da2f2c748537d975ddb751538a8d3d4d3b4cb8f3a8ea3639cfa4c11b4a9d7457e27ad118f9b8eb461b8aeb83acff0d087539e1f783217bedee727e1d4a48ff71f89df6478cb6bd54da9a59c6af6789dde00966811046e595686e2e8e94caf63e598542467262329f362c4ebab6853da2356ab69f588244a04f5c071d67bdd9b3b8820dcb0dbbd4396623408e3272923c5596ef0d74f005620951b36811d75cb2db891aee3a6c0d5dfb14f55fb71af2f118c93e29edf52c4d747bc6394179d13a88af577e3e9331f4f9aeea2cd18cc4ae674f0eae6fb4991c68cc363995082df066e65d536cf8f3ffd)
(br 106
(pk 0 0 0x0)
(br 171
(pk 4 9 0x19674a66190c5c2feea6c1659)
(br 139
(pk 7 23 0x1481e0aa37db0fe8146962d4fbef962466f8d6495259146dfa70af79f8fb0aa7773dd26730d13becee592e0d7b9a855ce752a5df4e740dfb2ca49bea77785fe23a0cc98a8d81b1ac2ef8d3b13beb1edf8aea92c9be0dc906ca30a5c728dfa707e4d771d4324c54873e177e9cc165928f3f6833a4dd1e5d)
(pk 9 36 0x1a7ee13a0f9ebbe61f70595c26ac8a25d5ac4cb77198f7fd2e67af72eee53de05b34bda47592cd8d05e5749af1f6671448cc8ed9a7c1a3f49f73665ccfeac361938d45ed20c73f21bbc36196933e7dd466a09a99e192a4e3a70fc3fa776fd45ed2df56c7df7dee67ecd4d8cd24d54e6985068f7765d4a0bb7e34d526f8a957299fabcf15eb6a797922f34f0857ead64ef86875869d2443e334bc4a6fab65915c29a9514e74d043207b52cd8ccb2477b829dfc3e3054ea1938db48f9e16050645708cc8e0c90cd475be6187fde718365cb2d29f2705c28bb3eeacd452a6c860b6d3a8541f6a401737bc6fb66d96658578d2d4453e53c99d3ecdb9e1a7b9d64ab6394d9d391d27ae53f794edcaadb7ccb1123229dc64e299d44e2a4737c3c54e9dd5b6bece643356a59b7f99e0a31c0ecb3fc67ee53493dceab65906b51ff4e3dc6475be7b953f0b8cf248d3ffb0444e05531aaa54e6fa7c1b2603d0f069d02a7fbc65c9956d1bfd37))))))))))))
(br 114
(br 139
(br 154
(pk 4 6 0x145785c5bbc6816eff27d)
(br 175
(pk 8 36 0x24924a9741927bdf0c27254f7d8829f212822a249212069f1a6ad49dd6fc32a74bd78f9a6f09917bc5397298ab13205a4cf9550fea779b8b8d53386ceed34d545e5776fca0a5efb6bd1642e40c05c95bf74d4e699641bea45536d98b12e53cd353b4d4bceed4b362adcc8905d3e557c1b92ecb25e4bd586070a35378d399d22a4cae659511654ae5c4ca0fbe11203faaf8f099126e3bfee2e165179e13504ac075324bbd863d00bef357a96648aa8bcef1caf53a91477cad99c21eb4f0b6cd78fa08bcd32c816629d2bd45e4353972e8dc5d5f73012af44398e9f6cc86a2f2e9096417ac4378c7a1edf13fee1a0dea1efb112e2055de250b3beaf039d1bef5a353b52cde10a869eafb2643444a9cbacb6d51f780f519b8e6178efba8f7ef31c6a44ef5f51973bc1d875c7ab8b9)
(pk 9 28 0x4938fb9d2281defa314fdf354bfdcf88cf79a6acc6beab13896384eac3efa4bd9b618756fc17b4aec7d195f04d2ff7a9b6595ec2224dc834fab429df2b1dfa6829727ce2ad6bd2f497782df15397e05c59be377187ae9a93737986859ef1c152f2dfb0914df5387aaec5cbe0b3bd5151f4aa84165f479ccef8bb7d8477cbb4dcf7d8aa44a8b0a2c5d7471550733f6844a2c57a70a2b8c72bea210b956192f1d5391ebed7158bf9b0890a49e7887d45467661a0577254a3f51a7deb9ea2ec713e578d8258a53e5d5082cb536aa29732fb0bee5c463ebcd353b3d2f45b8ccf2f9b9ebb328d85af5538c6ee6398e6af05ed79325317cdc71904d52f536cf5397e5d216f8526bfd98ee99cc32cb2e996fb1b966ae0cb50df091e0e7ba5e4bf0fa86e2ee58d835ae5624fbabc8917dea2e57aa95c54aec5f2c57fd82f30b915f1ec359)))
(br 109
(br 117
(pk 5 14 0x1b3418ac8a2a7fece7b35499be15b6653351b91239cf472906ee33)
(br 190
(pk 7 20 0x7327e2b381e97b35e5c889418acf6094bd67ef06929b4cc6d3e9675caee60ef9771e7bce6592e59c3ab3a9bd5dbca5e251a2e6fd18a319941129be59153bfc4dc1aef931bf540395caa3d67d99241104ace5958bc81afa225cbab1d9be8b13d2f6cc5ceebafb)
(br 166
(pk 8 23 0x563c7f69d42394db1634c69bb93336ce39f20e777b5e516ae38ebb127764a6bbcb53c95147e562d71980693392e8e769722c285d240b9ab17c4d4369449421e3fa6b728a8945c789c81fc83694224282a5e2c8b669be0b678952667af1c8f5793ad749ed075f149bd76c90a928a2461fdad43a66795715c2c18ea6062244af204c1d50695b8334c14ba724227889568ed4aee77d46336bc4113c9956b3469eb137)
(pk 9 32 0x3ec590e844c183b3de52fda091a00f933725164cc5c83112d7ab4d473b51635331ca092489a091984d7225fb0a6bd266d83e9916f2d9a94bfb3974f514ae4745261bee3cb321419c4b2f237175700993024b8ab0386e095d089081ac8a6368c1da3638ba2ec4183d24c0daf388e5e987d2e078344d17da07c72977e26d6a519288353571c4bb5edacd9be2bd9964d47450faa1f1c8fa8b07a8ca6c895305e8c4f4591a44546078ccd4ab3e3f6090eb5e2240f5d0df936382ec64710892ac060bb0704f63a7daf212ba4c9f29d70c71123b56b352f176e8231ffecf416a3198e2030224b8918183f1e51bed5a333ea2ecee33660d638a5f130c8432044b8f67f6f2ee45b766ce0c936f8fb671d8ffb9f930c66a315c1f3d59b78c3d7c4aea330c34660759daf2cc6e74a893a34f9be224a31120b30ceaf22a332503d5))))
(br 97
(br 154
(pk 7 18 0x3bfca9c9f3c9e7bf0b0f8d3bb660d2e1e98cd348b66bc7de13f2c330aa40bad98689f457b9021f78d2eddf172dfabc693f161e83df21955da39550598d5a718e46a4544faea34daf29e20bec17b6654b6e7d3b9df6bd45b33ee11f73deaada5)
(br 175
(br 91
(pk 8 25 0xe5ef068b7f1ff193deffbec845ea67efb37dc1aea8972065ca533b953609a72887e2c618b58c4388f2a2686d5cc4ce4a78e39bbc2d5b1cf35117b6e2ad174e39495d069efe3a4ab614a4befbe0a6490df62ad46c30afdf1666b7e8bc4bbefa494139751eec3089ef371cc9ae2f3d0684d8315bd4226c4a2fa753645fe3e6f9ce918f8e60977a8729b5eda77c941f7c449c47544d88a64a05e794de4d1cd413be268d69393b)
(pk 9 29 0x3527ae959a8bdeed980331abddf1ba3dde3dcedcd9a1a3549a7c84f52b32bc0e00b4bbe63778031a2bd863c70b77da516df2eb3d66b9bcb970835eb439a6815e8562e522b3db922e6371a900c2d9eb4b37086d18df0afef6e5443a3ce2a1d4d9cda459ea4eda691e0c80d46370b29801acc94d3ea1ee76017a8943bd2c20e7ad5920d352af34b5258f79cd4d80958a0ccc9a634d4f443acccb7169a0b353439ee72803da5312c97a9af1c54f77db300dc8f435f5348dbbe0d95974d6d7298765739a2d4e3d3dc5626a463c9104a9ca096fcc30d82b26fa877b58bc3ba1cdf39ef0d324ecdc7a9d9410893993426bbe4cacc694f8409367a4a753c845ecce2b0c87a03ed556110b900e69739ea2ddf5d29d1e6c0dfef92d9a9d84c6720efb7a94c1b191bf24b34e68b1d9eff62bd8cd7a6819ef5a79cb0d19ef10fff0020ed5e34f35f1ecb30c84e82160068ce324178a6e49c444cee6f6694f912440929b00a8ca365e7a91399c64821ca377ffc1e83e05c99ee77c8c1922cb1b5a78df3bfde9f1cacf4344dc249a9906915706ce277d4f77b3dc95087d477f6ea1d5403389d444b978e1aa6f77))
(pk 9 29 0x30b930cb7e1e9d444a871c9d8b88400d4e2256384fa4277c873c4a06d96e310f795fa951bc6e4f7a2d2396f8dff1ca52eef9beb104596252ea729a9b7a91e0e49e85e89087a37c893bdc6d2198b117626fbc62eaba8c98a6f72db547155569411777c99399555e1cd8882ad67894e684716fb4a9cb154a44ec163fea26fb96163d34541f72fdcdf4789436a356d9a7236e7b729b4df0bca52cfdca2ea8b718e68bc1139e6fc98874916a705e123df6c633386e7ca91ea3a1c1cc898b31cdf0efc729e20b35df23cc766bfe32e9ec4df2cdc61bf17464f99ee3753088931cdf0b1c6efa0c162089aa2f0e37c7f0bed9a752cd4724fb3bf466e66b3eb61d4ab1b106df4fa9d46540de7d0e335be28363a41dac60ce2a505b92e24b7c44a9b50e269a6ff9df2a9f6dd45ead7d8d372208bac60bd9a3ee110ab8876ab6af29c34dc8968d96fb6d2df8af51b69d98d4455eac20babb30efb9350c9c5ea61a2c01acd5708d)))
(br 103
(pk 9 25 0xec16f533cdf85c2e63a0dc61e82c55ea3d4af4f2c2ee2865aee9b19ea69fb3d5be3bf20ae288928bb8c7f519a0d5a0e2ecf80b53b4ecc66c51d8a9664ccf1772f69f76720d9b5789e5354ef0c5275112fbcb2ea9bca2eead32c94b4f937a8bacedac3114164306d48160374f1d974ea7239631cfd889f2a271a946e3356ace1dedef05cdda89aea6f51f732f36560ccb335a79e514cfad165acd9d38b32641ed3c9297471d9c448542a224a782dea20a9b2bcb28584529f37c4af3a6d19b5a433d61db07467524d9b06e9089da77f5265e9a5c51b0ed171c59a77f61dded2585b304987369ff533657997b33a959a4c6cd95106e5df2a4766f9065cc6a75936964cf2e66b91525fde4bce74d61ad0eca30ecb9122b49ae869ba892245cb21ad492f3b0c844ba99e5d1048acd8ab13c567dea67b7ddf44cdbb2a21297331b)
(pk 9 25 0x56a8e0c449752a2f66d78f7157d976bd9a619ce119adadba2d9e5f2c227e2765be0fbf735e522a63a94becc836fa8d9a6ae629bf6657d217d49a6cd81c32421a23fdc2b96cd8ab32c1dae5f908e6df3e2a64894ca40d4595a34f868ecc30bb37e0c5242cd03e2240efb2b9594e1aa366c0bc266b7cbf213d95df65314c890915d47b4151a364195d166b6bc76f7519a66ecab5cf7c52166e925ec2914919352d564b1005ae6a2bef0ec20e8e49cb7c8b2b147a92248f51b58ee7795f73df143b3977d8adba49a824d32ffb02ae6761e9be1ca4a10e9725334bb859a377ce18aa2d270906ef1a0d351dcaa5efbf7107a687cd8043a288a978eca65945e78688b2a56d2da3bd0f9a089ef658cbf7c532c254651a9876558af1e7715c6db59b056ae7778e2be9ba438ab9ccb346f6e504a8c4494f1cfd8ab6dd48551ed6376ae538b2fe4f23be2d465db734db4fa66d297f67)))))
(br 146
(br 120
(br 102
(pk 8 21 0x1cda566d069c9bee38284d7d87a0b50e72a3ce2c8bb66fa94f54072a8cf6a879be2b758445701869f3952a897e39082c346e01f90c63fd08aceaa35412ffa8c072a66f76552737d7466852c9f7a5ff4f9c6373c7eb1ecf5571640621f3d69de468e3da0d750a7078c8dcea16087c6d52e3fc03fec6ed65ec6e63573c713a88dceaaa1a2b2e2b9551b127ee7eb69a17aad9bca87bc6fb3ad14162ad3939cec6488b9c46ef27b5933d57682f2f66750ead965ff88a8c2a51bd815e7ec2f554f4fb577fcd7ea25a9cb4da87e2184e3d39a6b4c93d5a78e509f0653b7df6911655d896debc5)
(pk 9 34 0xf7c20b39198164a4886f934a3aba4c0a1bea00a876cc4aae1eba681169ad4ef24749b5ca70d051ba0cea4734de526d797a59eb8a0184b5705abc4469c1660ebaf51a45409cf9e15d13d7667275213d7cbb9be12c355c8af2be2ebfc092712da8817ac19be019a6c297bc89c56cf6bd18773a95e190783dda4f659faa22a20f2bd5c69e731bbac57c53aa8fec4e0b49b685a777197cb8df0685dd506c29f229a65f777a8227fb6d53ecb24ff39d6567fc9cbec63b87aeacc62723bfef52f9ebbb510f5a7068f5167fb7672a3ce6f9cec6134e5641ef929d455d9ac56274998de51ce73fd7c39f53cd397c0a729c643ff071ce0e57e98b314fea0e7300cf6432229f4d9f35029fd4a9f8a0cc325ad3c84c567ad3d58a9be7074f9a95b007127b00cafa30ddf3824d7eaf0cc72bcee932f972ae29514615ffaa9dc2b4394dd3f39458ee981f39b14f61768fd4d9a8d8931f3db4d2bde427a34f212c91d440998d4ff62b9ddd45d1ca2531f198cca0c0349981843da9c73f))
(br 116
(br 54
(br 121
(pk 5 20 0x83f89ad4d8062515831f0d8fd7731d08fd4be7f86cbaa2cf31b09dedf0515)
(pk 9 28 0x1cd855d4e19529af380e953b7333637c92f47847f656617388c75be3371eba298ac2fa87768ee6aaf1b55ee3319ceda7198c729befa67bdd1c2a456d11683537cecd2131f0b2355e419be2b0c9ab128100ca69c770c71872d0ff673b990642473567bea2bbb82ae7e457638f0e331c78062adea1a2ba38ebca4abb1a7b5c56ba888d0f9f18f7d9a8d618572adaf5e9af836eecdf5f0c98f8b40f15c791e0103e019c66315c017b9aa455d806d72a7d510a98d742a5d3a88f7857cea716ab610f01e10f73bb84d1a3e89648a515f89bea68129bd64323b95c797544426efbfd46a747d1f6990d42f514a0d4d8549fe77d9326f8faaf0d51445cc7199975ac1d920bdb3cd3c73ee49153e6a592ea9c639be57ecc17f91ef1e33779abab0f4323a922b40974116edebb4771ee84a69bea22556c750688beb18a51aa76b999dbe5966e10af42f2c2a761fe870dbb5d39d9b1d35741118ab004baa1fd5022a63e2d093f4545f7d6d7f81be41bfa7198c15846b0d1551319c6743bff7e2c20baf1e4a9ca1d7c5be03c6bcaf95d075ebbb14864a678a230667874a9446412f1ca68880c1a934fada9ffda51b))
(br 98
(pk 7 36 0xef3f5e4df6ac994957b3d020082259576e7238a7af9ee718a8d29b2b6d0ac28afea73f861c3cd0117b9c017869234f638dd80fbe3cef2adae1ee7e0f13dfe3fc4f453655fa6fc536eb1bf00446f2fb7789d5d8227bfab6c79d48ed73fda855863a3dfbd1e1229b8f1fa03004d50c74524738cc315e2afed2670ebadac2adf60a63758226b1b)
(br 102
(pk 8 21 0x20c866b04806d79f8a6c18131946f6e516306a7632b49f418279c15a603d679c322ac125976410335a87d3e1724fed2803f9cfc3f17673f59fa559afec0c98c06e3e687e843f30bf5cff7e4f3b475fd84466fd803ef064df9d1ab0e3e7e6a3347bbd1bcc60935f41517c407ed0fc289e85c9e61109c6ad0d41b5e2d3f050160dde0915f5bcb68ee240c85490d77964d36bd064273f97c4a09afa87e86f1396445eadcde6381bcb89fbb081bacad7895)
(br 64
(pk 7 21 0x5d1bca6caa045a1521f39cfde7df915e222183e29bae1a559e751d82a045a7190d11157f10ab0cc7c010480b38c2addbede243199de3b19f9ae7b9fbe835861f968263c3f1931f35e70c52fb74fbd11fd1ce387d05def88031e535113fcc7c0f97ceed77d98609eb0afbb2f9d0fc1e53)
(br 166
(pk 5 26 0x38e3d10e63e7758e8ab31f40802937b6e24004a84a0ca69c703ee67deb840df14445237e3f)
(br 190
(pk 7 23 0x218f1218163c4fc8e08b6b5c1309bc5ae61f9afec3f530d6e311ee65478e121bac29c79f9b5bbe820f1acab0a6cfce671bec5608be2008e6563d026b23fad8f9ce340be20de4c90c5a88bec2ad663e08b5ce77dbe2d7eb6d23c023595627a359f15361fa1bec018f0e78f3feb34f1b485cd86176d2197cdf8fbfd091d)
(pk 9 25 0xd02df56adcdfa6f90ccf74d29b09ca87368505a8304f5c6b48ad3d11219f4ee549d4bf39f6e30e1953f0af5a04be0f0d7f6c307e5f4f9a90dd7ceff02b4a8b41f38eb18176eb1f83dea88824c2671dd04d3cfb6387e33d43928ac1fe6971657c5ff88265362fc5a87298b712f0ccd6384d31ff40122dd33911b8e3d5d37e81e2b5779a810fda9dcd686352997f69ee6f8ad8c6697cf73f30b8cc69267fed361a2307ecd2b9a82b5c1313cf5a6cc6927188dcc54f867e99e1ae6c73d76d28e1be21ff4c01312e9faa10c76cc131411a6a5f49377ce61813d0985f283ce173c1794cee6ac34d94da4ce6f8fd04d098cf556b9830ac73e2416cd84dec5eda5a7cbc46e675238739a8819c7730bb0ac5bc73f0e663955f3f58401058b9d5b48e1a1785424a67706ff2069f9fb84560a08bd4198b6d791ea0f765d07dc176e317d4cf3aff6334ae7ea1c15a68e50059b118b82ccdda29af8e3773f4a94ec62995f5c782bfa8d6a6836b98e2774d020aeb2f8fd89078e98ce329)))))))
(br 175
(pk 8 38 0x8b7dba6f79167a0099bdf1678e9e572c2a7632e2e0c1dc883b99d3f1d2f128e74e04d19ee527bb50268ee44d5eef099be69be2cf539561e73346fd44bc914bd5d8ad9e89a4c9a62541bdd855b73f50db3ca78625cc469789b2229628b42a36d7678ac4af76137ce73434d9166a9c17b99d44af7148b43672cf29ed73a7f87bcb50e0de72e774cc7c5a8329e57b5e8c914bef145ee71d80269a126aa1d99fd4a2f4b6e57ba5e2592667038ac759b34d4d965c47384c85685e356c162e97c8b3394f7c5ccc322876d673e101500c8b9ac92f1bf538b3d66937e91e66f79f816268d077d5ee4b5382c5c4586c0f66c0e1e9c8ed9e59f5197ea4dae6b350dda519b9b4fb8f5d2c5dc17cd1c69c43ea32ccaf73b6a48947e97bf5268f0d535569)
(br 121
(br 160
(pk 8 26 0x19e4786b8c77c2cd56cc60ad2aa9210c68f75a251ce35cd5b5362fe799fd3518eaa9dfd43eac927f5bb005a554067396412aa6351b7c6e335cecff537c52889fe0195e377ef78fd771297d85e39a9be7b2cb34ff31ab651851bb4aac98e32b972a5644f77ba617b10448ff89ec08eec00c664c0ba49f05ada4459c273bf4b23b46f499f8f6c4a4cc27ed2ee0daa77e9acd071bb9640e358c92df035c769af8fa8d996e70c27ce176d7ba6cf7a8598ddd8da3caf6b39c2acb273d88e3c985594a7d55d31c6e2279becd24d8c6c598397c7bf52bd4c3586dee4971611d1aadb35af74dded3490ea6d3e29b7c1beacfc5)
(br 170
(pk 9 30 0x3b98f085eb60a8d9c78562ad9861935a7c6ead05e4f8d94fa7fd228ec30d87f0a8bc6eadac82ca7aa38d9eaaad8bed30fc8987ccfdb24be2ad39853ea6d62aa2ae306ddcadbf632f95ea66158a874bb6590cc259a76df50bae390ca6aa624a1f4e538da5dfe9141667ba6a6fd4be4bf69a6aa4c22795eb12cdd331d4db4c379115e76d585d2cac490ecda0446a6cc34fb1257a498f855419da59e2817a44c2e38dcb2ad98cbf9a6d1518f2cd66d57a0554a60b32cfcda613556d54af31f4f66fe895ee5f001cbc6cdaaf408fdeeeec48fa2ef4f6d128af773193e5438e92a1c16ad97c07f136b2c1cdbe19aca6cd56c785956bd81c5963fa8b2fd0031b0bebaee6b05aa822f7e9e6317e059af52992fdbf656ce9eb24bbb121a7d9a6157e28c297b8e2bfe2434fab4b27ba58959aae2be4c629c7b5855b66894b8591c7b1611665e36ad0bb7862a2cb155ec7c682bc57d882f2c11158e9a6aa9f678d2f98ceef556c2af538f126592edf45caf19915e74c63f25feacfa712ee9d4398ef5bc7d4d8c3c2cd48f394e53e129ec3ea6d5b29d0c6ef0faaa84f8a0b6797cc6df)
(br 91
(pk 6 20 0x2bf734e3cb151cf4e360df88348ce7ef6156cf098502e6857a76edee7b628ece6cdcf315fa4e6294e362a8907bed9ab238e1612d198a678dd51fa0b1af71ded36d366e5f)
(pk 9 31 0x91570d12b4835df140ed38eca7bb325cde3bcbc5754b3768cca092d5ed2ba63150ff63c2496f8506482f2c86a22e730c0e5f1282523ea0d3bab4b37e9f54dac5af692c9bec2637ad6c495d568ac8f34ddb9a2a6f9648c0723d8a097a81d239a935309a922b50e5f48806c9da4cb498de131592d85755e6dd341bcff60aef689a2bcf4969161697b82d5e5f128a9be531a824552225f5a30ee35acfd539be923673b6853f47d4fd38fb63246cba3eeb8451afdc3e539282f05876a8ba66f7488ac1ff38ac9f26932278ba762329d5ea6ddeee06c8eb62e851c7c234bbd745436d3007578d15ef09d6c69b8e06cbf9ddec271b1c97ab63a59056119b18c3f4eefd79b5fb5a2ea4a455b31d4dbec1734e706e4ab55b05bdd46f1cd331d559adf19bce0abe4f85463b7e49622bce8941125a7c559a3493f0cd761fb779def8ebf141f9be10331c14d05f1cb03a9b119c71bf6d7da8dccdc7783525b4fdad628d836b2f0c1bf649cd398fada7efd965af39b583bb68cdcbe3ed665d0ae372f1f97cd64be9cefce1d9766d8f30b9daf55051597cd659f5cf))))
(br 103
(pk 6 18 0xfc0bce71c46e47fd387fd3eccbe391e9d5a9d08c3d587a21a3fa498594edf6367a8c762edaf5)
(br 111
(br 106
(pk 8 25 0x2b8ecfb84f5f8f74f67ad20bc57598f72d775185afb1fbe283ef29422479a7a22696a20daeb916419d85074cb548ec5582200ba6a6c15def8c7974e22d519508d4c3b1551479966a7395cf4ba0a8b09162c2d2ef2b8c91d890bb8f986d3d5a69b5e504d5062a0a362cc97949a942237c54d9cda46a6b3894f6984e659aca8c48b6cbd4dbbe0c1491804532a0379db55dfafb38fae36918a94e94346596911cadaef045a5f13ba880228b9c78a89c83d729dbe44545ae6ce70a37c14344a04b6e794e2c83739c57c428b38ae838e215c34e60be3ca6d26fa9d6511359b3167086e58ec5c15dea5c5)
(br 100
(br 102
(pk 7 18 0xe71a33e3ff5d589d4e683fa4b051718c9c746824d528a85a32a095c1be79f6e7a70ac194eef1397037acf646ac5414ec434200c5a3acda8c4ea2ef3a9890a21631559871b0fe925be931577b5)
(pk 9 28 0x1b968c16f718ff86d7800bfca8df12b2ca694d460f0e72583d96baae6cc3b467665fd8932a2aca6ef2bc443231c7b95353a8ce4cbae77dfe9af1a7b2cd04e3ea6f3b94c743288970c6153b2ee59ee0f32d5ccb337468de72a6873cfe18c61bc2eab9ab8df653156518cac8aecb3551a9bd111d9cd1bc74144a770c8ab430e565c73a655c601b2da6b14767885f76446421a0f05b9bec558af5d1770854378ba8656ca6e9cf7fb497381686659d10b5298e387f4f75390b8e1505befbc5c7664d465d7d9c717cff129ae7aa25313c10fe820132ac7c392a1615ef24f17c31ef4ecf1566a50e27bbfc31d817a1628378d50d45faf1cc8b67b8c718d0ecb8f98f81f3fc1353d2a7385884e6c5ef13ca62825d2e18f88794d0a89e0f658e82ca7fa7db12d7b140fbbce3957b942fadf8d99ce797c7327ab94109ed41571c58e30de350bc27d3a8871f7c2536a6b20e5cb50ecf54521e27bab1746f1294d93d38dde2a63ed781e3220da8aad3c39fdde195e93ecab97ca62e2addf1135e616fac4847344a6395f174e894424e618b6317d87d161aa329e698ed4e5d7d858f))
(br 109
(pk 7 23 0xa8ddde93128b85733e4dc623c79caa469fb246e3b6a255d9fac62bfd8e4963b49576a691edf24ac46ecf15e9f13dc8bb3d7d9d6b8af2147b0c0d637fae91f4624cdf67c7a986e926a53150a0963c642b11)
(br 159
(pk 2 1 0x697)
(br 85
(pk 6 20 0xc1727bf0ebff52631cbc25cd9de07a3812664fa5abb1aac8169303caa446bff4bb146c3ba432198b83696a6d7)
(br 92
(pk 5 21 0x36fe8ed69e32a306566c207d162a6b352bd89536f77d81cc63ad7)
(pk 9 30 0xad8e331aeb9ce71a6887aed38bb24539841357cf10f803f1a4458d39ef9e58b7cd2840f9df26ea7786ce303fb442d2e7a31094dabf5ccb31858b137213b3a1d9727cad24abc370d94f26c55b4fb09d6b838eaf02566744f56d87178613adae39185e5e00c5c94e6347141aca9cedc33a9a8225d62f1b06b0c5d7166ca6853d2a3629aa711ac5d315019865a0aae848018380401abc0715a320c6f8905bf17f89236522c5ee637795263b9c364caeb52c22305fd984b11a73fb9961271863e032a07b586aaf31d3ec2eac8e75048dc73cbd27dc1106e0ee351927bc54ffd70f7cb1a784f5461b13d74a1dc607d0c71b9e9b0dc09151b4440120dad46578ec951cacb3fceaa28f6e551e7aa6c2bae2d6d38973987447b0a22ef03d69eb1171d23ce53b24a6a36a2554603d5ef70df5c3ac67393fd0dc5ddf8a001803572e698033721054ec2bd9930ed6600f3653ed16823fa6a0724962e2037accdc09cf1702638b4129e94c269b143132fb2339e7ccb77c99fa658df9ca89e74018ae5da55d98d84ea6a071086b5e729f1513c11679d66d227e9d8b3db06c51b20dfafb658dca0bb207459098cd546b2d719)))))))
(br 107
(pk 4 14 0x30fea9ce5ae71db5ce3b7a86c1496cf17)
(br 91
(pk 6 30 0x39c2a09add9f50af2dce0bd45469786c4d2cd064b37d9e29dc7ef2c428695ea517f683575fa3738da47e93)
(br 88
(pk 1 0 0x21)
(br 105
(pk 5 15 0x5f4892fd59e1e9d499ac8b0a1ad271b14a66afd)
(br 104
(pk 6 20 0xbee23b1e37e11b98664e370ed3b18bfde093586c6fb0a4f2c830a1d1a2566cc29692cf)
(br 102
(pk 6 25 0x23cb3fd6338f822d4ac43889bfa2bc23ffec553e6a31839fa4a5d08e84019f9c40efb2eabb6bd9aff3a8cc3d6305518ed24164e930357463e716616fd519d66c4296cf)
(pk 9 33 0xff9c45b7e3c2b571ba04d5bc31d1cd96c7376011cae95e292c45242d982d13f0f58c6318c6ef723e889524fd4e3b0f59e4bfb4882b223885f051db2e3c8aa22f96a9d862f9c73c7a9a536ba216ad2fdf523c2e9be7f98689f8dca396253f4ac013f47a479d63154880c5923c8f37ce31d0efb8022b239fb1a44d44a2af64781a5f1bb9cfc56c634f25b1273488e78bf57ef785f610d00d031ea272cf37c564712bedfa7f8e8df1d05636917ca9bf1c8679357dfaf70f1e3d8c54d9929ce0167b35beeac767e319d205fa10f3512e583d37e19930c651577c401e58031e08abb18c946e47856938ce7334be0def7637c4032a1fa5bbc6fcf610e5c8c440952454f7bb589be1d153be9c8644d7d4f1445023700c5a7fa4c72c6fd070cb66713c4ae569e5f058f3fc7b83ac6567e5471a58555d9e271bf0763e45fa163188f3fe9b49bc1bf9cf12646ef88a4f651fd00c0e619149a98be42333905a94c7c4a831ba4c7f464592f1aa272cb0cb66275382ca6c291696189605e70912f7388c17d48efd37caf3d806936b)))))))))))))
(br 154
(br 106
(pk 8 25 0x18596efbbc07cd513c43a34173b9e39a5ab4bea32e2a7f91c5384fe7bd3f223bceb6e598f05b9e4d0a929e42a644bab8345a25a8bdb37fdde557c282e647e6a89b46b1cc2a607096551ecb0b89b220af961beca754879504e8d0a97351577bb6653e662da55491668a850ebeca6812f92d9a5969550d7202c5bfe7e3fff64b56bb8cd12c61a7f34cf6999be33c986689cf02dcde3e639e7ef9cc3b7079220e669a7a04d57e0acf81da4be7b857d7ecf8fcbe3ec5a8dbb21b6a04773a530553623105f6efb3554cf5f88ae4c335a51cebfeb)
(pk 8 31 0x29ddcd4ff4f89e8b51793a91dfad627dc824ea4b33586cf13d5a11fdd54898e5f1d6d299f5de1a80fd619b62cf398ce8ce877cb082bdf69b435c9d786a72bbdc73d66aa20d5361053198ff61adef46eb61a227f8a8748e07569f4f1173f0c35f03db36130f7bdcc60a273fc547f1627f0b3cae257bbac512504ee63986d9a227f98c1457f4fb71cfd03c164740ebc05fb13d7fff0bf16f31e31a7d9eef2f9f6947fe5916a31843ae40fed00e75fa6335753fd17ff3bcfc72ab445a1cd1a52fc5f2e3fe7545ac51af917ff471fac3770e6c34b14a732bbefa7024773c727e2e8b1cdb356d7cb261809fd499fb626191d2f15678fc5c68752c15f4d789e8f5392c576d7f7aa92ce6cf13d022bdc7b46d57b599afb0a01ebf2e397deb5d))
(br 106
(br 121
(br 160
(pk 8 30 0xb2b338b9167ce5505a1c5f1f34d7c724d129dc96c2cb7bb339b7ed8e7139bc7569729a64b3bb0941052c5c721b5e0daa4f130d6617f69cf78b32c9d9b4e8d1276b9f4d02e69a90d3697dcd6ca31d2982f12c6a5d964013c55585ee12f6b0bddceaf9e610a74de66d5dce7897e193768f518d9dc4a3a346ed8e3b3c44a771d49cf2c42bbcfc92f778e9f388ed54e4be3959adf)
(pk 9 24 0x1b0eb1d552f1861bf6725f03c54b23bb4ea4736b6292f619e2432cca458a5e573ed87b46ab6614f97d273ce3806f66e166cd632360d3ed9f6276616f93e25a48df5cbfba4612e51ae4337f58e721a54c2927736e5d571308763471721ce9921d2aff8b95861f92dfe39e64fbda09555d0e768a92f15810a0eb7c12504ee19679caa9ad8a5f2c54ecf445a69e271cfd8f7d8179da7c9f5930c5972e288bcfde6417a666921d4dbc3659adb5a69be06f5997c1ad39b151c6a828a78aa9b25dacdf74e35b98875a0cedf9c3a1b391cea522097baa8a9acbf4628d5bce153f46cee712bbc61a9612d52e39fada4f33607a8fdce7cd399498101d74717b86cd677554882abb12b9dae09519afd9238abf36b9c6a76b9c1f3512b084609353c645fa1d922aadef))
(br 123
(br 159
(pk 5 13 0x19a270dbec967756b364549ef6d4fc18fa73699decd1f88df6098b)
(br 68
(pk 8 26 0x733f627bc26a3059cc96db9c40bcf2e539fc761f3cd394e4f85ee30a8e9ce5ff41985a6efb2df6cf66ecc34ce8afe43a4d0483696537fd2f7561e8bed23c47b5eef94cbe18b3c8b91f16f894c12a2f65c90749df48f15a8c124791e5d25b303ca757169565bc320f9cee761d0ae5f0ba65f81c127715391ca5b9d861db6a1074e7e55b4bc3a56cd89c967f8f362ffa0c1bcb6d537a8ab827f39e2bb908b3be4fcf23a3f423df69b4bc90ae967de73dc3625f39f58a8b8892f212cc42e692c30e3bfee7081986e663cf38a721b2151876a2f65479e749005b42b7b1182357070da8c24f2efde3edc4e661920daa476399c5cf4e790883654848c7cd11f4fee79532159)
(br 208
(pk 8 28 0x3dc41a5e2fde398efb94cef9e572c5c70ed6c17996e2a2f28f09c8d7d3f7ca73de7d64ef4273afc77970ce7207618f8f39bb0ed8a8329e81cb35a7cf15197e0e3c59db3dcca7c1ccb1359ff67db50e660cf1493bcf4eee6738db09cee25330b933f6e4961f91965a7d119c452fb31dde3dbdceff25c9f518a4f16bc46717db59cf840e17ad97e1d81d09e5860ef7ed074b81ea69cf1179dee41520de0efbef30dbb3593204db32c80f465fa7ce54df32151b6df7285c2f4ea377d24ef0edcd3ec525f91c5e5861d81fd99abef6ed45ea6f6a510e078fcd6a1d5ac3e7d30d620092db34fb09e55ca71609a9f737dac8f7c2bf19693de84f73bc24d65fa045a53614f987b4ab)
(br 215
(pk 7 22 0xbbbec543a5e4b1598e2681c2e978fc16db9c4659734d3b4f973bcbf29e4e4f968a7cbc9654151a716fb3bcd99b6a1d1af7a5e2d153f0579903ef7087ad3cb9493d1fe7a777329a87f27bed39dde3b1d7d29cf2748b2e4279779a627ab5b7105f6b126b6927a0bff82a5c66f9ef2125a87618a7c24b2c8ec8486fb6dd43b9)
(br 222
(pk 6 20 0x7785ddedd9dcf129e794db6ab5f6c259a78b4fac4ae976a1d87db331c7678b6ebce3855c419c24865f9cedac333ddf8a4938b9)
(br 236
(pk 7 22 0x2e309771c859a09779a6da1ba70ac1cef024ec2e53f0672acd876e1a7c4d0bffccb1e2837d94fccfcc8573d169f6357de53c8dcccd61b6ea1fc8c25c3b171d21b68243b41e59de366194d43f99210f7b6986a713ed998e269a6e799d8bd43a593ed7bddb7536a67538a5f6779d90f4d0a9de5df799fcb17a8711876b27bed2997e77cf)
(br 243
(pk 6 16 0x1c9d1cf389c61ecc763dcb9ceaecae69d99a3613bbf8477e5ec339cd30b335a85c774e399de4378e767111709a60b8881dcd4973cf4ef42157253f259)
(br 257
(pk 8 21 0x9f2a72ef1ccec5961573df69163b299dcd58a575130ce7346d1dc588ccfd995ce392ce8b265bbf09dcd4744e619de76f1ca795c3b6cd2f2ce6c1846841395c2b07ef62bdc26b58e79b22ce4e98699d2f1ca594f50e611d2bbbc0f518b4ee6a5f9846d9e94e7c73f7b0ccd9849bf7e41c472cfbbf3cd350e619cf2f38e7253ab8e54efb38e9609b9e73b30e53f2113e6b629734d3b25bec7e72a1fc85f695606fbd5a9f29bece3ce667d9e79de96a1c86ff9c72b896c33bcb2e473b42a842a39857bc860ca7a9c7e61a5e4fb584dfb3bd2d4380ee7cee5)
(br 250
(pk 6 20 0x1a68a8ba4f930bcf3b533e27e8f72bec36cb61f14e5fbce7c5e1d17da6676181b07720da127c2bf73668439fb9d80ee59e46a1c3ddcf9cbf213f)
(br 40
(pk 7 21 0x1de5db303c8b4597cd569c408716950879fce67e2f3bf0f9df5b0e385646e52e97934ef79923cfbb358bda91381d2456e98f32fef619de84612ee4f29766122fc87a0092e7d442e4d32de5164597cf3bf0f8792feecf6cd2585442e4d09c1f34e75f8572e597239a1d35438542e45f3ab7bcfc3aa1de44d390ded)
(br 264
(pk 7 23 0x19fde731160c739c7569c8ffbec472f73b1cf667bac91696679c5061b36f78575f3e117eeefa761836fb5f8f7da84e7778acecbf0481e61cb3bc9ae6490de7b94987c6fb333999c1da9dcccec3df0bbeddfff23dc4a64961618763673b96dfc88b1d8e90b6677cf3bd2ce3985645735056764b0778cc236533bb6fe4efa339d7e4f86dc4e71c7cb0cf1f)
(pk 9 22 0xbe11f68f2e1b7781ce47ea31cf9d2f0bafcc2d30be6cc39a1ddb4e4213ee63f512ffdc7385b34b077089f2acce3f4bdcc7377a5e1d1f87655ff4f83825b4bf0ab950e71e73df6615533be795c5ccce57969f30c58549c2e962cbdcefc253d3ea7cd8a6ca8ec8e9f0b057bdb73881e9763bf1c3779637e811ab8bef0d94f2350e77bdcef2f0570c879ee0be14f8eceafddf7a69ef4e1b187bc1c2ae52f3ba87cf3bca797b0c00924ecc3b972cefdcb12375604bdcbf7927a02ce8879de0bb4f0effc2361985ca874bc15c23617394ef110fd4c71c7ba8d9b4092c23921b2afbef391efde333b988f72a4a9d439d08dc4ef6194cef1bc19c23c215118a58a7b8760fde41f3bc669b467bcbca79de9677733dc5c4dfb50e6161985c87c7fc92f25877951d86db54e093b97e5338f3b679e6ceb6426125b8e0ffe7b9a5ea1d4d82436cb2ab273b0c45b52817b89dcc3b0762987ec56174b0a8d94cefe4f1f))))))))))))
(br 120
(pk 8 24 0x15f0850d2fb950eeade19cd06f1c04964bbc77e9a47a175d39fd82ce7a235986a387ca7739ed24e6520d21152e9ce14524d20d8ac712ca3cf463bf4c30fdb9da7db505d2d9a3dc1a889e8b149ac3083c176fce19d4d8ba69ec59f36e6d1e437e346793890967edc93ef1d51ce6906b7e0b854fb58d80abd9c9ac02c4d1839f8e8bc219de3f8a9b1485d8360f38e5d786c504b39a341810e541d54aedf)
(br 103
(pk 0 0 0x0)
(br 116
(br 159
(pk 5 11 0x26f38099783da830586b91ada61acbd2a04156bfd04e77cf2f9d8aedb1617495d)
(br 68
(pk 8 32 0x1160bea5de71c46a77973625b3152d655e37d8b48e3369b15b2eae2d74f624578417d4bba223bc0893e7f42e8bf76d8f15dcc9bb07c087514447e920907249bf08db4be3f17153a6ec548a158b0818fd1eeac8ef7a31f6f8f7a7c54d66f92467738d85436836da53bce72f85cff35e1a9455b32cb90e8ee7293dea28b2ca9b21a11cc7439976b1f81e591e2e649921a9fed441220f3f69b50671c749e2bc09e4a7fe8d6fd40d28f1519521368bc58d)
(br 166
(pk 7 25 0x3849d0ae3dae03c08d6943baf168b874ab9a054acf29a979dce3ba0b1239eb95c0f8afee008b47e4bcbff62f060e83bf688e393c66bdd46e62d7d80e3b24fb2e21a2478b0d7eec1d1ed716b52a53cb53b89e5204c442ada091b)
(br 215
(pk 8 22 0x47ab9dd11409a81c72e76f91f3e08824c322d8e209716950d0a9d11e5fecf7a1cf73dcb8cdfb8382cdf9781a72d341c6c1a1df937c74362e7e7b94d9cca8ae2a2bf3a22536b3ecd3c2bd58e735a05f688c7eec487a1c8f153f14e8c74f7da35a5e8e20ca8b8dc878348895906df13bf4ba152e41c090675b44fc79be3b23c585745fb83e17a51be3645b3d09e3e5190c773b39055acb854e91c73da1d8d921cbb1bc8b23c35977322d8b2a333edeb589444d3752070d210bd0e1535bc7395194cee47228ed99cd4722f9b31d43c1854e88f2ff6298aa9474d45cfc3b1bdca7567b9da7da91aa9aa53b985c9ee889701c6cab)
(br 222
(pk 6 16 0x3dce6df1dc9119cf4e0d7ea101dfb111be125f171ae9a7c84a35d7eb6a9c4111b0c8b4312f41fbfd906e441b98bec32e8bf1627a5)
(br 236
(pk 6 16 0x6a2bc59fb59098d3c02814463c74f779fb3ed0c445ac0ec323d748b30d11d786b1741c7a227bd196946558e6a32e98ed78ec243f151b)
(br 243
(pk 7 15 0x1aea33fcaed497c462e28dbe5434462b134e48e272f8b4efece70ab7cee53b906fd82a8bd590db41e039ce54e3b5ea5218488dee745b3d2a49276543457fb44442ef1e0680ebf0617c235d2823931672a70ea2d0c85b5863937c8e278bb3d1b)
(br 257
(br 40
(pk 5 13 0x1ac754a518b4192ff2da472b9dc6dd4657a639dcdfafb6d219dc1e152e151b)
(br 250
(pk 7 18 0x1e42bfa1a7ed37b52a1c295f1f9d32e1703ab86aca8d91e90e19ee73e7262f1aa1c5a3fe70e4eb088d1e770d8fc5c90f1bca31ab529c7e75d29b22f3cdf119167e45f90ed4d9e3063de7c736fb56150b1cc52c31ce5452817bb6976941bf60d1b3a684f1f00fce54463f04b4d444d42eeead40c78346c1ac31dd08e68673b922f6e7bfdee5)
(br 33
(pk 6 18 0x172994e3b390d2a039d01da9dca3472687ad48ec0fabb048226f9ee5c2aae2d444d477811afd80ee63c41951b)
(pk 9 31 0x69a61985be3aa35123c5bec72be88a5e811dc3404fbf394c39b9e3f08ea8c076190ca56a459db6909fa97fdb5835f63aa5173f054ee27b0f89a61b98d79c75f6725a119b72afb2189e361bfcecf31ce497b3cdfc2788378dfa8db41a772f9d80e3673d3706cd67b6e231355b13ca951ab4e3c78529f1a42a717fec8363946124306a49d8543788e7e41a5d8edbe37c6c070d720bfb9dd43b0f8ec4d3962436472f96811785c3b67a0c4156cd54a1a72d64320f691e2a536d351d34f2438741346a71cde4fcc261b121a72811d7d96883071b08ff773425d9378a71d91cdf8b358c2e6616f86c180e3618e35080f4a1be543783447f64190785fae9a9de48586154190b90f8f9161a73e35d3a4b6e10d21a22157711e54378350a0475461b2f8762a73613f0024fbdd5c6fc76771d0db697e0e43c1a05e2e3c017323ff4f7da3a45bcb082c4dfb22df65a18e74cabedce0c23cac5ae88ffd30c134a186159f134aee6351a30cb42ba9518228880ea6091d5692ffb11cec7fce20ca8d88f2afb0d353b86d09e3e150e8af3b691e5c90e5d14e8c71c248e1dbb8df0de156d72038dc6f))))
(br 250
(pk 7 20 0x2f0669a73f21a3b53ce54fce1d5f0efe974f7da74c76044674c9e03d68bef22dfb0a4f7fb3f10627cfab5f66161a05b4bb4a1d9b72a363a6e6840573fddb9584a609687df162f1d8fcc3e721b6e6bc0e52fb8b)
(br 33
(pk 6 17 0x612ad98b4ee477b86b2a0f50efb6a4473b9cb4d6cf991fe7e230a972a6b6240e1a738be11682a237357354441b02a315d16521dfd917a901dcc78db951b)
(br 40
(pk 6 15 0xff03fb9c8ddb7f086b6fb56bdcc3506295373e3fe224301e2a6ad862e8ebed7cf7da7b97116545cc321849460d0737e151b)
(br 264
(pk 6 18 0x55e506fb8f83568b5f6a1c4d1a97df6354fce1863e7cc36ac4fc1d1974f771c833f3dd9e7bc1a9dbe03b911f3e72679c86f3975f671db694399759fee84738d21a9c5c84df1b)
(pk 9 31 0x53d2ae61a02e2730cbe55ce7c4121872b509cec2ae47e1ccd7ddbfce359a94921c0d2e6aad057cf391eee430e51788a058e7d8555a7db513daff5b473953c8d5d11637f3c07f96d5683e3e2b0cec4ab6071190b52e6fb20d9e2a2e348b5d40ab854fbfd2ea2c5cd746739f63584c344469e7230dc73dcb48f8121a8c24070afea05f6576d048ba9800b59ee1b1635a2ca435c5f4c2a6fc6b8882a24573b30e3d3eda15398ff9d4d8c737e88c19bb5d0a86c082f83a7f9d4c8ba390f3dc5215f2377842ad61b161da8c9e394230b5b6f4c6a03d2fd8ae61f21a495f13a945cc34dc18618a7a2e3d116a502ad731bf624e5f61a5b6a890a88f3b7e88c4d30dcc2a84e708b52817da221db52221221770d74af21dc18833b79cf458d20f3d1116b6e2356c85254efb38e53da945921cd589b1e0930c6fc41b6f3e3be713fa6359e5860c85a945b7c45951f91c5cd7467eb68ba9b29dbea678f82bfa7dbdf9d462e02673e1238a5be436d392439763785506fb218b8d81bce3c7ce5b75360a838568def8486248d3b28e2c5d2bbc8b45c37f67da124bdf69d)))))))))))))
(br 111
(br 135
(pk 7 20 0x4cf4f264b497b58ff9c012072c73831a612a6d8afb0fb091ae771cef58a13f473cd97ce7f889c7569ecb105f626a4b15860d033cf3e1b3c4e76397c4d431dc774847d3b9966a32982436fb2fb2c4d31da76639c6b91de362e5f399868bda0482d618be57674f7fd53d37890345a8e3cff696d5d)
(pk 9 21 0x37c4e3981bc75b63c13fa16fdb48d99411ac92a54dba7b9b69d9846ccf1df3896c215cf350d8fd4398eadac9ce7dacb92f859432c69df131c72c21bda97817fea5d886f13510e7c46087625992765378ef3c68e67e8d1dcf74b390d3c208ff2fbc6b259bcfd2a65becae1933d5d2d19bd27661eebb97a4a365ac8e4fdef23dbf44da0d2c9bf963637c66f49093f58651d986cb29f39692189672ef69dab32c545d3c2d2a5f67ac4b154d9cb4c44920ffddfa2a92e66b18e36739e2cbf54d082854b874ed8a47af92c5073c682e1b599f06767e58b3b3353ec2e9fe70d34c293fa45f25882c2f0cd59ead3c53e738574df7de3bf9c15b32cd6c51c924d89c476df3be1a92cf77a8cd3f60d59723edcd0803b93a395721996c34bca60d2e6a7d8515e7c531d3b39ce74d878b99c7536d9a10bfb8874ed830ec778179d9721bc6a334def4e1dae9df9b3bc419d8e73e712ca8ca81916b67ef873c3b7de91be84c2251a155f27d4c2ee7856d8b))
(pk 7 23 0xe52fde325d24874e578ca85c35e326f7aedbf1133927ae6f2df90b9d02cd8af69feaecae1b7bc32f22d51966d449d74f5896473f7ac4b22ada7fb9952961dd999a2a4ba0b58a0cae551c4b0a53)))))))
(br 98
(br 121
(br 120
(pk 6 16 0x63b19dd8e63c51512c1e6ada3fc25bb1b18db79c03d8ff60ae2b69ad861ca5b8cfbff81bda37a30e3a35533)
(br 170
(pk 8 21 0x2c417854af2a2c9df4f1e2c7cc59f1a1d9c7d2174319984b34972628e74a4bf4eea6fec2b65b17687663b68348d4d8cd84dc9f1d1536eb2a7cf0599ffd7c59e71cfb72e31a5ca5eadabb171fa49a46dfa6a693a7dd3434e29aabbf4e315cedbe679be7f9c75f34d06cafc2fd1ca9df41a39a70bc5799ab6089be3a718a258c7eb5a88e58c579d97c5c1aef54018a803d27195eaa7f86ae7c7a0098e67fd98c7ecde7)
(pk 9 28 0x3ec74fb0535631cc99de8103d26ee6faa97c931ca817db2cb38a62bfc53f9c92cdaa236ba9d1e39584e8766ab965b59146b6acf62a5e5f2b8ae936bf56811cb3c3b24cb571e3e5f33074066a1ac21da9d5ee3007c0f1aafdca29e08d8a34e53e61b9d5e9781e4fb589e81771ad2f0bb4392f8cc1cfd1a78ecbecbcf44f7d14d18e9f58abc6bfb616599aff30c0dbbbe26189ecb3fd9ad79ae9d461f69c359aa367f387357b9ccc2832f2a5b545efb56cbecce2890500fb56fa57f78be3b66b15be53b08b95873c3564e70fada3414df679d9e2ef4bca3fa430ecdf0566b2c35c627c68d87d3bd23e93c0a6f9ad147e537887ea89c095f926e06cfd0d0a59026619ac663bd538c754635a7f7285544e39d8fd4d9b8e393812c551b9c4e7e3e7d576e577d54666b40a9b7f8aad7bb7fc095f391de3cb8cbef4b)))
(br 111
(br 133
(pk 8 24 0x9304e78542d2e3f4089ecba70dbecad8d0e924eab60bc512af7379a097c137bddd852f1a1d9c6278d93f4de8167ed5106f835cd3e07a0486e34ec329cdf630561cbfdc8ed9b0828364b3c5585dfe492cb7cbe35b8d5b6e527cc363024a94e268a8a4df2bcb409ef27dde363561b6b9865f3fcb2adb3c15df261d9f9b8937fcef1b2b6df2ca9bf8854ddf61b84813960d2e51ba9d4d89762d99a0b52ff897ee53b7ce98c2f9b926f19f12cea6fbde89ee0bcee0decc9681cf1ddee33134967e1fbbdfe6a4967737dacef025f621e5903c547fb18469f6b3be8f5c4bd5e4b17dc44d104a7ef61a10b86cc66dca8dc577f93293048eeea04a4f5c2ed6156b9cf3ec305d86921b4335f6821ef73a3fa5)
(br 139
(pk 6 26 0x1dfa6b9d99cee9f37c4f11b6e716cd620bd5e5f511059ed71af4ecf3bca8d27455626fbee494e21daaf73b99aeb239718becf2e1bee27e77f08842eb205fdecf738d05)
(br 109
(pk 7 21 0x9284a93410f403d44a8fbe6e5cf56c9f72572afb33c018ac956db33a28ca95647bff5d92f1cf1e5412717562e2ac3ae3b690c6884a6c41720483b33a4cdf0eb883b843e78dcacf8f77d7602455a9577469f377180e218f1b8ea758c6f80eae08bfc2e1d9985)
(pk 9 28 0x2e38cd99b9dc2bdc469dfad89a743fb4f0be9a15e3545ecce3b38a4a9bdb369bb4613880db369ab4f722c5cb66976431f9d47986814fabc38e35f140b66e2d34493a2ae9cd3748eda630a7ceb6677dbe0443adf750ec87ce7ef408ebb47172d343a0757cd8ef9da52c54e1c4eb7c358c2eb21ba89de9f105cbab14489a699dc34e31991d25081aae6397877d4e8562a6c42df1053ec3e74ef3b739df4a0d6764cff0da7cdc3a469783f37392e47a7dce11ed1da04d62e7f8e3713de9736c24f875c46985673c638b0dc29a4346e73778d3c72363f23ad3c5d2f6138804c81618d3db70d8775d9d4bd846702487c3aae0274d8df5298637636281b42e70d67ad3daf39610ed295d5dbbd3e0d619c437d09df4ad4bab353886f17b141c20bbd3e07c36e75103e4cb247c582950463533fdd02129f49a8cef2bf4d39ca8b9c6d21be11fa94c60481dd4589ba045c7671a959ed67411b9ce9cff1778373ae3b52d345cb2df4bcffd7))))
(br 107
(pk 3 5 0x633ffb2f8ec96ef)
(pk 9 35 0x3ede43acf42acf413de1d55128de5f06e7a8a95afff17c9e7786fb966bcbc763219aa4cfc721b711b83f7ffbc2857f23f2e2f85d5c8aaedf6753bda8dc37c9d8c74ef09499ff37e88c3ff6796fc2c583fef3c5029f391ccf797c10f7517479d0a93d2637a33fe634728d2c0df2a3a7f9d5f637105271645318c68f72435f7eb0a9cd5860a5f5167b5c56751a9d73ffd9e91db3044ff04a4d5d95c178846ce4e2598b8ddde767fce2618dd16d619e20b9fb156137c15e3b7887a0913d02a573eed1e753ecb498ffbecb3514bd0a4c5acb3fc0f1b03ffb0dbf7fe933c5cfde2f9733d71358dc96e318c765735756a31587a93057fedf175769f30c126b25a2fdc2bd8c0879d2fc78c66fc5ff231fd82230f2c81d76789d9b17d464c966b0494e362e0a3bc50be1a234bdae09a7275eec28103c73d757a3dceef3dc17869ca9c4697bcb08361d7e932dd81e0e537fb8e32784f1ea3fbcf7cf35dafec3760e1bef4fbab1d8689e6b53c145f1d82c5ffc9661ed352fd07a774833391cb7c6fd39fa861d511b14edfe728fd99a158c5d463b6d04d5096fd34b91b738e3aec6b092ba2c1bc57fca7fb2a853eda87f46dabf))))
(br 121
(br 133
(pk 9 29 0xdca05e1acd026c2ad95e7178cf9062ca0d5ed31e157f93ecd35becff7788d25840349e855962b1d66b4e243747e6cef0dc6b2df7bb0dd075450f6bf1c7741895a93e71ab6fd5aad97289e71cb2665af56a99c112982f065665ab0d04bea5db9966aabee9c56b34e2efb9ddec4b4d8366c99104d32c88c63abcff4bd254e7606b8cd68c13d8e0ae7d5afb3fd5b3767a31d62cf52f669354de77cecd42e749624e9d9b841107d7dea496cf584e26b2ea7228033973c69ae3cb124b882d3545e231d2582f67a6ac2669674ecd8afbc93545192c0f4f956dca1da7ca663a0c960eadabf69629786acdf69df25e3b0f89a638979e41b37bb20dc72c68cd312d24683456d63b550a01e0783388866e3ee16956dbb3085538ea8d54fc174f8fd9b833521a9ccf53ed1e2af20ddc920e056b6113d5a2bff39c92699b82f29dc546ef06f86b6d2aacd6f8713ee3c6bbc97d39bec60bc1bec4ea2d22a57096a949128535b0b766aa737cc6bf)
(br 105
(pk 9 24 0x336cb30fa5b343961058347a4d9a9220c69cea54e1ce6caf38b3527a68579ee34bccdb2dac33dcd8d2b95ecf6dc110ce71498edf4cd95f142acae2b49966749f231accd851adca48af67b09c4019de0194d5f06db9df9bcb1ac165e32fee9c5349a8c12fa32dcb3d4e2bfbd2ccbc507a37538e529af188cd4d6a3537a7da69d071f67d2df8063959b7192d8a6b03e089701f170cec2a71aea4695d22c2744f0b25dec2b0383c2b5f85ce2c3a688a96cd1c8769c8c7d97875aca322a9bc4f1d92de3219af3612dc76e77927aa766f141d599cf06d7b344653229aa3c2b7b2fd2f20cf79b62906c53d9736ecf6b0186a759b4bcff1720cec113586efa4b2281e7fc672ac490def47a9cef00ce79c3bcd20dc4d6dbe58c99ea4caecb88d9b34da6b09a892b4bd9e39010e83659c72ed635d38e524ed5)
(pk 8 25 0x3b876c73d8338af1dff3561dcd2cc72bf6dc3b4e2a20d8ee27fc9cff97e1677d53bcdc31b8d9e927dc22b359728a53e8356b89a638d5e31f9915ea91ca4496cf50fa1cbf0e3722fff1abc734c8a9fec757245d9e53ca9569adf64fa5b72b76912fcdc833fd3f9a352bf538c6d7541a2e766937ccd50feaccb1afb478e82a7b3e57bee9c3fc69d8e58f143edc6192e2a37059140eab46b21b8173cdf53a4525461d1b9718e7cd362f7d69a59bece38fdaf6ac412bc1999f53bb9c9f69f51afdccb3493aa1d0ffeffe3ab7d47a44e414ee57aab991d66e58af3b14f25ab7bc146fad46bc71affc0b138685488eefb29ef1dd32cb3d8934da6b35ff2bd22073b33e7c920ba4ffb7ccfaa7dafcd34df6383e7)))
(br 103
(pk 6 22 0x14e67fadb99b3e6cf09d5f9679a64529d09643d335ca890672c60afb1bfde0ea3d6fc985dddb5463b)
(br 104
(pk 4 9 0x245de92cd0d3a82c765c3363)
(br 84
(pk 8 27 0xce8df38b5e57b2da4556220c6fe98d846e41a5827fd1d8ed382999c2e14541ffa287c9343803cf3f4ec67c1acc7117b1028de8c53b8ddf10524174d0d06e31a37b89de703763ffa49836dd5e339f30bc60aa70d29fde1d817bdc710638c2546cb24f78698ff4c7ce38153777824ea75a52cef7727c772f19a11073e5342e4ea25731a8da5654a0eddeb4f03c643412e2d47908c7da95ce8c7cb624598380eaf3f65e08b4ed3685e3cea172be90398c14b2e5f49f7e8cc140f2b0e2df0ecc706c21a0a77075f415c969e666e5054b17158632b90bc751678ec575b7fded2f27ecd)
(br 133
(pk 9 30 0x762761f2a4f11b99faf1195b7f4e77a12c9ce5934ddf1046e0aa771843deaf29f09623b6bc42af73814dc0b843b71c91c67e419d9ef128b932760aadab8ebe305a885f361db53be9c33b08dc6859bee0c719395e86478033bda756076da51654ee26115637d7900383006479df4e20b8d8492a73704ae3750ab6a0cee529d1e5441a1d1924edf4ad8079bbbca79c69c769256f0fa0db35178e0ef2cd6f84773b7cac0d2b6b12114e323b92adef19e8bf7d1b6656c6a354e37719f137c4f65ac46e8629fe2716cd1bc7654a7c261637d66bc9d0667e496fb3cc498f81fef0a42f2194e4e13f561d1f5bf846fa0c943f3595cd546251a134ac01803ef3abc28f6242519ca73331cd4a87e03b35c6ad7da9c876615038ac4a0d83007f121bcb366b7739c83ef0a0190186b7707de6b1502602f7f6867784c01b5678814eac72197309dd8ffe37c03a1f9cc0cd5a8dc36bc46da6b38888b862e0f93204c192904ce00d4ce7071560c8032224c93f3803c3e2988183c841973e6caf7d6ec73c18cc85e4d65781ffe218a46e8de1d956dcada00c1d1e73eeda4c60da274119f0ffb7c06c48245aa2a3355391d84666b0e3ff8382db44f25bed7e517b)
(br 120
(pk 4 7 0x106fb1bec6777c4169f6d)
(br 139
(pk 7 24 0xebb5963fef9c95e53c831a2ac4e73d394e69b8b661b9c5bec3e00c2c075906e340d836cce2e33e2af1cb8e4fed6dc4e0cf79706b6e0778ca7a5ea76cd84166989d96ef0a1b8d6e3a437420bc19c9c47e072c90957d79)
(pk 9 36 0x38ca673af1f9c21ef007ef83e737d4a71cf517bebbd1bc0f51756a6738e6ad99be9f49539fe6d69bc765a8c6a17846dff823db9e6f8fc0f7567fa891596558cdb8d641dcf0fe9df6f1b0f82c84b26e1ced2137cb2563bc6bf11b9d3bffe573fd4456eac1671cffb9d45469f4bb1fbe2e48e591a778534dd20769c84d6474bb3ab7cc3def1c153ed9b186620e5d86bc7e733724f60afb61978ae3ae733c68952f05693b075739ace3b66726aa77d2b83216a2f1b4af72cf51e13a0ad29787a3b2cc880320c53dd4e232dca4fd293fff6dc00ce5c67d87d43727110e0c6f9b828c950fbb2ff3bfc71cc88e76e389c67677e59f9466b6581fda4f8ef48030b3d9700fff23c561692a48fcd4aea31720e44e8633a0794db4127f96653d46ef48bc5b73d8570c82c5cd598963b66dbb9ffff63186b58dc76d3e41c97fb569ed963b1dfce71c76578dcd3217d6931bb831b7c53b19fb4bec16911df385971970b87fcec2ef52a7f3c2e1485e5964e3e2db9e3a8970ec84729c5f4f20e8de742f9638999e40ed67c5b7631f596b27b3b95))))))))))))))),
(br 146
(br 135
(pk 9 25 0x40857073ad25719e5a88ab4574b12e1a0bc38ff172a0ae58bfa8ef82cebc6a217d9a5e572291c54ffa3118a354fcd9be89f7b6b89415f6571d3527067a46c06caafc34eed34e555eaf0c865d0503af8be236b90cea932bc533f551d71c1dd7693860a1a12bec799ec3ed2484aea57199cb085ec4ab26c1050eed02ecc17833cc924853934d54757c69bb554f2773c72f70028e39252aaf8cd82840d2e6a8f4f89d24841689844354ea1a71d62f2155f0eed5d26c21aa4f9083d34166ab66a37551354e74ab2f3668169ae84e728695de3119263abe256304e13f826e479527cb9d30fee97669a7e45cf0585cac3e3b059ec3a7d9a4245398742db7c83ac15730caf4bc16b166c4c15fdfc2e426cd7970a58bc70aa1394bcaec4d21b0e476be7b35133bfa85119b663f139d0cf0e6a2b6273149728952f0563dd)
(br 120
(br 118
(pk 9 26 0xd21f887d5c92ab8dfc12a41e91be5caaeaa48eac949c2bd0b3ebb2818486a38121606e2578db3576fb369227756aa1ad3ee37faceb0bd57502aea5c4e0b5f1c7c55745d3a8beabb37b82ce396688be0b138be57c9be3144c4e0b6098fa9ea8ff290a7cc71f51621657f73c8d19bf2f3d2419634e2779ba6c113caf536adb4bd4e21ae3955742e6fd114edf4997da45f8315512bbcc09f52e8446f8e549498ab36d25d2b9641285f9510dc2d4091bef1d5004ba590d65b4a8a4f0e5885d7c35e365974e38517c5f6bb42e334b9527e8b4b12050905c6769b41c01ae9a4ba2aa3966699b9ec2f1807d64f9c7039a8aa0c2a3261f8b996bc52e9bfc6ccd536cb66cd9953370926ba330074497f8cc2b250f5b1bee562d22728f5868286cf35f63)
(pk 9 31 0xfb12a6c0313c93e9a7c5737e092bc4f9e6f8dceada92cd021d8415266ad2332831f970a455c3a3543eaa29ce50626f630260aae844c29155fb0a9a8b85d8a5d338e195531853f6be35c397099d74d8a6c6be5c3fb026089c717c640ae4b84da605090bb0a4d37df862ae9a0c4f38b5fea1bf01f7afda7cbee9bcdb5263f17771558723ba60ef5638f2a739ba61ad9964a8c7422cd88a545eafb29c2c7957445ea1e336682fa7048dd9b517d9c974934c2ba4ea432229fd514f5c3891f272f3492167b3657a26373aa4d544e45dd1adea25a8f9a45baeb17771ad22930de4856d145d5844e4b0ad39d7b5ea0a2be4ae86fbcdb3a766ab61aa6ce4c77da882b18e62a34f0d3567afd8dcaf5760940b682a4e8f2c017d39dd259ee2e64b337d06c4b6f58d2834966b69dfae7d43a261734d06be1ab4186b999f0acb15cbe29dbe5c5ff2dd6d30939b40a0b2e476ee7891596ccdf2112bca4a8d3edd830e393c2ac761c15462ce91030ab4aebec01897974196427daf3ebcb123d789373cc8edd631b))
(br 105
(br 121
(pk 8 27 0x9167a45dea37dbe267c9efb7469aca7d4d922f3cd56cdc9129c65e65c37c112c332755e0b92cde0c1e8cd822e5120d934dd899822ea628e44512236bcb344c539283f70d65c2feecd1a0d7963226d822e3af747b881b04a04eacf6a41cd63f55683299ae6660b8923ee2eee0f14fa4c460b4439a6aee9e3c4d30c63bb82247c19079e77848dcff17304eed60d5f335a68c9e326dcc9795bef1da26b12fbece66ec91a6c9830d144b3c96068dbb85)
(pk 9 36 0x6619d35460cd56c11df9e2173ba3f796cc556765ca3473a1d2706e452f0523df4a60326ef32ca7d4db6672717d0f4b32bcd75d1fa041ba320c7d370dc22a6df617cf0a3fdcc0a2ef36a39e091e757c2bce8ba0417f3ae7fa8d1305118259b4bc27dd4894fdc3bf87578b9c4463f79a5e6b0d829f522ee28dab1ae85a974eee986f3ea6c8f232cc738135cb828857ce47b9beb822d9a9b4905e216aaecd3572966899c9de15f466811702af83f570dd7c8aa6d2466d310b0ea62b908fc679e0901c15dfbe06cbe6e67f7a3ce5d3537e647bbfc8beaf0e7de2ef6609df9b114ba9b4f8674639076cc321b3a419ae362974de4af17408be73ef1d04c89c52c4966dd58bb2c12fa577bb342fe48aa734c47f9774bde647b8e471a51974d4d68f7961f48743551f979a9c3b9fde8101b92831903ea32e0cab8365126694725c82e51af9b9c9560decca33fd1c5221cb1a97f041b77b2d1ec114918663bd3c28e4b05a8fd4e7540b2cae97b3ce41b04971a1bb34be14f279cb09ea047ee9e4721609ae906d820de59a8ba58765f05a05821ad237ef27f92da60f4d7dc9b))
(br 100
(br 66
(pk 8 26 0xae6aefb2cea710e64d8590d4db7c0875124c4de78d4ddef14bedf4136d5de799505694b09b09bf331ce21977ad3c21edd7db2ea82ce0a05df47b34e2639cb7de48c8a6e8ab3551eb84a6e84b55a914e27d2e1551a0d03d623df546a66ebd8faa36b2aaab3d8c16bb567af722bace68ae855e671cd9929c9c4f6fb2eb35e57c9784a5d79b7c6fe129caa9b359ed1e0aad8691ee2669c5c8d3e9954cdf7eb2afd8e60c8f5f63)
(br 90
(pk 5 24 0xdf6ad5ed753637f36789d0642103172c9412e966f0deaefbcae1374df6a3)
(br 10
(pk 5 23 0xa8ec8681791d77e58c77708799e826332b9a89cd7c44a69740103e293da9b31f)
(br 101
(pk 7 26 0x1e243678e9cd26a31e7790cb342535c34994dea450d60b4aaf903e4995281f86d7149bbf6386fae995e29b2c26c34a60aaad22a49b182612d109fd5ae0191efa297799923d7c6e2b868288ddef1bcc32257d91e478ef92cddf1caaa7521829f48a77a4f4d774a67b8958ccb37639bb46799645f37eb17)
(pk 9 29 0x11982ebd789af0c19d99ba14a61a6eac84eeb356318e04d7966897e3c3504f74c6536b909863b18879e33b09fab4997c77eb8f0c71f4423198a544c7cc7696b94c0359170046323da08b8c7baef0c9679666424f2cb261193994d00caf638022c83e6bb1f08788f590cb74a7062efa1dc3b04dd6532cbab513ddba7775b1c7a04b36591ebef67a9ccb33188c3226f06ee5b099f9af261f5067ac163cf177b1e223718fb2d26372c99e88ccb1d6e83af1b9d796d25f04d44b27b03e887930131764788183791ef163996a068889ea04012223202c989bca87b8f0cfef1c7727150379d799bcc966c714bc32115121c26591de63d7966711378579c421ec7004037d6b88d4d8dc4dae811ee833e58eeb38a9b2bcc659fb518b21a6df4921004b25d18e3c10f3a1d49ab936d73d91fde444dd433d8c9e54c54cb7a8644f08fad06422a370e1363821eee1c443d7c3890c783782a9c52fa18c67ec6ec7bbce3e19f6ef2a25c3)))))
(br 85
(pk 9 31 0x32cd3409a95e78cd7c9363325983e613746639ecdf6b8e6adb3563ea4bdf6794bcaf26da5b9564ba0ef93bd1d2f0df3cef3ddc7f50eaccef6f874cc47abba095122a4c26de653c94252e4b49c2425d00f84a4fa69b3cdf23dede1ba604a220bc26f5389ea6c86d261fa96651229ba75ea7d18f1e31d4f2ca70f73e6f9f5963b53e12bcb317eb012c73868ffb711a6d2c2e981646efa7c3b6821be7914d48ecd37de5f637e353aef6b8d8377d557abbdd6be0a1d1449b30b51ddd6ba8c3667ac9be4b2fb497099558ea6c539356dbafa6695e66437ef09b71c1d93655756b9edd592cbe45238cca8fc813ea0dbbfacf57597d4db3475de26e3c6992c372e5f38ea6c372cd841293e5ae65be8a4f66f9e46dd679ef70c79b16690cbef0d259eeb7183174fa1b06fac933a108daf877cbeceb6ed1887d40719088110f7d7e6421b37c8e7990b0bab7dbbeaa0cbe0ac63d509a8dcaf79974a6cd7d9c555e436636b)
(pk 9 27 0x487554164d99e1759396938915570e1db0e5578c9b25c98ae3a37f0f9a09b3a7d25bd508e426d65fe21913b8858c3beb0c326554254c304b0e39fa914d777319aee8fa6bf666e936d7488514db90571c591649b61cc6423457a484d8ddc774d9bde35d64af1be4d8dfeb319dc4a3b1e1d8e50b3cb28f4185c6df67d876a7177f82b5c0fa3ccb6b8dc12535784a7fcfa8c2e6fc93dfeb0dfe1c2a076b9648e573a6ee8f7d86f661c565a9119abbe9272771c4b8dce60ad9a8df6c390c89f64188d4d9bff51540e7fc1bd5f750f86f8a5d335f33d9c7589a6cd964b84cff42830dbed8daccb3b9a9fe1b1703e55d747a8d7409637109936112c8a4ec9b976aad744d2f1548b98e1fa9274d9267cd7ee4fba6478f1c3770e64db997a966a6c346ed73ba45de6660c129ac2c74461d7b377c6d70eb5c5f481696377dd253e2bd3478e9b58e88d3ea3691bc891c6b66c5ddc35bbd3e26f0e15dd11d537e199fb0d5ba66e3d824bf740b2c8a537d88cf6d748bfc93337bd8e1864d822aa7fa4c8a7b1ac74324bfbc6f870bee9bb3e2335ea6c6faefb63e5783ffa6136522cd8eaaa6e0cf5fb0d1195ee21bf25f))))))
(br 118
(br 151
(br 102
(pk 1 0 0x19)
(br 125
(br 119
(pk 7 24 0xaf1b82d69ec174f66c7286ea6094bfb8fd564b6e5882dc47b97cd36d527b9c5083f935378e57b82f3ccdf92aa18563c47c96dc49395b328271c86ad4bb29e42fe30dc5e59eaa743a465157)
(br 91
(pk 8 27 0x2938bfa4d884b0268258e16dcbaf895c933b24f79c7790eb0f8fd5aaa1938e0b2b9523b27fabef87fc39133869dbc3821c5777d64432334a8924edfe2b966b633766a2f66705e7f792a4a08c55b2bba85192adecddf38e0b552c857cafc5378dd3ef1caf1d67acd25289f812ba33427c8ecb2d4a3156bc9f5698fb2d86817930e25d26de11a85b3635157f9b315fe59a12695924f7c9334e68fcc7eab6e1d9a6489774de31cd3fb37de2b4248cef57334d384d9a5db1785565de577f1c7ad98221f4444d46eaa2cd82c23c15fb8f8cdef2fc518497ec1ad9e564194312424e9fd7c56afb0e008fcd7afddecd865ee3a57cf)
(pk 8 28 0x5d5194cb2478e9d412394c65fa04ff51859c7c5d497567529887c7e8f568968b343b0cb8b3689a4bab38e7565d1408fdb76d9fe71f51bc6599324f79a4748cf7cf2fab6f25033bc5546be77b8e77d6816ea0ffcf412b1924382811fa8b362569094e8972639b180b12ed871c2dfecd1d95ea281c2248b1924ae9e1669a26590f59b40b34c7ee1da8985feba6a5eeaed49224e6a4c7e61a05aad3cf725bca10fd743fdb9fc49b56087a0b5a7afc61f2c63502d46373f9094fdb7a87a81695a7f780203824bf2324e599ae27563af73f9d9263aefe7d5)))
(br 120
(pk 8 23 0x559b7b952a319aab6317518e52585d466ef76cc66aad5c2ac5dea27b668165a8c664a319f9ee12a2efb09d423b194e7e17526c6a33e2e3304d50ffac2bbab5269965e4c6935f0b91cc6d9bc8aeeaa2aa16538fd46810f544163feabd4c7ccd0ff04b95a54f1fb83f859725017621cc2c24960bb834f97fc8ff791670a8c54c7e631955826349a7498a87aa317515d6a058f70b66d21ec4cec3e00a5e21f2f87)
(pk 9 33 0xc16acd0aba95ce46bead2cdbacc67914eb4ae6af88dcd994a5e4fb98d33c987ef85c93cb19292ec3739f93930ac952b4f2b55d9a5191cafba56b1f4f01285ec226f935f5b3cc19e565cc435a6bd55c9267fe7bccd7909ab48724087b520f5ea06a73a8651e7904deaf375b74ba3867470ccc1c6dd56e9828e0de39b56f531f50336c32333a83a22043a8cd1284dd3c6b1e013ef3a39909ab4b3cc9e584d7b56865d2ab8fe694c3866aab26387de6328c2c6253578e457f9db8d3eab32531995eef233dd5d9b75b7554d048ea1d24d7c98ba0c93ad7fa819e32e9481f31f1ff1bc7fa9a2e80c74a6330a1e5259bbe5d56bfe8c4671f373f0e3e1bbc31495e6ae7ddeeae0cea31351fee6355d4440de0fddde5d073358639090df0e3feb6db83f8305c91748c6be620ea82caf1990ce5d6dd2dc7454a60930d8f8ffcf3be3e88354ffbb35f13989e23218265d31f4440e698246181f6d82d1101f0e2ac5cf7018c3d498f9f12a5d048d39a8f087b520b4bd5b79ac6873dd661d8fc8754e6e18cde116dcf10a8b94c11445e65d04fa908dc5d81710af389c7165e75e59bbe8f3fe0cc6db89e73248fd5b5394c4ff51ce0447965f))))
(br 109
(pk 9 33 0x8de04a8f7b3d2b8ce0d110385c767f2163e07d89149a68f51a0462eb6dde6014cd82f267a5e32272ecd92c0e69a051e571a6c11a66824b5889f2419f21a0ddde7677b0c0b062740bf9899cb8e386fe652d768d4769f6dde6682889868f0b1e6d4832bea1a9e23156d25f16cc7671c4a42a26e2af54782d061ae20b953cbcc663705906c30a465542529b43825749b50ea5c14165bb139e28d06816bb49f287951b5f866ba1a9baaa98d35106bbd1301261a9b21f93bf34d36096544fec3f247f54ab6d9c1925833e2c60d02846998892c36cc4ad35df6823fb6614116785fd62c1899d8f84970f4fe35184cba0dc31568de37fde1bcfb6e08806751fc1d465d47b3657dacf0125c9437331fd0879927308796ea3216aaac3d4f9fc2c0947b361e9fd416cc3372352aa2f53a2b89d8c1bd18a436793a35071871e39314fa889cba354786b04aa04112cdb33991e18655a96bea0bfa851758c1761a88c4529f2ed525edb6dcfa5)
(br 102
(pk 7 25 0x3bccf5142eb6dc0cbbcb9095c93eb0595e2703a8789c0fbacff0f7bc34d341bccae3a07498ec247fe900c6a0b8f03d6a420a3719aeed1772ce820f574d3659ab19b682ceb63e3fca1f31afcd797e6365bbc32b701657c2691a3701f273680d44bf2dcd31e5309d1e54c6e26da5)
(br 67
(br 186
(pk 8 26 0x1eee7ba332b986476bddf6698dde0a27a8c794d462e1089ddf1792ad9c4a7061a336260b127dd0b095e13b89e3d386f914c0e176ef3187aa2a06889c5d66e3a9849c1466d2aa576d9af2e726bdb787289b98e94db06fd67f87a3323aa8b8feebdd831c69ca3f21b2616ee28f09d8200b745c643729a73044324383515036bc6d95005fe6bd1fde6dd3d3cc08ff47bbe8c13b8a0c6e08abc3ac383a4c287e6f91b39227bfbbe31d89254f2879486e17634f54b10d1e4b5688dba837161c59268f1751f98577e6c544eac87057d5b75556f0484f216efa4c14f2c633397584ef1c113d6abacc7e6bf)
(pk 9 28 0x28b0e8f696cc8e0a11fc939b7d6c3ec10689d87dbaff06a7134e4db3fcd438fed8d24c9c49ef3953f861924949d6a3af40947d4a67e47ab897e675afcf230fe47bf90d61cd5b0d5b1f8289b0649721cfb89dc4dba7659b7d6175f95cd4f9859e6c68f30ce7e44f3ceeba649579e7d4b1ad3bf4d53677e682f052260b84ef4b61f05fbdbafe375fdc72c7663faa4ef173bf43e4877a90e9c78725e509889f95385dbe2d34e3b75e189ee982f31aabbe53161d491484fdf1fec43b2ece42e72ad89fc324b6e3d870553d28635f8cb6dd3bcc4d17f664f1ea98c04b5f278e346697645bcfc3618e2cb4317fd63f0c6bf7279851871e12502d62c66cd75a8825b563e3f2edd47bd5e7de0e9ab0c61cbb1864d06f868de3a804c65f8e63c61c082a9e948cc1239161ad53f89b24e2470b09aae3361f25875e4e677c45ba753193b6e3f813464b3a8cc223dd87ea1d6bcfc08827cca3298cc4f96791fb904df2dda53ccc3813bc862958b66816dddf56c4d259ca5f44f36098c967365afc3728dcb0f98d45ba788fce67128f7983e6355f8fe4e60a5c9a1))
(br 81
(pk 9 32 0x3d5a8d151fcece55b32dd41fb8ea53dc76123fafce55b0bf733e0df89d5bd509d463c38ff22ced3eeacea00b2dd66340b0e52ba4f98c6e290d23bbc864c56b92c55b1b0610b592530851671005eaadb8e30c6a48e3b92ae1c00c1ab471cfdd68f3a3357428475f816973c618dd862c7f5d10fb4a0c7efb0f4ed1e1cec4a7a3cc39f10d530e687f5d13b530cbc30c8b2f6221f6688cbf4bd1e755287a2eb50be90bfaab963e18756630feec2c67dc4cf7efab60a31b93dc31470eea9c82a3f3c1761a5ecc169eae531cad49da8751a263130ddf577161e9a7ace49633479164727116aeeb49139f88f476a47a13ad8c3f13d511cc30a9a975fac84e162fc27aa3f2988eae13b1955d7cc4580201864c32be379ab121ce8d5fa80e544b5241821e743ac20b1666d570e08aa1f4456e459167486337582dcc3b4613b1f24d74c3b5087c27a37a8e927a5d350909221ee1b3d79a260ac272eac66978ccbad9f1e4bc772cebdb81db2cc34f978b7f82f9e579c71b806cb4bd5b0d03a3d26a31d213f8875233059aa2675570e85ca6e5b74fa3cf7473997466a30e938fed6942e6a7d59697bdcc2c379bac37154bdb7479384f54270b71dd)
(pk 9 27 0x66298eaa8598306091d7bc2cb7e059d03ed8168ff895cdbc9813ba3379e5f9860749aa87e751c7f0eb3c2d9ee1f27d2c3af2e41d619e76d55b75ca238cce457938fcbf311863ae39e59e1f82f6cc6316ebfc138afaa167f8fd9b258c4b95645366cff1871ea51397e571f90726632933e042fea8e5478dc3ac630e0473b5ba73cb06e55cb05bcbbd2fcc699223e49f927dc478b55659a70e725f9ba3b4a35535e7ea188472745b6d56810c37f55c166c31534cd9348357835c8cc3049d1ca0ee866cf75375e4ff247f6eb6e5916dadd089ba2aabea23a3cd5a90b799d954730480138e61827d4c3e65982939ebde528f409fd4262cf381318273b2591d3ef32181217b4186dae2a531f31c79486663ea57f80b0f4c255a98c8ea5149b8f360fa95d7e6d8ebd54a8b2fcff5531e5833da37edba8196e2a88822aa7fbd4bfeb15d9b259d5ba8f13aab2cc6db1d1ffde6df58ccfc1d6189d967265c0bcdd6f51fa3d4cda214fc7a94bfcf23))))))
(br 114
(br 139
(br 102
(pk 5 18 0x1bb6d06f29219210642caf38895963a3137c3d510d15)
(br 125
(pk 8 33 0x1d18a482c6bdfef58b661c7ce7bbe2acb87aeacd41eea59b2a77a8dea173ad355a7166d55928d709de34618aadc14cb1928cd5d37a8641c2ea60c417227faecf5570dc34f34607576e9ecd9edac2a570ab6ad4b2cd67f8f1965c3432a34782e4dee221d5a7f5398654a6395266a8f03a26cd864358565e306bbdd36bce2ad61f134df399aca6592bb2dee845944c14351eef366d68874325782cc3512ba4c2fee8a37dde77d16cc1546ba074bf79c51e1961408294c17b4731cccd9159e176f9b9ae8cb35560719ba36bce25982ce8df2cf084bd31cc6434a3f50a77361e58f2c3da0585db)
(pk 8 29 0x5b9728f6cd585da9b1b8c3f89467bfc40edf1af4d1276f2ca3d986e51b5a9b67a7d5b0d3c5ccaaba310a3aa41f328d067318f4c36e8d96d61a43e4619c31bf3c63c738101b47060b82c127b3fb986f96bc913179fa834a3e68377069ac320a33153f8baa9df5c2fde1bfe4b75110dcdd33a2a8dce6b270c2ecc323d5eefad0e1abcf118bcc6191ed609908ddc4c704d37229825d1e3068c5ce8f63260beb09e6144230c8a6a6e1f4ff5a924961f79de5ca303a87f31cc5d87c8a38340c7eb88a2e3fa134c1288bd2edb65979799c415c82f69ea2b9515e12e9829c96e6986485849318ecbf3aa252e81c7b175150f3fbc6ee35dabf)))
(br 112
(br 135
(pk 6 21 0x2bc792806cb6a5d3de32e8c4253ad5319dcd5e5b4741a618bf527c2c7d064e8d866da1ebd8fa2bdc95c52f1d061b0597)
(br 125
(pk 8 22 0x6ac30de458491eacdd28c832bd6324eb6b5e5d22f7bdcf23d3d73c6a54779d7ab4bf8f71fd5ecb2500c7f2a1dd48c43d7974f350b06e457bd194cba6b499e748a87add38fb682cfe1ca752e9adbaf67620dfcd657b525d6d6966df4643bd868291c13f81355802576937ef52e86f22a7c11510593d7a963062238291269e5079e790de44b2087006d666dfc09d2129a644417ab72a0c8a7f49e9768c372e88a10644458320dfda68c7b13d71f35ea335f4ce25c35692e8240e8339f79f118e530f5ef467c75ed99ab399b86eef63e1ba0d9e63efe1a9de575e435198fc7842654b33fe59adb71fdea27b89decb1767787b599b9743d31ca617d78642f267124f2d1e52df)
(pk 9 34 0x77ebb1f30dea2a00a45438e81f1ab0724bdb3de4df668144b665d24dca429a1e568486ccde8cc32780e2bcddcc729f7f1fc19fbd6644f04e58cd95e90f66bd4540e2fdfaf0dcaf4262bd0d1e5199902c0e7b3950e6f9fc5484c014793ec3105ea2ea1e0982e112bde40e2090d1fd32a84220d50828af56244f7862966a0ccd9bf0124afa01d18767d48915e7e36b852df3f8a9d3336fa7f00caf8f23cfeee78de66fa445580245668068336feb961f1004d357921d6644f56b5ef0c559fe618b7d50f8ec21aa6fcfe6e082af1bf479be2a7f61852c6d62bc9f1996b7131c367b8009dab6dba4b5e716696fc4d0c9c8013542f19d1ffab064cc14ef1de7b49ee1efaeaf2ccea5ecfc11fddc2b46c78c6ad4d07d71ab5d9eaab3992db8efdf1fdaf367130df477f30af39526682451ec3b0ac12bbd73f983e4b39b199aeea19a0c0109e9d4b2f30928dafee6be90241f36ed6712e34a8cb85ed)))
(br 102
(pk 6 31 0x1acdb52750f6ab49bc65d212b9a082466d72bc8210f577b40f8c4e2630c8a9e4542db3510b9db2cdf)
(br 106
(pk 9 37 0x966afcc22b8d654a61912f90be68c70b22337e5a648f4f1dc90f2ef6f185da6886be454761a54965e6f1b5e7b24e5d56b99e35097f4f99496bb5d503e8466fcb2dc4cdc78455fb7c1bf8f2fdbafe3a6e98e20ab626b340ed4abb0f4173e4434575934c74c3322290f7cab4a36b33df4189779149a6ad40abb1ca0a167945377a7bc66ea16951128545c6ba3695118e75af9f0ab0c2e152fe8de4524535865be162c72a45245a9f31e173763d465f9ad5afe6bce2a7161047bcb0968ccfa28f3769bc161df191efed71ff5f4a0e746ade99bead99ab70e626f2177d23e4e9e586a9b38aa1f12f6f9d32ecd3dbcb5e411993f9c3830170b3de4531226189413eedb8f634ba3d466a53659a05467f5fd8865a554f2d28417916b1c5e43b9166c3142d2aab26ea8f5c73074a4a6e25f8b2859aa539983333b91ae5f27ec79d349128c72970599b45697bc59178bc418ab741642aa7769354f840fcacc3a30cd375fe48aad889af2f799fcf1ef)
(br 174
(pk 8 23 0xbaf28f2fdb4b1f27f539c7dcbf35b69630297bc677cc654974d7ae22fc9fcbf6399634926fd8642695505357bd18a36ba94eee8cb3cc1c95687f926e2cd740f7dc34c7ae51f8c7f42490b1e23700d02d7049cb3e8803abde77bdcefa338a9d9e79d9a89cc88e21ca5db466d2816b9d6c5b4d7ef2dd228f19a0416d2a3f7668dbee84aa12f183689e522455361ad766c194dba6b3b2c8b77d)
(br 97
(br 135
(pk 3 5 0x6ebc8ddb545b3)
(br 125
(pk 8 27 0x18fb0502d4e2630c99bd2489ca37d6600ed3c394ec3bcb32cf6451147b6b55970b858ef00644242e3df2a20f7e7bc3dd16f98d9e0d1e8c307c3253289ca51858255a51c78af9fdd15edd570b83b0977cf3df22423674e4af1914cd212bd1144bd890f94412194780be454f5a6a8a49e73d13c122bfa0b5e19ef0974876ddcb31ea432d0676716bd3e6182c716b2235dd0f43c9ca0974dec00e5972bbc6778bd12a0ab928f58bca0ce2cf0d31f03e4785b2c123bc4a72b4a8972a5fc2529f2fdc6f9b3516a5badb98fadd891879637e12c0a3de33dc2dd393063a2f1b810eaf0d7786e6fcef0747a8c7b51887c8a93479a081f04a7f75a5741a781f65a4cf78f27e8d0235070cbded)
(pk 8 32 0x1b31fcec8f57a49de5dd32e8be59eb134c21eef8609ffbce7cadf85f27a17043b4d199e6ab2b9ee84cb1935fa7902cb1e9ef1e1747eccefe981cf733d2ba0cb33881c7f77f88f8eba123ec59e23fdc7b2b9c4e6d78af82917ae53dce503b3d419c89be4451e997d31afee326bb0998f77317569dee4e2a6f4d3bda1fcb929a6f8c61c89e59a5786e76df511fcaf77858c3390a9c203bf9cb3c2ec16b9a90bc724aaf2c33e9fdf46035cb3c61bf8ce8c32f1ee82e61abdd3678ece2f2b7)))
(pk 8 22 0x1082ca2420b19b2da7cd243d204b85b971493e8a6eb1b48f75bb53dc1e0c05abc2e7bb5199648b0663e6303b4b7cba658af3a7273e2578cfe092c8ab27e87008a1f5b921daf29a6197415f3e3778d96b70185d96c871d8d3c0981db71bf7b0b75787a0b318ecc302637e52d61da88943d498b89ead3c4492c9a6a1d3e7d40abc4ad9bc8b9ab3e0cc7d73c974fb4a376882de3128b84a7b35bc63177bccbaa2d4734ad7a3)))))))
(br 106
(br 166
(pk 8 29 0xfb60251dba4e4b51229b754db911d7320e6d9edfe1086b0d5c01013b65c20ba674e455b35ee69ff23fd67066bc23bcf32598b93b8e230e3c8b4a8cf623539dd1e41edb772c5684bc44965ed9f6221d22813e6a26730d3db5c8440d9e85da4831218f5359e00eeb21cddcb1e644b876917d419f86a3fdf446453ba89fabb65986db04ae8babe222534c3dd6df59e18a9e5869f07f971d21055723a051e2b8c3f2472a2ac2b112b7455a0bb0f741155fca9aa39137412fa14dd7bc87a0938e7d51be2232cc23453d8af221589869e5c37effdb05dc73ea3d7c6f9bac30553a7ca697d7471de54e47ed915e223fc82a917888238e898295c41d7ab546534277d2cd07ba232f8af45a45c8a7f166bc639c344c467e2fa222afff3)
(br 174
(pk 8 29 0x6b90a45655c53989fe594bcc74189acf30f0b2cf753912e17250e322e4a3130d5aefe3f11b35169288915e41689c783598966a77f6cd13679c8ec24910a30f9770fceaa8ae8f48f582b939fa8c5cfa8338a4a89865319fef2247bb913118b89aad8e9fda8744a27421766b3c2861b51da500a4e73068f0bd2bac74a57f06c588c3212abba1f4689dd6be538d40e7731c39a8cc7350c976e9c4b2839115f3cb7513ffb9097cb31a962c331cb37c59e9234e439229ad24b9dc284755d6bf063f92341864ff29a3c42fa7151b662e58d13ae4a2c7442f3afa45f81c767d478254af23527051f6a8efd63a3eaf814bf8b5d)
(br 198
(br 109
(pk 3 3 0x2be6052e0557)
(br 62
(pk 8 22 0xd3dfe2a5d962460c29ca9c913f29d162692ce5acc30cd0a45d38e92cc33e9771c3e8aeef9a64b91c3e66ea0ea80bc8a5e0898e729261b8e12cd9ab208ab94718391491d0fde64a4b5511eaaccf862c2e56b30c9021dd3d117b2c64924e1f89d551e9788d9b65a2c55efc85c8aeee6434f1f8e2fb130469782d44c3dd1715683659ae943db507fba79a3950cd703f26b6e804e3b21d46a8e509f2c91575f9ba05832fde6534afd62fcf36af7458bfa239514fa2df54a8477259d5b3585cdea35442a2fa11f58285626798b528e8be9)
(pk 9 27 0x186dd7588ebf02cd4d66e8ca0cdd433fc576ec88d4fa9679093742aaea24511c593e2abf30ccfeb0a9addcd48d654f671c76598e39b6bc2589a0cc333facdb8cedb9945c88e2e5db459f4e3b665951d229a3ec4fcc47b7455a7cc341a26a513b6deeeb732cce91e2308d4bba7d759391f1671c5579f9a72b94a3132960cb30aafc0b979baa375a26d9a89f8716de3d64911d75a26dba766cd991e23f2f89646ad658afd4f2491494bdba493f2c9ed454d08de44ba45cbe78435ed8240900b75d7549f48b6e34f6e8246b8b3d96671c8f3f11a8bcc28a7b6c272aaa0dea066ac145fa9a2fe0d623f0ac45a4a608973087f22773e8b3d61fe69ba6192bcce511782b225c538f20934dd64b57c3220b3bafc53c917e4b546797536ad882cdbace60c253ebcd9a8317d224e6852a862058a8ec8b9bacfa8f41f3238b3c165f9dc413ddc8ef55244e2b851da26e8c1026555db365321a3cf7571d0c514f3ccc89bbd3c88be926a986256905518b28945e6c6266d914a63a252fe948f53bc97e9125895e6618ed082b9caffdc764305497bcb)))
(br 206
(br 78
(pk 9 31 0x2189c43229fa440e2ad0f84ff13c46de12fbc305e723c506e33e1fa173201dee7e910ff367d016ffb61fe5865a5f10fc7b9c3db7f1c7749c6dc9259ab38a12476e97862be2a05e174a6b8e7ef1730a89c3cb0953f7c4ee9160a0432db7b90da4853ee3af0058ea1e7a04e3bcda4207ee61725f03ab6418d15ad1c44267165909fa7cc11f82f6bce5130d56bc62238ab596d795af2dd79ab64e1bc06774ab6cfa126e851e21bc36fdf147c7d99cb266d5785dbf445e6ace19a6399f5464523a460ce381f21308bce3f3261db8e3af24d68e6935b20c2f0ac4c2134f956dd4397486a322a2615d7f912ca33adb228d075fc574922be2b8942c5837572b9840d117b88e38d76fcd31c7cdb60d09ce61ab97c9e6f3a46acb950924426b97e279d79c98424148c0ea7ca9af0043271d9646899c9df747127dccc227918e7c0c73f0c7f0bd5a71d968988ae4376c7d5f69a5)
(pk 9 34 0x414fababb336459ead3c72922125cbaf1a4a89a60b7584a8a30858bbc67b5115d48477b1a17cd85f48aebebf2819d854fca63adb0c21be2c916dcb35f869220b24206226e2978b8ff53426e649122f3cfef30caa86b4ab62fc29c918152e453b8ea04a672adc88645f9ff167b12857c74bd130d5569f21d056457f110bf2e395a40e453b8e94cff2c2cdc4e4e3bcddf6dd5b2cb356655a898682946e6555b35af49388ab23aa97d7ed219244a8823f039feb72886adcc479f1fd1a11e4916f89582a2ad908a86b364b02af93eadf3695f95bb607336fad420829c7796bde33f908df23956b97c764551298eb6cfa1d918fce26a4e658a32ef25768e2fb538b5e2338eaa5d0396e775fd2845bdd5c45e58ea5e4322eb2f9ddb63eb509114fc2fa54a37e2ad3e1943))
(pk 9 35 0xfc5dcc8cc9667338617f3a06d2f8a43c69e5d0df5717418044396bf6d8e94c6b0764f49fd71e7709a1347850307cfc0135a18be536847e2f1104461b9b0a4a2602c9f74ddaac6faea8d4451aba38e35db2d9ae9e4509aee30e94be139dfad220d3a5197e2c231e49e5ea1d1334d8bdb0623a23c245b0cfa5f3b91c35e622c4c6411ed90d5dbccfe6da10d44cd4eea2a5d2004ff1cc9cee7f9f8f64384b6cd5d165989471c288bc72b2c7f89abb49528e6a33368e59a26c2cd11e94416439fecb45ed9b65c8a0b36ddc6fa22f491715f2cf2b379b3cef22530b31edbeb6b1a6d2a279189be17a959a7f7990ab66e5cf4913c413dd3f84d3027bc454d9d3da72cd35d8915775b3c69ea25f3da070400d0e2f80f9eda8d03afca400a44854a925d17343e0ea25310c45963f64f4a6d09b5c112a0a76daea208a04f63a5d7965bac55bb542a2197a4516d344f213375e22e41af9665505ad35848f71ee6b8446d756a22357d3f2fa44a21a5f8b1c7493ea34228da432d121766ade787a783694e63cdbbba0c5ca3cdc59e2090a9446773fbe9225c8feb3fdac1abf121c245fe58410a59aa812a62ab7)))))
(br 98
(br 109
(pk 7 24 0x24d55a9472a3cae3fbab289aed0694a592fa55272291e608298cff573318c14fa366b93eff4786ddef1c76430ae084f573d28cc30910a595586f59cb133887ce38259e8c7c823f47892fbdef31dbc75378391f8205d99de97b42a0aef2e3a17336ef7d96e935110c155df5b4963b1675882cf6d9862ec177)
(br 151
(pk 8 24 0x14e453aafc5dba535a45f8c3cb3ae9d8c74a38b18dd63303e3d9f946ea199d0ff5ca3510445467bb2617f46ff1569c242a093b182bf6a27dc7cd435513a8381338b2c54ae7efa048377fd18fcf7b601d8d965f81f786d251f58ae7e1076c579db59a5d6216312d7ecb1b0e6589cdfe13eea8c5a4cdb2e4b0e9a6be9f83756ec4739f396324fcc57351f88b22edbfc77342588cfc8e2e333949533b347fedd38c607eb3a79ec2437dea2cd3be2cfc0989e2a3eda7809e6cdb270f4660cf6cfa2794717ba45e91e2c340b2c8e11b36d4a8cd52604c54af31a887a74ef4b049b6d6138e9a596a6dc4b2090f4c7d61b8f)
(br 102
(pk 7 23 0x228ab6d30be8bf7727d5e6d5938808904d36be9eb334af611b9c48ecb511d8cc9c0463788254cdb5f75e48406a17d65baf6c13f5b18e837dd3af32113ed7567f92c66cb239aeee15c76933ab2c375df457f95169151731b6fbc7da5)
(pk 9 42 0x104e88daf00d55a7df67133d5bb36aec1472987d62aaaf26a470f424cffaddc121ffb908ab23c7fb67f820bacb757bec6fcff6b529b63a3f8b15eeb3ab3f45becff6305bbbf59541c54ff5f9d61136c6389c6fd6f31ab9f03e2a073ade7de5fe79d66b2fc7f965515e3a0a6af71daaaa1f6a4564cc619b638ffde63936689c749301fbd544f3ef5becfc778df822aecb77d75a7da59eff65837fb454c6c31af6c3d047db692b8ebecefc8facba5d707e477babd4ada7d3fc3bde8f45bee043f3bc373f7f0f5ee712191fe647199c95cee4fb58ec3063c14d689bfbdcc34f882fa1d3be788f67887dde89ab6c2720a3b77cefdbf0fc6b7719e6b77ac122bce59ecb3ccfd7e1c9fce6db9c55b6314becbf050d67d2d12c455aea52c89c639f91c8a30d5d167d409fe9f779a8eb6cb83baeaa2a51eb2fdb62f46149d6bf1f857f5d38bf090523dab6884c351ef1c544e88f7da3791ad1fb6518b4b))))
(br 121
(br 120
(pk 7 17 0xa28fe3b53e176c48f6270885d84a8be0dcbba6a232b207c163777cb207daa2252b9a71302833b4bea2698d17cf6cd98e6f9a6a24513b8e044413a9a62bc8a8d8941e918e9174db4c7f2cc677)
(br 210
(pk 7 24 0x17dfe15262317c6964df53b09ab28241f7cdb962cd4596d661f31df77966cb1937d43d5a2706b354ec2cb0a504d59b8355e311b5fee231ccdef510ddac714b1287a2cce39618e3545262777c19dc13b1d4e504b329a8b449ad5e0d310720f498c55b7)
(pk 9 26 0x3586b7d29afb59668d608914e4d05065c01b21e449f17638943e068ab5bc4d7d991e3f11fd3e271fe27710aabc7fbc76c3a75bb6f8d1846f67a4cfbe95c50fb345c158e048220777cc737fbceedd057190de4cf63a9760fa341f711c60cf1f4d9f15daeff249ca455aa7613bb3d668222ac5ccdeba98498c8e59fdca29cae3355a3c7d003371938b59baaf138a71d6be7b462a4d789cef9725fe79a79d6d6231d5e0c95e1036e9a66388c2469fe2f65f106483aaf976d347de6b93359e23064de7c57f324953f7caf3b9baccba6e653ea1e10f05e0deb169a34f6bd6669afe01d5ecf1a6102f9a4bf8e79cb994f82409d360c247be5ff8a4812e5bb5bde0abad35eef6ba8d43c4f3fbed2f58a49b869f9b1da699e99e9713e6807dec83a334147bc6072b89ce50dd9e8d27c1767b9baf63e24c1907223d29d855b58a5ed35af6bba64fe6bedac69bb92562d35137987a8f3a82d9bbadb85da0103ef669b81424af01e4c598d21ed2dcd5b6e71cb)))
(br 119
(pk 6 27 0x31ae4126a7f07058ad184152843c7a3138ed78d0464e263173acb27dfea20a7d1dbcc572537cbf)
(br 70
(pk 6 30 0xda236bc9c6ecf4e4d05a912be9ffdfb69102bcfec773204fbe3798f8a90c5f5ca08c5b7790d669ab2dcf67107a74ee632fc2ed6a5)
(br 112
(br 135
(pk 6 22 0x11eead9ecf4667b05eb32572cda9611bcf8f185a8dfe251391c0e0dd8450fcf94d3fc347fd490c7f05b1862c723dcbe87233b410465a8e4d585d98da91285)
(br 105
(pk 8 25 0x64e4395379abfb34fa093dbbe4520e8cb8a3d23766869fc061be6c370723ce7c86e2f9e1b9c8506ead9f6dd9af24fabcb306b886acdca6956455f33d78e3703938e8324fb5c5cd71979370d3895e3e8b9d43dd23e8b938033fc4e17e60b99e926987a735588c2906327d212bc7f11e93b35c08c9543f5594d31de4a87c65ae1e9fc166e34f1e31e04d261b849474f4a32493914fe6a3a0e6b84ef63d848ec161b99b076bb122ac63a9b47061a697c4ec25c2fe6721baf1147b2aeb43d2133c74ec0c921dae5fc85c2ca1de4f1a32441cfe6bc8d8f946518ebc88a69e2313734d3539fce4371eb5cf8d3d155e69d82cfb43cf1c61aac6e7d0221704b729da318f85c906f467d2acd349e53daeaf0fb845f485ca5d062799030f431c34b8cc4ef64873e82dc7ef)
(pk 8 26 0x3bde77d190c0b02e7cd5b3cf6a62e066fb66888839f372182f7d1f51d08df3533f8424f7a13b6dcefcd11fcc0bf27910beb5cb337ceacf139148ecd143ed6556729583199df4645273918bcdb71bf3c4c70ce8880607cb32e8984ed12a32199bc6e71db33f84e2ecd589a139d9ca26147d7f821a37d1a0b2554e6b846e088e9c72299bcd5ba62913c50f9859e376b3fdc4711055b1c543dbe1af28f3be9c15e33979b347416c619)))
(pk 8 33 0x9d14df02aab03998b89c43e71c8a25143e51c1b12aad44d4df0b8a6b7c6411143cdc1434e67d7ebe4713ebeeed71ddaccfa5057195f858ffd2c23b20dae01f5c41a30485d9c704585a417de9327cf3ef01c38fde20af92441798ab7dba0b448c7c0abe110d3566b9bf27c8de09104d527dec7373bd5e0ce1003c6fd763822e8307b43906fafded9ac41b9e43479fc12e829317e0c8def3103da41acb0d18cd86e9f13da8b9e6a6cf5378d589573e23b6ccb25729b6e1a1bcfd5606a4b517176bec2ff1b32cafa8ca86e83176b10603e32bee22169a6d734a20f6a4c559b172bcd6710dd2fa3be44912a0bc37473b86b49c9ad4a0b61498efc8fa717dab6cd2fd2ec8af1c14e4ff79a958c1bc89cb4b086a269337c761ea89d)))))))))),
(br 86
(br 105
(br 102
(br 146
(pk 7 29 0xb4651ef19d5d5af824a6c3a0d9e5f8e5493bd15fad22faab69796cde64e1d0dc64bf3a9f7d61595661dc6530480fe73ad0da4b82f90f4a75c9925a8081a4dce2704432be0f331d65c665f03cd62daa3be446fae4948ee95ae99564c52fb0dcebe7792ad6b86392d3f1fa66ba126713d627bf)
(br 160
(pk 8 34 0xcbffde9378cd37e9d40e57695997031bb0f964e3158683749ef6a3cf78695e5d85c43c22e10a579d5a13fefe30a4a29d4af2b8ac35fb131fd9e6ada890486bc6c27514cebd90395c134b9fda984afac1a0a7f3ce15f809cbedaabf7bd133f999a969aaec7587756f52b9a8cde427fcf7c4c843456be199fdd5ee93e0bb30b8fcd4146a5e4bedbf4cf7adba33212f9d93e09ecf55fbad9bc857872c8efb0e5d7c2e19fd6910832a9aa61ceffef5677dac0aaa663bcb81c32ddf50b95ead4fffc21f7e95ed2bf18e3c64cbf3fcfcd34af7f1255e74eb486718fc57ab40ef513d3ec71c6fe56881bcedb9)
(br 174
(pk 8 25 0x35615c964eb89b4d539d7fa27244b4af3fea7679d7bceb37067747182f7e1ff9353bf08e46b49bb55ea0afeb6782433de75909cb8c5a1ffa8cd54dd803efc387e43ba38d5db77bf1b99e8fc6e34718e59e6a09168fc37bd7ce87217fbd5ef2c2fddd965ce191cfa8279ea193ff21f4d2cbf5ce43610d3f690bd50fdf163e33fac14dc209d64d1f86466aefbf1f1024b39eb3da5c8ebd5ee857b9926441ef2c8933e1c3ea4fd0d7594c4ed2aa376b1cb5d24ec9761c66aa397ea5d965cea6767bca5e899aaf86697eeb662d3b)
(pk 9 24 0x625847661fd1aaa926f0ffbc578ab61315e9fb3279e13bc14d5854e6e6615bf4db4377e3250f0180a01f6ffe2d23cf0e3f3564350f7e806ffb48ee5e7c468ab874897effb486bbddff3255139abf4fe19eb189337fddeefdd67f53b5c3403697eba93ceb9333d7cfe57b0e8f1fa4cad244ecf54e17cbf6e8edff04bd94d26c381ccc3b2e4984e126a7fd51de33f8b0e5f8fdd671eb868e9bbccc5ad9fe89f2b49177ebacfe6db97fdac7b33c1fbf1ab2fdba91173fe9ad09f9303ddf9fdcfb6f8b76dd7fcdd070c84409f518f81c1f8a7afb6dc8b45f61cba9f33249cabcd4527f36c20e1cbf78724d3be4b667f104d71303fef07f515bde578f14c9dfea917380ea7e1218dc3c7a7ef3bc6b3cfe5378ada834dc07e70ad7420eef58cff88fc99006ba6a5f0d168dc9e758567e4ffabc9d6d4120dc9ebe7585b2237739af3d2bb333adfd2623cfd22332169bba39c38c8f14f86803e71c61a8617c38349e21a1ca70d57899ef0ccd45c0efe3f9ad6ffc29ce406c2b1199322d56b3daee31f88238cdc4fefceb44c662b06bb61b9eb744e42333fabea9d))))
(br 112
(br 123
(pk 0 0 0x0)
(br 109
(pk 8 23 0x304e9cbb31e7504a9415df3bdabcde33fe1cae022173a1bb8c3387765e32b9563523f0e5495c15b38b1c88b02d7726534558dcc7cb8112bce6ef53d31f1b85c270e3ff8dd90bb8c031395c9b1872fd59671a8c95e6624c125c3456eb79d5679813de3b39576ec8645659cb4fe45aa35553f0599334c4ec48062b0bb93526c9266eacae3f20dfdfe0af0e2d3fd82ec8dcead72281e2704aab67a9241d507)
(pk 9 36 0xfe3a0e37f49cfa4aabdc579d9f1394f2c908fe42735acb419c7de66641d37b0a5e35d2ec94dec3307821f3a5c8a2d1f80f7b9364f8b8eba8399ffd6789db33f60cea1365e1d2e39eb33f08fccf26fbe18757a3c7281e9794c0f9a95de97b168fcea0e0355f9e834bbc63ff22bcff67077e0c1aaf8f2b85d4da40e39f2793f658ddede35285da967158c8aace82f398ddd607b0bab7b9a94c145ccc4dd8861fc94c0e422b83354f8a4e3ec4b9cad7f59fd4cb15e530c9a97ec19ff0e07c39d4fa9fb4a2d0eddf2df915825cad678cfc3973f8b5d4072289c5acb478e50c8254a5724f466742ed342e752f3a9323957b2c5aeffc89f57b12a7a268ff5b67d703bc2f626884cd87c7b54986f1a2679678ce7cef0c9c7c0f7b81c760a3f922c5ede3617f124efd5e42f6078dd062d1fa4cff77d51fc9b0bfac581d971caa56595caa56619a94c4de1c9f333fa26b38a1f3fe6eb7ab9dacb39677f7eb5d1e092bd847b6a3577dd5e2457b8f814063af646a663a21b8cad624e37e8e9ac99609f9efe456ecfde29be3ce5d5abb46f64f4a6a81be253c4f156f7228b8e940ece7f9ec64751ace8382e5a6af7f51ec0f07ff)))
(br 97
(br 123
(pk 5 23 0x3f7b2e42a76ebc85f4d00597deebf504a9b6b98f806534f8b4af358dce3)
(br 116
(pk 8 29 0x5cd6dd8e5134d6cf5765349109d9c25b36141e0bbe77cfa9b3cb760300f8e56167bbb22abb352bcd6f61e62d87d62cf2f90a48b506fc7c559c8ba3c09746bdf89cea09bdeae08254ac59eaecd6c26a5d02752b9ce1c025a8b584ba4d11dac6a327277ab9d493d737838b397eb032e6f26b9c0fbac5c4130c4d8dd8cd9ddfa0ccc15d8759dc91cc32df88e5dce26fbceb1a3bf76af11dacbad9bbf2b0e4ac12efb178d5df6b3a882d98d64d492e826882bac48ac5cf62bece66134d73e6258e376e45d83df8d706199740e750cc21f394adae19624d66b87718c3909869260bff79abac61f9136208d4efb3b0e3246fef8dd83ae8f67579104afdf9df09dd)
(pk 9 25 0x30648ac32138564730c269b9aa127dcc9f1a89b0bc9365359c6187f26ac5e7bf2110466ef8675c7199e1a8489109fc723773c53dfd0b09a6e1f44dcef22b26c425200f5c93c48ddae83acfde187671bbbc44865ec1fc7aab29bbe2710456576584f9eaa9862d048a6d0936b3fabbd256fde452549245794f495bf445f3ed99f1371ffa79dee36169a06cf94ea92178d026b822dfb070f9dfa4bc6d9bcb0fbf584a754c4c73670cc3dbc666e46e6b62609362abf442fef2c3e35d8a26e4732433736cc269b8fee369a2df936c2bb6fc8b2295f077610a4ac59edd3f8fee37972c174f78d84e619c4cd99b8fed527a612a90b91b9c6d989be6fc38baf51f99e4159c4d9fcd63fb515f581b82aacc367916fed994a93d186e49384fd2b1fcdca91a9aadabac7b796b0c8fc537c59fc9b06604b84d0b93608794de8b3526cea4567a137e3c1104566ec43e0961ce300cdd96b27a293d98722464ae17aac7f0c838b7e1593677c59a95d55fa85226f660ff670c9c62ad89536018364c9b038ef26e0c5a8e3bccfe72690915133711f83ae61ce3530820c959f80ceecaf5359e922250609104c3038f76e4649b458fd5594c7f2e662bbc38660e8b5d5f)))
(br 123
(pk 5 19 0x728fbb303536c4abaf99e91597a97bfab08bebf171f95e01b48dce3)
(br 92
(pk 7 24 0x1ff3fe666a19feaabca7c92721719aa934d40f0cf583f053faaa3ccd7c208bbfef67fc65f58ffbf3dc08667f30775eea78b3fe84ffb0c3f6efa9bb067a87fd67db9dfee995e9f6ba3c99038241913437bf21576619c91238c15558646e01b2c44a2c85544e7b6b49882aee37ea5ebe1952822c145b3d352bc35e4fe2be0472a9d84c3ee408bfa9adbb87)
(br 77
(pk 9 24 0x11223cbf3d7acfcc34bec472c245efc0335ece79d275bf9a91cf76a5ea81112ba8b359d667a0dc12b199dffbbc98227bf99e7df59ad4ae33dc2d3f3fc18e31744d7f8b2ce45bf95e5d16b5ddf8060fff3d45a7f98f9c9e26066b39e0d260195e3377e5d13c6e5f8899f1c67ab3d4e72fe3b00de657bbf42376fecf659a9ad1ef1915ef8704fb959ec388fee1341acf53bfab621d99526a2578fbac991684d42d9cf97e7382679b9e3d239aade49b18244bd5e49a16fc07fd49bde2d4730dd623bf8779bbfc4c5bf03f98e3d719ee3ef9ff38c4dd2908779ea407f664bce7ef3cbcf338fc78fb0f80e4d56dd6cf4ac2b60b5cc5e38c4d934f1f2cb81a267fc9e112bf174b38730d4ae4073fe738234333f8533d1ba8bcbf38ca92166756de444bcd16d9bac1466d4b0eefb4d6a2386b06ab5f)
(pk 9 33 0x662b57cba579fd85b377ec3ed24f7ea9cbf211ff19b084deb392162f50ed5bbf491394e42af1b8b47fff5d6bffb0b91261d560c5fa38bf1613b5962177673c26f599efb3596649df80d670065f69827dde59fc934e3139fff19efff09361a67ad561f105d5817ae488b87381f8c561ab11d724ede60c3c177a9c663f15bfa10ac098311f05b34904a3d6fda90b7f1e5cef3bf05b36ec448ba9bcf492833b11d26ab0afcc9b1fd57c6007de3b293bc8241fa98271afc15a493516831048eb4f78ddf69a0b87c2697e8a608adea7e7a99ec9eb20c113cf0e66be496ed87658823344c448fde669bade4f6d622ceb3b92e70d79bc67fc215852fefb04983eaeacd31de8b38da51ea77d8b7768e20bdc66c395ecb304fdd66b61b383b553fbc620c9304fda5890d15b0e9f24a2f7e0bbd85d7e5ffd3adee224664545a7de426eabf574927bdd07f82ef15ab620bcddf0d1d915f67786b5267b671c685e6be104cc7f1c64deb1fc29ea41a28ef08be7bfa8699e9f9afc8a7c23356da90d41fe8fd2e0489abf870645bf26c7616ff04f601b338ec93d7e3ee9e071a10f75613672a9cbaaec8af184dee53cecc66420af78bffb5)))))))
(br 100
(br 116
(pk 9 29 0xef6cc5dd4ae5f9ece5c61d190eacea6d2ecf62e6b330b8650c5a0cbfdd58ae2e0c99c7842d4e5df0c8ccad4a1670c95da9c6832e3321679fc0d3cc4cbb584db7c6bf52fcff8b0ccfe1a25459cbcc6bb38d705d97568f3fcbf528382b7f15da90b3d1eead4a72f3a22e9d875e5e60190a2d5a43515036153673910b82ed55c29de3be5c6c863b799b9522143205f559cff512703620bd4e4ea913a5447864df78e2cb2ec95c563351153fce4159e86fbf1a80e7b15fa8cd82f275e797ef1975dfa889fdc5ba0c5c2e140a733fa2d062b3a9389a353ded94d940fbf59dea271948832052e36353f4565d48afc365426cbab386fbc193a3c4ec8eaebbf0d864ecb3e4414bf073bcfe0cbd4ba1b2e35f739050ea5d062acf05393fafc7637740d3fcc4d589c313a59cff71bb20d679feecb1c188df215b919033b37c7bc4c3235f3ea13275d97db3ca671bdc1de63504a57674bc0f53a4419479afa883de3d777060d6ebb257138d8ae7306d3832d57e1d513f9be27158355fbf4701583443f76d747199c8d428e88210f7633671d8af1e03ebf7eb6d254a5d5f)
(br 154
(pk 7 31 0x1a267cb4c8bcf5f512e536f33bf894ff06f0af339ced59728754f1fc9a19fd948fe15a429aa5495b263ff5f790db3611c61a2ac2d2aa7f82b97b95a5c77c5a95a5845ce5efea265ebba23eb8eb396cd26475f7aa8f99d6d6759366bf7ea7)
(br 109
(pk 8 31 0x1b347793986bbcef76fd2f77abb8d130d7946f153aa881c9a430528292aa1120aad46f0395ed35e4225c6aa3aef931752efac2b7f02b902bbb573929a94d51eebf510c8235f302a8eef793947aab3f90d5d263611232fd0ad6a19a1829fc74321d01866621a19b91b2b7ad40d161560acf5168349b040f1e73db1a8acec1d198aacc9089ce5c0d2f21866176c37d994f0ddc65973bca054da2df67391)
(br 112
(pk 8 29 0x7584a4d9cf5bcb7d9efd03ca6a515bc67b03834df38c7567f7b04ef3106d27ad40ce9a4d24dab5d5a9c66a786a779d1b278eb31dbacb03d83260d9d8c7073d94e0cd2104e367ad5ac6e80dfe095de762c2b6e938ff498644a356b1086c4a033d9ca8184e148307309c9dd501e2778c93abee28275791efc719b044e419dbcd40c01c441b078331b6f8ebaac9371bcc0f219be19ef9ba197fbdcd641d54597029a520f929e712591a89e94124f425ec91bfbc37e4c1e47b8f98f89dcc8b2e5104af61f58a4a3c26ce886a7836f7ad0ebc41d1beb3dd08864fefc27692109de484e94f348ccd452f2df2c8eceb1d9cbcbbe7f9c6d722006df5d)
(pk 9 31 0x4d885e324e0b9dbe515d0d7d9d5a9cea679d36fd04e4d9703ac5ae7b152b8ea44109d749a74d037ca44ddf59d3bfbe6957040c27a54250a03998143b5378cb3d3be43e78fa489ac9a7f4d326691a5cfb03857d93b30754c87051286b9df6bf3f522479749498e859f2448cc841442fe053ff58ab51b139744dee88f26cdd8afbc3ad61bed7acfb1a4790a9b2e885a81ef1839d6f7a2d73ec74196b53374a8dd06f3a4bc6272101c844e59797eb762063b2d3ba76a7fb1b1e4362aa6f2bab4d5bb2efba0babdd129d71e23fb94d4e815165bd875b8642639c81fec0db5e823768e2b51170db75ec224e44db9c379ba1bc4afc03f5a3d448f2ef70eda8ac28f2e7ef765b339204abdcf72ecb350e9be8545e6590591f507faab2fd0d3a89d62422a0ec6c34fb7565b044dee82b47491f64dfb829fe1b47a995c7d9723a4bdd2642a75362a8178dbb20875dd77c54e64353bdd1e53d708274aafba3df863fd9ecdd928177cffdea6c86a769212fcdf17f13610d05f56592344a24d8df6b38c51f5533a9fe60b5182d7bf1ac988ff55d8b)))))
(br 135
(br 109
(pk 9 36 0x2ea2c96ce97a8b3cba3725e0326c41ef09b4311d4f33c9e79d3414b3d56b84d60aae1c57cf48a530dbf41b9d044a61b6bb3cebb677f5661ca6471b9fff245756a25d92265ff1b9882827f26db6374bc56757e882d70e957fd021bde45299743671aa829730e55fd3f99f670d8dddfad04da3dd377ca9134126a53c8a5356ab620d9dff1abc390c843524c3fe82977d426d7e494fb81a5e898dda13117ce7b47cf932b15997033bd5efff92113d5a2089fe73736d0c549a8d2fd861356773aa9c61a0afdfb1fa0a372be2671ecc1af7ab5f7bb16aa95e433be267185c297e79d98ba84cf377e9e5fa348901c078c826d5f04efeacb39570305183875147bd4ba26cacddd509b0af0e4512f8c113bb49155530db6aefb261ca61b74dce2a618776c2d61c9b63e055f8ecf7bed555e0c97e843b818ad135779e86b9)
(br 103
(pk 8 22 0x9b16337d889391d7a874049744c3ae5a497e5e1cc329bd7f43bfdb9f0d7d8f71647c124874663671eecfd134addb6cddf9b6fd353a4bb9792f3136fd5162a8415427fa230e547224a9ff70eaf30d2f7aace2e8befe7b9db69159aa4bd49f3a2534c6a6dcfc5843ebae759c9ff2c21e4964c4c899cf7c9f313d4b93608900ddf171510d1089f7158a79672ade31589a7f33c39e468b4c37a94cb74091f5c921b45)
(pk 9 32 0x17f3e3125d0526db338d8457fe224eaef9148526b38e7df8544de1cc1db0dbf4e43f5a94cfe2bf533c9b09b8b77dd910f8cc6a11382208cdd92995e37471776c2a308c9718a2637050d6d9fc6c136471ba26721b7f77e88e41485b379459fc4db085489570bba8c25c44b0517747ebbf1b2ba05b6ff9d75c15d9da42117f7cfc790bf5e3a4c8a0de10f57fdd838e53eaf5030b7be6a75dd31f1172dae696b29924f384fe4fb95384dbc48659fd4c0d966bdb10837ea448367f7181b73df87f9f5177c62224c3004ea6e0e6fe227e6495a9f79db1fece4f971a66fded9bbf087bf0fed372e31abc837df8417f27f392b8826b0db74846ed98c4534891efbfd2173f90b6db361f5094c2e7be0c8ada51335ece6bfb873745675498e5bb2bbd7c3884f1f377a79a6ce39923fc5bd47fa25126cd57453c571c97351efd4f396105523c4f1fc39148524c35159ca856db6b884c3b8c34fbdfce6191ff75131b8e6119f003c38dd1ea72bc1d022c50b51cf7c104561bc3908ab5389b6598fb9cba548a7da9d244d35fd3302b167f168c466a2456bbbf13620ee831dd4257299c66b1ba39d)))
(br 125
(br 109
(pk 8 31 0x478745dbf1ee369aeac899289cdb3314d87571a9b9fe19d10de4c7f59490df3a326dc891347037936d936c336d220e26587f23f86bbed359e9137cff049a8eb9de4a835124d756311a21f3f971feff81caf4706b8db3198373ece1362ce2d79ffa3bec85258749b6c6e61dbe917315a7f1759c624dd53ed7e30fa5dbbe25cf09b1afb4944cdf24ce8ae59f29105f66732bde455e1c93aa4483416eec21f0c974795cbf4748fa96767bd4291e2aba01c54745af23ce1cbace4d144fe75062d2b0e9fc6e83678d7c89d5da8215cce2523fd43ec53bb4ff9056619d69acf049bb26bab09ad4ff3d45b1f673c9122bc1906af1b8cfd34ff5f1f1046e89ae89fd346e89b33d6c851c2e6a7aa3c9057473fd3e75129af9913046a5a831ba44ffdb05107b6b3d5ef)
(br 120
(pk 6 24 0x61f737d262b03908dc15e448b04af874fa44e9d38f6125d45a5438acfe30d895381cfe8e62f1a495d1fc29a49bf52aefc032bce335)
(br 106
(pk 9 33 0x376691bb0ca3956a5845629afe22486a6df649eb67bb16b0bca2623d9c1259c9524e80e8f6f86adfd67c3bbfba0a275fc1bd841223b0349dd8b4151fff309ffdcdd33d3aba1d79cb348eed875dee9b08c4df536a1c14e65ab65c8874272a1aa63f913476b1bb13f1e74110d2a54e34f7b37c8f251efdc72925ff37c0f537a9ca9128ab0070e3dedb2c0dffb6dacd35d5e12ce504dde1dc7c1d56d99cd7e54e27612a4df2bbdc242dfedb7587159855fbe067af7e70e252a4df65b6608bddd339412596eb6c6fc4e57536e716864a872a98577b169ac57227fd74b869adff70a72dd9eb395fc975965904401536e9b9d11049523b6cb9674fab6cf5137d1e4e6b298ffd9d84df1395da9512ea3d87738d3567659be5d84ba0778d44a9d057cb3390d85a974f6db9d9e9241d3f22678536e87694510a7cd6a6df673d9cdb6f94ea8c1dd6cdce0cd9df65705693bb2ae9ef74085cb4bac48a6ce7ff49211562502a2fb4730f9637f49a49f61cbb58745d4c8f0a1d37c8f549b)
(br 123
(pk 6 21 0x7189badf57e1c8edd95b15356791cbb66190ef2be5022e63f96531698bcdcd60bbbf0ecf169095ee308344e82965ce27)
(br 81
(pk 6 23 0xc8759c6f8744c1b84df1040f8358730fde3744e7cc3df3acb38f91eba6b1dfb7da8df450751d85825d2b30ec2cb229be71f77dd5894ba55ee270569)
(br 114
(pk 8 30 0x7a64ce30e56950454ae1cb96aec320949b331c7df3bdbb19bcbbedf13ef6ddbcd88dd9f426df8c935482be7fe0d6977c0801eed7467af681374941cefde709a44a6ef7d02f22e970924f4f3a0943f95d6761376c2b1507bf04e30db2fdeaec360c0bf786952b137c2242f18cc9a7432d20aead9ec786f975df2b97791123b409081d24143253697fdac691559ca086bc872bf855a4b8fed9c79a89b10cfa78a0e12b684e828a726566dba833070e567864a6dd2a370d30b8dd58664a0ad25945020f0928e67c793e582b3bc630b7d3e899055b30d38c45b971afbe746dace74cc137f16ea7cb2b1371ff2e26d677189fcf4ead2aed9669bc626c6828df42eaca6d4dbf7)
(pk 9 37 0x9f1eeafefd137935a48b424fcb74a9198c584fecf0de49891e4964c6ef7213fb3d3e6ce21d5a595a79e7749300b7c3779539a98325a7bf24d3679fb26ea81373f54efce9abcbbe8f2e7509b573fe49f24271f77d3e6f9ffde2b8d45d3e3baa9337cead28f5d1ff7917298d675df4fb4b0936076e9ecdf057567547938074a671d3860782278d7f53653abd99c56d989aeacd441ffa3bbefb44c1417206426a2f2bcae81536252989b15476675e3e6672ed9b48252675628ff204a35a267d87c9938dde092bbbe933aa3f3c14efc4a61ac587d1e8982a9d5204a04ff15aeb0d9c6effe6b77e6aa7057563b6137d144992c2578dddf95354a0ab6a726c01bd8c4410d6799e84505fc9f3ff560a75138fe25f7017bf2a3da9de584ecd9bbf493fd8863e56bdc9bbe394125735419acea272e49894df3044dfb95ad49fc3e7f9d54c718ccc303bca48ada63c213731b95e2e1bc9ef23ce3e7f9544ab65040873abbcd41462f71dee8d6f20f1dfb5ff9a6a283d8d553a2644a31f2eac3b9ef72b7bc144d06b394a09d7fb3969e3fc9c00ffe5d549f3abbb63c93edf9319927ce2edd5364709befcba6cd09e5862983c4e45359ec89)))))))
(br 120
(pk 9 26 0x55fa332e9ab12efd02d73c735dd3f88953626ce6244df224d6158d418e6d4297f136175cd234db084e5bb76833fee906a073e69089fb159ad2f136146a7ed36136afd609244b9be2fd2a2e5b844c0a2888b52646ad5a5e0a9f53a440a0f1cc890aee65215c02f889dfa1bfb374572c81eb0ae24fef7ea15bd6071548a9b60b5d02efc67ff2b77406370fd01b125d1981ce62a8113cd7ff71a4c2b85156122a26578cc030d2dc54baa04d63738cfe26f0e15d6443eb4f5f1f2289f59d354d866b30636e344ceaf1cd4fe20671b76899748913ad357d8b503f10c7597d95c1340c899a917058901f2525e3249f529b4bd9e29f30897da81a49fc4a56d150656998533d8715e44b985d2f1a62414fb2bc888a66579a94f3f8821bce494fbfe619ca9b7d9ea6fa48970e7379fe8594f9ab4d738952f39b1278e328e4d84a4bce6911365dfa6af37df9084dc6fd79882f2727e8d038284d973f82587935f)
(br 160
(br 119
(pk 8 24 0xdbf582754951065b7de791a0db5399b65735691d9ab4dfee0d83c6df7b3c8e3360a89cd87d346a76c365cfe5523a8b0e4d9ef965527758542dd1c5a3aabbb1366ed962dd4bab536436d9a9270e30fae6fb2d87cb292275535c6864b89f477f3ec6fd460d56177bbe1a75351d885e3868eca09866a5ac3ecb11227759b88eef0da9b29a26d87ff98735759ee4dbf466754fa4d96371d0daaa9954d5b615270d691686c9f7f0a1c8db0a4c1275608e9a8b82b6dd6cb61ca62745)
(br 90
(pk 8 32 0xd49b7a8e54bca6932b93e27ab4fe07936253a89caec254b52ad81e429789ead6fedb4d27c293d581b7d9e01869d09b30305536eb678061ae679c66f739cd86536e43039f56ce6290527f3cf6429781eebe9887ec6aaf18797924e904557969b87450b95e09624a6192b4afc874bc0f00df6366d88beac38cd2fff8aa74eb1bfd043db350086c32394aefd36c0fc9a040e4530df6ff96804f8926f6ea915a694c5dfe3f83b26577a936817ea398730f5489)
(pk 9 27 0x8f6d81c14d4ddfb90cc1aa2b8dfc482237edb24dde4a72f52d38c8efb1a97138022aa3540ee4ce54d80247517d89eabfe2eff04b26394ae031564cea574791fb6a2f5536ff98633239d26d5d908695ceb26043ba79c7d02ec81c0f3db76a28f7be93ffae6d91d4caa09450aeefa4bb23a5ff555499af5837ccc5c321a14d5bf3093e5caf27aa03934277f39033564c933affed80678ff621befd472b762ab77cae2578dae3a451cbb6f503967ac8e362a868e936422703d1ed35bb5100796936be591ca7aab91436073db5c893c8df59049b7ea2a7f0d18fa11ac99e33b152423b15d982e1b82b4f1dd76a3872bb6dbac4d9d544a25ad344e3522b0e227495daeb13dd4c933b96073b6a922aab3a89fdc340f00c5cd4e3692bb4d1d0dbadff2f82fc9a5e471b2dfd)))
(pk 9 38 0x7e876c129e1d89dbe226a84e5c27fb2b93e6fa99a554ff4bca68e136f57b9411d889238d11cdf390e9778e3b7b94ec40dddae8733e272e875be8a1d59d877db08e64d834d465fbff1e2ff8b8646cf5911e623d526c376aee328292dcaeac76f36bbf4ea7f98fa88affc12250feaf6cc6eaa7f894bfb61d5c93336cbefeddb4889238d897889dd7ba4cfe596cde61defd4d9c673249bbb27506cdd557575a2939bdc552fdb36c4491d743abe811ad5db7c5d9445a4011ca5736f759e964ef7fbed4da5ef31392676f724d759ea2174eabb1ca5715965ee276eeeddf8e38f7fc9b2d09b0da984e6db5cb06c2d5f69a269b6b2cf17fec17a9b1c7ff299cde6cb7bc885415ddef69134e5b32caabccba810d1cc348fff3f9bb26d96dbf561cd346da9dfd9e332ab949138ec9b09b5709bff99eb2a6c411fce55e30f57f4c389bfb248dd86556319787403224e989bf51c63ec9bff8947444bf51c7f2bce5ea225f6978dc6cadf306e5780e45ad089eeb)))))))
(br 68
(br 146
(br 109
(pk 9 31 0x1bc34154f44535633c63cfc4daa8e8b86623f90b254bc59ff23f642795c662d73ed09b2905926e9b7a8a5ceda01a9a44f50ec79bf0db165de67fdd67e2d29a01a0dfa8889b3fc6fde136c33d7ecf5070ff5c6a77eba45e70e5115228b8b64d4a11c9b0afab0ebf1ff2a333dbec6efd7bdb42ee33bce6ae3731aa9bb530384d8b4f629979315ca722d727097ab894575910fafc8642451d28998bf7fbbc471700c9b165ea7e0ad1d8c91eb18d4cf5c39d726a51b05c33452a476b8b45f8d8bf033fa9707ebf151b35f687e6617eb573d54c2a8f8b0abd8fff3bec8601bbcb73d97f40d261bb93471086a9bfe59799c672aa33110e275745bbe089c6ffaa8bed2fd022d7a93623a4ca61b51228e6a9b3a53fe66c6122a7b30d98dfaf36d19bff87078a6c4b5207d82817789c473f1a9989b61c4738dafff1c769e7e929870d9d06cb8e38b1ec36d713a952253f50ccfd0cea6ffe9116ebf05ffe4d87ea6019ec36573d)
(br 100
(br 120
(pk 8 31 0xc64fff95520671c20626cc63335663e17637efc4af5399cb7309bcf6079c4d63c45236627a65b853ce1ab1c067a8aa37cc96eefc4e633d8c73735fd8637fb5dbb05176d7ab2df616fffe7a6c00dba5938e6306da9bbca5db9c1bcd7c4386ee229732c4bd43a95741a6cf531f7fd244e733558b09e2a6d891a78f17b0dd4d83fec1531b2cae26dcc37dfb862498ee7cb03e6b31b44a8762f1cc9b38d0637cddff3d86c006366ee6401f3bbf70cc4c43989788d454e5b5822ec28309bcae13dcc826295a7b1798ed7739ac36ff0ddc41b0796e66438ee6dd6d0d6ae240f95c57f50cee731bfe6b1ac6c0f00600f75d62715c1e13b18c61bd2552affbd5c30e6c77b249ed4fd33ab5bb03)
(br 117
(pk 6 24 0x14d3bbf77f0ffde7ee7becd4a2b31f609ad5b2cbed0874bb23115c9fa7439fdb11a9a64d3ac942b3aa9c6c73ba3bf6828340895d9357fd1cf73d8b5bb54fb5575850e50d62a741a1)
(br 116
(pk 8 27 0x6ec606176151efb0bb77e4e6ec2f026487f4ce9c4cf775bf4854ea1f3d1c7718e33a6b29b5b86cefd8e27bc45bb17837d34780617661350e60688703e27881807b98d1e2e9800eedcd40c033d98e0de1b830f778894c7c7540c78b8c9b00cf663bbe5b86f5e00dafe73ecc77a89b35b996bc8c8b0d9148bd98ec9d7dfcf37d1318a89d79ea04238b34c8b922786825e9ca7f33bee708b16aec8d1cc46e739678681ea08351cc2736d39f3d626ac5a6388df6fd74cf634113c6d02750c74124f7e5bbc4460de3a1b3d9508fdd8819bbfb5c2607c544d9af7bef)
(pk 9 42 0x1bb047f52ef32cbaddf9fe1d17da1d0dbad84cda46173f219a820cf024dbecfb066145cea3b49308574f10f8e519ceff562d6d1d69081a1bac6c8e77f40dee07c3ecbad3c5a5cad4f7db5248e277bb4b5dfe0dc4ccfef1df7d96e274bc4f7ba18f1ef8f1dfbc7c80bd05dfbdd244a272c948af891ae4d7335e9b0ae2b169cd93d2e612744c15ae16e934ed0ec57d22d6ba380991fdc081eee81fa9558ebcbdc85ae45149cd8913a83ba1bbade4754ed7479ba377970df6a20308aebdd1dac5a96089b2c89dee3a47538687748ccddfd2178c4a216fa88845de337c6f91c9b5113bdd5cddc5b50d4dd9ab492ecac079db3d2c993d757e9716857ea420ac06df10dea8ef71ac7852ef6bc0989effdd1ce5974c85250c26f1688da25e40f60a040177e7fbdd44524d89d895367345c44356249b308cf754d8365a27aa3ac6bc6ccff1c52e9bed2eccf0a5a789eef74c158384efcf443593bf54e65c0aa5331674b5c2bf564af7dd13a8a2cf51fe3bc9e3673624efa1c2709d5fd775463d02a0607bd8b24739616cd445dfae7282018ffaa10306f7d9ed1681718368f23a2d02efcff06c06a608d40c6eaa889fe081c7eea9b77e750553a0544d4a8368f6b))))
(br 106
(pk 9 31 0xae22873e4eb687413de238eee82def1b11694e277b0f58b234ddaa464886c8a0f399759ac346eb572fd224cbc1523438aebf244ef4894f158ec4e59f28f04f6ff27bde744f225492272a88913a8ef73c9be54eccf3248fcf2cc5823f209713ec6d4a3f46f68cb6becb49223bd5de3f922da0a8bb28886f743be2fca9b58b3dd94bda5fa591d89d5da820b7fe4e2cf397391c56aebf0bf5714eaf221554ffbf4f275551634b955fa5904bdcd6757b70e3ef086cd6456d7586985d72f61d4c23c5b09cb2dd62b44ce2421a08e3c77f0b7dce1aff909d5030d04fff93bb42173a265b74854541444374eb9b6bfe0e2151391dd26913b0c2e52aa0a1dc38ae1d2d1b06d4bd930e4713a2c12bf11e04c3a99361ba683bb73a45cc57376cbdd38b9ce189e3d55ae181b996871fdda25323dadd9408399ae2c760a2d48b12d72dc13ffbacdd8179d96bf17e27450607961760981eeb7e965065fb1c573771688a0c5af37eb74e248b2dadd63389938b2cc32fc096b29f410dda64f3de90f63a9c2eda25d04f13888cc3238240f74decc87658d95)
(br 103
(pk 8 29 0x73e7a33536e98954f502a2078695319c627c6e4cf7ea2360cc6c24d2a73a843c6604b5c9afdee2fc5474c6cb05e812d37752169185a4bf75a582eb1dbf4b83316b523623da529ac545d4c1ec06d6238b1a9389f3cd08bf6fc9a9e88cefc5c6c5317f722f7475c9ed1be251d172d11e882f264e8114ca51b5106cab99118483b9375a889cc7d40ce33ad8c1b88875860d849fe176aefdd911a050c9324d16d40d364d9b4cfd3543999fa65bb52ef3bc3ba2f74e5e2317f8bc5fb8bdc4e4331a2d4d89b278f37e99b6a5e1b6eb6787)
(pk 8 36 0x348672336cd62d29f25df7bca27ba9242eacff77e0aa70da50ec18fd2e219d2c89fff0bbb27b38c35ff471b7b9ff634894d02024b297b53ff6b14a26cea05a5d903cdf48bdc8b877587fcb9a8695cb269a26f333ceda5e5e37b8024d81f0ea3927961365a7fe44cfefc0ce5c6e07dee334bc35dfb2cafd667e08eb1bd706dd6a6dee899cc346e476949fea0429c6bbee9aab35199cc15223747b2cbb58367b5306f0fb43a375b4e8259e2b3d81e5935bcbbfc3a448a81177fe2cdd3d90bfe8b2829135b098c9c1d1bb2e3affa89d477ba27829640f3fd22eb4198cd636541ec03ff9c44e7353693136d3d6dd3598c8ebf)))))
(br 118
(br 170
(pk 9 27 0x173b06c27476d3761b6d3a0da1f53d4fc3ac31af585a8f08cedd6008ddbb35cb0a8776c99eadaa38704fd6505e4d47e4755db1a986c661d55d3db4c6db38c53161c65d26f723b04017589c93db31a2cc3079ce472106e4d163aeb0bed97edf09c5db6be3a66fe913c789b88dea61f98e3e3f7ac090787d9b86f165a941bde63f35824f51b24f17a8738cc37d89e03fe21e2e181358837b17b08bc26f049c661b44bef761bf39f6e39ea3ae7e4c6261f301ff113df63c70e6a7a86f38ca478ba7022312f70c8446373a89e6ac3d36a62cbcd1ea52fcc6da4fb49a825e661daabb6008a86b54a6a26338daca3870df6b470ebdb7897e7e51089cedb2c847e63629c087644c6db4c6c2718fcb4cc1b39d1c3988dced35a7c9643b87d41b2ff98bf027af5b0e23ed984ccc3b19860ded068c762fb617937dc81bc2d3a172fb7c287cbfd675ed14699c02a5299dc8f11cdbfa69eb8437f026327da8d7877f57)
(br 230
(br 38
(pk 8 32 0x4bea22cbfebe45f61954ec35d9cdf399d4339a971afcc121d559328b185d1c6bda3d76f7b6c2b551454cea889722d1cbf31a041e298d954538b23b0fdf82f16128d86a4a4704967a20786c471793aa23d8997b60dbd7684a4e0db191627216d9dd2697ab6cbedaf7eb0e85bb5ea1b212fbbd022bff459290bcc6ecb37dd3ddfb0bac562aa53a9a9c7c2796fdcde019112e367ad106d7c8883c126ddb7781beac304ad70223bbf930ad8ceb4f86deaa605e7f30c4f35138ba22dd90bbf778a1f03c129331fb8f2d6091549b6c3661bcc76eff0eae3bf1b61ca6c16d954a8b3a98a7df9a544a636c391c57d43bd622d07ea2a6f8c393068d97dd)
(br 50
(pk 8 32 0xbb58d44ecf659d45a3fe566b0d658b4b8eb6a3bda86b6cbc785cec6a6b811ae8723cd6df05fae885dc9b666373f2f9b754bf3bcd50625215109318a94d87057db072abffcffbaaab2dca67ea7ae9e6318e88c6dadd2e5044d315b2d02f1f5985ccb9bc2f37c1211d52fce5ee422ac3f7e3fe07d06cb37d444a812ea68572e330445aa2ff8a80653129acff8489ee98669961c6c3f59c3f513ddac539fb8c77f6c4aeb737a8849be5fff8d6e4c6aa538d87e66a1cff951ce3d87299d17d676e8b9beef6121badb5ff6188f3f37dbab3a18c5f113dd32e53a894111487ee6cb419be8b16932aaa6cbbdcc6a25f06d4cbf4098645e1dde0f)
(br 92
(pk 6 19 0x18659c933b1865d4db2d6eeb73d15395da4a2558a892884ba0aa89c8507ea7ab5885ea2af89c35161fbf32e04eff6ca51b01d673f)
(br 62
(pk 8 25 0x4e312d67cefcdce33197c3032eae1b18183e45bd70e4ff4cd7836c0d7e03cb3fabbf0906cfc06e950cf53f45aaace4635e9f93ef1bb739f91c0eb3ffc1b08a04606c397d020bbf511bfec5e5408f76ef03b031b98d969324c1f3d46d025295a87cffd36545dce6a4779a4ddfbac6e6321376a8cc575f3d57e47a9a4983ca5ef1ac094a47ff9ff1d63c0f8afea633f30e36529088c6e2e5761a648f04bbf625a50275158cc033531aa8c67e5fa4c0e1b2d)
(br 194
(pk 9 30 0x7c40ffa9354a812184721937fe1e3934a51bea2b13ee9d4ffb54984fb6630bed0351d9e7617efcddd51eb7c7cf5311da9b2d3ff4e1191ebeff9527997bbe79a7319a6a094fd6538ee9062eb1d934d6504cca70a152381f49bd47926b5a9cbf6fb0e14fff38d1c3b3f37d96efdd6dd141db354098da45a931bf55b587f70e9b6da387ba8ed26b37d091627c6bbc1356ffcbfe8e3321053ff4ec3bac947aa184607f6999fc99f6255141ef7fd26761d9891bdf9b4cc3b2535f87369fff50a1daa8ebbe9c3a2edfc20b4c5de7fe26aac3e750d099189e7bffeb1119c71a7b443268e3b867fe260d157fc4670c0fa2607a9b6781e8fa80944fc7eb3184e2abe3fed726f3fedaf11b834f1833ac54ff9fa2d5597b69317f0e7aafc7bfa9ad26845f3d4471642812fdbe05da3fd4ffb59c73d6cecb2fc5f933bdff53484efc39dfb6510798e94529f87e466f9097e0940ace15f549aa8b7bf7f)
(pk 8 26 0x1d6f56d44c8ed20a37553c7a27a8fc69eabf588d6764fb18f53f07871e7a9de4346e315558848ffa1ed8d7261d38c6eaa272fd7c3a09588ece30d30cbea74982b49a98c4ced8dcf56d7fe7c1f3d72c5475b4c981ef504a7fbd4adaeb198fc89ffce554622d431903cb38cbf58a8714a88068373237264546c2a4bbad542ed544ffd033183384bdc01938b4541b932ffbf0573f4320e4cf5f89fcbedf))))))
(br 194
(br 116
(pk 9 29 0x47794190a48243aa0a5e69a95de3b77c66a252a0de5b44af73fd4476ef6a35c089f1dbbe2ad6f7cf07631214953a2dd9356b1d5177ce394177938ac42df0ecb5dfb0b741bfe55c4a2760a88a859459849fcabb5122fbec122d4103c14b8f2136776502205ad3e07ebc27e730768a254ac2b7b8a969822f062ba111c77748b77e97d400e99da3313c0f21b9cb42e0fbbf6e9fea523a0cc4bc4576c6beb06237fc7050cc9fe26cbb1da4b6bece183626139e5894bb6bdfbc477f08711beddf3bedf678af023c7c94115f993a7af73a1859f2254599bd5b73a8bc71dbbf7652485df05409c62e53c46bf2ad8f11a888ffced44f3bf9e11d36fb4c80f80fa2d45ceefdaf606cf15fd5cc9cee33378cc9c37d8289edbef3f36cdb6aa5138b88e3bea16c9bc3a71a1a04ff5f)
(br 119
(pk 7 22 0x6d9da94493b422ee2d073e0a71d96f703fa8246223c0ff5231d5ee4f96b7c3b3cc791fde7e05e2fd554847fdf07e76d44937cffac24faeec847fdf9163f529d5ee0913466c3d3c29477bf16efc43e4209becaeabea63e024ea94b5a447fa838dd96ec9abde8846429f5504bd4eb3ad3b46efd596ec8dddfb6cd5eeaadb87)
(pk 9 36 0x4cf78dce388cd63153bc7162777cf1004f547553aa4ce9e5b607802c15391dbe7fa048f3b08e991b829d5968f5149917b63a7aeeca9de7f9f857acd2bf1e2e307fb4a8a05be6b65d505cb502761deb23b51be84f50a531f3a5c0f3fd57bc4e373a82908ecbf38d022abe3044c9ea279d5fef358fde336dee1fc97a9db491c5271f74f35e3b1facc91c1e71802813c5d64bd0ed0d5b4c7cff03f6deeeb172fd26f51ad13f824d2e36efbf2a894770e37c63e7f82597545a088022e0791617efcdd9f85f6ace175f32c13eef6f581fdb24c7e0910fa95ee475534cd59607139094d004e80ff4f2a9d7b64a3bf472a77f449f0b956b1ac094adb873317ef25f3bf3f2163004a3c59d47654bb2a722ee13ef2177ce311f681747f5517bb2a2effbbbf11da8dd4a23afd96331be137c906c10040f6598fa2c75eafeef9f85e048f33c8f5f0d539be3b4088d1c6e4207c5a7519a94a85cda3afef5eb1be3b16c988e8b2fc4a3fed5338ee91a97ea53c5b47547085c67b7c9f25556e651c4f934edd6efb09a8cc85454ad62390b19eb8757)))
(br 182
(pk 8 30 0x23c2d049ac14e359c9978d8476efc865bb6aa1346f68bed4dba4f5253d69b1ac062f8b8ecc323b09b8a8ef0db4b74ae619a8eed12802efdd72644cfff96130ce4bff61ebb7ffee796131bcca08c5546e2baf93856efe5a886b4470c6c1bfb02a7d7c0dfded1ad86bf2988e1aaa72b3a9b589ffa676d7abecddef8ae74c2a787f29ebc6e1a549abed9e4318828a48879f3fdff0b5ff3031b94f6db335e1ae57c7fca6beea63a53fe00972bbefb3fe526a35ee53221a99d44f3f67263310a7a1b206f31bac4726abf308bfcf09fc8d5fc01d89f6e7bf2cfde7e5515cfd823b2fb7c77a8c9802ff8a5d6c20ae99fcdf18e7df63fddef8986cf377aa9b83)
(pk 8 35 0xa6dd337cc0c12efcc321b761b3c46e151186c373b613543e6b03d871331bd670dca4be1348c3bfc2e3b3d10e8de297f8472ec1bd0ee1ebcb393c23e6421f7fea732c638e77e35c8359e4272f8bd781ba6611bd361db09cfd9f121588a42f1feefcaac2c3b6c8e6b1dd7b48028111853ea1d0bc93d330fcc9cc93dbe5366f8ecc6c3b378d79274ab3a0d6e7a9197efb7c4535f35b6b0cfb0d837f13e3df85d123bf59c86c3addc64985271de61db53730dea49c782b0f664176e9ffc66f0bb3a7679f24caa3bf759fd8f8d8bace6bc246fc55665a4432631f8309d1d020e95cb737c4ac7cd415b607b76375993f7ae8961ce338e9fef)))))
(br 126
(br 125
(pk 9 41 0x1546a7ef71b5ee682cf5ed13198ff3f1395f6c231fb18319feed1d022d0ac53aa842ba3e78536adf2a87fb6811691cc6f5453d467eed2599ccced59fdf130337f7620955a64d7918f144427d4ea3dded5b3fd5cdb54356f60f013ea88aa9e223e8239b1f022d4666919c69e451f8dc6f96807b63dd4ef601a3d963f4454cf5fb14d1cb7409711c7b6967ad3d025bf2294ea84763dd1ec061991fe26de09b65c3da3c17824afbab394c8a2df52a1869c63ea6cf005a6ab764cf51d5c97ab6825029f1efdeab3d33d270acc6fe4708ec684db2df194e3f95d6293ea3761177b82415b4e32dcd4c69337d7e37c1fd84dfdd10f8ffd4a9c65369228cc14d5261cf740321bec6e75169c6937b9a9149e88a71825cb3a386a37f977d69e09cbba84f42fa891ad37a8a8185d5ca77f0bed08e568a2dddedf18d44feda0e3560f8fe6fa481d130515a37998d590c462098e63159e207f6c13e49fc665445238865f3cfc127bff8ff87)
(pk 9 30 0x639ccffd60916b753e451dcbfff89c3f47299fe7b61c3ad729ced94cc73f48c71d894f5b29d7e20876158709dff69ff59da253e3729bad8711adcc61194e898bf7237a2f79a226da5e5975b758730ffb240196e410569039f3fd502d11540476febd81e7f765ae5b8b47e367fce6dd6f9ff199fa1d57eef2dde4465ddcfdcb3fcda3f2dd15445f849fba42e4e3feb77ea38ae055f9c6a3020d76a07fef61ab2da43647f2372b8d469ed4ea20a3321630c7fa451da889a1a7037739796790b690c4627aa35c39756586b3c8e3613b0a5eddab65717678ea148eef0dff9cd24fc3b3351212aed34d67b698cf7f2a513a4ea4d709352f7ba727ef7667199144f7c55b1bb0f8682aab67a9cdd2e67bf45c668e396782aa43f7309e8a4b767fd097e40b7596018b9aebfda5a1dd44b89dd97940915faabea3189c637b9ad55387eee4708266a27b7a95508ebb502a6552cfeb87fb))
(br 114
(pk 8 25 0x4ffa986f32ab5c77e46e7ab89f684f5073d58eef2ce6aabb4df16e56534987dffd03e5b461f7b2d263751389be74aaf53b83cff9d4a6077a9acbf7f1ccace70d13495103c6b7ff519c783a42b3965ba25158cc53eabcc76639ec0fe9bbce227950cc0f7d8dcfb42a24512a440e933bba6714794dea5baf81d2a3730f74be45394e950d30ceac1f212c90e9bbde313abf877dcdd3333d0ed9e044519acf962fac9ea3d4aee824b21d8f19a45f7a4c630c75ff6595da8fef7da797fc66596d3fb59d39333cee2cff897faed799be7f498a8d8772ce77e89d2f8b3add4c531bf53a997ae5731b69a546abfe6a3349855aeaa313900dae947b94c0f91513499aace5f8b15dc88bf5e98a54a377986cea33db)
(br 106
(br 125
(br 166
(pk 9 32 0x2fbd976ea44e802254f8b77681471f8791355c7294f2e505259e9fcaad228ea50ebe2e9eff85c17674ff7471cedfabebc5f2b8f3ed1e29fecea052340c3dbffe6220babfb87fb10bb105115037db4d7bbfe6fa4971569f3ac8753d1f89e888f38e3f04a4b9b4497dd04e18ffc78cec48b4a80bd32090123f9d4cbde3c7fa2c20aa7b3aa9bb026ce33d5e3d3e505027b4507897e3cbbdd45022a2d551fc185f1af732d74f05f1e59df6aeff91efb5b84d451d8e3d391f2247c1aab0c450671fc78efee9fcd048b456740aae583b22cf48e921a0a42ccea7617ba05893face59cb4111187b3bff55576ddda2b88e4e478ae8e911f9753abb7b9ec1245556d7f82ceff4506f2a722b2d226eadfb6945be741c8f2b91e7584760af7d21bb7b624aef7049140e43b4fe5053e2769150c26daac78d3bdcb4fef9fc7fa6f0255c3954dfa47414a658bdf138fa0cf13fc0149c9e822889729be26a57b150efebe4b3ce3bcab6394562a4e07658b48a04d9e3c46083277b6d6e513c83094f81227f2232ecb1591db)
(pk 9 31 0x10d9674d45ee0a37e474fc8b69867f1a08ae14b7cffe5df38a053e2b9feae593890d4ecce157f0d04453d07ff2e1c55cfd5d9f8f89ef73f8638275b5cc3dabe930ca718e56263f858f37437f74f2ae15ff9705556d3fefe70c2463873e9c8a871fbfe1a6182a7db4fe095f9ba46399ff9ec742b1e1068824c311d9c48c7b76293fd674f857126191ef60a97ff8b3c78483c0a189be6bc2457fd130d551f87f220e48967638a4157ce99d391533c8b1f271000f92e7131d062b58c8b691cb1d2adb9967ab922a6a2923cffe264259c692214c355074b986bff615067cf94138ee6282e2ad90a26a7790d25f5e71d323fed377677b1bf890a562f0bb081825cc9977d8e615caf8bfe70d1356cc3e4854ed58c760bc90ab7ba612a5892144c68b428261f2898955b4953bfe1a5db41cf760de5da69e33ea7acb16b12520a2a59d14920f1e53db))
(br 160
(pk 9 31 0x1713bbcb9c89e1b6cd0288908afb6442b2d32ebb01c36be0dbf9ee791ad9b6a38be475b9221b73986cb1381cbe742fbdcfe4535b0cf2f1771dfceda12aad2024ba98c3591fc5c7f1703d22aa213ad7f705f52076b91c8aaa3a4e3483f391eee531ff2ce719c5bb60be137c74e2731b5fc8e2eefb0a45af74c413fd548a171b0ce776b8b76cbe861ff9da6a4b5ca6a29122bbdd30daa96491dbd6797fc1bcee5f2ddb32cb9c3609165862d2a048f9640ce60777c8100fda3cd59c4df75bc540d9648a19d7ded7b9cb27e1fefb2dde34d82b97fb298ebbc3bf132dec0ed486cd4ed0fb77f21d1177bc401356a06cb739f8e65461bf9df3ea6c390db4b9961f210ec286fdbacdf6bca085dccfea6d3e87ba38817dd73f6730b791f239b0c9159153ce73f58afb53ebf)
(br 174
(pk 8 34 0xcf1acbf1155d24b94aef8517f87ce27965a4b98e47769b4ec84b2273c8c4755ce587dff77cb8acbf516b8fd259e4bc6c3977d9e3f3d89c363b2e8a61770770b0c1473b484b3222ba385cffe78d078e7514e297b9c2e5607ace54e13991c76590d898341fe104bbb69c54a7ff0f8a48fb11d87685243b44c746c22e139eb89c8ffa7fd228f55625529c51130c8a270bf055bbf4e6f2427130da9771d1daf86ac7fff3dae1301bda472dd4bff168021a6dfd048ab4c9b5866d788d7ffa140acecbef36e906ea8ef971d3bed3fac1491383bdf42618aeff0e8384e12a2217bb4d28cf0da26294967a888e9dddf2c9fbc755f29115d9e139dda06de2091395d55f641a0abfdd03b3f912153b6a26aa5f53)
(pk 9 34 0x593a64f3b8536ff386d553e7bbc45639cfc4f30f9a7cf6599108c118ff08acf627451da5e59f22b9684f3c5df444b703a81ba6e712857d22a2d1b48ee827dd168af22477baa9d6dd03ca7b5c5d54a6f10569da510ffcfeeeb22a4b5d22b38bba659caa88ec455923c254f0a93dac3a4e3b853d98eda078338573f77d3e6e8d73be2a274146c8f2dff9df1e7ffe380e279e23ff5ed06e9d673ad8613d679f0487f23de658e238bf9cba6e77786b2d1316c786d67069728213fbfb66e8ee1d7ea2a9ec1a51ac2ce7eef1e7b169fea5810dd9d73219c4dd638ef4953dd3de3d4895aeaa095395c3a366dbd94c3b966dbb81ee981b3a54073f10d6ea6c659d2b96e6ae45d90ffbe8118bcea3d4d96fff4bd09ff2cef278b686c5d4bdebe06dd3a7389679f488b9e2bf))))
(br 125
(pk 2 2 0x17fb3f)
(br 78
(pk 8 33 0x44864c88dce8dfff696e802c1da0dd2b1207b2cffa0dd5b4a49c401608c4ff1da4597f663499d6ffb6ddc1bf324d1c1ddabe7fe8909be65b6cb5ee0da9802ec7e82e77fb2c74c67bfb0ce366063179c71b1681329ea1d4f59eba6593ff5e93783ffec6d0c63d1231c8c0f08a597e8da8bfec12fbacccffb5665b8a9b3980a4e94fef7d97cc64373236a2ff9ab68973b04e6993f138a98681)
(br 82
(pk 6 31 0x33d2fccd066af2d12f376526f62eaa9f27e945ffc475018b4d63646f5f609fe5b986cb196b76e97cc777f594db60081e81)
(br 70
(pk 7 28 0x1de2e1df7ce3bccd7bd44b721b9cfca783bdd7c5264329ad9a9de6a09ab793890a94d614a079763b6fd8dbfaeb1fafc2bee8cde66f94f67a5978c845a6b3bc894ceb6334edb046ac300466f81)
(br 76
(pk 4 7 0x13a1b56747fff2fcc3)
(br 102
(br 160
(pk 8 25 0xfd0d4ba5eef1d86bb6ff0b848dc867fc1c17ef69910eeeed5119e90477732d79903ef143e0bb0781d1bd11218476e97ef6795577d1131bbfedfea21db88dcefe73f3ec862adae01aa8edac3b7fcd7f7aab7544c6371cafe7c7897351d3bfe94c1fbc5ba53dad769aa2597030fd0c6e9b9c5af156436d352294d3e07b5f760fcb9ab29a07a7ce2456bed8f6fe6e8af9c176d6778497cdae065f489c824b27f0bbfc6439feecd600d0c3fdb57eb07110414766ae9ad3d8475ce593df5b4894bb4d6e9fd44bf267da8bfe5a0fdde07d8ee64d581e1f83a889e4bfe26db8b9d3e73ffcff96a4cd6df)
(pk 9 38 0x35b0b5bbef2cf6e8dc1434c6ef159f9dca6d26a35bfa5e08b5d54031fc7e2beb0fd5c7f8cdd46b3fcb5d58d689fabf798ecbe1f9ad3e1dfdf7b0d7644c9cb568de63ff9ff3569f750e9bf369b876ff0675b8ff711acb4eb5f9badf278f60fe86357e388c638d67a752c875c6e7053fff8dc0cde2a713dbaa26a5bb9cef79c421b5cf82b351981f73ffde69f052c8dd55227ff6c7b5f8757c6ac68ec79b5b6d55d6d73f97cbf751ef494f6819afdedfe5cdd1acc6a797dd5c98e5baf1cd415b5ff75677553fdfa5f97cc74a3883c0d52a5ef2f1cb28de3907bf4845adbba5f878bbef27e3c57e444078e989ca88244f778d5ed63e7791877e20ebd8446acb408c6f73ffc48b0a5e0a437c46e2d6ddd21388c44639f2a2ff02a44ff7321aa700f6af3c7fbfee648e899d7c82b78bbd22b3237e8de7b678bb3f50894d72d7c5cea2713b3bcbf369dd5245debe19eb566a279c5ce536919913da3703e7e23512fc4a728de534036baab586bfd63fb))
(pk 5 12 0x7d3edd85f5d4a23791d23b69f60dfedfd1fe7dadcfc6183e27ffca6f3))))))))))))
(br 59
(br 118
(br 117
(pk 7 18 0xe7c35436c11fd7fdfab672139c852acf9dfa10ed886b3a810da0d570e59c945d41b2d0211d534da48e5712b0c5316ed827532eaf96221b91750906be5956c4e5885224230d9091fccf33904d7786a5d9a6836af31d0539659f957dc665feb)
(br 217
(br 152
(pk 7 17 0x112afb46af6ca09c5a4df2fc8bc38767df58d8362730e74badabe172f8ec942e597bc91b5745d43478eda44a846d3b0ed7437f4a10baf9dfd97b8e8764e35c59b4fc2f9da987616a8b21db8a0c6bda6d3f6b0878c436db39134863b199663ca0945ff5f0fe7f166d28274dabf47)
(br 166
(pk 9 32 0x3049f3cdf350b4bf06c38d7b51cb491dff7a9fd02c1215dda0cc8769341b24cd76b77c885866d21f7374366b4a1bb37dff2f8e573409feba2547b48b5677d8bb872ddb62c493fbedeac20deb3b5013d23569bac759390ed09c1e0a7e377551e47692ab3f2ab6f9f8ff8c8fff86636419be269c91dff5f05c7ef1daf1d81cbe1b8f71f06f0eec8766fbdc7eba1cd0998662533ce3b2372645d9c2718b04be6f8ef3f6c427ab0eda9f8b289abd57cc3f901f6d5584f26830d8fc932506f84b53df69ca0c363f00d264251aacd3139264adca5a59d6e74fb1d613af68b9fc6f87e993c4755b41cbb70376fc840fbc71536eecf5096acdbd93fd45ec26d6d9feba8111cedccfb72418cc5ce57c1ff476eb09f81f2eb9b0f83786c760704be22d52b6bcd1642576be01b5174da26ed97dea6dbf35e26e6711eff22f390dcf8a39edb9330e1c51dd874b516a5b38fe72c357)
(pk 9 32 0x369d8d97e7f177909f08ebc7005d6f740885be392310f0337643175436edaab3b1dc106e3cdd9e4d3135c0de3a5d941568df4359dcefbaaad9fd87c85a8df1bfbb0dab954d4931b691334db8190bc72a690d8fe870e1c909d88cabe6eb70306f0fb068bc21d2cf10a64e9d6acf3e07652ec9fde394ca7ab672eb6f86c8b2e3a272b91d3e424a139bf240fcef8eeb1d9ef174442576df5906f8cc8edab9dd93b2ba316e93e3b2761cec84d52b81e37cba3f7b8ba4eec91c792aafb6173aa24f9bb5d478df118eb090bdcd30e98ab8bf83174243a5d432ae085cedd90b5d940a3c7e471295da85ca352d625112a1283824747ec155dd3ce1fd46a2a8f2161c8e332245fa0c7fd67a884ec3a449855d87f682cc934d84bf6a254aa2faac3bc728260bf955089c47572e84a6f9d11c1e23d11bfd67ac79e3dba5cc6a4f875a806546b3f2051c39153a2e25dca1fdbea6f61f4913585a9798255d98f8892dc5aa225298bc78848e7609cffac97673b4271bff9843b4fa2d22fcf56ca0895d645c936aab90a55087d75d68f7fcae3ac15f)))
(br 207
(br 98
(pk 8 23 0x6f8e3874dfaa04b8c023983c739f3de89b46c47c3e37fac2e3b7fdb6729f0d9d4d4a9cc9c6aa579648648e3c4c6d1190e267f33762a71b04e58749a88d309b85d7ccf112c3ef71bbaca21bc251008db9f24c31330d88732edc72aa4b0b0ccfffbcccf4243e19aa9a8e7ac42342321dd309708c6ef76f9eb44fc2eaa7ff6cdb5d86c28c3b4d4b95fe42f5408a97ea8667442010e8affc2b9983cdbd910a27eea221c106829b73ec43ad5a5171bbdaffaa9f803f6bcd3e661b6e8a8ba89a9412bfac3f616f87f9fed94ac3ef)
(pk 9 28 0x9c75beef6d987fef53977e1a8f1be42d68179835ff764b826d5679d83689546cdd1722f6de3909c60acf0da04bfb133c761a421bda0ff3d641b1d1351639567492cbbf40b687692d43bff24d2b4c77effe1495145bd47484b24e5a12a38d4dacf38a3d4dbec625ba8857d4df409761cbf0d9ffa523af8922e7fd62397c037fd0235ed86c251ac3a4d963599f1660f64e4b85cb4753f0ffbcef7d9c484ead486b66dd6a239aed528310eb7e7ce3a3d45edd1fbb25f9afb88bcced49a9a671939b4272fd603badb4f1c1abf45b5138ecdbe6178152e157014e6a8467effa891cc387cf35f0b4e9eeef1b9cd5df62fd6c732471592ac58be8477c79c65f8b42a36a29324e2c84268dd64778d9d9f1921de10b88873baa5fa8b59542e78aaef6790ac49a356e5a922d7cabd6dd2ae122ce984bb7ccc7bbcc2e8eaa6d853f168ecaa0a053f272a8edac843567e7fdad02ad29edf1066e42be3d4be42d59d3770e09dc39f17d9e47490521a553))
(br 187
(pk 9 27 0x2b9fb48b4353f3a7135a94bf30c7fda2241893f91a937c730fb4c667da2254ae4a38709fcc17daeb375abc71ce08bfc3987251cf4f377ee58b069434fc72c4eb0f4de3469bae2675b0fc91745c526adf30e069d6ad2c136fba9467e31a8b9c895decce22484c6df1ce42250c8d25e6c38cd1337ea81bfe527c7157ca1b53fb3c34cfa53bf2ebfe6d61f1cdbfde2a55224d6f574f231be5d6e86b3d62f188c4ed244da4aedd13b5f73a7b4b75b54b871e3b7c345df5a2074beec3f35a2d2a0c59ba8b177acff95aa85e49b6c5133922e89d636fceb69887c92db829179ac29a5e6f2aedbb2b9165ca0bb26ed13764e41a99473c13b58d8df13f58551317246bff2ab15ffe7fd75e360ba781ef7550289c2b33389e5a6dd33389d9755d675f65265765c6c1b34f4ed3b)
(br 247
(pk 9 35 0x490d3ab16df0df713b0e6076f918adeefb05e4589a507bc8bff847c0c47f2da2711d09e46f86fbc2df37fd1e42475f010e9f923544af1f36df8e538e231d895e655ecb9dc818d3976edfab6716f9d9cce3151782f703282b16d330bb24d32af79c54d886c5f6e759ddfb689dc63cd8ee924ea5feb1debef19086c4add2e8e6432ed882f18bb2aaeb6934c6924d6fb0d0a18234a562e066a49c237fc36476e9888e25d449ea8427b0c667505beabe73b7cd7bd42691a49ebff187cbb82db9f3d51cea14a111dbe16bfe371537d7d728b29f2113edf3730caf3d5c54dbc86c185ca6fb982ace27f7bf8353e273bf42f277edf170b9ad107ed3ff9261b357fc4e3948fba69c38dbddbd5ff8b06cd4cc2d16fd08689cd6f2e6f498bbaf688b5bbfedb61ca6be24cea6a337f1fc6cc1da89885c945accf0d699bbaa15af95b2e172c586cf7109fac8b09be3a4b0edf1b7bcbfe4eb7fd544e511a6df56d804f72985dadde2d499fb4ae9d)
(br 182
(pk 7 26 0xd27c84da8e3f93fcf8062fd9c6e71caf18f78354c719f84da2f0bfe7661a8de90e9e394f2b86db3f2698a5f7ff3c7ee36c59991334fcc1bad8268bc59a79e0a0d722fb667f391d965bf0876bd6225)
(br 97
(pk 9 23 0x3fa109a5062c4e0d8aaf8d5b7743f39bf925beb3a4fbc6b822710fae87eff89c850cda073413917f045f43573c775177ac118d38ed989cea4756d82923a8e3afb92bb4cc13bdd7ff7a96fcdabe392e3137f3c2a2b5d1523a0c7e5b95c0349f789cea4309fdc7357c85a77aba879095e499bf112833897442eaaa56adc6e6ece5b3218ddb64601cf8f57fd3e71974bfe3a98e65bbef7a94d961b14a0f0e0beed82334f9bb270d305545dd4ffab9ff0438d68eeb3e27377b7d26c3a88043fa49be1b5d04d7344d117cf8fce4ea4fb6684e30736839fc0c6f89ad47f10c8c8468ef5deb08d9e7f366e582576982e5433095f88709c874974fcb7992b9cccf9cceccea45e1c1bb5d661dbe1378472f972784f3ca38b49433dbf17ee6d1afdd262a2d2ee670c390ddbf44e2da5f6b1268c5d6504cc19ed7245c9248c5d64e42691533da4df8b61f33dc6f70c3d9a1055b51f33862212b3322e49a48bef50442dae4f25150468cfb38ef71dc6f237b106f589fcf274c826e786d99ce36cd1375a49c9b342496f8eabe39952c5d7a45f2ee1c17268cdff5177eda42d9a4bad67536276b10e6a89)
(pk 8 28 0xefdd6e6f52de4974365751149bea52fd1637f49de154d8df6cdc5f6ad87f9f778d798366f8ab74be2d3bffe7f536d990c6fe97b86f93c8a5c70e6f3aa7182982fe6b1a656ef09bd5b6d836e2370d3f1eeaa1bf20bc7f372f926b42971c317187f2ff9ef05125bf5b1728a7eceff30a42fe46a6460866befe0d1b75b2cffb4bbe0dd306b8a88fe92ff948af870e2d32abf89eef7036f82d5fb3925de331d8524d6c934dbcdf710e21a1))))))))
(br 126
(br 125
(br 112
(pk 7 17 0x1fbfedaf561cd367dee5731c91756dff341227ee39412018fd96743a8a0acf91985245aff8ae7e3ad404d5d293149a63377cfb0ead89a77c900c8a199fbd87da64bfe5747b51a904f5198ebfe46356ef1acbb151af8e931059e7f3f6f8a1caace8f7a9b474e39d443e56f4971be7e4fd2914da56a70e9ec8c3afefff9)
(pk 9 32 0x158fff9737dbb1ca7f81dba370d056a1fafd3e921dfb9eca760a26aa268ad245dcfea425556c562e6635f1837d74667f40d57506eae6137cad10bf10255be3b2dfd556b0fa890d4e5765a3c5affd767390e9020ffdbea70d23b3c769f04596a27b7aa280821446a7ff9655b271feab491d8c631995c6adf61f47bfe2d1bea7553f8cdea7ed21384fff471db4c7f61218ed1323b2c1115915a5823331bc62d2b8ba8a4c9954ba2b3fed38caeca778cdda2fb21faa05ff38cd4abb5a42405e0921fa87ec6921691c296f90b3cfe3fd150300c8607c127b38dee9fff9822df8b7ffb5a4e81269a031a7a05bb3dcf77f15c9982092e2df8ddaf633bfc8110765bd4e330ab867b4f5d21db3801bd441576cb5178c6675266a614956cfe5921104a96f95d9b8755cc6547b9e4a89ab3bd4e98da4ae3734db5151f87))
(br 146
(pk 8 26 0x3f2fc3527228ec36a83fddc2612b369a9b69f49d6ae36ee9d17e3923554fb1876c3e698698cae59aecaa38f3c56847931a89be7e5a0acd3ab4a2a92447f6bac317298c03148eabb517b8b456930d91cdf09b9ef2a5531658c563739869a89c8c23d9a7d5b134f692cf11c6d262a6fb5c5de54bfa31b66726fab68987f4efb67857c94ee639aca4abb17e63269c6319c6847331a3842e3da3f7697374285694c3ff83be4898681ffa0195c6ec29331a89be4387)
(br 174
(pk 8 31 0x898d9c952ddb2d24ea5f8ec15a587cefb4b21a6127211b8ffedcf0bff25c5d8116ace6d7fc5ca7c2a61585dfff7b0f8dd24e54e5f874692456141aee6cd086eb222e90adee7519835dea9f847d715d84748d133746c5fbbda555b4ba4fa9842fbb4a0a68a3bdaf50d51158dcb2438707e6226a267b511d119c86b18739d0d875c6a70d690fe0768e58c926d1b52914e4863b0bb51daa17354718ce48eae210dfa885ff77108752596af7950eb39a98c6f87fd0cc1b77075c9dd87c395def15e34d54fb4231c9ffb861d3bd477241a1455231fb68360466775f8366ac60834edd158dda4c610429383ff50ebbd1eb)
(br 97
(pk 9 30 0x1bff94d261a77055a89c4109e5d9df4efd2b9091d26371ad10d29c6c77eb06fd4fc1b7190da41cffdde7f3fedf6b94c35448477ffda435cfe38acfc513f15bb986aec8e37f75515f6d870cce5ae7f35eb0d22ae873fa750915ab5ee2eab8b8012d125ef6c6ea9e93e4d7a4b6626b4d613ab9bdb6c13f8ac5caf871875d15c09ba7be1c6eaacd05b63948e3338ca740b6d4dacf55bb175308abaee06eed13298ba05871ffa8d466aa77f184d6e8d5e7a1085cb04eadd351d44781530f60e7bae9a8cf5c3cabfbc1f1ecd5ed9de5a15bbc5a269ccfc452fff06acd54deb1aadf9d4fe3f1749c5a332b7fe2e37b4f2336e95dbc89e00bd5b3491ab13f6c5f696e2736c0b0e40a12b885df2c39d789a2d6d91545e30d8acf647199ff6aaa35a761d8c7a938f1490e327edb4d2114884e7bc735d8ac41307c9afcf09e6e3ad0eb413582817fdb3396ac8ceb135ccdd84f2db399e7f75a0436ff97da3fed355ac3e2b19bf5d64273b433b39b4dc719716b7454df53da427639f)
(pk 9 29 0xeb3af6c4d6140a3ca75d158b44ead84efef31a85298bb7476457fc268b2e4fe2cd51099d9deeb35fd3cf49efff0ec2957776a89b4abfb871d93a9fca96140806c138e27213aa69914aedf0d469bf57ea2a57b168acae476937c76451fb75ff1b063558c3b918bfa2932117fae8f3bf58ac765957657b4d2a4feaa42d7f737c7aebbd9569475e16a4a0b6653d44df4921157baa938bf091df0e719ee719fb87530a8b94ffe6b8fcb41ffea4daecf3bbbce32a4a66fa38dd613f7ebac4723dcf6ceb3549550afb3b41fffe04739f1bef66dc9a88df7ea11569b7fd26bf0a2faa2b05176d5f9fbb6271d9b6aead8554f5c699b42ea7fb8736d4a5303dae931d8a909147e3d83bfedd1b33063ffc84c2e64329ba293199fba473eb814f9ec8a1b3c755876d8dc3f9fb49ddd6454f9ec362d5fb19559fa55ebda6f955aabb1faf31353e6f88c34e3aa095f8d4d3a514dfc5a357eab8eb7b775136d55262d2fc7f9e37d0843332997e9324ddc6c15aa77c3873fdff8df1dfaf74430fffedb139c9fc11516375ad79)))))
(br 146
(br 109
(pk 8 27 0x5f1fdaa513a26e724f916bcc3f8b0ccf655aabb5565d1c66d35ef177ec336b8065b94f0e517fcb58274c30ba75e66e0ba5cd44aa31634421db7be44ffbfc61da8fc5a2a7f8daa8dfeb0cce32b4a9570e2503ce6075f862f71e7ac4376f8e371d1330ee44971b998620d646a442bd1eb2331b894ea3b353569174d4a54d9d5799b5e683529fe49ebef1ff2fce79e3989bd438dc36898360ccfef75836c472af3bfcf9d521e62c1e23ca9af0aa3fab5cda6a7e3b304af87ef0bac94c409873bb5444a2a6d78e7e2716a95c679513537c0f61eab11c3c7d1e5ebb02aae8e3a6ac38cc8a53911b5ce2d2ef78b8d8fb5d7fdfeaaeb1ece67f9abd58738ef2aabf79987a687e8309a72698ae3c83330fdc4835f8663aba27096958763)
(br 100
(pk 9 30 0xb9aeb1238baaa0a2fd67aed5fa22a22be4c2eafdc60aafdfe6d7a8d3cdf45f39ea01bac6c5d6d3a55758a99bbc61f5178f168540f1496e0de2d7d9c8b90dd90e130d9d978e146a5639da10f0aac8ccd737cb2375d11cdad7dc0a75abba3d8b9154d8a9fed20a1b7d8155dac597aa98282e7ba2a44d0de7dbc7c203d7e49a7510a89e2c6a5c57473ece7b409eb9dcd64d653059135c767a9b3913a3785f771e079fe75b09cfb8d5144a2b36b58c0d6e1af7678b6a38099501efb5fb8cd7856638b56e19ce1806a6ce604db4e8d7c7909edf6592e8ad0cdae719fccfdbc89ead1190c6c75d38c792fb3922dd6f75178e69b6672da53cf1585ff8d705894180239435f9fea94efdd15b4bc6ab84dd72ad8d68e39593cd7e26869cf62931f74e74a779ab6699ac3a5626869de148fbb3cd549423fe89a72a712a1057fa15d53f77562931d1b0e8290964e688f729c35ae1eb63)
(br 106
(pk 8 27 0x1062747b0e134732b16710d916bf2e2e839ac1af79dd53f7b9a268e333b9828acd64434ddf717fd63991c57ef219a84e6b34dcc4e2b389abcdbf225d44c14f3eec17e9a6f5913a1c3436c3a28d769f67b0d8577587aa308b4ba6a618accb2fbb14bec3648b5857051350ef721b6869838755759d0557e921b7d8a58bc866fb52c390b6a2f48912aa60d3d9671ddbf7b22cb5227d84fb422c5bf5cd558ad822e72d9ab98bd74efeb376a91784a614a45ac8b71690d23)
(pk 9 30 0xaf6b7b37c767fa4824d5aef2eb35208ffe2bdaa260b25545d7fb48b493265715875c9ffdd1c7b335ed18caf018860c6ba1c7dffd1e5cfd139a9becf79176d2a44a57418ea387477a158b9cb269a0d8db52611f58e32ed77902aaee8d954ffe9a2f4a30bbc2ffa17822f3f7339a64234f66a1c071a71b4b4d36999d15ec6dd1a660febc645214198dba3b40895a6a8abfa6990b74ae63a50858cae2ed283c2e81ce8954c2f1e17551bc39e574df409c72ddce6b4f9c6d9a48dd5481577b9d24e87118efc39cffed22d178fa15382b189c8e34c1e8f8b3fec39def31bb482b776c88dd04fb32c8cc4d28261cf49fd03d446dee8b06d1ca691359cdd6a6ca82eb5759fec3d5204a9e748858cb2e74882b575d44eb451262d3eb1696ed44079289cb25c2fba04f54370b5cdf3a8670385c4ef6cf418cd43b758758a88d95ceb03c37b471974565944dcea6ce65b81d82337b98d02d72bffebf))))
(br 114
(br 106
(pk 8 31 0x36f9ef60a9cb73c84bed2493a40f20d1fff12c5bb25cee5340bddfa4240d297e0bf4d8bd4391e522fc2b4b4d488eb694dac123dfa6b0952a1dee5bc59aca65fb7c2a777dd50451d6e958b7d9ddb5d93510afcd6092ba45039602c18695d896d1d2dc6c3d9c4df14a062c4a612b7b91685454a6ad7359dcbf418746ca6fe778da755da89644a8f8b0d922ae5f8354cd9bbbcd7c2fcd716557d9f7a55aa506a9adc8fda22d8f1bd9767)
(br 102
(pk 6 23 0x29c4a925d3bac58454ae6d1a6a3779fe87254ba3b6a5debe32ccdbe39a52dc5fffcb82fff3a6d2295f6c84f352d1)
(br 109
(pk 6 30 0x36a0d5da444a7722f78396e20becb12edb38bc8c4c314cdba5c123e2c1d8b14f6914b71a3bc1e04ef1d6daacda6e6daa39f323dbe1206019dd1e4529951ff453b9fffb5f8667663)
(pk 9 32 0x1a8d3a632bb0c8a2935c665c19bded81a5cdfbcc4a91072f3b41ffe7fca9b7a60eed53045ef3aba1a4bed83cffadcdb6f8228babce9ff5b868b7836d0a7f9418cea9ff37e5507b58766e4f87b3aaf0ec90bbf8776064adb48b883fefed3dfb5b32c8a46b6f8dfe98b255e6844095cba753e3315fff298ed8e3ba0c0103afc2e5d59e89569430d1379658e6f207616f8dce30d3cb75a4ae917fcaa89a2587dff59fa6db3a499bf0b986ffbcb48cd224500c55ac61ed03c81159a525abc66e99bdc75db3fec649450aece25488aeb3d116ff6f78bad277160e8d2b98d028b5890a445dff94cb25577a2fc8ec0ffb3ccc331ddecb0af3b3aa2cd76bb26d537b877a569e923de9add319e51466eac459752ae9a61a4bc5b7d231e2982b9db5bc9c4aadb4949c19a94cc6af2dcf23fe0ec9938bbabcc36da9e6ad65931dde7292332a3598dde6aa70560fb4e88adbd58216b41abd272c359581798813adb7798e8f6eb7c2abf04fb953bb9aed19975ba2a6d77d51afcc745fc9375beff973bcdacb2ea6dd3105f6a70046bfbfff670d72eee395506d6daca6d9bc908ccbadb49a5fd))))
(br 106
(br 125
(pk 9 33 0x8a39c7a491d110d1fa04f64f969574d84731fa263a37f0987ba1ba2d3d8af76452a760579ce22d005744a7b74cae122965bec15b5e69e41f8e2b73950aab82f1fcdf855ffbb7fca6f4520c8b2596145ed247e272ea04e9bea5659fe2b070be74241d47529288b84aed84ecffe082ba691c4a8dedca4503abb158ed7c7d55c7f790c22e173b667f1d14bec768134c5a7f81c8f4e3bce91768092ed617515676ea9c84fe1d47658b502da6b0df71e6261a7b14b09be4ff4df6dabf11525b429de5fb9c76a954348585f623496d0565e92cedd155a7dcc7294121828ae3c0e15f76cc75546fe90ae5dfc47894a9049c32eb381c86277b8e86d885f68db1e079222a49ff2c65a29ac8c2bb6a22aec7289447de0af7551d157bdb1e43a27ef576d6e9451ca27e425ba488e5a0aa791)
(br 160
(pk 8 24 0xf2ee1b0df5fa8a26450d69393b8ef766ec733fff85c4e142f3e0d1f8ea1a3c1ddba55ce441521309feffe2e1a3b0b8b4ee570d884fcf2377416eeb0c13de613948b4deb30bbc10353663b5e78e84cfda4450a3b5507655dfba0edccb93ed2b21f8d29beb109ac7ef9ceb576e90964fcc335e446abf06e871ce2434d6766055d8ae0f3bcb4121fa9b4aaed05d1da5548af76d01d6fc5a530ab58e7ce038ce39a19cf4385cb7e6b6d1b1eda44f96779ddb037ba8f78e1ef75f1eb7383564ff840d8486619bee66ebb84ec2899111a05c3e5bf2c8277963b0f9a61a090818eb2cc316b99ced7b6425fa9b7f1ff3f0aab86c86fb6a5d63ffe7bc3a91da77938354cef2d5f)
(br 174
(pk 8 24 0x12477312106c123bb4ae5d557bb244e7ac5d777e9bb1feef79ffb394c09cfc0fb2dfaa3de77f59b5ca48ef08ef2286c7748e1f245c9f8ecb277a10bcef13524b207b0f9525f239dcdae543b76267b8fcb2912d07e8a77a12fa04a74a0623fffb9a26b3a3796ed630f588b222d6cceedd1da94284d39050eed791d964becb2e44dc4269cb0b5c6d2bb566a7129a8ee874b4a2fa521358d0b44e813ba4a94d62f547b9ac9dfa250d48ea908c31a53c0a3633c2ffc92913994f0d83647d65387e235ba8b76da91078e65cdabebf2c54ed9a26fd61f12a890c7524c317e35a9479c9670ada3b77908be9)
(pk 8 30 0x15af2624a9a5b467118e65211d9cf136abbffb6d6359f81af7daaa3f298aa9b4f974f64f31c2def19ed72248adcb3bf555b7ac0b76decba811702bbdf78b583b7fe5374cb7691514db4df69e71ed559abf4344ad2536586c5c8e356b3f036e7177bedb882d659a0aa9ad0253da5d7386c5ce22a5b848dbdf227417db0fe26d6313911b48e6e2aa7f53d5a0a279ec3f8131d4436ef658ec3f9175bb9ff1edb4ba2ed74444f4782522c116bc9e3de1aec89ce2eb5f1dc6b77ffc6d53ca6573c452a6cd6d9b4aa86b2cea1053caf4d45b5a4561a7f550d9fa45e731c84beefa50da4fbb738ba88b5d3054fd553ea2da36c104ee805f4e61a9b37d132a55d8242bff615684e14f148b5b69ab74ae74c9e5d3d98ebf))))
(br 98
(br 125
(pk 8 32 0xa98f53ffc01b50557cbabb691d88b84ce491e546edf2188d670d04f1ef60063f8fff88a140edbf1e6ba445072f8c3028019f8ad8bd67ef8f2fb9da7047ff09a645691055fb60568b8524667f80091e5f3d9146fde4373ed88bff2e1237d849276579fda513f71dedfcb11455bad27f7b9863b175b836da8396fff3a3fe6a7ff62ba380e6f8dfcb7396efb74f03c7484bf54e77fcaf1d2dd967f90bec8ed6930ddb52b8cc7ecf7563b35ffcff2faaed11cae9323f6c08747f3f55630096ff8ea53bccdeefb0d1bf1e436915b0829a91476dd31d11be552abf)
(br 174
(pk 8 27 0xdd7b964e26b15b3de5fada73d070ed78e6aa7609fe8f185de37e74b3e4fddd3f6943ac60ee10c7c93871ed44e49e3b6e79820731af84e143a5c3a071bff9eec318d9ef22edd471c914364251637715db485259e090d9866b23a89dd7e08d875417ffffa2d3b0e5ff74f61f2a4d76964724d399df4edd2ce72a234078ac8c331faf8365335aa5886c1bef30f2c5379e6e6d0d965c411d39394e772e5563a6da792d23bb18ff905b4eeaa920959c361430cb34e7718634e4750abfeb)
(pk 9 36 0x7e4714d1ba54e352827fe7fa7c6b29a7c35ba0a092fc4ec1dad7692f91c1f939fead806208abbcbeeb633b8bfaa529bf14a66364f2ab48a95e3f09facbeef6f8af0084f22b046675758b4c7778fdfa5bbfe577ba6ed29b6ee5f2e3fedaaac13b8b97cff27b0cff8fc1c0e3da53b559916bdcd64f3fc4e31389b5864579b04cc4613dbea53acc7799140f2bafc365b9b77401213b98f2c61bfe3f37d579c5f3bd11dedd1396fc363715172dcea770ce4f6d97cec758b412ff9b4d67ea527955dd27023dc661b396090c4f159d6d7fe9f498246ecb3e2f11bb178ab03e0195fbd54ea7780457e580163867ce3ff8485b320abb00fff2b02beb1baabc46c0cff44e23229d4afde20996562698e7f7fc9e35c101fdc096ec3642d989eaad5774d7b46d937704fded22a3722a4de40e77619ee4313cc34fb768956045a307ddcdead86b9ce5023316b2c6e9f30c361fd163037d6e20d671909cdde7beec8aaf30c12e7ffaa8b53ea28113dbe0af6af853b5a7c036b8cc562735ff8dcc7048d60113c5a61997dfb62dcb9d)))
(br 78
(pk 7 31 0x3b9d5b942fff444b7eb49b5d820716909d6c6f2d6f26ace625351598eef3fdd6712ab830398dffdb0bd29b6630058207499abac84cceb9105f6d1cc330b7c1b532abdd517b8eb09dd7d946f170b4eea0883eb6a1698bcceb6eb7d44aacecb1b74eaff372998d907e582f7039f95a8319bfe6fa4c76f729b75d6911f953ad7d028b)
(br 70
(pk 6 25 0x69dad4a0f59a93b14da455ab0bf92116a944e1fed87edb910b999ba433529ea71d908b5be15cfd8c16fc66c73b9773b125b8ffeb5f883eb3af3358db040140955868b)
(br 125
(pk 4 11 0x81dac2d23f44ce89a0797ea22355)
(br 102
(br 116
(pk 8 23 0x1d6cf0d04719567ea50fff4851bc1179fb13ceb6330829f6b74f89eeb31959baf65315625445444e7ecfa43dd90b981b992bdcebf03dc613b18f71bc5a0affb129f83c18c629efd38dce0398a0c71fd9cf62189ce7bc9be7ed615a6b319562be22f6e7044338837198ccc71866c74a7598c6b71a94ad2e7593f729ce5a158388612f201ed9b4033f96e32067e5713a8825cefb35635b1bc8b4e85f9060c865046607a94d59322bdacc6e7718759565c29fa579a98c8474d58294c5aa1ee7fb17eff1f6af8de1d0711bcfc401fda743ba454e4735077995d446607cfc3a03758b9f63f0a29ee302af695ee30385b117931c1907ce0913fbc77b751361765f13189dec59571ec22093b9ce0196866776b0508b07b63d9717e3bd635d28d63395)
(pk 9 32 0x3d9bef1f760c5433a4c8677a4c9c5fb5538bf7503c8e41add4a556b2ae9298152d35a9837b10cfde5bbb601a9c35ab95774a65c54f1cd41c6aa75fb49de140f706ef10ca76db9403038a8bfdd29b4b7e7dfe17f6c3f7b29ed1fe62358b4a657697797e3d97e3d9f825ae6e80cfda52dcd63ded6929972785f5f8fddc0ada5f779afec1394f7fb485bba7637c7f224fd1319ae9316fda926576ac122a2bbfc778de3fc5d7cdd1753b5d41106ee092f8aa9e1feaee200f48757fafc916db74ee2b3d8ac44dd375a4af06172ffec12b71550cff152dc5bf7b9f061ef03c03578353d625ae3f5568de5fb6b52633a8a93906773fcabb5ba935301774eedb31aa96fda9159b66327048aedd29b5f68a93c7b31b4b74ee5fa7cd4ed04b5d4deb36a44df2826a2af2c99d551bcb7e0f6507bfaf75a54477975f211698cd6742097ed358446ef36e79d6ee75adc7fc88063bc9814ebba17cdf38d68d4ccd58a9d73e0193c7fb6cecc62fd1f3))
(pk 7 22 0x8be4467b1bf693fc66a52fd545cfffd902c63bfe9ff5bab5e615a20bed8c573a776d1705678ff3129cfb5b9ecaf7229ee7ff4088cfc3fa714b3c26f16bb29fff9fed1234f30d02a555119cc6fdb5b64f0ed1)))))))))))
(br 77
(br 118
(br 163
(br 117
(pk 5 16 0x35118acfce4ebef38a94c321794fb0e5f41833efc6c1b394fa044ad3)
(br 237
(pk 8 25 0x778fd846635c4ffec392689ed36eab08d626e1b16688a3de815f0cf6b01f270d812ba8e2d08794fd4473bc37054a5ce9e419cbd677b7c59728b473141ba7807ff038dc258984a9fc1097c6421d6f83a5cdfef37744093cffc85dfa2d963f778b4a623ae9bec3ea930bba85f0e13ed3927db7ac1712ffc87b3ee17cf51a73e3703e932144d06e617db77a38bf4a2effc476dee8beea52e1cf577e6f9e5b33873e5d2f9d1fec38d801eb2a17c1f397781e00a262d3fc77c597758bee22e8f16b3f17e81913ec86fffc34e5d671813fe567517f0e7ff685dff2eb0e36e3)
(br 217
(pk 7 25 0x1c3b17fd1d26269ef8447c5bbf75ed84d4261d227dbeefcb4438329cba7e10b9885be310bcdb176a4ff3a3dee7f825d94086adff8b475178995d3c5cddbf4990a5e6db575f78efcfc769477ee7871a6ef1b3bc4e9335b4926d25ac2330db33ed1ee189ea5407dbe8ec2e6532e8fd40d870db6e79b5c8e4172e81c1f2c89ffe1b1e286311770ed2eb0bc0b6b8c1577c5f9)
(pk 9 29 0xe7393881e7f802811b5a8b894252d36ee8d6467fcac3ada843be443d9210f967fe9411ffe936eaab5288ce610e7e346a179df80e216b087371bfb63734dcec1119acc3793a1a7a929feda7207bc6a26d718a66b4fa21c89d6a9443e2e254bd1eebfffb8462ea2da7ab6a1d22e9dbf6a61862e28134c8f8b52b68d5c4cda2367a9b61f73842fa3a894df10aafd5eea5577bb8f4bce5d661964ff40806931e7d7fedb2a011c59a6e708725df952bdd84ebb7e398d0b52689ed39ce62be7de5aa5e421d09b5c8dfbce738b3ce4be35d2611a7a9d349749bbc552f1b28802ea1d77a4cc3358748575b65929467df8bfe5a5026a2fed2946f0e15299ee14e087f1352ffc09219185ccd266a12e90dd861fb90eb7cc111fbf420d6619d6da878dcb2333577f3e5d40e1c2e3630f823349b49131df56a4367ba1da778d7fabbf38e436ccb2db1fc58dc8b61bc90939eaccef1de37b9bec3e2517eba7))))
(br 171
(pk 8 30 0xdac388c9974d8bcef408acbec3fdbd4c3d1299ac6b3b6e894c38bbde5c2fe48f6f99e718c3f78d9df01b04df0ed1c200ce32a77b4cc3c4c38ffedd1a7d6898b88d872957cbfa6c11d36dba46f8babe1b12a89de1bc3b4c998775a3c76dd119be93593188301bd4c0ca6579c45a778b64cbf6935cf85cbe3a256eb9daf34d3e34230d3ffa45ec3e137e9c7ed2f2f51752ba789506018acdf047efba9361cd347086d87cb22e8d0cd4705027947210ae7ceb6311d7c3b06db681ff8d6df2f8b5a4c6eb3fe5dc6862fc2e8f234fbbcc3af9dfb4e3308680fb53e6def6e97d47ff67)
(br 211
(pk 8 30 0xe8fc61cbf9e1d7504b6d0245b8c3ad65d0d8ddc13f7580938d7d7e5c3aa2728741c0ee7c5b7c8b1f929870b92f906f9fb306944be93ada987cc0db8de7b41d1773cdf2fd263f3599a94d435a509e58c0ec5f786d2f12a8ac4db42dae711ab630dac27a10e6e13d2f778ab3c6bccdf764c13f0a56dcf0d6ac44877691261bfe158b2cf02ad36faaf8b7ed05061d57837b21b358ec77d2bfe8b0d97089718c11a7e5297c865e2519ed317f325f131cee344c46422a372e97d3edf548bedab3a4d45df9ac36fb1290acc98689bcc6e60b55f8d7a45f7789562f20bcb2837a93e42a2b170378f1643351d8fda471b7c3f3590fb239afcc1daf3d345f6347)
(br 203
(pk 7 32 0xff975ea070ed3aab129ea555b0ec4ca1ff67110caf234091e4595f29f0066e932fccfa267b75e4bb87095454fa45938c6c6d9d30d3b3c367286f9d2b29e946efb8dce36a044e79737d7c36fdce9ac7295e237d964c303c01528acff40a5e1b2fa8bd4766a842fe644d8768bec61492ec62a1d2f6d0d5aa4ec563ae060bf3da4c344de6f2f518da6a747)
(pk 9 37 0xe62a43b23d7cc5c0de3945f22f7673c3bc48f1fdc8c2e110548edc0d2edcf5eb105e18b5a45e6bea38def2f0be8bcf6d3535bb2422f5a78edc0d2f48bd6fc09e5d98a8bdb70f8e377d6c3b3709ffffb97e27bbf112c3eda342e4a7799e7671bbf1b8a84fe3acead95945e9792fda43356d8fcd6f777e3b89841ebcb97d1744cf698ebff91e75b535bdc481a04ba5f887166bd63e4bbc617251ae919b0e758cf69a68a278417422f61f3519a27df1b51deacb2c94c4a6b1714a9b61d44e22a2d2fcd5a7cc5f155e7bd444ac49da6a8895e684f2f3633dc71c5bc734c79dde13fe4a49e9bbc11c7ac7961dda886cb9efdf24d74cf5f3be660cfffb4ea7be1c314274efdd62f16d60096e8f74f5767fbb2811cb855b7977c8b33169841c2d69b12a515ff987c6614992822cb0bf35c3ead2979d6c6c383455de079fef34bcc63b351af59646c473accc36d3b4ef9f21a70ea9c15ed68eefcbf79e670e9680623d149bac2bba795323c5cbf516e9288eba6a3acef4886362fe5e1d69a84477fcba6661019dae17ba5db9c6ee6a2d239a89d4e9a77461f711b44909c5ce8b19a88dd0cf326778d8bb2f3f0fc55e4ba5fe7964bedf)))))
(br 146
(br 109
(pk 8 28 0x8e71eec54c330489b339a617cf37e2e3cffcf90c2e345d370bba9ea1ab4f1703e2d47198ad02a56b8dcf64d03b535f445d9336d567ab6afc4719b5deafb356d38e071b3fec1c391e9f78e6aa2c3a944ec61b97436f533ffec38597198e899e2e7f88d16e072edb4d4978dfcc5fb7d4a89bcecc2ea50a0fc28adf6472958cbf4f856052e36f51d18d0c635d14de506ef7a8e8b9770e47b5deac1218fd26532c89e1a7797e55ed7247b6f5827850bf0a2df1cf5813fc661889e8e5900ebf13dcc47aacd5111c4e5de2790a04a6fdae33d689e3ba6d9952432c88ce2fb6d169082c5836740aa6171577a0c8474dcf38791)
(br 106
(pk 8 27 0x2b06b05dea2d35137e8aa386b418a81ed3708afacf73bfd6e721ab60750e26b4d3097778ac762335450bf35ebd261d48b7ea671390da96117fa65e15d98ffbbcbb4a8a264237fdcd9e788c862b1dc59ff7bed1d7f6ef56d9ecce1a14a706a39ffdae43c7f7f279667472c8d585c8e76e47213e1ef987b22dfb530c5bb4afc2137284d7ecc122fd44d5b5f6eb6cc298471134e4b34d9ce8e7b0d8acaee94ee72b6a703c4d31d99c359ccf39534d2f41bdc65955f964d340e13e5ccef2950e430f184ac5cca929ab6d986d2f2ca9b219188b2eef61f13545438ac87f661722ffcca77d8517fd65362971164d5082b0713a5e0aaaf6c88b19140b5de33889a72426a6b1ac6272d7e67e823951eddb0485e3516b917dc6bf32c94c3645e93be74354381dfadb87)
(br 114
(pk 7 25 0x6b97fd0d04a5fc9085cc1a501bc629ffd44f7330dce7bf06bf38435dfb4d211989a8bcce75e61165f33bcc84e5d581c72a872974d4082ecc2545958c25e44366a0ee9210522a2f74bf367b4b207a5e63)
(br 123
(pk 4 8 0x6d1b7bd3bcc77ada5ba47)
(pk 9 32 0x4205351efdda427bdf746a8e81223e4d247698c4474209e5ce3217bb0454d607de3cb2c85415dfcf199f84f3e1779d7513bdbe779d0725c78e770b666b35374cc89a3a4c12a2374a0b98da5efba6e956ba4c4a8a00fc20a812c89aa5213f1caa2475d375ecb8d9aa9b3991c5254909be008cdeec16cc54fd269f6ba0474af3589e0c3a471f6e6c1198d5b8c47d9a26c2813728dbbe2cee835a85d82c22b1def1ab35390a06f74a9dfd13f1d910c4d1283c567b8a9d86bbd4e81353f3769412590382a2874f7c21d7181eef479a81c154aba3f5ceddc2727b52868cc54baa2471890b19ba2bafff0c31e67b8ddf9acc6699dedf014df44486a7ffa2b49df9d1df9e8ea27fd0a4cfdef16199c9df84d1d77bc952d9b74e61ad348a8f03bdc47274bfff9fb401e471ca81756a21b2c8acfc14558d16fb11c95622ef26fb5db47bed3a93531a85565c1e9303b449a89a3777e5d693cc0f78e1a5d515889a0ac63a1c26173ffee3a21e618ac1384f76e8bc1b6f58142a22c2a9c34ddf73985fbf3f0becc0fff696d29dc8eb352297466738562c6a26d429f3bf17473adb3174591c0e729f1bb2dbebf)))))
(br 160
(br 114
(pk 8 25 0x171d00c6b578a43bdeec986fb35691ff1d6bd79acc33fb6cb2916e98da456a1ee75c152f1693186a6778aaf8c335c083f83ffc073bb4810ef790965b6db966d1d3fd2bdf68103b5965bad35228b29bc9d8bebf0e9c98cd5a4765f914b344fb0bffcc313445973bb489bde66748b665b97e5e2f8387509dedae453199dee5f69f3ded74096e54ffea6d171fc75a4b7f51b)
(br 82
(pk 8 28 0x2445a9fdb03eab478b052f9c9fc5991139cea6d739da5df44ee11776f73a2fdce7f970ee9b2ab2fcc31de99de5a32d15a44e3f74d47521f8b44e3a362fc0fa85f7f80c537225f94c7eef9864f86ddd02fd1d6b3184ef74586750f3fdce0701f4d9ccc36b94c070db66a6ce98dfa6b2fffc2e6b5b891245ccd6db625ee07dd8e7ff36cbe5ba39dec36b822fd1f8ccf77700ca68898e3c1797688bc74fb2ce2727f03d5e93)
(br 106
(pk 9 29 0xd225e8992fc3cead38839d76645a2e31c47e78bb9ceb71f7199e26596eb0f90cc33ffaf211a512125f9ee7e997e73c89cee9857317ef2cf21759c4e48678d364bc86b327f5b84e78c3c5ff6b75b31f18f71793935689bcbfb66c247ebc6fcd7079dca6b74ab23c3794fdcd9ab41bc28150981424bf23d6e2085b9ef1e014094fa6f61046e84d5fb1dcdce727e377ce178f210d03b6dd67f61305cec0f8b587d136b8ab1343b9785d86727fd1ec2603eab7929a2da42ebf65913071872243f625e9f7593c1266f66778e2fcfc7b03e5b3c5b8b8fcd61417d2c2669e7298910729fc46cd9bad3e619be7247138ff855b9d6619ccdf79d494c7516be1aee82fb6e76efb8e884cb44e8109d023bb43f7f85a12071ee76f1de44d61f34c8644f2cf33f087391cce81039082c59cfd648bcaf814d3f66efb825d6a22d6db9ef)
(pk 8 33 0x56ce5cebe578dc4d0d2b44a3afe3fb5f58cc8e6dcbc97968d48edb3f1cafcdd3fb08ec5a039c5fb2f2fdbe00febdd351d6dd237c4bb9417e4450fa263b0a7f88e6b6f97dd64138b8ceb7f679c86edbcbf4748f3f7b2996e5340fb5c0f0f6e35f9dff6d2cb1a5de6a31ff2ec9fee9717ed34434f3f5b69c6fd16bca44bedcaee02bb97dde97b4d2cb6ca6423323bc9fd3e2d1387ed6c63be7e63396da8b3c3b0a15f58db7eb8c0f3fab4fd579b6d5b9cdbda2d319561680633512981e5f838e33a6d888b748af6558e96efd77de4c627a8b9c0fdfff))))
(br 125
(br 123
(pk 7 31 0xef7b8544d3765d45d3dffef3ff1e534bc7c6ecc32a5f9c2fcca7cbf2fa040f88c2ef26ad4e271d09389ce2feee623d84d6536f97de4a42ab277d0c557e7ec39b2ca96fa908dda4e3056d)
(br 117
(pk 5 15 0x1ac7f53b0f7fff659ecba7e429f44c4a619154587)
(br 106
(pk 8 32 0x3fe5fef21b68d375e61a38e7bbdef7658e7b66b0e3f791a9b0afbf1ced5e79dfe1c8f7123fb7eda17732867bacbf9de7612b5212820d6d7d6269afe84388cd36899f99c2aff29971ca2b039346b1556cbe0b7bd1ca68467935baa9147abef8ef936261716b99219a6efc7f7ba3d385cf73dc74ba05e5df5115ab654b997c765f915136f8b3ee8e210dceffa69b48c17ab6b3bec7f23f9731fc02531fa99d4e89a04bfd279153821559c12f898e75964314bbf7bbef66128519e46712eace1d90ffe7f3dcbb4e177fcdf7dace3f8f3ffe5448fdd117a7b69ff6d95a04d2da17a75f962cf3bd1e6bffe1cff89c2e1)
(pk 9 32 0x175cd4584f62310511539fe5c8ee9b2c561d17c1a2beefdb9575558bbff6670fcfe8e6dba947be7fe9c566a1abed99de474bac4df15b3d55e1ef498be47530dfe753824a6fb239b86affeda28adb33952fb517a946e7fb66475d6da041c07227dfed3feef8b4df1b9fe7504b0a4d02dafb5135718943ff7e77a9d02f2095565c56898fbff8dd7c71c99de7f298e5498fe37335d055864a60ed0bb50ba285d779dc387144df409fea7118954a472fa4e714ba6fb44ca7c2cf79151b9bed651228529de44d66712b48a8dbefd14d6c38e56d1991cec6ce3c7fcf6944caf538246e2088c01a290b2c398dddeb388c66c2e6f34177fbf44c4fa3c6ff7fbf22b33824b8954e71184fedf2190b2d74e8c27fefd45130ef78fec35763b6977ce2f1e1c3a898ef68df6a35a382fb87f4f894ab4b6cc344cd0461f91d8289cd5b46a8e6fbdf741537cfcbabf))))
(br 174
(br 106
(pk 8 26 0x913131c7e3be5fa89986efdd654b3c3f38a451cbf60ab626b987fc0ed7eedd29b713746c272d77e53bcb3ce6bf1af0e0ec9cd6eb91c23df09ced3c88e04f7425f1d65f9f88ed4a62fcb963df8bf4561c3fdd5564bf48bf6bd9c6a978d9444aaad87229ae04b38387e2ed8b89d673b43f2eb69d30e84549d6ee2561c74a62eaad7c69ee1fbdddc1bd2456a5873df69ee4e13ee84f2256c567f94cbe2acb85d6fc282dcecd5451eaedb7747b6185b890c3dd3a092e84ceedf111986d7038e65bff308e76f5a04377b5ab910fc3feb171889d4e11ffdcc88a2713e44da31f2e39ef87ef)
(br 123
(pk 5 14 0x1d7ff6bed139ac013fd4502f2422d1d986f7)
(pk 9 35 0xc4d6720ad3d6d34c67117739fe6b928c4ffb5cecb2d98cd446deea521793aceb1b158a7eb0c636a2f7ffbb8ef963186dabbc758ded3fe76813f18c85e582d2f7408ec5c9c2ebe0cf718dffd1c3187e8ed2713597e36da5f2d0b9d6d642daa60d6361bff210cf697ca6cb004e9ff61863ff8c7d6da3a61c79b4633fc6e1b01f69c54af2aadb315af8bb497e39779b51e34466da71b855850cce51430f5d8d0267938c1332c5dc463bb19fe7e6111d5636bbf3d7c7230c0eeee21f9dcbb4f586277f71ffda235118909b7bce28f30d4a770d6ef826d5f1bb49d1b5c9dcda0eaac71cf696cdee42f2fd173b17db51d742e609e33931c621b31bbb2da4ef3b4a3738964c317f697e3bc3872536cceb7719b5c6dfa6923238e8aacf3a46d5d9645af72e0da13f57e1db3a898627dd02b63c2cf3d9ff426da53aa8856ee3309d4c27dd3fe0a01bdcff96a9cc32c824a62751409ecba5c77b921bdc416956c3596777eb3d67171b945eed27ea7529d0b94ffacf3bb6afc72453b9ae5fe959c156365c6630eba98eec6398fdde37230b939b69c1fb1bde8f58c2ba2eb17ebb26add319dc6e97e1fbf)))
(br 188
(br 126
(pk 9 29 0x27f6c754d1db338ddf0522b0b4874ad2f0fee684186b3fb9d3fb77ac2adb49b4915d6eeec9a877f53923afc5f916888edbfd36e226d9b98c6d61812397e725b8ac84df6b8c60a2bff1b9bbf73bfba03fb67e3ddae7e5ca710f68d8cfdb5386908ada934c0f3fa5efd3fd44b72fc3fff86e94153f056b9ae6e31d4c3fdd36d5b15baddc0e1bed36bfc42476d7b3fe375b94ada536e8d9665111ba4d022a5317f885437eb216d63e75d1144fd7e13b1998416787fb4127b213fe773a7f37dfa119cd671ca979be7f89a7f3b8ac3f2a3fcb87ed76cdd6d8ec98451fcffac75ff198ff2e3dafceb6ec98d9670df68ad261b5314cbf3519b1ba83a66c16cd45859eeac3076b563703d45bbeed297944b96e71f0ec098c2eeeef9a8ac3b26ec91455eb87)
(pk 8 31 0x7587113f57ab3fbc14e3dd8ab38ee991cd5a5ae533beaf23dacff1d97f68d61df513bad2207c085335e1d1e665b98c3b16feae21d264c340bd5deb3951673fbccffef3596526db319ea7fa4fa6079f8fedd03d454daced72995e452f8ba4526631f9fe2a5a371b7de5f59dff6d40877f4b730cff2291c7f4a2fbd57e122d6e263bfe1def6e8862b678e7748e3a2ef5517fcfc89ac9b6eb719ff29a476bb74beef6318e79ffddf1ff744e5f0a35d9e2b3ff58560edca3b353addcd7eacbe931c7d5a76807f59e66a75852389ffea2726f9647b5f2ddeabf37486a748a3d5598d117c463426a5f3ff445f84b5cc7dd91edac0e219f10c1e3dbfca67102ed289da4ccc0adb870dbcf34d87510afd1cb8c7fcfd6ed71d00da4beaac0e93a51b))
(br 102
(pk 8 25 0x14b3ef52fb0e1acb77bbf1dfef692f90cfc0e77b0e5f1562b790d39da36bc81cba9f2fb0fdea513e784e85446d213fbd45de2a2f22affe74db2f3fe1def792fa4476eb7a9fe421d3f2a21968a5dd1f9dd9ef57fcbe9781d6e289d49b0e07693fdd437df113d44e887d697b69a5dc71e79728fe0e7fa4dac5f3bddfedb66d2917abac287b33149df855f8759f8a8adac6e752e8b40313b0e712fc8e5f77ec63ad8cdf00db58759)
(br 182
(pk 0 0 0x0)
(br 202
(br 83
(pk 7 28 0xff985b4e352a8b92948c411b987cb74d84e9fc4a734bc8acf7e9aa88efbc2a477fe9ca72e939b7cc39799ec415397547bf7ffac71bfe558758fd4d9651329b9dadb138b9a9fc8e8151aaca561f743bf59873aa2cf173fc561fa39fcb2276ee099e23d3bf5d35f9870fca7a5773fdb46ed6176e851dc6bd6c66fa447f119cbcd22619bee9b880b1e2a5b8ddd36d5f)
(pk 9 39 0x3bf0fecc96e7b528db1e5ba946b297bf294d71f6646bf69bf6ea47dcffb0ea5751861fd99d206b293a88eccc7b89b457f7e61a958e3be21cf9d31f2ddd9355365bb68245a27359d15bab798edea6fa8a7cd48e775d3d5c43f6ddd2face913ff4a69752ac3f3bf24f56737cba6b4897d87199fdffe889b5d63cefe95cdb469652f39a9b16bb2db77d5b139dfe79a9dc4aeadfaa277fd65f17488ecdf104efe94e2e336c7e6d5d52b4bc62295894df512387fba5f304c1dadb0274a8e1cb396e5a7fdbaef96e9f69049b7dd87f50bafe4e91ef2ce1423cfd74e2c61ff5d3a251723a22636d97d223d9cdb6ffe1c174133a5f2ca455db6ca663effc78dfbab3898654ff0ef1e534f8e3b6916d61ca34a4f9562a718afb383ca26b5362b0bbee8989aeac4e2b1705ef9be2538f9a09a8d76761cc3d2bb2916e98cffcb3bf238d6e3556d22e6aa53bcba5358915ea6b871bf3881e0ab77119beef52e597c152263813d58730fb4df244298cffd2bbfa63bf4f8ba944a63ed8d6ee2afd6ccb2dd2dc5299fde1a6b3a5b8952f2cbf70e618ede66f97ce2913181e7f9b847b38b4b27fb3cdf7aa7d960a9114b0ebf))
(pk 8 27 0x1ea00caf1fed9b7b447f1895ae81510c774be6dffa47ca9ca948ab64331d029f17389c8825f38c6fcb736fae1cff9514dfb5e5113948b6fbc77bd5ae7181f6dba17c3a05ffcf1b84eef1f95e84073d63e9b3fef530d3e719cdd6423f77825b6da27e987ebcb6f0fde61ca85d7cb7358fdb485034a36d4b821eebb83ff139833ec3e6d9884edf23c6e0177c2b813de89ee60bfe1cf713a9b2a3f70e7f2385b9ffb971b6d5a053ea6d5b1354456ddeb0fc4fea7b8ba853ef57fddfbf))))))))))
(br 50
(br 98
(br 125
(pk 9 28 0xed5412336ef79a69f105ce137df9257e77efe55cf0fcea4c3b8f304770e2c7bf4233e4a28412a91b184dc0eecf2db1362734c547671f74f65b0c5607e26f76abdf9fe45499d4125fb2c5681da184ffde3761f38ab677c924c43914147787a2154095589a81158dcb7218064784b66da20a4ce9fe557b6152acef072a55d82aaaf954788dc13839cc03fc649ffbc7f9f00fef19c8fc3ed956bb499de125796e6d89b358823f3a09bef47f7e357b9147fd3cddc09dfafc1dc985da97e9f4791e8a3ac14095127bc6f4440e1de39c70bc7aa9febe61c4da9b7c3bcb915a822aec12159d153184e157f228ba8ee877e215e1c7f1734cdf6796ea72c8827f97e453584da99c703d1e2a27f70ac049d37c6f958829f67975a784f452536e8df806eac140f184ea48380e8a7f01d8cff0d41c5e3c176ef1a7d0fdb304c13abfff)
(br 118
(pk 8 33 0x3bdd65f82207cb7298709806008a81eaed82cb1f85bb6778064e0d9ca55a50ec1b2a6aef659967ea5ec874d45c43c77f5597870df6b61e04eb61861ceaa9cbfb2d8ca5215f0ff55823b79bac4e0a6a1f9730cbe56511737c21e976313930cc39d138efddff0c3aaddf9abfe269cdefef340ed0bf0d951694a560ded02604ddb0cf7ff83436c3a9bc7e5ba9472b2c5524df3a1d15420da058c16b598c1e55319d59635c255cf58828ecc37fe895476813fb0e636d5f5bf0ebcc46090db2ca6a26da510ed8d70e6daa0db88ffd60d9737c6add9fee8426fb0f7e0af69db0e0468b2c3b2eb13f9bb276094cdbd6299f94a6bb661827dadb75b0ea26fee84e51c13a2ad3b0eeb2182a94e261b6c4ec61531c085a40ed5f33)
(br 174
(pk 8 19 0x1ddba810486cc319a484d72619a96a773bc8faf6837e43bc398704daa71f781cff1fd28a5c3fb876fd4097d09de42da5a1c527ad027f86c4642d63ace417bdfaa730c4e1fb8bcb66c67594ef7794961afc229afac7ea23a0a273bce774c12e7ebac745cbf6e89d44ab0efb8c27ec631b6e1c38e5d7ffe7582485870cc1e451a95a9423a22e21810a7ba4e6d00677fe13b19ba5a06c06104247507bfe3f39affbf)
(pk 9 25 0x7e6304a493db5021dd5eeeda273598ce22b514f93c6ecb24e07ac84df18ffe184c6fd6077fc55baef1b09e5280f6baa6fe1cff9d64f5f83b37dd6b3bcdad963f00453ffed0fa95dfb66db697eff8696e3703b0cdb2fc36a275b18ff9c770d9dfb6635f77e295872e6330cefdb06fbf1385dac49eff68366b1ae89146e1fb19ba4e55478a9ac36a22f24dbae3c76c1bcbeb23ceedac140bdc7e5f6da11e23f77e81658b5eec3b7cdad73a98c5cb75101dacefe042b2a77e4e40bdcea2aa22e7313f7ffc75d161c5a926f9872edb2975ca2815f0fffe171b1ff75da6d7fddf8dc5fa26d1b6eb2c5a38db33c5e40140d2959d63bf7e42618b5ff2a1fb1945bb546d0713ca63755388c4c65bb2d1eefd44a263a56d8b9be2df73fe6824e29d8c43bafd11e85d6fe77e362b37c635f6d8be5ccd4f288b93e1beb1fb6cbe6ff39d))))
(br 107
(br 126
(pk 8 28 0x1a5a091fed9a0853f040ea6cb40bbe2a3045ca57b94c6e748f3f6a76c07c245307876a9672a11c0d69b6d420bbf44da8a5b8a5a2da7bdd1d4858c2d05ceed38d1e212a631fda9028a1d4bd2ffc55db0496ef74f8e94dd66add22c98c15114dfdecc0c6e5b8cca5fd15bb6842fd9659a874ad548affe1d835af714ffe0785dfda930e8aecb2cb7158a7b6999a8ffa98cc0fb2d559fb746ac6aa17eb08a2d3a6e29b3f2a9301effd10d4bd8ac7fb40f9ff2a4fbfaa98cdadb319abb2a22b55c388aa5f72dc3f3378ae53fec38fcc66a16fe87fd7f64998c843f1abeb551998fec8a7fe946c29eda05262b1f9a86c5c54f1d53f58fc893817d9141b2100c8a0949bab0b043fcb1696ebf)
(pk 9 30 0x1ce46f0775774752fcefda56cfbc63dc1f59a95683876aae33bcef79f5b18635577f5bed4a0916fe9b6446c5b81f1f6e3352fdab79bc80fed2b0bf7a8a3785743c4f418d6c6361596915eed739ffcaa5f914fe5331a45d61fa7e8998153ee71da44e3bcbf57c3f3a79619cfb60fc6bff7916894da5d4a45198da44be5695616cf8631bd703bdd823adb30e3cf2ff97e013c9325fc088a75b14bcd30567bc9fdd5ba6f181e17fd21da4f9fa579d9fcd567796b06b619d81186479d77fd86bdbf3488d757829ca9cfdef00d9e7f79ace6a7518274b807abcfedd3abcd0ba66b8bc0a8794ffe1aceea85c756e7fc6b83a23fe0744c2fde97fe8c48fdb1d49a8d282e17d772537fce2be2fafc04ed6ccfef2712179a0dff3c4be5f8de1c2e2bd54759f8da4c836337587a536d9fbd222d47802db2997f9606dac1b2dd7edb47b2dde75999de17ff96edb004c3ad408e95))
(br 92
(br 102
(pk 7 21 0x1b4bb09fc6aea2beb129c8b54a6b18dfe7e99844bad066b9137c6deb659d839aac66a331fc9fbf075aaf3f6719d6031fd8caa660726c7e971d895e5e66f90a0c0e4531a470e2a9fff6a53520c68ba889b054fee8fddadd511368de6d36970487fbbd6a1e1cac7ff)
(br 126
(pk 9 27 0x8cad3bee618f3fc666a5592e7db8b2e7f58ba7b2cf67fbab40a3c5aea11b6c311d9f273dfb2fd0dd9a755023a4d9f827ddf58248b0bc7fde2d4a12066dd565ded43c23cb1995aff24fd9b69fec8cb8b6ae7248281c893c703b41369faa5bbb2225fa39456817d8e8a84dfbf91c63f0d76c7ecb40b1233576ec9ec43e3a9f53bace5fb5412df075656b4af1363bb609479b69f13456724c96ea6d25df1127fb8cf71afb408fd09b344ca7bedd96bd2f10562eb2a93847846beefd0cd54e9c874b4158c751276cc7e3529be8a3575744da26c3a8f2e3f368522d1e427f38cf6c62a17fdff8744e093abfe7f9cbddf6cb305d59fe2081e9f65adcaa4d87e5dd638e8f445ff177b3fedf73a8ee8f60e4bbdfb9c633217fc4d987e8819e0806a7397926c1d02631cbfe42566d453ddbe176a1b86ee82bb387)
(pk 9 32 0x922e723a7f0b8d089c2fd11ee58c6baadee330a407fd36f4df63fb1915d58cdd903cd41471b69b337cc34919bc8d769b42e0bb23937614127f4086d28e33f86b6d560d073feaf31af8f384feb39a98cc322bcc7651ffbab2ce47fe8b98dd978e04e9b8cda6fc81fb03c17df0e0cf71a9dd92e8103d2f2295e5905c381ce39fef322244563a2e6b1991293eb1165cdf1a78df9ee0f31915ff1d8fcffdb0b88944d254e18856178c6af6c8f3a6b1d9b3c39be726ceab17ccc6bd623db66dc9bcb89cd60959c1e2cefb5f6182270fee61d8cfff9025678118fcc9b36638e6faf8262db659538ec5a4d8bfd637e0735bdd2237cc3d1538fc0e29759acebccc67b7ea4c8a9f3fdb4dc014897940bcc5a4daf8fd677ba44f6932a6dcb01a4dbcce305391f8036337c52a1dd67f5f04b5e457b855ed65b5cff03a4d6735a453fce3580f788d644d504dbfe75151f9d3916b2c8a91798edd62735756f703cff056d55dd)))
(br 83
(br 102
(pk 8 25 0x1e6d776091516b5cd6271f954ec7ffc544ad38653cffdf8a22fba742735b764d8be7f85fd76ec7e0f8bc3f4303c42272fc13977563b35dad77e93ebe2fd119c270250f1213630d5589f85c77b4b13a457e8a7aa0abf139deaac84af7e9e2bff623cbf2e83612115659ac762d1f89e44efe4d55a94e55d8b4316fb2cb7e37dac6fb52ab3a3f7b0ce5343daa971f94d2177e55c489bf304fdf8bb747b0aec9158929bb9419c1e0cec260cf1bc2eefcc87757648a3a3daf8fc0f1360cfce6adc641abb2a0bd593db09d85066b2faa9fd4475265fb5d8c2b5563da29fd854ed71b9647bfd36b889493cb3aa89be6a07214184dafcc787)
(br 123
(pk 5 15 0x2ab38f16e76e909d13a04bf6bb68abac7e6b)
(br 120
(pk 6 26 0x448834e9379b08379cbec560aaecf643dfb9dfa6bece00e7ea98638cb915ba1fed27f0e7deb84489b63)
(pk 9 35 0x77c45b6edf7b9986fb5365514e7b3524eac5bb24924c5ed15b1e0191ed92613df9de459ac8c7f671ec45bf9d3938fbcd9ee737c0f38a0cc39f07f5bfa551d7e9bfe33bf4502bd9be5c0a71c9965d93559c030481c0f551afebec3a4d9c4cf83799d96bc3838fb6d79d77c4d03c410eb7dfa0936ddfc3bb2754bdb50855eff0e23139141441044e304bcc5a619bf023bf37cd76d820759d024511a3cf6505fa9f7f86fb53b0efd02b39ec127fa7d4a83005aa4ea86fe1c84ed10fddb03a231e450ef2cdbe304a0d674f9ed44db6beb1ed876dee9874fa051e079adde7f8b44e457587e4dadc36eab5b0e5527e2cbbf4c39d87f021f93914941b6846e699d30efe2315829cf7eb39ad2f7e9fef31c7ac8ac6196768bf5b4ab06556b6d9fe5bb9c76eb1feb9de7f89caaf6b5c7ebe2abacdf17db2f8aa5c9b2a30e17a2d1e374bc462792fd72c915b45c14072caf8bed72cb8c0f1398725044efcb4ff154fc9b1c6da26cff044f62ef713b3c77acc3bf5dfb752f1189d1eeb22849dfbf5f6e722a5e597982a3c4a237589cbec6479500293051ba4ac446d71522b68ec12e745b3cdf139fe2eeb38dac89))))
(br 119
(pk 9 39 0x6f8d9fcec8ebde228d82434c6fd0adcb5ffe3a31a486c1245efc3a112d768372222cea44bbf15abb49b669112b69fdb7d5bdc0d913541b1360ac2ead222af722a951744dbeb3fe8f7bb2c362a5c356cbd7bece7df1174d3fb0a818b41b93128698c728ac0e7ec1576090af6a8909fad5116d9ff1551528bb05541bda619d7b9264e1fc594a271745bafbf6bbd87571f82ff806cb3aa4ddfa942e6e2501c8904a89b5a9458cff8d915f60a97bdc4daabf70e3f5827f8fd17547b2a917bb6b5cd57e0b7feecb6b0e8f1b70e8b00cff7b81c5627048abb326168fdbb3fdeea22731bb3ae712fc3ffd75b6c3f26c021df8061a20ffcdf1baab5cfc77fff12b9ce3f69151658242d1d213f8944da89a9fe8f0482b5d55d62e367fe9b4997ef761c556e0fe4d9c94f13c123a2a5fffdee6347a7d5545aec39eece2dcf6db1ecd78b7bc578822796452fb17ff90cfe559f3fe340f0b58c741d78ddf138b9973abb31b5d45fe7fc86935b85d84c67f0a3daaf58d84d8047ebde1c7bf783)
(br 114
(pk 8 40 0x7b8fe6b1ee0ec8700c15b958207d02a515bab06fd6fd7cebb51ea2e981eefcbf1fc7795e9f1a49eb0a4bbfbf1b9efdf3bc025fdb112ff875db1ca2246e2ff78acefeab74f687526925f720613d1bf1bb0cb26d9c6d4125c60c7986ef1583d44ddb5bab15e2929affba6f2c87158025f25408281c037dc59ae8a3bd4ee9986f2372f806dca225ff7d81d0316d722c8bb2f66d8dcea7130de6225d5bece5fa8335b1b2c3a365b89b55)
(br 126
(pk 9 40 0x3a4c7f0c656746345048e549458287257b4da10f2706db6ab2abfd3686bff8b2e22ffefd0455daab04914374a31b8cb5eeaa2ab136137df756936a4df5283415bf4fbc6273a8472b9c6a365a0b7e5a744e71f53d4f5893c51155305241b83ef20700c84caad24e368203849d1ec0877b2e04c158924f51bc0e1c65aaacd457827ba9a888f77bd4814242e2d6240e728f75db9e3c9f6107925fecb5500613ea79a970eb3c0f81e71b2c6e71fdd5b7b3fc5726231fd5598326847b47f56171d053f2ab71f05c75ec1472a3c9c2d3ff8e2c8b551d750d5fc3beec63fc363a8bb636edbdd444fd924d7e1efb62b8b1ec7ea40d117da044d82545260a63012ff9d6ecc6a40c03136225f65974f03d4503ee49fe9687fd92fd540205bfaa6373781e7f17608e5518b3abb2f6d7b2c6e45112fd212fd023f53626c6a1b7c5676ecf6aad4a9226c1207a04bf7b84ded8b969503635636ec46927e72fd048aa4c3a8544bf528bbdd556eeb)
(br 154
(pk 7 21 0xf26dd6168e49b176bda3d9f87b6bfb0ffbcdaff0ea2b5ffe3bc9ba238e7d26186f36b1fbf5e3758ad02eca4e3c7fd54b5e672f1bacc35f1865526c8a8f75a4c0216afc6dbdbcd3ea5499fe8f5563658a8beb7)
(br 82
(pk 6 23 0x3b28abeaa3a26deeeb48a227b09b5fa3df10bb5b6c2fd65bf1fb6c4e2d136426b318c54bff555165b9da251bd5581e3693)
(br 125
(pk 6 27 0x17ce3048adeeaa1f87fff3fe3b738c4df01304defffc6e019d2f8bf78a4868de3a2703c0135984eeaed9b6e30fe88d604719124d84de5a7cc317decffafc8a112c6930fd6e91)
(pk 9 34 0x6d8d6740ed7514097ec10745c6cfcdb1b51613f826ab698c3bff65986811125f8e54780760b7d9613644bccaa768f289d36ffc256330d02d44bc6ff4257998dfa3ada078d7fe722ab1bce89f837d58364e2ff5c922254a9f30dff396b8449d7ea88e5319ed96249fea8e8ec5636138449d8f35fabf186d8d8eb57ab1d60a94d681452886baa6ddb40a7cc365d56456b9edff00cb968009d5189cb12019df3bb64db992d1caaac6b5fb9cc64513a0545e6fd65fb837d1edadd8038eedd5625517df7bfe4db2c20681229a9edae61a7ce75f9680406daf68e503806eac126a8891502f747b5cdf5113897b232c86618ed4d89d021ca4d8c67e78ffe5a2ef75b85c8f27c15b47b6a8de8f1b40f643f45369d005ae765ac6b82f196e637bf586fed83f0b9f66dc18891881dc6f62d1c67485e42e67f65e4b2eb1ca27da1fd0f1c71bceb5b8da8a05ae8f39bdfff22037c4f516aff128e51b04becc65fbcc0f528ac2b72da27228e8b8fd5bf4955645172241b9135c5cffff30d025aecaf9ee2edb93)))))))))))
(br 32
(br 125
(br 98
(pk 9 30 0x3fe35318ae13f6bc469f0fe486f9fc087e5d967fa4da412427b0d45fb7ccc6a448acfedd238eac6022c6d26826fb3c5620b2d677b182bf2e3bf332a1eda9be1227c8527bf17049bfde151994c141e3bf6343037f3827633aa491c55a4562e0937e06a88b441a3f778cc4797ef86614fe435f2a833b7d26d27b04843551c5d44ec23d44a6008f7de5f104b9540843c0e6097d1cff0bea91a11f45025748104a9fe5c13842f4a0ad491e56158ba2813555dfa8c6dd3070a4ac4ef6f843e66455157619cff40bfe7aa9b4a4cf52b3bdffcf0bf53bedbbeaef69091be1a9f1d81dceef2153b547fb8a72f98d4d1eeacb777b52cb22bddba37dae1c6eca60181f5485eab3a05ff588fc26bfb52cf61f2fed08caf09c01739d8f114ffc57bd8dfd20dfd79d4563f3895ecf6100c4e336086bbea766722eec178d3c7e615787ee1bc5cf1e3c7fe231b8738f118dd8bcaf738673ab52e317fab2c762313caf73a18564d8660bc86e72bda6a9ff47b9caf30ece376335771e6ab381c6e26c86cb2122e1cc247f7b9caf7fc5607da95a789b659feaec0eaa757f23d8c178f5fdb)
(br 92
(pk 8 24 0x14354f871d9be7f4882f7bb0bbf696e89cefc54fc8a61630a4c262a208a77b10525e353d579bb2644115b38fd4db9c44d536ce1b17a45bac39b9871ba0ddfb0fd80cd8c123babdfb74562e2548e59ba7b0ffdfb1b17a4cc33ff6734cf9df9dbed228e47855551e5d0260e1c0e6cc295748df3b2acf8e3acfe30df2ecb47ed9549397df88e6bff20cd36113b18120755afd123caad5b481ce27e4d8be15e1cdd92abb4081f049fe07bec7fbbf03eaec4a276dbcace3fb320a0704e6fe10d44c26cbb3de469889a08ffbfdd6589fc12fa04c1f7da61179134b0e8a0bee8ab6c3970e2b4089cbecb30a2a444d8ce6d1561d673f97c4df8cc11390a49fd062258bdd338a0456a6c52e71366de92289555d5f5)
(br 114
(pk 7 40 0xe56ec6ebfb48aa2254bbe60608bd81f38854bbe2bbb8f01f078f64a5dd37d85db79660da7fa95eaec2b719d4aacccdb421cab759d442ebf48824034989b1c65baf88f2ed5e31bb7b454098dff)
(pk 9 47 0x6826ec7fd22b7ded237e54ba7ba8f2e0aaaa71f89b355760187f32673760d1074a9fdcf7240c8f5bf16fce510fad3c9fc99cd598e34f12065bf41ad3c34b1c5f1e5481e00e098254c12b0ce5fd47be98d79c033d72caf2c48c8faec84ea3f137b6187d7740f044c313806f76d9ed1e4a0a9557b739a955a7bdd1e4f9284b459e2b3d4ec6e26d5d8068e16e55c12e77e473b756157f84d804ab6734afd1ea326158136d1ee9e836ea283da1d571827dede7763da181ee98d35ec72b33802cf493fc0f1bf7e4219c560723d3e61bdecee73a95e6a3f00f6c77fb796617f229c64740a4dba26f6854a7f522414fb40ff7a89d40f74cbf659b6010444a5b90c8a372e3f23b9d4dbece300c4657a04d645e37fc026f7e7e079649b5a79fcf62e611edbe7f77edb3c2e55bb544e37e3c2736cb887d69ef181d025f9d7fe1fd9deea201fbf451c6ff81ef1a04855dbab3d88944f691d2266136471e38f3f489fdea77cbaf8a71d9d414af73b2c0347bc6913513647692a1ae993091dfd563))))
(br 160
(br 146
(pk 8 25 0x1b2f8e42e15dfb48e0dee9c63b2be7b2a7ebd40229becadc14e5e4e6aade32cb9c8a5f53639fffd48e718dd872bdd72229bf538c12937589b5f9ba2bd7e6a5f7389baa29b18ea6d61c0f5f138dfaa13ee987fd3184da99fbeeeb333749326ceb5330ffa631afba04dd2a910d7eebdfae5823ffd55a222e0198e3c4a5fb2dba43375ec26e4cec9e38ed1e43499d44eaaa25f75bd8d800c6cdc551ea631c36b73f)
(br 118
(pk 7 23 0x19edb044e1b69da2949ed80637550d9f9263f5b87e4a6db0c936f85b9fee87f447fafcdafb091feff8043b51c39b613d52a75b1926171b2dcdf60a898c4a5faf9ff6d005baaa0961fd4e74fb66f2dd55239bec102ffdea08a98b729a4dea3fcb)
(pk 9 33 0x4e67de470d22b5dffdb2e5340f0390cb76585cf7bafb7e8f663a44553eee1c977da7c52bf0f65c7bdd03a4486df3697effbedfe37e882a27ef74dce6d2df91dce45db06d7e8f377ec1216fcbb510b6e6717ef23dcfa3ddce9d36349d9091de3739be275122837b51e7e1dd7e8f6db686cff37c4fff37435132fdff73863ffc2066fa26092fdbae65bbf8fe7769ae9b339fe6997b74125bbec6f9f9f6c268681057b2db6eb689d245c36431ee090dabb3b91dafbadb2cb6bd87bbd9dd563b8b851dc8edbe391f50eaf67169a5931de33f1b4fa44e328f3bf48a088f7b66e8714948e59efd526d44a2b049fe8f409ba3f47b9da697e9140bc6dbda7a9387ed37dc912bc0315895022e77ff8cfac3bafc6d2fc6cba051e153f49af945d675e96306aaa89bef506f759661867ff3ad8cd31e8139d97ee2aa1edb530af6dd71c68a710d7fd77229aa22dd199b6a895225cf7530ee5fec19ed811022f54a9df44186e7b7fe6a5fba69a555aedb1b0ee8ab70cce3409ab7c2496fc8af7de69bb4b704855dcf7fb2985c6fd4f56dbf8fdef7a986ffaf85bfa97df6296b9ccf56fa4c1b9f16fff5f86cc1ff65303aa85f5b95a1f87)))
(br 146
(br 83
(pk 8 28 0x1726d025fda4722b04d337cda84b72c7bf7fc2a972bc463fda5ffd09b531ff1b2706d5774ddf714d54116e8b8a793b7acdaab874bc4d0394121238dbbf2ebdc46a26f914d45dff8e3eb2aee84806ea9a8af0fb4aa2b26dee1394ffe6f941aec6eb50de11ffeb556e9283f75ffc0e0191cff9aaf89b2a6110d52fb18d44db0e00b2c4ac2dd2e8ba6bf7e09499ab0e1b2f9262a5ea8eaefcbe63eb2288fff1a8136e8bbfe10f77efb2a8d9644d3f32c112f89b0391d26f7115aed5f856fd11a3dcecf498c636c109b531f89562ffb74cfda2afeb8197350fd146a8e3a9abfe6317a7a50bf5f299bedd65b0bdd8791)
(pk 9 40 0x9a7e752cac5fa08bd48ef7129704802a2aed4a422704e5c36d4ff06fac3f936084ec630357857bf1170e77eebd706f681b630146c2f54c64d94a3fefc254917cb09bf511ffaaa093fd262fee2af5ed0365caad7c4d914fd2531b0e1c632948ebef52a0591530ff6bbdbaeb2fb21c016bb527548abb09e80661a88d3c57d2822811bf048ab1b5a9362e1f83c07efc2e0f8d56e7f88a537bbaca9ee2b7591ddfb19848e0a91172714d4412430fdc6049567f8a8d8bef5c382bea1b04b0eefd7fd9ff8be3f58d4d2631f7ec277f5453f51ce58027eed09b921ca9e1c5f5f82553eb30987ac9c5361d84becb91f19ae23496a44d8e560bc8ad9e456ec2adf17e8e23ffd62550ff0f59635d90824ffbaf69570e77cc6be5518dedbb75b68d8efcf37c6a4e136be2e4517cfc495f8bb52a51cb965930c756986fb92b30ffa23b18c7ee40befd4371737cbe1f97f57ac5f9147e5527c3558c613feabb556a277ed702afea8ad9e6f85bf6a7121395290c8eabea1ff5803499367a8492f1b17f873ceddd5d))
(br 118
(br 135
(pk 7 21 0xf56db9dde757fdba926ab15349974291a2b44d96db134c367bf99ee5e41a53699e70954e7be004a7d24706cf836d3c1bff69a77f3cb8898697526a2c3828ba99cc36aa72ef2dc5dd4af9a768bac60b8d36a2ad2f1ac7bf77bfe1b6791db4566333)
(pk 9 26 0x17aaef920d99a05ea2b175b6d28e49f59b646ef8e2175eae3828f2dddeefc8e7fbb2816a0a5e685a5e4b958436c66eaad13d4946bff0b76dd51b666d45cabbb9665a9f7ef53d4ac4a2dd67ef3d55689451c0299ed81dea5b9c63c011a8b8691ca68de01802a1e5b86c55ffcaa5381067ff7789981718efc6f80d962b6a935d155751e1b778ad85a48ec67e39deb5594d7d8707edde5827338f23836560dbbfec98619b57587e4649e0b743f0d9affce750f7fce2c13991cd424331a8daf87f0235498b7e273abaccc335f239fc0f7fda57404ae8d5a5876797d54e281ecfa9e3b3d546fd02f549a879c4ba01da3fdea15efdbb2dd3e7337c3365a49ea12a22b4878e36f84e43e03e90ebdf91cc6540f3ac562e6f8a8dae9ea47f18c62ac4806fb056d009e69f00fb2253bf37c21e0a1a078022b13a898cdda481e394122b37d745dd9931966313908e56d23f7e2e2515a8bd436719f8c6fb177d5e312bb2c33d4f130dd93d649be25c3926bebf))
(br 174
(pk 9 27 0x3acdd65909c6538f388eebf40b5d5d9fe0906677eb2fc7ef245299aed1ff335f17c9da48e0ffacbe473ad7ec604aab067b7ada44e63d49b45d557ba7effcbe073fd4431ddc3fdd177fe27299bba43abc5c4716ebffacff857d6c61f97e637fe946c63037def2426a6dc131a041b3bfd2cca98766e1771189af445f2dd7f870370e025fffd77319c52292f2a5239875f13b0c6d0d539fe0acf516ec5d74ff9f8bbe4c3b1846393f1776a9b1297daebf369391ce3d9c0d0dbb81aeebf7b8363fdd1c6b2cf3f56e271fe5dff826f5bfe7b2ca221f8da9846ffb6824ff3db5cd75d813fe39d7aecb1057fc36c62fcc684277e8e58ca67f824f66d81f22997effb0c1b7ed299e773fdba53471770fdf9a4ba59376759fad5e312a3dee7e8135d7e0917f442f875b836eb7ebc63b11a496fa582a72ca04ba253f1d7a5a827521fa287e5f88ce62b473764423238d46a11dcbf5f0ba6b8ba882825dc775f9087fde7fadd03ff0ffadfb242452fbc6aace6d2476a49c35d4837a4bbb47153f5)
(br 182
(pk 0 0 0x0)
(br 188
(pk 9 28 0x374ba886b8736b746e426fbf5875304f7e07d221bbfcc677fff2f8a6c3c79dfafdd338841299fac412d731b66ff9cbdcfe356a661b0fdf9eed24e69578b13f59d44ff390fffe07b1cefdec6fc3f8f488bba6712f951ff6bd87efd4aa22e2b48b5cff3da3ce2e995e5f2fd6e1f8f57700415eb3be92bd2637e73552138fbf74dde911dd7cf6d734ed14bbb00269f8734939d63f7aa998771811d5bba3cd486275115a447b3b971a4fc1e9f389fe1fffc933db4ed0e1955f97c01a98aabfc38d86adbda6d2ef360a880fb6c5352bfcdb6eb0e42478f37c731b90d02076eaaa9b271b51e4703e77db369bb04df408bbac8add7b049b6c7df98777a37a879feb38ab75ffc3f555b8462e719147ebf3f4759bebf051d8aca69f409fe07bbd67aa912296739bb8b84fff2a7fd7c5ff4c1722bd9fcd31398dfadb2f908df7fa4cdd77e761176d4e7f2f94f22fd356776e8d32ffbfda07513bfa50abbc0f2dc854a3bc385ffe362bdb62a3f3fcbf7133)
(pk 9 29 0x34f152e8d545de6e987871aeefb4c39d9172ccb36e1dc66ddb13829daf5a897e436b81ea6f2cfc3f537fc8e369c67f2c9be61abb61c12ba2b6952828943f2a1c7d6c3ed9b64e478f197ae2fc5fbbfacc1c389c27db36c1ebaffd9c3f446baaf1bbcc5c7e3b47bbc4e457fcff23adcb1051569dde3b139876cef72719b614757fda451d7b7746a54da2715409ed1dba5253c8673173da5e6dd3a7d85873f81ead829147ff1bba88fea739238fee3ff954fec3e472cb05448a53fe9df22bbbfebf3686adbfd1cbad5589144156dba77c291cff4a155cdd74e97b748a9f6ff7e2ffa631c07bc4c311bcde312996df2dd454aec9878174cc3afdc52236f6a3d7c67bf4565f825a91fbdb1794d03c5f84fb633a447b5f17f4408b7cefd22763db8956941eddfeecba092fd225374f6a9e9c5a5ccb754ad77f9df95031f2ff5ae5d2f971517d7e6fe1dff1b))))))))
(br 98
(br 125
(pk 9 26 0x60ed9be932dda457dcbf74f04a05ea04a2909ebff51589b66d84db5ba7b4bbff7498aa88008b5ff40b4fbfa8fd1e1cbba74db6cf0e134c1922bfdd99d4eb3b667b914efded67ddb054e3db2d7ea0654f7430df3b1fea370e84dc3a8e90eb53a9ff3f02ac1b55e08f6ef03c4360957ee3bf0424563c46ff9ee2d1526cffa29ffe70093a6fc79ef844675137a76c6ae7aa5c169d036afbed08c1ad4df77d9ea2aac5435ffc4da897e6cf0eddf774f556d05210b83cac3b0d5bfb66dd885cfdba420a6de79b6ea77f0eaaaed4edbd59b3630d36098726c558615495114a05ff30c5a26cff2ffd47e0ffeefd540db6c3a9ce9d426f04d33ffbdc0c096d9b82aa9445f82a8bcc54f84cb3ff02c615aaa4a7dff5e3edd61f3d587217fe45e38e5c5a0795708fceaa72cf7e73bbcd9e1d85d3d26dd2c8b1c39b98747d1375b6ff9a09a75d9ff136db2a4fd5756756f9ebb5fc2a44db9c855daa9574f5a7b691456a2ff955aa382a1365b9d30487cea432e2d576da9323d1c8f3f05555f)
(br 146
(pk 8 26 0x390cd55d5915ceefde4b49342d7fef56ea4dde374bfdcf76fbab758a2c754aa567fcccbe7e06080ce9aabfdf0e1d6b9ab0effbadbaeac56f2367fcbe8e69090e4e8770e1b109360a6bd56e9265e1dbf48a2b0deb204ff99af91f68159d6ec767fda8764bab75a4d54fc26dc637cdd2f1982abb0486ce3841a26cf73535ffcb83a49ee945a91eefccc56539a8cea94dfa9f950d3396daa1d5b6ae672c82493238bac54db693677cfdba6671fffc7fcaa29570e7d917d4cf4261635f99efd0e9f9ba1b2b29cb84d9fa93c3af8be8e0d6a171dc23f54d951df509b0adfa36168fd7c5fc97ab69a8ed5a5)
(br 118
(pk 8 24 0x31b0435c5df7b9c75475b67f9d6f2df185c5ee7642d6ffbd5ba37dce7223408b456d231d121376756251f56e8dfdb36ccdff3f0ecc1920900c013903da52675958ea046bff2a86c74cc7f7fd0ed305b4d455454de6315a3875e637758fcdf7fddf2dd022a5c6130d9e2b2337ca243ec3eb104847ead2924207985d62e2b2137c6d8718dd6daf3199c9fafc0d1b1d6d8a98d545d7c399c9df873a8982a5ef27fa04c37fdb48e2eaa3f8d34c152e470daf85cffafed8769cdb84f763a5)
(br 174
(pk 8 23 0xf73fec67e98d02ee8f2abd8d688eebe7e0961ce21b0ee7ed21b3f58cbe84dd3597c37248e7b95ac4d6333a6a39304ef33cb78ea6feb35ddc3a1bbad20a1d3dff7c884dc339791c53a5d9a82a5fd754aa1a7806cb1bf0da3cee1c0d998e986ecafed1acefffe61828243638e1c8e5f2e658ee7b553fc56096bee81ea23bcfdd9ff97c148fea7a9ba5c2f871157c5f0a611a2fd517d8c63b3d29faaa61969d62caa5facf0508dca4b0e3bf33759ac6c63b3909d7ff33cddf7e727e31d110bffeabf)
(br 202
(pk 8 30 0x354e436beda7dfa2b1530d026fa88255596772f837745fc3bfe60914f7fd3412f9df69558c3b5ceed691df04dae230f79fce8fdbad2aa753fc7681daf60a186f74a61ceee35137cefd459e7f17238ab52ffcfd7583c539f846ee54779fbfe799c6b388cfecf61d96619c4eed20a7fbdcdf3ac791f6cdb75af998537a2ffdba772fb0eb70bee54e0191414e25b96435e67f9be3b3abbf7fc6c7a9d2d1dfbfec386d5466755b4bdd620829c4bea7798e586c60063b0cea2fd2645a2ae3db474ff9f88f02aa185c5247ed7578776e58767ca530db4e3057702a946cff1c4ddac331713e4731d8226b3ce4fe660a9fccdbe7bbb8b4b4f3a8dd51df6a8837ff3bf393f0a41e3ba8addeabf)
(pk 8 27 0xd760b48cc03409be208a8fd548f15f59ff0d678c5a4df5130fbb198a90f7e512e15fa96e771087efe2e097ea8ee98722bd4545c566fb3d44b1511a43de03bbdea2b7ff6ceb56ceff512c631af9badb61cc32135bdcdc2a55eda07dea2ae2198bbac6c2e42efc2f872f98e946eefdee7222f8ecbda2a6fbd4ff9701e880f26aece27ad2837331b3bf22a8bb9df86d1e77511fddfebce2cb37c5f0e30e85ba4575bf45c566fbd4aeded44b703b0c0cf0e78f79868173a4d1e1b189be371538c5d7ceb2f86cd77bdb36d530fa4fd30dd6ff97d8c5f77e5a3b8c3a11d37d5e6df5a88e330f69fe37c6c61afc61b6f9c61b9c3415e48e1b6339c7ee4471583675b5671996e1dc3ffdad4f))))))
(br 107
(br 126
(pk 7 22 0x2963da5ff23f69fdd666d2374093cb76eaa87413ff48c84fe75764d4fc3ff51cc998d870fd4b44fff90c7235f86cffb3c8e1f9722b6a3cff9d35fd69f10acef8b6829c90cd1327b62197e1267d12970e409cdb69f44dde0a07fa9890ac98d83f42637f0bfffb0ec3ad01ea22b376a302aecfd427e84886945a1dff846c336787fb)
(pk 9 37 0x16e2fc07359273e6324f49e61215ed0adaf58bf35d11b608460130c7581c1b6b9095b5a8b7601a0cbfff1ff1b2fcb41dfeb74beeb09e1b56afc7eef2a039ff170b8d7fffb49b122a36618ecccfd1b7bfaceb5f8df8b5820095586439673ed9ff6ea441beb03b4bdc558200986db8f36ce86fda260489984ffc47c9c54decb6bab61373d44623b0ecfcffab7cc360c5ade7d679dd36ea87f222a89e8abf3c88bf7de67a44e2f32fd7c3a268c4a3bad99b3cf2fbcd0999ca7bbd4e279a697a45b6eb2b7be14c139ceda4db913ed14bf3cd36437587fba6cd0c1fa9ceb3aabdda40149b2db633396d2bceadd7587ec6fe353e5eeaeceaf1bb233691db58b9cfe8af3a44daf549fb165a4544f39e3abf9c60a370e639b0c6e7f6b42577bab3887cc7fd157e56b1c737af786c778b903a5ee71eb9fcd6778dbcc760bb43a456d108b8edacf59150f31f6c0dd696e935f3f475673ff13516d6cc62727a86cdad6fb1d0579512e157aaf9ebb74b87))
(br 83
(br 102
(pk 8 25 0x5fb69a6b14891cb245012a9174fafddfdf1872fae8f23a4c84d4ddbfcef2d5f35db48a91516b610e5636e884e88b4a556ea4a9cbf2281d85a4848e6fbccd63a2aafd7ce3168f6c7fa229cb0b3ce26fbb2eada454845a41e24db26cb31a976c26cff6d3b1b65d4e3a767744d9a81cbe2d1d8a9f87baa09498672cb748e3d9d369dbc6b11690a94553a8990b5c7e09219c6d2077388949bec0f53d16fe9558fbf244455171b0e899a87e742ac6da170bff)
(pk 9 28 0xfca74765bfe2d6b8bf7ee70fd4f21db1121dfeda8b2cf67e8afb11bdd4ab4bad55b08b5829304faa7e71f7efb126abed9e0a2eb1612248a42bf38a0c1fb4f7ef35760a2eff9fc7642811588a448cb78f6ea97fb47e91414d44a2e6f8ec9e314459ea207408a9b7fe126d77fba2e1318d3bec4d613505408940116bcc44a8b6dff630fcdaf18b4e5ceffed89544dbd70fc1f3f694127f36d8cdbba108dd97b66a6f8254ecf10bf844ee9b6ceeb7b1fea9c506752236c08eddf8ad4a7e92b745c851e0908694d33de9cfd225baaaa277efe77f82cf59cdf319d0b8ebf5a4d44a2acb31bcce26fa0d826bdb1fbb7fe3fe75146abf48e1cc388f03f69ffbd826a5fbad4f4339b7fe1f92bb26de70e34188923eb8fdd938efd73bed260e7f87e5f9698d7c833bf7503ae7dfa1512ab1955c5020ad52c86704a04d51fd6658b526426a76002ea5c5f8e8ab0ebe17cb85ad47768634268f1d90926bedd372ed30e120789e31ac8bb09121ac9e2aa3ff0022c86710c6fdb611d81c5a6dbfe742d812fcfc9b))
(br 80
(br 118
(pk 9 28 0x43ea2515947fe2a491b0ad464cf5dd91e0738b48df86d9600acec498ccb6bb6740d3f89a746272426f81e1b3fd02a2931db5bccb21fdead5df55649c2c3e22476f34bce46be40f3aa4da437b4ffbd4e51be34e4c34b2f5004f1ed0879ad9e6584ad6743b45e66580210f67b6a89d9c8df7181e390e928d8d30d9e7458c7bbfc4f7036794139dcbbc3bc261d212f98e724757f1ddbaa128ec14e32fcaa448a98d1e491b79ace3954a369df503c6b442572815f3d76c346e13d359a08255d8ac481b2dea7545cc8aa9b2c8280271f6703c6e4f9b7de5903c164cbf29b2abe3f1af7a96502dad5d97ba8b81b6ea9c636a9ce90871d027bc17d4db263f17ea9b6a71f97d446bced56aa718acb31637c1f69e0aaf8edbf2c81edca37359dfee718479df7db1faaf7c137d40f358afecc10aaf9c66f8281edb1f8ce36c97497)
(br 106
(pk 8 28 0x2ff9c86b77dbbe091cd17b622d6e6a4207de3516d16e7bc169553a06ed6935408891d74f35a8bec56ab023a9e8bdb112ff8fdb79df6a20f36f2c6243a691def7bdb0ea9e21c19c5ad1e2dd3dd9388ff06097e8ec8582234bc141d8b78c844d60bf5963bda3f731cf992dc44a9b7da88678f1559d7b1cbb61d473fba7bb2d2f190b9935445a929e5bbedcea2d74bc7e81efc043fde5c8f16f1b52a22b37654ef29bca82b503c473fa0545b5ae735faf846ff843d45f60adaeac7eefcbf2f8d9ee2e5f0be191)
(pk 8 36 0x18c7bb190ebc729fb3d4a1befc3a562537cdb67459fc5c31f7efd159ed55a3d162af31759c3bb4e304a3916dad6358a98cb761a4c13c4f2eef8d5be7247792130481cc142f6253a0784fcb08b04f7e74e5d931b063dd3739fe2153ce26b96316d989a77ee48b6188d2485fae9bccff73ed32d14ea3f07517ee0a1a631291ffe459d87e55060511ffe631d77e719c5a93aa946f6c1be6b795a7bcd96e76d6a4b7517f8ebec6ea9e6efd6730d162e817fdb57e4197ee77912bcdb5263a49b1af9ff3fe755d8acff91c6cfdd2619ff6b6b80f5f9547e932e7fc7768bf6b8ec744f23f05fada23ffc25813ff24ffb410a971c6a2aa2f16be15092241bfb636ff97ef791)))
(br 89
(pk 9 32 0x185c0ce0677e1db5e0ed98582bf212294de421a8e7bed04ad31b186a9177296417da1222c89161411af384ea420b620a0faedbf813672b75e62e09c25f80e8aaa2a814f967acc2da9245039412c909462d22474fa05c60d9bbeb87183b64984b8722f6c7ed7aa555f9141255da797032c970e512754ff698d9ea5fb53d636cfdb7dd234e7941bdcb21faaa2e4b665f80bd68b74fa1c26d17ce0b3d5250d2c9365f82babb6422a8f22e0b0e45bcc72bc675609654485b3e063ad8962eb49421f7493b44180872b55267b516eac5b68f473ae44da1209b7aa4e05bb738fcdf24d1d67513d775b63af5bfb505f74bf3d76ff40be1fdcfee73d76c031535119ea846be30dace6d9a9f85d1cfdefc353f26ceb10b5e09fa6dbdee9b37ea9ce31ba26c2efc5e946db5baeaa476d5b1566deed84332fe3c7d5d93f4a6d8bfb9b60e4f95b5123f9513c03119ad02b38db2e4d9b6ef7396ec2a72bc462b00c5444a044a26da0aa84db536c44849bb49bd7bf09be9e3da3dceb388977ea73510412817b9ad1cdb910a9fc59d03f3ac28f234bcfed7073ee2a7ffae74f844c19ee7fc38ff1b52987dd5163)
(br 74
(br 119
(pk 8 35 0x47a7fbd846e1a5903c120a071565a0dfa682aec767fa8bb2eb7b91c1fc3585d303cb78b537a0f0522597e8a81c21f03537bc749389dc12dc93d4450691756e9965fa2a8e3f86b3d69e49ea5e21f214196476eadee2f45d91120acb20dafa9d4797bfafd9b63bae35453d587aa35e21faa263722c581e2b6130e125905557b9d4c6ecbadafdf90617f5488551dff0a9f825f66afd5f9b62adbb6594f13df65f82aabb26322b5c3a7eeb3abf6ce0d6ec86db3ec9f837a889576915fa3d260efea132c88a552e2b7568f1d2c955c89f94ad4750a1fb18d9ae0d22a44ea2ceaaecc1930497e0af77aaaed)
(br 116
(pk 9 28 0x2b0613e2c56682422503a44eb6c8e63528d3c2abf758fc6e53f6b0ac913f17e54d6631b1acf700dd581f4bdbbda915297e5bbad1e6d1b06f6cbe4709043b5b68b3a2a6ed7cbf12b66c26347bac7e837f0e812fdda6dc58b73f152fd9c8f6b8c32a13fecfe6d15119fc85b6f359cbf6a238a8d80edb1d488b895445506474e133cc9eec96e377674912a44e3b6d1eda232f9fcf28f160b7f73a7e118a9be257e8b8df781f8af7a95d9576f715c21cb76bb6becbfc1f50d57e3faf8ecab53b0b72abb7589522174579faa3d44dbee6b608a98c7fdb59ddfa2c28f5456dbbf3591c1e0ffb7dd028b3d4a9ac7e35470a8db0447631ac8ac8d6213359d19e36076dace813f245b72f369179eb20fc6dbe2283c1dda1235bf8eff5f0e77e1b2a1fb691d7e109bc76d8ea7cc66a360dedeb30e2abee3)
(pk 9 39 0x359fdfa9d84126a6e5f207cef37e39b0ce33af2c237e2b778244d118d0ab6f80271418d3c27a0e9be67bf9c63cefb0c4bb8f6d6086881be2d98248f6a595383bdfe70e4183cefda89159ded54e2300522d076c6b751b9751053c8507be09539fce65d3e6a54f244a048a305dfa8774cb209c38e66f86abc4d44de4ccf84d44d9c4a03e448dc0f3bf2a0a0735bab0bd1409164c1c6487f7abb493a6ad448dc1454b7038897dbab489670ea2be7f843efea8ecb3afc910d07082c76dcfdc011044d3338d03e7958b6f04f3131ff08acf35b539b7b5f6cb3a4f802e9a9ca9244d549ef224886adc93d23c27fba9db413df369b4e575677cad7c60c7928effbe89dfafcba040e61c55143b5417d47f35a0444b1847bbcb882f1abb15a04efda252ab91229d005eeaaa72fddf8ece33549a3871af8c5e5c57d476db3f)))
(pk 7 31 0xdbea6097129c9ebe55d887d4ce54a5ec2ef8ed226f9aef500cb7128acbfeb3a84f4546f7e83ff3b59ee83f5db04dedace752dc84bfcf5136c08bfefcdb872f8bec395319b5ea07dfa0796e59dbadb8897cc615f7e8de2e608eda91ca6f8adfa7548b68b914e7db6b00ed48a2e6b59dc631c08f76a452a488ae78c65fa27e37c5c47091530febadb51e631b)))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4.result
