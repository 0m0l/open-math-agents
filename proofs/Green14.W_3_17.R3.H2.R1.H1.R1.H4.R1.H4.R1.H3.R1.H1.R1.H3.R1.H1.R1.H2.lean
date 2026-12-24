import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2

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

private def cellTable : Nat := 0x1000978005d1ec7ae0010b000f28001e1e879cf4bcd0004c800184000be0005b0000c3c2f01e277cf1bbc791dd3caee4001c0edbb47a9d9800614001620017e759d53aeea4001ee00164749d13a6e81d873e001670007739ae640027e001b90003b8006d9c871ce4b8d0005338ae21ca70ce5b85000a1800351c06fe001af0003a37ade400158ddb7500021800129b86de000386d9b58001040007e0002f00113362d8400424d7b5d00103800069ac6acd6b546c9a98008b400430d3b4d0001634ad21a868cd9b446d1a1800209a067e000866799d8002a99c66cdcb346f999382cc1ce65e0017b0008b32aca400322001c0649918005499063cc9b1d000928006c40023e0007a62989316c4400352001dd0010830ac24000b8c1b046198130ec018c5fe000b7000ac2fabe17e5ecc6af50004280069c000d20001d0000a800881745ce001f25c9712eab84003a0b7adc5d96d2eeb61785ae000f25a9698005dc0011a00137000d12cab216658cb3ac45a161800534001ea001cd000f38001895c56e001ba569592baac15e55cafaad0006280063c00170a9aa4551512aaa816053cbca9c6594d800604003320020500027292a4400384a3a8c5294580012400088a1a85000068000ac000109fa7c5013d80077c000220002700011800079384de0000b0000226a9a1364cc9ca644e9312769813c4be001f04b92d8007812c4aca0a5451129296944002e60016c4992524e924001da0019c489218005bc002788fa3c4811d2468e400112001f5000ed8000911845c8ca2c469158006791444e000fe449118002f4002f887a1c4410d8002cc000fa0003d000df2128410a41e0009a41905216824001a481a04431012368040030e000fa3f8fd800254002c07d9f43f0f980056c002807b9ed0006380022c00378799e50002b8000a0f03be001f83b8ed8001b8ec3ae001fd0001980088c003dc739cc3a0e58007a8e438e00050388e11d2700ea37c789bc3d0dd1ea6e0f836e0016b00049800278d835c6c9ad000a4800388d434c6a9a50004e800200d033e00188338cd80064c0035a000590002a192640ca31c6598c330c51a2620da30c7f984530c18004cc002e05f97d0006d17a5e40021a000642e8b9800680b82de000a22d8b580055c00184599642d0b1176584001e2001ab0003f15a560ae2ae000a02a8a9800378a829e00163000ec80014c0043851945000fb8000d8a027e0020d0010513a4e09e26e00066268991424c0a425e0011a2589514a4a40019a000d024891126480a623c5791d0006e80062c004120004c228898007488821e0006c21885116424001d0419042308180033c002f2000a41f87d0fe3e0801ee0008f000390f23c4003a83b8ed0002380078c0042e0020e1c8718007e8701bc398dc1d06d8008a4003fc358d41b0698008006819e001cf0009d0ca3206618e0019a188610ea304002d02f8bd0007580065c0012c2d8b4170590ba2c07a15c468ad0005480044c003da00215000000a2284000682789d000eb09a2605212c29894150498005784811e000af000d208a224001760019410841086200460fe000fd000a28006d03c0ec1e875000640721c40029e0018d000f48001c0340cc1a865000ae062180360bc1b85c0f82d8002d4000d6001c60a8298007202809e001c4098258006082408c158450005f8004c400366002250001d03a0e40004200202068190360c4003940b82d0001802a0a400120098240781103e0802003c1081d000a58005180c02e000cb0007c012044001800380c0280501a0202c00c2a80430001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x30401100000000000000000000000000000000, 0x49000e00000000000000000000000000000000) ∧
    ClosedState 279 (0x30600100000000000000000000000000000000, 0x49001e00000000000000000000000000000000) :=
⟨(br 171
(br 155
(br 133
(pk 9 36 0xfe2c469c6a94fca4cf98d1b2dcc33bc5e95cdd32eacb7aef3b7b598322b090b2ca82dd67e6c82966e20447d7854017f553685eaf172a94b8c38d9170cbe8042fafc1d087de876d5b29579c2e12ab65e5b19a79ed1961d290ba47057f6a787e2cda03a1d294bd5e05724d24633f8b21365be44ff69ed15aa43bacf68d8ac16594094986c66871586ac649b681327166da7e1f2fe2cb578b3893173da368d0b438645633ea1de66173f82435e71bf36928da2cbc65c830fad6c12952a2b0c984489b8f5592e3ffd60a5db691e0cd7c682fc31b475a624dfda6e1b38338d03867f225c37ab1a08e4bd8dc3698755e8757ea47e4983aceeb01523db4571aab7caafcfa1d4b80e7caaf43a905cd2418282a6623db1375a6257f49ec887170cb867f6ca4c978d0d01d4985dbdbe56ce50af715be5d7365e6430c86abda67f1faec6c193ffb5bc49b5cfdc466bb7ea5c4b62661e939fc7f0477ca2caf05e9)
(br 123
(br 172
(pk 7 31 0x12d3c37072dda58cf5f79ea9b456e189fc42f49b64aab5f5abc6f8aea5227f1847a79b84796cb412f6948b753b46f18c6e25aeb2c15a0e530a370165b8dfcaa651148f57c55cbacb71d7012d938bbfe4515)
(pk 9 25 0x2ca61acc6e2caace1500c505f48a6ac6ed13893d0c4552de0b29d2f759d3dfe853f8ed1b9b420e6fd667ca5952a9e5bb8ba4aa13fddb1b8c8ddecb731eceaf96b2cc3160045b2cb6ce560b8a7b514b42a43938168dd70ab64072d0ca2b787f8a74f1279754a5155c7d9a57d64f19e2bfc563280d2bb4b36b6a957196e1072ebed04cb464a4869456955579cb75b6bb7b57aacfc748fc022d3d738d23287f271c6674ff69b4e338d0dfcd7cb30c1fb6bda5a2caaa254f191d3ae5633954b2c50074f3f9b8670f7e732c5aaa2d5e6f452296552120abe4ee9622d5564f252dca4165b33f3ce5d79b8f8a4e8516695c5738b1549e94dc34c5ea1c63759d97bf8dd1116516018a71ad169b45455fdf5009d6accc3dd15eaf54b67f19986b3218c8f68b755519bfc56af4511e2aa456555a28b2a8afdc2a88ba886665bac441c5a510717ae20f56155db652637718ac325a7cb1a58c8f52de0adca5b9b5c359b8d9783202ffe7ece2860cbfcdab7fd4b36e8335e6bd588bf62b5b066e321a6fe45a949ba5b44cb4b1253f1b))
(br 121
(br 158
(pk 6 16 0x12e6180e65efea2b30ac35266d25df6422f3f110f2541b95f63217962171992b6a4292fc6fe1bc99c4056e3fad968b037da10caf1949f1369f8327f6f)
(br 174
(pk 8 24 0x8d1f4aa2ed301219d60df8cdca6d85d620b8d20bb95a5810cc0634aa5172e995923d781bde2117bb970e46deb21c0a8a9ce6f69915b55ec78693f0692b4aed341ec64659bfb3095d0d55ffda16e194ae1ed2a8df3817428fcb701499bdca374b9dd5eb0be43bac56a2e3f079659ba374aac42b0c9650b56e334a85d55d3de21c5b1e1982b8ded4a58c1bbb53e869954ae9b79a0c5964721b4c590e84ddee91f865b6e33fbda9e37e3f59abeb7e0234a341a5152f223856318cad0a5145164517846d8f0d58730cd376c87eb516e95616d21dbc2f86566af9771bdabd727)
(br 80
(pk 6 25 0x21c53f7b4051a47ba529b1226aa2b2dd6c453f5b1bb8d28ac1755f581596af80e02dbf74197741963c5892f10a9c7120b96a7ba7bb1afe71954aef9)
(br 120
(pk 4 11 0x16f2afe348641a1571696ef65a4e2d43)
(br 70
(pk 8 27 0x58c5b0bbb1e125330350c5b5b92feea6e1c23f0a14b757dad434ce73790771888ac0a9b252d998b50650dee986db7cba47ffe297959eea575841c2c637bafa75986b603e715f3b433bd8e50fd2806064cddd01b2e43ad63c7ba326f2dde7cbc438b486fa6f16a334a2575a5dc6dedf3f622203b6c8632023485b8cdb7d2286a5d86cc19acdbdb6a17b4d022cb23d5f7ba0380b6c870d4bbe4e18350d97b8ba5caf38a90ed5c5b4b2a7b177969b7ff89)
(pk 9 31 0x87218c9f54a6ba4cc2b5b0d36fcfb7ba3addec3111bf02bfc969fede4f63f872a8b869436d5bd8b7ee96e852b0fdd24319728e538b2c2a2ca66c7856954d90e6619588fb7d677b9466cce205c5d8dd25a6f670f52f1bc2deeabe896f120ef2b022bd60f6fb1f85d66f92de1cc7b12e56b51f7110c98f6d96285625594699ce1e521b15d594b74bba50a690c9ad539d66160a2c5dd1769b872ec172f2cc0b37e7d7157b2c1a2e437496e3f4f21456fe3ff9cf74f7465fec2cb7782c05e2d065a2e758b2bfc327bbdecb88b8cc35b02e228ae1b2cac0bf76545b7ba2a6251788455da0e230f2e20e2dfc7299872ad9f456157f85cb30b0cc3b78de5b79d6e2d815893ac169e259bdfe7f30d0c169579cb70a9bdd17145438b5e92ccf3c3b09d64f6d5c86cb16ad35bda54b722641c2ca2ba42661e8ae196fba971bb8c564a93f89f8191f926ebb369a7f99a73bce2db9584567b17fadc3956e1d2a7f58a5))))))
(br 106
(pk 0 0 0x0)
(br 117
(br 158
(pk 8 22 0x713fccd7b5c956ec726effc50a04ee4b65ba226f7282b722c6dbfb74970dc55eff625cccb2977d42cae2ba1bf9c717f5d83da4741a222caea413335bf2dd0cff1bb86b33dd72ea2cab11fefefb2d96ea25ee8ac337ff12a994f943464e1867c4fc331c8dcde434137f1fcac938696e1bfbae1ad38a5335c45c0e94b7b2b7b42b6f3ecb74ae729133f59aacf715b7b2ddb512d767f6e9c3190ad290a6e4d9bc5cd9513faa86456ab0b8bd7)
(br 172
(pk 8 22 0x6d5fd367d1599b11428bebb17754ca438b009e4758b936911397dbcec488af2edb3eca8fb168757dd41a5d197dd05abf1a47db91950702955b836b0a6997394dc550e811fffd7acb11a5662e7ff439ca91febf5123943aed73858e6bf512f2beb176e7dd05ae9ee974de72b43efff55b0e6a872b10197069745d555a24e521d873284815ade0f5632a146fd73c446930d9616ade154bb8641dfc41d6d4a4cb41ab324d065a298706b37fc85445f5849bda4e1fdbd0a1541c5f226dd12b2734b8b2f37d7)
(pk 9 28 0x1253f8159abb3787526ea37e19599d62ad54ccfa5baa32aad3658b2d668392c38321a04ede7cb5cbaaaa4f97fff21dae2c21dbffca596bb0bd85562fa1589373ff6cea3ceb694690bd54567e71011fb12ab0baf86196d85f69b42adfacd9a43624327fffe90943bfe15149a4ff370561d4d85e6679544f399415dbdbdd1fc38defe3fed956beb43f0eba42c1e452c6e3dd4a19ffd510cffe919be4fa167f07942c9887ffb9c61433281d0b0c9fd5fa196ebb3ae8a1e2daa8a5956c6fd0bd961d3fedf8ba11cff3716c39111fbad99ef36831fdd50e3fbeaacf099f8b6885874839b7ba9573cb83ad622ff17ba5b16d073ad448fdd4560d57e4ae2a431ff12e9330cd68eb872f5beb90ab8745b1a5f65a2b38fc96edec02fa9521cb7ae6d8c9ee1a3fff0190d70d896dba8fcdaa219beff9685714aab5cb11a495369516a667bbeffb12f6b6c87858fce5d2f74df80cbce9589ff0b010bcd88d2e9b33dcf709da652bd946e830470b2dc7eba0c80b135f2897d0a5946b9ed377ba2b7f0e554096e4afd23f6ba1e1baea0c52d111a4165a5941b83596ab876cbdc86557f74acf08fe3f1909)))
(pk 9 33 0x9702ba348bf26c2e340755bac1e420ead635fcc4c8e70b62456333ae34320f28316543abe42683817e51d61d6a4c7d22b505a1da5aad1ef3ba484d0708eff11aff3f8e8c0988f0f292426e943c98e46e71c29fda5abef3a0d7681568b455c965d8273ea0ceb374567d6325ba1d26bb55f21305c1c865aba3d8874d951fac6fc5658927878d5580e7f23415d2932936cb85d58cabb7b4a96e2b12c5a9fa51a41a101c691ebaafcdaab022038fc1a2e96ccc1df92937b05cff56888d28715b121935d23bebdc8d3314fc80e2c52fff69243b26db0145df68bb1a37e61ea287368adf22e99a22f7296262a37b7db128318dee6e8ac867d49161bbaebaa23f85ded57e52e3c47b74ca3ff9c17db35cb2a5c348c84d50ac373e51d7f6d8347e255a0badcf9449d51d15968fca4318b6960519ebaec6cff3fc2de3574074d8ca3ffb5263adb6c94833193f0ac3416dfffda58d9ff5f8242c19033ff871d2cae9d3064da1baf))))))
(br 165
(br 123
(br 126
(pk 7 26 0x28d79d8991e045f2b9c875c6e43538d225017cbedde3d770bd4e371f0d27f3314da48d939b516e09522f8692dcdc842f8a6719e880e29e8896434f3e8338a4a5ba476b9091eb301d451a4fe260a8ad16e43962f8a5bc1d5fb05c48f01d5f12909fa154e1a4dca77722a1e3bc5f909a88dacef62bb1deab8da67921fad3894a78b)
(pk 9 31 0x8a3e7a2f90aa839c362b6f6fd5d9fc121590679fa9b4e516ddd4e371f1d47c54f7424fa22667f27c81cb770c0dc55390b64f9cbe202b86dfe377b1a479273d5a45a206fe7da1e8fd7c218fb39d455b19feeb063e306af12abf8240757cea84e28f32fda7f983c7dd956340572faad096ee36bdacfee451d56d53b8059c0760da441fe5761737494b4c3c854efd5165eb895debab8a780723d5f21486171b9f479de92acc9eca318da6e426f70b8f8ee8f57e938126117b1515d8d21791e6e96b38a507374f6d23d42046732fdcb75dd3883bdddaa4bcc56bbd70a3b579d76b19b457c96f487a4c694a9ded3ead3543d0fa48d2d7552102f39f2bba08e9392548fe6e31a9c0757ea22947b06ac02f7402436d30d83c45b024cded0cdb536a0723d5faa4943c43eec7b55caaea53c1a409b56f7690f624b21eb69e27c932cda9237e61be51aaa17bd2493f07a87b365ce5bb2d5f31aec84c4b49c844356a201aa3dea2141cf42f28d9eb8b7aaec18a2cf93ce3e10f55cb468abbce8ae2468f83ef4e267ae2dff9c5483e551665eda528a7aff59da41b8f82ed3d40bcb19bce37219499d688f199682528125b4f3f))
(br 139
(br 175
(pk 5 14 0xcf1596c660b3f03ab61c4afeb19b5c44d74a9c8775279caa77d61504ed99fed)
(br 121
(pk 8 24 0x21d1a0d1986cc1b4874838b1e8f9979ef72ccdec430e8f96923c241ff3d11985e167e07e8fd6445d28d0b3f87c3faca0e770df5b3ef588f7490c7b0e46edc8e5a48736c1c7c2e2d0bf0cd6921bcfb636dbf70d961d07f4c67b6bd21dba07c5b6c661b1a569588dafed9020ac58fc1a7a7f82b2c7ba7060e18bc461d277c86cfe6dda43ecf7b8a976bd8a6d69d28883e869410c2b452a573ba48e128767ad2f71a53ce3cef45f81a04073fbe5d2dba2fac2a3fb682d2996160f86c682f040d050c7061f8e8c30dad2cf7d6050b854693f80e02c1d905a7f1034cf165a8369a8824864bed)
(br 109
(pk 8 28 0x66fef3b86ab27acc2a5220cac15ccd9eef5dc459785c1725eeb058ae0aa92e70acccc2642c573ea6df6175db0525baaca6d871557617dceef05c97d7ed222028121ef694a6fa99e2b1b025ed3e96cda1b1a4fe86199fdedd31117ba2d252886f685adc87048cc864a5a7e307a975f2b301d1a1579b4c561fc38141706cf011f289074a16758b73665da425a29b2132b1294569022583a6c7e768fbfe251f491450ca256bd941395ede6b1aeccb8390f0a6bf5fe93a60eb2d680a92ef198a58590aedfa7d83e9)
(pk 9 32 0x6ded576e3d55c89948120f9e67b7487b65561d3ccc6830b7b6e2c4d063fed412abaa6d55524b6bb01de759b8b05eeb67dc02cf95c217b849ed7f6aededeeb2f712da792ba195f5b8049384f4895cac86fb3f20c04fe6eaac3ad9394db4f3336cf6beaec335b7d90c2e5b8dd561d2d27fd4012dba907a759a474d9f5821a566833327907926d4c4cd36921e5d21eda572dd9e0a085553cb73f3fba5294e5b6aeded064316cacb74ae38f7fbb4d8fe522b589f7d47f3355b64946c55721df603c446ef6b7b278492a6dde6134ae4098dac3a186e1d2184e25e9750a9f403863ea7293de749e22426182705986171d7d63183a2a6fc94fe43ba85548fffe0be92bd90f21dd3442b21faa18fe7d309a4e3490f62bba9b99894f70b53827ba1c09d492ae86627849f80b092b2d9f4956e755575daf6e782d9e5d65a0c6e431fa6ccbea4a3667858747df729552db6a77bdcacf6bf82e840b874ae4f5171e372e9f4dae5848aafe36513f4d907d3695a10eb55f6787ec318c5aac83d10b9ee2b517169928e9b55946e2ed8c5bd2169f869b2cf151f))))
(br 121
(br 78
(pk 5 24 0x21fa52723d5f2eb64630e8140756560b6c1a4342bdd9e3f5993cdae21b)
(pk 9 34 0x10736887adcf3be479f131018fd8cf98535a824f95d977898243b4bc1f511980e9392824ba8449ec580902697c131e9a6fc91f88e5b406da2b41d36fb3acf08b6a2caf685f8ed5652e874093e8dc5f2bd8cf11cc641c83bd7c9b119a18862b18f889ed0190f18c86c3c71c4f061c2ddb439c839b55dc38248392824b6b723c8722443c1cf14f921ed3b6313db85f833f93182d3fd891a8771ef1c61c346dd2c93929246fc877d219e8b5028bdec4c300fbb39c4b4495c0e2ac9a5e5543c43aac95a4acda9d6360aa570f25e70dbec2b4ab7161d2d317e2585f8ba55df5894541790e29443568618b6960e715fabf2b35105a17ddd901a8627bdd5ab1beb42b04070bc5a61f88c60530f2c0227d5f68b4c9cf6b2c16b56324ecb4cac9b26ea924cd0afb69c1ce25a861a4134e01355c61d96f68b9b40219c396b041a3e2a8b368dfb83ee59d65b6d5bdda42e0d01c9e870f8173c25a2057c8c661a0c56cbe903b52beba24f2578ab4a6d0a833f2281fa295cb742ad21a1d6c94704da036afb81a1ce7103a34b4ed886f95a1098f9b4fc9e4383e43c6b05b65d90dbd96e2b58d121e1487178d25aaa51f95a4fa4f7bad8860a256d47d1fe93e7da7cbda337fff))
(br 141
(pk 6 18 0xcb0b743cbde582df0f5db8f1bbed27acdea9f23fff308929ffd27f8fbd2f286665ff86dde1f60808fc743f752ebfd7b2aeddfb2257521c5bda61ee992cf)
(br 117
(br 143
(pk 8 20 0x1295bdcb7256ca136a2e09cfa1f1f843c1e47db25b96dc82f2149c87ad1c92c28fe425f0f50b2c7e2b58c2f157d23a7d02dd87336fb5d8cd3c8be7fcf075d59e70ed21f2d17c56f73dd4ae82dda46d7f0fbe533dc38b5e110e810be5754a23909c2d965d2518d9f8219975bd8963f0794186757a94ac687623823a792e90f1f0277f4d865cb1cb4bcfa157dd45c4fe1d1f04e3fd32acfbd25b9061f4a2585ff)
(pk 9 38 0x2be045d7b46fc56b4bcee245f9129390ff297576225e72dad2d2c3adaafb8131bf49d17e349fc2aab36bed008d8cd5ffc9693881a255b3d8b0b1b884e1d1b81406d2d5f81544ba166310eda608045d5ab295744875b815c891570a6328d3b7b2143431ae8da2a71f6eb8025582bb6c3b4b57c1ad918c2a0bd746fc5d057b5ed521fa9690db695136a2c03e7aab3750c7c40bb60c3f040356463dfb13d8ebb88dbf2866b4b061c168758c5f18cc3dea8834f75daa43815fab18be2aef94baf739da875480b5b495a576f6f38cc861f04929ed53f10f8621a2396212a83633254306cb5110a19e70ff505f4dc386c2f3e9fc66f69b8874285550bcfcc11b8a5fdcad0e68aec879fc6321c94fe668517d07538277ebe50f84b833ce33373eb2d82e2b1f49b51563b44b5e1358c6328829af0996ea98f09cb198790a9e0c339b1696383851115bd9145b2a731e6d623c4488a111ce9b18d07964296dee0e73b13ad36a73752bbedc783f0e16fdc742b7caf65553acba66318fb1f09c837d03feefe0ef487e7d5be98aa7fdaad26ffe784df879c90cad42f75cf))
(pk 8 30 0x171ed3024dd066d68aa9379e67ecbfcfb5d05adc5d2b3da86331f928b643198dc7ccb5a7e4fa43c2e24c390f7bb671306d57d6550265a50cafe4f7b4da86e0a889860b4266117026f68bed4d22392caf8a96965bdd7b5f261a221561ecf06e2c2acb011d012a4667d3fbdc86cf6585a23825d15f79c8525b15cb716e190e2a6190f6c874baf69edcf1d6941515a18867e1582f672cf9fade87ee97b854059655c870b6d455c87b3cbbd4162f404242b3336afe2f8ffed7525420b2101a24283a863f3e96ef741b05d22ec965ffad7139))))))
(br 120
(br 180
(pk 9 30 0x3d933ee2a765a8a4d144d1b96eb93f5e4fabcec863adc9dcfad147663c4d499dc741650eb2cba031a3b75aa7ef785c625bc8692f396cfad377aed0aafff15f7afd36aaba54479d90cc78743be21650b284716091909616ce229eeba7d259626abd0aea5a5d112024790cce2a2dacc7602177e85413df82195e934abd9f4692c3a12ea92611ceb27d693eaa6716339b9c9449a777fa793e3ac589a85453d255bc56598bbfc2a840ed46d50971566268e3cc1af8ca0aeaa82617a8b7bd23c6f5bae6777e367f9bdb936808589a4782deb8cb423c0634e531e72aae6d7142556738f7e6f6866f66e15279f5fc45fa548683374ed2544b573ebeda684b5bacc9389392d8efdfbfd273783182e7cdec17131eef625fc6c7f153bf090590855fe72cb0e9e825de8a1b37965ab)
(br 205
(br 162
(pk 8 25 0xff148a33cf98604a132c1b663f8bc2fd793f24aa1def0764d4e12eab966ff29215576baec37f3ee1d946e095cef43ec5d5c36cf9253d0605699278af724e4faa27aeb644f55d72abad6091e279650e93eaace2c1f69d362fb4d3088250695df282dbb25b5779fcd2d96d96769bb855b2bb48f2958cce3def023efb9747faf9d61b1bab648f06af1fdee2e1d2abf51de9d762cb9e39423fa958549e3bd6ed5f120bb34d9623d0a9f6473bd6cdaf38e53e4d5d756dfc7d191f554241a5f47a3215159b4132b944824faef172a8df7e08f164afdfbdc9e45d742a4e91cb716adb72a09b12a272f)
(br 158
(pk 8 27 0xfb2ac551216df247997aedeca717f64576d5ded34641953a0ebd6d35d5abe2471d795c47b74d7618ddb7e429ab8ca355f31edb0b379e95856d37bf229bdb2b36ae5b77e1a37be269559f22ccf2b65445d5abeff05935ee72ded9e55a0e3d08ede4af5f8da8f7137659c917dd9e17974a24d1d953e7ab9d827752b8ec8f068078a92ac74b31376c7bdf9f2e2cb3bf5d38fb8da4b2ade956ee9f2e24d0971a720116930b756de71469b5aba7c56ef77eafe0337bd73886d57f12777ed36ae25f17d9bae330d15b67ae1859dd57cc791eb32cffd5ecf670dd659d6888dd2f8dd8a6c597bcc00f6a1938f77e269bd175715bfbaabd063943589512ded9e5b2dc6eebac48aaa9f1dabf17)
(pk 9 36 0x12e5204c13b7b23db2f6ae43798872bbfbce27b7b1babd6426da73b0ef6c2121bf99c6e91c04bfe5d98174f3d3fe25f6025fc6f95ce56f6fb2dd8948e3b79ac4024f93ea89a3784716b08bcd6634b1237d738e9a3ac2e673790d66096ba7e0ccb3942ee3d4ffa0045d07369d90d45366f7bb8ceeb3715504a34033f246f6cf3d3b36bfa95cda63d2566d5df68dea00bd0bba812fe56388090c1271d75985c1772939bd0b13141fcf4cf9e63cd22b1bb6d6fdf658a48a8fed883b3fb94efca59ea572dd1a8337b5ceb5133ddd155456094fbe82f83db1283f7e6f6ba576ae5b90df65577d0ebdc2cce60bdd6ad8db3b10ed5c7aab9d64369ad5cd8becb67d5d8c9ae294f2ca059aff28582e225a35df9f5fa92aae23dbcefd3cb66c74c13d6bae78b5dd277cacdc46e26a8aaba7d55ae09698ac33de3f99ffc1516ce512c327d4f5cefad3e92d34283db6af365e5bb4d2c417e331e27a1833bda576b8f6ecb3f96ae6bfdbce72e2f7af)))
(br 185
(pk 9 33 0x4f9a66e8ad5a8dec13d41b12a7b48762e5a6541d5b2dcfa1bbac2e04fa6eb7b7da54565bb8914eceb2e854326faae3d5984955c42f53c9f4541b64b70e9bc965a4f4b1cff18048f27a342f53b6556bc0c9db38831723db576f6fb0bcdd62456d74ae5b96c5542760bb7a3412aafee57a9d150c7bda7bc8a7f721b8746f7f60b5d5eef3393f3c670b9e934b30a986ea55d955834ef673d378ed1bdf83b67bf89a759f4a76f339ebbc124f7707abaded9579699f6f6fb19da6fe379b9dc4d219cff9ee671afbd95464fe6b9b832b73b7182fff22ec9ae55ea4789655ff3fe151a61acdc6679f35c761dbbc568d33a8bfbd0dc7fa21923ccec1163fb9678fe7a1d555386456e1b78ce6fb487b5456e331eb35a7bf035697dbce6f374b12d8b8d8f5dfbbc2a77711bcd24ffd)
(br 175
(pk 6 24 0xb71e4798f0b8ecb759b6a6d0efdbc3aff9e1d9173d09f4125526ba82e9e67bb89e8ab44f60fe88afffe678a8b28121745af15edea7d7)
(br 172
(pk 4 11 0xd247b785bbf0d4a825f6dec767d)
(br 195
(pk 9 31 0x1ba7ba13ce53a79d833fa923716533ccfaf59b8f453f59ea7778d3ae8d374595f43d4faf6ba8b8c84ecd78ae3cdd53b4d2c5668ddedab8320275fd83a7a25865c7962a2a7374de8ad35f68604e24396bdaea762432b602d3c0cf80a37d7b7b21b57625144f5b4fca87a84ac77e9e9fe2ff11555d3e888b12c8a3a5a6f12b84a7d07377eb33ddddf8de6e09cce5b3ebfdfc527a43c5f7fb6544ba3b2d6ba0cde0d135b61929c13974b59e2f96ef76f6d7625c333cec594932b35f3628c78e8fe8ba61eebd7927c4d357f7e3679c889ba92838b28ddb2a3de269ddfe0dcf8eff8fd8365663c3a8d59f50a8fe95493fd9da62f8feff8a2def1dedb62bb8b5c690bf74ac9cf71b1e9decc770bd55c52d73a0dd47584716fbc5954e1bcf14eeb69abc4b45090a6286c3a37678b2bbdc70a778ac126d4aa488f01af85ea700d79dece53ec92a4f2d7f38f2582d0779d242aaf4a969ea971168e95eea37df8f749cfe1b668beef158157dc42a9516b3bacf9ae11ee5418ac2f6c8f45412a47ab4535eefcd35d6f115747fc9b399ef5c43a3d77511fc377a1b160d974b37ade1b69)
(pk 8 25 0x5a47abefec7a7d1aaa4284a4e2977abe9fe193eb701bc32ca950a43a9317b3fabe16abaedeefdd42a6d4af9e8da2a7c8890a042c8aed72a8d8046c41befd1e3d16d75b800dcaa5ba49cc395c5f3bf9502d1e0756ea25ab85d7dbcda9baa252ba576cdb80c161499cc7b5d2ba2aab77dc2a7a9ce23dbdab8688f27dba136924c72bedaeded1a32db51b36bf8ce4d21aaaae774fa57887a6d67ceb7db7b04a54de2c6905bfbfc6f424a8a82a4b3c3dc346b8d115fefc2dd4eff5757e0ab7969f71651a40995dbd84dd7923bf85469d6ff6aeded066f0cb89fcb4cabdd2b8d2d37d96df4866b969bcce588552f7ae842ce53ea48d2762171fd)))))))
(br 110
(br 123
(br 162
(pk 5 15 0xaa512567d974916cbc9ec5a9ee6529279eacc7ebb)
(br 180
(pk 7 22 0x1112ddfa428b29b59652fd79476372157906362b2151305a8f8030db1e0b5a3132e2a599f977c42b0fc682c767dfb07e8487667d42cf23777a6c9eb7ededeeb6a713b60975065a1f16519)
(pk 9 28 0x6e998cb15115448ff906eef8801cbf4346a6cb4e27c86cd233789c4d239514b28bef742cb265ce2b703f969edfa93958bb2ed57741f558ac34c686932b1e2a95bcc59525fb0a1657d084acded891b5101558b836b2e3603c46555aec58a12d3ea49dd7e8b0e521155b0778f9b46cb68df3f39067caac15ed47c6ca7af7e8dc362b16c90f65a9d6fd08866c2ef9ad374ec161df9c560ae2ae2251a3282d1e2c72d36446ecb67e6d43615a7b0f91e4ee836ef0fb7b3f07d8f0efdd0cff43baf0f3a2abf2772bdb2d82a5e1f1951a319865d9ff9caf7d3bc56c1194fa332ca79858dd5e31bdd626d960b2c655a327c8ef7b2da57375aba48b2f98eca77cf22aec4cf3d8d82cb3629b46876561542bec608a9a42ea4ff0ef1b1ff07242a21fb16246e3fe60ae0989bb0ce7911e5b13cf1a4bcd8bbf965a4ca4c78ac2c65e81f2bdf12d9c5442c64972bd98c6535ed4aac2a4b86776dec65559e5c481b2dcbcf2710cb6219c681b21e328521b8aade72e96c072cf62431a493eeaab96dfa427edd855e9e62cafa1e8c90f9bb310cb5245955e174f)))
(br 117
(pk 8 27 0x34c767d19ff82b4b11599c712698f9e51962176a3ffe6d608d906c1625b51d9fe3617b0f1b306ba20c37fe3215908b2a1c3af4832d8be3f445b5516ae7db48212b0156aa73d2d30755c17065daff8ecda8ec3252420d1b5a1657b8ecf7875a555d0b9a09aeb2d236190f85c59411d9ac11609c2a59dd1fd169717ba87977daaba0d82d93aeecff370b6873cff3ec6cb4fa75894fd9ef714e94b4ec09cc62d5da13fcb28366925c77f2175a4d8d79f64bc983b976259aa716525a25a370ccf3968c928ac046c7afa15d571e9f6d25a59fc41b1f2d2368ec865a367d0dccc1daafffe62c666377eb3dbd90e761e7dec66ab6ae3e5ba796246c25e0dad1bbf5295ed88b14271fb38bfc5c6245eabb9)
(br 111
(pk 8 38 0x30fefc0579bde95d37dfda5e706c1d2ca3e79c1c3e9650bc3836865cec18506e226086f8c2ca650df98b2b640536db047157554396cfa75a351119a15ee61e1783177fc763fc7656efc63198b285e49dfa785950e9446f7e61e77eba176d4761b3bf409a4b071305dc8efd74efcd5ce1b18c651657f9cd79b50ba10ec27128efe5da687c5edc7b6d549fde3315704762672177f8ec84650e9b95e1b16525852298739f33ccb2b6d07626258ca4f5a582291f0bb64873c173ec6deeb6c859e4f160effc4a8689de57a5cb3cc3a21ecf41d36e31b82706b3546d2f9213bf2590c76832d2171d8b2d396328630b8761c2b0aa5c874b9f597691f084753cefc561b37e79e341718446dc81bf7218ede7278dc6539ff1fe578227a577)
(pk 8 34 0x4336f3c64b15a46d5f80a1c9ecd3ea4816794fee73ca92facf3a2aa0515834fa6d624364d558c61a455b27cb66d20aed2043b4f7a3bc567fddbdaae5792e7aeeaa328ab8f8369f8de2613616d8a17e26889290fbed76ee20fc5fe02dec7e9741a894b346c966c8589a1b714a0106447aad2e08efd79c58dc2a7d2782ed2cf770f9f35eaae1654a3dd949e583f9755253caf930f0eeaba0d74aae0d844b65e975694393cfc05c5547419bfcb70d96d55de91f1a05a3c9555cf55e8d67836b48ab8ae4fbf3e4167a4afd775794e1eda4ad5e7d2526976af18d4e1d1655546d1237fcb497414cf3daaf820dbbf183dfc6bfdc80bbb7717))))
(br 105
(br 175
(pk 8 29 0x109eef1e7f3ff1aa5da6316ecc979369a1b7ba11ffa59e2171aae3f8153609d0e958218c36de013f84c51092c68366e1f715bc8f28cb9161dd201db04722bad1bfa1fdf68d159b412050eb3558755f770cc770da9713ea476d52a3b55ba555c946f8afd62456aa094bd391a0960a5c850acf0da55892ca182f3bcc1b1566e2afd1a36454b9dc379e3e1c781775a069f2b8f2cbdf81b6f2bea26d7b15cef74878de1b4aae77babb23c131b54aafee31bc5dc407069b5e906c0939d0a4d2efd1359fae55014f3bf5572789a77212d3f)
(br 180
(pk 9 31 0x79ebe9f55ebb790cb4ba973e8098f2a9f53c8d7d97bf74b05666bbbf0e80e1b63562a27d5598f2e8085bdac3b049e0ae23f0090f41d4bd17e619b4de9516a9f3eacc0afb2b3855eb9bf6a3e4f954de5ba1e562944824ad47e9527b5dc74c4f9d954ccf942495190ca7e268ad0a8ae2bb065b426c386755c55826289ba66f4271cb02507429bc5c25efbfd0b49e36a8a0eeb15beca80d0e406876710c7cde36ade0ad34a9650b8ee488d9f079e1eaaad1e9f60a2b12de23ecc46cf9aede1d1f4d925a7d2efc37a5635b55ae24452ea771864018748f2dd3dfa8513ddf969f8ec439bc8702e23f0cacd36594dc2e936589aaae11c6f685d202018a5a673ebf8b31f16a1abf9df6051f77e3bac55f6727d8f214d8f75c83a3c137e53cf559a37cdb2deea4c6f97e423d77625c5dfd59ee98f79c8f6f6938dfabeefcc31b46e9be151167217169b2e347748f011f7568b4f4de677ba61adc34ea874072df95144d6d5df9dc7f9f6588ff75c5f6a41f7ba5ad33f1b)
(br 190
(br 162
(pk 8 23 0x2df5d82cb4ba1404cedb2148f11ede3604aa829b1428096e223180bf22690f2ebac2699d4e5b698b50470db2c06be0baa9df892437363ad37df8eef72da4aed0a08e9357dc514ceded2aaae9b3ca7e015eac53ca928518d9641ed8bb8ade6dbbaaba6d2e3f77e2d5e8056f338238a62aabb2fa46f7b60d0177ee93ebf95f0afb6d13954901df2d50b777cb513740227761d96f4fe38f5b4ae6ea146dd26f5a4a94971ec3fcb478f2d392a179b3e80ee274d4b9f)
(pk 8 26 0x71075c3809d2fe19091f90265b1cae93316f76f721c97e2afaab91edb62385cee5a76711dba4e98755723d1b4e2abf96b5dbd08f47f8a67d31e84734df43e3bfe255450169fba09bc72cf94221bf6b5154b5da9c76446bf91ec31a7c434e25b82588858d77e2699d15a6014698ff75b26f1f1f2d569814cef74b5b6c101ddd25710d2bbf91e4dd0cb69abbdd5b34d54da8d5b93e4536bbf6f7c404f4b4dfae3604719ebabe958a2d54e5d60a5c07011ecf8347bb3f1a0eb5d82974f8c843c45bdd549dd263c0706a7ca51e451b11e7e2346cd890aeb41d9c8a7ac112cda5ddb21d08ce8a854a87da67b87e6dd20279789553e19bac321b029bdaeb5960ccc3eabe54ba9c361f698fc3369ebb2dd3df965))
(pk 9 32 0x7f29dbcf40452d379e4341b8d45553e378fe6f294d8b8ff5465efe91d663329719f23c9fe93cee30e557727817e3f6c4306f7f174bf2ddf23bfb348e53754483476320bb6e343a5fdbda355aa890c9dd3fa68330632dba3ff1e8d1fde93c3283aae438ec4738669c333f4237a28dc053eaaeb19edea2aa75be824a72145cda3f194329f3d2abbf1f9e57148ec48652eaaf06cb6ae95c37b91c5d2ed92d865aba57625c6282f44179e5f2e312a2efa0bcd82e84ff6907674fdbf824867d7ea9f4c196d91e6111d9bb442f53a145fa3563144d17a37718059c9f3b40ad34189a710dc37e2a7c475d9477439c7e1febd51e9562a92ab6ca78aeb0ab9fd7170fccfb20c8fe7c988fe7aa43d37b610a9cdddb2dc6643dc6b3520cbd2acf85c0a01670ff65dc9fcd38f7e456f20cff691b))))
(br 196
(pk 8 24 0x3cffb6d366c45f15aec4d21198138dbf49e7715f9a07ffc2c4b287c870fd795eeb671d6841383e15c3ead55abd8904e77848b47edf83f3e0fe6a5335b10de671f835a644c7c6c6704ecbc1d669da55fc0fff9086c2a3cf16ac12ef49a7dd2e2ab961fdca7ff487128edfcde0e74a8cc58cf834fafd77dd9fbbda69b0eb8f20565b86aa7f98cfa2ca44d821f4fb8bf4fe321632ca9f66a512bb9b11d8bfaab89afd5da7d10ff3c69)
(br 100
(br 175
(pk 8 28 0x3e569ca038dbd895e11cda47b055f539b1069d6bb7e85d6687efc09cdec95c66365b16e1c85fb748f9b10cdd6439d824376f6fe3a5ff3c2dc38b8ab7bbfa1085feec4ac1fd8a008256eb87fcf43827b28fe7c55512f7b95dfc663f2d62658ea8ed1aaf0b96e36679ffbf07c741b1ca3a945b958241b07dcaaf7d8ac94128d2ca1d9feec43bde2a10764a25e91c569b8aaf1f963fa6c89a0ea5217e9835e57add76f22bfcff2cafd6785e0babeff930fcd8b5cb7608d9fe3a45e92be37898258d573bf06d2835fa931fb8bb9541b06f7b2c5448b1096ae338a77db007bf5789aa74f)
(br 180
(pk 9 26 0x1abb7b59855365bb8974b4ee269baefc898250e669d65a0559a5d1a173f5bd76010fd386183f9b151bfe0487cba4d2341f6f9f0ef887a32090fb4d46bdd3ff573faf0bb3e2defd961d599dd3c83f79153e6e710f95eba6c7507fe4519289e8474923d5e1b5bb45f6f4dad2cf347972c8783a2f22aad46a80957881f2dc5972aae8b7efc0eeb8c3c15df875b78ccdc8325a5d9a626ba3f65b8c683e8d70db20247a4e332dd9a5d4b8fdc67c9f4f1df8c82556b33d2d8bda8b2fbcb286675abed5deeacc37c3b7b7bab604f491e9316cb8b72b168a85b3b1746808324d1ebb93c4f9f22f1426d43a56d2e3b198e84bdd314f5964f135c45b3e85eebf8b66b9060162f1f6334c74b536bb6f07c898275eb413395362fa0ebb3fc29b4f3e59176ae22d3f9b582efcf4eceffbc3fb7cf853c565bbf2d1beacf5074bb3489875c6da89bae8515aec5aa7d6ef747efb1b)
(pk 9 29 0x38acd2f3e8511feeef15a54f97f7485dae0929ed20543896108dc2f0ab3538ccf3ad27e0badd5e37b6ba1551585c6e5b8d2e2762aa13e6bfdcdee1c74da4692dc76f7438486ee261b861559ba50e7aeb3a6abc501295608c8ac2ed7713f8aba1c2ad3e30f4773ee957975696dff8daabc8536f75578a1a5571d86ceb77a341217b8c6eff1d29c6e7f4a8251ab485deeef0bdd2e30fffc9a27cfe763f43b04eb77fe92e7a9e3ce7ed3748240a0d7ba1c2a4f7fbb8e284ee9b779fdb64fcf06cefdf83a7ac106b8645a23de91efc94e323b1e13b9c5f60b3ca5ead5fcfb4d85cddb63f21c7ff9aa3fb044d53a0df633d31fe344543fa7d89bfe3cb5e0c99e197f33fed69304b4e78ee0db63f22b94d2d6e41c69f75ed338faa363ac2e5a69c243ceab972d366a5e32aabf4c3c6da2c4e280ed9228a91e60bd7faaba342f9f6f)))
(br 201
(pk 0 0 0x0)
(br 75
(pk 7 30 0x1567fa88db376d45658b863639a36bb4989a1706d6b92ec26b92d3d1ba18a4f378624b2b7b381da3d2fd2543e170db6a72ef4a8889e76339941fc119de9d2055687717e83688c13389a3b21ecb7786e8834f486ed0adb66d7ad29228a1aae1cad3d4933a1db6cd7e8dd697767bbf)
(br 117
(pk 8 37 0xd9f2fe07f042cb0e7f06ff8742ca1b794553743cd85dfa0fe7817aa1b74bf59e7592a4d0acc26b6c2f4ba1cfc3f60d571c9b5cdf62a704e194f5b8f749844eb1958279d9c6919c9a796bcde7fae84a6fab761d12c989458fd96c690cb5c667e2b6d8e66c1d4dbce2899b3d0cb5eedf2934249c79c8742dab12e29315b043a7211d28d27f3e85ff41b210d02fa512bac654ffd86c560d4d965a20f3bd3ad299d9abb0791654f86cfe0da3e601dcbbfd5e2b31d67e3961db14bf0ec257d5cef761df2fc3c2a3f0bd55d360ea13f86c1adb5a16295ae09d5e165673620be1f6ba51712dd9fc2569)
(pk 9 38 0x54bb1e085ebdfa421b2d6d50ede1d01fc68242e6d3d3a52a32cec4ce51ca775e2bd9d6b5c671f55aab93e091d96b5c2a9eb79c4be5c1f1dfd92f54922fa5622a71fb4db5718ac327d59b38273feec11c83bac7fb39d7d2cd55c39fc3a3d0550eb49e849f21659ebec3a7ffd1d2ce92aa7d9d875827f21269af3604efb0fa22af2dd55967a07ebe1c841d70e1f30d9d6bfc3acd2ca1d8f51a84b5de7f7ebb86c46ff91a2a618c6b19dc11c2effd50c3c4c75b2578245c87e92a876ad3e011679303ec30ce09669723425aebb60875b45aafaf9b20ec3bd0978ecd95b62456338f858bac2408eb4f53e7e0ecd92e770ea6d073dfd21dfe2d17236cc5af48df38969f427487c0e0e118d7f2342a36de0665a7f6f8d022e191eaf9670e7d7f8ed01d56af74bf485264f710155755135ca55a68847d5efc57b79dd4e1adb)))))))))))
(br 101
(br 165
(br 139
(br 121
(pk 7 26 0xdb18dfecf0536db42e1f4294d5f7105434e99f1fdc41b1a748063ba94029f484501f4a7d241285714f12a2399fee25c4cc4e1c8dd911a6357c3e494a9f23caec075da7105fdd748cc02b745b22ce21f5ce3370da5beb0ab2d063142bddb66b7cad93d69bbc6c6d0b0bdc5fe6e37d45abb3cb6f77e8cdf2b4abe4f0dec8583f1a873f)
(br 111
(pk 8 23 0x8715e93930d487c1ac3c61ff2430dc62871482bbc86ba39fac873dc5b61ea45dafbeb46a98e90aa912d5f03ce4d9f914bd44452d7a9a749573e46e87026f81e87749f43e4a022aefadfe43391ba2385d3dd0ee91530d487cc7beb03d551af91d066ba7e012e83ae5df4429157490769226facfa1f00f781e4339cf00ad21f329a8d74975b24a3f0092d5757c582c0fcb10deecf3bd9e3aaae83844dda391b33f6c1daacb1b85f5)
(br 104
(pk 4 8 0x1bd96b02bfc2e4f06f8f5)
(br 151
(pk 6 33 0xd93f0eb4d89a64040ab181ea2526e8ca7f4a5d158c4fa157b9ee9e12cf4a4650ea4b4ea9d63ff15a42edb14c3b3c6ea739)
(pk 9 36 0x11a32c6debb252319faaba89c87bbe03998f61c14de223dfc162b31e6d2ca9dc4178ff6942fc4f7c408abd8758b67934167ba2f25e368a681364abb4c2a71028371e6e81153e7aecc3c0757ceb4bc630eaac030e539c40b7d745d750799fc338bac690ecfd93aa938a521ce39e0455f88a6458d742f03c0704b7da69918c4b293699fd44bca5ee4955f6cfb9df442ced87d440723c6631aad0e097b867be990225d3fb868679c66f5ac8df946b3fbdd8994bab8b66a85a49acf18cf7678da35446fd5fa7f2efc94555cb2259ab935de151d754e5c4143965a9f6d55dd5f2b65553ca217abedf0112f5ce758a2397f414c3fbda5a1c2d0a1f2aeb3c83feaedeab2a147a2f37dd602a78c46ea481b7da6093ad5f4c7b62661aac84c839fec68720e3e47a1469b7d6925511749a857a479d60977b3def24071bb6b2c6582d573e53f058a6805c9636f9060a1f2531851db092513e4d383337c2506bb69eda883dc7a44f03df5bf525de830a94b880ad28d0621f12adcfb25fae207aed55d47a45525fb925dfd4d9cb1b9d458efe9a79f)))))
(br 123
(pk 9 32 0x3ca43ffcff8acd5530f3fdbe86225c30da0cff338a61e55b0d240f5104d8c8f57d898b6f74ea66832abf94c5f1fc679a71f24cdef0499a331b57c1b07fc8ff6d7cad970c769e502bdd30f51d701c7b90d5e61e9217aa09188beff255a7da8d2ac03fba3166aaba7808b5c5f048022505ab30f3cfed38f4f13c890a9e7eaef4342fd697a1ea1aab808fcad0f7e7f4463729c59ee986e28aaf40607855f2bbd54f5899f3ed1193d9c29550af531ea77b415e2d72d33a17e04487929ff1556b4e58194cb025b4c6bc53159f4cf2409fe5336226fdcef47d56a57ad989a7832c9ef04a02ce72bdd8f612b68157681c45f242625df57866d89f5697a4793e0e6b87cfe52335a4ad4b63688757de7d10f66a223141daf96049f5971aa5e042552b40781ccd2d2d2b737237881505770c05636dd9df292bb66909aac3e5237a751248b0292fa1e169912c2f838c455c56433e8254bd76f958cad43e5b0ab8abd45f2c5557e9)
(br 105
(pk 2 2 0x3955745)
(br 179
(pk 9 29 0x522d022eb0e1f2ebf56927b5cfe1682f483721ad6b85f0a759274815879b2dae233ba4a5072d7e8ed2ea22cd5dbad12d3ed1d614089b5ed0bdb231a4ac6bb2eb89f5d243268cfee33919edcf03b528e83a46a2db022e945f9e54967abda6f7717ea222aeb1aab91d2cf4e0dbe230f3b43b7a9bead433b191aadc88e75d83b112e9eee68d25db34a4122f8ca044fe721df906687ea0911b6c5f3fc180448e89761d292dc1a8304a34fedb268335d297a3648c7694aadd59abb419750e7a7596ef7445b4269fc37ed2bded6719c537f6dcfa8389b6907de721968113acbe839ba5a1d57dee95dd6b6903fd76e5a43d9c6060fadb2f21307d49ee75e275998c47ea5b3ebe51115708f64e252d5f01dc3f099690fbd3edb70d91ee19ba81b68da2d02fe7579cdaa63956fcdae2b4b348f01e1ceab1b0f38b38b49a4feafdb1fc7f34b4d65e5b6f6db8113adeeaf21bec37edcf6b)
(br 95
(pk 6 16 0x3f7495e06d38fcd6ce2bdb629f3fef74228bdd4f50c947f55c2f17bfbf5b5d29233017e57f896abb5c9ee48ae9a5e3592ccd06986d355a7670eaab85e7a26bf4466b12d0f2d)
(br 187
(pk 8 28 0xcf07c1aaa14d6746aac5dfcaafa85c634901e1c18d4bc5d9a1f6c83e3603e782e98e797c87d30ed52f672180f0933cbafe494a19fe6a8fe1f720be64cf297fc8ed4ae29875c3cba33eedb717cb261e29b92192b7f5738b3c76f84c87ff0486941d6948e5b6d8ed7fb7dc3f694bc2feb15ac0d1f2ff41836ac51ba340fd733d3c0bcafa34a61b7d986727f22ac63ecdcf048ba86d6461e11550bffd739e51da07b6c070d8dd56922327974140d07dc94be556afb651aff15652ff915b7d55a6432514c862b258706b5a64a5eaf68d6cf5429d50edb18d76b8f6cc96593c0a43c9a6c9ff14467ee9)
(br 83
(pk 8 25 0x7e7f8fdc59cd63ddafdaaf1ac9a2d87c3ae2336792b907f4a3b412f6a140a4bc4d1fabc8c05fdc666797c724d658ddbb06ebc978b492faa4f1bbfc7fd44b74843f3dad5f6c96df651da870eba497aa90e5d57db47e33dacdaaa368eae1ee1a17f560b2e5f24bd5e5b6b99c768963f0e8694c21e5d1da57b6ca155e328fc97f502b2c631bc50dd140f7bacf1f9ea4bfd96b4bb7119fe5eee91f824e55e55236699714df439fc3e57a9048cca66683f5e23159fcce53c4e267d78d83eb4887ed99cf4b4fa3329a97948a86df92d9c89656aafaa0f8be17c5c7b8fd794cdf721987c6c438bda426b3e4f56b0fb9e1f1135b21b6e18e9a6def9fc7f2fabd54a6093da9e65ad22998b4fc889bba41d7355ee7)
(pk 9 36 0x34c5f3f9f4651ba0e2ac5727a31bab2d0692af5d8c5fa4f67ba40ea1df8799eab7265a543d06cd1fe947d5faae17f6c6e21db6a824360285703105ff1b911db6afbdd25c50175c5578bf2a34551f04fc8878a6956978ab16bdee21dafb27e4f492d24d03c02e2661a2a0e0d2d2726ef9658f09a91898aa1e038c3269fd5f7b555b7fe014759a83b2c6ea63f015e8cd18a1e72ab24051b9e8a6887d780a0886fb0c1af752488ecb31391f8944dff0d80a6eaa0f1fe0a7af6abef09d2f7bad00eaacc4ad576a0d116268380e0a21e6e3faae5327be54bc4d4946abcf7a4db03a878e455761e3a6208e09cad4cf74824b72d06659babdf87c5074534072be36532abfb5a61bd2f7e83a5aea83abd963faab181ef74931c28df0755f8a58e4abd1ae5d23f23115b4619f94dc429a88bdacf52f497bbe5d2ce6b))))))))
(br 160
(br 162
(br 95
(pk 6 20 0x34cfa33c97b47eb9db6589ed7a64595c37cae33b849ac9f4980ebb5bc2cfd8a188b6eb5a27a7c9fe3cd37d55b737b8d154efe2924a3d5e5b0bd2603855c49eea4d557)
(pk 9 31 0xeeee759ba0bdf7c1d966b7530f65e2cab55e8a2681e7d1dd4e6e9216278fd15321185e7749b2c7e039f5688ff685d7cefc460399c0f34bd2e8517c0f0b165251ba4f18eef688ce35a16269dfbfa29dfa1dac92b28785b5ae2f6b6c92ce6b624ef7f0b4513da1ea8295bdeee36fbdf60622e6dd8954e6b7eabdf28b2b8d2e5b3baedbc38d0885d7df22b2c9c6ba6c4df26ba74c231be2d61fde17f7e7b59d144d1adfc77eebde92d3118fc9e67717721c1e1677dd9deaf33a2cb8b40ade4577e687749926cfdefd16d7d9a8a26be5763599deef94ba2b0cde30f4f8f1d6933bb8b2f451d6de268142fe53a5b68a6f27b1afe4df7f6d0ae57ddecd71a5c5951554ef6b0b2d0904d37ae9fc15a91ff4a645b8fd3dabfb70b6a5c66703c5f5d85e971345ae182526676b3a5b6fe17da6de49a79d27cbe5ef10ea5682526ee194fadf15b34b5ed3381ee392f46f0eb0977bdaf730f6ddd5155eb525a6164faae2c8147484a91dacb4c932b67f550de2895692e0733858c3e22d817a813ed024076f9f))
(br 159
(pk 9 20 0xe4db933590e2cbde5b6faed2e2c5bfc6aae1db7dbcdf57c9a671648d33a8aabbe96217c8d934adf21cd7de74ae8b659257b4cef3b88b2a0ebbe3d319d26e9134e59a974f10f43c99d66b41f8dd2cd01eb576349bc2f90c94b13b111b1234b7d260a5574f0bc8797135e9b71dd380f1d9d2fa6c4ce1e2ff1be476cf8433378d65a691e21e243b25e95382a1390eb1118fa189f78d4ec492827369d6d3df10fbfde1db6f889f18a1ba53c6fa53e5368b3beb9cb29c74b3bcec6d876714ed317b35a1d1a32adc9a71bdc7616507c1c91b4a40719c627a3b4fadb38d739eb79ae1c9324dbcd62345029777ce946cf8db6710fa6890e6927da69e19d3fda338be3116569965be33f19b15bf0474990c1e17b7cbda37c38de13bbf02aaa2d57053de62c4a4d0a2fa29d89c976e6b2ded2141e235a2ede8c51a4d09)
(br 153
(pk 7 19 0x9509a29b9469c46f746b8cce55a34596c050bea53a0c9501aed41dd52602d16ca792e7ab20b64afe51df72e37b8ff1a1919a1d9ede7799bd49e3f6da2a1d9e26875df9cb7eeca33244a0db2259451b2e875dbe5df8ebf25946cf9d45a0e53f4976a1d9c3eb7dcb79d483a7cf0a5a0e9fcb773e472de17d072135da89d6f5c54e168acdd31773fed)
(br 141
(pk 8 27 0x1b71a1be9ccd5f0b1196b7c94b1adb8f4b85e7b6a80e9305716edb882ad6feea1196bde349e87723acdfa619f9bf2aad35bf1943a8196eab6f96c2fa534fdcb46c37abedf7236c686d73a0ecd313346b2daee9d74bb43b2c9e121ce9d12ec66f402d3a5cba8d7ca53e785e1b41b35967a29eee14dc0b61ceb4a4f3364de8ec689c76e43dce49aea3493f713f3c8d1789f4f246f6fb4cda3b19ba556371b4257637a65b2e3542cd6391ba646263c12fad5569561c6d439fb2c1bea2ca34124f65bd77)
(br 174
(pk 8 28 0xb9c9f2d118156a8a7d56f6b6ea9eece5dbd293ef3bd8f0ed0e95146b08db7de3fa72c43b590ab6ebf8cdb62d873b99c7fbe35367cefbb4f0db3ef75f2b35068749b8f2d37219df9ddc8da39872555219c7bf99c66f95bc774535e993fc645157bf3e5acd2c4e9254f2c9174ce372392f683659651bedb43859ba9deea212a22b7bdc67a2d43e58b5b67faa724396c51c706aa8ba66da7d57)
(pk 9 36 0x1113bbdd49aad2e7620ef7b7d56e2ea43198fddc9e696876f2167ad63234274b8ec5b32e47307076290e1927ba8e48e9c5bc62e9de7916fb477b9aa671c3ef71a345b19fbbce239d6304ecb08e6526676b13cff3e7b9eee50a75a7d4f55c4382aaba28b19c3f773bdacbb788eceb457b8ef4e396ab8581f0639503bb0eb7bf79654e4f2ca4f854abdf16a3c9e07aaa1cb16ae6f2ad1aaadedc78543b55ce50a77955dc7ad39624aaeee53c9998dece37e0df4a78a557e33724caf976bddf0ce65d28d163c5893a5eeb23ba7a891a40e0ded2d3ac76ba471f1e71fd2aaeb23adf4dfef37cf8b7172424fbdf20a0cf5557b45ec5f0b16b93681e1fd3de5e20eb42a618bcea19a2ab1fe29de595769753b89b647ba8dbcf36dfcebde0ccf593327c43ebfbbc54970382af324629f6d64cf5d9c7ac68db3387053526f43faedcf49bbff68ff0ae321c692c948a5fc0f0bd68ff97b593ca71de86666d06c2faa80583bd11cb8cdfc339222bfbda4f3b05415f3ad14459e3e0fc665bdd16198dae3cbe4b0ee909bd718b29c7d388c9e16a2255383fa67f344a771dc6d550702975452555dc6557161d8c9a4bcee941d3277553937a1e258a557ef5cea7d3))))))
(br 120
(br 162
(pk 8 31 0x4510f2d174566b4c34122b11feed603e4ca703dbc53c62d37169652bf21e6fb18f76b3186b52baa204aeebe3fd261a37698254525f2ce23dee3a196a8de467a3bd6be555c84501824c3539bc32d799de76596555767bdf852decb339ebbd55154e94aae3bdc7263766928254bcba9257f3fbf11233d119ffd7631aaa78bbf727b04aacf836a26d3393cafc9161eefb9e054cbf4efd9eb544efd9ebb2ed175117ebcf9aae19fdefa95cdadf158d6f4940bfe24f7e9e3daa36918aff3e2a7ce317d4e30bb64ccaaaeff4a9e847be964eb7ba97a9dfee36686cb6bc468a23ca4baffdbe78adbe090bdb)
(br 158
(pk 8 29 0x29c7606f7e9b122cae36785d15323141dc66eb5996feefc76196f8ac954554f9d3118144bcd1df8bad169fdfe5b11b5ddee42c4aefc4df71c84d42b8c5f0bdeedacb38c0d67efd760bb5d6c77e2ff60b8374b129c8359ae2bbef0d635b5cd5faa1eb87a3446db3d592d779132c4b79e5d99e2e5b6fbbcd2193bff9af0fed74afb5d8ac76b9c5baf4998f0b91ecf6f1bcdcf396cb76bbe4feef9f)
(br 190
(pk 5 22 0x1659f450965aabbbcb6728d22fb7dd5df858ec2e3ac1cdffa04bf5c8d64d24eda34327f)
(br 180
(pk 7 23 0x5789aff11a4dc6aaef71cc505e7cb65524e4afcd5579da64fc9bf4ff8a71e2e5b24d57258d33b193f4dc432ca37ebd243253848534e19654f92635543a7cb56d34985dbc6bef1fa2e818b5feaae2e35382ba7c55e2ce7a1970ebc72594126f2242496c873e0925924b2897a9d96ef1353c0b69e09677e88cb16aecd491e9bcb141ca75be3393356d7a0c5946fdf9244d167f)
(pk 9 27 0xf71cbfbeb42ba8143b926dc453b41bf8d27a92d7cd38ff8fede0ef353f3dbe37a7d1596e32dbeff554db9f5769de56a11b93b65b577192feab8def7c9e862df34e31dad1c9bffc5f2be3e93c76e37b94be4d4e2e4336fde2fe79be2f8966f6799420cdbbfd1a83bb555c67df173eb8c5f5921b579536e72cb7c96e957790c3bcffb08ab712f6ef941aab349ecb2b54a95fcf386f47d0103c1e565f7ae0063b41edf3df589a9e0227ef82fc6d34448bed5d65f6ef37be486d7348758c4e4c03558ece5fa2e6f1dad5d15f6d754b46be5eeb75e1925f944ed55f6aae328bef93937dad14de77935fe2c8c858ff93f72bf5cffcd09b4e7fd33bf379caa96aab86465678defe6e3929c538b9355e16f771bf40a4f1be7aaa8bbdff762ca37a28a27afbd71be34465ad2db6ab550114f32c9a194bb53cbe1cdd96545af32dbe32aae7f09)))))
(br 175
(br 95
(pk 7 23 0x1fa951652dbaa288bd2268162cb934c577fe539184d17caa4c7fcaf109bf2847df92ee23fe308c976d25cfcec526178375c8bb6eb5e2bffdc68d06b7b2b5756d859bc8b9a3677e57a2bfc2a17490b01b9cec495930dbaad09a7586dfbde2bfbf0b7fa79defef743fc536b58bb5ee8d8fdd526bb7487c9ee2d37d89afd77557)
(br 110
(pk 7 30 0x36e04ed0aa75da067fbe9d6fb3bf358be7b8c8f21e68770e58887be25d279e992d90c8c9e16f719b4c2ca6e257fc93b81fcf26836ffef02cc28f8c54e6c405b675b121650f17cf7ba872d9761b0bf79633f0ed2324fdc02430bc507df4174b8d6b71a71a5d2aa88d6b5daaa288c8de24d25c09d0b637191e1503db63f18c62d946bbc0aa5e17aed57fc9f5efd)
(br 112
(pk 5 19 0x579686d259e7fb0f556241fcd2bfbc0f31e57eb8afff1bb3c9afadfa4f04abe8d)
(br 102
(pk 5 22 0xb16baec0aabaf3b89a8719847d2971baab80a4bfcde2ca37b3ff4efd6976124f)
(pk 9 37 0x15ec4d7ca648b5e0aebb5a6358680eaa04ad7150f7fa92295faf5a2bdac3cad7c5f20bd68d80bd6bdd49c40aadff4bccd11226d8c6367a95d90c5f19874467f3895f146c57ebdfe1d0abeb21fd8b21a55fc98780f2e16d7a1dc33f875559e97715dbffbc26916bccf4cff80f262bd484dcf05021f56f773d63218746302a4cab498bffeab146794b7cb7146df2da0ebfeab8231d9caab70d630e9ad2e95c5dc668d99f5e8736aac87f7e16d7d55fa4451b372c65394f5ea452da6025a7d198345a2f42ba5de66d572bc8cb28155a0518d568774b652e775577f89a93078dec8607a1cb5c7e6aaa558977bedeed33bdff5e80c1b3fef8ff13423dfaf6245f7ba0ae79fc5c8b70f2bdf43b3716520667b62edff165922d3bbbf7bb4c771b1677896bc0a6d09b146e4317cb27f090ec0d29afac61d1881e33749176d25dffe9259eaf77e9e017f4560792a491ef716521c3b2bd28dc0a579362a17e1b0b446942f5cfe69fe897870b4cbe4fee1d7c55ac9fd5f06d5f3fa56c8f843c5dae2b3f8dc59466921f55a65f2f752f0d8a821f5ecf8a5afd19815b7d20552bba912858487ea1f561b936f)))))
(br 180
(br 95
(pk 9 30 0x5fdf6b9bc4d1753986590c9fcd61f1bf4cef499f09bfe7ef1e77ca9ff150185b858bb7b2d4977e7afdcd127fccce97d2acf5dfbfd3c3faae04e2e97b69a9cb42f198beefcb6aaeff0da2bbcb2955d3e123bbad25c6995382eefdf896bb4d6aabb2789f3e677e89a09011973a628ee8f155b42ae9203ded267d6f09e8f1670d8609bde17a5d4ef9461fe96526165aaaea96137a514fc522937c57a408b86aae619f55f77480f885bdfd6d29e026f57ca5c5bd8fc8f41d76f38c3a74b96e81ba8ce434cf788f5a759f3bfed1a4b94e5f3d71a3432468f91bf28b786338124d3da6165ef386ef0fa189a1277825f43de3aae4ba7ddf9ee6954098ae941d2e153ebfc4d2dbe577eef3d66b8ba8fdfb5636a5c2379459019f0284a680c69dfbe824e355c9f5a4ab8ffd13c47ae21f7b4c4d922c88912d5f553d290be9e279d89a028aea5aff55717af025147e03aadd43215713f85bfd9a337e93fdd)
(br 110
(pk 8 37 0x41c910d5688aa9ec923de7ff358c4eb1d82741a9f350a775d876f71b0b77e492306cbe16c94f27ac48befb46aeceb11a7d06e22cbde2696cff12f4cfadfe9e49331e93c2d24fc12f71cf89626bec46830b77e6e0ff4c2d2ebb41c663743a9d55e28647717ff4171f4b63b16f4c5f59096978538f991ad0d54f5de3f27eab92ea792efc974f918a47e9e7f828313ea28caf70bd2ea7592694eef4fa28147ff61dfb0c5c4d2188d96b446b590d16eebc269dffe937181e22b0d06930d92fde43ad6b27b3577fbe8d6ee11247b8ceb778e8b3322d02b8a66abbf1f48c36c3bd1753c16d96cd6aeb32f3e6f962f70df7b27d6cb49ec654183a6b4ff18091e4f187764bc5a2c478b647b0dde4f3cf0eaae7f69)
(br 173
(pk 6 17 0x1dc856f77ba5c59aaf365ad55dffc7aa9ad0e7f9fc5cab690e9f5ee82506fd1bc51654699cfd93)
(br 112
(pk 6 18 0x1496537fbc5d0921efd0c926bcb63ffce977ea4c1e43cf5d25d3bb2c2d154beb0222977bfdb6d263d5f0a6d236f751a4f)
(br 121
(pk 3 3 0x2effa926f)
(br 106
(pk 5 22 0x4f680c2a590b3f7dd46824fb3eab18c5246cb12c92088f49a8777eff7d69355)
(br 90
(pk 6 26 0xd7b4caaac5f3e85cb77e86cffaf12dee8cd24524d01cdacb3fc0b0e930cfbd55cee0befdd28d)
(pk 9 37 0x378bb71da59a17e48dc66d73fa0de738755cbbff5d55720fbc630e9067f719bddd769deb6749dacd0b809e9af0bc77379066e3b42f71c28377943a77ff015a17637857a177fa6405965d0bc83ef2682a04b78759a5d4a9c75e6180a3c57f496c2eaae7f01ab334bbee3fd5ecd0bdeeb459496a700a159f23ddecb66b64b4bb547ad6049af24ec5a5e8b46e92eed2db22f8b29b555cd6aacb0bd566f53f7e55cb93eab16f75481d9d6268baec176f30d2e16a48f65bdd01cda331b08f3d23d6f31eff4caa838f641d86779573f9089dd542d498f7fad5586c2a7daf924eeafa5d971a3d4f96c4d659fdee91e3185e1d77a9d26efc0f469dff41f2a1e02a667dbcf55f77bbf4b8582d754933fa290263d1a7d7ba460147bde5a4540523dc30a98f0098ed0a6d57719696b2032ae4f642d7812594029ea9179f5eeb2d6aad39c0880a35faa73681e5782b697bbf4fa078114c97429a2ca8d157556f4ba4e1c6b9d21884a07692bc5ce97fbef341d5a7f189e682554ec4761d4296829ae66ffad21636a42f498a7f4665394edbda4fadf7baab2d1d85e937e9bc5))))))))
(br 185
(br 174
(pk 6 32 0x1c75e2fad2a5c36bcfa5d448f0143b4d4e1d35bdd1a37ed835547e27cb2aa887d79ac5f8a718b85f57a78627acb41ae70b8d7de2b5546b4c9a13d499bbf0cd9c1d6a69cdcee7f)
(pk 9 42 0x2287ebc0978085fa92e06d76eaeb9c5f77a9d0626a29deba3bd0f13d4ead90d1fcf04bdb7078c4fa02ff5ce12f2ed3b12e3d06ef1f228bbdd2b9eafaaf10ede30a73f6c311870a1673430ca4077b1f3bc2dff996363e5d20c2736fcb123efb83b7fcb25666bff7c17d5e3f1466a2f9c5fa887ac625b5c2ef7017f9e81170dc434ff0b903cfdb71da42e9df5f9ef7625c62b8d1eeea2ff621e0effdc7bc26a5e0f2762fb0bae77ba35f3d569d30ed15fcd3996b7e83fcf50704eaf6ddc4362fb1359b4bf5de32ed2d5d56f751bee0137da0c87d4773e04d0c69d89b6507419621fea99cf028befd4f9987bd466d32ca0beef53cff48297b6919b4d9e9e3d0bb126cfebb88acfaf09aee7e27cd65ba66d21f698ccb4f48eceef748744b4a8945dc5907553777e6720d145609d55be856da896457a1e1bd34f90c7f8157ca97fabfbd9b4c3b48be3f2d21adf36f563e7d4682ff6539d82d9e044ba8546beb7df19f66e1350a6ea0c76e369b3dfd8913eaf53ee777e9fa1b336f))
(pk 8 37 0x38f69bbcdd3d6d9f506d7748fc46efd152aa73fdaba4c8f4f80ff88ddfb6e3fcd7b8478752ffe851fbbf3ad3fde2cb69620b2ffada54cee96b8b6759f52ad5d892c81ecde300d7c7fc94aba4cef7778be3e36b2f5577eaf88cce52d70ff135c05d60c1f7a750fd120f4ed223c2ca05968d71b4c245925f7cb148e1f4aedbba506d704a14ee6f2d99c62d3bb404a88543ee2838beff7796533043e9b694f2efc2c67d4b12d99dae8d41825a62e335c62ca75a7927c2396277ead36ae83a0c9777edbb574197cced72199666f94b6d2dee8d8876b55419ddd23f11969d6bb5bdb8f2da54fac48876ae17cc52bb8f6dcf50a0474c88da68be1fef5da5b1af4c8743c479f9abbe85f557dd3692499969a26f0b8249a4f9dc3d77e8b694ff54ca34dffa02a37a7f63ad0a1b7f)))))))
(br 157
(br 162
(br 151
(br 169
(pk 8 37 0x36bd26fcd835d4eb41cba1d4cb2cad59a4478f37c13be50766b2f15c0f27cc58922be8be9518cda8e7be95c13864facb12d8917d2af95b93fc42ddf4d8238bf0e39a7cec4369b3ed650b7cc4bc73e3f3c5a650ca1ff9f7936ea6d17c656fbbd76b34ba99450eb8dce1fb3dc5961d2ea659a79cd8bc8712f4dbbea8f5159627d0fd7cc3ac4c7b54f3e3c7d32bbe14295a4f7555068b77a02f92eb3d117116f32dbaae7c8fab7da428eb39cfb78f6a6e7dbf7633c7e6f554fad67)
(pk 9 29 0x1d978a5a5973550115ba5b54af449ca0d7b8e776dec52de0c5b7748096629bcf536aa5a17a5338ce7a65902643b3aedcd8ae5b834046788aed554cb6c5bd473970ad597dc1fcf57f79e673778efcf18ad22f4aa93659672dd07515d8acdef77d0fa5f0a4041a315d85ee79e1ff799c9e3a8fd7bddb7c4aaea9926dcfda1d3069955155cdbc7deeaf4d9d73c0f1cf2c8b4439dce624cdd9ba8393db6f68e6cf4e3d5db7b25e2808fd55362c9cdf4cf3e0c5def71f4dacd3e5bbdadf3ef1897eaf712a1cea7ef78a79ed9efde2db9c05178a5d78834972561de94f54f707b3c9e33eabfb5760ffa91e5bb15c2aaf80e024f2efddb72d4aaa9e896f6cf8c32ee7dde6ebe7a73402b074ecf17c1af71f5d906aa9faf2dd03624ea9f7d362056fbb2aa3f27a06c4db6758a9f9b1cfda4ff18ca557df85))
(br 143
(pk 8 33 0x16b9a6da63771e3291e3f59bbcda078ad1142aec77a7c3ae6baf7668253657d8615418df83f3efad2b4d966d4c8095ce7d2d7cb2cc5f5be50bcd8a060bf6e998a4f0fecc5207e9068cbe9020c47f3c33d749fd76c4b542977ae7679b533d2af8c6cb5d93d66abdf843c5e96d83554dacf6f33dd78852de9b2d6f9f46e47b6cf375a1d9e5dc0c5d73550127d3ccfcd2127c25d458f7afa98aaef5aeffda2539babda99454198785a1437bb27bcd3e222e7de0969bd51)
(br 123
(pk 8 27 0x9b0b2c81ee1accf4fd5f8ac59526d7114a3d270a80813ee4b8fcc304e313ca259f7a8130a9b186ea57a50de6936af90ba8b3bd9c4dd98247f8c18b9aecb9dc604d9be504ef409258120f3e5993bd73a999c732d01230b77f6e7d0a56d36729f5738f8a629be9b5d94cfa4a5adba0e5b21165d9cf57129ccb5f2a147bb777e6f48db9f4a6975d91e0b3d0911f4b7812f737fb426eec9458159fd387f36e925c59147ea39a2ca6c625b0c85576db8fd552a8a85cc42b3e24561937ee27bdfda2a84b7eb8520393cb5325340e6c9b0937)
(pk 9 30 0x1a614e4a0a2da68a29e29894fc6f945f4b9cc1bb4df5f49285ef41f148ae6dc301db6e369928d90edb9eb385f5d9cd08941247b4fda14989ea982ce18862ebd16f1b78aba04b4c08852edb9743fee26f5fcc7a9e250b40db77b4ec42f88d2e8a889e5378bda5735cecb6b897a6d2b936093ae55b53db0636ae62c3684faea5341c2f9bad668889afdf96c56a225dcc8894d6c052fb3a643a314d83af37483aa4a336399b8e6c3298ce5f4a1ccbeaa315ced73f14f2ccb0a93d5f80be411c4b0e21cbedb1fb8f4ca4e4f0eabfd277e0a839554c65b76e7cd3a5964611f1ba827beb9a0e8196c4bd2bb7b339d60f6cbca52b9e253eae717daee33d30c120d65b35d7da6b9c7b3fbad5df78a7429b7bbcd7cbccde4394ebb6f090c789c78975c3285016fb6ac49f5f232bcf57206b625d33ad7394d06e310ea6f6b38de671f07fbf07e5adba99879e95a8bdb3462237bb89efed5db5d326d06a14a7bc8abb0bc0a6c5033adb6837982766b2cba31bbf129bde6cb5a29f78b4fcce2301e92887eefd28960541d327abb6dbdaf7749df559a85210bc0f4b94a787d2ff5af))))
(br 159
(br 160
(pk 8 41 0xc4a4712cce6d4dbdcdd557541c6537be40a04ad9f538ed6dbccebdf0260c71adda84ff1efa6def739370a6f97c33ef892ce953e856d5898181384f31df362758a955ca589029bc5f36edc09c12e519d0337dd8eb1df8fc46997b462aae9f55a184b6e21fb8557ac5fef15612aa6fd17577906862fa1cd20b4c5e68592aa2f888c92b57b81ff2863b511bbf38fbd96bb37a0df46266c5bde328a0150a8d12a6db68d71f7bda8a8367d31e6073ef93d15b7675b10c1203f8f345ae4671bc24e59a43a0fbf129bd4aac0969c50a46486db939a60f0c4f4d2668267c15231f8945b84a7f484ff1a0c5f77eaa8afa1a59deea572c5a6f1)
(br 174
(pk 8 26 0x1d7ae6721a1d969711b127594b78fc9e5a431885e07886d713c472e9535dbe7c52f596155bf5fda33c0c8443a1f7a538c52436bbdd9f17b0fdaedaf96d9eae8debbe940ded3940af90680e974312a1f5c32f74694ae956faed0a5974f98f6a7d2f459abb3ac1a88be5b6526f3cfa50aab55cef79bdbdf88675ab2b349eef71b91a6a74a9f6fa15f2bb254a65dd2af9cc510cb5112ca7d0a37bdaefdcdce7b4f5df9699c08bcd8983)
(pk 8 32 0x6c6ea6f3dd547dd251df6d5a62daaefb7b45f09c394aaa2fa14863f6d834f4bae2ea71a780b4d15d24611f789f2374be89f1750d66476fcdf0f27a4fbacf95b5c48b2ec54e718f823809f5db50377a1d293ec3ceb55d2a2e995738bee9922d4574b8dffe68893da695d2af97baafdb542a4bcd65de47bec95c08d2698cae77fb5cb6c4b7cfa627b4211f87d4eff4b150a0574aae5a0ce91d2de9f1f12edc954f6da06eaf6becfa833adde21aaf76254a74ae91a45f8aa5e75aeded12d96078c51a5d0285eb9dde7a9fcd097a987b8bed9a839496d556365a55a616a55566b2cbe6f41f7e146496d761f0be5b9d6ef27b5d037db8c32df2df9964590fd3947fc795bca20a28c9aa511fcf897a567)))
(br 174
(br 146
(br 123
(pk 8 30 0xf19a52d2a5bda045bd8b4b4abeb15700757ded1fbe4fac47dab4b1982742a6c5754158b199bd3207d11e92ba486951d60a3ff31298867f6fb82f344fe33da4f558c544e5427b5564fa71559cde3f3dbb0a3764a5b975f28b8a15fba51ef0da4dcbb6a473f2898d06b1804db2aa338a7746fc94fad3dc32aa3cab5f0849e2c0895699a6def0fc85bcf7554ac4ba7be476bbdd227a181c014597232afb4e977a223f6250abb66a0cde5af5cc027190aa8b1bf6f8ed36a4ef9163aadee91775629099d202fac2f6cb8637ef680e07b74bb71b39f2b4c3009588c5d748ad5f23c9e8d71bdcfe27)
(pk 9 27 0xda94ce6f59847af81e81811dcd45e6fac4fb9dc6253119de9545d29444f52987ac61d4c834da3f39ef2e70bbb24fb414efb97788ded5da15d25d0212c443a3101cb698930b0618bbcdfee51132dea69c3f1d754e446e969a0de6a77bb6508e596f6965c7e684450b2da9a14d6ca0dcc0af948788c041af6842e6b4a74a6710d51cfcd2e7a4d8b429474e2973976b185875aed5f92bdb159c9ee3a283017bf7b8eb0f206fd619d7745dfb8db57bae9630285e426c47ee340cb6348a445159c0f4cba506afb8fd3059692bbf33a65ee6c5be4f9712a94d8823beb69a2918eb0226e88ddc788def963e96a29768d428bdcdd50acaa94daa7698094a65d2f6f7abeb4a47e83211b9c9f5e602f69bc0f11aac3aaa81b8d66a721e8a16e62e770c04a40f34e7d8a61171ed30b1bf59a0d632788c75d7ded71a373627))
(br 176
(br 106
(pk 7 25 0xe60a73216fb65a65a818866258fbc174e9b10f4a52c6e9525129870954fb81763efc10e7c08f116f9483cb2d0ee944e237b93fde95dfcb8a44ae695c693af8db60c8b50c0b735188bd1545814e69b3d77ae753b6d9c5591c323be7c9f7bb94a529eb6eec9faae38d9aa7444a67c53d216237baf72c6ce316d50ecb2881488b9f78b6abb6c4fa1bd53)
(pk 9 33 0xb2b5a89c05c4ee32175857060f6079cd9a9b19d272c7dccd015d66f4ba6ceec5227df03fcd65b65d2bb4cb6dee57de77a9136b4c42ab94b8cb1419bd6b9908582e4a6dec38f6f58573e379bc465bbea29e41ec9fd35a591e196df8dfbad4d962738d626fcab6a8321d133ea5718aec86819ea37ce658f61ccf6610a271badfef71ad41a356658f73623c1e18aabfb8a67c5a8aab58f6971622c3e9913f485b45138cb87160b6fbd2ce7ce9230f52e9b77eb1520477d138913f117798fbd694b337d54cee34ca9d06f76da34aae2cef7a42bb0c54ede44e973d8b0e690f569e7f701d56834505b7cdf37fddc6373ead66a0da64ba6da6837bc5870aaee56d8ca7387313bfa48d77d38eb2ed3afbd4eaaeab4ba0d893480f2d9f5311a255aaaa2eff3b35138de468a2d74a2bd1e88cde16aaa200c693ba819f5eeb991ace29db218ac1a379c642b49b976681edb2abd1b3442d66678a3d5399dcc7aa45a5d4459adbef0b7bf6d98c38a555d5f80e5d1951399c53b57baef3a5cd44f47bf583d9688faa77456439f19))
(br 181
(pk 7 27 0x136167590f778bd88d45ebdd0e2b026fa9b6c7e39ad7b43116d574a6fb920ddf9610fb502837b8650a4aa74227f7c41cf964fa9e970ca1d4ecb46c4e1673e47bdd438b05bd0222f6f76265d5dbbdf2b64df77ad3ad9da6188967dbc7b5688c033e16052f7d288e270077d1a87a737dc8049e846fad6f0cb2c77f9a7d9da6b70e99f7b5b27a6f2dfad0669)
(br 126
(pk 9 28 0x2226eb352ba16cca6f315874b23f2d79c22779e7c56dbdf1a54f0613e2d9cf4b51a7d15823c97784908e81c8f3e7d5d8ca310c906b5287bbe34aeddfa57197eb00ea5de41a9803c1d3b6d3c835392808f8f42f2da6123b9a5428d22b6994a120c2276d9f2c8af7c2f1193f4ecb2d2169c50f35b066eaed0a53017bd4ed3014503cda8d296d90c38628af742a2701513a3524199f8320f4c11c521d2d44477c6946aec11c0f698f89b8d3622d46208edf6988e9cd342558749f528a55c7bf5b79c88a4ff9a92d77e4301c04878d31eb316cb81e1d29d769edb3977d5703d6f46a077ad2b8d376925a422edeea5b68d89c9fb316fd6a36c8e63c63d1a560b0adebdd9a5d1bd48c5deefd9677eb555c7acb2162b991acb7794994061c5daaba94f37ca47b0e43ad44e1f27ac88a6f87167ce45775a6938c4655993d0c970eb9f0474da5dc7a1f7db527d0a482b9f89c055a4369f9936378b2e93cb45bde9f5300a2a9ddee6e7)
(pk 8 28 0x256688d063116acb111df65865e6078220c70e9711874e5dfa2702088bd49dce1c0e553f32d5513b7d0607834faf35d00cfbda2492f1a7a25f34aa154ed95dbbc3241b7906a72ae77a27b9cefcb8759a7c4fd9b65761d55659cccb8717605def4466f27ebe12ad79a7cfdb7bece6fa4e240389b00e929f2eaabbd195139c9de849faac4a1ad08724f5dea7b1b6d56529e3393d76723109456ce2ded59a1d1a53ee44e27d3b2cb4d200cf87e8765aab382ba15634bc4e6f5572121d29c9cd0c5b03168c8ce1a6f98bdadb2955abe34c518916686945a2ae77b8e616ef5a0f22c98aad5f81ebb39291f)))))
(br 183
(br 158
(pk 8 37 0x14e5536506ab1627d32d35f352e1fa17bb8ce48bee8b2f43eda853f51f79bda179e33dc9b83fde14bc0f97cf1f068113ad890cffbedae83b8c2c56e3d96f69ea882eaaecdec5647a0675ae744e597d86596b45ec3310f5d08b60c6b8b4a7fef83e89f34ceef06afb71f3ad5958919576ef41cf7fcdc6fb953730fb8ad5f3c2c86a2044b5c6f6a273ad891591e0b4a8517d5472660ce2b7b7bb8d4e4a8439e78c99ca607e2a0c2aa729b1272e3cdcaa339befb4dbce21902202f77f99dc6decb22b6259a856f87c94228f9d6b7e56aef23c657b4a6170a6f379f)
(br 160
(pk 8 23 0x561f5a6ae79269edcf5646d69ac4312f94628ceb492676587462bb15865284fc191eb9dabbbf2e7b7fb769aec5fcd067bd9e0c92b4d5ce6e6ddc9038d714530990cfaea77e791b892c443f74dd291912a79b1512bb2a94d55854cce53467436da1c5ec7e33b0885f7591e18b789f6633fb85a3765d441edb1dac4a299d7acfa662d33f7e3e97accfbc67453dd313ebe36da6ce1d778bdc285f37145681466aaeb317b1bb9df)
(br 176
(pk 8 24 0x19442b5d42e0692d76fa524a54e69789db610d0b78f53f060ca0eec4912cf8b064df760653dd7570ab884f4231d74c89e73c4d653a47c3125aae162b6c4b7c3ee91577d6794fcd91d10f2d9a1baefdb9bd4f9e21511e966227450a7c647a3eff067127d6fc53a93f13b5d961d2d87d17dc7337e8af5b5d27710fa2815f65b0caed9c25df25c5a34c3296b87d072d86577df88bfea7256b93dbeaaeefdc83368efc4edb17d06e3c656dc4bd5957677e9e1971748b16f49557016e73dd3)
(br 180
(pk 8 32 0x378ec68ad227c4d660592ab297555703dbdbe19624565a595574bbdc0486ea37d9f8c522f538b125df8b9914f45cc89cde3acb227565194862faaaabdd873dbbcde8e639adef3bd24eb05e2cdcdb897aabbdd76df218be5b3e8e3d062f80a6648adc6f753bb10dd55fcc92e30f23e779883e3f3a5cffcd7313e37b8ac41f7ffc32718f924b26fa1b8dae193ec183ea1b7dee6bacc9673ce54409989d376ef2dcf8b2436f843dfd5cdd65a1ce9aae496f41dfe44fdfbdd2a2faedde5b0cc0c1f949f5595d557a62ae7f816f681ba462af85e974f89721ffaaba04cb4de5651f7b8bf143996b5ddfb4c2d5411dc78ca839bcddb53ac6f17a9cd32f6e37217b13e7dc55f65864f4621892f3f76ef4909fc7b705f2dac4b25641caa1)
(pk 8 29 0x37ce524b28d2da5703ae6ef5650bd1a0d627fc41ffb6a5b3d77a3486b4156df2d4e1b785391950efb0b77e6fd46fcf8bf761ba296eb8f4b42cacebc61e969ba296c6dd496ff90dc6768b41122a65df85a35de759fe2086e6b59d1434bb7a962751d4191371e59748b30e7f9f896cb03c2dc60b7a0654bd0ec4c1abb1123b65cdee33a5eae70b1e8bd9ae63998a35df99d240252d5dd23165917aad36fdf9e496b917fcdebb02d3f259ea9554e028b16f5a2f7)))))
(br 180
(br 163
(pk 8 23 0xe92780e63c2dba563bd89f5641811d6c864f44515d301bdd1a9f755eb8184374c061603beb554b8fdb76f27cf48617562348d294f9f557075bc2336aabb2dd7648387513ac2df7c62d8b6f439a7d58159047d3c443c06e53a5c5d42c8f40d862d71119d6038fca5d48f7480a7d563a67d3c2a82666444e4865bbcdee2df18bee95573796a0b2d1b13ef37ba79219ca3f65874f4e42f17d3d6a2fb5b5573792f15edb3074cf8b37d99cc9f72ba8dfb274c39d2a20518c57b481a1d96db85b8d68fafa7dcb201c5b0e6d413757b5c68613e577b19)
(br 167
(br 123
(pk 9 32 0xe90e99737a0de707017d2039bdc7069777bcde82e09a8a2706e2aa5552a7521ba568ff7ce39e41be0ce92e9bc6f374abd3afb82ac3ce93783c8bd8caf34bbca5589cc7ef9d2b53c8b4fffc02ce70c0f0b5cd6617b644689fa42ed0521f48b10dca0b9910fbd6b6e08eacacbc0f02ccbc780bb56f6f33ea9dde21adcce3af8ce534ebff16fd0c966dcb79e42d43de24e94c9d32fceba5bbca5a5412fdf16a1a794aa2675264ab8b52d553f10c53c7ee9e0cd3dc65bfa25bdbfc2aea6f3e9cb1a0ff7c04faff33b129e51a6f3752a562785fb44bfb11bef50dee8d55097ed13f131fa89be20eafffa87b01ad0273d8c1bba013fd3c0320c5dff752d0537dd22c61ede015e919bece4690d8638d3c05d2162333f10549e81aae5564df0573a568580743598088d32a2e221f53fc8910cfc2d4391c2d91dbd84736f3c9071a6d4b404fab27195338f8f44f20363cafc6a4eb323c59e7ec417c4368ba2232adbc625bf4b235edf71bcf4ac1659716962b1b40f485941dc6f72d172e6d4de3eefd7)
(pk 8 27 0x2277494e75cc9af5566c4b787c0f8d7ca5d1bc2c07648d179ae0a37cb889c59bfbf1b2ce8774a78de7e44ffef32bee63cc0af6aac4e9753827a2eaaae37aabd267bc21a5cc37f92f444175f1cdeb11d4405d5783f302fbf0f2799b9ff1387316373b17ba34c618cf3aae1386fb8f12f4a9ba7a667d798239bb5fbc167590f3d159643ef70bc4bdbc75bbc77eeb7b6aa88631791ac32c87cf4de23e0d9d682a0c3effccceb4047e39abe2cd9b371a645ade1752ae37bb6a25e02b5332ea7148c7de3396d53d23))
(br 169
(br 146
(pk 6 24 0xefd0e258140f74a5ca4df61b2c46b4238d16ae8748d673d0fb8bda799e9743e83bbf16991d3fef685e310cc510616bb52eb35dc4e83aac8362628eb727a1f0bdbcf3a7)
(br 178
(pk 5 19 0x83df8a39edc813565f369aedb5ff557189e63f559f1199ddf9c7b79e62f0b)
(pk 9 38 0x1139d2ef88988edee679c5729a2961d12c0f07965b8f0bc97762ef12e5b1189c6faa4fe6977fc66f4cf59e641cf8081e47875566489d4c5bd4e9233392e331637d57df5650cf8a9c25e74d3b7d9a43f991497e90bc66230e949fede33c69d332db846ba3189ce9712946bda234cf78a4df55c97557235bded4575552d7fcf8c9065d18a7adc7b8a3513807cfad69aed323327fbc3a2d16aa2d877553bda39918964fb3a789e3d3790714ba409a7affc4bd1a0cf7dd2b45d7ff789ece7fd653a6ab9ffc54e7e39513807ad2ebec3a8aaa99668963f31ef3a1dc7807a1d0318fa5969701550e887734f1f88e273122f3a4611830e896e5342f11e7e23f32bf3d613fa59ca61ff5df0e9159faae1d6fbdf46bdabd953caf59d8a2625e2abba9ca02b59af6f7837efc4e67439e8b53adcaae5577583cb1208eafacdc49ea72c513846672d16f337f7e22a7ad55dc4deabfebb44bded118e69e8d37ebe08ecd0b72167bffe0cd57017b429e95a44ec7889f7c2f12d595c7a7aded4f20ece1892f22716efc75b9117a7cc37c9e09db548e47b4cce1603d2ea8d89d666f9671385b6e09e7ddf8cd55c4bd8af0616efb5653752f138ca83bcddf85aaba262ab99f136e89dc7aed15d69f57)))
(pk 9 36 0x6dfcc1b830189c4199c5bdc80dc35a8727eb8878ad2d448f18c3af69bede2dc3f8acfa6f789c6702ea2979ad19d3d55d602d60e329ba2b0c93dd59652ab7488c5e9c6944c303ca507a6aaab165a237143917a4e6ea9919dbc9e0f20a35d68bc5b2e1b3ee1713a0f8c118365d74c5399bd1b13b6ae37b96a5ccca22d0bc6f3466ebd3806060b77d13aadb51b713cc7596bb41a1ce66727974eb2f8c4f423ef4f91a77889c888c7bf7cdd30d1ac499b3473bd9f5ab87e01d74c30d90ef5d5ed430cf8c73835a02ae567a566a710fbe8af753a0d9c6f96c2dd20796eded6962a77b51a997b964e5b29e71bbcb11d940a5b82d0c76a4e6f4bba45b6fdbf05b38b74e9e5ed31e5936cfb88cd74ac7b2da35ed71e5c567debb3367d4e5937b7b3ebdc6473e679bdacb71e72e911a0ed975778c5c66f66a2e9a980aef4190f62503189eadf9caf72c85ea74fa5d9a6f8bef70b66a2b12194fb8a9ce404ceab85f379e8c5065d55733a5dd23e07f06aa33729a758746320dbc73ed107139bc14ec5443ecd17c6518c55383beef346915699c9e17bbd55ce67a9fff))))
(pk 8 26 0xe927d0a8d0d914669c832f9d297ef27c9f54aa8f3bcef9f0d9ba454f91edec364f34ad16f7bdd7ba0ef317cac8f3e93d4e8571c38661b3a69dbda0e310fdaedefbcb77b50af3371138da0e853ebcddff6748b4ad64331f2667d0fddef902c44ec54ef37365e6d7543a177c71efb89f486a71b9ca8746bedd2d772391f20d173ccf6fbcc5f2e896cb6d8accf199ab95bec6c0f38fa24f0ddebbc2f3efdabbff0a4cd89516f6bb159648ae6547319ea74b90dc7b71f46b6d3ea2f6bcc5755c21b7ccc21c4eb9cb72c959138b0adf4a71f6d88c8f7b4a6f34293dd2efd33bc9e15c3b7c73d774bcefb3e83286619df9e9555716b3c7d06d342a9fbf))))))
(br 143
(br 161
(br 165
(pk 8 33 0x3aed9845f6e2853fbcdc794c17aede90d363316cfd061f748f7e50e8fe0c4e3df4f77f2e8ba572d8fe6643771fcbe929b0cdd7ccfb6111e667062da98a43aea831f0cc5eb45dbd0eb2c3ee3c6683b9c010b948be854d8c76c0b9eedf565bfd321f74874c61f4fe751f19ba4ba3ff99f61f83299075f0bd6ac631aac4bd320a74b90b31d174941dee9b396dc861f71eafc73b2f948f0a896669f43ef77103c2a775d3f969f694d06336b26dd50736dcedabdc7e888553631abf0142fdc45e0bdcb64b717c0e83ef45ef71707c5f397f1e81385e3f4bc57d75ed36be57149dd2d952f6d8fd5fbfc5347ab403cc2a575d90a6238447cfe7d2e828f4b9fa9c875b27f296b2e78303ed67f52f41becfaff3b1cd7985241e0d6d738ffc4cc43a0d6cb2a714750791faf)
(pk 9 39 0x66a4c142f66abe726ca1e04bd4e623f3602ff82f8f83ec22319324e631279ab9cee299aeb126a7ff99025fd4765c930783a2d06f71679a5d7724fbf1d7346275a9dee934c86506958d3342d66c4a34eb7b9dc0f5a7a49e24d177b6ae1921b8f226c49babb50675bdd2ab481ecb3f29c52e52ede4da5de83e8a2795dae42e6c899ba173e9bceb7ba0c692d962193dfb13c3b16fe3945f31691d5a5d99417e317714de932daf210bb5eb4a542f241707d0beded2ee0bc55ce3105cfe24ed3b723d1ad63fadabc6512a328b8be995cef35da9fbf1fde866baaed5afa950b77b5ef73b859ad06a79257fd9df9acf42e311954e766dd0c3b0ca7af3afe31f4d6bb48f2db12fb218e117f9fd768d17dc658cd95faedbca77243ed1c94efea61fed2529a536ae478d2e97d6da3432521d32cec7e7b476f5c6bb1e9947f7583f995df94b7bb481015bc77a7391bc7c5d8b170efecdc6b469bd260d6242ce6e285f8bccfe771fd693c53efc197a65a2968b1afdc6533))
(br 151
(br 175
(pk 6 33 0x1d25fb6d4fe25e7626233444fa17b170a683a7f154bc2f773a3409eaa640f0bc9e377b7080bb66f5db35a6ef53a5cee93)
(br 165
(br 162
(pk 8 23 0x3dc5a43c8529ee3e6fcd9ee9e2d373f8f5ef7637eec3f111763e85f96687afa4aafb355648cd8749db12909f43eb9df314df3d15ae74aeded54faf30693cfef93dc0a178bb34be10a50ba2a89e8dd9bed22b7c077b40f2796cfa7d9a329027aba0c138beb9c43e14d942fcf2f72c4a2b6f31551f7679c7c8a849e7e2c49f551cfa89629b5961d279f83456afc2e7d3fedc02b855487c2ba2b9c5315256beb7cab3658c60f9dcfc774f128bc4a84df658965b4ae31ac6839b57665cca296eb33f87cfb3e14cf81017e69fd6edf49d4f44b21e834cbda8a4a9f216b)
(br 172
(pk 7 24 0x44cacba597b8ef45668bf31e8d36897b8aac0f148bcf4d35d96d09fc874f1154b7b59a3431adaaa89b5c4ffb60dcb4049f0abb395ee7bc44f4ab3dd74055494ec45f6cb88bdcc25fb43d8712f66b584b9f)
(br 176
(pk 7 21 0x1cc759a179dcd6bb1cde88a5b2d877dbe4c7c449415a1c0c87b30a2735a6b4588b15d564adb80efa347998aed56cbf703c533e37f2d55153e0bd3e3e2dc0cfc37d4c3ed87e2df74f04314ac7fc4888d2bb7f)
(pk 9 32 0x857652f718d89ac9ca2b6d524fadf7ca47c39d415d25dd14c8863455c5aa11323cad5ee80eeacb3d7d6f785495a15416149782a5a7b3e057a576179b5964346aa80eab3d773dc878574d984b43f113fbe8546baa29d889790fb47746a28a67cdf5b16509bf54dd10c39c51e3ba89081eb4fc8721d6965e65bd596ba76224f525e4af272e725a17e2d45b0a798df8f0a7ce0c1de93a6347d6b528a2b40f41be525760536aaddc253cd0fab58b576ea8d3aba589b6a8336a67e67c74ad045c4367a80e25b2e7d5f799dfdc2ddaa4ae77bb8d51cc6d5756b8868d5c97b705e79cf9f95c51b3e66a137d6f33a5dc9fd9511dc74cb5a3daa7e5582553d28883ca574fefba974b2749973e852df3b886fa90ea1d440bd288a4eafdc6be4f813aa1834e94fa1f6a2c4534876b0bd97e50233e430e9f862cbf73e57a02d53e42d6dd482743f4beb2e897ae749d66a2447a90cd6297a59557bb8d2f8a3e1e8bada2b0291e8657c1ef7552efdae26dc3413a6d9a3746be5b6fe03f8a5b469e8b2ec576fb421d4c9d4155566df0123c3e951174834fe7d6dbdba64f))))
(br 185
(pk 7 30 0x5b3d52f21594072e4dd980e2cc29d5270aa9d5f7101d324fcb1492e2ddbf3e2d5b76cacc9e7bd4fd8988399b4eaca7590ae779acae8ba851d364b399871c7b344b02242b287050fd36df7bb8f028dd9bf239bdc342ecbc183f9fe93ce89be13e5396152c4b64f7d5c5b2f90ea6d644b77936e64d86a0d32d666ed89fed14835bc77ecd5b48ec66d3)
(br 173
(pk 6 28 0x4990fe718cda9301ab1d2a50fc5662b0c8c3e8a5f9fd54f2c54207887da30f371eb78eb3ca3a41f79dd329b4acd)
(br 162
(br 125
(pk 8 30 0x4c85ef7223a9c6302835962d8888724996c223b40bd58783488f2e4cd8c29e97bae8bb7690aeb11153e62da21883cd60c66c74f7f68691f9fcc227d7cb2ded17d769d61daa77a6cb4b29e4b98634aed7b158ceb17c3af49b4443a2e0f84e223963acc508ef0f88f953e9085e317c906650ba6cfeb43af69b82f6e9129fa6cdcbaf70bcf8eb36f0625ebb4b22b58cba1d5517de6f71fa9dbc2d0be587d06b19749b1d556fc5)
(pk 9 34 0x522f9b4e52dc2adb9e9e53cf9a97e9eb1bfd33314319b23d25de772033b9861524dc31bfe76d50b142a4070e17a90112943a3c870e9fde9f568fa74a90390e2ea959b6532bb50af74f9b65ce90259df1a52b96d262fab296e0518a220afdc69028c64a8bcc7d457b96d6318e1c8bb62c8e85bfb8acb62e15edc9b85279b6f4926510e97493d4a84997b974f74a43c98cbde66888e4a4f3d1967cffa87547b5757e7fcd17c4b74a146514a15387f364984ef332c138c6882a3af90bab6be29510e811481c970d3d4393c1e3dca2527e1d4a7d3a8ae5df2db778349fc43df352908beef19511334878969517f2d0ab18fcda8a1d715153d504fe6ef8d23575957e09d6e6fc452bf525f6e25854a8ca42f78f74a078274443a7f4aa127c0506db127d5753324db868cd59444fe1f6da572da55b717db242ef4d9b30a751d06a7d33e63d25b5852aaea17bdb53ac64f24dacf98a328ed4d90fb9efb42d03c3a872d96e95bc01e057d6b30bd0743aed77a6cda3f554f87e65acadb8175a25b6ae3c6558df59b50e1d1fc2a562ba646f5b9b78880b2c050ea65c7a4d546517cbaf9ea1ff137))
(pk 9 30 0x3b43f9a88fc1a4f2d71906a589ac6154b9bae3d5479f56d91e61edf71ee93e9ba5625a546625ce6078dd1a44ca47e31a1de7ea0862ab3198ee7e644b51106c3cba23fa855cebe7010aa90fe4c39c381ecd70d2701c4b63cdf01af86eeae55a6266260a43753a96a4782b2631aad46a93263d271d896157706561121b64ad42d435d0ddd612f078cd45e8861f90dd8a7aceb07956517b1d897a0ef310cdbf521ced1aba16c1a7cb28d1fab5187fb81ea2b10c4cc383148285ecd62568c6fad44ee02b3e916441ef8de7c2a3ca4b57c07499ef0e8d555174d8c02732c5e6f727e0d2757d0e25ba4a43f9355e23d02a7d890f81149d7b2bdc5edf2b86c4c8f10c1e737179d1a8512d32d63d15b12f7f68671596e546abe0380a4cda41d55eb10e8876523a22c3ac4837a0a83c5bd24516a0e1c936b3a8e9861910f168b7b59288b61cfc3f0ab1e0c466cc127d2335314f28b2fb3f4baaa378862de065bfda7b43afe2c8b61c0f599fc32aa748e8b5bd2e3f7b4f5ccea731d9ba14a9b))))))
(br 126
(br 165
(pk 9 34 0x2ce0d97b609549ba0d96762f30bdb90f30d321f03ccb2782b9fc3e2a47abe03a341f8300e95ee23cfc4b2702b894554997f24287c2421e68dd36b9d2704e03a0cafa52aeee0e9485a119b443e8d1ba0feb20ebd686182b6806c61b7becd493e8b0f928befac2a2aeaf21e990e8bccb28811f8239743a1f2531b8842ad0b37028093c3ae619745dd2701d0673468ee55c853ea55589e7e14d36b881e25ef3175b6842f6980abcf2ac631988b51ae23695714994fa430287f44a29ebb0bc4b1be093fabf01d86ab292133ebe5278b148be0f1be2ca4fe03abf0281e152b2ec839b9f486f30286746c620ea409c49e774698abe7c1d04b91b573ad252a5e990141c4b65a1c0a5d14a1c867f58cba84ab028c62c08e5d79a222f609d762f8c455d32cb14d1b60cd4d65c283f57dc8090f292ea0d96a5ff281df939ad4fc5)
(pk 9 35 0x452d2aca4b40f4bb99442cb4c30067740f2c4c791e6f066be973fa4c5aa514a1c0e41ecdf582cfc294bde065f5874fe9556b31fc682c08f396acc5ed8e62a0eb4b061d399e518ddfa51943adbacd4457deb9c2d4ad5c6e83ae79b7d677f96a70555f0ffbf3483bb368775b9f03e833f2d92a1c58e641f785825ab8e66e429f0ea881c4202a0c654d825ee1f39be47ea4be2e85f376f0b73fd3085212f85f833e87c43b9dce62169f8a0be81b6e9f4acd3780e7d048dd0ed30782ad35dacdfc83020b513fbbf6ed23347306fc545f58cb7b72c82462838094a4c6379cfa0c7f691cf2dc6db699dd1d8cce53c1cc85f593c4b2ca22328ad68c573da486a2f359aacdab18c68d719dda6a777e16db39014fc907e5b0096697d0eb4b6a40566ab368c6b1a7d4e8abb4a056d93cdf5e28abe940f4bb8cfadbbbc3e7f66a349e92774f8dddff1))
(br 80
(pk 4 12 0x4bbfed0bb8a1c3a733f87ce46e6b)
(br 111
(br 160
(br 176
(pk 8 25 0x5116ced2bbc4aa493cbc39bfb64381c07fb8a4b57d61da481e7d6245df76dea9df9a4ef63d3e79dfc3ff7e524d8286634cb32d4554ed897993642ef3ebf96d3cdf3bf837ba349f4622a2e807aa65d10a9289f897982fdd3e860dc14728ab784b0e4f01edb55df1a58979be4c79f8eb77e7f7b8581e9f3d32cdc8622139e1cb6623f37a22aadb6fbddf314f7477b9ca4b9ea928e1911f3ef9f957dcf392994f78d01cf3ed82a0f31e7ca2284839bf111fac4376226e7bbf809873f9a43b85ef9f4fef765bdd1fa7e1)
(pk 9 25 0x6eef5157db755054330e584b6e1dd785409ef5a53c0b4ba7c90cb1d41b1293555a4224576d5ff90c5b70abbc3b92375a40e493f469482a022889f597de3496483191973676e3dabbcc93af873bc9263d4778750d062e78777e12d5dd4fa311dad256618a2abb8c4317f41ddf8ed369f46fb8ef2266e9628a2b2c915fd23bcc13dfdba52873089d84ba855b71bb575a5250875ef9fde6934b8c4a36977e3b3ea35892b50b5b0b643ef824073e81eea7f0a98686b48dd5f11fed2946a51e88ff69ddb510956bd695d21d547e159396952f341c650f2f78555e8a7b1177e0aaee0a1242cbc743dcb0e8c55eef3fa7d29f5874dd3f9d6db8fd3ee3cfaefd365a4caaa156f83c3bf2d0a23ee5a7a81225f70bc9e431cee720fbcf5b7074fd3ef3075f5378477ad3bedaa22399960a1fd50ac192e0f3bc979973e0ebdfb499676dd27faa0e4b9bb979bf84dcbe1ce0c624e7c48d23b7b89574f7ef26c74fe2542cb7988724d3ebdee65c18ec50f177645dda85ecdc943ac49d612255be3))
(br 165
(pk 9 36 0x839110ef9a0e8fc28124a09c07279cd96f3195b7f720e5f2d3defe0f85becfad5ceb2ea492bd016694aefe5b6dc17c27dc5216dba5426f81455c2a4f0bc655521e7a92db85f425b170b2838ca7d5ce8509c473a6c1d0909796ef1eb2e0d9b0e2107615110bdb565e3fb752bb577d90e95367d2d87d3e7779a4b6e620ac950a7d2cbcccb7732c35eabf49c092abbbcc581e289ec38e8ee0d47b6ef6897a84a2afe49cb22cdce03ed8f4ee9e259f0ac9413835367d750fbcdb661855969f1886517fb83aef7b5d45f6d81e4f6dcb67f1a50a18b4a14fbcddecd5ce772787ca4fcb4a0dd4626fc2b347efb4d8eefa1f2e92bbcdc2d44ba0f6552e8490265b7d808b945dcf641c2fcb116a550d03d88e5603b15d595e70ac7c04757469be3d169e055cae1cdf9b60b879383e1587eaa89f8696f82c7eee76808871d3d6db7c5f66aaa0e28f38a4f1f80a911127b130f8bdd57785432c18c5e6fac55c0f39a2b2c2ff737ceebd65d211dfdd286fc04476874877b1140cc26c572549c87a34124099740f371b76f9298f068b7f33)
(pk 9 35 0x318757ded03cfe32d07de1cd09882e88a7cfa2b42f52220f71e3ef9862138f566d2398fcec0390f7b50ce65d5ce37e93abe07abf4440a6ea0cfe47a34ee972aed8e69e85dfb8f093da799d6978ccbc7c3fa5331645a4c443dee301ddfb6a8d4a5a7dae3dd42e1f6fd10cc7797c44ccd2813ed108b93d116f87d483321d0d5f31e1f0bbbc1d686d2332fb6adf3fa51d0df1d77ae74197cb2733ca61ea2f6bbf41def362a84bcc7f3b1299a7cfa7bad22e1f71eeadf160bf69065df4ae5bbe5dfed0eb12ea857db8c123b1ccccdc2b2927a4769a3487559411d15076ae3f308a22cbdc7a8bbf419df8adb64f0bf69cc6e15f99673437954fecd7302bbc4fefdb65949ed241ad874b4959ef960bc57987c5a46f2eefd37d5444f163f21b8c1881e3285d36cb79b8d1a1d2f86486f74fe370f9f528ec1933db83787087555f7bad22db703c2ae3cb4f52794bdac487dbe9b66c90bd96dabaa8645f3dc766f0bfdfaaa0e42775aba1c8603d8e54307c90c5c763d9b77d3bc646d5debab6943117e2214a504ecdb4877738f9cb10a19944310d24c7cc295a4b49e524fbff698a5d5596b9d9a126dcefcb4bdf383af)))
(br 119
(pk 2 1 0x9f9f9b)
(br 106
(pk 9 31 0x7b5eaaa89b6e2bb0155514685d4e7a5a453770cd697b808d5c2617a19cae538bbf8ffa629c91637e7d4936c2e2054442e8d41bdd9adb1baa97c163a24d36f78c7acd0b94a648d2fd781769d32a61625b345a576bc55cdf770cc762aecd37499e85cfad06050b92033eab2e215e8094b8bdc761dfb4f6da54eaf424283b69579090d24b2d3668caf6bcd8557a871a9a6e7c66b4986ab4c852a1d659f81629c9b3596224863357e52f738c081102aaedc389bb4bcc2d9a5a76e2f8ece30928a185f1d81577d4ba565370ea48cfbf24bbf7227c12f4dd97ae73f96ddeab0a3141c65799e52c83bdf97532c2f720ea766b8aa8b3aa10dd060af7a0ea71120905a98baf4b7212c96fda2aa985bdde6cbdd4097d195896dd76cd4aa19ed0b721ea99cbcd3eeacd3b1eb2d4e3d9b3330c93a93f84fc3daa6728775934ca7ceb1db880bcc2ecde373)
(pk 7 24 0x1369f49c2d32052935bedc59a8d445df85dee720d1ccab55293d49c1291caa52ca5bea741c54bbdd28e7268d0e5ef14121a71cd77e6604fb44ab23cdeaec96bcf680f173e4fbbf497ca1d2e5deda6c3e730e9c9afa984dc08f46ec49ca885bdc697d9bf96870fb34fd69))))))))
(br 94
(br 185
(br 119
(pk 9 33 0x29a0c36965c690b9c8259e1b299fbe751977d6f762486294a89ceeaa824c78543b14090d33e9c97e369abc9b5907357cda3412a2aa4b2e3e1594dd28679e728fffa91cfa4133b00646b1e0953bceaf12e7aa4a70e0254a34d24f8247fa4aa8f1379e0944e2d5a6af3f1455f885ccfec48a8747b0e348fcfa698f95e0a0d3dae46629cf34e271bbcffc091ba5c36abbe216a6bf4a61666f3c69538a61274a3c5ddf7187a5d21f151ae369a9cb50f85c36aa2c0e908d732079062c4aba35bac16e688bdc762e10cab8f02915cd273312ef8d61204bcd2e9b3705f8c5170d072ca103cbe5119858fe6e5d2d8d9363e148f85bcd079e21723dff16c121ba727d440f3d4ae80da5b6af76dc4a8aa5365b218559e4b83554ba9f391f07c6c86bf5c312541cfa332573d2daabeb7b92b1216cf6a631e2a29592bc12fda241ce54ee1bdcc78346e532e836dc4ae13ae2d8f86eaad37f07c73371b1667b142c8a1aa71fbeb57bdb9e58ccfaf8d2bd44a65d23c5371efe39f7418fe122d8e5df57b7409fb718a7a61db7ff48740ce9092c87db74ada67936e62567d3bf4e45caf1b9fc7f73439cb6bfe4d)
(br 117
(br 127
(pk 8 26 0xba17527f05ebf07ccccbe219a1cf25dcac67eb9a643a1790c72f6868363b7dabf19bf5068706c5cf5eef300cda7c729650b7fa82f45a6148f8f59a872dbddc4fa2e99699335ea4fe832db8a65036f96486fd3e86da7ab85e2bf52cd69d17d8741bae0bc4e35c5dee72420dcdd508789dee7afd4d8babc85295e1226d0b9aa705c7c179890fab9cdfa32ac64a2239e52667572aa57d97a6f30c425441a4d1fc592978f86ca4fe7b9edf2504e1)
(pk 8 33 0x29d4c3643c654d8c4fe117e764a58803715985563971a486aca5d6ca0d84a216fd57c76b0a0db20d26773bdda6b1f4abc1b3f3cfd4a22e84839b8594c6971e95121321e1b25cfc4205633eb7c3e090ba27578f4c40fbd7159a905c69ea0ce5ebf0cc59434e1da42689c3b4ccde7c4bf4a1dd45d28cbbd19462afc046e2f1d284a64bbfb12759446c5f7ba22cd048a6bc6558c04e9d957c623772511f8e8347209613ba3d5302e5d273ba836171435489ccd04a14eb3fa0e9f7c87c8641a9f08be538d812663baa1d799843b3644e8317f4dfa3f1ee97de90e6169a22873caf34d8b7cba45266199f90c83a6e54a219b754ed33b7b986bd09fa10ccf0a22afcba02f353b4cfa1b0f82494435e8558cc4aa426fae391ccb934751bcf))
(br 123
(pk 9 36 0xda3f37d07ffd70a9f4623741a9ca52bd6d1e83cdb9da36bbbbd4eaf2360c071f1ba13d20104709af13933ee01d932e8896a8ee2caf5d35d1eafd2e3b0be36fd12ba584a46e951a476840fe5f106c76164bed01b7a9412fd6106f8d13a891ee22e624941f52e266253cfee838c54e7d0ab8a6d9a3f40c023b48e1b69adaa573d5996d5f8d284eb38ae83f1f21bed03539d65d1db3494cd89174666e79f7c4a6692cbb7cfab9c5f2db09ba3744efb0b173ce17e300fe895f631ee54ba3fa84af685bf466f742afc8f6bb7c3ecd1fe01214a6ebd5ce6b77a6c5f557c86c2f99bf55f91ef7c2095ea11704b882f13a8bf8f410c1c5f1dbff4bce16aa32fa66d454eafce3d5ed57b7d4c3b0ec32acaf5acd5f4690372909bda9443ee7be25b54a8a32ef6ae741bf8fe88e990fe866dbe17df43fe68bf84aadfef1fc661253eb9069b016fbab5d4e0917c2f778b95441eaae7168577b34122f8ca3103e273dd1dd782cdbcb8766617e3095cc0be2384c35ef6a27ff1d4592f366e2991b44df7310f53fcddb27fe14a86fc42cfc25a261ff71bf44a66cd6c895854ce309176bc25432a5189cff4d9b8f49603e94f)
(br 159
(pk 6 25 0xfbfe020de78edefd5be7f90f9e75bdc97083e1a0dd7e47a651ad76b2678a8ba52a5574a9c24e4a689c9e97)
(br 109
(pk 8 38 0x5c844d8ff579b59de330f9d61765e109b0a4a679db7c75cf8700d569b8c3bd715727ba4c23a5b294df5d79b987305f9129dac49d618473d893f99b8dde62735a6f69849536d9171ccecf3b349bcf1b173a170973d101556c8edde3326ff842cf1dacd69ff9f8d73216094093c539ef6a166ae70bc2da63f77ba7f4fd67a659b2e6690e4bbe1537fbd0348e34acd0e6e8eebfbec665241cc7a50643dd5b2cf09ad6ab85c6254274fe8965425fb467bfcffed1721e5c3f3fb7da6760c7090d9ed343a5dde9519a784d4b8dbb8efcd6bf7e7484832c2ffd6dd3ba431dbb92b4c72ab579ce7d2eaf6a1d44bdd1fb7d4cff37)
(pk 8 34 0x7cffacc76ef3b8fd13f5698861ffcfdf265c5f91ec4dde89cfae1abf0de106aad1393dc5caa6ee37e824a604da20944e818c5de2f81e373f7fa7a34087ac784766b553977b9ff815c60d46825a61729abf0b15727cc984478bcf309c50eb99fdf8ff03dfa63dc485cc9e0437ca9766870eebf0ef88ba36d643c5da201776267b1fd37d1e990bea35868d7c68d157279845dcd6c90f391b835549e53511750b8c2dcc12d71d3f8dbe159a643a5904a85b2fe4471353c2ae22fbf42f30ff9ee36ef1b22f3caa1a3b89a091bbfc36e513957bf09a3f9d9081df77cffb3dafda0bc84eecf1df2fa404d538bb9bd4e5339e0442ef305ff5c67537732151336273b93c4c89acd35b9a271ba50cf77ea2c6b21aa39a9a3412e977e7f97))))))
(br 213
(br 119
(br 141
(pk 7 26 0x452db4b698c6b9c2e6d4cb654e830e6be4c4ba9a59854ffed23d5faa862ba696f68d936ee79bda6e368dd36b9d4e7755161c9bb64eeb197532afcf07fcf0fbe41261e9951528d53beb1fbfc2aaa1b8342acf921b3d2ecb81797029286dcc3b98907aa36a1cdc7bfacf21c7b1f38277cfe2caab32a85bf8550e7aa4af49679dd348ee373963c397f8d53)
(br 146
(pk 8 32 0xf38a3153928946c8a7b5e39aa875742c1d6f8e62dfaa74957dce370da960c5b58a0c11d2b90d45e6425b8aafa4892963437db8baeb1dfa5fd02ef2a0eafb6ea275ca8967c834bdce12d5fb05cd82e6204fb8623621d76bc5508efd4bb92540452858c442734d8c46e2e9239908dea69e6870d1cbeb3f05d065d4907b14a10db6e4a51873389c875786e2ea740cb66fbfa552b90d07514f8bd9f5f62fbdc62251b199c8270e90ff8a42dfeaf974fa92373741a8dcf)
(pk 9 31 0x10adb6a92870bb13a488a3fdf42b5721377b84b9f397b45d4bbd22b98c43a0a949fce462f37b4851e4ca4c7e364abcf1bfe21fce371f248c43a09c3e2d8d97d3621cf2b8644dc79baefcc3c08bdcb20d469b65f3c1498ac609ceb494fb65369689e7516dc4bdeecf4935a2fddfbeb7ca4c2b2e5cef44a7e8d0e974eea4e66f6b4ff4cf4396c0aa2c48dc76837bb7cfd89ded0f9f524361d2e91ea769d7e132b1a97257e2aa65cb3c7e348362a1c85a7fe7d1dbf45f4190c8f77ea2df253d2ea27af37c2416dfc36935998f128a90c7e7adf49024be199a65c9747a6cb2d357a989b7f162c9b471e9466219c848a56c774255d8d0b23da9a97530ee55fc4b25e70fe9466dbbdc86a77d61551157188be937fa572d9f476974def9675e1cd78f842318aafc387216da5d41e785f2e8da55d2efadfedf0fa0d25cc09c4a6216833eae749164ff36db9ca29fe9366e3480bbe1bff8daa1af248fbde9)))
(br 117
(br 151
(pk 8 26 0x106198e7362eb4c2f8e80906fe3318a520c67e685be9504e43b6f9a37d1389cfe1d7d67aea946349dc4697c9be7e3289a9b3705f122ca55d2f721b4c665b3fb926f3c1ccb874d67f2ccd83573a4d88e44dc7b1272a0d4bdee3e12a8abf73ed296d73462d5d2bb6e02ebbec846e850e9ebe4726610f54325cfc171b90ae9ee832e8fd6c4137da8939506f771e3f9e29678ddf28544ef73cfed7d6a2436f875fcd70d1cc427f19a5d285c6ef69346cd91cf57d1c90e36ae572d3cd3ca111dce794e6225a5e851953e0bae83fe618a1af)
(br 141
(pk 8 28 0x1cd109f3bda176d50702894122e9576d25715736b90bec78a47e166318fd91265fd70ec87724b5e6cc1a1288f8a5d4a76320c83e9850a2667209419cfcdb51c8bb2dbe7d0f9765c3ca167f10b93ce0a61e0bcb6f87c61e55dae7304f466c21af0bf71275e333f94e9c3992a6c55c04eb7ba0c63069c54ba897644b5ef6a10f8d873637e8be83911de765974163a9b53e98e2712eb6a1438cc7173174980b7c3e15223e71b54bc4b7d60db18fe88d3b81314b0775c9b9705b8f43c18dba17a09ea95e67b333ca8329abe1f79ded2ea0e9bcf21c4a1b0fa8886bcbbd452e621933da7349b4c2433afd2e0fe79b2b1b81369abc12409874cf9731eafb93da73679ca5d6317076a8f435ac7f2571efac36e1acc1aeaf367b2c6337)
(pk 9 34 0x2e3f8d8f68bb2c3a7d750db5bdde6039cf52d67e8ec3a830b25e2742f73bafe938fdd421ee64aeaa2c4842ff13f13a94b3e1c89cd6834d8d99b7ccf06fa8f89325c2e36e596a5f5e0bb91f987a1c4b1a4fe0d52f7b46b93658773c55d630b18a9c954513e68d641c4fa6af885e8e44a86a92e3fcd92bdd9adf0fcf8e3e5c36f357e79e79cb34dc89c94faf37c8cad312a2702597b55eba21d08489705d112dd3a0ca72ae5d69bedfa3341c7ef721c4e1607eaad921e88e3cb4511975385bce1f06b182ff4522272f7365f024e655c44e5f5d1cc7e3641e9a13e87c198befd6dc3684093b699f43fe60b34e3b172161dee1f04bf4fa4319bcc654da5109895f8ab8e99af46b669087ccd9718d7825c098789eab887d4e7d7d67f171d8fc1acb189eacde61b4dbf4dc439fae1e85aabdc9412436f8dc433f0edccba4cf3f51a49ecda3fb3f89dd31e1ca72df33872cabd4c39093ea0e75abe43a98ca310a75ef48716d326d7394424f2987ac69342b8f3ac11c55d062d989265f25ff4318722fcb316f5a612fb1d9289738b72393d7ed787bae313f4212ee4a6fd6fb5c3eda44f9687370fc7453cfe9)))
(br 123
(br 106
(pk 8 27 0x58f699798cdb52c486960e48bda8a6d110eeaaa64bb9e6956271dcc4922e0bea689dff5e7faae10273ba2ed17146a0dd47e41d795feed94db0a22849714d66a6e600d9a774142ee266f525cfcb9ebca2eaf28e78986351258ca89c432615721e833100bba3585b3fa0aca84c9724ebb275af7f84a02bad94d80b5e795c784b7571ef349dbcb84b774077a1fa14fee90fd1e6e2105d25111084b346e7daafd1ccb6a6b32ad1175e80a43cc7a034d8c6091bbd8853214d8281e5dc44a0489c02e63fea12d512c84d44f537845853216fa6d4e0223f0bfbaa5525faaf1b825bffbbfddfed)
(br 186
(pk 6 27 0x12e1626f082ced2cd4fa453832e9d3b217f5cd66bd53a7fded7aa730b088cc2c62d91bbd1da9c6335b94d3acff19a137d0cffaaf701c37217fcb9fe3617335dfae0bfd4a89c8f51)
(pk 9 36 0x129cf094cba6b0babc3663f7c596f8e6663b5e77c85c36251986c2e4b1503732e0c6634f4e11f1ccb9f0bce84cc22978978476abcfad902a5487a4055d4bbcffe028c336a65b2af91e5f2748f9bfab8ec5f2ae8579da58dbf5bbaf4ff03a4e0939b2e938fc765b04e317dbbd36531bb2d28d26f80fe8b28499af1f3ff87a9fe3f79d2735b2e27097df3fa21d8fdd4660900a97ff010fd844760925f2c79f2fa4b375ef9d74b07d64b3348ba3b696ee8da022a3a4fe880ea43ba612d8f8d289fa6343364a97ff89693194ee319ac62ef1bbec768ed29092ffad9ea4cc4e755357b0ba45da275cb32d49671bc4617a32d37d4372e2d430bd929b0da9d13810ed086e74c91f1eac8b3fc842ec487c3637429362c6544e5966b09c5fe1f6102afafc77a5c79d2fd527fe1504ba77d1e7ba485fda1985c154a0faebbdee2fa6c44e86174bbdaaf42e68ec6e16cb048f54ea81694009cd2be45ec36d5c84c66f3bd0960ad9022fd0b550babf53e10f5cd0a4ee247a8a27d7)))
(br 120
(pk 8 28 0x136a22ceb06bdd3d54daafce5ddf23b5fdfa2f86c7b247501799756629d4c94761714ff4fe8332d0bb8afdfdb4585bf62d2f6436ef1beeeaacf64f3e5b2615b1b9b4580bd00bbc9ec78073c9a753d33ddd06d353b7d5476be64c4f0a5dd96cf7545fb4c0488e1347458351e678a89e26f10164b7f1bc4e2485dcc8786d4ed31b90a4ef93bb3527fe55af3a99755fe093fd96447a23a93614268e98f36e2ab3297fb91e9329391c4086a34e3270573dac6b57857bf)
(br 161
(pk 7 29 0xce0c5d2e478ecba211b778e66c17f76b1fbfd87a8308b9a6e4dfec3246b2cb086325c341c6e0ba14abbf44c49b9f98c2e7323fddec22ae47f52e90bbf0e8684db9c9a78842e953e86c6ecd2935b0b5c1a996ea342c8bf059fbb8e6a6096d6f3af14f2cfee9)
(br 112
(pk 7 23 0x494bbf4367fe1771b9c8cc85c54e1352e5d731e8e9fe3343a3c4bffa78844385eecd1ba9c3a2fbbc6673cb077268cce45bfd25f598c4f748dc36ff5189c37de93d0e4d74c98ee53efc89cffa7d7145eb65d484ff52cd6144ed749c8f27b89cd78f526ffd3)
(br 133
(pk 6 25 0x21c89ae76dc66150ff48a725faf43aafc9ee216479fc1aaad71b86ce5138d6590fbed36aa833d73)
(pk 9 35 0x21a884f8bf591a5ae7f43b981de93cac4db75ce5da274e13921341b4d0894ed288d8314b5ea7073a3d3fe57e58c69924b0862fde9d91764e27f110c02660744d9300b26af7ba9dde17669e55d223b09267684ba24994c380403fff20ec9aef0fb904b5df383bf3b65abb4d9a3309602f390a1d0dde43c4426fe84d1b21e15e815399347826bdcbea617f10eba65ac016b0d06d9a0cd0bd126ba176b06a64539085de63317dde85624769f4e4f7abdd9a93ff6b9fdd239848d75f2e14528735193129887532fd12e166bbfa596d3757a21a732c76a0dfc7bb2df18dc472b9530e929c9bd168d0d61cf8a4dde859ac4bdd44baaf175ef5309eb8bbd2e9b21ff108105bf82f5ea877b4d0eb9dbedb87c3b5444b45fb4da9a8303e0a55f080ada951097c432e41e6f49a67f5ce1f669dbd25c6c74a6d08242dc49e956fa9c3e1b933930d7e2547861e97a93bdd2e6116cd2786c081b7a545f225ae74d8c412d977e16a6a5c9ec4b345f1dbd34d4d2a7324014badb87fc4b54c242f77d92b8858c6a73957e9323d2a03fa1706bb8ef0cc5cf7ff4d8d7842c591b7310fcb1668836a67789cff37))))))))
(br 199
(br 119
(pk 9 42 0x1fd373713b8f12f7cbed3ffa3285eafa88c45f39d74cb12ff3d2e89b89e0d0e3d92a779beb3f74deee3468fe172ebf52ed9391e9775da6044853649fdd14b1913eb9e88d374cbddaffea48b0e479ae427f3bb8dfa2d29ae7fc97d248dcfc39bd468583d84289c4314b1ada6d2a937f4c4ae5270b8d225d77b9993e3e290dc819f4b19998f395fbd2afdc616fed36f8fc7a8b0e3491ea6364173ef379c629b4c9fd2b7c7e0b7253698dc6c527243c37530d9f5fa17226e3cdd7fbbf58df59e9751a4583cf06e92f452ce4a5b2f753b4d152b98f1a545367ec691eaffda7b5fa9744e1a05c4e373b96dee722f963da99087ceb0596d13bbf1573d4c9f4a736d3aa25c5c955f18bda8d719ac5d164d8637b8fff51ae4377a7b4946df586f54251bd333cbe699cbb82e5985de835eea77d6aa8d0f8ce48774b441bd50b0d9e7d318a650eaf974ee6f9facc19bfb1e6fcae1b8ce348767bd0ebf3b1215924934a9924374bfe4d)
(br 117
(br 151
(pk 8 31 0x4b8dc970de6c79d64f7399b5fc052fcd9154a1bb2e1c4a79f2e88529b5b32d64fef91bc4e843f9bcc8946ef4fa162679e2e8692e3e36e437480b4d48edaa54b6afaccda2197ec4b5dbe1f0a7cefb174a997c82767d78daa5cd0cb9f214a716ff51b451cb527bf5798a60c7d0a589db56f90f4281486e94e736abeafcf573c383ff220c66853e7e43b58316b09c0fef8ccdca228a552318cc6e026b7f2bf41d3809fa88666877d19744347497b18a88cc1a3f1573e9ad7b28279b1289575d2020d3d02b8b8f10d136a6cfa1f5ce09d4fa616ecb7a43c1aa23f45f963f3cd3a9af0e2e214f765e79f846fe11bbe50bed)
(pk 9 30 0x5105e5c1621fcf44ca856d488e4d087aa4d0bd9675c44da9577b911d33f4be2c9fd0e08e2fbe4a455fa4a77ea55eef334867061e8be4d3109aaa977ba0d743ce95ed0bbe5a74487cb551a6bd082e3e578105977095455d6617bf43365e169a0dee954b92f5e7d0feb809d11aaafb2c62fd74a0de7631ae0bdba51ae85be7f53b12663fca9f409d0736fd033178536a22f96ea71757c198fceb7bb4d555f015ce1716e49739af89ca712ebe68421b13b7f17eabf59ae979b129b1f9c87cdc4295010fe8476314c85e856d5becd17ca69417d9adaa6462b1bcd06f3be5361785eb64c354014b1384ac22c627a17b351392ef3a9b7caa6e05f102662c72efa198f84276a7fd0846632bf5b57b92b7c3e5d66a9c6e2c5c89ca2aa9b4b5e0cf2ceea885c043eb3520121eb3ecf308755d0f8bc4d65a17e0bc34730b9e0bcb8cd02971d82e4d223a6596b199eba7f33d4abee661329859be6d755250e6bf4d444ad77c9cabe276b))
(br 123
(br 106
(pk 8 23 0x3bec7060a77371ea72e0391f9a022e97980a071f8ca47b89b825d8f092e2ae32a345a80b09dc0a3112c5e7561173fd86bc2ea9b084b73aa106ef195f87a5054da3462c2849b05fffda12c4ba23bf0f0bbff356301407a4973701de95585fe88a140a17bbdd225374d85c8627264bbb202b7d4ea692032eaf71ed771bda7751ac257f48fdb2e289c31bced96f896afc2ef6b0f5fd1fa536c8c625bda313b82a2729f08bb55d45d3f57a6d1b4401c8f513ec94d92f4e9ce171cdb558c6ec28431bba7cb5f88ff693713b5c3361218ec6ba3c87bda03b5352939e48dc9cf9b54c217256bfe9ed0225627a8a631f18b)
(br 186
(pk 6 24 0xecdd1b90a55e6759742d28ecfbd2d935a6c426dc7ffc731b0df8c4241b99d6660ed2536eda3b0b213e95579d4c0bc55fa1b2141b2c2d55a58ec6d02f3acc07527ffb5e82e2751)
(pk 9 41 0x9243188ddde2f96df6994a07c83b3397a43f74b1e74ac8d25b7c86c2f85e8f7ce2cc2c696aeafcff733eb654ef717c2e47e10dbba1098ca170bdf1a4cc36acc67842b1a2352a1002a5e970d0bfe6597f08535e77a758111e988cc4bde02d94a9f4765d7185d2e319adeea74d90eb8ba4b44d735e885c9c12e1d7359dcd74293a88ddc7fa1f809dd729a611624b6312133ad4e319ac840a47bdd270077a3e1b7ea54fa3b0ba5cbae3af2cc7e0d26e02ef538beafc769719974c324c35ef71f1280a34bf708a9082c5c8f5274b5e270b510984cc61a50223b70f2db243512ebce97e2251b5de7359b573ebebc25d1f8ed2ef77eb8c366ba153b8a2751f31c46c1752bdc7cc2b13378c4b36f92d90a6eaf0b924ec1725798d9c627ff128d2c26615eb31bffb8c08330557e7b57e774b39979d3625c3befd0b29536f97eb086dde177d9e8596caf34a10672e2be5f34768c5631bbf454218fdee42fd6159e585ea2990b47f50145bf4aef198efa59ecb847abceafd4cc206dca3b1b90a5022c4bdd5e89dc4a7546f858d2c24a056663c842a8d7baa86fa50287ed)))
(br 109
(pk 9 34 0xcb517e83366ac6588d2870fb7ddc88efd43b2d739964d0a68cdf22f6ee36828c506d4d18626814feb9c55c3ea488e2fbf70f48d33fb2dd49eeeff421709e4b7cfb426b646ce9af3a59a74d7f7e14bca7a45f217e8cc2eefc36ee040b785663b1fd4c844cd426d9e9718a69e211fd07fe4e94906bcd2a331dff8a63b871b5967eeeefc2e3b8dbaabd746e6c8f6e10f9b5ff963daefd4ff2f8a6843b5ffe63b8107e4bbf4dabf3c1d8f993e7fe19934fe0ae790e15218e5336f8bef93f86c4d02243a57ebe5c243d16b0ba6d0edcf4189ae36a6bd899fd41a8701cc243963f09b4436eed316250bd721cfecb015667f0aa99f416660251014f6b87c362eff8a79e171bcb91a0ff536876165d774f3c2abc2a870bdde25bbf4bb5ea80385de9b6fb2dc6d97992817aeb2dc7a0ddffe2ebfc6cffa267fe8dca67ea12784a3741fff4a5c2c976bd573)
(pk 9 33 0x309248528c42ecf7b94ce463617df544e2bf2686c7e2c2f06c0a9b6b02f9e4f6bfeb9abe6799f842e2fabf19abeff02bb865ffe130817aa5c3ffd7184397aeab44ff2e9eed6a29b659d7f4a2ee3ffaa787e620f9b8eee31bb4c0a17550dabe2c4dbf524651f9094de6c27765f5cf6bf9c2afc306ffe25ecf39626fb44e17624f31613c3f2e1b3918fb85efd21ec2770209a89cd63b47fd5fa35aeb3caaee13688c435f5ff57daff27f8599747a44b99e4b9b888f8408808e58eb8577fca607fc1f5974a5d678c6486ecb268377cbfeaf90f2eb2d0e1a4dabec22ce5fae67ff493754d732047c96b5d1770b4c1acb397e94dae02cf70c4b278587eee99748df34538d06ca63767a5d5489c36cf57dae4f515573efcfe4920cda92f7011a708c293be476a355cc2f77924c6e3188ef9a3bfeb4c4a02d6155cc9a317e83455c88e9384fa2f9f38ff9647acc2f6cb88ed698085508fe6e49cd65f04d59b98d9c637efc164fcf33df24a4369a344d211ba14efffed2c65d6bb3dd23faf)))))
(br 178
(br 165
(pk 9 33 0x1ded61d4394928ab8dd9600cf9e71c7a85e88b9cc909a1c4d3599744ea9f35a9ff32fe53ad78ff53d200cfbb894b6098d1ac34fe12cf9cc430239a7cbd8b1809e50eff8ed4d92bad5a6cb03c80ae6e530f014621d187e6a4b2ce577125f6328c5ddb55d1ca6ef824dfa44f9dbd4729cf64e9ef3a6bc73a2511ad4dbefbbd5f578fcfef96d12a96cba8dc9a00bbe78ea7561e776f9fde677935feba4ad601151e95780e3329253985cff75022d70ef49f27cdf29057ca7303c3a3701d0e31a9ce597d22c29ff21dcdee1d2e8342c9f0354aa7fcfd7e2bcc42f223aa8fe7ccd18abc7ed5ec6f408bdddea743b882398785c63292eb3c3a371fef4a495c43a8d77a9d9f96a2d90b13536720dd7136f5d42d5f8ed0476c8c6f35519a89cb3d4e12d321d3f9eaa94a7de6d6831d6148558dc443cdeab359642629f329c34c31f80af455c8552f219edce38f0506853495ee1d6b0f415ee3f8bf0963f32db50537dd322ae3b5b71f8dc97a99af7ab3e186a40a3f7d9484d52cee83721b35eb6b8f49e71ca93d0e9b49453d25395755a3fe538546329fddae16433d3fb3c650bc57e78cdeeaad6e91baec5)
(br 159
(pk 8 27 0x35a1e498102b35d217a9c0f71a3418136c9af4dbd2e9295dfb3c7ca9144e3c0ff888eb1cb85e49c63d251430499e4d8aaf82698b3e340dc56b97218c66b6c85e5b06f576249bb351135f6a5e7fa50281e99ea03895cdaa01efdc87eabde7f8fcde0957d1a5d510d09ae91d85e952d90daeaa36d10db6e42e5b3493ff5ceef4ba0c8392cf7a3a64b5e7c32814b609c62091351a6f17)
(pk 9 35 0x2dc51ae5b335c99a7354df1462430ea34d607ff8e7e50b26cca01f357e5d77e771f616179b03dc78caefcee2fa34dc8a358fffe437b81ee64d1dc6ef47a1a1ce7c16de26a5721b34fed5dc78dde1bb34fc79b7a7c0443b7a904e3157e0d920d33e27e48dc431dbdce54596870eaae69b59b3ce4a2e4924bd770df434acb77a6dee724dff07337fe77626bf04fc9cd398c7fc924b43bbf7cb2dde9b0e8caf7396b7d96fa8f31fca66c6cccd7398e7be2f64f9fb12a7713b9c89a09c63d239bedee311ee8349ff90f1366d5f0b9845d27f04ed6a24fa991bb6e75870bc4d4a8b2436dd4bd0a17a0f34baaf85cfe3592e52fff43cd90fb21724c9a5d4ca90c5ffef1489936457fc985d5f58d33c78e675ff1d0e6ffea5d3fa2868166ff36310bb654a1d111da7d625eeff57cba178741b15bc4df5ef334deefefc6f8d3fc9b937a175acca45160066c621626abe8d53c9bbcdeff196499aeecbcf09a379485d960d1f974f5f6a7ff3cfdddfba46e1bc6dddde17a609)))
(br 192
(br 117
(br 146
(pk 7 31 0x6f21b2faaf70ab2d2ea2954390a2e332c98734d3e202627519330edc89dac4d15509ad973621f3012872d9647fd34abdd367bbce5caa4d42cd1622293b0964b742a0c5f42a7fd25409cdaf1450988aa87cd57b0ff86f438bbe865554d9d8cd4d858bb0a1d66314a43886097985ba46242954bb69bcd67d7a61cf)
(br 141
(pk 7 23 0x4446225fd49a574198f06c54e6cf1a4761d7528e69f4f4d37f1bc36666f848583b0b92636de53fb4ba1d3d2566ba85ecb373da377d6a21609439cd50ec19b9bfbda296931f9e8b27f1702eff663f848ff968331e4396455d43f36a0dab90ca43be959a5c0466dba526c76e3d06d34290c2a59251b1aba9e1a1)
(pk 9 39 0x6f1f8e617cf2dd54656f8fd336252fdbe3f57cb749dc90c7a5f7b9e79a1fcccec17d30e65d9e3f7562462aa393b07ffb3eaf9e9b8b63bf68fdf627af34aeb279d799e02165ce6ded5790da6df1b19be6f6ae82dbe8700f52cabce5369e8fd5544c7e1165f49762437df4a39a4c66aca149e5cb3c5c726e4bbe874de433359e171b0dd0813bda312eb35ab90cfb5e6790abcec1b8cd9ad5cfa75acf7cbad2d3c96d39d5f2118b2c292cac788672663c3a6d21a5108cd456ce462cd30f028dce135c3c2fe76961531e77433afc1ed23b2f49c69097ce938d27742a63d1321a739b4218185d65f27d128dce59e769387185d6e259308a559e3b378d22c6bc3a712c96d668436250da19f8a49f2584bf691e5f58ed13b2d660f63f9b5ed42599a5273652eaa0dd9f13da861d31e04f68b29405df369850c4344432e617f7bfe4b848de4a1d97513bceb325426dcccf3a7d49666271f84cb1530c38744a522516f43316212fd0a92a4edb88564aff8a4dbed366a271fd10623b010eabe153d4a2cd0e31a54d9ba9ce59ac4a57394693fff8e4679e0b7de9)))
(br 119
(pk 8 27 0x58dbe9fb77c868702c9b452ef339237f4df4b9d81d4a84ff7f3da166e2e849fe7fe921cdf72661d8e45f3c59348094381eff7ba0c5edfa955f8cd9e43ae0cff5b2997b8242c9b1b2a934e4df3f67b98ff1505ce40f3fa7d361d198bdbdcba0b8746c9f4217175b3e96244cb78d79ce65d1a5036f9fc660521fd0bdd7fae199b9269f4d875b2e3517b5fa8f3fd5f0e49e9887ff3fa92be99e920dc63af4d362e27)
(pk 9 33 0x33d649334c6d77f45c4d4daccd5c6c15f6e7b59de58f9c6e2ee16586634b6e7d1d85c6e1346dc6a9261565bcee35e0bb096dde1b79c4d1a5ec4089306933972da1d66e6af6189ccf0da27252ca5c26d5770de6419c3d10541b025b61429667ce2f3a1c9f9751134591fd4120b843cd713974cceec2a21b8e5ac9a951d82f5e134246b3b8d94e4d8278d5f3fbe06f8cd62699ebafe1b9c93e5d17ff05b3d3f1a1bb3dfa71d7a6cee6fb957c2d451a093ff7ed7748946ba56ddde7d7ce13f8a494ccb3171ccecfb29e58726dfb2e3bef89b1741b64fec2718b19948ec6c870d8edae6152d6217f82fa52efd37dde88fd7332dde1d14b2e9ba4a75e112c2d36aa74a1439b884eeef3e8258477ed77e3a708dd26ff28bfd8939526aa33358ec36376fa54b85dfa4d3a485ffa64d82ad76b77e269dc2f6585a1dd39e7185d9e3b4ba1dae5d34d2d7876cf69bdac2370da7c026909b2e430a82e67d5e859c23706d84b1134f4b7bed334e1c9f0491f5e0de7897bf02432c270a14da55be330269c2f79bfd9e1d4bb4c76931375c49f7ee4cb0494e594237439c8f563375c6970d909ff0e9497eacf733f)))
(br 165
(pk 9 28 0x1287506f74cb585c597a3d4da9f3d1a2c868d6fe12d3d96e91e9644d49d0ef70baf5962ed1557b4f743ccf519ec95cc66c4d3c67fb5fc7bf28d14f4ff843a5278d2d3ff2ca145f3f85d1ae989c79c7b0ffe7e0274b5e1ed4a86f329418c51aa77bb3c2e0d3949d0e21f7c9e5955ea3f77289a7d2f7679c9f54eaf530f49a73556c8e643d4319ea8be53984daa34bcda7ed3e8b3da36250beb817a71742e2ae835ce20e1c2af94db4c86dfa7ff7485ef341bdd1159a2fd2bb5db77cff8d2da82e25ff4af4ef34da11ca95ccc25be5aefe10a0ccc86f73f9650a2fa9cc45d10ffd7853d2e46fa1c2ffee9afc330b9ea573fabc2f7d0654a36199fc95d204336b8d27fcf1fd4e29fe4a17cefd28529bcce9fd12ba5089e7e74d395ea2a727bdaead935aaac7de939630554fe47d9b29c4f3fcd8ed510cea94cb22c591709e86e90b77be47fae35d28d9064afee9b539fded3694c7e852cb5cb749c5f319f)
(br 159
(pk 7 26 0x1c8b8ec8a94df4784bff2e0d8b22e3b0edca34f5b72691a7a18934d683659740fd707eb7a5d789c72a6451d895ef49ed34858a57b9d6317ca0cfff3e59acde537ea0db5799b118ac9d32a65edc58d986c2f9c8b80b5c69426b9744def3fc2f3e14413a3536aa72a17b5969513b4ce53c3b3da944a5f0df7e0554bd2717cf45c89b577ba6d8921a55ae871dbbde65dcf)
(br 153
(pk 8 20 0x113f51757c94fe165322b78ef3e8d14de9d4e7bc9f3780b7ce517a43fa0d366b03c4d3980b2ddea73d1745d70cc9e8a954fa6cc3374b16b9e9f82e26c5751ccbc39b112cd82e0ba55921c591e8d011285c3f330b7189ad941a353cf31da55276dc5f7b89e2fa348f01006b34535a50bcf8a64a5925c9ae3679c835fc79e292b79154e3f7bb2f4d964e476029536f487f177bbcd07ae84a267b7a7c764ff68a68a77bd01d3)
(br 141
(pk 8 27 0xfd140a4aa6e3368be830bb5c2aa273068a64ae4cf0bcd87f534d85e35bc7739aa0e54e6e8ca44c3a937fcf43b7cfa3b7bb8da6f346b5bbc5dea17de93cf326d0d06ef3943bf70e67fb71a5ae14caa94dd699ad267ad5e2a576bb8d360d27bbdfd1a25053aa2387b9c5257f3314cb34a360cb14834a25e8d278ba129ca64a7bb97190f77b2cf4b11a415172784aa61777f682e698ebf7218b34edab8dde43cda652827188cc3bdb8d269b7bda3fef8953d8926c9507e67d39ff)
(pk 9 32 0x5385885dd2f7428981b894ab5714b6a3287506b9dc6ef18839c9ecbc6130d40dfc65b5dcc9ec48fee42e873b3abe8d7213d0a8b913ff90cfee979873724bdeeb21150af948f4f200cfe0225f138ba35895982fd48601e3799e8fdd2f777b6884be1645c6c097c57bbbf5c760f6e3679ba43226c4ba4667d9380b177f49c62efc2a6f7b90c5f1dbbd9fed02e026b7579a9c5f8a437b8ec9eefcde17a637ef8de9b399dddf8ca9740d96833754e43113c18caff03f5c5f6fb4c9be36f429ade726ce65cee3b1723cd79f779aef5d47e531fc09dcb8d3658b4ccc334502391dcdfc6531fa7c5815454f2ef1fb9e90ea2f4e7d218bed357ddee30b397baf37b8fcf5d30e3ad069f218ed0ee91fbccf5a6efdee334f2c67a833789e7bfe749cc744faa27f5164ba7ef3a1c43f56b12bfea739798be97e7fa182e72a5fb6e9579ba6c620e1d6212f20706f75fe2826d4a9da715d455df28749ffe753593fdd547e47b8cee8d4fe588aeb4fb8c7e0167d3d96ea4339459663ac1a79c8755489ddc2d1af3a29ac09fe9741a5f89f3e5889f363fb592ede1ff489f1a74a5c54cd0a5))))))))))
(br 87
(br 199
(br 162
(br 165
(pk 8 24 0x2d429b53a65637b43ebb05f3cf47fa8a56f9faa9f5a6920b5428a8193d0ab306b7cfe7d0b87d4bc0a461fb38ce2f0b4ffcc87291e9ff78119769f3cce99553d4f2d32d1f50e673ff79622589ad61196a143ecf4d85cce2c2d0fba99d273d0a169b29ce535fc5dbe32d6a51e726969decea716e2cfc15ba934f74c2dd0ed33f3d8ad017b42f77d5770fdde2357e521b4ff5c0775014287e9e173e9fc673fad9f)
(br 160
(pk 7 24 0xaae9ef2c80e25bd5dbdaf941a8a1da64189aa70b6fbdafd3ebb925bd15df926bc876b37b21e066f0b65f5aaf8979b11d66c5d52b8d25a8654ebb6dc5b17fbd66f6be508a42cdeefcd68f1245f4f00eb50e26cb9d3361fe244f90a9fde03a2b8b8c4d35bdaefdee6f0b7f)
(br 120
(pk 7 24 0x1de5a2faed4e67b5b7db715964a7af12c7b0aaa33c93df4c92aa0bbb8cfa7df8b744efc9e853d1daef3dc9602e9a5127bf679189e45e29c69b162d24e7b78de02aacb77cf9f20bb785a1)
(pk 9 31 0xba4e57e1c0aad4d8b414dad77fabc3fcb02aee979f0fceeefcdd2d527f31e5bb4b4f9bcfbd251b301d2ef46bbdfd4a32deacc08a5ac05a8a10a85d0e02df69a58acf09aff4f9ac9f35a6cdee340cf9d36f9c31727cd7de35c391e3fa7dfecf7191eef9752438b01ddfdd8b34557be4fdc30ab2d06970280e0277e9b3816a845a2a7ccf54e93a62aeca2977ecfb5cd3efc8f01d0e6b085491e3f6f05a1d367d77b7c051171ad1742c4bd2b9bcb2836969702a1c07670ad07259fe62bd96854fbbcda4297e053d4aafc63358549f029755230542d2e1f77a4975fe027a772d11acc34efcefd244d31e72bf47ed73bf234180592f945a1c172e3bfbaa85a2cc63d1fcfa507f5e774977bdc634faab3a787e21dae26986a42c1aaa9f3fc7e2bbf00918056b77f9e08d2bfc0a6b4fa5dde835567363c429cb23d3e977e8d6975dae9770677cc92e46f93d5507cfcff773bdc7a888d54b506cb43bcd3c79c4b18a157acd326b7cb12bb3e52e3e87516f9dc87e33ea4933de5a4d10a485c594e9b23c65278fdc685779dc2c465a9226e7f5))))
(br 141
(br 139
(pk 7 24 0x1efebeb189fd968d3d4da98ad542e678db8ddef6bfc5b1cc45661fbda9e870abdc3faae90142222171fa130c1a7f0d94df2873eb7dc68988d6f3a8de9836f6f133c7c6f0da945c91ed92ce7ca36eb45a6d70d761739df0a8b47d2a1c5a0887eeb188b73c5bf59d495ac218fe2d2fb4fac7e1f5d1de7ecf921fbdbc418d112e9a9c2a0501c05ed3d2785b3e1)
(pk 9 23 0x35bb12788cde3fa9baa34bae30b493395f54f4567ea533c6c763fe0f95f3146b1227bf85b2c53fd015bdc6450bd3058d99caf921d94de877ee0141b5708af7a02e10d8b4c4defd1cbf9a766946769ffc2885b181ad6671f906de5ecb369514c2e050685349ee9cb118c2ce6baf45129bc586b737b476bed0a924f11858cabb6130cde78e693fb4e1899c6b61257a0d8b99ee5c423a23f497fb4dd2fdef184fd0f3baafb8854141a6d7b5c45b0217548c55ca44f1fbd22bdd9ec23f3b4397b42cebaa2aec3110461b2e46a1dc49ed4d7b404627a6328aabdbf223d1af69eb0c330fded4a7f49308d85ecc41bec8d850eb37b9f22cf70dd31285a343b252ca3456532318df261f48f47bc541a2397fe752355f42be5444c3068b7b49e02255d44cb3f3e5523ade997145322b9cf1eff944c56a1))
(br 153
(pk 8 28 0xe42d4e4f77bac91fa5dd2af451eb995f9ed319ee5ac72eec21af842d0e955e137a67741a5f302a5cded2c92e69577b3d9cefc84471389584ce6f7f113b9e30468d0a9753c9ee7915c8593dbeef378fe8467af4fa4b8c4f89c5d1185a54ab89badf89c1a02cb698bb5314e644f4ef74f9eb0bbc9e92671cf3f5c72af3ef8d321692428a77ea2e234e7a49f4f43ba8f5f5c64f96e9456df6153)
(br 159
(pk 8 33 0xcb42676ba53c27638a0d0c5445f17b1f3e8cb522e83043c3173c6753dd98634174f10f48c2ce42f4259efb4f6829e7c667cc8cecbaa178ce5217bdacf19e14cfea0546a0dc6b438e8a1e2961718a145bed55922d07e9c6c19dd27088bd95aa22b1b8fcde137ba142f18c3617212d67ba957da461569c4784291f1c48dd50ac490e9dc786c6507debecb52af6e7894edaee33fccfa66999dc6d721c17cdac5da10bcb9ae8d10b9e03a647c94231b22a1e45c2f683c9afe631aa8cfc2863f2174a8aec9ee3727487293ebb0a48c62f8fc9ee92389c2111a6cfab5d272b1a4a0dc69753034bda61a55b74cc4fc62df489e868710cfca4177aaa79ad168d9e60ba569a5d9c69f99ca8535aa9c8352e7a3e7b5a7067b73c89cb54fbf)
(br 165
(br 121
(pk 7 21 0x67919861f5d8b50ca7a243d36850ac5a94ba6d5df78e7244f35d511f3e77453ccee179dd1bf01c9ef4cff68f4dbf21e7df19bb818d1772bda48fbecaf3119445ea70cdc46c33022832133d11ee2967c53d18a53b98a3964ab42d53e594f3f14e46836fb4d0aaa5a9f512545278291a874d8b)
(pk 9 28 0xab13b868d3943eef337336ba98601e23182a1abb3cc96f901d0ea24552993e6a9de67817ad67707fcf57e52876b4c909dd551e9236effed0b1dcf5de02993dc8dbe18a5011888a458a5e88bb8be927273aa0b850c66b8a0b3de1d08f75dc2a877b85e31bbf2d681dd1e66b48619b4c95d61d66e22f9ca9d14851388cfcaa52bb4558dc47691eaf9970a3f9f37cc30fb13679ea6d769f21be51a0bc34f967bb9968a2567a9dd5963e455a7cb36426fa3ccb9f3f0cf523e8d419dd362fb7d769f57f5f0f47c865afe2d67c92ed96cf451967fbee27dbfa34ccf719a7c8f51468a7a9690eb2299b1edd9dc7f432b129967e3346aec1f83d320d9ea72d3abba8aed1a9f17117dc86d37cfb49f3bbda171996a352718b8a1deefa12bd3de2863872d67b5ff91f55a6312e8f74667ffeaf9c6340701068bab40d9fa12dc9554fde6e1a34632d028543eafbbcb7539152c3964fe5dc293e4620e27210bcff3ff714fff9e45214688d553e89c5c298a7a2cff7bfb4f37293ae3d0b10b2ccb5d1f8877bbb95718ccfff17c779b5a20c5d5496982dc85dae234f))
(br 183
(pk 8 31 0x1debb4b93c9ff754d45139eef55395aa54b6872c5be66d706ffc17141f80e594d2e35375c5867de0b777b49e65bbc9405fef35a0be942e31dea602bb32c6dfeafa5dcda63a45b788a2c5bd455da631aa80b5ce6e45305eed2e72d6278cda643adefc1da11fba4eebb0fe277b9cc36e36fbbf359c9bcc4cb0ceec86d5dbe3e4514b7888ee50e8d189e8fc398fbaa34370a5dfe1e3d299ca347e991792e8ac4c62e34685e992d1f92e8bb765e447ff77e3fce6596bb8c553f98d6ff798fd33de77e53cb1e8b7b4bb2d6bb8bbded424fcf05cd3f69dd2e877999ee64f67)
(pk 9 32 0xde299d617df8e6a8def4972d7708d43c92d80f7e775d0bb5e689d4d4e5d6bbda46a2025277552b57dcfbfce39f798f575c40a8d557b47e773a458eb23047439bcffd709ffeb64bbf3fc185f7198846d616e27bb227cb2a881a990686e28d4393ed6c4beccceb393fa276bf79062eb98f8a4ee29f7e8517c05aeef35bff4cff7b859fc3923293dd735968b9c67b8c6b330ca5c9dcf4234c80e836f1dfebc4e08dc8f87f5a6187cde2c89e9cd7bb00a1b4c7e0ba5deffe2c4fe6636059c8fc05fe3389d2f1414ff80a7c29fffb4bf8a65ad38bf9dd5f05514328721f880eb3e925d46342d8a72eb54cbf688a875d7ca47a228d2d555dac63d9f3f27c2aeb5ed65a78ee65ad74b4df657ca456d438b27c97ea3180e3f3d7b545548c5a235744603f485b7a10b64b8cd66f5d8153ef305fda16d34567)))))))
(br 185
(br 119
(pk 8 26 0x11bae330d90de73f5379e7371874e4540deba56f8f752973dc9a092eacc73ed8a2375c135e055cd5e8a092179c8f01cda1d697f59f650dbdf4c87468340f77e14d599dc3a5d4b8f8b4eb9080faf0d976882b5f8cf8d2350a1cba039cdf581e77e91e717c855f91e7f5127940719a967b8df5a99167c57a35d2423310e7a910fb4ee748cd4cf692abd74e60fa2a0c3617199ce7c8603c0e977a2be348704a9b382aea6954d8b521a0c0926beb2d8eea4e6976b861ea67317dc9a7fa9f44e1b0243e6642cf10f2e4b935138ca7ad38a7e5a47a770505f3d1386c85148a73ee23fda67869cc75c38b)
(br 123
(pk 8 34 0xe94c9e91ef72270221f528c549d0a253f7c8fd4a762894d3c4adaa7659ad547e731a4328a5f6f9f4366712e761d94d3c53148f148171936ce7527a19eec30e55375f93a5cc81c4e2991a4fb3713f1fc95c46c8afa1d8b998847fae5944eb30bc8f65a143b46dc346a549c077190de67d1299a54e2a5d265accfc1b99625f63d7f39be4cffe71bffda44e27bd1d9967ea7456f8ffc65923dae0212751f097a6dde3f13e9ce3017fde74271efe0b285113ace694fa25e5f38f7c1f01aa13fa8b8f49e125155d72887e2812150155716735fdb6907cf3c6a2770d324317c2a0aa3ca41f7ba91c56b333bbc1234c9cfe3311e7bae46f10ce8d71cb029fc2e1557c84d62594d101c93fb455eb5fa29f27cfb9eeced4d3e75c09111fa7e1)
(br 121
(pk 8 30 0x14cf409af36875f587c3634ebc4d10cb62c46c5f369ba763450e2fa51623e1d05fb37a0f269958ee2b9bc221e951d96ef75360f3f1856343beb0a9ff4c97dc07cb6873fc3fe27ba4368721ddc0e1df0811dfda0fe78b1b3f08b05a55dfbbd9e2e69a1c3607d0784fd88eefc2ecf468bea70b4a9984f38cfd289a1796589bbf67be506f729fda53e10bb49ed3bebdf2160abdaa3e7da3d8d6b185aded32de8fe28a6af973cd0a6b7185cb4fb59ea7135d25301d0e970b73)
(br 117
(pk 8 27 0x5c661d10cab8ed2ef321d2956c6f730d395622550910fe85eed244e65749d6af9e8a582ae943b887c333f56530f0b57e8936e904b9013ae1b44f5e4b825a64d3a404f4fd25bc260e9571745e889fc0af339565134c59e679afeee2434ca1d66179c8874443eb8699e85218246614d58c3a7217b99af54a62890a93df6843d4abeb37cd7e970045e26f3d08152e3d1b2c61a21a3d461812721a02f9036aa1c52258ba978a5ea89c54cebee759726885aeaf29a0c61e30d754f981aaf213935ff586276b)
(br 109
(pk 8 27 0x20d0f493df5bda05937087fd5dcc354fdd3108156528f19845c3e59854fef3858db5c5f57946d20ff0a8bcc76af02a55d2ef210b80fb4ff8efc2e97e9080e2fad29b57e79d40a7f0106b5c9e155787c3fb485c07973ffdd33d841d4f5b08f85dccf93ab3c9a7310c1fcf02157db80e2136bf46dcf19b3d8acc792cf6f0c1f25009db1a67fba7eaa81e0389a735d33c4d70c3ef69d90acf1375dacb4bf7bf)
(pk 9 42 0x2158484c205895a4e6f3778ffa87426fba677d8432329ba26a9db75107cef6157c65552c529ba7ec494e56617b89b0a4aef36fa18d6c21a6ffd8a654aafa0fa64947e8894a062b53aab86954f27d3abbd113ca44726cb8b6662c87509367643e9ff9fe1d375bee3cc225b17cec4b4a112f7d9570a65112a99462a75117079933dfff6973e310fe89b6b61533f9875c12217fb925c7ba65f63302b0977ac19d625e888c4653930bdf8f3fbf44d7186b736ea9790f659962f3af98fdeb4e2c643299f47632a06758cdc672310bb0875cca488ecb53bcdfa26a97be41b0e7ea157f3c77bab894a4ed6aa3b25698240bcdb915ec9a35a1e35ae8967561a2e1b8ceb3275b357fda3fc959683392985fab5c12e37ec4e07c6d5f61af19e5928817cf53fb5c12f3aaabcea4d4cc6825e106bf4e42e4289c268d9679e67d7e79d472d066781049fcbae37704d0cf3c120fe10285d5fbb813be7f33d55ca2743ad2d36b8b1afbf1c642759c84396533ad2aaac69730f543bdd6985c5ad29e0eb4c12722aecf21579dfa407))))))
(br 178
(br 165
(pk 9 27 0x38c6b391bdd7c8740a1790f6585dae7f2924fd4337a0d5143a48100bb88743469475ce6eae299068754ef626194926a9f81ced757a15964b08c62e42ef538acdd55e88a9cfc4b393ab994eaf232688a00fb1194c35da43c624619474a44d035e9ddadd53672b573d41815ac6512f6dcb25231453d8d3b5d5ff1e22810e94b5d5fa65cb2c7e8549cf2bf05c759e03a1c3f29f38e7f28155f30c8365bd468f434ba2ab98c49a53d13aa8b4d069906a7dacf71f9c80ee287678741a5d7704d3f670e643e78369d3c83c844d48110536fe621eba6707487d533de8879f80aeb3e0afccce2ff9550e1ff5517bb3cfef955f9488daecb79a28b1692d324cf0a1f854618eaa85e678a13514ca39b5914463f626cf0ea9798616e4153fe1d287a738a4a0b673ffba297a90b03dc78ca762aa6b396bda6fdc926b7bc69b74190c88994cef91ad11731f846e4f40aa244411ef0fc6707a8ba90c08ad2239f0759ecb0542f54ce3f33de9e744eacf7219fdce5ac751def2ebbad)
(br 159
(pk 8 26 0x17c31ff02f49b897b0285cb40f09ae3447aa9cde17d26268134ee3ceb0af75aeff3107f4ece6981262762a77fa22ebe67492a8571e5bdec3fb3753398f3eda51ace02d721ba5a6993d14b18cd6aa5a3cfbf050cf4789df8bd0af72302fc72e9436a2223625be4328f1e854b85f174af74a463259e1b73d6349834464b96f51f92fd267f7e45a235a18b47eb1bbf11a8abf1b36e4298eb90aa749bdc2f7983c8140f22b0fff35ea88a5a937998bbf0688c8888c0fd722f4acc86976f720113472b59632bfc5f6bb8cbae93d1faa99d47bcff83)
(br 161
(pk 8 35 0x739b8a3aeae6a4733f58c952592eba5383c73010522639e24fe038589c87b2b8daf365d0d0b28a0506b9cc917ec73016d2b51a2166deff8fe4d71e2377e670b22f826ac94d39c9eb9b8f719d483456255f3fa1e5dae03808e6b51a673d9b3fc2e2f6331db8f21b1239eddc5ca7fd8f611ba8c4ba7a01b4be95f2e8bdaed599365ae48999cf44683fb6b29cb4867622699c622371e7ff708d1426b93d3aad178e6468369dbc83235d2671f80b88e7d66c59392685dea9b069bd5fba51a671f83dee3b1ff9304d4d9ef50102b8c898fdee6736f4fde0be521d539fdc788c0706a34f4ced639b7994722c02ea268df4e8d0b92bfe3f11bbf194cf24eaeecb)
(pk 9 41 0xf7124c3e4a22794a4fa61130d0e2d5d49b9b5d15ee945f83658baf46237e48c43a9be369bbf34dadde75c487543a4d54f60e4b4c5f6587462ef12b5934650b1c1a7dca6a9d0e2fbdd3632b8ddf9ac621d4be6233cd9c174977127fe88b458520d3942dbe2e7717dab90d5fbce6701c7ef36f048379dd2bab2cfb06a72da29ac7d9b0b9267cea62f72146c95cfa3f4db6e833dfffbcb37f9f50e494a8ae2670225dacea95b742a48fc4d3799c1252afdd2c497c1b7b92e3ec2a9e6cc22e3c43f98362ef38ffbc5a8532859df262d159dffe4d3fc2bef9516f49ff140d41b78312f9cadedd2954a1fa6cb4fbb73a834044652aa673a9f803d36fc9be201b34385bbf03495be485f2ccb209e3017fd55366f9f7309a16e906e9da425e3c6b7321bbdeefd815ba5e777e166f79b6e2f80ee6e28a06cd9ca619f566d3b49a695eea3412fe3cc6ccc2343ab42c4baeb182fa8d9ae46efc25e6632b4d897dba44d04b9))))
(br 92
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 192
(br 158
(pk 8 26 0x35c3df9f684dea1196a7ccfde69f982f9e34c9a2c5b73073cf12d55a66f77e7f1944e83394690bbddae6600d985aaddde1521754a38d2bcdab9bc2daeef53bfdf2268edd4fe9b3a8cb87be0bfba0b86fdf16f7eeaef1534d15fdc4268cbdd34ddd6799eea3b49bdce5713305cd2a4ea4a5a3489a3be27d7399f8cef9af4f9088d142a02deded19fdf5cef7a1f999ac1577194213370d32a746949dcce6b42abcc5e70ac59a64b10cd9645bacd28ee6bdf10dfc1ff7e7e1)
(br 161
(pk 8 27 0x396f65b80d653c91e332262d5ee8b86669166550619805cdfc3497c53b5858fc5f11bfc5d5a396bc87843339fb81773de2c95ee4b77ce24eaafe316281a4ee31f90d89751cc3cd8af723f8be531466771a506763fb6e44df5a8922f121b8cb77cbbc8537ed05c17726e8e70abf5cff19229df8446efd2a4272f6916bcdd37f998459fd0b5994e8517d2b8d26f0b7cabf0e0beb9fca72682eee3ff7bcd36197d)
(br 159
(pk 9 30 0x5b1a4691a89f5d66465d35fbd2e34d2d11c7ed7a33d537f5735c315b0e7b628d34a6bb9779f8cf84a4b3ea013f5c89562d76aec219538b34a8df68a54e1912f77edc9a1dbab89497419f6826c394a142ae22d528970bbdaba114e7d0472d468cae337bbf33a521f084d529544e055ae46f750eea8aa2b34b94b921cc56d4fdf84469965a4d0aaa7eeaefdc335de8978c3bf93eabf11fed4b80854c3c4692c9af1387643a55a861d612c2970aa1d97965c4a5fadb81c23a6889be12cefd294b9c50a9d294ef37e9b16dfbf10f544e5f025df9bd2e871f96a4e52cbdb77175135860c35f0b7de6940c606f6a4c7e95556685367d46b8d2e7a25ef22b941ff9fa134c50637a5de99d5487c243b911e0577c0918efd2e25bda6f5b8d1161ddd1bfed63c5bd4ea7b663ae13484bb7ad77f138c272929cadb1237be98f12d0304bdd9e4677ff117)
(br 202
(pk 7 26 0xef41a06b6efb33ba63dc5b7428b3ea524d2cd0ce3f8cff5a094a2f8d2f94ab5c5a2e84a6d5f91e234fbf43f26834a949c4647827a474c4e7a171a2350e7753e954a3f23da61640c25bcfdf925c4d0bea74eb8f3b3433322bf813ed0ccacb71ff7b)
(br 163
(pk 8 24 0x79d0eb62314de9f209f4beb49c86db998f3c0d04c5ab6e233dd708ecc3775e8957c0b81ba5c6d3779dd3fc4598accc87f97b9ea1408025aadcf93f1f2e4ecb33e4efda30c4e43297f89a3f05fdaf338f72e94ab8f7b08cf4f7023b554b8b61c2d878a163dbee4d0accc93439d68b239275eb18b8de6d30bd93456970b21e29f811c4e7f2be907e2337ba5b7ce439bd15490a17d6ba52af68ecca7b916ab9092cc61877291a562d17ea2a9bbaeff21e140476eae91ff4dab90cf9e30a8beb27f81756ab52dde68371e332dc580d26164bac4a2df03011cb5f1f9ff1a0496c5e1c5a8b1db8ff5b7481edbbeb23c051af69dd3e233db30aa5)
(pk 9 28 0xe3175aceb0e9fc6601234d6ec4baef53b2ce607fe8962d53cd95628e3871604b8ddc25dd881e238f7cb71a55944bceb5542965362ff51ca142cde718c6cb1da258ca2fa9c0f7511a5d563466558b17e11807ae962d1bdc85bdd49dc50ea47eb7b6598f79c671a7f438245f716f9ccd652aa418befc2de3f6888a541ffa7cf30baee161695c4e2d44e7e6669cd8b5fee53e2474b0a19edc25418d267de2c4128526813660497c59338d29b69abfa7056aa6633f78596cef7237564f75c2684d6b778fd6339a2b2c5a4689d3e393ba574f9ac65ff2ea0dae6bb39ba7bbe2d18a2777a7cba6ea9ded4450afe58d036c4da234fb892809cd2b958efde28b5cfc2d9c5a16ef429dc3f9f888be35cfd6c876b3d57e151a46f65badf57b4fe594302f9661d69139dfabe42cf486f6b8a571a4fefa1cbb8ed3599c77871cb9a9cdff684d198b2148c5a163111c4e2dea559f3d17c23b))))))
(br 162
(br 172
(pk 7 24 0x1ad6bfcf44bc8385457eb4c6b452d3fe13fcf2d11ae4c6b451890ab44b30da6b2aa06cd9d4b5dc6745756debc73539dfbf0150d3be789f0349ccf6decc6329f7c6cadbacfb44f11335c3a119dc6d727b4c5844c55b759bda458721c1cedbacb784a2a877b585d4ea2daeefcfe5636ec293579dcb2e3cf00a557d4456efcce6ffacaa4f299f)
(br 193
(pk 6 26 0x5786c77fdd1ef7c52c7656bb95979133db07de073ca9bfab8e7fa759f3e674b7b3cea1a7f6130a11678c95db85d15f7a0c85b753beb20e5514decf2c9ff7b14fbf37e6d89)
(br 173
(pk 6 16 0x74049b6b453f9dffb4834f1feabf475269185784f922a1d71dfbea771b5c568a2355673bcdfe313fdc368aea420d6debcaa2c525374b794e2b2595)
(pk 9 31 0x1b77f9b7339064d729a852df7799fdae27cb9bddfba442043f61a1e1c8f27aa8fc5aa7cc246eafd2c984b4d659dec59af28b7907666712f4d97cff737b4a215612b3095f5b8860687599bd5ea64d9493d67c629a6f7d29365338f7dfaa721db121679613a49efe3dd6d650ad876e08d6c441a0b502df3abffe45b0e1ca56234f9eb62af8345b4403d27bb38a66fa54f3a8376eb72ed3b8093d26a29f135e67a79d45548c3afd6114d9d7429ef92e299fa74dbcc567fd56dc4796bce5371ba50846e327faa79f8041a4f294fa9ca74a43ae28844f5a74d9e96b8df295de6531b76e2dff52b6b87f5f3f8b532fd11986afc6341a5d267f029b42a7bd21586fd65399ca75e37d0a2b6bfcfb7bc81827d98fdd5be94f71fba54c535bbe5c657dbed72b3e5863751152853a5ee9b42a4e5261abe573ff78cfed068963215b8c9e42efcfef7374326d7b4651bbbe6f7e63986a792c9bf3607ca81fb6e952a84e6efdd2676b9bc586eefb7b6dcdbcae24e308cde9ba71fa29640f0b75cf))))
(br 165
(br 172
(pk 7 24 0x2d439cc76b2c85d50669ff975fa7a398a93b5c6d671dc590b363b89e84cc3b15a26bfcf4ceaf35a9ceb2e8467697c72214fdb8ee188ff4ed6d72297c9e3fad1c97b578b24f17df73c5d168b39a2baaccf59e4f258875a7bb140f3588ded27c4e9f)
(br 158
(pk 6 21 0x23deea9468867cd67a6b91acded1c869af3632a9da67bb39de4d1af3c7f14b94cc4a861685a46e47f771544e7cb5a7cf51a2699ce57b44b0b2b033a98aca554e4b4b5df3f)
(br 160
(pk 8 27 0x44506fd3d14b67897a9c5b550a33d78c443421653842b5c9340af79a467b3169f8af2691895beb2778950a7872c39645f2b2342dd42a23135ee3127be9544d0b1f90e98a50e99557b9ca9cb21192f169340a39851fa8acc62e621c46b4af673fc50b664cf1d0bcdacb5112935663ac86f5f23b54eaa93894dbb9162d872cb4c164f67128c485e6aad354b7b9c96a35b715b3c9e7eee29752c9f4864a258fc674f9f)
(pk 9 26 0x2277f3adde429adfa7a8a9f5dbbe834f58b4e472fbee0a9da0b9b04b27a7d963b4dd762832f8f72fc9c269f85b06fd0b4461c889ca1d661673359e9eee54517d3e8643949ee9e7317d151a9f11bf4f4268b1685bf9be7e89903469ba258ca76243c191ed3165f5b71f77c9e7f1ddcff8fa594d9eabe026b3aded21f7cb1469dc4357a7a2fc0a9f3f9d885b38dee1c2fb9d73a966f754486ef018723ceef6a7dfa23339fe9e43eb9c9fcdb99c5d38bbd4653e8df9ba31df00dbf07b48edba4e397baa4df0e706884e44b0b11a7d3c3144e4216aa434d92b7dee426394d6aa26f78e5c4c7bbe77333c39e723c1a34b6e52939f22a27e784bcee0f6ef2192c383844c6f590e85131d894856793dcba31218d24e1f929e9bbbecffac818ca7b9890bf8eb3913cddef6aeff71e4221329fcefbb5a6831f59bb8998885be2d72d3bd60c5ccb4694fa2aa85834f4fadba0df59ff3d9ef1b1133034fe25e9f44e162ea7bbd369eb227445f4b39389e8672fae5702552aa233eb91fae4465d4f99ded022a390d3d75072c4eef17c4d1999d291edbabef6c9c34c68963f0b008d652696e6d7166a5ad3ca26913d3834cf6a9714d73f3bc3a572b))))
(br 159
(pk 8 23 0x8a52e64cf5df99dd26d37ea867d34f169bef409bf5f3fe647d4281eef8d0878b96a46746bbf37a66cc57c9e46e52a54b263106be44bce5e6a70974c6225ef3bbd4fc65a588d23af7d06fff6bd6dde6a71890ded43e9aaa0cd6237b5c6593b278e568197d4b97d891a4a3be3ea4c6d8721d65b76fb38e927a1dd74c87bd4c08d6b927c4e16bf528b44d72317f99d072a023b3bfcd88c411c69d64f12dfe3b36aab977908346746bbc89b6e8318fb75c2cb7d1a46671b008633d26894be3b6dc72efd269e515d32e1d2e11f522ffbf44f8338cd26f8d6b52671d99ca8aab139df895e70afb514653d4396895bf0a4383c8d6f4bb38b82a59f69169796e6d18c4f5293beb7bab3174dbdc8b0ef30d877aec490cba19cf)
(br 153
(pk 8 22 0x3b823e3174d90c5f235fca7394dabe7f4579e785895bc590d14fa41b78d6f06a0ce6a7171262e47ae4d9ca1d9fdf99e9b7a29b38de678c9f82d13a787e7733f7877a9e35d404ce7cea1346d594389f1a9453cf7494e2a7f13a1cdf06a21646a5113e321312f4e4b3d61fd4db1391fe6c4faea7adc60d3930885a6d3ccc4fa79afdc9f362db8656e439fdd49ecf4f8b8467ae96dc9f2b44e729b439d49bde26dbce75d08ce3b859f36f4a92c6b7dd41a33a789e04fed7d3)
(br 141
(pk 8 33 0x3d3d8ad1fcd35302088b10f522daf9ad272e986941af914e282d6225e905bd34c94fd0853153307ee7bc4f339ac2e0d451f8cecc07fbda510cb518be456fad1a3359a1ea396f1a43dd2a13ea55dee3158c8eb1cbfef844deea769a647e5d6facd296526aae93b99cdeaf8c51b0e1670fd49e7f21dd56a54761738e88c7fc397f731ee0d1529e34467a1977b2dd4763f0127a1f3c393fb3cd6a62b41a54764f71b6eff7785fda3f8ccb2954292974f4d6afbbc041a3b1c8bbff121ea50b8b2566ae1a61be4436625ff2f5f1bddf59031905dfdde2cd099b127d6fbdad339cd83b73ae14d1e69928abeb14e347ec4b3c1a0ab9b5c294a2e25ff77954dfed1b)
(br 182
(pk 6 17 0x1dee540cb71ff3c692cb7b4fa2bfcfe1cb0ed6fee9378fddd3e00a7919e71914b0d28b41d8888d9e31ef0979bf4c19fad0b12e304be74225874f9cded41b122ed7)
(br 189
(pk 7 29 0x1ae196f8d833d48f3688d663ac47111740a4cf2a6d968d0e9066d59babb9276b3be1c5203fce871f96ede753cf273ce8aa40f3fba47eb314cf93ffc7f03dd7eb42f69cc5a8aa72dd0ef6bbf75718b6f82d4fe597d6b4fae347d6ff4bda44e9775f3886ccaa2cefd3da6ff53b93fceece21d4c84c9efad069eb30dbe44fa6ff4d9991af6a9dbdbfd153e6e99c86efd74acf)
(br 161
(pk 5 14 0x40c32a2563db8c8658a1c9ed72cb7b41867de7d)
(br 198
(pk 6 19 0x3fcdf1b339112dd70ab920c1be302f75fe6ff5338cd2913f790cafa9be44a7e390d749c69b5da2f96ee91f90cce3179bfdde1fb94f)
(br 106
(pk 6 25 0x19674945d48c873e11c453d64fac93feea15089641e5884750e75163c2216ff729b4ad70bbbf1dfa52dc62ded2a4379835feeff6906774d8c50e5d1990d769eba5fefa3f88f4cd367)
(pk 9 32 0x6f3bf311fc81eb8da5489cfa1b330c895dfded79f7c8a16629ebda1b17cb206596f646ebbcded77e196fc1bbc0dc577e7adf37e9842665dae4eedf69bbf19458f6965eebfbbf4a9f75711467a4ce7ba44e6f23c5cd70b41cd81e72aaa5ce4d75a2b171948f8d1cc508d174c6b7a0dbb9be86454bff8059c0b89cde5bed1111b33f78b2162f9cf534739f8b54c136e35a2e79f2d4e56a937982f14866f1ae356326d1305c745a2ddfc4e671f9ffa70e43f48ee3221fbd595142cee1fa19ca9cced37480a6dfe664522243f753672e901ede7a4516af8fc04465b9feb22cba77b21c89a6d449d688ba4be748cdbdbb911e32035886b8d23d862d443f9c2efac5f0288dc62d42a028d3bd9a11747244c54055bdd26d2cfeb427d8d0c644db7af8ee044315ee883dedee8cab3718d9d3fe676b88f59fb47fb937ba4fba60b78cde41c9a2bfe27177f4a2271065bf48a8fde742119750a430112df23f394697986568946dbed70ff2c62673e9d5362b398d2df2194ccded9f)))))))))))))))))
(br 178
(br 59
(br 165
(br 110
(pk 8 24 0x1cb2d3292c471ad54a5117d6170a8d63b8eb2d5437ee2ec6a0c95695a2d8a5922d157996533ea7429e8499faacd53825d53cbee1d8b9a35c4862f27de90ef78a21eba29a20b61df2ce1ebb31e526180a9def73a4e43cec53ed60de7caf430786b2d2d84bdfb9db76990f3b142aa8e886f743b8bb8a452b5cff99a888dd76a74181e7a5d4945174e993b8b57d6853690eb5be4ab330c15cb77a3405446fc39fee63a398b21c1e0eae805e956bc464d)
(pk 9 31 0x2f25a60beaaec1b64cfba436a37a496a23badb2c6d933ef75692b52d89a0780f110bc3a60d0b242f25658589643e1c36819b003bedbf480ed3cd1253fd3de4699ea8aa3ef481338df85acc03e727f2c2f2eb9bd0ad2507a71cc3d166185c0f55771d26cdfff59b5cba318744b5543a882f92a443014fb58f46b83cf14ba4043a46023d3f110ca6bc4f9deba16039187511188969965a150ef34dbfc67aa77f72345d87f93fc55f9a75d8dcfe33339745c3e9cbb44f79f7ba61accffcb111877a197fe4fabee72ea9e93fdb70dabf49c6e852ea9dc55e25bdfcc79d101199ac746b178048c7a522c1794e7c52e757b900a723febeef0a99ce59a7ca1e6b7bad2255d06fdef9abf2bf5973189b9bdd93896883325bbc3a65f59bd9f5f2a961580998f3d79cb2df3dd514fa5128b8b5223ee3dd2c876b3dcf44677b580ef745409eeafaa8961789a2377beb30cd65d0ac69069b01444e63da21533bbf2c04bba3554aa0701358e9691bdda5ee2a8d39118ab0ed60bf6243a7c14df093e42fa4094a25619de3aa41e7f3bffeded9efac2f3cdcd2727b1498cfa0930df2bdd11b2e28436735aa8a7bd0a0528cfd7ad))
(br 158
(pk 9 35 0xb451230b5da9c09c6ce01268b734d69f30ca2de46fc936668a4697514dc8a739e45257ba43199f8ee23399ad3fc41673a6358efd9b1abb4fbbc7f46bcb37c9b4e519c5abe4f680db730ed239d980b5c5f3f92873ff7cb944b5e2b2c8562b2dde9f0bd4476efc67aec0af70bd9beda6af1ca952730c56afdbd5457b78b3bb096e3df29286edeaf65eb965e61cde7369302b355ffe4bae99e37027fd115c577eef076f98b3fbd9c89972aa732e94eaf6b778ac5f7d80a7c8cd716394fc25b31f88f8cf9331cd3fee835a51567a7df202ef398e714157f9a5ec4e50b5a37b2cce56f7796eb8b52eb8c256fff0b3d15aed3e3f7c8cc05eec6a9005c945362c974685545bd5472b45601f9038a4d7b394048603b4d29aff60e71ae73665bcbc39787edc773916d5c7e399ca0182efb1b80e9b44cf3fba0163c57be0b4b5773bb2d3c65de68fc77fedf0dbaed066ef91dbddce6cb4bb8d377c5cdf5dd795fe98565f368594ae3bff3944d57ee36f9bd9e6bb56546b8f0b9b37699dccbaf0a77b6fb4cd6efc7e956fd620b82e5aefc7f6965efb69f784bbe8614492874e573ff724d99f5)
(br 159
(pk 8 25 0x6995628cd53bcffd4b5c12438a26846ce30dad7643bfea94e19db4b61718bfdbdee6b8d14b359626bcd070118cd65a0a7f88e142ead4459acb3691ace03b571890d57bf2a975764313446e318abeefcd6e9e218a344d7fa1d260f0a4cef750e26ef6df698a424dec131a7e94052905bcf71a46bdcda46f902203b787f0e12b5ad21ebf749d2a3df9450c3102555126b938bbf1ca9ef0f3dbffbe476d37181eefc86ef3bf723935934ffaa7bb2401719d8a54ca8bbf5542ae7118beaff34234b9f9ff06bbea338c603d4a2aa852d9ecda95ffcd6ef1ff77d46f179f)
(br 175
(pk 5 22 0x399365ceffe07a4ddefb3f9ba8aa875dfb8a6c6b230b095d649fbdc12d3)
(br 161
(pk 7 30 0xa73d29dac5f4280ee2fac040f7b85eefdde3f134ce24d69b330c2ef90141e5c87917342f5244c7aff41f8f7bbeb2e814015937ace48ff52cd4921c0beb0bd6abe3d53dd8599c02462686f7cc51359aaf9ea49f87e5bdee60a975ff9677)
(pk 9 34 0x27c431ffba8727c95ddf87ef53ed5c4fdd896efdafaa794d87fb65ded643addb5fc85724123f8b20c2e54bb1353eb7e673fba52afa2c80fcddbea4de7188bbff02d359796c592a93404aad6cd18a4cb7eb77b88a4b340aefc62178744bcd767d4532a2d7fbd05407a41db0ece2da26f6bb7f3de7c9f1635918f49faade7bb350eef4ae136aa6d269529513f85a7f88f3ff96c125ae94d9fb98532aa70473d15a572d80baa6d3f14394d15eae95fa99cdee91fadfa54125f127a4733f714f2590e61d37ffcb9ff762f9bd8fc9a1fbacca6ce95aaf826c9167d3380fb7b49b7df199e6f96ddee377d969593f8274c1ad3e5a8bfe6f3bb8c5f3389b6929c5a6deeb7c5c878d19ad66dd44b2d55ee95712c8b666bdc7e6f52afef61b8292ab407289871480ba5aefa404dbbeff92a7d3f8096cdbc2bb8ebb712af4b402872906fe732a72eb99dc88b59d64cea77cd1cf88b4cd83d1ff0b0cd43259fe7e5a039bc3f74caa885cf9e77bb1ad710ab51a07b3897ea876690ccea252d70b77fc792384f240291dae7f452d8593f765de6bdd7b8b8830fe4b37fdbe172d2d97c832cbdd3ea35d4eb27a6fb176dbda66c877484a5))))))
(br 73
(br 165
(br 139
(pk 8 24 0x21c2dde31934e486cf7c8140f358e9257a04fe1fcf89fe97cabe8d21e31a8a1cf87a4eaa3739ff0fccc3ff727c7a4bd2a2370bbdd0e6bf94aa07b2cfe9f74bff887750eb36d0b7b17bbdd67855dea77151555d0081cea1a65d7e38f498700fc8c693b3c94927e5ecada8b1b5ff77e584a2e7fd1a70fc6315bff887682a023f21fa566ef218c6881a17249ce26e59ff0641fca53e7c1c4ad6f767)
(pk 9 36 0x7f90dee3341ce2a7b484e2392faa558d09a6305ebda5fab2c92a9da623a565bc2671057bb39d8bcca35e25a655f67ba48d00e5d24d5874c82f167959a258c4630a6b3dd5e90a087ffd55173523383c164655371cdd4041aaacf7b90f4cb8a347425e33be6bcfcff4c858cd9ee9798155ee443cff0d3d57ca4463f0b753b119ba5e71406b3a89ef78f3ff05ea74681121ee2995101068bace8a53d58705fee2ec87437bf9998c4d9fbc06fbbf9547b1f9ea8d49ce64a99268ce460169ccd3b506734bf2b55dac477c94e2f784c87a1c7bd43b9e4ca292c028a2ae11e7b96b3e4e3c017a5dc68142faf799f0fe90d9ccfe3706de902261b4b1860448625e59f5eeacd1af7fce3e9dee93b880e00f7bd2462efa40712e648ad746a9dc6a9b5a23d55237e40ae3d4f7451b80ea28311ba4cc0bd5ece6583c44bce8a52732d9c6abcc66ea373f11ace03de713bfa85eafa880e8d11b5803bdc090c66b48078abf00eb948f7a4463f45751b8b9f))
(br 159
(pk 9 26 0xfcf44f93f11bb52aaefcd67fc529d9c0953847032a47e95c6c765dfb86f79911efd5529070a49ff8534d7a6ef3fd6971e6914deefc524d338b9d24459a4353a14138477ba26c91bc179738fbf4f9be03d24b83ce94319dd27e29f748c09b666bef65a5ff2a7d4aefe2134cd5d824b36f1f85e04f1a4b91a910f17a4e3c63c4a2860d83ca7ef08daddfb91abb95de15512832d84ffff9d1a97efadc64f83c466741811ded5f90c398dd705ac6a5d01aed6939596d336a0fa411b97d3fdd2077bbb725dae5d01119acceefc3479aec4bdf672051a990bc8a72ef49bed1acd97112235138f16fde7c9714da6bf12f19febb4fc19ded35d04b26ad2a766bdd77a1ea9c7bce48ad4f4fc971714f7fd423931895edf285d64bb7ed3d626a5fbce49c6bdd063780fc8864b18c654c9267e5d1bfa5967f974077a67cf)
(br 158
(pk 7 37 0x1dd3ecd0b16b4fda41a34dbb7de7c0a8318d2b8542f66876d25a6aa4cd5e292bf7f51d826b9aecfe6e75d357c7bb98686eee6b01c9f8d0ede9150ffcd3d73a89b444ab489a46516738cb48dd55dc59f26666e79d4526d7a88c1a16730bdee96c87159ee4257767844da4fc5da9c8de30285e399b82dca7d5fa92d3f2332ccfc07338a51b442243493cf6f)
(pk 9 44 0x118d6eb9a992e9133af7a4b2c0ba8d445323b67a1f364bcd44efd4e44d6587466fb3fff81592be577e26835ae5236f480f9a23926f5518becfe3377bd6985c31286052979e7c08abe038effdc5f26f43c927e346275930b9275c6f26897a426d38342512d270c9742e73ea038359699556bb58cda6efcee32bbdf67f11c199c7e3bdd892e48985cce83398b09bee4f8ece51af912f49dc3a0d0b1fbeddf8caef119fd766e8a0928b8ceea71dc0a2d54a717454f81fd3f1ad9fc36eddca1d266c5dece57baa965480ff925f47bf233869543fa70680a299c7b3f7611b58a2a7bb6dda679c93bbbf0b5511b8c7e2c809f67c2effc4d97553de5762623698ca925db584ddbf9c61acdbd84df396c9fe33fcc35d92f4bd412f6b11a7c129e5dfaa9fccfde0b35e782238b332f904f2e25b890b8ae4be59f20a870a8f926d518ffcff17859ff0d05db71d77e7f513fd3ef36f7482de954fcff673df3c798ed6ddc792b8b132effa8aa88cf4cecf6b1e7fe0dfff06992c8354fb78ae769))))
(br 104
(pk 0 0 0x0)
(br 80
(br 162
(pk 7 34 0x7cbd15e95d480c5624b2f34a8891596612aa2357e6df08e65f0252a7c007b74a928ad890c96526abfe43ad9ccded35d839c5f79a1536ef1185a7dee022b226195295cd6a174a9dd5bf2db4b557f32f35a9dd0da47226192cb122b49c5f67b2dbe4fc9f118fc2e4bc6164597ac2588fc1ce19094064adb95f2d7a5c495c4d07b0738b5406f32266ca4bedc56c49642e2fb8cb7d47ac3)
(br 161
(pk 8 27 0x1666b3d7fbbf33817a5c0bfcfe994d89ae62cb6e8aff578fe4cc33e7a4e2031a017720e26a6c5966de53bcae432e554b7ca66cd36f777eef1947ec217a342c72918f772a55c7865f25b17dfede921cae4f5842e234a96d44d796453b5fbae930d48f5fe45f9469137d8ca1d0b779cc43006cd270a8c7890ea6cb2a968d36fe722b913005cfdb58fb9ba24db8e7f607a642c461d10de934f7649f6ee5dfb87ca1b5b8e1086d65b226932d4b3619ee8bf5)
(br 159
(pk 9 29 0x234259c3283b2cb601efce4df1b4fbbc7643ac90fd24abbfcd5f086f4ee8ec36ef4cbfdae93a35073f6687ec31cb5c7607024f425b3ae746aabbf4c311f9cdd9f6f34a91337d2864b2093fdd27e42aede997e6bbf4f8978a4608f7f8c09b9c9f226b604c18d34afb0b964be1be1314dfaea47da9f919fdd0a27fd29fed6f75f232bcc17e338eec26d53e7bf4ff527d89219648aeeaf91d9d7dd38e552b8c5df2437d6291c7e95541edde25135aee934ddfd4866741b9485cb1481cd78d5db12952d965ee85f6e19c95c67dfe937d0ef36b86cba5902997aa701d2746817a7d1a93d1134fc0aef9187f8991ac313e269fd987feebdc237221d9d1ad64f808a64f4fc0a3d026180e8d2cff894baf7551fbdd11f510cb203a35d4aa03a34b25213f38425dca7299b34fba4c782bbbf5557e0277e467ca7d5426b5bbf17faa89718542e61f1)
(br 119
(pk 3 4 0xdf877303cb2e9)
(br 158
(pk 7 27 0x5b3854f486f32efbb2c5b3f71418c642625986437c8546eee2f9af55c69725dcd2661d309bd4a43962a7df23ffdff8dbebe69df99bd5acefdeeb349b16f713476591709404ee95ffc86597bacd3fbe5851a166b11b9)
(pk 9 36 0x598e5ea671f8ec56954ae595521c24e591d5fbdda5a4ef3b893da030a9e78d1dfa4a4e674918437b54b3012d44bb708dfce9618eeb64fb6eefd727e6caae4b36b7500294439f4ca89aecc567f2caa96fff099a3f29552c99d0726293ce7e25ea27cfc171e9fa1d9cd6230ee97a87ae60eb390ed6af9480e230b015d13e5a8fc61bb87407011ec388fa40bc915aa8493e30cff5f080b26c4ef9d22927fa487ffa4e597bb888cb31614d27cfc6b17955c98602967a9fc131472550f6ccd95a591354b5bf35fce860924f149c03d2719f30c0702ba94693e2c02ee35a2a7fa96709fcb695f90fc0bc954e31897847aee0450ac4c0a3b7c90d9bfe21cf8ea9408ce0573b81162f89b16fe6b84867ff170ff4ccdc49d64ce424d3e9536a769a899db749d97fe990ba15f2f7393fb599b54889665c4bc63d35c511fba4f9d708fcff67308225d1cc53ba4c760c33d2546be67f0f49fddf93e2c460937))))))
(br 165
(br 139
(pk 6 13 0x196175b44cf0555710fd864383c03d6f50fccc752680ecf6b3aa8a34543f0145a1dc46607f480461e8759a48b0bd3e4ff53a9f82fa4296cb7ca87a2289ff7bd)
(pk 9 25 0x119e81e25ba9b572f74d9fc66efaae92a9f84d7300b0e5921d288d5e33bbfa4af553f4690a0f05926d24d0e755c82af620546f55a055ef569c2cbdd92a77119e3446b30a81eeaf7170142a6e2bfe50a057559b2c6e88854aaf4e61714a2aa00b0b0ef4cbfccb2db957a8f49780b1ae221f14ab4e22a1d4ee284d1aeaaa7ffe578a317fc07619e61ccdd9ef6261ef0980b155f00ef532a2ef2ead5989516bd9639d380a43c8c2c3fdcd150f3fd24154ecb22d78cdef540f52452196403d4079693417ff94404961181c5999bfd4a9cf9670c6520789a67551cdd7be1c011bf4c9695a67877781145256dde8042f457b13386d76a4e2e918116dd5f7101cc32349a015a00f73bbdc4e625bdd140f539ed607b21310c55b7118fc02f402665df530cf7171fd4976676b19cb3163fa71b9966fb2c5beee2db8ed4ae63fa85397272649675179661cd0cd7d42f65ee2d7552c8100fba038f6340bfe7a311574f2bb57817fd76a9d271b81103c2ae2179688cce167781d1a0797de99f))
(br 125
(pk 9 32 0x1d52e433380a1d4e11966268b6052adb9fd44ce7b919eba4ff3f7137a1f7b4cbbc2f62631f56d45f0a80a899d2a3f3f9e9bd27e497378c481362bba45f2c97446a217bdd4e3f8a6dc53fee53e66ed2011679b90595d8146336dbbbfea6b045f99beaa42eaf80e2d877fda462ef18d3272efc077dabef703c7e32d993724ce43b79bd91805e82e2c77ad168d7b7971f8a5bc9a25cbb378dcc3dee2585532ffdec5a81ea4f46f5a1603bf94eef266d2efcce3f378b5effe7a1692e5cf0b415ea97b4a1cde330b9ace501d50d6ef9bf74d70237517c07cf2d30d265d32cb3d43b585ea24af33dd955522d39b731008b8ec6f9a49778490a1340a25e434cc199f7c7f8b397ea9b3f80ea216232d2cdca3f3d55b4825eebe506df9f2d25a67ce49402096cb49e6458a9013dea4bfca65ba98607911dde0557e7b663a81406619e52e8bc7b1522249ec0263b40afacc32645e2d5270aabf03d9675abc7fc37f759a39efcff6712918f3539fc01aed37696f8cc2e31986d5ca74d8ca3179c51864655e23354b90a685e0522cc99c52f5ee90dac67a92e99c0a1796d7cefcef5db9a2395a45bd4582a67c50b516f1b)
(br 175
(pk 8 29 0x15e61f518c0f1b4699efeef228bc9921dd628ded4a55128a1bddac7f33095acfecd1199e7f9726804111ac2cebf352bbdf5c236192984486f925fa8cc97669fc9a87e257b35ee8c6a233aa02aa7e59a72854c78c64ad4d4ae61e31ea29a26d6ac501c2f4681ffe01beb2e878aab7609aa42457c5e91fe11d1af22ad0481e17bbddfa3554fc06f3c2a850c56bcc5a84d235d9fc0f35cb52a904bbf022679faa9321b8d2efddbc8a331ac14dea73fba5ffa600b8e799ffeef11825e6cd16f5371bc8b9e2c757f986370aad1dbed0ee2e91354e3f184734de6b04b4ddcea66ffc9)
(br 185
(pk 8 34 0x71f3ef7557cffb13b4928b64d438ec86cf41bbc26cdb4c6e33eaaf84d814172ecb85f9ea2996b19fbdb57218cd5f17c2f01510b8dbccb4e99694aaa378a0393f1a6261543a884b7af706eaabf0bc0f21ffcba9f6f0eb96da8d9d73c6e9577a37889443da62f484adfdf99c0bcdb8ca76f438dddf8b05ecd7ca2a7c2c662fbdd6fb4d367e4ae121b70f65308a99771808310bd321beaf40a4283dfe67b78de7e039d6346f75aa4b8dffed746d10d60381e050bf3d0e02aaffcd12ea7a4521233dafbc016b02abe9577b8dfee91faaf1059decfbfe951fbbc07556690deeb5d1b3e3d04b3d782d9e67f577)
(pk 9 31 0x34cefebdfe57c94282ed2f73596980cfa0295dbe578b8bbeebbd9af7973d8f7e2cbdd9af77e42c767fa1895690b99426bff4cd33dd696affee37cabf32f4d6dcdf431b19f53bf2d05ddd25ee850bcd6ff5a59caa2d30bfe166e0baf8af269ebe4b69f6b968a294b7feafb7dee8cda67e37c2f7b3ef49fe05dd51a078fd9b5e1664935df9ac5bb495e6295f2ef1983f4aaba675e2165a4dcef0e5118beb30db728c69fc36376f011e55a616aadf37c5d0a77358dc2433d17ca091888dc4e9b48dda5b2cfe1b4381c378fffcf45f552d35a6dc642bdd9aa72d3586d36d7439367f11b8dee3717deda64bef84d41321d6b7cbae3c46efd37247dbdc6c7e954384bf7ddfb4cde136490aa76597c8776237b8a6fe96bd78955e2dbaa1ed25a5ca493bfb4d984df925c6e36235ac47a6394ff3711a35be43a3536af2360c138be08f25a6de7fbd8cf8cfcc9b491618a9d1a976fb5cb2370952cf)))))))))
(br 185
(br 73
(br 127
(pk 9 27 0x49cc6824f37f18bbc2e2afb46d6926813138a73b90f4c8967f44eef46d5c22a935fb44468ece532a3b6b309b0ee204f28af6fff2112e6faae2a2378b8fe3646b940396378c929099804f1ade1b215a40701d736dfed71d0e49ae609bb667610e89602db85d0f1457edfba37e7855c57fb5de4d7f90cd3427b45c426605d5f0642ff89cb4e109ae4039e0481ea2590cd0caf3b399bd6967bdddece134ce997ecb869ed46ad33e7ba21a22e6d70d9873d0a70cedf5abc4d21deeb3cfe795faa6efc7304b4dbc26bf6891bb766a64c3143b9f19f1acb2dc08aaa88894c855f22599c85023b28b6e795e711202156ff0d3e4377fed7a3354c3be6e7964e6ef219def4fb0142d300a7b9f842ebd8320c43c3fe7fa5fcc150c81e5369b2fdc7a5d8a4bbfc3ddc3ff0e9489f7ccb3d25f3ddfa15a68afd21b49065d375f61b6244b6dc7a6643256599e7646cb9cdeea7452374c46a9b92688585decd0ef3c86dbb2deebddc55f9c91e97af14c763be99291ef742b2d5e7289c85692bd74777a1777bddaa7fad2af29b0a2a8aacff5)
(br 119
(pk 8 27 0xfadd2ff5571e719647a96d25b218ec55d0646858b8974c095312f14c6e176d4cc05556dc36b48cd9cb485c13ee33bb9c84b3ee94221418842e0d39975a7f4f30abf73c2934fa412f4d36701c533f21a0c07c4e33869ff5443ed4ba6471e4a6756adaa896ddee293f06bda5b21eb8123b0da1dcb3ebcdd0eaf195077c90a7c0a310099741ae90a8e63a430bd555f20de8f54c1d1b8c4f42f21aa9755f7f2a8b14fb4e6294e1c76d70c85497df374ced341bcc69d7f19e6e34ba50e54c95a74e0bca68553b6e97b49a62e39cf1c9999eb49b8a6df7f0d7db929bac4d3974ad462a27a3b2a147f0725ff4fac66469bb4c7652b51b7b969698ccfb377b55ffe469fdc6ff4185d4e29e986d9eee4d)
(br 133
(pk 6 31 0x871769825e65374835f5948549e25b53429b138ab8dc0f65bdd9a1d4ca5dd506b4b3dde733d)
(br 123
(pk 8 33 0xce469de057ba9e29c362c2e420459a781e61fb47777bdd2ef5a2278ee042da9aa4431516903963396623d74cee23be1a27533a78dc97525116514267e74cc84b71bd05949ec5418176701c66c4b8f7790a28fc76f73bc0a5d9a4ba9ba8dae123d9a2585d3cd77a538491412653ac52f4f370fdee7fb49d5dea87e8d210868bdc869e99016bbda33d50d89506f777e13122da53b19e27024a6b4e6806289e7aaca83b572d9d28585ee8af6aabbd4969eb5e0d88999659742af74170217a979dd89ac8ed55139fdc603a350aaf218b24f1dabcf2a1198ddf612f084b29f69d587e497af887a4ce0a98401c2430878734840138d27a5e9553081dd436f6be47661330bbdff)
(br 139
(pk 7 28 0x134fe8319896ff438245ca6219fdc43caf40202eb311e0ea767163d2ae5daa48d0d778b2870b3f38a189744e21719d53882467061fb8f537fda3382f44434bff84c3ee36ded4182b8ff4e9421fa54dc21bd12ff9d2a6d30485d13e684d72064cef5ee268ce2dd47bb63fcf1badf2992a0c3b59c3666d574bbc6e0be3c850eff973a5ed1d)
(pk 9 34 0x850cde874a51ca590d49c313f1746cfe06da5f2444ccaa0ace44fe612fda7cf51b8942ef74f2bdc21fa22b4f794c17cf076e96dffcc9696785d465c888487681204f4815e1c76bda438686caa7604bd7fb39fe2f3eb2ebe41a597b5a6ef42da4099711a5d4a929e609e35a4e3ef38cbd155626179f949e528cc807ab3ebcef3cacb3ad0a6d5e6ce57937dca3fa2d3e79a56589df2432271b6dcfeb494d324a9990a29a0b8ce5c6f5566af9cc6bab2c4e25ea453960cf89834c31fb2e270a8cab357cfe37398bc196b2a0edba64c3d17eafb2c14aff336fd27a75ba89a3171f1475ff12f3d79a8bbc7412f1770d53aff93cb4fb5d2557f8bc17f9917dcd78357b8d9e84972a888d5388102824098a617f1fa55eea5d9c4adab360c0f2a9b85343a4313b8ce6ea7a426cf135c78b013144d557fb9))))))
(br 104
(pk 0 0 0x0)
(br 80
(br 103
(pk 9 29 0x3be4ca91dfaa34aff749f3f3aa6596f74eec2ba5a76d0e1d1eef52bfed0143b995e0189cdfc2cb057daef57d018243fc4f1a3f9b94c2517615390c76537bb4c2da504bbcf4b275bdc863b29fba44ffe378722886ffaf0d8c9fe3ba2dbd9c9f3bdff89815c2a971fa2a566abc9fcb35bbf5a4efc44194c2429efbf964b6c490dc476950dc6c84e59ab4fc81787c4cba3f7cb0b34d6c4c4e6f0252b5e40d1a2d47e84f91b023fe609965328b2b693eb624b2943f05b7ef8bba586f171f9ac85fe04c6beb0dabf2737d1bb719c0e2ead26f256267a03a2cf91a048a2a79fda7b4e5842c2b3f4690e2e024ab4f122a6ce53e42092977b1275b35fe7a45aff775c0de98d785eec49ef69308b8cffe35a510f3f21ce57cba8eca62c6dbb9b9846ee630bfc6c2bed29e283b6baf30abc240957a9c538d29c5c2a773f86ffede57d1ae2d4d35b35442eff724d)
(br 109
(br 127
(pk 7 22 0x1289acd33dbce2e25029510fefdf210814ca7ded134ec268d883e6b9969191fa856916477cdcf37ae90a54ba26c51cf355ec4b8d32ef01c874af6a34de9fd710769252cbe437841b12c3b7d844d6252ab36ba18368d02be7bdd4ca7c0721928ec4b6137c55fc66ad24d5330b3ded0b86d8967)
(br 119
(pk 7 21 0x26d3d28390f1dcdc2a880e991570bcba83af14e5c867f3b8255d56ae34fa13f5cc57a533975fa17aef69a61d7cb7ce7fe05a1172bd0a03a5c764385d0a95ed512839d6156ddfaff5ce4d2144d4f969ff6b85bda673705c7673cf)
(pk 9 34 0x678bc14b83a537507846537cc453151583da55f6748482f19719074da14a7a6679d2a7fa048cea70e00c1c2a2fbfdd456e30ca1d2afd1dac8ff42a0d476cafb3b3cf6bf8bbb9a614a982b3dc603e612bdaea1971a0dfe677767a642fde19f4dc619625decd37c5c6c1342467c27959a85af1d2a6154cb8c042e6719ebcb12c9fcaf1b97309b894efaf613ac18590fb48ce971959e855a629145d7b528edb521e970bb3d09849476ab290c568bf598551167abe0131689f947a59aef2ea6452e92ea64764d10f45f590db77497532f09b340a84c0f4285ef68580e8d7feb8e92c8fc2d0a15f2df79bbc760bfeb3dc63704baa0d9a5d730fc6f8a84b85c66f9bae317cdcb219212dc2da5619c380cd2c25495e7e63cb4d98ff1a3be9175d2194afc9be4b1287684e3fd706e95dee379c125d7eabe830b9086e761b1fb98059c3b0383fa5c203acde715a55eebe5c63b430a465697188de912cba3b01f2c2adf21a654c3b21fb406d9e6c85c6d71626fa49b7f8dc09d35f4cabe5c0b90ff87f690beb3e7ea5fbf)))
(br 110
(pk 7 22 0x313bf2ecf3953e6786d642a05f3e1c3b191599e1672be6d237c2e59395390e677ce50e5957ef38fc97e22d40a2f26ceded21e6784a17c2f0986d75969b1dad7c484b6b33dc9769bbf690c99a7e65c6b1225372d30a2989cdf3b21933867c296f86532959e3f0ff0a5777b4ce50f5e21fc9c5dffc3bffed2cf18bf51ad3613b86e2c5f5799b14e49a1cd379fdf8cf6b53)
(br 112
(pk 9 31 0x2bc6ea2ef8652ee30917c13e7a6a729f8c88cbd790f52c5669ca8c3be19162521a6fbc367ca062d5893952fc415e105f09af71d734cec89ffe8b3b3cff3714c95084a86d21b825d2e1a0c4d67a93bc8552de77d607b5dc61667288e8eca6cf438ab8dd9a09733fd13bbe64e92103c8f0ea1dc6cf0db5dfee469b7c329b670bdf594a1ddc6982456957ea6dde1d7fb1233ac86e8b5d9acf1b9c90a663417df894992669dfe3b70c4b3fd490f4285e97af34d036dd73a1429a9b77e17a5ed2439b874af44eff21b6e370eeb826bfe8b5c6e998d2cc4d8a29fe8b74d9cbf4a684b4e7b78121aece9770d2aaf84b0a0e4341d7b346e187154b1321e2523708ece68c7b299490f1b98f71cb4c9852e377181e2cde3caee35f2ffc29ff6ba125cc4c1ecb30d1a4ae190f3b8dcc7bffeb9f)
(br 151
(pk 4 7 0xde7f170d81ef75f2af)
(br 105
(pk 8 24 0x89d3e2d40af09911d06e30eb4c211d6f015dd87a487bbf007078240a0cdeee191b8ec86d34bb8de63f9dd4d14021d7b66ff4d13dd599da3736dbc320eb6c0f2c82bc680573b8d063729f102f461cd30b986dbae74bf41b1329be412af8146f162723407814b94c03c67d9c44f172c227674fad2420489c17da71a2b90b3a2f96771b2c04a48b2e6f1bcdc0f017bf39d71d26f05dd6ee431950af31da9dc637397e82515a6b49343da0b4ecb5a43a9b7bae303c870297cf)
(pk 9 46 0xe5139ee2f2e0be7bec4d3b1194322b189697dd394d5ef31d929eee5a689d85ac17ce57d8adeedf3fbcd13a8b594d85a667b91d826e78a44ea71da0e7244704a97abce6ef1366417ccfa779b5bbc1289da6ba17a928b3bdd626e31b83de28b8b4a90b935ac97cf2bd9c12afcba178a76c6e25cab9cb3c29afada6e333975b63ade4b8a29737b0a1c9a3b77b5a65c61d44e67012a75fe41ae3ade2e72ef6994c2f02b6cbaaf612cdeeabeef39a2e325424321d5e373ba15076d2cf699d631613094d0bf41d9a61abe52723713596998d0bc25e29fc2a052dd842f52ef7d687a467079d267b7bb8a4d31d478b2d7f68d7c4db0383dcb3cf171d86c12af398aef1b99e85c64bf4a9626fadee85ee20503ceef699d0e043ca156fbf0f7b12239b7cb0bcc3d89b534ba5b419fdeebe49eceeacc8781e47a99f09667bf)))))))
(br 119
(pk 9 29 0x4cbe514d6a590ab6d548a8d3d6daa80e17c061fa3c048280eaa8d6d8b06280cfe1971a2709a214c07ed3ba290485a2757ef92afa0dece572bdc95e7653129fe7301ad8e413f03520f68654d7091754c07394cc971995e16bd658be4b25a425fa27d0999f654ff19b7b5b0df7c07025c94f8f065be723b469dd2996d6e579d3693380edb9f46642ffd322916640afd216265d0bcce72399744e5a5b7548f1fe960fd1424af69a0d2aa92ee4afe30b20713862720544e16e37c864b63b5cfae4514dea273729c859b6b8956937719dce45389c03cfebdd609aa7fa26d4df2d307901e62d7330e981a9148b0ceab8c171a478fd08afa2bafdcf70a50bdc0a374ca519a275a7fe1c15173a14b9ca9d6904b5346f146b5d7d69f02a64447aa1351e3df69540e21ea8b1759c26ffa0dcc6f8a91e9f70c376989a997ae319a5c2f2e914bb442c0733a34abb6365985bf5693bbbf33a6462ff2e8ba154ca5de8fc0f6d91e03a34b4d38775ef77d6e3cf)
(br 123
(pk 9 30 0x8b440acb067df2e9918a27611b9fb2fe42a0a59da732134b8590beb59bde93f8a42c0866878962bfa42f5c522117c4070cd84b11ba5419092c9d6170d9fc2a02e2f78d0a5e8331a02a771517716957a8a378fda71b5d45c5ac1deba28f634f93f1b80e53543f048cc0acb0a9fca5d26b478888c8befb0d9d6219b6f689c2e850abdc6ec2b49655fd42649e4b68540cfa6eacb0a345dab9d6f94df51b9be7e3321ba4077186e7641969cd05f0b8c6e03a54a4ffc41789c0bf694aa0c879afb01c851ae33daf10fdbfe4b8041237160b9d90c89cfc371d96da585deeb2ca35628a629c690df6f9711d854fbd223425f2e9696ef03b3861e43c448e64b2d33275e2fd749e545f9d645f8bc5a66c5e26298cc8795ece639a13337fc2f22fc5d983f8b0381eaf7fba42f04b8ca4b52cd9c37e5ed266d7a6cdf17d4c03ed1bb09480a8bf16f477bb989cb9696717c0780b998985d5a229936859a21af1bb0967dd4f)
(br 127
(br 110
(pk 8 27 0x185455f9dd1f941b2c94c7908c38bb277ba678299bb631e01830c98693acdf2cf6afc1e0131ff584bdb95f977884d150f5f3fecd7e90e4d0aabf33c09f30a67edd48868f06c963417722e7cd05ffe5c971293536759eefeb57468082f46e79c854cc9771efdee09bde171994bc6d8484cf1782ebd8701ff30fb48f0a8078b98a4cf3344e4272c2170bc52b2227834bc38044de2150a632df4385c8584b25da213657004b1cf4af6933d8f8a0cc3251256153016d269d79c934eb0bbbcc3deed5)
(pk 9 36 0x65bddf3af0e5a6896465eb8480c5029ddbea4b739223914b57b50aefdde4322a5d4bc9a0785e0db38ba1364d53565cb0bbdd1513ad2af32f5cf6b39161c847733e119c4daf8c3f2d4d0233f78cbf6c6d507962a2fe8885f2cd04a155f0d85e532eb86ef02a652e0267cb7308513abc67ee85612985ea2f691ae5df90c0f33d98b31dbda5d57df2efc43ee9936ccccbe2a42a07bbc2f33b0c049fd9a33aa72fd2559b09cfdd2d29b3caf73fa1419a9caf614db32e94c0a44777e157d661e2585f2e7720d0915cabddec20799f3c8739b5c95deaf0d88a768473851e5531ae77ed3f8a686134cc522a010b9099ce6f96119bbc175d06615e1ca60785eafcf144cbb353b733feb19daecff74d7993da7b75c9634f6f7ef434fdaef17c66093ade614d21352f4cbd1ed112c94e7c67b417815cc8643d13b8a88edee971ee5ff8e3f2ff6b8085e9739516967cccb7d0e795eeb1ce2d56661bbf679cd1e6bb3c670207))
(br 133
(pk 5 20 0x71167e8bc4e872919ba9e9c8fc7bd23b9bbbd9e29e6946645f19ea9cd69)
(br 139
(pk 8 29 0x16a78528249a7581373be4955d26cbe61fd3a5091a4fd341bd3093eab89f20bc2df69a37a9d627059570ed884666e02708edfc2682f08dd2aef21698bee247967da3aa9b905bda93b8ba811cf180f7b7fc1577d0ea2974a8edee722c9aff198b82cfb5fef4afb971e3de93a4be3f41e783f8dc5cd82f0a88d8f4c345b612e1c2f7b5277c93676f70d8f62eb41d0a954d8eca6e3160bda6e28712c767e0b8089b2e134be1f9b8df7bbe4fe3fc3fe0bcf67)
(br 175
(pk 5 22 0x44e8788a4ee92dc5f669ccb2df049769342e88ca758c436cf8a1349ed7aa3703c1bff)
(br 125
(pk 8 31 0x1362690df67f3d19a8c39480e4f7c90f0b9742f1fa9d06df4c8ab97d41fb7d2b39ff08eb546cff21fb45d74c53da7bfa2e85ffd6fa0cce26a64ece94553186abddfae91d92a6c5b8c6ee78674c8ccaa7e190dff9fc76a779a2b3dd2166e4d89a6eae77d8be4341cfe3b450b29bf4187fb447e1b41bddd4ccffe33abdcfeb9d0a7c3c5f7190f53bf42d145c3f3705a2ad226d56799e5d9a09)
(br 110
(pk 5 15 0x4bdfadbb2df283421761188dc77b34865319bd269173c8f3fd3c7bed)
(pk 9 41 0xa2a58455d71b86f84eb0dc4e152bcca55f6b6c89c08f9aa2c1bc1dfd5f2152ef489e6c6251136a513a22668335eaabe2d9f967697b5a6f70ab738cf5d59709364d8bcdc55c2ba076a65c977a3f4192f542a955e84a70f55ab5cb2b4b6c4a623dc289df5bddc47e85964b8b3ad3237e934bcf33585c6435ce8571e6ea0c7697551985c363bc2a88b0d10bc9e0542a5dfe83b3da75e0225a4edb1bb885bdaa72695e970795f1a4780e22b6e7fc4c06aa3465578562730c323121927d37cba443d1415ee5792c0b84b6e93ba6e779889deea53f36e3952b89642af9134334e0b0bd5f01c7ee1a227f5308d5521f13a57da54aa12af815b6150b9fdee03ae91b961fbe41e1fa27e314cec0a85ea85e03b0bdc6cdf65a221941bcd3685748535ee027f0286c2e26f782e9b2cbeb3fae712edc32e321ba5ee038ec7e22781a9bbd27970a67edb965ee056980e03692a9570ad3ed05a0e45fd782f1702bb8da6150b89b4e38fa7bc7ef71d87f692274269e6987e3b1efa2facf87a2fde9554e953fa15690bd89814eb41896af7cbdcf5ed5ce7ba88b8ede6efff0173c970b3fbfc4d3767))))))))))))
(br 104
(pk 0 0 0x0)
(br 106
(pk 0 0 0x0)
(br 80
(br 192
(br 158
(pk 8 32 0x8ab335d13fce993ee65277eb2338b40c2d51aef17dc6efd2e4311948fc2aa2528b34a47a7c46db7b55e2e292541c77bbf4a478efc0a7cb313b5d97abef6b6e2e579f9a7c33cfb60b7fdf0fcd7f6b8ca4e616db11a7d2e47876fe3d26e691385b6fdd3355e17cf37fa85bdf14f961d134878edef7c93e842d367e590285e854c81e3bcfea80bda7a1952eb8961535fdc157722bf9c5143b9acf335af083f269dcbd736cd7544e1937)
(br 172
(br 146
(pk 7 28 0x3d8a6b872032b16ad37badbbbc94e4ce55a2aa9b43a4d9d030bc5b8a2b234248745c2cd3dd2ac5731671789fc8737acb2c6f478de0f3dd9722b586f4dc6a4d9a1565a64567f0bd452e6b39acebf1388b13b0a37fcc39e34f0a276781388de4793d88970d96153752735a2c4f3edf)
(pk 9 32 0x256126b6ded4f9cd5f149c875ed4998f6dffaabbf23c2c6eea1e52b5226b6598b011b8c6fd6110a25e0977a57a6fedb8dd61caa43a5058a94bb9462efdcb8c89846f7c2372175468a839a35f89162560977c12853ad853647b5896ce53362a545713bdd7bab12d8ca26bdc7b81c247a2a6d3e2fbbcd66f0eeb17baf74aa4c15e347bfe10ef5152a15eeefc0198f57e89c8faf37c54f74f3c54bbdcf7425df9bce6afda591e38f64222d406a82b893bf2317ac2b139591a4684acc464222d6be42bdc4d4571bbd0717cd6ff1babd54abdf9eb87ed30edb392a0e3e06849ae4de39ff3f6148539097ba2b7f08b03615cea25fa91ded226f755e4558ad96eeac4e79fe6126edc2b67bfcffc43b144ec2855b16f1ce37512094132557ba8ad8948edba4e5bcf21e805b67a9f7eb6a165123b1a74f88f095e9337bf513b94a839c26f1ad98f30bf8b67ff6ba9dd70f7cb17136e5be7a7959))
(br 180
(pk 9 35 0x49ac43bcd64ddf7fb91898f46a7937ce61c73eeb89575c11ef8c6272269bf092a9a7d47ee29f7f9650c39df2cb8f343f3d41bdc8a7bae7244ffe851182e7c81f116dafb73dd2c56e3d75119482b8121d1e1eeb967a4b326aa94e5a8f52396e127489a72527a161d5571e473aeea5b35ef83dcf65778c099cbbe5b3af104bbe10294f9cb13c5557b4467fb86ce74bd3fc6fd2e8f2ccfc03894d9c8deeee375df2261bf09135fa9e5c4766e1eebb7c2aa716306e30effdd2e21fe259a5b206b32a154df7db73d48efd2da8bda4304b5cdb96daf1a04fba52ea44f9a325986f7282cc513549da0e7fae8c5c782741bd16fbc5897c84c31af3fe3426d53fd97a1c0e1c535f4f96646228c9f85926beb4fa353d832019dd1d366c7967c4ff3a5625b75aa94d6bdb15d7ad3e2321adc588652a122c7da59f50a8b7c647966045aa1)
(pk 8 29 0x373974c3a7d5f33dfc58b75b70e6036580b2f7b5b727f8966063775cfdf74378310e7e39d7754f9ed78e459393ffeef857d18ad33dbae6b7567bbd0641ef9ddeea7d9be64522775b12f748f3e8af3189c37cbbda6f41784862b3977fae59885bceeefdc69f11d7e2be8cb8de9777e2d5f5b2d3e235eb2033fe930ed9d2a4efc0826c5749bc86e37ba3b15bf9aec249f1ba77c36b01eb823a79218ac5f5eb7494966fe830dfba67dc6f68e77c05cc6fa56276101553900f183dbda6e121f8ac3789c57eb9ea47b3135b617e3444f0e5bf30ee036f95f7acfecbc090b469ad55e7f688789e54c2e69b716dd9e67fe9659caa21ebdca0cf456d76fff854df19))))
(br 162
(br 194
(pk 8 35 0x1d3de922585dfeeecd08afd2e1a54a39cb70165b6e374b9d30e944afef903f61e90b9fffe2abf23ce92301c66bba4a9c5986023121321ea758c634ae051b85bb08b6e194a5d1191e3f8b4b9d66f49e930d101d73cf81fa5e90b7c91eafc46039d204ac3fbfd062fa9ca46345668dc2e23c3b60bf53a44daf12b0d519aefdf847b2ce2b96e2dc5d3e0b9bdd3329b7c9b14ae0e73778cf94fa29bd9adb11bbf6b059ffda0d31ba0e285a94a250b778df0aa8568f7c957da03eb9c67f53)
(pk 9 33 0x1439ae48e31c38b7ee9258945fc6f9f3b80ef6bbf4a95c02b723dc4a6296b8c642a2929f4d8b16e1656e9187b6c490eb3226af6d7a5e86c6e6b23d4e7496c8c4b3695c4a2e158a52c5710cb6e3788db74ae5357e0730edb120b14a57f3a75ded3dcc2fe95c32c4bbf491ba6db6874b9bde79f033db2a0d91eefea9842b5301f91fe26a0cf4a55528b7ef439031b1852edcb202ce94385321192f43bf5a6efcde59cf9652ad92a3280ce909ab730d326f4065615cd9ffc6f9624c3aecf3f16440c3d96247b6b9652b6e95cff69ae75dad77b8dd9af340dde6c532594aedb8650eb712ca957da3da954bc60af4d4c1b781bbf457f8552e995b1352a6c0737b6d0e52b9dc65930d2b9cbd261cf0951edb77f34fe6098a5b7439559aef294ca5d0e02b326a6dc6f93fc5d2b8b11909b8967f5))
(br 158
(pk 8 28 0x1fef9559c3d028d6759ba8fdc616ff35a53fdb1d37b8cefe976259a3fdfcdc433ff134c6e324fb8a11ddc8e47f6b3be7801df135eebfd9e598b4da356dc45ce19acd8895625b4f2efd2ea77bb123b7f9085d9a0bac9cb3c33030773fb39cdde3fa14f9ad2eefdfe959e81a57094ffe73b1fcdd890b9c8df7fbfaa80abd3f9a2b02f6c058f15ff1590cb94af85aa348f4ffb59ef71cd9bbf4b9ed8198603948fcc286f9d7)
(br 160
(pk 8 27 0xc321e064fd990ff2efc77924fd79672fd2db7a6b064512557ced138ae1d893fc5872dcf5b762476cf7c8ad25a6db1fe6cd3b9c4a867497dbc8b5f82d1e45e2038fedbb89ac56431dabf4ba885b6dee949183be905abe7a4dfe7439f8e294e93be31afaaab7c8d3aa064a760e72dcdd2dadf9570c06af8c51b0e40c7a01329551124f6afc7ed361d1a432dac9dd2267cbfa570ef6ec49b73f9136252b9496cb51fc2ca5864bb1e30c54db90da6af1fbaa57512c4d98f3b7b6e79faa291786236d8c46f30c3bd21ddd228a98f05895becc5bc486dd4b97f27ad247afe6fbe4d)
(br 172
(pk 8 32 0xb37ba997fad9bd29b5723177b3536f715ae714e595b66a6d5ef7491dc1862f759a44d36f715b876fc4a052b0eea47b122d45f7198657816afa1cf5259c47cb94913f510b5ffe5792859356e7e9b95fed2beeca57e68165512f4ce56e1593573a7c6b8318b3576517d0b848702f0a4abc4b05f7e85378ed9c89e5c85ff11b6c1bd6d2b2f226a59aea8f601e18af5bc492a26b8d9a3b37b74cd14935b7b7df0e6597296e956dd89cf4f210eff01afd647647f121459c22b7b4f472c44d6259eecd948c59a2fbfc854237206df17dbce5ee1378c81917dd712ce7805bedb3b09b2afe2e70518bfd06d317dde7a25927fe105cfbdcc2844ffbb548a5629479fa39a1268c2f53e16478151a059a0771606f766c20755670e5b8b530cd38de235e7889d2b9d7)
(br 188
(pk 7 27 0x12489fbdeffc91d73d63ff7cad6e44db737529bfed21a79113d72bdc876842d7dcb6193f87fa1492260e725eef09509bcd6a77fa5dd2038fca50eef4926b5e06250f61b927fdc4dd16edf58bf5b72d9137b83d9037f559916efd0cb8daf1a256ba0625f69ff122508ae950cd989cf0b5f9)
(br 84
(pk 5 21 0x1be5725e68aea1fba87b375894335d09caa962f70c8df9fca439e7ac8fe6e39af)
(br 180
(br 165
(pk 9 32 0x2235544ba62749b198f57c071fdbea7d717c1736ef2c6ee01d86af2130ab2d9cdf6b97d24ba169b77a034c98617a067f3ad5f134df77e908bbf561c85e8ffee0be200b3a068a42995517c4d70c2ae2f7f691a6ba1c5a65a5bce732075484aa4d235dc8181c17c4e91531e46b0d64df438dc63469fcba0272acdeeaad77ba47a90b252774c9177cffd272bdd23dc40743bddedff27c2fa88aff8701c05b757dee7f4fb891e8d7b44d756b1be7f499f2e91e311ba9dc55f7b5d4e6f7451355484d652467b446eaf74b38793884aa46af3585e8d4574b916e74d9b8877e97111beb65b133d49dc346b39c53d9c67c437298f1bf461c1199f7dc30b754696a517ffba28ef934dfaa2bfbe7731e9f7146a3cfc552d420358adc5af11aec359187fe51ce74c39c409a68467bd2269dcd651ce047723fdf1175c3d96fdc501bfcff72a1ca39cb2860a9ca8d43ad8cea26b3afffba7f2b)
(pk 9 29 0x107267dc42a2f9fa46cb2905a7cfee3017a5173752273f05d8d3d6dceb02962e971c921f7e1edd71754abee718de64d72277f8a0107f27f65cd771b921cb2d72691a7b5eb6e9929714b962e34f93f55d5acb1ec05dc89dafde5b1cc4f8e60af3c1bd6263193e5226abe6b74cc93ede8d2646e593f6b91b138deee378bc8df6897df8a41fba89459c9fcb18ff87721dac7b068d71b88ff033ed72bfed77e731185aac9cd0cfbf360fddbefadc3766ffacc89c64b649f746bbfd6eb34386476ea233d2dbdd55758c5dfa62a967da230ec07df40d3252723d26a1dd4a2eff8c21f44f51a7e6bd385e65945872e5135fba3d32e2740c5f4ca154e17a5e29af9a37cf68f49c40a8d74cf9a63f45297537c9af74df72947dacd3751a3dd703de26cc2def9ac64cbffaf032b35b23d915c25e1e280e17a34836f4fffbda20d624d3a4ac8d2f80cb4d4e780d979ba4327b81ac854165eb2c07374b66f219dd3e236dc4be031fbdaaf9ca155b8b50651e4b8019654bf90343abed31f85481fb6a96604e3eea1))
(pk 7 23 0x109b76bdadfd7e98096dd2ff399dfbf5c98f2be1d069977b94afc49ae81bdacbd891cd7e69e6cd6dca4e73c0fdcb35fe5273129abd9606b2492be1da642e962657389aeb7618846483370ca596e865edd2939f75fc3943438be3921a1daf5e7eb1e023de194ddfec49b77fdf)))))))))
(br 158
(pk 9 28 0x19e2b19916274f99cee6f1a486329ccef421c59fbd9a328c43a39bdd08afa2f75d3d22733565d718bdd2dcb685219675736c54431416ee119dc8f19acf4c34e78b2676bc27b45ccf57cb99ad344ffe1a59ad7159cf8c2dc76efcd6974fa29bd44eb8162e2b23d6c6f0be3406819c50c84a5d47e334a16dae2e25af2cb6ed5de61facf09e7f744ae6973dbfe7b4042fc314ee35b5261db24faef9df99b5e676f6f74a53ef70b399ae84648acd4290ddee31dbbf4b99dfe3d6b22b99bceb7f1fe666e46b088cee9732ea8436b552cf57ea2e9f9859c1d8a7b71237fb9bf263d379dd894549ba8b1edb31996d26aad73fb0856033dd152ecd7797466c26177498acea2aa4aa19a10aa2a14463b70dd5de756b731fe32efa0e2b40cdff718b0a79219a7ae61a77791734d633214a4d)
(br 172
(pk 9 32 0x29725d3bf8cc7b6d9a09c656ddeeb87befd1f6346f47a791a45973229ccdb730e2cf10b0df6faf625df85b8e0c269584d397f27fa84d59998de6e3949933c4e3fa01166dfdcc4e699afe7a53b9e78afcf4fa5cde09439be874a8a330b3b9fc56ce43aa8553ee191eef6dd1acd7f92b8eb82d9edbb7da68365bdd321d358ef54dbb3c8d6ba70589ae4db5235d78ce463db0a23731cd08efd42b11b7ce539998676b8a22a111eb8ce27b02eb3f840299ff4d72cc059c8f3ba5d018b57ecd1bdacfd73087aa97fc5b18d3c9755f91e7742bbf0b1a5faa4cd05b3bf8df5e39bbf7fa29bcfecb77fb48beeba9c73e6699a4bc54febabf7b442275b3a03077a9bca4fe4621c63288bfd3eb6f05eb9fcdfefd3eacaaa23330afc6b3acded23c2acb03c3a93a7c4b1194bfcd6eb84718b396b9ed6f399ad9a41cbabc9343d54f84714a42627)
(br 180
(br 163
(pk 7 26 0x1d2ef65abd0a589bdeee1d9beb05d7c867147a34f97a4e659975d5239dd2198f80ded4a92ffe323b012dc4ba949886f4578a603ff6f0b22bffa4090c5bce69746ac4afadc204e2ac84d25eccfcb319f51d6ffe3870a804b5)
(pk 9 27 0x4d1ceb9e6f52e09bbfb73bfef4f8cffe09c873109b4e59a1966df818b281f11ca6febe68d6a77f87eab139feb13fcd7067ff49bf3e6fa0d4e313eba4568d771ffbeefdb90c59e2469caaebe11dfbea5cffdfe31e8767246ef7f90aef0775dfe7b859aefc7aee71e33ffa4f77485a062b8d35ff43daf3b9cc630eaa9742d064344fd439df21b8cfcd76f2d40b7159b6e72a344b1bf289f874a70bfce5d7dd059ebfc56bd61795a984465218c4eee2d7393304af9a17fce58489dd6479567c02463f77bbf22fb4ff7a70dfeeeea26bf77cdfe3189337f948fc8fe26e1ed6f4b8f0f028a7a7d0b15a0dc6d3d706fd85175c051394b7c2e1d031f8e5aeefc3a6fb3aa8979ace389c2de74ba062b419dd6215998a30e1fe14327cdcc261dfe909ff1fb8f552116986e3f877bbbc3747913a7b0ff8d44c48b3e9e96ca2e36719ff444e6f9a198490dae3790c44bbf0b29f695feeba8b3af04b7ddecd199ddfe4d19))
(br 151
(pk 5 20 0x116ae11348f57d447acedb2c985fc379562526e94699b5e6f7b4facf)
(br 176
(pk 8 23 0x7c8ac33c4e8a5137fec386fa6211574a27f91b8ec2b4f681bbd01b6dfc31a9e92c46e02fadb63f07b387ae5a8426fc04fe8b662137b5c11d14d6ef9390e45818dd4ee4598fda7fbb71150f11cc6ffdcf086d62b33cc649dcb89f2e637554fa27ea1ce7a7fdd29fdcea89f3439fc8e7072b5657bb8f77d53b121fdd1ddfc7577b310ed67f723ac3f42121feb84d0a4089a5aa031dfdd2e99c12e9a235d089ba6679133941cf74099c5e752911b6c89808ad448dce61a4242f1fb89c7ebf98d6eb148a023f0fddcd6eae93fc4e5510d55e683a17b9dc3f67517ba1ff79eed6eb3f844fba4ef0749a5c53fa328648a12efc89dbc76f72276172396b27e9c6fe3df)
(pk 8 24 0x269c7da1359ed77e955bcee8ae42c65398e5c61f88c9acf374e634a14f87a4d373f59efe699a687a4268e7dee2561aebfdd1d60b7343a27456109aa48ade35dd6cb44edb37b134442699161d4f48eb395896dbbdef545277c4f2e1f89ae344ec4b6dd26f7221f384ddf12a87e9553937109a6f6ebb6d8937e134d69f3d457b554ba4361af1d3be85778c85d3589ae304769bbf74a5cde2ed7b120478bae6ba1948646f270908d9ed37b8246546b8f4f93f139b61d4ba353e89f8c3275fd0b749cc56c27f227377d22b7647159af084a0e0af0b1e49f8c164d10785f5e74a8d6e67f0cb7cc2168d3baabcfed65e152cb6e51e2fd67))))))))))))))))),
(br 120
(br 122
(br 127
(br 111
(pk 7 23 0x1c85aba9fcdf9f40ae1985e89486be7bff82eef9131c6c7718d97c4742f187a56590f329fcad52a5b3e8bdbfcef1b668362e779ee873cf9e3c4b489eec4e384312faabc2e7aafe11239e17490eb34d7f3af2e704a5e79f5029f5fe77210bd3e0ae43cf41dafabc540de6b3c85b2175e40a9b01e2d537965e7dcc1ff04bf7319f263e7bd1cbdebcf62c7fd2f3c47ac7150d)
(pk 9 28 0x179313eef3c715893e2489b862582b9fcb2328af04993b3e8fe3b6246c6df1ce47724923b9b266bc0af9e7cacf6085ede05da6df661d83a3bc717d9ef94deaffd179c70da6c86cd778ecef5cfa6153bb2c859ef7f6215f425d3fbf7e42ecf05e442dd5b5c6cdf33f2f34226944a151da76dbaed838e6ae1de398e2e150d1779ec7c48089f2958fe7097e506b3e15821d0edcb12c444ab2b318fe536910297463a5cd1745c478971d22e34d85ff4cf04e9b2e9fc8f15acd5fd5d498e3b55f991b7938e94c7172ebec560bdd9fc1a7d7f8be57cd892bb09f8cc7578d8ba77cf6c8f3ab49c4925b2cff38935f5f60b792476fac55db2fb609fd2acb12956778e2b5d9f59a55e7bce86f4f9312e4317a7f6dc3695cba47b7b31fed5e92df1582a94439106df4624345d5fc20b86d826586c2bf11df8e30487e417c9d2bf4c1af0eebe49d83961973c3b7d31c6cab0db3596055d85522f3e263b8c44b8b3cefb2d318e76b2de6421a6392c493bbcdb2867d0de11b779e387ad52c5ab8856363bc6fcda84b2ded9a5d57e3773c365b12e3b12767d1dc964925c23a0283bc58ed5d5ec20099bf3e82b83a95ec487a4566f3927e5cf5))
(br 139
(br 123
(pk 7 27 0xdef49ed921bfd3a1dbd5243b7bd9b8e27c8ac6cd79cfe04476a742f194f3badd8a57463c77f8c456fdf93e72c4f4c9b81390c8f5da9d4924f51be114ac8376c9da48c68885c464f421bde6a4849e07fb9324b08f8984c74f5a7d)
(br 90
(pk 6 21 0x65a647690dd23b0bcbad3497c89643dfe9d1bb0b64fa078345d2136b3cf87ac61571e7d7fa75259652d31d)
(br 119
(pk 7 29 0x1b112dc631b1358c25cc81e08ea740dee27e7abe2923c72c98ee40d3d172ed119593a7325361748317b79a75b28885f8ef40f2e3d0af317ca56646b1aece5faded033fa50b72497576f7539c93c52ead031fc34fb17c74dedc2b39310ff8e23598c4b3afe99f40d493931e74627dff31c9522fd7dbe4fa3157c2e6e27ad)
(br 104
(pk 6 24 0x779ef525846ecf7af95fa9d1ee25ab948742f71a48edb7c716ff9ec5ca4e259f54ed3598c6f7)
(br 113
(pk 7 26 0x149598fe6593eb8c8408b126d250eaadb7699d655c910f3181787548143f8742f52ab04e8f3e8ecda047dcc4e147a864967f57f83952b3d8eb7ea54e67f9cdaab6247dea045fee4eab44aaaf1de63b624e54c92a06b33f8c67daf83baf91e5285f90983bf290bfcb1498c867e1e426afbce38451118a4488fea9c05cf49625d539c11ceab5c9063dff8113d447)
(pk 9 29 0xad4156f98796e85c2f97e8cfef79987b08e9ead0c41566ab4ea4a9da6ff3a844c7f61ad1d1fdc82d4feb53c1bf1d3ddf366acabff187b3e49b2cbe90fd6d2e987968b72c9ef4e44b05743c71d26ca566b8d52d3ad4d30f3ade6ffc752493fc4b25f654ebeb158c7a4b2253b30cdb2dfa2f8bc4a5217bab6e0e89eafad17c76541cec5b84d9ab027922be3ae56684af99bdefb3627fe9395ab96bf476a4e3d328964295074edc69d39c731e489258cba15e6984c43a41cd8be7f444b7d274a6c872cab10c93b31ddec33a2133670a1bd2ad647bfa25a4e72954ff284f0aaedd384f281dea44cbbf59ba2ddf309b85e054eae72664a9da6ff7d0939ef495273ca0ae25b6e722e7d63bc74e367bdc70bda6925908f7a942e93c888413994d31ff4b22d5224370c622b4db342e7f25279f5f3ee12d96e315be52c90d3263))))))
(br 123
(pk 9 37 0xa443fd1d94a752a5b59b5342f18a54d8c6afbce9909ce0afad83244f915da75bdaef5b27f3e93a20de948df321bf78157641f6539fe47a9e3bde74afc9dac61b9bdb23193c1e2531c714814fac70b8c61ba78d8f47a6f1b3abbc89b136256303dbf8e66c921f185b4f36b6aef4aa45fa03f04a69c608dc635986dd5ea10ef2c639fb8263f7bd5d86e5f2c8acc71706f09d4c886f6324ec8da847b967d05efe559bc6c1bd6eb196db577aceadf6d965864ab17aed89b5d5fa4456953f9f50c63539da79ba8ad4e953e85c529e3ec971b1321ff125fe9ee35e462fd77b353a44765908c63b7dc3be21fb25227d3fac6deeae29966bdc6242a77f918f9420794a6d32151098dfe6f938f4fa7f57ee2d763e12c6cb3e5c12589ef90f71d240a7dafb086c84b293896437bbab8ad)
(br 163
(pk 7 32 0x74d4d21edb90cb2c263a267f4dbf6be5916a40cdf90cdd112df11e4a7a76ff1d3fe4e8327865bd478b32d82939f65aabe2e31c749e363fb06298e1b57df3d4617ad5c344bc568b596af81bde4a6d53ba9cb893c5e0dde46fbccfe47b0b8bfc75d216460ec349ef739445271dad379b888ebc8ae95227d9836e9ab)
(br 119
(pk 9 32 0x6783d666e17418ad9eab45fb4c0ae19b52532159f296aab70268331e8bf36b5c1e0dc6c34580a7262559661bb27e8a82f5d1746314d10f043c5d59bb3c2ad98a2e85ffe0b2adca64ff1b2e85359ed92303556497eb3ee72ea646e55c2e08a4ff0b7e9759ed9230a69f476c136a640f478f349370b9fc0a07bfc2fa5e22a659e078dd4d7c58d8f4e3124f98652ad76260bfe86c7e82a4b1352028a8a557b20bd78526eaf7ea49745e7b92b8271d5abffc1b2ebf55ee31b9ee93fe4a8bdb50d3058e05719f405ab0bc2b5f4f2adfeaf7d68aafbc26722bffa60c89b4dcff050bc2a1b9cb1c569215609755f36cc93255c6dd967ce968944a620d0ba89226a5e43718c6c1488ad073ea6c5f0caf371dce2ad0f372ac83b046c46dc73ac1a5215f3fd1b4be9b158945f15a5506fd213916d45bb1c9785c9bb9c17af7f883a557f195efb24f30567df3939e076f317c696ae594d9f42aaf92d971d5be57d6318343606eb813caef385d935f3f4d5f1d73bec2eff35c6d490af952afdc122e78c4c97d659290c8c695609c6c7c882a25af95cebd)
(pk 9 37 0x4d8764a15028ad11f96245f753bfdc360b92cb2435a17aada63a75cf3dc76592182fe302ba532cf9283a755e3fdde0bdde9d5da54f393d2e31de38ad367d05fbee3c2e6e87681528179fd66bb45f4daed071bf4c89fec7479839e3fc5f5e48b1d5edf990c1ef851daf629b4cbc26e30bd73a2396591f7a8e9ef7d9fd768bebb0c96b8d36cb4c8ad2a7d251da19d2637af76aee9022e1929ab92e15dbf4a5e6ef38151e2aecf03cdacb7b105712d7d63699fe3b57c6e43c0f67b16ab1965e7256cf5598b452d2af37e9fac2f32592f958da607de4f9991feafa22d32181556ea3a0ae3741d63c157a75c861ad18c6e929960ac61797415d66009a50ab8f5e5962f2b7aa0da6af4ef11844471db896ae63ff8b6bc3af5fa5d2be75e6e2997ba4e259caac3423de8b0cff30c63af7718f45e05211390e73f2d01896390d1f6be12ffd6acd569d247a5829e7497b29b1068ac5f2cb050a370d85d7903d2712dee2f520561d6dcda95d921ee95ce2d72cd799f42ffe1de7bf46357ac6370b0be2853b2e9a7))))))
(br 171
(br 123
(pk 9 37 0xdcfe3b8ee049643cb67b779568a037b8ad2a170277f3e824abd924a23f104bcb6709ec879da32538966330cc79e76606d3b1ca6e1be25dfb99c4b109ecb081b6dabaa3398c59020ab8f798ff91f345562f70c3b0aa3c1de5b1ebe253882645ee751b57d8eff2c72afd19f8de661e17c281be21da8b8ff949612c9f75c389942b2dbfc2ac721ddabe922ea1301aa31be52ab6877024b7d94d7c247aacc3de617c9c5971e5b7792af94baa271d2dd407e41df17caad5f0bdb2957e9550e598625e086e771dd0c129579965c6ff2f3248bfc7257775af321c3f93e9da64690bcc74788f7f218c3fa8f9ef3e5b59ecc7d5982afaaba8c90a34e1266cde97692150ba0317d227d42b7b598ecb3551b614f0a58ac15f755a577793d4861aaf1cfa2b210db5de71a38c6dae12c242e6a13e452abb551e84b096ca6582aa049b91ac3183aff231f578e48977b5ff04e4892b5c8d52aac13d1b0dc1bf33eb8f57d76ff55cae48b6954ac2caec96f)
(br 137
(pk 7 24 0x65bfdfd824aa748bf443c71babedb2949cf38512cf9677b9fee4b392064fff2f746a64e6ec7c9cd149c5439ff1da52f7496df16102de655b948d16cb4d32fadc582372d8beef5da1401911dee92674f)
(br 119
(br 106
(pk 8 20 0x5d0769a9dfe53d53dc2e7f1d96e3feacd89fc32940d951d7ae35c3454173f92a131a799ff4f1ce3d91ec4e546adaa8d46c638b0d894ddb259911dc7585c7d777eb6bfc6a63d1b24c157aae78371b493d6caacae0bebb38f759fa953651913f5e57a2e91a0ad7aa52d92ae0884de1360a4e1e76283b6a3cbfed936b55ef633fd562fc04ebacf5d854a4c3db2b1d38f46fc61da34c77a353f91e7d177fca491d9149f73ddcaa770cb8c171b7f8dc1251fd95cca0b55911d9ed93ca67e09775f85e2c86ab096518bfc12efdc97fb53eb478becf01764a22a60d395756c60b77107aa9eb79b8dfacf3ca55c1b9c463de3b65827d2effc5f3195e3acdd54abb9)
(pk 9 24 0x2addbf52a4367abe7d1c9a91b14917a46f982e7646869220baac1a437d827799ea473dfb2b91a911a90cf55f63c546e1b31cc360aec813696911aaccc7a573e90d2a0d190dc2452194a2aa9c5d442dfed30d9f28c825824a560c7d7c1b8e6d6ac31ab51a8f56c5d57ff834e3aac5f53adf869da928ecad46a5b09c16bb57ed2d4e3605d58ef1b2231e346384d5b041a1baa3bc5f8178c3b1c6a90e554af194a835f65608b1ef1854ba319f4eeff95cc769695cfa1704855d2722f8ec63e5494956d3705c6daa7b8bb4eee539ba29ee7954e4eeff06e97b6a4a6d609f42e152b7f0dd073918d4e16147e54abe05362d92e89670f04258b3534271cf92568c5024b661b7b71aecc77a6c634b9c32fea0ee31ba2a9df4b19ebf8af96fc7be546bd89555a974996966e9394e8f1b1ebf46e9ce72bb49387821a3d292346cd4224f4a5e69523d15b27253d79f73c3ca92fb0477a8d3121adec122b599f46a7f77d7))
(br 139
(pk 9 29 0x1563cd76c23e1e2f7edce9b6cf48be2b753e928699274d985c2cdcf9e04eb8765910655ddce6ce7babf5226ba5779d8a978e2fbf53665a136cb359e7d31ffdd522253b4f2af6a95cb7d2c234a6c5f4aaedbd908ca2b0683a1225b30c99f960759bd37399efa171f6abaa46891fc94b6bb512c211e094e70165c6846b7597965dd79db5d52396cb73cee514b5138e63891775b52b9d973fe8aca7cf0e456daa5544bf78f2518cf7436656a10eccf9c79225639ea4a6cb25b98eeb0cb8c09911aa5731cedee3aff44a8437499507756f71ab0acdb136ac72df9d96d17e04c8a5495fcc2fa3773d3c0ce385a9da48958e15d571bdd3604a11d9ff6a554daed24d4353720e370c8ecab9c566ebddbd9fc760d5b1fc14444238ecfe6e8dc95b65b6f6b315ca9f59fae2dc4917516ededa69e2b0b9d25921b4c5f4db65fc04a796eb197476a4ed97531c5e113c7427e3ba8a84fe90c812174a8dc5d98a21931cfa9b029fd3cb6a7e90eba85db7fe1b93ff4fd3524b0f11113f49fd212d9716f67d1fd65fe258ac5f4d85d229293c68861cb8e761a1a8c6bb0b93c1ae22bf767)
(br 151
(pk 8 29 0x12f4834950a927345e7c3d15b63bf1d2a4a3a054775341d79417d8c17f9cef37e91252b4bb30692b547f2b7a5792d27075c8911d3ca930a512bb6395a9df24c3c4b2eec9255efa21e23ac91648f0ee3808d2e277a54dd4ae7296cda9e63bfa34f90d3a959d26e48e5b7d1fcfaf9c2ce79c7f7143068d24f035ce09140a5ce2f1b22b6432c148b343a153957b8ce21d71e59957983a9e5592427df7176ce4ab917)
(br 103
(pk 9 27 0xf9006355f2130bcf3eca8967d5562cf92906abeab3e58dcb15f16eaab59ae907b19223b65fd628fc8c62a5d8af3457973c1c875c2d8486950b876b357a15b56ae4366a6d2aeb2495913fe79f2f3bae098e916102288a359e7f3713c5d8b1dd792966dec3a4a0d4ae360485d8906a54b3245785e65f70546d3fa7e38656d9e94b05a4c683b1b93833f206a4e17b8f4a90c12b3497c92f13dc93f12b13d960d1da9389e93661571c2ce72bbd70519563a726e14cf7a36a568569a142fd4452197c96eab16158be125385d560d1a96e5d84b4c5f67a16bcf96b8c67aab05a1f38325995b381b0705e4491951117f7da141295489b8654333c12fa21247885be54ae6bc9c56952d8d71bcf3d579d8f78dc719e56d763a89b4fe15fc99f1a0e9a8a8046e6d3fa3544d8abe3541c2e953e90c760955b1c371514d792c1fdb62f9e1dc8852fe556d5c0baf82ebc2409c71fcddc82b1b5d9f463488568616724a9b85c12558a9eb1d2c5)
(pk 8 34 0x31a4e1ecb57cb9fe4b9c341da242f7a5cf5656a3cef585b5523546ba817825e83456afb0abf2130ec6c8bb56c8743bea308ab516798085c768d2957c9ec22f62509c75a89c731dd8ba8138d95aa2fdb281302d0756ba6290b888041a4f75616992a22af909abf0ae3d0692abe1793c4f76321357e5d69a221dfac0288b903788121e5e632824f290aacb24327907653532e37785ff4c3c31d8c3bbb3f0f453ca888bcad46aafdc4f90d5ce8d125c632a54ae108c9b5c7b538c87a54ad50c7b2292be1ea5e1b06ac6d30cb76afd1a2c13925768da95128bfe82ebf65a573f7bcafc4f09491a596f62055f0642bf28a3515af524854ed13f89dee31a7c85869a656b73b382134aea8d362350c8ff761b676b85e4b2c6c7527e90b9af0946515809879a6ad4f4ba84889b93c2c4b49c1)))))))
(br 185
(br 139
(br 160
(pk 9 30 0x6264b559ccd6889b396e917d47342c3553bab2d45c8a2e5ca7bad8fecd63cf737506a25bda7cbaaab1799eeabdf7e8d9617f5127296256af737ba96dbefd4b3e6afe61e794ce6f658036aee1ba4e518dbe724a160a9e82b56ac4a7fa26b9f6367395f55b0bab7c2c16e47f2db1e369788348e6a34def7394b105b99b1e518d3e8d3733556c3c439a935c34d725378ed3ef47ac266869ad5f1895f9f334d4543dcf8d3dfa815c48edab8f5fcd246bf5c8ea1ac78d6cde267156c38eeab348a9d55fa348bb18f943335b276e93785a6c62b9cc7f77e8c9e618ec9bedee955b5c2a0d61d30dfb2c4a88dd9a9f3999d55bd99ac2f53c2ac0cb7cd02a9ee4df7d38a9798333631612892927b8825bfd52dcfa9b371bce5067d3d79b0bdcd7cddecc2c73966f520d8e31e9699071b9f48f66e9ca912183c8c6ab4a96e61df1db1c32293d81bf5361d7af9a1d9485c2fe55e986e6233f17ba535dbda54e4c4e38fbd5a71be70d425aad58c48f3d1abbfd7c353fc69b2cea737f0957c4d94f09)
(br 161
(pk 7 16 0x7d9eefe2bed79a3f9b8e62ae2b3311f08d462ef1c564d7c79ba79462fec73de0c55d5af8b34e2c70bf459fb05e58b8591717dde373959b5dd5f76f5676c7dbbfb8f2ad0c569548acc9e313e9fa758116c8bbcc172fbd0ad4cbf6f8ef77ea0c7fd3473c78ac62a72be7f173eecca77d6f)
(br 166
(br 66
(pk 8 24 0x27a7975063b42bdc86af906c4eac946df9778169ecf4eb2e8655f8ec95cafe5b011bede724adba5486d2d5f0ce24f90df7fa89e0ceddf3d21bc2c9e9557e61e2432db9b55f4131d91e0ae52f94f2b70dafe81962a24e5612dc05d49e2d4b6e90f610fe75cd78d02ea9bfd4df832adbcce29e1954543b7a75f957c833adfcdf756d309ceb901c682cb681b15d3c83d962afbe4176962a5afd95618fabea8194852d452266d53f9e90268328b6911cb1ff4c430b4f9c70bf3d03be2dc3b81e960a59ca174a0bfdbf486dbad944c69d46446a9d759)
(pk 9 23 0x206c2123185c0b84a0edbbf9c65a8fec313c0804e374a7a4fbe35ebe4f731bdac8d6bd500fc9bfd4df0130c54e62c1a4ac49623def57c76737685b8f1ec8b4c170afe7e1e0b6d00c15020af53fd5ff73acf82aa4cd419ca29632a4e0446f5412ea97713059be34fd14b41da6178963cade37cfbbce6728566bfdeeaa9f561d897aa9ac4b02be46b6bb93139fcb0c9be72f7007b1e2dfc63056a8f42f049e538c59cbdc1aaa9e31e551506fd613c973e2930e4e397ba15d23d670c62c0d19f913ce4f916aa6199a1ac3ae3f93dae61a18fb955583431b6859cc76929eb7ecb2f3398dee8f57d897d6fe02520b7231e4b0374b144599e35271e98f33f4a7c4798f57ca589a354ede36546a0eab2c516753b12afb089ff725bf447c68dee4c28de905cab7f4a2a3ac6340c376f1d9cbdc1a24e1bb721bbf5c7b18d18f478a77d5f65ba554640dfef835562a34b6e436ae19eb63))
(pk 7 31 0x1d6a7278b5b9859c25c2e30a3289465074f955f676310ef8c5f1cc85c3362ac1d0cdf6b20e437c8d26b7a256f9adf48521b7dc53615d9083f490f0f78df4b9a749582e5425748590dde25e31ae7158dde69bc283068edfcf9d305b08b985d295158d219ff392cbdcdefd))))
(br 123
(pk 8 30 0x4dd3b5c5f1da939adbeff3fb8a18273d294a86528aaf9533fa6c32df1fe444a367ce398e05ff9a1ae196fa5716252a875947ce394c632799c76a4e35d1f306472e17d10c43ff592ab35822b1a9f596f317fdc7bcd9b5824f3e8c5112dcb2a7668482553cd48936127616cef8c554dfb8c7ff5118b9b8cf54e2e0c9223fa9b8d88e09253b61638334ef3067fc192960da931e95c6a8d279b956129bbcea42e299512c5592c6f8e03d1e63f185e0d8bef4aa9ba21b86e34ff39ed45363ec8a609c136b798ef93d02708dfbc7a6b28944ef1dde17fd)
(br 127
(br 83
(pk 8 30 0xa7c75157caf5ba060d2362b071d663cb44762a7df159c589539d8a7f4a71dd7cc7ea1feac8b9335743b6696d2afd111e44ba296193766ccd46be88ae573ab299dfac4a6dee025d53a347fc7091c78ef43b3fbecfad348184b7cb604c8b8db72f8e51a0d6f94bf5bdaccaf0948974cea204bd3e8be9b5ce6253de4c7374129b7e965be2e1fc5c33fe638b276e3293fa54fa094d8b7aff30659ec7bae7f6fb8824f763c2e94f73f98f9e4adb1e849f42fde7799adedab9642b63fd9f73d22df1d8775e990ecc4c49da1da50a592dfe1df185c7367b7a6c6ccf25293354cce8d4cbccf471438882455cf251506e1)
(pk 9 26 0xdf531c8a694be54af7d79bf45391264960a6a531dbc632bcedc61be3476aa530931d1aaa3218d55821a7ebff4ce2c71715f65b073d563b712a868963b4636f9bc9532f335ebc6ca69dfaf4b20957d32b37149c4b6dba8d51a37a6c7618ea6a0612532371d22e43beafd025ea0c314a3df38514d8e52cab296db8b2db279c6f19ae8af3cd28bf5bd824fa99554d936a77399acf392c8c5b73adbe5f7f99a66c2abd32aa42cd8be361743c17baf7e8df8e4348b3d5473b71cde5fe1b3f9a6953633c36db0cb7da74e53a1e681a798d9d82adf3cae26faae6a2fc1ba3d44a090eff59af5ee2536555b653d33df344acd7a1de247f6bb1dee1237fe8e6f7e246e59a6e2f71dc503c9fd2a9bcf2aabeab0129712af518b2dfabcb98537c5ca2097966f5202cf33ca63b699658e0dfcd51cd8f564afab94434c77a3dfd1b44b9937c26e7051c98f9e197131e44297ee733e59c919918d44c70534350cc17d1ea506c5fbca71ffbce354127cefe1))
(pk 9 33 0x9c7855382f450da8acdc52bdea83952c1dc42f2955f998e1790cc46707945f431862ce43e314e6c05d3678833952d7dc657edcb2df06becfb8da7511a82f65ef4f37f3e8a4c1a73d18c353709163a70bde657a23b6e794bac4a0e4bdee04dce06b5e5d7bae7798497c2ae29ccddb24a2963112f7bb6e45b9c87beceb6d4765b36cd8739b1a8acfa593f928978d5e3657bccfa83ae7fd1166d5f9e53854a71b170641527d39fc5353d2f57bf5c7a6de3127f2739b7aa3190a0f292c607bac156fad91b4e3aee7c71feccfa0aacc6a4f069f73cdf1711aa6a7044fbd32142f9b163d71d9d2a6093f82f0444b71d78ab7398f63f72e742feb7b6c888242ae0c62b4e57c6317b794ec7973d12be1469bf9b92366db718abcb96690738d3b3d36d3c20c71d87bc538f3e9374a721deb9cc3a22f46aaca47680945cc8f75552a8b2f7e4cd0d3a4dc37afce99394e85724299fdf1c4ba60bf0406b1357e729951c7bc8acaa2e0ec68aaa655f00b56ac958d04e1960be4c33d3dc34fb3fbdc5c5d53e9e3b8dbcfa799fd0a39f9c04f3a209c7337754686e1a3482eb2194db8c05d36db890ace3fb6b64b9fe5dec15e46f7acd1bff))))
(br 101
(br 213
(br 123
(pk 7 18 0x108bfc7e45bd735dea542fbf8899d7e55fab290f79efe71c70be8ab7179cfed64b08ffc7111d58b8ef5a63bd2564812a62310d512cec17b7cbdfd1b70c885defe76a2c2ff31e6e58caa177fac7ee7aa49e4894cc79fd062fbdc31e6ffa1b6f)
(br 163
(pk 8 25 0x20c0995dfdbe396791eb4318d96e6c9ca6b8136bcb0b597be52c65a0fcf5e74d107f1763c12921b6586476691fe34352b16ffbce76ff17d5e758c5f649a21dadca3faaca2b187fbb8f613974b3fbc5a028b7ce5bab2f7b8f7f9ffeec27265d537cd4d5f3dd216019965a72cf3dd8f0b74a8ac8f4763bafefd74b3c2d796d0af90f329c835adc799f1a778eda277e128828a3f3fe044f9d0f2cb086c12cb4067cd55106ad087b5de5d3c47cbf9bda29d9975e8322fd8d79e1ba98e708e7f47d9d96462447556ca348f2ebd0d66536fb9dfd217ae4f)
(pk 8 25 0x5f090bfbe837dbdc626dffc63b91bbf872fe4953318ac1b52824772456c2d30950f726b01461d7d85a68de25e46e1b39ff087b2db688aad634688dfec2f90b72df699bd067af77f851f43d4a6392ff8280bae7f04a0d44d6311912405b9c7b5eff18b3d5f016a975bcaaeb714cb2c3abcb653dc9adbe35194feaa5341975961ac924815ff111ac2714c53431e3c65a9e984b5e36fd09e050da0dbdf67f6db8853488ef9b92a27c88b05958622341b5c9ecb1ba15d21674d7e1297de69c1efc894ec362b1ee1391cd7ca41b8eb09c82bf16c8c532b55eb18319e9e752eab532db58d9687839e2317b8ee7aac194ec3172cf12bf8946c426cf158caf942b8f6998e99725ec32fb99e7f04e16b0631d7f918fe0d1cad297f9faf68863d24fef)))
(br 220
(br 146
(pk 7 21 0x7e94a7b257ba7cf44b378de9e356789efa52a40e034694c8d29e223c63e03c71b6be12815dfc58544aab4d37d75f01e5d7eb1d85639f18cf443d26f0bf938974e2d64f469f344a76f0d)
(br 106
(pk 6 21 0xffab9f02c1ea272371ab3d89926be39fd2991e24d38db3ed5c8f12ffb53563fd4ae63de7468a5b5704e80c36a729c2d585d7e94fdd069525d31bf2afe53b3c35bc2f65bbd79)
(br 90
(pk 8 27 0x6580ff901699c85d15ac610d917ebad4d29fca06170dc9f3b6985df59b54bc0a0132e9da2eec901b57939c80d531ebca345888f2aafee9af9271860358f2cdeeaed9f211d527b1bac6efa25543cef257e522db37b173fff9f21b57ca6c28522390f67aaa063fba44701886f277ad16e58424480b584680e48e9255564ad5b7396259ad33b1b9fd84cfaf1fc6c52dabb8f3e5535e51a0bb3e29572c2cb6b3ca6dbf512c8847de11fed581ba70fe368556d94a85e5d469df4463d682ffe478143f8ba90d)
(pk 8 26 0x3edfe77d1010f5b64ab496b1642f7ebe41e951ad9e3a4758f03ca755fca0ef78d48adacb7d6fe113ab1af53bc4a7f74b1ecf1da35d5e80263f9eb1e80cb1624b2b4558960448f2d469ad8f9f03b37869cae96f6778dbfba8caa81de93691f5f11e7d97e53eaa8a80df28d55f523a9fdacb4018ed576ceb035304e4267879adf5a4e29658bbc8d17964da024785aafaa8cb3c139b7e4a44bfa57fa43f9ded8138b8a5b67f9527c8bfa55af3d6cbfcd65adb02e31b2d9ad3615e4f44bdb0222edbf4954a54326daacf4d65d12d1e18d2a7aaaab36bf517e4422c029fc89aa8ddbdb129f53253594be4da194ab132d6f0bbfbd3be4882355378eca4899232fcc4bdab1b7a865bd8e477b62dd6491534a8f4dfd23935df93e7))))
(br 199
(br 146
(pk 7 24 0x148545892e804ed10f4bd49c4b714693ce42cfac920ade3d714691b2da68a0ed7aaf9be7d4e3e52492b4baa3c55e02d36264a919ca7390f4518cf44b37d50e40b2d14bab1a9cda65a927a376ccf18e1e5a6922f665cfb0f12cdef721e29994935e66b9516b)
(pk 9 25 0x427a06b594f56ff4f9b443ef14fa556943667ad6394d2758c630369d5f31dac2e55e9bf442d5b90ab6ddf424fd7e16bd46ba8c6afba41afdef63cf90f615d26f7f0b291d8c93e7b9a8de4754319ff6c5586a7bfa48b786aeaf956ac7be2509cd637cee7c934ed2c0ed7f521fdbeac7ad653f50d67cc4e354c53af887bd520a17df2db2c379f49c76c4ba4df353ea9cdaafd1aafca9858e373fb4d6321513f4ec7a461dcf9bffee90db3fbca777a48147f42b18dc15cf4ba80dfe8ddb3e5254e3fb3404da179f4536c8c4a52d9e29b7996b55f4ad515f530eca54e258c6d34448529649f6f46887a4296f053e6ab6caa21409fb9b22c67ce032a19f02963cd10c56981b86aba44b4695688c461aae4737910b2d6bbc5a29f9ff087bfd68bb89ed9f2cf12c92b5658c44bd73833de49914a94e2e33e17fee6785d0f2159a7653b0d7a8833a67794c53db72d62d1fce404324ac2b3eab4dfee937e23fcd3a73de4bf41a82abeb9dc8feff912924d16cb7b090b357913e0a42c2cd42bd2ae7bbd96af4f))
(br 90
(pk 0 0 0x0)
(br 192
(pk 8 27 0x114aa42879145e9f028e6bdde418224ac686c0557a3c32badbff242a3cf9ab3918c0a39ff097eea26fcf922863fac99f1a04ede16c786a4fd5bbc2e4e1ceae3523cf4de1609aca3dfd3570c66b7fabec7d3848e392b1e2b196246163bff48d6c7ea2d85d74b1ed2c323b67a451e00d1a52eacb55db25409ce53eef3f8ecafc8ffd538e4fe4b2a4af4baefabe253a58e2f90cb21684fed357e5b8c8e77b3e92b9e39ab168d8b42e8d55859e92ba476cf168d9fdbd901caabfb7168f466a813e12a969befeff0bd1a7ea3cdf7a27b7d0ca33b7e70cac73e92887bd89669f3844b07443dadcb4c47d11c9aba46b8d11e46211619629f204b5cf8134e3d456f55d7)
(pk 8 34 0xcf03b738ff4eff15608ba70b9419e8f5bca7d31474c6c4aefc2895b9cdc23e54a694957bf782f3e1fc6c6453c72bee59e52d92e88fcb53859b46aafa28158602f95119e8f7a2d014226f624c705efb1a0ccf9dedb299b62f53975ee939bcdbcf81514da3557d89211469f654176118695626d94c0601aa21529de32c76df514c17624958ee56437e915e7f6fabf38727bbe39db6dc3a2b678d2a7fd14e0dabe43cba588dec66fa97f9e85cfd9f6f5e53caf14a22e5f261bbd143a2b6d9e8db1d92b96b2d128d84785a69fd7))))))
(br 192
(br 73
(br 146
(pk 8 28 0x123d0e77ddc09fdcb6ae34abcdb718a52bfee612fb3423d353bbc77cf02af7e4aa2359cf98ffa7d18f3e362555af30b38af74975e8751e2bfc333d1e992c90dee93896d339516b013e672d93ba7d4eaae90ab79033ad4e762b31df6e839b7f31c826bc5f05e985d09427b8db2d9a7f1ef48c2e5e67f3be7a7dbd8e5f5df1a7c859bdb78a2a8ded812167210f7735a1235bd3e9533df5fa1535)
(br 186
(pk 8 27 0x166d9b37c966ba18dac3a0ae9ce37e7cf0f5769655f9df58d5eac116d8465d479beda79e34b331e4b1759c1daeed7cafcec9f15073ab569f7d656ae1abe0bb8de95f672651edb1f5e5edb95a8ed1d2beab8d758732ab7be53e7a768795dc58ee4b2a9dde6faddea217a7f08de9f428aa902f1c76afb6cce63bd1ed998ec78ee15cfaf3dfe30bbaa759edc899f4c323d26dd1a16cd0b9095a87315aa0ab59136ae196d8847412799e6a4f5b20a8e8655f468ad77b29c25dd364d6c78e42245c6e91b32ab3c5)
(br 161
(pk 5 10 0xf7611cac8b8d6aa763bd5abd12a2e898a8586db7)
(br 165
(pk 7 29 0x2ef3a553a145f48855fee96387716aaa7058b8efb2db7379b4c3679be9d23a79e68a4257905b38097779cfaf4598b2581215af058112e9eaadb2c7847de113aa63d67f25e5ad3fbe43)
(br 194
(pk 9 33 0x6aff48ba81e670ebf59ad363b8d7971e056dfb94e89852657ea64f42da6de19412c78f2d12898cf7756b163de217ba45c79bd0aff77bb9de76538979fe096d85fb94e63358e642ee25b12851b8477928f50a48fbc1735722559a28dcf4b17c9bdfe59f48b6fa749d8d7eb07684de95539f59a71e38246f170dcc663f1e25cf835b3256dbaba476c7db8944203660c994dbe38d5de3b1b02373751bf1ceaa06178e7d578852897574a8e76cdb1b2af6ee91aac85344738e7d1dde8ee6e351bc6c39a285b618c795ca15f5ff8976e6b3873e21128b44c288b3d379dd39a7f1d9a3575294aac852631aa45b70b2267de904884efcca239177cb342da61e71555cabc329f4ab8d9a1dcbb56ff18cea2aaa95338648c32bce0f1cc4dfa1b2a8135a7ceecde3c82fa4cd7a699a9fbbd8e663d150683ab2b2f0b8be1971e441962f70295c7a5495d312f7997aad15594d6e4acaf3f84473a73ffa5bd8653935420b293f46af5de2972ff4527d3d68362663ca9dea997b66fe7)
(pk 7 30 0x1bf6f21a14d611bb8f7fcf982636f22e51bff417ee6debcf9c72dc5f3cc0a953b9f38fa60d958751a320671f34f9ef39558b50df9d833bd8c73d2957e82756422e69bbd9a0d9b85df45585d1a955940dbd9f52bb6e2b1f46ca366599bb1e0775eef7b8a8ac89922b216e9625b76686cd22909))))))
(br 87
(br 146
(pk 6 18 0x1856609511191e670db8ccf510490c8f7a119851e3a23df3c31eb78eeaa57de8b16945e9ad54b28443e2884efd23904c68124315ba4b2cf3eb6e1535)
(pk 9 37 0x778ed31ae3b8da6af4ae23626afd4bc175a6d34eabfc6a7cca9b72dbb4723844afd6ebb455de7197c2e855ddde23d6abcec72638ed098e8774ab971c882132a89e31b27e47df058ca96c2e770b174a1e348e2f7becd63b4b4ad5c6dd5e724225ef18fd5df7d2aafa358f0dbe9ef90cdf329f211efa1778dbf9fa46a25af9a722755931f351adec641b0b9c965f47193edbba589a8852f3506850d83bff8e7b9d92efb7b7c9f45f4dbbdcc9e401774aa8a064ab9426f21b8601e94ae5b669c63673108aa35893ea46cc2be2a85f5b572ea7c89ba5890cb3566910d967b7348348a9582e398ab161ca97abbbe53e79c47822b4727785fef9748784023df7ce46321d9969275daab61c72ccaa7a84d61d2d40d8e955f29468ac243e8ac5472761b63b576df3c6782472eed5ead9ecd5ce4d47bf2259bcafad00acbab16378088e85a17ea7478d67a9f65aaaad4a34d377b359785c2a52431959e8d3940b99606decfa2b33f091e095d0ee422c86a27d754eb369545467f91c8b8def2815aa4637cfa36ccaf94e44eadb72abebb331e2262b143d3b5394a3432b33e884252267e97f))
(br 202
(pk 0 0 0x0)
(br 80
(br 110
(pk 6 14 0x5b3bc7df40c5a9b615203c759f9c5563efd787bbf3e59fc8ad225559808746c1d811a90df59e8d)
(br 146
(pk 7 21 0x1d21612d2da67d45579bcd63e8a89eea82d8f9e2be3d00c251444854fa7f3590d9f665980b346c39aa6f18bbc6345358764e1bde909ac3a8f0267c80d5e72396f0c4eb6dcdd6193acdde9f0122d0893d98d815dfc43d245153ec693263acc2dd21b450280c4b5385e6f33aafc99a3b578ca72dbbcdc6157791e8d3bed877a26b4f9bc2a71854d71acf35)
(pk 9 29 0xe4dedbbdce94201318ef963cb33663d078e9b3a2c712cce1d3a55eaa0b8e8966f31c2ec2f46c58f222a1b07404ee9163b6e1b33825d217c9cafe182fb6288106fc55e9d87a2ab370c366f6b07a37b92af3c5de62b2516e34c742914ae951d8af7d3590bff6cb9cd454b740db70da0359166ee3bd58abaadb4274bba39b7b2c560ef56c70bf7de9666a8d0574c87459feb34ca45c32571e53c90d8ee905704a88033b9bda5874b393aaceefc8f51e0a8df175625b3d5f91eff21ba4173fdfa777ad2d5fb3dbc51ab010bda5a7921ba415ceff228eff9c42bfd5f8777c46e923d9c3befed98ed6c784a092ac766fbe17514c9bc4b614f24346cf80897437e9602a7b65b131d65daa1da2f2ab98bb5f82e6a17562e9caa84bce39678546dead5f82b9e533abc2f1695b31dcd60bc755e99118576cc576d974131a6102b578e917ff4884dedb94e1786a85cc5665fe66b1ac842f7a59c6bce674ab6c6bcb8afe0794eebfab3d70ce1346a543b094067298f59803748fa2b5f)))
(br 194
(br 66
(pk 8 22 0x1c8d476233febda146a3d7879ddc267e92ceb01b3d9f659cee90ec111bfe4510dabc8fa245873448ecfee9cd0891cb09a030b9fd3ea4a2586a843ca26316f70da7dfe370ddbdde93ba5f2e6450b3e5cd66a24ea048f0117f3af9915482cdfc625e932dfa58ba484d44bd2f2c4c5e3bb13911ebab1e3986e5706cdb9df78366a9eccb32c4baa39b793ec4e8954df227d5988b06fe178834790255288ed53bb9c8be308b78e63639ff3e98f9aaf69b09186ddb15e476b4f1dfe1946d84730320604fae3cadc3ed1e91c9086cd479a12eacc6a3b2a9cd69f7f9f5a6c2af0dcae11846a7bebf)
(pk 8 24 0x1f345fe6f7a422f710b1c75363798c723b7baf21d578100b98dc3bd986337c1abc3a2ccf6b36b148dcb31695ce405fe1d1df0f026f412fd71a9d22f314739b9f42ebc9ad5ef939bdfbc51b33fe2667b3d626217f63a0c43c8ccb020a8e8de2f8a428de6ef9619f0c2ee2a091fd5f8ed3b8966b2ea7cfa6f45b308e446f397bb37fcafc2a3a610571dfe9f7b8778130588ebea9d2aa231b9655e7a1bb7a7ce304fb9f4d4afdab80be46bd436a2c890ab8f03a2fe51ec88857a55cc4d1e0bc0807bc77f700f51dcd58f0b62dde1b9cd8ecd42bbd85f2fe3e45ec78777e447898e61df71b))
(pk 8 25 0x1c9c67738ce6e45f69bbc5dd4af3b0ee7d2b96e2adba4436091e9ddab907165248806590efa4726df1c729b9b7626843a0d8ef2f1eb1c3784ef31ff20bebfeca4882c13fd978c826ef6e85cf37d0a4d21322c723cbb48d5ef959e259746a1b1f2f5ac2f28c695f9ddbc8a2e91b99a59ca31e4757db9c79ca450ae357ea703c0577578b794cbd55851a08cef1d665b0279123cc7ff31d64fa17058d8f38b5e6b1c78e35e98dc2ede6301272449739d8748a4b67ba4a2eff90d2a51a72b6e844639db0b575128fc82ede528d9f025137f14e2e944ac71d82436aff7))))))
(br 199
(br 87
(br 139
(pk 9 26 0x41a48b4c8db44625d37b344325b2c2e954e05a53f89699399bd9a1772c49b715a224216ef7d632a5417b339257039e67d8f6e33a50616a771a48369dadbc47dcaaad59a6dc61eb1b2cece5f5a4a34dee97b9ee2cfaf7e7380d3b4ab9aba3f911db99bee939e7b9281c71b7173638d2beb4fb123b48acdbd8ac627f4185dbee94dad924e9cdff0579eaf82fb76f8ca4a1918b8d367f397d2ae98d7724a1ea59271efacb33e9dc4cb9f1e8e754a51aa29927a47444fb9a6ae63bf8c506decfa163b54e953499b362a90a6fdc772b98e7d18a6f7c39f7255b248bbefa6a637da5b8cc3921705e037caf91d8d425c8bbcb5961dafe6f8b7118a6d9c7377929c4e6c6df6998e730a22392cb1b599ec3cba3925313be0ca2270f1573c9ed342c90dfebb729a6c2ec73f804d9ecb1665a485b573accb34fc9bece12fccfe1)
(pk 9 30 0x1c8223a511d592258aba2239cd6586546814f5acabee48814966c7a6261e5502d8c3daa29abc9559c638299dee3657e1046b78caba64d9a6ce23ff3fc294a551792e9358d611fbe991135a0d893f9d906199b228588cc324a487a15329bcf1965d6b30f4c9cc479a0b30f6165a79ffc74ea21199a97ef5ae1b71925cc359dad0f7373c2e9b698d6e46b3942b3c4787bde96a2911df5b130a9b71d9c9480e5987909b88ab975633898a0d1118c012267afad248938c522fc97492769260d375465ac96fb95515842a166ab5cad5cbe4622afa6010d8d42c55d360b5a8d77be530f2e8c64e45ff29d17a47a8ab1987a065d2dc7631748f6acb5f35f15617aab3010b188aba0c23929b779ee79ee5d7f92ba53c4f0b3dbca10c76b85119759ea5e9b3d6f32c1ae6d8dee925d71987af2317f88ca7319458ee37f8d5b711b893d1a63fbb38716692d28d7ee1963c898edf951ef9a3621be4a51a9571bf984cd859b32de832fbaf22351422d75ef096677ca351da236590a54fe151714d8e4cc9444aa842f6f49e63ad9f4ece36f9f))
(br 202
(pk 0 0 0x0)
(br 80
(br 210
(pk 8 24 0xec579ae9c053d6f4d96c5c9344fe1dbf4ffe653f18f4ab27342f9e55e5ba9c5cc910267a7858ca0bb979a8b7dc69b772f30a48cfa7db1375b74db34b7559f5c649fd27e9d792d8c5033f85d28946f1779e984f4aea233afca6d0af37b9fffc7733cbae63f95409189e2c3bd59da552ef55e4a314153f93d595e906cf9b13caa05f2e20acf84e3be9abcdf0a89fd5c7f458f98dfabb611ff904e3508a272435ecf1a9bd3e8d3feb82e67aadac85c6f34c82e8a7cf4feff1b2a8edd5c602990a8f4c4d1288174a65fe6fdf0edca40d282bee6fb0c1505eabdd7940c368d6dc2dd416f318b2d1a775166bfcf5794f12d7955d5aeacab75f936edf04e992566b8ce55e12dacce1daaf7191885e89ffe4f655b7de7032bf6188af1af97fc7)
(br 186
(pk 8 30 0x211be726f3ff1e8a4506a75e53d1a7a97ee28577b8da5b5c6f9f13f2d5e1dacf3d2328b1c2d5ece3d99a2425b1da09d5f48896e3538d53210f05226cf16b34d98f9a722dc6bfc05671f3d384fa255ce2e1771df5a442a677cfb82ae9558d5eff28cfc43b9f776d847e79bc47fc896f739456db8b5881a515b6e433ea449f09cc35e04e2b171285c4b4694e6e2dee3892c0e5405716f745fb0896cd6966b67a446ee4de214ae382cc47c26df3df27cd998f2266fb96db67d4dbbd5)
(br 146
(pk 7 29 0x19a9b393ea54c4b58e4ec3b6f435b8b1d9867d18b8deef337be5fa318be2dd8ed69b69831be5c6f739f35561af2a9b9a6ab968a37d39578876f71b4a29dc78f1a21b3ce4e7de3d614686c1bab3e42010a2eef4de72d31ba5e9)
(pk 9 31 0x3e585c6af3ba544b7fa143d7511293beb0ef122af928b1e49aaea056dc633d6256694935eff4f91efbdd9e59aab78d400d9a8c92e91e4eeab2bcc11dc65896cde47b6ec48b0959a9f3b90cbb55ee81a0330d9e6f7c91eea16b3f384fa5df513b854764ffe86cd3af63bdd9c4b5f37f6cdf00a2b1e356dabec7e19867907a2577151dd5ea765bbd9ad3391ba65fec488ce57ca54df67bedb1aabfd26243d954b142433e9ba957e9cadb82b85d0318dd4b6af42a7d8937eaabe94db1b37bdd9e6f85e458e89a3463bd4680b42eec4da621b3713eb09759a8da2515b3a4dca5e4b67b121298f2485ee0239ee6e273542174d12dbdd89226ef3ea9cc6551c92d11d7367ebd31dfaf3920b7e8b8c717ee3dedfc691e02be9ef9ede1dde9cd9eaac4e584b37b8bdc7284b6255145fa73a546fcc3d6357edb719bcb625bdc5b12cf588e6b31b5e4e97ebdd360518d9c1612fcebcc48df48f9a6d9ad3617177abc854e94361742bdffc0ec95b73bb8d89987a9d2225b799d9af792aa1b619f4f02a67659cd50ba282af58e63d666f1aa35eecf6b))))
(br 106
(pk 8 29 0xafa12eb99cba91e5b16e04c0531e3bd12eb34259b8c5c4c3d09b8da58ab855e6563163ab3e4faa98c4fa57aa7288eff00517446e5d7fb81358d0699e928c6887bd084ea88f3ba8b1e61ed2c378320ec66fbd20d44ab81bf795c51fd0c6ba95e44167ed18d6f0dce522daac6e37fbdcbacd42955dd1a61f899d27bde2ab7932e63b91e2c7de28d1dc969bcf28858ef54e72c177910faf)
(br 194
(pk 9 27 0x4b3b94cec6e55427aaf2a9260dadfe4f9fd7396c6a02ee1db4455a2de79b8652c912ccae379288d133f58995fccfc8e62598c77e9151cc8fcf60ac51cdc62cfd257379072458fae46f939141dae54a463d41d7872cae3ec9253792d0a2f325e642852194b3aaae267027c312b13e90973f6612d2b9dcc4dad14c314e8846bae1a4e6f2ac18ec4316e92a896cb750b3b811899fc96bc88d45f29af3da110584b9766257315fb78d85c7695dd76e378a586d852babd795131ffc7f6b014d78982a397f42bfd0907f20af489446f97485c9257119ae7d487a2a721ca6d738abb98fd489876fe318d7bc1df994c52d968342abc734239773aaea48773e24e68dd966f3e4a5989bba28ef631be5712b0a4abc854c7373549f21eaf7f8a5bcdc6fd23cee3527fabe4098fd23b98e1b2968a41b1dbdb5659c72b985c946bd79161dba7bc9216db8efd24995d9ec4ade0eced5991f3e27b77fcbd1dc5d3bc9108ef268b1331f8c49a3fa3bbe1ecd2ac9dd2496f011718d9e7793f5e714fdaf7f8df3e47e71fc77757c9636f11885efb16dc6305a8b1574e73593dfca37c8b137785130c145be5f2a45142a2ae6b731fcd47702ff4f82e158f)
(br 186
(pk 8 29 0x37aaa11db2d22f708eab3d3625b0b34426e2f96cfae6047550b1d9a9b6d54c55238519f569c29b79f59a050b8698b1a0ec8d8e45f30bd79c41ac4cc784e2990aabd288dfe7fe468ec959a17613d53b58de16a3c6165cc657194c6ff3830353d7de17de6cd1ab6a9b77a444244d36768962248d999a31428be3b0b29b910fe27b91359a445c6de447a3b5dff65799acdb9d859c45cdbb79e7ef9eff2d99eda899fb2a15361739f941744db859ad0f71c2ee31d6685aa7d71bccc7bfca5ee556f28a1468d44617619f)
(pk 8 29 0x2df88cb6e969a9b21394a177eabde6348eebab1f4c7b8be799e34a183629486b76e8b2362957390bcc622fa1443f94d897a64730cae0299b3eaf35928953ecf85217fc59f37d313de6685dc62f96d5e7295cdd91289e823bdd793a90a6d9a37513d0233e224048f218fd29a6e7cfad31bb3c870612b3d64e49ffd4dabd448f171655f2b847d27ef79d810a5facb120d21abf1b9caef6c52b9dac455b70d804ea02b17c8896157e95dab8946cfa624d23577dcf248edfac27d11234b3d668645523e86a441091815e55eff65a7cd6992af9d14afe89a6edc4b33d4928ba35d23ba7c0dd54fac94a35d2bca9f10b)))))))
(br 206
(br 94
(br 106
(pk 7 17 0x28ee16a284c17c6ef3e86d3ed33fc5d793d5798e2e735e57ff82dcc5d0798e367185d8f22d9069c6729a738e37a7015fba631db725e33d4d9fddcb1835ee7f69abce6a8fee33753e7d01f5e538174cee3b25109d54ae7aa6de0b82faf7ea6c6ebbbddde1dcf185e923c6a2d305b90eac6fd7baf217cb)
(br 194
(pk 8 24 0x189ffaa9ccee29bddbdfac21ddc8a5bcab8e63c8e434221754bca77fc809158e3a29bfceeef7a1e57bd2af72fea6fd699f4f4d8a6c371b1df08f28b82e9ba25de6affe1ec2bdc795dc6e7ff7a5218f29bc86af6ae9b91c773de9b302e6e3b8e5fd4c1785fa598114e382ebc53de63b2c74c6390570b1c36176b1fdfac70bbe5def79f0638a3bd53f9f5794dbfc2f14a9d739f4fe6e398dbf5d416ab84377a4885e39e1231ddd4f5ac7712e1ef14e7c5939c7308bf9c530b1df1c1688e11aaf2617a1b08ebc7b153e7ffc87f534dabdee9f22635119e62f6f1d565ad8f)
(pk 8 21 0x7192895a78e2270a67be99e39f7c4894be7bcf8e359f32e79b3138443ef14fa5224182f5e63bd4d929a7eebca7dde25c49d8ab6e1b1b856a3e97dc95e7604e2e25ef3cf4c3b69bb883537f9b86f9ed317d4f2fce54db8db506bbcd6d5d22898fa3ef9f6e71834766e9dd9fee1dcf86e1bbfc3d7669f33f09646c0f5ba4fa17c23736a3b53444776eb3d3e79fde061be35fe168a6b4fbbccf71bbdeba70f05e988d533710f1b02c89393b844a9bdc346f6dc948556a40e44858a3598c6ff728b9bbd3e170bf63dfc151673de74fbdde64a5ba5707b37522c2db8dc36b1)))
(pk 9 29 0x53b1211a57d67314b06895f544b4dc8c6f757a2b7b3ca2b4a8ed3b28e68917c04569d6832eb1205b780a4f36276225e95d333875555e5a3bf710ae5448c6947d44d9ea607b2b9578c4ad4899e99c63625b7e31674e7f2e929cdc6c495a8c62e1ed7a6da67f25ef13ca66debc946c16d339a20749ee94a85f4ce7fc7befbab4d96e4d34a853384ba6df3d6f67f7d19fa40dc4b3d4c319d876ea5ac492aa9e99feb3de0c7d44cad5b72ebfdc69b7785ddc1507ac35de44c01986a242e956dc2919699c8c42edba3d1a80c06fb81145413299b1395f23d4a9521eb808a7b570728ca521c0caf3b9ab9d647a2b977ef81a619ba7a06f1bab3d5f0be271c235df1ceff940dbd9f5669117dfe7f4dcf8fff90692963ad637293a223112f1fffcefc4fd64f3fd0bf79421ff9da396794dabb58d655724f7fd38d625fb71c8474e6305e4b33d746718c58174e5d13d0d9e539a4567d26c65538239ba8377ef8df857c8bd8acba83129d954c626afa6698e77c5ddc02254377cfe1))
(br 106
(pk 8 28 0x19eda2ede53b98c467b6bbb6532cb124169f776ef0261bc2c0455dbac79859f061d27ec60745d846ffe0b58fa4550b67d8dc9feab5e799cd3e52c37d8e34057e975ee02eaa7006ab63f3828e6813014b54ae21f4ed3011cfa91e2c921d53f1e059cb9bca0c6e652cc3c6a39e5b4b36f1a49831eee63765bcd36739ed97fabd3e840b8ea9c6e7c3d6330f2eabc88ed94cf795e2bc374b24fe492f83436de4963bb9738bb08174508da496fff365fbde16747a72de82c7779)
(br 194
(pk 9 29 0x58ed4d82413b6a9c8f7f987948967d0b89709ee433ad3eff3ea6ca73b95da6373a4d5de91119bc7a16526f1b10a987ee2447d23684e43358c69f24d53cdfa776f1bd553ea6119bfdcf3a70474709cccb63a91a86a55025d79a8bf43ae1a292ceff9153a4c3c0a37f0d15793a5155f814a574e9d90df9ee886fc09954864b3a40bdc539655368a5c9caae6211ba48f76d17452137e86ca621ee61bcd9f474e7b8263685dee4a11da60970c6d55cb2a9e82e0a1b3eb4d6351e04c73d916248b1b5bdd2463f827becc151d965ab8dc0116ef1d91e77489a098b52cbe52b1fa85d05a10dabd63613fe7b1774c35bc92b9b8ec37cb6382e441b624c325fe423de9451dfcc376f57a7e0c8320de85bdd4ffa0edddb779b1c05fe63c9292e8f65f8c661e6b5e5667f57ef739a4e35ef29c4991775786dfe47e7288ee3ac2d33e8be9b538ab8086343d0a6f188dc2aaf7fa7cd6d91dc6d6f7a0b4fb1fa8de6a0dc15d455c630a8746aaf35a7c9610f0b7a9f1eb7b64e6f712fe46f913e7bd8f)
(pk 9 37 0x625067707b1738ef1c65188be1dc8e852e77d3df3ccf9b20ebc3bf332c6aaa9b9f312495be9a7eabcfa6921ac8af1795c6f376347b8b9f55ef935f792491f1c8f2c51305e441d85c52cb7597792835f22583423726c95faaf1773ce5a6b31f634846ea64fb1f08ab5740c120b81a044261cf1b974eb1cffabf5493cf8349db44cf64b167e42c5b4177730f28e5af2026b2e8963a1644342767d611bb576794fa846a51a57f4f12cc1a3ea1a346aeacbc8f681b4d6ae47a475bf37495de16f3a458f0944aaf93c4dd19457eb2fa9f12a1a6c93a61da131ed5c6a47bbc6ec2c748edc591d9f4c3891b308449cfcc122dab834c3c5f18f5d1da0ea298cf9d2c6236de48f2928bd024d4b3cb3a41b1a74ffa0d0875b9d38e58644ff488e4d764749cb6b2b9e9d6d5db748a15a736049b8f36ae857b81508d92209ef10c270ddbcd5c2e09ddf9e4ae9118fde76258270ec6c7384439e12d9ec70dbe4a7573578d37b58361d98f72a6298e7f2259be7cc2da965e6cf0ef1c2e3153a6cc77265e99de77b969a6f6e69ff8e41755ded3528db8b679b9bcff699b772e24667a986ea9469ee76aa09d4e091892847a639533d4db121791777f))))))))))
(br 126
(br 125
(br 123
(br 112
(pk 8 32 0xa263a8cc8b7c7a8f798f4b91e3b19a1507d93accb2fbfcc73731e4863ddd250753bfc6ed2c00f2d2abe7fd5a6c2d467c30af796ab045f2e25a4a7658abbb8be924cff90f32fe5c312f092e3749fd32c55a5a2a6186cf7cee349ba837fa64b2775e73fed2e1b89d63179a4d192e4618dfed94d8c456538a4511bdd85de9b04e3722cb85aae81e195a4df2cad21963ac69447d380e8493227ea6d846ec4cabff17d249b2ae4bd7c4486343c0f2db4b52f30f3ce91a245ff1265440e427d6916d20ca6c209212d918c797a34f)
(br 106
(pk 8 26 0x25cb30500e6d15797052512d978b514c97db82266909cc9def2853977ebbd6eac045258644973136d3ca092dad242465208d453307e2011b315166ab9704b1cf284b995a4093641cb24b828096ead9a02ccad2ba36e7d6eee3a88641241d2fc6fc13be950a96dbdad291f392ea20f0bc3fec68512f375073be39ffc653c19b45f0076f090de886371fde03d45d63fc886f36252dc08a099cadf7ba7acee095a45f5125bf4373be11df36ec1badc9a5d6302a979bf3ca63223b86b36d6264bd5907774022f3ddbc6d0786352e241fce009ce74994c37c25de960112d84a4f2c180880cc8f29199af7211b1213cb442f37bff1c17c24a6879abb1c5f58cd899b85ee0991a3)
(pk 9 33 0x8438fb4b083ea3ff499949cd4dd2c55c6fc7682fd1b1ca679dff690a9878c628cbf3a5c99ff1da2ae4a61efada5b0cc2fe10a2fa8de675aec63ff1da97493718bbf13157f5f0ca329fc8f2a5dfeba1b4eb8b2645f831c5934249a3d486bfefb1f6241232b6e7f3eabe3b1994cc3c947f9b77acd22cd7eb1d27644b0bc024bc558c297e9745d9752f1dc53e1e859a929ce0444b6cd11265cf331c129119bf40aa39716aa5ecb38fbc5f1946217c127949ec5aa97a2fcb6a32bd8155f4265e1025598c2197a27f90b2c0af382463696d948bf5694792e879188423217ea978165a4536f9614caec878c637e22d2d90fa92ae4c0e5a4c30f8aba8cb4987c985596420f1e721e47b8603b4b7f90a4a91264e9c33153e87c0aee02b32932ee2aac3e330bcc3d4a6d2506a322d12ebf40a91639dc076f)))
(br 139
(br 112
(pk 7 24 0xd92b09e58e1ef66b4b57ca5e7fb4a1ce5848cc7641d4c16f969cafa885b893c7653318dd7d62ce8e5b64c371d5852990e8d2396c7f619279b8a64a72348edc4324f53dd932d90790b718dc563e77948e4b4cce10e87c77fe3edb4b21f297cb89ff69a31b396b18ab85c1865fdae779b36d21f199ca8e5ca220eac3ff58dc2c3ab4a8e48679e4ba1)
(pk 9 38 0x142683985859c6e929b679081d5f976b263c8f00faeb494602054f0c7c461a30e2c60b566163b3d6921049ca8d46ed31d071585e47b890bf976eb16518cf072ae109e1fac5da7bfd563b485c5deb182e0e032e19c7fbb66d142bc2642834d8a83cb852eab29a7b3c856958c8f2d30eb6f9083e12557e0514b42a6c6edbb390edaf39fc8780b564297fb0f2dda8dc48536050780409fb19be5c4b62ae038ed242a83ed8ff77b3466374d94eed07610496dc5f2fb2eaac056352338cf07438ed0acd7d8ed2919b1c5f5a4a672f956355a8e582d6ac83b391e9b67a8d2e871678e87afb89d6cbd9185b55f2992b1d56a2fac2aa39905f677dc98e3396790a4abf58d46a22c0f37e4c55ccb18dc3298a8c371a4cfb534e1668dee97e0902a6d9eb343858104b9329a1c52878aba8d39d36039e565ac615ab1f746f701cfe095594d0e2ae5d6f00be809bb01c2a83b3f6cd44f14604852a774c35da6b559864fe87048076455c15cb299a92b1d563a339f6b4b7f6e0b3519f2f2d294631577d6f97103c562131abfdde99021a8ea5d0e151f))
(br 151
(br 112
(pk 7 19 0x7c9765c63cc7d91d14d59150b898e9e0f9da6c1666e5d6963d1bce5d2c44bc6962432597cb665d4673226cfca638dc4abbef217116493da5c629f6e37d756459b14b90ece43eb4d19464b221b6d396638a52ecd1013cba0c62674da28a6669c6cc1b123b2144488e21639199d22a72ad3c3aa39222fd0a22fc3de13393caef41987aec97cb25fe5189374e67f710e1)
(pk 9 38 0xfbfb6165896046ac6321e2f96d697bb8dde03aed70dc507388469f46bb05fb607a1d06f902a6c0537491961f64b1c15c5de1788d3cab993951bec4a77da5eebb1b814080b0e011f7ca6e5cf34c8979d887df6ef610ebe537441d166ac87a89fc0718c9ee1a6df2055da11ada1d08dea451a49c8c46e5383c844b69658eb236136e6423e29e0aa94dbe5f61ff388472f97b8adc4944a84839b2ea925e9c421f15aed5ce09c652eb6db5188be7d7ba9ed220d96a4dd2b504704e2b5da32a0e25be56d573a9c622f975c45284eb6da1e07413a0db5188bef753a8d4a6cfa3b396dae721e630a6a97851a1394ba963ae3db2c3a4dbca14d52fa2058a0048f1c5f41807bc97a3495d815f29bd928a6d843a518bdf6ef0fb6423920bcacc36db3969133de429202a4e4fac4a6d5f7bb0a45b60535))
(br 119
(pk 8 29 0x12fb43c2f45fb9418be499b7d65d1741e0bd9c55c2ecdd3c144f2aec6bb42f10f3115ad34e0c71687f98abbeb4daec2f6262ecdd63538281c4894d3dae1f15839178efeb48c6145dd16268342a9ceb151469ebb4c315975243e0399e4c7217a476532f923c49055389f26618ae1ce185a8b7ca65b29b13ebea4bb0bdb1b26cc9e7a4b8d0730f5dbf4089753203a6d4614d5143a978145a4a726fd58d366e1655c89a9e60d69df2854b1be50e25d7cf3d141d466e7d7b23931aed4bc29a054d9742f8a0facca722b971bfa654546932e9c7250e6797)
(pk 9 33 0x4a25c3cbbe3bab1e51fa06671446930cc587f8eb492e0688afc47455f051112a59fc553808142c240f2ac7f630523f0a9cdda5b614d80d59a92649c577beb1a8ccb33f5a48f158b31fef865697d6943f0783f8b2e25a70fedb5f2afe4ef6157c6ab18125d563188f930a858fc32b1a91e51dac718a9d4bd660eda23516c2ef03c040a0ae977b8c70ff63686b267d67e127bed759fd88c2dc53617ae59308a227c3d9e3162621ef2beb11911cc3c55cf3445a9acf253ca61e16a6acbab1c535ebe0594c536c39267c9f83c2f828046ad66231fcbf9ce2870fb32f712372331b874fb28de6e281e7d8120e0b445591823a55c7854a47e07e383bee118dc89a6e5e8c51a5ce31ad5a979dec21ad1abe259878597507768ca0ea90d508de4ca30e83ac6253f9263a8d9c2308c55c4b7103e4c07438bc23250483b76ec8fad4620e4757459796c6d0215488142f33b2d328353a6d3db6bb)))))
(br 160
(br 139
(br 119
(pk 8 25 0x7b80a12335a4139745679aed374d983071071724ce25c8dc1f712aa4d46e672e8bda65561a84957e6a241d2a4fb49441fa60b1aa549e83ad29bcbc04cc85e6703c561bcb8d4b4d12ae870516ad71a5f5a0e5b6dc862b1d8cd2a75b7b0ab127f0b39bb0dda6bb34c25e73ad6340d3247aadf2949b0b297a5da063f9b105b953a48cc94f3a1ec62968569c1c1204cf9764f0ca1d6969a54131a3d46bce195a41252f62d34ab4b43cc8764a09f9c7087d309a3)
(br 82
(pk 7 25 0x944b8396968be5213e5c119a9764045b483cf3e66c83a785bbe528cd36ab9265d1866045e7479ae6d23d17ea2f901648acec1bf4afa65b0c6bd0dedea9468143b5f539459ae3c3a25d9493e83acd4f932cc1a6ed26acab30de607a09ad258b052abe55fc8751a9351e39fa9b5db1d698710e6fcdd3549c6de2d3)
(pk 9 30 0x254d8bba24d8da84152a6117c979b67b8f2accd0b9617c5e6bfca0c9f5a5d91560b2459be56c86443d39d2ab1aeda5c1d2b53492fa55db53f93dc78cc32956ca5798ec62cf6dc5f5b05a89b4fccd376348328e6d199a3fb68fe197c9d8cc1246e133412b217a8f1c831b57d7074a2de49965f3363413697a0be25b36ad8f26308be0fe0e48f6ed2a3596fd67bdc6e738241e9cc3c436b672ce27a2de8ad2f39f996b492c2f1b5ba3d526bad28d050ff4b32d76a25995499846e42b63647fbb55a4c3b2ae6ccaa642f4a9e1b64b6408804d17e6582a34a29f8218c76a23755b3483e5a4e38a49f473e7cac149871483341c58becd1ba4ce72d9edf5897f07561d20e3b5369258908ad5f8c601345fbeb32d48a64c5a8fd44dd6bcf87ebb0ca1c0aa255cd5a6699f597d691d8c69b1b53c0f028758e61a5c9b27bd3adfa30cdc8d160b1fd39a7246d8767)))
(br 123
(br 163
(pk 7 19 0x2f829f299897a0c4659097ee5155fcaf3b8bdd1a332fe08b68308ccf64bb4b6b2f34ae3d692186456b71566615350cc7660a595023ab27a22946b84359b1f2950633e334b27956763f15709157768d4662b1193d2ae3e496fc6c506234a8d128ff066655ad23f1aa35f5c913c468a3f3b0efce4a8de6cc15119e18383b59a3)
(pk 9 26 0x83907c15988d264f20f8e3b048c6bb4b66f0287f5b0d4da4f838bd8129b51bb1774e7e213026ef0559476b3a72797455c5ecc3d0a83626b1b05d693519b8a5b24f0bc12e3ff49b1fe11943732eac56f39d6090cb64b2599f4339aa31fc5ef427ddb045b6f2c5445d9b8259ac752a328de8ca0f0646e7f5a58476a5ec719b6563252d93c46ce5d9c4cc12c71940be9c1e66824d4379329d9c46195ea8d478ccbd6fdbdacdfd2a6e43159767e7d289da4ca29e1da2b7b6494462dcfed92ca55c7982839485f9a45b4bcc941b60f9a330289f228bf1b9f70bd1ecd9070eccf8c3b0d89bb5727ae77f6f6591fed2524329f8deed93e52ad89537769846ea771ecd03c9ec4456b9dc6b7e43c243766b8e8ca328cdcb651e1672f82a36b346e2349dc423a74a1b65d274d89632f1e4b82bd77a4f12e0d44c2418deac66a2528d4d828959b8e1f9829fa584f838de44254b91987a88bdb37643d6d41f198f463533c9))
(br 119
(br 159
(pk 7 21 0x4aa9eed823151b19822d0e932c646956c8fe16946252182db1a4f22c43c1455e5f8d7ab290490f939e6939283c8d29eef6c6ae4538a76f635125f04978a759452e87896352ead3769269724d8f1aa704b382b536a5c6a7f091db8cebbb512db9136096de8f64817de9d890df5848ecfa18c9b4c2a49f18ce7b443125e972ec463103c0f243cb12185e9715723d3525ee7a3)
(br 167
(pk 6 22 0x1769b82b4d32a71a9a71a25dedc675a8a4ce44bc1b16d49a9c3297cc7b8910ed70148c95cfb8b336179b77b9e90e4f4a528d4dcb86ac49132c49115cdd190367)
(br 175
(pk 8 30 0xa7052537c17ca296229b9c426db7cb4c0f6d6266daac5997c4437a2e30168ca725e0ab5cb2c4c621eca14d52f71b12afa22cbca34f2c5b7e6308b6a63bcceb3752f71e4a60e98c589a144be0e03cab82d82533203c5e3f81ee351b6d3326148b14a7ec94eab2be9ed92302b68dfb131b45b7b6c9b22f1b29f260ad7d44957c647a64777e44f079b2692c43bafe4f52017ecf6faeadf207b1e2789f1be707f8dabd713e1c4a1699b306d8d7190de743856adfad3353124fa309e8a4a07abee3e22e329638486a7f4cacdf225e17bcd27b76331c468797f4384bfdd45b6dec6ad34d94f16ec52fd46983b6c4d3251a5e3f83ca5ec3cc748b6a8ad349cbf3049e465dc9c51234aa397)
(pk 8 28 0x1fc7f728978b515965691efc96e7d7b8478eda26d2b4dee7f266d23fc6897b658f762d2f7119fe9cfa7adef8c275d9f52ba4722681b6a4326ceda6877b9e9a694692cd585e02dfc62db1a8ac2f0c88e9c8af49bd93338c293537094992e7993776db8f4ec692af126dc648742a9c42cd8ef5c66ded891a43307370c67afd67bdc464a625cf2669d8c37b4b66ed23476ab624664a7f2c8c59eb6512edeb8c465f1ca8d0ab5c05254ada476a5db73adee9eb194b2cf0dd769d69eb2c8caff825ce34d76094beca4c467fa7670669b3fd384f55d392f0bd0a5397d2669e0964a74af929c247fc71d6f41e718dda667a3))))
(br 121
(pk 7 25 0x1f593cb19c67146d13123c927b0e5d4bf932483c98c7aec411d363e827098697d18979c7738877ac31e8fe5c937ba6d2ee191edb9fc95f2af89fc41418d1e5e4b8a5974c78d18dc67f19584624f3aeeebc09db3669c2f)
(br 185
(pk 4 8 0xf462357146b047e7240cf5a6e397)
(br 118
(pk 6 19 0x7b2f2f5ecdc1438dd9660b94c8dfa4e60f116c1e521d02446c98ab874f50c525d5e8acb16ab3217622d8bd36f9)
(br 159
(pk 8 22 0x55ed440db5a33fb092a0e840a4682507028c7b22ae8814132e4b9b327769b382920b3092212db85c99845e7952ee3222048bbc62e97c467d61934bd185f0c68f6a2f98bcd2216cb6d5b75a506954ba8d1a3fcbca39b38e491124d160b650a7f189b3c62f947364bf8d3cd4b0c1de8239365eb9d4bcb4a12da6da6726a166acdbcba0f4e58c9352a25262da9fd0ee22f68888cf369b6a7998c09237ed58ab926e3461957451d11684a34996de9560963895c8bca2c11cc690339a36c885fcf413cb8653fb6a512fb4cb1fba6dd88b64bb6ee69c724b8c3c2c95c82711997d2f25f068ac6079f95b2257a25a783c5)
(pk 9 39 0x182255daa27d79a5569129fbdcca25588c3e5c56e2524f1e8ea45b231b4ce47b46e306ef34a2b5a5eee316b9d4e234a4f4ab098a3dd90ec12954b9e8148c7a5b12d66c27e0782d8ec532adabfb8bce093661c7fb49019e613a71483e1a228ad8bc36b447f3315b4cc30bdb2097bc541b08b24deb0a5564b15996d6923d2757c3218a924c1e41ab50bc5ec88e794ba4984e8892a6e7620aacd0e63c740c6d314fc3f971c915645983c45d1f8582758df2b0a560e55b08652aded268323289e84a5197b7b305fcbe2ae75a1dc34a813b2970b03d269c6151295268d34f041583048fd4e9e21e282749a0c9e1669c6bde8d0946288f3e7b054a9561315667a07859a62dc9ec80f096a69d9787bb26fc8a37e93a9c8f03cda8d29fad2fc09a30aa1351b50dced36b39c5f7e9c68e281eb39b))))))))
(br 165
(br 123
(br 116
(pk 6 24 0xcb516969914811097c4651c10929f34bb9d08d09854df331ddf5461f0fe6c01a2d2d5f2911a6463838efacb89906c4d07374dc15119079951afc46e58fcd2c13a9ff1dca477cd9291)
(br 112
(pk 8 30 0xc7262366a65fe373d01ccbab4da893cdf4a2512d10dd44a783b36d253a7a6ddc0997e6f8960e25ff32cbed7c4c36c9e9641fce658254937471f87eb825360447c18c862b27a65b55da1f2151091474aefab87aee9b118bec4c447259084e5650dd472d0a429b03dfe252f827e21f5bd4a36b34077787dc64cb1d11e91926cf24ff514eb8f048be0fc181ee3466d5b7f31ea4d738cacb18cb66ea6c0f5d8c5e6a315947a73ff88de446fb5ec642631214db4b7796cf546529cef3bcd24cc18d1c7)
(pk 9 32 0x10f51b34dd29c1fab36b464f18dc796dde17fec67913748cf9664e24b16c1e9b0c7071baeec7275489b4f03e8e5381246842dff9b91aff216ba49dc6e0a02f02a0e01d2d3a02d1c4a5f12ea699d07246eda558a88f24966a505ef87906bba38dd4a34cd13c240461e1b528cc3e098323c4a66ff83cbce47d8c2f12b3c90a3c9a6648c61791806365f812dd02b4a51c18c548ab9ba49218c5de9b1b462d4d796ac02be55258eae0e36a4c08a653c43e34ff297d8da58c5366d5241487927534f87892db17e24b0f93024da0c1eee20db455aedb59a314a4cc5f8da630bb2fd58bc464cb0f468bb036912c1c67ae24a74b62bdc1dc37dbe40881e993fb69271aaf91ea3a6dab832c921815362f91106ef59bbe3bd20e7f71e6e95694a7fcaf6f95de9d6ae65340543d769f2cd9360f18c5f0be66c1f5de896a71bb1357e03a4c09e39617dae0934a2b5b85efc3cdfe3d69213519f43e0453a331b43eb49f5f87909e68a74b20e427de41d061f77a45e751d1a4f55a221782a97bd92e225a9c2fa10241e37c1304ab8d93879441ece48ed016224946b86c73e1ef6231d8c31b29acef9626ab08d0a2fd323b92c6dc104f9284e44025646c99481ecd2b29bbe565d1)))
(br 139
(br 121
(pk 8 29 0x24e9855da70758e8a8e41d63e2510258ebe41d24fba6dac4df29d6daa9780eafc6963a7288ed4980e855387ffe02427969b0314267ea7319978e510557e1791118a9cfe2583ad2bb51d8e2a7165b0c155183c9387274666ddb2c692937ca87109887c38053dabe44de7329a438a996facfc314f778878be88da819b3fd769b0780502cb27bccaf6e190981151c7ef94eb21e932fc0549be50f26580ae8131a7fb6a93060fa74a3b519b6eef3ca00ff82a151af94ffa3e3bd1b5e723d5f30c2a0440751d06df626e185ee2a702996ba03270c36d23d271da057ca870bd4431d2f03c745982f1f71278130ceb70c3ac5f8e490bcf52644721f0e6d9e986f394b784d0a0630bc09fdb66c43d5ec84c8721dea4d4bc8f0eabe618b579c87db1f9da00f45b701bd88b)
(br 122
(pk 7 21 0x132ef1f2f7b69de87917ec3d8933587a95590a1517e04e3a292960ac759aafc9279f2e082b6d17917eeb4a250799b2657df4daa2299022f967bbcec5269275aedffc789452d24560f27f5da42bb189f60c8326c7f6dc934af955f6bd5a1db47e3e29a3)
(br 118
(pk 6 22 0x41d24319b53a6e9fdf6296852d9e612296079fd0b4e83218ca4242683f1ecb37cdcfb71ebb5c8df333ebad362c41c05318bbb1b413f59fe2ad3)
(br 90
(pk 1 0 0x51)
(br 70
(pk 5 15 0x6b8fd7675a6d4e7d41c66158f92aac87b1d6951)
(br 92
(pk 5 15 0x1c84b123f513e9a8743eab5a48785e4f2501)
(br 101
(pk 6 22 0xe93aeb778960ecf41a5f8db06943e8730f678cd89779f413a97a8c924aeb2c0f7a373914526f4fc63)
(br 102
(pk 6 20 0x29337fd367f6bb69f2f79368781e75a4cf31f0b49049f2a481ebb049d61706f4631f87f4ea2d3)
(br 79
(pk 4 10 0x1963a055f4c805092a88ddab0bd8e4f)
(br 109
(br 81
(pk 6 17 0x6d0bc679acf2c63a161882aeccd5cee1e5907762591f41c4bd73b4b5da3543858560a1567c924c9925d666a4c1e177ff9a83aed21798159e41fbc0f0bc7)
(br 213
(pk 7 25 0x117e02a33e1e0a3b53a43c52c317950a259209d8e4471476a9943c931e0e76b8f2b523c8bf0168a1c567d13d8157c8bf97f6336a848709c297e6851636b1c04b63543a8c56eb7782c6203363ad8e29776d4d0960eef21e0ed43cbdaed0b96275bedb87d4bd3345de04e87a4a130156341c88e1da0fd8eed0ad4d4cff817464c25df395739bac77d9fde67d24ed45642853b177aeda9a3183)
(br 235
(pk 7 19 0x9927f0f9096dde0918a0eda43c560be6c43c1e75a4c0ec918a6c2b41f34ffbbdf19a05ff830650be4b3c13a15b52da0ef33faecdd419242f63abdb2c582f4db2c1dff66a0c66ef3ac627fc1c6bce82d0b07524d83cffbb499f29fa5)
(pk 9 27 0x3e536a3a58c1f1d697247f8ec28062fc8462492960bd099327e02c1c91c11014051fd5a2fd0a42873b44aeb03a834ec918a1e2136d23d5602b29af3887e47962fc2f0ed61e94434bd5f1e54f156946fd46f923cb71d16e1d3507c3f1d5f79d6ebb4e78720e7e5d822277e536a1c7f33443b47c3ffd44ab4f23d5f1a83e7e8767c9892ff16e88fc3a941225bb076747f2df1d46a4213cf6377d1491b50732d4d2647421a292ff42be1e9314a88bc224a5f20317e24828db3214d499450f0ca6d8fe56a68eb49178a297fcab3e56d61e41d1a2605ef949e52db2fc9d5dae7439f405461f28a1f1ca337e0f829329305f45b429cd57c6a8767c912c193217be43b2fced15187a4cf281169617977de25e32b8f2142a0d9e7ffca050783a015b4620af1e8bf15bbcad528ccfe07a1d9b3602a2fc4a050ee19e77942a3f3fc7487852c040a56a3f0ed138608944e110836690985360e3cb3a95739f2cbf0bd373396297adc992b592838b5145071f95a90b6a514b29792bac43264268503c02a517899a3960136a1d3ac52d2cd8b))))
(pk 5 17 0x136e19640552cb41ceb394e70223f5121eab2527b1c2f)))))))))))
(br 118
(pk 4 7 0x3dc133219d49d765a5b50729)
(br 151
(br 85
(pk 5 20 0xdbe6aed067f51b8f2d814634d8dd4e72916263f7157e35f3)
(pk 9 35 0x38604e051d3754eaf14b79c04ce015193c0f3563b48511e3cdd48b1d0604ef30fe682b925b120ed2012b0befe4237257a4921a7930cf2413a0e044ba87a4d3d4e1f4dabe835d8dc62aca4471571da79408ac64923318931df924aad1e28e461f039470fa2204eab5d8c5113759a8bf15751d5f2e9862f2170d6318c231d7c817130ac49239318d0723c8511afc4b0f37af6231896c757e83d591eaf8117cbceb480cc86f8faed5e4a9ce02044f2bd87274cd1578eaff331c2701497a652602f40745f82b924f5592a0e4627877130ac83a7d7e04e86889d7a799b59a3a6a210f4541d1f599678e0be1c7fa2b4b699aa29324e4a783a6a165b50e5b41d76fb671e82c68ce31f34943f2683a9cfc0fa8c8cf315f23558a99a56888fc864df28725e2cb126f42f7d87d32c4c568345fb2d5f89603a34fb16a51a31bf2d8b63ed2d96467149838f4d47b763d1ea6d02683aed4e922b1ab81345fa5712c0746a0d32afc14a27ea3eae20ff225b2c1380e618ac2a992ea8e0519c855f02c680aae4e0bc94f312f5da09d2685578f83f06b48c3d07e13374a3462f80b3632a0e0ea10279d0becd4d92a34dcc7bb65a9))
(br 99
(pk 9 36 0x6964776a459e7628d279245b2f2d8d5f6cb157109b6e3b4fe3302716cb1d63973e98d77a7e21a385f12a13f8cd8e6315a8f818c7e496e0383e9563d924a5bedc7924be7f699f589abf8312573815e6afc3a08e2f91b3d9667a9ef12b8f210759e21bd950f6383cb5d96e4ef0b24be8125f3740b933d630f5214b762c73f928ab9def317d82ab58c94c63da2d339af33d067c3e2233c1f836387db9fbdf67f0e92622f40719928bed351398bf05f93c44258dc4123a88989222b6087dbed3257151cd02a4a92166ed58269c16010abbd8e2f8271d67a46743b1af3ac2f078f4eb0c3c2da585e05f293a6d0a8c70e18f89751a12975f50a9e03c924ae714b4e97ca3b4d5e49916b81eb4b2c661f3f05e57c2aed69f782b17cb71b47c85ef28f88cdc7c95da0f205230adde151987c758e31021e2dc4ac7f25c79d62f81e052783c986bb5af4e5b375f6ce258da04ebb05475137)
(pk 7 29 0x841f6743c46a307ebf45faec62c4c04a1da885c885098f456724aeb3ce6c7a2379aefbcaf8882e74166e6d09394d8cc0265b57c6fc569380a949e5d01c6d528d1ea1152f31c5896747e46e98d47483908ccfabb0f8ad111ba743a43f88879de371f85b17de8e93c84d0963e26bcea442d11c1668966b99d0777c9))))))
(br 105
(br 139
(pk 9 30 0x19e198d4e546834287dc6390933d066f96a2510e72d73a1452c662b356d975076dd4e7f7bef87b47e653b8d033f997b7690dccf2b7eb782ba3426f93746b4a7649b60e59d59fd965b428cd17e31b05b57ba9dc61f5d9ca743a2594fb71b8da07711fa53ac2cc253a593524da5825a76ca7cf126f61d5651dd80592078759ef33ac631b9caac0749d2e6617abe2657656fd5da6e90a5cba03a4eafc631b9cd11f76919aed3ad74a20cd47dc45a5ea78101f43a881a37ba7501bd89d6a757c952a7f6dc6efd672ec089f66ea54378192a47519ca56a02acad253ef923d7cafc9e7602dbf6d117edab736e41ed21f038aba727b92ac9453d593db517e37dd77642258a5a5c0fd1671d667038f4cf27d883badaf47fb7e27b96fa9156fe55dd85e7a01345f8de18dfc67035125ba8f3c6d3381014e61c8390f565cbc7)
(br 119
(pk 9 28 0x194ce33c903c94b8e7467b4ae7af538cc03ac6a55f27aad067f4a0bd3d85aea68b9c5eab0529d09884e2fdc7a1df2e384f9203a0c464917c883ec7afcc753abf1e84a44660f19e8cb18155ffa4ee794e36c91a85bc9db95fb1ed746bf4dc3541d063b199fd5e7bb62bc5e9d5da0e3367a8e6c06a0b4f765dce853536a348a4dfa43cafc9d324a8cfe8d57d3a6d94e992805875981eafc894f9e5607d6904b1c878ca5db9d463757977b7499aeafa2fdee3188d062b69ad294fd83abf2bfa78a2921c468c7e6a40fc71aa2201ebc57a9e310e63213911589d91db0dc2978ed74a1fdfaa49522af4cb64c2288b8c56dbd338c87d136e95cda51795b247a8e36c380591038469405d728c9cf757e6fc631595f49c07527eb1c4f52f17a1da71a21314d7e2fc55fe1eafeccfd0bc7eb6c892b4c0382b8629afc0537ed73064c8f97e489b5ae2b5183c43d1a02667a476ccf51825226b630dd5f2549da9a954bf510be2b9)
(br 159
(pk 8 29 0xe3675983cb57625bd897f1ae40488ad2cba2397f29f8cc77a718a59ca4e52a755b056fc670f2b9c24093d9b0268d265cd942513d03d364bb394425b625a482867a28a7d299d365b5718254e5b51b6d3a6d509481ed890f194e242b624b91945081e57d459c235102c936a8184a508a97f2e4525e4a095392f3a52e5476d974ce25dcbf8978a0951a8edb539fe6c0f3d3cdfa6508e1cc4536589bae32551a064271a7a8e3290e1f46a8d477a618f7640f6d948bc048fe74b6a3b887cf308edb9c69d1d87c13ae77ba154e7f57edb54b28918650979aca8e4c42318679357e329fdb75d88d73e6a390f296d895e95eca22542db2958e2809e5428e45e61acabe5d92f4bf1283d4eeb046e4f4d46783)
(pk 8 34 0x3d4ae31ed1b4ce59ef751ca221d2b7c0888fed467e9fa350609e3a8d6bd17ba0d6c6a252d8af4db64387e49c96adc47347444b24dfca4fb24db4d5b636c684a31bced76d68a8de9445f146dc522d5e094fda15a6daa0d5fbddc40f493957d82ab3ca9b2785e236da34087eda9b5f281493075285ef5b72e02a2bdc4747423d2ac176e3d1eda62fc72a3c88a3c192a3ece02a295ed36456d439e98f1a3583894a2517219a54252fc59f3a6da6f944d865d67f4a3d1783f7b2e19aae34517a049e45a3b6d099d17e910479d0123542054ea44e69d96bb))))
(br 175
(br 118
(pk 4 11 0x177c5667f1ba49ddde1d7f81e23)
(br 119
(pk 8 26 0x5baf489fdc7a4bf4b63317da71a375dabe9543abf6081ec4d260e318dd3609718ab854b62dd7aed2e42693519460f6c927820bee74f0eb2c7829e976d5fed757e4263349abe2b4d92cea647ee0a362804a7e0bd8a65a6f923c076d563236ad0e924aee3ba4cd47c3d32d96b9098c6df6d4f3a27e1e879dca263ccdd8be7f83c5eca37d8240f3731ccc58c678ffa639c3a38257aec56fb6dc5f43b6a61171e07b05a6330271ebe7e8264926fb1987df2ded4607e79261befa6dc69d539fdae5dd7a482433fd350db9bcaabc97870278f2bf655f9e7468d6d437a2463d98cb624e546e97ff0c79f14af0253d2a9)
(pk 9 27 0x12ffb6b3576cf6aefd3f92a421d87cfd464acd24ea319b123b5c30a8e885e7af8d44a7f66b2d5f2f92b27441d25cfc6a6e02a3897578be6d8d8713d953ad966a7ac4bd130d5f6ae93084e4fe51d67b8beb5daacbb33f8d7976fe8938dd0ac4753a75bd8bebb536fd6786f472b965183e1d9521352894654cd48ff639594dc5f5bf0e9e79307788ac49cab8875fd9ea5fa42c4acd5fafc6d10d17eb1c3aaf808d4df521f25eedf6719d2bdfc530e3709289e77157d0ecf422f06a0979c0952a3b88027110bdb23f6968742b191adba8cb95eb1a5f8152691c7678df04f34affbbc15c0712f59d780abe6c471c9a8c259efd4c8740a255da6c44bd477ebdc12ef01922be4d092f820638d4cd5957fea382b8df80e2f2ad3d0712914eb05fb549b649795163de2579409d5ca5f8983c9260203abe6cbbd3d1bc658d2f072c60a366ad2faf5e638ffec17a1e638e8be1c784d8c9ee303ce681507158752f2483fe859fb1d80ee20797f20f5eded2e0279d3cd357b7d6c2c9b765bd8c665fc405e6ef59a503a4bb2afaf83a6269e36d9829f62b37d2c98eb799c5f727a32797dabe128689181e77)))
(br 100
(br 118
(pk 5 12 0x7fcb9b8df5e07b3d9a9b00f6f093b80b2cbaef)
(br 185
(br 119
(pk 8 22 0x8f29ed946d1c70f88dffb4987827199b35f1c3ff0791a07cfa6c36c6b86fb7c9b8b69d9931f3ca263cee091b5f97a34eed95daf38243237025e757d1ad715ce8be015dc5f8319a6cb4bcff49dcf274629b71beca17d78f2bf4277a6793e0f1babdfe330fa669c0546beb696e1aadf231e340a47919a2fe0301f46c11b5c3374c9c633fd43cb8126cb1e759efd4da8cdbd792f5fb138a37b0946a0da6f757ed971b3cfe7fb3db2c19d28e293af4a39b03e0f469fd36d37193af6bc661be3d948af46831babe09c66196b9fdf5a9ddc77fd35)
(pk 8 26 0x511ec7fc1e5c32eb64322f364249d9b04ecd7eb3c6631f6a795fa426a36086eb042f659e7728cf1d4657b4eec946ff2f98ef391e688a38e139b2ff7e8cd1a729e72d53a9b17dbdd7cc70977457a2c68b459eff3f1b48adaa8d89abf5ce178c689dd56a393d82cf19896d931a9cfb2cb8dd324db8c043ef766a743204a7936370557ca333779fc2aa725f3bf42f049f5ec93dc30179b1318b8cff993fc0e79d38f4dcff365e83c02ff0fcb86eefa20d212dbbec661979d963f0fc68f51153b131db821bc5c707c12cd01538cc329d3f854d4b6048f42f627beaf933c79de944fb1b0459838068c99619ff9663c686e5f014794dd9a6a2db8f09c7b3a1e97e284798c81e5b6e3ae54b67ef7916342a8bf2785f4f699f))
(br 117
(pk 7 25 0x43b8b7ffcfc3c75566edab65c78cc12f717da66c874c4de744e1c98245a7ecc4c17f096873b1d2cb4b2f5da762e3e7c5b61aadc4379d0eb93a3a10898c6f39f744df81ca986ab838853d65d193ff3483bfde69736288d783a21a23141de755a0ca35e97ea3a7de8fe5a67e9c0ec3abc133609cb198e6e2b4da0dbc6fd7)
(pk 9 32 0x6f8fc9fd91079fff4d9be8437ecc060ff1c0b26618b71f08765fea3ef6fb0fc2424d1f1fe451e7da64fad8dcc37cbed8e097727ca39fce855d325bab2d2cbc66ab4ea8f963790bec0f63b4d3a27848c6ef57cc355be443470166b2cbb821d055a59e542a543a439b8ed6685e07b8f60bb9bd446e51d2b25fe66b8dfccd7dac9070e61e3907362870bd2652c5f1880af245963addbdb7c0f1f3bc64b62b6b80eb65dc6e9f41f786e32f33e4c4f9d73bf7b04e7dc9b1cdeb182fe31e7de2f8751104e2eca95ab6b244fbb907d9cd20cb2fb6d5826d66b8cfe7620f23130d3e09c5f6dc7ed217c77ef31e48498e15ac824dd7d8da6e2f9fc32d72dce90e669b2067f1b7e5bdaadb2b49245e5a427248c93c12c1438afb7b048ed04e3b4423d8272e8de4bec62093fcf883c951c937da88eb650631df0bb64d464f9c833ad075da17a895aa4d3af317c0164c1d8c834eca86d09d741dd93678ca2f33bc0989b21d2f6ee16c7fc1776968188ff3825269d0c85637a2873342f4f337b054e9d2eb4c84813126f5e71177a4b8b134b827af))))
(br 109
(pk 8 32 0x21085c38743ab4231048c6b357d69f904e3a04eafa5c33364e9bf21d94d5db1291016bc1d478cfe73364cefd90d88e88c129b49936858237e83c94c93642afaed690481326af4ca78461533fd621639f808296bb522b370dd387a5ceb2dbbd9d96bb3645609d969314b11994f983911313fe65c66c8bc188480c52c692f29f23a5dcd83bf684c4e82bcc053b4af6e3329a4f6fad52c7e2550fcbcec710c9014ca4cdc052ee2b6536370564a65bc2118b62922ac620a6f811b7ce7f94b7c956f9f943eb27ce596d2aef20e27e3cc9be1ffb13c24b1a64fcd971a2241d6cc3d821f4904e421d3643f9b690b72d87d259b6919a7484861d1d95bb9115d90771da43e6704e9311a64ab921d7db346637d7)
(pk 9 35 0x54138e4aacb7cfe5b7d8ee27f7aeed23ebd959a74fe59e38558f36509692b27e5c4fb18bae181ef94b69713feb15749a4ecb7dbe7133fd3d6fb4db6e096f8fb05b24261787de683b3524cee1cfa753603bfde70a9278e21054c83ff262782da1b14260907e7d82994784f9f8ad2ebd942a762cbcba9302b346ebb64b04929dc4e443f4ed784fce9bb35a62f93f691dfbdf21bc90a85e9b05ffe58d08f9427f602bf884c7d82afaf8ef41d3af9af3b8dc37912750a6583c41574f710ab04e3f5815f356d71b4564263a0e897e2cd3b14f8cf3a66da40941c87b8f30f2da131c4dcab8aad5f423a216092eda4bcf87d266e049699741c2b83141d0959f85e156bc513a5da77fc620bd2576839dd9c5daca74af69283b6a914bf18126e9efb15b5d36997c91ede41d3eb34da45691bb8c84b4bb8b29b920253d63af9760f2c7322b0c72e4fc9b137cbedae1f0234cf3886ad6d65e6c777a486376a0e18cf30250e26150bcce0bc093f2e91669bfecc110c1c3eb3e20271333828cfae09fb237ee209d095ec0a3a3eddfff3246378540a838ddde421d4bbfcc4de587))))))))
(br 162
(br 125
(br 164
(pk 9 31 0x6486f923edf3e8ce2c35377d926543775b6a2d49e6986ecdf66fb8417595a88c1e597c60f8bc5a7e1bcb9c63638f3456f32897d14f7026f559f025d5ee79e687c82498688c878a71dd93c3a3f1ba0cc4104c47f3c43a7ceb1bf981ade1d7c67e07e528327badbfc6cb7516aa00cfc965e1bdd60d9f93d55963716f7c2b0f215b62c48eb9504740c933fc781692d912f41be4ad78d0e653a9f709853e3109165c6f3378f8041a7d0f88dd59a4fa89f97c1fcf7708a676b49cb49ee28897d3e97378b8de7ddf7dbcc97da8978be044eb25c6ecb88863d9133d5045bf26b5125c742c975972e1d0d32d0f21d3e6a6c9183e6fa55f2fb27acb2dc4fc71112f3808d565ee2a119942343b2cb45f1784f295adfc629b9ce34f8b86a0d5120b8aa9f41e40ab9c3f3705555bce39e46f830fb647cf50227c1a2fee27ba8bc419ebbb03bc62f9dc0aaa4f62bab296e95624fa350348c990fb785f3f38e7cdf377b8cb243f05e6113b8fc7cfb841d4396b8f5518ab2c5ff)
(br 178
(br 66
(pk 9 28 0x6553a5d4554de591bc7ffe53b1c8363ffb8a285dd904c27f773bc95f3c5cc2bb4afb0cb2bb5975fe774f80ea2932930d66b7ea769a3f0b9a6dd9297c1237b7b927f8b27e53a4a505ddc92826f6fb35097a16ecf720865cfef950b68a3f01ff69a093fd269cff77a226277f19dc974aa8922bb653fcdece49411b2aedafccef67a4b9475351b80e611639290555fe42b3c37ef1dd92b4ff230082b96e4e365254d51e49aea885beee311975b2a2594ba4d9c5a2e2d5575e2757fc51f22fd57799c1203904baa2ee491a8b3ab8cfc6ca2c9a823b785a824c33a9fcfadceaff0cbecfe42a3c53b52dbe518d2bbbc296b5a297bb8cb749cfa8897ea044bbe69c65aa7b918b4534f9e35aaa885cea95dc02ce097bd9a852c58a4a2b2e3254aede360fdd4a273db2cb45abc3c0f30a01947b0df7d56e42208f61f52997e1fb68cfa24ce07a8aa9b501a099bf09952e52dc03186b223e4e1f81c2dcd7d455c0a31abf7d6cb53a0d2b9fcce37ea2aa03948b5e2753eeaa899d960780e591f9a892ee6b49d154453f55203e7c5bff0066f11f6612ff9dddea733a8a29fef7b7)
(br 59
(pk 8 26 0xb54e15a9db77da54367f0bd518aeccfef4524a5c5dcf2acbf33d04f2807edf243e121fbc630ca67f7ad19acb932d3026451d1261d9c59776b5a44d8e08e7f0ba5436cf18c3aaa439ab34b28a4a77f714edbb1c1e576962370e8ca9701921bf3571aedee2cef3f096496688b5dea7f311843ea955685e5d127ab8c6ecb59cc911f73b8bbb23190ef9553f1885b2edbb0814ba3195a8c5ac43ad556712d13892808270098c67544df2671d21497dbc51de04d47d23ff007fd267c876f)
(br 73
(pk 7 26 0x4b30d5fb0481584621503c63550b8be410d813acf89702ce52626aa7e0894faede6025d18f59900b2d2e35f7a6463290bc386e01ef7ca5d798eb33245f189fc6301c3a53f2389fd1004c2ee5237195c69751927f798b25df6c2c4c4b30d32a24bfc8e3d6a9333e01670098c603ff9de9f0120974416b35058fdbc553737c5)
(pk 9 24 0x7948c14d604c3612afc95664020f048c20504630d6062a888f1ac0c399e0711e23db7e27e550fe48b2888555b318c081f3e1f2d67cff96c0a1c5aa8986db8be92163f527f86b974f96d321d3e6a948558fd4032407049065f86bcf3ebdc82a2ff2cc54d4ea973e82eaa0435acf3cd423ff7ca89fe414988d4628830e4b9dc59f27e71848127d9f37e255fdbcf2b2c461d0aacc87b8c28a4ff0ef55daab37dc5eca1d55716b17c4685cf1456a7dd6492e4f817714a4cba1d0125e7cd4daa7f638c6a20f2bf494f82566755a231908dd525f2822d11aaa4d259c410394e49e79a803bb968b0ca9f16a7d1e4fc92ef08b7db9d4b7bdf635639f87ede557caec5f35bbd268ac72d809680a6a9937c39ee97712ca0316a7fe2661be544ea8749933fcfcff232a9f6abd46b3e1f98c877cb6e3f4f8ca31bee285deaaa7943a61118ddec2991f88c65cf25c7e49b5b8d440482173381e1fc3bb86a0724c59bfd9))))
(br 167
(pk 0 0 0x0)
(br 185
(pk 9 32 0x25df3e7028978249573bdcfe6d2e9d6f371905de215eeb1f790f3ac5f7986fa9fade079168b0a648a6a79c5e4bd2f6b29ca7979f3bc9f27c97efa73cacd418df32e2a46543be5841a7e013c6378ba15e60440a993ad4be7ce3ef017ba1d9ecd617541b2c654f0b00780e996da1c2c824c9fb78be3b2be5844be9c9f189fd5f8144bc82356d8562b8b2cdfa21f9daef06ba809b93e7e1e4476f710129e1c2f7bb3c0dd11df21b450143aeda7419645644488e3fcd7bb1db497cb0dc583edb4dc12ded7680b8b35974e2cf3dac1ac22e1bceb6264138cb9bb3c2f7c808062bdc1e42ec635373df2cb0b1fec87db6e7da766cfb659e950b159fe1425cde7d281265aa0370bbc7ece1a8de16a994f9f3acce4beda889f7392e4aa499f33de4e8513e1c9f3ecd4ce4f37167860137ae897085997e26dfc9ee3742a7fa93e4fa97c446d4380e4f2cbe589a15c544a5072e0f26fed98eba7e444b2f73ad0a1a4398fd5441bb23efcd4ed92c8379927b7f183f4ccbbecdb85efff)
(br 177
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 192
(br 73
(pk 8 37 0x3f75cf875fe25be50e7fd98dde62b6dc9f3f028c65d49c2e310bd2ba12c8742a873f9f62904f7119a99c9f27eab79b7db2af53ff640297fd36f08bae19be8984c7f74ae374bb6ef099fc0dd5616d5b73fc2bf4fa6741a8b8c6f61f36c8b05a7c3aa253d562456da8c5faea59619936e17cf0ff85c68312f33aed2b50827e8701f338f6a308b3f9f614e3d90fe7ce3310a8a74a1beaf71fdb79e70cbeff105f27f0b8c42a8729014267b8c2d45fe1d75237707718ecf53dc8c821d428d4acb44cedb7ff7805decf6b)
(pk 9 29 0x2542957cd5daaa9ee6aa217a9418c4db8bf0a10d9a15f2318712f14fe9ee56256f6795452356dbc26156b4c85856de55ff1bb6f4e6dc16de47f98379bd3bf83517c21a8df8c1b8b4110b2ec2db6791e4622b6fe737b2f04e7591ea70b3ff8c5b2f9673c8d5aedb7eb3d84fc61aaff7d1be1b1b8d4829743d4850e8fc5f18c6e5bab29d76cd7cf11bffbc0be390f6da0c32b097d2bbcd2a08e61819752e49d16d456e318bbc24b2fa527f189ac5f4abfd666de5b8c87a8874cf232082d2805d71cba0b6f1e7b3753f0fe1cd7206de02db09264f723ef3ab3c4b2ea8a1c6ec326e1bb8e19b90b0b8cb279452fd18bfc5617352512c088df89408b86aa7e55118107f67019e7ea77babecf86b4a25edb96864ee317ea55ee7d4b8b4c326db904f2b2dfa1d16ff88d45323f4f932ee1fa1d2ef09bf59fbc6527f1cfe29cee5afff7445595be2f8ca59e338dbccf7f88cce050bd45274b8ec53288b2dc632b09645f6dca568a67d156653d516b79dc5c6f1f8bd9))
(pk 6 21 0x35bf475774f9ad152edf4aa505d0fc67f42bdcb44bc6283f6237eb353ac6991339eeecb2e9333efd0b45afbb387467232b2d13ab3dfa97e3188e4c319d4fcd4f97bfff786b176f))))))))
(br 160
(br 101
(br 220
(pk 6 20 0x6b18a1450227a3d3f3b9be463bb789f3e493d37b59be314ad78634e94df35255bea24f3d4fe39bfb71aeec7ba0cb32b1ac48defe4aa9cf4627fcd)
(br 213
(pk 8 26 0x1fa4a1c46169513df4bcbe7dd3211d39d76e4398924dc9ffd10e6295af1bc112567925cd61fc953abc2db7831ad06dba2abe346b4fe58eaf94adb3d158c5a59ad3e87c230df38e35a355ec26a1bdd8356b1b5bc320d4065d55118b283df3a9d7f26f8ff0928de2c839dc5f7cb0858deeba3a60b429bdfc6f9aa064a8511985dd793d5118ac7b37ebcfa37dd9a7a59973e6da28eede45aa6b291ed13e709ef3e5f09)
(pk 8 33 0xf3a3635beb9c5ed443a09e2927795da64624f022db3b9e91a4617d5ede16db722bb576f8473d66c74c134e28e98b3f91a772beecff8e513d4c87417f4d4e2377fd109ea8ad3e55e3293c627a3fe194fc4fa3bcf88342773f8f4be7d0d8a9dbe7c9f0970dc4dc25870dda688a5fb2d323570f7db70b3bb127f049f70861d3be47693d147ea2ab9a92027cd7e90ad695cb63118d2adf29cdc7e187a7d846ad66f1b8fc47249fa221f7393ef42c854fa34f7cd7c8fc627f0b18d693e25759ebdd1ac2eadf6dc5f3f8c4ad50e5b65bb8c21fad2c8b61c46e20b4f4fa506b6e8d422ad39ef3f76016a9ea64d69741aecec44b4e8d0baf05a5ca2de6b70db670c6314e19a80d6b1aa89d6c23111858dc855f1ba707)))
(br 185
(pk 8 25 0x13e99698d715c5b2328c4ce35b4e22831af0963aa253f08a7fbe6e6df0b7c56994bb8c70f0adc1e55952a759f835b671b0b3be487d30de28c49f69b6e1bca8acfa097c92fb24a0480f53c63398b7a0e9c6de34eb1625f4c951119507ee37a2897a0ea23515614ca05e7d75f19c6fedb843dea29884a58c27cc656dc62aace698f61764e31ac269ebc971ae2f9fe59ad8998645f3068dee2c3be57921de8d73235d1cd)
(br 174
(pk 0 0 0x0)
(br 87
(br 139
(pk 6 24 0x494a8b362e3d2ee29369a5359252ef5b720efe6f0e895047d3fd6244a9d6c49eb7e0ec27fc74f8f4c54e7d0d6ea5ab73fe6985b767)
(pk 9 31 0x2288c9eb62116f71888788472532951adb8d4ce6f184ac95328a4f11858c5452a25e3f2288c49e13f7b89337ee19b1354686a2dc535caa108c7ee3538c724670b255daa26b496f2f292af97005f71895a0d76a4cb2159bf0119542abf6fa6eb718864b8f658644b2a07997542f8bcce2d93ccecb28e100642607855aef55ebc894c45bf710b5a346adb9bc4bd2eb485c4817252ee3455135be9abb8d450e1ae152e685bc1c524b8296b89275cd89e54cbaa5308becda76dc4f3d617d25dbe7c6f8ad4e99d306a35bdbe5b73d194b4aa493d554a8a7b93dd4628d7c92e98f68c1c3e62a4c974d1a939f52ed64f9af3430efa2a79579e96c6ad71a462dbc1dee7e01e67d3469adfa7a7d6f729855e9310bde1c97233799cd649ead74f93e7a9edec83d3884c4f98d20e6adbb3589cbc4b8d8fbabea26d22ba09a0627b9442ec42fddacb45339adc40753a571ecbc1a356dcfa4be69bdfc9237d6e7d26aa6b3793fee6c411c32cbc954296d29efb740c5b31610bade165593a66fb944a69d3dda7fc7))
(pk 8 22 0x3fb78fe6e759f362f76dc5672a06c277124ded8984df29e4fe837d29e292e3bba9ba81a48ad8ea3b722ed4c2649f917d0e3fcd08d14d63faf210de62bc9be6ac28d39461f9188112b37c853badce523da5f1d034ae6fedc819865b36ee57cb8cdd6c74df2b352df419eb6a2fa9d0a927723d32ea4a945d672b7c9981b88c4fc2db7d0ac718c84ff087e073acf9f4df0fede0a95375069e2785b08b5717545379491a5)))))
(br 165
(br 161
(br 113
(pk 6 33 0xca538c6d5d82596cd53ea574cb947c604d7695edc41a2fb11ca4dd3b10e897b35df24a79363bccb6a37d9fc2e31)
(pk 9 36 0x3645f85aa17cfa16d97566815f2c96ba0db70e51f85277042f06d52d12f07dd89481e66e5e2d20c7fbc92852dda96de6a37d88207a226d7f7a79e3aecdb17538851f6c85a659a751e905d5823e52058387d4102974dd290eb05f7464f36aed58cd936a7d1f3752bb6ec720f97aed2d8b7ec9ec1aa42dce17a4c4bd3a216aed8857ca4112f4996c7d3a526e8b9c65625ef79f8b7cc7795bac0fad8adb73b1729aa5e75a658e7d2781e7f2a94b0285f4e6d54e75b1f8f2ab8f3acc6538f429a25f071b7077ca17814a597b6adec573a7582e142b83779c7eca5766c90ffb2a32b55da17907b1897ae71fd9ada9d0e81e6de9c3e2eee27b6c7e52410ea4c635cef33ad4e6221cdecdd02abd438f3b5f5aba1db7db187805abed8275504718c6205e2717f0c548ee55a70794eef23704d405608e8045e182054e563141cfedbe5e06992cd20fbc7cdd0af6dc79d67f17c632677e39b6a720a0e314ae6aef55413907c717fec01538b5db7d9fd2bb1c0a1f3d0e8b9070d0c54ec17dad94ed5d56ec2fd1877c13d0bc0ff59318c2fb20f8e23e62cd0e81eef0bc312f81e64ad6b))
(br 112
(br 231
(pk 8 20 0x53bbdc5761f517f8a31b3a7d891e9dae125a5b01f8e16fbc122304e3163b741fdbbacf9b277d127df6125d7569bff7d9a4f99c9f83887bd765de39de6e2dff0fa9d294e4ac140c635ce6e8745f6fbfe48092d427abb6d5243e2c4e93ed76d4ba1d60f7fd8a3631f32d45e8f4c524a203875244b1897583be2c68cb5093c8f05b870760be43a313382deb132e82c1116fce295a4ff7a53bf4c5acb55cd07c58f520aab2d0311e52f177)
(br 224
(pk 9 24 0x154e1889aaf37db1df2a3c5b35762f81e4c87d82c71aae704b6aa379b3568b48fef01eab3e4fb381ecca3db7fc03f86a34e8355f0db5cb61f930591bedb54e87de8a76fbbbec5aec567099b27ba9a2357d89bcd3e2d45f2a86877ab86920f65aede6a732c24ebb670e4e03f136b874936700603c353a49bb80e2397e3e4c77cad10955dc598f3e0b3b98c61e5a3c9f2d6ce26d1ce2536a3c84be72daf9e76dc0e658ea4c1b44d3517520b2e1caad76398f89b4c6e20f4674461d1bbfe7ff506b6c922cea7b153d513de583fa69ba8721e8945e6a7d3163c794ef946eef0fa0813aeee51b043ec75b1a20e2d4ad917d7625ff55f3a796da8c6e42091587732a7c6ef30b183eddb6b19095507a73beed3a7fa0e922317d553f468f20e43889a72105710ac684447bdabcc4fa11bbd5cded3a613362dba9c6ef936ebf1)
(pk 9 24 0x10716ada4a9c4bd73b6afb51893351f24f99fece0fe398e1f9d16df681be5738254656a1f438d53ba60bbb29cdaa1f9a4e85688e4f3d189099b073e54a4ee38ca5b32c2ba35a048f9b565f57dcf862d5cb153b6c07496ddc37125fa8fcec48b73a36ef8b7a643a09bf960929f5cf3e6832c1d82cd4f772b3ad2605ed52b7c5bdee3c773d920eec9bf9a21c73646ecd83906daf11dcc74a6238adf3024095acd2fa9c16a341cb6f3638c4df2da517dde4608db2e181ef97104a1d307cb7fd7649a485ce8f9299a129d7f89666ec81e2b17c2f98b5779996ef5a18eb82bd7bb1629e5511f96589078996d93d49f5491e86f542724c8e7e1404b393e95a641f359625bb638c49d38b3becb66f84949ffe74e6baed8e09de65b3ac1e4ebfcdcaa1adb334747abb16c130493ff5a29d6db56ca579d039f163b720907df41a1ce3d27a61d7985bfb3162491c249d6d6493e6e65e0844b4e8ccb7143b6ab45b9aee37d06ee3116d68d50e0979b4db54311)))
(br 123
(pk 0 0 0x0)
(br 105
(pk 9 38 0x690203b65b76249ddad3875aebb452d73909b6db769839ceb7dd529eb29578f24fe570dbe0bd696d9ca579254282b1f23273a572d6dd968511a8d44c22e3cdd6996dae835e41392b7c1af37dc1cf31f2a74aa3e6d923565b6c82ea1b6dc83df253acadf65b7a33e382bda8b8dc026f2a7aa252dd69be6e257a60d14453a844e99c636dd63d928dd4f54465ac10fbf8838cb242b753ad8904875bd8f564138d2df20fe6fb0db6eda9a9b6da2d08e4a3707d3b4e7f418b6b288d96fa36afb1f03c3a759f4438ff98dc4b113fb040f81f112b9d6e95c05af0749da8c6d9609b57df1e3483e9d7984e1125ad98536afa756aef380d18dc4bbe426427f410a76d3f8272b5173ecaadbbfed415b6c91973a1204c38da5398c652133fe09b74e9e53736b0a5bb61ba74124a9e2741fec6a379c4738e11a27637695abcd4fb552f4985e3ea9c3f24a2b62575963438fbec78f2d36eda94b07f659ddcb9c17b3b8fbb)
(br 113
(pk 0 0 0x0)
(br 98
(br 217
(pk 7 26 0x498bd2602ff5381e5ace09cffcb277ed8e7fef9fe2e3719cc492d32780e3755771ee69c76c526fadc11c7a9e76ec5a0ec2a5288746e07a15be7dff9dd9a4ac102a6504db049ddb46fb4d76ce3741ef22d427d8c4121d63834f42f5ce52fcd29c7ccd41c2729d6cd3759be5b49a3297ff82f0483413dd83fe6496d9540a64121f5133b86d906c9cea944adf5a6fa16b)
(pk 9 32 0xb7fe32b7b5ce3e775516cd2d94ae07e8f6a0f848ef826d45cdd334771f3171ec7335ffbe71a724ed82ff658c2efb46986936d8346a05293ad9ac1d32e769b6d768ca1796c62fb5397c674a6ddd8942e0942752bf2d712979ac675cd07debec9cf1a63fe50334cc1df6183e6a18783b6170d5e6120d15fa4959e9742f07f341784875b2510d1dc5d325a2d52047fba33a983b67a3d0d25bb6b0b4dd1dcac2f49b1db6fb20fde43d56317cef078ee421275d9699c528e2922aeaad95a0fe68961d27ba81e7703af68c5aa3ff6db2d635204b6cb5e7795da9e142db4cad8e1738d38f7ec5f5d8ee1a09c9e9913e4db6420fc2af2052960bbe7400ef89daabb097deda572559a8db24f516d0d605bdbed3a468f8d66a6cde4a74236ffa146b75517a69b8bab653aa332ef38a541))
(pk 7 25 0x52f1b1ba8ddceb21e096f9e6fe6d7bdb277a8f3423ddc2f65905c7e517cb9dff24cd1b84e0af058e7f7179825f6316d5f28274231cfdecb6d5f63a6f9fc0eb5635d977b66db68a674ab79)))))))
(br 110
(br 195
(br 164
(pk 9 33 0x1eee3cec5111ef5e3eaca620f2c4b6adf28bdf4d32831b474a376232bde90f9a03ed662d35db7c3ac4bed0623851e9f90edaa0d5f7da640a1d624855a7adf16f4ddc6d68cf8cd1f07ff66b0e96f197c25be53e35badf4e3970b5d62c1acfb7cfa8312df2990ea29e8c4b42cdd9e0bc7d7728cfa5e747a3735a5c359f41b8f6d648d38d498da5bbdc6a2f8b72b6b2bdf4af16498303664461acc5692e3a3390f770d77c85fb24ce83f3e4ba1d4432834c88cb53eda9d6e3c4bb5be973c94eb7f359e11c2d168665f8c4f3f7b87d9a03cd4621d6992ed6371b31215aacb6b4d226196ae479276a88b7b16e888be09d3283491b5641edbd9581e56c8325e2271c2abd77be7b9ac3a674546b8a4c39be87371f885e31641e56c672d4c9e88d2f5e41c90b70e899c623074fc5f04e8bb52bcd7762cfb8f83a5a196f692c4aec5671fba7d3a7d35ff)
(br 171
(pk 8 20 0x3b90a0eaf0bccebc8ce88af2c490f49b8896f71a8fffcaf36bff14492b778ed17dee4bc6cf8f436dabbcbcb38365b17d1b3e7d36a7ac7d6371e1966b2f5936a6907d6e1a8d888e6b74dacae33e999a15819eb3343f893eaecdefbe88514bbe96d70f0dac81d95477b17c971b491f8d289f41ec369295c8597e9a4af3c8b76ef9cd5c76565e75bddde9e4ddc702ddc8b5e08e519f34c372e4fde4d34f99e0e1fa7fbc77cffb)
(br 178
(pk 9 23 0x1c52e9f625321d11b6e3f5e48279dc61fff808db0abb4ce25bb63a9f6a01f5e2cff18af30e3490a5a1894fb72d17ab296a2907ce328fc13ac7b5650b33ed43a7f9b9792f9b7d36aeb636adb24fb2bf7b6ae7d2d168b350b61b96f0a6110c8e27fb75122ddca4696c11f15d0716e8992665106edf38b77d3ce366f70e34f785906d6f9db571e5d6ad30738be1afce83875f4ff9ce34897fb9c6e243aca64dabc926f5f257c293f112bfdcdb86c58ceef9205fcd33bba4a0df2990bda825cf9a86f14f7439ee8d1acf99c47fe0bc5f1df4cf73116f110d8b7b73ddf3de2cc9074d5aec62d077bc5f249a9267efb24d78b5044bff9183fff0ea1d25eeda6dd5e2c5ba700a1c5bde7a8353b342cdaee12edaa3fe832d8d4f43a5b14db99c82afb577102925c4db1a024a7d7d96cfd2f)
(pk 8 22 0xd36b51579476e2f862bca5f8c36da89785ef3e8dc539fcf894d3c71c4039a1b69cb9ae0e2bd2c290a2f38cbe4bc912b8e7cff3ba1484cdc9342f79077d6d0dbbbb68c40f0ea29d6178be3749cf094fb2fee6696462677fa3475f1edd790791a9d63103d4bcba4a2fe98dc97ef19d14fc59313c70ce97c4cfc967c6d7792f10353e63d7b4b3ac6a3da2d35e50f320dfe392fb90e516716cfbb2d))))
(br 185
(pk 9 32 0x2c83fb341e7e5d0e61fc63527f6e46eae41c273ac5f01b599725d3e4afb6ae7e57ba23cecf14a2f29df0645f927c14d9991c6ce2d82178eb4fbd05b8a7ea833f7d7ed93eef3d66ae71df3e834cbe60e2fa1d9ef70b69fe8b0273ea7716db3cc3d14c46f97d0e16cf53bbcdc3ad5675de1a77bdd060503d738cac1188dc13a29d6a2838be996d834f5f2870bbc8d3b9dbe4a7d3574e71f334dbc5699161d54cf4e713ef6d0f0ac3e4bca267e3305c419718a592c2f79b70270cb6df7828a768e39efd06b8c8565c3b1c9606b8dc4050e7ebbf3d45796dcb8c719f70b31a3579eb3ad8918bdc7654f2d336a1cef4bc4c48680c8ff163c180bed5f99fb60f92f7e9dfc75e215c72e80dbe3536a8d9aaca4ad5da58151104e597e8bf3ed604e46e08b282dbabf3e4c3db7e2a277c9c8d714f2afdc6cd1b8573b1138c9677fb90ed5c059c6a2ced81f858319d1b543d4171cc9b60d3f0e2191b413f1f2e2d54bce37a57b029cab26d4da93c692e7e379fff)
(br 190
(br 96
(pk 9 23 0x10e4f6e31a6ee7ae3e397cb4992fa616339c72f3a0fbd34b49d493dacd189ee9c97e4f69449160b9d7d1dd265a9460d9f65f13275fe42a72dda62fbeb496cb8868b524eb369ac623ac945bc65d7e908ce9ceb2db69c39253dfc8f9873e704838da7c3e2d48f24f67d1ae688723cb3a4da5b64a43a3512d2e234506a7ecdde3ba29f2b451ad97499c6ef61e35d8c61f245a3a41ef2107f96b7a0e8b24bfdde8d17c8cef41d2ee277e0ed85ee74e377a75a58ca68bde5cf8a3d2cd61437ba37da7f8cfb38d6b6ab9d769d6296ffef19e9c09f0471b7ba39269c1ce37d20f9a7da5751acd9ad341c7c925b7d87d460a499d12e5bf78b7f20d3ea4983be368dbb8ee2c5a0f2bcbbca77ca28c436ffe3d3a426328146b7711a7c2e4fdc1d3bc145a8786c5b2e356da48054bb35dd666d49231ac5e0f8b452496e5d58cc3c2c0af431931de8d4e9dcf)
(br 60
(pk 9 27 0xee225266b51b8844cebe4363e907fe3ca2ebf07e7d9a3ea8e48d35b0db885a3d95fdbf16f7c87358db266a20b7df27e553b8ad5aceb2d8c4afd38be23e49276a69a8d261c05ef4e8b6abfe194d5b195f209c2e34aa16936ddf591e6a0b49a28d4fcfb23c138d67e14afc6a9f16a588fc3657ff6794df512b63bbf26d53d86b1afacafc55c688f98e9a9d9afb253746d09cb27d17cafe5cfb85165c608e31365247ff4f92ed4e33f058d9b506f5704e69cae7d0d5b59a1f8261adbf21f7b1f76e1aef95f8be17becee259628a6ea7cfa6f7f26d65dff4606ea82ddc466b452576d6f9123b86bc6cf622532fd6dca73f5534c59f609cb2357ecf9fe956c36b64ce2c6ae3290772d9a8f888da23fec8d416f6e37c8ba2c1393ad3b9c72bbdffb70d9f59a6debf0f8fbd36f72b9a7be2342e768c832cb7db7922579e4b64484269ce4b2e88930f7195458fd15b66bee11bde91d0641d87b5b34419d3bf8f1adf41f1b710363e2c93235dc3699a71b477208f918ef461ac5cf)
(br 102
(pk 8 25 0x4478cf63de7be9955753d62dc11867e6cb04db0a0f8b33dec42d3e4fe0ce90bf583e6ae77fb13df4dc4d309c43f8cc3dac1f9f1b5f7ff3bd0aaa8860d1d3779f9de1f850b16e02d57fbde742bbbd74844b71a88fc2da69d21d665adec1ad92ae9eb7d66758de3dae110a8da8f20262773db558e493afa0fb6ee3d839a1667e1f8fa74cfa33ecbf11efed440a0bc7f9ec9f2599edb46f65883dbed6e1fae84be3cfb8b1d5515182fcef364b7ec45a3e7d52f03df6c13ec9df63466784e627465c1796b8b1330d2e3b9fa75a69333f04cea3f230cc3cfad32133968b479fe67ad490b757787939f8c1d186b61dec45a2cd4cf61578f6fb070f27b187273e8b536948d97747e2d5274bfd627bf924e8f20d7159)
(pk 8 27 0x57e1fa3c656d77b4b27f2c991607fbd699ee1cd317c7e16dab2fd5c4221b1deb50f7b15997483b195fb626d2bf7d51a773c20d1ecbd6e1f16e9da30064a65e44954fd0fee02e8d321f0df1b3d4ecd69a793e9288f7abac8b29d457e83f9e0bf9a0f97db2d6a7cf6d48a939d07d6dbfab8ee5b3f0c4ebf73e8dae6a50b68c2dceeaf3ca141f8572502b84efd22685588779d519f458f74282e756d08ee6aed7a6013b6b110b71e3fd5cc1df921b2b47e99f62677142913ef304c197553646d32167a9d510e316f5f67e550b670c5c4a53aff7db134cb6a3c47becfb7a6b2d6fed90e438fb4d4e6d65c67cb3043e529769726cf3d8f79fa0f3b29d34ccd5b14ef58d96d36ca7462afbee14a3164e85edd7ff235))))
(br 101
(pk 7 20 0x6d022ccb8c38721e0325fbcc4e4e5e4328731ceb5fa8a2df4b3b9df5f2f2b649a4bd0dfc8890cfc91e6d49d2e7d0ebf48f259279ee053396368fadf0280c82ca6a88828716553bffd24da416dcf97711979974c83314f75d0b3dcc37c8d9b70d9b50e41e22efea8f9cf97ea8aa8750e23453f)
(pk 9 29 0x9f9757cba6c55edbaaa2bbcee040f0bc827bb3b6e758467c9f46eef3ac2f63b6c98db5e4bc525de8efab89f523213eef63aaa3f67ba5d553e36bba8e2624cdbfaff552270e24db50e11b7fdc82674ff1857a89dff5b577fda7cfc4124cfc3f9f5599264f903247da11b837ff7b70475e4771b0cb4cafc916176a9acfae377a88e914049fc4b48337fbceb215ee5f3dc595a9f5cf9e53df6e77d3a6475e99bef719007df1cf710b74656dc322dd38878f4385bf9c33de6dcc4a7167d6aec7fb05b7bfa0d8b33a1d899f73263c51f7ec67c3a7e92e269658bfcb63bbf7bc3fe2512f852d9a5b0cfb997ab87f8e3be985f217be1c2fb7da7c6105f285a62c426e3cad5f58bf24fd17daba65c692a763d7c1cf3823fb0ca1cf4d68a843a71ffa4bbd3e027dbcabbb216c2bfd2e08ef710b96dec5f1b0beff18969f76e2d38c6c58597db4dae1c7196ffd4edb8bfb5111dba1e485b01597b8dcdaad9f1f)))))
(br 105
(br 180
(pk 9 28 0x5b065a7ab348e7efc809c46dbe718516abd9541533076b8742f0fe4de6dab8c3e368b213dc60eb749eddca695a9b10fd04041fbc86f418727af8f108df0479c1c2da286066dcd736f2b0727a1d446d6c6a85b0771ed442551bb8d0e7a674c9bc87c1db575c903307498db472cc113f648b44eb2094f8e6081598845c5b55b569bcd321f5b3cc49a1759b133968239062e609f87c3f512ddb9c602719f99d0760b5c3e360ee9b6bf61b826ec14aaa55276dfedc317a1c0725cfc17a782fc5ae4aa092e855a7ca0f07fc65a857a2d11c91b34ede4a9bff6ce1664cd7fb4521d3229bc6536f4e67713b1bb05cf4249eb16c94cb8c17ad808047e5b1b11e0afb29d650e2d718b8f4247c1b22a1049d692bb2e8ca0796a89bf06bc159fbcd4e03b6a048dd3c51cb2313c15633d338d9e331c2e6ede04267e4f650bc2feeb1a89fd9684f4b5b5aa1bb1d0457c13bdd82dbb8f70d0a5983982deda8468182844a099e4954fefd53b8d961770df25a09798dccfc424edcfc7ce2f72dcb6fb28dd0aaf86c8f70c9e672d608177)
(br 101
(pk 6 34 0x1be99db2136cabf23dc30b948ca1b9d77517102ea2ee9d02468487d26afaecad2e3f10fcb6993c6ac7578eed320a229365808fc2f4b8cafd211be483c4314fb049b946f20150ad)
(br 185
(pk 8 30 0x2e294afd8ac6fcf3f11f766ce22315a6e3c1e49eb1948d634f3badb645591f98e8d7a3acb282cb228b2ebf91b7c7bfa65b6d711cf2acf3e8d50e038242f279485ce3da8cf8e5cf5412ea9b90fee20bca1b0f2a3675b72553d6e3c8d096dcdc14bdb4266dc5f9e7b52e76d154d504955b013630d36c1a416df3c2098c17eae0f0b283c60b9638d6dcda67c705e3f4e58d4e1f85265630bd54cee3329af43735d498ef5fa418ade0d5f63f0d96532d7069e571ce94e296cb451fb3dee973181ea27a85d9418a78199c191b6dde604b78b6049ace83efe5553bac759d8a5e883f461a99cfe1f5185e52a707dbc13c63ac6a7f659b4a597a060542aab6fa75e2c51ae30793ad0a6f6252a7f1bfe4fa40e8caf830a684ab3e9a282a64f58e6d8bae71bc1d79)
(br 139
(pk 7 23 0x177de787488e329e8fc9542da492480a1cfe07d38f9baa3799461237b2d6c4b06cfc25ca9f4135488a1e89555a82e89956570fe8c090253c91d63a0111fd57b3a0fe9d1a093d513e85cfeafd0fb202f3a059c7ddf1b7fb29d6cfe7dfd10a0eb42768e5975ee0f26f3ad278ca349011e7635966d42bdc46cf6d8dbd771bf8148d5afd1d6850341)
(br 111
(pk 6 25 0x5ce08e75973ed40f0e9094bfce4b2f07e0cdab39ba6f6f8a33ae4f1bf41fcf12f47ee013ce0c81342b8f14b445eefd37b8c2436cb0bbecfe5b)
(pk 9 34 0x6d9b4f954459222673ee0ea7dab787fdaa22c474c9026f77996cad78f2c611c2ddae6a7fd3222eb109823bcc1a75abf2abda329c8bc79957920ef77106b5de6364508f7ade43d96d35e6147ae29533ec8178a556f1f86c6fb1bcd795121e8518ceb3d939d5553a54a775b8f2132ad8d2bb2c055f95765c41a45933e8f61674139c68c651bc7c46837bbcf3c83b2c7e7b2e2752a81af2afdc6aa22fb29c6dee97498276ddbe36dbf5465498bb4d44d30941b6a677994b0067421e045eb8f4aa349d42bddd681b6f5475e5e19d047c1f831071fbc8bcd52759f64a3df24c6f6dbe6ae983d9daa0217b7d0632a8c3ef720f791fb4de63d936d012f411d035188379972aa0e52f9418087cab1a972bf411fd38469f60f548e48ce6d87ceb012dd3b3d963f4baf24aef41e6f89d32b6db76faed04eda9b52ad358d9e4ebad0b5475fa19e750adb1d7f6523f0e8def4461f3ddfd790da5c078caa3cd0685d33ffd914b2b9cff441fef65e3dbd98452632b8c604c5ee749d7a42bac75fb9f609cf50669d3a14fe71f783a4a1))))))
(br 100
(br 185
(br 123
(pk 7 19 0x14ff63725e9c97fbe4ae1a642fc522f13f3592ee3fe45a30dd3a1f8be3541c2b89abf6975431bfd3c27fffb8afd2f15c37123c075185f2713d4ef7c137c1be974e838bed90fc126278fc629cde285e7fc6bf5bcfd6961bf17bd)
(pk 9 32 0x37bed0a0f9321be796395439b5bc99352e9f60937f5c35d5c9446b78ba555fb2c1b541abe9edb5dbf6f4e4b8af71bc64c9b746cbec86325f040bc402f9c52dc615519b4a7aa0f0371ecabb665a68541b7c940f57bac2a9b78da76cb7b3d946f87250fb8abdee07b2dc65f10f43a154e652bce331cdd8207b7bf5e80f71a29898e55377d8ada632abc8a5f626afc87bf5b234d1ad99de318d102373ebe2b65f2fb28be1b0685c8a0acd4cd525f8ceb10f37189ea8ae78382cdd69706cc9338992ff28742fd14dee8812f48daf274be57d18c4a743c3507b7bddc7cc38faa5d3d658cb15f87bcdee838130371b05b2353ac624f0281e041d6976f5cef30dc14e1e081e3d25f6cdbab2a4f25cfc1b32e237fd95964cd125fdcbad921eafc07fcff43a5cfb29879ea8a1cbb6312c1acb6f92b640582a3178aa0a97bc812177ecc9296dc69567908b387a17e07b65bd0a79fe55f9754435870fa8c7a042542fdbc5e37fb887e091a9997068123fb6f9a2b1954655d312eafcb3d4383c9bc62a2fc3de618bcb11215b7d93cfdca715e79b22fb2c653d51bdc6f97170d47c328c706292e8bf25f048b9699550685fc5ac7a971f85e99ef))
(br 101
(pk 8 28 0x627feafad38d506c1e40a5df910f55b432de4328655a83b8b352ad36b3fc374e0beb4c6215af2cff5797b06ff2f42fbdc0a2f0af43f2e183c23d0eb484d96a703cfcbcf1e43b8815c7b5cdaa7922d2bc14daa76f5121484d6d93d1fa9d25a65d36b2c0dadf9770dcd6af658142f43cc92a1b04e53b7bdda683669ad24ee37d523e5c8bf0aabe993861bf743824f3a1e5d32fe20a98c05bc9f20543bd38fd6a765a8a5fbc9e2d7137a64f47e462d22ad842fd66af2e3d17eca17a8817e446e2cb02494ab6edf556f66192fc4467a5b9f)
(pk 9 32 0x2bd2a3741aa8f9ff7dc29c69caf313b3511f8dcc4dbd0f2e3797cdedac7a12048a7dbef602f992729bb8f11bfcb3e3313f9228e8defad5e038283a1e4837f3cc891940f3fc1354627667e11bd2eb5c2f0fe89f66f8391e7e88c092a0785e87e236e7f25de428fddc3dd2c7f336325cdef72d88a1bf3fb323c5f6d5de7a5991809bf0bf6011fb8accf8fb1129721e236f49c3a6b0130c99f92e89659944d7ae9340c971adbff4a23b148ae1cf9f63138a77f94c9f86c42303be2a4fa3caa6f42a9dde47a5cd6e3493d0bc3ad7873e52a1d1f15e6f41336217fb4f80a066cab7ed3489965aedf096d0969e429be215b18e1d88e578793eeed0130e3e57825d8a485e7ed38b7de7f3b9fade4a96cbf1bdeb5c87993bd0edba0986dbe31f0cc76ba881e03975543e6f9316a89b596a71dabb47e5a87abcad079511faa8b78f2156cdacb0970e37ea75da8f1bc7e5b9f3ce9e16d1e1f53a4cef7aa2cb2ca28105f5a57c5e22155668878f3ba48eec3c61ed649bcbbcfb9f16a5e64fd1dd6bfdde9f16a99050861e8884df2bcabea28af443ad40632a88b53d4f1dd3e41c953b5c77a2df07d9)))
(pk 9 31 0xb492b5147c2e0fd78ced6bb5072ebf5ae0beed89914746d41872110d507ddd3e2325cb484469949f11692c93b183e072bfb22ce1d26994f77b356825fe92773ebf94baaf62b96ef6203aed12d5f49a1d14f628743c61fc4fb23c129f6d59a9243a22af496c8b73eb47c11f9925b2ee79de81155109cf896934382bcc95eff77a49dc3acf65b8b5638bb26e23ecaf55eaa23e7c4b49cc9332743b693e932dd6677f10ed8c6d4543be5548793a49ddc53259cf9bf1b4774f8f8856df6b21bf43b2c15d2ebb4bab1a6526e2dec129e71a5c657fa97b6554b27ea5d639fbb3f1deaf3d58c634b9fabed90bc4b5e4465d029ad019b5269f4520b8602e3823649e7702965f21570d76c157e55262dfb1099f347a4c9f4f265dcd6973d0247caffb13f642f6d2ec3ee1be532930380770d043f3d3cd2eb5561caf7fc56f)))))))
(br 102
(br 174
(br 165
(pk 9 31 0x5246c1720e94c23c778a7383f5544a493f9db2b423ab1c8699c9e2d7abb3573960ed9741d1a8b4ef46db14deaec93fb2ab68eefb5dbcdde725da20f9268df6bbbc9b65a861c770bb6f120d5b2ce588d217987814c7acd0aa75eb6b9fd82424f711b76d792912e746d59d667459176c81576c919a8c1cebb3fbec2f1baad964eb6af58e524354c4b9799e6da9abd18cc6e7f215a1badaa8cc2244d2465799f4561f9d2112bce9f582bb57c0f5594bcd66fb2ed38db8e834283ecbc493c5d14ceed9b61f51a8b92abd0115a36f2f8bb804509554f248cd35383f46626ec86bc58ee6753808ad25af3e799af4e2f8ef35d752bb68be63c5d23e1de736b8e4464e03f57247bd6dbfb21c3e562ea4eac3beb96e8379b4d8e47bbd5e8716b762b29b588eb82255175dcdd63b4cb484582c3e374b2573a43a99ae59dd9247cb549554e2f9c96b6525e66f6bbaf211af66f39d6d84795e98b15336aaf895671596096c883e3ce1cdec7cd68c39508573a664f8dd555ea3214f3f03ab23bc9b1203f05f2bbc93fb6396aac35638f9c5f6ce33868e5a744a53e7a7f6b)
(br 160
(pk 8 25 0xde6b3917cb16f62b873ea8e5b59a9bd8263cd5d033745be3c39366679de46e86a334e43c1334c774db7989c5c8a4871918a9c6b5e375b68a97393eb7b6246781c894ec79fbb3885776478cd890c8dd1771136232f62725dcae7d16ac4f9c35b327e45f2bba06589529bc4c7a73b65f29ca35bd60cc5f6f70f6fc5dc3b6887decfa82635590adcaaf457b90a5757dc4088d6670eb7eb317c87ded895eb23c770635ce43a6b3d82b94acc07a29a8fdf25f0c50b8e293750608ebc8c7dc352b109998e35199be7c64e68c6f2ecf7429f6f6e34d93f8939a311eb7489895e5626d32f0436d1aca786216edd444669fbb17db559b7b624daa3312b244cb3bd67d5bf91cbb0b57954cce5392c866deb7efe1dd48dda5ba57624dd518dd4fab)
(br 175
(br 95
(pk 8 21 0x114f330508b4dc046492fcee2bc96e95c652c93daba97a2d18af25d538b5aec168a4b9baedabac6de710582e2aec6e1d1faf24b196741f232bc6d71188dddd2eb1b57014eaaaf2526baca79d597f457b787d2e279f8d4b418d7c8eb7e8a57f12cc3e4f379dcb5d6a5949fce71ef255dffa3696eb8be5e4626e2b49c496349518de55c1a9d7177b2cb1d787eb1a16088568b5dcfa0786e9e6b93)
(br 105
(pk 8 22 0x1465651ca82f3afb0f8df76852be61e14d0bc23956f260c520327cb83ebb546bb103b188797b6f0e886286b3a40e5cdedf6f38df8e3538967f45642c4bb8e2afed5f69763b5d59589278ca2e7149bce18f6a710e57ac43fe77ebec1f57a15769d0251bb93a8497bc947ab95524d4925d9a87cdc6fd7274b22942aec7f1e5713d2adf3af75598f76c11b87c563f713cc8c6f1b8d62bf4af972158eb41f58c3ae2972d1693d11451af9911362ee7b83e8c97bc92743e13176afd512c3af718de6d95da970115a42bb95ffa7e9dcdd4e422b7f)
(pk 8 34 0x1fc071a4b2fd2ae3c2d79b4463c3dfe575291cdecd259952ec3c9e6b715f2bb69ce023ccdf2bb7b1a4d4d8af23fc0dee1a576622def07d778931c63c2ceaf5a475ce593b80b7b5e4465a6b6254bf5712ba07760fe3ed4e26fd90c777bfc28c5e6daa4ec4d58fe2340df4523e8f97c37dd96a1c5f2cb7b171adde6d0b91e2f835561d4e8effa4f11e0982711f62649ab9595e37b2fb6a2b559d424eabd79638d4d67731c42fd6f111af3e679b5795cd35c4acdede6d880b124535af2c49dd0f669cf4628d5ecb5a174921278346a377ea643a774e752f58d82a76d90f766d55af20f114fec5740c6b2abb6d5de938be5b9b5f72c6693ad7f45a843481159232386fb6a3fb)))
(pk 8 29 0x1bff49f9d6b8327e59c729f6c6f351dfbc7ebd311589f22538f9f62e3bb8c63463bf10d5746f3598e65f703e1d836253643cebb93b76567d639fdaeaf068af67e25dabf4c9b57be5195a6921ff31c6ec2fc61795fb6bc88c0687d36355e4635ce2b0bdd8a59f6294652fd5c5ed6bf471f55c4ee9b6ae332d275fd0833d1aaea9623302bf4ab2e63de621773eb8de76b93cfe1f63fb85917428adc67f2efccbb1f15eab7608e81a0c52c65950cbee05e77f5b67d1982f9215cd8cfa607e4c8b78625c7229eb1f71e32aad82762f77ebed76ab2bc26f34d956bd2e15ce9fe9c587f296246aee71f3a4ecf8bee29b37))))
(br 192
(br 165
(br 146
(pk 8 31 0x1e9d6da8ca7e5a624587404dad518a2241e9c5f2caec1fd31df345ae5366e85f3d0d8a8b4bafe3b1059680a9da6eecf171c998ee022d95a8455028b6096ef342a9c7e2fbe59a72ef19abcb589db05cf43e7f19b4d4e936396f3a3dab01f4dbb8740f42bcc85061b16d357a9ce526671faacd4145cfcacb6d55946a80d2fcb50b12932dd0acf17c162edec367f0fb354e4601e1f77a6c0882b8c58e7e02153f8cc2e059f)
(pk 9 26 0x2c87d9ef35a12604456cf1a44a6b979ad168dc29fd6602259e275724c59f367b6ae1f3f911d27368064f9822f6d5d6fc85b9e138b43e2dc48b0551a8abad185d8e335e5c8271ca6ddf0ad5c2dd62d79cfc3d1d63be48207abcb12cbaa17e0e957a85ad8721cce5cf9e3dff53bbd5e235d0747e7b3a1a4cf9d1cd782b277c8963f174db0ec137b5a35a921e44c1299321fff6c28ad754e82b8ab1c4b20a7cce1653b57339acfa3555a577ca8ce8dd9b545edb741b4c829f63a14b4854aed36de4c34b97f06a85ff51a436f342b046d0442d408ad12df22d9333574162e2d7a9f1270ace39371f2cd4582935542a0cda7aead34ea7d3cb570b33d182ce4eb8e0b1719e470fa6526c11d70bf28d74ea3907b589d16089f2bd0b746b4026f66bb70e2db4cd327cf5a6a3631f70c6e6e808b691e415c85b6521b3f77))
(br 175
(br 95
(pk 8 24 0x3124b8fe97a4e420a87c451f20caa445637bf9c222faed0475eff1aaeeaaf26b0e9b77ca4e3f7d687333cdf4abd5c18d7965fa17d734ddcd94b90568771f05ad7faed552a3340cfec49b83a1645408dce3316a3d23973c0c93c49e7770570468a2faa8dd7962616b6d5c66478d4c63788fb9cd2513f59e7c13ad98fe8dbc026930b296dd7903d56412d0b697bf8b720a55c6f30eb58b13f23c7f233eb3e1e4159f508ce3d86f7f0a9b8b772944a1e4e1becd827752f0b23c4623d6ba8f83a11a3d89a098cc95871fa5ce514b2db12ea591bd892cbaced51b46d37eaafac84043a4f23845552e7e5782279d261f3633a37aeddc77bb4f95a0bd3d7c7)
(br 105
(pk 8 23 0x7bca8f8bed9645aa771f5cdbc16f1bdae1f350aca764afb8d05d47e18c561710705b6f35a0f83c078ac3796ebe3a9de69169bf4c72d1771b6d6e0c78efdbb4045fa914eb126e6cbdd82ea4155a75fabb5087e99b787d22c77503c85b30e05e1c661f79bf4db7f8a2c6a5f55b23a6d96ebb46e63c3a59799b217ad7597364aa2f71a5ef23adfa91cb693a5482daaecb70b8114380923d5896bbdcf920e82172c8df561d2765ca71c1f7d24ef93fb7b20a1771bc4ac3d557d56231f94a5c5ab120ec5a3)
(pk 9 28 0x2ae780bc94d79e54259562bfa774d86efd79cb75da35992cc3f2e1bb3ea98fc6de421d18fb2933785e6c92d68b6f26582acbfd313f380aacd6a7ec8e774fd971b474b628f3acaaa790574b8091e379a84b79d55b26f668dc2f23d69166c3abc8b2d6d5d03a3f351b643a51bb9b56316a13ad8921ea85b0e66c1149a9ee8249b0554eef623320a1c5566213d899ec49878c467e740c43bbd9be64c3ada817fb12cfcf145db166c5ab5a741dbc9e728d6f18b1b040269903cb21d48e414d8ac5f489cb0ec4fe8488be11cd8a06ef1bad15a757ac05c6d5d660fb5af2fa34f511eb31a48546e33ba2bab04b3fd3f31c3bb1d8985ea4175ba97b05b23322d5148e82ab73c8a85273e8592d48e72baad80a93bb8c8f1a8aaac08b570bc6618ebec48757ae8cc78fc57ca8a569e6daab15b4cee7d1f2306767b6d7)))
(br 110
(pk 8 22 0x34d646688b6e1f027cf17d0a83a9d8ed69d1b9b10c958dd9a08ec731d36e32db6f897793afa3ae4415930658e3603c05a6f91f16aee38c77cd4dddb6a9306419c79d6dcda91778cc3e5b3e38d653a20e679e19ed52ba15b77786d08192d3b99e0f5d95b8f04e913e9645f51718dc3beccb72c8d4b4ee565d8a8d9a4195535d79144266659650a35368d33e5aef48a0e9b3eb4c5f578dff43bceb8d269f7ba15b74da0eef17cc7d30ef8f226b0e969080b1f5da6cac84e3d6a446ec736bcf9eded6212ef54e67af13b664117dde911599cfbfa23087134dcf8653589bf54615a22d5322fa4d0acf3d11bb82b3eb8d9a529b77b1311d11d21c321f455a428b16994644d661c6934c7cfa1b19bbdac33ac8ee9b1f3e85493cf0b6df3)
(pk 9 31 0x192c62f1fdee371a42f198d36f77b2c65e6a79d144daa3254a26a4b0d4b50bdbc0f05701771e79d1f8cc8f7abc932d63dd5ea7778c96e2f85d220235fd1ad74857ea9de6af8a0cbe4b2fd064cd23b631e1da6af03617aa0ce3a9cab0e6df9997c7817b9f5c8bfad32ab6e2fc1953d7b646fa2107f415cf290f1fb5f8e740f2bd9cb9c759f878ba9d8e7a1b9fd535dc6037630bcef1e8348b3cf4a5030cab505d23769460fec776f986ec72961bc5dc60aef701511aa4452c7ea73efe8370aee5ce370ccdaf2598ca1c827d0bceb05b297ea2b9d461d03cce63c52c13bccfe2e59edb0415cf4463f444fa58b2f33a6c32608d905892dd0aee4eb2f8ce3d300fea44ac33e76aa4546d363be518c03071ddaf36f324f5e52a75e41af56745ec165c57e8765c064838e2b418d233bb2cabc3ad76f68398e2e5de9edc336dd769b34eda9b50609c7ef37eb05c6973b90f4643fba15a6840bc3b6af34886cfa3accd68b357274df9ed32d1f))))
(br 198
(br 165
(br 161
(pk 8 26 0x11c9a9dc45f9276255bb413835e61d07c6aee11d2f29c1e0b8bc17e4e695f821f45d19d56c0dbf8093c3a2b3d3ac8539aa2328df4aa2f21648beaf79ad30527b60c6ee35bb155c9982b5a933603cf44683bcd56355da9db7de2d7b16da6cb1b0cc73186373a9ca7350282f38f51d0eeb42f6d817ce53d583edbb32e741d24a67f022db0cf8aacb5f2d5164fe1f710dfb6aae4ceaa359808680a75179d4032eae73ac9bd6b36c553575010a9fc2f716dbb8cdf28143a939d)
(pk 9 28 0x3e01d0556d71aa8c5854662fa6d9a6a416b9fca3395dc4471671aadceb5f0a815d3d321d55be57705de5827520b581741d76153769c208b447cd82079aebc6b5dedbfc65a9d8e09c66cd3f8be9b559dea9e7ff60baa226b5d8bc93de0741f7736aadb257b90bcc36d8dc5b050bf31ffd7966bbe14db3e5675593db23185ef37a03caf0ed194754479412881fb219b6789ec5c7a8ea75e2351f1a49ed70b51585dc30bc67b22c31714285e91c138f63f7ad05bb5dc4fe4f773932f6ccb7a65c2a45f28b16724f58eab12db4162f5e5ff3a60c9a7c722b1e76ae35b35596d5e0f65b9b4089e7cf6557744165874f3bb96fa8f9678e01ea26fc5f552eb3d96eaf8e5e2c14bf166060c30f63ec16d1860898e1a53d70e576852df5c2b8b76ea4453abf5c6c3a8bb63f32c6c3c772b65aa8f8c3f046e0d3ced772a47186b679c2de9ba0ae91dec0226a20fe6313d5da8929f9ce517cdd4e82b8ce8c9d77964e53cc1db3f))
(br 160
(br 164
(pk 7 25 0x2bd9a9e564cd9208e836796ff571cbb119b7397cf725e9f13ddc7bb94f9dcd78e12f17ce548eb9d3e7d59988f75bf31595f761b750aa9e3b8fcd50a44c77c7cd3af9a2859bd5e3206d3ce41a8a728ade69e576b325faf10be71ee4dc03c6f974f3d22691056bc4f1b7125f573654f2618acd68a0aeeb3633)
(pk 9 30 0x6c582aa6debdb6856f66bdda187832a8aeae44f6b8a8fbc4b3cbce509ee73c95589825f4f8648a386e69c179653a266ea450635fe8e5b600d2e8535ad0c67c4456ebc787e3bf8dad74aba9ba374f8bfc624dae194fdda661c8dcb75127a335bf318e331bf6f691418dd66f3bb648ff9a2b4d8392365976dfa474ae09d45790d8fe664fa5c479afd188df363919c524bd24b8f1bf1ddc9f25cf64b1d73a22db189c98eee5b06bcd6811c979291d36a2f371a4e7f1bc6d2b9369f336b0fb26bccf27d4e7739cd2f99ec13364959c5c67d0ca9d3675bcc58fe888b97f9505f4db7b8d0a5ba4e3f66b5d8e333975712d4937839363fe6a22328c4d77742a9c6bc731d3cfa358e57f03c7e4bedb8a473ea9dd5c8d7330d50ac76bb5859bcb64a93c5b6be3b91cb2714faefa6fc06b793e9733dadef9a48efa323fa559fbd9bda0f8c358fe5b6f60d6f7239a731dcaf3712dd23a0dd4327daf10b36c73937bb))
(br 175
(pk 9 32 0x3cd66f73b83eafe2e3d2a348ddfe19a282b9ad566078fc46af012d8d4af1f3b9bcd746712d6d9ddc69565eff7f33e9c2c87c47c649c7f46dccbfe54567bf96f1c798fb68cf552f32eb1a0e6b538f95e355a4159a0ebc8fb5735b8f53cbf19b9f3d62bd4ecf1f28f1316dcafa35b5719f133d66a720b7b39466af0191c518fbb946cd2b4e8f3ded620f9b835c60fc97e85bfa6907c3badc67460d4aed5dc60fcebf4d934e3f508aefe55b055e57c1c4677305686915378d5b7cf49dfea30d3249dc71fc1e026b532f5b2c8b92a7d15f774728dd4fc40f1ab6cd25b00987fc7db82e4728c2e5b03d26db6d2f217b6cef666b54f13afd4da5c5b3d5e6d498081e5a356d854d661a9cfe7d047b716be8c4662fbccb6dabbc04da9d1ba4b1c6a6f1fd71e78ab30f809624f6b946667f118d735e55bcd8982b59a313347c1f23198de95db8f0f315e54c26fe2c87fabbf1c2d59718acdaab6dd7658bfdae7f199bcb9c7e6cfd31cfc17b1d467c3c7ede0d4ba2982b40f2556e168b8d40f55c9c888f98eef4aeb9ae8a23ab5e3f4543e7f01dae1777b88d536d63782ad64ae38deee2bc556877a3ff15b8c66823e8be417987e4d1)
(br 110
(pk 8 23 0x7105e3877e7dd9ef3a49e48dc9d16667163add226d2442d91f733e755e371f196cf638c83fee1557a6e8cb33e94e15cdabdc6ef491ba759e3e0790c8745f1947c6f460fc936a75faafcbcbb63f1eb7e49589c46cc734c28362b0ce4bce363463bad9deff55c71e70fd1835c63482bbfd23bd9f89bcf2db8c667757b1dc4691bedc4e83203d2bbb9b407f18d38e2b06ddb4d2c42b6e98eb67d3fc08efb736251eae92e2b220ea36799947bd9259e5671d5cf76796859fa3f67f9d5e1b2c4d52238d18c54e2b67a5fb8dabac86eb602538b24b8a9efde85bb164b6441916cf6aeaf80e3819ed7dc3376ab2f72d8c488d78ce8c6a7b1169d27c2e48ef9b0b3715e35489eb8d2ffce1d49b1d5f2d8ccaff74e9f8f86b59710b6df3)
(pk 8 29 0xcf3a9b71274defe05f56295ec32a9f8d5b60795e05f562cb83633e3a0d0707b0fa6dc5b6ee1b8fea3cbcfae30d95a87de98f035e4459d7e87f3cb4eb65bcdb55da7536e33e96601bba89bcd6a952ce4707e143288924fc19ce8ee3f461fcde83a8d82853d658d675c791f968cc2e364eadcac7f3eb6c3ad70b8cfbb1f00c92dce2c340d560fd1b683741dd8af53b5748e37bb1f4dbdcb466173064edc4f6b9ae36e2dbb3d2a7d489687d36174959)))))
(br 186
(br 160
(br 185
(pk 8 21 0x674f9ad5e4d867140f22e58df3efd1ce38deee638ddd651e24dc18e573a15e6774ffb8ee722c9b911ca16bf1ce25ebd14eef33de7c139e809dbdb79b9c791bcd95e2c818dde69b41b7b37a2e790304f8e0d3386b85c6f0f72cd18ae742b091ee31bb1d36a2ab3b86c19fd9582de914f99c1b2d9cb8d2adbf2396699c7266e3610b1de0cdd1cc88be6bcd8de8af779d79dd6386e0b9b31dddc6364783403)
(pk 9 31 0x29d0a2f94a8b09e99d066f68472c3ce5971597a224bac9d6f708c59166c9cff2856ca45f293cfa1cdbf27ac15b7015b130f0b727733cca48fe94edd5b3f614a709d36da8e444e9df299abe2de5edec21b86f4ec33e4dbdab217eb4f76b05b678cc5715659539df6e81957227d6db90ab5b2ffc86c6c73cdb81cd6787a6cc2637ec2daa55c6da1b1ab16a140db542834fa8a5d0c8bf5e3b9ad22594f85f423786fa75b65a28cd5f6d87484db5a95713581ed772399761115bd222cb9c5f19a2a5cd607b2f659133753e43ee3bc282d76c192a9748d7e0885bb5b7c7254b734538df9e2d80372f742a45ca6130dd86374be6dd65c62afe4c2609e0983471738472d6da9c6cf394e4dbc8e385f2dc0c12d3ca1564b62b6aecf226196d413a9df49f27ccf8a4f6d5106b6d3267b91196a5f34819e1ec771a7c01cab7b2e74b8de4b57b1c46af827610c6b4f4427a6e57d386f3e7d6ef825533d3672db4bb780ab46fdc4a544f96b3319eee9b510b37abdc61dd0bb76b8b38e42d7887870f11b91c8471c7807979b7af98ec266bfc95f2a392f8de3997331ca155eb608f3f0888ad43b307))
(br 165
(pk 8 28 0x196210bd8eaf01f0b82a2aaf379ca5b2b4ceab5d9b4c1db1b5e8f6741393c462d05da61f1999f8a44b62d3b9a8596721558342f716b82f06ed8cd0a5565cd9f4f4c14169a45f29caf33a2c0be1507226c70bc83d7a6c07f783da73964563eb41a1a76c9335a7ad075b1ad4982da4f38918b4ee9ceb37c96c9e35d97980fab1dd26f435ed9edd8f5b2f306b7b717ca22729353906773c359073c223e7aa9ab5c67bbce8345f2790af2a26738918cf5e7cc982c96ff5d)
(br 175
(br 105
(pk 8 22 0xa783b6eded9122088fb8a74c78a41c3e9d36f0aaa0d00c6fbb6f67d2545db6352accc1f1deacf39eb0bb6cf333246ec556f6c19d8a550fd3e791417a703c3a971a9682f55f20bb1e4a8f86682f75ceb66392225c2f8f2a0dc5731cdf984df26dd65c5bd8acfa5b19d119787f1dc7a6454bb644b07903ca55f2789e77c7076a9576cc10b93dc466b509a7ae01ee34aabeb40a178820707eaac64f36aacf375a9c0d7eb7b6caa58e567485bb32e5c57cb3e70571a93d94a0ea712da9aab36f8c5af)
(pk 9 30 0x46c1033e39eab14c1d33ba9cb671bb1178ce8b695d2a936d165bcbb0788aef0f0b74e95255047c7ca938a072b5e5eb35d5eb456337eb4df41fff00ebb4ee47b3596c10963e8fad5d95f54e23a59a7a9d792adbd87526aa956cabc8c9557b68a74c17f3d2a2e79d5e82559a95e0f9102aded979d04c8f35aaa54b49e3c3d6703c720672b5d15961d552d714136f67d06af2c572781edb33d046a6e37982073b9af56930681e520f9b98f1453768cc5f10508da911d22de49d2157d530515ac01d8ede77555da3717c85c5794f1b4aab6462aa11b9ad1196951f104cc8f39e48fe85c34e5e19a15a6b559a73bceb1aad769d2ac4be5a94abe560c52bc349e16e79a956f257969c5ddb2a706918e5c70e5cf7eb4dc6db554a9675ede53b4d5fae3f447e3a96baf5bfcdc9119ad9c5b403))
(pk 8 33 0x4e8dcd602bbbbc2f7faf23e41595c71ba36dec33cf6f1bd8f3e35e6dfeb1b655e9d71a45fa17bbceebca7dc65c9f31dbc2ecf4f06cb233db09663b3dbcb6d37131ff466915e53e379b98ffe79c8f7c975e93cdef6c03275c6676bb898edadb2a9588c6af942b5b07d5ec76f16dae09dc6daa177b31e0e6f73657e9911372bceeded7ac6adb71a14de526d2ca6e5463f18df6e3943edee9c953b8b89b0baca13e9548432f30ba8956eccc956ddc60788db6357ca5b4db4d5e334299d11539f46ffa0b38eee6f912d32e0e1f4a93cdd6d9d6ee410ac5e7a15c886d14839569d561b1a7174a8272087e74a7f9477db8de4bc8b0a0b83c3a3bcb8ee84fa14aaea82711a55fa0d0e9993a6e7bad03a57361be77cc97af63e78b))))
(br 178
(br 165
(pk 8 29 0x357e242e7ae743a0c412b18ad21d9d3e42c63d9c6a59845a9a7a3f77388e8d51159bfc779d3fd36394d42713a8272bcedbb6a7d9241ad9d506ef7f9cb6e7f98c98e2b5275e05ceb57023ea4b369c4e9f96c2f028d25783c2de4fe42c3f0452704b2d0b4060ffbfaa97add27e22dc057e3aba9cf53a9949c393e9d1bf33cc7718a0f0a16889f4e4f39d5d9b867af1b88c5bf98474e1d3d1eaac9eb9e69b7fb5db2af0bcd6cf555d041f35a153d11a7ce27e0ba7659de719216373d6596f51e8b5adf43f715d24ce87ffe79baad8b4cf7a23179245ec09d5fe9d498e83aaf359a99eaf49ebb0f)
(pk 8 33 0x2577742a65637b8c42f03ceeb9f3c8a17363f5e4f4cea237d1dd937e61d2ef8cb53eef498ef3a67a260ba8f34cf92159bd25c6bcbcd04cd335c64d9a963d5d074ae455b659379e20fe65ed979abb08d189b7985e5b8ddd936650ce6ba35ce8521f89ef2eaa7acb5bf1a43695ebd4e6d6742969def21db5921764edfa9460d674f7e338ddabfabbd2a6f66be549ff11341b05117ca31a4cb4de92aa41669b9b71aab2ae71945ecb6ef6d5fe79d362f6f3552a91b6aa2bc9bc31ff15a17ec1296d5cdab3f342cd4d7b8b5723e544af1a74938a6de6cd012d8d52aa2bc9bdb275928267a55ab80b6a35023d1af2922c60c5208e9a6984546ee075b54dbfc2395f15e73a2be5495ef4f2bb4ea6db50eb573bfb862a3669bb9))
(br 172
(pk 8 23 0x1653a086743a349641d722cc8a2b6c58aa2ebe1c3bfbabcb408a4c1e455b72479131b9622ce78ca818ac13a4b6d2e16a472bbe22cedc39591dfb35e44d036db05065dce8271b90b3d3ce233de715aca9cd0d4d6296fd7093676d97565110d25944569ea7c464f176ee352dd0692a70efb70e4db5d9c9e5a4dd13e8eee44653a129ebc5846716bb656aef3f085979c53bdd153e37f3bae6b9be6cd7cd35f893a9e3b868ef220ba376af1b)
(pk 9 30 0x2bcb60793d8e723c974eebcca536e3f386aaf290a82a4ec441ce95dca7901e35cd209a034fa32aa9c5724160523ac87735d1905b57f8c4855e32bcd4ed5c6ae34d8c8a25b68716cadca759ae3910b2633493a591a59e2f905140507538c5222c8c49ee50629e6a064acdbccb776037e2a6a19a313bc68f609c8e644d954ed5c059bd46e9844b720a0d6360a454ecd5da4f09c93d85449734415c0f4182fdc8771491955fea0109c6a4eebda472929d1b05aba0ea76683ae768d4e91c13b6eec32e51bbbc7535610177b571b09f5e44db5493acbae2762cf419caf34d8653acbc6eef5885659db8ba39308b6934f53591c9a5c4c1774a33a0b57101911648a3c532da75130e59e0af229723cabe0d4bf7c85b5723c07a89f663bc6f9ef731cea6166f1b16606392b2ed25eeaf4d9653a32fa35a6cf3ca8ca4df986f44b5769bca79276247b65ee35796c85de9d610bd7)))))))
(br 174
(br 90
(br 164
(br 123
(pk 6 17 0x111cd435125887d821733568ad3af7490698342218cc5683e324919c7aa937e62b014b87d0acd4eaee29f2553fc26167)
(br 111
(pk 7 24 0x653b8c62c3a32b35828521e8a362c37ca4ccd771df2c034491f324de68198441a466f6a4c483dc80315e61d4210bf42920560a4d73a978cc7e43428bee379959ce0c390e9dd0e04c46d4c4f393c5c311928b38e765822fa97aad78e45f0ea066110bca61f226a5e15994eec48cc86e3c03e6cd1dcc42fd7e1)
(pk 9 33 0xe6578035e62831ccab72017725d55275e2e3b831af4abdc5f721d37e5d00a8b36cc40e8f9918efc7b4c514218bb83c962aaf74b86256874d8354c7287e937b85e874b8cc55df5815a6565301798c523790c5e69b17d0a5d514b8036fdc79bd87ef96a6d7d62590c90c9b1eca0b258e666010b97c730a931847cc43c0d1329bdcab1f9885706696952561f4c553b2ac5d2a512fd7a18a0e4c6893c322f86326239c1a8703c1e52e6c596278ba6dc7875ee278741a16976ca6dcda7c63b8833496508fc3e330c93cba9253520fce649a6ef841ee656d55ee4ba559b17d0a4379b4e2ae73b8645ec9e09dc73a12b152ee35e67462afbb0878238b4452ef74ab4b14b6995d52e77379cc25f6c88c763f38f69bb9553c13a5644e4839dc7857e7849e97431545e6c2545e76ec0a41e59c7c52eebc32e32ed362b00581d12fa9956f22bdb20208f114521e3b4aa6db50b9cc2f3167)))
(br 171
(pk 8 31 0x255cbdc16562f8cc53966d7093e86850ca117b04e163421d4bd1bcb8c16c26e7d13f17ccdabf93ec29e1ca14aed35e6331ded956ec9f1b865d8c4a84fc55cfaf329499cbeb02a1c0443db0eb070bb82c53174c52c2c10b27d3d792545ce5b6e32c9fe448a1a32cbe7f27ccc722b3fca93ff5a1c521a6da78e41442042edaa45a6bbfd0174e7d02abec127a5d364a2fbdc7661ed317b5177921ff787e34d0a2962fc9815b52e85e1d21112e5830268f20daa1fec82d3c21d8f6f084fc2cb6d88f357ce550b42dd925a7e6e34b871f8576590ea4dee976c8177b4d96db4394e36a55d8d23b3f30f9d362f815dc953745671283b7239da8bed342aeccf144a9e19218fddef3af)
(br 185
(pk 8 30 0x4f5e65c5f61aaa2cd199fd73bcc52d145f5e6224555abe95d852a7f6093cb2a5ee0a5dd4c62595e66c45917b8eca6c30667e2f95b8da6871446eee9b27cbe7f0171b38fed6538682985c27f162170bcd0bf23d85fa5ed32eaf2314ca5ca74db0a9a29b76cbc9fdc80bd48ecced6aa1fe2b97992f440aa705e130a29f93ebc9f29ce3cdc3e027d0bc27f0fb576cce1dcff6477cd4d8ad14d6e34b834e5cc4fbba9c62d36daf20d398fed7fa5171b05b672971cb58cdeefd48837bc53e117)
(br 169
(pk 6 16 0xf93c85e692e3df2a550e732d05d794f9b4a64f91315155aa85c1ab1909d8a5c9ea713e7f05b6c267)
(pk 9 28 0x3b969872c4f9f00d7cab2e2d5257cee3ba11dc5975a66d4bc395ff910f4bd78a61a614faf27f5102bbde61d1fa45365365b4c621fcb2a6971572c40a02ef5539b0b4c2e4f77288e605821d551dab3699c948589ed360aae5a10e45d45062fbccba52531498d782eaa1b562d0876d24a687abe294a1d557eb2db22dbc954346fd667baea7de6a2736b163af2d445063fc88dab94a8b0fef2299f1113fe1256bea858b961310fc86f317ddc3bed5b209c0f0b4e7844b292ab34bac11194cf87ff203c5956f248b964bccfe312b2bd224ffcb2dac77d37184b245dee0b2170a6c5f05874dad92eac6b3538b6f277920bc881ed38709177d3ae717b0ea8c93bbdd9a57b971b4d793fcb8f8620b7212e2e04863a16fe524a2199a7cab79189b3060b63cabae550d65a1ab3dce506fd04e331da5ca6d6872ae4442737ea6d230a95bb42fad15842bca5eed1c8b8ccfe56ae3d3e55d12be4443ee09d0a950bc1668852eaa9b539fd79d38a0fc0ae57ec61572c62d561c6969643fca017310fce42724a7172c79657f79576a9f011232d10daf0b8d152e9567)))))
(br 96
(br 125
(br 164
(pk 8 22 0x1b45a92a46fb9420537b77b336bceab29452d16095d89a8efb9179724727bce672d69605f8dfe39c1ff9247eb513c3d9eeb70c67cab43035167b9190a7ecde70220d2d938da4f63c394f1b67cec4fe1893672d4b93cd4d358738d631bf873387c6a7717369743a4bb589e846d438b24fc333576831893db12aa776c8ed65be46b3e0969ea43b627560eb1e0d0e5e52310948a47e2ac9962d4916cdac649d516a12ac52ab94c9b61c9ce2c2f655937722a91270fc30581eaf87cb37763c9246459f2b)
(pk 8 33 0x207f66d04e3371a15de25e4c3b566651725fbc1cee1b5c5ecef0f634bcd0318fd8acf62b28431bb1aeab3549aecda5d6238bd8beef37dadf24b84fb05dcec956c78345577498df9cbdc62e34dbbc0f4b929b41a430e53a15de9b6c9ad9c39aa6d214da4f6cbb4f05b090c902358e5d8ae3b45f49ddac261aa559aa8945ee328c45f4d8eeecc7d99f10a43853e729b63a49b8d64f93cdd76b083d9852b6423922b30acc88e5deb40b3582ce6cf0aac93338475da7dc69b17ddef730b8d3e461724a4cd6172517cb576e34d9653f2233a49b9265d7ba7d57e4ef970acb425c2ef49cef4bc2d6317deee3368dd329b03d2f0e4dc51f0864c239f4c93e6e16974d8d7241adb516c9f70e672dfd))
(br 165
(pk 9 32 0x21b5c0fc9b5d76a21dd26e1365974d2c04d79626696ce3d044933af928b0f57e4e869585d3593856777790ad16a5871461d3cd70d60f8727834953ae451934285e4272050f59ced0229d2790ef0f3574470062f20f65b1325be4d939216962d50ab5890861d28b64e6fc932d00f6b725d4ea1467aa5186896f9478864fb3558a28767278628545fbe512ca276bbb2c2f6caf2a74c8dc3abb4e9ad4fa2b7d8ed16ad2d66f38238d59d6fc6e1f6b91e77aaab6252721609cb68d64390a4b57aa72c4835264f4e96ed808f5544848c0e91811d2b644b1e7a36cb5c6e25c15a0fbd6daecba4f4ea90ac7719d8ea3631f07b07e8ce457d8dc3c4892a387592cd48afd4766da2cf9c9e1db823b8a6add90e57e09b76d5629ecd26cb31d1e5524bb9e80e7941b0eab292aed90e0478f1641d2bd70dace63d3c1df94e3dcaf33a0f926cc5b0e3324ef94b5d8242b929ebd5694ab29c7c022fbb1b6abcb93ca5a46159c93d4e4a845853aba7527511ab126fa7829df7abb2cb94d49d449e947bae239f)
(br 105
(pk 9 34 0x20c8743e8e4c43b3ed4a5abbde4a2967c360aed71bed76560b20f26b46bb60bced7047e3c173ba2bedc74e33e983e7757d76338d61daef3cd8a324be59c1ce0d53c386be645f3b2d5f0ea5ca411c3542d70fce851cd84b9369aed1dbdd4ec18779df70312e577911e463d33fe8dc81e382f4b966bc9dab2bc6e6c44ec38bb7cec556231c75ff60fbbb0423bb57621d9c49c38be38f4b30305cf50977ae4dde5282e24d5e2e6c5aedf3ba54b823b2ca4857955a78852663d24a46e4fdb148f68caf12bcd894bc91f6d93d68a5b6975d8dd1556c7097eebd3a6dc92d228f86b5f2c6bb4e8d6a9bebb2cb1e1aeb956851d91e0aea301cf2a4b05769655f0fb6cb48c2b5494e8c6bb1a968bb86596087c5b0f44d716fda2a5742aed470328cb4ee9e2ce8c9e2355a2abe4aa760b6d3abbbcb9)
(pk 8 29 0x3dd5e37492cbde48c476af4db4c6e4376af26b12dc307c766087fddb521644b2cb23ca5d68f61cef6716674537695463e44243ced107cdcc3ca3272775d56940ba1f71bf7642596b8973e7da74ec9f51a89278e5be7143d43a57b83c1a359ab6c43b3aabbc850af75183b6fa51967cf556db2d4f092c703dc697fd55626bcc3b7cd69383eb5c311b050c914ea2251a1484b4b2a5b656108ab662ea42aefd98b30bf461f0eef83e43dea447b34918b3176b2ca063ba8966ab5166b05acafaafd28a1350d4b3c325d8f0d43fae6b83ca3871b8233dc7c1fd768e71a4b28a2d526a451cbc3ad1688ef2550d55eef63b5dd8cda2b9c6e1d555e46377bf495eebb4f2ace89e1a6fedb9))))
(br 72
(br 105
(br 160
(pk 6 16 0xeef68d8e91658a58cb5e731fe6eec7a8528cdc3848bfdda6dddb90de377fc119f08cb7fa70e47ec2b1edf2a9c3db6231fe0684a343b6d8569462d7379)
(br 186
(pk 5 12 0x108acb5eed35d9bd8eaf42ab48b1ceeabe0393caf63dd87b274347a2bc21f)
(br 180
(pk 7 21 0x35708f239f67d847df5bf7ca37a447c488f8eebe0238b81c84c2e62acc1c2a3bf963d49c707d8f04c45c7d707d68c71f950feecc727aeef24e8c97608ec10cabc8466f95965a955bf7dc0c6f1b7f58e59d565abee04c63d562954ad849d1d399152a85065a61579bf5d7987)
(br 190
(pk 8 26 0xccf4861d5f5381e9339a5da667639c6a772d17b39b4e1c9df721f5cd34223db467f94bd511b868bf16a70dae193b80331e59eae0c99be4b44bfb36170d2e5ad76ae8f49cfc496fe14a8cd76f7db2ac515f87023b3be466d37181e63dbc932d610d249761da6e30069386a6945624324576f6dfa321f5721f8643ecbe49384dac15db6e4443b4e4b8ce52af34da9cd3426afbe207471582c49473a0d1850ebb6d0c21876faeceed3fd)
(pk 9 25 0xf3b744f47b6823abf1ab1ce566d5c3dbec6d6143625ca330356d429d2ecdcd5dcb4c3935af4909dbb6ae1ec66c4e157f5c5e6edf6a361348ce31d3d5f4ebe5f60dd75198f79d6fcf566ee872d88238fd76ab3ddf017d71add9b1617d9f7be912f5d1abf1553d1e07b03abedb13e1c66d5dbd9bddbf21cd26fc1a6ac61c3b8cde7a35598f846bc874ceaa478d479aac3c18c7deb18f9730c5f8871f8d77f86374c37190a5d79b1ec47aece6bcbe570f05770c1a0183e0f2acee5d379699c7e872ecd4cb07eb9aef3d30e4a34f3289f0322eb946ce3f1cdc6c16b9a989bb3e486ba7daeebcbb48a8d4e876fa558971f99773a27de43e4ebec3ebb5588c7e5dd790e16d0d43533e143bd2ab91ba792f3ad339585225de38ec80d6835df59a45b2e6cb37c0ee1a4e4eb2dc09a55b2df875bf1dd3a35d735fec61350b88d89391f08497e1a496a4ebcef87cfcdfc8e19)))))
(br 125
(pk 7 20 0xe536ef48bf584e4da378a499a91e99fb7c818a14dbbd8689f99c072c7b611a9a49f6de299b53c530d1df856a1534f16c8ef970cc7975b2552d6f25c8c17ab59a2884a65a7e0c61d843443a119155b4d44987064347e5a72562aad93d183f5302a9d0af34885c3fa30371cce519ab0bbcee4fbb)
(br 160
(pk 8 25 0xb56ae89826236bd3957c33148f3388ceeacc22bd2067ebcb0c398293052aa3c31fbf5663d99be474611bb9030cb5ea7395e6ecab31e4c8f60a5c340698fe757e288c8f2e7bb33acdfc63c0e2898aa8364e37a1f6c0898721eedbceea71b6ac3a2329f05799928c9306d16db05ac623b79dcb39331e0f1c9dd55b23f03ccebcaec469e10641d7c39267ebd643e589cf44f644d4db7e510da321f865160c9cf3df44487db13ef2f944f0798f3fad)
(br 118
(pk 1 0 0x6d)
(br 185
(pk 5 14 0x13ae6abcc994ed7b6407069827a356b0ff0bbe893cce77)
(pk 9 29 0x510db0ed737a5cfc234f056afb866eac6f39f86a77870280e422759d3c4b13dc84f6f7ca5c0743e084f67aa0feade46bb0d13398f006f3a15ee3b52ef95501dac1fb931eafd637b8ed82af9bc8e4c6bd1184d8ef9baafb12857bbf50642560570fbe6ea0d5e0ae2d5a59a8dcfe1901d5401bcec127ad146a261c3e7f8a07cb4fc4e85f0e8b0ef90fe2643f9c84c951d3b9ac87aa3db182b8b50fe65c3123bcec74ac39bf8940cdd6d25c2e21d91da07be5688e8b0414b36bd4b87479e89bcda1f0069d58c3abc83ece4cbba5cfcd66fd5289194415668f122ef4385ee33bb09088912d2eda87579556399e8a54b4469e0b8c5dec127eb89e074a1c2745143421cfc1f2743e174a6fbf966def38fffa376babf8a43c91b7860d2453ceebc9acaf27bf5e8d5e2ae89e45874881597b20fd183f23c3442399ab08437aa5d5199da607bcdc3610e8872b5a3b6cd101c46c1598b53ca21aee8b4ab0d6ab7d6360a8c3f2d23c7dde44708e5eb515915e7bd62560a2eb876a1e645a0fa243b0ae915874c7243862956a64d60df3229bcb4ee80e0df906a5a7e9735abf7c80e0511b049ce8f36aab4f64a31a928fd33c30c5f63327))))))
(br 84
(br 105
(pk 8 29 0x10f7eb6dfc52276e77f0deed2743c53de4c6d61c1ace63dda6f9f976ee2b36a1dbd4abe501d0e659fa1158fe74076c83556f30eb6deea737dc9dda6673b12ceed08e6daacdee618f5d99c56b5efea659a75760f6a96b7e34a47338df98f15866a6938d8c3aadae659fd7c10b8d2874ee7f7a9b01d271baa59f41a532adccdf72d32aeee88a4f96af0433abe1456df6d5a637dd9cc7c974e9bc436c4567d12f98a62fdc3069bf5605210aff5b7245253659dc7e0d57b1d56df362f3b8d77467b9e695b6b42acebba8df2a8bcdbe53b6e483fdf6e87f0649e3b4c93af1dc8466d34a9117526e621d461f48b1d5f23c7f26d90bdc301caaba49d106814eece720fadc20c91e348977db29b71834a6774fe3fb92ac38e56b6d7779)
(br 125
(pk 8 26 0x35c53e729b34b93ffa4fd1a9c1eca93425195922432714a9c504fc8d990c531e336bd7c298bb2291d1e75dd986e84b3530a7761d49becafa165b643eff544991508c6a2370bcee7eb7a90ebeb02b2f8629cc8d7427717b15874e5b25337a3c9f0f8c40e51ad187975fa1d58c636a69dc0f4ca9d260559c38854e1a2943a4c37215da50eaacfa0d0eda379a9cbb842d0dcba1d17b57cfc7d460543836499639c3de3cd46328dfa4ef77194c6e9b5a6f01d767f188fd9caa92423fdb)
(br 160
(pk 7 20 0x57c52b43a77395535d1917061c079f8b58f2ac7be728e1cd745090d0ab7e371666ce4ee6b2d1da4596fe4529d2f5e726bbb19a0a43a93f8b58f03c1ab1b64ba6d5de11450eafb2d27068fce629aef2455106a9d2702af27f01c7ece1ec9d98cb48a8886da7e775825d8fe287eb263cde17c6ddfab28d6cf8626fdb)
(br 118
(pk 4 13 0x3ed76348ad2466316133af2079e98f2d)
(br 165
(pk 8 27 0x274fcdb2634cf96a4e774c796652e1eb9dcb3af8b5fc7f5911f323ce3f49e7eac609f81f328c485825b3eab31e590df5d321fd7d4e774a3693f5607094072ca65829d55a4e7e7f0e8acee96a1af201cd763bf0f15723db59c63c143d9351aac933d57eafaec3ed5ced0ea64a4b499c127ea9af3a349aeb27f70e88fe1a1b545793f5d0ac6e314c87df6f3658cf5e0ff79740f5390aed3a6d8701e52d61f8d95a3be0ac7b52f301c1a7d51ac62d3f8dc0758dbd87d541ebcacd566d4eb9)
(pk 9 26 0x579ddc6039acab6f03ed78adabbc0aec73f15716a80ae7e071bf18315df2731c646f45d91af1786211d1b5abafa50fd968f033e79912ad0626b2112cbacb3f64c17de40f719cb134a255aef6cc39829d0f959547f465e5461a31d2bbceefd699fcacb5ea306dd8621beb5ce39746f8b61d29fd0884c1e3ee28471feccfb933cc316f6fa0c325d04e59719e8f8fe6f3d911bf4c1bb7974ef3a1dde96b4e649d11e84e5ae396bb79f87e511cc9b4c296d71589b053297552aae8272d41d78651b8c5c62f83231af068fc31d9029c80b4e179deecc1359eac66d69acd569d79aefbc6d49a74fe5607de8f67648426f028ccba62b7e17a5cee9d4996b2d568cc70f2ef358bea2ded25f69b04f66c16c98eef0ff9c9da32cd24acbbab1a4bb1945693ee0ca13ceb27ebf96cfa9084c8b0e92f5de373783eb4d6774b87b0f5f49c8f5d8b6f22139f11e075567))))))
(br 171
(pk 8 27 0x6f27c25cba79c9161d7699305fd271580e0d778d43a1bde9dd82446ec3736a967c0b823b054edf32579a8ed0693fde167cd0e4facea5a798e377f1295bdcbb3f8ddcb4c4f4ceda925ef224e1c4bc215f0ec27f0eabe03a4e6f06897459ca2dabfd7a1dcae76d9b2b9c657a0baecdda62c6db226d9635317e1baefcc31d3b790f1ccb8746d7eb38fc319a84f36b78743346251f8d5089342970e8fdfa672b29c6faf158fd5f0cb5db6350ec936ccf843b4590c9fe9db69b37a8c85220baeccf8e19db1614a25159fbb94e87bc8b)
(br 164
(pk 9 27 0x8705fb7f57521921730eaf2175114b93d57d5639ac7ed271ca95c587e845843985f94aed89b0975ee9e6fe7b4bf362076e53ed3ebb4bf611bf37efc8eb7ef743b6821c5fb67b4bf1bf48e10ac4d67749226333752ba4721bcce5c762487cb1af0a4e3974c3d8511a85e1d66b7e954bf07b5291cdf7a07bc2c4abe0c86bba398fd158f0df85c6a16fb8d726975d9741a49bd1b13f870dfcf87f890ef897ba1ce42c1bf162e3f5e4726a7a39c230c98098e6a4429f257c7295d698c22d3f7625e7cde355786ae579699e86ff0eae9e0b0fdce282ce628b9cfa4e3f21a2834eeb1e09e6fdcc18ddb1c85e67aa41a8acf618b623f190d8efa541ce432dc1edab8365fac83b9fb907629e71fcf946bc936b0fd1e1fd7c87774210b87524fb648f57ca4cb16a26b21d2f146a6d7a2ca1cdf87a02cb917ce1c877752391edf03c7ec48b5295a0d37c765a12ecf3d830dba59d5df5bcc6fc5242939a91eab068fd2fd9ece5894f87b0fd8f1cc2cf45d9f1f93e5bee357df720ff3dfd639e39835ed34f531f67e1cb2214b98a1651296c96a149418f4baee2456ef9142f4c8a7e2e9cdbe1d2fcdf63d892b)
(br 185
(pk 8 25 0x1edee5fcce3179e39ca5fc57b81e37e4a772e99dada62ed38fcfd7adb17d364522bd06aad4e316d8fd4c9b3b8d7fa28a9428fcee4f0bd311ce22a9d4d06c4c6fc4738c965ae7f189fae5f66a0b10f45a279a91fccf2ed9115bd2e730a29a71485a5d2d7af22282e9f1c5c7729f8f068968543ab2b6c5f35e11cf787aa40a3b26d3c6ecb4517953444a77d2725c967ebf8a56452038965f25e892f82638b89b97f713f08a6d667114fcd4f7d7073a7373d17c2e6d6d46a9b6f9f)
(br 192
(pk 9 32 0xa22c54945be1c861c2c11d0a290b7af77190e7ebc9e6ce1270e977d6c135a16bce56f2885b93ba9c87ef4f8858eef174a1fb1eaf84b0ecd69908df973908bd71ab6c421a85b933a7cb5b63f27d4deb0ef8e173d05d08be354f9b86e3b77b5cd6436ae5adb4aefe4392a7284875a3371b348f57da63f33b6d7ac6a7f3f4dd4e9f7787b148d4626d6398efeaf99cf53edb9135d0eda8fce4ac37429c7a16fbbc5f37ebcfe57e579fb1d1e29afb6c6a5b8c884931ad48662a64916f6c9b50b3f91f8e676d90e167e1fe2823929adb67205a1356cbf5de87df0d75c975ae61481d4a7b0ef35aa731eb33987caa4e687df770c6d67d6d56336abe1fd58e6644a5a8a4d45bae438fc6b5e7996b38b5fd0bf05ae90e1637e6d0beaf3f1ea50d5c884d6e65b2612abcb77d272185cd62bc49bfb64994cfe1)
(pk 8 26 0x77536129d22e44542f71598ee522b47f3ba8753a5f9b49e5f0fcb648a62bbc8d8f7886bcd5d0ef461e72d63957b78b664053794cf85a3b54a5d793587e2da66f25e89975f149bc44a5d45e87f39c169563c9cec242ef294f25c4b0bf44c7bbd276596a28ed01ca73e6bbea5096499bea79ec65494399ef08a6c22265f8eeb922d78347e61398b28b58e65d63b9b4c0b9ec1ce911985d255e771ce5f8346e167a7253524543c9c27909a4db216296a28a774170ea645af49358ca722119390e1ecc10b48a4abcee8ca72e3c9ad6fcf58f14a2ebeae4957b78db44ba9965a7b387b65820387463291da9149c3bb99f9245923e7438e3cd717fade29af0f42d0c43e73993e666f1eeb9ca458f147322eba8b5a5ab1bf)))))))))
(br 98
(br 204
(br 72
(pk 7 23 0xec9d4adf1cae36305b5a8947ac2c7c52e138fc9cdcc3eaab349975769d451f834de35388b67eca543bd4ba30c7b88fc9e7ab18323d60fd7c5a05034aa33e6549d9144c1b2aecb694e60d67a0351b5dcac22e2be7a3f378e588a56de088f715324f4705b5a1f05c4354595f6f77855dea5c05471f93c77552d660297551f93c2e93ef9c6069547e7)
(br 66
(pk 9 32 0x9390bbd0a4790c05e6726bda795bf949c0a0793b446f5d2dc6fa39fa5b9c26832da8e2c9e78a512dd8a304e95d62411a8fd47279ca9d6dbcc709c957f843e4df86fd486ff8a51290452d2babc581eb4aa74da5712ca9949db87aec1eb49c2f31a9b1590784568fd266f1b90a518a571a93c3295731452895c261652310ca55c4d88d5132bfcf15fd18b817b13714a1ccce94f47e5bc225834b9bf2b9efde35388b8dd76cf518f87a672937a5dc462a735b3515285c93fa7330f79850cf9951bb3c875c45f93e569bdaea2313d38c98f9c13d61982990799b767cf99f3663047ac5b37eb2975316208f6b3f6415bf57bf5e692db69ae2d72781818974f596a0d28970b34e46251987e56467ef1cc0c9e350bc88c34e84bd43ea39bd14b20b63c7772db55627f251d712b985c03be2cb7e44d7b57f463dcf12af3764f3b)
(br 60
(pk 8 22 0x4482bbbc3551164f7a87628e71635f801e9746d7512006c267ac8f8018570ec5658c8946399e905aeb2176da28f5d2f0b47d283f24094815d0895fc412815a49679742ee607954d4359338a9518f92d909629435d7c0b3d4635ea49a79bc1f3fd90b607a5d66449bc9e3f495302bb882cd2dea28760b4aafa5cefd41fe23502259500859cd326f171d765ca194a0b71594a87ca48bae6f57e3554bc7387a356b10d57107e49dcde38f5339bd3c85ebc00db1f6227477d4026169557e17378d44ab3223d0b533de8cd4d3f15aedd8cf949ce2a4931747)
(br 42
(pk 8 28 0x4ea1e2582e2987a5cee15696afc1a4f519cb6ca35a1582810e3a32bed2cec89a481ea774b199cd7c4bc928734b86ec2c694ee986afd46e2a9ab21f6b32b5b2c4b244cabc5019866b5069dd278b842af4aa475614980a652bbd2e3f4a9dcd893cb5b66f0b0fa8c2e7b826fa98448080f912023f4a951a4335f12529d9c404d89dc1a5a8657d4d7088975c2e0ba3c9fb211e4357edbf92d85e8e35)
(br 36
(pk 9 28 0xa305f4b0ffd8f28b34b1eb146b314094b89bceabb07adcd787702cd5d9bcdcfbfd4905aea1d0b711f4a3f0f5a8f0871f5a39107dc6541617750f9d8f29e9d6294a644bf2719724ef2a305bb9be741f2157b5ceeb4b4ca4d2720d4b7120e7e8a4f378773a941fcf38b0b346cb24c349cba6c59e311a87d6427b714a6f30c2c5c4a17bb09408c5de5d6699d246a711767aecde1677b9fe86b2d5545711d8130d9f220fca9a5d1ec8521df10103c3b5d4ca749e3f4a353d12894ebf3793d0f8d55f986b275cf1adf27a2d52db1fa2a746acf3baecace22b678e5c3221135b95186c22e6f0b51e09f2939154d1c1a58ba4a7b710b78b1ce15a0ba8964ee5022ca4a291fbe49cd47e2cd7e5211301834c306cad729e8b68eaf510b379473d594bf23895ff94a17599055f9872249f3c59a31f20e1e6e85c3281a752844f138a3d8e705716e4e775d41a0f5b0ce265798064456cf51a267195d7b)
(pk 9 28 0x610b18b87d265da549590b0b244e8c3e2135a5308f68c6a0d492b7e96d4b0252495df1177c42e353d27abf073fb7561495930b89e9deecbbd344a1744c4b21e99278ac09bcbbc387a96576373d6785c7d01a4546afdb635278fea5859afc7ac54b579ca496a28107f88ba5e54b0955e3ebb45b18dcb4ee4af9e6f215193c69388ca443d61f62e0579216da066c5e699611460456f34aeba5b7ea4b8903bb598383ee32a1de1f71af27aaadb6b968ac2fec6e92e2042e76014f5085a8d32696ee523d2506bbca5d7e4b1de44a0b2ee72d1696e204f2bf59c7a3081b1c90174ab35e6f9d298c78d5a5b88e206cceea031b2a2a652a5a4959b57488c6951a6be2bee3d47c6aa32242de2a44a80ca45c995330c2bb84461f9209756635d70d64c5153a06171a91277208b0b40be42d1e0d152c17e787949f9bcaad2d3f6442af4949ca4f2b648a25616696c3e721d3bb3ce3255ff51ab6dacdb054c8ea0505741cb63f3d578c623cac90f4adb011ea48f8ed69d65cf93ac0f452093db657fa805ea4e3557e17aa3d6f518945e086f2bd6a57e96486910b4a8ec9e61abf0bb3d4747))))))
(br 104
(pk 0 0 0x0)
(br 210
(br 78
(pk 8 32 0x9388b44ec4844972ed4bb4b7ade0b0237c987af2b582f647b44a5ae1d113c78a92935e48bfe3d9901fb293c4cc98394f76379262cc60b21f7059ee1d8ae4673d078538ebb378c69949a493c04cee62bdaf270a505f122a0ea63f5ae5d0bd240529dc7657b4cbe579499eb881e536127e084990b8a50bc59267a2b112ff799df0abf30e8e4910b9b899d7914bd15a4ca6773f18221639ea90b89e888b3ec5ed714cb903e2934a27ce75125dcde602b45795ef4868a9cd67703de62b66ae7397b8c5fe3f0e485c78e957cb35ccfb39ae76c8ff0b8bf59e91411ed1946413d35)
(br 66
(pk 9 35 0xa7d897633a4cb43eb7619caaa41162e66c4048630f5f88aa83be20abd817512149aaf10fa8ed671005094d6e4f33a48030b96c7ea387d769d63de4de004e4c88ea5ecb626f71ce29d75ed3a4ad7696416d87fec45a32d49dd484544b5cf0f05e73b6c3d841d869d5ba4525fe3b51c9e4363b5cb6dfb7e1b68daef40382db68370f12e82038fd755608b3a426b4ca4c420f2d0bc05eba9cdc45a7ac7c237a296b0ce29da22142e264190770fbc8738a0799d54d2e4c04c15ae3fe6d2aac66d18bfcbaea73614131e7f82f4e865eb4b712281c3e7548a784df4139876abea1db894f04298a63dad4aab4d2dc4323ba3b62946ca3edb51fc9a59a98f9cf460bbc9eb3c6a7dabf1f613c3d27025225289d2c1ed275b14dbf0099d4f65736225cbc4a168249b4b4227eb0db61bd4e95b6352d30f5c3b7ff10e63b257518fd94b09ca51c0c844c35bf6bb74023975e48a256c3e3b028d5552e93b6c0266e9054681c06610b25375b72231cedd4e557e5887d223579a0695d46323a92f44f49482db025d1a94908b0a4ef8212df951d4e1f18b5cce7a9293a5d034b2a24fe54c9e4aa893f2bf40cc79e1e9ce7a93b7cd95aea394b6c9e618b9bf)
(br 172
(pk 6 26 0x7af75a933387cbac103c157a6d4e9beaf3d160a5d1b9256bfd8e72e4f1ec530edb88101d0194986ab)
(br 60
(pk 8 30 0xa5ae530b6130bd35e4aa5917a9aeb42d8a3e3d9935e4c787f1f903d9d41f95891e59ec9e95035194e3d14bd2ff65798e70894db9cd38a39fb9dc6b3d5155b19f2944a0f28cee2feceac216078549e33bd6db69fe794ee4fd905bdcf5b6795044aa30a93c6a3ca82ab3a1e52759cf555ee4a15bbfd8ee13b6e44d76f96b13922d4919e89719ca2dff754b8eef4af35518fb8811f8e221ee2b552d32557141498fd2e9570891e59ec6a4f40d468442df93fe29bd260799c3e6d18f7a498a98f4be894e82942530fb8a498ff972804d274a972c570891e59ec9e3520a8d0380c16936b8cf15eee26b5751f98eb52e81b7c8f2cf6c314b7cee937fa0661a5476a323c962afc9f47)
(br 42
(pk 7 22 0x56497caadb101eaa3a293c7e7fb79ae4280c92937bd24cb9f20100a0a2915cde61d71f91e49ed8ce8d8808b71652e3cb657ddb6ac273c700a14a352e1f9e4931ec4c32225c52fc94aec625bbcc56afd9e4163c88947cf99520e8a5b214b9ca4323c889278fdbea6a3)
(br 178
(pk 5 15 0x57e051505797f9a59aa48e5ab40661b1cda5216a371)
(br 36
(pk 8 28 0xf526f552e2bdc634ca4a8e67390b2647adb2495a3d6f28ed92922b7cefca505c9c4103dd5267a6aafc66fd9dd8e927235819f27610647070f49cc31d80f1002d79d6c865be6ae08ed36d56c764eb64b4af7947e92eb1f33b077da5d283d727187c4fb31276ed6300904ee968fd0198f58cc3b879c606350d68d5fd104bbe72e204d89273516b98fd5fa0355886c3249eb096bab8a8fe4112b6ab5c3d634b8ac16fcbed2e96a39b503278d52757e95d4ff83d45f95d968b71c9e940263f36b7d39de62b49d5f8b5d545c408d8b1e0310ae1ffa2ec938c0c6aa355de4f975514ea5d032bf21fd94a4ee23b28d62714e76193c6ac720c8842212254e57b97e944c5034abca459a73495190c9eafd9e3595)
(br 24
(pk 7 27 0x37d221ca0c0d850a315dbfdc53ac75e4de2d7a5516a14eb899fc7bf938cc844d59c69c167a5a6b57501d04c86fb51c0263f39539dbf2697087e4449eba8fd2e8216a73ebd4b3e449faa8ad4e9f22cc2734171025bf47902dbd79359098f6fa8e35aa94ad53a5cd793399273ba80d4bd76af49a5c82d2cc34eb1cc7f523c8fee1e11203034a39d18c7a78564135)
(pk 9 35 0x11409f6e2afd471eb69746ea8adb716782b0262b7e4f69280da68064730daf0308248ec32da5ff1c52de432716b8c4c33b27863db4e34b8e51b878929ed6fd70f01c765d209abd7e57f8fbe7524e414ab1869683f7e3d8df4f61671ec4adaa3939e8cb9e8cf2a75c64ac1497162605a6a8ed76d969bc9f52c41b7e3f19c0e5280cc354d08204004f7c0e11f94bf4c363b5db109708c681bab7db65a92157a093eae9ec0a064f67b1ca4eeb4b57e80d46c791d4828ac127b37b6c9e7a3b1475f8f580e92c71f949dd51e06b7e6c42a80cc305f954aae6e33d0b78f6ea5a6a02b79d1a5d84ce9b3cf4c6dc725fb4e80e92db0aa4ee204d956fc6a6c4a4c391186a6ab0ac112c70b9d05de584a66b8895a2d43c9d6966b9685e17502626410b41df62b51c5d0284ff2e9b120a8e6766bab1c87a75ae31b8dfa92c2174e6bcc85ad97fa75b2b5ca6105aef48bfe315e614176fd56512981eff4935ca607d52d75c71bdff4e0b75991cd3aea047ac16ea7a5a78f6ce4263cebed47930890be2955fa8fe435c2dff9ea4570f36a8ed9526b7ff25893c8f281a595)))))))))
(br 216
(br 84
(br 137
(pk 5 17 0xd6921d4ca752607b883a45239d3b82b1a8e7a2d169437912c6a6296a3)
(pk 9 36 0x3aabe66df2157b863abd16910589d0ad47e1b78143a37b862f60bd016a59575452ba0201ea4929b043a6b7293bb2a71ad08f47b3ac151c6393149e98e42d6623d70d68eaab52ca493160f18e317dd7c0ebad82930296bd2bfa81e8986242e694cf63abc7c42166c46eb321aa86788ab4a1e8acb4b64ea2694696faace575884c4af1f29d111318d18898646939431cab249283a6ebd5621e3d691166b54b75387a5874b52b3c9d246485342f2b0583c84eef41bfdb98f54c72b903aa76085e826938aeadf0e685ca772098982aad70ff12a9dcb4a4e466fd49213d559246ee5398aca7454611c092ce2dc5a6b6a52bb2db052d5089b04ac52c3a9967b8663cced66be39333653809ac6676225eb9dc379a08f6ac4b443980b1cb695c867ab3a420fbb8f68e0f6a5b8855d5e8525f6daa54894d8e775ce01e1a8ef3006b546dbc21590b95069970c5602e34e752f2eac6a749bcc0f512c6e639d5985623967930f15da745ace42968f90407bd0adbf2221aec645d6cba8e601b863dab714e88633243749b78b46f2d52e22dea021920d79141eb5a8307403c74aa3ff))
(br 72
(pk 7 21 0x3308a04d916991f92eb77c164f157193878205b35d8dd248f60e1eaf3c3c9ecc7ac63fe2710b49968adb22aec102b0c5df0f1c19d71cab6610ca549ed722b96c89b1cc39d38d1d282c025a7a95563ea3)
(br 60
(pk 8 32 0x18f764f54b2eb5d294c4a70ebd7acba1fd4b29b2f38dd8d2d7d94e96c043e2f3f7c32d9eb3466374ea55ce349663e32966e1c91c3fb81b3c81b87224ec2fc19e237f867365ebb4e307493746567ba8d25b0fc0670f08ba0188b3cace1a9819207c335a50f9dcdef739678aeec58ca6736bf0e73b94e19c3751a85a44ee9337ec9bf2a534e71eb126e2520b5a6f4b4710a97bb14b31ec4c569e43ed72da758630f100c9200dc3713880894de2c01b6ec61bc018b9ce4c9afc4de35d907fa9bf4748a0818806e5a3)
(br 42
(pk 7 29 0x15b7c735e56321b94f0f4557f12930c0448fc47c89a5433f16baddf69cec155a8e21bec3295c73aad842a5326c524ceaf6129a8e199ccfc16449c34798f75df4aafc450576123d2aa3abdae943e9ce2255fb7c9b029948b1db66f3d12aa8b4137e8cdb352d)
(br 164
(pk 1 0 0x54b)
(br 188
(pk 6 18 0x4e712ec8854d8fef1cb53632b3ce45776844f1f5c81b1f042b9d366449ea53547e19fe3e5b)
(br 111
(pk 6 21 0x83c123c5ef7c138ad2e1b982858ef08817c3af4996daeafa8edabcd2a79248678838782e2f08a55c225b331fec25b63a51f)
(br 36
(pk 8 23 0x33cac16a280cce4f60a4df64db05a58115ee28e6f282ce132d9caaa4f57c148b2751d287ea393db6455c0a80ddd20c33c4fb3d7f839d4766af2bb1bb1d247c03e9352cee6b15d9b3d8ec103d4a387d82aab190a571a5bec701278d5b63999926f4e1bb895d5566751db6c767b596f08fd4566cf495e4ee6b2bdb087ef49e35e1b042c4f716085816bd55d4b6a387d4801b338b0d85474a4191)
(br 24
(pk 8 23 0x389c5c3a2ab51d869d10b96081edf51c6abb6795915c548d212905c46bc3d712ad891e23e1bdb54a191999c82df49e38159ff0ca555c43edb1ab9897710254bafb4b226529ce61a4eab63f5042946f2255e0394ca4bbc30c3a3b2af8d43eaa772887ea58b02d45555f27acdbe3f2f3b294e556cbca5d5c4ab5351d263d607f86736b95a555b04696f87e9e278151d22c73b8d5b6387f6f4e2a600a56db596f09c44a7337f093c6a03b89361eca52b8e72e0cebf0c6141f0cc790644b61f206df3baa3a455f0f883c4a42d5752dd435ef98f57daec754b3796d4d33e3d82b0fabda5a46a5b1c3d638d7b090a488604e3ebabb07e449e71d70cb1c0c9f807164f64f0129e1882b69463a0e096e7570d8620d1ccbd4c3775eae79)
(br 12
(pk 7 22 0x1b29b7d882853a5357c916c45541c23f112b753a6d5f59aa9bdff060b1eb31e5992586745bb0d2235ce7089fb6f8df471047dfa532b37cdf039c48957c899bec3208c8327fefdd9036fa8ec21f4b9e98f57ebc2b378675d296c3aaae7abea5b7c8584e1a260437a29054539d0cdf1f9129d51c9ea729ab0406a562618fc225dd5594dae95cdd35d0c9fc32da8e1f65edf75c7)
(br 0
(pk 7 29 0x1bc585e1d4ba7570f55f0db29300e080e4f29aa804df27751ccfc44de1e520f5d7d289705727b62694563f4894c9e2df1c8f54b3c3c6aafbba0163c023e01c73b4b1899bcf54733b5c9e2be187acee904e19129cec2932bd8fc6a63c3f01abf)
(pk 9 35 0xbbdf8305a7504df3f4b93dc786a96787b5c3efb57d5fb2f37c91c5b6c6ad70230d4895bac738f342a75797fa9d2642af94b1ce94642ec9e03c3dfd352b8d22a5a55b063f0cdd412da53864225fb65e70f0bdd8ed9df716787ccc61867a8a2c21f10b5dfe5d7b96cdefd4a9282b84573aecac6112a137bfd259f3d625752941b8d7a575c22b9daea3970fab1a4b61fe3a7b0f46f94a157c561339bd5f8d49fc36bba8dee256208fb3cfbc71a4b701849f0ce1b5b05475d8c39d5537bfc61f134cc301af841c23e70c618fa75477dd79c3d71b101c74a226b6195b858bfc39958562d08dd2a15b55db3d6fd5eab09407406194e723db4d2df864365eeb8e4f0fdc68e0ff8a6b2099c7e49d1c92dfc35d984a5d6bcc7a5df6b96e060a217c335abc7e52977dc4f0f57e4191156f5c52616c15e43d6c2995557dd49e3f339bcb6a670c787805717879080e16993d5c3c083ec30dd3a2278605ba93f6603265490194fda50587f3d39c1ed4b07f8b5d283f4b5539d2277358d25bc25da99143ac4c7e732093eac532ad4b5c829d6fe3830dd788560529d77c692db1d56931ebb3))))))))))))
(br 222
(br 172
(pk 5 25 0x12d03cde709948ac6bbeef19a57374e1c0d97a74693df1c3e731861fe2db4a96d9ea3)
(br 164
(pk 3 5 0x30b84ce3470f66b1c69)
(br 72
(pk 7 16 0xb4dcb68a12ae485b23e1aaef2e9bd25ccdf3f1b3f38e55804d3c5ac24f30c57ae0bc1307888a915793dc31fb95af3a24eb55f4b9c45f470dc0a50619eae1eaa9ce57b0a4d7dbff27cb6952ead8e94047e351f)
(br 84
(pk 9 32 0x1d4ea5a8409c6267af2280b68b514b7e237bff13388e8f089be54abae0ce381ea383af08a10cb353602f7bdd4e9d2a80643dc65d55b5c5b5e2d6f4c9dfc45a2f158b6492487aa8ea46caac8e9553b5c326737a64dae29377914c4b5cd28839d66c4040f6ca4dee20faea38823207c93ad16f8cc6ed353a6c8441bca50eb6c75f13b9cc562c37cda39706472aeb904f43ae236568b4e93a6f96c1d76c92bf1c436fbbd62492da3a51a5b784eb9e63841057148066ca5b1485ebe381ea962fa6dbed3610032d0cc93fc7485734ae20b4a24f75d2a8e58b7d70f77e12b1247abb7095fae55d328c530b99b5c74a0e74aa1952f3c712de13ba480815fcef7277cc56ef1bb2f67f53a998f849e21790abcb4de71621ad668b13702f91cf40923e106f6d17a883e56c4ca77c8521f7947296130b5bdd1e23d84ce8aab1d4ac707f3cdd91)
(pk 9 29 0x58df92a3a74dc93d4fdab0fd93be040bd9752ae0882f5630069d28d59ac7ea3866a5082a91ca282b649d71f65a28fda08c35bf0c0193c99ab51f1cfb2dcc1df559c3bb5474eabe0ca09f65a9b69eb96dd6bd2801ff63a51f6780b754a84b59ad91fe1f867ed2aacb78e2d92638f88789573dcc91c0b04e1b84c02018fcf42f208b4753a19f14a2df1c49968a585ec74b471a437c2d08813d1a9ca3f1f06b2d1fe260ef9bac30b7a256c2f68ae39d5872c8e1ec61b89046bae4476c57d0584cdbcfc22281f16827fad4d93d470c9caab4a0bb87ba8e6b619819e1a4d4451ff2dbcd84e130fb1ce61ad168b008bdd46d0155b9a56def8d470d44de1ba8bed258556ffa24e65d293ee5433bee26e8c3c3013375ab2f16fd4df41c2f4f29b7da558e755904ddaf678663754915cd94c26826d34e1321a885bcd848f64f2dd56b7e95d4765f8e0c87b6bc0fce2df865adc2fd13d5744daaf3862f7cc2022b41301f5c934722f108f682df191ad6d28b130efa8ed71a52b96c56a493d59ed880b0b70a0ec166bef8647b8f2588652bbee2953acf638320cefb1ce1f5271ea0f64191)))))
(br 228
(br 84
(br 66
(pk 8 26 0x274af8a9255412bfa9ccb57916d449caa63947662ff0327635fd8cf1d28f73c7294f084b84e4de8a513d4f1ef1d5652735eb248cef867b66f9b294da6c895e9272b8f6d8cacf69a9119b0b7dbb24b55e8267369a6ebaa45a5904728ca7466cf610ec338e61abf6d9dd6fa18433b35f134b34c3272728dd24ebbe753bdcd12889bcf3166973ad346f914a16bf42f626955f3b0668895b493c4d2dc5ccc7afcafdb29ac47a6f2d451d986afdb74718fa3)
(pk 9 31 0x16e2dcd37f5f65b10ae52dc219d38b76fe470ae74b119f0ead14dd3652d69a70d6ee53dde1124ce9629ecc575d05f5e0b7374032918af5aadf658b94cbea5cf294ab9e1681911be4bc3c71cb4609ba3fb9e74b3ad7e0cdcaa645e248a4755a74a64110a5b91ca61eb4e73f4b68a5a01b86588299079215d31ee477798266057cf636d98114e76cae115cea534acfd61d3386c33a6bdc8b955fb3d8e866393b5e70e44df48c939b3d5f96e2b518baa632db2bc928f2d0ab1c47a96dabf51d1c4f272927f47ab5145baf2bd878669fd9df8e94cbcccab57ae003729a42b3928944a88e1d192f5ee27403ea37a764c7283c6745d90f60ea6359bae1d5a53af13b9258ecf578f59cee6f12ff924ad56a3aa28feca6e61af3f6c70d28f4035a3d63d1c6b3ba65c329969bd473dc13b))
(br 72
(pk 7 25 0xeb130136b5d8251ab108fe8b6a5814e600d2b88d25b4e8aca61b5f6f396d2b049232a3a74696b8ac6659a98e756086531ff0dc5069456497351d3a5b3b7282f9e70cb42d82534eb2f2d8d2a3814e1efe3825e19b2b5563f65e3551d5fb6f7dc4a6c713fced71a4b78472b8adf9c6cd8eb9c05ae3496e79169ea8ae757ec1611a5a5bcf460642d440a17839ea7955a74b6c3)
(br 66
(pk 8 31 0xfd976d594864a65130b9b04a5fad2ca69e60eb31f604ab8394e4491d343bf7c7e76286d353c93df670e89375a5adc3bcbc17472d985045d2df8967ae1e90464b73a0330a08e6e9d8f0dd6aa779bec86cbd3a8264f23d905c7a8ed34b65be3a5011c76b14ae5b6faad97a75b6afdc5ae66186b55476169d2db2f4551d8e739aad5fb8b6c5d4640df6cf68ad9639cdd2d9ad82af98f1fb1d2a8e0f74490daf661009c063c7b02820bd8640f88709a530c5c7b4645afdb65241dc54db425cf72b56b6ca4b040f3ddf4f2430664bf7a596e2db94d2cecc72d01331ee2db02b7e4f29a032920aacc30cf5)
(br 60
(pk 7 25 0x9b3966bbcdd0b57a45a63767a493cb6d727431a3eaaadb0b9bf97b5d239465657a5fb27648b70328a8d5e82e524c6963e17102192cd0898e3d1ee38dd5f8d50473ff29610769606727d99b3d22174ae11f07df2495a8f861db8b5d6fc9e6eb2f54b1a5be259d1a96c019c34151c0671531cd3ae200cb6c337cb6c730d465347)
(br 24
(pk 8 23 0x3b158a96e55adf148ca28b53cabd705b0a0f0c52de941fb07099903e26bb1f2f149cd8e6fbec0b0456ea6fa5e1a7398f6db4b406e25baac69c3fe252bf7d8e80d57fa63bec2dbefd24bec09bf566f80e1370ecc201ad817c37159949cb4d35cad5695c6919866b64572de74729b73c29e1a4b3d8482ea349623563851263f7d2b1d3ca75d40c887a672d0c93f86336b803378fd39cb72d939ead4c83aad66410a6be54eb7ce2ce63ad2dcb6c338d1c6d07b003ea9da3)
(br 18
(pk 7 22 0x388fd28940329609824aa49ec767b52f1aa760359f0c038d901302b879c380c6a9141386709d18e3675f00a3ce248f0cb634e966fbefa853c3774c35f939d4c3077d5e00d66c7297bd51241d6e8f69cecf63f4f2c337eac4b47)
(br 6
(pk 6 27 0x407be4149a744a323494c52e3032d8df70d2b8b044b3a52ea5357ee551c6da30feacda61f0caf6b87b3da9cf8797526bcaa9dc3a3557c04b54701cdfc263c01a8d5faa58b1ebab4b99)
(br 165
(pk 6 21 0x56aa937d96a5639f6410219b1f04672d41d193dde4f0b19808b407043a09cfb934aeadb57ecbd46c7df0e617be6e85ea74f2c74eb0d567120986ab48a8c9ec7a396c69)
(br 175
(pk 7 18 0x4a00fec72cbb6c82047e12cd80bc38a058205496cb7c6beadb37bca6d8add4979c3b7e05d186625a4c762be194d683b0bb9789c4e50cf7d5fb1d665b750151b6c6b324e83502ea3968db7f653715bfbd6386b53c00cd2252dd7)
(pk 9 37 0xf47e1cf8617a4de69e46e5b5a37ceaac0f51cc1152cd5b6af6ca75bec13d25023f1ce2801bcc1ed69ddfb04a9edcbd46190501f10fb16ff117ec09ad246f991fb04b4375b51dc529c401f50e5eb464e9295bca1c7a75e3368d0a22d7e9a744a6e04e1c9713eccd9f3613746563d306296cd95aa39c34101d5f4a59a8fa9c3078959e3b0c87b3ba49e20afb71a1462a74b9862b0c8dd8e05387fe496b419c6a93cb600d82991b455e38b6f01cb4e1d1c9daf8fd28ca2cc0bf406411f986194ac757fd43effcdd37e0675a53eccc4a2e25495ce17195d889406ed1d6566198eb663d5b98667363e7c8e3a9d5afcc2e3760bbd3aff550df3216ea952430dcd68a32d4c947d582fd6f812b28fc4a35e4e9e620a502ab18d73b04cf77bfc94acee93bc547052f63f5032d05ffcebbefb51cb69417cf1071d56a3cbc4eeb98ee68a02fe9681ec17551ca3c883375399d4ee9d57d1bfd227525c728f7c0fd83f7592a3f1e3ce1a0e41c6481b95978c433af8d6019bcb6a60da91df3053cdfab6ba54eb2f245be3329b3d5fb95472da9))))))))))
(br 234
(br 84
(br 164
(pk 3 4 0x35edd6ab86bcb7ebf)
(br 66
(pk 7 26 0x1d4079d5081f3d652a2bb193054c630b0ddfede0ce68632895b727fe98b709875c530cfb8821992212ef13bd25867529be9d21864663e3596a8e8ab1b4c7ade770f55697fc8a257a079f7d547393baad0894f42ceeab5d9be74ed9e35d7e0bdb)
(br 190
(pk 8 30 0x114449ca698b5907a27fd50fb652621b7d2476d355cf6367fdcc7bde9d02db5c8e7a58f5c22102208b23c6ba382c08effaad9189ac05fa8ace19a4b7a5185c5e6bb432917e94c05e1139a97a4ad059cf3d7651be23d6c2d66ea844b3a6f392c43ecf01bd6124ba530ae750575afb38b86d32d82749c29448f52ddf5f10b09cbbda61f48abe54d4069ce5300cef1d94cc4493d3bb68ef492d69a5b3969a75291209ffc17be202bb5069d57edf8656e2debf28dc22b9c37fb6bb)
(pk 9 29 0x10d4d845b470c4a6de1f2aaf21eb0eabee1864f4e2996b512d6cbbd4737887572477f0fecc2f75b24ce83b4f59c3df0f96c9ff4adb083e2455b01399e8f60efb513ef865e674aa2c1682015db629c50493730c8ccb663cebde7647a51494dc46fd682e8edb4275348e6eb9e14e282756a3d992d639c5bc4052985f7362df75ce92112020aeb701c3e24893c2fd299096c1ecb77191caa6b0ad54de9d6487c93c252f5a15c537148e0ae3d616d5ab65ee1fb30de15d3a92321da4bfc322aeb30fb09e8b783bb52a1858f73c4f61ce044a98dd563799bfc0f14eec5dfed151cfd9d7da5291be3b0667556fb4a014151d087d846f90cd95472d290890119e08878a790cdd48aebb298ca591c2c1fcfcbccbc77ea6937c435b3787f4d3a99ebf126aa21e13935a512adbbd9e42758d217ae75dba960a7beff10e4c727629ac54eef71e4589b8773c8333a2957d3aa3b0f169a490f81019e19b8de01fda567c88331feef426096e118d6d2b6cde92cf1a522dd))))
(br 165
(pk 6 25 0x20f535968b4a77c39f0cfc83bd168890bdc68e7137e17b9d5d8b7ecdf478823e2c50a9ed74a61324c3d93add1aeac2ad07df368c5b50bd76a3bed4e9d65e0443e6ea5f3a57518d25b)
(br 72
(pk 8 26 0x19922fbe1ae70b87cdd1a5ae3b2daed1dce00cf4b439d18ba0ed91cce8e645821f1ba476db5dc524084a3e1941969ba3baf13cf123de3d9c26afdb66e8ed27f38cbcb600c66d3210dc5a505ac16da7b022e65f244be751ef8d6422c148bbd978ec3ed779b6d23a4e7b9e0f08b8aaa0cb49e8481b7ebcba736ba55185c69374b61f67c066b885ceaca29d55bfc563305ddd46726fbb28aaa4cb4dd24ead82bc9bcb6d753)
(br 66
(pk 8 35 0x38842a5155e3b21a4975fe6cd13edcc643bcbcb3911c4fc2e74b300d8e72dc04dd4a2bc65040ee06fb6fa5eacf1ed1876b6147422b177a06bb2a793b60a52d88afc45b4175a948b7d47d9de5e0f6d34dd4ae2537c4a76852402e2e4e65b332bc01ae751cdd4ae938e7144f4ebeb462de7802a33b910057e18ca5b3a2435f5afcfb40d76571e48f69a351983db1ce5295cdd57e5b171c2756db0585ca4b672425b8ed57ae6f8b6452b9cd01a494aad463e2551a74b6fd0c87ca5c44a674ea8c3f5eab37dd8b5076c8dfaed6fce196adfa446fd79819c4f4b72da21de5ec73accdd6babe5b53)
(br 60
(pk 8 25 0x3337abd25c46fa96936b8f664df5a4907b9d1f7666cadf6ba7b2672f13e8e479bac73a5750f96c6715ec6cd59b01cf43d61527a8d98eceb4659b59d414eb320b75356d8956810a33d6f8d5543ed72cc5fd927255fb6dc409bcb4a4a680c030e1a1379775e6d6b90724e33a944fa3b2f1a4dd4ae911a96c3ea34223987b4552d0a6b7fbdd547e8339a5714c82ff43e3dcf754899b46824f20b903af4a00c3f41406e23737e8ebb4ebfc4b2241e48ebf6df1f2cf3ca665a2d1b9)
(br 36
(pk 9 31 0xa2752d19cd677626afd54e4fd8a255ad76dfd81711c85c060063370c6a2b49d9369acde3557c32916dabf07c5d39c0fb340640f8896754705d19beb66c16387be9403d664df10a4ceeb324f46db7102753489508a5712c0d01b5ce233c78da519c8b5282de56c877d43e7500c8440a0371329031b5663557fc31c81752bfa3386e2b4a964a48fbe6545709ec0895c43ee1d9a8d0361305b4a777527b5c091eaf82f8a64dedb1aa8e3f3ad7e759ce755b9b6e4b43d944257a356c8ff8600c4bc02e403c4fb795d44b068251ab10825811a8410257b8a31874f28ffecdf925a57c2e80cc7a4e25a97b21f713beadcc1d8e68ce605c44b3a518b9f72228fece46600c32ea2b41eaa64de25ff05ceffa1f129bdd9be196b804c55dc5667952730980307b55b3d5f87c44a9)
(br 24
(pk 8 24 0x568465578fb42912740bfcdf40ebc3294ea739245398f9d7888283d5de7a6b2da14887dae95a6313a2eb5e92a382eae6c4b9eaac9e95d4041656b3990585673b3cf1c274607d5f02e2b442e22243ea46f0765afb4a5ba148a8e1bad83dae77f87cef189d6ff07b5996e95d221faf38ce9fe6f9251356d7679d68db6e4ff0166a75be2b379dce6337ea8d9e17761acb7865d07736df19a4cb689bf7957dae5b53)
(br 12
(pk 8 26 0x20fc7642ce1fdb05471a42e5b087c539cb71f3a87c691cd0539d5f80652c73a8c3bc8f9ea357e6751fec7eea52196db89bc33925628c0abf930cc22473a5f660394a8d5f8281796bf60a8ecb18db2b8f6054995ec2ab8791e038fca4598100c7325e1a7b10651c897d98f4e7006152d93c8b5f4aeacf51c062901d5f30983dbaabf016b96c3e63c01ad0b42d28ca25f3488ec52e692172da8ecbdd546afc561fdf0a6a5d58a5c506cd1585666172ad187c6f76389760355a89e863365b530de52731bffcd65a9526a37528c0abf99)
(pk 8 28 0xa3aa9918cf2bbdfe553b8b3f59c019cb040b2b5a159ddeb6c00dbfd481eb88ae64ca4716d96095fc32d7532f36ef9d946a96d31bb7c6aef4ec886b735169b5d3a99393d79bfd5e5a3e14a1146bc84baf524af210ea757928b3ac60551f89ace1c99c60c6ff0f0408e056bd52788198f418cd0fa851af217553a75b4073f403296cabe378baf29355418b0adc506992c644753fd9c2e2b552c463659ba00e6df6936082e2c787f140dae57a09ac20bca3cb3692836087de966d7053acc810c1e1b649f018098f1123f57daeb5284327ac6835e4f556a7838a49ee38270e64e180659e5e57dd833ae5b53296fa7382b94c9ec7e9136839c80d3cdd4ae5b8a2607562561337c5c4a8f1287b12eb8d78663cb61f1e96b5dd58e702afd46c79)))))))))
(br 84
(br 258
(br 122
(pk 4 11 0x559ec9aeca4d6777fbbdb65aa3)
(pk 9 34 0x1be5b279333936815d6e91d8456214310b05369515becdd2d8cd3c9d9820419e5f8e946e83fc64a6afb0d130621e85de07baf012edb29be52cc7911177115bd345b0a587b41df6c263ca66ea198aeda57a085b0ae0f5a9b15d6e94fd31dfe6c8f7ed828475a98cf84df920575a255e94add2966535bf77b0bc7b30996b1f15db797983c7ce29b0ba98fab02dfec293553d608c6ef10f1bf5a48fc357d2aaef58ead90cfd866297f9b59cdb631a4cde190e6945931ef2f51fb2d058cce6cf61064c693b344f9c3bf9db6b3073b2f6d03b4af4b587860ce9a2da912c8e7d96dba79f10e30765b86d9614a194304a5b1df9d259f5f639b654094efcd84db44b1e445b5307629aede67daeec6941ce15cc2629eca44d9951e736fd90c1edb2959e4a4e19c7b095d92dbcc8f21a53747acfb54d1a7b242929e4dadaa55e6d95c432b70b4323b3aa094858b526ff8a94df821874b5b63d581963b4d24ef3b3ce826d4f24f695c566d34e32381dfdb1ebf2a2bd2c8976a704c3320e003fb41cb5084323e14a7d90c3d801eca5522413535eb5cecf2daecad62198ec9355539e6f525de515a65eb14a48ea4a3c47de165efd5d96d9e4257ae499741ecdd18deeafe8c69))
(br 252
(pk 9 31 0x39b6c37c53380a6506ef00624f0c9344630e80bd1eff837fc36b49926a8a42fdc8ae19e85e099ed82fb3655a5136b4d49399494d8ae91d2a29a196fae2d5df11c37a4231779ad27473fccbf1d2291cb71f1c5253aef4132df2f51d8ae7dadfa6d062163a0e09d24672a91778ed621059602c5754dd70ce4769b5f4a198663b4ea94d5eb21a09833becf29b15da6acd56a32dcd97cfd4692d923807d504da691e32d7713650a833a5976c781130c6f787b86941679b2f7798ffe4292cfa24199d1293dc13173806041ce7337e3c3edf9f6da5355858832666d5eb073adfae7489bf6e832866b8a7ce43199b2b3d6fcb736ad81eb1bf7790a4d296a44874751865ee232d34d95ee09d22944ab139b3c66a32dc865b778f8d33c81677a0ca48f6b9046470c5bbd4408aad6fc86f8455f413c757a5127ce41ea12a173299f6b7518d25b0f610da6808cc8f006fb14b04ed7639ba95b637e91c692de1)
(br 30
(pk 7 22 0x16e1842badf894a54f38674d021df4391ce652f7e1806f59be1f6b53ce194ebec8ae41512f75eb713b3752aeca12cf5983a6bdc1cebd60ebbe3b51f38ad2e5e9d5daac3e66365a3abf3896e1df9df60e728969a32abd72d884cda696d76437d9ba1f34ebd3a513c452e2ea6eadcffab24f0c5b958320ae9202f74294e203220fe79aea73c8d2a3)
(br 118
(pk 1 0 0x33)
(br 264
(pk 9 36 0x3ecfb23cf576f3e5e9112999cadf9b2b4d06e9295713eebd4e4279fba501778e323f507dcb3c279194a07a88bb197985abf31ef8454a69c9b7ce1bfe1b15d2a1f3653b1f685cd62b9c8f695538cacbdb272732d23c950c8fabf7500302c148b3ef59c31e865fe52b15db4d77b887ccc69bc371b7f448762195198ca9cde47bf52393d6bbe1b34e5a694191f4883324c79d5ce71af5bf67b4d0f63ae3bbd3afd2171e59eeb519873b08217f9ccde5ad34957a74652b3cd94a24cd85ba53011ef86328f6171e52a7be3a7522c57394aafc19e26ca0e71bf4d32f7d8fc133eeacf7a31b4c752957e9cc85440f518b1af83d9f7c33bad34d94c7b7e2554d57ee21929adc0037aaf8ec3eef4a2572afd868e058a13657d8872f51d29d9ca22d3458e15bf1a5b8aec044ef1b7e54d58864d95a69ba955b9c6441953308fb3d46afcac4522bd4a41393999c1941a6c4bf6012b1994c587cfb31779c3798aca600c37f3cad0fbc76790a578665e763ad4c3e9e43d8970914b78eb867b7af737bfc6272a217b13779b55652b169a05ec12d18c0f0a8f4b4ced36119b1337a73af5fd8745aa556a3ac43cc2ba55b9772ad358ea3073f0c82647b2dd46c5755adfb4d59f557e6eef87669)
(br 111
(pk 7 20 0x2beaa10f1f60b88ef9f65c55544f46260e9a8443dc75c5370dd4c3c2a7aa339c17887d5a5e7db041442b616d4baa8877c7bc398fbabbdbe15553d6bb87262dd8e922b6baf27a050a877cd283eea019d68c3d1747)
(br 122
(pk 6 21 0x23a754ec103d89b4b456f02914c5794aef616c90bfcee4f2e1b2c1ec55c3d61557cdf2672a3)
(br 121
(pk 7 23 0x1262ae6d5153b7a75042acb0ebabfcd6c4c15fd8d617f5021eb2bf0b6b85e6f15dd89527b220bba58f89444a2c2f15c505b9976e2a63aa502e4bffceafc3abca8b89c708dee65da9d534ba3)
(br 66
(pk 9 29 0x162c771198302eb7f895ac33ef6120af58df54d7ebec647694eec397925ce890edc74b12f5a869607ec7d5f84b8ec3ae19e9a70db28d352b8b09b2aac82c76fc8893c70f1dabe5263daec755a98b122b133d54d69607885cd322ae7d9db893b6fc196fb3d254a69dc76c79137d4c39c537a0ca9c44ac521639b28a9b9794c957336ac5de1bddd41611b2bbcecc71df56b9874dc570196fc5399bdf620e96c2c70fb5ccbead2a18378a628ca5065cd562c50522c2df29b75463d1d4eca615c63559491e6fb7b4d57e3ef7e54fbc70edba254122ebb15c29379ada680bbd848296bea30f8656e36dd94086942d3a6ca7675c7065863312a09bcdaab12a95eb57e10fdcaac4712dcd9506955898986549f66663d5636a09678aecfcbc45e36fc4138c5d722243d34147ee29ac8a32942d79493ed046643679cdde3e18f512e3ca55bf62baad7acda4169a912ddba10add4d473c8454aeb7f9ebbcaffaa0998e827312b967b089644a62543082b1218cc76736780865847d5625553584a6afc86e193d7c432b716e9e74d2bd3cbed56e183c90411c3ec2d35c75cef41320b75461ec626e32750a53fc7ce466373994d9ea35b)
(pk 7 31 0x30800c295b9b504c569b58c50fba866198c954a686926f639c37ad6478de15d12314977eb92642b62898bf670c3f563593bc39908960ef832bc88923daec70eb65327a45a21f3796dbe823d0fe11478605288aaa91089fd29cf2a214d7a944a6672afc1ec0f0e9c342d965815790112d4e37aad82afc1ed46be453d9338f5613b8b13cbed0aece1a987d9ec2e6a3))))))))))
(br 72
(pk 8 27 0xb30a616a249aec2c7b45f61939945682e8fbe08f75e6cbbe6fb0a47914b8ab9cd3a1529a782d848aa6735eb7dd5873b7ec572991ed853abb7de39bbc302bcecbc33bc224351d766b368ac2fc43e27eb96d29c3157e1bec66eb50cabf0efce3513c0b1c56d7819bfc3617db1d55140aa96afcfb33818d405af239c317067037da479e43e598fb54d6bda791593d812ea8eabcbcfb0100c1ce0151dba59ad8f54c69a24ab0af608ca452aec04dacbde672c2715312d4b15c0cb61f51c690f6a3)
(br 60
(br 240
(pk 7 29 0x66764791ec565b8e3b7eae73ef5da62b16285259e5da991ef869d41335f2f0ba441e703fb49e1a7967a1476b7e826534e85dc45fab9c138ad2285e1b4d255ecf1d94c6552e473ee541ce30dba0c8fa572da8c3dc75ce79c7c41d7492e77bd1b3d220e735e570b9ba91c764f62b024f51c69)
(br 246
(pk 7 31 0x19b5cb493932b453afb973e5e1f003912f5c0d04d625d48e20a50cea5841f3ebfd903e21ce8c3ef39d8129839cf38adba40e032066edbf4a944a069276251ceeb5365529a47b5da9d4135bf1d9ba374f456f3a4ca46a5abb4aeb94c1ce95d47c307d6ca24dd6186f387e74a852fddde85495bf3bd1ec43979ba95769c6759e9138676530065b0fa8c64b34f1a4e347)
(pk 9 36 0x57fda9dfe9b49a0e4f1f8ca4adf91ec25ae26d6bdc8e8266ca03f6d339bcd7f621d949612d3ce4136827af1b586e236a9bad4d942efdbbd1ef8617041c71bf983cbbd86ec47b0ec64b4e524a6c21748a575ec23f64c359a54ac92dd588551fc1c448ccce5abb42f44acd23b08ac2118a4105749339bc0134c9fa4c1d165a51ce5d9e534b53e7616cd128382fdd24513327e1fc98c35a9ce8ae7da73f5a8762df71fa4b75226f9126f8b1a25b2861eca3c0fd15c537ac2ef49a73ac43a4f69523d22da1f9bcb5ee17b7e2d57a7b8f0e067d9bb3a40c8292172d6123f2f1f60b6f4941ce54e9b02bbd2e6b54b15b0a094bcecbc9e932dd72037123da65f66ea44d6cbc56526fe12091ec7a386b55cbc8f00d296c3ea3033f53d128b28f2f7154d37dbab7ed71df9ccda965b1ecc814939ab1ce9b611be5b4a15f92fdf9d8fd48a7aa3cbcea6acf1d9ba6fcae20eb839d23adf8d3af6db279693d9979581)))
(br 36
(pk 8 43 0x3ab5a616aa671128a371f8f8eca55f2e85cd3bb6bdb8f2bd6c5716fa691e02334a864f38d969a3383b0d660cdd884ad86060fa0887ae20ce844d1f88b72180654d4ae6e8d25b63b7d46ab0ce2caf1bcacd61fc53d5d9f625b64f39ec500a79267ebb1cf0ef8b10b05f14c4e8904b37320784878e44483ffad0ab9ea296aed207f6826bd66967ea2482022b6ea51794c81e6f3ddf0a56e11a93f041635651414a95e7461acd564eacdf78e4f2d4ae35d722f10b514f563461b459acb5c68e35904ce4f10b9a4c83ad3645844c8e293d27bfc778259905764f2dd9e1ec4b3a2b51d5f8d54633c3)
(br 24
(br 164
(pk 3 3 0x7579dbe3d6d)
(br 252
(pk 7 27 0x6b558f9c9e224ab91d44915b786a3a792cf1d3a416157cdf0224f1cbc29dffb1075cdf0129baa55f6e276162ffe1b745bf2c77d3aa3b0a4765efb715b9978f882b6941e5338fd258e0b834ca4d2b881416b4454aa786c222b0c78456bec2c7e4fe190524ba914ac277597ba8d65bc4da30786fb3b81ebb338593c82aa3f48b0b6dd58ecbf7d57e71a5472db5e0635)
(br 264
(pk 8 35 0x1c4239e89f3a739048582bd6bb57bdcde92ff59963e723d8c85358b7480db597b0a75f6940180a5718266192b5593c4069569a4f30cdd1cca4738a3f0b36aac9f03e1a5765e39a0a771c58d1c374d6aa932d6ca7539ca57ad8aed34d94a9a9e4c355a55bf4a88397865e74ae0281eb8824a1930d563e3484be3aede63f12c8e53c3778974b12ebaa593d476d9af2a9d65e95c819587c81a0c15d7ad01a8e9d6165e956bf11a432b7103e241af8191b54ce585238891d9ba95d227d999145a549e67378ac298a53513393c975a1677378ae0e57dd9868fc30fb1dd5b7be35)
(br 124
(pk 6 23 0x3882de8e7140faa774ca5c8b44714aaf63bdf86cf4894529ccefc355b65797799d52d5f0066b7f9d955c8f532de0ba393ced9c4e61766de1b996d57fd44f4fc7a63cf3823575)
(br 244
(pk 8 32 0x7d80604e6db378fcd95d5039e43234a574a8e3d94ecd019c264f2a6a8edf558dafb00b1f7ce67dad1627e4069e4063211347e18fb31ecc15c2bc36caa5aac696f93d470f8892da912314b5d4ded345ac15240d4cf0f1f98f1c26e1bee4ec70f244646fabdf19807291fb1c3d97865cc80d3da59ba40603b2f57cf0f3653b14d86ec19d9aae7905d1c30ccd66d348f69120e955b94d470161e2941b301a92e9b4f0f31e3f65f03756109395696eaaacbd2d993d565351f1c4bae7fbbd3ca5432ab1f2df9cfb02387c1cedf6bb4329165ea96956703158093d472d8047c690f67535)
(pk 8 30 0x758187fc54e740602b301c9e6716e7e158b2ede914f58e6eb6b660f2ea4e65d4e703d44c16b33832f5760260abc590759a7c0cdf7fb78b42e4c9b7795eb4b74985b08ac29ac5b45a060983a5339b1cf6327564537eb8a4561919f0cea8fc30f8ea1673413452ee6cb4ed4769a9d65e5d9993d97585ae1f0fdae6b45755519958336603c459b7c32b151d85d49ec7e49d59cda5b5c3ff63042ce7c31fb2f7d9154a75472d87daf70f064664f6b87cb6fb55d7c16a4c85b25da8549b69772eefe1923a3def9ba40ca65a47b1da0990f1da592a5648ff62c674818c957aecbc5b470faa6a5))))))
(br 12
(br 194
(pk 6 25 0x52c37a42ad338fc61a3c5266d927804c5bde3783c80feca23f2d9ce0287f764f7db091231380c0e61411045a515ecacfb29c98038ba3a8f86cbc309d1f5)
(pk 9 44 0x59e386192ae5708ae72ef9d3c85dc78c34add9878c14a0a2507877e625162573289ee386797c0d852396c9ec9e34a8ed70faac38b9945e9dd818593dae3557ea301e18610ba369a91d7ad226eadff0c32a3bf5259e9d0fba9584bf5a330c031e8e278796b652b803009f9fa85aa9ebcc2a9ced73b38e96c23771d6227401ac4ac5a172a3381c38aed44ed858ed7589f8d55f13bc52a9e50338f661afc9cf8e765e91c057e2171f8d55f01c2a9ceafd97a552b8974be71f3ed3daac9ea38d25b0cadc1dfc381a45296e1727b384dae95c564f51c693647ce2019e1eafcb6a352374618f3619d896a1487cf0331e38f6b7e59b87b219e39d04c0196fd1ec9ed735aaac9ec56cbcb6a60a483f155c0d224f57f6638f6c73adf93db053a95cdd006170f96e3b51c563496d4752c05731c61a6dc410ccd8642ca8c9bfcf03176768f691cd6a1bc6548d34cd239b2d9833979c539ea593c03d1d3aab386abd709f8f845bfd8ac09c7cb694e201a8c7e3557e0309dea3f0b588975c4b034e730e0aad471a457a5678fa44b3a32db1c7fccb65c585561cdbd248584b15e55f9dc5a8cc3471dc08d78610ce695378cd8efb2da56bb941))
(br 0
(pk 7 34 0x9755b096e0132d6cbbd2699045780cb6065bb79b4dd384ce04d2ec2c4d325a93015b4ab3b20370992a15c32b131d3d815e7391e3696a79bece009aacfc449820480caf869d203a3877ae5b0fabe958e72644a4e912c2a75e484c260f62b3baa58b0891eb12b9894031ef9c3eb87abf57c044a5e7ce7b54a2e47b82db0e694fc6aea82a3)
(pk 9 35 0x208bb8a15abdfaaace2c7fd533b9955cb05b620c9c6a0d78e7955ebd61eb4eb655f3d54b27b6bdd987d238892da739c263496e2b1df506641a7910acd9799c0c41a07d55f0761b2f5985abe020394857c0fce5b93db2f3f588054dac4af88320187f3221c29d6396cb31f8647dae35d1df64f3d6f84ed10fbcf3639e1186ade443f6a3985e9361f51d8e729d60becf65d321620fcda578b5dbe5b63bed32a39eb58c202c1f8adfb1cb6c17db7cf533fe826f558a2517a4bc98a7061d8a996127984fc9b4b8fca64f6141b38ab9702a49eb132031d6118cce17aec9e196c8bb32e2934eb07fc7a9902a9dded90bb8b0a6d829d3929279cc57ae1b45d1c6715a93325077ad2c63626f70ba5d822eff94462e60bf648b4e4bc9857cd8b4f25c4ce3b99fb783daf52457be3b04a631a480e4161017133a4d476be1a5058f6af83809de42f08abe6f627b2bd60f808bb2f203fb1daf36ba554b05903e2a9622b88155e88b134a70ea5b6c3ea4aff5c138d1cb600d68d2dd6bf2082c030b852de7af85739c6a755b3a9e968d77cb9cb4179be4175984daf6ee79ef599b0a9dc22bf21ea138eb44904ba3518cddf33ad4b49c69a3)))))))))))))))
(br 180
(br 96
(br 146
(pk 8 32 0x5da486d4bc2f02b4ebd4515b57a525d195821d0d8f48a2eace93a6eaf85d3207b8a9d0614a5d071bd59b18bbd84ee2afc8c4ee31abec703d56334da4b2c2ea771bf40a25b8a5e7ce66399a769d49698dca5b2c2af4f31fdce492975142bd885956e6e21f24f0bf4627b8a3f2b9538c6bc1bcb3d2886dbd8ac650b8754e733b30cf9f61b615790f3dd9232bcf476d63b839c12d87daf7bed5cdd6f6f315913520ae3b6af62d2df6cb00e0fb96c88fa20f148f2d1e194564529e10704ec57b8f6ae594149b7b65b6a7de21c323e17e49edec2e7d711b3bc36923ee0b2df69ff7308dd3e1b7307cc773971830a75abea2173b171e7707f2d2e5b3993c5ad)
(br 106
(pk 9 36 0x2c8b4775118d668765637f907aa73166ac18e649f77698dc855e1d498cd0558d17e5b2eb4c6eaf210bc3a07a6db2f3d5155b5bda0d255e990ea4f09571328de4a4773d8e5b4b41ad052fab9258ff65908daee1d550daad26c2724b626ef299d3d174595dd5cdae3da0cc3c2f2da2fcaf73e31807b1873ab18e5fb2d898ea433e17b13e22cf4ba5e02aac8cbb7944267f91accb631f9c73167fd22fd0bb4d361b1b82b9760f3ad2f45f95ed898c7324934b599e53ea6d22ff0d9de7f64ffaf3ac98744fc9267fcb69b2c66eaf90b1349bcf549fbc9beb4b34d82fb211ffaf2e442759217398df7b32c63a23ca9b9d13e73422f388d484fc1c5ed9ae351ea1b0b8dc13a4c84abf324f9c21ecb7e86d4bc85b27d51eaeebb2ce74933607874b5ecb87ebba893b258e7ea15c6bbaf2ce4dbd8b5672afb14c937064ea4dee3779b7ceee3294ca6d07227242ab2cd5646289dd76bc9ea760f2e3be5968b)
(br 178
(br 105
(pk 7 26 0x13a3b859d0b25e7634446de319e5d22f62d338d7be56581e1cf096dbedaa7423aac1e4af23293932d2eb46e515790724b2dec3a9b29266acb45c20f0b24469d0e6ce771b0c6b4e4046aea837b35796e5aab411c6be298526f30db2dc65ba453a479e75a36d78dc67174555bd)
(pk 9 30 0x18e92a2d7fe372e9f38467930d85c634f90403f0904611520b1d3ee60ad10d85d6923d7c3a22a186e0f3b9b6a8934ea296f9c82a2f47ff561ab127a251e31de7ea3ad587479c2bbd430cff3847a82046cc8f23d357a2ab39b1e2dcea8304e5bc771abde69b06d685fdcab3981179b8c2f1da9398fee0181d0df52085c6eaac3c49334b24c5493b302fc85e7bcf96723916acb1eae479334913753a885d853d8738a0192675c5488c429ea4c46152de4a6cb3bb7b96cce9d6f6df26e8b4c6baf275a71459f536bc4b20785446731b05e4198e49d9737cbeffd142d86facfa6c8af53a046ac733daa3fd08925bfd545367ab42d22600dbef3c899d558e6e3dd17fc465aa2a4f7398b9065c2d1488e4925cc854b9b85aeb0b4bc520bfe49a7498b2c49f526d5dbdb040f0ab7ceb246541ddc42c9e263a4d1699acb60ac465914b856d493732d83a6d5da5b60bb939dac5ac130266d4474e42e98b4df098443c0f1b9ae142f79a5da65b414e8b462c35e2fb9))
(br 171
(pk 6 22 0x3b013c5593ba4ddec11178a08545952164c78566e7caf6672c8238ddb2ff49c1386d5685293960a7d578e102bed327af9)
(br 194
(br 58
(pk 8 20 0xfb23609c33bacf0944468600c88e515b42a7d265b7db5703de89ed83faf37185e7201c8f5bf219c8dcc233d49cbaecf9ab72fbab97f2efa4baa690760a19473907334c7b00347b15723d4b33dbeb7b16582ba7d23912ab492d7b148e9339a0e9723db9d7b3f483a10da2648f667fb086d67ab8b4d65aaec92daa5f8cd967348e98f62d48f677d423426b5e42267cfad6bd8b6a7316dc99fab346660c95d92e2ee1be7dc6d1f5f6eeab10d78ce63428776793387146d17984e77624d5e0968b)
(br 66
(pk 9 23 0x3659c842faa48ce468ae18c6c105d53e556f4670787ff57d179d7088f3d5a25fe4546b3ba09567765b650885e7a21f5678786c6e8a658847d89c8df8ddcfa94514f786119e9cc54ff4119c8384d91bf610b5a6c9d45b42925a5aaec6ee1b04ea92e3ab108d95784167ff52d7311e49c2827d905ee3b0b33d7b709acca4c14518cbcfba49795aaa14b92ceac8c5a6e3fdcd0457fbb39e88ae6178eece235595504b45884ab6ca40fed2276553054842924485ef308983b8fa8a4033ab9904495a23c211d99d6adc33e4b4eef439a18a41d82ab293d455e4b45a8e70e786ecfd0b9c9690554e66b198d7846b55338cf44a4827312c734bc2cbb64e4955ffee7eb8c0f39bede675ab552a8b059b8b5047655ac9117daf23755208585dca20a15e8b7868437bba253d836758a6b0a8c6fd20f24448c42e1be15549d3275bc876f49339af2c2bb71a49dda62ceb824106d73927dfbbeb24ec9270473fd2ad79e924d9af2affcee17b07a9b243848c6083c82733d4b9828a43c4b0b5f95b51da733d49a5d491e42d6cbf)
(pk 8 22 0x16b862d45bb2a4fb2923624d993126a44bb18ff5a8b3e3bd6a490c764158c0ad622a1549dea8a5820f072a704d69f0a56d53bb6af62493bec9b708536336b65e8235225d598997124ed2ece1adc342fd6244246d948e668ed9267612d730ad458c69f5100e9323a5fa070ad7b2bde524d5e92c254d49ea58c6da4f9182c963871446c2e43d615a8c7f69f19de75e93891b4b510955f5b912d17641caaf91c852fe0e2d436863a9cbf6974929f73a8ad4b1914dd0772844f0c632167fec7db9a090f573abfc9f5297ee31b9c8c6265ca91798e51b1bbb9d4742393209891675c229aa49f0c9f7b576619ecdfa8a6b34d146d5e9fbb)))
(pk 8 30 0xf2b04faf704edecf47344d6977ca7c231f2a43b82b4ab218a3b31c23974902b134997407511da2d5853e25b7b2d22fc9f2cebb731eb099c1e0ece646bb339e81eaf411570411ac926adc91e174c118a45faaf05ab1e1fbd8b557fa976a8c9c492397023abbb4fa418337b373a94cdaccef48f2e4192336996b2d2708ebe59d110e08c652727511c8956d615f234354598a399c8b887f42ca179a9d0b5e3abbd096cd8973b209bc1c41dc8b446b11b82383b98c3e7d0a59e5eab847569d595652c1028748d8554b5bd8d985146f7602977d5261b2d6167e20ce762acfada77591648c03aac19a72641e495ef28b25383c4f4cb5a5b7d8b))))))
(br 90
(br 122
(pk 9 29 0x1ee6d6bd2a917eb2c0f0ea650ac116ad94daf26b7c9faaf25e281fde0aedabd89fcfaf348a5d9a758c596b5669b5e4eee4933e392c92afe3b4d9ac779bf24d0f57d82b49760af25247fc8fe321b4227d0abccb5a49915582b86cfc7f59af2860fe855ea40a3b21b8cee994da4876743bca50758d57fab35e47e97726e218437702a42ef1d410766411c448ef2172d617a7dec4150ae0dfb9933e5c36d57912ebe6686fc74ad462bca3c83a37e0ae83abe5e5ac2f4f90c9c6e2be3a7eb5a665d9aac1fc988924e155e8385ea74f91e1074d5ec62d358b587fcb388621844a148b0cfa2fc3a0eb58ab227046e35f9c6baf1ad041d4fa5d1e1fb38c2861b2103c5ab2dec41c3cced5c8f0e8dfad36a19af87e07a299cd659d7c2b966722d49ecb237ec25af9157037e736abcee9d211ba5f8a9f20f7d6d5ccf756218ec9f538c971b2ad2a85329b2d22a08fc0f0b508e82e6e11c9274ec5e6328b32617b6a3749671f326b181e1d49d36991f90557fa5790e134d16f22103f2c45fb3ae8b)
(br 171
(br 117
(pk 7 23 0x32ab2aa90ecff3d6b114b429f5bdb5722621578c8b17221ab146f3fa559b1527eb9443391f3f4ac7f1bf915508b1b1d702738faf698ad071fc6419ff3932d0a54362fffa362433f85c14fa3e8ad4e17d7593f52a19a91bcf9b504e9521476d5cddae21e9905fa7d9b)
(pk 9 38 0x1d9abbccfcd89fdae9eb05b867561911b18c6170a823e132c2d083fc2c4cf9b1698beef2cbbb5dc6950ca5cfe795768202cfda6ef364da8aab4b7ca4ba0a54273ae684fba8c9f9b9d6140ca6e886cb207265d53d6c22f9859b55b247c986ec27d4f1227fe70afd12c80e2f9fc9e852238aba1539864d6322333790597779b667d4ec2415e4634a865de1715a1476e3925127faa4fe82caed0cd8a148f20bcc76333aac4cd193f80e614f6ca6cea19373aa14acfff80f8dbf5c65542c27eef65bfc740aaf02c3e1b6241f27e582fceee395b149cfe258644dd121b08590564ff0dba8e81bc2ff9f1629bef0367e599324d5799bdcb84f1b051d61b14b6ae197fd7945d5ec43236d7947bcc22d26973f8cfe46e4d9b5d7f49b0b1b93e559cc2199dc8436795e7613e72c499fbc8dddfd52a038143b8219a44774155608be850470b9fdfeaf7227c652a5b86cb2d70f9bdec9fc3a72ab1967f7960a9))
(br 199
(br 94
(pk 9 29 0xaa2c9b2a3d416820569aabbabcf316744e557ebc3e530bc5125cc6ecd6985d5ec3fe14eaa45fc7f0fd5ef9614902be555590b520fcea76b1290da4aa998ea85250a7f3eb342ec272cb0b5505bba78e6372085c2a7f29909aa8c6af29990a7548aff97c1124fe9b296d42fffde0bba8592e775d34d211b24999e7a6fd2654c177eb65fe428a85b3164a6e499718c5fef3af57c3b52f44d9c2465529ebd84e637d73a918272665c8648c5de1b0b284a7067f65aec29a7e6876d108ca6662c66cea0dacd1e583843f5227d508993be423c88f3d708f89718d3c463f41fe92fc463b5270f94415845c4b82b0eb87f2cca5062f82a14daedae856d43e1719c51d4ecd4d3f0277f0f9bcf860e12ebf4d31b34ffd1477c92cd1308ee7d5fea10faa09fea27377a7da61bd34f97f19a642e52d76b)
(br 101
(pk 8 26 0x1f32324aa6c54c2e1b2ae11963b2ccfa8a149c9152af3090e98af1922397487a97a8a4ec24f8ab1365ff8e7e54a837de210d94d5e177b8a67cc3d44e4cd6b21efd097791af2d6a5ffc5f65a0c62bb699ca9dde7f7eb5d14735e1b0b94df4d33ebf52e42537f9485d24baee3ce3ba18cc8f6ccb843d545055e170db130548f52c25d230a64ee18dc76a21b5e487911c76aa9548c0e83619b40a32855f2909abd54089cb092e41612c47d6c4b2d779c6d3bb552af94fff22349c4ff026a452415d1b5def952acb0225287800d25fa23697d584ca689601302252769f5d134b990ec0f63168b55ed6ff12dc31b95e87b64eb44eb549eb9704e218a79cb60c5b3e0099dd7c266bdf32ec23765af25a771645fa7c9242ff69abd55e71bb2f134f)
(br 87
(pk 8 36 0xce16cb30c8ac4c30dbf5c692192c98622d334d09f8a3864e21233abbc87fc3f97e0b11a5fb2d3e070a8c60cc8f0b210aa4e259b10c9668a09fe9f08e20f0cff8a36cb8ff594da154f5e7fbce33219c87eb10aa5c25f50f8c6d4d5a217f3bdac05bbf530b988cce922c9da54b42c44e1f9649c611f3f478759f8c8b4be35a7d2e3b0c8470e6199b33308367e9f49c0e617f1062d50562fa9d247754621b66869d5bb29a445f1dac9847c73330b885fdfeef8325c36fd0b94d9661ee1a2996975a03b09d5c82872c44d8b4c4b7fa5c65a7f4b8a40c6d487312f09682cb4d6cbaf2986d175c77ad3bd9c462dd4d4b9a67d3192f3e52fa964b8c658d872ffc444b53912f134f)
(br 80
(pk 8 33 0x1d44490f10d9c8f12df2815961505e9a7fbbda6b321e9b7e9c94c6ec2424cd799d967e45fc518c04e87aaf2950fd64f972162340c9366b16253cb4d13e4216bb58a6c0a7d3b88d4c2aaf85895e10ef847c2e1f9b8a7141f1b22a5d36954c9f5f24794ebc118f85a9f912611635ecf544215f0365e433e54cf95b905623769a57c43539e477c244c445e6b10574c8dfbf55f3629b2b0ef12a963ce1950a5d62a9645d353e41590b7431b1b7f3d983e619127e2cbbc8c0a15a2057185dcce04e1fe7aacb1dc5b1237579e70fff9f8c60579f0a814360705bf5148b5e9f7f0eeaf4fbeaa9449625d655e58b125deacb05b384b4f9d8fd3c770c35e2c36cfae39b09c8893385ca6afb4d18dae7f12c07516b)
(pk 8 26 0x2c7843744a5549e3b48bcd2eeee30fffd360de98f3a996436d679e282ff467359052ada85d7944fd6357d0bf33e118c11c5b552a3bc8b4d5e55a72bcb65c5aaf338c536bb69f98c273771b1e7ea3ce36afaac2a701d2af76b07f442d0aaa313f86d848c6aed749c2854ba45073e35956487f5e497720925cd4e834d90a167384aa3f9f123440e53cad2f168afc9973586d96a706c14933ea42ce9c51f16a28369e2e799e724ce3573f226e3ca79452099d87fd8940cb119b5cfe3b539fe9e16ef3721)))))
(br 178
(br 165
(pk 7 18 0x8566bb9481ec1512d5e44dfccf9459c732601e8f1fd39fe465385c594e6daf0e5b55a2d39775e41693674d8e75c9246512daf0ed2d69b5843dbbfe7c3f4446d1e420cfaf21f8e948dab9231dc5abc52fff5a7d6993e0f3aaadb72c67e52d357e58772b7fa7d0bf79d2651b1abd9c2e24faa8a7d4e52c149cced6c3c298537)
(pk 9 33 0x3570de64b2aa371648cb7fd262d52c13aa0fce20d9bfe15cd5ebe5d20cbe6d53f464823ffbc8594db345f6d67c275d823dccb14f90544ffd5e4cabdc37b2798501e4924fd567d53b573ceb2f7ff624ff4317c6535a6dc87e23cbb4b5d4ff8355a4cfc13b04ff593fcff88a19b5418ca58d53fe4f245a5f0271bcd8b4914a96e2dbb6490408f0a4476aa717cb22ca18ca9b721e7591b9f64905bdb2c652d3a84eee1dc61c95b96556023ffab9fe04e8693a54b720b59d4995b80e410afb7056439117de656a4165a574c2ca4d67b73b975063bb5f0474aaed0a9b784c44b4df2a7161fb38c4f3c5127fe729533a141631246899dfeb4bab30c4ec7e49571e59ff4e9baf12ae45b275c85396bb6a73339dd4e9f41bf94e2d9105c91703cd04e7afa90ab252d6bce988c75f39925e9caf2c8b3ff34ad5b5339cd365a9f1b))
(br 185
(pk 7 25 0x7fe10c87ea7429b99dae7f01c1fe14da793f443f52611b30f7b8c3b1b8b9de828a7f94de63b3f86547344da996476176b12f44a49e3f55d338ff42ffc7e194fa6d55e63b77a5c6ed73f9853cd6516155d31678c374dc8867fa611fe693e27fae1c10327e1faca91622ca1b5c76193fa085ddc9b1ad64d34bb3b2c0a956d53217bbd4e4faf)
(br 213
(pk 9 25 0x9a93bd17ce4f82aebde1d04e3b21fc9bda3daafc8272c8ece402643167ceaa81a574b076b1198b3a5d2f02394b9475ef4f62c5f2af9cada5516b5e5858e3cee92b13fb5c321d9b9dffaaf24b09186b732a7561cb1c90c534c5a09ae75ef36a7d96fa0dbf277ead3118b21d618e5f4fe168b22551f42af912d22291d5a16071c7acb096b2d2280c1bf91bc98b110ffd22fd70c449486c9205e4b5dfa2f91b04828530cf88929cecc23639d3593f83f7708e487555d54caa11a9904cb75c21b1637073b70b69a471dac88919bbcfe842ca5d0d0acb3957de6213b19b576b1b710bfb69c96eda85c66d7658f932d650cf9a9aa96b33eb98e61bff14d3e6e35c8c5ab33820e2324651887e4fd1609e542c21d57963aa3f9b92ee44fcb9124b85c86328c411c77726c436c2467516cbab156efa6109d592f5e11ff8646ecb3bb65f4722a30cfef652672d4f)
(pk 7 24 0x1ac2aaf896fafa9c9d6abe53e596da8a397f16ca84490d96b257eb95f4b8b0b996a61b3bcb29f553685e108628dd3e3369a4b0bbc8f1af0a3677918e6067c8b523fb8f1b75cffcb198dd246d2dd24a53e91c6e3379d96b11b7abbc61f86ac12d04466d49d96173591e1b0b0392e956125db4dec969365a78b1624b21991)))))))
(br 84
(br 110
(br 122
(pk 9 30 0x59b085b82d2e4436ab5977b7c76194306c99224b51325aac47bfad3211b8b6bc921b9303736a9a4f9df326d57e792487c5619699c96eaf71ea596429c72ec1658425f93699c9ec5686e224e664993daf0ef85a619435b3f41133e9300392e5696da8ee13956933b4eb659899560194b585b490ab58ed2b52ddb5696cb6261eb5d0033be096fdc9275ee32dc7124cf7850cb619244dda6422db6833de0cac4226bd968982d649131f87ad8987b24ab42992170b1e7c1eb30806b732c057d7265e66493b3612162fc76c44975e4eb578c5569bf71ef263f176a4b3c7619f2ce6f64362ef00f04e4b51e671ea5cba9e48987ad961557ca582678a20ef526fd5e4925a8b0544572d1ebbc9bdd8210bd496097523a59c8846ca171a9da69d65feb086ce589a66f21f8b16a08172e92724f6fd58ebc172730628493f934ba933843e4cba728edbe0afb158c5bdedab2c0aad1b10727b2784db45d19338bb2ec4c2f20a4ed7e7)
(br 178
(pk 8 31 0x43086c165ecb6d4c327b41e8e704edaa0d765bb8ceef342a182a89b2f57aac895da3791c360e5dac8f8e39562179b5a5b8f263b090f07f86d3dadd0a59dabb99eeed018bee3cb4d3a3734f8ce3cd78eeda36b2c9ec5e0db98b247c88734f7242bd874738bed34962b9675eca9ba5f9c6d596d2d22af0d93d912c755ae1105723e5f93d6af2c86cb71bb1da5eae24c89a6bbad5c92e6c757c6448e774323d97864b16aed34eb1d4514d5c6d961679e455ed2ecc05a4f0b7fce9d0c986bcc2b22fb4d3ebc819daacf1d6c4979b8c13becee6af2366f721aad04cd5f7b65e4178f6af2d36b6a5b96c9eceea5f98472b63964556af37bf38eeadc771b03d6b74971e53e916ae37e0ae9edefaf66ae898f3f1e564b5)
(br 50
(pk 7 22 0x79dcd62225a696e6ca68e7b7e0c80697ed5d23abe14cc73bcffbb3b60b8f191125bf9dababfaf65bf913cf569d0ed7642c13edcc67ce97eab27b6ae19e96d352396e9154d058d8ac24a1859693d9b2912cf66d71cc7488cb575936a3d655213ba75de1bb327cb4b5)
(br 222
(pk 8 28 0xcf04b5077b110f78beda9df220cec9232419d37ce97ed5d855691cb716a6caaf87ac36b7e6d1e75362617f05decd1bb0ac609d25e62d4019cdb506f36c2c1209b177b36ac6c5b44231028be9b7fa4b4d0b516151ed3eef4c7b3e889218d35371b35e6ef1b8398465e0aacfb448bcb2215e436c3f616e0b8d24e7239de5b1b29982ba0efb2c552e5fb57df19782d91995832910664b0b1336557d6fc36d5d2fc3d62b9d)
(br 234
(pk 9 24 0x21b1c63d982f3b26417c9f793bfeb64f593d7e7cb1af04a276a406e3d832443457ba7acd677912ab65ccb360a99b277365cc9917af2fd5133b4d826b450bbb13e59b654d0b6a1b365f6358556dcc421381543e64f8bdde212cf646483ff86dd4d1b509c914d239e773ab3675727c6e61ffbb1b52555aba7dfb827e893fdf3a8bfc86d324e49ff3211fe733e13dcb11b127e75308723d4b14df69951610dbfc8ad6448d69f4917815cb5127cebc82386c59ffaba7bdf0d9aa6d65962a247b05573ef393f3235b919ee7ddc92cf898ab29c5550b48ed5c0a00d3eb30cc362248552de72dbf4f3b5837dfb277e08f58c1499bfdfe74d82bf58270b3dfd8907736d522b4c70a7937dce9db0e3bcec17b8b5c89777bb69a4491dcc91e48a8b6849116b8459ec5bdf0ab4e8aed5a6df67b5d9dc2f430db5759)
(br 242
(pk 7 20 0x1d98419c13e9ba69b220cad88f6d945bc74e832c77e904d94e6da96d84b769ab227465625e5854c04fbe366c96ecfce6c4b3af6d349ecfa54d20eb7489827691cdd1586cb11ba758eda12464195bf39c9826e49b329b5715b1d239625b9b43d61b9e453ab)
(br 111
(pk 6 17 0x59bcc1c2f3b8c532ef514f254d7d8f3c937e1b3473fd69f57c6581fe73b9e7d2c65f9ea8320ae1b9e52209c3d616afe08b5)
(pk 9 29 0xb87a0e922e1e66d34b69ecb732c4ca3d8524d6a9edb111efa11e9ed47389ecdf944ac9b3664943df1a39d3db4b1dac53cb1c82cb5e5ffaf6c4d8241b2e29828adec82aba595f32ef493e8673a24aa6b7cd89af6a6cb986e9322d34990fc5d9833cbfe932ee3bb59145e3ba092325899ccd94ea44cfdf3c98e772149591924c15c2d326fb068aac5b39c1cab9b2ef08c58e6c53ca986b3edcdffbe37e74f8b3932dbbc76ff5e4f4b329836d6331dbeb4ec560a47638aceeafa791acf39762917055f108b0ed64642ec9b7d36725939abc8bfe5b91ecb5586d5f3f08a739316ebca25acfb60ef8c9feee1dac82ebe5baad626fa0832d9608fcafdf0b9925d9c163b9cd56ff494ec98ad89904cec1aa7d904b73e23caf192c94d227bd9beb37f0471ec19e0b7df65370f16215c47acdb4b39d0a7e71b55a7d5fcf6018b277bfd84a67757c66b62242cc9fda0ebb0573ca92219d1df2653c116689792ed514dfb324133849bb801feac801cdbcd25de9100373696104034329b47382bcfacc5414d26abfdf6ef3be64d605df608a600ddeb1513ba746cacd39c896ae58a8ae1105767b558cc8f68e79f54b1eb05d93fb2a697eefb34cef8ecf3c98d69edf6d2d5658a74b5))))))))
(br 112
(br 122
(pk 8 23 0xd2cb20abe97f66ea5f896f94325b5244f1c070f58c65d68e749c89a5c4b4cb873eaf01d1e49a5c7467b5b5a499bcb25b6f90af291612d49d2fe72be17b7b8203c3a038c6777191e839b5634bacd79722550a5c42361d397ea979757959a9d3a3c26f64c5884bc8b3d59a7d52d3a7713e43c0f5e4842f3db1d2e936d37a189fc2417d62aeaf097c69770c8603aac3b89b4c6d2d12324b536a70e8b67)
(br 178
(pk 8 28 0xc76148e97ec4c3ad5c7739615798f661d16771daf09b4ea9bc624cffa7c44c36b331e523866883770f0765956fa26911eb418ac9ec320b729af7669f0db2edfa3c0bf3cf257a44366fc49d1eb605b096d96b347bce23dcd5f1bf4980363caba581b7da3da5803ab2acc793a19bdb3dd4b08b46cd275e4629f37f0bc7b2dce555817af63623dcd238fb2dbcfaf6abcf659d4b226da2d9c78ef3ac89e6cc1fbda0c62d354b0062b7da471bb0967be5b9ca5b6ae9f11e23f0d8cb3c76cb3d92e898e579e4eb87b05561b2ca9)
(pk 9 34 0x1260e55232f94e539d4bc3d607bbd966ca9b09c373b32acf9860455f5c3df5be5196142fdc34986d39ceea97875326fbc7b49b1c582b80623d66da0fb11edbbee52ddbda640311fb25af1ed6c3ad79173ad2c05ef9b5dee501d325a7740f70e4e45499cd131b70447d58163a93cf6304d97ab5792d9755f306abeb1ed99672639dd88f9d01c529d992ec1eab0e6e1adc26fb1d15797e8bcc5fad559cc582c438382b81e5b1bf57d7924ecd76c7530328bf7a3162672ff2d8b6f29139bbcec217314e4c2db4b3398a51e53d2fce6ca44166d7db64ceef2162693452457977fe88b66e623c55ddfce36f8f655c122fd6829b962d5874362b1e6ff2d69bcec14abecb6af82b86c569d44d52cdac7b2e88e64fbcf5623c2c429f5bd90bb3f765137aaa4e647765fbec3a31eb4b538669aab10e47ce37e9e4b11dbecb61b696c759)))
(br 121
(pk 6 22 0x4bce71784daf6205539673a36d13b8749753bdeabbd96a96ff23d040e0581d464e03c5407cf9fae65345)
(br 100
(br 117
(pk 9 24 0x1bcf76b6d2bd5fc112c839ae887baf3a54b931bf5346d277cffe48b7feca7af1beb90b1334dad3a7ba893dd4b0c7fa7bb984243c97a9a1b68e0887feace19c3d72aa5e8b4b0eaf2ff9386d79db44be18ad8e1e72a9c0a934e96c3adedfdae01b2caa156742b9550a6d7956aa7189ea88746f4ebca3ca7fffb3036c72dc5f41d475deebc8ff2a313d668e7fe1be99a6d6590e8f8de7ee38e68536113221b1b1532ccf93a838c46e3316f1cc1531ec44b224dae0c846fc4cf3ff0eb2c42537331ca609cdebb57bcdafee24fdecc18ec60ae2b7ca7eb1f05573e6b9e795a22a6f8b2b30dffdfa9d697e714c175e5b558dd66f339bf8ad8e2ac2bcd2e7302967790790b53a4d363e157608eb924c0a0cadec19d69a5d3ec4c9f42a70c7ee727b8ed1c6c92cee8954382a2934bad)
(pk 9 38 0xdc378146d82079c6e5fa39530633b8daaabdfa334a9ce3b4c79ecebe3f9b8b496584eb7e38ddfa53668be22fc0af95a9a93172435d09b8d5f24c98baf556961515765b05ebfc599473d2d4abaafd57d25bc15c6f8bf28e2acb02f396f2ae0bc11faf6bc93fe399321f320b5d1bcc58493de1d5e4f94157aaf397bb0509f87896ab23cc3d8242744374923d4582534d9b4298c7c2ff779130a66fea743e3731f8c846f63c9122b38516a2f30567963f9982ac7e198215c48aaea6815964971ff90aeefd2dd47478651f0f17b53488ecd71ecb6130f2cec6158a99acbd92aef5ee5d9f1639f5dabee18544b14dfd44c3cf2b6462fd0db989f1df0a9f44dfe09dec415cf2a9c63c7017cf85545ec91ea98f7058485a6737b9cb5800e7c0b2e5e4e4d62fa6c11d89be557d25847c36f09bdd327a3cd1ee67718bbc8455d79f39645a922deaf7e87423e7c55df8790f49814b2f09b5d323b58788f12c7f2d78624dcd13866f9383e2f052cfd590dbbd3202a17fa9a2a8bf22fced0151e1bc88c3ebc77aa48b788f1787c3b413cfe0a5caa7321e9103c3eaf4bbcc5ad))
(br 117
(pk 8 26 0xb6a6f7f56316d75fe4fdbf58cbaeebd6d53b5d36af2153aa30f35d4fcca2b725f863686faef3c4ca21fc6ea6da856696e51e1bcc5e54b368f982a22a26d4f6a1fd0bfc2ada947cdeed7428e8da0180aa32636a5c8787de6ff6d5c8ff22a39b535cd79737b6987bf47f25b05222caf14c58966b2105fe90782ff6a6b13697e726d5f390aa4455cd69f7fa0c621571d5d9110b428c4e522ff0ea4cdcba29e687dfae756b32d)
(pk 9 43 0x1e50fb09862ae25a640f55af2eb13668cda6b18be318dc3a07082c20712c2f369764bbc2a315385b47610cac69d2dbec2a845ad6ff05c994736beca0aeff554cd4b0b42c2b855526ee05d1ef205d1c2a6b553d5e4140b209dc2a6b18e8eb1a7555c8c7a5d1e557302e8f2706d16d1c660ae31b2ceeaacf6931570bc0af444a4e47e19f03d3bad69beb41cf0f10daf0ac61502b130bdfa318755e9548a652e47d1f0463a8efd18da69272d2c62ff4fa4e154b91ec1416f2985f4e84fb6b05be63de70ab4b4ebf55e9130f0f85ef648c651d0a9c03e4a8e9d21970a6cd5dbf536e3214e86df598f4898787de855dd5f391aef55e1b4c836630bd4e0b777d62ae0b21e920385f546b9dd24583cd7d2c16e47fafb04d79f24c5479deac661eda85e36bbb2e29c893e1607b8dfa1f0db983716aa1b4969b060dbc3bad79f3106ffdde3e505eaac170c9f7d6d1dc1ed4d05edd2e93f2649b0f1b86f3a51f64855e36ff85a45e9cce708a3b1cbad2de70bd5e9155029fdeb59faaf0bda58548462ef7fa5cd6c139a7d047ca2e4e02858ed586baf58be311df6adf107cd2217d5acdbdde2b2105cb98f0a9ad8996957827b148bbc2f62663ebe1d1ec9d1))))))
(br 112
(pk 9 33 0xfad3caf661ecb2ade549e7c7d73f32721d6085d27aecebdf494a8b57c1722efd97ca20cb9842db4cb4bd8c4f591cd9d270eb0483ccbb8f6bc58e5dbc3685b1f140bc14ca45a5bbc6637f266141d4831ec11bf3ba536c45a9dd3eef2c4d6a61e93ac7b1daff7994c1cc35a1bc8f015ddc5969cf7fec4f10484566ab7d8964f18d82915e4cec4c8499af24589c98a714779395616e62654a2b782d1522413993de6935a2d61298aba4453762ef07efb1fce5e4af0420fdf5b8416da10d79b5e8cfa67700f3ec124cb821c2b504079dd76f34bb8dfad357cc8ee93cd08284dc10e121eafbbd6b90ef3eaf39ab37d1cb351c9f4896e33c20b417fa4e6f4530ca67427b98b4afc14d965b52ea5ce6bb379e78a994fa914c9d39c8acb4996b049ed791657a2bce930eb05272cb1e2cebe8e3d25ebd0419fd905fe4f9d19)
(br 122
(pk 8 38 0x30d8cda071601e2e45b512d9d8990407d596b2c63058e9265c620bb08ad3a314bb906d67324bc502d2a9e03889696f950bbc165b7912a910065b9f4da97168f10fca1d79d662f66715ac65d4cbc2657cba978822f0db2c9717104dc03cea28872257c9801337b6a786dab2246bb0d79bd321d4ea4482b31126fc2d407479fa63162d37bcc1e0b4937b2cb40f1bf23c44a64ce411882bbde8de8a7a5b8277358541d60d7c4f9f)
(br 106
(pk 8 34 0x1bcbb09edb55f53b782d41492b2ee37d991e015b501b8c84de71122d6ac97e088ef846f1780b26422caf83da59263aef6589359c11be2c36c4d3a2c96ab3526c817916d44b696c7bb5fa07aed8596ef217fc18eea6bc8abc77eb094c5f66a49caed0a81ecb0ebbc85fee639cb87ed183aec2e9b58dc6a733a4dfefad2fde617acddec7ab7fb38795ed2237499b118d899e9757941ac658e2fc427b27d65307948549351c1971652e371cb855f3d49a5f911d0a533a2c6318bdaf2f3335ce5cba1781e4bb1eecce93f7156bb83029278ec103c31a239b62418da741b9b6f9f25449431d8b5735e48f65a8bceb1b053aaf0b9932ccb9ce16b227d77b4b7fad)
(br 86
(pk 5 16 0x5b9ebbc71ef7dae6d5d86d49a7b2d60b1dbd2e9d0b77d6315a758586b34fa94c889)
(br 99
(pk 6 19 0x305e73994c3a775e552cc79ac2a6d42a60b7362617876acabaf2158b1c8633fb14859eabd2acb0eeb8e75f37c64ab158a60cf8deaf63781d32c2672d)
(br 94
(pk 8 23 0xb517505062ceefe4898c91a279d4beb15721e2c8225b535fe14d18d4414c757814a5e7493983c2f05a445a8abec89d5382e0a5dbcd73fb64794ed5331e6bd7d79753b2ca2a6213196ec4c1befb1cb272533fb98a657ebed4d70dfaef4e566c4e74da8bc17b2830a6a67c731765c2f6b0c7b5db443d4c6314b5bcf823d29c892fff1436a48836614d028ab9adf59752ede17a7d9625b04a7321ea901c4b396c81ef9596ef209cc54910b3d1d61)
(pk 8 29 0x83a5c85846379bbd32f4e7afaffa3741bfda59fef34bad03c8a60cb81e03bccc6489b71320e318b0bcd903d2eee1e761cb90f2d18dcc05b18a779ac6a23797bb3134b93dcc836369477f5cfdbb58c5a2eff0b165fc1fe5c2f494cef806de16e6fc1c66179cadef40b8396a1b17fc53b85e7b66a459a9608fef67cf740c7449852d58d4ebb596c217bbce65dbb8c6ff0ea7d9cb30af2df358b085c2f7bbbc8480e4e450ae85df4f29f16ad5c93e38ac3659fb0879dcda2d8f0d97e85edef33ce28ed4fb135d9eac6a45459a5dbcb38a7f1e94896938740b59674d81c16c78f70855833a598e58a6b0674b30f12cbaf954504d0349db22d4b4b70ce20b7909745a03610ed689d415bacd3e0719c7493e0876c78822b5f))))))))))
(br 198
(br 96
(br 125
(br 123
(pk 7 32 0x28bb92f7653a8eae6ab299bc79de364b83c2aacf1dae1fcdfb25df42a41c5c66b9d63188c631dd5678c5655329d653bdfcc118d456153adde44aa5f18ea303c6261e5d53a2fbff946ef3b1ffd59a17778cc6313ddcff91658d54e32b8d0b36374cd4fc266fe815c77e9b4761f25ecc2fd1bfd54df35498ef769ff86489e51cbad1549e973b37)
(br 139
(pk 8 29 0x79d8436df6b0b0d9e6a397218893c3c857d15d9f52c6e2352c9a4638ea7b0ebbe3a0262ce4d2eff0e8cd32172ed58c66fa5c1e2c6be2ac35e112f58c6ecf4d964744dffcb95f4b81eab99eaa22c6e34bf516598b8031f37cb3f7aae199ec22a25c08d99e71cd2f1571e0fd7ccfaa51994ffab167897685c3f24cf1b07d465663b3fcc357d8b2331cf70b16a9b71bbc6e593935d7055561a3911b3c367ffbb0a78c71b9f6cc66e1855c41a3348c8746826383e4b26d0a044071a4b2179e7e275011e363161fe3f8fee0b933ec8dc33ec54a34f671845576d7db)
(br 146
(pk 5 16 0xc2aa3eb476c770d15b6164f2eacd63369266a1b)
(br 151
(pk 7 27 0x2a39097cb8bbe61da31e7466e1bd51a9365917c3ad955444563559bdc14730a0dc59428cbd46af79b910853b19b3cbd6ecabb663a6d3c1ac97d4375a6719897b6f0b8ca333a28d45f718146ec22e1abad384fa3169bb1c6c36974152e7bc18de48ed194b27d374138d217fb6dba93dc44bd063318863e6a717c9793a0e1b1db8d248c9b0678e3efbef)
(pk 9 32 0x37ecb6785a6e8d44eb188d5fac2bb49741752a877261d1945f5da995ceec5362e371868dd6eadb24cd4ba4baad171c9036c68501d9323ab1e69392311f01e1da5d36bb6ad382a165391bcd26239caf6c25d70d56eadb510e8dc149725eaad92e37eea850ffd85b2e1b6fb1c65798dc6ac26d20b86b358c3a4bd5b6fbcc2cf7782b2e6717aec612d12d7667799c85b9f22411f4519e66692ad2ea2afd64b345177eb867561df18474b514bbcf1a4b3674b9666fc2ea2e1e386d35639849ec2f4b9058f660bf1513396d538ed8e297cf4985d55e641516f9d9660f937660ee157fa888e4bc7602c9dc30d59d2e0fad1a68c1f48876d18ed44352597441c26777bf58e976d8a815c0a45b30d6b25c5a08dc65ccf9372b32e99f842f0e9b5d4cf4652f3171ac61b53bbd56bb4f)))))
(br 165
(br 161
(pk 7 15 0x8cee1ba469303e49767bb6d708c3b9abd1f07c7759023a8cb6e1b69ba0d7163b580476b59bb835e66eb6ce269249180f7bd4d71badb6d0bdc674e2169e6b51aa8745408fd5b2db41c0180a934f20eaae1b6cd60de20f8b1dc622fa6c2f4936615260538e0d2f1cf9ad)
(pk 9 28 0xbca239ab674b55aedb69d517565a9c2ce2365b59b1c2e112557704e335d8c6afc2f512c96eab2d166cb4e757e17abde6ab169f2d167d74b104550caaf5c4463e2c9c72f6a1a808edb8657d9aaf7c9d1e8b66b1d3caa374e9658e332dcaf7bae33a88549e178c4631bb65fe719f35b2db6715ad711fb11dcd6aa2d3b8dfb5d666a23f9459059af888c93bf220172be8d226fbe9ad5d59d5724597909c1f231b8ab25ebfcd6151642fb6d76d779e62c48c56e21718ceeaf8f36b611658ddc301e1d18d5f3537c5435a72ac89208498ac91bd53a90434fb3ec8f6c2b7558db6aaa22cdf29de6e2d6eb7928ca3f3af1ded6bc8342a16417faae3846db55d724a8c226bd3c1f608e3c4746b7ed76cb041bc4b6717788db52db2de7a2588e282d6170578611d78f3e27d7d96c582b8e38fe2afea208a2822bbe0bce21b54177115ed90757a4c2a57e7b2b5496d5d407e26d977b1d3d6b9))
(br 175
(br 110
(pk 7 21 0xb5f632ebf46bb2be3e2d1d368dd3a3e8ec3f5feecd4977ac6af36b65c6bb4eff89bff57cdac4e2834f3e0851918dd24ee0560a6ffeade6795255f7e92f0ea653a771ba794f59bff69b27d998f793dd5e0d71a794f59466ceb33fbd5f33d5f5afd4928de4b2d65128ad5e459fe92cf3ebf53afb5e4560ddb0c4daf7d4e374e8b73d5e34b8db6fd35)
(pk 9 35 0x7113df6e246f74dd1bbe8b5dc6762a707d05de758c487a66bcaf6592ccb319458f633cea3ab389df049759a886aecef713703536569d0f968e6c9196b4823a25d69dff47705e5f3ca75595ecd4f5897d1a758edf7dc98b76c4badbc9feaf0e3c5c8c354532fb1bb1d36db4e96ea85a9306f17eaec6692fb55acdbea363b586b17bfc87874bceda4dfa0dd2fc5790bb2c97cf30f33f6cdac9cb6b45b8e49f7c9dfb8a0ff9777a4fcc9eab0bb6487d7a48dc630eb8d3d6fb4caf253d54da74d648fb6d76d3862313aaf6b8aa09a8311fe0d57f127b2e8c4fcf497eb1dbece1e6b54e70556df63570d6b6c3aa5eb19b576518d6a9b64106e0af2ab07956a37ca6d37e6c558bb04ec50712c879d75e49d8ca307874ab8a51a09ae6a2d3705c9e3371db1b6a8b2ab3a49b1c35fd9255b6c9f790f8b))
(pk 9 37 0xa238ebc596740d4e34dd85d25793bb052671231a86bb61bef832d1a6d68553565aecad453afb11a2b5dc6f3499646ec779cb55e3e3bd59453c9f137468517d11668f96e00c1fc1097c60d3e8d23de499859ff3a198dbedfa025f2eee3ecf7ba9dde1b02737578d21bed83532df71bf4ff0ddc73e9e3bebcee4ccfce95ea3fbbb2eca37fabd273a5a6b25c1b2539cf5b671cf1dd3c06a7e3947277d98ee3df592cc3fc97f78ecbba34296f2e3b5c62b12c1fcd288b3e8fa8396cb76c4cdfd1c692bbf7334f24288621dd8e1104e314f22fb6a3d3ba3006fd2c66c774d8d9c791f5e5a5aac166be775aa474aee3cb6316d54e0fdda792dcba2f86fd1e41a8ffb86fc9f39d9bf8e2b7186d648a9f499b98e19cf599c019b19d07f8fb6a0d97a35a1dd5722af274622b0164d66da5192f2d6d44489b59ff88904766a48f83e2dc60fa77bc1f337e848c28f9b94637c4052af8a742b591a9a4e39e1d9fe1b68c938e77977796c5f517ecf8dcc751d793bb66736c5925279e7b167ad4ff3ea15))))
(pk 8 25 0x1dd795715c8b70466b9bb9fbb66d958dbcfbb338dd3eff2ed11b05deaf1baf83ad0b6d4bbcf1dbcc898d74e7999955dd561df354f06452d53cdb8cce3725dc6379f1579a61859cacd0333b6cd6daa61f0dcfae3c2e99779ad3e44d7605b960a4cf36b339f41b5e6c506cd0dd1c730bc883691a2b8faf488cce68203473b715faf327af2a3a6472ee415148a7dff3a5799b0a72ab5383a67d3918b504725f1687d76bcd56664aeda1b07f6a55435daf255730c134acc3b9e55579cad0cd05e643559b5ac6bad57f79df224459c679d05c67fe0dcfe1))
(br 84
(br 204
(br 125
(pk 7 29 0x2ccba75a9786d45e6ff7e8edad46378aef6123c153fb8dfe3fec80b46a2af836e32e6ca086b02d9750dd2f7ead0b2bf7738ce5088bf61ba8fcefd219f3cea6450d0138fa14634fa6ceefacfaff7eb8c0a3b48905bc1f6cbabdcdefd0694d9cc27242a9ed872ff7f2151975faf706bbc6bea518f9c7099ec6923f)
(pk 9 35 0x1fddd4e1d33ce9ea8e0d03d794f8c45f26db79a93bf5e63f0be67ce827dfcb636025683af241dac62535396f76228fb376afd2efcd48ff2a37858fe8bab7c2ba33effc520cc458ae91d4e9f16a2a7d669b5306655276fb35fa1f5652ddfe8575798fdc5466e03dc413a7d46416db8f62bab296edf428087f42a54ae75b23f420f9ffbca315f183e1bbfa55c6ef4ebe9ae7f3b08aa6afb8acc82fb7f77a75fea38aca3463f37fa8d5ebc7c8a298a9d6e3d272c9047645e20ef8d1ca3f7baa8c7f9e38edba8a2ff5f1b1b32ddc7b2ceedaa8c585aa6db53a8e9d1fbabfd47790ff9efae5243f8b2bc2b5a5918bfd454607a4749dd4b6bc9bdbee47637491f94e44499dcaf6bd1dab9c8dd96778694721f1e7d374cd395353b7dfc77bf8362f6c02a3cf8db29bfae859349ca5b85975be820863efece49f50ae8cea920d29dd76cdd3e9cb3d46419d08636eb05aea07ec13a494ce347911fe1))
(br 210
(br 110
(pk 5 19 0x18fbe310db3ce4f31fc72165aed3c96cba7367a8daba4772b0b3d9b5b62b)
(br 112
(pk 0 0 0x0)
(br 125
(pk 6 21 0x39530f9f4769b2110f378dea75667f16d956360ff1bf8361a0ad1946ba37bb8e7fc3b710f90cf9461fc26749)
(br 165
(pk 7 19 0xcd35c0bd717f3ea4b1db2e1ad49ce3543ea3f16bb7d2770cf58e8251d8ed70389f7aaab87bd8af202a241ab1ba1a60a7d4c55a4deae9ca758a3bf94c1ace35cfe36df358a61aaf7f9f4e524ce5bb61bfa3)
(pk 9 32 0x1564c538a992d0685522fef722de46fdcbfcba3948b7c5bd77fb8c325d521b01572fe03835979ba65ea6190d8b7a9bec826d68a73bfc0f14c0ecb48bf8a6b432d73b058fe38a67ce3211887de976ce5799c7696a226c53e7aff7eb7cfa1b48d1c37f2705b3c0f210d99e7699efa0d22a9b8d3e67e21f5c95839163163874d62fb8bfce2af8a42a77f0583684acee57b394f4c20bfaec627d012915b3dfe291b3ddb1bc378d9eabc59ca543e7d7135c726d95bf8762872fffa3fff8ab7f0c8371c7f675e47f9f1f6698d9dc1b7a2c13b1dfe9f425557a4e1537c8ce8db5d9d8bec3efe933047fc7727ed58fe8229bb85f9f1b6e6743b8be2b06905fe9d67bfb6cd95af41ba3e681622b5d06a387da66bb9162b06a5dbc45165363a101e2a39ff1164c744572bb6b07c0efe15811c43e52feff5a29de49101c3ec73780aad766b1c96854138c57745797fa09773e5129b38e482e2532740ed98e1f31d9e1d4c8be6b7f96a7d267d6f8acbb52e301d17efac82156d90bfa6de8e737cd24152da3)))))
(br 216
(br 164
(pk 4 8 0xb58aeae3613d2d6bd913)
(br 110
(pk 3 4 0x2ccd62d5caaf)
(br 94
(pk 7 32 0x5d9824d9c9866b15753eb9487c0180f9969b1d224ccb8eecfb7b137141eab2f3629171ef363986ff35954d75305b9d125dcbf55f844e261d18f238238b5f074b1445b0f25daf263994de62f16d22f429bba69782c74887cb612c0314d87944979ca4f6e2a42ed4b3d026d7fb8a0b45a38c1e26f7ca7d63a440751cb647a7d05fc049f5514b6268351209cdc708fd27)
(br 125
(pk 6 19 0x1fc5ad9c2373bbf417630da7cde1f5ff6cd9932992253696db71b7bf8c59aa2ff61012d520b038c3b2e21a42923f)
(pk 9 35 0x15d1f3d5e937242bbe29f2bd9c416f70c1bdb0ade87277161a1bd136c6dd8cdf91eaf9dd1ffd88b6647b3c2c0a933b82de8e50abc37835fe5db645e23f02f1d2fc52c562f87c868e836ba4a901aa3b8691163f6dce72c72736c3fed9c9c31148f4a9f5fa57b7633ba039b61aa29ce3fbd24e8e67389bcce0dedb5d473edea79bb5e45872997dd9470d199eb5d361f15b6dfd4496e02a417271fce9beaa33b954c32c34d76f9bf8e532da45a587d9637d1c8f2ea91154a89bea8a6070afe78fa458e6f4107c8f6586c565d2db4b29a458f7f14e7c537a29938ff043b8ff15ce9149cb675b6a9b79b7c5f3d51c85683ea3a9306b28b7fd24939d0cf16416fb4b62bb6a85f8741a7a9ce52857fdb2a9ea9d5e42ff20d8cd75b87f056fec11f5a51e4c841ac74eb6d6372609ed128e5b7907c66c758d55767a02409b15db548a4eaca5ba8b58f43f3e275fd9c21504933d917f0d96e91d8edf49d0cdb2d531fe10c7521b6963dc25314ebe699c30d55610cd6a540aa386d22ee8a47ca3d9856c799c82fe2925787445303a4e3fd9)))))
(br 222
(pk 9 29 0x49a98539f526720852fee64ec506ea6de6badc61731f14c5319b7a6d5ecd4e9f78544a475652deac2155ecd537d87d84ce417f515652dcba9d48e2a0ff57ed3a91d97803851a4c78dab296e7d2d0ca542a3337ed83e7f0695883a9a1536af66cb82e4e1590753559ccfa97e2669cdfeef57a4a7547ee7d94a452748e8a0d0cb7cdd4aa8d594b77bb2fa38eeb8a29b597962da7d1a5c36c85432333ba6f45068da558e6ca99c47d4666b0e08e619c5489f4d6af494eb3546c70fa4777b0b8d58ee6b6dd1c778f809d67a196b96e6e834f3c8a54b6c7388db8691c775351b6d6a4f9e06c5bdda68506756a6670fbfd22c73ef6ddecd49578ab7a0384af615a42d1c71c2028b3a05b79d62f864569d610e92684059aef4951cb55e9163e782c3547e619b9eef578a66d49e11cca7221b3eb8c853ad33866dc77f48e1fc7ca656db0564e863f1b6c293f3f5)
(br 228
(br 122
(pk 5 18 0x1543c769b5f090522fe5b5eb48e196fbdcb737476a375)
(br 165
(pk 6 21 0x1f683abd73edb863f99a458e2167d4d7936dacc741069cc7aeb0ff3a9f671d7d417c42182703614630b01f05e720b6dd5c352f35dd6b5463f)
(pk 9 38 0xdcf7211bb88d20d0ed82de852d0c90c0d81e5d4c9bc573c52abbd6da88647e5abdc655e38409ab53b21b3d0a9937b74b165ef844fa72a4de759b5dc5b43b2d0cc358aeda8be8557acc8f36b8d6caf2dc8a980e4133b6c6d55fb77b4dfcf302210ccfa5b214db6dc6a63b6fb4d24ac539ddccab0dbf6e6775ee844382433ecac7f348ffc6b30df7cc1192d26f4cd3e2c757a48b037e7559f582f777f50317b8366fa71a57ac5f3ea148606a9c8486853b4da454c0720bf864da01b4e4243331fd1e759f5fe2f9047e850ca6c76567de98ff66e338f1ddeaf49756fec84fb5a6d5e672e9ef5a305bd34dd1fe8abefd3acf5de5b8fc827d0c8ecacce9f7f8dd255e9151b1de70ace8a4fb2445f5125bb1c666f5b3ba2b3e8ffbe9b66bcc86da9f70a3ebac54da2d1beff828f0b6aa45533ea65fc6275bbdaf566c9becc0705714e69141711566694bf45715c40722869dd5e99147056916cdfc0431f71ffbcdf7582fa9de60e02b8aa7150b779b40ae47c880ed345b410df4c8b8efeff3aeed1cc36fdbf8cf6c1bd4c52101db6517706b8aa867febcce9e7a31f85f2dfab9)))
(br 234
(br 125
(pk 8 35 0x4506a4d4c17bf41a0549a45066eb78e69df61f33456ae42b39a71ced91614cdf72ee7807410bb65f9e43d455f07394836a8cf880d72b44dd59f0dee7cc721f2087526e2cd777f017f9beac4bc32831956603b3c82f327d4a88df264fb683653770fa459afd4291555b61f72499887433ff06c093e72b4dc2178adc2035fdb6ce6f9ff23d18fca30df5055372acc67221edc523d5f1d9433e26da0bfa8c398a1b188105569167deec2ea0d1fa102a7fcf61210e99db6710def49)
(br 175
(pk 7 33 0x372d9c36f0f9ba5c58a51e150e8df821b988de824292ef7faf2433583437e0715a979832700f4722bfca46603f1610a6d7b624d142dc582d92967a9a4456417f8a5b0a4d522c8e31d15fdb2ef6fa44d9023fb1e7cb273ec7f52bb51e5dbc324f4bc0710bc5e76d52396d270b70d05b610e468eb40ae2d1f5b9bf4607d47be91c6918abe7759b6cdf6bea3f)
(br 164
(pk 2 2 0xbf3df)
(br 208
(pk 8 34 0x2d7caab20999145b2db655b68cafb5d8a79a9b4eb4dde5d87b42bfb864783b8b217f9ad3e29b7b8647bbcb5fc63c0e609a544834663f1b48836bfe5e5b778cc7e0f615c706f0aa7b7fa21951c3b86ea6fe3323c1a5a67e39e76f2dc69083537b83da15fe9b4ebbd8eb62a29c88a6857bef8cf7f4e9945b847e1fca66ff38cd796116a523837d4bb938a6861499bcdfe9b6990a1486ef19f0a74da21d152f2dd238586c3251f8647a4e29a8fb6923f756f958db2b7d)
(pk 9 29 0x1be6694ede9b4ebeda64ef10fa8e5397bfa4855b35b3979dd4c3e762e997e1dab4d3e9f63b0c2b54720a2bfab28ed8e2c7e6f7ba49a4c3de03dab838cada96e5eef7da754714734a2a938f58905fdd405a68fefa6b8fe79c4f3fb911c3c14e8ad4ec654963b4d77b6adf0fa8e3238834fae1a92099cde0b47a88540f6a6666d36bb6fe0bd3497786977a0da6a24d956fc05a6962cbc830a37b3e44fba387f29a4459f7dc7e3b6fba9582ddb0b488c4fa15fb1b8ec660aa988584c7a8e47b7986b1cb11ff7c1633190af4d5122adeeb3610b1bf20a8e196dbedfc39dae93baad8df8591cea0571f5b83769a856d4dafd14b698cab9c038f3a310fa0e530c46e29667068ca8387c85539b3ec569d51c1acd0f82de8de66d35a602eea736fbc7f69ab28a5b7c769b66bbcce91d4e3761911bffcb71f94fd4fb760d2a665f76a39f455bf95ae393ba6bbc77bfc898439c1dbfac46621df01bc4ac53192dcb691d277543)))))
(br 240
(br 164
(pk 1 0 0x51)
(br 244
(pk 5 15 0xfb3ce5c78274283e76eb52dc36bb07396c5691cdd)
(br 110
(pk 2 1 0x79cb7)
(br 124
(pk 7 31 0x158563eaf609b523e7aa9d8839cb104eda865763942d34ebcccea3a15feaf197a12d339b547578b1cc893af584ab36a7d84ce0e73d2d0cfd96c0e7db7f2546ff1cb70e5fce6d748e5b19a1b8601dba3f)
(br 274
(pk 8 29 0x139c568b82c2f36d5761934d479b3679786b6c2b0d2a4cbecd841ce850c8dfbddc53f3af397ac7df6a38e3d071a5a632b4d71457ab36bf904c16826bd6d35255e7253cbe790a4671cb7055a7deee2db1953aff97eb87c3b93b4d2962b96e1a54e1f1da1576a97bddae09cc22563fb6b1d474a96a7d9c79f3b4d29c88a7c348e1172f6171e15a9839d4763b6a9f36a446dfb7bbfaed4296e51de71970c52daeb1036fe736107387c66c749ca6ab48e3f43)
(pk 9 32 0x38619163537d665ea270d485976e6c270e75dd31fbc561b7111e34998684576ea5fb4b4aa441cec7fb3ec1a9ecb18adb2d347c47b690caa57e3754d97c503c7b32375b4365bb0fb3d9609866520e74d962d336f1108a1822bbbb14de6e8b6177d585aa661bbc3e4f637e6d7103842bb6d1594d4bdb29cec2671bf5b2c7b6fe06ee4de078ac6f6398215d17e97534c81a2da9ad1562b537a85219c5060714e7c364ce2a0dc46e5890d979bacd4886dde9f4996b982934d5969ad6bf16e17f01115fcf4050a9521a472d80e3e70d9c9ddb150dae5e76f375aa099628aefb3948bbead6fda68cc86c2951bf2da4e6d2d0c8f0f1ba2bd3af38a16296efbb495bf1fd6b08fef4e6098dd58b8b2f29a9338fdb7e70556e1bc667a457d9c85a4e6963b0d596b6c6d5bb86104cd2d3ab49d84cec72d70db61ce22ba901c7e19039cbc3396af79b4ddecf614ea2b868e74d48e5898e0dadd6c67bfca90f5c6eb2f01b6f6db8bfa2ba472da547e5a3b12efe06e3a5524b459847c1a435c837645fcadc32196f47))))))
(br 246
(br 110
(pk 0 0 0x0)
(br 78
(pk 5 15 0x3ce63ca419b369a558d8fe5639dbf3921b5d4751a4e91cb7)
(br 125
(pk 7 22 0xcf48acdc974360da573c66a4a6f36b3b86f5321bddc65b3e55f11c4b5fd041fef01ccd2d0d14bef6c3f8dff8b4a60dfd04bab422ab78dee47f414528a12578968b0359c7e92a3)
(br 195
(pk 7 19 0xaf1592afff6b105b7609839d44a938deb2dcbb0239a258ccca4361f6392b76fea25de5be5e2d93a47104df65ba880a4af22c77416d1fc06a8ea2a24fa5bf5a80e54d5eb48edbbb20bd0354c5ebfb222856ebe1119ff79790cfa02ef48e3f87d6d275125b906ad463f)
(br 205
(pk 7 21 0x3e720fa74fb2b034cd9798f066fb82756678ad63dc18bb0d7db5cdcd72db914ff8e5f4a394ed904fbc6e96c63d4c862b7133b6d97b68563480e0e729af5b2f37f7ad3ac7559bcdafd71bec71726d16917f9f4b6db3d0c9626ea0bf856b7)
(br 215
(pk 7 33 0x60a8e5b36bedfc7ea8e82348df808ff04d5e371693a47069fb0169acbd481704dba06caa48cbc6f9e8357a45e7718d2c57444dd219c9b54c1b29af5aa58cd2748e3fab0da37eb7e0e721aa586c075eb29bfa471f835f08e3b2f537bb8dfeaf4da75deb351c56b7ed31fc5abf2c41ce954969a7d9ba66023f5114dc904322edfe4523a2b8db4496ea3)
(pk 9 28 0x1a6b75f654d4a90c1cea2c576e9622b66b1d221962bbce9536a98fbdb515eb23d66fa038a756159b62b5b721baa6bd66fc2be20b3755682fe0b0f8107d6e222bb71393ea452ab36da743ea3b4d7dbbc82fef7348335349d2a419a5c486c73ed624115b4d512a32dc2c5fc7e5b1f0a7ee8e0a5fcad276e9d94418b6fa6135362bb1de7598a5621f2dc835ddeb51c531914c9cab6d9078b4d3ecb72b518e5c50c2a5bce63d4c5b0d33bf904cac7edb3e904b72ed62a351d276ea04cc706d58b4d565bb01c7edb49e0994c01bcebd65db8b5c3e58b4dab1565b6dbedc5fd7ac3ed763956b13314c1a860214d56fefa3edf456826588fdc9c50546a24b7eb514c1594d4c130ac7de73ea890c8aea24b70116c2bfb3e9b486e47f9f339f682038fcfbdb51819a9bf9ba34a89f6a9a1f49c82e2ef218feac2b7dd1c1ba665b7d99d6fc6ed1ca67d8264301db63f104d6c346ebeca63fab5eb62b915d46415125ba4fd6a5ecf84435c55e1f63bcea3bfda6b36db15dee2b4446fcdafeab0867581eff44456825b199bdb63f0142a49494dc84780d45745531bf36acd4728e2c567203ee62a08a6b65dedbf8c10d7b9e36dffbc1f8266bd120aadd479782ce647)))))))
(br 252
(br 230
(pk 1 0 0x1b)
(br 110
(pk 4 11 0x162c247b21b15c1ce5b96c691af75fd9b6d5f)
(br 125
(pk 7 25 0x1fcf24d4811198a54cd6cd6118bbc37e7f022b46be214db76c6f9f07ffc7f5d1bddfee0296fe906f749b6c3ecd79b096bbc52046c7bb2f64346feda10dc29372159b8a09a14863b7f35bdc41a9b899835d58b79efe31721fdcbdde61feabdcba85c37e8c5041bff037f7b63929897bcdbe37cd33db2b459ec86c5493cf463f)
(br 78
(pk 5 23 0x5341320976dbdf3923da7495fb7f48abe41ccc0d1b5123774d3eb5cfb195bf21a8d272dd47)
(br 70
(pk 3 3 0x6f86d661f)
(br 66
(pk 7 29 0x29847acfed56a3b6c7276cf23d86ca2a619dbfcbc4aefaedd6ab7f8efe4f6ab153515da591ed85af6db0da896b9978fa9309bea43653c575181b29a8a8d04f2f4314ad9f413e6e6d699ad026cd63bfc8524abc26caefdf1f997b6da5a0c52cd94b177a5515c827d512a3b742da9d344122bb5da6a55227de234d29dd8c9beb7)
(br 270
(pk 8 35 0x2c5f61c504cdbe023ad46db49db7e82685cbdde376446ebed475eb5bf63abf6b80a93bddef959637ebb58e66eb55bf4b8547edb2951c8ae8260397ae7115d4d0ae41fccdbf978f8a6bb20a44043e8268f662b9ba910e75126f976a6db95519f4bd682683516bdbe1132f410162ba89519f43edf77a452a763f8ff978edbe774dd431bba68162d729120999e8ae5dd7a9b7c22be5ef95a6985c90d04d2295774f8467473f671a394737edb7f02fedb60d6b94c054a8d7acd25d9dd51dc54634b7db6e3c64b7)
(pk 8 25 0x30b0e7a2b834bbb31ea3d4a88edee931980e433e9680a839ebcd8402c521418cde3e7d86ac5e7056897488abcc63db586881a7adf4ca8a3c63b15c22455ba47a9599f54cc2b337e14a2a5cdd37a57ad5ee3b219f4b5bf4716a085a669514d2ab1aed2ee369bbc661a6d3ef138b39bfb6fe29b7c71222a607bbde6df36b6df6a3956adfca47f5bf1f41351e5ed3438bcf2f07c1e47b48ac7b3781a5aa6fb106adfc043edffad4dfb6ccbe8e693ad56c0356bf94cdb6f42a8ed34692ddeb2ddc8fc1baa6e20f94dd6a6eb8a90f2a9bd1cd1cfac229b380e7e2fb417f09d3ba08ee6f58dcb8f638df9486bb9fb4570dcee366386bf808dea629de4cf41dbf14b8f1fdb596192e9e86fe5275472d3af096e3756f2f043ced85eefe7d29ed8b))))))))
(br 264
(br 175
(pk 8 35 0xdfafbb0ebdd265ac16b8a77ad3a29b6f8b1cc7a394916acab14e2bfdbfe5e6fe9a826daba8b1a2458b88f8b9c95c570faed5eb7d9d658b6b97a09ba8edc45ef5ec7f38b7db56bd9d80abe37ed2d27599f74741369a521f1fba8738a9b226bd99875ac52adf69a56b7e168c15adf1512f7987d5616970368e1d6a7edde29ed8eeb8a0bf8337f2b37ddeaf209d60291638bde1756d4d21a68cc2537d35c3eb7056ffc32ce47)
(br 112
(pk 0 0 0x0)
(br 105
(pk 7 22 0x85c32b5c7679554d8229a6cdccf1f7b8a66622a9abd0bf853421f57a8d473d93081357a98472ac3ea399cd3bbe2ea7e9ea8ceb5a19beda629c4545463b2b0cc3f841f0dadc331b94d5f512099c04b4e2561beb8a68488e175388f9ea8ddc1764bd821f41de643116794733e132fe215fb9979dbf80856c3365bbace8a77949)
(pk 9 39 0x738c87da68fed344beec53be3ec91bb7f0dadfa8d2a6caa26f58bd8373c6fde7194daaf7fa881ade26d4d9af482b333b6d470dd6977c5a6ef39a7473fb4130f80a8f2f1f6073b4d193ebff0c2f5ca91eda6b8dded35bf0739b5470f8cc82ab489f4cbfec37df7f1d808bdebd8cf0a5bd3e3bbb0e7b21dad5dabc0f6fa7cce296f6da987759a826935314d76a5b4ab9d7f37e8edd33dbe42190de9d3bddb6d4735a7d48ec67a97328fc43a1cc1a1f51d3aff2639adf348e02b9e2913d6a6de457351ab14e2b8defa3d039e6774ec379ea9bcd321a39d9904cdf99e37e26707642e357b3d4c3ef35a67a09168e29ed98f3afe6914d651cd6e1db5ed67d4830cae6427d1dc851425f9aa65dfd9c32f612f5df98b19b2dfdc9d14a8c58808bda8e19cffb109f74d4ab2f1dbaa896fa472dcacaf07fbd4e0d129a0fbedddc3494eba8bde1))))
(br 165
(pk 8 26 0x3bca3ce8b5d6738505b3fd8112e8ab51f2f2d48e2b3adc343122d723c6e8233e27c22332d858685ecb7298cf6ce1b6c3ddb7f5390abd24dfab5e47f6b1075ec16e665f470cc35c43fb6e74a692d7b3ad9c855a19969e95efac748b7ca62f788f110ebf3f537dc3aca05da6797becb6fe489594ca546b556ea758a5477516bac52d24a7e716fc3169aeeb06b11c94d28dcd3a3fedb9047bb9a5b2045b6b5aebd603d6de60e706894d368772b7a6e9541a5b29539bac755e5e0115aa616998b0bdb98f675fc91dd6eb9e3f)
(br 125
(pk 8 27 0xdb95ce937b80e39db26c5a0c537720a45c5f6199ee72836f1d948277710376cb36dcf2acda537b9dc1a9342677196bf81fdcaee28075a5d9cf10ca5ecba391677751fe78f8e47285b21d18a4c5ed22fd00a0834eee32d338fe88b47621ab3e21ff2ad39ca6c76cf57dc5fc3a0395504fb7710476db0d8238c544a7cb742a1338a66718a46ec1a3f753ce3b65e7d047189dce4085ecfe3e5a2148e52720d75ff370ff9e7da101d443a3a8ffed499db60def0856b0d94db6fef329779dc1aea3f1be68a447bdfa349)
(br 175
(br 219
(pk 7 23 0x7f9bc5f1b96a94132a80ea61629e1997b68ff8b56413a387653e22b7f1d744abdc796c52c62fd0878ad22d1c1e4cf6f7fe5e2b1a5c348e8257d6e2e716b3290a8c4b54771db1f9e7ea1c485d5b2b405b65ecc1759d75edeec7497e8fc1bde6381685fca63f305696e917fbf53a3749bc869a3)
(pk 9 29 0x1f0e765e0b56aa48603973a98661a18d16c09bdca3f10adf421e2a3a09e70b7d94f0416ee5b106f2fe0aaa7edc38a023ce2a09dd96bc80e1586b36893d7c357b3d460d298ac20cf5a8f669d49213b8752eafbdc59ad15c4eca19796d4bfa473bb8c56a349ff05af26f49b4d2d96e7d48e3349c56ff1f788fea76cbcf51fdae623cfd7bcdf2cf6c56fac6355b055f7fa88c5de37a08ff790f82e8e57f175991f915fdfa9324c7d49c393af5a47158b788eb02607ffa047ec5b6cc1e20d7826a4827d6dbfb8e78538e91f71de3fd5246be0a9817b299d95fdd457cecaeaa3e7af3043e2d6b28d72d471414291edf297daf2eb823077fce57809623e91c1f5b9f7ff3d642bedb532f75e68b7f30587dd457dff3d604d5e9253a5e01cfc5265b06bedfd7949512c76f96ee19f68ea35a2d81cff6a3298fbdf06a098acb54797a897b82c7ce1eb8fc3ba3ba841cbf8a479b))
(br 205
(pk 7 26 0xdb3b537782685e6417d99bf8bd8acfa020bcf1fc53434e29b58fffe0b1bf1817e7ea29bec87dc67ba8dccd22e379d8ea3bcdfeb47f1b8f98f5e75a377a48bb15fdce81abb4fa2abcbbe331fa95e3ee22b3ed1105deca2f6b7e09cb72da455e93338759e3fa10479d0fff66e3768cebfaff77a492f0533b7f1babd2546acaea439b)
(br 95
(pk 6 18 0x29836ed36aca5b80eab4b90c37a08b498533ed59aca4bb9d1febdff143790d26f323c569d7f9f0359c5df9fa9224253e23058eaf77bede6feea1f5a3f)
(br 215
(pk 7 27 0x56d33ea442a9f33969625d914ebcbd4d3ee2889822c339542bdc9d43f84482747368a42e443719a75f45b21b2f10c5d5977f6ef41997b6cb50453df7f49016de3fa0af26b1fe7d2748e53bb05b3968ff1c33eaa3)
(br 219
(pk 9 32 0x31fdd0acf2dc7e370f80febdf9acfa8fe56198793ef860d48ee232f3bbfa0efd67973e987d4e229bdfa910fc1357da6566ff52ed6e1bcac23b8af237491631dbd5e6b4f9dd1bf22b694b34b4846edb5311705beecf59e67b2e5ea48f4c8117133914340751c6f65f2629ad6dbfa4705813cfd41b6badc5225466cbeedfc33537175758ad4677dddce866c7fd0a466375f6562f8dc076d95ecd2da986453cbdfc8691d272ddc5d4bda131075daac539f608de2d266995977471b8debb9d22f101ccefe025bb6dd4146ff53796835c46f3ba4cb5d46e925b95efd49f321165db3d6fd26e20e76db2f1996a983c0b304a5c38a296ffb866c7719090d56c16b3eb990f81e36f101c536751c323794cac17f629cf968a5be197db8edbf80ba96ff088fe3be7823af2317ca2fa6dde6b4f9687f3b638641e56fc11c62efaf70dfaff2148e2b4948a083e2b0ba24dfa3)
(br 183
(pk 6 16 0x29df53419d61f2ee14b60f9582e75fcd76f8103efe9d2d9d6863d1bb7d463f06904d4c56a27cd5940b2bf70afaa47)
(br 201
(pk 6 17 0xcbc860388459f4b41a6751da69badb20e822efced7678543e3bbfab29d7dc77eaef290738646937bfd4642a9a5efec0bbbe1a473867f752dcac372106f1)
(br 231
(pk 4 8 0x3cf5ec3a772d31ed70fa47)
(br 255
(pk 8 23 0x79a15262f8a74eef2acf88285fc38c1d3e2f93e0d6f77926d6fe5a8de93e18fd15feea29aecdef34577bfc63b5b3cee4234f554d49058f516ec62ef6790a8d25c6bcc779b055e92a3455a35ecfe5671a9fb86ebfe69760e714b17dfe4375aa892dcbdfd8d29f4507962387d23b2f75719d0ec86cf5548ecbc5663c2c36b650cd026410cc8256d377bf876162b8a298b1bbd72ef89d7dcdf2151b1d25deb4e34766bac5237bcdfea777a7453f66db6a7d9793e53befe3d4105d1c7e0b0fad3cfd52620f199)
(pk 9 28 0x114d69f11cebc8c4451b58a854c03cddc73e6b51c3ed3043d62af3f73d6378dd8ef30bfd14f8bbdfe20ed30b1bbfa9ca7bc8c5deff75bb4906c69bf85ea73b11669c5bb04749aed750167cf5bfc62ef2151a4d7877a892dd4776a404a9abb4563b1f90d26378b9d35c3eeec662c8273e0382c34df5314eacab41257890cfafe0cfcfd400d6e91c3eeec04594ddea24b751bae5eeb037c13555203b2f3e905fc1a066df77c31be8e5b86e764306eeefb1be747faf5e524595fc5d47f327de681fea531ff0546b41f0afb82c16222e3bb2d8bed3678dcd942299ee0bfcbb2b779c5147c5b0dd4cfcf581a21163777a66ed7f3f7a886cf7996ea39bdfa523f0befb217fc50bdbee65d55eba6bdc98e37f37b11c4738a58238d25b65e5b953576a8cfa1f48e2b1d8fc860f2378b9d14d6976039a5dfbd813))))))))))))))))))))))
(br 78
(br 112
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 210
(pk 9 28 0x5bb747177f8c53a6d0ab94963a8ca3356262b6961d16a17b6d2e9d2eb1fed48fb5a97a21ad59827d038a4341080b26fe97ee59abb1cd78fea5fe5dd18e71c6b1b1ac53ec3535bfdca739e7973eec61d28b6b65564106a8e0f18eb40f1aa4a4c56dbbc81db9258273e82ebd4e67ededc167f2d4e874028215aecec0710f0ba38b76c727fbca48e71c35516b2886f9873560d5314cf8b4a69e4e85d8e922b6713ae3bb49bd1479eb1b2c2c3a5d36b657603aac6ba3946a3a0a481abafecf47356c4751c077716bec6a86728f6746b1ade4911ab38d8aac349e3edbe0d176ddab9dd51d0a4329eda7f08d66d58dfa1b2990a2b358e019724ffe0bab4fb643abb01db61cb1c2a17f67dad6b98eb769a7d87b3ecdb2237e0e7362d5cdd0cb6edb29a554984343b4f4973)
(br 216
(pk 6 18 0x6173d2dcc55dabc17225da9ac69f206ab4f3659c33db1221785168e0dfd96e93b7d8ea3)
(br 222
(pk 7 18 0x6d85f63f9095948fa16a641d84cc35641ca61963b7f15c73a321674174714d650fafe66a9a8e91dbe3363a8d0cd92d7fc179ac607986ab1fdcd3aa3905b6353d51e78d7c229735b8e727)
(br 228
(pk 8 27 0x2dfb721b3ec5ae4031b4ecdd3ba37e2b57bd2d35a0359a7cce0d558d514e5309b15f5c09f6e4f308a4d4f59e1ebbabd15b74935eb99d3e5a0d27bdfcc8a912099d03d90c8d65adb4fa99ae39ab49616794c56b1b6cce191a96b65ccdbb0a44a42e1da9a47104ade759854914f0031b638533b27855f6b11f6573746ce68dc647361df0a509dcd691491da410b5786d8ef3a6585be353dab032a6337db099ae0d95ade0e6d9f677164f33abc6a9f9d3094d561da795343b0f65b9de36818a656194e8cd8e91dbe8605f3dfe9f07b309a5c763745a389f35a3)
(br 165
(pk 7 24 0xa4a5d6e53ca74561b6793c58d652983d8eb938cf8e37e04436add3e675bf1bf07b819ba399445a7cce2993b3c1a7a25a753cadf9b67aaf2d6c99d3fae4f1bf16a7c3dc45b713bf6720f6536ca7db785011c472185a41045b658a576bb9547)
(pk 9 34 0x95dfc45737e298413b04447b22447deb104df808a79ad40d2c74b05e7979c226ce06a31622a5b9ba91c578b217b8ef7c360bc72f5c9c56b7e2d02fecb582df069583c9beaf20b653aab0693d8ee473393ef05e72c55e9d6bdb64bd817f65a0d60b7cc261ab96392b99915dd89f605fd969f6e41ad92b3ed84d3a3749578e71dbe95bb4b73eb65827292410695b7d6fda6a4762bb5ec19fdcae0db09b1d2bc78e67a9f338d49e5be66e811037f6613512d358ae63ac49e0d4fdd85b9f482db5db3db20d492b4a9bac70229d9e486531bfd710e8e1bf51f6e0e69d7f5d9dbe111fc5d22b320a4a892987f3b38fbb398766692bb5a6a456fdb7819b71b3752396e0b8ed472b104b64ec75187b177471bf1902e6f9a8e714735e2b27af2d916929f2bd82a60b01bfb16537767136fe3a39ff9ac07b8a053b93d8279434731abcf2649a668e7fb040da38e41e0530689f4e691cb76fa8cdf93bceb4df7ae50e7ec6a91d0349c363ce6a91c0196add3c9e74549cb70aadf86d23a06e53ed27333752a2b6dc1adb3d6b93c320f637e62ba9a9))))))))
(br 72
(br 204
(pk 9 33 0x8c6cd69f3656883a8e775e7fc52668a0d7af88a3a55c86db7819b7d7226192dbcdbe91cc3270d370f1490ca54765605f16133e0ee35eb4eb2f49d2391340de6372db7ce276194aa485e444f2d530763bd1d2ae3d06d35664110e47899e1636d7299130cb7cb6f349fce05c762093f3dca0c5adb6ba15de9dc2191b9846e3bf78d8f3b95da3727a7d4c04d793b7f046dc88e7e1538cf6d54e88f116174e99d3e44dbe2d8a7a6f0e78a56bc03fe5b1a9864e61f325c046d247c3b8349ea38bedb49512db7cd5d0f08853a51e2bf5fe389da56bc1f079c45c234f4936eef35aa8be920d27e171eda8d4de5b0b6fb960ac66f45721d357cf3ba546a07acdb68196dbe19491b85d3a172210f8a8e3639647182e4d6bca299d3edb1ba99849d73e644c5a829b67b16f8afaa97e0541a9e283458d48f0aa8e61674c9c43ed6579ca9817b69e77de5fe4bb0cf9e9beecc3460b88caa2300ad6dd2ebb45719c9bc2f64b30d2082dc76c0d37367f4c2df910c93c71611b49dbefd67a4cb7e70550a5524df49e8ca6e63f)
(br 216
(pk 8 34 0x3ba22b1a5d5416848cab14d69f1591e672d043d6875cb097ad114b99f5e67b5a7c7d4443d5e5f30e9b8c173ada8dc8504af0d1548ccca39076c4151da62fa15b535d47ab8187257f6003b355b6e792ae4e1bfdf15f223340e5455c88adb72d8cc3e7746fd2730efa541f51dae9548e8196c32df49d04af53f30dbe7a4788ccb6df558a2aa43f890e0b4b25e8e9d4541512ab40c660d6db6a352db7dcbdc9e711b3785883270ae7936cdf9035305105032d957be5a8070fabe2db1a9e8fc9e3386a8920a471fca70334d3a32952d99e3e834f22d5bf7630c9c89e3833e23883d9986dc7075d8dcbb775238379781b2adb0dd9a73664f0cb7c6fd8e9396d24a6e6a3)
(br 222
(pk 7 23 0x4ed74fd4d8aa685307dcab06f989f83aed230cd792b17614f969086d0319b9956c333b6c81d1c3e614136e7423c7d57f640cb549c6d7bef9564f07b48edb887e730c1a1b8cd4c562d42a9391eacadfa21cc568cde3f)
(br 228
(pk 8 29 0xab0da44070c93cf777418b60a6dde91611da45ff01c169e6b03569564b4288bef3f8e718ae1b9e639f6c775054730ce8e5fb158663fb95ae618e6ad448eea0a8e91d466eb1cb6196f836d99049fa33eebe33054d5b731ee5450cb6c9e0d55b982a9136af5b15c566b0c91e672d27b6d4c1fc2b56d35a6a3a442e2b48e1972b5ecdd2db1cc36ba8920a8e790596d47e700c31f7db55f01cb5018cdb27a618342e1bedd55b583af5a6506d377a4cee910dbed3e7b566e945261d4bb3cce5a81a0d22db530c82d034f035ae51536d907034f9badf3d0c93f04db9d2d8ac91e8d473b19aa63fb912d030b03576aaf4d06dcc0266e8e504325b51c8a5306dcd66194e9e8d5b6152d953597a4740c9f22df638cd0cde3f)
(br 234
(br 164
(pk 5 15 0x7256df2db1c553e0f6e6479bac13d79c2d03)
(br 185
(pk 7 27 0x1fdccf3eda0f5ea7395e4e667903fb772bc1506038b2bdb6d6450d1545e12468e3585e0982df5d03419af53bbcefb205f6d3b327161ff058ccd4396b3ba98e69e27bee7cf4de3f)
(pk 9 36 0x2accf023dbb93d1f9bd26ad0676350d2db80e63c7e938d49e8f2d348f35a86e361fc1aa2524a7075dae614c6ecd3a21a39472995867b3bab4969a775d238ab1a9bcb46eaf69a80c1cedb8b1f32f2d40fe5fbe5b37cbcbfdc99cf43f8e6d88aee54736523d839c13a7444984d110fe10c8fe0d59a49554d76883b050684a6cf16ab38a515a9d48ec7247df0f83e565b1ce7cabc2616719c0e191a9e9bc7e6637fec69197a135a64b536bb4ee2b4eabd25cb09f65b406cf4ea47db01c734f0d21a65e733b37b6e2e0ee56afee413a031ab6a7367a4a4584722d5367b6a9d2470a4b6e013348e7666df5c723e2b6d9ad5270ae472cccc32c716a5b6fa19be398b6eb4d29e093de5e69b3ed96387976deb339680fc56fc369ce6b505714d8f1a9a6ed8fc8f34d4f219ba91cfb6d0098df81a561dc138ad5efe91de61b21b1d220131bf29a7cd630b3dde2e92854f90d2253733380e6f3d6d8d47e4fb30c96c5ab6ea3c0ccf31dcc57e5e91cb6df158ff9e1dedd3aff727d9ba4966af9108af9e85073aecb84dd41)))
(br 164
(pk 3 3 0x1a45523a79)
(br 125
(pk 8 27 0x8647b4f23f8fe82b30dabe6d9a43a9324c46db2d37a03598a984347f979034f05aef83481999bc7e6ea894adeb366df84da17f61494f93ca9a4334d218db1cdd15377d52cda6f1fd58fe79d58c2fe860131bf4ab3db29ca55fac2296ef1fa9c77764f49c3fc0db4332b1fe454486e826ef5a89e1da2bb0b6f6e91c1fc2e28547f2361378fd27ab1086a473754498641638b55da1ec2b5b1f7566d5bf62b85ac0da6a0324e66372ac825b2d4f8ff097af1cc316ecd2a43115f6e3768935ef7d23eb8663253)
(pk 9 34 0x6b2ab95eb7fa9d22d3278662beadca0dfe04f84cbf4ccbdb5472332f29c50ed2f3e674eb6dfc9b614fa8e6f1f9ea4b8daf63ec705958e7ce3081aa66b4f82b91e03a74cedb7f51c9ed779d2ac715d98763291cdd16a5b2f5accb35306abe351f91e3b99bf81436c74885c0f368a73e43359ba7a6f1fd5a471fcac6b94db64f62b2e80e356bda44dd638360e7747ebb5843d8b505d2a9e16ab6b7e1951db78185341e06431585d843edba8ec302de71f37503a241b8ee23db62c138efcf9796cdd48fbe10cdb95e256227797b928e1f9133b6dfc3fe136e8e0e736a883c7fd7b36fe749c34958bd6ff0363a472d9e72d5be4a885b60f6bca0dc7a14139e8d72f698dcafdba8efd1cc8a48d7c473af092b0363b7d2396c5864dd41067cbc598e1b1593f6323156466b4f99cded35448d5bf768c7fb6fc1c1b6e9e968fc1a4f01edfd0c91a38457ab1bedc579dca816fe79f7ccc3241cab512df1ab1cfb3708f0b9379ebdc56192d8fc7c4fa46ac1714c301cd6672d6d8354c208b9df3389bfb62fa9d8257a0a8e72ef4caf233b594d567d87f6b7314af459d0677f05fe71607a5f94dbe097d9b7f6caf6a737f0985dc166a995e6a8e7fcdf1dbd27a7c7e6fbb))))))))
(br 66
(br 204
(br 112
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 125
(pk 8 27 0x5699d88e770cc9a4e2f68a3e29c5b1404b63e3575cf036b293d181f771603d742cb5b7ce5e6db975dfee28c0a199ea36fa9db73bb6cec41951b2bb17d2e3b11b3ddce2d645a36dca3b31bbbc5c1d8151cf8df391d811d7465d11baff84b4f28dd48f678d5b61927a55c61b1b85e444ffd08c11d1a2bcd3e5d7e85a0f634dba96636013777b6ec21920b6d2a4f429253)
(pk 9 28 0x22c965692c08d5b629938b904b3ea7d37e4459a393c14e5eef48af595377dd50351c894a9b64f48a4ea77551b7cec01931f00ce804ddc8b302369212d3e12d6a98ea235daa904ce7bbe44d3a1f489f5ae1b1d80659a9a5735965b1bbbd3aa3947173388d45e629df0f905d44f298ddd6452415a328b6dd4ecf65c18641e35e9d51c363579a4eea391f66a4a8d0c6b5512f4727aa8828a3e81a8c3b4ecfd6b38a8e0f2d8a5a4b93354d271a9ebcdd73c05ebc04af1f1c7c46b22bb5e5cba8b3461b1c9b895db12d960247af245d949cbba3abe4f1aba9ebce744bf53d30d5f1a96b649f44fd0f837c5dcaf5db6d221b21db8e54d2459261d584c44f9b642ea39ca4f00ed9dd24a6e5274e89b1aed9c5693b55465348abca30f94dca8e922cba38bb927554e72296535993caf675926dd799e8d5253aea5d11e7e1))))
(br 210
(br 112
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 60
(pk 7 29 0x1efd4ce6b552d1185190ad6588c5445a3ea92db0fb99eb3cfa351152604e6922c5b51b7d88e72b3d9770b6e552a96bfcb11a81db756ca6544469ec31cb82302eb8e728d48a35216ff029ff2e9900d54473ac0dfa36c0b1ce5294ba8e4c0396e5472112ee0302f0361922aaa3a8d04670393c4f53)
(br 240
(pk 7 26 0xbaec0b090c7667394a3512729a9ea5d9e16818818db8f2d352ba7522775a596c87b6cf61dd1c0727ba91a17379b2f2dcdd2199e3e5b08c6d8e9f0588e4eea6be1279e80e0d9aa8ead2a5d9147f6e2116c481b0c4ef14f82e45feea42c2c751a090353)
(br 185
(pk 9 30 0x6a1ab5a8d8e1ae0806f2af1efbe7d61406618b59f1ea08582d9dfa5d13e055ecf41c6243d79392ea88d582670b4e9ec537cdf1601aa2e914c9c975fa8aaf3d35814b5754ea5c8280cc3db01c1763a74e402eec2bc9747fa2ff1ab3c1a81c13abd5533c540705f86a3b3900e78059cea2d5e0da74f52215294c8ed9a72735e5fe6b1b4d5821dbd76d46fd2ea1151c75c7338826a01aa7a169b0d7fcdb5563b3cb730cf4d6367500eda9ce52a1faf07b8d817736520b3d7960aaa29ad8e9f25341784aa3575565339e9462ca39f22e3a0d855e5ed472e9cafd01eeca3a8128cd476c10b51db63ade8a4e3eaa387e7cba399d2a8d4d6416dc62c13d4c9754775cf02a0645fa6fb1d17e72a29140661b4d2dd2b8d52a7d5187db7af31c6a914ea8dfacf51c2a0382fc6faadc6f30f8ecd636a2c706fa904eb3eaf36d9d46a39e975fa84515c291ab599cf42c02ab63986a301c827afd2ebb8a5d43e9d617ecfa8ec26cf64f)
(br 252
(br 125
(pk 8 29 0x1aaddbec73952a3b0b2d4ee99bd403036d81b02518ab4b3ba22432437d658cd52a6d9da1138fa3156f843bfb6b7ed34dd4ae8517dd40befcbf218ed229502a2ecd1d90aed4bb2f4ae852db3c86c236da0b0ce2b463b7e90351e79b29f722950db1d3d8363e291abab09f726831af3ceaee4b8d507fefd3ecfb9f17d46178c67dd549b0bf59e4643cbaa216776ac0700a0836d885ae7b2794d24c3)
(br 24
(pk 7 26 0x679224f43caf6357fb1c17421af5494e8961393cce353d395448582aeb16f507ca5b5d3a9f19e05aedf00a0a8eab2798603bba4e136c071db620b60a7c3d6a379a44769d75938879b1fd36f7dd46a95dc85a15562fa443e1b49156a3c292775470b75cf6b986197ea54d8a9126e52e92196bbf4d8aac2e88ff63a7555e6fd4a9b14973ee67ae8daa667e7b)
(pk 9 38 0x91c3c42cd6afd0b8edaefa394269b035127296e5b4a804db6714f636db77d3a1b49639b7d40d8b939566a67858eda5876e5c74602e2c365a93db3dfa9d67525461acce9f2d55e11501bc281a8d56074b00b6dee9f4c9755688ecf6c72468e4f2d402163ef57d6d77e8b551cc367b278fad882eac6a950ca4829035301c6197e823ab09d4b54fbac4b4b8daea3530e4dee79904d946a3e03bf4ba53279b167b51c1e75157ef09e85a5d2a017d01cc3299b167b55d11eff637d8ea3237eb6d04dd452d25ca8e611b41adf9bf22d7037f72b8abfbcbcfb1f3653a85f11aaa5f8a596ee50695cd95221b490f9f62cb569a6e864c367b4a94cab6c54804dbdf365008d9d4d4822d40730cc23e05c0adf93d3e9d01dfa92fa719105bba67e7b1c9d8a3e78ed6c4e3452a55a99567749e531a8548905f82e28f7d8e0bff6848f66cab7e019167a153afd72d352b9ba9b21864a385d465b6fbeb3d86a3e396c4d75314ced252a65)))
(br 228
(pk 5 27 0xb7e3b69a09d828517d9780ecf36b8d9a436991ede6dbbe114ea09a44a655a09beb6c8240e8e1b)
(br 36
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 106
(pk 0 0 0x0)
(br 92
(pk 0 0 0x0)
(br 122
(pk 0 0 0x0)
(br 125
(br 167
(pk 0 0 0x0)
(br 264
(pk 7 25 0x334eb469b295b9b2a89175bf6fb91cd38cf36ff41bb13eeed3de0e294f96aa9ae6a4b3ef2f69a63cae6e9f6c72ea9f6a7d8b17cea76db3ee44237520805caaa6c13974022cb5b68432638f8769b751ab34e4c33745f51864879773dfa95)
(pk 9 32 0x1adaff60be5efd2e8be3bab51823d7728aa053d9eece01a2165a95c86db69a953750340661904011ad57fa8a4c2cb5fa01c216bb6775d46b816da119e044f78edb39614a85dc2649c6b4627fabad45a9d59c2e7dd53a8b05f6d2b90d2ad346b5fa73a0330e63d85590fd91283639cab7e81b2f69a6eba86501986956fa9131ec082fc07e9f1ceb393590f1c9a86a718d8ed07fe20b75b60de7970f7511216facb451fb2de336a0330c82a74db6d0975fa67e147b36505a8151905b6eb227fba8d467812ae3a0de681a6d9a618d9d5b784a268c1aefa8cc32099d2fcb570f21eea2a1aba9d47c15a3418059c0ad1b1c76956787c8c2c2d76d53424cd4b45d2a1f63a8c6c812d3ca770edafd8a890f4f929ac471c7f621174285b1d06cd6106d8e42c22fa8c3e95772f6fd2ea110ebf6638d96c351f3ad069b47b1c96b6ceb79a5fa6d09cafd3ef08050c63ef9b48346d35979b29bf221125b4991c3cdd30ce55bf36569a3b6f8b86adb1daadd53e75a37f908046d3551bad5638eb8e2f9cb3c3ec2a3231579ea363a7cdfea014db39858e8387d32a366b64b487a7c8c94d1e5165d395fa8452b765)))
(br 205
(pk 8 27 0x8d7d401a4cea357b8eddcce7a619044e9b4b521807cd223b22b9050198693b60b0dffb1751a75fa16d77205f803406933d30d483b519046a112a2b4db9348ba8838ee585369272bf6eca95274f515e6ab1dbfd3efd2ea23809b45bcd3ae30fa8a4b1c7663f50c7dfea928ae80d4661904022a3955bcdd4326ea90d50c16ebee63c83bea0114b1ab0abde66ca416bb9005cf1a6d24e57edd9402356d9864130b3974f53e8a77417e953b40239db559e646d953806bc8524d63979bdc326ea54f54915cbb9e00546e7dd2665bace816a0526e4bdb11cfb6fb1c5f4960a8d3e9d49a55d6186753e078144705ba96be51c85bdc15447942d8ea34a9baa4022ad93cceb0db1d2546154a9cb7653b42d3d395d7085b11def9efd2ea11)
(pk 8 27 0x206729ef51b395261560aa814f6ac6a2f652170eb15cf3a855460a8b8763e1ad5721a8a5d7c605f146b3a7505c57dc57fe679bb96aa8d458df22bdd82cf722e54d0da75031dbaed84eede1188ed3ea25a7a8bae050198607c0a098f21182e4d541b398a01facc3209753e673d4a9d4d42a36c0ba8b5406618e68cea76291524dd570f3d4f8a4d402765d457e9cb76500d154b3b4176d90514eaf46a5dcf3ba0bf1bf849388ceeba81f02b5ca8d019eff585475d100a0881fd8eaeb48eda7c76977b86b8175775e555c9f68ae3dfad4680c0282da61872c4c467a5bf69f756b8652aa49f3d15604ee92db4fe100616671c9a8f7fb6da753e7a5a0bd19f72e16d70ca55498726fd2ea11))))))))))))))))
(br 222
(pk 7 20 0x3f886a6bd60124ecf7154547279ecb8a6d7c2aca21adc43ea6fba994e2413e982a67173559848d15e63ba9e3549cd77a614ef5cfc3876c9e77452d277524eeaf302a2c1c83bad2e1c27d689873d8854d47109cd46b5255e2c7d1f70edcde3f)
(br 228
(pk 9 31 0x15fbee55fb6e5330d01acd5f01c6a4f209d896b365abc36618afdfc8c9e411a9eb1dbf563688188cedc8ca61b5d255e1b6390432dfc11fc773a1fe06a5461b436ad488ee317b198be5792c76b2f65b6bd547156fe41c25b0e7aa75a6a45463afdc0ca4fb1b3a9fda686d8f8ae55edc9eaff888cc323c2a37e9d3693d44a8cfadf38d7686c5efa9e80e765b116adf69d63b7cb67a038d4a75c8aa61951f1ce0e4839c9df565e5b07bd7b42b094a74b1aca52a64f6bbbd9ad30ba0d2292af0d904dd79a7546c72d865beea4fbbc2e7f0c93de6dba486ca6e6a3fb89edb81e527330d4765e6e865449058eb3752da8f3c289794b460859dbfa65352656a390572582cc612e7c75fd06dccfd9f970e5cc5f1d896da86d5fefbecf4e8062a69cb5ec757356f335e5d3a91148b8ecb603beae46a911bbccfac3be9ed9e9e482a375a83dadc3ee1393995341ed97accab61904e56b8ecb714e06a3864b63363b7dd50cde3f)
(br 200
(pk 6 28 0x395a6377facd22c141c569a95c36190f9778ae9f5da03a8e6727b6cb4e3c90d476da44b504a67d65e55cbf61)
(br 234
(br 165
(pk 1 0 0x32f)
(br 160
(pk 2 1 0xc87b)
(br 220
(br 164
(pk 0 0 0x0)
(br 158
(pk 0 0 0x0)
(br 60
(pk 6 26 0xbbf413a4bcdbec701c9f2b9bd271f864dd1dba9de9d35ff566cf49279571cdd0ca7b1a9bed73f8648292e642280c4151c9eea19819b2adf81f7235378fc7642280d9e926627b91)
(pk 9 33 0x167bfd5ee316796e6d0576b85401352679a9675f1b76ceb37eec39b6d4499fae651731d0503fb1becd733eeeda6adfa06911f9bf8f36531dbe6663c80bfb4f60bf06ec7df69a911f9bc7605fa034575d9431eede6bb4dd4287c82b367a57737540d6fcfb3b0dd0369b6e44df05fa752584c0beb8ec6eaf02a6506925a63ca6cb1488735b8ed247c9ea3accfb4369ab7e95d0302fcdd0f63fc5d765123e75af69a819ee66920be79bc7eb7e7555b6df58fc0740676431d7ee8832a8bff7dba6ca91144ef9bc7ed3504d6fcd94b7520dfede61f491071da6a4515c9ebb28df31f5d9e3b5bf27b9baa752584c1dfda7380e351f93cdadb35d6e52d352295c866ea06415bf0f68445996e5aabe47a09b4d5bf1d8cdd522a242f2a5b7be553b19b1dd539c469ecdea393c7e6fae1eeaa3f6df5175aa09b4d7598f6b7e3b4ae9ce5babe9291279bc7f5603a033ed04d942d48291008fa4b1d01a2baeca15aefacda6854134aebb5763727a8e3b4e87dfe6cab7e9167baa4b09893d596e41490f66f82fc451c23be376787d04da69aeb722e3a577f80e3f753f6f255d7cd952280c93b7cde038fca5d4b55bf37ecc63eb8fd04d6fc3da493d0890d037219))))
(br 240
(pk 7 24 0xa73dcaea3a45c7b6c2e0da95daf663ff6397d94b6d448a58270d9cd22c78196c73274936c645b40d2ba08e6176e8db6d1a9056e35f516bf67a3f27a8eab2949cb64135f1cb337e9b1b73db4d0c97683b15d4496c324163cae2de441f7d998b70df531dbbe63a85c3692191f5aa3)
(br 276
(pk 0 0 0x0)
(br 36
(pk 1 0 0x5eb)
(br 60
(pk 8 29 0x3cca4e5b6d727a75474887c8f675b328ef589ec5c2bfb30b90a75fa1b67b5db615fb23d9bac264227da0a033abe83c800e893cdba3b28c5b4f61761316ccc845019f682397d2f60e68d9a5eb170da759ff67d99908a03209f78f3650e5f4eb66422014137eb2a8e4fd19d615ee07fed8e92a30d974073b28734bfd8e6ea7a83a8ef7f320a04c3c3fedfa5b5da83a8ea34e97511d47d4653d57c071a93d476bb6c82b37b8032945715facc9ed3a416bfdb0997aca5467aa393c82448e43c81ffb2142cb6f75dbe6a397b1f6a3491b85dcf8f28f9e6f95c7e2cfed4751c0dd6a1937d2e42280cfa417fa7d553203b6d471a9e9bc9e3fbb)
(br 202
(pk 0 0 0x0)
(br 175
(pk 7 36 0x7337d1efed4acd449bdb64f51dae5b1f9e1e03a03208a9b463ed4912759116e765182fd6fd5f1cd84c1f6d36569a2dd0cfb1716df41bf66da4123c2a3b2d96b5db7f77acfb8198f27d9f62dd8afd401a4eb7ea3d7e6136ba068ae03f44f56b83caa96d7680e939b2b4d35d6e43422eb5)
(br 252
(pk 7 21 0x1b0bf36d9ac85ee3b67a063329fb79b4c11d9a0fe3a06bb5472d9ba9d4951deb2cd0dd6a7506eec653ac9cfbfd219d68c7e6f3f459f79e42759d492f60f22ef7d447e6f3e9f6ea5b2d37a48b40f8f)
(br 264
(pk 6 23 0x176165bbe589672bf9b8f57c2e15fb49cfbbd6cf27a8e6fafcfbdb6b98f27d85bd7e58f5679bc7e6cad3417e6fa89422eb540cdd)
(br 24
(pk 6 13 0x7da89bd61f1d8ccfa49d03377add8ed9ee3c1e465378fd265736569a5eb488ed3acf51aad8e5887d6e43)
(pk 9 29 0x527d81fea76f736569a6ef99d40bf5eb279edd98f20a7eef58efcc626eaf5a06b341db2425bd4654e97511c52eaf72242bf3b7e85d4e32fd9f4c793efdcea0bf40da69bedd3edd576449aeb68130a46bea7af7f33edd49e7b760f62fd8cad941a4a7511c12ff7e632c2bdc891d7ddfa8a920a79ad4cc440efa80fe6f73aa8e9f3d2ea2dd873fb10fea6eaed050b7fb3a9ea17cc175b37576a0639ad4098ea766117b8cabb5032d9bb067537eecfb32a485e20ff6329eb05267db239c98fb735d9f7fe9d493b28659e4bb5e40751d251414b62255cc8a57ac96769e686eb50bb79b9fdbae780ed2ea35db5d6e95fcd5f0bacfed032d80e355593cdda26f1f807fad7fda74aae6d90b7bd6c751755655541c86d9204ddcfbeb52d37a48b0a4efdf1d9e1e03a0320aed51d47e61723d8fb63b34b72151a4aed73bd66cad34f36e9f41dfd858a58c4fa6f5787d07bb3ee0639a19aeeab639f5a98f27d96ea31985cfaf767a064336569aeb56b96c00cb736569a5b526f1f9ba0bf2f60f27d8856ecf3ee065b62b9763b90bfc6e92e67dcf22efee7acfb992d8898ea385378ff8f)))))))))))))
(br 240
(pk 8 28 0x20619b9967b79f76fe3f94e5e6d10edfa4a443693bab0b1d4496e2dccbfcce486b7e330f56eea6fab69a7dcae559d8fd76cf63e95374b61d95697efe2dc7cbb3749279c25b103fb67b1b228d4db449678fae3098ee8e190b4e5e63ed343281bfcd74292c23f49cb763a8e6e96d22ea8233887a062087c5aad15c9486d860ff9e92c2b7e47b48b1cfb81b098f0fa24db3b2da54dd75378fd2737e40c66a6a3)
(br 36
(pk 1 0 0x103)
(br 160
(pk 2 2 0x9522bb2f)
(br 60
(pk 8 32 0xdfbd6517d40d44b96b9be8245736575aa09b6c4f722399e5853a47b0de5ea34a9e66fb9006af969e8d4072ce796d8dfb3c26f8acae4a8cd461b638ffae6bbd0fdd8b3d7b5197ac0367a79ea0da8dba2090aed8ecf6123ceb4eaf5c9cde3ee06bd69549c633742acbcde479ad3c9f40f3d6b87c84501b6d5f30c073b1f8fa9e498ee8e5d8c8dbbd6b637cdf852da79fb3ef0b1ce639f3c76ea953748450198681a8c6fe3879ad5b6a53504cc7963a06787b3c845019863b4f25b4ab9378fd6220dbf)
(br 252
(br 250
(pk 6 22 0xfb3b3efcd9a75c731c769b1addb4cfb171df3d25466f1fb3faa1329d608ecd5ce857f86f22953ececb60be3a4a8c7f05fb90ee74ea19bad6fdaec470fa759e5d1fe151c9e19)
(br 185
(pk 5 19 0xe4866755679e85873d5dc7a762dd6d3cb8cfe5d3a858d533faff1fa74deeb5)
(br 202
(pk 0 0 0x0)
(br 48
(pk 7 31 0xcbc3514b936db5fa2e374de5e1f15365de6913ea8d2b9ee3662bc2877eb67be9e4fedf611bb1dde1f494bb3cc359a790d8b9b29f52b9dd4eb15cdb33d73ed0cfb3b4a8b77b9e6761db967904eb66c573f9b2a7951a4486953ec0c9ea39d4c214806e53aa398f27d8f9f72ea9a759e59e6f1f90c76774369558adf85adb0b85bf804cfa818eca4e4b74aa8d8eea93f5a98ed75b)
(br 106
(pk 0 0 0x0)
(br 122
(pk 0 0 0x0)
(br 242
(pk 0 0 0x0)
(br 260
(pk 2 1 0x103fb)
(br 165
(pk 6 20 0x1d52726ef8e1769a3349cda7d7231fef2f0d454ea00c7cdf2f639d76239af3a07fef3c1f9e458b7d0cba3f)
(br 105
(pk 7 21 0xf2bbfdaa96a792113ec7c45fbd72e9be7dbbfe9f7067defb1dcbcc0ab312f41975795186fdcfb759b24546952db3d8e1b5883c9be7dbab65dcbd9f675776ca8cee908a7905f895e8da6953eb3d8e1b2daccdfd7e3d3a926f)
(br 95
(pk 5 12 0x76df28d4fdba8a477ea6e7d82fd243b752da487d08a75caacde3f)
(br 80
(pk 6 27 0x761f9e5cef8fd0a6f7f915de63b36523db04839786d22929d519f486951e7be6cac574f32bb4d0edba51ac43eeff1e5b)
(br 50
(pk 0 0 0x0)
(br 85
(pk 6 18 0x933551af212e7d2e4133a4eaad737f6cfdc103ff6a306fabf4b661887e0ad1d5569e5568951a4e03a55b6c15996d089e9bc7e5d)
(pk 9 28 0x7db3fec6adb29c3c655198ea34ab6d48fcde7dba9d6b536a9ad74531e53ae4dd2d9d58e1b1f9eb4d3ece4853235378fcf6c692cf2d9af7460392e4ba92e85e3b9f7265d4ca0d2463233d378feaceb3be6399f6df51e5e9d375060f8cffb734f27db9378fcb4afc9c54da33d4ef983bfbd72d98f25d85f82cca7ed3ca6d535ae8a63c96c65729d2c635208b5ac75d199db6f74e9744221ea7dad2db3d469d2ec53ec2a178c65d23379e8ffcc31d4b94f21b1d96cfb58a7439fd9f60df53d69be6c474e96c2e3ed72ec2ffeca077357241734b92697f3358e6ea990da8d248cdfdb609e8fcde7dba93d90896d82a301cf569d417ec3c3ed8e1751a4ee5369d54d16e7ef51a9b2a743e5aa349fcc58999f52a433742256cc7902fd3cb5d978f3fb32f6f85c13b986d463b219f52a1cfdcae6e873f7032dc2fda6a04d8ee47c36819bc76513467d998fcafc9c867d1cdba9569a5bb5cc793ecc70defa4ec151a114eaa68fbcbe796bd817e5b2f60f27da8d8e953e86d8ae5b6ba778f25cfb7551a4e95494ea28d5cb5d3c9f6863987dae939d9f6728a9d2df1e7de79be0266f05)))))))))))))))
(br 202
(pk 0 0 0x0)
(br 106
(pk 0 0 0x0)
(br 122
(pk 0 0 0x0)
(br 264
(pk 8 25 0x5bf9af58ca938bda791ab3d67d4fb368b1ea6faacb41e45ed0742920fc8b99f62ea33eb4d4a9f615ff1e4fa1f1aefb1d3cf567cae6e876f716ec71da486dccdf95c39ef98fe663a086e2239d137dbaa34ae5e49f8f378fc15fd4eaeeaa5a93b8f2c77d7adb69dfb17b2115bf3ef5d3cb4d75aa54dd1762e1f37b3d223b490da8d2b978b25f98eb70fa453a8383b2df7f5ecfb9e504daeb7e0ccb15e411dfe377efda75073ad8f8ae22fd8ba8cfa6ca0a563448fcb741c51fdebd9b2a09a795bf95da6a55d6a2cf7c2e6f57c6a039be1549639d22a47eea6aa5d6a315e4ebfb79b4d4da5759a4524ee8eead04c0befacd769d69e52bbad504c8f6d35229b1d8fe0680c826feda8d2b97b9)
(br 276
(pk 9 35 0x25d032dc6bbebd658b4b71b6d5348f6eb50afda796b83beaa32c50a9e43e7dbb3ef3cde3f30a1a55a69d5ba34dc63bfb4f2b7e912c4a71f38e8cfb1707e6c669521b4d35dba1f6ee1bf36ba79617ca9bcbc45fb936c9f6cbdc78ca9575aa3bad37a48b3aad863adc36916b87d5342cebf0ffd8b7588bdb5de622458c8b15d2ff5ed6fd3cbad4a245c666ca02ef7fb0ca178e850fb0b3d534fb9e4de3f6bd88957cd94eacf61915bf3eced2437979f686d352a6b9535ba6bdadb98355b9d4eab76db5c7e9391c3d8ae519127dcbfd7b4134f22de4475a24cc2eb7e211df16aaf42b1c026e3f15cb15da75a792dd7acdfdb3ba3f527f7aeaf93cc89be171fbf66dd7b6b9af7223f4f67d9d9af600995b569b11c62296bb4daed3ad7ac6a9e4cc76038fcb757daf034066fa0a09adfe5e7dbea54865b36569a36f5ab9)
(br 165
(pk 8 23 0x1d77ca4ca6a17e9e50a0bcf14bace8a511c0ffd9d5d644877df2d5190544a17e9e64e1f62e753c83f8eb7e6ea065b6f90aea2f6a3199629e42a8890dd63b96a8c822f69e486cbe4e768eb3adf2f5968550bf2194badd6a05ce9d65bcbcdf33e74df16f541dd6a9e42acbc86eb15fbe2f69e486cbe4e76929a5ac11a88d54823adb42a296bd6db11cebb45efed3cb5dd6a7db7ce6a32de5e7d88dd43eaca296239c4bcfb2f69e525aeeb507dbe9d5196f2f2535c97588e3f)
(br 175
(pk 9 36 0x1af74548c5142e0aedb0aabeb749d9e411afdaed71e53a9b16e3e2de7910339a792dfa9d8b749d2fdd64504ccb2f3d56c2268c2afec5db571e3290504d3c8b73b798a68942aed41d3ad70f96ca268f15d6fca2475f551aed6d53a83a792d9dd5bf49ccc51756da0ff6fa15fefa65b516bac6b97ef3565623aed51b5dee774113d5ae59d7e335da1701d4a09aa68fd7b8d7ecdf1f6b9232fcb67dac75ed3ca740336b7f2ba54866cad35d6a07db7f61abab1d5525ac17c533cdf8afd37d0a4b11dcc6fa157a54fb1f5dac473ad9a173eff4fbcf49230c7df4a97b3eebcdfdb4ea288e766ab2a09b11ec099d5beaabca75b6c4745053edd4166aff5e5146b6390a4b995ecf7e85cd742ea9246756fa75b6c4745053b298e820d72f727f61958ffada9f7e6bb588e7dbad9a9d3eef27dd510a2b1d9ac4773157ec2d88e8a0a7da0cf586adf9b15ecf63a55b63554d4902eb7639d6315f7cd948f703512826b7e58a54b7af69e4fb4125e3f37817b2bd8e43c5740d32dabccfd3b05ef7e29d694d75aaf5b5feceb5da9b54d1075ed3c8b76f9d6838fcb505f6cb680d6a8f2f)
(pk 9 29 0x79e3f53dbb1b85d66e3cec8582aa7a413ba14dd0b96aa68cc3edb1a857ed9e9e4b6d73ab1d32c472ebf46a7d98f2e939ba9569a5b8dd27ccbd6651123cfed2ebb228ecdd24eabd658d19d49676866ebfdbae783c81f40da6cf2a34ab7cdd4bf7b949ee7d9dadfb5c3e9e4fbcf54d6bd96cbd98e4befa578f732ad0cc72c43eebd6a1d52e76329d68d67f6e3c8468867f51da79f36b9761985daf65ec36cd63a8d244a688b8e5a679bab296e350da8d27ccfb9b2eb11c2dfbfd730ec3bab75428dffb1abaf9a033cd9e952dd99f682a3888f3fb67a19f7c786790b9b5c82d32c55e9dfbf714baabe03a031aa8d57472f378fc731bebbfb4e9f6eb7caa9a4e83ee34ef990b11c5edee5dbac9783be5d7b15ff74e7bc18ea73fb4e92f1bf566db2368f7a986af8d4071faae89f618eeca3d4e3e5f8860c0a75993eea9f736d9772d37a48b)))))))))))))))))))
(br 60
(br 112
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 204
(br 73
(pk 8 28 0x55e6c5899ee1755966b2eb643aa2011a9dd2e6b6ca8dca7c03262bdd7d14f4db1bee48db27a8a9f4ba951c9e25f80b99c709e93cf7bb2eeb2c1861e22d470aa8d59444a4e4bc728281f2d7a954f42c82224d94b6d727a8e76750b92b3a4ee100b08a8e4d49d91389ea4eea85fa4fd193d25640215005cd3aa35dbe56c9ea5d2712c2ddd24d611d1dd73cbb531e8d52402d69f49a8e4f99)
(pk 9 30 0x4dfa30a93c845b76c804526aea759b5e46e018aaa0f9bf46eae3d227756834eaed9416d93dc82ccf5a771b86e8e0f85856a584fd9366442abb9ad0bf7fb6a67e23e715271149df3cfa9f6d99cf46a164f2dc9ba9af7466cbabac75a7993e10845bf4141bc897dac2f7fe15390abf894af2b34b82d9d9c3d3eaa2c9a82f65b63b49cf49e0f37db21f05a81c27a59f5291a93e88ef798ed22fd616b1b9dc2ce786dbed7351176546f77eb9228d41bf74b97587fc5a84d91c8fbbc854e018a77931dd462d24d951b3a7c59817198642005d68afd49d2f21100c2fd3e42478a8c66757ca5248c678742cee3e928259f56d93dcc527a57c50d70a7c8267037bfd4af16db27a8f760b059aa8d9e411d9cb6cd952f8a4f7551e74d72c9ae3ec2afd3a97ed2db6d6a3953))
(br 210
(pk 9 32 0xea974f85c4b03e4fbea20497150ce052e1769600db6d70ca54ee8d42b5f85abad2f01b57a5d3e42ff0b896abbe0435154ab6908a034e87db70d9a2e5b6bc975a5a4e9f7fbf485be7a3563baa8d0491244768e3aa4d037249c9de22d25be560634980792d73ad3dc8cf2846ee9f022a775ae63c2c2d76c8443e1ff463533b6e915a16db0f8073d55fac70ea0baa0338c0d25cc518d5b24f69f3654526b5962a9d2114066b53d4b85a06db3bad70fbaa8ea4bb03e82e4ce1b6183cb46eae5b71c85ef6d036238b87c359d21140603fc45ecd267e96a35bf6b9ea4edf754130c213bbcd068e274087d4816046c9fc739708b181388f86a11246993380709cacf0bb981e2d933599c031697a7c5a8ace1f5e4220100b96128c9a7e17e009ddcc769fd96d986ecf5d454d7b11ef4b3bb4c2eaf6f85a06d5cc7ce7004cf0bd3e9373658ab657616db1126b549dd46b5f9d6743b8135b6d3275b4d5e5d49859e9bfd53e019d33d261675a7f0b693aee8af03aefd497d0d7030393c3b53)
(br 216
(br 28
(pk 7 24 0x31c3e053a211a88cd6a85fa5c59558e451a8b6ba074bcf6cc8443945c8e355db6526cd3e6b552d3d7d30c23077898f49d3e3538d548b1cf4b504a61f647667a93a746a9f2d3bad752d2d39c9338949dd0b3eeca741f3529aecf4c347b6d46ea4f)
(pk 9 43 0x294d1fbd69d51cf41ce7d41c73b5ecc301c6adb23db5cdd2c504d6fc32cbca9a952d86d8e91d84d032975512df4f2728b1a157b0ae742b8804eb847c711f2da061b07dca924293cf3ab8b6d681f93a66754701edfc8f7565e6eb6e952d8ad036f86e4422b94827b678e052d41f08d16c6354e76cd4b2982d64f460692c504c32c70db4b2da4f8e74ea8e91ca6c26819e8d407297551280dbea34f272b1e49e0f83fbe6b50d9b30fa4cb42c84560ae04633d2cd46354ba3d85ca80cb34f66cd7eaf83e97453d15baaedf4c3108fa88bcc6ea769acca5f5e3e02ce1e6b502a7ccebb451ab4b3d7549d8ea34118f0fce7008d5167402ea39b8986a3752318d14f55f02d8c61cfa3812cb789cd270288c6aa248f751bdb03ec757aaa7f7c633d15b3da591e5ae29e432775aedb0b5a3986a49e6da980601294fa28140f57eaf91edb2d3d4ea8945546a4138ed9ccb5242cea58740abf23c87bb8b148d53a8a0557cb4a5e8f20b6dc801f535dad4750253b277417472794c89))
(br 182
(pk 7 20 0xfb5c09e6a303c17b21d362b4f456a315a177a9d5e927718cdfaa7a46010fa8ebe6beda8e22af2a30239d7d441da39c4fb730b5183b472d93a16d894656aa8251050c7eff57240c0e20edcaf23c0751cee7aea9fbb186a64f)
(br 161
(pk 8 28 0x308cd8e04236d9dd2efaaf98606711d7855f4bc1cd77a8a5a80cc33eca5e47bbabcd6aa01a738d4e3630d5e1e225152e7a3e823d309aa285ec80be3e9557bbd15c035d941ed27b7005b7cc388b772157abe9b6c8151674072753c166b57dd88216af07b454aaee8e0037f03ccbc2c44a9d6695a3b6c0fa08e326da2f8890291816045a3ee6104036c45adbaa0fc9d3a16d1e280e3527b9518177f0065b35aa743e54b51d467940a6b2d6c984b552c32d781b3879ad58e727b94b3422057ec9e9ec7f0f60ac9c00db12560330d44a92cfa89ebb53)
(pk 9 28 0x1a6efdc3ec2e6007e67bf13d1583940af29cef7b34500b9a4e454221230c66a1ddaa911aed8851e3b88d967a8a93d7c57b21518155ed9932780ea39c49bd939a8d6a48b1e766a34c82d1532db3dbb6dc563fe10b581986a3a903efe93d12ccbbf7176f32d5787f7d52d3b116115889ea4bb354c005dd9d5e936da4b64af5a2c022a01972ccfe61a901c2d17471845b6c17ae6a4f30d12cc2fa8cea64b187ec526d77579faf2aec779b0f93c8292f460fabe65b20b5397ecee25e6b9a80edb4cc9a752408f7c3ff69eb12f4ea6c0a4149ffca3790b56b001984dfc6aa302a76a8ef4707c398fbbf0f10039117b492163bddfa825b07f7c00db32e520ac9c2d68c413501db6b49e07d466b2d7a8e6b335aa17e83a5cd6bb3edbe6b5526d05eda755482ea3bc08f805beaf9f6a42dd58e011f5d8e7469d208d515c9e0ba39120da46e225b1ca66b406619f4dfa32d756da740327b624da739b4ee90401abe54b156d8c26d88d5d4d95a97e0551e2b9))))))))
(br 54
(br 119
(pk 0 0 0x0)
(br 112
(pk 0 0 0x0)
(br 204
(pk 9 29 0x1bfd4023e37c7ce21d06a9d55664f3d118d5d4bb9e67c899b466cbacd793e11847c77cd15a7c84d9ef05d1dc6930a10b6f093ca5c7b707fdc2cd18421796bbdac0f30c4796bce4c8223754c8b4373c2ccf0f90835d5dc9e9f497319ea32096dcde680d5fbeb30d5f27835476dcec0d5328c3e1530d1caf3640a951364d55f126478128d6ba8d5cc1d16008fa8d4777007643e354975aa0cfc2cbd4fc54759a8a2b6e71af6d5247d272d8d5d5041adb279c48251ebd24b6ea1f51b7c9e7642a9b9f3753b946f2a45fa1b298dddeaf6157d797f8140f2086ec2ce3bbd6d9a9a1a4f51c5981161e81994fdd99e673d1b74bcce7a92717716a38a3f11a9ea951947d53f3a0b1dea93a766fb9623b571de454614ba8dfbbf4023b8b8ec1aff5e53a7a4f20a1491eb6dee33f500b9af1270216ba3368c2e1b496106b59d5462a812584635164bf3b9336c14795846a9d37522832bda4abcd6050d5040f068ef4727bae782d4c57b3acbf399cbf59a3751b6e3595ed2afd06ac95549e657bff0294e2944166a3b51c1a1ab9ba815265327cc8773f63)
(br 210
(br 160
(pk 3 6 0x20ecd359699db60d)
(br 216
(pk 6 31 0x1d047c17a66e9eb8d3a20d1cd342522df6c63d9fd40d2b05c8911cf07daf8aaa7515a59487ad70f394b740d04c565b6b835276dbab7c6afd217257caa4927c724f464f)
(br 190
(pk 6 18 0x67804b76d494e949dd3976c82a30f9cc859e433599eee2183cf409ca6180505443482eb672a9cc300a08065f87d04ceeb91575054edbe0d)
(br 240
(pk 7 19 0x552299c57b94fcbf335cc2e25fb9425db4d81f108f2cf7c46a5b9074b058d64e9235e3927c20db896e41db5188a230205c0b9005cd2fc3e7749aa5190d6b92d51cc3394b64330d18472fc3e01afd11d2a0de3946767a0d1505a444b4f75)
(br 200
(pk 0 0 0x0)
(br 252
(pk 9 34 0x1dd07770db1d469d12c3e9385760b93806f25594b580504ce7dc54fa0cd2c6fe1db5120bdd7933a2a7e6c026151775e4820fbd4fa4e6407069f61b1a8ed274a80e0d6b85b6d9ed6817e36dc8ee6deb9ac3e673d49c2529f02fcb52a03835088e5762f82f8e91490568d2a05fed8e955187cb634e78ecca06cd514ce9f2d03cf5271d835ee17e60501d177721ea2ff0fbdcce9348a8d8e423b00bfd85b2724611c525757b028056a7d24070698f733baa393c67963059eb68b91e40bcc86914ab1d3a1f30c1f413ba3dbb5184691a38d76111d50b31e41714f9e9dd0281f56489f40e0b8693cbb51d567639beb1eb1b4466ca0d06e5763a8c3d6354aa9009d6edf419c260d170099f4764f4aa8e77524869163a8ca6072fc57b1e42d2dc796e7348a759e7d51f5)
(br 106
(pk 0 0 0x0)
(br 122
(pk 0 0 0x0)
(br 50
(pk 0 0 0x0)
(br 264
(pk 7 27 0xbb027d7ea45e6c751a4bfcd65a9f45119046d355101c1a52d2cdf1a96b653a2faec15a3490fb902c5db2926b0690514b5460a9ae7a541f3b0ee2e914a87d46415163909271a95ec0b14ce3b494f98e01cf02b6584e5469f492300ad127d76ca8cc32d491603834c7b983e3523cf5)
(br 276
(pk 7 24 0x2eacd4e9b29ba00c827296e7d48bf54692c736f5c1a0380454021b2e8c46afd14b4979a8cf42b9e010088d04da69b296ee59edb6ea16a52a011f0155a28ecfa0d418bb34356b2d4fbfd2a9135f1d4628810091a7c6a80c0a2596a0d366714c98345449811a9ad360172ff2bd814b4ce9551a7fdce57e98f497573)
(pk 9 27 0x5ce546c73cced9e25b1e9f3d554c83b8bedeb8540706a0cb445bb639ea7c07498350657b2d79baa8d24ca67914b41a2372956dba85a93a8f81436f7c2a2e01912e9b64b4eba805be366be3a7d24023e010a8d4360bad8b4bea74dabd24356b0688dd73d88e72e1aa2a46054cb6536bb33837b6cd4f9682a6a01917e807086b4608f089693008b30cbf00c52d2bd80688afc543f8e43dfae4350fbcd46c7668ec0f00a110b94d835938a1a9f7b6f7418066d322302d52d21f9e9203834c7bab982c6b8baaf3029ad269f36d6beb30c93353d011aa4d46eeaf7ca233ca056ca6c8524d76b00adcf009d8e6166ca355c3d263691af2e544231a85a9754a80e0d42205f8610d5ccb43eb75da88131e5291518358aeea6ea5486399032af7c825ba573ebcce4863b2dd724ec7a894835d439da69b2e7b))))))))))))
(br 216
(pk 9 29 0x1365ab36b8dc6adb58dcd85474eabd273c2ef8e7a4a7547f77549c33c0b999f842d7311a7da69d1ba481eea8271914a8e6b72bf6ef31ceec5af4cfa38f823ab532d9af8edf510c3c4cc3e450288404af7b207e796dbe01b301f2722e70f00a08e5ea29c735a9ee8a07ba9ad26054c836c66bce710d14e356ea0520834b4073b402ab07fa84754dffd21490b78e780ec7a5e65e6a2f356a66bed88522c7579dd8532931aa8bace9792f2b68fd43a1eb02a649ecb401a73a453aab6dcee98f30dae4101c1a57f476d8d58e5325b938b7dee851bb3ca6ab41c259af3ae2bb37f1d39dd5b729d50cf84f5369d29d78df63815594d36011f72579c446ab2991e7aef3207ddd560c29df3badba543653308aca7368442218bb257d1c0a14772d9413b9e8d41aaf8dce28f06d08158e532949db6eab52459d68c534f)
(br 222
(pk 8 27 0x7deb8cd2a0d5186cb64f51c0bf3c3d273ba613cbc1f38e11a43fe5e0e71a73d8e1b40d276fa8cb67d4acbf2dc71639dcd270f63cd2adb30d85465b93dcc1b9ec5ba4f7ac47bdc043e6ea544661a775c6a0141cf0827d022df0a55b6018208fa28d2e79e1605b66d4900cea2b8c29dfb888d7fb8501703ae6d23c8d4e530d030f6a349cee835be5601309a19ee4bfe24f51c56a4e34419cbf4aa99bfd5b7)
(br 240
(pk 8 26 0x2a94b3c8444b7f915ad2621734c8aae5db36ced278cf978d90b3333a0a7c4471da4665eb7896e5b49c1596eaf8b2d06cd4daa0927c7218ec0719c343545ab06adaef3915a8b8805564647904ce9f2d01db6e667b5327eb98e0a6cfefdc72b71d93cc33eead0a432983454e27305aaca524af412300b3916ecaa523b4ce0a990bde101d3e15b085ad055e927ea3e15d1881b6dc9222c368a0d1acec8747)
(br 252
(br 234
(pk 8 24 0x53f77ac1f6df50edaff6a37344524bd83c8dadfe3c75fb259767d9f6761de386d2546e7979b65a844fb16e7a4b346dbb75065f793dc7b3a81fcf63a4b9aed4fc29d688463aa17ff6f2aa90a4de69f2d8302fc3b0dd9e92e73616fdcc90c39aeddda6af03ff6172157908b4d26a702fced0f5aed123f68557a8dc7cd9f7325dcea48b09efeceadf63d7e05f97af3da8e4f21106b6c52c1d647f6db5dabb2da741a4f51f5d4692e40ac253)
(pk 9 34 0x70fdb41da591e47b4ae7d0da4546dac572db1cb1244d25a521b7ee25a09aac0fcbc827d51abf4e71c26a9a0bb696c362a6bf5afd90cfb3b0b6f727b75ab2f6d98f63b5c7681fde78361f51f531e4ee8fbc29541c32903eae4fb833ec3ea349d3a9ff33ec966fcc96ef73aad3ef3cee93d471b547c783c8bd86dfb754ea7eec879ec0bfd7b0d71a7edccd7720faa6a4e077f62969d2da4b95da8c1b9798f20fa4e5b1cb68795dd5e179ad88e93497bd8cfb1bb1d9e92426b1ce4e7ac53069f12f3ee6cb53aa3f32f5b1c667d374b6eb506b5cc79623a4e75859f79790c4b51a770a8e4f3eca40ffd8ecb5461b2de5ea393d08817eeb3c814a60cbf64cd0a6d4135d9232bbf836a4a63f9cc0c4fad7da28f83e52b7519037d2072ac738f5b16e4e45290f9cc36b33af7c209f7883597a06a349d8e5b6fa1839231cd1f881e8a7a4f6bd89ea6939d966a337c6facbf))
(br 160
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 264
(br 175
(pk 8 25 0x1f6ea3566bf5ccfb754507901dae8d1770fa8d9ed94501d246355230e5ff21fb3b44b3580edb003ea9d1ac9a8e0d278fb42771a93d47756ca48b02fc7d51b7cee9b7ae7dcae6dadc17ab01cfb411d8d41aeaa393ea59f68b52d84fbcf2add894d3af9b11d9afd51730a69b7f28b3fb1641069be6aa393e7ac7d8b45516c945fe1f755185a2b6524632351c1a4f79436fed141a4f51ca2756b01c0f658593c1af2b95604db2bb588e97e1a5aedf1a8349ea38ebeaf315f919ad141a4f51dca7ded83cebda7918ff6350ba459eef5da4a8c694a99497914d6429d51aac0720948d5470693e6c6bb7c8d543e0d754927a8e9399029a58edae63c82818580e3506b3d83fd5b67749ea3ad)
(pk 8 23 0x43d4edc7948fb754f8db1d4693ee7d9d43ea38349eef4a8acecb73281597f8ae31ef74f2156bd65177f6ea92ff4fbca3b9096e9f494dc19f7327dad0282cfb3b7515bf4f3059583526db27ba9e6dae3c0a5a84d2e8d25cd8455c283a0cb5b29257e2b4a9dbdcfb523bb09ad4e9fbb0eff7321c7e7f61f159ff76cd1b82b467dc99f7326cad15ae14fa4b9816223ed680277f72dd245aac0751c6aea7dcc977c7954d642834f9e549bcc6aeaa29215ad88815841a4f2582d76a71181e7db5bcc7d20a8db2ab06968d446ee42011d49a8d5584636c918045847562afed466d5203834efdb25fb5c1ad63573753ba58a8e4f49cf))
(br 276
(br 234
(pk 0 0 0x0)
(br 246
(pk 7 27 0x3e81fd8d29d6c96e0d5587d63fdaecc340d04c829d00d59b5ce7908c605f56280ebb0acd49392c52ba7dc98462c1732929f339afb60d12f2d06af639e0f2038342d27640a9b1032d9639ec76d735193d4775)
(pk 9 29 0x57fd482a21be1cf762b3653745aac1aa32f5bea55a696e7da19f68890436912dd560dcbc1e467fd8ad3615fb96ec5721f1e2f60ad76d97e96b1d46922c6ffdfb8d7fbcf4d9941f3ec5beb87cb7978b7d6abd629888af658b7d251151859599e355149a22db494f88d4771ec194a485dff6fd669f7e665f113b29362b444963387fec596eef7e88cd625b11d1525fe9f794cf63a2257b3ec7cb66ea54564bcfb40c36df7fa8cb71bbf59af377a7d253706993656856760d2cfa93dccd711b7c01b35e64d82a46775ae92eb0f8341feafd052dcc760d799dd754ac50af7ee9b28d26eb20b6c73aa45160d757ea76e3d82a9b058cd8e93eefd3de8d3a0d0f8e714dfea473846ff516cba835e533c8546c749669bea757b1de7ee9d3ed05fa2949c514bca0d37fa9d9588e2f60d3f6d76d8af62d070f82de54ea8db20d07facf58a40b811a9dd03d44892ae4e11abd846827d8b05c993bb60d0d7a92f0e605b6bcb652fcd6aac4717b06a4dd6654727853f697eea1f3ba0d6d93d475ae40bf3a87cdd4a90cb7159b2b4dcf605d7b)))
(br 175
(br 75
(pk 0 0 0x0)
(br 106
(pk 0 0 0x0)
(br 122
(pk 0 0 0x0)
(br 111
(pk 6 15 0x49fec7c0bf2113acbf6b896cf617b2a32d9ad40ffd88546937e8a835d4fbc2cf692df2b3badb)
(br 93
(pk 5 15 0x3bb9a8a7555b6bcbadfa92af3587dd41a93)
(br 183
(pk 5 20 0xaadb07faa75ad15fa9571986d718d440f0a85ecabe35a3c03560380549046a0d)
(br 219
(pk 7 26 0xebf87bf46e048617a97ac0988bf87b983cbca1eb7281eaa3f48dd50473d901db693069f6ead945497bbf45aed623a5f8d41ab9a4ecb0fb11c5edfa07a8a7497f14734521ecb3c23deff5498348a350575e55e92d9161c26dbfb7545558340bf728cf23750b00a8be535b65dc1af2ebda79)
(pk 9 26 0x155d588e92fd731f755d43e79c56b0d755fd95ecb60bddd46eb7e8efee319d764f38a462cfa88d848f7e85dae079ace7f6eaaa76abe3bbf52a939e039d76c6b260d03a7dbbbc2644701d5f03d55b4236da2d8cfbab51a75d525b22c6bbaa290c1e4076b30bddfae64130ed9f673aa550ed9349d4463497fa291834350575e5455e03b65245d81302fcaa3f48949ceed9490fbdc8c7dbac3ac470a6b65cc0f12c76a4c57b8aea0d36c6aeaaf0fae710c53eeaa4b645d4b00708535253a42318d418fec1a8eb99ca0381e7ded9addc23d90587d3bd55e79c51fed7fb4ed5068fb2330e79ac1e463453ad19145a740755069f6ebb66bd9ac9817e35858d472efaf20ebb8fb52168ad91da7dc9b3d918341feb52ceca3f579353ce29146a0f2078c60385ecbfd54356f9d62a0e1f03ff776915d7cc15a366b11dfae66ba08d6df4980e52bb4575db06cf582c8f01d5635f54ea48d75e417fb6414b3c5eeb7ebddd5b2168a3191835e5))))))))
(pk 9 25 0x56d951bbc0b9aac0751cf41a4f5d976fb42a312f2963a4b9a8e75670693caf23148ec0f51c32aefa8349fb202e844bdcca52b1429735d8349e23794fb35abd248537069f364731f6d80e1d069493d475bee4315e429f33b1cb525469d5d9e80ea38349e7643f3029f78407fef0b5cc3273940ac204ee03acd561d799de463506a29f68525ccee9f6a3558ee46bb6d8d41a7aa9a7d94e7b0e61f1dfd968346a05328043bd68d4a5636db98145f51b588ca34292008d588ee69d6c81402b4f48f7703f979b2b4d5183eb739508b3d834add4b151c9f9e4f5916bd4e25e7dcdb3d84bf2b61d730ef93d473ed5f3cebd9f6e537fa8e3fb4d8ad07513092c9eb1a73a8c0721ee605f95eea35c87ed5e15fb9bf764ef99f7067dd39bfd75ecaae51aedf1dbdfeca556a39b27a8f52c39fdbca5599029f6b5b26d8d52ac741d458546ab0c6aaa2ea3a49c979f7329ce01678ed0f41814b42cc39cc7b2fec0287aac03458e47ba96a8c0af293c076cbba48b))))))))))))))
(br 204
(br 42
(pk 9 31 0x2a410694bb9ac00b59666a37730b297c5cf799bc59ff02ab3736cbcc419d4266c882ebd240aad8d4561746015da29bf047e39a7977473bce35e5bb6a3569b2b2a2c62b348e296f31ae7997eae4afb9c7f4b62b07cd66fa719e7714e22e9383e5981522d2dbf49e591a90f7f85dcc34a8fc78fd5bdf1dd471f8d5fe6f57af33a3f789cdfe91df457c3fc53a91d6337a4cb69394b7d4e8a6e05aaa2f127abe712b598552396dbe713b4a8ee2e9d3ba7365e938de45241539ace8dc9470eaaa74f54ef32d8d4d5c8c9e115f8b57496dd9a1f888232d1f65e91cb70a5d24c050ae6aca5b88893a2f8b6c2a352d9ca4f596f841e2929b1a9ca4f3ba20cea19b71b7e241599753a7a5b278d4e79e437d077cf69af349778596eda8f96d6351d3a0d538078f6f93c6adb721de764e6bbac20f16cac61b1bbbceb2eb6de6929d0099dd49c2e0db9c896653463fc22d3e86d669508d0a9799c6edb5306ed18ec89eff5)
(br 110
(pk 3 5 0xe5088f96d6658a79)
(br 36
(pk 7 28 0xba3bbca3e13e834ce4f309120fddb6c56578d88a2ca4e5b70a394e58644bbf70ad22866785b6cec1b09784859ee60259c9cd6a20c8e67a9b6d667744b3796a2b7c2dcaec6a3f0681ef33998f1593d23a4e5335acbf2d98445a39c54b95535a98f03cce5a7a6f1aa4e51d27164f5100b98fc1a5359226a3)
(br 125
(pk 8 29 0x38a285b3cc78d5b2a32a5c9cde014fbfcee994bf49232265a1ab0a6442b1889cbf3ca99234903c356b2ccba3a016700ad07504ee8d2c461f02df24e2a7cd95acb406b35212f6cde2a6d9859e16774996dfa4292468f1ae4675ac69f4cd54ba4c5997eb333b6d01beb1530cc7963411540b088246a31f36c59dd0d6be926f07c05e692b4aa8fa5e0b9cbfcee372133868fc9e53)
(br 222
(pk 2 2 0x23c56db)
(br 210
(pk 8 25 0x6b03a21f4755e2235c3caf60d14ef24f7fb95d8d4e31dd3ad90696a2a8e43d790d4962f9dd27b920ea6a429557253a27d5e41a427e8b9c7fc0f72674f9e9743671bb0b78d110cea4a8e5cde10f14d1d79512e86d3abb2759d1788d49e1c8fb8c876e92a335a94c59c5f596dbed7278d41a6b538a951d22dbb34a6d2ceea4ed93af7450fa44767d0d81e16d720c9c18b940c3fe60ed1813499264b112510d27a8c4a6ad1ca4de69f492123339e8d4733a715d047c4582e613db05c9ce5c23f)
(br 164
(pk 1 0 0x15)
(br 48
(pk 7 22 0x66aa9b72e42e31b846e4cbebcfa0bebbcbdb54ae2e33ce8e68e60a8ebb4e8dd9e6115e4a3869d95e3e51d96427731e2365e531122ccf11b0b6cfa8230b068e169d4faeca5391e25b799c49d1b2995b7d27)
(br 30
(pk 8 21 0x1868f2267a0a8aed2e0d017e2ccbd0d0184abbdcd79ddc88cad5b555cbc3b644a3d3a0ced5f8b6aa546ee5221d52f4ea8a7db64f22422443c2831045958af72430950577badcf4ae823e03704c1787847474e8f0fb185a7d489e11e5e11a952f0b33abd22db53e25ba4e36a3bd6e79f5ee7253b6a76118fa443b18f16823907b4324491cf53e20ff996e390ac9c07f4d6ae19299bc6a36938552396c76df51cadca3f)
(pk 9 34 0xaf5a1a09c86169d48e0a97a7cce16fd6aff6d069b2be16e081b51058386a0c76a7ccfb21da08c357c7c1b2987cac2456b93d8acebe8e5216bbf3ce3e74db171068e6ddc89e169d9136ca41aa608d22e441774ea7ccedb2f784aa3b8b197d58a9f338eeecbb1ad17353a1f6da8e0ba74ac76678b55ea70aea3bf5763b60b66be2b71a09ad79696013112174062a8b869562847fe11ce84433a2d4f3076c97b192e7d27ac6e3d4eff6daa9b97957d22d2d2aafd4dc853b9456d52aaf1ce5912b182e4f78ae67a9a9058479edba1443531b94ee417af7794727b1f14e443eb1f05735bbd3a0dcf21a0e163c851f0b6dfe99cd1b922c382ef13c1da7a5704afa09867fed982a536b30ddc66b3e94b6e8ee40ef9f47916dd97b8db65242561bb0bbc6c72069d9ddc6da82717196b4c246258e688e6abdcce3e455533ce8ab14ce9f61bb423c527))))))))))
(br 210
(br 42
(pk 8 46 0x33cafc8d151135b4d6dcb73cbb9512d0501947facc7b4b6d4448f835fa42393b05f5c3b3eb62058ad85769d455d94c7a09b11dc882c6db7c43bb5f835cd4496e728e2822a384e8dbe044f138d7e43cc3c769c42d797e835cae1e80ce134e730c8d14df563ad3e3b8b05edc9cf4410f9a837d4ab06fa9b1104354f95ec879dd31ed2cba6c4f7ab730b4957babf48ceaf4022339209dd49cba9f33b4b0b1c9dcd625a74f5270b4fd5ba8360f9aa7cceea737197e6c5270a29bdae4bfa3986dbb68fc362769e1b4e6af5e5a39ce1312c8526046300d52be280414d60e7c48d1570f3bad2d271aa0947672bfdb379e93c1a3f2d75cf631d86ac1b408b8d53e7a8afaceea4e6f156bb6d019860d6dc0da388aed893dd5495655e153)
(br 36
(pk 8 41 0x1862648c5f720be7f11126ca0ba7a757756a2482db611ab57374862b01cf8ab56d1ce785df08839c7edb279d90d258456a24a72b9ca717d69a5b9479508b57c4533b3ba72a739a441104593d85ce69cea292535125b9ca352940c7e4f912d97636498ca8c39a387546921b6103c567335aaa5f99cb66ae03a59bcb4f46a3f293ba3e91d8edf35aa4e51d14233eb20f11ce2a486ad756673d379698552d5e1bdb1f93cc2675330f5dd42d33c7ac085e25b65f5a8a06a357e80c354100aacd6673d3aad12f0b6e2b3994cc336ad893c1a3f51d8f)
(br 24
(br 240
(pk 6 27 0x394fab1c86b4d7625a743e676df1378fd39c4f6d1ab1cb751272a4ea328c15d2c3e086ae0e1b0ff149cde3f6d986e67d661a73a4f44a3a4504350db5cdb9d40c821fc2558b75)
(br 171
(pk 5 25 0xab1785ee3b7fa5d3e4bf50095a896e03949aee501986a3068fd47279b15e4de0167)
(br 216
(pk 6 36 0x1dac14ba9d978964280d0503e2224f0f35a93da7399ce6db5daab4b379e8593d271fead258eea531a8fca41aa3)
(br 110
(pk 2 1 0x3d635)
(br 185
(pk 6 18 0x1cd194859ac085bfd44ce9b51a8e4f1728e453e1f058d5467aa38347e6b1b1ed7b1cdefd)
(br 228
(pk 5 15 0x1583b04da9f3eb6d0369904a4c316986ad9e1b4796b99d47)
(br 190
(pk 6 31 0x699054e97492151a7cce008d74b35ab9b0526521b22b8ec54f4de5340c2dae16e2e91490d94ca76d01986df3bafd1f83547)
(br 252
(pk 8 34 0x488ece6b41a51e0ec135a578854baab368177379b4c7385258ea300990f232bd8777930cf82e0f33948a54c20f151e06db308d9e9bc7f2fd2714720f128e4f230a834ba57b5e4e33e2783cce39c9db67a6f1f956a301d3e971f9bc1adb6ba8e4f3ba61a9298f580688d42c06cf7556d730267009a8b08733e85eda88e7566705cd4f4829f519bdd6618fc0706944b8a5fa96238c246353d005cce40706a888ddc03b23f378eeb43b9f4b8e4f73988c07378fcf5dc1e47325e014239cfa135bf338597b0e604a4f402baa23b02edf1d81d90b4f9bc7e93994358d4f53ea3678fcde5aeb39527623f99dd51c9efd4994fc7b)
(pk 8 30 0x679864c0a4a0d5e5eca442abf75100401f72321e038d5b66f068a835fbc9d8ed949eb98f73009264fb99e9b4cefad0180505b66f1a80e618345452c23549834de3f08c5d5aa680b2e94b9a898f1cd58102bee16ab3d1f9bca9b36929f41abc038526653dd54d6414bf4f99cde7a3530c071f835a5926a2165ec01f752005026d4bf49fb90f4f9bc1a2a169dc0eb98f732534020eddb7bb0883367a3f42992a8d4ce3b068fcde174e01cf616d9464eff6386cde2e39e348a54fa92cd1d8e68ddc033e27c0c98c7773ec76e34d9e8fd0bc26610b43c1dfdbb1009cb1d270f22ba4714b719dd260e213a300c9a7ccaeb35c2a01046046a0d1f9bcb5cb35d6f7008ff9b6ec473baa393dfa53)))))))))
(br 216
(pk 7 36 0xaff372b5ddec40e1ece03af26b30ff847e3daed3a4bc5a392fdccb1a5ce6fa63d0597b4b113c503068eed5a4efd49216fb1c1ac9c5f48f56b8d718f8a7a6fab2ddb71a8fc56a9603a0680c1a619dd51c6ceaafe8c55b4d83a98fbb64f)
(br 48
(pk 8 39 0x63cf46d6f8c78b64e2cc1b87abf01ff589ed3e973e9ad265ae613def818f61af5d1e4175e2e24e2ed6a08eaf4b384d2240cec3e35a93d9e968ec54678ba918f1dc58d89bd70ab6c761f49a750323c8f588b8eb87b6c3e8235f080981f917d362436685d84d54e6ff6d5a66d7b133947232927b5cc21adb1d841457cbcc33a0ba14a8425a82ff0f64aa8edbbb2bcfaf339b0c0c730b552081e7d69a75e6bb7fb090f0fd592a9dbc8833e611be20a84639c57d69f3389693b4b2d17148f58b41e81858d68c22b9da476e1629e4091365ea25270c85b5c8aeb7e6ca8183d9b14061f3ba0d30ca7a3984e504c7b7c6a3f2b1f4c2e50312cd6165a676da9898f66a1f3e9579e9140c8f2225a5aa5f5)
(pk 9 38 0x613d09ed8f0bab6d35a7cb42ee107846aa5ae66088d3e9765a75c66fb6a3cbfc11a2ebb0a7526054f81f8e36b0a77eb05d79af5f8b8c7a0956769105d18c7b080987311d5e961cf8f63e1842c736dab33abf54bf1ec0265a931b127c23d62095a89485a6307af1316831ad1cbca05a34fb98f299e63c2399d22a97ae82f2624deefac129a961dea9ad152e9fbb0c79dcd644a30ba73b4b31f8e28c4785e80263e294d9ce93aeda6af214eb05450422484f42f57e054e731e9d4fa2a5d2625aa5844dc3eaca33b2ac2154b112cda3731b1503d6cbee1e915186b030d8afa8100260d3465b21abf0de96c77d62a2468c469ecf59e3b0c87dae13ee6151d814e7ab3780e3f6d85a06ea0d30c3d98f20ac098f14409cc1b9ce01ab1f4d482fac5435ea05c0a7c0f7d6d731e52ab33b2d827adb759700ba8b12f46729e8ed0367b5d56db750b0f66f1fa030680e6182fca677547279b1))))))
(br 216
(br 125
(pk 8 25 0x16ad8ea29f37847fee307cdd36067a9ac7a535079ec702a2a4d3e47390f00cd9be9798ecf993e9affa1e5716390f754d8fdddfe6f669ac6c375a0f88c1a16676dba969c6ed3edf1fe135e73956c2674f80986445a8a5b20c9dbe711b718478efd33faec86691679f4cfab718fe6ebb40c938d96dfa0fe3bab7e5f936851fa4ef7375c6432d8652a2b63967be8524a633a4f46394f)
(br 105
(pk 9 30 0x19660b3d91a8ebccc8e629158f237e2aaea16e04ee0fabdc8cd8e2e9b99e5644d464ba992a15c886d8ea358ca6777ba73d5a960dbe336ee8afd0a69d6bee3d8674eae3da66a9e9c482ee14dc2559328d55aeaf6297d9abf054181f23d22df721b38e179b1ca6db7527a8e0551bf59ed69c4ab533360abcdd21b4d36a7c2619d0895219bba38ce9581a324f51cb69541815bec751a103f66df422399e40daf2e56dc9c1f6583e36051f5b3c78f5396d07852a6eb7ccbc3bf11f51c32df49d049dd324e7a953726d320549cf4771b418de5c9387fcc772d6da8fb7457e85a8ae3339ea4e3f5e28fc55e1f6596e5b1aa54e136dc0a93b7dfa7d4f376119496e38ee61af2d93dbe938dc369d4ab1e44232d0d91e4252070fab57d141aee95e4277932ce8c35ea529a72b6d4c031dcb5be4aa8e671fa2a4e52a24b73d1aaf2dbb7c7c1f7d7e8cbf8a4e5b0cb7d08eeaf1b389c5deec44f1d46ea5397e926f)
(pk 8 31 0x2ece2658fb6a5b696913b4e24b412963b7d4671b30c1c3c6acab5330869c4a62992e2a4e599f465fc4cf6c8b3c93c6ae472adc89823dbc899d76db454a9136d7896e1940dbe0d2786cfa9d7e90a4b1d4639534337cdf73d4714100697e934ca6ca6db23d3e0780e3929a892ddbea35244c9e0d51cce7a71edab2cb6db226a35a93a0c1fea3908cb5b6e2a54473b72dc8680c7539c74e728c6c85253aa3b6fb52ad4c56089e3f2b953ccb85a8a8184607e22b41a6c563411cb6a09c5f4da15474bbe803ad3726cd4d5ab1a8e1917cfa5651d4e7749ac6d955c8923e65d0d9979caa6097a9835470da1066fa41db07e74556dcdddf11c5b682525b975e6bb0d94d460d55acc1e3549c2bea6bace790fa3ef73c7e6f)))
(br 228
(br 112
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 105
(pk 7 20 0x7b9cba8064548f127927019c5829397e21d936d148235759d274648c8314cfc5b64f38d582ba74898eec7b1c8aa7ae3abb8bb78a1a237c03af1cc46eea8e6cad1d40315ce728ec349)
(br 91
(pk 7 21 0x7d40c717329b7c321d798ab00d495ed2fe2a64a5efbed7716dd82bb4a64f0a643c5bf065b51918e52081e9d23d8253292b01434c1389cd824f65b5dbeda03948376ca36751cf4b3ea1ec487a8f9ef36d5dea2413986c6eafd97f151baad)
(pk 9 31 0x14c97143566b188448d9ed5f9866d4f99c723925ed8cb5a6514e88d62333969da7f982b5228233da9abf0d986cbc0bf194f28a72feac73e667cea8fc4211533acba5b519b5441e0550cace2a4b70d360e37338680d5e5255e9959c1d3a55293ad3a31b6cc357e09c6c6ab389199eda0ef6556a667a7a8cb6c71ab7dc806168fa0570d51d664f2a91a473d5616e792ccfcf679a0a753e67e21ac83b6af7fa653ad9498d5ae0d27af2aca673d515d3acb76fe10b7086b311f0bcc87893c0f2da8ea2482fd3ad3aa3cf30d12dca5130efa8e267b5bcc82a393c6a674f828ac0cd4f8a7dbe0196e3b226079beaf625e1b2a7c40f30cb720b7cb63b79a8d6a0d36ebee28ca41a61806c4717b49ae3d9ad539c3551b6daeea4f31ee5429130348299226aa3575ab0151d807f6cf66bb94d93cb7dc59a0331ee53ed133f546aa0d27a2806cd614daacb511c003d7fb51b7e5f83b7880b1525fe9f03c2f2ea88752613f3c8cb652350eda3756d09e258741ed265a2be286295599d39d46353dfa86a012351baa8c1cb49e510d30feca2d6f904762312d3e6745558b434f7ea9219d973)))))
(br 24
(br 240
(pk 8 40 0x15e4630d6acc734fe259958661a55edc3b07891e21b57dd80d0da443aabe24b2ac1a4f44ccbc9ea72fca383476432266193c11f14e730db71da53aba96a2a24b7378fc2d2708dae9f49b0570f23ca89384df593db15c77f65b99d03209bcf55f2263501c7e5a196dd4b51c9edb83539ca6e52cdaea393cee8594cc352388294c02f172966ce7adb1a8ed3797683a79c513208fd39c72c338a951d270b2bd9e52dcf6a36175)
(br 252
(pk 8 33 0x3ff5e086de68188936882e615279ad4b71cce58e258143e353d452275671b30341e5b51865be53147e2a65f81b76f1ec7e6f5eb67b3942d2748eea3ecfb512bb1f1da5769a434a9ba5b2477d0d2b79e4c3518354727b7dd47d82e4702fcc7b6dcdd4824f3eebe3f7d60085b98d5d5f58fc9edb20a8f2f24f39cdf48e166ea93a82e476be7b105680cecfed4625eafb6c8d3649d690514dea38fc9eeae41ac2e50c9133ba1d904d6ad7226d2d470fb1d221b48ea25271aacc2c865ba54b661a8cfabb0cb7dd65f94c03)
(br 160
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 276
(pk 7 29 0x1a40ebc8e34915cda910de5e3b00a196d2ad34dd5d96e80cc33ea8c1a01adfcf2df7512395b7c7e6f5bf2c42c021f0da64b58ea3294df9832b9eb82db7dcfcc2d6fcb102a04ad8fc78024e9af3cbd83588e1652eadf3ac7f84eea2672a8e4f)
(br 125
(pk 9 31 0x1b4fda96048d2645aa20b39239a9bc91c5a54b1cbf2d01c7e0d696b7e27fec3d6696d98f3baea029e57518cd6aac2990b2cca5898c643da593da0330c6a16af905d5b539cde8a5a3f6d8340326d463b55f728891a5630b23cbeb2a5f8f64f6d2c09f7b611a4d24de3f0685c1807087940811d989644727b0241156da6c2cde8a3f0680602bc8eaf649ad3ee5f9a5ce728fac2fc03a4648f146b66fadcad2d01a8d39cc357cde5a63c89baa5f9dd00b09aa5c354574cd57e975269f4e77d6af99cdf5a80cc30d3461a65f9bdd45402939dd31e6f7d6d2d76c477e975542dd50434ed8fe97806c0b7ecdca933796859047e03834a489804b532770e94a8b2d0198641519bd260d15750ea5ec0b7ce5c2113032fcee98f49d903f239132bd96834ee98fcf6055a5814998f02a5f8046a92ff4fa5d36019902806a20d7ec74357ba5fa66a85834de3f3baeb560099eee3f49bddde72fd359bcb485e6376172915d97a5f9dd15b3d857c0975dcd65a936ca7ccebb37a29b62c6a3f00ca75c324f)
(br 190
(pk 6 28 0xfd12023e1b3d5d9ad3ec267729bcb46a44cb7496da8d034066187600d04179ec32df1f8354775)
(br 195
(pk 8 27 0x1ca2dd4ea1631bfd2e19cd6065f9ea2a7da68066f3aad05a4eea61751abf54727834031864797ec47457b9bc146d7507872042e89f623878b39518cd01b4d2dc866ea555350bbe952dd03511da6c16825a97ec2192da7489a44360b750da4913617b80e3f5d8f98673a030693e934bf10806920b751fbbbfcfb6b37a8d593d47979dd1678e1f67b2dc899b2b4d4aea311397e5ac2a3864dd4aa9)
(br 205
(pk 6 24 0x7eb921a6d97a3d85cf8e1ffbbd65bb4d5bf5126ca37fed15d3e5dcf25a3b6a5b3da5f9130db0fb9fb3eeec898ecee967d40309d3539c293be56ca8e232149579694bdce55d9add73c7e6f)
(br 215
(pk 7 37 0x274fd6b9af76db0db3cb5cae3c8d7a96697b90cb1fb67b0ca8e4f3edbe6e90cdf44d074a86c17766fd18a4cf8e0148f9ecdf97ea393c32019571f5cb7fb6796b6d24fb151ba09b4d5bf3ecd263c0f514d8e4cd2b9b29bae53ef0915d0348913089fdcbf4a96c36a30c93f2f3ba5df5)
(br 220
(pk 7 29 0x1ae4327b6da9642dd8c7ed9760f1b454b7ec1aee57615a97f73c83edf05b92d0a81729bf2fc0bf4e77d6db0da058e825b4a9aedd3ad7c8f63ab937486df226bb4a96c6a661a85b7c36173752a8ae0aadd018fd460d00c10a44b704e81905ca151d9681a2774fb3f4b71db639ea2272fd033752280cee83436a34a96daea4324f)
(pk 9 26 0x3aa26ef66db71962369cebbfd3f23b4b0a968167b13a04db939cbf40544b4d2196ebb5f656172e500ddbab11d14030e42a041e0da151dbfd3f23b8cb40d1049aab9a960bbb0a8167b1ae150f8105bab6aec32019b2b4d4a8bb0a8107802e482194aa5c6a4301c1aab278fcde1745a70f06bb949d765d4e9847ea58167b0fd1723aed1403623a9c3dee115cbf4b5a585576059edee010b37ca27a90dca790822c89eb8040385b66f51d39df5986351f809bdc6face470faf5aa6834030e42af7020f00d1279d940f81612781f91ce403fac47457b8062260f247610caac9f450262476ba2675b11dee8a6cb2fc7dbae10b392477503f23835be728ff09f64bc03089abd83c615dc8f2fc01168b72b093c072260068ae75db06844fec0b02720192ba18bef74bf774a8652414006042d27003ea3a80675c244dd8a4cc9bcc2ea106475eb67b00c16ea0f24775b8f60bbacbf1f785d41a7ded863fafea48281ffb00e149379ba43994a8655343681a25ecee9f60f9bf8e1b67b51d464f06b5cdfa24b6bd6e53ef091336569a5db74fb97eea194aa9079))))))))))))
(br 12
(br 112
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 161
(pk 8 26 0x3edd5fac474ebdd3625e8300e1079157f6d93d48e993ecad3a03e8d472f7f6eadb4193d9eb0a03518349ea3e5e7d8adefc78566530f9806eceab455fb8a056ee4699616d8d49ea39eabdd525b25a618b00181105468a59dd8b6beb19f6a42c84d2d666a7dedb3d834add49e92e635d4697e56ea9365e58a8e4f79aece4e51eec474ea8d563eb7e2dd239ba44d2ac7d7395d4b127a8f3c9c73ddd94ee872c244cb6a30ca8e7165eb473b69338b58fa9e8a7a3597e3972baaed9ed23b09811a5ff1726096d1d239c72f27903520d869c41e03f2ff8b996ea31b7c4a3e7bbb0176623293d1a93cb30d2132d51aaf3da73b9405931cd4744d85d43d83a60c5216daa96edc5d87b53)
(pk 9 25 0x7d49f54632fc148a7ce665fb24342aac3edaa74366704642bb43e9d07d6cbf1c9b8e4ad064bfbb03d8d81c3e8cb83b72826914aaec3edb199127de2ea0177fd96d01b2df2b8f5d94c2607a8cb9cc55f12785523b2f5c3cd6a0ae1ec020265190d24acabdb948ed0970aa9fb3ecca4bdd8e7a94686db806c2e510d133ec39aedb6d70201853f72fd9ec0f3ba007d489802db00d3e6755a8ecf6775360d1a93c00fa9f6eb2fc89a282b6e03497ee661a8e5c0f4995ec0352c654dba9c87b1463506b3db9aa5ba805133887b6db049ea3b6eb45be7ee35c084151c390f63ebb4e8af8a4728ea65f81ffba96db833a8fc456c29ce1ecb73da883f26158c361344dd5240d7a98f1596d4b27b65470f5acc6a5adb23c4498f6bfd8bbd5794551db2aa0d00c55a9752cf893c8f2267db1e5a752241a6b9ae7b6dc074069cec2e51632f3e91abe039ad7667452d296da060d23d922e553))))
(br 125
(br 178
(pk 7 30 0xc09266a3f297fba8e51a9ad8e0394a6cce1a9b85ba8fcde22e3ffd99f62e2bfb95cc265886597aedb772a892ddbe6b37968d47eea362cc0a4ea24763f2dc3d82a8982f76784c79152ffd3eea351b9137785c362b696c2e23fcf667e39cb3710a96e6f623a28fdd5be532fd0198605ea47246975125e7c32889c511b0a66a85ba8fcdf5692a3)
(pk 9 37 0x2e916d29452d3ebf8ffae47b0f596c021df5c8d3ec477e9bc6a3f752945406619b4036fa4cd6a9cea30dbc4f2857b51c50b3ef3da0c0a01673ee64033e038da6a289a80628067eec159ce20946f293da032cd5ecb3cf6992337e4cde0d1f82a7952e51cd9147493e7b4ca7cde369a9f7263fa5eeb52d84b4679a9686a821acf9665a53639ad54b6a8d89974a4634985bbd3e01992d1aa4aed41d849ec8791aeca2c6a349a7d25decd28e650761232d6dd76aec6a8ae02d55de73666b21fb14646c22a0bbb00cf9694d84cde8a01db1f9dfd5018340331ee5057f693b6d6fcb12d83db5cc7b7d0a16cf66f1fa0330c1a775d4c26898eb1dcb73d46c76fba869710a96a6dfa997502b5a046a8a6f0b1f835d4eb9ec0300a2663995b76131ee500a28d4de163f06ba8d94d2764324bf4f108843d89e6e00cdd219f4cf91115fced24a625fbf90d6fcb76dc97e9e6ea4740cb11b51b1cd75b6f8fe9f49c9b63b65fa83b3cdf63a0e01aed5dd4b498041532ea1b496dca6c2e5ab))
(br 105
(pk 9 38 0xb4b34249ef99c091324f76a700ceb643902676daa8741aab208e4d4f4b403847ed923ddc20810ac7d9ece56fa8f765278045ae4038459811cefbad523a16c86702df406619046ad91f8348f27bb8e56390a5f913639d465a80c1a61a94573ba2dea019f60e7eebc3a038d47edb5551c9e7dd59e835ca994198f2c244dd479fd97429a3b4c39303afdc541816bc6e07874ceaa80c03567a0d49b0b9489e7b0898197e212b01a81550ccf2db1f80619cf66c56231f95ed76522bbcc9172f6235617291300d127ba8ed776c96d4b0f5b6e530f5b46a1719a54a58e5b1d865bea3068064f23ddc3d644d272cdc5ca02d79ad472b539cc7930c36b90f5913cf6774a6368ce395aaf22620e67850a57aac6da69548f11cc9d23cbf0ceaf278fd470f5b0b94a699bb2ee75d584c168c3af728333f12a5a5fdd897fc6745aee9ce1b4561b1dc0cb7394eeaa5a4cb539db71a8fca41bb651d5e6d55a8d1e22ebc9c9eea2aeccc353056c344c1b05610f6926f)
(br 100
(pk 7 32 0xb43445e23997e9f1a9ed5a8940661b1cedf2dd2713f56351cd120fadd544b4ba8e4f6da296b1ce80cc306806a3751b7c4e7ecd6834ca7db2c1551a865aea393db66ff506f1ce4551aa88c9ea3b6d3f899c60651adc7dc57535a855ae9380eaa0f6a388cb76deacf4b41ac352d018152ac8cbacb4f9eb6d2ff67dd9ba81ffbcf0ca0306b6ec201b948992fd4c7e6f)
(br 190
(pk 6 20 0x3e041edc6330bb4dfa4292a35100a8d471aa5fbab95d8a205d566db48a8e0f61b5db3da1bdc766f068fc3353)
(br 200
(pk 3 6 0x2646ebb2d6da6d47)
(br 195
(pk 7 24 0x1f659f50067a3527834b5cabb2aec038489889cbf3a913433ae78fcdef72985b4755b6c6a4f19fc48c073581ebb44f53036ec45e267368d4965b9bc7ec2ea939130f65a933ef108ef26b25f86a7cce8a614f5eb12356a624f0a2627b94e20f48e27dd83e6a7a6f1fa4e1af5613)
(pk 9 30 0x104da9eb41bfc3a934f99cf293d56a3841cf07dca035991333a4c9e53068646d8187225e39c247572fc3767cef11563f239563e6757e179621d33cfbc58ec4767b3ba6e96dbe759cb84a601853e20f378fc1cf1971fb0d100deb00303ca2e64e244e22596dae1f51d5954e4f7235379e8fd270f6c3760066fb9ea12bfd90cb74927b6d88e759ca3f6fe103c39dfea75819682f604e5150411969e8d489b7d263b6a580e4f1f9bd5744c790e409130f680c1aa33ba53003599b6394a8b8cc3e1b6d789b66f1f93d0a6d0683ce37600727206a6ea5b0ca0351b7e5fe5e0334a8276d4b7219ba1ed8e5b0cb7d2396e7b419139703a0ed1d7935a7d54a386a6c729e19ed99d3bc4e37691e5f90ae50771fc66e523b09a765f9ba7596d8edf3941ef08dbe267451a93d54961c94f891348e6d07a4e08fec89a5ca74472c3d47e6fe3c17b4e8f81f5a4992fc11ce76a0a457adc84756c266d93ccf5e2d25e7d41a2a778aed45d4457572c2e52efdc2d1db2fc44a98fcde65)))))))))))))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2.result
