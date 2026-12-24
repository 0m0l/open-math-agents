import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1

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

private def cellTable : Nat := 0x40016a001e1000e13daf64000f8f5bd47b9e98002c1e879e0014d000b58006d40007e001fc789e1800711e077cf1bbc791dd3caee1e676e000c500047800491d875cecbad000d480078c0044a00022749d1800839d073e0020b000ff39ae61ce72e0003d0000d80000c00426002270010f38ae21c670ce3b84721c1392e04003f60002e6f9bd37ede1ca6ece9b74751b9800519b86de001a500033800184000acd9b646d1b136ad81b66bceab5c769ad80063c002ecd5b55000ca8004f4001c0d3b4c6a1a58004b9a468cd4b45000ba800391a067e001ab0009c800734003b2000406699980009c00054cbb2d000fb32aca19864ccdb246719133ac8400194c7b1c6798d342c61ac62e00157000c9312c44002ba0008b0003f30ac218660cc3b05000ad8005b9805fe000a1000748001797c5ee001a05e9792fabc17e5dcc0aed000a180069c001d8b9ae45d17180054c00308b7adc5c16d8005240022200053000ef8001c16859cb4acd000dd2cab216a58cb5ac50004a8001ec00108afabc5815d2c2ae16c56cbaab46295980061c00304abaad00066800234001f4a9aa4551512aaa840023e00059000248008240042a0021900000292a4400438a3a8c52945296a2400038a1a85000ee282a014c4fca6a7d0002a27a9e4000d20010d000188007b1384dc9ca6c4e9352769a14e4ce000a50004e800219304bc98a5c4c92d29e964002c6001804a92980053c003aa000630002524a9212648e000984892124e9012847e000f70005423a8e400182001b10002e2328c4001d6000744591522e8a11a44c8da2447911256884002fe000f24390d8006640022e00045001038000b10841e00202419058007c10440e00046409012128010a3fc859fd000af1fa7e10c3ee000b7000cf1f27c4001c60013b000f41ea7a0f63ce000883c8f180067400120779dc3c0ed1ee760fa3ae00165000691d27440036e001e5000ed1ca720e638e00188388e1800248e037e00081000d9800208dc36c6e9b4378d91ce6c0ea35c879ac560d580039c0027e0004e348d1800094004086799d000f719a6640028a00012328c9800034000086398c320c58008a40044461984310c18008840002c5f97d0000a800040bc2ec5e974300b980085c004005b96c2e0b51965a4003a059964340b18001b0b02bc6995d0004b800298ac2ac569550005c800288a829e001c900021800190a428c529450003c142504002c2001c02789d13e4e0a626c54935000bc8006f4000d44b92c260958003209424e001910009b8006309023c4891d000b680074c0037045915000288007d08821e0003b0000f10a424000320000700115102400821fe0020c1f87d1063e400066001eb0001c0f23c07a1dc3d8ec218751123a08c1cc468e4248711323840017e000d41b86d80037c0035e001ac1a8698002a86819c358cc1b06580030c002d0318c5000b98005c06017e0009b000378006585c16c2e8b4178590c22c06415c378ad0006d8002c85414e001230003980073c003f2001e61384d8001340006c258941304909e2405011c2888d0006308a2205210e000af000a08001dc003341f87c1003d0821e4001de000f00e839800598380dc1d86c1083580042c003ae001f3000140621840038c1785c0c82d0661640017815855000be0521440031600134098258003702408c13845000d18003d02007e0014a0781d8002e81c06e000ad000bd0320c40013e001cb0002d800844000420000f000050220801203c0981d0001a01a0601402c0a815000df0120401601c0b80c068050420203400c2a80435001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x30100140000000000000000000000000000000, 0x249609e00000000000000000000000000000000) ∧
    ClosedState 279 (0x30080140000000000000000000000000000000, 0x249709e00000000000000000000000000000000) :=
⟨(br 162
(br 115
(br 123
(br 122
(pk 8 27 0xefaaa79bf080956ce82e6f46c5f81cde9d8e5da33d68d53938665c1546216d64190f56ed54c1612b0f1f204a6798fcdeefa4fa0fad90e4aacd028d3fdea0e20eaa76ab3eeed53e98aa5da0ba0b0756b683e6b4bb4de1b49080b1fef34ed1b75b159baa7632121d29ad071f7058e215598a9d1ac5358a76b04baeb304f3a4fa349ceb664c80db5b1bd05ecc1f5ca0e1ff7e7aefa4edb6ab7afa80d4b9fc0779afddf464d82b5bed007435209c0f0b630b15e3807358d6c73ddea999eab39fee0cd9b1c958fad10b4ec130ad54af9cbbebad813ed210f4f10959b9dd66ceadeec531cf4d30b64ecfa5ec19078d52b51f10c6c7f0aea96d4a60a0cc9e61cbd4e91)
(br 117
(pk 9 33 0x36da76e439e90e07057060d8847c0bb4dd2faa5372dc2470ece61c873eabed28112f6e8d55b1b0fe3e9660b9ce73edbbe89de637e93ce5983b8118bc32f83bcf29dd61713a7d1d6656dcd3c2e1c859e7bb59a74ec673f06313ea59a347f8be0b8af748b21548be9705cad80fc0e838d992dc0b05603a36838dbd415dea76195e9c82eeaf31eb3d8eed54a6e02c3c4eeac2b1fed2ed54a053775ef10ccabe8da3482cf69215ebbcc48df5bb4eb372773b196fee61b5653aadda869038e3750a3601b4aad1694abe327f903a0696b68db40d0ad07c7fc180b16fee41e9315af37f7d0edd6c8ebd57db6e77240bcc8d7a41e9b490806af9e75641c6ea48292f3755baa2dba1eb455a9dac75eedb9a5cbbe891d060f1ebbd7aea4e80b4ed3ce722fcddf55f43a147a4ff2215489c616b5b3b710a5429dad98792f7a55b9ddacf464bf9274eb16458ac7afe37aa46bc1599720f459fd7a4241015f61b9bce6379cfaa9edcc5d277d4a169fe5fa169ab0ff459e8d341aada2d255c6c0e7f07a2c3fd090fee3d31eb1d6c5254098dbaac84d6bddb3dcd200d5f391)
(br 77
(pk 7 22 0x1b65e98a3138e79c0f56f73957c2b46ef095d521bf117efa193da7cefba6394f4ec0b99ee7bd0f0c83faee9d673071caa86e3d69415a63f9fe1593a210b3109b49f5e9ac2a39ea27dcc5b588791216dd4643ec6e5c3ff3f9)
(br 92
(pk 9 29 0x188a71d9e65359eb30c884a06aa8546fa8d3b124e2d139bcabd47f8cb051f4a9d7ce39196b1a66264d68faf61c55bf4f9de21ae4be5ea1eac4e8e61fdcbfc63780e0917dd64f06216efd7bc984eaa1e5e91b4a8c9b4d0e0fb7f1f2165e938be13b5867934ec2717c3d8294310c5cc623b2121991189c7ad119d0abae985600f85adbf17c63ee6b21f7213e65e7c9807aa5fcec01dc878e60d836e1bce486a0a4233ac10f056653c1d8f4b76f17de196f7a5b87ba82675aaef27cd78561df26078a8efaa8713e5f0ac6518efbf07d5f7d1ac2e8dcbc6daf9f678be4ea321e3e3e8d7025feef751eb496e1b317c334cce8033fd8235a7a760f36dd60dbbd594ecc502d2e4db3943de81e2a21c48569d9c96fb633ac12dcff1f4e78f8f5cc47d592b2864f97f05681a79c1f25b734fd93bea191f5a5df51f390a8ec15f78d305196fa779cde8f793218b)
(pk 7 27 0xc909feacd7e3d61a1189bb48502eb1b5e5ceafb043eb7856c9dcad2772e394e8e4760986528ff0b24f045e7ac2a72f7206d64f9592de72dcd672e6793c8ec963e1de85563d229e0ad1f09d6998b02b8775b63a358dd6bf04da6e75d4e4336e9ba0433e45396c45dbbf8640e7943c989e13b983)))))
(br 109
(br 139
(pk 8 20 0x1dc72cb9af3219099bceb732ace20d097701f18640dfda160b32a87ab20154c12895ffd94dbec945a33ec248f1e852a4f6b74584aee8dae85ab0abdc2ef8e17f0cc1f63c86a02098f4ca3fdfb34947a37156fd68a6856a41d3c55bfac907391e80e4f43e1bbcdd509bed122e1272445a357283888d71e354f192afa8fb11c025f9dd4c5a3bd232993482cab20990bce2cbf3faadce1b93c3ead45a3eb)
(br 159
(pk 9 31 0x1be011ef36792a459af595b140fded7e45944c3c73de65368b150f819f40afc86bd17ddaeac799e37ef7d8ed79bbdf6435eeac7bc72a5e689aac688d545255468bf64cdf35fb53e5fbad64c7655392367829bf31626ab7388a51edaf27b7ca9157597b5f87894fcc8c81a51edc8d17b76b1fac0fc5b785458777584b45037db3eda17f34773be36a5dac73148c953e093153ec7678165579c0894eb256128b0aefc7269f3bb1d1ad775b15da72a9b708fbc87565931d8eebf255b8efdec514954127bcfa48197e5fc68becf6391b562d83e55a1a26f669e2869bddbb5e3deb9298a964bec8eb263df312afd9e15a0f92beb4d2dda4f459069266e28edb3db802b27d64677f3c1635cbe29bd9db550304d936cc139a20ff6d489e7a79f59d6cfb389fc799eed33c11fde7789c1ee740d677db1564c3a76907ea9d7e6a9bf3b49ed98f626acebc72ace4c4aa47aeb5f89c2b63c698a46e77268189f00ac9badae3f97cefab4ae1)
(br 119
(pk 3 5 0x3baad1bcd07593)
(br 157
(pk 6 19 0x2267389df6f3bd7f004aae49d09cd2ffd64f0e6aa1a11deb5de1b9c0175a91cf770caa732c8acaa7cc888e2c495614c358ab6bbb1a0b)
(br 163
(pk 7 24 0x258e14a4494a8cf63fdd4851df4b450cfa1f6b2e4cfba72ae5628674c1e89857e142b4642bdaa9dca6c47fa35a2125f169ff48fe7dd5a56437262da7159bfca29c4cab023b87b16f4b7252ab16fd4e63c70d39afa7b77878b1594bff5fccdf5579b49c2ed4692c921310ca65a8d726c5658388cef16078491)
(br 179
(pk 8 21 0x69a1cc81643755608f5d45339c8c95d503726ac9f4eb8bd2356bb04ca92e4cf6d3458c994ffbd17a7fa048c1b7263e80e4bc59abab05097a21238b1f426459aa7954bf3b996af5a060fde15a1d02c127507cef493eef5d4c1aa01696ac9a4ff34c5826354f3fb92a9cafd0b6af9fd7a4eb19acabfb14d1bc363de7be4387a9642cfe8300c322b34deace1ec1ceb5e8dd0244ca5ed588ea4bdd2249eb933d953e60df5ca92065fd594da7f6d24f4219549134ca9f32feadce5fe50cd7cbf46edeb02b2591008b484be095e972692a4cc1cbd3ac9d076797b06463fcb31f496194f00e7a6be08277f0ad07c1310349e4b1ff0475efb45a497060af2b9aae1)
(pk 9 30 0x18e7b31f1f5bb9f6cd8598f633deb9ac1db13ec82c70ece83e1a7997c3dbb60b8d30d29fed284b7e622cebf25ab386c69ec1ef3531eced253d98b300c0508ed15b9097ee1678a9bcd05d531eefd2538951bbd54f6d7b3e3b4943b564f6a683c0c56411e4a7da06d3a2c351a441543ac35db820d90f5c32477e24a5af6aa0c1ed33da95806d15ba809beabe4311d647f80e4b197f1fc8baf496965f61320cb407da632acb1b443bd27dafd09bf0721a228b047014d7f3ed245a3538adc7e567ccef4a3f9192f3acd00e1b447ed3b5298d31e8c16ee01f3040704c4aa345b4aae312bf6cbce5b80ed56696f7f0727918fe3fdf93cc67b327d20e852a9f4ff20eaa2388d07ca5f8f7db834ef3ba52dc8d539f401652577bb7ccaabf098c432979cd7238b37dce4421a8fa53676bc11c16d7e4a57d2cde215b7baa1eece011ddf7e663a49e6cd24b4dd517de4b866be94823f51ea14b3a78024a1d3b48763ce21a30f6ef4f0591645d7da2b86bc47a4a53554162b77e1de9eb)))))))
(br 95
(br 117
(pk 8 25 0x1d6b3a5464ddacac1d63b0b1efccf376c69a2e64117eac95ee3dc0c2591078c2eade663fddaeb44e8712d3c5f24e69d6cf6386d7638be274f10b403657bd58527bb9a0605b13db82d79d59b407cb7d7786428192437a737dd6491b51f9ac958ea92554e170967ef0535d686d42656924aa054f9e40c0392bcc1eb50712e764f43b7422dd41f0781f81c274393c7d6ed2b16c590a031925b705c73ae435ed86b3dee52b0780681b77afbe8276ce20d3aece6bab1b4924a8d7b17d133ef3d5911b5672b963d9a2adcdd6de5ba09f7e632ebc0c43836158c88a140339b7d07d3b0744cfbcc0176eb8f55604790fb8edab8162ef)
(br 87
(pk 8 21 0x1befc9f9484aca1a2dba37c7e41596ffdc432dab2b34a882b9369576e1a877243d16e532d50a9086bd0559213982db8223ed500b2c6dc3b393592b105726d1240cdfdf4caf731e4c459fd891777d37e5b01d82159c9aa48e6df10f597f9a9689d0a15727de2d12c1c41c9e87cb0522cd5ae41e4c5a6fdfa1c410b92925ba733ee4c3b57cde6fb107716e601c83ef9ccf82cd371b50aeb210ab9322417bea996e05602d5f72c55900c86c977d2ff799eecde4c85aaacc4fa92af7872838f44bcdcc83aab5ec793d1643565f1cc8727917b924b680e4a9ab250eddbf1057e2a0ae2c5f2b24a65df42fabe736bdbac3552f75b407351ccf4c9fb6500e962099e4c17d132743325bf0a9f)
(pk 9 29 0xc4adf6ab17f55078296803324327cde55efa75806cf17c3ceb07d7c8d9b4aaac8c93e6a3b04fb885eed3218541f4e102647a4fdfb4c865a258fe0da1f0ac86675c1e6ae67b9086d5a018fa4141c29e1f8db7e11c61b74cbf6275bd9d7b6538c6b317d29a6225fb13ae0f5600fbc7b6f20e22accde15316989e3ee73ae69a36324f25806eb7796f7d1c806b3a35ede687eb12b69854efa2915756cf9ba8777d5664ea6ef317e0626f552a4913a9e1b90375ab26432de2da77bdb8e5ee0f214300fefad77dbd8650c3ea1c901e825577d5363df61d86ef74f8966ba7ce5ce1441dcdbeb3a9b9a6e4ab497b9be9e42a7219bcdd3f8784c8284bada2f70762b1e9a82643c984df7c49c1aa05960d2751b4384baa9e41d6d609fdf6491b9bc02b2d8dab21bbac0b3552921cb35b49d16efa1c9e441596a95ab321a528756567276f16ee502b68a049601b6c844373871b4d55f698553b2799e1ec18b)))
(br 88
(br 207
(br 163
(pk 8 27 0xeddf5f9a8d4f50536e6e8d132d08eafbccb7ca45cdf5938b11f261bedc2fbbfb97eb7277ee7b53b93217e1923c5fa0effd97ecaf7493dd16b269612f7b94012f4017334c59ba7d1c297152fd194e31edf73223249ef7b0245879eecaab07912f44b5932a263e9a9dc8cb66e6470b312d58b6bbeb9372f991cc9afee12b94ca642ab72304c8dee88df8452c23858125c3ea8770af68566bd4bec5f025dd19dbee2d07a0611dc9dbf7d)
(br 100
(pk 7 26 0x30b22223f7455e16d720a6e8d538e665d6f719321b0b65662faa49541b844aadd3b60891d079425df90f6b7f9b5aea93847ad26fa5bbc827b62baddab74080e6f678cac991ecc41c4c05b2b123a7697259c2038fa23d220a14087d01f76f48522cd64d5f6fb5c6592816921a9701d0b7834b68880ecf236e903b337878962196685b1f62c34a3c2de67b68a2d9ef0c9670f7d)
(pk 9 29 0x65107558f00d8a413b9bcf6ab62a775b5ccaaceede8563e9dc96815e2491fec101dbed7692f454c9bfdf4ab7b84bdf57a43f17d76c0c48e8d8b7876690d2ad0b6577e5f9aeefb0624782812eb5937b92b154d54620ef4eea76ba110b0fabddde4c31490f3510b09d92ab40b5dd6ca782a320ae17263ac9c3dee23efa727a4bd21d99eec4829058512b4dddf4851557c7ad203b933861c966e8fa17fbec19d604aac2b7ab39573d8aeb080826ce90b4e6f2f6b335fdcbdefa8c6bd57307eff796e41a1cef46d0242d03462677433d6d6d6cc837092deee4ef4db0f350db0fefefa0fc153744aa4893052f4924acab2d8cd6ce14265eb7d40ace80f83655d2efa8c0711a17278344201a142a5938344d7eb76f8dae4ce6409092fdcee7bb521442b1ca406d5a7642c2d92c2b5e8f4cba42a8135aaefa7ba163dc1bdf5b9a9087b06911a42ad1e5b704052d7a7721026467721b26c4858ff8b)))
(br 179
(br 122
(pk 8 22 0x728394835564c321b37aac2b6884bbff73dc89eed472ee5543924961bacef7896652d72efeb0daef01d02dd438c9ae90890b2580e7710bbd1511b414bb45131386496756f53e124c888954080e275a19eb2be81778ab75a60c2c9b1d57bb3dcf856acddae473a4fd5270abcc3755869de93f55ef95a77cf72f4cf262daf0f6615b4a363934ef57e4e4904c96845a03aac2b2543704c928db4aa8cb7ca98334d1b66af14edba0992bad8af373b48561b92d56de378a4ed4ff7d)
(pk 9 28 0x94d50ace613eaa73611e399ebcf7d6755f22e12b6bd683d6bdf435df221ec1432dfd311c187b3bd2c109dc84508d48d6e33c98503439b70dc2fa30ac7ac15ee988e5988ce4fa15d50dc75d5f0d3b77bdcc2ddddf427d32df7f8c61c4a63cea165b9bebbe84764d9eaf8da45c1b6940d59aa5b80e0a0ff1c91d9d786321ba573e2f5cdbe97ba64360c773985f55b7d63d02b74f888f42d91b6fa9db047fa0506b43051d9d55540d63d1b27de19a48dcdce84ce74e75693e4eb51bef26216324fa1cd4076990eee5bcd6c696fa3d3beaabbc9f4675b5151ce8dee2052c196a1d088342158b7876b8becf0ad828dee69aae4cd4869683fdd09f4623415544fb54197a7a9b9cc853bd2926f9ee7a8289f21e4cb70d964faddf4b264146c1b5663d77908a8e6e4cc90b2d6097ae48e2cf3558f5598844e1a75745a4da1bbac2b00d56e4c7a9491379b6aa5b7a45a2cc8b46726acd24e4cc92c20d57693ad337b3dee7ba31b58f75ef80357d1b4b9247ae4d82325ea5db40993a87dd21cb4df113ce1da6b3aad890f83478b3c7a7c9625db6fc04d9e1b7442b25809ab693558f72669b04ca2cb5ce5))
(br 193
(br 159
(pk 8 19 0x2f41eaa20eab777cbd556a6e86caca19d677d50ad062f95775f6a939fcdc275a0615991174f9ce9ceb5e4cb397b0a4b7276e27dba27f7c54d309d9e6eebb08fdf79a0a435faf10a93ee4c266ed5a2e1502bf4688d25d55aab0ade19d62db713bbfa61cd9f5c9ba1885df550ad1b4ed024387cb73d35ec2d7e947236c581b37edd543cbf59d1321a76b2621f9a488287a06ef01b9e0b)
(pk 9 25 0x1dc9d9b6ad0524e0d2ffecbf1398edbaf6313bbadd1af0d069af79b7b3d133b6ce7da0b20ada8d679837ace513c78b6ced54e46470b2b1b3cde2024b13e54f31bf05d581c617f6cd68b3dd63accdb9cee9b3e75931dd6717fbedbae751a2744d5279acfdb6e497874e2defd85a26b26e713b3cdee74830255ace2b78c9682905af76bc33b525168146b3c4fde126aa510313b41b9eb35d05cf5502a73aeacab8bacc72bd07b1e6f45aacbec535f5c83d8f27d6e4173a9c953724b44deb261c992ac6d4808063d6990fac451663cbfcabd7942a65e0685ff5e56e9241300c866a0f45b1f0532e290503d9636c79d76ee718d59afc0d32b7c65ceab03f77afece63d244163c9de74d7cf2df14e7ddb1a76b678cfb0fb85adf74557dbb492c56ec54a2af9d4332add57a305ed97eab2f75c84f38b1f5a2b2685c9))
(br 163
(pk 0 0 0x0)
(br 174
(pk 0 0 0x0)
(br 186
(pk 7 21 0x2f9ae3283548be39accc7cf7a5fa12b36dd39de8b2d77d31eb2f60b09d2c7d94e82d29c3316946b1c094ef312c563bf67598bfee1c29625c588ef58225efe5095fb2120bca2feeb67ae3e92a26ed015a26aa946bbdce77dbf367d677d666cd68ebbc49cca817380b5e98a59deefafb21aed395ffbd5159bbeb5f0eef6541902964383f7bb9f49)
(br 120
(pk 7 16 0xefad709efca781826f769313bede867930da8564c73f7bdddabf3ad8af5f6d35589bd4ebd36f5c859ed4b346906077b840564d7e8c53a1e1494acd2a32b2679a14ed7e3fdc99f41390213ab70ac969ef1b564da956acce5eebd2360e5)
(pk 9 24 0x3dd068382d959cafd0b6275a3fcbd098aa1ee10b767df4d989f48f7ace1c2734b847f905f5b438b4fa4e826df4272ab2b13a0b4dd522fbb5b3463d0781c77e4c7db5e6f7b956fdcfee8beed549a74cbf37b858c834389cde6e9f58bbe991caf46cf9d70afce749d82698700b01e51549ce74aba201955dd020fd9bbe8a731e8ecc960b1f49d6943913ad8dfeb6a957bc4edd09c0e2d3e97add43216e1da8ef4a25c6bf1ae4a873bc8f68b170b266b659f038834bce957a4c6771f4db45c447cdda5ce2fa19a06a0d3b20b1b4b4589e63bd3fb90edb01d67c0313e99063e83c26843e994262b0038159323ff764923dc905f7d2c9de826416b26bdca42ce910c3902640f314c81c5a873e8569634cd11f568f76dda73b1a2d0dafd4e6cfdc9d251964964daab312cc0e07ab34b609ee85949666269e5aa09c9db277a25b1a2cc9509c27b27062525912fd961dc22ab957c2612c07ed41aa45f566fb77d4692afc4b43f12d52acddf5ce2fbb57f7a3852a2d3e9a5a9ae4f6d09c874a85b7790b7eeefa4e8e4b5a6d413c1a36d3bd9bec949d37ab33df246a5ba4dba71cf7d04cda27594acfad05b147a03a94c47d352d46afd5b6563afbc9c32de8db4b2487f72af7d0af77c3))))))))
(br 179
(br 60
(pk 9 32 0xa639afeac7fb5c4ecf17cc97abf20dca2d18ab0dfb95f1b8e7e617c54bd6a19e4d3b2493eb689daedd1121f891de18c9bb7ea631f34ec2b36e0cacc6ce431afb6defd62318a4a3637105f0c2e1c9def9e986fdea0edc02e2c9e22b6a366fab2364f249a7bfce86427dd067def52f297adb79d931cdc980e3d27c2a9b9c924448cd604d3106e48c4764ccf3269df9069f40894e742e4f40b34543de4c4f8b4ec72d44757ba9b9240fc47be825e5dd3b8677c7aeb37c55026db937d07df46fdeb2a008beed5587a9257c5449ca55b2bef75028dc98e488a9efadd55b57097a1bb577a6d8abdc41bbb7dca0472dfc16ba32f5cd07c47c99374b1de2da623de27c77dd5bb05df5ceeb015de77b937589ba9646e16436e3c0586a6bc1925055977d5ea0a4182cd5954afdde6fae45302d8d8fdf3acd74cdf01476140d3d1a910dc23c9820dbf26140ddf3b98a2fa7c4f998b088e67afb0720edf4a6f33788ef8569db9321c05c5e506d831e86eef27d1b6540b4cacda8568cdf02ccd34706f702cf5d7e811938b337d59b57266eb909c5623cee9)
(br 67
(br 46
(pk 7 20 0x37c6168b3177de9ac968dee94d4e3740a299e9cec1802b26495ba335cdd3d799edb6f0c924b397311877d62254aad19cc96777988f5c737b0dd02db77d41cdb1b5ceea6e15321c264ada6e724957c47930fa150ec92839a97f02eb6829be9edb4dcbd40a5cf6e775bbeabe9b9913d2c46a80dc9fba72810abbea3419249613)
(pk 9 27 0x7257e5b00e57d82e12c9baddf54ac8f48d367fbc1dedc181dcb77e57c547246e683efa762325adca61ba36aa3cf7d08767369248acaabd41c139737cd37ad4b27164187defabf40b2391707673bd3919a73075f2df9ad9060fc4236b541c8d907beefa0e82ecd351597a72d6358b4ed83ba23e4c384e60a01801a7332b16e4dbe7740855df488bd35f23eeb0516e4cc8fbe6355675af60d55891d294390b180f8547a0069ad7adf4ec89557ac64b15a0e7241bcc442b57ce6aa5fe4683e9ca18a0c834641abeac9ddb6e77ddf4d4723546923751a79d6efa2a39238b3ac171d805f2622559d92b0c47de6eb9edd66f20dcee9ba7215efa2f75e72120271663be312eb8e57ae135857be02e326734ba9e0b7e8382b259120d8292398b3532408856e85bdd4ba6eeb07d1917f75195f4b4599577b91cb4f7d3494c7641ce4b777ee9ed4e9b87d6959d16e629f5eff07782349df5e368f5b67b080a52f3539171f41e9ce91d8e5cc3746c8444cf83f066560afb6ea7236cfdc73409c9e6dd834591bdf43bb2608c9c7fdf86e42d2af8765eaff7c7ac112c4f166bc188dbc42d28b35912ceb9ca1f5e6af8adbbbdd821ec190520b374b20be193bd21cdef7d70ad))
(pk 9 30 0x1be624b2fc56db37b5de646efa64475f41a0e1941f77d57d59b9054264b0e5ac462ad325ef8858e4cab2416fa0e9666fc1de88db7de0ee3677d61bc98668ad1ab341c4f8ec6e3be9047609c777a8d882e4cde15b99c9fb97ae41341bbc2b02399d959bad8a1593ed774929b889df4bdb26236f4dc2a62731e86fab306ca8762746d059a46972593c83dd40b90dfa63d3bdf9050a9f41bf78e62c8be4c32442c9a0f273b1bb7a490ab5124dd154ed068169b14411ef7d726223bc5903de9fd269256ea59a5b5fa764b7268b1927889aa11afee2f749ca783722325ec188bd2f7eb17e450843d7b63dc41bf21419c93e653b45ee86bdb6fa0da6d2424f0ad1e51056a1b8f4d212a5f693b857bba629dcf8602d3b4b68392e2a9bb2b04158cbad8f5074dce405a7683eca9e192473760cd3098c13215a48e5bbc988865ee963542e1)))
(br 74
(pk 9 31 0x15f2dcee3145d0a86c7a1f5657a09b9d217673aebe6a698ecb77317e733305199f9b96ede41ab017eb59c82b26acb9d4ef3769bf6c1c99db4a75f79053ba7ceb210ab9345ac9a4864336f0259cb39bb6e42776ccd69db5fae1e912ad99f539b7e6b26e7247967d9a3f0158ee7d9aed13b5e55f9f59054a0b8eb25dfef157ae77196bd7e4ade1099492ae060b33516ab22d3da24920f9537799aac9e489e63c7a43be5f1ad6e4595e82cdde9b94d2cb1e8153ab22fb9c9f0ca5c518b0597e94b389de681b71c92a4882edcbe5fadef4b7151bc8beb20bb86fed75b52dd17c9b9fbe9e675dface59d05d769b0d6ea0b6287a3dbbb9332bd7351b57a417e197fce919af49efac739d2b377a72b36b213ac439559beccdefac5768c5ae940bab37e669041f88fbcbd5fb52b3c73bc8e9cbc4c5beacce6ca1d8f4628ddf67107f759497a7b6416e74d662c56dc0863bee4d94206bbd5990c59bc6235b196b3196b362ed2177d4f26ecb2cc8bbf20a24d66d4bc5e67a3c34f73a66b5b2b2497c8156409a164bddf7cf)
(pk 8 25 0xef77d6ba0d3cb75c64d6af80ac6d1dd739de77fbf9978b75bc4379e532aebc2c41a7d4952c725634a937ca43d1d9decaf5e75bdde61db9daed7df88c67243aeaf7b5d28e4657e7b3df932513b5c2fc167b90a3759de9c6efbbcd4e777314d9af373a492597f9ef8e566ab9d95bad85aa5af0ecf6c6772557e4ac4aa723d41bbd8ec673117afda63e710b416099ca2dba43419bfaced758aae7df408266bb32557faf2aa0c70c1eb397fb9d20d4f2886bf1d9969f6c5f885dead6956470bb9dee446aabd69df2517fbf8cc95e99a2b75b537d24f72f69e0442db3d80aeb530d50b8390fbce2eb3)))))))
(br 139
(br 109
(br 122
(br 166
(pk 7 25 0x4a94c4bcc1261423690c7ac349d19005cfd712a7c6b3fd742a3f2992d920190cc44bed1750995e5689979c9f1acfcef214a55f339cc8971fd8243a14dde4e9fa35a5e6151b506cafb3133ea494696acd2d3e9a595f6962352f1f59f657c1b880b09e664322904a7f1e758535612bce838fee4b51a2213f59062b63cb)
(pk 9 30 0x24c2e5a601827eda41397deac8257bc48062fa41aae366949f8cc7e6251dd5c8312ba25431dee6ce693bdcd8c7bcb198d37cd44f3f1ceac4a25ef07969f6d5b312e78ae6d469079fb7fc20671a54ff9c1de7eab6ac78e13ad59e008aeabde32cb0b98c3fe32589d28bfd9e7797f9842ae4ef876a61f8d6c009285fac6aeb656d980eab0ab498f212d6cd77de1cb59f8260ae0e974198f049631b935df279f4307183cc6fe12257bca62712a8347bbb4fc174adf96c1aaec7a154a8fa5dc392d823dc1d293cd69faac294f80a7bcbfd9e7212734a830adbe277596b110d18fcf0bbb41d02ec4620163a90c8c552ae75b90490fd9844bb7daaa4296ff07b4c2ad213a59bf92a4b34dd929833bd28bdfb36b0435eb79b1a7ef09ce1f20e6fdea7d534a7cbc4c283ab34e4956f310f487d4f41cabd9bec81c29072af1f583127aabd73dbae0c37a4a5c99e944b1312f39ae1e057be4e6ba7cfbd3544b9227cf7e62f75cc6ac6361558a461a9ca391c8dd5221c6ca216a0a8b6524fd22b8afd6cb36842d2893c66a63c73fce7327384b2dd61feafe665b4985f68579e891))
(br 87
(pk 8 29 0xaa3ec9d8f76b4529cada42bf66b9d9e465bbb7525ab224dcc73c7954ef9a5daeb4c9e729b09d68ef7f428b13cefcd6a3bc1cace511b5891265d0aeb89323c735d7ec766b9cca34d6946d76988cabeb75648603ea92ea0e96595d5368b6bbc30ed8f561dc0e1e3988b971568af49fc1c7362098292d8ec73a5612893065cb4239ad8e9f89f221162ab0ed9e8c565aa0d6ee4075dea55c11839de899cad12f39ad8e96c3b27e584672771dc03de66d599fce4310d28d53cba29d643b65eb1d7de4a4ab1d7a47f2cefd70935adcfbc932c0225aa25556bb2d3ceb235712e2390b3b33525678bb8e4b0ec957722c9ec14b801a27b531e5b35916134346be0c1e3)
(br 102
(pk 7 23 0x4bb2c3c457e9fd652940c358a79c0133ea4d4c955a740f7203d848465564ee503d0c1baa8a84a8d39974fca66a14b3d54430f04f3f7824c2d7115fadd16cdfb184d7aa078a8495df70f983d610b3905d8209b4c1b310168b4b7de6a43dfa5988add95189d03f2cba00bec8cd4fb4b3ef3bcfaeb4381cf35591b2cc2899bf9eef46b9c9b9fbaccf4fdae89b5c7)
(pk 9 26 0x19e6b0bbbe1e6bab98fc122e49842e5cff168d17f9e275a5ff592ee51303d28058cb052423eb675b0f27b50ae1e4455b9c8abec955753919e9f88ca75d1a310f0892db3f7f2b03d5c8bd311b7c45d2c61d70389527b51dfbe2561658165535facc2ab6595e5c110ea2c955bb24d4ebabbfc66b91361558f7d60178598e7e2573c11c7e608de88e2f44275ba7e3b08f39f655616598d5dce38c795d8faeef7d80e4368b2cc78d44dce1fc9e7296c3d290a7e12eb2ac65aec35dd1367bec33e6123d3cd0b2eda55de88486b2c4ac29ad8037f0c9b4d7ea2581ddfbf0da19b6a52bc41e120dd56c227f579644f0df6559d40b6143eac861ab3219028c2ba5ebefccab0f01e972fc207bacdf96d5f3faa529669ac94eb4f5710b2c650f81c15c9c619739fdd657392101c421365a0f9298e2c932e4bb662b38e22ee65d3287cc7d34398edffd63e81e9e1c3ef34d092e25acd97a3175b9d1a37fef182e13b593eaa2c1d957efccaa4aa6cd3ad0c6bb09ff2473a987876b0baf5d581efb0dc45d0dceb5e9484989122ceb568cab5505d924653a93ec940f25614f8cfeb7d9169663c927cc44ecad568729dfe5))))
(br 111
(br 110
(pk 8 28 0x694a42bd3675676c5b9bd412073b815f56da315915cb669a4cdf833aa58b45a77415529f8940a0d081667f84faa5d6cd25d2bf0974eda0c96fe1fedb3f9d7d454cd11bf8d7a8549edfef37c6740712b2560a76eb75350567f5b92bcc8395df8c5a574fc5f407d8242a94b6d31b502c67fcb16a0c967f6df38d456f2b937d943cfb75bd85b964992f1ceb1ed2addf6414a4d6a94099beec7636121633483f1ab7f7393379d8e4b6c230e314d88e642f627e986d397390e59376587c28feca724625a532cc7d35b1cdb5ad20388d26dfbb1ef0327c173169236846758e3e8fe7f9979c8383e0389e48e3adc6da96b649308acd34b34eec859a7963f9d7a6bb498837f0f106c20320c59dcbbd3f27cd9e095b41488f05c490b1f58e4b24dccbb32e1)
(br 166
(pk 9 26 0x3774c97235a5677992dd6b5be212339d337f1a598170760fbcdf5db2c8d95879d69fdb8d3d5247de3ca75bb4e4ee65736340b4d063343ac649393b77c4b2b03b7641f3e46cf125dafecb11fa9996c6dfdc4b697ef21a326eb4fd95ba43f01d95a59b1b5169961e4940b3d2e6ad303f7d949c0e9692b9f6bc136e5ba54c26530bdf271fc4bdd258d35e6121a27319d89719bfdd6c1385b502bc2c979e429744fda75a76c67f231f5ce907c7d6a4ab7f8ebd34acfcd2363fc1b0798edc4f96652dfc3345ae129500bd246626533a31cf05dbe148b51adf313e9add99a2599373e59c9d8d9588fb427b63faebfaef5ca6efcd3efdc1b2090b7393e9f896216eb5120f73adfe29db427cf040dff2bbf344e32cf0acc41754c18ba7f6789f7cc2ccf9f92c6594bd626576e992f76a9eb604c19deeb271ae7b19297576c209679750f82615985a2df21ad733c9d52e7d9a0bb9d8d2a13e496a15656eb6790515a7e42c1325a5d767d34c4f96e1)
(br 173
(pk 9 31 0x4136c9f0b343ec712b29ca42c03564cfc6a93bbbda615351c21fd6c298f750fb98cd20b74dbeabbca79c0d8689ff763b238f75921669e3779de6e656eaec3defba972ea7e01895924e69664215854634fcade02dd6a2f5ad649fcec6cd6efe616092d06c624ef4fc3c73098d7a9de69bf83c2b764fc9fc28a47bca1767e837785cd3386a4ea4eeec07d52158ca0a493983c2ac5c81ff2d92cdfc615b4f29bf529db04ee6a1577a78b5d469dee5214069f8daeb3ad7748e13ad3f30baa529b852d7bdcad9d7bc9f64b1b51aee9d76e1ff063f985eee09d52c9d84fbacf3fad0e6fe4a8965f679c249d23f84cf74f1a969e1bfa76d287c9776778ff8ea45a5d3849e01aa43d264fc7b75e9aa46bdebd649a7060f078b98df1e2830a42ac769079242b34ddb113c77d29f1c20a7dc7f123ded9d5b61530f589fc2c83cf4b27be9b2a02e5839d44ec6c76cd9e70925a473df37d7473693934ee84f3f67bdd8e3fa4b5349745634ee80c27eb1912adf0aba8efa57635d99adeec74bb049627d8e81b7fa5c96c11485c7f42a134b7d8a0cd277bfb3cd5ee8363aa568ba9e7d)
(pk 9 32 0xe110347e8b816552c763301ac881a0478d49d9e15f7bdd3b54b1b1c97d6006b7f8febbbd4093f155bb0446f013def4fb7bb3d9543f1fb04dd63b77565e982b64bef7083d9ef763b1ab2778a9ba6d1fe07e8160db419d34ec8cdf09856256810ac18d170b98a9bb0a5cef724bab1723854c7086c7b7598852816592acd29bcc824f9841e4f8504805b4a4270eb5edd6a8fc2a41d8976bd6ff47fa6c17240c192d2d8e7524f06c2e5a2b9c93e02b05be81215b974c552e763bddd6bb631acff49d4fb20824f6c2c767bac9d8d779439a7dd627dbaeb5d1cc54e4858d066b2efbc173136c65a42a2ea7c853fd3349fda60f6301673d43bb093e72eb12b6099e2941a0a0b989dfa6e74fc6d83dfe266b634611e930adacf391fe817580e2741c96426b4ec64e1491c9d6828e69f699741d709d6f5e105dd9acf73baf48a64fcfd8da8d5824992d3c6b04fbd784050a5f69f30806c13589906b3da6d1759f6ebdb7389e83bdb18c2e4625f1ad272a5))))
(br 105
(br 97
(pk 8 21 0xf727c5eeda044a348bd9925a62d7e4b6c5d5bac10bf4ffba497ba48b276fdb893d6c4937ef60c55c5e38bfbb755589cbae74304e312462e6819aa521d064f969eed4924344db36385dd66f85696696c48e4a836ea787a4fd309f59d4c2392482a77584f625bc1fb9ee8489a5739eec24314e2715b59be7fc61bdeec38e27d837604fd8367bf5e990ebb2b6c6c13535e691)
(br 114
(pk 4 11 0xbd636a42b749c459e02d064360b7c13)
(br 121
(pk 8 26 0x11a67afcde0e895fb91a931dbb681469890edd3f6322d5c6dc59aa533c43df4b602d9abd2546cb5acea073a911db6e5746daf2eb180b4b64f8daeb68301d839609688c64a8701dd51fdb21f8be7d074bf415de572d208eedeb385662c1cd4fcc236efcc42b46b9fb736d0ca746c8d038bed6350756fee093095da243df0d78dee0ea1f9f74b765b7483cf7504cee6122f7dd6c3c2bb45fc29352169cde0da7e43113084938feeedfb6ea82b1aa5022263d3351fd3e5777891efba5a27cd4fc1aed87f4ff3a246ff72badceac4075b344f6e0dde9faa502a6112d77a7e2f97455f43fb342b225d0efad96e6bed738fe49e782f91742bf80b2e93f19ea628304d82bf0ed02926321cfe4ea3645da4ab3f7f488522e7e099dd8f3d9661c7)
(br 72
(pk 5 21 0x1edf76d7b4a0d1b3493b04952f72c2b6f9c98afd2e6b636eb1c3b)
(pk 9 31 0x44a56f74fc449fc189d2472fd171f487a494c584bca53f4942c9f88d393fc66f8784040057a9724d0211c43e767aff6c1b2dd7feec8e03893a4f79f83eec1012ecfb965afe5d902444ac2aea4a9754b180b05cc4d6c707b4b92fd743b6e9b31fc7adb6ea34d6636eeb607938070fb030a37d64275fbdcc5023ec6cdd152ef1c4337c39b3833bc1ec74386c1bd174bbf86f7fbbd2691bf6d288b5db66fe8d03f2fa2d1870fd02152eace011b6877f0fa4a0b836c8e8b35ee83d8ed2154a83e81f415bdfd6b66b2750696d0e5fa4a2c20275b8112b06cba0bba8922a1d9d65c860596b67bbfa1d06853df7402ccbb6d0f16150ef040fa920f1e484969277ddb6eb6976341b1d6b66b6f895876cb6e8ac2d22c939f9845aee6dc145b7a1525c909d8e9773b7ce43c82e317bd424eb0ecf5d9752e5a43a49b887d222bf4683a8b3bc9d138290b92bb31cfa73eefdb31d2a1ecb84abfbb1113a7d242553f2dbb1100690b6727bc38884e7d6342c8d3dd3fcf208efda82b9c95564a93eeb6347c13e4e690a84276668b6f745d1852476d4092df6cc5f65dfb9ad1b21615b18fe4e06c2b899cb1c8a2d9e972d41876ddd3)))))
(br 119
(pk 9 30 0x3fbab527ceaca098f517373ae08c29622d3d82773f807ee4934ee8d5a50fa053f2b9de1de15381e1afa5a93ec1413d90b4199edb31dab09d60a7f315d13da50e973aae8f4eafe099c24925b046b168331bd33cba49a6e7092b75167b7dafd0539bae99593485f3453ec7aa4dec27bb1ca4df8485bbcfbd35014fcc7a73b9a55c6baf15d20b5e07ea95f9bc1740d4added993a3d4dda5ef7b763deed0c30a79bd4e8198a7e433ba6ebd69b1c7608b9b5d26e6e45e96a4b10728e7054198b04fe2ea7c67b5871cc6ac2efead3218a863de85576d36a30aba7e835b9043b3d8067de52b64b15bd2435a06f4e82776494190d8cc72b74fe97501414030ed7a7713f4854ae695a371774e4fa7ef755826c724cfebf00d16368ff68a5c7a81690ecba5b968b4bb050ec733c2e67bb9290c61cb41ca03af4e7b216f4a7ab27ebad27da5dd6c7ac104d0ed24a43ca4f2809fe5b0ec0316f513a0d051ae674eeef2ba7e4316d39fce2cc07d56acb4ba93d52c61da0a01925bb36152ecfe61752eb49687a1)
(br 122
(pk 8 32 0xd9956ba660ad2ae32607e81b7f93e252ebf89f41169ca0fb7fa0497ad864e7663ffb8f7127b0acba7f873019f8658420ac2d24f906f7bda83f9926b68fc9dbebd1a95f33d6dbac17b87865ba0f7bb7d1f359843a7b8f6d244d600697465020fca1eef51ac6ca434fc37692eb7cc71c612f72c18ad83d2d891c9d24d0683ebc41d79855e153a3639324ac6870ad0b96098bd5b76138cf5875e590d1f22bb5e856856ba5d8f3d9fdf6658b6ed3f6b8552e15848be49a0ae5ba39fb82729dc136f83d9e5dd326e964f102a73fa1d1b60a34948b4c7f07e4085c7f96d7a3fd4896fc221539320f2558c134bb742b4249)
(br 171
(pk 8 31 0xb44ecb30ad0e3e916bbb41b0dc6d9a84bb7ab2d0fa48535813ae08866b638b00e1a89d2e4d2874593e3690c3779a0597370a7b36687801c72fd4e5741fcf1a9da7f35de9a58a359ec7490459e8763079ff4ef94e6f5fb1a1cee80d323fb2e0cbd2cf0e8360b7d165a49639fc374b60f192f73c9794cf76a360393e432d07a0c1d35b19d52c92c2e61ae9caeeb60b1ebf633145ad6d07de60ea1d8e84655d594d3561ba35aef332de9bcd2fe39855fb997ecb6bbacdc11d78a18e61e65610e7978ea73b908cdb8b772c7428850c1e0ea1dcf762dd959a07b7d950575e92f60c8bc732b766a3244b74b3ac4732a859fa64f04c43b5dd)
(br 80
(pk 4 13 0x13e789d957b8e5d075dabf2542495d6c9f)
(br 164
(pk 7 29 0x1ed761593a8346c646ba755e5b9cd44ff2c2398a356d37976644eb4bbeb1cf9d254bb6129b5cee1d8d9b9cd85a443c9bcf08ef9749f86771ba94d1a81aadaeeb21254659e770ecbba414cc90aadae5737a7e0efa80b9b4192d82bb35adc8662ef694904c67b9e5)
(br 102
(pk 5 10 0x10ce4feeb7f59da69b43b4ed9b6f63ad6f39a614db0f)
(br 114
(pk 7 30 0x18445e558c9fd3564c4ca0c4f8ad823d258d509848609861fcdb090cc49f55e5db1df7cc6cba4d2de3ba4c76d7110762a04c4aabdb0f0d4cbd66b30926c6cb608ec2aa02df6b9bc455f120176aba21debcc376590a7ed70a888c83da7a827207b6df21bc23b6995cde6ff5b5c6aeedd1107ca40f69ef)
(pk 9 33 0xe4e56e87250a8ce8279da66581ceb7d5be01efc12ead495226e7255fb5cd7343b914fd9acbc6359ae5678ce909f15f2d0e49ace7b22c11ac143757c27f4f534cb643798cdeb990996d2772b9c86bd2b4576a63353f9931c58862a2bef8d735e9ca01e0c5a973626f1b09b30d2bf46b5dde9fb57f30969ac9c6b7a35eac1348c89f2cd3164eedc55b9c19d52c7f421e2169eb196d37580f8564442b40f4eb0442e407b9b04ff9581ec2139083fa8c8fadf4592c04e5a1c137e4d98a0b19d43cbfd31075d064fb990c4bce42eb19d2cacfdb34896263283ebd3093fc6ba1c94d370ae5af5e6fb4daf173acd3d95da6df2d0baae7b756a321b509967f0f0cf598596143eb1b280e0e83d0fba3bcef6bb52b8c49fdb66add07a4c2ca75656b0dce4648692024ef4ea5601cd9c92a3fcdfe1b2165d399bd7e4f96b4d95bac6d98ec13)))))))))))
(br 121
(br 143
(br 111
(pk 8 23 0xd2ca6527ef45bba7defbdd3741e520994febf9bab6b48303796360aab26d08a4c92b38932c145ebfb7f4c9b90a8325b665f88e9416b4fb417947bd35eae8261f1058561b5e854df7fcf1fc9b89dc2bf88ac9ad4a4d3cf0a84907ba09a1624a0a154ec931b4cad3c6e4830931f528f44e25857b99766d21583ecdf7cd749769bf9e4192426fec68c6be7a0663f759327da66bbde48ba7f416229668390a01bed67495a72924133da1f32a1636119ed7c3b02a2201e5709064bdd0b5bbaeb26b3e48939e739a16bf8f5daf755b1d8c247fcf6a3490b43e69397f627dc142a966039be9f6ea765ec6c83ad374925a7d20b37d83a488bba66a47d400f37dd189cf7eea5760281af5bab413cb)
(br 193
(pk 6 16 0x26cf5bedc3cdbd6ac5d9b81bed82c2d57c50ae7f752d82f7c2a5be55386fbd59f5ccb1237b527da6c9)
(br 119
(pk 5 15 0x10eaefe00bbdaf2553add3706c1eb26d73df293ed3)
(br 117
(pk 7 22 0x9bbf8fedd7fcb0168d07c7f85607a49c8c56fd4237f4a9d5571b38435f7a07166b85c464931ed315af47e876ee797a786451f45adf288741b1ce48cd90622b77d836872ea58e41ecd0a564dde3973bdf196f7ed732eac8c966582b4af512c4beb9568fbcf23f956eab112ddf)
(pk 9 36 0x6983b49852c66acbba1589ccbaed3650a86e02d1b13df891c9321b1988fa08f8209bbd1759321d961590d5f8520cf4dd3761ddae11976e4dcf594377f408bd3d494683a6c118959d63efdaecf0ab06bec3757cba6b06c92412ba6da7be0f56e11c25deb26218272b1addada68de1a3e43e59de6aab60ab8ff0251b2f753683e5ea48541b8b1f77ae41c3ba3fc38eed51b046a4341482d769efb2997c34d90f16238f9bad60d8bae4817683a4abad9ca0d821db1d6e926e9ab05beb706d07394592536ae9bb2f48bd469b95c57c2c858b06d6b66b65a0fad374d4854922f7c950721ef53621feefd95133493eb741f6545a6fdc8bcb73e4580fa665725bd4834ddd4bfcb390f259ee2ed59ef37638e516df07968ff14f664583cd5d46b5a7a45c0b4cc162a59f69f09f1f48b556966434093ac146d0e2d1594c2ae10baae7dd9363afd3753e1632e6c238ff6f9a9257a8b0aac9b5fe10e1bc27fca1b32d12159bfddaf3b9e68204a0a7c533fc5396d67539a5fc865741db882e93fb4d6e1ad8916502d317d20dc238611d1fca753fb041e8b21cb31954f238bd6a77218fa42c2b4b341904ae43b851f2e9e994b277b3765bbd191)))))
(br 123
(pk 9 24 0x1c9b49c9bfa9d07c87812ba0b55b762cf3054b6416ab0f0be20b165d39e4d5609a058e853f8f6762be1e9f81c0ad03c9f50f63627ea73f9bc0f5762ee86e20b0fd4dd3eaa502c6c70168c4162f0446c754560f6eafc370cf52df18ff7784f3729d8f1c27d24f9a4490d20c1e8da6d7e12c36aca6099f8dd82d8e155ea2cdd2746c103da4f49d974bfddaa2b83de6ab46da46d22ec11eba87fee90d29a6d3f096f5a215a5c96f0e49aac242023d566046d09395596e7fb18404a02ab1cc172ccd2853d2ae9e2c8796ceb8241615bf8adbaad2ae0ce7390a8ba7f84b047f0fe07d6e92160f8f5a7e4d2728706d0a3495fae3a90f47fa367515b4c1d40a0e6c5bb96552946d061e318551b218da076983c5ae57a96cd2135255d391b1b8b5fd0a20eb42afb27d0e858f98503370da2ac3f9dd552ef0946751263fdcec12b9293e96d1b549fda673a6a91)
(br 119
(pk 8 24 0x3b7347fb3cc29fbbde6e104ccadd59363b4d52317e4bbae4f44333736cad2b706c309fea65d3dd1b158eab5015932bc587fe0846de57af86f4f95d82ab42a6dde6b62b75a2c77b0caaf5b11984761181daed989d0e94b1da465368982cddeeb6edea6927c8b46af8f557c99eeb6afbc91aadd43c42ebac9919da4e76b0aacbfd11853e6f19edeb26c51d81dadce16f30c4cf613f7e4b67af7c8e1ca55016fdc324e6f83847da6f0f4da2d68d73243aba34d3d58de4a76b98b7eb3a2d19d6ea8ae37e35faadd4fa1eac9939af9e37b1aad16ca3861d84dd16f6a266ed5779750a9b6bde5a44a879e6341d34eccedeab268b4f88745af47a5ad23fcffdacf44d1aaac65f877dc8b26d85e4c79e2b8773f15da676aa67fb87faaebe3b5)
(br 111
(br 163
(pk 7 24 0x34f9f2951aa5944b448695fbf769e5bee11fc8d04df8d9a44afe8304a32eaad3f9b9e4bfd10eddbf65ebad8fa8361168f3afa59486ecd6e6e9956b7c7d54a59be5ebf96c4c70964e0da6fb6565ad98ffa47fadc073092c88733f947ac16fbcbd855cddbfc0712613db5c8c9bb8496d6778fe961189f5096d9a35fcedd7f71ba6a7bbfbede5c26b56556d999)
(br 167
(pk 7 17 0x11fb893dd3db4d9505905f50f4c9375a1c2c60c2261c712a0b2eb4d0283d220bd2d3196f9ab1d073ed5b3df9375ee29352558c6b9afe32cad30b52fa9f61232d3f27b2e9a403237083d131bbf0f675534b3360cc25d3b7c87d6ea30cbc81bd28da075fd7)
(pk 9 26 0x46c8df66fba9b3460da16d20068a6b4d99be970512d37d31b38d8335dace4dba6cd8e78c6c99b31fc3ab878c46fb58c4bcf6133cea467e1f73f7f317520a0b3963b705f0ed69a91abec1751922c694806d10aabe098c92dd5b3ca0057e94c622f2af924d4942ac119753e8835aea4b1935499a58ef4cad2e43fe930fdab05a2ac8ff6988836b3aea325a071176889d94077dd02c67a96c49e166b5931067a94e7586b192d9d1adeee9a483565fd9444826b35055846172679c9a68094c3c4d6ef5648fa896ba41919deafe96578636d933ecc26be4007750f99d720aea30e52dc01a3942cefb2669d319e4cf620a158cbbf748da6836cc131a855fc15910ce084e4de0d0523209a9ef282b726a02828fad2cf357791f5b32852154152c00bbd847b3edcf90948c2e60bae7b3f8f77dc2243877c53ea77b53dd69a74c1264ea5af37a3dde7be5b2f59f520cb17799f05a159e2d7b1beece12aa9d32c84b39792eb5ea93180748c81cdf7b4fc120922e1d9ce96e9a65979b266fbcb5d676788ba8cb19ee1f0bbbe226a8d769ad2c91bbd308c9ed9e13a9b04b53f6356c7f5936e9c2df3bda985529fb188a151913b75735cf3cfc7)))
(pk 9 32 0xaccd9360731ad3d9292a611a96b8582576eadc96833043c6a8dc716b598dda3d0750edf0788f9e0b1194ce1652fc4a3e7dba9dca6d660296c74d9e6f6c4df3560a498c82ece81249a90e777088eb26b91b58ef7e3fc4e9186c468b9be1db9c957f164697c5fb85d401120521b0940e91843fc892230a8a7debd4b308080e11c6d3d9848995ef3609898230f828b183407d3c9897591961c261185056a9f276879e41eb4d3ba726f2f7430891ae8d212c789e1da9134dd52fe49a0dbe0f1fe621517dc25d21856c125a6dd51634bff26dd0ea5bdaa66947ee0a95c2b4da0ef36b1a88247a7298f4d81fc9a488c6b70d585a954d90b079bcf78a2a54dda460d85470e934ad07b7d16696b1278be4ca7c636fb1ead64c6f70969c9bf0589f7b13e1e79c7b931168bbc13efa6cf)))))
(br 109
(br 123
(br 102
(pk 8 20 0x3bd7e7d2f44a7b55ce9629f4eb70b68b0fa4449b30bfd6fbeb5e25253b39f967c17fbcfbd62fde64fcfb5486c54f835b126952fc2fbf9f405b5e7f8473f1c25f5fbac1adf39d607c1e6bab0e175b4a84ae105d05baf66256acd9cd9b30f0fb07c7f2f90316758fe965b12ad72cc2b81f347beaaaac03e5f08d9d07623c953934fb1e77d092175aaded0583d039277f6e3224c2ab4fdd6c8e3263fcc5b73bea557e41c0b20f2cc6b0382fc0e90492e95835c30e02f3f5b93fefaabc7055f612af806615ea0b27d7e3853f2363d5b141f4e3bef98f6d7891cb13ce0b27cc209a72defc79db878257ecfcd34d58f370bbd05b359e9660980e229f81f83cc570cb789a6e344f936627d43b4b147fbfeda9)
(br 122
(pk 8 31 0x3fbbe89c1e42c13afcaefe074b633a02cd63e91805bad952260f95c015580b75b19076b67d46bc2221ffb33112ad6119f80e3bec0b1ef32bbc26175abe35d3939b342d89dfc3fc2bed5a0b4573f6792a0f19551feabc7340d6cddf42ad27283e4e9757a6b238710e075ad92a85b5f8555405b1f4cc6d9bbe8dac47bbd5f392547fb3c5f5540bb54e31b6e08233f0ad1abf25506eb3675213f6a5b2750e2faa85c2a93a1098f382c87e2d76f7d274a983e099acc7822549da6cac1d43cb95615b7f6cd083c7d01646940950b4e5bc107a0ddf4d67242c05a0b13aa4134f)
(pk 9 39 0x259b04ab15e307a5c059560dc1f4e279068b3fcd33d0ad7f8cd997a37972150e32bf079cd7c15f62a7f4e4e1bcb8f58d56bf0f43d6895b305cd6276983c5f1ea0d0f92efb360fb2264855719adda970b4564e0b918b43c9b72633fd6eefa870381509d6cdbbd7a721fe84d9cb92e1e2f98305552303e439757a4989e4307a0f8f50f36972396c1f54f2e89afd1f27892f675df16c66fa5d75b24e6c2abd5ba0a7242831eaa91856d325d8dde42bd68ad0881c427f81b96e043243aae2c0583f1c15409cb4d2e02d2da5443907d3e6cc6b52eb5b2758591d4873c2bbe8023d29b2424af8a15de602d2f0a3ff18ca5b21556980e0f2d7f102148910e30aaf4956ebf218244ebf59f73af137d6564fc510e98290f27eaa2b84a140d0763f7903c98a923d660cb64fc8b078548abeed1396e29548beb6a5d7a3d5501c9b45ad7f3bdcf5620f169f3cde1aacae67483691392108b4d5f77d3921cd8ef8118edddeb3eed4dab9bfd6eefa72df2497ab0bf0725fbec59fc4ab5e62bf63219b3a92ceefb6e64d586b13b1a0cfe631373bb537e6b4eb3bf174c1637d759854e0f22fbeada3d552101c07d2daa58c8d8213)))
(br 113
(pk 5 19 0x1e2959ec798fd740f7d13f7e27d0d53bad8e126b6378445de3261)
(br 119
(pk 9 36 0x1aefb461bb0b00567d6e43785958e4aa763cd62f93ad10f141c1ef33d816e304ce163d1d9d161d8361e2a701f0041e7b774d856f0d21cbdd7ed0f16892a117af0a064a4afd93be1894f6c29f995167f07b1bc363df67b778769b11f5b12b0814bb1fd196b1ea77521259db1603f058fb8bd30ee8d3fd262975a45d01a1f750749d5387a029afa4b3c168d8f31ea913aa9c3a6698b74e880d8159e5bc16c7937a4cf2774c82f46ecd31d8611f0a9b4a502d33f83da575e19c5990a0b2330c586a9fe3335281b3863db0b5cc76e1ee29dfda76d39da635677a7f523daac764169fe968fdab8d30bba6e1bb0ab49a56abeea8b2a43c7bc787662c4c8b69558778e6963a317ed770b14b3e3ca98992b1da6f4b7227672cf8691a06d70743b254a87a25d7b27df407647b1507c6a7f8beb74da2c25d2a8325add1696263bee2c1c46bf62c0954d2bb5f2aaff446b2ff1476ed3beaa90dd43b11cd7a9650954a7763c23d388b9738595df564dec0f0be768795e2c460729fbd54c5bf384cbaec29f)
(pk 9 28 0x13f48f6197b7db359f05e2bac3db382e0d96fa475acf05d932c9b14487b3f077d417db7616274db9ceecf05d3f095ab676be3955a9a2409ece146926c371486bada4d425d53fbf2a6f7beb1b2a9c708f3a93aefc35b6bb9c9516dfb395cc48364742f9a035240447ce3db0e30e14e91a2e0463c23d91ddc810054f8e35e7be76381f13a0a5c2e745877c6efaeb43639860e4b80ec723d33cf484b92bbe46cd12ab5943eb519aef291ed84774f63b4e30959b8d957ec5df4761d5ef186d1486da777d81990f4eb59feccd94a05a2d35d876efa056e0b5dfb755641b65148f382f1dce464f6940c96a8779b12639fd586516ca5fb0bbebaa7c280c5d3adc86aa4a22e0b553dd59553c7ab269f9e6e73dbaa9d3fc613eb2717a60ccdaac497a9b45b34c58d56ad83b87c5e8ef49c9ce4433ae0ec224d8ec96dfc6530a5e68b2ae0ed2b268182e9f93eeecf6b119db8abc55f690f154bc300cadba9843d1487b8cdf949ae0f7aeaa26e72bfdaf54fde0f))))
(br 97
(br 181
(pk 7 30 0x9482ce2cff76c3f73a03e62c1cc582907ebee0d97e9f2e92bcc7ba2dc9a9b7b18bf255bddbc301578855f6f3654bb6f63a089c4f9bc6bafdf7766f27fbb18ff9b35cde0bb74874f2e98e8c1b13aaafc973c423bc913ef61f6423eed54f7927ba79efc9bcc4e4aac974de47a67222eb09)
(br 143
(br 125
(pk 6 19 0x3ade64f8369b39119959dd5be838f6e75aafc2513a7ace258ac97da7cf625cd5f825a88e05d6ab32b8c4a8663df396133d6e6144c65075f8c3670a4ebb27058b3b0ba84ad)
(br 117
(pk 8 25 0xaa2c9d53fb48f5135eb2385f7cc7bc531c08f7ce33f675e787b6f07b3d540168bac5d94ace5fe01964c0a739296f3da063780567fb1ed8d1a948bade9b43adcf7c31ecdec5798a4fb2d337ac29556551368f53345d25367fb75d58ab6297f717a32f745c2ca765a9b0fbd76f194b23d6880a4a5fe810a44ad59cefb99bd6b278699e4dfba1b76c35e12ff40d1a14803aebf7692b4423b3464f689b9c0533ecec51eeddd667fbe3c32eb5b81f929f78c833d558e760d7881f92814b733c2eed3592cb97a32867dbb66c01f83786df40ace0d816bb2ce63fb62aad76274d82ee750d61)
(pk 9 40 0xcf01b8db1d6ed9a26f373848c24e42f5ad609c2dd5e21fec122eacf0369e5f84b1cd6f0d9ee730b5df617174252d53945b1e2ea0fb25a84f619b7b4a47a35f716a3155d5ef4c862cff675957ed0f7e06fa865c905d34d8f4fbbd08f3ae762b1ec4110e16f8fedfeb625fbdb52cd6e5f91c1859b741fe6f7b5935d377b84b665d8396e59d2d06d9889ac96aea8c5c96a2b230d9c96a9ad5630a362a78c336233ddac59ee5fb17d93c64d689a6d164a4b2fb5bb668b0927bd956cec563f0d4f87bc5a6d86048b6f1ed542aea2062c177db1d9e6a12436bb09596f13a8b4666b842932516149ec65ce124fa6c84c270d9c4fde88bac4b22e94d59cdd95427186f58eb76cd1aab3faed9ee7759560e5ef57b0c279989ac9d6cd86aec0fa7f5c02c5a6c46a7fc363da441a14aefdd026ad3539c8f4de1e1ec4502c34bfd9ad12791a516d5fe240559d1ac753b14b3eb9f7d63d379c90da68b4db9d8f43d93)))
(br 89
(pk 1 0 0xbb)
(br 179
(pk 2 2 0x9f32c5)
(br 186
(pk 8 37 0x318c2a74b3fb1ed9b7506e7c1ec640ce4dbf360b3668221fb42fee6554c25b44c25327d3b49062cc752d7903727e668bd9a2c49518690fccaecd70d9a616f73ec2d55dbae538d5ae21b3621ac4953db9f79fd81faab1e384ad3b936166a412e91b445f69273dc2fa35576bccbfd531a6cde6fb6380fdad88f669ae2e4b7dce538edd679a50172559ad798bcf244e7bbf3c27b02af429)
(br 207
(pk 6 26 0x3597e45bdd789a86eb6fbace81079751b278c38f365dad2ce823dd76b518c306de4d81ef7579241ea875c9fb07aa919058a5d1392b9dd6c4291bec9af4329f11)
(pk 9 37 0x4a53c3ed8dd9857888d32eb26f19bd7898f4d8ef65d82eac97ead2194f83cf3e4c34eecb49e8b278fba5205e2625a49950f02ee104c2bdad792a7b41a369cea610a80a7bc64a276b988d78a3de388d1633423afc86fd9ac1ec6c71e893566fa68aed29f782c495db1c8c2ac664bb03e3dc0f925065ac702e4eb716e302fa2c2de3efdd6ec507aa58e89b5ec2db363cd68d05c95253d80cfb7b8edf70a8764b9ba43afb9ab1e4930dbb4590d558761532ad121bf62d0cc0d8e0badd8441b93cdd23d9849dbcd732b8689d1a0292a5487c320f5434fbb6661a9266f3aa96bcf0b591a6b0bb1cba0089c956ec7b192a63985b36bdd4ba27254f75d8775c497b6f20b256b8df7efb029ef6762bcd04bf629ae8dbdcd4f74f53add84abd40f00deeb3e628d379048985db317d6762957a924338f838c2370d692ba137612092bc9b149f1630adcafadc0bfbfdb1e83b0d02f13017614a897663b5257483d501fbb16f7e30c5e88826cc68a2682951925dda0f486b2e8d3f9202305aaaeded78a06e762a9cfe49326a46d20f05dc9975d49f149ee6310447ee0daae4e68829527c4e1bdaec6fb75e55ecba1dd93)))))))
(br 113
(pk 7 21 0xf5eea9553bac9b5c1b30bede67b11aa98437de431bf5ceba41e9fac99dbee5d54a7f24d3a669ac993f7aeb1c2f735f64c9f8f74c4f939560a385ef372ef1d521d9543b4f3940bbdd7df4c9a72c98921)
(br 110
(pk 8 31 0x31ce15dbd83da4d63262ef637ba9e0b09fced560a81eec2b29953d57889d168da6d8a72f77590d0500fcdaae7ec683eef46c9f8aa109f1e4082ae652aa5d96fa66427efb3ada4d0bd30a5d42a3eaaadd741e09dbe0b05de036ed6d7a6c17276b7fb180cfca7b30364e4de566dc1472158926e159966937ab3669fadf4cb755aec7f9f45decea69c72e7634ec1b21a06eb190ce9e931aad82c71bedd547a6ce7e1583cb2ab7d5232bd73b4985570ab465ecc7d27f4ec653fbb2b07482e0c82def6e3ac175653878b56efbdb34d2c2b5543bf809cfec7f614a0e6ab42a835649e72817ba16a83d52874fec984eeab49538a4b41ad1eddd64dee7083d0a9f23)
(br 106
(br 87
(pk 5 15 0xbfb2755364362bdc4fd757a019fe9b97b566291a7c2553e7b9264f5213909)
(pk 9 34 0xbb8a9f2a5df5bcaeea8113f54868af8ca9c798e266793d3700d844fd9c27b7b674e3be95d74d3c54de7e37b1a6c9d21bbe8553753e3957bc0daa5babd153df74d4ec72b8789f8baf7a6a71c265de4f986acbbf71a62090ad35d324f73baea8bb8c1e6f4a536ef43856430a502a7db08d9b4fb3c25d6f763b7df615a9d76ab4fcaf87a493f55b2612f0a1853ec70da2a7a5d3857a0f07a9f322a8aee8d16112b9b86f81a560f6eec9815cf13efe860f65caa9fea37aa4f7ab9a17ea73fabc933e9c2b69a31bfd7ba6610a5c9098c6fa70c9d590f9a2b81dceaca6e4583f00703751eb7ce4a6417591909842a491ecae631eeaf253706c923d4b806e73089724c1777752be48ae2a4b9ec6d9bed1612ab083e1532eec57d95c953e9c3282df14e27436afbab7f9bd7fb6c63deb3902749328d392ebab5ec554afd8db3251ea5b01d0cd9d568770acd8a4860964f7d0aefb64cdc08f646efa8762bace424867e37f1556574fd7e8d252191a5dd4496de48369f13ec6127242632bbaddf57e81469df4576f745fc2b190a9faa2aa7db601d9a5a8124b189b263b))
(br 117
(pk 9 36 0x648c7e6ebcb3273c57c5057ee548761b2ad937675aafa957ae26f930a366f773f065d7564db816cc5758ae2b17d3763b5c9d296f8ee1d886bd69a6f7623792cf45a6efedd236f9c897d32af1de19cb35d69bf50caa485d585ce5d3171580a0e94abe4f147e56c763fda0684e1db900f6e4dd0c97dd2dee1b4413b5f698acf34f1da25b9ff922b8aed78698ad9c19da6bc63ed5dc24dc15d7fbcc35a60b91305b669c2bf12b1a9b3976bad486b5762b1d295e9c2432ebbd0d00b7a6cd6cd85d58dd45a6c76ab317ef9f2cab34d02aef32276e46d2c41fcb5b92ea5e19ca6ee763b7c3ceab73582e7f3b586bbcae4372cb70d96fa665c1b7d8fef4e4dec987f75a0a94b78caceaac8c03739ca040b6c350a5d0a5d748df1765f4c9573af5de82b48360f64a523201985d59e14d51d6ab63a2642dbacfb9d6f89cc78ff8afb3157513752071c86bd86fc51eea5d58eef76e584e6f2573c15a0d191b64f4c29efa0778cde2eca58e96683955edce8527fdb)
(pk 8 29 0x1df46bafc777f35a32ecfe81139db7f3f32ded8cd3cf30e48075d2c98ec96ea4b88d93df4df0f2ee5265e993f423351e90950fbd13fae2341da7b627dfc964de176d135e90b06699936c54d69483d02c63be9548529fae997d6e72fcf6d992d8e8998ddf4d6c730c28ec77d46af47d5d989af66c62ee38ba9683b242954ab281348edbae7b275432c8d077ef73595c649f06d82b26d30a9dc4f921da6eea83974974e119ed4e1e86d64c5fbb2589c1e1db1c593f27e2b1eb6d8dc81d8c73fe482b9e61459173d2eec983bd230de93fa939324caaca90ed56db5dd3849742b6984ec741b9d20bb36bd590ec7ab71c3768bcb464b756f204d9d939b))))))))))
(br 159
(br 117
(br 136
(br 166
(pk 8 16 0x1e528a63a7fd7b9f68801002c57f73eefd3204ce9566ce989e6c4b3b12da6e11a24e3d330e1d9f70077f6bcd7b85559a6147fac2303a3eea2ea599a5bc3b1eec871399c7b0147a0f31e5c6495b61de7887925330b7844c2d137a3eea8e93704d3b5bb3cfe97bb46cb7dd0ac6f43c59689d2a7934d535e70a58fe1e45c7e3853a4646cc81f1f1e8ff0e117324609a2c1e8fb3d2fba375ed3b46ce41e5bd415a3697554dd6d04c8c1e56c675cf80b339af1fe7091fd)
(pk 9 26 0x4e2f37866eb551bc27d1d317ffc8b23b2608d5fd3fe6f12bf65522b2653c73fe69fd8ac8eaac4c9b231d98e4dbef3c05a765507ec923ab2607e6117bf476c523a9523b135a0e1aba2eb29f9325de5347d13254c337b9f22f693b2ecbb4b30c072b89a7b6f5539ffd3dcbc8ef923ac25debbb564cce01576ed34dba0992a61936f21dbf4453393d573d95c75ce7b2ecbdce89baf559d60f234ec077fd1355194b62222c2608e9a1ccfd9bb1fd8643cec4b6459e5bfaf61d75ef614a5c8d1d308ce92a8119d7630e1dffdd0268b791125a5b4f2ecc9d7b75a42933ff50e3d914ec17df2614f409fe47daf6eb141cfdddb747b03bac5da361a671edffc51069399e9e679fe759d9af4ba67567a99847ec58ce7f25e5b21f74c22d3fc9715f41fc67dbff8d9e8c38c83a89ddec891dbc3780bb861f9e8995b47ec5963b140997d30a5b40da2872d19117933cff03f34555d6cad23cb45f5ceb1de513bb3310ed3bb1ffbb5a4479028ffca0c2b2b661a7696c87dd10fba4691e15f41e4afea26419145b7))
(br 118
(br 166
(pk 8 25 0x79c7205b2f20998fa7765debcebde40eda3601eabf44b63ad2dc3a2d83315e5d465fa8d1a5a968fd2cc1d7691816d8b2cac4d5bb0b678beb9f04d364e2d0f30c5a8756c7b5d97432868d0742b13867aa6ee4d063d55699684e1fba4d99d1fadf6e7b29bbc820f2ef1f3cd3ea01bca3aab3f79c8cba475efb237e29a2c2199bcbcc7476da79a3ac520bb4de0096fa6ef17ebc3f4276e831901d6b663c07f24bf504f553a40352409a6d2c976135f6d4740db4c0254dd96d30dcf2febdf)
(br 174
(pk 8 28 0xdf1cb5e3dfd25e7d9c4cf8c9aac931ed4ce7fabfe8d0d7fef5aa75e4c2792f0633548c9279effaac5f51ac50f00fdf0ef3d8a009151a8ccf3ffd6046bfaad01da1f7ff55b34466899a39e62ebd2e7bd50cccb7db77637ff4a65a21ff4261ea37fd8abb1482781c37699fb5957c8dd42b0272e32c377d1a6fe398f77e4871cb1464c93298f5025a45ff576aa4087b6f74f2434b95b4b6e7cf3c56bcc3005542959c1edb5d18fe58483b7dba3d4dc1336f23a1f7fd5f7b93cea8c6bc8fc7591c1d6fbcf6c8614b1ea6a6e324519aa6eccaf265d99efd3d6e93c3c817db087eefa76159e93cb6265de29d48c430f5d235764f79f9d9)
(pk 9 29 0x3f51fb1e4129feaced301d55769d803d65730b67aa586e73bd8430d9593f3f645e33d76de951771d30a286fc754a763fd8f25576eb7e9999e30e3aa917d269b6277eee936eb679244d6eaec9573a3eede7c8ed930cdfa6f17d73f8a7eb4cf6c56cdda098bd9fae69bc9860089aeabbd7aac9b03c73ca6ef62bc9d6ee3a787567b2ee5c8ea59248ed57388ef9d73155caac22f0b63aab64cbe26c9c61b5ec041eb267ea9a0e3a01c9a8fc8eb080b2b6c517e260c9dd929799241759d958bdb2336e9ba8b9fee2aa05a65e4dda601cc90d55065e2e42feff19d0bffe25a23caeb4ffc7e2d56cc33fe2aa5f5e4c726814bd541a74d346c51a7d45e0dae81dffcff993d1ee5f36124679e5d0f791eea6cf593314e52eb26953b5ecb27d623752d656a94b94f1cd3d731e6669f930fcbc17a4c7af36bd2cc8a5a277b5a2db56eec816dac9adad37eb9d679ff271781f364199ddd8d)))
(br 115
(br 174
(br 109
(pk 7 22 0x67889a7be00fbe69f54f3cc0ff1e6d19aced765f3e52baa3dbacc83c4f46ff9e470ffcf826032ce83a185f4ed75a7b91be7fad3cc1d19bed131e92b39f3b62d528e92c8a7b1983e4a027d66fbda0ed23dd54b92d67d13114ff2532bcf1ca48956767a796bccf31e3af1d6f345ec90dda72d10ce5e299e038bf1a69a3)
(pk 9 27 0xe7efe1d560ad9faf17cdd4667a4805878c981fb44d939f09e23f5eed62ece7a1f6e80772d1233cf48e437d334c7b566c9a7676fa365eccaece6d34c0fd03267cd9f704fb21e327beaa43e4592f4c888625ebd68b63421ebd0a4b44c7a3ea76aa3fcb4d781ccf8b47e0991889a603f2d40f5e6c91fbdf9988f35fe679e8e79034a551def87a03c6897d937c4a674c0f7200fa613365196a0775fc1b500d6bd568120e0161fb61480f8f537799bbefb2d3198951bf6d9f0306e0fdae6bc6d1fc1b428f5b689a6fb221716814691a44acd5248c9ceb5eb48769ee9162f8be93dbe0fdec3780faa48a8d19b3e019afa29e02e7435b36ef12341f96b5e819b6952ac526cd9c6625695b5f9f0078d5520f84c296dbddcf521c33cf886d3229ec6f4758ad155bce1ccafaa77ba1fe4ef762c8733a8397fee02c45e9aa48b723d7534f753cd7878c2dd51d275ada2db34092c7fa0e33af722bb568eb238b4181f83cb4969b8cea521d9169eedcf0dfbaed4b607e467b6897cd78b54c0b6328517dba4a278dcb))
(br 120
(pk 6 22 0x25495ef1905c0215f6fc96ce1d73adbcd7451c266553fc77f5b9d47d6d8068eb7feecad64dcf8f78e6bcbe15aac278b049b6da236aaac9a06072accbfbca14d7cba47856ea2f8ff8d)
(br 111
(pk 8 25 0xf4965f9c97e7fa3aab59333f9f7f0da73d77c4d3499d17fbe074684f9a0febfdf4b8cbd87fcf46c0d9a8d99e96220bb840c81dfc6bbdefac983d2905d024bdd06df5bfc1ad0c92d1fb34e1409c88b74064748eafc37ce3aafdeca57d601e02392f88d5fb3ccdeec720faddeb3a6f894c18977d3b72f0b1f5cd341952275fadbbe0dab29d85c5ff58cf1e75f397e8d5a0cdd6f6f7c04bdd63287cc368aad64c972774cab1580f8f50706c0739c26018e44077cb4e756507cce9d64a0589a7397cd2d38d1beab17c96f603e3d6ba34e7af9)
(pk 9 23 0xdd6f9e84fda3fc3b23a5f35e4d7bb666e84ee11fe2fa5129931af3d226bdee1d03b527ba3a9d83d3c4bc185672d3078f41b30b0ad6b60f6cc4e0704c098951d63aadded387692d1ee07ebbe06cf70f6addaa9cb464392ae112a3a02b33ba5fa307a5d527081c1b83e7692d81cbc41ebd2db9d8eeb04c4d67a357e15a0ff90be4519d135dac76ba1d9e8d07e17e2c00f071acf04cd9c59ca3f629868773b1c03df8bfdf4a5ff5a0f81600e7a2b37f5644559bb2da541f3976aa5d68b0ad9ec74f8f91ad7b7413c193dba87751791476f73d8662b6b83bc71c9e115df906d2811346516dd785a64f7543a3f3fd59eef307b4c645fda37efc5b9e46b7e0c4d2fc8b5ea46ffbaac5ef30dd1313b5ec7334cdaec04e191ad7aac9ef267d4a199e97e7095fcb6ffb5ae4563a3af2eb27a267db473d1aa935cf3e775e76bee3e2ff7e1ce71d91db26ddc54b))))
(br 100
(br 174
(pk 8 28 0x40f9e989cad9746759e5317d46a5c8aed7b4ec7b8384757ccb13a3a11c957db3d4d7541576deaa73e7b559cfb7a598bee38d3c5df0c99986f2592633d31965852ddff8c56f751906c292f83367e988a59aabfe2fbb5292b614b7c3c7bb39be6ee7fbb6c474be378cedbcba8de44c5fc5038dfa4ffbf8238a42ffb8030f0c5dd27bf226664b88ac37491d33a44c3c6ff7cf34daf6eef86bf480edf1979c50799f1fa9d9)
(pk 9 25 0x4741e3b267eb993cb9feccf330bceb6ca59ecd9f0daf79565dac5273013cf5b15de8eb641edb750ce4bc3571d66f13979de668ed9ca933e3ac513b5d8f29345923294badb62707d51133373b5c0a19a3ad133dbdae77f9acec944d569a6c89dde7b17a5c4dd2f539e0f73b1f2c70aa58a3872cdea6b08c35b666ac25b7bfeef4b33bf3de6818fbc35db76346641a3fd5aa86b612d159e2f5507edf4efdced06b646a56a470fb8a98d19b660fcd7e7402c678591ad9d7885ffc7437a2c952bb17b62638466f76eb1f7cc7270671a8eb7db313b1c95fb0baf754edab4ef4c8334daf0edf6db8d229f7809b6a623c934eec33aa6dd59fff779b26228bb8ea5a0d2cd542977aade4cfeb3d838575deabd31964b5d5513593315ec4b35f2e85b4b301c93256eea44bea6be7646bacde37d932f1a3526bfb4294ec9566953567b07aaa0564d92ea46f933e9a89ecdce69976de9d8bc6fc9550a414f5f733ca64e67a3ac25f0c96dc7ce163a5b1470a1f9521d2549b07417681b95aab7ceb7d938e146c2d96b654a59c2c7cf1f65e8394d96bb3fa048d8ad955fb9571625bdd9e0ef69be7089f0b0649c7630bed754bb45769b6fb74c51db9d33bf))
(pk 9 26 0xa6dbebda4c8674dda61e29cb4444ede2cc5465df78c5bb45b1eb38bd575dce77b095277e79987a79db8c849c5ed54889af46ab7e07b53de491130cd332b7550f54d76adc865d1947d65514e2eaceb11191e806467bea5b92d169e1597b59f75894d3d7a3aebd943e3df994dcf8a4306c64d6d216aaceab57dd45fbe4691acf47e4f136a4c3464cf76e61ada828f602a9bd65d88e59967a01361b9fb746d582ef5ef9cb9d1a49aa2797e38df0be94968d5da2c73022f2280ba613999f78f64c6111a64d7df73bf8fe03a59d4842c4f56fc454b3c1a6f99d2359e5d3ea1c6f994b00edf1fcce0c4512a6121c1dbf7f6bac99fe73afd769275b5c273396ceb09efc4d24d1a4943e387adf698164068977e6c456fa5b461fcf48896eb3b635cf5654afd92d283aac4d17a049233468acd792a791a3227439292506d215a6cbee1)))))
(br 122
(br 115
(br 166
(pk 9 27 0x787859bdcf94dbfc29049ce6b3cd387195f272436f919bfd1a7b0da1464cf6ffb35ee7eda7d934c2cc5926e89e51a41076ac15f8455a5919cbad89c122f6ff1fedb4be28ca350e56ce26179587be173e35cf787d646e3a36f45695559bc7f82ed7889a9fd0e1fc4e6985c2d93a389184c327d683edf2371c0723f0ed49e41ef98d0ac4e873ce16412366e13a3219cb7cb692a27d788f4425db44e437daadbccfc51dc649a254930a26e166bd2d3955b5e1e558e23e80f6d13b159e873c935af68e24b0a6c7b252d8a6f726966eb66a324647e7d656870ac9b937b414e39975676a4fb8e5e1925e44d758c998e232c497f7167b5fda5ef901c0f43f0017f09726d31923350e9961ef9094deac4b83e37c4b932552ed33f9a9fe6587b7f1973a2337eb6254d1711fe2232dd874a1dc0feb784f4398d7580cfe8bd897b66ee58ee9f3aceb272f77519bacf4baf4dd3e9d7beab1355b196eb6ea5e02230fbe4da12b477c4a66f746b48e4bc4adb6af08adf59db52e765f5b09fdfc70e5fc8d5)
(br 182
(pk 8 27 0x326bc36259af3d3932fbf9ae2b0f72c6c92dfe147b896ba305fd7cf1afdaf72f056e4c88d93d92bcc863d65f691f589663da8e524cd8e38b1c17bcc8ac711b5bbd19d49baf7ab0cebb4b45d642c449552564cd4ad64d0763a05c80b00dde15873aec0552ab19b4d8ed596090d93ef3aa1dcc85f5ae4c44ef716288fd5eb391ddda2b3bcf409d49525e25e7964d2986a7ca927fcc4b13688959e66c7f24159e336472590b37759af3d3ad9c86c9f798958f39f72f49fcb1dafe83a041b00c9f23aa768cc9f553dc4d8e00d9756dd0f)
(pk 8 33 0x8fc3bb1d1fd489ec537fcd70d8e6f138d6dafcd0a58a453789dcf94ce18da62cbb45b64b03fcf2484ff6798cd78892aa531d2a03d2897cd3e3930927e7423f2292c973fad9add254059c5f71f07bcf799ddcfb1c4bd7558a4372653d70c7f354e2e751f4dc9a25e71d757dc198e28cb261e965e607e7a3f1351f4a77fb8256894ff074c2d3e6bf3e256f3df45ce5f095ded9bedcb9362bdc5e29e7b6dcf9edaf03ca6773d8bdee9f65b9e26799e6cf7278ec53ed14c76a71379549af743a26cd17d967f33c4b745633f5db3249c51f89f2713f1f1b327b049227cfeb3accccf4b0953e4906d1f8996d2fa19e8867ce3ff3ef71342fb7917b45eb88c83cee6f2dab)))
(br 123
(pk 9 35 0x17e5d92cbd3768b0129a0abd0bc5edfb9688ff6ce9b05ce617b91429a7e115e05562f89aed6792bfedd27c4f974ef1a8d8be97139149f01f678f5ff2bec9848f82e4177b66875d8f4e59fd6d13fe1d0f75e22c163aac715fbacf74f83a26aadbc3bdfb66268becf7b9e1c717d2555696f4c27dbf749b8292fa54617dff688489dda5ddfaa4c3c98a95b3655afdfca967a7e221e4f5511af33644ae18c987feb5d8beefed11a959c8d67b1425af9fa0c9e4b074328d5ad95c96cf4530d654be8f69544d0214e353e29e88bd8d6892aabc7738a9cf612349a4684bacfe4f2722627558cb3d1a4a93e4694ab3668a9fb9dcf82ec52b93ecf148e4429e8ff540755a0a0161eeb468c98bea584baba607b0296eb73e0391656c7085dd92b5203a83b9759f4aa4e68a7e7f83185d65368b5e9662689c440592a32ee1c19d234fa3fd9576d4a1c4e2693a7f04d07258ac4fd2e6c46d59856727c44c8bbeb2d73b45da5e0a4fe392568de91b8dff9)
(br 99
(pk 5 15 0x5575b1d366f2a5a61eab92d4448c5ef23d2d7fc5f40b93)
(br 146
(pk 6 21 0x1a6a96f4a66469f829ab13457d78bcab4a8664e25c112a79775433174eec50791bb7c8be342533cf27def9272ff8e302dd)
(pk 9 32 0x348f48d1a0b48e3765b3a6fc7baf3d836176ff4c46de5713faed129ac99ba5a571597e5e4534fdc4ac20f7499b5128af0ed991496c13fc47471a6ba0ee397e9b1fed112e99141d299ecc2c751cb564eaf25ff278897669aac66b26bb0bba7d6c35d34a97a9ad8ff2ccb267d1771c2b69c94093d064b60bff5469b572661198bd8e71720974dcef827da7da7121974c26f10ead64c6792e76f9cb1d02ff8f43c0f5fc1e89d057fed35eed4ad141f1fea9565594dc9b17b42b23078ed8d5ad15c34a87aab27c8cc20125d0eafa6c7a7f2d34d7e4e2d1583c9f91bdad17113e613b75d15a8fe75b6a5afb6095c8a610e9a64fc579523554199eae1b1e773d852e7da2610ad3f130cc9f4fdae61552f0fb71d12d64741f1adda0a0f1eaac1dc73933d9dd64d8a689989532696c5e3fb093ed999f8e576b98e8a19c4d827fe4a07c84a9c59e2f6169fa1c9e616cd8e20fcbbb53fbf2fc679522e49c9d5074250204cedbb726d99e4cc2b419c9879158219bf93ed79dbaeeb2788849196e9bfe72df04533cf0753b2eb5f13a9)))))
(br 157
(br 102
(pk 7 24 0x556380f63b4e34c75a4a2adaec91d63cb3259c98d43c966c4297d3b232156b1dc724d963f26343de4c0fc66d775b1cd5af09396cea46ad144d831a5ad96992f25027125390945011cf71a4b0f5c58f924d1a5a7930e4dd245ea388879b1f1a469e92e0519967d73145f4b9287178eed9d37d9c84a07cbfedf)
(br 146
(pk 8 33 0x2dcd3d91d234d7a5b46a2d531dc91fd29929255df40f93ca789f47574d246149bcc36fa26272544d257fd16493889324264d99c4a62e92f11774d7f913eab7c1ef30a570d2cbc26f4ae7c03ecc470a4147e8989a1c9784d13ee41a492a0987faabce69a4253e2aa567889ac7905597b1be941eb3b9f0ad1b06ce47f82614b44b5f68b7bbc226904dedd669ee3e09f0d7715529ba26ac8fb5c1e5a3fb0b06cefe4de26a29af35e27470e47e8512a5f46ff77d790412d7b743b458ff784b6f2609a99e4fe4d3750e1204c9f9d16bcc1f1fc9d11f9aa0ecb5171a3f80f85fee31a07cdf363a16c748ee938a362f3d89d8d0935e41adaa83e3319c8d0989a4fa9fd)
(br 182
(pk 9 30 0x2a8ff92db379ec975e6188cd78ec4b8521672b5b0a928f5827b07fea3f72613c748f5c4fd4e81fd19391497fa5a8fee81cd2928b2544689e4e8d57db1e3fd4a7eabf21ffc9a0f8cd21925021501fcbf4766496bd8fe2b0771b079a4f716699488b1dabe7b07aa5c9b4dc41a75fc9eff43b2180ae4c7ae468c2a2c933711896f40ac9eaee8f3a49f38a6e0daad52574fcf31d8902b24b66eb091e93eab7f6eedb519c271c4f23b1035b7ceada8fd1b19c966ed547cf61387b1db360995a48ce93a4aa2c26118ecd3e4ffe1a8fe1de923ee28d83dc9a2f242502729bb6dbaff9e489247b6db74cf3627c6bb68119d0a4b3d8260f112545a6ce23927fcb65c9ae8039396bc2aa19a7e5e8eda83b727164d99c6a059921326ea4fb8f88a144a7f4953f2ea6f5c72c9f72a51ff58aaa964b5d790bff2f)
(pk 9 29 0x35e6bdec554ffce94dbfedb35e3b170def74853f823ebc66877fc1b0a7164d7b4f4b0d0c999a15b62fb9a254e32d8cea2c1312ad7a7fbe3393c8fffe649a7c88b7de13919db736797ec3904df1d03baa6f3c9ee7e4519dc9ae8471d13e3b3f4ccba158cec5531bad7895c99690d2b8825746d9047a7e5d31fa66bc13db8e8d3554a1b01dd54a9fa7c61cd9e188bc915ff7da6c8b25a5d5362890db3cc76a8cfaf04cad8265b6294dff4db932a83b9215eb9af33411cc34edff19dde8b0995b1fd70f75b71d429af4523f6f27f2d80a378047c775edd6cd858902e0f6da15c9a3e15abe5d7fd4c669b3db17acfd797fce4c76fb5b5af2b97b9f26c359fb158b28289a2fa81f222df07aabf49fb248c2620a99fa8a17c29fbd67ebae1c09a54f63f70dd7325fb1d3f48ee4bac826f785ff7ddb4359fbad745ddbc7))))
(br 167
(br 146
(pk 7 26 0x9746777384873f7a3557541fe81e9e49648131af675db88d68f70201f96f7bb9f81dc028d0cf91653742bcda279d7603fac7a05d576eb7383f49bcf5925a6f30ba8cab283806570143ddd1d7f50c9e7b4fd523df7a6ec78c334c756e0dbad1aef5647fa1464050dcf7e4fd0fd92ec1eaa12df2791a0574c938bf4ce1cf97af9b)
(pk 9 33 0xc8e8f5e80d51c009bd6776b1e14aa48a24479a6fc288da91be14dc868fbafeb9c1dbfb1ef303f47e9b852ed22cb0d0fe9bdb804467a27934df4521a3ecd23ed4ebdea9fd1dcce5b91d911b92aa9fb1d74c23f9ab348a5bb25cf915ce9f84a0575def63afeb7d5f73bbc8dff30a7eaa1e1bc92aa9db35dffa8b0796e0937a3467235eff5deffeea8e9faa58e1313f6fa0e45548520f77d56cdd81e07eccd8096ab7d24f6470042910d77abec7460f00c775d31e5751c7a71549140507ecace2e903c7cd9ed3f0976cda5fb1a4dc7daf134292325ed4753f639363b075a2a3e4822058cbaabe5d0ec09b8b1d76b39ee1dbee7f201d9be1e0614babdd16710165a07e7b07db9741d96987365d912069ec77ff2c1e8b7d7a341d371bf8f1d92d1f03bea8646bdfea7e6fb9c371e9243c1d99cc95d095d64b47ddffa7b1c635da7eb79fab41e5d4ff6c446a0791fe9fb0354c96cdd8297e9a4ee7f87027f51ac7a061db53f7acc99face16fea34e2ef07826c787602ec9edbfe469c3969c72c658ec7ad90769fe4997da23427c993dd281e976f8492e99bc4502db9bbf))
(br 109
(pk 8 29 0x63d8a17f789b3679f8a4b67f4fedea45bbfaac7e6781654907d0efcc507c7c01c1c3d71cb63b498a9f63d54d133abf00fde98fb39531f69a3f0bfaf13e715f81c8fa26bf19a0f929dbb39b2a5e61b35d7e5e17a6c5d79b1f538e06ced550f14f8ced30fc925ccbbce4242f87bd7937d69fbb6a4978fa3f03f2df3de625a501603f2fad988e97d2a759798b7e7592adc072541317b89a38e13971a1498e2b25fc52be8df612ed63cef0bf8b5201f4c67552eb483e043249749afc538badae63d489fed07bbcaad9c799307c4999ce4642635aa8edf)
(br 123
(pk 8 37 0x44c0bc691aa51d655ce125f016ffecb880f89a7f00c44d3b1bd2836bd754291a8dc44d4bb15eeedd169b1d7eaa09d7b3c5e0f0158af0b83f0ef7738ee8c8a8ebc3085cac384074c873fc1da5855d430c3b05cf64567bddcf03e4c4b33aef35e7a8d8e56f540ac97af38a796e1e5faaa509cb74b22a2ce21592c6feaef75da2fbfe185995538eead083aa974ecf66f5dee83d0ee4c0593c7f90d16158beffbb58e13549ba5e9ff588de4ddeed0edff2e9cb4db6c56bd9e273f83c9f3668b6c96aaf76391)
(br 177
(pk 9 34 0x16fb2f73d9a872f66a8b75778facd4392ce24f3792ed90c1e1e864337e6fdbb93880e0ee142acd25469596a3b8796ba96e1ea142a09a368b6b83cb42b75cf3519e5c0f0ec7a8d01d6ec7b5cb46e06d18154b91719d0d6d7e56cd73c8ce58faa1380421766dd59254692c0387aab347a0adce98071ecabbee464727f85622e3b0c3aad5d40ec9dbeef7130b871acb86693d54afe139eb159545a1dbe5a838776ecf256682e37a5914bf771ce1a119c92904b4f6a9571e08ac373ae1eb6cb7cf46b5c548d5f8bfeddec2695457a82a3930cc9151a7175353389fd040483b64ac8aef91757c1e7b01de79867b7722e46714f37ccdff11c59683bea7eb491b516e451d9ec1e331ebfe65371c4be0acfcbaa6611c9af5fa348b8f4d58354bf33b1e1943784377538a2cb4bc4ecd74eec44922dcce935e2452082ecd250c8ee1c774ec7fb34f68d434e27f1e90e070876e8c47dffa33278beff83b6a19f72e98576abba0f4fc5ec7e4c4f9b)
(pk 9 40 0x338d6cea4192ff70cf1ccf8e8ba387a617c2f9bd119f8eca8cdb6f70783b7e5fc381e5d38b1cc2bf2691dd79592e8a426ceccf927f69428545eed1feafb14034ddf645da28b6e9fd0fb4a9a7843632d78dfa623a8633b5d4d5d34a6e5d458f50e19cb9c9dfb6e6c753d85176ae496bbc3b6352e4af75f8cd3755c9726879f803da6263f98f2e0f00f9334e29576e3724a9320951eaf117915b3c962a071a773080f90e15ff20e0da0662e88fa6743a7c7b156a357208d42b568b5e7721aa919dbeff8be95094fb4d186705dd35358a71c9438cb4919ca147f9fc2adeff8bedfb704de7cb8269d91a5f6bc64b4b7ddc969429928ce516153ff3e726a636d3e92810cc8b04c4dc4e59b9d9533c492cf27931c6141b2e81e46fba31be5c9bbffa2036deff9a8cd3f4ed020fd2408b76f38fb8f5c84a44eddc69a689ae289bb89a8a833de8953fde350063fc8d36c54bb2ad14df25fc64b88cdf8b73397eb704c97c9ebc3ce34670791b89fd6e6a9257d4dd33452e0e8f479dba6ed785fc538a3f134dafcc23363cd568de7117f1a0f43b66d76f644547))))))))
(br 165
(br 122
(br 166
(br 177
(pk 8 29 0x26e579efb13925372eb74bc67598cf13f951c835e67baa1feaed8659e84ab3b0785f05905b780246a71c5e59f52556789df78c3fe7bcccdc808c983cdec637f3e6da36576d0c7d7cbacb04fbf54accc8cd4ef332e0b31fdf932e6c8cf245ba55db07b0c3fe3005ba61b7c01b8a9cde0f23416874a26e5512c6dfe6f6299b9eb3adaacaecaaba3359a1c8c714a9b2183da83731c1603b0341667d9c0179929ecb692c24c8cc27c75472e26f0bcf5592307e53c95f01d42712def6eaeeb34dc8c61ed9e5a8e294f394012e87b05b2a13f994c1fb26317aa9c4d59793)
(br 123
(pk 6 26 0x8d85a1c136557a12710aa15372520b22bb3ef6de6c9315083dc98c8e495059196a9de6fbf27d969a2ed158c83f1a0a3f84d51c5f67a31ad23a9)
(pk 9 31 0x9a38cd060ea0b28ee69b3d90cc7de093edce6e55491e6b36ac55392986fbbcc0dfcec9c4b4aa65cf4da1ce26abbdb2a9136d18db25bb5e70b7b9ede64317b150a9f1e5cc8d765a7153bdd8a82e9a5b4e7933932eaf482d6aec8c7bf6a74c752619ee7b4903a46874a5da103b859f6f77111a7c0d99e482ea30bfeccfa71975fdcbb4f92e48a909d97ef25de22e61230bed330673eb30f55984d35e6de329cd9f54950f47217599ed4e3304f59925e642bb3da9c66feef352a9797536712d6c90c423332d53dbccc3629afa4aa700fc9bcaa8c6f4f8732338e8d3529137599907b93c788595476b92dcfb65365acd12879e1f312fdcaa12ae67b17b2b0964f5b6ca6d1fbdc7ded38a0d4e27cf69b8203e4036b84753bcc5ec5159f9096f993c93f7651c9fdb389690959878ccf3b26fc78e612a96a910947fed0935b69c54fc9a0b3b466d904ed8139588a47a16b304a1f85f7cdce9cee23c0fcc2caae4c4938bade39e29b31fa9c71f704826ab6da23376e69da19ecb34ef6f799ed8a4dfb05adf3573648bc6b59a0bb69bd8af265333d1ef54edc93676d4e7ba9c824a731159c257a4f90755e72955934d04d4a353)))
(br 143
(pk 8 35 0x417a3cf95514c362b5c4bb689c291992e86129bb2497195705caef0d113c8974eedda3b7c7abdc6828caac87598654a7740eab2b1392a437de7a9d7628f55a918ca465dd1558940173f05ec9d6ab04d599a854c36f92cd9f6e24164b4ddbfd698cd95a5597855cfb9d64856bb27b3d544dcb3444e43c2c466ce5b0536a751c949ec909d3a0985641666153fab3249a94727d565627e7b0b0cc9abbed27c2780612b38ca1d4ee74c322e50a99215a320b06d3760854efd91eb272c2fdf00b73ecad2e1256d0fb0b63d1b2299a47924cb225589c9a11acccb9e4f84a15a5c4f94858cd55db5954ab9505919aaecb5f672323d76c4c567372320bd953)
(br 178
(br 139
(pk 9 30 0x2f45e655d3f8ccaeef394bb74ef078d95dcad4131adae27679a90b1acb8265d609477f416a8446e32b592a5d59429742a77139fd3642dba834dd566f1eb67fe32d54211cb1dacb53a7b2b88d1aaca9b6caacdfbe51cc807f96861af94d68e4983a30c9c609ad53f92c6489bc7a434d9c5b3d63acf4936092a157a35a2eca26888efa25c34222f96252548afe20d3c3cd13bb5dde80692e79d65f01ddf9733da9de33786c05956bace122faab3bb1ceb452afb4206bd90d61b560e8490d21f9166b862fa3f623c4429639da77d13ad156744eda228945feb5adb0c4ad14a86afa77b24f76de7c7b229862f934736cab85e4a6fecb2b5c1f9f2d9c8b6b167ac4d2712d05049def51f11089932a7461e09fc94b509ea84e3becef86bbd274266c934b6bb75cd1115df3fec720ad7d13769d65eac8ae43a20d9ce6606ccb2c570f649d7944b4bd53c265af5dc12382d93d288d585d55b690fc7c6622d595c853675e78cef873e43d6bddf199db56f0ced32fbd701f9)
(br 123
(pk 8 25 0x5709c6b94b67ca76e253b6724256de7fc9acf23fba7d9da41faf8c9802779ebc28cf0ffc573b5bf246fa91172f3ed2d68c81eb7b4537215a6b7fc882f3cbbadab09c45b2329dbfedd37bf8b5bfb54a0eab772a65cde02dcf9e154aafc8d6ab42b45bb2851e9e5b28c4d3f93a09c160aee2325f55a50f4d619ab73e21a92a4554e9bb24deffb753c17a7a6e7f114164abd7fc85baf709378dec947c98735bab11f21e60d5)
(pk 9 35 0x2757a22d7ab17c25ee42c828540fec2a4a3bb507b1e2da2eb9bddcf84b750551f7c641e416cf55e52dbae4ac7894cff2d66f884d6e7e0bef3ec89945404e8f96b54112f6f06f994175622e6d13953bbd19c46aa38c91cdcf728e07ef2d12fe4c82dfc07d82dd07a766a9ba8e81a95a0e79829674309114d837562adce9ae7c2a112f20bcf2d428ae82c1ede37f26710bf29e8a7cf3300172664ee9ed90955b5ad3b6092c841e5d35793f8bcca970af359ed70fbdac349e245139b2eed627a58de33b3a656da4b9e92e87e67c4c85907ec2f9b896ed3266cb1d8a27268e2130cd28ef977ba8e00607e13932504ce656d82656b779dd2e6a5af27f8e24a7f2f85f3599e472e4f1e21ad1f67f68be6add3ff3e6ed53c968fbf2cf2f89705a0fb75c9aa8e27f6a213fc2f9b884cc9ef703655fb794d907ef974437bec67bfd9e9762c95c5b05d481ad1b8b2cbb7417d1bc90b283acd5a217a27f08e5c26793fc9635aa4dc3d3617c8e0b3453eaf243c80356570c8cf7dba81b9312d689d4d53873e4485a14ca9a1f569977c1343afe09974bc7fef6cc160bde4c8f53c1e55a31e1b3d8e0e92826df27aa52c95cba0f23005ded982dbc2a7135eb)))
(br 167
(pk 5 16 0xe26f23fb2aa1ada5990b4ec2b081afe82c4ae6d741a6cb495)
(br 146
(pk 7 23 0xfc13399fd363672464c97130fbc1e3213f9a9fc91347f289eae3253d82ffb74f264debb3313fdc920df96e23326f97931c51830ebfe4feeb4ec372bb9337bce9a82c4679c9730a6f93983f5664d09e7b6591bad2ec94166190bf23e89d3b39d54a2527e7969ae1295)
(br 212
(pk 7 27 0x275cd9237e791a0b7bbfeaa97d76894c5577bfe41aa9004df8fd66bbdf93344d61adb2440d48f416660f3d75993867058dfee02b14e6b86e77988c7e19b3d2a1975b3c8de6e4c82a964bddff5537c7cc92549aa693ed91549c951349f5eb65367fcb6684bb513)
(br 187
(pk 5 12 0x326b3cf159e7e3bfe09f1cbc24cfa6bdc9f3ed59e5802ed)
(br 188
(pk 6 20 0x567d66a4a89cf6efcf197d94c9f29dafbcd607e4b5b440d0d6c868c98be9ecc379c4c27d733cccef26bdc5e5a45)
(pk 9 32 0x566d576149048a57aaf0d03655a2af8abd6575df783c7a4667b9bcd4d7265309f2c32ace9cc2f24f0fb89e66061d66f753597a3de3ea1c664b21f9be03eb37f1a2c94bd66df785c98cc82896a19a0d325c446df7269f1ff2c63ea8ccc86af23359a6ce2a6b2a334dc1e4641ae4d05f591b00cf27973aa7a39f98e607d67ff27061d6657186a64ecb228ff37cf5ff01607e65f5c7c567a24520d19379bdcae3302db0b148aec9a70a627ecf878b149de612eb7be529c14f9b5a5004a76556668e5af47aaa5747c82417ee3375fd8c33520b55e5362783f20d63cace9d9e25662914e5919959aaa2954d44541b859928c07ed679cb04e78031331cc7accae4fb284820b9bc91423bcd6727bed9e4ee4dae82ce45ea3a0d97559a6b895f64ea380248f4f881a5accc2c4b65accf053acc9cc33960852a777b9b93416cb0062613eaccb59e4ee4c2b7fdb2fb65b445f1f1963cd28c895ab2cf1736793b93005e16ca0b657d8bcf42acbb2a9cb59e4e29a0959abb1505bedd6c7fb45af9235beda266950a614d2b2d92148bef7d6632f0c0548f1ab0ccf7b09d5d6704f98cf4b4d179d66667e1600bedee4d1de45617d6ca730bda81fb1c95649974e33a9)))))))))
(br 117
(br 167
(br 118
(pk 6 15 0x32edeca3fbb711b9bc8db4b19b5bb5e6dd3d4d5b5de1036ff6f2ef4b2b692eaaa5364ea362f)
(br 160
(pk 5 18 0x17ad1983c9d6f826ca17e4aa8f2b72ce7c8a04e608a5934b6bfe321abb)
(br 146
(pk 7 27 0x23057de5c32178dadcf8c9b2b21ac2d1f66a1de64a917de5bb0c61c7493e4c64b7fc92dd40a76071f78e0c619cda2f32baf448e8fa36ea7b77ec832e61e07b786b25f99b10dde9e2ba3ab4ca6ff7)
(pk 9 30 0x1b665ffb7c33aabd648d74d0cfb86b32e67581c03f56d68dbe7d8e196b01675a6826bb2d64a316bce58a3a5464d789069b31f64b788b1019d864873379649bceea6b2d3c4637f9ae3f4ed70cb86adad6cb5b3fd16ea23c95a556cf78b52c75f3e9e75969de6c4df3e5a4aef2591365f63d37a9a2797b2d54ee059165a22fb8123f2d7d89aef3baa888bdfc4f5e894cbec4d55779984f220f1ae6d40466ef6e9ddf673eb4fbeb3aea9cfc08b40ba3805b116ea78afe532ef42c8ceae19f7039599207fb5ad2f6c93afb77a0c86811eba826ff83c8d372e26c7b3d4b83cb5da6fcaabbe2bf36835c32f19bbd07534cb55b27b739de5c83eca96535958b33eef13fa8e2a06a0bbe9401fa6ae8b6a76f4854f4080ebed294749e432ea9bbeeaca7a29a82b2af4ba09bbf7d18b54dc90ef179ff2e47e9f96278f5472ea05d48f93c92db75be79a6a7609dbb0fcc3f4b32c89169e25d30fcbcdf535ba3fd5f77968bcbaad970dd48cda19ca7fe044e8b5deab9e3))))
(br 177
(br 123
(pk 7 26 0x3cb3c2f12fcfe486eda90151d256166b1874d0ec9497bbaa7ce330c4d21f826c2c23b9d1d3daefec5be6358ade32f8ddafb7907b654df8b6dcf3374450a3dc7b210d6b7518b7c6fe21e296e1e77f5)
(pk 9 33 0xcff29d89aca4357eb6bfe0dfa6ba91596ce4a7b7795d169b27889dfc96ca4135e23fca6b7fc8b4c87d658b252de2ddd7261fe4479cb2d8452e4beec188199750cadff85a6446a454ada0219794f29a35acead4daa4deafb93169127bfe07187fd7bcbcf0802d12bacfabe5d3baceef19876b70169f18a6b2cbbf8abde673fe63ab8e29aaf8b65222df2780ae4f18d695ff79a3abb5bb1c674319444be8e19bbd7e8f95d0e4f7fd3b4d9bd958cf4e7c3d8ad9185bc266c51ec2d94a0f18f4c78e2da385e00914c333a3ab7fb41cfb57d0c82e79d61f0fbf37692bfecf229ecae7a1ee30f61f0f66c9e5bb235bfec7474956e8730dbe17c7d4727b3c67ab6b7475e61ad94c1719d7e8747db39492c50bccaf6bf21661a0ed93b934ca2dc6198bd9e8e9864a0f9b19cfe4e64ea6789c5f507633def0bb0639f28cebf30c85867d96f990cf054a58479b30fbbc0bb635a6d9a1b89caef34ec94de359062735b351f0e836dd7266f6567b21abb12d9eb4cda94393c672f3cf78f51d6cb141e5f))
(br 197
(br 123
(pk 7 24 0x3c95f1080f2e87159e70a6f205cc2bbed4e2b7223d90ff7f31ad2f30d8ac2de11359e7f4756ed903a8d4fff0e6b45e26b6536bf9d96e949b0bcff35a3a5779b6d8a8391a5c767d96f50072f5f8fa971fe735b8e7b2c910cd8b5fcc9ea4b48f43a2f7472ffdd9e502792f4ec1741a3a61b64de577bbfe5f10a7b93)
(pk 9 35 0x22996fc94bc6665c65def936e6d90af4df24bad26c4636438ec87edccf328adad0a44719042f4a451285ce7ef4756e3dabbcd4d19cef37ce4afee25ad7328ec75b8ce8ebcd02ef87c6fe32577a8e319792bcef7c97e658da8ec687cf667545356ef71596b935d8771653a318ec64a5ee7c012dfca7b147bca019dd5f04c37014baaa534afe4a7428d98e0c9d29fbc5719a0cdeaa932e7f3c836077bb145a01fdc0fb9329d9519942cc03c3e5dcb617ee994b50a5701f216ea3601f2d17fb996a91867e68e1f65f4719b1402e6d3c1b81be4caef2ddd90bc1b2b9ecde336c8b7a92d0f93a96cfee4c9f7b92430ce5a19ded0e9b408f776658d82dcbf6665dbac59069b2756d3dbfe7f32d5223ab3c36875baed7e64bdd1cf73cfec5232b1a958fa4992ef4bab3ac349d629dc07cf614a2d5f4308884ce1f043c67b51c6705d8a5e93adc956b6b3e57545802774f778fbc6cf4295c8a5d11dcbda4a64db9f7473ecce22f0c013ba1f59f64b72df2a3db))
(br 192
(br 174
(pk 8 22 0x648007ce9d9569b2cb8ce43fcc88aa733f2ffcdb870c97dbe2989e9a13b7d8ca65d75393d917c8b5ff652307b7fb3c8102d0e537c8be79efa8e53730075a3d7262d6783dbfd8c0551cc3209ef6cfbf2df33066ddd93d852a736e8e6f17ceecb5353c3343e417fc8a7307a8e2df721fc69db6ea89efb00ffb4cc82c54f6780a42325a5d62bab7dc9f99b28af2d73b89c293991a9cde67)
(pk 9 28 0x8b6e88e58ca2657638879e7b4ecf34eff8a68ebc2b409f1e9c7679d731ea8e61e538c71d802f0a768f80b6bbb4f60f5b92257de53cec8c977e38bc7a8f95c016c89a2797ddade20b2b726e7c9eed475676c83d9e6619d1c22e4ea380acb13495dfb65da9cc372606c333217ebb0d07904336f4747a67ede3a3e2691bb58a2f99cfb0bcdf9e8fb9c2fd71e83b3319c8d8a6bed89a0ef2d674518617c0dde07e4162b2a776b9e6de0ba8e00bb43399b651f399144d25077dcd91ffb69ef0a14c90f32f53b5bdde5705632857697ad6c19f32e7dee9363b32a33cc09e5b65737b751697078cef93644a71eb269a0ff1d8960dbac591b74cf03e23a6bfe4b995ead0451d911eb5367d8166f73eea46d91e83c44fb4fcb20600b3dbe5d37bbde46fd976a8e2693c7aee7943e5b548b67997da4543ef20f0da8d87e43f54c328f95cc01936159790ced33e4c64b2c59dc82149edb2ffaa95ce60f2337897bef775b2fe3))
(pk 8 26 0x33b298e1f7b92968f6cabb7b85e6713bbf3c2f8df53b90d4ed90b4bd78a8ea72567b75cc8c67fb89db2336ea9d1f005da4a2da3876a917c5a7692b743b17d478b112b8a3f269d0050fb65bf8cc68ccb14a7b7079949b274396f9e33d69297c8b3d05f5b762efb4ca5fb685f5dd48cab4f7e4c9d3b837f67507c6c5ad93b83dde03a9d1802e3bdddec34ee4da05ba1b8367be4cbc5abf01d70cc3134948ac645db9c9ee99f1b31a33b70ba3936c6812377b150e85752baf47a5d1788f74779231a6ea79fca8db74c9782e03867a38f58a0f77867f731f695d4ed9255b8a3db8054d324be774f0c95f7379a9c5bff43a14445b0201cf5d4730f0ff96c1317f4e63739b7267feecbf02b5a1dada269df1b935dbcd0a5e4a57cbe4fcb)))))
(br 167
(br 160
(pk 6 17 0x26d9336d97389644de7388b7dae8c5f59c64cd8ed54e6cbc609f976d0ec4523cc37773a07e16bb)
(br 146
(pk 7 24 0x66ef30c3325eb6b8b1eb344dc61af26ec8b32631241d8632b959a8f89a61bbd771d186eae7d5f3bb5dbe8de645976972c5dbbfdf9137b2b4ca130d6ead741dba48b5bcc9338d6e60641e3d2577eca0e4b41b2d3b2d408bc4d653da6cdee7ba1ec66dd04d3b7bb2cdf59bbd9233a7881dd42b25ee3398f2d5)
(br 178
(br 123
(pk 6 21 0x97cc5b2b27b04fe4be47fbb995dc37fc21f245bb363bad08b9937d56e3de4845bc4d2355)
(pk 9 32 0x5e91b246b353bd9227959b52d1dee993e4f2c90f39cf464a32d0dc647a6e87bcb989f16237933a79a69930b1fa164fb3ce48f486735b89a6f065cd1a5b274f34d254660f13d160f7690836c93ad17e6b3c11e93da2afb2ae73cd667b7543eeb6ba5d372b34ebfedd9b3f83773378363aeeb542c97959badf67162ca16d6b622b5a05d4d7852d43e4b0798f169bbfeb72127865189e95df12ccac8b01b893a7343e9bb1ee184f7719b2a27ebbac6fd6611d1d7b987b27f26ebe13dd6fb30dff6eb666cb50c4f3d51cde45b9a6e79649cd8b24a89a4ac76a79813fc1da6f6c7593c8cdeb73fa06b33ce489a793fc588e15476d84cf23653de7b5bab38c3af8ed94993cf503b073c8cf3805d11e76496dd459db92328e8271f88d1611d03953c89128ecf21da5c7afbbd39c17a7baa8e46123b4bb7833a8560a2c4793e4b73fdffb8623db115da02852d15b9abdc25377d91b6cd64a8137ef8deb46a794f6fbac7aafb6c3c4a46e794ca4f6caf4841e4632850f4df29bd5966c85027f2f52d6e4aa4046a4d7fc330b687d37304d68d1649d6644e71ae5e2226e540849dc8c3b797785bba12571ebcb9d5))
(pk 7 25 0xc903f8b81d6615926c707b6c296bb24c936deefb57de60f21cbb29d937a3995b2d77b4f2d3f8f746cae649195acc25b69da3ea3969ec1e3fc883b3308928fffdb9d51be8c45b6fb19b26ec37ee9688a15572d8372efacd6c293afa41a07e8fd072ee3e46124a7f11a289e6677acdf6458ecc903a9aaa7365f9))))
(br 121
(pk 0 0 0x0)
(br 113
(pk 7 34 0x6584db90b2280e336682eef21aa68bd297696e67bb0cbb721a335345eed778cf7686259b4b9ef9e4f6f325abc8b7c967b2dce1ea38b765bad9ede970ac2a8290c8acad4747c1777a9a2f794d81f93dac067cf178cce407439c41751c86157fdbd1fbbc73ce3a0cecf5b90dbc0fd95b1ef2a3df89d8d543b)
(br 177
(br 155
(pk 5 14 0x18cd58e8b279c486491137a9c673a9868d363df9)
(br 123
(pk 5 23 0x4d5576978974bcf33d19ec8b766b6db1cbbb77fd3b30c4e5678cb70f6ca9cde224f)
(br 101
(pk 5 23 0x552535ab25d5d92ce2c717d6ea943e05ca6a94a9d6742a6cde46dd)
(pk 9 42 0xc83733eec13616ed1f77c4da3909dc2a6bb512c2b046367ebe38d49c9da2e6785cb47b49d50ccf41086fe4946718fa499798e6ca381c2ae551f7c171792b598eae16afc249505abd49707585b9f01d9a2f9ad1f134a65fd1fbc09aa9e51c919fbb8b1971d24aab7338ae39aabf5bba89d16c64f194625d7e6fafc2b735b2b8cd7889c08f61a32d13bdab9c6b773052e325c2f546a6725faa3a3d45a6f7467b7cc335bb45f47552c7f26f22a0ab71393d8dbb8a6288cf51d5ba8effb1c2fc6194f3c86c1bb93c99dd5ba8657c94e3ce576c72cefbc50bdacaf86cbb0982ea3bbd0517e479537d4b42f4f2b8cedd71328cba99e1759d6e5732c595f6f395f924ea8c673b8eeb33291619566fb4a58dd4664dc18ce0db5ce72add3cfe5abb218bc2a7d8b45e2d33f356e6b7f94ffdd9ae02d1cbfbc4bb3d2ed261251c139e6be324c9e5b99cdf272daccacc0bbda50d4febb2796a0c4f59f7d524ed85b9061fe85654968e5dc62705c26a8f486bbca017cc6da8ec642cd5e4d759a353bbcde57319986577366579ea4406f5f17d4ecded135ef19c456e2727b194db66db1aefa8c994cdbaf3d9))))
(pk 7 27 0x33a3f6fd4fe5a45c4d3affc338a98f4d05d94dfef6cb5c2425eab710f2a7f2d65b2e7a30ace9dcf80ad161ae73daa5ae9b535d71d5de6af8cc5f27c5e3247d96cf05c7a193a912b2fb48f9341d44c7be503dc4be44d14ef6b33de67117cfb6b33c3d8aa6db99e67e519c7a0eb0d0d4ce7165898ff1341701f1f2423f59db91)))))))
(br 171
(br 157
(br 151
(pk 9 29 0xee82cbe8737b740711408076dbbe81aa5b5cd360082feffd82fb10049340aadde61b669b127e934a7c910ffbc985f9fb35ff350aae65235eae51c95653059d6fbff8e673a4d24a6af26324665700da426f1d320ba39f6eb3b88a120fe88d5569411d3a71ab2fe8b495927ef266bba6884af5a607e22fd1c97e2c3385f4da2d93059b3337fcd5d6fb0969bb109f7c9b8c6817ff65b6495d163d3944c85885aadadba55cdbfe6a9e27a2795cad0dd3752b564030045fe95059a3032addff482ce13b88d3956b87ff337ac5a624b384d24478f485eccbe53c09a222d720802fb4dd9e25759f40cee6b90f58f461b45f67775efa06a8b4cb579235cc366a26a7358028182c050dd7a654be4806819dc7be11926b6ead279974abe2fa5da23d4305f65256ea054e837860b6993e6cca115542d76975847c2d995c72e121bfe6f4da2e144167efde9b490d36c92780281f269f9927db975b27b51bda2ff9ab5d16df2164a394323488e66c73c9846043df09be5a457fcd6a95725cc25fd13f5c9bb50beb5d643785369f93fe4dff37b8e3)
(br 163
(pk 4 10 0x3c31a625dd57d836bd233eff4d6d9)
(br 179
(pk 8 30 0x318d445620e92cb595a2c8d357f4d92cf7c2ab9d769b2a2caeabc6e64f19c631d17c620566a0627ecc4d30da214925ced5995f331d52989e6cb8529c9bf1d7265b516012a98a375c8d0b8a624af72aa9032342d10a54e725f319ac4d1c2c45f4522da96d6cce105f62944be185f4912c74ab8b115b373a314bbe377edabf97afb37c9e70b441320bcc44c7f673aae7c475611256ca271d73a6cc96471a25c5b9329d24456a9d13a67fd02e47464de65c370bc31c37795d89242b0958d58c51445cfa6dff51d3f3519ce70ebb)
(pk 9 40 0xb42d7e91b44e5aee4ea83acad881fa3e15bfed94fd36a38ce6a5573358e635a6c63ec2ffd8cc1eafb9f17f4ff502bb7f05d3f77bfed951ce67ead19d36556a556181f9bb95b9d5b4c4d6638ea3e28e73354a576fd05eabbc7312fe8ff136c95c6661d2380b1b9a0958a9b1a35c4f09fb1a46ca8b4fdbe7efd954be31bb32b89e8d1c6aa4939a0b1112b85ff4d83dfddf056d57657da268b9836976f9c74c4b1f46d593cab1297e1caad74590c849272226cf260f416734fc0fd36ff9aa3ed346b187264757185691e9f87fb9bfe55f39881fa3e6cb2b041e82cbe9b439ce693f48d1c68f82e4e98cbe17b76149768dbd541b7c305c693f48f35b9d47c671fcbe26e54cb1626eecc54c82d372e6346eb99a66d5350791a5c678e538540485bbda6ab76551c25f45a3e9fb1b66c52863708bebd7f05cee8fb5d165333577366a6b0e93c386ecd42b1e8ff278cf0f927eaec677fcd40fdce8fea67e97c416ff92257327b2b439049b656ef17d0a40178467640487e72417fcd49e57638e98cd40fd1fbfe774393d1622e745f18a99341731b0c636d47cd74d))))
(br 167
(br 151
(br 121
(pk 8 27 0x18db494d5ce924ee8fb2d9231ffdbee7425ace13ba6c290e904decad2c709931106bf0e3659242429450b505a5a067720a3f35ed169d43eb594b04c36484164af1fea479244a8a23b33198cc9a93482888f582b869b848c9fd922d11776abb4de8b7e92bfe6e9dc9516d634366e15c37ec6a6d6d47c4d655a20eb7e0d0e6fa2cde9bc719c18aad650a8b2ddb2180218a58c6abb5de413aeba1c8705936698d76bc283e7ac92a99c224d34b50960b9b81dfd32bdd115245b97788b4ab05bfe558113496ea63b86cac6b1625228343b1e767798ddab44dcfbfa6ffd98906e751f32676e4a6c5b968d84bfd8b3f72b4391f3858dbe449b35f7ce102da76d11371ced492a99c219341d2519d1b24aab5bf)
(br 97
(pk 9 33 0x7fc94b848b041d6392d0a2592ee8977dd45fe0ad7a453c63dfad12e3cebae34f511193860e68b7cc5f6dd4af0a3615b0c1599389e14b4b6099aee120897b44a4d12c4bdfbf2fe1c5b58e39beb3f3a638d35da25f18fc2c76bfd37d8e670f445ce94c5f63afd1b164ed069235c069b92cd645c4d259f97f769b37810ddb8deb08e8727b45956fb1e39feb21a8319295cdceb973af4ce7cebd35a36f458896b380718c06354c8d312f9d6535e9d767b3e1af19d71bae698bede7e8148237e38d147f1a0a6cd1fed20f9f21a00ace2526a1cb692a1d768a632f96740a015b3ca8c54c45f08c75cf096b7904fb213c3bc5fa4b2acb92b75771a5da49a24dc6b5f1f0d0963ec66183a70bb5be7871efe0b31afda9da4dfd816716b3ec35d441d74142ffe93cde21ba9292576d727c165c337afdae8df0e484d3848aff8bef0cd66be3639293c4127b1c5847a9be921127c0da69b3537aeeb3)
(pk 9 28 0xbfaab4676c450e4a4f1ae9af516acd027f38924671688b9d1935278c4b6a535b9d47d48ecaf7c82636e892760768fda31eba284addd26e898d235ba5f35f1ff46ffeb74263bcd9bb92228bf7668a5cc7fac75db6cc77e0ea3f47dcfb1b4efcc7eccc33598f2b0a4dd4a873190c960e85347086dfc69e28ec71ca3b7c83ec5bcdb36d8effa1bf635ddd4216d104d950b40755be7d9128e9f8c69fd9be86415d94d954511f35ae1e366b45955df784b30cc747432991589957ed9f1ad956cc978f88aed1a946199ae143df8b48fd0da5be61a1d064a224f9b16f5eb0838f9ac92aaffba91f4a8d4df5d9d11aff8ef8c14dfa1a0a6fe9a05d556b210ff48ac6c91160d3b0ad8e70bfe4f40a6d1b4acc70cffcc7df55279d74add4ce2171baa1dde68917fd4ad02bb268b5d68b6eb2b134d6eadf2527915028faec674697e0b)))
(br 155
(pk 8 26 0xe12f919c72d9ac17fd7aea8187f9c2cb5a0d8df364be4bfa7ef788efd8cfdcd7fc77a370ee9fa9ea38ce6a8155648ffa32d55170f2f19a24431dddf35345c2e665b65290dc7acd76b7d5f5e8c85375fef5219d5be6b8c475592814210852ef1e9aeee02a06cdfd279fa8c862dcb409a9978d5593a4386fc21d1c68ee981e98c16e66ac9388cec76993c5f9b1cc7346d94588a5dbec79f902d9bb)
(br 161
(pk 8 24 0x3742284e7fab3995dfe77348ee3ba3fd31eeb7fec8d38f011218a58739f8fc8dbee143336094d6e7ff58a3f1af19cc9d1ffc3ca39878238dbc122ff3a6382d1f1fc22d10a58b2b3f8c2b218870e053fa8cc16e98e0b737fc60b98871cd80f23629b2f8dee220b6207cdb442b4fcb189288d05914de26a063271cb2b38fb9d385be6a87248ce4fdb04484e6c50599b7a5a6a33d539f0ee6b5563c9e554ee34db01438be27bc2524b140cb4673559dde12ab7620b4a4665892d19cd6715664f73ecd5d905e56ef17d3553)
(br 146
(pk 0 0 0x0)
(br 166
(pk 9 30 0x1fbb215f45f594e64176755ed51cb4294fdba07e62c4790d03ac35b9be6226f3e429541e5a2282d2cd8f7db87342589a1d1f718a6630ec19958b7366c4a1cdb21d04cfa76937cd69a58a6c4868b68758666a48c3b72da8f83bcf9ba4d1ae565b9ae3f511f4a0779f30ceb9a2503a9f96bef35e67c44e6e126f2b64f3a1356ee758f6ff17d7dbccc326d2937da36fa91e68db38ee888c906ae1bb47fa6ceed4ebcac4bc7f24e1870fb43e516c7de111e8e4abe3fcee4221eb36392d36671243d0588992e11080c6bd637a3fa6d904bca4a61cfeed82c9b339c53f35db259b736c977c76e538559905fd9955bb0e6fd63cee7121e7c029cfb0c4b30edacaccae38c4d1867ee5237096f0e6fbec23b1e9f9dc82268263265a8d21a4b657ce87365786d921709cead6ff1c2cafeeaacf34cad8c88770a56ffaaa8b1c3ba40e1c70911cf6c835d5599869401feffea49901338e7e1c95baca4912adae2aad425aceec879b123b8b6dc734b40cb72225cfcdd38503acc4a6b34fc1e47d63860c238e399bba2cd5c375909a359bbd3f1e92c447f9fae10976b4c3803f5458adad385d64336384b5c4aceec5b923996d5cb)
(pk 5 10 0x20b2370d677682ccade6591a184f37e5feb114fc2654166f8d3af596e417ff73))))))
(br 122
(br 166
(br 164
(pk 7 19 0xfb326b35505671fd51ce66a4d17d02649618d73caa04c5ffa7303f2492c5f41d05dd7be64ab31897977e120a1c7f80237e584dc53142eabce976cb9f8b6da966159d7d678e73f19b2455e74b6be73a0fc64c72170070d1c97d1258605d4de18d)
(br 186
(pk 7 22 0x4fdaafa82ce1ddb251fa34df15a47b93799f337752c4b2ec7ff8425be9f91f86377340bef8481f3f2dc80977da2d7f2ef9f1bb9016a77840de7f44bb6fb79865d8b5bd069f91aa9fcd5be61b9fe744b49)
(br 180
(pk 7 21 0x3474dfa7365393dd64a0b23078e2d49266bf887e7d6fbc30fd7119c80a0b079193a972342eb681fbccf8fadfed03cff3f26fe110b6cc5c990b27c82e8ed9534c5acc2471cb3f8fb7672665c90a6fe6f78465babd24ff5365d89f31ca07d6664cfda2df1cc8a5937463b7f44976127d0e842df27e13941b07b1a59d7d1ccbbd127c53626ae75e67eda61bec1287e4b71a4610e9e5d5)
(br 228
(pk 8 20 0x419b661b2d6d1287e0eb893af097a5e419c48df6de21fdd81d4fc2eeb69f9c55f7990734258a8d10fc1fa3f1c588b4e505b9303ff4e3960bc1ffda58debb056e30e03a8d37d3f8ac7191e03aec7f93a83e5e83adfcf8268753faa17f99f11a1cfdb79f7b6639aa68de4d23f413efc2c7adaf336cdfae5c3971f65c300a7ea61e2f33e41a05c9ab35b22ccebe83ab68932604c6b6cc5955d92c621755074c5269072b)
(pk 9 26 0x16b75aeeb5d84802accfe6f21f8c9a34c5f67e9fadf2b35aaa55eb090ff41a1d7d81f8fd17f684e562ecc9c68b5f6326df4da1fb1a590613065055666ffd078df4b7f3f7c26f85c7fbd649c997959dd9ab888be4bf4b4fd0d9cc2f82d36df4b212355123923f745dced369d1c60cfe7e82ef347e712b3bb378df0614919da243a389fafe64dd93a6a82d57ad846dd83683eb39a21d27536f0cfecabad23d2c29cac4bc60960b6abdac6dfef0d95237585283c591c79fca126ca49bb4b9e1ee83a68eff111c5b2cd623c1d39a8ed37f32e0c4943f0e376175513a6e88c19c5f6ed04c35b2eeda75e5624ed074e2fb3faecc413249787f954d9bb9d908c83cab96ed107e7632ed3191d3418e4ddb95faef2f156edc9d1cd36f248561998a5e6f5e212812ad66cb2dbfa6560732c387f917f0ff2cd96ed137ed0f1238bda215b89541e3fc5332e696768bd9afb65bc2f0d06dd4fcfb0983cf0c896b77627ebbc80b7fb2d3a6ff3bcb313a1d376a8bb71075ff9f2686f4921f96b7598d6dacb3f4265b6a96b79ac3)))))
(br 164
(pk 8 26 0x3243900132c7eda6af8f5924908f26bb0cb89a91bfa5e7d8bdfa316fcb16ffc65c6e1ab866b2f65485e611dd632ad397a28fc92530887a326b3897bac1e6f7994c87f5929b6bd6617bf77cd337c9ed6cb06c238dd113a49dd822e5a977ae08aef44eecb355357dd75411c96e0b0460b5d8c68e9dbbcde771bc9fa631737fce23f5cb52f1fa32e485c9856ffa0a4682f2c37b968c39347f8df4161b24918969effb935da6d4d648c7c164f7268d2f5c31bc8ad46adfaa39b267e1bd4e9fb935d9aaafdb284dc9567a24fcc559e5955599ab2d88f5b5a2df07f9e32b1354d9dd5408e59bff4e759f388d82c6885640d0d6d864502da47882f3e3ee4dd6b6a1ccf6b20bbb36630ee18c99145f483523d6d47ede6549a0e9fbce27b939b078bb82e23e1)
(br 184
(pk 7 23 0x1ae5e966f6cc6b664aeb3ac0dc7d573c8599f0e63422af3bb95caac962c88a0b75dd8231af36280a8985242d0e81b66cf6233f19893464dd8df9e9246b9e9c496cd9eebe7c0e891822ff3863ce71cb7d80291e08f0e26823ddb5d8a9fa345ed6769bdb2625735b7d950748d898de5f21649439fceea6cd)
(pk 9 30 0xeb56627ec936cf3505c87e4f074e2c644da2f0e58a66de7ec853d9786ed4727d28ee6fe7f9c3935327c639ed13666665e377a508e6793ed9847aa0779ff362b5cfd0e3963893ea65581bc362f0bbcd40fc5b8cc67d1bdb3e67c62bbd9b9f13ebbd139d3d959df9fda9f8acd4d9621fd73e24c33f59e9b3883d05855acc4303ced9a6db2cf2d62986ef4ff2ce7e7409e75304738ddb2411c6e6d3656d6389cd1fb6682d0aca2bb3c367f44dcea7e8705ca62f9bd76d364bacc3a7668bcdf67d5734d93c4484735a0b83614bbc667762a9cfd46417c9832945e5f35388128c53fbd9067f466a735872a84cfc82eec46bb29a0bc92a80becb88b48a6d05a9c9fe78bf2c6f8cb15a60b40b9f30c24a64947c4d1ceaa0d3f11344be46bb6593ce3ffa6897d71137f4a298e4d2e58bdc4edcacfd12b9de8973632c46136ff3584725af4923d6507b8997fbb25ee8888aaa7b639f2f838d))))
(br 155
(pk 9 35 0x314ac6f08cc868b53b645f7da7e3fa0bb5d445bed967ecc92758f82e77629b36199fff37d4c7f4a4f43b2ccd6cc0505dd4c34b65347e09924942ba7124449a53fd8a767ad631eb4a760ffc69da588847278c467e3cb59c0123aa6c52de9c1730c53effd0636ffaa7872dccb7313d3b8e90c17b8632d9f6eff9ccaefb79a9f9d0b71b77340be67f5be946193beaa7d31cea8fdcf331559fda15986ff81fa3e7705cc5a62694c5f44d0e4f2f6b82cd9a39c4cf33955a8b7cf24a04fe4aaa9f8ce71357798dd99ea7c932d76cf38a76813c34e6a338bd3fc75f98c2f0b3a1e980ac575e780e6f8bd76c93fa1134eac9690ce5f0e17c7cb7ff97e666797c23b34a716d3fc1b73edd5ad2aa625b580bcd9fd61485e0516aac0c6b3308f8cc5570bdfac796557567a52dcc6b4899643462fd54bccbea5bab9df2d8ce43237320c96c66fdb8ccaecd7fd169db2c453e0b4ff4434bfe577850a425e9964e36398a26bf43ba8ca82e41a07e336ca47a26d683ef0bfe2b3359ec5219dcae83e9744d7662e7ca6c92f8d9cdd1d7f6994e671ec168f9247322dd2527a7ea39c4d66c82f93)
(br 117
(br 146
(pk 5 16 0x67b2daf2ae74fdd166a9d67778025775a6ca65abb31d5)
(br 161
(pk 7 19 0x123ccb44cc5d166f68b6f693c8a94ed26b741b6cdcfb344718be95774cf9b1ffc68989aeb4df2ccf8e93fc21e74eca82e8989a4a453133dcf2dac8ebc30e313f929140117d73eeb08ff621f92b664f5333c62941d2d59d4e4565bbd47bb1573cce7e8c5a49ede452b82e817794c5f54eaa3f58e580233c7)
(br 166
(pk 9 29 0x1da434c317b9d0ac634b78735cf8961c6713425ed9871f31db81e4163df0ce4b5beb81d5bb7f14618cef3311356d47e495da8e4349590166e783286b25b662d70ace56e3c3667f9f3b8be9bfd860eb159626e3873f6f9e5377b4d4e374ceb3e412f33ea8ebbaef17b9b2ccb21fe98c5eaa072ed24cf5dad2dc885e17b4d675519b15fb8f08e4105dda5b875e663f199ebb4392f74b717a5df029cacf7d8cadf53fdba924fe4a1483a5e3369845ccead320b74c36699cedcb9bd10bd47398ce210db0db9319c7f093a65bb2490fcbb33b773c9bea2fa7db0cfd3e98e073c21731ea9fd96cd76b196dbb69bf5055521f9475a41ae756762925ba016c54b30be785e5bbfcb6b131d9f1f33dfa2398f4dbf995b1f2c5f4bbcd10fc0e0cf1f769933ed1fe34b2ec44fed176bf40747d969634cf05ef308e868cfc26571f1930cecf269cfa47b103d28cf43f193aa47c61d50e9e1c6630de4147e64e3ecfcd31a1ccd632f17696944b833ffd82bcbeb)
(br 177
(pk 5 19 0x3c24f6566b62bed0eea7ec7e0ba3e32645135a466a7004efaacb)
(br 182
(pk 7 26 0x87e2fa8d8024531ca19ad1bc4765607eef699dd1f539cc45c7e61bbcee03b4d2926d6926269ff41a5dd1d70ccafbcf1dc1f913a710d23f9b2e1ecca602bc3294bb4c8b2d141f17d359dffe61988cc5b8099c0b65e0a6dccf7d8ce92496228faecbb112def3119d534586adaaa43fa1beddde0098bef2c17)
(pk 9 33 0xcf5d8e182e6190914f08ced641b9ca2fa5a3314ea99fde7d988be9ce1da632a733c37b473ccfca673b9c9f8473161599e0fcc368e7a9c0b6d998657210acb6b59ddc992619ffe726a70a5de6323d169e37bc2fb53bbc290ce8202b5cee0b986332bbff4711093cf3c3b335ad19ff6a66795cc3688cee62539e6899d30c293b82e5744d23c0719d5169adb60eb2b44d54440fd14bc6d9a354c73cfb4105d1d5da265748f629163e00dbceec85576c8245ca325a2fad37783871f8dff65e8f88e39f47c1d68adacafec69fdabf1f82f5d83a6b4750cf8be9860b8cdde77fb8980f9260227bec339cb791b1570cf3f089747116a8869f3cb69782f33bc28e8cd8a462211498fbcf8fa04cfaa267f47f4cf1f6db07b4470d1379bf433db73c1339b14eede07e6b5501de147c9a378dff664cb68672f0bf93628047ff3f2c14d3f2c82817fde613e0653d162c8cbcf33d9770c012ba04077fcc7b99fb1f81e51f2988896ed84fcfdf64b78e6ca5f4655a96d4728f2cc67bb0837fe660a5971fb7))))))
(br 177
(pk 8 31 0x1c82a85eee3516df43a3a125562cd3f97695bac7598bc126ab6b3d8d9a098c98cac5cfbc21d2f4fd9a6fe798d68ce259937d9be661225e566a566cfc71a213599598751d512d24dd71bf33c3caccdb25a1c446671bf6397ee719dd90d4e6f6907924c867d92aa78fe269a8bcc69679d3a1d1f27b3c5fe78c77c1d41b661781b3ff871a9c924fca25b598e34cf451aa359e24532b36a17c7d8d1a4f6ccd645009bec6cd47c251a0eb666b2293fec39f07aa8beada09a340596dfe566f30ccae2326039a93db335914ce25ed097752c9dcab95118e86fcf33efd167233c7fd0fdacd8afdde8d69bc2ed4fc5feea33f73dff2aad6c88a9d8f9633c57f3c66eae7389fda5dac794926391fd01c2f6a4f7fd3f55e4cacd94be6eb939b)
(br 178
(pk 3 2 0x97d56d71)
(br 146
(pk 6 30 0xcad983c5df5d920b1e494db5d2f95a6c98d364ce852ef44bb6b047876e9fa5e4f23550cf59a7c8d4772ce59a12cf25)
(br 114
(pk 0 0 0x0)
(br 161
(pk 3 3 0x6de7a3acb)
(br 98
(pk 3 4 0x227d5eb648a67)
(br 102
(pk 9 34 0x367d4ce89a7ee758acad36938a1d1f22b5c703f4598adc28e4973a09a2d942beb05a71dbc82b6b14172be7bb4959a121ae91961d1b2b4dcacc6f5fe5219949acac8ad73be3833c5befdb323ca85622fc868e9c0fc462f126e9f202f0b7bcc8b31971f5c6f8ebb59582e456e9fd0e4b9e2372a6e3fc4ec3e689b8478dd304759b4c074b3c73f91bda7131e0f9a6ead9a3e9d826dd38bb4ce67e6878016bfcf193bb140753b792db8c743df97e488827494cfddf8ed4663e989156e5fa59fc44941e21f81754cf2053b53aa80eb4e22fcb19646ded614efb19e6ceeedc925396b889181fadc8a7f35420de675ba8e7104d1b4c669da0e2f5ea6dae32496555ff995b322adc3cdae2f5e237c58d52e5346155724c92562d66ff80e222feb324959914637d3937971a65874f85f8676f9f8cf6f332fedc6fed1bdff244699c25da72b71ff4e23f94c865bccdf9283e33994f4ca64475b94d3e0d936bf3500c02fa9ca9cc9424db8a1da4bc45aa656b51dffe4c23fc9867899aafd3ed311d662691a92223fd9a0e9c84b3ccbdbd9)
(pk 8 24 0x31de6aa32dd2ab525bfeb73919b66d76c82e4a2ff3c22a98978ed7311acdb641e4140d6626ecf5363f267259d712b3a71bd7e238b7f7a8db1c7b4b57ea6fd217f31c9f04ff56cb75a6d4d9ff98d66327157d16fd467567a2633a5fe3e48d483e5ad71d371cdcb936bde262a5366670966f2464cdd1cd6dd2adf8d5c46b4e694b2104d2090a8ed6b331c973cbffd2f33ce26d97e68aa2fcf3f888c989)))))))))))))
(br 177
(br 157
(br 143
(pk 8 33 0x69b9c51c27f34a573c3ef3bd4cb4d4fdc64faa2582e8d09391dd051971e545a2aac8bfc49a98d3cc7ce31bc6a84f85815d75d57da4e26f2f10a0b02fc7e1986f6d785b5ef0b358a8e17c691947ef32a8a531b40f4161baa29a2c95574fd29a36f10166e1eff4625a317b04c69a94c820bd517917ec4ad304e4fd74db0b0a80ad3d2694548f3504c68064938ffc17b9d23c2585b5ed62b3199824ce9f8fdc6534167a7eb9e1c14ff6a9ad1f19cba4f7fd3f091ec74558d474d50e710780a3d199beec6362fb2688d8e9c3b0aabacad734dbc92ac87b0591ff7a1f655ec1e534380a42d246fdc7)
(br 125
(pk 5 13 0x9557c9a94c5f4389eaa244aba271dd5c8cf6a7)
(br 115
(pk 9 38 0x23ea49edf47d858f48695244d9f3b4952eec5ba314233e128fda59a435ce45930f5e4399c976fb742ae4d0be131e8a8b0c75ec2d299a63e7d1fa2c948b24578504b3b5978d60131e286cdaf2fb3b4b74d64a37494bc4702ef2f0915871a274f659dfc8a1521acd152f647daf16ecd23c9233b0b3ba3f6e90d626b1550b8fc23db3505167935d85b14a32e3c52f2312e9ca84154e335b65164ac2c6743abe61cb21525ef0b1b166a59628026bc6fd8435afa96028b256cde119c70b5e24e791e09b6870b1619ced68df30136366d4986c698f289e17249adba71459284934df088953014366c5c679ef8e3bfcd9e56028c734df61d49b3014024937ddc6198d8db46bde4d516c5112f35f40147e91e964822680a772989df38fb0b25337c233970d9a54f92345b761cd96bb14d7d3d836dd6541311d9de64344d19c485ed74d04b1b29ac8ae7256f3cc136a8ce72f0c05629bda5f6a9e746b0b4398649299accc05f97ed1a02997c2a6e3299dd5233d384baf0a68ce55f6f90664cd65a0b96d4507d50ac30eae362bc2028ce29bb8df4f602abe533bd38a6666f0f3c74ff63d2713c26d4b7cd4cd6575d1f7852c8028d79c748fa34f619d5c7)
(pk 8 34 0x6fd72f2b85a8fea58b0b3cb5b0106ba6eb95d8654aa8ff386a523de17db5edfe61a1cd65f9a35aab497f91ffbcac55d94c7f16b930e3a5352e4d11da69380a1bdf68fca626e55a44e8a3c34d4a65795c32282ec35be57379180abb54a3aefa7045cae9b9ad811efb5399879fb2f5d84bf6c79c08e01ea8beffd493d0e453789cf4d31eec84ed7a396d0bf9a558e94daf73a1cd6455399cb871a05a23f98ced99ac1737b0b3b9874dc782c1aeb866f8fabe338789bf6d134d603f9559c0382cf3a729bbcaaa729bbc4d3537a520b2720b574680a8eb1c1ef23d7b09))))
(br 167
(br 166
(br 174
(pk 7 22 0x6c91dfd18b0bdf09a0765a767f36d4730b31fbf85affa3b6444676ff79039fa00de211658fbd9fa8208e8ed6632a07cb3f7ef5e0f168f99959b6a6c7f3e2165becadcf9e16385b1e1d37f1cd78fd31f27ee9805f50ff3233aa8fddfe45ba567962f17bc2cd115f41e08ee7f6e3e496180e84ec7d54479ff30bedc3654bfcc7fbc611b6f5ebc52ed21adb7f905cf83a477ecc32ff3889)
(br 164
(pk 7 16 0x81b0d78b4bbd3f1abca74f31d8f86a79e30ef9f2690e30e0b708a7fd476da3d83bf33603b8ff9d664177627444354d8471138c7f9f5c314e3a434c6c338634d3190ec1eea38c391a3631f98b34d66aabb2dcb)
(br 224
(pk 8 30 0x11f853fdfd1e8cb6de19dcba46210af2c3d4b32c3dc4afa5e0b00baa3f42b71df708e12db9baf08fdc2aa4633836eb9a619a870a59340e37d2e15162fa258979a6a61906a0f9be0717d45b1648426ebf743c80ec3316ff0ed0aca82d55fc9d6bf2b37dba6febde5971f37c26b8594ff01352f35de434f6e117d54b2b5b44b2d8f7af2b661e30c36bcf96d32aa8967fb85cf91a3602d8b247f7c5b77f92c9d0168dc1f30c6fdb528d97f07a4897470e149711bf1f33c1801a0b00552e1566417b2497519c072ceb52373f7631e3b631c52d476937dc261aec4bcb2d3c9c2bb07c162565edb2b359b11fbbbbd8c772f3f486ace9b8f85ae102cfd40358fcc4da59726f2c61804d917a9eeccb9f800c7e4a822d3bf0b1247f9f23fcac7edb57641a91ecacfd2355db51d9a12cb627d)
(br 94
(pk 8 23 0x159a169b65a261a152e21019ab7c076523108ccc842e173eca973d34f518986ea53b181c764b90918c9864dc7c87e92651ea5d0a8eddf932a1edb10864d2b7da60996d9757d3737d1a70bae947c97468b37c766543cd3169181c47b20fdd1e50b4c1b458cbbc073674a1f91fb7c1e9611a3524dd1da788f62f65bc8a648e8f9864985043e5c2238f8c92cd9c6f090fba8bcbfa2ecf3371f0769267)
(br 125
(pk 5 26 0x13fad40580e5d0dd2904d37416cb69786ef231ac5bca6dd6cfe5a25df32ba3b1925547d)
(pk 9 30 0x14710fe9ecfdcaa35b6024fe8bfd4745f51f864c774fd6a087f75e8ff922c270e439adda6cc2d59bf4244d01c7d19cd56d73fb610d62b684d1c436372b419061e0451a975d96aa4d53f30db68fc0fafaa25c6778f221230ebb6993c49d9b47870f94774598839a5c3129fe163deff0f0f34cd05b4bd7b1882951a216bcba05b6eb0cfd466cc18aa65fd41622534b75b4190d2330c9a30bfd6a259f4b5c2dfcafd016159251633969a66c02f7c0cffa459b2ebe3a2eb4b521c011ada5cef0f23e4a41a33aaa6d3b0d6c01a38494b061e2197e1b11faf3da0c4fdf70f1fdb095b6fb02dbccf7af3844b3723c4775e91ef33dae1db48fc68d7e6a35bf8c7ec7c4cfacfb2c8d54928b07a6d6d6f91668fd1adb632fa12e3ec7523280212e119de67d66b68ebbc5e384f24633b36ee1c4b5c348f623c335b5b51d3b9167af3afa3375e0b6238312e3e47e5c8fd4b119aca8eb1e008e1e164945b165bfd369668354906bcd8d1a8fa1a4589dc3ddbadb7fa478ce6a2fa8d6bcd7c772b3f51f3b90d63c1ea3b6d551ac6b6f3e11fbc282de6624146dd4648ff5b6417768b7795b874183d96aa49631c28f92d3b5501c33d6642c1ebb6335dd26993))))))
(br 146
(pk 8 35 0x364618975e26a6d6753a2c66fb3d98b2b1764975236fd668ae721a09d45d35a4868ccdfd923acda2cafb37ea44d66895b2fee72dc66bb66346c89b52128d35928bddc7766bec4d35a9d8cf6d345928bfbfcb2a154baaf89a85c66200915ce49385a7cbede66b219c22068c05ad1fef957febc4ee62d30e15b0635b0cdfcac33944dc65e65dd27a1c22b66626bdf27925ff6e91b34056938528976fd37642fbb05a8b524f7fd0edd135b2a6235d9adb2a78d3edec2f0bfefbc19d94694dde7b739ec162ad499c6bd6682e3a34c475540c920d8cd5993ce209b5d0add3baeedc321e41673a2d8f47c5eef1c4977682cc7b369a53eddcf27f45036a0cc3f24bb897b4cbfc032291997500f87849edff6e9e53d1a8e99541752aab7cb)
(br 174
(pk 8 23 0xc323f8e4f5350b164919db60f550998f1f85f4c78fbedf4edb6710ed4eacd0fb0d6511fa9956cb1c35b48f616851ef2b0478fc835ac656b38ab304ffe4166b1069afca9a8fc88972fafe68801b3987af31c19db2621332bd7fe914acdeccad1c1e1db6d4e53e2ca9863d4caf33f76429b8cae62fb11d9576a3edf82c8a63f5e31850efc9e5df9f2b3534b59531bd9fc8a62d79d69f2d1a6bb1ecbdd32b47c8ad931bb09)
(br 178
(br 151
(br 117
(pk 8 27 0x6eb7d2e03ecc8af368b16494ed9bba6cd216ebedf26edf4b75095e93363e658b5a754f1293ed0b39fcd61f9165aea6b2ab5ac6b20e5cad96dddcb25dbe8b22b0c654c7c322a2c2b42bab490fdbe19aa4b6564f224da35bae7cd6f0acec05dc9bb4fbc20bbeaae7325d29bae03eca3593ba669a5d094d1174e5210dc3a44b6912cfa4283f166920d2c0721cb37d3c12f7c9e03eab4ac646ba72d34f2f500e30cff3fb2b492dce47c8df0ff35cba14d9ab6b494aa8a1585b5595fc41efb0d9589a47e4bece2cdf212d35ee9a64b3b9137cd641a5a7896d26d8ff2227497be6182bec58972f1ffd1a632fdd9b2b24d5f3590fcfe4bb846bdd366c3214964a8a4dc19a633ff1fcb51655ca449b4583a9f47)
(pk 8 25 0xd771d7f935fd59cd2937da1f1af42441b7fcf22354d3e18f342b408f5d2d71b89745befc9264a648b41cdcdf099f7b6ca9f6329b8f56721089c405826df0ca747a4ad238c58132aa753c6091cd3ffe855f0fea5887c32b2d7286f9a96802efd271196b8268b4a4d35ffd0599f6f2034035956dbb9ae6fa2c9e37d0b4ebfe9c271dd0cb2803d750141470d34ee8b5d0b5fba4f312f6b441df221aa09b2addcb1b345916d64f2b322df29bae21a5b284574cac069598880c67e401b2dc25a68b2aeedb9b))
(br 123
(pk 7 21 0x23f60218f06f6ffa148da5dc230303f9cf33f27e73bc91c1235c4777ebaa2eb36e87de543b45f99b27e6d08b2b4d1ae9c45e918e460b4db759a7f618e16be9a655acbfc3b9fa06ea323c303fd53b34eeaa46dd10a3eaa22c3416ef69a5)
(pk 9 28 0x19535a1a570dc8c8816c7eb8406ed6f9809e8daaf9fa771d82632a666cfd6cf641e6c98af17d88ae9e662fb6cb0d07bc335eb8423323b3995ad2c899f786d25730cbaf33baf17db4d5265d982c6582cc3ea73d51c26b68a0b1e86b6953f06b82c65868189a4168ff9bc32e9a505d510d6630f5c82c1df09b31c347cd7b59d48d9c82cf3d99b34443672cf572a79fd95d3fa68463bfebcf65bfc1ee705f4e14695dbff66cac9f05b0470a349add1fceb05e5159f6ae8ebb340d9595d1f3551c1b3bbc9753faa5359445ba82f5c567e5ae61f9120bead61dc64e722aff9608b465ae9fb0447a83e6c73b2cd8afb2ea3b1c29f857d403529a2c3cd1fab6b858e54babfe7f1dece8d09eee4bb6a8e61c16689563e446cd4ab9d48db3986c17fc057d9c4d5e476110d81e3a61dba90d3f53b65743fbcea5a2cad3706dd50a1d88d663bc58646ca0b1999f29b9b232ba6f913c933e0f9b23e776c9e5c24d0ae7f60bab2b7d89a85655169facfe445569a4db5dacfddd7b20b3ad5233843bdb)))
(br 182
(pk 8 26 0x3b5767519f6c7add53c16acc8c1e711dddfe492fd0cc0e4b5afd2be834ae1b6b3b2d7e0b8f9b6d6497fcdbdd1252ee241776420f1c5189ae11c5283ba6e5c82f6daeebb312bb52c93af26de62c6b979268b07b6da833dbc72a986fd650791b2024159f1c2b3eb6a2980cfc887776bfed7ecc4d549acef4a2412708844dfd356ffd91378e11d9a12cb566caea38ec91bf555ba4a35ffb5e3b)
(pk 9 29 0x82cbb002c3445e1bbc7b058d7d5be77bf905d3427c1670a7eacc87b6178920ee2941e3ca0b77f3aaa30fe2f4a17a7e58766f96d5360b0938905a98eedd535e31febceef3091167b33749a5ef0b012db0319905bcb07bc35c160591a51e6b36983c8d9567d78bcdde12819ce1245c26909279f4c11af46d3c8feea56684f4ad627d34232cc131cf031984bbdc23bb6d4ce733a17905d341e2205a4ff4ae7b19016d9c24f4a45ed311ef37dbc27f616777535aed1d0bdb60f23c166b2914e1d71de8fa79ad4d25f661d84826caddacd73ec302627b2aed3b6b0acfe650e93b65178567f4b4b968c32521ae20f247d1c4f5deeb6627f6b9f8b3f4a682d9a6b384fe7bd90bc5330d4d22b2825c2d9b2b0afc895fc6b4344bb233bb4bb19b6492ea71db0ecb41f361135daf3fb11e386c11864409a13bada10db47d4bfd1a7f61cfd711dd2632bd7ada1e26fbd90cba7e8ecfe3277f3fb208d66cb9b35e9b97364fd82c3c60efa3f7647e3c91275e12e8bde18c866b3cad1f2b36ccd918849e795782c61641766845e79bff78cb07ecf896705b048ce3766532aed2b927b327b2ea87b656df7688eccedc809159a02de17aee1a9))))))
(br 160
(br 122
(br 139
(br 123
(pk 7 26 0x21d0b7b341f62cb7f9868d9142b22c7768471a5c79329eff9b2bf2d633ee217bcd2ed9b1bc28546c42449ffa0ca7a369763914c37fce5fa858f8c462b52e872758ec596ff6685c4f2f97e5a4f038ee7f7993a0b8896b1e345a72d961609bff9e392d29a1dce31229757c9d6ff1163477edbb16bf5bc2225fcddd5)
(pk 9 30 0x8aaa6cd8b7c427bdff20eecc0b611bc4c49379d566e31f58e2da85c4cb37169c634773109656ed1f59a3d46a74630e78554fe223ea358f7675b22b658ac738a3595a9ff1891214f0c5dc5ecade62f80e4f468264ecd99a55c6628d0e77f4d0eff8450750ec7656c2ddda985b882b4f13bd996a0fb0b2794d3684f39574469b2777155f26194cd93d18c3a3643cb98f7c9d7fc36aadd95729360390d40d9a4559dde9ba36d32990b5ebb38b0b4396986d63e1f6c4055358aee6ac71beeee766bcd1f2ee337c2f0a8e736a85ff32b88b4eb8e2c78d23ea62d29b355f6fb1f0b3260aecafa7b659a618882306975dbb47daa713563b7fb1642e049a1a856a5be58296475bd94da341321fa6e8daedfd066c9098a141759d3720b4efbc220d57665abbd363ada34765e16168aff954d4c9b29e41f2e790e126e2f30ad09e6ed369703ab5be43ada658b26179e1934e90f07c71ca5b60c67f96178e237e6f1fc63b32d2104cb6bcd5442abb3095e927f9089abb58e0f833b3616158f51b04d0b04826fe1c42df3376645799693f3cd75f93cfef0907594e8e209c69be32ac90bcca71f379a5e64f567646befc8a07fd))
(br 123
(pk 9 30 0x236924d36532eab3b36ff1be0f80e4237dd81dbf784d98bc075da0e3d0a991cb9de6cd01d76cac258e440c91acb4a0b0dc2b2141f4daed89c5697e1343b93278b4a78280e8f9e68763a06e776a3eafdd93c82b88cfaf849cbd9e6e72239c63b9ccfc1282a0d8ec51c33baf14fdce737e4d8f4e4777f6993c3244e24161301cbc6790a0aafecc152bef37fc2d06038fe132797ee2414579505322b66fb1b8e4beecbf4641f426cc14c2c0fde5d8890662c1afebf388e2130ac07d3e433fcd0afd8cd99788c842604e3e16d65dedf4de234bc1f0269e3f81ff47f27bfe2354c2c0998986c6cfd9185f94983c65b337a0b2f8e2d9095579bfe22325acf0bd163473f8c4f6262cebcc64407378016d5f1ab28298ad24c05a1dc9888b7f51b2780fb3364be7ec68c59a61b1c2b43bcc46fc975fd5b5b2ecba15a3682b49e5fdb26f01d545f15c3d7e46c746bfe9d)
(pk 9 32 0xf26615a368523079cbfeb6a3e7721b485779455350600fe766e4c574f367bfcdfaa5e47ece30b0390c1e4ebd92901c5be4930793d1b0adbfed6cdf33d6ec8d9a68bc261996bfe15a76452193d0359dde7b04d099f4e534076f0aeb48a20f1658598a36f366aa9953b649d0790b1c9e3383e0cf969dd88a0bcaf990bfeeaecd07c836fabe9b2d8fbcc858e6f27e582c37f669a72ed179ea1ce26a126930b110488ecd8b2dfe05b4242c77a16faaf8bce4c052172314e86cc2e42c4238591bc926fb79a9b54d91ce7c7e167a6a9ddefb23785da5a7bd99140b6c727c16416661eef1216cbc245985e448f19b229a470b83e3cc48bc18f61a9bb3655da7b22b122ceab164a6dffae6bcac97aab3d8e213379df87279226a634f04cb4bce246028ef4d2aa1169ab1d060f2338f794c4fcf1dcffb246e0b04885c5af67dfdb47104e341cb5cbf7cd4932b2b51a712179887663e43b785a1d60b7d8b242f3378cc1319327b668fbb48a07fd)))
(br 117
(br 151
(pk 8 30 0xbe02dbe9b278b68e4fe5dc040775656dfe8fd6901a3396d034da22c350fa0da6852766c21d9e50ad2e47f9e26b93556f84b46a0fad62cad6dbfd552da5daf0afa6bd369d7271f23e131552eb485b3dbfcd9cdb2d5f4b66cd26159fc9d04dc989aad8851fb3439d3cac4784de7d3f18b45b4893a8dbb52e533fc3ff7cc331b10adb1c2c224d750caf7d8914937689b2d84fd7a5b2dcf1da961311595b5f1bfa1359e37d23c5f114b4f0ffcd13edaed24dcfa766fbfa5d1a8684439692b78d96d3556f8971a46b3cbacb5569e56c7b0b5a2693cc34bffc9d872b6a353b0acff808855b51b80abeadb45571a5b04daf75039795a8521fbcd1a7f41e038d2e4e826d798cd90d1cef3c05aeed7fd85ef84d6ccdf8322989fd85910896e99a586535712c9eb68be80e2fa6dff4699ccbbb)
(pk 9 31 0x1e639cb7f3039146c5a6744b02d5f334cc8cf3be799e666f62d067e67731fd4204dbe61e5027959e4c6b7e7d1b54c5bb03de6c52353b6594b68cff464bbdfcf3ccd8be16a34cffe2a86d76671c83d746fbc926cd134cd9e33bfe5ab6b5ebb4d8bfd4378169b5d8be67e3bfe61c7c079e622b8796d90ac6d654b027be19f3eb6a7667c6cdf325b99d36ff9753c114b4b9fc4beca766267bcdcf8c979b616b4c7bb16a355315b36731b7a9ccb0f17ccbff82397d5be33ab9d56efd3b90cc346f653649905cfb933face5afff99e55cf3aa223381bc73660679d384d3311d2792c07784dea713467647233b4c88883ae315af3fd33eda6897d73e9b7fc5f19a98d3e45373ffa238a11364448c848600ace3dc5557563ae8c6b4ae9b1eb93233f986b3a9dd4725722ffe584b5a333bada326cc13cf659fdff26fa89a8f8f5c9aa9cf99f341bb1c67774d))
(br 82
(pk 7 20 0x19e4b17f2da4e28fd1f75535ff6fb1d8c664f35088a71f750cb2cae3304cbaea237675714dc057cddb7ce22209876c643506ffe912e62d7c53788baa3e1db1cf38c07d98d7c69f598a61e33b93)
(br 123
(pk 6 20 0xd28703a359e67f7a153b753f8440b23314be02fc569772fadd5f7555722d8f959e391f717fcde63f26110f)
(pk 9 29 0x5e21f36f96b5e4b2f53b66fd5f5b90e2f32697241ce503134fe4f19cccbd8580b4dc6679e941f60ada8d46c9e15910ffa4d7a98362fa8fadadffa6a57d1aef283317bcd3fd2ff9ab1c7d24c45b233a148c67a9dcba0f02fbe8fa5b5b40535edc4d35c225e02a3696d3d1a17e7fe98d0d0e42e666367addf633977980e0f1be33fdbf1ce38fa49a7e77aaef2b98cfd1110d9f7d2e5d22e15baad425f1dac68cadaff8fd22ffa5d690a63229e41dbe9635319ecd2051982e129717ea92dff727937efcba4f7108a320eb723c52dc762990b1443e7b2391eb4d959ed246b519a6e3942431935d3b67e3843b54b90b3fb7c7df26bedefcbf7797e17ea3bc8ac772531a8be8fb1cfa437546335de8d75d792d54658e442fb8822ef3ef07abb8be5a60d9835f314cb290dd766ec14e0e4227ae8bc83e319aef29e44047eece0d2b99714f38e699b9be6354aaee31bf6ab92aa2e3ebbc7943ddb1b4bf519af498e7fe131fac7b140179ecb5c9339111b39518bcee5777b7d6620e2272ead790e656e6f2dccc5f279aaef2b1dff24cba467707bbd57932b36bd9e2faa8cf4d)))))
(br 161
(br 166
(pk 9 26 0x3d02bf3ba82de1b0137f2aafe969966cf2fe552d650e9f6cb83177e5c4aad4bc657292b3d037794c050bfec8247c9896557dc16ef4dca6832e9c46df09dc9602c63be03bad8fbfa5d552d354183a714daecce7db78e1340d33c8bb865a0ea580e5ecb40ccade465377980bb995255536bb12551532d55e59ecacd594763fcfcdd67882f2a7ee117d4db9f18b3c0b6cd2b2e14d9aa7f0e17b3d5524fd65e4c2f83299fa3b2add999961de3821fd55326bb0bc3acf2aa8e81b18ce9b37bbcfddf0ceecb4452cfd0f33d18678e55235da6c2f3dcb32dc4339a90bed1f19cff6c326a8fdd6c7d45969fce28f8848fd95ddbbfc9a577be66bc99c35bb0e864d24cb0625d52da832324dcfb358b9e328cec2d4c5f4014edfabc51f4771ccafd1d843e554ee73fdf8c828cdb67f1792d372e836afcd8fd8723553f92ce2836796b1d8f2c51d95548eed8e44ca836fa6d0e712d19196c4859e67e32579a0e336530dfb0bdbe1720aafaab5f217b3d967f51cb44aaacb38bcfc892771532b3de67f43fa4d8f3d7a6e96bb1fea96b2a0c8b86b3)
(br 178
(pk 9 31 0x65942b0156743e3301ddffae417d6662f36d9dd034a014be9fbfe9b8c5e5599ddde9f96bcea954261165850cc44f455fd1986c4b9a0bdde008cdc8cd4b54b77440f6caa66f377ace10b55e59bfa6b7fdde45a45f4ff2a1133dcb7817e50ce54dec53f8f5dbfaef4fd37429de2c7945d66ba1dc7bfa9f836f21e6daab288bca32b9faf219d663b0b39780af377b341b4585e4f63de145889dcc5ba959e6facdb7360044a5e22ff8be9fa6c8cbaaa77e4cf202959bc36543b1efe81f54f222fdf33f559bc876469fd9c2f5718c5e5832aa8fdfcabe50ad10ffb7da66f78ffaf2a9b4cb672a804335500c85dee4d6732af3af2ff51da4010c5033b9b7e16bea9c954c87397b5de21f23592de642dde77c14e7e0f7ced8b32b5e446b4ffd2f0b76f142f572e90a4dbccf72c6bdb6a02afe542fa395c032ff2362975a401778f40565ffc2dfd196f8ec63dc9a1484bc727050dc87283c195ca65965fba19df66b495c3b236280a3d7797e0b)
(pk 8 28 0x658e1791789fba47599542f37449a395167f60287237844ff330fe3e12ed797da2f2a3f3b91a3ef0876c0447002f36f4acd73ffa0bce5288ab359f7c566cd07e59b04f78cac6f4fcb17924447f70a6f6c6f384accb72dde33b93bb1bc1ea3b1536ca9153729b34caf32f2d0ec2b19d54e159ddf0595c314a1d895bd96096cd1d05cd4050bc251412e1768e1acc7853c8a6a8b40f6c45474de87ffa20bdb33968acc0af34d94c1ec535f932b9595c6e837faff9fd36f0ab3ef2b33579358ce5acaddf765666f0cffacbc70bc234b59cff3c1e75e8fbc321acc2a32662aae4d0597905915ade667b84ace7e6f0797ccf07aceff99ee133e2d3622008be9fade07de2566a66a1d99fb6cd17b2b0765f33)))
(br 164
(br 117
(pk 8 29 0x619cff9e3b7616fbf26f438ce43a0876661077c45576cebde3de1ab689e1e9b7fc1adbbde67b385ff4d9bd0e7933530a7d58f0ed297fd0ebc4ebe6a3a3a3394b6b1bcc36b7df6578602926417fd4716f16437fdbe4b0f230670d991bffb06a696a6c6d7936e1f3c0f198c376c8603bd915de83a9b762a89fd5be87534cc3b67b0d33eda087cb7d05fd67aee06ef0741ec5d3033b7d355ca6b1b3cae29b9e6707d380b3015ffca8390de6577953ae91610b6dc5fea36e4c1eea319cfe96fb6d1221385d065b89d6d61637dc3474d60179e0b9156807ed90a14ba8d2bbcbadb82ed1f08efde3906bcf5bfa039868572646871d87779fb36d076e7a3195c774e2d5fb857607877ffcb)
(br 155
(pk 5 18 0x3caae8913ce5464d1460b9ddfaafbaa5d1672b7378de9b7eaae7b93)
(br 113
(pk 5 16 0x4246bb65279a9f6f69b97665d59e9fbfe33aa8769b)
(br 174
(pk 6 20 0x2b3698cee7c1efbacd8a78559f99e7ae5d2b3321cd663b09dac1fe53f2aae1867d76c278d2adde53f5bccaaed18bbbf37a2c3b1bff4b53f167cbe73caecb)
(br 122
(pk 8 26 0x345598b72c1ce5d67a5950fff32164e8e4c8666d39f211c6d2164e9e61ca6f36553727bfeca335f079599abcea812b73559445740eb466c27216bf1cae8acc9d4de69b9e466ff9907b4ef8931e6adfb289cb5ff53b2c1e4f137acdbffac3595cf1f63896e34edc82ba7784733f0a9a66c5b8a530eed73ca73205ccdff278f359986c10aa0d9eff99693191994d47aa11ca83d5c3dd561ac55c300bfa81bbd957983ca7ae24caa11cf77ecf07a9eecfd078cbfe11acd0e6acadf5d8cdbc726f5da3)
(pk 8 30 0x53ab33be79248b4f39015f6ea3f76c9ef609a6cba9fb4bbc6b0eccc324473fbebb4dbcccc8bada0eb5d5fcaca8ce9f8a6331d95f5d3932c2a0a56649a7ef363d23cd769fb0bbf3d986d277394b227cf77baf9078fbcac2d1d2ea15ded2b38f646dd8f5fa356f8a3e5acf3c02b9778e7ecdbd241ccefc276fbfecf608f4bafb11cfb08eb8620ed37eb05beff84775ca73b6d2efd7159b5772ecc325968f4d5a5598f6bbeab38cdfaef223e869d66d51fb04451f7fd261dd52a97f76322aa7e29d9efd8a451913e7959aaf7b1b2a6dfeb5c3b46cb1ecfdacceed31107975b6cb0ce72cb1127876fd139ad1b1a6dbcdb37b7c4507751922b058a2fa009ed4e334ec1ecb57))))))
(br 184
(pk 0 0 0x0)
(br 166
(br 117
(br 143
(pk 8 27 0x1762dd941ca69b47dbecf43b5eea2f0c99c46c30c8ec0d87a6679991781bb68871896f6460f3c36c8cdb897d7285bbd996791aec0a0ce7aea028bc6c99ccc3e298df13e5fb0156e0f5e21dbcc7b544355ef3c31959a96c5218568317d6330fed0e4590ed6ecf51c7a02ca4bb1799eea0f418891abe875be503c0e776f20cb73ff2c299b2cd07e5634b3753c51d1c2c36bccd0781dfcb4c4d9328fb292d1a6f84c8fe568b4bb1938e7f350867335af7f771ce58cdcb0e03a1c24e3d656e8ef0f9ab6e16cac4cf803e17b26f879afcb03bbfd8d5b32ccafe25a1f9971bad876d7a521d8c4e33919868b269b277e59bde78a47dbadf12cce1db5f9e2998b44d78670bd9784d98e9b282fd9b24d3cc3a67f3e3be280a57d96de79999cfe3b7fd)
(br 151
(pk 8 25 0x3ae8b7cd146b35e5a484ba56daf3947e0c82b94a765bfad106da49d48eeb5427c647c5b54da9b12ce1d30173131f97d88a36ab458659c62b3ca57622e4c1b52dc9bb2e9664efb112546b35a2a4779acf90d5da6d055f25b017d4f30f886b3c4e1b1a39a9492b9f59de71896de25becce53c842c9cfdcd20ace4baa6f69f7845a28fbbc2b2d00b6c7bc357f283632d7a3e5a4e13ef8033843acb831946415efa6e77129caadfeaee1c138f3dfca657abe9942643e561377f9e780ada8fd1a4b81c275a13a1f3c139f50fcf849c2d9e26adac32789beadfe9bd0667)
(pk 8 28 0x138c9905e106c78aecb43b79b5e3383dbe46d9539e76e79fd94d8a63067a24135f4eeaa009ed8594df6d7476dd1f6bcdf708cdb8687e198ec2abdf3ef09e79ef200b1ed79ddf6d129a3ed927fd076650cff5e5b25d249dd1f271bf952c33c51e7be46c56bdb2a70ee0c7bfb523a59094cc027ea98b3f95de8815868323dfd0f7c8747eefb2b19c44b5af4b6dd4a4726433434f3d6d7633dbe6633b5edd5db0d4b4d83c1dea1bf55762699876c35a23268fb2b6353802d787a1d7df78e400bcc2767a6de64675323b29e59167a62ef8e68e2999c4bca67cb8c524babb6f2dc104cc9c13778ec8c4496df689dcfd2cfbe4be69b11ebccb709e6f203e834da0f1f61abb87)))
(br 122
(br 139
(br 115
(pk 8 19 0xac9e524f30cf90cb9c5105be24330e6bc338a2ff0cc51fcce59a7644399226917ad1fcd6a9081e0a84948209885ab7c64d2fe494290b0bea832a74727409b49be278fd0e79b8abe1ec2b1467ce1f84ecb7942a0f89bb5aa3899254f1048fad2df3f9594927443373c992cf978e28592987208e249134fecad07dba8709892cf17c286bebfa5ccfdf6eb2c46aab6134aa72dd4b38b068c9548a1cdf79d912d6e5)
(pk 9 35 0x5e6bbaef24d3f27eff85ad6d07c9265f354859382671026be038ff0aaa94d6b69ba116b6e27a5500405a6fe19e461b542595905a9f4422119b1b298827573c430e3485437551afd954bfc8e38add7706bbb541375b2138e987fcb8933603ee169d69a5d6b6c596ffaa713c84c92c7be57c7a83eb4dd017eebcdbfde6ae501ceeafaf11ee6970d9ae2df469e73d9599e1733d6a5835d2330ace70b79a0f82a6b5485b4904c192d365a44557f6f8e5b63266b85a6c7d389688a1cc887e0a8ff4143a25efb2b12ef175b0b52ce5be970bd24d3697f1875461a13ecca0e38ec9f6d96917e53ef1f9125adb477f91b4adb14f3940ea1d1fb6d0aa69b99a64aac6a7379866aca447d67b7528fe7932d1dbedd5646649b3485807dfdde9fd51febe3d12d69a5c4d2928721539bc711270e429b96b50574c0ad52257dbe713376388c44e8d38b3d8f134bc2ff303a17254b6838ef8da63fa14ec7942c3538026f3ca9b6c0398696d3b539bc0112320fe852ceb69dad30d6b64e985dd8bc52c64c33bbcd293baa8322ddcb))
(pk 9 30 0x2da2401d0a5e77b5015f6ddaa463bec9e1bd9de70f0b14f20242997998f09cf2707b8aaa961e918f355a8c4cbadbcc1e920acfe1eeca6e7b538026fa61a10cb7fc21c329b3c652e09985a49549a554b629e528ff3309d236a098c92c94fe1e91871184acf5c46bc8cf5bcdd191c74b3daf20edd1e80acd3f9ca5a1ccd43a17982f21711ca593b838fe9d3ca0e730e222422df0049d4dcfe3d60d015f6f353f84874609696fcbfabb03c7205eef85ada7ab5950f77407569fe713f4448cfbf27f53a108e882ff376091193d5cb1a3a5567e0fe02f28891b7ea954e18ffdec642d919a9cc3379967a37ea804cbe16bc4b2a81325b9df6588969963fef9923fd32b230a9f4d365cfc4fc9dfa436cb2b3da47f4246b5b1356d6ff6a6532e7c19a6ca477630b42828269b1fe658ac949665ee8466e9faee1c4632cb71db))
(br 97
(br 113
(pk 6 20 0x4e87428fc5a34442fd784f83496b6867ba0168fadf1802d97a157ccffa7ef5249aa6d760f55)
(br 101
(pk 5 17 0xdd502a2c7a4bdb41bab65765d794d9a9c5a66f)
(br 106
(pk 5 19 0x5521a976ea2d36f24a17e290f769f8ce211d8acf152419f6de4c9ada2b371b398a824363)
(br 82
(pk 5 15 0x1dc7cc684929b83b325a434238488b3cf3adb5baa3d66db)
(br 105
(pk 6 27 0xdb21d9ecab1ffad24acd21aa389af9b31f2be6740d0face5d5d92555d54ec6229f887f7cc5cf177b6712ec39bc9255fd45d6622e3b)
(pk 9 33 0x5a02d9172f0835992b4d59df396efebcc5a8ba06c63afe9984ea3bda7e105df2d4ecdf02ff496d172f28f0637d2cdfb737c9dc69f95b37dc98cda0bf7c36cacc2c259e4fb7544b39429be852e45cc706cac4b2762f915b2b319f598bd064a5676dcada97df65645c733b62a36fe57c79efbcfea7633d902f20b55f6029bde6c509df7939fd4920a4bb7fcb898e2c7ebccf266413d8577c5ecd135cfa148bace9fd170e0acd9e4bba3347e2bfbacf27669b71f79179fc8b71875b7f4b51aaa493209d6da8f54c6ffbef2681b0e83e0acca2d1a4a49226d98f75d4acf7c863d628ca1db27145924deba005fd5c3654f6d7b7585b6cb53b4741319db71b70e87d092405ba8ec1d8132dd5990ef96e7f85f17fa9f9bc6f33468f36efe67a3e64b4accdab682f19dfd390168719634b0022f4fde66f3f448cc3b39458ff46a49bec626a0a6ff5b19d4fd06a3d50bf6cf2438c327fd6345b6c94928d23a4db178495b4dc2a46dc80b04c923d4bba89755e4e20c44e5a5ef37d9bc668ebaa1652d2e4351d8a8343897e47a71df10b6f64eaba2dff484766733c4405bc24919d9500cde1575198bd8a3211dbbb))))))
(br 113
(pk 6 25 0x1292fce1c07778dfa420939989687f42ac6460f5deea6e7e9e8ce02c12d53f1aa8f54096541d68bbdd52ebb38ee90ed58f632eb48da834dd54bd3607f9)
(br 82
(pk 5 25 0xef41f67b5e32eb765d9c52db29fa8ec625ed9ab23a6e828ff0ac672483cc3138847683)
(br 120
(pk 2 1 0x1c7d)
(br 175
(pk 7 23 0x188f0d0899f34dc8e19385eb47f0eedc958cb8662cf3e59f0b2509f351a8b2dcffd0ceb70af5dd4dc3be6eff858cb7ce52eea6fdb96f9ebbdd37f1e62ce3251d7f5be9683aad9065af92dc674180b389bd3f698f5a5e4d5be1e33cc8bdd506714596a7eaccd44e0fdb11)
(br 187
(pk 7 19 0x169f6acd6e8cd3ac8ce0ffd25bcc3d8701d033da9d8d176ea396a7eacf6dd419c7d69679c519fda77619d74df66ada26a3ec6cf3dbab6d064e92a2cba3b32c53468390d8da65d0a8883cc9faacc95a44ec67b67a3e22320f6a2f)
(br 110
(pk 3 5 0x2f874ed6e7f55)
(br 102
(pk 6 22 0x1545a5e0e80b2b6368bea3f21da92cdc4d28dbfe401194b625d50bedb8e3d6b325cefd957c010ab2a5a019c485d60e9d9b74e1e9fd0f960f)
(pk 9 37 0x101b4741a0ac69730c2b05cc507c943f8911c1a5f4d071792c3ef546cb76984efa7633985b5ab59b3ca3bd91fc3a2c86c538822f8593866dd2e62b6b192b3da68b3892c1530bd272d3253be1d6d786b39a52c4b711a8ec46640da13bd0f9e24df00b0f9abbce24329a15e642f64383a350649c723ea0f99f0b4b9892a137d8c6e2b69d04c323e857a4c54b2ae98858a9a64316712f1c4696a6243633892d6f598cb4fafe8aa4b5bd673f05eaccd547c2db671234b82476f31c6da56695064b4fcfdb76310e87bc799917ab335d316ffbd5372ed38cf04f0e25a4d50719c7a2cfe1b97790d0a2984d664b3ec24130759d0a3e20e843bea0acd2d5a671f31c80a5359c7aef3579bdfe97764c59632bedb008f31778871fdb873bd0e1dc6cd9d24a4384c73f8b38c9613d521fd01267f7a8e26741da3eea152125c58091ded9eda5d56713bbf3cd3f34fc325f9626e230808da152e90b69bd1db2ea4e3fc3b2196fb6c52ddc85d3923271f4c8cd03b89fa6709f3c1938a3e46db4747f935b1f40f9785a0d8d69964753f123f6dbed9f3b70f)))))))))))
(pk 8 33 0x258ff0ad6e870ce596edd19ea5bbf82ec2cc716619dca70590d04c2a61f8a632dd60b213bf99c8053308f6e15fd248f333668bc42a7e4f3220d7e65ba9fec7453467eb8800b0fd9656d066194e0b21093f8e19dc2a4969889c5e66cd45bbfe97417bac68b7935e4c82d282b20bd34dd9e3323357eb8420dcf6f92486b933519ce125bb12b669761661b3c66b930adff30dbad12f6cf86153f905e991adc70cee8e9249e339a6e12fa8e79802533babe722f47ecf19c92ed17d6e9b69aeeb3))))))))
(br 117
(br 155
(br 109
(pk 8 20 0xc5c73240ecb0cefc2fb4e64a1811ccff457ea04cce2f9f754a76379819f382e298d5ca762a1ebcf3199b28b69e2e9113c9198bf764ba1a0a3365b249c13d3fe92ac6bb0ff4aca8a7ae53b5ec6c36917c7aaa62d6752eb4c86b3a148a716aaf311b4c8b2d9551efe94ef3cb32c978b2ce8dcced59dfacb29a7829c710db2c6662fcc32e9fc66431141f1fa461986e34a43c49e8eb4b1ed957ab)
(pk 9 23 0xd30c98fc969919975672863fe55d44a99b1c239a6798cd6b24feeaa762b798f404d319cb6531d5767f0379653a72355b935597086c95a530c99ba9bc9ee4c7aaa6229153a7a41ac82cabcf2dcfaeda67f1939e32bb3fe2882bb196ff533cccc6ae459a73d8dbd698eaf64d3561bb5d4e69c3fd44b69107cc679e75e7c872599cf37559d2469c3ee9a2d7969fd0b1bfba802ab29f1e424b6eb4a0ed3322a4a9eaabd919b5c470a74ed90d9e6530149317d216bdae3266b59c0155bb8decf53b5c5fef8bee7d8d569deeb1c5f62c699061c770d84755b653cea6f8ff35ec9c911dc52b45bb23b9129f1956c4a7f09e111ceb6725ddad1819e78a008f4e5953471cd2c6eb520adb29f964594ed2ab532bf671e8a6013969a335eeb57f4ea2ad4d4e3fff4fbf31c9131cb67eb2b8f33d8dbccb32c5f37b4db356ffa06d61d77f1ecb2363a93f417fcdd69d0373e33c4c12bd4eedf8e63aa013cfc73f8894d5c35b19959d0e72bc47a9da0d0337b7d54d915796a942b5cdeb4e7f4676981c55fea187f16e5ebd03459bd0e6bc573))
(br 160
(pk 7 25 0x39bf5efd39d8d5c317d5a338898af29e8e89e675cfb49e7be4139f79756946aedafd16564685abb27ebc3b5c306c2381c6745aded1198cedf571ce3e6499f978e19f92df3fc1335fcf9e7962548e30a73ba3aaec47b65a6e7d765379adff8f2ea6619e7905c99ccbabb3bb5f5457d7)
(br 164
(pk 9 31 0x313599ed6c5f6c65a3d97d2ff47cee570477ea9ed8f405689ae1f6fddb3b80a57d739e7b0143b479f1beecc93212a535db780a570082bf93aede5d148736f2ba1d7614b45046b3daedf64168f99935433c081b3db7dff39a1cbaaba63581335f522c3c5f5ff077550655a3b248647f7627f265a665de28e6cf30c4e4f237da0c1034c5cc1d27b7e59e1112baed0e464f67975868f4658a7331f99ddae2ecffcbf2254dea38be8c9a06206b2a3f1101c0fcf26199dfa8fc69be1998c53e51f82620fcfe97fce9bcf2875d469e6ec2337ef81c733198f7fca363e6d8cffe32a017dbfe63960c8a53cfd01d5e2d114f961a817fde12eb2d4c8b123861b583f554b96bfe5734d7f9cc07fd48ec7e2784cba7eb131f95841658265f63e65c69b365dd80e98b31f9bf7dff27fd9b317fb2a2563e8fcbee37bab)
(pk 9 33 0x2e184dcfb75a51ffd1fd6975c9919f630b7b251119cc32d73e66198269521e3e755d36d1897dda76f30b080698eba8ec6813bb45bf6c7f9cffd80a1394c8b3f362bb73c09a5f5e64bfa63e7fc853df69b19eea818ebedb7dd8972c623dcfedb7a8e5fe73f8a7740c2953bec4e7b79b4f5c1d25a6ecb2ce53aa4979688786de7bd779bf554dbfb7968c7465db6cbcb0da4d7c653814afa092ebc1ec3b87fd2d18bf8d93fa991d7b658ddfd430cf4e18e5bedcc3fefbaad1ec87cbd30f6c329cbebc4be4db3edb2f26220a3df4584dda3c2dbdf36dbcfdc7bb79f3f4477cc8d70d2fbee7c1d6163308b7d16d2de07e63d047b03fed2fa6586bff57b372369698cef8ce1e23e418711cac46db117e79f1348b5d074df7eaa97fbecff1ec88297dbf72c83e09ebc777947df67b5a75dd259af4b8c12a53c350f8ccf7b64b76a155464fe8b4dd96f25b76439ec41c2c952e628b075db47ab))))
(br 167
(br 155
(pk 7 23 0x79c9193d5e518fe92af888ce209b2a7218ff47d8c9e8bddfd32b773c8d28d025d53aa45b1b98e6462fc580ef363418f485d554b7f4e2bd6493c5a45e72c64b59cfc7c6757c6444afebd54d7bff97762eaed978e6343bf4e60389ea6fff68ea8c4776aa73df)
(br 163
(br 102
(pk 6 15 0xd7e5f9f2cbc76d9fcd787bb4f26716d508c67acf7cacd952446db2bec8d79224bcb25c44135b2aab2d5997d47)
(pk 9 30 0x1b68c86d31953a0e7b07a76e6cb37d69b38f1af243c502237118f17c964a5b966b753475eaa3fc47b655df03d3c63cc917963b10eee47b26c9bf7e247f0be97dcff41db64fbaa19c93999caa736c92a126f388ce8ce47e1c1e8ba3bf5a64360a150643f1239c5da8f969bdff43e810bf5f465d798471192496df21ab369815a37f1908fe9b71611ff81b8f812468e51db6b4478ee639878b42ecdf7dff40baa3e6fa58be0faa566fd4f10a4ffd699fa44fdc10bf2e79ad1fe2c7f7311f50797f57c9da556cf9278ffc90b46b73d78ce87fc59c423ff1c53c732fe5e9063efdf6b3ac1ab3889beba2f58fd74fdbaa41623d0e6f8ad92c242295676aa0a41ac479c46d4389e67f55991f1db248f93e2cdf0efc8fe4f79ca822c413fa7122bb51a1e26b04b75fa7176a35297a4b1f0fd53bd19699c593aeff8e6ab8e7eaa876c9f218c7e2d18c4c7b4fe9741e20b99c4675661db25e588f654651620ffe0e795e91a2c24be233f4c86476c907b6dbc6f9ac9ff6f32188878a8e0f3ef6d59b276728449ec74592a35af1f7a43b4593e8e567be5665f57))
(pk 9 31 0xc311b17866faec7b8ffd9b6ee03977ff3ce379a341139a0fe57a7dc5ab346bfedfd236ea8b3a068d73e5fe853ba1fdc0465aa7eab3d2c7959de9268b46f52a9988d76de0d6672a34eebb4123e73f8cb586aa93d1a62bb23cb07b1fe67f5e52e39969134c28ce11ee82630b29a3790ac821d92cdd234dc961d848a62113a482d179fd21fe7c8fcbebd8e7971374cf0e14d8f0f76299af873f5c5da0f63e49471eff4d3e5a7542218edd513a4a7f04e903794248cf96a8af894617fe9ea758f9971ff415b35e251a0a3864bdb3db98caed2546d324dd863f5eed1fe4b7864abb2ee5316383c655987673f3be63aabecd9653c955ec6427ef7c777dad6e9e52e31f7e48739fdf20881a20dc302dfe80b21dba8cf3764931e4c591a3e8342a0e0d8ced9261e27b53a76c78564b2169b4403e9348f19d1eaf5d54ac7d4a7742b4ecdd429b9ba97fa02c22471676bf523cc5161ec93f6a8c717e4e7d8dc4dbbb083fcfb0b03904a6713119d76ad18f49bf1f2efc730bb96457665bfef66f27a355c5f)))
(pk 9 33 0x5f1b2274fbf98bff09f6d922ab6ffe73d46bbecd6a3876c937b654dfa8b0d820f6ffe2fd537b65921da2d74532affd9264c59bd3f628474627e9c3aeca313f904afb68bb51351eab3c4de9f53a6ef613e4aa2c67ffc71bf3cd269a9003b6e4d9eca64e286732ed925c9ffce236759b2b22d1c22cb8e8b02199d2ecf6907bb496b324b2906fc2d235232d711a1d959e4119b4c339963cae62b3e9a19d943f24db116fa7c6493e4525094632cb4683c92a744dc438d349f67f266be8e09fe543b7d199267cf125c993b6f34ec338a8c802f258a8b692487b9351ce2d31993e67e588e3b7811c527c1eaa4baf3ba3e3351ce22be3f90c84b5991b67fec9393cb534d75679e2ce9fcadbef2d608e269771616d987885403fe4bfde19938f653253b413cd691a7157393a68d71d096fec83c6bca8b4d6ee494fb5d54e4958a5fbb0b488bed745bb49424e2db652b3ffa1)))))))),
(br 162
(br 160
(br 122
(br 110
(pk 9 32 0x21456346b2d9a2d123fc6c2b10e08f4cbd304a6b67ee9259c288454d9b1a9dd7e6731a44a0fa364d6ce43cab0b6205fd96aad33982e55a9dd6d346f993ed4aa3cf2d09f42cfcee5997560c129e2110e5c3866d5f369469676cd02ab75b498e3ca393cd072ed9b0b3b92582d2aa60e69929dd6c6cb05c951a22b1874e63980f8902ef0d23d564b85924eb3996b2aad0e3d7c48745a6ecc64f3b9950754d576553200c3c4f8739dcb03d2b0849a14bb44437497b051a7ac0364741ce60f533ccc93e7ea348a33565586f9622b0f90d4775a8a4f2db8cc77646c8b95799e6645773f809b32485cc6de096ff62c82f1a6698915568d30e5978e459fd9b45e40b60b92595a1cee556103b96637b1234fd8cb34aa8243f30eb9b3a701fb1c6c4c31833f8c8ff53b5c17630ac85a436b9d4f2575b354bb2b2dbf)
(br 166
(pk 8 30 0xf0a7909f7f14dd0285439fadf2772b259673bd37c139742d955171931da9f95995a853f2cb636fbecdecf46bad4e7ec1c2f6155327935966278787f27bafcaaa1c64e0c43aabfb48ff06cac816acb7212a4bd6cc524873521e5c9524dd9941e4f354bcec8337d077f35123a5b13a2b69a7641e513c3c7faab5b04c332e490c1be61eec4f5dcb33ca1dc8a849bb21d0a760ad504c1e15a5cd5263f50d7881fa065d659cc82d524c4a4eb2c9376f912a64d76a4f4ec2b24a0cfa186f599505963273398d79ae1b25becab44de25cf3f6144a87b0b30bcd31769aad)
(br 173
(pk 8 28 0x1f672930ecaaed071cc3e971265984b9f6abebbd6d6404b3e562ebceccf33ec82ef656baa7786c7aed78b202126178b32bf691359d82df0d6c0fd8f79af108e125af1667d3ccc40fd0761664bf6ce9e5ebb9de44c5ffb37967573bddaee3b9747bb3d580fdfc7b6ccdee6b6e7487ec7bec8b36161e2e7ceeef13868c14f3fa76608792457bad9aaed1f4b9ca260b6790912b54aeeb3eddc777b226c230bcfb4876cd86c1c91e9e6ccb4f29e5f4a3cf7c250ebb44e0c5a966459b202326eb65542aecc27b4a5dc3817cacf3cf9e4af35499131f50eb3bcc874a9fc87e35326314fcd2f443fd226abbe6abb3c2b6ecc42ca72eb55bcd2ec8090fd1f251dfb4b6ecfc92ee7d9ac115ebb625e8edbd4f6099325d55f6fd79957360f18554a9cc57bf5e4d4fa32639d41eb6257acc7b05f6eeed8d)
(br 178
(pk 6 22 0xe55db32edb373e8d77bcc03193c0457a3f7e8ca27e41e6aee55df0c2943a25ab278574aab3789ddf3512c1f234263becef421a6f7237a11cb0b2ad3074824f31656589)
(pk 9 27 0x10ed4a7c90ee24eb834abccba7f193075a60f15f4e6f4ecd5da5b506815d852caa9df679d5d991acf378c8bffad97ad8d48ffec399eeb43a766a254fa921250fd6ed67ada8d40bbdd6c57b2a7337b13f55502b69ccb4ba0f79b1ea72143ecaa1596ca6a8a658eed167bb457aec65966bd6a71b5956561720b4ff968d22a591c31cbb8dec25d1843630d64a639ca241282337a2352a0eada39ca9890fdd6c8a3f9de437c8b5cc65f107a9cd4a6ee1f50eca57b24c2ae4f8b592fdab278843bfafca26cacabcce6e5024127d4e21d59e5565d696cc92fd679ec826f53bacc8bbbd0f077bd2d4b25375f907925953995d841273f10ba7d317ea1c0583d3b1946cd72cca7c4c83d3c4f799cf24257ad88ad57679353ea598fe497c5053940aac661c9678219fd328ca789e1f0734cd47f0745f616f34b659fbdeb65ea79247f43473de83e2cfe50ab4491c4ed3e6165c4c7284721e22a6b6c15d892732cc972167daa1079742d31c99650787d5af30749e5785be402f1f894b6d3623cae87394a8aee69d8c39275b8d9b397559765f10b6bbf31a4b3c12eea9d6c3a7916a14dc0583d4e01b4d7a97366aad592ab17d1a9daedfc6404fa8fcaf49a5)))))
(br 115
(br 112
(pk 7 18 0x3109aaf32146d945ee5955595fa73f8ab94de0390a367daab0864cc884076957dfc275c5312a1a8547fde1852b1e6f208781e6972ee396a6946391c8bd2c674a68dbbd9580eb4eaf317b481b414616224fe3092d0c8dab32e9cd786b6c663d6693490d12cb079a80350e18f532ecea76bd8de677350792b00e628742c8d985962f01cc91)
(br 77
(pk 9 30 0x5e113c8adf7bedda73bf23659a914f71abd44cde5f9bf1b9f3ec8a75b794ef60ed058ceb4fcd37c926a5a29ea9110deb1e554147c69eb07125edce9bf460ea71fe8125506870a90b06b047d3f94e477a76cb883f6b512a48c77c77dee31bd8d4792acac827bcd3ef9f12c4cd166a2897310efadbe6178d4e89916114f7ee7d8d809ed1aa3c8d899a37a30b792acbb73bc0ee89673aa169014426a17bdd52a82c91f59079668db8f74e77b2f1e65b79cdc9559b95066918332fca0a6037880110c16fc03ad18091e7c73fbe4f2576a1886ce83b5fb108596e4edaa1b8bc1647f0cbab291414b5de4345fac6d40af7cc7b0bfaccb8cb3c693c2fcb3afcc1e46ef9be82afbb445ca84a9675a550e4f634b2bd3357fb2ddb7e656f32c45cc734679d3d59d63afbcfe8daa65fb13ded0e40fc9f65f1dfd608f1a90d2b3ad291b67ceb1c59bdb2a26bdf30e7ccb3bed871e5b4aa7f648e1fdaad7f8b5d6ef196930a08ea64fb7b30b4a18f354065500c84fe038c90c3cafaad39f63de973d7)
(pk 9 27 0x1f6d746d7e84deea0745fab3269cab59c42bf04d1b1c37868f92c6294bc23be21a921f66e55a2e6f306d7c0b2ebd67202c84425e4bef444c89db488676fd075e884164cacbce49e19c6752565b4fe36f908b1b7f0697e2522c6868317b299175b1de35444c5a89b1439137b068960e4a886e5ae1d65f8fbf2f4e46244b6df90feba164bf15f92fdd554e5ae85955a0e87cda7937c16f188619bf1143846f1395518eb80b66d14f55f496fc913c64acbd31eb9af54e44f2f01faa98ead67c8c18c7e41740d0d610f5be89b1e4ba2e551ba0d82434632d68b4f5944a842a416164abe43ea32fc8397e44d50d2e1b10f7c598125f91c0520e973aef9e4480aa65a4b90522df60d511710d83d7c63da47d637efcc4cd2242797b3ad6af50241772bf0f822f2a6422f20bbe5a431d808ad12a682bbd8c8687dbc79bf6f989e7297fa06733aad228a3e0a4b68999f220897c3e2d21cb2348ac6f63bde8bd2d774621adf5610579859669ec9eab104be7705b2dd707b7a838ffbe7592b35ea9ae650e6fa32f73d965e978770617c155967a1d9ab68167ade50217d52dfab29198ddc2b2d20cc85ee65587c1590d22ca9d6de2d1db2dce9)))
(br 178
(br 109
(br 173
(pk 7 25 0x1dc4bfd8af6f93dd6abc203c43bf6c2c79d508c7b0d589e452ff622b3e7b5b5cfb66d79dd7893a79c158f78556ef0147865d7f99a7b750155664776103ba47701f5865961f1549b39769cd6e07f35ea26d23ac47773ad06c212c915)
(pk 9 34 0xd99829d51e55a5980824bcfb973d82feb18d1eae3be163b8ec47133afbcca0f850efd6c23ba343b7c5950a27e1b56301eb39b2f985f0522ea759dd56612b90fd70dda8d2293da86ba536150ec30b2c1ed215e028291044ba1012b615770ad0a602d51ba8c395c8466f664eb1ef0aacf6b868522ccc2576ff17d2551f22a3588f4b90d0466da52e452779f03b8584f7f25aae081d2293a4f6a27f681d3bc4eda4da349e8fc263ec86eccab7b04767d68d18875d4ae1fd9baf59f274ba1db2826aa9642f981ec24a93caf07fcd90d35cf1d66147f444f6cfb4f6c2cae12b82cb47fe67692a8fdb3b8675a5c3b015967b30b0b7992a5726d3d6e579db9e4d85f66b6d43d8af784055df595584ae5c3cb233bb3c9e6b88f3bc0589a512f360daa86585af5a63fdb306dd4897a85ab26d2e131dc3d977c8d095fbbb5b9f7d592326f9d68557cc838ac95da37faeaceb9b345f6c2190f6788df677d2216164a613cf9f22110772c32dbf9b526c09f3eed4fbf))
(br 199
(pk 8 25 0xffd5923d2bbc277aa3e895a0aa563d7500c2b6fbad8264b9717707a637eabae91050c6a9e55b4878e41e8fc0375216493c542567b36a9077e4369b66eb6ed095597e9e8c8533d5dd486ab6b84baceede04a5eece557f10ea0faa12612b9097f90d36f09dd0f8e51e09bcad95e1bfd6570930af4f8a121406159d62a79bbba93c1e0db4d5784579d46142906249ed282bfb4d190ad4888522ab785d41e4f2b6c91aae822d4e5185639d275bd8afcb)
(br 190
(pk 7 20 0x36efb34af0a735b4860f7846107bc285695595f259e55772a99128ec0ae4a351347d2e77758cb4af5bc49b05be8cd76969b9659aea3ca3d676bf86f327b448cf0ddcc1b72bcd219d1db2c648c150ae598973623308cbab2c48ef8a79a4876e21b2c18839b9712f55cfb1e1d91bad8652c7d6939856eb27ef92e25ef8791)
(pk 9 25 0x35d044300dd6ead26a01f8ef29fc12771edfcc23bae9ab4916fb2acf04c960f08b095cbb947b2b9d7da96a8c111aadf35d737c7d83ff0bcd5657226f7933608a26bf9b091ec3f2c1144d7aca83cc21d9a4481f56f081f978ebb266e0a0bfd86d5350793aeacf9b7c596e4bb190ec9e2264ca4d21e018baee557243415967f1508985cc60275c7e19f8b4583366a0f398e7ae4bab6b71872aa95e30a317636d57c486c792f94849e2bc571d9f10f7535f24cf32cb1a8af33dca332b47c2118535d284567d9756111eda6a8ae8d56f30ec9eea55eb15f244b96bf35f4ea12d72e8c9577d56019574807cb649923b1753cd28c02129832b6cab7ea897a5f127aac239643649799315489dde6a56f09a8af7519334951aac223b6583b23bf2a92f7eba15c89dc0edec4e5465914300c8c88476168559c2b44d9e43623dbe2bc3b785e6caaac1f959264ebde3a66f))))
(br 101
(br 220
(pk 8 23 0x9ecfaa732af908e5b34489e82220e92b9ac977bca47a3f73ef0df8cf2312e405b25487eb8691ee7d5c09afc424f827ca5a5c2595d2e4b2ce6797247da34b991a0a9b77b79a4c979554b6791b2c958d107760765dd6d9557cbfc97692b561dfc91a477e6f6493c477c25413d9bc833bb3488977e612355dbe65724d98960f3cdfed255fcd982513cf5f9cb7c4bdacaab46b50974a4ea59bc7746254a93caf)
(br 213
(pk 8 28 0x1d49ed50689add8265ad15f4c2e787bc86973b9c996d3462bbfa04833520c892cb465cc73197690557df2dc9ef89cd7c732324cd339bbceecd14f6644965d27a6d0a23837c74913232266ae6811765de108ef93c134280a9f1bd03784ee91eb76f8c9969ff3044f7a445f8d58e447284b1379817ed3092f565eefe482431b727bb51abe5790a66993092cc9832ea6e424fd71a594170f1123b88a96ac4155fcc575fe69b73bc7757d73befc2211573dbcc166a62ad750520ba57890cc8f66561c904bbfaf9)
(pk 8 24 0x195ae59f35caf3a91352cf86cba83d211ad74fe98518abe83bb35e47bcc226a46ed2ea377c1eea93b2cada4617048954677cfcacee03bada4782e326f307465762f5dd9531d98277c55413bba91784d66c32e43d3db5cbade08eedddda6f37c88066a7305e9c3da6db379add0fb2d5391175f2679bca6f3212ffc913ebb334880712b696ecf0b9bf2c553b4df1b1bf3c452cc49520d1b2c476ec25b7b7c296576d993ec2cf3aef31ed7f84598197f94cbabb52b79d5259df0be8a13fdb9e6593e458d1755c8189175bc43bf0ba456cd9e7faaf0a5937aaddc67d57921659050db91ae120b66be8bfe06534b28555854de00d2c9c9bddf48abc91570a93349108a5ddb7609955c9b32bc9e5ddfa3ef)))
(br 87
(br 199
(pk 8 28 0x4a2bb9117595dda5e7b4b211c1344fec290a85f7a0a87284572382398fc853956c737a0af862503f547bca8baeb63c84ea57eb8ba12df39043d7036b8f5a214f93af1eeabdbf103096ff595d4cfb3edca18eb0751fb06aa26bd1feca93dbe5fe73f1304e4babd218065fad007957c42bf5dbeed773788515ebaea9f1bd7624d6854febd6984ac6b451367a5352a8afcd1a625a2445acdbf2ec11e1c95656d9d1e0af87ed0965da2ed4f9149e09df466982f8d67b34f6ed44cc8e01baf5c477e75affaa57654de252cad57721a0847d64ba9b0477ed2ed0446865d2fd7fb2a11df37d3c47f142ba9ec7fabf562aabed35da1c7f85444cf97eb4290d9544dda47e837b3a886f9723cb955de93f965595cd7797bc9)
(pk 8 22 0x3c8e6498af11793ba565536aa9f0047a27d4d8f7d9c8a600b1eea84223b2dc29dba534c16ce56d4623d98d78734fa0a524b459a39b15bb7d2a2542322d9b169becbab6b2a9b3987c69a30a57a722f6545bb672e217355bf0620955dcaa05105cc0163c41bb9f6012d39a31dc761716a0c63c054682bb401214da19f536f1276e49e4c8c487d6eca85228fa5901473da5d17635f1168eda26f6494d9e32f61afab3e81b99d53e833b802f214be20bc18527db11f4ba7b656317d9cc3e20f69075914cfb1d98829515e7dc2824f6d792babc92a40e16dea9f66be8143de4b79d5952ff005e4e4ef8f1ccceb8c7852e67b2cfb7895cf668256e171bfb45e85cb))
(pk 9 29 0x10a9580e5d6bbafc9ec5f3119d4ec150fad9bf907e16d7f54c15e8cea764fd2bbb32d55f19b26ceb4195f3fa2b06ecebd74310947a191afc2bbe232bf37d6cdf2f49f6fd521abe253d3ca11fcff60836cb4a8252a62edef922e4f9bc074eeee1c0fafe948ab6b2a5db7977ae15c9067aeeff93ad0c852c252e8ff67a364b232f5dd57c80c5deb9bd961308af45610fcf51d7ad91a1da936232165997d656fc85e42af58f2ef9616b9762a68fc420dd6cb4a7ca6e9da0e1541f3524eec9575b2590d51ff05057504dc8f2c9422f57483eb6557e4ac28861c85099c90c9647a63b48c7a220fbd5e58eccf2ea967239871d5748c8523d0e951df4c3ea7889782578038e6148a6aca9dcaa47666cf2b325bc83d75f885d9cd98b295136464599c9b3f294debf11eb642929579d64c1f0e4f37a5785379088a5856d925ef8b4d1b3fc7225f26ad35500c8cbb9624d367257ad))))))
(br 165
(br 77
(br 115
(br 110
(pk 8 31 0xfb37d2cb9df6aaad83cd6c663029d6948222ede2b70272b700bae898e756ce456eafb9d6d70bfdcc3f2088b87d590cde53409c318feb738dc47edf4a599f2792d7a1560a26ab07917107ce9b9cbed135bde6fb81bd468f5945479ac2f273befc82654a21e700a641bf9106dc89eb9de2ff706d73d51ebcbbd17378e4ab97a9d6b22119756b80e8621c09943c3a622560291760a1f01d7a83196f9972955ee52c9690cab1329840e0ea9d56e532d5bc92e1e75ac9d6627b2089c3356f740cbcaac6a3d95567f9be94a263fd2e3730fc5e3b0f7970251ebf0bd14de417da079ece2d0965cbcabd4d6b707bdd8cde81117197543a7)
(br 166
(pk 8 21 0x83928c056b8768161a33c0ae55f32ed8bcd107905cf80ad70f164f788146cd6f2aaceefa56689388eb2235ba19b78df6298bcaa2a72af881adfe77a3f0bd4d2cb1f80967f299b9e73e636703a010a64e0536ddfae6bdb9e71863a294ef6feb3a98f2f10d09540a40ad5e9bc439210cbd1731bac1ebd67ed8173792a9d39dedb3931668d82e3866202b0115beb3af29048db7997ec6de7)
(pk 9 28 0x2a86e375e7243d1bdec85975653ed85f59d188aa7aa3112d3978df9f7a248041b814861dadecd47e51bd44c05602cf05cf681656b3b9f0043755e72f556a718e56b3e300f4a1552bbd632ff3d90fbc2f73fd86431f6721ed9b7f66f769245f33d137d81728670d64bbf5c31f91c3759f423d25b5dbc43ce4bb52af7ef54ad376588eb232008bd02aaafbabc86f7deb97ad1abca43f72ce2551e6b99415be37d9e0e0dc76e7565969b909691f598c628dbecc7d6bd237decb23b39addad136d29146dd57d876c7ab2cb63316be78274ab397c35794b478cf61a6aad8ef6a5a95672f16b29de465a946d21b2dd5f6b76359e59045fb2f0ce051ef6c40d52381fd39a3ce77befdc4b021ed144ecf44dda46b74a4010bc450bfad0b010ca19d5ed5f67fd9f63b3dc5260e59ef8f3de04eb3d80238614b1c2f53ab214a2ed96e0500afb75b3f5ceb47ecf0e1fbf794f579b6ef1924969aba8be942e658cb7b9)))
(br 125
(pk 9 25 0x4a9b67856bf609ca2dbeca5abd19145a8ab7b395f80ecf178955cc7f6ebf20066b2f404ca79cb2139d1a188c67490c7032e0cf9ab3ca998c848d1b7582e4fa0c96ae3d0bc6ea0217b6755e4b6fe394a5910285947a465785e4b95e6a072ad6912ac579a8d524b54cfb2c7a63ea7232f2b73ab2c8aab96467231148c45134b6cb7915e3ee7cc4ba01902636e6544672471dbb2c7fa3f5e9ad36ca229bb9f0045ef28f845142e616f0bec8dcf95da26b47d80b7fa266294c6ece3519c5ee7cc5e73c7dd9cae59defac2fe7c7067ea2f2b9257eca4a6b4d8f0b2b1c580e47e48bafb05ba5a43927390d92a02965ba325319c57baa784b2047b4567ca462531bd24c9d90e2d3d025a2bc5e59c65c916838bd025b92cb2492ecf1793e42b5b44ce57e73ebfb72ffacab0097e05b1b5db)
(br 123
(pk 9 29 0x3ac82b742f294388f3e12b13cdc0592b54611a5663bda0c6a511fc360ba0aea8b9741c73914baaba8787b5181047beec9b8441f2e36a2dd66cbb37a528117abe8b75564032888d7601a6dd5a8a81ee11ee457abf35a0e9b2a878da3fd5f3853e25322aa357d02a0270a6c5b91bb6dbaa2dc92e155e903db3abdb048449c09ee03458d66c5e83a95abf926246d16429dbab750c07bb5ec453c31c592ee7bc656e39785ace125daafc737a7580c0b9c2f089cd7556718eaa33af1c46ead0603b1d54e17daff9c60a3f73c25513bd8785e56c7a3fd1b0dd7a6fa219935233d83c97ab1c92b1d61d25e706e9f31d5eb72273a7f90437376db24d1b21606d089c73549e39256511099414467a11f2af98d026b7847ae72f276fe6a11b9dd083ee6dc4adbaef023c4497a977070cb6c077bb74d5d4866b9b11a7caf)
(br 119
(br 173
(pk 6 17 0x6f15bcf5dbb35227e58f2e2081f07437335248981f037da59630281ede7855c37fbf51249e0e8ae51a9beb2ab)
(pk 9 33 0x13685760798a32264f31b703c065fe7b0db5a8ce143e2ddd2792cd1bb551bda81f3637557b348aef0f7b57cdb0da8c546da37f0569581e0317de9ef561ee6703f2898905ded13fde925561bc1c9b1f4e16399e1710a499e8a4baff5d25cae00c3fc225ea8bebbca5bf976ddb283c7adb2ddec8237e89da9f36d1710d7c23ed9b8027b91f3e7bb1087ecf6db457794e626f3ddda62d189ab88c847a1579779ee936de0202e4ff73798a2653e383eda53e1603edc0a23653d9adde5f06e7b838dec75d2be0fabc42f7792e978ca2d472ef29bbbc9ec2dcf989e6be4e4b8bdef571611c58de977f0aa9cc5e7188d9485365a153bd8d96a93caf807c2a4de505e5c76e7bd99fd6cafe16a3c3c5dcbbbcb5869797a5a6a2f369547b5a2ea351e4fdb0c6bb7632e7b7407aa4f2aed83e0e6e83c0fca5ae100200f192f47995c20f3d994be2ff294b734528b49e33a06b73159f079aed93e6dfd99fee346479e7ec1e05729fe1fe92259283c1d8fcc7b46b27986a333c3dbc61be71833b58836ec6e7d7468ed989bc072517bad8ff79015d61c7ba3ef0bb8c9255a733d2af49ee11a99edba727bf))
(br 111
(br 166
(pk 8 25 0xe35f298fec15a39718e5e9ca24f3c2caa70f29c4b25528da63d761a517211c0c95859f7a25fe4f59d67cc48240f5edccf397d93c78994b7d103a00d3929cd47de159cd1c621cf11f783ccf148cfca4fd701d00aced1779fc369785283ee011f2ee7c63decf21a4e31e882ec34825346c9efb3107f3807529449513cbb2bed1fadc6deb3eccdeb3bf3dda0f61a314a35420771986de9d6656c4949e449f32996da4ff753b84028b725830ce7f4f126964ae883c67e8d9c4e2ffd72e9aee46bde40d6ff647f808c9cb5d9a83aec964f750ab742e51e62cdef539f703735b344022d654a13823ca70291fe7f58b6e892aef7dbb4d4d60fe712a8327bae3db)
(br 173
(pk 8 23 0x4fc0c6dd9c9d57924b41f9e4a00b35eccaeaa47f0b1ca27266e30c6260f1cf02805ca8db318047bafb81b134b23dd23948f9e24f98ecec37ec40ece15ef12c97fc4d67d37328742aca948f9e7db918e166553db6c34e182893d9f67c6c3408f2576b6fac6231c75238c411ecd2535bb59518e02e575e7b6d86ab91b3d867b59c2babfc2aed40d674ec0296baa5262a47ca4bb91753c4f5701c78478fd92fd65f19acfcacabc26b20353c14a7d91c14fdb3c58686396061e2eff7)
(br 180
(pk 8 22 0x7b33e9c459a42625346c956790cb81f2d802396a87fbc4aeff33f9c008be41a0bb58bd974b6834b31f4071124d19de4a9aaed4f8c723f8af2d6166bdfd603b6d616dfeabd06cd1b4e5a2eb7399334529450d713209d7d229889c858583edc650f75114f0b3b2fe402f79088a92ca9c8c55c454e67a7dc2779de02cb2cac6359b4aeb6978e1758ba0f20852cab2ad16dea26dfe4d911f2c872054651e47de1c927d62a392d4da0a70bf8d189a8f570935ab742dbaa49073466e1f14cf624d1a79d492bbcf226ca9fdb)
(pk 9 30 0x4fa262d5731db736806b9f20988bea3c6d9c3c7d1a71b4ebeb3c4f75b8a4a2e4454f88aa6f09137b01463d3b6d5c2fdfe2ce2f72cd44de127c052e9ecaec4574988d05070b8b39b640c047edcb8be4e267def4e523c0944c49b4f87880a41cf02f627f2980aa727678f79a2fadca2e733515e1116cfd615e9c0566a3e7d8a507255033dbc944c439fdd03fb689ed6729c0a6e8a827eb40a494f3b723ac5f9b51ea61fc5fd61480acf1e21ad380b1327c836d1ee8a178a4939766702ff653669a3ee07e7bc0c053b6dcc596dada7115acf75120e5496475276db95ebc2028e73d579b78ee744cd6624f905dacaf79d6e115c0529905de461e5b95dcfa52a3ddeeb4f6323f29b0141b1dd68fa0655e6b1fe9deec47a283c9b1505c3ef34f6a22f05dce63eb31eaf5d9d7031ec95bae539f47d1faaf73b349344d68e77f639ab350305cb40a2278ecd078056b73ec2ddea3ca24e2dadfc68208d14aeeb94e4cd81aaf0abac83d13d89cda68a7c4563106276e3dadda2e713bad891))))
(br 105
(br 161
(pk 6 15 0x67301728b205143392990a9b69e458dd94a26242e04579c854d5d60b911b6c4b5050dc67bf12a4857bdcc7b7de3780725237a08a7bde94beca6ed679ca0a0b92f9)
(pk 9 29 0xb69bc02df9769caf4fb6148b5aca7cf1208afe1204e7440bf5aac33c0cfe35e5b397a19f6c82d13581b8b408545fb3e19db6862fd753cdb13e9e26203577bcbd3fa52cedf31c665219a913bc44b7724a25b3e57967d560da0a5ee5c8e22905da899bddec6cf75928af11406ba9c854dbc8f4cf8641bb6c055595d7a94bad749ed11eafcebde2208f36c4517f676f29d5d9e6744d8c9444517f10dd4647aeb6ed2bc3c6f29c2e8fcb776ad21a8fb3dde4127c49852c4ef83289166b3147d14cad595645b5a765bf6916cf8a25b7e28e68bded6336c91c9dc6c1b44cc4ae9485fdd07b042b1905d3c22f7f9476e396addbe4547cedbf63216735cfa1d136a345db7ec755b1917c210ccd81a74ed827f352d1d69c3621c14645385f6c8253a76ae63c16ccaafd0563906f11fc3a6dd5bbc9d9e8171972a1486f16a3c82ab6db35de5bdfca524b70c6dd057251637793eca3d2bcbf25d45025fef90b351af79a29f2af72624b95e47dc4a25d2f7a06b380afb2f42eeb68afc12bbfea5ea4c55e3775225fe4715e1f12f5b175cf9))
(pk 9 25 0x6f9c24a0f4e9be9d4bd4ab3a29ec5f0798d59c31b15f3c967ecab13bd50b2cf59f2b8dc5787f28ae7bef07aeb94946567d869787b4afb01894017bb0d7d9ef9c1527c64f6862cf894c8571895c265c70f61f31ce1df5e209f58950a58c01392b9c2392fac9a2e743e828bd9e73bac7bbd01ce151e658da50897ba2d761b8f0cb450c5ba517c5fda651139d257abb83837189372c83f29e12f0cf597bd6c9ceb73a3614af107b28cdf9f617e57207a2c865eacf07005037b8bc372bfd67201d6427c953214a95b044dc5aec96ea23942f1539d720f59d13796f40debfce22d0dd7590caecf475cb1b0ec1f0c837af92e8b9dfd60dd269b7383c5c897321bb9e2c0df5dde87d675241b95c2e739cf56a625d7a37249c25e7595f1b8bd86adc1f7e2ba7cc73d5d2be5ee506fd6725332aad86bac8b9cad1743d077395f0b92ec77e7bafcf41bc3e5e95c5455debac897e4aca2bad2f62d0f9d75911638afee432f1c86e5225c6e5706eba151112b5dd47fa520288e5007eae4d77b90d29015032b7593a9e9e13287dcf5783b5ec3ef5de94b9dd682a1f384ba154f)))))))
(br 122
(br 115
(br 110
(pk 7 27 0x1880b55176882fcaeb0b33782a3c489a982a8665512cf892ab998f297932a1c6e2bcaa517f0ac335655a581d44c86e70265367145c86e2bd09540e17b2c6569d643ee4e615ef1969ad9092e373fa263fc6d3d0a2e485a9e18c6a80e9da1c3eca48275a1627a0f44c78b240ecf9062a214b10dfc73e892ce5e1928e1905696768f7954562d6bb61cf233eab37c8f786c70f)
(pk 9 25 0x658b23b1ca8191351352d37fbcd7c925260c1fc9946be539b760eef73a2e65af9fc633beb8a884f43dd5b9c3c31e8905562f779460e6bf5f696755e2492cfe5a973c6b86f0720fd6e7122ac1fdc46f75154e688ef2f23ffbeb048f755dc4355a712d571bdced679253b351ff7f5c56d5529ba8fc16405953a06844a6d14e5e1b19e859d79a52b626b090a481d382436ed1b5824516e5b18b52acfb66d9dc3760cc9a83c955fa7ac954644ac5aedd35c1f84ea20afce57241cc4e41e1520f9264a8abe41e594dbc27779dcb58f32a9a6efb790aa0a37d7ce655e48879e2f2becb61a3690a0a6593b932ea872efb640c4edb7db3ce5eccaed04d5206e59edb64eb992657f32ee93dce65ab03de50cabdb05f6bead4b7a759ac9735ef92c0f6f60d37cce9058c82f686b7f511fd0699464dd87631f496cf0af347fa73bd567677bca53ad92d95928cea767dc3b2ca2cf622bf7a3d04cbd437921643a14ecfe796fe0d289bf052f517329b47f320f26f923ea9d3c42aa289889f2a76a71f5246b7d8d64aaff78bcc5da66a595f410beb20f3ef242fcb10d25e788592a2b4e739ab2413371b5c94de252b7d6a764b5bf))
(br 123
(pk 8 20 0x75926879f9c8426f4577287dee1397a5b630965caf1a8567f1695e14895a0c9f60cecbbaa77b3c2b356f2a8bfbb02c8268da5b06d57bc26a4233e4542bc72b4869c7f15e2f43096fcdda0ca2a727c2b5f8c9c9ac1c3d0aaa82ae43cf29e1785484257ac641250cab887bc312f1e4bf45b776196f0aedbbb378564f46c57a6e8b97ad4f768904de570975d5824728b878fed1390aea91)
(br 121
(pk 8 23 0x1a8ae2555eb50e0982b4e5585b2ee78b555ee51ca8db75825d96ef85eaa64c9c92bb445f7a098e7740daeb7ccf2590cc5bc5b946a57320917c6ccac9530367aab4e857bd56cf20cb5572f7245ea7c79ba5a322dca22ee5eeab9b82f64abe0194c7a24cba2a7dddaac136a57eaa36c19d837ad5da365364de87845dc982cd42d9ad7ac63fb925aa55ef168a92635f2318de52430fff65a49b050f7639554b07825373d55910c95f5d3504d0e87cfe3d46caf)
(br 187
(pk 3 4 0x5daeb56521)
(br 119
(pk 7 24 0x35fc908960d8a0b365c7bdf35fdcf356572297f8c4951ca6f9fd0621497733de454ca3eee8bfbb5a29a4ccf7946dba3d27686b2175f7e484b6f44af7229eccf2746d370183caec1e5dbe4540c9f4153b32974a29201af4cab5a8d4b5eeef22f385d13e972a789fa702b94bae70f)
(br 109
(pk 9 23 0x27f2eff582615259a9272e0f27ab24ba139cc4c994ab761563c64d49e4e83d29ce8a67fb9df56636500d562752bdc1e27cbacb5f43e4f13f544af77a12eab27bd570bcbb21252186ef70047a0398091746d07df2e0d9d75f22614b013dbdd6767abb1ee42765dda4f44cbd81becf6eb092af28024bcb27287dee25cb6ef8c9a93b1c9675e1a1e2650daaf681a85941a1f27d52a87eb9959d6037b99e4aeb572add7ae0f7adbe9ae57fb174bc1ca55d6bc2d95f758951397b5efd68ad8955c6a1f49794649f35f06a81d679746e2e9ad9d10836ca7a2ba741b92a9894c6acef7590df696c9f656b94c4aaf8f10c7a5e923ec97325e19652b9f6e46e6a1786f5906c2f25779271b0781e07e3eacab094f2f44b57ce1068f4d756c6bf44d91dce3287ce58f7d95d091)
(pk 9 31 0x57097bada7b978184636151060e6bdd9c87b3685997f9ebd35eaf22694cdeb3371e50da5e00fc19442db375119390665c9c965fc1b3d5790627a710528a3d7949363351cefbf8668dceb01a369baaf25ebe41de86d724b942b0daeb0b33ef186d2f0f124c95849110ab9196eaec9f29a161edab1b3c932592b057a4fb7c8bc1412f5b7dfca7de7589fca4aef2bc838c1ca44130ace46400d24dbe6a1b45436c6ceb0592541457b3d08ef6abb334bf4193e53bb1928af21d135d7eef1a94506a639df0da4ac0fc97cabd5d0bb9a539375143eaf99b7f94d7c35be6ea165b528d7bc42d9a844a42c648446360aa4cfb77e315e1b05485ba42c65056fb1bbc57a799e4f88af58ca29da6e01b1c578782498d9a455f251279d3ae766d25d745ddd247a572857e38eb222abd21659eed9e1b4bbbe3af2af1216c6cf3b92e88b69127c57b7576df3b9261b08a10553c4f6e87b1)))))))
(br 112
(br 110
(pk 9 25 0xbf29945e87cf66f63351d83b1b4032163d75836eb123ba5539fc0363b5cfdc7b665729fb56f72b98c94bd0882cbd425febaa747560fe96926874ba04d40327c0e32f59d7d7c8fd2f36f5d6e4127d8d955595dd664ab564e582ca905bfdd594ef964de8127d6e570f0f6ecbb0dc8de5757321d6e0f5afdd8e9746c4fab8d7565baed2cc9f351be7643c6cfeabe04966725763bcbbcf3d4c71976873f8f44e4bb13de3663d5c3621a069c9719606dcd4c8c54fd61dc526f1dfbd0fb9c17353061d8de427ab1f477b703dccef39abbaa54635bbd6d616e75032082e41c7cc44e21fdb3afe89305061b09cc7aca3eac41b16305d83ee1fd8c8151caaaedc123e886a297315395dd64113e69ee9f36dfaab35bbd2c969fd82a3dd4732727c7d1cedd29822775a9d9af7639369740e32fcb)
(br 89
(br 115
(pk 7 19 0x91eeb7b8ef0bfd848521b436ac8255f5672f798a767f04d5f21944b40eadfae8b5cf68fb3488f44ddac1251b6abb9569cab02097785202bec940da47c4c89bdb9d4eeddb1283a2deb2f35ca2efc6301aad175652ce46eb30142c9713b621d3a04ef2f2d1551b2bab0424b67675b504db938f66bb102f6ef720bda216b4f72f73a6bc73bdcea596f)
(pk 9 25 0x9bf52dcb496d753b19fdba32c143759d4761b4bc5aae8d91813d4f640d196b19761b2bb5c42faf6c46ef25944f6d1179bce6a020a4deb58e32b763830cdc1ea4b46c9d1ea04acc1adc437310d06bb46d09743d56c3b09846c4a2a72b928527b44cd6d763119295cc50214a26c6cdc17bb456f5443ca0de5163ca988c8f5de832bb6d1879d487e446313db18260dedbb45f0c9dd07023f2abb77a0a2f753ae085e193f9365e09a0f59409086d17eecbb4de09698251eb96234199c2f75f22520fd43b2e9dde6dcbb60adc3cf21ba5b2f59ed075b5cea3e4b04bba9d13359171ecc6dc1e3b69fdcb7ca84e32b3a260f35bdc8bb2a05e9d5cb7148d78cc6631e26a149af5cbb8100b750035578bd4ec656cfe1b547284ac7f5d5017522e82b2fc882aee0c965740a6e3e8da6a5d6524d2d597))
(br 82
(pk 7 27 0x39b052e01a1d76fb279a9fdd68386e3d409ba9742cb218fe4a5a8398f91df187360a57593eb38be2f63bdd8fa8c60f736f30443ea6d1d6a9cd74ea53638f596afa1c432e7727ce6c1791d814ba9a939ccdec7ae078770f98c3b0792ce65d83)
(pk 9 27 0x36c1ea73dbbc0f73fe93ef224dfc6265766e9f45e9463ee35aabc876eb6dad3071c0ed2612f20f557edb81e24cf5764f8fac13fd7cbb3f8c92dfb0e6388c76bb57de4641e4b7ee321c1d5bbc977b4623f5375311e0b2c7860ec14f36e1d5679eb36cbd2b1c5312646eb6f02ddb89e0e9756ea7ed2b29f7bf50a624a70036d8762526b78988f2b18e39df47bac5e2fbf49c1df55b6eb138eb6fa7a75990f46e59f68d581e9d04d1bc34987ac6e6f739f1c423b11877e40ed55275f007c3bfa5d8ca76afbf61ddc2143bc93a87cd50246c3dfa4f13c9264e9b8972d06b3c1cb4648c317b8d71313bca4dd6dd76db8be232d33835b4fcb8db0ea2605c1fbc94f54ba311d8c7ac5f94aa9b8eec7d64f3bd071b31b299d3ad560a63b3955f6756513f5e389efb7849361a8dfb8cbd41b9d827fae5db1e49bacf965d171565d052b6ef63ceeab37b04863246d261e55926ef41d594e9eee6189441b3dbec9dca6f52b4390d8f30507db77907ea6a03d960d2caafe2ae0e84ee075dbd7fa2ce2749f2b0d564caba6f2187d757307bcadd7))))
(br 97
(br 115
(br 154
(pk 7 23 0x19ac5da0122d542eaeb139ada37ecf218f57ac945adc1ec6632ff7bbb5d7ae55413df1e6baf1135b222ff6bbaefd16051889dcec7358dadd5bbb482c6d7ab2dabf439c83dd68b6e94dd5bcc93922eadd52436b75927343b043d5aeb5f)
(br 37
(pk 8 22 0xd7dd0a8f5821f5375eef9badfbc44ecb34ed8342fef65c88e742a433902cb13256578e49ce5e8f65b0dd927343e8c45eaaaf10caa4f9db3c92df3960d0166d22c1f92e4ecd102cbd820169e211df295d7c4ea09c9ba5ea746d6089d728686daa22b26af5a16c5844b46d975504c3902d55afbe5ea79be2a5fa761541dafba16c59246d6b8c8264f55538885f83704dfc60b655274839caaf7c7a51f7a256ba78c14fc619872aa313dbe1b6a9551ee8e57a536f2a9f7ceabd3727583489db5d6f7539bc3d5eaa8dac7539791830c86e01fafaac3d46c9f22d4ddbaf2838548d9b7555f27390162dc1a4dc16c46c6e6d374b50d25c374300b0fbbe431e9ca48a6aaa72f892ddacf5)
(br 109
(pk 6 20 0x1bf6d2be9e5b5547b18f75659d09647004054a6f11ef1e41d5f3239ef50c3dd5d64432f1e9564a4bd09291e908dc09d73d82c9168c4a8b3dbddaf9257cd7aa3d229ed0339533eac88f5)
(br 64
(pk 9 31 0x241f4364b0ac48e02d1b438f52f7ac656c56d56f75560d1b4ab373ad4eb76b9bc25ee83456d6d89884adced8c88adb91553d575f118dc27adcd7fb67bad8f2362a76311b7efe3538bc0d8900aa64eab29db1e87291c6e7b40c132aef909fc863d236e8245f7a22e2fb1c6d3dd593b55b19193cbd55dd210dd5b2f5bea068fe4dcfe42d9fea91046aef4bd2f0bdc85f4e39111ad8e40b044e58e308b5dbece0944dee03d377d84917ba2b3d6e4b33dc85f4e55d7cd702c1b6ce56dbc38694bd2fad036d573d9d7acd75a8f0793bdd18b75373adcef9d78c22e74f37f3c0777529670897b9d37059114dd4a9db5d9ec78345a2259f5ccf5669c638d7a0f29aac27a3c23ceccf8458cac896bbec0538647b6551fdca49b79209d63b607ec955aa8c49422867259c9d3b2f0f55b13aeb3955dd248864a495504b936956df07)
(pk 8 26 0x2fc4e9481f84162139069051405937b76303f03a95af560b8e49ba2eeb0289d21233fb9d59f5382e22f03667c17ab6422b7ce667ddab767b183dae59d7b39ece6fa3db26e6f97904e182fb69fd835ba46372acf66f5397cdf2783d076ef50bd2464abaf9558e9d9392ab2c16f9bc0539c5f56bf44c64d6e416b97f92c756c226bf9b9c33fb743c55d9f20c5956667dba4353b4bca4535ea59a26eb053a4155eaa33515fcf711c048d8bcda5584f51d48f589649c82626b7bdfb3c7b55eb97e2fc9c4a1a17aad9a965e94dbece45b04c9d77555216fa49ce8f77adb60a035be4907b91562f2737b25eeaad7752fad)))))
(br 143
(br 101
(pk 6 22 0x13691f373aa79cb24130268479555b786df6382a5abb6d418df41af417aa5d7872c9573cb395ce54f764e8bb8f45ab24335)
(br 119
(pk 6 14 0x1eeb6a2d19ec2381bb37ea95bbf2e89cd4ae453de69161d099a9ac964ea2c95020eaee6c4b478d49bbbc67db453773bdd4eaf9ec1b00d169e2e93e56c9f07)
(br 111
(pk 8 24 0x27c629e134ed6b6c23c2307c0fcd44f0b801a3da5844fb7f1fd1982462d973684bb6c1c5fd3e789685b4f2116b049745d36ba1f5070598064f33eeebecf276168fb2a6784ec616cfbbf358b693d394c6b455d82489aeb48d6fd6ce5ba6cd645dd09d9efb7220dce9ae5c970192e2a3dfdb0b0ac1357c9635cf09d747f4f04ad3dae6a13bda9c8a2247d442db135e6c5e09a71fe573d91774830ab744b9db9cd18bad9e4f2b646bc718969711712915a0c886b232e6bad3055c0b3cf25e8cf90b6976708a5c7d229cede92f847801a67b5e6d2024d8eb9bc62d29012b83a898885c953da1658c4f9a41e7a36114fa5136626a4fbf1115b074bceb6f97e4e89b057456dc9ac1231279c9fc46fd292a00684f6715b257b12ab906638e8f)
(pk 8 30 0x4eba8753b2273c38e1a3108f5d5821b978572298b3d18bece151064a8cc42a655f2f4660e41ace114eafdd66c130fb62440567bac3122c6eb467bdf26c13234dd0d39c9b4aba2ea58eaba2ec1c15a31906d956094f5f4df748d85ea759c054f254bd4643228527b09fceacf9199273ddfc41e47bb01f936a7015567b4f13ccc58b71160dd486abf767bb5ba2775b9d5f07716099b3d967bb1c3819676a059975da04784757c646a3367176b2bb4f8c8f0e8b72215ad7))))
(br 101
(pk 9 32 0xed43568b49d8dee2d02b1c41add73fb05071fd2fbe724b9fc8d5168b66c4f226f2bb7d1757a132755955a2cbd45ddb1e431e8755313deafc136f93645c55f1b22eb6ab04eb073f89dbb2f5c8ae451613b5d8c9425da57ab103bd4b209826acebe137d2f6be029d53f5912a2f27c84193f9f5444a2431eaac9e8b7987caa048258805413f886e7d5229afdae73d93c5b5f08a6c9ddf3931ef6dac790d16ab5d81666e41af58225826c143e975eb9d75767f3920c9e45be4ea2cdeac8f4544dcea03211e0bb7cdf5a57aa9d89b2daa7f4ee364ddc93a4363d17ba0a6f6b700fd3905ee5727c9662cc131ecbb7abb00b7f548b9c93a8b7563cde3d21c08ab2ebab1aec4a6f71e4f5f80ac943fe537396a144c58f0164fa525a0da6f7a9d8471d590aa596eb7d82099fd5f5d92d162fb3d56c973)
(br 164
(pk 9 26 0x16d68bb59508a2eb71cf515f5c62de6bd7d4efbf71c36163d84e571d80a1bba88ba20b845bdf67268bc255c0fdc5fe7b40d0fa2f5d4e55817aff5d9c3ad5fc91baae81147672e8cb5dd486e32ce41fbadd8c96c176b7c46c463765a7b21f9b2eabe7302236ba073cc7cf95218caeda2b69c82e533780a5d2d35bb54e2724887bd3782e62f2bb45347dd37679a9794e3ac9cb3eb9ef7c2a5bb54085b58fafa28f3a73a8aa75baaf3591167238cb391359dd6ed18e373bdc64c2af3f65dbb26e8146d69d653fbb1a32da28eb98e7d52043d25eec6f465313adcb43d327166385931c1d0663d7557922de44e63d753db42fabc90526213bdc23add9eed08b118b96498f5dce81fd8f5564a62c62b46a2aeed9e9b1e9aca4ae32de6495c7a8c9ba9d6ec6f628a6d4eb763d173)
(br 121
(pk 7 19 0xd6df168dafcbdfb15f44d14f88d29cf11a53da5f86f9a11105193ec4819b9d592b49bb93b4c8ca948e2402412bd533d8f459d7ed9aac9bd92325755eb846a22362aa289166b44af8cf627)
(br 171
(pk 9 29 0xf09676a49004fec1258220363c7b8c8a1243423e45f5db052e63d5ba8c00b7d33e0e2498bb62c2263dd72a8b98f46d9f362321a838529b17c82129e10f2a84971e93c45cf2d662455c25e0557a376993ad7c22751ea537e5e66904c4cd208bed163b6adc1d21a116b76d5862ae40faeb89497b90cd12090e99bceaed13624b69e490146b3ecabc2e718e8a9c12a74db593e5b8fb00ebb457a66bec2973b449f6bea6c5e8231434492fc9e621d17d4fda4dc6247180b65373a6b451449f2298ab8ea9f9e0524dd8db5f6358d929e768a9dcd504fdfa6e1b908bd80bcf6989448bcf63d8c27c2f953b49f564372d31d7082517385e0e27e9c4b03a8698816c56f1b5c9f3607481ebc18d1bf5325b636bab81745c922cbf046aca703312d739764592b41e4a332b1164802e741d5f19458be9ed710cd88c9d178cb56f)
(pk 9 28 0x1563758a526dbd02df2d2595ba2c88c957cfbedaecf5382dc979326055f17aaf8b3fb7ce45ba3bf6b836c3e43eae7daaf9cbd83912fc4a466e3344e79cfba2b84a8f678905bfcf64a92d7aca98967b725232896f7e4f8245f67c57133e139e67ebd597124444da292d6e9b919556ec4fe63d3e6b91b3d169b21267c22ab43970bb55ae22490ffc9395a557da1f73aac24574515cbcab4e6f64902ab39491741d4de6cc94f9ae5f206166521fe72bd016871e9249796ccdd879bd2f408f2867f4dadc89898fab3792dba4f836bd9cab1b9e4364bd7c10cbd951b43706c893dae4b0b255a89be6bf956c4f39797da6e4dc09041b0df0fc1183571bf2e5ea7a1a3cc1fa995325db75bf9212df9419bc2b208ccbb7c414f750a94574435a81d22a16d6e51f06f24b15d757f5455cb88a62648756e958f12ab741df93c479522d4416c2f1aec5be12ab229ad16bf37d9d4ef33e437382b00f1646f88baf55f44ec18ec62ba6fab6209ad13b3e03f2acda1a116a315e3920908f84fb62cc050beac02f3f908803d773a890679434de6227a5cf94e3)))))))
(br 102
(br 121
(pk 9 26 0x633fa3e4a4e986a0454c6e410de71a2912de26dd305263923eb60170e119d9029219530876e4e9aa768727d3653ea3cb5d0fbcef4a60349d90c95d6c1d43422aaef4b02e3394caebc49f57cbdf261b8225c9557790e8688664972da0c423c03fd42ad7223c83cf77803f02ae22f96f0dbe65d5813033737cc96f5f31f9245a5957e43ceab70445beea229fe044eb935204ce27cff13a8b9b1ad17ba23aa5bc1f1defe9beb6a3c4613114459eaa83ea3e0c9b21c3836d9c672f5caaa58730e554b4988fc89d32778965321bd556c9554dd405da32b4c78a6b50f96e5a8c4445831150707c9304c0e0dc44462f430ce65e527dc0d8eeef35f54e6b023d93ee4582fa2899881b575b80db45df1b0115dee0f0a974ee0ea47bbd6e89889136b30d678472e95d89bfc86e36f124171021d53c58264b2d3bd7464b7dbf68b7eacb6088bc83d5f6491854f7031028657111b4f6af8ca6ecbab13a24fa95d92abd7c7)
(br 109
(pk 8 23 0x87d56cb1babe02d3643162ba2e73d54b333c0f982b7eb2d0a8892ee44f86e864180b01d19cff60be83fbdd6aa1f495396bafc1e22c1b055927c6bb7977f02eaf82939775fb5cabac956860a6afb8948c978b67afd8ed77be4956d775b3407253f8c9098e1e155b93eaa55fb82ae5a9deab156eb5bcbb275cfbbf21f65ace8ca0e41c3649af6a9958788efa28c0391855c97f47956bc48aabc1d51ed16bafc88bfef559c3086d5886cbbbceda3d28a3d2abe31d7168994d56cb31e3cedcf01c63311934afb834392e8a7385c4aae39f712b9d56b4e712f5a1f564652496c171dd14af8e6318a5396c7b1cc6e472ae5efd8c911757e29a57d95c92cf6b2f)
(br 123
(pk 8 27 0x8b345f662411176b3d0fb62321ad6304e7f75b671197ad7bc1d1182307b6afb74a737e4a5c6f039a8cbf8175b9bd68550fa47b3d064543baa1652da3191141c9582a229f3d88a73bfa1c4a8d0c832dd0dd71845a137967972f6be32eac15a15169c30fb54230683a6e430771cc95545af5d4aec705ddeab3b53e1e33423a2fe6211bf7865b85cdecf16bbd180b750aa1dc8558347e4f8facf656bd1eb25fc868cba926870a81ed66caa5f)
(br 119
(pk 7 20 0x1d57f2e6725b047a4a1b99e5d25e76850656568455bce73b1fd8d44302623d12b7da0e1f12e674e8ab42fe1fd0a486a33e7d513e0eadd7e1fdbe0ba16cf739ad4e454ab1cc45bdf92eed6f73b3cf743470c945f5a3790b0152b0b62c0566b7e9c1b5581dbf3381b870ff7abf2d8346175ef5c1fead5925cce5d6da12758d54aca6e5d3f87957b59b)
(pk 9 29 0x2187ac12ead29f6c4fb575438552e116e76b4dc7adb810276dc88bd445cf11757319fab01d1286bac728b21bafbc45127b55795c4947dacb768b948f3167b3486fb872dbb72f5160c21f995df6da3e40c7ea71ac1deb6ecd3567df99c5716a073c45926cf6d93a574b99cb3f78d617124f583ee23f47fdeac6feb3aaaca76e0cf4e2a459bcaef76782689b042ac71d8c2ae2f6dd5290239ef2530649925ebe93e4a77c88db7f33bfdfa47cb88c2e94b1c93196311c08365fd7dbec12ffaa0e4de6c464fafda9031e206c3c46ba3fa50953e832fcce6263cd8957433f5cf03c5775c4b38306c1e440cedfcbadcb76da563b5c45c8bdd697e62ed784ee3bbb5ac468245036452552b1d3616a5e7352b9ed4c4a9ec4acb82e83bb54e6dc19a82b8eb730b45276c49b225f98b3dda4536d292f6736e6d68fed16f95c6d63addd71f5d5)))))
(br 92
(br 115
(br 166
(pk 8 26 0x1295b907db1feaf876a7078c5bd7a3bb9ff7359051a26f750edba9fb47775bdc3b009da0f72556dcea2f0f177f3ecd53b98ef27769bdc8e60f1774118f384f347bc074ec3a82a5117d66b7d80a3ae8a0e155364af4e7eddee539bc8ce47d7df69dbcf2e2dface66b37bb483ae0867f80e0ff181dc2ca62703b6d4ec9521a8fcd4a06886f6b192b34a219ce6ef31eaac82e35829be3866f0f06e6f9f4d55907867a75eb9dbe81e0fcdb14529aa7203e734608c843b3905c9cfa4160d02f7a13c7e29b9dcd02e94e754453ed5a2407d383c5ccaba2c045bd6839dede39a981e86876493c43152b23b0dcc9037541b8a9c90eb727b196eda9cf707a19bce68d17)
(br 96
(pk 8 29 0xe50e0c9fe62870cc082617111e81c11c919f52e06f458c77a30dd070ec0f424b394a5ae2f57d02eb3b13b467717c54461db1a761ea119d0aa598ac095380a276b9ca7697558799c0dba84abe3d75876154f20f9dc0b8542b1eadc8a246710b976311545a92f6e85b2b64f228fa09b119d2dc968dcb68fd2c80218bba9cdea61529ce70255e0d391176d5f1ddef9275979078705e8ad74084b0b1f56e82b9c43b38be8fd0e951032da0d25c630e4f15842d875cfb11f49e41a4560d47f192e4eb5df)
(pk 9 29 0x14ad560e20f55cd4e4612c8f0ac1b46d8daef77866adf258bc855f03664cd05c836246f9f7690504c7aaa4e41eb967b757fad026f72190e707d7ab3ac1e155312e870925ace2f72ab46ca6ef64ba826811e8553a46cdb04a373591d4660e9e0beb259fac13237b803c1d520fbcac97c6d06d6e6f40e58acc1c6e2d5b82617d19bd825364a364f2586eeba253863ddc9e5fe2554c7d3b249c35896251ff67b2ad0cfb2353916dcb753bbc256afa434f607e0bf6825de3d2df25ccd15597b9cc34ef7359f53b9c5e7b2f825046db2dde1ed12aacf85f51fdea7466dbbd0c0da10beb5ce2f21cef127776b51ce8b5694720b8835dc1b558c68f2cfa88eeaa728385744454320bda41739ec5f17f3e55f70ee97194ad0364957b6aa63c77c973d710908ff78361677ef1394d5961fa1f169b4e68d070f5ce86b383c737b10d38e75f0ec315b91735c91531857ecb3eb9c947e588dae7332816fbd)))
(br 118
(pk 7 22 0x6d9bc2a75b55ecb8dbbf079bd681f59168dcaa9fd6126a019149f3d9575cde8b567a82b022f3520d5053b68135af4ae7b55a2cde869ceeb8f25cf475d54215606806d3fb9d554b4bdc7a1f04c963d2eb992ee473758ff73b7c9d39326da2dd4761943)
(br 73
(pk 6 25 0x750afa8762fa6ee68cab8b1fedf1cc3c4f8288b4796a73ab7f6d3b210aa5c3757c5e8141dae729b)
(br 106
(pk 8 25 0x6b98efc8a6f4598d3c9f0b7ed63bf6ba2f6ddfb67b01dceabd56cd2bbadae12c66f4da7403a126e944e0a97e276fa30f17bbeaaeb55e5e93ad1b62ef7d55650ed119380a300d020ac58f5d45f2e147bd36e4e7d8c51150955abe8116d5751270e27119156eab4d9fcbd03edf0f732f57e4512b4d81e1b73854edd12f65c13b66da5e2d8096fd622a2f192ebd6fcb18ddbb68b73e406c8f289691537379289d2e3b)
(pk 9 30 0x1fc45d7e3fe3117db36d2f797abf1fc0ea23fa7cc45f947dc842a5d00c8a4ab4df312f647878df7f43cb81e5fb9a761493c2a49938229df246ff75a17460ac58e6db0798a2d8d2e64139896b9dcd7edb4b8ad076b9ca05367693d29889dce538945dbe1490506c5a837f28988bbde7b03c522fbd168fb3b12effd62307d2b0b76f440dba98a5d3b2783c545d0565c5617bde6b7f07853ae4b996b38bd6a112adcfe274b6078aa4c0f8380fef724bb7f9290d07e325c25531accb0f2728ad630cb92792e6c07ad8117e5b4e5fb45824531464bc1c6b0ba05cfee35c07f70a9ee8cf6722765b9803e9d92614976fc8b9cc5d0f1183ef49d9a34e735e9750fcd9d62a46e04eb2d929c6d741c9e720b22ddf7b66b6592e8ceb1e2c3f17589452cce685924c5b2930fdbe974a66cbf9da5b1d57a5773f76ba050739257545a3b)))))
(br 109
(pk 8 26 0x7b53779cfdeea4f35de8e66484bac7d59d626779ad1739cfe373ec9722071fea845abc934414b451b65854b496425d27a1f358bef7ab39e0a44b562fad7570f4e74ba5431dc95ae720135ce65d0a96a263d3973bed9eaaea434a645c739c7763d1756abc9e89825adf60db449f17d08ab9cafc863fa5bcf15f5dda87fdc39abd60ccff6bac8b564a89a80aab2397ae664d641db1ebecb3ac541e559932556ae4bbafa9c9750fb5129c901d435572ecd396b92849e48abbcaa9eea6681cdf3587c6aae3af0d003ab8344c70da27f5f9c9a837df75238ceb0550c459713e26339fc45cba48efee725eb501cf7323dd4d6862ee87d9e20eb28b8e2369d659692c9e4a4bf5becae7f3922e3245d44aeb6472b90de67d13278cab25d398ef4ad6bf272f)
(br 111
(pk 8 33 0x5ddb63a5d07eae764760275156f9ee9f0155a029266b01cf6f75327cbb3714e929755e9d85283926256adb1af4ebaf9d69b929acc58d2e7b7385488b6042eed8552ca7214ddced77b92dd5075eb19ed02df2ee482a22f76305995b217532117506f2e8b9020158e9652ce9c3c64a10a895af49f29c3645f2c9787d0620fb349526816588b87e08d15a538781fbecb759920f110ab050a1f41d2b0ba2ddf43ecbdb24c1e4ddd6458d7a65f51d791e5c3ec6c0f45ceb751295c3d8d2ebdcf323e8bf825635db22f5b2cbaea92022488c7e4b41a051335bdcc68b81658e0f0ab93aa7860a4bdc851f3132c92792d2da526b55e13b05ae0d909ac5f22ec7ea750f5e81f2e09f5d4947d2ebd07ef99c0dcaec13bb5c67dce4ba154dd9e87d06270cb7dd529c773)
(pk 9 33 0x1ee0f03dec9b8ab3c1325813c90bf1639df33dae4af77732f9c531b83b257bb3d2da0edf458545e64cbeb31d0d6309c3b6363b9dbe8b03d0d0a82a9b81eef9266876672f4a63385e3bea6598ea7d60ec858deec04a6c8ee73b89396a091113a6aaf86ecb970a9c92e1f03b6a9b80b78592ef3100cf61977739adee229e05e4f964f431a968be724309635d25e0c01b9b91759cbc281678fac9cb04b503d3a07c580e098f57a770162f8865c961b8cb7cbafe167bdeac152b21b450c1e56c86a1f4dd829d9263d811f50ec61daac0f3275150cb92060cabc2604dea597b8e7bc581f051aab81e8d8f464ae437bbad8fafb3904d0fa0c969b854ce2d11df31d7c40ef8dcc75d1abaa0d0f9fc961b9758dbf92e6075a99922e392b531d755f27d1fa0d821521bbcd67f7bb24377549)))))))))
(br 125
(br 115
(br 123
(pk 7 26 0x8b08d58859328b2790b75e7ce40a1669759093dbfdd4bfc2ab7bf16b516d39177a2d511d6b54ee439323d46d820d854460c511054b857ce5175b4917539145ac28e78b2354e72b50cd22ac81e753bcc72241b429f6631b421bb4cb9cb1a14c51b4b21214a8f0dc8681c1221239e9a51757c43ba79f5439a93d072bcdd17dd61322c6aacf584f9)
(pk 9 28 0x3c3114eedd21a2bddaf3a76f98a35b6b763123916f856c8e09b74075f9dccbb681391a48b7c371cedb286c2bd7fce5312392dcf0890b8739da8a7853390eca6acd29b015fb1d8d92b3a1544db8b05fa76f1a4488d40eac1720a8312ed08a289719955685459ddba0fcbce76f1be869d04e7944126710624d2f8a0596ad6eb4117a5689abcbd73b52048633aaf0262d68266b373490ca26287632bd044334b922e6f29abe21b9ab21bb2a0fd5e40951fa4eef269f89e40ab3b6cea73e63b90bcd4cea5347c955611d2c826b3afc8babe8393b371d55f37e959c23bcce5ed0f82397fce3396abea73b97fb681acef31b97e739e0908f9415d4678beb02d5bb7cc6157e4feacf41f58e5074e2279baf920ebfab003e19d6d2a67333c7bab77157e62d7a10ec57e51eb398f74e33b9cb77472f28b113caac970edd17f28a2ea75ab411cff75799))
(br 143
(br 112
(pk 7 33 0x732f018af950735218b5ca1f1deb217cdd8e21ea692b3d58da7d663bae1ceb4e113b9cb0fd91c227239d3289bc7d63c3a3218129c3645cf3620193a1b848f676980b091cb636af90c7a4a43d4b8cf8458c0e40b99f1c81f1190cdd0a3987278e4267590cf603eafb1a0c5f3624d80b50bc8c86a62ddd3af49a7d4d353c1c6ed3baeaf2c9f)
(br 114
(pk 9 29 0x668892cbf5d34d0f58361c32209b9d67a9cd62fca4994f7a75ef8c504d2635d5ea5909dec0fc272f33444d6cf2545e4b6eb1a37a6772097bbe49ab8a757ca8de5f8955812ebca4e8392665179137d04ee063d79adfee74d7368d8f582df20af444cb2a69d3fc4322932852431665ea19ba645c13127737b3cbabd196ff7493465e95c2b84e693baca3c42eb6993bb4192764bb9d7cd6ccd41a669fe8999bbfc9d93b23e6c2bbbb2f2a1bcffc68b0266d9e5764a2dbffeda83d88e525589268b1077fb2edc01f992540168852415388e68272b9968bdb3c7b2f3e2093db3df6bd1788e524dba82e93757a5dcb648a7220917a9f2a1345a5e6415f8c7ac859264e9bc2f3b575e64991657e171a7d61b0be2c33961117d59931564112cd24d0a8dd529948d0cfb11e54f97a06dd4ca2d924667)
(br 119
(pk 3 2 0x5da765a3)
(br 97
(pk 7 25 0x34d1e44a68b4d969ac49083683aceafb4c6ff33ada4a614bc2a704dba6d78641dec178ada1c70df179ace369a68c4a9d160953ace7b5a45ba236aeb571a6ae9b5d18e786fbdea75ace5d755fd59d53e4b1299)
(pk 9 36 0x1bfa40366a95a0eacaf5d64b4b86e4a629b8ff216152143b4c6d127b144c52cd8d40582b7251cc9d5a17c7c5a532890fece4df6f5659abf2034f8b9427db53ed0b0afa4da466923eb223358ca2ab4394da69721a360bad743ed0fb4de142443675d38d5d6d33947e8d98a5c96c16f836bf25cf2766bd412bf459747ad2fb7858214a0c94c451ea68fda506c2d828b67f590ceb690d8b5c91e5853b2c0a61c9d65c1daa3e4afb25905be42658ab066cacd580b4dd0662d340688bae8cb6922e4b5d4032332027ab53babe3d5fa5c45fadbe4341adcc582212321a0d075ba492ce4265e90fa60eb3b2095c94d4494cde4ecfa8c6f159ec5e0da05cc84861defc856884550710f9666df83ac68d289de6c47be4b3919dd137a6ea6711a7cd32891914536ff5e9ca4790d44decd35faff15f3c3df59448abf6385c5d59cdff6c665e545e24d388d3e538a4c4946ea7c672d51ecf41d36bf0a9cb4de60d8bcf6a77385)))))
(br 164
(br 169
(pk 6 17 0x1bfcaeeb699cab2206811ec05944db4cf7f6c68d22248ce8c2ac52afbace5a6d580a3f771dc263bb9b25964fc46aecab19d6ee9ba34af)
(br 210
(pk 9 30 0x26cea4dd5f922c653773be68139d42bd19428f4952ff7dadaf082e723df5f90ca9b44a56848c83455715ca7579d72a2e978b72aef4a2d51f8da833c95e5b96758afc64df39d6ab78502c2cd5135b4a24521237521aaf17b1b9d95ca4fc86aac3579a357b0a151adba0c9d8dce424dad259df24fb0c6e652ae79eb3af2cf2f66509937ce91792e76544aa35ee90ab3baeb9c1bf591adfc9688dca058c5eca90b4ef8ee6557234dda457865cba8bdcee6792e98ae1836099ad1ac7a6eb7657575919d63ab1e9fb564ae1ada6247564391db939e5cb9d254f23bd5e915cbd24736332c42a3539f88581fb10b97d6799b32dd6370d7961b3ade64327e8ce75614d5c83917eb368a6abbd0299fb1aac0175e92058d033da2c2906c653763d96c2d7a00a16af3acabc1d31f9d223f88e18e6ce5bfd903e655e85dc3d967c6ab1efccf3eb39ab8364369ca7931e5f38ee39b298d0ab94ce779c4e2bd56149791)
(pk 9 30 0x116ea0db48445f9608a36f0f647c327e5fe4ab45d40140c5ee47957786f47b6cc70c1b0f140de1ace5d35b453f654f2a66f27f9ef317bb85d678abbab242f539b16fe71ee5e689989151ab6a0c4ec659c022ff40ce66fca9dc6f571955b1f96f7883d9119c953b8276f1647f36755327ecb15d6e8fcaf399dd198caf9e3d98d19888dbcb74a80253c043ddbde91f881693dcfde13b9bd037565a3f57f2a451aa992a00d5e13f756f45a3c932cc7d64fd6e7b15ec055fc88457806532e924d67764bc95cbfec4659c45131394dd5a45ecffb6555643ca0bcd5dac65d9f8624580a3f46bb5926b9663cf08a2b2af58f3b9e7d7ce234b3bdbc2e7d88f602b6b2a6b769159e62794fcdf8d5c9fa06a61100867cc7bab13a6e119daae9b399fb1ec057a4fe34533cabb7cd5b3b70af099a5ecd35f00469325a4a9bd7a43c0827562ae6fcc57fb7713f47d45d2f27fce29)))
(br 178
(br 110
(pk 8 24 0x157a7e0da2c45d32898b3449f912514fc51ca8da42cc4cbe5be8b1061519a697be4669d37386eb3e42d67408da6f06d4f7a34890ab350685355ebc92c0e4dcdcf2ca6f06dec87da4070f11de9cde0db9cc87757eb2050c321211d069b759286735024b95e42cd48669df15f2d598b28d34f4548ee73780dfda6c4944c40155bad0875f99b3aded024f4dcee4115fe64b9d67284574fd190cd2d15e84f95386e4fd8356214b84f39e556c1787e626de47d3242d295ea0486c115e9d0d3625ade0ace867630595322b348a92e81230ada97ab760891d0242217a7179637f2bc334c4a82bf37e94fc86b3eab1a50f386ea778442e4e665f215ea739785670ade72c4fd4e85f1274e6f2071a649e939bcbb857b52f)
(pk 8 25 0x3767e8dbecd4dda639b1419c8c9a2fb05ff2eaeeb4a15e5dce1249e698b07c84be43ddb80ed4c4de5141e58ae7d3124dd695d6cde966ea727332d45bec16eafd073627edd40b2a65292091b249fabbb9f66ee4a185f81daa12cf8e695296bd3b75b0484825fe5b2a6f6fa0ca2cba4b3a42e922ddc2b4190b6680e434b056698df948bc92125a7615d2bd0370a45b530526ea7da1b746a8c4f165df22cc1d2ca46ea4379b7fc85742ca596dd4eafd3c6551982f25b8eae70518ce80e6b2787d9b0fad52936b72893a815c341a5d0b26a8d39dd1cc848ff526f2df6007acd2ae754fd8263e1b78d9bb9371f1bd8af132fc39d9a67584f53bc1cdd3cf5a59d67394af))
(br 177
(pk 0 0 0x0)
(br 106
(pk 0 0 0x0)
(br 73
(pk 7 26 0x1bd02c953926cd4b968be64eeb9c2fd5e4f65463353d748b493912c94cbbf6416692a1caf109129dec5e53aada6725d04d075e93ebf6485516dd27b3c5f9615e62e7cba876555e2f678be7324b24676f93e8b9b11b3c46baf317bb85e47e43e2a76e27469880acd21a4ab29ed8f1294c6fcd65d597eabcf64ab2b1ff6cf2ad146bf25597e9)
(br 99
(pk 7 27 0xb72cba8992c2acaabdd47b6592aeafb63d946b570af93ce08e4449b006f6cd3cc384f564a03e0396f94627eaf2e9c9979c952adbd7ecf75117959e42d0292d644fe279c197002d5e469c2bf96923df305cc3bd59bdce13add134a836690d4f13f7467)
(pk 9 36 0x3c849d5e14957aba76e7c928dd4e6df1128b292a46905f6f6699ec2f0bd0e441d523acf9034a94d0884025741ce7150a45a2d3da4c5f390041b0750ee62337989ed0f94772ba6c4ba6ba1131216e6f7ca3c8fa81d8b32a2c1b46d8215a5940c2a9fb35be6f113b91b4ca212647ed3c0088a6e7223429b0aa2c96877516ab8bd24513a8a4f7e4487225368393d3f0ab25e45f963ec09dd56412b9170ddf141c7f8cb230ad3439749b3d27c1b19c2b1020d910af5bb91f42b19d7e8c22963909abe01f126848ca68dafc2bea19c245e3fd0ecb04cadc5846f59e23df0a8fb23220d92d5f6793eea5d2dca6511491199556aeea9b17afcefe4257c93795bf9226d96b593ba0b5cc8732fd9cb0fc0db991157a1f2a7a0e4585fca730df4c3da09cd745b9616b7a0e4f45f51c888af2989cb55c72002e645245751e83f9121beaf097c51683856490a88d3d36f2d317d2bcfc53129ec4bb894f6f245139ddce2faf88529fc6b247da363c012080acd69df8622505792d37b7c8a8d24a7ecb4294cbc571772969153f14fc9e50f1665424ffa8ea8efc4b3945797992ea14bce5d5e96b)))))))))
(br 120
(br 195
(br 122
(pk 9 24 0xe5055fb5c3735d5d4e3fdf8d6facd526f89e6296534913cd7e5e2109826f44aaec727c6922ef79fb843d2caf3d720cdfe437a369ee431f8ae292bf825ee51084c2ae7c9b65a82658129c7f116477942d721582bd06c4436bca6e94b5c41bd2b859826042b94f2654203084ff32cdd7412a933235423eb045d9d9de4449a593fa7eb02b950a8360bc8460abdd2425d8289586d21f233f0145c45bd1ae882675a585506c120cca9d0266bc92acf41f1f5827b25539a82e6215a072b4b920de4d53f2faa0da1cc15fcc4bf0d93e43577c1b8bdbc2d6a2e98f95da04ee2ef298fb914f66be38bc42de0fb953e37b2ab9e47d0aa18d5774f9215f6da05cbf9ef7a417394ef633a5e81629f5a763ddc908910b3d03be205c90b2e0865beef31252160d51fce61c424acacd5528a14de327d3dd54bc216fe5a657239d221687c8275c991f45e6fe92a857ca1e16c2ff75a1cde09bdc04ee6bbd97e5e2bef373ee81108db4e02f4ea6217ce4164b5fd)
(br 87
(br 156
(pk 7 23 0xbf1dc4224cd13ab90df139b27bc139512bd826dc120509fb5a276adf6c6d89c4bf55495289757ec436d893b7b298915c9d86c4d7e7386a91c239cceebb250a48202af4f6ca878a26d1d7822bf12fd04b57c457f2d78afdec9c79d6cd7eb784a9528a1cdeede730d3d84cfc288e6dd88f21aeb5521f8be8fc49fdda4fc3ae73b7bcb76f3b4bcedbf26d6f1a28e699baff7)
(br 79
(pk 7 24 0x1222775ba2ce48443542fb3f6484988e1755602d7a7e5a733b89252fe8b64b3fdc12bd39b3c477b74a822128a77cd06d3ffb9573ccd6a66e492a41bb6eefc9f9efb65e7b9ccc801dca317fc4bf3f8959cff429b9b3cba2f256f15626c050a6f7c465929f9b76eae006e64321394680a32f89960d9243ec9b74294d3f37bd88a6f3ddcc3db9cfd92271ef3ca2fdc7)
(br 68
(pk 8 25 0x399d5e5cebf4391a5fe22fc36152202d3f2fd3f4a834625d1991fe4308f3abe12a35fc29d6018c91ad11adeec23875d8c8ff41b6cbae6fe31d69fcf3d4eae6834b97b76325e09f41a37c5057f2e89590daec3f3d845ccb45eafa6e7663a52151131dd70eb7254645e9b3dbe23fd5f6f1fcebe4652c3256c7faedc87f228701632f89c96aed3b2081662c9b179cc2487f710a5add8e9d8f5f60d8eb737adc117afe37afdeedb60a37380625627e8e76c3fc9)
(pk 9 34 0xaed72d3de5007926f25d190dd623853adc3889e532a31fe76445714d372bedbadb984592eaca974b15c8ffdd9456e6d2e237704d5506e4321119bf4ec23947f01abe11876b8fffa4b2d11b7f924babfd44565114d89c969da1d06e616c85b114dbe277de92b5cf2f6c95fdd88a4e92a26972f52d06eb1eeb506465775aab9c111bc88bb51b595924dbf95d746aca4f8da8dd6b3a1552b4fdcec11fe03b5c5ea33e43f54dc9643225a55bd3da2c45b5c8a6f5fbbd3f27daabeca62c15521b7c126f90c0f8bd9a4df29fc88fe08c39ad19f75b41ddb9844c97a1d5f728e6cb168523fd16af5ae3f6f445cc477e7ef7b6ccb552824701d82455507361fc83f7cabb17fa3c9006bf3dff554ab291b446949d5f7e2649cdd6aa46caba32a2c82955254de8343a762f42b982b76eb08c59bffa6f81c226d3f4c9fa8632fee4852b732d6dfc8a31565dbe7ec5fc4aac973bac8d7616c7f23654dbf4fdc95ea141))))
(br 102
(pk 9 26 0x5e1149d3217c3e949cf9209afb620376fac85813de2cdb9b864ce0dfbc17a14cbbd08726f2069f2a7bb58cdf7db27c576d89037f6c284c0a983ffbc0b34070d6db6e746b1de48813b61ada5758ca88a7e028026f2b99511c6f772e93f024a430d91aedbf29d8edb9b813ce4fbdd8e41ef463dfacc75d2f5c929ac87d0d7c00b4099d94248fefd1bcc5e19e9c435fcfe7e6a4378567396ff47e2f79abe7b04d972a8727c9582d7112d0aa6fa8428861b7568b929a6d826b20995c765bd0a825624812076c81ebee12b4fa9cdbc70546fdbca894255d941bb1c366dbb9026bbf4632b042b7a5eaf82fb3ac1654b64132178cf936d0b3773087dc7f7b93e6b4ac7f3bab8367bc0902b4434e10e54301dd46f0dad477b7bf916b497bf25f34b76396a197e0713e35dfa5462311fbed97a02794b4868343a14ddb6bf9bc9)
(br 97
(pk 9 25 0x19f02237f04e68cdbfbf51602fecf756bd535d3e0ddca2cc14e9bc46cf41c092908cda0dbe85939259d4e6a88f05cc7f23324b90914968b4b79208b0673756fa2645a26b76b3d16c93525978444e9086ea3c4b5d5f798bc114754658fb96748d743ff537f2582f892d36728b6b8cabef33d8bd0caa436b89c9536afa2cd4abd4469d60a6e325d395a27c2ff0b366a35e64a44fb89491a3d133908f381664e27c25d70d2b811d9bee57d71ed2adbe44511d3844cfa730fdec86e7398bc629523654de3155539bce67232467b5a81d9cf2aad7f73dc5e4361a4a974f611a781c7168aaa23f95fdf5ac137a097e1b0dcc7d1e66b9458857a8b37c6e72865ec18fec145f925c5eafb06854372592f160df7d78c2d895e724856fa0cb42b7960af51842deb9f58f2193a1bf5fd)
(br 82
(pk 8 27 0xf2758bd4e812b90a6f8e4f90442bac871d9a157c432fe1245c97f220dfdc89f47fd4eb7522627c7039296badaa4dcba554392794be3c7c4517583a4556c13678c8e67dcb1c07191ccc2dd557c17a15e94c654fd58f379d555cc21aaf3ae29a7cbd2d192fd6749faa1987cc7339d62dae6f1bb27dc113df9c27e272d101968277de6e7252b90b808a6d4e6bd01b77f70a497153d894b5727c4ba4540c2906ce42a64b3bd44adf3be78953ec73ac275ea9bd16c9db36c15b33e5295e97ae65e7b3cbfb7c1b27c8babe9ba04bac94ed4e6f43)
(pk 9 25 0x19a44cf6a33a1d8275efb1e8b14e9f95ca7cf6b75a3192d39daeebf23aaffbd4e5a899782284c054e5ac9623c174632502a725bea628dceafb78866453557992cce05ce7c9e59bf131e6a42f8aa99b7e43f2aa29552f3cebd71a9c81ca7117c4bfdceaf36f9c8bc2a87c4754cf8157cae9b975cc35eb8874e7375b9d825a950af88f7d5179ccae6f73b1ea77b1951ce9f3d3b254b55f1ae48bc53e7d52167b2a8e7d593ae2aebbafc8a6aa43609cc8e399a3251fd6f71ab5f3cf7e73adeea63af5a535f24aa5f9e6ab3aa56434089daf68904e40ee6abe5d7392ad70a8bcf64aeb7c5bf6ce76d8e6aadcf65fa9cc8cdbf3d92a0d80b07aca74e8661c1ab9abe4f3813ad047b79755bb04ab9a0190d4e326ffb3b24e7ae73b78815fe7af120badce7337bcfb87d751b8c96adf43b05d61fefde6ab6d6e8c3239a0637f3e6a6eaa39eafc4bf416db1d6e3953eb94ed77b29e8fbd18fa72f405468c917bf3cfad02411cfa9ed4c21bf679955fa5752ffd))))))
(br 205
(br 105
(br 102
(pk 8 25 0x39bdcc1c736f4974c1e74394dbfd8f254826fa8176b3dbd6e4f9754e6dbdc48df577a1eb48fa453689f18de8ce1560cb8abf8ef97a25c12276e6b4dc9bc3b7d94ba1506f0681b99c7b86daa1d4ec16527fa9af3dc49eecad37256358e09b72773f3df45670140e8af6e12de094a69095eae8efce351a7def497bc6bd5c92e27667015e4b71da2a731da2f880a9de5481655d5a2e4b7121ef390ef77385c43f6b3f6cb74b16095a0f2906e653b7d3ccfcf2874ece7a4a77f00e9f0efab94a16394ba26e72501da4d6a7cd305f13fedba910d76e01c8b9cb7df47ecf25483efbf)
(pk 9 27 0x9334e4408c8f467cbb3b725be0bca598da2479c102c27bf20c4f9e4199d5a098e65d0e151113b225e939296a0d3f0896b98e787e4eea9b6830383691bf14427723856859229dcb97a8342c816095d04e0d7f1692a76c1aef2ab973b5e6f09d04cf46fbb1d5667eff0aa4e0289bf2fedc7f519f3bc8a059ec74ed8354c9f0aee67e39325d016d48712b1dd56c77b9880b73a0c36dfde8b5cede2044b904cfc5abbbe2513ad6c51ef379ef7e7bcb9ee9f3104cfce44fef93f397c4674059264acf3825dea31c7fab0f1654bfeaa64ab3cc7a715e2631ed5068b4095c7ac119ccd949a2c075eca9cceb4e695a1bf35809577e2fb45e5fcaa579dfb8ea5d63b5609681c5ffba9ff437e9029d54e8b2d6889d1f2540576bbcab57552ad2ed85367afc057f193dfa9573f4592ab7418516f7e1f7344fbb45ce9b8262644ba5f81609b3d444b8ad8a9c25cae44bad2a2a737cecaac8ec7891cba8525e060c96d07be359397e5eaeaaa7cbf1381b1f77d69d5e43123a4bb8349744c4529ee7391c71fdd49f79c104ac371316559577af2a767b1e8b60fee5))
(br 111
(pk 8 21 0x1fe9c82a63840524db624a79b7864fa7eef04979b6ee29e39cb5c2beba7e0d93e37e6c4b7fbddce39df8fe2a6bc1c152bf7a01e51fc88b50a42a4fc86aee49a76e748a620afd6e36b29ec9f7bb5ce74bc3d441014495c9fd2ef2d73afcd6a734cb815db326b94d3f35d5f1c73fd37dc20cab675d2e4397095dfac76be535d9592cd21adb0483af53b1fdc154fc2b19de4d29fbccd9a5aa14d7f7688ef9a6feff2069f215698fd4a742d9c6b95ef72d9dcf)
(br 121
(pk 9 28 0x3359fd4b51a65628595012bb0494b93af797e0732adcf62731c71fc7ac0d36d04caad9def42a6b04e9b71e573bb447a03aad5ff2305beaf95cde7241659b06cc4f37664cbfa792f56926799b258b704f7225e3cf8576aee75628108b9c7fc5873a7e44fe5b173b1024728d482c1379fceed78266dae9fa0cf657df3c899f2d3b8a6839e7b80edffd12bca2cc9822dbd16771fe42a40b0349bea33760165d857c8ae257749e4398b2d60de95b565be15208bbc7325f81c131af6cce18f501c5e813789563add06e7cc473ed55f409afe6f1d22fda84c128163dae9f969076b7be6d8a99e03b904b1e7b6b8da6b3fb1d0794f0a046e31324299c41e9349cba8bc3737a07dff45f34dd9777f83be90937efd1304d1a5d4142b3d3f6ba9c456dbcbcd3f55a9d5cfd17e3864cf6d045fe9e889ad8f04d7655ed97505a28579a7ea7638ce7337)
(pk 8 29 0x6bab80ad177bcc5ebf55bc281a7e4f8488a95b9d4e838065fe530129d1ca3749bca6cffd2bbc2a7f717420ee472d55c5e328180a4fe90f12f79c255fb5d78b3425de70aed58e7f432032f12be88aee7852afc25595d9e62cc25a25fefd73bd85d77531daf6c34bfd036884a52850dae5e1acf908b37ababeba72e753bf4543686df281787a857f2fd67886e6936bc2b699e2031e67cdbd473e3dd488bafd55aff40857293f53cdcf88257685d25d2b8645445e141067dcbb428d7567b29b455cb5be9b905d54e67))))
(br 180
(br 115
(pk 8 20 0x459982826547e6705837ac07216814ecb4d4694101cd4f4d28c3d34a34090b06de6d719539ade9957e5a4754d2bdc91d7160386e3ebcce65fb2d55390f520de5d6330e0bead4eeb2f52c87354a9ed8220baf5cbfcf17f55e5d40144d8350e2f9eca773609bde6a620c1e1401cebf2aba44b871b485baa2cc7e511bfa054ee4eb1fcf26517016c1214ecab69bd3adbe8826d1fd0b0cb2a6e8120a9c174ecc58243547f8716a5cfa4dd9f071cb9c36e1)
(br 143
(pk 7 26 0x1d7a615fdcef33497bac159b408fe7d5a59d0d90a96cf2aa142f5bd43ff5af88e5ceb838b5c90a7f89b5a848511f5adc9f55b5de6573e32e4b3b90cc502647f871a5fceb326f2ba04aae646445b9892ce9dde433b53e2d831defe89874438751e29e591573a308f5903d59e9b31e66ec29d6dd9edd5de324f8ff06d3716708fe2353dd9ec1b2e9c29bc9)
(pk 9 31 0x8590dfc4a94d9a2394b50e8d36235d9915ceaab43a3f22ed1b24f62f66a050e4b4dbcc3e237300b544621fbb41de62f57cea1b836afae908547f9d66c55a3c926dd48ea9e4128d5cf2972e5a73ef3a955e5f13b5fd192cc7993988d681c16a339b72589c46c59ad7214d8893e852ba7e5d1fe1d1a5ce5364b6b0251bafa39f539d7f94f62f26d3f17b50fe88cfa327f133df93ca27f10fe4f9cbca7e77351ad6cb354738b15ca6476d12b9e2549f6ba7ee73d8066acfc97583deba0a7e574142a8b212e905eb10cff04978bb2e7216927540620b79d7f11772473ab1fc75a0a966038be932196f5b276e5826a21913ae7e3ba7cebf8afd18003737c9d7f143919cb2412de4a85fbc12e7758da533dbabe2412111363dd51b99d6bdaa8fd9592bf5bb068f1ac4bb588bca33d8bd00d5e2bb3afab6b3dd66748ef1a7ad4c9f00d95561bf92b96dbd63d954dd02411765ddea092d4e87f24196acaca84f9e42c114c4b42d8a80a41654bd75992b93e0ae57faae1)))
(br 200
(br 105
(pk 9 28 0x68a37dcae67a9d825d31752359e33982e6ea6376de22a171e1150f76866d94ec96fe719e376820d48a3edd9fc136fef1de42abb9eb02edeed9ace6decab9c776dfb95c490e8539a9cee09d586b2e7373e504b17f9742ca3ec3f25dad1ac4786e8575a808c9dfdcdeef7521997ca1c076d873f73fa9c071fd2e03a2bacd6eb764485558486d73fa4180d825fc648a357632649906e5d633fbbf47d76b3c132165a9956a9c3ea54cf6bbf3adfa75edafc6dc2bf59539d59dc22249c499a96a767f1890b7ae605e34bdb6b3c771897c8acf08e4e09c784fd631778a2f30e3cfb9fc23aada28a2b7b64ef9d1a22b504727224b845e4492a5a6b46bac97835dbb6fc3060d0e2749ae9ee4aa05cfb3c1342c90382972fc07fd037f175438886d4ecba455f80ed5ce9)
(br 177
(pk 8 20 0x1d4e1317ba2e84887ab5aeaf836099ef36c78131fbb4a6af89fa9ee5fe70c1cf775ca6535725fb4b29ddae72c7aef932c0353719c6a359b054c8264a4641301c3638748ce2100fc8845fed5c87f25cd8fe457ef8b5fa9b66deb9dc45f75a7bacf95da4f7bc42b96a954039af41e0a76871eb6dca0e3cb9338e473e52e33baaff5c27bc4bf3943983d52e7d0720745c7d657f00e09908ce70b9f678eb64ea6206b7f92a876bfa08f96d9c8cecaf7bb)
(br 87
(pk 8 27 0x6ae6e62f51ec2caeed67989c26b9ace1caef3789648b5affa7e854c5dc2f4e16b894135b26fc3f445059449df1e553072fc421c4aaabb9154d4b55f12ea726f63df121a1d928404dfb44f7579c2dfd439dc93215ea6d06c977a35292ed59ae1243763d8d7d313b9a2f653501559755fc8c1d70a8bd9540af1792b991555c659473c7a0e1172f8b25fa6f739fa828a328bff5e9485c62cf25dfa05789291fcd5777ec10f5c81640babb988adfec7cec25de2b3e81907af01c73de512f59232425ff0bae5db3dfa81b79d6ce4645fa2cc472a04850c039bc479ccaca2128fdcf9a95c64834577f7)
(pk 9 31 0xf7f2217f5927375539766e098f7d71c2f7bf2e90b9cd6a7ca35f294ea75412f55054e3d75739dcaad4badb19dde7379b6891ef7ed787c77451c279d76dab9bc32f74092f7a4341741cd5826f15c7365f737975cea78532b6c9c6f6bafdee624b7eb8462ee2bbdd173c5eabbf44ec0594ea657e770a240fea1fdc32e10cab8d6a9eeab82355d155afeeca453de06e7139dcaa84bbe73c55ca130ccddc92ebf3105dcfeec119d4e6b3bda914de7793a1d0b6654b3b886b99d53b9e5ea5e1f2adb4cf432eb6cea2ffdd9535cf1747fabb687caa2a7337aacc843f7039546be7fb9bd2cada03975b7925516edcde6c2f43397dd0287f1eca905b64215236abbcd604b6c1b77a16f40743e7b3b9bcae8989d1a4335b9913a8f732b4eb908f5378f592bf59d208ae84f39432a2b980e97209c2c935afc84fb7a2e8a937dfe4a9e5ae41b05cc62bf6b916ff55a1f0a99bb))))
(br 105
(pk 8 26 0xfd40b94ddf14b6974ecd2de4ed11e6fa36895f81394e43678724e73490b04f316ef12db392a9ccda446b695d09dad4fc2af22402dbd2da5df1191b52642cc16937f53c80b41926814ecb614d27c7cc38058cac2e9fe0bac9fbb836bfcf33cce5ea0c5ec19d65c830de52165ec392a77205c9748706e1517be37afdd4ba653ea7e773990b4ec2b0a81b7249bc8ce130e71e8b1c89300bc79cbd7d6f9496faf17ade8bdf37ce4935d22e5b1c59a0d6765c1522119d96e15027029d888808c12eb793f735baac6f41a22f38e31edc9da5d92856fbab042306cff7759ef57947b874d68dbf175021173a7eeb15793987bb)
(br 115
(pk 7 20 0xb4eb69655f91482ab2f54c6d40efa34df22cc6d60b3cbc5fa09a77de65312195eabe696fb98da77d7304242b2163e8da531c37fe45f8fbd66729c29af94eb6facf5646d2fd050242ce141dce9daf421eb40cf6e70d9dceb2faa75691935af4cf20af177b45d7be79bf3a99c9da9994fa60bb8bc52cbceb6ff73ac5a26b605a77a485a1de484678b)
(pk 9 29 0x17f9d622733ac44c9d77e33866f5bfcbce5be3acbce6ed95753aceecf45a15956faefdccf6f08c09173b6b9c836534ba1d7e329b35f3c47ca2c135db7ce67977754ed02ca857e23a9bd76e75e3a59e328202fa3ee7bdf89daef3428c80be4def09ed024134a6dcd6d6792a5d1d7e55cbdbb1cc5595ca0cf4376575adf5b42a5de5c92ec85d6c99b8673e336325d4ece65a7275caa02cab9d0aa1f5e86522776b9cfb9eff15b4932f7c854ef5ba451cf0eb42e6d955b82616fafa324fadc9d0ad7679ced99f021d7e39f13144d7cf6b37fb3c5dd75be3845bee116b6c8ac75b9b7d675939c295aa0afefe4ba8137b9cbbca8e7bd09f88f3eed74ed02414d9be0a792b8c8e667005c97ed70967a14ba5bbe1362742912f79b3dbe5a69f2d73dcc92af89ede12e93fd433371b7d7acf25fe1cca748569d9bc6740a117a5111678b04f7e5e161ab69c26b40899f4035954ddd6416f974e73394f72b974d7cb938f)))))))
(br 180
(br 115
(br 122
(pk 8 23 0x25ae0da157e3e2387f63d22eb5a21873990916ea1f27b2abe730a988af1f50e86097592b045e6860a1dfad2c99fceaff91b6eb3ba050eef790aa5939abecbf6e421eb43c1c1e34eb81beb83a2f907cc625bd6679e7ae8383fc97ea65fb78a70514e9c66c3c08416fdfeacc8fb1357957905122b227c87bcf2ffe70efafe199b94a63f9c9a82e625325b77ac7f4153d53ecf2420f123444891d1f05c0135917cc862f79f18c5047337779d6c66272de1a898985b05cf082a1e779ab2ad569c6b13dfdba4e8adc3df8f3565fcb)
(br 112
(pk 8 28 0x2166a84295bb194c2f35aad720aacdef33182957f120ac7c4c09aa9bb99d4e72d4e1b79c72ee830eef8ee9ba7d754292c83aafb6af101d37212796d6ba0f1b409a9fcc875eb991fddca619cb22e86208feabcc85f54d2310e94d4e56d1b66a0c648197aaf4392b18cc60e846200dca44ce4ee1e211d50b91ca5b04829795465170ce5826367503ad0ee29817fb216417d7d68adc48858050faaf04e5a5c7732e5d823e8daabd6ead9f6eb658260a8d8adcbbe2b40fc67f21885b1420832f4b65a5c86abd096efe211bba83cb44048db5438f6ea2f2147e6b01df1078e5dcc90516f39fd8cd486628775193bb2e9223ba1464fe87d8d6eeb7790551fb618ea06874c6a83d57a3)
(br 97
(pk 9 25 0x444ab1afc0fcd64b5efd903aaea1270d9ed24602c2f2ade8c80a0406b37e090f2af99ecde55411051be70ce3da4bd5546ab6b9cad11aab5c97e46ba08828e2db3386468b6e82028a4ba1b1e17c7d7e5fa2c435082e9512e9513f8695f427a3c32aa9637804438715449ed47f92fd164b02c451c351eadb1f594ec66f43801a2564120c81d5224e92d7e8b02e22006a2c964ea1c4aef40588b386bff24195b219902781ba46f469e17bedaeab13f6d541ec66eba8832f37b5dd489c8662caa8ce19134b106816139068836dadb6791ad620c4c530f11d5ad14e1d88b3be497791922dd0791aa9e53c8b095becd1786820b2369824319dd22c5e0593b46c44f637d95775d627b1274135791b48e758f9017061d0651646d3d1f757683c8d048b23b7786a72f6a957aef2725f)
(br 77
(pk 8 27 0x7589eeb9b9155e4dcbceb7b206337a2be988ff243066a814a7c79549bf5d7c95f57a8d9617afd0457faeac5ed3879bc41f5c1ccf25e9ddfae539a88b9bcc55e8395f47bf24b219082fce608841e83bc8cd5becf6316632ed41c2af24b35bd606d0e8c23d4abaecf305e4eb3d9144c8c1ed74f20c1e4b3464ab49ecddea17ad44dae114f0070f3b623cf5c235a334e7db10837af3797df38b48fdcf58fe9e4be59d7071a9f40b2ad7e08a0cfedd20e657e1d2558347d390460d0756c415a68fc7ac17f59056ef665b981d5fadd47a264f463dbaf5c02232f6a83daed2ef2088f9c053797b5673e5a0e5f)
(br 92
(br 146
(pk 7 18 0x5e967c1740b943b9c1eab3b8360ba31223a76b9ae64ab2f0bc8c0191b484808869fe91eaac132b1b34cbdead0481f82e4f79a050631b7539bdae73d5e2f3d9f4d75577c1c4f696596f5119cb9d4e42d2d7198b)
(pk 9 30 0xf8f59ceaa20fad92530a9783cf6c7cb85ec7ad1b4eda554de7318dfbbcb49e0f29a3f70350553b056e6b96abc278a3febea7c4864f1b56ec94121d2ee70037e756f03f55e0f8388c56d6b2c32465ac6aceb0abe242ef2307aaf8b14e6fcb29fecabcd29d4de6313da9cbcfb7377aafbd105d7ae5520ce403ef641b9b5cc87597c18654c73fb46d16ad817cd17fde8c3903e466f55b19f0aa2ce6d77c5de86390f070cbdf16badc7f5306d7eb5dc43b52dc46cb72afbe2b42a230f16c6c9e4b1cc8ddae720b81a7da1a77539edf1074968193c4e4535a0ea883466a15750dd5441a135aaad29be24f25f78477e6a235fa05d51b20aaadd12fc9e9db1608a7cb34aadb68c5eaf81739731dd3c2d06c2e4140b49eea8874272694639aa77fc5a80bf78a8dbcb210f09f9646c44677b9aac82cb3db05e64bb157c5fa211b15395b32d6b81a2d2f1c31aa0da5dc82f880ef4d27df783cc75c0f41be22f3963c8273739deee3b83f03d886f070370bbcc5ed27725c589))
(pk 8 22 0x3f87f01bca046d25b45d370da2a79324475d7d074bf520a3d759d801a5d0abe7717ea89ff10462dccb5b56516e445f9395e8da039cd547a058c789d991496f0cde43fb2af59dcbd3ba9abe04e5b9841bafab3ad04f27b02c72411cc597c136e55eb9ceab29fc568e4ef77637c4228289e355e4e7adae10ecd0e009dc1d7c49e4575b1f39ce2a6b90555cc39136ec96a2d10d772289dde62828e6aa165824343e73439054f460e47ad7772f79c247cb2f6a95792558d8e511e55393fdd6397597996e06d7d6b050783))))))
(br 110
(br 133
(pk 8 23 0x794097fbac290aa6eeaca14f34a74f76270a505209bdae5700fdfa7eea14eec829f95e2629d5e2bf91b627eb4fd7e5e6407b2aaf2acbd0baa0537739040617fe9bae89cc1203c491b73350ba067f04e990cd32ed0d373985786d034169dd61ddf6eb1201a0a4375ef25eacab9f8aeab75f209abcd1c68cbb46cd4e7099b259692e83ef0fafe5df523665121e4b9d7df23c210ff4bd124c9e3294ba83c8cd103e25f45d5294dda794bb17926237f46d593b9f44be52164996a6e0f23018eb1507b4ce67f4dc7d650ded88d94932113c9681216d9cda366cc8c3c45cd036039b45acbd4b7abc0f6ba26cd7585350bd5)
(br 123
(br 112
(pk 8 24 0x2453a9e0e26a3c3a6f43a0a09f355eda7e2139c609c898776d8285794ff81a4f80ea3eeb13edba969acebd26d11b5db9d51e73409fda4b4e76cd7ce3e8a7899d7ce076ec3ec2ca5b498dea763314149f431de9fab66b47c0fdcec67d47a26f5f536b57d24d0e6abb63970fa420eb84211e01a0a03e7bdb7921f490f2e7270b18fa87e12cf1e903a8fbcf6c73de5dc2c923e5c8cc2dc285b27f662b82ed798a35869693e2724d4eab7984b4a067bb7)
(br 102
(pk 7 21 0x404dbb7229c2c69b19394a4730f385fc674932284052e2bcd93b4232ea0b81f39c04a74930eaac9f2bb9bac6dd2d78211fa664dd643f41a6e1cd22a234258c57f0d6e7090dfc649de982f2afa2339b6688f05fd6573db9d7abf5b93e1246ab41cd2bc4f6462943f91fcfa0ce885c2aa83d99ccd6d7ad)
(br 224
(pk 7 25 0x20e55f5095b77c8f42d9264eb664f16341f9b1fe5989bc6647f467521b980b66b8b08fbda8d39b36e0a5779550f36c869e44d3f6cd8d2e4f69902fe39ab8ff7e4fe925b0c2f1a9c96e47a12bbf8fe6f40b1a142a85b359703d3a2b6e57ee13180b21e4dcb94eae8b279ac97709fe4bb483db612a7b7)
(pk 9 24 0x2fc8572d23ff3a7e2bf9204e6034276a73a9c522ba8f7336e0c12f3406a7ef0d4795c3c3874d3c5a3ff90a502129b906f27f7221851699351ce98243cdb17d394eae2f44b984e6a1adada07ec2c1766881adfe8fc9f47d0109d19a475ed902248da048a2f378f79c7fad02b377f1cf4c4e99259c5817a15a8dbab1a0fa5b459fc647f854fa39a2e1c12368ff3db9c8b891c869b9bcc4649d07a79ce7321837e48c62898ff850ccfcda9cde87193996c18d9c8f46b4c2a2739cbd47885b9ba726e0cf30e09e9e267b978287282969adccd4f646c6a704c4edd3cf68135b4d3f2baacf30ef090fca3c9cf0a193e3c2fe6d979bcd7ac5b44afc9f1521cdb150922e3ea5b278374e691ad69a6a95d59794b60d83c6d059a2dce09d99ab9919a5cf0a3519079ecae8153a01a433fb4cff35e46019c213f9278b057a3fc87e3ecb887db3365c375e8ca04ae732321968ff832350b6e93))))
(br 121
(pk 9 29 0x147acfc6cd64b43e9333e3b86da2f2fb12bb5fa3e431051f5dbc35f88d0d8f0ddf6a70045afb21c4c5ef3e704f796ed16510105abb1187999fd21bb4d97ada3eae07859881e73863a84fbfb4f4a308c496b78fe290a68f876ec12879b06c2bc13a55ce72be52fc8cbbefcd13f4e12b2d21b29797eef699a7947a70c417bdb15dce77ed92c572f5b9ef1841ca98cff7a01a7ebf43bc9ced45da0bca17eda26d8a9cf95c2230aeb723149c26b12c62097a9da7051963675d306d0a43368838fe934fc1b2b91770354ad59d28538436c3e4da9c07c371b50b2912f4c94bb9a58d18f636c08fe5dca40360a369b20781a2479b9a45ea73858e0a3fb5349b69baed263866b5646d5bb4d0ab4bb4a60c9482ed99893efb20969c2d396a9053faaf3d9abc3117a4b58c1e009dcded31c334e55dab9059bb9)
(br 111
(pk 9 24 0x1a61b4e1ed97865387a6b7333e4bc6949a6e11699b06812af9b24ce134c2e69ca448cae121636a6cd2fb6c627e0af468e9b84e1999f15e6cd591d0238615297f39d6e0fa2a815abdd239dfda403f949e1e4283c9701c1e70d19c0d32a9016bafc8242b50a090f3569ea1fcb4dbca6b631fe599d6cc9ba9c325e9014a44980f0623667c3861e75a5adda6ece41aa95a6f4f4a0ce125d3694b6ce17f01f12e4b41e9baa0464e10186d55f0a091b6fe325fce0beec9701f7f7200da48d0a70864dca04d44701a6b8a48310f9feec6655f4ef03e2a0be6870bf807eec9f6905c0375195314da5e1879a24548f091ff4b4dce89f7ec675b681a6b41f138da4535cd00d578032f65da4bc0f6236e0c1e6b69914e1bb03d9a4f27c37123baaaf228ff46da4d4e10be50e85ec607bfaf50214a9cd9f3829bb1c2d49edb7b3bd137842953885ec806ed9acc614a9db64dfc37f3afa8eb2f62633234bf8da55f8c2970891efeea62724f0f02e3944f49c214a9cd60f2b9b66b77a9891083d4edb634705)
(pk 9 26 0x708e74b1bc26534b95755ab22b6ccf9a69313f5ff0532a99a5edce15218d13d80b8c24c137f90d0f782406f3651c2a6690db1eabeb02fc6f3387ac2a128d83663ab279d7a57a218990cf4ca2bfdb598d563db5d5da466e373f58aed664602e5e62f651484fca7a55c2a019fd7ec6ef21b9de6ab0f0ad9acb9bd4eab73a2c003de7aef9f93eeb43e49b9d7673a4d313f21af9038a6ef39dbd78a1835b320f5fc85a0cc42a0b9ac09cf9a7973e31af2857973acee57cd53a6e79ca68dd92636e98fbca811dea6b73375f76e748a149bc530b9a7a4c49fdb13e9f806d20bb4c3cd366c14db14c7ac175b450e0095e4577a764b3d2150af4b37f02ede2760187cb709f0ee96a3b977b77ef20797fa79c35d35fe53483e0a24d25768a15e4869f825ac47d5d9ac2f1891eee9f27f0527e0fe765abd1807e989b0fc86fb34e8b4de16ba9c42e58cd3db3d9b6efeb001eb21af4bc72650779f5)))))
(br 105
(br 143
(br 112
(pk 7 19 0x87bb1e8cb9d0ad2ab75889a1c7a8dbb77631bc77ef255052d1398b1b90c14993c4732cd1fa478cb2a54fa738ee25da226c15a2746d978580e8fecc44eed3e27da5a6437f1fd3c53cb36993fa84f89f2b96c4d9578556cd65a35263eb9d941f8d327439ddcebb7c68f)
(br 89
(pk 4 13 0xcf22bec4e8fd59eb0a5ce576953a1417)
(br 121
(pk 8 26 0x66a3f19d05c87e3e81f99b23cbf8d138251782345150a73b6ed992a27c2c774999b94059a7132aecc4aad23ddad11398a9d9a4533615957e095fb2dba2d687f01c8a49ee82e3e8263602d16858aaee6ea98fac2c058938d8676b241abb050a899b412ed66b4d02d2c124c4e89c3813de62c64327557478feab247b169b1ec6f0a9d0257219690405b0513cb11f76aaee96b1e2da77db2f39164fad6d0a430fac482a70168144d8249f5169bc952b85215626ed7c44aad1ac44ae31bc89b13e9cfb33664ee1d924af78bf1207c5a6fa748f2fc934f9a291ed2d983a87127820f4098bbc13a6ee6996bbc9f8b17f060e96eb4874998316d9996a76cde165483a609ef219953e17bb1267f738e193e8346c8a27cf)
(pk 8 25 0x73d52ab4cab4f766f26e8665cb669fc45a4de9c296337bbcd3d6554fb4c0355bff5c6dfa2631d2cb60a9dda2727dceab219bd747f65d650e75f504eef53668ffa627e76e7314f1dc05c8569a2ddd300c3c4a75505692ef2ca72abf8a407cde5d84af4a03401d2b01f2a9f401e5be33b3768f122dd13095bf3ed52758213d1e323d2ae5977a68729d7ec663ce2a005bf8a93a82992ba554ec95baa1d9664a1c2837f3bfc098249b2c7a27c2887924ea5c7f1537977f140e790ee78b13cdd125d16eba7593d6f556b62473fdf9babb2d433ef1e3fab97ba6c145e5))))
(br 101
(pk 7 20 0x97418eb6c9d269dd8b6ade8171010bab704fe398b773bb8b279ce971cc2477e7279aa5cf8d5bd3e284977f45ee8af0b4bec9976355baa598d6e633a51685352dcef2ddb30bb48962c95e2dcb6e8254ebf3139b2d8d8f35f38e65d8beee8bcf0af0afe744da4869e9331855f6e579a44abafd4ee70af37e54aafecf65b9)
(br 178
(pk 7 25 0x1b6268fb66029acde43cd0afa74fc73ce68d5873b3cf6512b7e3597228e5b36091594abe720a5d9f7a47e4b87774c9075a2978b17e6fe74fc2ad32292a89a2cbb722b6579aa5d9f961c99eeefbd9f68aefb209dda5db6e68948f13655ba24703a45c7dbaf0b0b35cfc9fe491315f47bc49a1b3c00f3d5e69004ab3781ff3a7644d8b4c49f5b77957dabf4f)
(pk 9 31 0x22e3adfd7f55d4824ef4cd4f29f1dcd6ac57c91fcaf32dbc1e6f44dd9bdd7f14fc2bd266e9261f4af0af1f41f4af16b93155db8adc396f7e2fcb91437745fc033937aac7a87bd04eb42a4fc17038068739e485dc92eea955c9ce478ebbac955e9e18d501557aad8f379ccd34f15e1257ca1264fdf1b75eb2b9d7f2e8727f96b2fc5d2d6d7754eb6d4b7bf608fa55ca353bf261f183e5c9579c6b2be5c3595ec935c78dee64f85049134f9822fb3c9e67f94984ee5c9e9f60a35dcbddd13e24775679df1e3113e03be32e578774fb3d67f5e1fcabdf19789cfd9af8a06b3e771ea4d0ad7b2802ca95d9acf2090d63f4427e26e627fb4abce4fc730f6f42be8927e12cf654f6f048e5793c4aaff7539b36ac55f6e2b84b7b92f49f794575817d26fef8bb4971544bafcad51e3bd590c2ad343bab0497dd391c95e391744b79d73f15c124fa1dd526e624dbad34fef13eead7a053f739759a7315e5ef7b507349d5b9d9e4fe264fb2e486683b767f7939842cbf9b53d1ad6cf09393547f7fa464b5659de2953a05f13fb4c97ca1272738b))))
(br 100
(br 111
(br 143
(pk 9 27 0xa709c828d97bbc8a2ef6669216e8977347c33c25e806ee1542a7cbd00429f3027136d57025dcc157299050a097b217c5e1fb26cf60a4bc43b369cb10d6bceac19b617d627c12eea773a09dddef5c21d175b49adda413179bef9d7fe1b7fb9d3f9ac8697afb8fdb361641f43f5c3609e1c4c6e9f4ff2db8b2374ff0b9d72cc07dec8f3041e5791b273ac3c5ba8deb97ad727d82f34ed7ebb3fc28625e851cd3e0f210a82bd60bcfaf660d2b1ff24cd014f7ce29fc7480dd393e5d79a15152a216f4e7bf2ed3e22eba417ac77d72365ec29367d41485d2c907d9d25caf4b2da7d826db37211e059a15d91b13ae9d627a4040f7dafd2cd064189f340345cbf4b1d6f7f126fb326c5d0537f9ad990b71b5e83c127b4f85ff1b3a3cedaebd718b5d5c7b228bf48afca4ec13bfaea1477bf1dfe27dab8a6bfa765b7)
(pk 8 23 0x1f5376e84fcde6ccb45738bbd62ee0937942fc19b34b236cb73a9c0341adad9976f44fa6d967b4fc979e26e9fbcd97edaf6e6b801b5825cd2625dee0aa5677a7c2feb32ac1b9e75f68ee4fbb425822f4b8ff1b502a56426b132141f5de5c412f20fad026aba1ada769b0164101fef258f68682e36909d6c4128aaca056e5f1746d75becfbb71796eae9b21bf107d7c626c1229edd794d98a6d645e7d21cf2ef080acb6b75849166c478d6cf69cd6899fda254c99a495b741a6d1fdf85d7f14d0a9fb2b02ed09f4db74aed7775fa0646fc22900381bd174f68b97a40a36c15e89078bda7e89f389b92c84d68dcd8a65789f8500a2fbd996aed75fd38ee35bdb9d4e437e213e27c4a9f81a4dfc4899fd5cbd46d744354e452f8869179be50f))
(br 109
(pk 8 20 0x32fabfe5a2c965d46d7af88af4165c4b95e645765d642eb5c297ad4eb15e829a85496c13957dd5764ea36073ac36040d2f0aab8acbfb35dc7f4217c1422f5b6a09e70cd5824af175ce2fcb20a178af5956d775fc4399fbad5927fae934a01abc5d4d297fbca3588b5d4dbe242b99ed5dceca6580c57ba878af9ea5ceb153ef49ae9625b11a8a4128a694f8fbbdcac109c844f89d57eb6e70cf5a16c6b3f25915fc254d7ec65a2ed0a464efc5efd8afa48a8fd82ca1480615723cdedd69773a7e6209bf09dcb048b96e1)
(pk 9 32 0x14e7b0d269eb6dd2b87a0496642eb6bf708e770a2aef2da993de22a1b25ba4e80b0bad6769f8f487ed713b848aef4b90c07609f4565ec87d4d7db3ee145dd39dc5421dbca39ce7414fd9684cbead62efec08f754b2b3ef32bb4d8f02d89d0aca5d2fc3eddf131ee4109b5c256c4e03b5ca68b7522af53685655b9912609c3d1b5d9740fdd0c9c855f47fd2247709ce9ad9b3101375a40145974657689e5803afc7ba4aec9190fae103dc927d6cbb3b8e55c65168ad43900e1ed6dc49ed90cd6e61c2bb69a6d8f75cbeb0dfb353b2c192c399941f0f45e84cb093b80b5db91270532f4c21898caad3f27dd65d47fa9968db58723eb9c87a502eb5da14ba433634b0526398110c6c40eda374e24fac49a1a14cb2135aeb4c3869c7a432adcdbaeb3295159cb35c2d89313e64ae073b45e326f0a49542da3e829beaecd72e27fa75cab29cc8baaeeb21f889310ecdba6b60ba80e6dcd9c24a99310627d2215d0f2149bf89057521fb05c90b4d3707a58e729f111373659bd03a58239a5c0e358f13e394cbf31cc3edcaf)))
(br 111
(pk 9 29 0xfbca564af13603b745e82855cc97cac13ada78249f4fce62fbbc6d7f3edc93f652067c49f73898e4bcaf17f913acf9d215f1b5fd2fa4ba4be534b9785a8e412f8ad6de127bc9fda2a7d668a2676a26bd7267eb897e66a451eedceb4f21a55e3989abe00bb4eba3d85ab2bf66e1a2af9fe546be9733cbad78a6f2985b5e4ab351f27f1f9a93d9555e8997e312e5e33ffb298c1979b05c249f27d384fbc394fe5fe4535ded3f0074e3fa129fe2c678427bc2bfc94f961e2fc2e8feebc3655e1188a482722765e72f643f18baeecfb75f7a58ef05c4b352a3be6cc49c2fc63115fb3375fcc1093af457ec6f0b2acb77e991431eb1c32558d67d950a5e13da0aef2090926657f69a797f6e091ecbe9c4161ab76378595786d36594ea6ef89967d131cd053e27d764166eb849ddbada0fb28ceb06a36c125448e2726da6fe424b72e45cfdb)
(pk 8 36 0x10574bf4f975de9f82e499a4af35a3f6084042bf1a090c16636b9b452e21f9066ef3c37065ade8f6bfc07a77c239c58bb370af40dc8f62bd08f69e39d3862579832e0da36f337fcd8e1a143747c64c18b023c4353354dda65d6eaefac15ee672d30dd376e93f289f55a045ef30a9bdde434fd033fb4ce6d10e67bd2a6f0a9de7240db364fb540b442a5fe3581b0407bdeea2cefbb1ae9a3e2ecbbc2ab3584acab972bc97c9156e6810aaf516d20f64a18ba12ae61f7e2adabeda29715e5fddd394f8c68a7aad0339a2c1e3d93ed46bb7177240fa73b4e77f3f057857cff1b3d7e8b12ea6d7acd2f30fbdeb735a1c97817396083a5cd4eeb69854845ebf5ba2c1ecf5e93e5d65db))))))
(br 115
(br 195
(br 110
(br 122
(pk 7 18 0x2ceb9f775a3f087feeeb5a1a97d516bf8d642fc8eb73291ed29c1209062a59d03359157e75f9b9de5ee39123cfac9d08d4862f2d759cf993d9ef67378f7ced77700b77ef25a3866b09531a9090cd77c569bc5ec615a71a56b98cd512182e4e9895448c905a5578bc5e9792b085b7faa87830bfce5)
(br 112
(pk 7 24 0x63d71a4bde6f8b9ce624126bf182fee6a3209dfd0ecd25b0beb06d7f05c8da23c9d7390757b3523ece9e19af274131e39d61207e5141bccd9e8b1c82289ccee17b723f358492d0b0820fe3420e539752164b193d9dc13ae79f5b17727eb21a154eb3a358e21c6b736f5c8b9be8e6809946ef89ccef87c7f81236d4db3cf2a1ce66b373788504cbeb29)
(br 97
(pk 8 23 0xd1654bc6fbee28d1e55ea558d947ef991d1bdb4593a3ddb825eeab7a5573738c17f1fc7faaf41f974ec2f51e862470bde65b6fa368b28f4e9d6c50e8356c31e069aff2648337418361562c944d6c6a3d164ea1caac486147ac2905ca66f6bed85f7a213980ca3dc887c91b35ea93af2727317b6fa982620bb1c65675e448e0193a8b43a36df1b9c317a5e21b11fd4c24c64ea885fe4bc58c8b9a28b3557d501f9b78d5484d6459ada256d7945169ad80fca79b895a76149bc1755c1a17af42b39b9dee63aa4146e0c3a00354f6a3d8c84425e327be54ebf337954f7ae0d6c01a4dd8d0f0679f93adeeaa6f625ff396fb767)
(pk 9 29 0x16f3b2140ca68d6bbacf62f793f8da179fccd70345f3b5b4c5789ae6d4afa5155e8345343f2af39aa219cc9632c78daf34808d7b943917259dd1673256212b7479d7d5be75e32a8f7956b8da8764763d37276d7bddae5fee486397321fc66b92b31b2b1629814533221f8f625d66f6553b6b94fa8dec71331fbf051d685ce214b0ad3c5bf58a9d682391ce5b7c371aa1276a27afa2ac1a45a189d96c726a535b8c905ae15abce74ec5660d7f39cda7398b1a78feee1d1d606c614d88ea5eb729855e6d6c0cf8ff96f8b5c8b8860ebdd6ed1658cbcb4819f971c817acf3abd132abd9ef951cacede3345f6b63fd3765a527b7311fe6afd1a62c7234bd579ef9e14f7550a800aff4b34828d22b1f9d3722dcc12054a5b639f994dd6048166b9d135f9cccafb92e8642d479bdaef363a7))))
(br 96
(pk 7 19 0x349ccd49e1b90b65a1b494d3740b06937f8991bae69da52c94babedf439e919d4ed2eeb31b9ea3750465579fc0fd96ef351531edd0986742b7538b3678276cd4fe9da11dcd2e4fee704ce64f511c9099cc6abfc8977557ce6733b5a28b25b68c7590502339919d2786ef890c1f3188233eed70927adcde19536d8868cdbeb18e910d081b2351327ce5)
(br 75
(pk 9 26 0x40f380b7e6c653218550a69c8e9650fabeb39cd8e6788d8f326060ddcdbcee12f357fdcf890b190c2a64a3a736f288bf91099e70a16a3d1af2436db1b297808a172fa77245d6e536da04c8ca7769135473a9c5eaa172993d1ac685cb1968a03665e9ef2298997a260302555328fca61a65422dcb19e9c488a64cf79c290cfe49e76e39b7b1c9ccb6361a09ca7b73a09eec913abe42723376ce58c6daa1399bdb4e7bc288e1cabe463a766e794eab6e17a9fcc688959d8c3c4b3a164add4eee0cf4ef33263ceeaa964e6c921be2afe93456ea769cb08c49cd04277bc699e3398b2dbc8fd94aaca25a482ed37b279efc32a8e331e1a435e2c977865569c637f73374019cddec36150b2087c6a8f16539a3ec9217b04b4a9cb773209ede1a3e9d1cdbc217f3dc9d379ccdf72d9ca70c8e50a16cb0e7994f5592ef3bda5eeafd7)
(br 89
(br 174
(pk 7 20 0x757bd769217aceb11d47bcc8505eaf233af2c85bf3b89c53f508ed76f35c4ebf28989be1f29ca7abe0c3bf58b72f6cabe0469d765f211b7afde6d7399dd4fee6ff32a261702f478f70bb1016f190b37e6d939e4bef889)
(br 218
(pk 7 25 0x1fccb848d1f696d8ac071910a19bafea026ec180b4ed3757d6b6179d7ad1a7b55ef2cf0170a4640b2d9ec75fa374877d2467f47d2985b5a0fea215ceea8775b8255ca11b040fb19bcc76b683651946a3e169f7750e57875279dd1e7501de6db21bbc0dc1a1cd3e5825b4af43eaadd4b21415907dd59eb5b42c12591ad04de4ce2d7bbc91b75a50e2f20448cb1a8fdf)
(pk 9 28 0x15fd4f74b384de7f56dd6098876746dbe7083695e5e694ea1c7b95edf7fca63772ab59be84859552e4e95737c8cbd60fb2d023782e8c0737cce3f90cc4deead233b7cc9e6abba6a41f349f13296816f91a5242d9642b439aaf6f3118b05e5be1593a5acd68892173c67b7c3e367da1246f0d54f73395ba70c546da0760f99ec1c731e343266f47e0c7576b342fd675e30af41a8f0753b3f96e516b7c7b32ea369d7ee75b5f4e66f057d5756f95774b58fca2d6f8afd3ae39d0a05e1b2c32e104c8da5d66531aa3386da3eff7f863b6c64037bd677b878856c9c6d7c5db7ea4701435eb63d963dfad190338665e8b28be28f819b58caaa3d05bf32e0f8b52c8142f88904d5e25a0fe7825962f7301781b44cba72a41bad9632cf63b195b7b34a521e2db254f6cd55ede3dbade6cb23216043394dec74e75b486f7f853ac3c5dfe5578f7945fe057c75f01)))
(pk 9 38 0x2dca2b7a51b279bc96c97530d76b46ce81439d6c7993cb5414ebf8882ba99a7218fe0e1ad4b4380eb71953a04d7dcd2ee14dfdb6f2cf73a1d194e21f50996e51144482e624b438b5f1ea23a7329782bde0dd0f74ea4bf933865bb9600a6694d6e7f21aadf588f1e63dcce06e0220d1492f75be8142b24a64b67881fb0d2b675b146bbd8f4b24308e09f33aedce6149c309584abef2434b20911c43f322e14c14d10939a08c7b9e543879e0e1ab6ee10d87fd6b7409059e32c8e4673f89adda759bae127e31bec523cca4fcd13f3cd6c631333fda79c6fb847ee79d57c4ea859ecb196db2a41b39d6733bb3c4ede00b959e8761a4b40ba9cc6d7c41ada10a82632ad4337817759bd9e7f85374b72cea1504c24cf4e0539e8512b1a0b95b59cde65eb7799588979246b5f384bf7415d4d66f59c65de65db01c7bafb3c4d2ee79ba8154225e55f69335dcf7d66900d0a3686edb79b05920db2b999273a7328b42db3e5ea0973374c9973c2d6ee527bf8ca7f4ff2398297f01c673afca0a2f8e18da42d9e1e2cf1f3006ee2b6eb1fc4b3c6d00ce63fa7e470cb2d5e2d7501467a7abae7d)))))
(br 200
(br 110
(br 122
(pk 7 18 0x4118957e7ac33a41b55e1eaad07cbc329e20de9d6de14fada4e6e74d6242deba71b442ab306bfbbc5e7990a0fb29ddc89d368419daafd24f328ac773ce9c82eb399fd2cd9b58b4d4d6bf1937a9c0fee393dd08cc0882f955e4f208789677bf8fea22f19350aea866d6cfb2e5142f2854390efe4ea0de194f542a159d6d41e59dd6f639bdcb)
(pk 9 27 0xc83982aac03bd0dc2756d692c722b6ff064dfed2b7dc739641850d749e856f06bf8d212775aeb530b6afc4f890be4f27a790dde21525c6b5a4b0a8fe864b96b6517f6baaf681a19d4b10b0392e8263dec4bf5e027bde801e711aff970af2872d6da5a8878541c85a0c00d681a83e039054b0da126e31dad98a12749e324b51e15bc8cb7242eb55209cc7abc74e08b5b972596807dfde43c0ae0a51f0abc4c47f5b20a9db7d748bcd39559d7e01b1bc37c42ae7c866f398e1b6cc7f99a7a9ec256ee755320a9c55fa5eed726e7b3bb953a13682f30b7f6905cb5b5a8775eb1d72f1f28f4e93b2d83e51e2b16de8978316a141f20f04c1afe5e8ac3751e6f17e37f375f70bda42b193691ad6419693c5a9b86da44f0b9d544456b9ad1a36afd0fbad8da57afe418ad57d5ca73a9c5fe2ff7f4dc7bee075dc2aab37904641e7375810efb5b4297093ad2dee20d2b7a4c6816b31af1d121dd49d3ad4d9636b283c644b6b3bb10b49cd496c60f21a1c0e31259dc2e75c8f12d23cfe9701e34af))
(br 166
(pk 9 28 0x1ed4a2624319c0ff228bf9dce6026d41e62434b9fc6a7fbd70b2442f594c8227fba354e1233a321451e725225a17090ae63cde878f30bbfd92138fa0f7b84054ec946b4421569838eb311eebd2a6b391668119c53a77c48636f501d39870fbbb91a9da90b559643f581e866225456f2dd6855a7599c963f84dc8eb5af7078e7da79e89d6826f1a56bb8279c70d385170a54274660dcf0750ec609c7e22cc82eb1052a2889d2cdd6d677973a07e859218ff51efe0b988c993cbd4ea1c130fa961cbdc9656c8236bc93a0f5a0b21387d27a1c017f12b13eda0b8c98269de0d0ce9c23fa743a4b8af282ffa721945de206b9cabc04c41b97235d4022165752f235cc46bfdea3f1bc25607ddc45def962784eca7d654f3d10fb0ee74d6775ebdca3cf87c7ad4cd620690cadb9d80af41e6f65839a50ef89fc774f28f6887732ff79f3a42417ad4c40d36e3f2af3a9caaee28e8887536227c1c4f33847d60bb45ee411dd3a515a05d4e68b9f51449e39f3ac2fe24b13c3c158b6abaf2b1e24f721ca28f249727aa9df190eea4f0e1b99dccb92a7d71cfc2d85f8088c2683e6b47c56d3a4b11a1ef4512069d767301c787d09d6e588794dbf8b9dd)
(br 106
(pk 8 20 0x7237bb81bdb3db2c12cb272348b541282114f7ef6fe7349bf198f29d5840d43a59a9ca22727ebdebae9ce5d6d70fa40d4b84f0b675ebcd74f33f2a73a895719d6cf026ddc60ea9ddca7452f4bd46e76027b00fd6ac8a747802776f13a55fba72cf22c1d5b1d7ae579ee29a3e00bab79ed96416355bad07dfe7990e7c77f9458f3db013678dc9549c6f53658034131f5630d777b89cdea720eb8ee8a6d29cb5ae7b75c9)
(br 89
(pk 8 23 0x213df4ab2c0502db3dcbd2cd3bcdeee7d9e3deb914cf6f633ad8944c9ba5a1e0db0bd5e4dd794edd5a6a8eb6b90a9ccba884ed8fc133590f07c9df743e7b879ee77aa5536a04af34bc85ba5020f602964deee7b73b6d4eab7a6d857a04eea76f55312ab6cdecf7789794615b5aea73cb154d7b6fbbca8f564d7bd17da728058952da42c64d94074b5aaa4f12aa042603696f2e10270e6ff158579470688f741225c69968a37eba3ecf6ff65e742bc24f741ad08ef5ddd62d016ea3decf94074b4ea8f0b9e421eb5a0f23f3263d44cbbd231569ddceb6f28f8d04b167914c2f5cab949c4ddd62f40b6c4eb50fbc91b74ee1267)
(pk 8 21 0xebf319793e83c7f10ad19f3c43133ac55a1caef2d349960f06af9b339f98034292e6e0ff71ee70d8a26b3bb5b602e5104bfe0e3cf6c3ee3eb32baf068cf54dd6b014e1a33f2c0cd7ee1c3412180e6d3ac8b26f73acabc36da267341cd6d2f6a71fdba5aee1eeb5bb94414f3da9cef923ccf6d7b1bbd67c0755be216bfbbe01a0eace8fb4f5e026b84756e77983ddca62d1fd9e8d0e771cc675cd74ff71dc9cc6f7aa2f31e58aa8ce62988dcddec7aab2f7496d72ab85ee246b37a35ee37c2b5d8c0fc874e2d35dc3e4dd10ebaacf6db1789c55fb99376a957c983470ad1ebf8e6aa8f2825ee4667bd)))))
(br 173
(pk 8 25 0x4223f99ecf356ef185f9aa6eb2f515774f76e799bc4e39dbed1544bcecc32aa752a8965276ce4afade3dd582c978adb9fd6d20f399ad7a368d30375ada0baab900d6755b2513709e4450628b9f6cd7a4227289d33e0dcc5ee587cf22079ebc7cdd6ed85052d251dd31e67addc8d5f58c73cf16936814d5c34d66939980be3d7de59ccfeb432dadfee067cc0e84b6ddf57ac4683a27eb45cef55138be89c1c431659e1da4e6c91b4d6bd4a8f2640b28b2d5e20748826db399b3cf5b8677457b25dc2ffcf5895c7855166b5e83de18473b81e24ce379eebf3dee9d76670aacaaf775b4b9ac85d6bfd209339d614019b42746d359166bc5ba8b2889559552a87c87bd6490bc319ca64b6c6775e78177741)
(br 171
(br 166
(pk 7 21 0xf312c3a736542902f6ee75deab3cda2a26bf4a2d944bc3147a89e1d1479d37cfa6523b714de19796e70b9f3e6b28f6f18b308ec35de53ed02912ef02fa2822f4bddc768758f656a3dcf9adbfc8d971acf)
(pk 9 26 0x68a2c4aa8e1b24f36f0404de8727a2c8457816d86917ba4643ca90602ddba0556ef51e098170f279168554dd4683e5efaf437191eb48029db749e2bc8d0755b25541ebc6140b88f2df141c862bd0acf5311b24439537802c346d2ffca391ce91904e54293cbc73f9e3912c050e2bc73963246abd632816cb45856bc5022bd07d3b10b78ceb76494c1e4f6ef501d79b5e5fe15a5dc9e6b5789184acce53433e10127957294467c8c68bd287375c26f07918af7c5dc39bc90f4bcd131cde77d0632c9773b6d8544d0e13ce306daf8af40b22fca8e6ea6d5b883e0ec6c32f3a40f60c95ecce771e8b7586d55fafa4f0bc560dcebf3e62da2676359951583a4fea20ab22f5e9a28b28fc3e508bc299745e5ceeb0da249de97990b0532a2b7c5c823b2d0e46f3a1230dd26d4ecbd42c36e5415d5c04e732d55cc08ca5e12d26b55192116df36940c9eebf24bb0496f2c04e7c744cd707ccb6915884e702e139cca6d6f180e58b497a5d642c9d29a34431b438c95e2350a2dbe6fb9b2af30bdc83df140bb91))
(br 161
(pk 7 35 0xb51b96a3c961531e845a6d08e05dec9d47d0aef6508a0b7caa854645917f9c325523c4ee7882878b688450e4f014968b3dbbdcfa3ed135b0b67b1ef3392f31fda320bd9665e9caaae331e1b04f91bb8d16ee55af554c7914537596358749eef6bc6556c979836de67e385e79912a8904df8425ed3e413073668279c58874422d1ab22d80f79e69522c45dcef6f39fcfeb)
(br 167
(pk 7 24 0xd10893c27ad024151fd60eb01408daaf8bebdd20bd0bb82741ca9d61309e84a2ebdd1a50f515e22bae14ebf883c0897a0d798be7987baf2c51e44eee64581e251826ce86a99c232238bc96cacd1273443a29c685fdeca83de6ed32dcc12290140ebb829e748265b5df996eab76f)
(pk 9 30 0xf6384bc0f178a7ada4b692548b3ca81aa098cedd790821776b9f7791b1e28760211c2b7968829c2d6f7e655ee3d9e2d02f7e795fe93842a09e597e2dcb6f109baf61bbce2c270bd14a9b1e1b9041bbf409574b3c46745a3088bde59ec04dec799482cf1bf07b2de6af9c31b6b5a5823862f31fe4decf7525a2c132319dbe0db2b934809e3d1b06d0edd00c9655d255463860f65725783279605c495e158264f6fb3cf370a1ccbbc5e42391d1602c9c23736f28e5b6230f99424bd085e8b1088347a351f22afb01779bd9fa4d2692f37a2c57bb85ea3c42b4376093dd42f53dd28f37c4419f323cf9bab1abe42ed9e5dcdd839bedc05913ceba441db44865c2cb2205d2add7c423808e5dd9ef354723275aa671bdb6f30ada1916124eb2d0aea325bbaa67d8f3afc54c357d72cf11af30bf9374821d3477f8db128b321cdd2a89459e501791e47c32747f3e4599af0e8270b2aeffb684d6f2ccb32875e229e932ebe434ee51f5411f0b67e026022b70a42db99efc6584fbacf63efd822bc9d43a2cdb11da4de7747d6c7)))))))
(br 110
(br 190
(br 133
(br 111
(pk 7 18 0xbb6f8fa00cbe5c974dc27049724703684838d92e8592cbb237305f2e9b99652a02df5a49842f666cdd69bdda364df9d4b683e73ad99ad829f36007d600f2b9cf64f851828da6c648f6cdb4bea3daecee856f918785e31b2fc7)
(pk 9 37 0x36eefddced137de872d14593fdc73a6f089c055f9bdce5e66cdd3f36d290040513add8c23a7e9b95fec2a7b234db437d839d8d0efbb1dcbc26df393c2a576bccaf613db8df7e5ef932017325e42157d806c6b7014a6f0cae2768a09ee1e2cd5b40545a1470cde73d73cbec42db3586ee7c7b2a532095cf6245b5a28db1b7d169b69b93b8879d76c1af095cded73d8545790537ef34c0bef6f1f3565d8a657124377aadae899ad07d23d3bbd20436773967897b6d4a5405a611d9a63fc36389d0189ddfe8b27bc97a7bee5db668b27a0a642a1e7d84b4d8f639cd941fd4006d173a10afef6fa141b22e60356c7f94ddd5b615eb0974b65761fe506ebbab1b4e46412abd3f7216253778c2dc2fee6b392b90b192bc4bb7f28f516c7a2677396097ff93de0a60b9d4b62f77c89e08261d3bbb20c91c9327691e8d637595e7710b0a9cb4c03cd19db057aef6fa8eb2feaca68980ac7b7cdfc66b79bb21c364f430efa641459bd2e5315e436f854bd5775ef17a24934edde8b55b7d1b0f32bae3a3))
(br 123
(br 151
(pk 6 18 0x2d57bb55a7e425e8e78f9c8d81bc239bd8e5c239433c8db4ac57aa21322ed7fb1e41691b50379d327e2a45a79b7d627aed0eca9d64e8b40af4dee7bf)
(br 223
(pk 8 23 0x15bd2e64609531c331fa259d050af303c45fea6e60f1c35a611c82f2387ee2ff96cd170824f4bcadc78a57d42904a6f6c718348e76852b90a5cf64f79bcd59671c29f8c678bcc82b7428e195c3df1f9e238641733ee6d100c3a3934b99f2352b6f1684806f2d30aaa801bdc4cec46bfde180bfba09ee70c73277ee8a00c136ef24122a98df1a097b818f3ab299048be12ec327b6c615a5c8a8db1ce12d3dc250a3e39aa23f24f5ff39e5ee9f34ce15551ee72774ad677ba0352d83a0ade28390e578257f93b972768d0a4f6379eb)
(pk 8 29 0xbb23d32edc9ccf8af4aceba500d7db7af11e855063787a6eaad313abfde4d34ed19a415898b730da319b5cd2e5322f841e282bd87b95c3aab34519ed6e4f2af4b1e6fc7e2cc9f34fac398327a1d1b690ad2d9ac934b8df1632f16642abce1af9746c1729addac0cfa959edd639632b9ec8c4b4ce631819f5b96f4ad6b6eb096fbb792bc83e6162bf05ce9ad2e8d926870ac65c2753053abf5ba0c579189b735f93eb7345149b898f77383bb2ed36bd27aae33ac6cc196cc103d2de9f2127b62a79392171659d0a2b3dce4c8834db9216d255b4ade2c2b1164e4caa8565c73d5b4b84521ccae4f8dfe74ac73b3a709e6e67c03738f381e0d22cc9d9c3e12db2915d7f9ec690537abb0ab92127d8eb7786049db6ef104f5ad)))
(br 121
(br 111
(pk 7 14 0x26e24d3bed3390553712c93d3762f6ecda17a6d3b4ffa9be0af295ce75ebeab2cbb6fb1b636810da42c2b75c62777624fa90d003de6fb59ce92390b03b8d1853f76927d3f2b9ee14d2235773bdf1c41978d29bcec9f29855958376e1)
(pk 9 29 0x790c9f004812eda2e71154c73c0890acea36a0b366ccf4eb0b7a1e95ea029d1bc2b87cbd09d36f9b6813ee6e386ab2b87a5ee06e502e7d97ab613b5d8076cc7b7852ca3dd3b73b1eddb416b7d7df6c43bb2f01fb7027510676277b68b35db0685607c7b9e8d69369aec03e0b260d9da1c15c0893fb3aa182577cfd6c60a0a07dc8254ac9ddb5a68d5716b5e4bdfd20930407b64eeb2838243c9dc08267fa40f1013842a8315e850fa738bef50b95a632891c337b4b91a41e6bf7223c96008561f16efa6e384da878d85ebb32890a93edf8b0bd2b94eec415ba416636976e47a1569a1df68b772ec5ee51cdd8da216158fa8736e52c1bd436f393e51fbe9b98f4d17ee1508e3703741f214e5565368979a7193feed36fbcfc8870362bd20f123a0c2ac1059b1c8646cae3595c8a7763bdd1650e8fbbc5309106fdb1e453b95c4714d769321c2b20e367747eb234a0c48a460cef19debfcddb3ecae5375639b4cabbe72771645a166093a4ec9321dd9776ec65791b2ee0f7cd2df85057e5188149947aba2666e3689cb7d1a63256f0ca6fb63adc9f6ba7e777b))
(br 187
(pk 5 16 0x176ca08f07b166ab2b90ea6d781ebb0d90cd3de8520f342bd768bea5da166477b8ac122a4f)
(br 109
(pk 8 21 0xc867192dbd9c842d8c6e7a77c0cc7a24b6320169894a345c96cc139f1a32b2f64326dce91dc570cc2bce5b80d15d7a7b19784860191768c1cf37795fac4348324fbc49f9b81abc53f59c42e0a7b2ba10f78cf3f713b5c86f0cc6ee23eb27d0702d8efafab0a6abf74fc01798e7ada60fea7d8a657f778586957d4c7e8829bf025d7dcaeab63a3003132266447ce08e297baff41ae75119f67880aa476be98b368b0d3ee06e75f874df116518cb9caed7f58b3a26ae6fd5e3135b19213da5c1e14886add7e63dfccaec35e17383732eb15d183ce1e5006e74288651e03633850a3845467acc1ea1167dc26f4c7f08d2255c31f0331e848abf678907eb2bfb9578ec794422dd24192b348568da0d07d76d3c1a75f9b92f)
(br 99
(pk 6 19 0x18ec683ab20d9accb3732f59d79a35bdd50e4bd95af7a0bf2a78f62f5b516c64f1490d8f6907ba8af)
(br 101
(pk 5 20 0x1689ca468b4b92ce4834ea15e17390b219c29b3b9d433ad28d8f21a2eecea2ad321)
(br 105
(pk 9 29 0x1822bfdd3f3ac9d92f060295d5655803457b9f29674f829874fc858367ba197eeb3864ecab94e33ae2cc1080a1f4c7bf3967ab77a27af34d0e93bb103291583692b05cc65795d54a3c82f75b59540680f914d7032fc15d54eb0448eaa753ea0cc7c6d16972521b207af10693b3b2aa5d0776333f0fee4a576123e0a76d15587caa872703b1304755c613a1de7ca6520d59caeeb2077eefa5615f3f02380ed5ea3d13b820ae5ca3f9d0e38794577268d9d3f32dd9cf16ef148256b7159ef0687c3dc612bd2e7df1269438675826fa0d1f48590da51687bb150c755d60de508ba6d99ad7ad241ac10a6ec7b893ba3523dd6ea41ac65787afbcf8922906a342029b82b03eef75b1cb9762b9a036c6a0237d211e87c021490b7c651580687c29216fcb6ef12392df510d5738553f1249a799ad297218565596d8c2a4f85)
(pk 8 25 0x2f06b1df4c061b1b4e785429ba0357a0af516ef852709d77641b35370ad76418a9d641efab29ddda034485e0325bd273a48e4f20e3641fcd3ec561d26e4f133ecd406856153863de0d764f4ed9a15de90a26e24838d8a3a43669411498c0b3dbea0bcd7c0d5a757afacabecd64a4266e02cfec26ec9b84ed9d6da0ad3c5febb015ae412bbc2cd1492f7b6735c248482eb7b0df50204e90d9c217b672e03003137afb63ab79421fbb5b43a9bab2d23ea367b1d7769bd9c9642ea2470ad05727d98e6b093dad6338473764f0a50b)))))))))
(br 123
(br 122
(pk 7 17 0x57210576facd640fdd13108db4e4faf4323bfa15ed5129ebf2ca88abb46af79ca7655b645d7b370931926f62b6421ba522f56c080e15887cb4d06aa210185464701da4176387483d338b34690b5f96dd8cb9)
(br 112
(pk 7 20 0x4a109c27ac43a29b8f68640f6d953485bd0142d201ab6eabb16fd6ce5de98ada9ccb93ad8d6e6b4ddd407e346f6dbaa17c21adbf9da67687414bb813fb4c869b01d372eccea3506f28d9ab988504734f98cd101c9489814286e3689cc146f1ca79726e86278ab9d60a1bfdd8f6cb39cbab6fbc6db5f3a3)
(br 102
(pk 8 22 0x5a8b066b459fc3fc24c7b7a4d7b7b9a9c64a7425b914dfd67b0491383259bfa31cde61b9132ff21ac2e22e55e79c42c0739a6c8cfe931bd809149305f344a5e6abc8dcfb33663ff03424f78d8f1a1ace1a9c139ac68d20dbf08d06153690bcb49030a2f3f88d91d17d313a635bc19a7cb4c799b5b9ac8ba6edb7531fbde1b481c97c4796e1772215c9a673234195cda39a057a856f3ccff0bda68b8e729252fe23973dc9b73db15fc9b68de7252ebd767)
(pk 8 24 0x1d6db2baaaf5026b06d08c885c947bf8e5cc153ad0a3653358c93ebd21b1f5109fc9ad8570541af403f296cd57a0f80e332e17a062cd315204da1b7a991c036a4a554d3eae6219b8e69f19a277f55e2568290dd46d689cd197a6be78522cfe217ac84bd8695d053cf9c25a7e46a7bad36dd4e6016f0f71601fea5340905372abdd19bc5ea71ef0a8b3db5091fedb2d45c0a4d4496e82c7a6e2de722e854b9afeb1b4ea17ad7239323c978b695b1baa14f5f6042f01a6e96cdb0973b543a1180bccb8844af50a4f91763d029bb9dfc31aff20a8f731796f2ea5632aa2a7590a158f21e77a6393ca2e860ab6d0aeaca9bd7a3690c8ba6e158c9ade53cb70149f8917b9c824fa35ec5ff57e9))))
(br 121
(pk 9 26 0x66e50bcdb1211416d1b762ecbda71f359d6dcbb35adda323c416f28f3adda6ea669bbdeb7ccae3807f1944eea562f44b280dafb6ef0dd0a43379ee2287505096167735f136360e68470c693db01f42a0a5e6bbd824833f3ddb69f295994b75e4993ec7aed0aae20a379c2dc0f9aaf4f7e7e0abb720e44a74fe43049acdc13a651e7f24c07870374ee556f484324d04eec76fb0b10cbd371518f0dc5e0090c9ff70bce1b9dbecf13df4cf30977f23dd9b76d35b847139479f128f8da8914feef3baec1b2067ed31246afc016308e271b9af4ed5cb5b5da7c01f39762bda66d27e7be993f4e6fb9cae6fbfc29290dc203e4e72be3a33dcf7125362c9ad02a3ce785778271a809377b223c858ff3b87d26f837611e081c771ff066c4b1b3cb826a8db8477236eb82b3a4fb7c46fe57d213b2aec8af098fcc81e68efa263f8a143704ab84fae09e72534f858ad90a8cbbd23690a70c5fe464ac386474043fa311c36a26f677c042b8f625642d1b8c8aca5af305eef1c4528090448da7b16774e695d1332b85cec715e9c728591b0a77e304dd97d5)
(br 111
(br 97
(pk 8 19 0x5fb4c87dc37696cf66ff19aa3d456385ac6dddcd8f78e66e946ccd26d06bf634eeee5c9492989936bbdb04065c8986c03edf212b93736b5a3656d692e63eb4796d6ff51ef5f4cd6cd8e455b435bc6bf40c173349cbcb3923853cb84cfa7d952bb5d9ad62f3d9efa427cde334dc202f2f8e724dbdf9eaf041ab74825c26997b7cabe362dc716b1b376d764a4dbcd831ad57cb62d247c2c29a8b0fc46c620c6cf63fc3759ce4561ffbe27a5f442a0a857511f51ba9ef48052ffdd3e2ded6d9a94855e1c18cd127b116ddce8d6b95c8445eb63db36d7aeb2cf1b26e948da42850fa2adf972d6d05a569374b63fd7a839b7f)
(pk 9 23 0xad89f9784baadd76b3c0dae2cf03755d8d1d377b1c5411edca679ad02b77370be7fd6759a864e57ad71506d6e5a4fbb864e42577ce25f5eeaf612b1ac2a068d8d5ce498aba905ee32d727cb4a60dd5e22e4d8cbab9206ec1b42b5cb49f3d94e9c6024994c1b27d6ed4b4eb8526fa85fbe0326eea5fe813b9040373926bb2af5bad27cbbd36fe9097852f4b6776309b832f5bb074c4a4bdaeb73bb04363698fa8540fb2f4e94baa95854f6ef3bbc37f25d37db10afe55fa6e10032d0dba9aadd0236891ce136747f42a526b4add5ae0abbadd8085e976324c06c12af26cbd82df4b9be9a9fd03a7a420a447c8f6db1bc3b5b52b093572848bb7dfd7aef2bbaadd7603891c4fc85dfbfdaa36c12ef012dcc7a66a9334e9c4f150da151fdcb7d770a215b6ff060153e0d62405dfea71ae7e457582ec161635f50059f905d6e7348955fb301c7fdb63a9a30840601614ef2f0a9dc0a9a2033b89c24bfac6d08b57f39ee3e97bbe6fcdde185645c2afe00dd7b600fa897e726d0a2b9ad0aa71501c930550723a5242c0b4dd6eceb42aaf2d307a936e7bba5669855d5028cdb75e17f1))
(br 109
(pk 8 30 0x3dc48da6be8365fef093ed74b27b73de8ca91c8dde4308d94e5ce6b778922e2bc646e3dd18c93ed74a567333e727b73804573acbd8e43196069a70a6fa5e864bc789d6e731f7ad36b9ec85a21665e8e508cc146532828148510e521854645ebf27cee45d3f2b8645fd617f397ba3e63ad14295f8365fe0191bbc9f090af8280a45d6e7b4fd4c4b6128cd7949ed4053f1915e4326cf6532321b1d0f50af2320a6515e4f15b8572e8b955f42f4988b823291a2e4332e0e30c0735a92c2b2d4d90d1b6572392bb2b5c86051fe22e0155f239162349a78051793def0a1c8bd13129f9503402433db9f0af5118efabd6e89bdceeebb3a7b73b1f4785feeb01f3bbbc6a4ff2395e5c4fc4e1a75bea8c425e00e5abd6aca0d856e439829dc2a7fca44fd26574fe9)
(br 91
(pk 6 18 0x213adb1e6dca94ff1ea970240235c0f48d2867e08fd67ba7ca706dd611d3f55e4fab8eb3f2be382b2af27e5df1ef2ecbbc7728dbe7b32a5ef3)
(br 191
(pk 0 0 0x0)
(br 112
(pk 7 24 0x6b53985e35e2b384746c79f95cfebc4de9b4694c9f7520bbc87d3762be6b5cf67539eb10a8ca60dbbda47f7223ea414da3ad1e476b9ed08f7b631e91208e57ca0feb712c1439a50f2edb3a81d1f21c83b73471b36ecb728817abd0e6ba3c651fb9ee5e3dd1b346d653d817a71790b41b0482ebe7)
(pk 9 29 0x36c4e9759c9a50d0e212186c7f5310d2621c1415c7ccb57887dfee21bb90b418829f2f5de01f4dd8fe77e95f9cb1cd22505e7147b1b358e8d55eef47d3724fdceee7216d466e5a71df57ab8abc6a2577a4722b2195d4ec79f8536da3642972ba0f2b9d3f77d9c9fb1c074bb9d9a4fd57a1c9fd247c95aed06117d286ca57851059faedce029c9cfb6c70377f2bb6c4a9c83ca2a4bb9d1335b6d3742990b76c9b5f9157889cb4bce1177b794738f2ee14050bdce9fbd84ae0a5da2e6532bdcdc73d49ea732a318cbeaf2f576fe5e8977fc465abcf70ff772ec10912f97e24fe8f27f160381727f489f1513ed4e73f80412ae5dbe200b359719ee7f5146c70bfc4a348a4106cde77739a9fc9fdb2af709b66adf63a5df1652ecfe8636a1329786ba7639b39decb732b76576d8bd6851ca8296a6c2a7b1790fa96e8fd82831a86c12feea5de6b981)))))))))
(br 166
(pk 8 26 0x7c58f2773e276d23cd6a65502bc235a090e868812743a47ace6b76bc2d308e41fb067dbcd14ddcd15527d0243cb27673ef0e6246913b6de19ce7ce376dca2279f89f2deaf2491f9e0fbcfbb4935583a11d9a655143b3d966f10f70daf48f6910524df1dd9d80b2dc3a48f3e81d8db3dbee6726f993962cbb2177cce65adf727622f948b277393784703b76cf34f2d8f43a2fac7b83a122776b9cbb97c9ba46d0685b20bb4c1b2d813ee09aab9d739ac87ba0927ca15779ba1e0af49269da78df835db7fa8f768fa4346fef2d6566b8d)
(br 96
(pk 8 26 0x4a975290ab2c282cdcecf2b826876318d953b25395857323ecbb775802f7c8ad10753b075bc8abd61637d9c9f3398f9ecb13b6f0af398ee796c08fee012dd2ad31cd6f94dff890242caed16530455a69de375dd91f2bb2dd76d0291bbaf92edc84bdb99cf89264fb4cba87657328a0a24c7657784744dd6124e4ed2d856caebba19c955bbad0ec667f90a5f169821c0efb986772511977)
(pk 9 33 0x34896db1d1319c3d5d98ed1ea5dc2b5e75d291e5e84dba15f1b3ae5b3c2b11f2374976edaf176e70797557b66b63690af751b2dc9dcccf3219d1a5bee8af1264e7d0d22bc8503688e1891cfdd8d2cd261e8ae262f77457a7e8d857fc47a430e2dd7a7aeacf2de959d4c90be2cb438fa15b765cc2c676bc9d0af09a15ba570ad9ee761c5624132ea0457a153f1c34ec1d13a0cc2eacdbc76376adc677351f825da765d5b8ce97127ba2a3dcafeb6f1a424da3ee11c1d4fc0ec693f5763eec33ae97b9668b5f9e696096fbb8cc62adf92126db76b7b9c2b0a6ded17bb6d9e15890af33a79a74cf72d176ed8d8ee767a5f287c575ef941e3390b4090376c92ddf36da58f5436655a544aa4d0e3588e6685cae530a805b7bb75a7e24f3dbc33ef8de9ed3557704b2f90b469c2cdd99da42af8b2c19b8681f6f40dce957d7afa874fd951bd3b1bc53965bb2fa98eba5bfc4eb4a840e3d4797f85d6eaa5d7795daf75a76245ba7fa45feebdb63938def8add9aee578bb2bdd59612cf0ac2b8c5bbe1efde86a141721547c86f9deeb9))))))))))
(br 177
(br 122
(br 123
(br 145
(pk 9 27 0x428a4abb0a9751ad334c8a5e99cb1fb6f0c052187b0a1163c870534fe9b6029de91cd3a2b38e5fbde2150aec2a773592d48e69d3af82aa472747d41f5d2ee0efc36f4efc72c2ff9dd5f2530dba5d1b8967f4f0d2c748e818965c0330cbf423dcc32157efdc8965b2e84adffd8baf7005688517bda6edf2113cb4d9e1bbf435dbf0cfd4f13f5ac2a2dc512c447a1237e16dbbbf30dba8fc1b04bf4f76f98c8e6a0180a45cbb7282969e75f2bebafb523dfb66ed252293e9c27611db425ac8e87cba45c8685216ede186efdbf3ce8a5c8a8fa98b3ea2ae3cb09095e4197eb4d4e2678ef1a2bd9f63077bbef00c57bb5a65f1dd67efc2381d094692a3e6fa09038277fa36edf317eb63ff24f16b49afe986006d46ab52d855ff394b8f3434aff7984df461aba1f00fc986a293dfa2284f2023d0985fa1ba91c23bff051765af3f24a50a150559c0dda7c968da3fdff5d0570d53a9)
(br 81
(pk 6 22 0x229e69ba91a856fc45d860aabb6c6900eb6a5c952575be5361560b745a5792cbc35a95fb78249d8c2bb5a70b52d5944f2bf25b071ca99d897fe210ac1cf29e7d9ad5)
(br 109
(pk 9 34 0x5b6165c07bb056362bc2ba972c11866c8a62a5d291b2725f48e3a620ea7068e2674976a3340be7d4a7e618d74c625ee7d1f9adaf13471bf13b45262b35508e4c231afeeca6c14d89c94553a59f4dd58aa942fcdace87d5f5f9170dd8a2f01952d24b97967eac8bace8066462b8af1054fa45098d319f6c06a5e6d20bb179c9730c143fb9558e78d3efccef79b14a27065c4f30e89c96d24a8da2f13dc535ed4a6abbf5a3ba8897dc04dcb0689c9d33db3259ac8a275b8e2a9ca6cd58582bb6969b5e537b82f0739d07097d9cf7e00bbc130935fbddde95f601a112e142a5fe9229a5c8615f92dc80e0bb1ed24f356bc73d7ccb048ac65e39aa3baa826fd4ff442bb25b666a26aad1f3589c87eb3e3fcbbc623528e51b8c4e9fcb85fa251147dcd2724192c95bb00cc32790a0a69d5824db7e61aa932067cd827fc51af49e62ffd00c2f829847287e00eacd4ab43ce234f3c639bf2f129b4d4850534894fca22a688377273e955e391)
(br 93
(pk 8 22 0x3f4c294e751635395fc739eacf369559036a25c67ea4207ba3d5a1e9930cc5a77e392be7d36bfe2d36fec65573612b54dafe5b36cd54ac2b4eda69b871ca297e9b4f096bed379a7e4f15185fb073ff824a6a8966955f389cabeb646ca47acd1fe55253a449cf827d9b412948a9574e54b1ab9f78e552ae52c241d295515ee4857df98c6c2636251012c303bf2acbf56f353f30fd2e12aa73c17ec61368957e62cd8d34d0573fb982d31512d3ed9125c22b4e2a77fd073908b0aad5fbb)
(pk 8 34 0x4386a652c65caa40ea75b5b3228e63472d6b48abe08999747c322262ae258cfb97e32a26919c755953ce29d6959a92895e12d1acf2ba9d9aab5ad3c103fc89accc6c59d6acfa1f22e82abeab7785f29356136c22e5fc1321c6d4b8070da5b3b6086d4b1876c7d2a65cbf8772ab05749a826af927765d985b600caf3583844689169730a36c5e5a9732a566fa9490f5f4159ed28522e83aac2b24cfebb69ffcdb12d52ac98627631fc2bbf3ffee5fd3a3660dc73ed4413211e39d2f48325e156134bec164320736c45aff7b934a98e4832be14d27aab3edafe843322bc2b4692c32fef7631f536575d9ab4d57ba05ffa64aebb73a6c86ff968af71054e9b3c07c174fcc6ec94c346c931f455a5824192cc5ef2effb75ce510ac4e01a0a9b15efdaa194f)))))
(br 115
(br 151
(pk 9 31 0x61611eb5d95a1d07daf6cdba4b7209c2c31554bd49123f834613f8f4b4924b38a2e3e91a712492db36ea4c655b47b52726add3f92d14d6268d735de6ab09c4a94f04cb6ecd59358efd74b36c376bbbabe3d79e332837c6397701fe71889e549176b6c96dd22d5358f44d0b9ae227b1e91a27491a54b976b11ef27ff1999be6bd4d34234e1deff9144d5abe9ab0bcab23362ca5cd6d9b4e32734800996deba52498f55fab1dcb443c63deb86ec7a9c7aa689f3c6b10caa45ce4672a58649e2a170d8efdb4931c84d0ecd4ec4d13b1b8cee995fc9ba4889e5a9e465c43979323963d0b12e52df67ad3293cf4ca5a6a79716f95972dd13743039e524f30a6b90c55574df8b5ba61959f2ef35dc8ee039adde491355f5658f4dd7f5666a2aabed4e5f81ff7)
(br 109
(pk 9 28 0x41c8611dce5f9ce966ac7a8745e13d80acf13bc34a5f6bf0dc875319e51cfa4056794c4d139577e6951b3e2bfa55657dc5297708a81a9d9c651b8c6afccd1429b2a2019afaffb9f6f36caac8bbe2d6e5280d01645deeaf95fcb0fb1506ca11cafa1b0d21695e3cef73da59668377d8543adf18c280261fa997e4eed322d21a69a44449a16fe3865eebf27a3633653890b798069482061015fbb9ab2a1f94e1f9bea0a456919a0ef742c725c2615ac92961a009bea9af70cbdeac45f4eb859dce43ef3eefcb444a673a11b9172bf943da02d756433321173b189db281ab2af843ca4df465ae855f77ab612a5ce7f5f96a06fb1e827dd0eb39dc5b5f43e42d2904ce2ca54d65be4901f30a985c8fe1f584789dc9afa55f1933f6615228d7bf6913e52fc6e67a581df72be4b4f0cc254432efdf9a9fda52d864550322a9833af0624ca9c6b3b7c4e6be6e08edd767aa46594df91b654a252892c9eb3afd8cdf60e25a2e4a5dd4ad5f35c846e1519613ecc22720ec7aeac8cdec7224dad9170dc64dfbfc712d34836942a36afa5d8089ead85415e0b2f3d5)
(br 88
(pk 9 28 0x4be166bfb1995676c521a09aa29d30d35ad04eb8b4953889d4f55cd1af61b370692e5a96fcf62ff5f3c61b3fb506395f89dae6baff2b7ca38c4a9dbfe2bc4d1ae7bb5835070e0cd459e7b66a9d14cf0c2e5460667967cd29986c67b53b66714191464d038d12afdbe8322946ac7128d344333dc9bc4ab57ec7522358d7ee54ad83547379293c933cd69be2a01957dc45512af38af09c84ad914e28757dee54a958ccd720a855b2a8a8c3472d275c8840654bd8854c73cec56a214339fe2ab1a9e8b57fa44a582ff92d6abe3d218af6f8546fde0e61f28f29252b54d4140328a122e5585006f642f3bdc242b39f4a0c7a13c508a8aaa2cd629ac94acdfa35525b9421e5ff910d595372ffccdf5570f9172d026dbaf837df6471e9bfa4cd29924d6d9b3d4eed55fb9dd4dd9)
(br 74
(pk 7 22 0x1adfca4819ebdd9e11a942afb4824c2b3abec108d4a0f2997b4228a2165e72a69a30b47dda4919a165513ccd5ecb3e15c733c6512446e04e943fba18fb984af26e42d272e267b9d8e1519afdb6a6aac19a19b62ac20aa899)
(br 184
(pk 0 0 0x0)
(br 87
(pk 4 13 0x3297febb94b2acabe03e4b7394c371ea9aab)
(pk 9 32 0x2593518ed8330ffa740f889dcc3aa6f156473163d052190a8419152980a37cd484568e77db0cd544e00ace554212ed20ddc5f99af17685035098681ed8c6a4dff6014dbfb1cd9c8b2326f186b3a06f0b280a4a8f80442eef0caa02c3e43d7128cdaeb4424aafecb08425fedb7c96c2f88c28bb04e26dc1c88f00cfbaf8f4660e3b6dd6fb1584166c11125b2ab242411510eccb66fb9c94fd989ac4d139dd9eaf84294a263031862a6fdf89d447d537c8db7c85b685bff37207ce39d90859af5c437e4a6f6cc3e214313a9e7db1d8caf25272c54190c9e8d92d82ff911bfb6e245ce75a213d61ef35c4d46d06c163d52ffa9ae724fccdb1ebcdcea67c8350722e01abeca335612efc454d4b92665738cc4ecf3bace49bbc7773abe8da163209822645485d702add4eb23acee760a06515389cc33b996fd2e4990bbccbbf5585f11b9546edf9472fb8c636ddd67fb3796d8189cfb2698631e079e4b6d76da520d617b088aab397ed101f53a0f752e119baac615fd7d0f92729dcc1cf564931266e8890b56517329d375ce49a9aa90bbbc828cef9be87d59323994314fdcb45a153546c2b1935f7d08fbafaaf64caf60a9e806f8b7d)))))))
(br 111
(br 110
(pk 9 29 0x1a623f72d44ef71aefc7232a251da7361fdc8d5866e699851f94c48e49a6f3b25b0452b512554b1a8ec2d2331475c73f6288dca57c0d5397e51ac897368a8a31b185f70afe1fe4142b374ec0704a4da8d4061457fe9a1335a22689c036b89634c46ac2f626d85a6c127507ff34d372b6537fdcec1429ff610cc68c18a867a6d2fe4e92776127a64189d871c51634d980a745646afcf6206a19f0dcbf157b9882e018df4dfea93fa5d8fbf7fd365e38ca98d2f1fc2b4728fae5f952c4174ddeea3dd8626dcdc6aa58f5f80a424118e3e7318061554d38258d44a3e38c52e37fafd8b2e73587495c66882bc69e447a0668a51892a497ec6663e84b474504b5cc3216695c0553b2b1f4fe4f25a9319a2c6ffb12b66326ace13ca6f10db8e091fd8d86bf5161ca5d98424d50305da42b274f6d70d71bf98aa4a34d)
(br 120
(pk 8 28 0x32b08753f77827caa464c5f3bd23de6a2fee7db3145ac54bfa2a3e018cdda76b12fc1d8d534f22288afb3d935af75b0169da3482df8548542d3f535ded991a957f1f528c5ae33ff3c9285c0b32feced76cc8a5fc697f78bdcbfa718aa5b353bb48a64c5fc6bdf0d738cc82ff90a7ea6efb1c4d89bca6699bf46d6d1934fddefe6befbb47f8d6389363ffca7a69449c52bdf02a8b8bbe44acc866b23fca53b0ada403535ff771072bec284615fcb8bf273209198bdae974997e56c850afe5fcfcdbef0fa9b13a8907d226de6fdd6d6d59c8597fae326ed47c4abada57b83a455388b529f953b32b2a2e427a689373b45a55957d94f37f8e05c6172a95fefb5)
(br 208
(pk 5 19 0x2a24f3c0365776c2c842b00dbf7e0382b1a199666a6be392e33053469b52269144e51)
(br 155
(pk 6 21 0x36662126b1fedd428064ba5108744d198c72e134e199b1849cc6d49b4fcc5dca3bce79e44ad7444be3df09f1c6b51)
(br 160
(pk 8 26 0x1f7e4728a3932af8d66e41df8fa35973fabfe41303a5341cff763fe095cf3af538a845186efcde24b9ff4894a6835fb010a8fe64371b582ba0a82b59158e47d63a3615986c19d8456ad147e9d826c720eed82159076fa355da4f4c4142b2f3660a7864af0ee450af963a157e6a9d93d092e41ebbc82cc4abf22bed8d3b6ff616b3b09b3bc5a657ca5fb5f7c11a579152856b86d14ab66c727a0c41cb915dac12795c8577a627afc5f3b6f998d9b1cbad2d5ded365056fd3b60908af367be032fc9e4db5f6627a52ffada0a498af624ba15a2d2152b9085642cc324c5e8295b00c6d15ec15d88ae483d31c84ebbbc73bfff)
(pk 9 31 0x2504bbf41a6c4e61944db3209edad5822a2ed9ef2277fcbf32c13595c5415427b05515da2f98e699eaf89c9b51ffe573d8cc720360937ba4db3e06ed3ffae3e856834a2f09538cc0547cbfcf2febe4a8fa6d93b1e453d95ddac117f34a2f3941b95eb39baa3af128e2562d7ff9473e9950947bf28ebf6bdd996ce6a5f89fbcef511ca0fc82facee7ca03e0197457895a22aef32df8fa423fa884d6a7ff06767d9ab756715ec177c66e89c841d054cb04f2dd4dbfbad82a9e0ac182ac53b15ebb499afbe65791dbaf767f12d2665273bf3cd41d1de12c3791b5765da98939b17cf217e6d2d97496e0ea3b5f2861b5678a65f6e8da4b47d7662fff5b4a794d9dbaeef48f199146b62c15135c4fbe276966f83a9533c968e159fcdf2709e6c91f0613b51aa8dfcb9f66a7b19a6ca6ef68bcace0eb9c57b05bf8ec2f7))))))
(br 109
(br 99
(pk 8 30 0xa681c9466d282bcc372d46c865d0afdb0a38a49370e0b894892e49b12173ea4335112bb4eec25580dee43e384423e69f8bc9b2725d84172a567daf17c4d0144eab77288a3eec70e85f073283349888eea20561a368371b66c19a2ff1280977cc150bd2c0734ad67a0e9b35924c25d00e1401a1e73ddda1500c2f225d41cf46109749a0e36a164e806c1657b96b4a512e8593d7ce739fccc24319811e25fce14031e90a3fc8b25e59e1c2f30893331350ed35f1e66684afe3c43fab6bdf92e54df92e3d9b59d07df)
(br 87
(br 145
(pk 8 24 0x2347777cb94c4ec546b3ca61b88b14c6a40bc389a24139eead0fbbd0ba222e1a09d710b90a8431ac7d7f1f1ac34c335656294e068705c8d5d14d0311c2a77a59d735dbedf89529d30854c30daff7cb3f6468f7a24a5d61a2512873930b11ca962269ac4e46eb9ab2894c4968f89a2735b1b0d4700a2854fe87d8dcfbecd62698a35292e99ae7c96b8605b2798b0b6cc4d35896289d8685b635dcd61d2a75d475731e4f2539330beab6341ca268e78ce9a0c3cfa941c4d46928be11d8c8a3bfd957a62742952877d8550fa154ca9d761633ed19e36bed8f31f5f35a14e58efd8a330048aedf7)
(pk 8 27 0x2157ecd7b9f133004499dcbcbf6a27396530cae416da5122815bf1790fd0e45aca0e5feb8bf3313a1daf56c653594bad76362ad6da67721fe3926722fb2b4ce22bd8da23864f564ccee5de2bc323f0559f4293649b191759d4150a8f8a8971562aac950bae00eb86e5ae1527ab8942aa563d6543e43392d6ba12be0ed36a45658866699aa0e6165f9a5324efc4ba1c64392c93bb04aff5c73ee24d8d4494895e38b50c2f19b190f38858ee72bc73b03529ca3163d34a6d59129a6a710989f8beb2f773acfa0a59dab39c265675e19a193f7bb9d7ed772565c4c7a539449aad74b3e4a1eebf14bb3b94d8a02aac4b2ecf5017b84a0a87769c91734cf54d340bf9e52ca43f2ef5e31a909eda24c554d76914a2c7fb49))
(br 93
(pk 9 35 0x1851b48f2ecf13ab2516f8a28b2c92cb7d4a503234c37bc4e51fb0574acfb423c65fb22ad20603d907aa930c2b6532add91470693c6e0fec1aca15d7de6d7ec842ebf0559d6fc3e53049a5965e6669f8c3f774fc4f1bcd8c31dd67d84a9d9289676fa87caf8dc1bcd9055ff070cc073eebe170059d49452cbcc66935f27886e57cfeb46d4bb91b35f153cfdc30d33492de70ee922bd8d378e18cfa5d5b1b42b414e40341ebe5aac84dab4d8fe2b63d7dcb968dc368a9fb1e86ec64f3556d365b84784b9f6be83e512f5f8737c25e65d532be2b7e18c96be83b3ca7529b6392f56a47a683730fc27328dc4d5806368c21d638d5ca9a1537d22d71068c319ecb7dae15f64930ddbec1229c5363341ea4229e57e36198435532e439440627d915b83a7e54a515e9a61fcd84ea6a6e36115353eac8293c9651150372233c72035b29b6bbb5becf43e33f7d3)
(pk 9 36 0x11b973640346c4fbe2ef65cb1e4313ab3e52be4b5a5dabeca5f09efcf01fbd16a494e586523f8654e3c2f88ec559c03f99a88d9eb2c39771a549a9c51f80aca30d8fcd67fb29ec8e2549ca1cf4731a532ed2bb8e449ca55db4ab452ff29bed8aa2c77387a1c46edf9743e4e837ca53249a986fddf87ac35e6df09656c7a35f6725e12dec9ed34393fdda4c2ffecf6f881f609ca9a498bcee60691fa0c9300c6e430c1455700d8a4a53784937c4d548e2f63a9a7a1ec15699e7ddf871d920efccf4a268e524f4874b12495f1e7289158e6cd34a6170e5bec237dab36437ca79aff2beb40112ec25e79fd97ea60c33ba8ecab9f78e639e1bf28e2a9a4eba1fe269beaeca2e76390c5d1c4bb064a725a94aec9e2c541466e76094d84bf2f249aa360dd262a1c98cf86e33b95be01a9a61fd011fef890d74f8e080595d1546c6d1e93a979b20e01eec88370bc8a81b0466b492a68368de5eb200edf04c8301d4837bf564d64b650a8bdf143ea6aed8fa676aac5f9c6a0686e836fcbb2b1d77ae15f01fd906f945ec573b5d0ea6acea0e49a15747a229ef7))))
(pk 7 16 0x4de799e92352f378efff3d894de579be4f8ed6e35cf80a57359289d7e44eda70542797cd046a5ff24b3cfe6adfd71afb845b6948a48cc950fab49367b4f3b5cbfa741ddadfbb1ef1c7f51)))))
(br 112
(br 145
(br 125
(pk 8 25 0x6acad9d23b35d44d43bf4c3251c42597cef62f50f5df49dab4d486a4872723a2f9898be3d2e435476d89d5c8ea1dac75291d0b14ee9b26d69ad4cdc6160eb9f35476a54cf8b69aa3db9a6343d88734170158b9dfe6be234951d3eb3407fccafedbc343ec8ed31c69aa3b14d70304d394eb7628d28347a61ae9ed5f0bfde6b51cd5b74798af37e9696f2ea47ea96d8a5f46addfa26b8806772b8ba4b75f0dfc801d325b4210db9121dad489ca27ee476d9af2ca6b2a34954e6635fd8ba67)
(br 123
(pk 8 32 0xfd5e27f358ebccc317d9ac56cca67bbb54ad5f62e61fbb178691e118fdde720e9ec953580a12d112b1d3523a75f335015a2ed51a3c129451269f6ef429bcd64e21685b718ab8d4851fbedeea4721bcca74e47c4ac3e4216a2fc68d6ba237bcf602bfe4f6691baf03ac4eb868676609fb18c3808f66acf6d23529a5d7b4731f2cf84759ca6f361a0393497792bee209be65759f6bdff72238f0ba5fc5c0cc8f1c3134eed359fc537d18a34df5ff9757c3dd2f0df6866bc631f279afe9af4bbf55f43a3e62c75e64fb7a9)
(br 169
(pk 5 17 0x3a80275d33f5a76ed78be8d00264eb0352394799bed470cd5c13e679d7c02a3bb6f7)
(br 115
(pk 7 21 0xc3f7868606328705cde61929ec964a74d0ddf604b16b9a9ad0e8f89a0ebb5af55fba34e59a21dae8fabe818870fcd7f351fd48d7f23449dc469bdafd4258a77111fe76f52191468f549df172ada587e72db4630cb74b26b2785c274a5bb17fd5205e8f14dde13b79ed526323c21d7c7a028675c377fd47beece64706f07f0c07547f551108cbb853ea76ed944f672efd161)
(pk 9 28 0x31a3c4ab44d40573e0bcbb37bdda37dba3ac2d2d7a358a6290a3f8aa6ee83bb49b711dd89de84a3dce93044759de62d47e4bebebe38ffcf29e77b51a4f31bb17bcc50e9bace612ef51afc5b73aa1d48f201d4e981ba6ed3211c74e3f28475257decc337a7ec8e3351e018f4e48664610c5c4f6efc7a88c461885b14d93d1f61475a44267461225acd3f92887d89bc8ef7a8f2b8c8835c5036476969b5e9f99a66fb4613ebb151ad62afc8471951e12537998aae82abe106a3ea2eb90f12dd0cf635eb909bcd42f986a9251bd88e34789f1e3cb5a7ed798a3a6aa34d0c5846294a69fbbda5e6331346193bfe6f4db5d47a353b35a3861ab6529aedd587e965de6f2546b5e308c9a8260b908f37a52d2d7a35df6c25e58f6788854c8dbc4827762a0e2fab3e514fddef3235fc8fb0cd4df47b5c0928857d678b15e18cb177a2da34ee7f379abccc38e85f79bb18d5995289acdf7)))))
(br 110
(br 123
(br 125
(pk 7 25 0xe48582b73fa6dff1ea8f20370fc8c43568531cd353a6fb1be7e7db5eff91d39af5706ec3f6127e6fa82b512a9d52c73925bf5a61c0df4ece8383725ead82fb30a1f2996f936fccd263abe7)
(pk 9 37 0x1391b4ba8b0496386b7549afc626ace7f4ec3336310a2c5294fd066a42e5b63b189cc44d4692af1db1079d675239ddaf474a5624db53295f79ecaeb7fb39ca2fea704bd7c0dff4d9cb1cd3f75243ec3f2af9d842763cd3ecc6b5b46a531d1e1f5a2c263a92f42630ccde29b6436939d8acd53aa4c262e4727ab755dd9b6273121b1d564128add8a8e9beb4a0ba663aa41943fb3098ed169b35573fea6992c4eff9865a06cc90c7f5146c6e216b71849d1d3f8bca30e699fa2773b1d6ea93142bb20d4fca24321fa9ac1c7ba3497eca6216c2e766989ce8228ebc4363c7461a75b805b6bddc81a57569a7ecd3166a7ab36d48eae1dead1fadcaeea82b9ea5188ca2a9308f4972f0bf9c2ffd10f485e650725f4de67bb1c012b9e7fa46e7726a3171da6a3c6d34ea55661eb0a0dc839b315a79ce7017451d47cb3ec219c72f1ab3135f6e5dc38612f0dd0e4e635110a94a5bab40c1d602fb39467392f8ca2275591c148d13945e6f7122dcc6a56f9))
(br 125
(pk 8 28 0x3f556fb7795c6611d052ae95b4a142967ca69e7217cc42f69f851a477fe0e4a5a87a53fea1442ff373484347aa44a9a8363e99a428b4cc2fe3ffea12741b2d01f238a3f49df1732c38fe3b84e994cd3c71574ad6e5362cc4b4e853798f9c12e73d21f6123437cd18b84e9fda30af0e77778cc1bc1d3f79b4c434e63987edc8075ba350351cd6b3a3e9fa3a5a8fcc78e633f93866a2a681bb080eb7a3c47cef31299701d524a8de9a7e5347ea56e741819f60be20da151916567596ac94fd9a60a4feb29b25f9)
(br 115
(pk 8 28 0xeacd4184b04eac183e616471e90e39c5d82f36d9b6c26960a14c20bb0fc7a9df5ca21a36fe4ecfe8328a5be2c2ab69199166ea3fa9a8e21a23d064750b144a71f9289a8d1f7eea754b9f5e7b66896c31c84848fd7fe10b123330a9cf626a358ea92566987033ac7d09d4ffa3ac2c11861f7b8c81b8d8875e56c9d3ff8b8c205a1c87f8f8442c75a77883ffd1dd5525af728f47984172f0a6caa2cd3d848c3ff277d45151efff9994c30e79c28d1ffb4a1cbc615af8939d51b34ad7b8ca2db9c9628f431a77d4887fe20cbf18c286870390e30e36120391b3d31ffe21a3884c2c67f43eda7630cb8a28fa1d6e7751cc301f4b5)
(br 173
(pk 5 14 0x152c732417489cd38baac5759e9a69016d3ea12753961f2ffb6d3735)
(br 109
(pk 9 24 0xd23d15b975b92da66c83cb8667a8303959510f79cd286853edc9a49b63f528a0d5633628dc8b6059d40595b7f0ccfe099b8d86747f93a7f0ce36b740d5941a150f86f9412aa26bd8f5219a9b56858b9cbae985ef77392c07870f52979aaddcd780ef76547d6ea68bca2b401f15e60d82cd0a8fa8f63acf85f4d558cca692f0e3d4290ce65242eec4f12b98e511dea4f48fc0d4d06e57535a3f6e71cf8d8e4b34698d4a3e51d251ea9ea278a9aa963946ac5142cf716f52e7d7b1e3a3f8ff8dca329a62a3d367f6bd1d2528e5e20dc6cd1af156efb27295885d4a36748d8b9c90b09310bc9c42c128bb87b1d06dceacb088b7675764b0be6c511bbeca9872cfc90122d80ccb8b88f4de60386336a928a1625a2d905e7312b602ca98713a8e6b26eadee51d784e5173c745666c6d63a1fa99)
(pk 8 28 0x2a54e254d62e990c23a8ec6db28b1cd22404a651e8f89a8d6325f718edb77e351e8731edcc4b3a1ea557765498feede5da8fc8e08ec6626ad7aac4e519f843a96994425b609f7534c78e9f9b74eee0261dafd2257fe701bbb0964741b4d3f3f8956a2704a89d69dc93f3234fbcc733539ffea63cfcfbdb28ff728f63511b3c76daa5d54c8eb5e33e72526327ab18fa67f29b14c547aad52ae1a63762db55b9c4e2e31236a58d579a3abff1d2166ac6a38a3d9f511474f131db1998f9d846db5e1ba5d1f5bb1dd8068eb45de2755b1ceaf663d39b7ee7f62e13f131907db2f))))))
(br 89
(br 125
(pk 8 20 0xea33b1743b2c4d469c4dedb02dfbcb09e7e3bde27b3a99ffe0ba6c11cf63f56c7ea2755b944f6573bb1787352df28cb972df38e10ede85a3a7713a99f18f2cb2d673dada0bb07bc43f41a575d7798a57d08e0da1f2066675a72b9dde597ec47606fb311982e8fed9b6f27d90e61bdbca9fab284cea1bb6c666736f1b093f21c6b5f60906b28cd8528f6f24a3cbb98714ef6f655b98ad41b8dfdef3655b9e1b5c7b1c1bab90ffa31c633a9)
(br 123
(pk 8 25 0x14424786de5f474124ec2c66302b48c51d739bd1bb6570049fc91bbbbd1a5ad7a3a5d69a7e187fb7fbce63b9ddede55d2002c36e1bd855fec05d8b75de7b35986ea8ea351f6337adc4fe6475b6e7a4734aa9fbd4b42363cec73f5bfdc616da356eea7ef9a91cdba3dee5769c511d6db0a3734c718f6d869c433cd23d8b1cf3ef232d3c8f613dec8ed24302ce6da60deb2698746cc2fd57cd264ffad3cb158e437cddea423617fdce13fd867cda4b4ab36ea05e9d1a316338bbd1f31e47a94a2eda4d3f2325b525fe26a8f439ac4edb7e906aa256f2555da57e96b0a7e0b8c34ef72f)
(br 109
(pk 8 30 0x14daa2fa146caec2ca0db4dd65d8ad230d014b30167543185c4615a77c74d7872abaa88b4c753ce5b85c549865e8f1f6ef0946a3aa3d2c95d1f40c059456eee06f2ec233a0aea8c4b8bb47b0b41c9d657517abe5a8ea0fa80b090da49c17b1b0d1cc7ee3b9858353f05d0319d0e43b0c5de328a310681669ca5b8e05c5ac246a47534673faa45e661fe8b602dce56c6301b08863f10ae8c24d10f528c75612735eb463ea4f64ab298646d78d7ba5)
(br 115
(pk 8 22 0x6b55b6cd3d8c2aa3379a9c9c6b1f2a74952328fa9d8e75277b9b6ef54a2da8e62516187185ee124677695bffd8c13e391c7c4d3bc9d8a55d1639d544dbc605ece1399b09b625a46121e702587347b4a28fb8f61202a3e5acd30d488569af91a9ceedb59deedff67fc87d7952d47f9adb62728894c5ef51d6eb398619c6c202e335774eaa9d205c4f4d09c4bdf5c514380b00b3271778a2b51b3a947e91875dde6bd5567fe7da3c5c1c60d2b198cd68e3ad5ef1b6c532717547d3730c4eef8d691e885eb887dc8d2547d0f5230ad2f)
(pk 9 30 0x78b44d663a68cd295b5a69fbabbd1fb5e268c2ef273bca21feee3093a7e4b9989a8fcbb94e3828cbe399cef5e25e51e3a30e681b9843347c6d76535a3a8fdaf1352a3497138cd1d623098c9525fbd28cdaf25d88035119d1a8eade8f09c27187b5aa2d9d66d1acd4744d1858a3f6bc8d4a171a98f4dd202e66c7ce096968ff712e75319b66a3a26848c4638d9a128effc6217016c2e747ed7a34a2f7db25c944ad34de363cefc8e2358e5d1fd71df1c4b4da90cd8d7885f06e07c82b551ca27f630cdbce2c27786e80d193563b4d8dd50519d48878191fa38ca59475d5b6b3e331c74d28dec5c94d59a6351f7095f38578751d8d1a6aea2faa4b69c40c479f801f61773f96b14e20db4b4dde331df1c0b36f751568ed3a7081d56131199bda50fed8276901b4448673f28ff77394e2ea9da6d45112bb62e696f73a7e5acd0b98d3f21097bb6dce97ec6d93b5e8737bddce8fd1a23bff55c709c2e19a8b4c5f33a3)))))
(br 82
(pk 9 31 0xd2f7633052a0e323306e4231f7ea699b9a71717614f7818a74708fa553972770606666a466a56d4756b75050962e5d57c33a4aa1712cec037512d38b7dd06c155b1fe21dd374b9698a066d98968cb1d06c2f8d555b149cea5ade752548f05c7f89d8f35b0556e7184ba4312eff0598b5f60324dce54c7e29d2a7e83945566fea30ee97706187ae0a110aa90ca67dd4c29a4ab4a373afb9f78b9661f8c5df526163a9b0e4b99c3056953f13535babdea90c6d62eb894c1aba6192a5fc7de95547e512759685629ae8dac80b51e7561c6256b985acc54ba3fef1aea943cbb014774c46d66eca930b894dc72b3ee6cc4ef73318d0d2987ac2ee43e83b4bdc1346c96cb25d0a9a7f3b864ff5d8ce863b9c51d429444ad592790c42c230b4cd3d754e363897dd0f93a4b62a36cb01952628de72e8e247d2b15a5404669f90d3585ea96cf9c4bee272a5846ba69af8e515a3ef9c5e270bf91dc97424eb1743a6ec657cb5754e7f6e9abfe357393ac67f3d2a547bcd3f637d8be0b9458fd4d257fec0651e4698d59c58a3bd4e98fea3cde43b52bec743d39f7e4755361418c38a4e539bccec8e3b)
(br 68
(pk 9 27 0xb7a9179d44bd4a95806c5fcb9f469f1fdc625d6e072710aaa8ef346c036ebf4ce89719693adbf9550946b74be8710a15a9523fc97aac551c17e5c9d20d13a360dc060b9ab758a43610cfc50eba7ebc84a79d44f1d109890d56712a6ee76f727e206a3d5abe437da1ff5548b64fe735f96f8bc8e32e55b9de47679d722d95f1378ea11dfc89ec4ba4dcbc9d7697611fabb77b15a67f0ef5e9701d9a6102c2f2ed8bcfb8eafd65989c57633b566b1a45b4ba341d38d48aa5577614fde655a0d474fceedb539788b7572e3cd34ff0be3f3c8bf9deefb7c4bb254c433a56cee3ffe2d3779ce8c62c24b287f5275308bd1f90df1fd1846b56ead36d8cd4e7b4fdcef31de34a1ec4e61bf54779b1495c67e89e778e3096ffaa26bc558bb4e970391f99a91df6d77c53b6295b41a2da52dea42fb109c2ecadeee76394568f3fd6d95da466c162e5b8678e8eb34944352d74ffa8d6ed0e338c269fd54a52db62ff669c52a6ed8bb1aa50c1b19d6e65c14370940d8e39ccd84dba56a71395d673bd745d2167ba8f518cfd19525e27e2561ea5719b1c5eafd3420d6154b6da46b6597c3bc7f8e7ebae321d2ec75120e671d825fa467533f16f)
(br 105
(pk 0 0 0x0)
(br 61
(pk 9 32 0x147832e99769e30bc9c0593a1e86ec26be34f0f39af13ae8cf97fc27751476125fce347e8ea52db697ba34c68fcc3a9aa179e50b55a67143ed2004c957fe19305f280cead42161753505d3f46e5885972384ea6aed377c5ff3a998709f97bfe3fd4cfb07189c868551cd48350ecb3b0bc2ff753552e76eb2d54ee71193522d85ff4a471c5941bc77c8c99dcef6aa382e9f9e69a65a731f38c391ca3e34762aa9984ff8921dedaf291f1948e6361ef2a58f4c669f89519b1a7fce09f72abe2ed7795348e77790ed3f738ccf673b089d3d89ad8e0293abb77b23a8e8361414efa93531c55ea75424f615d977ca80995d54045d0d80ceacb00d1965e6e54953dfa4a9d3005c6d325dad1d28b486197c751d56bfc2141f7cec9777a8e5127a155f62fff34d55a49d42861f2270938aafa91b43439d70485dd7fcf3766b4d0c3d71463712e878a36876562b480a576eb1cc8276c2fb145eab2797f89dba6a0bfc442c72ad471789ca2c2a97c442abde28b5fd0bd8e33efae7904f56bcc59a8d17b6da6717bb14f264ce193dff4eb94b3ec235cb5d8bc676f)
(pk 8 27 0x25c4eb7972cf54c42717eac27513b704ed038c235f6b05c4b7c5d1df29d8c3de3065c9d00cd63fc1b27a1cd5bacb4717748af8af8a34976cca56713fbbcedc13299023f198c06633fd3b439d58d3d6e17f1735a903fd4f95bada30b197cabf105d0e8d9762edd27944d62d82897fca8ef89ab4891876c79615a54945a5b335a1cd58b8ef70c50adc43a53bb09a8845e61c61fcbe34a91230a8997dc873dfae390e51c5cc5cfe13f1fd))))))))
(br 102
(br 123
(br 109
(pk 9 31 0x18b52716921aadce6b47ef73fafc7f18d1e570e2074dcb89a4dbf90cbcc587c6d5b92e09d5315171871f52185df1dee5495237bf11f6bc5f03d7da5c87a674ab8b0737e535b95da6afaa9acbfc74bb48a97f167f851fcef55895e32be08c1ae49757c6750e87da68fd4bc2e747e53555589747e450166cdf5a6abc61c66d0ed35b7ec137e21abe6d18fbe2c976b697ba50be9b186a9c4073592ab755bdd8e8b498159777bdd8eb71f4978545afda87a47efe4dd49526747205aa98ad439bff71862c7397e0aac6b8eb44529adc71a91df14c4abbf638ef772562badb07198c49a596cab871fd2e151eb52a85c6372aa6157465ba0e0e1078ca6a3e6caeab016c75adadda5826b1fe8fcb51660cb805c06805a549326c8ac2c8f92bde0bb34d6b75f81c4b0e12efdee94b1e256cc8a57c6b700557af21c4b9b4b90e0724da4b424c7a6c7a920d6e55c7f0713c5ce1e8dc4a26b0918557ed326f495b5b8ff7f223957dde301ef23497f30e81d02b16a48d530c63448af8681d6b20fa29a4248b9e1cb1454388a874d29d41cb483225361a6b7e3bf19a91e892e8d0efa714d76e12b1b1f5f61d9)
(br 116
(pk 8 26 0x28f2d191ff43d49539e8fc712f9ad4e219dd845e30e34dbdc54b8d1e17f3b91bc5f6cc58e457f6ddeab1796a6f4efe1f7fd4bb40748f01f179b2c26f2a42e971c68f22addee6c9f4a9e755b1d1694c28eaa03529fb4f48e46fa2a61ff56082aa62f73aada537071b6433591547e9b9caeab31e38fa69e924cc294a5c077fdd488b5b6e77b8fa949852e03d518f0e724990ca6ab31e093c52cd552917dd52e8501dff37a3)
(pk 9 30 0x366fc24e958959166c6cced178d8e6ce2885a2c940b3ad48232570a42e21ebfaab5085b50d885ea6ccd95b05997f9fd4060e217655f1ea749606d565c42642167632a953aad9ec76a27609bab5467f4dab28392f4d822df4dc8943eec929c52ba2cc242eef9a5232d51a4bbf757d86d9b3792ed8d60e35647533598bde557f365a68cc52f63b04a9722a30afd6e81a6d3f51ee705deed2c78312aa58ac15ba9c8d069fb4ce5eeab63ffc152fca5661db565ce45e3897dc0d996a4a407c53960ad0b455890c972195222a2dadf5e447ad3ad522dc2a1c431af214d89707a2057476efc43b3e39f710e9bbf5b9151a1716fb7a4637352abd33ddce7f51f23c21efc948a6b46a3f459ff4d8d826173a15294ba334ffc0ea2b78e89edffd331823c17469154acd6c350737ae1aa5cedb4b9871c6ce37b92a352ec724cad9880e833e91)))
(br 111
(br 110
(pk 8 27 0x136d31fe3e97e5fe9ed97fee4dcb866fe42ffc1562e7b4de3937291ff4887dde073fbff8c8526a6e2a838fe8bb493ac3f69a521256ca6d7a6e8e34e6c9b7f35a3f02b0b07c47d85afd6e94c1e3a1640a9376c85a40429b06330dd8fa64d6c8e6e1fe14da54b1cff8235f36adb171480d1e5cc74b7fda5c8733700e6bd36152ee719918fe3730b4baef88d0a03a4c51c553b47e49947d79ff7f258b3a2a6151e6dbe214962aebae0fa2aaca6f070d81ba6f3696c6395b48f1f56e634705d840b99a1646d26cc205981a0d841c2b0862ebecd9be92e1b25ea442b08dc0d9996f1fb5e606ef90a9bb6d47d31beff01ad234efa375252f0b6d8ea38ff4b91adc6d0164dc2cecc7691b47f8368525e8e7f2163f1520cb7a38d78e3369ffe526d94c2c754add7e49ad)
(br 166
(pk 8 21 0x4bc6a5668cefb1931d6375ea3b2b7b8154ab17c6621199efa6c36e6d2fd59ecad6edf4b1173fc8fceb3643f1fedf350e822ed787466cf463fd364b836b82a6e99d2b68328e6bb73340e20d6f8c3a1af4676338df9725cd89b634b2556fd4a3b3c7fa0cfe03ad2ddab098cb71c369a60ccad188edcf38e33fcb4cfe02c54f2a615b60df3953b2d31cca04f1e34c2df31cfa5c3c1b3620e375e46b51afef43fa9)
(br 173
(pk 7 29 0x11a4b3ef5e5ff2e4b3ebebff9977c58e6adf0566d29c617d3403e99073b00e1577e9a937da7feea0ac0c6715336b463f5c7b298b3d476d9ac0ee85dbe1affbbd6d66a2db05945e9b25005b7a399aef3ffbe7f609da658f929ad858bfc970e76ea65638c7fc0aed7531664a6b1784a057b18892be785e5a3de798a4c075db8cbec2f7)
(pk 9 33 0x1854763b17153b58c8695d9e453193a49a2dacee7cf6ca2695dcff6eaef31ccde612758d187345e0171899f05c47def317a01a32ee5fe63611ff7c0592f360ab512c49dab74d849aa345f137ecb73326fa92f96a483aa7fe31b0a47b35a6ca8d21a8fb588dc68fda6ea335bb118d1e23f702e3bd4e9329bf36c73fb4d1af7db722dd8da68fdb6f76963b9317c67654ad3fe25f292ff1791fd1b74f2e79c2f94d842f6a7928f3369bef1807729a8db2e9480e60a325bde5b017a3d3f699ed037c407228c25fd44de312b16c4d67a369c3339d1854cae749e6337d983da35e8fbce6f288f9cfb79b3da661236279ca4975e2f89076740b523ff2e7b57cd7fd80503a3e6a47f18e4cca57d45341ca44b8af998cf6cf115060575357c40f8eb2da8f05d84d629fb99fb7de0a3e0d3b72977692a53612d7b98b5e8da39de6525e8ec20a81c451780f87e653300b292a4da0a8dba5ba4bf51863f1852951dda32caead2a60dfde0e9453894e9980987c91fc5b0fad4cda3e302b52d351d1fb3424da19bcb5a529f1cc7570940cf854a657a91b51fb3424d7a56f4d))))
(br 116
(pk 8 34 0x3588b88bcef6cca2ac554c3b752cc193d30abbe0c1b1f52eea41ef80bc7ea935b5f9596f8c1d0cd8cd78f7e2195247d6f7e43e3a0f9478164f131cc787091531b1f074c9df56f9a60d9ad3f7bfc4d3ff80e972235c3a8f005d74c5f6329bbcaeab6fbfec1534de03a5c7d229a753b25fb650b42805b045d56d0ee4c754afc071f5562fb65685d396e8c56f0e56c8ba6716642cb45f37a15bee78b2fcde67460dd7ec2d74d9c55f)
(br 109
(br 87
(br 202
(pk 8 22 0x77c3a0cd6cac962579c232d98d7fee5a22e1149a2da0e9b7f2ffe22990e8d5f39ca2d114509547a335d599ebf7c589576e77b175c32ef4288dfc41cdb8ab713b2cc9b1515b2223870367f43855a9071dd17091101557834acbbd68c5ed014457ecd1ec3a4aa356e451fe07a91fc01f659aed31a3d9e872595a452145445ae77a5a8e6b4fd5cc502b2f292dad71211e74282b5f0568f651ea8e6b7baacbcd93911678549522addae2545eb7bf20c9e22ee28471798b47aadda36d49ad2457259ab6160284bec2380509d7394fcc56e5351f4d)
(pk 9 27 0x9736574975b877bf51ea91252ecb1ece85ffb7392e59fd935b1d78a7ea02fb17e5ece9b46b51d69cea6e292e662560685f4e92e6a4ac45c36c28be42ebb641b2e8a85f0a9ce31ecbed2a2d834b42b674bb366c8a6ec9eddebf09b3ef763981a17ccd2cd8b8f167dce41cba2dbada78a300e3d24d95a3e970930344ac87e449717444e2b71535b1c3ff1e5368ef8b291c3845d7464e785c13ecc0d632d6b84752606a809aa2c66bf1697bed4d4f141ca3e563b9148e1b802818ffde0b9edeea56e7179162a9e235e57d8ccc0d12baf8606aa65c45494b64be33e5fe32cdfd95f1fe02d268b18b52048099ad1268098b3d16e403c38c0dc13149a1aad17d82490bf47a2c606d5a59a1f0683d5a96d5f0be0e1ebba2c4d6099d3ad88f9981cd4fe8b4e92e2eb91ea1c8aca8c634d1c8bec17c45e7f41d16978529bae1cef74b683433afa0f2ec67c9d00e5e454b33119d6089a24c5e7a850be9a5375d178c3ea14858b4d8a98c3fc5b24d1fcd80b092329))
(br 99
(pk 8 27 0x3365558932746eb3ac738a9aed4b974c054d3ba0ec3f430a85e874d05c057d95d6e6bb08870fb2b1cd7b3bdda624e0e27764d9df35d742f490bdbf7e59cc358578ace97f855f6f70179c0e80fa1f25c6eeb67df68972fdf534aeabf38510b0361e8dd5950121ab6babe981a4e9b36744d978a85ed466b41bb285507249566fb7d65249995d789574d35e866d25c25b9714d8a935d76bcd0636a7e83a1f274b3b96cf86e17d0fd7e168dd072ebec93ce216ac998d342c88670ec11c4374b98d5c54972b92a9aab25bd90aebd173ecd9558becf9725c9d18a5d5b6135d0c4ed1dcef725efc30dfb5d477ba0e5e558be9a7698db2adbdd9ebc497fb3d8da94492587c432fc95aff7e6179a8d65c6d5b928f4b7a68bec15a4afabf25f7caeca675f)
(br 91
(pk 6 21 0x115595225872e929ddc88bada1c6ec16c8e224c7ee049ed580763ed31e2c1b71907af439abe271bf4606dd123e67688526df4225e41efabe85)
(br 71
(pk 8 26 0xba5c85aeafaa0260692d068701dbe21a7a720e2f08dd6e85b37d977d8077df995747b1cd957318af6ec7a688657178f5247f1f5cf808364324cb96a0d1fa0f8bc56d81a30f8456cfe371acffef19d747f20e5d3a01ccc1ea490e1f1bf062bdb92f822af7080d7d8cddec349317a0d6f2e6bd350fb08973ef5b134071bebae72189a8b1509e32efe656a10b97419fd828b839162fad1a80e7f72842be56fab2679871cfb6bedcc787c2a778dc2fa746fa7403f0b64be55649741c95089d738c43821f5b26d107b20dd171f5be83a6c97250dd84214a6687c8338d34a690a1eb26533ac7392755ba9)
(pk 9 27 0x4b96a8e02cb4cd197effce0abb8b48ece19cfc3f91f70888b81cc3565ffc59481b52adde63615358bb219bdf044ba1d95528d5c06e5d6e87c71bf2fd258ac721fbcdf4974506e942fad7857437d639c47f86d0e0388c6e87d087f0aeba86a0660696a9a4942ec9b2df42a4ea1f19f988b99c1142cae22f0f90c0dc8bbfb658e874ba32cf6e0dfcc87f28450ad90dc96577bb7d067c21fa563fad06c6e430168721c89a88c1b80e62ecbfb1c84e32d8feb5b6fa33a4c08adc67651b9be9d6115ccd8a42daf4a54d249af45c4b98487e42dbf5633a1f2ff5350bde0e37d534c21525242972d0a8dc873651cb4c515b1b95e5c5d6fa219b16a747119a494724c1387ca562a124b6fc07431769af72f0c0d9202634b91486c756c9215628ceb735534333146e08f6e4306f8e23c3f45c332563692e22c501f1352c9fc9d24857ccc73bbcd478b41ba30a9841ba122d48369fa9aae2be57bb9)))))
(br 71
(pk 0 0 0x0)
(br 173
(pk 4 10 0xea45b61b91738b4bdcbacf2d)
(br 81
(pk 7 29 0x18a2dd861d56dfbf4b9b74e8d22b9cdfc7276ae6710c03fb6c117d0a9dad6337e8ef89d7287d394ee1f3aca4bf39d26db490dfd0624a2cd5c471396fa2cb46e19cd5ba728b603e56d4e836563d476338be21b0aa31b77fa6429b)
(br 165
(pk 6 21 0x1dd0ec7679245fef2182a6619aabe9b684783631bfd5867940cca3f7e347e450e2f82ecf28ec5566399f9cab6a3fb29a847573c35aea7a1fc673d24afd06714395cd5b2a6fb)
(br 167
(pk 7 23 0x17e8b6c89a0387a5f3112e8b6868b27685be20391419961c49ea7112ed4ce8c10b3d4633b49c46e8681bbd835ba3680e2f96a76852163bab2a0d473888dab4cdd0702262412bedb1c25db636382671d160b751a146d1fe2fbb5be6ba69b)
(br 151
(pk 5 17 0xdbdf8d54914de2fb188fdb324f38c99fe6d9e62b1dfa0e5ff531749c4d6f751eed)
(br 91
(pk 7 26 0x6335a8f3fa9f180ecd469fcc752a3dc98bada32a44827bde654e931fb8ff04ed8cecf17d363bb5085bc6c719d1270e6dca51a8321df104cfea3b6c9449c51877916282faf54969fc1d6375b259c734c76a9b67bcc7fb750b7e09336f5e8f8af067f4609ef2a735e645a5362fb3c7fbb50a6a84f6df)
(br 143
(pk 7 28 0x535f92a5701567d2c968e722df6e99b0b3b9cf8d0aed755b9ed9ea3c7fc6bf39f34d9d1e5324dff75b22e1d297c4884baa0cb4a3d7e51f950fee712fcce19d7ed4bfcf33d8f1c62490ceeeeb6e8cbf256325567cae77769ed9eb742baa8f0d8457ec64a85679ed47adfcc4d919f93fa7)
(pk 9 27 0x10fe38ce4a9f9ea0e6283c51a3ca6af08671817ef16e39c5476e9e8ce66fb523f3819b1998494711f9db24a8d0a713d39f2a0eb39ed8e0110e4bce33b2a6d07389e91423b1cccae198c9c59e8b35228cec74da0e2afb6ca9867a68964678efb3162ace83db9ce04722cd3517ccd367119cf653a3c7c48611ca0382266d908e2a7ac711ad4da0e713539a90c8eee65439fd7fcedd4673e098f3f41969c4d45a9da1dbee47fa689272834994d38eca6d0745e908d3846c74953495a5b2c6c162a6cb42a72a96511ea0dce733634b6535ba9d52df769955cf6a3d9e71f33011df1cdf0f5ab3c3735f0e63ccf7e17dff439c4d7b501f0dc85a532e308d3833532376b3c8ac6a745bbc27e20dfb31135bb400e325438bebf45b38a37994e8ff71a49d8dc339c833e8c6a7112230b334ca43390c072554b0536152d41fa87af89fd074ec86832d2210fa51a0f9422429ef9a1)))))))))))))
(br 97
(br 115
(br 145
(pk 9 27 0x537680a41629bdf61b88a259e21f306f1d2dbae10a99ee249d1c347c92d737ebe00da5afe4f28b66bea5962a3a72410dc0132428f405196babf9e23e64a78b9a52962e3245d5ffb2ae99fbf129003a6fc164f729bcef1048c509358f402ab63fdcde11c4bb3827cfa8c7f9886ac9d62e45cab8388b9957c8ff5a904851c5eaf74b3817bf34b1e59d4de68d54b0c120b2cf2a0689ac5ea55d33e43fbb6e59c6b67bb58bfba3187fe612c02d7efd1d6299db2bef729bcdb68069568e9cea475fca7a5e66f76a3e0db5ef2cd2bf8f61a3d63f72bf52dd214031e8ff769bea5d0846bface8f9bfdd835babc4d22392acd6bd6e271ec0cc74ec5c640504ed9a51d1e59c2441f6dae370f12ce1b814db59c4740cd1c79b7e1a99f16b792c9d46ea659c37c3f26ff67db450a606a01a047a06c7de246d87fba05964711dab3259e1f06e84b3a361)
(br 110
(br 222
(pk 7 22 0x73e22db18f9ffcd7d9ac695117fd1ee7135af66fb98d16d2895cfb660f518347aac85b64acd3dcdc51ec7c3538e7fcbae399a51d70c53ea4db59f6f8949d2c9578cdf63a3a125331d59fe31e722c6545d58430e33ef1c0e98a9bcc51128a723fda2417fd1f63b1b17f728f6723af618a7a53dcbca3d8f4e312684f9a8d6bc43ce46b1d4d5)
(br 209
(pk 7 23 0x36d0643614b87ac466f31789c6b0b93d8a2c9d28eaa4edfb35ff35bdc21bf7f228c31d6399a3fb5e3e7c626b5a55a898e134c322aa456c23b35e6c79f255318ea8950ebc6befbff1a4a4d639c068433ee87c3df3f26db781519a15554786e644331ff87fc5aac41d57f3cfdd838b88d91a7d35854ff55ff798b7dc2b5650e3d21bcf5)
(br 196
(pk 8 20 0x28bf80b4587f945536ef2d78cd536b72d91fbf25c8f89af2d79ff07cf22b1ff0b116ea60c28ebea99a4e13b15287fb151f6689c2585a2c5e4b472fe8f31066ab613f9ecc5c4897c5fca0619f992aa98cc5a5e6a3e8ef76b2dd1d2cf8e8b6f754928d747b344e830ba79844e438b98411ead9ac50304b1751108cdfcab6b89d2cc1907ea21db14443e4f612ebe62110d5d9c6fa3f7ea3d88f13580af122a0d8cbc15b630779a06f72fdae6e6692f8b8a2ffbf8ce93c63be15d513cc7df6ff135065f97d185442e2dea57e1470b7f55d78c263c7c26b5a8f3121e2e8fcf8f3478bd8d8ecd05d7e4a278d)
(pk 8 24 0xb7ff9b64351e2f10cff32df41aa8375ad21ac02612737e358c45b664e85c7f96e13b0f9549a601a8d7fcf29da35376fa113e8f184856843af832de8ec66fb2ec17fd843706c3b42a942a520f1b39b7ae30cdce4ffa2e2187c6bd2f7799a4fffbb05b68d5bf50590c9074272ea27e0d319fe56d1a13b198a37fe5a7530bfea3590376b82cb198ba8a34056d8362a60d7e5ac65e7b09e8e7faa0166b10ebd2a2cc24d9b19525ee72ae3e2fa5116f8096ea2157d9ec8a919fe7cd99387fe398ee7548be0f8c7b754eb8c48a0b89d8454b113b1b1c870ba349a1fe63160497aae165b9896eadb0166bfe26b64e1553b198cc6368f35eaa96f1))))
(br 96
(pk 8 30 0x18b96bc84aadc83e64affa3aa7308cd8edbcf678cdb6ab61a32695f6fdda15229051d25134010933d898f1f8c36e3d6b1048ef97fd6d53a6e7fd6a5b21d893894f9c60f6ad0f86ec10902fb6b3a33170c7f36de2e2f38e78661c96cb45e4ec633e3ab3be43d15256632528c3b6911d5a9c260bdff43dd1092f8d6d6e854829b99e6456c7fffc8e8e4dc15ee89bca57ea3a12fc6e213d09c61dfbffa4bfa73c8ed3c9b92e6bb0d5b48c23721608f46bc5317db3c2667921098ff9989c24f7ab461e8666132e4196123dd51)
(br 166
(br 54
(pk 8 28 0x3c93cb51f8ff7d89efe4ec9c3d754b90c9609a76fb33a720178b8861c923f8b52c8642099aeaf9bc7b1b25e5b0feb66e63fb980b6d1b492da787613a5b54ab1b39438f4a3f48b518764f16e0d62e017e49598bbca5c8c8556e3be4b9c454247cb6c5d561557cd60d826424b45b27a1d2cd8b353b47ec1a7f0ace3ba0aa765adfe09b0b09d85bfb3cdd6b1ad2c5a05812fe926e86e46e202ceda4163aaf5cc5e1c9ea23fb7c472e4a3ff1e7b4abe56d8eb76562704c2b611ec67d91d2da5cc4a230eba76151ff74274e92b34ddc66dc38b6ac1593a09a369f47)
(pk 9 33 0x2a462017d53bbe4904c863d00b123b7d223d8a59c8364b70e3fc4f21c6c2b0713c5619d27d1c5551d8a0350ec7ba6fa104b276a90a8fbeacb4b2b24f913f08f051e6e43bed249839540b63611ef256c7fcb92d9ba9efb4392544d21528a5d0f8b8a244793c05a1c864962f3b147df406ba8bc8df202d8b92537c1a6f9e525bafe6fad144dd3951e1d9e4960d183569250e4f02d8de4c919ae51e51ff60d8ddfb1010ceb8b7a891c05902d9e1ef9105ae9223966a21584eb7544a67f3c92c8e674dd1e8ce80b96c6ea5d16d9e33a02de544aab52c3d6e8a84b146372dabe24760d1e85602c867f00bf2a395b4f00b35e15b9f13abedd4f2f168a2674617f1393ba3c9dcb325fc82e626b0ac618162fc5cdd79c67911ee848e15a7a36a392e1d1721c30cca1dbaa2ea0ca1da5460e25ccab64bbf837462cea52adf933e34613ce90992c95bc641da4bcd772259079bb4ef8f27a976476ba171))
(pk 9 27 0x55ba84fa3acec5cc6dbb72ae1ca259fa89d84b6890a3573da4c7f318fb8df7f22da78ff7b9acbc622f4a1789f6d7998cbed49ba21df8d0b6b14f1549ec58a02b08c7dc4fe728f30d1c328a6beac62929709e27b0aacbcaba3b147b62e0509012c587a8b397e7b4a3af763805512af6f5c277af061585fff3165cabdd24b17c1a54aac665306dd43262541d56151ec74b8a7472afdc0da128f84d709ae06b7547a7b149202ce2d2c5d0e3262efadc33ce3363ba944546118ebbc30919a592716f8259d04c2f1bb88e284d749229838b98bcb9d77c66308492a59298cd47924d72fabe60e31d52d3aedb20ccca6de556d80099313a8e052284b6eabc331732c21eccf99bcc7ac8a388fa461a73ccc3330a2635567cb56709564def3dd1afa59e9cc68f1ec0579b6c7ad32c86609aab6d4862ea3aeeaf212aca6e8d538f7ddce37f489daa972ae0d1861f66ab251192aee8a251fbecd5650e5b8b9bec754a8f66a1d592df26db89375519b35591979750ace292171bed29635ea6a9ad4e69a3ce2dd564787478c938f5ce877b979baaaeacf51de4fe5a9baa4059c52b923)))))
(br 125
(br 114
(pk 9 28 0x210dcb3d59055921bf34f3443f61ac8744de4ba47768d7cecf1ad595b814e75d474bfea7b09cf241bf5e28198fd973d597f2c8c449ce7399e2e92af655f1340576855f6b7668473d89c67a56737a3a8b35ab9ce6f532acc1e739f19ecbfea535153916c2f32fcd2af8164cd67799e18f552fb5d175f7d4d29b7fd0add13a06eb5656714f0d1f533655c2ed7cfbeac2a7237117f5f69bc26f59c86aa427c6a77387399b58d7567b28a9d529e2fb317150dc00ebc8483b08b3ed6c6fb6bf0fd1d28f57299ceacaa4aed359cc38a45f9990d605211a347897858a66fd800fda2e4b2b94dda69e79ec271ff358b9eccc4b37e2294bfa67c05e8f3d94ecf98bc585dbf3fa2cd3d9756794cf76e0955c7469947d7de1acfdfa2c134759e5134d0ab25725cd87d2ce823a2f36c23cc312b5648c4584425d6f11632125d04e2bc20090ec37e573d9bca2629880a83e26bb59e8e947b16dd1667e997ed67b3794cae4ba47838c269a1a702b67849b2bb7e224a0cc0ecf91d8b04c516f0c99b7c7f633df3db)
(br 93
(pk 5 18 0x3fece6dfb1945526cd9d8eb3a6f1904f3a1f0f5b6c2455f2beba69cf)
(br 116
(pk 8 25 0xbb0eacb9d0affa2e12028d674de9b1beba7d16947cdd7c5a46921181ba80262128328f9bbf08a8846a4b3b8a4d88947b5b04ae172fdcede632acac8dd1d228cd31122c96ed99e5666f1c9b2eefe917fa5c479afb1dc82336bf06ee58edb6eb7dff0a9c50f071ca0e6f5384c4ecb5674a64938c7da53659eb20dd5cbf6f23e44c6fe69c52fccc7162e753c597e169398d8e3737d7c133941d0fb7dce2246c26d9c52fb220f6c455243b8b197fe44934dce4554b19138b765d82139f47fcf0c5dbbf549c4976322d5904374776471c72d12f7e3cedc6359db76a3a79e29bda58c23ce5fe3985445f1ac7fb67fe5fbcb4cc44eb753985cf9ad0ed27f17dcedd8b055a5c99)
(pk 9 28 0x45fc53756fb08e7c4cc97b3a59d85348dce433633d39c025484aa2ca600a2f2fe62579bd95c57559ac132586ed3479161987352ceae9b564924b39c76ff90acc3dfbec496aff92d1d298548a62d495cbfa3cd347630dd4f9a73b7b6c2889674907d3f287ab43e1452921fcd6b299995ca3ea4f38aa71576d5f94d0fb1e39e6b21acc9bdff1fd8e8fe70afa683b15cf6728e81800e11e1e84eae8bb7d2c8cfc892a629e4743e6f4623be4b3f674ae416bc2a6ff32fd479ed4e33b6444679ab41f34d1ed3564df43751caedb1cedb3dd1eff9ac3111c4d7035ce4af8d5924aea9222baada88b34e0decef3123cecb9d8c19b4f94a58d590defd473ce3a9db79e1af9d67529015ff3d9ab1eafb188e994a4f75657e8ec50891a5924a5ce25aaf8c9bcd55c33b6c20c95d5f45b4b9fc9a63754b75be63ad007ea58f24acea3a8fd92bede79462afcbec3709696fb4dba368f4de00986fdb6ba11a0e9b6eb196df9cb4c7224cda8f2d7fdbe6fd2d96df5))))
(br 111
(br 110
(br 160
(pk 5 20 0x41a5b616e779b4c1b0158ec5f18d17fb68c071b4e356ed72b612bf40c172d)
(br 165
(pk 8 23 0x12b28f6b2b64a4eafc4ba0e5b4a4adf3ecd22b117d0c4a3d5b2064d0af6c453fb598ecf365b4adb5c26a50068276b5a4d89a47eda6b46c2e31cb8c76c5f6dcb72d2cf8cff01713cba8a3a4d8d7fb2b9a8cca60bba93a159edff4d89d456e5b8e47cdfea3e5c88f25475a215acecd18ef82b4f275362f3f9a8d76e6b9061ffbfeda4e989bf859a2d61ff9a63e23c6bbf25c7473175c329ba9093af0a9d67b692ad16f9ae3adcc44d5f92a8f66a3f49)
(pk 9 35 0x28e0145c3236974ecb64ed5b4196911e0af34dfc5c7f8fba3ce58b202bcc241673666934517f3589e976c82b382a8d4da5c9b0927bfa3f4722da8f30c956766b1e2cff6d62f46a56fcf6452f162eea6b5fe32fd24d2c6455e211ca67b1798998b685c86986248242ffb7d1f622f7c56778466d789ac6d135b340acd63fc4e9066e8f5b4fe8314d45e1798ad9ad672117b3482f88d78c67f6049fe8f618d7af134138b29e09d51627ff5e7f59c4d66c7466b128f467f0e8126b51491ad8e9c5feda156d1fed79ca5d281d8d0631a5e12cd53be2d789a4bb31ad1f45f73ccfe8d05345c067f7994547ed8919ffb12006f345e01a4ddf89fa501ac78f7c5cfe8c01b93edac15afd67c5e6a492792b01153ccff8c17b483602cb99f386347ab24159d0ac17fcfe51cbe9ad8c92333da36dc35cd311897847095ba3a45631ad6f473d92eb8a20b98c61b18cdff135675b82ff78b8a2f65b54cc5d8efd47c7)))
(br 166
(pk 9 31 0x9edf13dbf470057ded89b364df5216ce1840ab3945acfb533aca4386663a99e926fdceb8d8e26f1ea4626113cb50615752d63cfe00a5185acf093800a562ec66c4f37e0d1936d481bec9563fc3699baa2f3db184c3734cc4a4ccdb27a5d20ce5c5ec7bc2635959c4f1f5bec5d2e33f70c2d3eb8cdd4db19364f617918efbce8ec73ed8ea70116d1444e0b76c2ecd9b22db365fed0304a6c0a0043ac2b3ab263d538c0ad842567565a65ad7b751bd4b397bc36920bcd8ef7d725cdf7b92e1d4dd6d0a92e6ccfc760d2cead31f4936c45180684a49be49357969a6d675527b944c3ae40ccc1e22a28ee84981b482e83699a93adf09029ee37374d76c33c751dc80bd37d588962a7f356bed80af2f0cbfc82b389db0b589fa456ccccf4afa926d84e99b6a2351981d492884fb9cfd499f8e27d1e0e09c5edd20abec795b62e36b5d671ad4569fc271be98baea06a4049b833f82ccc8f4789a972b6464d93edace4dd1ca3a8b090621668e517962efe02d5f0ad364b4f137bae49b27fb92ec351d66a525af2277c4a2d730f53e24651d228b3d1af8a3f138ce80a1394717491472cfeeb0e334da85ec5ea42d256a71d17)
(pk 9 30 0x23ec68f474fb09afb43718c5ec630331a2b09b79e6dad6cc92f3468db1ac1710dc6632e8e827dbdf25fcacec24972228c302ff6156db4dca3a6396cffad1cd6567c769127dc517bb1f9c331898424f6276bcd7cba8f17c19b0e367a3a6da78eb4789a0e917dc47c9ed7a346627dd6317d9ef3474c37de5b185c9d74e6c30fe6f1816cd68eb0b254c340c177bb5ecf27a369c636ef54b817298bcfe02bcb0c1cc70b22dd23dfa9850305da6d47fe5c45f713b5e929410b54b5231d6754a7616630c5b23bff00b03698c35156482f339632954bfe1e28389d84f336c7786792fb3c971519359f63db6d3253e78c62c75a3feb3ab2f367e3aa52402bed23da60b9695c4ecf786d784bcd1a49cd00ac69431f2ec2f0c24925e54e9147df5c7d89d05dc8f662b38b3e3725b8922967f3547a3ad147c4ddd26d3c7202a535cd4d656c9e4b3e89efe6331df11d47e6d6b0bdc4f4723)))
(br 109
(br 99
(pk 8 26 0xae3dc06e2a390c451a9b23a45e2d9567f91dd21145b3698ba48f78511b3a331c492227a60b4ad35b1cc2bf2990a8e3d01f117b3a7b15f1a6d8a3690c03697bd9f9708baea0ed9198baa687dee03b560320ebf3d23be10ff1ba6d8afb033f2be901a10d6c77cc3d0d77e278e6b6626b1e5779bb55638d4b1d9f2f0ab17cb8da8393a55e3a8ec6f700ecf90da5f6f319d7c17dfaadee02bcc5f7db18ccfb63ce1ea6c0080c052d0dc8b93601d7cd3b2116bab9b2d300486e7461ad6751f655357af)
(br 165
(pk 8 33 0x57cd1afaba0d0ace2fbed478ff10a5394dcb91736417139c92a0c7fa6d6851a38dc97e710978b3b5df86bd71e194a517a0e72b3a09a1886a4108f56e3fc969b9762e72436b49252019cb7c961f1a8f53a0bb56a968b1fbeac9c43df0c0522e57c855ce58ba2ce701a1f00a377d93f1849ab35ecf8e51c2b3f917274869763911cf5605959d5657e7245c3743efb1115ecf86c59d5c57228cbc4c78b5f602ca6be7df393c1b639199947179c57e4aa60dc8d7f8a25ace89ca6fb41f61fb140b64e92412b0959d87e83ec57d94dc51d8d9be8b3a960993a6faacb058afb113562e27c694b1cf69727f5)
(br 105
(pk 7 22 0x24f0837220c48837fb1992a5c13eb80fb97e8b92c803847867166367a1d56ae5fd483d09216091706d1644e2d792a141387c70346df76bcc07a92405298949187c53275b95c33ab0cd578e7ba531580d49593e827a4bf219a4f574abea51475164521768bfc7e9befdd6e7be3199a61f42974f75f91494bad27a028c35718d5ea4bfa3ec9af4a4d66f8dc1b298268b41f21e7)
(pk 9 28 0xf8aed797786229e8164d61eb8878acfb2c1a6cad218bc5b477395f4916e3cafe385e4ba2f8a5302b2229fb8a3d8d5f31e3ea49496493885ed6d32896959f7332b25d7d847c725da6d17d9170075e7beb929ab12426b3f7efb7c4012fccd9eed45b786456bb1adca3eac57feea463efe0604c1c09a783a13a5396bcd7912f1b3e19b17333efb2fd167df444b352d77b06e1992401f75308988cd44c631a2ddf9984af12fc2e4a179130db3ef0dae21a0128f535b94714b3a94b171fa8c453c554a8e87cbad32bc7451ea696422ae5155a3a11beea657c53158d473598db95666398b2281b8954fd8fba935b0d13aaf5c4394cb4923ff452e8b699c975037b84bedaec5bfd912e04d24b581a8b5b405e7d20184599495f30149018af67583494e9129330467c87d81a6f98f2ff4939cb3ba4884c1c370f49499b1d52b44da52661661180d37d53f609266bc5834aafa4a269fd1d41ebe0da1c462c12332ad01a8392a2e5c1bcd8da37d0b36957f4c17b4c06111bb4eb87ba4afcf50ea38a212eb6b3a8f19bec94bfcb87b0f95644f737c8e99291b8255fd255b5c0655ab8452e87d0753088b6be01d4eca1))))
(br 89
(pk 0 0 0x0)
(br 71
(pk 0 0 0x0)
(br 61
(pk 0 0 0x0)
(br 91
(pk 8 36 0x10e31c5c947a3fcb8825fa8f1206e8b98c24238cefc8a51ea257c5cc5c56a3b4ec8d92520ac05b1a1f17bf04fb9572ed6255479892a0c05ca6fc41ab210c335bec8ac194b444d1251f6d28fb3e28c746b43ebe5b365ee834b9b359218f841bf28f8e847786096b2297e9466ad88bab845d476db1dfa6e6decdb98d567debcaeb6a8e35edd3956bf8d2236dfd1a0989dba36774fe51016fb752ff1e2e40eb2a3959f7211fd5c974ac17fc40447c3360211d1a83092255d9ca3ee9568bdf95951e7f608bfa3eadb3468befffb812628d635591427b847a708ab917345b92f8bdfe78b6aad5c88f314cd1d46826ed09a90a9228b95db78e2defd68d600b4ee5c371fffe33aa565d1fe1cd9ace2e4ef74847a4b1634ec98aea454733fdd52c76a8cf6d713cbd36df)
(br 105
(br 110
(pk 8 27 0x1ff6311d96d8914c36cc93a4c5d7e516b2525cd6d992ebc4b90a8a0df125b684eb1229bc85b28f8d7af199e98a124d1a32de328f31cd147898df7364cd09ea423ceaa6c7801c505d16d0b29722a0d8d472bd9c51fa5d59a55b34a655ecdf929ee6617ffbd9f4b84dc67be47419ef472b86c6924a8b6c66fbd1e3fb587b0fa8e42572570fcc65fd9edca3e9cbfc72cf5251cd7e2e1231602964a2d662e668d41a6fce55b6c97e70dd1d429b256ffe152ba0d67223ca3f04c83d2adae1f739cec66622f8f223c3dc729b1463b3d1c6bdb7561)
(pk 9 26 0x17e27dcdea7367dd7e3e8cb5ea742bb5be6fa92fea9639b2c263938cfbfc3f2ada44f6fa150e97bf06c08f63ae89ed9b380daeb4ab8ba37496c266fa03ed29dae9be7f247d9175244e92548ea943a767f558baa2c73e893030ac8bd44e9fc7a06fb2f7dd28fd7ab2426ca48668e2ec3e5a279987a4921d26cc6a50134906d4f59dee7b99d951da8c1a3d7e6ca49b347177fe851b2ba83dd2d1b28735b14fe450abfe852baea0cb43706d476118fab543e9763e0d2ce33559fd0ac18b0976f5785a275bf6343fbe680ab713984615d7d99aed0a80a61750963de13c2515ba8f94b476c174614eed96dfa9991d24dbc50a3d8b17ab23985bc0df64cc615737c497fd23efa80a6f29b23adc4e57690d9eebf6fc3e4b257223d032d05ea58e4bb050edd8bc5c431e885ba6eb1751389be92c722c92171256b1892d6fd47e7))
(pk 6 27 0x62de38c8bed828b24b750a4b2bb49c4d66dfb9790ed56e24eb9682a235254d1e516391712574f67f))))))))))
(br 92
(br 111
(br 166
(pk 9 25 0xd5f18b6468ba7856cac97ee8fc4f3eb5c670a85a834ba5278b51735a7ed36be904a5def0712ed64eb72dd4434d1a7a3fdb2789c48ca159a42d741cd6cb2985615178cc7d19d888f7c128bf0fd09efd55f22e62838039b93ad34292df12ea0cd73647e330cf4cad99b0604789e5eb725596329b6bb7f18a647470b54461b11ff7c6b30d1fe326d293c1ffeddea3c0548f6b47c5f4c304c676327147adb9a91eb747ca25a8513929df374bb5611b64ab76a27e8f18c31f1868e35475aea2d789ddf4db4cc46719723b93b353f857f159f53ab252b5a00d0a8d4701b3ea158bba96bada52a564288df5533ffc58dbe329e2057e23261218384fea671fdc812cd05cf8a9a9fecfba39a568c2660187d39c5c4eb141c6756c421b8ff0af8eb86b79a8b3494cd126dbaa3602b4b1ed76f90f78ccea6141a75213382ae4ad8d641a9d92bf8ea0a86d3d1f396fb11af17619cf8ce3091b123aa209e2ac4482b8b923dfc61a394ad0ab6dc53a1406a99f25b1827a16931518a2e73961d42e8482b542a5c8b8d46772623127467be53ad2ffd)
(pk 9 25 0xc38c53a68fd510bd1f915f64e368030a2c32751d23da276d1e7ea8e1e2128321acd7785cc7b633b0b9136c2a6a8fdf18451e9a96da5faa3c9d2647fd427289dc6722a8e5d36c55d5f169b1185694732d366a96c07612d278e63ed7b9da4a230a6f6dd45f8e88ccbfdf727e231cb5ef10fba0cf7d313f12ba78da51da682e51e24784802c163ef05c66c2f7fd18446854d2e85467536c43323f88fd616dad062b59a42ffe4f350ce336d0736212ee08b4be2d7fe74ad466b6a3efb06d3f3db4d3742be215659748d07752d1ded4952d1265e2fa0e8e9ee667b4a394513a9e3451ca205db6a78319c45b4e84b9f6a49b2c5f20a33938a2fe3151f1b0b4cfba3edc51c15837fac64dcdb63724f66bbc61a29378e92613a526e272898e9aa39f5a9befe7ea0ec61ba6e0d80642658237c4e8fdb944c5fa2fad145826a1541cdb086bb6359709f196a35829b699fda5fbd5f1d7))
(br 173
(pk 7 28 0x55b7c85d211ceedb779d5b6ef2782611d4424d3163db5798c25e42d34df4870cc1b012f3da6b680d1cf3ed241ad7698089186dc6a85a682f3f93a1daf0941d8da65c31018c30ad29e35948654430b6c5ec4d46113d469778b18916c2728fadda4efdb253f6124a765e6f7df135bc14210abe8d42b2398ba77cd36eea4aa69cb04a2f3150cfc7f5594dcbad3)
(br 115
(br 105
(pk 9 30 0x9547897616a6fb6fbbefcab10b1e51e7af8fb9bdce4517e371512739de2cf772a73dc5bce6617eef43bfaaf344f8ebb4950305db2c64547c4d28adc15535398a2f6caba685141bbc1b8cd0e1f1906d2c848f50a11fdbbf5b5bfcdb8b358efc500423bc2b3bc319b350780bb48a6298a22fb70e5a7f7fcc54f141bb48a0dc7e3fe097e279c5fed8fa606a11e5fe1f808f7e0dbfe8528c3ea6519f45887b6067d4ad59211e6f1906d91ddcc060a77d588486ab270b3ca61f61fb7c247a0d956efb27fc9ec66a27415165355a51170579c6587e77565de850906d91d671eb96118317cf2901dbe7380dd6c61a56a75590f86c4332273fb238565a836c908f1f443d2f8b0fc45fdc156903e6f94402ecb4adc4f0a738b877bf45bfeab06bc2e15b9f874686e9722a1f384b238b5abdc7347987e4e0ae30554cbfd922d2922854e5b7de43f67cb)
(br 99
(pk 8 23 0x6cd5b4a0ef3198bf6daac159099c8bb27fdee4a7abebcd1b01d0fa9b391c367de2dbb5b6c5c4edf57c063665dfc9720ebf628188747978869a7b0a3e17669cea61f967ebe2f1392c2b08d92196dfa0e828bdee5fb173e7b3dc8bffc59ffe9701d1f610c56db0b17ba9cfec5f7cc5d44cbd279d35c80318b1773e82b49e65e973cc80d851fe7f81b960896af9eff197a9a516290361317b9467f9c2f83873af7fc4e4f634a6fa57d171445ef7019bca6127b6376955b65dc1dd876d1d5650ab3a5929bab4bccf3ab0c717d900c33a0e8753b340da741ba51b2eff68d9d59b2e337651f2519b0c4a337db1bf21cc2c5e9a2fccf9c765bb187617938e4cef75593c62dfbf17fa883bd9758b14d9aebf1)
(br 106
(pk 8 27 0x90befdf68b057ce867e9586783903c050e3fa89ecea3d278bfea3d1d4a4e4ffb2847545bec1bbf6473d8bd4c406a1b710ba9ed077fdde531d85f8a3933534bf10e95dc43cf9b32920343b3df4f541c8a23e862d5fab1dc540182b770a9cd38127297fd3b535ce56d0bba0e122141c2bab323ecba9ceea2a3357d8428893b968cd8bf10ada120687277661443e584b9c83b96daacf65ffc49345a0f9bea9aa70ed1706742bcfb069293a039fd3b57d0a09b4c3e0f74855f137d295c1d07d2945916c27197)
(pk 8 27 0x10b1c8371f50a2f04d086c21f46c375fa162c1a977fc561e6e587ed285ec7fdc92af757c7a80d0dd0cdf417e94eb17365fc0ad2e5e729481c366fa4e849310ebcd2df7f00f1b47c42613481d44722bee4366fa1dffc35e901f171ec374e85ee755876bf00c03ebc375672c4221c8e2151251c81d2e6faac86e8db047a86b4d93498bdc8a7b721f5ff6cabec38c69d92ddcc39a412728443bf3da1f4b05fff1eaceabe1db49be987eb77035ee454386c431f0e74a74d32e30bd8c30ac5e0e18461ab693da15358b8965e3d184fa4bd3b9c42a6ec90feeaf885cc59470bf490b62e873920e84fe831501b6c99d0dc96f4905852de1d8341261ff9fd1f2753c40db3a45e87d4edb06e2a7b3fb2dc4d90bca26173e628583d45f8924c95590dd9aa3cf6c5dd4a3f1))))
(br 133
(pk 6 23 0x73a8f197db15eea709440c3b4fcd28bf84edb177d802120392c93d334e2c13be19f357d377e289fe76279a5195d5f458a90ed32e6fbd89fff1ec53a7bfa2dce665a2f75)
(br 98
(pk 6 26 0x19efd164319d3f8571734c492aa737b190d01d6747d1e9848c977e3398bc5a7bfe973175a7b394d9a908bd5f)
(br 123
(pk 9 35 0x5a87da88be9b45f642c68d35a3bf42a7e6fdb0dde6af89d4e4a12a3ab26c7da7ed36bcbfc08fdb117f3308427def35a6d8a830defc469476431ae916b14b98cb48d1f4f708575a5ee69d3db2089cd3a23b9089d8a3fda3de38f98e23b0250887debf7e3885584c6aed48a1f4e23718f6d8a5379988be9b57ce3064bd921fff8d9071d91d9198aa65a9fbbc47ee69bc3db34c56fc156c9fd5f79db94ede639b2ff4bfe1f50843b229d1e7b3789df65fe2bfe3865fd38907681d59b2472e456a5fb5988976ac6c24bea3096b907643df985ff365c4b4c880d2cfb0bdcae4555929dcb7c62722e75973ae909e7e41fd36a324b219cc58de6db15a9cf39a67b96e35fa7b67ba113b23887ec658bb44f7a763bf0df64d3ab2acd21ae9adc2bdb09f1bbc63d335928027fea1abba136c49b6676fc766ca19a6320ee0a1b90dc46ce98a8843dd325a6c2b06c861513c59eebf62190cd7d847163e7187fe9e25392f)
(br 151
(pk 0 0 0x0)
(br 93
(pk 6 20 0x36c49fd191d47e8f258eed607612fe95061ad18a9b7ff39d0c3d9b3650328991265f41d166233a7a8e97)
(br 87
(pk 8 37 0x5d1aadcde9e24e24a85691ed921a7f4ed2e09b1bc347c9d18b58ef5d0d7edb9d3f0a81dfd48e0d856c5d834df52caacc5eb2973147f9a31b4ca26226b142bc5d473501ce2677e21cba2689f351d5bb069ce95ff31498d334f178197f3f1d8d5eec3f5656ec5d3f4b857d4ae3c31299ae2eecadcfbec26c7c0384c665658a76c1b7e5717c3b4bb7fa8e4ea98ff4d46b3a8388ccd75365742573b8a32fc2e5121907d33162e9e1a79a637ef712b41a0ee72b90d0aa3e0d1fe5c9d7fcc93b5a5fb9dc9ed164b)
(br 161
(pk 5 20 0x4392a06770ac323d6f778e3369e12a390d3b7fc2a8b3505cb4e467)
(br 100
(pk 4 12 0x6b7eab233fa9cd635d34931766dee8d25)
(br 169
(pk 7 29 0x308d78badc251fdf92f4d1ae365704c9662e27f5184660709247eda76ed00e951d228be8d5be9ec9a72e5bba8ec2ef53e92657462780fee5fbdd8f03b62f7ef33d95f4c0bc5b13cbe3eadc0ed2e3a3cea7f0fb8b8264baf8329f0731bacdbfe317462a27c5a8e36d84ce2369b9)
(br 118
(pk 5 23 0x4599b7e30e8f04efceb6e454689c2a7706c66afbfe5743ed4db6f0dce471c5d4d4ed47)
(br 85
(pk 5 21 0x9ca2669f9750a03a0a71378fa6146f3394592ca6a3abe7fbf)
(br 96
(pk 5 18 0x9da5d8dd6fc9657d35355f4d9eea699299ecc23d250ad47)
(pk 9 33 0x11f111f47e2e120b94793cc3331ffecd3b751ccd710d93162e9c39ee3162ec7a6c545b106eda36875239c74d6e12ef2ebdc17d911718d17c5d16db7f69662e81f27ea66db1721803d332854f04345d2eacb151bd39ddf98d8b8ac33a4ad94fd16d2614547fbb78835a67a6341f1c49d1fa3e1251255ba8e9d9f4d336f6403fb836158f4873e95da8cd255bfc956e533177f35d9a6842cfe6a6dfda78f46d9977175260d86e87d476103fa7a3f38c33e9fa2e770ac247f3d0a37e571f417757fdf6271a612e6b147d79ed98df9478ad3cde17ec717711458cdedfeed7dade5ca643bd919906d232cfb67aa7f7eac95ca67b1eb53a8fec6434177fcc56e6f254c848f4f693097d3d9a69d44ae215a3ac5cfe3d6151c760ae661c8619fb72138c56dbf86706864fa03e256b4f12838eda5ccdfb15869d97ede193d77a8e04d1ec5c48f7f62e127ba5311fd26711fc247b1b0c57bbf98a7e7729a0c7f619bc07d3cc5c3671cd34e764dda6c5c56a38acc3cbdfa9a3bb0a30c89fee4b51eaf92aa69ecc29da8ed3853170f49317d1aed3ba9a972530bfa184332e6061dc71647613aae8c203d58674d3dff25a5ce66c6145))))))))))))))))
(br 87
(br 109
(br 202
(pk 8 26 0x7f25750ed8d16c251a974a93129fe57d0b4c8d40da91b1f46cc44f54e2e73baa35a782451788bd298b1aa5ce5d35b173b8ccd8efebae219ac1cd708ed34fc5f4d1a3fa20a5e94a275a908e4bc1cd6572495b1ec4a5f4d29b3f609dc838eca6e9b9c03885dd1f2b924c335a9a8c7f536dc88cd27e46b2ef31084bff4fd433b8474cba51e8cef7eb1914c47651f8b944a3efc9c075dad9c6adc86b35cfa9a8b66225f897e4e7797c62a206e8d4da4735da9ce51455a2d10d2cfa59afd4a0e54f53dcc916da8b4472eb4cd668d348ed1cc2dae45779dc37c60913a34d662d1bfd9)
(br 176
(pk 7 15 0x3f5b2a6974c751dde5d1d9fa1ddf83b6cc691a9fa5076c75347bd99b28f7b97ca23b251871f2e9fd9ac5c6d2d3666c5f535ac77251776444571d807c5cb45a5f461ac76f74149bbc409fea91c6a30c7716289fed7535474f)
(pk 9 25 0x51c0589c6d00b1d90d5485ea914ff5177bb9c229246890f60595d0e3d09d910a3b62eba7e91717baeb89e84bf13a531ebc5b28b534ba5f1f14613d1d485dc64b4d11fe836a31d83717c5def7bec8d76e1771c594ac8bd9779c4b4375bd1c2fa288ffabf4a6772f1f103986462381a959a9178c91f6e40d24d9d711fe9d4befcbf41d368b3448f3812237e4fe9a7ea7a8f549175b87aee21916fa979b292196cae8bb8b84bd4652ea39b4976c917033ef88daea1b8ec1daff9eced9f04b3407db2096b602d7756099adf4e7425672ccda68d6953be8f007fbcbc81b5c473acfca6847602469fb5db262ae35f1e6d20e534aeba30cffee22c69b303548665ee75300aa3cd9535f84989aedcc72b3b26c8043b59f1acfdde5f81f41dce168ed82839256754047a46d301f5d0c476c6ae2f6bbbca680bab1d4d6166a3d4290cc351e463bfb948f074fc7127739d50ad952b218f4baa391b4f7edf8e25d2f3648f4cfd75d700b751aa39711e2e3148f63a3ea56970a32e05b2c373f50dcf161af50bd248d4d68b9dfa434213)))
(br 173
(pk 5 17 0xef7c4f61e2dffd77925366a5e33509119bfbee7be2e965e18c3029df8f2b9dda65d)
(br 115
(pk 7 24 0x5f8d5be1b60b7c967f2d2894d17c38a31640fdc882f43bf419ee63faec9d4225e8a6f96b697023c239187c118b62f27b45be6fbdc288647f03e742af884d945ef905cb10a59c5ff09dc5a15127506c5c4ae0e7389f7ff119206af8e283256829452cba96e03eacec9a284cb2128a8e6b5fa148ab50f85a4af9cbff88ec819033b897c48a22f8ba3)
(br 133
(pk 5 17 0x3f8ed3ca262712125b7d67580a0f7e7b2d4d9145e8b)
(br 120
(pk 6 20 0x4fc4f7dfaa764d95d12b60982e23ff51b244d6099c45643a4c52b7f83103d7b9f429ad3f2eaa56a315f171170ec9362e2264f683a6d162f)
(br 123
(pk 7 19 0x1c44ac6192cfcb4ca150777916f63b5e2a565fb52189fad420ed0e9bdbdc06218383b4f112db0d52c664a3c5a037fd8c958a25ac69d9fd1767cd315907949a736256a20685a6257593079dd483d2b0fe1284eeffa3eb7611e0068958568528988cd9d2191)
(pk 9 38 0x13f0ee8c4ac763e85683a364342aa4675d45f47cc5be5701d82ffa9a27e09d962e256c140f175492b3413ca4a26aad93c4c7ec947a08d7d6cc5d3ac10778189d78d6341b37dd3464b299ec5ba8894eca7fa620bd8269590e6755203b19a8f50a0e69b666e2990a95a0f0a4159ac747003d30973a5b638b041a3876b68de99a94c1b25ef92d9ecc83fa2f8bb19880b1973b05be15a193f60adfa91191c8b64d301b046d7fdd517360dd748b710424b22ff8f494939db7c64873046e36abe9ba14853f59d258c9edbe3e9b2ba4992a2e5b11a98bf9d92f341dcb301f21a8e5f9050d956e1d3f4696d16dce6dd2b46c9615911b53721882a38500e132eabe6694d4d549e8956e13ff10dc466c399364477c19a9a8c86af8da9ba14e25d08a8aa71711d22f6093dc5bf8fe3d6a2467fdc43873de064b45abfd49daa4ff23f69bfe1283459758271005d553369e187521954b9c763331668af82114e9a7169b1fd2c47d5471b506535b974d4951469c0d67c0112b2508d4ab269cfc6d57dce28a345a6d2cc865d7501f19355a2f)))))))
(br 133
(pk 4 10 0x3722e8b57cc11df93cf56b9078ba6ef7)
(br 125
(pk 8 20 0x47e4980fcc7f96574b8e382493654cb4cbc5c6de2e3743e7569a11a99c6af261df0cbd309199258e1202b3a85e5be5a472d4742a3a8d565b6a3d8e4930abec5cbaf24a69b8c181245474bb7d8e3694cc27145969258bcdc716da3f60a7b6d2effe345b7d4e6a6deff1ace261492d09de71cdb35279ac89b6773cae93dce4ad9414517f3898a9d4cc73099c23473210311d479afc9d4db8511cb3ca486b03cd1ab1cce38a7b17bf)
(br 69
(pk 0 0 0x0)
(br 116
(pk 2 1 0x2d75)
(br 63
(pk 7 29 0x1c4cdb2a9976cb4d594fd674968515b11c83328b0ca77198da62f274b4968da2d3f59d42f78c38e005bfee566be3dd8e7aa600fa884b49e8d93a8510f536864472fca76a77fc1947fe50cf2ba7533a9ac1)
(pk 9 32 0x774a5a63215a10072e03bdd0708c2bfe36a2c637542d4c64f42d49c42ceb64da252df46d534f46509c50a19f38426dc04b3a8d95b4586dd3ac86d23fd945c2f19611b2655c3d1b5a62291cb12456d96f76c9b5d6be57d744a7ac3944c4b5169f8bdaedff70372e03eef199d5849756cae45cc6d9229250e21972b9b25a6d1993a8dba9fcf4cb7bb8b1d5f18c8b7d479c58e3354bae99a6ba57e1403f4dc3f0928bea94849dcae00c474cc68b9ef0a75613af798c5e873f9be9e959af8c603cb16aeb1f07c834c3dc72fe58ec8e85828da8e7127a1f7b9176da0a0993a681a7b836d354a3a414aa741445db2ba8ec73892d47b7c135349d018ae92852eabe73b64e2f74149ea751db6646125a52573b80ebc55fffc18baf74b99c13cf44bd508cc61e722e7be3d4d0f7228442d5e195c07139dd8fcb184d6146a457780a57033e45de60da176591d4e65ae822976d475309732dbea1033e7101ca6c200ef143e118284ff28294e148bb7c661fc976f93cd6f71146cffe4071943d4ba37d7466be179e9964f6fa0e7f4153b00ceeff984da3099d4ed943))))))))))))
(br 156
(br 167
(br 166
(br 123
(pk 7 25 0x6a00c4ba644dbdd10b19fd08bf589ba7a1113c066be592ee375ab981ea9099bb8b9faa9a72f5c4626b69bf41ebd4dc132eaa49ec90ece2c5c8633d4f22376757ec28d36eebd48e1b84ced1b195382602c1e3d793fb9916ce2d42b0ed8baa44e51117ea3)
(pk 9 28 0x4a4fd1ba47605224db4fdfa8dcd3bcd6951894c6dc8d4fc92224f5319c4037f4bcbd9b0d6523f7e9f2232a56e0eebc44929b4b223a6ddbb98b9a89c44e751a2311dd8d5cc3b12a7b17dfe33ef13dc4dfe3247fa1ecafa7e8d21e8cba87cf11099c3392b580eef9a9258b8ce5fe3fde138be209aec2592332f06b62fdfa576717c5e119c666c9b1dcbdcea06257396427bf74aee8e827849d93f34d2256e0f7f083a72ef89b6d4122b21fc9bae281377f5be43f5469e4d6ec3be97ea48e2671dd76698d6dbc9142a33c2a69bc785d93c45ba6bc34d402990cfc24baff28e24fd4617c683b819d43d05e728de33b5e279fb8b8cbe253207e5bfc4644671ba8dfae67e9788e14ddeac52c88f1e0526f027a28fc4fdf08e7f46f33f56e3fde6f244628237c7d8f46e535194824337b7d3719dfe4336f08fe36c251a7a5d1f32b57c59231fd329ccbc20d46730bdc4d4d3363239912111a183dfbd443c7dafe7528628d6e0e9cfef9c446d6ec7147e32656a653fc951adf1133496ec5da351b1147c2694181cf336231aa8a36e693ee3241e9fbf5dc6751d0a9ba7))
(br 110
(br 151
(pk 6 16 0x468f69f8d2831a3b199fb94c23565754a1399137ee46e519f932bdfc279bb12b2aa58f7b95e35628b6cabf7ddde437925aecd3404bfceedf236c2e6a7)
(br 217
(pk 9 27 0xa68e67f414fd0a2787b9c7fbb3d8f747105bfe1b2bc94c1eb49974dff379cd891afe0f21d9528de7f135e6c7b340fda69d91fa5bbf71efa48c4794c882317f773f9479e5f3fa087f7489394ff1a68d1cfbd7a8209b686e6a65fd06ca6f2475e50e6432694203b1eb69fe12d1c3706d6d7977c28ecbb13a3ecd474a23113f3e3fc5f584279bc951d39a3ec44d438c79f5b8be89c00dac6a9c8f2c77e593dcfb6626acedb12c74cb6f9cd89ed4d36cc8cc62a2353f8ec616f18af4f24ac39433c7a9c21a4fcba918b7c4e964a03764f608c80742c7b291ffbbc282438caee8f36cb6acab661483cf6b762ef26da360aec96259b107fe258723aa223333c991dd06ace25612de9af754812851fbfebb12e5192ee8e6ff609869b2581fc6cef2727e8d09d98a21ec4af)
(br 102
(pk 7 19 0x12bbd82793fef89d9b633e235e92493c8e4b14e8cc2e630886ef3169a3067c14a766f53b057a23fffa3549868093734d1d238c8c25ba34a9be1e5498cb67fd0fc6b39d34467f25b238c83d2d9cc9acb)
(br 228
(pk 8 27 0x65b11dc751ac23d8cf895bfe107f77c0b6bc529d261757846da6ed1669865737a5d36276146905a79496f1e28fb8cbd232db63e1cfdb7348c9dde6fd3df293d8f5b9e157f26d9fde6c7aa51d5ba15eee7658dc6d9fd9af2f718f554e97e9859665c1f732344e77b165236dd0a32b1f74612dcdb1199189e6f3b8cd1d6125277d26cea4d36e1e057cfd1cff829779392a02c27ca3fc7e3e96d4f1feb743a52a43b09c11d8bb29ef1b62b7467bfe9ee84f6f21398ab84e8759d70dcfb2b54a3ac218a14b31351b01f2cb77fcc9de517f09e341d88273c8e33364698f4b24ef71f56e21a3947f26d9907bf447965107e4d8eec51d3d8cd6748f4690f1f84effdbc7caf)
(pk 9 28 0x26d2873618af4d9bc7bca3df4f96277a5d6afaa74b24e038de654b47057b1b728ef7c78c6a48d8fd8695ca2bd60e9255954e973d9866f7b8cc9213584d2134de73bde1c4ef3ca321dcafa5cc87d31ce9e773de54f78d3dc879d876f31395e7ba3a2194e58873ba79a6da2bece8ec5524691df7b70a212d6a7379ec66a95344d7ba1a237dc3b51f1e834336fa8e870afef3d9292b84a8cee7b2b98484649ecb247a3fa70e7879f6cc8feda15fde8d6220db7db07bf40d52e926aa4d232adfd2f28cdb327b42c98588cab16fcb80e32ac68e7b88e1edcc7bc8cc688c6b1d8276d4ea3a35cc62b7192134ca2cd3798e939a9d1b96fd079e4628d01fcfe48d6b967bfe8278e9f2817eb4cae6451619cfdb81ee6c79eedf0ef2a9c37e2d93d6fa4f73bb6d44621e8565a32a48d1d259fce64ab09958d28e2dadc0753978b9bf49a2179a8ea74ecfe0f46d95bfcd46a0723b2cb1ea92dd289a8d2be5ba47)))))
(br 180
(br 61
(pk 7 21 0x1fb1b7bcb654ab89d5d3cfc43b2edcdba0be4fc95bb96f24e766e4689caf0afce997fc576a7e9cefb9845f7ff7f9b639d5796dfa73bee0edfb3766ba985ff9646989df38f399c49275d29b908c8dc37fcb7a58f411d59749c4c2c79a6ec9262b697fb254e5e790c38f69bdcaf209257642f88c9ce1c1c6a65ce63201976d2717683fa92dfe9765e39bcaea9c6a3bcb)
(br 75
(pk 9 27 0x2f0c2ea5c5fa1d89c2fadd37135fc2fc6e506b77bf8ec7a5d2741b46c3707989a5c5185f9707664f39201dd5950e927ba1c47de276683cd22365f3033083ba38bdfa49b5328be0f2377b4cbaf8a346a922ebcca96118fbbbfc994bd4ec98510f9493ff1fa49ca7f8d72c1ad4e59d53ccadb51c766f32bf8cc41f8a9aff99524cb2fa9cf2666ca568285746e24353b2e5b7b984cb435392da31ddfc7d04e9fd4087746d496d746b695238ec4f0edb6332183d93a603deea76921feb4f19f09e8fabfe6bcde6aa70bf9662717fd025d8734cd620cbffa877fcd729def7308dc21656a5e64b4d348d8c27717c0fdd4ae9e9ba1dff69876a69913e6cfd17fc774174865fef199bd4e4a896e2d8fa876a6bd24a6db9cf4044977b5e6170fda238fccb2f1533646c477fbfc5ffbb)
(pk 8 24 0xf273dd6ee9ef53be202d0265b88b771f2db466aa909e8df129abedd08d89469b94c82429900619d3970313d8482b5fd1ac4eb4916d0a36afb6c96f886fba5d54cec6ea3ff8ddfd2f4b846714f64bcbe2fd39f500340ca4746ffee878d3fa7f89da360a499a7bebc2ff78ce80b1c67606d4d6a17c5233308837a9af7bfc4732f7fc93760eccb73153961d92cba8daeda7cb2a763515e35d2f887632bb63cbfd8279caa7ea3515eea1e791ac5e3b778ccdea73dda916ea54d077f107a769e534be3cfbb6d37499b196e2491263601a6e4eb6c1e38ddb7516c9eff8ee323b51f9d)))
(br 97
(pk 8 22 0x1db12718a33b7f58f35a3e309891bc9ae3aa73cc69b68fdb88213b0adac7a9e99f08303a92be613586ef335331fa4e923b43b47c9d5233209266c6d8ec57093791b1da8e31e4f03076a22fa11d1f19b24e6c3808a3bf49c8dc7904d5762bd9273838c5c9ed786e870a586baa36f8b15d83d4715e83b24e611fdc46c2c34aed29bbd097865d3551c7d41cf6bb0788fe22bce6c9a470d63b308cd92f2a92f)
(pk 9 32 0x1a4ee475dd2c97fb1e61a3e758b2e7ccbd78c877e6fe996c5e634d61dd8f69b631fdb7076ae2b9dedb630e43ffc47d431fdf09ceae88c9e370774e27b49eddf4d3bcf65761188766123aba31b711ab9a61c6ba686ea78518adcae9246904bc2795cc23b790a5a45d21993104b8a9c4bb8d48254fd463fca489eea2fc5c40fc8cd3471df3beec5df89a4d6ef7351c571e63af335904ae198d53a7ef0ddc3c6736468069fa9ce6f89e69a2eb486e9b9a28476332bcf2191d83cce248e71ac5c9ed321892a28e83fdcfd7c4bda68b7492f59a12c4c7c7cc5e9a127dfa9afbb19a92d519bea69f45bd360e6934fe990c9ae597a1e7e809fd65b1352895c5f1382576f4f6c21c524c25117d1f46c9e3ea0efd1910d34ce9b04e49466efebb51f3f584fda6addcc3695e231ecc3fa6a8389ac7adddabb18f39fa8717b27488fe2a7468af4d9999231741d27b1911bf49f034d9cc8d12d9a9c666115e57a96f)))))
(br 112
(br 187
(br 145
(pk 9 37 0x3a507f5b3135da62b3a8e7146a7e6b629dca64a0f5d86ec5cfb33778a474ba3a7233f507bc301f10c85ce238cc787d407c66fe871e823ddfb88219f38901473a3db20be6738cd7c65e75353f63d74d792a4f76a3a625177ab8c791e9a92dc66eb4e535ec0dc66f0d18c88c4e1eafb2afb2b88e9c31edf71295deeaf83f2889fbaaf090154d84bb3c306ec521f698f7bbf4c2e7a8f42dc2e61f77dc292d80fa33b4eac44e8d47407ceb6e56c6d48f41bc33ae29d5748ea344789776f52ea268d786a90906f4e9668d836e753186f75b9dc89a17dd7c61d13dcf70b92a3bde38adce77dd5cd123a4f0bed84a4297daf4d8c3724eeec4bce6e9c9910a788fb97443abd52511396e274e591d5c31a635da223fd4c1ea695c82466a11cfe4a9ec5f55e1244c4775f0e6a7f258aefbffabe44cbe46a6aa4c5136e0495d4db75d08f4a3bce41bdc5f612dd4d4fd8afb35bb51d312773)
(br 110
(pk 8 23 0x866651f19a7bcee631b82e42c41273dd447389c2508cb098c66b751d3f5c33b95c9fe321db9adceefabce75888fdbc7552a712e628ecfc9cef51dd5842742cf7779fdb335a1d2913add1d06dcea28c62db8958552a72af633117987dca742c40a36ae662cd9ee8e9ee1d63d8a25b9a766572b092dc950973b2b7ed5e47ca2c2739898587ec55be318b1adc42d5d53b39a6d3c45142c6361271378ea4abe9cc531bbcb)
(pk 9 29 0x3d9d66dde5169313b852fbcb22e81b1430997eb74620dc640be5cd9374726f4a7e33b67d5cc35fde721dd45353cdd49473f58729fa4de90f12bf7e218a9a6151d0e1bb154ea92b9460efb330c86736caa97e8cfff233480a420f0dd5f3df6de67d992bbdd6e7146d992a23c7a9c5f31879fcae514d9983bc7cfe42d476bce28cc536a74a2bbcdde33a6974475200fbeca28c6d6290d0779abea925464badbea3bbabd849d4ba1b87a655f3ee04c23f2a5743b08c7fde50cb47613a9907b4b66a97eb6dcc31b5e8db33f8f55f79bbc67dc375b95fc792a73b14cceb4e7b2e9faee570ce9bf11ccbcef18d84f7d51a30896ea7ee753bccaedb344f703eabd1d7395ce7db53a1dfa447a314748efabc1740d1d2af3bf1975af1363e8d310935fcea77ea51890b1934754e8f91a075231b097e58a25b8cd8b8bcf612ea5d5395d4d219c4c24754537ff33b9)))
(br 197
(br 145
(pk 8 33 0x474951f0f1134db0084db3897c323af642a7b666de3c0554b29dc8232dd40165279ab0862c213b6268be516bd528cefcabec735325ce246d79dd5d1a73b6f4bcda654b5ecab2b21bcd96636e15d1d1cb754b2bef14d34d2dcb7cb21a7179bbdb6d39f84f51dde8cd61bef39a95d07614ddb6af9c4a6eac5333cc8e9c21a66ed6db14d6513177a6e733da9a776ea3acb4fcd54e3b)
(br 110
(br 123
(pk 7 18 0x474c61fdd6ea7186c27bcb34d884a382212f1fc24acedf50fbf77f53bbcc4c22103a6c4afad86153a1147dc07354386ec53e94e6aeae66472377a6c5eeae46a5143852621db15d749d43b538526146c4d2562a1d3696233969f26326ecf81f98d2aaf4690fdce90bbb)
(pk 9 28 0x4fda628fbb182557db8e67628c7e0390957bf8c6abd19095b7998422e8c37259fd1d63d440731cd9a4bfc8ef8746c5e03a3ad9b4a6c9cc577a36276cc9528b1957fd985b6d423b730a36870dd37522347d8223b72b64fdaa6c618d8fa638e98ea46bb31081cd323a8d3f4da3e27d217a5907511d8abd0b664fc0583728bedde25dbf73bd2a01f123b0a332e33e0dc03c3b49ab667a3bd48c25e4bff9ff31199296f57995f2614ddd9a48755e512278d19e6a41ea3ef2986736636af3e77f4b2c62754ada42e741d8f409dc77412072a0edbe9b7e1a14d4f6ca6d98ac21b836f7210a553f621725379b4cdc63fb3b929acf61251d8485a7eca215310cd8bde74e10c66db08eef0cfc2a7f73de154d1ff43005b7f662b09ec46e53640a6e611f5364142237fc4e414dcd72aa507798bca64bea144a3e931ca7d957e928e9fab8c51def467b329028d363feec8ed4813eeb7d31767f35d27d2586afbd2e4b747446ffe4875db4c969ba3eef1386e7fdb3de9c5e0dca6a37dab275b434fc82438911d4a3aa73d8da69db25f573))
(br 89
(pk 9 30 0x28e8d96213db2d8f11d37a85bf551d67c2962938957de6ef14721a8f9ae9b5441aae11bbd67d95f16ff47d6f8d4d7107675616577a19478d1c58830d5cc51fb83b657995d55ee79471d137eacb31a6c9cd50ebb193612b6d33bb2afb4fc77a779996bb46aaf2f29cc365556b2aff8cb8c2ef5ba3f6bd1b4db1497cb1352c29cc28d76736bcd5f19785914e8dc4275b91d1caa43f5357d90fd88f3144cdffaf25ffe8d51c471fbe27fd0cffb15d51fbe3362ff73ddf6d7aab2c3b8ea525d6e8d89a8d79a3a63775388dc6a4212bcfcc4c5657caa4f6791db2389729eee60ef2c55e136f542ba33128b2c3b0285785a68abd8d29cfbc5fa47d95d8f539348f94f1f98d9d0167bab67f2df18c2e28e9a5a9987ba3ca896a55f1ebcdde61e711a8ef71985f0cd8b08d49a19866c2f7314308147eeef51144a74f14b341c6396bb3ab5657c44d711854eea868ea871d23a5b937ee77abdda62513993c749eed7a9d1d3511a8f391f5b8483a5bd5ea74da9a614a17)
(pk 7 25 0xd5ab5d233acb40f543e25b098f5e65b8a0d2cccb8700b39cdcd24e4ed095b3a81c73018e31b0ccf3569a097d6ab2df14f329a84ef262c23b09bf5612166a83bd242f89a9c7fe3ae5909dcd9dd9d5a9978aff996e69b92fa675a3be27c5e5775441d0d77b619e90965f9c2590b4b049e6a776995b19a53af962be3ee00d96a7719b23))))
(br 192
(br 145
(pk 8 25 0x104c4053ba9af32b929068825f44119897e823ebc3fb178ebb46633a14ae4a8def299f9f88dca2932bf714cb3684f23748cde16bcae77a50917d7985fedf720a7e5d5303b33654a8251ac3139f65776d38f266c57b15c8d1d654250532fa82e9f8fa4146bc9edde4ad357857a77514cc319dcfde30d04f609621384ccbcaa3e77c7491fb647c5ff70827fcf58b1e53753323e19a9f6825da19f95161)
(pk 9 27 0x18dd4c5a5ff09dd69a8f8ae9f8244e2f44d4ec2d789a27e365ab6eaa693cabff32f6d1329cfa416bc4d1e263fd13f278ebec7331bb8fac553b5fee30a47a3f6253596f8c0cc5d265c694e6603ff79d2884dd02f36cb6140caed2e73b8ec8c76d385e612bbbc0606ecf923f9cb3fee53876f7f0c0df947c616231d240d8aabc1b750ed4d47cc4ace0395247c28cc7ebdcaa5748f44d0ac21da9a02b1768c31f6bce78fc4e55f4e1704895abd4ec30cc876331193f74748f805c68eb1584f73181a9daf0325eab4e4e637ba355789f4a572188a2669d95dc93dff46947c627c75578969c4ba639431efd7c861724e19eccfd2894e4ec7f6f8861723b23ca3ef1b2ca6819d63ad377a340fca2621385de4ffb1e931ab8fbe7332af412261207528a27f894cd0e638eb14794b657579ff327ee46a3a61b2919ec9501c4e55f0e55fff638f807633aa1bfe91e799b2531d2398e04c74740d1331b131ed98a1723a6662b2a8b091))
(pk 8 22 0xa925b65a83c13b36e54cd8b76aae2bbb81faf01e66712f8af8c532b8678ce20f6dc7412fb412a5f6c633c5072ed094dabd4e59e49cb73fe1d9f8671319c22a92f6cc29e5905bfde6c784bfe796bc8cd4f2667fd2bf67d97db360235aa6cc838c67e73ed8cae0eb668f89c5e9f84db4620751fbc28980e5bebd28c3f275ef35e62d9fd96f95a7e79331cdfac56ff7db66471f07297eda9f76d0668cc346dde29ecceffd3134cd88c3d6d1ae592cfc911ff3ff3f1fc8fdbb53898a0c9632e0f37a43bca6299b30fc8cf64717eadcc319b05946ae55445f1794b9f4392355ffa334da0555f10a4149fdde0eb5ef8f93f6cf8673f7865f36636647ed0671317ee3f7))))
(br 102
(br 187
(br 146
(pk 6 24 0x1874e4a5b43e9f93aa474386ed99cc30e490ba76473fb104c2ba10764cd4d329fd09b2a972ff96e72ea6ce5494d85464493099df1)
(br 118
(pk 7 20 0xc5578c94f6ee612bf3ad34846b0ed9b7d8ba76abfddb2eb6a68d44a9c1d2547fe8ec5125b3eea698b25b76e71463939854ba9b1909e7072124a98b9ce2ffe566b46669ec95ac9ee3719ad504a69b197d999dabf61)
(br 178
(pk 8 33 0x18aa939c977351c949331476e4a8e796ed32c077265cd873479404605d594c5da8eddcf4ac6beddeed7441e5d4a43f926ef4da52444e9292772e2f7d855527f225bb54d9269fb9895dd537485d7bb992bb54d25557a23c27e1d73f6f7e3d846dc5eabd7e114a9f473e7d07584116cdcc5fbe3fb2998cb20bae95e98494d639c4cc5e6abd2c7fd96b868d24d36f3178cd476a64e77141803ee7047d2e2d99f76e6ca548688276b7d856ec408e82fb3bba9cd8a863f99970fdc8dbf12afd8aed5367e0ff137d985ce8375d9075de4babc6177aaf6a11bec3642f75fbb728bf246c9752e8d6ebd41c9307a9abf39196918e5bbd3f4de2e316fc67f1)
(pk 9 31 0x27e83f762974e4f6c78bc62aeffa9ad915d4d77b34824a6b5fd5e6c95d4dfb731cea46bce126bc6cebdd5ce55fee537309b866c84ef96e6b0d6c888d4740db28321bcd5f3dd269c7f353310b7111afd0351c86720f1101111d19754ec535a8e720f6bf2bdfca3dd2516d57a0dff5c343a117fa4bd18a4dde5fc19292a8c89b6d8aa7d9738ae6631248cc7d41dd7dc6a39aa5b26aa6ebdd6e19b27386cd7296ebf7135e87242af7311df88fa92f5ea707b9c66df41fc43e3ee39e2cfce2899ad95a06836ca8e62336f991cdb27b40c1706d959fc3df65adbaf4ae710796e354a89bb59afb60af4efc546832f50c3e8a97ec4e46bce355c3a71ad49de24472c25e535610e69552a6b28e77e7f22dfd9af8d55e3eb66494192ce26cfe235ffa266b316f8ce6c35feea9466cd39afbf77a7e1233308cb2cd7e49c717))))
(pk 9 27 0x116fcbcf7cabfff70ff3e87ff724d18be93f0eb34953cd4adc62ef2ff707e7124ffdbfc29f7cb26a235bebc63fbecfbc2cd7992a5be29af7b22df38a92bbdc8b6f722df3d52f98916da9cf1f9ff22354923f4aadccd29042fbfe83235bd5e24c29fba5c297da7ec55bef92bb3052a947e152545ee731113d80f96366c567de101c8d940fd9a4f118a2db9d9487e96da30d4fc11734fd1b5e3203f5bb2b366c524e2233389fa36ac929b2fdcef2f9ec5738d4855dc1e5dc8f395df60eadaf8b2ce61890d63d8217875e125f29ff46603959ff658c9bb8fae7cd99991f711c19c446d5938c2aff266575ba7e5320ba8aee673e59ce6724928d47324a317d08e33a159451f6666093e92c646aa671348d7bc9662c79625994ae85d994c6497cb31fa4cd15f1ebc9487e199e78dc4716a697da15593ce264adf56e135f617fbde66ae743be7dc12a3e7c903a73bcface4aea1e2434c59a89847014a6ef3cd04531353b23533765522f73ecac826b31628e26638fb8881f92c0923d976aa9ef9677027eea482853ee7e259162e325e0c46491b297364aaa4d75e31628cc0efb9248dce84a3fdfbf))
(br 171
(pk 8 26 0x696f9aa8e0f4ddc4bf6fa3699cd5444c35e281a6ea38e7a614bf49be2b7cf2c59a5553093ad8835feda0ad3746c7d3afa91e85b2b6cac7fcb911bd276624ebc24dfaab67065f9e4277d3662cd4b0ccc369a0d1fb5e624b4a793cb0c96ca7578490d076e3cfeb5e38b14dd9246d9b1b7cbe4d8bcd4aa07e75627f4dc948b4c1e55e8c8313ff0c547656bf03f47dff25fd19b1b342de5224e51f669be7d226fee97faf19354d8d6975e91b04290931e0a44e3236fe31493b63f0e38efdaf30cae10918dcfee0680f9bea1470c85afef896ccd7ed7c8c7f90fd9)
(pk 8 33 0x4a2a87625064a8366b2597592fd792338924ab1f091e0d8d1eabc27108ef0c274114d3ac92a87827ccba8f95f198f41ef890ce3e421a3330cbbf6b3a3e41426bdfbf11ffcffb66dc337b0ccfbdb6a4d90461d1c8cd75786a82ded7844d64b6fb21aa3b5095b44edb44d5cbf322b98f55f6e75f5fadfeea6f13bef14628cbccdedb25b752c8cd06d321bf38be221f2f0caeb6b665d648a94b54bcaa5f364255579988ace7330c1dfb1e13311f33efc3135b3366ae6219e29ecdf8cdf389acc07158d6d379889e3a55365186736b391d38d4b2b0ce3e62b551cd9b12a97de185f32b6819333542c04e7c974fbd79f6de3fa08abd056d786f21be3e7)))))
(br 165
(br 122
(br 167
(br 123
(pk 7 38 0x87b6e70dc7fa0afe11457b904ae6f40c255f04c7d768568354968be03c8a8988fe962bcc6622bd5f2bbb48b822ddd389ff38aa53c7f38abf2e11bb0af28b195c8a6a6482b9c43d1079eff4420acb406126f3d1693f2416800f7cbb34631f8fe29135a23fdddda964a9e7094a2f006424a6fb8ce7f7289ce61a288af657f2792d1eb0d1b4d6627ee884515daf7c7)
(br 114
(pk 8 28 0x113589da212423d57caed76f8f09dc43f7bce652591374fa95bed736c5ed173e3fd3cbd80f7ed49fbae873589a27ed08a898c7796d952ace7b2bbdd8daec8fe49d09657bd656472743c0f87c68c8f41857ba654315e35f1ef889faa3b215dec849d6ba958bc6d43b442b3f8f59493c906294ed0f24c2bfd03c88cb7cfd6fe331bd9cea88f5cf371837a22273b84759daea02ac91717a0a3d10d7c6becef844ca1f15edd09496f1bdcae8d94591ef457b74843d370186092cee7f4a24e1c7d38fe8563d179fab39dd5917d95d73295e01a6ca2a99d9e69a129997ba222c615b7c93334975ffe1ddbfae5320848be4989a2715f6bb23eca5438bc7a325103b4d1458c0317d5c01cedff5d)
(pk 9 35 0x329eff423b6d40492fd22a76dd2d388be51134d662f725d93ff23c2404feec9fbae57cc8676cf794ee49a6e6e7ef384bd9731cd8fbb144e6c6449b95e6317cee2680a17b275d407c8061afbe4543b74e25a7ed489a5124d361588bc368cdd76af84fe50c656faecb7cb9cc99b8af37d6d806371bffadb00c92bb0dc5e327a7954a99f1796bbc1ee74c318d522fb6cf69dd737904244b7e5954773904de61a51e9ccd6453135eed746377079ed927ee50dcca6457806afb9d76842776827fd7b974f737438f55f24d9532a44f222f72bb9d21229acc66c033f5ccdf8e6c8df0ffd09d36325161aca8d7672b785ce4b6e63d18f24c6ec6adf6fa03ff50863aeca88e656f3448884af6d8070f8fe6a4b01e2f95eda1c49c27b698a6c7a0f0c5c41e96a6a5229af9124d54451dfe2883f04a97300fffc33dd0ee4e6b25bfe1b89acf16ff54916f876eb8ffe54528db49357cf33607b795cf2f631dfe5d3519e38a2f202cee13f6b7fa5c455b5fd23cc74a845cdbaff9fa30fca0a14a6d29e4bedf54cb22517cf649988ffe5364531ed44a44314a4511255db5228a0b7cd7c72e9918696424669b35ace2f3d9bdda626ca895f1b)))
(br 207
(br 114
(pk 8 26 0x3f4210f2a496cc34be5bf7a73a888bbf4c99b1413b65fd9d372fc473b9fbee0aae8135ba0fcb7e8544d1f35bc20195c219b3290be496ff482c4ca44cafd00694809768e2ef781d4fa509a659b703457bd41d132b6a924ccc4a5f14d96db63fdbee759cd613aba26fb7b2da853d95dee7751aa7388d56eb9d67438f6e70f54b37290b564bf5d4190db2773f7bc9b2bc7ac5abcd90959dce54d54d8af2abfa76876ebfe5155e3d7eb7c57f762b6e0a3db79b612ed806cac2a4e0f6f82a662f9bcaea962d384a5f5fb442b59f10f39cea7abc2397ad93307fe551c933da9d4daa38bb82b8a2bb44239dccb554e6f199395544edf71af7f245562df9bcba572f)
(br 195
(pk 8 29 0xd649805f09569ce726906fcf664ecb1d52abc30e9ca28a5d39c6689d57d52d2898904c598af73e577af445cbbe5b6d912110aaceff90403abd7e01b1cd65a4f945ff3120bb5cf9493778af21af5b67b6cb266e64b7955cef2650a6484e299a26806b393eef47c5f44c867b1930c826b37914c4a2f2d976af5cc5fe5199e1ed33514d1c732b8ae70134e85923245c5ec5c34334f867b2dbf7)
(br 213
(pk 8 30 0x6665f2e72e8e6657e2ff7c649be471cd177b95d7687c42443fc949d57944c4242cc8ddea06dd6fbb40945f3445efc7b059b34dac8e092ff36fd1b57a006ca483ff8afca1744b2b45efce0930a97c864cea84e62974d77e5e09093547d4149f7796a5db0bd7ade79d91e4e2dd2d738ff766aabd29a39a2da93caef654e51639bf243fe66cab663645ce62709f1de5055f87813c6dce2d1397c7d2269501e675784d227543a7ec389525d3a5013941e7342d521a1c646676e69cea5b03f20d43b344d4a11d4e55429a9689c86f3a2c5bf1efdac559d950a5deb69ed4e53b9974ae5e206244495953d95d13539549f6c0797c4ac466abdce5d12d3947246227c70da437e8cb78c433c9656bf59dee4955e16a52bb98af1108e437ea9db7b29d)
(pk 9 34 0x523957994920e9921e5a963532b5f49c554b350af27019136d8be7d09db601bdd14e294ee16fe9aaaf15edfd9005aa7b5483dbed93baafa715594b54755ef77383c9694894f8e5113855fa512ff1fc6e4b41f2aed7aef3bb9cba49bfedd01f6c9cc94efb239c4b4aa57ab26de886d6a828f41e24f72f048db0f10ccdd57ebbd92a3b9d28015a241a07e2bcde324b73c4d29ddcf9864d2a8af418bd0e778bd3b37feffccac9dd12fb98865c42afaa7341592328aa212d2cbc36dbbd0e714bbfcabcaeb3e833889c8a1edf157d52be3b14caaa7ea890dbe0f6c998965923bb8b2b186644ad6e7cc41eb393a6c447fb9deec717b7cd1336ff62f9155823890bbcaf0a411c52638eff1e9cdba55327387867fe13c3a573e512f889a51297d6d0a4c33789ad96295dee627948f31135be493547f7f8bc8ac7ed0b6c4fc8ae2da9faa8fb2b2ae3b7fd5e626f3f7645f531b))))
(br 192
(br 123
(pk 7 24 0x42d1190adfbb663430c90c050906caf5916c0cde198557c5a1bf79a376b3e2be38aee2cf36c448ba78660a09d7eb4de57635da6c9e5e5de49facf0ad0553a6dba4fd50e7dcf6c6124f89f45d595395d8a38e4968061e1282fa5319767b1c27c6e2cad7e2ba115fc64a2a68b7d15c06648782b5464972f19e5eb4fb46d5464b58a122ffd15d8c648f9)
(br 119
(pk 8 24 0xcf3f456e5c967f422586ccfd915b6cc289f3ca1afa6cf2d987cd779c781baa73ee8bbcd059dfa1d5900c4e3716a110cba6cddd92da53b14de57cd565ae9241ca6faedccaaabc54abdbe7a2b90b1eaa1e0146c9465cd7f249fb534cf3864137b148a572ee764dd383c2aba4a17cca250bf2cbb58a577db5deee2dff253e782b4537aaf36774a31b04edfaac5779749328a8ebd6c9b21e038f4df7312e433b07892ff76653fa0aa3a6d8a3d21dd0c5032893f94955924d7ad93bbbd8a2a216507bdd8a03b7536155b3702b20fbe8d908abdd0f8f50575b41f123896d9564666f7780e8d9c5ba82fe944fdbd33c3cc61324c7ee54ec85fc153fb06ab2dd1e92cd09dd7b5794f4d3283c1b6ed54f)
(br 121
(pk 8 23 0x64729bfd90c3c50343e193d5f8559e0df7cc662c7a6c337ecf2f036d1f2795d3c9e73c951b6e8c95d0fde9e4643c57f46ec3fa2e6d3204c0dba2a06caf4da7615b1c72efd14a54acbb8381b01903206666e7fd74727ff263bf77cff91b97236c44b5fe79eed7fb6392e4e13a8e5aa1879e017f6b27d89dfac6bb67b7800fbf857958b2c731b1fec937fc629755de433ed68ae7a7df90791)
(br 115
(pk 9 30 0xf643e744d8e27091ea0ef708e5e9badebf5b5596c9dc25ee6e9ebc35f2be051ba1fae306e57db5de13b97ae721b2f92362a65323702afb330084377a0ef708eaf9f6e52cb44ca37306e799bc2d956587f0f995e4f6c31f6dfaf90e6e7bd3820287c94fda9d37420a8846ec7b3dae4a433686d7fe559c0513b5de13b81b1b8af0cc3d4e5a1b4c9470dd4f9e199efc8de3d328f46e70cf2155e92b3bdf6a77945db2016b23ef28046fb684bcea73bb64b59fa29bb7d12b5ce4f7050bfa3e53ca57386d5fb3d897ad71b44ac9307aaf6e90b4f3cc1446d2a2913257b329fc122b227928e258c297d8057b19a959262225642d050d863af8e6f9388a22998677ea228836d1005ae6bebb8ee3be574e07895edaea5630d0837df548189c399bbba9ca720aa98df97fe4c7331cbdc4d22c6cc73d80a81bbce2639e19bed0377915ff13a9dba499ecee8de3c5e90ddf73a26ff89d3cbcbf7d805a73d9171421986b13b9edce738c1c3ca2733539058a51c49959ae9e277784bff9e42c14a3f69ae65c7b27dad0cc24e7017296a53ed47415b291ec56e9689ac7a2662cf45108c72c6d03db)
(pk 9 25 0x3d1700f8cc454e0181b5da387dd1138450937256c700344b6ea5c05990668ec74b89d3b829ba49513bd2fbe5e90cd8944afe9f3fe9b2bcff8ac8d805cbb7dff0bd369e223fa288b578952a3e9862b7f6d6164563d137fc12c47f4b07a6cb6d9df62f8af4f89beb896947f22eb6453ff1b6f8fb4725c5dff98b2ab38bf9e136fe637e22925f8be123e32369f678562bc9c00baec71c5b48aaf2eb1afd47286cc3e271209cf0a58e6fa0186cfde79f7de557715b1df3dbe92e4e238c35f55c3c47f15b24e53b8afaa6c87a07ae126ac1ca3bedae57656c72f2af052fbd73bb9d8a0e889f7b257f73b4fb65bf2ae3d869549c27964fb4532e399929da65628be7b2593330c4d4a2dae2c5f615f57b3c77c706e44ca33321990a3701f550d9543ca69782bbf1b20e0549f40d136ba1c6fafb8290ec9a245be43bd054c8f4ee2b85574c5a6803aa2f4ff26f)))))
(br 187
(pk 9 29 0x679b4658f7da521945cf6a7055c9bf5f19fbec79cf797e42712522e736d1946e20991ead1084c42d7f57657654325e72f737d6fabeef355b50ab39ccd7151efe95f0ddaef71e9cd0add6522f1b5db2a63c7bfb2f31ecf51db2ae398f55f65457656a430f866af8bccde9de2f5d2ce8c55c4baba57d7209908c4f59517a15de5788babe36802851e8ca797acfe7399f657b8f6c308ea73313c450a3d267c336be866d4c784c22578165765e95d8a03e3da0251eda1eb5cee12bb96401654aff781b425d0f2067ebb84b442b303587e6fa9b2d61aca9ec57b144a4472371901d632bb96e9ec864f2f21012841fde576ae709e9f2c42cb629ed4e5d654645e57828a7cf2171e8da48bf274d5474db1c8bbe4a56c158dbdd8f3d887f50a2163dae075ce5d6f90a8e4ea95a7805b512bb97b8af73f878d921cf5a2d06cb3ad69c573db04adb1e4b07b9815256853d0134b93a03b14554acb5eec16e92c872c6587a158a731e96a9c9d7ddd84a5154a8e620f39b14f60eb9c4fdf03a67485740dcb8f4d93655b60d40eedee6c94524b5fb9459f6feca5c858f4d9818bcee9b24dcec539b180e21bd04cba1546d9637c9)
(br 123
(pk 8 25 0x187eb4af94efd71628a86e4291326ecbb38fbb9c72031c96a185e5798af757278d6a8b3c1d0326ea936ae12431efbca2728425710a92f92018e3fa41f2f3bd68bbaaae17b1913bd92c10ab2afb27cc4a2c9bb04c20226bc3116558f397d95f19862bee2d4857f1ad5e57d69768a6fae759f64ef2d3890896fbc1651b3bbecacb3d8f7bb155c4804f65fac1af72744e7773806ab5f17a7f9)
(br 111
(br 97
(pk 9 27 0xaec40aed17ace2bc664e4da5b2b2544da1f66b157ddafd4f12a2802b1a9116af2ce7d3dcf62f06d671105f5708fb9b65e8d91466b3803447abf3641bd236cd43e56c4d22aaf2f53c579256709f25482a5b4c466ed279b22824da2f5d88da5f222d5e12cb95e31cd72055e4c34a4527ace22139789e00d09e0f2a09acd4a838184ee341b0b46c25da4555e4368e63088458b0b73a4b79c78af7be398c27a77b84b2ac2d52cd55ee740fec63db66beb2a959af717becaec741acec79e678bfc48260627a52064eed0da8225c6423ecfe4d0553c4ecf78405a5e6cf736d95b69378c4e4104d9cc65e9643a4188a5d8d5b03a4a89c64dda33252090a480559d8c12849fe6fcbf209156717d4e5715e3313a7c11b6894fbc6f76788953c258a0663cf31de894be31e9d17bed1b63b6c9e12452490fb7d57d7b366313d2d4896af2a53fff)
(pk 7 19 0xcf152eef492c927d36425de097644c1351cc886c57992fe13a364fffc229e5dee8a382c806977da9d36bd6e93f7d371a9dc0ab9739374a39c7dd9e5ba4f98b049cdd9b2ee9a352bc015cfe924a75f9252ea69077c13b9ff8d42b0ab6c893c95967576f7208069b1869bc6026d5473f8af42836093e3521dd2effe13947a7df3c855e17fc8445bebb5785))
(br 119
(pk 8 21 0xc5bf634b92e55e9267739b19ea5cf63d0a258a8fe9d6532a12fc858ff7178979c631b92969fc7aee77bdcaec522b1dbf1b39ccccf00a95ee17a746759f2dd1dc95f6bb41f6da76dd6a6c882ef22a513a6c92499dd7a3d128acdc03e42a70fb947a6c84cf30a274376cd6442d99b9bee66f8a8e76559f628bdbfe4eef763c6c6d9ea6e156bfa31b6402a5628cf29c4ae7724d36bd4f)
(br 69
(pk 6 20 0x7eb149f534df4fe85ef3f45eb4ee5f9ddc46a2f5f804922ddb16a11b791d0a727322357e8a9953cca5ea36ff89dc93db25fb676cc68a13e39b692429bdf32e54efbb)
(pk 9 28 0xaf1be43de5773179685fee125b77c2f4e84e1d37c5e0e9aa1f6faa0242433f788e61b3bc02038955cf4ca66067956727cf6d93b9c426f4aea6a7b2aacf90bf1e00fec226d066e75fa15b2b38871ec3467a496ace860297a73c28cc8567138dcbfa693e6cfd8b3e9f12f7f2217d80400a372193fca365e12cf84072780673f2b3e00968bdeebb219e8ca4ebb5f84b654d7fd0a3d67d643892de93e2708e2f30d3b00c6cde8cd8c82156090aef28139b7fdba13c4f8d8fbe67ad128cdeccf49365da4563aa53b2f5296a5c9d24a6da8cfbdcabdd5c42579debedb0cc96678bcfb33bd33d297b1b15e0bd52abdde51358d92cb4ffada7f259abbd3a441fe5e3dd7c5792600a153cf77706fb25e97b8c3704e3d4e654aed15e6a5a04e5fb33d1456e808861f3b9f61bb3d0a4336996b22f53cf4cf8ded81b91658dcec517f7bedee4f63c666319e53d8374332d6484efe7f40960b2332146c9daf8af94e67d677c9aa809ba5e256fd1095c9d653986d5906e790ac6df6ff8d7d00df6b484afe504f8f7bef99e5e63df6369ec861e23d2165bb037af8f45e437e1cc6e3d22773c8bc2affa5cee4311cadeb9)))))))))
(br 167
(br 112
(br 123
(pk 7 21 0x426f18f583b18bd034d909ded50a21975da509d6883e3a93b5441ad2b12896a14f681db96eea6a3b1ae38b49726f193d2876c7f216ea2de6a8cc7a766a5afd197554a1477f0923c4e9443839d5ec759db2a97732147611bbc74c7ce31a1739791)
(br 121
(pk 6 19 0x25271acde2f989441fb2a9634b7ee03a0d1b07b2a5ca21d9110c21e8b1810b52bfe1edbb28c83d02a94758ff4ff92e7b8e13a3a6746839edae9b)
(pk 9 25 0x91e6471b75cfaa5673bdcb50cee1f7aa047a73878e73349b44d154911284bb552c6d19658e13f5d3d5f46cdf567407c75779753d0a3bb2364cd0110bb803a9534195117c4e432e4bba8dc2728ad1dd1b227527bb44e9f4c78d9688cb225279ef91947742b3e7d0f4cd8cca1ec764743b7885ff633527bcba8863700c7618663d1d3bc853f64b75154923d89a29313decca66c632fb83cdf75d8ffa1b8bc03739766e278c3189360625c622de31b8eb8cce887e0fc5187186d45f1296b0b17cee1be86eee2fe472711d6302138958fff8878dd427ef09d0b31f921c7fc787e6a4ba883c9b9e5df8c2787289673be3c5132196a1dcb613909fc7fc60f06c56e04d43d51c8e28b1f3910c3c7339de62314f6098592cc74b5de6f2739ffe0797c970f7b51d10a987aee3684db84e30d2e5f37bfe4f7786c0f1f6a4ed513dc2497f4770f61f738cc37015de4ef6cef47dff4a094f21f7163dd4afa3b28c420f1fcc895e4de7b678b7f9afda26b1d3b54bfe87318d9472f01f8fe719c4ec298f751e8dc3b0f5d57403839e49e3a994eb0403076eaba87d379b)))
(br 82
(br 123
(pk 8 24 0x7b7f93aa96a9725c450f354a576621b91458843bc90883d6959711809eda9ad67c9e852edc4fe7a00c221e1babe970ec94ad6ea2c6d1ea185601fc5d0a4316d76873d84b2b07944e7c3722632720dee854589d140ef6896f9c86cadc48b2da94bc2f5a21969ecc49e2fc741212e377178e25f2da91ec77e739d28ecafe448f7bea3fe860f47582413795c4adba1d8861da79a9ce6d41990060791b5be5808f294c96d60f56e87a6d73)
(br 125
(pk 8 27 0x321be500ece63d1682f39e4bc239697b9246cf7e587edbbd6490494926f2d1b5ba12ee7386c7927475ce8faa4a2b3a26b1d7c31a748b261f0b51b31259adbe7f00c8c0952c64aca125fee74b287cdeba1efcf5037c697731ce6e23a44247763c073543e2f38a2e6eea5d3124a104e4a427717e30918f2b106c31c159fc8ccc75287648951dea656f05f8c89b70310baabe5d43bfec94ddba8b6df784337756a01d453cc7338ea8bc600b0de2c48e6f4b32dca37c6d52514df17)
(br 121
(pk 6 16 0x1e7b0f6a497b95c1b21b5c7a253233ba8ef6b1b19316370c98bea5d57c7be4ca0f43c0b287d0322e0da1d290dc079b91)
(br 109
(br 114
(pk 7 22 0xd9c638b1d497a9496c4ba0da52afb9f1ddc40f8458b9797a059fc2f7bbb4aeb39af1dca651ea74d46b16188bd16d1bbd2f5ac1b21ac8ca8b98845c07c6df422d62f501325e98f212224123262e7d672e9c55f76917271769a32b65db7ad157c248ebdaa487a822432b836423d751371a47b059ae74f7d751)
(br 33
(pk 8 23 0x75caef64700cf67773a0e83e0d9aa9aa95014a4860f23aef08a50bf8f1df1d8345f5527f35bd3aa4995744b2c8e71d935653bb9d4d5012183cba4a5f12ecbb4c59b1702d9b31d61a7b19c62ae252731de2a68d574a6e3c21b183c8bcb929d92ea9a21e0d51bd0d762273563972ea9b8e652e908495d262cb698e1d5e235a56ff353d04529444a457790d84785f22e3c4e2f536f5404baa975657e124c1661bb2397ae726b64302cc280faec8ba99f1bede2103406a025e8a36d5e203ee7016527bab81f0603e33298c978faef5c444e32dea1c4492a9635dc1f329ec5e775da378fc71a80e43750d9be7a9d)
(pk 8 21 0x4505245253ffb89adf31c9cd4badfeed3c25e3b6daee63d489457d961a8189d6731bd824b5448fc6d0b6c910cbb1bb44c752339eddd5f1dc0171eb9ec66338eea257323ba109c714a5fc78c51f63c74f725475dfce45b47e14fdddea6ef35a9a436da946746dbe32ebe388663eb848eed622e3c433327189de434d6a689d7695cf97c0dc052e89cee945ea690e920f639346fbb8cdde8459d8ab91d18e0cf8a5ecf707925fcd4973b89a4a5eb3c4971b80c9d10d64973223f2f2c92e2fc79e12da03ea21aba25b5da698fbff18d6ca88b1f311171eb3b5c7bc731ddc6b434b393813ef1b2f1ed518b)))
(pk 7 26 0x3df285d0fd906cc1a3a0a5dad2b806a6924e265ea01b4f2887de9a2c5cbe07c6c01f3b9bc1d22928cc032b8be1e4e2d5e91fbbdf1c5eeea37329ea1eeceeef73ecd135473fb1e9b9ec8aa96ba3a76a6f8c032889d1b078ff6fa118bc74ce2e89c9eacaa54d2d2495cdfbd1ebab5)))))
(br 102
(pk 9 27 0x5b9026ac7769ce2c8a3fb283c92a6a80a044486df17a5708a10dc1ec5d97194c868dfcd6cc677a52f86b7a22811eb178b7172d8e2037f38ca68fd8b93a33924465b752d12b981fb118c4d47e5b3231ecb7c07439aabe3d218886e330f8df7551cb43b96aeb557c860f8b115488e08a2b5d9a26aa492c5dce339dc2516ccbdadd409bdff7517f2b0858efb21af297c857a871eba9a85f5b9232eb88e51c88ccddb637b7b7cfe25e2cce83796c9069a3ff24c44b6dc625aed66b444d45252dd63c1f85beed4622433ed9beaeef548c79c6619a074b83f658b8cd8e3f903b240b9a187363da31a692da0d467fbc08fded43371094cb61b3fb051641f96622e54efa6bb50be48331c8ede30fe434a68364a2d3740ba8883d0323ef2e72d98c8a26b509bde3ce32160f39b16d98c1fa9a492d7fd2823b2b095ee3362e496b96d524592ace875351f54bb8950b40d9a35b2b40c1e4d3171263249cedc82572d19cbe8c3b7c8bdf2434e66a22953bc66f7503f40c070457a4b1e9c65b7540c934581ff78d4c15bb9a0623835f7c88bab1398e195b24c4d8704049491ff8f38d526f2f886f222f60930d9108bcbfbb446e26a2fe56179aed823adcb)
(br 92
(br 180
(pk 9 30 0x12cbdf25ce7387974ef6301a0464866c8d7188c9c43cb0cc14461e832d7346cc68eb9d4a46696d88479394310ed8cfb9c07dae5b92e21ff8fdccca0303f3f9c4732719b59de231e909abbb65ce3265b0ecc529535ff75c6876b994d63a192f1c4feca2f6ba2dfff712da30c6f72a19d72d3c619cceae233633e9725c3c376ba0e2f459bd969da04b58cbe1e88ce723c4f216c48a6a07e85add4d3fa2cc32f89c3dc9632147519c55f0ec8b70ba2816b8847123d163ca652103eea4587d3196cc87f879164f07849abb5de466617d69823138b44be45344e2ed07e38d9f2d16def1f4664e228ce2d96d3ba2d9cc8c8bd126c6c0f4e78b66ac685d1461d93dd4641e0781f236b72ff446ef47d1b2ff01f45b1355f1e836c67dae8b0798c61b16890f1b63ced463bacff7fe865fa8bcb2ddb)
(br 154
(pk 8 25 0x3cb46b6f63c931623c82335b4248a5a5721b17461ac6a8a63cfbbc66ed41c1ec63bc597fbabc203ffa21c047861fae088fbd199c58ff5d407c239ed92074ba71d72f5ac6fa3a0e096a350f3f4bf94033a968868c67731fad4f0c3cc69d73a4513ab44f459939917fd42b2b4ba6e1b9c5dec92b8e6ed0dac1193139fe9f4277b5a991cae9e5bb9d3893c13668ac5a8f83caef7c5c7339d45db8495dde0f5b437447871e73346278c99d9fdfa434c4e2cd2d0ddce8cdff27a307b588a76c7e3601ec84ee2dccd49e83af4ee0f51cfe5a7157dae8119f2a7eb1731e8c62c69e5a3b18f77c7cb6bb4c5dc452da03b3864ce47dda9d17cc645268335b20d3afaf0c4d64ada62338db9d27)
(br 174
(pk 9 24 0x6f631dd89a8c56b2a271981b7b00d261ddbcc5188dafa2fb0337d2eb2a63c1f89fae64b1722af159f2ffe6b6a68fd4f339a8eecb5a65bd887b601de8d7c7cdcbd2750b1773da76bc43273e8db66ba18197f887d44ffa01974fd4ec764142bcb18c08436bef8480615a766732b7c9f927eb1abf4d175ac588b6ad72d654668e7e8bfdae0da76c945b7561a6aa3807163f62ded378387fc3eef8568d02c9651187af140c034b716a397537418ce6a5ae6efd53d2caceafa0e4b13aba4307a8e637baf53b6d83f2992d4f7388f496c2d1d3d9158d478f91f426f993262dff40990137deacea795b2f62c5387c0f964247d68a046d5647aea31fee77023c64863bed83c240146237b9b67bbd851bc244e839b6df408489c65ddd58cf697229bf1687f407a7b7c374b9fb165d3387862387a1b64a5959cc71f29974df32007f41e8c67731cd92b403d9)
(pk 9 27 0x7fd9422cb69da0d82333663ffd24ce23393cb4623127f78023edbbe3c4c59c34c591238cdc62932b8e2648ce1e869ded64e16dd947e13be4124c66d12d27e7887eecefb9f60d51cb5d53b22e7f2e806b3ef0c670caf0905cfdea1974031f53cdf73276dfef727b2a3fdb691f1645cdcd75c656b6feb5c7d4189a4b139a2274f3f5cd952f87b30cd48686e8b272e8c3469bb248ad7964468b2783c032f5a8fa2f8c9cf2c39c59bfd169e4611c7d1649a3f6091a7b444dfd39f2419ca9d22d833e738ec6fa696d271748d16ee9b82bcb22c776f810df15c5a7649bc3078bdcd89aefe6a3f48ade2f01ffbae45b98e79522d93ce28e9864547daed4c122e68df8b9ae7724dfc30bb6b127ef07d354193d5f409c413a4709ebdd7c92589ffa2166a1590c1e3260e8c53d16d8bc58c5d863337bbc4e7b6892d9a45b47f51406c2bc945b7bbbc977f194b2dfe8b25a04846e30b464f04c967ec59ab5c1bdb22db283c4e0dbb4963e8ff409c5ae080fe9fa9ed601ec87d22c8b45fda3e3))))
(br 192
(br 114
(pk 7 21 0x5f4ec95199ec5e711ee7399a5785674590ac62dfec5f184be4416207ea3b170ac8c4f1f036c65f4e7ed0bc5fcd3f44709d16dcea1cc48b2fb173e90e2f82697dfe3635d8ef9e4ba4b62e321db243d8b2313c74db091f7c3b3f62c8c23a37ff2dc1b0ecc3739672fa271fc4707ba90e7a62f1f46c9489b2ed311151)
(pk 9 32 0x30dc516d289ca27e98d280b28f9138d7f0ca4450f2e811ec58a27b1ecbeff84759dcf8f09e76631479c5e3b0c9452c8a31b316ba524a0fc3122bfc1ffca523d22ea5fe373c91644e347095cfa5e14661262538b01485ce3d51d8ff222b38676e7e93867ffb24b888da7f0dc7b0f92eff8cc7d43bf58eb740a778b8972158be38b17c9602d023d3fa1f4edd5ff5d3c8231b13a8add2cb177fd0f8477687692175ef16270ec8dffd69fa63f263add445f76924b58beff1e71d8f2eef9ce2eecb5cde2893b7d0fe4802fcb2547289fcf24a4066f2ea8e9d969444e7f111eb1d02c98b7fd0f8787b1158e5117d23ddac622d9f3ddb46dfd05ffa2f88b65246bfe944c423b0d02e79b92eea6f1ea5b04cae5d18ade8e4b31d250fb5d92250f197312f6eea8738b17639cc9710fdd8bb6c57c7616f2c7b9c48e446cdb9bece1163c7c33ed22e2d98b96733a1f5bdda45fe91716ce6cd3f8c59a62cc8e3319bf7cc64e64b1eff9048602bcb1759c87e21acd3109d06adaffbf719cc966c36fa3e8d97c73c59fd6739bc96b7c4e5d8e9167384bdfca6eff8f5d4c6448bc90fa9227345ccb52a3))
(br 212
(br 42
(pk 8 24 0x18cb52fae1df94744531c9c6327c7fe903b723185debdcc6d7fd11ad08e8db1d4707b796d0ed528ea47a2da3f5b919bdbfda90fb174917724e61f4b6919862facaa05da6b7b3739d2da61a2b0d674dd8b93a7f091238bea5906c9cd5bfd1fa2d8f746625b6e234f66aa441b1d2227891cd5e48e9a98911888eed268459137189c8118a3b718b0cc697ed0368fcde2717d16eda2340a098c9e8b74731c4e268be4f20de74b68c3b763451bcf6f0a04aea3bb44e412df2a5f431438e9da275a03f13a2d9cddaf26b1b8b04df70159a2f9a95c86aa4a2c783745b5c8a9719c6a3986c5cc6f75b989a24d59cc7b6c525301432c34745313fa22c878c42fb858bef759cc3f2271c50e453131f6e8eb172889c93da68ace332ba2d1d5badd9)
(br 52
(pk 8 28 0x3dbc38cfe3522df4393d1b1ee19f7387d3898f5c8a8d844df8e873b49d896754c5b1197c5e3ae311348c748bb713bbd111b51d4580b2dda8be333da3631e4f8e8b6a913c4e46df63030e2c2d86e71348d922f81d4962e62efe31f6e4544e77ba5cf7738ccdf8f2f93d8b8cca26f754ec92277143e43052b3e32e7fd4b245a29cf5217c9e0cf897318b2476d8ba3d40a1f64b9c3cfd074ba2f83e6e27d9c422382937d8633533e02bc2d154b11e21bdecf9cf2c9ef480b0b3dff461a281b491fcd1c79a93c84c311cc65f0cae8ba68a7ed89c247047f7b3a309a2bf6988bf1dd91a93ca67f1128d1c115173)
(pk 8 28 0x6af27bb1a760f3f968be3d7fe2cde2e8f53c0f8d8b68edb2dd7a4f2de2d1d59c7b2f85fe749763229ecc38f8d911c9a28c6ceddbfd09a3df9249103a2697aa2b71d8d759c23fe8a9f2e20f289ae3725d745dc5c62433713c4dc913a925ea2d376a59d18464f51316f31738bff062ed1cbd45a5dff40924df95408809fdff57d3743e7bb5123b1739d4f04049a9644f7fe3e8b125756717516df43d7e93d5f6b88e22f186ee728cfb8e491643249080c5ba31771b5f6cb398f27f94dc3cc747d9092c45f7694552cac6c45f939d8a8e511d84c318b1173)))
(br 222
(pk 9 27 0xf3671bc30f5c45b2239ec03007e412d7d2486c0ded88b1b2098fcd45b12b197c8b179ec826f1fb1d63c6c63ee31c6cd1346cb164a5c5e6bd49525f09379e71c3b2a58e276340d19aed4e6490d8df0d9e6363723a2ea3ad9c74718e17e2c364962e4f6686e8da884c6f35ce2577b94f6497271907992d58e7b2187673103d945b5fc91492cd37c3a31269fb16c6bb17e9ad1cc697b48b279151662fd18a7e88495c8237b5dece72ff63aa40a2553ed37e2d8fd9b91a2c9e4e7938b6deea390695b59c23b5152716bb1fb5fa81a2da3a5f44f2f924c72230c9a8305f12ae294feed47516271122b7d4718e39ac6c45b11258675c6367f3562e2fb193c86a886ffd76a3a4ad759f75608c4a29e23c945b3658f7d5f178457a3b0bc9c51f65beba28a48a94601abe8e8f5d582df289cf92c68397c6faf4de1209a2ca3fa7ee39743cac909b2ba2ea313ef4f65e878a3ce134892430d75ee4202da21253616e721b17e49751c4e9b94492d43604545070786dae4137b7c5f54a3a4a7ec6d4776b9cb62895b2492ad)
(pk 8 24 0xbaed61acf2ea96309c49248fa0d04c068c3cf1134d72f9952340e6e17cd58f11e6b9afe77f8b78b17d8f06a0cc5d89ae624b3db4708fb0c05de95d8344d2f5445f66aa5924611d1b4dd3c45a34b917fa2786d0630c3cd7d3551c23925928391681eba3618c5b9b79fac5cb74915f7c05b76f9036ba0f0e2dbb74f11d489f47138b761b189a2f95c4edbc792ce5931ea3c6f6430e2c8feb92516cc62fb67440560263a919b1f6f23bbfd8e41769e5fa30f5c8b6f0c3458f9ae8223f45222771c9e23fe63a2fdb91f8d9da2fa3a7b2298e6e4373a416d934c68b6769aec322e3a795db724a3645cdc4d1ae5724bdd9bda47f1a2da365bc7764c7524748bc65f35f1c26635b8bd9a8e836838068db6d8e27ec9397d25))))))))
(br 112
(br 197
(br 145
(pk 8 30 0xfd7793ecaa5b22eedcb73c280a1225925fbccb3780e00fe9fa2427ac92e7d35eae60183687ceb3746cea21a3a4afd223d1abea3806713ac29e813a51372d9509edd0f9c45f6ea365a0dd19ab909c4d2523e4a6b0a9b63f6c6b00bb74e2bfd4ee9baceef5393e129e3f51b2a73a97d8ea8c3c595014f601a1f46d4eed4ddb612fb5314e4bfa57d8aaf27cdeed15f8e88e57ea4eb6e6ae717d9543f944a2755e8eadd477d93c8ee5f9197e5949e4ba354ab835a276fd5444751b9cd4a2ed2b9ca57d29adc1b63c9efb7511e533)
(br 110
(pk 9 29 0x721e8e50a2912b1cf51fd0d4e093fb983d4bbbf190c81c14190b27cfe7376216047a87218e7de77b910c4ac940377c3e0a5d54e6606e0618fbed8a38cf8a3cfff1fc73219bc9f06d4ac6d633fff2164740ce5dd187a2367a87c850d909fcc5fab9cad94743a064306ffe8c237346d2e43123a88bce7298242ea8709dfc1dd4e73fb633ee77790c7a8747ff04ba8f58f5125d91dff2046e4360bbdb76d14636a0275729b9b9689df531e0547207fedb4d8bda92c3bc09bc8ba15672b8817da9d1d00d373ba1487ff3546c1b31bf89fdb1fd08ff91d1885c986998afde838424e5e1ead1d87a1dbaa1f647739d7ec8dc2b149d31e275b58dd5b64ddd4fb87738bfff94e63acddc873f6c78bc9d5650e8d86e963589cee03b9db62f5bfa23236bb00edf5ceea838bcee7a9b11e3d5925f91fee4a245d1b5012d0ecd4f76550a5b09dd496d45198ddc5a0527c7a7b89311089fea0110a1e5c6f87c1b1cbec5105d1ab8e496518dc0ef1a9c172d6298918c71cf7b61cf51bd451b35fd2ec2568306f0ac8e8c3b2581be2b911b7d095e1f88da83b0d968e7f46f42db2bf78e577e41086dfb8c292d352fcb)
(br 89
(pk 9 28 0x3bc5e17dff26c2e6475bbeda991e365489cbc0bbae39477719ea9d7c37b9955c6a3b1e93706d09fa46cbd9550119cae81ac8170956da3a6d8aa02ef13a74056e9095c7a771b9fa4b3ab989ca5684aea02b46ac4968e63f2b141bfb88bab6a92ae38ce8106c6687dde53f52b85f2ad5e35b72b85c04f1ede0dd6ab23d21bb15f9b826c7a0595655d95c37757119577543b06c7aac90a1f46fc88427339bd0251e9c9584798f2552b539b50e40f2380ba8f546e06fe4de42ac8daee06fee1b029f743e831b591de5c4aa36fe9ee7a75c5096abdd8c1721ef09453ce4baba3096476fd333ffd4fd9b8f50c6f25c5105d0cc401ea7fd6a6e4b21d5ceb1346dba40d08ae8de451639eff6628ea9cf7c6c23d1373b88a244f1b7f84b15859acafde234be473fe9ba0c1b12c2eac8024245d6d46dbac8e47fa091ad8de49d8e17fdd95aa4392e0346cf66f06f8d548dfe88df784e4716d3b9c174a1ceabcb0fca23d096e9096a5912b06cdeaf9c486ee63bc9df760b8befd2fcb)
(pk 9 32 0x4f32f5aaac9d5090d82e72ab9a047a8753442ada5cbb10f542e58e6bb53b9dbac7f034ffb2b88eb96623b1c4554f43e540c6c46e8ed4f38a14e434a33b1405bec37ea73439c5034b69e27e0aaa1467405bec670dce281656c7548dda389ec718946b2787005b7954039513c7b1b463791aaf016c73993e238779cb002b74759ae7d95b1c3da7b10b8c5d544116d2a36544e2fc60992ce20ba365ba8b2cd72e23a2f275bad119cd556717a0c9dbb1697c5654edd6f555d9cc4e254758d47ef27daa4c0f519cdba8faa907bb7fcb4d4de95f6ee2ac0a147acb21955089487045542cb4f1839621ea3b3c86e4e93dba733e6aa739895aaab6659b475cbc532de41da9b15ce7357d0e658dd07590abfab172d0f94552c72b6047a36836f0e79613f94fcd83b2d16d51e957a83d43fa7ee28d79caa813ba308cf41b57dd554f6b3aff92b39d0fbdc5e4b12e59ec1b12ff55f5daab2b47c5f28bfe8b955fae6ca0f695094e3b41b15ce237fb94cb54a233976ee62b2bf5ac1cabf737))))
(br 187
(br 123
(pk 8 23 0x3f6dc4ebdd9a5a61888fdb7abd2e55e1bb0b3bb9c0560bb529885c4b52a7631c44a1757111e5e147dc91e2747cf64b89bda5a237131b712ab8950d09e9de18bc77c6334d529458fbdce55e4a4f0ece6240f823b74292a9c244e4f6361ff502e5e828778a05f65608a1dbe54d4224e01f124d80443f6e773da898a9ced570b96b2386e2f54b1c0adc2e1e21ba9c051384b35524355792b1817ef1796f23c36986b70390a42bbfae28511131b721ac2cc3668489d52a7256470dc5e5ac7020a36ec625ef3193f543e0d917226ae876298c0bc3c0b238ef62bdfa84a058b8dcc65f67cea62ed216dcb751259812d355389d8c8ff4fa414b4e758fa944ebee397730149980abb9d8a6196ed45ea7c7)
(br 151
(pk 4 4 0x4ac72e994a3a1c6d7)
(br 199
(pk 7 22 0x31cf51836a02856cb9d074143b1e18dd8e830ecd5f60dae863fa89d18f51b43128141f5181f57cc79743c236194d06768dd073bbec3b2eb9d08639ea3352107876ad95f87c5d6cbb50717d5227634db9d8a7710fe80a9e639cc238bec7bec4ec6421dab83775d7)
(br 105
(pk 9 24 0x1952040aaca1d950a655a97445ce6a68f93ca21fe9a33a181e4b7028761f9ccbac8e77005daf722ea69925b29a860f091740fb14296510dcddbd54d399c80fb2b0fc67d5056476541b2143ee710d8f2161ffe9dcda155f4e7d4848602bf502370c80b9c76690f5786e6386ca789893619ee08f301a68a3dacaae63803fbfd592196f467ccc372b8ae292ea958aee645b4b3ebce4373aa470054ac8b86eb3e07f5534e663b1ab974ee1b0cfb4498ce5922dc2b29eaa44f13e8e5365b632cf8dcc6c5ce89f0e40e3eff9dcb5298f609fc1b40c013910fa8072882e84a38146d204667a12c89536dde1a3682288cc6e46d8aa4caa8effa512f47289ca9d5c0eedc4effa8e9701d9a6189a627fcc63e63ab98a9553ce8a28586640a8a1dd485b52255e0781fd432e255f477fca277b73afb80a55eae47d579dd29da5b98a51f4056684945579d4cceee74f22752fdd9)
(pk 8 24 0x328f666e718f0dccebe42d01564ca9e126670f8f5021dfe87a812072b2a65466777b837f6818d6bebb23664676bba8d941d0a3fd0f87636a0bfaac8f5ceca774f0dd082958370590094cb70df54eace9d44ec72c8a68b8a7958e87c7dcd9abaa0e96444e605591e833031b73295e2acf8475b547ea29a786e0d8f576723ece7d659359c4adb1d0fa364232ba31dcc737de3358a3b9c6ca47f738a14ca5d4212b99e8e29eae0a3a14fea3db9d2c8f40739656b9997443054080f92ce389dcab238ce570f)))))
(br 97
(pk 8 24 0x6284889913330c734e052a3ee12c45442e1119c7ca709c4db4512da4588a227ed3fe231d02e5f2cfc755d2e11ca6dfe9658f176dcb753bec07c059bbfee757d57bf5b60fd93b4fd72335583819c4dee33aa239ff9cc51fd23a4d45b21c4e51abcc76279aa2f8d954fb9b93e46dcc5e334b20f1391bf3ae51cc56e6decbc9199bda55e33271e8769e6ba8ef2ed552b64f35de60e79724bcb66b93d89472f3c24e13a8e331e6255fff2d23093f5ff3f6dc63b2abcaa247a6c8786518e791e3fcfa2f630ed3c6b99938278dbfe87c8e5c4776637fc4e0f2d2246c4e0ecc61d8dbfdca5)
(br 207
(pk 8 22 0x3eaa9e07e4dc5b1dd541e24ff4fdabde162adc9cc7b984f33461eba80c4f2311805768fa2d9d66fc8254f13cb2172afdfe1d7cbf4175b84726eaa7a3ecad894ff615c9c678e27a8885eec8ee73b806871f7ff73ba90944173ba9d19d5cc25274756eabcf4427f75bb2b26551d27c820b95c94eef74664339b25d361e30dd7cb7f913ec665f4f9867b53a151f0789af717cdfec48478128eaf247db87dc780fea66019da0df9037337ec6cf70912eff07b99b7f62d57d9)
(br 217
(pk 9 28 0xc37fc8203b4ff5216be56c6d3bf01553ca7c745a170bfbfc7bec8ea177277539690a4e7b91b736445e51f6b9988ff53cf78c5ff03f854b2ca81e20d0d86efdabcb7335380e8b644cee33274a313cebadcb7333b926a7c70cbea9f0789f544d316395b602f33627cc363ed9d5da7b3b4cd6d4d9ddde2755ec7602a23a8c587eea713b23a1f73e2b5dde41656fd48fabd1f157c77644f9123eb6b1e1ba57681f89f752709e9c7dc8fdb1864f47c7bd76dbb42e558b6251871d268aa83595bddb648f2fa6d89faf231fb33095d5862085d673db2b12d3a4781fb6dde337698eff3fe276baafc712a3f99a895413b27fddcd94fabe6c999689eaa943305d445101c884f332709e9edc25ca90e44a2a713b5dcf8a8b882ff94446664a8f9ddae9b138669e59c0500aade026b8ccda65714f78d87547b29b289ddae9f259658cd673bb146e1989e9c4fedd64a719b7f98677c5b2f)
(pk 9 26 0x2af157b0f18941fa268e91bd731c5b6567853c656278961ec8c32b848bc66e76ff1b58cc4be6c9ffc689b2b17c61c74455b1285cc6a27532a24e7ccdae5d65db91f35fff8e17c33b744ca2c7632711dd9316282e3135d3c934a439101d364772b0db16c8e97c2fb5cbfd8aafdb9ae0fc4fadc949cf75113e9c5e59d5f552ea9adfee766a6c5e2732b6ed7c6779ee0fca727738bca38e18a5316dcd94f8c3ef0034f79d713c49f225b9860fc2f9391d55f4e2f2dd8aa22ddaf67f18231f29c9dce51c76bec29dc0a422c7a9ed4e4f3dd8e6627a9a8f93e777bb14f627e9d2905408e7df238827b9999cdfe4fc6cf0ace9646ed713cbcc713ed83da7a5474abe3ed977b5c7f1b58b1b18ed8c51fc73bc958a4e62a898adba71297c288de4661b4bd48e7bfdbbd67f193e1b89c86d948f63de1014c54e8dd4271b4cc1b401217e8ca58d89f1d98b23373fd94efb732dc6621abe44aab9651fbc4f8ce3a63db319791dc70d8f1))))))
(br 123
(pk 8 27 0x18c6355e157866bd97fc17ca8c968becf6e8e486bfc5d0a7fc5f41a6d8cc587ebf7113bcaaf5bac76a57c3c276e2bf55e919f59f52b12bc5fbcafd381e7a39bfe974ec1ebf258e702af8f5073177285364be388a98be319f8bb14d81e67f7957fb9ff4576b1cefc6bf5bb5102e6f0c7d41d8cd6620f05d8eef42b1723d4ea229b6eb17388be32389dee62a098f422fe811b8e68fcbfc5c238cfe3d6e8bec7b3c4ad4bc22c046b8ebd0aa5d8c1e713655d06ef39205190cc58284efa74dbb58af757c6d6e95c07408f485d4c58cd1ef5ba76e21ed2b12b10b747aafb15d54eb453ad636a22685466b22b3d8f5baaf2ba9d40536ef57d07d90e3b24ba1873ab65ce5fc9)
(br 121
(br 71
(pk 5 16 0x6cadd7efbd05c2aca2b6d95d3fec79b6a627de1a63a49ad472186e83)
(br 105
(pk 8 19 0x138141993b2ea40de9fd0306e1b41e83c951c220137d4c366f98f16ea673a9d437ff34586cb3becd9664596294cba97ea02a18c9c693205920f3750e3f28e07ef8c7d19fbd2b89bda1f5be09628191fa9b1902530a8ce6287c36fc19f2436af7ab51ff639d9bf02a39a854df06d7aa396f2cb1a18a3c080b950c747c7b75ff350aa1d06267d5e9a6790dff62ad0054ee9a4b70e45298ce5a8321ffe6a1509ef)
(pk 9 37 0x10709b36c6c51780fa0e85924d0ed96a3fef50f86edf259fd82dd4e9d455dec8e571a9be4a5ab2a152b9d4ca75405c98b0b65b98c4eb577e3c3c1dee482b76b7a350f56cc657351b4c6df1ba16f286d5d1aba974a3c095c860f8b18b6e4a8fb35da26afd0fab25707b3ccf9b6377d9d0e58c8656dff0a83ef51705e12a70def4baef26cabcb3a148362686e638ea39059abf7b96772a654829b7fc5ef72ed65df9e35c358a434a601f1b4499f0b7d4751b80e2a22e6417de8561f18ec521b7d4d18aaf9b2591bbffd441c6e011fe4ba4c5e905955017fc2465befb62f50046d8737d4c6bba751577a74a75bab2ffb7c25ded70f33d579155c4bb597cce39190cecf037b3a5b6e2203f517d24a933db28989d6a78b3d7005869ec5f226d6c56325cd50ec71619c3c9b03f526f7c36a2f75827f0a7ea676303d898f86aa4d1d930354d7db7e050685b2b64a728978b534fe0dbbceb3b4195b2bb64075dc9)))
(br 99
(pk 0 0 0x0)
(br 110
(pk 6 16 0xda8e00b0da5225c37470f7bc06f299dc635902fe4a8fc2bff1b2fee40dbbf0fc0743b1bfe87ca65abcf7b732e283cee63b381bc3f3977c7cb3d34491fccefc9df5)
(br 119
(pk 9 27 0x7b2afd90670f19d0abe0f2ed380a19ded4d18f0f0d8ea6ccbc4cee02a9ad16a21493f8acd9d17ad0cfe1e79b2a60164174262ef40d4acfe6ad96068434e33635fbbcc5ae81b64c0d7865385b7b819d4233aaf5b80ba77798975b28701dbe2fb19aab6c510f3829dc50a8cf819f174ce1b8476b8da0b22f357bb9d8a45c4ac1bfb12f9e40efd1f62bb49d13a2f3db15efd41be385794ad17e5a948b72ae762f9e534b75907e5215959e8bf47e3fe9d072e98b5dde81b9cfe0dc494b826712b31fcd92f3b2af2fe56c92e1e07a6ef4c72e9681619c62f8e979bea565961ccad975c6df3aaf5a8d7762c16e3e791fdfbb4338780d99f7c6acf0b9ee81c7c6a4d33d88675fb29ac3991c932ec181e62fef578d162edfef6567e31c557ec91fb3db2a736744d46d52b2d2b27ac13641efec5cc7beee30d55e7a42df67f3a3)
(pk 8 22 0x73b1638c4ba8994d8a9dad2f60642db20383dde55effdba5c86bbd1348f6b31d95ff96f2f8f0367a029688a679e3adbbdd9f1f1ac8b9a3ff8e8f934ff94f8edf2989aae277d7b40b8ccd6dac05b75b5da5747d888fe6a3f6fbb6fcce62d49299440b8c3b7c71d95492667df80e9238bf99d579ddce125d07a06dd53929efb2710cf8a24a1675a3995d71e24cda0297aaeef6a6ce3)))))))))
(br 171
(br 122
(br 145
(br 123
(pk 8 28 0x1fbe45afd299fb0e8504c2376dd2bebb2d7eb5cac1d647523bec373cb88e1a06694e8feb47d77bf08b785a3d40909afee79e60cfd35d98e2229e1936cd064b27bcbfe030fdbf38b91a90ffad98be898d5fa4cf84d4f2d4262c19b9fa5fe414dc70cee832145115e401388446e96c43b6ef237ecbf4fc61879a66a2a15b37844d44cc5e68f904e24f37b9c6af38d44bb2882ecf6eb043757cb502726af3a616e684ab97e20b1a853f22b1897a66f6ebb59e7125159db6a4f57caf4e2d53a3e574fde5de618f5a662579a5a6af9a683bbd055fb4b8bfe4527b74b537408069f)
(pk 9 28 0x844bcd07daec79bd8098b5edd15e4f389a92ec34b86535586edf00849c91641e429e8fe6b6bf5c45f1e5b51ac6fc69bf2feac778d429bc1ba9b66c7a742affe8442e41fce69f0f6e3c31ed5313bbe5b6e18872a214f33719da665eb2b8b7e7db1e8a34c3e07bed4d298259f259b541c4dbf637e986ef2ad164e449de07cbf3d35fb314e3643eca31453528b19dd57ce853bd6d5c328f3988494cbfd8a46f6866974b4d5930d0a7db58f58f66804259d277d5b15e64fbf46d1f6cc854525d72ac532d4557f2433e6b229fb8c6a35bcfca35af32b38a595f7869e298ff1aeddf35c3c7994c9e26f9408904a19f7e9e8e243f5eb7eeefcf36f6d95f3c8507a36ffb75be3d1cb5288b4a26a531db7ecac8afedd3cc3bfe439954b256cd8c8b76dfd26f10e0f25d2f269e71cfa766ffa375634dd83dbed9a37a65f86e51049efe8bfef7994db66ad9e785a255c57b980f396562dfbce9c870741ecf3ca5892e25db10fa4445d145f2788398663d6746794ee59d6a039cfc9be5aca1b4ecca5f40829874c80e7b7fc93d671acbe8133cf50332e9a26fe2151376b7fcb137d16f42be6e9f))
(br 120
(pk 9 32 0xcf2fccd19df95da22fa268dbb4944d46e57f089479cee7dd38bf516a3f9476639c12ff3ccbff03a456cf7c03aa04b96fa349423b6657cca0e5337c0681bc2a767b05ff0065ae23794c0353b5e8fb66cf6a1fdae6f5135eaace8d2541a9dffca344fe94ee51e7fd0fea30e7e94ede6b8e39dae83fea1d366f3bb1c451bab349550a17242d4a454384dc73898ee741d3aac32d4e5df762fd9f553e310df4b63e562bbc7a5a2dfd1f4e26b7ebb229bd922f9dcbc77391881dcd2cebfc4b0390b6acf84d7bc4fb7731f8a63b358a772759583b07c4b075a44ad26f318b34ca4d3264a494e780c6184b326b4cd0ea5cd577afbf34425af2599b1a571e9268d9a8064244caa28bfd8a774f8a6c71ad89e79e4cf844231bb30c448fbc56509ac73453267d1b216c759c031ab1d26335176673ad9eba88e262777da359ec12b24cfa1c8ad9a366780d28093269319acd6c8aed1de344cff38e78d2bbb48a019ce95ded71458e4aee9fd5f9)
(br 115
(br 166
(pk 9 25 0x66c957c7a9baad540c86c860341eac9cb9d6282d8e7a44dd6bedba9d88b4b7c129e406b116e39c419a3c383d55c354728ca7da6eb5df01a406e897872841eab6900f2c425feacb1597e59e199e13b8049639731ceae1ebc4fdf19654cff364eb9a5ba3700f8791a65c5f26bcafe9f886d3961ac900cc7e5d135d96acf88e75dbcd7b44dec3472969ba9c6f0fcb8590250b0d55bcc012aa2ec90789d3d002c7a9d37c5315a403f894eee6525d0be2efcf1a406c5cb17fa3466c57c5e163d9eed1de91ccbf60ff230d00729782f5a226587351ba24b5441ee67907be265a7213b9cf7d4c1c3d2733b595d71cdbd567c744c7a98e73708e1a29aad2d878e7e10dc3688baad93aeac86f9479b964a11cabf960cb7e8f4f0f9a449b95aaf8fb7a5367a1c131cea98fbe697131e1e69019a46e57d57fc46ed5f09a4bdc55500de1078f7c98a0f793220a79f1a71f74e84aa556f8dccd7d9677ceb94451af9a236b5d0e9e6b81f0bcf4a396a112f272884641eedcb85)
(br 154
(pk 8 27 0x3346b128a898177384b1e41786b3fe6458088afb316f3cfc240dccd785a019aa290acfe5bc816ddc6f498de2289e8996f205b35b44ef560955785bfc9ef0ceed9a3efb55eb996b865acaf0a3e1bd888e61af15e852d7c732bc9988a09cd19b471714dee757d8f5b5cf9ab5e0f6490bbd0355092058cd554842957d928184fd8d7e102ec564e51bd04fb3308b0cc5731878e3342e4d6bd5e30c636d78466c04de116519bc3953bb1c61e8b2c4d53)
(br 158
(pk 9 28 0x1eb44cf03a170a79fb36f1b3337df9de9267307a80b741773e8715e00aa8bda2f346b5866cd67b0c9e3786f73f78e374b46682b91cd1c6f0f1bd92cabc3c7e291a5fef08177319f78b51be41eb9a099e2407ed10e41ff7827cb75ff3bd3cd600485b66de1936cdbaaa8730e7677a1df63373802c5469bdaa520eef21391783cd7199517fe330c32e574b785f1a211b9e6fbaa1ff9235a532be1778d689b1995cf43b1c95cd70c4a275c5a017b347c35b134d9ebd3b14f2cdacd9e332d5056c664c3afb8daf628cc9d1351ab69864a15b202326977f46c6f20ddeb54e51d8633367e58fad8d9cbbcda595366d6c664d14f13b53b598acd3e8cf2b1afa38d7e61c8d2d538b5adde619073b634b31a0d1aefff8d9a9a35af73eb69ce87e758d95b5329ac8d5a32b6b5cde42ffe39e64a12c7198791)
(pk 8 33 0x16b977abeed3c999f623ce216f8d55b5d70cc6950e195581f9f3acecabc85262de2b86116575e4177e591a930e635e6239e4e4cb5adfd132c6bc746c1c4b5668915af41b151a20dc9912d5bb9dee7dbcf241f1e1ce7ca558f58f39bd2af5ce61be11008cb95593b6b38e393bd76bc9ec78efba5e73b664ad7c6c414980a57852e3d63d55dad735b159582e73c6894cd8d3717e78cf4a67e3b1d3822cbe739679bd4ed77f345e73423488cd3b0754ecf6fe3a99f65c37fddaef558461648463ddeed5c3e7c3506cf12ab98171597fb7d9ec4ee619cf8c4b4ee7d9ad129b15ae24310c4c83f2c7d12d3b9d32d1413958a1987129c7ca0c4a66ef3cbf847e719695e5dc7137e36b94d9a5f))))
(br 111
(pk 9 26 0xabc301fb1f49757b9d8e6b41b90fb01a5386c42030e6af3312cc8ee5e396200ffdb9da6ec6babc51c68d6cd1b22fd929579579b6f16391a5709209152ec6cd55e5e2baaf332af4b84e98669f3ecc65e4547c1b46c661795dce4fe8c18166a714d44527d9470427d8e9d39c9f975fdd8fbabc5e336564f957a789f7e451ac8a416bd45ff29cebb32df89d6a7f41403538fe9f17b1cd9d5ee6429a97e511793eff962791abf2789f4b4a5163906c4243c659129cd319a0e5751c9795de73abc42d88260c4f4f9dc1e39c248a284b975c7351c6642d9ecb72651997839a748a36abdbe0f213b90b65b3c36e9e38afffaaf4fcfe3344c4d4b8af27dcff66a149145f35e124e852cb5139826fdda68b9d0a2f957eccd51353b2c8ad793e076fd2b7459f288bcb8979d7a35a8995ccca8a73c2b05ba2f9dddaa632d297ea6122bc3c35b45ba2bc7fd5e831ca893cbbdb57c45e5cbf12cb44c225e6a4576e68c77313a4ad992caed735e5304033ba993e97668443ca242cb6e8af633b79)
(br 110
(br 121
(pk 8 27 0x176db2b60968fa6f39cd0aca69b7930d827f357fd8d1a0efd914124ea895c517fe362dd31e97e1e3e225a6cd1e8bc941fb31f6e46bf38e794f887813cc6fcae2bbcd70dd9acf14b26f573666197977e43edb6af0bf2fdb2ef9c96499ce25edad1e9965cacf0342f3fc73afd2a05fccb071cf7b0a1472b5315c8abe1d77ff1690f57c15a66b879070c47b7b7e0f6331515132fcbd56e7122ece6fc1e25d9944fe126528ed8d67fa264560aaf3427dcf7a7fd4c034145ec7fb2ec8a8983c6aa207e394da24a4ff03d3eab73b4fc8d7bb6331eaf28a260df9cf3a64f99a51db35ed4c755e8527dce1e2bb6eac81ffd01d22d3fb2986d3228d376ff98abfcad355986c58c6b5132b4d5e696a0f06e515fa1cf48d2298b15e60f69a7d8f37)
(br 169
(pk 6 24 0xbfac9bfcf2d074dca60da141664510bc662a53cc521dce72c0679c14db9498f2a0f1795c39f2f15292bb2a14e3864cc9f65)
(br 133
(pk 7 18 0xc58a63efcc66663e731fdf7aab129e635a63d08ec6cd28afce4bdabcfe4093a72243c8d791299b34532f19b2b63c6904d619cb29fadb579ce9e37e339d44f2737e6432b10dc4f42216fa6986d0fa0a653d50162f92080c234bcd65362dea1495f79cabfccbd19bf2ff6dde1998b153f228bd8ceebf8110265cea26980fecabd3f5fb193c8a7da8bc36da1d8f37)
(pk 9 28 0x10701a068483e91fe7e25639d30bc0369905022577324bb9d0f76006e66e12ad288a4422f0c8a614ab2b92df38521e05e03e1b98201e900665695c1ee4733730c838505ec77261a5bd30c3bf7f27f14e703d8c2b66bfc148d28aaff0824944542d459f2866971bca1e4285b10695e1993567c936313e8507f3e92f5cf01a3cef42cda673990cc43cedf48986e0300672ee0aec600b93fe9a020dc5fe096335e165c903bf42e9ac82463b144c2634335fe5e00ccab44cd407c23109ec7c0f2b9eac1b806a025a0f699ab2a42bc4bf2f12e92bbc3960a5cee7c5e6a8d8e606c785ee7d7b4c031929aac9ef08272e0a6590ad35e80cfab8cb723fc6dd277ca967e3594423cf5a22517a36576cda26b31228932a664f44c9f34f38376ba26d7aaf647651993e0772c9ee73b8f7cf17c8166948cc6d033e1265ca803ef4145e45db69fb14bb0bc83bb30568bfe7662f985642f93f94451db738079b291fbf2d0535198c7af7a633537a14653f6da165721ce96da0b37042b4febf28b981fb))))
(pk 8 25 0x12842b5cf3b8af76805f2c6acbabd76cfc564b5c84fb399ddbc17656990b5f57aedae71f89aecb0f27d6d8d234be31caf6239d65b5455584192dcd59698c84e2ada42716583efcabd7ee72b94de11933c67e3ccd6bd929d1edf9ac339646e93499b7e735798e5319ecc6b451cf3e299619e94f8e50aafc866b5e2a3ed7aaf39ada62426f15ecb51053ca67c2a7e49b67e449cecabcaf409c4736bcc4a6bd67afc84e2ab42b2b797f4e18f39b36295b2bfe2694fcd6d7aadd6c9f5fb9d3ca5b2d02c9539bdff4dc3c27dac0fd9ed78be62ab0938ebaaf6f5ebc84bb59a3305c07e8d9668fa9d9ed7a7ee742afaab27d7ed76a1af3b34deab539ca2a55a254f))))))
(br 167
(br 145
(br 154
(pk 9 28 0xcd3fa48c96f3e14c4e5354fcae6f1aeda69c669754f1247a5f58248f248937e1334d7e5baf2ff740a72b6caeffa2dba8d8beb5e6f47c4d04cd4e30e098e8c56e578245335a29963a2bc131345391e0a4a6c4572d43457359896e682578a3e26ace53168748b3e2cce7d3c637e29f98459138c3105b6bf5fc8571fc4514d4f31d5fb18a5de9d88d3c496f3343dae9fb75e70a3cb351d149a8cbe595784fecd2bc86ef04bb9d5bdae9fb1ef308c272b4c076d8e1a8096b5c863fd8f45118788e786f26718c242398a06b3af1435ae83e5ec6c6555d4d8f2f7cd7e4f9b23e368cb7b5f7504d0a386122da8a63bd6bcca13466bdf9e5dc0722c45f2923ba3eef5eb5cae03ef38e8af3c3650fc5c6569124947db3298125314db9dc8a40ca64965567d377846423b2a47e1a73f99178cca8b211508a7bb8f335d4ee867975d713dbcca79d724e2e09312bff44fcd7488de934add1683e9491134876a22ad12fa80da3368ce233bfe8934ecc31e9669ef914de48cb46e73a8b664cd3aa9c28d22496fc95ef373)
(br 207
(pk 7 28 0x8eef3486ebb35adc52186248a3518c36abd7680973359893ce3b6ee238109e8da4da39991186e92233388fbc8706dde5a8108e33a10490fe88d0ceff0bcc46237f9f877ed73a8524aede6df47d3fc5efc75867c01190a443deb730fc8df8d30c8dd79d7b49ed997e4d1c3047b717d8be3cae45)
(pk 9 27 0x630effa867c011fece231488d8c67451206c2302bdbb09efe86124449e8dbc46129422e96500de18788d8c85af3132f326c4611c07602c13b9c447ba03f8c922bd778b85f62e66e3409088c360f33c748c92bce1459d8bbd8d80bc26f219a46ef31973049dec5e66f278c9fd8f47d8bc390cf988be23c6ca5b53c8df30efd201630a4d632638b5e88619f79a1a469a71f8b31898fbd16441c695e21bb20d1f76af16366a507a0180d31c2c88d98c33e357d333ecaa99f60281bb59e2423de64598562fe570d8ce2871c7b4df62c7baa301e2496c792a78069ba2c4262ecd186d3e751f5ba319f74d2fd4318dd826f3e4b7864925356363c4921a3e4b602c7a3586ed2107e53abf4c98bbb615366926c25dfdafd333ebb433e149fac4667d86c5c61e5f233637c218be68ce8d16f2e75dad666a3e73ac56e66e37690847d70cdc7f93c87a5b469e4471e8863687c865ec297bba00a6fe6350f40088cd56fb673fdfa46d69b2a24cdbb0dc64d617fd67a9a7c99b2c84d602efbc48679d722fc2f37323f12cc48a595b4834241879ac9e33b176033fbf)))
(br 180
(br 151
(pk 7 28 0x328be4f45c0d3f13dde06eacf1790959f1c35656d4b2c7857e1a68bbd2cadaeac79157fa34d177cdc64d7a194ff429bbbacd996ec81c28e77f724293a925e5faca1245977b45b6d7110c7a925de4dc59adba6ba6caf1921aed06347af914cd56e973065dc453f1dd6bfe711695e3ba8082cd16713593e6d923988f9429406eda79630cd2e7f1)
(pk 9 24 0x791e66f2b74f29e218d14fca8d5e3fa656a35f944822036e96e5835cbe524d3f123e6a76b74f2c98fd0af0a3e79ca49d787113766e8746b1601cd41d7ea2d1fb690af24b6856b963bd4c1d76b58128b7afe746b1a8c478cd241a42e3c1d2efaa6e110f24be2778370e820376d303aee27b77c22789469aa33c25ac90da68ebc8fa7a335e930335e6ad24b27888effb963bc714748e41ac687f9a16a5b6de969a6e965a876998656cfe0f419776e4594756b163522c8c6cbbdd116dadb44be9c92488b6d50e493251cc41e329bada0ea35e165fd116dda8fcd7eec3bc924fe5a6a3535c5ada8d2e1875197643cb2dfe492d21d2d1b5b5967f45bc8961d20d07e1123c6e64467d0e43f1ac23a2314635a2a35e796314908fc4b3fda22e68cd8198b9d649248d7af8b7863cebb51ac7918c4be46e699a9339d7f45ad11bc829cb530290e1f9624911c693dda6b353b89e7))
(br 190
(br 105
(pk 8 26 0x1956e4597795d3f689865b63a60fc5be79773ce3469ce6bf35bc636fbb2f12f17568bce53990e579bc0b64edddda8ff1c28e68746b074131f1123e2e43953996d37f3b9f1bf8e6fbb8b08ee96fb11e5b514d183e15912b83a495baedb304dda8d126381d5e2a2b68be3be3cb091f8bc753f2d2b92671398af76b2d764546b184b7f7428916cc1343926777c5e56eed7e9c4578ce9e186242f6dd6d47ddfcf8a4df40edde1a3ec4783a42c838696f1fb5eb6e89cea1a62f8e005dc779f8d1c34e76064f6f2dcdd73e5fed38b8674f218508ff7cdecac839e20ea3e5a9d9c4ebedd9ba42bb8d32025eefa2c2493da5e93d028fdfa22339af732135e925a775da373473ecd5b4f8f6c0d0a45935a35de699f9dfc9ba8fdcebb40130c0596856c779cbbf)
(br 120
(pk 7 16 0xbe73e5e3af35a8b7cbfe76df0dbfaf36699baf19de50e8d04dccd9dd81973794a74bb9e45fe4217bbb7d026f4ef1c51c919d8b8d3e4d2e6ed388cebbbf9b3c909bdff6fb0d2ff7efc46fe7)
(pk 9 30 0x2d6b6b5ea25ad745a528747dff15e158a5e51a4ec5332c3c250ef2a3364dddb7dcc8696d7a5fa123a0f45856454ec79e58f50ebc5e5ccb79c130232dd502e6de75795e25362ebd2140e38e6c765add78a06e7c57a358c9edf5e90b0c47e6f7fc8ad79d635e4d2eee6ca97f995424f632eef4cbd32f17be58697fb4d768717a2fe209ad34ddcc23904697356d16b390dae31d030f39bcfe2791b92900d09e79c5fef29e17e1b941eb23a17c80600b4d7e6f2d1798681af59502c34bfdd4c9a48608a1d9546d1adf41e937c57a19bf0a5f88ad7fc2f76eb8da810bd7e64cb6f732fdae1362e5b7c9af7689a1493c1ea145e5b5ce2e77964abe6932c5c43368ce81772357ecd28a1f5650e4f1d75cc8af3784903cb22f9d8bee9be216f9104d16c957cbf856546d409c4658bbab5e6e10fcacef30a4825361a125fe9b888068537ab2337a28afc3c69c5fe25e261ab2c6ed6eafc238026b979af9a17a5b3c45ff6e4221a98d743e42241127316df3ce2fc49cd036026f639032f79739e8b727df90b9d0336e5fd)))
(pk 8 29 0x9f0e3798bb2916888ca3b5e457e1165c3b67ce9a6064748a2388b8f35e935117fbbde13593db3474ee39a0eb86fbf269ff2ff5f1a5f9aed7da2f937658489a46f2d1c63384d1af47f9520a7eef47c4d39915f91f6027f8d1cf5cde793ca3773297c5173e45468908e3e4d9e5451f049fc88ced138df91fcacc7a35a97e4d145ac967fe23871af6b662fe69809bf9d95fdb35bbf4cbd44d01cca64515a47f5d8ec1389acfdff8661cbfdf46ccb164597c133623e711b7d82ff8c9c5faafbbbb71749103514393c8db330c5f135da49a34af11b1daed78479adf4591fc7bf3ff6e63cfc772f9ce8b761fa87bf38e963d949e26b66cb3f7b53f22996f59545b17cd7c6c95da6d166f197f7cb1df12f))))
(br 112
(br 182
(br 173
(pk 6 26 0x2500becee6b73eb861257b74b2f211c5eb6a367da58b66c4f993107fb9a04f97c5fa446a7d45b389e766796234b2f9d93ce3)
(br 161
(pk 8 23 0x65aa9fd57fe918cd1f8c572d4622afa05f665f63b2b3afab8607e6f6547fce9ac05df6d591d2841adfff048bf8cf8536b2d847ff795501cce02cd964e8cccb72b45b5783c244be4673f9acd881fe9fbf65344d2d8cea701c94d5ff27eda7e9bc4d5b536ffe3349fa67071dd4e25f31847cd91b127c3fe9ef1988ce6727de51e83c9669cb7863eb1c466776258961dabcd7f920e5b35f8c88cb53bbc2e323546cafd3fa6dff7d832de37b99ff6277091ffbc465f10fee91188495fd97c8d5ff17cccf267d9)
(pk 9 32 0x777fd2dcf90fc8feddfa6f19c0fc1757cffcb9ffb861aedd0769bbf2b12d264b6d4247d168d40fc883d55faa77791f62b864d998e4629b5b8cd94641e441324eecbb62b788f919ae02898c83d2eaf96bb5faaa9bf51cb17c98a8988fe2b05566d9646625a1718a5972ef6f5517abe7fff51f633e60d5adb41c7d19d05d137694de4070b7166e3fc73158081d0bebc3be0c868cecac66afbe25741d8689acb6f4d9acd734cb0bff43cfdba9190567de16537bf63e128b6c16568fc8b346701d4e6b6d2dc976f656b69ac962d77092f8739b3b82e5ac575657e91adc40d3696c0fe3e8352cc24c3351ca1f8fa95b23bc6c8a5f7d46645c7d3147cef49969a54e81316519b3c4b5da3271bb793a9fcc46673ac8e639994fd4ed1310a46670d4c0a5e5e15da2da9bcd8a415397c736290c5f482852d05c2953a066c328f852806a7ea7523a047a9b79b448bcdcd90fb97d979db9c48633a3ebfe40e89b27f9a4e2bb3fbff5f0525f34cd82fbf9864a5be46a73c7cb1a8d66ea8d5f63325d1bc8fa2fabf5785f65552d52b00c824990d80a6effa6c474f83e9135e3)))
(br 151
(pk 7 21 0x628b7ecd44d30c79c5aa5a972b6f8b93fffa6996e51bdff731bddf0e4383f16bfe8fd4c62b2bffa222d528d7959fa9e30cfd6bc7abc79abdfa9b93c0345b20b35e1556ccd6663597c35d5f4eed)
(br 192
(br 158
(pk 8 25 0x9610b7fd9130c24821bcd1fd2355475f1fb8fcae3c29b53b4fde3187ae0c9190a0489bf016be063865fec35cf852d17858e89b5d1f4fc2e6bd95bb9f6aa0f3fc224647e1dce7769094bbf4835947fa51ddaf176f24bfb7eae1a5df162e46dc436505c24fe69a534edd4e774da78ce6b88cdee4be25896dcb7c643f7a8e11fda88953cde233965b9ce625acbbd76575527be3a4539b26c8371c67ff93f255bb2b5c344c1eaa4f398be9b08c7d3e7db2d8efd1c864de4fbd79ccae45448c51b712a7dae33ad23e5125adcb4651bb91c89fcaa0a61f9079a4e7f5f11f1fb9b10dff1a6e63e4f96a6de72c7f83846fd00b2a33a7d9ca8be24b34dbc96e5a4c655c97cd7b2d5c69d7bf51b2b8bfae7db1fccd74f3fecb2782e2db72ba5c5)
(pk 9 31 0x21fb6427829ff802f0d6ec487e9f986ef7858a95958eac419b14f8e8c7173469c23b344b16d3e5aff95c829fbbd07394d8477e89a18ba1f4f3add8bcde139f144fa7786cd29ecf82e0eebc6265b5f1d6f39fb4196c7fe05b8fde647f8aa724c293f7ec177944f1c09f9f95d8a0ba3a471de66f76b363e799b31d2f82718a6c53ab968adc59f7396778939bc8fb62907f44cb299dc026bfcedde12b9e66665cd31b79687f7858c0b7f6332bb14b5ceb34de46a3c74d7a1c8d971b23a4fdb48824c4ca69231265f202dbf9e7ce3a7de29e5fa9bbcdcdb33cd86a98c46bedc8d87f1d5b5e177b014fcae53cb04a79af6594dbf65546247e89aa90b12170e7f6c517d1df18ffb2972d3782eab3611652168739aa82e05b409bdff7e8def32be59e66cb71d4444d3e2f847d7))
(br 163
(pk 5 14 0xc58ee5c5d195de6a73b847b72dc8c0e39a58173153a6c825762bbd8f7644b75aaaed)
(br 187
(br 158
(pk 8 35 0x45ff19b72d41d9496f0cae537841ea28e905e643cec673484d46f344d1dc515d1311c153f77b51dd6ec31195c4d3b8a48fc8e96c7f2c19b92f8666bf100094e3e0e96bfef8bcedf5e085ca3659279a25db434bcd13cb19eddcccd4f23a42dfe6bedf5c7863f8c339b1183c66fd40dd52d93b8d835b4f2ec2e05d0686736117fc9eee43a6cdf4965777bc28d91fb69dc859a899190b973bf184b9b5a9426a3a20f8453a8c9e423923b16dcffe8d71c217213b7632dc9e9472f89093c5f408cd2c05d188a8ef08ceef17d9ac6c7bb3bf5d361351d08576812372c7299835276e099d52c4ba8ad77a6ce752b1e58e4a0396c64ae74db5de12090d7cef77fb)
(pk 8 35 0xfdcb2d779092caee429785cf8cde63e83d941741dae89a6c4465fe8cbc72bb2a8c5be63bbccae64c139dc7b5eb865747d67da49e841ed7653cccde16c88d8fc551668d78960bb1da595e5919afc5907823ca466c5317dd51d44468d909ab2d292d1151d16d3689f3a4da7c7416e9346a2332588db3fadfe63ecdcea3eca12d44e763af36c913160e6de689a0f4da99ce92de6c5db2ca0f4d8ccd417786d9a26cd01d16c5f6bf9c23a21cb5122974ec868a2e7734b6cda7e26bbdfc8fd863c23351998eff67db107913e73f72a89a33665d7c666b1fb4074eec516c70de1a5118a383af341ca6d98fc95363222255ad9b105daf45b31e6bb5d5941e6a08e3f19c5f4b46486ca83b5fff6e8f8bf7623659051d768f58e8f95c37753fb98d38ec64a7fd8eefe225a7))
(pk 9 27 0xb730db327adaef08b6bb0932b5eaf88d51f46095b577abc47c8f9fdcd5eb6b11eb8603a6c936cce255f16e5c23f2e12094fabc4d38a8e8fcee6bfa47d6a527faf097f44ab49ec4abcee4b4eed11fa3c525b66fb2153bcd2cbbd94e6aa43fe91f33794db911db405eaf3890aeca6cb2d01db35b4fa05e0e7ea4f1c29eaf725f000de5a696c87d4adbe24ba33bd5e2dcc32bb6eabbc66f890fc3734dcc4d6cd26d7bf52b1708e62caa9c27184b5647a7ed5e658a507c3702e8425de9f95dc824660db2cc5d53f7ebbd1a5b3fa0eca35737963511f78cc3628cc8dce83a3264758a268b655e4d1f64b43b9eaf05cabc9aea4ba99e5882930dde8f95f2d131f5af10b1c5b094a0164fdf641a7320e36bd1db7157baebd8e9cbb0384ecfef8dbbfe8dae190cfdaf53a6d9a8ebbcc347d8d1345b6ad98e75895c96697fe1c7f8c303a2642cb5b6a2bb17668ea6f1ce7441aae329ce8a5ff4e96db902f0a59af772dd08574ea7ed4b762d9f19014e8af1dc651dd485bf58bb2cc5d7bcd9a8990766635bc1f1ceb13bb2cd5b35b557e3a891))))))
(br 154
(pk 0 0 0x0)
(br 102
(br 187
(br 158
(pk 8 27 0x9b72cad151d3f7399a2f2d3fa0694c58b7329f171cfe239b66f89fd16c705ce58b93b4a577798bad464b78c5f67936bd6340b4ba83d8b9908d688d8a0f04d07cb7785ff135f1d476a3980082e8cd1c783c968dea6720b14670dc1b32d0d476346cae7d9e9b3fa591c3209ddde21cc1ffa32232d71788fe2affd98a73b1b3d18cf927388b28c83d473901722c94679fc467421a8131cbfe9333a768b21efd199f8b8d529ff8347c8470c4d3f8be9b16918be0d9ca5c1effe51fc897bf102e65476333)
(br 161
(pk 8 29 0x3245946cb19b8f4bbc173bd2ce46586b998a63d96f8befe87235c4cb11c6392116b324cc7329d1e78e640b5648ccc45f3892d68439222d24692649e692c53165391191658cc18d9c684735e1766b77e26539bcd9531e5abec931998becf450cd4907adadf636bce611e348b2d63da658462d989978d032b3b22fb3c46b4e21cf4b533d2465d67cccb77124b508b4cabe3301d8d47d960f5c35014389a4da48968191648a83cf17d8f2464a98ca1d964b628b4bec7da0ccc48927e294ef1a6b246df20b3c65cc23f10f5255f089988e1ffe22b24ce1b3c98fcd4e6cb3cf3f1c23c6d2bd7fca6fb3bb19f07bcd16d8a491177a6c64b4c7c97c717)
(pk 9 30 0x9337cc796e7ba9ca76f33ec2390d04d70c5ee75de42c8a26a6de6cf53b54912506433598a1ce226b1732cd99995e2bfe126a3a2ce5ff18b324e78d5139d98fc5c33a7467df8439bdc57999c6217b67c7a7eb6a8ea7cf733fe236b965b9169202c074398852d27739628cebd334b74a7de2904ea673261d96e6668cb4ad59599bcf9acc423b1d8a5d96423d3f9c9c54e338961cd5e1cf3350fcb87da358d2dc8ff1c37359890d70c074919b0e6a65a55b9275e8c4a62b9b3496873fc658720b2d9a0e8ff388c7e7a4e2e03a8fd190fc834868a739c7e9b6490b51de6ed3583b8e0763eb692c83be33f3586bb58e4b11c089361acd626499319a67727f2d33c945f502cd6aa38866ccefcea755659add3395d965650d0f8e7a58b9050a423332388cc768c71c8a7f62cce2a564ac96bcbfcf7fc71cd3c3968c46cf79b5d9aa569b6965b2e2e1e127290ec5dae8d075be6a4b38e9798bd3633f116f3f7da8ec5f180394d9a3d337282bee3c1ef0dfb1708e422079ad135f8b90b4fd405de0e91417469ca8e7f01d9647c474647f4e5bad335960f41a2db19fd4e42456cc673631d4cc711c8a9bdf0f7e26392979f665ff22d9)))
(br 161
(pk 9 25 0x3319a9b0b94d92c3482cf49f8a2d8960fce2424dc7c1e722d7316a7c0eb508ccfc88de4d41d493c925360ecb66cc9f21005f1079a94f16de52debd2832666148928bf66793efb47de50359c8a77cb3c96aab2c8d89546649867f125b158e4509347967177927fe7da8e636d63325e4499648a64e7865cada9bb2e0e39d55e530b96d5e995191f30105f666b533678a7732f908e0a72d886bd17c5e5a4013b96dc759daffb0e65ac7624b3fa076c62a281c0051463afcd05242fd8f7bc07e47fc9048cd3be921afd9b37169c559b66a593fb4909183dbef2fb330483ad999b4e45be74a77c606223da49f6cca7f891fa4dc334f908f66173454e53a27b324bcb148fad8a64fc7c7d26ed23d4ba5b192d65af52cd9bcaa99a504719b3596733f91719110666494b68393a4b5b5f65a67088471829f25a08e5a81bf88db7947324bcb520514737037bc6ef7b2ece65d38cf7141cd5e6ef792299cef27d960db3c6779b290cd21ec7905594dd86bfe816da16be397932298658fc895fd02dd539a8ce0f33d9)
(br 163
(pk 8 25 0x478b939e813cecf914aeef3c85c015c335c520f3cb24cccfaa6dbc9cd554d6d0f36ad7bb5b6f2f0a990d92d725b148992ddb9e5eb162da53269cd12517daf64d5e7511c354a3983e6d0a812197e8d5f769df07689172cbf2508e73621983cd48ffe0a5960a7ecc58a8396a6c217edbe635728c5cd4e6cd4e61b96abd16d29e75cc76fa3f3fb2c8daf19325df8c36af413cbec472279929a9171114c52c344b6d7a83fda99c7553df0d667698cb499646044794350a414c4df6695af0f919cd39e2ffb7cf3405d486c353720a075f37d2471218369b698c88b2969fd7fb63f8528119ca645de6ea492188e23a7d9)
(br 158
(pk 8 22 0x75b3176683ec3496447d67bacbafc6322d6e7cffe3ae18b3fb373eb7639984bf5b6a2f88afd9e9422e8519b1c8994f554d3958a07ed7bcc7a650b3224a3365cb8e6cbea33b24d13e9d52e6caa25f20dfab5cb58d8a5644b7feabe2f2b5b41919a719101733338ef4ae66cc7315f47175e2309b931c1d07a0ed703ae570d927f8aa9592f35f18f664a4b419dfe4c6d79a82e8cfbcad5f02e661999d939a3ed8d5905c89cd2ccd4ef17d6b2b1f56ed7846fc675389)
(pk 9 23 0x2919866425f36b71cd6fbe9b9c63e8fc6ccbf1463cee09a598fa3f08bcef8ceb6e56c93ca48239dd0ab698b15f6228c31e772362e56440582e7119d9249a3f53679daea62b6d1b89cdaef89044bab9e32638bab143a2d338b40e64b5118d78acfc700e4b21f92b2bd788c33aaf273dfeb66ac91fe2309926c34073ccd9e44995bf8d43a79fc4f264d3af6f8461d33f1dcd24478c6bf4bec663fa321fb2b19319c1ea3856dba8960eb98e3370cccec894f2aa4085e64fee3e31fc8caa80fa40eebc8ffe232b1de4fe6bdf4666e3237e1da774b924d9178413b26226fa9196826d95bb05bae61cde58e477ecfaa63b52285b7e6a8560826dd6bd8cbc716381c25ecb1cada9d82b764ba969aa752e2fe581d11f229fbbc662394c85a9d8a4996b3ce26a33b2c93ff)))))
(br 158
(pk 8 25 0x1ff692237a307b344f99ada42099ad1f259affd25ce5476bada8fb347d25bf6a8e6fdcf081a0cc8f66734b6d528c312a7c660f668fa8304c96c13fb9fc87dd517adad4e6cd1f506c13f91bf4964a0b83f0d7a2cd2547d8683a7f11bf0cc7db668fd6d0759a44334ad7b5ea98fd4c73ef6602dcee7daf007c9cc567c9ccc76b75c51f4aa973623e6b69b9f668e195c89bd7e4b08e578c65754c7fbba0bd696e1759c2920bfea727cdecac7d756cd8c8cbe31a06d78facf105d67c8b9ce6fd25a9d7edd1235c9)
(br 161
(pk 7 25 0xdffb9eafd3b493e4540b6c058c8e267b279db537313f5cd0707aa8d9df365141737817d7b14665b7358e8f910962be8be075ffaa2211d985f8f8de00ebc22c528ddcdc61280245ba11c96cf3792424d51242d91b66c7d8905c959e6f19fc4aa29aa896a365888b7cd58d9e57d9ac0465f1059b1999b29f5559c1e73e44df9c9)
(pk 9 26 0x40f3c6be6cd9df182cf2776487f7c0b699b2df19aa91b125d25dad1f20029271316991a512b98fd466fecbca5924e631464a29d53175c2573a61b5f1f890ebec3b41f9af7c1d43f3cb5cc98d795869fd0e979e7349b4dd54df125c5cf8c8973673a25f137eab6ce78f1e42465c68ed332b095a25ebde79f7e6bb340164b4c1e9b848bd54e64ee31be4bbf3f718bd95adc8bba1e7136fbb4c5d246abe5a2dd6497c46fd0fd71bfcf378e294499b364ccb39788f346bc65f878bf4e67b67fe1e1f29f03d2e434e50a53231eb1baec992338a331b24a4bf9364ca7cb686ccfd751da6c66f4dcb667d3b34245e456a6c8ffff25b6abf0957ed94fcdbe2fd09feaf32baf44f87870edaac90f913e44f1e452090a6edb115197e4b544fb99cb7dfbce9ce8966b18bc88b398b1f22d2b8607e21c349b3308e3a910f3897ec5df2b28c22f8ae1a6ec975812cffa3adfa488fdfc7e7e9cc8dbc40fdb173c602a61103f47d376790cb4bffe7517b3d7f6d167217db48c9f947efd3cb7d9e2c351f9c41b7e879d7fe496497f54bf466fb980f2288f11b7b1c7))))))))
(br 167
(br 123
(pk 8 22 0xd2036f467ff1c82af89d16f36208e39fe23b3e0f5d8031483b4f863bb986c645cc5da34a235dc284a9339a0ebd1dc76ba3b519031dee86efeb4ddc290880cdd0f3891f467f206d463d4dd3545ad36dbae61cf761441bb1181ed311237763c6b1490f67c47dcef121d3e39aebc98f6a3983ce3ce8db738511c0cb52df800d88835868e8523bd65e673224537a2dbabb7b0e663caf5d9abfe837e89f5a942ba7)
(br 183
(pk 8 20 0x73e3b5362d1ad79bc8aa7c79cca6a88975127f64c2d89b3b33c9163c9f79c7923b9f6f94c848ce7b26c8976b175d9bc3c49d70b5760f28af4d4296493d3f472ec8c45b17722e5963cf23b138c4791dc584c5c362de31749d72ec4e777fcd4672ff6b9bc8b5dbfe01a15245d68b5d8f24e5e7c3389e345d39bcd34d9a5952b41c858f6500cc7e4672eb5cafc73648c4576c5f6c235da7ce6c620896da5)
(br 109
(pk 7 25 0x1dc59c58c1ea380ea67d0319d1a2bf648601af4d95a3dfe83bc71868d4913e945f93e0a4fd876b1a94f1dcf89fa67d16cbaee69d9dce8ce8b346ec8a5db1c2fbfb98c71a332b0a330e657d34bb08ddd892a2d0757d4d19b5de65d3da165)
(br 119
(pk 8 23 0x1497e5ff95ac0339a06189f41f93dace2818ce6949867b24a5fdd9be9f023b17a6b2b7c7899577168c5fb5b64dea21be4fbbdda347a428501f1ccabf61eb89d2c847535054ed1347647383b66d6c759da6f30dfa8e20476fbb3522d3efd650cd451a3be3bab4c534a30360ed779e3c5daea157ec762e3398fd50cf96a0ef322cb5da642638794ffa3ba8de89e533119d1c4b8c497b)
(br 189
(pk 8 22 0x5fbb8edf11744819a8847fd7c445a6656c4d639dbfc3547ca09dc5f2a7dd41e47c42feeff1ad3edb04dba696a3383b2bc2bd74d32cb9842818ee9a1cc9fd2710f140682cd7a33535b6c790dd9a675d798e2e6f1392b58a28a0a448d6b435deb88221f0303da8a612874919c0f1ba23af516e7d87e27c5c97f4626b3f9bc95cc53586fd288678e95e1ac6beefdf916ec5d99c6b8b1341e11c0516bb51f248470090a06d212ee378484742975167f5d9289f6d18735113e7713e9e3b7b)
(br 93
(pk 6 17 0x3398d8a328806a745a9a6d63cdf0f256d986bba14a6ee88f23823aef28fe87d1a45316383ff50779a99b7d4ba7b34cf63b)
(br 75
(pk 7 23 0x4e93b8fa9a622776e2e711ee2e623d078ffb68136d6a354c336a30fddff4fdca35b1edb459143746af143e5d4918e322f1d18660a72f50865359dd51916b8cef88490934d88cd1a45253781e4516d1bfec6eaca2fa8ef3bb31f0a1b23bdd7b)
(pk 9 31 0x22f1729a49333598a3e3d40c2921fb39defc9e2eed9952836e54a587edf2ea04efb2a662fa629a4c43f8f22c635e3862ec51d76b5e8d1392c3e818526c97e24de27c5211c2d4b8f62ecaa3e1bf17a68296209c6c704b17fd10f0fddc6b2eb44b5af4689c9429e748ba518a69b6620a46b11c4ec6a7468b2990f1705224478eee11caaf9a8a7fa3b18974bfb3fc462e2d536ca2cbffd46454dd8e5d6b93d943c670ed095369988535ac8e2e3b88b1e3cc5c27f4663ba9c666f68b1b9d4a27c4fe3dfac61e31c746d741caf29a625d850d609b8eeed7867871257fb6298790f9fc89bedb43cdc4ba65fb4b4f17088ce071dd1a332292b1737ffcd38b66ce31297d198f3583d4ed317dda12ca3379a8ec6d72beec40cc9458ec3595f1474bfdb6b3b0fd4ea6b47a8a2c5cd4fe33b5c864f8af5dbd9761daee451ac6bdb1214eca340504e6b346fc0f149ddb3532e92ac496462ef1f1fc7606e256fdda6a8fbbaf17507bf5ce915030a5297ed3a709f6c945b32ff08e02b5ea7317ea9a074d04b7a304e30afa394d5f9271c19caf7e9fbae6f7b73))))))))
(br 154
(pk 8 29 0x8ca6cb689edac4d7e8d2ca3242835f63cfbc5078dfe7b24f8fe498fb3f106bfe49a746f3337fb2020bf3e3793f46ea73e665fee40bb65ff91e39213dbcc8229fea8e0f638f9968fa9ac79a83c64bfd94f6c519d023339838645346009098f2c530bbc83de64fbb9b2ae7ff0babcc47da30d51d5e1ad3e0280262149cd34967b0caa381311d9a3b334e3c4fe8ede27fcb198c9f31cb207f41e2088d3e6f33107146f65a9a6465bedad8c1ec53df9957968763211d8f353798b192a4ff141efd34f93db669b8816bcb32af33544c17378914d0913093165bcd8dfb78bb94d312165b1b0b0bee2ab913ef5c0bd5)
(br 112
(br 158
(br 187
(br 123
(pk 7 18 0x1acbea19d74a05ba6975bb349902767f4fd4660d3493ad35f1f1faea41a77533e32c7a9f651f838a7724990b192340a0a5b5247c9e5a9430e7e4a325a4aa9cfa1ad2faf35f1f217e9a905cacf3c796911ae38fb738cd9256357)
(br 191
(pk 0 0 0x0)
(br 195
(pk 7 32 0x31c6bd5dd67e3382e5a81a3c34292086e32c7802535488982ec66a42cb45f41467c345deb4d15e9cf6c518cd60ba37721c8fc4cf68e986772117cb4fa751acd33f9658fe22369c8e333ad7c21e7e4f7fd91c8b27b63c2bee917ceea3802a7628cd5fd92be11f28aea7535b2776286f67107f469fdd7)
(pk 9 28 0x4ba34fc9e21b1a554a4d6757cf600b4ba4d528fb15faff968ec19a319d23d8a5a2fa3e1eca731ac4d52277fcc31aa504c96236bd229a18af94a6a7fd466350f3fe84d25f23eff90d529e34998b55cd47632a5a461b8528fcb241f1eb383d23de1a9c4133fac5d91a41957733583f654d63b175c272b8a3cb220b9f0d6c67c7b163e56c47d1c7e499096b19f463cb82e2361a3ac519babf5070935ec5bb1cf29692c460b96a3ecad919bf496238243d8b8a3a32562bf58c965a3b27ea3b15b25a4b474cace4429a1d1a1f692790b005065a1babe83b5fe20afa5cd8a498aea680211d23cb51f46693583d70d8d28c5957af9bac69e4b14fe2ee11fa563280d1c7d7fd528f96b9d653b9cc1d96b23a0e5351acef0ca3999dc89cfcba320973d90ccce05cd65d4b2f8a26a383d4d63d7410254d41187ae4241ac6a470dd6723bfcc72d07b5c4b2aee64a8d15ccea71990d0362a8e6b05df17eb7fbab9))))
(br 197
(br 145
(pk 7 23 0x17641d257352184e43b517cd7130599473be55968ccb724b304d53ccb9b854e93fa1594871335acff665e2843cacb1d91f619aaa4f6c551ce7493c86cab3beccb1d83634e9b2b153f3345cd2cb51fa877964ebea0e96d8f3aa3e6a11d372d5341b73199d68e23a4719c96658edf623caa66927aec5f1ddad96ebe4d2f25a72caea7b5490c1d99a9aa7af95247fa4fc9ff3)
(pk 9 26 0x4ec83e308d8f19c4d1ae74c36166b02dfa5d84d13a47955298dfd1d4623a93efaa8e437eb2b91fd088d3f09ea8d3a6bb214afd474e64fb50fe8d0a736168eaa53721bcdd5faabaf2d0763bb15af9faab181b4341c7755a39f7fa7f1cb994c83ff3ec4bb492b904dab5e8fce65341c8482272d0b98d1f0a4e60b96bf5af538aef2fb6339bf4b54e4e8393e6b96691901c69309d0a43bf9cc177263411770ec6464f927963fa1474b4fa7d95e7e618972a8ea36bc963963e59769f11e52096a8e0ec51da6377db1d192cd470ee1c97fe42f312ad6358afff4fcb39afec33c8e96cd482438c69cb6363a8e4163d524fa9a34d1d8aaef32d7300b6bce65a6a0d9ad8dd5e7f121dd596c15d801a50156c952d258c6aeea61a59d790f477990f904884cd4d2dfd2215e7e42d06af9a7c9cda6cb657e94daaf32f9d5faffa7e46434f))
(pk 9 26 0x195b1466c7a7ef30afb31d73e46390f13a172d1538aee3530c3c51d5c34a62c7c77c73151f2cffa4e3e8171344b61a3acacee272f89d4768e11908ff4a32098fb4a414b555db2b391c8e69afd3acedaf41f4b28763dfe8ce73fe1bccf0c407646ca0d79eb86711bab9f3b8cb2f653c96669b8795b1ffe250af817d53b73e42d339d20f656c75da4cdd0b9e44fe92ce1723735b24c03971f404b0c5375a6bcf65e523d54e59602ace6ba7e77fb12a8d0b8523fe91e058833b07b2bc9a6aa043b4f88f147da0d7b2f94d25d3f4b8c0a49f4afd029d2f242c7d05c83b2c50074e35e765f3fe6731a7938127246d31fe33886be8155ffad6b024839af2474b90c96d68fb5cae3363970e8fff08d97482ebb27de6a3a3f8711cec7f07e04fc2cb59a67faf30c95e67c0fc9c123cba10484f3f6bbf54d0ec9641c663255a67f2d5da5b1f4934ec4f8b91)))
(br 163
(pk 9 32 0x1a8ae8cd31d8aef6ff8e3e47351c8c89f90ec87a263c82f3477a9e79511998ae69fb21b2bfe3338bc99017c7a5978633791e3b26ca767fe8e1d92c6affa3197998911cc5f790f2a596fb388b518766ce8b2aa6bb4c4f376a50c983d85b2a964963e2effcd987027644165474454e9ff579a5909ccc73fb3d87687a390fa7a9823a4c5dcf3ae12a4ea85789876f3658bfc2947cc51d0ed48ecafb65423a6eeacb59c964379ec84463c0e1eca2751c03f9003e968a4d96a705d18d4f20f05da2a395d1f038972de7b21dc688ffe4fd7825631d203e8c461b4dde6ea855385f72c8b25a41d793dbfd954290d674fda214bed4eafbcc4a4fcb3119b17499968b845ec27a30f6511b49054d731688c8abe331d87fbb190c3cabcfecb4cb9d83c462594467f0a43b3da08ba1862505e67b1e64e01d3dff474c3cbea13abe7b7fde61d998a74e7983cc30a49e2df26471ea353beddf643229a8c77329442d6a47b17113e84e5a4f25a9abb3dd52a9dd4d654291ddecaacafda6fae27669bad34824593d8be88c52cbb279f33c99876ed409a6a97dac32ffc87469d8d162e8c9c2732620cb2c660f7907ed6449347e5d55c7)
(br 160
(pk 8 25 0xd329ddd80bcc4a0ff20738b1400882ea6990ffe45e609aa34a5839c7447fc4e563e846aba2e4d1556a30cee327147efb135e423d3a2627b474d34d79b17640950eb0b475cfb9d79ebd6738a1f14c33107ab91a6261a3a81b5e1e20f29a271f1e7ff35331dc85572a3c37d8f0c03ffd79ff8f9e5ff574b2096bae34f447d2e926cb2d793da3e8fdaf8e553b882e29f136bd0cfb2ac5de6ffa9a813b9b3a4d3f66ca09e1b4993247b168869536558bbcc669b76d7113417b24787844ca7af4127b66c563ce446ee393ea05e624433303d96aec76f157c90d965579cab0b256be3)
(pk 8 38 0x1f6a730d4ada6f0ce595a6a5968a3e14bb58cc429ba9cc65a74d0a400cb2bc4239dfed0546af93d371bc4749a6fe7df994e7f42f27b46b2cfb1bc35d2391cdbf2ceec52d1908b59efecea6a81a682395a47468c7f614989754d17476117b2fff30d489f18fa9e3cfccb8384bf3a338e47335225fff6710770e18bffd8cd9b51de2c8bfd2cd1bb13f3793ad3c84c21295a3799ae888eec669a47cb54d378c83cbaa673e697bc530d39b1c727b5eae084763211378a62947e390f3ff1a49a311fe8572287f21109fedade78e4f3f998a629f54a534d64a57650ce4e35c0c73af73e758d27f96f27b2d29d511ec9e6fb34b7b5e8d2793bae1241))))
(br 102
(br 182
(br 146
(pk 5 18 0x64d6730a91bb53e4e9a56bfe64a4aa9283cee3fb9539938a6f)
(br 158
(pk 7 25 0x9fa9e2bed92aa5731417d99824d48f3ef2b314c56aab1f88bff28e6602f67a927e038d9577219e8e330f1901a3817c5548ce3e2a5ff0eaa93e15015a2fb2d19d7c6bcf8670cdab660b8ef7b8e19f998b9e37a3f3d89a413b9ff73bb2d103f0cf1ee18e6f2222ab5a3bec486b8a94ff8675ae9661492a0d6b)
(pk 9 26 0x192a962b51abcccd1f88e7e2bf9152ae12a446733df34890e633a06a3b78cc273c7708b3d1337aba7e8fc2e12a0bace1557649148c4d0f111c4f64c911e2d38ee2389a50c50398a238f64a303d088994c4f91cffef33145773cf37d2477538f1d7877299bce5671ae3abbe2a767990d78025746246a1ec934e2a088287c0500424d2ee39d9cc94269f8a6fae1075ce5d5ff29bcc6bd29e5e61ec76bbfeeb8f35eced9b3c67b9799998e33fb03d14a935c1f8cd2e5a8fd1f2222d39adb633a7ea3d500fdaf795ac71a97d47ecf22c8470962625da54b92a6a85baf2263c7cd67fd0c8a9fe591334f860bb6d4e00b1648b2f2f303a56f8cc670ff75b079edaace692505a83a417d79145f51f1777c29a3b383cdbffbcf64b3a4889b508e35f376b8817df359c825a4495a5ac2aa3e696b131901505da33924d3e5b322bfe550f3d9af5c4ae382ebceaa56b8d764e74723e736bcfc274716b3519c92971acce8d7ff45b6f88ce7b6226ae6b0f11d1f65daab9e9f)))
(br 158
(pk 8 28 0x40a9b2abd2ba2c660f7535cd92d43af4d9535a9a5746c95f5e8f81dd42fe2f1379b1d8a1a4da6ccfe264a8b43b283d1e48772ea36795c530f57c97d96b9f7d44b90daed9c4daf11e7d348267277f123e44ea4e58a4e92a5dff0aa0c871873f8dfdf1221b4b4c811cceea7ff3d8a9fa2691e8fb1b4a2d969fe8e47d0e0b84721eca3650dd297557c64e4054fdae6c913572d4fdabcc11357d247b2dd45b28ce5aeb922a5dd3f05d0e26a3f48f47c6d5eacef3392244c9ffc58f392d17de63294d76b5386bcf68d34cf4fde6eaf0cd62682ed2d747f8e29b1f8ae606c3be29153b3c2597057490a141b6a39e3c7ff648dac63d95711e2e0e56919df14958c2388fd8b4d97340c64850a464329bccaf52350a8788db39235c7cb)
(br 160
(pk 7 25 0x2574865ad124a1f092f5cc05467244e9c466664eb88efde6005dc09461e2983d8b23ca698dcd5c53219fcf7fc976ad7c7092e27f7fceef30931f7cd58d0853535d4667249afd188dfd032d2214f1592c747c1e71632be2e57dd4c757322162a14c57246ffa9de6c704b1741e31fc3c8653b8b251fcb)
(pk 9 35 0x14773aed05cb54d27e3382ed59239f5d31e7ed116867e7f1763c9ff545b27ea6e78898e6798ab9ac05004ed5312b8aa393f220bb6dcc625715d25af47ddac5f0c574b31375616a3989af0d31f3d67c8a0b98ea68068cfc71ec0daf147c702a3eed11d180ed352863cce6281c3eafb14cc867c11d89cafc172576b1503ca33dcf5c0e9adae82d933ce6eaa3bdbcc3957312552cb2567f1c86457694d23dff35a060ba8ed7b1a314d933f15cc54d40c170f135b1a8e2931d3f22238f8a69419d8e9fd3714827b6ca2dbcddc4be284b8aed73ea639d1ce219e78838c48d63ef157e756ca7e33b5823f6a311e519bcd5f12eda8e57a714d06cf05449dae6c5cc7224339652e8057747c1294f6f332bc50cf638f3f3169daed911a08783521dcc45b675c5d4e0799dfa32d7982ed72bfc415dd5838e63ad29b1a5d477324c45a49482d9198e74e0f62e64c51c46d92cfd70c64d88f733563bb6fce7e19f31cd7c7e4ab59e4fd9e7762b162e11e3355705cf6d9cb))))
(pk 9 26 0x23df3cbec948dbaead47df937f1e11cf64139925753e11eca2b146491a7d3713bcc25d4cc53a7217e9ba3ec9d8e3325609112a2e25a71aaebcb01aa564f2ae971107904e6aa4b7d42715b74136a55df1aa49a2417529eca7d8a24d39f6f2ff7a11f533afd954cc825d35248763257389d71d3efd603ff15dbc3220847090a4fbc7d524eb8466b0afb25319baf945b07b25ff2097ae69f6290892d7aafd37e795465c8f3fd0c916298aae23c9078c56fab8cfc8c7abc1cf3ae15e0e5a7fc891d522623ea5d06c8412497102edeaad402ccf6fc715c6bbfbae3cdef3197220aab3c4ae33a7b79919c41e8ebfe23fd4b522082e33a107641f9cc23fd6f256489c4434a7507ff56c4a9504fafdd0f34eb4912d42d92e1337967d725f6482dd0b65d568e4a4b878c312d4aa731e6d4c90d47367f5cd5e11ecaab5c53f22bb89b29283892abc9cde725f))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1.result
