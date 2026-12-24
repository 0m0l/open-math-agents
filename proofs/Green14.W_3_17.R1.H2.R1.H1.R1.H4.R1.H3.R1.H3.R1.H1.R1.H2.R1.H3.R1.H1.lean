import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1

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

private def cellTable : Nat := 0x100035800144003f600022779dd8007f1dc76e0003e769d93beec400394ebbac781d58003b9d474e000a10004c3a2e81d273e0017b0009739ae64003420008e729c9800351c871ce5b8c739c58006040015600192709c1386e040029e000cc6f9bd37ede1c46ee0009b000fa800741b86de001c66d9b580077c003ccd9b650002c362d84003b8d7b5c6d1ad372d64001a0d5b55000e080078c000ccd3b4d0003734ad21a868e0015a689a1800734000f4cfb3d0007633ace1a066cd4b35000bb8002899865e000e10004e8003e19464ccab2465991332c81ba63e000870004931ac6400294c5b15000a68006d400378c3b0d0009e30ac218860cc4b05000758004340042200213001032fabe400076000165e9792f6bc40001a000045d9758008a1745ccbbae50010e800081705be0001b000082dab616e5acb8ad45f96980085c00408b3acd001018000516458cb2ac5000128000716057cb0abc5a15d80010c00050adab4571592feac18055e0019e559558005c95454e00069000e42a2a8400344a7a9d0005829aa615252cc0a95000c48001b4000e2001eb000ec28aa214650ca3a850009b282a01484fe000c1000cc8006a93c4ee000844e93927a9c13e4de000910007a26a9a4002b899a65000d4800279304be000de4b92d262961364aca4a54639298006740032893a4d000548005012448c92a4500059800204000ae000884791d80014c003fe001f2469198000e40005c8ba2c4611580012c003dc89a24451118008340008087a1c4410d2368611c42c8fa144810980065c001160007e4190520e8240011881a04421012428040012e001303f8fd800440fc3ee00161000571f27c0fa3de0018b000a31ea7a400376001e03c8f1800750f03be000630001a8000c8ec3ae0002b000048008a8e839e00222398e580086c00428719c4390e11d27040009c6f9bc3a8dd1da6e40008a0004700107800078d835e00208358d58007c0d434c6c9a50002d1a2680da33c6d99c3b8cd800370cc32c799943d8c91fe6440024a00170318c58001f40038600076308c1186600c42fe000b62f8bd800644002f05d97500041800714000e45b96c2e0b58005b0b42cc5c9642f0b180034c002b05795d000c18005d0ac2ac569542c0a918e5412829e000f1000f4800738a428e0005e288a18000dc004144f93d0001813a4e4003f04d935000f21324c0a025c5292d000c612a4a400172001a7000d81224809223c4991d000b58005f88c22e000fb000b780051400232000482188510e4208820c449042288111a404001ce001a5000790fa3e07e1ee000a7000c20f23c4001fe000e81d8750ee3a07a1cc3f8e5000b48006e40023c378dd000df0da36400190358d41c069800314002c4338cc1a06580042c000e8318c50004a0c23040018c2f8bd000718006dc0035c2d8b50003c0b22c05c15e000ca158550ba2a06414c388a5000c380066c002742789c1404d800294002460002d0000980089c004402388c120458008904410e000270000c082200420fc2487d0010007a1e4003ee001da0e8390761c04a0de001d7000e906a1a4000a8198640d8310961840019c1785c1302d80059c001b415855000d68005202809e00142098250521202c08e001650005a042104002be000bb0005e03a0e01e06c0f835000c78007b4000980b82d0001e02a0a4000b809825000328001801003c0881c0600d8005580c02e000ad000d90120440017c0380c028050320202200c2880429801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x8030000100040000000000000000000000000000, 0x1249609e48000000000000000000000000000000) ∧
    ClosedState 279 (0x8030000100200000000000000000000000000000, 0x1249609e48040000000000000000000000000000) ∧
    ClosedState 279 (0x8030000100008000000000000000000000000000, 0x1249609e48240000000000000000000000000000) ∧
    ClosedState 279 (0x8030100100000000000000000000000000000000, 0x1249609e48248000000000000000000000000000) :=
⟨(br 145
(br 174
(br 146
(br 127
(pk 8 26 0x173a94da6189b95c221b0fb0e3fc778560da73c2be7b4aef06c6ef517df2935686d0c3bfaf044651b4f9457925e5de3fecfc1b8ef5269ebaf6fb4bdd573da42e0f7fa0665d872531077be99ea6ebdb5e5de9eb7ca7c519c909e8b993fd7a05d9e29964d6fd19846a97ab5e5de2195ee9bc7d679aeae6fb7422947b94d1d1592e4d6ea5f4415f7d1f1b437f495978375b6e2b55cd2228772299978af7c3ecfcaa6932866f1b08a1b61ca75a550b88c795a8633aa5af539ae23f4a5e678321819fe5f0bf72b7da057bedab917d768fd249d0c971561ca6cbcdf6dfeab4fb61dbcdb3e4d37c9393549bec6e07ce71d1e15e8ae4caaa7362b2f1224db147c87eb98a1fea34f565c9eb68a323a5ebb5c73c7bd748b2f53844dfa1f1153c66daff2a87c2ff9ad39)
(br 117
(br 140
(pk 7 18 0x8667f77c339496c8f584cfbd5cc72d39b54e4ac3b409fe4a2b1fca4a6eefe70d66392bb251fdcf72916127da57358ef1612edcb0f1ad1e02575c8ce424b49887ed19d762b629fe3623d2bb8ccc833cfdf1f)
(pk 9 25 0xca1bf384e5d37ccd1e13ed197970f9fe0a0f93637cc20f91d393b819932ea7319c58e7ec6ba12b8627171efb67edff43d30b1a9c7f31b3030f8cb5835e3cdacc0b2c7f3ba1e1963d54aa0cc3bb9b46e1ce362631f0af979373f4133f1fe3f99767e9857ada4a2a1ea7555049e1b8194d8c44a4cf1cb18035414949af21b93d76665ba936aeb9ef33cbbde7104ce531617f8ff014329adcdf2694d6a3911ea19844c3bff9733ea8fe33dff291bffcbb8ebd37f382227b8e6561dbfebae4fc3e04fae700b5929ee3fb2d2f02297b12ab9d7a32bcb15d8463c8f9d23cabcef209278f07efd9ac9fb14df9ec6a700b31748fcb551f07fc8cdee0fd659914d9f9bbcca1e99ccf15dcc038714c11fb773a9f4a6b7792ba11acfe365e9990f8e39588c9492d81129d7361ad8ce3c0d3d23dac01aa6266bddff044fe35cc20c78e4b79ecb3286143c7f751937998d93e0125cf00ded3867ef310a2ae7a16319e05f725b71c854e320ac63f9cedad))
(br 177
(pk 3 6 0x11e8e89b0dc0ca467)
(pk 9 28 0x658cd5486146494bbc4bbe9d8f2b85c4d86e06ff5ebfa6219dfa55ac3aa825e49ceb749f89b48a755f5e88aa95d96cc53f3c5333bd627b3539bcad4a57dac14640bab1922d2310f2569a9f11449d4c14c926cdb83a60816f3cc90cf3b3f29add0d97a7c177e3c48b6c32774f57265c4508bcef8e2c5cdeab1e9cd7477ea6367e1af2b21dfce69ea431e96f3998f0e31532eba74cc085ef467b3f1e8be4a1761d6eae35864cef0f42735c63ef430ad55be26c935e8443f1142e6617defc71eeb96328afef634e8c6b5a496c159f8dc0f6833bf8a32d3d39bd6afa61114333efe87e62f50335b18f95f27a450f7bccdd785d96c0d75d54fa1ffd9ce15ed17ca2b0edb2df489b5cbde6b0329a754496fb2b93c3ea49f6792db6fb62b481a10cf4e92e8ae58c64631d6d0bbfaf2a6ea2fb759678b9f14ab908530221c6f2323ff2d3edd2ba442b0a6d2ba900de9b6e6376b58ca63c6fa589b7ac5f6ebcb6ceb5c534f12ca3a7b93c560a20c8996ccdbeb0affa489919a95da8e9245b648e919ce67babe73a91897c62eb5add051efaa170fcf757dd5936915bd691056e94810acca538a4f8667996cc05a4a4c59f1f39))))
(br 136
(br 117
(pk 9 26 0x95b4c42e7f8da9288b946d539b572975c5dff89a9fbecdaa46d5ff889ec088f72845b45383a0b3fc35eda823f67d1fd5659632f208c2eb6018f36d3997763f97614fb1101a3eeb80718c4a70be253dcce3442e12f1afe5eec090fe771159ee8b6b98c7de6da7088146ccf3f801cb53f2ee2b99bbcbae8c2c0b31f1ca28c5fa75c7132bb431fc94220a1b7f9f7044081436c53ecb6a72785ccfc6b9996d4996ca88f024d9be4629b985cb381656c14fb5385aeb8451975dc418226efc906c5ce391a92ecb7c908c7aac9c47d98041fbb539b5738cb69eee38447f23d88bc1ce2ee5967315695642b65e34893cf683a4a3115a463cf73fc7f196f056de524fccc29f7a50de94f7ed771b0999bc6c0b94b7d736c29cd8cc49ebb9913d9e141b251f36b884967398290b3cee4f198b95c67be7ffd7a884494176d4361f0b0371e324a64c5c5fb8dfe0b85fa8dbc66169cc9eb98ee6f6d6d46f86058f9d4c5283ebb5396c0a4a4208b6a6f8b9481599ff9b508858ee66b39ef39d9a3c9e316d43e178c89f5a0a36aef75d6a33d4ce78621e05762b330a2998c7822fb53ffe2785ede1f14d4bc817730ffe76d46664cf3e9ec3eb92094bca139)
(br 99
(pk 6 19 0xda29ba91a9b3f8f2491fbfe32b10bad429a324b6c0c2edff316657083acd4ce56ff989efbaf3e2b8caf285d4cbe7944fc7a4f298809fe4519858f295a902db51242f1f)
(pk 9 29 0x1bccbef756faec28b7dcac651fa9cbb73990c99456fb90ed9ef1700e87ea7e38199e660483a8f26cc9d241d690a1907e8fd615ffe8cf7190fcb09ae3f8bfebb7ac22f1d22f79082815ddf71dfc9ef1703c61ffd3a30fdc4164fc042ee71b7a87e171fc455682c49b26af857ef27ef593e7c2f19520d799b454f46616c459043f29861e739512ec023364a7baf28a4fe3de467eb35c7f0029eb9c78895b4e08b6d1913c0429bb8c0113c8c05d9d760b78443088c6d8c4f3f84bf78459b52b0173c561cc79361926acb78b9d4969cde55f65a7db58c0465dcad06ff0ad46cbc777c7b15385683aca5238e573e061705ed1c93ca98c7c5385f68f7958be4fd5f08b6c2ed264b9b48f883a3e879985dc722847b46cd25d78f91627333fa908fb6a158ba3edaf27bdb67cda85d489e99a7cc86428a93f796d0bc5b044475adb3f88f3267856207fdec64d77917c84a68ebabe5629d1b6cda9ca916219d20b22e1b198fb784f2327ede320a65b6b8cd20e643db1e662eb87f2da323eb39076886656db0beca1f0b949b59ccb9917041b3786136aa70bb3d8c2c37b319ed53abe35e3fb7c8f0a378b8184465ffe5)))
(br 166
(br 127
(pk 8 22 0x299f4dd8611739b5dc7968e92be77e217d5c1127fd435f6de9cb9df7cdf56949845be49479f9b5a7c9fd5695dc419e5329b6b518fba50f6d845546cad43fb87f65c7d1e82b465732b7d45c5ce184d2462bfb85b2597857c39d97a249fc2246e2df0623eacc9119748615e916f6d4e439f2aa7e6bb7c22178f8229369175711d9c723060c23e17e7471eade137b455dbce1932fe3b28378a71c65dc461f0b1a534aecbd3e5303236f924aa451f7dbfd089a7a8a6ee942be93b9223f1f82337125e6bbec9a575129bab6bc0cefeb86565e2faf4f70306cacfe23df4780ca7ce7967435f925721f10d7bb816f2e916a86d3d43e375247fb4ab9d83ed22f4f)
(br 117
(pk 8 23 0x2897813dc9456651927e06cc9ca9e01d7162d77fc53158f00e8b9be16523b8ce1139cee2b5a7b14d187f53859724b2e2020ca7bd29c827fa8a3c222e1b4d7d38fea70e0c85c22c6b5293da3ccb2bbc9fe77432594809753fa955447ccb174ce013bed3b05d5a0aea915e8ec16c78a14f57682fb4aedf629081051b45b1b535be8c35e1fd4eff9978c469e90bc99246bae232bdb7ccbc671a216388d94a7e1f092ba57269b4360354aa7f02c7c56ffe308289a9f95789d80414939376f905f723512785c647775c73a49b72cae4b2c9712a9db7c19960fd326d46a637c2236aefd829478996aec64a4b217914bd9af0ff5660313d1ce94e4c29ea22f)
(br 112
(pk 8 27 0xeef328dab544f73b87c559665be2ba533088ac57af86bc087d7f80929985c3e0a922ba695a4d0d80e815bceec114f49cb9965d23eadf4b3ab4452a8521e26d98cd37af17c32e170fb45d7cb0d8ab7d82d25318449caedf4889b254f8c826fa8106f0e332795cbc1ce92bad224b28ba93b0e13ed0f55f278cef21126b740f72d5cebccfa829a529d85f0ef4ce9a4920ded36b4b5ccc3e794ed979dc0718f2d68ecaeaf9980a91fe2f)
(pk 9 34 0x1d42b213dcdbef27e26c2b6d4d3d4f78b94e7cdfa437f8c1db8ce28233c52b828569e0bd10aebe1b47efdbde2f90b3f3e8a7fea983f70e0624d69d6745d5de19e892e4d69015b5742b86af9b78948fe4fd3a20e925e7c2b6d416298d7a75baead297ca08cfb3ea09ed3d5d6e935c40c97f29ba53c629e7315ce4f0529797498a1fa217db52b9fe64556d87cad8dd5b5e6d49c64bbd5f37e9054493958bea2dd0b93f1fc49b05926d6ba1856a4db3a15e3037ad3d7969f28c7a5e497b25cf8a035e670fa335d16c0d3be529791fdb5e9e92da4bbcf737ebd6e7014f09fda4b26a8a74a6dd030f95808cbfcd2536d4af9601f947f14e0a2dbff27c7fc653b941bcbc3ff3809b53caff48b305ce065f0ff7623184eb3a4f858a70e1fdf135e50fd00e5e4ac1551077d2ce6fd7551314d78cc2c1461eb5c5398180a59cdfa4bd45554983b444690f6ca6e936b40d198ac6046f1738f9788d48a7fa1f2b1153a3f0bc765695452da81ef119f5da0ac6c529b4cf9c5fe17596c55d70fd2b9ec83d77c43443e178eef46d0b1ef5394aec52cef4648d44db8c9e3325f28dabe9b6753dad1b51f15f48569dfe9ce7b69033ebca49712b9d95))))
(br 171
(br 117
(pk 7 20 0x31a0e8bb5a25dae3ed112ef601e727e33324fad49e35d76623f994e44fee402014f178645cc7e483a66c985c163e079eb93958a231167ebb2e7892c3e23a25cb6b3f7c1ff201178649fdbce515c9cd38a6cf7b0b9c82f262650b91c78ccade71ae823346064f526d36a557)
(pk 9 30 0x39dc464fc99ad4917b61c85299745fd278b12f5a89b5225db6f77bc5d0267782f9ca4e294b07f16b8249cf7295553aebb0efb2b73f3db88dec125e32f8f6baea17cba493e92ec98bbef6d8e53ee2ad4116acfdc4f64164c05b6feb4a9dd47e054fa9da59f9f55b728cae0b8ba4b93e5f5ca339de7257cf0643275e8caf485e525d02b53475a08e7865ae78b634a1c98749714e64bbcb9e898c7ce38ac473e04523d990fb3ce7299f0bc67bb16b077149e29ce53362b3f63174be526b8fa3f177aff9241387f1eaddacfcc49ec61cc9f8cef5beed232e29f6fbaffa9a379033a63f9c32dfa0b139a998af794c4db6c9ebaf2520b6960a7a2e05d2bb994861467b828bec675f2110ba3c7c3fab50b8cec3b3f2965e9ea9ba9edcef2d2947d99d1e0a114f4d773bc85c93ba23a20fdba410bb7d72baeea1f1279f739ecdaba0fc2f1f9fe5174b9fe80a7a2ee79456d0f4975eb2f12cc1d67ea2f2e7692b94c18ad7397d39baa7a49c1fcf7d8092edd2b81975b5))
(br 181
(pk 9 32 0xf28fb2e937aa610dbfa79524fb6b988fd3d19fd4d71901a7335dfe3e23df13ce3b3f3c2e1f877b6df4cfe23ca229456de516cc9719bdc92628cb9cf57a0fc8a19ae0fc090757a4f551cc169cae1ff0cae4f2335ce43fc671f1787639034335fc88c56510fc76f21f395503f2b045b7c4de327efb93c567c515b32be9037248fc9edff058085d5f550f28fc670bb0ffd19d39346bd8a02af88a0b31635ea311e92bb9c2f4a1939e44f2ff7bccef4f4bbd9e693395a8c11f28361fa0b02f7d0c8d2424c88ac2256abed85cd6a8b9fed0cd76907f7cd2ae0b316de59a5c73319858188a4935c3d0b9a58bae285174b148c5f25d3d659243e7f9cc6805cf031f0bdbebd26b9db686910119696d4e779749f9ae025157a3936a5de6599d3d26b3ca88d23714a2940bc6f957a1fd38178d4fc089ff4f82794ba54f707e042f2b9b50087e72fbce9d47fe78a91a0e86bf7c2f791cb4988933a8d638f)
(pk 9 30 0xdaed7398aab1abe4b5109445fe4f18a31910e59cba5df399ae4ad577db7d0743bb1178cdecda8c9e7f877d14c8cdbefb4b0ef14bae37008ffae2ef944a0fe792deb9581ff2a96915c75f572d2338f5d1c54cbe6d4ae11be8f924d7134a7fd0cd75ed9f867979532d2cda4ff10a73e92cfc9619a7a3ad07708b5cb8819357abaea76249ae24e14494fdb65723eeb91e54da96a031f691f5d7147fb481ce83e75728fe65cf96a2ee28ba9e9d692ef17deb36be5cf38e67b6b8c3263c640ca6e2c553ae9c5b4acbdad0bfe4da8285ec6c4cf34956769ae6d967192d53ac527fca2f893dcb3f27decbbccf4915b7bc45de9623cbec5330bd8b18f41f36a944744797abaf3b96ad22f92a8806f2b16e66d44a64a430aeb80a8b3f1f11e34efd8d2e394cdb3a0a3fa937953ec53fca574bde2714f94eb42ada93f3089236fe91fd424e7762ae575c4779cc9e5eb6afea6e2ea7dec6d5d794929f6317d8b964afbe71f88cdf37fd70a6c3856d41fa4b48373a7c0fa4c78da5d79f7947edf18faecc496929a9dbe6283ae726af4766d528938ba921593bb1becdaa8b9f2c1fbd74e9778c5272a0a8f9b52fcf4728d))))))
(br 158
(br 146
(pk 8 43 0x19e69b77b3f3942f03d8d3a524dd72dae77aecb028111f3bb2d9caa77aeacee1016291a1f1773b1fd83fd791a65724dc8d07949f7b57a19636e93de59b3328890cc6e5812c1488454fb58c3fff83ec60a524adbb665a8a3693288fd3bd463b3dcec7a43ee898e6ef6eb842fcf64b1b4c7428b1ccc0fea62da1fbe944ed58f8730e9a752563474ff708cb9c0d9217ef8c63c4aae29192561cae0ac93eb7edf47b187e544e99e93165ec556b4deba599663639277dd59cf748baf7d9aea7da6f27aece7b956dcbb04159b369904bfc9404f5d3f37f6ce7e38ff1762abe6d5137d2c6a77a895eb8fe02bb5385c8a65b1aef49eb85c7cd31ec3863bfc9aafaf55ac6cb46a77743fc5db49bfd1f79d697adfd75631946951fe3fb7)
(br 125
(pk 8 36 0x58896e124f08bee4fc328924eafb7ea2d24953b364b1369125c2bda951d46f5aec37e128cadba576fbfcdb960ce2fd3b4b369ebd655ce1781e3ff1b74affcd73ebd62526ce39b24e258ebc89fd596e138ab96fce25da7bf6c0f56e97489ad254f71c51b7895895a8eb8b6d2345eb815b7e0e28ff4918a7ebb8d09f6f1e0a95a90fc8f697ad9e7fbecc576479581060a5cf2377c4ac52225c257209ae4929caaec96cb290fc041894678884b6c9e4b6cb626cd850f710b8fa16e771c2aae05fae25631a078094b65e50fd8aa70d)
(br 118
(pk 5 12 0x34a8924df5bc6934a462df24fae2ac90083db48d5bff43f)
(br 104
(pk 8 27 0xdf9f448ceffbb5ad118595cc432337dc6e7896fc474e7af36e12b98b97d456eeae9d63c4beb8dff1da235b73d967d478be3fe5e1f5182f48c7056dfe88ff2e7e0ca3d8a028eb36cbc9769ea62daf5b84ae3f2379ce2327de587e63a7a2fb3f7707fe4638f40570b1ee952583f7da359efea48467d70fd9a6c7052b7695aba5734cab489633638cc2e573b98f7a27fae3bbd78f15a8dfe796447fb07fa7d89599fe3e0ff14da917f5eb66cd76d7b8637a8dd15236387cc5bd70b07e9766d5a9245fcb4892ef27d05ab79cd36ebb57fec12ef1b7)
(pk 9 29 0x37f8f89dd45c773abef5b649f92b041a1fc1a08d7dd4eebae9120b2c9f8cc6b14ba5b8e7b7a25d26e576d6fb8a3aebe4096614041ec78034cb1a952e328f278aee609a7118fca2ff0f894a70225691622fd9f7da98aaf92ec8e5088f82cfb1746468687f577082bc527bde0f9946b9ddab4d3991a2287d8ae70b845295a1a1e82f881146bfd45ce170581ecb7941f2b62a489415a3f285048eaebc9b959f7c5bf5d7089251b64aee71f8460b1ae92229eea705f2b885c3fb71287f46e7510b81ed2cb5388c7e46dbde8088c8dc39e5198fe0d8d316bfbe5751709c52404143f79620bd3ff941a1f461912f7bc81e311fe30298b65d4ca5c8d723f2990ac66e6796898c1e5bc68152409c50fe659e0ae5d2216051f63857a2c173935be495b80b18ff24d7e3f7426a56783fd3052deeb89577b6d965d16fe59ea3c0b4467012a5ba901eb327e2b194695c4b2cb55ca7ae7279348c9246998692c57d7)))))
(br 166
(br 167
(br 180
(br 146
(pk 6 18 0x12f5d9ffaee12962e59eb9dbcae5ce1da534debb589f8fcf5ea954aaa427683631c7e34556b9fe52bd259698112f75c48f3e9)
(pk 9 29 0x19612f58f85c2b262cbbdfe9127e3fea828ff6b928de0ba533f5cd319089282a45aab044da9db5367c2d8df8a8d6d1ae78bd1548a66d6f62a34fa4a91d26d6c98ffd0cd4f24bbcbc4b83eba7b7965c4f1958b1fe3f55609758ad33a69a743ed2047b0156a76eb862d8e6b25215d745b64b6a30ac3db88ae8a4b94b8572eefd36e842a7e4cb1962cc1fea9cbb32dceebd23a28292b6857fd46e91fe55524282738fa7b29e8a6dfe9fed729da42b2e757cb53eb85ba4ba4483e16c41375994c08d3fd33c52e456d14c720994673db36f2cb819c7ee5b854e69b2ec966eb42136acfdb28d7920b174997d7dd71b52775e8c3cba2ab5ba6f48b37f466ff4e923b496762a9ae9a2bc9a7c25d37e92e4133666d4b84ba20b8659c7e9ce33f2da4bb2e33dd35c7947eaf5e4dfa4a65c9735dba7ba44da926569975a849e2857fdcbcd78532ce6b9c2ddc574eb9cf967b1116916394cdb51ed9cbccbd8a65d92f212ce5baf53b15b2a6c58cb46b511a5cafdd7046cca6c6e735eaf9aef59fec5023368a6bb85b38ad721af335fa27b9417fe8672c67e4c53353a61fdf))
(br 177
(pk 8 22 0x39f2eb5aed3f280928cfd70f8be26bd773929b524e2fc314f083d3d7e79e86b70b45d34f5ec324bfd384daa6e2524ce82bd30599decbd965247a2d87a0a035a29fe937028bcadf5f688246b2c95bb582677c34e9370f8378908cf7421b5ce7429e8873620e98cbebad4eae8764f7ca66d74846d7690fd71767432a1dd1ae9ee334f485f176b79df40d8d7aed3609f59bfa0f59bad336a28cdfaf2b267783d60b9deb9e977aeb8cdeba521bd70132b6a3bbf4d08ba66cb216329da0d837ebfccf2ce9ce2fdf)
(br 179
(pk 8 24 0xdaf7d7390596677b8b2539c2cd64221bebe7e42735d761c9e0236e2c94177215905147170d22f2b36cb7b0bc8db3f7cd05b73aefac5b45268bfc51eb92ef6366ca6cb68a4d09abbf04d6222cf2a11f7c99de411ff73e984d36ba6f26b65c2f9e5dd32e2ef4d66d55960b0902f9de4826b6b86bb0ecbd34e6863694f4cbe017953453ed514e75c2fb6be4f2a3df494426380af494cbe29a62fce8f2c78d314a49e6fd4e84bcacd8275c27638a5f737e30b0c72b0ad09b637fa3d0526089acc0505eb796d4f3b5fd11edab4d9757c4dc52bf3a7126b9e347a533b)
(br 181
(pk 7 21 0x63df53835cef37d9737c7dfd2b75a658f7ca860fb04298c098a24e219c7a19df433958fb9640d5defebfcad37d0cac8cc1ebfcff8b50fc2e3b7128a3fd7799de912109634a012491ce8c5324f4c55de94c770b5c0a42211f0bd1e122fa180b6a37dc4ce19c7a4a19f6bce27656f09c43d498d)
(pk 9 33 0x1b4beaa320284df3e84bc9ef4d9b34f84d3cbc62ee4761bbde57572ebc0d71ce2c243d28a5c9f4b51f574f285c3be79638caf20b70b6ba661dbe7d17f9c9b8ccf3a669ae96a0bfa66ff970b9d1ae3aa86882b970b9cb57d1ce2f86905499ec2e1670f4ddee13eb161906a48ff17c973166fdcb843d55c381a20d6a6e03587185c24ddd7925540d5d1f07dd7bc98b26e1e9df8b0ceb5b5399287a7d3fd8d5f022e77c2468ba65f53e230e3ee9bc98e514daaebb2f4ebd712e7ddf31609e134d2aa8f3a63d26e6fa9f17ccd773e4833cd85a87ba65eeff8a42d546d2f9d8ff35e94f78daa9e39ec2938669e7ff946d43d2b7694e731e52e289e1e8aeecad06aab144a9f1a17de44b1b225507be56d469376f37d8e12e1c9b98eaa3e794ff17cdfaebc25ce63a3413b5e5f788faba329edbe02e7469fed90889797ad29c6c16d356c766f2b418737e433f3767973f4ad4dcf2fbc4f23ee77fae6ba7b0c429ccdfafbc9c71e98ffd34d92a4cc5bfb961fe66cbecfd3d5cb1b85e51ecb7d65e17c7af5c7d861db1632cb7c078a1cacb9dfd569ae9a17997)))))
(br 127
(br 146
(pk 8 27 0x3494dba1df537994f7fb3151f4135c5f5116bbaf792e17d2883fd0769edd928b65eae3369f6a29a6e64d68ae2b8f855e2c7fd361d3d11e3fba2bd107f2ca613f3691fb82a3e17a4e4d4bc2b8fc302d4ac7d22df8fefbaa8d929bcf751fb07c5686db62f0829dea1e1b7bc7f5d9d6a8735753b848a0570eaedd1583b6fdf74de47de134a694d96df6866ffb48a934a631fab28eb93bc7d3b1af25c6d9406e8a7af3921946d8e07e8bdc9ea5df013d517d96df699bf7ead0947ed1ec2f8cb6d0cca345d27d32a1a7ab9969bb0e6b99265dae16ff3825d6a366d629372689ca635e8eb945a725ef76a4a223d7df0d)
(br 125
(pk 7 19 0x17cf6c38e5f5c3d750ad6b54bf44889f4b7c4ead1d8c9e29e2b2aad48c2b0b13d244948868fbf9444d3d4060d750934f6d0884f4e0688bfd11b6a4e9417c2b3ca229e13919c48a7df6a536ffe57d949f8221a7b86f4c6c8c76d303377cac99ee4bd3d66db6bd27ef5ba84e28ca13837b5bc4893cca2284e9238f)
(br 192
(pk 6 32 0x29d1822cb5e545a564ff322b70b453161ebd70ce9e6b86419e55de19fbbd679688379b3b8a7c5f24bcae6eb9c8d75cee0d2ba502ca812976a3d92eae21f)
(br 160
(pk 8 28 0x2d824aaa02cd789eaee717c9bbabcfd62e93abb9a47fda1549cdde12484f7b6ef10cb8a3d7a0eb893a7b84922b4fce21a6934a56d3fdeb98b3ebee775e9cac3b14168f0f55a308bb067d1f1282c2a3e5e959829b9c5949398e491953db5a4a64b9bf596cdb9c615e9c7de0eb867cfd57cff7ae32ed07d049ec50624996a87f0fd682bab57a30a445f69b9ca86bab303576139a63e0682cd79f4c1777561c49ad91613f89243e660fed80ef41cc116db2538b73bdebd0d018a87ea80692e761c977926997babd69d6864ac7b2b8349643e7b9370db6ce3a2e9093baff0afae2b9c47fa807eb696d8a7d58e3052ff4aa8f0ce3e415ebc8921bc27bdb7b47bbb9c769c52a87c2e2d83edad22f34b88577d7f457d31f61cc58fead6f)
(pk 8 25 0x7dfb69bfc569160f940b1eb6bdc26bee9295dcef585732aa73a5d2770ac0df77934eea4cc5995e9ec9530b2f532aab52f18ffd3c8658e0c234bb4546d7d33f4548cd3184c1e392269e76d6eb33efd4656973a5e6d1e88df6df937299b7498a1be387a57faf94e387b61df5978954f6c38c7f28493f5d9fe8f0dbd71f0fe69d91956ff4ea3ff6ab4c771770efb4db5add3aab95f1f7ac773d6fbc4496d710b11b6953ab6ff4c38f69dbcf2530d3b56d36ff45ec9)))))
(br 122
(br 172
(pk 7 25 0x19fbaf24bab74f7a28564ee87f6910ef0527a7d5bcefceb8bec934ebb0e4d05833f7be37fb08ea9fac59bffd38b1360632b3f64ab6528f5eaa8ca6f7de5b74a2c3fec8e2f9734e731c5f3bd870cf7f74df984d840ddaa9997)
(br 146
(pk 7 21 0xb82ad7a9ae75f7bd60cbfd7b45b6910ff111ae64ae6f2b09f8fe31fef6633a99b905d08a60d828cab39eedaf37bee775ef5f5cea7b7ae765ca8b2548371ed217d1e66917ae1947b26f792f6b82bd224c684227f8ee140bbe5e84a91fe8f0586c3ed15)
(pk 9 25 0x1635ff05b0fa4e13db3f6585f1977f774d97aa9a629efa906d8b37ca4f3a292e7fd114c31c265dc1b5dd05e9b2f65c533367d14fd74e7a6fb24b0ed3c436b8db544ff193d76d3fc2717435e82aab2f05da417bac51c50b49e72cf6a47a432a1778f2b36ce58af48ebb50c5c6d69632b7ddae1edfeaa4fda5eb35db60b04e569e19fdc283fd96fab672105f2b0ee3b6c9fbd66b8f856e2db6977489b4f70f9ed45c415b23ffae7946b8077a8b904eed26432577acdfe36d2ade198be11f27fb2dba35c28cf14d332c39a654f6aa0c06df7529156e877c1f2c53fffa69bc9960c65ca94d9bd3b5aee778cfc8ac1ec32e8ca7334efc03d2c59c595487a5971cfd530ff941b32d9e29a4280653dbfd1540f6ab829a7ebd8df97d2ce72904b5305b598442e3d05f1e85177e29e5716c3f101fae0ce65fcaf3ba35dfe315e5489973216b1e13b2c0d9f9ec6bf97699799c0a5619df89e33bfc33a082a65cc77a91f599b13a3d98647cf587dfd3bb7bcf53b)))
(br 117
(br 172
(pk 6 16 0x279bf729b57ebeca6a76f016b6c89e6b8f2e948c8147fc51a2a9e1cd93eb316a549d061f)
(pk 9 29 0x35c9e805ef4d541a1f2ebdc8cc2e0dce6d29b78fff7cba36106576fdf65de413eab5bfe06f939c5ccbc44a49b87ddaf165865229676287c6bc334cbaa42b7724577b7c14e72eb4c0ed5d97a9e5c9ecd76d7af4b5cd9b404ce08949ae339ec7c77014a5c95cbada87e6d90156a0119f2d231e0d827693f3581b641f8ff2e2c91ac5fa9be661f3fff993738e1cd74c23294a6135c9b9f405da835f373a987be3bfecb1843f8bbbe116fd8ac3849aeaa021f65859964136e8ac52d4de5de6bbe6e11a280975a60b66ae7bddce29f9c4d7f29e9c5289ef2cb9d7904fe19c382834eca706a7a4fc9e8f23f2e7437c1662833787a4b8e2f6bc5cfe0682cde4a65d7a4b9be3d56ba87d6ac9478241b3a0a6ff8d12e4b92ed6b2ccb96a77431d8bc4925023ef0cd55d977a9c398769faf52265b229294fcc2e9d9546d9b9590ae779307c2cf9959b53e69e8112b243f9f2e5526c55d15c49e0a910266e2d9944b4e2b12aef5d736a6bc19f9b65a29487693bb565b8456334935b89b57b06c0a944a2ede6985c22520d036f99a112ce85e5385e1fdf73b05e3b77028b2916fa77695))
(br 146
(pk 6 19 0x2743e32bd6da45b45414f652c71e3b7f5d5a4576d6fb1a9c65b60d19e971cdb3a521f7adfd75cb1cfd42c5)
(br 118
(pk 5 14 0x1da745f2fd51bd2a1f6fae43f6376afeb1455da4f3ebd6b90fc643e6d58afea9)
(br 195
(pk 5 12 0x196f29b50beff35d0c3e6fd69dc6fa2912125)
(br 172
(pk 8 26 0x37f9d72b4e662d4e03f651b7164d4acb0eaabae0ef06d91157aaaeadb48982074ffda09d737e56955f1ff95b2c362233b365459f6e5258578a13cac097b442f9fe3f28b7e024ba46fc9294ba9eb364b693dc0416129580a90d87fb33a1957d4eaa2282d5a795c586c7fdef56db204582573a630a4ea5e4ebfa33dc83295a557ccc9e32ff3cad63fc6495fd331fba80ee9f617d28ceffd9b21adf29dd22f5ae4047f850ac5cea13861195f575c92fb3bb0e2bb4360b3effd0be642b3eae8ff4b8435a1b2c2ffceefe82e28fa4fd361531f5ba176094c9ed948bfafb9d6f38e35a52590a9cf299c9fbd6057fbfa49011f275a50dd7abe0a6b212486161c9a2495f9d3b9987f8e48b2e4eee9488a26ca6df8f)
(pk 9 32 0x2b4bfa84ed29a7acd92c9f998446693924da98de5196901097ed3b61c5f651364f2b84dd33a1b5d266a4eb5f345258ca09d47dbadf03f33cb1d934b517d8732f5a19a20a4a420da844f76d95d551f7a941cc4ea5f285691258f0d93a057675aa0b1f5bc9da76ff68d2ea72bde3f2089b05aaa9db2f5b0eafae9e56b0689d4a9e12ce93a226b5387edb57d3f0233a0b1b5f59ddfd6f925b67b9ec4dabea73587f9b3cad26d57dbf19b509e5637124bff7dc16111ebc6dedb57c9e020d6cb7d22cc36aa761dbc85c40dbe5d1f019f71d87f4a3cee0d36a7f56a02032b6f91eae49268517ba65707fb5a2a7a20b8ba974ae2b9af666d4ea1a3f48877a054e42f5abe1f526d175a41422e2067605cd8597fead8deae23f4b641a4fc61213320948c1298f2b36aa71fdeb3269b18fe2945de99757d4ed140aba4965808ffee95077cd9d4d6a22f934ce1136a51496fa772ccb9e8731bd2c336fda093969ef3f5ec9d26c1495fec5)))))))))
(br 146
(br 163
(pk 3 4 0x1929a5e835d705)
(br 180
(br 167
(pk 8 27 0x1d84b9dc2393581e2b0fcd737bdebd488d2fbb4146b8fba71814cf17c5011225d73ed7bd72e1015204b5c12879280e9b4a7e013b4adf5a58ab93598ebd70bb87fe78e476e732c77fae1946b685cee33bf483effaa6788ddf03cb963b4b6b85f49b876e166c25cea5dde728d15f43e3f173cbb3f5ccc726f9baaaf7af30472ad053fc4df84badd4d1b448cea8ee3f53b364f0f876658a3de355fbae65949bfa6daaaacea4c726593f847ffdc9f9c7021733cdb54949fa937733d9605f16aa1f99703db4d75671d9485c07376911)
(pk 9 40 0xcf3149522959096ebc998d959e938d4e67287e2e05e347782e56883e2b8211a3f45dde7287ecb9453457c7c766b708283f8be2cf603f1a2a63d13d8301bf16d3095cb8495498faa8281e1f9340cf6457fe05744c72bc699975a60acf5c81ff7630ae741f4f236f48d4dc1ff5c0b8c73fc7c9a0787e2b45be8eb183f6757af5dff9eba6e7ae9eb91114636eb8c50fc7df75d73d93727bd786629feca0295dc24d2a1f26e6b6f92ed37db1408f6e72eb04d60afb31deb790467549962a7aecce4469969d6dfd8dfa725ad13581e1f8094a1ae4397b26e0ac7a5b4196d33d9b1c013db5dbeb9b6ccce3e931c977bd7a4f0b87d44e575c54fb67aa9a75a7b5d7488a612bae5729195cb367b06093b3cf5c8f8a629d55cb19ece7d74202b363e0189dac602af9ebc51fe94a575ca264543ee239e6397596d15c2430512222028b60b547de763da1f2912e6c4afb9615264135cb50331cd64d3eb9d9686ff0b5728146d8eebfae5ce977))
(pk 7 23 0x73eb950b8067494a5bad33b808e4ab1ae59fbb5293bb7445c256e29c593bfd094a9985696d23494158ca58a20ed1e9ceae1f32e18e489767d578d03d9edb00f7baa73a90bc57e13373a540caef04bb1f31683a1780b194844ae962b68337472ff)))
(br 118
(pk 7 31 0x27b65eb2583ed6db60b154e9d4687e62bfc8dcb12d5dfd0686e3ab59252bd3b8dfde81658b649edf3d86dbf5dfae6b4eb751a541fd267c74156ca74a5bf5d9fec525b051d69061fa68e51ea29f)
(br 134
(br 160
(pk 6 22 0xc84f3e1e86b142b1a9d09bf5cc562c7de738b26e8f6d71dd4d2d3630687c9f9d1f83ef6bb1352ccb83f77)
(br 172
(pk 8 25 0x188c7147f6e935dde6d0b7d4fb7fc3f36172e0b0c5f51e0b75f730acfecfceefc9269be9faff947b1b1daeff11bf3feb8dfb7c3e12c17b0dbd706843bf794259e977141155eb8df534fd3d7651952e79714db7a1fb75887c1bec27ef6a416f08f5edcd22cfc058c9b935f6e3ba6fd300b6b60bec3f0338b7d6fb2e716f8943fdaab3a09be985af8bcdc4365f94f2897b6eb791d6ecf93fbecfcdfc9056bd7b620b3f5e35a685ecfb4f94975d0fa0a024d2bc518b3e42cfda6e2ab20f98831bc656d4fb59340c7b2a33fae0fc05bad947ce8796be3eda8ea749af5fefa87db78564f7d34f74eb3e0b12ef9883448d37d3fa449a398d)
(pk 9 26 0x691ef4c3e1506f20feea134f7c678acbd2579c939b535d4e1e9acde69fbab49e5d31784c57bc9eafb18107fd707f767c133a867ae6b795bac53cb7b444fed516cabea72e50c4b15dc3bfaff61758b3ef5de2d16de5a64f7da18a819dd346f01a9d0de59e03660d4743feb87e57ef5eb011ef183ffafb4f5ddc4f6e896281add636d390cef8f73a568d7eb9877d0b8d603be324f57d8c85ba56bc82c34660dc51dfa82b321847cdae393d4edd06af43fd2057ee75a647cde91037deaabd738add5c70f58c33a50db7ca9d9fe215f4f699d4327714afb7ab6378d9ee2ace8b839869a4cbd712daf253e2391502714e17a4f584e1a5df5e069c98a4af72e60d608fbaf10354db67cd2c46282e2b4a257649d551ecfd96d370b6bec0d453d48bc94ddc0b4d1fe344e93b5a4232c557c3f7aded4e5d4b)))
(br 178
(br 110
(br 198
(pk 8 25 0x67b490948dfa6a237bb884a92e11518ee47be1567d39e51f14919c866df1a0f4c428267cffc7fc6707b1a38b4a022a9f36bba0927f2f248abec847277e70566df5c2b8d133a27fd734c689674d9f2ad93fba02db3c8c3e1ad3249367c6de28cb1def39defda73a098b5f04a927e34e77712b68081e42c54b93f4efb79397236f0f2c6a9c058ca47f9f0d034a94e24b78f822b1ca5ac2537b9d768e9edd7a4559db224dabee2a250d9d18a848ce70467896eb4c9dd273d1151cab81e86bd73b)
(br 216
(pk 8 26 0x1ac1de3de25eb9cf4f3e9d1da91144fef8b9eb811ed73fb37d3f920bb2482c5d264e09eb8cb688a02f7abefb1d851f6a4e4629ceef3b0e8e949376484ec992da9c5227d984b4c5f11f786c0f6d85c670ec09b57db055f6ea74643419250d2b9359649fd3077e96fd7653a4b25f66f3da88f6694ea7ee64eef93e670c0dd30c8b8c769bc4c697619b6a27999f6d24b7ea2571a7cade86210a431209c90c82b6db55a4d2bbd715b25979b5623b318cee89f1ac7)
(pk 8 32 0xd339c716d65d1a797899f1dcd31242de61d88dff646ce8c7434fee93e1a27c0de709cbc72f16cd987fb016da709fad3adf5e73a9fb504834f6c3a482ff8ef4656c8a7d8d6fb4ed6dda9edce0c2de62f2bb24a6e61cdf9c5a321bc99c84ba11a11147ff4c13764335909dc8d2a4df9fff2348625ba9d5729cafb5e48b9aeb36a727b84c76c81e11136249b974867c9ad30f80b48c8cbb60ac63498f77a9dfff943120fae1f53868e7f5c9e4a4d0cbbbdb5a64d6d5a49ba91ebb32eb3678b43e727fca6d7751f22e63fba31af9a5a6d14f65d66c670125c82cf791cb644fb040477b2f73a10fbd7c50493e95eba9db6f2dd39f7e2b17fd45ffc69eb88265794fb0ead25d8a885ff0dc911ada17d18965ec3935a662deb84a131a1a5d9ddf)))
(br 102
(pk 9 26 0x94c9c68677bdfe2ed9b1cf288a1423f29adbf088ffa7df7904d7cd2124a3389379c506c4542233934c84a8726fc963524911f4cee666ef5865978cef24dcdabd782193ef334e65e1a57f14c564d231a2e6faf2ea5d10fad8a24e2df9432c5bb11b5b54098d4a06c35a633c83a2a2d85db230b691626d8a3227a512ff0cb7c2ceebd8756b658262cdf42d73e02c64f8180d497d69649eda6250695752b5b63f02e1c7fbb9d81919c226d4fb3e078278d7dc955bb981a12336b05184c9bfc9fc64f812b81a0df7eb8c112ff4e62f975e55f556fcd6cd8a33b2d9a6d9609b562a10ce056367f727e1afaa57acf58cebe7f86d231a3fc5deb8ec05bcf161150918bec3a3a86496915ad6ea22e98451db0e1dfac7fd0cd6fa5706b22f5edb28a1144b48ad755f7d81a9)
(br 94
(pk 9 27 0x197ef88e75f629096982cea4d187a7d0559dd47f627973460d4429b4e7d089d6c31d13e9bdd8a5ba6993ad844a1919377c11875da73ec714d9b2577ea4f8247a3080ef9d1921df0d1b24d7de5e6f8b2465140f01d5db0e7f13a8c3d2146828354ee3bcaed870c2f5cc7ed45cc4999181d7acfe4157ccfd5d813a3a25834e65efb4262a7d1a4f89d2158075084fd0aed8ff734f7c1727e497665f3e9b9f72118412c557d1a4dcbac10ba5c53e5e4dc47f6ee21020774f331af5c34423fc37c805b1084e0ab3a9ceeafbcbed0fa81b3a278fc6c0d0515d1bef0e524040dd93e9b2b98242b74855b1fdff81a3fcf8ee56054f029c9d59c66c81cbc0a0d539d84ae7d1ff5163b08182635a8be391a06a7107d7460513f0532c73753401da3f6207ed2bb7564b979f0616fc340d26cfa2927c3576d2ea7206ba81f778bbe49f2b07e0d033ea489bb0feb80ddc06c73b)
(br 86
(br 198
(pk 8 31 0x13e3b9967c4b97209611c85f193f36dcdf64f57db219dd3de4fbfc7e3fe9c04da941a19b1c72142337d8e64322139620d79c518e0f31a7de40f0fc722b6eb6a7d822b33da1105ac9711bed9e249f6e99c0f3b56d55f1058f69fe7ac2415778a11434d33d8fc9fa739fc92f94dd2310cf950ba26e12450fc3d17c1a02e71ccfa939c24733a7d9249f467974cd6de07e7276511e5708917d881845fb2326a44924ea7f4dd47546def23844a191834926f4e6074e073254fd3b8d)
(pk 9 30 0x331077d5f539ad49ef9d54f3e03ee435b11de62a37369cc63c2d2249ff22f448fc4b622af404a415e54e308f2e6ecbcbe2aca342cef28abc82f6a7511a984698eb08ac644efbc8300c8a1f8add67446b10d37ce446f5fb031537de48c7aa7cf6cdc0dcbc48452f8c688451f8ff31dac3fe7b2a4f9c9247ae7213491909fee76379430b2f17c93ba709ac3d26b2f793ecbe2a195d430cc8da726a9f614f6021f8e4cbc35b2e7216e8d83d0e51b78153a0d0fc36cbc469d31637a8a654ea849d397901a49dc6f8d9b22912024d7e4ae9b509be8c9a3ff751bd41b6fc31742674dfd2191af0d005ac2485a5cef0b83493bff3e0c8f4ed53a469f6f9dc8a02c652308c736befa4fb83cdada88ddcf2a52783426c0b1446cc1149b3220bcaa8343f3907f3a1cd7c69320e694dacd8abd48bc8ae3589f69d108f51a3af4624e735bbb7a6e1af257ac67da7c4835445ee5e6f8d31dba4206e75de986fd1b253f815061a57c0f74e2c3f1cbaf01f501b1cbad33b))
(br 92
(pk 0 0 0x0)
(br 214
(pk 6 27 0xc1b87256329123915513ba7c970f41b511653d6bab670fda61673aff21727535f5547653)
(br 70
(pk 8 26 0xcfedcedf1587f12ed6c5e55f15538e4473e37e2849a7567474ee622b6f93709e34af998ac1472229eea88cc8d99f1cefb7d75795d151f8dedf9d1d8ebc8ebfdbf38b462a23396fee831dbdac7b71c7ef5c63dd8ce35bee7d31a62476e74ebd73587e3d1ce19a77524baf1269fda747dc34eba8f4c58d333be1bdad0d370bf54762e7d9c587e13b3775eaa53753edeb15a8e98f5a78f4c7978c7bb27c3ddf3ed371cb9d08853add62b7c6467eb9f6d60fd89f6ee0469a30f455133aa218ecac4ee37d8ed61f832f3897adb22f859c049b3e3642fcfb142b2d15c5b9d548284475f6faa2df391de90620b4efa9d6db4c764f7bc9b85c6e99c6d51fc54da80865f3e1709d44923f82f1afaaa4dc173b32c63eb59ba1739275b23f0d)
(pk 8 22 0xca420da7248dde3fdff29faf7bc46d69c949fef5c06d687967c24c3eed6d38ec12921c8fc8a033b8ecd61ff5234ff25c8debfd9ef3d73f82ed1291b4e5d031cbd715b6da67418beb2b5967c9fcbc9f5a9e54becb6bca75451a6cab9fe3b71f4e7d4e5d7dc14dff4f152130e6ef46ace7f87ae3bdef5cdd390933e3f35b4b789f62ecbecd6f2dd2b81ef5d1a52e39fedac707fe874c8a49094eab67f877ba63b9cd6cbcdf7662bd76cb6cd90a050d276b639359180d59d8ac71461baf1915924c70f4d62c2ee46de62834ee63b683cd20d231fb1))))))))
(pk 8 26 0xedb4438c60f9429baff18b5877eb8414932ef2773f8ccda65d3735a88ef3ac687f1de29190f13c4422b4dccff6282b4cdb0741082a0eb146b9aed97b0ed367e7f0f4cbbcbe86dd2669b9bbccb85d8767e1de46153baa3ca83a1424fa4246a46d054ba1e7fa34bf446a6cbc3d3db140f512317cba7d65b0ecfd2e7b29af5c70f5be86cc0ba38e99718f92b94749490f20bca59e5512095c90cf3f9ba977ae65cfaed5d51bc81ed24b64fd8d63b05637ae8d6481e52173aa89091b31f))))))))
(br 143
(br 134
(br 165
(pk 6 22 0x5783a2dbe8cbf532950aa56fc2ad71fcc5e4ad178ea6be33e5be5996126f2bc37892a178542a7fd72b4828ed24fadcec97b4567ae3ed9)
(pk 9 32 0x6313cecc835f6a7208d7af4979b2358f84a9c848235a9d732eb74273c3bd2059510c7bde3ae3bd198ab9c9ab706af74c0d1b0ac7666a77bc36320d27af42928ffe54300f74b3ab73b6c36fb9ee4b905b23f82d1e865d391e53b69b11a41fc86477eb9e5060687d4e1242fb6c94dbe6b716e8976d9903170c8e5ba043901573d747a58073b7ada40c5e0cd3cec7e0cbd4ab2f4f41d70fc5f0b88aed4c55a5d0061b195c2e690b95c0e4129955cc63eacbd5a873f1efb27df4023adbc7ab50db67d053b33f3285e0c5e95034fabc9633472dc714f8b8935dd404e74700851dfae3d828af1e72ba8be01d3a6eaf795d92df7ae1fb7e65df6ad313e94c2f03238fe07016f2c25e931090fdeb6095c8e3f85c8a69b495e4d7ad823f94c8e17ba81951924b739977af96dfb89f48ead038fe0ac9b6cad6fdebe79d83b638f010fc7f1ebae9564dae01795eb2381d5a0657fb8558c940e2c8eab9d33e79415b6f7dceac0fc8e3d2992ead3ea18766f7ae4d1fc54af17c8e6ba1abbc9ced))
(br 162
(br 161
(pk 8 26 0x7940bcf209bd1e1f94d3d708cfeac38be273e143574c20b8dae67d334a82ca2886cc2ff0b787be28203433e94d88067d6f8be5ab7eeba6414307da758e9b7fa4902d9ec39276fc5f3ea1a7a41709b4a834d7609d7fb3e297ac65399bca295c824a15da9e81d0e0e98c160e2b478285c6417d44a3e1b6c83f9eb361ccdbeb317959e4ff0a0ebfa0d24dc8545e2927fcad94f4ae1f8bec396a4170f901f53cb25720a3c2f3db181deb94a1)
(br 166
(pk 9 30 0x1481fca52294b5382f52e8bbb63f92732f64525f150c60ecdea4be119bc6e2ae9e8961b3c2152cfc15b24b79f5c0702096d38c4b7954f526b2f1159ef5d0c5f8f19665950324e4adb43f2a2d9740be1292595c7f0c2cc4b7f8f76f1c2a47e7ae2f0e3a7c27164b3cbd48e75e3117d7e3538fec982aa91ee2dda98ccb7a7e5d2239a7ca572ea93fcd20c9f0d9bc0e8f55538295e185e03a19e52f9e58f2b977c922db02f5c17b40afc93fc4cc2cff03b3f1541348ed749f7f28f2fb7db629473673c2fae9452598fa92e25ab8578fda47bcaff1d7cacf2a76a2f9d0820e10f8e6d4803d7ed3ab6bfd3a65e0b1aea7e51b5e55575e2413ebaf678c92e6bb2e7c17a7acf336d797190ce2c7ff970e4d0183e0b0681cba0a663317cd71ffcda937ea7a75fb5224f05f414f6741157631eb65f797ad9f87e859d8732ee3af43e86416c185fd3197e4ff9c593ea6ea0bf9f9492775ff790be82d7f2b3f48cfe1b1b3cdaa464d3e5473b)
(br 171
(pk 6 23 0x3187bcdc667e5ff292cde0b9fc1a0fd1f3cc416630712f022a69f13880b4ca6f7aa81a90673d72ae79749e503a7c2e7b296fc5492470681b4945716619f5c67c1d8f3fa2f)
(br 186
(pk 9 31 0x159c63da02fb69411fa0e92483a415781589823ec1d5daa951995e1f60e95e49395e47efb6934f88bdd27d3bf28f59d9bfc1ea0a6cbfca76184f28fd9e07f9b074961719011f12e7929bed38527974e3017925d0d9e4b2498b4caf157f434794edb5fe7f40ab2e3b477eefeb7ed21405224b0fb1b781beb9c4f2b69a434077042b879b4a9cac392496eb3a0fcff179924df182a45e5b2d341d7f53a0212c5f692f7df49e5a6af1724b104be6920bee35ec9bca2fb3fcd9d828d966ec3a6e5325bf25d4f5a657a90d17bf3fcc5e52caf25e9eb98830c4341cbc2fb1c74f202da2fa7a1f905fd3fde5475077eccb27b18bc9719b7ead85cc5fd6485e54c907e0e80905fd5c8edf6df94a3af22f85fc25cbec2f79491b61a7ad90bc64a5a6b91dbe8e393cbad93b0f867a83bc6a5f66081151ffa6b9876fa756998cef107)
(pk 8 26 0x21b842f90d4dfe76a43b0d29a3b0e7de9897bf709b50777c7953397ae6d9d5d0363a43794773f17452537da0e87e8e20e36fc053adf9e8da3967e76fa2ef4f7ca299742f3d74d47dc8a67c0d275e5ff9edb4e9f5e4769cc2f33190f82d76aa0fd0d4ae9938c7df28ba8e12d8d0de50bc8efb794d2760e93ea634c169abd41d4eb2ca7b441393eb260e6db1ef91ef28512d5f490748edca4831f9434ecf77aef206cebec039fef5cee187bd2beee386b357666a51e1ff0f699b2e61ae164b6a3f4c2e8381a163e05ccc343fa71a6766ded48bd71b03f11434a4281f81d1e653b4e9e5d2ad9eef5d8d880f123c6483ada9d52daf1c92fd469a1828c93c3e0b755d3aa3c1fc1d64d3a020ec617bd7059f295)))))
(br 166
(br 117
(pk 8 29 0x36ddcaef2424772e3b3373da2c1a4f5287314a58762f27a228fc6631b13e9c14db3bfdcc3a5e2583c29eb0c4f54ba95ccdcf1275632a2d41b3a0a45ccae5c361fc6416d92e2acf3fdb217a3c4f32293b4303d4ef718e1f12c25f7214366c561125c5dcba74de1fe7c76e70db659e2abb0b0c3c3254895c967dbaabd25954445d7b976dfa64d49871768b0179c969eb4c9b43c7081f7816d35595c54fe4303c7f1b3aab40e8eea75fa70e302b5877ffdce6b1f4efc4776f0bc0c86ae1ff6fb9d3e5a950961f5051205328ac7ed)
(br 122
(pk 8 28 0x335c0ca78db6c9b9dfe532ee10f2e91ef93e86dbe1ff0d60f72df70927ea794b87b3ca16940b073de187553e476ba31b3cf1e5c170a7aadb3e3c4f85948932c63eaa5dc43ea5d793bbfc5231f0a3d9e76ae63173e5ea4b8195cff299bc0e9ea1109d41d2c636796a26c9582e13ba1f52095ca81d97da6db5526fa4ee17f7c3be3ea7973cea9764ce2df7dbc9aecf8675631bf74bc8feae795fe01fa89b32b3c7f12753db7ca671f265d8726b4c6b8ef03833194849e4be873e1985fca06db0960b3cae2bb795da337c9455c8be3b6d9e70436bb15998ff92cae07dd)
(br 119
(pk 4 12 0xfa1b264a0a4f7ad8c178eccb65ba2b33)
(br 163
(pk 5 15 0x15eb5833a15c332f19041f6bef849a758f3c4ef5d2568bcaddd14a18f7ac9e0b)
(br 165
(pk 7 31 0x3994db3ab182b2fc26b379573bd231ea77d949545e15121535f123ed693480fe13229d934958a504d147d9b7937e7a290cbb7e3ddfae735c2f29b451fca40f68ec2a49b891c56d255f921fadf415da94164f)
(br 167
(pk 8 25 0x24ad8d3d0b0bc3f0dbd625c24f203f53ae91f083a50dc6f597d5e493bee4d6fb6426ac0b471e2d6a56634273950ab48ec290fdfe50734f454843f2d4ce3cc6669479299d8967abd60a1b15e10e77f940e65fa92e0d17c54c605f2bc7728fd214f0ef854dfe12d494845f69777e99e54d3667a6917a9c826407332ef2d7b493c848e9ea7325c541408853d6901dd02f3c8f0f72f8ae964def34f846ba5cc772028672e14df5217a9cc60f4bef2f92380717c4b0c56f5ebad0caa522c17ad9e306f45c554e1789da256334ca8576bab85bacf9d)
(pk 9 31 0x70935d9bb4cae7792a9cdecdb3d5b3dcd366b843f08b9de9d06e327409049d50b61156c94827bab91c2f6e804fa6138c5f5da1b2f2536105488099665fa60e22d9ecded3329afa9453855caed175a4cacf3dc82c19d36817db8d0c02153b3093bbab9212e927797a9ad3d6e9971264a9117c250c1409f20e4161cd752149ef1705985b64a6b9346754cd653373cab0c5397814ccf20e04020bba450be3c0a839ee156f7ded290bccfc64723e74572b1afc8a7749e0d33c06334f088349add2a47f2d6815da01f2f3fd2699d56dc2176e9046c8f2f5d48fd252579dd93ab69720e53378080fcb85e9eb3d97ab5ba41322e4984a9970332de795cf2f94f4ebc215aa4123e37da18610bdba3e63378cd67ae5e7ab0fe50b013fc69ee97086cfa5d6e8cdf2ceb3ce1daadcb0afb59c799b0714c364cdbb64a4f3b)))))))
(br 174
(br 157
(pk 8 25 0x52039ffbaf5b698c0d0feb46ef1cec0d110eea9fe3dfcae271c6c679cd20d016eb31481dbef2160d8be4fa71aecef14b68a8be5158c767b8442f190fb367f99be8e7d20d0a196d2f24b24edd0779401da52f2cf69866b9ee1119e725fa9baea9d6d3fd5cc666db2b9f42f2769dd59af5b69fe4d87907dd795d5885f290ec3b5235f4b7f189cc5f0687caf3b410d73bf29b5451cf1d03bca5782b24d7014e9ee4b539276eb3fa9d5fe35ca9b496c529649eae15f681d8d59d4afeb8179dba6ba44f7792d465ebaecd2538d9e4b273a5c089ec7ccaf7bd687e534b1ea2f8a9059b31bd7570fcff6b)
(pk 9 29 0xda070741a421b317f5e51e52128a0217d693fe47c20a9e725e677c1d2d42e1f9086de5317f4f2560e33795f6db0b87e1eb3f0681b9d8ca67319fe50b02e94f6989ae0d65aad870fa7b5b7aee3bf118ef55c42ff0ee3e1b67edf017f4ae795fe620773b69903e7f8ce7f5258e50f90b3c4f2b990a5ad9e112794e64097e867190dee31a92b858c434538730e146dcf4c9852e94e0cc472d53dccf20bce1c0b8caeebb7d701beb80e5483a4152f28a4ae745d07e3e05ab14e34ebca2f81c567615de5d4764b254e6514a4047f7417c3b661a1dbfc3b02bfdf6fe9dcc47e0ed489b3105193ebd77d9453be31fe2f1de9c15e1b360b1587debd68ca7acf6b18dafc90caddbd41fce867e9ea08c85e8e8ff9f41a5a9da74ff66c549eea0e42076a5053bbaeb))
(br 160
(pk 8 26 0xe12f93efa8e87d5add1a59f94f5f93255ead9e55bfcd20fd4bcaba296fe749f75852da3292c95e9dd3af28331c57fae1ca74c68639f28faff01f9e2919f5c66023e1a1258d4aaaedb5ebbca17c5fd02f51e4047dba609bf437ace5c2bd6c94d929b8cc6d8727de4c3c328acdb26d37d15fb66eb7e16296ebacab0e55eba55872fa7b3fd9b9d71e60b193763873d46ff485c640f7bdc4eacd9312d3d0d767fa0ebca8eb75567d2483072ac5ee7)
(br 120
(pk 5 17 0x756eb1d0dcecf190884834143f794e561c921f21)
(br 194
(pk 7 20 0x7f6d1f439ab6e99b24d6cdceb73efe4ed3c5f5437392403c7bb9ce5449fb3481d8f823ddd47d06b1331113eab7d3ff4c9f21b25bf66c6bd9ad335f53cce9a756491e9f64ff93cb3a862bd8e797681aee3bfae161505844c587e7d06abf10bd074eaab878ebad)
(br 125
(pk 6 20 0x14e22a93dcbaab27f493fe531c78baeb23f687275b276c394b95aae02c233ef286df7a63e8375034a9d5f70d87e4bc0ce72a0b7d9d764f777387d7e24b)
(br 178
(pk 9 37 0x1f1b49ee7dcaf3b80b0d2111d0b133ea4de4f89e85ef07cafca6f93d53873ca366fbabecaf53f09d4caf2b113c0e048e9490975bf2bd993d31c9b95ecb2d143d4781da5f6216c973786deb313dbcb0c05be80fbe824fb348559d9b5db1d5adfaab9d4ef5c2e0d31959bc2cc131c5617fb8a41dbfe21ea0f94ec93e049f07853d63c2b1b02fd605b10ffc81f436377e9dcb5ea794cf84bbc0484825407f193d1d796ffaa18abd61b3117c92414f5d6290aa9c0554db52f2bc816c40d0faaf4531fba4f8490d3ef16c3b746c9adc3d5ba138ffa6c13ac922b0b80b48342f3c367ca8f312e9254e117ae1fb74f5c0f9393cb362acf6e8a44b49ddeb57149997f875123eb7a9caf012a25caf31cbad2cdc1c2eabfc877f785f159530af5de159017dc57956969905ec29ee6ef8734c27d719b83f61a22c1b4f3c3ebba480c7d5eefd59d457839f5d62ad99f7ea721f482a75547bb95ecf1d79da5926b17fc99798fa653faf3e56c1fb153b480854299ba872a44486aa771a7d5be56deb775c8555c485ff2fb9a60e0235e92a81caec124bac7584851c85ed)
(pk 7 36 0x15d5fd7bd19013b94cabec9ef29eae5ef6c95a96011f48928d6a40e7fa3af2a1b9c538ab9cff17abc2e73c5e85a5ba985a612f6b3cfa77096cb7487a824c4aceb06bf5c5e0ff3da5ef15af496ea31d9bca7585f18b90b8ab1c82570fa0e909fe0d09050fdce02ab67bca49c11dceb11))))))))))
(br 140
(br 146
(br 125
(pk 8 26 0x6fa933c6fa5d39b8522576d0fc2bcb17c45ab631b496522f95f7c228e2ac0a891c5f65bfcc1090715f022b2b1e4f529c235f6abe3fa1e54f769b8576776497ef5b2cff110adb49e5f9fef5e795d8ac60883c2f5392f1c2903d4da2bf5df632ecf27b360fdea8eb25a4f601f4b1aa82f520bd3cd2bf07fd45f348f5bea92c2dd0bf4507a87b051d17d4ed2eb9e33e3c3f29632ef4a9dc77568a2f888ad67974970124c5fdb5611ed764b1ae75a7b0d91e2f60b4503a3a9615482050f038a4a9b49655c5f14e291e07e3abdf31bfdf6720abeb25f64715f68312c4b104e58d224a1f94e9154744b23ab897a6066903269f4ecd2079495f761d)
(br 119
(pk 9 30 0x3dd8c1fc528ce6df98f74cd4b2338e872ae7afd55f0e52c5f43ad30d7cf7aedaf37791d0b68198e6795d8d8a06d325a1d3b12d4447afbb89ce3c1f9f19a3fd731cea5f8bec6fb95ce455aff9dbe3747c56f792cbaf475f642c796cab2fda6f5df6a295759c6390496ee7512c7e8896678fa7d1c111cbedebc303f1f0e91e63bd743a76190bc1a778190bf3cf63ee775e9f7dcf7c8b18cfd757c05e3f9e848f2b33c19bac728a0bd5f864319f578a720db251e87c3a1088febe7b18fee73b9ed5f43a4b430bfecfb03da431cafc638e4ab9f3bffc9f7565b6635ec13bb740d5b67e6bcf488fe7b738e456868f18f448f5142f27c7eda47a593f5f072a67607e6b8e53d48a1238edb61db982fa3baa44f65faac7f7ae416373956762b19c31091d43cf278fd44ab17abe278a70d568763d3f)
(br 117
(br 174
(pk 7 28 0x64e7b158d499ee570f8127ecdb350f315eab6c537aabbbc398063d498361467ce037bc348b1fc1fd5b3254986cca6b9d7bf4af6d95ea94ede558f1c7cb4b667cf82c315f8f68ae6714b3cb53b95cec21f4a423595864b5a78ce9cc1f57296352664bd43669e408a7193db657077a1b9)
(pk 9 27 0x1925678ed1e3affecc33ab8a70e87b99331b06c84779cbe30c9ac216b663b052fc08fab6e703db4077e796115ee59670c3a8e993a9ad7e07eae3c327f1dc1e0fc317eea86a748b19c940407cea419e1479d9b6292fc8573564d43a6ba4594c040f19396ce1931dbee70915299343356390cc7a1d6d8534fc413204ab6b1b1a2945296d8569467ab436784a1dc906c15726ba19dd3e3b43a6f2548b87847d5dcd965ccfe58476320acf3b080b1b6737a1d2143c250f6be8cd993261d0343359497e4dc9471676078adb55b73abc3e9529192bdb59fb84eecb2bb9cdebd32e1e8cf1c8faf4c7923faa8295c39420e548f4aa52d719a7e7b83b52940731faae7269f43d32e4b21841522663f8a6a4c93d771ff92b7e985455c87d76f256c08053d3995726c5195f8659e6bcb149bfaa5d6329b3cd70db350f25c076d583bbd0d536f683aead83e044999ed64b6df8ec14e15743c6670ed250f94b2c76037a1de3ab739bd0c18bc31dbe66cb29cd0e907a89f72c6037d73c1e279fccf878eedf61c7f37b6c6c9a24d0f114d7cf25570cd2667ed36b9453393594b9d1d649ed0c2ffb))
(pk 9 35 0x29fe72b9092c97471f5be13893254f91f554e47889ae0ac9895488fd38c114d0be57ad06f2f148bd0f17e8100a7d1c0297ab057478f23f7cf6dfc32180a9894af9c7aa530fda63b36c45831e0ad9c7b9361defc84d7cf31b9fabedb602dfae4659faaab6179bff736ebe2be4c0f724fa037a9cceaa6ac3bc24f2f349bf8f294dc753ebc975053d37aaa734f89b6fdec258af45b3bb5414e657a68c9d5b5cdb0a330537e4ddb57d39ab69f17549d9b6a605e4b5e95e9129d2ea609588444151f8cab4b80526db756c65f19fa1fb3270ce46da923a1eb985d39cb2888ecb0cab3b148be23c3530bedb336791d1eaa56421de9befde123eb184b3d450f2b92c851e1de3f97ead26b25f63d6a4bf21116390d3d0c71591e930fd1ebd01209bd55c74dc3bd87105b47fb1bf7586ed46c3b520e9df4e7926fcf90f64b7e47c664893ec8eae2b8afbf29b3c3bdda98b65e1fbab2835ea5f70148bb523d4c943bd97a7ccaf64321a390d5cf6b91db85f4bd00c3ccf1fb84af05294d27cfa0ac6f6126b2597bed0f2b8ecdef7b0ee1d3104050c3a304c1412bd97bde57750ef874d6e770908cf42fa69124f77df6a27285eab2383))))
(br 162
(br 161
(pk 9 35 0x379ffd3a1e8c87b287d4f9ee53651f82846454dc3dde836cafb7aeb08ebef31994653db787ebb48a9c45c45af53e33864f95f4aaad9c3f6da9d613342e0ed0a4e1e16771c361e99acbb49f87e0b1e299ed966f489271fdbe0a1fa9c0cba7fefa66915ebed756925d18da8d046d5ca320e79899a7ccb6415c1ecd8c8d9325478f846d22338705ebb2d76b97d2b8288e1bc9833fb43e2e76f54740f520ca2bdf95ccd9e522a53e921cfed3de0f0fb642c336f60c1f537905b7c433e623c8f9273ccb3a5924fc333ee4cfea609f4a43eead37d8adb484fb7b1ef48f7be34c159bf61ed49e086c3f2c29b994071f139a5e975347e51bccf9f2481ddab2456575c9ec55498c7d20ac3e647b2e54c1c538f3ca970aa94f50c4ba734bcba6f4605e311bdd3cf280ef2421fbe80e3657c7c29f5b1e69b2d73ca0f0d7b1baabed27b326fc5094157bcf7ac38203aaa3ed38b55fac3ed7ae558f4615a48db222b27a3a365743cd3b33a01c9f059cccf24dc8ccd7a77ca515a4d3e4338a7bb195d5fdd)
(br 171
(pk 9 31 0x67b186fccb8d22a65269704141baabd06e9dc25ea9c77a314c7a5711833b567f93048e053fb40247728c5b483ffd93743cde8cdb023f2f40ccff5f140333d1994f334cd76916fbd7d9259d3995c8eb94fbc9bc963e05f392bd3e0af2b90fafb397ff0ff7e5d030081951cbc2015cb481e984dfff4bda7fe323915661f27b141c322366916fbff2393fdd3695c96dd62923a41e0136c8ef5d192e6bb74ae1f27b1b658a1619657eeb30525191fd9a0b34b5deb65966c62b48bfdaa7a76b8c946bdeb795314cdf1fd36d37e6bce637e9cc145f66ec3ee87ad3b914c0e7d07da664165798b69afc23eb4b4e7cf16d233e139348182d3724939a3873f59641fc6bd3fc3bf75eb6d26e4e6dacb2dd039887cdaa285f7b8d798b9300f6952936286c3f53b307f1a98fbdd257ac7fd91fedb0f01c2cd29cd1d1f947d19430808a64dd1db2e39b5e51eaae0ab38da8e41698a93731838093c94afa47f8fbd78f)
(br 117
(pk 1 0 0xdb)
(br 110
(pk 5 14 0x1b51994d70f9495cf7696331d8a31f6c56d9)
(br 181
(pk 7 25 0xcf119452b97dfe2b8f9aefeb6d8a24d223f3ec925707e3e63a3ccf0429e7851fe76471fe03660e0fd3d86b92923ca7c973079f632d98fab9cf634e94546e13848e4512594c54f9fe3b1f3843e47539ff3d0d7b2cc30cc2a91f653ef636287d6656630a0e6d81e3e996382f95f907e66a77bf940f8fcd74b1c714959ef3abd43d1e15a3a187cccae63e9)
(pk 9 33 0x4d19fb6193c392a7b07227bd92b4d9be0a1b3c9a8c1c8fd4c67e0f0847b7d84c724b7c3bc0f1ee647bb7d487c4f0fc28fea72b9b472e3b0a7bdbf01753aaeb3ce1d32e50cba02af5e9c396f23d9ded1197ac5b2d9be4b640aff193b414558f8223df15e3bcae3b523f288d5ef2573787e3e0f9bcccaedaf21fd3807473a07ef2a74ecc599e1fc95c93db2df2ba9f48a4fca57a195d1d6ca1e7f87eb2de43bd3a920c6f65918347b36320e61f7e1f03cc51d07a24bdf94b51454b9b6749398e0a1565a749381e5aa9b4d7232c199a74ec03953dc643e0ad159acd93ce5e417c76bb68af2321f3fcc7079e4eb6c64e5c1d9ea776a2fbca1f31d8f4803da555ce19f6fbe9b207d747e2499296db481e2ecee289e039743e4f631b41c7f20937cacb0fd36c3c9736b790d2dd453cf2d45d9d46539bf141fa750d3d69b85be6382b69240f1b175a6537d36ab8722ea1ed6f95cc7d3f65390c825456df3fc649ec547))))))
(br 125
(pk 7 28 0x52949383cf644189b2d545be3fbaed2791e9260ee993f62303f29e5a70490bfb79c1c2f9f24784cd124b17eafcdb9e231cc06ae3fc8e022b24ee124bedef7b85f9eec67f8acaea707eb845b239)
(br 111
(br 157
(pk 0 0 0x0)
(br 113
(pk 4 8 0x3ef943ee77097e4b0fc2f)
(br 161
(pk 5 17 0x48b36382f86f223a24921dafb15bd67769756eb9c9e1f)
(pk 9 33 0xdfeda3017dc8757693f29b48ecb9aaece3369cb2447321317d84e6b2493d8cf5aeb7d5f24b1bed5607b4848ffb91f9642ad64f21d26739277dbeef2df25e52424f3ba58db0c977236a32f409248556fb18b5bee334f033bfbcd26b1b0a79c85f66d6ba22f4a80cd68cc4849ebbc10a36f92d449e8f3bde8bc077a33da3d963d88f7e191ed28768db1e46b510b9c49e19892d5f0db184e2f36b5bed0436f68fe4b6cd935f68eabe5206e38d6f65d46e714950d93c1544c4ac55511ad1ed31fd82b26624fc90840cba8cc841105a71a1ed39d74e72a196b0be368f39d3e7c3347ba37d2c7cafa3cf6bb55b74c5824fdfd249295754d32221d1635a7b9303ed66462aa9f335c9ed938c0c7f3492a908d778aa193f0a2321da1ac7e884fc995718df5f66bdedaf252294fd56034b2152ea9b253ea25623ac6560faea1b4b6a8fd886a46bd2dd7bd93214e63063f18199bef9fca6d1cf0d259277692503348187ef411662768e1732988f2cec2d9d0f7d5eaaa8b0e584afda0bf4cf6b2cc519dd0f2451dbf6dd1b51beebf304c81ed234e0a89d93c3ec7))))
(br 174
(br 117
(pk 9 29 0x25e51cf145d559c7f033169c41df0cae83fe5cf9e57427b048ba72ba1325fa72b6ee47b8cd18e50a24e7b8a9376d9202572e56bb4ad64b68674759b835c96aa4eacda36b306763ddb4da863c2a5702e2aac3e416b8aeab7736aa87e19924b2cc9e3363178cdb3d1665bea573be7bee334bcc91de916a4cb099ec657209bcc5ed7300f81ad2bb69073c31678cc8dbda2b441fb919ecd1e7f9ae775c8cc08d8eadb664125eb9ae659c35cbb2bb4ee4f5cbff5fa6347a8f380ff1cca36e5d44b092da9325e17ab3a3c1f879f75b02dd989b4979fcde7f9b61f4b0c66b6b8ef7b30d85e9675106c7c9783f1e6f368510d9a59f9c6773345a8a2319810fb9d9afba459df6cda412b00dc9fee50cd678c030c54651b48b25e7764d724f4fc0b1fcc40ccfc60a6f19c78cd2f36afd1187c36e5738cd290d3f1ef1fa2232b7dceeb93fc65eed635854136ce9d3e4dd724bcba7b95cf6c7b57aaa359be4d4767a5d4303e71ecec9f93c3ec3a9)
(br 113
(pk 5 21 0x7f8290a932b1fc97a4596108a7abd467b4325856a592ab0bc76e715)
(br 96
(pk 6 21 0x230a53fe51580abe4b0e63e9edb36f692da7c0c9e1f2b25808c92ca8a7add25dee298657045b4a989e5190a9160515bd)
(br 133
(pk 8 22 0x53319925f6b514f974db3071bec9e8442ec2359536c546c4213d546115584a33e494ba33e688704d714e19fe331de358332dd7c06173c210a4ab98c89b8295f5d693286dac20a1b39f3fc96d184ad643449f0552236781977b0ea2df2a3e3b7388ccb7beeaad679bcbe57d885fc66dcb38449463cb61dfa545ace507b915ac1446a35f3fc9e1b1f2bc76c38e3baa99344dd29e9ee38ea65f6492476c3aac8cb3fd45aeb39a58c9a4908aa956b62b0534a561f9c17cca884554560a434a3d3042b6bab28a1bc8454c788f1a63dac636b1f64c9264e50d9ee110672f845fe4b8cc8f32146b86333f8d6a41fab1195dd)
(pk 8 27 0x6d6b1981517bc8ea9fe3dc95bc87850898c793f1fcaa0a4fd46f46b69016b99eae7706bda8c188df6c935c0c569ccaeab4f19815579e3e151bc6f7f93f27bec43db49b1f962ad2f58febb05b598c333cab662b2bae7ba55a904404da032237a781aacaa54164a1fea6144dd487f04358be573df04ff114d73b8093f030fb747f0b5c1034f61c47d5b331052932208cc412f8cbdc54cb4f36c30f90c9721b5aa9dc9fb49073e7c1995e6b0bd9fce07a42fa5bde4fc149e770108441d3b454058726a3a0ef0bf3c8fc91ac193d18d6a5ba1fc602a44eec71e2ab95143738ae077a6b9f4c49e32dd293b)))))
(br 122
(pk 7 25 0x1ed9257659dbed5598fa99372bbd70aed93f10f53fb369af0a29d2057f8a6fa772bc1f49293426903fc8f643d473ae8c48f6a246d60f8585bf26a45a307fecf657f95978f6d6c3a1ed207854ec93ba12924dd12bda8b0e07b4bcfdf95eb9af641f3654e280ca34b859c9ad9fab258433ba1ebcb2f26e03c65ecc1ea916249d9ebb59e5c6d962b1)
(pk 9 27 0x4dabe57a453d268915fa26d0d9e145fb5c3dea8af4a967489f6ac2fd7d1f8bf3160a573b36d087f2c26b8152e7b56e1c87bf37e26dca55079bfd219a955bb18a95b6bf5cca6f2ab1ff18a1f5fa7e2ff249e62b31983c03d92ab9b91e319cbfe3319cc8a6e4522ff8cefbe4c5f87f337bd622c96caa52fbe690f6cde728a576a65ff3dd0f5cccbb407c297fcccec1f1924a19dcaf36de9293c85870a9dab8ae3b24b14ac519489bd932787d8c4f211219cd124a29dc1e2484bd99ad635a917e796bc907ca6e50c66af3855c1740f61df766af428b632171ce53f937aa326f43c96cd7b4662a77ff85fb1466c53277152bd0cd7291dffea2da0a0462b9a7a8787e8de9b86acb0ed925b32ea2bd0af1f9c0aab02e2a89493cae6b61eb7eb8f717c9227f8a866b17e1487445fdc92264bd1fb9db55f2bb194c76ff)))))))
(br 134
(br 133
(br 157
(pk 7 25 0x38b487a9acf31574f62f8aa453e6f7da9c661f476f908e2bff248b580b678c333b530fc32ead739779ae0d269d9a491330b5f816e48e348f4c98d08ad9edfab15b561fce884cd0f68df424dc9e662faacbf2ea3)
(br 127
(br 136
(pk 8 21 0xdb654708a0ee3a3d1d6c88cad76c102c5c67eb15aea66756fa3db544b9932f4f36cdb7acc9bcce25039eb325f2892d389afa32a2bb03ea7df6ab4a372170699469ea8e194f3ad3b0e2f89e676218eda895e0764cab3e17eac0bd160f60e9f5bc32517c2ede256da792e33f92be074301d791bd2b8e0581f264bc0b03a79ee062b1f27c27d5862a2f75a65381d2fd250be3e7b9b76dce415591c551d91)
(pk 9 22 0x27b66751e3786c07aa57fa8a7c5a201d3132629d8dee52747f5395e862a7b97ea294f2cc338f9594e9d0b1ee463eab49a2761c5f8e89fa9a56efcf5a9bab49dddba9ebbd4794d9e1ba18f47b8b22ff04430b17c1b7238b07a76cfd30ec250da5c22b0694dbf17d47371b2f7ce751da381a53a7ef83d1dba9bd3ebd27e9bbd227bf2066e8192e4fc30e6671ee070972e26cfa2a552b17ede5e88aa74a6684b782949fb267baec3639982a7db01c2ca76966e2cef12a9574955a58266bb06151b993fb06efb8864a4bdbf0733b734a0b78cf6cc9653ae8b07faa655d89b6fdeb35c2cd2461de082cdf56230592bee2af71d74a1b843f9f493475c5522a4e9cc54461bd128e08ded2df03d35d99b5a4eb28936c4a24de2e16fa7820b4e6df99accaf2381cadb935cc4d346338b7d2766f2f86f3486e0fd5545f34d94eac53085f3b2edf70b0bf3ed))
(br 112
(pk 9 27 0x17c46cb3341dbef2cf42a4d3d5596fce55e7e79ddc60fc69422b334677861438cce66d581c54c83abe9eb7516c49b3c55ceaa17109925716925ef792f44df01c8f187ecf35cca1731e96dcea19d5c279dd3b1bf3abf15fc607488d7ae619474f82b0fe31af25e8b6d96d86dff8cb783e5f557bc6f4a65432fdac5faa8913c76f712b3f28a33db3d88b28e5e3ee8a154f334ac764bdb2aa3214a20b9bcea8e8424f2471b8d9f4825825d10a395eab4669e26981d11de46ead1f8510a8c3d65e3b56bc86f6e755bb7d54943d4f4ea25cf0c23c12389309c47a4eb6348560ab4868edf37dd51894be6f8bebafff3f2930bb946f238ef0e2b6bdaf95f0dc47462342729ff89ea10b1a08da612a88d043f2283720f2e2ec8b4988d5e0dd8c45e1568ecd2cffc839f73ef0f3ef55826fcc2915d9764512b2976e561c5f349bcbb07d365e159f7956b5ed)
(br 167
(pk 8 27 0xcb19cb71af4f535c910d108b82e3987ec15386c99f935c2dbf6e91b3f29d7c655b7dd9f8673c55ba05ec91c0b7b1aeac3fea0b8e65ce4467ecc3f0c275070babf8c7c21f90b1c42faa9c6c6375f16c92bf0d8a1eb49d863e2339276f8f8354eaa1735bde86c5e38d60583b116e751fabee769c60d437bd223f8ccedb2121731bd3a904badf70935c4ea128c2fb419ea0f9d9acd73c86b054e620f99c2e5e85c9e8446d25d1fc97da7187721d47f1abe6b988a8fe1f9ad4ef785db2b90962ab5ee0eef5c475da8d4f3a39f1421eaad07e3ecfd5f1db7c3d0bb9c6bd5e31c41e1839fb0d99740e2fdebb4daf71eb3b3dcd6cd2a6d9d08cbf76892b)
(br 172
(pk 9 32 0x34dbe32a1068497e0a063968b1588c4d926f3462d36f14c8e413d9e7ea133072dd8e747b65c473db14bf4cce3e3279950f364779ebe5c47ad89406df3a21ebf76f51d4591cbbe176c2313640fd5c41a7b37d1cc70f609d40e9b2cb8fe187af17e8b56e96fb4f6f580e5f93c95b27bcea3a0b2dfd5870ce03edd25b8ef3d84be0b21de0b3d4db6fc73af1eeddba630a33a3a2fbd84ea2cec129835371963bc6103f278cecfd928e9340eebcbbd4bf17d8d973b5368ce2b6e867174e8ffa8db98dcacdcd37160ddf07e0fcfeeac4dff1fc1de8567dc67a999b094def6e85c53755e99cb7dff05e6136b79d674b7228ff54162399c2eed582d334dec49bdecca6f592dae545b25f85e91d571f502eb67532b96c94d820e639166ffc88d90b4a696794c671360d2eaac24bf4893c94175f36496dd84339292db057ae387f73304cdb64f3da6169b74a64a1933f2e01faaad9ef7b6d224b632176c92958673371d82d902d2b78cdc6d915abef709f9ab981c578a255cc560666cd0a07e671847c716668ceabc619d4c172fd32ed18e28611fcab3a01d9131851b)
(pk 8 30 0x1092c819ec975cc7b6494dac155f6691686f0b65d093757ea7516297a3f28a51585c3088ecd6e82945631af04da3c2dd0683f5b1d876cd321dcf4cdfbcaf859d7483876f70ca5384fe9d3ee3a838fc155b01c3aec11fcad9d17ca6a206fc2452dcef69543b1f172a6eb1dc98dd47fd737bdeb68b57c24d706a9d821fab61845686a2c52ffc99aa207fe276288fb4d8a32ace13b370fd4ee7ea57d4cf5db86e4d6f90951af2cc5f29d3315ec86cdf364dae5eac4863267))))))
(br 127
(br 115
(br 104
(pk 8 27 0x3dc33bbc9bde77258240d8907ffcfffd60dccceaee498a20ff718849bb8bef5e680ddaf509cb7711b34fc8ec4b5465eac1b570c27ac860e257e157ac5163dd1e5675f79f413abef7928ad1e3f8dc1b926627acf5affee335d57e862afb8bf2b29b3c7224cfa07762b7887a5f01ccfb60d918ec37311706eab1f5dcc4adfdc5f0bbe69ea38ffc2e14e7bf7230aafd6b7cc721bfae2fcc3efca6e2cf4fa88a91c2a8c5ffdcbbc117c72152d45f2381c0c97a43dc24b52b773ff7dd28cb87abb179d)
(br 98
(pk 9 26 0xae69262326c2bd5f32bec45ab88cbf660388ca9d666bd621363fb04cafba1ebb25e398499d7353e8f5e96bc56bb12e38398934a25331af09cf9e68fe2f839c5b2bf1d71592f7b8c15581915d5973ab6bb19de9d52f01dd646a22fc485dc7c981ab2167347b8e6121fc930399beec980d4571fd61d5d75b23aac8c56df5db975b8fe163133704cc4bcfe9e9827635e23fcc0e03fdfde2ac96120ceb717512ceb155de57489d473579d4eb43df0bc7f0904d67d4ebf33b09301d15a18454bec2488edd6dcab2bee407e226ba92f343b030ef7e96420d5f95f91c5b97af6fb5a91d18457ccf5fdc360b238edd40f44f59282c5c4bccc0e67db17e4bd16cd70ed2897b303d3b2f4d72f6b7d48c0de6c7c880eeb5105e246646916272e3f85e91c748241b6c499a41671dbe97ba9bf82db3897d7ef59d5887f4a756b9820660f561d19a2deb7bd226ff6c5412ee062fd2c8b7f7070541c912fa382b1e98b26d2ea2fc48241c4bdb0197c8e75fb9945f8bb94725b9a52f31031fd979575a2ffa8ae96a22b92ccaa2cf2385f6c0e2fc4fce740604e0d3e0946cdce9135df33afdc32833dc7f35cb5155bbef5602d94277288e2ebb01bb8e7d7)
(pk 7 29 0x1ef479bf37e3b5166fbb9ce72380e762b7cdf732c7ed82f2219abe16745bc17dcb57bd23930d792647bdcd3231d9fc3f8efd71834426742583d6a3dce07b6f7a886ef2533b994462f238a9a6242e75f9bee26c616d3e2fc24fe099d60897a4071fcbf91bd0668e7f2fc245f83a742c22a8af5a454af8fe2559c65c109bfbb9df3093665675f85d8a5)))
(br 125
(pk 9 29 0x1eb12fdc2e4faa6f53b6deb7934afc7bad784b573c6fda21379b7ae3ad2d5c0babecf045ae4b52fc36ae2409d5f6ca3d30b4c761b57709897e6f76104b4add34ad44a7f04eb5e04a562c125f04fad5dc28f2fdf3e5cad67e293f36c25aafbb4b455166d5f5da3c961b2fcc55c733486dc246172fd8a1605f14bf695e91abedbcd038139ce0e9c66f4ed34596c5fb052d95f511152f28ed9b2ca7294e2e7bc2c071b3a819ddb7a2805b0369bb05f26ad82ff709bbd17bb2de5dc899a26d760b517dd7af7bdc56d76270e6bd0bd52ab17d70762b8f4de7d517aed3091392d995b21727ebb6d922f78fe20fe164f2fd5b7dc5af04afc2e33bd6fbb7894bfaf94fb65bcc23b29d883982f9aad9cac9bde3393d72afb05f7e11297ff35e98a1d9fdbe4f2b385977b20e29c28b31121649e2fb6ca7bb7ddef5ebdc079115f50b6138a4f79fa4dd1d237dc0e3604928bd50abb61af2a98522af8396feb9ee131e5ba9deb896ade59e27e0bd6fb983f304de94ede8f6d97e7b8f720c8ab958bf25e4bb267bbee4f7ad5f17d72571db6c8cdead7bd1ebd39)
(br 110
(pk 9 24 0x3487cbf4f9eccb63fb32aeb3aa9dc5bbbfbceaabc92bfbe7bcf77257d6e9a758aff56fa30cdbaabcb8fe6b471eff29e57def513bf5993c4faceabc46657c7f0d27aa9d8916cb848615dba87fdb128347c0d170ab374854aefb87f0db70d65672691ac7def7b81faa23b6d9a4662cd9311f9c22f52deeceacd310b89335ee9e6464dbc7d76ace865f9ca0d7bc676c228ad0f4f01d6ce28eca507eb657d934b635b138545767f064e2bfdb278d82b0c35f1af25b358fef79a5dc24fef4e2543d5b7dcc43389fc598ac3359c36a71cc330b566dff5689c6bdcbbeeacee715f153a1e62ad9acad3fd50734d442784fb21d8f85c07df1ef4e470ec6caca7329194e1b3dc8e3b669ca561363ea203a331cdb2094f3a87cada2641144ab66fd9c6f07e9c5f88ee465fa9cfe5138d39ce29ce0f95d0c8d99892adc7f1c6dcee1f0bd56c8494ede1585cf7e698b24cd663de9cad0f4f66f3fae417e736c6ca7331fd3dafd7)
(br 155
(pk 8 22 0x332dddc3703708ee442eae5bc3244563e093afee86c9276fc41375f7ac82cd8bfec9a8bdf827cccdd84f58af971bf5b9dc3fc5722f8ec1c0766d2e15c8ec545f030b8fef9abe57aa7091b48ad5f374a85607f327ec99953a789f9bbbf17ed10d13c5f34cadeb06c1c8c0cabba22999eb57c8d1e1706f1db01b100e8f4fe20d60aedcbd7cab93193af9616f385c7d60da3f3c6f246afbc0dcd923b61c41e3deb466fcafa7dc8dec42e237515f8b6da4234bca85d9e627d3203e0ef7f15b995a4eeb9679342e7d41065d6be575bbde6bb742e466345acaa159ac0326f8b3426fde4bc2b8b615f581cc8931b6647c1b864f5e8e60cdbb6c370f9181837d7)
(br 160
(pk 8 32 0x34fafe61eaf55cd73b834572f94726acead3e71e57fdee5c4f3274836dc20aba4e69e74f4e2d3dd7ae629406a53d766cd27ef16c12b1cb847cdd49add0f5bf738fe173e7a6be6b91c5734a7db982278f869764fa79efef3e6c5eb9907c39bb3d6ccc4ef8a05ebe0f715ef6d8c63a5ba3ab4f586bd7479dc6cd2317e63e6bbd73bb78f2afb351d04fd4675aace2b15e3c9e956be9e39eaaef26e7d4a62cdb84afdd9270d8e57e0f466bb15ea9bebead0f7668f238f8aed72abb9c3ba7cd895f693dcafafd6683d796d95cacc48f7d62afc0fcf4aed28f790f4de47391286c88331fafaa8fe0d3b9271bc3f8afba3cf58dbde910cd5fe2bb6db15ce8f4f6907)
(pk 9 29 0x29be67ccca18ab747ba381cebdf0dc06cc40ec12fdc5a6561f11715f76692f1264a71aa3344adcbf7bbb8be45e5df6fbbca3cdfa9eb740ef9a524ee71fdc2661b0b8cfbc0eb8acee6286be7eb8e5c0e6f792b6ab4585d775f23872b64de17626cfae61ccb484d1128fa6108ec46ccdac1fc07af9f333442562229277db85eb81ea84e55e23be92ec7c638a1ecdf32c46c08b679303729c365137f9d895b892f1378a1387d54e295b61dc962f95edb79af8cb59b7931dfdfeb1dc7b812ee1f2d522d96d9ed6092b4ae7188d95ff5b75f319330cfae0f99e4bc8e4d5b81d38cbe6dd73e298abfea250bc23d3e2a3d3c67bbadd1e517cc4897eea61330d894cc67d7717505e9e378fab87b86d766f159bf5a2cbf6be1f5674781c1a792fc5fa568b4b39bf48fdfab3a7acf0baedad8a6ffdf221bd1d9365b25ef162abb7dd92f5bde75b6c8d1d2d7af55462e932ad39))))))
(br 125
(br 115
(pk 9 27 0xbd049a49b0b99f6e4a4725d1ffe064791f542f563dcca2286df70b8acfb45abf824b2a2deb9eb91ba91dbef58be2b47bef9adb2a9eb9186e174789912457e93ee501156178f697536c97a736fc2b92e4177033d8ae97faf5457a2c984fcceb15ce40caafb8c79275d85e62e3bd7555c8fdb64caa8c55465f36df366927026da5955ee1c9fc13bad7e1588ceb5f858f7815537e1eab4deffccb4b15f2aad9bdff92fa805f63c912f9882a49a455f2b11f233e4895519546c3757c495b3aa357c37c98c576eb1bc2c941cf78276692f0d849bccb1e247de69896ffde87fd6bc7512ace3fb3f37822db6e7395a7d606bfdefb9947f0de8b22836c423bd3298f1c128f23bab9df3691fc7fd273459d609d7ad2cd8f57cdbf3f5c7310da897ae518b0209f9bdc758368c5e0380f1ef9b4a5922e74a7bc96723f)
(pk 8 31 0xfb83bd6176787cd2e3d5c560385fcd073fb89df33ab8f9eae8ea7325c4f24edaf234e68ee9026d838be038927e15647880e68db419e856fbe6cad7cd2e3cd3930bfeb5f8071f953ae2b18274a00c7cf9567d239aea2cf53b6c3f1557c940deb6317bd712ceb13f4a7acdb348d8db6122f83fc57ad3ef5dee07e4f71c8cbaf5c5626cbf0bb7d7604559bad73ca7957a2c5d55e9712b57e0403b62fd1c79ebfdc4f12e3d9b55136bb60b78be0b19bbad2f38c7f15f6bb6d9265693adc5766f05b3617a717e631f9bf141fface4e267))
(br 117
(br 115
(br 136
(pk 8 28 0x14d8b171282e771ec2809bff5a12c595658a3cf3763945eb98e59f1186d9aad059fc3963c8c2e3f988c5b2eb99ed76de320ba3e447dc284e3fa39bef61ebecfaf21b5bab5c4272b91d9a02db2f6d8ad447f0b0d79ee2afca1e6253d36fcaeeaad28a1791c3995f8d1e0a08d1cd785e628f4f8166232381694288a89c8e2e5775097bf1816151e09dd5bd5a379f417b1388b80e9b68e05b9208252f21e124be3ddc23999d6e2d3170cc5d050dd51e0a2b382bb91497a46ec4acd5125e66db1bf750b62bb47b282e656a1edc5bc2edf0bc17069f05e037b623d85dd64f99747872e6e38fe1266655b9ed1ff3)
(br 146
(pk 7 19 0x20998052d22b9d5828ad33311ec1d59d4ed5c772ba382e94d1eac315dbe197ad65948bcc315f3c7f39732e8f6e9f37cae411c9ecc4cc0c7f578826fb9771dc2879ee15c0a2db305aac9a5ccb3da7c8e05b7c61bf97030b2dfe70932abdd16cd70569b3457edb1c788224e101630909d088e5b95e2ebb9bc144db1f511e3c7712c933c2f6fb84960c0684c47fbd)
(pk 9 36 0xab3b85d7a0b3e97e928951813bed18f73342f1fd4449c34f8cef36e668b83f85ecd11f2f075ea85d3089376a0c20ab445791267b8ffe6e31d8dfb72bdd4cb95d0cba063fab4274c1785cc68e370cbbe23a362056ca42ad98d519448ec2c557501a33378a3c4895ee1bc881391e3ca617ab61b3171cf6ad1fd5465c17e391d7306559105a7c7b47560b25fbe46775510a2f1994561cc8e49c965789b25ed1666bdc1bc795ccddb06c5ecb23b4fa18feb9af6ed9bee32d9e734cb6edb0bc9389b4f86e62420403a64d3176ee55fbfdb7ebd3ee4d8fb7772b9c47022fd3b1f74714c180b9c0779701bed8d9a26d762a3db2ede5b91c7f431ef5ae72591ae835e0598cfea229d6df235b8dcfbb6c54ae7d8dc9602841b89311dc55062d5dfee3bc88455850f37af4b73b21e04bd663dc6e2f1d63ad567b73b1625ad403a28c86baaf0a35cab46db794339)))
(br 103
(pk 8 29 0x9150be895c0615ff86e57995721cc9e09c9781745bdefba85b31505a662f2e053b0290a7882961d8a8cd053d25a7da68f551cccf25ab9443572151f13dac08e702064a9e92d7225ab83456cd84fcc7091d3d3e579ec8cc44f70a11ff0e64167a8884a99cc537c084e3f87afb0f974d6b97cc9e0d390374522df0ddee53cd5bad9d768b185b1981136c9884ce58466e5d22d3f5c9ec308cc5e9f17fc76359953e3e1187c96c308bfed9c95ffb26d327eb934c4e3386e6515e6c5b11fde210bd3c3bf98396633909ee4aae37c9b85168e95fc29f516291ceb4786e46388091d3e1bdd91a7896c7c77d4ea75a16c48672116b6f545b9d86e3)
(br 155
(pk 5 18 0x10e37d92f67e1b05aa87cba3fa9df345b6d818349e2b)
(br 88
(pk 7 29 0x911cedf2166914f810b6ce061f5d83e96c9ae4576d90c78db0b1df2e539599e1df7eefe691d998b14ca57d10587662aeace23f2e91619bdab4c16d16c5a26572e3b8b635897bc8f4a4f06876569f5ce30ecc52f144082dbc02ee194d6515729f48b2795cde35e77c61b3185bdc4a7f)
(pk 9 31 0x5127a11d562f2325b6ce447fcd745d772eedc1b4f1dd2f3e7be2193ce76439a71dc182f1ca106817127e35af44d9954e3b47bdc020a4bfa8fe0b1b6c796d4ec505d1636293c24f70f587239ec8d5443d1f8c16915eaa90db086b87cf96ce237cd0cabb471b23c3e2351e2a7051ce48d686a28e2470dd125849ef16ccb07f2ddcc2bc2c8c0c944665cf055383588d621a38dab944fe02dac7f06848181b8c376488bcb8cbe1cf90c96b7069bbcb564fccc6023939f97118d93c1b862f1e59fc35109629ee1ce3ffe5c7343999af668b53c6319118c5b2501851b61b6b25054b72e67fcc1bb98b76b57129ff4ca210d5eddc58d8a8e92c20d5e987c7204f70e42f67e7b659ee8657bafcc363f82cc41a7600ab93c2f0f8e467c7a7a4b710f9da44eb4e7b92a2d84b152f6627b1a3c373dc96629164bcaed95c9dc7612f3b3bb4d30bee4fdd56e05932b)))))
(br 112
(br 105
(pk 9 27 0x109a6fadf7943964dcd1051c6911f2d0f51bdd5e5bdbee77ddc48f96c9fa53ab07e6f02d86942fbf5daf0deb737d4dcfa647757de89e46fd71ab3788fa80b64d05f9fb51f765bcd0db6d4576d6699edd465c522246f66853aece19a08274b896f4464eaaf28d5883ce6972e84fbf9070d24109cbeb3e43c2760ab387e66bb5e8ebd311d941d73610d99a2e085183afd4cc5f3610ba6119e7c07db2b0936932460ef95f4dce73bd9beacaf3e91d3ff33e6b71f36633ab15173ebde17dae7b8af477dc140e76cbc32f6ed33e86bdf71939ccbff9ee579b086cfbc892af7482b2fcfd5a1f7348cd602f9bbf6e03a3ee92bb3c1fadd34af3ac35bef10d79d82e8e72eab6fc56af95fd4b90bf688bef98d7f1c28d694a2e3bdc7d03bc92e3eefc36654fadc949f7bbe625dc03b35c84896d9bab49a7d55b0ee22a65bf266adf0867d49572cbd1cf2308af13666140affcaf3356b78de5787e1235ef707eab3614c2b72bc2e654637)
(br 101
(pk 8 22 0x2b9ee3dd973acbf57a514755ab8ec46b74b9746f1dafc4526cca2c3b5fc3027afaed7ac133475c22c7ba117687ae63b2fc9360816cca2d9ba2c57c768b649b28b68b5af1d73f21910a218408ecbf2d79dd5da2a7368b66a1a4405bf98bd0ce8b22da5e24d5f2a7592c1ccfcbe1be0ef9d148891997eabe878be1209ca2d28d2479a2f95c4b709d95e1260e2575ad2444d87a5790961d1606bea0ead2a3b25af5824666395f99a24cd6ffa1bde53091dfcc2299aa1525a196bccc6bd9e21bbf2e758b62fce4e38f4fa71fee4271d29bf25579762a3715ef7db)
(br 93
(pk 8 25 0x27d16c5c96d3e0262c72138f7bd06d18fdef345f907f9f8498bf9a5ceed0f56d547ff54171f893485d0f6601215cd9a4d8cd28ee5d89bcd2380b59761d89d730fc96c36d9c6494aebf013e6bdefbd506cc9d47e4b608b2fd17cad094206f076cfbbe835fefbd04d7c5add8ea074f64d7dc8e7d25b2fd1957c3f2a2dac94776d848ced31d86eaf91c3c24d9838f73ef55b686d9cfa4a3b0fc96c257b91c5c257bf3)
(pk 9 23 0xde0fc252d84e6b1ef0f19dd8de4b6b9a50d8ccec1dfbd94646f170eade257e25b1cc66336faadf739ec5f4f95eabaa4745b25b0c27d0fc0e320c2de3dc2fc709f9896cfb936173b87ee3e084984984e5fae7d5a2df33e86c96d16c0ec171cbd25b6086cca3f093173dc673425e5fab81f939b32337aa85d761dafcd9d39db876945fbb9267b9af0c1399a978acba5f81d8225aba7f7e7cc9b34cf756dc25464083ed6771c841b5f92f03f5fa72f512c930dcea8cadbfe1d63f4a37ff8e1f9f323959192d8613e78232ed5a6b99bdac6b1947e450bf6f1270f304c16fbb12919bd59cbf0b2afae6bb5eb05ff95e1b9561e7b9959afd962b1566ecd0dc96af9559ba376ad36082baa057623014b634f8e3ad7c8f0f6f08a3f1912c43fde57b36a8a94705ce0d7ab3d566958dfda8bf6ecea643f1b2ecbd22baccb012ad7ee257b0487953b07db))))
(br 152
(br 105
(pk 8 21 0x1ec8d0a361c183934aedf289a40e825715b30ada09f41c611073c061b0b9f71f86eacec4e2a4c4ba37b9dfa67a30dc2862073d835333c8e7c17526fb82e3f3a838280e37e706ecf19a30d7cda277192bda45f472b73f22d9da8b988295e04e8e0362f7d105cefb679c11dc2e3b8935e0b98f399a33628c20a8abec4af17d7266db7bdc70715f7925d9e572bc158b6d820317698fc6909dc436adfbabef7b9734959ff81d0bd5349f706c92bccfddc6bc0ed33e82fc48cf62fb9d4dac00bf76b62df7d8eee2d1c2437738bcd272753b)
(br 101
(pk 7 27 0x8a8f44cd59c946bcc59d6eab24b086d3d6682dc4dffc16b1deec4bf5e31bd38e1b1f9f462475c9f5c284bb60fd862cc7a5f8a6c3ae8628e5d0f4fa422f00bd8616cbe7bccb8bedf0dd7a17f38d237710317ef624bd717bd44ec1232345d6cabf7185b475d5f24ebd2aabcaa45b64b07)
(pk 9 30 0x31aa472166f1cb0b971af0c2e725b2ad676988e455cd7a25b2f7a8fccd0bd982e044b3dc3084e1735fbcbd0fdce62c13e91def0b9d8cc8c5fd5013bae4542493813b3cd1592d988399a47330c2b998bde02228d99a170b0d7541ebdeecaa97ef9a627d2fd3db1162b13666bf0efde9161793bdcb8615ccab8260f1c96c2fea8115e4b668386c4a2e198172ec103bd62fb670f4eefba3aee76d95a0ef616cf7475cb5e9f584a63b15b48cc516ad01c0bee47eb7a668d9ae331ec4b1048b896d297a308fc0731bb11d7607250b85d7c0acab28b010335a3ae08b3df870b8c3a5545ed9ee2be90fcc80dbdf9a471d88afbd50c217ae64b61dde8f7d6d5f072a2cbf4196f7a8fc723a96bca607550cae4d1dbde4b61786fce55328ecae4ef5673dc2f6ff89b5d97eae61fb302c5c555f9097e95b2b5cc96c2ebd3a8fdae359611dbe9826b3a890b86ccd881842f2331126bf2ab592d85d7a1f80741cf72ef6c09761261c1cbf325ea591)))
(br 157
(pk 8 22 0x19aaabd5a7d0c678d7a2af4a9982545f808ad115e2feaf6c0bdf16bccc08b868e692b84d298bff9f1d0d22c6e7239c751fbb7f3f52614cfccdbf33f17ead44ad9563f7826d5c5f32a7df62ac60af1df4a67b238cb0c05222f2ac5f5135dbf4b2acfa8cd75c8a62f6fd5649d764b67b9de42b345a4db4168a9125c5f5697e842bb3093db37e148cd38cd284f3be55fbcf795e9323f1)
(br 92
(pk 9 28 0x5a80c84ee12bb0751e108a2d40fd5bfe3f988b5776fb942fc278405871fc0c672bbd9223dfad76777b877699ee7b00fd425ca0ff84afd73efa8f08c70e275c0a56c1c41c3b7c6bd2e67abfa4cbcbe739ca139376985c7f0fd873ebde7751634f4ba2f9d94c628e00e35f6e7d3dc57bd8bf47edff3af3e9d94c7bd1197739040ca67b32e32dd77a80e8f9f88ecd3796e3baa3f8487ebb179442fdebc5dc933212d495f70767a8efb0e37e9299d78bc2f6ee203afd799776a4dd9faac8bf0bdf4eac47f062f67dea75b93b8be1794c308fe10b7fd4259f94c667fd316702cad4b72bc9a330dc9a039bd4ba337aa5c228bca63f109ddf451c316fcee6c22cf545566315fa0d182f02f072d41789738be65018fc62cca9e9755f02bf6b5f30f9e3d263155db8a7aee79127cdae43b730528df03f57dd9fa7a33928fe5d335546208ce84d27563f9849a41dc2635b975cead435d83f12bf4aa2f1ee94dff3fc89cedfa4454c5a5824257eec95f30263179f)
(pk 8 25 0x3dda782621b8dff70fdef1ec5ccb8c478663db077e1c63c10fc7f1645a83fea4703a0483c88548424bf2e81adc166f316dd519e678cafd530e042e3f8d824ca06aa777a397c7b15f6f2ad6c360201ddb0704eb8fce5df47b3f87f1b85cca06a3bf1dc9b89b09dff877aa91ca24207c6a6239826f18a39ac670c3ff86c04f61f83f171fdf7ebc09f78c11b024ee65ebff85c3f65ef23b35f182618cae385c76c133aa0d8f7ea28b0ec12426bf55cd979d591bebc17250b1c505be467743fb8c1c632238b87e6fcff2216bf7e067c56ccb5f488d78c86c3f33194fefbd68cd5f488fe6f5cc2fce4881cdeaa326081bb)))))))))
(br 133
(br 158
(br 125
(pk 9 28 0x8c48aff3c6f4799c2b2a5b83f124d7db9c9734e09ca13818fec3ed23f7cda220b0ac22db2fd4bd61ca47ea3fa51b24881c947ed2dfb0e17ee4dddf5df117e1649c1fedb8e0915da60958f7524912718ff0d8741581d3d66c39897ddbef593cd2a4539af5f1b70ba789e223fbfa47195825427dba4e5ce9127a208f91824b85ed01949bcc3ed0583a50ae8b1ca2911c986537ed1a4a83bcb75a2d9327b104b6bdcc12be238a608cef5b34dd4f4fc714ac522da937ed85f0adb41e442508956780ec56d9bf752467d6ba9a5eb3fd0ef947989a6440ebf0a8ad4424ff6d92496c9b9189b43ae3b658aafb3dc5bfe229881c363415ffe05697759adfb2d9b0687eb74899abf7ac1383a312addef3ddeb5c87ae3bc8191d9b096de5908c4bfc47b4122f81b753d679d52a895558d962338a9fe138e50fffadacbc4505a4888b25da5ce11a7)
(br 155
(pk 8 30 0x38856916c43f7d9bfa613bb50afa88a159ca4dc4984e587fa2531114cd93f79fe0bdd37c6de5beda51d74c5d955a311c188e970c1336da9f74ff7ad1de8378fe843f67a32392e4d436598ad46eb31112fb43d18fa9888e3d57d7624d5adf8f01fc60b3feacba579094a1b4f90e2d1e6f0f497248471b7d4e37f19f60b7d252d5930f704df6b8561f9aecbcb50f49708ff4ff3eebe479af3fbb5ebb71bc1e996d262e1f237a5cba495cc1598f2c6bd0bde86c99259e24f74af6605b5d8e2395f0bbb5431fccc3f296c96a4ba35e87af22282c34db2df4abe4bbec2e4fc0c1a7f8ac3e06dcc6bd7a9169a3cb75262e4c068d7af73c64a4aff59b6de6dff43f89ef23fe7f9ae8fb737c36d318d)
(br 120
(pk 9 23 0xab0522db1ee524b6f595b855f007e573bae14325dd55f5109cd3cdb814f2795fe6b0443c20d2bf7c0d05ad9462d9d43ecb6943db6cdea47038fe62238570b247e38fba3fe99ebdf29c7780edf8fe6226f876f857c22e3d6575a3fcf583d7c23e290eeb6c7f568075898ee59b34cbedf0f95b496132569f6b9b2d1dbe0760a483f4ba316e0e5dda3cbad266e8f80d24dd4711da8b82d81f1dfc731293c39bacf3950c8c2fdc92ec128af7ef8bf4d07f07d3124df24b377291cf2cf1de43da3940f0e32cad34df7546795147281e9f7780eeadd3fc6463a6b09c2fb6d9ee5fa6ea5db46fd0b3fc9b51cf236fcee97cdd491091e981748fc5fbdef3930e88ce5c8e2afb8d787aad62ab6c62c2d8febe567b88e7f12e0c5aed796f2dcdedb62856c4339a03f5825b691df317a856f733752044f7dd6dbd60552958c1fcc97ef59bb9aff188de7fda6fc527ff2c73495e09a25f9930701d245c9268c5fadc3d6f30e5425d193f3777c9af20730f440c03a362c2b0e87c06daafd303422496d470481cde476df58d)
(br 115
(pk 8 26 0x156974642a262b773de88e1bdeebda8b622c076587f1e2d51f8c6fcf11ead6f1c2541ca44221ad52ef5a33aafd2b7978907e384aadcaf3ff460e54591e074679e2f41d2e3f8cd880f4403a3cc4a9aee54ef1761539e3c1fa8182f491f722ad825d8f4711c916dee2c3fd8f7f53119e6894d3120e433df480f44229882da4fe431512d1523a83c8844a28e24f731a33cba8eb711e98481b0edf1968e3ddb014c4075a75155b919feadb36f6fb1c090bbd3122a477dc307692bd3d216fdb6cf5cc3a37e860dc2cf37867b60736f0443ab08969427169438f23a8975ce6781eacc6d70191cadabcb01c12c760db8b766474b857b7d9eb9a1d8625def1a5e90d3f9)
(br 110
(pk 8 28 0xc70fb7596de5f11c57bdd79be2fb3c7d0c9646bd4e1246996dbd295e91f225126354f398c71bf56e1216fcafc5716084abe4aa73f842ccf237b1c56dd59ccfab3ee7f35d82e7c631d96c3b7e6b8c7ea1f48a9c2a954531b349ae74895eab34a5f584ac73cc6a9ee416113e4bf60a9c14eaaf24b131b14951aafbd68c56b4b1d561f57deb2fcc87909666d7a5ea514bf32f054e0a491fd2e756d83f968e1fdeb0d1a59a9d96324b9c5bad2241f5f834fa4787453a121df2f7b4c147ae1d4691b0765b38cf2cea2e43a7f248380ebb0297edf8ab3de7ab25c2112480fc4b0b4d59d824d55b9c4bc69ba7f5391ad2cb9ba123d18ec4321a6ea3d1)
(pk 9 29 0x3048e8f17f2213665052bdf6066feeadda519f60ee233db27e620fe3c226685ea3ac7a50cf747c946f475d8441fc7f507d2e6c21847f07ec73c1a0fb74ea0e2f9aee76fb6c1a061e8fe4ba8b8c8f01c2fd2b63ecd0f03d77d40752333262111fc1b8eb4190fa325c65caf5687e3ce28212862f8977cbf3fee407c0e4bd71b9723c28fe49228460fb214fd51fac07f781a078d01c97739980f56514717cad83068fe515cc82df3362f7b640d8daf99a389576acda2e102afc3e15b33372c66bb0c51bde66cfcbae72083b2f0aca445f3a8fb0e6ba116e55ba47be05512ef2fc93b7dc73c395285c5f03dc21f64d5f3366a5c25a3720be6255a4bf0f99b34d76f9eeb967facff38c6846f40703fcfdd87433599970eb48447f608be0dc68df219bed59d225237ac20687aec0f19ea6b8447f56c5f99bff79627f827d6c7))))))
(br 162
(br 160
(br 157
(pk 5 16 0x3485c37917d7ea4d8dc24b89aaf65ecfc3e27ea99f4339647)
(br 151
(pk 7 29 0x58caa828343d153b57119153d85db20c3bcd3cfc93bee5dfa4b57934e8a9eae5e2cdfe6d56dd0f3047d979c70e7d094c7413fd551ecd87e19bf6b993c25ee5854ac971d7953897d0c3ec3b2e3add337ea18e6097d553aafbd68f68abb03a457a32cb6ce94d)
(br 166
(pk 8 23 0xbd87b749b7190d2f01aef2793f8a41368170c0cc59534c62fae5e29ee80bd20bea6aaf7b24536fc1b6f6baae5ba417b893b6b4503888b2ef32e1eb2c570e1530fb5f45a8a70ccb9f61c82b96e9582fe0a1f927d2e6fc5dfdae6c03d33282fe0a98953bc7b2b14ea849b7e8830cfa3ce90b25d97883ef34e1c46a9ee90ca9a6d243c3bc94dd67c076987dffc4868e0bf7acfd1acb29b7ef29cd3ec56325c82f78acc7ba9a488fba99359650cbe8d3058d04f5e286c48c32a056fd2216609b549049f8fe489c7f5b451af0bf8d9957261b34c2f88ed77ecbd87059a70d97244165ded142e65f7429e9268286db47f1519fe97a298b99417d4669f1925ecb2abafc1698cc6c30b182c7c12e9152fb35937534d974368a69859a4d78cbbfc5efae45ba9ec7)
(pk 8 30 0x658300d377acfa9d57cb08fe0b0fba9e0b0e1deaa2b3e82c2fe98689fa97039b4b39f07c6f89c41acfd5e03a69ee0970655da87de2df75566e4b9bbc3d0ef067de20ef62cdfaef0ab4e98a63669f08cd271fdc1579c67cff06d350f09ad3ba6b9eda616144f3107fd67f42d8e630d141cbed255c271df9ee15861dedb5531672937680c2c779629043f42ce761430bf0fd22b0f9ed9792e8f75ec386cfa49dc53e57b4f2412e0d9f93436879370f56121f93d40d47))))
(br 180
(pk 9 29 0x27d1a187da5a62442e687313e2dbc83ec72e70f1542ed90b3dcd7892993f15e8e1f8158a566fd7c7d9efbb4e2b3a3e302dc40bf6c6af8387beece853091f6995e4dde40ee263b48d7a74180ef1253850b0fc0d8d88e44dc13f6e2861fb857a3963da04a773c9398e39709350de5c407579b67d4e8e80ffd23e48258a711ef97ba862a6e8a87e064d43f2f0f4690f42dbe2bf246b118e4872c515ceafccbd9a65369d84accf6fdb5b7f655d21483b6af4282456536b8152e6d639f66b8298fba32f62dfd6ccf9557bb5e6949ccdad9b5399274fb4a38a4c5f1019c5aa99e7fd2b2196b92959f48bdcd6382ffd1f68d1c66f564f769298285d1d71fc62fd365f74ec60780e0c79fb523fc7e698aed699d148c7324ad27ffb4d9cb25f8d3b41c0723a7db6141f03e30bb7)
(br 195
(pk 9 26 0x187641c1f06a7da509be7f550f40f1cc1fc501c5c4b5f36d4825ee3ed9b4d8ac73647160e1f5f8c7696e96e3d8d2dc1a3fa7d3d5c81cbf375f4f6df9bbc38718e9a2bc915f909c9be13c7c1c946bfbd1c421a76e84bee1038859e2443bf2de18cf5b899f2699e6bb4a38e420e94fa736fc6781b7edfb766e73afa6ad98bb520b8619398569f5287883f212957ed3680ca62f9b4a6a43e4f02c0f3d0b24d7310fd9b26a7c6bfe03ecc2d04b7067d2df3f018fd8a4fd205abc17471891d2a3a1af03ee9c52e0dc66e8d743060d0fa192729b376e6eabcc4adbf4f5b5a66dd24b9be24d2bf4fb840bf8abf6fdef489b3b6f593eff550bfb45faace62ff260d039bfee1123854d6edb1f8ff09f3f470b745d9e6da505e34223c744701d097e721fc95b53e7f95ec6c7fe8d3be2983d0b159f788568e03f792ecf057be1a159a4bfd967e527b6303b2c93bed876d034e6dfe989cc5fe31d14f8a726912639f9d)
(br 200
(pk 9 29 0x489293f42dfb7709ef0afcfd0a48ececd0bb6cb715a7fff37ee64897615becd6d8da3a034b82bfb4dcc985629a10312039562b4abe176de0895ee3dc66345bcfb1c0b3d877d89f6ebdef31cafc93ff1bf2a14d4b2f32892d4949a26f0d9f82d257b0e0629b881be8f79201d39b48a890b0e3be247d5367cf9ceb90e734f99654859e65b2984e927c169ccff6685c16ec0a0cbddbb7da07f820a236fb49f4cd61cdf476e578182ed2dc2bb4932f7ee237f46c57bfa7b92beee1292781aed8e6099588e1db3e0fc349705e30addba732c26d3f9ee5f98e5b11b9d732dfbc7e1b08a251594efaf457641ef9e8da5c7ec164b74b8707e1a29bb0af181ce8df6de75c64c7212505632d5b39b41743398bf784e52be3c6db7216f97ec3b849d063da3276b60aed70b0f3e3ef69ff0291e79fe57a3a4bc3c7b2986d8c0c971f)
(pk 8 29 0x36b894f1a6bb7c5625fe892ddfddb18ea4092fa7b0c7f5a52a7e5bb24a5ef32310a1f2742c9cd1c0a1a099f19654d5e0acc85f4eb7c3e5ab294533982ee83f2965a7d0f06a7a4fdbb7a2532c4b6d7a86bf1bed213fd4f9f48ee12bc82dd713745642d448291da2cbe4fde90c2c1cfb8adb61f9ae0d5397e4912549ee9e24edfb7d08472f94b498e320a871d10b6a19c85fff403d253c15c2638e4649d29b8b850c169f3e93c4a5c02e1a656dab3b3c3fb760b677127e56d236a7da59eddfe9266393cfb850a58e4507e63877b0e57b48cb693c2e94fa8798a3c161f5ee3)))))
(br 166
(br 127
(br 125
(pk 9 31 0x1498760b7e06e38882529ec36e5d5f30e19ca77c1608e6823c73db65eb4f114db15fb994fe94abe8c629295abe27faef47ae9eadf6c502f0eeae5d92e39370d88b3dbf57cdfb0518237a229944e8f18711aa5392c88f2cf5eef84453a629cd7b824164d65bee0620efd7e2792e91eb4a7babe26cca145baf69032fc8d549f8351e3988c4f234a9cc826fc3446bf64dda85f8f7f8669274e0e7f5bc9104a50881ec527e57c34160be95a74c4a1cc1cc16f01e3cd33e9be2ff96fc7609eabf045d2f22781c11647dd15a880ca97a28b0a84513e4c228edd6a99afbbd6f753c4253dc93a789ea8a547b7293dc382b3dcb2337e47a3b2c7fdeb24ee73eb8aef2d4cdd149ecf88e880c494e4a7fe7876bf490ca523b69b4952d799a67d7c56df089ef5225ff897ee17df70ef483922149507c9827a80e736fde42f9d41922559330e0e728452e17fc8c3b4bdb394a8baeded)
(br 155
(pk 8 28 0x12e6b35da60605d7da53c11613cff0d7a0ef1cc3e6db787f1bf6c9b0884d8c21fe6f865dedd0458732381175f24cafb6cec6b1adfe6db791cbe1913ea9553f1d87c4fffc0da58e37b26ffc0f0f8ec3fed95856f792ed22fa084b990458930e62bcd36c2f87fcf75434f1da8a7320954931aff580cbb39705d39fdc40d9f019db3427d38be3b6684597639b498e57d9a0b115e8c70e61153a7c7c1f6fc50447f19fe9eb25e5af0d77ae1a78aa9e3b638b5f8a322b5e8fb22a42fa4424d4e66db2960849cfc325c4ded)
(br 160
(pk 7 26 0x60e90592ef594b26eadd4e6a29f35c609bf6bd6d929190fb749e546606d28207fd63669293f93f369041cc1fe803d3c47fd453e739ae549f5f0a95996aa073af65d5acfdce4778b61d569f512694dbadb490cabed2608f82c39e28dfbdda57e15257936f4b65934f8c9bc3e79ea1b0be167ad7edd1b6824bba8aff4cba2c709efac16aa921f0d)
(pk 9 23 0x7c1fdb12e917c4b55ac6566a7d37dbd62faabdea2e2df84822c1cc707c654f8a039299a4def89524df8d7d432c70481dbe4917ccd2a30883ea71fd543f98ba44492bf01c8e1a538bedb3a894f9e57e0d60a90a495876581c8cf3a447d49b0c0381e989748116a5398935c4679db694fb6bf7e7523ae252e326d3076d7bc592e4bfee14f3d22216db5e3fe9e91db6529f65b4bcbdc229d7494994d33eaa472a0381987862981c4987d312ef16bd29a33ce08860fa68996ab128974f92334bee0e67b5c07bf1972a5fda6e9a5bba6696f3da7c8ead054be0e6d6fad4dd12e935dbf64cb525fc83fa572954debf3edb5a7a8dae52fca5b66d5fa0c2222fb4d3822076fc341114cacded334afcc7068f80d72a4ff44aa7336e844aa0e6fb0ee725ccad90394e3e7b9978898fe4c9d7cc3b64c71611f2481f149f66994f))))
(br 122
(br 160
(pk 8 23 0x145ed5a5e4180f3f75ec3b4cdf94c32a5506f2db0be9f668261fc818ae934526d6cc626a9cb247aff84ba7fa01956b9bfefd1052b269f24f7bc569f648ff9ae17dc74e9301bce7e65996d7711573bde58705dd32dfe3d18de41b0e9f531960de5c5854a6e77935e44dcba21e54c18f8aa3b507a539975b5fd2a6bbcb0eebdb6cb9bf35d0de16c54cdb2e155d14f2c7fff40de4821ec57d69f37a8b74bafe828ff9af97f5)
(br 167
(pk 7 14 0xcacbc5de59f76997da2b329b7ffd36f89b33c60b19a12e93d8a2989f234c9743db72097f816d26527924649a8669c759c7dd90fef245bd20926dcb9049fff43077485c4a74cc7d41f228ff860b7f5b58a67)
(pk 9 26 0x79d3c6f78a92e32aacbc220d8934d398abde1eaa9f422ccd2d37b32fb49ec5052cf199c416ca52b267dd09b108a9edba2b52e5dbf63fe9b58c0c9e146effe1a6f6dff9436293c659fa4c5f58498f6c8c54d75c82a8b6bfa1633c2d7e33304ea7fc54d6dd1fd5bc605b5deb5c9eb48a50cd5052aa1d10f7a91262a7baa844652beecb1fffa6314ccbd4ac2f982bd753dc65d199e319c33ee14ca6994f1166995da0cf53364c7f05510ac49ed7f5bbb6319ef05226531993599a7e6099a44a426c498197eb3d5b7dcdd2b2f53deb35c97189f0c67b4959aa27996cd0c5393f267b2cfffde9118f753f6d780f899fb4baa28697285bc53384a1f35dbec3bfff2bfcd3260db8bdc258aea3393c943eff013b2beecf1a3c4997db2aa058b922f6c67d5c70936d3c13991ae88169414424313bfc1ffc6a26b81b642e2b6d556d82dd9b7fd097fa1709dc48ccd7e27aa9eea212db152fd15b35f76905250581b1c88c7d5bac3ab64dc564ef09550329bdee3b6d226bae4bf0525517f4c6671f6f)))
(br 112
(pk 8 27 0xaf9aebe4a49da43febe9ccd787321088ad3d3088a1846fdb32cec4fcd339ee2a520c99cca37cd667041742659af11c77b6515722560f934c9fb78d6138959530f53a8fcc1a21c589a8e5333baa31286d823bd38c24463b0a5f8494f582420507b4e334d13a8f92e5f8d8519965f27792aa84a1839446f699be5f4f97a0e6c265d1bc94435e58ec28f4cc593732e9f28a38ae932dab43d6f81c1d76d91d59e9307edb34f04974f99c4b9792223d2cf152a81d6f9a67c120fd4ea2e609ded1551af59ad96d93f278acca1362e0da48e23f5f8bfdf088139a2ff6cf715695203856a5b6cf56da4227be39d)
(br 167
(br 102
(pk 7 20 0x55c6070ef05b3839ecf11559b05b2750b138238a46cfc14cf7d789f5a66ba901cc63084958c5338d7185820bdf0ed558c28cc145655afb79a415ee06cceff0c8177cde0bfe852671999a1842733bae3088298aff3cb0e0e05bdcfe9542558ce6bb048e1facfc450b399ad3a6127b8acdeebcea360a536b)
(pk 9 28 0xa4f5e309da522630719ef829eedd75e26929cd38aef34ce9c4bbcaf9daaab597b3c97154e6df92229667b8ed946778b9a6668c32b16a719cd76303f5da3199d8aea6d2a847915ffd2ea9d0a9d8ca46c135d2297da26c9e41628ce939d475d3291366c2a7ffc3679754ef1d71d527e159d274cde55f35d0d074d725de1ea732094524e5d71156ea1b4566de44d93cd712630798c921a038ce29d4538a6299a465e86e313fc98d6cbb694e4f9d17a3bf2441cb6752ece662b5eb46f6e8378b0c65ccc1e23e09eb4331a12ef3593dbfa656d5338ad868e50684661326ad8454ea4c5c427bdd0289b4d65b65ec1067c55206d514d67fe80de20fd8611198b8a6dd7acf5f95266c28aacac7b5fd14f53b2b05807ea15d286059d89fb4ab78876bbc529b81bbe154269b493fc52e40d07fe9fd4355a9cfed7d9e4246df05a48cccf06e2959ee2ad98ff9aec13dc0e19fe891d7fa42e2ff11b49f5be69068fd3fc56e394c9f93582a7210a37b492674d33e8ecffc65c5669beb466a40d0b27e6e93e746ff77fa196b182a6f7b2f05b2c9fa450897ea67d9))
(br 172
(br 102
(pk 8 28 0x3ef2db7ed32ef0adaffe5816d84dbd93dcc6aadfb654ede86397d3fe80e39856249734f49740b1741d270aebe01cf6165f8ac47af998dffd0a04a89959ed21605f5e039b564a769d7017ab1b789cfaa398c88b2eb599a63039f50cbae94599406d985cd75e92de332b7b7fd4938de252166521738b32e1635ff7f428b3819ba7f8ac0c0f871f6d32597b23a9c96c499bd0c47c51acdb879bd29f6973fcce0c8e2ccfbaaf9fef581eac25df359f49b98ca5fd1934dac94ff3381ccd4738b130ff42aa9bf655301b195fa22b35b7cc13afd33b51b56bfa6731b281c61)
(pk 9 25 0x719cde7f92729982777ab5cb9374c1dfa4cb994e3b799bd7692b3ba04be8ab6cc1637b9274e656b8e9ccba072b2c393c7ff5629caad8ffce996c0719a21541c54c1122fd427fad4ba35ff569bcbe5ce5bda75729442f8a51066d077a6e067289b5a4731621636e91d0d96d5689a6b507784f50bb0cd3db6309177eeb362a034223d110ab7146efdf59cffa1fe7bea53664e66fd09fdea23ed3172d99feb298a38a0cad6f3d8be672b238fa665d554f873bf55ad37f423e7a6e35e69893c5137036f905088f9629b4e180d2d8f75621a20ce0af42eaa24d4e520fd7bd298b9307ee534f0e294b66f3ff74c56d98b37f533832b611fe9ca7d9ddfa4dda6239fedead9b46c17c60de09bf05c0ed504a8b74558ac6ad82f9b5a8bf0679cfedca752be49b6beead91ca7fe9a782947d38b69e1e74acfb7f5d493b7ca4bf0e60d7b7d6befa6feffeada564ff3285d4f32f59d3dd2294fe9905667c98a467d6d266228498d9fd070fe9bcac9bb7f8adb1af278ab5166511508ded7fd19d2266a72757efbbff274aae4fec33458d88aea30436912b12db275eed45994d64babf9a0bb20b))
(pk 9 37 0x36dbc126d3297a84939749708b8bbf42557a86d978fe09fb3ed4ba3fa46f5541a5de3df340e146466eef3ebbf44ded1778924ec3b51fae7553b2124935b6b442068443e7682046b73a4e9b4edff97b8d5b35cbd113aa12482bd6a467fb53a4127444366d0fd7caf852aa771909245a99a6959ac9d2774f7417248cf6a74d63bbf6a90ec35ba321bf79538b3c7bcb64a5569d5948ba842ccb65356aad39a389d6d2af9c9add239556705ef824cd8f98a5f87d490b6924d6cf52744a2127059d994bbd5aa2df7101c49ad979c70d38ce909249a54cd1d844c94cff15ec825c134456ae9db74daa736f19d2758d3ca3be437a470d950ec2f0e1963609ff7212da563031594fc9d4761f05b6ca6dd23bc8cbca887ca2d86115b6b6d541a4fdeb1af088ec938c7f1a6d6da0e15c516adddf5c8c79e643b0397eafb3f26bcb4a936da21aca908ac0ccff6ae5e7de03ce87b8ed5f2681b4a9c569d2bb27fe5806552b05cc87e11c6d90cd7c94cd0b1ac57eb2ef315273fcce37882ebd8c84a6db7ad55826c97edf9e3b0337ca68ffd))))))
(br 174
(br 127
(pk 9 25 0x64674f749bc94ca17568ac920f99c2c5c9e8e87c970cc93463a85a778ee82f5f7ac725c92bdc4f55b56af92e9cdcba8b8ee3ce345a2569c24ceabe0c9e9d80c7d75d29f152947ed12c30445de9457fd14b4a18fec99a53dfd06f055f1da7e0885d89a40793076cbb24fa4d29a1b7da4a89e95a21883c521f50f892c5124a87c87a7742b690e6f587c0c3b62a4a790de58aa23b24b0e938e16c17539bd5afbc315390e4393b7524d5838f2d702f8892549fe7af14f2116a2919d2758b9e55e38730aa1b6ffa488fae20ec408b88bfce79390f9181925bb3985f6626b9dba0626cfa19493b09f39b3da5226ea5c3bc501a4892cfab31422c0b626b89e46dd35c76f2d25f124d765b7d273386993eadb4fb3514f4e3ba4bc0b5243912737524e15920dc832ed0681ce61594892faf817a2cea4d866952c9aee392e25cd77b8165464f480fd4f2ca51460d624fc794b8a618aa793989fa41a5f6b)
(br 157
(pk 8 36 0xeb8ad2378285c22625ab25a2b2ca3a6bae549aaf50587e11d67c756c160efee906ab4190d2b00ecc76cda7a6bbfa0d1fc635d2e319059ecbcaf05d590ab5728f1587f6ce72a3ab68380e761fc318afebde7d7d98cdfb96c1f0b23cc53d8729e5a3032a597bc93a4416df46e77a9c2285b42edaf37c0e0d75712ef68acf57d3dc56592492e2a4d69a26962834561f6782def36a3e19b69c67b64b87fe471034ec8c1c65b62adf669aecf38a12988f687e7d5597c0b83abe8f35db6110fe74460d17dfe1a5059ec3b24af24ecda7af7abe4b8a8bee7629fecd729d5132cedee01cd2ccd854ec9794e6f5abefb48a7caf24e8eb3ccbd4074b8be2a864e614d2c5ef056c45ae6f792e0edba24e6d702c34ff6b)
(br 160
(pk 4 7 0x5f6e925ce6206dacb)
(br 112
(pk 7 21 0x11b11f9a58f4b5b752ce1729aaf51b74f9097b5c33abfc69e7ab18dbaab24e53713fdef55ea0e234e61435a337749e73d3d0b8d65367fce23424b9ee2b4469626d079d118be5d73bc84d2f997649ae4fd54baf3ceb88e59d3a1deab2beb4c10512b5a92894aac6779c39b4badd57cf70555a75873071e5e07f8c076b17cba22867ab01d4bde0ab99fe4aaac11f)
(pk 9 22 0x3367e4eb68ced1624d48a59e9e714b29cd9339e19ee6b12cec9c32161cfa7f76c2fa78fea7cc6e718c63f57cba9d6dea53a7714658b9089b3292c8297e9ee03af896549feda61f6e8987304c4a7fe81e2b6a44db2f93cc83262aa7fa44341fc378b4e0fcc5ca17ffa27b781a499bb9313cc7180d2f94c3c520fd8e08174ee2f51b74e4f269745f3affb48b69970b836a22dfd43d8f0e6706c4a37e331508d7a7cbaea6324c6ee2a799cc7b4c57b8d70d9a332c5683ce9503fd25d55b173d299e2e52329f6335b89f442cc529e55b781c0adac95553981f2dabed2df05538959cb108842e732e85c9405ce75f29c17fa19d28c076fb89ac779f6a61982f3eacafea63139fda9d5f1f796d5f158fd8262868bb3e3ef2defa3374b9868be6b92e78569f12ded89325d8f97035ba4252c6225799e6da53fa85308319ecca486ac09d1aad4e4adb62abede670db4a33398cd13e292e257b85c7b888355f0af1865acde630771a203951f)))))
(br 178
(br 110
(br 127
(br 210
(pk 7 23 0x136495fb9c9775e5c29f5cbee2aa44fc74559edf87f2c9bcc4f20e578274c07a2556b048241e194e07462799c33990dd117951231af526531556d873678c8683e64f150da64a06abc548c2492cc17d4f0c67a607da66c46d6415261e948cfcde7c41d311afc4744fd83f44074af73f5)
(pk 9 23 0x4662e749ddb69999541ca2b4aecc455076f8a297ed6d31edbbf62fe77a9a4c462e7704b0b67ae3a6eef94524e53eced22f89769c370b05724ed14e624ea53bcee97ef5b4883f6154fd19befb16629e8d7826dd58d65ffb84f52d32fd7655927e9616e730b38cfee72f55f63374dda77332b7ed3ce3319296e80ec43495938b5db0e3b04d587c6c2252c132b0eab03c9d18433b4bb531da77649167275d48a36c2545c2d847f7d455bf8b62908a64341179377995b63b0ec7c94dfb38a23e6ce33a3089ebc3d39e4f2a27bd1494dea761f9cd96ce755129e741a4561cdb6ce0d03ffe06f3b4aef7c60ee997f3bec925f9a6761dbca8d5fdc0d4e9a6254e465f7d08acdc3bc309ca195501d3a1a0db294eb0859c3376716696f08816c7ddbd7e2eea925a28c94cac99b88a9b8bf12dc5b08a9d763ff70b6f5a93ffd245b15928c7411d30be03c369856457ee53844c433b30d3a875ee63115e338ef0e2c3d576d3ad9b69d791c8a9e5edd4495f997e9b7f9c66fbeeac989372fd82ad9be226f32ece2bd3e9d2e7746737f4cbf1d8be4e8917e2feefaf2e06dadb57611292fd8e3d))
(pk 8 29 0x13c1c6407756fa9750364415eb669ef3effc5224649f46fb3cafcf3b601fd6e59e2bb20c57e7276c608a44a674d20da24333928527ff9acd72d327bed8ac133528497e0a073c8692d8cc66ec534e3cb4c0efadf8c2254fb78e407a26995374de57d2b1a88deaf09ea4cef597e6c837f64b67dd5073ece47ac1e9c3951f21ec48274d9ef27b93d8a16719d8e7ccd03aed8c24546b9f25b33d4db75069d8f88f68661a651e8cd791976cfb4623dd7af192e912eb15b26911430fba156caf7566a491254325cdf7333dbaf7bab4db6756f320f4a9246ba2698aafc6f3d85087482b74672ecf80a722a7611b4b58dff63b4f92ebb11babdc9f522bb46f3d73edd12c7))
(br 102
(pk 8 19 0x7b3fe234f8381d7d1a4749e9cd589b8d89fa1a06e1cc18f2e60d9f0184a07eb79ab06d514c72078cdd0a83ead2761ff019db1c06dfa7a2fb859b7961c1a20d693755b48a73f9ba9cf2534fef94446af55b7473f62991b562b17308abf8a27a9489ae7c4899dd13c439add667ad28364f64d8ade0d99a94613d64f7f98adb3b0dfa7e799ba323f7442c73767c3354affac1a3bc667)
(br 94
(pk 7 23 0x5390a7c9fc686698fd1e670194d1093147f310f5ef5e8a8e43469b3da45522243fa5157a61a394798beec61fce954c98f5e989d5487e31469c8fe6382928a8c99afc32722ae16666ef40b8a9d63137d21969d92098d4b342b5eee84b9cb1c56afd297a5f830c9eb0a06ff2addfae2cdd3ef5479d81f99a84924d7d9f5562fb0ed28d032af4d4a3d9e390ded)
(br 86
(pk 9 24 0x37da29274e6ab27fc91b7e318dfd97a0f5ad5664ce652df9be94dfcd5397a3f18b1cdedd34d099c06df5e8465f69d7cdec625525eb161f9f7ef27c1f3a03796fcedb2198d2fd1d17c857a064b9784933b136a7e7412ab27ea732173924bf06eff81a2bc60ad1ac45f46231bc6c3f03c249243da836230da450c309499f6433b1b1c2af4a1bd835ba525f9da6e0f426e0d0676545201d34f1dbe48b58c519497f92e5cde431e1db3c3bd2f2fb2fc84e4bd6793a31325203da6f8d6c8a63c7642649c97f449d3453d92e8d7669c8ae44bd12fd791fe5232666f48a3a3169e7b84b482cf83f510729c6415daa883c5ca32f8a433a097eb7e4b8beb951c65ea7464bf233317c8d332b2a1099dd7b6c25f6dd79638d9a2d27219a3034ebca891a46cb69f03d246a7d48d312548673b44fd562798904bdc61a03e2a7469952fb6c5f9c9d8659d5101db63f63192131ed29238f7d)
(pk 9 24 0x34c4ed032fdba6b068caf235e98281c3f1ff65e5f924494f1bc49e54e1ac48f13c321b5b5627fd6330fdb7b47af64fe6dd176a369ff62510a0fc674a5157de41c19e7c0ed3478fe6397fdba451e4f7eb3d613979a62cb74bf56cd639ea65e757955a3f6f38724b91b77ecff1611fc5f7adf76da44d91f99792556dfe701c34d2722362afcf5b9d2894ea727b9ff1ce3f8f2aeb6251ff1fd489b91fd9ff3a3d661eade55f8d75e3fe8f6d37829740d9f3fcab396ea74ecdd30f0cf60ff4c63a3ade19f49d41ccff25f8348da25123393343fd907e3aa7c854569a3790ce9e21ebcc39ec49a668be7481ee9a23b0e4ebced7e6290cacff0382bde2f848ab26db631ff5137d4f1a1afa3ec6aeda715f7669edef47b4c9bb2522ad9fe6db7b18131b54fbed150fa1fbeec9ad47b35b633a458c9b9bda6aa8c7fb2fdf9d1b)))))
(pk 7 19 0x19a7de3ea85441f0ab99a7b433e49458b64468b66fffd9945463b3bcbe8dd6b6d1108f6893ecfe0883fba626520bcff4514b98f9bdb24f32faadd3b32f7db2cfbb909692bc85e5a6bf3fa0a053b490a9db2f5f9999be96f8bfd334ed092995ec65146698f945f4677d86cff4e2d1a179c1))))))
(br 127
(br 155
(br 119
(pk 6 16 0x1f6c1af87a066657d936f1ebaa7315b8a789f76d9b705df49157c44b7030bb8d38ffd0ebf308b7aaf9c788a2e793f78978ae25e9feb65b0b9d78b7fc450899)
(pk 9 31 0x1448d73eb2be14df7d4eaaf85c8354038defd7627991366dce66d8337eae3e038f46d8dbe86588361956ea858362783eaa8fffd5b488380e64cddbc4f1649157d5c27c39f3160b301c930c82cc679b5c8ac979880ede26d9abb517dda2cae2bdb6cd136aa57af83e910f4b0b676698e4c0bd912e6664cdc1f59a6df755681a9c6f514a6aac93a9d46ca606e9982452567347cf5b05880ef5859220b19294581ed81aae60ee952440baaaf8973248abb2605b78ae8237e981b07dfc4510abeea9cbc795cd3ba6e85f101d2f23cc74d1fd48de2b616c98396a7b4f94d92c147803fd82c0f88ad543ce2a768be750384d7566557957018f6b4db0de6c079cc55cd4f8fe7d57d48e2c523dda298fa976fb688c1c13b7fd4b7689b648abbde653b904645f114a4db39a7e3c02db76c4dbc92ee2cadc8b04ae9fdf90db45f6b95432df8ffeb66cb557caec93d69786d826b816a4c12bc7a7db8fa0fefc829cc3d31247a81c07d227b5ccfda0d3aa966cb714f519abd13243ea73d9040e52af9342e1decd9f544a80dc8dbb2f7ac1a652bbde48a794b74c592b9150ba7e19c286624dd5e3105ead922a7d07f3))
(br 115
(pk 9 24 0xea66a2495514be922093ff666697723be1eb4e08eb834e25228debbd3246b4e70713f49237d387a2298a8bc8def6ad01f2f11fbcc1cd1bd831efa34f05494feb85fb7805b7b553d67585d88f7eb94529d67c1757d9366bee0e218bfbc176390dbf462a861af9d5e5a69ddc57ddc94db22ab3b4c96defdf15c9548595b34d383e20bf37e8fa8bea2f26fe93acf817a6f5c0b53c47f4d15c5f4befb9b3db1995864bcf7a58cf26165a2c9395e05936608d82f76cd2b5fe11b6c674588f6167f988bad136ea6dffe7df26176f01cf47fef7b3669bd764bd1feb8b57399ab51e57ae6cd0dc89a5454a38de7dc8ed2bb15ea6dd1136f2304ded226f7fcaa369859412d2db22954fbb7839a457e8a332d3886dfeb826ea8afc3694afbab88c3fb368b538cb44adf216465ace26c53b288a3679aa2d7fdc2c25e3fd7cfa677b7c964938d7a1b34544b82bb0de135f15aee9c4bd1de53d03bb9b60fe36eb551f22488533fd52aa9c1cf33e47536e08bb6cf7394eca177bca70632fae6b96f225f922a4df137eb546f5390eaabc6f25d311d4e9623bc97c873e25693dec4b7aa6fab1bc534aaab72fc67eba5cf5cca6f2513f3)
(br 146
(pk 4 8 0x77dc85d1cca238d923820b888943417ab)
(br 110
(pk 9 29 0x9b98e6c8d3e03d13ae4946933eee4a33d559493ddd3ec96d3ef26de9273a3ce4e66986af0443654a7759241a4d679457ae7aeabdb692bc27a5e70de57bf156679b905c0d1b277b26e5ccaad9eeaf98ae75475dbace6fcdb4a4d83e6447ef00df39793d5afb474fad148d562ba619beb0c55490caf8681a8e57e9cde2be0e471f1b60fa486075af29a3c427d293f8b3d8769bec9a1b2bdba4b55b2c9f525f188cc437b4a2bd4a4bf4b568a9f337753d0c87cb54fbd770e78bed2243db319a640d7ae1f4aa725c922be496ce95ef196f34e8a578de12d3447bd5735a54548cfc83d3dbaa3f11bc8e3623a68c77c173fab9d460cfa52b91c56a25fb3dbf5672e62b2fdbf4f793a838fe23b79548e12a3f60912839487da2b3da5e5f4f78d8124bef04d3bcb4587c2b1b5670e6116fc7ff5ddc4f3b87da6f2cd290383ecd44360db7b1cf5c79f5d3ecd36c1cad5458f7378ad0fab3037de36cd9f5c7ccfd2cb61b08834481bd34609773d7336be26d4e1e8fe69f2116ed13aabf549f790380e364f8912ee99e8e0daba79b2076e96adfa45a7cde71773df92112459fd54c8ad8923a9b7)
(pk 9 34 0x5380ed2eecbdc768b7ad8271cd471360fd506d2c4a9e0dfd8629449a41895fe0d81c96dc1bed44bf375f0ab32908fc47123d1c0ebbafbb8eef765b6797e172be3625ed48a0919a07259bf5da93faf84b0e1b774f59e4ff780e129bcc55bc436bb776e844cb87ba62387d12a3aecd7af94b3c36b7516fc9f97e9e8de0eee4b223ce667e44bcb71bcc78b9ddc961b66d9e17dc7c9e57e2566dd570c8af8d16bf9a076597df12388e96967690ac6d9eee0fadc18e4cfa88e460d088220d5437ead4c48e3151475eb6fb7ed34f9c55d289f23d7cd770add45bf3e81cbff25564cfb9e18a386cbf27e1f18f95bbdc128f9f576df9ffc5ef0bb9d9e470638b3f67a71312dc6da6dfa7acfc3bb80731e225b77bd3e448f19253acae0bb2cd71ee8cdfaf16aba24f2fc4706120df5cf6044eb67b7de51deb93f479226436aa9a1f58271a322127b638cb68e72877aac9a62d875578b43d5a9165e63b4c2261d720c1a65db)))))
(br 119
(br 115
(pk 8 20 0x1ffbaaab2cc9a5edf488485d9e71cd21fcc0421ae7962f91bff679262bf0d9a49c659e9f6089049d7c563782db9346bd9af9aedee2fd11ddc13ffaec452fe463ca75dc3752ef2632661de5783081470947e320a976983fcd0b84aabac475bbe61795c14181b3f82f75b040f19220dd575337bc2e9f47928473e140ac6ad3d93592fb2599a7c841b172fc0fe63ff2b1f61edec7)
(pk 9 29 0xb58650b6af91c221f8d7a59f192e127b95dc464f5c7bc607c38a203a864b2b88aee7b67a59ce53de3cc12b43fa8fae3bc78c8655fc3db9ec25c783b161bf5f1fc8ee761d39bec0cae579ae7d7167bb97c03eb2a8a68ec17aed92df341a06c9b31993d5f25d87095cc64ee2f92dd6479d7ba72e1b0cbac5e111bdfaf905221fb0e6689648c8673c842999f5d93397c647b5c4b0d11c19ebbd95f7b85c0d66dd7afe60be642436cf12ece7c6667a7c8f864117c308fe27fac6f2b13c1edc0aedc36cc930c888871ff33e61b5711eaa4a4d2bc92ab2371dbf60bad7ce50afe7ba75fb3e91e2f1c4ae89bb8c660cce12fcc75817ae17afc7594c3f26b363a86509059b2495edf95f191974b5e4d25e010aafb5caacb4b9942bf525f242597cd0f12f9249234f88c1c08d7aaffeb46090e30d3af6a23b8e2f2ad7e67bd7862397ce4378869ef9fad8c82b96e99d44fb652593e75f9bbbd70fe1433914f71c97ec7))
(br 117
(br 115
(pk 9 23 0x127c71791bde75b4dd42ee709c5ce45be22a9d98d1448bb7eb9511d63dd8f93de15b6236f9fc2cde3327e9dc73ad8d1e4dce50b89c6f48fd95aa7c427cde37f55a8716dff653e217bb8637338b331c0753e9849a791bbb198c7a9a7878787f292ba885df68f3ace70b3ff51235d94cae058bb6c87c795ecd1d87181828ae4ef3ac4d95e6566b6c2f02cc7747b25933dc0bb3479be1a440b4633c6363185cc9db15666b90d934bc9ead79e55e63b914db68442ae6db192c82eacf2b96bcaf4377219aff9b095e156a8e1d662163f816240c0b6f18a9a6137c169a31cb43cc718ff6c59ff9bca7238670fc81745b6bca76c5721eda98a2af16cffc67b68eb94f342b8cfff61c161aed2e36e899aaf9336cdbbb8f2191f87331bdbf12f454cdb29a3cbf4de9def72445267b626ca9b62b22d8b82ecc39897778c7b94dd67cd32b3ab8f6567571eeb4d31e92e66b8b79cf15f853d244af56759f37ca8f69f05164ea8cdfa2249113666bb17db81b476fa44cd732986f25470517e046f0679c623a12bc6f9f6ceb9b111e9c456984812c70d8c7e3a441bdf11e9cdfdcd3e7bebf3)
(br 110
(pk 9 28 0x8f8d39a195cbac387c149e790db88342eebdf68e2395e930c7166b0edf2590d6ab919c534116d82b3cf6238fb1179b196d8e988e5462df3d9d62b05d3c0a36184f70fb8845a78c8628bc417460ac39f59e5795c474f534a4c2ecb89369aae8b310c28b96ce749630f91a39c5f6c79a3df2c0fa39348c515d7459a5c4327f3b36c9b8572774e639159f19a7ceb7138b125b6d28f7bf0aecd444866c5f74fec80a9e996c3dfced88396234753e6893d799b453e33c8d44d786b35c99a9f4a289af66a905d8d22c98ad4e1105fc86ceea225bfb702bd5c9a9f27c37e41bd309df29c5ca45186d3316ef27f0ecd1d27ee625d924ae433436ffc88f453e7b93c2ec3b67891825dcfe2787c2e7719d15c972a472c7024dd6fb28a2a91090fb6d9afce2476f)
(br 105
(pk 8 27 0x12bfdc02a48c3e1c8512e2d8347f37ebc58969e9e849f34fc759496e2f6d8493f1ff344b67834c703a200a58bfe1f7db4cae124f1711d45b6d30051d5c1705f4c4981aef34cf51136f611f28b45a7e65b0b9fc621a1af1fcc41a06140fd11788ea452a2178379c621b63956c38ab2dcff36603f4420d10266a7e4f29336dd98c4a49a76123f52bc231b3f8ccad726f25e22e1b5d8737fe5da7e35e3fa1e4f2bc57b1397638cd2df35c8ae72c98c63c96def0288885499a566f7b84fc9694110a1214f3fcc9e1b0fbb8a6665bd10bca266b30601d7719f2ee2638f60bf1136d9c308736ffa4591def68b259dcf756dcb8440426f3c7c21b966fcc3f8699)
(pk 8 30 0x23cc996d9835b68e6398b61c11f9d28fac7709370bdd572cf5d830d863b35f977f330f9247a899e8e96479c805b15f3427edb66a7f98ac9453f3a939f888e2ed939d88cb32d89d65347316d90fc7a7c23c78cb788f9336df7bf19e43f3060aecdf64fc966b5b5ed97129bcae53e333252176fcdec9db9727502a3d990a7ab94705f3466cde2710ba08ae4b6221c982fc390c963e2ba5c4bdbc31e2bf191cd11ce8edb4748b34d7699d6cb4fa3a579248dd545931e7d36d499eaed90b8a5f727b3cae8fb73e7870839e3e0ff125c710fa5e1cdf70b97e52b94f482d16a265dc09f33789))))
(br 122
(pk 9 26 0x37a3ccf0ab78d81eb11fccc532fc4b4e089fa7ddf87748893260ecd69bc858eed257cf81f127d480729eb5473f5822fd2e07299ae1391b2e88d21729f53aefe1e12e8c1612657d9dca4a6c9288ba7d540eeb1bc12f68f05036694aa8a68b1b374f94d9f99776a87a48d33e95eaa3b9f749ca2f9d4489361f882c96a2330951758d2fac60e0cef3ee0ba9281f882d18267d0f7def8af6fce344cb98c1dd475b7fec967175e60c7b7ea265ca68c533e9a2ef4b892909ee34839bf7e37cd59361136869133197136fb4632faabb1163cbb0669f237a45764aaa6c226c5cca55521289c87e4527736fce31bc88b3198d4e447737a5c6fa581b26fbbd60e2b4446533e0dea7b6d144daeccb9487fc691608efe5be059f136e189d616bb7d94c1b236f2ab9412759f5f747aed96aa4b29bd84663c4ebc605a14f9480d91ad78b9732e529f394cbd49b5a511478ed30b8cda20ac64532f3fb706fecdb6f289fca2fb8792c69ea84c792c3822e9ba86cde87b18f6dd44848266984a38c14d84a3d7bec3660efcc1d20587b0ec9df09b526c4b728914369a099f1dda63ce1578f77321f5a07f3)
(br 186
(pk 5 21 0x18d615cdbfedf09d8c659fa4688825f31bb8aefa5675695bb555261b71df7eead37cc2f)
(br 152
(pk 8 24 0x318755b64a2287ea72af91ed7e55d2bb71c66db7bc1791c1326d2140b329f5ef02c0b7fc45136c90db4b4fee18a5c3be89d7eccbda6a2a605f6cd32ae38389fc925568058c79a42beaf26249904e7e9272d7bd6334b0c0de9336795e60e4ed95f7515a2db4b5c78ba29e975dc57e1a5c0b21ad5c59e542e05039082ecc3bc05b72275e3bd6b497d1c12d36ff9dc4f5c51dbf45ce51530a9bfa66b9de7d48fbd11dc6c5e082c74b0eed44735c14fbd5ef305976cecfd5a7b3ae498253a671c5e23e79c52457b4bb9a79d54978c1f89b4781d8def1e2eb4fac93da3d3ecc03ad84539e9d539dc82bcb4fa101137888f9e60d527d745d39d7862441510b39bbd92ebd3e1794dda82d545427499ec591ecf2fb0e68a7d038bead29e9a3)
(br 118
(pk 0 0 0x0)
(br 112
(br 146
(pk 7 30 0x8ee762866bb7e421389b1599a44bf6f9280831e7cb19cae02db3f5c97ee1c9056ce238f16658c05888efa1382c38420a3623b1cf1dccaf265d9faadbcaf9979855437b7eb426f0424847dd253b704732bde36c4d748b2495c2cf0567ed9d6e4518f27b50c7bf6ec3b3ca662cb7cbdec2cdd921deb980e9371143f3156e987dc17b0ac2447919f)
(pk 9 23 0x1be562a24caee732b376def250536c148ee69f1d4933b90cbe8dc42fae8c74887d72469cbebccb32a8a21e97c89aaf397cfdb3af248085049e5b6e88ccf74b85ddb35c64a2887975f34a52bd5ccbc7d6967ecb773d954704e6fa19d7e58aa7acf04df502a277787bce3ba34776ad33da9aa9cec106fff6794d3e65123bb2d3ed328b7303a18b4ca6fa8797d9b8bf5ec43f6def3dd188d34c162c57ffc2289255517ecd8718b032237d9bb3f489a8caf609b08cd9f0f2778eeeafb9d53445ffc8b60705cbc6fd9d30bb536c4d6291567050fd92cbd309b782c380e9ca879ae3669d306c4e311f3c96e5dbfb6cdd30bff19e588d34d736111ce26517e1b0f5f00a6e9163698f7b2ca6ea8e1d84e52fd014717ead7ab3b125932f65f5e4ef055968e074c5b0e985dcbf556cf5a197aa6601dbebe2aa3879b6451186145b01e3853ea8e0de5e56a69a530b2eecd30501489bf04db6935dbe9f6317c27c8db7612bb88a80b7d9a9846d83b8b36a88b7fff536c37bb0e5ebf47d120fd37e900816aa5c57dbf04ea7d2535d9eebda5222b668091b7de4cbf051c1dee13166997d55a48d875377049d7c2715f4ab5ec1136cd65b7))
(pk 8 25 0x3bc8a9cbaea16c3b3db653a986df625e49f57c7bfbaa3beff893e922af14d1d44bea1e21ba8b807770cf54ad6fe990faa310ebfa4ad02fb8cd12f7a92b5a656dcea521b397afdd8c42c90b8eebdf36929ab593ce679ff87aebfe3257a4484a79db665954714cfb81c85a4cd1c245ae998d10d3d4559e985451cfbaa60b78e2840ef6d9cad52197dfb3c84a6a36e3ef05eb3ffe265c481b17713103a5b9bf0e37ba85d9e3)))))))))))))),
(br 140
(br 146
(br 102
(br 151
(pk 7 18 0x4b6f9fd5dcaf0d50b2ceb9b1ef1a0b339885e6ab10b6d0ee47bb3df7296d898eea28851d0994a18fff9026ab35adcf3165d51a52352d7bee0e01eca9dd47b994694a1bfc47a1366fe044bb3)
(br 160
(pk 7 15 0x15a26cf46998294cf63935c0cf301634ae350084f5911a14ba63b3d2b2c4aa45733867ddabb32a3cbe9ae1393768a64cf55acf3651e16ac43a7fdfccd54deebca282aae7c05c9c393cf24cccbb2f26e164ffc4d56af)
(br 187
(pk 9 26 0x1ab6bd5c9fb75590a9d5c25e2cc87fe98109dfa679b6c4e19c5e7095efe0ca1066295dae2dd5cd3429f6382f0a32edd92f163cdae068e84f028e9f156b1ac33ffe8b19fab85d66d5f4d97baffb6db5e6b81bc5b7e12c5438ffcafa66f4f85e01c91fed73909778b12e593590e9672b8b5e9e026457cd1537aec4f7fb6c1726091ee842c9b68eab1ec19922f09703e2c8fcd19c414a1abfd8a6bf904133b373590b34d7324d75721c6294f17a2c4204c80297a9dfe1393f056ddc8f731c7257092adb837d5da9ae178ab26b98615c84157f55108ef47327ed4c9f3f7f45d7defb4c350603d9174ab7e7b0bc6bab32fa84eb2cc6a6249d3d6580dac2bcac92c87e9c2dd59bfa6139b5e268eba9b5ed71ffe2ccd3356e3643828d5b69e01a3ae6199276ba70e879b5aab84f3bf3e0523e2894ae241336fadfc1cc7d575591d0c0dbe664fca9be5727fa8aaaf590a6feb27033cdf6dbc93eb7ecdb2dd5e2c78bdf9f5b8ab2cb4cd72ab26daf1535db6bfab9bccf1a37cc92f29addc29f09c1412d63543474de179fedb1577)
(br 205
(pk 8 22 0x2bde47bd1f3482c625d5c53a299bc223bb847cd3beb23b974d73db7ef2869fb735902699e672557919b8c97532b94565d58d677d6e6715e69a1d1cb0ed365adc7e87320975ae3feed4cbab1752e35d5cc91e27056d81d09d78f3429cca64bbff4f4ba077d94a506ca7328d7f96e5229d64062f47b845d6f81c05bf4740dd4ae4f254b9acb84af1a23a959b7b3a9c96ec94e6dfa3a06d90146b861d0e40f0d2f)
(pk 9 28 0x66e4ba1469c5b2ca3a5791c24f30c86ae2b91dae4a55e98427989b4d0d9b9af9b11c26436e6b2277b582b3f55559fe33b459ae8f1cb2610f4532d95f9b574f4ab7966095140a7d2aafe6b93c4fac9e4d9cde4c678d04e4ef35c5e3598e427f82998389ec3f7842e11ca7787311eadef325584a7caf3321a3a7ac6313379d6466572ff90df71cc9f3909df9b3279358af5153e1cc72959659192bffe4689fe6bcb5c27e36b266850e6b2956a2b887359b75a9ee4aee061ad5d3e1cc15e2d1d12f49c57416fc452355e29f2e10fe453cd0127de51d3c9ff3fcaf2bb36ce191a7df93fc061d13f0eb1c867209e7e3cd870b393772e4b995a67d6f94dec1335dbf66b4cfa5303e1091ac904ba35297bdf6ae8f875fd3d31cf6ebd5aed5c2df8af0dfd21dcfda69fb706d3eb77718ce5968d23997ac8cd5d9f9e64f57792d58dfab0c8978d474785e528e80efe67c9)))))
(br 118
(pk 7 30 0xb757fcaafe5ab2e75ddfafb316d967ec932b0e07fd26b2729aacd65221eb36cdcae0981ff472847b7f4a2baf73aab855e15eaef442fa8f3273504cec2b9d849277daacc7051cb9e3a1ac8493bec05b1cb64c7bb328495ecb2e72b86111593b250c8626f302acbf67b37bb29e1064d489295fda9ecae6ef526cfd9239433cc14241d747b9cefbe559f)
(br 78
(pk 9 34 0x10caf218939abec7f37b2dfd6daf5b5e62dbf0cdfaa5763da8e008983c6dc35d98be8ed566b2238a66a378981e0acf66c56193d76addb86a0543c68aee131cc576feb7ce52c24fd9b6782b6cff7b805d673c779c2556b2e186cfc3d1db0e57aac479f3597d6d849c3a239583f77c35422a03d3caa6f2395cff053146aec026a63bfab09ee36011d8a9fe427baad1a7203cca4ac6fe90e450d46fda650d634c556bb31dbfa66f82b9d6ecb6bd6cecb1598e7b8fed33ccc472bb25635590cd5ac4f46ec8ae6d2799e24efb2b665352bed36a1ca4f9d768e391576ef9d48a1dfdcc4d66394e62fb0799fbec30563256cb31dde8d6372b2f333155279dde6a6384a1d1503dc2f61558048e4f31c0f4895e3bc4f5ef3887b5e6394ec4d014dc5d04cde3570b3f72a74dbd477f653877b58cf5847bd3be956079bcaf33d90601c87b5b67b839ecd380faafb36c24874892908fe2dfaec9f7939e68e95e3b6f31c0383d880f7f8fad61daacd4b7feafc35a38cecd77)
(br 122
(pk 6 18 0x4f3cd0a18c4aa7c4ccafb09d4b2b3bb356d12f56b242c935c1465b36e21d52d30d9281914655ef1c4f7ddcc62355f8c5ddfd)
(br 98
(pk 8 28 0x21036ee573d8d5b46f52c3dbb671979f06f9dbe628e95e2a27cae4115b725cb50d93d9edf52666cabb56c0e19a7f68132f591fdf620b7b5aca35779e6f1a905b5bb9d48caa4ca55e184f57770ef9e5673b3cae62c778cf7725336d0a67a1473366de70621a3aec456ce7b6c9994bcc82daddcb8ac93bab6b3f3160a3953b84ee2979b7db27bab176b98584cfa9c3f64bb3c140456329f61c861db7078ec332b95b336faf4f72bb6cd64d661a7d49b6ccfcb26dc78cd1f1aca033f8830e8820e5876b1828ae8d4f3595398991a99ed65dc5bed528e39c916e078c9498b31eac9474af3cc0c76bf)
(br 74
(pk 7 27 0xd792c56dafe321de4357214732447a78d2ff4988d358d73c84afb932c0dbc659ae3c9a8d698fe5303e7218af1b0e807841b3912afc53859032c28fab07b133d1bfd11dfd2bb8472865f9981ef3193be867593367ed326a1ab40cd66f43a7beac610c3ae755a3c45b73aa96d)
(pk 9 32 0x5e884cb6ee65613333f8e8e6a2f7c860f2997e1dc6eacdfd313e9d275c455682b1b1a81f0e91e478fdeef10a6e2c2e7a4c65b4c0e8f430788a2fde60dc3a91250ce5b1aab4e5b9884aedf70b9cbf3343a07aad4e0c4791d0e8dece0cb6d9cce3d0dac6adb21ccf570d42a388e8f8d33c47d655b0ce5b7e438e94c2ce4d2ba379c07c23906a8f0e8ab027703078674eaf3ccbfc92acedb2c453a1fb2901e64e959578bf35932842bc1de997565381e3f53e67e874c5997526864dda64d3db9db6587a97679cb6f0578741e2999256da3c9acb3cdcfbe0183f8e46996bf0a82dfcaec6d65b635238c901eb0e58ed0dce5794ccf4732cd457db1f7db53dcc1879854886d7a4a076d914325fc7803fff5364aa4d4d921fa29dd8d780eb0935b61fc66b656d99e6e723d1cde058804668167b12b9eec64a679aafe5d9d9be8f3a7943a576b2df3303c064b4ff6da2643acf331929c086a6f1552098ac9a2a9d7e10b7f1cbb7773aaedc73a967818e4848d5f8eaee62361b09598b3c651d2bc0d7f5cd376305057640b24798efce028edbfd)))))))
(br 122
(br 162
(pk 8 26 0x3695d72840a650de416522182d548c5d9301fdc863e4b93ccbcba46aa1ebed495b327ff8a64dfe0e09819d867b36d0d9187ab90595d0a194b24d442521f9f3240f828ab34fa183c55cf3553665d7215d0c55999bb2e165f723da13e7cc8da9ffb383ed9cbd133b09bb4a4cdf24b8ec3e452aff4ebca975d4138bae487370d919c5ab60b94ff592150782849fdc7933861b054f04e871497fffc7c86bd7f82c97628c83db8fa232dc18387a23292a414fbca3a4321ffe47d4ea474d88f3c03cf433eb110ab89)
(br 160
(pk 6 26 0x1e2609a4827c766e6bae603c5e0a1eab64d64e01d2951ae13a20399c7f6d02f62cc0703e1e2782ab83ef3060b01fda7caf)
(br 166
(pk 9 30 0x7daffceefb93ccad9d736cb593ab582f3e178bfb6d9a133fd30a7e4407de897672e6b6d939548cc0f420303b670283eab141780f66bd4fe309e43db7dc2454ae7f9ca33a93349e248b990496b062af71273c14bf01c6721678c92e1257488280fc20f2e4672bbcd362481e91126ec5e5cb3e7c538c07b846ccd3d85fac864a39ef2cfc9de5db581d0cd659e86f79ff03292485e7fb333441cf67e24cd765b7e339f090514839c33d19c30c8bc923d90eb2795f8a62494d9f81e22b2cae1381c5e03d9d11989ba93bb4c5d4ba7dac9b52a2779257a178cbb299bbf51be8f976072ef342c0353249ee62f6850e6adb15ffb2c24ff02a56db674890eb9bcafe368b9dc821946ea3febb3fc1d8c72a90f82db3fd02f665f9dd453e07395a65ab65875fcc5b14fe85058c91af4fe199292f6d79eeec1ea4aa97fda535c85d2277316c935)
(pk 9 30 0x7b9a62985ef2576b23e84a2fbf67b05ec4ba8652ace754665a48a8855e513f90f1097ed651d5fc2486af03c5ed90bd48b18bfff0b23264e7fe6576172bc1c49ad99626331966c1d748ab5daa3ac92bc7a570ac311eb2c4515722f5fb859a5763553eb590bb2703db42446854c35a481cc55fb2c251df202f235fb24578b381ed659ec4135726e7d3fdec42d6492bb3293cd612d9d578e5d8ccd466e6335cd486fafd1bb8320712e2657626b0b88e1e64bcd542771c3d5cde6886b87aa9880e0f678c9eca5b3d477231a8845ff61a9883d997a894af9265b3aecbf1ab58f62414bbf20907884eb0d9e462ff9ffe33fcbf662379798f6a41ff7b474673bbc95e429167f8c4c94a4896cbd228a46bcd25e253219421cc677dfff3ff078b09ad88d6cc07afc66ff0b20e3cd725cabc1157abf5fc64b967b3724846bc60a03bcc6731b34619c265462249907b59324322679d11255c5e3e0c13019259319295cb241db3ae61f07c4959c1436c5b20b2fffa1981d0e939f))))
(br 118
(br 174
(br 136
(pk 9 26 0x2447b9cfacb2c9e9d1543625201679ddf73ddce464392ed8654d8501c661af729b0a95360a32394a7af368a5ca6c2026dbb03b3c65b54ede84e996330804c4c59ee984649414a4db678c655d8b56207633370a03728b2050b2985ac8d8167e39b6ec0e03a32a6f677b6f9285971cee4f3169114ad59e035b9ecc596a773cf189a8dce1b177be7f3b08a6f6b2a61138cabd0cf3d450c09ddc76dc78cae38023377ac96ac921c14bb72b7fc66e8718b95bfedb66de8c5980e5deb2184a636c63d9998c7843b2b35cbb7fc9de1858d1e531643303b198465526d90ecd138f8e3b2802862cebb132e9ae5d762ec4ea45225facb3c0e57a88f85b8fd48934a6db2933655d9e6e7061b38fb4bbbdbf80c4394b29d855b219fc8ca6a232d9dce1b4c2de03999b50b17f37af4c59187ae719c78de67b416ca21d1e0b1646f47d26f610d5956d448f62074c30f1344b383df016c30b673ba886dc75fc8c14161f6b2e7fb)
(pk 9 25 0x19e6532c42ba572983f9e1cd7adbb9394274379738650e87867e6ed7b9e356ecabb7dc9e321f2dd9e92798875ed12f44b21fabd421f7d8a694183e350f417308ec36478cf384ba1aa436784d30aab8e1f3cd458c64b50db6ab8aa420cfa49d499bbcf679adcb54c21b73b695eac4903c900d7f24e464a23490f5ce2be4e79931a86c4a4d5655836d43df6646bb81f7b12a1edb66d59744a059b1ae84c9665ba32dccc06890e43c16fe96ff75fd7a7286a0b5eb6d30afefea1cb76d4cd5d31334d1180992a9cbed8ecc4cd6d402875e86ade421884e3e43fee439bcba943b012367b304e88c431bfd6cc830ad83aa3f92f21c96d7f43c3080cd522661b55a615e82f6850f3738bb3d430fb7d99ee1db6ac95cbfaa45e8538ea50f37c7c2ca6101d15d8a5756e0549cc41db2419746354b518aaf382707ea96ae75231c551490ec9592da8b90ab7ab018bb52060a548766918d43d831cc36e71b55d397099eca4e524c66cde3a2d90d7f2ed4adc14877ffb61b5aaab2525d0f01bd21e46b70b2f661da62b9db508a2ee4b24119cf6ad6594e6fb36a52da5ddcaa9907))
(br 166
(pk 9 36 0xbf9b2657b1d924d94dde5499ca53551f40f26e8576a21e884ba9ecbecbfab91fd7f1a974fa7ff73433ff7b2aa34910a9972ca62deb36c3832e76559b67eb9299fd46bd0ab28d4bf1f07db2c58f642ae1adbd3a57a207c4e1d70ffee4f6f2911f65e1e97fbb6d152b8ed9f94d457a45096ec4379156793d8cae3b1aa48f8fea2bd1642a1f26e439757f07d4c1427513d92587378fe0f025bcbb7febf6799761c7632bff0783ae1678e0c5207bfa8d3da3caebd32b0ead513ed6c24b2ffbf63d9245d4dd5a3ff38651eb365d56c6be1c766ef01b0f9fbbf406c59b6932768baf65e65a99182df6e78783b03d2b7a4929b9c1419c28c166ef155193df66b5e9b5332ed698b3e95d0f1aa3d873da69d799484567c0a2febf1dab3998febd17fc703db5cead8d4193404e92575685966c576d40f35c1bbf4063257292797fbd24e5d2d5961fcfcd95fcdaa9becf66efbb4c2261b5bbab)
(br 186
(br 196
(pk 6 20 0x26af3b908fe32576327998aea624a8a9d62b981883abc5525c7aa6fbfa2a1de7d433da1e24197efa1b4a2dbf27b0ec5acb294892de6b)
(br 120
(pk 6 17 0x42108f9dccf2a6f0a058e8844bff37afc924d3cc150ccd67a463448afcbfe2ff24a46fda8c4256f68a88f371fcc532520e2fe899267a887d8b689826741357)
(br 102
(pk 8 22 0xa5d2909c3991a9e255f81c658c67188940e97ad6e5cbb65cde24c68bf1251815e6339ac8a6783c1ccd6642284f7fc4fc65d81e6f156d46a2c814de234964e356319decc9d1b93492928a3227b6a4205d65446712546e4bd6b2d62fcd4cdc62fefe6b205ae66ec6aaab5ff24bb03d98146a62bd5cdb67b8d72ff9b55fd9a339dccc0e760a85098e1335642a2d649e6d4d6ae21c54f28664e3424679e9201d255ed654419cca8b59422124b6dee03c66255c7bb6a27998c718f3d64a50c5544f2af2bb588476139489facb5fff)
(pk 9 28 0x42e172e4dd7a7b433cc139db64de6286bb635277857ed9d737163ff5f9ff6fc13293d93f5ccf321c1d725cefe70b5c435fd548b6b2921271545ac948caf4f36c8b26c83c070e666909ff3335dca25633db261cd3a915eafe6f190c8d6a9ca3fee1297b8665465d09aead859555c81f9b8e56d44a6dd584dab076797b44de7980e7b4936d099ed125b203d366f395ac03d9b7e5f8fff651d432bcd76fa4b596d6512c9ad0d5c1f49bf6af39e25d64a4492a0b2cdce5da24ab9dcdea2862461f3c320f5e8ab6d8a910ca51a82862cc8b2338870235875d0cc39edbe2b79edf190aa2e3867ffd64b90705956e3435a35c9b52bd1d5581e0a4f46a1b59c900fa2ae2490a89b54eb6c6affc9ec6cb643aec0781cda991300f5fc4f2b5b2bbff21d44ec3da4b3c8593885c24a7b2bd0ca6a29d132adad7a1e8165251b7ccf1aa7ab943511501d195e13c7323194221e2bdcd7ff97f053b31405452207257935a18a9ff5f80f01f8c339948928cfd350d6a8cdc1d8fee62ec94428ae7609f1d9b1))))
(pk 7 22 0x10ab4f303c769f625d2bc9d6b9970517fc2c95ca41997ec414d72795f7cdaa748ccb94d5bfa3ebdb2717e3327e5997379ae7d4e9b529934a79c10d8d2657df5d9ce0e8eab49fa2fcfee394919eccb84a2cab2e50bf42df058d5763f93c76ad95d928652e72e919f40eabfb))))
(br 162
(br 110
(pk 8 32 0x9a72cb15bde4aba6a5a9eeb7067e48e85930543cf21dc9b666fb1c8dfadd8724fd9b52c27b4faec93828e5759e1cf524c11b6b6e545de1134de7b5d8d5f705db8621e4db715d329dee7d8aa931fd7657b86b6269144684233f856596a4cb5797d88f6c3d1d9ee21474110e7fc19d6a73211fca2ae59e8ef26f10811ff20b4d5b65da0a8de6587b49eb9a7e345d9bc62d1f685dc3b6a0b8fab6a446fdb2c9424e565b5eb93ca928a3ee1ae9b508e3f995990572293b7dcdfb41f0a395736a183e871aed46afb3aa914be8f64b9bd18536ec5b276fa3a6d67a488d089)
(br 102
(pk 8 28 0x67b31087b072e618a93ccc0782d9b5f2b238b07ffe7f808ed9e0cb9793901c6a7b1db84940c530cf76790dfe32ba108a9e593860ec53fe109c9938d0a0199649ec8c768f29c60af8d06655cc06de132d46a5232f23b67bed5ccf3347bffdd53e33638cde0a4a8d3aab94515e181c43e4490d1a29f168e36a8fea4f238d464dde43c38a8be11f7af76a753da9996530921dd792f2eb67037f74c4f335200e1b3a6cdeae9f27e15d3c944f139317f86124bb2cbadf9938d2566c868e660e66d9e5ab3f4f50ccf64f84a99e8c4b91de495dab6c9f7215cc8af72846615d3ca7426664cf7f849bf180f01f1a553b6353646429f2590391a8e03fdeb90a4310b858a3b3291cc81b7)
(pk 9 30 0x118a95b0a5708f0f67ae6f2df87a868d923321a3eadf99bf08073c096ce8d2f3670665384fec76e23a48a65d9f01ab67fc350bb0d1c15bf0d9761b1a1e4dd9e9a494fab6530920950a91d5c06afda095ba7b64c908627da5715c28493db3dbc78876edf92f20b7d5a2312515e44f2a5713d94926d28a9cc9adb68b2b905e50f24071d2de7caf01c9e8e3b15ee42f1a238cd5c8c23da0687a3cc4066abb2786c298b7b88cca0129b0e4bb36cb5fc2424d74540dc263572b77e2b21cfdb847da141b7feb9a1e232ea396fc23fe0e10f6bcdb95d3e2a436f2df3caf7b93c0a665781cb7464b93d1d6303172df669c4323f353a63d5733ab780d745602c6032b952bc1e33f691cae84751d7ffda6d2a2c39b95c7612ca7b4e8d27ecd0a83827cb62b9da3db8249a5a81ae53c23ae95c24bf831d82e9e8f4f95e8eb6a64a4b7d488c7b93d398d51a7b5da395d3eb9976a45224ccc4b7076c8edbe57a3a37c4ae4cb423b2b8d9909ac9fb39)))
(br 120
(pk 7 32 0x4fbeecd36c6c07413b94cd15488ac360d893bab6db20838329f71efe7281c6847daea5373934dedff27ef792f488ad9a87aecdb1ba729c7ea94df0975ac9ee0555966b670915ed385cab992f27ea70f9fedb01eb6153dce55f8362743c5c8d53a1c32c5892ad93576e76d8acad2fc3e7b5674f99d936db2162b519fc4bcbf03935494f8b6e6265)
(br 166
(br 102
(br 186
(pk 8 24 0x8ccdc21cc89673495acdc8a5aca1dcd1c54268d052a79a8665c691aae2b99d45d4279211d3c88b38bb968a8623eb2d3468bb3d251acae87157b33448ae170a238cb9ac613515566259124ae13cd6590cdad3612a2e5c87c8e1176f11c7b4970a358a86ed45426d36d8967ca8b2c8414cc246b9e1b5092494c279a6f1be341e29808650924a57e2eb2c85d4c96fd18a9922629728f330aac6998857e7f8ff38b0780f326875db2c8e422a6617cdcc9293380f020e19ab8db3fc04de29ed52c92e6b81e265d699dae594c2ea782b6a0985da65372ed9323b5bf94d55b6bf513b)
(pk 9 28 0x11a67a5015c9b52119f3727b590baaec91a0f292a9901ecccfc93e88d51539bbd924903f37336a9986fcba6fc84fadb98baaa0adcf4ba357fea3feab2910eb3ff8b9ead734d93e47d6cb877e19b2e333775e079f4591954d0c54267fcf897bff071959e5355807afecfdf79a02d56cc691a9397f323352059fea05296d4e136a0e13ecacfc8d6f25e5217ea5d299dfb5665dd799b9207156b01ecf55a48877b094d0cba05cf2919333a8397f2a65c07d680f6d5d7b24929bbd9d46bcf19e1c8c6a1cc270bf55366ef088bc3949964939fa32ed79aeae30f96529f99e553d1bbd74ea8dec00e591fd594adcd2ed583396847164f99b289edecd219846b24f5e63196cbac98752da9d493f65c8386b4e248529842493de8ccb6d4e64d491e04bb172512484651b29666f21838cd3da967b6a469981c2d50dae4dac9fea2cf32a3436023529b951c35c8404cca465c216573ea0537a1bb5795cd4d7f25cca495f89252d655a1faab23c0e1fa414f59e8d23eb4e3b3aa23ea8507ebeb64239249faad4fbd8ab1615e167edf97e72b4ca613513b))
(br 70
(pk 7 26 0x1ec9a359aa87a1b5905394f701daa7b5e90b151e8caa2bc6a784dd64aead81cc91aee175ecaecf5127e67e9dc7f6ce66a7bf802f1e9baab99055b0b27faf4debfa3c5cd661d957647b168e0782ca1e2cebafe6b6498b5cd7a53353373372acb9d7558ab7ee167e7614667ebbbcfb1fa66e3d35c2761d7f75ec93b97e0788a9b90fd9)
(br 93
(pk 7 25 0xf6468cd49dc398acda90b6808d416aa391e5b68d4ae29e1cf70503358fed64873e91a8f1a8ec9e984873fda67d2fd76cc2f0f5e8db54a46a173e9996b4e06a8d1de44556c768f3daec61d1e4f013da391a888a5f94bab2a7aa175ea68c94f94fa8091c6a4f5ddfc4f6d1a8497e7b94a9d5bd9c8f32b164f97e3f9f7a70784cebb2c5)
(br 98
(br 174
(pk 9 28 0x19c6865cdebb879a88c9a77d6487d13d8b99a91831945912dc8679e7f6ce325ca18c838939b5e72ecbd6519ffe8f1fdb39ae72ed0d4356632044119172fea4abd64eec6038b996ff94b6c550d9e412ba88d65d840edb66a1892a598a5acb6a13ccbdc24ed64b51735c9a010e6bb5eb19b57ddbfe52ec2327bed01d1e9d5e9dc074f8794db97916333ffe5cbb4f27efb3eddca522e34338f1b5535b0cbb5cb909b60e6d456771989c82298d7dcdb1cc07bb359a6c529f91ab6296f3dd8dca1199331d87681c6bd1a143b0a78dab69ee5364d49ac812f5358c5d0a03bb8061e7f318a88d1b0d5b3dd4482cf2d49f89e6737e38fb572e94dd59b9969a0b83148b2cf14c69615fc4bc1dee62e570ca596ce2e6bae546a1e585b69dcb0833dcf14f7e865cb291644b2543214cde7f0e0bafedff1fdaca458ba878ca166f636db671f6ba4d2d5d7b3c8544db3380f2d6105e74587a8b0cfed0cc5d484952e5460cacd080d5ceeab36f38acbfb6a0a1b54f9776a927a9bbda7)
(pk 8 26 0x43c0f397bb6f1116669d0393a61daef230fff839575233361d3a9b8567ad6414760c072ecd72e8ec8ccb8361f2f29f2447f604e6f2ec1fad6c23c8cad83c3d4ed9ea491db0e23fa8f4238626e9dcb64becbadfab628b3abed1ec95691b8ba4c32fabee93a24301e0df66b90a989baf5b26ce4903d3e6ef6cd3f38c3b5906c97d91f5acf5701e29ddd595a5da1512f55aa771c46cfddb248c07b7f5177b3d966d484afe16cebec23ae79b5051fc8449463b65c6f2ba8e1c56fa9241c9321e66c1e5a94ff60abb19c76f203532355d56c3bb86d03955da8d3937237911b7b8ec901fd5f67d91ad4cc769f28a9aac179b9c267e8cae3b36b7e5fb591aa34ccabca684f368382b64a7aa7c16497b))
(pk 7 34 0x9a75e7727ae485440e1713429958a4bae59b36b9ea4d9bb2e33a7d96f219b3765d3ae9f69fa716571daadce8e228610f4c5b970592314982e652ed3b2d195c9fa7161e91a17770c202c903aea4479ba389bcb80e4569e1d76ea6d35965297b02e8f1e1310f6fd9)))))
(pk 8 27 0xd93769374f84dbec390e66e541d8aba798ecadcf3bb24df195bfb6ac72d1479547c679e63f1a0e58f660ac42af25f71582b332ae4875102e269a424f679ae0bc6806b4f70c55635df9cdaa4664d7384f6e642f2c796cd6d8ac9423631a3113d26e5ccdc3f9e2e61f43c2715622c9decc97591891b6a35296d33db447b3db18c6996a496c9de32b6a35268fe4deb5f6331094b6c5c6a238d36c4e0ab25d7dd268f6817479e57b9c438c5813b95e86e7df0fd38cc47b5e572cf2d592795ee70b236d637cb987c876b33d8a41023107663155c68fe46ae47f0bb9c0e87b655d51acf8b65c566b9183e07d9eb2c38feb95d1ad5614653352296d413fdb6bd80bb4658d3336c329bb)))))))
(br 143
(br 134
(br 174
(pk 8 23 0x4f179da9d2dd58cae5509919ddd4f70b21805ac87210cb33ce6b3169670982f4395b9e0c3b2fed62e0bbb8168c6b1fd646f0bcba6271ea95e6789904b73faade4b73b15aea6255bfb0e04af2e838140e8cae31051041ddccbb477cd9e5ac8d62f711db6b9ce43b0d05e07ea09c726f0c02b087adf2fe2f5e8969e01ea0bbdea81d8b80d51ee9aad2e98aac4c5d85c7fda624fd735e8c90eca011f19edad7c64675790b90ef793f190fe6c05eaf9e0bfc8d74b4f4dde5a81c8771420098ab8343d4dd55fcc4cae705c167b8aeec43d07de43f22a85a9b1ff3ddef7925d38c45e4fc868702de80c2f8c0b434f04cc90dbc0998d5474f7712790e6f191071a333de496023fac8a721c6464b0d2d)
(br 180
(pk 9 25 0x4781c316bf9ecde03621462ba0dd6d4daeeaaf4ee798f37838eeaab532ed18ec8d63135af56ee737bff2e9976bdcbb0392c1e43d76c687194d664c69f80ccf6b1f00ab98c96840f833b93f120d78cd94265f72537845e40e867705d380f00b19eecd909905a78deaaab21c167da302efe317b8b70236cd9543e4d66c9e00c3c0f67ebd7b715d91988388428c884011f1cc566fd19ee324f66c9a5acf9e45321e8cb5438c79aa8f3121dc4f75b9d9bf08d0a9d9fb84578c0e1306311881c1ecfdb65591da7d4d97e94da30c93e460e0b3dd8c1476db47dfcb5da5a630450b3c3354a76f1bc260f14f9ed149f425d031f269560a120907b11bd2c620f997b02a51bcc768f71e12db87cec0153699ec62ca8f2329c7c4b3b0ec9b2a81b36cb88e7caa7b5364382b1b7c8d1e6f7ded474b46f033347db24a8f6df237865ede47b07d943d798f73804654ee737cf86c114d29c3fc4cda3d4c63b5af59)
(pk 9 28 0x2bd5bff0277f17db81e4b31952531b5a61475560a2105e4b056492d5b11882622ab1525532acabe17b27aaf36f105e79624b070f756bd261b727b783026f2e27b474541c32fe6f1fcf721d721731659f46356556f83c96c9d1eee258685a42cd432582221cb40d9f03c7f1dc5e55b12b9be09c2217836c896fe170d99ac4b76ba4472644badea826179dc3d67a582f16b3426170d8e40f1fdb2fba4456abe462dfac81e9c02731679969dc77cde072d089dcf6d9188ba3da64b6d0b18821e7e9d8ce2d6aa0d0537815ec5a098f756045a95478d16ac9f4264668898a5d64af05bc59a1604fc9bd2c7d7138efbb85aa6071f05a7b39588530c9bd0759170cec820b1d64f67ddf95b038b4dfb4d64d649fa3e09da65d541622551783e263ec78ee36197596dd346558965a073b)))
(br 162
(br 118
(pk 7 24 0x333c9284cf7995dc28e83137fd2d42d67b2e351746c8f8663c9087ca38bbb42d0a4f4485e890f93d9e2df33e649502c0686ae122990d5c4c56dc470995e8f2a8f58c04136192713679f4a6268347db9da7455038f34252ebd5b723fe2ff887ff1364f2a9691d1e1225dba3)
(br 122
(pk 8 29 0xbdfc1cf226f44d5526f75e913ca0826b4dbb921efc360e7157152df4c453aa315548488a97ed36b28b707321fead1cb369eaec254a78077f549bdf6b99f50f0db6c72462a9f84f3b1f27af702c76fea1c07422794e304d54fb1ee26878b82c9e12c2d540c7c859f80c4b1f4771918438d49690d6ead47497a44563212cb549b5c448a8267c3b4fc4f5b8e60b4454fe9a13aa37f42d623de647cff2535)
(br 110
(pk 9 26 0xbfa913fe5d449570ecf36a36c89ea71b62769a94e054d824ead16b91a8aa445c47020e43df95465daf72182eba140509827b53db73ccb7466d9365780e82dfa58a40bb43b170b38a59e9125049bf6ad4044ba6c2d44a1c52c5897870adee03eff4c4a1a09753ca7e30de3b6682db86d9e0207068f94d8363c520d31a7a9e4b8a91848281d08698b92c1d1e7215aec4dd55a629f2392587022fd71755378c42a4d3679366781d5672ee9c423d0ec04855a56cf91c5faa6dcea2b635e4db7d31ca9b25ab396ecba7adf474c63c1590f8c34df91fe49679a3be2c21e7334458934f44b21db67ae8ca310bd36397089b12d495161faa0ffe4c53e241dfd8278f8990c0ea9b0f53d78bf209ae9bf42120e5cbaa30f73ee9b20bef0c6a0a4302479c9979ed1ed2d)
(br 98
(pk 9 40 0x4b2bd0fda9ebc98857c34a0ed91159b0fa3c6424cafbf896755d3536bdc2d4b80cfe3a83f409d8fecd53a7b3cf31d3cc8f0b47627c4ea0609f1b986a0bed0a4901954f84b96a7b6698c3c0d1815c920b3f25c3ead2d4f367a7a260f85378d41f3b4fff47109a3a012ef52d478c91a7c546c2d031e8d9cb5c48c323e521b154fe33fa7dd6c2cb1a7a41709b5484cff1210cefec24cb85a0c959a2a6f12c7d5c5d036f85d9e7991b8867fa2a1a2086b0c971553629b3b059fab0e5aa703d7281124e4a6c34dbd79fecd9b718352b6d2eab8fb2d1ca821b53b3f5fc727bff42d1f0a7ec1a640ffd85234704c8f3a33408e2055c2c83fe6dfcff2392f27f18c9be19ead9cf33d18a86a16e37b8473b16aef3194e6c8694cf9e81335632323b2c9ac3a58152b80d39906ce9d59f8ab3c24ae15cb7844e89a58860e3b239ee57520f4767f14e30ab3d3d1d8b7af17518862e23655a8ea8e3cad5d85db6e23add7f4792f09833fd1f2978b230db8a1)
(pk 8 29 0x630c94a115d1c0d9e96bc52249f8ae37a5b3d16c9fae6472d7975fd435c92f50367c32c45d0f7321935b73b04c790c365fe3da2df6cd89e4b35316fc8497150907051eff249c9723a7d3d6d80fbf08a5dbdf22c92051db769b251d230b3bc592516d4e9e91d734fe794506974f37209ab81976eac4df9bc9b0081db384e7bbde0a9eb2f249485e3cb75378c4380a13181c48af23a7c8ca49611a1cde84df996309fe9681b7dd88b2d0501634792c1acdb34ff39)))))
(br 122
(pk 9 25 0x15a5df50bc4e2293dc70f83efac9c4c139b41cd64ff21c959a03a3e79bfa2337891c4b42f75ead994f32ea1ef6097d01cfe77fb1d44d3479072b85e3b01cb6b38fe87c7686799b085e57b4d93886b389b10b5c5fd259c574ca4f1512da665d09dc8f7c3a89fb07c1cc4fa2ce2b41fcdf53ba7a4311f779058cf3126fdd616bc7ceeae63252d4a69f03bcb7ecdef8c7698fec4ac603efc2cff6b02c11ea3d3842ec44df7da7f549bcea64fa43eec1c129f90ecf2b88f597104aeee65515f0f2d0550c1cae7b6790844de43bfacd1f11826791f2d25669dca7183c8fb1d646f5229cd4f2ecbb0b47c64cf11c619071bfea4161ceb715eed05dacbfdac317703bc908b5ac8bc1b2dfc3d2c3fd5c49f8fec6feb3c228e9d83148a5bc2d2b03c2f359cd250c98e7c4d9bc422f552084826162d53d35e68a5fe168e64f8b73c2d4b0d528f89e79291f03c2f7708c262b7f1683866eb2520792b3c065a26e20b1abaf3b35929636fb3cfa0b0192cb42f0381e3d00e07f504b5ed08a7fb7)
(br 118
(br 166
(pk 9 33 0x1dfc8ae5fddc54e10adfad2ec9be5e3be6cefd429f15cee0798c09b09f577563b95c497643da877da8652534f90e452fe53e309395189abb01a3b9119dcd4cf15d0e1263522a078f9da98c9a7b1deaf3aac27d503ad0f9da974a6575ddc9b77fce76fe5e3509d644711ccf4ddf5c91b64242caa634fb3c870593fb5ac8d69e741ace6b0e43d6b9d1ce543c399ce5a23ab9f741056d2988efa4ad903a7cec318676a594f4188755c5807b58b21915d78c8443f4e2d278ecab270b61facb2cf4fd68280d370dfbb53d33f2e9da7c15ae552fe79da66d5c3b2b8b4084a2cba0c9b828ae3b6c26baf5971b7180af49b92f2527e0705ed4ad9249e2c86f83e9d5bdff36cc21b4777f2683278287d9b80fb50e50797845ad6ffa61d64e71dec8d44d0b0939d31bd9189876aacdc577b8f)
(br 174
(pk 9 32 0x86067776111913359097a14de352ec2c9ce9c6d433cd9ee727af4223505aac4fc80d4501ff4fee6c139d0860c4d5cab37c185addb8f9ec4136169d7b0fb1b33c181c067626fe8f99333589bd3ada35050d86af60b29164ab53cc2462d5dc060c5af593bb6c54af9b8ee02f32751865aca684b43e8b1195decfea91ef9c46cf39359327cf0a1c9d805bd887cf7f588b10eae628e810527e35232d196efb7180db24087a7b9696a193812d1ab181b7cbb9e6b39a059fc19258447f5eb6c18e45a0b2d79450a4a3b4e6390d8fe987ee86c99287328a115eafebb6db1bc95f68025aa4db0ba06768e9699665ae9374f9ec7f0d8d45a1eb7c170c541c792be7a13c8cdc08fecd5ee79496a4ada55838020e49c36bf90f459ee76820387657fb1a98b3495fd6d6b20bd780d9f9b0bbd160464d705678149e03ac807e50aacdbdf01b7d4e97af4ba6f9ac81d0b67d4f3a748cda03dfcbfa939d8b0d96aab0f996765fcb5d65dea9ac86b542251416db7919e0b2d7f4b5e55424bcae73a1c0b353a4ada7765)
(pk 9 26 0xfb3c0f6d1e7876c80f6f99f8c129224bd987df85d3be6ef335c12ae56c3d3189567c9623d8adb1013283c63924a314b37f6b566fc8a19e451e63ea4b7c6fa4a1e96c4a657d640e85ac949bf4dde2adf3da1168481db592e13ba3bfd18f3ca4140e4399e25ec25383d9267be94dc2da77476fe01ddd1d64ecfcd725de4f643bfa0a9e8ab7eaf0afdf8284c30ab72966b81ecf474ef9b37cdfd64b97b658a9acb58553cd15e573774779c6373a9d1d6b27ce9cf96c67195d0e84364fc069e4bccf5d3fa240f0e4ab69b67c4c2d737d9ec436d90fd32f563fa5a124fc9e4dcf393b3c929fc93681838fe81350b4d7095393cc42cdf03b69370331249f4bb0c14c9c6b97f1f7f59acfd91563ec4fed50281e4388702324a4bc31adda052a2ed0f383ee7fe882e14e6daa40542c6bb0e64f5e94928cb6b248a0c12e7526da1cdf725becba030f59019f58e744cd649243072adac5a2eff406af5c95d3e8f3ad343199fe8158d2ca4244bcb9c6da0b224c72b24b98fff77219093cd6d73372d098d4368f05a30062603552d07d4a1e0f936184368fab3cd0dcefe9ceaf01e3d3bb273b)))
(br 110
(br 166
(pk 8 22 0x3f17d489192b34ee171d91e072a83f5b6c9bcb416c3d9aca194b45c1f10e5af70add3071d92b3487bb65844467b27d94042c9cacdcc58476976f3c7a827ac8de6b6d47ad7a7c5a4f1aab66f3345c2dd91daa8f89f763ee1c3d068fea4da9f4e81ca8f2cae257fcc59f59b9bccddbbc6febcdf49089570e554655248453a274e63087572ea7cb42dbb2ed29c67a2aaea58a84617aa6a792595c7f1da759b9e1100b540265750396be9ca5c6b76a3dd834a436cbdbef2ad66d3a772b95648dc43082d4166c8715c4d3e559d73d38d762cfa23b596793a978db28f4d)
(pk 9 24 0x1d65d83828bfefb068ea85f6d64262ee48353a77a7175bf3d3de3d0da2c7f6c8d42e0d3b89b0db7e63d64a59b29dd6d60df63b7ff15098c759293da7c48c54eae008edaca44258cf7ffd9a10e5aae4a35024967353eed54e3b521681dd6310d1f1b5e5beeb669b7ff2b9c9b424ca7bb6422357d93c7f06aec84bbd643fb341aa6b6169da83422fb8fe124d4e8241e9ca7cd56c85a7ce2b635aa21aeab44c961f66c1a0a26d9e294f2b9ee43b181352848653d50129230ad943d0cfea3dc57e6afd9541b23967422ad38934129c17366d051940dd99b21f91d835cfc4f23b56aed881b023e010682b656dd50f9ee5247fd1b58ab99e464287193424382a9b0e62b3dccda378bc65a0bb8989ec7913312b8849b9e011969dbe1f712690ff6551e84be7e3135b67caabb0f9890b194cf4e78e9683d91ce6cb2b11ed154b70e770fa459abbac8a41abb110a59f96d88b136711cca71b156db2c31422e0a38a9cd3353462224ae76b47))
(br 102
(pk 8 28 0x4b0bf9150d9d78e6844a71ccb525c334da3c1a0a353cbea18873798dd51ed65af489293f057b0cdcc86b9a38a619622f1968e3e41c1ee9b53d9194ae2daa006de85be2aab65f50e69e8d54d928ae2ad955cd34d2c43e403c5bd5c44c4282043252064b99ba98a4c697d41711a5b781e350cf1157719ae12d79947b36438281d96c3981873c265a4af29cc93848acf82d3ee0f7f14e8a1b633c9a85a8e16bdd9643a7a3de78344f631699053b1563c1a2d2a9ec5a1125cb52166de5b23616b34d60bc4473c8943857476b954cbea2e6691d8ca9e5567165beb3e794f8998c961b710baec26cd89eff35c8fbe334e37ff2553fdb20af65fdb09c77fc0a453cf50474c11b90916b360c66a7948cb19046a8f068b494ef59)
(pk 9 32 0x15378cf584a53d04dbe573baac8ce2542769b7193d4eb7829b67e9c5694d3ec85c228f1e7692c56320203120d0da3d3e0a7b3783c37b7e9cb44e85c5b4e29bda7b6c85ca73423ac80e774dc41136d90172ecb279d8d41d89ccb7c045abf80e88aa6c6a93ae3b05a76356fb240f1358407cbb64de37a3478277e6a79bd370d45aada7e539aca9913d8de4fdd8eeb4bb4eb69bd1e35b98bfed2d55a2c2767756d73234e8d5920e378d8058c761d64f756cd3ae139370bafe8f0d94f1ccd1129c559e9f7dc8cf6144b5380e5a65033dd2ce1aa7b6422369683d1e035362d0476aadf6a75d85065179a9f7f1681db4dea61e03d3eebc9ba3d732fea54e467736ceb8e0a7b167a9d473b8c3522ea59c82cf4b18d5cb43d969d85ab50b69b39de42e9f434b396aab2bb8ba8a844bb1fc362ed3847342b32f34ec1532878b428ae84975915c5dd658ce54b381c9f3a3597dcb414d669c06ee1167e3cc3152e95dc41401a6f5938f87679874b08d699e2d3b2fe396b548d661ad44b1d8b89ae2268d9fc9eb3dd454ae168b82e3da0b43b20a7a4d95daca1c3c19d726acd3643d94e50bb89564dab53547)))))))
(br 162
(pk 0 0 0x0)
(br 145
(br 120
(br 146
(br 127
(pk 7 19 0x6f89a3a50ad937e9059b10ed97965b7c37b706f760fdfcb77f877ce150d1fe1b550e6f7aedcf3e392ab659e228ecac1bed2195c55b243a3a13afecd8ad942ffbf6e576d03159945bbf06ec96789)
(pk 9 28 0x2d4d7de65136aa0d3bb24762b968a4ad7f1dd6e141794e34a6c8e1b74f5969f1310e347592252ae73155076260cea1f1dbb8856e96630d329943c2bbaa1d1d3cc6e3b98cc94954ac728687a3972668fb647f1698e1786e4bd22053ee4b79432bdbf3a1edff2e4f8ae6fb71229b5383f5b2d78ce21d08fe5366a0a910e62b13f168fe4d29b296e37698f31255e718ede6cdd9906a18d87bc7d9b8ed3aaafb92d1d26b9c8e535fc54bb2d159ddbe950c3b0dcf73a39bf425daaecc714dbb369e8ce49c96a6cf7024af1b7d3ec515cc8e41a191f2a9dd0c0c1a7b8ac97dfc1afdc453dd3e5af0687c2856946394aae6bfcaa2af384cba679750d045d6f56a38e4f6e12b88e84767fe9621edda63bb1c2b3df0c964724ee72548b354b7e14b1a3b244b54764b0dbcc526f64baf1d935cedfa19e6122f0a44c8a3344c868f3e19a97ba8e53eace13a2d8b6a9bf42484a5bedf9ecc70bd9404dbf51bf3cf325847cb538de244ca29ec2f1bed))
(br 116
(pk 5 15 0xc4b3a4b48a1e8d3ec1adc933a52c63728f921cf23e9f211fcaa163b)
(br 121
(pk 8 29 0xf61f325264773b7cc5b3756b64ef4e8d1d9bde50f07f186f6e05623f90e08e8edcf662356c97e8fe94ca2a9900d1d1d1d84c6a392d6ec7f43ce5f653ecf0c6fe87086ab64ee94de1bd246216186e2f05ea4da1f03aa921bdb98b5d93496c9c4ceedf1cb3caa8cf347484fbec949948743d1a3f9551c5c625321794f8ec87016d732a8d93e456332a1ed91fca46a56028738d0b)
(br 96
(pk 8 27 0x470917b2ca6aa87bff1140a9252171fde53ad9066ef06e0bc489baa7c3e46248062ec65aab4df5406ee5211752fe8d1f1bee40feca33cae46e230f847241f1b05e1b37a7c3d2d5d4a4c5b7c3739423b4465d6d489ca1f791fc8743d1ae71a948442f6fa3db86f88d69dc2eca090938de891a9321d5588d91f25ecf6d0da2f3959e0a4392fddef0e6ea1f6283230b8acca8452b70b)
(pk 9 30 0x5b8a48c4513394cbb59a8d6cb9c134a0b017b11206f44841bbb87c1253214a15799551a3fbde43a3aa23d2a849c3b3cabd8399dba835d918068cee6f313d80e1e585730a2c6f1b88abb0fb1cfb09ba87ac962833b0b973cc272c21b43c37638ed3ee74687c945c1b958552a4387ceea22b2506ea46174fdfc1b7346abf8c9dd46a8ad760c8c2eb9a38370b173fb368904c541126a31dbd84468ead0536a72cea24bcef26a1b84e523908a9ec18acfbc697f31c55dea9f72a9ce762e6c23f9dd973edbc118784a2216091b87c2b79b55724775ee70a2c45510dcda25227b0f8bedc2812c9b531daa9e6cf4f91c373ee257f252ac68573994a59ad97f88c3358e6463b11fd4d8c76f21c5ff73a1e554710e1a8dcde2f33dfe2b252345d62171f0a65792919d3f)))))
(br 174
(br 146
(br 210
(br 90
(pk 8 26 0xbb09a9bcd6061f31649cab65211fc6414138e3ed13752135ae4149e2245b82d84d29e799477916e9321a1cf353837250f9e53f33d946b4b3cc1f514438a0abaecc9d2166bee320a43bca9c3e7223c44de0a1f32a343cc450eb9bb01805f72f76727e49943bc3e62c86a9b4738c551b0c7b193f333269c09875cd3cc90a011136a3d8d3a11145571b9b59e0b16c478dd87f27fe6563798f31c90e32352d7baf658f81f3eb5d08ca5dc7b58c682a7771b095ac041b651b46dbcaaf30503e7)
(br 102
(pk 7 19 0xcb1bbfdff63202336b3ed8a275e84bfec9fbfcfb3935327cb8f287c632d9e6ac6023905dff196964a8f3fc8545149998163bae00dc86727544211ea791aa1b18cdf56a2e84c9fadd9fa7c550c82dd51ae5bc35713f5cd0e2d54530e49c4f57cb18711770cfab573cd9393f75e4bc927c13f16ab35ce44fc25dbe59ae8f6b1b)
(br 78
(pk 8 25 0x10cfeefdcf65a9d9a6d4a2a392a8535a343721c39c667c7032900ac62272f1cde1b81a6e6d089994d3b308ff555b9a853117555378d6ec07e9aaee18efd864d7965a9c44957337b183f45a151a08830f31b25aadbbc67a1888dcda377c3a4c4f5a86a68ba737a91301df55cb9cbc75d819af9c06ecd75f6837c6bb0537aa996864b1caed930127e9164a5a84c55499e9e0886acd0e1cf38261b82a354e9d551b0c5d577bd)
(pk 9 28 0x434f1c73fea813785df55dc0dc292d8b4de4fd8ac608ffe32da0fdab1ec3f2e7de778cfe19357282539fc411843f936555bfd86e4fc0807346d552aadcd62dfbe3b18abb83bc4da9f271b18c449e986f410d50d8ffb4cc2caf4de27c786111fc764ebd1386eca36143e3bece3bfd96d05b35a373c5ab719331ca758c260cfab0d6fc766999957a04bd7d8dfa826c632b33de9e6a2e6ca09817981c81cf5b96a7fea71aaa86f0c84ca77bb03d61d56bda74f576c9d9fae4958a32c64b3cc3bc55cf426b061a826370144c089df8cca77438ba5bfd90d2706ce40f9c131b38add7bdeab46b3593f77b2d9fbcb6c7b199aa9b49f036e16f576b193c87255dbb8bb00d521daec6e7335cc7797a35eab2ea4c0eeb8dab95d93e9c9baf4dbbfecb6c64c22a65e5c874793f73a9))))
(br 182
(pk 9 21 0xcb27de78375d32e3933d49c333d0818dec65fc7cc61f1b21893b277993cd484c3b7cae0cc6799bd93b8eaa87b41f390351396a2d55aed921feef53e4624b2fb1b09a8acb38c3f93cd531252ef2165925cfa4bc042eabaacfb079e25a91529b8b0fb05357bc633a2a4b929f69c354fd5d8c4e41fc9c86a7cfc53b1a7fb02438e42725d56226f10f692f355daeb8938290ce47c86b532c9a64bcc6e12f33c979558290e9fdde1cb2d565de0a4b9f454a6e2e731c589df206cb3cd8f38938d425ee5bf877905baa26b0e2267c69572db2c1bce8c77c25e1f67e582996578631ebcdf4fc8f9d0ba97d512cc9f3c6454a4e4cf36762e3d6c1f395c76fe5bc921e1779a90fbfb1e5828c4093bccd9d3790e3c87c733f3153b6726ec3a3416aed1f4826ceba68bcb0baf3df07ce4df8667dd8c97ff93ca68370527e9e8c8e554c9021f33a712c3e84ab4ec68d9e432db5576bd37948182f3e5e7d9f49adf330fa34aafbe7134448672323bf73cd486a621ed522be694e65c0482cd332ef29526df7d8ff95cb54fa3a9dcfcf2e76f94a51939f73d0f5)
(br 217
(br 180
(pk 6 17 0x10ff164a4ba1bb934623733dae5529338c4d4aacfbd37c7ce3b9f89c453555cab1a392163)
(pk 9 30 0x197f9095c077c6c5a5206dae2c5d2bdfcf3192939a90e34d71c89f9532f3c49dc57f1c8a9ae64fdde7163f4bf9965fe7b9e51454ba65d587e81f5d6594b2726945258e44d3567fd7c799e5748b149f8aaf54ef2cb2523cd4cf073a6787e8223bbdfe3e3926e6adff0baff46837be25d5c72e2c7fb790fd98c4d2e98a1dfeeb837002c63d96867f99b147f5d25633cc717563906d350f717d8194f39c73b99b8321710fa340fe7909975739d49ae2a393cd0ea8975d1dd34a5873e97f86339bebf9533eae3c5d168c9481dc8fe25f766f211c9e6b72ecd54ee265fd897b34b5e323397e92a7a661ae1fc926aad3d66ecfc3d61df6224fc56ff188d549a7422331f87872c7a74644b923fa9323d95f6b7710329e7003cedb7f63bae21e7e19e7710f5568d47b0e031945947b12932ddc423e2a39aa2ff8cbff1738aa74df308ba8f5e864c78ce0454677c8555e45d6fc318b8eab43d34cc1fc6558577ddc1f8d0ef9a1f3315b1e58fb112ba747242ab871bf0cee668d26f39b456cfcff197d9f4f3331e78c6abb0b39f7c4d9cdfce67d38dc6f2f))
(pk 9 33 0x3bbde2cc9dcd6fbbed1d16bc9747ccbf3ccdc932d0e631b92a3439253564c56728fe10e3013ba9cba4bd9e8d628791ecb2e80ed0971b6a918dccf30cbd03ec63d4e523fb31978cf2a6861c8fd533cca8f23c6e13babbbc66552d878de6547f2e0dee601df2a83d0162ebca69dbd37cde3aed4fd519052691eba535d8a8578862ded6ee14ce5ef1fdf6009cd5710521ed643bc91ecd1a9e628de058d7361d1f75c8d98429b328fe39c7bd32df62a6b775cc62270cfbe552a81bb0cac7bbc371fc87bf95487e5ea40f9c620119157dd8ccadf659992dafe36bd21c7f5d94aeba3a6f07eb246a37e3d93a3afb75711f3c5b129f5e479f4f26fe77d95c546e7106e2c22199450535c560fe2818220495541bc60fb7837bfe3bdcb9c73fafe35c224a4b2684e6f71c0d1d1c992fe395219ab87eb8934d61369b99e1febc1f9f05137aa393532f07cd49a533b9555ca4e3ef1c89fd7b35cbe1ce23961d9e6b33e707ce7525738b09dc732ef802362b0778e4a62baa55e5dce29b9cae6b94a189c110fb2e556c2559d07cd41f08afecb1eff))))
(br 134
(br 136
(pk 8 24 0x39bf8185dbebd5389b01fbf9d97b3729d95c4e71b31b339fa93432f624a4385ecfe7150db37712695d5616717705e39f68c818b21b3372ee202da612f5947b0b3bd680577c7135d519d7887b3ad31b8991f2b4ea7b86d9c9fadff0ef059186e0577f020bc73b8b97b1f194275586c1653e775f1e18a993dcb5fcaecbc56fb1ce46cf71c8762cc3217b3d9453e271ea328d8f1642e75692d8b88583ede334d1344de3c7d1)
(br 121
(pk 9 29 0x1aebfafe2f556fb0e1702ea62c8700226f29abf859bc6f5274e556d68b6205a3d94aa6402329e1779cc4644376f6195ed73050b95534c54e9f6fb333d0c2ce650f56e537f79b85aa5f190f8e3c8995ccacbc18c49a7b030ef32add18f6a71b98ddc1d8981826f66203ab328ce3e14f9d2ce13b2724e1de390f5874759e5726becba661b87c8c840dc7e230e1666e3af415d340add560b1c90a1ebd8f02d19bc6f32a723f370dcee1f174ae62cbfa1ff6a6c57b70055e3cfb6d6632478f8f64b42ab36bb8e6a8134257431cbb4185d76178b21268ce15a33b8b7aa07ef0df88159379f8d0401bd80f0ea7aa8d5ccaa621b46855d90c2c65bd2ec5e53a79bc6f1b897c66d2adec863c7dc367893e1cb51d898ae72e0d4efb1f3edc5dc73c321f10fcf8d72139ad)
(pk 8 43 0x8d0b1b14884ebd0b9977bcab2cfd734c2584e5526eef7d89b2591b2f6fb9dc48743d760cee31ebc371580dc7430ef75e1bb1b318b8e82053206c5f44aa0532438adc5769f8657a069e316f2ae3ce23132d58190ebf8f9cbb3c029162eb9cae133284cfab32cacca558dc978cdccaa8d9c59867783173ba1d38310adf02ed071a13599d7aec84153cad776ce3be323688873bd394e6442df6d28bbf1ca22e6d3bf1005db5a338767ec6cb29b7c2e26f383055bf4e0b4785e8205aab6a3b7)))
(br 118
(pk 9 31 0xaeb96d36dfd2354e503e9129aadf028796f1a2ff549b0899a94ab922508e7956b38277609a1e9c1943dde637b324c7b4d466aff4e16739d8677ed63436fb1009bc6cab1e07d09481d11dc0ca487630d4ca69ce6789166fdea92b7c193f43d7a2b8121cbf8f89a07443b4f2ab682d091d5fc6aaa776d150c2b751c6298847c6c3faffd7956b7558f17f06370a5daa8d4168d6535ff5152727eb92523cf6398171cf71fd0f5e893a79bc161b792904d0954d72592d6b58d1d12747909eebd550a09b192a1cbf97484ce1052433a13233c840a1e5fc4ca293c870ce655c424b2695de4a4e424fff8a6fe4fc87430b2e72b755e46775e4d108ce7b829bc9f8fe4ae732e3fd83b4a310b1a5a31a3c3ec4ad14db3589a8bbb1cb3f39c41cfbfc79cea47f2777c631263c95a2c158f5e5d8179ce2d5b75fcb98d0e1368f5d8c734bfe8a4e87d292c8487a204e710ec48472643153994090ebf8589797fc7b4011f4eb683f7f059bc4d948454ebd33d966115b8f25b1fd7f00beecb2ac96a43b975e9dc3e4f0458add829bc1687a9dc71b6b)
(br 158
(pk 9 34 0x30f6da4fdcb2bd5b7c9aa4c67c4cb1e8929e9e82dadfb07e59c57bb378cf62b9750d91a19565ec2a4e3d7f067d6b32d4bbd39bab2f32e4dc8fc93eb3fcb4f49fb7dec2cdd499ca4d130532cb9dce9f3d92a9d7631901cb32e34b5085bcfc96456b4c951407be7d5260ab93cc8d0c9ae2bf8884feb415fe26d114f5679a8a1afe8e84cbbc9a06e21685cbbc9ae2ba0bce088d674198cf5d95fffad73ae58c2e8f04c0b7f2eac2c4758937af06a1f0105a27b09b9e5aa59c3bdcba1e4b31e12b1ebcffc9a75f7f0b134223293f62d9213b8baf32d8945254b396b5a28a7fe464b3eb4361726baf07cc61f5de5b7dc7088168731e4b13cf10363ff605e8dfc0b4a27e14a6c057adf055fd8cd420bab2c918858473ca2c7b318a3c0cf77309a065771175fcca7b56b977d945c47ca2872ea3cc8631e089905ce8322eb7b153aed734eafe55e3526e206fbda4c2679abfc323cdc75e99dfc142ea727ecf6fb881ae667b786ccbad4b399f3afbe76b)
(br 110
(br 125
(pk 2 1 0x5ba3)
(br 98
(pk 8 22 0x246428e9e6b9b2787b3c2e397535672b895636b34f5d7b3c52849439a370e217167a3a723d1a17251f2dca47f468d53c2ed3dd844b73da3a799b5748d56352784428ad9ec563534585ab53656b5c663993c91776464d64e11431314a9c2ebfa9b0ec0741484924667f104ca45c471e64ea767e8a47a4f8e57123215d55b1663ddd8cc42b74601f7b266b8ba2e32fdcb50516f705c295b1e8c5dc77bb2732bda188ed9a3c2ebfaec7c661cd3e33c6968ce889e46bf90b6808adb3a459a6d8784e43eb6538f46a8f29b0a111b)
(pk 9 30 0xca4d1963dac5b9194564f5a32b581489f2d9ac9dbe43a45ec7c67c5b3835ad2d07d461f5bd6d385a43df37ab4ee64a6ec3a3c2ee3cfffa59c4965898ca3596e8ebb2fff44336519f384dc508ab39d3c657b51b753dd94e7b6fb1a44dea21f65a3c2651577d7828a7715bf3b37259659ac142ed4b2a613943f4a7cb0db2c8a2a11a828b4d614b2b255b245ed76cb2105e7661ec49e2cb5bb7d99aebb358f83fd782d514845c6535d13de8f35bb8944ee6a4d56f165d27ae559d9ee756cde514393736c7a458f37b316165ac6b1f13c44670e7666f21cee4f6b0f928455a8fb98dacc4d764796944d6149de78b42c44a11478a771a4d08d46b87b9c6bda31b32d1ac9534173361e141728a3b704e62654f38b9cf66b21f6ea414dbb316a9eec6265f38b5dc3f7f)))
(br 175
(pk 5 12 0xcb33152b93467cf54872a8321195ac1f15e2df)
(br 98
(br 100
(pk 5 21 0x529394dd7b6bcbbc921390997328ca978cf6b882bedb38de8c2e337fb0e9d)
(pk 9 26 0xbf8e7bff1325ed5617f7be7088296a7761dc4ed8c7b4229831edc7c95c33a78d39d9673cff514fce8d1d8195cef2ce27365fcee38eca80cff61d4e3bc75eff46752e9dd3d25928a90828b40d0de47fa91f29dc58d960b7246dce777926a1865bc2d6b939951c69f2f2fea75229878a52f3a8b8e5efe7f19c68f6bf8ad1a761d9c5aad978fecb15bb1488a08c3925ec2e5366e71d344d0ae70ec44cdd0a7487ed2fe4dcbe3cdb0d9fb9c153d7d9dd970ce612a155a87cab3b23030cef6177b9cd71fd2b24b2cfd3d2d5f6cba10964b57b034eab86c4f574ee47966516537c72acba05ea2d4f8f8a8079c5d424607e610096a59c18daccab25a8f4ee2b8e3b3ea2483156ce1eb9dca192b84467211592b693f03ea6cca4205990cfe4346772b60c0e85a02862e422053cee65bbe77b88e716f1d1e5aae4766f48af4563faec6636c69d411986c669e2ea97d9dc52d71fc7b5aa77c836b2e49d9730b7fdf657208a8ba76661ae97ce5af1ce7e3870187f33bd3ec6c3e5ab8bc802cc86365a9487dbbc52984ee0a66422ae279e739caed7c390d18ba33cb0ff5a7ad))
(pk 6 17 0xfb5d92c95d0d9f99723751dbafad23c4e824932ebb27e89e6b71656f908b59305632b7af7b1750de4226b2590e4a2d47dfc4c23521ccc2ebfe5b3f1d83))))))))
(br 102
(br 180
(br 146
(br 160
(pk 7 19 0x98e4159e4a1cbfc52ae3d84ca87265eac6bd698e19ff8b15cb79111ae2a05e1bae32decfb938f2e75f2c19bf2ef1176cd9e7fc317453cef771973ef30c9292709bcb7e6633aebb89e6c5fb)
(br 178
(pk 7 27 0x3ee3517fc928bd32ef25ca4fa3fe49c647d24e843568a429124ea4dd7937668ccac8f31292e4dd49fdefcfbc74480975cce04fffbe55e137d0edc1aa52ef31dc24bb45632955197704add74720dc799eda6035b636fca84b8979199f5be5d33779f8b3b80cf9d78274529236a954cecb6474eff624a2c4831cbfc331947493896fcff0357)
(pk 9 29 0xbaeaa4135ee4c767e025cbfd8c0dbf2ec4c1131556ff2cdf95e3469ad49640da2aebb2d3ef608ad7a3a2e6dfc8ba099ed75ccddaf69aaa1474ae4bd1adfbc81f0884cbaa7fa358d1dfb9a64f93f795a9c9962df36e494371c81d58439ee639af36199a544afb99bc22acb202ee0565f621d36589956ff551fe0c37432b5ae08becc71690ee16d7aabb8a9f60249c9f8ef75dd7b2daa8a8231a3931c6bbf037bf6bcf2ec9f55bfccdf09058cba4206522adf9e6670aefb1948ac6cf315ab2f044d6df68b5669adeec38e49f2cff0527eb565ecffbbcf17b5e10e9dd72ac194806ab2704dd9bf8b3ee7b1bc84d9399727ebae533e392dd75c87af21b3c224254cb79b306508baf055db3b70ef098cd0eca2d545a9f35c3516a3426aafb050dd0c4fdae6395cffcf1999198333c08a55ea7dbe2dcfda2a9377799f9adaf5baabb9489)))
(pk 9 24 0x483b27f2f645756b2ea85c559f20f134fc99baab8890147755e4e257126b25e4955c59bfd8b50cea955ee2d09054f99ad7921ddd9dfb96f76ed911096285d220a3fc1e52338b402940dc292a613cde596cd53c685a8d2953d515496057401e38c7266a100b5b78cbab2eb10b9b771cd1d90830660d9621f2cf66b125b4c6719fd9776e099d85de6ed3b7719f176cfaf2dcf35dbca7ea82eebd5424a44509cb7357f85a339f310a311b84fb76f6385a4b0aa4b33e06916b9e4814ece2b9bb31db233633a353c049721c8495b24b1127d5487256518ee3d7db8954405ac6bcbc136232d386f7f1ee12c1e71328406cbb992a34ab0b3968273b2ad5c0642125d538b544280c444384516de4673669cf74684b78f642aa1232b9867343388bc9c4ec0f26479567cfb3bbf8122233a45b65be7b70a347b64cb4f71505623e994b966d95f70ef23536cd908482b1a44663dbf21ecc4bd05ed4e0effb19a45f11099a953fe402116f1bcab5dd7))
(br 198
(br 119
(pk 7 18 0x334f602cdafe0a33a7c760d388de25dd5dbdbf2e9f67756df32c223b9f1ed8e37f8a9efe33a20a27d75e58d9b82a191a895dbf0db70f79aab065598e26cf389ee116dd7606525bdfce39ec64f9c96ec736428649f9302bba3c8f03f31983bbfb888aabf9b970ec5c1a5b8880a5)
(br 185
(pk 8 22 0x19b1503511bedc12b751ebc04079654ed14b7095a8f3cb06fecdf84cecfb3d9773c3b6599c1df10d12f7566b136a71157f0686ecddbe65031533ccdc2cdb11919eeb8de4ba100d8848ce5abec856e6f63813a2cf23edd56c91d8bc514ad2a66add77b3671bfbec61da29e7c448273c6b8a9ed75c240d9e84cf6584aad9b13f9b4eac6767e17b0e5a9976596498ecf35c1a098279e859639430dc676ee119c6f9)
(br 207
(pk 6 17 0x19b3cc372e9bbdbea21710f9792ef994e2604d083cf99ef3c4a06b73b128a85e63b18ec246470a9d0b3c425a2615b72ef65ad40267234f9a13b98eb7632ef9)
(br 218
(pk 8 26 0x5590e7cde65d0306f9e4f989bd18def22e358588c0d6e493e6cbb1c1b83dbf055150d9ea24975e65196dc020de5ef7db2c4ba311e211b1858dbc1b85865f35b8188a17b1ccb2155cfd6c329ed1a7eeb85689c5e32395d8440597a610b82ccc6f1b836f703c16589ec17b1c4c1b96ff30d6f80cf619b116af6372afe65b859573e6f10e2f13e8eeb8369f01a1c3702193cdf31183b90ce0f06e479e3dbcb15f66f4f85e3778131c4cb7558184c5a1253e282c220d8dffc7b9ad4d84c192966078b48a35dd8358a5baeb8599af981e6b05d38a2454a25179bc07be6b967c699a726ca8850cea393261113b50982fc98306d5b6285e1121cf60782cde0b8c3581b37cd8e5ff)
(br 229
(pk 8 24 0x3209525399b66714aab16b2d0cee2edbfcce204996599a1fcd75d88ca228f087cd255b8ce638bc462acb249e6cda8adc0c963431c6339256ee143b903c2e4f494ec4266855c2b743c4040375c79cf42219b10799b72668bc2e010cae9dd72cb434750e06c2243ae497cd474a2b2c977c691d1f38eae42f70d699c19c67633237085c76cb2337cf45438f12e8ea1b7da2add1b47ff0417b43b9884e59666d168b185b5c85ee1469dccb51b713cefc9c4844fe60a65c4db9738f924bec516ac2e710b0680df31b8c6eb9c456dc7db3250bc68e2c409922f128cf7233078141a775b02dc9a52e8e5962ae1669488ff98b72d8bfe669254eb78d19cc76f)
(pk 8 29 0x19afb5fde5c4dfb19f7562a672dc185a163d8dc08e6b1c5d7634427fe5ac116f018ec5e6fc7602390dca5964670337fc497fcc5bef919263ce23b3b86e495bbee4bcb5e66efc1a5d47bcaef06df747575df32481977b85c42e24e2a28732c761ba89185f9e2196f3dcd198323474cdbfb2c977b3d22a2510d1c96f1e2d27a241b8b83622c9c699a02fb55892ab6606462a3226cb24b30b86e06cfd7286e1474abe22486e06f982c69c50e5de2acce62651e711255899f3cd8273cb765cee1cbcd10ce24e78bc237e79eb716a3aa26b55827eede0bcc40bf324adc63730ec44fb7bde44d88a1159f1058f9f10dd6f7f3e61a94172ebb2a30e7ebafe217b8472474293c5a4666c4cf9e795a1abaf3f5b))))))
(br 204
(pk 9 36 0x94a8cf5cbec186cde0785d09dc8c7b6609bcc622b2016b019ed499e657e2d36589e38bdb30985ccb89b7d9fe24096fdbe0a26c27c45a8d258cecb2569ad479859c2f9f0f7b58576994896613e2716f107af556591b4efb19c053d2e8586b37ea2bec266f5fcae7ff13cd49a9d3d2eb2d1a13e46f168ca7d499ada66504c253e014232097b2bf115a433e6f3953db994eba65e1306030abd81e1675682b1bae279ee1ef8b7c4b8972b927e2824b62a4c6b6f11fd8c70a7db2e02f17738936798417b2aa700fec5e235d048987be3e46e0dc0be224cf9fe32fb0d1242f3b1bbfc5b4ca2b2c9ff68a4125d9b7dab64bc1a3ff24e2df719c949ff2959658765aa564a885aedf8855c24ebaeebdf612df905965735c4c573cdf90830279e071d4312dc9dd9b86e678e2c19d3af9b93ea453e4f62a4fb4d090d9ef2432b238b4fd0f6a44c13bf04a73daf1f7cf2786c15c263b3465be2ac6ee69becec3312c6f793d9a321abb94829eeff04bff09b36339fe5fc36dff5d88a4dd99d709d6c7754bfbc83ae2d4c2253fe66a70d98824d42b8dff80b58066ad35c92e0286cd66cc9e786ba299ecdf099b638cef2afc413678196a7fb2d92b94747697f3)
(br 186
(br 146
(pk 8 26 0x4f43a58ad58edbf5c83555f620dfc4b2c70ec29ae1dd684df64b9749fa6ba45e59f8cf92bb19dfbf5cab8badf7f99656b5b7f3c09aae7ae4f3423cf37384e119226af56cf12dad8cab7267bfcf35fdf663c750c67d5a3ab91b855be7fb7eeecd8cf42247b33682dfa5651d38b0cbbb7c514f756155718b31d5465fe55b7f1a0c9bff7bf884f66a21d337da7c209da6ae25dc2110a33639be65f9ec44f1)
(pk 9 27 0x16e8d2df2598b74f16e673ffd148789919a912f3c12420f31c02c73581eca9ab28b67b837cd5fd546bbae1718e2243710dd7f093baac968e968c73362545548b64775dcef4f496641ba785aab338ca4f8d12441bae1a0a0ff8dc96f3623881e12856ecb2dc4d1d3368a355619b7f56a2eef0981e12775bae46ec515c348d2d64d7f70f917612c48227ecccbb977d99ba232868c4d7e462144daaadd2865d9fb4cae468cb3f6d7b85da98b08afee32b22b9e44d2cdb9450a86b2f3ba3afb259e6ab3b108456b2e8484593a7004b45c99a746897923b791df3c09e30a312a9dc6ab743c875ccb5295625cf3badd922416a8a1db3d9fd565876ab28a221376474abc6d65e94e37a202914241e64a9d9667178133454f73404099db3b73292cee07b3c8cf34754556fb48b65e091ba9c141aff))
(br 146
(pk 8 30 0x384a8cedf885ae7fbed9b95c964ae5cca7b0344365ad72d3d0fd0164df64b9232f27c89548bfa1fb512a3c8a5ebef2d97f76a9f997a627addf760d90fd79c20dcf44899a6ca0cf2ca41abfe495b734ee49f8e96eee21c25d6dc84cf61778cd2f2dbf16809fe17822270504fedd9a5e04e653dc2f6ff2f9713f523fee4671e65a1cf64a33e4d5887333fd566b8341bc9392e5c2cdc7fcd73364287bae16b579e27f25f6f30276706c12cfd9fff76af27ff96c12c4137f3ffc99ffefc6ff371ff16811089b364a19024ce68ce5fd2b197f026627f96dfe1ff045fe1173764c24954f1)
(pk 8 20 0xbae099f55b2c1a5fcceebe3e2558c7c76e777c7cf93ecb99355a096e638cd75f8f9ffdb5e65c148ce21a86cb6fd46ddfe1a99a16f32ac3f455e5446a0b31d24b71aeb48fec56a15704e079c271f29eb3f32e79b364b3ecbc9f6380f16848cdcccdfecb757130ceac8c03c53e0a0d24b133ffd8b2ead7f051695c62f224ffc345141a9255953cfd8cdfe13538f6ebedc3df5e33baecd84dbf6584756c4154e2afedfe66a506ad46e31cf2376b833d98cdec0f19fb2531cd28a1fa0a2d06852621bb327a9d72079e6cdc1b96960989ff6acb2dc11ab09b24f303eb4c5355fc1355b104b1c66f579e2f))))))
(br 180
(br 134
(br 96
(pk 7 21 0x1084dbe4b32f24bd7adf48bc9af25f366012b5cc67c701ef76c9bc620664cf968644432670cdce990b5bcb73392ccde46e03cce186511057ccf9fdd54ccde6b17a06623721c8496185f329990980a7d288e88b15ff92c02decd65bb853cd80fe61b33659778cecf4ebca7d8a6f8d)
(pk 9 26 0x70836986ecd34cce793dc7b885aed2fecc44071a44023366e399467cb9ec0b1851631912444e26d16d59cf76ba18124bc5b0f77f9ed0b518674fd1e01334f71aa15e3dce06ab338d2a91eeedf0c224c8f911dfe6e2439221db5c66c445291e01c6d66fa3d450c964a49cae5d3591bed1af9b8c74abb2330083f140da090e647b0c409ee326b27e7b6c202741196c25a05aeec62d88f6425fda7bc95a377172ede0cff9888ed0cfbc698c3c02cb9f32d476d9358c9501bd81e2440b780c8a8f09b857e612630f046890fd903c87de93f46f8f259c5b3777188dc628ccd7db88ad459bb9c0f29ef8517a0f087363cab566b815dc55b7193b2f44857aa09a98cbc7968cad62103c76b76caad9e0a7762b4d0fe65b829cefcd2697faae242198081b2e67f3bdc50fe6678909b6b111cb816684a2d9ac4da34658a66e7792cf86b02e26555aab14267466c47132087e66664192cee19da6b43628cb1e557cdb211333b1ad45c47607af58a133a822110a9b3d82f2e7b8ac03c4d647fdcb545b46b15b5bc4f1b9b48f650dc8f37a7f9bb))
(br 146
(br 96
(pk 8 32 0x3896e3313ffcb704d967fc6e2ef65e656a1e720dc65e7ee1ffe5651d15bb4fff2e18e2d8a70b6548cc098b7fbecf0243ffb7ff66dddc25ab7c221b8194cfaed6b4b786f78a905a2aec72c6f28d3199c9442f323736032aa08ab379e20dc8b56f8aa3572cfdf86448fb8790948a9e6b75d9ac6ad906e5632628d165ae32d0edd730276f7f29a7454c554135267948e4a75604e19e6cf12068e8278ab80fd6f9ac450103cf03d499f63525d49818dcfaee8d1933291f5e63ec4bc95cba667d0da7ca46a8d29f11dea84c72ab02b141b32e5dd78d51a9f6594aad54d96fb77f8eefb157106f2f149d792edaeef25d2bb2d5a338a8dcd94209bd06f56658aab5b5c6dd5737)
(br 84
(pk 8 27 0x278cd92f4f1133d0407720322b9cd168d878d844b265c544cf6bf90ee71d94c0864ab26ee62fe046c6624033e658227609f09c28425480de62166cd3129fe201e04c77d37c6c256199a294a860266e8ab986a0885709ac8703cde2dcf770717fa6e8d21c339d89bae4c89bb3008567856199a0ac6ee1b110453b8a6fe5c43de59b5c894d484673321d486c5c936130208e98f24dad409937d7973e700b4f973186c430f016f0ff52c71299bcd5ea56404399bebbd54c737d9735d965dedc6f5531dbe66bd03316781e1b65710572e917966b8e66c64dd7a698889195c948277c2619c672c412a5b99ef2cb19dbe67b3d78eec477079735655addc79cc9de63cdbf3a37)
(br 98
(pk 7 23 0x1492733c26d48a44d9386c4e5bf916ea5d78492ee76fc6a0ac9cdecf913cc0624ed71db7e65d9e125afd80d7a116515dcb829e662c72e16d2dd959f0c9bb2dbf0ef19f97c7526cfca40b723fe5dfb738ed0c5de14f8abbc3c6487a442715717395d3e03c22fb13397b74321e11653cc6b9363bec8c810a2c137772546998ffc3ccaf265cbbd7a3b3cc72e12b9edc5571d)
(br 92
(pk 8 33 0xca63535a79934cb65c25165ba7e95a0cb0ac2db9c2c86d9790f332d79bc6497ed19caf96e263a349a0a2a79956cb8dc32d4c3d0c544c5bd690a7e0a572e73cf2e1e07ef8ee43eae3a6d43e441b8111b93f32e8796653cc8784c6494cf7c1bc74b719911cebdba7c85ae04c3ddc4d8c233739ae5af6a2c9fa190e8d19891266f489dc153c3ccd6e604d486e8eb886c0dc3ddccab7bf87732b791a370519e38370d4494afeb7228260426e22131159bab64d5304d8994b2d9b9355ae263b45474efd790f9d)
(pk 9 28 0x1be9171c9ba193c56edadb653a0348b43079e4f0d826b64393476275a79b64d4abd1449d3a524fcff67928104594fb2e72f346d3543048dc299e1b8e4f33e8ed0df71d10e3b048d8d59393405ff93f770083dce19727822a44e0d81ee121cf766d8c5a523505770ce9f928938103f7ee3a159571df27d80c88227f8562cb291d79b789b84c3748ae476b76c9b2f3b986a01054694b9c3f4f303e44ff475a2b64fb7772edfebc29dacd0122727b34ae075722ade0a7dca5fe19d3f6ca44455cd8e65844cb2bb7dce08a1121df3ce3ce2a798dc0963ae60dde69e3183f22441898e20a2456198c09c494542cceb116ecac9d59c9a01a6e1fa1b63153298e22ebd5a43df68eab44dcbb7c0f368cf70adddcf71593c290e08b3468b59390f0793f669f6ca7decbca1b14678e7d530879dd2279ab6b98513c30b367fe3104c826a44429474cbb455cb69dfab26a26bd8377dadc3635653e84744cd44e329dda29f56e1ba3acd1972ee38b220ec8799903489b54baf0da3a2ff8591584eb71a9fec704c8b7f)))))
(br 194
(pk 4 13 0x4c9644c8d1a7715069f75e8f65a75ceab)
(br 136
(pk 4 9 0x111ab25c76301b119378c54ccdfb)
(br 125
(pk 6 23 0x16e2891892bb2c26d9113cc4daecff03c6e318783778b5cb859eab1c81e31da14585dcedfa37a7822d7a73d9744acd244cb140f0608aedc4090fd329d3f)
(br 158
(pk 7 21 0xcd7db7dced92e95a24de355d81edaa4d6ecfcae977dd38258a89975d859df64b27adf3752687f93cf5e71559ae33a1ea4c556efb1e825e58e31bf956da4b711538db9dc18df31cf74acb2d2e31fcbec9e33add3f062222b3cdbea2062479b1c2873b89198ecfd2e1e8ac482362256eab4b2fb2d)
(pk 9 28 0xdb0f23431d8ac2d091d831919c0a32ed1bc5ae5c14a4adc90375e2f5d84a6c5d5b291add8ebeed612fe32d362231ca6ee27c294c8d536801bb050bd369114c44eecd7d98e13d5e38257e82ec75a81b352ce46025243ab66527b2427dd88a349fb9405a6cc70166affb262d8b6e05368158e2788bc8b55fa417d80eafec5b7b9824772d620d6ec0b737d96131c3c8ccb976a4b765cf8c96e2dc2bdbbef261ec9cf313b3c0f0bd53248a161088932963b9df7c702f6e28b04df686308878258a7c658ead8c767ab96e14cde7912dcca46585f687ef804edd5cc61ecb75efb64e07a7cf32b52cfabb3b21f1d66082cd0fb736408bbb74246799be8e8de8fec3518455b7337d9f48a093021842e7d5da3a13f1c63bb995ce62361499ed5d3ea6cf7708ac9f8b414debb8796a77ab3ecefd13baf16ade7733a727c21a6f6e32c9cdec756baf1371ec1f7796eb08de62825fde61de317d13cb70363d263cc284dedcfad301231b1ec4e05e704724ada77df1)))))))
(br 96
(br 198
(pk 9 29 0x13efb3128a020d27f0e2e6c77c8c473bc5cb8585923a77062e6314ba7cae130b0371c06bf96a6571c8d8b18f7eadce3e42c89c629dd9365ae156c49d4686a2b7031b98ca56e0b21d15227700d884dc2a2438aed40f1fd3f9ba311ab25edaf169ea937d9750c1bc567eb9738239eb733d47caedcb93a61f89739f3ff130fec59b9ae31098dce2d60898b6e2c93fcb8581f5a37c51b98dc0f217962eac9c693016dcbb8e4ecf818f41951e1c9e026218846b46e523932e71916caecee46e281e4fdbc626782dbe467729012945a0b603dae1387a3f94dceb9d1b5a9f1caff0f298195db1a12fea50ca2f20c4cd9435fedc07560b17f0236c93b8bc09bcd1388948b7c5a9f568e733abc904ec9ac5ff9c3401df2bbb565967b654c73d58dcad09a13ff770842f4fd6b453b81b5c51131be2e84d62a0d3b82706e75c81e6564e6f75ce117fe1ffd6e1b316486e8631cf364257379b450fff1157ff86e9f8e8da63ffb7e4aee150adbe6e385c4859f99706b3d0c71624716261b9e7ffadf7c425d151cb2572cd8ce4a4fed6781b453b886ddae4759784cf3148340d0996baf566d37efd5fe6094f93e260dd58a5576e1124a888a46ff)
(br 172
(pk 5 21 0x9d0b06fb467251ff21077b31271addf6cda896e9687a933fc0c265fd4d3e6f)
(br 186
(br 146
(pk 8 26 0x369beda96cdb9704d0e261594f5c26b92ecfc259b0f5a2b7f3d9b9fe8d64ae50d1d07fd75d3b30b8593b7fd73114c4cbc6e1decdbeccf1655789c55c7fbcd963b95199b58b96195ee30bccb3567e8d156fccb799979e012bce817aebe490a45dde1de655d9e662d0f6cd501e577f9bf5d7e2290260f72f924533d72c6df8293f3cdc46f5609b3d1acb5cb251d7081b88f11533f25a99e77f)
(pk 9 36 0x62de6ac2e5d28ab96365b7ecd9aecfd7f0988822b757430576a6b70b9caba22be4e6cf9207822cf4936bb956f3044a854fe5fd4c5342fb06d377f092e32fce844c95b3a3a86016309555d8ce4b446a09c445ab90aa05b42b284372eb9d3a1233b456fa3a2b9ecb3b81172db94724a2f30236f1a34542c504f8ce704f3d5405b433cd72e5c2cb15b3766d32fe70f4959bbb50a89edcee922903dbec90990e4908af57656a9b02c5ab19ee74214595dec215968a8eaa80fa22780aa86f5601f579255ece475bef32abb8761df13c4c370b292c45e092773c7925c6e06e971267ae925c3ff86bf6e72bb24547f2993b1bc46616522d730fd29b29b3dce64c1e61dbe8de21badc07f9ad2610d3371438d6a98f4326b155b8ae96f23393d549674196fce5eb5275d222d2dd9e2f5e89c7f29baa8d037c82f62c010dc4e4b35aace8b967ae6c53f81d38e0f18ac62721c0f67866e6570b2584ad1eb33894d948a2110bc89a74dfe25b8dc4be782b296cb33ddce256fe21386ac32212e8292d5efae4a3ce09909bbd3a9663cf3178e6b39caaf44b511b9dd8dd7))
(pk 9 28 0x110d880882e7422a377db8d5b44c131b9973643422a92dddc0dc4e48c41b2e444176d12e22b90bc32873646ce7e395a96c6bd0489b112d8b2ebdd8dc13a4c1ba904d97ab05e022b336ff8d4021bb17281a310ceade4876d43ad248dc548545498fe7994d941b85de4e515510d8376e093f9e61e9d591796f3acf72e1602c12d14bbf9c670117fcba973c81f5664de4441a33c671b84c1b3a2aa202619df9e7c847385a7edca6007f3cf8b414a70c19c56305ffe19cfa88686e0119e74ef75f8805f5629a3b20b03c2605f45ae0d06ee503509e61e94eb57ffb3346aff175eacabc66d6489975e1844ca6d798a817e499a1b3d9bcf9ff9c5805ffc43ff24da5375e12876e43c84ae5684fb56e4a7bc45562605e13b671332914879536bc0f28bc548022664993300abb3721710884b1014649444c9515b24fdd7afe9f0912e3acd896ffc5e5bc3d75d9e2a6bbeddc1b04eb76fc94ffeebb19df895d1d3ccc43423bffe5ae7926fd3fc66ae0d35df6cdb7e87a1b3f5fd2d723280a26bd628d948085edff36104e1e2292aff6e09f5e3af13bb64e5b9567825bf09998ad0de59398d8b36bf94f13cc6ff3))))
(br 186
(br 90
(pk 9 29 0x5fa7f12c55d888a6f26fa1195115667b3584b2cd57f71c3d6327e9d12aacae41093c8b2c61a1aec944c8ae549e55849e64b6327bd89426f42095c56e779dc3d3cde44924558e371d99a6387ea451d25299e4a237123b4e898da32139c52457638dc9476c93b94de5765a3cb1c8ca68784cf2953a0d3d973e23b73be88426474483c4ef106b9d8a326bb2c325496078ec8463ad109a9c4499ac77619ad9c4552876d72ad9696220ddf4424f27a37151973b144fe608a7596da4e993d8b5cebd3e61a132351026d118686e32bb1b4d6641a0c88fccee1b897c6820e69d0ddca12eacdb8d93e4329963c5738841e6dbd2adeeeb9b382e07919921fc26f6867748b15daf99cb75c6a09ac255dcc9179638267619493cc1ae3548e864496566a34497b764b0c81151c7c6cda451d6b02dc395db2355ed58dc09e3728324fd9a84d77f33ddc1335d12af146daa0f1d8bc099243766c5ef99f3e2bae4b68a30e130907a0f628bc2e0d2b604178dc456fb8bde66f9d598e0bc246496668b65727b8be617069b5c5f343eaa104aa8eeec17aab246a66df5d81e1731c65c4a7448c5d75e8bdbe12c525df361dc49625d591bb85)
(br 118
(pk 7 28 0x318b93da112f3efe21cd4373cd1d1546826ad3b9e68eb3cec675592a88944b14678c9525929ec2bd592b27130ddbe6b66cc70900a13bfccce79684eb986e3b21c3b132def4bfa692f64e773cc67474aa251a91358fe15f9b1495455bce12b9daf687f5fc9ea20f)
(br 122
(pk 7 23 0x2dc7f825988892e22aa2f9a986a2e0be28f6146ff935c559649d9cb7aa8782243b14142eaaa221678485c5a22b15f355f27f89b37c4ae0790e1e92ed3115726b62925e4df770509a885d96dab71b85a65dbbe667)
(pk 9 32 0x1543bf9bca8908c6cf5170aab4c45b4a6228ec92a4eac0904b3f2f0ef2fecc84766ef5505115e924a6b7e255249ca65d5adf7b084eb992c857a1de8eaaccd8af64b38b8b96d114e8e15cb36abe75d7a5356b373db9c451df10ecf9f135b6b9ca99692170dd37384051a3567a892479559b705d0b6828793baa088ab9fe69d096d5126c11c52dc76423f9699eda175124add98987cc6ee1ab1d876263bd5739cbed512124956dc2f0f7fb3de54db14cd1d5266ef4f48767e22a1b8476e70bb6afe5724aa8dfab133c9e4eedc1bd14d1c426a26a43938872fe42cb2988b64a42544df05e29d6d1145a1707800977e67725ebd3194d99970b26bd3113d9f3aa0cb8aaab38492f1109b7cc28b4d67b98573026d85f7553f804ab32c6e29e3977132c981e6b1699b147f6d8b66281edbe4e207af5b6749d1b8f3a69d1701e26f56532c2ed5a6df21ccd8a72ae61722dd703fefe9edaad6cae63fa1f552cef99ad8aab3271b998376983d94cb66c111eeac921e8dd5a6b87654eea2421726ef314da69d7d))))
(pk 9 33 0x27c7985bc977b360a06a5e700d9f79904143aebb5e81e351f58e338672477112e90c4f89359679a251420976d4f92a757617e2ce2cf61fa879f34e8109b2eac3cc09e45dae3d8cb65f30981bff82909dc9acdcd743bae0080594f3c91a829350d455ce271f26ba98cbab0ba8834f60b3cd3a965fc865a6b26a3cf663849dc5e0bd0d243c96af9f3aeb9e444df992eba5051ad58dde7fd0cf31b08514d58c1a32135677050279de64bc4ab2a39d75eac92bfb2c251d0f50cf315178f2cc45b41f9a1b3c9793c2f6fc145abf9e6790d4b0d41631d9a3c679e772598f2cab61cb57902d4525997f35cf9c66927fef32aca8e3f3bf9ffdd738ceb29965cf9d3a5d5d75fc48f90d66c262d2745e0a33128679ab9ae371ec3706e6d15bd842412325d0dbda090e05f7781749a882a8375ceef4f0c96af47b021046e5d1ff21350cd963c66bae1bff81af325a3)))))))
(br 120
(pk 0 0 0x0)
(br 134
(br 174
(br 90
(br 118
(pk 8 25 0x3be30870c92e36b52649d8773d12eaacc6a74880897322335f140637278b5097acb754a24214a27233dbf45ce1cce70a6f9c947c9949e1e9745a7b558d8372ac99a1a881ab8679973b582d5674774bc2b992fe5a6bb182d9e8d3b99caecd09ee4cebb51657e373aacee13432ea457a024bc2adb0706e185c75e851dcfe7fe0294461610a3053baaea954958d9768041fac7b4ae393b)
(pk 9 31 0x368195b22da373998ec87559dde4858a0e1b8547c9f8e732b7c26c657ed791fc0ccfe625a78374e0c82c674e845c072ef66dcec6571cb7cf70b82e4580386e77564d9e39517b92c3e46141a3d95c19f3cbdea6deef19a1b0e0d0f81aba45905b0b01aac87d5ec3dfbbddd04bb330f8ef0abe73baaef87e930ba8682ad5398b7bccff9b19095e7befd1555cee765273e0b80908f63e2b8305de2cec4c3b0f8186e0d0121679dc29563b3902c1703211921f5da0b8187c1a1bb3157a9ee8e95e514ccbf47632a72b0ec2b36771ca5866d94ce0a3909baa32d02e6b9ef9c33a741ab67280dab510557289cbe60185394375e9bdf323db1a05d498bafe3f834b55e9bc3f0ccb4454675acf05ee5b64f05dca438b4e77b082cd22ea6f0d8280ab86649aac970675d935cb3d22cdeeadb168169559fc91b3a33578f777199919af22ea75c8b495ce01332373a1c66360dbdce75794ecf338c7bd73a22d3288caecde5c71905635eed0b5b42e7b19331cb8c17eac8779d6b6ad3610d8fe65bb6b))
(br 84
(br 110
(pk 7 17 0x652577558d515fc564b0ceba3285e133797e99ed19c780e33b75109867b79c962b55023905b1a02d700b8aa852a8085b4db151e4f0b599dc5c0a070985cf65b84c06a99d587b2d551f2a87d9a8f567255385e4f77e8590390e1399a1)
(pk 9 26 0x660435d686e7700e0a4f8fe20b409eec7f32746725d38138de34df661bf68e4f6f9a9cce18d8f6a4c19453a338b56b9dea9275cd753b516164ee47b28bcc65abd01f9706c571c088b17a69cb1e2ba789a944f09c65728dc148f7705ea4c53aee5cddf4e09cae5d06e9dd60bc01eef79634e8ce1b539dc3713ae693afd788f35b97ad77eab60643934e5164139841b91f93f107e80e934c2395bef9448f1b86fd3b293d6e4b67e6406d777e8965dc877bc9aad8d6e5cbc012d56b26cb5eb9ccc0c67e6010b5f7394856e4b09c553ea6d3a276b60e17ed01a8b682f33af4969d3356fe538ec30c96ad8b94986b2bd263896bbb3dddf7f2aeb67166337b16133867c9a34e50b8f8e2d60138b59c5959f92cf62dcb6a82743dfc23cb6fe9e6f4680e8f3795719c6b64b3d9356a1acca4f5502c6a73dd1a2da6c8fc518aca64c6e2aa713390ec9a347c02c620bba1fcc5699426e70272ab607510d9358a4a32c6f98ce2b66715386c9a37ea5ea9b46bab2773ab4f7195fceb0086ccf5733eddd3ae5de4307154b7ed355609d6ead5a8967d8bbdb142b8bd991e9e3ee5a721cb54ee7ba9b6282b7b897f1f3b))
(br 72
(br 210
(pk 8 29 0x1bc1ac0dfdc58c5601a287c7af46ba715c4d5424f9e8210e2d02c54b1099c29e8e3137a99eb50b4ce32cc2b98ead6071f2580dec33b3cb515b4582d56619813f8cd66333380b67710fff8ac9e55864b7b84fc6338bc7d90b89ee363f8343ecd35a8e4c0235d13907ce24b67f5477178e4ec39288e4954ed73a0edde349166d81c5a964d25ddde1cbe6822adb7902fb8d9290e136307e8976eeef194778caadfdc3b65e3c56ddcfe3e60429f77b8ea3b20bc95f550f661546d44155b2ebbde8b786f66592092d3aeef515ebec18cccbc461c1999f76f8d2fe772ab28bc5fdf38f00b35b6adbde271fd3082b1b881b5ed)
(pk 9 36 0x4303812e8ef3a33b7eab89b519615e956885b8c370b8293c870b598828f0f559d22c6c55e96155be64f054d1bfbbc1a43a7009cad665ea22ce233e6c771788decaa5bb40e1b81b891b34fbe4c47dde1699d3a03b8d11523ce41b80b3198b7363b868674f3e7b623f6c889ef76294428d64f0ddf3168340cf7c6717cd44586751396f41368c794719ee51667b034385aaac74e333efb51e2f145ac7efe0b6a97fa75587d1e260b6e58ac66799dc57a33f2ac90ddccbad5932a0b658485dde4a15d047799b8b18ccca2d4655c782adf68634a5ab762a459a0a664f7b867cd8973a550b48fecba584dac6cbf98f6277f135f34391e16e31f1b51a187d9f936889a0acf66ef993cee015fc2cb361be29d43dac132d5961dec9ae4f721d458ce2374ed3f53691904ccf6cd93c373285cdb566b7cc1a1f038d2ac67f6e1378b4f42ceab27e6dfb1fcaacc17bd0b5bc67c44b1f1ca09561477a28d144aeee2f3b))
(br 102
(pk 9 30 0x35f148b0d7c5b6f79afd55b5505b9e334ce303550cd11519a5849e0a7290ea3d46696df38f02336ef0c2d949b88155bf8e20545498340d199a43a58a2a6caf15659ec5a9f7cc873257057b9f6104c8091a9b37ae60d56f8b340744ce19d4446659f8292cd60e712f51f54ec03a89accf3588706d12be332538995bf2863dcec979317f2d0ce7543c78eccd294410e6d3d132aad3ef995d5b288693c8cf6671bc89e6705256da1832466764cdeb982bdecfc7bf543db602f27280267ad98d0e6b2d0b4041c4f4b0b4eee467815e81c96a2a766aac76fb034c2c98ce7bbb944c633994790aad4e662e8d0e5d952954b4a203aab2bb33792dafe7125b5fd544e2bae85a670b4fbb582810abc59b182aac846604274e72e2d25056dae4047613a1ebf90e1a5525b070b)
(br 78
(pk 9 26 0x2fe0ce5b456f4436273dd59d9b33719b52a442e7531addca170f598e51641382e2730a682e2513c6858cb81c37ab01465026616438d64e074c21bd682557137696b34cc177b36a318b1b93f278e7da0e5b994375de7391a1ef896440bb2d58e63c5fd5b1e0b4886c7f5103828ad65028418d35ce865a751b92c72ab13a34842f4e5b85e8d6d0f5be0ca76f3ff630db35444b1fc088c4339746057adb792d5595e2f4825aee72e2d3d89756e7215a85fd6155ab5dc2ed0afdaf72932d5ba0a894566c43ca2c0bc9b55d5aab1d82a3d9872e8c035b5ff6829aebd47aacaf4d88ce4b90f76ead68b5c92f513611cc32b44e4fd5656bba2d9574db3594011b3332d399f81c7f2123c7f664b231c82a782d03a436605a7ae40bce3b4e8e6344c2770f5499184ca22d45bfb58d3a0ea82e0356db86c7f02e8894ca078f2c21a56a3d7a6f0b8021691231fc2eebd7a478bc370382b19bdec36d612c085e80b79f9ee650ef06fee6f25d509b1ed1fc1343803b5995b4995beef358354e8d031adcbf3)
(pk 8 33 0x203661eeaa2a677500c5e66b31ef55f332e328808d8587185f8a6475328dd30ae603b7569d5d633cf1fc67ab8bc33f933c4c565a0dcb90617a781d75a270de36fbabe6655cdac32720d8a236cc0c270d04d2cc6f7b3456a2516b7519c0e7bb899859d473ffeccb59b515c9ee9eb3d9a07268584c6bcfcb0a4592f15d0e6f06b14960a033ac2c9ee1b8bc6b3905f7a16a58667af4b72fe2f259ac3ff12fd2d7bddc6531b58b5e04ae5d039dc964f1cce8ca7707bc30b2d35c1a9d09c658a328ce325031701ef106c3f96d535cb7ab19868cfdf4ea8f38590cd96e643130b1dfa8e21a6710e0df38d))))))
(br 180
(br 102
(br 95
(pk 7 18 0xd633cdc6571ae18aa98d79e66d589738b5b78966cb7a19746133c8f4b0c2bfae5ec27904270366aa0ac4cff983d4f3d9368b7110dc919d6a2156267be6ae51a6c9625e2990a93d726b9f3ecab6603c29d8e30d967592e6dd164c558a3b073375504d89b23727d1d67eab7b030ef9eabf98141e073ff5503be6dff133e19d65fc0c05cf7b0dd2c4b3b2d)
(pk 9 33 0x4b83cf19d54264b2795e7b216256ce2dfb3f2eb7d0dc24aab35bee4b334bc1c14ae35bdf728f21d47ecdfa4b66f5dafe627b25b26aa27d9893dcae0483bc8965a5594f98c68e2cdb5e5593d92d93553dcae8447a103aa84a53ed5724daf64c8627d8471fb51552c22ce16dc843b2073338f97b0859cca9138cf98826a89ccb5d0b44ccb63b5f39e07106e4fa35d1ab234ce167139766c992f35c37036c8c95c96530884e9c060f1ac7b71090c8f79e0ceb66729198866e7b3716da3cf7557df2d94f22c6230b458447b98b6c149ea779336458614388242f34d94efbdc99b3e1ecc98b373399eab2332e1844dbcb9753b88679f67efb2d37e338821c60632c77dcf0822d6130933328d66e19ad996c8a62d90ce7e0725e4a86cff9871d921cb5c2cd0b63da282c03a54f882c55556538d12f7ccce4b6303ddc6b8fbbf9909b6c95b5664b35e2ca6cb7081cf17b2f355c635ef0f6ae111965932ecf0b3b88cefb667cddd1ea2337cf1a182ce71f9becee4b5d3b))
(br 96
(pk 8 29 0x2e25729b9d324ab97971c964d0960264c4220c62eb4f922cfc3643be01664166ae59b7925bee7ba1e112505b72684819d792259d6df07004b7c57cc51ad555b935f335e06759ee65e4949d4b5cb5c4ed1016b07ea7ca2bd026bae4eb194420366516b02128e86e64184f9b311198373297187bd133039aecfdc2670964204870092eedf73dc2206bd1269115a74674f233ae16091ee0f771dc779f19738eed73dc3718ec92c05024a5fa4f316de21d3eeb2aa7d9e2b663ac180e9b2d01e6f80e4b07aa813b9ee4a31792d15e167584456189e038c594cb442ccd93216a689b3e48bf98b083022fe06743222262793a67e297f4b25337073ac87771686ccc4f33813f1315521c2cfb998d)
(br 84
(br 158
(pk 5 7 0xa0701c1e378333057b1662201e3e74074d)
(pk 9 34 0x1f3bf9885a82f6533ad73536659f848638d9830abf3e12d572cf2566846f48735a7db2316f01e4c323627e28281d1e038d18c44deaa0abd19e892c70b8fcd72db6293f635eb3f3792c9e7b822d73a37c3319e5553f1a0772e338ad459e4a16089d97f0c8bfa08db6155710590ed9389ca03db7f29f215696155b3f25b644f1e7904e6c31e56058cfd8eb3e78a2a629d4faade50d4494168f110c9d62d37853ec6f6ca7e3dace121877c29f6580f9659873fcc44180d2c1b2d1345ae510c45f4ad7b67e5ec3db27cc6b96a1ea24a8607aa1684e160db5896ffdbf9723c9655993ff6f5369d4f85a32764d8b725993acb7258b63c9d4ff125628c42db2ca041d80f54309953a09d55ca26d3e33cd04ed731388d7aa0f02910b4cb18e31e144d01e27bd009c25fc1c56ab192882f70967e8794db2adc037a0a03e35734e999ac180d930b23257a2daab184889bf6887556368a621b6297f7b93f7cc9efb9bc24558381ef993f41007881d0f2c24f5584c784d67ed3acb59b388d6de0b4a6d3380f16aae7e0103f64da222698a0d2c11104d60fdeefe2ab03cda0db205e29880d5e034d8d1c4b5f36577))
(br 90
(pk 9 29 0x169a603f28454f3566b849c30cabefd34f649f2162a78f2aa8ee595c92af557dde70b780c079de70bdc13385b7dc07079bc84eb35c7bad4b01aac9664860d83cdff300fe125c5b3b8280544164b516cee6f6b28aae34e77a45aaa30d6c56faac059a2d82c26868e9dc6d6646d946892b7f336a6825bc144455da3315b394cc23b42cab1ab93e6f727e554bc55da5a047ee6467ce169d80e77078aa9a36d84477a22a584dbe56eaceb193aa36bd01fb255fcd9a91358cc4411467701e89ef4a6ddb27e2a32040383f14dfc602622048cf79693f3dd1a91196cbeede01ea95b16bb927256cb9cae169eff31ddac225684cd140e0c776cfccda22b9fdcfbb69acb503c36c58d01d984623be3784426f999c88d67b559342e2d87bbc968c86d458a09d9be64a24599ce87f31165412ac0e3af692ccf2d1951934146e23195e9740f02c45546b650512d08975666ddc01ddd5787e612d3cc75626a2435ca88281e46b304da2b5c546f6b2336bd9b5ce6b378ce33220c46b7b7c8c6eaf)
(br 112
(pk 6 18 0x2ac281d559b25aad22574f82eadb849080384c332a786db4672155bdb18f64d463db598d7f569aecfcba124246cf5155b6898168677d90ce079d01db237)
(br 110
(pk 6 14 0x7b329355b09a45ed12c84f72ea304ee504bda0e03b161ec1eb47b3b5360a5a16836053c2d4b62793e5bb20766a28d5fc369109c7bda7282b1a75ac7b6f)
(pk 9 36 0x19fb1b851aace4bccfe61b9d64b245948d3093c5fc3bdfcb41c840c01bf8ec36cd9ae9f32f39cba548b1de2d80f9a5fee59e7de888726a6d3ac610fe6232d536e3815e827adc37db35e53ecb2eb26423168c541ef3bee5abe6bd07027024d95e122e8511c89cb97a67b2f8e87f32bb7c3fec592c8ddcf991bc94c02258ffa1b9c1cf9c8896c5b275ebd96e274e9dc18f9b356cf64b4ea9b6513701fdc9165231952c545a97ed03b89d8c4bd5b12420a668df984ccd09c0ed3ac8c9e23540cfedddcda0cdf43b936c5a0a3648f3846ab4fe64fc372325a890d9a749e8d1dbdc6d3bfcd1d3292b946d069849e654399a338080cbd3b9c2e709c6d3f98088ae3ab6b984c0686f6184b733910df68cc1c07a2439552d1a0f0cfe6d6468476433f2bb192743f999a26c1a6ac95edbda5b99c9f8aa4325ed21c0b6cb4aa8cb9b58cfc83f37dc77aa8b62adb6321c8c0f3dd1d113ee0b440790e4bd9019cad91d81ef9c6a44073a0e562c0f063700a7b7814021db32baad8d3a1dc0fecbaab6f80cdf02cf6844b5aa559dfe6233b9f311bd3682bdc0ac6870b58e6136b9407d94d)))))))
(br 160
(pk 7 24 0x4e4147ec998cecb5fd938cb953b82b2609c6847e66357883440c235642c71d90d3e6ab38bbfd8e2cd9e0d0501a076784efa7ccb409d68d255fc2fff332e537d2bd96d97b19eb419d58a81de415f41ab97d95e7719ca67b65ae89f02d59d6fa077d9dd5a728342257a6e4b0398b6bb4f8a81d7f7d1f7e6111962336c97413aff1e1725b51607a88cd5)
(br 102
(br 198
(pk 8 22 0x19e16cb1e2f8c69560e2acfdbe059c818c94d0c8cd301c176b6231ed48b71a03bf8c42cc6de31ad01c4c62ca0bc7813474b5abf20cd583ca71bdad1ac9068c91a0fc688070367d101d18b5be3701a885a0751209751a34ce5591cf87957c6129ff984216eb1c40e6251f2719f68b8d66ca6797138839680a355612653dc178b2c93cb08353e5d2986f1e2bb7fe635fbc670730799b8ceb77)
(br 204
(pk 8 26 0x142859e2ad6a669dfc24af00fffb8b2ffda9ffdcf898b2f10e0796ab96c91b885aee370e44162c6de3b8ce5ff01cb54b2896ad719e39e28d5fc64ccc55c7714dac18284e82d80b7d4eed4b9ad092301f2f47877b26896afb75843c4039bc2e8de2bfb5f90c81a345a5d131932d1ff891ad1b446b578ce7957234378994eb65b2f2eaa98858d14071243c404671c9ae75989767ce21699dec19dc21243bca7d9e7764c25772bb3761c059e1307feff3e665a391b2af8d31b5f135c9663f3)
(pk 9 37 0x1e40e125d7d94c35f8b5584c225de57908ab16892b26b91ad0e5d09e27702cb4f73cc691b7f2ff3e10f151aa51fbffc8d6b8418d7b19fffb13888204a6dfb3f66df6ad6335fe616835a08ab1593c42689ee9f1cafe11317dbac35cdaf6bc602415fc24c8f9e7a884d5c32071b802ee0b4601c7163672a2fe77f69ab48ca7420d05fffc4c4071ba89ae57338ab772351b88ca9b6790e6619010b8354e18a1d0c542e4baed9ed619e2010782fe4de0093f323acc42426585e73466313213438a79255e78e264141e6fc6331919c6a1e02cfc43e4dde79e263078a8dc0529332975509b8a9c0d4b7fa23b9499907234cc654d84d9e072d00eaaeff315e42f629f34f25a31a6c1a46fccbf8399c188caac7722a5364a18e4969f03c2ead3ac26ab21c4647c6aaddd37)))
(br 96
(br 155
(pk 6 20 0x1456e17bec5ab97090f167ee16c86e1b0cf38372d310581fbe0dc5938be85aee28ef9f51d15cb38cf8af9e1be678ae42f16a356e5be79f416774fe6e036799fc51a9f3fe4f86ed7)
(br 198
(pk 8 29 0x2ad5c840303dc44d5609359ee079d10b2d100f558366e1777e96a3f522df5581e12060143d128a8d168e4a39e6fdfcca4f43488abcb5c09cbf8bc18e5be4d7cd0ccacb8050c2de2cab37c2e17b36cf7929a1d1c918c095c0e8d3367b2c9977966d96537cc9a29342ab1378b09ad02d8d1a1a017efd59ef8c16ace6b03818b4a31a2b40eaeed9e87726f93a61c1d11b8c685d65ca1834667c3782d8c865bff97596cdb3c8d570dc9f024fb17cc9a55b5ca6cdceb77)
(br 192
(pk 8 26 0x32417db85d9fa3a6b152bf193426395766b373267cf23932c260bb72bd9ad72981cf2b78d04dd606f10085c94f708b341a179d6b91c9ac2456189a10adcc8260f7902cdc0e0d3ac07e22a126b05dc42b90719ee65e55c442eb5ccc8a7b631125586b14620ef2bd0601e6b6581860bc366b0b0c8356a5b86d7f3adc4d60b65a205f6e1b21db23fe535cc0e650301f880e044dcdc09e33e62cd95ceb7cddce7679dc6e512accdb2f317d93426ab2983015c86cc945ee1cc027263468cf1267db99356036b84db29f32cdd68adab0d9891dc608b38b1565b3f1b94516e64cf1b8e55c9e469eeb7557706e0e468e7c9c56e1275b9cae5d310993d72390b9d)
(pk 8 25 0x712586e32133accfc32c5dab3dc237e2866fecbc7dcd783c3203d8ae6aabd10e045e04c5e6fbb12f9154c4ca3aeb188398c0556ed5c2e2075e81eee6286e17a5812572985edb3dc499dde5ef6231bd8da2378587844ad617622cb5e625cc5e70a58955c4bb9489900becae0f1f313bdc5bf15584cae4f793b8e65133784f72b93de4ac35e0e3af34944b6c87114f70b98865e36eab0993d7266f928b5aa95c966f03c6ce80f1095c2f21d6ee5dc7795d9accf0591be3713779e5d635b9c870ba1bb56481e17add4c1a0705e34c77b4522cb663ac26cf2d))))
(br 90
(br 186
(br 118
(pk 8 26 0x6f8c56632ad84dc2190a8d1692f3ca20e3bab8c91bd859644e5d0e6cbcf655f93ee0ebd0115d987a09d9418bacf45a2d5404a2ccabf3be6f97b46ecc3c89875e8dc25a3550dddf6842641412cbccf68b4399acca514f6ad27ae4071693d8be4ab7bce0abbb3686e75e84c9e2d038968d8a979be569ddf442556df3517dab8e260f318caed545d89559fcf74692d8b3a03b24559e67)
(pk 9 30 0x73ab8cb44d6db4291629bc5a0a07106e408d12b9bc39af58cf624097b0e68d2b9afc9e63a3584ce93c7b358f6963212ca453aaa53e1191ed2c0fb4dfdc8dbe58e931946bf346ac2ac1c22f9b19ee1704545ad04a97522cdb349f8ac533d9950b6858a16e37cc209937bc88828735e9ac420e2fd35ce8cb1d0122282516b2a027e16fae5f3088281f69acba5347412cf9d0ded60a07a3564ea7c5b19c126f0555770caf26633a192c75ed3bb14329e6f111adec9f9441c5abd051b82201e74ee8208b949e0a2d5e80ef65321c6746046342e2d6288f18281e338684ba312e7404ead055c656fa757b44ab2307105ac570d19dce5ef905c91ace70dcdfa2bd045ddbf66d8c9e6b0a21f255413683be6698eba2f241279adae2d37c34de0c92f46ac7bc91500fa23df384bd143aa1911468f7e49e8e6bd13d2c4c35834df449e2d3d8641d1944ceaf))
(pk 8 29 0xda8c24974f9094c2ed373bc5af257e30daf40f55275ec26168cf6a894d543f42f038af3d84a7c57259bab3a1866eda2f64b454362b9de4212a4d54afa28c6b6d1caa84c0674869e2691bb8f2f63dffc578afffc3406d5aa9dde4d6ca2099c1784cf686ae0109039acab572165eb93e8a95744179d288fd5e83467e708a0e46bdb56a2558bfff04d5c6bd67679567b5328868577d4eab395ef3cecdd0eb40bdb24d572308c5e2abfb140f3a339dc6e36f09dc08ed46b5dcef274e59b93e1fbcebd0e54caf4319c1bf30af1b84a7c55a677437093544a6aaa4c0eeb))
(pk 8 30 0x7f25b3d9a3382674ee6b117964cf6b999494331a2d03a8b681c9f92f5ca457a2f15c1e2d358293c17bb9569b013a22d3b92c5e4a04c60a2239d545e2d33a748d6f81e7911e215d44a23717a9b35866f5c53ac525bc92b287b9dea90e11759b53a11b980f0d7cead64ed321c04c81c1496179dfe77f1ad3a2e5368d7cdbcc69dab3849642a20e76e175fc2c9adc73dae65fea93caa076d37bb8de670a811ffcafdf0380f7b3785956dc7e2190ff540eeb2746e659844afec9c9f95cd67b93c871fca6ed5bf66c0713335cc17bd82caa93f3ad1d2bdc4ee0bcb7195407efd100e2d1799c56b8d59d1b6a82f32677a21d7a5fae27b99a527426a24b012981d2cf560bfe655630a377e2b4c2e45)))))))
(br 174
(br 146
(pk 9 27 0x19a9c97af4b5ecd2125a1e79b1dfc362b9ca34cce39c74f43c36cd6da354e67d50c01eadf5386edb33c96ee1444014bd96dc4875218ef61e661a19e65dc85e4563925a1b6c1abd03a345a8f0d99dcc9d478640b29bc56d39376fed0cf772bbfc545adb4787790ec6da33bd56b24a71b71351efcf2933e7c0c5556df64dd443996853d258ae30050ecfcb621d9b4bc65a3eedb652c9a1bc8ae058c726a15f1808a94dbe4bdbbc8f152e4083867bb87348909eecdc78e5d59ac6366dc68cb632b35cb8b47392df7533d0eae024b2903661dcb5becd7912f528619392ec6cc6968d0db355743297925b35a8cd8abc5b3725d725343c9ccdf53ea3466f3d5c04ebbfc4cfccfe22ab76ff5e3e00e3e5a3f99622576d94c7266a7068ccb9cb15e5a19333915c60ce39d3df1a6f9dccae7da6d33350d57f5e8354e3946b9d3b730ae6a32738dc414b35c57c60dc5733968b646c32bc560d5d7ab64d0f57f1b80f3a65c33af57a7f69c47c16b3e5368a67812d658ca7325c0f73d5c029f669eecb15c339dd79e504aee29fda6f92d9b35ca69eb45578abbc7b1)
(br 119
(pk 3 6 0x75835734eb8ec617)
(br 118
(br 90
(pk 8 22 0x3af45b3d87c838d9b432798cb45fcb63c4f6d66d0e4d23c145ada162bdd623f3d5c8f3ac573af187c8d98ee65c78a838e44381f47bbb7c9b9e0e6965ff9c8fbd10e5725eab26362d4d9d6663905324fc32679ef8c54ae0b1cb6ce804cf2e59ee710e0cefb5e0365b41320b0c796f3d985153f10542d9ef9e5ab9c547bad782da2c7267b34b9b5e41db4e60dc0d9eae861af21c038d4e771b06c28fb86e8b69e84f9a49d0d22ffc46ccdb4a05025af10e166531995eed369983e549879c870583d1)
(pk 9 32 0x9df7729d64dd921bb6728de8371b2784389d1a1e110f9b594bb9d00a89452ea3a5303a1e26abc78ae53f1c2203ad9c3e13cc212cba06da9a1fa4cc615c68c96cf034d7937793701f3928377a635da7446364a4fe38da13dfd9813d3af7371b7c76504e67e332ab864a20d8cd84eb66e4a62ddc19e3875c022235dbc09d9394cba469a0dc6d0ca2cc940e0eb9b09de3c29a7169ee4f19634e80e8616ce6f089dc6cf4e1b2b93cee070113cc23afbf9d6ab37bd85906e3ef6aad1fc70d9bf7fca2bb27e6315e892f64810531b303928f821c0b6d10392c99aed1e9d3610dc3eb49d0163511dc3e27ab7652bbc2d9aeefd05a28f38f8c1f7b23cbb0d81259dad33f54edf511672e678d8475fb78f7c96d9b73a6afe4dc471e164eb09b336511ce9dc2ca28f7d91e192b829281cce885765da4b35aebc65cd8270eb9761f48b3ac9fb6705257d84719b57a024f1c9bc96749d1641bab69c7b6c26d331b05b8b))
(br 110
(br 90
(pk 8 21 0x37f6b3d0dc4975cc4b2e7be21f698b569379cf67bbc8e4464f9128ae24f089e64a5792c95bebcb9f913c361b32891951ce2a47ef9d06eea670de5b745726ddf2bc5ff8e6c7ba1c22ace7d1c95af65d7590ca2eb49d73362e4d19d26db21a78346684a3be7bdae7764aad5ca72b96827ef137796ac9585b6783487663e3af1edd6462e798871640d01cf19a500f38cc7c43929ee772b95eb9e2232dc6194f7da02ace1f36c693caceaf09635b457c4db2d0680deb60d5cfca34f71eeca3dc5a3e30806a5e5b1973c45bad90f3dc61da0f9685b1a4ffb801ada44f743f6c4f75a74021ab9b67669459b7bc9ed16b5e8d15a1c438f748ed658acca5793efe56d733695d51643a1e11567158048c0396650f9e435472db38f)
(pk 9 23 0x514623eaab738d4eb13d9125b136cd9bc4bb6357d9b60572466b85767ef23d72eb31887575fd9e56c332fde6b94ae57314c79bfce01ea21d189c1bcebd86c23663313a7ab737795d22c2cb6a74522732e4b5c81c2ca73468e8a95d0cdb0a1bd1144cd1948085937781c39b373088c6790e8c5152d95e88930e69f651e6a29f4f5d6e75cc2185b9b75b375e2acf5c8ad514551ab9217909d4b681dcefb377a7475ab5e4fae767936894479e7510fd25964b3b99737715acd1f1a700e318dcf4ee6bfe42436c2572e93c5a57d3ae651e726e8fd9c653276fa9b233da1e38e6c4e02cd4f95b4f8273572e21e3086b3eb4df28adb1710c96a22d2953a7c2f9b28d6a9beacc10e28bc4eb55dcce213e6a9b75e09cab653537e8b35c86ca6cca9f031e016f11e9f02eebf866ca5d05488092d0f21d9ead94a7cdebfa506655b62d48b7d9cabff1071478e31f))
(br 158
(br 102
(pk 8 20 0xc54dab58cd44264a44f8d38869c6f4143f549ab4d5978eb75ec48d4901bcd9f882fa334f72e889646b10563c998dbc1e6ad3ea192d73a2656287b6df64b9a66a199ecfcfacde8b7cba3633d893c6a7d3d96bc3992cba1aa52bc5a1bbf80df679838cba22d3115c1aacba9ea18d4960702511ef3c47dccd496525a81fc86a072bc32989908ddb971c6ec5cbb63438949b31810c968ad1af152666e7e7d8f1575ae23601d18d77)
(br 70
(pk 7 26 0x8f21f3771559749f95c1ec7a75bd220acd8b5c60d1758d452cc6cca2222d00fe634daaf6298429b635acf0bb8b362d01d394cd94c9dbefb43d56cfd7a6a18c081e9d1e5d72e26df65795be4df3acd462ca9a07a2d1d7441ed6a345af3aacbac462355458eb416c9bb7ce2d0f13bb8cb7f)
(pk 9 27 0xcd8e5bf897c3c8cf35a25e3b370d5942e045b6ecae2b3996da34876da26fa788727ce8225cdb7b5ca7b866fe6d396f433a2cbd0562c17a72e6df5e9a8b4e39b5d66d4a05514b190ca78653f034b4da8f1b128b9ca2aec64d82f5ca3d75e46ab6f8d4588d67620440ec6edbfe56c224ef37aec4db9725b6b3ae074729a80bc91baf559f58aec0ec93dca4631a32a4c5abdb6bb0843f247689455ce3b2ab38aeaf6239559cd69b11a2d3b0a8b699588c2eac8716c93e8a75d894b3f511c5b273765ee5ceeb09b46a1116a64a5453a08cb3b3f48b527731c5ce4e8977765974e52befafe71493e844b09beebdcf926fa355b171d49ece73aadbe5594b392d4dafea26fa53c88994d3ae1fa46a4e1e369bceb27e29d70ef6691d79d559b3c8b319059a4f5a8dee52bc1deee26ac211623ddcc5fd8b6c3c598f0a31e46ab3da35be47b6abb17bca462df3505c2b6c6788e699a0e717386ae70687a933d93db6f3731dde5fc45c689edb7c7008d6f41d7c5ce46cf6231c9526eac86b3)))
(pk 6 18 0x5114db6cc669e5fcc93e5aebca330815cca20cebee61fa1670c27729e6c05309240d455632924309dd9e075a16cf9a8a6025cc0cd4f79315c536ff12bfefb01b377b1ae3))))))
(br 102
(br 146
(pk 9 33 0x3181ab97792a3d3d3ccebbf094cfc9a9337e49ecab21facd2fde2d0da79398b7ed9c4997b16cdc04fa064ddbfc43ceafc872c9cfffaabcf2ab6b95a57d6c56bcd5dc99e2592bb2ccbcbaf47b7e75129e98ce55b2fd09be6fe492a357325ecf325052cdf2156afe6fbda3de59a524a128d35d5621cf37e1ed2f1b36d367edf35cde0cfa86373a818ff90ab53d1c9d73c37559aeada197ec92a56ccdb2f3fe016bb379f0c6b519b7ec68667c6ab94f531dcbc87fd9a4acd94b3762cea045abe86a5457fdbbc53bec07ab1aad87796fae78b673ab7ab6ebc7dc9b70273c67b1c1abd054fb6c4d94bdfc4135acfd7270db85a1b5e25c9dc29f64ab73cd7152b72f3224e2a4cf66d7e5be7f7f3883a19c7c9c77cdf64ebf94ab4d767ecb8f0d8e25a0433712adb4da2e795cd72eb2d9fbcab4fa86b71b822073165b3dd8767e6cdb88a26def25016fae5b61b43cd3272bbb52ebedc2d368acfd72f2cdd966ba3a7d3367d5ba732b9749716b7cd733f2ca5a2f556a186c0e0257a98fbe20cea575b95e6ba7d9635df8af4b12cbf64d9fb45254f8a9481bab8d589627f72f2712d29d48ae377)
(br 158
(pk 9 34 0x3b5660139e8d7dbdb325e5286ae9cd72bf9285f9a6682d8ee206b98d4432d48279aad721ae78b46697053ebee688b156daec57c7b34f31aae791216e30bd88cd8dc9882330b5c9565796892dde3572ea6dc417b8a18325e044785cdb2d43572580ea9d760652de3324a3d7e25cf32d5a612e201e36fbaf7132c4bd9939e62c89b7bd73478c5f4c8db68bc45a35f721c7fc041c172bb171da675b7fc4d767e4965adc628d56b95fc098d7d21c6295cba9df61f588192fc88679a2db1152b845935fc875a948c4545ab1f199e256f65c464a2f1ffe793995b4ba1c9795c08237d18e12cd22c5735580b6ccb09f2c3b3f7d9e665c2a0c5ff32d9b059972bd49bb561d9fbed0dc5d6016f5f98c6ff8b370135cf304be8192cae48b75b15ccc833479251d65a19546b370bc49b168b37875b1333cd7ef2a6c3ad9ed8082e9652438387fc0d03836d92cf37901dd6cb7da935b8099735a2148395696df10454c82f26c570b12b786c178115c564b75596944eb2b8aa5cdf37d889b64e7981c690ccf6f0bde44817991694bce377)
(br 166
(pk 8 27 0xdf08dbe3344970393c5ac6049b80266cdae60769a985ead24b2c5592e2f2cf061e73f348f4603ef85e66e35cce31a571c7cd580e54066aee716f92e65c9ba3435075a80ea6c24cc36df2ec2fc6c71b35a3ef12123449a24b0718f9b85864164a02cb46aba1e691b8b65c7037d9c5b4dbe31dc6ec0e75f5b14b294c65357b23cc65a173dca51a538053f42efb31c2c029bb78c612b982fbf4d957fc65b3c87298d0b9b295760602de094680bb8ad83dfcfb05b3724524b3cb35cd4d8b576c986c640594bb0335324043bc85a294a34eecdafe0765a45b3d9a37d10b237d6c0262ce2de358f1bf1a9945be2a17679059b095d9dd1e6f5682f8c47a843b3d1a6a6669d6d9b89702015699439f)
(pk 9 29 0x6796cd33ad9b7d81c16eb468c9ee3fef3a25d0cbff891974527788fffdec014375ae67c1ad17d8bff7605875c3af7f673a9a744642d75be8629775164020ad16791a7d1ab93d86726c4434f94634bf0b6ce32df8ab26bb4783d6c2d1f4cbee43a34bf012ec1d1edfbec03e9b37e4fbabddc62ae12891749e2d09cca57098f108da9d7615c4bdebb014793fcd02c1dbc42090ba8e6b8ebb038c99a90eb2fd8b6d73296584403bcd1661682b3c9652cb5cc8a32fb5fcbf8ce8e69180e03bab8b3df747de1c40f452ecf5ff45a9b0b5bc4d9ec18cd8bf1cddd4d9bc36076694569bc86562799bdf675bfd13cefc1962ae6f9e6cd71ca4bf03bac48ba23521fd4a20e6fc9b32788c734de0c777d530d4ad80eb57dae48f25df68d979e62d73c4bf928813edec66eb66e255701aaeba31350d41f104565eeefc9d4d3e92668c4e2cc25d9d11e6a62991baf659f5a69ee4832db57491e624a2365dfd82d8e53657022994bb9bf186d98e8ddc84549797e29d11799e665cd3ecd6797e6f290bf11dc4bde3137b8d1144ae458f7d8ca363575ab))))
(br 180
(br 194
(pk 6 21 0x298d57f11328af63a74f7f36d4782dbf1eca2de405b4f92b266c2a27612c2321771c62c7291af111d38e7f998ff64b)
(br 110
(pk 8 30 0x3281294cc140596dfbbf58decc9a4df6729dd4e072bfecdc1ee43e5f96c917bd32eb36bf46bde4b6bf85c5a0a138972625e8b18bae14372ee73eae6cbe9c63e462cb533779992eb1f79f7c9f39f4e3a3e8cdb6c41c62c94746a5f9227bafe7585d9b6cb9c0e8d0551adb1e8a122c9b1d6dffa9caec57f3ea8e4e23fb11a9277f104fad9ca4b67b8d42e4dc8fd92972e47a3631361be221cf70f23ca54f7329f2cd3ab15bb3f6396f1ffa7e9d6d35b9bd8e2511)
(pk 9 35 0xcf0badddfa79bbbcb56d1a86d9396e0e9f09b95ff4edbab67980b9dbe62015ef634dd4ec6cdbf8c72dbb9e639213253db864086c6a26fa65cd999e396395a070d1a6331d4888c4066a02bf8173764e7999405b65ea75f8a7df5dbe8f364e63ed0c7fb3e98ab62cfcc7996f73e5c52622eb2316e5b9955ff48b03989abbf4f33e81b9c8cbf71d93973174eab602f60af3bc3d7325a1b9cbfda91190b9fe355b8350d98b1c6496da5fddb9721e8c721151014ea9dbcb75fccf33612dfb6cf7352ed0e43cb4725bc332887fdafcb798405b7229767dbfc24859b9ed9ab719c98b7878d94fc71fe39027d5fc4dcadbeb127cc53abff3fcccc074764b7036c42ef29d7d9eceb232ff6efaad96eca53812dcd46398819e6f275a7404bf234f95e5356d373658b0c7e6b094e35138624a32d95fd8ccac7e3f10a4c622b7067d3fccbcd4253ee3928f)))
(br 96
(br 186
(pk 7 28 0x14d449a8db26667e8bc47bf792b8bf1de6f13aa6ccc936fd10d845e277903a3a9a05f8dbcaff8275f2764d686fffda3878416ff1a4845bb2dee6650c9983ae6c2b99bde4ae9d5baec45cef7b89fe75a611a8920bc92f23acefb462f343f199a2205f7f0a39efea5b2519d3781c178237f7132a1e0a6f63bb28b19bfde5161cd47999fa1ab8ee553bf3288d5fe37)
(pk 9 32 0x13789dcff35d9b80ad11ff63e275b3cde62ddaab4d7649fecdc870e9208f1d7a269d60936efd4472661609cbf3365e9137889fe77460bf49377f171fc85fc46b46feef058b2777a742475d68595152679bcb3771c857aae3370b5cb3f76a7735c9fa426ef5e91db866230f1e6b7f98a24a37136e73fd76665d88bc90809bc036ee3b2530a918cdd1bc94d9782c92ebcddebd03aec67b29a5f9086dce8e9d679988bc4ef138d12b8a2c66b85b3736dca4fcc4eb3cd3451e224e3733fc9f1cfe7897ecc2585b9cee127582fc60a3166a6c2433bb9c966b97e25a3ad3fc9d57311b2615302f09433ebafa3f66302c2dc7b38c448c5dca43b89651897fef10ddc54a42f1683825e67126f9036caccff13aca4d792b9e50e6e372dc8e1e0dc0e3548b3fccaa24edbec84db7bb02cdb462333193fc858d76136e4e85e54b92bc74af135e6108dcd57305e934f9d653111c976c9d0beccb9aeae6ff25e497469497e394f5c286cd93f09679e67fb653e8e8a8379d3ff6333295b9ffc4a64ef6bf3df))
(br 90
(br 175
(pk 7 23 0x3ac798bd8c9d277198efe020a051aed9b6de1561dc705630f556417de98e66250d0a94507277c97e2266e7329caf2ad03b898ebd069a6f364eeb319bdc46a4e8bc639dcf62c6e6da18565b387eb36bd08bde5784dda5799ab6110be3193ac1a6f46acedb631149fad9c2cab68d737bc6a1e95ff64e6f2b9d6e2a60c3b9505430b0d8c589)
(br 172
(pk 5 14 0x4f7ff2586c7f09072d41be34b38a84ce9dc178305eab21df1e1cad7282fbf8e41bb3)
(pk 9 30 0x4409349d5fbc995b4ebd9383bed0b64cbf630ad98c86fff3ff9d71c7f34d3576bde23543c2f077e2dff3b4c7fd9b8ee253d38e4cffe74e766edf97456b908d59dab20b5dfff6ddaf0c81157ff9c8fda2d5dce5cf33de745022c92799b1d59561ab9a1a3a4d4b0c8ac9faecba4e8965b258b47d77436b9d116c9db5ed14affbbf49f8358c69c7f5ebb64ce88b1142634f50cad3bf3b7e4dcb1dca82f19e169d1a88995b4145a5d0f5dfaebd939b6cf069b3b3b2de5f3428e9dc32b674e99d58d71784ae43d79c91b3fcdf4af275937b2e5340d86ae370971267ab9bf4b36fcc77178978c074fcd98782444576d859347f659ae9f638ffc2ccddce7d66d72f2371ed5e2ba5ab41ba6b2c84d77993a542f64cf6376366cbacb64e8eb7eb92b9ae87a350c7b4b3cce77166dbf3cd5e437d36bba7c224d1cbac2bbc88a350b8343bd979ec24fb56a65e8045e3502fdb6394cdbb99d679579f5f32fe5a86e7648351b997ce1aae5ed923dd58c9c64d2ed245e7d4882fe1386350d5c1b957e5e610f571d18e5770a1be6542a3cc64eb12f362d65ab417e78dc17d591abbdfbb9ff98db51b56cdb9c9675ce9b6f25fb360d191ff0acea35ce6633573ac63beb27883)))
(pk 7 25 0xaffb4cfa22877bfa740e0aad1aa48eef37da886a776784bdfecd924e572e779d1dd3b7f15fce4ed133c2a22a2e5d4d85eab267b33358e5127afca20e3717e63bac1f6e2da66a79fcf884dbfa8db89acb3db9d7a79924645f7f2feb097f878592feca6dd363f97a337337e6a159d55b8a613af68c71706e0afbf43c7fcd727eb19fe1fa3726e6a4fd6ea2da9d5cc2f6f)))))))))))),
(br 143
(br 162
(br 122
(br 140
(pk 7 23 0x1ef32ad8377e84ee3b7ca6bb26b2714faf2dfaa9118911b4c742ef52af1521ab6d2db7bcdb416fc415780caf467970892dcaed2b64d156498827178f3684aed4d92e32e1150f826e5e4ff7ad7429c98498b1ab65a86cbabb0bbd6f29e279c9e58c86532f91ab5bedf95e9634adcca1)
(pk 9 27 0x3785cb549872cdddec92e6fe7287afb8a8962db734ae9885c27a82f5b0ae18fe1f89e2f47896a4979d4176fcb455931d76d72c9c316e261f92b3f37aec0c174fa09b71ec9e990c4b19d5e5b621de97c72b90bbd58763658be669156dc279892bcc9da69f0c203ed50548af07bd6b4bb6dab6c47d030bc2d7df2f47b43148e0923ef3fc5554de29c66d4bcc6362332ad698242ffa0e74da41bd1d75254f9e6cdd5b669f0d22b94790c87a4f3035ca7a6941198ac2cf58bcc73e5a2dc3f37b348b842f64d8c2dcff681f9bd7e86d55a2c6416eafb81bdb24d960bfbc159a6d93634b0e5effe972634b1cb84ba865fd3def16f0cf7ed259e65d135697f7f9d7262d175a55e367bfc79a63a6d061bfbaab59395e8e9e687cf9effea900f0429c6dfc4552d05fb6c66f6204d935b1d4b5969616e4e16f11498deb6593dc286bdc9755fc2e6f065145df223a0f261489c752dfb7090592e23275135795b9f18cccadfacb4ada9b7318fc69135b95e2f1f3b03f05bde9169fe8f348a33316a1))
(br 118
(pk 7 21 0x3f41550ded8d25f4f3b059a48e396fd93864b9b219a79f72f8932919aa8f9d9f7065a4934ab73e2903fe8af0223818067627b32fb857257a3c970d07d1e027982f18d25a4f4229462fb1b369e8bb862d66b917a5be44dd9ccb23d134c8348e7d3b2a8304f68033b1325b1ae43e499091db89f52068e908b49ffe8915)
(br 110
(pk 9 28 0x709997df65d150de5acd36ea82a44955f097766432c57219fe865936d9d9547e27a45095519b62d121b7d4548c271fd3c829e8be42125150f430fd981f898e47666491519a102013a9bfe74929d4a84a7a2f89a27d3c54721765dd88ffa1f859d321b16106ecec927943e5d90be43ff92215329e5abaff95e3fef16cb2b70d6190ae44984ab58c8cb43548a083273ff864a6cb6be432ecb48d2c022cb58eec720432396f20e848fc463907e465a8e893db2b02af2ff50c04149e6287ec954ac949643d9b1869e505af2928978b0b707a92da47109b7c959b65f538892d50da4f7f62fa7a3ec4d727d3d85bc53ed965b84ec433b2e8cb36cb41d47076b9ea7b0e62b6db88557494474b3e9d4b4472356c5ac3c321b164f9748f7edc5d25a1009835f27b8464d0fd67aebe7fc56cd3ca398379458569670afd1c25a475515b2da64ba6cb7cd983b66ca5f269bcb8b270d3d6ad8840843e529b679319d7c8646245d2a7952993dc99384c1d38403e557d4eed496390ed5f5ba1b4c565a4c3b3766a1c8c98c8e5a0d491f4a7cbda2925bc7c0995017ded)
(br 102
(br 140
(pk 8 29 0x2ebde4b5f64de405eb056d807928273f54da7dbf864b23223c62e91dbf1c80a7d76e164c658cec06970a7482b3724974be0fcf2a4520db602c69e051b05cb9432d7b26e138ff7525db30c8d9b38fc32698fd8729b4a3c5f3da59b3a314c4b57d4a384998d4b7db88264b1b495edf47593a912e23db905bf11f1a59eb1b0121dc8e49263af9a82e5b8fca8660dbf794f96e47d454483f6334d72066415084fc910f67463af538c54c684b7efd12b31a6dcb72a751257826e48473762327bfc4307938620c2485b397c032abbe12ecd446ea4b90593b7c268e8a8ec6a628fe5)
(br 171
(pk 0 0 0x0)
(br 161
(pk 5 18 0x216d969f4792ae43bcbbde4355206d93ca65f73796e665a4fb129cab97)
(br 160
(pk 9 31 0x3044da572bb47a936f2647fdcadd517f4f984e523d0f64062ea597c061fe96e3921de2e20a38bbf62388f5d4b661b065e1a38fc7ffac861fb14f486aff942f86886ba6a1934f09b2c8e5f3243021d52d9f9046a03e3a4fb5312d8272dd9bde5c2cbd1d3e9c226093417bde51d9e95e47c69f0eb0d8cc9e12bfef23259775d9dda898c97794521bae5859cf6b93eb890d727d2ef899abee1416c640f4cd31ef8e1c1365a1a98676c65dc4fa17d4db7d78e15c95ff0329a91962c2fbca390c875f1923ae8cc9edf6e2eabe23d7619e55169e9b7720247633906af58c135fbf968a32192ecd4b71b3eeb086bb3a3cbbaf8095ba6db7a47935520a63c60d6c7355f396c523f148c1d286dfb8a0833eede2957d6bce393cff68a159ffeb07339073eb514bd1b3057a49989835f17eedaa808275b94de0aab790c41af8bec615e9f0b64f45f29536af977ee018f105c4565ef1067d99d4a4c4da6530fc139e826c9de2cff7917d5a1f91c8683f60cefcbaf798bca194c3f3fc416f69834b2d)
(pk 8 23 0x9a1ce643ad53665169e4adfb2cad4da735b842dc30ac92e9f659e6e4675f794d47f80bcbe2cc1692592b2d926f27830d4d14d20def2566fca5479f7b35a582c947a1bc5a2d89357ce47bcb49ecd2dc9f5f3257de5bf9e50a16a90c979737c2216cbbc7fd1e5239168565bf966c974b233caf2398065472cb2923daf19b6fc0ccbce901add99c25792e46cd99b2dbf668aad433bc199bb7e21c97791f8bc66fc0c26cd96a24d7f0b9b5e64ba2a53b631831692de2d0cc6b91c92c5adf69e495ff306eddfaebc8edb474de8f0db1)))))
(br 98
(br 140
(pk 8 25 0x293de9e2b15709f62443230f51c4b90f2fa9d7ec462479eb3e2e959d5915a6db9e5426d292325d3a43d99ec761f8cb493cf5fdaf573062305461765b683f2a295853af27bedcc41a7c2a8e7953cb73b01a13de46643b4b151687bf05ca49e4b43ea25e9c121bcb7e8e924af6093c96d26ddb78b4f4fbfd92e42c60460c315390a42a9b6e4964e87b245d9e854be42df318f)
(br 160
(pk 9 27 0x3aa1a1ec617cbaaf0b77e038eb2c6081365939f72b413eeeb0b7ca2ec35ea3cfebedc7d842bc7a4009d7057ba5bf475f63a96abdfdc90fd7643f6453ec25df15846f71c5c34fd9c7172d475ec262fe9e63610b6755de01a5e59f67212602f582b850d5e8e82bc171f8993ec262bb4f056362b60d7a4d0bacdc3c0faa3dfdc904e2e268fc2de23bcea2e4b55f9790d9fe4b12b5eb8e8f6cbd85dfa5de0e956b0e3edec25bd79f6c59a53bc5de94371d1ea4dff087fcebf0576af176cb17d87d2c97f534d934ac2e13164b0e1b3f9a4cb8fc1fbccebf889875a3d83a597b88685f4305d0d047bd221fbdfd268fd8c6442d9c5b656f2849beef7a3a216c52ccb4f2b68b5d669cfc0486d2728e6d290fcc9c19f31a18046f4f56c0cb40376e1384076972e1326956d876d8933277f1fd0f33f4de1649ac13ab8afebb0b24df7835bbd9097a6ab426bd75e39ef475238e3d3efa8bed97093cdeebdb665d762e0db7)
(pk 9 26 0x86797c8d2b73ccfb4702622f9a4045c873d00e32d0056fe4f34b21091f70eb47f4be863f9930af19aa3c6bc964260895b98868f37f40bcfb8c31c977840b45c05224bde5fea1e42b70694509568ab8ec8d3fd7dafe133ca59776e0c794353925f94f00d7dc242b2d2164e037d81c1b947af49e8795b6e8c0a86d69f7c16fc840ca6c5c1425b64f32664f8b44fd2c65af34a597a95b65e97b6e4bdf612c101bdb6cbbb4eb478352d6302a45aa3aa4af01f799778b1f697a42d216ce25660a78cf6bcd3f701a5cdbb98bad97949703130ae1953ae57bee4f34ce616ed7ae64bb8a19cb2d3e1c59d68fe13cbb2f16799edc47fcb5691c950ff9751e2a860236258bbb494f3150366d1d3077e25e18bba5968c6dc94f91dfb1509890565d56934b51d3dbca5de9f3cd9b6da1b2d1c5eed4fb8b1a1e695da59d486c2a1b696d350c9926a560d6ec5c46fbd390c2b4b025ff8e34a7780a1b8b2d99dfaa743d901b682e4996ae2de0ab7ccde184afe271ab8f1e65a3dbf5)))
(pk 9 29 0x6d171b5c5c73fe8e909f549b4085a6ded7946ac61224d7366de5a16c135d5269bee1f913461693fa4aeb36dfd1539148e48ef592cacfe9936e3cd371cc48f7a70b657a4aa29ef1b369f5827f7ee476f3044bb55a023985dda7aedd1824609089feb6dbf478a718258df7351f6ebffa2e2987adc960b2b73ee990f75dc826470d8e4af0e45dfe4f0ab19e506dab934c4c2f54e34b68b14969efdf9f759cc63625b7896b77f88eeb0fffb93d745d631776cde2a721680b6e3e74527f8a4fb36b6d1d9866cb8998837a6ba0bf0f7e1e647664a75ab3b26d9d209b0408bb1e7bcff7ac39a7b8c26a97ddb24a6f3ed99fecbcfa0d3e5c97b0ce3b7b673063c65d0c4c3089affb73b0946bdc247e536cf7a7827fba580768c9a4bac9c96c929f4740c2453be81a32bd48de4758e9c5c1fa18597b6709de9ef1fe95b6dafb8c9ef4b277934cb8615847adbd89f725c108c18ab484c9a324b0d90ff4658ac852c0de50e67dd985f13e1b1bfcebf861e299728da2c9a7f84da43992e23bd3912db67fc7c1d))))))
(br 134
(br 165
(pk 6 20 0x11adc0f2fd69716ff6b36558f23e7d16d932791ff73a8936cac0caf268bedff0ae5a53d20aac76472a9153e4b27ddb643ea7)
(pk 9 31 0x2f413dadbf557d929747c2af947dbee39693e24d36205e37394f6e537bc133ede81b2dba4b55f9172fb95f09df7255531debdfe52d5ba19f12393436f2adcd466c51aed4e11d7d826b06be50109aab847ca862e2c924e4babee16fc7c94bad2b76ea45a617dd765d8cde355b74947ca9906afb33008aa1f95563ebd539eb63b201e73741e3ff15f6b7d8af898b19e598ae5e50b3b258d73466273bc8b9b9e5ad793eeaf3ca8e56ef8f81eace1eaed4e31a343135b86dce161cad20dc48e663508ae770abf69e2ce3c2424bce11b67ec112f9646365943723156deb60a9f243d326ac020f739720f991a9893c7ff49b23254df19746244a43ba693123db3e0107f7dba4c26a63578af89d1b69359fb2da42657dec35238782dadb6c250c8ccc657f2bcabc1d93043ee3563c02568f91e6d479687d193d2fa8ab38b3279e53766deb9f2ad8b2543d549a55b127f64e37a65c9f1698e91561fa386133bc9fabb6fdb2c68f648987a324f65a2acd6e463c2cb6e8570dc5b3d447db04f4c4f310d3b))
(br 166
(br 102
(br 180
(pk 9 38 0x863db454b859def66fe529975f72506daf211ff708b4ee3b69792ef21a9478d53e79b92d40643ba5dbd65383cddc13bef9c2526b6ee595f384ee545ad2423bd3b75074c99ba301a0ebfc8e154f8d42a9fe26f1edac9f16d6c86261509ad44fe8a8677e10ab7f746913432eb776bcd3cfc4b84c0572771d948310cac2bd3708cd9de132ac97465b38d4eeebf2c14bdf942e4fe4baf463db2d1c4e1a65df922615903d8dbe03ad3bb6bdba4ba58545d12dd36cb4e26a7f9c5992c32c585ade5264da2f9409f95a495b63570b05728f258111831a6de2e37bcaf62b7af3bd91933eab75e25d74640c4b818ce58c99f0325e31964be22d3e52f263171302f7c0bcfdd907582545a8abb8cb86776e9d9bfc402c12b77f259ddbf1e2e849e5a3d50c92c07ee9c4b57227fbccb1545bc672e6cf075ac1725f931b6ddc32c1edb1dd8c4c1d520b8b41bd9ca6fe3d65ac676c7)
(pk 9 32 0xabee16db26ed53e4f98e03c1896e49bee9c3eb259c7d141762c938c70ae7c822dd20323c641d6903a3ca9eaec053e959b68ac98b4938bec6a29bbc49f6e86deb016c8b492af92fc807c1dab18ca5b62d6385ce557c3f5580b65c4f647a607e0cc5baf67e2fb25a5b2fb24ed37938ec756d76ab6365c37c1d16b8ae5b23b24859b231cfb8383a8413c5d4ff942f194642d22fb1aac53e4a63b83a8e2aa3195c92e2f8a5308cbe89e84478c3ea963b6c04962d10767ebe14b1c96f28b42eab7d99757c048f4c3eb1c5aaf91fcb65c767119a80a297d3162ea546d317da556f2e2ee31cf3c53fbe11c5a869f4603f2b6556d3375f53087eb7df6350581ef25d1d817c6b4ad1dcdfc1e3b4b6cad464a0ff37211aaac790c68b0da4969ebb52192eb4e120eeea192fc8778ced587419cccb2e176a433b62c25f2816fa7c41ddd75e07ab603a9f2b20ee9b33ae49ce7e9075098d9dee23513046690f60f06cfc959aed1e167ca278fc078bc6a0fd6a698988fb384f06e50059a3c2faa4233dd31e0e90f85c5be7acc95))
(pk 9 30 0x72e55a6f44fd2ea75da175232f117541ef12123df4cb41319504cf85ee5ae5553ea774525ac700d8e9f6f1d808d42b09a0e92ebb0337b0ee77db8f0f0aaed3f5a713a80a0ea1b8e5ee99f0324d381783aed4053a3b0d8346a62d5a87a3cfa9a4fa9c1a9d1a8a79dbd4798b3eb07655f002f297496356d5cafe862bd318fa40f397a98b649dc2e0d0b287934eb542c5cb767d0dbecb1557c2e5abec0d7a62c0f7b13f54d904d965d36732fbed243fed9f9ec7b6faa06e3b37ea4d3167d31d181518e0fbb062f06383adb6fb76aa3433594527cb41af23f954d55f295d939bc93fd4ab5a1ab6abe540776dfbd0bb5455b5dc27f8e645af2bb153b8d55f290b85edb8227ef5d7893e9a3b470eec73987a83a078733fd3edb2f4d9cb9930cfc1d71ceefb2682e9c9bbe87ddbe4f637eca1e5ea784c76d32531d1e3f))
(br 122
(pk 9 28 0x2ecdb17ea3e4ac107caf12d0b260e897908b5882e4bffa34a1f51af2092a449e9e8bedd177c9376995e76168be21f51d9f593b4c829e95e2fb4eded15067fa7f0afc9c859225ffd36c22cdb35e9111ed71c162d1f83f708e5922fa3c452915e76db8c1067fc87c8c6455ba24753fceb2fe2e7d1fd5b6cc3ceb074bbf5b198d76da3f9ad22d5b3dde8960f2f4f7c71b48fedbc7b03d3d71d22c3bc7f37f499610bb6704643f0955e0fd1b48a8cf6de4963277741d6cf7f3a969bc6ce2bcbe30f58ce93b23ad86452eeadae5f76e92cde078b45c7c4622ae4764bcf316b68bc1f75421922afdffd19d77943349264a154bd7691378ced08a5af7bab64c9661f2b7f72445c770785a9e191dc1d0c8ef7588193bf4782f2c38bed23bda878db134b118ecdecb5370dc23deeb646bc87a5e0bb107e845517ea3add426d254524643f732727799fe83049084172ed37220f08a9910f91af25e02fc9685af3025dcc6d60bbb19a4a3eea7b10b62a630ccb2422bf85982e18efbabb9bed60b3337cded2ea8caaa768c68c82e3b6b0e7b0b7cfd8cf74da7f904548dbf39087c87e26199ec7c419f099df1)
(br 112
(pk 1 0 0xdf)
(br 118
(pk 9 40 0x464329b373370662ad90bcb7e3e2355b1bc98be388fbe0e725ecaa6a0797a41013fcaf5581ecc5f6dafe0301f56034725c1d082ccb4247f94e318d6c0fd1d56366e81e4e6590750d258c366ee4ed3da9ba3b239c908fb048609d247279b8e8c034f010e61b276907c955f0153e4491c71f47316fea8766a0309d8c8e53be26e738e47b47984725b7ec9c1b8472521d98c32d43bcdc36264bc6a13b9db6ec41daa13808d58c3e078ed762d07e078ed884cf89fafd383f721567d1c01a0e8fc65bf01d5463e6260896d8c57eaedb5dc43064602355587a7d73a9c8edf928290812db07f5fbddac6dd2a0b11ff486c66b2e9fedf99741d16a9c8c55720d4d1c76334bc89b36317994556a39c7775392dc24633c903dcedf99f9ddfe3b85847068eeba76c903cc53e2a49299f485bf66e4b7091b7c7cdaf673ff5735cbac21b48fb370556948e4af3ccecf64d25cabfd738a4b4a2ae4254ebd153b83e8cebd9)
(br 152
(pk 8 25 0x4f8ff1713935f19f2d65a1e3cbc5bac4e2564a4fe2d92d572e125b26912f9c76c4b8babaed4b48467885bb6e5c041a2fd68e25a826923df8f3c5f6798fe4bc66975e70c51decf283c1f05be5476c905b6dfb1b4dce763eba856f6e216a303db279420fe9b9c4c475dbace85bb44fb74692d6d8a53cdd393b25d4e1ded38f8cc48ea305a381edf90ae5a63f3defb9a548b7fa1e5eadfb7c1fd6b187a022fb9c1bc49a066989b490950c49e3f77)
(br 106
(pk 8 29 0x258fbe5fd1d8117c763349da44ccd30c56db0d9eab6e758d3d4ea466a28d41da745a1b7df9d57b42adecedb61eb79b6166d4679fe97a3983b5286ff391ba462606177ddc766d969f3379476c4e38e3decf98bb9e55f38e3fd3c64f69eb486c4c22b112f19e4730ec0857cba76f339b7436f599de62c6404c72c634f357953e3e0e6f43e547bc4d5f6d80bca9f154a7f50a3b640f)
(pk 9 39 0xa717416a5a32c9c76f6c948b25b4fa612ef504f074ee7df92a92ab6e5538347ca71705eec7f07d3f5f358358cd6c7c37bcbd518cc731e517c820d1f396db7c95763fb101b7947d5b378285decd4bbe76d32ca7a9cf3693e87a78b867939739093e2b25dfe51af2d49f9e9e5738567858c5f20b6c5627fcbba330e53edfb7424bbcdfabfe4847cdfe927d89e76cb4df9fc5df568b636d93da6431c8f8d6c46bc2dafa445c0b467ba863fd427f9392ef64d4cdb7e4f3ca7fca0f1773e6e9bbbe3e171c9919b8fb7ec96d8ba56d368abb27f7d0de4ea7275e7b911c7d9f1e2fec3d3df56fcec1a8b53ecb2adb6d8c823e3f81ed927da65da4c764666e7191bfe4e44c470d7d3bace93e1f776de268a125decdc2cef16470f45f738bbf74f2b365d42712b69389c9dcdd136d37674a843ea7571a72b0ad883707463e50ac47d5e556b7d92d3130e77e35d6c2d87b692a687247fd)))))))))
(br 140
(br 133
(br 162
(br 110
(pk 6 14 0x23b77570bed1d13f7de2d248d9bb19454fb2d964bbf74177df4805b1f0f1626537a49e2aa730f6e0a6fd18f84a1125b409bebb39)
(pk 9 24 0xd25baed92eb0d3e69df15b84d31d36abc27a34921a382b4fa790f26cb2e1092ef19a1b7e8f70a379695b82ee8a6031247e9420274603a4f2b2901c66339134925343316dd70982f6391db273751dd4a9b3aec267ccdbf475d784dd2b03c542ce337df062f8f20d9209dfda7b500f04ecf3f63eafe8c436efdb49184f6e0576ab73d6aadf6a2c170a3fe07b2703fb19381e560eb92a18289c526561b648be64a34f5e4afe14ef32686c527ac9efbfc6679df66b248d1d154fbd6cd9294da51c2afb0ef65e0c416f04d5e2f2767e14f4fbf4cdd76bd60b97666cec59c3d780a0c5f7bcff8cedc2bf774869cb7bf751cd32e51d188cb9474a231b393bd0ecb1905c6e1158f197836e82b483c2fbfd086ae17bc822f8a9bf3d6a613a6c587c999fe29dd9c8f8c9c1b493d3d3d86ca6c8457824ef1ff0974f7f9289436eaf27fc33de21f4db6861c11ff3754b4ba891feaa02624b1e4f80d1e49c206dd13bcc57f918ffae50928f9b5823fd082e3ea710c785977e99aff6e09cff2dd0de8ff5fc8db51edd4d3843fc7d092443f701078a6723f))
(br 157
(pk 0 0 0x0)
(br 90
(pk 4 9 0x21f2d22d5b1fc9def792472a155)
(br 86
(pk 6 21 0x94845492da5d1f23d243d6d63756407979042333aaf79598b3944f634fb9d0a38c9b4c6ff4fe8fc0646fb3db255b6d2491df403d764fd3a12adb251a0cf6db7a0bb764edf)
(br 112
(pk 6 25 0x1261ed4756d9fb75a43d796fceb0f07db3b5855097266ab198b0983e3f26db84b85939cadf)
(br 102
(pk 7 21 0xa558db721cf9bf5de3ff746a798b73acf8280576a9963f69893c3475bf3e9e68c1f91f6a2384a8cab1a552a235dd698b10edf25a65bfdb6711df7a82cf36b235197544af69a196f9634edcaff9565ec3aacf36b1bc54bad365ef2d2798d5084bec1a7d920262c3feaed58765e159afecfa2a550ad9cff1d9e77f2dcc6231742d9c93b243f5fcf33e898172704fbee1)
(pk 9 30 0x2597f454acbf1149fbf73bde9e92d8fdf6e5cf6bb358293723b8e8db7348241253c3032ef6946bb0936b11a7b1806d286dfc69acabeafebde546b2341056edd6f4bd6320b4a1b72f4de523f64f545cc8d06677b2404a5f6e7aa535179692521472698bb70c2c9dfd3ee1c64def1584b193c0776d2421f8a4c9aae7475c2ed35593cf68dbd0ab595b5da6855f6dc17961bcefd7f4efd1f83fbd25b0556d1857cb89af67f40f8e4f014aa1b1905d4851c2c297dd8fafe85db82b61fe9eadb86cf35fc2f1a42355eb7e7d64f87024b4c69fd6f75e6dbbb75ed576a07b271a934fa0b4dc33aa47291a9fd1f91afa4f02eefde272f4eb3a4fca649df6490d9f40b4d1ab84157f27b273dbfa260def9543302c9769ac1634eb7a1aead38d6de1b01a9cfe62c8d5ea6abe0785edd9388f7c11d5b7fe9f43f3fc270f0dfbfa332b0161da54dd501e3f04ea77d11b56ec5cd1b4a19ed0fbdb764e55ef8a6273e1081b2bfe85913d4e8eed48dda69bb13f0e5db598b5e80a8d1a6b076e0b2ab0ef793c0cd6e14d0ac2a0c149a35709ed7f7bc9e26c9ca7df27e1ee5)))))))
(br 127
(br 146
(br 102
(br 101
(pk 6 15 0xa39b57c4708a2a2f8e6344635f307b55fc9f9a475cc48f93476d93f43a4b8e5c2dfa8a18ffabc1671462abd1d514b1887695931cc4aaf92d931d9455af)
(br 113
(pk 6 24 0xcd07376bc7155db1cb5e43bd033b0bab36a71584feb28a5e624f4c857932884a9b21caf33f5d59436fb6727784eb7558b266d7cb755b274b04e43addbcc3b7cce43a6a47)
(pk 9 24 0x5fca6ebe277e693d449f9c9a58eb7d9c2a275c2ff8e59fa5de19d271e6ab6ce4b64e2a62d664c7330487916536afa383931cbd6b5b85e0c3cba7b048257d1d72a3b0ceafd596e6ceb8c717bb10e64d2f5b91d7faa3269785f5f8f63989ff6b7608f363a2da882e7643a53ff64ced4670bc32ef6f0725784afbff25bcbd6567ad5f25512bfbe6f7089096734cd3454b24394545ffd5f2bc20ffeb70917d9657992dd564f0e61d4b05f042527a650e88e60d9ad98065f8edc5a1d0bd1e1b21cb93925abe17f7c27d22acc7545afe863964fc8b9d2cd193b261d4b333269e6fa52df37326ac176b37f6a1931170eba90e5648b25e174790eafa388266ed686165827ff7f1d99c31d7e5b91cab2eb0c76431710fa2cc9ce4875f558be11f275baadac1705fb54749642f21b35ffb5646b7533848afd6093f2c9818aba928ce798874bc4bcc897d111c735f708eccb7eb285bc163b605fa99344b705fa8bfa4eb0c9f155b8ac72ab4f11d2c4164d5f7dc874a6f98e24db697089f0c4a2563e4c271f4c709c72eb939b65669125b950e5bc8f0ea9)))
(br 118
(pk 3 5 0x7f5550d560ab7)
(br 122
(pk 7 18 0x1b4848c68a7cfffaafe050be08a896068752816ec9e5f9d409c2c3a32915229750bff72fc0d76f31d44c32c6f412e9154fc3a76295e93497b7e4f0d9990e32e39f6dc0ba5511899058f)
(br 98
(pk 6 17 0x6b87d4fb5305f490eb6110edf858736d5edf21d062bf2544a7ab3ccfb3b2ac87d494c5ef077928321851d61d172734f00f251dc39b67c86974701549ac72874676f95)
(br 90
(pk 7 17 0x14f4e35051614b4784afc2b1c853130a159d09fb91e32a71aaae931d45556bf697f5ca09bcce13b21c3a1aa4e53b2ca737f57f592378302c3cc9d23782c8817de1cce856fe122e1c818141eea9e6fa388ee70d619e65eb7b4cbf756b)
(pk 9 32 0x24180dcba3d7a6f1a848b8d9c76ab378d45d93da0ab85bd9380f261d5b9b6cb36e1d68b158aa38146424977c11c176b7cdee121d0c0ffabd1c861478d5613df761932fb6f6b8464debd5d849be8d51ee5c4a5353851f5b380eb249baece4fe90c49a45936f64a9c4357b8472134e8acbe12126548e17f7d76e5cbb3b875494e1270db6173329dbd1e05c99c7fe99b4b928be3b368929d2c6abf2be0a0e621d24dbd7f7f45c873334e6aec13c10e477a93251f4fbea4dc49b6dc4a0ab086b04835fd964bc562fef368acd60ae5d76b9b7e3ae6d09159adbebb05c29f70792ccf4cda6b05c9816f4a79d0489726175e9a96e2bca8154e7d132525a746a3b5f85fbad3bff64cb0b4d0e91c58418d74594e7d04edc0d898bae609b7788f8772e6cf0e82f7a0bb36fbfbb70f00cb09373dab687e0addf653a39f403a2764c1160b91c0cbbd22f594bde24f689a7d8725df709156f8ec97ba90efb35a5027a70933f522c9deadb4c2e08b6ce3666bd29dbf045dda3c8a02a38e5d41ab2d6df6d8cae6d9c95c738f1e9ec5))))))
(br 122
(br 162
(pk 8 28 0x27da454978ad4d86db6ad82db4db8f1fc46e101dc8b88c1fb7ffcc4cd150a66b30a7b4947d7512f2751ea7c56181486a7de048fad4ea071d07d0d5e795ba7caf23416ccef2e57794536d99e74988590458d7ab7ba293686edc2f850b98904974b2dcdfa18a8be139b03c7f07d2da4cf144a4f128b98c887572ddb48190caf3aa315fbefb13bf4e482ea67bfaf0b0837d95f9396e9a64b4a3a57934be49d7794b10e515e42e5ddc92774db3745ca6b63276775ec9c9a2fa1e4991aa258b56426e4b971c6bc1972c96fda72ce0fb4d2ecb24e64e63f6e2dc1fac0ba36db492c958a44f5e299)
(br 163
(pk 5 20 0x3ae4da7fbb6b903cc5a7afb0b8ec9264a33af1d0f2fcd6799355adf28b1)
(pk 9 32 0x1b3fb08f93d96f7a450cdda4d59c9bab5f6fe8fe6eef9760a15e2677237565eb9026141e27beaec0abf6ce43b11ef8e52495536751232497e1de24a514f1ca2763d953d6cd4d9f766850596238ebfb7e49584653c5fe28bb2aa7848f3dbf585903af82a6df76ffb9743cc9efe0a64e3b71c8aeac8b8f8c4c9c7b491f3ae2a4597b6a1f73092248998e0892c9d615c97e33fd04dd7ec07e8e29bf5cb7ccc677966c9704d055e0983eaf8643fb1f68cbe2c2ada7b2c75a27b122bca607bc8ceee5175d223094921baf1ca277922f476228fa9b1fd5b25192c44a149e2634fde457604eedb69225da2f0624583cd6e5deb2537796a5fb6d8a0a0b330bc7f0d8591f4c9ea64cee4fc152ed58729b970c20f25b33f4079937f4ef1f4d65ab6dcbdd8fac903a3b10e4bdb7c701ebb05b310e33db6ce3619f7e7dc4f66228bc2783ca3b664db2fd4416bf90e3b434a3305bab241622deb256ce72897a92f7dcee334d833a1c65b675f58ef1407851f37e255d877c71af6d1fc2f061ea8a48c946fbbaf367520ddd8fe0b2fffa09f56ec8da4c5a3c169a0a82ff4dbaabd0d93cfa66c51d81f5bb7)))
(br 118
(pk 8 28 0x32c9d22e71ab1252483e15f6fe83e924faabb04fba5da68bfc9da455445ff0af40fa4bcc0a2655e72b7927d43c0a0b28d88628dca5fc57850784f55490e6a20985693b17f47c7305541f0a41ab062a89294d3fd38e8c1ed1181862c1a49ca7737f7f628274f04e3e037d03c4f87db81f0543db4924d32e26fecc264c9206db61cc13af7a32d266f5bffe390e25bbaa6dd3621db7b39b66d8ef54b97b492983d4fdc7694f2b66ddb5db940a24a783fc7af8494f9847769057d125778a25897efb147)
(br 162
(pk 9 24 0x118fb46fb97f11e494c491382648ef0615b7f49c33e279d92c86532692c0c2bd2f20a53ba01ed2a66a18ec5f2595e52515e4560fdd28e6d09050ac5f05324f6f5b7e8ebde17126fdfb728a636f0a96eb49e4acf2bbdbf1c28da41855b67625e9f6e334e6f23b3915e15bb5d266d15c21cf93072664e7ffd7ef983721cc12f77499b389c397b33786fe57c1e1ce6e709ffd7d72c128a09fca499a147b27bec4986f25cee81e5309ba84bb5e55a67de9129d83124fa3ef93450a174714c3e959cbc24f5548b4337e92e5d851f5bc3b1382ff8507928568f6e5fcf5efcbfc34fadc568e95fdd1befa17d257d9887beb94a66ecd310a057fe0f123e12473b6af9cb2657999bfe5c2f5b378a24d50e52c9b6c9cf4db0a234b87afb9bad25f37e13cc9e2e9315192c8969756befba34ee97d9b0511c77ecf1654335246d549679cd5a9f28a1cdc2df75055b82ed224f97b7ad965730cfb05d31daed82ed37486df4666c95a2a48fff7fc27ae7cdadd2a438e890b)
(pk 9 28 0x23dd4f45f434d2adecab0ac913f9c0f853da507dced2fa73ed0af4d6b384497505677ba3b66c4ea246d215f56499b0a70b944f1ab84590624a4e158580d292c7c1ffb73817fa16aea3e8e21c360b6b129f5b5ec91d9bbc65cb82a1e4f73a610f5767f5ed34dd1992f4f1d98706e16fc87d4eac3a4ed27d97c05ce67bc5f4724959b61f4121dfc0a53e4b4924ea3e24ea73b750d257670afdbf692a25d7617c19053eab516e9bbc550dac9d3ffdb4fb49ca2a4bfdaa0a90c9786d1c3988fd4a743bfb54abbf475ca7d16af8f7aac2729fabfb5454febdabe53a92a91c94cd5f6ce72e0ed9d40ca46a8ebbde1b60b2dabe7b1211da6a9a45f06033de092e348312dfb4c269526ebf0dbfb760c3a3a311ab48a5f9ce24a3ba83349ff2744d538f308545d521c6a62df7c157ce58790f7ddb6e57c763493def3bce6876fb13b56fdd4cc49755fdce9d139ca8793493b4bec074116da6eaad1cb74a23feb2739df5be3a8597edf929485d834e6fb113)))))
(br 125
(pk 9 32 0x98a8551c1f8ab6ba91cbad25aab69e8d5ff9f673192092efbb1b149e2b6e2a937492e2a47dd307b53777cfb0af75bf57cfa8e988a898748fe12ddac6b0a76c3a6f8c8097e17623b18a1d133cc620f0fc2ba775708a4a97b766ffd9b61e1930e9ac08bebb7dc8763192fca42e1f8ab13ea3ae9153d87edaf2fa099a90eb255b544bfb3cc2a76150aa3d93bf444b1ae29cfcc7cce5c7fe954523b1af2ddb722af93dba8ec3a6b37d1c876297e3262fb06013b8a4559bb9cf355a89292de2c2e5f9dc7e927512c560194d93e3a39c71b10ff64a62c8f32eea9b94edd0feb4176baa6d7d1c8cd9e9ba72ea916590ae95e9ba56af8b9305045f2d4a662df75473b58a05fb9aa628eb74729ea3aec56dbb53e929966c394b874d9d1e393792770b975fcf335bed923088fdafb0db47abd5bf27924d6393e914fb60ef8361fb7c7f25312385ca55f25ff406268ca7239255f7f424264f5db276e989f4b7875be399f)
(br 90
(pk 0 0 0x0)
(br 120
(pk 9 30 0x9d0d8c25ef15c1035ccfbdb9ca1b064f7983b6360b0eb7d49ab4b70613935196f763fa9c35e023f1b7ef5da9c361f92da56111b6c72d9d4ebb228136ebf0db04e72fcd22c65622e0a9c96c7f0fe11660ecebb71d483f0863f44d6ff364819361e09a5c60a3010fd28a7609276f82a4576a47f57dfe08648aefbd19cabb5384da53e4b81ed4736c2124e0b4c3a4b6ebee329f23183f319489378e430969516e84d3e4921b736e1e1b456c148b25b24c3a3f43c2711ab6dd42e396f571849874a8baf990e4b5148abe52130343d1c945c21d475494b092db4c7f11dfdf336c4c14131fcf306adaec56d3d7dda41a192d0e975d4c687097cc49b70d9ca237ddd50e84eba458fcad8504cae08eb822fbecec2b9bff0aa50975e635a9829649c9a12c54158f06dc7f2e83f2b12ddd9cacd48a90481b7cc4c0b8220d55cce1b764fb614e086dbf5ce44414886c22c52940a4a79a9b550db352249809306cefdb05158aa316e7991baed90a58861e2e15235f9fec70bc16c5)
(br 119
(pk 9 27 0x238432582bd60f4f20ae48d8c4921db8779310ea4e30504f2bfb2371d0c929603dca25f531ef9057249d498ce5444703236fd4530908e56e2f05e5b8185dd482275f83b15a964cd47c0d8861d0527a88f8af1414a7a495ea24b7514a08cd2eaf81fb7c50a77456cb20bab365d57dbf6989325d7ac50de4207b26dd1d2eaf4dd4b83f8a970e8436f1e43a7d0e68e9dcf32bd443d256fd8a0bd1c31250ecf92718b0ea736fcea09e2b9d5696751e85d875f44684e4d63f10c7275bd1594d88b55b9cbf21833db5168f24e6b1f88adf71c6b054c28e47ffe7da1db75da688748751c4bb7e42260fef98e9c82960df8f4743efe1303d5b37adc2e350fe18ba137515cf9beccbfd13598c9663f590a89c84bcd714c51c93d0d3eb70938f60abec62ff9843a1edbbab7dc7c622945bd29ae6a58239512304b3a93c56f7e0fdd7f1bacb25fdc6751bd28a5ea4523afad2daf576cc5ee33921a5c7c7dc7e66bf18c7e1e3ff66362991245282f0ad3f0a0ff147f14886a4cc7c8c3622aed220a4a8783f4151259ac722e0a48e1c3b1ec7)
(br 118
(pk 6 19 0x12d53cd446a5b872a39a4af63951457ba5f6afb2e73bb051a87e2666926320c043f8d7a318c63fdc0464148c1a10ab4cf89242e384ee631f7e39)
(br 162
(br 122
(pk 8 20 0x648b8334fe65d01ead926218b87e1b05bde2736c28852c6607a59f9a46455d448616ce02c87d5db0b975f705154665bef9321efbbec4913c66db2612c642d2c12552626e7e5e935190c1e0bb33ee30db8360a0b25b1dd9220a19fb6e06ad9a41fb65fad29f2e9078e6ce5d25c96f84992ade0de817b72e84a937d94eec7569794f94c9de91b764926a817b712705f4912deadccbd64e3f09626af007deb4b377ac976ec9c92b9935be537d95e3091a9)
(br 146
(pk 7 21 0x6de09f7292b1ab26379358c52028f7a7ac7e0afa8971ca6cb092e9617dea8876ea40f14cd430934fa13210ffde69010b9f426e3e9982609d830dfb6ead2a7551aaf5229f34895cc4d2b218321fdcebd5e01696d8af260d7deaa2b53a3817bd7bdc206cff1c3c01c10a782131736cdbaa8e1843f8f)
(pk 9 24 0x6912137859363119269f118cfd654ebf625e9b71b39fff1d195b394b0b7c92e3a921a1c14ad8b9d67c178f2b7a473822dfdebd1efc146391363c35ff714a54f927240dfdc7f0b8e5f74e11b7f8224c553ed2397ad7a0a237bc92394f8a9615ee69b6963ff0f36c54a4bad2a70fd0bb26af0a8962bdb1ef5d5394dd5f6bd8641636fa3835f5923ef87a7a7ae18be7b5ccba122e24c367ac6133522c7f72469c6486a7390276fbd02f831e0eaa44e09ef6dc951e1b60a1e2efdb2c257a58fcf788d554e2b69170507ff72ae4cbb09d0f60e312c26c1bd42489ef331fc2e1ccafdb697dc951e2190d1975a496dc7e2ea08e4fb03ad95508aa578236f043bd979bf495da935ef306dcfa132abd02236d9961a89c177fedf1925aeb2605fa8912206a961f78565d133de30827c595e2343c0748872de46ec020991fbcbafb8aa10551a193d132bc87d5f769393853eafd382eaa1325850b)))
(pk 9 25 0x7b15a2a5675ad1a92ea4d1c2a234a9a1712c088d7e86430dbd8bd2b776f5443bec9c4d7d1344c72238298272f788e02dbaad325013ada1b7998dbfbaac99ed6e4770f521e2439525e9afcc48ba94e64c6cef2925943378d446d6493ddbaecaf7d9f5be1306290552ed8931822e14435165befab255b1221fd5838c7649190872dc1934965fdd924ccb0ab6171d86d9354068c36e1e08b3d86d5464498ec5f2717f5a6daec2cbbdf6386ce6938e8ccc87d53e352147b709313d50b2984e536fe6238a8988f9388efaaf9a4646a0aafb4cbf23df09638f08429ece8cd9e7edd5603a497acbd08b7da1e4b09dec703006c70baf7249a9fd9d5f18ff309cbd60b788de62353d4a739182ad64db934c95fc796e160e4f3f985c04a59b822c963b249ec2ca3f2711e31c5c8725fd416fbabef9a7d933d80a2d893294a3f)))))))))
(br 133
(br 134
(br 180
(br 102
(pk 9 24 0x460cbf25c54168605b18b787365d24e70f9337742a94fb660b7ecec1afd891ee7c0fcad1c8683978aff2fba7cd909c2cf2861354fb7b07f1e1f44c6b26a20fc24a805e424af53beee166a353e0bba0a9a99de468d066e8abecec667957b859651e8eb753f8c098e805745dcd1933ea620c37ac86bf31a88d41816d37b3844be69527fc8cd5f2fc771ba2f107e7bab0ecb53d91f497f17fc51e35395cb804733306b4e564a23e911b65ed5663be1191cdfcfa785ff8b75bf9f230355bd6626f7bda4b4f79510f9b0cc73579e7eaa93c5d864ad33156b2da5eb3ff7b2fd562b627659ca8e2b767ec2c0fd8aabec05c42b9ba2019968e8b7e413eeaf337660323f599af59511caaf6f58a81e955e36b3487b46aafb9994c1f956cbcfacf583f461bb4c1f834c26b353ec166c9ac16c7b02f677c1a9afd606c41de82dd6c4118bd96b9b95b29f12e9977265ee8137d6fab4c46ae25d29aacaf53bca398cfa3532d1cba1af91aeb6d911d8bd635b2e133c5f0aae7c13c7a1)
(br 96
(pk 7 24 0x2ba4d651155fbeccd56472882dbf2e92e2bc59f9bf7269c99c4b4fbe30957fba6fdb82dcd8d793ac7a5ba4a677ae10cc5abf2b374cde120b7e5d2bccd472d7aad6e4a1ae5967e66d98281748dcd241468ac8e12ab5b97fe446f386ee20985c30a84175e8ab77bde5560469bfa35bad966c75b5cf81bde837c6471aa1)
(br 84
(pk 8 29 0x1ff9af3379ad2cd92bc9ac49e1e9a427d5b9c77d9f9ee3ce3a61b92ce0c06df3d86c1e47b7998d4163ffdf36c78d47fce35b135370304ede02d51635557b127bd0d53a3b26aacaf6d791932ba422e291e37411caa2b7cb8d1351adf7113eab8ef78acab1ba38e57fe4735b11ad1fb2395c530b491adf2fde6a81e03eb0180816a2b9358d57ee1333c81abc07b5a42bd7e06cb5e9614780a1ef63ef8be8bf2bcec351b91dd635adc6bda351db7c8e7d9f)
(pk 9 27 0x6d0094c6f5d09c333511db191e371ad55d6659ec84defb05d23af14ab1a6cb19a5d626810d67ccd2b3659804970973a34cc1687e4a2354a1ade8f69f23796f27d097a2b3ac18040c1e23c15346a07dfcfb031bc4e0bda09d8c56099aadcd6426f472dc350a6eaddac758301f0bed3e3ad19ce841382de90cec438c6b022127aadb386646b503a47630ee18081b64acbd4373ab666ad0a8312fa6c7fc076d5878cc419f1ffd7c54badd73bc049e5fbadacde35460398fc5ad7c7104055f31b3e11ec9be479758dc1bd1b5b9d1c7583f46470969132e6aa9423691da0abe0b1a836374348808b7698dbe34f36d6ffd0de4aa0c8e1b97f21d5f5cb146ba4942bdaaf0ac166f03c8e141a97e8d0855f757cdedd7fe438afdaf266c988e7ca284363adcfb2471196a181fef05504bf57c95e5a414e1dd1bd19b3a8b3acd26a2a89c463f031aed1377ef43efcedd65c31da7dc22393d198abf11b14aca22413b4358ac76a35f1ac1b848ccd4f24edd2a39cd607bcae5ba5ffdc6a4bb1504e71bc6b1))))
(br 174
(pk 8 31 0x35f41f01e36b06b0e49c53e286d2cb55099976edd6ff1d1a1ba20fcd9f89ec2c48b271a4685b749cd5f7587d6b46230a032a5d6231b12f944c4e31b8a3ad3e5a71ce26ebed1056f935563ca29e9ec8dba2d3500c86cdbc5a9de4933ae8b14afaef235048db9314be238f23cb40528eb51129751ab462d5aa724e53a73209ec6e5446fa9f1551c7b48978ce91a23c6e48b8c6ce84c548c6b1f07fc727d3a798fbf9e4ac7588f9d8dad054f23c1fd68f42b177486a148dda23cac332c262b3ac05341a6d62764791aa8183ec4827b11ed3317c6a4f31cf91e5af7a1)
(br 160
(pk 7 20 0x2ac272c2fa17e93658a8fa64ee389c6ad45d69c5d615530075f6610274b62ce712732a64fba71ab11161778aafb57db2f04517d17dbad2df982549fb7f2ac55be89d8b325f64ad9729c4340ac42a9faa06b2e55a7d37)
(br 125
(pk 7 22 0x5f8bf38e9a24f231af69bfc717f76d337c6e943712fbb1010ac2ad74e5dbd9751d38a7875b5f1d96511338fac2f9d666dca8cdd09f228c6ae748303512f5aab4bec2704a506a727c3ce229e8e9150dc05a64f23bf8a709155164b4db4370591c6b8e035556dced9150d82cfad3d35646db8a7d33e8f)
(br 167
(pk 4 12 0x2d1f55b7c9a16c531094329f9ca6b7)
(br 112
(pk 4 10 0x1e77def0fc04372543093d90955)
(br 175
(pk 9 26 0x6904dac6a1fb6a9370b74af6906cb04efe385b37cab75a57f8d37fcb118e287dd8b3587237c9b3c3c620f5360d6eab2b1d7f608a26cdf644bb2e3ee1bb1011aaaaf4074b5536bf98b65835b35a0257e1ba7ae16eaa83f57bcab436d963c708dbec57f6583f1305aadc5f40991bff152506b74df578097ec5a56ee2cb6cc30623f06531d6a6c0dbf8c5aca8eb2b05894d475e58621ad31a536255377a3546b6596971a58b84d61f9340c370164d93b8c3097656eab069f4361be2d38c74e5eafdb2ab777bede59386ec5420998acb43298a8ad5f149a33acc5b4d9395e2ac582a7d91d6e38eb62ada18a81e03b5a0bf62263f087ec876f81ea16dbf67e7582abead56f19b3566343aa3644e341ff05a1350ab2c3f5876f82c8756a35b286d604d5694eb5cb36d37d84813b2faadb8e6ff84df6b630557e87888c46498af09792b109537dd6afb8b498a947135023ab3c71cac5e5a5be42024a2386ab6b1298b1426346b3118a54f5a51a1cdba421419c2cda7a4a42126ee29a6fb61df4dfc315f1ad235b8f91f72d56371f)
(pk 6 32 0x6f89b750c2b27b4698a1e9cc821eb7e7d5d8fe4d53b685b2fc828ad7a1b8494c54f27dc37620d010656da63263fc597bb53d87aab28abb0686e53738ad720684076e5ea3))))))))
(br 158
(br 110
(br 127
(pk 8 23 0xdf43ad216e5789778bd424e3eb7f25db7867ba8ef790e9a28fa8b2ce70b3b2d6e1eb87a849a38a9be181cc7f45827fa0923af45a291c28b5da7ad228b7897fa4d5fd3d3ac5f24c3981ed1643887c5068506bd5f70854ebcbe8e1874dd3213d49adf06add56e7e25da4e0fbea1e1e989bc21e955b75c3d429c4dd9d65aad1c0bfdc980bbe17333e9ed4db26f26f26b2c1a354f4e28e87556b7da5fccd3521d3a73a565e34ce8e6173104e641cc28fecb4f1963e514eafe7595ed164f62d937d34876b12a1d49)
(pk 8 33 0x156b753b8825bad225f37327c6febb61dbe7d269e6eadd037eecdc3fe909c1ee8a2113e443967dc29261d327a237479dd17c3f0f53d5da08b443970e8d7aacba49c920a6b51470861d0f4e3939adbef621359ba42274db4dd24ff453a9343ad9691bc2adc3fea16455d135b7d4e491fc5f27a534f6827fa0d466fdc42fbcefce8cbd478b4cd6ab3e9ed961e7d61d6c94459690691c499d6d2a64e7b239f494e34466c410e58fb4527b1849ef3fc3a6c8511ca977fd28a33ced0ace92705ce43a569f7413cdc2e72eb7ef7b4c1f8d9fee27027351f21faf138bded30fdac1fff4145dfbde769fd37e5689f73de6bf24643b3ad15930055fe3b39c47ce345fd087e2dbd48b63f620fc1a3faed0e8178b2ce14ef35ec8f3c41eeb))
(br 106
(pk 9 27 0x37e09251e60c5f7d9092f0eb9c2f8eb13e4d37d239ef9d2794fc443a29f2578c45199b5d62b6210adffa2343a57b1b75ceab3ea9cc40fe171e39e5adb22170bb5318f13bef43e699a47d56fb73b249a4734c3eeb34e18fa2a8c860788e563ca7230f891e68f0aa38f4e3b7e23b103f2c25108963691f6d3ac5fc7d8b9c4b9d60f271fedf92ff688523e5388cf31f4f3fd0f79faeb1510f75f082708b0eb1fe5682c691278a8e66a3febe0f8afee293af8e26ec886f4478f0af71f2cd9c2e20c5a130e99bbd60f3782b7bc97434784c4fbff9290aca97f079bc9f811ef11e1de33a23623ad0e91d0d9f84c938b405f65fc7d283fa443ac67995b845a86133372a7dbfcc495a7fa64cf5afe2d874539a7f495d61b1199a574e53e6e4b6229ef6215bee860463ce43d0ec788c25bc637bb7a9ba8f49)
(br 112
(pk 7 23 0xd7b5bae73ca3b3673e9d9c859a4e97f37f927e02cd2b2537cafa5cb643a922d5e6887d893bb242dd1ab151099fe2bdd6460fdcc24e26ef3e6e159dd6c459cad879c487645436d45a1d05526ab5bf5)
(br 90
(pk 9 28 0x108cdbde56cb66aecf7a18748778e493599a458c541405447bd8a877ad8cf7d3babfa66bf8d6fe999901288575875a1c84822a916321d159abdefe80ece3de542e53b8b9f6475a1ec551460286662d4a232b3adfd25b45b66a749765b85a57f1953abe0a24d62abb20b18b768563fa94045f5db6bac5a4f630e60d12a1dd921d9d2099fdcfe827ea9d6f0a94462c1998bef26dfeb7856ecd214bf1d7d469c9e8b36a1ca3ce3ac2c8e5feb2cb561cfa6643b748c166b5a50e86bd4dbeb1bcaca3ce2466d123b7c7f24e5af114d239bd78a5dbd69e12e0dfc1b1a750ad826b2a62d6947c9eca2eb61c25a29a1cade353db0e6b4653e487314fd77cffeec316c57506c3b9c7fd308f6c3a23023aa5bf8be37a9f194436f40e56baf8c9c5d4d42ed921a2875be7d0f361e89d593f13ebb51af4904268759642df062edac6c2ee8bb50642df5fcc9f8976368774c6b0228e917f96137960b788e461a7b1f)
(pk 8 23 0x21b7ccd2b24ecb6fcba15efbdd09b2cbf2ef91c4a893cc6f6ce4ac68c6a9713f16fc2646cb3cec8cbcd59a5f8618759b9757a7f9bf36d232f06df09b6509be0d5e59feec3af59272366c94bfa109a35a51c13ab365c6dc470b78f2e750d5bf4f4a8dd75e31afeda4e22671036fdf6841a95f79c4851c2b1a628f32a86439485df6fba355f72e6b45b4a637d3af12f93a310f97445decb491c56cd85cc6d6528d210a7b)))))
(br 162
(br 110
(br 127
(pk 8 27 0x1a61dbb274fbed1d3ccaf6fdba4dea43d30690d7e9e8be2a2757e7d377482619a2e98270d34557c7ceb8a550bc464e6fea9053e51572f16d17895ed365b629a58bbab7269d8afb7d3c254e172fc550cfe314ec7acaaff84b76e8b743ead331e262aef38cf42a1a5fe7475120d6e991c77f49d4eba4fadf70a7add0b932e4051209352bdbfd353ba8ef685174ae4bbdef4f41a9d0efd6472bdb4e421c308fe15b2327506ef87ad36fe8c43828b854e7fa539c30d964552f88ecde1b141fcbc69ddbb2aa52ad3f11c89e9fa5be98bb56d0f88fecbcd3d4bbd326adcc5a703cea957e43fe90f6f90f34e8949)
(br 102
(pk 8 23 0x68bc59b090e573a4e36e15fbed22fc07899765a5782b242d9ab85ba16f8b7bd7f3d859d77827aa16d3f11a57e7209db9a449bee19f3756f9632f134f84ec6aa1227ea9c6ad9dba3909f48964bf1ce58265fb75da84e5930f6e84ebc867bd3d97a7f8adc727986f917e7d896946709b20b7cac269d45b272301dfb387a22c2f869f684c179b2cebedf4cd95bb7c5ff57d4e473cc0f708af464a1420b79389cf6027a55789977bcdaf86cbfecd2f30abe826eb38867e4821361f755e20e6c5f8af08e2c3415d90a2390dbfad9f4f76e053ab27e33e5b8e74c2a62e9cb3b)
(pk 9 31 0x1ffcba87ecd57f492a4596d8212073dd097569afec479afdf617006f1620f536714a06e08016c544ec1e21706859ad9931a80928ab3f4fba778553764d96fd51e6aa47cb82fc79d3ba124f4746a15975b7e69953ee19a73fc413f085eecd90aafc272c5db4baf230b835f662c73b71ebc516b055b5509426cc3c750ef8b7c8df72df4d0f0efec1a16583b2421413ece5fcebc69c21ebc2e7deec8e70a69e6020bfd3648d9b210b809e6866692790bbef689a0edd57feb210b42d0525c5f569f5a6bb06b8afd3acd21ad98bfd034a80f1f9a7824939054098bff49ba623ea6ff11c4488fac32abfbe4d365aff3d15bea13330c2e36e6d53e4c42e2b705249f7545a1fa65c8d3c2d0ad50210a371050e62a4f75dd13dbada87b85933742bfa393b2fe0fc5dd60aa50b53e74861e79b4ebc89219d8273125c85ba39867b2495b90b8a9cc5b3950cde6b69e4f59b790786854bbbfa18357251555f6cda75ba7112cb2691bfa2ef8db855967b3eaec873ecb508141e66c85257fef)))
(br 102
(br 171
(pk 0 0 0x0)
(br 160
(pk 9 27 0x1e77592dfafe4a9eabcfbd2cb32de482d153e6ff4a1db8130abbcdd8e8308683994d967b69b36cde114df4c11bfb74f5ba5de14a9c2d203c4cff7fecb550289c2ffd832930379856f2ea8e6eb043f5b39af9dd432354c47bf982ab7668bd41381d3dfdb841553cbc37efdbac41c94f9f59b04e75ff6aac95fcf31310d3ccc1317f18aa91eb4f29abe0266cc9f4c312e29a2951d65abf32652c615c30a7dbffd3003ff89c942baa4cebb4cf33fd827d34df6eb1a63f4445859dec2ed79d734ce2dc76ea1839a9e5e64ec593f47989faed74e483304079ffe4f9155691bbf5e9f40c532b0734fd6980f0a7d8aeec29dddfd5487d48f6e4c21bc479533d664e6aea1b12d8fd3e9ebf7abff60a7fafecd6580f2edf69e64e5413799ef1671ff755260d54de92d21bfc2a1acb5f85b8a19fe93cd1d25b5e96e339)
(pk 8 23 0x57cff3340bed8a8f094747591c275ff36430966edfdc96bc57c4a50afdc475c57c4c591c2609fb76beb375f63cf36df9892ef9c4b41243535cb75962a135f8cc557fb70559b34f36fd9613b858abfb7f9716e5a5785658a66d05968d23a7c4ac520ee84f90bff2cb390869e2ac987ec53ad7e1206b7d26eb2c7fd1d169192e1596d7b2cb8553ae6eb36825bcf8a8e439d38cd203c68d29096e9285)))
(br 98
(br 160
(pk 8 21 0x1aec1a829f75e5d97d8771c55939e64fb059388fc7c90a44e4717dc7c66eabc3ef8c4ecef3763a13e262c7bce31a9e1590fd6590d04b6ac95b1fd8ad29bec26c3f17bd9653e667947b4af4d59f9680bf62a132516c3cc90f375692a1e94d939341b885f43c8ee2665abb21fd976cfcc9960d9d325ece22dc98a4cb2bbd1b6e5b84ccca5937d81da02ddffde9152b6af14c344d4734e4e11cb6ec86ff39)
(pk 9 35 0x25932129cb41a26833de6a69ebc060486568d326a48d93da4727ecdb2d1d3cd3edd0e748f34246ea2c879a0a41010af18f7e4d8c60ed2123b670f4b4f3ad85f958bfd787fc5f239c703c65bafcc8b74760dd86a46472175ff6e90442c12d0cddb1bd9ba47759ef16a505a8e5ff4a7c843960e334834d393d7fc2d2163b7385ef8e8bf3674a341bd790c852896442d012ff27e423865791dba2f8e45a972dc8cf36eab4dd3cc6d928e8901b48e45ab76c80baf46b744ffa0ffa91aab436adde8a856ee42d35e287924d28e79536cbd399454f4264765b7fb4692d65e6fd197c6e96db85a12d24bfd1e529bf45f04dbb2dbf2380dfcf2971514b269f7965b7e7971b76f88f744694f3f6794b808b4fbb745f5fd68f25a24ce4bd1c9246a02538e74e266887f5a48a77fce3e5e715ff672ff7a073139ab643553635ef79582dd2722392dd8d3e5f75fc92cd7ad8a78e11317ff670dfc1446242313be099fdfbb99be016fa1e48ab4db9eb2dfecfbd3765ba1a390f798242b47118199b1db9d7ba6e9ba35865bafc8c0c2acc2573474c788d25f85acde7ec970fd9af58a9fe43e19cf5))
(pk 8 26 0xffe987316908091bee096971d7a1cc8c5373f5adc3647a38e16d06231270afc36dd36db9eb3fe337fb18ebedf89e66ea382bf583da40d69b5fb69cf50d3f6c65ff8401b7e275ae65bedeaa2843f4d4924360382b7ea470e6a6d8a4f526f161ebece1dd168be015f8279b2ef4f58c8452b7f20107d68f7ed3df16c5a8f216c9249e9467e9197e1776a3ee9b22dc76cb4bec275b929ef29d9c75a778a4f3421b10bfc7b433ccaf23490b4b77dc3153ada51cf2158642c673fd36a1e609a85c045ad16c564d8c9e7d6211bca7825490f02da9f11957511a38475ab966ca6dd0327bed96159f79b736addba47757db2c5748c1da8f3acff6c9349e63a63acff3eb149e87b04bbdbacb03ca57e2fcd20f399d))))
(br 166
(br 102
(pk 9 28 0x1ac18d665b5b4d921cd76f609835fdf6550a53479eb559fc649c2b442166eaef9ffd42ae5b7ca6a2f7f517d8a06057d57d1a2a5d4715f0612df2ea1ae657e885924e16fd998c66f32e07f2eaf94a189cd84bf53977958c7be31f55cf4ccdf68d09f11fe0515b7ca7446b67b255335a485ef2ae59a68f54f4a3b207721272d29b7d4528262135aadb2df0b3abe4fb7d4dbacb38e997e8612b9bed47a9d41ab51be4e2aacdda2b7e17736d15e51a1512cb1edd7a13e956fe65ef91a00aebcb7e5de5d5fb2ad5884dfaa264376acb796485da4d2849f6b2ad5cc3d4dfc3887d74c4b84c4b542f44c9aa84826b427118a84c86898b9634f511555ac22e0b7c1a75bf98b0b3b2163af7d67e4afb21a7dec5f61c6ce9ebe95365c5f68d79ad364345d470542e9174d32a0cab96760997f01fa55a078cd9e23f)
(pk 9 27 0x792319ade0229f2f78df3ac74e21b251b19346f26e1e91cab67fe89b91cfe927f66d1cc3795bab199819354ea6c39c3ce242ff108ac1e1bf512b63469d49252be758793a92d3585b012097ee2d98f13a4a2a43a3c70b6fe045da957f4c26f2386ca256f24ecfd391a9e23811b674920ae271e89063c394af188d1ed9421688c1944aefc45b79dad203762321e10fdfb51c82e749c9e5fd4b642d0215b78dd47e20a0615a9c87b7b5996c9819bd0806b6469b74dd996133791cd646df79c60b4042e565fc4fd9c51ebfea11c849f21755594b393495190c3592068d259ca84e7d4854da751ad42b155f81224dbf2b25d3d0f484952cf447ddff180fc846a6dd2ac93497904ba136cecb0f4942454be6ce9fed50289f8857f48edd26a75f6a2f20d8d38dfcbbcea82cb35b69b2473eb778d74e513ca3e1c517f5b5c6344c86045ff487d58a412e9f425a2ea4eb59757266da411393d18eb0f232edf50972ea4753b89d53cebe54471bb252364b181fa603be751f8598a093f55e9a62dd5699526e75063cc6e59c4167c55da2662fd84917e37fa7d3b))
(br 194
(pk 7 28 0x4688d4fb93ac8d34c6b8808d45a5d66cd70dbe29cac6b3946a329476294e57a89e75e08e21662c6f92aecb4c34e7d82d20d53ae5ce1324843ea4f8d25154723559d70b216ad5d869476285f93ac56c4471e23d4e3560aa90e0d475d8af1861dcee31a16c675b141a5faac47df6fdb28f5dd11a53d0cd964f53b28bcb9d0c56f7bab7caa153e0dfe9ef2306bd)
(br 174
(br 106
(pk 8 24 0x7bc2ea7d9ba6c6add38fa67435861c8f4848f2362b2642c40c563de4bb19f775dcff43ef9237f93a464222a1ae5fd4a1f00e19f5ce75bc97780c4c844249dd1af3643d22461b15934f5927587d8f2e894d9d6cc4613794f87a9d0af1cc6259d75a2db264f522b2955bfa39cd2d7997ba53755b4c71e1af1ce896426f612d7b6a181310356b86dae2fb2155a7dbcc793058dabae727b26dd1c87de5f6ab4f90fbc130ba56393da30ac3e627b7929a155b9dba5a3362b0fb34cd75e5a4f6cb0ac82d668bbaeb23cde75b3602c987d8d2e53675e28058a8639214ebfaff10b89d6ab739ad2f5)
(pk 9 26 0xc9aa1d44bc7ee034e4f0fe462292bdab6eb0cff47b16425a7278d5ca0b69c5cf30c4f0d0b508ad9ca610b8ebaaa2ad0d8d6ec15e3b61ccf49046bad87a9e85f5d3adccad81394558aeb649bce7863ad8c344695885a7592b49890b32556d54f2babb10f72a755b17a834316b861ad0e4fbf9f6a760b2c5cf26647ba09c735f05e886362d61b5d996c527d6c6bc9608353d558272bf74ba2a2f99326cb350d55676278a727cff564ec3909ec75baf4675b994f54dd2efc61d7e7149ccbe61dba768664a7ce454c9cc434df1c90a7f48eba3c435d7c28f89ea6d0fa9045f0f4fa496d4eb04116554a3b7b275ba86559b945d557886b6e9274e19eee281fab564e63b559287cabeaadbb2ec922e550d327fd055917e76eb8a7413cb275876c987c15d5441ba469e77aceb6fe29a51b18d))
(br 160
(pk 6 17 0x19b5f9563168fb04c99f17fba5d8f45ff0619bb1a6ce99bafb3e925a793a75a42a5f1fd560d)
(pk 9 27 0xcdabc57c33e92ecdc57e377d96439a22a429f2e80774c1de4f049ef46e6cbaaa4af239ea7902422bc34394634fae4e3cc240d4364e8d37ab7e67c5ccdfa38d64e3fe493e64abc4c9f3ac75e9b0e1369068fefa2e91aa84c5f6ea7acd2509209e435a4bf9d248726b2121c69b2bfa2c4430d7fe7b235188dd602c98c4b769e40921c55731add3587efa6284b7fab7e0d3694dfdd18bf10fa58d220d7ae74842312a2f7a18ebea02c54a1f767316e717cccf361c9ddf795db17271197e924375236fa746e08a99a616ebb561cf2796bdf232fe24a35651ad28b94f22fb75d656d93515fc340d35ed79e57f3318b7df7457d83e8e547ca1a70d7be394346a7c8ee4325155ef9089ca2dd3ce990e4e0850fe4cc9e3354413e92fbf3675d66dc2a717fd9a8cfaf597e8e8822aeb3cdbf12ee90dba79b7ecde354475ef9ec57f92117484e4fb3ee8affa635b746256cf3138d576cd6ebadeb3d6ada11d7a73fd4095ff2727c2ba646c3be97fcbcbf84fd9829b813a209feeb4796f7ad8b1ac26cfd0483c0780b6c99899fa4f6ffb970c24b66f58407ef8d754a356310d3a9ac6abfbacabbbd91f))))))))
(br 120
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 134
(br 127
(br 174
(pk 9 24 0xeab5377a9c82132adc905be2f95e865aad0dceff62d4aa5bc72ab4a3c27560d10ff32e418eec46344fb8674fe714f22df4692351250b314545a2fbde7d774895aa223ea91338650db64aab1e0fbd68eb4a1929eb7705a7894fa460647bbce83ebb3501695d48c0caf3b887e38ee76434f1ccd20b12fdc1bcfc466dcfd4960d0f9d6becd34bec6b727d0371ceb5ae5ce5d2855bbc3942f88939d893a8b8bb9f38f0a1c4aaeea85f461b337fe117490c6e03db19bde1a7cdf51e09d59f71452a321e1abb69b721e6db7aab891efba52c225fff9c5be956ae413f99a459cdfa5de73be68b66241daf25dc5f6ab3b90d1f5da059d7481636b97adb41a738dc8c0c4f8f39c87c7a9c8e74dd479b7afbce72a0dbb9963b950dc0c3e6fe93ac628c86b756b89dfad16b)
(br 180
(br 102
(pk 8 28 0x78b12b30964d9ba8a45f109d560a0ad9aec9e72bd855b55829c7ec9f6b00e95b6b7b258582cefb6c8dd7f289f69fe2711ad7c2b125fb1417e61c286a3b26c890b130f39b6ff8855560b337ac964f2b2ee884ec93b19d5e3fed2cb62a4bdcb8ac96ab70a8b2cbf64b459184da8b48b09c0f0506436919c96ee21c160a064b5584c86246b7109f6ce345eb3c8b49649ccd7e5ff7e2a4f3ec2dd9770b52f1b62de20aab3baa1823533a564ee795ff12c2729371cb927138b1fa19d8b38891ff2582b351d829f425ec3709816ad9bc795a41073bb1b6f62af5b26ebd5aaf57d8a62d12ec286e03137cc0a351235a5b1)
(br 84
(br 121
(pk 6 24 0x2b6f9f58af213afd4db4d3992e66e3a66c49bfb76e83533e20d0cc467359c4d60b1d9d69e0ecac0cc50c9e6975a58b9e2ee5fd6f3e15ebf13d99d69fe1)
(br 217
(pk 7 29 0x16a67554e6f5bc92b364b196692f2ef045856487c266df9270cfd8978e63373b593a66fdc9657a3ae6f33da7164d5f68b3343a6c6dc98c86e8f333781efb53bcc88abc981e8f7966cccaf3ba9c164a7592deb095f87b1142c6a1a8dcc7144b1bbc4490f6fbc7d6fb64f6fbaa97ed164bcdb22e135ac202c366f5f8bfd97ccc4d606bf8cbff57d4e8fdb)
(pk 9 31 0x1bf01e162fdc555f36c8abb42f6caa0c646f338bf66c966a1ad7edb7d8cf22051ec48277cd67592fd20dcbfffc0a970277d22ee38f2edd5c97ef22fe739d3699a9b09c643982ccd894e6ebfeb9fb9b20e616137390ec11c7e6d2e38ecb5aa1ac7839b34ee4b8ec55224a1464259d7af975e8960f4f0eb259ed7e914c2624bbec75d571deb1903dcb89f1e3d6bf2a7da5e0557827db5edfce2db3b99b853ecb35a44d255f7a70272797ec9bd7c44b0a1afcc0ba435728a8b53a75446acb6b04b6d4e4f5e81ee20c13ed08a6b7dc6a4f48b1af9735381eb772e0b2dc4ef995bb22a2f7c3702c666bc4545b79a5df1443c115b5f891d9340b578bf136955a89b696711eeb69738735bf6592ef7cdbacd92add564b3ef4bdb7c7632f440b4b8506a0bbf92d44e227c509e4b0adaa27fc05a7e6e6096fb72c4b64dacda12c517f7f17fc7d69f0550a13b57e4f5113f364a2799ca8255f488ecafcea7d45a497f736a89779c4155f123392d8aee65b37268e58f56b6496078dcc5511edbf124b4fb4825dc4f3bb595497daebf675cda6d9b6174585674db12c2a47263782f143384bb93bf704b6caf9bf15f736e1ec8bf8ebbff2b)))
(br 96
(pk 7 18 0x2d093acaab57725b9c36661333787be775bae40c9673bad9657cd6ffca9a2e745a8b7ef48efef34c8822e9c50b41af15bef82c16abdd6cb0d4a92cdf770ab5afc550b6ffb7d560a621b15db)
(br 178
(pk 0 0 0x0)
(br 78
(pk 9 28 0xcd19df7104d25b5a06e1d9cac35c139dd6dffaa5faa6c8f7db94e13edbe5bf33ca1a1c4389cbf92f662b677abb20d7decd09c57d613abf3562079545b9a95a7530b65a8b09cc42c354a0ccd6fe8faf8cdf0b786a4f4b3e67ceaa455f2533db16bce5e8ae5b64f64cfbb04c473479a5d605a5384ec758274bb95f4b0a37e865794570977b0596df37e24dfd2bf01d14f8c19cc228316a0b0d89337af4938d7ff17e9a3ddba9b4fa30af5ffac12ee5a2c499277965b4a1afd0406371544a5c9dfb80ddca6c148faf80d1e1309ad9515b126f2fb91b4d525dbf33317ccadc781eafbee4479fa2732694cd5f3e95b0b03c0adea6c97327ef17a4a17e651159d0af86e165b7ef2252a4b31db32c6fcfb4335beca7c8ceebf82c15ffd0c5a664ed6dce1abadb6f58f65f85d53644e7d36e888f237ad6e9f6fc96f65369b488aa2ad3b8cc19f768de35728664f7ddce7588af6a2c4da361bfee5f89e6bf36b)
(pk 8 30 0x13a55da3387314595e66d9192506705b44f75bd66a2fc1e0d851ba9e86243eafddc12e71ba89045f8a84992f7ac65b28257856be70e4cbbc6da3da86add57db272ef8f593eab58260f0153fde2be87b5b2439f596aa9d15bd64a4f66c93b751d19123595b355ebde5a35b3fb84bfee16a1db4cc376c8cc9e12c56d86ed9145dfcda0a12552309d59dbf3844cfbfbc96cafa55f8153cee6c8bf6b057bdbe9a1611831b034f92dba1286d3695cc8dec1b320582dab39d843267da92b657a6d1ef84264b0d9c3e5b26a17e7584d0dec24ee46bd2aca4e01d513826ad6cfccf9dfc05705ed7e772351075d5a13df3e86e098586ad645))))))
(br 102
(pk 8 27 0x431506d2674757653251abc97edf867ad32688281e1b75f1abefff15f33b4cde43bee62d4705e5930cfeb68b17edd7cdf68ebb4d3f76ad97f5d83289463c159b126db4a16abe1cc959f11c63d44f667561de1aad5a2fb7ecd14528be9f6eaef7ad96e168acd998ac69776ff4df33d89095bf4f97744ee6f89e23fe71fb310b2ad92c8c2c13aad4539be6a76fdcb873050325e6fc1e267fe4794f04bf12dd9bf7727d9ab4c4e215f63fed365a892cec71bfb494d562284c7fc39d59dd96d21ba1b4c6729bec7bdf1ffbb34aedacaf92669e4c8c66d7d990e89eb1186e67db0ede71409d3d447fdb38597f3b8306e479b876f2a2bfb123ccdddc288ea9d5b62abe86e1312d5dc26665f897d)
(pk 9 28 0x13c1eb7e60b9d2ceb6b6c144a6472f1d4d97fc5332ad121ee3b795426ad79f989de2e3dcc6f138e33ad16c56d93c27d31726b5f087aadaafab77a36f68bcfa050787f23aad241115a6323b9ab5b361b84c13bf95e150a7089316899837e717345921a05178d2267583c461dd7efbd5069b7ef73945d6d21146e69bb3310f34098bd96d3fb9ce8214583516db6e778f69d7acebaf90f2d89da2183208ab3ff720bd3da2b480783a66d0d08be55a665ce6cc1037ce880b453a7707835c11b81bf9e70349e86afbeec93b9359b858af4f82c3bd560582f389803fbd14fbac0b04bba88ee6adbebdf621a6dd44aa8df61786e87b9c19f41a0b18b799c559df8461ddce7d94f9cb85aa8c9984ca3e78858788f438dfc1f1c36609a8a20de2673c84c16c43503dc70d9dd726cf10a66dc41c48b3b8a2d488ab9f4a182c0b31456ac340bfb8fa551289489bfc55115e2ee1a9884dce7385b6c280977e3725b835c703316d99f7ce21a92fa23bceb6dd60cfa4eb1c4b40d45dc9ae72fc7585945f5b662d74e3b))))
(br 125
(br 152
(pk 8 31 0xe56ce0d4978fe43a2dbd64aafed27957390e9f236e92c28b6d93d93f78c9d4acdb939ba8e7bc4e0936fbefe2fc0b101befc4ace1fec87f0fdb62d192572e13b7e4f03f06a2d6bfa9b6cb8de9b4d62f8b4b080a446bf7b14964fe39c719c67d0fbb17bd8faabe2d7d827649ee2351fc2c0b2be5fb157f62c6e3a2dbedce2d09dcbef83ee6a5a6b15517390eace13d4fa4771db64abd6318cd58b9709e1e1b39adde235e65914091ccd4fa514a51475eb8e66958c745ad72f58b4c6053e285ba24bddc030fc871910b662d96d7b452ef25d8bd54596974e5fc06c41e2ef64bf194f496da1dc8ea24bea13b7e2f8ab1b2711dadb465343f8f)
(pk 8 26 0xa2c62f9be258aad6e063f9ca66db4b467059542ade323fb5835ea2ad92dbfb45fc471f8ac471b07e0c7f3951b9c2d4b11dca5f529b9da60c3d56b7c2b5b0df08671b7588b0b84377637ea91da622adc0aa34717cf64f73aab7e3f1ab5de9b46b70be6dd09c364f1fca87e07f2e60bd6e71af35c3cebb2f21ce474116ed337c25cef82dbd7711d613853c910216ec9e4833d3ab68b9fb99bb11eecf80677eadf93cd61bb490e2d792fc16350991f88bf11d025f8d6ec87378cb8e01378d5a764537bf474d6bfb49dd3ea2692addaa556ca59187e3b92316c8c5a43b9727b368e847b6e4371acc7d68887dd197b52cd2651cda09c8f765da78be5ded84b846a87d7e3c91fb2f5cedd708186e4b2fc4fde99a7))
(br 115
(br 174
(pk 9 26 0x7721e2f8346a1f98abe3249cba8c370111974a9d79d5a188fceb546aad861ed6ec62a2fd55fc871fd227d0fc64dee20b31db0cbdba29605fe5f6de44cf9aff9ae5c67195e31aa15315fd9fd6cf7a58c6ec2f31bd8d4c641236991289dbc98d6fd462069acbaa28c3d1b0c3dcb946ecc6af791b28808379c865d7cd5af2e71d8998cebb6ccd21373805890ebeb92334f53b9ce567ef4ad05f45cec39edbe1321755c92c290da4267d9ecd69f7bc975b90a7a2f9455c8c8ce8c478c87ce061b969f700b7ebe9f04c0fd2773e935b89a77c2b5ab2d95e5a16b8d97ab46a4b1d9277917defcb049bde8233a7d3d21f5f2be44147dd96099150f4822f4595bdb34951615d95ef21af8f96c390e7c75cfe1e2bcd7dfacb2a4c4a5a35b8a098cd47620a5bb8645a8463ea1747e0a2fb0f7f28d52168b128ac87332d378275ff05bfe75132ac3cc675afb9de3645bdb1aa31bfd50f1b90f71331daf46a71f04363c2fe668b3f32ee39f4abd5e4536f84c9ab53348d9de0be44429395e230df89b6044635d1d26fbcbd87a0ffec625f3aae9c4b4692d67e76eb)
(br 180
(br 90
(pk 7 19 0x6305163f36ea86e63fba7d188db6ab738a899ca078d411c5b417bc5abde1303ebe35e114af0a31e0b9c7e4b11bffdb7cc6b7af2826b5d9ca2af78ec1fd1709557e4bc9621d5b795ff6cdb0b33142d89632a2ce55d88aad92ebeeb1d604c11ce5497abeaa4b86a25d604fa6b61b34cfafe57dadf333059c20f910bdc135ab68ca8b7ddeb738c88fff792d)
(pk 9 40 0xf6150b749a464d79ac074966092cbf465458bfcfb942d66a6c56d1ed88c082d55cc6671e1015bde074ee1392b67268935a99b4dafc24efe609ff1682beed354622d9a770935ff4fd57dc49b4cfaf3f5a49a4aafb1ffe25b026da1e117184c955487857295bcdcaded998c97ebeebfa2d8936a2d22d4496d5f6ceb986d7ed2b7114fac6e202ddb959b80b58049ff7b69b19f4e587e7e43c6e36ea9bf4d4b21b2cbac9dbeebda61b9f42660a6a0b6c6af92a38f2a97f33bd715cd4d883a418e53d80437e2633ba7c044a64b402963b86e97077f7d5db2aa444ae666eb08c186c376f90f05236cec6b94d137cb2cb99f7dae603758eb911349f1b0a30102c7d57d81355d6f61500cfd6875d5e26a032ed1e9f1383caa75b8b4d7357d22c337589c976da18d68c2c47e09ac8fadbd69f2589ab09ec15b7b316bf99cacb7c2682d826967d5bc7983227fe7fc919f2ae312d2836de1156112ef4055f7de1e09c1e56c8c18bf36175f1c2d3bfcc3f))
(pk 9 32 0x79aa12db69332592abe86e381e19f7e7d5cc2f379a4357de8b9cafc6db3317c6496023331635f79ca7debe079f72a0c1fdccdf85f06c612f219dec035ae717e3d07a372b64baf8b505bdefb80a095806830c35259095e2a02178506e3556818245e2357aaaec1bbac85e43ac820f9c03470c469637e0d9bbdecb0f4498eb42e76926ab6e406670d48d925a86ec3b2d5a07927a26fbd7cc0b37a66df03d5b3d8e2c5ee73ade5f4699eca4db607449649c048cfaeb43019a8b09ca85e7d1fc961f91be77a263b84e7c20bba887aad791ff73d58ed894986d921ded3212e86e1226ad44115e5a94cbf17cba130901e57b4b1bb85e1bb9c96c416eb7ccf69f04fc8c47a1ed8c54a6f992703dcfbfbf1d6fa4f99dc47793806af2d4fa49d5632d35b86e33a186a208346c9c765a7fe1ec0d18fe1e99aa84ef9de85696ad87f5ef1c51dfab11898c4ff9ebad738ef3e09f95b8ee1e8f)))
(br 152
(pk 9 31 0x364539ad0f16ffc87e352571d0f64e4b739ec9a1b94c8c6b70831c749dca64d034784def56a386fdf78352fd2cbb7b2b21d723d92e8cba60c784a7cbbe707e7bcbb15f937ef0ae5ffb2d8734f816e8048d986a9fdf37719724f1bff279cd84e3e631b8cf8e5f8ba2404668f88fbdd8199aab9c96469417faa9a07c2eed20bb9b4ff11f51a3996dbbf74797f35ee125e1fa559105994fb21aa309f89a7cb81f351fb494fcec52e408034e9624ecdb178e0d6ac3caa87035e24b6eb9f4cf6aa631bad469ab765554e7b38a30fc2c130c8d7365549ca63de90ca9f9c4b579574586a7b43d9b87e4ae3d6700c7afce79f4223a7cc6d35dab4ba9f256c9e59325b33059a9e2ea8827ddc2159427b6d8307f7fc4e2aac946d22d5dc354b31882af24e4a4d25a7ce56cb4d1fce29f9d5f6c99de4b2e205afa86ebed9655b2fc9392ceed213ea3e0f9f5f64f15a3b4d93b9d0f3b)
(br 160
(pk 6 16 0x3325a9301d1a959972387e3e4dd5ae392af42ef25172bbd4ffdf47cc9ddc2662c7fe3f5a1eb379f31)
(br 167
(pk 8 28 0x7166fcab54ecdc27c587a0fae982c7c5c23e7d26b8e1387aadaaf256edd15b1f0b73f50ba2f8fa39bf864750c0882322e47f36e713e1b8ebb6b13e7a5fde529c50f433eb1b7dc747af5ba9ee911cdf17c8f6b64e23bff298d51daa1b6327a3d09e24d23a5da70aeadbf0273666d07a8a6d28eb150de5f5dc09b7d180b144ac5bb71dcef0bd4e57ab4466a8473a156b24269ea19ced623f93a9080b3743109a826ea16e7e110eeb10828c77230d6475eaffe2ffb048e4e68cdd5312ae904c9beb18f88e3d73f137d8adc232e8ff93d93c5b5ecb265d9faddce02771f736f3d420b747d0f4267)
(pk 9 23 0x10898492dce4d5594d6e1e84bbe868e23fdcd96fc3c21f22b7d03eaaf99354fe56e13dd9ad7a062a80f09f36fcaf7b09ce1c919a1c3f0910aaf191c6fd867cf7ce13646a71211f71d9f806a8f70f10d69359bef9b2024d73a587beef7cdf410dc0718847e2180ef807886e1fa3c7f5108d425f323a18270b6234aafc91c375b81af70e17fd4ba1f0926aadced3b906a3e33adcd9eac943d3d2fc35e5f0c2f67e238d6a99be14ac894ffbb9f737e4b2b2516ef655065510e5fabf82d30089b2f2ae48f8569a216975e15c74ba864b6fc04ee3f03f42d9251a90e4b05b252e0f83e844e0fcaf005ed7ed90957d888777a8697b26b7494c6e4daf438963fab3b65ddd7b58baaa3ff438ccdfbdba9e94cf7efda427c415920bdee3b657a02afafe3531660bfc13078ab384e6b26884afc6b73bf58f026716366c1faa0b09ae50f3ba098f531a3c266353ae439bbd1c8f36c13d7c65b2337ef65b56ea98d9b4398f9723d1cf78fc417d031f318d47f57c2f6cb10a6f2d8f90eccb920a1989990f0f33a3)))))))
(br 125
(br 146
(pk 7 27 0x53af5ef47151fb4ca429474f13cd4e59b56c390fc6ad364efb7992aecff5538ef7937ea15d90329f8addbf0ca89469dbf5baab24a77d55c6956ab8717745be3701b8fc2bdfdb67ee17109c6a21f1948b4546f9be828eaba265abee22ae1c9cd9f0e198d6c9be31c64b8be5d168ab64e5bf555bc78377b)
(br 158
(pk 8 27 0x31637171db2238728366ae6df8d50f6cd16f92c8dc70978db4d94af2bba71e6e3bee2f93bc2a62c62fb6a3b65a63f7598c6ca77f9ba3751d77b6c4dbd9c2c9bc6a829cc9725b5fd4db0e6f9b0bd8d9f4b8a454db0ed3475bf48b0b23525ee607e8ea3b7ebb61e1e7588e164be65b94316fa3954c273ec8b63c064388eb37ce5f292ecc86d22173cc78d5a2c698f66db2f59523cb47982d3dc78d)
(pk 9 28 0xd953fbc926fd13aceb3e01a87c69f16a35b48d06f3856f663d23506a3ac5cee038c9e2ab99a79c71e9b5ccc6f4c71e56a8bab788e82f9b8d7356752313377753606138c5d6393de0416172927ed91f3e71ce39c9c7469f478d5fe294a3f471be7b627614c24ae5c2771cd31ead3aca4040cff5ec3c0c607de5675cc5cee3ad2e911d64745b64a3f7115a351dbf6fb67ec6fc6a9b17d8db22daa11bad5154f80b187baa4f0b67c5f51153fd8d7a164e58790f47ec9d77c060252d94d29c5cdf03e215a3db88f00915f762a764c439f7391fc6a171571c623a7a1efb1682c568d2df7ed91b0378c395859fb26f2fb32f56d3ae6ea26c7b6cf647c3c163f71470e4adbf38c688da77bf7c2ff8bac2b57c78b8f378fdb41a022d3cf10e417ce23df949c3d1a05a35298eb61b18d1cd9e3deb2561dbeffd1adf9d6ada6b16c91b6e06fabb)))
(br 127
(br 146
(pk 8 25 0x3795647db536520ac9849a5def31c5791faed155db646f197c311f2cbc581b169949b1cdaf339f64777b17561c0d0bedb2fe243c1bf653d5559bf6e01a0cab0e3701dfc38954735219f54d108e0534ed95ef5f1558d522cf5e5b72e3117a21552a6c7c238fa78abbe5f19b1f2d1bfa269f1a28f568df41fbdb1f79ce2fb866de5e514b8fbef3ee445f07cb46f4dc07926fa89edd5cf5643510d74b251eaac3bde91b71eb622f8d51ec98b5ce0ff1c6e0fb89e656ebe1a43c7d36c7c1fa2d17d4bb6399b2d56747a93aab5bf21c2e4d739e60662b9154f172b7e33e19bf1698fb7d964d2981a9dbf568ffb2f73bec2a373ee4e67)
(br 122
(pk 8 25 0x976ebfb275eab43713992e058745d49e31df937037dbf60be37ad2893ddc63920dca6fe6db728adca6db0bae4b7daad98b2364de96e75c9aa0c6236750b714af2495bb3725ab6df378ada93386716dd95a870b5f5a2caacc52c99988a2d310d8ff90e64f3e7557e6c2d64c49170b0dff10ba6c66d98dc33d116fe4e3d4f6d16bf94c373cc0d76abb6310a3e17fdff859277b6766d5a7598b75ead94c8c92c9d9287a88946f1e4d)
(pk 9 28 0x46f252279dde71603ad219777f65abfd47c9af781fe34e66d6a558f37e43c3c5546362eebe4f8daa90fd7b229da67196534347e48aaecddef2daafb8855f5b2ee3aed0abb9f68992717afa9a865bbd51a86d5f6ca59d4f587eeddab4caa364b1a93bc87bdabe62c0ca74d36f677c57ddd1c5106db392dcfb69a62df8a3b6438b48e9160d91cf375ed20d1aab6e566e57db619ffefb0e6b98d9b6eb36c5c09f6efe24a8e68cd0f4e28d3a506f2664d457fd91285adec788c4a28c1ad34c22f8ce45bb73db64efef11c593de71df837930a5fc124cfc53e7997e5fa71d30e6cd3105cd59b677bc14944526b9d3c472dfa98c3c2d2b6877ade59a2ff92ab5be2d5fc7c7ad27ffc2b1d367e5c920de2234d0f5ef1a8fe10e1e97e8ef17bd44eebf82ae62a4a66171fc934e714f2b70faa1995fa2467b1bf7e4f192ff542c954b5886eb38580365b8e75918eb234a15bda22d278ce1bf89a8ebf22c31e2eddf7c33a1c6f7b37f2433a88597ec418eff126b65c71b1f44b7723bd60af1a206316db2d48725666d82e9e165f8f8439be958aec0d0625666da3c6d93da37)))
(br 121
(br 157
(pk 5 13 0x31bfd55bfea63791f02eb4c72af4ca6492326a9c2f)
(br 152
(pk 6 29 0x4943f5d9def6d87f7991ccc2ca5a67fa3d7a4bc4e20dc73d98eeca702d9389a9561ee76d2583e3711c5e4d)
(pk 9 30 0x3a8ea638c552bfff0366cce75df8f95a75f5dd8cc6e635537f7fb4ffcf5ddbb9c4f5bb95eb7268b20dc77177a9bc7cfa63dd299becd99cd277798aac769344ef079b9ff857f56ffadbaab0f1f6b63baf4377f9b4366db74b1f5e52438fb6f7b3775258f9d58e7fea66f56c9a5cf69561e325b64ddf1b8045e2bf2724c7a9c6385363c3c171088a639f657e3365bf8abe19edc04979be25eb725be91c77caf474f3ebca67532f05d5771f0cec6b96e9dda4a6fa34f5033eefc43d8fb471389bcf33ef51f6c9dc0ca6da626e95d38036eff1d556dd1d2595ec9e3c3750e63b9062f01a68176fb1b750f1ff33a732510ccefafb8ac96df9fe374633631f325291aef9be3e24ca6bfba8f993bf7cacf39bae55a4d0bcf71e8e20ae50cf6a6c5f4e6423edd249187a47f52999cdf15f9b67ed366e5d559048ca6799c7a87aeedf8ffd7fe25338b3d80abe7cf26b41f35539d6dcb7da3b9ba8649233ccc556b9af4a6676d31eb60b266c9c2ca724f394eff0bc9a007e66f7bc858a9d0f11f0c8cf64d75197bf697a0b38c7bde5d21233dab47c4fcbb6e7f85e53479f)))
(br 102
(pk 0 0 0x0)
(br 157
(pk 5 18 0x17a2285c7e35757ccaf6fc96c906e331e992eaad917cc7)
(br 119
(pk 7 21 0x7555bfb9c3f63064d07fc436d925863c366023557c2f3acf85f758eb1b86311573333ba9254f4963f09c3779c62b0bba8d49efbc75baa698c6e4b291057109cce88ef3eb75db7d1c05d8f967b6fb249ae72986ee2ab4f4bf258be0631b797eafafe35550beec8ff3218042f478f)
(br 174
(pk 8 31 0xa2d275854eb0ab2cf364efb3ed12b79cf2846eb90c53549bec84ba06b9462f88eba9d22b90685d76352bdef758adce72a3dc718f237517dae6b971c2787863758ac918fe39bcf618789bb6351051fb6f599a56fbb8e7585c0447a475a1e891ec63995e519135165f625cc1bc7f392252cc6247d11ab48c5d611657ceb4a65a1075d13cdcec497c8fc3cdd6f64791f978a92ce2c6a51572465dd1df3debb9f0bff1c950f1fb9cf6df4faef26065bdb77273a39639d0c93934cf2d37361010af92f2524e3272ae57321defdb438fdf36d5e060a79b143d4ec9fcc1d74d809bd0f5cc467595928fc5cc7ecc75a93d82882e5c694656758088dbc27333d95e1771f6dcebb6fa7fa82f03b710e21d99d69f0b)
(pk 9 32 0x10f8d9a177dd7f31fbc95eb056382b417bc6e4bae65326a199b1c6d5b31f51d7e6e3455f36c43b1c2ca34ec405d38fc2bc995be3aabec21c2e01e36275a21b64c463f3ad556c92c75e81e64ac763b6aaab517d93bd931aefa9c170f739b6638d43f5cdf77bc9592fb751885aa8bec9b8eeb0db126bd6233b9d5aa23729b26ab71d0f3e8dba251a70c7ff339d61b46f98bc0ac5faac74f6e319d5bc9487d536d882a4403d22cab606ef782b1557dbad8ee753dd97305d8e4a867d06d2cb2e935dde729ed0f2318ef8dc36c928efc6f31c2d556e29c0745a4cc6eb70ffd564de8eb01d38fc626399ca2b72bf765de30d99acdbf2accefb8bc31f24eb71ad8e2c711d38a70f5bf51d5d7ce5402eddf326bdfbe1f98ee717c8215a1b19f1f3036e38d564b24bdef43c6e4ba1a9b06e9465731a8aef93bd5b379259382aa87e15b78f)))))))))))))),
(br 146
(br 127
(br 151
(pk 6 25 0x2deb636bddef5709ceaa4141272e1537b72596e3d6f2be524b6d1fc2e9de1bd4f6eaa87dd863f5ebb5315c5ec93293593a3add6f9e63db055e620f83)
(br 118
(pk 5 20 0x26ec9d0f1fdb2df5cb9d8237ed288326822db3b8e1eaecd21f32058669aa65)
(br 109
(pk 8 22 0x378560a3cd0e92709cbfecebb21db94a3cd922e2543b23820b992dfec1304f04147f39592fba70b5eab91364a1275a24b1513bdb30e972de64db8f84a25f9291c16d89b5cdf6b71904e4a03171f6385cbccd9e1d2e5bc7c7f5df2e64b4b28142585436ce729953aea2ef7ae5ce8e1978226b709394cafb238ac2704b7887a73042822c4989bda63ac2c9def27ecd277935b691329e62b12a39ca0bd384e326f136fb72e3d)
(pk 9 34 0x2ddbdb24ef7b08778ab27269e665b320a5ba6ecbd929f2596f0ebecdde5a86c25e9a75d807b5efaa194f9e64bee4daff0641b6a38320f9736a1c75da9164b1341463e4b044d3e53ecebb04de664d501768be068e3048e6097f6982c73076704c4e24c0aaefb3dc24c5b294d9c8e9788748e364a7b6d1267ba752243aecff6ca1e562a2e3040a9102ba8a6f8e06ebd1c08ba73cd9def160d8917ddab2416cef58bed6cc31547b995385d0dba8e61dbdb27b69b2847db04353c9b594f857f8d73cccbece12d5ecf090302666881b0ba5e8ed39229b3fdbf6b297893b93a9ae7fb8e874dbd9c8e2b054fcdbd912c8e7b9292e12d65222d5fe0b9384732db651ff4e23b6704270968615c2ffcca49df776a255a92ef5a9b1c9fe57dee9109dbc9106c2a1c7c4b0502abd4efb15f551d36bcc578343dba6da22a4887cdbd20f4f36fbaf8605878150e65567129fc3f9592f27edd097683475db64ab6e45))))
(pk 9 35 0x50b652a71155f7396e3fa9c5c7265433b92f679c75ccf737a9c1305d0ae67b26e5fe7c1fb743a31d45822b3cf24d6496ee3f0945f14eaca53a381f1706bb07e447f0e485221398e6503259ee87b0457b20bc30acef5f10e87e4767f6e0a69b0ec9c1353c9033cc3d07fd4d9e8b7cee3907e1cf59f306e439e752ff056398741f99036288eca5bfbdc275173bce94439eabf13e3e4e9c98d08193a430e97f05b70e76c5235ea2e16f92f2fd9ed957c153e56c98875490829971463c7238119239c16ce34816f39443f6b99d4566f1f9826f1b0e50ed5305ef15ef85601c9d92a6109bc4bd30ea45a1db8c91fcf61fc7e56df3aece73a551136a44ef7bdb69a05d35a6872e84baf512d7ab38454bd7f394271fdf6324dd9c14f485edee6ad31ef9833e1af4260f50397090e089e4e0944c2f935b045875d5226c22b6cedf64ebf87e36697587b1ca2bf1830e90a8935f672a1e0c3671367b2f394f61decdc27c10f41fd68061e5f86c51ea2eaa06f337c024ba59424618ad9ec380c3ad65a496060187a388751ca606c9c721332b049b4fb44a9f1790e95))
(br 162
(br 106
(pk 8 33 0xa9c25d924d7f14ed1fdb6dd1f77fd3657cc95fdb21d4d9d84cfd2bc26af92f688aaa4a3f85c6404ac124fdb6aa177dc2893221247f19f784f18a48c263f8ac65d496c0df6dd5fc2ec7027671ff240bed31d548c840dba4925b635fd3bc1cb792c6485d7a7cff64b6a0cfd9d4d192caed22b1fecfd0992e25ee95fd936a9a7d84c0d92b08dbdac136a12497937b64b08de15ba36627dc02079ed360ae402a406da9ba965fc965d0148b7748ff196337409cce8af04a365172a5baebd6ed9cddf23275ea66ecf988f9a4530fb2db629ece12cf18fa435fd7b66dcf3828e8a95e64899b3b1134f63fe63961196cbd6c129831b59d1ff3e15ee93a1b3d84a48a7cbc9284d26486449ee7fae63e4926b7597ca3484a919212302dbb754d89ac4ddc66f0b)
(br 125
(pk 4 13 0x1b23b3404549bb6d924a1381866dd8df7)
(pk 9 30 0x64a91f3fc173fcf70da44b9890321c7fb7873a76783e52121b6de683e12c7633cada83e048daa1bd927bd4d95d9e1385c6fe1b71f7b7075404265265da2a98e1de027b8ad9a66d6dcb84f6ed919be515b970b3341922de31f183eda83eff4a6d239943d25de4decf4f89321c9617016c8e449639fedd05ae9227f823a30337995a613da6d40473820be36e82d08a78d636dace31cca1b238090abed937813a9d490e024a423e9f895e50da44ba06dd14b6a63da427f2347f016210b6a1b0463e2492c93d84cc68e39f299eab1a1ff4e5243b4d5cde290b31c6f557b88f6c13b4a762643af5363e47036493493e525aec1f524a3927e626f21dc76d0cb1f149f14dd518b6384c533e4f8fdb89a0c7acc7da525382d829f2385e348d339a1823e0635ca66c39ea6d22db1ade47cd6f68b27e43a7a331a0fa5afe3926ab6bb01fcd5fd4ec18d71d48fea6def29b63a47743d84c687c0b6f7ad5f07dca468f44fd1cf29287d5faa9f2b3def283ea5b52dc249723a7c536392cdedd1c87d74dd23a7c975d9bc3e1fce50892061f2345cba6d5888def1c9bdba1fc621c94b09492e490587f145bb769b36aaf9bc6592ff07c085)))
(br 166
(br 127
(pk 8 29 0x1243e653adb43c2721db426911fc374e11394ff325498b26e1e82dc73d9b6c71a5bce5488c7d9d4e87b4cee62c0c49dd592db033da93247c53b20fd36753aa90b18b3f8c7dd02fe5bdae7033b82ca51c4a119d3a87dff82118184fb4da8767afe72845b2770593f190fab45e2901a34d27cdabb37a987fdb27793f0da1e3789c2f9911eb456c950f13a448e117394c5e290fbb83e13dfcdb1375211631ce71e858c946472999eda2f191af7384917aec1d51545e0b0998e7b67b7e9a1406d9d7611568a87ada3db6d51dc0615ef253fd76912af2e09eb61b29f68370f3688855a48725d96981113b042dbc3d85a6815557f21deb5d93f6c8969b17816d926819fc25520aaa7fb1d3abf)
(br 118
(pk 2 1 0x1821f)
(br 122
(pk 8 27 0xb8a64592d956c461767da65364b18fea444db4d89792ed88ea84e060b0f9b4a62ebf9fe4b1972e7bb6c871109c11c64ef34cd9d4faf1dca4fe46299b39fd340bed4b891530626bd80d247e14f56fcf770b24ae06a2cf23157d896288db57e0138b93582a6463611164927687c563161eba87d3ec108bfc531229ed851fe608885c147fa167b8e43ee85313b4c0b92983923f296290aec184ef5d94b8e3d1367f07f53b380cd84261428a9afe9a1120b2cf64962c2a69e99f348c913cd34cf84eaa29850367b2c975d9a654927b4dc0b0ca90fc94489464f613b75823e5165b3cf2822abf09aada9b7519b393ef2dd56727e66a92c293aed9dc71109c0db262ddbffebe5)
(pk 8 32 0x423f2956d7665da47ff535979448b78de87b78fc875f9ca3fb595fc4501050d83f8ff042e3cade2f85e7c2499dd094ca3a30de5f6b2ff3cada6fc63b92a913bcda9bab5d54ec136a3e488c9674335b3cb76561567f697e4ba195c04f71bf6c1fe3794699f3fd488de573b6dbac6524b84ca98e748e0a22183b4151f1d8a050c95a075825226ccdfa929456ce5f8293f4d9ed9208a9893d78225fb7bfd54ad3a9ba7d89b18fdc776a2249ccddbc039608b1cf9ba4a24a6d9a9b8de8ccf6cafd54110a0fdec7bc105cea841f94d6422547f95417ca8e3e552986c8e114d03fb22b0b))))
(br 96
(pk 1 0 0x8d)
(br 167
(pk 6 34 0x5363b4929fe1f6391a17fead37ae63ca7f8fefee38c77b57def3cbb262024775e515964fc7f85c048e7f07ea5546385859c3d738c626da8bb3a8d09)
(pk 9 38 0x8d0f9fe2bcee63b48c7a236c5f82728fef5bde8794d5b794de1771c2b59463df56282f620d650f490a2f099742ef2ba8f82f6da360a472c95c17d17ad1d0186372cbcc479a5d314fe1ebc85da5baeaf2bde2424b1f18c76d4041f64ebb7567a89957f3ccee495cd9af2c6ff092c73947fa357ef2eadd17e25763f9bd48af3a0985ef7aa9dd766f07d94af697dba82f73320cad110958d762662ad2fc22b9aa9e51f090bcde843142720f97fb212d445f2bd0cf646522fe17530ef26e755267ebede484531321e9de0ccd5f8499a536ffdd33f1feda267f6399a7fb9c043d7d94b676d4919aba5a92e1265c6bd93ab42f6ce1ebcae609ee925b53a922f2775e490143cca1fd937989f79d1f85f8bcda3f3118f945426321b21eba52c5235d4453ad93aece9a0dae6f94a4943ee701468582ab04c49fa1ecd7b084d9e7718a9b973794d99060b01f3bac6afe6d42ef28094b190b14ff0a0fcc2299fcbab9bde654703e6e83e799d774260c79ae61de0987fed08fc4624cd496382c09b596387d4d848519ac7c500d4a45ce1126c68639936aaf80b13ca3f87add7943c1465f6c55f8321f98834682ea9bd3a392b))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1.result
