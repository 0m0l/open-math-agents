import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1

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

private def cellTable : Nat := 0x1000588004c9c871e000890003d8004f40007ce1b850001d800081c06fce0b7d0000c800051bc6ee0000d00005372dc1ba6dcdeb6d00116800899b46ce0022500111362d81b26bcdab5d00110800869ac6ae002130002d352d41aa69e0002d0001534ad2400454d1b44699a135ad040043a001f26799d8000cc0005ccdb346719980082400070cbb2c6619533eca1c464ce2b25000d2322c81c663e000c7000b431ac618e62e00167000428002018861e000a061985312c24002ecc1b046298180064c001dcbfafd000688004897c5ecbeaf5000ab800794003c4bbaed000342eaba4003ae000445c9718000f40042a000625b96d2deb61705acb9ad5000cd2d2b44001a8b3acc5e1652f2b218058e001370003f8007016057cb0abd000762baae40014e0008c569598006215855cadaad0008d8005240033ca9aa4551518004e4002fca7a9c5414d2aaa64001fe000a5000288008014851e001d8519458001714450ca4a845294180052c0028c9fa7c5013d8005ec002a49da750005e8006cc00352001c3001028000740005099a650010c262981344be002110002625a9612e4ac9aa544d92926e9413849c9ca4c4f1252969216248e000dd000ce242904001fa0015a4791d23e8e40036a0007c469198006b11845e00199000e78007791444c8aa25000388007b11043c88a1c4590d8006540031c85a144310923684400342001d50003520a824000d881a0441901800644001707f9fc400fd8003c4002da001bc3e8f91f67c0fc3de0013f000791ea7a0f63cc839e50004e80072c00416002063b8ed8007ec003e0759d43b0e98007bc00094739cd000f51ca720e838e001e0388e11de700f037e00174378dd800348dc36e0016f0007c1b26c400196001cd0003c800154003ce001ff000271a2680d233c6999c350cd1aa660d632c6b994368c98004ec001746398d000af18a6240030e001b700043800178c02fc6097d0004517a5e4002f05d974308b91865c0c82dc7896c488b580033c0015e0014e2c8b1166584001c60009f0004715a560ae2ae0017300066152540aa29c5794d000c08002c8a428e000a90004c142500a227e0018b000518006f89c26c4e935000b51324c09e25c5292d0006d8003089424e000e7000e88001589023e001c62388d80014c0004e002290010b1124408a21e00202218858007e4000844190421081116404003b43f8fc2307d8006a87c1ee001581e8791223c0921de000eb0007b0ea3a40025e001081c8718002d0701bc398dc1d86d12a3640016e000ab000620d23406a19e00035000208000906418e0020e188610ca304000e42f8bd000dc0ba2e4000b200048168598007485815e00076158550b62a400284298a5000d38002485013e0011e1384d0a22606612e000df000d88007104811e0018411845800834003f82188500033082204000c01f87d000fa07a1e40035c1d875000890721c0440dc2486c1283580065c0015819865000c6800390300bc1885d0004a80011c003d015855000fb0521402c09e00083000dd8002402408c12844098218006082007e001a30004b03a0e01e06c16835000a2800724000ea000640581502e0a01804e00170048118005f01003e0009b000378007700c02c06815000b2012044002c40380c038050320203400c358042d001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x31000104000000000000000000000000000000, 0x48400e00000000000000000000000000000000) :=
(br 158
(br 161
(br 115
(br 118
(pk 8 27 0x9f098bf5af44de2f4b0040b2eb44e7a394bacda84caf9a8c92ffd92f74bf4b1cde26bf88e02975395fea05652e8d45dfa4b5fba8bcdadfd94af85951d65fc13357d53c38977f2652214bfa02ad7aca62f1f426865a18dccc21e10dfd799a21011ba569717d03bc2614b5376856da97706bdc75b7f4e8026813089ed7ca9338f73b2e252b308091cf1467a2c67c4f1b3d1463acad97eb378da0a3097dda6a9749e72814a50fd09cbc1fed35654892f3442042b37bc34e06c290c99e52e7316e6ee67af3d13087b3)
(br 111
(pk 8 26 0x3b436392f5b1cf5c3218db348626bed4c872b3ee273d08c7fb515394ec229945f68e06f2b23c1ce66166844c60f33639bfc694959fcabea37fb5c64e39e5146582ea2863064aad1174cdc198ee544d4d15e85137f118ef130a0e25fc2efa6617c3d26af7b401c0f164e325d734c7df10b5f9586627ad2ecd666ebe71bb60ff592b7309b4e30cb3fd7d79844a2f10790eec5a43370fc9cd6feb9217453d79bee6a56a61fa6727933c0e3360e890cd085b55945ad8dc1eaf4ad27eb1e59ac936cb70787e6663e316bea4ec4112d940ecd174a253b9179cac4ef1e0c83a1cb90c72b2b9649ae4c23641c36f5b98324fd0d3a302ecbeb26722579975845f4a614dce7a5c878eb14b4ac7f9b)
(br 106
(pk 5 13 0x4e7c3e8cea0436476fb99894269157f17be9687e6e12d7f1a071ce6cc61b5854fe1)
(br 104
(pk 7 23 0x3ff246eab3c8f9e77c49bcaa03b69c9026f1128c5b96be84adafabd6f9eb867ad891cdd9055fd587f161fa76517a100cb8e68e2306cf92a516befa42f59292f5616df6732f37ac84dc5e4be5118bd1e569796fca32e14272a9d638849c2b3c9f11cc7b5b7892b0ffe4dc4a965116c134fbc46e1f3a299c26a7bd826cf80e4b8121c569f42df7313e44583f2f4ecd3f)
(br 97
(pk 8 22 0x3cdf93aada0748b3283ac44d319cd9a379f4d8f5a10c7f7b54e9d431eb422f744c31354e7c76deb92930bfb18d4c539124c4aa24fc16fde39e224e626b35366331cfb09be3e268c7f7c22ae78fd7e7d9743bec2d26bb95889ca399f792972647eeae348a4d76048e10fec62ff807921f9afcae46675632d30803e52e78c3733fe3596e875cd683f2e0affb2d58064c9716d39f6ea877621cb84499d26cd5e6fafb16bd6e4a6486cd21c893a3)
(pk 8 35 0x6b1e5186c2bcac14e8564ae5bc48971ba9da4e76a394fbe23808ffac967e30b7c302886149cbc1f23a9c795465a16cb796d25829bd62e33088134219c6ebcc894ea074605df1bd2c2bb04ed975d8bf92cc29cd6174b28af576ad0d7ba2f792d4b6336e9747e2205e3e17ef85dbf94e3072cde5abb265723f8756054a33faca7052c2e365e58c2f13b7d3ca63e3f5749936b7595e57a63ffabf8175f27a58b0fc4a4ead79398b4af86c5e972600133f7ccc63ade88beffb7f7ac8929b29be44872cdaed90c046686a743a5db1e7cbd966d725f6fc46383e4afbc23e6d01bf2524c8d8d7643de925fc75b342fec7126e99af45a3f89a1b2fcce59b48f1cc5a842dfa2501931cdf52695a597a94bc289735f59b))))))
(br 123
(pk 8 31 0x38ca4363cfda6e4b7c4d379ff63e1f9b38d1437cffec1cd3338679ccb352b589ecbb5c95d8ae9641b8d8e3e61056ffdb5f4787b3f1a69a972434992bef9a1b7cc46b047f59f0e21c17e88814084fbd31bebd12dde50ff62f98427a4ed879f443f7e10ef478ffd9cced27213086b7ced9073a02df69852bfb47290d7844e963f8eb089155aaf23d0c8e5a0f84d07fb0414e64498cdbf67d79224e413613320c49811aa4270d0f06ce96099a9471985d872dc5a95b8c7c1422030c2c133fa8f05768fc42053a86473e93ef95e2d52d34b7180a70d6d58142b8630a66583abfa3386dd18b287646879db753656bc4d4703dd4fc3f4243bd2f)
(br 177
(pk 2 1 0x7cfb3)
(br 119
(pk 8 29 0x55a93f6529bfe83abc2e1b7d4983cfff513a310fa8881e270bb4e261afb43eed139f47f563513bac30fc7df42d0cf07c9ca69f3ab3903a0e3e273b6e0c6aa616dd7d4995f9920ddec721e576a9a5e5589156b566419c78e537798d4d6b87f4dc8ad635f875f5260f5346772d359ddc46333b9f1de78a261874e5590ce6086195e457e1746962705e842b41d8e9d373ef6ac4c3c93b4a60f39a5cd8a71f8afdfc33a9a635386d362d77ab562374ad6ecd95143ea727c3f097e1f768ae7effbe9069d31b32afea6ace2f784683a0e93a5f9)
(br 181
(pk 6 34 0x78750a68be6af439b41e615fef8dd361f9f09fca5653e2cd23dc1a5d5acd3a1b0b8420f5745e2d991bb836ea6d9a958fac436f99146247a752feda6ea47534c686ab23)
(pk 9 40 0x1f6198fd4ed42eaf10938ddc67db685fffbc8d60ad33127e0bde8577b3c5be57bdb310c0e7ac85bfb1c56cf61fd39446544d727347b9b589a62699af70da6e5619b7cfd84e7483a39cd9f0751e290ea130b4c955752b499f6daee1a8d66d3f4fbb2789d14fbca2cf6e18088be630eabdfffba5991f39a3218d5f51abfb32874ac7eaca5e46116867dab4d86e58c33a24c0eacf94f63d95c33abfa1dff49a44fc167c9d2d9907a791e5585fd0527a9a71177c1697364352ff85c148f6faae577e06cdf9e3f33a771bc9cd0d5627dd37c169ebd6c628691f4b44dd4e64548a56659d08696117d0d57e113a4ce15c56afca5319f78c3623e7dbeb4d2e8918775e14ac8f6fa782a39f63c5be7b39ababd0781eccfc8943b294f540e7702b15e94766939227b3f8fa5621f0a793e584e8f25d3a775c1607e164f4984e6b16b61b29bbf7c17226fc1d03a6c8a1d60f779cd57e14337d1c27dd669e195b8dd5f48f4e918fdc8df3bbab341ea698da6f1fa1626a7522af1fa9c7d0d2b25a32f))))))
(br 179
(br 127
(pk 7 22 0x1092b39caeacecbc8dd2af58ec8756960d5147492d1e051352c94c67e69cebbcad57fdce4a64569d92a96efdd17809ba77a729e9a4ae95e92b96437331948d1f46232f33505c90bfb5de7df754d2afc2231fd394e065c934ac608dd3af09df5c379b3c8b)
(br 123
(pk 8 22 0x41c1f9bdbb359c9bc7189f6abaf1ccc2377dd1e06b3791ad672d3edb7bb1f75f5a3eee64176b6e115caa80ab61c1b9048f550efb853ea5e561b6bc411a3e84e48d36cf5741e1b16cf95c9541fc61159c82159f49cbb476ebbd2e90c6cdf745017ecab5ef08dacc75b7f08bee1aab861bfb3536bcab0c14e6bf3cfd6690c09d95884d453084f2c7cfc175a68e1bb6ed3011f87beaf58ee4abd2d2b2f)
(br 121
(pk 9 29 0xfa13909ec8ab0691ac7b1d33392b973ea3c1d77499e10f393361a9d7dc4f77b1ceedd5ebe8e7ff49ac5f37d9bbc49755325c6733f31e75ae1dcb09ab99592bf089ff747f209fc979cd6278b12e0c6bae847c8221275f86c76b98de6cf63987a5cfb8e8143cc77de2139bb23b4dd02653254823b3ba397b3a13cb26d552cee9757482af2f3ea3d4e0d74e977ac5d4b52211e61129814afbb205f994f3a2f16f5e08bb4af8dc19c2b983b429df09f4434ea5eb4e8445e96ee3b65c74730f3e61b8ed7aa42abc3a93fbe48fc3ca90bd6f2410d383fbfd589845d4e89cbdbf02cb4ac5e7aebcf59f82bd7af45f768d7542725cf1bcd8d47e5ea12e49c6aee5cd783077be43ad5e1df58af425a069d61692682d35bbd5d23905e1088f91e2fa56b127af4824235a56117ade5622d885cd26f44fbdfabc1bd79f9ed3a1d456652fb19aafad676dc1e9329f2d316829cd7e9b20e138fb98cce67e1d20b93f7154fdf75d06e741d99b347d7ef27e764af9cc82e4de8d51e52459627fdd2c4e344dcb2fbb)
(br 171
(pk 7 29 0x1c1f97260e4786c8ead18f5f06e4dbbf62d3d85be108967f42250b24449ed9bcb8edfb6b644a6de41bfb9927b0f323d262b079f54b992649d226d09cd9becb74ba99e47854d0a09f616a1958ed1bfddd97605269cc39bd74a5d7ea7669b91e7c78d90c09c61e369ac9a74bfdd319fd520e672d670d)
(pk 9 37 0x578866e1b8af4e513d68e1bb094ec67941a40f732fced6646427b6ca88dccadafe23974532d29f27dabd0ef2edf58bddc7c8637958ce592b63945ba6a43667648f53a77c239810ce9d8e7afc22b94c773e792937fb3b658e677460fbc2d6d9a1c5f7d83d5e516381558c7a73f10d2a9647be8f98cfb1f7715d8e022f95cb8fa6f367acf23652fb472beccf1e516655adb9b46b791341e1b0ba6ce6958fdc1becbcf37ebd26d8d8e238129d040a7c472eeea9e4ec769cc663583d7eb91fbb19a99b79254bb96368b98e84a6bde1180723706f6de41ee3374b0b8bd3a3e7e1da6e462da52ddc3f4c94e4db3ddaaccb4c9cfbde293b658563f134972e7869ca45d765131c7fc6dd3ed4e53a33bb529ce604665e47aa2aea87af42f63a59053ad31cc0cdc9914ef1d8d534bf086765d6dbabfbfeaeace35ba1ab3792721a38e554482732191fbcdaab3c22720bbf1ca70f3ccb10cac6aad794acfe91f4391e9dd7)))))
(br 197
(br 111
(br 175
(pk 8 28 0x4f0dcfc5add63bfadaf93cc45707ac48e515381be38af54eeb17ddc8779e2bac466898130847e17aa312889ab955b58de618e65a6450d3d63f1683d670d20c30e835a6f10e912cc98dc97d9f6ee6b61e610bbe9572127de66e129e864a95957ac8948a10bb1c8e516b6667601da61d58b5f20a561a0f184fd4ce4ba8dd099152da45993b90c25f48e6b944f64cb278ddc96645af58da1e0a35bec4e35b3a59d47436ec41fc5f7434f1a8512a77513397)
(pk 9 30 0xedab883d573275d83656e32258e413e91cd42c3a0f7fc2b0b82c3795fd94c534aef710e38830c435a000f5a95b5f7241ef5d50be42773e3d4dff6e824952b56b9957764aecf3cb5e98827db6e1ee7abc22cdff1ac58c5d4a69f48e6366944261436989d4cab5a7d0910e382eefee2bc3b5abb4075a2117dbc278c31fd8e4295e52afce04f6b9efbcb1ebaa9c23eb342ae875dedd59cbb1ed9a44daea2caf4c79c7bfeea091a75330dad0dd54155d2dc86565ee4105d532a7dc41168a334ad4c661ad7ddedd02c8914ad8bdc5be9122b6ab6ebaab57620aac146baad4ea210d41866be661d4ac6b5d83cbbb388a360b5d8d3834d10d69098510a1d58a79ee8cdf54d6e82a5e33f1a9b4ed754f0db3108ce7eb04da2c3fe09a79c8837676e83612cc91d94a21710b09df8e55864fd34b6b80b5a497fe739eae33773bc9dc9a7))
(pk 9 33 0x1dc3e7dc570bea79e3ffa1aebc271d27beeaeabd36b94eb93f62cda4f8653ee84e5e1384b302c3705a0fd9e07d5d0c9f3a177daac17af8a75585879745e611fe3882473ef5728a79e07fdf4c9f2c5c23f03dec56d722177784c3f5d4c6d343654b04d34c731dcc089e3ffa774b6e9cde19729a9e3587e3a57cc2b591cab6d417d56255cf91e42f089c570155b3fa2f6e85cc6d34b1a55aaedd63122829a875a62f139f71a18eacf1fc82bdd2ce4e5214603b3c8456cc2f0b28bc8ff49f2f2b32d6819af4fcf4b1eb9e477fe6c5e4f4b53b24271f7ad953c626e18bd88f321fd744d569994df50b94e41bfe1e53ab55d1ba47ec7d8ce46eac62ad1a59c76241a9cf6b59cdbaed4df26a914343b76309048f4eb2bedda6d3ec1f9ec6aadc939b37690cf27c35e8dba6173c6b40f76c41cad8e0c75d1743c637657d51c10f0c6ecda35aad7275664b97edc6695f84973318c3cda2f965d9a66eed398cead3d2b1fc5a42ad36d5cfb5d985daad369385e148a9431d6a1c6b057075c07e5d971bc8af5a626a6d0c34465aaaf1724f64a7353557139e23fd7e7))
(br 89
(br 215
(pk 9 36 0x2aced2aa11f4b5b1f04842c8a313715690a21ab3efa960ba9157ad32559caf8291e1a3efb0ed680356fcaa0f9d05dee0bdd6bcf05aacb149ba5a75723e762f2956a382cafa5d381e16964a4e0b09c762fade7278e6b11fb2b8c77d3539892557ab91db8366691deb52c04ab2e2f18c17abce71d83278d138e0f3df84d3e8c1688246ed20ce72e3faaa7779290836bc8a3744457957d98c95232ae3cf1b24a17c3a0f7b2993fe85d1e0915f6ae919849563f8897bcb0447e22243ab9e28eb96ea9e927cb12978e64e0792dfb2b5d987d9061e6737b64ad2117057b9e24af8ba479e46f98f9ab2a5b752e9d1a8b01025e17048ecc9ed572be9b83a767b1c05c6aea587ba5442e234a8bacf873ae8c49c4247038a51e52bdaf8b13c62af1ade896ef08ba9d7191fc49565010b1f2eb13be6ad6a0beed5027e97f72332f0fc02575f755993e9f295b95d9d9eb917a505907272553ae7d85a965355f94dc91e99e125a3e7f226c833dc6ef63aac04dd1731af72886ae4c2d31d93e9cab944b61464b2f3ceb8cd288683d5079fbb)
(br 233
(br 203
(pk 8 29 0x1f40919ab50eacf5dbc895a3a0eb389cc2330b2a34271635d720ed8f30aadba9444427fb4841aa3f0122d39e532a6a98bf808c43a550a4ce775d86fd5f47366431a1dc0df8ccd3ce0f7994a54731b9dd325e72e5e74e35013993c25d54e0f0e86a99549dc68cf2467cfa47a62f1f70710a3d8e1a669b30b2844047c5e942729c5be8bc948e594bd64ad34b057d2dc2b14cdde12aeae2f1f4e9edded70be7)
(br 71
(pk 8 21 0xbdba24f4ef64721cf129f2e5fc397f793713eae3956acf33449ea44a2f1a0f3090486399fa9c82618980b329fff4afc2d722f31feb4c95ce9a23f8d7099554dd843a58ef63e17cb7d2885e8289ab4c2e70123fb65d8fa5a327aec8c2a17f08c9a77b5f9c9eefa416c6e843ee70a5247f4abd311cb1ccf33d673f2592859791e564b2ab32ade87d90da49e22b90fd383584aa8253813eaef4c5e554713255771389a55a5c90d59dd52c5e8c4a09e9aabf332955fa08f91774e9f2c094baedd405670d17a5a32b639a185928dd4b5c4fcf6b)
(pk 9 29 0x104da67dcae91aeaa4f2c1faa955d2adebe91e528e23c683ff2f67963dc82956ac95f8482e739df409e4bc6396f55194d384ef2e727cac8d7e761bad61ae34ad723bcb5835352ebd6992bea3e1e57efc92e8c5e299eb38bc047d7a9447ce6bb2a93bad35c764a71d246bf5cabafacc3ea776b8c8ad37925d2474d9552808eeec270fea9569c6e138e73d03aed2b31e9d991db2b5c957791c35a655b943a4271fa517821173c96f4794fa5775d2abc87d2fd0ef9c02117931a327a754e02977794a08ec35ae535759ee895b29233935494abf38872b964329467e55cbc7d9ef63d8f72e9cc71f82c691938c7462f332581114fd72e7f204a911f394e2c09864bca2f3b2192eecd71b91d229abe4a4fca5e572e71a5d869781a86f08fddb2f6d33f0455e074f53b1ddc77128d525ad1ae598850c066c42ab9552d1b4c95ce43ab178eb49f89408351d372b3ecd54efa8a4f5296e739d4a311c325e5179d9f64d9)))
(br 224
(br 203
(pk 8 27 0x279054e26b1d3a47945c6025251bd0fc3f97470df4aaeb2a4e4b9794e54b0f69720c3e706d9a43394da73c8dce9b16b8c7c2dbea127c99a613cb01438fb9d7bae165c223739282b9e7ec74b88c0a58bc3744e9c9e5a474d86eb1ab885070d64937c904d3ed30d23bd94b9d05c788c341685dc3f430fd3a074daae13ceb8c120b410135d291c43a64f4601e71297dee1ae34833da64f9655f3f842f29ed7186808faf725bb)
(br 83
(pk 7 16 0x1b5793db3dae4f6bcb25a7cb84e9e1a2c97768d3c8317a6c2df43504468e106b3cf4a3d73c83e1294b2a85b69cf2895634965e4f4a528ef658814dc86ae4f25552afd1f128d17b5c43972886cb11aa968592d56ee5623118d1b8f8bcad2755cf6ef6b85f3b5e5aac51aa3eae91cf28d4e0a2f5e89d7e5516230be79d)
(br 71
(pk 8 22 0x16baa0f0d34ef325257763711a3ae54e1f7b178588f9c161f3f2732f92927a56653eb9486e8d761a4a02ab784460aaa27010d6eb5cef4afab3cf09cf84e5e25c0f39d1145ce7707ad6161d12f965392b469b25cf0d2b4357b96bab052f59d2d7c5b92d98d49dce3ef6254fa686e958b4842d86f912e7bc21e4fbb12b235b90ecde5760f53c0e40fae5391ae54d9ca71656c53d26a772596a9a4792b864ff6daef2160f5d8bcb2ff57)
(pk 8 22 0x7ee36eb3b2305670b33212082e0e3f54355666d757483a577cf09fe808bbed4710aa907c24309e9c8e69cf0d0f8fc35632dec1f5ebd6d79e2f71ac48494340482475767437e7025c61a8c1bd21aef6b91c2547d327a307e7cb258113eadd8379e5620e9b21209b8fa587e783f3e745e1a639568353eb8946b4d9cf2aa47163381c1faacfbb7383518ab3c9d16e3012891e7723be8692f3269c31792e8c1bcf2bdd12b64f27a57384ad28c474e7d8b09cbc2568e5d7754a755168dc8c608594d5699c43376982c9c95de9e73eb956ec37673443f05dac1e02e72317aaa5e59f5488e950c5e4623aa1df4be92cff6c272947ce4f06a353cb0f7130b0d22809054e7e744d9))))
(br 182
(pk 0 0 0x0)
(br 206
(pk 8 24 0xa5d4cb2df4948641106943a5cfd7a3ef8f724c652ee528487ff2befce673121d5f9e535a61aa55188f87e59855b7614ffdf4ffce9d97ad6b3307d50ce93f03cec7f2584c411bf394873179e3b308fbe8689a8ed301ea5d48e1fbb2af186b75af3dcf5652e72394b3b934c4e739d97949da3efb3c5e5699eb87f1ca74ce48b35c2e59db760597d76ca63498c55e873345a7)
(pk 9 23 0x12d4e2723739c9ab17846fb3b9bb5b18f3c2b6cde556528c0bce7397aec47cb3b187be0709b624b9b01b246a773aa9b98e8f0d94ce23eac3b7275b2ed14a7ef3bec5361b21a5e7d96e8c0e4f3046efd32380a590481cfabc4a3536207732fab81bbc91a95d903d3ab45b57229b24f31f8be13903a3011f8be3e738d25cd97e8a04cf251190edc5d9a22b6744fa6e3fa53616f841463b334d39046695c64dd5896b4a47e4171986a91c04a70791cf8a7ec7ea7d3179364501251f7865877ce0ee47b9b9cec848fc357e971cf4c82614b185eb1f89a973b8125cfb8d18ed3b2325bbf10433c7e6e0f769c6867d53714cf464f4ce29aa1e4d2be5523110fd1e75d7290dfb5e11f014ba708e90781f8f56558fdcc4123970ecc2f091e55b99079221799b2a89c8dce4a730b2f2de97d8f89d7e02ad790eba84f95a6dd0b29d72af3954bc6196ee41c2d37761fb1d57178079c27463416bb4b4dafd624a16a178482734517))))))
(br 206
(br 53
(br 165
(pk 7 23 0x57cb95fcede42ff8583a04f0692fe135593d485d52bcde178eaaef70f9f36f2bc59f71d426ab4e9ee5343edeef76859fc067ff8b57a297a5f07c75ff4f07e387c2c4fae4b97e2c3a61290f25cbd2c0fd76604a0e2f7689dceab6b909848b0e35f9dffad18442c7ed1f555fb6e9d579cfc18b50eee25cdc1ed74729434f4b188f8de8aad2095f1153263bb)
(br 171
(pk 8 25 0x335eb77e8750dc6470ddbbd46fd31f0627ed4823309299dcdb8b03fc88a3ed37d718ae9b786bc55f51835347d5d57f356ebe9dc62331d29bfe8416d79d25cc66aafe96a422dd2985875ae33bb3bbfe5f031f35e3caf6bdff3edd5f98caf6a57b797e666a2c37fa2ae1abc3c875303ddc1ff917d0e862eaad090c1ee304d3545584956de4abbad1bc7c3ae3778dc824a42bb07ebd5fd5affb4c3a0f526f77beb77c8edae0910a992e771c6f1bdda3adbaf57eaa0b7fc2f9baad2661faad586f9b0b0f1abe6bf7510445eb17c7f331ba12aeb46f55531095c0f0754c246f08824c4213b773c8261c0dfa874bf7)
(pk 8 34 0x3d48745a18dda9a6305f90fc6dba874ba74ff9095c1e4ab78f741df31fc6f5c908e85af2cc3b863b45a6fa9bf846f4a58ceafa866b94dfca75a0bdb9dc7797290bdd0fcc50ff73ee1209cecefae43075a8beaf1bc9d0e096e90f298cbc0f57a51845e3541dcdae8e198d7291eb96649c363e2f0765d5e8707c76ccac54d6f30878246694279d6be39f706bdb761f8b3b9498a1c9d2e6faa0dcc64bf77d4eb4c2cbd2f5ff3897ed30aedae333eb13ee2fb9b4c5e9b961bfee16a5c90d04b9c8ad777aaa5b4d3682752983d2df562ed0e92eab9d2e4769f84379cc1e662f430d9da5b281ff4846ff0b1d0ed773b6eaa4a97ab)))
(br 71
(pk 9 31 0x3cd78b17df41e3156a1d26cc94c2e76531cdd68ad7229a2f1664c71b5e644bbcc2f5bab9d9696ba5c179fcb114bd17b79283d0edba5ab45aaf78e9b920bc221d1a4fc1b95d9916bd6ef04b8d06078d94dce3342ca1fcb0e8eb977a630503a5e1945563ee1b569049957836aa57a916092715e2fce7eca579795f2dc928be55e14305bee55739ff175e5ec325cb5da0f3e55b29768bc5a6ee48fb08deaa1777944a7ee2f4b1f16b92877681e9c0fa11fcfd0e6169b9a6cee38cfd5e774398d4d79754315c1252fb878df5fdba13eb87e95ce1f83d26d7309595738c1962f558d1f72f7d650bd846ae639a99e576ad53a68e2eda9dc379f15dbacc3f5fc3a55425dd58687711350d0f2464c773ac871065fe95ac6357da684f4e3ff56917adfd4271f09105f5e41fde37eb94d3e9bfd5520f6675ad1d6316eaf412946f15ceeef963518a5bfea54d7783cc6336f0ea9841aa1ad331aec09a4719fb7a07535da1129bde357303d2a5fdc663ed777b4d76733ed3a3cf)
(br 80
(pk 9 25 0x6aa52efcaaeb7653157fec627deecd5a5da58d14d1c0b05d29720c7f63a1af55a6663fb824ec55bb5699dc86b4ba99b9d5b4e53a94512caa9b1cd1eec8add63a1ffe75a72ddc16b99ab4952f94a4024a79ced3adbcb6aaa6a794cb71f6a2594c76e0868a9aa67b5fc86716b5f0b771a978ab76661aad3eed5cf560b0242fee6a0b1a79e723d6b212529aa9b7a2b9558bc758fe66973bfd34c733334c2690fdfa1c293f398bc9d0da815cf9b0dcb45f65dc7deecfaccc2c717bc9ff57f271a6afa7efb89aafe2f4eb3247944352c7c2f4bd31690c5f56774dac58914ec2731daad7687472f54a9879e4f2d41eb5f847719a5d76b95f8b117a97f0c6b3a0b2f027fb8b4f44d2ca7ab82dbbca996ac1a2f52fbdebc214f8ff7138494d6977ae6542e71d)
(pk 9 31 0x57dca581e13d297aa4571869f955e5ffafebf2bdbc621d2761cfc1ff2a77f127554aec5ab458e57c89a72afa81fffeaa90ef695423ba3acaaed524540e2ba0e768d967507d34a5dc962ddf3c2709ea8ff38a76a7378a1c358411558fa7b8d36093986945def21697a6279f76f84049ad52ac322a6c35a62294ed4bfbb18869f0fd287fbc3a827fd4c7343208c43a6f699df28e7af76bd1188741e3e1bbad3a7b742d944b8441a1e975616452ac369652af744f11434e8fd608583c1196e758313f52995aee3bb294e132bcc5bccae71f1bda20ef720f1f9e25e2ccb4dbd3ca6874bc7793b104e64a559556f94c2ef699bfdc8ed1c3f357a284c4e6deaae43475856378884fce9739cf847ca2deb077bc1a35a5ba84d72a62d3afccbf0ebb956625361c2bfa51f31c254eaa7e2d2394c3c753b85bbd3a879e4540eb17698658635da5ce0dc985af8ea13399d57e5f8bff83b562dcb41df9857718dee641318797262873bfb882e4882e37cc837686d5d75652a9fbee3131dd9a726172384f221dd78c6a7e703e6cca2c6f7703c2c68f28eed215ea510d04e6613b86cb2f))))
(br 215
(br 71
(br 164
(pk 7 21 0x25868b5c98cefa719f923808fb9cfe85a1af424964e9e520a4294fbf3843491bd6f9af50eed56a18090fc87c3ea9f723c0412e753918290bb6ac0ea0809991e502a5845de633559d96edf77798c3af5908ddda34fa5a4b3fbab2aaa9c8ee713ab48cbcabd7)
(br 209
(pk 8 25 0x4b5163e86ca13ebb9ce7a4e7973f1dfda82538f92e98bc1754a796305364771bc202cdc9d08fa8e3ed3733ee0459e9f1c1b8d9f9e4f85c6be88af5466de96b3be856d0c3c9752edab0b576a5c78ab15e1b12479e4d41257d57553f7199aa9433c84aadf428c90261c1ee4b4deb6b6b59ed81182c759ee109e9dae39bcbbbc33c3e0214d9f92a848c25eea961043b77942b7ce73f1803e4121d31ace2f4b756573b8ddc7738d852d9920d21fd3ca23762457f730b86a113d2da682970d0dfcaa3)
(pk 9 32 0x5394ebb63bbdf79e510b178691c4753b088aaf2bc5944ee9b0fc9c8e8653e51784e34dc9e04611f9449553af57ecaf20a21af139ec9bc972f0d22aed1998456755dfab52ebb09dbdf2ae340efa32aed3ba94d9c61b28984e64729e1fdca7e70fb9d36825df24e323bb48286341a943f9623f8484bb027df1cbb2aa1869a83cf3f477a422536675ef2ed1c71ec6526377a5f843b8543356bea48bba523e854e1f6ea95e97b689f5a81ef1e75bb211af959dbc1112f0cc4a9cefbfbbd672aa9bc2121febcf0133c6a9523dc63b8b812354e719f9551d2ce3cae7288c65e7972408e7023741329dd14a40a8b761f1fcdb5264be545728844de2f1b98958b932e8ed61faa8de8c4faa4ee3238573e79d30fc082bcf7180b4dff750d79faa70cd4fbc27d729b3857239653a59785e511f4dabceee34b91d0d2c9702ef79785af94533d0dde961159da6ca2f1f6ba51444fce52450d238bf1)))
(br 80
(br 191
(pk 9 29 0x31afc9504e94311f5438ef3c1e0c798e830d5c95bae79161d1d7ee0f3b82ae5550cab565fd38c7072aadd5a0b4258f426e723016b82f1c94caeac7232f32ba9542863cd91d695ca1c8a4a1d2ae50b2aa75582cbc8cb97727d6831e1b850a6f4dd3a2744ce6115fa0c7752450d257d063dde022f3cceb1c3a2bb19f7ae29fb89f4d507868bd0c868a0c7b5c96ecc184ff304d95ae575293e1c04fb8e255b85eeb5aa717645fea9aeeebd1f7f25356b1c7ea7253b86c3692ec4e1387bad827dec5ce117ecee5586ca20fdc5ea7963ed2535ca5d0c345e4a0ae75688f550e1bbb884b4a563c1e5dc264f0225d7364bbabdd3d90b9e4a76e38b4e661078bf3741063d95ce961a04994593bbca2027db1fc220a393c1f4eab0597948eab463a793d1e94bb9c5e8ce753ae3a8772996a8bc15ae52954f77c1)
(br 221
(pk 9 32 0x1653e4fbb242d9cd562f0d3ee1ed735e58fbf9e705e38fbd28c462289c5868beecd7339e1da7b5c35363e6a3727fd7391d54f24e73a319a5d361a2f27a55cbab28586dae1fddcf3a63705a79394fce0d461688dcc6e8a21d5259da9c8eecc18ccaf8dd0e637d00f96390a79aafc370ec6a9c8c571952282ddd360785b5026782d36771b659abe60ca48a1a465d14d8ae1dc34f36473350267b1cee3557daf858ee57779db2e653192aabe999091c2c8cdc739bb4439a2868091d4e41768ae530d3c9f36bac1a4ff7b586a9bea0380ace1b28bbdd46e471da9c7d2c5ee76508a762c1b8e3327f957c1a0f270bd54b4162f550123a9c34d53c96eca53c0b79879a1b9e5c274373eb97bb9d186fecfca9df45a46877727a5af73b906ae8741e4a877d008d06e391d7f35d0cf349cc827dfa86b8d3602f091da62f553c3ce4a20e785e8cd92b457752ec2d5f1b89c4fa6a82ddc1b8489c68bc0217ae6bf394a32a9777efb94f21655bb6929aa0bfa02690f31c68bdae58b5df44e17ced6d1f1)
(br 251
(pk 9 33 0xcc3f59ca6fb367729bea192a3042b37324fa7ce73c734f0f3b2e76b97a73f276a6e5b1c373e3dccdb465da6c37a5ba16ef4329ed4b6b86f5b3d12a9fae179739292afadd1b2515cb4d0c2bb9cb86f6211fc7bbd7e9b4b404c2d845dcf3cb9dcc082ba31b82e7a135c34e7e127a971a6c050d722f6e8bc24541296b88723cefb4e185cc36015d6bf4369bbc6c8586b5d5d3bc9c7d739e489eef0a393d492e45014f1ebd22a5c2b3732599a4e0cf11de4cdcfee0b22938c32d560bc71cff7460b25de7ee346391fdcbc3a8bf8f355e603764f7dd2ce6c723790f39f5cd7198b3b6978405cf7e093eeca7dda98c157e1a0b52cccb2ce602f079ccb0e65334bd683c66bbd72eeac6b8e3834cf332e3462f2f44ebf29fbbe834bcf3cfba293733237d1386b5d8e02bf09dd103633fac720b74e73c148f6650d0eab6982e594e50117b9c8cd93b40e7db2874fa1ed74bb1cbf66334a698b034fcd41615cfe79048e0aab698bc042f7d4a3eaa17f39ce8cd92abea9c5ef20eaa938f91b2b5dce3313aa8b39c8b2ce7538eb0728b1ea91c3f16caef32cb6b9d52d3c1f1)
(br 56
(br 173
(pk 7 25 0x17e1e6eed784c2411f94ddeea2d3988c3c1572a7a463cf33dd06d58466ff74b885da3e2bb4dd5f35eb289c7e7dd82c753914f2ee0f5fa74594af35fcb02fee0f2fc8da9ceec1a46a72f29c46fb80a752c835698c28bd56ea79870be709c3f969d53aaca7e7d7)
(br 185
(pk 6 24 0x48fc7c35de1b8b2acbaac5ad33ed287e1e2f65308092fe120861274709e9c3bd5467d8bcecf6dd9db2e71eb9182ca16cee0f58809b6415391de1232aa13dc4bae75e7)
(pk 9 26 0xab03c9436693ef4d5ac73f3b7c26121a3904a69c04172c4a5e4faa38cd906c08bd184748586b5d7edd17b4c66944f798466cf380a35aa45fd0dae23a45ed329e74b19f858fe44bfd8bccdcfb9711df809ee666eca7a8ed624b44b9fd887ee65dd5ab4024b96c39dc370f1cd87ee0d973d2511fbee9b76bbc36863e02270b42192e64f07a091cee024de995634a73e55a573809a555ce8c16a5e14b9f6bb56916c1139f91e473cbbb395b990591d38174a982ba6ddb3f4c47621fc3956ac9769e519cb259792f5c1fcf1baad28a51f3c4c735520e8d8ed3e32548f436394c4e9778424422daebb28bbd952c5e3eb101290d61294753c0e1fbcb5ca2faa70127a52389c7dced30dd6e3ba310434672e9e160f20e7e5519a565866c87e41bb12d9a94b2ad7d7b8cd7bde9063b7cf50dceb55b1cf25a0d46339725c1a1f0e052977ad0fc4a837660c425ee0f5c26e8602d75886e7e97107c2bb4d9dc7fef729bf4384f0de13bf6da2431b92d04a22f0bd1d4e3e77588093d183c9e3f9ff04f7f1)))
(br 65
(pk 8 18 0x791043c77161bcd93c7716e61dc6b24a554ef5a0d5d106e7fae239711d7bdd88b4e250dc9d2d4b2a9dcec7863579f0a9fad4970daefb9ee727938bc867e534e0b771dd190e5c077ee2d5ae76b88f662f1be20b25553bb5dcf3a117eefb290909f2996ba7df9df432a7d8d465dd58bcbf4baec8abdd0c8c174b5d3a876ea5b2b33b0594cf2571808fb2b9d54aaa518fa4e25d352e72aa9463396796ba78bd764ac645fc6a4ae7652fde5ff161ce943f791)
(pk 9 23 0xfbaa994cd7f48ee5a798739e75f43a413063c3cfaa56e43afe5c6a2c6653e4d4759cd562f43828ee27aa654ae70b57b9d6ba41eb8cae64f6abb20eb42f466b8d6ed3c2ce677231112a791aab182df6fa427343ab55615daef0e5051052a9cf25e23d50aea4d519d79c16e72365379136423bc227f2ae919cd94ee5fd69062d5595a3a539188d1d54b70482831fff3cd7f3cc39541b483dae53cefa4f16235b8b5a93c7e371394f06a7784eaee0d461adda29d459e4b4fa6616c3afd76eae76b0b49635d594d4968a551b231cdddaee79d751d663333bfdc855a1d2585538b53a4bd713a1ccb5633093af39ce8c665e7660cfb82fc843f612ab21a9d73ee5e7d5266b14b8fd6094e5015590a1a9de16b9e65929e4bb3649c7df93f2200cbaae7dd))))))
(br 113
(pk 8 25 0x457fd3d946a2f5c8e9d91c05e13ef4e1b3ef560e94ed4f93d949c3b9653ce4a07d51886e2f5d8535e1c3b4ed57ee0a8718b5c95ceca272f4bd2c05e1f22e46892f5a9ee7250bfc94ceae672d553cc397709aac625216d60d7fe3fa9c62378ea59e42b9cec39c34b1397bc26b8123aaa1e0707562b0485cef2ff94d0985e5aad1887f0e75ab1dea914145c3ffe4762723869a857add4622d75aee87bf)
(br 104
(pk 8 31 0xf1680de8221df3d5ff5f96e971f0fc3faaab826e40fef0e7567625f5b38f1aa42734eb1d7f3de155da6b91d8486a1cde07d580a5a0cab2e4258c37b1bb8276f75a707b3c1a4291c1c677494d3fdd55e15589c0ec2556aa96b9a519e409bd3bce231bd67793187b53aafceb7b947907a0918b7ab978a4733b20ac7ee1d6395739cb4eb2a9c5e2ce098cd46ec723b28587f7ea5e17905d7)
(pk 9 24 0xd7d13b98c13f773928b5ff212e43b4ba8c665f46a817f72573ab59549dece0d1871e88d35ab1a83ce602b3bfeaaeaca870e116a133192aac84bcf4514bb754f521d3103d543e5b5ebc94c96dbc08f9ea791eccb64a096ff7ee71e5df18f29be62d73aae5ca55663d70b12db507a594d6753ffc55cb6976bc38ee3bcb79479a485ae0bb91d12dbc8d6130f29ff9cce5adfc1d5303ea81eeee76543adc1baee5b4bab4bb1d539ab9c2d94bcb396796dae1d4c78709895576559e094b922bf794acae71a8b12eb94e71a339bbd942de1250fe7a587503d255beec703d4eab6f1bf5ca6ede594b9351673979d9d10bc953c8e111284aad9554ea5ae7155ec81e12ab37d20d5feb8a7c8b1707517821abfe00991d2e5bd2f22bf545befe5fa56be5fb8376161d1785)))))
(br 224
(br 80
(br 182
(pk 8 28 0x6c16813552c70b65aadf5679753576456987e121d4db75de875f9185750450642ef228d695345ae33fe0d9a7ec5a87779284805f22d6dea9f14fda9863a4ae2ad2f3f44b670ecf06b4a35590a6d0e4aefca1154955191eef9e8e69bb97a3ea52ca66a46345e0fc14fa3e84e3c8f754b5f9564434973a459e35b3884757277178b25bc3ae00a34b7fcee1594ca4dd3aa6b5dde2f0be7)
(br 209
(pk 8 25 0x1a6551b0ac34a62f7dd8e5502b15382fe86f4992e72114ccc2b1f17a083ecdf61d27dd9932cf0bee1e4b8f90b9ca659dc5e1a8e792a1d36de29d63945621add63e3275b0ac85da3fbbd70980736f766ab58298073eb241e876bbe3cdd01c0a227db3807b840a8684379edd6768ac34b84fe4e1388efca62f6eaaa9a4a2e9a7f55a6373a1c3b7219dee15e193cf856ed69cb88d0e0f4b8757e4afa96425169895c19f4eb5c3572e7411048df48a42ef3e8b65d8d02521b93b4c8ca6e4e7d74b106786ff4d74501a73f)
(pk 9 30 0x150447bcc7e1fb243f9a2960d95504f9134d8ae19fc1c7ddebcd994d8fbcfed6b8ce59c7ae53aab12978d2edb6e716b0d69945ff569d9769fa5b05665345af8b536601cc94dbe3c2b372709723fb4fb5d17ca8b4c99eb943874cce410b67f13a7e3267a58fe8a5ac8276a38116b2d61effaac5a0a305363faec9c2b7c7809071c3f625d897b5f680a375c2c777b758fe87b59aa5cfc5a1bb4c5a515dafdcec95891c069c9d7710416ed7e1107648c9209ba11f75f86a346f4b32304a645b59082808b4872e963e1fe7179dd1a073b4edd3114fb5cee1aa4a49bd3255565178fa17380659952c7c15cd996194c472f21c3b5d04961bcf13ac43c4204d296971f4636c458389f4a1c9e1a1e1d134a50b12228ae9562139fdafb75a5c1bd2530d046279c0f969d63b4c83a32acf88c0871e6e839052edd687a73ff1)))
(br 209
(br 155
(pk 7 21 0x8fb6e65c953da6c70793e1a6d2c1bb849f7621a09451c86edb13b47dc7de234f523471bb6916b929b6648e4e0d69945adb32a68752eb14b20b28b0fbbc2d2c945ecb5710fb48deb71b2b3232a9b1f01790dd0da77ba106f5777)
(br 65
(pk 8 20 0x17bae12bc6c8d67215c828bccb4e5295f3977ae25553cebb32a8b291a17aa83daeee6533f084e01d721a37d2e46858a68e054a7d29814fdaf3c46ee11cb875ff535de1aab657391d76d70b95956a7f09f64aa3ed301178ef2eef558975cab1a0521a36bcf35fc2534fe2235529b2afc941e5397be815978d3abe83c995fb29292f55c75e551635337d5382b5e7edc6332b55694de4fb54bdd0ffe7fcc4a7b92ade11a0d1f8eace53978cd3d186e2f776f)
(br 50
(pk 6 19 0xa7e74387e5db7520acea90be8852bbc77ca4f1a1feb87e2ceb762087bc26dc7ccd494fd555d83eac1a86472155d7616272f)
(pk 9 29 0x836a665ef09ddeb7515ace59721ebf2b5723171e569dc74adca1782d9ca65c94c3168bc2c3a0f0d787fe08fd179c488e1335c8366159aaec29c79ff0f0ebf9bd6a6b2875a9ba8c4f5c39720a55bbab02df94998c4ffb5228eb3bb78745216ce2ec2a9755f876b400e4f0d4fc573716a6ddeab0ac7796ca20f242df09721e11cba9cbcaa2ebcc039e22395aae2f3734fb46278c04b91a2de63c2b6eb2e13f85f36059611dcd888d44969e1b4129fc23529ace0a53978a54c94a2a755d9923bb45f5437cb0c2f119bbb81a4e0253a36517b4cd316865b14ebb4b0aca27e3fb4d03b929b215596743f68867fde21cc86f57012ad67d70b118d1db56792ddc53f0bb62ae1c1548fce7969c2d7d944284fe65338925d342587ad0298afc71e3a17a9ece569270e71256cb90b5d385af90ee3c971d2b54c46ee77c267843c77178d02ab6ce07ddfec81eb91795a973f106c482b30441370dd085b675c277785db29c879720dcce98f4d9548c2a9a71e42a4ee05d711c6817c2168c6ac37cf784e2435ae4241538eaef7f0fc209927e62678c129fa42770d0fc9c9fe17794e54b07957ae20a383f2bd3ace0ae95cb97d78cde1176b))))
(br 203
(pk 7 24 0x176974f0bc69193ead487d0914ed2a95c0d3f6f6eb7ad0391d364aef71aae37cb2ef290fae5252d5afce238bd4d625246f594ca22f40e86180a074dcf718cfe8ae3e2777ace965394dee7008887c8e9b228b698d7cfda68602532e47f70145eb9df565c2463e23d31faae425f7b9da2342ee1392aa8f93e5dae97e1)
(br 182
(pk 8 25 0xb929b8d8ef0b4c94824b81211f55779f47d2c15679e699b87e9a4ba188b49f9540a0b7de1d5fb3348cc132e23410fc09d108e5dc1278b61be4abd70b3fe4f0b763baa92a6d0c2cbc46bb17a38aa8c4a63239eb396bfacad306cb19a2995dc47ce169b2ecbc559efa4b4a23af59d76cae71785c4c46aa1a559e162f5d8e16b92da686024a55d5d76ef6ba796bf085e849e962d8fd65fc9ed3251f55ca2f0bbde52c9634e3e76527a08088cfc972f2a8b0ff5c4b76473a22be1ae16b836e5a657cf790b55c461d772affe4b9786f675db7ad90a6c777b2a5cb92b4c4a3e71b1eaa5acf3c3fa687eaba4559f570fb4ee49fae1655aadd9551c46860dab9795b)
(pk 8 22 0xfc139fdc92e7ccd99725364241012308a5ae4ba5fde79bdb7ad2ca63a23f9e5acb5a31a10ae446342f923e66758b5f4b91343abcfdc787f7f21539142b16b936b4dbb49e462f0567e140aed47084807ff87fed97ba09b93c024707f3e822f651f9dbafac6d676f7b1c97f6ccce1fb24410fe7b754e9b16a077fc5e6e17a1862bc7ca61d59e78591ccce4ce3f2be5ee106e147d673250d6b0eabd2dedb5d2e02ee2d7f4a6f6c823e21d74bf847cead62f2166637521d7b6b3bb652dbfe2d3b957c21e2d63a45052596a135683dffbb)))))
(br 203
(br 71
(pk 7 28 0x1f5abc822cd7adfd9956ace53439225eab07a9aeaef4b0d14d9eea944be10eb9cebaeca10e79fa9c824759c3ffb91babbda61aa687fae4aca96e7a4975db4d2e6c16ca4a8a5216d777)
(br 47
(pk 9 32 0x3a88e1654577d750d94695389d941b7ed7089325fd749fa633576ec7cfaa5294bccb1d5c78b427732e8a29e48e531789c47cad31b90e9499574a6a8b61b9c2657755186eb3f272940e2bb8d2d31e270b9e4ca1d5d250d8577a3f5ce7a3a67da971e768b5dc9e048e40ec239a5c5be10fd997388a128cab0560a80e3faac363f77b5ca45b329d23dc68757477fa0d4a973c8e2f753ca39586b54fe9535948f7193c591cab1a41015748aea1b2bb0e4cb4c9e940da495ae0ff097f4e03e9fa435525660d2f1567b4d4e96fa2f43bbb9c977973a389cb610d26657d6716ba93c6cee5efd2654d57595a623a54b97989c0469c7de5e9f1789659e4cd1b9c528e7716355f92932e7d729654b6ba79291a2cd10dc4e252f4b8f80af5ce734b9b)
(pk 9 27 0x3c8fba6a91d5d08bbdd45eca02511f29fe9f74c75a51932529415bbdf54df093c9cfb89d2b17f41f2d9074b5f05a9aac67d4256c9fb8133fe8722808132d82b988cb54d3efc81e04d37e3a8bef1a85dd80b2b5699709cf9f4bc9f2c3739e51df48bd974c1623a4045e34f0816abc8b5deea2f4b1f4bc107d93a9f834a5babf675c0917bbd4d6b80f3a68847486bfe0f79245ccc21111dd95af2bb5c23cc9e4e4b984357440f39bb86b4a284f361fa5d3c34945eef86354f0b229dd5f1f45bcb29192b9d4d370682b4c8c47258ba4eeea1fa5558ef55947c03ce4b03feaab2a6dce4e4f699de95952e184eaa4a5e744e725299ea691de12c4ae73d5a5954734fa42d95e12511f39e65c893c9c59e97fd14fbcd88c4d3ca89de499574a6409d517a5b2c356949199929cf53a9ae74b7706a7c3cb60d3ee8c4e331696f08bc96942323bb43627099e528754f217ce4bcdcd12f54b9f5cd9)))
(br 155
(pk 9 24 0x1deb852eaa78f856ed3f0ddd93ba192f5b1f12847c4b08189374355be9fa1df12ccb4dde4e6b604faa69c272f1df293c1e9447ce398f89bb7686df51ca409297346ca23ee8b54d1551cb85bbca65871e6e1bc1d70cf0ddb2a974e52158ae3e1391b5014d9670a454b11bb9db3cba23e7f8f2592c7c851bbc4e33a71ceee0709ce61f91774dd413b84e34410d029b3ea397ee74643069391c1a8c4a538b4511e6cc18571b9cd2ebb35278d01434d81e4e6c948770acc6a1ecaeaab1a8e90c3b7e2977633c8ce5e1ff6437398686ec72720aed2c053676a392ca63e457a28c975daaa185294f0b772e9671395a34a63e0b1f43f2ef17b28e6a51c9f2cbb024f52bb4ba303f1c47cfb2b6b114ee0d27554d9048e7946e79d2197239f9536906c73ef5747d3a022ba1aad997637ad1980944579613e392f7a53ce35462f3b)
(br 71
(pk 9 27 0x2548f3e1353c4ac3218d3f07f95a106b08479f523faf32181c04f4dacffbc3e820221f08a67a1d392b471f6785a98a727d359d94533d4e02cabb786596b156191e3f9f90e5cecbe556740e3bfd011dd2e7c8a1a968ca723e703c8cbc3e0af3c7c2b36c7f3f39fb74dda3045a0f66435f2a6d8563e9b5c9388de42d093f5b2ad8dee10dc8d843e4f374711bb956c34608fe1588f0adcc821bf1be55364fed2127810589c868e59946e8f6b294f23792565c71186baa1ad373bfe0dab2382984845f2b0febf59de484c21b7da9e4f15b8c7cfc8eca1397977a64105cb0c10229aafa35862f958372739904054f8ee73e83d76970e86bc9ecb4caa4eea633adfa58bdce8cfb24352e74b09c27ab3f0fcf465c1e1fdda304e09a5ae418b69c59e789c8e3b28c2d624e3c4781cdb3b6e11cddcc29b33cca70fd1a12591929787e9720b5d7647959d12ad4fe19e0f4b86a56424123d6709f8d4ed76994f7bc2534b0b6501238bc1bf20ef387ca6630e8bdd5ce8c16a7e95b91)
(br 59
(pk 9 26 0x2283dd549f9e8a13bb29848202f091cca27a70e316273f0494e529793985c0e3e4fd309ce684ec9a2161b721db5c29f496ac4a5e21cbaa21bcb8ed6ccafcba2450d754f461cd2ea599464a23259e251a1d908b25eb92cbe56119da9c94044e3e162f118de72d73608999183e8ea89c949ea7e948379c4ec7650b2191cf2973a596c510d8689c8c7ef0a97e2482ed961f4b718aeef0d69baa93af3a9aca4a552739c582e7eca97ee7d7910fd4e4ffa89ababd792520b9d548e488d0eee4a486ad039769e1dd28c489afd47a6c23a491521b2d5d5e92c31664a04c347dce479cd994b059f85181c7e8ca7cafd764c9770d94a5288fd711a088c768f2b11c4e16958ecbc5543009af495ce9b0274452f23e771df8e34fa233d0d996986c1b2c8eb9559d69c5e0de94615c959f844c6a77d71bc247010b21cbaa5579079388f9c554f58a0ea75db323b4ba3251788f9c53d5254f31a9ae7964f164bd70dc8dced7279106cdb95)
(pk 9 28 0x27599178faa576d74d86ab5a63f5d64e8c7903a58fd0e78835495fb2250b0d23beb740403a63b1373a863b55becb17cac2eb35c9d3c2c1634865e534eaa69cd94e4faaefb2b6b0ede55bce43464b436388e6aaabd0b9e0886f6b272d6aa365525ae84ff49e271cf745f55696f4dce1f1f9848289b8ca202eab97d698e64e41d1c5a1a432f22b9fc88755188e379b2f549a86afc3a16117565015c8bdf48f698ecaa47a311f392efa3e730d77bab2a5b9fc273a7ebcac27050b652f4ef557e6a07cd84e35cf3a60cfa2f08678ce916ea25f094e52ad3a4e4b7ce13a5b73d396b3bd51564e1fbf045284e5e3325fa5355ce1fa9785949482024717aacaf65658457a09785a62b86c970c048e3e45292725e5294b694423f25fa5227a70b4bc9e96ee4b6a7e735c2df4ee02471794a56d74b1f9d9d69c973a52169f7e4ad2ef3cfb2a3bd5dd10d4ee534b3c78a34d531c68773b53a58f8279c8a9d17a7a311c69ddb1ccde5de1b5ea90b73a59839b72a4f0b27b5f82024a2f2091d4e463954baa9b2a92b9daefaa49dba093a291))))))))))))
(br 162
(br 165
(br 161
(br 193
(pk 6 21 0xf50d9a44a448ad777b0b4cde1e9f4e857d92157252ef11f05533a77282a061f7b0f50658d5cfb20db4d6e07210b)
(br 172
(pk 7 24 0x4dfa498182af5c1afcfb721f113691efb2ad2cc9320516226269122bc5ae06d126f190f80c8a1677ca4f00eaf53ab32bf1892a26829de5e81d55832fd121678a2b74de7d9f1bd7e4552ed77c5)
(pk 9 37 0x290317c93b686bf5ea5b7cd5e6a649c5e2c7420f06c85bf912717b1123afb6648f0ff6857c0c2ad0adcc919520d8ecc814ffd0e8d4eb057bf87c75876bdda555322a182c75b83298f83c0bfafded867fb0fc09912efdf07f7cf41b0f776ef9b63fb1d62bf224aa6d0bbe61d38a9a453efb7714aa81d5c3e44e982ac0c2b3db4c6e795508cc5ac18976383deda4503b7f9eed3b244b5135726dac5bc5ea1bbc1e21b124dec2dedd539356bf14e076fe6d7da6421159a9d95eafcdb58b3247befa8bdea89a2b85afc8969ce8dfae0a6852e4ce89bdb36df6abd5021e91e320ea5b54f4eada914e956070190c87f7071038af7c0fdd3ec3d533ed5f4e9c5ba363ba242d24e788333faf9914f64a6f57ecd162274cccf7843be192257aeafb534e2d30207b7ea7ed0382912df77eb9f4fa7ade389dc1e625f63ba6736dae02d33ec21f4ee4589b0b1c7ba0755c06f14eaf4d549ecdeb06bf0b1f41c8728aa7240dabe7b9584ee393946b55083ce27da45347ac19bde23e167bc5)))
(br 119
(br 173
(pk 7 19 0x569720908d6936dd4039f22d31f2141d3a360da48cec18ee2a2ff7556eaa45c1ea0fd5f418fef1563726030da9970fc1cc90a9046af6192149bbdd44f7213a887f9c3ba4ee41ebf3d96ea7bc75cb92fddb2287d7a578bbea5cd4f6a43a061efb64bae78b)
(pk 9 31 0x229aa0e229ca457a6300efcbf270f97e6315b907f1619dea6d79f4f47b7dea5fbb88584b95112a86f9af44e1e0a9ece356aa35550ab33175f25f4cc5199ff3d8d509f558cc6d01dc40e8d620a0715fd7fdf35e878f6837d63bc5552e1b20c8a86af66bd7fd01cefc10e23681e442ed7f1a8bac63bebe00f48b331257d57f5e3c99c3f798b645560abfa038e3bb4d31403c9cbeaf629dfea5cfb60b5f3ed59f6bf8eec61f1b44ba81eaa2706b5addaabf43a4129af642cdff29b5fdd421a689c3683ba9dc2b437cd5a31c51fffa3dabef9e18c73f5564c5b87690be08dceb8eeaadfccd638fad678ca80713134154525baf0f95c29e6830c3f571efb6598835fc57dcbb6d3522c0b3b62899bc4c61d1c889dd3cb90f104beab1deab29f49b4e742b5de7b1595da410d6ad351d27ebe58cbb4c17e78ba98dbafc62d7157cd5a5baf4c60b1f66869a23defeb58f756211705693172b5f1874ca641f929749))
(br 105
(pk 9 32 0x154820f1b26123b7d7a35ac158874e21b225bf9a8f6913c6c0786e7bb9be7a2e8d66d9bf624f0db89320ace284219e3a553d9388e414b8a954893890aac3ac202065fd1e77f4fa20eef3b3bc0c2a7d610ec0647974e86e7847a83255df01b1d242d06c2a770f1df7cdb213e551d9b6fc0d9ed55df4ae41b3d36d62f9afcee42611384841c65d560d7a9d1b13a32611eb1c8ecd3eefaae975830d85678ffd856d51ac7a3e27357540ebd7ce79b6490eac5f6a61046476df210a9be191b3537d1e4cae4a63f4d036533c7a96df3183aa112c5246d7b5f8a64e0f0e9c4896fe3b7daf64c77199611acdb58a26b45d5570f703639088e0f154e9057b806767b230693ef5e84f7e0a9fc0f1bff43af9a193905269d23abd7ef67d06cfd1061556c7f56be67da6aeb3ebd1bdc05fa72a9d273d116a18c13da9afb213952d95e5fdb2a274eb1dba2f98fab73400d5766fd5d6f9af76e8edc6a35be755261dde8eedfbf9e2c1f38a907bbee82982db7ad188d93dcd42d471c83c77be6d308c30775208827a36df9be3b0791d7ef120bbc64199e24ce8feb832dbbe677248553a0c815831f213091d0d26275fe5)
(br 98
(pk 9 25 0x5535ed9d662434499cd4a6e485535be6d319aafd269755d3c4bd3da7d091f0922adf238564a80d50fec2ee0a9de09faa698d7e19769a9120aa485d3e36878ec6a27316aa9a84d269d1d867283baef62133bd6e36878c5487082d50eb5cca0f5f9a849554c76ed8c73bd5b91a899c3aff856627c41e493089eac0f5236d514e7856933b2412765c1129eb9efa80d857e9b44e033175cc2aba47d72eae26500dbe6242b5414c3f31ae1ef5cecfe538aaf0fe7df3188a754a5c556fbce62be6776f98d7e0a7252e9d0ad7a4116ef60ab5b43a47a24ef8fd531594743db7c57d06a87c54894e9da76530ecf1569319143cc7724069d36c050c7a3e62e513d59be158fbe6ab613a9dcf6ef62b88320fb90a5ecef544eca3d091d47a923e531d82eb84cfae36d2676af55769ec1141558834b7cc2fbcf07)
(pk 9 24 0x491afd49296c1dcafb6be5f1ad26af1a850d42a98b5ff32d584e121ac2dd06949be64a80d51047c9238fd8d4eca6ca96d086aaffb209ce6ae23598c3ff47b4214d5fb189c67863f305b9ca66349b6e0bbd650f36b6310ced7df47404d21e38a2813fd21a5724caadf35eefb3eeab28c8abc104af705288fb747ae749be6af27b18332e7d1d05f28321565738f7142c64efbb8aa2ced6f91e6120908e2ed3d90cf1b4c48b482e4ca2778a8ab3c36492673085424167c7d8b224924ce153b85d22f9e98127a1133c2a3b249eca453ab44ee1d6654d3186ca2323d85d577066355b6eaa531eb7c2a3fce138f729feabd9dcdb58bb4158b64208bed5cc2ab7d85d6b104f956743fa648a48854c3fce3dc52bc1dd23a0977b294c1eed7cd5503924e2079b6ed624d58fefb122db1500ddc40e2b632eb7c7)))))
(br 120
(br 195
(pk 9 38 0x1d8d63be54db23c0bf80cc2b052e7369b1691f2c8083da807cf6a3d308dfd9afc72af07b15af8d5bfd346bc13eef656f3296834720ae08f9c43a669e8e3b549452ebf3b0bbbc22fb23c8effb16ba1d8d92b1df18671bc3e7617718de22c50123dc92e0f4c84d278d468285d5bf61b23bbdb726573be4f3177f52fb1691d949c666f1909eb0476d328b32596a6d8670b89c32aed2da5765866479e5927b5188cc755e5f8f434938a185a6e08ec92321e0c9f2b3c1e353ada6aba0e611a9e945de594b25e2b2b79ff4b83c8e3309016dea2f70eb3b6f7794fd844c9012c92bca19c5a0aa6a59b4cf74330f0dacc5a6dbd63ebdd2db8a565bb1c620aaf4a15beb37d2e1941d6e9d1332b10812524b686c95bb49261264e6159b625b1213e1ce28da4e1fab9623e7a2ce501eb15ba395e392dc1e6dcbaa3bd7e6d8676d20d68932714e89dd47ae08347ad413b1d2b0dd2af2156b63dd4953b37e9a1d1f2f5bc1b8a368f8107b4cbe7)
(br 205
(pk 9 36 0x25ead313b7d5d2d982695ac5a63b24b144e3040ceb7e2ca1032b3ff1f7d895ac8faf572ae89cf52d9ffbdc66b7165062382eadcda115eafca69b57bf6b926528b275bbc0cd2cce67df5fa056901afcc44a36f51eafde88edde89ebc3a2387425a55f2b1eae4284e13fd21052feda4d173f52b20c654147a9d38874643157875981e7f1c16289fabf754ad5e1e8ac06f59c529d5243d0b9f03df5cc2ecb331dc8895abe721ca4df65157a754d3336a5f28a4658a7dd7d684e976f928487aad0482ee83d63cb89c97cad40b6b21712b3045bef8565cf5cf0553386d63bbc37beed4f58b292b30513750abd9cd384ca19c2b649b613c63496594cce15adce6847adbef615984e66fd88f4db76c0f1ea78075e0a6d8959e98273213e368856eeaae823ff1b6b41e77851fcdf3965165de7a2755cdbe483ce5d50bfbd29bff751f03d262e90b88b4759db198cfacb19b697b5e3323ce8e32b4a4ac2ab5ba1d1c9a8d1c57e6398e84723986cac17ab8f693e97ed3a69a7d84caf1c4e4c495256138d38afce6115ee94f163cb0e92ca2dfc51f34d8e159cc624a1597e7)
(br 185
(pk 7 20 0x1565ce692470d1d9b69587420c626676de18c62bf0e8890a567c1bc69c40cafa56271efacb12ba8debf3b4ae44121ee58f8c42e958ef9c1f6d738ec93eac5133cb16e3b5e182e7211f36d8bbf85a9313a5f28975ec55eb6ff6498512db7b1da6737504e3e01a136dbdd45a110169999d92754da6989f2835649e1e097db5)
(pk 9 28 0x2682595efb4c4ef11a7d9e44926de3c7f2568948895ecc076cc6d26f73837e8449501656a38219c6d7b5f992e49db9ecb542d750f1ea680de8a502ba4b046adca464c4bd6af750efd063f65b25b6a77ee9bc19ca71592bc320bd26a3b6d8f1e72595655d0d0edbc3b6db1ccdf5ccdfc0b4f6f2a98f4a96c361d650cafd2b389bc2aabac8e2e6e73e724ea5a0ab04896e999d72010cec7aaa4349227006fb02ea6af1569ec922d8d5bc03153ed92ab8c70d578ffd24bef7c89b98d5c43fcf8a52650f78eae8f91d29ccdb6e867fa16f2b24eb5627b1d7540a1f76f9dc9314c55e6d00b6c9257c28c1d895b87b62f445f189d94e12399276df6f59ce5c0fcad26b71d15d959ced5f69edd7110ac4e2fb0e992569347c8e6d8b8aab77dac43a6a730f0f4bdc133c7f1c670ae52e6daa83fa8193ec7ad41f3c27389a8193fbd7af44621d6eb289e1f555a21138f9ad781e277d92476cb26213573661a9f07c36772e64a587b4ae5fe8e292ed77984dd171aa640f511a93876e6b11a8fa125f9c976d81b3f8a57a5755bed639))))
(br 115
(br 195
(br 117
(pk 7 35 0x1fcf53865b1d681d92ed0ad6b36c6b2dc8279e4b5f61018c459771c867579099b1ddeab8f9de3be2810f77535335786740eb590b8e562d7c664bd64976be6fb1465908f99bd8bfc52725afc5804833a3155a8e3bd235abccc94323e16aba5a74c21e6b5845e24295b5f73)
(br 124
(pk 8 29 0x972c8145836ecb328b826f363f9ca78c97dd164f90630cb754e867beb1704ec9069d0b1f47292725c85042ec50d635ab6426f365774378ae472ebd1297f049ec8cc58ced102a0c66daeb3c9702168e74a5cdb35389589b652db142e76d5b7a215887bcf4b98802d7fe0bae0cace69d7389dbe4ba38ee040a824ce966dbfe7642ebd62bc9c849316ea58f8799cd62eaa4d4c936c8218a14ac7f5685bd817e5ba5c10136cfdb5f)
(pk 9 27 0x71ef986c5de6f1fdda24bb9442ce676c4eab80564979e41001add9bb56b706cd7fcec8bec725249cd7eb13e177b0efe4bb5c192b1d57249f39ba9926101421f13c06194eb34f9042d03bb4c2e366abb7d8a6fd21727bd90809932b0d7dde7b7c2c42046692c711d33a5d7a016d8c360892f611d8ae7138455778f7af46b18b1cdb3db9ac4330f0d64916584bd42b72beeaf6c5b939aaaef98086bbf1db84c359880323adc04a26d89cc27339109ffd63d6b15b892aff9a537c8f3a078c5e2825fabcccd47277cbaae02bd2539cac01976be4ae707964e6473eda4ac1d9adbf2495f17cd4b7f2bd057fc2d8e25b5ecb7be84364937cbe6fabe47308d4f5eb139dc99d2ead6be3520d5d36ae52e0a789bfa442df19c30dff513dbfe4574e91cb2af0f55cbf5890a56041afffc98fd8f5d7b82dd37964990cebd256720a62f57ccee105ed998e36333e5f8cc77eab5b0b7c827a15fdffb082ce7466f982a5b0d8fbecc44e07b9357398bf771dcf9d5ec414ac362c39bd257ff12a6615ba30b77ecfb311ae7cb)))
(br 185
(pk 9 35 0x2ddb5093df39ea6962cef8cc583c99c9f6b1338b600fec94ddb62bb44cf2e3ac3176466c4842b71ee359fded9cc3e298d90d88ad42c2309f39f130300eae02f2c844adb5eff8e4c5213129afcc682639ed242b9be2d8a930b55e89a4e7b505a0526973d805a8e44f947ff28f85d7e313b242624922a15f3dbeed5ac7fe4933924c2c7078552eca630ce17f60fe84665a337dc9904422ce696970a5782dd658a0fe48130925da778ab5f29a598db60f8b85f660ca9e67123890f37d3efc49c512a3e1773a7b14087f17d5a1eec6df62abe58610a908d4fcf6f9258ab70bec56fbc7ec421f215ee016fb0b890c73c5c72508fe7b80ffb15332c40c534b53ccdf18e7ab42abdcd55efb5bac8c24b924572bb98a3e55c2c419726cac6d3c7ed2b62abcd43201e547)
(br 200
(pk 9 33 0x7cc84253290599697faf808cdcd2f5e2f8291ce48fd973398a16f32b1f09f285cb56e088accad7d9230a671beb7208fef61eebceb18c15cc23b363b2bd6029e7b971eddb12e5a620612eb770463ade78090411f2239eebf047c40ce64936c3c4101e57e586deb3c98feb035b9847b47001c33829cde212d3ce65a2d8e6c90ac4d3da5e561dbb1e49ed84ad05455b2ce6310af8b6623f1b1c95cf1ecafde00e59392c8e276d98a9e7b27f242ead639ccf176d08b70ad2435bc72d21acad2e275783c7d13185da1642f2e4828670ba4f7c07ec77a39447dc677d2c7213892ddbaafe116be02630abf14de66af5b68e67c67c92e88cc9aaf1ce4c93be53ce53f65824e5f8e748f8b8fe7d03d262fabd5a7d5682d82cc95fd8df4ac05b4a7bfc80b4e39c9793f3c0a6d57ab4c7497d92af9e298e39b1c99c4d7247f13e2e5770736633af9e173b67728b1c4d3525cc4c6496f256638a32b1f693be4cf2e272381ec230a562b83d26c92b52f990ffc9106ca20f17bc0f650d9be61fb3bd2308b85a8276cf3782d9737b75de2ea923905c90789fe93cf93c8232656a6589e089759a6f7257ebd7a23ac6241fd4b6577b33d)
(pk 9 33 0xee6ffac4acfb619e278509a7891eeeffb18d24b633b24d6c64caebc81cdf2d270d692326aeca769928204955c9a1716cb4eef9bec547c0b3bf49992a3126905c62737ccdf313945ab28547c92c77b03cc7f6692ab10ce5aff9442e089ed8dad8f5adcc4c90ac7c3bd6e2d876ccfffa56f6511f209854cf9df8f58b60a15992494a054b72862168be0a6f16ddb192ee06080eb2655c17061177ab5dcde7b7ac82c757b2855cc113d73ce6597d810faf594df67db5b7ada89a19e7ac9bcf6511f1f329044ccb457ffe6f355b9dcf6e0d5e044b6b6794b0ac40c06c892def755e8ca8ce9706ad3b606af23cd4de96e787d8900ca703883ae11f1348f9e2efb3d9dcf73e8f8cb9c9216804655dabf14e78057a29cf78f250ac679a075929f59cc537b2bdebfb1ecaee0c93be32afdad8799bd64db219c94a26101a075e8ae733db8376a79254e285206624ed984e6f585df679dc9c6682337acdead40e613b904ffc9))))
(br 127
(pk 0 0 0x0)
(br 110
(br 195
(br 123
(pk 5 15 0x33638f7d5ff1fcc952ab88952b27a2b72fe564263d797fda6d05)
(br 143
(pk 7 34 0xe39eb06e34ba75a63b0888475e8b6e84c7f5693251368b0d8764e11f3fa8d4f4535ae28ee7567e2308227ab22885f613ae9a7476dfbf1f25b1a9ee50e34a5dafab6f47ecd743a3d0e2774b89c6cd2d5af9737ebd0a0b0b2d49905651e97b07576561b56948ce4913baffc164c948ee39038b2f75e308c2cc3ce481)
(pk 9 30 0xf46a75591a9f4f1ee6d6feb9ec34531f6be2671d3257b816c18a62279dbabdff14fab29d51f2c164f6fc3c179712c352fe41e092fcf74c4f299645f23f96fa5c1e793d35ae82ef40563077f5cafa7b323f86c17768ec6857d5a129223bb49c511d93d86cb2510bae5b7298ae271b8e06f88f7404cf6bdc36cc94c2e83b82ad1fcb251b127f183ddbecd56abd7e478d77b5ca6170d8f4bd44c3396436530bf95ccac3d96d31a9ef28b35d55c3641377c14c2baca62dffe38cb70495b76b4e49fc77c70f76679db92da5ebc1bbdc95b836dc95ab2aa2171df4c0377d6f2b249dcc972489333b138dd5a2b28e0f27a575717482684ae57bef9eb7952f7cd78bbc26ac9bfb1e16e7120a2d5bba1d8d864b92e0ef545c6313745c3b2737d9a7b0d85ca2e7983a2f45ef9becde20b3b5cabd7e2747876614ad1305e6eb87768d204e98e3d47d955701420e8e3493392bdd77b820aad11d4c9583bbe2dc9698fe5efaf964d7ef594d7c958cf7e5f9c9d7ddc2fafdff66be6bd0537c594d5b2d896d2b175e0e8fef118af4d65c0ba57eaf0fc5)))
(br 190
(br 86
(pk 8 24 0x16b19a2b1d9ee56f1706317ad8f3cae85f7c6dabd24f0117d68e2847858277c2e27726f409ea19a9138b639b7e86aff9dc574ad22cd44de2ab8557eef0d62d2b27d3e1385e98268b759f2b41c5867295b82e75982c6ca2e3698368a4f1735ffe270d927d3e23b9f08af5d38a28907662a2564926e38662de21b4e92aef7529e4afca2c71f69b5d6472a2715c7dc63dda617192b2f162c8808c880e6313c5434d6e5662f885c9fc60ae98635713b7e9faf45f327c2662850cc8a1124b4c052293faf23652af8fb6e41a5)
(pk 8 28 0x7678173d9ab284de88fa448ac502d5b3c9d7277d8f9a912445435e3c2e23d038ee56df644d498a2270d2542eaf297255e2fbd173389cc7f48a66bfbd37f837ac0cc58bec9a626520bdfd7064f87045a56665b8c5a62756d2a63cc0e9585714df4996c0acb66b944f594a19ad7292998155c1dea35f2abd2b2c8aeef6385c35be9eb927848cc5b6e12d8c85f096b9bfb377cffbb704ce247fdabc8e832ff9658e456e86b4c9ec52486811e0c8fd713b56557adcaf2bb7a2deba43104bd17ada64ab5d957e661f77f1e57fe31a42abf6dc7c5f1d228ce49d688a595786be85b5fa8ffa26d3706b931cc48277ab46935b3146745089a5e3d2691751f579db127d16ddf37ad2866a4f7c57638ce7a5b69d26add0672fa45e8ba825f3537b))
(pk 8 27 0x55989d2c3cbb8b1c4767bc58e171aac8eed7d1c64774aebc0462630455e1555c4e470cf94e4bc878eef2471643c338c483056b80aae3eaf3acbbf16e161bbd064e20f452fc890b8be5966af42ab115cd5e234123fe0f75966a456bc99c957b8319522a4c35e2272cef82cea49016fbc5c966aae2fabddd8e2287830458e8c4b7c56ff917d9aea17cb7bd389066d6dd72137fe2de45947c0f66b17b6e48661e920ae3ad66176a56238c21e6082a5)))
(br 167
(pk 0 0 0x0)
(br 190
(br 123
(pk 6 30 0xb4964b4db2a68be649cc5b87d3d2b5f851be6b41338f98f36cb8a44a49d31ecc831e1c2b1a49519536c2ac701004ce3cc95c2ae89c7ce68bf55e4267f3d93e8884d49653da4df3)
(br 143
(pk 8 29 0x1dbcf06957828c5b4a6f54d11faf3cb7378e2f2d741da8e571d9a2b948a8c1845be44889a44c57ae09b56b4ac061c2358f2a15b71397ad45b9ec741d4198e7d2f2aea9bf4faed39af55e4cae4f9be36e3278a4ee0a41abaa6bc98c6b01b32f467fd1adca757e866d0db8d64ea9257b6e78930b1cdaef0ce478d6959045a1d7d0d8bae375ca399bf9cdc4dff92ae87c716aee354973396435e529bd2bb708767267af41adc73259357a219ce7f47164841bb9bfabe38adc3385054fe38b99c74f22b691d7b163981)
(pk 9 31 0x6befa9fad68b822e85a4e2b8b62f815aef1e0afbe928620e76f63d89cd49277388bef18985a7bcd0744ecce15cdbcf3898c09b079e7614e7939bfba29a0f25571ab99beb24f00c4ebad5d27ee8b745d17d727355cb2f1ef13c478c9e29b7c7f639dae5baf14355ce660ce49cd570d8442429cf4c79cc5d17de2596bf5a4a41753d6ea663089b64df0939b74b2f9de87f3e3b40557678275d6e2dd10ad241174593f1de23b0826004c286b594b638bb8b1938e726c438fad5d63a28373697a227df2542dc8f1745b74482f12cf78f4679f1be2cb2e67b1886b053bababd357a21a20fabee20936ffb271e3a0d62fa98fba2297c04c7f4357131aae17cedeb779cc731dbba4c4f1d531ccd6298ece6713d9648317cc6ae8ce0ec67209dfa8e27b49164c43885de49f208ec3e5f3d8e23a4f3bd35e20e93fd6f19a277047f55c2aef39b4f34ad07a4271da3c56c8202e31c74cf2c8fbeb685f37e5)))
(pk 8 23 0x1dcaedf6dc83b34f7df3e270ef1c793e951ab6e153be521de8b3cf535db4111b7a878f63b473aac8ee04cb7e4e115eafd5d225ae0f0f8191e610a91deda266d39cf192980305160b5336c0b577cbb9ec720cd7816ee270cdf95abfca4f7b202b88e85a161e06ebedc533131cb0a72d92db55f8be41c2a410d2fcec06753924cb8d4d62709dcc7737f6ae24f750d55d6471a985ae64cab60ea98be00987e5c3c0ee78b1c82c64836dc922fbab8c441d8d14c9cf1ea6d84ec32c93ca4f316f03c24318d39ba9b66d23a56caed4f050fcba5))))))))
(br 182
(br 145
(br 159
(br 161
(pk 8 25 0x35073d9caaba65fa16ba01b6d5effa516ede3d3cd7f12f51502edb6e90e7a2275869d18e2a6672a7e431615c3f3ddf0c726b74550e787a3616fe4db46279e9b6933ff990d3d9b55fc17e59a636578f3e54deee3301a7aaea6aed56df1e9dcaba57d918e4f9f69ee09ec2cf3954c6e82d9fd431f0b7f30e4523157f3955e6f57fbd12e1fcb53b7b94570a18c9333d0f60e1f02b3bb162cd071b0f855ec3995b312b842da5cf61e8d8ffe8729355ddc4c85b13203bda6dba7732b76ec898f59a74b18643df61278ffdda19eaae77498ffa926634b9ed0d57fb00ace785459be930aaf5ff368285bc82a953a0eb2dabd7d5)
(br 197
(pk 6 17 0x1bfe8352abf94c6fe72bff50fee8cca30d7111b246d8b9cc7b5785c34a6613ba19ceba25df3e817fd5557)
(br 171
(pk 9 36 0x5a0bfc6ea9c22f9ec8290673b76f95ded936ef2aafe6d19aeb36fe5ba426ab9f36faf92afbaa2e9c54d1e5982e79033822d67798074d368f8cde7db19ee9d7ecaf9d12f5e2eb5f6ea0c6634ea57105bac7eea3efb7121c2a51c44ab84f69b004cb472db8f5afa4c3d0525ab2aebcf3ba38fd9f74d00fafd3e829e7affc48d50e8cba985afadf17df62ea9aeaee43aa92e72fb6f9ecf27e3d9afe19c39748738b6e534dabafb55dac39d7cfbaf59dff25c789f3d403051eae130af7fa0e65ddc3977808689aaebfe6d9302d348cab3ac63c9dc7ea87f75cc6efd07ac7e526a6de894eaddf28a115c4746d1ac78b82abb30a05aa4aa4dd403af2bdd514660a4abe6b3ab55e2ebf2ff9687e1f450d5e8beb5bece20ea0c5a777b07d1774e62c3eea0cce5bfaf55d1fa026bcca79857ce5ff35bcedc39df02983028b0b803b74ec981f857e13b069339dbbcc88cc14f467ba014a8db9d13da180ddedd257ad5377c49567374034aea1cedcdaab2a82b6ef64d8f1a3d2f33886de9b7113764c3ddf22c387fec451dbb)
(pk 8 27 0x7cda0fc8be4db1f1b67f44cf3993787c68a9dcf30c58f4c6ab0db6fbb3caec7e838be1e672a86113d91f36af4dfb71130159eb6174985743616f90980d627f175dac7efbbb769b4c6ab9eeabab6554d5eedd69ddbecccc61d2ecba2add9145b269d37a0e7b57957eaae77ca24db75ee77298fc227aef7d020adaad1341c7e2a02e600cdf768c5598d135ad5d299053a347ce6aa49d5c3d028647ce7d24406233e7b875f8abc37a3390ada0a0e3c4e66ceae549379aa1fee1226bdc91466ddc7999b5a747d7097c9b6caa26776d07f1faf7b07dec729b36c2fd55ee4d8e429c7955b4a605033f14c7c68f616aabdd6b3b94f7ce7758673819710ef22ab395ec6579ac2ead6ebec34e6713317df415415ee036f985ff228280a5))))
(br 156
(br 171
(pk 9 35 0x15e36ab7d0b5f61d99b4f642d172f6bf8aeb45ba0461fa80a2d66bd57f393654aeb319b6e037b9c7c9836af6ea0ebdd7a93053685b0e6b20ebdad10f7b89586af6ea4db736a0caf1c9adc9ebef202326060a6601fd21cc18077a05f2df637dd5534e202de0c32cbef5156438d1e09c15bacead0b72d41b7c1259e74d02ed5e0ab4da3720af568f5af1040c43d7c882daf2b7ab19d45bd7f927554f9e570a1fd9d5c4ebba3aabafa631b48b6e7ccb47c6efb3ab89b5e59a5198aef07eab5673680c56c14729312f91a04319d98b79b0ab58d9222bc3bec2ea633383f40807bdab3ead31825e54d3886a455d6a15d3944c2b24d98ba47b5f1fc17e3199f3519d6a1d6b57beeabaa9aee0290e056a5a23672171066b266d0299eed5029ad68aed5358abbfb74b41c8bf938ace5531a6cd7a84db339050e45cbadbe1cb698c1ccdc98390dd55ea4d562d030b55d359c5e5bab39aedc6bf61b7617474fa0d4daf576f2ad3cc56d677cd22867756a026af0d8aa9357b32d5a2ea7d56dee2b8b12a1c825b8adbe6913186fd47ca6f2ad5d9c5f6095ee3b1c875260a6a77d323)
(pk 8 29 0x3e6676ab28b8c577d6dc14c63f6f83ec6f10be70d4d85ddeca4a1add7880744cb866d799c57b97bf8e99b2ab22571e83ae476134944bce7c4072bcfa51a5e852adb309559aa08faf38a515d8ed30b0f3df150e4a67769bc874f9db35131fb9c37b50b176e4e7ab36a1c6bba0975056f85db77db8d5496184c8fa0e77754071d845afb8215796f0df0f4c570ba4c6ffaf10d6ddbefb0531a32181))
(br 127
(pk 2 2 0x24ce6d3)
(br 173
(pk 4 9 0x7d662df36647c8d76634301)
(br 157
(pk 8 30 0xbdf4d54f4ca7cc6a69c5e21633fa7b6f9282ed36b78e1b2086b02e9305f5b351346b5ee6ffd6330680eb5b32c71fc8f1f3dbc6ad8f704c5d18d262faba2e828d6fb84c377d67554d2ada26809ad69177922ab65a42f14a2eb006b26e3e4123f4c1b85c7c41fd92d55eee09f6396caaf75a2ab330ab395639ff9b43d6ff9047a81117407dd3db4eec931b1f5d529066a3d7d9ddc4af4985c243a0be11fa1d173c6f463ca5299a9ddba3e172c91ac5766f1a1762e6abdcdafb15b0ef39bb41d53c46ab2dbb755f940acc32bab654bacda3dcb2ddbb5ee4b559ae0d5b105ec4d0d8cdc5a6a6868742c8e1896ae15be576861aaf05f5f3355a9a4988806e26a779e1d699181)
(br 175
(pk 6 24 0x86223730e55d8f47c3e3a4c9c4717539874223f2ecf5dae0b319fd24ddc59156f0485cc64778b7db7010d)
(br 119
(pk 7 31 0x11aa3e5bac556bd134a65132f50ebfeaf86f2c71f728b9975f0b642b2cd25398e63e2a3f07577a61323f590fe9bb40f86dde115966eab065178b6e536ebcbeb89bafaab38a4db755788f90ffcf2ab8b86b34e64a6e39bd9a62d3a41)
(br 171
(pk 9 33 0x3893c8e27d2fad65b968f869060a388e30c7cdab8536637930ac9ec2d86abc6e5a7da688f0153482370df5664d90f5e7b48869ff238f809c460c345ff2f11b25eeffd9d76e94ee3d298e4d5262bd64bd3736ec6771acd4593d009c9f68307fcb32ae61208f91cf296ad82e637b0e43d6636174635993198dc146305ab8c62db7c63bdc5d57b6e7b78888632cc9bc8fd6b164fe862ca51f19535730dac63975d7c057fdc108a44d47ab257df6af1c8ba4199fd083397fd5a57aa0ba39aa663d757db5f5e9f3438abf41b665a16de9ed673ea5368f97a1352844df031ea63ebc72fb08f5d6fb7b6b06663f4d0b4ab0f0c86365d55a66877ac7c72e6426f98e5f69d1f7543398aed3534fb7ad564dbacefb0d0571ab05c8766bd426dd1ad147046c3917044c7227112ffc4b0db2a756d0feeace71231b512fd8ccc6ffb74d47e36536176be704e56738bed277a418ea47872bb4c3e8b761d03a03137b536af69a18dce62cebe4577b6ef9ab4f654d1f5d8b2222c3300cf50dff255ed57935753b89a6d6be630ea9a7109)
(pk 8 36 0xfa7511c0d36268fc6b57944f659ae0b2aab1c2268e4a8183661d14fbbee08fc3f791bd786edf9b173aee8452bb34a6a7706f55e4b87285d4d288aed33d0ae35c72adcccc6e6176ae5a77a204d7baf4221763901dbff5d47f23c848bda73698d84a7e7c7300fb4ceae1ec8dcf5daf2cd56b446b7fcdae0d557945afbedd4289ebed5e6b942edf0e909ece6c713457534e2d386b23120c297b4e7f50c3a533b9abbd76091a41010b)))))))))
(br 120
(br 127
(pk 9 31 0x37e8548c7e3b126d6dc69b1fcf7789413357d12a0c76f13d664b6434da0bc2686bd2e143abb34fa6d0bef9be3f151c42dcb10e58fc81ce555eb1fd6b23c361acd6f8254d4d854d57bae5cc39c35ad627f85dee90f408f9226fb827b049322311369449563a586436169f3fc3fe276066fe266fbc48f8c3e35361f85cb64347f0da8f0d3e1934d18f7483658478ddf1538c968cff6fd50067652f61966b7d544a951ee1d1742e9b536195e46040fbfca24a0906b51da4d2ebd672f7ea2f92c9407e87f7c4885a5afafc6a3eb06f12be8647afc5f6fbe8e8aac6321064abdfebad34aa6a46318e87c31ea6baafd6c9be59efc155fdde963e874987432e25c9c4712fafdbcf65cab94cb08e5c0e352f87b2e6f36ec64a1f8dc5aabc3846b10a9fd795feb210f775705267b66864da1effc499ea3c72f12e69214ef79d4f686418291e6aef4b8f55e235b8e8463daf1b8e4348f3da187ad481d28be9d3890af4f8373d02218fcff78889bd7a873195fb1e4a86f973e19499d9bfa92487ae21d28a58ec32ffab484053639dfd7)
(br 115
(br 126
(pk 8 26 0xef57c58364a10ce03de970185655dbff338fc8e9bbf15f49ac7857d66c12ae921f3d0f49b3ed45a5fb186cea28d211a642b6e2d20c96364737f7f92fe6236325f18a404ff59751690649427cc92ca9ed4f99af90689c9b6ffc57c70bd6663ac1b10cf53fa8cc362553bd4a32c6d169f050fb5056ef423fc6ca5facea164f465ea06f951ee0db6e7f00e312b1e3ffd6350a2ca1fd906a5f2c87b2dc66dea0542f58cc0cea339067e352b52ec106f2909b42eabf262f7ca8f0e330afa31ee5733bf123e2270ec49727b9cce990c2b1e920d9fc4ad7f0676547824932c91ef0db720cff01b682f3a55dde9615ac11ee3edb11a388f4f71a747c3736199e9198936c46b247719f8874bc0380c83583eb39)
(br 111
(pk 8 24 0xff4f1b6ab99a78d8540ac4875a31b48d24393f875cb08d5757cbfca6b0c4f1b0ad8235b582b65431b65d788f55daf8556b57cd816599906f1433db5f368898c345bf8f6f5fff9ff5cde6471ff6be339b9ff71e2b9a9f858f1bad056840ce1558856972e3682d7816098beffb5f0c1bd87ed419ef35688cf6ffabe0b63f9077b56ad7098f68557300e57d5eb0492429eab9badc63a26ed25399133f2330a6db5b75ad7adfc96592d5c8831b2beb4157f8727a43eb0fc2d3ac385b75e98cd492422fab4aff5)
(pk 9 28 0x11909a894dbd43ac548f0e11db4d7e63ed82155b885947a1b0898d7ab97516fbf9098aab4994b667d00f7850d4540ac1cc69b0b854f57b8087aaf89a9bfa31edd72bd19b51b799cb5bf87a2b0cc6d5e7e4915e372c6d3eaf4ba142cb6be663334c8afa1dc69b288fd62438fc54c7ba0f4039615874dae57a6a15962e0abddb2dfc994d9f927acb95e3e96f5e5a36ffc5f568b3d75f0161c99bf0bd151116e24abebf0cf7b82ada5ee500ec7806e102fe1f855ec3d8672ab92cc29b639453a5b91e422e9ec03c6399f92f7c46ff2ae8e4f30854a2abb1c8f214e9a91f32158da5ae5906027f9448edfef3fe3f3d0df3f9e718ffd6159b8dd244fc8e9d2557e4a739e6fcb1725a6f282656e649086cddf32c786ed437f588e589614b44a961716bd92cd45b9fd68d47b94af1be043d4aea6e56b2b24ccda059610a53d6da965a32563c7fb5871aa586c51374e91963ce47ad188e447e9d4b73592489d231eeb84f6df3fc2b875fa6cd487156beb92587e2a149243e53abea5855b4b905001d32013780cb2963d25a316eb1ebf399793)))
(br 109
(br 143
(pk 7 19 0x1babfbfeb052b6f0e46319d93e59b7bf1c7b325c7aff98daf5d25e073e6841af1e310fb778b8c87e8e29736af5c6afe637da414697fd0e1ab2ccaba46fad7168ed6b4ebc5b7471afb71d)
(pk 9 31 0xbf0f411d7715836dc4da4a4d417f2d9c6e4786c345a3b239fe9755eec38409319d6af17e33fd7cc2ecbeaf0d38a4cf5af0e55ca619b4f6cd015ad2e3b0a9641b3f23a77bc71421edc78c7ca8489a6a1a9d236659adb9ec8ebd55d2e479652c773c652cdffd8bf4b3d5786a4ce2bd6ba78e8ffdd076ffabab97ac92e0a32885c33992bcd076653649309459436ef861d3d31bea4c875e1a3eac7acfb7165b7150be6be2788ef8c1ef79242bab88d0d572e9570ae690dec0f76fff31cb3feafe930e8fe59daa748df2a478ba3dd9a59145fcf5261eac8e32e03213f55c472c9323fecf6f00bd79fa7565361b211c7cbb6e23bfc921bd5ce3f10ccfe595d3fad60fd661892969701433371ad634fb25d0cfc089fafd7a15a4c2bd822cfd1c7d69b249c498459fb3ff497b5e8f06d0ca2494b7d9af5b6b3ecb24d1bc684a93cd0f8cb05f6ad16b7f6dc06a55e7166145c7a0e1aed5ee86030d985363acfe7a2110979fd9007ef478917db8f866dffe7fcd6fd7c65e9be747dcbd74fa8e244dcf657a3c843d0ba75fe3fdc70cfada9b0df355d1651c064bedcaf38d229479fce67e2f3fb38d5c9d71ad72e7a5))
(br 94
(pk 7 28 0x13d1e9e333d2c79aa5afc5d2644a04772e91212385a578f41c3274d38f823e6d37d9885ba26d2644d330c28f8997594d42b8d4b590f405b75fda20b65c848f19004c2224bb06bf464fabb77ea750c12b93edc576d7)
(br 113
(pk 6 19 0xbb38a79322d36c3386c850cb7278b37e0d86511ad5c36ad3fdc66327c9b7b7d953da869b4b2d727b78671ad8237df98c3617a46a8e661edc94cb25)
(br 137
(pk 6 22 0x23cbce7a558e158f621df3b1e9993323c2b58fac433b1bc60b73d970d51145241a15f15f8467affa441a39cd570eabdb71f)
(br 169
(pk 7 32 0x154077ac1472e08b6bef32ceb1e4f84c47b9809afd2be4c86e344b6b6c79c5aeb978960d3c34cdc15a2ff0d9af5d0b86ddf3fdc15cbc55d1d85d9926436e3463e1fab996fdb72feec329d)
(pk 9 26 0x3f41c83b39eaf30adeb25cedc61e8fb1cebaee5deb2111f19ece622017e1eb9b2b061520cfdc18c188ef3135c6ab856b259efe9144746d1a3e9edb8cc1fadcba3b0fe78e3c64f1a0ed6f49cc71b38e37e12ee2733e3f0b1ee2b39db2a6f7f14b8d687dc788c973b59d3c7f7623525a27f1a9abd398f976ca15acbe649ff93d2ee3930747eaede32adc5a3b0e519c780aae7308a4d7a96dbed7af16dee966357af4c2ff909ec20c23efc569a421e96b792e9b731bc641477e5a43d1b65f88f61bcf9ef18dea4da421fbf3b06f97bf3563908d0df4d5eae4daff9cc341433c9822044d8a9cd4d7d8dca4f434876e0fac9ceae4077782acf7c665fb56dcc67fe4c8d6b579b57a730125fec3f2c96d09275729a16785af5932b38beff8285c3422732120eaf3688357afc4d704da59d9a3f60a3c7d96f5feb00d321f42698111e35640aa3cdb211f719fc4bfddac1b94d63590d36ad67585b93cddff69979d82b20557ba3e5c4f5963046d7484d2d67e5ae45937c68f52c36e31f5fb327d5d2fd))))))))
(br 115
(br 156
(br 161
(pk 9 30 0x2186e2e3faf4ee478e8855db3d94153e4ffa1833049f8e7b62ac738e6c6e7ed6ce3bcd0260fcdc562ad8a9fcaf8ef3fc6e6ec396cf9077d98276bb87d4c151bb1ca68137953bf29e8159b3b94d8eca7fa1aedc73a31cf4153e777069d0b8c9ded6d6241e18552679575407532c370dc8f3d05c577c8130ac86bb7d6f9f81c3f77b990c962a376382bbe2c1327ac70bc336896fd2c1763657d6fe6438f631fcff23d8eca16ccb7d72530adde7b3b86b1a9f7d92add86bcd03a88659d171eb7dde778f4a70df52c084c9449596afee0ae526630f428feca478549d1fef4f2264aa7975ba9443216e0b2a4cc6a6df7dbe8d8a57e35bdd262a71e5379be69e1f661fb24667376a7a4df37712adf13432517ccca60fc9321a9fc319b5bbb24d48b53de58c3f1cf8323ca61833c261fdd98c3f8132f67bec26c0e77665f36b7d46fd23e635dabf95f79369dc2f720a9dfe99935b171dcdd3a8604f26679a59429ed4aa78dc0595dd4cd6d5e1fddd13489bd7e0fdee1477ed14619be51a4516f8ccb405e4de6c835c328bed62871fbaddcb075c4ca61e60a029e39596fb10796c6653d37c2f766fdc92e18da3)
(br 167
(br 180
(pk 9 22 0x49d82bb526ffd475b8f16e7252bf65336a05fca57671e66aeac79e506e6729867e435d2aebe8baeb2a4182594344670ad8ff38f5b29a2b842f132fbeba5fdafa70b7cb1e932e8fdaf45b8516ea5ce4cb75d5f4bb16f49c994cdd47c83521ca70b7f3dc2bef80499ed97d19c5bd8814c658f73396efa71faf808beb5f7583b7f174e3c67bf01b5b81b6eae82a457eb8568c9819c157e464797c34509b7f4e12dd5a32793a8cac1ababd354e12996ead7d5293fbd950cc910236779897f8cce5f6ea04665d7d15b0e6fd31e17f2bc4ff37738391b7191b9dd64cbbdd374ae5db512ddc2f22b0e4992d7f5789fe4a29b526560ceaf1264df9ef6d37bf822ea6b2eceb4b57977f6173c848eacca6bcdf66b487f8297df6196f906a6fc9b1bee94f39babbd7ceadf0c066b56e66af5f9bff67dfccde1acbe43174eb1b71949abc306bacb1e2b9ac3b5f14c5d39b9)
(pk 8 24 0x91089fe5a77dfd987b9fd68af33e194b2a89ba87efc9484d7f492ceb02b8cab67d24bb5ffd837fbdf12c7d8a3778809febf2888bc82ae49ed412721ca5b74759fe6adfdbc589626e6f663edf43865f6a65e617d24bfef4b5880696a24b01a0cb1fa588ccbe77531e4be2e9f3a9dc2b0482a00ebb52930af221759f6605533ec383e5baed267ba92999b4bfb7446c78f4b29af5f4eee70d9dec73fbe1dff67ec5a37e16a96653d5ce6dc6bf205771e58cd54befd97ecafa5d1915ef2a7fa4c830becc911b6fb585419651c98c911115ea7996cbe63f82afd0ef325b657fa915c0b5fc7585b0d926ca17e97b6898d9430e59a98b64bceed5ebf65fb072045cca0a6b1992607ea3))
(br 171
(br 180
(pk 8 21 0x4380e20c9a2e84bf8547d00721809929b1b1ec6aa4bed7c2ebed78290e6bb849aef23c72dd355fa97db5f20c4abdbfc47f886314d76117d52cc6cd5af9d1054a4e5cce71ed7d7eb85d4c91feaf358721eedf7263d97f5e3a22b82bebefdb1bad5fdde091b1350cc49a9d4368c0dddebe407bf06cf901c5d6111b71d7be818cc726497992ae0bbcdef10252f97d1994f96323c911509b3a15fcba36ff270ee847e4a66f52f123d0ed44615935b20b82e466ef14e91e3a2151f6d24cbcd9afde217fecda2c7dbe8e4573c8ce7916bf707074d105a3cc492a157b679e3df)
(pk 8 24 0x2d7f62f9fea4062dd491e6aeabd5fd7828e5799f4b7751caf329e285c6b00e04c393686e6c1b48afc2cdac72bc1674726f665be1743becef2cfa97c606d2ed677664c4bbc7457ebcc2e6d0191e393f86ef26250070c1982c74da68a45039dd3a4a0b9e6f4ffbf0bb098e42f8e42cb644d3fcdb798ee8f3e411224a8d60a17429dd6b41db7791b3e2578248d2160229efbc5985ca5b5af814bccfa9568446d390b9abadd814b7fb0165b7c721729fb36bc4ff0dddefcfb3ab6a915d2c3060fb642e15c7bc99926d7d7043dcfb155fc67e43b9f2e8c7d441cfde8daf3af8839fbb1dfec3bfd1adf77e7da585d667fd28cd6c639d33174958e1b4b52df15))
(pk 9 32 0x75d217c2af7964dd7ac48f15c5bef9bd0e0cb537626f14e9f9e2ff77857b6cfcf92c41e59aae4ff5b91e2d3f82543654696be0355b5ee3066f1230701d7f2c4572677c56caf0d82a9517f183939601fa0ab9c19c2a1fce5ce0383b5f26456c031364cfc1680e689f86a5ced7d7ebb3d940729ea26b280dbe4792a431baf3656d15c83814e9abef321701b7fdee5d0290d98158c97b721d2f100d2379866af96635a26d38f4e175e6725e52f3fb2be74838135f209afaafe4a944f653ae70aa629382ce596c8fe3723c2e914e94de23f00c08f9af187ccee5188ca2037885d3a4180aece38653778564923c6e1b63a6c971419cb4392d2614571b409fe57df8b07fb34ab47d6d175bfbf92cda027fabd2a5787309e50fac5db2a618db7ec2e8c2b5addc390c8fa58ffdf28bd9ad9268386d624976a1c89bb5adb36e8588d44463cd8e664088ebc2eef12da344d22bdd8a0320d01d26bb6e85bbd8e170c9fc3de75367b963741))))
(br 161
(br 175
(pk 9 26 0xbf1b204f27e809a03bb4da3fee4367acad984eefa3fc0679c194cf1dfb47e950b4ee0aa5befacc26c3374098fe963092a030536d0386cac481cc236cd1acfe19c8f0b908df96cd66422034f2f3ca3d23c2e255a9e4ffbd37f697a9684df7eb3281658b43cc0ada5fabf5ff9895863e69c32d8fe003b25fc0af23390ceb219ac390d09f87e43917ac2e0c1fb1fa55f4dd921f98c2d6605a4eeab686963fa98f5a19953b9f3e619c96c6ed0fdfe3246eb16fe0b490d5f1fc5a4b254541fcc67e58f629a8545b0e0461fe8839b2364330444c2a7be546eea4f4b431b95f2d350120e7e195306e81301537735b1ba19f0fea4fff59267757bca1c5f431fa9cae67ac9c2391fd2a177cd72ad31884d68609ab97cd265139f53f1a83395f7ad7a63a7ec961c2932c7a1afc427f0e354c86ca58af8be6b2d9239690cff3d20e7f9f1b54bb47eafeb97fcff3fe722d022864c667d3a2658c3ed43f87108d85bb)
(br 169
(pk 6 24 0x7bbf4f78ca9f6ad9459a9d753f7060ab50f64436a519168162680e1ef6b285ceeccb143633460cfdbe911745a775f8faad85c8f6ebecf)
(br 180
(pk 8 27 0x2b12a4d0d4ff4216a472f6d7ce664afe5a1c8526fa72aaf779ecd48f17425b51a451961cfddf11f8e3fcf86d993227b578b8f73a067736f1512d45363205d4bda0ed7ce70c6faf4223e1345a10b8e5226fbb06664cf0ada548b830b39555b63ac50cc74326844a348c6a45d3a6f029f650cf1883cb6f226a1c175db1dafb5be301bb531e3e867a1342df4d45d0c1867331d639488babfa4f286ed5232aca662691e3e9e7f9e9e5cc733ffa9b83d20e0a2e6a0ba65d443f4ff399baada58645d5d81)
(pk 9 29 0x5a3ca5fb1ae5499da0c1afef12facef2d40724ef3c53d65fbb9a8b424d2e2e5276ade64ca3605fa62a4d4c35196fb19772c30615b3709a5d48884ad1b69fb3744437f594cc62e2bd0e93689afbc61350c60c585baf3ff9762d225acc87442e7c77ab6169f47cdc428f1749343badd86e21a54deb1b2921fe94facf5f6b322f50e9478eb298e4425ae0cc6efdf0fbef5f05dbf2c631f4dcf9dcff6bede255f8179bbd4b33382f0cde0bbb8deff9d9e351e24c185f57efdc795cce1c258f1aa641dd5f6177cb0dc2e6545f9b818d7b4bb023bbc974bdc512eecb457e13001c0da6e59dc06ef3f8c5eab93569e6b3cc8f409b63d0720e951332ca21b8feb97fd766a6c87f35ad91c7956e1ee9b5cbbd132dc6c8d62e8e45a66141ba64367cea66dd3d902d2a67a168fbedc65114fd8fbf6436313f536b1289b877255263017786cde3f3ddac7589445c1b98cde4d4377944373aca2de58d962d5c0dde696f59447dcc2d3d6e62a08f3d64d3fcd7ed56c173e5eb31b4ba7311f0c171582e2252a61ffada1b346cdd7f47718d4dbe793af5b32513086e5b146c9ca8645ea94b9eef1fdf7b))))
(br 159
(br 126
(pk 8 21 0x661ad450133fe18fc1c9bb5adb9fe1b8636afcfc57df3667508c387e013104c2177fdd5ec8ffc3d7c1b9307f9b439fe1b6bedd1c873eb1ff266b9e1f90daf85c07329913e901932cd5a2ad2472944043f35f7fd62bf35809328749b69b7ea1adfe4aa321afc1461a55a393fcf2da25d8f289ff164ca4dd405ebef1d66c83c3bbd26d8f36ca24c8fdeb3fc821b9d083b69fe51325eb7539439ec85b4982f3acdab9b29d1ee3f1f498085dde193db6e3adc1b34ff5ebfe41eaeea1bfb)
(pk 9 28 0x9bb5b32198c779edc6ded9799f308ae6f374cccd1b3c9f44c3e7f308d7eb3ca337c069b3fcf6af9c136ad616dbbd42b8fdf8daef3c99288f6dabf75706d6c2dbb4073d133b8ae91265942c3665510be2949ec7b2445c58ff16c99134059f36033bb322d1938a2a37c3364ede793d2abdc325fee8cdfe522e4c9459618ad4a3e61230cb347e410b9d0f6f582854363a33c7b4ac70fce90e6c9fbe21d29344c958edf5882a75046cbe8d65ad8ca243171c6cc8af3d07134ff4d86ca2176f8b7de289f42d8aa50cb5f7573149eb864dde9d0c85c086dd9b146d8e3eef288517f3943abcda4cc1de798adaf7628da80ecaa21cbfd1856c46a21b0bbbe4c1b0a8b0939e7ef60d855f3439bc2e3e5143cd314090d8a174980bb98b3a01ab8f63243df7308643dd5acff9ec93d))
(br 186
(pk 6 26 0x3fe6a4657c5776bfc5a478be6f0b864ee55db43f16235ad8e7b0b85e557f08bc8fe86c53167492537d)
(br 157
(pk 9 31 0x5ad0c6ee0d21ba0ad16e86f266d1f2123319986a2156a4de55e830d11a895d7e1321851acfa5a1ba1ffc37d6e93c48dff33d6cd4a25214323174d6d135b25dd0fdc1779b5f487db216d2cca5f6efc51f9e431e24dc2e463e6693211fe518d0985cfd992131e09abcfb867892555ba4f26ef99e5bdce197887dd33dbb8a55b664341288fac595ed3a13d08eb413639056b27969ecb5e29e2690fc647d62530d3aca2c15b6f889a6c8f9e91409b83336bed6c2d56cfc16d194691f0c8f4d6c9714a48ec42eca9d47192213723ab96b314dc32110b8c68c4d1f88d99dd0d3aab810f67e7ac1729377cc8e47a1c1556cfc8cad293f2343fb2196936df3c461b85cfc5b3de239ee7a63b750ccd2411cff27c3dd6b2387e744af91ef591a0e6d0c9ec072811863dd4bd757316740fda94697ac6b77be6664a4124b28f8c69b17011ae2a44670e6f0ca1bb)
(pk 9 39 0x2ec63b246e933331999c839458e3777dd8fe218d8364bfef5ac6543850997bda3ae185b2396b873b464c37adde6b639d56b77bd6159dc8ed6e957e284ce28b49216c6b30bd62086fbcfe0cac35b815bbcefa5eb239de6f8aaf574ccd51e30c9e50bcd47147f30a04cc65c90f14a20292472551896da92b5f6eac572ea5f7fc875a32af585bc5317bc8f63a1c952dd5e62a349bb4c7f63c9cbaa4d4c47f4f4ef3e1cafd01c4d28af4dacd06f7cfc7f8f95ea4cc062e9bc934392623b245f7d8cedd3f23cc23631f78477ff5230f55f3eddc3f6d1fc5a1ad8a77530de4a6fb3cfaef5cb74149115dde22537db1c5c845df78ae7723cff3ed27d937397637c511e838ba44fa3f9a5105b3f1cfa7ccf75ea6d9236abc7c9f4a311a49de1b205fbc048db6ec1749862302e727f945ff57999d60d9a9b1f86476380e50ad3de79fe4d81426af2ef34cd471efdd5c77992b17dbd7571f1f91c546d2ed7e6a3ff6caf63349c3765bbecf3245d238bedf06cfc6b20864585e93c5d8aef6d0e51c469225cb570b1fe9f9a3f0a8be196be7b9d))))))
(br 105
(br 175
(pk 9 32 0x43751d65c1572877ace25d37f364bcc77591e3d3865b17d94951afa9dd994073d2085f3f7e6d2483996ceceaf58651c3e65592d35e5b7c9625477ae476f92d6c865724905f21dfaa9884efe4c9634bdcc6cd3086a1b326d1bf56cec59f279bccab6223c8373b6b2e6d089cd6c877e229edc06fdaad9cdab6e6d7f9247da9aadcb14cab658a9cb1b91cb3d4649aa107277c13ed16917fd549aeb3573294cb0cdd8324359014b4d14994c378c4b92cb46b0b4459a2c8c8b2e7955715df60a710dfa0fc64da16cbb6ef11830896e4158329aaefa967fb8c7e78345f398f996a1b99cfa6ae2dfce3e5c3648a60c97373a846b4752d5321c0e308e32e9116ba4b8d772298a72cb738aff5c976fe114b5fabb764b8455d4b2cbfcbb4225969c5c1aec7aa573c64f353ae643f592ef283f71fa431a1c7ecb2ddae6dd4c74399355c6a38f3f4b499096f5e7d0e55ac6b90a8ec7a2cd24bd7909cc5f37f5adc4c90fe89facb99355cff0be924fe30b77132560c0d1fa7b2933956baafe5bbb790c7f8fc76ccbca1869e87fc6ca0271cf49a1ca63e7309)
(br 185
(pk 8 32 0xe48206f57278465c82d75d9f3fc92964b3b1c92f8c3feadefb38c2f29b44babab45aedb8fcf90404b736f90492ebb2ca50f92c3936d536359362291582ef161b750d65a877ad7e390aeab45ac9e24363bfb1d66d20cbf4525de39492351c459f81186c71f96537c60c1bee7bbcc2421b655e6f58ae49db9e57e912c8fcb11e86943b4ba08972c8b3b85b3986c2a6def497b9219f9b7418eb7187682bf36a1c29e204644b8fac1ae436913970526b11f8d6410befb6ddc1438d693668e659cc977a1df1808254c4fea4d8b3957886db7399b5761a9329b5d955747)
(br 164
(pk 6 22 0xdb5378fe2d36dadbd686250d3ecef49bdf3719fe6ec700cff4d868b45d378b6129bc5a2ebc80d0f3eec926d6520a12380a58e4e63d)
(br 180
(br 159
(pk 7 21 0xc718e2a2c0686933dbf5a6e5de7c47c5989368e476cd6e864df3c9e1b63bc780a7d36e625df2bb0e27a91b6dc7d4c4a3edd6537a94994cf43d0d67615d71f4c7167d6417762981)
(br 157
(pk 8 24 0x123e471dbaa909bbe0d6af26cddbc8f3e8dc9a7dfb1c670ac194851d735be3ed447150169f23d3ec267a1cf3ba5bb8f591ac2fb6fe9e54f6ae94a3b347dfb37af32159e73d36db806fb0aaf0df829329bb3833e94379ea1c8406bb15b253de3808365ee7c6e4749bec2c05073d8ef293dd59a532cb75624b0c638abc91cef371add9ca932aeae46bd406876509aeb0cde4a7559059f0119)
(pk 9 35 0x1f618cf50b6932d91edfe2162414b047f5b915f5227062abb3990cf6379b3ec3a3cf1e2b6b867ae58e35d76dd56cb67a0dc5a982596cf5babb39b3532f2b23b010eb48060a96787aadbf3ad833a8f55e0a935761cea2cff1644d15b15c66762570d82db83d8b43faf7c1ef520d3227fdf25e6a6b90ffa432f3ae02051ef89be76dd152feb3951c1c5bc6e4c8b398250edd778dea6d75dbcb7c7f9e81529f11d3d0dbe930b1f8386ed70521499325baf50dbe3e871c7b78d8173dd4a684c835e6af669291e3b3ad2f1639fe4fdf378ff03b79bcc5aadd20358a44376fc3072c95896e7a1fe961c3ec8f66c3ed6cbef56d871e479e8d69b2dce63920c15c10b78b7d9a86320d2fe33f71cb937a0edf255db5d2286af3fc32167c6c753729aef175946d360ddd9d75d2629f920d5e0a16df66a6486839fed7657893cedbecd523ed4ea268fac82c26e7b8f479e4ec26ef8ff3eaf3e6578ece10661c0ce3b3d0bbf11efa941e8fe9bfaf27d1e68992a1d5eb71537d3cff578197)))
(br 169
(pk 0 0 0x0)
(br 186
(pk 0 0 0x0)
(br 119
(pk 6 23 0x148cab8fd6fedb8779949aec2a4f0b590be3b1748215e0d7ef175299bf9b8fb3c18f23de23b6baf54afc57498d3ea54324b293cd50c36d752ca411d8cbb4ff)
(pk 9 39 0xdac1b6e42acafd86b63c950286b516b345d1acda794b3508a04c5a6d779ee3975a494070cc23eb920be93c940b6fb6e13df70c6b3b6dc34becd6392d23e6680c8201a51950d59e62b63e9bfa37e9668caa6c3482c7438fdd8ba6d42ab64f96b1e33eee8f32f5c5737cf4977e250237cd6903a4aed43579b47ac598e4d0d913169ed9a2e9a8d7f57a81315d298bea7d6d08bbe9044f9f6fcc73dae84b44f435ba5fcb5925d2f2829715d8b46ead5c2637901cf3af79ebcd719367c317f178e915914aba3743bccf116bb6ebf70623fb49492caf10db7c823b04cba9d967ec157e05a11d02296cdfb1e8b5798ee78165c66cf718f4f9c63d1b1595411c8b26b1f6b25ba586d5d1f5db5c15bf0e7da5018632019a51e2d706c719a95b7ef6e824833de2ca1b6bb7c76491512e17ef5c19e21277a4959a2786b35de1b25a5bad3649424b3e4b1f255caf4d40647be94d759f52eda36a08babf15c7aca434b86d0ebf1e91e4aea358bafaf22d208c8d4a6fa06d60a67fdb5d9a3748b1c050d947d0a1d7e96ff))))))))
(br 119
(pk 0 0 0x0)
(br 110
(br 175
(pk 8 33 0x18a973141ea29dcff4e8f74b256fde2afeadbaf45feba19c4159978d257afdb47fa58c9cb2643084f74457d75835e967ae9af0e96656492151d90cf48ee5456c60c6df10f6e47d26dbbab506d596a1757f239258adba588e7bbe3258a3dcbaca6ae3cb7c3415c16dd7bb52eb7cc3aad3ba4c99015ca1c7bcb8fa59b23152cff0beb8db48fb6edf314d9bb196ae3f295923abc2e19dc6df4b43baae4c63f9a2c45e6b2ff85b0d089be6cb5164742ef12d13d1664d2e9669278a3e6fedc79594743a992e781675d0cf57bd43d43b96dceaf126d2e50eee4905c68d70d57f08af57f2ed4c578f0953d4f239b275e31403dd828c9c6120cfd)
(br 195
(br 167
(pk 8 30 0x4de28fc64195917cdd7a873fc928f165c6fc3a1b17fdf5d09bbf76ac87544b77fc5b3e4149b24a0392a9e3b1f8091e4186e59d76a1bf18f97e6bf8aa6af44b307e417dabff4924ea2edb87729d4d46247f2b924363f2e38e95306e3eb2e31ae28286c833ac3abab4497dbaf5720553dd2ce5ff50eaba5f832517fd7b8aaba5a9ca75dd25fc8327c5924aaead41dbaf3c60a1bbb2b497190fd65e5c694eb5e79092fc71f0647bb4954d12ca7984a27fb5df)
(pk 9 35 0x1bf78ff8ad35e649050eb75c635ca7f8ffbb52cd4b1f3252e7b1d8e25571f5e96594954d9fecd756dc2ed30eebc58243b017703a76497785daf915ae6482af706cb8352e38da8b5c86ce3eec97ad05d744acb628fa1d7eeacd6dc9464e34b8c95141c191b4d8ddb76e85c7de494fc25cb73b7519704da1708b6e2fb3412dd1ba1d8aa60970906c5d241b74ee456380afcff77b5c956c79b1e3f2545759cef2ced5e8766b14977c2be2f86414a6c55342beb23a368d778ec597af655cf832cd5769409ab46ab86f362bbd8ef1052b54c6867074f845bb2e52ab8d80544c563f1dbbc7d8a2c41359370dac1ff835577705edc8a62df8366ffa97ebcc142e1b1f299dc2f5c375ff166d1a1b1f6b915b73bb3560ace62f59636e2c7cee0abd354bd7859a45f4bb324b1a1b1f3daf46bbe45226ee4beabff2752c86c7d5d5e9161cdb98b2e94135be1721a46bba44f15edad175788ec95b7e302ddbab3cbb5055695f7fceeaf30b329b21a59a1b5ee87298fafdd424bf7fcf))
(br 185
(pk 8 31 0x36f3c0dea2a4755cff05316ec450d38ae4c6c73fd576a656bb1d2e715d98d7a41829feaf0d3954b590fcf9c67b3ebd4db8cc272af11f945f2a6dace1b064ee591d6085572eac5653bb6e5dae127ac91d72c755da8b3cb157ab04833cb52f5c4e55e2306dbb82bb27ebae4da5765aae0aaf3fc7efccaff88b8accb6e6b261832e127ac868bb6e5b2cd249709f862abd0e6e715ea78ae42ff9feb204f98d9afaece27f8fc2ef9536c3651964df8b8c7f9afd7d5c7fdc87eaf470ddc647194a2c8590696873ba4d8a020aa609)
(br 190
(pk 8 33 0x2478d576b8f999c6ebb768fc3420e158dd643a613daeef5991649a0891e83eb63caaae83b7f63c59bdd8b4b6ed749be64b75e2ca468950d5a2c5e331afc62d5cb3d452b23fa6d765b23eef6e93768a514be8b7706f48491678cd0750683faad054274bb51ea6bbd997531b5de4cce3b2b8ca21b698fa45658a4adf22868c9c676d5ee4bf1152824e219024f69809d89e365c1bc5b716014aff)
(pk 9 29 0x4a26be9f52c5b5c2b3ca5a9b613464a23d8d74d1c8a6ca9e90702bf7899bbe7d354398ce284d264f09756e80b5cd36f8094576aebc9c50e95b7129e915f35fb8f38ca271ef9d88e4aff1640b36f12bc3e71d8f96530aea5af470c82f6e1f6a1f5667d248a5b4c04965d7b9c61b579d9d480eb2bf0678cf428f552fa8a1ebfed11d41b63f19cf306f4d29b59adf3c79c62ce30dc366343bc7b5e784f167fb4c7b4b509b9ff54c3d0bbdc41d29f3edf82c0bc64a323e99564f53cad9f5c604e32ca88e3f2960ccf78b7cec83a5cf789b62cd6f4d8e51064f82f7c838654c152b6636b8ec04193d27944db1f090f4f6f3950eea4505bfd7e752c87c552ec7889c6eaaf2bc248e454d9aeb25e8242edf257dbf1abfc7d76dd1bf2e59752652617791f17720bd4a6ad3fadd5a28736b34f6d76548907ea1ebfc0dbfcd4147dbb3ca26b89afa2e5c4d85d49d67ac59a4defaba945fd20a870b8c9e3dba2f49ad6d56df33c7b8315d367f8b63944ef6fdc8e2190b3eb215a2e9530126e877ac7f36dba7b657cc36516b64536bc48e760504ab5766d6e82a2cd47b19056e4df3b43b2be7c68f)))))
(pk 8 40 0xec5396863d0b9246fb343f63971b8f448cba5572d7c964af04962abd2492c956fae47215737fc2e49b7d60cef82744a21a03117f5e62fd60cef7cdff15ee53175ab346d962adcb0c7877727b2299aaf35f8dd647715da686b4485e57215c539f5f167fe0ea1964e2b5b5f5a27fcfcf46d49d7a4534b87168d3f44b8f64d329d1651c6d0238223df9be7e26a4c3a4348f71deba1ede9be92db9cf2d0cb2877f8fb2e3fc55990d575e42e258cee637216291c7a59af0065d0d3a377d0de3383574f1ae1da4cdaba7ae5f434e36d127c91ce36fbcbe6455e91ced0e53579cc2435d7e37398ff2fce7c3e32bb)))))))
(br 178
(br 155
(br 126
(pk 9 33 0x3e4a347a0fc6a794d35b1de4cc66e2404946eb91ba6f1b2e5374d4e1297b186b0be3782314b4ba1acdd2fdb886945d23538f8ede4223d8719a5df8780d6f5f944fc8ccc83cb538ee9044cc5ee6731ae5c1426db874e46233ca1d88e1cd3d2bd015757e4a23978ce78cb4cdb742fdb91936872c3f1791243e5112973cbf5b2cc92d996f05e3b9a5fa0e922f72a1f14cb0994bc94456d0712f329eded3319c8a6d6767a330be0e9eb7b8c72b387b9a17c0a134e91c687ea7b9ea0e509afc061a94b0d5c83dba3b27cca96ae16b3d0f65c1c9fc180835ede5c9bed25a0c9929e094b1907470f48f292e9dc90e6ae20f4a6d246665a6f70f54f8a3eb9aa4899b825d6dd233990a1dbfb356b9e4ac72f6fd49372dc92492e9d57244f8d95667a55ee6a86a18758a1159c76149e7319bb5d41ebf4b9cc87369d2f96b5fbb652b3bdb1ee1aed38ddb0ba394974dd552f0f676b3afce7be0bae99eb39db1682ae5573475ffe50ff4c2595ed0d9bc1619060fa72fc1ecd49375b75f9f076ae12b364383a44e22eb921a3b55e58b)
(br 102
(br 156
(pk 8 28 0x4d8a94f62ca0ae9809951cb917245189e62ddb6305c921d36353b6449cf4872345b7579f9070d69b143f86ed0badc0b76c34799dc921b6fc4cd9d0afb78de5ed21b6e85b9d0eea5f4b0d111eb496d6fcae4a720d98df3c9d739a6d76e1f1b67f0ca792f65694ee70bd1ced467e57c73a742e467f5e1f8ab92d6fdb29c662c5e2eabdbae72317c294a44152c1ef21a9b0117d3f1c467b0e1588bfbe1da5e163599ade1ca986b9b9eca0bcb1f3c472066da6ed011efc5f890b60f4386870879bca269c22a2dc7fbf92ca9e267da1476c2b0afb63c7c9bdb60aa7d795e44c2f258e23a311ced82b7f0f3189534e10e10af5b1e2d44795a6c7b1197a944993b714862d2c7d72876394df46f2be479dc9297385a73dc388e7b53a5163b5b1f3b)
(pk 9 34 0x7f0a985c93b6e34db755a87794f0adcf8a3e1b5e87ced6b298fc7d9e433b1a0ddb91c2e06e78493dcf2c5e53dc8b11aa74b238fb75b717b286d98f64b799ec5638098ddadbbdb089982d4e475ca79982a76533dbed4ba41fb787e2ad6dda96e70ffdb1ee02c79b0eebc9e8c0058626b73d13cba2ddec3443af7c2e4f46cd17d0f6b042f6227397c761576a58353cfd723db33feb917c833891ac59189fbf8e1578f59214e79cf8a146735b01ab842379c7cf2f85f0d6dc8e3d2e8112f9db1497a433cbe7fd0611725bca63e23c36ddecfabac33f109107be27b36ff91bf9c1517278b1e3b4f1f0d12fbcb92720dc70d67a30e48d7ae73797aae11d3720c5bd0c2c7b8a5204cf0b85f1615c4160be2c059ac53a511bda85f76c7c4f6f3180a7412fa3f993e8d94eeb92db932792f0f437d5b9e3b0f54467629d059ae991ca4df0c8612b9024085e097ffc85e5358a747c767be4aae34154fdf6398e2e4f467dc50f))
(br 94
(pk 8 23 0x6e4b1787a56fe431103efd671d8f94c0f5fd51c8ed66a76dd671f5f98c24140eb582c635e5bebd69afc72b44221e84aa82fd18c2f9ed42dd299d79799b66635e57efadd2de264bea330a04b5578d5db2fce4673a579b60f78d51d9577c4af72e3557f390cd4dfe70d25fe92fd5edaaeb5908f5ba4a620b6bf282a1e9aaf4b710fab4ce7e4af972ab82f2f6bfcab93ea56dcaa143b59dbaebce1d8dc5)
(br 86
(br 111
(pk 8 22 0x6cfd7b0f6638fea7e381a22b089b8ccd666a3569d5bcad2dccc3cc2b55ccd638dfe85ad7bf8f6ed81e07b1cfdff1ade6ce06e46847357d5dcd11d8276d7ee0bc851f69ca7f10d3c9e8beb585c6f35b377886b4c2e9246c72ce7d89cf2d683b1d0c5f427d3eae4baf3570544f37fa7ffc93e0e5d6c70569cedb9d5af689025670225fea666a135a6461a9e73639857af2c5fa79350a7223b1de435cee338e7918577c1a1e82bc5a7230e52a39bdb8c16ed9e124be31420b1ee1aeb20e37df639d81509844621bdaa130f0c7e91a997f6273151898c6b574baca6ad2d90ac14946fed1cbe8379c7346df63cb)
(pk 8 27 0x1bd8e9e096fcb84d53fd0f91de58ecda844a635dd3effc39ad14fe22ff50133c28df7e0f7e2cc584bbb6de3966562110da5b6e091edf4594c97eae78392e8c2f3790b8d9ab1488cc5b9cdc6f0bda8dff5ba161e0b1703916e8509b8dbed5e5ba3591844c487d41efa088569e28239e3b27e3aaea70c79c05a85d8c66ad37b15d5288e668bdad933889b7f1826780883a1b586f624f32a62f88974c3b299639b2e1dcb18cf63115054b1cd496381f571a07b1437bccf6998c14e4395d62e89e4f66b12515b75a6b58be6e17233d))
(br 156
(pk 7 26 0xf2cd1eead3d8be18ddb3510cf647419db2db23763e689e6963ca3a9cf65d3cef86b5397c35b125783757d386c4c2e159fc627da6ed95eaba6f4b6df17c759957b070d13e8d8d4bd0de45a72b70ecd286f2338d409a494cd8e86f445adf66858bf3c045883c7f5b8670f344db666a30e549dbdb05)
(br 70
(pk 8 30 0x4e81f851d83cdc2b48d728c5baad37842a72e81e2a57bb6e76e8ef14cd06284ba0f31f6c837abbe8de15b16e8d0ed9a2ecf03fa6c41594a7146b10ace62fa1745edd7d9fe41dd259e7ad61b87ef837a71d91d3dbadf7d426962c0a96a788ea733678b0ba314ce0b4ff217855e43d998a3ee2b9c9462ffd89a9985b6c250f7fdda03c8609834fc76413492bf482e2d8566d98cb58d634416ceb4f5697c720553a1e5ec6e0d5fdbf8be17248fa59bc76aa79dd4da19ec894440905c5835fe791e5123a187aa95f6fe111be590d207d38724b8a0552a53dea5a199e536e23d51be9ab9650db22b8a2f31218e53c8e3f0d0d6799716931994ec3445e96172a87349bfe8bd6f63a6c5b1b92ffc37e9a779293b4b37f394e2ccdad7b)
(pk 8 24 0x4486e145f6fad6048f85df83fa4058ae31fcf729150ff943dc5f57329694a5290ec2eb58f8542b3557630af3725b7fbf653dd9957df8883e91ee84d4e7897d6b25a329ee40f0ade9e4f5120de7a2d0b3dd5e3447be1bdcf340f5ca52e43dcbd7bb2ace9d08869bc5f6305b35571f4b256529112bcd6a8bf5a17c7c22ad250af16c439a79b6473d9f15a815423fb345b5e531cfa9b605e49894b8dc18fb4c2abf179e4440f964ab594ec684c8462ad638ecffcf4dbd8e5db)))))))
(br 145
(br 159
(br 126
(pk 8 34 0x4adb9ca0e613123f71ad66ddb4aeb348d559c01f05f1fd403ff954c5260b82fc635bca0ce2219f8713697c4172f703021ba2263aebaa1430cdef8951408999fa724a7401d56f2f31a75534720beb5f7c33bea984ef9e77852245d6f8c45d70e30c9835bc9db4f0f2be44829ec8baaeba8c4e28749984eb5bba225be677b8de34f417d4e974e9127b6f1d3caae500c929d3956f9c47c5a0f055514e5acc3458e66f07a3)
(pk 9 28 0x2eb3c8895f4ea9c114a455e61e1b626ec989400e7919dceea3dabcdb2be1a2faf36625b381fded575b8b31dcc18e221eb7789b65373a5d675eeea2f9d60f61effaddbc5be50c77b37b2b9dba66ab9157ab7399b6ff988d60a0d61566310d2f7ed013182b8eab94e976d8db30858b4a61a1507588f22e1b881ae26f3d199c494c6734b9e678be0b5a3312f3d0757bca9affb28622a1af6537382984db39915d4e4b16fa30734b82a4fc47a2a395ad5a3f8cc4aed392cd5e152f391199e8e4fe0af7c03750d9ccc283bdb0b9edbe863d1c845fff122cf0553c684af63e617680870bdb1cc29d91f9b6b1c71540e9d3a79070d520e96ae0fd3e50be8c9d57f3c395eb447f5e82c3c7a0b710f2a1eeaaf43790b6f26de23ac4d48ad143759725ce431e7013769c8d3a07d5c4dcbe51d))
(br 156
(pk 9 36 0x6ade8644acead1cbdb44cda9348abd7b4e15062dedd7b75792485d3a020a6323b7d0e07b5b98c574e3e768563b8c1747bbd20e7e066a36eb702ee0dd97de30caf5ed741763067c66aaf1e7be24cd6ecf166634c786d367f26fdb2f43330618505d7a16a1c5f7b3589839bb3d8f6bd7885d263721d5f0b0310eef7c39438ac87dd75023c1706df6568af4afbcb748793750bdb88f6b7b8ed034dabc17ecf249b6b14e93d13150927ba777bcabc2e9d6faa2bde5bf4c03107a7941c8c562765130dbbc2293757d0b83dbdc6f24198dc94e8243405098291dbe91713c8035bcf6f9895887093cfc5f43bb4e3ea57bb2cd3ad68f8362d667045a49669b6764082e9d795e8c5f406491a3c463e5f4e21a2a4387c0cdb58b353a7f36eaf6f4a3c8d522edf11f71998686cd3176f7b60adf01238e83303bb579ec621d0544dbe0ef185412ea174398c04ec19807db34476af49bcac5bd184d11d31d3bbcda44a1c1d46037186c2e1b276fa0faddbbbe31857c863a6704dee486ab5c74d03ac6f2ad05af29a2de253d54998ea71d8125e7)
(br 169
(pk 4 8 0x5d85de47b54f64a730d)
(br 123
(pk 6 34 0x259543bc536bb57a448f1f8bedb9ec8fb2898c76b75556e9f599adb1df1e01c888b77de5d9ec846b55b7559e69b6dcfe33ad9eb10ba1a04ef1fe1b8324a74667d9ae7378e6371fc36aeed)
(pk 9 45 0x3930d5ba728a4c2d3776cd41d01c955a2af70614e14e15b72e8fd5d867a9b706b1bb30f79be4d79217a2bdc29d985985c1135e5c1abb767cf6157d226ab1c3a714ea9a3b5e9c68717636ad7fc620a6aaf49bc8561d653dd912af0acf4dadf39236e29e19749a326ef3d4d89a7cbf98c89bb5ee43ae90e26009abc44f93916bbb4318cc47dc1b45c18cfe88944d6b04855c1a6cd55e313ec9bcbd86f7b554d19aec5836bb38fea1108e41e0f531f561cf6bd04a9a3b0bea331d03da70b7ff75da01e38e4c66ae33c3e0e42fb516bed38d6af66d6c667e331acc55a419564cbb5102c83058b555132486c893d94d3929baac59ab5add38c46efa933c4f7886353e35be8755e93a73b4d8ef3ded06af7c9c75ea75e42ade279df0d7b86de8d51d854843aa6844e2bd791f0207679bc687b571d41239e318831988dcd3ccc6830e6b53455e5df06abf18227d3ab1279df767a17557aed378b87a1ec62ad5ed3babe906914dabc2af2177786b7e9814e727a31867b6e98c3a551b5753ad341c2eec84870eaf3ec9af42aabe501e6e9ee34631e9f9c0f73)))))
(br 115
(br 126
(br 159
(pk 8 21 0x2bee3489ec361f0db8c734383dacb5b24b5f54ddad0e935e6c7255c639488b8b5f1a3288b448d5f7547867c6923cb69d4e4e6175ee4786c860757047dac373c7cde41b1ce317249f806c52be46041cb28d6ab66693707c61739a5cf60311810d8fce9e4ad034bbabbc834da64ef0d80b74c96f906a5234e5ad3c7c5acdf075e639377a9d52a6ea8932b186089d732a5857a0e6182d69ba2e56ba9f96b933a99e53d)
(br 117
(pk 7 23 0x307a92474501c2cb58d8fc8649374e82dc503270f24f66dd8bde76d34e10d9b8a7357106db8b93a49189472e439b2ae94a73e12b8a80e53810d94e3ccb729cfe47b8d57004a74c9823f87ff6c2eef0e5241b84c6ab706ed6797953c93283083ad355751c3977b306db7ab98a6ae380f0cea7e7a1ac3b6e1771bfe41a4d7ee4bb548fa1)
(pk 9 37 0x1570f69c3e93d7be9d3ac7231b98d26167b5e85cb59892dc2d3a438a1ef194e8749d59b6262bbc6ea4867bda11abe3fbe21197f20f0bf9de030f532324355c86d10f5c7e4c5316ae891d4f529b1f36220883e634ebd251347a4aa6ebf9cc46043b69c0fdd119e132232e4704190fbe0e9d00a155d480658c3cd066c115fdfa75757a1725275125390a325cf843efa79e17fc88507e30f6abe2b7d01ce69e1966a39de1cd5dc69e6bd4479b6d01757c5f1de93d4e4c636cbad655cb4b76fe6a311b5578729d6b35957449d78c3596b3e0f9e0ca9473acb59ba0fecd4eb30b05a72101489f2ae89752349a94db148e364bbcb8c463ac3e3769cc2c468e478ba3e270734c22569ca50cf5e8e67c9e9730a93d85c7d3636494e96b018063f4ede299e42941b1ba5cdabf39912171f4da191bc8c8dda729c726df79e61af42e7a4892e8c7abd379285d3686993f)))
(br 94
(pk 8 24 0x4b9bf0d5e2465d7e4ab594c7e1947118d897ea19cb4b919c75e476ff91987d791b92f1015ac8f1fc12df6692e18d8da79963763a55fcf0246f98cb47e020f1742d319766afe9ca7e712e3fceafcc6314b53ac4543f0114c027266ad3245a5e65f19982539b94e867b9f52ed73c8cdb58ae4f42317070c3ab9d42aab82aeb4e3d73b53ca9c7c2b0539fe45dce30a1abcc6668267917964b4b9458e3ea736cd5758031f973dc936d0c85377b9e273a79df668f31325c6cba4b8a889f93d55c28fa53359ef457291431f8fa11df3dbe02b5a755a7358bb47b398a91c029f2e4e91cb2bc066b4e55c561d72968c531e2f85616d7b6eb9056ec31e618091931e629e0a7a1c8165de86296ad96c499fd96fc4aef2e8c7110fc5)
(br 70
(pk 9 31 0xf1bc5c72973d07351c86c140c9f8a16158dde2057c617308658a3e0f1c9321bfa1f4569142b5e68db2e5110e7ef83f3f1d3a497698a04868c31bbcdc2b0b8fd5c159ec9e44d25ba4cb7ca4ef9e46358655e85026879a6fa7848cc922c538a99c7d1b0a87808ef42166f26432c5bcc18efab65c5eb34d485ec2b0b230a9f1488f3a5d38154933790782579912174b4d8fad6ed0b1fdc64618810ad576d8cda72d7de8e7fc5824bf923c6e01f1b342fa15685679258e9d054122e79718b0dc65ce0ba58447d7a86c74ea5334f3c68ef653a3053f18e390abc85c8ee4e2a5c9404c54635a5e51e83e3653da76a3a6c97e3012bee766908cd8e2a49beb6c88d9aa492c517d7a934272d9c6ff9b86d65474a52c67d77a5af404cc86942c7eae7392fc9bccd9a629acf43e962669c8c667a538a3315055bc3c2d1f696d92bfc9bcccc69331b1)
(pk 7 25 0xb1af5f98c7e15931fff2542e9e84ca5a3f36c8eb373ff2d9b62f95721732765c1153b145a79ef0ab1c3f573c94a30a8f6587847e34b3fee08552c1f4ef67fd2dbc3eab87f4e150a14ecd0bffd2c2b36cf66d90ce9779a54c2642b92ea6a7b62b2963caf8b4f362634b9bca662ed998d639))))
(br 165
(br 105
(pk 9 30 0xea6b0e914623907429a8031d15029b95f58a448c7a0122bdfe4d7bd91b32b1838d757c74090f01b970b6b91ef8ce0b11fded36ae43b0b86473e85f79ae7e36eb062d07849e81ea60b960775c4bdb9eaf7318fc6e42fa3b3df50072c5497760b0897a41fd3eefaec5add106c3c38fdef0754cdf470d7d45d1c8f48caf9b67d2054c839ea1e82ae49e12e26d5790df86dc6dae110a94d7e9e13ba1685e5059070892e2a0a8b3e1f86e76eb2ab0457d075833c3bb062685f5077d4bf4f769f8fa32f526ef7338fcafac18dd7e632316ed41d715c92462840ac88719e2be423598c9e3a6ab04976d9f20c9e16c545bf6818726e1ad142dc3c5abf3dfa4b884fe525c1ea600c58867bd65b79aeeaca419091c36934ba5c38226f8d8f41eb9395706d7378770d7e6ba325daed50e6390bbc7e46418f6713b0cd428fb04ed2d293d1c61c1ea69d75e79bfa64589b83c7d66cf76f543afc99060f5d7369199b2f99071a6783cb70522a75be6ab926562876ba39d50701b1d3adb9252c76113786c546dfae51a91cda87bb0119)
(br 85
(pk 8 24 0x2ce3d739d92489078f5d47224bd823626ec398e3a0b36477a48edbfa1c3a8380b76ec2fe9c311d7f1bcfc166e8ee5c18b56f7798c6a7237eb9ce8c6b761c8483ad5fcf0e6e874f4436711879f1bc4957d21d2248e87738298c7e32521943ba8dc723149825c1b6897168e619c4da1975238d9778d687078242dba6f4998d4c1358a7fe9c90be73b78de1ee218efebdd5a7b3ac38ef11569c8df5fceb765d8b0d48cc5762f85909f00d79ae163e3a236d0165d4fd39c26fcd6dde66831ed37e77062d0791afca75ca4655e639f293d3d824e739df)
(br 98
(pk 8 35 0x5594739f650ad35cceb39257a0a192f83dda15e2a5b7245a05713698c328452cbe75bf7dc559c1e7d3dba8ac6bbe9e0c791c628edc5be371fd673d8c9b69578c42be5f20c62472336c7cdabf29b283d670a932af0e84817dbed47f48e3d5c91b8f83c991698ae78721ece6d1890ea7ae73c9922867557c8e9d6f9060cb28afb7bab7da8fa708921e0a8494d6716a1c78a18fa7a5b6ebf37833f51d5820adc47e1a20a3f9d5329c22d07ace87037255f2e29875db2ce00dd94b4e1111fb4cf62d1b2afe6ab0646968a4b76e64431184caf98bc131904d2bd53dbe43bf1f07906024736932870c5ea37e991b7d3d2c14be872be1b1d8f91cdbae2483c646293bb)
(br 90
(pk 8 25 0x6fcf490cdc8707a4048e4ca78fa5d1abc2ccd231f17dde89b7714421c492d412ef57a5ba43a532f5a1ba4f6e07696dd7a3157bfe7a38cb1494a3175a85df92d885ce631f5bb6e472652ddeaf24c5b75b611b4c05baf443a842b4b1f1e9b69ec516f2ff46a38b5c7a4720d2e96388ed6808f8257a3153015a75c23a424c6af1f4f5ff0421cb87526df57b5d7fcf0e6390d099215a78feb3875ff7245a4757a1c64335aafc363f4ba560c8e3d228098dae1d9891a1c99bb)
(br 102
(pk 8 25 0xe24bbad2b5bbcf639cf74e386b8fba63cf1ab9c247547ae3171cfe6b8643c3ee3d20931afdae3f95bba830994be38b17ba33d2918a7d6b9a831db287141f682a1de2b2944af9e919071ecb07ef1257dca92fce4b629091e51233185f064b9f1ab2858ec172e181516461b1ea592fcf7a4325e2a7f51ec7c1ea4760a8f8bd76f1d5a8f126f169637eb8f91c78f1da7522bdcd5320236e3dd0e44819bceb95bfa5984871bc50ded55f315be01b7a5bd82b265ae96472be337683b78f5c12ddbadf1f63ac1857eeda8d6633ab691c8c6f1bdef5c990fffee0e6856cca58caa0eb06db932bdc7f6f9b549afd15fad099bbb5af41252328745)
(pk 9 28 0x65ff8f91b6e1ee916abf8baa6a447ac537fd02dffd14e243456ed74b66359dd57e6b9d42db4de248fcd6cabf5a265ead4ea3397ec6974892af87086c9e54eb2d1021b264358f483228b59a57cd4326f0d8708eb31edc7cdbafdd48e4c87086cc7bb762ce493786c5b772e0b643ddd901914da3b224af9ed9a1a3762d4feac770446322298b4d4ffa533af38261c7ff5cbba437e710fd714a48a418457a7123fbe3d8a898eb21b38d5d4590ebbdd5aca66d929a112d4bbb6237d4f37b74b70b610d2461b266ecc65284cd7bbea5db890d11d6bd710de53aeef4e868bff675f86f5dd892ddff5238d459ec36e08222a1ecb291bb1c8c18f5e865b4eabf0b689a5b3d854de338dff4bf264f97e043fba58849b75341205696a3785eb9edba4cadd0e1e0d7bf654baedb7ea3661d8e090b2dcde535ea9ad))))))
(br 151
(pk 0 0 0x0)
(br 185
(pk 6 27 0x1b3da0ef24676058647cecdfc6433f1b807de4aac58e5d92c6d5c84e6d7012283b36cd31dae3e02735f9086bbd571504897ea95becc8ee7)
(br 164
(pk 5 17 0x10874f5e52e191c059be8f9afa6ef0b869cc941d16e7)
(br 126
(pk 7 26 0x1dbc8280d36cd0fc7c160b35b78280e79bfefb5c3b6a6d6eb293d996b9e8f2d52c643f0bbd5c9c70e378b472961ff56e9b50ed765329e86c06b96ff787e3dbf27b1bb41a37f5265e57287639a836323e768fa36e9b447949736df24cb92c7a042fbaa5290ca3b3)
(br 105
(pk 9 39 0x5b83a631d388dfa7302fe41c44575bfa8f671756a37de8ed91df2353365d4cda0d15b06d5b134eb291ec685bb58e2391ac1f609c6718d0908adfba1d89a32bf9ed7650340c76e323c1bf126d84193e4fdd6527eb9ce592d32089f42c757231f53a975baf208849b4329365420f71347b4573c1984c991b82c32dd6570684090b910767fe2b586f4b41d996b8ea5b169cc7fe2fe12e91713f7c4876713044252035ac7f9e1b04bd92e7d7f0c96ed6d8193f873b5243bc7011c476b5cec7c7f7b600cef282cb914979103ce76b25c09259a373b5c6026d29aadac1228fafde4333c3e8486128c1bb1077498d8e3ac7d260f43b75629697df0364b7c6dd5fb5d72463e933af926483b5c12a572bf01788dc693fbcfc19871826db29e8789d9cc8f4dac57e6f22b2abcd49577b6e0d3d0163b35c6156ded489b7b1fc1e6d97224323dcd16ef897905439890b6739e427ecc80c967dbe2a25dc41d6630f73feb88dc22bf1c65c3d5a6d36c841a41cc23d9e0099b6155e3db3d1b81e1e671970f7c914145aad6fb28461c875adcc9f0d26943599bc6f23ac366141c057e87255ace6866dac4a6d72336b7594a4edbe3d47)
(pk 5 22 0x1073b1d59c3652535126501d22450123a4dc6cd0c8b486123d578dc853cd787))))))))))
(br 186
(br 156
(br 169
(pk 8 29 0x3b8fa261747f0e77050baa63107d56ba30495bba1601509a9bb8be171fd20ca061cee8dbe3b1f0485d5b00a8d5eeff4b1d300cabca76a3cecbbc7e3b1f6db34b1155dd48fde6d69d0b9b63b21cef951366fdcfb8f80bbe317f46860d10f77056741aa387ea48b6d48ed9a668b6bb310c5301463789aada6d71f04b7ce4863f5acb5877b58176a6c7c76cd36df72184b5c2cdcb5d20fcdec42e2b293356a1ceeef29bcb4c7d3aab6dd7d7dca4ddc477330df7594bcdf2fc7df74d8be1761d1377ac4826571997dac2e1be2b3446c5031c82f56d36b827e6653b99bd8db5552cd5587fef80d9b142e33fba52ac2f97bbed5a9172adf5c56891266253e6f9f9dd7284c365214ab14cee3f58d54665750b426775fae4148c57d359)
(br 173
(pk 8 20 0x926efb9ed2d86f0381f130f325865ceab0a05311c79adb6b5ace234336eade40dda36cfbe87d9883b5957ba0f98998e4a6faeaf6558a87eab1a1accdfe01bc865266614abb395612e2738d6adf7431b75d4d57a4c1e17eeab4fbb31c8079423e77f9ae130e2be150cc8db756fbad6512ac60bd82bf50f0d1c4d9cab0929d20b60e46e511f1d111fb933828a2397b103bb428fa17f08befbe33865adceda059d08d9b28c949980b836f819ce2e231c978f74d77)
(br 179
(pk 5 14 0x4bed0e10c8798beab1f8b25717a3668f9ce342b)
(pk 9 38 0x19da21b7b2acb1507523aced85c571bae265317dafbe9d91fa91950bd29115b5fb2abd0c06f59db0e117c99c53f990ceefb2c6d9facd500b88dd606cb5625b6cf9236b0994341eabe547ca7ce550fac80c2e5352e7b1461afaffb47c22cad8f1ac467e86dd77d558928ae177f83736cd2c481ddd3ab5b3469071f158017ac7c3eff1ad1d521b7be9f690f9540b34db34aa77bbce8567db16e8685dc8963e8746e766a6c2b252f113f71f752b973828ae15ead1ac74c9273a263ee89f89647deb77248708be41324fcc913bb512d85d223e764a2f5b287095f188d62fa3558e6070f2b28c72cd44cfe7cce76a5e55af1dd9444d58bc2fcd717f7e245916c466092289fddf1f0e051c9d917c6fcd41d8e592076d7f889833e2ef63b6cff66bf1216c92a47d673f1dc178fc608fedb89cd866c4d128385b17d67368652c77597ac609f7c538bbc7c92347159cfba26461755872076d8ecbfd3684c6b2130f21cec9f92da09fb638bbd882f82c4d7aae9fe16bf5e64a6d3b6b383ce21a41cfdf36b6f6cdec524bd69b12bdf3a2a557dcaab23107f0e2d21eace42d1f3f839fb9d619a1ce4bc7f99b88e349f7777b))))
(br 164
(br 120
(pk 9 30 0x5fa4d540074d94b79b65af8bd8e4183c31b17a2db8b2ea499d8bc47ca1faa1f0f2ab698adb6a3f66a82428ea8434ea623397eca277ddde3b0492aa9b46d1d9ac9b5f12eb967a41e1bece4362975e38f2be6f660d4f078247d224afbac5c92273a58c3334921f5fb15db2eb3894895f420f175bac928949999b4c5d76a75330177a5a7a44bc4276c83db82b88624337a4c4e1717b15363e846f6d877bad6203ce70437f985e0dc3dbd948f57ac4b283375f882bc725b303fbc3705fd04c7f030b2d45efb86733dd07c762f7a2f9b2bb509cf6238b32cfbac6490ee8286d47017a356b5f4fafb9089dce738d4b6b83489c51998a2f7cdfb2251ab2267d72115127cea69d8b2ad1799b8899c5d6bb14e2db8ecedb347c073c59738c7af671f564cd2c766a6d7cc3e1c473e67104b6dce55238db055064787916986f6daac3011f4edf737b9c7da61be4909cd82b4a798abf37a97d20c69c8a6a9bda66a4940e239f08352dedd052f61cecca36fb8d508d597a87f6e778ec14cd0edd1f36a58d0681bb)
(br 173
(pk 5 19 0x1dabf7943aec7f05638ae42d752018be7884f85d2da6c53b6e7)
(br 145
(pk 8 25 0x1dac928ae42a3e86b38446e9b1820b64f26eabea45ce6f6566f6936fbb9cde3e2a84722c86bb2d7cea2533871cace9b65ad04a140b547d9567590d4d8c11ba382cb185216d88466952d95d44b0df737b6e9d0def12d66c406756785931273d67658986b5f375c4dea69d97ddceee21e792b2bbdce0406c264abd76402e2870f39ce081efa352203668c13b29d73c3816cf01b7f182aec3be55721afb83dce6f151c9b67f10815ddd4db4e85567369db58bfe3f8b)
(pk 9 27 0x3bc893ecf56938dc8789a1a444a9ea46e15a6d0f353a848e0f028668f8576b6c36398d31ecab10479d7650983d36f98e13795b3c77acb1c774db31adf7d78655bc2d48dd76651f18858dcc66f5dabdfe18c356a10bb7cc9d8a7721cb130230eff85b831dd8cc5a4dff6a994063907a269e7f63fd9e838c1b5dada1369d91fdf3430d9f462de1f4abb078e4063ac681eaa92e759c550d2acdce9447c863cd673242a304e26dac65b4c3edc92a2b86da6847f19bf4288f6688a188545767dc70ba74167737cf2fcbb0a3fbff2cfa96721fca23bfd21aa69be8cf35ceaa870f36eb1c1e3918aecf8170d0ad8ed35da07448e52442c74383c0f046925b36f1fd8a1cdd87eabb2578c4dfd983dd40b55ba4a304727651cf266213bb47cbf702ccb4f76a6ddf3abb36d55f907156640f517d024691cabce3e25369986ee409d36e81))))
(br 180
(br 155
(pk 9 27 0x11a592bd834c96f3fc1b32fe7c481ff893c6a8cceb13c7b7585ca2fc4c4c66aaaf35050b65f2463fc474915621605fdb64e8ab7b36d4f8cd99a2fd9c02a33dd28262fa112aae1c7f86a267f156385637037a4ff77b89bb0ead4d859b6b1470ae9b1fde2f6db2fe1713cc667cd77b749215dec7b3b6dc86ec1590eec7c655367b739258e3b21df0bb352f0f1c95697b58246470d3c48f13293b32a116ec6b0557be6b38bfbf8891d85bebc8563e7d92b4576be15b831d8ff04cf8f1f2ee6eac32a863a2f2a45cab5dce9769b4eaadce47be6f9eed62283e1c77d29218aac94847f6509071ef0da746da5493e278bfc8d56ca4a3fa1c549cbb0a82abdeb308b65b65587350d6525739762b211d810ae1b0ada1bcbd6df7b69d37049e21b4e8e8cd956c2251506e1a8942333b7586dbe15a92677b79a0d13cc8a091fc84577b1dcf)
(br 161
(br 218
(pk 8 22 0x4a9e536f8640f277d23cab6d95c8e7b58819fe17bb63ff2a59bc8dd4912388ec90b689babe9ed26b11d60f01d50dcff237ac550a0383b8330811567d8e912781b7c8e550a21cd3fc4642bd15cff02379792671fad427b3864da7b1d6116a2acafd4bf6fdc857fa230a21165358922cd0ad0747791b93ea98693d112d5bfec038d5db790b178edd56fe3f884117fc38ffd2ef20dbf9fe3ac72fa66dd0b0b61471358a95d0ae663f9ff0b93a5014f06885d20a76c326f45)
(br 177
(pk 6 25 0x1e355026f1aa424a9e3db1e9ebcc94069d6685dae2bc4dbe018cbeb5f3ef780756dd128d1f)
(br 230
(pk 8 23 0xdea93d3a8e4f7d0b39e66d8ae15aba5317129794b834e8dcdb1fdde5b2b12891e6d724f66b327819fe0ba293c06de751a524743291b7de16c841a9d7b7d351ed1c6f3682632a869ffae4c917c384cc720a3ac6e7159eb413381b6eac6d83c5c36e9151543cfe079aabde484a69d1b99bbcff550d870234a75072885c147f02f7a29382e0aae98549c4577886998bd3abb4336c072c0aaa1add56578f39e68268736c5729b13c6ba3f8a80ca65697a3)
(pk 8 29 0x6f4f36eee6dbe870bbea1aac9319dd81ebb2f056eda7899e039c46b2a1e60afe3dad84f3636fe6df7794cae3f12ef29bd6ab43939b7c5fc6dae45b26c6ac41fdfeef3e9e37bfd628725aa1f910565997e8d487aa322b5bf1c422e752b5a8322c6a5f0ba5b5f404ce56195a831db0793c56909bef2752631fd62839ff724f55ab1db032bc273eafe388b6b6765799e3dd5ff48a0e152b806779397857054fa0e4ce17c3ae42b78a18653634af7509c3d49df0c2ce0e786a0e9b37a284e42aaa626c9c654ff5c85ca696517faa617d4355efbd85eaadd6ef7d2984ff338b7de48a1a14576fcae8dab1a6a9622a2b84e3e2ba5558689101c3fd229f428572f4707dec2ef10f9fe9e4a8a8bc6eb159678a128e69be2f055529a3))))
(br 163
(br 145
(pk 7 23 0xf73601d5a0e0f378187fbd5caadd55a6a37d9cef8607ffeec758f6125d9f3881eb05ff1f754a15212eccd1401fde8ae3f4ab7792be92794ad76ce29e0185792ede47d3d15d4bb6a1587)
(br 120
(pk 8 30 0x65551c7c40f170d0c833ae6f2cf4b9dde537217350ace54ca56dbb550c3447b7807e2018ca17f309f12377ac679dd999dbac0adc4240789e7761a177792b5f0cb9ce556b38ce80387006572670b6dd615b74e55b69e35bb7ccdefa0f3b094123f8dd33999df4e55ce16dae5dd271e33cd6b0af673b21a9203eab9cdd87df00f030b68995cda4abc4094919e6194ead6dd6f8f6f8192b8ad5e72a37f6c89a12d67c7115)
(pk 9 30 0x148540b450838b450f1ae2b0e0781e078e69498152b8896194ebb2b74ae77be849de1a87f99de32a7ceb5a045ed5b365338342cc2ff5d265304bc91598fa63c2d36a4fe6fbb603ada9acf1e1a457338dc8eef1c82abacdd4165fcb1c9bc3c16193792dc803eb0edfc6a7d677fd5b76779064cecadb8e3ddedb1b732fedfc6dc3016576d91ddedfd3c7bdf0bd208b52591332adfd8e37f4401926470a7b1bcda09b7f01e517dbab9265d5edabf844d462ed85ff126fe6da0e1c936ef437aeec44de9eadf98479458e3724bbd04dbfa1ddbdb0bad6c90d67f1be3f946ec893955ac1ae93e7b72b857869d7d3694a09f78793a375ad3dc1b7ebc08dd85f390557b7ddead3aca67784b9c0bbd9f06d85dc1dd83cf6b5b7c6acd3ca6472babc44d0778dd9846e72a6df7a75cef30e1503d0eff11b7d0d50def23591b6ec74b5e8dd6bf9ab53c7586b5c8a3f92662a75f)))
(pk 8 26 0x18cc33c8f78b9de405ed8c3eb0bef2056576166dd976ec8f3cc0e6c15d18b607856e26698555ec469bff8f689b34054c861a2f82808e4cce7fa6cec945e2cd3e3c66f7c1f916d9c1d8cb20e9b6e85945f56266a394cdb739145704d20b37b9dbe1911f3cf6f2a5722f22824ec52575b6311ad670506c3bfe3eb1336bc7b7f98e5e43d51ee6c46279bcbb655aa8b8767f962aef21))))
(br 169
(pk 6 22 0x16494cc3ccab2c80fbdc1b82d722808b8f6919e1b0e115289c34ae13904c352b884e9d1b5201d889d5919069f698b2ef36e29eb773fdf7)
(br 155
(pk 9 26 0x4ff6c4a7f188d0fe8a490ce33ab216cbfbd6e670b7b108722673fb161ddb3130fe0071ed137addb0fe758ab7bf9844f8a07249239a7b1d6f9b6cab0f3b1005f9f91ca5f8cd8e2394f7f93c96fa3e7b6eb375438e5c191ee7556507fca16f98099473df8a1fc3cca39d303d8ddc7702bc92aaa6d8ae27809b29e59a44944478d5353631578d7991ee7b4c7b8c7b7f001c393320ca92a725f26740e913d94d879a2644dc4aa390abf77246acb3a10eda1dffc4429443634949990fd544885c5947f849f678bc0f528a22468cd55d572f6c76e75b265c546401cecbc567329991cd21cd7a7d5954490f57beb2ace30467207462add8bc5f33acb103dec3cc714ceae9fe9b40e8c79db1d93ac6b2f949986325a07a58aec97de88398996bcbe6bf57bb876117d4f4b792cec6f457e7f3e63843fefe3fe66af1af7f7ec82ece315e98cea6a478d6af1759a19c2348e33d9508fa5f3b63fbe6ca94357b36c7f212f6f)
(br 161
(pk 9 32 0x1a82219ca9e0aef0dff51e575288f161a6596244decbda6308abc99c948a1a81cf88d487b30854bbbbd223b63e7754bfb00e65910b8c5f53676509bd8910b9dae250c39db0b7bf9edff07f4262358e41ed7d0986758a93b26ff97db0339799cf6cef1f7b37fa5624ce9b479de06960125fd1dcb103579ac392289245092a7890cf0f9db7f8fb0380e900c84ddf287fe68c4ce21e59f5e20358a132885dc1be6ed77792bf2a36e909db89821cbfe280993276d0996a5ac4eca07175f3628581691f3ac1fd192a94da45baf99efd755670e2758992e5b4a38b79227c963f5548c1104c0c72304de6aa50397d675892c341bf47c60a244b4ac71826a4480cdb7acfe44f7439413ef1b6744794af2ff29b4e2ef7ecaaa1ab1e40b87b1cf1e66dd4a07fcc0c2566340a7c97263909c7dbc3ed48c039e02747a531bbc72b93303234b36df3ea1ac59f4338eb42673cdf2a3e6fca2c45d2ca2764db1a9b61556c0a894e82e4e7cdbc758fd5226b19b1bc8d134238bc82a9a0f452f)
(pk 9 29 0x2fbb4953deb578fd51951bb8772f8f28fb4f63bf79139b1f57b326c708cced7b7e2c70f311c4c7781d67426577bd6b38fbfc65aaf9ebe17c497d7765211c5db3e3d33865decd3d9deff4dbd74b4c3335d18192dd276dba426f7798b947c89d9df6ac89a3168f8eb7b64ce7b3fc067d4905ce9ccf5e4ee511edc677237fef9b19b7f2542d3cff4d9b2ee57c7cac261e5367188d6ab3f836ead7e4a9e304eeb38188c2b74ab44dbf97c668403af3d8ab25934f07ce8ddabf58aaefde3e4e91bfc47a70e6fe9d0eb0546f5887bc7d36174508ccc7f79407638cc3dde064de98eb3b636d28f1665eb4d8581cf27a288af9a12f1954bea6ce5d443afc633655ea4ff3b755566eb311dfc4ab3b35dc51803c7173c734bf36d7a63182b38fefaaa775342dbade188c1b100f175d51ca44d91bf63c62ea55f2faf1654655c39ed3cfb9a233e16cccd78af7182f3cd8e713d1491fc3dd58798fe66305e799268d8e3b3e88188c29847b1648cf1f30f8397cb)))))))
(br 200
(pk 7 27 0x534e89906f21a3dc3c36ad2c7bd1432dc4039b60d3721a24aa5d37d18e2c27a53ad929c7a146f550d6a0f55233085d946e6f17b7f569a9ebece20a5b203c617a5e6c652fa58685de20a3d7ddbad73b1bf2e96e3228ba753dc89554d8b1559afcc90670b312bd73397cd4346b6756aac64fc1a8df8cfd4e4507985567fa0704a6c7c045e53557d2573b15b4ee2749)
(br 190
(br 216
(pk 0 0 0x0)
(br 164
(br 126
(pk 8 27 0xaa66b14fb4a871a2e9540c6281d3b8c18c5701b63cd57e17ab3d72552d19becc4e22fc221b538685e7c3b143a7c161a4a8ba03438c5afa666a480461cfb4c354cfab02c68ffdc86317d8fb5b56d5496c785c3f7edfdd4951658de47dd548a24860348b300e1ce21d1270e710efac91fb86a31aff6a57efbd9cab2c7a26f5bbd269e2d7dde5543ade5591a0762b5dc67636956065d67dc88ba1d0b20c4268e93792bee7fe5)
(br 196
(br 171
(pk 8 26 0x41ea85a915b1b5dc160a654c56f76b7f02fdcffcd69a182d9aa42e87f640e16c956b66670f3ab20e6fc7058ee033785eace8ee6250cde8caaed6b67f815986afcee79872ad79b4fa5b9bc58634d1dd4ee2536ac17f6c53e3c609f6074a7c637d828c4317cc3433bca1c2b3bbecfa916d9cab757d3329c0df67634d8a17f7ae04d3f0c946c86c2d92a171dba9dd4d38a4df77d128d232f3e85cee129791ac8fa19c4aafbbac46e54fbe281d9a35c5337ec776e9be90fd9c1bae5715528aea6aadae710b0af7e0ba5671b4ec679ad305d39185ff709)
(pk 8 40 0x75d76eb2a1becfa945a0261b63dc1b329113f3b1c745f1eef651eefb7dab0d85ce7e315cfa945b48769da24492ee283177baa253aaf15c92fade773edf7ee18becf9f429f7355ea4df47b87b975ae2cef7d9b5ae4a09738bbe4ab12fdf3427668aec55a247a74ff5cbd6225bd64ed66abde57b92afba1be6630edf4576ba96f3fc22ca6d254e86d99a655c366818171a932f588cdcf4eaa3c94d56a59588efda8980ccda732c331e74a492f4495439c415f4879598b28653a1e57dd9b798e545cfa3476b79d838bbaf691d8d6190fc98c4e24fdd959a1201806350d4ef29d7df9c1dbee9248259a8729336693abcabe73340cdfae2ca1a9cbc43662cb34074ef217574145e0973b1cfa3))
(br 86
(pk 9 37 0x14a322635c197443cd709b69a2e7624127645971fac9e5e11bd66d8c1179258941d759e2a276c63c3669f79a6ed72a6bd89db4ec70becb6bfc665247b8ac5718a497dd3cec8bd122a369a616b25153bbc665e7f92775844b4d890ad073fc5c6241a5d9105e95ce919d3bc4a5eed824c3d6cd6c7cf736cba2898aecd198bdf74b65915ee15390d4f18f0b61e6dd6b1488a4ccdb0ba499b4efa3e2f0f34653b3674ad0b2cbfd99c590abbfdb0891a6258a13a3c3676f89daff11370b759b97f337b456056dbdb4887999aec85c7d8dd6ced04d8913488a85f4e789120b62c133ed1a455aab7dcdfa60d05dc2d6c8c2e923306e39bc2e1b278b69964d396d4fdec90cd4ec936ceca756215b8dad91bd60aa49fe3e1a0fc01d670f3182d6da646b117b33a18182a662271c2e6f35b018250d182b119bcc5db16cb1e31e17999f29e33b)
(pk 9 27 0x12a4665c524922629b0b9fea752178d0b1de155fad82bfd0bb14567d69ab4c55fc3cf0bd3c914616a4313708d2bf5b06bb95e06d33e6924a2f2ad2b10b3fcc6dad70d80c2e66fb926eafba9c36772ab30b5257e28ae6f9ed314b5c35d75b36cba21e63dd62d376a1d3d18f9ffd0eef6babf28b6498bde94f0b724dee0616f444af2ca6f3769c516d9a24479ac8cc36d296de893c5b826f16d9400e5f640b438b76211b34f62b2868bac07adbb8346bfe8e762add4a9c6ff9b5d0cf29518f1f45e2da192b33e8b7a43cc3385be664fdc252f76c5957b5c2de53a6d7a276f298a93cce0356e62f9b142d620d770bba684fd65a2444abba302e985f720bb8b564f19ccd3b98df4b216a5ae3f8d2ae1c84db407671f0d7a5f5942c5e17f38f9682db790eedaacec3afb))))
(br 180
(br 126
(br 161
(pk 9 27 0x21d2a7083116feaeb327b6ba9c7abf8facebf31a4d56463163fb2fe708289b497f7a19185eda30b887dae39109c0c678e534e0c59bef34fb5f9f02816198de8baab5f302add385c4833abf85df6931755ae55337ec6235b4c323e66a70bca218b55a9dbc031f76b8d961c23e91a2f66478644d6532a54db6b62274bdb2b9444606d73794832cd0aed264c2ea7ba729c2b3e3c4151c888f4c9f264f55e32909a3e360b74066315b431faad6da6cd37acf364d89bab4efb1c3446df2f291ee51439123e3ef29e20a3144cc4d23db386b3abf9f634f1e3ecae863eaff2253d5a67b68c87564def8175cde4d8faac0c63b7a44bc9da862ea635fa1ca44e910c85c28aed302978facedf0d4a1f1aa35c84ddd15c2eb38752666e36b9286ba81)
(br 163
(pk 8 23 0xcbf6d5ec9235ae4ec1db566934889266036f0ae15e9a71bcf85769fbf229faa88a5ef740324eb8d61ca4de2e330a1f76978d4f7be29ebf7087ea5ea526fb1f20d280aff95d8e463777af4e5471d58bdeb3dad13959124d49ac67e4fff536e0abd63918ddf71ee7b6fba9cac39f71afb43582afe6c0a7cbffb0ae86510df1c7da9f63ffe23dd3686073ea83a52523dfec6c80c5edfcaa0acef419df64df67ee7accdbcffc997b7e38319c836fef6d676382a9351fdbe3ddff0d3587f4f37f1c033dc925e8b8a23dc771305c671a7f634bfd716e86934e1377952180c7f6398f22d37939537949246449e30d229e3f70d6fb3dc039bb44426674917a8b)
(pk 8 32 0x44bd64ab5b3123fb4c570da6c1df10e79e68ad8ae3fbc4de3dfdb0b9c70cf28a66a3cea4d1dcf075d40fe3a2db7e306f3f7d7233aa93638cdd52bd9f7492fcba2966aced39e9b4889e6c7249bda93c2ebdc8ab3aba5516496386b4db4f286a4646a7c6a86ed6fb347d1948eeac4fe3870946b56791874de5e6690ea864080c556f91bdb249ec8aef1dad1a42e1ad3d420e1b9edfaa6d91e45032899b2266ee955d46e0ae0a4560c990d98d60acff700cbda6ca3dbc42fcf05b35c86bfb80755bc26b7da646fbdf837e68b5c23731decc49f02eefaa05ae0b9edaeb3bec3a371ad29e451900955de32374f6e8bdda3ed37dc8ad787a7)))
(br 86
(br 161
(pk 9 28 0x5386f1dfb37b82a4ecbeb403a63cb7161a20d4989f7f37b59cfb3fee4a74635538b676c0d7bab053196faba3e16bf7ddd66f3b21af99db96c3566aea1dff2985d1a7ed72ab6bb24fa4f161453bb66e7fc6bd49ea71f1e2bfb56876929930c4d5bc190649d7a9ed72dd0e11ab064936687ae83216ab5f82c32338504f4855c6cd010bbcae4ccdfbb130cc9c8d3c14c61a165e4f1567fa0f1317854041bc4fec675d80e55cc7817c86eed94c01ca6cead1ff0e41a52453c069fda44a45b1ed3298562f41c064b0c7b4f0ac896980de23248e3806a27d8b9c6868c6a3566723253e4f25df0dc9a69a19567c68cd2246c70bd2bbc541c7fdd21a873b51ac18faf42e7da537aaca6ff1448c2b63a1c6f160cf885c190a2f29fadf01d38ff0a999cc9134a5291ae47c9e06911930c373419027b86a62b3ababd56a31ef2358bf7b568ffd859f66f231d113ffd581db316add619eadf66e8729189bd56a775438c84eb91f012337a994e18d3f47b22b8f94c2d5d031f6627f80a31e511f569067ddd694ea898ac6f5385a78dc94bc57458fbc832a617db)
(br 163
(pk 8 23 0x9292e743229c60ae26453b1b529fedd125bc86a66e3dfdc3b49c606014de90c915e58e7ff89e2037b6467fbee78a4de6e2e01978899d9248c2418f88a8bf6f3c40a6e3dc2acdbe171b4e7490bb7c063dc2a45a4f9a63c06c70b6ad229bd4bd98ead379b63a2c0bfb17b74de3d8eb9c958e31559f3ed4e019fe8c1aeacde48a3db9fb47c18f38495653f7ba1afd8b25d7)
(pk 9 29 0x297dcde1d55b833b738f8aecd1f73befe3788f77ef6cdf174981d92af6e943e3464a250cc2466df130b056f9e2668ec457b37335e3c6f1bfb88a7c6f4794a98e37b86115133778fb652cd1f43467dce379789a8f91b30d2f9e0583716cc142b0a85e9678ef4a2b92a865169bdb0bc4c7dce49669bc8c9a7dc2de21b2206ef653027346bed8544d43cf27a5248fb9dfe6686811bdbe4a0615b0fbdab4a45ca2d35598917a4cfa37df294649014880c321ae75c9eed70f8cf7f59cb736a28b56aadf6bf4394c67720bea379b89e2c4d298dd166ae08c5edb6ebdfb9442e3efb26572ff05c99f77c1403e7049188ae7d7028c89e6a2baf5a01dbcb3cb66d6f96efb1883b5a350aeac6b37e4c6bc111fd0561d0dc591a4d99be6fb90ddbe01cf5335d3ca63316510cae57e1483814dcf6fbf71be8f9e9363de278eba0ecd7ddc1c893cbe9c3e39c58ecba25117efa4c8c324af202861ae3c7)))
(br 196
(br 161
(pk 9 28 0x16c47954fbfced1aa5c62e4089e44fa469a2e30b86819917ac09a7be3fc352227162bd6e0aa73fe96244aaabd0cbea457258f52311192a7bb79a19c13496bc8f5f84d6f3cf3911bc9ccd1969bb401bd8611e68644ed36fd213b4d0fc66d9dd621f1a79feed135924b6b84488f8cab3570876f7d230e5b0d128077c4be3cb8563c6f7fbd685fc86a6955fe0ceb92c38ca2f0b0c9bdf50bfcb6312c7cc79afbac59ee17d992ff0c4d463c7bbd682685fc4376c68b7f6eb19fdb0654a0e2b95e4a4abc48f20d48f766cf6f84d2776b8c2bc31fe2d8db0c92b9347cff3109d0c7e44fb1af691557b29a1d799a6b85b1ebcc8c6759dedbbcaff1589c6147b2d4744488cebcfb4862b10fc9784e2cd6d0c9a7791aadfe0ad8afdae38390cc918acf36982aabd646b17b6269fe2e12b6c8d14ba829edf1992473c35ae91cd1feed20e66a3a52219a708e45deb386b34086d93a445257463267869b124e46f1ed1b613c8fb652d33da47759e3070169d70ae44b8c4e2b2781056c562f016be6cb713)
(br 163
(pk 7 19 0x115e514edee9e37cd0e930ec67134ff3be45e20b8d6b82bdf1badecdb0c7e3c2b100e649d90d051fc7b98fedf688a0bbfd8e1a91433e0285dff52fb79324f771b7cf8f448fe177db1d9f676c7f7b43fdc488b9986d8e9e1a63ef95ca4d42b23cc5fd94572542b85c8aac0a5373ba8677cf5c310ac95569ee7184bf64ff49)
(pk 9 25 0x320cd244d482bbfee3db7867c7e609a63c5ba2ace7dcfbe6992f6c76bf0a25ba5f1e4576cfbbd834feab06814abffa48a627dcadfb55a0982801c055f9edf1e2f164a71d5f994d04ba8647c8a71b31794c4d5f86be63388a330af6c33bfc3fcf28acd37fdd56790a4a19fd99e6999b3d19bf0ed705b917fe2b35dec8327b9ecfcd542ea457297baf09a5ec70b7166eba4761717c28d5923f95ff1e35d56bccc5aa8ec2e093b518ae8c7b1c8a7b7c7d2579ffec59e90b0bae144fdb0898f796ca67b6ff48ae1b1f17ba91426812bf6f9b69555345f5eed8cdaefb1ed17f64049180ab73b75489f39dbd40a5702663e9229cff31b48ca6eaff19c257ee83afc76f163918654d17b83911161e9c3348f6f89583d392d24537f5c4d0d7919b4e8d24175e8ae1b7386522cd24869fe6fd38108f41e90491bdb20e921737cae024f4380b9d54978ca7910d93)))
(br 206
(br 46
(pk 8 32 0x9b0586fdda64fdf32493491db355627b9feeaf1f83816cd31eaaffaae9297f89e3a87a70f8b97e178e998c6f98764db72fcc6ff5587f8ed21f514ffffb9d0ca6dbb2baaa98c2dc5aba1ae35c98de4a74928bccd565f05fa27dcfa34c416ddb6f29cdf1d1daad0e317df1c6653f529b1cffd7278d1139ec9b6bf4e13198fff80eeadfc7c5b8e85b463ca63fc59fff6c7fcf766a6dc5fd385bac57680764862065582fe55f445f0c701c163af6e63c1d3eeeb01ac14dafb219afc592ac1535f5552dbd1075f47c066284ded8688bf04c2bf75c07872bdae407932980ce24662de7e603bedc0776ce313bd6522d31e8260c7eebc8772f994a995e5eab439fe83198d59)
(pk 9 27 0xfb271aa68df4ef9a1dbe3cd5498750e7f83a5f1beacb47ed4d1f369f7093ec667926aa197d174ff0d8fa9d4d0191da5947f7f662acf49a53c85c9ede911fc937fbd1438a9f6cacd5586c7c7cf7feae741d3c3ede4bae3c4ce7a9cbc17dcfaefbb8f1c7580e9b6b9a8f3f6c73343175260769ed19b56b9fe759b3ccc793879e3272f0b84e18a0c94de572a9a8a841cf55cd1f0a701c5fbe5527d21a3ed735ab1060f3aad71fa7590df4eb96b9f36615df536151f556685c66fa2fed567573aaa9a938729dae620bb5d375d07f9fc6538ff6f839c6f9978cdae0b3bc705ce33b1aaf7d8457287046abbc9c37a1b4c5712ff3c2e3edf6e8643547eb812ff5f4e7ffe847b5a69aeff10d8e170cb7d0e1553b3457650c69b5ef9b5e0395e0c907ff2c7be96e2cf9b5b578b6407652fc7d3dbdba48d5198b3f926356419fd8b438c58ff704defeb7639bc344c42dae4aa7f16f262deacccbec820fed56b74e12f95f5d35df653ada65b))
(pk 8 27 0x8dc615579fe279a0e33cc8a558982e5f10d076fd2179a6657fcda6e724dbdde0151377fdb5b66ac919be78b24391870d062ed4db4dbeca873fd64912798b30c35bac2d9f3166f228564e550b538e0b7cca51fdc7f1adc8ba999c78c4a686df37d0e1ca716457382459ed0d13d67343317f7527dc7f3335b11f0cd6f7d6415a721a0fde1a17d15da554f1aa54a4ad86447c3cdfb3dca76387b8d4919bbc7f4f3b)))))
(br 206
(pk 9 27 0x4a8efbae78ae4f6f3bd2a45578f80e7df85efb9ff7dc5ae11d0de4e03bd1bde4c477cf5eeb6ab3184e9476ca0763a478b2dc7bb7c5aaaab25578c4074826ceb5b668580cfe076eacd4e8fb792a1ceefbfb9df5556036fe28713e078fef7533319f67a29dc3baf31690bf977f0197e6abd31af34f57bd96f29cc87fec165f4e05a92729df73dbf263fe766377b2928c54b15f61f0754b78fe35c525fbaaf4cf987e7b1495a6b849bfba0e2e1f7782dbc3eccba9b4333a17256f87f148979653ccfd77cc3a034e94556dee71eeaa3fabdbe27074fa1cdffb368cbf7ef18928cd6e936bbfc3e32bb8c45aaa47a9df557daaf0fe684ea253f786c2e254fbaf0c497818067dda1f771849537be8fefed79e134c3ad93c8f378643617288ae316b93e9e929c95c5274710348a526c17d58743616779ed71fdf04e6c79f4484f798ba033b77dde98f1898c3a0b77d27db28d9addcaac272b94d39bdfeb22925559e01ac8b3bac47c1c9fbf954b2572af78624a59335e6b85f352de02e7a77bf141794169e7f00cef8cef064310ed2ad6c7c3e2dbc5f4e3fbede42ee349)
(br 86
(pk 9 28 0x1f6fa7248491f461d705e562ef379675dc6fb87f4cd32c8b8cc09723ddde6d41c3acc8925f78aadf60ad32c92bc80e28b2295966d3019bc0934fedce8c31b39c6767f9242f807de1766414760577dee96c49192fdb447c116ecdf69e59a71fe2dc0eac359e5e18ab71d99c4fee2d8c5491275cb22fc74132781525f666b205fb017169c314544c68074962b8929ef3019827dc63cfbde7b64980e7d99c267db9d067d8b3edbfce5fc1fe927b91513f9889057394e2c743120b7f67bf184bf76711fdc05c518b5ced62350299949a72784ff59a1c24d39aa4459f7c98fc619974bac5f77927ee29fbdfe29d23f48d649ec5778f73fc8a27ace3b7c8c7662a4a1dd7ee098a749ab1bcb27d738ec2dba147dc4ec49e8989c8afbb7c76ccebf337dff2d8e31bd640df716645ce5ec9)
(pk 9 28 0x29a76917a8249baaef3145dcff31f6d64ce249341955fe704c5fb22be8b3e633871ff366ab6dcfb49bbda6c53e7131fce25567cd15e6bc46f241999c79403a70963c928995f6feaf7fc8b4968b35565546494888d9b4e237f9f777f694b5b6e8454eab2340eef553e97ac857ffe95f801cfb0b55629f692ed17aaccef47f1adbc98d7e46f98bfec1613673ed1429dfbac1feb2890bd88c5448bdde494f0bb7d70917db29ccdb77685de5a60ccf24dff0e3793a3171d245e8985c356fd2ab1789c3527d74618b78b6551629f5d98a45b333587bbfc16491156e0d62dd289fdc5ee7b87b97b7dbadf311592cd1fcff1f3bcf112052f5907bdc9f763b7df4763f8b75ef6cb111431c52c8b2ff3dd136b98aee3e3b8731c5eab1fc8d363b76cb4803a00eb3cf0b33407706b93bb5d8a2e45ba7651f3dc5741329db6f6c16c16c5f3d22cc85b141e6c5e32c8f9fc2e8a9c5b31219ce25c68762965f341344dedc2fe0597d88b237f7bfc4a94fde92588c1b5950bd8a7ecd523d132490077f90076f0ff627cd92f6d99c46d7020602e59b1578eff10a5a8260bfdb75816df689df32ce9225e324ecd3538bcccff4132c818ff7db339f70bcf14fad9b67fa00e8781c7c3b18f))))))
(br 156
(pk 8 31 0xcf78e88653ab96689a033f00c3395487f2cde20d2994ec3dfb8762c51d34300406a4be5c3debdc80f0c4d01535e89e8337255513f69859d4ed8a305038d86e019eb14ec92b3460ef8910fc0da6765453a86498dbee538bb395f0dc76517dcbc3d11e2f37cc93a87eb1551343013f1d87ac5ebda0dc76192dd5d5cbb50c145e0263b53f1a1287b8317abab905350b55016ff19543d251b0ca96e9b5be6a0624bead3880dba1959c6b3d719f811c65ae44a34141b8ecf43202fbb28d61a1a257d9b14a4587ea22d664519d7ad038bfc94e336553b5552a9e86759c94a716f27c65753f23d5a0a3bf8c6f541bfbb32c52885c574fde46b7f59ddad31f9b)
(br 180
(br 163
(br 167
(pk 7 24 0x19bd15e8c1823ba4a9846dc31d754de3b21efe33fb017bcde5e1ce529330edc4f50737e1cf532c9a91720e16ddfbe751c8d21aa818956380cdb069ee16dc1ac169a1b5129ab775c1a33cad7193291912df174628693790b92b5dde2f7dc320b67)
(br 157
(pk 7 19 0xca661abd8dce45d1267fcedecca72efa47b63c302a91729aa16869d69be6961b8995599fff2522eb89379ee1c8ba7b69a1a591aeb25a24370bb74a59ef9f7331a3ed5690da748d5d48a186b1de52c142eef191487ba82a5)
(pk 9 26 0xdb36e170db6a0b8ba48c891ec690cba355533190db17857ff250d0cf231305f13245a9291f671ec2d956db61a070e1f781e5ed334e90e64c2f9a26de594497be297b83907449f1e3216e951590cd7d261ba7c47b4a499b7391d9e0cd46de989a191f671cdb90696538ed303097edf7769d90186439478d1aaa8337edf1ab37dd5cd95a25a526358e4ccd32f0ca9ffbd5a2ea2f4eb4d676a07d5e01c49879a8d6df0d65e1903d49a91aaea8d6b4e2177122ab8219250d69f6ac1acea4ef662f350a07ba936d75cdf1ec522cbf7adf65de225df6885f20d49aaeb2cfd4255ae83ab3ee662f156d5c78c5bf8f7b72e8338c5d5ae764e4ff9487be3c624a3937f2f132bfaa5fef8953d8e563de274435aa2fbec735a4ebbd8ed76fe326e3d8cc178ed39b4b05c31ec5c2dffe43bf189c41e66931acaa721716ca895ddda456bd9576e7128b8902ffe665bb7c9bdd5a2b3a582e1852a86349542f7954d4f6865e5a20a6fc9a5095b686809bb567559121dc4d344403828fef6c2b1ee0635128785eb83dc562d928d54880d8ed7050bbbcef163257)))
(pk 9 30 0x1bc1d878cd9a92f9ba4c2e33ab1f76f2f0dd1237ba8bd950f7475fb974f407f19bd141b7e266689b4060f7ee6646457d87794499eba97cb0ef7c653d2502191991aaf5c2f436ba4d48c7f666ab5faba028306b8d9e8768cc4f54b30945345f732bef4864374180dbf4e524a8602d70c9c7f7b907dd9a4dba448bafb0f23cf4fbbaa4c6b4aab5c85c2fa73680dbe02bf0cf78294bbdd44b0bbde36f6de26258eab6056dd7aa5e4391b19765526e37929f6e9b2098da9ff9689e5fcff8334f609be39ab0634fd4f457099271f5a75300ee3dc7bf9b99acabd6ebca9253358a03a5b09e98e02cd9a271c32881b793741d0dc68c1b03aa00b1c8cf47644bc5a60f5757aa4aa4c91a74323b4db7b7c19520247e4bf7880c4d014da68bcaaf5199dbe470731c6a1b519bbe4319554b117ee9b160aecd9653c66a86583be4a71fddda9b7b))
(pk 8 23 0x620c1d9eadbccd2c39fb8f866d7469d2adf71a69d38783147940187bb65f756adc5bf932fdb746b8d90b98d26668d2cb707b69f74b0218f3528ab028d48fe3ee6717019c9f99c796e1a9c888231321ce8b77c7fdb7f315c4889b68e4b4bf3fcd45a03ad363f346354538bf39ab768fab4b71ab8b8dbfb82de3176c86f6b133694acec5ca62fd8ab0313ee9ae39f2760c9791b660d8ee31b56e668c8f7dc83cb1faa79a4864e3b6bb4d670d0a7c7a9d9afb8b))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1.result
