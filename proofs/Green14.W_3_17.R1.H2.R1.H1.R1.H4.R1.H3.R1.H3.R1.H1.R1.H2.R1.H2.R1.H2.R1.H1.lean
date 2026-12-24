import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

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

private def cellTable : Nat := 0x1000568007cc00074f5bd5000213d2f4400056000290000d80089c00438f1bc50010c800009e077cf0bbc791dd3caee1e676e00044769d93ceec1ec75e00134759d5800311d474e00193000e48006f1d073e0013a739cd3a2e61d272e00163000ba392e44000be001ca719c5800739c470e000a4709c18002ac002bcdfb7c701bd38ede1ca6ee001b30001b800771b86de0004d00109800061b46ccdab6500103362d81b66be0005c6b9ad8004e4000ca00059001018007c1a869cd4b4c6a9a5356d21ac68cdcb4500066342d040029a0019e6799d33ece4001ea0009866999800444000e6000766599532eca19864e000d5000be322c819263ccdb1c6e98d80023c0026e001e262989316c44001260016a6198530ec24002ee000dc60981306c040015e000e05f97d80066c000ae001e7000208000b9785de001e85d9752f2ba17a5ccbdae50005e2e2b817c5bcbfadd000df8006896c5ae001a1000922d2b416a59e000f1000418007840008e0004a589612c6b016457cb2abd000c72baae16656e000b5000c68004b95855cacaad000a48006d15454e001c50002a2a2a8400118a7a9c5494d8006114c52caaa94569492daa418c51e000b7000718002014450ca2a85000b8800629404fca0a7d000658005c93c4ee000fb000a28001e1384dc9ca6d000c026a9a13a4cc9ea65000a7800504003ae001cc4b92d25e961304ae000b10005c2529412a49e000ed000128000b12448e00204489218000840003c8fa3c4811d80085c0003a00014469198008891845c8da2c471158007b91444e001e4449118007091043e0006b000ea21a8610e42c92a15000d38002e90841c84a0c4990526282400166001db000e3202804000ea0003e3f8fd800220fc3ec7f9f4408f98006ec0004e0021f001141ea7a0f63ce000483c8f18007e0f03be001de3b8ed8004fc003a0759d43b0e91ee74400180739cc3e0e58003ac002d8719c5000c88001bc0035c6f9bc380dd1c26e0e436e000d30004a800690d835c6c9ad000dc8007ac0007a00032348d11a6684000b46799c350cd8001e8cc32e00194328c9800624001bc6398c320c51aa620da30c81984518c18006dc003a6001fb000f617a5e4003e85d9742f8b917e5c40028c5b96d00079800258b42cc5a965000858001f8b02be0009e2b8ad8006b4001dc5595500073152540ac29c5894d000b280047c000d851945000d4142504002b44f93c2909d800584001144d935000c31324c09c25c5292d000b780018c004420021b000041224840000a000002388d11e4640045a00224228891164409221e00030218858007f88420e0001300007102404000443f8fd0010a0fa3e4004183d8f50001a0f23c0821dc498ed000290ea3a4000f8398e425071800308701be00091000cc0da3640009e001f61a8698007f4000a0338cd000ec8008ac00410318c50000b8000186017c308bc1905d8008385c16c328b41a0598006c05815c358ad000640aa2a06e14e000bf0006d8006705013c2889d000548002884c12e0015c1284909a2405211c4a88d000a18002804410e0010d000e0082204001341f87c1083d800394001d2000860e8390761c03c0de0014b0003406a1a40010819865000bd0621840032e0009d00038800844000701585500100052144004141384c0b0258001802408c168440b82105e1040018e001530009803a0e01e06c0f8340d81980029c002f00b82d000338004f01404e000f6048118005a01003c0a81d000bf80055c00354058140300980059c003040380c0200501a0201800c2280430001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x32000140000000000000000000000000000000, 0x249789e00000000000000000000000000000000) ∧
    ClosedState 279 (0x30800140000000000000000000000000000000, 0x24b789e00000000000000000000000000000000) :=
⟨(br 159
(br 157
(br 143
(br 116
(pk 5 23 0x1fd1d0d22ed27caec2692dbd505a737a3e9dedf65894773e9969d01d459b)
(br 174
(pk 8 28 0x73567d957e6d98cc74320eed95a009cf5af46da9875be5d15a53075e96f4c1db2698772c75de94df66d8e9b80f8d9a39db32310db8885d56cfd1f1353a2778becbd2ada631a47d6c8bf36f8ee7453bd672d8ee8b3e93ba708b4dd6044eb1978ddbc1d5f80517f6196cda759659b3c6211b914ec5bebe6c0ee3314a96d70169c2bb68f4970d743378f5671db8e31a754641dcb0f6c81a3a4d1dcde45f31bcfb1d5b0af7d1f2f5168f9173629e6ccf19b15658e9dedf37b70de6f7eb96c27b8a4f47a2c556351a3e1d7d9bc116e3b41c636e347953edbc63386721544b83ad314cad3937ef82b3a9f6de1307455b488a78a41d193893a7d9c986251dc8ac5256934331f2f4dc3ad951)
(pk 8 34 0xda7a88e694cd304c6a20e9444d4143199fc32db6bb9e37e2c68f1cbeebb51cbbd2589bbd62b8b9ed3a2c2e2257590e8d18df7d62547de6176f08a2b26b257199fc536fd30a705a6cf0837bd74653dce29e58cd1aadf7a25519734585d1f7123d44344576cb593b80e1d03b9b51df208bdcd41a8cbd5769afc7bd6937133dbeb2738efb909b32ef59b5f9ce1adcb4df4833eb36c2695b96c4a3bb7d472f1f5b48b61d30203bd666ff41c7ad399f14b6780f7ec22a99a7739d65b317bd63739d7ec71dd85644768feb347783b91fde61dcd86ed3631eb7905f4da71d3023af5cbc67bedb6c6d3250767799bdf0eea35623e43e2ceaf59b5db4c3ab2899fdb6cb1d4e733c5e029d)))
(br 123
(br 174
(pk 9 24 0x33887268b88b68a3a505e3c9a21c8c0bd2b4b3ef7a3c9b8a63ac57fe05d1ea78e0bd9113a56694d7a696b3bff3a8538f5282911fb319bff6862757b7dc3b153d7eea123edd0417bdbec2a2309e3b8cba09ea34145105478cf23a96cbabd97656f4bb268aa8f1d8a47c8a56b1874ba6647ef84ec7d8e56b7c3a45b2561dc7b792e47a4e87a2ea9cba564547df6ffd8a334966da5294eacdac99a6e3219c3a91ad65ac5c5dc52fcf472ffcf21914c667962aadff804cea11e60906f6948ffb0aca802bb298ed0cdc5b95da297c78e0dd438d346ffd9750ff912e4d1dc7abd2e6b652a3c44b93cb1cc77b1591e77c4b59b7194a671d57b714eb7809aae8c3b8f496637952e44dad05d1475209ecb5d2b36085bc79175299c3ce34d0cf8a2ae3c8aa56288cdc3799fff0771bb4be309e4d49747b14a5dbc8fdfc70f2269dadd8e0ffc1c6631d31f162959677dd931caab93bc4ef02b714e2d6b792779d5762a84307252ddbe3301e960cb70ee5c0763b6a0c1317b2ee702e13677342b9b084fbdb8cc27de8de1b84a5567ed6c43a1d3)
(pk 9 28 0x411b35ca2d4c7db7b188c877e84f41b1c5ce29071e3d8dfb41c99d6eb3a088a2c776993f9b36955923db4dc8f49a2d05f709927460ecc98e4967afddbe690e8a9e3dce370701e8e6b513026753d5bebd9a443a3c128ece7db6d290ef63b1466bb13ad66170edad10ecea5531b4cd045417a5390e64d2e8a8ea2b8f0c80ea51dc9a3db14bbd57fe158e95c8fbd853172bb0e15431b9b71da66d3699adc77218db4a558e2b45cd8dafb88a522755a3d9d349287a2a8fcd99b372df1b1ccd9d5674151dac7fe564187fd5cb692c7554e3d1ec9f628dedf04e94a51731e3856726328f0474a39983a9d87677bd9be2721a8e5d5bb1d7b1ddea8375456fff366352e998d4a13d9b21a74ce0a83b3a335193e570bcce682a531120d28951ea35943106ec6f19ac88d1cc38a6d20bdb8c7073479573394a2a176363b3f413d823bb2f0953bd060c12972bd9bc4682c55304d766d3dcb3914c9de84cd98a0e99db9a95169ac4619d6f421ad4ccdff4535b336555f876158afea670ce9ad6d1347807277d58ed35ed972de6c5b7386721b376e13aed34232509c1aeddf6c6cb9bc8a64f58219e873482cf7d))
(br 119
(br 174
(pk 8 29 0x3a191965eeacfe3fe11f596c9a4329864083ffb60e9f4a85302e8b8e996f8c8f6b96b172d809fc3944bb4c02b762b5f6c8fab17e8f6def4c61c936227923eee7f5596f7afa758f57b15afd8d960f808ee3b710ec0267176966cfff16fae54b72f6f1a65426c2e21c542a72da8f6f3cac8751f5efec70c170ad5e290078b1d7d4a65cc54cde7e43230caac4db4e2abf2b5f4d2c7540eccb5e74eabfbd62208dfab5b78fb7603ed157f7a608eb80a7e97e2981155d888e9f71e970c3d117135c75f67dc64d733826d36d03b37d11f433836d6b9b63a0e8c877d66771bece4748f5476d6da2c3e7dad8b6bb2fa5)
(pk 9 32 0xe326bd6d8777ea77a8e17067eb22cb119d6bd6db2f66fb1f6cede94cb7c6e23b7f7dc13129a4b61f45ef5df6bb27d471090cecceda11a4b250ae58563c11936ff9a19c2bdb0f82d872763a0ef55471993ef513f4b90627d0e3cde477e5e699e1166c3e66c3b35906c33bc8f0ec99f729886d610b375221b365bda6d066ffde5b5722aa8ef0c6bedcd842f520dff34a951eec7d90bde396d8746fa3dacf51bbb32203dfa6145aed25deaa947b19df5d281cedfb36ed99ea9c9a15c6758e9a4b6fba3e2566c1f659f664831fd4b6b27dae4fd09621d6e1dcd47cf5669151d06071299dffb36d394b966cd4b3bca50fac80f322b0eb3cd529982f1f467112aedb5b338decb98dd9909efb26932fb9ac1f3b88f536d5fa69f119b6c211d36b3a073199d1f9a0e84cb7cd8a633b361f3edfccdbacc52bd9ba7a5b0af13efd5160fd287f52bc8ed9707ceb832d8aafb8262566c0e1abb4b6bf64d3bcd35215635ad64da6799294677dab14a07229de5b1dcbc19fa52dfd4ce97afcdad5154cfe8e5ad526a8aaf55ba18ff06a303bb5d599eb2664df704c4a3b0fee7f5adc5e738a895961ad762a9aaa37f4460e691dcb68f8881))
(br 115
(br 116
(pk 6 17 0x174c77b758842b92cf48ea191ba72b59b4098f7cfa11abaecd2b75fadb632da0b7c1cdd3e80a856b948cda7)
(br 109
(pk 9 26 0x74942cd0551c0eabc56fa8c3d8f69d642e296e39a5d4a6eb79c0a0565b4cd6e9b686fc6eef87dbfdb3936c7545ccf69cba3747aac7673d1184affe66d293c947e199925a08ecb61adb710f40f99c51fd54ffca11ebff6fb8a0afd7f0f45cbdf44e19d67d05ef689a4b2f6dd24fdf24f33b8fd9e66f8152e94bff2e8e5c57e8c8dd05cf56b711d482024976b1a5f17f2d96bdf2847a5b1d81c04e433f99b5d692ca87a3380ed9bfd10a5917de7819c8de6ea8479b33f081c86e220bae4f2a50aff8cd33be82855d6036b337be04c93dd61abb6f82e6c7666d7506affafd0ef89b408431e7dbf0a3c26799f442ae2a59b4448607416fa856bb2496228f0e6ffde7fec4991e479a5fadb4e898bccf0d36f582b8b7d422a613e913a204c27d50b7f3fe1161826ffd8b9b41697d7125f13eca13ea4be110bac05dd426e4f7f199875c5e5d153efcf943be3fd4fa66f95999f7f525cd55b5b352e2504de61a822acffc685763b38fd8bcbf7d4d633f788ec8846ce3)
(br 207
(pk 7 30 0xcba2c76c52ee8547a1bd8ef5d8a4d1e9ae5516db2bafd7558a5cf5dbad25c11f6fcab8300faf84465bb081028c9a40ab711b58056c415ec2b080cef0aa853bd6b931b70442cd9176bdf)
(br 101
(pk 6 16 0x5adb44d0adf4d03b356751dbe7d2ce153547799178dc44dc252d67aa374ae08eac1158e59ff69cdd19744e26e9f5e67a1f60d4e413fbc5d61ae4c629c62375ba209aa71e9cec2037b)
(pk 9 33 0x7384137feb25751ead77be3f8ffbef311b6679b0ce27a558b8c3bdba255ad852fc39abeb17b0a793fb69f4b65d6f99826c9cdff4c09d78c51c78cf42479c6d633e68035632086feda6db58293a446059de04dc62fdaf422fa546d03f9c42dd0354d6b109a54719bcdfd2d88c717f218ac462a14eb69ef69de2ad14e14895632157581d7b933ef34af258f2a9c9dee92f7428b177ec19f5567cca12b5e19e516f32b0aca8ae9a5098ef67a63949f7be7987b7be79e638b6742bd30c3349e45e35bdecf3cfd0a1c3c5266ca41b8502debe9a40a4fb0a9a798ade27a759f79e05df0aeee8cab19af78a199b542bd1a156e73ec2633b0ed4b34dec6bbcef6b2e92f62aa0cc7ff3f49df7e9438a49a5ecf4fef3cd9f598a5fdbe639497b5ff1afe6b25d2bc9631af7ce54d75ecd72a5751f14bd5eccb8ecad2daeca6692b2b98b85d573df49b139a85be0a4c351d292965ff1c354ec6323ccae7deb8534b7d85d604fb11747a149ee7943beb23339e9a94b3fe4e6a9cc315629179b6131b9efa3d0a9f42efbcfd496196e8558c057bd3c1)))))
(br 106
(pk 5 14 0x26e8d42f3fb30a170cfcc148166d70b6b0599e9848cd73aad7b5d2b9eeb)
(br 121
(pk 8 27 0x1560df5dbc934d1bd147a37b7482f32e9ba35cdeaf6c821c3414973eebb691427934baa95df18e789ef3e66b7d2e19caf67055cfc6cf04a4fa8de694e684215d66e8f56792c3ec15482aee3abcc54ba92c9f2b0f36fda4fa8cccf5277b7bf8217a8ca4cfaa92ea9733c56eb1fc75e78e19f7949e74ceb20b7d0b3aeb73de65669ad6761f533c0b6b5d889ebb54b96db349736dfa3399a1d42be9d6e7ae9d72605823176ba2391d6948d61a5dea7583afd12a0bccb752051d525d05b6393ed0d2815d6a3118ce431dd8eb70395dcf6d9a5277b)
(pk 8 31 0x3781fe7c966793e3302d1b1cdaf26ed293ea30514a7b794ef378dd7733c7d2d8e4d7f19b25d3c37952b143b6c8567f51acb3a8a529fc7b63f10136f57097cf81eca96cdfb66449fb44f0ad5d846ac149e5460b4a9969b9f7b2654a3d229e55638d2f5acbcc778ca7ee436942adcc310e0a45509e5d5ec37c6c52b9cedc8cfa6990aa68571c770ff4bd6559594b64c74f0474ac6bf62b0e3d070cf2a6f1bce7d2fdc9f129b664532b5ed46528383ea78aef3dc8ef260573e08e2bd88c7739de6cd63a4c5443a6768e49a452b856dc19e95be0ae88ee992b8e4e963dac21e8ccffb78de61d05745aef61973d4b8cb5d90abf8f45c339a65ee6712ef30abf8a7b1f4f5c0a1f54e82a51eafd1fdb)))))))
(br 122
(br 143
(pk 9 29 0x6267b12f8a3169dee2632f9357ae714ecf42cb8aa0bedcbe4d51b2e2fbeac95d0c2a0e2734c0bba457a8bf7d823b0efe93ec86532e8ea3747bcccf4ef39c745f47ac95dea2a9ce27010ea081e8e14e3d657622ee98ede770a36eab1bac95d1e8b675674ef65c5539c757abba2701228ee1df90efbe0df7af97155bba172ba3cbd7d811789c7a5f8ea98fe777d2a3eb17c3ac6f795a2f5baed651e4551d3bdf2f51dd3a9de93dea4351629bd53aadd61927c6e71a7af47a75b4d8c2e93d731d8a1733fec6f5f34dfc176bbce3c10d45c5d743beb21bdd6fb47d0f74c6fe886a29dedf628e97ef32f89472a90cbee51fa42fdebaddd3b9ae9dda559c7185dd522e358dbc538f6f9468633fba822e9bdc4f447e3899ddb2274ea699b95c629bf5c1aeb30def1ed1e54be4ede8838fcc221dc79745edf592bbac0bbe68f18dc553bc1bf48e86fe21d9bdddeb1beac42a128c0e5b5580ef8c57c324efd80e5ee29728b0bb89e959774ae771f67693db99730c9f6721d6f9c50c3d8e55df498f3f7bcfb4e9f756b2c50a9b886de0b9bc77f31f4b1d351af)
(br 123
(br 160
(pk 8 29 0x22efa7795c676d37fd9762a6ff54452949e2fdf228ce6f30e6962f04c46da2a2e191f6c3be4521b89c83cef8bb108c9695649a23ce92b94d53fd8749a251159bb9f67a37e39f6ba7da74150bef8dc17935b8941c92b49ce41cb8be2fdb99f39c723710e4fd12df8671ef88c7535c929dc46e6f478aedc6014beedc5cae33a96f6151ecbef563a8c3a57590f66293c6bb13ec3f98be8f3b861d59a4c62b36e2aedde7051600d28dc2ccb98a894b92b56708be33e39be6377f49bea30dca97daaa3b84b3cd4c3a0973155a1de571793e51c79f72ff19a5bfa6768ca3626f6f887152eff49be131759af)
(br 146
(pk 7 29 0x142a5da8b5da8e74a52c5df7c93a6362a9943c4fa4098fed7b2eaad6e5db7cf91139cad7862563ed10efa4057b65cbddb9f4a74112729adcb6f52eaedf676de50b69871ecb6f963adc04745d910754d9d5b9a2bb8f404bc6d114a49ad3315eccf6320d1cbfe899ceb7a1431bc5e275a5b7d77711d9dc172ae95e1988877a81df423643d4f946ae45)
(pk 9 32 0x5b8149d2c55d8e7ceeab05d7b6f1b95c3b84ac63c634aa65de318d293b7e15d35ec2ae3278cf3d4ef7aac8dc4312b7942a5c4b98e9717d3467c786adbb5a63a951e5b7ad4e63bde3747a97fa29a3cefb42a4ef62b12a8cf2fca5a9886be62955ea50fdc7a6dfb31d153bd4a22630417693d745c3aa6c54ef528ea5e218c722c5623aa95f4c7070744a395ec5527d1e7d39d4a576882be220d1c7b68a94c786551e319e888862f9de11a569b1454c7e1b15661bb798a773ccf7c127efe84626bf442a3a8c137c8bc7e8438f528a874132262eabcfca3313d2ab2b48a75af0223bcef277a182f8a112a3abde0ef3bd6ea11fe94a3bb7877155ef1787722211fb5ecfc4af55d9cec73b0c6863a31a57f5b9b3aab18add8a219555917ce4efd30acaab20756e6286f7ab95e6e8f7a95e8f5dadd8ede3d26d6e9751d35ebb914ea3b8af8f3ccee6347be3888f0bdbe3612ba95475197c56676af32e9ac46e6f7bfe9)))
(br 119
(br 167
(pk 8 31 0x2fd01c882acea2dc49f80ef63bb096a79ce02b73b2ee8ebf2efe45624c88bcee8f6d89afe185ff3a42eedd4a555ef6cd52bf5eb9fa538bba5230bd4a0e30bfa19ea21b7017cfed667156b973917472ddaa2e7c319d6f15a3da1e4c93bf22cee00dd8f51e1d7862f2ee9477f930be48a9823f0dfd354f912c76cbadc45845553c7bbd526a38acceea3620ff841bf2bf73ad3b14551da8e55b133a07781cf39dcf0e4cc51ed3c7b84b5f96b035e5b81fe90680452951a3bb14778a523219157b6310f763155506f867d3ef08cc6d62e5bcfa4de446b81c88d2cce3b98afde43c31ac54b261ef473d446c66f3d57e8099f39c7f696f0defbf0ab763bb540e811b76ff4fced)
(br 166
(pk 8 26 0x3d2c4f0cb60975943223128cef4729ff4806fc432a8ff1328d9e2b3da115f97fde10f88261dc99ddef93102f1e68bce02da771a2f93bd6df4a4c9dfb4df6b0ee17635298ad6fa55a1bac76ccee7ea53115434c397db6ce66f2e76b21afcad49af6a7a8e35c757bb6d523da6a2ccf038f70965e1ecc47713e3439f54d2b19a6d622a69e91176862a51b3bcd106b887bb58b59e8b8ef5636d2e28787161a0df3becec8bcfd8ada629e4b91117dfa2d75c37dc0bdad8a14af464176e9f50ef2d6fe5d5f2de5ac26dc695f252bf91e9a31db633d2688ea986f8f0ac2f8cfe0d2afb077c695b5b61f)
(pk 8 29 0x385445c5ffe319e8a5ef4cfa73a7102bb88a75189cb5cfa57cd12eedec2253dfbf3b5f76e07c69dbba26ea4fe23aaf472e71a2fa1503e17e2bf2ad8875f6395e9154ce2da1d155f485f1ada5b22cb8eb4adb14c053411a50137a8e9de93229a2862997cd12296c86225e559a21eadd76457703e07c5f6c9af569854e57a4517f18439a6557bb897bbd7bc3a791ca958c13da177d2fd823b7641e954317df4ce6b8ed46392691486222f066dcee08f68aa692f84b597a9aaa35db5df65b037a9928f45cfe5c825c6757c7a0978779159719c0adb99c051e7f3b2de8cfa6ed65b4d5226750cdaad00978ef6b)))
(br 115
(br 167
(pk 8 20 0xdb24f4e1ec9bc4abbddfc12af7c3da0d098c0edb225fb6cbadf5ecd3e35dcbc1c45a72ad5bff1598ac8a79d5ddf6f4853ab6baf6c643bb005c476fb5bc1338c4a74717b83b41d865342ebd843d5aee2b6bbef147daf6776856f567ce323de914eec676d51cc77e776ee63191ff6cf44615c3bf1138e2abdfc5fbe64b1ba976e6e2543ff3395d38fe53230a6fef498d4bac8dd1ec2210169d27aea110f68585e7c92f5df26baea112363170a5e489751d439a850584c5be377138dfb6b17ec7117bd842bdedd2965a704c86df1597bbf1198b1d8a37a304e444651c35ef1e9d2da7b7e9)
(br 146
(pk 7 23 0xbf1a733f6954ca54308978aca5f3acb697ee35ee84c7465fb6c1010f5a77d28cd3dd88a95a2590b8f3e3833bc6ded0ba4f1caca8c9ac652b6c8aeef37bcfbf495c5f59d768b21afd2b97fb65e1a6aa4d6ee2530179866088b6dac2a0bafadd9d2b567499aa624351c0ee895c56bf29aecb68b3b294760526a8881f3f014effb)
(br 160
(pk 8 30 0x5f98cdd6da4e95e63b5daad4df49aa6f95483163d2b367ea30ecc3be115ee08fa7c39324d0ce73cd4cfa44b24f6af8a6bb7d223218721ca995a21a5411e974bc5c88c965d94d6c6dfa58863b464da34021380a4f09856c535cc82ad0b61c8131349ba823b5349bfa374777f9d296fc2f84c3049f8aa52d9c171ba904294999e5f35a5589e571ba3c13c4b156dd5f8095632f0ab08bed4d3bf3a2a9a4cf877bcd725f84b2b9d2372b5e6c7460d1ba8ec964692237478fea62a86674bff48a631d2cef7f5f4ed28ca6b3b69e9139a5e6025f69ca3fa77ebc6169e0b6d7efa4753e97f109ce099899dbb17d6c5cc62be861dff4462abe8a6a57d28b5ecb7c62e50db6371d42f04b972fe29ad8bf76f32b57b9aaafa576d396c9f88c425c889d8644362931fd27b4d525)
(br 177
(pk 5 20 0xd9fbd5e177995f462be2715f79c5e15c128da22195442c755adc3f9b5896e86ed7701)
(pk 9 28 0x82863b156bd56cb97d8def51c4e51f69ce8b5e85b1da8cbfb3a8ef3b2f5e9de8b016d7bc4e411fd0407bf7d84b0aab920a7e4169af31d1c469de57b44a35f1ecd54320edf108dd853236e299787f314dd0d7b1585d8c43a3af4a5da7d7d9a4b6bb158a8866e173d84a696a38eafb395794b7b87b1c8957c39fa534b1ad7ef104a865b2221b9ce36e19ea6a523e8e714d1d4bf560ad4cbce3474220a98ed6ff26d2bf8fd233c738ac07144fce8a57c4ff68be4e71a506e9b3a33c096725530e7c53a94243bb294b657d0a7788c4abb2f284d2232255db8f0d4cb676070ec430141535d8957e237d17a3778dbba293ce3a6a39b6ca9584be2ffa4676ac22ce8321bb9d79d428bab2f06a864ebce24e5f8151c6eff446019de01da45afd6704d971396cec6bc1433544155a99295e0e286aeec2f114ef2b4bee225fa534af0897bec76c515add7633fe9a3621bbb443a11114c6d19430d6be116dce9648cfed1c820e416d5f9545f7169dce55a08baf657142338c417d026d9de3b1aa62ed889a4fad3b4420b169edc359ce3b3debb23f49f34637c7)))))
(br 91
(br 133
(pk 8 29 0xf441df94e5185db41767b5d131dcc6bc0bc17a8eedf1163d92bd7ca35dffec3b482bef38aacfd46b38689547459be1edbc1bb7f5839176ba9d78d54eb17bb2c8f50c1e8bb10a7d6625f4efffe9420b7f58e486d720e32f8ea73a26c773e71ab14bf86da5f712b3aca86feb069b834acd2f39062d673131d78bf46c706baec8a9476e379dd57422f9bceb3d06d7b8bf8a53d8f0ad4ef21988f5762349d297c441ca10b99e41528097ccf2a8cf1cdac9f24fc73553bc63e241c76f19efe33cdf5675b8c780e667c12ecdeeba5c6ab370eb8ac39658d6754e7f31d7d1e54e3d2ea034a7125db3191e6bb7694a55f2987b563aa2f27adef6316959d5ec7b33db6b2d1)
(pk 9 38 0x31cfbd6da072f94396c32af33c8a5d9d636d67d374fb928cf759b872eea398be279f7621197dfca9a25ae94eaa9789768778a84f37d7c9f1b82953d8ec5345e42ed34be54baf79e97dc2797533cfe9de899a2c50a8d712b5ec04cc5f7013fd59a26f1bede9bcc6f63d1bff31d5c0f3b5d613f4cddb669fdcc49a1bcbba78e2b2bda2a379a095dffe31e86b3af0df5f4ad3038afd3345e682bb1e950fe5576fb988a16fa5111dca583d652976fe073ff371efd4af1dcd112d185b2a5634faca16f1e8dde668895076c5c9b4c6edeaa303ab4a33aeee5c894d53adba52ed2a5a4eb071aafa9d7778c2ac5571767b50975e6a33adbd673f9a25f2d8f6dcd308dac625339cd126e31b847d40e0390e79e855efa7595c6eb73d21a692ef496f7a8d279bb7bbd0a7b454a7637a9b7c568252bfbccae338f4772976c3e27da637b21e4b59f4ec0e1cd47519424a24b6faf44cba83b6fc65189e51f8af7a61c58e4b31d361c6f6351d6b7fe63a30a8dd4130619db698ad65bd301738324a89c9beef3277c11be33afc8af2e22aa8e1a62f5aa7a534ec855b5fcc6aedb1e8b8a5d703a8cd74e63d8f))
(pk 7 25 0x6e99bc8a2ffb4c8afd0681374da74696f669e351afcc67710da4d1086135f027ea5b0ee30d0ed5697bb714a325d34b3acb8096deab71bdeb6b3b05f7cab7f0bff4a2f5bc134c3e6d25))))))
(br 117
(br 167
(br 174
(br 165
(pk 6 18 0x1d18baada2cd7603e7cfeb765cdb065631575ec61dbce7075b55a45b7c1c1d0399c440ee518f4fe2761184b5ec779a53db69d14f1c8ee1)
(pk 9 29 0x185d1755fc55f72e84b745d6a49e92981fb465641a1856534502cb09e1740a48b83b7b93a0eaacaf56d91ff8806f610a9eeaafea4b228aabb19be10bfa4b81d35adeadd17dcae2a04bacb3749d7109efb1ee1adaea79737f76ceb4eb4c419c754c33ea83b7a796291fcdc2b7a4635e2a6dfd82ce9e3550c53e0c3f5b665b545515573081de044dd40ec5a0cba4321084ed7ae26d9ee3cd3d5e2f64384eb5eb358762b90fd8869ad5e0778ae7f1dd68cacad68720d4ca321ca7b0e3f9b8fe86af08cce7912f3a0e59ff744745525a976bbd5d6b0becfb9af7cb76157b7cba011d7d9d57f1ee67ed056ddd6b8b2db7fa3d48a42bf47ba97296d99bf1673b6b88439703abd7319f908423b7be517797370f0d08fe91996ddb93c9fca7c90ed7466ddabc39b7632b4a6bd8d2bd25b67fe23fae66cc235e05edc3556537ab7f37ad16f25f77b9765e1ffec34b7eb684013b4eb78d77dcdea332fd9fd8c724ea9792c8972ffa4ba49b48b19d84a5fec749d7dc8a04b980eaff80b3f7f0bf136b747901f5022f4c91990765b49d558747524b7d3c7de10da1a5))
(br 166
(pk 8 25 0x18728774abdbad32f9506bde13293b6c9d38f5a0dda3fb6838447596e908cbd24c26e5d3423edd2528d50a98cb962b5262aa0e94213351810347647b98fe3776d5821fe9968c4eda534d675b5251d0956babdba88a596658eef886e2ca92a5295399959f813c906532737f24dbe0e3fd18934565cd2953a24c6ed09d3cd281c5566a8f73c536dd6b684ea629a4bedf234cdbdd4229e76bddb6273da7913be45f84bdc353ade668666fdb321108726ca332745ffd03843b5965350a64058855187a503b7c866f4c93ba7)
(br 178
(pk 9 23 0x155755ea73f265ba194cfba50a83a8e83366a3ef94a52fde102f277b8c7064980c966b08cefeaf60ddeab73e74b5baf4e7bdca789d859a49bddbca50137b369d0f683277e92f41745eb452b7bedb9d08d295f4842463a0e83a0749fe4bd835ed47fa5ae11be90b3218dc567d2f233af64e78a4503a0293b35be528e029ad4ab713b78024601155ffec03ea1108c2ecae7d5612cd53edbc1558303a8f2627311aacfb92dc4568e94cfb4506b7b2adf3a30c464538fd255d2efb37a9ea54edd8727b15b1caa453c99e136460dfe94aeb32e927ad651153a295acc292ed3e49a394aa17cb540a60c2adeeacc8fb94e2980b669d6fb1c4e6261c6edcc6b82f4a9d6fa84a173e27388113b4f07f6fd9b0e461fdbd4ad74966988aa378150e7a94e0cca3a1bd7beccfba54909e1dc51472ef6f13a0c279120d7b53d9a94e1a7599bcf2a3855338889d71fe83afe15697e933)
(pk 9 26 0x195fc3a61e2eb5f273984ec8c83d9986f74901c4e34f3d086741badf51fdd6a95f2d9a2833e5b733acfe8e75a33fd205f2a8e27039438f7b92ec9d79deafb5bb78bb33a0c33d1d7b28f9d7ab4e1d89cd54a50749df4bad53e0cbb1a0e529424fe70ce674e71daed4795a7b710c7919e0df261d4766e4c1199dbedb13bad6f02e42a7a74888319fc19ce6aa39f3a44341db320cbc23761aa83ef855d399a1d68753c0712d67e929e9d24edcdea1ab1066da741e64830b94728e4417bb3c821a5712b9cecba49bd0dbe13ed89db709e4c5cc4e10b1cb90d04de75fadb23ce82fea9933dac03a0fe9508bccedda95a74999a86c4fb2ec756ef5594978643020ffb62a435488c08052586a4d8a23eb4e8b6c4633be525b09797b24eda74cacb26c21fb0ffa71ff088d9cd8e3390d965bee6f96f8e99435274222c8b6102931d5b8ce4fb2c86ce9389f2edfc611d02220840476d669d95f633bc8fecaceaad0610e7e4fae4d3eb847f71e181f91fd95be2127087737ad28d3aee4b3aab54e7f631382fc4aeca69ed6a53ada5cdffb275bc274fe426f41be46ec6a552e5bf5ae2db4553))))
(br 177
(br 118
(pk 8 27 0x66c85064d2dbee6753c14cf629f721519bca6e269d720be6cb99fc3161adc929f4b94b9390602e696c054715593c989941edfad1b6cbc5e724b8b26aa75addd57752ffd2bea41345cde4307d777dd06437b8bdcb7958c4f4a32c1976bf425916f15763da8d4f5dceb5bd8d16a95090e29f9d10e5b16f36796882b13715e710eeab0dd14a4547a4b6f23cd28bec552abc2e83bc9fa52ae49cc790a753cd20221cd1198af88adc2650794d0a68afaca4ed84de22fd2d08be68e328cdb49158538b458a9df771c4ac0bb68b04b5c856c38f2d161055af03a7ef3b37e91d0aea5f8bad5dc42a798a836b5e732e3775269fddb1ed359c62d64554aa945)
(br 96
(pk 8 25 0x3abb53cb6dc8ecd145b09079a537a9bd5668b5df499e4779e9ca36e0f89c7144d2a45e31d20db404bbd6594d151e483ab604b832e65b1feec1f11a98dd0179df736fa91694eb40653477aab239518ddf74915a79bcda5f248e5f7a57108e8d64dea21405da5679ca50f9269e9f15a490faecdefa49f6e444a3ed4c92734939b1703e0ae3b194f30ed376528e166f253e0c37711d04bcd074ac5f53125d7cdef57f0a0e89b369b88bc30771de715a0d9a997dd87fb28e2a515963a95334261548bc7654ad89f54b36ddf494a4e6d813383b2f9870b8a8a5a38a3b4b6ad0eece1d95a48ff9a14d127d5253af)
(br 217
(br 146
(pk 6 19 0x9321b09a5471781d76a92ecda553bc46b7a14596b83011bd44b5813cd572d65166939f6da14225b17b8bce5f30939868414020e49ed24ea45ca1d3807d984e7ba2fe9)
(pk 9 28 0x2e542db4ab23694dfc744386f74b1d5cbb3f952bce3420a534eb55ecf1078446a51d404542305256bb01ece1553c3aeb5e710a18c2552f17d8402138b0bead0b315972bb59c0e75a55289a2ab6e45eb60df72ae0523f8aa2c5e0751f097d675dbc8c2054ccd029c2de0e97c034a6f17b83d9dd6b1bee8b10d4cb7cd31e0faa2689afe0e957d6f9df60999ade0d6f25bdd9f6b3ade294f013ed7bc18beb6d50a38c18876d113f9c474136699eb26cc1300c1add7bb08fead344c2de3456d8c838b66854ccef127ad2dabccfb1bee2750e9c2df660ff49b9bf5f497cb6cff80a4d56b23a4f972371baae2fd1d2ba496ce45467c56bf9bd24b9a563184775c1df3839c2ba9e709996647f584429df9d3281498e37eaf9bd33f669cde3cab926946f536bb8f44029345b34a7f72647b81337a67085fb36336a98be274cabe2c3ae6a8dacc579c30e483eaf34ba4f2ab02f45b44e15fe96c92cf88b2339273548bfc4fbe138b0ba2feeb9269e0e8283aa25b53dd68b394140e2e45e2814ac9cdf7571b8ab1863b257538e9c519df9b))
(br 184
(pk 8 21 0x16d6e8b02c42855ceadc33c9888b81dc409ed335949c275f548de1f0e7c8e840a3b13fabe9284430bd68a9fb508c6dc0e2f27c2e15cdbe975b4f0b72516a15b945d6aa4a6c76d8ae0ceb42b4227d3850a04d16d2181cbe04c477769c2aa31e20295a899a5f2194596fd18aea4597d8cfecd13944ba973039d947345b4bef23f85ec57efd2494d6b7eb4237d2cf98a51cd88323a11d)
(br 74
(pk 8 24 0x3090615677aadc134c83bb91fc0e6feb40aaf5f0281fce0772add273662adc15a39b41ac8ac42c70e9aa0717b0b4efa5675b912948604cd4f861c28b99a833386709662ee684cda9e5b0f9d56697cd127c2ef0cad49889feac0a6221a77e57abe969cc76f2fa64a7d933c629f3fb1a8457053394f19daea1a50ce172718657eb42757e6c17876056ecd085b8784bea7997ad04cb615423a310747fc262dc32fa941f01d5c0fad80bad53c2bc349888b6d1ab229088ab57052b5e18bd16696133c43d782ea9025910eaba78dcfec6a10afb931639fcbe0b0653c22c694833385b62a3b7251fad15c8a64be05cd814dc22d13fdbab3)
(pk 9 26 0xafa382e76a921843ce9a45ebb99e4feb8143e0bd583bf0d16be31a1528a2920a4352b5c08db33abd9b7d20a4fc18fe5f0ef364fa0c87d68c49f592b8dd56eb59ba79b45ecd95ec256a199bf0c150b249de13145b7ce2bd0cbf168661de70d63a8297c9a099ff3a419e711a77a1e69166d0ade3459df51840e16f715ece38f9ea4670297255f5a5f077699ec64fbec5f2a66fa8bede227f4cdb83af39fc9f0cfb7e902a4d6757b345c1d3fab6d982815bccbb61d2e4f68df6e28e136d49b363ff11daf8b7e722d7badcca14befe88cbc219936fd2107ebfd67e9fdf3852abf64292997de94cab2379d43dde7dab7637dd321751b584375bc56e1557af99736ab02d933588befe2ffd249334556cce2dd283b0a2e28ec32db19753aa6f5926b5ce9775634904d25d16b75dfedf72af6ed6acc62055b1daf7548143f48453f0d9b6d0f89dbac7))))))
(br 187
(br 174
(br 112
(pk 8 29 0xdc8e81c46508643a2f779dc97b2b043ee48cc55fa5b2298707c4486b2dc909b91ff10c2928fee10de69f94fb159d4dce33ef6b3281df73cb1d58fb973ae50d2e3ae38437937ce87fc14bcece6217750d35a451edb9595ddae6562d3c56bdbee5d56b1d4673b074f2cafa48a62a7b3f2a6e463d3c32761ddee515acdc99c43796f328c5ba5deb58dc62f21ec648a629501cd15d45cb7aaf6c10a77e38766732e2b31d10b10c72e1197ed9cd9a6fa7996c867db06d08c73bb58b876fb9554a35ec871563228adb6a15dcc75c906f2347e9cb0f2396383ea5c21193fb8433f128f5c3d22e8b940fded56611556cba86af77dc6f9b)
(br 125
(pk 7 19 0x5d3add77aaee6d5f3699c568ceda7a5d5175182a56a20865495a244cba926628ad9e7ad3e88719944542aba68aac51c24e65d5776b8e83abcd3cab370e961917884a531d486ea8871db08ddf75ddaf7b)
(br 73
(pk 9 24 0x53368a28633f835fbd2c3ad183e450e9771dc54f658ab5c9d0b82e5bbd8971a3d51589d2ea298fb903f4615d589670c86fb8a9f7512d69d6db3a4545384f0ad75143b445b1fcdc999438e6eb9c5b3b36929d40eb14e19d663a96db6a7f12cf54e25b0edee02912c514a74278ea42559459cc43af71551b1fb04b6d28a7e90d548a55565b07568a8c6ea1fb75a0a4eb544ab638b8421d5cfb628dac515d4931331d924fd21c9276c73b6afa4b310e46e765b097e96331a8bad1d28db63779f4e35ee37229441f2757e96d2788d10748a2b2df151e5ab4a324bedae7a5a292d8a0ef54da5621c68d91735d075257785c491dfa4db2ff1175143a4aa74a2670a9f64aa35e9b57253de48a63e330a75b624b338b833d68fbc73caf721ad637632e54bf131cfbc97f175c72c375598f2772de3c82f426592b6db5f4957d51d486688dcdf7b)
(br 216
(pk 8 20 0x2f63ca92372eb88ea75bb63de047531af89564b3d53aaab1d0a98ad83a639563510ac70c322e3b1d755c48a5adc45d56715b7ddae7f6d83ead2cb5ef7fb01db7e91b6beb396025e36dbced3aadb9612df54d39d4cbf48dd24a22a492ed7c55b492b6612f173fa41f4182b76c4cb960edeeadce60e9f70cf8fd24e9875df66dca154524909956c457a56492cfe2e1998e32450bf54a267094db108ad88dcb96e5f71d4877b)
(br 99
(pk 8 20 0x62c31e7ee5d2d9977df28f3b67dc2a4ea8b6fec1dab24f6f0cf639d261e51bc4a2ac7f7329bef7bd0563a5de373790df73ee3725a32f7b2e3f4d1d886b69d9ae261c79c711ad6227d23479025f59378b8dbfbe5994a656b1c7b28755becbddb0a686be2b6c8be752acac6e37405c7e936dbdfc2b559e90ab7acd3c3fe5299bc56a78cdf6ab2d659ab63fb97a2797317deb7baf6e3b9)
(pk 9 29 0x1f67ddb67f1f709d43aae83a278bdf486eba8fab984654eac529baa2b039fc2597351acbe95ad3a7d25d45cdb36d3d6b6f0651419c6017ae518d94746ff9977ddb5fa12fa98cf38e85e9e0e94cde2609e1b8752a7b6562a8d9a625d5081ef4cb7b0323ad75e8ecbac62aab37f5a2e8fe0ed1946bb957b59cb2d61744d7b2d7fd1dbeeca3799d44bdb18dc2b2acb0edee7104bdb01fe97dc672897ade05c8c0e91bfb1498b19d5b233935d09897db1b55b5609e543383e538b6c1f33cfec755b1bad31a895994a67bc754f0b8af5c7ae537b8dee05768855aeb4cac76f298cb6f32ebe3a84b2e4c5b912918be562b59ad38eabddae1d67331a315a07f69b9b506a3f38db9ccceb6ab454442585ca66f15bf8bddd6b68a9d5caad7b7515a9ecd071471d63ad6fba9e3ab2c576475bd563299bc56d71d54f7dd3a075fc7610e3f8eeb9ae7b5969c192f9bc72f3b4f7b85575c4ce6337957946751696146420b92e52756556d72e4756e5f7bd8ff83aeb5b4a62d6a66892b340e07fcea762897cdebd8ad9fb1b2ae8f34f01c6fc4f3e3879cb966d12dee0ab1f5d7b2118f1c752e66b43))))))
(br 176
(pk 9 28 0x5f69b308db64cd15189fcfd5a04be283448c2e2529b6ab77210c46eb3ce82a759ed9919fe57f10c30eeb334919ebfd0d49a53b6d7c99288398db963946ae5f318b8cc750ae498fb61d8dc678a719de31f3adb4ef7f1fef73681cfa5461ca2dac4172b8ac7599fb0fb9556feb2c8663af8a61492714dbf6688cac62ec73a53bc868351bd892f1c4fbe88755945f66397c2590d26517da8f88c3ab8fb3b5dc4a65cb688ceb0fb417cec354d2532da9312b188717069978e68bed6c5753db42e6e97514e8ef10e3922b189dd6becf61771c7b492a17e4b253ed2ddacda995189d9668dee31df5f6b598eb7b96f17cca5f074ede7419872305d8b8a8c68dec6291af47b2ea881dcdb5c34d2bf4beda30c5df6a19215fb84611afbf84fea3fcef2ec1792fb51a77bd64c7fdb285b4b6de65378cd7b491127c7b4995d07b9339246713e4a21344a29496de75ddaefbe6c5f7f7cb6cc5322b2a19e778676f1d675619d7536e26bd8dfc5d68d1a796bc69d)
(br 160
(pk 6 27 0x2eda7d5d93ec2f79a5766a91251d9f48e8de928b55ee423ea85995a8339c256da9af70ac99275c5334ec6f42321094255ffb1f7d4834314d5cb6cb)
(br 171
(pk 8 22 0xca144b646c5fd593f83abe1197887461a21e9ce263562ce4486dade05ea6de1877390c4356847b506bb5f418d0eb09a5972accd476e6ee39e8cb61195c355bed4f28a6c45333db5ef19a8976b7510ffa07d5f1c51316d9de37af8572a99870876962f8ea8e10ff46ff92d988bfb42aca92e4c179de5ba8f96f3c87565f7511954ca2ae3a53bd259f466c537d19c74e6719462e53f9e5b662f5ad3978ff77711f4744310fad15b0afa9aca8f2c6d33d765f1799)
(pk 9 28 0x3a43a474c907788adae4fa9ebd2356b147fdcc748b9499ba25025eecc48c49cdee79ccd98e9cd9a4e719a8e5f12c191579336e29d064c58e45014331a4b276f613a68e2874ce05d7a6727486de638bbc77cd3c6517cd9247b2a7dc58d1833eee2fb6337a7411e6d8afb2fa0f5cc637b297df655c54cc62aa7995d2a34ca0d9e38e6d6c0ba9b89a3a7056ad36e3b4e556d8feed1f3324649b6b735341a8d887c31da68a8e311d19d7a434181e7781d8563a6763b1867bd5ed9d51c5502e4a8305caaf84ade2893aad4f22bb0384a12aec5679cb82e33d49a44ea3844de2b0962351d765f930aeac5f688cfa78543a3492db6cb7a49b8838f219cfe3a2ac6bb22a9e7b069ef33e3edfa436cd792c63b71f9654e9b40aa54cf51cbe674e943a4b1d89d760ffd25d13bf67d38e8303ec46b92a1af7d40b87cb6f93d2a3593e59b224319d5c94ff2baa3654181cfe2acd9e992652e8b833db1d9fcf29486457c443a9704abf4f15547314ef0f84f5ee4513bad0ee59868379d658cde298d2229b5453a908af78453689c4eadb097edea29abaf443a799bbb2b4ca53622a8eccf658ce077d)))))
(br 182
(br 115
(br 174
(pk 8 27 0x3294b41b72792b44542fbb32f81d6b51cc4713bfb14acafb50945f485358e8a85f4bd16bd0cb6c288bfde3f92a94caa5338a3474975ddd69883bc70c397bf9f74a5d03a2c84435f054ced12d683576de1173b381acdb88ed47bb0aa897d676d98752ad9842cc2f8350b6668b9c79112e65c2bbbf83757558e5759dae8351da7096db338ffc4358672b31d447f11b2f5a59c1c12c4abe15a97ce118be2a25859ace214317d762379d3bd6c832fb097625b443341910dcd152af4681)
(pk 9 27 0x194fefaa5355475d894c4f7dadb46d5b67cc335a4cd10cff257b9cf7b9f1a40eb5a4d5fe71878b19f2bf09d8fe5e6d65812d643017ca855e2522459b6515b145f5f261c324e6652f0d09b688f67545694276a94b42289a25657b2c08673444a5afed5ef3a4c048ba4f3b88cd94568ef5e997ecfb5f6db70d6b31156cb5ea53ebf9e7f91fd85f62b10886e92ed89468415cb71114779398f61a5fa3b3f88d29a2715766c56517cbc8c4a222f91579cf7b45b61a191ef1ccfd5ea12735ba8b61aab038ec4352fdaf51655a85a468c7783464a15124b8b6f1c7d28a59ff33d9b5ac768b5eb70f2916b9bad2bca57ff9dcc5108d5eb67908cf683db8a578fee23eaef1df3560d5de578d601f39c49b498bf4a6794b961fc46ad762579ed652a184f31da250a94cfa714410d295c56db113550784b6ce8875e2188947e4cd688e945c987fcb12810ce55bf95f95d6b36f7894bcda5781509a2d22db89a41c68e3cef))
(br 160
(pk 8 24 0x24e502bb3749d09ecd5b6cdf722b0b8a4b99a056397c456df72e4c417af5126b01d7092fe26de1b7262932f895966b09e4561db02e4a6eb8bc31ee3211985064f92aecdbd39b686cd988bed24a46f5f5b658bf9afa028c38b8ce8327e5f348bda77d3b014958ccf9f667ecb02cbb66dc94994423af2bdb7e184e90b4e7d698b18e7f31e0c67ce9445b5f4980fa8a219c225f178dd8dbacb6dab865d5a75dbe8a35e4e34a6b2da4dea2751c4bb4129130e6aaccd33bdebb2e6af176de924e9f5538779a899f6bae89e7e2171aaa2ad8b6279f6a50097fd58a1192275730dfc305c8c5faf02e9f5ccd11ed138d)
(br 178
(pk 7 20 0x24f18692628fcb355211d08c4f72a65345aa7ca85c4c43e4907f6c6dfad58a34731e778a93384a354b9a2fb219452619daade66cdc54957f0a9e4e2de33dfd899e0a5d527c9fa6f3c8469f885474ef1fcce2895748df5637998c41bc4a1338b8a2f9f5a5366f913808f9c751549884f42afbd)
(br 79
(pk 8 31 0x64ce22fb795788ce979da7791dbe4c4cf0c85c3ca698e524e6c920b3a14f95e8a4a47317fee6e80af2a219c664e21f5a49d7075339baeb49f57b5caca89f61c1727cfafb0ce150b9ddb055f433dd98abc1f71c622944c2d1655d8389f1d59b3717cdf9cc1a0a69d3f56830f2492a19ccc8ac2b621630cc9c6ffb187ab1d39493af4a199f65455fd8d4ef7c856840598d17655d87cbdb291456f390cd13dc6e83c731dd6814a1c7831d24a4f81d9a5299c0add06938a3f2afbd38894cd894e7712d9a567cd0d7ca0c5fa116d4ffa7789b3cb4e9ac358df2024e31c2978df5241b4f5e0c8bfb6a10f803d6f9cf93c8eda265a5cb)
(pk 9 26 0x294949b9357b66d8e3360b955ccf2957a8a75b965f16c4f2974ebb876d10db198554a53fd9f6b6eb44e2f6d851d9a44ecd90ccdcb1ed775281f5b38f5a3a6bd7b5eb4efa7dfdcfb6deb8cd87c4a0acd24d730ac58b75e37908e994854afd6c92f4fe4fb1c9dea5cb3ec04155292a1571955e4c27bd866db68915a7831966f7d459736d85c7d455784f1f41f7cb365cce968bad5089fcec319a1f49428cfad9a5f20f8fb9b03f523379daf33c9f75ac34e82a756f6fb33c9f5295d86c2f92d8c3af29685441a194bae6dd2175d86b3aaf07508ea3cb39b6d7b63674de0abe5ed9e14b317d4ef458fb9aa5df77178661108dc6be41b42739960c0a011aae3e938e705d8816ecbe073443e378ae154462576dfd927367d95c705c6f654f8842a169415fb4908bed242b18baa28ac02c457a6a75942e4963899d6f10178847ce1ff13988de941722b3c2b9b7fab)))))
(br 197
(br 174
(br 136
(pk 7 21 0x3ad37bcea530cb94585646070b87521c8605671d5035ff67deb956a54e907760f916b984667e1f1a1583e6f5d13b971cd7aefd88765d9cc5dab18d77ad18838bbd53adc535a2fee46f1b9ec2b378b8defba302cf2bce2bcb08312df7955c432fa75f4a50ea2bfb19b88866e611378b5c6eae2fe31d0dc57ca4ed9)
(br 71
(pk 4 10 0xd07df62b2eb2d166f7d20251)
(pk 9 33 0x2893a1a2cea3aeebb0b32d79a739086af651631c8fabaf3b88b98e4207173105ebdb90a9d470c2de748ccb4b96b7a42abf9e76b315f5c21ecaf637631956e945ad6de76bae8558d954739c6e43096696d7344be7bfd855e4bda2de77d2f50966b3717d85409f6ac5b612195d4b86a95ae1945b8ae6cb9b33080fbcc66f3d55ace8b8bf9a5130bcace2245dd9ef5b25196c9bcc6a57f2bb1d16b9336669096f2ce8bec4a57ad88bce2f98b6615ffa444a045f2d9ee8b0d9e68dc265b637112dd8aec65d6b9786e5b36637f3e3479713f864ba0cfec2e61d2b5c7d79d6b57af70c8bcf7634e63ec685f7dfe8bd7baea19d732ecfabb8e404be6cc958fe90853b7532e6875c86e61eed5a3dead55b1d47596ccd66795ee63d50ceeef1af4ab98ab212b17286af2be11d03a618ad944621cba0bf47882e66714528ac8b66e652a00ecd85675c0877d118897d14861d55bd71f5a38d28c2fe108167e0a443984ce07219a263e6aeca2fa456884057baecdcbe22110feadc364617feb4ab7d2eb4ac2b5cc757b3ef184d5ee63946225ab84bea75a8b061a203f623639165b9de5ccbdf66c67d8d3e847c41a5baf05d74697061f)))
(br 176
(pk 9 30 0x2286071bc5b53cad35a2a947b926e555ab8e75f06b88b8fbc65f79c424f96d8861e52e93ef3bef5c579910c6381d0e9eab6ba64dc21cae75084dcabdac57bd84a662b81cba992f868df362adbd3a3ef1c93cdabc5fb58946f4f9f6d12a636bbedfc55d3d062af2ad6cbbe4cf9735b17d3a5aceaf381c57151993e1afbd710d28de35533e5cd6df4b2e830cf9374afb974328b5ed8c4e670ccdec6fb1b8b6ae1b9f6aceb60c17a539d44688dee221d6b7d3fbee83150d2ba9547579941de75ec67cb055948c74d7888679319aaca23471c72cdb887fcc44385ce71134a4d5e46b5aad94cbc793c4a30be96d0caf1a653f98868ceabdc94a6895c6edcaad956b12bfb9f8af43a3aecc5118384a5b3499f3ef1466be08abd96a57f03bcfb1c75629749cc662b151b98fd12bfd238bee304b21b1cbebbf91d)
(pk 8 26 0x14f6b8689d8b1c4af50f96b4188d7bdacdd7f1d51aa4a2333fa344671fbaf2bec81c621f17dfd54af7156b914557d8bec434878e2fe6c0ba8dec620face2321fc8d267d9f8bd9b2f7b58f728a8ec2bd886de55fcb1c0e9a6894a09dff899c513ec68df6b7c90cbe4a445f21bfa6f0d35425b72371870e9aaa86377f5917f36cfd9d08b5e46016789422d1638ce077aad823af7d2fa57e59f68bbb)))
(br 171
(pk 8 24 0x19db69f3f7d3cbfa220512d7c749f28f1412ec82ccfff675a43822b62131d4b0b360c668ebe5b625310962bda1d446d3b15f6cfc56545f2ef353bcce41dec6e2faa5c57b1bb4f26f38fa7388466bee55ec93c5f266ad817ad2cf5e5d88bad1770978559721ccdf382ce4c4ede35f2e6bc186bceae65089f59f8bebb16dcfc9717bf8a84fe7094fbae6f2b9b45f5b67ec932ef384c3ed6e4b6d49b3484257d96576455f520fba966bd292e61b2fef6ba4de713974422a5ef4bb2fdc5f2ecbd8833d4bcff34a04c54921d52b1888a8567e1ad26251bcce19d726d152db37e45b9de24dd8af88b75e19d3bcd55ec4aa56215beec99a0aa55751)
(br 113
(pk 2 1 0x5727d7)
(br 176
(pk 9 30 0xb6467d296cea8e16d9d28918157fec5b0a4638284c4b3738a02ad9ce617f6e44aeb5bcc40e37911bcd556884a68852969316d3f469ef8b0156daeb5a2cfe696d98b9e748475b8409850a56f236282a8e5cca2bb109a2b693cb856e133ab69339d97830ad61459a5b72bb296461a22d98849c16eec749384b0d62bee3783b27ee4cda89181c23226251f699c34709b57c4e12c4abf444c54a5110b2ffd04ebb09f693a4637afb36226273a2dfdf91186b288a5f45bbd36d9f75a9305154f7a8bee4fc92e7bbe57b8b6b9888ba1a67df293212963eff5b31737f4e979732f167db9c4fb982e6fb3eb6c2b3ce84c7dcb4975ee1fa1a463fee4dce2ad9a5b666cf2e3fb9d165ee1a5127026251558adb459acd9734b345061474b17f40fe716cce91cef08493dcb3662253fad610a0f3a66d3a2b454d66ce894d7f3e5c7f0ffc694aeb3b6d9f0cb9bca91a9425af94f6de597b8ddb5b9c93f23a576a55120c2aa228deb2fadf5)
(br 174
(pk 9 28 0x24b80a2d7ebcefba50167ece8557d762e6de52f9c457ea4ba2d97f7855369199fc1aecdebf5e7112f81de53cbc03bd9728fa9b4be22f5738fee17a97db37bc945c977c91ef5e96d3e12897cdefa17deb8468d7c25f69c55672e4daad248d66cde06b792986eda21ef5fc21a61026f79fad0441c842507e8389639ca53dfc4e75df0b3f3dfb33d57d16611a41909730944b1117dee33784fe38fbf69ce37af8bd7e8884b79dd6885dde3cead15a04e9425f5147ce61af2f4bcfb68ae4a55e8d32e03d789669c6109b724661c4aeb5bc56bcec3294affb451453a0aa8ae6528941fed6b9cfc421af39bc9d173f6dca8cd12fdee4d67f1c874937b94a1d1a2889e01d70aa95a2114a75d6b88bf95841cdeabccb6b1e69e495d596b25eab847d1187a508d865e8d3797973f7935b2c688eed8d167ebb51b3adc8a9bc51c2eb4beeef5b)
(pk 9 29 0xbdd65fd237bcc39b7b7501114ed336423366f470df859b5f458de5e31f1528aacd49e717cd549e2f88fde3d205473888dbd676fc8de2b8e66cfea9618336ad68b61549445e61c9c026ddadf2accc53edbd3be8c2b3a36233f0e96c258fede67d78ab492494f9378ad8efb1a31dbc67d6b30efe8bc359b2e78a65ea45541bce257d1e730fb493a361295bc9309767e2bd1c6ffb19b01233bccf19c6925590f6ad3e44b1a5a2c71fcc3dacf7b54fa19677b3a6a89c888a506c2a388d8ba40cdea974e1ba2ac6db15b1c4fb41fa671be778872b367ea351d7acba0caefb315afd40aa459b8308d3cc5162549b4e6795a12c6761345b53bc341c9354ea56bed656db8ad98a8e36b7de8bc4e2e8d458a38435caed5eb09a45ebe6d378bc566889dd6b2b6cc5e90a9bd969e21cda3acba0d9fb4efb5ac0f76cb))))))))))
(br 167
(br 112
(br 115
(pk 8 24 0x11fc68d8e2bd4bca51dee6e4cfae2737db29d84f1ecaf6317318bff96dc01de39d73731d938bec72ca0cf857b2f77a1096f5742fb49be4e255ddd25864c366c737fae087d73774989728cbdbd3ae4e667fd5526ab35a3daee5d435658f8a67ecac503b1d292a7dadcc56b6fa4d7b1162986cd9ad5dc72ca1495670cfb65990159a21015ed7715a3c56fd85f261b2af7e928c51bbaa0986372fec9342bed2598e547b62eba6470df4d2e32b1cecbdaf5be053932f75771c3497ae997d3d16d904056eb59acc721adf48894cfa45302df35c84bfecd218042635a754109e3c80884c72977c6db0a0d60763e2c9)
(pk 9 27 0x55c9138e48ac75ba3fc374427935776336dea8f225cb9b1def51aee0ef95057bdec375ce2bdf12e18bee1a4e2e7de973286d78bdebadc2786552eaa0a472fbb1462c96b4b7e214fffca2bef6e2b28ffb196f50532e2a5fe9b9cd19e8441a2df77b67ecbb66b70a713b1b64eb718a0f7bbd542af05ee8dd20eb87a4168d9cc047752c900e431c85b735ccbcb9a52ff6379b8e92a656ba7c2235f2a485c72976b90eee8ecbdf8ac9f7b68fa785ef725317a4b57e50ca0bed25ea29dedac05d272a84034a65bdc346db5f293813371f7af1335c87248eab589d42f20150e39f6277d202a93b04f429b7b22908cd3ba314149dbb358b4f2989ccfffbd966eb7f28bc6e991caa43422f75e7375ea8329a2d521b4abdafc9b9b18c9bfd7a808af628094c575c51eba69ba62d5de88c358835edcbedc5bc26deb5a9935c7adebef1b6c83cb63ac8438a2974b93728bdd726e6cc676fa527ad))
(br 102
(br 133
(pk 7 22 0x9cda17caeb4d7717a86b1dac325ed748215567f2f66e2a0286b0a9edcb3712ec56baa7650ba97111dfd87f29745355476bfdbd49f5ac1edfdf283b42e61a115175e58cfb413d1864f4a0ea823d26b8adf6a8c76176bbe4f2275ed33763dfb50b1d8c9adc9722a3dc4ebb85d1e6b4f241bd86b7c98fad6ba9815d6b1d6b5d91fb7a7)
(pk 9 31 0x54e2e82e21aca9e8493b4cbd3bfa3b1742faf50d295f3582fae3cb68bb437b8db6d923b77530d12e1d5398a55fed45d2e4900df856774152ea110e8f1d88f9c8f50af7b714b7bd5832459e5fdae1710ebb837e5247fe245c7aacf53ff9c0ced3fdb85bbf8c8286afdcb4c94a19c5c3fef3add56d74788d9ae3e18334bbec2e4c3aeca923bbed9bb4c7f254a38086addaecd0545afc44d752dfafb3fdee19c1487fd56caa3aa51e02769d3089a1eee57b85c131da672a94349d4f75a015bbd585ffb297b1acef77f4fe21c6e5dbcf4ac652a973726ff60cef741ca7dc97b463b77da744900c161655b95e376aede44153294ff52ab5dc469d04c723caef53b72fb974224d9b70443b1c7f41cafb3ecdc21c7a6958c147bb35846efbbdcbb975f725ed69cafcb1915f24775d95f95f624ebc7782b7a13ce1ee9d7f56ea1638ac66fb1bb18438ac8a223313b4ffb3f04f5c3ddae8fcacb2a1b88c04c3559aa3b8fb37dafb837fb5d0deecf3a695fb62251c90f2bb0a1acadcba79957b453938daffcdc54230a51e2c5e6d0dd98d5f0df71ab943be7e5c9973419270089ebc0b9632e0d09fd9314f4e5bbef19f647adbd))
(br 92
(br 115
(pk 9 29 0x24d4c930aa53f7a522f67fd6a4f1da52d73100d4e5d33f3d66cafbdb6e09b42904da9bd25919c86db421ee58cefc6ba085d60ed298cf7e4193d425f852cb19e68f7838ce274a4f49749fba294a7052dca85b6af3373f178ce6407013121abca6cbdf0ecaf8244829921b36ecaf1141a32097b921749aee39590f76f1463c9ca19d0718b0aee6734076befa8461c753fed133b766027b4febf03baadf0251a1907b93ec88457e5e33867ba54c19c52308a0adc04c2d687a13be7198b2442db0ce47684433838d663039d8bb3b116dbdfd23f879bd1e62db36104b2a9477e479d8ea3cbf813e95fadc7b8cc54fe3beb421c54e959756ac7f31de76ccbc409605f48edd500e559508ccce7128c0867db5ddb9559e956eb597ec2a7921a3302db591ee8f3f888edc4fa4f6087aca01d792c03bf846ac84ca49eb73675ae2bf508bc44a67d36e415ff0d285b79fa195dd778c3d18ec4447bc9369992712e26d9f953ae43d3b32eba4b6d977c6ab3e955b6ce19255f9b31e0996f7bd85)
(pk 9 30 0x52b86bdc465de8c661766f2906487a9f24df942da1ee51dfdb16f647faa4b0c82e8a0c58afeaecbc461abfbd85d25af70c9172c05ca936d558445c9ad7eb43c8b9b5b75f32b2f536ccb3f51914c473f62f7f6e931a86f71b726639952e1963f5a59c520b2a7cdbd700e99febd6acba6b97bb2667da655776208cef6bddd6a3f34cfd4ccb9bee879177cbba5ef68650433f865ee6493963b1c915d681117247a495d19fe93bafea78cda4ed578bd29dae3390ca60a228f2a651780826c558f7da4d767d9ed290091867ad3ad4d35c3574ca826665bdcf57daef24cbf48db2403d6bf98e8f052bddf480b2a4952f7012753cfb49db09c5ddbcb6295636f1c9f3e9748ce6b55e7d2cf9292c834601bdc4e8fbdde9f4aac8f0dd5272bed8d258654f1c914fe2aeb788792eefb458f66c8fbd36cc924ab2c075ed4fdb08b962a94a4f62b8af525fc7929f462a26d2591ff2cd9fd25b619d70555da46621ac4d828db9b236462933ff6786b039fcf27d244865320c2957aea322f28bd323bc69d))
(br 87
(br 109
(pk 9 29 0x47d0b15761cd4652e5dda7dc96a1fb628262f7c8ed7f7b03865ffa0af46e7dc672419c4f6c5186aee4af4074e1bdac37c60c950da66db3e64ded8d6b53ec889a84dde9adddca79df62e414975eed985cb5cd641aedd5529628eaeaa8c54169e44ffaaf0bac93699939a0b4eb2f785c6842325eb3ca3dcd99b311157af6508d2288bfd69c76a5c326eafdbebb29af49c196da9e37789d9789f6b2bdc2e670641bb57b879da17fb29fe736fcb36db4e99b05c5d429df605399b36c7d541336b917fc3371ead3c0a19d3de92bdb4ce661d3f540a92753d2ad36a0cce1d4db84e951d9f846677da9ed381eec3967ea36d7feca10bba82a103be49f89de9b23d2da448f0cd1b7e0d0abdcbb93ca91eba8168d64bf5ed42948a8864814c728d99d237039559c50dc0b1ef4844155fa72fc46cfd8ac2cdbe5a7eaa18e2558c2722fb2ff09c77c2a4247b10685f36151bed1f39b19d295585c398e59455be8f11926f813182fa7ea83dea9986aa42df7da85c4674797e8d11cd531d)
(br 179
(pk 8 25 0x7b17f5ef91d98d951e3a38692f7b0c843a8c0856afd25ef6d3b3f754ba37333f83aca545ed424454fe618649a2e0bb1d92af97dc770cafccf318b8cc058a4d27cba61aa70afdc9613cbd817bd8dd9768a9fd25f36076f57ebf49afb7f47ab266d5b4f37493ccdc963f524af5c48f02c68a47bed8f6c299b9af2fccc56f493d347b628f5a733fa30dc28325edf8ec04c789b4e344363627addb3429643ed97ac7262f4aa92cd57fe3da8c7ac5315db35b60aea93f4f110b88b2567ad)
(br 120
(pk 6 20 0xfe148f3f97a3d4c7dcbcfe0e01c74ce0538504dd513a7fc20e814fdd020390edb09e0e8aa3cfe22f563376f447def5a299b86f9bab1fc66460543)
(br 95
(pk 8 26 0x4797bbdc27b361967e3d2d9b36bdbaa861a4f037a170674617e88e8fe0a4ea4b518ce43c5076c8a7b9843b62e61d36dbc923c391d75a0b4211bbadb5e8cc673cbff496453fb362a0bd94f9d6af7c65effa13f7b3c8ce56bff55874c55333f66ca886cdd91d8a38f7743bd5932dddd52e619fdd6b36a785c54324e9e805659b2def7d7684b47b1dc46dc2a5807665ef731ee3a7c3308b8ec8fa7bad336bd909dd5ed34bdfee27515b66de31377cbd9397bea30f448afbb6ec84edb8f75ee7b9d1437a3b17a86c55ec760556885b3711d073937a8eeffc8adb37)
(pk 9 27 0xb9eb1bfb1f56f528c2b15ff984a321ccc0ed5c964795613c703b1f7a55e7e0740c92c85e843a7180eccab0e64d3cc6325f94c9fa231dcbfdf30852184e4d94f92197a8846edd53afe0d2f5d2c66eaed9fa2663fe91fc4662742baa91f279758e13692fefb13a2bad05ec291f565311811d2289cb9af76d50b7331ff5d6bd7ba286ac0a3fa3db989eac8f0a753d6446bb11eb3576b2ac42df921882a99137d0c74928afe8156b11bdc92bd9306b08edbe172290c777f4462709efbafdff8fe0464b25d076ee196f9ba63f74b3b37ddf23baf49d21e324f5a5e2497a3c8f03b60694f10e7f498fe9d0e47af23a217a8e9c60e4771dd697add0a71fc48f4514c17ba2753f560e999c76c865414c54bd7b1109f56bd53c9f0bb356b11bfabdd471dd5e435bb682fbdc97abadcd8bd5ec29be0d63fa1857c8eebb29810adee5ec3ad5e2bfa2b4148ceb7d4bdcd9f7b655c99d2ffccd807edc514a7bad9249e337)))))
(br 119
(pk 7 27 0x3dbe532cd7f56eab7d80e067d56efbdb496ab4c9094add5eeafdbbb33118661486644dbfa46dd7282fd53ede93a492f14cabfe497e7375135bed1945df4b6ef63c8ad2e4d32fa2e26589e6d6dc936ddc491afb5ec3fecaf78cd46798f36c7265a28ecdd57a4d901c04b35f4f)
(pk 9 32 0x495281ba5ff5da51b8f692d53baac7791eac92411fb1bba6f6fe953a4b153f9747a2fb41ba2e1ebcd2f74827952b1115ee2357b68eeb717bd3de9974611b219927f297ba2952414fdc78a8a9ef62f420ce67320f7baa5d268f518e1a49c9644f1f61ebcbcf8babfec71badc27a272556991c865dd2fcff53baa907fbb669d33d134e02db37525865dd0ba646e9a14b52f3a8c66cb67f24422f01375f4a6525bba8a5ed65963751a85b7770db9b934f0f4c5cda0808e5539151e199bb7a20ef4dc37bb97b4f65977b249528ecf202837b2957b4ce7e6d5285fe929e925e5edfd5e86793b6491b9fdb37bdff8f50532a50ddf8472db65d25dbe21a1ca47b69e4bfea785cfe2a374cbaa942a59fdbdc50d28bc542ea7af7237bbc278656e396da4b8087aa55efdd1b6856e3722fba393ff92e13d7b915bafa5d11bb7adf27126837b7d2173ff47d29072ca52710e13ca5db3f83877b6d9b934722aa7f11948a8f5fdeb6cad31638a85f246617591e9b653cb66a647dd947b3455ef0d519ba4d49e532e8dfba6d917d229e9dc7ad))))))
(br 112
(br 177
(br 118
(pk 5 24 0x4ecea6b07de745ba2fbadc1921754eb6ce6d29268aaeea7aa542bdcdedb6349)
(br 146
(pk 7 29 0x273921744c6ef3a5866d6b7458ee02ffc17dac9c355bfcc0e0b8516f1c92bbfda88acc4b8c30b8eef0cddcdaee66de41716f36191dc9ad6851f79385b51717d9c85b028d62d9eeab30df76cd4427bbb88ee4d018f9c6952728de7632a48bfd22d87c2710eb8467adb9aa0ac779951e718a742db)
(br 125
(pk 8 23 0x3c874acdf75ee3baddd697b95f46b20a5d4f4adc7775a2e2b63a3cafb3b340e535790fde9def53de7bd456ce31f23e21450294b816ce21ff7de9de8f9154af58300bef516b9856ddd22bd4b72bfde420502d91348c25a77bd59aa393e53b58fd08a67d6d35a2d5988b1d0c31d4588c84279349f63bba67ff5c1de2f522b741d51ac85c0fe19fd459efc245271476e27fb91f3b9f75b99f2df5b9403e6829e48aa789f17714a5ae3c89c3ae36b05d94dda51bb8e27cdca38f15975f314c4e1f)
(br 133
(pk 8 24 0x3b0a4910d1989c5598421f03e0fd0bae07c14ea38d1ae66d8ca423f55282e26698906bc4b2cae61da993f6bdc81d26cd2e55292c136b8eac282997dde1abd4bef03a2a1411c97dcb91d9598898f138a7d6475159ed83f4f03e2e4c402768214b7d76122e394f052e661dfd5bacb1d6b8f886a327023566c493af6da6684c72858e1d6d9aa2f31594338809881d34af2a89fad38bad2e69ac14f4886d10145b288668edbfa3b13a644677)
(pk 9 24 0x924902168cbfe13dc405391c75e8c4271bba531e7dd1e3f9816e6212ffb8a872842490279f128e0a77afd0cb582b1524754cbd238f9b2a64427a4aa63f5a2a654caeeeb5ba7f4c4b83ed95e5adba112fe6bba4a08508da364748a1a20dd4283e6bdaca63779f1225c75a71fb6da8474b5c976ea4b07eddcb7227db4aa5eb8cc4772b347c04ed727f76b2df34b584ca692bb89d4a13c3b09ee292099d532f338b3a2717016d689b2aa93139a222077914b5eb7f786abe67952ace0771c2b6625c1cf9e0c07af59cc7ca2b5e43bbb8260279b1a09c64f1bb771383f7fac4ba187313147e61c84dc57eaee7951d336b38b2b0c74bf038ed4ad9b0a8e8b786432980a0d88a3f305c1d0bb5b6b63994ecf79382f4a4231d89779a7798bd4de5cb3a6a94d25650c83fa4af3a8c7c6266b443a5fad16757bceb71eef0d358bc8a4d121acbfa233c95e755ac14ee2950c77a151)))))
(br 187
(br 174
(br 115
(pk 8 22 0x7542fd766dff8647b1b88c071ecc67663dcb3613cc7e6799b82f9457de6730add2862eb8a6365b2712cee47491413cb39966d6c55e8ea28851cbb9aff36371c6cfb6f4874eb85c72c70523c9d43ae2c900e258e9633b0e6c8876b3ba2f64276618e4b6bd1d71c11c76232e5e43a16e8f2ab1e4add579bff15374a2c6c56b43ff3375c87492cec5f66b9ad26f2b8be93455666f1cd75ec133a1bb9d92db310bbcbccf7b1d56170179bff3d2e221cb3a8aea374ec6bee59b711ede63bea99ca38add59717d98aef95dd1c8b3e571ce851c5f302312fbaafcfbcee31e457245fe3170e4dff7de382e8f389dafc5e92cc439cd9e70492399c57b8f5c2eb8cf635c9b49629b9958a92c6d682f63434651b5df4b8a2c6898e366c5ebd508d)
(br 155
(pk 5 13 0x1ef6d99a25ff1c31c914926e504ce8f2ff2d8f7afb8edc58d9b)
(br 125
(pk 7 24 0x3ee0968ad98bd84eec10bfa2344a3c1615cce7147c56d645dd1545ef67ea2c707c595130c97279ebe6497aebd28da222f74bd28be98ead1e92b6ee28dec176383f9630a8ad8071713c84cfc2b59d4b8ecd6baaacd1b2c838a51f5443b5bde0fb73229ca1a745b9c7c70c6ebf)
(pk 9 30 0x11ec5b9a11ca3e17e7ecd7981d9d17fd6db6673cb2c868f1437b46c704f5ecc4acd137dcbddbd714c3e8f8e64893b6326e442b998e921aca349d72ea0a46e2adb1d69e38615af77e22742bf1ecb756697337a8f18359efd72d8651f1cb6cdb33a262d9d584b9b72c5636880e495b453a25b47d1323c869debf31e9e3947e48b6d6b0865fd07c09b64180eca62023ca284507211ce14b3443c5a7afc7547c555724de49c659e87ba18d3cc4b83fd26117b62d722908ce5b53c5cee8c40e68a3e66e36d83eab921719d8971eefa4c743c459c259732dbfb4f07c7b85c677d304bd9d925a9e025ba9e90056d46ffc4b558dc5b6f16f2a4f16c8433b2a08295ed4fdb63328ba84a18f33a1f1dfd94fb2189c8229623b44c3fe651e589ce5cab30ef88c64b0e684116304de2a2ceb20721e51533f3b19d6246e901f0ad997fb8ca726f0e58e2e61a26236cc32b987defd31455ac7534b7bd423b63908922e5cd051f2d6f2e37b177922a172a37a8ec85bc5b5660be7e15c7cbb9e5eb9ccf559d062b1503a97eff82eca8a59ecbe9f318e351))))
(pk 9 38 0xa2d710a4f156322aad9602930d68fa3cc3b137bd504a163945974767482fa3b8bd99ca2021cb437b1d4c39f4c4a2c7636ea3c8f3748bcc2ea39aa213ca77afcd99f648a8099ca2ce9874788b1fbca1cfc518f8fb4180c90e86b1a6535a7723fad143af7a05e84fa5ce5843c771ee927e6c5b0e944ec8a786eb4d2bf82a64108506a633bfaf51557e3bb58114355a6467dc8460afdea0f94425b3a50cefa314506c849c72d8643a79a89880a3ecb7ab363b915054fe441bea3d16bf659e4672b59d0969def549a8ef953c863b9dddb68833b1fa407d4c1c1d2233b9e7d7bcd98e2590cc42721b59886427a8d07115f9bc755acbd81b7b6f33b7a11cfccb6b22927bcebdbde1abfcd9263a03835ace46f930ece8eaf308d0c17b5a8a982f32628fa4fc7dc51eceef7fee910bd4d559ccad5fb3a5b2a8de5b4c94677994df9653c9f87486db378896d8e61e08865b16cc71d32e6c7713a648d1e3169edbbcf484b47cd6927728f4fcc55191e359dcfca7e5b6da26e41750b6cb6de74afd16caa118e914696a211b3ac4dcdf8ce9448a8316f1596461abfcd8cb9b675a2138abea37bff2d946779f61d3b36d9d8267cd))
(br 182
(br 146
(pk 7 16 0x6277bd3e97af4b88fa4e3b2ad457b561a2a93637863b797c8a22e66a0cb9317c8a9874ba08a20afb653c8fb4a5ba11f4175105c2bcea90d41156be6cf35095986a0ca1b3aac7d0a93068ee0816fc9deb3811d00be6d44d2d8d2435b96bbecdc8e83a767aede69736b)
(br 106
(pk 8 26 0x3ed342e3a79f7ddc5044dc9052237a835b785b1afcc558775ef449d7eb45b2d6145bfb3b2f514bd8bd8c3e02b28f3b9e2ea95551de26c7907cea050b839958463f48694852e17baf2db75502ba57b277b288cee08ceede2887788ee8502e145e949194bbc83fef3731de1a324defb1a9a0ba525550a4cd41a526ef48b63d3d54107d8eeb5e6288ee6c4ef0234288ddd6359c8a05510b9bc711d41379730756ebd9b1dc921ddb1458ecdf5a0e9397a1d8edac21d7fc85cc02342bea4f16dc46e75c745cb8b35440e8528b19d9afd69d682c100a0df59bcfc5b3724e69de5b798bc4d6888c75058df2af139c7ad0154505f59bf79f61f5d4af7999aa228850d0bbbae226fd994ed04c728e6c1f0c546f71f)
(pk 9 22 0xe9670a0742c1b3a67483276dabc8a69cd20cee62b18c51dbd8b3c1db0ed14c559ef445ee91f6f075dd63877803c4f620853118dad1f22946480bdd3b994d766a0f147b1bbadcd9044ea1051456c0b9ba543106935ec5e3bd782a84fa27012f6d66b4eed28d19a45e1d583b9387c623b11736f389b0b8abad59d6bcb748cb9b5eaf662d77d8fa3123f9b231735c515be25d4e3b6419af9beb457c9ee8eeb751f419dceb4a2cdad6a5823bbc48fc90f837c911f75f61715651cb6d7a512ae96845d04a5831c86b1da3e022b3448a07138aaacb6cdaf5d68d01723b59e72d3e16d450692418d6c6bdbba610557204c5e628aea5cd9ac66933611b733b0b80be8e842cdb187cf7876d7cd011783e3d8ee4e49cb31a4c7ceefc8a3d68141d3b0b808b9cef786f537a2c777c83f04ee83dc297b0fbe47b75a5e5ec16288d9651a1c7)))
(br 115
(pk 8 27 0x2fd8b9a66c1c28f7f466566ca25af1ba4bf1a11fd23a716bc41d795e86c48f689f49511ed1ce65ac3a91b23e8e7fa5b99aabf410151cc56bc73e92d70405066aa8e0a4ce7d3f2186510a384c7a230faad19aef4b89398d7f35d4c3b92d98ff628df8a8ab396528a68fb7d578d35dad009ecb3a2cc7b5bccb6bf578e98f158ce2e187057e5d5f6625b28d554e77fe1715869d266dbaeed9413e80be95963864a5fcd6720fba10bcd8ec29b94c7173365630de95dc721abf1d2c7e24e63a56cbabef141e7ee082643150d11b2e417d459735ac471904ca79fd8ae12d9b85)
(pk 8 27 0x831399a53fd4c5f54708cd222b23ba0ebc1dfa3d68876bca139f505d68cea3f8653c770faff366f35cfa3bdec2752badee84eeb718688e7a7889356bcae2bdfdcc24201f303e63828eecbdd65dee5eecd8d2bcfa5cdaef38283e6f1cbe57ef30d5eeb6a918f97ec19f8ab3a43fb0ab6f3ecac5328b956de21c0b4b8abcd4ab67d59042fb9baf16cce31fedd2ccd8b1c56d7304535e0ce5bcea0d1e7bebc879a4e19d171860f9be1844223badbcbe4ca0acce4ff499a674290d063b8c8bfaf416758df48448ce708c0ef5354c3433358af3d1d4bac8ea1963be7ad3ecf27d39c675ed8d4ac2f97aa0be9050c986d151)))))
(br 102
(br 177
(pk 9 30 0x7f9236dba53cbef0e48c3f7b4e22e01f3d29c7ad0646e176130d1de21d53a3e3fe3cc783ba5c60f89c7fa1ee98db5f723ce46705de41e7699d567a4a13a587eea31e78afd0b82e7636858f05db47bba2cd2dbed86d638fda860d281ff79d1f5599a4e2dd09c45e9466a310eb70674994f6a8d8d16f38c2865f29b697292a5cf2275bb5f982bf6c6a119c2f770718ffb0bd6a89ff88f5130adf119d258bf2946711fdda452ac66ea785cd9e68ce77db30c76c23b915057b884b62750a9e21d5617755375f70a2752e58a827f7fe92c7b22beff675a4151c6494fbcc675d43a9d6f11396de6bddf75af4e75a3ca889c8aa7aed465ac5db65adf63b07d3bd9a45633762b28cef3c734e0a02215ac2eeb5472fb089d95342d885b95d93ec76b344fe33b6914dae96dbad990f34ae2f31db0b1b2a844eb72d975268ce82bddf7aecb)
(br 182
(br 119
(pk 9 28 0x2d61099c5c86cb0ea528507d6d7a52bf9f3b5b65eccead86b8511c7b2bff2193ebb2ac5c94c6a5f905d1dfb4a9c46cb7a529f755c7ae465d77f08c7fdbcb1ff3c9c40ff95c7a485c9f6deb5f63ceb9ae672e51e330948439ab6292583fe67fb8acbf3b288bb5bfb0cf943d28d28be2e14159d8cf9a496bf5a32a94e77fe4a2b2690ef92c0a753cbed7775bc4eb467c61df6833ed49f9077339b788ac3e3a72ca81ff2c2a95ae65dfa42cd2fbed563b82d77afe3d2f2219569cce99cb59185388ef9a65cb257c956b70f88a56ad6ab3a59a87784bf2e250e61d9cd962e3d23ce5f5a19cfe52e583ee23b81f792e5f2a5dd6a7cb75aca23383e1bb464b58ffb48f3b7c99deb47718bb425cb5b6ae452dac54e904bb8a3c451ed4b0ef38f5a8621ad6259d69152594b590effb07d6ce75ed8c5cb5b6ed82ec5cbaf)
(br 175
(pk 7 23 0xdb05c5cba22ab51d26a53e44adc919e64abc65c7ee89c33edbd8a8a53aaf71e52ee647b2c777440bdec7719d97244e8f91fe6dcc7619154d0be93a17742bda276d9ddd38edb98aa9433c4931115865b42f8c2a8f9e4feab6bb1b6a94ddf65b)
(br 123
(pk 8 23 0xb8ac5c7fccbd6af4029a2723eb60bc13c8d98512be87627c529723c7fe4872bd9e4ea5b85fcc3223df2f31367775aceaf6bdf60bb438d2595e6172a051843febe6b30d6c71531fcc5d8abb54e821957dacc71daa771053718e12d099a7d2705f439d2436756b1d4b97cdecce0ced2d6096d671f3172e4761ac8f797c8e92ef6b3444760282af7558a860bbe9c4fa4e05a13ce28f42f9da7d010502a856c5d23336d667a5)
(br 133
(pk 8 23 0x6b43588afedbbdb6a9ca3aed9a096d66aa0ed38d0d28ece2b59b6157c1ac3dbface5f79f611dddcfb8f0a91e9e6d74a2e3f97f1c5ae493e50e387fc9aaf2963cd54767f61d72dd25ae5ef6e523ca1a5c62700a4d0493b6afeb473e49711eae4c712dae220a42ec31e0a5843750ff943a3bcba7f26b5c2e2275abebd852f77671af38d2ad6272871e9c3baf6d72f756171522e951ef389c93a7f9)
(br 83
(pk 6 18 0x31d4acadb5bb19dd6b159e58e931e49159a3965b3667605ef64e528944ec7a72297bf31b8e4322afb)
(pk 9 37 0xe8f545c7b7bc5d3ef24750e67a4922eeae58cc9256a5174f95cd6f8affccb47a4f3d24f47bc8f2fb938e88845cec3382b33c92bd3ec713eb800853dac67639a32768dd07fe0c7c172872da71ed1f1d9399964f8f6f2276b8ddffa97ccaf053ebe4b58ce2f577b3cc17fef19f5d12e63d27d7b17ed9b63efdeb9e43ffdd08d7fb354d6a0aa5f3b5a71af6b558e694a51ed575e49ec33358e4e23f6b8f106872c2db6cb9a4f3d5dd7e3bbe472da1aa932e84ca8a65c66e935aeba3cd7734a4f3cc79e6cbaebb029dcf37dc691f160182a923c23db19df4d75cc8f41f0c211923fe452e6ed02bccb99fdf3a72ddb432c7a10ac0aa108f1c563fe3692f98569a6ddac237a4f37b1b6d65aef75e1d504b9b35e6c5478fea141b73cf829c755b287de93cdbf924fafcb92176848205528b32ce77bc2ace1a8b2faeebf39db934e745f02a97fe2f50a4c5d3b8bb1f337e44506dcdc938d567769278522ef96370a8ffe532bcd9ad7c532d9d7d23ed699d08615aea11dd2622836e273ebce0a4f6059aeb2d34b713a4cd697505b45718ab371dc9f4997cbaa1fb32ebfadbd))))))
(br 121
(br 146
(pk 6 22 0x4e8cbcf6b5ce70f70a8f893db94fa5e455f65ef08befea89949d3b81a9dbdc222ab6275ac12b44eef7d2ec27f7e69b7a72779f4f3960cc1)
(br 118
(pk 7 19 0x4b4f75a79ada09e42c95691be90d67d173b986aa464826ddf9a44234afc34bbd6815e6b6c611c77e685b0a75ae92a49b58beeb53a3f93acdbdc0292affa887f231fad2719429b9ad823b3d3cb9bc310e779b76b13be4ee75ac2c74224adad6fa44ea95eef90d747)
(pk 9 38 0x218644e690d04b93f477e68f6c535455b908e4a8ef0cf25c95a75acd156e4ad786b3973844337548160af71af47f62ffc9a778150a3d87fcd6c92fb45f216f5cbedcaf7491aa35f2056e7faf0d26cdda36d7b85109a527bd55282f966a847b7f11e425ff78656a85279a4b97c8dcfe93d3985ae68dd841bdc91b77b1d5462a392322b1bfa7923d9a7d1ed463deb443057ca87ccbb612de9cbb50938be32056e58a1acfaf0d3bce7549a2bb66a84dc5fbdca5c6ff61b9ae6dfb5dbcd242bfe381fa42669dc04d28210fef3738c2eafb9cc55b47e524b1d4f13a77a4c47e90b610e21952534b23d72bd9142b242925e433bdc437f02cef02b6d3bcb9bc33f9e5d686faaa526f94e8224a21853a4b93c87528be9c249c71e7c336ea419823ec2f98751b93a541b88a8e2339f693ac51ed46dc84b2e6d384b9a1ad5217c98b9f0c290944e9d5f4dc87b6d0ae8afd36e38bd52fa484436d639fd04771151d26cd5b335045e02932fb4ea3def6b)))
(br 133
(pk 7 22 0x1a72f7669ddea7b5d561739c297d8f2594cd3ffe27754a090c144324149c5ce21c4e8f47cdcc9fca35c2b6cc31ea0b89baa13adece3d68fff6715ee4550b72375d8f651fde32fc3bdedae1767fc541f2ff915a747fc87799)
(br 136
(pk 0 0 0x0)
(br 110
(pk 3 3 0x74fda4ed)
(br 143
(pk 5 23 0x1aeb62bc4ba15f69ded386552934113ac671db9aa3be48a8fa85322736e536e3b72f3)
(br 91
(pk 6 22 0x2ee54ce3bbc36d3aafd2ea5c87d3a96e3c171933664429d3f8bfe61c9478a0b1d1f50b6c1f63)
(br 123
(pk 8 24 0x4eeaa0b1c870ef18b9e91098e26d8b4210f32129b664993b4138bd20ffe2e57fe3d9f28f344674cbff4f91eb60ce1992a08ba4f1cbff2e4b61dd6b998f899c6547511e55e405138f679d98a96dff8cf5624ef61cc79e648790afa58cd11381768142122a949a8e3bb1a0be4d16d94e2ed5817882e7affcb5ad8c7bdba47521f982e33a8464ca08c5d6b1ff7fe712a63ab3c8647509b929d)
(pk 9 31 0x1d1274ba24b05086d79552bba0c9e191e8e45d3ef91cbff095e42fbcf86dcb15046ed0bccbaba25ddb07a7d4ebcf5c22e5a8718db4eb72825d63da66b5c763dc752e3a84eed129e58db6ffde7c41ff6dd582ecd498cb5f611d9871119c94b96e47535d7bab1760a972f61f71219fef71f54baadaeb6026cea17257ca758db92ea84f224fa17d2da5b3c9158f2875db09d50e50eeb756d7ddd10a5525edb7960dc732d43e71e5ee68b35f26dbd90cfed72d8f917234795558ea102f8a3fe659fcacbdbc35ad052622cd3ca85b5ae93d7b8e49b18f7bab79c919abde5b1d3bc786bea3dacf25b0cf6bce6421274f219633fb5c0a724f90cbdd6d4241cb798ce68e9ce898faecb1f45c35564e068bea4af76aa8f767eab250877eb6c2ca14d2cd7d20fbe41f4ea877eb9e41f7d2fbf11c49214929862b7cb661ba8bb2c42541d6f72fc2aadb62779be41f6584ff4b18f5c552ffcfb1f))))))))))
(br 69
(pk 5 17 0x3ba2a13d7bbfa8fbcd8d9aa1653a58afa415c5ae8f)
(br 146
(pk 1 0 0x19b)
(br 101
(pk 6 24 0xd54e96d625d27d6adc197f1cc914b75acb79f41898bfc78b2eefd31f197532d25f6277d262c69392e375f6fa44e833179f9ddd016ec08193cc962998ea3c1f22b5cb277)
(br 165
(pk 7 25 0x1163b510658dfa4c05d1611d077c30158c76ee4f98dc54f171089c0b98ebce331544f7ea9397dfad0a31e92b39553a3e0ec4c51823a88b3f855d8aa3e6eb1befe6744fe8fcb0663b3245)
(pk 9 32 0xb75e13d646613c8cdd5595a82cd8870a2d85d05f6197dc27bde6e8efe7c729489d423cfa08550e3638f6f3513cdf626dd54ef5919cc93bcda5444667a5779241a3f2c177f53cf508333c86da748e556c6163c663aa488bcd8ea2f2e2d71079b6b95f8ce93ca3ef5668ab2a3dc58fdd62851e2668c3925b98a82ff7e4778b8dd2a2ff16ec5f5d8539b1998f773144db08a829cb127cfe51172576333ff984199f27373bcf36bb1d971e7128e3277b1bcc2ea362b2de447e6ca2bf24f2abbb1e7fc08ebd85fd5baecbec56dcdb1c67d10f67ffb3cfa0afd8c82cacbe2af3a53bddda13ff2997db92d808bfb4453bd88621738b377cf85d565d42ed473602abbf32ca8060c91bbc4390aecf5d1ec2ea8a3c755b285ec820e6de6be321cd1b5c42ab7f24aecbab0af74110e8f71628e7ec2f8a2a3f3ef36d92ca68aac1c83bc96c39fb6175479ecf5dc4922e5eefb0bde5fccd90c132dc135c873cc7518672ab3cbecafbc515f88741333896e0e51c194c3244ccc51bb3eeacbb622f18ed2dda20cb727f6be3e3126fcf2ca7a51e49fb637fe3365ddc28e8f7d97d9e5961f)))))))))))
(br 156
(br 143
(br 166
(br 122
(pk 8 28 0x1378ad4cf1eafcbae2937d82cc6df5de17c968f2985e41c61b1d4c7be3d88bec9a5762aca89aeb66d7381dfa42bda225d1d4fee2fb6b94cb69d3187c29e3a102b8f7d88875647b51430ba3a04a306b56f0e22b33c21c5e3d9f8f6c579ac95c9aa27711ea2457d9bce71bf1e4d0db2e773710c5e1de3bd06b8a84b6192b8ee2fee839daa2c3bf4b3f2693e532e88417516b914b6df011274286bdd3)
(br 119
(pk 4 9 0x6b7aad8c76995f8ee510efe9)
(br 117
(pk 8 33 0x2235dfa95e82c8ac25d650fa407089c77bec663c4c21492a67d20b7e61d709327beb633a7acb211bf24144e1b1db094d965e07d53160bbe951570ca6b1ca4974f2d72b3631b9fdb36fb8a657ea910dbcdf0fb0b69265d6d2bb124d4cc293fa4fa59e518b8c6f463563798d885d44510b4202e5993cb61559477cc4ff54a2db47415dfe0faac2f42ce945645566c0e020afa73f)
(pk 9 32 0xf2ff9b0b8eb199e4d22a8c451872b51946b332054d2c955b4b3f4932cd8baecd560a5351915f77f09b55ed9f7c6d51f017321d13a3edb4324d04cf4a405d126beece6c6993a4ff51a3f96593b85e536d5199e6a7f108263b1dc1f13b1bef2805b50bbf82a3e3bb2d4645ea866ecc9513142edbe232b54f8d5942edb63d7df37a842de15fb5d1627178694616a282f333cca3aa17d241c63d20c1434b682d71783efa47a76e262566a5d24e487577f3796796dc798d9b0d6b8f466cb62f053f9bc34770385cf28fb1b8b6c7529b2efc9266847db54ca7ccd98875b60ae37e22c7f740d22a8cdf0f974774cb2e73a2c5e6f26b510813f363bfd9be5a6293b7d2c5655fa85b6c651371044446a386d4452cee4102d45e66e2106cbccddf8ff3a8a286cb89a2e0db78a3df0d06a0d951cf26f17c79be4d927387747b36c41f077922f6ccc5847699ee81a99652d8849a0faa477179bdf7bed409d0f8e320816c6922f4ca8e431a225367e566623a1aef88fd27d2c6827939ca68b07dae3b83588dcb4ee98aac351e6ab20fbfa82739ff4207c43df637d3b6cb57135968265b8b29fd4d290e8f5b665e316b360a45bd))))
(br 161
(pk 8 30 0xb7cba127d4f47c45242e5755bd5b665e74ceb9c0434c7011086a854d1e6999a866b2636742ce863c70f11355874988c34e922a3e8e0167596d37139ccfbd03c465e043a10b87f1510b342921b2b895471425d6da9ef529895261e86cbd31131a89437a4547b1125a4a2770bc0fe390d46b2b71da4c8ad3a67ba3f94c7437e9942078ef66f56bb57743a5310c099e356231511dcbd8fed18c39ec8d9b58876a22fd3fa4ceb1ccf18fd28f8c40b3f10c68eea317f3ccd35524a3e30dda435dd5e924e2aea2669aaf4a262ee869e41fea21bbabd65d08cd513b8f50fe6405423b95d1e1a1f18f3c5eff)
(br 165
(pk 8 43 0xc4361fa567b4b993e1ad565d47de753c2e0995a2139d9718939b7d567459a46d3f8f4ad22d48856739d9745bd5aa84311b826f978dba6b3b29fc6e67d166939dea04a9571b48a5668fb2ec48cd989cd239458f71796b0a4c65d0639d7e920262cb97839107d960d630ed304fc1d965ef50113afc0eb2dab3b84365549b693e0ac751363b4e5693e45075bae20fbd5b4452c41dc665d1946a20bc057e273fe9ab3309457e62231a83b689c9f0d91468af1fdf39c3cbf01c461b26ea69645b4f198a8ca24f84b2b43c1f6dcd09f0f73c946d1d0793e1747869468e6328a2d1f389449b95476383e192e8cbd3a9410d3b3094516a16da4a08b526212686a3cae2f66b79a606c68f74cbfa61b0b5478bc3acd496db2c5a9d)
(br 193
(pk 7 27 0x2d7ac79bccf3fb352931fb27da74cb2c8bd32b5dd653ba8b92570dea6a3aa41ec2bf28b4dea5e02a08844ea9df5fb88eef5db15c6cd30e8f4fed72b49f379895d95ddb715ef4765ef3c1a1f)
(br 171
(pk 8 37 0xbc2f5310caedb55a8c6ef0f0b32e4cfb66f79aabf4941a8ecb86cb773aa421aba98dc21dbbce1755935972db795784bc1f6686fcb33db98dd567390e4f4c29ebc11bd6f1e17527a6b253c6351df9e650563548b5851edf4173dfe4147ed09f5715385c7b1ace0b8ad9ea32189f3105289b1975562b6d15d343c29abde8538f2b9d5640f66bfc5705d894f4c6f29a3c2a88d40642b9286390bb7ca231cba613fa77718fa6165f4bdb2ce30f07d5637daed18b9df61a3bb2e642f6db190da7478ea67b8a8e711a83ec566a655c36de37ed265fe29850afbf466cf9fdd)
(pk 9 40 0x319146edad9a2f3adb2699dd3357d91ed9a74b600f6f563b0d2f66c8f5ba0de7559accd2d4f45b2df6ea8eca581fb329844ac5e8f85d64d5b619820383736fbdf1742cdf34b03c1bbebf69b6ab41aa6cd49692e166431d021cae5386b079358a4795a2e223a91e6e03e994c3ab791f6417c52378ca881795c796c3a1762918cb531bd978e7f0cb14457f8bdb64e889346870f686c52637a230c89dcb3fd06170a05ab11ea6ab6a22d90de14dc1aae0b6f81fe30e4758f49b2cd27f1bbaaa4b1f78da98d5c7f30db632e78f4863a34906f769ea532bb6f28692c81d1f1c9a4bc467f21b2da77ab5c8a4fa8c3706db246f95d25ab6c1a822b45a68165e31d5da44ee5b4e4f8f48af537cc85359cea4d322f03964de576117865b5aa2c3a29c937d32ff1a7456782f74b47ac797345a3efb0ad3ac93e7fb1d96177995c7e7f6da48dfdd54817af47eab3fbedb6f334b0a7fbbb6e05070d81489883c51cd15c9d6a17ef9f79b2f768335447e152766692f4a3059463cf4c9dc05318d6f34a64467fb7c1ecaa3a0b361f))))))
(br 155
(br 122
(pk 8 27 0xc6365d05a0d7b61178374a3abee3b698369d6f945477107d421710ca1a57db7c17025d418eea3adc76892253a5287c89bd85b9d03eae6f8a3120e44711b0e8ee6e8f144370587ed0bd545f6b947c0e138d638df09b44d9ab4fee7469e114476d6bf4435b0d71b5e87542136f96809af7af6e069681086deffdc42e375ac94a12886c11749d3b0eda64e87f69be82b71dc1f6b8bcde02fe10cee4e8f48a1dfbab25b508dc3b6305a895cc77aa5173c4a57f2fd2f7dda61108b4a247728dac1f1aebf116343bd8a3ba261751d64ae37515ee0886821b1daf)
(br 117
(br 160
(pk 7 22 0x212d8af22fefe9a457dc213775d566f0a05c924a741dbb97b1873db9bdc49d78627d98f2a26cf6815b467078773a2d8bd895f3237c996e176be68862f138145fd40ecb61e2364f26f4c93e6b82f1d0f22bed32fe0ef2d7305c468321ab32958cde5b1dbec866a84b2e68333bc319d6eed14a6793df)
(pk 9 34 0x5167467355329313a8437c4876159d22231468e1de152b35c4d2d77a95a0f03c4a5b638dcde996cd5673a0d12a38aa6eb3a36cd83b8c4ec7519bd3205cbb285985f1205cfd074252d1ccd1b18ef20e44874fec3772c856a2cf14b120f4f8cfb71d8fe33edc3ca8349a64de2766afd35ad80a62990db359d1d83daf4bf628a74d265d07ea6337b750cf799d338c2178ea0c3c86c6890dadd89ba0ee6c2f610a55a0f5debbe6686c567db7b3a9932a845c4512b756fb4253f98feada4dbd074219887e554af6c63d02f134bd535a0c7fcfd1231a39b3cd5bb3a10c27d0c99122e3b5df2c11529893f126dfb31e649d66d9ad70db2c65ef87b8b66930f81f19c94e5b4488dbec6ab0eac85995a4d6396ea1c5bea8eabd2fd2b69db457370476af5bc6bab87c6f12e5854c9979b328db443a8fe2e55ccf19f657a862d8b868a1b48143e0b9fcd16155a849f5ec6e6f4d0c728294a3a6883f960bd26b6a1569ef28694b6693476a659b10c27624e81db44d0f8bc6f691baf))
(pk 9 40 0x31a259402e33a75f693354fe432db7eded67ade93416e227658eddd44a9e1b6f32e841753dbea16ba3cd74e89d1b66d8ddd92a51399c5ae8f9a34a89aca246f50a48ede6abca189cbcc741c8eb74b5fa82f3252e335cdd44eeaf6a5590f85eb58093f0bd8c077d97549aa2705fd526218d9060c7711315e84ea9e8b7d85d32feb7b4e7f1baf565a1c4634bdbba670bc1d42a52d10695569933c6e0f88da751cd153d96eeaca3cfecd81df63b5ea7d5e490d8fbb35a212d1ed0e61c0eb243fb1bbba1b88f668b0b8292eabf1d5f737b1c2aa169eec60f85094881fe2cb1dcd50cec5855ed25bb1885f6cb127d8130aaf2da244efb8d16fae92052f6166a2927d4b720d9627f52fc2de9642f2d54a24132d8698b089c0b9af5b5a940bcd912a219c776ce844128aa482b7421149dc44a50fb3425b3a1ac5539d9b5b81c59a12dbd5847b3540ecfc047705430f069344286b2d7e9941c62d8286bce0994b17bc310bd46712a8a259b7d9d814ca2f7ddae2305c85e1bde1a09a843992650b51284dd1e21969e70731e24765bb5c77016885f1f31d1f9b2254268808b5f6cb4a03d06fbb3ab3808eea978607510da9fea19c3b8c1fdf57)))
(br 123
(br 171
(br 146
(pk 8 26 0x7e6305678baadef625d4bb5cffd4c5e7dedd53b08755774dbd8a69dec86df27c7f87e7dd72fa5e6cd274588415be1660be5c23b41b0995679669b4882e12db7997d332f130784e3da52ab45b6b2e0bba5e65d218e9a7240b8e945be9b9ecb887b2075645d8cd3dfca34d8cc8c32f7e7cdd11bee6b8ebff0b9e96124d589c1c96c6197b148463f44effc0fcdb707e8d8f3e189f6b9363754c25a9ca3ab03cc50b91a0b1487ebd25b81e5fbf94ca09c3edc5673e50e3d987355f6a386d9a0e85c7796ecd558f759c375056f1eef44f2934cb7732d4e1795b89966b7d2821b188590e1381f9755e357)
(pk 9 33 0x39f172716e16af1724e8d8889e4d56d1749a79d7570cff8f23fec0b93f984fffb179eb2995e9ae5357698ffc2e07ab88ca64fb6a3d899f9273c563db14c62eb25d4cb0b747de3c611d17374babdbff136f321a4aae94d7158a78df6a909c262f072a7f23f1674c3f19fcf3eeae752f7d451a1addbebd27d1eda33d4f289a0f0dadde6c6ffc7b23dfec53743947a4b175593e0b9598f4c10c2e8f62533fd5f281cb11ec34757dfcea547bff9215b0ae9cf631ed467ffa83456dac60f0b8ff8821d1fae5d33d322f0fcdc0944b2e4d543299ce2e5ad0b9ffed6f17b172f75cb6b22cea36f590b9578c536d0b570c44f4c78a7243789b7c6f0fdba63fb79a6451c9e6eaa5f692c622ae1754cbdc1496f3e237853cfd5f291ec47ffa9dc0987505d56ffdea7f90d8d5d1e35cc55fee31678dc62f36e2be11e6944d6d6f03c43251f8d77a8bd84d547741c798a996ec274b6f98a53782c7ec6caf52dafd06c2f33fcc6085))
(br 179
(br 112
(pk 9 25 0x16b0ac3c3622cd318e836c4e2d144b37be250ce623bb7347c4a611b93cfbf5515e5fe7c7df7d6bf5053eef537a3df67d23512cd829d8f51715a3c160afb0e81626b644c14e2898d8ed7304e8b07808ee9556cb97379f03a3d5386c3af903ebd4c33be91d8eee20b6e16c07afdf51cd101e23be0a767e624ecd1be67fa477128afdf0a16c7e8d912761d9ad4d7137c0e0f117ddf4bcd9b2683b5e3bc4b83a3ba9ca794b2533fd4703bcf8ac773d4d983bec677556aa9bab292e147e039cfaf37529bc0793be0fda5adc59b5edde5957e87016d6e25373e3cff3ec07270eacbcce3cf61c2705338676292516d6e696a39fe07138295ea6e7b120d9df0c273d85b8f12888aa2727d65e1b9ed1314bcca3af3b8670d3b0294cd2de6a399f3fc7b03afc563b894761fbed5e37cd82f1baf57b3cc7bccaf6f09f28a63a3da4895e187e9a30e0719f35f21bd7)
(pk 9 32 0x50e1927a52566f26b73669c31b82c7fae6d52d7e05c2f517bed94b60ad070acdb18add527c8b339fecaf0d84d1df3ab8a4dff305cdeda372705ec523f29adcec6d6f1b2f51ff4a24c46d30edf1ec14b6de7f81ebc6f9a5c7b68deca6452af62ec5595bbff0d94d84754c8dc9abd1ebaa6cd758de6ca3a310bcee0b87e4e26c7d84756b98ca657b3d0ef355462f4a6d64f912da51beedf2eae213c7b8ff3a80bb38f7714d378ee1eef0c775aef66bfdbfa0acee775e13b7c778dea1dda26df91856b6784f755111eefeaf66ffa63c59e3caffb3705dbeb3b5c9f47df63b33ac8fbb5dea5d155e77c86cd16784e8fda0db7844ebc5d64c3ace696bda8de629b78a7b44afa467356d66f8bc4e5556d51daeaf1a5dac4d94d88de3395e2e8f221fe02d717111366f0fcba13edffc5af7c4506da6205ed6cba2c76f3b6a986dffa261f9bfea5de26b99e7af1355473fc4a68a240e1b7cbe97feda6ebccf5c66f4bcf2951edafb3cc746f099be757ac9))
(br 183
(pk 8 35 0x59edf947d336b1d443cdb43a3d64767f8ee1bb3da6cfd466d251399ac6670ce7fca4c5062f0383c0771ecbb1459ad643059e293791ea6b2071fa48219c31f8956d941fe6ce92d62e220f31798503fdaf2050b313a4cac0070baeae4a271bf6b4462da3b8d96b12f3c33c67e31d8b98b36991b823c130a3f8f8de86c23b3110b9e276d3fe94b5a0efc515c2ee7f9957244313a3f940be36ba4a646ed35d4418ad8d95f719cdef30ac22bb1786271d9fe9354d183f04d9435162aacea36989de1bcd52c2991d9888425c3107ad94784769303b9e2bb22989d267f8696b5bcd28c0aae7536b4437be5283643499cf8f27ca5559d2d88b166c5e6880e627fab835adc29bd6b891bcad3122ccbc77d6b03cae0bb7b3506995915f7c838b338f219db74ef7e9)
(br 187
(pk 8 27 0x7d39415844e4e8bd896c2b6885e34449f0af891e774c984da4eb3d06222f39d65f65b1df9e6fe68dc12857ddf4ab94cda897d2de23f7caec522537f8eb9b4b77a0c55f7db46f4e8f4d10277a990ebec5ed72d8ae776694cce35cdf7a537452ffd8a5ebc9ae3204c75be0b12ac85c8f571b91de26d56fb35cea0b1ad29aacf2359144ee30782e3204cdc1d2535ef44ee995d5a01cf26f8f2f31e291f924443a318f1b9b4ee13a098ba3fe90d0ef126d7d23dbd35d5c1b2ff934c128bed59355464547d061fd61ca257ca487ab926f637d1c696146f87b6a19b4dc5bbd3e4ee1bd7bda3f3e7181bbe34bdb1e1ad1bed3aa5d8f35546b22f2ba0f9e07c98d70aa612c48671e6b6ae058f4c8dcf9db9b6b)
(pk 9 33 0x5ac0befc79be1366cc44a29fc86de603fe5bb5b78296a6dff2627ca3e63ae6891f51884365d04cba96cc6bc3d67b374a7c819cefe910ecda0c5eca455dcb6689870390daeaf15e9a7417529744a79277ec531101078731ec5e5b66abdbe3a19b8fdfb2579bce34a37e994cc44a140bad662a58f0d93b126d9900ecdefb286c9a678ec7747869b86f47959a3efe86ed6682be944dec620b84533c174af28f0d7ded7147c8f05cdf6b039fe6eb4c67df0dff2dfc5097ff1b8f2373efbebbb15ff96c9a5d1d28dbe4e894f23db4d8affdf275294a56ff30775ada607db7b37da20585c8f6f6fad6787f7376244f85c67b22be3dc48fda2274b7da6b233959be6eb4d7b62bff0dbcc3b18ef8baca243a37fa79e3375757ae070db3512991dc55e6e3fbeb39e4b3f1ca170ff9752bc6946b31e5adbc3ba69bfcf1295ed101e83af23f9eca21129e59a7644ad6df621396c3a3b0d934d13c894d2c0ee7913899a1b63f48dd3a85b0f21b2e830e8947773d671da8e070d9a27d2c4d7cd339ae6f0b9f4b13444db34b6cda269404c52daf3689344c5f7df1d853e9f957)))))
(br 119
(br 175
(pk 8 30 0x14af96aa67fa8d6e346765828eedbc639fead11a8a657f10b9c6dcd1c60dded4b8eacb6db780d6f33cd165e33f9e868a98877e36f2b077e7adc5a68bfb5245adcc354e8f98a52cdaa51e7f16a964f2df2a6473c2bcef9e1b6a3d39c671ee6dfeaaf1b6d8a6da787b4acbfa421188cfae5e5796ed106fe955b36a7b2d9532d2350eda7ec14b1aa6ca994a5b99a58df4c90b46a0a931ddb78c4210ccb6694e7a97aa47e3e90da4db6d477051d59b3faa75dc5ecb47b15f6996baad947b64530154f1a6849378aa1fb28ff6f8ccb65a96e14c656593a974929a33c74d9fb19e7aa518dbcffc4596a712bdfccfe7934b7a31387e4d82ff97110bed94d1d72c829a20fd4d5e27cfc630b8eca67962fb73d4b4f1a2939bd3)
(br 166
(pk 0 0 0x0)
(br 187
(br 117
(pk 7 27 0xdb8c4f6dd9cd40a6c8366735ad3b88b9648731d3fe90fc22b5c496ca65ac29120b7b18e26ee18f69b5a99f653cb8a9ec3f482a4ca6cf196243f6d6d9099527ae7cad63e75e4f3433c5cd415cf10b145e2b4cae98da26d3f9a2891a856d9d23d28f9e276f029ab687ecd5afec4499ca78799ecd3fc0ed729936029bdaa64ba9fc4dad6d5)
(pk 9 30 0x1b5bfd44933ce18358d3fc0e5a791d8ee7f05a341a4db3a2154b081c77b313b1488c9326620eadecb33c46070b5a8ecfe623b88b35b54c1a6bc98ce7f36b53544223b592637969a394c6668fe6469119fe71dabf437ed47b4468b540ef6b2f1cc93237e453e48925ac20f2da3c338cf8f1596cfea7ae99028fc531d7c978677861b07b3f1386914d165832fe0fcac0b25325b499fe2d83de1b34fe9299da233133c5e3bdf88605c76b5972de0ba2867793fb698e646ff9f50147bb3f669fdbc5e99bf029583f1271f6b33c67110503b4b1488cc524f45af682e346765a4fd2136c7121963d8df4875aca46f3ff1d8b9abd546833683a4c3603dee36d98c9b62fd222a180f473ee5201cff8d4c3f19cb631a28bcee3163893e936dac882e47956afd5f88c35e351c3609b0b6cc467fa58aa31dc5e94a27e4fb633e4ada23537929fb3faf4dd5ec3ac5716a8f27f21ad637ed51cff038d167af61d115fb88cfafcf0d4674544826c45b5ab14643f5ed278f4689fe7d3b56b6de336d3df66d7f55a6596ca8f07a482d9))
(pk 8 30 0xd30b96d8a4d5b5a522531418a5492d6aa381d46338ff12b27f8ee2b0784ed17c99d29ed02eda14ec26e6462a7fd22c9a2a57129e9913060f13a52d71ddb51f65868b46c36a2b533cdcd8ad67f41de9ac79112258ac844ce118f6dad7f488a772b47d912d1f4ae5a2219ffae06ee6a6089d98ccedb345aefb21974a67a115a8ee79354cf5acc57a7f47974a65e036c5156b8b3ec2ffa5fd459a2272b4762b528f5c56b29b5f4c89f9e79b46bfcb3f03a986842145368a645a1b7d2c526294e6866c598b51f0b9aa52528c8eedb699fffac6e789cdbf2335bd4a7f03a3d2916b9e3bbee2c93a9590f4bd323f))))
(br 179
(br 157
(pk 8 24 0x1fe1634d267d47296fe8bdc5960f0279716b3f04c2d83c22b2b52641910d986cea94597b373d98781e5e3087e5d09aedfcd66c5720d4da1d526aa4dcf2ebce2519db5f263e6dac79859740f3275450e5d67110781d7e834b59ab734eba65978c0b711680b14d2d64d4aedf056a9c1e373feccdf6acdaf5aaa5bf9834d46404ab0b09b5eda45956d2bef5ca1530a32e2d3554703a4c5e169101c25299f039fc25d960f30aeb362aad65286fcb35b60a7bd16b7d55633d)
(br 122
(pk 8 28 0xbd8f43df31af9c36b75eafdb66399c555ac2f15c5ed389c11af7f6d5926d7a1897dec3679aef1b89b1ff485df6613ddefe160d8c77c260b294fd20bc2d4e97557e386611ec9ef778c3be14e09964f2059b8d42fff89fc780966fd27bee17b544df9fa52f64d92c54fd26385513f62eff9794c62d501c27d3fd2e6dcd6b0a535159fdf4e1cff837f292c6abaafd711ba9cde602a95e8d49e4a4f78dbf36faa8ddb77dc641a16c685d6ebd5ac7fdb2f5d3dedf7d2d20a5798dfbaa4acc4a374fb8df79b61679f3d2e8b4b581edcb9939ae30419796c4a27a15eb100b4d08dcb933e61d9d12bee5b3484e0e33fb4a1a380ad6f0d7efb5e8d1a542ff1542731d78dda51b856ff5fa025ff33f42caf93f7cc6a13397aa16f8d8344ff2136f9b705b8ccfda86f5ee28f51d6ed1d7)
(br 79
(pk 0 0 0x0)
(br 112
(pk 8 26 0xaa7aef93756704d1203609aa57b6dacfb3050fa15f9af5bbc3554d06895ad3209b103ffa32f42cd4493f37728c7690393f593fa5ac52f90ca24dd6131b70b9c7d78634233837b62ab36b5adc9c94a48552cb1b381e35c5fd47ad6c7fa43fc161e748dc7fb17106c789cf3e51ab44d7c7187532c969671f71a4fdb61e626aadcd16682689548089c1cce6b2c70b7285aff6d8044b01da2140b6579c1b5eb5a3cbaaa737be2d7c9382ad6ff4b170d89738936bd8f72ef4968965d16a95b8f35650b59bfa0b75c15eef625c1493426997d213df86eebefe3)
(pk 9 35 0x1ff24676d3fb14cb496c3754563ddaa2df26f8d4193fc6a8fae996582b6c676da15f8076af0fe9056d70ad6b2d0cb6dad90b46bae3649669370dfec047f1bf10ffe7cdaf5e61f7df79864146717a522d31cfe5ada4673fc0ef9178b564df1977ff5c377cff48acdf1b36b4532d40709f76bb147ff55c59ff7bbcbfedcd279fc676d29692d7ba517e9fc5a8b5493f6582d09ea3c2d099426fb1fff3f4c3efa96311b3ffab0528766da71f3943259a4f3d7af62d2cfd98a5a384df297166bfc942d767986d51edb35efd246bf498eab09942bbc6b323ff550b284d7f36d938e279f0bb52bd88cebd7c86f5d6b44be965d16bf5eccffbcd7b75545b6c2d538ccb32c2ab2c44b74bfe93142c1349a4f02c5b242bbf46bc42d022747ef893b6452566cfc4a6a9be1ffbe5a16dedc4452566cfc4ef31286c051ebd05a4ebe532def66aa46aff5ac045a6885a151e5af5c0aa6027bfe605939b3bd8ffbf5e85ab5be9c63db7)))))
(br 165
(pk 6 17 0x1075e5ec4d3cf079263dc4d99d8b158e67a3c34fec76e610dbfc317f7f4bbc37b596cd0bd6e7dd943cb3773fd470bebdb5c59ba65d)
(br 116
(pk 6 19 0x787ecaff128355df707efe07c99d27396e6703c6c57c6a382e0f49a94c39fd8d476221d784fb4daba3d)
(br 109
(pk 8 32 0x6762a4b5754147274b689dc5e661c5e433ca9aac5aa382a2416830d4a5b5aa1ef1a4dff86dae34b02e9b1a529313a245cff2e8a7a714cdd1e058dc43648a718b0fdc6bae178d6d8e44e9379827be2184307a9b35ffb151e173fd670b2d16da0690f0ecc67b2c2671df366147f078e5e72f087845e930d9ce8b29b1968fc2517a0ce35ef92d85ec46a727fe6ec9b691e1757b6be75cb2e2e91b9d521d1c16b145b2ee25d14bda7a5f22569618f144b8160e4b75da6258a70d43da1abd4c5b9f8fbd7b084cdf7f8cfc5ca6da5d69ccfcf)
(pk 8 28 0x832f6926703c61339cef26b96c2d9173389f8798713a0c35291364d57a3d881111b1d71286972a60675c8f753cfd5c5719cff3a804ecb12e77c5599588ce2b5bb5497757a35db6582a244e0b7f35cf45c80f2b2e4e911abf7e4db42b1f75c8ceae19ecb2c2f16d5c576a2ba68cf7a5dd512276229e7e590525137ccd77f432a5be15efecfcffabfb85fe76b8a6146721b2c4321df96cfdf59a4df2597f0b71d315c339a69a1b15b1cfe67a52cbca3fd97be3d32e4df6f3711bb1aef0671719f94e768765869aa94a0c9a61c17af4990c6e5edaa63defe3a82ec95656e2c68f79c965b89516833486dc552f9798143d9a531f86724f4d75cf)))))))))
(br 165
(br 143
(br 123
(br 152
(pk 8 34 0x17d9d057aa089c42892e576c2ffc32639471e44a0aec289cac4a63b08398cf65df3d538578a4498c2d1c8f02e3ca7aa7439990c63ec80b1e89b14ba57ae6f3e99595db4d8e270c85964729f37c14556f02d34711d65379349f3720c882303f1638955c069ce23f7418f71b82dd1128e935c41a62a3df89c8316f56127cde1e06c12ba4d12ab6530ce903816c8aec48be79749f50b08dcdfe60ab1e055f2e55262a383c4e13befbe61a268926b1dea738646245771f)
(pk 8 32 0x3aa11b1a60e33ca86c66b3df9c4ec070faf44c2a752fd9f0ed34fbe3a0cbfbb34894935f0bfe7ef93eb304da6e5f895bc8fe145be4db42f51a0e98dc49d41a4e9e683b65d56f959da1d42cd6744affdeab234df1da0c1d5c3b23e5489b45785669bb5f276b382667e3617aa85057620d5c9dcd19e162be503a17c639f5761df36a24137aa0b35428fb7d8e995f1a7b446a112a8e0f4197cc7cd26abc9d9231c2ebb05f7f4cccaf20d5ecb100d62ea351c04c50634ae07df2e8f49d2f8dfaf27547cf59639cf1e63b681c5f056373594b99a46e7389463459731d4458a371d3b7f4bfda4e6150722c5c37c2638a8dd753a2c2dfa6614e81a8b1db28f81659491b1e2cf4426590743e09649fac35085))
(br 117
(br 152
(br 112
(pk 5 14 0x5f9107916f82694eb380f9f84ba367315b65ea03b4845881e4aa1)
(br 118
(pk 7 20 0xd06a489c678395e17c2a9df1b67e166451e98621d671c0feb31abd898d74c6df15b0a4cfe1767f762eb48feb21f3898fb7290070a12f199f07d06c22b30a0d5fbe94bc814c763420bac9984386847be2765c66de63f5)
(br 115
(pk 7 20 0x31d06f3acefe9f4043bc227154c42aa0c2fbbdf37ccc2364071a30bee36bc57efa9e2b198aa5f1eec2cf03e2c332522cdc5f0d5dbde166a398408fea38ec8c56c581e3b6d8aa222f4a70117f7d2464332f868ece18a3f7aed89be1ae918d92c9281f6703d672f894341cdc31a8796709886d785)
(pk 9 22 0x635d3a597156ba11922fe5f1c2edd8885263e798f64fe65cbe22cb13124fa7b8787a921b778ec444dec2a9a13ad72f0c898687b2943972295250917d142bf471e40e7a87869bc3249d0939b6d973e91476c316d4626aab6f8bede2f93621c175d17c68ac17053333c5d3702b7cfa623fa7e81f180e173193c708ec6b42bf548949365e1a4d477bcc75902e7ace6113d97139f7ce04719ec0e256732ef9e2b49fb646661f0dbea398c1558bea2c8b1adf495f99ff58be660d056f38e9c5c5f3a965be5d37ce81e5f594917cade70dbc312b9e990d3151c66378312428acba6f0d4a5eadf11b9e6d98b195637b0edbc773d9d519e95902b52cc1af80f853a80faf9f59e285add9be94acf5942ab119bd3c0878b6a1a62f38096bed564757862305a122663e2618ce6568ade7b2c6fba2dc4e2decad43e0b8d63bca1a3313a40eba28eacc42eca748bd7e02e2070ade41e7f925198dfd9cd4f0131628cce973d859e0f6d564fe6e1d83e1959178370a49868304fa9dfaf))))
(br 167
(br 174
(pk 7 22 0x11869a586db404cd0d331541b760703c0770c45afdd11a61b6cd2c552dd5fd068165eff87a9e1b1503b6bee6a098bf9204764e639f1a17c4c8a11cd6cbbe1d893b3118aa94f16021f15a076ff1a6b3d0e7bb0795a8b5188c5eca7fa137c6aa6d5681c459475a75085796370746d4f83126fcdfdb0d1ff18ec9ccda2ecafe9b6d4830fb2dd12284649c53165fd0d9)
(pk 9 32 0x6e4763a89a6b1fd24c37dd94369322451da4bd182689a6bdf20ea4dd45844c3a6b375e733ffeaa49c4503846c3be506340ac6e6b7c3e18e8d06e793e1d08c68781d35a2e8e0d5fb3e1fdbf1db18684b6873341d25cdfe7aa43d16632720e8e2a9f80f8b31f9cc393f2ea483e4a40e3a65c6e58ad06a2c1339c4e9fb9e1b0687ccf8bd0666efa6b51eec1a03ef99f023341d97014586b73ea03c694ba8e2af51eff463cd17a5393808343ee7a6b5daa5880dcd79c5e46a951c22c3859a0caed0e2ae799fa11999a0cd9f4209bd44e286a705d9ea3a0c0fb51a52e6acf8d4553f1269fbe07c6b4c684f715a738262aa97378d68edf1381c041f7cb6e6b01fcd3b0547a92d6620ccc3f5235107f71abb05a497fdb6cd1d0debf1a5c9e96506d0a485cc64466fe0d7dc7a0d271ee74b35509eca09e3dd5383ebadd03e3332ec5ea9ac7778d29727066dfdb898348adb1544d3e31a10cf2ff76828ecf111d8eed36a7c7f02f53721f0ce840ecfd460d69e09f66c75f97f24743d4f8d7fa35a12267869d562932b43c6d87ab83af95080a648a56a4c62345c333cf136dca8b65d9))
(br 177
(pk 8 27 0x36d841b9d1feac1a73c52f0f9cd55ef30ae6196a01f1b844f25c0751e6b1aaf84ec37af11eacb06abf173cbea7acc199b762b99a4f82b573c0ebbfb8346a1f0c89c0e56827b4c66e97d76bd665187c137a8bce96b2196231222aa9064bb41b101027df8d71367d17a8130f87ba4caebbc0bb67f24cc72cbf6de6c928e4d7066598bde0ee7b1cad167af1ac446e22a9fcc3b9ec7352e6bf49fbc36aa18c1ed86c03850203b3e659ad481e73caa03261ddd81cc924f182cd468d586db06bfb2ed32c07db2709cd57ce22b418089cbffeb29fcc36d97f3430f96dc32b5e70da8e3302d1816cb9ec70d43ce3e719afc726ff8a82c681588555f36c9ce207081ebb5498911d)
(br 192
(pk 9 30 0x18a6f04ba65b9199d2f3844e85a8dcb9a4b3a351d1aaa13de741b537aacbbcbf098679a371bb41b9f94f37835ad181e4a35220d5736d1c2f85544e2955498d27768275f230376e5c1d027c878cfa386b69d67074eca3ab89506c28b7398cd4a81d5fcb0c7188b6d9524d27939ccf35319aed59ccd0fbd4ad071648762c2696cb49b3a796d8cda8991a4649b79b9675b79a0cc6b1529316df11aaa1f548ed26be272e46ab20e2f954e2498ecad03973669bdab2a489f68a3596a6e22da8ad5f5586b07b9c4f8d76b9e546a49075965154e7570be341ecfcfa2f65b0ace8b0d63a066c476cd6a46bc1afca2c35b86e71283c1d353b6165dd807afb51169c3f5dff2e8358e8b1d3bffb6830adb7842f8d63cd0f39651dab79a7389d9b9659a3b63748e91ba498b2cde6a1ba7eafd66ca71a8dcdecb2503fb4b2cb1a9b88839dff631d81ca85)
(pk 9 35 0x15ef533e357ab9c164e8ea8b0d03c6f09f87b0b2e3734b91398e0e0269418a333a7f57b7e6e594766f9ce21afba6b27ebf73d89ce07caf7d9901ca81e6e51d9e097645585c1bc5b507c7a61f12e6f393a1904cba2f1517cc7467498f1cfe371bbd6779c683364330d458f57e628303823151557745652ee3114dc1ed14ba98a0c5e3915c26734e6618c6beb381cc4cbc261a0de7e880fcb65f42837d42f853a532a399a56bf8ea2a0727dcfbb056373720ade79d14bf4f9fd643d2a37698c88d99118ed745966d67d7ef3a2ea422c7657a844fa8b4d65c8393ea9595707aea95a6ea8db435fd258acdbe7cb32933c2acec52f0c46d3a4c553489d29028ab8ebb1365fbeebba8e2769d898fb90f68c6a45f38c22b2751ae58ff8a31d46d58a639a35331fc5605dadc93f629b5a85c0b84c34a427223f99f1056ead9ca318508f68893f658ea948cca8cde20d638aaf395a7d6736ab2caae0d7447bbe4cfb352965a8cbe632754b0888ea2b5d1fcc7192ea522aca6e3a761891a149)))))
(br 176
(pk 8 31 0x56eb01a57bf8e2a411a86e130cc7bf31c9c4404cb9195a35bebf745227e04aaa2233108569ba856d662720da5f58af6a569d5fcaf3aa1fb91be461fadc846a7934ad0525d651110e21610f0e6762bc8dd265c92170d2bda0ac46358d89441b6f5d1c6fbd275f54fafe81f85676d0715f8cb386a4388a0ccf9d839d1ca63f9b6c03d2f24ad31fce0b0687646db05a4947a5d04ad0dabc4ac4632322d857e833b153a525b60b79cadfe825e735715cc775b2856730841d263c1fc3f08ff7e3b13b1a3cc2c5767bbe480af8e93e6f)
(br 102
(pk 6 15 0xec28172c4ef954b0bd4442d7dcb4a1c76faf539f127a87cc21525f2d40a73ed9cf2f1a951aed)
(br 82
(pk 5 16 0x1f5527f71af1a87dea1f5e76a44b21e658ba3e2f086ec76da9915)
(br 115
(br 152
(br 166
(pk 8 21 0x562a5a95483c442b23d2cb620259330ab1ea320f3f03c0e46591b036cfa0feef349934d529c6e27823d51d96620f458d1889a6e8dc203609888c35b3a2103b55f1889d162f36634b3851e0d6f91825bcccf0be5823cb6875c969845e7446858c634b997416bf011381d522f49ee2c23b7383bc67f48565470fd39c2ccad44b3a2b35f2ce0466cfc5a458d84659c3d0468fe0f59c23bbc2f1ad885)
(pk 9 34 0x1da09141b7c04cf13430e72e78aad38ed52c61fa2e5a97f9717eaccbfa32ff7d521e54ecc8907ef01eb20cb42351c421de35f8465a6eb3f8b1988b5f8db7c4626c6e67d47498cd9fa0c68738683b22ea936d45e0b745e7590da8e8f33c66dfc228c3d858904df30c137322d58e9ac057e268c71dc40e93c46bb86c52f083c42c602395f8edf434f06c46b33e41618b1ab9c8239271add8c76a0737fc75053bbab897470c7a1c303f9aee4d5f82dd11c9b9c5a3cb276c2357c821745a0d9f8cc5a0785d9f8cfaf2c23038e73b1ba3d7e2701659297ecb79aa4c5be274161890ed84bde66a5cb2aad46f7bad476777cfd2d9f9d6441fc657fb6316a2d65637bdd64230bfca733eb237c42b38e366d9fccc6aa5c8d18af85f042d56834633bbfb39d52509a16e351929f661daf98d5a2b46878197987a4b81d846c4d33590b38b008341ffc7b36d8e198afde6df16916be251d2cb99a8ec3f4be135a9be1bb308937e33df2fc69d26ab3ba22d1ada7894be82b2161cc78dbbb3130c5c485))
(br 122
(pk 9 30 0x73badb30d5f85fee2a3747834c3a4c68bcf48573f0adbaa39ce2efd72784f468934df925b506afc55a78b4fb83c36ef18e70b8aaca8edadf759358663836342e232b45520da9860f30682c7072b32241957b6ed9f3685eeb6189c2cc61a7699e1b17aee1aefd462d351eebb2fe0da751d8883fb82c6fd11a952db8fe427e0d6e76a393133e5cc7fdf7111bcea3afc362a93c28b03b310f0d83b17b582276d49bcebf1522a3bde56869281ebb74512738c4698def5daac6cc6162d1aefa3d16be23d89b7ee568947af945b09fcdf6be60b46e9db533d47010395a31b18231a320af8771216e7eda316d168db7c15ac98c5d1e353dfbb09e7c520cb4dfbf05a2df234c262cfc722a8fe346a5a896d5f847e5be3747ba356155598afe1cdf71ba1deeaa3d467506bbe623d0c8d16f98e70dddf19f418d82c2e351661876c59ff1af)
(br 112
(pk 7 22 0x1102f478c5456f32876da3bc342261076fa9ff2ffb5058759c82d35ef59c4a8915bcc61225a03fefd692ef96157910b525ce7d4499f6a1a691248ef8d7fb64af3a90602b38375eea9a44ae91d6df073e9a50789d6617c9d9a4fa890139c5b8e8f)
(pk 9 29 0x1fdb417b141154c3c198cec9f86d2603fb9bafdf1b3c56f99b42dc469857c83a936db54fc70be24070bc0716661c553f904ac3b568563a4c36a920c36a38ef695ea33758e6e69a0701daa84f1a18ed1eef0d6753d120f10af8e7cc741ac8ac16331ba3512170b503784da3504dcc982ec6fc05f6cc30dddb0a41b3e1b13feaa6dd489a347f5d5278ab5478d4fe49aef920d977f9812e7563cb24cfe04bf65b1c9c09e345e61d265f4136b5bb17c03d872a86b5d88c0ea35e965149e5e76d51da89d7e443f88ae5247a16612d296aa930f0605c70ad134643e2c22460bbd870b7e6f81187cb9064e930832b0d8d5408554a0b2e276205a2b587018b0b30a1ff19344b1fdd23d034ae9f7618e38f36c2ffb3ed41bd9a48ff7ee8ed15a45f442b3f98e07c5aec5df465d716526b69fd1e021527f724b1ee67c5abb6297524dff1c31d4324d5dd4f3d20d7522c72c367834bf0d0f18eff69a593f368d81b8b4d2ff2e0d913693929025d4396de8ee4bb19f06cb8f4c36db6d1cda6d6a1583eefe41593754134b27e1edb754c51e5fb7cc38ff05d50d1cba28f315dc1a4c7fdaf91b7b49d470b36a2c4262bb65d5244c88686c1da7eb))))
(pk 8 35 0x2d6a390be33758a3d26a24448fe20dbeaec65cd9ab567451a5a739862549a972eba269011e89c76a906a5dc7b30f8d37e3ea3e0fba22f7f553840b1261a384d6a441a6cd243e1dac911e91fd5072ac56051a0fa263d190fac44fb60507d8cafdb3c9fc0b1e6912a8e8954e58142ac787b87f88be0ffa80e366d7180e36ec36635a8bcb9aec44db16beaa47f3d67305f9e35ab69c323592c50f2485c8a67d7ec2892becb6dd59909388b3b33fa3d7e67c6ed0d5dd54b9737f5778d7e0dbe95)))))))
(br 123
(br 152
(pk 9 32 0x8f17f28c2335f03d2af56ec5046ebf5495f2632e17095efa22058945a0c6fc502d1cb90277605938cf3085a502a6814af2357026c4f293ec46ea5b209d76c5ce23c4ebebb7f8ba831179aa769865e7cbab2a8cdd51d057647b1c7a11260a10f473fc5bc78dc6a0c44af420f5ac9403a84d3c7154349fd4220393f6f987096dcd5eb22362b58abe18619bc7b10ebb86e82de74a5caf6b74a63e7ac4c9f5ddac0b30dae3d8a28ec59e631ab27a89cdc8f4d31e3f3c8249a10330b4b857b13e37ca7481c792b0deee6f175344ef573d32b2c71b329e61b98fa63d8840e5f79ace10a7462437a1110e69513297ee823c95984eadbb1548720b1a5aef61898f856b27e2341e51544105ca6244f7ef88b610a5662b0a0b7405ca6ea91ada12857fc355d8c09ec648ca44c5137d0820722dfca3dec63c8f1a6515b8dec1acf0c8c5a699331d8674a4e3085913a52b9bafbaf6c692e71d16ba51bf9e9d)
(br 177
(pk 9 35 0xceae2b8843927ca0b0ccabcf86fcf3ce16b4e6de336ed282be63905b8a3caecb255459cf2de31dbabb8655c279e973f3fe2b8a9e51f1baea1b95c74e2a549656699775153285aefa61ee834d60223e7d2827c2f5339cfb299478cc20e3effccf15478269ac9c678ce7b1e39846409ddc73d7d86dd5216b6fc23315f0c52e16252b089c843339edfe6920be509c1eaf154494b06335d8656e36610b958361dabace142715c4f874c69bcc7384a3271dfba26079b0f6b529382c1074eca5a9015ba33a0d1e1cbd20b2eed310ac8a9bc09f7579e508436b58e5676996be7f9c830e9994b5384187b593bce19f3553aee3954a962654a3c1e7f8cd9beb164985c8e8cf0d6b3a4dc4ad19c130abfc6c468f41947b5aa7097313add131a19d6fb4698ec098ec6c281d0d8527df719e11ef57b598436de5aea4accf3591582d1fcf0b7211773c1e6706c0df98656b6e8d6dd98aed35947aa46e2d6dd1e430df782eaa13f9e8f34b04cfb9c8cc9c93fff4182c16942b8e70db89cfcf88402c5c54768f9751be1bb9f71d02304f25f4ca2d6751d35884f7ab334b6e1b3435bcff72e609939e36d49bf)
(br 187
(br 122
(pk 8 32 0x36b10dc65f5fb15ad4baec7623f7ecf36afa0df233fff3a58aab1d53a7c894c7d51619eb5fdd773103c48638d1e1336a3c2c63f930c9f13aad1f0eb6633db422bff789ac91ef90c7f7dabb1105b15d17ca2dc45ef63d6d63b31a75bc59b5f9f3d4ff03ab834ffa117de196bc7592b8abce3b827dc2b1f24c827dd7cd13a6d607798ad0601cab108ab8ec11345276b1c9727fbfa0733da657798ed9f273cd86f945836848fb1d6b3784dba36dac3a6e3fd761b51c0e05c9d9ad657d4384936993a67)
(br 117
(pk 8 31 0x1f713af2c25d6527c4512f0c67d0a26c77108de9a30dac93e3caf99f6e6618979cae0f0f216845fc71daa526bb094aa04ac42bfde18c31e82ca1cae3b4db32316db58b5a77e4e2f91a5afd45c92c0b8513772d62ba258b1dea0741aa476c2224e18d093ec77f476b5bd44eb0984bbd8e43bc9dea3df11ea26ca073130a4aee19549bd8e3da4df23b13bd56b574c94293646f4904c2c5cce3c81c19f29968479f5da65c238663bb9760715271eef450c96399e3703aecff1e73b44c7b2e9e4360733c6692711ed6b19928ea151267cbe1127630d18c9c37684e33f2951d)
(pk 9 27 0x6ea3ebf0958c6e99274da3ff6b558b5e163495d45adb45de463e579de8f2f33458ec3c44e9d48ffa8a363a4c5cd13a5b49c891b93a8f2a274d1308d63618e3a1b1280e8b47c72c759898508ef48b5ad8a833c9fe9315798ed9f173c4c7891078ed13fa3b07836b9bc332908ff8908ed665b207c227074b38eda58aa5d4dd712d68313a268f1ad1da4dc72919e488c7d55c6f6386b59e8459170386cbe0d956d47af5424ea7c20a4d4744c7a56a6b10e217a8bb69b63d7a8331590edafaa0361d5744cf26509974cbb5424e8513958c56b44a920b27e9ac568306b786a92b526d12cf856b1d8e95ac3625bd8464d6b7c826c73e87614f2823d172ee0a1b59cbe223ddeb78f3cb64f33ebaac75ed77711d99f611d0d6aceb2bf2f8ecba15b4e4571d97c451315a7c577c9e472b21d31a12d6db324c99bd40a394e99c1b6d1a32689a258ea13fc93b5a0c1e1ddd97bea073145be43a34cf)))
(br 160
(pk 0 0 0x0)
(br 192
(pk 9 32 0x39c2e26182373a1378df1219e0fdc16089da0a86f6b23cd8c9d651f41099529d0693a8963a0d6417ea615cc5cca53927557131074a4eaf61d3eb0a0f9f30bd454560b716e6bdb3f5d874df278579c9f5060ffba2d1f675127faec0e6893ab23b31c149ef3fef3d41a4e6e652080b959f8951f34a0cfb84c7b24f98b9e23038083cc39a766133905c5971caee191520c188c05520f0db3847fde76a383c350529ce7cd24e6130e6a269418c1b3aa43432a5898c41ecda13898542a51d59a61070b5e412bf08fa4ee2a909685cf1199ff738474a4419c621512af590fd129fea53a5d086844643be7d4e669fe890cefaa54183fd55c65669da24ccba895903af4ae2a2b638f231c7ca11c18be16b3e144c3eb1ac8adb37dc298729a2830d5ed253a5faf4083cc21733d7ea65f22551c1e4f81eecff0c60b558cd254a37678ea1526cdaf18f127f80a2cd2cf98467275482e33fa867e78c7c2f509cce440a19e1786ee7bcc754ee7c1a955e1a027f83ccf5d97f8833fc93a0d491b8cef54bb4313e8c7358f957e1abb19ec7266bc67c23e8fac49d5261f936b37d4cd0583a1d3)
(pk 8 27 0x2b8e8c49c5723ebc34d131c291e7508faa7f97318e42de15f2a3ea53fde40aba13af84e9f33c0b138427bb548fff5014b9a52eab1bcfa4f1d5952a3e22f5787041f5872a52ae6167bd49fb35d53793e5f5d83c94d30769532b209b1c6679418fb8cd1413fc15c945c299cb262b88ea3cbebb09f18cef302c1548ae34d366fa8ccba6f2b08817e8e17cbeec5654caf6b22b151d53a7dc9c887556cea2c04ad41baa8557d2b8dc5456d798ec51e67a25761fd3791a54597363738390da54181d52c6bb4e8f0c9d1aff04ccba951e7d41aec34c4d1f5e78355fb8d0f5c6a51769a657b0e99db35fb29882ed))))))
(br 119
(br 167
(br 115
(pk 8 28 0x157b61ee285c3b2b4a5d136cea4a63cd39551dd53c36d53da82386d63533185a85cce36daac85d1edaff1ae68d59a3385d1eb76d15afdf2346b27925b89399a9b4e27f35bb36f54cdbf5faa3bceb7389136aff8cff2714d36d48b499dbc652e02bdb098525c347693c56da1decd6ed4c30a11368da34ad9abb064cc1b1379f0689e4d519c7ff55ba22f16e362de894be4fec6b5b6869f270cc593cd79f4a13694ae97bca2ada7db6535aa55fa3b5f857c4047549e619c814a5dfcff1eeb584f1166b298618c421b833fc64725ad39364879479ffb6bdaf4c3d151c726a3593cbb8320faa8b783924189635055b8e46821bb3ffc9b7cf1ff64e2a91541e222dc633f5d2c1c0f51a8eb767e67c7547ac9c57b01108041c2a0dcfbf24974a5dffb309)
(br 187
(pk 8 27 0x3e22d91d866fe61e599ea336813b71e65b239cb33cba4fd6b1130db464a78847b03bc307ad6224d9b7561163e4b2ec2eb3324947c9e53db67557a8aa93c64c30670a977c99f6a253b66d8ce0f05cb6e844b2d79e6de20368b24dd4c8e468677a5e9dd4acd27864da7b0ae4b6efd1323d74e7b507be249bf40ff513b6fe47f992fce4108482e582583e3069ff8c7b051c369c2e3d35e24fcc36db14db2118ca466a7b293e5f9c87b84287993381ca9f24fb6b08149b08db69e01c26c815b6078f02f8f9e496a6d1a1588dedeca380a5e935da0f051c8d46867c40a1ded0af1479a88e352e2877cc96f1f38ddd594e2de5d40e33a0d8417bd94f920ce662ac30dffd382f25293faced94fa5c831cfd9fcb0a9e94a97596db5d3)
(br 99
(pk 7 20 0x1a9b4676b6c55cb79bdb4e3261a0c08064b97bfd2f6dd1bb52d982a1b1a5a6689a334a58cd4c56466f598a9f347ba4ba8ed9a0cdb53e708489bdb4639a6d4f8a8ddc6bf46fa9228e4ff0497b22618ca3efcbf04f1bc43fbb6796d374dea78cfa8178989f196365829c551e54b536cb43e1b588a81c1292e037e5cc1f2fc89a828b576f529e627916aec15b46e97)
(br 195
(pk 8 29 0x19c1be57e3381c1e3fdcf03af58b763862a350bb75567f66ad60654399fa27ed0cdbcf526e94176d990f626e88e7a260a3da55add18f590176d215ad060f16877b31aadd57a323902b34cfb662d5eba2365dae64195a07078dde0acd6cc36bfe24d6f913def44c5af88e4ba6f6ffe330be4c7c43e38e3595fb68337acd4c8e1a3c278f5346a0ab2020f9357ebd1ed3c0f8b4cf86ccb850382f7edabdbd9b4e79fea3af4b27d7b62f9294ea633920ed67cb78176ffcc9f2fe09271fe7f4186efcbd79e33867cd308502d3c3bda09e2759d997a582aa4fe3b775bfd3)
(pk 9 30 0xce5287afc9a419593e5fb7a8ed552202529a8e5b7b416bcdecdb0f872cb626d330ccea3f8b4e910a9ebd83e126d07d7eff09c27c68f269d23c98ef4bf566374cc8fe88e1be4fe8b80ed36bfbdff20c74aa71b0fa89b04e2f292f45cefc67f8c9c2325c7bb0907ea0263b5a8f9e11ea5277abe4886c24273f5077b58b3f5481c04b9a521b617f83bc61f0554a719edcd0cda6020f85d96457a9fd4a8fa7f1129cfeeffba3b429ff9b66da6d4b29fe5ce970ccf57ce32e89dd107c452d11728bcf3b747f78a520fb2b14a8dbea42634d1176cc214c7a69913c63a91524efe113b5fa628120c041fea19cc80ec46dd4bfd4f1148f73de337147a940f53b59d3fce7d063dc05859713df87907d4a6476023dd7f293897e4e126d04a64b46de3b5b35f2109c5fecac607698f766be43e24ba3f6cdb211c83c36cd6513fa7b1a6935853d3887b9c4ccacc4274b6ccb981defda028980f84f526c5a19e526dcd0567c6d9e88ad419c633b668fb2bb)))))
(br 152
(br 163
(pk 9 34 0x4d3f85d84e96a530915958d25b67bc13610e49d8984842586af88ab981763a608894465a042259542af3d847badcb446f7a65564fa8daaab24ab5af973786169e69e61f38445f1ab7622fadde733e5ec6bc341ff45f08add425bee2f9eef0d85a5a8621a230b3528ea02be836113a9ee7b4c3e2a488683ec2e702ee8986455ead62b138757c46a7b09ce62c1825cb96783552212e6c504cc38098b099d0f825b9f13825cd25cacbce738d8d40fb15aeecbb03c7baed85a8555cc04c3e18d6944233c9d7a1d5b838356bcb3098a9e3347ac9bc1f1d4cf6597c739ee67c37d476bf39e22833189046c9bc36d3a64661a0f8ad24e79544e3561635baecba1a891d3a57a2d6463c1557d9e35a7afcb21dcb15acb0d07689ea115fb09a83d6e11f5622fdaccf845ce03dd8ec0fb45961bc415afa9e07954374e49c2af86351d32e0ef188463627374cfafd85ce350703e1c938742da93740ecbee60e9ce020f317860e9c9a40e277bc689a7635d32e60e715b68f698bedeb3cf30f1af)
(br 175
(pk 8 38 0x1b66a53db6f99acd54bb5cc36038086c28ec33d4fc61281f2c63292f7c4c663f23f81c9b1b796a793f65066db0cc67c8bb5094c6555fb7033b69a2706cc65ff65a3e2e5cc4e61d4833edcb9bfb8c6bf2a56df3c2e60a7a2fe98ef097b01917678796b7eee8baa67829cd15924cad460a5134a5b9959912eab4971decc5fa924fffab511f67d3c33fe574f9cb2f6677e5aa927fe4b8e305ce191e7a356cea72c9fcd22b6ecc4d12f93982e98323dc269938f9a7a3cde6a378da68d)
(pk 9 40 0x75d965a2bd662297f4c21ea5de71388aa979db9969c59f4903e9e20efc2be169eef91730397f6c1c8eaf6626db7a4a67fbfd0f3f9731eef0cad59c4693316141ba296d8be4e12c22b9b58be26d4398d9e118f1a9d46329658be3122e37f8177f889873309b65dd8be7f8edf2f3aec25627cdafd411dac3acf88a5fb22d67a4378cdfc4e79bd6467471b645a7096b397d8a67b88ac6627c6d2953da2115ff125d838d98941359cb90e5889cb4d9e7e2f9aabc9074f17e4d960eb4425418d85acf8edf2bf5db8a8e071a0b98c190871b55f08d90ddf7b1e72c3fda7612537978bdaf8398d977a6333d7ad553137bf80e4616ef6d81e3c4792a481c466f1db14567f05ecba45edc4fe2b172f997b6c20b9c88d64db8fbf0b57b711c964667f6a0f3ce2fdb0948c6e8edc57bbf1ba9270ca38aef43d1ce11d28c6ac446633b5ecbf63c236887b869e16dd5e4d)))
(br 122
(br 187
(pk 9 28 0x2a619fc096bed51e07312f59ed3bd4222b3533cdba98b4e74bab1f04db50d2d0aa13612cdbadaf6c8f07b195f5e8f227a28fe8f94892daaacfe2f8ec4a1a0292cfe321363d8999e6da7afd7b1c352e7d0ed91b63abd813d15a9b455bcff0399c4508ade7f33e83615954a29dd554ba527d6a8f0e86cc4ff03c483417db0f8bbb59e727cbd3c3dc94aabd99d7599e41cc88196a761eb783dfdcd788d4f2be5d9bef462363ce55378d17c4aa7af4f2ce9fc56e3d5da088b99ea78a974b79cfaf0c5ed4b5fa868b57a0de21e02e5769e5ff89b69d9f86c56ff0443e0c6d0d252f8b552898891f3516bfbb353d1e7c9e8cf21714187c157688d1c10af9f5e754c481eda2a7f2faf60e17b697f6c18b3c157facb3a7f6b553b462765f1786b51d137e5489b34b4a4135937b47185f319c81d84c3548ce2ec51d4158abb576a5d8a5ac8832bb51af8f2fad46a67ca42fed8e4cf44d58338f57f88db71621f0dd6b7b03c17b562391e97c0e4d88a3d3757b714f97b252c69e151aa2afdf226d12688dd3)
(pk 9 32 0x7c0f8764e7f9a256b0bde673fabd122d39de761d32bfee4e6f90165c6ae9667d7ebd36f9c9f98fde273e576279a23906d14daf55f1ea27c484a5a6d5e9a2670cfed13a24ad7c9fdba340fa0e6b0346cc68d83708357c4abb34b0f8b41b2212ed8e40eea43e25448b577b9823e346c041b7b52bd43e0d92e61af57e07f08b576396d8b331b88ce8f1efef01b5ef3a0cbe3ddb61f6d69c5a395dab40fc9e35450343f35836dd27ec43e5520f5ec3eff06832d6bcc333ebf5ea946bb69ad2781eb98e48a0aa33988c913740f9684376c25e4d06898c9a4ad41307846bc269108b75886fc2bd5f8e64f1d8d9730b55a344474c23c4311b47df70f8cefa08fd5b4d17bcad578b41ac2af111eaa57ed60c25ad46ccf86b89735acad3f8ce3a2d617b10798ccef3e59d306ab4fbea619a8f76cdf2bf616d9a2af7bc190f9343bfd))
(br 115
(pk 0 0 0x0)
(br 69
(pk 0 0 0x0)
(br 92
(pk 8 28 0xb85f1bcf13a4137454b8f40bdedba2dc5fce020bd48456abf7d05c0fbce03b4a97b0154a9709e7d30c9f150145efd73165a8ae11e454ea0aed0c6dd9ad42ac6145da3a78c6548a22226dc5c9c06c2be8f49f155f8083e271f7a293b7a68f8f37a8f12979f36fc8e189d845f2b589bf4cda6f3b34de51f5ea3fd41b0d73854841b0d7f4fe1387d7a7ad3cb994ff0dd10c8851e07cecbc79cb)
(br 117
(br 187
(pk 9 24 0x592ef55f4979ccf988f0cdbda67af86cad1c355b29bca9b6f64ada1bbd7c2f4f9ad3fc13e646a6e89f192aa305465bcda34fe0c5e5ac91abc3ab36b3d94cc311b064554bad692bd8731eaac72ca67db6bfdb8ce90aa353381c34cf3fe526d91421df546ab49b231bcf1033afbaac22f9da8e56aec621f2257692c76b251883825071db097fc725cc6e998c648bc3db2142a8d13eb599e991d9fd26071ee12cff754ad27e1a0f8781d912508af81fc30ce5f449fea45eccdb6636a39651e8fe25b59f2db5f2f764226214156d6cf9646771bf0dd19453d47637681e22111d99e7f03b12eea99dc6522e1a95590b8b215eabb33e3694893b46814893f18a7cc7c4696d1a78b58c48a27d41e19ded1336deac6ab44d485f4faeccf559be9753c2a227503c677d18f6a9e342f8bf127)
(pk 8 35 0x6352388d8d146e22abb4c89469fe22b21ccfe61b29c69e920d97de75d8954f7939c7b87ca79d4026cc7b9ff8852a44a2273a0d765f9ac03fd0f209fd16aa9ce8f13a472072730ef1a48c2be541a67b3e7f2fd8635d989ccfe3513d14b259333fbd49f2b4cf88b8d7300af2199e58a646c3c8dba4457f029d4cfd289215c4d461ecfde088d93be8d540ff12a4edd1491eef92a55afeaff680a9498ba274bea48b973b189c7bb64971b6689b01318d27e94bc3652f99f7abeac93edb3f8c2374a926687a0d35bfa3d0edfd27549fe688d41e44332a4ec37682ea52a2fc499c3185448b8f44565b47d26ed607ca90d1b2f))
(pk 7 23 0x369a832d57c670b36d1c88c5f3d10e494f9b753fa8bb6491a1a851caac70d94ccda54dae90db1919915ffed30e235fa8f183ff1e10aec6615c64e479af104f766af0dc4667486cdb0b963746702e3112ef5ed9439e20642b1be9b67a1c49d7c3fe997abe5e184b169d211495b7b4278f3e4f47933dac392a1f76d258b5279c31ac904a93497c9875fcb17))))))))
(br 115
(br 167
(br 117
(br 193
(pk 7 24 0x6f8dbc728c2b7fdf0ab206d961b596be7837e40e6fa9e3b1ee69a1dcf59038cd4f0dca407df674462a8f435aab3f5d8249fa8e38694b9ef0cad5ae0d522e61a1b2b5b951c4db9ef0d2927f6e6686cce03a52cf9f71fccc83d550cfd57c87e9f365b6bb66ed)
(br 93
(pk 7 22 0x188ce679bf250e2b6ecf292ee78665e270f253b903edcd68a1d4aff04f66f44c2bf19baa56a2d4294e1a93a734e330933c1b6b0d66a533da744722ada1e96cfd313fb294b79d14e61bbfedb0a1871630efd6b13916f266e1189e76ccf6d36dd55ff7c1398b2d1635adcc50d0481c7af97f6f9ad5ac0acf6d19d9)
(br 174
(pk 7 26 0xaa7111aee1e0738c19ce8b388d3cf9731db925d438c769bf24bbb7fa217e4671df0f03837695c636e6df441b647fc0be36fe59b4765defd16b765cc6462ccc79fb1dfb2e73856ff611d9e5d1628ddb6592f28f7c2e6e1c941b6aece234c32eb2ecce2f39c31dd7ee8a763352eb894b52b29983bbb95)
(pk 9 29 0x1dadd425fadc89ce1e0751ccf39e2f39c72a79d977df08a6b51d6ea133dc47b465685cc3c2422ba1d8da95968b20c6873f888b3b1bfe35be12509ffb9c6370ff6b6485c8b2a03d287607222b6deec3ff12948d2e11cb7e89c1478fc456c50b8132455b6d39f7a5ce3b931d29cf790c3fddfd96ed7e33c970c44ec28331d952eead0ba28b0237fa1b70884a4bb7ccfa4b2fce14a46e795c4e62b71d8c3ca71fe8c3de9c33c187a53f070cf4b910e78f5854a6239508789c8d908bbfe1fa1267dbecb0da9177aee711585f1a4877643bf3aec6e7aa3f43ba5c73c6e5d1cb2a959e52f16e5b6f913ca5297aa495de52ee4dcd2e528fd38eaa9d53ba9388833d9ad6e47663f77552b43d2c2e0724b86fc4f37619d96537c8bceffb433b6a94278336838cdbe6dcfd01eec3ee4fcacce99cc4d2c2eca22fe3d3b913f0733a170683b73d50df2b03bfb7269633d2e5dc6c27f16dca4bbe73f4ae7c87a5b3f445e703b08dde6aa33a0cec711bb43f343385de362b2bf8bbb0ddb35e769f1cdfea99ad2cfbca44975ca7e5713f4ce458ef3f43cdf9ad656e19c92e21e276f95c8bc30cebbb37699adfcb1261e49bf41988bc671db344492e4e5decd2f6b))))
(br 152
(br 154
(pk 8 25 0x841eb1d29ad0f74fe84cfb6663971360dd8422d4972e6f0c1682e267c55df5485ee9ff71311379e63dfbb2ef7862a88dd53b047079d0777609e0bdf16aa43c83bf2ed4b840e696ec760b494107b7d522ab3abf74b09fb6eec170b2ba3d7e2aa8eb294edf2731d29d26ce8aa2d590b44dac9183d7f6e1b8ec2e94e936387e83d4a12c37cfcabeaacb595b8d9766b5841da70ec03bf7d04462d10b0b3f30b105b8d95b32fe48438f6e67c1ba10846e231586c1e0b5284f169887386ec3bb2142b49b760d85155854bbc309a92e67ead199e41f76622a9430645f559fa39cad5ea2d473c977adc1eea8aaf0c0ebfbf46b548c4b50421d38d)
(br 174
(pk 8 22 0xbb410addf5d97e23330f319133e62312ecc44b011aa499f74b0ef7c447f7a4841887dfb3f4420f4a372baeebd6db438e45e1e9693dd16cdbe07c215abd81e2c5a020f33e03bcb988c165de11a3de4210b50133e2a98c3c70d057e61622b8e42ee915a0e229a0d6cc8bdf6e18f45e67d76cfdd56aab3acb91604bbc274988d86b8e5e9b8e57b6da94c7034f31cc7bb3438c39788baa2b415fbf8cf8dd083446a7a85b34118ef872459d45c78fe6a92a16345d9)
(pk 9 27 0x4923c64fc1622cfdb6a51ddd8056e5767d044e8f2ef596f8aabf31825b1c1ccb2302c06c825f3da7a3826da1c3588ddafc25bf9760762359c18cc5a630598e1ac7aeaa17b1c7acac39ad31b3cd39363915b2c1ada71a27844ec461541abb06c127eb75c87a4594bb112f06e10bfc306b2e8b08d4bced4a31769a62a935234f37d8cadfc6d9b7be27f44638fb91096232ebfe369d8a5db187b05d16fb2db34fc117a6f67b87f4fc3653c883d13c8c2e44b138d34e35a7a7b9685d8d667b18e456279ad528b58c8b446832b4564fc1b7602fe5ad89bfe187f1a823979d26835bafc05534f2bc931c059185e56fe16b528cf93dc6c8ba3876a5064d9f86a7bf9128cfed2c5caef3330afd521fab741418aacb51b7c341c3c8b5fa3d65840962797339f017862747a6b10aceff5417a1)))
(br 122
(br 154
(pk 7 19 0xd4c5b669e08767a27fc47a68d35b3186ecae8f54af46adc4d81729591e7eec2b3dc60b83bbb5ec578dd5596298f4e310b6b471eaed36afd06187761662db02ecb083d13e4f02c857ba50bdb5a73f76db1e42d4a15a943c1b5deead098434f2cfda7632d)
(pk 9 25 0xf90d0141a8ece8b43d3b69cfe3435808ed2652d7a593f4b25e0d1783f53f44e54a7e021ac779f927d50b93d3dd84834609ec47f235bafc0b9fc761ff50817a6bf8578c39839d2d90bc9fe28b9f7fcf3e6ef13fdbbcc7e18cfe97e8bd226b189b7b6cd7509fbf86bbb25227f77a70f4ae596b4644138d1113f413c8a4dd17dfde27f77015d8af7c27edf0d0963588c675086d26bb2d0f069c7aa936358afe1ba15ed7733d4713f49a0bc3674d557751c67ea8e97279654ac50b295ef4999e550bf64b1a02bb94b19f7b05df81b4abdaec6e2a6a9cdd13aab0c7befcd54c353cd576833b2efe4631a2d745d55ec6e8f15de9b86eaaa5db319f73b09b59755c45a0b7f1c32ee4f17ffa2f3ec5d99d54bd1a06a08adc71af58a0b51db77ef93e7a227ed1f7139c4f717efe83b6e889b7a8a733eda440f41919044fe1a8e6d41c98a509ebdda3604f2933f0f49b69133f5d434aa0d4a588fefbb8af667f080adc832d19d8331bb4584b07))
(br 112
(pk 8 20 0x2cb1846b27cbfd8ad44eeaa31a6dec6b946701c34076b5b967e41d93ce6b72e03d1c0720e3c45b3cd336523341c9c2cc19109631c77541b9a3192c92ee70f2c9ad33814848307be44633e33720719d96dc5907b5aff1ac6fd1cc68317b14162a84b412c91b34343c42c7b5872df59213d36546456e66dac462c99feaaeae3fdd7b225c4eab54a4baea053919f05e217b104bf7b7f180a7879b8c5442b71a353731df759015ac731e06cc71a52df786930389dfe6163e51c33b)
(br 92
(br 197
(pk 7 23 0x1f7b25ef8a3c4e330110aee92c5dc155a79fdca4c4662221105bf5497f7b4a4e8939aaecd6e82bf1ea2c25aa5c4cfb7c66bb4a60c71fbaf633da5d9479fa3d65d53fadd7e2a8ce2311f923bce88688ccf8d6f93cfecccffc9a52e39b8ca303b3a82b75d84b3fc140a3552dacffde83755d1c365)
(br 241
(pk 7 26 0x2ee1ad2de4969fd059ad4cfb7c66cffbdde3868f1867a76c6dbfbcfaff99731296273f7ba227415f8bdbed999f30ef3afda5d7abda4b713d7ddb6e884f1c9f7f39ce2f7113752f6461e2a7df6679ef5768205c8d422aff2ec9cbb9487a06d77b917fdc4e4525be490842167855ecffbb925e6e31b992ba1caee67e5)
(br 78
(pk 6 23 0x6383b34420e1faa103c4b5f868cc463abf85b1de038d9d231a30d68f4bf974667951917ca0adc04ce0d61eac87a6ea09f83c935a74b88ba67bd1adca5dee4ff33c678b3)
(br 230
(pk 8 19 0x62140a1ebf5263ab726ddd86c664966333fee35a8fdc8330b6462a5efd029d4681b1a6b6f61fe52ea786c1712d8b72ab0abf44ecfde4c20a0e5dcc9d16fe686dd5d53371caab8cf2755277c5ffbb62834cc162b6c975fc2751910cfcad1927e1ea902c181d7e86644b7231fc089cfbbfc746dc4b4c99cb23c80e443fde42b15ad5ecb3b63c999b38ef0aaa14b3cdceaa8c4463c12cf2221fa5551874fc0efe6307fcf2076110adc4e33226728cba0b0ba4a4b1d58a67a3c70cc6c5b61198942832364667a315fd479a5d81e65e9)
(pk 8 28 0x6b31e7a2a7fe4a4b2eaf6e22a8f3ff1acc4f38aef1ace8c832ef7a4eae7e0d93e306e4c028b83f1827c92a8dce7e518d8aaeaa4d966327b285dba8c5d5155263596a36fb0b29e930df21663518ce6609e335ed94553d2ab0db6dd86f878bff7b665c32aa8cc2e1d3fe23b504bf07a0f13fe31790aa34837dc544434f22333b3f3d209f6b195a09dd2b7c6c2a5547212cdc362c52d15b7e826dc4ff9b42c8999b2c89bd211067b6485c35d562bc8c41ba8cc44555dc720bda1acb2b5870c30f3cee53f31c778da66ba0b86ad3d241bcdd8c610936796f8082d1ded680f2f65a3dc5b4cc33aaa8d68c6d691b59837531a4c4c726a0b1ef1c54db05ae8468322140b88dfa48ad8b41aec1dfcfb82389e3628166649df0d1523bd74dc31724b199c6ffdcf4e27fc4734ff)))))
(br 192
(pk 8 24 0x29e69ccf5ca0d959d51866a533e83135f70a673ee31fdd4b8f416c50a3a9adb207ee405d3a52bd84b676ec460d071b313f6906dbd50f751a95a736d9108699eeafc9a703be5897273970d68703dda4de1b3a050f33f6aaa933b04cea0c1905a5ac907be0be9772da03f54c2c5fe6389fac22145d2a0f34cd6e40ebb990bc35b597412ef52a5dd1369fe0a8252d25c1e62f9bd9bec2dad9b8b2cc3f3925c42bb8b3b)
(br 212
(pk 9 28 0xeaacb1c6ea36e43f4769307b3a639184b1fe2e073ab161999cb20962e5c877d5769d5a7fd26750d6c269661c46ce8f76e46e1719ac8ce07079884b3aa769f8c21f6b0258683c2b6d1c29fd5da12c150455be2f03e8c1ba93f7cb1610283906344feec050f27ebbd3bf86785faa09e16376d9d578816da1763c4b859c7d589817e7d9766086ed29cc38ec6718712db5521d2c36ed3f36aef2e7cb68f71666d930ffb31e82c7bc19b6081cda8b6141a087bece8e6871ff6dac6aa821a3351bcec2a92e6177869351db41e5930f16a7ef89303ddad63fed2aa1c235db4381c9fa4c671875087816cb1481f04540749908b95da4c76077cbfd4fcfc65f686e27fd549630f0eccc07f54462e36784cf9a0fd1fed9b5a213c8f395527e05df1762eca26c8c0bb902d1ccf3083850e9dfe233f81e0cca0b371843ed603817199c05f155e6964cde9)
(pk 9 32 0x830285e338ca3dac7a4ce5b8ff8c76837592e93fe52a53a731fd12e67c1f4b12dd1df1ff298e6602f7faa8144207498b5be12ec8173319c0e937f844be35919b8e8766087cd949763fc7f89e69f1c2a65f23b5ba8c9fa94edc827ed0a1e0d322d0fd549ceb76757b6e5f28b69faa6df0c3ac984b038bb317f94bb4aa09eea81c76466db596b1d99c28e77b4140f9acfc59827b69fecb5ec6792220ba9e1b38988dfdbf9abe968b61067cc5ff341c7f61c0750e63ee4b903d0667cbaa414b145539d85f217b1786ce9acc0e67dd1198673d31772452665a387b6e1376adc41a56fb0a2d9d5b9346ba2933a8c742cb97341bc3109cef95b9acc03bc0bb1ea987da3fee4a50749b5a1139de184b2e4078b01f1c42931d5470bd52334ca2d472e42588526cb33b2e235b8d605f646b0d5bbc3416688c1bb58f6b17b22e2a108f2e210845a3d508457306932d6c41191b7089d4a5e8e7b88b65d6e1a93418cc46a1b23381db64845b434f0e0b663f833b44b36888396bdf3b09bb4f217687118b524e96c69484b08c3c26c1eec0751c342598b1dd5d383c906755ca8e9330e09ff25ef3f2643c948965ee09841cc3b91e93b6dbb755e1bfd3f))))))))
(br 163
(br 152
(pk 8 28 0x1a81e9a67c6b06457e3b19abc2273d6b2aafe095e3359c6c26a0bfa7f59c25afc7603061bb207db859179680af552d9afd3f0bccc76f7adc461991620bc89889c9473b66b3894cf7165adcd10730889a21ad52078301de171076d3f1593af61cbfa946606f0b53a2625a93cc27692af5f03c6a4422d103cb4ce88d257eec17d8938d4cf4c5f31f4d6e5b998857403c8b15ada78c831544425626ac3126ccbebb178d0be4fd6588c71c1c93b9cd5965cb3f17d67268859744972738bd0785b911894456ebba1)
(br 122
(pk 8 28 0x5acd139cdb36c940d64a41da84a836b1a2cf528250f6289fb867ad62767cc6265aef4bc8371352b5676641a7839def07fbadefc0f3442f2765d7ee2075b99c18c16b5e1a11f6bfb8ce62be037d54f75ad52f7afd4d66ab057eb71cb66e25662379c1ff739cc40eaf0d3b1b7e7cb41cad6252f79c6a550b90f211195a079696b6886c820e28cbdce313385e3468abd7c39f6c1e5fbb0945fb5c48361ab58e965a82b25f69973a5045a76a253a5d51363dc563747b14cf2e693d4ab71aafdecbb1ac13b3ce19c457e5697382b5abc378e100f1179d065cb10db3f1197894be0d987348d69b8bde11db8cebba1)
(pk 8 24 0x6931c0e4505421a09454897fb8080f674159110798ab3950659c6c70c28b3db80aa83adcbd67416d822c56b36dbf4b77fd29c2b8817298e524fd8846224e653ee17d96db1c6765710d61b726dac59634a4ec5a2701c5ac6bc37594d2d1282253153f096760733ec61d93e683b6e86afccfff43b06850a356ee8b758e19e51363fca5640b13389e96fb784b2c3036374ef080b1deaa4bd6e5b6a5199383627548ee24e2668edb35dbcebb974891a26dbafea4b1acaa5d56fc07e536d7436a913a5393f2f329749f89c36c732b52fad607225b88b359f0830d852b5dffca227670b7226d2927ebb0d635497d5e67d9a27a1d3)))
(br 179
(br 105
(pk 9 30 0x17b3d6f95d963b2d633989ab347b879f4d49ea524f35638ec5c23ff97db5b644baf752f307b6bb7e79e7c777e9523249f258365a33e1435138d1a92f2b8156b0797d47ea8ddf0c897798685b7eb347b86f7fee0efcfb7d963d0d053bddebfe273c9a570b2e80ac2c4cfeaffb8f414b9e63a3dd573d9e0d346a414e7dd34afb58327b97bbf59619faedecd554bbcf9534a92c5693ff7e058b31f6cbd858494bb7c33867f3ed67f0d0f7374af6eb3cd2a5c4a1bcf15fcf6b367fcb70d82a9fd56d8cc68e387b7f1ba69a90ff73cfe93dba33df2ce92cb4bc2bc5cff3447be7e9ca5c37ccb5dec2be279b8d2822af0539e694d1382f6b2eacff97af6df79aa5c54ab73bfb9745195f1c9aa516b6eabc445ca7fe485666375fcbaf77829c16db6584f9c548b5b6a5cbc9a7f0f64f0d492e9f7e25cef41bb8fcff9)
(br 152
(pk 9 33 0x2d6adcd977bc13b74b5a72df3f76c7659e84df138c8fec303a3d4a67e8cd8fc44d92d7eaa57a376f661f31ba3777faa84e8f5ecb9b7377fccf82ad6eaa3b3d135743746ee27fbaa0719bcf0af47abf5faf7aa57b1a02afd5ecbaf3eda3c6e575e8ece795efebf465520a70d0f695259786ea7e0aeffad6f399f0d7bcc3be92aa50b51cfa73066fcb76180f195d0b1ba09d8e0754b7417be5779a8473dfd2ff8f759d4bb6dcd7ea4b54af4bc05efc4c26b51a3d2ef9f0a56ea26fbaef093457e2bd367e626c7aa95ee4f05a899d52f0ca68167a3b02e940eeaabf413daea527d916bfb96ba952e8a705866dd9202dfcc2c7df33e68a3c8fea816059698d918d1cc7317f8b5ef9885b6422cfb8a4f5ec9b249fd6417965931070b27fb4386d88c9a2667163a84cf1daf6bd49eb25606c5ae3bebd136cbcc0f0385af617283dc37844526bb41bde996e603f09556b2eaa4c72def6c241c78dde07654c8ac664e13b7d8a4afd5f)
(br 79
(pk 0 0 0x0)
(br 122
(pk 8 23 0x16ad62ea760d97b0dad6bf84b59c31ba165ccb7f795233de966cd13fe89fc9e5680e5f620aadd13bdea3afd54bcf7c7fd0816253f76a2d0b49dd542df778ddf3e7de26dccbaaf525afd5ecbc5f226d69333f652276d0ed6f52356fa4b30e7fabd760b6e6c25ebf59f00fdf5796bfb82d7b6e9a2374cef36df380b129e8f4fbd46febddebf5d54ba8e1a4f16d905a0f543ded523ff9dabaa9bfe63c965ece18d216f36d1397bbf09fe57a3433aedb5b98aa6231a95faf38f4635e0aa85a253f0ceaf5db3e1afded6fe8cf81d9e041f9f4ff4fb64e5e315f1f76aa92ea6e9781dd5436a3a4d7ea913b4e67c2ff7eda8cfbdd929feef869617bc16fe97daafc4e340b36fdfc57a61548b7cc5ac691a7f54977af5d5fba3c89f36d2f64e33afd3b4d)
(pk 8 30 0x2527f4580ef2f3fc3678666f543656f9d7fbe6f8cb4e332f8d46a5afe9fcbe678b866ffa9792eea7f64b1a82d1878b2b7cef7a4d4703ef86a4b2ebf2ce3de2965a25867e186aff7ce965a4b2f4d1c30cf3fb752968719db44d935664f05c62aea16d9d2ab62b1ccf69ea417fe52b2d527b1c1799f0db0853f864be124fedb12c44b9a9e5eb25f06e16a49cb1ac98d446a57fbe6592c70caccb7e8fbb6d278e1baab1d7eafd521bbfc4ca65dff31fcbe070bf0b8bfa3746bcd27bddeb2a9a537d4a4e7def426ef63ce14f4bcd7662e58cd46e219c7996c815fc6eb536efc61c95add5434df0512a84a16189b1dd55e7c0571ca36297df35add2ce4e613386a52ae5bc9557c8581a9a1abff09878ad694e33925d94783455eeab37ce376a5aaef7c4e2bf9afd7eaf470d6e763d)))))
(br 152
(pk 8 28 0x13b8bfc6e53f6289b49ac8eef94ef7b4e2362c7084295ea3e52ec94656386b3f052f549696414346c18cb4a390ac82d94297a4c6396e2f9b7352dd8afc9fa8ed352a2d264d39c4e5d41fdcacc4189d8e509f8894d5977caa59ff9c13b2bfd52c71282b3e1e7621488c779a4c67d2b2b6ce96711a6985bcf94ac721275ed6e569aaf8e8a48365d904ba244a23626ddd8d5fe316e8bd6e3cf6e0589b2f8f4e96b2f395d5a754e45fd357a242874b0a179add8157c4e894d07e9fe2fa4ebde1a0c5e891a51c88fef3abc7f056222b710acdfe1)
(pk 8 29 0x1687b86c0fe7e132c99cf07d1d12832b986bc895a221af6eaf38b5e1aa5672f19bde025d3f5b9722d1986a0c2587895aaaea95e1abd2dd5128d8af51b6d29595fa0b54ab31286adc374706bc30798747a8ea303d59b88cd5a31edcb3259ce892ef5795aeaa0f2b1056670d5d0cec2931d512af51dd51095a678b4349bb932e58aed21786784c23fe559d4b654bb88c3655cca5a77fe4f1a49b1e98edd2ca69a78cfeb3e1457e17f8c24435cf41b2cc4ad09c63858e995fabda0d7a5bdee71fff23f8516af814be38f3cbaca0aff349fc615f51cff7cdbafd5ed962d31bb071fbe9934b7bd884163fb6edd3ee7273ea4f949b9d06ca4e2d35da69913843d2735cd)))))
(br 122
(pk 0 0 0x0)
(br 163
(br 95
(br 117
(pk 8 27 0x16b05c696c2229ef64ee9e61c5612c1284d7c25497931d733f8517cce12a7e1dab45f070784ac24433fa98d963394f5ff0c5faf0943e17e9f9a3356b315f32f1aca26db0a7e59d919a49f95af38cef5178893988a8513bd59a4fd44915845f92c0b64b918a7ebb2c91015a83e7482933c5ef3b2c942492afb441e3112bce0be599e0f5d984283eaf3b1e76d8565984135f153348e538c35e79f34d1948c4b2158e662957cc2922f11bd49f89d29173382563323606c1b253face0f5de16cd16f51789c4d93f4a445ef634c81e7bc8c36d0e5b99d124a7fe9cf84b1369493f07deacd139a5dff6e5765f62179ad7d08c7113a44ace8bf467f1ad9287d4aecb22b11fc2586c3cf5786c213b1d06c244e90729e7665b4407346ec68c48bf6b09)
(pk 8 29 0x156ae04942795753f18a98f6c6333ae606f19d957d532d3e028cf6ebe27e5227c4f198a3a18f6e4095be28ae6e2fdac3b088c6c89ad15d84b89bce733d6b0519cb981249ff7173a13a589db65d31dbd4f2be3c2255c1f5d9be2d4f158f4ef198d95eb3fe5ff79c5544dd544de8a4f1364b8a5399eb59bc154633f9f27ca11e97e96346c996564f8af7a580b8e5393f285bd7ad9b08cf6e32c241479af19ccca14904a2c6744c9a0fb0afdecc6e267829421cedc9fad633b1cc6de4a714cd3b1984ebe024bcf7de2b8be6e7063b5add5bd39e940981365c0ff3b66db093a3845eb76a39))
(pk 8 27 0x1044117d357424aec60945fa105ff78b092736d87c0db5715add1658fbadcbd5cd9ae9aac4c091b2bf6d1656b720f0260ebb0f84f7aa244a0da8488ceb581f17850446da204c9950fae68ba54559a21f67597354493ef3b345ebb110be12b35e0b4f389aa88a86dca117dfe995efb873ebba6cb95c0505e7c5ecbefcc33550ae1f0d30d8c73166e943ea345bc8a17edd28841b66821fb84f5ecbaaec34a93d22315edd763609413ee9f8cda65ea1bd))
(br 121
(pk 8 23 0xf03db423a7e18ba4ff45b778ffcb0ea465085aff091a7b42844bcdbc7064a914db1e5585c3679fc93c9ab58b86eaaa57dccffaea0a719054afc305a13b633fd4ab6e94a5c9dff1b571e5ffad68f7a9fd14ba5ba841b66bd62ca1c123d8f4825b351bee2b8982327ae9b57fb7a78c6dd31105a78a5bb5ec6d4a57038527ca3093f82bc64f89e6315eef6e3fd975cca13d39a0dd0ad38d93ecd2ed581ea1f0c44cadd25dd140abd865ff9e49f1504d3d1e359bfa2aa5479ff6ad63422287dabb7fd3668659475113c6562871b7fe090cd8c5cd2bfccd0adfe3f4bda0a71e48b2ded6b2ad8d7bc734c5654db04e9c1b2df6c278256bcb1fe838f368ad1452ed1fcae9e9f870cfb8c8abff0cf7b0349b6d639fc8c7f7dc548972b2efcf97bdb11656f)
(br 81
(pk 0 0 0x0)
(br 113
(pk 9 28 0x2fc84ba3393e12776072119c64197480f9a6e6d67c9599a07f0c6a19c64ae4107223c31931485eac19b5a0ce18e965dd1d264fd53aa4358e8417125c88cb4c9f5ad4ffa86c814e17498ac4567680a321fe337630f9a052b6381c0b65b57798a4d5f2cfd2669612de1ad62b117908b0b25e9e1e485e1b4e20c1bb4057e5f8d90a4d9d03b4c7ff26566db234e2ec71d52683db098fb8baef2c8122e3c95adda670cbb10e586296bb596a38ce07cd2dd9a7fab8dba3834cf6b13e7dc6e9e2cc0aa527edcc5f42db0ba8e61c26096e59d0274f2843ca153d77ad62210b6e694f2a942a789fdbf25ba0d6bcb36c1c210ad7783d9701055d8b5b5fe5b825b93fc1e0acd28445721745c6656a7df8bf7f8b41f3550b3506b583d4f5762355285c0ee88dd640bc5c172e2e186d4ba0c33cb296c81ea38ce8b6b4ff94ffdac27e84694ffd3db47f8d483dac765d08ce070107c14b727f6c4fb6ba4c73fc5cdabfb59b69e131a7978c051a0f07ce38d5cbba9e629963b694a0f03a7c5674942ae2bedb2c5d65172a77f7a265e3cd23)
(pk 9 21 0x19a365fef8098bfa1a3f848286236ff06c455306b59b62ad981c4525dbf760dc281c1e997abe4feb59b67f236e668b2db1bf9050f841ddd7ef3aeda71b2ea9457ee5d828aa52df09eb75ac5b8d99c0ef21b6c396ed4cc5da504fbb1ba7f5ea020f999884c0afe5f9b713df1ad92960c2bcd0ce74b07cb915418dda2bacddc6e7fbc349b4e234a461e593ef55285c8489faff6e5645cc52df79029503e6b3cd1b5ae2c6a2a0adb427a955615db858554f9e2310dd48ba14e35e7117a94a6a7a8c466443cda3494958ab2c125d8ccbf42656bcea97f844ffa3a7e3f8f4abaad8eda17658a8673d5feda370bbcfb1daaff19b4bff38ff7e947ea31a924ffaee8b331883f2ecd098e6d8accc9f0aaced36c3bc150a34573736bc866b24ffc8279778eb21236b795c124d8440b6412f503eed7ea94995a16626c549f7c9e73f0688c558a22f565d0662079379a0c39986ed20c882479df6aa8126e048d64f9ad4fc3715f36534f))))))))))
(br 171
(br 123
(br 146
(br 112
(pk 7 25 0x16c0f8226c46c27d5ba1debdc2784c7fefff37dafd2f72b1c9942c75cd0f21442436f334b69337b5a20e521dcf08f7cb3a9721b7d578d473346f318bd9c7e628560579379af7eb1c3fe4fb14cb56a9df47d1ba8fb0ef1d5e6a62adf4cbb188c2997637fd28fa3e8b9ef59d4c7d4330c1b21c7da5498ee0f6252e7a45361857568ef44d9f82c2e1b24e3aa7630e9acc7b887f9)
(pk 9 30 0x4af907e1594c2f1113e5c7baeccb8b334be78737bb34141bdb8d841f9983f3e5258cd744e2f32e618873166bedf4c77be997b0bf9eff0fba72421f5c3eb7a0a4d14effc722b798de43bd4dd44cf293567df7c0982ceed16df0783f793784cdfc26fab57b713e5a68637d58bb3353799f325f7b4798983fa9cd3c621aec1e5e174c50894d7413f388c1ed71f8f73179939b4debb6183f5583f55b790df60f30cd33dd25f46df930a4e9e5c1f81f56796fbfc3d2445dc4c7bab119f2a64f8b9c53131f99f5f7cf0da6187fd136ebedc416df5efcf1b445beabe7829fee4f84e3f69b5c5e941f8da6d21fe4fade92791cbd513b70ccaba5b217f6cc825d72082f9ca50b3a52926b1814e9391d4325ec261bab898f1c390a5f6630875d75526b882ce96bb34ff309cb1f4de665eca6469e32b013d71782cff9217b0a95328617a4db8631f916d29be56e3cbe8af9e0471f3c46433ebcd6e536b938e81d532d88b352663623efd93eb2da9905a0bcd56330566d6f5dc5d05e63b974877be5))
(br 174
(br 157
(pk 8 23 0x13475d73d7886d06220dda6bd92c12953a9f7570277b03a13c65bbd506c78fcd07454bacf1b34d71ea604c5d21827ae69355066bd96d3fd723783acd6d35994c9456638b972c6d2c43039c66fbdce97d8ab3995d46d98671e4a1ad8ef25f9785dbdd1f7b1b9863a4d79f6293cf950778ac98eae15fb095464d59d8a3333e6f17bed7bbd4598e8f26fdc578998a5ba2e95dc71917eb041a53086166f788d16356f1e257d86483ea12097d4059799f04b2aebf2997e47a9b3f458bce4f5e24109a50b3e69a5b69a426e7)
(br 152
(pk 7 28 0x2ce1fb5e6116ec9fe6e61d16118758a235b3cf676e19a4ff2e4ddffb18ad0c0db38af1eab0fd0d8ccde2b8217947c2f265de76a8ad3557dea73894bd65bb0679bada3e247f95edc8f5317cd71d2996f1caf16c34acce96b75d99f79ce71d5e8946b16d25c898e28ebe3c44be235db1)
(pk 9 28 0x8d4c43aadf60b6d2f83d8d958e14e3de4d2c531714ca86c23d4d8ebda2df5f6c65d65bd0cdbd7d37712e40aa883fbd9db334b530799f8563613026d666b9ee29c4835aec7bdc53638379ab28939c7587791e4d150aa982c14b8af7448eb843a837ae2307bd69463b7639ad3c8aaa7449675334b68741a941ec55ccfd6c635e65c6b709d2a52498eb8f3ea2e50d9a3d589bd466be131f357b1c9d4a3652fa2621c358898928b93110b2e252317bc364b35e595b7117fee31da11595c8af8e23c25f0d1a5b12e6a5d168998e1b2fabcc4bc2556617dfa097debf20d130b9ab9739cc3f7496379d16b39884c62b612fa8bf9a613130fdc2e1f7b8be150eadea3af456868ef14efd43bc79c70797229b1717dcb62e76ae9ea41a24696879a5c8bdfe1658b1df4be21bc9ce5d4b98bb846f3fcea189e45d14f7b7ddc57a5bb7d301b7f8ffcfc46c667e5bc744894c335ab98bd4be5d29f98635e172981b371c9ce256699e797fefb79aad8e8f298aef7ad03fd0fdebf17bfbc262b31c898e2364c64397b9dccab60de17aaba3cbedacbc1)))
(br 181
(pk 8 35 0x9cd5d70bb1835f3d6709f158ea64964689a8cdd04df63f21acbd425135eb94db31ed8a0d175eb1965babf1f9ce19d4a4c237a8aa835ead662193ed35f7d32f32ad1e3dd5dd6b28bc3308763478b9e7be1987a8e4318f9e377861ad29c4746220b8d90436750a9cf92d5679abe298dbe7b37e64e7d9af0d55cfebc4a934183c5e220dd4c8683114cac83d958e67ae41b099ce6aad9cf12b114dd68bc4a821b4c9ce433557af5595f02abb4a6b2738bc79274cdb8a6f33111519d6efa0cd52bc5e36b22514cbab26a88bed0cc6bdd7cafdacac77aade245341bb2ec12eb8bc5cc989cc62aa3f0556f46367ef0d25650705accdae787906bc1f8d61cbcea41fb2e860d1ef6e49abb2b7cbeff)
(br 188
(pk 9 28 0x5f0bf8a366aa3cb391887850662c4a996d7e1787827464335a92692e5322a2b2b93f298a959f3cba92d0e0976d087433748f05d4f881384b2197874acdf65cf3d9f7e47d92f946ab09e24be5305f68d8d753368d97c92a389b07b3c172bf17551a528a89bcf175b27a5462b14caf271427ccf52aae49cf2a5f0e95753479d41b33af1a6a6e7fa986ec1773c1f6e094c34a334963479262e7119fe76147dbed3e96c5e5734c9244861e73fd4b752a3d121ba38b92f978cfeb58f8d7734eac756293ea9c3cf3ef61d39e17d73d7cc0b89ea9d56c51c9998fff1e6f4895702eafc471eb45e1186d9e47e131b75ea3363959a6c6935eeec73ca8e5c4668f1d4af4aa7f21a51243d352bff5dbd41b6104bbd576b77d47e689308d7c35846aed50be662b219e4ae29a6e2825f865795ec964871aa0ebe57f1c23bb012ed52f91091ef5797c4a36f52ea8e83078574315128e98ef4da6630b4b179ad355eabd2ba0d5a3cd283a17d871b15e28fbdc17dee0994a2a6966a97d4741e175a2be6add7653df)
(br 195
(br 76
(pk 8 25 0xff03f0bba4a8cd25e78a19e9eb94a148e793dee0678a3f052e7c4cbdcd32a83e7c10d4df763ac9f7c507ba5823f5ee996e89341dacfca6f3e16698149d26bc17fea383d323f39f7b87f93af749a4b5c2c12a99ff6eba13beefa6da94482ddff261b3edd8ea9912a257b9796c41bdcfaa398aa6cfdbe9907e11765fb6b1daec23379ae54c7b51aca4a257b95836d31295bd68e7f5a1534daf6e1b07af62ede9e717558bde11d1ab1ea65dd1d672ee4cbb8205f5c56c60b0d83c7e09fc8ab05a990df6a3a646a8e8290746d121279826c224e084b9feb22e85fad47b6a644604b1bdf066ad11a4e8e0db555d6bed56c2a394c9f3fc26bc59e7825acd7addf21f55e25a1de6b44e0b478f61257e106aafc8eb149f45bed474984dd95fd6812ff5f)
(pk 9 32 0x1724a79d73e18f6d321b9e27e8d9a4fbefa8e4eb70aff0f5d1e10caf8f270ed2bcfc103eec3ddfa0de6abbfed35e85c453583f93d7f3ed176af937faa457cd09d7e894b939d9f07e27392d9f706f5d7eb7c3fbdcd757becd50e8f0e95fe1ad763912e10418cd8d4cd68885d47499a47e52878f62b5bb35a64ebdd7eb6abd74df73ca52bd795ede3fc6b2e9af6e53f311e5b87ec39fea9c7bf386d165b5d94abbf24994cd7390d66a84eff5baa4b63daec1dc2479114d858d25463d977e4245fb732e527be0904b2304b04b83c3a438bf82d77f9bc3f46f8484b166cb95e365d66adcdfbb30fc87f672f714efd2b576f95b984257caf15f5cff28dad2eaa715e494604bfe3cafda635f0ff575586b28e3cba6b4dfad0236e0d60e62e82ffc4ea5d4c55f699630b347b7854dfa66bf3dbe20a98fc0d6a74707e1606bcd7f86f0ea9a8e5709308ad642e270857643cd75a37910279e0da9af866fcbcc4eeb50667e457cff6f82553af46eb2570ff14048a7f22aa3ee6ba4277da3d525ca095dbe09890bf9a66bfef71047e6be9edc7))
(pk 9 28 0x1f20daec3f466be73ebf13b2a25062f7d3c273c557696f9a1acf92f17dfe6d73e8e73ea70ff5d1f8171acc6be15e79bc37c52efff657d8757b47a0d4cb6637d2b81d530cd8d7c44246ab9ecd11518242a1daf02405e2d7a8d5cd3bb317ff0b91d5bb9e94e0937ebcbb83027ff7f8543741d287472bd8fc0b02fadfb32e271eb6f673c9755e1d297eeeb4571872ae5d13bc329addea229484b1bad5ee2affc359e5b7283f2ecabecf9c5656ba8d970a5c5dacd57deeb71cbad6f0ff097c82c9f62abc93d15eeffc75b8ca6e8baa94b4d7b1c93e0905f3d9e1bef75f248f62a6f2b0a65d11c64fb159aa9dae05a674c1e374914ef594f79b6eca6995ec3f2b2ecf96a8897a377bdcfc50bc7e1362b0e6bdc43ebb79f20a9bd7a832dde7c9b86ea2b11056553e0aac1533ce274caa47b2b47ebdf3f19ad71d0fd538bade21ccf4c8de8c0f2faf507ecd35e85e54b92fbfc223e87b7fe6ab83eaf86e5dea64cded85cf177195c75538893ef509c70d2c6ccd6b3113d5843a2779c2596cb90f03cb93d81ecf04b3f08af94c945f33d7edabdbd6c95e12ccf04a24fa1f894b93559a536d8f43))))))
(br 143
(br 133
(pk 8 30 0x2e64c62bbb31e6f59fdd9b886c323ba482b5cd738abe365d1ea3b66630f31ed112b8afae410b6f887ad84b606abc90ff320b1b8c99f8dcfee23927d859e0d416130e5b5f9d24fa4a3d893282770685af16486835e992be4a2c36c7055dadcdf372f0ef120ff322a6a2feb2ba3c6eabf909943df1bf1828698a3df2be378ab0bc9219febcba67becda8f6a3d10f18afd6bb052fa9837b57da3c2f5e5fe782b9f7cf82215f904b5560fb096ebc466b95d47590962b91ef9aa73eec33fac5e0f95cff3231d78d6c71dc82c4abb731869873154e6935576c71dd7caf0a2bc48959af9a3015ffa7)
(br 169
(pk 0 0 0x0)
(br 117
(br 116
(pk 9 31 0xff498bc8c75dd8696cd2c20f98edc5e54db4736f722525387b7c3675d79a70931d7c2b95060b6591b39f7f46b24d7261cfe19616daf0b9aa0faddea2187fd8cff765dadf345bc526deb3d576547a728b65f0964fcc390cd533d958a44aa3b0b1deabb092193e4615c91985d562b42c1f4edd45e629eb66b698edceb66826d9865efca27f3996ffd31b9c2e85de9667e92543d7582db9bfaaf6d5148161910cabfa738296d5780b1ffeb12c0f150248fd452e4692c727d57e77f9ef05b1c66bb6686832ff27f7da8eb334aa8e6912adc12833371a4c9f1eac8d76dfe6f0db08be1b79f3c9bce7c1edc84b143ef972bf1aedaffb84379c1f07b52e45e695dbe56e250cf359556dc85df4eb05d64b259436d0bd7badbef5355a8a89421fcddb10e4fe8ffebcd12ace4f9ce57b157)
(br 186
(pk 9 31 0xab57b7b2af5e1b8b2d52d5c44db4e22c7629746657e151fa29535186db42b5ab2d8c376e83738216f3142ee7ace6783ebd46cd12c1a8bb158446e7090175e1b69d8ac47863f4eef6d04c2cdb37bc42a9496870d83daa5bb48a3b7bb2ac5684b06b096a3a84db3d8edab70788d960de57ad92cec6078d856f8eeb647b713c9aab72eb1ca622116f53c6fdcb341bbb69c14b212860f584a65b0db142b026c8d3caa7656a5d19b4e53dbcd230ab41b9a2209591705d061b31b562185bc879f9897ff886f0327a7b1986d160cd9712e85d8af96bb602a996f9ac2fe96cd2a941a52cb9e182895065b5483c35835dbb5423af1589b8a678a6c6cd1707b5326ccdbb02d9cb0cd176f597f4866222bb4f8635652e4ddb548c7e4c32ddebe9946fd9cb631978e8619d1996ac9367857c4cbf3e1c8d36c28b6430f0ac677aff)
(pk 9 28 0x2db69aadf06c684dd73f15b7c9fb7673d6e099aaf5755fd6134acb7c369f82ec41af9dc87fe7e1e0686b7fb7f34cd252c911f3b54c7cbf9cf310f4abe5a9cee887335de466299b8fe377a98aee2b155da2facaf0b0495e2b242b28dff181b2ac6b2ea8737f8795d5247fa9c5c3e9bbe42e7398bacd71bf3cff186b2572598d7753cd71eca8ac16055de3333dd10c9c81e7fabcbbc2b2413f714d5ec77a1c85764ff5718adc1241d7be76cbccbe58f21261cfe5e0af0cfe56a18645b5d03e0cd2c839adc6bdd617ef83ff6ef506a5e7589b2a07de8572dbeff3af7204e39e4ff76693ac2ea3bd4d20fadc1e0a7f2bf2d4c0d65e4a03fe5edb6327e33af6208597535fa92a3128d2ec9342aa83bcb99cf826fa06f2eb70fd0b379ceb33e894d2796f98ecc32ecfebcb746566e2531982975ea2507d767d5bb1c895fb465a1e6e51c5464fb7c1beb1ae58f4f5427cbd4c17ab0688dfc2f0a75a4cb961299e91eb2e860d5d0d64c3f5ec76699a66f9dcf07cd9978cfe42f7c837341f6e46aa6692dbe866ecca673d7a225ff27c9ff720a3305f28874775b7edc25744fe4d6394c86af0d5eed6f)))
(pk 9 35 0xa657984a90d05c6db5f2fcee653709196bc7b1baec9f9aa21878694da76d2ef58579ec709f93cb126e79fc147b569a65bac8f0a65beb78ab652fd78ab6b1da715dfe333f9f46462b197e9a6f2e855bf8ae7e4f98a8e71570cf6df7d6da13f8a9f97cfe8b9eb8f2fc77110796c28a38e977e6fd727e5f191c72f946bf13d052f2ec23d0dd77f573af69ccf6386c4f9d61a3302c1bff078ab35472f86c7bd763baa32e43a0cadb427e0bd71e478af3c0aaa3f5cee21929c7a70690cf443577f98ceaf58f5e66a97f2e08126f62b0baccd136536395d47316d8fb717c5d6ba4dbfe444d951e3379f8997d569ae8ce9647d4ebbeb946148ff679863ae263a99eab3935d4d8e6e88313c53a29f15658cb5e657fab95ec5458ab79ae097d1972d5653629e815d6cb3d88257d72ef496cb0aba5cdd2bd79f5d16f4d0af94c3051bd34c42cd8e7d2bead526aae9cbecb1c8c8cba9823c5af6e4be8f65db09ac5af3e9578fcf028258ebb1107afcc46e6ffb0b6caf6e35dbdd6cb312fa3cfff92f))))
(br 115
(br 116
(pk 9 33 0x3af2c1b2b852d38f59667879ce75c13496ebc15bffaa1d657be26c66b759dfdcd23bd87269aa2551d9ccdf03d2339d052689aecd551dff8482035b14e7eeab34f4df5d8b57b0b412af4eff2eedc0b678358df5b2b50466e9aa2b656aa9c86b70d99fb46a7fc49b5fce9146dbd6a38bd04d25b3749b7b8a5c9a5b5d946d4e91ee69aa61d476d0d8bcba175bb4e67b738e07b76568e4d66bdcae1ac9afb52e9486a0baa4fccf3fafc37d66706c2bdac42b6d52a4817d54ae44b97457f3edc816a55f95d53bfad39873091ace6aa8e1eed7f9bbf266be8499aa4324f68585b35b66cff08a549ed415b9b46c1ea5cd699e0dc71aa73e8377fc1e3306e0b677603f373f03e53d63ac2cbc05e69fdda563758fa72b8fc65b2b69a85bee1b69cc57c63bfc86158433ebe6482ce763c752b6d8473b513af8bf94529199fc9b1baa6fd1afcbb821a431774e6a99eb70df587ac7498ac3d6b41485c7f85baa3dbfa67856c7a3295aa250de587a235785d96eb5fb4efe54ee909)
(br 109
(br 117
(br 228
(pk 9 25 0x1e5a730fd82e3cb5084cfae49e3219c33ab0a351ff54e7daacf40b8519ce473c848987baa90c293a23c90e58d4dc2aba053fd9a5f448e9af5de50294cbe89653a41f852a7be436bb67c963f912e782656627631cfdce71985cf2eaa5d0ccce5f6596d84cfa90ace9792ec5c2d546a78293a49b112db34147faf0b8121feb9fe6285cb860789d520abe137f65d0b867fe507e3fc4e6c2bff9eb13abdae5d7de52659fdd63f852b43fbdc1e915ee7fb34d414bea786c14bedaed3e3e22873727f1ff5ee331cfe54496c5b7f82433f90ff1ff5ba835e57610994bdef087847eeb3fc3f9efe4d50f30abc1353d127f95f9412be226cb25804ffdfeba24ba6185eb6bdcbf8a70657fc4f9ff32fa2139be468677eeaabdc5e5ff355d12f96ea732c90b088b627548fe96d72ebcb8a988746370dc7e3c997f2e935f9e6684c1fee443097d)
(br 186
(pk 7 24 0xb5ee2fc2f7b7cc2425698442a61084c09f3dd540aba34e26d25bf5e127178725d7671272f7a902b2d4e33f78a6b7d8262f3172a48aa9eb27238e11782644baec36277c87ba96e7f73882af7a5cfbc486b84cbae17734265662732f5554846a702f1027cf0e5c4f4d7d38c425f4e2ff)
(pk 9 24 0xd4340b35c5f88d42649738465dcb54e1559fb9cfa5c09bfcfb8e5c4ce5d89cbf0b2ef2edf048ad21eb0ddd64329baa79388b8ae524b24b0ac2bf0d139096cc41e2dc53afd12f3aa77bc2c0f57a27ee05564b54e3f16dfe05ef826cc5b989d25beca420fbb0161a44c5bf9fa65138178492f5db99846cbaa9d7fc3ac2ebcbad73a59cc670872bcea60dc84665de3cbf85cbfec54954eba8ff3917fd6cb7446733c32c679610ba48ba99976a4a910839cbca897d2f0c5e3a754eb2d4fbe31987b925d0b8637d61ab7efe8886c9dd1159bce09834bbf21602cf77b8bdcd7887f846a13affebb0f13ca4f7d8d7ee71c633496b953d54f393953eddee8af70f68975d42705849c58daecba974974466b209850eabd752fb97816426b9a779d7e35ab6bba22ffb9d55d15eba163f9b87b7bd8f88211fb6b1acebb458bdef310584c3a4177e710a4cfaefe415eb7f87bcb8e38409eb82d162f12dee1dd6fdf7e7eab258132aea735f8be8c2b219ed6b88f9d25c5e62bb29825be7bc2d5e213893815977dcbb3)))
(br 122
(br 105
(pk 7 20 0xb9fc39f5a8c720a4321cb74f2b289111705ddde56b5d4b8267fefe0a7ee1c9f49c6b8bfd9ae1ff33e3c75bff13adaee909d741747b5d7b9ae5e7f592e8580bd719ee24fe675814fae26c3922af35c733f89cdd0b8176bdd9a99c1775b1079cfcbbc326e99d5ee9058c4fff30e5e6ba1c8f6be2f8e7895)
(pk 9 26 0x578b417c97d6eeaf6bf2f89cfafa26d5e696f9048897beb316d2f726825edaa75f74eba5cc2be7749fee3ae26bfe7597ffaa82e273eecf7d912e1ff291c8291d58a26c392a10ed8425abde16e8eeb7e0f63529eb1c95ea597cd7883dabff24f3934b4151c171e7aebdb40a77f95ecf04c8671372be9e35f92bdf3e619ef70bcfbb57997c723acd4f679e782299edbe31e271bdcda2f2f9f57b8899ca86ff6579f4eb173fdf71e2efe4fafb0ad7b89fee9d719eeb05274aa77dd523ffff0e1a4bf33d2a335dbae8a52fb629d6fedb715d00fdfc427a093fdaa0a546c50db4ee8b7d297fe109e78512ae18bb6faa1e9db3f9fe5f33dd1798e410ede10cf7f6d9afdc1eb10fce7052eaa1a276e83f3e97cce74d906b5c676d5d9461e178b95ebe6130eba2694f445eeada8bb8ab22a065a9b83f7f3a20bdb5afd67fba25f92fff03f7ca270959a083f5df3105755e6bf595987b166e9aed494b7fccff097c4ee7c110f44a2d06af04c4e7f33db6f71e5291398af72fb5f88ebe26a09755139fc1316aecbe377b5d7b8bcc77c7feab3d2a3036bd767fafc129cc2f5ff7c95c3fb1e4ddfd633b3f1ff2909d12ee27ddee5f746a70b))
(br 152
(pk 9 24 0x17310658cc4361adb99ce314307b8b64a75e65ad8cb390daac1fa2e0b8d63fccc1605884deec27318f23c2e44bb168e42f62356099f79ca65b0657689c214df6306abf8dda77d9cbff0ba3c179fbeecbc411b1fdc31852fa30e416cb7dc5e704c4e0b0f41436ffdb9713541cd7e36ff58140b05fe49eb60ccf5c5658dbe67b74af051edd10d84ea7d548ef713c89b07fd169d8aba6f98e5ea886b38283686232e97aa42f5b695510ef4b2cf9739ebccbb986776830b5f44ef91ec39e2df5f33f1ede1a2c169302e130d798e09f4c6c28667eb6057f7552bd26c4441fa987a569ce93d05bebe29f9d95a8bba3a4c5d85c28306baf1e6ce519387e02b282ca1cdc3fe86787c47b24c5c1fabf4e109842c78fff928c1589d65d85223121a99258871ed3826eaaac2e8ef678d88c4ac69ad7b4953d7a5b733548f4351d2659d8a0c624ef93a2d445be3daf8c4d46ba77dd7)
(br 157
(pk 9 28 0x5d9e6357aa298581666effacb6a0a6b6cc5e37489c77f081670c790ce471844a929aca2cbfe67ca5b6b8b34f5e7392f70b4bc26368d5d3aa1e9d5825e1461754facd6e5b505be191a91fbbce09914e1689974164f75538ae4e50d8ada948ccf4953b50d974f43d0a4ff5930afc8b7303ce1baa8e7ca2934b19ac9fe7c910b1b9c39a299c766390a499a9d41379f82889d5d9cd6079783d212f616f7b66dcc70eeca952ec2bd98c2c136ce4f1cfb66a983d606dd643f39a99f16aec05f3feb7fe29a4c36ffd9f889fe67cf3c15dbec168621f54537d1a5ec7d2c3c79e0d920ba58129143036ecce10d951c05972bb0aa8a88c721196910b429cad6e5d6931b754fa0d0f1f6fcbc0a2f375293a58a390985ecfd4759d04458aa32ec6cfa83088d016376baa2b74e118aafc729acd2da762bff4105a9819fcf7e0b07a8d7b7d8b58a86759b9271e6297fe79c102e3ce96ccd57bf120d900f6d41a990cfa586d76e27d17a4d045a0b67e102c52c699eb23917aed25d4b8725a21dfd7)
(pk 9 32 0x6cd97da0ad398f6d2e4f2371ee17998262e64ebc5c8b9833107bde09b68524b02fff65b20eb7b824995f4605f798f10150d7e214986cb9298897f073f1843cce219b57278616220f04c33cfc33c205d951fc8865ff04db77b2f767c89d7ea38cc2ecfd358858467cd33f417cb347a5a724c17c50dd5372422e4eab2da5784dfe51cbb2318dfe8349b6dc77db4dadf715d96cbec23622cd315ba6217a997bf3129fc633396c42fa188d9f728be6f8dc10420a4f3f7754d2d859a532d888864ac5417997cff9f97b3eaa77335d97fa6ccd7bb5915116d613f98a970cea6e26eb732965f1f7285a531b79a096c287dfb893fee0a5ef0c32a9deef3127344cfbb7526daeb2ffa9af64249eff4130a96c655f44eb393efc5e67a7dc36bb0d6696cc5fd62826d38a5e1893ecc351959baa82667c3fde5ff8dcfb7f19faff83d6496dd117d65fbdba2890b10c83d641e7ee88e45ef3129fcb6620554bd95858aa69311f3846cfd96177558ad3a52d99ec07b0b0f5d8f525db4452a5fadd5461f7b2ef339f2deba49baa938f7fd7b2fb733efcb5)))))
(br 179
(br 60
(br 75
(pk 7 20 0x29fe5edc30bd4ccfc9d27bc334d78ff67cb6bf2e85e5ff3c67a932ef66134b35b45a33828fcbf1386dfa57f74c2bd09cc6f6c6eeaa5b9fc953125ed527f8860f13f7faa71cf0f93c9abf668245fb8d26bf3f2fcbfc6eed1ccdda6369d897b479ff730ff94e7f19abddd048ad9621c7fbbdb2f6ee85eb)
(br 105
(pk 8 24 0x7571c531e5a7eb6a26c9edb4a57eee8137b02512e7ffcf2feac33f1dffae97ff634fcf74bcc21c14b9e93d8e227487e67f11fce959cd5f6f3499a5765f570c1495967573aebf4e5a1ccf207f5454c4d25351d7b855f843b3c310a92d7eaf7599ee95fa190547ebdd5ed3ab86eb49ebf57e67a9ff7017cea79ade263aea53ae1d3e779f0497c445a0fc1e5ffd3ee24bd3eb81495b6dfd0c8577b717755205bf2bb7dba6685657535d889d60dbf7faf727)
(pk 9 33 0xcd7b04bfc552979cae5b0794c2fef7d7f28957c9187c45a92c0add15c7f59efcbfb6ea984152597fc5a89596abdc2f1f8c32aaaf46e5d47afd373ebcff85a5e8fd52cabf690ff0ffeb92bddd547b6ef65d712f64ec20cf5dba70c6b35ecd422be690a40340ffc96d3e74a4cb968fcb60ff0be57b94bd767fd942d4938c9e897bd165d095faa913829f31245aa975ee65fedef95e67bac6763be525af6bdd1fcf01214e92d94b10da5cf5fa1a75d88af668898b0a1a2467be6bdf843f31799d52cb6dff46b9af25baa356e8fdaaa62ca2735cdbbcb45f5e6d8dd6be2ef82daf05531ae16b5c5e78ff67e6b7e9743ce575df61ffcfdb2eb2f11ef0fc1e2f3129baa5773c9cde7cd56fa27e77dcba5ff93dd60870ff5cbafb6d87be7a3dd52ba48bef43ff6ccf4b6afebcdd5a91d7527f76efca95fc484fc13ae5f65baa5716a24a669bd8ddbdd343fc96e292df5d97c1354e2f0c89c09bd49e5d75a8e1f4bcfd1adfaa90dd4dd07e3304dec6a1488707f1edb44e9ce7abc57dd)))
(br 88
(br 167
(pk 8 26 0x7f8af3aaff2f478ce0db3ff0ca3e6acebaa4a932a4ba4a9dae92cf4f7164ff6da9cb860d87edaf954b2fe70ce479eeeaa9ee79fe21f887b9ae9adb79cd76ef14cbfdabb35444f6635f98ea5b6bd7f1fe0bfce3fef75e1b3543f710a0d8282c57a9fba3aa09887bf5760a3acebc0bb779fc33e7ecf630a637482ab27a970c8ff4d73c6e2adf494a437523c55d53d35ef4e335aa492ecb6c1f825fddd05a9f8e15111b88709afed76dbd38e3b7db66d0b4a44fc66ff1ad939fddc518a0b999d3ae0bbf9ad4a455be8f1ec5c86f1bbabd2eb6c530b39f463fe4baba7)
(pk 8 26 0x913b1a4a2553f26b813ef12ac95a5f079a589f2459a73f68d7568a7977f4cfaa5175e62827738344b4e93d16cb8f609712bde0f63aedf2cd6d0982765c5a4fcd7fe8acefcea9d59fd7b1d760970d97869c26d58de65d13b8bfc6ba3c74d9af0db34ff44ab99fa6ba3cae09bd984b4455207979fe3f14729eb89f97812f9f9aaf788b1c6ba714c7e6e6afdacd2bdfe7c87ec7c409fe82a3f1b14e4ff38ae1675f66daadde4d059a5168315a547eaf3177429122d07aedb44ecfd9734b1def3fdb9812379416455af9f13976cf1aeea2d27a4862c7d7c635893bb53817e6db09c1bd7fbb297f7c834489dcf043dedf62b3faca266eaf5e6e28b1fb7ef706c1bdacd69d7e5f05299afe739edb592fbfd1663bdc0a535735c9c4ff28a71267))
(br 74
(pk 9 28 0xdf5680ef6555267f23c6e786d4450cdf5765af7bd8e5ef9a250bdd0dfdcd1b14717d7b1354e3b91fe433130eb2147faeb2c0acd113397b73cc7e4568d66cfc790fae3335e6b53c37b252db3af638ce05cd28ff233fd72b02a0dad33f7f127aec44367e6b4fecd313519c14888657b1638ce7ff3cd51f21613dedc54f54b9eb26b4c4446c28eadaf3562b9e62339f7263db1cd50db3c63a7eb0885c23be05bfda70db343467057caf843158eae786fadbe54af62d058dd95ab0894259aa5f10c89fd13761ffd62d65d5269616e6f3b7cc73534f8c339120dfd1e860d9988633d90ceb24a08f5895e704d846886d53372c7f2f66adee373ff1ab24d2f6cf98d5cd7bd2f73866aadde0b75fcd47459aecbb4806ab4c38dcd5d7f3f397b2b912e2b7dbcccb83d6719d654b9fcc65acdd76e60d3868bd9887c4d9b2fd6147e1d7973135d6ccf02da99fa96d98377c43312daf63aecd504ebff2631b37365318969c5df5a25a1de66a4412f2c3f07e1ad388b08459f7bc1bd662142f06c5e14be3778d73f2ef71087bf47b33ff0da702b4f8e05cb17c3f46f767fe15a195ac7786f365199aaa7aaff09)
(br 95
(pk 7 23 0xb60a5f6cd7e849bf9652c0b9732fd62fdeebc5b92dabb02fbc436928fb99d6a63730b2fb7cafcb6d19e2459891b05ecf7cfd47eb0d9ef0a04e17d813673dffd02d93ac13b3026246e6bc66b67be52693348666f5b12e2f51c43afdf0257dfe02d7b6aec1e29b134887be6a888ce1b2d37207829feaf5749e948cc9abd5eef7)
(br 167
(pk 8 34 0x28ee233048f58edce30aaa97159fe712ab2ffcaecd1b98645be4c356ef7bd973fcaf2469e97db37d290d1985cbae353927e29529a63a25c14d3c9638b5cfd139aff5c7f1fcadaec5453bff1985c8a7226a9c4870e97fb23de34a58bda98d5c548bdf37fd24492b63f3e37175a763db3660d1f9feaf6d2b44ebb5fd4e1614b92c6db35f3f49b26048a904e3d3b5c2aa4d27eb257df986c51ea4b54ecfd66829ee3ff54b1f12b8dc666ffa2ccf052f3e386925fd4e497a70549e3fb5df2f3ea9da715a4e7eb6ef4ffcf94a7d7087078882926a7e27e86a92bb9ecb33c0bf3c6925d2db05f18dbe7b15246643d38a6336a8d719ffe5d45b6d8d520f39fa71f95e0be33def62bcf436bb7bc7f17859ffdd)
(pk 9 36 0xb45e5a52def51d5bbdb31557856e68b5f85a2f7bcdff2ea346a7f048f756ef57b663d1545b2ebdcfd02ea76d8171f8166e2b6d83f33bd9efbf41f85e5a8b65d7edb03f4bd16cbafefd339af25dd07f520557ab81e24b5ecbd7af377516bf2f85bdc6b87f259bfe5d524aea96dbbb8e73cd54c0918c5a8319b6cd435e1d797895b41ebb4586def6219cc58f122ec2c6e93e7cbde5924168fddd026bd9a17bfca6d3e33ff3fc3f2b9adec92bdf732f670fee178625ec5799a86fefbee273ce212da2f299c6bc897127eb730bdefe786d88138e5fbbea92bcb4637b85309cb153cf29b34ce4e7fe338bf75f8b1ddd54a48f5966bf27fe371aab9ad658cc399e5c41470ccf69c4484a29d971c3055eee7b7c5a1fbf95e79f374a57b87e3d0e62b19be4f26f9378b746a572a5d4f78b43f0ff0fc661657b16ea52f9db369fe26ab87f7b11289858555975faf733af4897bfcc0ac13c4aebf05179349ccd57b0b4962b27bee1a87ebddcf669d2fe678af6abdddd456f9bd8c4cc6b9ff07e67638ff0a1ed91538ab85ff43df1afdc1ef8de99f8af7b669fe3d82af719d473e54fcf5cbdae8fef93e467e7af7eee1))))))
(br 186
(br 95
(pk 8 26 0xd52f0c56a1bdf6e6bd76cfccd0a894902ee6273885adc6e4282db8150c43fe98b123e93605c767efe9336c943659bf4dcb2f882c26ca80b6e1bdcc43fb95e93cfe22cd6d51d16833499bfd49623052d94616c4f78ff9710afd05a24d267e482fbfa63c89416dca3d25ae6e4ac157b7f806d6df50c2ea3a2c146386fd3eb666aacbb4c42a39aadcdef0b71cbc2f0b1e59f1a9ab0663b0db857762293129cadf61730a6b735951d7eaf6e2930d6ff086311b5bb66fafe88b3f75547895262305884ff276f84836388161ff7faf5b8aa4e9b9c3f8b80b8456db7dcf262430dafd71755d31f6cb68889b12f333e270520b338611e9e2cb33e8656b1c56ab0be98ccdd5dc4e698d8a8b5e6bda3ef7)
(br 67
(pk 8 22 0x299ae3d4945a4b41b2e860268669a98a75ee3cf35d5a63cf04d977dc36532bf2c4abb19cbcc6fbaa439d884d9abb0a99af69234bd834c467d485ebcd55938dd9a65dc7092f70d7dcb4e2a97dfde6982673c6af7890ba56b35f7777e57b112a64ecb6e6338845a2fb70ac36437bcd55db6a0d8e0f1512b8af766adc2839cbd124305af04b35a859c6831e93416932f7c9a75234f6cdd5ec564ee26bb55ee10e68bb12ff1f72f1975e8927df056b9d7b76057f94ce79fe4e594d0861445677f44e1b1af866e54cfeebba35e049b55a663fcbc5185dff975ce39c24ffb710c3c10fc96ea66739f7b8febfcd518defbe73da6bdc36af6fb6c9a797de242253bde1)
(pk 9 32 0x49396330b535ef45da9dc5f70535c9c1ef0c7918a26cf898252631fe84b059ce7905fc36a3331d1d7b39f1e61bd1e5a724048d5d19e753190f88364a710d671998762884568b23090a31097975e7dd87de1850c25525d0274cd22719d961ac1ed3dd87d1884a8a41ebdbec67220549551cb1da75dbde226a611b8903509d74a5cf30e5d1386b71658cefa1aa568b59f86d7b79bba0b47e10b6e139cf1386defc76b988f31ee2ce66a3fa4b350de15ec1e33b2fe444f086dd541605938fb273463849a62e824265661797fef37113985aaf6ff1a62712a3d9f9aaa60962ac26e422a6922a0bd334ec8eb5e16db97b67edcc341efeaec4436cdf91fc6e4f78958a6c26a87d2f627ced66b503554f67a68314d8abc28d5fe6683cd52d9777fa0ce7c48b55293139ceda6782cd30dfc989ba0dd784c1aee605d9c71598eff06de479af13631c3d1ac7f2af3e9ba92614d1ad3daeeaa0bcfc71d76165d6ffd1fec22b0d98850bcc416442417a9b68299eac0d70bf7617d8e525d7e847882d574665f3f10f7310d5a171995236052ba65d3757b4793fbdc10eca3d2576234635d708d961b7fb4e6bee6bf5b973ccd6209df)))
(br 95
(br 207
(pk 9 26 0x7f1aa151e4fc4fcc48d4dfd5ee5ee369314c4305cb87987ac2d078e42c83a38cb27618903d6cdc821cb4e71367f30ec4930da19d693612261316e88662cf18837d79602797610f06db93fa24babbafd658cc42b607a0ccb35432b9886d4ca3308502b167efe96d971f5e028a60f237f5f414895162751d2673884b60b4490c45d667046eb377144e74a8e09b72c73169a2433dfc4effd8edc85ef827ea588d4eefadb93559fb1dd52a71b7f435a4b6581e1567374bdabb3f4e779d7b9bec25a5dc98156cdce981495fe2983fe1449ea6466b9aed597218ae1167572d39c0bfd0c428d8aeff1a6a6c293896f8142edc65e7edcde727e336bb7d5e11b11f446cb96d26dfbb0bac84e531b189aa56a4cb62551d76190d82d5fb908aec37d63151c87fd0261b30e7944b66c2fe95a09749b7312ace1ada6f3adcb65de5bfcd98ad16c6ebcd513596b2e321acd9db9d77b111e624195308d88509)
(pk 7 22 0xdf45a0c2d2707a8e7f8b92b35b32da4eb73adc221b62dc89443027acd55fa679888445bf7675e69d7b4626a6ea98566c5b59af34965b12b2ef70a3b1cb5bb34a6dabbd310c536228ebf7247d1c9f9726aadc1e2566b6aec27e12797ff13095ecb2732dff122bb726aac97279129894c457667))
(br 207
(pk 9 30 0x5c3669c05b10daa586bc7f15d72c20b458d5313f111ff1c2445b1a38c425c7b04ba3354fbabf2e5b0371cfe2bbb3ee1a69d8dbb7ccfc635fb920d761b4995fcf11890fe12d89aa4fd6e61d8f6451b1372626a86d977d2d87816f3c3d738eafe9d28f7d251a8fc1a62a4b197426dc894ae095fb732ef755befe86b79c1eff5ee3f2b9a5aa7096d0ef39875fa8e16ecc561b41b4cba12ad9863cfe220f04b157d4485ac35e227438654cb723d4d76214583cba0962ee9131698bee5dbdc285b968fdcf27e61d4707a4c639316bfceeaba2cbb272da24e7dee05626719fa8e6cc6c0fdcfc299fe14a40debf7415bff9e2376612d2ef08bf86b78634e93bb11830ac158444fe1e116e4cff08b5cf3fd277b813ea89351de186b3fafcd5cfd060f4fc2219f724e3ff7cbb138561e4fc36e7b12987f61ccb908147e8fe3529c3aa7e34bea84b498c46c0ae7172a645968c3e29642c8347e9c0f099873f05c4d795904c12a308588b79e7f866c5dfafeb)
(pk 7 24 0x2431e78acda587e9876fd78959abb06ed15e1b85a8db1e3f0786966895476e61b6d578d7f9cf3723fd3f2aea85c36925de36d8a6ae27594499c1b73c3f41dee3d8e56e273bbc33d1c1f8781fef14da58b425b43ae40a72c91f978661cd3c79477b907d504d9a0ea27e6afdeecd2c4399fd1d5e668daf759611aabf0dbcbfc3dcc510eb294eea9aabf610dbfc24eaedeb)))))))
(br 179
(pk 9 35 0x45f117be4096d3fd4b52a5dae04ae9d7967ab7c91eb9e92c3f3ecb42ef5acbe43f73c4a1aecf1dcff7ca8e0fda426c754afc937bb45dcb7ddc4da6a959a8d644aa3b72e7b1110a55dbdc12142bdee3dd25de6b388aec7ae2a945beee79759f0363f3fd960a15a1e11767f975672b333ef36cc5a6f6ba8e6992dac2fbca3fc433fc4a2d37b660af93a5c91bbdcf2f01e34c49c7db8dee1ff9ca55fbd916daa61c6f721dec3ac6e6abd58db54a33ac95d9a0a2d1979cbb9488c90fdb3d553acaa4bbcc4ee797c13970663f7554a2ac21595132db4fae052b02b785c5eb2b39aa225eeaedc824eb62536d89cbee7be63c0cb4e2217d552983c1412d4196ff2f7e730d566a26c9a948f466da5edb6a5fd378cb8cff7b4ed99cfa19fe346d6bde85cd4e94c88a7e79cae69ccc869497b4d1534e6edadb7f53e637f38c785e65c6825c5296b99f0aa9cfa2d1ec66ad9d28835eb35eb6c64bdfd9a9fd1e73ed994b4a5ae74b7113626f3e7e843f7889342cbf1bd90adbdbcea3b2e2fd872209253a3c16b2b939f03d4b2f6c5b30bd62d92c22715c1e2f0baade75e88bee27e7d7a240b633355fbadf)
(br 155
(br 133
(pk 8 33 0xae7192cfc549c1f44c86fb69cbaa4b54e7fe7a6204ee3d6fb1283faf262f10df6e20f8c98c66ba151794b597451ee2433924c162af389dea13a18bc1f2e8e53e1cb8c9799fe94573735cd738d28ee3747f5decd38757fe0998a4da721a3cc655c6958e7f3746eb24d26cc77d84e931eb2e3bafd67f7b7fe66f1218e4fe4d35c2c6f4614bf633179758e7f49e6e934d7e25285f5bcc73d51065e7f9aaa3a2c862765d9ada297843aeccd70b35f88c4ee4d9acaf492b31b3f07b354ba94173231c1b3388de693669750523aab84e7a6bd797b5d478f3a71b9fcd7fb1ffaf6c7059ff5c7bb532de089c51e4ade397dc167f01b2689fbc42cba0d52af078163abff54a0d8437d63d67e2d7a83e5b35c34b7c4236aa088792834bcff4bcf06894feaf5f)
(br 121
(pk 8 32 0x44f2ef52d9ea5ecb1089bca9355a4997a95dd8e5595d35ecca8331ead5cca65d363a4d578c6e60c557b5598e4958aec6dd1272e1a27637d86c776f15d9a22eab4e1a948cc54ca9f37b1cff44c576e8dd7b1ec87798061c9eb3ff3f13b188394e531d32974adcd562b90ebf32c9e6eb1cbf4f8af88dea53d0bd254adcd9ac21abf8f3adff86ed24c925e2b4a466e2eaa6b1cae892ded34d2ac05d363a54d65d1f83ab79ff9e6987ae5d365b0b4e8b30ce961b6389c27c6861397934d32b34dbd7b479ba5d5f)
(br 186
(pk 7 22 0x35c5e1970a5ee246c6db4d22152e9ac45168915339ae340ffd87a69425da8b448f56794a6726b1f2aee7a8afdaf6861d49a7ac96334925ce898174a2111ab31ccf37a942f33ef814c60c0ff90ccbbf83e831128f7e9456bdf1195650cde173f9e58425178518d783f97a671a79f612d74d78f)
(br 117
(br 118
(pk 5 10 0x1fc972853110e4c1f3285f34257f8864387edf)
(pk 9 36 0x188d87e253de2743199f63449ed57f5833c52f37c1f1796c86ff67e67f9a3286b7850ea7f59d9a25316d2199e33eb836cd24c5e2ac4e767e0a330d0cffbeb2668c19cbaacfb3d1c9658fd4193afd649b3a93eeee6398abc45f63384bb75c24b2fb3130cffb6ba26793f858b927c50637a26ab18b1cdecfc884eb92ac261be4b2bc895c59a7193448eafb0299ccaff4c86eca6541bae4c7537a66bd5ce20b37cdf7bc4d93f11b9e39c3e766a4b895ae170c84ab75f1dbf6273087cd73d30ceb07ea5ea5b24f2e08556ff11bce227908f3f3f0ea6d4fbd5fc12c17fb625789adcfed2dcc86aa219fc7acb96cffdcb9eaf3bbf3f314c933b60c03e6e144eaf311c997f52f106c663ae75b5f8d2e21b7e246b9f666fba647bb4b62f67ecb99c4e65b2b9861b65cacd4661e28b5583e271ea0d5e19b11fe5e02d8be7153fb342e7971636b988518d0d9a7f83eaf6d2ffb9ce207f6c97017ce67c4edf0ce44f7ed21389b42fa879c3d579fa645eaf28dfe276f889c191227b42f6293ebca38850172ee273bde112f9741adb66df33fa90df39e7fb32e3217d7816f5da3155b89fecd57995c5867aed5ff04a14c66b44845c4e70fc9a5))
(pk 8 24 0x2e4c4675753cba92c6c65da0f4778445e4d46d3a2de1a8ecb2ba6b6255ac9af4a23218dc62cb1e65cb1875739c15cfaf2bdbc239f815ffd6cd12453c26df260ac719b5d8ac9aa1b63829fe5e052b2ac4f5dc52eb8ac2f6f53c6ed9b1d74195735c3ecb15dba313d18f13a81315c4d94b651e2b71633af2b364c937e94b358294b9ffd8da5d55b35962b8b85e9bd73221b9e33b692906ab44b1fcc52c98148324c3768b44e7fd2a9e528b875cd2b9e78fae79e3175ba0ee1f6cc660af389dd65d3778817323f)))))
(br 133
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 163
(br 122
(pk 0 0 0x0)
(br 95
(br 117
(pk 9 26 0x3086f19e5c43aac135907d76b7d9ae5aafe19cccc388cc615641ac941b43066236aa85832cbd259a30a6148656ee4c21e0f8b2144e7f226119eecbc19c67bca9a9486c7518672eedcc7435193772b214a670d6a622b2b92accb050789556166d983e5e7a5fc132110ebc52ecc879a14baa76b9ae3a9aecc70f826a32b4444ab2dcb884a6430e36c2dc93e4fd13837b9a0d5e0dff5a1c1b23366861ab6e6708d3f4c9cf83deac4cb6110eab7a83ecba0cc4360969172090d9876e546c73166889fd6eb26f57ad8d4a64fa95fd154c813c4c5350ba25ea2699a8d8446c4a36e73429c4b0a64d50fd41b2e6a0f05ec8db3f18928f4b78832761af31edc3dd84864473e311ff19a13fefb2ae48674a1cc531714fcf8bde1448d9b93c878de54282e8ef079cf89b28f1c0fc6927f05e9532b266a198a54629bca9999c0a0f21bd512b704dafd1782b55b617490946c166c41f18c1a9817341bdab8529139889b4184b2d84c6ad9cb04ddb87e86ccd1ad060f83cd22209bb5f)
(pk 8 32 0xbfbcbd88941eaf47a8da90c8f749aa185a9a576a79655999ce0b4e76b4a47a9584d221bd3f9ba19e5e0fb6c9acb10a24728f71925ec2e07d7c1365a2442cb83c6739c4f8dea5d852db3454129e58ebd3378a246757825f6393f8a9aa9b7847e3dec6ff98c7304e5988dff6a355c84e6216eb8ba2624f6a673496edcc7371b9bc31188b1b20b4c473b1d771ce376abd1283e6e8c61de2acb5304d626ea997bc7220f10c9f9ad7996423165848534489c1eb7bda4ee4d75ed29796d9ab2ae744d2891ef5fb70b46734bce6aa3c93f2e29a1a9413aeb3b3372af99))
(pk 9 27 0x3736b888b5bedccfd4cd2a92b308a5b9fc8b5b32f9bd7eaece71298868bf522290d54caf6f4dfb8c45aa5b19f7bf1884c3eedeab93d8d7f6e19fbe5341e83532ba94a5ab32f28c5fd72b0bc6e6ac360d9153c5679135d5af83c3dfe506a6b2c6690f99b3217df7f7afc6f739d2b705c1a835f0b31198eaea52f31d3584c096bf5e11b235d7d0c6907e64739a788a66aa256eb396122bc418d531183cfe621b177e5ef5f8ce0a52e5cbcd556e1bf662e8ab3f7f4d569c365edaa0d4acbaf8ba1e05c21cd5d30cc5ef269a5afde744f9f2cd596e3769cd53c9bccd1b418555167f67ebf0a0250e6b156be2a339a83d6e5e131462e6a7954e372bb2de7898c7355f44d9fb2de719d6e6685078894adb5302757ea108f266abc598f71bbc6a12ab41af9538274af383f7667cdbbde6956614f5d8d7ef95ba2def3486aa4c4acd1379f6cd5fc404d9ad443f53f8cf327c8235621150d8f9a9713dd7c0b06086a66499f381666a1b5edef2731a4f9fdea09b78acda46dafad85d6fcb06dc6943fa63d71c5f13d1eaf06a695c6eb7a94e7056c4be6f39c06dbafe694cd35661409e59aa97ef3f123e26a9bd)))
(br 117
(pk 8 30 0x4d0617638ae68cd32b26a86afd2e5477c9cea917825be1fc25f6d99ab2e9949829972959cdb86934195a4d296526ad4af6ca0b10c5e9328a7d5f66d9a8a93ed754efb295b3371585f7b211d2c5fbeffbb0177f85c91cca4eedbefb5f933e7590532f941ebfdbfb9419e4fe1e20c5e6a2a1adf6549b2e79f88cf4a445d97b11ab7c1455bc0f6cd4c02d86aba57d974a50a6af38ff0869572a394af20d6f048a726558bb521ac46bded260931ca0797ec4ff67e73975970d99af32e3fd74130aa989d2d7eaf649dd9b30dfc932f49bd95e734b19ed0aaccecdf72e4213abaa98719a52d76532879aaa39a586dfeb2339ce796e4996535da833f988894c436f05b7)
(pk 9 28 0x2d89aa6bcbce968b7aaed9a65a3dfe2ac16bf3f15c2902b2e5766988c6bc7fc78ff574a1c50c36957755afd7ab5d74a9049ae89b2ef50255cbd26c72213f760ff90af4a3349e2a74b1d7726b2c9fa78c7957765aa5e7225d26c73fa972e958357617fc8adbcf9da5d51db4463d3328b227fca297f4e966aa0cee51cc641bde321bbf4e65e2ce9605d586dfedb761a06e4c3ccb8126b76f3afc285c9dd326ab6a0c42d2c52976bd56444faacdab953126b25943af37246c751a65b5887729b689b3544576de15e694a4310a656456226f11976c43753d21a65c3fe4431ddb904a4c3415e19aa168d859b554046c6b9cb8675265908ca127755bfeec9927ec66a88470d5bbd4ad550b3f382ed2ee4895e0f6f025a727cdec6d70d53c44234a2ff92ef34430b37fecb0bb554460f19d76f38eec7158776f55a9e7f7b15726bf5ff8eebb9fc0ef76ff053194d7e3aa8e5d056b8ef5e57a67681e22cd1a57b1bd8a9bdeadf47fd82d12c35a751877fb3299c6ab3506cb6db18e49f638dcae61d47cfcbda9849dec65bc1e1191053f932127cb1629755154a6ddb3))))))))))
(br 177
(br 143
(br 157
(pk 8 34 0x4120c1cc399f34aec74865e0241cd83bf626c55ebbed15359064620fdfa94cb6519578c8acdbd4479a5639597bd675d99ba611e308da586cd202016aa091781c1e2d9b80f060ba991f05446756ff6d9b2de667db66d979a8b5a61301c132b4b6288b9fde68f8a207ab0177f9d659a99f1788b05d1168d004a7ae1990f368f6365d3c2a8f7a8ac667f69d9acb356d8bcee66b2cb95598704c6e1a5b69c77178b505aefb6d28e3dbc29b58f32931113aa5841f)
(br 173
(pk 7 23 0x6bac93f6191eea7b34befb89d8499654980c1a4c1e15af884a60736c35a86c9a75810e7ecb6271ee153533c138405fbb6f2c6ac6b396c4ec299413085ab8d5d7cfaf69c74c7aeb7)
(br 166
(br 133
(pk 8 26 0x3b9aa4c0949f9b07d560a499cc9153c10b0b8d483263cfb8f841c1cdb141fe205eb9076c413b114dc278133baa5c437ac7dc96f0367db54d66e6784f3ca267f5f868dfc54b83ed715e306834eeeb3520e366d5c2bc115d9b93f71bcd4d6a3c9cd0556d715bcfb18770d415705b09ba35fba9724edbad132f125f656c533704157c2bc1077579262fd8cd9bca6175aa4c6366f52e2f2a7ee0f86e32bf1733b95c35b732028c86b08dccfba2eabee05ed953f60cf10286e302e6415e36d987d60166d5c0bca51b28bf24452723a17ea9fbc667986c226df717b1404be3baadafcf)
(br 125
(br 93
(pk 8 22 0xe2308eea27f0ef2419cffba249fb925a9321f209475c45ea9d11d26b7defc6bedad152889daef31aa4c98148bb89af04372a8eb37f74415a89ac787b00e2e371ed4532ae49836a22aa09fecbabef6528c83643a7f495f0dc1b1d2b8826eff7548a6a7f0ac17518f0d4dd1df643bbd4793a323bd7d94ce869657c3e17e4a52ca7f1bafc2e5715991fa51aad26da231097cb28aca5147c4e445f2cbac2ef77b51dc37513ef5c1d1a150f89c511bc4c89e57dd1f33)
(pk 9 25 0x54eaa4935376d1c8a9fe36698bbaa4c97cac6b9424bfc29cb00a7c1c8becf477a52070a443baa4f925341dab0aefc2e45b2153aab57473fe03a57523d8ee61b89151f5593e371517f242e45d37559544370dcaeb8d3caab288a8ac2eae7f115263c0cefcbfab29e35332fc7e88dfd2283a720ea893e8f9265fcba924e3ceb3708c3f246bae5716f2c9e27d46c927254f150cb89246a3e94e6e9e49a221b6b8939461959e941a8dc74ce2790d47afc3608e3d97ed5c8347e58021551139fe561775596e25709f281aa2bf8f1d00924751efe478574cae6ee9124174fcacbf5703ae9227d8af5c6babc7cdcd7c27a3967cca303e515faa9ac116730f04130d3ca3e395586ca3964ac0bcc04c1b0648e803aeeabcc721d4d1ae580eeb090fe28c91ac3a63a3048365a6098ef9423355f0ee022a8f0f85))
(br 123
(pk 9 30 0x33a54aa618efc55d9ff1d9ba268354e15fb9145639198663ad303bed03951ca3e14be05a3650aef339f463dcbefbe38c5771920dc295cbc0e95496338e98b834e78e8cd254b97daea9cc347d947b915f6229bc14cac8770502ccc5515a9730fd8147492131565056752f012668a029d49b17f18c61d1afb27e5f1095a8304d045e2af54231dc54e3b8aafdf70b1a370e8371b9eca2f0a4c6832dbdec21d2701ecc785621c8aea8e5b42bcf27d951217f8c78bc0a7717ca3e2de1ee643aa3c742a0aa3448163c273b877a5d53846be9915c77ba9c4ae2f138e5f75f915d52f93e991dd940b1e279974c0d2a3b95e4aca18af5201f683ca6837d90d460d151b07649072854ddd502fa7ae8f834cc1773e8e0ed90dcee9906b4a78f0ad3e47c2bae1af91e0a12cf)
(br 181
(pk 0 0 0x0)
(br 81
(pk 5 18 0x3468ba0cfe716ac2f390c6a14db025f06e5997f74cb28bd524f8748c95)
(br 87
(pk 5 13 0x194345eae0b0c9f72a65431d4b2cf3680d3c53fecdab6a2db0af84f)
(br 99
(pk 8 27 0x150c30a52ed540f5bfa0fda905bccbf7dc64741d1a18ba6748575549ef30b82c1d0d0496c1b0b66ac1c8174cb6530d2f21953e60f817ab935d4146147454bc1f4e6354f8326ade653710cab1a3a8cf5f52e191b8cff30e5349f07fa20bf10e23461afdf705975374acfac33a66f5734c33375efebdb00b2f1fa22954b730d5fb6caf04ab8f0f3a65f20b51a9470454ae74aacacabdb1aa73798e5c46eca0fe3068cf05f581a43a359012b83e5f1b28cd447279b5bdb7328f8ca06e8c53c52b79a9ff15564c2e3a0b9674c862b27eb866289bf39955d126995129239936c3e8f9971a3cdf96498ccbe548ce6535952bf3fa5c1fb)
(pk 9 27 0xab1abcea5c553373a5c9578a05c6ed3fb78d719d6c3656d97c1ac2021435a343035a97f2f884f1517817c5cb1982951cb6c6bfd379bec4209aac36c20b18ece26d25d4755bcee888c72ca2136c355d3caab410259d51c7e9675b2f1578c26da1b0a7f57e2085c2cbc4db056102699d2c5710c8ad85b9bccd35f2717e02cf99416653dd358dde3932936d9a4f412ea5e179a8e4461b49705e334f6cdb19186db28c0fbbdf6636d86617d1eb017a69ac0b0cd466bf762aa779c12730cfa2190d8088c690435220f478dcc2359746230163f56728be361baef07e93565f6bbbcc722349edb65b2936698dd0b0d0dc985edb7102863a035d5718e5566a237d8e837146a32f30147cdf520d8697527c4d8cc1deb33df75fa4f59548d41a563728d5c9cc54feab0599cfa2fbc68fb6d966f99))))))))
(br 102
(pk 3 3 0xb7eed3d7fd65f)
(br 175
(pk 5 14 0x8bfab70d0d9883ca67f828481e771fe05840b5f)
(br 180
(pk 6 17 0x3acec1c1eb03f665f9548234eba38ee450756456c769b4ea3e6c464183afeb668fbed058e17075be529866a202c25f)
(pk 9 33 0x8c2a241881674d53bbcad7aa6b59c2952a2bb5bb2cb61a1b9fc3c477e1195453a38a38452c1e0b04039abc3892288769c36a3b2d46d32d8688c1e030614f36a383f2906eb3b97d5e0b15141d4884d25b27e1af511b4e6a8c6ce2fc6bb7208c56eeb7aaa55667c488c6ed3a0d671b07712cf8f0d958ed8a2db5f93808075c490ee6e9995056506f573da71bb6cd43c47b14485c55a7636da299d03e083a091a2a8e5b601d30763bc4bf41ebbd56e5b288518c75040ef527d65a7288ecc57c79cf39061a231d629ad13d667cd57a9a567015496c0e275b944be5e2f8ae2aa20a19b507535cf69c2f3704d9645c26698ebe4f99eeb73c6e0a2f0d016bb4fdd3361d11bedb603762bb354727e230db4ecb1b9ab8b5c1e9266eec3414be777f81aa91df5b4d9d630e913cf2db09a8c57f6827e33eb35591b8ea192f811e6988099e2aa8e0763eb92492dc371d6a4fd958c2c6bd5074cde6b28ee4fd4711ab8d4cfbb2276c6acabf6df74cda7c230924aff4c7df5fa8bf571dd45fe49d386e64e8a41d13a9a0c34556169aca8dcf1197c0b0f93)))))))
(br 173
(br 183
(pk 0 0 0x0)
(br 81
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 115
(br 155
(pk 6 16 0x938c04c672fbf5a08d9c18fceba531badd2cebcd798f70299bd6131f779935965b45a4d339ad135f9e06f5d05e622cb31459bac6fe8be9e31a1b6bcd4a4d5f)
(pk 9 26 0x79f3fa4785d8ff630a96a5fcc775fb29761b44f30df0a25ca7bee29cf3eff1798efb93ae3444f0bf6db994f611b458375387f9586895853135ed630d6b57356e61b7de52d61a6163bcf5cfec5b6db99fe0abb298fc5adb616af2bb73271aecff85e9c1fd1efd2c366eaaf08292ff93552ee8bdb6275d44d1aa1fabc358428374e1ee4e53cae27610fc441e934c8d8af2fa9e22935526852f45bba65dbfb8d547496e1aa797c5f689a45d44f20e1de8985559ffb369d160b6d9b64f8c0d6fe22da534fd7444663cf7dc723f958930641d18fe4665b589b24bc9994bf5ca373cf649ffcca20d7205b901d24bc7b8afb30a57ed87b9b3928b2ea52e16d935d16adccaf3c81cb93fe9c6ffe31b4b917b140e0a3cb680b3a12c56a38f593a22fdc9b442ff5e0ddcc7d9595c071b1169e4d5867845d1c96a571793faf638d5fcc57626e6b4e74cc98ca50b1946b30b52f09d5c624fde79953463b9b72990d766c7a7308bc452ca09b15b99aab4e6527d77f925c92f4a52c917aa4345acdb4db2bb2e68b020da0f1caf34b8f22c5f8c92e1a8b53c42622f5d84b930c6475eb5cc85ec21a10b15794ba754bfc0d8174b4b89b67e9abed16c7cf09eb))
(pk 0 0 0x0)))))
(br 123
(br 160
(br 183
(br 74
(pk 7 27 0x8f09630b337b1d9d5fdc35f09410d6758e375286109e7918776751621627487ed53c30a44782f9ed6608faac71711ec306eb323e8e34b26c938a18b556ee8a46ec551d32c749652ba18aead05d2547632f9bccebb2097f3413c789b3a58a4363a65646e92a387e19dbcaf52786b76344a4b14ae371dd6516097675472b48ba95db44359e6a0c5f5b04b085)
(pk 9 29 0x413754a0eed4b8e5f70485aec55669cf83118dde3dd84e7e7fde6a90bfcf1708ca8738cbb749765ceda5016171bbe9516c763172574ceea31f75e7aea0aa5664d721ab94b64c72a7696e48a51bddc4ca94180a2c13316688d25a6992c883a5371dc72174c82f8c567243ab7bd2079cf5f298497563976146aa57ed1e73c46a95d9aa3d82492f0cd568a8e5b20d8e14359c941aa526ea98c78142e6364622d85caa80ab954a0dcf0788c2f840b9a07b0aa4aa637d87ee7ac9bcce378ce0f78612c17a393f754d52988c13294e7eff68c2e7c141e771a16d85b5598ee37479e4122a27ca0fb4335aae0962eb279d14fb1faf5981e6ef5b138f65f8482fcf16e644e61d7ec334a594952af9f6461392728ddcf638643f7179a660c376530cd71b8e56532f371fb0cba227eaa0f65b0987e99daa96302651efc2ec25584812aecd02e0cd7c7651721fb3417538f15cce79cc91f64f3899c27bda4194db4ae17ee1bb2a4bcd8d5265da7732b18b307f62942c5f171368fe7986633b9cf1dc672f9394bb6271f))
(br 191
(br 63
(pk 7 19 0x1bc5c542a7963ba492d5c6e6a8bc173a4d5112fad874b7b4e65647482fa62db5d5d4b89d7717e50dd4a3a6b99b79ba4098b8e9fb99b1d3c8b62ad500ef1cae50429e46ee3a6138aa28e5672f8f69949e2bd947d8e01dfe7eef315e6fb0e99eb397d4af77848c79e08c155d7efb15dd266c743de9b9edaaaa053fa3a2383)
(pk 9 26 0x4791f23ffd22aee628516c2c0a5bcf23bb8b1d5c2334b3796d8e61c24a3b391e093723fb40e84af99e32ab98874beb20ea942e2752e19cdbcca51a3a82f8eda678390be78ca8a0b8f329dc273a51d51e176f075751a2c710e791ecea1ccf49c8ce679751095d658a174166db7ef5c372b84e9f638f637b68b874be14dd3cf47a64a8546e150985dc42acaae2f8488b9b4c8557537e994a5730eb2628f418ba9394bcf4166d323d88fd72dd18fb51eb96ca38f2ea1a990935f4faa9cf354147b7d91df8a3397c05f3eac466bd9638b98f2c88fa31d7864fd1184f570c7b79b1442d338d2b1c8ff7849f68f5d5321efca6ef49945c7979b142eca82d304a65bfcf994161191f4bcf14aae8f172ea09d5d1e55321ed2597dcf4c8bdbca52964b4caced0a97537e986d6fa53542eb2cd4c8a8d2cb15942e3a34b79a3e3d242a30bf7))
(br 174
(pk 7 20 0x1bd47255c8a86ab31c3f2a41d91df5c7915dd21d3cacf16b683151dd8f283f232f9f71c8a3d71facafd66c16e8c4b41e58f2dd04be2e652fd16b62be69438b6f4995e457175d8688c7534b0fd7333632e685c3f593cafc27a6026f32da2d7f6e04cbc846b97caf0576a388c242f536d)
(pk 9 24 0x194fe9155db327e8ea04dbcfb4f87bc2d3f5b3e78163f1e46ec70b8bd9b1bbdf73edbcd549cde62984b150b93f354832d99d8acd0ffce6cc0b1baa73cfdb363a629bd751a28a04e5d70165ec609b732b35d97cdee787f161ee39ed2de1ee66eaec4521ee5f6f22f3407ff70b618dc0b453731a4e45805671555ecd11272bc2657fd9aa0bf5c4ebe17253273383a674be61c9ce7fd95e121157f0c1a3cf0eeb8ce5366c8a8bf3e04c9bf2fccd3442393fb8bf527dc25471dc5d8bf935f54fdc8fe6c168b04c772dd4bcbf625b50ede3995c2e5ccb92b4b60f08d9bf666de617b4766454185e7716c4f4731d720c0fcd03d6d526693a2fce4905f241eae6716ce7afcdf2663b4e21bbc3638751e6f51927f9f22a485cb987be2f30bcee27d745ff42723c2e9227d789828c3d47571d2f8465ccacc13d36301e464e10ba4276f4962183c4e6e6452b6669ddb72db8462fc751f2d83a832df9d8cd7a531f3ca56f22c8c3d5251884b79a16c3cde668fe8e0675c699ad10260ef3d131dd16cabe139dfb2ab306b67b6f7))))
(br 183
(pk 8 33 0x2df4531eab015b8ee832af14568b96e1fa2291ee3b83f8f0b9bcaa6396d64462abeecde29026cdaac55497dd4a17bdc0f5663307f16f33ed17047a5061a33799bccd91ed10b2a243b9d8b60f09499275244824b68307e10340694a58363a25e6921773db5854c34708ee2a85d0636208fcce046b6157cc435436cf2fb4c158e33b8af70fc132260b28670dabb5c76ff1261b894104cad1d9883c0e3397d56234185c127fdd82e0fc0996ceabb1dbccde6aa46759a0b15560d7065307e82ab1d5fe5f65cd)
(br 166
(pk 8 28 0xa322c8f1d2afe751cbeb6222b859f77e66d3e93074a519e6c9c1d62b182fc3075afcf02b157e923304d942ff72c87424a3056f3ee1d5158cbc39ffb16fce0e97327e4e1382d14b396c29f72f1a34de6547b2b3337ef04b9e7a472a347d643a56cfb1d6b84e04adf11f76b9590857b43b66c884e27813cf8f0ab741d51d6414bed8ad31d2360af319b3c478743d96d0da7c4131986f390a710d1ac23090cf374a66e641b65051737436f31ed46dc307a0aff36bb9750e5bc6f1a75556a3b3484753fc26e95cf1502c494665390562b4cbabcc7515058eab9a66f0de753fd640fae0b65414c8162a3de6d1e7116c29af9b590902d1fcf37c23a46b8dab9b63c8fe7a65646eb3c5e77)
(br 152
(pk 6 21 0x1d3cf086db32f94d8c0e7f8ec35868aa3a896883ac4b7271fe0a0f5d9598bcbe6f108265b6bd29f7e79878905ae3f)
(pk 9 29 0xae41883114bcd23f03dfe0fdaa959eba2d7ec304463347eb65f30e50c8e5a618fee3f1d179cacd76c52d2aae8a4b3aecbc6768ada0c6b8fc1c0d9aa9ac35a0c551183f5cee0740e8f09af8b61b35a5661adef151dcd206bce5b430791e0e79c6dc4acc048a21e50367b86bfd06bfd7cd35d7e04f345c2b84cb6234d68f158879b84c6dc610f394c636338aacd1dc0e133086dfebf02636dc765662f52aec041e837985d73334cd9ae79f0b19bcd28f178ccb6b3afc266aabf4cd1f9723b52b4405060f2b3210bdb307868ceab1bbd06334dea51fa0d04c4761bf707f1303fd774b07f1641f9c1fab32f8ee79f2877c37b8d147ac85cd503b18a98435d2ab4951c68db9a66e1bf0919855983cc2b67faed0663b4058763a0ab237c769a65525c81c5fcd8558acea5299a6cf418d973c20921597ee3a5e0d2f08ddb80b308ea0d3b1b5491f5282efd6e12d5c5e8333cbe217f8298e97c4cacc1db4468e6ccdc149a538bd132fa0ccf2ff4cde224e1e7cac8f7979876de52b75471bbecffc289ed0d57f9a23fc6cbe13e38bd765311e7879c6d5d1ef3e61dae7afc5e7789)))))
(br 81
(br 101
(pk 0 0 0x0)
(br 199
(pk 0 0 0x0)
(br 133
(pk 0 0 0x0)
(br 83
(pk 7 26 0x1aeae19ffb458ff9b30c1fd5959d2bee635d4c66f33db4bee79fdbaa79ae54f58f49bdc7f75afd8ac70d85fed8c566f374551ea7bee1f80defe7350afd65b33cfe37637755dcd51f94b5c119aed96af)
(pk 9 30 0x294f2156510b1d56bb9d2ccfa972b868651352c4b9efba0dae0f35c7e07ed1cd83f49a9ea573d5981fa0d1214bd251f0fe760dd28d5664d9b3a628b668ae0c1b262f23c5cc35162b026ec2cc3017e7da7a5c034af529e570dd877fe0a2f04fa52674ef73d4fb091eeea93995c36deff7e717a6beaa0d0dd4b7b95da7ae99922f49769cf27f3552aa51352e3dc9cdae212b8c81b199fd566d9969c2ef534e9f011585764898df5e4939a6b5ff35d323392f3624b6f4ca971925a9735635de505d647ba3f2c24d9dda676254ba2d9a7f8dde9941e99a7ae65898645ea7b741ef651edaa79269525939bba9ba576552e6be9aeff729454fe6f17f3fac44b361b310a22a949985ae68e6a3e3463cb6e7a9f6e1595c3f5ba4b61374b600f585d3257375e761650ffed5f0430db889dee31b70cfaaeef3eb9bc168f4107f1f0ea8354393e6f3f8eab2759c9e944c296f2d9d28b6afa6937ba8cbde3c1f99f8f97bc1fb34fee0bb69a6f49e5776ba64a6eab1824de8f4147f29aaed976b)))))
(br 157
(pk 8 38 0x575c2e7f4ca4d04dea57bca509b095c1e8363b374d6e8b44da773d64d337519a62e15bb9fc669937908070b8c72f305f8854fe04153fdae3e8f65bce007b34c3fbd265ba8bde704d511e12eae894db5d55460599fb04e949779c0fdcb6add4729b7311b7415776b3ce92ee2f6eae88845e0d582f794a4622da8f1f783b329e102d9f30c97308d568f9ccd618f785fd816427bc230b34a099f114bce2ab684ed641335deb883ae21717de30fe1ec60a93658cefc74318ea3d64461acb99599aab6ace198353c6745afdf66b8b391051546e67d8df63ae8aeebf1dd176b35e4b9040adc050b09b36340a5f85815fc93ff8cde5d4fb2a377699d053fc040e3472f319f19f0b1f2099a3d9666a4f8984ee1bf5549a66b850f817b627)
(br 155
(br 125
(pk 7 25 0xaf4e538bcca0c145e5ad7c66494fbaad38e5463713f1ecb413ee95e68f96b5729457085b4c3051840ecd4b837eb4ad3b4cdd17f597d075c6cd264352f4a2a628f6595c5e22a397d474f0f52a337bd675fa2c7769d6426b5a65e7658bd4a8f4483ea7b44b581b3fb76aceb02330c3eb99411bad10d1d33747a95e60aebab8e8d10df1)
(br 85
(pk 0 0 0x0)
(br 89
(pk 3 3 0x15b0a24bbe5)
(br 117
(br 160
(pk 8 26 0x2b35b86e77cf52fed32bf6cd16bb8d02ec94ade06951936e302dfa52afdeb713d4b6d9bfad382864dedaf4834b724fbbd4464f9452eff83c68379e339a5b34c2d1a52ea73dba36fdcca6b1bbd7e71cf0f7b5649ac75ddd1fb44d3588632924208cdea386535e14ca4cd1f785ba5492f36a0dae2d9537e505e745f6dd6b908fe146ec92eaf503f6cd9c7ae537bec399fc7256badae1e6bddcd7e23797daaadca48ce7f55a9533b47f55a2c68c7f7cf17076211715493c9757457e09bac757dccaff96045262ec7ca6f2fd0cd15dc751b826529a29327e833111794c88de1beeae7bca3b4e7bc282eadd544da946e9c7ef96bf4c3e70b615436ea4c5768b6b1cbecbcaeb1d)
(pk 9 30 0x3c83337d866c39433792ee8622949a64de6eb880b9d2ef0643039fe4922966a4d326236418d05cd9c5a64d5548bd265cc5541aee92070f9a220d8ee2ca2f3dd35833833fcdd34826cd5fa4cc44523a5f3a5ace308d87c375c3a583709779973e09afd1188506a9fb1ee0be507de74d61d9babb8aa1aa97a9f59953f706ab27349713edbccfacceb10768355a6beb1540e199f6d165065ba7d84cfe9ad9dc241c9310a758e866bfb4a3ab31b907f6fbc31833c83c9aa5cdd0cbeea9715facef55dd266f07cbf966d610263a1a2f19d96a94997299b703a374338d6567506675d2c3bb57e0703f3449daab991b7ee6b1726d997f9962c4d7b43e30e1b6220dcf875460fc983a5fd6b72ff8637a94fb058d3d22f5f946674587706b73adfe1d7bcbfcf076dd669d2c5519c86393094ba4bcaa3b19174a071544421cd33fcebf32b3ea932bee1675565c73aaddc0a3a07708842654c90fb896339bdef5faf3afcb9852f1061b36e15f8fd3ce4528b313fcdb323fe6f5959925bac92feef3e89852fec76e897352f4a19178d1d63a45e561cb0cec73edb7af9f121d5841f78693155b44532cd5b))
(pk 8 25 0xbf8c2b0b51d9516637f9723b6d3554a3085bde92bf28c094bb5265d5520580ddcf7aba2ce38d33d634404163b4997d053201a52a83fa64142d4bd6663ac2f2c5fd67f411dbdecff826bf6137272899399754973afeebf4eb3375552a5891840221f794bf63ddd5516e8a495d8d32bb9272facc2dd2db107384c37dc37fb4d0db4bd60be794a73cae1666a7e5553a473c3f181ee7c5893ca30b0f8300d1c12c4207e296dfd62d398cc70b0a1ba1ce35957927bf698d7d976b)))))
(br 167
(br 115
(br 154
(pk 9 28 0xee827081c25b66ab3c362bb0b6d08c9cee9ee05ee63b0d3091662af6baee6199f7dcd7c24304cbc76da14025876e41331138f71dbef97146b9b95cd46da702642617bbf8953edbec0bbf33a453f7fdefc216a9cf79ca6b7104cc276eaa3dccf97ff61ce98164224bdf99f6197f9abb0dff4d6162133f70bce44bb2a4b99f1c35fa24619da4fd9863cf33f163a5278cfee058161325b74a2adae56825b93569c89710a4f013f6169209e5e6ab4a2b1c94a4d817d12eabbb6f18afbf155b99aaa38566ac42addbba3ddb4e91d8122adb2732ff9aa97650b98e2b0b232ef4f3211216a38d1ee5fa761eec35d8d4c326aa71dfd86b9facacb35abb7bda7d99b30f49e0f77ddf82912f8de76da4817163371f744e52c1322c4e3b1ee5bab1b4ebf7dcbe08996215c16e64fcd51186c4e22e4dd9f6d32ff939bbaeab6df773e94a53b1aed7161a9)
(br 152
(pk 8 22 0x925281abf0b2f0442e0a4ccd810bccc56cb0d91603761e110dd91765d811aed542cceb171159c4889ff3cbf1ac61e9323478ab2482efca9eecabfb91394bbd320c77f65df552efa25deb9ef2709f09ae452411a4405960e55079dde3542a83ae63b51c216267c62a7c9729f35869358057353eaccec486242c60f8b0434a7b8bf62259641ed763096bf616cc6c8b01efe095a1b32302ee82c3776145ac4b51e641fa1a9903c79e91ba4d8a4c8d2ff8344f28cf728dfc8d5613f42c4528b199ab6e0834668328ee955a5385cb963410977e5973cbfab4c9721dc9a7e0dd0633712e58a46930f03c35472a91e07d391e518b8ffa724959e72c2f458085046a5dc57704b0b63a32ac6765b659cb09d9d071baf)
(br 166
(pk 9 27 0x59aed381ae0d9bb778104de9fbbc32ce9870c5b306227554c13096796d978cdd9825905b534fa2c63f958f24d69dd163490bc78938302b0e0f4589d9d78607713502c13cfe301eee233efba1b859258c0fd10830a5bad59732f27306f09f6fbaa71caca526e74c7105d31702dfcd3c605b500a4bfd662f0ef08bfc75205c92a733139aff816e23b4117b5fbb4a35fd1ebf0b8cc752873bbf6390daa4755d3e26981e04dc50f263f9594b91ecbaeae02a0df73f88c08a1e945e2119c908cd76985786221b26a4eee20d6b0db340b727f33468899b9335e9433618586eb2619ae7249f9b269aecafe01eaae894a749f6163ab36059cc795d398738ca5110df3c0b0b884372b8cf8aeed41abf198fb0bd77135c327f418cd94d694ae38fdbcfe335c07ee7dc164814acbfa91864deec1314a1c675a82838360f33617546bcf143f4529cc3a3cfe352357466303f43646820709b6ff972d5b9afd4ff886a1dedd54702957319148379cc9f94666d399d6e76cc816713ef94723fbaaa91d97a8d25a71e49b01c6ca5932c998f294b0beed577156de998a750c86b94ac15bfc11fe64a3e88d524ff279471e4ce3cb)
(pk 8 26 0x372e941a094d163d347024d35f1b6c0249729702934ba6a91feee7d9b312c04a3ed138bc3234e3af4a8b3ee0852f7e6a83a561ba2db498598acdb6d7769aea36d2dd9b6643707b9eab4ca4cada308e509c0456ae612c0b9ff5d8e8b0f0343f4c7f3a4f7e166b663db1d4c53e786a3da4d286b4b9dda6166c987599232ec7f636982c35243d4703d0d1e4790c8d33a70bffb637deacd706dfaa695b626c32499cba292ca8b4cee65fb2b1c866549a328dd25fc1147236b303ced324fd5714cca0bd3cb))))
(pk 9 30 0x3ff0cf1ae9feef3e2e7f1536d281b27ec71dda9fcdd796502f3256f51e556f565a0c082f6b1fe5584a95d23d45d4b9ba7489b638ad133f8c3ca352ac50594b9601d3a7ca52afedea225c5c772ce5d71af4af51af5e0a27dffb48b026e54bd416ab51c78125e28cc32169d7e3fb79f59cc99e2d6173d824b9a8d13bb87ed783c04166f69dea3304b1d464fac976ffab19ea30a3f8260c2ec3e7fdb75501fb264fe09a5c7f95265a8fb59093531dbc2b3220f677633996bbbfc6cab049bd265debc682e57008d13655d18bcd75caf1866bbfc6cfb995acfe1a92aafbd299d6cc5e1a830480aacacc66bb5ac1f10f6cfef21e4affba53519ce96db15e6efdcc99b2e64c03947f6f17e6abf76b1f7af2bd779fd95b602620987cceddedd315c54ce62274cad49ef5116b8aaad4078355b3487467495f6694af2942ec319336ba8c355f4404b56f1dc07db3f8163e9e44acabdea0b69d963fda9750ba651eb5c1))
(br 105
(pk 7 23 0x1f71cf2fb59aed135e9704c4e1b7d80975eee9fc2806ad6175fced1786e780a6d64d05bf09e896d9cf276e936d61fa2a93f46609b2c56430d79db9a26f3357d9a2e35279c5ed75fbba5cc143689d396bfe8b586a48afeedb3ef13639897eff3459609353efe704df6fe86efd0acd59ff0b)
(br 203
(pk 2 1 0x34edb)
(br 169
(pk 7 31 0xff8e688557ff3c9fd46996a0d67836553c3331fcad961be6c6b5e2f9ab6b336ae37629ca5f32bd9b354a6cb5cccd9ee27c2a9c2962765b75e7b69216eaa2d68b219babb63859731386d9b15b2db99ae502efd2ea297bbf7)
(pk 9 31 0x15812fb3f432b562bcfce1969d16cb5f9e66195a95b75e2df09538bf13f0c9a67b5cf3e6c0e020d0b8407db4935d8699030fcf9794cb8434bebd7e0d01efc554d700e1f78fb61af66c0b94c25654e9cc2aa6bdfb6d6ec72dc6dbabb0b0170f7430859fe5d405e6491a14af656a79f6cfeb5d97de6bafcbaa2d8e2297751ef7b28bcc3cdab97ec24e799aeee94bf99a85fb989658e7f0d26b6c43798296d81057cac36db1c5963afde19a2ae276e869e7fec11f0c55c216653fb08af2564babefba6113af9ddfb99b7748a45b13dd84f961d55f69f093f0965b04d53b5b583dfcf8027bd46eaaab2dd5a745385dac452578dd71ba5f8b18527859bfe8a726fd9b3dcc619396bbf1ef5fe1ee86ebff559ef3e967d8d79baaa5261dac4f02dfe5d4f79a3b6529afdd761be780bb59fe276e66a15f740bdb2ead386d7efbdfa655ad46e7aecd4324e6017ce3f56e023fb96d622913bcd763363afd51eb8684e6b982eb5e0bd735dba3cc2cacaebff0cfed3c4e787943629e9ccd10a2ffbce4f029bbc02f5ed67b63e13ce04daf6c52a6b27e74934d173cafe1a4f052e6bf0dfd95e8f15199ba0a5ff669862b2befc9a1bfbf1)))))))))))
(br 123
(br 157
(br 143
(pk 8 28 0xd3bf2e99f1559ad98eac77dcba9863b12bff5ebec9d378461d8d0ecda56dcab2f49e1dfa99ba62f7fa690d2699f3866d277149463907c6158163b051f039e9986333fdffa8d8e2b0b8e48a0b1da26a5d1f417deb9b40e6f47df6323a4a9c43253cfbed6dc516090aa9de82c5b151d19f950e8383608de82d7d9a3e09ee38cdc430aced04750ef5c320b47ca607831ae2a7d9d84f2981d8e154566c7debc7cdcee0cd06bf3abed161ca0869d2d75d22b182c21f899eab0af1c3933f2bbd03b3a9190d040e09a315a6e41b66f22975ea2c39919722110e796305b783fe2e3897a752335f1c6f8a45688f95a745e6a84f410d015eb14958f0ac7228ce4566b9c31ed8a072341558178a4568b97fa61926d9)
(br 119
(pk 9 30 0x46661ff79f5189b14ed71e430daac877a3cac2bfb7fec569867959f7d32a1584b1f7b0cec8398f7d96d0ef69b18ec55c5bcbb9a589ac8c723d178ac78648fc520e9d32b6b629f6d36f7fe6bd59d4c68f79f136ffce962b5c752d91e54d3c52777a266f5ac67790d7252a93dff85c74d9d167a5463352e531d99f1dc7ab2391641ff39bf8fe6c3b3c825749fe5b1db34775d9547dc41e1995675299565d59d1656954b856d61285dbc0bdae567d8fb3b44b9c873f73eea74597ed7a5233c82b1575ca8563fe1cdac51dadbca5cde2bc6336665d3a47ac6b5888a81f14c7916fbb3ea52856a945c8c8607158697496ecd8ea53d32a4186b04cfbf52fd16836cc54d24a02218ac1c442534a9b359b8f1ae9a34bbbc670bb785622349d4d10c83c3765f45d170d99f5dccd2b0e4eeb5bff75555e323c370ef6cd5387dcae3cc31dd53c7cc63751a286c51ea798f6f0578ca8679dc53815c7c7a6f45c7c96150e4cceacd86bbe9086dfd17bde73b674a34a958f4c17dfad87247caec82e25bddee314866d715a2c8c70cde795ae3cb77d8ac33560f09)
(br 183
(br 55
(pk 6 20 0x2ad5c32679863d2459d4cc773895b7a8a743bc57fb86f8e1ba1b36536333612bc94aae2e3374abd3362fae34c10598cc24c6092eb6aad258eacd9e5ae0b2daf759412b)
(br 47
(pk 8 26 0x3ec8a3bde4cf8ee3d4587322bee7de733fd1e393374605f10876bc50cf8fc70ef1bff0e58c5cd7058b58aa25c7a56b558a8f670fec11d1bff4e615087638bb0c14e7dd2ec55702ec8461ada7a44383c5dbdcfb26cc60ba3593a29225da74baed8a562b46e327db8b1ccf30d53879c66e8f0ed14722beb9a6ba53496823ade82a7f8d67ea37febb52e7a4ba8345b1856ac122b858641484ab5b8e9875b2155ac5c5ac5ce4129e5f745953ff171cb3c568a82eaf9ba5)
(br 71
(pk 8 23 0x11ede3d9157b98e31c1c76251cbff41bd0be320a3e1663a3c14effc4ab59bca82b5d458491f3a82f8a48f05ebacecbbba98a712e8fc6ab30d53b5cbddbc1cb7a3e976987b6b46f3a98c4f23e559b1e9b5ab8af8a0aca1e3cfe96c4b9cdd43fe7a4568bb14b5c7534b049a282bdd8a6f3303d95de8c86aa662ae20f19e2e0a4235eb783506d619e980eae4791e38666bdc57363551545e22bd20f895a0f6e182682b58e1af773e74526be6c468f5acdebd21a5)
(pk 9 26 0x16b19844bb794d8a6f57b97b8ca5ab2282cd32a5f86e544f2f46f0ef1e45c7471b89ad5e9bcc354e43bc8c8a8f8f34a0b1bc17258ac7851b7d2b4ca51c30dfb093ec5736821d9e504accfcfb5b012359d76132733ed754123d4a8a15225ef13ecbd3868306c719f150e5143ade888470641aeac71597bc4aa10d1e756985caea533e1592ca3715d59b3ee0e69c45da9c648f9972a278130cc3d8f2b9754b7a228484f6397b041623ccc09d28a94a27a085cae09ae197aa54115e8a4f70e434574279bac95c371cb14e6cbde2c308c5432530b9727941b58cf9f416a5c337b86ed33ff4784c3334b21b4c0e533c9c716f4ae04dc4f61505dee7d8b8ba572e45ee2a7563c794c2ee2de47d915c241bfde6c15e26f058cccfab77becfb33eb292aa3d1791d29c4569754b94b1ec52b5b55158574d7b826576385c2a3963ac95c2f9b13efc6f3385d04f2ae26e2b0b92587a5bee3c37b24566cefae8b))))
(br 207
(pk 9 25 0x2b8f5ee7d0147cb603e080d29860b0df04ee5ee321bef62e631d228f3e4a3909152957bd35b41cfd411a1ddaa9598ce835f84f2ea5fe6c0bbdd538bdd6f4cb71928e0e16caa28cfbe9057baff663e9d88a41dee4320955d82cde034a20e29bd81ff825ba0bcfb1c34261d6940e413b1750d5b952fc243b19bdd74597be3058cc2e26b7c120da407def1612bfcc386b2dc59834a5b5aef1491eb586b629568575dc9a5d1c91416d31095a6f12dee6706aa7b824b9692b3230ac6409b5d4a9acffcaa1ac4622b3aeca98cc7057be5c7ff6e09df9e75747a6b65ef72e859b1466ab1d4de2aa520ef6d75f8644abb3b23da61ad9af4761d37a957b738c6a539ef75d81eab47b148e5765c9d8ba1d33e73af6ab5ea3ed21d8c876691666becc412974d47d13c61933e3337aa755975b31175ce72b086e94595135b48c676330f77fccf88df97a83635fdbbe88b0703f7)
(pk 9 23 0x2bc7b1da638c7de85d4a2fc742b3b95d8e3b3e84382b3b68ee71b7bd16b49ff1d4a60b834a5be9952ddf74147dfa05af4b71f6f4a8e199f3551a44f166410f34a8a51a0d1e33fb91fc71f6fc1ddbe688a052797fa63becc1dadc2a0ecdfb97b256e180ad6cba4b9a4d54acc843d8b6566fe808859733e1abd92afd230dcb70b37b66c7528485ee769ac62b37808d8f2d872fa0dbf06873f63a5ec64bf5ecb67bace1cbed1f6cd670c8a99e6e5b8cffb52ebf2de98fba971db78e4cf8ee92e09e34b6bfbd076a711f7e21a5094d2d9c11a4ded3638ad4a11ad8483a198b26706f6198c87b638ce4d47c1661bec72de5ee98c726b7ab9e7d539f79b367a6bd6391f2b09e49fff8ecae6a0a4f0b82c560709e4d66da66aa3dc77f72f67f76672691439dc1651d9e34f9f1a47fd27856cfc5519b1d7ea3fb98cf17b70e5862a154d06fde3d7e66877762565c3902b703af67dfbfe5ed97dccdce0be99a67e19bbbd8a56b3799b7a1a3785d6b05e3d65130a9ec94777847061a3d9ddb97b33867b4cdbf2d604cd6901c2c84219d80b735acb6b289b374a5f97b175a22ec1594d65744cee210efb366df7698ed4a7dbdf5c268b)))))
(br 143
(pk 6 31 0x1d9d25b7d9751f5595826021a0f2f895840e4e84b5c792195a6a894be07016104c34df1e15a99ae6e230bd6ec2327f9a5ea17151c8eed3)
(br 152
(pk 8 31 0x378166c2ae33378aab28f2fafce94106122bcb4ccf44fd45985f61f5a555b55525d04798b3d5a65f37ac8aabf45a09d3f76b1d26f1ae6f1e330d83cbed31c81c561aebd770c3138a5ae38612cdebfb73d5888d6c32ba4568b312eadaf6a519b19bc5b5f7dd86f4822fcbf5dc556c305d11581d8c661ac1e5faf0b304bb730c97344d77dc4dc3e66204bd761637bc7b9c318e988cc2321165dae1ac1e098dc6c19211c8e812d8e1d3058d5c323a0eddc466221698e404d2f57f9eafe8e43593a3b04c5e0e99b715ee52b6dcbebb2edfe024487469846cd22325)
(br 117
(br 163
(pk 9 27 0x16648cc768ef1eeba256b10ec75b836457d873494778cd8e5f15955ecdec615490aebe535e263a401dd255246d1366b158d7b19d466f59229ae729d0dc3ab5c6e50e5467635ecdecacd8ad8eba067f7ae0ac6ca9e966eac3352486546c0ea87aeab3111ba58ea319d657b6344eee0dce64d44d6b5f19d8ea355ac9f6aec692a532dec5d390ac5381b33cba9357c93465cc5d49338338e89bc99524ca76a5bdcb25f3ce9daf05655975c3b5efea066776e2ddeb381d6b32f8a22bb3d54de7230d2de56e52c9724b231124bb23ca68f356cd9d23a4aa4b3461a9ad64a06c87558883c4a7a379087b23398f1c3388add4cbff5622e0832b1d8dadc73ae06e4915f63d1c8844b37b18ae6f7a8dc556b62e506e2615ddc51e192ef42683feafcda4b33f2b5cc30d0ab666bc966ebb86e663d0dd9b0de4b3d2a35d05c674a198e6fc43bd9e1d8e55caccb258c59c616788b150d56172f955acce6fbcd99ffa344c67638f4b0dd1793282af237496339db1de9942aae6bdf8ae4a1a5bab32ea6199410e365709fd84aa619ccc2b8479a506c57658d885f2ab763aca8cb26e570099baec944cc7497db156e1a92c2795ef472751d)
(pk 9 33 0xcd8ad3781d8ecab22b33d7708d1255561b2b8d11d32f1676170abd5b311abcbd6b33476696b9e4ad4e96b17234b67f6b12faaeeaf2fc74678da1876231b8a88a0d9fbde1944cbcbe696cdaf3a595f856b129598372559d9a12cb99720741861c9476831d22c8444b5a7436a55ea18ca3be705b2f2dd4acde7af610f184371d7dda7695e4ead625bf4c2342f99709956d8e54c75744ccabf2db0b345cc2c63a82d131d89124d3f70785c0b1be127437362f76b5cdc32a5fdafd6f72d67a984bf6b7dc7712d988c04569723366889aa237dd9b1d81d0634670da9889a7fc5b2f8ceda39c68d8362fd5530e38bf9a1556a0cf7b488d760f0129bd588bdc5c3abb11b5c437ab486ead6683c05fe29714d7c0e166c6678e96f19b1c56a3592d6c23266d5cb97ac4867ae44d58ec46bd1730a9297c671555607da66cc24a2e6d17bfcc5b3b70f28630dee158ab1529c550d81c3bb4c7ef2d97b979eb6b5b9ea66db92b442e6213))
(br 112
(br 192
(pk 9 24 0x2f0174be10bc66f73cf164d30ee18845959cbdfde637f8a88794e3fc39928f7b0e35b44098131bc1a9c61178f27712099fe53108fd20cbf892204c4ac23b0fd0ee2cbdcbf2e114eef78959d136870bac90d255398bec136ba0ad8083c1bcdc541f7b9ae5e22b2026b9debc4499a346f73b086bcc70a0826833ee492474835390626c60f0135d6c68d735f2906cb0421e4b3cca8dcf36f3cf19ced13a42f6e0aeb80f65d2591443b4385d07ae7ff843751be38c5bd496f35ece0be324b1485c3febdc19c66294e114bcc487318799cd737a4bee8b22927ed067384395b36c68641aadf621c623ab737516c71307ebdece632f7b99c09a0e09ce4194c0a24c719d9bc231f1480f7b8aabd067a51f1282663a69de53282babfb83bcb770c9d22ef2a0cfae4392467fb28d24dc2f8b24aac1e21d128b418e5f6898dde433b1d12df539848acd83a7665fe99f4586afc32fb3ef1f35d554e924b0ddccac538f65f430bcb5cc5f4c354e0a486071babd9b7144cff1115448d15ba5)
(br 182
(pk 6 21 0x106c53495ff9bc1d371505c8ccb9b4581d59dd2862add283c502f135cc148ea308ee388f25f51aa79c2e2f1d6299c79a57d2d96e7723ec729484e941076ea4b6b)
(br 197
(pk 8 23 0x2ce3f4541ef38b8ea05ecef26a98bea0b3acb89ad1046fa0f0b365cf2ceadc8668ab31f60c832e4ee20c959f06ef71af0d559ba8b0b9d22ab7f397a5e23d9a2fd7128cf4bafe0aee5dc5e0fbdd4ab6129e5fe613e96e2461bb865f66199f313fcd25b0998e3389425bba8cff449735ed7b8e5e649e4d3134a2ccfa0bcc62ff0e6f7cae206e3889e4567faf766c148eae289097ee3c8931df7184141a697256808aa620aa6ab312c44b9b363ab0a26bc5798be8956e8b33e68a257e3eeb995fe1abdec95ecabdd9704c0512b75b1d045a21752b1bcc148ea2a3edeec72d80a0cff31f5)
(pk 8 24 0x3a2d0608c88a928b9e10522e66cc957f29c22f4b1435aee0775cf766c452216322e5074c6f57e3ee25e38ea23c9425bc99acf99b0944245ca63155336cf84b8a425bd19a3b8e0e112f4742fcb83e082e19f5f09858e6589b18eacdae63345cc42cfd5f494e23153b90482c21f75d068c1ac74d2de637a1928ab1d64c20990886f226bd741638ab1565a2f5b580e0ed9c12e1179a21bfd8924b883259525bebd4de19fcc16493dbff67454b5e6c8f66df6f3b34b8cae36701daf041b9a6ba974790ed665899ae46629bf20ba44262b64159dff8dc14ac9cec6bbb158e09476241eff))))
(pk 8 27 0xbf7ab1cad68721b0a4bb666aa236b9a58886c398a7b9b1f5d160d99c0ddec5cbd6e8f2bde505ea78cb7f53ec3a86d4c9a9d13a19d4c4b1341bb7cd17a368f210858446392e622897ab398731e136874afa7a8b6558eb91ea5b6ce3d7b448dd8c19edc6c5ba523c8f7d3b6886e5eded858e22905b19a4420bb363c765b098c2f5b5f9836250b656c7b3435889a597c4617cd2cb9d7b58bf7b0cb1de6344dcbd1b632d71233db85cee0eeb95e9e91eb355bec4eddc3bafc554dd0cfee5af291e3bd731ee62e70a8e3396c2fb4615f94cc38ce5f17dbb1813610d5b597b296b2daa75285217a68ce4a0136965c457ec70aa4c798e6f6ec61aa56897b110d078dc6c225b3b7ac15eeaf))))))
(br 117
(br 143
(br 185
(pk 5 11 0x3f3545e5af4ff55f109e1d6149652f8be1f)
(br 157
(pk 7 20 0x5dbdb506cd2e884db8c1605dbccccf6b81ccdab36ec804dc21b6ce71e81cd77d45934b7daf39bc095065b36a09ea7906fbafcaba7bde69154588c860e0937b2cbc2aeb6875f8244adace974a68b6680f8ef43adad582cd2db1d)
(br 183
(pk 2 2 0x2fc122f)
(br 187
(pk 8 20 0xbd1965450e8f22b43038befe01d70ec195f0380d90bab5c21b9befc430b35f8e4f256b8af7148bf114f7c538c6f2f719c303d215f1bb4b874acd7ebbed8de23038df84d71730c97078acda40f1d01f9421d75dc44344a6fd9afcbc65047efb25e02c5f4351cb88de8a198bf6c5fbf17da4fe811c43dfc34172ea8c23bd6aa9e4c719957a133679b2cb18ebee5855be8131b7b15f709e4eb2b36541f)
(br 186
(pk 8 25 0xe114c3b6d46a7fbbafc04ba691598cc6d5b79635920eda8798fa703dbdb3ce83e022503aed670bd8baa9235af3d2078fd173de69616dde996ab618756bcbacb19b6c34d38c366da9c183b31792f71d848692e8ef3500ed83c199d894c5d1d98e82b0d8785ca2959c753130ee190c4b65f40dc2070901dbf33a3d1a8bf180a28df84c7d13290ec89a435facebb2eb34c4ad29b0d2407c8602bf5b9aeea60f7f43bb62ee3b7afa164fe1d459d8adef317d53d7e73809a4badb490d83128248db4ff)
(pk 9 30 0xab5f8e6cb70c21c66aa3ad72e6effaecd52f318f469d2cba436d36d766a946152f92453909254b0120f1de8957ae0d9bbc928b096bf1c8d2fcf4088b92de1b75e435d8697b6b5cdf358ba8a179d2d35a264e66abd22ba23bfe84f18ebcc66a34ff31367943bc4676bc49af027fbde713b1281c3e69366626906c1c463133a5149e4adca51b7995fc1ac421a0e378421a5686cfe07311b97b8af46f05e8ac76bb886b50beacba1bc66cc743c31cee687f0dabbb3b03cd9e5350ea19b86832b576cb7bc4acd27524d25d1198d0dc436fdb60ac57ad56833f8a292103a37659a63fbc258c7aa0701d9aa301eca18864a1d4dcbd1788c7afe83c3a7666b7810c76f1ec0e766cc087df445808ab088acab0ed0ecdce91646654353d963786b536d74c6db1d7d008382ce0cdb0fafd4c378debb45a990c5302b2a30ec060c2fd9bcebf348dedb5d086de6a533fb6cd5e23c98ede360eeac9a23218cc75f5fd04e1))))))
(br 155
(br 158
(br 157
(pk 7 28 0x13fbbd47b2b36cc34ea4a66cb633cd63950ad147deb8587f951987cc7a337ac883217f4fad986d2866cd9b9af7b13ae779c1d577754948a4d5fb158e5b1e82c663751ac9cebd9bcbca507f88bf4ec5af5961a4a82d4afb631d)
(pk 9 28 0x2b524d5da8b3eacec6070555a6b958133702de9492b31d1b4a9a44a45519ae6e92bd9bd0dc4db946d098d1ae4212e945b90af59afd05b2ef7af63dd7344842b6308e96d8d26f43b26a0d846adb8e57b71496304d7e1be710c2b15fde489a72891d630d3cf646341a2474ecb9afd163d228dc3b495b5e85795d537af65e2d9bd8d272c2a15257f5c45541a943e31f5c6b8ed184aff2d764b7cd074f244e21f44964342ae15b3ed8d06bf07c861be7571f6fbe302c5654fbbd30d2854dc4d52b1b6a27cf8ae2b899f7f38549ac67a6f3083fe3a3315546bd309bb1b1ca3571357279c9a5cd952b722bb0bcf13ca074575f3665bd81bae5718e8c744a3344c7abd6e57b37ddcbf0d34b1f134e791a56e54430717e8267b8dde89acecbafdf6e70f7890bef5b4cbe75296e48d8432bbaae26f51928dd4a2b0cec715584e91583ea32fa95c5063737825d737fd9d8af8cc6222aa0d8e5f7544522b287da4952b88873d22b3320c562f3fd6e231ed477a49b2cbf5021c66925ff2696d561ff3a44494e762b340e1d23aebaa71c9f516f381c148754d6d1b06e94bbb795519f7c6bdb291564da569d))
(br 186
(pk 8 27 0x1b44e9b871283379090db9874361fe764217896cc3567310397a970745fae44b68594b7f4b7bf00f21b7219873786cc4eef52913b70861c0e3a6f2757ed784a1b17abdb4c59b1d5ae6f21dec15430de3a90d3b6ea319b2c07312f6916b69e2568548a15ca153bbc5d46cb32ec9bd7b0abd765978ae3076f4dc3a50361364ba4b1d37af7854ac7f634f101a4a5f240b89597b75f817693b1d2c554777b59a741ff5ced964e86af69262435ec18fe926f27486bb9671d8b85545e46fa308589d7d99afe61cab325c2f9222d281d492f6bb0ad64212f15b1bd859a43372b612b0979aa0eab55e83315660ec864210d8770c957a7fa0cb5b7b6fa8c6b7217dc54c3ae44c97116d8ff6dad9a0ce77a9a5961f)
(br 109
(pk 9 27 0xe47afb6b86708890c8a1a0598ebcf90f66924ebe8fa1097b0c23358fa2112c170b366b9a240b6bbceb60ceadae5b4187c3dea31b2f630d37a493a6b87cfe9ad7fc7d2ddac5ba5c591b4927486d9b0915f6617d20f5d4bb2e2d8d669892997e208437094b12834ec0ea5c86cbed30fa84adae2f57d8fb3eafd8319d97d69ac16f3ad65b668747e0dad6a5c6e920f82dea2a1f9bc2a8612b371989137f075d12bb5cf22a6f3d53a7524e5886c60ff10ecd70fafd2e49d3f8ff66bc3c8e63cab966ac6e431d4da1d7f378af5e74094a8cd94decb55bce0b87a25f4259730ec89fdc513059e738e12756c1deb669843e0331d33bc90c432507cff0dec92588c4a97059646737ee4b63cd78d9ae0f8423bf71e4b66f5e9fefb9fd9aeb0ec5fd40f043ea0fc1b34b6f38b76b0e8ff3f)
(pk 9 31 0x6105c691d3c8f38c541e762ddfa635e95dd61d623ac5c8365e38a9e4670aa18674ec962b8ce31157ac4a10e593a92bd15b72dc4bea03bd64292b5a24d3f7156e217349e524445475fc1d988e8ab1cf20ebf8f2895765bd4ad3ab6b21b54c7eb3eb18dc2be88e4757ebce0fbd42e1f75efd160b30c253d5ec0df5a743757448b71d2bdb31b926315450dcad497a84bb583a0b5ad256c1dbd28c92cf3d598618b0e1df659ff22d399b96b89514abfb8456bf5596fe791676724cf10c1f158ec3661a6af621df641490ccf27362876c33f914dc448e9e46edac9a108883c86b77a9731ee0fa2c9afacb6a8fe3b0d9e46e21c8abd9989a2b5ad965682f89719cae7f2a1aaebe8de8175ad96eb34917a2fbaf71e506d6e5b5ad12eb41bce5ad3abd458d2f1ef44b18dc8ac76cc857ab73fb6b7aed036d9947946e6ab15563ed34a9d8eadc9eaf27f30b6b147af5bd669b35ec909a433fadf3ac6f535494bb8ec7917559fcbc1afbe20dcb248e395356c1e4338c5d8acd219aa92fbaac757d9fcbf5b4e8349d17a871fd7713a2e66de3f93a5b54ebd8d9a2c8b561d592d98c6f770d41af66babb2d7a6b9e979ce17858afc59a3f))))
(br 119
(br 163
(pk 9 28 0xa55326bde3aa4b1adc451b361b7db52af8568ddebea52a29e74029fa194ec5d8da7e8ac8fe2cd9b36d9cdb6a6be7a5d513d2c59b43853ab7f10e17ca88b117f1b34c6ca7606b7fdf633348ec0515460ba8ef60b876f2234a7541cead92515676cd9fc70d46562de8c19b18b873d10aae65bb533a4a95564979cc1774925dac23e24d1d4fede5facaf63feda94de862dcdb5581c865495a2038ff7ea942cc86154fd1d59beb0d729ef04c1f29615211556ecd07a4af8175f31fe8791e57ce5fd27eaadd11110d29a48652935d2228ce748394ad3988082b796337b0a3bd9a3919fa75f18b0e43a32ac05776299e395fbed9fa48681d463a97ec82e5fcd9776b99cd7d1de2266c1c6759688d9b679094a8a5b7b18babee946a9a12f45642b9b1f865c6d7ca1d563458adb1d5d522b438cd5e94e2330e2b1fa15e742a358881c5fbd9a81920ccc36cd62877957d9d2e4cb9b36da22fdec463bccb64db353a4358d9b3c8a8acd121c2fb50b86cbaab3447223474f)
(br 167
(pk 6 15 0x29e3fccf17b324ba7f6d85ed48a3565084f7180eca3385cfe545781da558fcaf369d8fe12de04988097f8d8a87a50e2a8b0bb1d79ae3f52f4a2fc7e210d229a81cdea3b7)
(pk 9 38 0x53085b319aacd5b47ec68b0a7ae672acae2bdb1546636f159a766df6b38f5b5ce12d94966b44535f61054ddf6b18caff42acdad82ad12d8d1d809afb088db367453026f17056fd79ce46ad2087cd8d16a5b3c83d25848aca1a5f69c1cfb675460bedf1a94a33f998023fe205c7f64b75f30aecec5ba8d05e4804be25da03894242ddae24a57f9b6248f487aecd03977a3bcd697443b0a2d8d94abece91af7e5d35656681c5e8bcd96d46b27d8cddbb439736681d16c655c47e6de29f6de45d2874e6d4c5652b6c25a3ea7bdb446432f86b094a17d0ca8d53aa5386b2876883f7ad18be2eb34f315780402377bce691b27e83b1adb012bcafa7848324a5d2aca8b6ff2f0bc1242579269eda569cec2497fd3fcfe3b2e8a96cd44394e8b7adc2b59cd46c5754deb2c6bddb93f40bf5d25d7b252db6b57447ad11a2af0247606941aa48f4576e5b68a9e67fa80e233fdfd12bd4fe313f9ffb468d3d6fc45f0684a98692a6b8ab19341c66346970973a7aadba2f38b7c468b794c7e1f)))
(br 185
(pk 0 0 0x0)
(br 115
(br 67
(pk 0 0 0x0)
(br 187
(pk 8 27 0x5f32afbde133ac09740fb37d05b8a4b8adb583ed5bde1319939951f7ce5d45581bf348596394a6d7632ea39453809786ffa4b1c16e221ca7fdb0f3ae92cd8e4d22f6db8b2b44d775bfa696d108e187e5dbd032ebb7468b2977ecc4263920cbc5fbd712f45eaccdced8ba3f32e5cca5f6935d948653453af5c4099bd6fa01bf232ae2c6bee7ee013fea78570f5d9527908f4365962f38ff87f2b9d9c30e5c4046edbbf7d01c334e4642fe1b2bba235688ddb6566fa628971a9757595d9b09eca8b0bbee55fdc2344bec2bf45bfafb82d9624ff)
(br 167
(pk 9 30 0x78cec2cd593ee4266d786f0657979b860722c2588421b1719b241eae613107f6961baf69cd50d0fd6ccbc7f12c7f22cd1b86c5126ab0e31bb31c0fd984b0088730eb91109c26a1fad395c2e2b5eb66bf0d79c16cff8e5b612d8eeef18a999a3f1c4bdd0f8ea33131c24a37deca29c7b1f4e55e70c62af748fe22179b912e1ff6d86346421f9aa3860e1bedab01f16458d5eaff1984765787346cff9b86425e1de585cc42feeeafb6d998722167fd25dd75c5322c5cf09ce2119cbc2f3dce8a967df6c034bc9706fd17dd7adb3bae165c6ef67fd25f7b31f77344b8e5184bdf768745b1afcdafe17d7b28cd96540dafc92e3486892f0fd762166b6b8bfcbf1fceaf9f1544609213fc721d8cfd72e4661c99c337f1fcf38c12d88ad61be95c3069f5fec8ff0ed53b1b731ca487efae6ea591f5ff72616baff8dc919b9372873cb4ebb658a8cc081afe6ad3b2cd72b4b85e1a2bccdfcfb3c8bc7e7f858d77d8d01f1f130b3fe17fdcff75552ee27d44b66f77b737da4e5a5)
(br 191
(pk 8 20 0x1e66af8be2f1b8215f0e46e5e6a77567de6cab1b1a8bff6332a4e613c1598e54af57e7c5f5de1baeb885fb6cef44ae2a12aa3e9656693cb23717c760f396bb3fe13cbdb30c54c0b34d7bd6dbecdb5e86c9fa07179f6cffb2ea58e5ba89ca6e43384a2ecd109aaacec6e07592cbf87233ca8dc7544aed06fb1b0dfa21d9fccc79fed125d1cb8e5a505f94fea52f8be4a386862ecab1d128301596cc46370d1743d9e4cec551ac8dd4a6a6ff839e50e1a8769cec2565436d8339d97c2cdb351b8ac9a8dd136915d6772d1)
(pk 8 31 0x1752ee6a66cbff3e3346c1c3a3435db3a37ec6aa1b4a1cb5d7e9cca551b0c1b0dbd1879710d9af7e5099b96957855811552b19aa15af84cd2c0ec4caaf20cc6359fbceb3a0c040f6e90e6a1de748387f6c776621ee36654e61315c4d2ac6f3d3c3feb846d5629c725ac1ed225056795ac552bbcf8a9346ff674aa72ea9ac9cefc2a5f9c8ac2e153734a6b7458d740997fae9ac7bb6669578f405730132a7f651e8695d8ef4ca68f13b02fe53b27eb1c4a344684cd5c472ab1ee22f7988f4d227eff43f632e6cbab333a128cea7a0ced970d5310f6c2aaf0e40d8117c8f2abd771e98bb77ab26ddfa94b985f29bdeb395772b30eccc3b626bb44ba9aaa56db2ebf04f6652e5ee56eb18b2760314e29af44f0d2f0a88670d9444e965389)))))
(br 157
(pk 0 0 0x0)
(br 158
(pk 8 28 0x125db66e4ae5c86a0cd23d03b8a8cdeb58888d96b24a0da98baacc791b97d8f4f07dd50e6c53ec658a57a076b88b3b5755b1a490ef37a798fb65c98a6c84396487ae072523bc36a60c894562799cca8ce26a4b6e54a33acba45f0ce54e96295aab5180e339ad11572dfaa45e3996634363b784a5f19d4fc5219cade729960afdd3caeb39b1598860de6c4a137107ce18ce669d0de409ab3178d227b34253a8bb9b59d98bdd7112ebae377)
(br 187
(pk 8 27 0xdda71d46c6df5b2c7b9d7b3352f939864d713c5f1cb7410afba2ba37b0cd275df8d407899df38ab5f0137afcacca65e7582613ef75db906f157a7468ca5f1c76678f2561dae66391457ea7f36dbcba03c76a35eda86cfe67af8c5b3f6331e4ae92b23b3fad623cb094d71b2a14f5da43355b14eae38f2565eda4763cb36f399e5c9091443371516702ae51876dcaf9e4e936eaf5348a8cdbcf535228ad7b5e8ab0ebd3c790f34f6292cfefbc61b9f784f25f07a4bd58cd74566cde2e950676c73ca15d671dbcefbb235bd84abedb3c9fc17b1c618ee183d7b3c9fcbf8a42f109fd5a6b950cdf603edafdaeb25700ac8ad89f7d724926192e77fd8afdd61a691b0c3948adb34afdf63861b155f28775868cdbc5df5b41f)
(br 163
(br 109
(pk 7 16 0x3ca29c6735f35f60d9caf4d70bc906cc3978914e791ae15922997ecdee2bedc80e30bc92b4e6f59431d661b3706dd6750ea4933449146a51bd2ca5ff1c9d2455ead661bc83784ba278b276dc83c36a335de41ccddfd637dae6497f)
(br 95
(pk 9 26 0x543b5f2b8d2d464a084aabcbcc75ccf2ab35e49889afe2e2fdec57eff8dc0b9280f578b9e46e778c67fdab542a33de84a12af98e5dfb944ed9b67f2eced0607eb0bc047445c4d497905d7fce89298f9b06ba306b7a43b0f5f1978e6f47783cc4c38ab54bd13cc701f0737a6ba40cbc9899c6e18e3b0987578cf29c084bc2e778c310b3c703b49d12baf49cc048ef454921df4b98663ed8bef4856ec452505e29c2b33eb8d99cd7a26e3a8cfe33998562f64a0f3d2835ac46acc46225094cee1ab1b33aabfb05ce4660bad6255f15db7960bc91bd90f25f2115c5ec6c25f379fd64950cb2c222bb0db358def29b5c088707d85762a530b99ef7aac361fa3dc84ba6a8920da4c2071cbd5e7d1247795427fce7c4a37b39a9a48439b07787de6907c3b1b5f14c35bfa1b1162f382ad9b2e42dccc5fdeb06cc71a4dca36f1590c54f25f3b164ecf262172f929d6f5533a39bce99b0778e326143076331de53065b903ba44421d980f5e65b12eca88c39298ab366aab2186d7c2a29d5b2cccab79c8a37638cca2906f70c86c5b25f4f)
(pk 7 19 0x7ac868e47b94ba30da9e2b19b1b36ab2b42e2facb14484cd22987c53d4cb236bf2f0361307085f62afec7554ecb8166db30bcdec32ea639aac623219877a5598ed8366708bff58e8f594ceb1b5ebcfc41b36fd44f)))
(pk 7 20 0x53c3da7151d4f2cd8450ca30380f566abb0914b460e69f645739804d4548cabc719cfe4598630c08bbf62e3c8a8dcad11da6d0128d89f70afdb66f3a2c120104ba42e5587c2ac46c71a5febfcda2153f6c024539166bb0c3e4292e2a8352e893fcbaa55eb685ffdca44b3f18954fff508cfeaf6694dea2a1b6f))))))))))
(br 105
(br 119
(br 152
(pk 8 22 0x9b45ca6885e5b8c911c36757e47e9c1e6f2fd4f45f1248736eca2d230ee07cbdfe0d495a20fe3d9fb6c68d3fd4b237c79febf097d4fe0f5ea2cf2170b31a5f916d550fd1e225d1197f5803e2eacbd885ec7765a3daeca1f2faf1176e5d3122a24341ff135eb4725d3fafd7b79dd6abc560f69c465e744ed27913eab5cd5c4740f9aa9e1b0bbad15a1b7931348518daf94e3b5f9a7f50788d7c2f5584b8a4d2cfe3b0cb439871a4348c1a77596755e5fb587a11faa9eca5f07cba8f9ab5c1ff1a5)
(br 157
(pk 9 27 0x52f58cf8ba4d6cfd29b6dca7ea5cdb66757bc59d55f90c378a48b2a5ee8b69295b61f2dcbf5bb2c3d2ce966947d67bddb66ac52d55158a73fbd68fe94b6fd98ee3d479b7bddb6e8956eb59cf5760db2e6abac440e5ec1a9e5a7a81e7b4a1adb84cb3beed27583cd2763fcee6b82e672b40e6adb22fad4a3b87c8beb4bc1975acbb3a41f5a971c35eecd1d9a4a6bdb8bee3a1f7bdc5bfdc56173f9d37e5f9a57bde97b5665cf59b6d8a5673ad5556ef75a2afa1d86bae168b8ee3ef7b85c772f6f1f59e5cd162b0f7ad0e9972fdbfe215b8ff43bafdcd7d456eb65cd77f5b9087a2f6919f17c7c8ef70c8ce4d44d4b9a47a50ed3b2d4f52a3dd56d9a8ccffd74a6e26bb88e8b724ffb8b6c6735ace4a11ffcb70396e4a130cea62d7d366bf8f85ebddea561ee1f6896ed71dc3f8eef7023577b972436df59a237aac365a37dd8ee5e1feeed237a2df72d6d153ccf659a8fe2e29bcfa8ab2d5fbaa0f29af6691d367d68674cedb0dadc1e7f218ac148d2d5bc33957d3aa6889b0e6679e556c52bd1dc55b3e30ef)
(pk 8 37 0x19c528d3fb2c230cb525039a47ab78b835882eba9775cc45caa7be836d11a23a3edeb6c5ed98ee3e87fc5ad122f16b34770d8b8a8e19e97fe74aee1b6d16868f4d559d17fdc17cb6ccb5dea2ca5e24f53b8fa3bf1251aefa8b55bff4484db6de5adb4d76dfbdee37a8d7b8176fb58df1eda077932c6ab5eb96b174481c543abddb5fcc6dc39c68f36e076d53c770f8d747dbb2c133c9fdb49adbbf1e436567fabc79458ff0cf10d58ce57b579c5acff90c6b4acb151b017ab419087c1b5d4bc1ab9adc1dd2df996f40f06ced5ede5fed85efe2dc2dceaf63768ceaf7171cb5d06bf5eb6fd4bd4591642bdadc2fbf3fb89f49cdb63bd614cd22217350e56e227f51887231a95078dde0fb6a247ade07317ab662f3ffad)))
(br 115
(br 186
(pk 6 23 0x5bf75ebad4183c54ff825e6273bed16eaafc2f0b4d7ad53ccf9cebf5ac375e396d109a4cb855a22d1094b0d5585dd17d44af7)
(br 155
(pk 7 26 0x7e3bd75f90c32395284de71045c56bababf71d9bfe0a75ec16eb4926aee5d07989a472bf0acbbde9efd71f4dd5ad6f7e82693a5d5a2433a08c7688f6173d20f3ce3f35c7656be8b435fdd12eb1e5d62798e14814ddcd7bd9d6720ab46ce5ac2eab5ec5a4344af49416ae2bd78421fc58831f83f3ba52f)
(br 179
(pk 9 30 0xcb9d2ce7c3662f784fd6d1362b1ed8e04ecc1b7debbf18db94c26c7e2feaca8affbf98fb4a7dc7dfaefcd58e5d4641bdd022bd1febb34bd092e61b2eaac1329679fbc09fb29a97ce51abcb9864b4f32bdacf7833e86da7fecce7ca5b2e9233b37ce2b058b432bd66ee88a4d5412d105ad169cfea35ad7b75405b27fef6e3f7f30594cfa62af77516bf3efd6b48ce2541a2c4d26d6bffc2b7f3d215c9e170cea7a2cdd790ae8d567dcf5d50d5f58916b58c85a120ad56127daf1e76c3ee3f4539e4d2830f3aebda72bc894cfa16a68ba95eb404fdef62d61adc304d97079f7ee0fe0ceb6233ef6a7824fbaf75fae75a0929ad77e55858ebbd87e688aaf4320b5d0a3bfd7269a8b46898e7f9e547b331758777b07ad6af0aad6af19fb82db6ae03ca7d7848aed15ac37ba5e026bc0b1f8ea8fda4af2f1a5a95efaa53cf6b0c8fb7e8b07fb7fd)
(pk 8 33 0x2e84fd0ddead1a22627a462d71663a581d7e366dde7633efa6ccf63934b0ce8b1dde56dfbef3bd6e8ad668d283f67ed98b40e7398b2ea65663fd6b37467c6f9cfb8935c24d7b7296fe8acae6975a03fbf7d529a88c36ffd883c5d7bac72eaee0b0fa5aff5cbf059caf62b2b9162ee2c4b068d99fe8812b99d1eb409bd05bb31f97e52b17d2fc7bd8d58b4cf87e0e5f9f4345abdaeddd10ebc671591025d6edf5823b6af8914afaa63eb4ad6094761b2ad115c46d99121219b72f))))
(br 152
(pk 6 34 0xf2eace3b21979e7ea8b42e6f1a2f6514b8b0cac95cd4135ee08894c2fbb65c836e6575b122f7adfb0bd733eedb0f87e10c7f4f0b49423691dc83ea415f83ebea55acd1)
(br 97
(pk 4 14 0x1dd578bdd12fadd96d38ee893456b2b87e69)
(br 143
(pk 8 34 0x119f7d7478f5bd07aecf7104dfd1558e4121d3c83d7b3109a4fa537d8f4d72a11cd0afa9b38b1182be8bedb68244b9af131eb889b562f629ce8fb8f5befc7e51b10bc5671fbaf11337b43b3a8f1f9af468b0b366aec1e537a88cc4d7eb57b68f4d25a6b9bd165d3905667b5cd2f529b1cbf2de83f57e5856bf07cd2ab178aa3de65d1eb4e17654965adc72ff07b6ebe8959)
(pk 9 33 0x8b411d6cb04792de4825a4f588dd506cec7b59c9a5e65a78e48b6f32afc067eedb36fad5cd15fa3e5e15e746b91b7dec921f1bcf4d75d0bd1b69e25ec69b775acfd97a688d7d20ed05e36bd7f85f6b0fddd0bce897bcc7eda2112b29753aacf3662eaf5acc4fa4e7ae3d11e130bfdb2c57bd177ce0d73b8fd5e2f690f997ee653b1f6af7e5fb69165ebdf59aeeb0de2378f31b3298fd6f30d1dc4a82af2ea2eae4d33c2b87d6b57f11a6fc69da3d7d974ca6eb2d3f7415978b5b485f7e2dfba6b44dad6cb052d15eab8d117939bce455ebee3472da5d937b83129e46452f3f8598843554561763ab8aa3da1ccf88cbc1b6885e427f92cd7d77472bf0fd4c1b667ef795c56b07edccb7abe0ce171bac8846c7a4d7ee99794b99feaedab59dd6f1956b717d9fe68afd5c94727dc7e8907d4fa505715e94566ede974de10e6bcc27acb5fec37fcecd11c9bcfa6939d7e0f69cceca5cc1f9dd162f2f94db675c9057119bcbadcd1e435b9fd96f7bd2e613cbe2f07fae49531cac8b4ff44c93b667929d62e15a7a241ff5))))))
(br 99
(br 152
(pk 9 34 0x681eb4675eab0da94d5115d884e706b15b94f027b11ab9d8b0981311548a070f3f99d12ccf8f719b03d6df87f8d077de5e63a0d92fc882f84ffbce5d34b2287e8f767ece909a97f121a9fe2eec21a0a9f7e5fdeceef2b5fd20dedbf59d693ade5ba988b352e6ff6bbed7b2e4d5112999f0daf48beb2d20dac2d5fb4422d655a621b7bdf60769d7baf5bb365d5ea9eb595f7ebe0166d9bcd673fe3c2ebdac86d12ee968d1152975765f312dc1c945ff5ad75b05e11688dcae535ec6b6cb6b5af4ba02eea09dd940b3d38888cff45aec86eb17f6c1e3ad3b966dc49122e1cd28dc89eb4abb598bcddd2da095fd408d91a8f15477351e57da7658dcae253794d94352568b6d05dd2da943e0d3cd62bd73fac81c8f2307db83ecb75a5b8ba9ef331578dcae5b774ff4169)
(br 167
(br 97
(pk 6 19 0xbaf642d70fa423a071c99f2ff87da50e9f70ed79752e65e45a96f53efd6adc0b8261997451f7bdb78f7069feda9d)
(br 115
(pk 7 26 0x3675652c28ef53408859b20c17ded9bab52884475e36605a73fa942ca57f8a582d776d75a7f8645efb9c9641b8d1361bd183cb9118aad3810ac84022b179999a0f4f5286cbfeab1ec0e338ea390af3a7f17829296c9fa584485d6be96e62eb4454f6a94aff29b2efc0963c88ecc6ecdb6a8e1ba53888bebc1a55b6195975a590bbf3560af765)
(pk 9 35 0x1b82bfba7bee6f5dc44be95e41071b1362f30d5c3878ecb06e2c665b9754a460dbdcdc99ef67f4794f4509e219ba3e838ce5d3d226c362b8967a4c333c6fa9df49d52b4e5d31a32dc8a4acd9618d7817d583c8652cc5f4557eb7016cc6c7d2306c059d1533da76581f1d04695619dd126b7dee333fa3ef431df75d7b80e01f5d06b73f88df57bde93a5668f659ee00b662a6f52a08d19914fe8f170cec73fa3f6c5ef7e3713764a7af6db57a94136e4a79790879af416582db33556414b5e23bdfda9e2f6cd046914feb98590bd28acd70223af3d20dd2e2affda727596ce6c73f94f3705a4f298ea8f06cbcfb9b05d7b0d519a96f62b008d2744e8dcab2db6365ec54af7aff6506b31ee678846eb34f7d3fcb9854d7a7af74ea9417ea23e9ecfd962954f2ef3fb4f7e1767edcca588a45e3dccfaf7136194593acb479f416caf5cd9c80986811b81db6feadcad6740daf82339fd4f17bafbd2be3caf4e807bd958cda2adce5eabdc19db35fab763b5ef41edc8dc552b4d2c05057ebb6f65da1505cafad)))
(br 154
(pk 5 17 0x5ec74166ea8ecb26885a21a2d35512db0152bd41f)
(br 166
(pk 4 7 0x7d1783d19b9eea53b3a0207d9)
(br 143
(pk 3 2 0x13a431e1d)
(br 183
(pk 7 33 0xce1d4459d038bdf439d3b34fe114e95ef58e2f078e40e3e91ed8476bccc46dc79682aaee96045a213c95a8a59aae6351709d14d7da1cad155ae3bafd9ad397379b7dac0ba772c37a75e66212c5a5ccac6f65c4a948fcd88f173316eaec7312e68907a969e0182336420267d4a897982cd23bb6c3e368f3aee88b49466cb66ef72d8dd65dd)
(br 169
(pk 5 21 0x956b4ea871b89b53c4eedba23359b715875954a7f775e662cd94c1f)
(br 175
(pk 5 16 0x29a9e571bac8ac361a5a20757674ba61acb28268236bdef6a513b9b1dcb6db)
(br 112
(pk 8 23 0x2ef7b5ac41953929cbdd9f10ebb44349ad23a5eedd3135d4c3445a1bae6a8f8e48a0b7137443e70756cb59dcd505f7bdfb6c12b2e0f334a62d16e3a531acad1313ce0707b2e25355660eb8dedd18ed82fc7556135adc75d1e2122b6d640e6a94cd204acc53229a527953a68f75f97ba78277a8f94b09e04f66451ee0dc108efc55deef7d706bb48b4acfeebdef48437deb741d37591c8b9413145af794d7db2f7d003eb8d1b8a808d89b592dad74a09ac3596ce7b72f7f505e7bdc77590d52e02a5299abdd)
(pk 8 37 0x31c54420bc7a9e26df5965d774b61979c1a01bbf63c863388c3989b34928d4ea3e21dedb97d2e9732f69e3ee9c1afef31157b47dee0de58be6a809ddb4bd012fad8ddb6eeb787d19d8e830cbcd165bab1d35e940fbf72f1d2f6dea52e6bddb65b6d374d71b8203233be904a88cb9bba5e66d3aa5478bd93a227388d8e228d19d176e5cc6eeeb2d4ade5ecd69e2757bb5b65b039dbd3aeeb363341b76daf4eed104afa4ee517b416f274feda5b19b36db3ee3a56036075d7692ef51bee0d519cf1e2bb7658be2e1a2d3b5bcc53a5d1b83475941bbee6db6a53913a022d10ee461ac5e5550b9e6dd3a346f71a23606bb7023e8d47cfe5efa73ef96cd251f574b65ee08dddd26a9413bf59))))))))))
(br 102
(br 69
(pk 6 33 0x963ce53ad3afd1edc58e175fa996c13ae3765229a23b89d0f8bf6b07f055ef30ca2d7ba25965775b6ddd)
(br 93
(pk 5 16 0x34baf5c2e571507f4a895ac14b1ca5fb1b91f95eacb35)
(br 133
(pk 4 8 0x5ed7e6e96cbae2ca1b117ad)
(br 119
(pk 9 30 0x172bd10e4523cbdc7e23c45a73f9a5808448c9425da5e9daf76e08dee772f7213a8bdedc5c2f1dc1f8b99cbdcbdcbdf778fb4bb34a64a3bbce2d17bbce3bdbed0e4f45e87f6e5e212a114cf9287ef3bfa1afb9e4febdf10eed43b0f9d1113f9aaf7083f17c94fe3b3507c24b60458f7d2ea09395e8bfad16f6b5eedb16ba2c274bad2d832d11f47705f1aa672adad117aec8dff97a44238f3c8aa0ad2a22ca2a8b59d39bdcfe3b04acf6e172508bc57bad66b9a3470bad2d8543b1567925674466766de8097fb65b0476e5a170b5a83c67ed6e23fd71a2098903a929e4fea9c5621668cefa1ba776b0c823d16abf07f7a6d85c725b75a5cafc57e7c01675f5e734bed6ebf75a5b4516e2cd76731e96c3f747ff094245a2fbff892d65e04b454cdb1f4723b5deb83c09b5a8c5a890b4751f96b3d35c3f5b178777b9f7b4ff4bea2f495b45acd07d842e0919c6c3ab0a9410f9d2b4ce450d07fb45fd6af)
(pk 7 37 0xab1e3bb37cccd233d7ec692f23caa2db308d8efa47c7cb38cb295c6704867bd9ba0cb4414ad6895799ff49ff169f51f27321975657557bc5e3862fc9638644b9bfef3e372ea6b31ee61aeef345386bb761e8afc5b87faf279aad38e4547a197dcdd1dbeef731f6cbdc3ea535d94347abdfad962b94c126ead6af75bedb6cbc4bdb5)))))
(br 95
(pk 9 37 0x30af68f19c7d2f0da8e688a9e66e5b33e3ba0c8a6ab6cf5cdb2cdd7754a2f69ecb29f9b52f59ea1f35ef7146fa519084ff5a7b1477169aad62277a3a0ef7fcb6170db6d7b184ec2ef32d9598eeb704d9b94e345eacf83d23a5b3457ba2c776297986ead2eaaa9db6fbb20eef70df742f48475e65660999f0db8bbacd8efb3022db96c2e0f311ddeed9a2ca6fb5eb4e742f728f1cbddd13ea19060e5ef1f09567339b7784dea21ad65a5b9dda45e1d98af7b25ef3645d70edaadb776080bef5f58e6a42e2fb798b59d4133eb585cb6b2dd3ce5ef0aee210104d9b7133efea4aa98613cb6ee914774d2f70f8839b595ef5a955c3eeb9982d1d30decdd66d4adb07dd6ff08b7b8d5f4f41702523da2c262073f876dd3aa5d70bfadf60f86cb64d41092f483afd683ee294ec48d9dee7d2b3411dbde3b8ccbecd93b5e0b37b9af6b578e8e45b8ea2d84b4d7eebee451dc7acd94cfef507dd6b48ccd52fa25b6a50b)
(br 155
(pk 9 36 0x711d21af6a507cdd3555c2d6ae42688afd46742f696d04336d3aeb26abac6c0e85b1c7b868ee4977b55eb8eda5657e173e9aaf38d1f50ddbae26bf74364507d12c25b75974fe331e93b6e0ea209dd27a26372bb2d9dbd8163a7dc9d2102d747dbf1eb483d2d5384b35443eae27f66c0ca741f39d04bae21da5374a5d1516035a233b14460f59cd5186555c8fb20885c464a3359db56b6683cfe0995cd56946aacd9aa3bac9fcc354e2a8fafd3a2b11e4e89db5ebb899edcbcc76b38dcfe57156935e4f2942c82a5354fe2abf0fe229a50b93b9b5d1eb4b13066b554e8ee95ef39d16bf0db1c54ae6915974fe83f737467f07d60177b167d76aa3952ea9c452137bd25ce75fa2cfa3ddf71d9fdc5e63a106f6b3889a5ba21b79bd4fe5715596952b361ffb6cc4e99f0cb2c6e5741228423a6aa94357b6cd165e00b1c8eac8683e3d5dc56d28fb4505163bb8865964566d347e08695d62f5b8aa3c2aaf7a5f)
(br 157
(pk 9 38 0x3ce3cd4fbbad4974d6b588b48aceb525e3dc45b7acb85d1f0104c2cc46bf759f6bd1ddb9afc8aeb00b88edb89d6a9ea07639146ed3875f4f579d90c85b9b93bd6b8e6c67cfad41fd73ad0b06e2bd6864fa4202af3a0fad077697bc766aa1766debe7aecb590ca3ea7826fb19e08bf419aa678ce3d754097f02d383b962b53c2e3300c7af7acfa0f9a8d6cc23da4692a172ac744e91eb82d96b27a8c815ab697ab513b9b6ccbc04a215ddea0947c669db71ac108d1ebf34feaa37d055f40f8a564b3e6799b96e1f0cb660bd74580ea553a5babff5dc76e8db83afa4d07d16d9865e6bd1ba0fd83588b4eb586446d5374fb8d66d964568813b6faf565cc7afe8cd6446f32968b71375968245db0cf9477a2d8292e16638623109aab2e8aadf68b6cd7e0205bac26db3755c03a8270c2e02ab1a38a434bd5b84da4420d2f0bc3e119ddb3d71af0516213708fac32db376f63fa8f7dcf20766ce9fb715eaada7150d3d5a8e5b68b04a5375b720966b363b7f75c7a5bbf22aca08bc1f6cde657a5)
(br 93
(pk 8 34 0x5784306eb4e71c9f65a04a9600d7b3eb730fbcacd120b8607342f227a2b76d21b349cdfe3a308ffab53cfb6cebc02ae2b46402fe3b9d19c179b8a9abfad39fc9cc07a5718b0a5c2e88e417d78115c4b19c8f8b1d6d35ee8cdfd9d562c12570cbdf7beb2f9a2457dc69dd0aad6b70780b6e1076bc5761a95d122beeeb820df683da711313bbc4656885b3af39d6eeb4ff3eca95f7b19f5a24c37dc8aee96ca6b5a94d117df812770687db641f5)
(pk 9 39 0x6bb6b5adc52ed848761a2d179feb715af96edad1007aec94a70c091c306f59e55668c7a747d3fd058af5e62a37774170be3387b7f316e5e62fa7474ba457ab48fb8e3bbacf51753d4cb67a9a31edad5dd2d79b05efd7a29a946633bfa3ddb3ccdd64daff04604ac1f074d391e66749e56b6745eeebcd7a177fedb250ce9e53facfba503b6a9d528ee197998bbacdaf57b7f8dcb682122f7adddeb75c33877091b1174a274fad4a68f2fbcc546f123442097bebce2d1bb34d540cf9d04bced58e215d81c86a7a3d1f1cbcf085cb6bf7759b5e808ee4515bad534d06ebc3d94c5e43615ac531aab3a58a31fce8c3759f881c1e03d78d4d1b2620cefb28757b562afa59e7899f7759aee15ffd7e4e663f4468de86ac9d25ee3cbd2b1723386cd6b156546ab57989c8737d0fad56b30df62a2e713456c2af3884345e530263add97590785cc45aff57))))))))))))))),
(br 165
(br 115
(br 152
(br 162
(br 163
(pk 7 21 0x1b9b2e15708edab6c838c2d52d04c37169a3e270d81f9c83ef0ed04677e636781e638396018ec66ca5686b7bc4a0196aef7e8bf7601cd8ae2b96ad872cb5d035b36458c4adc32a58b4e5fc165842b71201177df8d)
(br 118
(pk 8 24 0x2487bf8ec177cd41570810ab042ac48c2a90fb39841f766fc989a07eff443609bffd338cc31e7bdd6340b646fdf8df1aeecccc2b6ca617fea90399f478cd125b67ef0c5b1b75b2e0aa1e1903c9b82699398cbabf26bcd84b62dc4a0dd8b764b3261a8ad72230161478cd64b6932d8b0c3e13ac3c4e2b37fd65b9a0aecb6cac4930ada8d40dd6e1d1e1b312383645b7cb3850dbf816248b2d1fd721ad0f2b310ea3fe12c798f498570ef014f58d1e0779b2d9af)
(br 73
(pk 8 21 0x29af70d16343657b134e2d273ad1776312237c9d6745bbbc27a937cdf0f5dabd7215cdf6a0f1a6fb1f30c4088e5ceb1d6dc323986db54efdfa0d5d9ab7cc7184eb600a88053444b9593bbcad1981f8db31296c281f9b0280e03e117a4d77be22332dc486a1e0269d8b731782ddb6370e678ed2416cfcd7ac1b763523844af9b22c664d632e4eef590a3500ace159711c4e5cb375e28936a46e6b66e1e11358cb7762f62900913cf289e274389ac1cbf4bf7ac3c63eb5fdd9946d9703cb51213fbf62458aaa209627b225189862a8b45683d56156cbfef)
(br 64
(pk 7 24 0x178571627412fcaaa92a409a88c275b00e278923976bf014105eb19fa6ead0e2ac9b2e256120af8b47f674dfdb2228c9ed7aca23d55bde4749a4b2eb2ec60d7bc1b8cb41a4a8b3debf45ec5111394b0abbf04227bcaabe0d6ebbb548c61562caed5b6bb5f909166de9c551b88412ec252c9a5d28a3edf0a6fbac0aa245b50d548122d056c6a939b0f)
(pk 9 36 0x1a3bbfad8ad398abe373de7750f7e2b4fdd5778ac7ff33ae4807b7be1e0d8b1cf97fbf8c630659e210fcb84793c4a49eeb06c5b517d8c6cc5bb00c314357793efb2ec693caf6a31b58b00efc5fbb75c13ac1bff8a4e9747a921e37cfebbd34a2b2335c8b950e018fd5da4f085a8d72e35d0edcc8a7c644d3b137f36169a7df0203988d504c43cba22b6029cf78d1ef0a72128b36519ffcca5c591fdb06813dfbe00bfe9c21cdc283b0319b70c0516c217b7db9acc12dc4904377db983a4d7e93f59557f442d98bd52e1c1b85a1d9709cb5e70a5e5d88df10b2e6a1ad7fde2520808d9be93bb1cf80b2912ee4f66dd60a0534f062cdb34cbfe0710825d463d7985b9cd52025de7bc28bbc6afd30f122fac02c328d8acf7f2ad47323ff1a8adad035700e4b289743c0a23ad8ba660781e145aaf110881a0ef2db7f184e1544ee1c31dc3c2bbdf0d80644df0a31f784494b71313)))))
(br 166
(br 174
(pk 8 30 0x6746e5110b7d053587e84b30e5f79c8b5f6301a0b08dc34babf6d9cfa1dfd6f89a5f2a80f955525c86b0e2b4bc258fe0e15a8878870be565c81f9cc42511b86b095553221c66792351c237482b2ad3c2b6ee07e9f64b27f894783b5b799872b54739cbec61b17ea41f22c1cba9d1cb6f8c303ee7d98777e6282c7a5b28b1c7cc65a34e2cbc5b07e245b5f8d08d9f01d8a3759478bde6df0300e47b64581c6f06ce07c5fd0ea783ca2a3b1)
(pk 9 30 0x2ea4e3bdcf139171e0b30db67f7998a4d8cb6a62659783c132c06f3a9e52c16f36289b1fa44d9729c12ca58d9048962a3bc8d4871b9cf47837646b188100e2e7182de65cc25a8e01f3c4fd8c10d89d7728808799621592303e6a037f49f9668e0701118bf09262a9b99a87d7c59bb95d1f9b112d5c5e766c722363699062d6c3b055838efc2334c7abe2f81d8b2c070f03cec9f96d470d8bd7e0373800ed57de1ddc1e2abcf8e73b410f9acc0716683bc9fa8e1b798d4082a87d880c722f5f96c687f0aec85f2dcf06b3cb20b8f0098af8bec22347a3e270d3123fb997317a08f70c9ceb20632e4db6618b27e09bb25b6220c3efe10c1012f8a5ca8cb984b0f14b41154e711aee61ce916b6be5193f4cc0f2fcc9164cfdd04738da9688f8d0ae03ca8f38a3fcc2e3306bf939951333d7e738bd246e8f548ae1ec3047278923fb693d8c47b891eee36c9c277fa79841e44c68ecb65754a0b6c1ba7b50c388c68106653d5d7e94f931a1713b6c3e44c1e177f50552a7aee020faf81f2ef0153d1319a3f3620c5633b251bc9726791de2e03d1c79749664c92038fcbdf))
(br 174
(br 169
(pk 7 24 0x459e4bbcb967e67ca58854731efc068f7f5358bc0412eeca962223d825adb088b192ff080cd548bf78e4b65fb10874e2b2962de534e4a23a1c5498e9c1f5d80f84c3894439a87ea5389ac7b396370d87312db08c63c2223e322aaed9fe3e8724d198e566a311871b12cd0ef34f)
(br 175
(pk 8 21 0x2f8aa411ac6d9c58f7111b87b90878e1916f31922d4b22d9f010f7b6166621daec3708940f0bffe62fecc46ce9e42cfde11dd9897517cf70101f6c44dc30d1286d9faf304b8ecb9e1bb8f3e106c95a71a878e71a1362ceaede33081cb076c436070b32b43576a92a6ceebdf05508e2f1a3e0b03cdc22fdfb9f9b28085f6963991f0646f25ff8eaeae7308f6d67129e6820dddc2205be623dd90651f0597439808ead319d18be6263e1158ec171f4f)
(br 193
(pk 9 23 0xb38fe1f85d6f78f76a386cd92587cc2e2507a497cbae2b38f71166cf77e2efca6f81c07212f9a889bf8451f34b3db1e6d326b088bfb2b452331fdbec2d5567e11d9c4a6e459672a77cf764798f0a21ec4622cc687144b7b862ea68f3d117c3e2c3b03d7384f328ac8cc35be51498a9747ea4236137cab4719cc5ec2cff70d6725bb128b5a6eaa8d5662f34b30d36ccc9a5d548dd9b0f5fd26feee7bd7ee1cb9612cf7622f3b3e37dfc7fbf47c1cd1f5db1e3dd6252e80e5fb0e1791acbceeaab3bfa70ecf833d6d0e1192bccbbce1e676c26d4bfaeb6a34e5f943416adb4e193cf85b60728a4357e1187c5e59b63579f0967289abe74872ab33d8a8fbff9226b6cbbd1fce91fa31586e15e3bc98f965d8aa45afb7c76fb96d5279f0c78eaa686b65d523e3f278ac8b549ab0bc8887a6ecf89a1aca119b879b666cf72ca3c4577aa46ed0e937f4f)
(pk 8 34 0x1763dccfb8775953771539dd9bcefe97f2cdaaadb178698c8843dd544c0c36d401fbf18be7b8caaddd1c3b2f1ad4b6c03bf47acc59763b01bfa1ff2f9778f54b8759a788b1b9d8b312cc0fc6b2fea90fd0b353cbe8fb3861efccbef67e07d1de73a5651e7397d52462f9c32960238bbb6cc162179c377e966b2febacd434b4e1d52b3ef8fe0e187032894b26beb37fced9a3efe8bcaa5f855759ce6aa955b14565111a261ec4440397cf6221b06f14345e14b7bd7c0eeffbce216549e83bc2b61977660b29f1f2694470dbe630461861dbe2351c3d67312ee9e411cdc38ad0704b8038d0fbf6da5985683d2cde7bf2d33e412afbca5f981b3fc153ce779dc398ea4a58b40f62222eeff7dcf8555de1309281ac2a91559d0b312c581cba8f75fac82cdef47dbe465d315b))))
(br 186
(br 177
(pk 7 24 0x259e51eb24e13a695a13df85c1e019edc5675dcb6fe8c7297b6168b6a9c77f47a4f493508ffd6373855c22686b038f65b2b57e8349635dd677f4f71ef2681cb31aaed9d03b0b8b730f8bba4ea5842ec4c718a6a8e514b35d89c08d50663048f00e26a7a6b610107d7633354903e1f9b)
(pk 9 32 0x106a9655d83c352414e74b77fd97821911d16d3f308d520402bba2dfc76cd926a5aec3c66b2232b40e8370e251ef83a91ee1ad9b315dc6222fa29676738e7c2238c47f6dc4c0a2da8ced489d84e439c0a0ace7d4586dfa07a4a2d6c1efde1ada63b1ca2d9b1ee7d07aee0273df8331e0779d70e1ee9ab2061ee1eed5975dcfbf735549ee8b6cc4b6bf03eec72d30d673e31efd986eb9e2c63bb3523dd54a70db4e2aacead318b934170f2a42cd9fa61c42b383c4b9305e64b3bde4a112b56707366db30cc6b9934e9625bf4d3271778bcd80e753ef127efc6cdaed97138940e5d6df98d54b31c072a8136c31d5ba6e703e131a2c168f596db0a9e7d13c11a9b994b6cc344afa15adc34159d29f7349fbcf7e9c4e69c65887cbf18ec2b2237f4077fa6ca0b6d9b3628f83598ba59e7de6fe9e7160a70177531eee39f79a73dc10fbf7303da6f7a966145ad9f73fa03fa724c7c69668fa0cd31a6d8581fdceee5b01829dce22c34e53401f978b3d927048b44d4f018977311c8b53c2cdef413779f40f810d8998b413e8aa9f8e4038473917f71a4586ad86dde6ef7d4183e9367434b6c493617bcc561bb86c8b1a6202dc306c11886be8fed92329e8be1ccbdde3b52d))
(br 114
(pk 6 21 0x29ff07c4db1dd6a2911d34053586b2c25b0bde0895a4ec3be2b46cb633f2765c9247128458b0a3bcb6cda3c34a3fbd260201cbbf08ece828b)
(br 179
(pk 5 18 0x308bd461b630b98379954259be0e1ab39d71661cb2fda799ffbc67d6c2ac49d77e61628f)
(br 194
(pk 9 33 0x4e4767c0777be51548cd2cca9f36e601fbd96fe9becbcd8471a93c0d6bf4cf1d99fbb0d2fc3d52cfd4709c6fac23a1cebcb84e1f03beb3f86dac599fd9cfa39da1c7f8333c36f37bcc775df9cf4c85235cb04f8b06c966390e75abb377703c7387c5e5f83c9d527d2a8fa11837bd670887b7d1621cebdb1ce1f658100d2351e2c2276b3dd86dbea9079f57e2ae31d2a3632509def59dbecb07bac576f91d06c4df2fd7f3ead866cfe3c0d6fa0df7f270ed5dcf030cde79b5dc3cd4b52233fef3df16b3806258d72cbd2c4e1f39e275b2a4b6b389c4ac624270bdbe777a6b2e66f8195c7bbfa512d8799e8f59d96896e65686e117e5ffbc2a93807e7c343f57a595a5dc8c7921c7f4d3de258c68e0fefb2e23895167bdbe1c86bcb1b0064f8479d0e610d88c2e3d8872b6ce23c8c89ff096d0e8965afcbba3ca3e5b4d67628d77626807bed0eb39a7890d84ac62607c3f87)
(pk 8 24 0x3ac119cf8bbe3fd3c4d1b6870bf19f4eb06f1a4e2c79939f404c3a4d47179082381deb3afd47655527466292b09d61f2fc379b118ec4ef3b9cc261c7f23efaa5062537cfa4210810ed25f438d41fc6f3061c4de3efb8b6d29c61d3f2ef68706bc6617d13f636f9cf26d8546fe550bc42738d6a7efe9d78ce7b7fc398954754b4f9d0ba9d8b4e7d844a73afd52cb85a13787ccc2eb35eeac6617d033cc03dfcd9107b3b7f58d16a949510b9118db2aaa39d7a1c1485c7acd2610b0e2561cb31bde699a9b3df08e058fade6bf611a5fa3189f8d7f4a70d62531e875196807675484a15c8ce71a1f32e4583f8c4ec2256962f1fc08364fd32d385d8751ca3c382d73c4711a9e25220af1447762ab13dedf5b))))))))
(br 122
(br 162
(br 111
(pk 8 29 0x1be7b922b0f6e9f34a439c53babd255e7317944fbc9655ffeaf1fec95ccf7103df9aef5d93f1fc1c79af3cfff2895f18053444f3e06bf36b56476d390e190bbf7d86631380e1e619bff1f013f9a3f8d77acaada6921962a4b0b3cc168f9b8bbdf40adff856fe37ab67a58348e1ececcf0f114f56fa65dd55555eef208577d52df2eb6d3de364b17df27bf7c449ac37622d7c9a223d28759227b5be046b71b50f62f8f682da4e3e9189007dff38f)
(pk 9 26 0x3b23efb09978201c3c89178c45e9fbc5b5780be84fc8b6dd80e2b413d869f3635947c16925c96546bb6131df88b1524ac2e43def0144aedb51f0af196c55b9b5248096d768934856afc62afa490582fafc67bc55a86ad6be9fd89ab924f3699a4ae9d888b6a5b67fc9ccfa271ae15f8c77d8d65d12d0a9bf7e31b26a8f82c62474924d5a69929a6766d7f24b4d8c16026ab67bde7079aa4b2f074d0564f7ada77944d26dbb4964d1ca3e0b2ff1847927a578c76f442a92d335277df9bf5e3f878b67acb9a4fa0e33cb439bae99a8b5c5262c0f2ed6f08635ec21b3fb04118d65aae57fc8d388e89cb7c190b49fe64ea4c78bb9ff8787b1a13d4635b2565a8f31e68a58a24bff6a542a4e71749779770b3e9b85a5f88e8b070b41eeaed313e4f42d351b34c5b973497f040b04eb97f22351d4d6c908c76e20b348bd8d97139f2c716237644cbbd3296da2d1381eb))
(br 166
(pk 9 25 0x1b3cc0f6795544d9e667950b33cc640b2f16dc409be2e0db102d5cdf8f7c8d0342cec7f8f97e8f8b4b62ef39f6209f67d10ecf70ac58fba2d9ee22a7fbb845e7456d6905734f11636266ffc877138c15f3059b91f0cc91897f8df5e72207c3d8a4557c99e8b03b1965268fbcefacceef3efa60b269d850e44a95a0b83e5a07c682a91d6c112b1263458b6c6083b1a6273937547c12fb49339c4d85db504441a1ebe0d6c6c52fb8befe0f7f4c2450512f9899258a087141f0f5905b1a8c0f07daaae71cf1f44ef85b22fba08e7c2168d0e76877f2448f7dfa7b50558854fe34be151b19e6a5f3f987d0e6f9fd5a353b0342cd5d50dc54f4a3c5a794f2698ae2552cd24be62bfa3c0b9acdf277389a1afa751877d525f4589cc40f1b37d061a0b31458bcb4df8247cec6bf2da8903cdc0795a243995c5b8c159e71a3e61b1432d699d2ad1f92ea8d5e78ae26f97db4cf3a4ac16117f1bec369b89d8df6a0b4596924f26e18bcf3ab38e9e3c81f56618651f2b887352fb68dc1d1e29657035abb5aeea5f33c76bf5fa3faef698737d03)
(br 207
(pk 6 22 0x6a14bc20d604550789c097728ed5ce9660b177ef96d7ec60e1dee68201f590630e1f9700f9ca7b13180c2d6a4a01facc4d4a9107341890d)
(br 206
(pk 5 15 0x39c3b590f6a7d2213d1c0f9699e966115f0b32fc684dfbd3bc22c4ad)
(br 212
(pk 7 19 0x19cf9888e51c7a0e5666fa0cb6828b2d1897dfd1ed1e7ff309efc4196c7cc73737c6cf7c9b2a46c1b8239c3ed473cb3188ed1f351ba3c54bf29cdf08d88b82e33c1cdf6a03b5a3fd3d262b07cbe550dc9f87e88c26eb56232aa4eef686b0d)
(br 195
(pk 7 23 0x9fafc6d561dbfaec546e35c519e3b2fcaa7b1a812fc2c7f9228703d30ee3e07d26d5547d760f3ff986f041b173025a1b9cfa3e6241de5c8d855a83d05e69de0e5fad827813daddcc6bbc16031ca3e4d1dde0751d2649a0c9c6e03c7cb7e62689c053f2fcec6a071dbf84e5bbe1ecb3dac2f9)
(pk 9 27 0x6773f54b9dbebb1682ec4bbb3f54aefac6e3f919d713273553c2fe870d813087d9ccdf75c117dbf4779cc60bf91681d04bec239f7cd327c707b8d34df898c7c7c41ae3e5700beb0fb2e6e3937c0c1b018115d1f54f982ae133fb22127efe97c060deee7602899d682dfa7b50ec4e02f313fc6df621e6f8c57e245c9260e625b2a69989abe83b228f3174c0692637f19fe6410f847636a632d2ecc38aaceaf876513734cc7570ce7c6cb68269b124cb4830711b2966353103aec36a3947f979c6a6e4d2d925cec1572ab5254a7e54df847270e647c76024d2dafc4e44f79fc44b9aec36f380afd065a319667bd265f53d246e3b04b9a9efdcd7e025fcb304e77e73df1254b111c0f7c831a9688ee8a2c2d0b490b4d6ee1ce5a1f13f94e27e052797e7607c8d471a93f377c867b53f8ef7cdf16b0c8305a885a3d745971daec4e5deea80c79c6e208e1f24bb515fe985a7cddcb303d26a91fe9ebf23d7b41b8d837da620e4fd9d0b9ad11836d41b02c23126a0b0bce61c44634ffe9ef169ed165fe5c6d2753e0d263dda706c3e6f8d613b188fd66da3cef)))))))
(br 117
(br 162
(br 174
(pk 7 20 0x6d19894255159cad5d8b206fd8cb67e961a2b5efbb1abfc6c236071e70fb388c07192ce65afccebca58f70bfe340b3f06f141bed2ac2b1b628dc0e1ecb01b21503ace4a7c6f3e5515a1912b68aaec071b0d1dbee618b78544c2d381c58dbc6e2690b5278165296296d406fa6154aced9a8ce7c76f386945b594b65c95abbdf)
(br 177
(pk 8 18 0x32c0aad7a4c6bad52da03df8ec0338703aa5760350e6ff9d20425bce73ed584dff5d88e3b5fbaf140d898bea1e539563ad39b0e3b54e9c2ced4e7c8ea924eed5e287bf1a9dae42a93bc0cbbcb03face1e53b4e4e3fbac1ed395d9b31a3315dd6480c0beea725967850e17770589eb2fb867dde4b08d24d5bca8d773a5675fb0a49b87752703db24807b6042871c95db6fb81a27e6177bfb68ecbe0f30c0789c4e7c93f7e313591c356709edb01bde15a919f842ae36a490adfdaaa034ef2efcb03db4dff75aef367b09cf78d5b)
(pk 9 28 0x1db18f613c16ca0365cd43cd529cf2dcd3bdc3ace935f9848bdc315af8fac43594f9c3ea2d7d9e09f8c333cd3f2709d29ddff4efeb2d0f316cf9b6a26d9ab734584f26ebb20f6078b36a931b2aa1281d260a73a3dd4d5772d3e8056cbbe11d8073f403f273ef78d0b4c6fa3dfe729d5216813530e73e8b03be4b6f0c6c0d2fa4c36621ee4ebf3e96d84bbf5969877165d9b6916cfa36df585a99bb39972fb4ef3a538f61e2e4b6a2c616d85aaef647d0fac40b1f11840dd8c7c40791f377e2cfcf58f3e25b1d40b0327222d9971aab16afdc4920d6a0d7f1aee65719f8c6bc41a12edbbb8d40c2b0340dfc9cdb493c36ac40213dff5804251a3b1aad8fe5ba906b4847097138fe5cf58a2d2cc40d7f031a55c3c67924684fd6cd86ed44ff14cc6b42aae1d1de9ac43bc37f445aaa3b31aef6291670ea1d25e6cc62d8d6a16ef373365b350d70ec53d9d611c6bf80caed)))
(br 167
(br 178
(pk 8 20 0x1e04b492fbe4d67667c92a2966c611ccc27804021f7e16e5c1aaa7edf07c3c2cc68467fcd0472b87b10473d829d970308e1b762c8781e468999f27e96716459cf8098efcbfdf24fe4471d87df7dfc0cbb510ae7b370b43447019e8c3013306e5272fd0f7bef92966fcb30aefc2b230ac69e4c6ba28775985a141591c889fe28c5511b3284f330883eae54238cc238ccea1150e2efdb06e69b60619f54eaab81f012d650aae1c9f866762d08e2555136b4f)
(pk 9 27 0x19a0dafccb4fd95570e56694944aecfcd2a30d1642d8e5a07fe47cb6ec856b25686d967a4a3618a98ab22ecdbf8ec3983e6e4d2d8a0305a498707d94572aa492ce339f79c1f296db0105b280d9be1f34bf3d202513111e4f07f2b51e686eec5f93f1ecba7915aac5e2ae251bbaec358d27e87334d0e35a972c91ca598e061cf9761ccd3130ef3b2ea963bf1cec652cc64f389beb750fb4e54affe488789f93df9ce83310f7dccbfbf41c9ef3599f0185b1619b9f11ca59c3811aa987458087c312399f548683e0784ea9572230e33cd0ae466bdf31b364f1e4e1efccf80d3588e8b348b31747feae581f2a39c5e3603d3fbb05563f0e70e47311545ab41c70e23a1c0f8e72d5d847023f86efaa5f22276552a3cef2ecf9cd171fc9acec1f2265cdf23ae41e9fc340ecb973f7168bf18344fd29f939f29673c5878764ef02df387650faef2c15c3f14cd2b49652ad40f39d7656873d3c3e2ea54bba8806599b30b4a912f8c3dd7ec4354b3db2ea0fa9645818cedfa8ea91d94b6365aed35bce73b6656ef9d53aa51959195a1b2fdfc0270ccb0345c185))
(br 192
(br 190
(pk 8 23 0xa36a490ac527ece6df138630acdaec4ae1e8c6b2cce606db03f51df9a635b06b3d7637234b4a7fd3f3360bb42d949a827f86017c87c6a446d1a5c87e83fbefe051e95cbaa5d33c439a1d3f74e315fc4a1cca5c3974a85f0a5b1117f36a207ef0e17c6ea61958a91defe96bb1f53f6f9a1ca244d0e39843ee4e1cdc3d9de6f829476e381f28f35b4d6b72b3ab925ced2716f924bdf9f3c3a77944cd97ee7f34cd3d0f58ee70ed3f65cae1ed09476471133615e3939965a13ef8e7c7f0a16859132b2b80a4b3f08755a2645f4735941fad4c7f22384e0b5e340a1a5791df6c83414e70106f0ebf49b39b1d765b2f)
(br 212
(pk 8 22 0xf797cbfc3770281ca805f44ea780edf5c815a46870adf015b01d5ec4f3611688edf07c5ea789cfa07bb2ec874778c70a075d17c8c079de63d1c3365cd5262380d25f2f78b4c462cfbcedf0eea43b5c80e2798e4fb4afcd07a5fc75791895b1d9a57dc95e53c4fb45bcd11d060fb438da4eaf2fb0aa5a1f3639cc7ce6cd8b17c6f671a825e683ef78958e34cde1c0ea6f77754fe2b55b1c2d9)
(br 223
(pk 8 26 0x27da44ecb875d808c3e87314966abf4da12e2f1fc721467a5852bb4e371d4359fd8ae1d645f8e57d1cb60cc67d935a01edf3053817198600f9f6a010f8d6526d13efd3c3fabc8ef93b25d5d84b2ed871d72cb26fe5b2a26349b95da7633f89dc3d18dfcb0ebb5e4a96d16a8e5b17fbc1ac4ecb6e61ccafa397261def315db872d8a9183476bb138b41f2fc2877165b06b1683fef3fee4b22db7307c1516cfd4765d787e8a97ec3d9c111bb4e2a14946de3657d)
(br 234
(pk 8 30 0x28ac62af2ddf9722fd3c63b19de57d9096eccbe1c13e3a4f3415e39777f1ff43b12e2309cdf6859d97772b6a369590e0ef349334bda5b70eae09cac2ddb2baecb62bc58be26052ff6b355eeb31fcc55712b87625d2931e49517c62d9af498dc37dad38a906ae5ce732fcea855d88e037d3364fdac587344cb92db7db6622d0199e11b69872b1f4066e66b6ee46da7cef1bf5f671a4b60fee666caf1a622d33d3bdb6ce661c06c71ac0f928aedb470b6c59b01f548ef639676af95ea37572cc4bddb4e01625f8701fc76fb43a539b9dab39f42beaaac0ed39b4a8dc2f9f)
(pk 8 22 0x6740ba1c9319e3d7978683da1ac987cb29fb4eb382d916b3a932e4e7179649cb33bc9f8d607c2c16d78f45e7d34aa5266216ad91916274ef0d6d3bc3419f45eb3aa4465b61cceb1451a3459874987215a75f02805fdb4bef0c0d6f21f1cfe38ff3bf726d16dd81f61e1c61d64be4a6da3b34cd51c273e83b7c0761c7f8b2d80f76418bf25ed38759d767f69d965b19efa5f39cc78bc6570d29ce7ca59f4da5df7506ddf19675b01cfabe5def9161a045f3d01b08bc2855062fed5d9bf4770e22c21ace728e4e62055c977b396d4461c23ed343bde0e2722fe5845ab3895c395e73f265c80215b56749ef839be8df0a271acaf620eefa5ace44220a02b3a4a2c7623b08be8e41add9bf)))))
(br 197
(br 112
(pk 6 19 0x98f7703e458a4ba986cda9f9a790e70fe1ccd6233eb6cace6d411c73731ca8c58c6a34a2154fc6b29c4768cad40cdaa30d2bcbc23813170ecd2def9c584065b7d)
(br 180
(pk 6 15 0x2eee2fe9adf25b15633154829f206186566fd3fe2a3ab340607e16736a3d237a787ab2ca67c3ebf)
(br 212
(pk 8 25 0x562f832df0a7b0af68575e351aee59b037f021c2958293153f1816ef50eea80cbe7b052c60e15e50f6f7b1b2e02626ae1c4e3fbe91df9a75729d20a52621c5dfb45c0a15977e20781ece856d03bf9ec72ca17c707b7f3105b280f4e330fbddf1b0808142cf4b35f2176515bbaae967119955da9493f49989955154464fc3daaa6d2502ebc0b071293d99ed699fbc8fff73362b5d0f66e477e52a36a88aacfccfa5989b51c1f7ca524fd5edf2fb721eda8ccea22f688e0f9f7696102ad816bc0272f92ef8c33df36f9cb3abc6cd6a945bfa2f27e690d4a70597c05f2392d84af7e684a07da07d9f9bb7c3c0387c04b670e1e053b7439be3fb7f364e34b115e6e39a7b2d9)
(pk 8 32 0x177f5969cf266f0e5d5d895b903ac8d3105477b2dc38f67132dff1cab92c7fc526fb5a3fe28737dc717f1a5b52daae8c5fd93369c0a02aea3333d295588dd13483e3d7ddfd7ec7c20e71c2934e2e3fbc9975d2ac87186239ff2802b5696fe0f8731cb35f7652d8cd7e5dcd8d2d4617d5372af6d2ef5dc7b2e9d43fa7edc82d56bb05716d0b369c0c2ef0ecfc5549ace50e5b07c14faaf1ec2581c1eca6e6d2a29e3db2e7dc6518d4be0fd902ee4721a4fdbebb1af10f31b73b4e2e938e28cd38aef5f6e5467488ee89a8bff77f31927b95dbc929754dd3a4438738c5cc679270d5f2fea59f2369ed296e5a818145c330db564d4cc6f91dd130d5692de7ca233ec8fe661601e52e86d3d850b952b))))
(br 151
(pk 7 21 0x50ed42bea9fc3fd78186b79caf3691968578e01bd2cb03769d4dbf2c2937cb086d91d59d138e4062aa384b00c376b1d3f2bdef35551d35b0b2c550153c739381d7cbf3aa031cafc4e2bb55c7f626c41ec1c739880ed43c07c20781d359d2da27af01e4d640f03ece5cef00c36ecc20715988aef201df91)
(br 217
(pk 8 26 0x24c0e0787bcf96096063ab3a5759c5ffe95a4e603acf079a1384b80f76012e0e4e3af0e30df2039662f9e79dee73356c6aa010749a0cb951c5abb70ece65b6a668ad64bebbdc8e887b289db951c067f3d2f92b4751599f67526078103eece72d8d1aabfae1c34f95fb6ccfa4ce9016e58ecb17336ec74d3fe1552e5a751cb65f621a783e1c5656bcecd86a4cb6f901b72b3d493bdf21f2c99ab3b0e5cb6692ef39ce5ccfe15dd976ad1a58781e03fd0bc0439a8eb38b4e7289730700e06a4835f1881c3e28cb32d850be2ccfe1396aa5f233eb6070685cb96249baa033f82ce9e12f3999b0d2edce62074fc6960dea9880cbbfce5d9893f01039a580cfe54696234181c359ccbe7b04e561e011cebe79e0cc75b16b88b6d40e0a62ad3e53bcbe1f13bd07aaa31feabed)
(pk 9 28 0x1dd45ffdc6b373e34fbbd25fe59c58d776595aa91682d9466db612ff5473ef92e183597e70aca5eed52a319b0cfbb6aa45e9de658387d2f08897f3f46deeb9b1874ef66b294bdd9965ac21ed5a52f9b51b3f4667b839fc3e66eb282c2bdb0b366d522f059d1a960d0683b36da52d5cfbaecae1ac62d6501b36cb05b9c1af965ad8d468aace5f0ad2b7f031fe8d4728bfa370b8cc9ccf37df6c3951b0ccb13e509c06cafe9872cc7f57a7797c461e33e03e2659a8e45c33dc61953f701d9f1f4b658b4a5b6cbc2eff30d45dfe6a5e58bf563714be2386511ad19d1333a27dccd5c3659e90c8e76f098e0aa5d463594bcdeef28987fa31a93a396966270dbb814945b6837bbdc58547389789d9b252db17b0aa54759c5a2e1b898606a7b2efc082b49d9f7f57eb6673b0aa45e5b7cdd5c43930cb6ba8b860a705b184e1a0d032ec2d94c415cf98d5dbfe0aaee79e1519cb6dfd179e92b986232ee03a9352cefe8a79203f7eed58e0b650128d8652c67c1577a9e355ff1779b80f25b6754cc0f374273369c45fc5de545ceec350170ed2c69777cb0cc4e01cb3dc1fc3dbac7050f7a7988fe34542bcb2a5b9638addb4979a961ee2cca357c21f)))))))
(br 112
(br 162
(br 110
(pk 6 26 0xf33cf12ea4d1ee73e1ee24e2439861666c9a93eee79aaaa4b38ba42227e887b70fff99ff79ae9c5ba7cc7d56a347b2b6c79b5adaab10e7966dc386ace26d46bbb5186eb92117d)
(pk 9 36 0x62a7eb2a349884f7c59e5a96aeea913b7349ed686b6cb2238c6b7fa53fff26903cc30d13be5be02c4b97588fab61dd4b430c088e8b2db7daa4f6b59ff6db1a69b60118a2e40c9ccc36b434b61562cb5a9178e9702129655316db09a4362f138696afd2d8577e09f723ec3da79c02c435bfc381630ccbe303bf09c49150f6d0cbcf97f771eecadb0152e07b506b9de5a83d618ad9d965d651019d617c46b9b448dcd884db25b3c9d2ce910b42fb24a58a45a975c4931d98fce2266ea899f4b63544ff5aab04622b7cafc5aca5147b1a268c3561e6c352d63151d81c68d2f68b90789f7c2db100f7d05f7336568fb1482fa592266e8c411d868887acace0b3ee8f9e4ac25b3a2dddc2bc51f75540a75dd9d2e77d122ad5b5adaf1ad13844d684d0300cd6268f9a57244e08789bb99a29007133d8273de7fd12226082b93df1134a8704e39035783f12e28759d778bf0da24d22a81c58c6ee1aa68f7fd0c43d6c4dda0d0c98fde2b6d9af13ff35cd85b692a7fecfc3d81a8dfd413ff1fa5bc8aaaf136bba3c56a34a7b39678f8ab6b5997ebe447717bcdb16cd9877cdfbf37e2787f3))
(br 167
(pk 7 19 0x2c81f2d0786b22c729ebbf0e590263ce62eae8d180736f903d9cc039a1a51b5ac601d96a8f1c383a2d059b966967a1c6eaa84b34b7fe071b9441b83d1d259af95f846062a888ef686e0fa5980b185ad6cef)
(br 177
(pk 8 23 0x6b09666ea3dcc300f72894117e68ec1f01e4644e94b370ef7ba585b98ec4e018d68f84ec22fc73368c3df0e5b09d8ee704fefcd83e1131891891c0193a8ea9311db3ab399f6ccb6c22383e341c03b87c73720c2fcd16b8753c6f1e038ec1cf8d625a3e7949835c781a8c6e224194e0183c8c8fa7308eb63a834b79b2c8fd00ca9669f5e03e053d1a0d7825d3d35a253bcaf23824d9fcc3cf28ef5dc4717aa5120ffbc0f2d85d85f223955512a3e399a7b28d4f4481c4722799530f0e6e73998e6ed4ca6a110d039c6bc3e3cc3e9665b16eaa82dfef9c0fb5ac4b9771aae4b6966c4a389d29f870dc4e2be3f4f3b08ef98981e16f0e0601e6cffcaed)
(pk 9 30 0x3e1111fc674d783c55b534e71d5ef36a8e220b6c88878af7d0753c55a98c55ef186d7899b1cc62077860f1503c4bb38c5495905b6d8c1bc6bd9cdb455ef1283c2d110703e39845ce460af631181cb5c6c8d6118230d8f35f2da060780e1fc700ed4a3e39d24fce759ca2da6eb20379f13aee6207e7355974727947ce951a0911546d5191cd8ab18892ce3287155f2a32daee4454732cdf85b5dc8855ab687922067d0747873b56d311d31f165888d194f448880caa159ae6c270b17791c11f6952ef1f5e5796cafcd166bfe57ef7a08d01d941a22166e1b81d162691db43406f7916e77cafd127d1f71e39d872cd81f8ece62ef53c757bbc1e9de2d05388abc9a1f33767419670ca8c17c4cdc9e03c68f2225df1c54b2c648559f2bfaa5ff01e7799b9cc1bb489c9ecdb52262bcb43d9a068d7ef2cb59a0a2494d3cf207e3b681f98b2cd9079a5c9ce0681968d80f2d7f44759d52254fd85a1cc75681f693ce242d6266d1cc5da9666697a3f87))))
(br 162
(br 97
(br 166
(pk 8 26 0xbece5cc445525f1d8687fcb6f96f916472c8f49581cb91ebd2f31fec9eefce6a303d9cce6075f2cc961378cb267fe7c7b57131132b31bf84b82b23be268f8f728de4761e3ae87079136077f0d6f8787fc1546097687facc7f28c14ff5732673268e555423a4b372c9999e3118c4b7c0e15852da4c798b23bd9e3704b856439339ccb2aaa2cf139b37c046805972d3e64b37d138eee3e44fda26807268907888f3072a825d9b159291d648353a2083b43b3f0786ccf59c4b36851376c934fd8a2278ac4a8df0319b1ac8c3a3bdc5771e959d550e0f4ac375948ea6db880f1de334979b39b7c4d9438ea2b2a6facb18f435f2892089bc25b4ef7f2c9fd8abf9604b4fc4d5c80764b210fb67a49e762c82a6a8709e4e86806dd2a59761dccdccb97dd9d05038ec7a7b96d469201e37d)
(br 110
(pk 7 24 0x4d087df54b08b48b82cb8472201885d69a26db62a6e8f5290d8aaa5976c22965524fbd653f0bc12e4a3ccef008d11c4fc896437e411b203be1e1860316cbb6652c4a9def911c5adf2e5554336f917642a9fed176064d6fee606ed4104531614da8bf77805ef2d5b007163c91c0b85b5051f3fc481e3cf853f7d)
(pk 9 29 0x470ceede18bc762329619816337c6be44a41013faa9df5f04b046c45c1619048266149305355025c5adaa5fd0d066471196d762a1bbec2499840655e189609528b618be25610d2d8288c55dde4580a65644756838cb1b6c6cf0405e70d30f2e03cef20a7785cef94b32ac81a4b01c2a4f37faaa49be54a32b00cf5f3e6c63b2f9e682b61e04b04cd29c5f1ac54460f1e466c614792380c34b6fa45a0b1b7d3bfadb42e43d52dbec61e1e81198a8030f7c82cdd79c23efbfa54ed2e58e2665c5e9de33eb32fb98072ab62e60817d9d452d0e27e79a90960c4893c476da7e0fd02f394b14bc25b7d222fa52dccb92dac8b38106b5f8b4165c429303894aa0b65a6b26ac825c358be0525dfd3179c463d5e9683bcb2b600ba58a5b75c38956705a4bfa232fe10f008062ccc32e1e930ab2910c58cfac75a77a4cb605b47a0b274dd3bbcb9611a07be1417f5e76e63d4fc63ef49198696df407c11796cfb8c010361df2d)))
(br 110
(pk 0 0 0x0)
(br 92
(br 166
(pk 8 19 0x2b12257c5b2378666c8807b4542d3f879b666eee510a3d6f98a3fe65f80fbab7303b3d798936cc380c8b92a3f3e6d8a90e0af9c9649e9d00c47e46462190791327bcd973e96cc36fc10ec8b44c5102cd8ea15e7cc7dd45be25fc17c8040c6366de6245f0782ef8fe2881b6c9c1eeda2461c2e5bd2798287bc564f30308fc9448fdf653cd972461ca8540344efb2e7d5dd278ef1806925e5f4b45a26e221f14c666e4d1853866cdb1a2419f36f80601f99398cf2038f3360379989531be92494acf980d8b9662835d9db74b)
(pk 9 24 0x17d177e33a4fcc384ba3e5f638269133058904bc763149aa5f2c23caf8ec077cc2277f51656aa546cd988f4543cbf3ea4d16bbf398c796ff98bdf2a9349f7732ec32620f0064fbedcc8b93cd23b1c8bcbf23b2e7d01e21ef824e6fbe52776cb809f4d5516ca34bb0781e5ce1650a118aa4c1e623bda6d08fbeb635a3de361411545cfcdbe065d5dc8fbcc280614814ea79859e63200dffce79b0cbbc902951f493122ef34b6945e7de731498115cd80728db9b3322110cf182aec33df296f965bde0273ecdf5925771e71605dd5b9b7c35951f0e5b64e6e83fb3d243c2c63b40b2f0bb9d5ff8fe7bb69351b299e6b7ac35a65c3d45fbefc8be8b3f18b3ef65d1e21d1f369fc448b61b2e1a8ff98648f0a71d525967bd26621a048bc515477bff032fc01dfe37d2d))
(br 166
(pk 8 24 0x1fcea9399f562a8fb2d27aee5121deb226e4a521e84395559880e3fcc93d748f9f454ec7f15e22ce550ef4778ed327f65aade4bb9cf856242c93c16e20a3fc7cbc7f05ed85a270dca0cb2cfa93d770d6f82c5e3b16ef27e65c7d565dc5195b60665c91e9f403eeabba6455f25161801dee92751de93496361dd510e94b6c0b7983aad1f6dde1ac3fea32f9561a034a4c30179a3bc32cd9f596b399e9364ab99f3e4780dd52ce14f3bb8fb9b79f00c15674d32e2909b67b43834c43cbbc91ff2ccbc505df770b55a4cc4cf798eaf255a8e65ad)
(pk 9 40 0x22448457e896d053ebaa759d5853859a77acef7a3c5a06678d6c97ddb68b2e82f1b1423c4633d8f97e23ad86df13d5ff02c5bdd41e9696d851623e58168fef8b6df0224c4a3f36ca17516b2d1ee888eca5147f7d16c31967f3d2e99ed3a651e63ab6505c9e5480bafe461b1bcf8ab36cb7128ddc548137ece0183bcbabd2d25c7a695d80ea9896d01947a87df1e9a5e72eb68a9b58b282c9ca209c1d521502f3895f2216165cbe3432f7c6ad91244c0aef9b186262c611eafc9d975e96025a010a61336be0700c582d025d28b2b1a3ef90f0140b48be47224065105b18a9130b2f2e02e130c4dd8445c87ed00afca58a99e26d461965059451f44938b9019a4fe03d43d92f8851f09c17a76166c15f235732fd37ea4544a93cd20683c593f448064ca923b2e0fd45ed36fc8ad6fad80e6fc9a2cd2bb2886b693835b7ce31c5a779a5e73cfb4be0b652d812f24145442625beff3)))))
(br 167
(br 97
(pk 9 29 0x29622898bcb47a00a0ccf7f5186b30e07f0e09f91c2396ab41dfd65ff8845ea9498ed057692a330f4f65a870b45c4fd9fc59160aa837161e0dda6e03d1c3f83a2caaaf3e166db3134b30e3fa8cdc0f80e5a8b6742ccad1eec80f07112322673bdec303c089fd1de9045646ea78d859b193fdc87f011ad1a0f88c077b2aaf3e92935186b03f72625a561e4b21ecb91010d2b7e407f6bdea78ac76cfd1301f8751cf485d46cb330ad65d1682a9311d8d68d06c4cd55331a5869ec3d9b9a1e8fb546cb3a801869b4062c3c422f369e88c8bf79681e2e0f46c4cc46682f951d97d5088a1c063ab899e823d49674466e619be04227b1896b2d479de49807970d108bc761ed774588435965556fa2633490b31179f268a9e9073df47cd02b1a5a15166c60362cb4cc19a0d4383b2c7bd5bd50dc674f20d16071b0a38b7df067a0380e07348b0dcf4838add50f8885)
(pk 8 27 0x113c633d1341bdf77499a45e5fb9d4f1c88e7a210d2d0a3b6ecc3410ec4707c2e51630e6efbe1eb1b7f34da6795a1d858e66fcef05f06df6d413de30c3ca273f7e1a1b07d523b0a6307d7e3cb1ed66b2d04ccda5d318cdbe464f31afdb611dacba38441651ee54ba2cad7bc9f89ce7fe441ed88906bb113130c2b732ccdf07c4e2a5d018f5dd736cb2e85c3f41ea94998b438334b30b641f3a51ecaaa8e1cf6cad39f27e19a59ed2880df2e29dedc81))
(br 92
(br 166
(pk 8 25 0x9cd266aaf93745a73fe7f2c3dfd744a26ea3e0bc2749ce66a4d5267df2c234616af279f2c87bfa5c8ec1a56939e552cb50e34fe93cc337596cd82c66ca01b2f6cd427bba4c19b659964b30704c616bccc347c0c15971e13835e139c25a092706be354963a315a356e41565261edb1d456999264e49cd91e54dba792661f2c3e0096b2ce94988a0a3e8f37416a349e5e0a986bba65c409ba39fc60c9fc0cb261f6cc71e7ced31978164f143af8ec177e23f2d771e4cc1426c7ea9eda1391158906ad91de3f9e6343c54e951b686a06ea8cd462af9f1abc985fd5f23bcff968f8171e79a48b476c2fea4f39c5f7e47)
(pk 8 24 0xa92fb34b6bb51d26f961184c2056741856d2d9841ac057c34439981a66ad3725f0cf6aec2e5b0e7e7c625c96d8596d69e6cb61df99a1e06e6a25ffaa53f17e06172886b6938931a47224bc2315079870f8545c88c1f7c87985537e2fc499b019a5bc988c454fe032384399911888b7304b86a9e2a619cfbce83050789e097e59c8244ad477b6ac9671a1ea7b2d1f3bc01bcc0dfc2e8f5ddff96c9d675d9b301b9dfd3165a48461a8f13a4cad6d657f51f02632f0721a06fe8cdd55dd4dd636a5fb085873ed4791cbf5f3df04b47909efcf38b4b7762f011d8b98095a5f7f45e836d9ce2b4b7b4761466df99f6e5b6f9498ece713d9d845b9de09de489b42d1d8cc2acec45f3104bbc3674036766cdd02dd93f4ef13e5a0cb3))
(pk 9 30 0x1fc6b46ea39360691ec847174c86fef2ee667fe3719bdf4f17c45e506bc6f2724deee0efbb6e525decea38a1d7cbbf9f16652c31fe649de4a6ef8972c90e287596784d7f68a494e99172c97c2e79f31fc0811c5afee2c4b807e61eb382d8e26715dccc1b87e384febdc3bcc3723a7ab423966bcb34f89014dde616af81f3bc47633d8c761c0e554607f68330ac75db8716a7785bb4233fd78af157f63aece1ccce1f6a8e374fc23abd6ca3833ef59cf620af85f4f227517dfc475dc55c58d2466db4a439b289625ca1d9a8fd7a8ef351825c0e9301f875d83e0ac7cb0644d8fef309bfba6a8eca63d19ffd9c4dc555967143d79571316d9226b2abdb00e642d4a4ccc716866a1dba2becad9e6caa37bc66db658b925c1f3742e239fcd696def93c7f0477faf07d56c7198585a33c7d501c341f113525b10b2cdce13f9cf868ad9c0fde962cefeb2ad1728983e578d022ce58a98763b6f9c33ece6e00c1cc61f1bb3513f78bb87c54ece48cf8139f11cb68980d860d24ea4da6f4f03e4492e1acd0f30836496893f796c76c2bb51cbe03e6c11b))))))))
(br 125
(br 151
(pk 9 30 0xab0baaee3213c1ec27bac4ded1117aa74c034eb2955913f1e73b8b2cda0b0ba3d132ebbab2ab8440d7bfacad0786cf43b2f026ae01cfdd53ad8a2c3713c1bbb1ee0686f4dce45f1616a04f1ea4d65c7680fcc3d2886fa83da8c491622515b1a9c5a6fb8ec563d864a8731ea5cd5594686e8f3d1a964f54bba22b9922606590f06537695312b381bed6ab3fa8ce75254a746e3969c02065d3c99f2e6bf05b28cc42442960e6f503a6ffd1e0326a4f1ea8c7205a75d54cac9ceeb511e645120b3ff1b8169f70eb3b4568f08e5571323759da691086d7e0736fa95c3ace3caea20f1788ad913974d83752d9403974a6d5d8eb2336115daa9eab0b9112814189c62d25375ebf4e71dbde0d88ad8695afa0ce646c82c35c69b11f4d9749d1385c9f11da032884feaa7af8045f275dd49acfd597152ee89a6046a3d77758f75fafea242787c1a1088ebd4d86cd2eb0deec22b39be85d7ea79123c169d387a38ae0635115f0dca6e27d444c7abd4422af2d93ae8a6456cacb2697c2e510f09)
(br 167
(pk 7 40 0x6e04a89fcb39f8b07a77ac98bd48b6aa22da099b69f25066ea4ba6b1262c68edfd24d4b66c622aa77da84f5dc0acf8618117bbabdde93c70cdd2732ea966c63b34ba2df1ee67fde5713f04162b905ae51394406bf)
(br 163
(br 152
(pk 7 26 0x7bc7b895526931b130cc6458e45d903f84bb8f0883d8dd1611c8bcd324c77e94b15ed44a8b0211892d9241b1eb0865f71793f276258c23768f0d34abe9b22e487c3584f25d5783cdd26aee3d711cb2837189cd2bf54f1d94b2daf8d5148f03)
(pk 9 36 0x32cd43676f7876049f00d8bce57d31382bc58d8f7056cc3e02b13489d4b0be364a314fc0d83d4b0393f79c060fe12bdce5b069d79184b67e698d88434ef4c159d154ba4eaac42274c9d22ac701f9f39f04c7fb381e4a07b0e966222b8b31980f5720c08395fef01bb24fb18d43c4a03d3f389f84b5f673cd01c14cd4f8ca8a549d2fa480c2fe9d3d5a1a94b0ec0bde69496cccf80f4ce7112f0ec552406270107c9f93e232d988bf9a07bb478b70422f086f058c9fa4f62988dbaa4fb2cafb9674e814aad4b2561ccb20dbde1bc1631183c6bd50a41ca0f616643767d7892e26e4e8ea4d62b2873264e4a9e74f9a482c37633e8b5b0ba71b273f84b6024e9071977afd0e6392e6ca6969c882a046276bf5ef5d86bce69117196f4c020620b5632dab8ad6745624f6e1e11b934564595a71cece9d98459927ce6795f1e0302d4e1162f788a5d8222a7c82ae3217444dc72fbb287bccb4e0788d92693e5b2bddc0f0d62ce7c5ec21b82f38599a59d34eec074fcc61331ad93f96351ad95fa99348685980c051ebf4d8199b865f76293f13f1ac9b2d386796352a27fd565268369d1ab745f031ab2f1924acae1796c8d36cd89))
(br 169
(pk 9 31 0xdacd2d93e79f2aca618655d64662bc794de17aa88191ec6e333fa9e2a638f2faea26f7c1274a6d940c4e89e27d963bbc2cf4caa6c7afbbfa4e99f1982aa58cbc3de7be0c78acb9b3d2d3e796732694553a9779f198f6cb639213ea9cbe9ad968a72baee4e68982cbb4d864a933ff24b98bd9b848b13c613d67c9959fb9529d06e193d3b6515dbac6d4f3996ba1913e8f5f8f6c8bb8c8f352eb18f53a636eb299f24818aecbe8917ea0cc4c9913c032d95c14bc4e0195d84cf97c665cc16c6ca5d3b5dce432c0fe7f64449d3accbad39e648d7184f249b865135dc4e512c952793d1e544bb1edf85fe78f0198d269e54a68a25b57091b324db4be17c11974466f3a6d471583f1eab269bafb9072a7c0af39031b8c94b2685e1667e9b7dd959a1b3695a972a7de64f351054ac9c6a2e01d3cd99bb9600633040b511cb2d5c1b8c81607dd4031cb2c4c61beffd63df)
(br 111
(pk 0 0 0x0)
(br 201
(pk 0 0 0x0)
(br 61
(pk 7 29 0x3303e5939c3e0f93161279d9f755374545e0f793be3facd3f97d9693c562ceccb8f0a5ecc59e79245bca65143d74e2cf28f898f592f799f755a6cdf92e7f53a45a9b22c248b5251ca1c4f22dc4dd1919f1ee7ad4ba076c5558659cda9bafb96c56da01df4b315d35dc72f37449a8f5722c1f3cbce8a752e2119864ba2a966e8bcc2793525bf95044e51)
(pk 9 28 0x5dc2ef8c14e83bd7e8d269bafe86c9f2759552df4979fdccfc0d34c24443df7d8ecb2cfe2a37a33755c37fef5038ec098b059e7b51eafc4136a30cd905dffb1cf3323737c3c5648fbc9a934c567f1547b2d27997253237252c6aec72eaa6970f7611db2c553a51c098b3f8dc1aaecb5dd8d132e8db2b5054b592c3f75d42bb693e374785ddd789fc16caf3318db093aa96fa4f445969d77fbb293a1953d96375fa3ddd1264bfe8f44d8f7c55c44f410f8bd4d914923398cc7adb64322a7f652759699478dc67e44145ebb2b41f668ef091667cad1dbcea97f59fa5207e117bd407d4bd43679221d83f34551461065158e2ba69947af59826a9df0120ff16f8264597b293a4e6192e8a9755367b8c2b981ffeaa5768b0261434d54cffd40cd4d97fcfb1da74ff9e6eaf50d54a3de7beda61cd2a48a3725a934a2e881))))))))
(br 123
(br 167
(pk 7 20 0x3de6f4902eeed98f70dc2f6a778881777bf1be162e6fc1ac8167a2b819b5138f143bff1ba8e1744ddd7685885521a8ff965c159539f7fee78646e277101829c7bb2eeeb7630ebf50a5395cd21a7941b2e17738bb9552e049a479ca4f)
(br 151
(pk 8 34 0x379c38ae2bccde7493eeea1adc3a4fe249ef34d5183b0aefed51b87c75731cdefbaed472f855f2f37750b2b0ec161cd8e723ccaae94dd586206c7091e88fa8c2cae792ec782a8ff9f3c390c9e6e7b728965d765fc749f243dabd8ac751935b98f4125d73e265361e05ddc0b330aaee5d19876894d048af26648f5dec8546f85bde0355aee47e4855ad70e3306b78ae1223c457c749e6e2bdc5cf70e8fa4ab8b80581be4674dbdeb26f0ba742fa5ef9544c725d508f41ded1b048885cbfa61537c0cbe8f27527a85ce15e31287daa106f873d4df4cb657c7b3f2a93c76a326bff2bc07a6c757fee1e64da9d710a8197cdf8f8f212ea812726991e377aa846a8e0f39dff97d464d1c93bcf3cc5c1cee7edd30bbaa3967ea397c1237c723f56b2cf)
(pk 8 21 0xa6cae3c8fb789f9900cdc2a7a038db156415c7d3a05c92482848a31ed9e03c619f70ebb0398a265b498fb282d341947973590397c9f7576c091546edb0500cab0c2ac689baa4fae827378dc563c9f024acbaf3e1bc7188071fcf0dfccca65f35dcaf2a2551c563751b9eb23aa3d241ee3e61aca3d24e71bed3680d0667d95eef49e163cc0f198c92e068b1bafd8ef3e1979a698d5e3747d462b6527d25e68f1d4b9aeab9e7c07c72fa2619056d98ecf17)))
(br 117
(br 151
(br 118
(pk 7 21 0xc47d508d83e508b424075715f24afbe07fac0f50faefabd9713914439e5943da49bcc529193486cbe5d45aa47a2fd09f69b29b156385c56477bc9fd474194d83999c387a51b527c5663bae4824fb94ca66f3e5710f6407eca840fd3cef)
(br 186
(pk 8 22 0xf7e74fcbb56703b5579f4a922e7a48ce6d77c1a6aab0881b7c6f73856c31980efe35bb8ce67dc7b21207d3619cc0da83fb50fca7598469b315dc664eb7e26491ab7b873a8477b87c701a488b7d46d40e3a9fd5ea6d3e05f1d7473c70e1e06076a1757a9b312eb3c17595682f7e14db6abdbe5d910300fc351bfa0271c4b6dde37f0e15b10883b517fc5c6b94cf05d74f0ccde5a7)
(br 136
(pk 7 26 0x596adf1ded0486fc3a8c162239275e655955766203159e4ae5d1249326cc59d5db871e54387be89c3d90eaae591af3ccdd46f6824681235b2e7ca437331e5be2e22663f3d1de451bb298ed4d69fdf3174ea3b277681a26d43b5becf187034a4a9b45a4a7d)
(br 114
(pk 7 25 0xdd521bda8b168bc73d36af50879b4b86673dcc6dc7f39bee1c1f048538131327790e1bbacc4f9c383edf4ef49878b729b7cfb506cea220781b6a330f42d9470f68253bd4d9a492457e0ddf1a8b98f35a26a1eb139f49d)
(br 112
(pk 6 17 0xa829de77cabac2bb5463a8069f3ac357789f86fb71c6b35c9064d7298e59c0e2679d49b5d1a11b4685c5a94a0c45e65d2729b117d2859f)
(br 97
(pk 8 26 0x24bac155ddec565ebdab3824ea8870fbde94b0806eb622ed78da763204917b408bc451b027d41dd7fc8d03c888a705f6a0cedd6e1d9fa778245af50daec46845d82782926c50ebfe21c75983cdd94f0f140e03ca436341a03eac23c9137d361150a4f2e94b7d143770f26ec20f9865df1df7798376715bd44649ba5363237a7404f7ab8707d7468887be2c680abc1f1129bc3240c80f4daed48b9c501cbc373b286fa5b1c8a543fbb53b1308be9987b7aace4f92924de449950d8b9a6dad6106e29ceb371b4de8e2211c4b9fd9ac1f01af3b5d613143d9c5ca8c25c79b6a52c52afba7e1ec6e6f1724584571e48f25de645c2a8a7bd14f1329b0fe376a29c43bee22320f6b963cef08b9fafbe5df)
(pk 8 23 0xc8f6df053a9703a9c1b777dcba739be61a52221b469be3945a7ecb9a6ee1a221ecba9b1d4b934df837873683e6903b8703d673c641929b1a222b75a52e1c0cbb0962d614a709b61c0e75f0ec767e1b6794db7ca9c5a075f241adf7556e6899750b9baa5d4273bee5d5ff01f1a05c4c36bb1288badb4bf61aa7e473e949f5be13d145fdddbecf861dd61b7dceb92d9cc792f0be64faaf2746f25132ff914cca5d132281e0319508c435f72801ca44cf5f71a1ec924c0edf27ecfc4427a873d5be2b37b9e2367e7bf3)))))))
(br 163
(br 97
(pk 9 34 0x2c9e46e1b8515034280d538e052251a7c3794965fcf3a4ba84c3aa445670f15d178c6507a86cb1c8b1a45b08de135f2b8cdb261d8e0af1d7d3f0c59f8be843d450d07c364ee33b15ecd1b05a25afad8960f19986036cd9704c12e4fd859d548a587cc38bc5a34b62db6e4ad012e4c6b214038e6696c5ac73117fbc786c73b6695a2d5f33a448cc25b151360d0f11250778edc93e0f50ace2317d3f111696eec5d4c3052fa495cd5434b6d98be062d6daed84441ca10d88b097cfe9d95eb900eeccf30c4a4583f3c3cbc31195c1bc701896ce83e61b6c2b57c46f0d89672c1a5f0f2bf098e025b1db0954035c9524fc8846ec0f9e58434b60f07146be4a12018bf163c998dccea2c289b1dacbde65c16842fd0e331dd8031634bb2eccf1d83d53166aa3dc044a62ce81c5511287097522ad82329089157d6543b6172c5fd28c6c5503b6c564a40c45655e9b)
(pk 8 23 0x2eaec10ece66f558eccc754b30acb8bc668d8360f8e6391815fdcf01b0a1d8df1de195acd150248d598ee9068aaecaaa3118579f4f36c553e0443f4259d5f1688db912aec0e0f668de1513171882c199a08a85880b08dc5d5b5580f9a0dc7e25364a312278c6e1b6683b1a238e5b0f1886f5f063aab8438a8966a12ac32f8192901b0c61edb099d21c0e3dd5e029dc18102aea6df9c03971fd7e5aa106c3e050d93e07bb0ba6353b2f4d86d87c43aec0b1c06a130c245d4ba89acbba8a8be06a594dabd7e09378140c3bcd4517c0e4567ea0cd2a9311ee6565cec120fe30f70130def5bcb))
(br 59
(pk 0 0 0x0)
(br 199
(pk 5 14 0x2bb94b06ea575d6c618fac6bd5523d738f738ff4cbf7b9e2ee73c59d986df)
(br 175
(br 97
(pk 9 24 0x7ddd8443c5f10c8aaa49d0cd3e7f639f2370727d765770e75769efcde237e38553a6e5fcf902340a443a53cf14b5f0ae7dc66461701f3f29ffe7986db3f97f8b1c2437e31b8a8cc9f2960c93ead5498c241d8d3d38af812c3b6ba0dca3eea373d774ce32b8258edb1995935b4383ce2be448b65375eaa91e8f7296630ac693bf275ff4c36d98d7e9718469fd94563ddeef52e993aa226ce278c1553704d8e2aa9df01edbeb0db7c7633f1671f51efc7622ea618c9b79645e5129e20955c70aab7338c5bcf829fee1ed77611e994646ecb0131b2fe468353b6403f7c17093dc0937c27ef08d9ceb94e3c8538cc6fe1bb86d966f953ee6ffce30d2c97cf58b7f47a52cdec21ef8f3407fd7d5ef50d97509658a83dd607b0c9f03d4380804be9dff26e60e759869ac665f7be8e03fac898c5f3f92361fa1d87834599cecd49aed06cbbd58444cf8c50ecc71fbcc796cfc7b11156127c0f50f5e57826523124ec8ab34fe67d8597164ec8bd5767b81e07b14ef7ab1d9abb70e4d89f590ad671d9a661df3c09251a1d5a0a75da0ef65b0926af12c739e739a6b3788b9e4f83d9abe2c9dfc8666289876f0ebdfd1f39ae7c4f8b876440a9fa3d895cf5deda1)
(pk 8 24 0x14fc6497a31ed8aae3d27ccf0b89fcb2ced9d551c7bb6ef996663d2fe2b9ce6e2bb2cbfe05a7e26dd498ca9ba50859d63af1ab957be1ff15f69567a33f0975b3527b6b722365c36a3a4b37c12ae3dc72acab6f0a54ecf69ceb636fa85cf2a37e5c90571bf7b4e2a2ac6efa0cda142acf087cbf33148cc3b0cf3b18704e3d0aa4af920deb2bfee3d6de315d3e36e32a0df919f02016e41e5733e0a1a360255c56522baa75584648658466713b1e8a86c1c1736cf75f00bbaa9665808ab181c14a952fcd7428c6efb86eae5dc7bb99f45887159e5427f275a729ff22e953ac54f432cac3))
(pk 9 25 0x33f3aafeb6a2ec80c01a2d96f24d87a148becfb28a96468063b6d988891564f0d9f5ff0f2cf86a2621d52c715274ad33013a929b03155e719ca43b3ca5226ccf94d91048a8cc9d65618beb21ab66386c768b0d70e9decb99f2f17d29611782dd8e1f6bfa5cd84ad03825670d6cb1794da7e3bf52528b15bfae222c22f06a0df267deac2cf4b275e7ece68b3b54d81c2e0a5cd95b689a7787937a77b6b9e0b16fbf166914c336ccfad727f38a29538e62f9d9a1eca97fc1349ff7d664e6eb337d5854b85c7bb6ccf913757faa3b2ef8450b945b693e0f49689a0ef65cb9bcefb9ce4eab77c53bcc0cfbb3e34b453654126d309464ffc9996cc49cc619116997ea130129adfd3117a5396cf7611157ca479ba94da7eb23fb848be4ebf5cfc9959536be3d7e4681330f7ce781d4d9f70c8f3538334b939ef929eb06bae2c1b51d7c0cb2df7f5067cf5e6c9))))))
(br 73
(pk 0 0 0x0)
(br 111
(br 151
(br 97
(pk 9 34 0x33f4e7d06a97c9897dc3996bdd623fbe3baf41dee7a0df25f1a37c1c3dc3947eb36b4522bb133f42407f513bc3ded59cdcbf4f197bbcc30dc4d2acea9e21227be4b86eeb9ac3b0dec86dea61bdde214a4beb3c594f1376c4889ef9bfeae1cbfe60eebf2c45ed26be5d69f3ac47c69438f7abc69d8895ebfb45e59b3a4b84dfa824dab3127a0240e8a7758268b1a4d4a4be212b347db98bc0525deef1d9731b9370da4b8f4c344c64936d4a5c39d2cbeb3b70db997301f31ee0d73a2446ec6df7a9ebb0d8de9f497459b49f26a77f5b2c3957aa7136949862f10ace544af901c5ebb0f176f20f091d6378736a9b4a44a21458bdf3359e61b51dd683bd25c9f9862170e3ddf23cb9c055ec4df5f09f07ae54f59cdf4570e5f8f8f2039bbe4c41261a2dc3fa8ebdf07a0d25db4bef5220e7ad6704abcf49322de413314978903dcf27e2b3795cbe1b2ecbed0ef3bc365acbde8b70e890901d43e3c932cbe255d837b5c38898a4d060f37d3bc44e7eb0488b092bb7fd48b92e13d132d15ecb4d8a6c4b70eb2be27f694d9563876af370b9b9db6ecda0f4a44252c3663d64483c885e5b422246f4d8bb078a707804b4a1a9189129b57248dc68371db97d)
(pk 9 25 0x11e57a1493cf8c8a86b8bac3b5779834a889d642058497c4d8f6fd975387aea8acae790a718b7873cf52e4486c4c2271e37f3078c32a491567e8f72ff8c9dd52432e356cb1da277c1977545b2ecb1e86b7d34e714fdf1b989bd1e1a31e2898100d2a3739f179ce3b65a3cbfbe235ff229b39a93e8eb378bc76e79e63c8f3757b3f5522a6d037daaf023564425f59dbef51909a3244e784d8b39f4963d8f44255862d0d257adb4c567592fbd4441b2d0d52e152b65798f408b9b9f4d72415f24a8ec4ef563bcf8dcbfe6aa2d191e9ee27efa151f5b4f26fa96f86d25c19e78fb4f4d6eeaf31ec494d91f76af4186cd22d110b5bebea383cc30919cc377cdea5cc4d25f70e9ac27aa47a37a2cb43d8937fba9f72d1406ab8ddcf159bc92a399e898260ff329b09df70e0e7c6bce020d73ef9bcdbf27c879bfb998d79eabe07b6d3c2a0f2d18bd4049a69221cc49127a134569b39e5afa009efd78dd4f1a695d9863d73c127ffea02892f88a3cec3d019a6c8b68f456f94fd8e374786bcc12a79eabf531f))
(br 163
(br 152
(pk 7 18 0x2bc222f1c8c60a295c559ec5a8f26e350882a5b09ce2e6c2622f994ab04345cb9e29c8376f78bb2fc53d0904bec20fdb03cb3d7b0895068f570fe1e26e127c3589b5914b5f50917be098b70ccf915521a22c6c209764b9119cf8ed4172d60855f7b6cd2391386b0afc416a8abb071a8dccc46d7f04bb8f47c551288a9e115722c845db5a10f26ad3918389)
(pk 9 30 0x6d56c76127cfe2aa1415fb6d1e579b98ae9a076b4fe448a7a11eacb1a08f715d438dd166781f8fcf6db506b1b28dc551e6188ddd57ea9fde31b5abfcd0a5fdd8c7b155539d28f4b30e6e2bf4549f5730ce7af2c81348dd7e7613eae59f6e241a86d5cc31e8380a59afd1e371559ccf0733b3f95a4a111d9a434c44a1cd2cd7ecd4493e8f6f05a82235e8faf95fb901cbf76450506461e52b9bc345730c144a5f8f85a287458f2a7222f88f751fd1fa736eaca9cdc8f89a26a2c14644d8f8f65eeea5cdef1129bb627fdff11f4d052747b0d67c7ff778029f9d9bc8fab950a95c9a8fc665bc359c45565763b22ae2650e2aca5f4b2744fbdf137753c3559ceb389427de5fd1e998a70f514ea1d3f252227b4917c2d0739d76238b36de745d930a2d5c14c342079ce2e58aed42f78d20a84b3aa45e5f038798ac48a7b21b14b2e47b378a8ac881a1e228b6740e92678edce59cb22e652e7b5a26d4e3b50ab85c93f0ff96aca0a873de7385af134e71e964b5ef0f6149d5d8e7228904be3114e3404cfb0888f46b359c8a7229f89fc12ac7b36ea35a46c89f926ed69b))
(br 83
(pk 0 0 0x0)
(br 169
(br 67
(pk 9 31 0x37cde61d5393b1f77fc428b6d82b691564be7f33d77882396dab93ac5593f9157e8b2fa7c09b509f8fc7134beb27f45853866aba0aeab28b05b2c913ba70ae9fab024dc8f9e89f052f9bc094a5269b23f1c6f425d8279e1b9e4df94b4389d25d7e7ab79fc8f8e66791f4f82d8e5371659ab0de85cf18ed5cf1b90914827a3c8f57da73d8d46ebf0482cdff786c9f1e6ad643f59f8621394db8ebb36c78f44a04b68959a22c28b33f65b2146da91bacef56117b439874971eb9e82098f87faf9490483bebf4f06f2905707499b42d498b3577be1520e7f6d37d7fbcf781cc5a71136ae58a9f03d9110d79520e4fbff66aecdf0a2b8469b6e44e936170ebb669784fd366e9a2be9b92e4a4399ce7a537164a4af4259cafdf70e7f66aed16dc884158ea1dc31a8280e6e8b5d8f40393f31a93fd7a854d8d95)
(pk 9 26 0x5367fe49b7952074fd2eaece6c7056d26b3daac948afbe55cf152dbbf4f9267ca6f19ef5f15fe7828f14d9ec4c2bc044a94b8769ccfacec353e72fb18f4df0a7e884a5cf74649bd398a99f612fb19c8c6d3efb681d06625f7abcd14ecb8f345397fd8db37757abee8982673efcd6f7fd66414d6765367458fcf25c459164fe9b0f6cb0906e9fb1f7e4bde45952bdc382b6cc757a9b378b3d7c99be15b74b8562db90f42a0fb43704b9e07578f649cb0262e8f527ab09bce749779d971eca1c54fbef89f8f4bcc783bdef09ff59a261fcaab29adea1b1124c0e1b1ecbe3d0a8bf279649b16d6da52b34d8454db7354a0ca6d8abd26db65ef8117ff397f9f0454b9ec2cd4145825c386c9cd4dc931e6556caae04a29cec26ac8ab0d36570254da7e3b6689a6fdac71794d8f62a0a4dc4459abe79cf1d93659d1304a2d77470134dace4a45b1c2906bb12a2c84cb59cb3b7b1d7e85a8f3984bed3bc31288d36c73cfed31839bf14edcb9e3705b28f3ef8be3c092fb18279f2a392a66b0ee9727))
(pk 9 24 0x1b03e9b220a3733edf08b7d1f5963b9e1bf599f3d95b5e934183dc7f68bcdf111b70e0f2bc2b3f12bae9e29b37f68c86def4a73734f67eeb7c894cf9517acebc15b4fe5f70ecd369bcc4ffb963a6b0659a5f4d69f81305eb3adcf8d1ea6e3d4d6a5cbea6c1989acef3ff599d6f531ea52970ec25f5dacecd03c588faacf22147bcfb36bd655c15c0e32facd1eb2ca635ecd45a6b63aedd6f5cb09b39cc4a1dd6758d66a7c35bbe216527cbeb2c7f7783d35a1efacb908f7d161e979131ed36651e97f2cdc31e8e6ce2a4f93a34cfbde5a1bbce78df31d2ce79b814efd4b0aec4fcb2566f0d8c9521ac33cf1d2e52f5064f770e2139e357259b39869b2f8da320cd36eb038f673e59cb4ebcb27d14cb8aa8343f48a33e4c45e1c420a6aa221149b87a929f8e05cd37f0f9c57ef9978407eba384fc720dda1ba2b73befbaa72973d0f6a1c229bd366f95197a5f1c61df199aca3a3c1b03b6a3de43de398f962872aeb5369ad5c29b0f152d1649ff5b14d6ed0376b3f51d6426c20df53142b34ebc700f4db6aca8ecd73c1586210a93f1b176f23daf85a0a26fcc2db3c5c9)))))
(pk 9 29 0x3c85c549a26da9c5141692c53f94f1cebd5619056bcaf3ee305915bca7cef30c2a0ebf31a863c23a24bc3b179e88f9da7d7696679f0335e3d6b42afa3ec4d652cc3993e619102a2102facd291e48b1e5d6a3d86b139621da729735db23edd5907b2ef2e87189f3cc4dd124f122634053b0dd785981e7b834aa39fce0125296f0d9d014cf0b50ec730eda4c6b99670096acb8a7c618d71fbc61016acb5f3deb62fafcb77623d8cc66e84ccc79cb37afe24db47da75f927e322fa0d40aedb63ef508afaf219a263dc4ba21ad7d7cb6a69969f0a911af13748fd3ac8c88a54c7cf41544c39a523d30e85e7590b23e064cc716105825d67332a898f60f5d93f28e3e0a8684d24fe93078f66b665a8fac30e6229eafcafcb038b92271d3ac91c2d17e249e9b32c9302a263da89db6115e41e6f923cb3ca1c0a6f26dd10cbdb2f81df4140a357ea9e3b548bd344d44e84928f47f885b2cc6f6e99cc8adb3d1a9166493d1f7e13ede16b21a83e5def5110507fdd123e9aa269eab6588362bf4d222bb06c6abe1f0d57cf72ee9b227122ad757e889a42a8f4216a2913b650dfe312787d13a709)))))))
(br 156
(br 125
(br 162
(br 157
(pk 8 29 0x13e37710cb3a5cc399fd9627e3c45f32cd49854c45030e86b14a4f17a266e8f6c53f93e01db328f7cdc7b319eeb86e326fccb5754a38f9bfe65907a4ca6d74c95b4e0686df6fe06109e78c9f5726475963d41e3e0823a0a65773fdabba7adea3c132743a6147a640f691e4ce32757a1dbf2f5be0369d961d4781e22236596c0826bf4c851163db2166f3bcd97674565cd8c062395c3ba613e0ece8686d970788aced37fed76d51)
(br 151
(pk 7 19 0x37d40704e700704d40aa499dabf7d806f5ee9ddca158e9671a91573d4363cc269433d4371a930d98b296488845e4365c0e02b602d4d7ea9017f5670ba8f2b85b2e02feafe087bbd0ea26bbb6beebc2be3d6d440f7a865675df4cf5cb)
(pk 9 30 0x57243493bf04d24d018e47a1a87f58d7290c44a9c57479fda749df27c7a6f90844bcba11f56b81c477db55e08efabbadd553588c5ea947a48751652da8935101b15ff9fdea2f4c9be1e6f9123d751f69d14d38d51f5f96175151f04cae2b910e6d3944068b1a4792474af7e01e3c22fab7cdf898843a191ffec7aa7e649316d58a4d0195cdd77368f43a570d17aeed769248d7d56c08bf29621179a49a5d40e37754ae4fb2b5d8e080deb9706e0f7973d68cff8d9463f3a29940c3b1917806632b799afbe086ed765630a2e61fcdcbfaf824d0191e33d6039a57e220986abd6c4f8858c357e0b16411dbd1954c22a4d941c02cf8acd403992b93201b2c60f23d32fe5715f2874a75fbe2981d321d45b182b11f7d7ea3d7aca61d3d035dffeaa47ad0ebd69c143a05d644f5cb8534f88b2ed2a40516bf5b16703e7dd3ac3a71492ef59c4399e4f95cb60305b1b2c0b5165dfd3)))
(br 167
(br 166
(pk 7 23 0xafc65fd82d4c02511d2b8518f3b87796622f74d701de8043728abbd1ebecbd53c60748e11c0e983e0191f646ed76995c7b3ee64ca7f1ad9925449382186563a2a7bb8f7c0fa9e7f0ac759fb3a514783b049677a37110a20864f394ba284f93be572ea2c5d0b65c47068e9fdd3534144cc3229599d2cb986d471ee0aa965c0525fd774f40fe35e807ec07652b33bb5)
(br 154
(pk 6 12 0xed9775a71f69f8f6595c063506efe500ef4eee30158c3bb7daa4879440a3b81479b9be098751e821f)
(br 174
(pk 6 18 0x3d4341f34f7c06bf03c7e51d3d8c039bc781dd307df71611de83f11cb307f431fb191164f48794b69c35a0d1e5307118ea7a22ca1d757ba4935cb)
(pk 9 29 0x1055206fb651ebfaee516990718c7055c160fc741ad48a6b09f7c04fb54a095cee652fceeee8758c1a4f9a2598dd944722df0ea4cd423a602f51de9e350d63288dc17ef319aa13fd0e51b0ecd7f11b14c7cea64f48036f93f35637f5183826a7c1d0cc61901458d6fb18ee297f627feed47f693184cc607642f535bec60e5d519f764e43fd3efcbfea804e0f07193e6ec50c8f66b5f721ac8080d5cbd01d06c975a763cacb0dc7422af40cbaea8e5a74ca8d961d2b9ab0c2f75f18e62fc759a0fe983a2be5510f37c032b9a82da644a2c61ccac1ddf63db731fa8b69c399ea1cf4ca36531a79aeba96669df96514750ee017d9b98b1cc315b2944327f69c069f0768ec669e5c91efdf1dcf27f34a0c0447518ddea831e109a5971a9fd4b0d5fdad30c0eb53d1a4772e9abed263d05a495d3e1bef90526411ac77e01c869678cfe9249ca1dc0dbedd33a49070224b774c921aa200c680afda637352380d076fbec461d1e8183a6e9255e32599589fb528fbc0fa4c6a3b960ba0ece8bd94d553c471a0f9e91ddf66fb1fbca24b3cb8f53))))
(br 175
(pk 6 22 0x36ca0b49354ca35f6c6075ae30857da4cca3d8d948ce71d5d53c883b25692c7b26ea274a713f1e61e4cab2badd798ef9f61d7f48e820f7bec69341354458ac727d4dea69)
(br 183
(pk 7 28 0x1a1adacea3ebf04cb63f59df6a78ac442f4365859933dd1ab7c1e04160fc5f1e9251651640a9e032eb1a6427aa4a293a615262091e05bed386b27c4ef0c7eda055b17a4c4707a4a9b2e1b)
(pk 9 31 0x51df7c4b35925981c7b4e01c28bef532eeb2c1ee5988d260299288e83c03c7532144749946ce00fcca2c7f603a7e259854c83c930363099326fe3bf0bd0b2cf5c2f11ab81e435dc5e23a4d7ec2dadf1dc4e5153c88fcd41fd0e85e2c23f1e8eccf65c4ecb34974ae9311ca3a63fa7cda6ddf920b1979aa793ebbb2e0737f6af729562b5ab4c2b47eba63f7a3e41fb458a604a21d05a4a3cdc3601074017f51f09eeabcdef49e1de22c90c0f678129a4c7fe588a9f0663c59020729d2e1d2dc9375a91f031a91e47818dd2529020b0efd804772da4e5632486805aa3e01cc9ba374353492132d9264cb50b4b33ef180794b23bdd7f50552221ade19664c92c685522927ed43794e4961c37830f6fe01f305a6b1fd27ba03653ef196f5cfb0ea8ef97edf01299bfe64d28c772cc3b964740c5b1b37fbad71e6a2991da8d2cdbe026e3d83a06aac0becbacb94f5da92cf1ab8ae1de30122de854b54c80c16c69ad94a25b4b313efe98a2823d79bec8a7f09d1a514a765bed9456ce88c9fbfa225ca980c0b1b238a947d242e51f021b877d9fb3aca515dcba1d00c12cf74c4b696622bd4585af)))))
(br 115
(br 123
(pk 9 39 0x14c1bbe03259d965c6fa8e2f6873fc75592b80ebdf6371ec03c54b34a4f2ffd279e57bcd25b6cba4d2cc6457abf54af73c88e7acef8f52ccc505f67939e4444c69ba8f9d2f7ee42fa38f66d87958df5dc6adc22c41fb45315c1c0bb2db1ed250c59e22395e06da57c96da08d9e61adf0790cc5322349e335a536d115e8ad97036d809e785131d56e63679868f2d9748b922bd6c8e15b6d6e430c8e4f4dff90ae166f4d8a6f897bf2c23d596282c756d8dd274cda829a591b95cc30574d8dc0da66b4c6cf29b8f00fec2e9663f0dd2cc7a02cba4cd0e45ce01cb60f49f10d4952e4b303cd0863f05d8f4cb3c7a658a8201bccdfaf016129b110ff6cb239b29ad2bc464aee37d6f4c436147db4c7bf2ccf787f1e566f9b8f7ef9f63f3fc5988ffb530a079277c7b17e4736ca6a96e652c7a210dbc35fb66624ecbaf5471ac933dc0405d370493410139e7bb2f9f9f61ac266f9182e7a734a6c6e2b013104fde6b31be4daf0af185ccbf74904c033731017c81baef5349411eefd4bb3468a72cc67b183edcbf15b4dbe07e35e850df2706ddec85cd31591c37a6d8c05b1d4e6b79e631f83ff95b94dde91eb)
(br 151
(br 162
(pk 8 24 0x6e7f22605a747e084eb62da690c192275e5c2757f3c92f7b2e72799c3611a75b495e37da32c6ed4b969d16dcdb55ecba3efbfe95e923902eeec20226f999f6596efc530102efda7590f7c4c7f2775b731a624d1ab59b2d266a8f77db4f04fbdafea7e1676d65c0532d395d96360a3d7e5b1b8bc7e20abcb6357e42187bfd30dc59ebc5bf319e6e7d9d4afeb03d779e7b981e7b01921bc4c37e20d3502dad1bbf8cf38aba4dd5269385b0b07e52bf2c1e7f70c69a4725389886dab97bcffc267d8fe1e9adef2ef47c1c67c9c1a0b2f1732444da9870fcc5b486f7bcf9a5f6cb139f71f6ff9e66a7b0f21e6e061b856357faf1ec55b51bf9b2c72a1c0f3142c55ff5a82abd60162659ca492649c95c913cba632fcce2cb5b8f157a7a7df)
(br 166
(pk 8 22 0xeb079ce6274a3d135fb2de6bb857eb5dc2d85b41ab6b39b79e3f8ae0f3f858c35b268af1f1b85d24e7143f591f7703f2c0782c1c25beb3674ae1703caeab0b8877133df7b259bb814f24f3e12e3fe5b6b50acfe570e6ea82637495ddd667b8a6b4785f9fbe109cf08d0525cb9bce530db69fd85abac12e9af7caecb96807b5df51c2e8fb43baaca09616dafb71311095d1ecb0f812e32da856e71e86a1fd764e92ce8730e11431fd47e79949ce7819fcdd1c95d277d65cf0db4390d52c2f359c0790a48872baa5470d88c0ccfb2e0e1aef8bcfe5a01b108edd3)
(pk 9 32 0x4a45314e0cd34365bde0267ef988f5b95e843d36a5b04d7e73a4d4f639b7de11481844ac6bb910cd5b4b6a6616d33d052663061ff8ac88193994fe7bdae99b9b3ef8479634924d48afd16bd0104fac355b36e74e775b2c539305d8aced0e4991896538c44ed0e234590cfeb3bbfe098f44a6fede7969fd06b195527eb1548609a4b68470ef98b66f7af4e745aa437c8a0cad158948673bdee7baca596926a6a9458124e08a77eb3b2d3f0b45e83b72625b4dcb82ba982cb5b56769bfad537c69222f59c7e34d1c0b0d4033d663dd9ddfd308c979f0e63fb4850f77549a5951621c2e1cccf74432fb717fe03b215502e526a86af494cdc2701549e846f5043cdf0aea7b4d8ef0c1311efbdebd45b2ee787efe99eb383a3cdf5b614151c041e4249817df754ad5e8f43dffa52e28fa3cb682e7e9c1103c1673e3d51d8e82e7884dc3f6a1cd962765c04d2d3af4c46813755292bb9e67c7aa39cf869a4eb222137f728f2d895e60ded03c7e8face1f)))
(br 116
(pk 8 28 0x3aca1da8db3c80c174d8c49d8e29b6a2b63c9ace2d8d9bf6e3ff58ffa71879a1fc6ed2d20b35676d019f62b2dc60e72deb0f925b60b109e7c7fb7de6ac2b3fca47fc67590e15c778ff3ab4de730adbe7f49a521b0f82bdf1737f681f6f87fca1cb930eb386c0bef83b1b688757af29bf93080c8602cbb683ec693668fc1fb2db60375a4da796603f8ed3a52792acea190185c732483d4d07e050337e4b6bec7af21cdffbfce937ca5d5f1cfff2adc1e0aaf4580addef6d0ffa3bcdd5dc0fffda89df6ca26c7a74d3675ca40f07d2949db2e9fd7e694b337)
(br 95
(pk 9 27 0xdd60b0087f9e5b4cf030e692cbdf4a4da358e30c165a62a095a79109a527a483e2d3a565ad15fbf1e565902dad0719f5b16d34df45f9916ebb731c93dd96637027032d775079ce0f8bdd67741127786791195e8ff37d83cdff1adee8191f4e60f8ff93be6fc9e75936598f20bbbadc6e49e0fe39054d86ad87903458c3db3558e397d86845643659aefc55c6e7acc33732cc398dde601869366eadc2b5d2dde8fe44e9b169a2953c86c76d0b42b3445d3d655e55514b6b7aceb16e585a03e62ff94de595e1ef0c0e373452dac775a3fbe00f9d17f63731a0f3a5a0dfd1ee9ace7db48673b34360adf7fb5028bd5b34b66eea6a1e50c89694fda0116d78446c0127df32fd659e9b14cb79677575997be177554701d4c83272d8872cc4acd2dc4f8f26eb536a3b4eb3810388b3434d900bf81d9af485f2692e217f4039793a2cdd12bcd7ada6fdb96c3caf1d1afb26a8b207adb43e596d052d83edf7f8a66da79feb39be1f37c9c2b966bd20f4e5ebac232cda76d07e4b2ce272b4ff65934bc7587c2805beb769d677f442f31383e73af5b58e1f9dd3)
(br 88
(br 179
(pk 8 33 0xdda87f9fef21957bff6b4079bbfb731e62c35a6f26c724b6786ff600e7afe7b0b564adaa3ec575439b886afe3ddf63faea794587329b3fb69fe563cb3fcc2bdb164f71113b6b1cd661a166fbac3f8f030aea702efca6c6b649a1cd53b6d1e7f47de616b4afdd6c7922bcac3f112bc1cdbb736fac1695b485c6afe75dfb1f1856b2cb86bada1c445bda3dcff2ccaf248d66bacd20aa2b6b40d7e01938445e11eb0fd6b35b8ff2d786353763a59ab815d6b70f92cc5ba7)
(br 207
(pk 8 24 0x6988b083f29b0301e075e57ab8a60412e01938f6a78c3e9989a79a0af4cb6a6fde3754dc9df07369b48ff699e8fea7ac817be2b2ee4e174947977a6c0b09efea729b1e7080c25affde00c4fa7a72eec7572a71f80fc0cdfc2f78d621ad9a5a601e9d1605d4ebf7f8d303bd2d2c86aeddddbeee9ef391e9e21f9a9246925f73d7bc3dbe62cd549be5adcc3986e165de6911774ae276987e063536d160600ebfba66e99acc5a21023f8ad9a69698065a1cdb77a6982dbea6f4e1e87e07938b597499dd626969d1605df86dffd649334d3f5edb085d7edf7bcc414b61a1395a3ea787b1e1fcb3)
(pk 9 26 0x1f62b110fcfeb77588f69c0ce4b62bd4e498f9245c94cb311ef947c0c9c7fbd1b814966c5fbdb36d2cc5632ea835f637c3c7a58b5161765cb60fb43a4b514b7f40fdb353558e1e96894cfafd2cf4c1fc0c7a966fb10eb274a495a59492b1d5b47a59757124fc7754d316bed16925b6a02ffa58b9ec357f1bbe5e18896d6e966d3754726fb4d2cc4a0f8e4b7640e8fa7834441f5786e0ff5a3df611df212496d2ceee114b30260f12cc2fbc1f75e98a77e0fc68f934fac3d5e2d4b30301fd60335434ae4e01c78d2966925b07fec35d3a7e7e6d87e1a6e97767964ff5361ef581c2e4967279e9c1fa69c45639e305f1c3d06e36a1e9b99cc3ee9bdfb21a271ecff63478a7ef8d6bc84b0fc1e7f95baa3515e686efeb485a073ff4ef90337237da873b23a85ceb7fafd1ed3b1e48a6af7c8a7d6d0e2503b3659886072eacd18a9b16d97bc16673536d47534e75839cf8eaaf669aed8a62e5935370ac0ed3a48185a3933cbba4e9c530d959bfa1f8e03f1dd61f3ac36a6d7e697f8272d0fc06e20f7cafc1f25d393)))
(pk 9 24 0x573c1fbec5762d3d92ba520f8ad8fcf5796fd78ceffb0c67b5a36d5dd515c7c92e7bf80a5a57f599f1e0e692dd073bd1b9d67f578b56e758fd7a8f6d856146e7a49cb196fb7bcb6b380e5b2527bcc3f00abe9b109fc793d5bb52fdbeaf2f01cc4c3a53894aedcbc307a8e30e1fb9e27227f81f87850b41f8db383769d79a3cc9c7f2f3ad65b9a8ef31ef9706ff4b265ae425b72dac52a4281d470207bfa4207b3c2f8baf01eb3b50d39f5e0fc2a3cdc79939ffa70300f671137ebc7fb715fadef658561aa62d94f6cb302c1a16c95791e7dda86c98d4889f7d1661cb952cb02e4ddd6fcf7afcf4bf6fa68db0b37da89b26a2c05975ff5479ef8fc6a5f85f3c8f9b6043f73c359747885293c9fd1f196d6e5ebdb4ff7fec70fca7bff6399e8b6596844f6d4168fc2d270b00fbce2db1cc75a9b6a65f751ffde923fc9205dff75535d7857cf1e5346a5a8f7fe8f89cf433fef2679fdab1d1f7105b14dc0c1786b5354cf19e7f629b8731ea4d8e2d47de9b68f9cf22da5365cb33cc14967d7a71ef921f19))))))
(br 120
(br 133
(pk 8 29 0x926b59d1e82d6e27635e8775dea63b5192cf7dd6225d3f8f64d07b781c113d8182eff02f537bc777ab7c7a0ea398a4cde2d5083e8fadcff51bcd942e929f0ad310b934ba0351fac9f47e642481508280eff29bae3dff83c442382cf6275b803d73749fb291e8b7a6bed9fff5467909b6de7133c06a96fa8415ff9bc4e938cba37d3effc7f2d657c96d7ef337a69d6c6bf0185a9b334d81e191e9b6bd0a6d9369b27cc60647a9b0505b1c4f2f45b1601911f86f75e307c443223bff05b1cba8f9ffcf)
(pk 9 26 0x7f2c16e982d8dae62e78dcff930ffd3d9a4a9b1793a276ac058f8fa640307d95568f8102c107e6fa0c7cee2842ea6d6ece8793a4709f1dc0c15d6f36307111fca1db1dd7733cdb624501d052cc9b8c6ff347c3b8876e0f410388dc5b607b1f5857dc50e3b1934cf7103a09e8de0d5d47db63baef9437a852cead8e3b9c9e750925c3d9d11c768310d892cfad048a8fb888ccf4a72c6b9137f45adc8669f9b2c28878c463f34c12cb9418f7d69f31b6dfe219d61ccd68f46fa11b81c9f5303428646e83296f0c136d88d974993e271f9d6ff8f029a4132d8a634464f8881d1641a134cf669e31e6dec4071efacff2d04fb5eacf62f071c914158d96fe27c7ed31ebcc2380a096a3e7f9578e629314e3d940c6f33aa7f21e7ae21e090cab3db3ab7109af46679887e35fce3ccab747c9a7acb1c8fe391678ff30f6449a15b60f6ca62cb47db61ebf3fc86933f935162700c7f8c4d0520e5b79ea71ebd31fea331379fcb903c2d087a653ff5ccba63a9fcb7a1379e79655ed98c0cb69bbd))
(br 110
(br 121
(br 195
(pk 9 31 0xa27af588223b3fcdd6bbd3653418d3b90d9e954e5d09f2eafe9b5df147598e679d708bc6ac50a4be294ab8fe5735dd6dcd5943829c62b9953eb749b69755599f2ccca773895cff056d496c527c5e51e579e38f322aad9ec67a27c1e57639fd8e3e0f75c4ff59d6619287673638eb4faade6fec6f39e40cf31154f6dd7289d66573a9c40abbb68b4cf5b847ab09ea6c7a1fd9fa0e08b433e6bf14fabc663e74c727ae08fe606f9288fcd72b97fc438265d2ea92c324535e59a3ecebcca23d49a69e641456e6f788a84a123abc53030d9e63f47c762f26b15f2ebe782d050153c4aa3ace3bd0ef90789ce7d7829c09721cc7570fc65de6060790e3aa8cbabbd3650abc8e0283f5d8fac23b1dd794af05ce94ddb9ae349d87e496772d81e1403ceadc9662e4b71f6b7946b71e826f88f59cc43aacded5544f1864479ffc3a114bf30ff35bc47a6e89e175fc92eb701e2216aa9fe3d00914de0a75088e7f5ff2274ff8bffe613f5cf0d34a79d645051694f3f015b8f5cf36eaae39e665deab7077c95c9ac78f87a4d45adc2797821a303bcd1f29645716e53e50a0abdb903adc3f057c9dc09f14e825367a41dc9fe0fcff3452a6c1e324f9e645898df94dcf9c212381b5)
(br 180
(pk 8 25 0xfdce5ce75b9948c0e690d6415b20f3c03022700fa8a6c2b3a2534b4c46072a87fa6c068365de713a524f9e59d499ce3f16c076862d3704b71f00c3f9663685c71b90359d8ff2127cf6f0fcee00e096d6ec70fc53a1239ea0173c0a3f8209e4eda1ace736d08ee5a6d36d0b9eaf536398d32a9cef926b155ebf34b1a5985b8ea128ab8c3855638295f3f1dd6ed989cc25c877b780aa34d8dee7c5155978ded69067fdc89ce4c4fd4d95cdf947f4a737b4d6e2704b9448e32a7337b6dae11bec9f8373d8f8a32838293f0db9f9d1bd26576740ea6db911d56d4272deb)
(pk 9 26 0x2846a4b3179dd4c143b9d8d73b8d8147e49df92ce09a5ea1dd04d2f5da0569816869b142d492f044f8c47029574d934e70fc4e67b193ea2f902a9a69b7a818557bd9e6a98782696831955a6d6c5363f79da6b7568def203fa94d852141fd3c1f94dfaa7e29b0353c6c070d65375ea6288a7427728426e9a9b0fdea069f284a182ae1bc280c5527c14e395e1fb9c35d7227956e65e250fd8d652bf32a89a435c0e4f00d357700f8943a69480b9544d75d7dafc6ab489e629376c7f10e6a695f8538a2a3050a4a3413746b4d9bc82fec7c654e073d701d58df952901187834feb00ca2a15b82947c4a3d2996c43f25095c5530e3b87ef929b3ac56381c4728ed0a26963a0e08ee6bbd49fadca2ab2538c6a9449fa6b2b60ca9c8fd6413d0ee63f55193e210fca229d36691eb9cc64a7ac7cb6da7a809876d1dadc770fd040e2b5a446835185450f)))
(br 123
(pk 7 23 0x11f2bebcec2ceeae47d3473e50ee0423d3605d4e57a2942cbae966f929b1f99e2be3117c8596e1edf1d47709b8eaccf6b93e11d147a02cacba4faccaeb0a07869751f63f331e9b6c47daaa15794d84b8884b6758ade03)
(br 105
(pk 7 24 0xc72be9a652594350409ef495c761b9952ee22874e4ca1cb8796eff0f58a6ee5b9124e9e22e74350505e77aa2c76eb4c81a977caa56ee2dc927465d5dcde3f496a75938f26bf66e63e8f)
(br 111
(br 84
(pk 0 0 0x0)
(br 161
(pk 5 14 0x343fda9ebcc446a4ac826ab675e7be74b23fce1ad3b87f1f13ba2e2a1)
(br 162
(pk 7 28 0x23819823d6120b28eaffd147a73a4c36076113d53bfd1e06d967806ce0d8b7bc2c8d1f8e73d4f9a290f429c3ac27c1b26a9e7ec27de48c79008df320d48340d6f8799f65167d8c8ec0f5303f69bfd62f0699e7929a7c464713e228147bee49b9847b2daaf368565d674901d7244416db2ca232997273bd567a16a5593873)
(pk 9 33 0xde9a27fecdbe6db07f1f73cfbaf69883af59c7703bde02159727ea3877e786c13dcf53798a603242d8b19de7b1c3f12a8e7fc9814ec24cee6f654c96807bfe3b7bd67a5caf010fd3e0393f0d8eca61e02d7e11a44c04f43bd48898d0c8845e94a3e8b13f247a2d1daa5a66aa9ea387e3b91c1fa827f9bc360aa91dd17f60107b288e4fb4dcf0db7292f0d9749fa8a6020f46a4b3ac70d9aaa793987a972094c648bcb9beff2c8fc82cbb29dc4dfb16409ba3b65cd5419fe659369fa804b408e36088c410fdf41a9754a2c5392fb7a8b48b3bb9e1b071aa2b46850a69fd1fac19f2d37bdeeffb7d32f36cd9d079fe3d4d63b1a0d0a23b4f681f87894a6a3b2e7dbad35b980e7759c1a04535cbcc1bb42d6d0797253df172877d78046f1f8508e6f673dc916a0ab07223f7dcb310426c23b5565245e233ba64facce7c3d844aa38375e2983e4c590fb3becd0e14ff6a6d738476d37b72cb94c8847132fbb2ca22e261a4f44de64d55efa2d970cb725337a7c153b9f6a61825c36cb94c4f89693ca9df6837f9bc3987889cedca8e0bd60ced8d5d3a115a0eed542da83531d8a6115aef8eeca3b1af5d79e64e1e9279f1f058323987eab8f))))
(pk 9 27 0x187d4a64d496871db7e9b499b7e413ebd7765c5a27e85a942078fd74e7052ebe444a6696745e1ed0e5bc994b5f8b5be0293d651b1c212659fd90b5c5aa0a5ff1e9df2ee32687a16a1f29b5de3e45ad46f83f43edaf96acba4a843c13c2873628d6ad1601498b5160b1fbfc6873adbe7587d421e2dfadb9bce2d0c972a16748b5238df0558987c3c7ac7348265365d422d2ef27c3543e07f7c13738739fdbecfc0f9545e13da9a45a09ddd2cc3ff783b05df03ff25d3e54dfa80a059e6f91c225a07c4686ce759387c916261eddc279bc0b4209e89a970b36fcc80403779250806dd5292f93d25755bfc216fb2b8a8516929f6a275b164ab1f9778de1f2bf179916ba3579d49ba0595f5c6b9437dbb2a5989c4f03e2d191abae480fb707dbe922551db5e6470e76a0f9be1f422d83c1f0b4f)))))
(br 106
(pk 7 26 0xdf50b6a0abc1e8d7ab7da8d72bec57a8af4289dcb07d6c2754dad96995641feebcdb33bb9d039d79d10a3d6e4bbb5169554e2aea7bcdd6cb5eb78ae9678f8c578b45b28dbbedbe574b30fd966f6395fdd79e3658f8b6a193656fa3fc47565bac5a0b37da8eef324fba194d6696d98bc04472331c932ed93e03)
(br 105
(br 175
(pk 7 26 0x352eed5b949828ac933db7b1dae89a48b3562b3a42bbb9e443829287a26f28f1e6435e23f33c6f7445cab2e8f42f4fd31bfcc6f1a3cdbd3227168f5cf49ee9bee795e3e69913996d89c995734f3aa7aef94558afbad373c730d421dbf1cff6daee1f93a94bff3faca3f96fb41)
(br 180
(pk 9 27 0x12cda65651b4ce794653643716e7ba56ce621e4cba5e81da67a5b4439751f1c9382e1e8a65030d7287f8e269a9872876736d1db1c0eee80eacbd4e81ef3c5e9effc13cd36a59e4ca327187a7becafe782d36da028e63f53c3d51f3ceeb6f9f07edf29b2f2cc03f337ebcfedb94fe22def74cd3136f416e37707a06daaf6fbcd7775b8a8f5c54e06c71379effd6edad3712705b4db7c1eafb3e7463deb4f723bb8e6a2e5b86a74eea4df6c7a16f03d94dd5b1fba56e7a9e158b83c7250e9bff2743fb2352dcd7f3e50cb3717d92cc0dbc0e1ec3ff34959571aaeefe18bac4e5d350509c7e51f3d293cbff09d5e9b4b353c0e73f1ca32be9bb715ec956fe0d05f30bc1035de95f9d054a56edf3c82aa95f595c159351371bd4905f9f07e7a4ed19e183bcca341967269e414b399140e43aacba9ba252e81ef3a5cde81d6737ab857b692f3d30d2ef47bda0ffff2bf9e1751)
(br 179
(pk 6 16 0xc6ab76faf29b5b9a94ebc3cac7fa7e0dbf0c387ab96fb45707659fef58e57cb329fe62d)
(br 89
(pk 4 10 0x15f6cde2ceac91414cfeeb2c930365)
(br 190
(pk 9 38 0x142df5f8af04b2b6bf6033d2695e1435b7cfd29548baadcc933b37fe5d3fb1e851f0b815a4933f85f35b43bdf146c799128e649d9c99ca00399d7df27e6be6b1c2e5b6d6cc1c15f582e743d35f5298af51bff12b694cd2cebd5c567a6d8e7f6f266fc63ccbad9f934ba173501a4c7fdd07f966f85d5f7650f227a4c7b96d9adf7c98eab159e546c534332786935915f133c6cc294c76bf5b59a5b7c9977d9f8fef5c5249f14509d2b655362137e75a9b305e4f2edc7f2749d305d991da84ff0bacabedc4e1afb267ba92ae025a1b899e4e9ab6e5b146c406949e684a361c3575a1ee46fd0e23086dcdbb896def5086a3e532b0abd3caa10a6776946a6c865b29b6ab9b3af2bdfe75839fef40efadb6ca1b7acd7cbd5167965c4e072ac28c290eb705257a6dace60f5c406fb2b6d1f9296787302bd32eb2debedeab76f47d32ffc2edf51)
(pk 7 25 0xb685ad36457c86c3fb386d9aaf6d2ddfef568754a4e9946644ee21753c0a57cd629ab89ac40edb7a07fa7dff07f8e2f42b8cb333d9600f8fdd1cc537dd51d6703a0dea272e94c2ead79e8f87e1aabdbef41a96dea286fbdca16e3be46b9a0e58ecdbdcb05acba6e644595f423b59df2a6cc44ecd65afedc2d08e855e6a9fe07bd49d313a53f1e598deaf5193))))))
(br 119
(pk 0 0 0x0)
(br 85
(pk 7 41 0x923fa2e54427807f6bb8079d209a527bd59a2dbd2e87fc7b518a3ae62d1cb6aec528b726fca2d6bbed06ffd772d84f5587fcba3da8de65600d5e59914751eb886281ab8e5ffaac7a456fd3c1749fcadca8c7b1a93d772dbcc8a3deeaa401bbaaeffdf724655728bcf8731eb35f62d0b00f6c6f0a3ff035197529799149f05aa47ae292d56e288b916587e7f7cb9e99)
(br 195
(pk 8 41 0x536eb6f84ff7526ce8280a59a9b9ac434ff580865eaa12e59d477a081db425a6c8e177c77e871fd34dc9e5a1db54d93739803bd3e0a2e190d9d1be029fdcb7847f37fe79b70c0442dcc9aa5c32cbd9284ee067597a9f7fe3bd3c35a0f2181d6626169dce93cd77a9e1ca7c3b858c516819d3dd5185ca7d4f6745a4d35eb714b3572ce3b0e6eeb7cc39d243039fd4635b64165b53ca9dbe071dd4f496390c95c1601f74fe5b51a7fce5ea0cfef32688effd64b64e3badcc09ed77c72e2a137d779be770c85df8b7a1cc0d2ccf30b1ad3eacd7b708f2489ddcba13eae73aee4d7991525beb75975a883e6785c225308e6a352d33d772ee53f8aea305bd79f1e86a1cd65f2f3ebb9748a4a59bde7f80f597ab6175fadf1c3f73d9699)
(br 116
(pk 6 20 0x6e9b66baf421f88e2d75828ac4e8b059fcde284ff658edc87a148369a1eb0c6aba2dc5baf2ba2353fd645af957ace5de3dc9d31ddf6cb)
(br 95
(br 112
(pk 8 31 0x50f9c3598f647722cfc234659432b417ad48f42514b362497965e9ab1cbcd30189cd57759d01144ec51536d0f03ebd59c1e4a7f81c44c8e2503aee4f89ca22f5ed365c8943f44e835184ab389caadcd470b9741f22a127d6e5ef1490597bb6c74b3658ef046a92f3411db4a6430383c4e2f51aee0fadf7df6115080da9446a03bd65a7315e3bc9673bcc83060f939b2d8e00c1f22d59a21bcecd41536cba1cb964c535bd11c4efb0197403210efbe0f8770b492dfbabb89cd4407ac0341775060e40c216a73a8dd6171dc1f494b35cc96797058474c272f36d0a2c21b72d05150c4c6b465477107d465d0bb6c8adc51966bb987ff86a4423ae3b82cd54b321b7d7745bed249a23b2ddd5b)
(pk 8 36 0x2303a599ce431dc9afb1382ddd14c2323e29040b68d49afba6c2840715f5998a0ecebbadcb50589f7cbd2f714dfc410fd61369fa786a4700ef8efe60382a85c59d05b1dd6eed59d6a282c3fb79cede6cfc144a2d04dea2f3485ae7208100d3696611dd6a79e8d4e5970e6e2510589ec81942197daf76c1f5dcba17227754d99ed72ec95b80fb57154e137427f798437e99e172965b86e912ef056fdf37dfe6ff4556d716ed4a1931e86a1f738e721ed828ffe2758b73a69284bd53847f32bd14a58ebb7027f69b005a888e70f79afd2e4a5873cbd9138b36e52e9e31f6ef4315ff5cdee89340e692967389c05bedc818cb23c92272cc27dac5856a3a65e82843ea6c27d95ee9b51dc47416fbba515b))
(pk 6 17 0x4950a8e0ab73494215e488408f4fe47239e87e30fd6ceb34daba1133a42a6de3780968d7720c83591ec856ff0de49dfeb5085d316461dbc470f168888ca67fb9f26fb41))))))))))))
(br 159
(br 125
(br 200
(br 162
(pk 8 21 0x4115f37549f0aa7439c6d3b4c4e8189f993ccdc7740f1e30e2bb3ae41d5eb540eaef1f64eee298cf315deeb8a3bd2b94532c64d699a63a578a89517675901d640f2845c62dcaf75a66d1d69d7751ac8dcf35127cf64113e26efdb36fb1516ca1ac2ba732af9af8c44f7f5dd86e2b1cf8bd8a5b2746ec68fbd4ab4d651e22a7daed397e497e16caf9b15bec22b0cba28f97eae63e24e8f43a2763d4645a898eee3f)
(pk 9 30 0x2f7287e0199fde88dd103b2f59ef3d54db8fc688594d2b3afd1d9ce5b453280f896f1f04fd6b72ebcd9545465e85d7af18d7eb0379a8d1f2d85f6e3b825fa9eb736deb54232507e2987ffd0d6a78ed673df6f473cc07033af2a8db49d33ccd99591b8ecee7990c8f00de6ca4d8dd054db4db8a6add8ae412983946c7d6b2da7391490a25bcd01e9824ee8a606a38dd8d24dd07e77592b351b6ef8a5b7d7ec40d6565fb6aad95d547a67342b1533729baa335a625f698ab9b56e07a38a67a3cca80d32a31ba3e3f048e97e2a2ba3ee94901aa722badaef7927add7e77633ad6ef3ee8d7b718cf6a3652e8ee1afac8a15bf3fa3aa9ceb2347acf7a00fba15d9d254f1115139d2289dda65b09c777cee9ed79ae2adf0c88d32cad34904e9c418889cad76da5f8258ad3bd445b4e7b729b5d16cb8eebb9757ad35f))
(br 210
(pk 9 32 0x7980acdf78064e8b5dcb704afd5f6e4fcd2434d6da6d830249f7cb604e5c698b2fea734eeebe66b4cb673b8754e5e3a4f914fa47e32fdef65d0627612d9a49f70ec5bd34ca8d334b7d6e12d7b9d2dc949f2b69b2f75c17c7a4934badf63eb03b4f0cb15062b29fbedaaf2ef4d89cbbbf812a6c0cdf2a0e8f7ac2e0beb8f675a7cbfb3dd37cee370fc456f89a170af28e8f5646e32e9b9265f54a6d3e5f07477e1ccb0929b0ac7477af6982b1d1dda6fea2d4d93e1a3d5b87fd62ebbb8e645b6f8ee992ea14f154dde98b1f31fcd1e7dd7b8d7e655962aa51ebd1dcfaf3031be7dcabbbcd7e32373283ad393d77798658cfac55f8b80e7d6f8ee8f5f8de8d5c2ba3c2e63e1c573b8dd8a1599a3e4f8fc57f30eedfca5f15c2a3fa6c47c7e1ce34e9771ed068b65c444ee1c24c65d5dc9f2de9a48f3629a42e7b1e6e9187c4abaa152b0ae5199778f0248653536fe97dd51d95d6eb389c668f5d4049752e9a767132263d818a6f7da61fd4e3a5f89c9f1dc8a03eb51)
(br 180
(pk 8 28 0x57565d0fdd6f3bd1dd1f00f2803795eb0b4387e331d3af4e1de4b5c33a798fce0e9b9e6bd3ea4a7c036bbcc8ac65dd3309e6c31dc8a2e63b217af4c23a371ddea6f819519a7dcac51e60db86da3a6bde7611dc3f7aab83f03bbf6763975763339f654965c3fa6deaa38294cbe74b1ea0cba6917b28cc5cebef4a6cdc0b4f69c0335c7e1d651ebba1749eb13f6e41be869bd5b056adc5952546170a958df18d2a6d8eeb636876bd91f453bd2dace5e8878ebcc501d365d29bf33afd55e081dca0ac9a540c6e4e9874cbeb227ccd2425c63d51)
(br 205
(pk 8 30 0x3095e4cdf945670387e3d69d776e03b483ff53548b35d7577266bcc594c30c99406314a8dd7e3369d8f5dea39bd0ea4f58835e764cb0b4e792ebf96e55968f492f63e52c2a3a73e03aef18ec61f78fc0fd878b007b65397eb704fea88823f20de98b2ca2b71dfa97e99492881d29fac625e83a3ece8756728b3fafa6c65b7798f5c49d490eaf7871fd39d45a701abd94b7a62ed53dfb35857747c07dcc76fe98dd63f51c4e8370e32dee9da65b2f20be96e00d7ef569c2eb3aea33747292e1d3251eb5d9dc7869f636d5dd76d32df4e273e97e67c4e2f5b638ec35bd59a3baf97aceaaca2738dcb67d6309)
(pk 9 33 0x3cc26f49d1baacba17659fdae149f155931f580ca9c740b1f17defc2f38c7949cf797f68beab04b497a73a0d76e1c9f559a5f47397fd4308557fbdeaeb22e99942fbd79a8d857eae1f88a0365b5c032b593e9fc546edaaf2b9dcab22af7341f806bf55b2a4b066f51ff79cfa0c5e07e39852ffac76c6318fd743b07f4df9cc6eb05419cfabddd47c76695fa297b9a3480a55a7675066da78ec640c819ece7d24a5f194f49155d29bbf1163e1759d717b06f3a4b34ef04774328fbaca91f29beeb9cfacb49048eef7806ae1d993cc2b41262abe1536926f82a49eee88eaf4673a6f28bfb71dae8feadcaed72e89c9b866457619a70566afd7652eba928fa4f1db7e0869c969b0eb144ebb66a4f1da3e53275c4a29209f38bd573df4d93e0967c41bd27532b292cd450e9572f9dc09f8d06c29ac5e3d711dc834da3e530af9a075368327d1f511453a0ee4fdeb0b350653591eb8eb98c5dbd2b94d4b9443af327eac3bca4cfc9c1d6163df1f80a4359da75bfbd0673ef389d5e5d6bb1b291533a63120d7b35a77d5b)))))
(br 180
(br 115
(br 179
(pk 7 20 0xaf093d5dd2c6e7f11f4becdc731cf4cb7a418fffa1ee7e67ee7f5864343ffb3ed5cdb191060728dcc6fe0ff35a1d8e7df3c5cc774f00b2e5cea73ec24c65357895e7c7510b09897d538f773df4798fef4a6fac9215d36540c01337196cad85062553da1c0e142ba7)
(br 157
(pk 5 11 0x1544045aa6c0366b196df4340384ab36f371c83eb36c64052534f265161798095)
(br 223
(pk 7 22 0x3894f0bd4d4d8528fecd3c734c0c0276536359b62a1ab72d927de8ec2e61be44dc7fd36c06921ad5cfb7c8ea3753756c5fe85c543209491186b9302b5e040206f96288d8e5617f597a7f7cbac2ec62317f3d672bd6e73894b6daf915019a463be49eb0949d8e21bac06fb2ba48ab39e6a898e34e37d3ac03930104acfa7)
(pk 9 23 0x9c830ac7d337c0c5fa6d6e09ab1f64b36ca97bd6618fa75de80c55e65eddca6cacdfc7ca038c5d2ae32de986576cd8c5fdb0c8293637c0f9e1a7c5fcae3eaf72b1a4d19d605daa232f5a9b73c33dd1dd0195f934dcf2b812323fd18542997adf34f00803025114719ceeeef8760973ca6c274b6e6cfd247aee8063bab3937e8c012dc71447628e5eb31c3bebb73ad4dace836e601ee851880c15f46231af2acb77d7eb731ee739cfb9ebd31f740cdfc504fbf9a15c9e1689c2457c70e7271df5927b1c047a510efaedc0214b749e5bafbede97f637f29be16d36637d339ab8a8254f37fe4760601f3d4614ead262fe50c8edbf8e31511477ac501d9751775a7eb0e47f47d258c7613f75cf033e9e1db8f473e3a8c57a88edddebfb0080507a6090a5eb6df6170531150c832e963b0262e226c5b5d57653646cd0085188a614bc2d191ff680677a61f425f78e048bf4def807d37d82b694de5eb34c2e2aa20482ec347c723fde98f8df74629bdf0240f74a6c4666ea0732d3d9cc07cd63ab8dfd3774fa5b2b9867dd1af42e371534d442b8f9e9aa29))))
(br 133
(br 114
(pk 6 33 0x7d914f63d3a43984fd6fb81a8d8a2f5b9756387e2bf1799862b90e2bed828eebb9ce3a8bfcf7c8e404a9d3e6d8c8af246617)
(br 111
(pk 8 21 0x53f887b2b6737dd297f4de1bb4760137d36537565493a10aed94f284aa522b6280ab8c74d8f7042aab6d0720a9b75a84276f30e8304bf9134f84e1f8294c8602bb6293ef91df1c32418af3b10c047e2753ca7f594defbe5423bb798ee2830398b89752e75aa70ced8fb2d5086be48aeb7f24c055e831281f722984a7cdc2b24a6cfeb38eec6a105492ac0e9cfb69cdf2b62a4808e4323b93ebe1f7be3b5fae3fd497373bd033d634bd1cbacf41a9ac05ce3795f1a4e5)
(pk 9 26 0x7d8fb27f6ca9dbe138e63a698fe62773ccb9dc8a6de53ec871beacba4135a275ba85fd1dab8374d0573d56d3beca9cf2b9348a3d19829f62dfac287e2f3ec647ade39115fd7d87fe61ddad195bdfd67285d663e5d399589f71f7def4f35eeb80929f1f37138f5aedf0d6522bedcf54fc40515f1f7da84c7f954e638bc7775de9e6ba3b6f2f47b56e269f7cdce28a82ba8452b6f3f85d6e274195e7bd65e97a4904dea33f8af89c42426ca7a3e71af6f493718a856eaf15d597b95a76b8de55d0a084f6bb2996f483f749577a9f635dbe8595071c73adc762f493af2a3ee2530e6ab19a9b31c24feb385c55a70b8cdf5b9889d7c0df6e098f2aced71c9676535d437aae638cd95ae74b1d58fb83cf3adb6b3b89e857fe813ed8d6e3d59c7771509197cbd35f1e9cc68216262ba9b2bc3f016fadd5389cfbeb1dc34aede22a7c722bf3c5637951d66ecfd53da1d7e8ed6715b9ea9e097dae75)))
(br 121
(br 111
(pk 9 24 0x1953eb39a604e7d8efb1bd4d938a2773e85df94fa7a7df9c654fb4dfc1dd976f3ede91f9f662ede787a02ffd8e19229ecd7658f9947f28bd29379c14de12138095d4cce6e78f337a79279bd3e6532e2b34fa4e653b832be27c0e7b15f1c7fede571c97fec9d15d589f1f44e3bbac83941ff9d5b1c43e9c098fa797a90dd7944da14179c3f6194d8390674e9b0fd25b1ead53893a6d04565374b8f514823dd26a950abda69f24faca6d072e3e973a6f68ac9f94da19e4a6dd22d1ffd367b27d8e0524f68fc1adaa1d36f14d95a8839daae411eb0c1bb91fc1bae9d14de5d567f674eb0721e5004687ea10d60d7cb345aa11287fae6b9eefb28a26b3aa72af2a980e7fe4d1caedb9bedf34d93edadc93b1f2a2997c4e2f93afa3ea6a0c34af9bd97090e545b44de783d93a0fac37be8b54775904fb0663e69443d85275b47edcb2e3)
(br 119
(pk 5 14 0x29b1536150a2f0fdb6de3ed18248a8fa0d6e5f)
(br 90
(pk 8 24 0x29b7bd5475b915f61175f198df6335d5dbcc0e5dade08a6eb51177286f13a9aec0e2ae7bf8de3d9e9cfa30de6e2f6d8e43f546bb73c578a1dc3fe3628f5b682cdb701169f4438af723785b1bb7db8eea9d7614f961d38a60a4379c5652ede3ee35dda732ed8dea266938abd7509506595ff4c55e989cc6340ebb6293e3373c771eb4ebe3342bec6e53dbd84f39dc3bab877da3d0df4e3f)
(pk 9 27 0xffea75d2a721dbc1aa149f946dc666287ec9fe89538c953ed943a67db19534cf39a7189c6b53e6195d44af41bcf4bb4e1b976d35d0fd07fb6832898d4cc33ef688641a6ca83f5365304865e6c522986dabb974fe02792b07edb3969bca8dea190d6f3e1fbce7f1b8bb629a72e1fc11ecba65450d2a2a149e7f41fb03ffb3ec9f190617acd7633e9e9071f1f44e1503a72fc4d5650b5cae453ebec2d8fc65da43542739442e1b78d3f7d66ba9e3d93ebbb2e5b2f36cf40953604297f64e0685d336df4dc2a7d509bc6eaba8c4e3d28bed880a6ed087e31271585713118d98ffeca193c83f73687ed24165cf4349ebe8273d698d69f19046e378fcf2fb85547cccb95c7d8129a0c2bce3e9a7f4e731b9ed6be4d2db69edc75d781df659d443f4d9ed47c056ed3824be77))))
(pk 9 31 0x388ea4d38e35749052faa71c9140c323f5eab3f8295c0fd9567655065d527b1b2e631869b54e4f9fd8e3765629375cc339cbefa15f9030af6fd675a3e2e53612153d5179e634e9f3a7590628ac2e28349ed3ba2042b7e8545cc300ee1bce0a815b2fe982bf1048ac66a9c7a4d15f18e5a6a2ca89869f6a6c0c2e0ac75969fcc00ea7d327457c652de6f9758eedf28becbfb60544a061a7d032bbec7b8e4de2b3f9ed659d17add772ee341b9e3720ef893032e8ac663b3faa7675658ee720e9cb6020d3ea086b29b3a835bbeda751d659b847d37b0a74030d5b9dd466d10e9b75ac87bb158e61aecae93c0ccddf1bc0a0d44128569dd64e8b8fc152eb154633d310da506c60e55c9a8cdebbb34c302ae88c7e92ca0515b71f406934eb72a387abe31a08fcc3b2633b05514eedf00facd7798eea397c07cf31b6c61e579a4be4e7275c49f1db7dd63b8b85b7d4151c776d8fb8d5db4093cc0e3f1b96c5ef957b7cbadb1f083c63f2eb6ac9055c0a125f6575b6d6ff74f))))
(br 120
(br 205
(pk 8 34 0x247596ec4360935c41a06921d73c72759874fbff198e5b673e27c0ceb2ac77a5edbb9e5d208e97ea1b39072c2a1d6bcc85f7747eec821d7d2649cbb01493ea3eb675e9943c3862049f39c037a376318cc9a6fa036590d9d09e4d42825a3eb7d363aeefd404808e94de59bd7a27fbab77c96e1bcfadbb7e1e84a101bba43011d8b6edea275f0437bcb48fa111bd44ecb75848ed56253aeee0ccb1f8035f47d3a17dc54282125cb0a4bad7677)
(br 185
(pk 8 33 0x3f18eff84fa8fba2826199f1ba64ded76500b1cbab70fc6fb7cb19b15ff9fccfb438aaac5547c39c6377bd84c70263978ba3a140ac70161bb04a174c8f32c2aef2804debe29c1996c73129b29e57dbd0e7e11d2e8e58d057f245fa153af929b3e8bf4bd8f6e5d714941946c57982af8130533421d1374797406f5065f4c85cc5760773dc524fa7702b4cc506cb2f986f949549bd0542d7df)
(br 119
(pk 4 8 0x1f404263e636f49ef950b6c3f)
(br 70
(pk 7 24 0x61c55ffb14359bc93d31bd72633718987330bcc726020e01e1c19cba6cd70155b4c2e37639bcc73a07505893ed30fd96bb251bd962ac6463b8023424d5418541dc679b18f3961d094abaef4c7ff8dfc46f536f78f5561cdd6e26e152e9c43f6fd30a2aeeceb070b9aa2347a0d8e3bed854bd0777dd550a3ef7b1a094d8fcffd3e7d1dead8e8373c4da3c46e1c0c0999)
(br 195
(pk 9 30 0x2a3f024030096e98ecc76e65aec7e0fe096ebbe781402121fadcd2e7aec9bb31cf938bfc6fa3a23d2594550397c0c1213d6e6f8f8d3022d1bb5cd21715379f58df747d7ecb771e68b1d1b8a8bd26e1d326f39f3eaff08038b5fadce7c0a40867acd3f934e847731df9758fe6330b8dd1f4790cf32ad7076ee4fa0c5a2739e374150f442a3f4c98c15bc09c2379dc92049df29aee7f598ea7099d7c65f650c8e49f3de047749048180601f5fcf74415b8089c775f21aadeabb7587e5585ede37c10fc0e79b5f3a698101d3f18cb57c5da9308efc3807f201b18de9f2e89d968f009183a5fd67584f414d1bc7735d96843f7d5334dc39aa9327e90c42bb1b94282bb5bb1a3134ca5dcb75d30240e2d1e3d47cd3635d00facc3ae79a8cd7ca8fc73de030441c11f8bfe5b96e5de7a169dfcd85045e2eeb9f45dc632db9fd84fa2aabd335fac5d70e3f6f0a2ae8526ce89d1e5d5bbcef56587e79e09342102416f13787329944f3780a090facceaec0567310380494862ec147dae5df596f42c2169bbd)
(pk 8 22 0x5dc1bd0e8864fef9bcb3b8db8aa7397693d65d97a434137b9f17894bdb74a72a00fc8845512bd49c2f5fb6669109cef5073ba278fd3609e9b2d6387e3ba0c6f9bda1fe57ab716e3b7e0a44a00a2c757eb3968bb8b5ba19d706631e9bc128359ca5d091e032f5bcee0482ae9048e9174dadc09a1284f728098f775d6c50f4126ee78776f1ec6f2a75ef8325d924d68622c7e835be30a8b82e43758a8ec15308b9ac4f06b72de9b0293b91f76be1682a0fe65dc94c9bdf2a16394daf85c3f775063be1))))))
(br 185
(br 115
(pk 9 24 0x37defda49ef87ef917a648ca68259c5e1f45f8d89cfb3427df1d87f7e1524ca3c524bfa33a40532ca26fd9c9bfd1388cc237f15496197e6379d7e7e38ab8ae2851236fb2bfba60aed3af43739b98bda602ca3ddbe5a29bf90fc5a2f6980a6504bf2fa0b3dd1651a67e7bc680a65be2366947096e0b6ad46a397c5ecfcfa358c863d2de085ae728be433af11b36f45590f4d6e3b2644fbe821698f3c237d1e97eda3f2fd8a1fadc0ebb13a8edf0d0937dcf8e04946c74c95b4ca63374f2e598eca63aad954dbcce461ae9242ecaa2bf3ed96f41f906fd762367eceaf45e512fe315b5e5e951fd047ffb29b29ba2a5117f18a23f18dc4755130d8ecb53cbf7e636d6397ef479aec37df24ac2a2b4c80abdf6ca925f61dc8dcc7636d1e6c5bd59d445f5d39f0ae51d996dc5ef9f4e628b2f45be0ad51f7a9ecb2e934feaf0aeae487e61e985)
(br 105
(pk 8 26 0x5799fb42a2d70fbe20509028fd44725beb8c79e5f8f23f323759139a6b2e21be8fba60fca16fa78457d4ca4c5e82cfd7757bd428f8d021b1edfedef39c4ecba8bd4351f5732e092b89c3f5fbef2c1fb6e3aa50c350429d0dbb9e09354e7038aaaf09e9b29b3d29b2de0b4d9e13b1ccf89b3f36fa82307efb4359d9ab7513f83fc747b5c9d226435d13bb4a6c67fdb6a2794c721b6c10bc4efbcc56e6faf2f853ec1542da4e968eaffe4e9fcb7ca6774cbf965ba09a60a57d5efb7a28a84da9a33cf55e2ee5a4afdeadf71f9)
(pk 9 37 0x6fb779f55a0a263d8753cf1ccf511783f4d3cf891e7616ef3ff65fdb9a6f5e18693526752df1dbcf3e26794d877510519a2815e92eefb8f29b3b31c553e2970a05fba7851f341a9e3b7173c245e6d53794af7f55cdccafa07b6e6eb1d53a3ef3e4d17bedbf2ce2f393cc2c747aa741be54245df32c569d0ce9751f015366f7afe33a934eb1cfe3b33c5e5d7165390a163988542e5378ba752bb2cfa4d1cde86e3f297bb8afc49dd311f7d07bb5048a9ac3f6e4d226b0fc287315bb96743ab79f41f9dc02a6d4cd26e6e43542af73cfa2a69cfc691130a63b92f11e8a26a8c7b15a8ecd6fc7142da2aa8273ebc37feb342a45a6d46b3c987f0a6f73d1e2351c9f53683169f45e1de4c242295d31f4a3a6c2a1728e931dbd46ab47b2bd55ef42fae798ae05becb179149d9216ea9ca915242a777cc7c6f53794121a7d0ae98e597325f38d9)))
(br 115
(br 195
(br 116
(pk 6 24 0xd56727f1197c1f958064d16848fa03c72fdba820acf621c0dc39f59bef3d2cb5b934f46692d982bcdf9c61900c39bf7cd4e417c8b5b4279ce19744faa9c3f8f9f2048bca2161)
(br 88
(pk 8 19 0x275e93ff4bbdfb0829c273d9fd1d9524bfbd04830eebe9e33eecbf31ff5f439cd0faa6bd415df3f1756131c130d3cfa5781175bb9a79a92fc4ceb3577f262afcbfbdeb2ee3775b18137a2a3f856e537157163d329b79e10e6fcf3178fc0304e2563ff54280aa6c07de63eb31ff4ae138f692c56f3e5d58e73b8e9864eb1efe43f23df42b2a633eb35643f57b1595a64d53cec69f9a3e67c903)
(pk 9 29 0xa7808bc76532e89d6ecb47dc4dd0ae3b19e1684baa6eb895c9a3b19159ef2b7e04bba8339f5e95ddd404dd3554e65ef58bcda3f0af2d1f82049362c03d13a3a60497aa6d046e04f3f795dcf29baf1d87e2fdb96e128ff189cc6fa5eb497a837669e69d1eba3030fef67e568b59a320aaf45976a69acafee95c8212831efa6c7fe63b3e8dd2f39f08c6f7b34bbeb3cdd77f052404c753a9b39c127bc337ad3309a604e40c048109bf362b1c0c4ecb9f414e01f54cb1566ecce7c2d093ce98bd6e3b0af5806f49258255c038f80303dd026fd3adce0dc66754679cce1c2bad8e7d1c9774c0362badff9f55c798f34cdc8517bff2a62a3e371c95dbb7a1c958bd2b2f425b9bfa6e8ee0e514df455ebf219a476b703b6b34a66e8f5845f9c8ace8e99cfc23c8f47919f4d81425cf26f98baf1193671f1fda77acabe05c605651680a3ebd34b4d9a3715632bbace956ddc668d6d36b38f6c6bb5ff9)))
(pk 9 25 0x6d74bce1f824a615f27ab918dca35371e6fc1155d8bef334c432d0ba8c99da6daf73c7a9a6dd937e3cdb242dc6699a6f45ff9314c5a6d472f85e7ae8b2be5329239679b4df4dbb628669610147cae1f93f504e7cda11a64b547fe98714d8a8c0e2f5d86b1d8a6138e3a474918478e69af8ecead9f3463492bd4d9538a4fd8543ba6d3451db0ae642bf20494dd7add5c2d5de395f4f62cdbf15f073f1bf1f7bcd247c5d47e53cd1515d8c54f6628f669412b0a75e695665f3137cfbda2a3d8ae0e692f985be7234e525386b53a6c1ed2588ca61ad6734d365fd31043f21d3631954c4d551c0e53da1ace7419a4690fce70d6059a7a66a9b251be4ecb8268b4961fbce3d2183fc26941a0b3fbb04aafc6df1bacb1432c73ee4f3c13af848a6e2c8379d9a0734808138413f789ce967399acb808d631af9d2c121ad5389f9e5e997ce4b90682ae1197cd2c22adbd30fca6f7c7390c438229d3631fbd7c27096532e99881ffa5a06651763581a8e8b418bd9f8511ac86a629e69a4994596a08abc6928f5d4c5a306b5196e8b6fd36a78b6fc15bb00d79d91ea6f6caf29aed061de6b4394d94c9c3d2d53c6553d064351c6b096d23eb))
(br 121
(pk 9 29 0x1bc6f31ccf2e8fc1263b755602333f934daee88755a4d1e1eb3d067f048c8ee479c3f30ba2a331f31d3e570674c13fac7f508a87e771fc25d6e7a9b2b8ffc654b9532f1f8274477f79e77fe9f5dca793514eba806dc020afa269e80e0b9d03fa7be542c2d99298253dff1d263f8a9d31e50e328c052a049ddeb04fac71e9d6baa4d8e261e70a8327d1ece89e749f5eac70cc0b3c2a536092bb1c3f824f8120a193bb3a935dc3d52edfe7ae208dcd4e15265d56e6f2be3ea6c2acf3727ac653f1f5cbc73fccdec7698be4b29e0aa9e99e91ea8d772e9c39d615bca31531f875700a8df46b337a7c82073eb1f14f5bb1469493e5deb37b15259f47a93af15cee0ca9ec5139f4ae4f9bd4daec272904a9c128b52e2755b4cfb8a69e745782b6ef41ba2023bc14d2ea6e64b498a5f4fcc053fa4b823f34f1c4f9e821e3bc4e4f824fa22d59fcd73e865b778f4a9d374535e627f72de1bd1597674f48257653756c71178733c0e7f3d98a1f715bd8e3db72f3064f63e55a9b13bff3ebcf9e7987f1e0fc8fa6e303)
(pk 8 27 0x1d72408aafd158edcdef198936f04bfa67e508a07c4048c85e8b1f3afe430a9c7c12457bbc14ecaf3f99fd33db9d595e76bbee956fa6d558ab731db875fbe45ed75dcfb4f35d4f558a89df22f1daeeeb3ba3ba7e3c26956b97553c557bd1e3f29b5d29e0fc9c12833ea3df2bbc631fbaf55dbadb504cf7f476d75587ec7cf2ac7b6e32a280c3273b8a8525f2f363d306b31e9865aecac22a828f8eef94957)))))))
(br 162
(br 125
(br 123
(br 115
(pk 7 28 0xaf0b1adcafff7c54ba92332ff8f4c339f3ba81269874cd225458c22a16fbbec042b04066fe5032a1dffa3e619cfa2e48cfcc30fbe41f7825a75380384ff59db980d1330c44afb7392dcdf92be15e5c8b1f9e64714b44c03dfeb07e96eee65047617db7cf48599ea32e9b812063cb296db8667bab27906c8572e3a8065651946165d8f1fe2b242fc79e87e059981f958589)
(br 112
(pk 8 20 0x1a24563f9456d70d11a2da65b630e90525470ee9c61179806bc0fec658f8f711b880daeeb2db18672e4482f891bbb822fb1cdbe4f8fc21b1ba5aed3799b8ba253f6bbd1b89f71f6d15889fae324c0e3c0316ff71e4d69aef84df0ba4fdbfd9122b27fa20cd4e6fb1b0a256c279d1f35ddf73ec0c8bca44c787beb590b05532ffcc5ea7a9ba8e24ba39710ed6ce75bb5da606e7b2685f98891c85c9e1aa456e93c7e47)
(pk 9 33 0x2753f12eb6b82a2d05c5f635fad325d71af5dc83ef2dadc47d33121608e22063f1985d1fafd77535a0b5ba2c4765c27bde3d88f81c49b8297131f13e1633228ea3db87057db9cb744ef9af943719a2648415bfb7bdd6a9cf3e27cead4ff71205fd50bb396e05986264c326b45fbe44beeee05bd43f29b6aedd54d6b88dcba6611c3f5dc260fc2852abbe6f8fd77759ad1ce47230be45a37102c8db4baff0beaf45fda4f2de51f6236d4557bacfbb21911c5e06eeb452bc8cbaa53f6191cb89eb7c23ddca9e24d6811f7be5b35a7fdba4f716d01931b9e4142dd182e537d5ebb29b8735ada93cf246190f4e4475dc661fc7c2d915be165d47c4f1cfa3ef78d2dc145bfaa29f6bbc4807439fe09226ce7df116ebc353a758571282df09eca791187e37031749f1788e0381952c9751fcb89f1cbc31797fc133497d04b60b49e5d0d65c5517263c8ff9815b5d62e19752da2d85dd5e673a4b2abc32df5df4c2bfedc386b2eeb41299f6af2f95c7a488975a67d929a732f31cbff1be3)))
(br 116
(br 115
(pk 7 21 0x892539257613be7fe6ebb80bdf44b52bd89bfb529068577ccc65f2df609058683d7c1a3730efad912fa6aabff47d263cd183c7b1e8472277da93608fe33ea925a43f2e96ca80aee8fb3989b2ee7b227ff7dc726a62ea8ad46ca619be12ae1b95cd5f65d653497c549db7)
(br 133
(pk 8 26 0x349bfae8b0588e2f0557d96abf0167afe37d3e461b8f59e27feebb8d25627e3e332dca86a6eba1965c05ecc1e8da7a1ccbbdd1b216a5c728f9a49a738091cbe758c8337e67c0b8b6f8d064afd7570f729f6690beb3f667fd4ae755745e228d5dc7fff64533df73f8cd77e88cfa257775abcf4fb57bfc592cd7873119359cc3ffb2e8dc0a667f0dbf15c66f89f13fbefe89499761226e32c93e829377535a79058698656cb9f6376789f8f907298d5c414f9503)
(br 118
(pk 6 22 0xd7d55e66cb86815f4d274a4f03d265b348f613c36fcffc24dd26adc470fdd50faaf6a8932f7e1fbef18120a32056f91212333493a57bea3bc7d7f6547c3f11d6e5657afd5c9f)
(pk 9 26 0x6d3e88e1fadcbebb4117c7fc5e2288b5e058bc61e9f4598bfff81fe98c8b62385a24daeb2fa08f4ffea1268c1e56931781d88fa37337d81e1ab757b195e163365df02cf526d3e27c7b9cc0b3d6dcdbd627e2d97010fc120ff4c1b5e2f35e4becfa7ac49ea2aef9a67a9e9366b86fff85198c639fd5a65b6f8788237e74931b4df437893d505e7cb9049b03dbe11c6ab47f759823ebb7c147e6ffdbd26983cff9cec80f7d9a69f636f9bf24ddd535c7fc3d2b24998ae1e3ce6461ba4814f5eb4587eb7fb1d7af4b8f50fc28e41623bba8ea398738c0609db7da5d52e11fac76c2024d4a4d3a61a88e35d77bd1f13d53aeeeeaa5cd2357bfac13f2e02c234b70dfac6447c0f1fa3ddf66180c2be8c6fa56352dbd4fa9f0346cc526cbd78477d82c5d3d49b19b57755b95f8cfa5fbff5bb19fcae09ae7dc915817a6a5cb713c9f13e0649d7b2ef8b6c69302d793f125422423eb8589e1502d1226c3f015dcd4dcae1e3673fb1587b4f8949babc343f754c30147c9fe89aedf19065f6060493e6ffff944d1a8ff4cc67481ec7eb46417d57))))
(br 151
(br 117
(pk 7 28 0xa81c9fa8b0d4986dabfbd635e1c0f0b08b13ad4b0cafa549d269aad71ea98af450365cd2115700ed01b77d6af32ed65c16691d0a9771d5b9144dd43efc0384da616a3f1c3b5cb01f6406be2a76f98bf1e97d6fb7d4dbef01a5564ae4d77fcd52fafcd3b432e7)
(br 111
(pk 9 28 0x1e7aef375b28e5c3a261fb69867dbd57bd5fc821d04abccfb5cd549b3c43a3eb279ab80eb5d35fc43aca3e7387ef51355e4f0742c07411104abc56a5deae221de6f0c46931ea3e3da28042fc6abdfd763d7aa277a7389f1f87f4f865c5141621d1f2bacf7434d4ef52287e1cd260b3e95c47f60e8be24bd1edf66a874128fa24dc30e8902fad3595ae69c39ffe06a6d9c1bc3b68fa8920dfb697a3f35eec82693e811f504d68acdb76ce89fe2cafb6b82d258734fc8869229d0fa837a0b0e625439c5ae224fc2583c364e8e4fa4f98b6b28a5afdae7393f53a26bcffd5e12e539ff8761fbadf7ae0e672791d45c30cb2b149d6a87fe9f1f4ad3427efebc4fb487b94835aa137ace430f7e73e74b13d8a09e3f39d1424c733dfa98a6e541e8d559fb6d1543529c9d9369c6e898bc542beb20b48f34fe5c467d8f)
(pk 9 29 0x55467de28ccfed38f60ac82dafc564db7de8b2968f88ca60970af0457416cc5b3bda7bd050c9d69c3d97ca679d78e9c49f312dd4368fb4e1d15a9cf795c841dadb49e7412267e94bb38aff7bee3979d16b7bf1a1596c3c2c13ea9d6779afd6e691a5f07bec2d7ad3dd8eec10d4abba8f5f83de63594e7017557a47e9c3239275968ae1c3f094acb5774ee94b0b754039b9a526eadfaf403e704fb05ae621e9c2ca7c562307282d27b6ef51b1493b2cbc10e6695f8664f8f4dd6ddf7acaeeafd7447b69f5c7220814996c239749708ae69acfd2d521a1acc43b4305a3d5d6e35c4fb9f37088dec816b2ae3915f284d8553ebd1586eae437d8cd1ed402dad9151c9675d7a57b72cafed0cd7f97ea05816caae9a2b8751e0e97a54d757696506e7b0e87e97239170c548a8b2cc96fb964657747974f78aa3f3a1b2bb565f585d93e4d3169cae8f59eb0b2f3e9a789)))
(br 95
(pk 9 27 0x198d60a4d8a8f93e02fb3f9f683ea4d0882819f627e0f74032a3bb042c27c0cd7220997b6e6afb04bee61ab9a792411d15d656e8f3ef19f5970ec496fc380ff5498f74924c8874061189da4986604574e3dbe0f7d9a8ac0703048d9fad904cf5da2c838d32e66415b34e07e5d776876d2d91298b60422fa47c90ff93cb66abd5dc36f36d7d80704746ffa8d5f74cdf497ae581eeef0e0d82f9ac0c6e1c9fa96c6afa1d895f7585d08c1e14be5b2de0e316d8669dba63f327c540675e28afb435f563b279a681a739a73af52db6bcc325fd31a8bafae8bbaf332d6e7dfb1642b486435f5824d00d5d770201b1c934c748f0e80ce7150cb4d7722bee166302fd449e3092dc4c5855a653ceff5b319a4cbec6d70caeef32ea4a3d1f7757a67db50422814997c0682923573904cebe8745406f4455ead8d0742df689114fb0ebcceb450205b707406165b3cfde49c693c3b24ede24b2d40b5fdfaf)
(br 117
(pk 7 19 0x164618fcfa8a3ea74ba3ec918645f5068c835399ea0bf72f8117f1b50fa04a8eb3e87e59da53056a75abc15ae332b34afc7d09e33629a57e54f50b1f71db82b7d030bfa371028fc080c16536d1d2b83d8be8a0a70575b528d778cc0325e73fc45cb32c7e2fdf8be9f0197ec52a57df)
(br 179
(br 60
(pk 9 34 0x4d17faf7a776ed172694e3327ed98d4aacbb09aafb32e8f776fc0829765e0122775e72731a193ceeeef9dd6fb682b2e6b5e6e5f887be69112fc4ffa9fcd24d02f3927ef3bb97b247833f7bead4557405bd35b71b9b57743249ef94b2d9757b127d013fae6e8b6a3332e55dd1163fd4dd0c9347e8f8fe8fea92602cb9f512bd2ea3e7915cb0f48a190d45b2e94ee27910e1f9f56e8f975aebd152b126bf0d2da2cba4d54e01451ecfa2acb93a70087eb76fbccba98ad55c8b0bc2abcbebf26bcc332b1f6aee92ea15f44ae1f54331a9fde65be327893ae19f5ba053ec906e14fb3fdfeb97a3b24e3c2bea89435ff99e333f9742787e129b9d2790bb7bae35cb3d06f7e7965a3d125779cdd59490fd16f33e9772e0ff4f8c17cad19ef96d973cda434df5d46e0762926c91d)
(br 97
(pk 8 24 0xc645ca58d15d51153e8965c34fb33f522d3f7988a4596b70f6bc3208a070bdef0cb63d49e2f65d6fae27e49d9df36e28a38b5b9751eb5c347b8bc89c2162cf84359f86c7b8c3fe9becf9d65e33496eaabd7d8e9bef55706e8a1b0bccc63bd3d79867ae5e88a33f593ca37f0cfaa755162968b64374fc45c528d121619db85df52a0dda317d55c321d2504514455bb2f268b2eb6869f41e8cc471de9e4a31d5f)
(pk 9 31 0x3661abf1130c36c57fe8b26a7d7a69c4fbba063d9e5c5ff9e701b15beee8f6b71b4dfeca8eefd8be49264f11fa77a4d380c1bdd713cbff113a9f514bd16e3ccc7f3ecae30cf2e2256ecbbba7d5ee349eae22c0c3d27c0527ecfbb744b2e21d1ef323df4223f28ccd1f62974bf572b11e13e0a64e483c2aaa7c7313f4ffb8bff0ffbac519a3bc6e7d10ed735d5cff64df7aa2cdd24fe0317bff15bcc6689a7c4fc7ceee9cba2e8d2967dadc56895b366450f755225664b13e558dae570b23c5bfd95e585f1f753aaa85ef2ae1c9478940e372687e3a3ba160df151693d7a6a97cc365c2b6d45b2e933ca699e21cfa1fa3ed72b821c45bf17debecfbdf3e9262312449ec39950351bcc033d4797427c5e068b07bec04d51e8843553bcdb424fba4b7e15ce975973ea3daf241091fbeffc02357a2f87b2e21dae9f389506ae89ff33e87f031fadf4e4791e1b058dc4553c910ecbbff088afecdff33e816aec55b87e7f6bd96587b33f7f9247bf317a266fe584fdaf2a0d370abcc1cba86f7a1ec7adc3f1d192f4455ea53f6cbb14322aac788728cccf23fe9c9f47c197751e0601c960785946031d6b91eafd5)))
(br 112
(pk 1 0 0xf5)
(br 97
(pk 7 27 0x17c8a4fc541e5ba4cbfb597ea499783404422f227d24d78740145eb07f43d12be21cc526d5e4fd0db22a373fa233d408f70d0fd967ac957bde57f75121b9517dba5bbba161d9317f1bac177c3703260f0d21af43f7139d8a13cb6c65bed2759d17a2bccbfea93d5e3ad142c377d3d4b7121d8b)
(br 87
(pk 7 23 0x139f47c7f1fa2aee34b6f54962f54bcc4d9e78c7a5ff55eabc56df675dd0887b2b1bbcf8184f1ca8c9f7fe0dd15fc7a5f62fd8558cbe3f9be9c34de9982c039bc93d53a28fd47a1fbac160379b1d9)
(br 72
(pk 6 17 0x48cf7d770fc7f0a7d658b3276ecba24335d1ff4e49a74161d47cf52cef8688d9770e1d0fcfaeb0102c64a60a0328c8a9d8f)
(br 152
(pk 9 31 0x3eedc1163dd65b79c980934228dcd3be5b0579c9eebff5dd8d9724c48ccfbb24e8d2fa0892ba367319a3e49f47449039663bd2493e225d759352923c0c1e3daeec57d94657af95a246611b24e806fa6fe5b188b7a722f893be8f39f6764cd2e1c15e745953914d26ea4f01b149a0b69fac444f93a6601b20dc2c9db765ceee334eba11e591eb663bd00be9bf13fe960183793010a4d579c399e1bc88ef935fa9d7165b0dc97fe3313f127fe03a72741d2fd965c45c6b723df4c65fbd00e5970ca379a4935647b62bff19aeecb80c47c9b875dcb6f3050de2437c50dfff75f74fa23e8c9fb2c663abd63c4b8275fe05262f87bff590ae26c675deaee33225d6facbeaa3ed264ec7935970dc0d8d7a637d590ea2577827cdc9d3ea2648ccdd268be06bd17715ffb1866c64ea24acc7967dd917c745f0b92c5f1165cba5b44adcd2d391419375e9f5ea8fb2c9b)
(br 157
(pk 5 11 0xdff51352947dfbef7cfa063300e5af42bc68a1d)
(br 53
(pk 7 24 0x2f8ccb6c6221ad38645577628b27d1d7278d27a29292a565d1163e7da7d96890e827c5673a2f743a2753efb62bff1988df8f6eec49a55396cfa54e34a9dd6062a22e5b1c9075ea167a946f58902d922475960b70e2a1ef59780b453700c8f27c1e94e6aaa73c88b4f249ae2ffd8a67804a9242c662fe323e3e7ddb8eea282cdc8fcbdf)
(pk 9 35 0x31bf461e01a28f6bb88a9f69cba377f13601032e1c469f1736ffd99e13fbf521d579ef09a2de7dd2e953125780f2e18811a6fb49dd449a5b4bad3ad917d72411ee8dd777996dea5d2a44be83a9d022067da6adcba4e97cb6891e9f40876f4b387934b6aecfa0af5118de48e7ed7769c9d5e8a99845dfcb0bc0be4c4dfabc42693dfbeb70d2bcfa3b178eb7da296ce5e627edca3098a32357826f3df2fd6e09874c55e7d0cac9e6a31adf2b65c3d89020b8f32e7f9f4a60f6d11349dddf65e30551ec7dd47c9d71045f58f79a244529cd2df33c7b2688b8d8a61c549dfb00c743df863d76bd2dfd04db9986738acbaf54fc4912043a8f9672f2d88434d20f0f694ed38777d8ac66fbde6e0ef591244816f9bec3946895b3d5ef373d62c45eb1be575380e71e2b894eb1fd8affb2b2447f5e59f6eb448089b3cbccb6fbb4e09bf5636f8be3c45cb2743a2b6e2bdd78c5d8f34b8bcda765b146e1dbd93))))))))))))))
(br 120
(br 133
(br 111
(pk 9 27 0x14ff9be7b4f8f5162ffa9a4e219d728720bff3708e5c114fb5aa103c7209a841445be8f0e8dcd6dfa4f4feb9d2452730528735a8f7f209b997922aca1d20bad427a1eb5fa207ca717d246e9f89e1f8e8a7c720b2fafc862fa289fa10fc50c913aec3f249c9ad0113efecea651eca2aef8d06455ae24c577cbeab7441648f4d7db0e63cd6838692cbb899ebd151e9ec4f1ccbf0eef068733c879891d9d54afd277c4fde8073da873172e3febb6cffc323a678df377f90d128f093a209ce77d421f872a1dae9944968351244e2b2f5449f5238aec8ebf01169f27a5f4c87e35120d82418f8eb3d1d089ab06efa7e49ae92c3225243b9492e2821d5ea2d1f651907bffc3a4497dfc2447d538aa7c2c5d925a2c1d29c5a55943f059e49232099305edf44817d61f927e53eca6e09e9ac43a25043bd54d0249a072adfc54451e376513e3)
(pk 9 36 0x8fdf017555686c52e8f62acb86ca6d70fd6e0b13be542bb0b3ef8e50ca6bb65c36b77c97d4227cccbbf36b9272f102e2627c3c5f6f0def3e237d0834241bbce0a2cdfcf0fcbff535cff73d24b7188ac647a8467ae50bf82d1a543a6fbd006490c54baf35e91432d73781f8c881cb7c697447922a11486cba2c687f8c27490c8e4476f7caf5ae9a41db085be4524f10d29bd445bd509436e41bb13976276b85bff0321d67a849f89c16df336d9758a6fa683c16c4c54d2bb7a927be93c66ab5097f19258dae4f910bae25f15c6dec411dd5475154c3744b984f7c97dfd7dd951375432a95b99fbe5d05888ec3f1eb6d7ae737f8700992c6cf19bff5eb6d426f891aecf99209746692e2ca2fe0848f3c6bb11c783a7223f24927b020b4758ca98daf32371c71a3c3f015bb28eade079c71ed85dc63747a0a498dbe842eb5f1b1466022adb0c8dcc6de1cd0de8503c2aab2e81da1c551b8cc4e8f135bf1be4091d27c4447eb))
(br 121
(br 111
(pk 8 33 0xce6050f4ab2acf433ae4421f4c4fcea26aef47cd6872c3029eff98affe4b388e5142211e099fffe5de1cdf7299c6acffce4eb50e3eb0c21dfe11f8744bd5429f029f7284794e652d2a2272d7de655f44111bd661a26a170e6bfa8264767e11f663dc23e73ac44e71281c3f7cbd54b986e1f2ec2532ef08af80b3a0a890bf563a04ff59123b3a0a89091d53d2c5658aa266b48e1d675f72ef44aae08d73d96827e0812445e375f4d2e22330d3514825ff3314d73cfa2348a89179f4692a79b5b95fccaab2aa977a3e678d7759862f69e50e693fa23da53bff22a244fa68873708baf1e1c87333cd7e20b5ae07ab3ea85259ea3cfe091bb2e3)
(br 117
(pk 7 25 0x5dbf8f63d7a90c70c8e73b2c14c432fb8eb239c97450b3dea5b11170c320a08e2a84aaacad2ee53af884fc8e2d1e96cbacb79e7e2afcf3a3f85728e994cb21db0694215ebd70e975463a834dc9a6de5c985a55d0af80fa152e5b16888f4147579a8cfa658caee7990e2a7f55942be5d49ade1985aebab44cbae1cab2f88e845fcb3f995bc6f6290eb5d42623d8535cae3)
(pk 9 28 0x44c668affd566e8666f65dfe6f198fe1e37ddcfa1271222d19e7a21ca3711758d58ba6ffff18456ff3113453a8029ea0c7a8dd57caafcd1222eb7fe7f71191bd8c7e23d753e08794a1bb9f4cb8cc38f1743c5fffc025578cba97475a3eea654f8a12dda4b62a9050c32cf19468527fccc6410a1f835f4441efe5ddbf5c4f8f4d7f51771a2445c63e4107821f2f1bbab8bac6f935588ed803c116d175cdd24dbca81c39e954779d293dff974d6babc71a26618de1237bf8291d43237f999e4f9ed8a02e519e8a11ca3ca24bf5c13d542cf2ea6533c43a0aacf51922f12260f5d2efe7c34b3c665b8511079fc9ff3d719e10767475689e3066c6341e89110527388e7f1f997715dcbbcdd1ed263d55ed8756bb79b8abeb0fcb63aa24279f505d547c7d35a2365975d6de4f86bd5b2e6bf58f5f2e22769459bbcc329a02608cc3971ab1d)))
(br 115
(br 117
(pk 8 23 0x712196d8eac00f1ab2ac0d460b2af177c6637ead8b2c212e851fc0654dfca2545b3cd6829df71d46621d840416c5029cc40648c76c7b01ca87b7f1a428572cb4a3e1cab0d05807b63f0e7c0c3f1196d6e1acb11f91f2a303b2e432ea4b1afc5b560d0b2ac2814e52a77c999954c47ac10e16924969a1eef139ef7f14aba3027eb6110865fd2598b2bc8559e15331e47e32917d03da69193c6fc9bb866fb8f47b1c845fd16937c90d7cc5cb70e47)
(pk 9 35 0x3169be479d2cb054917dbf97cc01f9df8165e799360fedc23eacb5c38bc43adcb6f944b15ffb2dc5d68f89b493d0f5266405c7b2dc406230788b17cf8448e720d5f97889751f7febbbdde89a3d6e92c4d99ea3108296e25f2cb7109a0abbab5ba6b1182d8a7ac1bbe09c21cb5127f8e1aeeac42695bb7de62de4fe5ad7dc2d0a607269949e0d828f3e836cecb111fa4e32aceb4caad6e72933ca4b1e7571e239249b79f3a9f2631edff89b62bcead24476f80b2950f3bf179a5675bb2c447fb60184fe63d2682d86798aa3db62fe5a4f3745e313d710e40c1342cf7ad0464660f6e255527fbe0a2d7fe5b49974ff5bb29e43cf8cefedaee21ccf28e3c49df019363e6fa3c2da685c487bd04420a5f0f6737f3a4ba0477f0bcacb96cdbaa4c4d8f51fc501634cc6111f7d7e827d1e8105f190f13add12411a2365c824d6db8c996c5a6ff547f26d9407e67fe67a8c1639c67540f7fec2165decb86c05125b67330cbabbb299e8fb6c6693990907de0f98b7182c3dab02cea15e247849fc41eb2fc9248109b2464f30f63dffb39829375c47221dd533d8a1edfdd154e478597fcd6b18240ca3619248fcf))
(pk 9 34 0x1ad747d770a4caeb871380644de5f34d4239108cd8d466f2f9682de6f97a8cf5b7111fc434db89df25f118f934069d19e0349ea35dcde5f7cbd5c38e5e7972fe0a4dbe018034c8bd262d1a16c5aa466b7ab79a3d77519bc3905a748f6789f05c152e1ec9d19ade3e2282d9d518e59747de693618149d05b3a93415d1fa683c7a79714cb08087e275b974e77fe54f9449d3ab18fa97d972d889f4fe8fa08070ee0810fd5667def39df2920b1ca53a84c377549ee8809e29dae44325de54e7064ed42821a6ed894389f0f7fe039ec39494ca0943b9ee23d83d29cf32693c8f07a0a84b9628e609df24af81905be866f13e6e01f0e4734c02bf37c42452ec888b13115f74c09fc861e98588b048980aea8f3e6646e6f238fb6ec7d602912ac0d8c7f99132548c03cb9a7941ce097c1fc9baa6fdb1040d4520e5df2fa848e69e5c438b4239f5047e15b7114cce20ade298342a4ce77a97d7423ddc33f32d8725dc611e3c7d8fe58c62227f7cfe0fdbe8abf30cbffe98cb5cf32c24458b32efa06b75dd4213a5542092faeeb71e85bccc7323713a23b60a2119974de5b89))))
(br 115
(br 195
(br 111
(br 123
(pk 5 20 0x75e5cd22511d85ef15b7c7ff8cf61efe4f9899723df8d5e161f80a3d95646e8b)
(br 151
(pk 9 28 0x1ec2ada8fef86d970fc3dfc82596b39b476f7ace1fc983b75c508be83f47c9a0f7f3a61bb4da846ce19d6acbaf55667b895c258ac438bcaa3ebfaf34c1221f2caf117ddcc354a5bfebd2f577857d154ebf013d32db47f659f5946edffb2f31a82ad5d307e8873701d0c120387e9aa1b6d34b73f78bbcbe1b49d9cab1b86db43c0faf0f6bb2ef2f8520aa7b2b1ab9629f0e6f83c7b048dcd3645dd597df54382e1f991e72dc315988a9ba1954e4d36a52576a69827fcf7e5df5e856b502e1d52cbe7e8dcf7c4402a6a965ccaafbcd31f9fdbd05543c948d97cdfda3d70ea599fa52df40fcb3efaed7a7d70e6a9eb3755a4a900c994d76e1fe429b6b8747f99f697899b475b50f5d9a59759c122713587bd30fd8a1e7fe7f2b90d9db383d9549c5decf81e639604d9197a61fa6ef80b2726b2e1f8f5f2920f49aed1f7e350f536f40b69b1414eadde44da84ee91e934d9b48e57a7bfe5971fc7e07c7dc3f99ef0f77ab2fab902c6a54e0416f7e98775ebf70eb3824bef38b)
(br 116
(pk 7 20 0xd62c03cb62c244eda691e9f43f17ea69b85a5415d5636a93310d824be048789cfa69250277c1d667b6abaa8b0d8b49a1f8dd86fc414d67415dd1395c56bf6fb69f6bc5f775348957eab651ba3e04dff9)
(pk 9 30 0x11f19fdd0b4a1daaf59716dfdc3595fa5a2704bff064565e8277429cdf0b0ffeec7db98d34d04b7359cb85a2187809684f8b4d6f388a089b65d56e6df3fda85af3bdca0ac5b3e45b7c19827667fddd416296dd59777660118a82a58bddd139dd1c814a72929bd1ec764a4169b48514b55ebe845997b9b5479681e0576355320911d82cbd694d6277991efabe049957fde056f60953bac2c737e2baf5bebf1cb4d178493fe025de3f6314c1aa1e8f6e6c7160ad4c6ddff37345b12d14e6b32e44eea2cec674b7665eb481ac02d4e9631ba3c54cf2d053f8ec9416a9669c2f7afc1ede4768f595f05fd622c602bf2fdd925cb202bf47b3fd7e62c65a5fda1ec3d88aef23edcc9c50fe6023f4bee8ff4b6aee99e948be266d6e9a489ab9972fbfc36a6b562bba692b04c6fe84e3b0b4085bfd5db5a357f476e28faee9722e266d2509dfe16f9b09a47f89d7cd367c98548b616a168780807ccdbef5f9f47e0cf83e66ad31dbba07b08fc6af7f583f776fd945962aef5f095a42c07b3b5e4a40804f62ef933df8482ff328aca83597847cbc56bd04cf1ef197e7607b5dfab1bebf116589e4c579fec3927d6bbdff8455d64d2b3b87f9))))
(br 123
(pk 8 31 0x8fc9184c25579079a655131b91ca7be299d5d537d8859a63f2bcccd2ab6e8b7dc7a5f15d5c32fac83f372249bb24867b4c8e16b77df6af423be40bdf51918f95ba2c2c078702d359408f4def6871394b717752393594cf976f794c440597f95ef58f31b9cfbaa334917b2f85f7827ca0aec03d6e1db4d3bd3af28d8eb1b1d6367fd787a4a0b02e2f18df2181c441357aef0b43934cf9a58d6e63eb0fc6999c58bd1f9285)
(br 117
(pk 9 27 0x1e6af3139a72b19dffb7129ca748e4d2271ed24a5b1afefd7bcbd5b570cbd3d19e3f3de1415bf05df2f5f474abfe45b678ddd249b24e63a6f4bd2a75bf9466615cb24936b863a788fad4eb3e9abc31ec9cc3f596fe28fe6cc6c3f1ec640f7587e7586d535e143548c4d1c88b7c9ccb679155e7c3f7863de285a324d8fe09929afab06c866b33f8bffb5c394c941b0f7d7f208857ca8702a527d658295eb8df9f2bb1105052690adeb69e810f708c2d526b23d2f5f5ef2f56d8c5d24e2df847e57c65eb5f9acdfd70e7f59c1ef396def0fc32c265678cdc4148b7bd7c2c0b02c058327b67ed3cd3f3f9b48c2ac42ad249ffcb3698b6ea19eeea0a47539ffe8e49abbc05b557df1e84d577d3690c764fde19721b07abc3f47a372f98889bff257bf1aee6358b70e5d8f91b5fc92fc894b3481fbe7c9c8468b159a436bb11625d5689bef8a67e9bee7c0f5caec361dc5be4ab6a1615efcd4054cbbee662de8cf1cb2aad997333e6929beedf0fd1d9720b5fa52cbb6dbd1165b73cbd619ff73154b0daecdff110a6a968770fb5a8dce1d5d4b9862c7e47)
(br 105
(pk 8 22 0x7b2be25d59478cc542acf1355c27eac1659ef177af9d726366d1285037056e7d6f9b7527e577597ba2410b4585d42d5f414945dfbaa89ae21f8b4677a71d9b7c15bfd2cbcbedf377a219eeb2b7481e79268cd1f47a08f62a1f85816bf359bcd5c1c9fc665eea8a888ace927379f6fa0857263d8984d274fa33bd6b562317e14d51f1297cae75c58678293a3626c468f8bed4acae18ad55467afc2cbf08c25d222da8accc89934d46ea1586ea6a7b32298887ecb88c99b7198a6beb3b87f9)
(br 121
(pk 0 0 0x0)
(br 99
(pk 8 26 0x3acebf90179d04b62f0748524716888dc669acffdff315828bd32ca5f7ca096c667a46fef1ef2d8b6ee8b0b4f66dd42414e14c8f960480b19e47df2fa0a874d62b2e829d968b3ccb970e3d5d8cc6e5f11f92eedff1932d17973e87d3911e3e0245acf7593f2eb2e7d5d4391782d34012f9c974d22f33ed98adf3dd2527947cb66ff75e6c55711f067bac57fe2b7bd89fc72a9df711c6ef31ecfaf9e780f45f588db996cbe5de170e079116f6904a6dab3d795e79c1f38eb54efe91d04ad3fd4b8077b690f0b2dc3ace93df168aff9cb9f22282da2d5dd1f021b48ebbadb7d7eb2e2d4d0bffd62b0f596a1cae8b6ffdc01da7de2c29d62fdeb23beb5)
(pk 8 29 0x1e679e7ff0904af2aba8bab0ad8ba8cdbe1fac99f56052f05b862cc2ae3fbafa25f93525a3e2544c3f17bccb6c26e1e78467881fe16f927ef51a0abd6eeb6a3acdd5e0a9c9ac9fc8797f458b51ebe2de537c279e4565472ffdef5f97f68d608d7e493436519fe6158f19ed28fbaa349abf9e6bbc6a1209a5566bc4e8fbcd5c1cfd7b097d4b5d9bfb4b750d8e7c0e5ba86d76436d2bc1118e476156abf2efe42a3f36c5a3fc4820915313537c7e11da1e02788e5d5351ad947cdff7ca2cf649ff11f2779ab9a4571fa2d760f6d769b6ee6e61e1cf78374fd5798a2ca6bb1dbe44436d4662ee564e6912582444361e1593b2f7510c4ee7c6ba1c0933faa15c78363762afca8126a5ff0edad45934e459af13f57e6eafd6470b)))))))
(br 180
(br 111
(br 133
(pk 6 14 0x224af07c112979e70f535f631697aa77cab1f997eb2acbf592b30d1f7595c9c8fa4c9631d5fd8d695ca97ff237)
(br 55
(pk 8 21 0x1e4d5488e045c96b5744d25e169a7730b4bffd7d85a16c24486e2d1e9555a89df6eeb561a45abb7d35526c21a5f57c1613c33a6f31f512b3b08fc0f5aae7928ad5e23886be35bf5e60304453afd6daa5ffaa711c6a0452d72692f1a8589df6f3b215f901c272359c135496755c9aec5a625498af812e62a6296b908fb98bed202cd505948e6ebecd2a9d9be435fb04b4db6b38bc02bbf0ef8fe2adb15952dfb26979be7183ded986796fb9e37651551)
(pk 9 24 0xb476eb411dde67d263715c4a4f348d5c63e9a8ddb76432b38d58d3f08ff20dead5fbea9c492b351f79ebe1e88e11d644e13f617c27284e0fdaf7f4e7d94ed522ef0b7591d2584e8947da1d27d59125ac23561cb827dccbf8c3715bd01ca6da9ad7a73e2d54b0879be251fbe46a1fe98449aaa525ee6d9a8a4475eb08635692b2a933f043f7d07ed375b481fa12af611e9f52585543f5efdb7fcca57e359517980b6f9b832d37f1b752b066c81f292b8e437fb03f6c1907b438b525b2e257cb537d12f949b6fa25fe30f67a43f0caac563b6135a2f31d9c0b37510f659cdc0f2caef92cfc9fa52932ac9cb3ed8af27c60588e11e4fd98cb3b6a37d2c17e36d8dda644a52d44da9df47fe09550930e6269df179f44a5120f9e52c8f644be87efb1b876d5cf6130a8af5f3fd0fea2957952270f03f2e17928b5842f698fc0daecc4bd643f65c1fdeabd85f43f85995a8f57bf66fb48f2f3ee782456b269c63ac3fe5bfeb901)))
(br 167
(pk 8 26 0xdb04d5ab88c146ec549199fc2b826256e693f85a4f39ea22b15ea32b5dc2bab3a97e6ff751903dd34177e8930d2475391577e93ca2e78727b15926ba28aea2334b16f492c55fa8c29366359de85f565ba9fd8a3d89817945e97b52fd773481545bfa644af43dc3d956fa8fc82a8725ebf0dbf8dcae33108f733ecb867c737ed9854846ef5fa897d8bcdff92823d655487fbf691a5975483fe43de23b1438bc66a365d525c9347292691eea208f7d05a8a37a470af8d94544fdd)
(pk 9 25 0xabe783c460b7da266344b7c044779945f69272c501c7d2f59c04d323a0abca87d11f4f29cf619cf6b455d903b6c242aa8738ead8acb460111c09caaf799f5a637417137fe6e693b61aaa32fc611d455cbf4117b9e4151651ad2385e510732e2ae42fe98d20409df17998a35798df824a5869432f82da21ef97f278c04c643595137cdcdb331448d8a1450c2c69efe502d7ecbaeef35e8094464ab1f8aeb24d1cb1455615dc0595e6bd3e8cc62a24717dfd591b8cc15b75769b4383c39c3f3c4616d1daf96c7d2d03b27e212ab730ef6abd76472da2486a95bef9b42f91c9ab754efb43bcf2611a26b72e5565e0fd2db6a242f437c8f45aa965cfb2405d5e30bc1e238d9be3452af6d1696dbe63fd17bec0836bd2f94b314961911d85fd2ac2a91c863d4935994c2db704eaa5b5be56a1276c1f84b810595f8c4a69aeb6807283f510aca2af1a719340e250fe095654adf4da85)))
(br 185
(pk 9 31 0xbe0825e637208bc9a7daf297c4661accfcb43dfe8858a23086d42c042dca69bfb244701da53223238ccd51daa5058a11c0fb992768576e5f1adab2bd35a6ca10c8eab41114a6b30d6e05fcbeccff108d5542a0593f53226d56ca229269555a6d59e0785eb72bfe869879fed55267d047e05ba493efcbf0bc2f19a77c5fb6a2c46f9c617b497e720ffbf33cbdef5eadc04b4c6761ea2da842692fe98475fbba4984b4d6fbe71415d6207a6b68733e5f13af57623be47f62cd22f06ef4be390fdf2239ad5db08f789fdda1be470db3c266f8845f5e653737d5e4630f1d367ea233ca5a3c54d624a634816562ac5b1616ccbec7a66ea217981ef316b49751a55ef389e31a456752bd740d6bf0788f1bcc7a0b09653287fbe1595e54133488d3583dbe6fe13540e1f89544152b0236e10d5fe8840e99ef370b421e1df17b50a5f8ff328fbe5be92fe8ea1cb497d8a49f308e54f32b37da80847cad3cb)
(br 96
(pk 0 0 0x0)
(br 200
(br 111
(br 177
(pk 9 31 0x2bd568f1b8ad760789eca4b14cf9a437f93ab7e6313af9a29314a9d6c52ef04ace55f54f60383c13786dcdb5122f2f89dd6d50087e27cb07bc202cb596281cbe8ef2a9dd2303b6ba601af59dd57147cca1232b5cb025543d9689babe628723fcc373d9391c4d3ca495ceae58a99daf99076fe87989a462db857e02af59cc202bf3494dd79d185ab525f5d8554a6c8238dd4b0f756ee9a49cf146ab15325a07855af29623aec19c50b6ce57b09b99d43266fe08861ac94e7b2faed6744ff965dd6df545fab96e6eebac5ad35dbde690aa4e9acee97e52bde62aa84e3d2aa4d6ad072a93b7316bc367576dab39a929d0c61facc48981345217df88c52d9f0074ca9a40228727cb0e9ab3db663cc9c7b35f90bc7e54eab058add52e42a37c506b07c7d4b8129a34f9894fe6049ec9a4e478f25f0cb5cb0131e4de247027dbab4935a900f6a6e2d5798ccf5502de679f551ed442a8550f02529f7330e2fb105541fb46b41ea1c23b732f973672c99613d51d5b2862fdda955)
(pk 9 32 0x17cb42ac372afd95662ff151dacecb82f904794808b59d26ea1b0a8f6d5530fc39feb09a125a1e3bb120f45a08aaac3af8d541628a8dda61fbe5e7bbbf1aabd94e0c65b57e60984fa6392ffacd3370387ebb7c8ec43b3b49a675c9794694497f0576372b87ef99930985aad45f7557e2455354cbee1bce1b17d32ca8f49f963fca99f11aa4828f82d896af382fde2f93894f12a6449d85ac30775fd659095aa1206ca704dc1dd78f588d524fab7445acb7a155783b4d99478acbeb2b3e307bb14cf1d8f69a53266a7615e9d562afb2c89b3df8bd27690866e14db863754c1af04afc3c44ace0e67c7e2bd7dc45521a4ac8dc1e6235eb238c5d63720df88e1f8ad8cd3765e559a65f634c83f31fe933ddbf34cec5f6a6194e4365da59c5e3deaeca2f3497cabb299151da3c4a3a98c57cf8217fbbc0b370a8c88ebb20b9e2b6dac9a407acafda15fc9b4e43f51))
(br 118
(pk 6 18 0x32ef8b4bae2b2bbd32fa3e2f44a08b3e6db2e82595be798af4c468f9a6e90f5e78b25d50ab7d7e26cd22f7551282f24934cc87b1e4ce3)
(br 167
(pk 8 24 0x18ca21086cedb6ca05c92fe24126a1d812fcb42d2995d646edb654911d8a5ea91451619e092b9ff8efe0adcbf690a6ea8aa9a48661b68dc1e5fe998aa45a02eeb6cd77cff6877bc1e1ec4df82913a3c6e021a6041f7f24dccc5dd691dadd76c5085b65aca6369ef9a6d4a27b811d974db6eea2df69917b19ee1b34afd6eda2efe447511a42c8c1091d8a2355aa4ad2ad4c61c12c47442cb42fca5583c322d3d34dbe040f3b14c76620f5117ec6a65110b2e02c51d546b27f90c779f82d17df93f4cf8aad998be46ef2e669e2a64baa3591d8d87a1385a4b1ddadc6b)
(pk 9 28 0x65e0acef78ed95243594b7f40584c61542cbf47bb6cf404149688e15f9118634382f96514425a652c4710ebc35f1086268785b68eda6a95bb1809941e02fe816a247bde0e67d8f8851c3f27bd7c6b64dad5df329a65a921b591d9eef5f27e5e8090abd045f8a3de860252c42922d19fa62310f688ef9f38c20e5f69086ed7e532fd6e17e3820b27eb6864723b61011536ffbc594bfbb119048447629ef92497756e5fe32fef82fc6c5654c82d35bce3911c4e512278476029a635d9863d45b6be436f36a2269aca3b5dcff1397ca629d7ba2dcf4cbf69b48f79972f921d2738ce7d7adf5b93a1e9ef0b6a6504b0a4916d4ff152fadf4cb588bf17f8ceca5927cdef0f4e42684ef9bf135b93a6ac4dcc1c092d0a97836df2f94b128245a071559f98cbd0c4d3789))))
(br 133
(pk 7 30 0x59e095a1b35446f7b2e0989d52d0e3d296cfdb367516eb15d656e3973d4601c920bf95f2585776618a8ae6e0252609aab71920850140c094cbc3f799e6d23492b697e57ef96be40d756bb70e2513aa42dbf0ad0c4dbe5b5cf34af80379c077ca6cb974c524be27458b44ab75dde675b4e500bbe9a69210ae272fef884ba6237d8cbfac7ab708626690fcc656f999)
(br 211
(pk 8 23 0x67ecaabc34a71546e5ef359dfd615b94442178fcd3691af0e558481332ca04dd97c4d2966207bf3e4d65cbfeb2cfdcf05e32f4900ca6d45121bad963b35b76287e3aa62af0a6a422fd6a573700c9a045115c0c76b7658bdcf29615850169821fd6aac8be05b32409fd94e6e90dd6674be060cee981e54fd66fc9d0495ad9a538d5697755dd539ba5f01da8f286eb33a16ac79b2af85826efcbe94e0b321ad9939f65dd6bd73c3f2bb4cd71809bf0aabe420182c12d)
(br 224
(pk 9 27 0x5a0ada531a447821a9b859dab081849a437577c828777eb70dc09e081e2d78721920d4eb3ed86ab52b8ae5adb1cafec97e5791c6ac134929cde49ef138d206ab055fadfcc08c2556551097e5a0a6a269dadd65e195ab3e777c0909cd2c2a935436da47ffa62471b82b3f37c14857ab23de8872155e76594b67e1b3134c175af4ab3d7c906bd7692e52351ebcd6e2d139baab67e4d578957a52c49eb5e9a6fc9b012aa3d67e2d15adc3f37d5efe643d697997e4a6af973f189cad6d3121a659d7984e5516bde94e0692214961b5b829f5a1d975e894d3943497e5ccec4e5510b0855cb799e46e75b55349aab294e3576876c77c2734dd91c23e7ea914df56e0a2dd308c34c139e6e065370e34f595e7a578daecc3b4df626fe5493faa9637587e690a24852151)
(br 55
(pk 8 26 0x2f79d4b3557e8260bde0b0fc475dde6210c708d4864713b2d46ca022ef309b8240293ebc49e07282aaef11aecad272bc2abb657ab81ef86fe10b41b70bd820b857eadc162134c09e816bd5137fe41eb311ef82adfac55c15188cdf514cb4c3641535d82e301da43d253af8702486df0d6bb11c4e023d66d35b9f5f2695486c4ae1d7c6f8aa9e769da00de6156bdb56e5baefb4c2b37cf59af8f4ce92a64d2eb2d2087a5aeb3ad45b427e9e6470b0ab640597be2f9969fb6d5267b872eaedb5071411d04a7be571e95f9716803bf84362fa885f8cdf1f8557d5e84761f32bc02fba603ddb8720ed20d4be40cdf578dcc3a6c6288dacee1c28fd)
(pk 9 34 0xa044da65775d8b42a924155f84a673fbecb8d3df05168fcda1662db95e6f8194e0894f5f7e86f84c11db87298f45a698b40aa75ddb7de05105a8097f59b5d6b7f90bd06f46df588ef9159770b4951028ad82e1d6735576da2d13545bf8c01bfb4db42aef974a2e1c35af9be01aef16bcc759d78195e146a84816425dab1aba1c0b259567ab700e171bc337ece616326c059783f7bc762dabcfc0bb370e1b05e0667b43b66021b1082b2ffa1eaf68d76da2ac03db02bd3bbcff1d82c0b8d9fb875bb6df816bf46e1c13557aed9f9f5c38186c7ada2123985040323abcba5ff58ac42a60d653f9006123b7c84b5185a359fee1cbadabe6108e6fb19540c76bbadde1b2ecfc7abd00d7d76e1ca6411b37c287e6ffcb688544af005aa94ef38ec12f7adf7c9facaa807d60ab3b875d89fe7ed0e3d09bd30d9be03b56fc1bd583bdf6d798186d9f9bedaebbf253a6caa824aaf92ec2f1d81c4dbcca6bfdf70ea900aa7e4cff887e6fe12edf46a8ee091c154bf0b578c435fa570d9757e42056369addef79b6b0985675b88fbe1f887f259c854405dfcb035bf8b5965d6d70e7faf8fd50e6269))))))))))
(br 110
(br 195
(br 133
(br 121
(pk 7 21 0x37818dfff8a88e94a268f19a8ccf19f9449b662788342baf77bd447328bb4613c06093d0117b532db9186c470115652ef198293a57e692680f889af537ab88a4d5dcd2752ce3d3fdd113aee5de69478ab8f3cab22b29269a3224b093789b5dc665d26e28278d40c0bc4e8e526be4d31f0288e0269650f59e4d71f3)
(br 111
(pk 8 26 0x1c5c63e3b0538d4e68a432e89258f2327b053bff27d7e27c9a8a26d2e52e3d89ede59db4bbd29cad2b86c5930521b4ca9ff2870b1b9913598bd29dff86ec91fca37f12e1edad7bc6fa5c17241ecebc549efa6479ab5f9438d329219974d1288b161691728489a1131475df7ca7def0ea5565fc496526a7d32ab59679567f1ef18f3e9a10e220a4648a70beb4582d5e022d1136eada93b245632ea59f293efe8babf8bb6d59cdf82d69fc9f3748a238cf3d9bdef13c378c9d8f2db1f3ff3c9970127d344d6f6547ea71b66526d983213efd44def012872653e94a3ecb4b9564d54e992aec93984713db4dec689b29e8cf09ea5c323787b936b64b5126d49f8f)
(pk 8 27 0x17e710f08d9c06d75d10f5fc101fb320d0978ff32050b1ebd20e71f7fe33629fc935d2e68f921e86eaced4afc58a8ffbc4d47ca3577ab1577892d5f2a15fadd328b628ddab7f97eb39388a6abb82974a9571305259cd47f3d9acde7d641b7f974ea4975a855e1e48fcf7a8b4925bb78ad23b53d525740f22cbc28ba2d11d1e572dbd4fe0493898d48a016f3f9d43d7587ef56f95e646b06b48e09b579d16bf37f8973fe8e903dbc5d3d13b9e4547d4e417c89b420b7a8291d4d447f30de6b8f28111adaa4c3995c6435c63d5bb7d777f516f50368ab759e4cdf3abe404f5993f8a9ef238d7cce23f20e506c64e95fb144ecf0ad4982d4b91d7e8b6286cba451ac179864da826a6ff3e7f542bf059bdbe9aca9f)))
(br 121
(br 111
(pk 8 24 0x55ca419d727e94b7375953c58bf285f278a5de3a38a4f8ea7d459d2ffdbca1ca22af5c9f4d2a765e237bce4b07e414a53443a2834b7be7a2a9c9a3d28b14a5267bff7179c7c4f995290ffe299e398de47d3e1cdd667b4c7a4590e454a4f6268f3ebd5a266b8ff8ea2f54eca94a4b38762a4c7a9f47da63ffeb4121ed35c8e0c96ef1439eca84547dbdaf8c2a9347ccf228debfe027d2ac648a750e94957ae3eaeaf335c8ecad4d78f)
(br 123
(pk 7 19 0x51f84ef5569af1eca029ca1e6b8ce08baf34f9b41504a905b779742ba67532a0f58ae1365c399bfeae18f5c529229ae2cd1f6d13a2ca82979a6814124f9ec0507fead347b5bb4d4692c14bcc3abaccbb9997789d949f6f)
(pk 9 28 0x20a9623a6b39e272e93e21915aaa412a357f1dfff0f6be75cd771e8fab731af4235c8e93e37e095157e8b2b5c3adc67fcdf204d732e275ba4b45e5d997e56bcc6ef6cc0edd08b265d3d9aea111faca17997466de0da4d3438635458f8eb23808291e93e35f287aac3f416e64537b48ba4515017ab09af7e59c7e35da5bc6907114f68b0bb429a6e853acde92e73e14f5df56e1fa08b4451f33c2dda75c28475bb742d196e63d9ae7a5e0732f2b824ba368ba31eca292ef49626c8a9acfedcd7e3301608f61fa6b6e6d44603b694c36bb0575fa9055627659335dd2711ea69b317b5d265deeb5dd25b285989dbc45378733a57e4de7e33ac6d75e51991d7ea30f6ad77499e654752524a4f5a914336ddede6dde14dbbc66a1c05f31f87a9a2e83cd41556bb9ff5c3d1ae5f0c020a4d498f43d23f4451b2894b6f979dd117534087e19d5f1047eb1119bcdc5c3b661f96c146a5a0e08e7aab75915c4157e749560a5489ecd8a7f3d89a6f55e3d3)))
(br 112
(pk 7 28 0x273d8593e1b37bff4789b053a8d57c59737595770bad493e25138ba74c6a047d4d3894464239aeb827516cd1ecac689f98337e0171c5008d48e8a7656d79a3d8e489491c557755a8d1e026eb2b1a49363e02cd5656bb870db0baf8a84a64d012f41)
(br 105
(pk 6 25 0x5edf030f4b56ef41deeffbd4b6f95b96f327ff05d65d65053a4b52ef24eee07b6a86c9a2d11030fdae13d4692e2b773cbafa358fafc4e51)
(br 123
(pk 6 18 0xfc2d058542cb80a4bcdd724dee23dacbccdff50fc2a14e38f9ae8cfd338d5bba817132380b1f853e5343e53553950365)
(br 93
(pk 7 31 0x36b50d6260e6472a0f6d59d85165de1cdef11c657e154508e4e386a10ad4ef30307f777bbd1f00e48d77bda867ac8a75d7441527d64fe94b534977a4b0c8b4e77996d56bf05139e857884c915e4dd55b52db7c6a7579c8a71faee8b6cdd125232bf0579b8db9c5bc03ca358f)
(br 89
(pk 6 15 0x791c7a0601e244f5c94ddc6991e487b5d6a4519436b3914440d8a5d4f8043f7f9b49c24cf5a9358a74810e47936791423b7950159e11c0da423a4b286c9a5b01aef)
(br 106
(pk 3 4 0x153c1239f5d165)
(br 187
(pk 6 21 0x6b89ea3593552d9e86c0423d09afb335c0527af21fcca2c027f653e81c27a878bced4d70a74894b52287eab5d198f38a1a93e4db8b1556e8b7dbc99bf)
(br 199
(pk 5 13 0x226064d698f44d4f81b8a97451f7296dcf75aee5d)
(br 179
(pk 7 20 0x5a9ba453fb89ecd24fb142ade4726b27e1ccf4afd6d1c33f8b4d32423b6b5d94d3dd5b365c9a009b4047ed41e0fc7300d4e6936e5c946fa7e9ae8411e4cbbc39b682b731c33a436c534b2e1ffbcdfc2bf)
(br 117
(pk 9 23 0x3f3d9ae7a94e07e06e7d16a1115f4b65d050dfd71ec7ea17be65770fbafd65df2e11c018874559932ef323c8b77975290528b01b3cfe26829089ea7c13629c641f9ebd4dd33cfeb20f675a5c238f68b0cd4ea1ab3faca26f3fd3d0f69719e9a05332f3807decb846fa2eb74f5d708f428b6cc9b6a1e975ef509f5974582d18bac511ccc55814caee26c026614d74061cd773bbcfee8a97239be3daadd10c9f53ed9b15bc23b7ddd45af509ea149b2e0a5b05c8791c02065b0522b57444f976647d11dbf29d6c25d1e5e4149ad4a4cf19b5c8ef796da807e70ded4fe333ff68338b27e2d2d977873053ea972eafe6b19ea304702d7b5790f00c15be5b6dc50f2d49f930ccd45a9ad8a4f9721cd25e5c357df3e0c975d12eabbb0afd16df6d4d6cd96481fbe5164e6925d020acb9bd42c24f9756503f1)
(pk 8 25 0x9a926d0ea47498fa97135f41fa52439dd4f611f2e3ade5b4dba929899ba39f1ed90ab4d8a70fc7b11113ab229d15671dbde326d8fb663ac6b1dacf266e9f2f7ac914f4b23d3e91cda73e535db66f3a2def359be4369ae87cf85554d6f0f27a7cb7def0cf9f65cdd923acf5fcdadf37c3da2829dae477bd97229d344f6a1ff8320665dd4dd2648e7d22d267d6f229c8714b13def6a4cd91351f3e97787334bde89b3c4d379e910ff226b7c0fe29c65ea1cdaee884f7bcd22c91427b523894b550c4eadc57e3863d23e23e2c96ab8b2f1127eda1ccd25de934cb6608b52574535c5eaa104bde4f88e4c956fa4f916c84f49ca11c4a77cde6e99ea5c278f5976b9329a11df595b9b55f914bbc6a23a7ea7)))))))))))))
(br 185
(br 87
(pk 7 21 0x500f15fa846aaee89f6a22f47c4d34cb4d216fa86a0af31d67946ab7ba271690e6874228aeb14c671510e6da50ae845a58af532f7e4fc1350fe0bd59724eec836e021526a89d2c5144bca61ccbfda2d67de9465147cff2e82d8c9f7dc78bd799bd658a2a0be2470d30404a5aed64ba21378b542fa3ec9)
(pk 9 37 0x3d657995142da4f9d20a0551e5229aac579de82d1f0bdce93dbe27c8e1f9a6fa6b4757f7893266dcd12b747ca59a556f539d278bdbe1f88e9acf35d0782c25972a2452f74d958c0fcaabc5eca0b69a24bd178165dbe9a273e93e35435abb7815a6fe143a62a9ce1fafcfe238bd04428fbecba94b149a33bd6783d03c5edf115b8693b5baf40e235f8de5e1f8250f8a6719c5ce2be527c14bfaf533c75ee8eee35e8f63c7751ea9d0c040a9a897d95d8cfa512ec973c35408b4147a81e1374307ba21d78de557552868c83c4e76522be56e89c6508baf52ec6d0c3df92848de728486dec2412aafd28428230d94d762685c673c585d828a10ff5b42d24e85aa7a999a682b7037a4588742b775569a24fe1624e85a7be52e9ac07ae86b687169f65d9ad2594326d32bbe48ada73b2e31543f033caa26fba2dc667cc315b42c521b0b319b0885becacb9149f15f54480cc942b709e6f1991c38de9e4cf5dc227b2baa5f38c9adf1e97932fa1759e3ddb41339cdec2a908fe77f4af0a5719e23c58d5a5d97028bc5a04fbc69954e7d449164b5))
(br 106
(pk 0 0 0x0)
(br 190
(br 133
(br 122
(pk 5 13 0x2f7ec6bc65e21286a76fb529792f31ac4d8a0b5f8e7fe829)
(br 213
(pk 7 29 0x105be92e5365def2e6f38ec1313aa56e0f5a97824fb5489c765365e2c324f95db67388ef9253a1aecb99aa2f5b8eca693c6db7cb7de652db8637e5cc63b6f865130b08694edf5b894a60b6a3b1acbd0a4b29f02c911cae09b16857e69)
(br 97
(pk 8 30 0x26cffd5636af119bc0282cba2794687439f904ade21692b2914448255284899e978f5a122c9c6590b65213cab4fa3e63452a79315285bca14fcf292ca066d117a91c63fb711e87e9ac76e709ffa812ca87e4114f6a32b88b88f49cd9f84fc61b0179de801a7e1760627f58f619519bc4629978aaa949798887f97657c82df673914b205341299fd0e370e3b1182c32fb27e1b79db8239648af51623f513694ee225223a8c4dd97aaf685956ffd05eb729a4d66845acafb7f556791ec32f7a4d7621d291ee5d951f7d819ffed0be485a14b7238aa255482c44b7f9229ce02d51340f7f6471e7595d93e5e179ee840c27bd59546b77ca4ef9425d27e06d16cbeddd46ff365db)
(pk 8 24 0xde175c53fb60981682a1048477b793ea1a9f7d24027aab0f6fca1f9114e3be61a520b6d943952c8fcf9cb8186f27cd25d51313bd5b4fee3beb779b6cdff98f805d94947cfb09032c9ebcd7709ff77f123e6f2a87a7db78524b8acc9601b7c7e37b6c17565d93c3ad349f37c6529d1606a35dde637c9ca10532163bc4d89a1ec3da6aef37439915f6ffc43d594377135bef56cdb6bf018ff8163e3ac552ac2b7d3595ad5b9c7cce3478c2ce5f8dff9ad70e3d80bcceb5d095a57ef562ab89faf49b79c729344abf7ca2d526b403db37e857721828f455e637c970e570a4fb4d22a53873135fd46c547dbc55e6db6544dfd7a8295bb8a5275ab93f7a0a9064bcc16e1c938a137ffb2a4b4f89f01de9aa2a88b49195faf4258d3f))))
(br 121
(br 111
(pk 8 23 0x4109b8c27d58abcbbf89faef1afd87318c5af54a406ad8a4386b5602a9c33262fcaba11169b874fc7b2a268870524f8a8736f24d058768d3a1ca7db147acb8d464bbdc44a60873712a7f285861e82e518adefaf9116fc9301da37a973ebeccf1bcf609ed5c5a6ca22b18f6fe37f3eadaa22fb95ff8f65df8a1f9fd25825e7c7f1913fe891527b9e6f4a7219439a91c678f65de94e35ab285bc8a27e3f28771f30f3b2ef9710c89d163da687ef54a49f2a0947d2799ef323f8c476551)
(pk 9 27 0x1d86b5f82aad6711f8a1854f4d5109fc3f33c8a7394231d08565ce729b69fc3f16a4cfa23e9b9e0d89b119fd32d08894db41faee994b0b982537c86b6539c9491ce1c0fa9a7e708d8c2882867391415340e3d8294e7d374e7498edf211fab094c4404470c87a427aa293f6d97869ca5c3829ba4d210a5a98c4d1a9362f5dd46b76d150af513fa6ca1ec6a9a4f4b73d772ef27cf469b57a945ce2685226a2ba21cdbc6fc505526da6451e87fce1c2aee7f1ab452029dad5843b875552ad3ee88ab2bd1bff73d2979f13c31429ad4a83fc5113f511cd517abda67d28c6aba696db29e8fb7e3ea68d7ce0551628381fd1bd4733aab1b2a8c0b13178731ac9ee8b159fae4a4a14fafcbac61464f5b8a68a5d4116b6946446c4500ebafd165d22f4c289a9f84388c8ab710da451d729887f20a23ea5593e50fd9145511179f7ea22b4a53b4d941cd45bc9adf2691a53f0297afce2e734d3f5ea45c52524545b157e239ab4c29eb))
(pk 9 29 0x8a92679ce5d05a4f5baef29744029a010af7be403c74de61f9f31f17efa92f550b2e3e81a3e47c8ef95beb80bd7fb23e6991c9ae8413654900e47af3ce156edbdf1348564eb00a480c159f89207acde5b91ca60123ea1b02bae53816a92f34d34feb54b72102d78066dc958407a652c04d38b2d04fcaaeb04ba53bce4d3554b82699e7824cdb82b2e4da10a9dea3b0c9ce0991c5e29785f227e840dc4cb6e11e4ef894a7ed76f925bd5fd375ef775799eb25b60c7cb722c9a14a62245f59c4294a450894a6af16a6ac9ce17f585b320601c90891ccbc17d6a1dbec5819164a73a8def6abbb66e8b6c5af934885be1d94e85b44c9e9ce7d10829a6dde67591415b66979aad7524f5fb5f9561ff147c4f8c61e21579dbbac3f3ce4a47f2ea17c95e3d239ae0675e351)))
(br 111
(pk 9 22 0x7b6a7aa0ac9077d7ecba264722641252555e92b3b1b7daafdcf892257e128dabc52f0b1b4df47d6b8e60bd35263db7cd3a92736a4f114b0ac4bc30e6eb54bcebb349f55ebf3d55292c50e68f9a57e4713fd8df890db5c9f11cd77cafc5ffdf497ab4caba2de456f1bfed9711d278649f69b884737aaf5c65eadfc7f27db486f91553f20fa8dfe647df61ba9fde6e2f527cf6179f5a8d7c5253ea2f57aec8694f9437ffe13c39b9edae2cad77ae3bd34c9f37dbcd4df3e536a473be94c2fd3e5447357d88afeca0e0e66b247d0e645d7578dbae14cbd138f9952b3d9023508e6acf8df23c925329c796a894e293728aabf6303fc6df3f9a8d5ab095be5493c4e8e29be1f9aff49f6f08e4537fc97edf11dea321e9a89db61f90d977107b4fc12ef496c6ab3f873b21ad9d7e1b4a49ac9ad5501de1dd90d9d29f630529d7f744a5ffb8ae48a09e543988edf650585535a4b75ebb9eb2f351)
(pk 9 27 0x391cf9d30b57578cdae92b2f522a8b2fd68225010fc5bf581dbe2d0157b43a4b2ed46a897de52ec3f4962ac81d044e2544bef6cdb4157a69bf84eb5480df8eb23be85a79df595045e890a2ddaa251f7d9f7196e0ab903b2757bfa1959cfee793e2bc47a1ea29726f1090489416d75fa98daa2a0dbeb579814e283f1ae3698534c5d6a69b7bccd26620f169bed340a6987fc4de75fc88ec2a22e80a4db6ca6f3ea8c47799950c7b8ba9a57175eaf3d5b2e27edcf38fbd6ca5d6d5b9bc42019ac4d517cbd4552ee4d7cb08b4a69365ece5ffd8aa9677abec9f55935a874aad9747d35eadab76288e6a575c4d1041dd6da239444593e21973da63d199bceb0a4a673f14b91cef402afd6d29673f1c6922d01448dfea2a5052965c95fd038a93e92bb0116b6da97fbe2df8fc95fd617bd48fdd))))))
(br 105
(br 180
(br 97
(pk 8 24 0x2dc79cbd6e33226b752ece86ef5a67774396ff25d2dd78b40f052eb2edab38b49457e5cebb7128b4af05ee81e35a06eff8ec16b7057cb4c7e341aa944adda7be6e61acfd7c896fc92bc3dd2ea95b84f71453c4ec979bc54279d67b7dcf4eb451bf9e49e4255d18af2f5717ccc738496cbdd3492e8be9d7d05f6e09a4bad52df2f95f12ca3dcfb770075ff60780c932d49592b93a1e9787b94fb0902e99cf5922b4db32265afb19b28bd7767f5)
(br 133
(pk 8 27 0x4e00c765f7e898267394b109046807d797d7693041329747de744d94551a57f3c1a1233df37da4575d157beb65f8bd27b6d951379a8ce704d772e885cf890b4d2823f2fd2625744ae4e69578b4bc2b89bceca5d73d27a6b6e673c7f7a6f85a07ae00eace2572751bee93db692bbbcd6773daf642d0ae0fa8094d71798cc136bb9ff61e8556dfda26f32ea487bd722504bdcf1365b51d48347afbeb0beb221c15e8f6ebe36e104fe06db6f75a26cab72ff885)
(pk 9 27 0xdb1c856255157095bc7e37fd8240a28abd784bae7f03029131f9fdafe63ec0f9e715d5dd95467db7d8a49c53a1478bcd4645499bcdf0fc9d96dc5701f580bd5c94e7348f76740cbafa6b84d896f490d5dd6e1f8af262f65d477e24feec83f17efa574cbe04f6f0bc6c821b37928331a3f0b75ebb6d7585168de1b12c495ff659c1f85b7041b38a96c1eda7384fd76e758d79c3fe27db7df8514d32e0f7050c15ff8cd46bb89c231fb29cedbc4c4ba31e79e8bfe2be04a7f158ce0f15db297528bd43f11b697c5a8937ae65b87a93d45ea28ed175bd13f205578b5126f26a7426c106d58b7ab016fcabeb57c12996cb76255b9da61bc462be6748ceb6f17d3a17c4be91f07323bc72de2503a5243b5c3da2857cf2f843ffe3ea74fe413e83b27a5ae76ef6290e60ecd6b7e730e78abb750ac7b1ba81d763e8730d60a2dffc0f27a584843ab83f1ca74ff560f639aec14123dfb3ac27144a95afcfa8fa4f1bfec2b093ff1ed5c2f392adfcf9f573c9d8906ed6503bd)))
(br 190
(br 133
(br 111
(pk 8 27 0xff6a7bffdaea9c161efdb1485639857c5f76d85b943daef6731bebc2b4f4b08aab3d8b41ed14762535a0a75086ea5dede2b57b39cc8fb2b0fe3e378244a861a5aaaca4209ec5694aac8ad55c30f67ae2fe1fd5e6dd43fab4d62d52e7f8f61cd9cc4efb1ea3ef21ec6faf21c41de2b3170ed6b5ceb316ef2a3f8d6d585a54860e643b28383f95d587a8b6ae21e932d5561cebcab21ec8362d2ac2564551313b876557)
(pk 9 33 0x2f2de0d796d76da0f4eb57ccc4d268205bd118ed673ed3684179596c0b5e121d815d6cb8edc685b56752c4ceb8acae4220f1267ada42115dc57b5ed76d5bb78b904addf6453885109a455389eacaea0d1f814afbef50730492867f42bb70e456d04a4c1cf7f8bd6fc0a67e45e26fa6a08380b132eabd49826d0ccbd4550d410ff9750fc4eca7a8b4902d95fb3a6f2d389bc3ff3106c9751f70ef35d9cedabf37b7d7c1b2bdbcaf37a69424657e7ef55f89a5a3141f337dea898495cbfcf0a12b1ee7ad73ec55ca77545693c567a5d7464fd539465ada7ace61ba12cfdca115ac86df78ef1506d46bb70e2ab68f77f9905a7a9a10f672981c24e8cf4946f8b28e4917ff8178b287a1aba046697435ecaae22cba3d9aa37954affb3ff45d70cfbab89665c524243d35dbc46ca8b3cffd86dea57aede8de710dbecebcfcf4821257ef82c460aa7a8bf53d5be55515a85760b0db3f5fe7b5))
(br 89
(pk 3 2 0x3ec7e03fb57)
(br 121
(pk 9 25 0x519bc9d057c434f4a151b13af8705b744c06439ec6bcfbd5134135e8403fb1e95625cb99d5f07aa16f0aa3315bb29569331018f454fea5d9e22e5968230e45ade2a5339d967a0b4f40ca58ce9693f1a1ef0e1ed27b5c363d17852ad5dd6d49a1465e67e16acab51854f657825d20f3d960732bca03814bcb97f2f83d0d6a2acb1587301b2eab35a53172fe5f6faf0e717e8d0acb94b157ac22c58685e066b04be0bc2b2dc388ca64eaec8482ba0510eb72b5cf04c0e7394d26235db8775b496e5f298befc82ae410dad8f3b488675b3a39651eb52f9d63634ce86df807f65a0f6de4a12388d508bb26ca824dda0ad27466f1ff2c6f5732dd60adaa12a711e9c64cae2a6f2ed5e983d1d60a8236439b3b7477946c455299584381857c5944a02c5b2ee1c3f12be4d694d42f5019d666ab3fffdd5038e3ea03136ad5c45c157947a6f55bb78abe2ba1515ed51)
(pk 9 36 0x188b5c47b79c7baa5f2eb6594c0e52c6a3442df26a08fa458fd46994ebe5975194c0e5f16845abe29deef5bbe8d0fcafd710e2290bd40686eddc380d3af92d89fd081d32a965ca17d13dbe17edd9d296dfda22f5b885aa1931f60b5656b40af0a5322aecbe25674bcd2fa13c9d032dbde0fc9db5f2a35dcf957db9ea49427d5d1c5132a0b65d04be67a3e2b6507eb7ab75525463982d0365a823d27a738296c42fa936a26db462cb24f67e26ebdb67d34b6db8d690e2722c3f67873b21688a82cb89ebf9e35209a5f55c2ddbd3acb57df96eab6f804fa1eb49e2dfc99d318b6fb56d0cf6a3f2bc3f33d29158ecc5d6cbfdc6b242abb320abea6b2cdfe2285f43f65b8ab9130236b179dca1bc7f1178b3a057ab3f5489442071db876d16b7c5599b74a5a85542cf297ab268cadf9692e8ecc990fc9c1b116d49f975f262eb59cb7e2a10dfa9aa216f94b2e62734aa52476bf9306d967386943ea3559d0e62b55b79a46fe1d76dadf5f89d7f4c6744ca4dc396a75aecae216a963d4954b51db2ef796c7bb6c4269179755e5733ba60d5f5fb7c240a21b7d4ba3ea1652fbac12afb7510baae4d73c43afdb4df2d33afa92b2cb35fb))))
(br 133
(pk 8 26 0x3dd58ccfe7aa379c868fb3f1186cba0b49ed71cfa38f1b7886cbe21578b512d71ed7aa121b787b159937dce5ee520c92ee717f9efd726a65a1c4f6451afaed95059fb3a923da3ce36533f6595089cba89a4b5c7b571ae169544cfe12c7d573213795e692e28f10e269bef46f82790a1fe67e6f0ddec9ac97aae1e8382a4b29742df50fd762e99b68af4ca6ba116c58218293cbace96eae78f6bb5bb2b681fec3fef4242cc9d7efb5)
(br 121
(pk 8 25 0x158d945351e571390eca7f285049b24c8ce3f61efbbc7486b899ffb886d74d324f8b9c7d31dcc7df15d4ffcce9132636273fa3d9e28cf5a9cf3f88cf614eacfa896d1687b2309b8215a8a2667b4ca85da14179d16570567a51c7a2cae7f3a4ca461eb3cfa1ec48b50f3f15e89312e8d694e237d88b2b0410f42caffd12820f6565544512ec783d8d6fe141e951151f157feda576a0535fb16ff626955d41fb4d44d3ca51ae8ff7713b78d42719c11ff42d3056d09d3bea24c0719c15d47cbe67baa2fffe2f1534d345d7f115ffa742eb797d1f3ebff39cb)
(pk 8 28 0xb415b57ef90ba4d69d7ab6b7daa4ba26ffcafe642513a5d991f8faaf745f2dabb6fa4a85341f9f59e50e5c2d0fc9c22dbef789d963f50e99435ecba4c98d64b0557dca05b161e95edf42697d5f0a11ef167cc9933976e5084d25d1039168a6ba1aecbebf34873138f4bcdb1f41388ad6ef9511a944a97ccda996de926aaf3d09427a28a737a8240e2d7996f1f138b76a8a7d0fd04cf26b2ba31233fec37b505a3e090391413ca2d73faaedd4b8f48a7e7ba2e2ca67a09124e7c81c7e2df8fd89d92cb9eb646f7d07f7ef38f3681d045a1b57b2e7390cc4b76ad747d127d57)))))
(br 100
(br 180
(br 117
(br 97
(pk 8 26 0x6a9f5be4eb3f07fc0c36f5378dde93228642b3f9bc7a35f23b52e62b72872741a322efab7fc30ee4c9496ef1feecfba97f387786fdd8d7f5d675bea7e95ef0c0293d75805f5bfe1bcc8e0fe4d778a21de8a5b8a7f2df317aa4d847f27c3fe9fa473ad9739c2e1efb0dd8d550e16be88ade278c35e147d7cbce0d1939c7c8d02cb87e2d0b7d449a6b54e07be1e8473ef86da777db8334b9e675bf8ea7d52ecb89e6130d5851fc238d25115bcf61f409be0252c3f1dbd48edcc1c11d43b398b49f52e6f6e6e7bcc1365e485609f2657275e67ae5495b)
(pk 8 34 0x1ba2fc6aecf22294c0e05b6c2066750ddd444c9a07294bb2b797e27be9ce059aafcbd4b600c677c62c30bf17535fbfe348eab7a8eef416db30df71ebe4e76ff58057a5bda75b6eee3ea7423f9808efb7eaf1289cde9aca931db09cef37a96df2ba00e0585f41adef50a17bd64705512ee7d6d1690ce76f87d89813782b6cb6f33a847075d7657d39cbdf90c93af32db7ca36e1fc7a22be44f5e9bc14facb8d5b96d539447e44c2981cd20526daf575b2e4e81aee433113829f36e75a89bdb673b7cb6f3a904dae61d5eda25299aa8d55cd9fb66930d4d6b3aeefd52c2f5169459404cbbe058c90c23b1628fbb99ce010af32dc9))
(br 101
(pk 6 16 0x193ed58f54ba68a9c65141cf2b88327751fa8995057eaf6fe2851894e907ba065d19bcc4169bd)
(br 133
(pk 7 19 0x6537d078aa4de2744dea2697e34ae7daa75ce3948241bd2385e252bc95d51f6f5fa2aeddd553b15522ddf22674b79cf523fc98a449bd353e0602aef847f91a696cc0dea73bed9513d65d1b48e3691d523b6bc9bacae01f900e977db8975a81bae0bf35bb9e33)
(br 89
(pk 5 18 0x6bb14d7759abc5a1fa24568fbee5d657d82905a4b736f873)
(br 122
(pk 3 6 0x169d168735e914c3)
(br 174
(pk 6 15 0xd74528aa714439d788b7e2f73a5ef9cdff1a5e8fcc21fabe2675b51e4a215d7c4818cc01c485816bab7)
(br 194
(pk 8 33 0x2385a3e433a43f4e721b7cc3afdf72b8f692d35b98aa6182527c362a91d1274a4b09eeea451cc1627d7ef25ee10309b2f48ec423a24f401a7dc416a9df725239986326b916ac07323abaafec27d0c477db08aaeb1ebf84523e52ac25ca1faffcdf4554bcfbedc4b63dc515c15f7c8ef3f1f7db5e497416eb912474e9d77702691c4a3512fb11f4fbe9293d9293d610f75c0c8faf58611d8bea2f40d52278c3ca0b2e88b24894e9c85dc993f04bb2e82ca9f0b42931218aa5d8d98766572ef737863eb7d860d2b87ecb9dde4e88ece83c94a1cba5b6a33)
(br 188
(pk 6 21 0xbd3d6f82cb661823ab8e479af44bed0773226e35644a28189a3d6f23f244d89fdf135865bc52e8cc391f289a240f14d6bd56e336ba745751287)
(br 111
(br 214
(pk 8 24 0x1be35cacb9f4e71becba9a097bd4135f8a611cd69f51254e043794d5f6797154e430ca292679877a688a3a4454d4a4adb753cf9c875b39fc1a652b32c98e4bf6263cab8d615c8e2b18672c26fb5713eaff8f6ea9a37e4de1b5a696caaa7f5e7a9a456021a3ee105bec725a30c2b8937a88eb11da86b29356240470c8a6928afcf475b88e5f6178e5f6325112a689ad52b95e511ca527b1b9a6b783f8d6e6febff6d7da6b515cb6f422b5ace64a51f1ba9bc86ffc4a758e4d2c4b7a12e554451cc3bca244809d2791c8737a6f288ca7b97ab8e630c7d1ac6a757fe6d3d1f4b42f7fe3ab7df692c731f4e4255ea185f763c9f4bd3c9ac4d7e15a2bee30f88a6398451cc941cfff3f9ec61abc2c0e77aa9cd4a29dd7)
(pk 9 24 0x17a47eb24b4985f41b05ea8907b260d71334ca4bdbf2fd861e7d3e394d7fe3db5d1594c20f46a282f22b7ffe4d7f0c6ff9c87a2aa230b6fdf616de9129d0586a7a2544b6bac2ff90f6fcafb988a22a6b0c35b7a61b4985261fa02893ff23b69779855df3136a833ec39aa690ce711973548fe91d258649f91694d877d5e1b9c16afb1e63effdc4251ee532858d4160d9e51f5fb292bf2b7dad2267d618d57a3530ebc9a2579f7fe13f09ed4f46561c7c8e0b534d698609f7c5a7dcafbb8bff1ea2912471db2e6f6d6f82959d3e1ff2a6acb3b3e0cfbbc5a6a88fca4f46f91c7afe5e82f5c1ffe29222b0ce7144522505ea1a1ad7e8f7760b39dbe257cabd449226eaa6673ffcbbc43a5266ea128dd4e901499271de3a82cf228a748faf5527d44a4aa710e94b29bc8a748093ab39c90c73))
(pk 6 20 0x7a9ecde1ec2c518f974e324eb6a9e47221e51693eae33169f55ebd6f0c83ff569492535b9943a26826193ecad46aef8f48abb))))))))))
(pk 9 29 0xf50fccf916355e6df9315f89cd3051780bd4a62d52e7afd8211686ccc9068f5f6239a725bd3a09ecf2480be82eeb82d29628bdf66e9346a8f62b238479219e5c5d3d6a3eb3e84bf5bf12b8d4b7a1ca1bf4c23d0bd57e690fdf6e28fe587d1eda9291a9e9f57514353785c494223c7a08af0a5727db577613ec57836e0fc26f90da169262991af523847a115e564e8cc9f8922df3a6a20fc35d35d11d251f448e51ed7f3284377bce4cf439d709e50c581c667ae746522d2e0249b12d12613c3f5fb9eab3fe2cd66ba873f008532b787a9a357dd32848e652f0f60a3e1e9aa8414bbc3989d6ecb45c79ead304ff35717f1eb747d29d5ecb136ca949ba4d35f178809a6b681d6ece80a52d7fb1a627bc34a48a3344c398bc0e6ebed95ffb895d44af1981cfa2f0147c4745add3b7a00fc48e6a288fd8a4d65b2ef83f179120e2d355592729c4cd6e0afb05a65bfdd))
(br 123
(pk 3 6 0xeb01af5a602b25f)
(br 114
(pk 7 31 0x53868ac42af6ccae02da930bfadc5a8ecebb77996cc5df7a8fa0f1d8096dea470fb977a8b4760304239397799f34c032387339cb68989c72f33e9ad4f82c6b123504c045aeb2e67397d5e39139f7ec578fad40c8a67df7b67d8683d975b9f5d6393139cb6db691f41f2577)
(pk 9 31 0x238357d30dc423f455c7ddb1296f4d1f798fa5a8938c1178239a61fae5de8913faa521bef4d23b4a5d652ce713bcc05ae1ccb65deab3d3f8d5142b91f7ce3dd2242c6f0a268c511d5fba250870335e2381d5d296a54ebbc11f7d53a7cee827b53e6ea9f056f0a9fff2084ab93812b9804f4face473ba93efb2e7380a3ffd0d7ba2d349737f4029f3d314eb35e08088ed4d2fa2bdf46a4793c26c1451beae6a2bbe9294fbd47b120a589ef57bbc5a0f47c055c89b147292fa2891ef984d23abc8bc418a9fbe84f4d6f52aa84ff160b534bcdc4bbc4efe25304d711cfa11f4cab7f35ebc699a75cacce7b984a6b8fa9f65cd46b4dbc348d5de11c4ecf80f21e5245c5bd03005f423f75d62537e24fe0b241a25033ea25b7554e721ace0f06bfb1489b0e6ce9aa073cbff55b6c178fa56da19037999f04ce71d96c4777442499bdb46b7da8df6e35e2a31f5744fc95f5dc159be57758b44a73a248f84c3207c54974d60634ae67d5d9fd6ef52ea8c1442dbfb1bc9f33)))))))))
(br 171
(br 120
(pk 9 34 0xbbbfc1f7e1662327cde1b2ee5e392acfd46a3b2932b6f31f4b6c527d8e7f4901a261b617bce779aeebe61a4c44cb54e471fe123ea9e9bac994905bcc4526cbb19bfe47713e1c3a7c0ce1f8e98f5ff9a7e61edbc3d27e8c5f69adc12ea3056db1f5c4399e6b998472a11d466e3f8a94dc3946138c34d7dff96fe67f6339f11bce8b6f5f8dc123bae9b6c53747a29e56333dc427d58b9354362351c2cd670f5bd16bb70e21d97f905cbf889758df20adb0f299bfac27fe64c179b98ebec261db1510eff0871cf93fd67f153111559bc032394e0de8650905bd05a485d6e5f8906a82c48090aff55a8ebb0bdf5f20565b88ee89e1cd703bd0ba482cbd2383f1e11cde70f77df1ffcf18a37312ad4d2425bcc3c4a432e85c997fb195614eb8f18af9bfc3a24c7cfee8d30a22897129a4cbe2ff3c5ef930c6f090188e9d)
(br 110
(br 133
(pk 9 34 0x1be5365d6e2d2d96e866b4259aa253af7221c181b058194dcf2baf4b38c2fb7349726a90772299dc695e7c809693f2fea6936f633ae08df2e49fb186b12adc8a0cad0db1d26c388c00dad7b1d26c882d57bcf24b1b1d5c82770f0683f6aec03d56835686c82de2d5bf5b688de6bf2da4ace8f0a0bf75bce12e336faaebc8adccf6386b20c19cf0348a8edebf33d85562d1196dea835bb7cd212d8f26b2499dcd52bf72410a255dd18a6df6395e24de4d04d9762a52b233798f70d67f0d59c7533c37adc5a1b593df071b5478649faf490d47be219497fec7570d429357eb70cb0a4978ee0d75894d52b41e9333f6a257603d9820d7a0ec894c3972a337e4c665b355a8b60a6abff156f6395cf9da895dcc9b475dda0d059f87bcd25974130caa4776d9d606c283568956778601bfb971d5ea67f26219185deb1ea7e0d6f8d93e187ebdad524b65597a26db5a82d8cd5119d747cf7f8111d69f10e6d67bffb26b49fbd5a9d6de3d03d4db93af1470ca9f88d64b2e0692cc373c3dbd5dd7e29f980776b72b91c39faf11d76c7448287c353f8656e21055962b8afdf2f32b5243d7a2c8843d253e8f51b7f87)
(br 121
(br 180
(pk 8 30 0x2dcbd6e333faacba031bc0f1cc8edcdf7d611c5eae08e5ffd2ddce0d5db43ae4a32504d5101b7bee8e7c9291eb5554f39f1d76cb935b901e9b281ed0f0620d4d6e63a1806d3dcbe957cf3e4b9717d975760fab95379aedcfab6575b50a1dbc28ee7c8a207120c3ee53e0f820a3b74351da1d675dfcc98cb95f2a0a24e71e8ee0311cca4fe9935566e4a98bb616ec3aac47eb6f0733ace749935a683b96d8858d4c2e84b88fa1c41a30d0a3ad0df65d2990772238de06fe0d88eb93ecc746abe783623331bc9f6732870d6576e61aab11cb65c8c3bf8dfcf298cdad7823ee466252e45abb051dd12e7ed24c9f1dd767d09)
(br 185
(pk 7 21 0xff44b1a189609870788c76c76e5475b95cded3298399047757379a905fe1d90d740d967e7bfaff378de42ab9315a15b9af0cc73f15b91a3866907884d563aec8e6b9af8afa047c4056f27db94347d799e73aed8ea2478a3262f73c36a3f9)
(pk 9 27 0xee1a8af06932f11bac55bef3cafcbb1caf8f2ebcd4c0b462ad4d9711a8f76693fc3b926137673598ecfe41fbdb92ce16bc4a4fcd53ac6ceb04da7e6b333c24d551c6b31bbb02506a63fce8b7abc112617e9a995ed5675d8ed16f3b72afe5c39d63feecd24d29aeef31ecd32a57d5a2cb3db8ee758770ade3fd5f8ca349a0cd50dab887f23ff1c3bf0e6515632bb1e3d4473dfecb93f3554745adcfe2515d73b46297275ee59715a46a6b71d9b9932beeea3129068e41211f5a42a8f6a997109a57f7627c6f3e91a8d8fc39d7b4a3d9c8e75a4cd22d387b708dcf635320bf99ec727e0ddcb15278f4b93789e73c2931652a325390e0d37d1c7f62a7e27d458e179091c4984b8697277146dcafc11d736727e9b923af096f527e8670e82830a5785e4661dcf63a4c6c54f3d077972a795d85045e433fb544fc23f0f760a6de03c7187ab187eb10cc39a739957cf1bbeadb14c864a28dd9fd47f2087ebda288bbca2dd370e0a4d6363bff0286d9fa4f5c760570f0649f9bec759aac5510ded81b936a57ab927b46af545bc327e8f5fd41a53a8d5e0a1b34884b9168956782351527fcf7f847109a9a5675b91614ff70ea30286eec432d1aa777d0f)))
(br 123
(pk 7 27 0x5dc548e0998675fd80d6745adc77079cecaf3052e8591eb62260f4997215eb239e67715eee1d5861d6ac140b1eca05ae816242a0667d798e8fe1c89cb95e894d0a9ca87bfc2a6f86aefd7a601f6e7fb872da26cb86aceaf8c2bb6f9)
(br 105
(pk 7 25 0x9329aa779f26b7db36a35711b2bafc6bea1ecaf0fb795f9401f465e13c9a5d6b132bcfe1237f0e57f583d15e793d314aeb2dbbe5bed42e8d933232a66bc14de237d0f606e7a095e7d89024fae787333dc3a65d6d77bd17f68f)
(br 117
(pk 9 26 0x65d24c75723936a75fad9adc2397e1a56eedb367c423953ef819b4fbef186bfe2bfc829b57edf73a4f38733db63d6b9fe7d7c87c2fd4feb37d5d7e9ce93c8e1567adc86f780caf090c9fef9716dc995e03edeae0b460570e7f83c2a0afa89cc98f94e1d267fbe48603f31f4156c1ac2b23b3fb9ea399f8b8649d79feddbe16c6a1bd41a36f924c3768930f96dbc0bc394c0de1d5ea945b2ef96faedcf0d92686530f019f2568e793eb02604d476e442ee5108b585bef949e0b7ab2e6573b895ee1dbcdf0dc93e50c2e852e195e44bf5c7ac6f13c07b301f46738cc536a95f64135d9ad03f87088509e49a0d765370e0f37b6d97f79781597458f7108ed520373c120ddd99f612bc5aa6231537e842a6de5b0bd5efe80c46db27e8316b282a198e0a8b41b6fde4c87c055322fa3defab229f0ebb06876b7e1c3c3efbd0c5ced0ad3d5ba268b49e0b6cd27ac5a5782d6e3b33e0a41f6b972cbbe0fea6b779f0e35768b5bea32fd22def523b5)
(pk 8 26 0x2bc8e2279c493411ea72af93e8b9ab6384b1ab2427836ede6a693d474108f64934154e3d39deac2ff166bf695f1213e0f0d24ecd78efbe3efc821d7ae5bc7a4ff3ee50513f578470f04d97053fd6513c381e27fc3cc853252bfe0a8235ae3fec9042cdecb8849aa3847af6f95f2612c4a4f091bfea905ad50f5f4b4122d3f14d43b3f7a81f761b04877e1c424d1079552ff134357877bd4b57e5c1444078eef79bea729a647aca4d65c12e1c1443477cf5b50af2226beb570ed99fe54fd6358275cc8dd09db))))))
(br 105
(br 175
(pk 8 25 0x13dbf6c4d7f4cafb269cd637952bccfe78afd312a8eb38d66988aecd5590f6a05ebe9e0d5bbb7c78d2fa24c3c34d7d1e377b56e6bdcf2ef3c37d0b35f568fa789d2ac46f3ea9fe71b5bd5c07d7ac95cd3f96d2ecacc965be579fcbe2fb55e68f53c43b795f2c62231d9f436679aabb594c9d27f6d7ae517db4e765b28fade2f84e38109dace73bcfb32d988d6ad47418dfb4bbd9165a86cbf326d2a04c7964befa530a578de1cc2fa647b4c240f5729f9423a3ac8af130db7ca7c3834992a172f92764f2c702eb2bb7983cf3262b4f06fce03ffa62b3214d334e4e8c5f8f2672c6a0f7aab8be3b7d73dbeff24c092a5470dd7b87316d6f227cf8924cbf468ccaf99051563a27bafb)
(br 180
(pk 9 28 0x3ade76f8ae5373d7a7757c66eb4d6d4ebfb086891539ceb31bdaf0d1ba5669ade72f86b7f6a0c5abb79c99b5dd28dbc9d35577c45fd3639a66e6bdbe57f5bd416172fb9ea23bbd65b0a2e512a797d642efbcad3ab5182dff8e4dd1549bacbab39dde795c0ec3da98aee2b7a37fdc8997fec2f0a7da8964a2a78a9cf5f37f11a80fa305bd2fbccd6ace538944be5e97d771c5eb78dfa61cc7a0a453a7afca29d37235af89b715dbeee927f6c7147297caf6f1bf9e65fac15762d79818bdfb53c24ca03c735abb050dadc7b3438f61b5d97efd496a6984b8d4a9245cbbdb65eddc629d1ad903c1fa86ae55998ca5fbd1cc6a9a61a9a6f51bce1b5f848e721d78bd6fe7886ba02bfba60305d5d760973cb92e93a5bcfc03fb7d10c3139f7a1eb505958fbb2ae7f3babaa78a8b9ab28caede35758b9358532ea233af5dc1)
(br 190
(br 133
(pk 8 26 0xab0f4f6e1c6ad5ad588ebdc395fb30f4bec964732082b1c39eb53558a7ac39ccd197ceb316f0f5358e578f78a4843ef8b5b91fed698aed9a56daffc26c7afec71fdbdc38730317cff4a7310e6cfcd55db3415ff9fcd6b87b38ff15952e85c2fb7de95e1bbf07fc995a1aceb5c946ebfe8360ceab118df8734a73fac86ebf9e39ede6a88d8e43531ffe610e8d7ef3496736694db58eab57)
(br 89
(pk 1 0 0x57)
(br 111
(pk 4 6 0x70e7d1f79e75bfdf2df6d)
(br 187
(pk 9 30 0x3874eb78f526437cb56d1599e992f79eb2c76f95c8b7f39e867d04b8ad5f37f34a66a837c38be9f91765a9f27d53d64a7e714732148be5d3eb3d262aecbe5b6dc94dc3b16d132791cb9e5f5d570c5eab21afdea93ce1e9e9329b6b8e38ab6528d75ab5db55c3297533faa94e2b6a0a5265715172bcfef51d8ab347af973c0abe8b354b933ca657aeb876dbdd30de5f4cbaa0a455c6bdf2dab2c7f3e18e14aed4ba3862a930af436af3a4bafdead9869aaffcd32ac705bcfccb7dcf7f8cd49b8737be493e2357149325abdd334afdef79feb0de70f8f7a4e99eb289b6699052f6ac54731cf5f29b6fd871af7fe53bd63b871510dfeda57f3c9d0ba885e57afb66e1ccf4a5f22affcaf7f63ac9973872b436232ee5a831298a4b31c9b6abf2d8d7e45f70f9a4a45bafbd15d31bd4cb326df2bdc3a67ac5ffbcb)
(pk 8 34 0x20b5a5321ace62930d8731e90457cfaf639f47dbf2ad4441a33fcde62f563b355cbf7af932afc765d0a1fab2c733d7e5715f06e35649e2e2764b8a988bf2ff3906230a4de1a85153dce25ebc8876d8a99ec71ca4bcf96518861b5f5d336ec5fe7842a6fa07b56f51bbd06992f2eb9f05a41af896dc825cd25c9aac72ce6bd5779722d5f26d9814cf63a895fd605df5568b53cae2ad9bad2611e528975cf7f87fab63a2d9443fbf4c108f70d662f97a9a74c546f995f95cd52bc14debd298a8db665139f7bc43a2cd32d75f0e69ed24db905119febb669cfb871e7af0fd8253638f72fa2db4fbf6df)))))
(pk 8 30 0x531029a90d252798814258cc557516679465ce99a6ca2e47b9e6243572dcc4b99944a3d2661ca6df4a4cf05aac2f1373d6ecb8f62aa21e85d8fbd494ca4f2c3d812d3bd5f0247b6533d6e2a6f3545b7ddd4cb2cae5339d261747fd8177237e0846be99b35ec716e7b0bbcd975f97d965df917f345efc9add9046ae7c78e5ae51a09a958a8e9577aafd8e21f7479652d5979947a6df5b9a75669ccbfccb00a626a8ec36e79fce76876593f442cb90d125f23e976f2efa65e9adaa0d7629e6944ff4e8ff0d74c6a7abe5773c1b5306cffbd3a413a3acf4da87334b1dc512bede0b9aa49eff49665bd5dafd6e092be598fe70cfece77d))))
(br 200
(pk 9 34 0x23e2b0e547a6a791ec34865eee42e4eb6d96994f8474185d77496d9cf64fed18d6c783eeed7be57607f3411ca21a73acbcd97775f2253557644a68f4c93a2dda5e9d610ebd44a83e6a57a744ecc97a7a11eeb2d64afdb2f7736e00c11ebf2aeddd34b07c366f51b72536390df2443bf98b5ef5bb6d1e991456d97be2744706b51ec4625218435bbd7751ea30966aaed475901f3cbd11c5a1777596990d93ae7af8af5b275fe0d1bc3e57b9e4d6390c4a6a83ebb1ce430d3e6f7685ca97b771ab3c43cb8996393215b50f955190ca25f7f8bdcbc43ff2e599465af2657dcf6d0abfcb7255d87c5f435faf5741f7caff4c98889e7f2df0fd931c7f81f6573854847f84d9a2f77fc5abf5bed57a43db31c2acdda7fc90a996f507d657819d65797eed65def349aabd39caa64258d6c89fa373c4a5f33c8667e2b965fb7f1d7647d30866f69bba216395096a393f35576b25f0ef96cd316d11c06eb0f10cb2393cb697dbe2cec4862f23b66fb9743dc96d8da06ba85c576551519b7e48afc7ab773d1e99774cf00d3acb15def4cb2f1cff07e246388c3e5f28dce5351df6b71dd1e03219457aeb09)
(br 100
(br 154
(pk 5 27 0xf83ebad49f90d945f32dfd30d95c4392e2cb6dbcdf63ba25cf414795f7aeebac0651)
(br 175
(pk 6 18 0x99d36cf6d7e99fdabecd3924cad847f30d4edf41af7c7f3cc8c66d0edf57f0e63b6a98fa6aafe7817126f8286f6c23e5a3c1a0bdd)
(br 164
(pk 0 0 0x0)
(br 133
(pk 6 34 0x7b159fcba943a524d0d8bd130d68729aa5762d1aad47acb885777cace895f9d7b303e0b9e92f35bb6c660a8f)
(pk 9 35 0xab1b5ba995a0ef5e14ce70d6de9d5c9fd1ec7218d5aa578b851430f05d8f960dcc8864a355785d94865769be8afb91a6e90a73cd511b13e486ca8f053e66bcd34d320a2f6fdd81eda01a7d56b739df22b807b4db5ec7558f6b3aec775b8f6f412abc49d657432e9f423ffe431dfacfaab6fadc7b35d4512fb57b14663d7dc565d49710bb78aec55bbadbe2bed7757d975b32885cb64dca0af7dfc51bb8898c56395e265ea6738ee27f7c23c95d8ed6e01ec712aa5365d6eb9eb03efa590cba44f69439d7b37c9b327d5e3321b796da877e7828d46b6ebd1be24fe7d02c036a474e807e29a8cb8b6e3f9eda1c7d4300facbc3d88c761439ec796ab7365cda3d8993fd61cc4a3fbe8d507b14cbafc166adf27da1c76a78e470b90f30ec25b1290df37675af595446ff5b6a2611d74c7b728bba9ce5b7cb9e2e6b82d94b651350ba628b4d56cadf7d857afda0a57b52f71dcf3fa27cc32e0aeb39eadead9bee036875788c7acba65d7db7c774495c7c9474dd6df1dc33af6e53edbb6446abd035871dbad9f83cc5e787e90c227b7997bb65684b0bd78cc5a99658959ada3b82c1)))))
(pk 9 45 0xd7109aefa9f1f68c147dc76d3f857292fde95ff641b25eed8cc7a1f4af7a1275b9c9a920f97a08f5ebd7fedaa3573eade246ff8ae0baec8ee6a91c52e6b44ca66f79c23c4b6d279e72194c85ea739be5e595f65cafbd63893e24243fa4f0511d8e6f537d2241275ed570318e5f597d5db7db4177351b52e98f77372b614c690cd55da8c4a2d6698bd4420ac719acaee192ebed24136cc1f2dadfccaf315b5e6a339c77355765d19deb7d6e0ac700fadb6a244ff70f95cf0ba65961e7ef6d238cc5692b20486c2b43ce729dbb0b2f8e355f18995bc4395d77db09f6b5637ad964b635ca0f1d95df4db70ebbef8d46fb55f29a9e5739f30fe4b26de57f87d01aebde771c505179cedb639aa1dd1de9b666bb2bf3f0777acb8cdea0abb67e425fa4a39fcd068a65e5a32ebe12578b89fdf0b2d524ae472de26211684716aa7a7824e72ef58b7316af505178959a2d6e1824e7187cb9f7666ff98d56c530fe55f9b4e7f95dc8815c388db45b7f82cba5bfc8ff739ae9f249bd6492661cc5ce1f7cd7db1ce39cd51985d5e1b358e70a4fa35cfcbe6cc6d240a74d16c240a77ccfca70e47990de1ea3a68f7749d))))))
(br 177
(br 157
(br 161
(pk 8 31 0x1c74c51da9cebb0dc45841f39f00dea27bf59cb6a64d00d15a723847ee83a110740d4c1334dcea338a2bbad396db9fe8798ebaa99f7a9174dd149e6ea3c9a8fb4eee82c07f7007c8e351e696a6dbae69db997b6c6bb7bf68dda72b93e8f47c351d39c8eeeb72c66d7f4477bc4eb3f100dbcda8a39e8e1ad960e889fd23a98ee298d51c98e73de39c3cad5d826d3b7203d310bd5963b86ecc0f110ebbb9a1c596d3973d301879783ac76593e35d369c36641bc39c3996d9ddbfa0ee6bee21f151c36ff1a7b4f31d17d49c43a2adcf17dcd685e260e89e93cf4a8d32b26ea970e1c4468e9f7a30b9130b389bb6e3089dc1d2b91c0e9b8c98ee28a1b81822549f0beb80b196f1fe66157ab0c2a0dc7770347406725d9263bb60ec791e536d5b51)
(br 164
(pk 8 24 0x33a4e0eb38748c1a33633518f4cb6ddd7faa4dacf04ff68d6a0340c082d6efb39db62f066461d15069baee0b6da880e2d54b69a5bd5f6b717e300f2efc5128cad3681d451f479a8d0a33a27fb77577798bc164e6db44aa426336b20627418cc66645e56b8866a2b73ce1673aa5b67711445cdd3cd3674ff4d61f04566da8cc2e2765ccbba6dd3478071a5436db34c3e05db822a645aeeff5523b91b2c06dbfb1178e1106a39a0e8ad23d459b9b6107e8e3d2038aea39b47b2ddd6d834758c1f532dcbb1bb4d4729b0b18dd38a6698a206ce9abb512b734b096a785db6c6cd6598747beda76f)
(br 175
(pk 4 11 0x141f32a78894c83936d712d98f8447)
(br 169
(pk 7 25 0x632ce0f9b27108065e29ddb6c22531d24c4e8629b3c09f50770844260d68f198dc55ef35999eb395415d8ceef379564c87b46d3f8190fce1785e45ce53c10d4c0c0ef381373bee1954e4700cbd859b37bd5a8a209ace1d7998c5509a930e9c4569f2ccdb731ee4ff05)
(br 174
(pk 9 30 0x5544f328caa99629aeb2a25f9140e9bed1f34f2c83e79a51f743cf366c0d1e774074f144ccb73b96e332e5b9f503d4b049ce35e6434b2b6af4c2cc35932126380c0887044501bd597e60499886a228769950d8399af56984304b421c10d95a66edc5ed30d661ca273826bf1a9efd310e696336d479acc2ccad071dc7537265761d47c2e2a6a7f51db4863bb5ea483a733aa65fa0cbfdc9730b32ff4c4196ab5c4130d661d9b03ccdd3c1c41ab74e63a9e120e6696e5c41259f4cc3b36041d17b9cab37306a669824e70194c6e0f655544569b3cdacecb69c04ee5f8ee834147bcd8de765bbafbb4e1f703e3bf5590c6e2f3fd051f74476a4699a7d819ce53548ee511a8474f376d47b79f60f72f676dc5b82d54d5987c63a3a8a3c59b30d7715698a2a367467ae0ed9799dd515a734cdc9959dbce2f369d64ff0ec79c72efc2f17753f6cf85ef38238b79dd834f5b)
(pk 8 32 0x2fd84def511da717ebaece72e6820fefda09b8785493410f53592c8feeb8643452d3e8331ae6d30724dbcc62fe798c53078d03dbcfb23b0a3e93da80eb2ae13918862384c2e6545c87ed223ba374e6d7f81803239a637743769d1e2a2304ca5865a687b60d5b34c2debb56db7379ce769c36dc03cb0f624c0da86b3de0e5cd292a88e7f2dd525c358476ee105884da0191c0f7eb38070600c1e0847f3833f43da90ffae724edc5e03c8e83bb03e8c43d3847091560e678bc123403b90f6b38a85d04831aa641c60d3500eeccfd43419d2948cd8ef785cd6b72a359da79914f2c015da3c0d3247e381e130961b11b2de7299276f9a6d7f844abc27fbeca673a0c357ecb635b1d))))))
(br 161
(br 115
(br 151
(pk 9 23 0x29e514a4aeebf0bb0bac69a19a69f8731c986bf79b0878561f1531c44863f90c9fe98730fe449f9b8ff25cbfe78d3ebbb7f4431173e6111d9c1b83f1d670fa3d4c0fa3cccbf34cf7df8d49a8e5b270a67f6a01f3e3e29eb3a18aa5685c4e01f3d8aa359499646cc45b8f5708b084b04d7e1d8789d7c73e619ce55ba7b44c7f13c9fa4f34c0632221bd3cd310ced86d4578f9a66bf70df88e4436918926866a80fcc019cbcceb0f7118616ffc463773efc2b5f864757547293cdd39dc4a21dbace76b7702c2a068f27089ce6602caabf3113aded1abfa5dc6bd689858e7e486b270996bff33ccbe0f0f846cb085671b69552b4e90260649e7eafde74d66173ee2e71875faf3a8e225308c3d96432ce61d7ee2e74d6342ced4260f868879d5f98a932373d6c5df1f2fcb61a73e2327af)
(pk 9 29 0x6e4c70190f686b11f2ab0e1ee538d36af330e5b138edaa296c457954e73174a8d9a2febc69778f5d94cb2534fc52c88351915b187c0dd7d18550b2cec4af3dcd3bb21a6b06546db261543587b4e610303efc030eafbcf65b15a8c3da1aecc3d32ff1a3c9c07a3e51ff4dd6abf0aca3d33d8fbb1b6c7bd3cb47b4f6e34c56e889d461f594d6b71a85b4ebf55998b3b4f6e332d9880ca644b731cf7dd5f24b1b2c07ff81ebb7bfaca3579460d87ccf2bece59d7c1b2a9acc6e7c5bf38a1d1ff7925863c936ea9b9c73de0b336a57e59b97740c2bffc51d5c562e052573d80639cc839a8c27035dcc567e78a3b0e059ef4c2b7717c734947b18e4e7c2b74986370d8cf1d8a159193998d1ebb7bd7730de6331b867b7c41b2fb6b0b553dec4f7953a6530d57ad9b7ff9257735a1cdc3ace3754e39479ef0b6357ab85f433149e4402fde6e9559cff5788a3c2e3918724afc7cf0dc0c57eb51))
(br 73
(pk 7 28 0x1ad09ea30b9348a5b15ac807f89358ea7b3a6aeb1a84db6a9dae6e3915c979bbb8974f8ac27aa792ab57bcfba27f0ba9704f8f1cbee8997daef35bf3c519905b716b8e4ff5d86cc4862aabc79213df72f87319adccf15a663e06eda1f17beeb74cf755c3794db68f5fb5cc5c3aecff2f8ce4e9d962763)
(br 105
(pk 6 29 0x927f84f53d96fbe9a4f05934de2f2282f1fada0f93f446eb1bcbccb89f10525b04cacd769ac423bd30f2483e9738a4c681e0faaa96e6e2ae4999a7e734c8b5744a227)
(br 85
(pk 8 32 0x36391c06a33fe486e9f54915d533cc5f71cb5fba17068e1cdcb66e4354e3b95f6a8cff927f1cb6df59bee37f152ed4c33ba398acc7026ee8689f36bba6f258ee88730315e970dc3efb8376f0e74f81aec2e0b0cf10f6a92b1bc07b67f15e8c888627806576dc78af4a4dc9a03311dc16d70e6a927c454b89db37df9e0d4ddcf3fc0eacbe0d1ac930c9f13a977755185dfd1584f2dccb2c6fd38d7cc9266b7)
(pk 9 30 0xa5a6b44dfd3f9cfb48e21aec467f698d0448ea67f811c6b6b3a57220deea4ca21ee7a3d32f78d6dd9614c3ba49123aaccf269fe45226d32a0eea23dd567f0f1ad3d1e239dc7b7d66e1cff2683db53fdd66f628c9446b9d077a9f688706d58474f8d7faf33ce3dd171031b54436f547b0c3fc7fb5154947aac8a70a774470c9cc6bfa89847e795fba156d51e0657288227727d398f71afbdd130cdd1e7dac4da6f3a93babccd44e7256c712ba8db8031ae991dfd15ce1847a78a31ee89dd56d52926196e13d7370fef740c9c1bb8b54d6cb590571947a6b026dad4c323b667f016d664aba9009cce986d527f71658ee1ab3fac906fdd01392d5ae777a21b9dceef3cc7cb1afdd1e0a77756f08e2780f775eadcc36cb478ef257c77408fdd2aa7ed5797cff75b2def34c473fc7fafbcd87244e1bfd1eae2d6dc3e03fdd0de4adc6b87c8a2f7f535e99476c11c696c1f79b2d6e6f08e1993a7)))))
(br 166
(br 125
(br 133
(pk 8 24 0x335710b051accbaa39015f86c410da3c34d433d60acea4f1ad4fdfdf76b8cc0a41f3ed728efdf735c7333cfe6b4668fc61733a230daafec8a5661a820a42e8f933a57e41032642e26ccf55a3c837f27d465635479ef030200eb9ba331a85b1b550ee09fd614616ab764ebca28c2c74a335b23a94d29cc381e4c063fc26eca7ed713efe1747cb26649e347967680794826f241ad710b28d16c9ef7f6319b2a4b681e569fe12c9a6aa8f0b875041ad6c334947befde5330e5615c7cda1483035f1260615403471ed765635b80b473263eb351ec021551f26637f9b8ca0274ace3a2a8b848326a02d70180732ca35a357)
(br 115
(pk 8 28 0x23c49c4c9c987c12e4fc6665f58e434fb82aa70282d40335803d67b8d407ce1eef374926031f92b7252ae0d88faa0ba8c17923a8dd1928baaf307ea3e892b26468e5d6ca1606c0a4f6547c3cfdc4805451e05ab81fd5e88042ad5047b81f0a93cdd5bb0c74864727fac8e961a4f375e72260cfe8f714a56e570885a538c3ea96efc8f869fd96332723cca3fac81449ba560655a523a4dcb6a30ba69462aac913925e44d03559249b17c6c1a046a6608d4526023333d5621c4d977a9e0f4c9ba4d35ea839374ae1b352682de613fecbbcff0d0681d928caaaae1e595602992b99e6e120d1861a0fe74d42a65cb5b9d252ccb0f8894f1386dc4d454681f0dab027986e10aafd4f0d9a9272c22927930b636bf28af984d42c2703d3)
(br 97
(pk 8 24 0x2a4ef241fbe779baa948ccdd09ef79fdfd7dd9d368dedd958c493b94667ac852227ecdd6753c377f8be9f38bf80a6ced077d71b96e8a9975aa479892a7cecac727879d955551df672c992a15540f246fe63669551aa9418100add4490314e3763611dc23b710c6eb2caa859a538aa1a1b41ed12666241efae020d451dd6e93d137eb8965e7940f847b57c11811df2c28cb1dd532780beccb92da378f318f3d71b6d479af65294480bed5c89b08294c8342b6eea8533e2b8ae50c236a96730db22aeb45d3366da893687c9f801e8fecb9ab0fd7dc5456db26170cd1492be1be986fc51e1dc9f19bfa28c260f9d7fd219ffec7ddbbee21c7227914a3e21ec6d92ad5c2c5bc98899f37524b65779986cb65758086c1)
(pk 9 30 0xa2159340c36398f851570d9ba03ca5f0461b515f9ba4da323c36b7119438f65b5f82934162b15f30efae28a2984038992333f826ab80e3e933214795c4667f47a4c7c3e44d3c09f94b5d5d44441f0d8093454fe0580d13786a7828260f934ff1249c9199b86e992baacfe0f946f785b2f5806ca927f1b9ba1b1ec16c912b7cb6315445472fb87039aaa0de606a32d9fc1e0f606a363235b925c5c660b0b656334905d907c363716ebf0386b2aaceb2a3837c644831b106633dac85d449a6e9196e1e7f57eb63a406773287c3a71eb82e0b8e67a44e13c9a0f9e4ab8216ae05c3694eaef3e0195baa4f8ce64372ba0b18ccbe3552ba788a9274a538e94f96f2c0f87b11664ad461709bb2eab2c1ea7a246e148f88a041fd2c8e3ca6f35144807280429943cca770dcb7ca1f29f562dd457c179932c6c1bc4a9e0613f6d3))))
(br 115
(br 117
(br 151
(pk 8 23 0x18bd50a64cae156eb55556948f7315fcdabf526a3b3d3589c2ae91271349150b36911136a86bf0578ace88c34862ef7f0564c1c5f22314aa0c4547da15612bbc7fc03e2aac56f30ff9aab855470a8d92151108bfc3bc0ca382f85c9b6b54d627bb81eb387c6a2e67fcd45405241fc3e4c53bba854ae899c8a6d6607d2eca5f9aa4b9ee14bae692b90324b8d46c06a3b3c02cf8ec230586c024e430aa8a1c0c89ddd471a19fa4e163b1519bee4d1ee0a728e0b039ac170ff5849b5c5317ac62d994806749c886ba926eb0bbc8577705cf3e63c999849f95cb)
(pk 8 23 0x36fbb50b49c43511b7accc6abf3a44e4e6c23406e51511078bf3f49373e3dcb951c0cb710c0db3cb1a82ccfaaca2c608e29458ffa498d8cd253592606be1a586cad33cfe1ecb16a8ea970e16afb3ada142765ad81e0be5997261a15ceaee54b0c93a3065438a1c2cda36674460b4732d6c2365330fc9b095af3bac869ace91697749a269ac864665a4c6c50f4f36c9d7e031786b464fc86032e63f85cdb5fcb177ff449e581dfd2b41f3ac6c7e98a01c4c9b10d4c3c0f90c66540193f9307d586cecfdc6aae2a7f10c0dcf6d366a1c9cd7eab0b8d08dfd32c3c1552b717ae4229219f751c6a88d41e4181afc6a2e27287612e4881))
(br 152
(pk 9 28 0x1fc0c36c53fdcf055b21563dcf0bc982ac1dcc0fab2adcea30158788df64728f05edd45af385b2faccbc608c8f3206e47eb510aac527e1b7101c8dc3b399fea379cfe178f85a8f81747dd198fe57478cf51de92e186d7e4ee7c323b0b1b8ccc2410349f74031b9fca2dd04fdee9fc3985c66f3f389d340b3fc15bfc0e3e5951b66c2bf3a4fe6e9342e330a719fbd6577ddc5b379ddcaba7807679fc07244d13e59578c691ec6db4c9fd9d7757c13f7f1585cf3cb594491d4713f3dcaece835cf8062373c8909753c1f260539278195fcec603a26ac7f0d49e505d7db6d4078586afd96333a58a2f15432ca8251b703649d6fe07825dd61aca5826330db3a2315a6718be06511b9aa2428161a89c8e67dd1611dbfa7f53ccf490d8d1adb97ef75965b9ae3055b3aca2fe88d1304c470293f75b51385647dff2dc4e91e724d4931f1aea8cc08fe7fa3c2e9924e3e050b2676c3c8d13aa405b7d651f3cae0691f881708c088e5792e79fdb6cad47f8ad0b56058476acaab755b7643ec8edff2dbba7f2ef0e605f5b6c23e505c52fd6daf85c324c1b320b05d9b2c4db6ce9c61f)
(br 122
(pk 8 30 0x35e63947c567f0bbec39934bbce95f91c8e097159fcf48d4f739f01fce6ebaafb8d54e51e9ac0f1a0d8f9574f3fc0c0f1ff1e4e6e61aeba309b2217a4c2ddd28edc2f859a89be2186486b52acbe2793754cf710f8560df349150bbed0651f582c1f0d836d7180f847933fb508fb4398d535d53a57e5de35bf486c60d610bb14d788c326d6c7556ab38b4756281c5e74afc5950e7d9e5a9870381e5e37139f71e0d9c97c6a443fb5a781b8bba04432de3e31f9b663404474951)
(br 112
(pk 8 24 0x1c50f26b707c592f0f5ddb30d9872cad80bec0f6a10e018caad1efb153fc030f30e5fad805a877d7041a83b7364c3a3e7f8a85d1e5b2af8f99e739f29a0cb755f8880addd65b61827f337416fb44d93c90db40f6a41c78a9fe4e6065b0ac90be50ac6be6177dd56271abc9138f23bce4b3ad83e352685d1e0f8af13edce7dc7c2a74825d35a480a0c868f02fefac8e0d143ed99107cd279f76b4aaa4d774e908f1927dfba26e88e629d2c30bb2d18c53a5f61cd1f3c858094389b4c83329559d71ea33705d95f64349015dd460d01c7cc39865551b847eb1ffe6167cc6bec2e926ea87047590b899e67551)
(br 97
(pk 9 30 0x6b46c3f322f28c56145466cb04b94de6934a43e224cc9eb20526c5ec5920300d970451bed4f41112b0af146e1703b398a89382cb04c72a388c36228f81a0c92be04932643edc8bc062d0d0b001d9024d85c167fa7e0d07f6804725f16609438dc0c936d0f8fbddd1f99388583703133fc64029347c89cb758ebcb49ae5b5f63751cffca010b7ede1a4cdd0287c7fe29ce0b2aa8166e07f18cc0f2227fe700ed165468f816319d3eac017f495585c5ec2a32cb14b926b39aac477958188cc39466e5303a64eea6b40b1ff6e473affa4b956dd1baee67bf8fe2e1e00c759e2d908cdc23993cd342f267f42b73b08ec3eda3fb6ace41038101dce0fb083de654f38167fbb9b949c4c12e336d007033fbcf3f56704b8571de54db470b8d1fd8a93150b8f22a43ce63307cb2e217eb51e591c8f8725a7f8f3b299cbdb24f05f410f07db5269963264abec2c7e8b44528f8dffcb1ee4c946d693f11411eedbf70ac680b2b6edc4339d264987d7e99f674590b658d3aaff41423ed1794f5915b76309fa1667d96feb1c1655b)
(pk 9 25 0x5289d2ae1a3bde18871513622ea88d1ec565375d6e21fe19e478f10c332444797f628d04e30e548fd63891d86493fb74925a1681f1a140ae266164144cbe7dcfb8d44c2bb3513bab611498b5c7ec7f90cbeda7f99c62fa3d26223362869fe7f8f9320b24b0d1f6119f539d7f6ee997888ee70284755a8c2ab60d8510e4cbc843f558a10e661607fec0b8f9d644ea0cfacdd3ac1f276c2ff9947260fcb23cff0d826233f97c270f1fc891f2d1046d905bb90b369fcff0788cbe2267b0e0cb2a9efb1feb2a7978ff5699eeb2ceee28ca0cc7fbaf3e59e3c55b6b2017d9ad54d2e07d2f3f532e7c4f2af1a7300c9e2a750ec523fdd5f64718724221a7f6d0da9ecd1360f00a98473dc42a9612ad065a0d13614e3c8e07ba5b2d8a2311273fc275f08f1f28f984e67da87239f71f53c61f2cff890b41b1f1505b18503))))))
(br 118
(pk 5 17 0x49cae8b1b087c450d37b501e9aa46ab661a3d047744bed1f)
(br 133
(br 110
(pk 8 38 0x3ce653539de7496f7a260b1911c4fb598aa1bad416ace91aaade7ca3fad7eb308f04239ac683715eef02fa293d1f09f56ace1cd26cade0d9206358f1bcc349e899157733d1e6a8ff10061327c1414b2b1437f62e5659d1b9b39fc1e82d577227566e728ee37207c401b7e2a8c6613e071f223ac3d772a74f847898230da29d24d40f2837560d8f89f74a4d1ea3092260b4df07ec930900c6a3d7e9267e30646a6f558329f36b3c0afe35c39d78af7781683d11bf89b992358f07b03fb3a98c63fb6f30c475b1aaafedce25f889bfec044727d56c51df9e635704d8aa12d9d116e48fe28cc73e3986c23ed33c164b2986ab4cadc3e09f37a48785a3cab0300e3e0f9c55c6fc601b5db)
(pk 8 30 0x5e9361c4641e22ba19edd57d77559fc4ff585cd5f6b7518b38d7ee0baca35661b7ffbb25f47c2ed70ef9e5715c166f2f16afc361e15cbce7c8c0fdf3b9c03099d75235923edadb8898186c2ee7addd137afcb7931a413f8bc299f8c8339d52921b5bb098f6cc7d663573694c69879d38a0914de09aad244fae59d0b8eedafb2fa8d6e04da4f83c6afe356f55972bba8c2eb7239b63b8287c66084e7179f598d3f939a971adb72baa46667e3990cfe38f2ca4ce37e1a2f47ba2170d64f9eca923dcab5730d1f07c47615b))
(br 91
(pk 7 37 0x1dc4a76a2a80a6b37b08732889c36c547c0c2a3d8570e63dbcc0cfe37da08e069f0540c9f926283d95033fc7c87789d0cbe01f3ceba319910b95191c6112f8cedc36e744e5f2209a78fe8dd6779b3a5f6a933555fa6b39c7728b34b3c16122a913b8a9e352d158e40d8c1dcfe06570b4919826c82a6e141dc0c4799318b8156ce2c6ca2a92178f03f6c1f)
(br 181
(pk 7 26 0x388aa269330d1e8955b29b82b5e3e1722bac729915b6d7e6783d64da6aa79fcda2a7f9fc7293038ac6ac8f2ca2b5959cfe6d374cc91266ef7a641e74b34b3744f08f441a2bc4270cc786b2552ae15650dc48daae4495512f818351e990b95edc1f)
(br 169
(pk 6 24 0x4720a4b504c2a6b1f1aafce704c8fd4a4959d2dcd474778e5521faf3350309d35a9fb403b2791bab97dcf0b83e47ca27f590ba4e3518cc899eb7)
(br 123
(pk 7 25 0x625d0c2b23bf72ce623798aeb699226eea557e23d60a70173cc35dc93fcc338f9d61e3b314afa662b7854de060552a8f1d477359554df566e39238b62e34d25d602dcd64aa4f97d56170586d9edb05db6140b948f2be3)
(pk 9 36 0x1130306e7bedc86eb17bee2380c27e983200e538cc55112ce018dace7952c087b5553782ce7196cdeef3700d59b08ecca1f00f15b807f71a69d2ed441039ac82147031a229c0c8382a30d9bde6bf1ee4f8cb15359ba977115c3e41618e4931b91444ca157ec36e11c8382738264d75a29c146a1f39f30dd133c2c3c3fcfe334f0296cc1f117bbd4f413741327ce75bd481f08ed6ee1b8c30fad81edaec261b8a52336a01a7c24dab8986c56e74c2c69b5da386ca6e35a7a6b2da971c80d0330d27a0b52df991557245727df59bbaa9ea91ecff39f7f535bcd4b8e791e4b8bdf1f18a453788e13da8b8353f97791cff0bb3469ce6d4d248108a1986a94d6678282f5f91c1cee43bbc676bde012307b14e770e0a34238960aa341cce60a0743088077491e090427cd67f91f06d3e619fc0fc430c66a40c496b7704fe7847353f87cb6541943e236ebf59c5ec2a5c2ea78a93553aa5d603d34d607c104dd147d276c1b4eb378f66e540df72399e430b96d4f54b6d6e4e27dae89a3ec29ac4e0973cff55c785f027829c515a9bedccfb6c2ea92ef24e95fe99ae0ff7547c6ab62a2747a0e3)))))))))
(br 185
(pk 0 0 0x0)
(br 164
(br 102
(pk 5 20 0x1514c3e7f0198e0769dd4bb88d31c25c25b2b6da94fb76598747b4ec6bf66a25f65f)
(br 175
(pk 8 23 0xfd1db2d3650da0c0eb83bb64cf744ce58551720f2bba1b927f55a01573bbcca2593e15492163c4c8039b927727d8720f0afd2b36cc57a7ff41da91dc4969d18ee2a8f9ac35b629f25676d959f7436774eea7e64ad2302bd4ad69d061ba382e1613e4185cca9e56ed0ae9953c6746da610b656d875fe2be3106990966dd6c7354364cbfd4714799572cfdd1a60f8cc384b6d2b73a138ee0ed9d8da6fb53)
(pk 9 32 0x3533a7a810acc0a2fd8065ecd5f8667733a3213f15990e6f3630193ecb24ee8ee03d61ef3b99df3575db5c2e2f19a8824e3d9636a795dafd1f6d1394406be2b8674c020dc6472174789c54ffef06454d34e63d9aadd84e49c31f20cbfb402661ec07d53297da8120537990f62a61c5e6a1bccb28a2da45203570dd942b33dd1d15c06cb0084fd345a0a1b1527d471ee65a6ceacea7bad6e577bd4667302a48461359c084f374c72f628a585b3b9b3ce9ac678401dbc5a99b270ee2a8f651ca48cc8afb80d442ea77bb99b8d7e34f28d3836d3fc2eb7011be9827e6dd6e23b04efceea9cd1f1ca8997a22b8586d13a8df82e740a5e2bf542ef573281030ad29dfb3a2f629362fcde64fb976c51fc0adc163bbf2981c4e1ff0606123de575bacf06d54f1e49952ceef17afd672b708e8d093dd23d7db6c6bbb4c548c3fc6e5076dc83616997e6423c6adf36a9155ddb65f6b9df4e89)))
(br 176
(pk 5 12 0x144d5a6168e9dd1a8f8a38d04665f59de6b7)
(br 175
(pk 8 44 0x29e5d8d71c1e1d0d813a5f4c9a62bb7dc12226935549744dae9ac423b01bd339f2dd42ea3bdecb75579f14c8c74d454bbd2e89977d71a6e9b303daa8ef7bce09884e71189e04ee60ee9c8e0238d22dc86fb45dfd11ee3333ecb1aa98ebde9adfd1393ed7ca01ed4b9bcea3b2def04c427388da7238094c1bfb8f719173fb34ea7aca7b4f1f24f9844a6b2990887e6c6ae118624fe6aab4c82c35ae140b6e5f18412c74615f310240c917f6c4b4dae44d3d95fe111fed4ee5ba654f6997f182b7dc7446d3a0cc34971ee920a9adfd3fdf63baad8f888349d5b297d84aee24f9abd4776bed8a7dddc5bc92c2dc82814aae2b735151383d8c35476d1dcbfdd)
(br 186
(pk 0 0 0x0)
(br 191
(pk 0 0 0x0)
(br 174
(pk 7 27 0x419dd2d2887366c135f806df944763a7f65915358dd04d5943c247f99b5cde8979b4c08c990dbf03df99e7f88cfe3b0f7133ed72287e9bc1d37774250689eb01b28a8147c1784b5cde89d3adc77)
(br 216
(br 194
(pk 8 41 0x413134e1fa063b99e11014ce6c2422131547b2c6e4375576da2b7689df6f3884d267c7b8edb9b4e3a571551aadfd549457e52c8a079b8ee6dee9b5886b03c26db34b17a088c4189c249fb730daec86ab5fb68f70a8d4745a0ddd8fe86138a97b4e219b818cf88c7bafce7eee047018499f1d1a4d4686f4f228a86d52e3a609c5442dcc36fb1d2961eed2bf04c76feaa46b05ae45f39aeca771fd4f0b8cd64546eab1dfba69f6c45048dd441de7916303a278329609b4e0ed3c777f8d5dd0e99d0953d07365d945528283786623311c080b1b5faa535914a2c6cdb730fe423b01de6261d5206d3b690e24514935b5c34d2c9f8770966ca211f4dcf2282d3b6d8de19b4dd1e1143017bc2595a0f93eb)
(pk 9 43 0x6d1a022139d4f7bdf682f3e2f3542aa2a11df9a40f836e63dc7603ec9b9b73a30e866d49773c46a31d8dc8682c303c731a95f72027b68e31769acc86bf51c76362ff6b10a999b42e692efe235c85dae9ac077b2aa6f5f98bfa2a5a1ac8e06fda1e4317bd476a94126b9e570d9bf75e18bb874461737aca0c0f17b53686ba7a0861c750c0781fd8cdd46bb95707b95510ec062734bcfd329dc8e1ab0e1d15f726d2ad556744e69630e35b73371fd025872185c3cae74b6a8dcf59548efdd226776d9b106d4e7d2525d955296f0db62304c3a41f3c4e510e6ea8e4ae624d61dd3068a39b09026fc5d9443de1988ccee1b96bfc07b6bbabb7fe308e631208e61d047436452b486ffdef014c8ddae6f1dccf73cff157f58d521aa3b368f4481d0933d12a398c1e9fac1ab5d7e115cd25c371a01b133c0746afcad07ed074081e7ba6bd34103c05061b31158e42e1d510de8e11ee8248ea3eb47c358ed8da766db993))
(br 221
(pk 9 38 0x1e3fcda248486b628f739f0ddfe4d0d87988b45ed4398d4ff3379c74db7e00c3c66433fc08d4ee1aed75456ca621a008c48d4f7f86848cf360d40848cd7e510df6bce2d5dd14bb6ddb03c346dd9cfbce3b289755dce70f369bbccf8bcd23a0dfe81faedb074d3240fbf172a3b127c864566d52cb713ff4c11c1e570d8ee6e4fb4cc41d2ddca2400c61b5119da483a5e654f9bca23500cedb9a8e6e15210ac1b6a236e18f77f49f6b9beee690d76a7f5585c76340d8d1d49074bc375736d3c4269d3238d3448e86a8ed7bf02cee456db3647ac07bff182247d3833a2b4dd774ca3c1e115f8eed3fac45aa5c23ae0e8aa86ecf369eea30d60b32b6edcf068e79d8e94403d71ee0f179b60d97a6025c8a19cf09eb23b4ef322b6d1f6366db99300e91a903a440c16829965a3db67f84926432f754310939f9e2ee4cc5ef59c86cb754678c03dcc5409d3bd46eda0eb7)
(br 236
(br 184
(pk 6 18 0xd663a7389c8b695825b44541a78164e8f01effd1e9f9aa55ef074081844071d79c7bbdfb9b4e04f75b6f5633ffad9b)
(pk 9 31 0x249a84e06bb8e58e6f024d4dc7b93e1d803436b04ca8a5f8ec4fa665ee995a7ae77504da275185cd2bbace544da7fd0ae4e93c12ed71585d24de3901915445109c8d9d13e0e692a4766c8b1bde020acd8c1bfc20cad370ecd2fe81c4fc8764514f8a5a289acef2876fedf913fae7187090ec47ba1dc1239cf8e7f7b6c45dd4cf1c8748ee292e2f2ba64acc23e98561d5110e8def3fa9fa8222dfb6c9c1d02c6cd85a0edfbfc3bea8786f0a88cae98e7d4b2e6a39ce09704f6854731980e234f83a861b85e460d7e39f3fa441ecfd0d64e04c4e0437352e413378e49f7f7de568248e418861d22232b59f06fdad5310895786a92b4234303a45579d08ddc21e759f18c1813f78bc62069e01db472c71585c0f39c5f9476d773c8667c88b4662a56847629901eeb1b363463a09bccf9d2e79dd4fa0c8e9c2b8383bb456e78474f8d6ee0e9c9147b84ffd13e54274309f9ac1243296fea8b6ddd66d8da789eb042da2f1526ea41b4b159bdcf0bd0cd23b39c048a5384b754da7778599fa5b7339c5af789d9d1ee1adaa4fda75b83c4a711eba38e7ed62db6366db993))
(br 167
(br 151
(pk 9 29 0x34c93089479245375e963974476fb8b86a5d7e1919fbb8d0dd4b711a94bfb009c344c9b4713c35a6d4210b1cba2197127e85c133488303519ba4bdebb89d1ecbca650d313df7061951b14dc136385dc46995926252d32cb5d8788a73e248d00e16538337310b8e194b1caed44a38dc13311358374f3b3497304c5ebb8d3b90845e549fa28939f65615532214f3f45e6934dcef78793582d265a1cf8da8e09b3c6a179895a43490b7dd4734934467bcc40433dabb11b3e08f4fbaa9719f079c9b47306e2256b5986b3fbee23a9ca790d9676343b15ee629e03e4ae7a68f0b8cc34920b0780951388323123b0af8b2def7d84f06fc7417e4475734d613cd54ded76d7f5c50432fb288023ad4f71a889839d4e5488a5a98739525c66773ec3935510a4b826c72b94f67d12675a83935d1cbf27226780e7b906340f62f78e9bc83370dd14373b80722a2cb4784844110d3733cae2355997edc4b9c18a8b41a13209eec71dfba0831d1507019149fa3dc136b8698709efd474922e790cc4de3bb2d1fa7)
(pk 8 28 0x7747703d7602a90dc51490f2bb2cfb66da8a2c577179dc4f86dfd67c2f3681bf168cda626b1dc666f3a55d3dfe8231c1e4c07477ee8dcacc5b06bb51da66f28afc88517f4fbdf914c94b04d8c0fda6f08c08467701e4c9c110cc75a70693496590c05763b9bd562ba71dd312e04c46b6d0fd0d83ccf6341debf16833aefe85a4e0981c9f698188b770c4759f1db4eff3ba446853c889c666abd42599ebf3165bde2a0e088bcd54a7096fea8f066267d326f7a8086c6b29609845a73fcee376e486db1253))
(pk 7 27 0xbf24e0c259d51c4733e7f73d642586d6ebb04efefc88a7958eb3996ecfb67cbf2704e35ace92e6aa5cd76472ff2c2236dcc03f3846083602994111c221391def0359d8be183ac5ea2a5f88e628fd3852e4c4e4fb7379dea82678a94cc79e1ab9b113173de71511cee1763a576598816d39a9aa12de7658ee8f65239fe1211e7b1a6426b71b83b72436d)))))))))))))))
(br 157
(br 123
(br 115
(pk 8 27 0x2dcac0e038dbf29e31e967fb6b28f2a7377d8b71ff0934e0ef08cda55671b9d79cc37b2451f31c2fef43fadc381c4a56813168f90752113b0b33dc21a0c4acd29e982527fbc8b1582113a82bbd38636e31163becff316cbff5585d1e7222cac0c09111b99f10b72fb1c3478d3eb0b3a9c340953e6c1ff1569975f6091ca3d1f12ac8dd6c0baa70f3aca9ef0b47b7310b368f9fe325b8edd60766d1e3712aa5160389)
(pk 9 34 0xee9d3054af1c4a3d3d2e8825278ead7274de67d6cb7fb809e566fc65dbb9a4d2dd6337aa2404a96fb31d45dd752f7e61a3e1922c9aefc6f1944a3cc36cd1f744dc6184c4e85bd73726a26c70c98693c04ee16c3d456331ccc8f8f9865433f60ae3378645d646b950334c6fb6390991cc17514737dcda5645bce9a251e5412119eb8a3eb23b856591e8e185d8a1c33363236b8b7324d07fd91206151d49a5dc261b4135eac5fe98d2ac3ddd54ba2c7749e8963b19be6c6f6730945bc759f4cce60663e31778e3ba874498a53acd22631b80c0e199cc1834d306cad0489aeb6f4966fb30dd6c6f35cb7b4598d99bba4386367a78cd32b8e5198ec636537dc1274838d3da748e9370b30dd51de6ce0d46c77905b54ec7d7068b309e8b229bc9701e6e2a74825f7c4720cf1b1c6bba4757dd8ee2571481ae2a345badef07b70d065d0266f5f8bcee8937048e456321c319a972b59cd8ac70af4cc3156d1dc0e531d2da75088c8438cce4ba2d9469a4331e38ab4df728d8e5615796f233399ef12a0f4c663ac8ed3a76c1b8ee8b15ed3a437c730c0c631541bed12eb3701b6d9a397f83222952eb18e456db8fbd))
(br 116
(br 115
(pk 7 34 0xfe1ddb73acb40ef780c8975587bbadb04d1252da71cc5aef1bec4a128f85c6e07d4e0222db60946efe7b0351b6adda8061a548fbed6c7558f8ca3ffd25cc72a3a80c2e371cc6b46b16019cbba2aa3e252eb1da70e6fbb6d6ebf448d64f19043816ba121941bed1f3c873150b5a85db403370123297cd025865f80b48ba8fbba6a190144b6da73366c6cd06ee9ae31b865121f)
(pk 9 34 0x22e0d9a2d35cda3e82c9b640c466e1e4dfec39c0e4baa71756d1f06ec52fb89e6b86998772f3ee6c87fb453741a9a459688dd5379ad1c8acf2a9d1f6e54601e39860b355f72eaa56e33226037dd9ba6323678c3e07ed83ee98b43c4673a247602db47dea5b1ddf6194e8364508cb62e8d06a6e998fedff836662dd3a69c77b7839b18cf1c3d84f7f1f49d2d0bba60b6d9b81a8a13c0e5d5dd4c3699f41a7b36e6d8d120669959503432da0d07154faa5da81feae8a96b737218f4dfa61baa337bc042ab6fb99bfb6d8b4566f04b4e6907e0813ca93ab2090d7b72ee9e6c5c47df6821b8c4d03cb0ba02fadae397bd0606e1d7766afd12d389efb86e7a95a3b6689b2685cde61c36b21e7f0840c55ef39d1f153fa814496ebf69fb0096ad3879ad0e6b76381d7ea3e171566894059b825b82586151b9a9998d7e5a45b36892eafdea1cc5a1754adcd519b5da7190c6ad411ee6f33e74b668ed7fea1b34916356e022f30d6cf55b8687ccd019757eb3b7dd))
(br 179
(br 175
(pk 5 14 0x6922bf4b652cd9909effb8e1b148abec8b2bc63bb5d9b)
(br 120
(pk 6 15 0x6068f7bc968cff6d81fd5639ae7704a2ef43d01950b82c45f54662ac747894bd5b66d6e23dd0123d6386878b444b601251d)
(br 180
(pk 7 19 0x7aac9a4a6cda78ddb2354d68716e366c5606a30b9fc01a1b36f32d8b46654a7806c3de82cc61ff1b52e8cdb6190b80a3e299bc185e019a73466025b68735475ae0979f663b198ac2e2aee9a4b92d82cfe1d59c68d44301b14359b79de82ca59746941adc35da6f4b60b31819e793c32db43371985d643a4a336373599a4b6c70d3f857343a865307)
(pk 9 28 0x3d0ebba6ab2c01bd5060a58a531146cf32d371a8f8342c03bf401aadd514f215196b343c37d72ce8a1bace0f65aa330eeab343cd37a7982f8b154fa6edf8c59cf31a061747b2db6040d818ad9552b45d6e6ce6a8730eed9834f4b5155477bdae6e2b6871d87347c057a37d9cc38e7f6baa06cd0f52c06b0e3630e553482f2d56b371c1b0ea9e53638082c770dfba663d435670d94d278ea6eeab2c321d23e068fcd8059b9dcd4030ea3c1686eeb683a69353abe6cdbba4595bea2f15a21e69e86878422f66def076f5e6a90d4dd523403ee8c8d54c1c3b9a43ba3a6f34c58633186da9fef7c58aaf3211e8edf6569a51f030d6b8ee1e18c743de6fb3785d96ce80e81878eed4039ac8b21d66ce77437d40416120e6ee9a41d3d0c82c54dd16b2d1f79a6b66c77497b715a31c5d9c3436ef6a6fb3808f6da2f25754566a98f2c2a095178d1ed41c2b5e6cbf53bbd579d1e6b30d8bd25c34576479c599f1d10c8fbd6b87424bd45db86ffb30d25c7533ef37556e096b91434561617b1f34775b))))
(br 102
(pk 9 31 0x19e78e3d44a4768738f40db40525b52eb66a977534efcd2bbbde5b1a2ea4d01b4c036a5bdfa2d258067f7dbd043b68ade976a71ead9b4c1a077a2be653f889b1f0f4a31edb32699d33bd47fecfb06836fd162a81f74dc67c67b601a742f150b0a8dc3e6983f960f7f61e829175f6860f48c69ae5f7a3515aaf4ca7becd7885c3c9ee581723354e87a544365f986ac586cd274b79c4567088ddf454398877179a3efb4481825bd16c5a2370ff60186b50b8e49dda2fcb7fb16a3ee1dae6e28cbad737bd66b2de67dbcc0f1cdaee87c372fc0cfb0b56e6fea2f4d4bbc544f53de6f78d00f88a78d71d33cda79609f120f8e222bbb54eecf18bd355b0d3e865f6eebcc7747db602690580db38f1a78cbb87ba6c62a8f65de87a045d7d47c164783f6cd73b93ba7)
(br 175
(pk 0 0 0x0)
(br 193
(br 119
(pk 4 11 0x66d6ee203d369c465b34ecb2d1e1d)
(br 185
(pk 4 8 0x799178e9ba28f6b9fd1d1dddd)
(pk 9 28 0x2d668bd1611076a690359c12b75fa2553aee44a2dae1aa95b825d554ef3ee847d4d7db00c3ba70b8ccd70d2e65d5b935528b745a73e85c320f0ee6c038f1aa91b2c030799a551679df9742a66b2e267eab08434abeeaa9052cd86535b4bfe51999756422c31d0a956033779acd3c4d1bac918fe2a61aee3711b5f4e3ce585c6cc3c442ed3b8aeecb17975aecdf440f34e3bb635dab6dd6697aafc342ccdba9cba1769d9b11b2d4bd32c81d6681eac4a3b97fd1f7f0e6a7b1dea1a8e9559d6e0eed82479d5b6c44dc03cd8cd1e2365936152ebd4cf89b52e097751f7d8f42ff1cab35b47607519741b1f07316fd84d03a79aa45d11991644bbba1b159f432bbafcd549a03b2297b607a29c4c0da9a8d5499f5fbd7668f8ccbaa9c19cd8d755470c5323798fb059bea6adcbae2f31e89b03fd466236e4a8a67f118d71c66b75fbccea0d1116f741ee9b486652f6c66dabeccf8ee3862f5fbccd2db1e88bba126e0674cfaa5dd1519746fa736d651f7dbba59091701fa60334a3ef3a249adbcb0370bbcc32d71594cff65fa8a975b916b4e46038f4508b7fd3350421e1a8190c6bd461db83a663b9f47a81fd9a62e8f69eac94fb613)))
(pk 8 26 0x31e981d66dd7e69f5834243c1bef03dce3310636bf373aeeceb0d2b4d30e79a0ef75a443252fdef5dbae6b1dcbf03e9e67c55128247734a6ba901e6e0dc18959af3a2c197f8aa3c56cd6335d8eef53b2a40df5826fc0f1af515a3abdeb7371dc4a2b41b831eafc4a6a93acd3b0ef1e33038d6891f5d6f54581c4a1d668cd12a587ad734c6e9c738e71d6b969d65fe3774e747c6621838a894326a0ca0db66aa77797379dfd4d6c701c4a860b2d09506345fa1e61ceceb1693a6939ceabb7a8bf4389074242d3b9b6c74970c85c168f9a4212a3f8e8cedc880cedef42a9d13a4e61cd52dd04d14e67cc528a35348f766da733eb24e9e9fe977e8fa9744f1a4b8d55915d33ba1634ca8accfb3f51f3535435ef6381e3923cf5efbd590bae37fba23a2183fd4775b)))))))
(br 185
(pk 8 30 0x257a5951010598604a281384559a5f0a3045f47ac8743fe3ea81cd424754bc376f590f1a8d8e40f2b1e46b119328f2a1b912759baf072fb379a97c8b124e86afdaf2428afcdc44045e5f478a29d63b2c37bd5969ceed3007d317c6d35c58ed6e0267df6823b94c3e0bc9cdab19577a93cb7506dfa45373ef4c9bcbf4a8378bcad7177b7dba689af004e98e86c398ab69bc8b5f24c333e3569a253a3b97b7e04c7c126be2c27ba12a9bedea5a69)
(br 169
(pk 7 28 0x1d944bd5e3933e177f413bb99da91fca98a9eb3a0cb2773ac77ca651bd46dcd0fea5bbd54f41ace3b82d24d519b1cc3b52fcca062f7adbcc5f42884bd408deb7095066a90686ee97bd4a2a60bc244a0b0dbad06f5288ee0e7f4d7684a1f3fd325f)
(br 167
(br 175
(pk 7 24 0x3a0255a79269063a7fecd659daf1e81e645d9ad539a468f71a8130df641ebb6cde01a7804cc884ff745ce03c55ce7fc58ec3dcb085f43aa793599469b31d3e9aabbfe0453d5604fa99675a74ca7c11ae6f1a618f47b99f4d6216da9e2a6bdd)
(br 180
(pk 8 29 0xce8bc5f8cef437182c42b2920317b06674dde52d9fa01b9f70c5529e23d0e73e69c74c7e7187bb34d147b8e755b4906a291a43cbdf639ea473db834cd0dceadcfed383dbc3539c6d78ba0368710eace7c333d3fadcc5a717b8cbc031ab21dbf19f5bbbfe7383ca5aa41ba68758d7a790781c697a832e85d643ad39f98c19dedf9ac17d106dd7f9b28c1db707243bd0d9d868bc42a25194f03f1dbb4e1766da60367ecfd68717a6b355d8486871a73b6aecec5a217aadcf501966be9e172efed06691569c3bdd)
(br 190
(br 115
(pk 8 23 0x1d8b52416caf785f8d161ebf97fc175e3aafa0e16efce89b95a805337e6198c730345b8c39b6d66dc57d5a8ebb5182cdc57bcef780adcee098c5ad25199e61cf482d45a70363532c6b705943f0e57a2c5ace9577e515e830e5c8d811a5faf6dc02bd21be86a05b6568062d06bd5ff54cfca38ccad9adc5a55df80469459d147195e99322f412880afdaa6d8d9868be6417af267bb8c6e4581925163228d4ed31440ebb16b4e8b3fef47be2e081b8b6a45e5144c706d1e9aeddd6d81c08a28b4d6025fe98bd9505aa26af527baac51eabc555f89b0382db6834f09)
(br 125
(pk 7 22 0x1ae2b6ddd534b0d86e051639158ce86c046a9e2a849741a7a1bbe86e0957c97d9c39ddb7049f5a46cc0427b53551ef658d24121b21a4b829d7753d13549aab665efb80cd3a67bc0635d32b5aa41fa8a35eb2da606fcf551)
(pk 9 29 0x26b514190635b4ba0d19153f94b35403eb7a6a6e3d459f5d51c86cf894fca83549badc1bc6a0ef7a26b89e65012a57a0ce7354bc00b537991e95ebf51d3059a7243e856b54d6ff1f5fc0e3ea1824dc54d39ee01da5fa887f9b825b7ef030b8137ea2d2dd43604806096af782c0eb75dc54ba34dc06cff8b5782dd51c8d151e8aacd0b975f6db52cd2d7ee96e1b962b0afca7d1ea4b53552963ddeadb0372abdae3b19dca67f450674b1ee52d523684f6f5d7aaac541b7dbd7d8cec593590c7a34760482edf6ed38f7ee85be715f7a0bab5d355b148d589945c5414efb8732ee7afa73bd43b09916126a90d24bc7fb497722cba21fddea642f7e5ea2e097a7756e6ab6a0a0d9d1adb3ce578d1eedb1554b0e62d025a409d3a647a70ff6bf490bfbce1c9957bba87a5e676fdf4e1c4f7bc398ab3d84812c7cb22dea3d6bbde69ee97fb5b9032ac55134d62b2ad6f5e830ba8e300c631ea48ee640f436d99de36da4bd4bc3d07d1b2b468aaf53fcdc0c1bef0fa0705a907f670ed36bbde237a8aa04d23569bbb4f1f45d7e5165d9)))
(br 195
(br 115
(pk 8 26 0xbd66ecc9afa217754d6391e99f2bda8ef34cbb30a3d7b5eea0e7538d72ca38c81c0c6552d5a7dc0732692bd338ddd28c21036e18ee180735063b2b62cda7d20eecd253738e77742cbd5100da628dbdf96fef00e9c01b545b2cfa3d66d32697bc16bb99f176f58ca2bfe1c2ddab9d776690cd239cec72ee8d7de2edeafcbf517f82b5f04699258c580d8d5e7f81c869900c139d7e2fe64055f6e415109)
(pk 9 27 0x3ff4c398f40e9941048b7115f416be81bdef5636a828f06c1edac5b688dc3bff7d47b6c18d2dade37b4eee6b849aeff10607629adbd78d306f43e819e8fee1dea07711ad78d755bdf7a7d7141578ce9e5e848071ebbadc64dc6aaf1a9ff7a2b3fa651e3d415d2f4df96170868f5bb6bd62cff632eaeed76871ea08375e3915950598caf22d5e1206172e8d6ee6908a73e6e16019e96f0601f54722ad7ee87d37a8db36547825ae820b632e9bc966839f3704934ad775038ed1456bb9a56e011078cba070cb1404572de8d7d5a71ea56b534936c82c370481c8a8f03006be08d49219f7bbfedace9aa8fbb36b9b4a94b26a09a47d04b5c1326add777a8102c5c0732265a87fe50906408bc093d00c115ee8ca3b7d745ae926aa0339f349f703a79b0d75b975a604377d57bab7a8209158e5774ca499dcd82efc2a57bfd7eb751))
(pk 7 22 0x7454d57f442f5b76983a8f5784a89672da71b9274ca6ea9fc54060410950ecc8921d02ba70e5e6515be8a59eafb02f7b514532cb352dcd2bfd3c65fabd4f00b5d700c12296febde3b549fe196a1d57f747d3fc12afbd)))))
(br 163
(br 175
(pk 5 13 0x616d8d83259d4c08a6e7c0277a60ec6e3185aecc771adfa038eda4e741)
(br 111
(pk 8 28 0x1930caa3eca44ca438c332d5e3a0df6cb08b50a878344b0dc37f3bed1f5f8f70b341b2cad0dc6c1c1bf4f1cec2a696da4f15b2953f444d8e98ecba719437439375659c42b45638f52799ea9cab5e86aa7711d09b94543ad41dcb0434d22d58ad43e983445bccb1a8746a0c56762af2bff610eb533df6cb312e541ba710cad34ab3b0adae1e26b793b9d388bdab1d1e9cecb7d8afa20386936fe32de875b673afc1a3b1368afb47c0ee9b5158a62f22460f2458ecad3d58f71906012182359934eff086c7005354f15bdf94618c9068a534ce99bc432334c1d7c6b1e04dab2a043b9b59)
(br 99
(pk 7 29 0x308f205a7a30c86d7e8f741b3a1e3737a9e2a9909a3b95b9846d9afd6b884565f911ee6f15419785c8b6a30f3616611531a7197ead7bf4c01d3370de72b55ea9fdecb1ca3daed38dd94debf184acc855398ace734f183bf747c771a53cd41e232f9bd3a3545)
(br 117
(br 180
(pk 7 17 0xa62306f1c0ed9de95276ac325d5dcbd6a8621d91a87a484d55d810b71c6b676c5303ac9ee152f7345aa58c47b88c2a2b6957e314c3784bd2f4a85cba16b56128a443028a01630b82910df86e55e369cba1e9ab15b33fde84d6380b66866a546615176f)
(pk 9 33 0xdc2965d4a66e3954e6aabf4d2cac61ec0629c8602c7615786cdc83bf472353d15b1985bef42b30b72fee1d7c1ad7786e399b35d6585ce8e6c6986c984f70ab3fc0e7f3701158e439f5ddee51ab25f2730b98f2c9d8b2fd1bb0c6a30adcd5439a2cd26bde9bcdd8c30b5375d1c93ae235ca2b328b8d2dec8babe2ee587bb145074bf7e1dadc7bcdf0cc83d454c98619459a99bcac7379517ec6bbb5cc76bde8d611543a0f4dd330637834abbdc6196ba657f4edb01fabe5d1bbce1d9a076cc2e5c811d0bfce1565d431e887db0bb5c8a374ce9c6ade6cc3b9b084378c2a2dce9b30bef55a0d15a5ad23dc2d83310be296458d10a29c9af388b2f3dcc6bad71eb72d5142fc22538aa2b14dccbd397773e4e632cf7bf2fcbe3ae897e8dd06ce916366f6585da7651905efee6d8607ad6c9d50d8e8ab5c08462a6f3fc6e6918c18bf84c63a5c8c4558acb2b31a1de9d98c7b9aed98dda73b39f31df97e3abb83ac6345df19697ed2c232c555c7d38d4f59b3f33cc68a632b1bb3a1b1517f14b9bdb70f))
(pk 5 10 0x2f4c633cbbd156396ec66e24fb76ade5b8bf36b21d)))))
(br 166
(pk 9 35 0xbe99518dc47186a3aa7f3df9fb5997987c861d2281f311183c0652d6706a1b34fed486f1607f0974760409e3d6acb0e94bc607c2d2186cde0322b68d70e62c25d1daf80e5bcc86cf7e51fc0e6c3b2203f6e022acb66ccb1d09661c5bccbfc0e07d7c37cc875840ffbcba633b4d6021e0d4317d14841ed7c6e1b81675efbdd30a7ee47584bc1b7e51387113b93251823364601c3ee700d4afd1d817f08eb1a6b7bd163903aa4c6de4522d5332bf74d1eee98c6ecb297042dbd2100faface4565d31d9881d1f7da3ddd5e8d667d6e1e071cec46eb3b4aabbfe6b30b30d973337504b8ed95e66996917ef17c2b99168e6dc5d0b648107716eedfa0e9e8bbae5bbee1d39c2c6a5d312f8759f0dd141ba2bef04351d66c0cf3988f4bbef4680434e7def20f751ebd54add9b3babb7e329680a3ebd31db9759b0983403ee83e8fb2ce7175a8875eb6cee0877743a3d0e78d1ed71dceeed97b6ec24ea4a6b0d6bb826bf39da602232fd2d2f0746f375109)
(pk 9 31 0x1a084d5857e456f1686331e59a87a3dbdc6f5646b336e53c1e3abaa690ef4e005a9a44b6e37d3c992a00db8ed4f61038d0f836b722afd066901a91ab3aa632f4ebe0397d8db4b2da07308d296d4bbe585cb4c25393a6035bdea8316e991846d303d7cad36794cb7a99328d9a57f9b14c3bbd0334c939b2f16e69c1feade0b23f3623491793a998f81f19b536bf63365f23ee8a79643e6a95a076876694b59d7ef3972370b988ab096878bf9d28cea53d4d53a603118ec5e26d323a00c9d0cfd5bcee13a3b9870387b2d94371ae37991e07d456d91a1d33ea66cbe099fc9d4c9df4e06c92b44a6274b656e6fea3cd565675b8bc7407bdeb25ba67a8bca783cf5fb0e8bcd299275b60421f791835bc024c80b0b56d8f527933d528f5c0d068ed1b1b6d95eba64cb491ecb7da9e53f1dbc693b86a6fdd0f80f3b9cf859877f387b2304de6a7b36cb6743a6f0334cb7c61d038770366ef4241d84adc370f51)))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.result
