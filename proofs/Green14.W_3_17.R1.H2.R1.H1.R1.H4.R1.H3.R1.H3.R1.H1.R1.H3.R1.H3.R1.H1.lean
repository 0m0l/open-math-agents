import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1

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

private def cellTable : Nat := 0x4002b2000d47b9ed80059c002dcf5bd47b1e98006ec003ae001e4799e53cef2400330f1bc5000d23c2f040031a000ba779dd3beee4002a60015e769d93b6ec1e875e000ff000f1800181d474e0005e749d18001d40004a00028739cd800779cc72e0004c729c939ee41d071ceab8d0005638ae24003120009900036800584000b4dfb7d000db37ade1c06ece0b74709b9386dc4001ca001870008736ada1b66ce000b70006e8001a400350d7b5c6c1ad362d61b26acdbb54759a980058c0033e0011f000a034ad21a668cd3b45000518003b1a067cd0b3d000c580014c003e2001f30000480087c00430cbb2c66195332ca4000420001864991326c819a63e002070010231ac618e62ccdb150002580080400406001fa6198530ec218860e001dc60981312c04003c2000445f97d2febe19c5ee000ee5e9798004d400398bbaed000c12eaba400136001b9000e02e2b81725bcb9adc5e16d33ab64001e20015c5a9698005b4001e4b3acc5a16580042c0032e0013a589612c6b0400166000c05795d2beae16456cb5ab46a15980066c00128abaad000388002295454e00112549512aaa8400322000c45394d29ea6400296000a4529498002bc00324a3a8c52145296a24001c60007b00032800709404fca0a7d0009127a9e1424ee00165000582729c13a4de00097000ce26a9a40010e0001d000082629840006c97a5d0010480001400452002164a9292569440044893a4c4b12525a924000620003b001078000692047c90a3d0010623a8e12246c91a350002b2328c40026c8ba2c4c9158005691444c99a244d911286884002ae000e04390d80024c0007a00050429098007510841c85a0d0006320a8210c40e0017b000a12028040036a001f5000f61fa7e0fe3ee0006f00027800768f83dc7c9ed0007d1ea7a0fa3ce000a03c8f11fe781023be000db0009e8005a8ec3ac769d5000a78005a0e839e001ad000488001d8e438c729c50008b1c2700e637c749bc3b8dd21e6e15836e00139000d5800154003d6000170000a1aa6a400438699a4358d180082c0003c6799d0001c19a660d032e00046328c91ae640d831e00194318c51b26240030a000cc308c1186604002e2001330008617a5e0be2ee001c9000fe8000bc003fc5b96d0010816a5a0b82ce001d22c8b1172584003405795d0006815a560ba2ac5f955000bc800200a829e0017e298a580051c0015051944290a18005d40019c4f93c2809d1524e4002e60008f0002c8000cc0007e0000d000038008889424c4a925000151224809623c4b91d000f311a4609822e00082228891324409a21e000de2188580023400396001e9000168008540004c3f8fc2007d1023e0821ee001c41e8798001f0781dc418ed000690ea3a0841ce001310005f0e2384002ec378dd000648003086c1ac368d41c869136344001fa0006b000fb8000d06418e001f9000f70c2304000c42f8bc1885d0ca2e4001102d8b5000550b22c06615e00079000d90aa2a40035e001c7000e80a2284003442789c1484d0a62640013e00124128490962405611e000b90008d8001f84410c22885000750822040017a0009d000df8001c83c0ee001a60e83907a1c03e0dc1f86c118358002d40037a001b00c831800638300bc1985d000a28001240039c158550002080010c000460022d0010904a1202608e00227001100421002207c1383c0a01d0520e4003b200066068190360c4000b80b82c0b01580029c00300098240501105a0840025e000840380d8005f00c02e000f7000658004f80801c0480c0280501e0203400c3380436801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x30001104000000000000000000000000000000, 0x49400e00000000000000000000000000000000) ∧
    ClosedState 279 (0x430001100000000000000000000000000000000, 0x49400e04000000000000000000000000000000) ∧
    ClosedState 279 (0x4030001100000020000000000000000000000000, 0x449400e04000000000000000000000000000000) :=
⟨(br 155
(br 158
(br 172
(br 156
(pk 8 31 0xeb929bebb57c224e9b1c95e247c3c43d49bbc72b6894bc2a4baa298b84e144ab55170e87e14f605e711e7b138cda857ac0de23e7114f5d126aeb2d87f3c0d2a7a1ed2c099aa9f364a87c6c91486a2f1ca65225b17d250f354bdd66e1f88c5f821386dee330082c9d7392d9e9b17daa92825503492c917c66391a5229164354b0b3ecee624ac93bd4f337571c73c7a71ac95ff3369c3d76fabb8023e397a8366c8c55933c8cfb1a5321d0f950532d3a08c4c2c0f528d8052f1c60ca93a87b54b69b17d5f4905bf)
(br 146
(pk 8 26 0x1f8a62ef3228a8e5125b158f42f8d4cf7291117773e78e4563998547cdecf3b74bcb6270b38a4bab82dab8a94f727724eb7214abb2df6e1452e5323973a15e24b3f36854445b44c915cac08ab92a6dd7369e8a472234fe79c5966d0b2238e53e4a8b8e2bbcc7eea67a4a289c56e255086555f5126f8446615e28bc3ee5cb676a48ac4c3d0ac9da9aae5d24b6cf2160c7d3510cfc5f388592a6c3f7e118da1188a59be2f87c972522a91505f598490dc5c2fdc12edd709904a9b5c20dcf1e8ac728b9aa5e2aafc3eebf7)
(pk 9 23 0x10d7713adc6a55c44bc709d5d5f09e5e1aab8099d45286c22b0eaa89b5c52f118cd5f278f0a91e330157c613f72e02e7b512d4f723510d852f712a81d151f95ccea4414341d5c9b42b3203eda062a5772e05c432757c02376a1fcbcaa3c77b0510f4fc02892da64d4b95aab9c5696cf4906f2e224bcd43e2b7e822551cda091aaec347b7130a089dea1be11df12f0dbbeaa9ce86ebe1934e836ed35c5983641bf1104e3553d5c99cea152212be5fb847e230d8dcfb3272f10a9155288b346ab59046aa8095f3ae85ea8657dea7d0547ee10ad0c3ee38f7c3fac886466d554224ddfb8b08855f16602f2faa20d718628ae7a1edd63e8bc1a9b57cae3345e0a82b552e4a8179c3d0537385a9766a1314c5e5c458f9245e92272da265e47b847b2dc152fc7cf4bf31e72ff7)))
(br 180
(br 146
(pk 8 26 0xbbbcc2233ad9d506390da9ef5698c4975642385ece6cc466f5368471f3ac8c3306c69be5b6cc72166ea0a0f8cf4c05951d08c631e19b2c36b71c8597aab92e1197f1c570ed78549c0209db2921375d22d984e849712e176c3d0593adf4da315dcdf25d5ed31847c142a5f738fc02dbeef15de61f6a2485b6d485c87c1b1388db30b37575aba65223347834aa0d52f27dfc709baebf53d29b62382f7)
(pk 9 25 0x19727426d8945bd5342bd7162238e1f051f836a41ef3d83291e917d783ef3297b8f63dd2611440a2387ca4692c0e43a3ee747bbe73bcf3cac09ad8ac7ae9eb2b60887af6231543a8f076a88f443ebc295fd702f985697aa3a609533d355e1d576a26c165b032bc7d243dc74dbf0aab0b62e2529b14570aeea0a8f0a2fb712b549aa8a1dc334a0a99712a184adf8c1c54c96d6e151adb448578949aef667538f98ad78540ea05eeaaa35a4e8b1289b46cf988c02554742a3308a2e570b1096e68f32a8ae92919d5b2289555d4fb4d1d018e43bf5c9ce24793bc9c262b199e93a3c5be9716a95d5af76d8e45515eb02e1ec5e288efa648bdb5ab804b7140f956d9b402f7c18220b47c3cad43de6f711e099d58e5f04b09a3d07add7517c477be0c3e5b43dd7cea7dabdd6a45b8e58e333d0315e4e2f88c56d41f799847e6af76dab4a4ae2fe7f9))
(br 186
(pk 9 31 0xae73b596d89d5545d5415d76c5ce8b9a947370ac1698155d9fe6fd27d8e36357731db66daba6d28eb25916b0b3e6492325d771f5b17e86d2c0cef98df50eff99e6545af26f86cfc572b3fa34c6ffa5b214a79f59a71e2be58f61379019aafc7c3b8d47e1a27ad1ea01dbe7a7c59d6ce8b3168553d0f4dc190a0cc909d93ce1df2b27248eae215459b6e2917492a3b91b9d9cf4b7d8bbfe8e9e47de3df8bbe3f48392779154d828b32fde71db3a03eb03f27bf2b80cfa138ef950fa48b44c2c67f08dc5adb79a7c56f2bf05828a8962fb8842b10c53842f5c9ff7679d74a1f07b0ff091ef79f6cdfb250599bfe9e747147e1eb811e10a4f8c9ee7e0ced9750995c7edb73b536d3ea7f9ac8151f2b8d56b73b3c32db0e91eb78a0a2a324fd86c14da348a92bd46747edb37c5993832c7e2fd6485df4ffbabcaeeb15495b81bee6754f351dc9f79ad0b4276cd5a1a16b5134f8748a3e9257678586e491f67b9d15753843fe6eb9e67d2b49c3ba5a9)
(br 160
(pk 4 8 0x3fe96a57938b31e95525ab4f7cf)
(br 190
(pk 8 29 0x1a6f76a527b84e46af1eb88af6ba6048b30b07f6b1bdac4af2aa58b7d17c729789d4675d555915119f80caec7ba87d7b8d87f4f0149d551255792f84071e2947a287575759a8355d049d190fefcdab70abbbeeafd8aaa4224e9b22306e39b42af5b6b0694fa975f74bc2aa5e1615423dd59ed453040a373d8afa31df9e968af7b71c51e97a24668ae5caa4e0d72ecea15bb4aff48b41b2492963716689451306bac3a25fc5d276875124e0d3f0adab4c5a837e63844511f9556f665c0bcd47b0f94a4aa88365e37458798e7be6275590f89c1faf4bcf33d9be2fa6caa8f4271b3cc8c0682077cc223d259e79ed465e794a24df138c9c4f7afb3c5f451674df5b25eb82b4b3504c7a4eba8177e8797e06ebbdf6c0b290f88dc25780f275d711b5ad)
(pk 9 31 0x7e05a0b1d15ce3edf83f0b02c8dce26a393feaeb883fa6b0f3698fa63d47ffaeba92fd6227d4a08fcdabf72e298a192c55925fdd5f4eb62ac8c446e5cfb16ccc7d06f38b45895826d4233d67837ac5b49739f62d15b3c7a0b7e79358789d1f88c62996c5d67db3c5a823d2a82aa526ea1384eb6160d135c6dd55e65c9d7a82d5c75c8cf67584d25473684e0bbf06dd5d77a81aaf89baebab2d77189532e0de70a868cda6bb8c4b106fa82e1e5d55f1c271ed8eb727ca8f415d6708d05c5f30e5e28ac7a922282f678664e058679c7b75ccf4e9187d5202f5fe64b84ea5ff52c33edca50f797580d141a4e1605fbb9709c8d1eba846f705cbbdfa502667a591a1eebaea4b9b57e2f8fdee6a27292501124695c6272e4e189f9cbdf8d40c27f2798af3f176c05939a86abdcbb069205c09479b57575ceb36c9efdc223ad))))))
(br 159
(pk 5 21 0xafac7e2bccc35299777aee45277b82c64d4fec70652e0cdf86c8ddb12f8341430eeff)
(br 154
(br 126
(pk 0 0 0x0)
(br 184
(pk 9 24 0x58aee1384f770b09caea48ade4bb65f91cbbb68298a4ffe3fda9be22259b5081d6f998da2bf6c9c42b116b08e19b19225a24c305a11930ca494374f0d6579386ebe6c4326dd3065ffee1ce9fffabeaf0d844b153c334badda6bf1ed5b1e1f1ce4266d89fe6a33aeaa3eba432e4d6e4205db1af84e161f9acace996e76bf53c8c7f09ffcde56e771de3308a49ff9f1c4e55169cf26be157d9aac258a252c35e7cea309f434c6cb373a5885982e49139496b8de7d6753f86d78a0d8aa6ed884e0d2ab9d360bb615a28b12aa11bcfe89759a8b608142a7f0df06dc140a46d88d0a7fdfbcb176a47c521fbb9fe0a926b0689d3fa5b9f1c57dbba80b36f4521b71595c6b12cea7dbad2c2d370b085ce343613a91ad8e22b0959d825952c5d69d777b372277628a6c4ec0b3606c11dbac67ce0e9aa7f277b82814ab51ab6d8b37bff3)
(pk 9 34 0x3f139be14c94bc57aac7138cbb2e706435262a58944ccf8f75874762a84f12253325c6fde87e271d8b5c2d7e29153757c37c33af928d68f45738bed5491b9f8f6eb7f0d7042be7ec18449c7b6a8dc5682b75e94b505ed7e1b1a91dfcc257e247d098ecaff389664cafe0d14bbcf3f0fe6ba4865ea57c446ebd255bbadb48227048691f0d60d8203291bfb877eec12c6cfc62275fd7c4b05dc98df1912f3a22f3f4db3c3aeb55ae2f84d7e6b2b222bd12c2c5aeb7230fb0feb6364779a9b2326aa2e7435b2e350de72ed591124a9afa28edea1044c1882f75c9d57d2432539e615b9255f4130a265f76ec99717e23eb6dbaaadccb95cc71b410fd4a241b25ea56099d9761ad413271b44b27e65db6611930fae8b7ab372b26fe4944bd414d4a79c29e74937f3a2edd682de92ebbd44e45eae37bf9aaa432fa73888c4daebd7d1562a58e7047095aaa8edf47e05d2c36bb372326aa22ce9ce9d0171b3bee7535ccb9f42913c537b2cd55f3fbacda8937f3)))
(br 146
(br 156
(pk 8 35 0xaff83d09adffc693fd6c338deba43a1ebf96c1675e4bcd5eafe392edb32c50724687d06cd3d06ea93f5e6da3c9d1fec5e6afab9a82dd35c455c1b598d0fc2ab5c96196de60b1d793b16aaeaa42a65db12dbdde6af8b55e4b9e66b8241bf268ff574f52afc9d1acb6520b619bebd5793833f1ce4c75751cdf4106f59484b8363bae6fb646cdfff9d6fb118dac375d7e6a3e272da9ed897e16f357c443d89790261472315ba6bd55c49312a4b894d647e3834279d492cf2a9845ca49becf7d96e914d8be6d25c669b041376bacd5bd917b3d365ffe1ec48f3053d5662702f649b7a1ac4f7e2913b1c2d5f738b4b6af4b)
(br 172
(br 206
(pk 9 29 0x54cf23dbf248f0a27522aa241a7aeb0f9aa5b8be9b2d5528fd1e7a978685430dae4a4ba8ea7685628b92892e1cfa8b92a27ac7b6621db91509921e9b3431cc48df25758e5774d87abdb3c362d7214491e435692e4a598df0d2f6f5218be4b90ed846ec1a090b96586cf49d5c528ab61387aacead545f025d64252d42dc972afa7dbac3d2a81625cea699e3d098cced3ed25cea24a25b5e9e732056a04ab95847ea954548a6455448f4725b17c56772bbf59ac2a27275240977792e3125960dfb5686c164a3948baccf535d0abf8260dc50f828c2150ae3cf464cda110a8d73b42ba6f5575cf0f7ac1450d9e5504e2ff32d91455fc4a3fc5e662a4f3d080aaf1221e741b6f99e75cf4be3f81635b84ed199fcf41a561eaeb9e7e3fb3eba16e2cdc71fd0d77377a69091a47f3597b19836dced92dedd93565e611543a9a8ac15436d97c1a97a925eb6aea4536eb44c1)
(pk 9 28 0x1064a29fd126a413d0ff04a7b93cc5c9e949170d5bb74ed4d2b396e764924e4b6212b45e3b9d532f1232efb1b59ec524abb7aae6f1f68bc5ae893794aba4e15910f45c8b7d51ad98cc0a5f10ca8864e05ae84e439a493910deab8d56c278f094f629fc4313acbc133d24fe6b33c3a2a8a9a27537509d138e486ae96c43eb35572a8f30d75c7eae2ccbd8a5ecd16bbdcfe3e2b9d7aea289dd67f10950850cfa2d745e1121fe7a1b9d15509753339deb6ce9fc5ae5b1ac9df33896c5af340b5c35d72aa3593eccba2f274b60b6f2bb7b8e138423f05ecdca2f4bc9d0daf459aeeaee3a087dee927fbf05dea2114d72aa85dc42b05765b15abe86b9767a8a3eb1c52ed309bc5997a3d77c4e893545e7d898dd82b74d8ccae6d2b2134aeb355e907dcf730b3c3a3136b7495344e3f5216ba8e9ae25dcfcd902b746fa2f678121d6eab984d44ebaa914fbf5c820557ae82b9f7d71531de1d3f8b319968b13923d37bae3c0d572a80b80b9aefcaebdcd5771f0a894cd5d166bb8346d35ea150d2b90f5c674199fdf8fe9d5b8ff7b8f83))
(br 167
(pk 7 17 0x1078acaf9e84f590a8cea6eea13b2e6aeb22a4a906ed84e639595d083341e35ad7366ae5b7969c157150e8b0eb626ebfb674bbf2db59336d086fe3c9450d55ef4a7aee1b359b62752ff5f25229b711e87457d9945b499a96c5652f2d383d7)
(pk 9 31 0x18e002e466c85275bda5a83b2631612eef2ec7d7a9b4aff5d7641cd9eaba05e3f6c5d76ce8b965ac996c6b11506177aa3dfee541a25965b09b7b3e936159add7bb97be6c99a58369dc70278eeb11c9d67f905575c255975c22133cf77b9db5b8875365b758acaf04cf15420c46a0bddea1b2db6b15835fc144e998c74b21dd2086829adce9bbf0c41dbb2ed7732e33479e9b43dbabc93a25a13bbfae3e0fb52082a91d7c76e90b9d04a4d66f997e4eaf250baabafc572abb3e9aa8e1f57a2f2d817154eba9e330a938d55723c6e38562ad5340d572ad7c6ae7bd0fb3d3be37de8995feb2fdd753d77449bc145f3593549baaf27426bb02ed502f92139aaf41652358378eebf33e22cf82abaf775a0a5c18938622542bb2aacb2115ddb126db25795759a8de4e259e864c7ad8c5074d47a970364b3c7a9b3ecd4d925caaae2982497f2bf665b8289251452a914db667f358b8af15ef648f67c053655f4c2ff9db))))
(br 156
(pk 9 32 0x2d855eb4129352b9ff279c22274b726250f4bd923effb62af65c1552dd865fffdc3d39ffcfe358fe078ec7d1e07d4b2d1d8d6af5d4ef9b87a2aab30effc07aee4ba5ee06cbeb27f0ecf6822d0eaea1f139abad1e77dbe1b8113d727ffc40dac86e56597f70a948c4d47696f57263eb62bd1dc1b81ed35517bb935d5fef55e918ed0a834da2cffc3eaf6d724ef8b5d2e211bfcf43d03c85e3c7d938963b83bfb898df1e9ea96824b21d166a2725d8e3e95553d5ed31196db10b337eb9fb0d828595746b29013ff3341352924de8dcb5c37ded4f25c32f47f775c3f1baad7259274979b91ff597b8ceb7c35f26af6980fc189b0b7b9aa08f77e15c4e1b67a6c59877fd5e2a9fc7b75a44ff51cb6bb7157b78b4e1f715d5d16a6c7b7b9e95ed44ba64bafd076c65ceca58bde74ed7c0b5d407aec6b068ec13a91c91f4a4ac98a3caa93a35ec5c43e0d78e0d571d9e87a06ab9d44fb411edc3243e261986bfc9d1882a09a84ca5b5ea0b3566ecdaf557d7c0ef7a3789ae8bc183b5729579b8ab5c5980f0daf7cfe23af5757735138d671371e972afa9e25c72bc6eb7d7068079ec16271b8ec7b7f3f350f)
(br 186
(br 212
(pk 0 0 0x0)
(br 160
(pk 8 26 0x13d69b4259ea4bc8b3afee73d5c9aeeae15eba18feb64f85f92a4c7cf0cb92dfc689f432312afc96237a8faebb9d3b5ba84bb917a584c7b3be2375da87f2aac1a18124e88d1e5fb50d1f07eec6e068f9f8927dc105759a835df3ce78eb3da0aff743587f067266e1ad4fb8835d2488d471d92d8343bd0b623cdd48b30fe59bbd9e61739d76abf7a8d379fda682f21d84c0fdd5a253d6c496bde1)
(br 172
(br 206
(pk 8 26 0x6a2a8b064ed1ca80c54d5ba3e93a1f18b9c474706819fb3c1feb7089643ee1f34901b4321233ade2f82a2abe2cd9ee1478dd2443f33d849e1139a8fb47384dd489d0f8aa4a3c7b0483727356f9c22375cb5c277085ac3b5209167b63f854fe4f5d3ccebbfabadb7a909bf04f3068a854117d36b73cf6dd75dc271b0ef85d74f3cf60cd419de13552bd0fdce8aeb6788ca5774a3770686ae16c9d15d61e8ac5567a187db79df359be0d5ebf8ffce212bf087e1af5fc7)
(pk 9 28 0x18351c95c2f32930b2313fb7c65f532afbcd0b9b8a3abd742351ab5cc1d513cc8c7d3682c3f836bedabadd1f8d95c86f3376ad704f677ae1aa1bcd5441659819b56f79f58dbaa2564455d42393573fb3721d96b8eef6f4f8a25435a39b9fb70b7c59bac37133df02cf9929b5ea237b9975d3ccd66dae867a1c9b52b3adf3a8a288d1aaa0887e6eb1a89b8855fc6bdb910c6eaf82cf9a172ad7427990d544f7ce1db932d5c263f8f3aef336f84864eabeac9fcce9ee3e06d5dacb6e47be16b9ac84fee74e76a88ce959e1058ff1ce11baacd5457a7690cae70c98f1be2f23caa72fa3a7f1331ed50416be5b9c72e292373b2e2540621b50a95dbe5d4dae23e359fc57827a218271bd5d1e4bbde8e6a7a51d4bb95e82d7780264b7db3a27350f9bd5f7266dae43ddab5c144f4e31e8d55cbe83e1d41351596d5fdec1659837944ff1787d5665b21af42a6bc70272ad656e1d8756c2b7547bae138675d57c5987d1e942aa18d66f293864a11bab60b3efad97))
(pk 8 25 0x1febd83362ae1ea53695f772bcaa57c78b6bb93ad4e4efc574b16c628ba61e918bfafaf9be0f7af8e20cfc9128068229eb95c848ef9eb6ca7b523bd773e255e9b70618a5f927c03f28abb93a359b7dc2b93869dded5095e65d7a3e1eb1dcbe84d5d25c9d5f91dec1abe7d3c914f5249d5ebdc6b119092c2c97c9928c9a175f896a39f4d55e3b2cdbc7fbb2eeb6352a9552ee7be13bd6a887df2637d51f245e7d9b4dbeb410addcd5cebb7ab2e52166f2a0dc5d23cbed972d93aafcea79258fa843b15739487cf625972f26ec5fb1109971d00de73c2a572992493ec4eb40b1f48f0c49c35764b79493f8af9e7a4e9a9ee3e350c71c543e9f5fee8fb7a82dbaeb8d75e639553fabd847f2b95f71cafd78ec3fcedbf3))))
(br 151
(pk 8 38 0x51effc4eaaf8cd7e588ec5145dd7451b562bb3778763e6ac3520b1c8df87a44666f1efb8f73dceda819ee0a92425147a1b5ebd447a67b8880b962bd554ffc7568c7ac954548edbdf98b452bd2aa1f63a1ef375f7477c748f3ccf63b1e8b4aa9b83f49618d5657e89748e4de914c80d77148f70f02d3d367b998599daf5ea2356b1ebcaf3df4e091e87f900f6c6a2f7fc2276dd798551d57d4f169397e3f5d93a7986cd977d35c3d9ab7c3be7fba3642c88a835bab44953b61e8b33be76ab5b64e2d2c5055ef2a7b4d2c7ab743bf31a6fa6472d88178a6ee2511478b504d429db0d8449d5642d41abcb179374cc97d692e6d8593be1102e58bcabd8e82e9365b325d328f1992e18755f0f88d4f69aba1)
(br 190
(br 160
(pk 8 24 0x61b1c7586e1b3a92e4e15ee9be792fbd4cf5f8587e546abfd32ee4bd3cbb6192e878abd48c0b93b754f3adb4464bb7d5dda6f55d80f1557ead3d1489fae1eabc65c2edcd337c97791e8d623156ea4fb8af6a23048aff71b8288e7593af58ef5152648ced56a49ec6a11e181243db56edd5eabc39358ab041e93afcda437bd74569772763b674599b2b702e77c92474301eeb9e52bd446bd02dda8f4b)
(br 180
(pk 9 30 0x8e823bbcf63302a92fc683eaedb376091f6e3641f5729416be625c7b02e41759ba1f6a3577cafe6460691ca706612061bbfeb743dd7def1c7fc78e808c79666a8d546b51c7d3ccf7c3de0cc7658595747b5dc16ad6d9bdddec1b4d12963582572b48c06517f8f6eb292ba9e1d98c78fd057769bdd860b3788c63ef66f9bda6a382c96cfeef25db6ad33c54d60360c6c940d1d798b37264b37d0f57d711ad121fe395a77c2d78af25e756b337b38d79bdb2e6d81bbe990778ccaa86aba73a9d3ba2b2e4f5c778675f4ade26ea92677b288575796c6bcea3b89225bdff8571aeeb356f37b162deafe4caf2bc1d95ed8cbe88c175645125cda3e8cbaaa367fc2dcdd4f7c2cca7d93bf1b5be2c7930d67a3a15d2c032bb65e663df88cdf1dfaf0b270a4697f8edb0592748270f1184f5e2b450ed5f46b8079ec749bd09c27ad1ad1ec709facbbdbb3cc73b20c3c1613a5c52ebdb018c36d938ab503b2747e750ac979847820b1ac49f3c733af58ef959ef9)
(pk 8 26 0x97ba1535b3caf8e978d9478531e1e82055231e3f09377f6eb8b6612342b0f0ed4fa9d61d74b051add0eabb8e837e6e8ae36bfb71263d8eaf87459d5128ed7cc164abd07469aadd12aa8d60a0b06eba4abd6d95957d7a6f3262ba5a5e522b9b8b611726e74967671638afb6528f02ecea1d2cc3b5bcf41dbe6db575bd7a5235a5e57d28a21d2a02ebd2f5bc7b5449c2a6ff719e6a14852a326056f0e8f4deccc6aae379b8a628d468238e378c40ba3cafaaaf52cc97d51f357416c192af47c675370ad75acc1de76876551eabe1147b1c3adf)))
(pk 7 18 0x1d75e3fc16da646a0635b1df7dee41e463e932bb9d6ae157d83652acf5c1bc323da9476fa692ec8e7c60c76bbcfd3c188dabea7bdc4702f4ddf87cbbb0cbfdb0b0d76d2c13b1c5f295bb6f0d4f6d)))))))))
(br 160
(br 162
(br 126
(br 139
(pk 8 24 0x1f8da0aba0d97f1a7db6ac837354182c877d908c228996fb44aac84d26dd02ea73befe3ec298dbad50c874565941bfc08867f45e2cc0b873024ea9d12cea42b902dba4be2ab22b274ec15a181772603d833b58ebb2155ea876431fb84d4b943a6a9c22a1e32770605c4cbf5d534079366a76bbcf33d0ebb4bdb317c624e90b5415158e3b6f09d029442dd1b4efa6e2ab4c7865c8d4dd82ed0bf3e3b42ce135db09b0b2fab375bc3bf8d56826a6f3304c368bdba8663539daab4cb1cd60497aac662a90dab9e3fa5efb878fb10a9c2cbbcf2557)
(br 123
(pk 8 25 0x10f8cc65676a0583dd33b0e43cd306da60eb2c3306847be60eac48cbfb926954873b5564a87aec4c55c5e96376ee861b69ccbaed5449d25909fd562a90ed54635fd59932fc8c879832105e37d84dde753e9a45e86efc50268bf1b3aa77aed4ec19847fdd05c7aa1ea381e87a04556d4d3dd975da9cfe572584656297f3e4e90dca05c130addb8e3c7f43c852f5c8470bf3e43f0a6d5a2b10dbae55da2e5bc3c799643c7a4446ec84d173f6dc53364797cd895d5936ae05dd66a39d521c5fa0c3b508e4df27496bb21a9d836a86717c48aa8bb7b8ab0d3edd1ff29d94b12dbe2e62f01e21b2efe9ded560c729444d0efb)
(pk 9 30 0x1ee669b29eb46676e592b6daa9f4c9384fb582c338b9c36e5c8f705d3e43878fe4d92dd730c543c0415bfbaeaeb6df6451590ad1676aadaad3575b6f709a1e0135911b28a5c9da052b69914cc70c552878c64e6df0b3ac4a83183e16d899c2fb8713715ca0162d7edb5b9a9f6eb9ff0c2454add0f8c85ba67597a834c8acfe76ab61ac9879714c3333512f5af54f89c8621e678d767bcd506385daceb123084c560a9b22e7506edcdf7e856d5769a1d541da2c22e2667597a94d19a0f5062b0ea7635bf3ecff1e19b7409252f8160400becffd6356f32d5665cb94c93a7d8018a7b909377998c1f0baf567b90643c29161f190f81396682cc1a1aba00cd91fd69f3af0daa2717f1cc370a1efd43b6c5f40b5534d433bf0cb52d36d9af0a0541d58073c3570f2aed4eab4509e1d0f7b82c5f40b3d473852bace43b2b5f6298a6ac72a10f065590cd59d56a225f4acc169b2562cef8266a52e4e0f8bc85bd8cc556ea0452cb6197b253863d3e292f8e4e1333188d5a9f2a3be1630c0c505f53aa00b2c9d419726f1df0ff75b6056ab71c817958cb923e0477caa6f1d8beeb2b1cb8df63edaa6fcf57)))
(br 151
(br 167
(pk 8 30 0x565cabd45e3375c533b8f67da44727e9fdd737cdb76af4680cd951cd3277a7878ff126f73b3c23c4c68ccf7349b26fa05a847a919d39b8a5280b8dd9eebb94fe46353fb7485ee0369353c6e9defc8abb9fcdf0db75d723e8ee511e3374d58a4e43c9de9eaca7275ce87f4bef417155aa8d5556bb94b133aa1085aab1dd22f6f10a5678848d5676155a737b948246ab3659e6a1c938dd5c72a127464d1edf50b885df726bb632aac1b622321f4eab37d7afd53c4e57c7)
(br 165
(pk 5 19 0x3f94ea9f6422cd9e67b2e2bf2605d123f4d37b744bbb728dcdabd)
(br 119
(pk 4 7 0x1aa5bd5d2554dedbefd4d)
(br 177
(pk 7 25 0x6985df3d7e03ccfaca2a16344e39b5979e0492ed9a2e3144b1a29d44d95592a1cfbbb10baea443ba699ed04fe5d88f019ea661b42ab3765e4bf1e3984dafd3fc3c354244bb5be1ab19da83179838ae230714a28115a24de7f0e5d57758e3fb7514e4dbced297ec3c41326527f01a712233c18b35fbd464cb153cde03c951e3b50aecef9fcdf37)
(pk 9 32 0x3b0d92ee76af521e43c6cbdaddce1f8d4bccf9a310cf1bf4c2ebe381fa172b7d188dd15eb473feaaee6d31c01ab2346a143de39fefc393f5df4c1bcf653c2b18dcfeeba041b6b7e1feaf545f9efd406bb9b72c366aa3b7d43dea1369b9dc48fd986b1ebd81de5d3c291f3643d367f63abbf2fe040dc3ea9b5776c9a71700a7b6acb238c64ebf61b7e5fa5c04945e90e98d2896365b1c9c4b211eeb4d352631d287319986b5414fde9b5450292e01cd9fa04c63da3dfcb7c771064dda1ba5f7a7f22daaa6c05f561e199a9384e25e9e0226b505138f6450109ccdc50243f1f49df87500f525fa53f4e5eb4e698bd6b4f639df31eacc6fb0cf88679e63011c8879c9577568fc8cfd3074782036d50277c8535be8d23f0cf1c037e2314f19df9a828b57f2ab0f2ac9c589fcec879c887890fe769a094ab7746d5398342df)))))
(br 156
(pk 8 38 0x6a1b36bd5d6353e4a3f32e0a9de2316bb62b458a2c77acea3745e2a9489c9aae1bef63c8f8937cbdc71d9834b10ee9bd82d50f622f87e306a91ba3ca7b0c9d5d09d867e0d0ac71dac6c74b834628fd37a98614417232fd285fb4c15ade98cc6fea7b624b3bb546e55535cdf25b9d0b1179d84ed163fa5eb260ef60d3bd0e03c35768931c5e8ba3c1bab04e91b812e22711b1cfe6a4a43cfe768ddc409118289c9535efc960bcea3a71a688d5e9c4b7d87f16ba9ec37137828dc76c7eaaaa20b0d9624ab5537c9d3be63275126f63e0fdc0d9dccb92a0a69be276395cfe3b3ec3b0d2bad552eac36dbef5127bcdcf)
(br 121
(pk 8 27 0x3969e0dc1ade6c8d937f48d8371b346cb5796fce9cb3a63ca856723fb0db4a78a47a2b7c9906eff8a1cfb71153fa6c554536a25eabba1c346c7f37962873ecda7e1f9a4dedbe6ef65a6998547696308fdb64ba545c36917a188654c594b18ae6dbac30588e9c371b0ac527fa645e0aee82fb637b0da4c69377a9d1205ed91fd8db6df0a937180beda1c59b4c9665958ff9d4d36f9d276d48f7dd694eeb2fda8de5550e3b0d6ac7aee7d917e323c357735d306b7ccb2a8d6244ba9cd51e349b8082123661c7a453639214debc71aa546ea74788c0bc971586f8c9a6662c56d42a09229ab68db2b6e1f84a576f2ce51d8ae18abcb01571a63f6d9abf917d69f6450ac19dad9908d21a51718966681196d63cd547f5b1c056aae65f103)
(br 111
(br 181
(pk 7 30 0x1070c16e54492c6e6f30e1e1d83608873d95155af43d9065ec5ada6341a5f20dba7ca9076b3f6560ad3e3393c5df8750699a2e0ed97ba4563b17c277f1e0f6551fd6369c9773f00856b400e315ab9a60b2fc4dcefdb743a8e4869f75ab5eeab0acf)
(pk 9 31 0x60c063f65a1d4753dee97aed0ef7408cf18be1ac582bac7b6f60373dfb9d0277a56373a74d5ac277768ccdd2f1c8acd921a9e4b8fd5a4ee14c18186efe8bdee576f1863c41e5104cdc9aa81897d2b30df7b62c61a0ca0dfcec4fafef4edb4597e5e93ba932ed89734e4375ce779372aa892c9639d42b869bbbe1dac68277d977e5f8192ead1669669a8e5773a5e2b1deeaac5f97f836f21a11138d1aab9d7b92ebf0a264cdd0a4b375fc6f3fde89d3fcd11efea0d7642e960c83aa812086e59bd368e5b83983efa662d04babff594e9a9f371d2c6896a92e9d4917db00c0c46b761e7f6374dfa9eacaac162382786db3d9ba28904d2bd6360f9cbd21637292d5a6eb06bd29d2d34b17684777c81479728709869082da2cac6757f6d9df1ec961373ad16df1078c9d3813c6515aa912efa7797e3be16bb90d35b5b94471f9486ab58684bde7379cefe63099b947db0120252e4304c2a1cefb1ceeab17f2f3f8dd3eabdd3742656762ddea23b1331e58160675faca7824b7398d860b559df19908295814b1d5576d0a8a20316b8de72d5559b200ab99712d89a70f63cf))
(pk 8 21 0x47c3d34349abf6f2917b34af049aaa69545396bbd6c9896452ad5a77815bbe4de23b26e7955d247b78a9a6a4e78798ccc368483124d370cc8bdb69c54dd87ab2e55d9bf04ad1b29c0cbf6182c8f0337db77a43d4eba808514794ec35691aec83ba1bd31badaeaa0aad45e1b0c997b4e06db0deb3ac5402de1334e8bdcad3bf565d74392cfb3be2a80e695a30db40c351eb45bf45804ec22e343e9d962ab4c14ded8b54825436771133bb0dd60145e23377f))))))
(br 158
(br 165
(pk 8 30 0xe49a14062d65882d41b18126d579564ebbb8b1818fcdae72548b8abcf2543d636cd12e24e5b4ef15d7b3c8994e29b4b14d15b49abdb31896cfb490fb3e6c4bd68621c3886361386dc536d569aacc6a77e0dc3cab520f4555e2b3b512136593b3dd65297812877143d25775a490af9d49dc59e8786dee52bf423d807bdc95022ccf240a59a29ffb55a981240cf84339ad82370ae279a10eb7068bd9e031a0a61aae958c095fa1eeb15c9c6e9f75dee3d94db84228a185b5357a45d66d438ae78868bd9fd22cc960120735ce0d6ab4d5a42eb299495d0273852b0065600f3c2a45055a158d53c092fd2c552f45ebb05c1cf4938ef90b3cf457749bb5)
(br 177
(pk 9 30 0x1e58cdac1a1e627dbef856480b9f9e5625de63232076b3ef88f4989d3bea721a98a412251cecc11e33091c239b6ee1166f953e7c4d8f1a21edad609d2c18f8dc158e8fc60b1f5122b0d439b21fc0ba46e0a6f948ef8f83d8d97b4c2933f26ef32dce8dd0ebf251fc881bbda5fce3d0a297b5162531dff24a3e8f5c50f69b9cd60858e9a747294a1eb11b828a5be810d3502ee7459b4c97becf306ec0c9cbe1e4e97b35051e8cd35cdf6ce82dbd8dc76a95aa92276e0e9c3971e3a2ee718f2c598d2bf5ba3da6e55388c693ae939e042687251272c333af1e359ee912c092ecb204a91cb8e04afdc98fa85c94ef82b7783492c6a5a6f304098c4a63ea9ef7c5adea3975d7ee73f1df6387c091ed4ed32f6bf40bc8a46a44ed7147857ce0d93a4259c520b1c1631f8c6a9c599e88233c6635b1eda64af2fb0691ea752492cda6815f94cfb37359a4d41630dd9f1e3d99e832241bb1df3ea1e4d6a67bede56aa05d8361e1)
(br 173
(pk 6 21 0x6a8be52e77102c3d1487e783e51c4206cf8bafcfc558e2310f03f274d6854b30abed760ab9e813ec962cc4ee174ab897f0bb481921fd38d9ab)
(br 190
(pk 5 17 0x2180dd6574129738f56aa2cc364b53d344692cf19e865b158f45992c469aebb5)
(br 189
(pk 7 29 0x2b5f61f3507dd38373a18ac830e813b4ef8faaf15460f115aae05ced3d1df9a455b072862b9e23d5e48698782b84d354fe4693543cd923bf3aba4ed45e56e78ad6e47c920c089dcea907a27431f534efa4addcea0468f6c7050a3e3e8c5d63dba54e0494c961b6af57163a5e2707daa3ea9cf49524cf1395d26ac6b056e259b287a2afced73aa7813ac6818dc53c2bb)
(br 180
(pk 9 31 0x679a866b68784d0ed4df4d7103748849e8a8f667ab9e5d23d8bc9622f389595c2bd8d782e018d84ef52572db8afd751ea6b1d6c51662b92d347ee2ef94f25a28fca6ac2a75c0df60b97145c739d70655541a2435c337d96cb173a1c7a2cd35d3056e19d29eae8bdbe8079e1b3199aee239d2a5c453d5e28daeb8a4db15388e9beb412effb5b914a50528bb97efc1f2a67a28e5d2993a55cb97155b19f62a353f5b85087898e4962b6a13a4b3ed590b2079667b7dce539f92816ee3574c5e5dc6c573ecb3354f48f2a72a294e5cb896c953459b9dea4e92c29854d6a98150514363dadcd40b9e59f179186a1a81e788c7ca436830201803ad27446994d95cd911dd75dc9452037ec954775dbeaee2a3e29e3c7ac60360c7eb78aa60a568adfc90a63f8e07da8d15e631b5b18a1a1452f06554575a77cad3d27)
(pk 8 37 0x2577c450fa6f87c962ac9b5d22c6492605eaa45f59323bc727d8f5bda5e631280f565c5df824095ab3cdd8af5e41259f1df6a07d0f539e351a1abd47d5e03d8336bc8fad8bae87250da1e064fabdc2eba1e62578a5cea986bae1f39d9b4e1c3347cdcab272689d5658b3efc7af3a311b869b16a9aee14937caa82e53b624a926fab2ebaec363e4ccd5545cabb565d70d72dba524df1efd79b4fb0d9779e1ba6df86eb170d69caab23)))))))
(br 178
(br 165
(br 126
(pk 8 19 0xe15b296180462cbebaec865300296bbc194703f18167242e945ba5dd57384122b90d8601cf5f8d6633f6f7c1bc3319f976940fdeb272c07996916c4565b8a777ea98d5cbdb8f09a90cd5398235216cdc46b5fb0fac9245d271b856e1f05439abf87e618d98c6bf73846b1faedebd70d67a410dbaf591964d7026eb50512c7a8160d0c3525e590c2c5305571fc6295c4811e9fe1e061db062b15e28d642714327)
(pk 9 21 0x318aa0bad9ec190605860117735a80193a58e4b72ded2f2da836aab8947c9bc4a57a87814a41da7abf3143c693b9ac3664431570fa04d47273bdfe30a9496dc5d635a1e393fa502ab1925f9e96cdf43e08ae4ffa1ac4ed5163768780f5e94a134d369a959e7625cee07da634129151c589c894cbcf031be49576c4934f45293643e9bc67f12c56cf6a14ea938ba8944d5d0239438af3b8ae4e2ba9fbacf04cecfe1f3d29ecf24cd15c0c7ad8806df07c1201e03d310a1c0347c19a69dd0e22f1f530f393e22ba1ee2bab1949fd3bc1e126935aaae034943054f4431557712d8af3b86c3deb086061b4d9fc03b710e0afdfb8c4a82a46382034087c2b864df092886fed31da5b5771128fdd71895db5817917e0db12187c14095ba9922bb8492079e318d99e86d49dce304067f5b8ed6b0f53))
(br 177
(br 139
(pk 7 28 0x16260c92621b51d9760d767f75ac5abca491a2c5a867e4f25377c9a261dff2b675f114c26e5177265e7555b3cbf9e7af0f3941bf284e5036ef81e65e6b935ba85f4c1ae5726cb20ad87acb8b5b4c85be1efb95761dbf99708784efe58587694630f9df6e92cd24ba5fc35d66ad56f65b717943c6a850c1eff943da633a82eb9ac1b5d94c07b89d729d93a7)
(br 123
(pk 7 28 0x1b66a2fc63d1c287ac86b008fcb66f826a486199c2a62f88dbb171f90c1f91ef96d4703cf53dfd035f9219e801c725c9b8c5c3d6a0071f585b54eaf5157c90dfc4921e30fd480485ed261d5d257d13158aa3eb7564c9721e319741959b3aadcb6feeb8f35149ad76cb894a4a8d510c4d2ff2e27f49878bb6ed650f1a369bfa61ea6f28ee5c9d6535c86c372869c9b7da6841ba7)
(pk 9 35 0x3c9fa1b11b95c9a059ee2d37a99b747a048086a9e3931bec012b6594c15f7c87a2f25c5d72c4bd8ddf6e2b1d8f416f51df87f921f9e10b3d485af0fcb16ca40372a63f196deb96a7fe82b5ce447f98714975fd2c47a29c6cb53dcaac8506c02e59103f53e59648db90f3d158c4122c5c5faa7dec917e8f604f569bae52816eaec0943c6865aec07a96e9df3c80f75d76dd8acb232ffaf514f2a9c530f2ec0487a131e390cf87c797b45e92143f8129f2232c8468265fc22a056592f87b523c97368c45f65a1dd73ed4f299a8afac00bc6cda5d9fb4992e3175d965a6658243efd922990f124899df14f9069c9af098fd4c791394f455d734fe119a85d87d4a9d8ed3920d3d06bf8b187867c784ebb0dea2ad3210f90e44524334f60f5fa02f50553d961f299aa69fe8e3f4da876e9f67f118ac3404d60d61a70dd82dea1f54d4a45ca7f75a5)))
(br 156
(pk 8 31 0x1e86b1665dfb51d026d25d4e311c8beaca9e70a1e4ba77118c4722fadd96a7859f605950fc9714e174fc6631b0168f53f1808d63d4334be34394f0a39715d433810d16dc47a3104b062f816547e9147e3816fe0ce80f58970acecddf5ef0938fedf4f629e017085a8ee2f2df5a6271ed837268f1fdf8961f0d69a3cb665ca7ec41f87bae6d749be3f277cf53b06d535047f31b070495c59e00f1ec13fa05c4df1be546619f7241f56fb246deb31852779a390fb1c4e635714e98efb553)
(br 159
(pk 8 28 0x294bd0e2043eaee12943e347847869dc238231cf2ae7bd663a9f9e3cf5b8788161f6a14f5763bad9f8dc9ef647b87546a353d1a65bf8a4d66384bc7713d61a08d6530f1a846fe5f1e70c46f53f204666a8f1ffc8acf982360273601ee283ccd32e4fc91754a44b1a25bed1e11b5393c18fd7a4ebb7086a084ca4d4fe35a1d3bb7da6f51f5c9a1717c7e3261b1189ddbf8642f35c6dcf925e0c4e2ab7a6da7)
(pk 9 33 0xfc19be14d35629aa6c7057aa1dcacf5e8a78c361a51c70a951d4c589f741def8a7aa0ad72ba0b69052f35c914e1e37e6b9c22394cc987a335559700f77cddc307ca6d40e68392fe2300f6e8c98286b1ca4ae768fa6a5559e77c536e9e897d4d60d7bb1138b14207e1e60d4f7b029d88120bba3353115286c46313fa1fc2a38e57e8f21368a6ec2c9a9055f8e4fed9d60d9ea6358d1641f51c26d03d9d4f7ce1272ef1c27350311e4b8ed54507bd54f67a93627a3df574df231a291419dd34aa6a3ab8d6c718bd43635478ce771bda99f8689cfe2512c7fd70337b3f8c4a50fc330cf6a78cb9a64e2bf90b092940696423e9be499a4ddd1fcfcc3811973266a25c5c3f6191c0377dc4360917de84b04160a4dd353c7e466986d82cf75bae571b7d43d4a0de18064e60ca986a48f1f53249f917b55e8a6462588c2c9287944eea4c1e19a98654618d6871efa771cb95b494960dfa98c34fe0bcf2d57b050f09d08969dc8c834f1ef93430d6294bc350f3690be0c8649c3761b2aabda7)))))
(br 182
(br 94
(br 156
(pk 9 31 0x5bb85ee1b48a09b41c3044cbbc4eafd92e4bc62b85a0549c3b10fb6b73a1e6605e2f9bd02a381299412b8087a941363addb36a875711c9bd023d15252b92e3c37c7c7605d5e9b43d0502461d9b9fc7b918aa1ed89280216d3710dd1e828152341b9fc547c011bba875553c17efc26d3dc045476ba2d364da592c39c21f118a95c97ae0d201c77e05992e7df0136ad5609bec700f3b31fae23f73598d020a2f9c2fe6d738d62aae94b4c94f606f08678d471f92e991ad363da1d7f7a5b86c3455c4b7523f14824c6bb9bebd66e44ea87b8919b40bdac33d331b2f1cdec1aea8f419dc03d7ea639d825ff392e25e7743dc253c234799bdde718fec73d319770f53d4770b9cc6e2d31e8e57753d05ce0b9fd8e0b3d97a55ae340b3b771af2a4799ad54bd231e99d05925da6f70abca9e391b04d8e1e6301c1816098098c68f6813cbf81bb72d311956f85455ae34f6e706e3804ec82a60f9c3fb1f92e2a6b5c664a47daaa44692f87a0416535214ff38c161f25708263387b649dd0f371b3bbbc8b5b4c6e0b2a47e33252986abe18b90fa1c764b37c8785c4aa6ebafc2ce9ac469ddb15ecd)
(br 151
(pk 8 40 0x635786c061678e3d8585236658ccea3ce82b8ef1cc3c1b7eba90f872dcec7b4481bcb5281af06dbbccb0122f93d7ae09a1dbe791f859e5967425c81eab5e507acde5c9804df9ae726e7459d7927505919aee3dba5c4dde52f28a8737c2d6335dd14df1a161cae402f1d1e814398e0d7baef26fa1209a1e6e0daede4143dffdc075f7f27a2770bd887e7fd314a58fe43ca5848debc87f26f05198fd4c69a5bc9bd5c3f00485cff19fc6e879bd5e3e0f85de1b19df7cb3779093f8f49446bf2bb633401ad)
(br 173
(pk 6 19 0xf49700a5eaf1babe580d86810d90c7e5233c6118f4a803ee358014d87c46c37df027c95f1c236f4c9030e1a3da77)
(br 161
(pk 8 29 0x1b5b5a7718d02dd52baa5e1895570d643c35b8379dc6cc7d99fc060f4f38c5502af5b9fcf38620fc31b0baf9c67e869792c46dd82156f08753ae0d56bf943928c98126f9fd1aaa1e2cdc98ff5e5794422899be3e3d9ab74bcde1b6e80f11d3c4125c36b73f8c71a9e87a5e6f25b746e1f63df87f2586d2f6eb9e088f4cc34101edf5ea6d791e9be9a6f6e812d375c3623188fc01e38707c72fe2a3729f729e0fa080702f74315cfc4656a510e1c2740f1c375d)
(pk 8 35 0x56ffde0b0c8237e3cebcd20cf80be1b5421a9f04a9178d2091b75fc23010046d434b2ba3e2ef345992dbad356adc367712f1c1dcd5715c06de5218c837778fda61d4de6d1ad0c31172391774dbaa3cd6349b46d87c64d3ff74c9066cfdb2ccc9a61c119a5c4607e2705b5a65366f3f86f9aeead30258623ad2dc2843c7022beb528075d1fca8982e7f0197b11b66b71c9ceb687545c6919d479bd026b3df6b57482ed7876e856b414c66641c39f2fc86c3010fd5d099d94feb8c661c1a7a7c76dd009b22eef7829a0134bae75e6d020aa437c6f9ead166ef4373a230510c04a52c4b7b8f459aba7f00afc547c4d1f619dc96e09d6a183e7e21cd206baebe32b4e41f569512e09118a58e7caf4d568181352155cc300a1c094d054f86dc47235e3f9)))))
(br 184
(pk 8 35 0x6dc263c3bd53bbae3597e63f08e743edcc5c4e1bb98e0b34867751af58a8871c8a8dc11a9c30f1a35520d5fe190e632c9a975a8e6a311677c8a86b7c03358363ff08ddd70d73ac765808c770d7b7fb81bcb32eee4e0d99635817479da7775d5527706eff6218aef5a618976fb685de6c1d7bbc526293b188afea162f9abae35b9cda9602ccdee16b5743d7a1b4ee5dfd46b41209ca8ebf7ec548dc2d44ea3eaee0a57726384b31ecafd55bea7775c1bf5738cbe84b80baa8246aa6709674af792bb79724eedf3a8887eaa1b6fa574eeebbd4a6375206fdcd6ad2aa61b6859939ce9192b62bda785216ba9fce24e39151adb111a9e5701803862fb9c94366d4eeeb94c7bd338401f71f0680c6b9f)
(br 194
(pk 9 42 0x5dc091f9179fd0fc63f6cc7d25fd21451ba24dedf4cd4753cbf07b0ff1fe94a046b638a97e4f7700fa786cc98bb98fc3fa8113b7d51d6aa3b65c33ac6ae364aa9fcdea3a9fa6167b721ae1766e43e0302b1798dfe771ac95f7c970d7589ced1ed4731d3bdf9faae0369b3aec4359fcacfdae8593a6f9c2528116bbacfebf9a5f815e300f4990b5af07eae94d7b6e514d937dc53b90bd3c7d6aa861660b8fea7b68574ee1646821fcfc6341392eed93b4a5a8063621a69387e45270b2680eba2fda9b876b1b5e70fd0eda0488e7c31e5fe8c446e5f50b8a7d54f0ceec547277bf0b3db90f9fafe05c9d225be6d21808af4353c1edb5fc3d886c1e35efa176a35db907e4e3063d8689d40bd7be86a3a1e6f6acdcad443fecb88ac3b8110f6e50baaa9dcd8c11b74c272cc06a29709eec9dd046c93df8560906c052f708ed0590d8fc9747e37598f1c8f1ccee2f83bc8255cee28101763b853bd05cf12bf01744bf80bb781b5f063428c3c8bd0f21e7fc62a575a2eec05dc232fb9b9168bb7199da536aa18b198cfe17fd3f41a0119305c8c1dc4b06bb6f9c29dc306c3e9bd7)
(br 173
(pk 0 0 0x0)
(br 64
(pk 9 31 0xd7e5c9ba43a2c34f71b5c7d46aaa7bd50e3aafbf0bef9be97f5e85dc2eb8fa7e5fb6b4c7e8b1ad88dcc6023afc5b15235fe9eea6739b1c34e81bc28a3d6f809298a67eaa87efd572fc3d6f9fbe47c63e741a02359b49d57cee228cc37c7c23d153f7acfd6a0d3d836b819c2847ef09f4c7f245708f454d5d2d573a376f8026b0680906d78dae4b862020337da78f383e4c319ae29326579ac0185c57bcd93421fac9cee451eb85be57a05c99be9d07f8dfa332747a6f530dff24294fd7b8f62b2774f0c1a16b71638d616b7ef0fbb4de49435a9e0257a98fb7e29eb937dc9a2f1ed15c2b26420dd793a6f15aaa1e9be8a4a4eabdc47b5f8ad0f1f05c1f0522627e12b99d386fce1eb97ffa85c1be29ddb11ae6805cdffa963882e3d8571f3d1ac35dfa7707d4db3a74a53cb9d8a4e8470f15b620784e85336e1a1d152f00e341e9a3943c3d57251add72fc0cfcb274f37c3f1f2fd2c01e15aa88eb46a0304c555c4de81451ea8e312e4ae1bb10d836fd8e0302cee7e878d64a3501dbad567c8794bdc3e7b8086dfb5d)
(br 54
(br 224
(br 234
(pk 7 25 0x357e1af0c0201e970d60930f1c0d166314ae0a57fa9e55e394cb1d76f52b82d3caf2731b0d4cbbd32aafd9fbb13f52a7c57ae802c6313f9aabdee3e004626b774b2ef5a1e9fc3571af28a1887f75689d5b15dc02436ab8a2ba793)
(pk 9 33 0x3dd8ead5d8d61ae39db264e978745bf58c342c9a557476eb8ae86d7f7afe743a2c150bb4cb5c39c51978edd25af35cf2fd03c0295c091313f91d96f3d6f65cb9c09c4aba675f26faf74b898d5ac24ef8e1879d1a7bab78413beeaebcc3cc636019793bc7459ce4bc6c023b7647a6ef20f4353a2e6b98c6ccbd3bff70621a58cb3b7646b4da1ca657f4bad0f638286bf5c53bc4e9ec29f833798ce53e04a170d1af0cf40792c1be111a5ebb55457637143d5d1a9447b7bb1c46e131c04a47c37aaaf297ab49753dc5d63dc3308db3e04a772b869bdb7b9cf37f8310f4cadae9e7dcf3c2368e8b1192f70dd92c4b7096b85df0dee9fe766b9ee0787e28e760855609c9ef4f19bf5d7438ec433d89c42e86b269ae35805e577867bf0a772fd2c431f7f27c4b827e514369d7ed4f0feedc2232c9d78af5d7eb4c62219cf5e04c2b1d86af147c836b93b8a286c1baeb4c1b010d0ff85fb831fd2f62748764b7174a1b847a9795f54ec9efceba4ad55455496c697aad770a988cf72e7c8873e036532f1ac94663be75c5d2f2d5af15afb3b1069fc76e93a4cbe92f326d88d6ec92ff793))
(pk 9 26 0x1ee6a219e52f8795c28e56e0e532bb2b3c7d22df19db887a3db783d1450cb974a5e4e4ee63f735948da04b62e90d808511c807f41f81e38862593b62e74a50536e971318c6d4c46bf70d3ea1b50cc7ee0241391adb8d10c1a27af0d8f58efdd52b50f1ad3b95c2a4e14eb4e4a4021b7eb1e778f7e74960113a772b9bd8d1ca6b9e44edb5d3a7903d76e72ab146687f74cba5369dc76e26f31e3834e4965553433aa4c652a6630a0d94b5159d73a87a65a69aef2fd997726bb0092d64caaa749a4e1fec4afc218da90782ab8f68ac74ee866f4bc02e10046949c37629f1004120de7004a7f47c9b3cd798f858e43c7b5d4d4ae6f74b1cc7d8fe835b4c6e943cdee2a61d86749d73b2f43d498d8e027b9aca794c1b7e33a2aba62cd2f7e948a7a5daa024e13bc9bd6ee4dc21a40535c9d21c5c30a6af43716cdd75d8c586049b4d90d95d0419cd578afe4dab743a5f8c53790310ed473ee2be3836219f939ee1be743f0b99ad4dee774b88372f456cc6883e4d61ac9a69365484e835d9f))
(br 180
(pk 7 23 0x4b2bc963f44aaa3e92e9e43ce7180c89c715500ca4ae822ad8a2ea65f12ccca20a1ae1a0eda95d04c744c3f54878e44f021731e1a81184ee0f0ef9c9dc7b25d7f1453c4df21ec69ae0a38c665271822a578a33a31999aa6bbb29b2b86b97f3bcec6ac75e1da3dc624830795a964ef5cf93a406270d16e772665d3552b32aa30dd160a1a8a2cecd)
(pk 9 29 0x3a5775efbf62d63f13a9720d2cea9e3b74a3e08f60d3b19bae3086c170dd1fc42cfc859b5056380fdc521bfbb7c637901fb95529a7735887d79d3fbb138bdd2f9f363a62bd742beee39188597edd73f37c76271ed2f166e136a9f5a43d5e9d25806309b8e7293b4d55b15753af25ccd13afd7913a52d519a25e53bebdc47b0fe3d7eae8f9eee143a1e9f0f9b44d6147a2e5b9210d77e8b4d553bcdf13a74619ae0ef0d389b8f761e93de5ed51664b8a21fc98cedc5ced51b9fa34d4f78793bdfab44e4b16602172f70fb935fa6ba1e0b803b165969abaad4fbd4962ced5463a08ec54d407eed898d5500fc8c6a67d349f270c6067e9dcd64b6985f19aea8b83bd02871ac15126a574ef506c7fd0a3d925ee23401fbf390fae907a7786b8496a7a684e514fd6986ad71026a7dd5d377bb270aaa574492dfa6e09cec5f417eb1dc21ae75683bc6e022eea63d869bf46aa1f824728baba5fb69be0ef1866868dc96e10a3ef179d))))))))
(br 159
(pk 0 0 0x0)
(br 156
(pk 8 37 0x575c22585578aa6f759f6c73be554fe1b54b1d2277c9d3ffb9a976360fed855ea52f70d9b4dcaa3d701bd765f0625ad8d632f0ea79c43e573f12a983e46d8af406c91ec4e265cbae530f79d4f711acb6879f17ad4961fbf0a5c35e3f36bd5470f7dd595dc961fbdd4c6d57827b8dca6a7b62bd411aca53fc98d90f94cef343be6e1f51c556c4ae494b53d053b88ca6d5448fadf43c16c3)
(br 186
(br 165
(pk 9 33 0x992e5ec81f50dbefa18aaecf23f8cbda2add021b37bd4ffca049e69e79353fa5922f58d9dd0c7620501bac2b0529e784055770a0a906304d641420cea575bef949b58fae2b938f21e9087b250d9e4b2e74dedde53f9b22bfa80d76e175eb44a4252032595eaedea21b7bae92e11a729490c6deb8346c532abd484ff3b83e827b09c75fc988dd275bb508635959dcc6da3aed4d279ac8d7ad021380db1569ec1a943179369a8f7046ae7711ac55d66d12c153204947c1e950d6f6e28a768d2359f65b73bad0477dfc3b1da145f2d9fcfb25188d6e3e46b9e8120a9a487f9401a046b6f14f6a7b7589d06f6fc1eabaf5b10189cbdeb9497b2aa77d8321413f0272771a54b6ac87d15c6fc6b37583ad368fc941f814945dc235572929bd4dc5fb50af76374a355f819b43d3f1295d2468bb571b608940d171fc08d93d8bd571f0d96b3bcf80604d7e26e5b497764d43a8fc83c201dbe36ef97124e58c7254c359e60b9dcb14f2946a76630a01e781a7cc17a95ea6ebb3c760aa4de3d8dbd610c0c53c28234132c4d435c390c6bca1a3dbacde165ea3b2994bae0a54031f384954737f7)
(br 177
(br 139
(pk 7 22 0x3643e4da6e77921cccbb8ae2215d8d035bfac6afe2744c873d04cdacb9287c1b3b2efae1e8cb8138f249d6e9df37c3ec198cf78476d30ec26d44e908d4f4142665d17bd514fb496f183d35ef8bed26f51d81235cbcf307d63af4d4c6f9fd14565b57c13878f291e1d8c67ee2cfbff2ebb9cde6b)
(pk 9 33 0x17666198b3babaef5c7033a7b1fe38f92493924e590ce04cf636994d3557adb8ebf3b187799649332899e149d4385dc92e451cb40a2e53659051b4bb408fe48299985a6a4f512b2362f08476af0ea5369a94a31f2c5df2c90d84c5ad0e4b7e12508d084cc691fe32750e4a8f9114b1f935e13f8a863adf1b3cd785a65379219fc5495767aeb1ad4710e2a6fa8ed3759f677dcb767f095fcf4d30f4ffd4eb634faddb6bdf8e1c6d423efd5fca4ba7c6bc19c231a8e2cb2e3eb499aafdeaa612afc84817b9e4a2e6fb95773f95ea66bc99ca25c3d0e5fcd67e872187ddd528bf2a3f9225e4dc42f8fc9486f532f1440df9a47a89b8a1f84bb521f446a63ff58fee16be43864a7dca8bcc31466f51eaa39582cc956b3872dd28abf24a9e3710f5775fbd4e5f2326fee73cf59e5a8e5726df1a73e9b6c10363f309d44699735715647ad336415472984de51486e5251adceeb156f125836fabd7ea3b4c72f5153f94dd6359b91e6f3f92abc55d6917a8d4dd473c92795227f378f54719d3ec56ece7c71f))
(br 118
(pk 5 19 0xfca47d3b88c5ae42d886ca687376b5c992d7e35badd71ecd9)
(br 169
(pk 7 25 0x661eb6bd576bbaffc8bb3faf1a436089cde758187f8e1f15924899f8a8954c65fd472e7570da333f63a451e6f1387c06491a87c18364a8637a095ef4c67f14cf6770f486218fbb14394b9ca6d46f3d843821f39d5c7aad3543a7729b6403208bf825fbb95c62f536ab44bce83417a772bac24eed7930e4542fd3c7aaeab4a576c1f5cc7292d7)
(br 197
(pk 3 5 0x1c29dc9485a64b)
(br 183
(pk 6 27 0x49df55c9729b3cdee17a95d0324ceebb8c99caa5d21e94a50d3cbf8277ac1afcbbd88dd57232f6728d8fa4227)
(pk 9 29 0x1027a6f678a4d5ea3b8a984d0b84ef29bd9eda5b3be4a551374c70fafb3d4b3becf32e2b955b9a7025bb061eb79dfae94852ae2a0a7f5b867718d6a3b1e4a18de67983574cdcf5aa786bc6c740a4df8bf15dbd0dba294bd88030525533f8065325bbc98139eee85912efcefb3c06b717ca468547a298a8877efee7728aa76b06618256cee0cfad6fe526793564b61499c95ada764b69637d721d9665689addcecea274dae577dab845fa5b9d02f67b674bf31ece9972967886dd6d172ae315312da88665f6d71b5b3a7be352b8e4159b50cb927758af9e7f1adc4dd8204f2904b30efb687b47083cb5dc94dde0ce98da7caae52861eeeb3ca396642f1e5defd8e3e104a50dd62a7f1b6ce91de5dc178b3188579d2b856d5bbc985753cf459a3cfecf1994bacaed1c09638b2e1f21c9e79cb25b1431ec7d6ce8b31c9da2193b75ceb841afc89d2a11bc31319b524de2a5215310967aae9dc343b7f432590fd69833daeee4dce2f9df21f51a92ca78af47698f61af51f28fba359dca3a5210b2e15f918d925c2b771beba521a9ddc24b7a0f324f4c277cdfe55b9bc7d256c485cea1d7a1b41bb)))))))
(br 190
(br 165
(br 151
(pk 8 25 0x92598580f3198aeeeb82cbdf0c0ddde4b3bbdb40bcb2ad062164bb2c817ab8aebd1db8aeeeb9df2702c4e034a09c03f70b2870b2f7bbd964da7e3dc3687a1d8b139eed40ca4957775dc5b214fbdd42dc07e5858ae6936b95d765971025776e98cfc0bfa86a52773643dee4a3f45e4457024cb35a56a936b8baebbbd40b8fd233b9ee5775d5e034eedf4964a3fa791443d17dcacdb1c63f4d9aba5021a3dc6a4a776c6bc96bd8233c94572701a1c279b43c04c08c40ad41b1700e7721fe42d754153d22ebbd47fa600f1be03d5c6cbbe0d15ddbca1de784f361605f175d774ee8347)
(pk 9 27 0x683fd32b81bad8c43ad296e8ab0c574b8fbf5ee91e9512d7b44dfb195deaa78e525bbe166195ef4af6d15d5a44b5659451eb19f816bfdd14c39bdb545537835cf45ef8a24ec0a1db5032707a94313f291281c088719d72aee6daf2595e7eb775da6912953dba56a5e2e2feeda6ad02f3a92cd363433b45125cb9062570dbb3b95e2a2b53d147a6d5d5d63684e9dc8b81ab583af277523b70da8afbf5680cfc6193ee8079e3501c092bd5241251c9718812ad6e9b41b02cf10e4525ea4a1d818d8af1b043b291b8f4726fa0aec97618afb9b547477ac98e4079b2d35d92dd753d0e5685a1e1b03616915dee8ed0486ee19b21bc7045761a50178659bd4638276a48aa1e13c882c624b7e49358578d724c32fa1efbee281456930d654d6091528541218f5b660addf730f3c0b75c07a8ebb5fbef9daf525219bc9625e161e6e9e8fc878247693b8a0987141b6182dea0a3f257df02648af0b6eab81f9))
(br 177
(br 151
(br 86
(pk 6 15 0x63c3c5f93a8ec6cddc950f4bd0f9edd0371c268745e72da5e3da2afc7d4386c3dbaef84757e999fe41be4caf37)
(pk 9 29 0x5b9978d4fafac1b8ef6b317776859d0677f3d1221e5b91a87e78b5dd28a53c299f12679f5ea287cb72fab132d7b364c715e0b53deb8eeefcb2fcfcaf9b5dcbe8afcf05c1b6c85fb95c6bf1d1494deccfaf166e30f8f074e7ac71d547599990ee56f68ae2df377b4c87b19e849cf3be2dcb7c728ea0b5f8cf8e3a247ad525e7389b98da843c6d760aaa2d574966892dd150f5887e5adce75da9ca7a21eb1cf2bce3cadf2dd0f2752ef4c33ceebc72e25c96d15aad31eba4af6a8743c2c2887d89451e9be9d25030752533c37d5e0bcace89d63cbb33cb45c8f6a0575d14d945e9e67d6433d337bdd5207be2cd6ee9c634b54cb1ae26fb9cd5a75edd56516082c64ab22889d495cb1e3915a1e0ae2bba2b5493ced31ecbd91e13166326288add2e289409b2c687b9c658c6f7d4faf52449bee940b51a8354a8344a2e8705408a6a4ccbcea8a3915f967b1be7e0de2dd699093b9786ef47a963b550f1d8e46ef89711ea03337262cf3c5446fdb91459c114af64943a1e8972b498d2baa44157eeb904fc765edc487e7a12678ad7e823b6a0dc81656b550575c76bf5d51e2ccbd9a9ef9))
(pk 8 35 0x248fdbe8b30eb8deacb74b3cdf61b8b94af05cd5764ebd4afbf564c69721cd5da5791c13e50fccdc7cb7608d428d42cf2820973928c63cc1032fa45965eced2099b3d2f0571209ea4c3ccf1a43f7b1b8f26d1ec1716f6cf250deb0edaf3d81be7f05b586af024159ee2eb97b35836c1c32575dba6a370d45c159ea40517735bd55d059af91e872e75dc7b9e1ae20652dd2bcf64a760dad26c325dbb04091d92b8f91ac7b8117f5e52c3d3035dfabe081bc7860b409152bd5d7758f637053a46950fc03af11c9524550235b7837c54175da49c6be08f4eeff263a7b74c33337907ac6e0a359e48ecf75c8c8a1d9986c3575c7))
(br 151
(pk 7 22 0xcfcc3b1bd4810351c332a26dc93a64031a1dfe5588a4a21df87b757a3b1bb3dbc1399b2c99d26e5e13a50b5df9eb3b858529dd7a5acef8a7c8df273f71709ce40ba8ebdf53c976a4ee468f41)
(br 153
(pk 5 27 0x2bafc7eaf02436b75d89dc7c92ed3491eb3dd6062b9197edec7291edd75dd22432541)
(pk 9 26 0x9c6aa3b6b894a3d8325d35c8782e2bac495b15dd0454bbe9b1c2b9f7c3406d42d24daf51adce92b0682275debc636ae23e92a8e77ef4036f8d596455c54f230da2aa39be7aaba0f915c8d25b3ac18173d0fa365795ea4061724e5682c725cdad337c3712e4ec72744b9e49c675470195d8f8cc6541b3d09d282e0ac9ef40df9e50f436f25d9398ef4c6df06c13be4615904cbc62b1b09c8c1b993cc908cb5812cf08d055c1b11a5c3d17c361aa7b6b1c8e410dc9cb916b0196cafe5bf09c545f25d8ebf793586f3be181adfe1b193b1dd6dae4c16ebb4dbe8b35eba4deae3d2ee3dfdd0c6d70cde816fa7b08e9613a50d4f665d02c379031a95f3c1ac73b92e15fe718f49435d143608796a4bb06c71ae10fc1aeee775e18d6c775c769ddc4273d92f9d457b5cf02c4e6a06dd25928d9057a716f30f75e5ca3d75cc36d5dcbbf26cf2525d4f4ee4b230f7c963681673a8763786149a586b9bc9715e0c7ad880657cf1ec947d375e47abf2c794c35dc4bcee824a3d918963eb0c2eb482c70230171bc631c31ad8e0337c61e36d15fae4b906fc65c2c33cff256aee2386a77415ba3cd975c514b06b78b35ec943)))))
(pk 0 0 0x0)))))))))
(br 145
(br 139
(br 165
(br 118
(pk 2 1 0xf30d)
(br 110
(pk 4 9 0x15e53ab69a445382a3aeebd20f9)
(pk 9 40 0x20425c3d4308a9ebfc66125536f62c4ecad72f26ff96fba422996aeee2d5448df71872734078172c55b8c9422db9babda3b4970255db977ba172a0d122d365bb0285772ea3655e1bef84be190951d172f6d9adc5f73a7d9b2111ca1d7e0add53c957753f255e98120ed9e4330a832590a5e049f68909b062cc0bba7cb54fee35e14d0e2853928a8badfc9fc4b5ddd7bf3bebb777956363b7ed22f7579e65e0b2bcfc1b42e902719e577dd0130e0f94c16c240951d75565171511fb76046260e6da679d531fff2e0692aebc7e03c9b953c599d71bc69dc3f8edc9e31fe49da6357d585f258a4cb642875597b566e971062861f258a45dd2adcba9e143f81ba8c66335f7c09f29b7fde80aaf069f2cb22d37d420b414da771ea9f561dee886af6c937770f437fe4d8b8fcc811fead05a629dbbfcc2cf45716a8e9bc257f62d865de424bdb7484393b4767a890c54c7f815657769a6daa6f204c7563b699bdba348445a74a1e5ce5ffcf27f357972516c57132dcb8e939fe82d516b4c76af0eb747ad89050d7a43ce6aaeee2116ebfc85963490d170fa4af4dee7168be0acf4d3d9360f756f39a82af1eaeee2bd6e90c39d33cdbdaa348d)))
(br 101
(pk 6 24 0xc612eed4f962b6ebfd142d678a22b5d8ee328b449fd848ac16b77df1d7971b98beb5dc869a75a994e530d5ec7a0f5acd4f88167d0ff31ec5f)
(br 161
(pk 9 32 0x2ea58e32ea8f32f0fac8f33a5de61efad26ad564c7774ee631f2ebf7c274c24b0e917fed0ea7abd2f43c3f4e7f72e1d52476fbe8bade649dd7553fef86e53511b1efb970ff4fceb898eee1a6fcbbd170ea872acb5856b9092f61eb97b7085f8eb4674dedf66fcc75531977959d2f6e99b0d9bdb34cb7da767b973ed831cadfc92e0fdf9a773d4373a3b088b5ce6fb8a2b664ba8e5ecde996fa04fe67aaf2509d0e3136452796ab60cb613e31ca3dd7eb15b8dd6fe370dcd07abf75bf8dd9e878745fd305ed97155f5650f7fba5565dcfeff3b4372dadaaaf8ad567bd61d51726c9793af976cce95d4bbf197749b716f8c95b35dc7436f597cbbe9317efe0ea3d15d2e74c2cb1e9beff565ea9a05e2d65ffb5ba4bbaea794e43ad2efc62696b28b4790975d75111ff4db317e6caf308f45f0e8871e6f4526da64a6f8798dfde6778231ab25ddbc2b5c6744ea1f6fa8f56f987a92d35642d17dbdb351e694f9dd3617fc85)
(pk 9 42 0x34beb7d698e7c8277f15b186dd47be33a25fb45981786d96492857e5dc4c226f82631fe2f4cc534cfa637d83475c5cecf43438fe1483bac305bfdd605438f62cd144eaf0e9fdd66c8fa3f682e3243b7b47b6aa2a64567b429687483d965de6f057f0b43a4ed322f5edce3701713f59e4920bce9bd0f4d0b7ad3bbdae7768de7f1b4e7d9e73c3d4129f18689c7be58a692cee884c74e6c97b6991fd608c11386fffcc459ac63ed25fc7e491a1b26b6b7796b4f3ab7badc5f57d7a230b4f7f2b7764263fc4b54846d1d1d98e284e7b17727a739d110bfba3f84daf7796e92bd1713c605a9c2975fbebb95ac57ba3fa9fb25fea88f92314cb75aa2d82633b04f8e294ebdf98bbcb743dfbae3b1cbd44bd8be1be73cdba8a2d3730dbc55c1d30fc8c8f1be089cffd649175d66ec82fce79e62f8fe7e421173b3c42938c68fef29b7b47b17cded30588c7cc62737deee717cda37e7fff2e378f6c31186d4f57d7aab797b8be1f90e7b23fad56910eb66b717dee2357d7aa3c19f))))
(br 143
(br 190
(pk 6 29 0x3bbd4ed92bdab77a88ec35fbdd22e56edebaecb0faddbac3024941522ad72a653654db87a1fc8e54e8f29f18748fff0d058dc46c7)
(br 133
(pk 8 34 0x4bf7d8dfe16f71f8be53c7a8e53025770efe91e358b14db5221b318083bf36bbff5b805a6a79dae6c9f436929a5ec2253fb4e75775e0ad3abf2c63a7298a8a75f08ab2f57b576fbe7dc792f99e77e7f9eded769348b6a9f1af42c8be7fe98c5d70be7ef565bdc949aea72aa78a63e1e92bfc2d5e6305cd0f4eaafe3f37c5a2fdd9fe9711f8efeac3f25025eaa7b9d7b4f3fbebb5787ce3752de69e63a71dec79c91727afe79adc6996c7179254cab0dcf1fe24b7878a72a8f6f5f94f15bb92536f428a792eeb8fc16310fafca79a484b7d15c66faee910255ed997b1c8becb37bdd7a1b8600aac5f53c7e4b82afd769acb715dda6bd7b86ee947177534d2f691f365af4350cf323c966f17cbdd387d475f82c86dd43d348c53f9cf977e4f243e5)
(br 123
(br 178
(pk 9 41 0x11709a44a8a8baab499833d506e22f8b5e7e58bdb6d6b77fa6d1e5b0d16db93f57bf0f0fc8e7e8e9b44a15f325cf3db17c3b4a9fa3c993d25f0e6d2db6e4922a9b5bbca9e1e493b987924a8e8936e978dd2be51eafd7d5314c8f768a7c8a7fdd2afa2f9e7f5c98f517010daa38fb5f19323f62e4cfd3d5da9e7eb7c0122eeca6bf9b06bb51e9c426fcaf91c37ff48be61d1eff83ec3d15766f8a6556214d2d0c1efeede31e56e3153d7e540d9529b16430eedb6b5a8a446da9a9ebf25b6b17d8b11dfea70ec53696dc48b368710e3c03960051e7edef88ef259f9bda1b4dfe3d5322f953fd414f1bf2bb6d687db539b4b6b747804930f0e9fbfecb7a88fee38c3d5f538f43af714db33e21e5bf36d8ab5e1e8a9276cd9dafa64b61a2c7fc9db9579df9a4912d4c8cdb4d5ba7d5e6d1188ec6722dd8e28f4ac012be5f1f7fa9aff02f8e8754bc7aeca9a2f83ceceda448ff72dfccec8a72514f6f4abc937aff2a0ea2b6fb5c4917f6e9e799dcd7c028f4d53cb13cf6c87d7e300788ccbaecfc53fd5e9b20153c8e6da833923dfe9af72c5e7d49117d5f1faddef3efe45e5)
(pk 8 31 0x9ae74a1ec3c935f60cdf1f4e76d9be4a36c508b4cc7ea3ea1e391fff92e3ce6a9ecb7a9bec18be3e92e3f1c9f6af7f1888c92232aaeaa8bb935dca4afa2fbb1f90f877a8e45f47c9269183d7f77c5363309be77cb6a7fded188efd798c26ed1f4fb16b6c23fa4d3f9da2d62c221d5965edb345d6e911c8be8f18abd0f11bf7c8991a44b145a76aed4757950bbd4dd7c62f9f62307e86cb21173a75e2bb5d8b2d8ad1fe4e27d43cd91ccf93e1fba72abb43c9bfeaff98fa3f11ee9fb7a2bfcd1ec196275ebe7ea1f36a3b89ff7abb92e2b18928fad36e90d3e7ef945bf13ef32a7fbfb7515a6878faafa9fdc47983452dd35136b7dc6cb37b88affc7f3eaf45a3fb9d29fea5e46279eebde9c86db013cf288e1d))
(br 86
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 109
(pk 9 35 0x21adcdf578dc73a87d7cd0daddadae2755efb2c90d7717d25fb60d4c16babe2cd3bd35ed5d9ffcffe9c3f4b8c41bdd1e74eff049fe0bcffa39fe077e7febb9fd7bea7aed8362d35d9218c49751dbb4e2f9f4f36e8c54f011e62a77c22a7a6d38fdfb57962a3bef86dea4b8c47d6e90efc9a5675479f2eedf41fa7962048586ed391e7a2d0086fceb402d1eafd3fede8d90fd37fd5f1f401bd2b3a3df37c627fab456bd1f2c55edd21a7e4405db80547158a86c62dd21a7d5a34eaaad4891e86bf53c7feca8ed660b18e188e5d5fe3d219ff6c1ded90f940dbeff987287b167f8f4afeef99e697cd37b4bc967e79a28befe3fe490609bce9d4c7fbf3ce454f2dc539bdb21ef35fa9e91af1e73276bd55eeb9b586434d5fcf851154fe3d4dbf66d25d8337c962f94a682f940cb9fc7a991c9f1a0594dfe1f11e26a7f32c4af2991e0dee7cccf63bdb5a2f3b97f07457933ffd4db42e14b7169ec3c934192497bce1ea453edd1edffdab)
(pk 8 32 0x14c762d74ea9fa0c68f6f24a3f90376d965eb8b1b61e6e86e0c5f02a553c97877d70545cb91de5b162a3245f145caaf154341a1a44cb915477079e7b59830aa180f45e2a86bfeb41a3b4b30820f6eea0d5b9a17255ceba8aa2f96c5ae90554ffc02c39915a86f7bb8cb0dd1d4f4da657511c0944b0ef435992fcda6991a5ba6137cfd4a3fff219fa02cb22f98b04bcbdd5a2d74a9ec3a73fc2ac3e54c2dad753686abdba2fbfd1397b68780336ad0edd956a7bdaf37b845badad36879b4f3ff53aee0492975bb7288e5b9f4b7993ed5a1b14923ed4d354f4b941956015d87c5f11d5a55cd5ebdc3b09ed9f6e549f2288aa97a243a2a21a5617b6d9266aead66bb748d22d3ec5bc98787ddb8e9853245d6c0be7f54f6eab486e511c97618ae4429cd37)))))))
(br 123
(br 106
(br 182
(pk 9 32 0xa869ce892560ffd7b62e8f378ad2f5f90925db587523dd967537afd7b2ef74a45b325013ce6c01eb12d6e2eb32f69df5795a780183cbe26405eeae947f980431a3bb5c674977b49bec977e3362424026abb2fffd69bcb2c7a6fbb5eadea1b7cc0241f8c1aa9cbddd3641e34bfab3ccf657cbef2f6a9e7e189830cc1e86798c5d68a990d118bf3e72e729a1e8daab1662b8b8657e1c918352c1cdbc7bacbf2af5256f69f3655e9aa7a83796990fae5f865fe459ae71666cb4cdf2bc5d4fd2c3d6cb9cdeeb74a18ee4de96bab9c57e66373985a6d9bac7a6fd3c219f8f5fe193922e1ff98e8bf3febd6815927f4021d48687e345f36cded478becb0d75ddae3f1cfb90791e32ca6d778bbdb55621ecd750d74b73a79f2f1732c906ec9261e76bc5175928ad9959241aaaf60bda7eea4251783cbe20f4c9517dceb9723e6d3edee91cbc1e79a5f588f15b660117d2ddf05f014d812f2a0dd23aa80d592ab4c7e617dbc018f6c845d368f43f1875213d549bd98e9fa4aa0c361d37dcecb5fadc7e4c9779255b317c474f53)
(br 178
(pk 8 22 0x4d81f5fbb32e5fc3d17cc6c90f1cb93fd9f3ffdcf3ed2ecda96d357d77e6a7b4deebd75ce9fd2502f2389fbf2f9be453d08f969a7b50ca3bda49f2d3010546afd4f0af5b18e45f658d8eaa6aeb4190cf3f24dbca532de6af32fcaf4baf5553cfc03b60fff402d3f526c5f159bebd57a6a1fca6316e2ef51d6e6d79cb4317daa6a8a751df879a4dd3d98bb66eb3cc9654d6676535d24aa766b5a1e8ae90bfe417d145655eb32cac2e25a2a1ed2fae900802d9bf24abe878fd4775b949b8bd283ae91dff2639274950aebd0f7287787eac90f4b0090c59d2353)
(pk 9 37 0x2dc8f5fbb283deaa386c57bbc347ffea0c971cbcd0cadbb53cd8e98b5c8fc19bc8bde8966247bcff4647efffb86d535fbcc8c5e9be234373aa39f64afd39fcc72a78c55a471f605cef87435aa6f9aa96b71bd4d1e8788ef511bcdef5e21cf93fca12a9a7dff5f0479cb9d3f11ca64a03cd97bd7c1bdcfe6e74a6db975517d962cdd77b7fd6e9629b7c534b823d7c9bf329918c41e67e05e2fb2d2d151798436ba6b8b37b4eb477bf7fcd9bf24896bf7a2d70fd7e77dee197b4565318a29b24bc19f67b4f71c8bbfdf69b28bde60ef3b7d18d7dce8fb49738fef4c22ce7cf7a79ee4f9fa6b962cb5dc47259bebda0c3fd327c9f1daf6c47eb567dd94537d595dd228ba6da7e43cdfa6c974fb49a2bffdad89e7a7b7cb8a6448e9df10ebe9f56b94fa0d22a48ac5f39d4d6ec68ba3c928b8d2ebee861efe95a1a4a3eaddd6f547af5ee4ba7db43697f2492a6e73d7956ebd439b12431c19b5d74373a4b456ceaf66447de9f8a646729854724ed9b47eaff3395b6fd77cfd73d7c7397286ded5f6987aefa2a3d7afdff9a258975301)))
(br 109
(br 126
(pk 9 34 0x27c2189edaac75d0cbdf218443f2a6d488a7d77dfab2aefc5f004e5aaf6deaa0c5af317cac016fa16559168bee5f6b10eee0062e3117d22a3d382f8b4554ebbbd44fdd6e29c4dbabb0ff979f27c433f69339920a8fc34e5c91caea9916c3a6c3f0af9c79ee4365bd536acc531d4bf17c72bd5791dd90beaf5dd7a42311cbdd368f00bd4478791e09dd4722a769f65b309fb2d54997786413016e945a7c7d6dabd335a1f87f5a39159565a53aacfa568ea4df98870e43ab43bc99439335a025d7743f2c596ed0b45f43bb5d4f1c8c55a553cc8e027e757cb957ee063751a6ad5a6d2af97db047f308e0269d797912ec62db11c22396eab53f0f397397bf00bd4475def6282b5d42b9f21b169b11cbfca0bf56036c2fa7541e00cd713ab2befbbcc727b67c35d7b24f6dd9575e992ae6c55c97b4c225f4ed28b0d72d9f6bb2e4df16c3959bb3fa2194e934f5a3676d36269de56f64b115435cc2b55168b301ebb7b95a0205cf31929d2e53afcda2cc0bbd5ee8431538275a563e89777c197d95bba53d7cc191ced22f3bbe4b74ed374b54ebf14db4efa9e3b507b0643144fa36efa3914e7eacf76d856866ded69fe52aca69ffd3d)
(br 146
(pk 8 25 0x5385eb58a43dff1373aec52abe5db62a6ffe97e846df515abe5fd1dba496db675568f144723eb75ea426f8a86a188e311ffb58afdc29a70d962afafc092747d6eaeeeb88e89189bef7013dd574f248aa654747ba41121ac9b937657756420d24f27b6494c91ca76c4555dd12af90b6dce5b7261d9ae1ea4ed6448364f2e30abe913ce56004afd4531ebb2edf336c86bcdf493fb6c5c994e967ed0a3c624bbae1b7aa6bbbdba4b25258b066fabd7edbad)
(br 156
(pk 8 29 0x47adc547a4941e5165b4da6435c4d4c348f1d1dfaf04c35e7c5ba9a1e77c72e4eb590b9e8922623a1e1d53d7795ad6201ef6abd64fa41bd9ab135b5e64d8f008e47ebbff14cfaf702e89117abe3d6b343eadbdbcfaabae6d1fabea0f448f5c9aef75309b3b1e3ceadeafda4a68adae0ef3aa78121ea2e2a2d311c83a7d183ab4b805ceff554d5da25b3ac1876bceced64943fde9c87bfdbe2beac934f7a4942e9a6f9b5b5af5bd9850fdb02d6b77989a6d3e5bb2eef243a87e9f2a56b154bcb4724fc3959bb27b5be3f6b75f8a92e390d4da67fdb6f760d5ebde7308af89b6b25a9d360ef60d32af37e3c79a9ef76d9620493a4bb9d07aef25831caf53e4ffb5d95794797)
(pk 8 34 0x968915749570f1e985ea44d79599629b5690c6d8bba5154eecbd459655d0674c5e7e25ddc97977d687f7e17d25d255ee8ab3643f941d25e9f93cb92f4d9a4a7a794fed26ffc9258a6dea28617d0fdacf36f6499bb70750e2fba456ad53cbbd834fb9737c55613cd418be4bbaebb8b37fa2f1b6be58817749ea286bf1627d12ec20245e20d6e5595492864bffc924beaeb2559ff24047d177d688be9ebc0161ba8e7f33b34e2fc4828d59ea9956e5fdca715413923d43cd9422ae48168f7cd9756a0d324274958d31e04bda109fafd250d6e55d3cc2bbbdd5a011891c9237eaf6d7a11e09a186b93a9f7ec56b753d777fc94c9771fbce9c7fc9ad2af6c2b3d537b90cd))))
(br 103
(pk 9 29 0x223157caabd561d536a932ed4a7d078d23d0eb9cdaf50620b82296bb1efaf55975cfddf88c72239aa93fba739d9f4d8aa8f558e4c235583497ed56afd3c3c995b39779b794e5c9847d45e7a492ac4d4ff9be0a30f5d9e756798e96dce6f11c72c1b975ed7fe9cb91f4fa615fe677ff40b8fd8357cdf6988c72bd7f85797f69aa24f9d587a626f1bef456fd9be2301002e5e3ded73a7ce5e9f742a86559279773a874db9dba2b7ed0823d5f29a60f5bc3b4f5a29cdf118c7f4d95fb7456af698a6b668429be65d6ad7a39369aaa49bce1ddb14aee2cdfabbab97a6c7b24477b55f2130bd43a96d1ee3e61ec3a691eda538934eebbd5ed5ffeddde5b4d9be8f716e92c8e6b4ed1254f489bf31d0aab447e72ad1e99739bd0c3db56ebc91547a79dfb7b309aade296f8a6b4ed0e9b5cfb629f972b0a76cdeed730bddea97a6b7556fd11add5f11d1f5e156a69dd75fb06fd8f4566f6cc5f37db6870119)
(br 88
(pk 6 25 0x3b476bfd5b75489f61d8ae5cfb11e3c02ad45d229aeb5fa58e50eaf11af5b66f44abe423d73a5e19)
(br 100
(br 81
(pk 6 19 0x25f99f62f94eee63d48c30e43e6c01babca993735cb8e473b756a9f64b65b972a15234372eeb96db5b5aec590965a44729b00b78da87f29fe4726a1f9cf33114fe69beebd)
(pk 9 28 0x26bbaaf2e9692f543dc429ab01275367fb7b17d969b185483bc32655184a29253966e25dc51f31a69c7d1550f3cf757eaa258b4cdf197c6ac4b55b8b9c065ea6064ead3f1fca0094cf429a5a182d8f60eb44c8fdb72f536a7e3dc48643c048c65c7ec1b2cdaf68865d40236c792f98546c79953f14d8b3d6eddd8349698fdcb917b4ca8a6951e7580803d712cf6e7993ff2e9c15e5e442aebd994e58b6243234d8e5bc3d55fb8f36fdb0b36eb4c45f4ecb6cdead317ce74323d4bfd4d52615799a421b7a48fdb46f1beb7940faa652dadd26d14fafcdb160eb2f71bf6ca73124cd88e6af42af16293025d728bba8bbcbbf3e5d1e230dfb73e5591c7b79755a997b7732e9c0d7bad685f87956da3779729d3556a6ee52272f1e2d6594f5a1534af43ab67329b1ba43ab154ed16aa4d754795a3d66d57e62ef8fa71e6a70f27f9726cd22991d7af71da1b6d6ad799b76d4856d3ccb55b5aaced6cd591690eda317b8c5c943b6b0ea6f169b76d36914787e473d10f56022eb5621d6b97119b5ea23a64e7c85461f31d))
(br 102
(pk 7 20 0xf3433edbbe54ceabb6cb086a6ab75c546a755d69c857e875dbaedb566b4dbf72affca7fd4789df4e1975db65d63dee5d7fc435de2eb17d5bf5ce7e2b52b74bbdee3dcc6fd32a729ab27688eff29ff4d255b5804da9b)
(br 86
(pk 8 26 0x998bdd4a73dd688c2160d0c8ebd26499d518f2ef710cd5e5f6c4bfccd5db3b5ffff49977217dd6b863b32a4cbf6babdd837f94cd24cbcb66871a54f18864fffd6daf5ce964a7c595a723f6eab711d325d541add8b659f311bfc322eb345f6da996d2b6b17b17cbb7b8c6eaf2437e8f6f2edd53dea8326f3adcf2e5d4ebbbcca62d34935cba9ce67d223cfb9290b74b6ff3debe437997b62c4745e3c3973f7bbae55b6bd2518a1c722f9fbe4f6d0610f2e236c4722fbceeb9d355a267fd4db5d642f808e7a717db4f39b)
(pk 9 36 0x5d5aa18836e0f212875ab516ab0957d76bd75ca7bf1188edd50676f956416b6dce234fdd5d77b7972effe0b999a75e9cbb6f74319a2fb6623932692593b53ecb978acbcabe9dbe6eb88c862fb2c4729bfeac4c8bde4dba9a1a2d772feb54e23bccc7cbfc46942af97ba812f688d4eff65fb9e69ae77fdb8095b86d963ceddd55f11c46f35394dfffa2bea12e31e4d709b62d3538458b146ad53a9daa7bda4342e0493a23535dcbbb6cee4a6424e9bed67752eb848c8a69455a9a0f9af70dde17d25a74dad064b1218966e0cff75c8ef2137d35475fbda4343a9cdbad11fec317755dc475a88caef2ad354f3e4d26a7541975eb827b7247e592f6dcd6b739ed58fe9cb811e5c4722ea67b7f532a775faa823d5e59ef772ee867ec22a79f6390d92c326fb8b5494b12fd0baeddadf27e545d7f4855a8f6d03396bacd8f3190107727b106393af1edae9cdf3af5f5777bfeb4dba2b20bf595ed179f69a8b4cddeb7716d756ab6b96ca7288bd8b45fdd6b3533f67cf55def4f3ad0076c9b430f))))))))
(br 103
(br 159
(pk 8 26 0x23c7f06cbbf69ff0fe6c36f61360c62c8efc3dfdc71587a5dea938ddecb7eaea63e198f1745e3f7f8beeb1ee33f5be7b7dc4b525f8fd8dbac3659d8f6fe8fbd4bf0d265e39ea837f1eb1d259d476dd0eb361ec5c3a63a4b8b779ce98f0df8655b1e6d22d575deed9a2ec1f723fb9cac75c3e041b044370f37c6fa3c8dfacbb73f5966f5be2c3d3711eb77af9941ade5ec18ad473f4517a8de07197e5f14762c5f0247e6d24e0ffdbac62b5275d682b6ee1aacfe20d960ea3d8e2e37aadd73679ab3a633f66f06798ad48c1d1c3dab3cc6bbd4478b1966af666a9ba575a4f4e3cc9b2ef2dd71f29eb3af0c63eb8f62c5f3d6dc09e1939e7fa30e3efc278b96fee3207eac7643db)
(br 163
(pk 8 31 0x21d54341ecb1546e3e82c547a21cd439daa7523e8d2e767a6d64c5517a1e374903b4faaec8f7cc21d3df9e77509e5e4dff25914cfbf699053f69a8f4fabd419bb4e8bc5634afc2a7e92de258f5ba9a7b3543a87365d73b4551b9bc3e9f45c7bdb3ad4e4c9ec10cf6dbc1ad540b95798fa2b0eb9dfceb029ddf4e42db05bd4a7fd94f3fe6df4dd1b2c442a79a0fb7c53ccb6c153e83c553f14d060fffcd27f3fc9d5e325796dd745d8dfb052960cdd42cea05cdf1f5247e7fe5)
(br 171
(br 133
(pk 8 24 0x259244c4d8abdf18cebb276bf124dd9bc3173bfc7d36564c3e6f3d07a35fac92fe3faec743d0b2eebbf6d39fec61d09d597645c6afb2c7f25f7dcec78ddfd25b549875d63b31e78939e9b8129d85d932d9e2a959963b6df9cbf5db781aa976165df64d97f15eab564accb78ff41d1585b0e8aeef3c2669c512c376e1bcaee94fce87fd567f38565673dce57dfcc28a3b2afff2e434d)
(br 121
(pk 8 21 0x1c477f4a47a37379aa844dd3b2d1e428b8c6a8ed7c5ffeb9d2147a44deafaee541571fd2c99ebd4de8a42ec8d72acacabc33f6ecbbdd0f43dbf43af7dfe613f9bcea28bd768610af641f0e3750aee617fb2cfe3ab55077f459856af2da5ed305c6e6fdb3fd57341ed394f7e5b0ea29bdfe83dba2b61b6d35da3b7949b14f35c58dd845597adfb9d6d95684e91d97276ee8dffe1da90edaa871d17fab1797)
(pk 9 26 0x1d9bb1e0aa8fbb6eb635640b976e84c7d6357ebc23ef68bcc20eba58cf5109c915464d523c65a60ef45eaf8322b57e4fb41dfffa8879d4f8555d4dd42137b55786056bc94523cadd2479d9262f10dde9cbb3704ceaa4ba718b62af9ff762f622e753e2be0caed2ffdb1408a32532af41ef68db53a05b3564c926af1956551bfe95acafea8ddcee74c23e9b7146ef13715df979ddb1e15e784dd26cbb20b7e94f17b194ec6ff5da0f14454c30f3970c82d4e28c08e5e6dbc8172e6ddb2fcdcab08b6dcee2878dd7737bfd099ea7f685232866a864d5afb1a2f1ba1ee272ede9fdd29cbf9b67b88aa3ce5ffce5c4dfb397ab21bdb8672e7e957115832a58c8e57d5672e23cbd637a8374b59a0f478ac6e877f21c0b9bda6135f8eda73f67c23e19b685ca7a249247d5e3482da66f1bedcd)))
(pk 7 28 0x190da8e6d0aa6c9efd25fe6d48a0f1ca1e376e9bcffb61f0ac7832ff7df5b8f4191b678d27f6fae73691cc7020ca47ac8fc717cdb0c87c6e47a1a937d51e9c2a0c9ba4fcb82402f195fbefbb2f686db63dfb852e5c9f943f7bb1c8f7bf2ea7232fc638acb66dc61376557eedb19d2afac191b0aa18afa3486c86ec8ddbda3eeb022191ded1db947bcb))))
(pk 9 24 0x3f430ac0af562bca95ba4853fe930f638c7938cf253d243d8d8ee3fa6a92fee6abad25eaeaa232f8ddc623138ac95b33b0f7c6b95b90d24461f5692b8b55d28a2d3d1fa4b12dbb8897fc9d362f9e70f0fbdc742fb78ffc6eb7fa7798ecc67ea45adec3601e25ea47ffedb96c629fe5f1db0221ee29ae8151de6a7f453bf5d8afaa50f455f87e57e4c6d5cb0e8f4ff1378b1dbdcd953cfb5be7826f2c31e5da538792e813cc37767554db69e7eeff6f65bfe90fdb9c631c3c74532fe38fb21a9c29c3c3ae95d8dede71a07cc5f7eb8e38831db4ca467b8c915cbc53abc985f75a2918178e9977df5bb06bb3f7fc1d3b6195f58a6d2f10f182dc7e4077e3151715e9a4bf7fb0ca697f2615c09fa4b1da6d5f52f40bcecc8763eb273adaa6b3c687bc9d27a1d7f07db747d5314d1d2e63f2cf0d88cfea7bdd76bff5ab2fc7ac61375d978d96e754f38dfb063e8aa4aa6890b58e498d87025ffe9bc25e2b1f598fda55bac8cc7ee631f5698fccc79e15a837f19)))))
(br 120
(br 103
(br 146
(pk 9 36 0x16e36c3575382df736e611995ab96ecb4d19984759d55916e2f40a28f537e6799e63a918f34a2370fa83a80b666d9dca9ad0585f79b2c02db0bfb31f15c5f4896c3e399f1df1590c2b2196c470092d2fdd60dfa8bcdd08f2eaf2df3caa0afcc3e011a439ee51796d9e1d408be9b19e30f34fb6c868b958f57a21e7abab5a05419e6ad6db1a69df60d41955fa8bd5e5bf69225bf716da9fca30e972dd05b0f894e231c8455e4279f2ec321b6623ab416d13ce2e0170bdc3e1ee308745eeded2f2a96d7aa3351316ead3d30b0d146639634da8335679543afc30eebf57a1109a5e7f1177a875877b8cc5f3f8e41dc3098ae9cd5431dbacce5c34f10ea2e512d81cbd4bdea92dcbb2e9cfe435faf586f684cb7178aa7ed5b5e72fb63cc1d7972b45e10cad6d5aa36cd5cd561983ad3b5b67a25ead3972ebd352157b7b68add418ccc2560853b3dcba45edf36880446ad4f8aa6595161986bdb6cacb6526a8106661c896d2f2f76dfa814f94ab82dee6b6e299925fbd8e45b34914a8b6159d5368771eb)
(br 151
(br 158
(pk 8 26 0x3cd22d3119b5cb8e17d1c98e143a89a32dfbb74bf31c9fffa8aacab9e6520b2ffb71cdd4023f13745e6526f936b2199c84dfe567f7dd5a45c2b0a7145e92d5525d5552ea7e23453ccd263e32ea9619ab805363e15eddeec6231c97b4d82b0a3e7fe8ab4847f2f26948a7fcaead612dc4efbb4cc297ab21fbf22e0a9b19add8c72bfd98af3ec75fa4457021362ddc8d29f0d86e5aa8bb66393df189a8cdb8aed3ed98e584ff5ec1d4bde9adcf333008ffd49224f9e9a68fc02d1163c55a9f824fb5)
(pk 9 32 0x142c460de3a776998e7a164533e030933ffb0483ee3f7fc9d1196c3ed360fd57e6a4229f39a05e526ee9fee5b707f064b6e81282cf2f724fe613ccf5b12835bfe8ff571a5cb7ae25062dd2bcd7548ab4bdc96eb89fcc2760eedc0c7fa12a8e0c224dbd0f8fdbad8e98e59bbd9fed76c7a949df7ec2c961f351fb75ca42df12f6eb7bdb69aa8b626fb1dee58abf5482e557b75ff5f1977f8176c55f25a7d5e1d5faedeee55eb74fa290efcd8ed9bd446f71e92afd3b95c1658abc8e798c99be6c8f5ed5787f0d1781fff3ff1cb156abe1e010a240a1fc48bd2d8307552db450397dddcb169b0d82e597be22b13bfba64562301ea3bdabf506e54da28292d0793b6e5b99e39175297a1134ada9ab0410f9bfd5f2b2df0c2b812dccd4182b66c1a7d17ab8e2ed133fdfc1588472966d4db5aea0c25ea91ab5b3cf6e907feb894bd50213309fded0ae69be7604eeaff88c7ebf69a59fd058c3b39077a0466dd4d4d9726ad0687b88e8967fbdd1))
(br 156
(br 162
(pk 6 21 0x1778ef5633f9a92ce2a71558c26a4c345f044bd5098e5eac6eb61ddb1d179be97f2e53953d55cffdb4d678821da7878fea7296395ced67de9fedb3b)
(br 182
(pk 8 30 0x4979c15ba177df36a77105b3772360c1991a3bd342320f9df9272c79b65da5d9f9a657d2d187a75e33486cfecfa51a0add029dc693aae31d94fa8d94b3ccd37995354ee523f6b351bd4c4c7359dbb355d4fe34a171daff9721e3d63a77396cc19dc31b60b9d354ee1b2bb4be636548d232cdd9aa6d3b8a9b2eb66e4da77dea85c769645ebda3513555997a0ac6ebbf22f144efb06610eb547ae2eb87ff882c6ff73a63aaaebc36f9e625adff67fb7dd663f6befa1da63f0f669fc2a2cb19cee6a2f62f2dcdf7553fc908d5e05e4a3ebb23df686bb9719d1fa8f76a31adf85816f50dafd0f711d8467ae4d34239dc7d519bec1b97f706c7ff56ccbbf75f85af49bfc3deb60c04522ac74eec3309fe760114f5874fe5d4f43b817b9aa1ebf1f)
(pk 8 34 0x91417a89f573f37d470f9043fb6d36383f465ee496f9e3b1f47a6ddd5c4fef72d804858f55f1f462fd88c3f3bbae6b9713e7f69cd51df83ed517b550f00b0de6059abb4c5ae9a53249b0bb1dd96f6d51d797b7b76426566df30b883a76259b5512dda14697955145d71caba587476c66aeb71cf0b3b26e4cb67f07eae491f6ab8a775f9fc7b83117ea93a5559e6f8ed64cfe5b77c4b22cda6a3ad558336aecef9a9463a5b714eec35f9febe32fb601d826ef7f4909dd98f17b1bac92a464cc249f512b7c3f0b351d91efdde181dafdf86baa3fcf2ec27833cdc994ed857ec9d876eff2e34e8deef537c0281354bcb6cf3f8ed3babe9a7d24aee1e31682ee41507cd5d58486c66b760cb6256fabec36b3353fb1d9e3b5da2f75985c402bfbdff)))
(br 111
(pk 9 30 0x15897aa3d46efcebfaa9aab5983bc5160defcb90ff80717884973b8c3b6238052db110d7daccf728a2f60dfb4ee2169e8ee9aa1b258d26d7ba771f58372c3c2ef97f35690854f84b6df2e21dd05ab4df60dfb43d3e0172a2f1134443a2fd1820ae572ea0ca84b5066a95e884fda43c850c3fc14b6840cc2436c53e056d2aa7f02e0cdf3b3cd0feb108879708bda436c4158301754ed5f4bd3ea476512aae4d64cd97a88e46915b8ef10eb37594abe98401f2ecf11d8d2cdf10c157c7d45ee54fbdb5e0e8f90442477a118be330582b0cdf3b5eeaf2105745ee0aeaad8af4869f6182c5109ddbb23aebf87a4416b5d65bcee21ff9fb3b0087ca58cd572e3cf974b57994ea7e013547d7a432ba72b421874693b59ec1ed83a3bd143a0b95d69f3f956683a72e5615a9d2f11ea93e3e72fd62a0acfa3)
(pk 9 37 0x8205db57b94f53f5715c773e239070cff68f2e57a6d3996a38f9cbdf83fd62b8084a02d3106cbc7489fe67b1dacdcbb74ffafa64e5e5e9a9f31efe496fa23b429061cb78a506e5dbdb757ecb4f88ed13b3459653c492cb5bb469c2e7466c68b972aa6c159d57ecb4567f5876c271493d52d0e020fb97e52480dc98f9e82554d921f30bad2c9315ee5bf2a7c92142a8766d4e72a0f13976937ac38d6be5a7c156e990e8ac5ad36dbbfa3f331c5190955c769a9d5ee5e283d8d171477ee56392db8780479255d5472d9a7d96f57bddc10ffa719ffadf742a627fd64ff9b0dae57f598c998587e62bf767e87a7f1db160ded053eaf2e3157c465ef1d05830ee890446021fc2e3e905bee55e833e5cbb823b01b94477b5b400f44669bf33682d86014f8ddd102e3f60cefbda0a394da653e54b692e5fd9e625c1433cf6c53b1d5450f726c1a834d761962326d88fabd36b4c1776db6ccb66fbf6e57b486f7af0ab9668db9a7a15ad00dfe234d9dca71f7f)))))
(br 139
(br 154
(pk 8 29 0x18673a2dc09a757e1dfd8efc1b82e52529ccca7bb95f2a8365ac5de9cda613b2d5047be58dd9bbebe61f17f4e0bad0ed24457a0d94ffc6a7aee92aedc99975eb07b6117874d8e456d421e9d76c33ed362b17dfc51c6ff05098b55937db6821dd1036fe2edb125c2d320d90f76fe395695fee2f9be7b8e87cdddb3debec1b50affd2422e563ea85303ad5cbe6968bd5d68af435f3a736f0692ae02bf8bee57f95cb6d661d155ab147fa5075ae790e5b6f661119ca878aae9bebb14467d66ea1)
(br 162
(pk 9 31 0x3f9179d8fe6f316760b37c72bba73b45a1733428ad0a5715f99ba551bcff5f02b170f08617fda823277f98a27699b88be434ca5ed56cc15fe878c71c5da2e2b2f90f338205a1cdaf3051dc5043d26d46a46059d86d5f7f8b5b31ca695c660a3a21dcb145ae9dec190ceef79b8b668a14dfeb0fedafdbcc361ae9ac74ef678a27d8ac6930e1e1316e31a817e7b660c8621d3904663b0ea746f76b663fcbceb392fd2c830f21f5f2dd1428678e21a1f8c4390f754eec30ea165174dc51c8742b72b50543c31c721d3718d26ff5ffd886f757dbe379ab1ff915fec7b602e78758d155d4ca70b53a457519bfd3bc958ebd219b5caa395db5b2dbc6a76e22fb662a8a2821b6302e288c3a840b53edd25c56150f6a4ae208da8c5b6fe19c136d5c3a63c51370f0ee3028d5086c33c75e9befdb8a0996fec75fe1)
(br 152
(pk 6 20 0x20ab462bf70a99fc31f745c463b6381eae4fea63e37ab5eed8b5058fcb73be768b5c2847d5eaba9f)
(br 182
(pk 8 29 0x4343357553fb620fdf8d7ccc6669ae28a3d158f621f58ff04464537968eeb5eec70fc6cad575b9281b2512d3c25e0d0c34ddc45e863e79947ad24cb5d409c679cee419b03e9b437f086fe1887fadeec604e382f93a82fedd099da978b5a62b1da363b6a0f9b4de82390db4d3b81f6f1e9998e6c76bfc72d61e2d286219ea09a93718b904a5eae5a5045ec57925a73aabae7443393b45a1175eb5bad353c62230d92ec54c06c97d4e095f8c7f1d1cbac62864a978fc467df1f126b5d6e75fe6f711d8f496d221bcd5d7643865690c3df34d17cef87525158e21e34ee7f61adc9616bd)
(pk 8 28 0x183307b653112d5094c53eb41ecea2b7145e147a861d0f4b4a11ed0f14431ec114c21b4a1828f6ad19886df241d4d67b2c0ded8ae163d658fd2de64eb07c2052d2f33688c6682870f15d170c2dc5dfcffc710c5787d0ca644ae443aca2f45f6cb4d6b747a0b0a2ff09b514dfc42cbe13f7864dc743c5b8c2b8aea66adec3e99432e67c7f7f90a9e7fe338608fcd443892b42c434b6aa1edf3fc6f573eb3d8c0a86d8bf69a6315e68ee4ed92a64c6368724d78b63bdd10e7c027fcadc51504fe8bd8e6d118cdd77a3742cbfe6845a65ba543d32b4af7db14f93a3f5ed7c416392adc17e75d)))))
(br 133
(br 143
(pk 8 33 0xfe66a71f577710cf4d325748b162b5d55f2ecfdc7e619ad894d30bff43c29e66c1bf80887b7889fac600ffde8a6012f816afa1e01f72f51584a1da6996351c624a53ca95d8b48a1e2fabe1179bfedc1992e0153dd29f7e1529e18af3e1d98dabe63ee1e2fa64262d7115a2a68ff7f3cc4b5ba778c5fad9a837f366b943ca86c9f991fd2e2b6f21e8ac6a6cf22abe89fe4726f2953a9feae2357d15a22e71b62e2c3430f7fd25d6e66cb29969817aec46c587d475fa9edd29a2875e63957cc70f252f7945bfe8455f62dfea3a9ef36e92b2e6c47619e6afc21fe545f4d1ce8b0c3387b1a1)
(br 105
(pk 0 0 0x0)
(br 167
(pk 5 14 0x53bcd282c3b63d13ceba1ea04040197887972d8a7ca576f4d1e13de1e7f)
(br 119
(pk 8 34 0x996a6afb558b6cc5bd6392f69b210f4be3b57532920a23b97519e6def19356c53b7cf8470b72af486218a3f3633645634abded926f1982abcdaa311a68fabef53aeea18a1d3927169f0ccbe393cc87a631a19f93ec1d7443173754212a9ee88647097cc7243d172e0090ffc3d3b006f4c7ca32caad30f5093792e396cc15fe9f11c3e3f14fa3ed0087a7617026d6c65caba2f8cdfe3a086e5d4cb66ff3207fc722d9e694167ee68d8a7b58164605e994f2faf5caaedb866b7056598ded05f33680be61f2757226dd6d10b1b17d5d269f9254d5f19667fe1fde83a53cdebd9202635ecffe8b719abea78e68cd3798755bbae4bcd3cc6c4729b44cf1e80b196c0be5e1)
(pk 9 30 0x21a5f469ebaa8e4a9de768aa95a48454c1ff512c5761b3f459fdba4a3fab3f33dbfb18e9dbe10d2e8c7fdecf3345fdbdb88b524fb51c528da2162aa37dfcfa53a1ec5b66dec2379bfa8d8c7ffe0dfa2ff7a519478ded37dba8aa7af4feda0f5269c938c761d67b89be3ebf67daf7f4b665a489be78c475f96ca62980802e525710efb925470f087e372fb88e53b7117469e43f4c659f9c817165ed0216424e8ec36a795984d5f5f937cd0f21e9ab7d13f5147487c5e63f689622dd3454c0b5b579a221fee92a7b4e8f94fdbd02cb6f75f8ad0f2987de69de92e5456f3dc557fdbabd2dbdafd53c04cc43c68ee9f6afb79df1e9a3fa6d21e017ba2e9de83d5f3da72764edb34d8acdb7a665b05875243ed179df16b9976f6a8fdfb1888d0f1e92d2447e50cdfe1d6982d22f31f1f4e568e37fe13446b5cda75d199b1808fc86870557a6bf45ec663a40b08372f17cc643c74736e40d744772f329f)))))
(br 109
(br 143
(pk 8 29 0x9bfe7e8fade4afc43e60b2bda9e73e21cf4c9fc43af87f4f90cd2199886b4db8a7f9fca8fa5690cb93d45ec343c47008b487ad20b17cae5c92644f3ad00a64b495b7b1e81e80c5c2a5300c39370f6f6fe3f61eea17d6915525a40253472450f3306e4febb5f8ae16c1a645611b71054de6c318ab50c8bca656c4b51fd0eb78a4bd0d38fd5b2929f082bda4547e0b7a8b7b4bc65fcc5f08bda6a7f1eeda2a1e6f8fa0111d5f61a7f9443ca72f3b466cf708be1d506168ff0f2aa68a21314e28a7832b8ad3bc2a95d4e8429bfa7788ee13b496c1a8345cae1dfdd1)
(br 123
(pk 9 29 0x2ba238b4bf43d07a835d6bd2f1eb061b4cfe87a328af71590fd14f9fb6596ab69c431a5bda5e135e8bed4437f033175b72830e1f4e48f9a7db7fadd11d5a1e8c85f09a6a2e8832b7a372909a9512ef76188d5a48a4e12f517cc32d6f6acbf6db0126abf8436a1ab59621d7423dfa7dee4de933cc867e29db7f42b3de25a93f8653e885f40a5e8916a4ab5598793437b653809155bca68f095f08d0c5f16bd5347ebf177cfa9e79d69a88edba33ccb709a1912a72b56a6db6e1168c8ff1b269be862f8ad14022d72a1eb6a63fc042b30e48a8be491d2d8a76e4dff26e0caf6a994fab5bda1926f4afe88b44dc0c50078424ed69b4520f5ca1b853f464d1ef2803faae102570eff7a8b7b4bd967f27cb77a7fbb283cfb4bc262d40a9e6aa17ff489d662a331fb29c3b6cdad5ebd4db0d5a362bff72cfd9f21fd441b2b213fc916c85722594433439977bb6d24aa4be8c15a9c5688879797)
(br 113
(pk 6 33 0x36911da2f74f803e61b15d4d5ea0d029782b94721372e009685717c066d6e0aa86e5d4e01c31e6ae510b45616bd439695b2d317afc1eabd68affacf43c7b)
(br 119
(br 102
(pk 6 14 0x53864432b06428636e21f294717c7e1b53cd00586f391183a74db48dad0d367c016df0887ffc2f6aba0a1321937ca23106a717d4f0b3ccf3cb51867f419ad)
(pk 9 30 0x517f8454e1a2d1732ed892d3551f53ec18be91077a5e3853e533b5837fa9cd52f5bd1a0486dd2b28f9734677af414f9b2c72a0cb4f2a44b92aaf54e845776b6580624535f32c4c228b51255429a156beb62da282c26147d95122a311a7db7faae8f6a6dbad3e648de9e67e09e1997754ef11ce15de5b2ea60e9c049a867a9fbe6a653a8c46010fb6c16bd29e0f32ff5c34f384e1f36e88d3e4fd388ec3a394e09a1bdaf55183fca5d4fc460b45c4742298174f14fcc569151c87971ca2143f311ce50136bc59779e69aa605fe8a7cb9977b0200936a75b249289218a205dbb7b30a832e4fb4c8b412f29983b71392c25225dfd54553eeca6491d99242a8e013530d3926b461826169f36d38aaa3ab454461172a8cfb2e52299309af2e49058b4c20bed2dce1a33544972725b0cb462f2244cf9da4e5c475b30de6a628969fd16f1657bf58452d4af05810860cd75fa7e8da8fccd493026197cae9558bdacf32ea321f1fb44c25ba46d26a810494e8aa3ad28ca6f51cadd020bc22dcaa4daba9299152df982b854f7e8593bdc219011d))
(pk 8 28 0x14de6ff14b0dee9f5eb6ca6011f26f957fc2915b8a6bc3dfe9fb4e7f02d4229891d01f529a9f17c768d2f40a9c720a1329c87a30daf4ac658835ea968e185f0107efccf409443b474b6398bc26d190dfe017a8af59eaf2b53999a2fed428cb7850f6ebfc855e430faeaa70b4c35319b51e9feb4b6a6130e8a7368a3d49217f93afd4386ce1529916a1e70f29cbe6ae94e536dadd0f29364df21fe746066be2d70a9dcb86c5886523575cdf1f432422361bfd5d79b6d590d8e9f6132d87d147a9287d683e0fd3b0c7d0dbfd46d9bd577574697980da41e717b516a2a4b0e9ca50f1e8d68ca95e9b7a8b7b37bff3087c0ef9793746f53ffdd5d68bf51797)))))
(br 106
(pk 9 34 0xfd68cc8e522cb2db95b70ead6f65362c3dcdb545618f5242a4cd68e55d4fa772db94a6dadea4b9993e2acb4d8e4665f0e52a05b30cb97125324687bf67da6f6bfdea1b2fabde6192eae5c9dce4cc4efa2ba86cda1961b9725d5efd458bcd172fb58d1394efb619bceb4439b0db3e2b6a72e234fad9b58e62e1cc095a2fb457e8b9ae5b944c8e5254ed16e9df2aafa1b95ebdcd1232ef7fbf4972779f155b596e68330beb653c3c2ff285fa9337d597ab6f169dcd4557521fb365a2e9b5308d7e1e8ca7c7d72e1b0b6866f0da1ef6e1bcdfa43ffdca92478268bf6af08ca93e660b1acd49255e96db69140850a66629c0bf5120b43c32920a689ef84097a2db82f543e98fa3353a4a6d5a02264a7434494cb662c2a6b95ab6c9443b5ad4900b85eae5d02762fca62b1196dfa9a0affe1c36f705932efaf4ada78733b87bc37294e021ec7453db6a69f092bcd03692d2ad2d34e4ae500b663d3ed25cba04b4f0a771f)
(br 100
(pk 9 34 0x9a0acb4693cf8dd56e25d8402ad4fd1833d35b8b31453ec1e89f64d537b5ba25ff96cd53b45ebd28d03278486a522e5c8bd388c54de1caa321ba8c48e2b25d860ecf88cf35d61d3621e9c962a8cd36dec4716b4dcb3272de96c2380887ad4c9023ad36c57a4b2111b689446722516b751786dabc30421d5495e88e91438be3e90cdea74f8e4473b83ccaa44ed827d87dcade2999b551717c1536a370864f4ad7b5ba1f3ff0c863e88d7adb4f8e50e2f829bca6010c8f456d2759b62b094a857cc025243a326e0d4e9f813ce2e293b3ed220a229e2e064828731796ca3d50fbcb3453472d982a44bd8875a21d3f5aba4ba6cf38240e2c0b2326adb6cad01006f5bccb06b9f623bffcc027a2b417cca79f488e4de236187c56354a32b6124ba7d4edbeb376050c2d6582953ac86c362db6022188ead51b3a9dadb4f829e852979710cdeb65d6f464ba9470249db4cb66017f9f63b4bcb66f488e7849f0f8e58623058fae5dba28bdaff53a44fb0a242320e648653ea7568ed22860a1517dfe0b491475492b67fc5e3a6582c3e01618e5a39f379967a27d4f093646519cb3fe64d72de83fd76957)
(br 141
(pk 7 19 0x3f429a7484768fbfc479f4e6945e53e982346158c877b75b9ea36ebda7694c9d43d6243d47fa51886a75f3f43f7ae521c5a87a9147a3e113e4f94efdfead1be9c6f2b34b2d5aca66b54883e94adf3)
(br 146
(pk 7 25 0x4cd262fb66ae8f87f3e863498fa7dcbed94c660fde8125d4ce9cac5a6f36d4d723f3cd48a73e72f178f4b73ce8d2f6890d3a136cc2e7cc8ded4a2dc75343e4495ad8b9293509aea1fad5726b747e816d84cd5ed1e87f84e1cb7ba1c16bf)
(pk 9 32 0x1088c563b60d77a2fd845fe1da5c5a894f9beaf2ecd1bf15a7c7f4e43c7cb60fafd5ea38cd3ea7430efa1c3efd19c3c16ba92c57463fe1e09d1f0884b6e1bd6aae8a3bcdb5a9edd1a5178b47f6c3b438b54ecb51874552669290f0ecf3ff729b57a7f8fb53cd0c0ef0d1813e11a454b16d62b49713314e9c6a8effdc5ed68a4af7f4a3347853a6f6b60fecd5e2dcd5243b45fedb45ea3b7b7e97b4c8831992e9fe5c51a96eb4443a737be5dc535259e1d151e88ceb6fad4880bfd6d90b061157d7abb25c3b6a21dedba7ef2e1df7256ff9179794e3d6cd25cb95bb580bfd4aaf1fa6a176e37ffb7b4bc4dd71aad9b6fd6f6af35ba8ad7988d5f5e9e64736f45a8747a865b9a27e9ffe62668bf7ae2dfb492863b6f9a2e40b5b68a2fe1017e65cc08b97e9c3dc887bd8d4b68c810b5db615d395512c0ae53bd251784a876e2f6b653d78565e53f2e0ffeb854c098f669beaf8fabd574474fa2f6a8ed0477b45ed5a372ed14bf94d15392edecbdb66ad2117d22992dabe5caec66eb448b47edb8e83b68fa8958d3d54997894894f87d329b767cdbdbf5a3027983ba3c2077f5c281a30ed8115abe97b758cd22566ad2e5bd9aaea5b4be6a957)))))))))
(br 165
(br 110
(br 158
(pk 8 26 0x40c3b53edeebf4982769025a4a8ad992e9f7594c6e0a1026e76b66e2920b5e69df885be91103e7048aa640e3109620486da2e2d310f1d1c0c0d82556e15ed4430e8f5c5e6a6066d491ed1495d76900c35b3257aafc57c105d51edd6e23d45496315ad00d5a4b8c472af5a4b702aad695ba2e3f8a2fb89838134aee45ed482541ce3ebf215ed45a1d711ba2a4886a6810592818aa4435fa3e29bcaeee2b76992e9b1bab4048ac64258abc97257117dfa536cc02b70f8aa482a9)
(br 162
(pk 8 34 0x6f7ea7d964a561c5f67a2536ad7df62d6e1b1bb6b1c8de820f3978b5c121af4686dee9f870c6dc5f2ddfd8b37d124bb51171ada0d699ec83c437eb31a91ada40d6ab48e85604c65a1ff556945e288b8d26e2af5ba40bfad24bf1f0800f913b71b2c6aa2cf5ad9dd171ec9725409b5d652e10a1b10aff1b9fd026f875d542d1b25d3ef705b541438bec65890d7ab481902032f6133790e9b8a3117d9eb726cb5c4813900ed231de1476a502813ff41e10d90d48a937d63cc62a3a0b16e1ff144545a1d2c5a8066ea61fcbd82cfc3319a4ded536a7722cfab56e48a1c5f1692a0586a49f390150f8de64b25c953ec5996a4dfc24ee82032e4fe13ab18704a95a00d0af5daab25f9e73aa56e2a874148972288b4622fb575f9)
(br 178
(pk 9 33 0x2f4353c906437ea77a7812fd1517eedcf3e614622d528bb0c91c601a885083c6b745dbdcd8158c74cbe2633d1a97cf26a359b2a709acf947012defc1521f30be86e4df6b36eb4dc2dadc46814e4536998cabf8f3799dd362dfcb3d5e920aded36d562f851728e8663011e47a928a05ef36f6df5aa8ba6f857e9dc5fcb71b498c6aa702714a07d8634fd7985297116b66394945253d8425b0a9f157948adc62c31c9fcfb71169280536d9a2b1f58bdfcb2f4bea39be1d25491514dbf45435a6393182df25e877c50d25f5e1de127ca4bdf24379c08d98e5b5b7d0d69c545cb6af4fbcc5401e9f10613f21b8c3a92ff3beed09f1062b8c34516abb4f4fd70b2cc3349be5b4892ef2810ea6c5ad4dad8b218be6aa6e304872f4efb74b145e3d21abc7214d39b488be0d28ad235532bca70229c90842a7d3669168145f410ebcd029b10d4cd8d1cf27a790d3be969e4a69117c7af751cefa6c879e1b8c18f9054bd36795887443814ee1ad3d9879e9b5ff3ddc2815f9624b8cba6d4c42d4bfd31f2059e6f8f4722f86c5a1a7b06f103)
(pk 8 34 0x296986c94069dcdf34ebd2d08bed998e04b17df36b74fb7a99e875201f20f9edd61ec10db88d8f6502aff320415724fb1ab4a802e83e6d495d6036360d7aaf1a1b55ec6dd67a125758f681391be4803bf7f3ccad1b5ba2e6d1ec02eb4d86c50d6bc7479055d9d981668b7a9721d71036abad5a8ba4a774f9fc7b25008ada50c826a1f40928da346a6e3aed2efa4f289bff34e775a535dce8dc34de35033fe087be5b12c55fc20f97f8cb5fa53))))
(br 105
(br 143
(pk 8 26 0x2b445f35bad1194ea85ffaa355169f21c4bda9dba5ba9fab04342d46f613a274af6fd43a6c4b67d5adfcdc468b93453edd2121a16eba437d11ad4fb1adb81684bf4435ee27eb2d4f10691715bd58509b7ea38d1cbfdfa2d55b8a9f7a79a6dd2fe26f9c93cc7cad02c287ed268c51561466ad202e867a09aeff4572121c93cdfc0a3fc921e55dda20982c34855efd168f524df190ecb1bb44091c8c54c0bea7cfb48af43ee2425faab1a85adcbbd1428c4365cad27ff20ded2ad0d29ecc3b50809d10875addfd886ac960592288a886cc20fff94d8d6e248d313cde9e5276632fcc5244dd487ea9924372b54de7f65bcc1)
(br 119
(br 103
(pk 8 26 0x2567ff8962b3cf35706bb2af625bb4e6fe8b7698ffd5f3fd729eb74864d8a157aa941dec1b7c92f33735535844a6f559637a5ee19ff5a2c99d9b1bab780f2f7e6a0c37136f6614d33f06bd6e8be434541307d2ab45fa2255bb29d50517427b56eab2c5a66c5bd17b3c93831bb95baad2190d78842dd7214f596211db62d56f172f6f2e1edd9179bc76611eb54bd8bb4a8629e7fa5bbf6f58637c84f3053d5ed59969799617d2259d922fa0dcb9d972e91bf0dfba24e4522828989d2f506b70316c86c8bb2ff6b266f22e34cfb9d7af9c917b51f0c1fc58f3ff6c55e429b5ad10179c8979bfcc7ecb6197b30b4473045f190287a5d64a58a8b7b30893fa4b295ddea8a4aad2182866b2252f9fa72b7a3)
(br 121
(pk 8 29 0x12877a21e8eb97518a6798b6ac74a10b73d2ba8171a4de8129c5228e474fd769ab6e94ab2192d78de6f96558954762c725ed4fcb1b0456f4a76bf56e1d40e582ff957861a396ab4a4361de996ab21875ba3d83d3e256eab5d346a7b75eaff4fb0cc2f272b7099f6219e92c5a83c42d50e8b53bc28140a26166a90dbc7fa55326f1975979d7bd1bc0a5a6e1e87605724532c5a6a8e9162f4d829da957a83dfe9f378dc2faad618ee4412d1aeef37ed64d6eebb0d0c77d0b44ed059f683d5ebd4f817cb885e47bba055c916043d2de5)
(pk 9 28 0xe5cf24892bb795eab729865fa5a40b01774e59248bfcbac7a6f9ad34a72fdf489e54daa1979c512e184182ff997043ce48e45a9b41fca79e89ca940adeff0cd68811a2176949379aadd5a72f341e728b429b9aa55a6bcdfe946c24c08fc81536c47a91417961bcd5b14add5395555eabc32ab41e72adcde1979a050a18f245e791df65fe7dc8a28742a3246962c91b74da8c5a2bd28fd8b53117d5add768a53568b484d3c3214c2815210c36f540f912d19bc7ec31ba088a943734326a530ebf56eaf0ef572ce4a5e683cc4e50a44d690d8c5022fadfc8865324b49b8f4df3e37a04316a697a449afe6949b46ad2b42c864221ab5a9fb7a60c85ddee5d6e9794d5a3214531bf287281315c87e19578be163691f03fbaade4ba476af437ea683e35c30b0c54583e1465859a38fdeaae88414f6b65ea164d8ff9843cb41f220f47ddde77798aef093078beb498aeac25471b1e7e67c6af3308b52f4574c10142eb41064a7d5efd6887fcc4c34f5ddae2a2098beb7b5d4b73b22f9124585362d0ea8cbde9521f8a47d4c9af348b75cb8b53ed1519aa6c9f3d24b7b373cedc5f29a0a2f2e3)))
(br 175
(pk 6 24 0x439e3d1bed2e5d46190f65ae27d87586c6519b886a69f7e928371be679c940bc9fd15b3)
(br 123
(pk 9 31 0x5d47f93751fb7b30875489a4cbf96e979e332da8b52f37812d50e52924967c435de1ef2924743106fcb0df7cbbdaa9f79c571318c3c7254897907a5e198bcfb1f6abbabca292f9261c61da7a52bd712541e933e6f13ee5c75ad587076dd718ff5a04b94c7fbb30f479bf90dfe1310cfebb6f5ec91c8868514c2d17122efd0dcbf6af56aadd2bd1cc38eb9ffcdd945e6168b064243c5568be39e5c258b34d37db138a0faf3be29c19acfa483cf4c2dec83dfc491aeff6f73a5d50e7262495aa8b337957863906f062177ded5e887f365bf5f7c090ddf975d98df5bfb6887ff343af55e522f8e797190f36aaf6321a648f5cba292ab68c496ad5b975e94b7b45e8ad3716e984fd9a2b497ed4d16bb977fb06bd41eab1ce890bb461dd50e397494b453ea30655e97f98fcc18f5855aded171825f98987af30c9857bd2af68a832b68d2f0f5fcd52f8ed6f6a34f321c5a5c9ab0ce604432953)
(br 137
(pk 6 22 0x5798bd54b21314d45ee27f0c4dd0c66b2efca2c15bc0bc946bfcbf3753d5aa3494540ad2f3)
(br 113
(pk 2 2 0x22f1a37)
(br 85
(pk 5 18 0x17750a9f439fc27c6eb8be1ad42751613c8ab213d3c27e55e88302f25)
(br 187
(pk 6 22 0x123a268b7aea9be69f26d1dee3f02df9be3549f0c02f46e961b76bc86bd72eab0edf3748f5357ae5d7e6ffd1d9d3250e7f)
(br 111
(pk 8 27 0xeabbd6e9b62d178f5569de5f96a0f27344dce997a045f3547ad260b4ef4bde4acd3e2fc26424eebbddfe9f373b6785a7fbda4ef43024764bced098d0ed0b372702f3c2865a1f48e883c9c85e4273d09c6b937960d9f0f416cbad168be0b8c6e887d26f4d8282c9dfc55938c5fb3f8be8b977bdc7e63bfa78430dc7604b7416149c0d276f0ea05368b8b54f3f8be0f49f1d64085cb8d5beab16ff41e1d2706a187b8d2f2d2fe2e7c8fe6ea7b2f0cdd3f6dd1fa6b4c9665f9d151deefd7faacdf219d2c3429fbd15ade1a76bdc8668cf8a21fcdf169b61bcb3c68909da7dba979da5cab51725b3d378c9af3218dcfe7a8117c427ea3e50f49fad87)
(pk 8 32 0x26c4be2eafad66d130ba493c5ba37f31d947223bf34f54d6f6af68a8c7ef6a45c6b448bb40a05d0b75a6bf7684c22e507784ba4deebf2e437fa69cb9090ebc427be668b770668c1e21195e8e4f0c16ace5e7c1e8dc966f86535969174af57b4fd1c5f84f8a5e20d15d3460135de3bbbb4dd72941e10615865cf9af541b66c19bd36cb1344cde193d1bfa62f20f345078ddd54a416aca6bdacea5c8f451a8af6e20b1365a6dd274eef9a8ebd379f9179e66ed986ba7c7a9bc6378f6ea5f8754892c7a1bc2b942fa348f4ff4d13768edcb6cd9a2c5de7cff0b750d35ec2a7c83389bc87ad702ba5486e3d83c0b364fe3ad06f22c37f272837e8b9939e87))))))))))
(br 100
(br 119
(br 117
(pk 7 23 0x55906064a9ef35d7858325218ad460a385e6708dabaf5cb4bd8b252ac2b9731d1f97485d7c84f1b08152f2dba5267c49cb40ba4c215e2ce1dae2e4bf54195d462c3417ed179843e92819b02f59d2cb0ca2f497a8d16a29b1da54129a2e4131659065e0ca8b36b054b87cbe4910951c5c2d51f91450486eb0dad)
(pk 9 28 0xe8f51907529c0bcd2a6aa0ef28e7c2dad2ea14b480c1dead0b00702c27593af427e500937178ad4251cd6ebfd7a0197b841d708e57a0156c10cb196d65f28bc9e61b009469282864dddc513f75d16d04be39508850cac55d1e8956e1bd385860168b973a6ac8628b7b13c5e0890d8461ad87c1d95a199684ab4bdc5837b58b75d00631cb348cb811da2eebaf5ed369855a43011250c1d56c028bdb5b1722659c9752186236bb9b4065f53f2d05757ec62ec8d2ad488c98171cbccda1f30f08b3f27921851028bb06431b9f0ac5a929b6d63f7e5baebf322f5ac598bab3c8517c27a7a770bc605b94dacbfaa6f2d22f9b845e04bee11a6d6ee470dd64a7d3bdd96e80bb74acb12afa442abd5317d60c9688621c5ede497d9f7c06e916bb5cdeeb5ecba935156bb9194d97b69909910864ed516a45e6b556c4a6ab0c85034363317395844dbcca61f4f8dd4f05bbe7da48b68c13b1f9da405190d2f853e49dae116985462cd3f8c17d0c285f4ae937f93d))
(br 123
(pk 8 31 0x866c130c9c390875a756f510f29bcbda440c4bfe51794cde061c3dc9bfc97b01a443b3e7b8b53bf96f634ab356c300b95fe135f90cbdb2c3a2fa44dee5ca603d9a8c7b1ebad5a00dfce49a17a5796397bb850e012f7cd975c5ef5f84695f88300236f740e198687569ff270f289a2d7ad599656ded8b76bb6b4fa8d361d3edd2a46ef93da5a2b374dbcbabad124bca1827fee5530365362db5a1d75f25f1bb86afac584c977ab66f71a2565f568e546e14bcafb3e792d2f52d36814d00bfd845d401e11fb0fcab4daa330bfd5d729e8768f4f3c30edec86ad2d8d2e5dcbe672ebf7b8be6d4d68a7dfe2da1bcce5d4cfb74b9536ff8c978d)
(br 139
(pk 7 27 0x3f1be6d471a4a6114d4f9090c762d7fa8c5114c137287965de04e5bcdee1f21ba9e61665c3ad1618db887462125a1b70f97fa4e30219596dc20b21f22d4dbff1a4e187fb45a50c2b7a6185cbbfbfc84b705b168715a6dd29789c289bc65ae125245bcc35ec43253e2fc0b88a32138dfe423f8561befa7770b55a64a9f3d1aafe0b1e8b5967b0ec685f37)
(pk 9 34 0x760dc6a5e4aae909d54f9f634c9dfb2137772764a26938e8d27d883b74945cb739776c089ba3c640dd472e27714ee352397e63917c1b8749c324b8e58c5fc3051964eba8dda6424279b0ee447272f8d35174905ad299463e1d8dca6022d0cb4d2aa8bd5b4d4f43b897b36e514da62d2ea2d9b03603cdf09d5c902ce582484a589b27624dad1b192d1190d8c90f8d71289a3bd9854a441be3b564e7103b52559b1364ba95b8b4b6e5d32f65b865752df55dae4244f96699aa4e424bdadd965b909c658b6d61d8712fd98f8e492c6d371148e8e497969751f9dc138d7287e4420c761f0a841ed5ec859658cd6f6288458605c96424eced3eca68bb94145a6e45cb73b4397b4d8b43bd14894d8e0784e2de06939e8c67603e6fc96e86d0ed1919dd5ae263491ba772d051e9bdaa5351a2f6934c29e5dc43ecbf34d355bd5a3d106c6bf00867ac0a3a95b817bd417c22921e9ef50592e5ec3215fb148f8bec30272ead7ead4d2acb7691c8f402434f92b9751a044fe4bf26eb524f625ed55b8d9a7367d865596f6bd3cad87c16e534dbc27ff12a98dd028ba771c356e50121b9717c7b7f))))
(br 85
(br 139
(br 121
(pk 7 23 0x7928c1517ab25375c26f26f572b8bc2da4dd71779e87b8cebc3815da21cfbfc87536a749aa3a219ea7ca6ff3b5862dba912a35b31f2e3196d5cece92271de98e04c60b1ecda44ab61bfc76bd37bca4536e940a52bf881be5d8310eb916f85ead2681f24d9d997225dd4dfc3d40b8a449f7f37)
(br 137
(pk 2 2 0xecfe37)
(br 119
(pk 8 23 0x21a7717d362d351d6931da7c9a0bfe4dad72e6590d4c491d506b64d6f02f9077245b4095e9ad47617d4ca34fddc2d8b8536b051d2482f083a495c8d85502c3a81b729e5e786a050b4db2c779eb486c28ab4d9357f8e84e2f1fe14ab6890c43af01e7fcd5a492379f7a5b9e573250242a0dd945e144750d1279132acb7f2b4ad843536a979d73b0b77bc20dd78b4e1e926d86178c6ac66e0426fffb7206ac26d666ac5e68de96f41816688774bda7c56c661e13860ba46e2f8d)
(pk 8 24 0x1fe244392371ea2e7b8ba97d9686218d8f7c8f2370e6f61f9b26cb41f10287e68c1b4df2e43909da97b85e5d23b26de8b5cb84ebce11e8d2047e2f8d2a7903e5c2b7068ffdc58e1a7756858e9423d5a4cb438f5a21be9634084c8405cf55a860576f90be0bbd88617ead4c0553ff02886a615f94f90d19564257d1a684c078f46f05cbd9f7f8f9e485460f50ca2558fab25c94c05d1ff3b7542f9690e532afdf9702615d21d19d02cee5b8dbda22eb98704c7ca3f2e0de68b10c87e9d26ff27717217dc45fa6f2a35a4f42c16e33977f3707ee5c0b5630c5ccff76e9fcdd6f5e9a4e69473e37af7f8f41b0543a7defc235a88610da96c84ad92357f6934eee1f21a7aea8fef5d31ff44934656cfb0c5aff16f978270a5))))
(br 137
(pk 3 2 0x96486c1)
(br 123
(pk 8 30 0x3949a224edf2da4b7f972134d430da7ced5069b922d53c8ba49aa6cd962dfb7f8679710eace5f0c1bfd4ee36a49e50c3f61864befe79ad16fa718f2b67f4d8adba2a92d02892172b44d5ffc217f540c9aa17ab66f74f96cfe349257a327cfe616c5ba4242441b2d17a245f2f67dabaf20de9496f0864de10ca4bf53ea310ead3bb6bf27a43a057a6f56f580f7546da9b535ea43c5c5f0ca04697925d5d3ec5a9240abbaf4c1ee99cbe535c23485f30b8596fd51b0d5d5d1fe6d0e8916a571)
(br 113
(pk 7 26 0x349828ad6e9586cb213298b4e9271b8e51babb515e9e911513ed5d2f67e97c57c61762d2e55c69abe591510abba455d5d4321b250dad33c4e576b586fd45e1a51f496e6cfe55a8c867a8771)
(br 187
(pk 7 37 0x1b59ddb8ab9697aea1d5469a6c94588333d6e14194b8773e549e2cfde91aab71a4ba7d3546348ac5145e3a3d6ef12679eb970267c9117e78d2a60ed6d964e15a05ba9f492d3f4a6271da44dd5c21e7a042f8d1f16e4f691dbe55d711ad76d6491d65945b94b631077970dabad2e19b15102b3c36b4431326dfc7a87)
(br 101
(pk 6 17 0x13add5c6e0a1b43e2c3e7f1a95d5905a6c14ff69151015c369b77abdc7e9b6591eabb8c57273f94d0e1bcb6d6e50d)
(pk 9 33 0x9dc2d6e1b7951f198ed2bd6d687659bc74b0dee2b1e8dbfc7e2b4b586e5d462b3797b075c63f45dee162adfe3febc39ee9f7eaadff3b8163e74deb5712444e763754f70b94da709f95feed5754d95b3ed3298ece57f106917fb970f850290f5a19698149ca6631f5b8df866994d3b9eb88ed0c2710e776582f1238cbe0cbb73b22fe9c6d54f98cc616563ce33516ba43274d1945ad85ded76b3975ddc3ca53dcae5c2dc29f1fbfcfb16ba4329af556517d694fbb8d56d9640bc35ad43212219dadc298ce91d911978b5bb0dfae912d17b5bd1e4ed17a8c83177b0c56cb2f816deae02c6dc5adeb56dd21bfc9710c7c7e5b8c94596f3eba9e644a6ae1d9513f8875a5dcfdb729cef8cba8543b6b37c91ca5c97b57564544861ca15362d506d31f708c5ab6b15d36b61d18d455dc25cbaeacb94418afe5757aa6c84b66aea4525c43a19ad0d8d61d963d61e782d37b44d1e92da1d5e9f488bed4ffc62ba4d194c6a362776afe68e1856f48bed5245bcb8179b8cb5b98785ba6c90c6ec318a7d3b8be9b1a58c9b65c5dcba8c7e1f3f8d)))))))
(br 106
(pk 0 0 0x0)
(br 123
(pk 9 37 0x72e92611eb165b6cc5a44996baa1abb976d0d53c43c30095f7e9af5558cb8453e62fa839244b5086bc5fe90aeb855dfae54fbdda2f3532f10dfb462eaf3925adec2b6115caea1bf5d22fa8d0e61009ee302f8fb65deaadb15647da93b4ac02fd62d17488b418a1b2d7e3f798124ba697be65abd07b0c8325cbd5b93cd0ead5d2baae17b57c270f6bbcfd44310fb5db55a1faba20d0e5cab7970ed787af62da4d753695d5ad9cf8bd42f56ed925eb97e5c6a37492f9069078f4b65f7916b6692de43e9b88988bb51eb664aad799ecf2e5cae0121bfde69bd609a2ce9f6ab432936b4bb7b308a65e2492f836ce94ad54097e89664c599f6768b40b9b4ab1951f9c606f2ccb521900bfcae1d4c25edb315a1cefad89794e39b04bd4c91545677c96d9a6d12fdabf18f785ca1ef5804bcb95d9c63d24a5db345cbed102dc97fbcc5aa0c6f1f2e1eb7b889b74954c109bc86cea2fa832f6f345e559ea8caf197ebd524686e494974f9247aae53791689b669165baf5502211d)
(br 94
(br 101
(pk 0 0 0x0)
(br 114
(pk 1 0 0x29)
(br 104
(pk 0 0 0x0)
(br 137
(pk 0 0 0x0)
(br 87
(pk 0 0 0x0)
(br 89
(pk 5 21 0x14dc36e197e9b40252639dc4c79c65f00626145455adac6ee5da66f5d476d5)
(br 80
(br 158
(pk 2 1 0x16e03)
(br 118
(pk 4 11 0x31decbf196ea5c785cbff94cde5555ee5)
(br 86
(pk 4 10 0x7a2ffc06e5de6d8909fa5f56804b743)
(br 139
(pk 8 24 0x521abc762d44b8b665ec5f1668bf08a8aea1f1682ab25cbcd77575b12ad0d12e3967fc896cae820d0785885c9b95dadc9751d4960a05b6b17c690557028f8fd0c43f30bfdae2ba9996bd1ff0855a19db9683d2f76b843cb29bb5d68b0aaeade3f21b58f97a9aab01ee15df916cec4dcb2110c07bfd6d5c7b8cc1aae5e5ed6416e22d45ed217d28f3ab2e5419578cb65edc46956064eafce5a8336285aa5e85017e459846bcbda25e64a2d7f8ef97)
(br 93
(pk 6 20 0xc606a507eddea5b4bd28fd751929f69064f7cc6bbc1b3e53ced5cc60930dcbbf486b48975de1063e61a97b92a7fc8a8836fc4aa64bc041bb3)
(br 98
(pk 7 23 0x277269fa5bc8804b675eeb560a61e2db5ab817cabbafd17568df27714b16a0db328be169907c8957866580afeddacc697ef76196c02e5b48d88d16e36690bc8175a7cc0eaf5f2ab0d575d507805dae5a52d3ba83c69f5f92ab4150cbd81450d6ea7ab5e6ae9ddff122ba983797)
(pk 9 37 0xb703206eafcd4f72ee50050edcd9017a5cf32a23f7cd090ebd3edca2c84837e63f25fc907a47165596fc265808d2f574abd3436ac8655f2e9dc7e0df996f8b0dce37f8b76c6adfec24b92d8058b0ad721261f932ff66c8029772e4da0c7e320b2545fb4720f5782ddca502cf3fd0cd7479b872c7c1ae7495accfb36484b977296d4f799f10c424aebd72cc3b7f2e1890b4875a05b84545124372bca9ead2e4b6155db307c63026bc4196db315153da6018bab41bfe0a8921bc8b4914bd477a8a8a9e3fc642c9eb8cfb02c8cf98367d4f29f34176e017db86e7c9e69f4246d6335d32c369712e3e5b92f017474ee890db70f9e7ff8ccb2a20ded6d264ac592fc208348f98fcbbcfd1ac585568314df2bd698fd5d0f923e6a7a7f955d4b881236e3f25c3e2ccab9f05f2a7ab4268baee331ff863fd92e1f4fbb931ed686e13b55a4a3f192aff45b9882ca3cf9477082dea4bab0f83694d92dd0ab414680bfe62cc4026ca9e1f7956951576ccf4ff32ceaaa49745deed9805c204a8ebfc6a65ec7a86d3b8ae020496fe69f1ebf5febf2447deed9828abbd0fbf57779a25fe3d00f094f1ab4bdb8a2f69)))))))
(pk 0 0 0x0))))))))
(br 139
(pk 9 39 0x16e7628a69cb95a1c55558d8d5b44ab2176b061d969a2de68cdf2211b2e4769e8dedfe1672e561ef9309bc3bd1d539757bdc229a765097279bd2ae2f3b4510d8aa9b978e5ffcbe07b9d508ad7a28b4996c5f4302c5a213da3076c5ba55e870b2d9da6e02959bc22435e835e6bdc511548437e990cf40b465bcf93e5f0ed4775cbbc41a8cb6af379b9179dae1147a49a37871ad522135e6d5c2433ec2ca61b144c2af60c5ae95e8d556313b4fb4d72e05bd574690df90f5bcdacbe6aae476b972986d831e958772f0f72c0b37488214db71bf0b9775d2f748be343db4ab82dd58fc97210fbddea83d37c81716cdd12af72e27bd169fed155859d84257a5f2b02fa42b9b3a46f0e792a9d28616d175a4a7d276bcb2e8c72e68d190d692b211e7975a4848be7da6eac5b8bc5a21f4956a6140ab91c2af7995fcb9daf56ccb68737518d10f079dae91da2e21958842957c21694fab7f859e6571a7b8c37bd4693614869787a56890fabdcb94d6916a8c5f792db668774a5156a34d28f06768f4e9430f4ed2b0acbe1bb970d959972699ea7c4e5b5ece5e1cab2d134ef45a929edc44c5b51a24863a13aeb02cf)
(br 101
(pk 5 28 0x3cd7b277b82a6d6e6f658835587c69d8ac3a5d68dd6c35f8047b448f5e517298b569)
(br 104
(pk 5 24 0xab09d0c9f855a6d6eaeda24259faaff51a17e8f69b45c5f00865122d29ad23d)
(br 103
(pk 9 30 0x593a1da21380bc3aeaba2fcc58eee9872aaded4bdda8743c220cde9dc53357a4ee4eeed5b95d41b2d1784e34b1a2f9b17dfa0e19aed60dfae965ab4c22fa4428c5eae05c8bb5519e87cd16a1f60dd965984df4bddacea5b218efcd63106fd13a2f1db46a45bff84f466ebd1355cd39dc25c5bcd94eb6ea0d962fa6c3e016f14f1130854e792283e6ab517748ac35d2f5787a84cea147f8d9a59ed5917cd1596ddf16e6dca1eabc17711335548afa257e7a1dbabd0ff8bdc45717b6abf2c4dfbd3be5b05f5eaa5e7349a85418d6d1697a1d5e4bf75ca1aefd37154d1659ab79d8f32471aacae4ed1357f455758acb62f84e843ead74a8c6b0e9be5c086deab5715b444bd8af44ce5d08565f19d4f5be72e8bab6bc2f8f9aa8d36e93a54afd0ecf758c98661f2e09fea7c955acb4d0f8ed9e7b)
(br 114
(pk 5 17 0x2ad9685ea2ded5ad17e90e774493ba9a97f8657e6f5a47b)
(br 90
(pk 0 0 0x0)
(br 109
(pk 9 30 0x3fd123d917496c16437e9480432a345c44a6909d80b5513700ffa5eaf3b4c1f490dfa195583785d6945e8c550b4273b5a4f49a1bb9455af7e8f61da93bb449a6ea321c9c5202dadc2a6b7053692c8535cad15f94f396d25be17985b173da2d57afc1726d6956025ea19599da1d2f043bd5f9dab4852f4ef16865cad1cea75dda2fa8cfbf215d877294abd22ed4ef277d182b7b17cb7361e89dddaa61ed189c02e914d45ab4cbf23b644767d9586e729df2eeb3a5cb96c4342195592de4426d7a2374d7995fcbbfd6aa05bca17fd21753eac5bb97c90bc84959a24b65bed6ba94f2f99d3635a295b96c35dcb95998402dad752de2f17d13a753b3ccfb144c22fab5223b2b1cb34fb4bd3bc35dfaff0cb45cb86e8442706a7851ab41e72e56893b72c5bf2eab6590c5c0afd9b12cad9aa7a7cacc77c86f3ab028cb94197295934dcf45b72e5163716a44e5f356b165557)
(br 73
(pk 0 0 0x0)
(pk 9 37 0x688176c5ed4daeb55ad7b8fdfb4f96c7b2e4efaf5cafd7faacd1e12987da6f2b727fcc28432dbcdfa76a310fa4b93f42c5ecdc437f8acf4fda78b62b02e7528b1a4ef8b4abe13cf9bf5ff0e1e94c6f961697b17c8938f69e6ad5aa3277fb0c3e2be5c0593abc32fd5ea5ed13a6d2689bb975586ddad45f3ec04ba5fb745fe3cced0c43af168ed9a05d58d65e532af843245ffa75de9ea2b91ab79091cad5fe5362d5d370a394f3ab0a3550a18ed2b0c9e86d69345faf555bfc86c3b717c56a1af4d52f9101921ff7b5e45cd59fe86e52179eb49b9702fa4b72b19d5eab4695a52f4a55b95febd0d97a864a3498541b16915b0655a316931839aed0ed3d421085f2a0c3d2d4487adee94bcb6bd18321bf5567abd16a5e10f6b3b1dabd8bcde6d7d25ea6d6c32d49a6e0ec2ab7971caabf2fd7fb6b3eced154945a5ca246f224e1b8bf96ae1b8561685814869af75bf2b57e84bb5ab0d956437fde9fe57134ac6ed36af2a6dfaabe12dcc46753b97886fd37c3bab48ab45162d6c0a3e2246e1b1e8adaf48bf3b810906769d35ac5b2caf4d1d9b850ed6c899b4bc7089d5a2fa2b95162c3e614bd35d2288aaa32b45c3f2fa45aa92ac43ad7f87c5f01))))))))))))))))
(br 110
(br 190
(br 162
(br 126
(pk 8 27 0x1db9e6f45d33c29128b295baba9b6cce18abb26d0e6f2ddda911acc937693563e5e3b6d443f65b9d37ab5a0f45d126b04ad66f391aa265f01353145f289721bef59fd920c091eb741ebb8e4b41eb146f5bdff0a2416bb99b660fccc29775ec7203387dc9dcbeae87575d878e41352a05eb244ab01cbd3244c7bad8e3919a0497e1a0876c88e4560f225721b17c6ef8a0f35fe5a1c1504161bafa1981959904a88fcbf5172bb4721fda2ccb891669b224be6ef5d898063143a6d561ae2fa2a0f7096e3)
(br 141
(pk 7 25 0x385cea582df92c860b1a95365a6b76f2b6a8aace14a2f9c3e637e1854ded32ae3e770d92f2d1bd2f5542abc221bd4546bf37c7c51d7f75dd76fd90dea0b3692b0de69dd6235709c82d2063e5e2a2f8cf19c2e26a6f5394431615a874979c9b25f97d028a4bd47c653a50b7b23df862e199446abfd303)
(br 105
(pk 7 36 0x266f43bfd56bb145461daddf30dca3edc6948a6d32390d84635d6c37edaaa4c624acb1bc6f1b8e79d681367e59999fd97137c5f31cb43a147194875fcc598d3beab67537c84b2d7a1d71258281)
(br 151
(pk 8 29 0x1c86f6371e4ebb2356f7686ba6c727bf16a97e7e6f8aaee9ec3de7833b71ccee34874243f0193a914da1d3ba2474391132f25f1e1a0ef56b33d726a92f83dbbc348d75a2cddafa37b89769ef1707b0c981f2f3b7d45a852fdca8a8f8125e1ae02bb44d12e29b38b9605bacf0e8d4cd497a53bbe8f6751933712cf7e75620e899154b747ef6d58aa4b45b945a25171fbd47bf30a2edc51625f2e3c2c9be28b3f2dc697e3f992ace4dec0f7a9982c6fc722a82f145545aa0b1337a9be3276a3ca1a8b84dc523ee7bf5ce27bab586e407a6514166dc968bb546a450e8953da63937c750cbf71a3f48b3cdff513ae171c34bd437252eca25c41bdab2c3729b1a424d5144558b1e5a2cf7bda71bcccb10ec115270472874d9093957e3dc0b3c364799a281328b3def8e2d0ee3)
(pk 8 29 0xd03dd3a8ebd67839823d9199756343a89168fdb69b962d4a7c68a01806e3be9c7bea382c03ad5dbb2ff63698508ea4940317f1c0aeb0aab43a45361b035bb8bbbd86fd8c44729568b495143d826ee57776546dd711bef68116add36bf3300e771ab16b751b88d06f873775515a4dc56e99257a8d8205408cd145aabc6588cb0fccdda1b2bec5275d975ccb7f8f79ef513af46519688f1b6ec78e5b8cf71c751bb26ef1a8252c601b1a12479f8c7bf81007a72f2ddba3da0b3abaec7148aeb0d5194a0b1a047e3274e5137b0d1df3)))))
(br 153
(pk 5 18 0x154b42f960ceb3700e5ecf0e94f24b4951069cf619a9ad2fe0433f7017ff05b958eb7)
(br 157
(pk 8 27 0x36a909df87fc7d77155790d4f1e928177ed3118695f864ef8c91810d55eff433d8a487461196fe5bafd92b89bd1525328b8b40925b95467af092ff7823ca18688fac0685f0bfc571c277631f856986d0ee21d4943450d7fd685dd5c12590dd63d6ab2dfeded5ad33507ad52f44a8e926cb89ec3263d8a169b86a3a92343e3ff2d7ea3b7057fbb25ed0e2a259e87469778ab05fa4c1039e20dfe13cb1bbd87a849b41a2b327fe19c27e33f2dc50e2bd6479687f1c70ff8b50e523ddd33d8e21eeabdbce16ef9f3)
(br 163
(pk 9 29 0x17641ebb4dbcb5bcafc6d1b9208ea53fabbbc2c9e719e43fc6dad2e0d478d83abcca263d991e544312d069c515219afc8f01877cc5a6f148e5a9e6377b0268679ef63bbfcdbfac1a437a8aabf75c064637bcb0f51e1bc24f6538b30890d280b9da2d5a8b6747bec1aec43bf6794e46d3af10c4c80cd57682d37ec2d11af67f9afd5447a2ce8c8279bf682064b91f8d7e3dcbc6a6d0f40a07e6996cc72c64aaf4bca6773ae166834ed3353cc6c7acf16747ee9cc985982d9ed31ecd73cc0f5dcdf14f04d3f3ff14f939d699195905ee94f4f0f69dcdf0b24ba0ec586bfe115e221e6669b32c2a5f8dc43a0881a1c969cf33f12e2cb4cc66d5dbcda64ba6ccb0a97b8f58166c71f086c70bb34ecf16a5e5b2945c3a1d436a78a8e5a86605521d491931692e8702cbdb35510cfac568ce2eb10c2844f67991edee22a288e4f4eb798b6904dc4ded9d5aa86b84524ed7902e2cc46792de5)
(br 206
(pk 0 0 0x0)
(br 126
(pk 5 19 0xa72c55fee6f714db4ce5dd658be4143159a5cf7eb088fd022a6ac7)
(br 86
(pk 5 21 0x31fdcbda6ca78119a9e0fb529f4cb157cdaeb837fe2fbac542235431fb3d69)
(br 111
(pk 8 29 0x1550319e67ac7ce5e288745a522afdf0dba37b2db4dea25cbf63d5550c890357c165b414c8755f5228119f9b066fa1dca44899494f86bd7b9da2daf208f5122d51d4f7ec977582c061f391ef86afaf5ba033709de5b1bafd5f130f6810d70d9783f830e85b9e0d83463d28ca251a94ee7e2dabc5ac3b489ddfe311f8d4dbf64ba045f448f5dc8b40679c38ab95693950cb10f82d51)
(pk 9 26 0xf97e6fe19038e4a19d0375a08dfff1550eaa22bee41cb7ac786b3dee01f58280bc7c5fc08d38e4795204f6521a537690dee3c3e2cd5f638991f0e2a1460a04cc1116b2edc5fac47b19a6c5544d690f94a0aa8a1d4e21d8f2c3a31c3a9d772d3889933d70b60948dc1d46805f88539d77ebc19397a1dbbf842dc343ad7d3e18f7cc6f78ea38aa3d7e6d17c461b53c7a5555fe5019f985b363d679c2162f87f19caaf5229289e77e02f191bde8c542bcb1e15642cbb5e8d7e72c5c7b25dee3953c56095f69639f96ef74157c54b1088fe770acc398f7e63e18373bbae08a0d1ce13f0469c05fb115f3077ebf0ea887eda6f8c732ebbc3277af4d745d0eeb84455caa7f7162e21fa9dbebf1be7b05bac545f088f8e10db062ffb9be111fd7c61abe58a9f1b621117d0eeb0f7c3c63fe5154eee20b30e282da4e53d12fe1ffab05fef6af75f1ca414527e11a34bc5f15758f7a32331dee06205c2a78e5168ca3f7155b8bf053b9ca0b6902e9c7ba6dd01b1f8e868f7cdee3905addd94561a7702c5138f0cc63e4bf2b3c3a0af3b4bfd7add43)))))))))
(br 175
(br 158
(pk 9 34 0x44a2f6aa44b628984fb3b4545ae23d1ca2b18f7db5a4a5e1dfa711c07a5e2cd83386be6fbd547025fed32510eb31e708091feeab3ac0239166afbdc5414d7c80646491a00fc8be2a008dc702ab3fa017d8f57d8d5e26ff42f0a91cbac466d1e8be979961d1eda96235430d5b40aeb13af98d4fc0cc6526b2202d1ca8dfad0ae387ee1798046f5c10c2e0d9e7d8b43a3d797fa4a28d4ccebe31510c6827ee708bef7c704c8602fd33a810286ac1ef658abc8ef431aff8ce9852f025c5027d94f02f3ed362ff58b46b563d22b7c21d6e310cfdeefd3558c04eb929b4534ea7abe4ebfd2f57f0806e171212d98be014ca282a0648e4fd3700c016f8667a2d57bfc5f30a5f8e2aa647853ad0a206d52d96286370098514462ac70df718fe12ac7ef71931ebd458344bc98459804ef9abb3021fcbc3794c716a6d1e53daa5e1a237fbf403ebbf)
(br 178
(pk 8 31 0x29148668ff7106f33affad31df0b204e5694fa47845f1e8c4d3033fe12978871e60c0397e7b7d2d33e3d2586f99bf9df57c533f30e041ca992d474fbaeac9dfe153cebf9bc8234e03c6d539835325d8b65a454ffd3cdc376bd3f42c3f23e3028da4418e5223dc64b4bde4169f3fbcd329b53da623bf514a7ac3cf871c7aeb1a29d4c864abd05aec9df94fe2d286f7c33075f14f16e2f223b4ca5d6812a14de66d05ad54ef92e15a61121bad86317e96972bad022f82c0c35a82384c7fc27b0d7f53bb95147b638688ef2d3bf0223f26e5764a3d709e7ddfa634b8593f9698a72cc99bd52f36448e3523105df595265c55f883711ec7867361e8d3501)
(pk 9 31 0x17ec69dd3ec3350151e91659bd6962e7702369454bcff5a7ccc2793f2d3d608919bcfe056b5a7fab7aef730cfdd51c88353d6914f9bd4da19df740f0895c270f778456935106813f8093bb85aa4a2a4337a04026a7a08666afda4023fb52b486afbfc2af40bc26ca2df95a6f7eb0eba7e8d0fcfe0f7ad12979ffcd8dc5ea0a2fa04553baba39579b71c089150c466d618835ee35f8da141699713cc863f37aba99256a9e87eb4b51aff8873b90917d02c77b8182b5a7b00cd53bcf95a10f18197f1e7597cbfaf98e9e63f7257e9d7e6fbe5fcc8fc218fcdb5b3621b6e52e777809bd8a29f525755a47a9009fffc6f6953dba978b4fe929965b7d3beafbf5fee2f37b8fcde4a2fbbbe7712e3f63e10cd1ee29916a6d5a117e8fc13b48234f10cf4b4cf887f7dad76a92e0a4ae1390daa792c521b7b1fbcc3ddad5d25c5f579852f5f9fc62ff0f5c3023f8e9c3258f1c3073be3612c58f5777df5f92bbbdd6543b429bea9e36f9abd6903008154b0cfee16aa74ee5)))
(br 185
(br 162
(br 123
(pk 8 25 0x51c57f40ba7d5a3eefcfdff21b75e4385bbaa348fe175c553ba4536872f796239093eeac86f2df6994c28f3a31fe94d36d3794f97c23876a988cdf8f1dadd25aefc91e147ca7c476e6eb0b4c43a714dbd02375179f6d3ab30a9d55017bc96632670a04745579d8a63f3017565ca03cb137db3aaf8aaacfb452194de4fd7a10c07becab6fa8e11ece887762cc0b9841dff0cd8d1f4e395e91fe4de19a2fd917262c7604349b9781da75eaac86ec8cc21c7bed226f8a1f67f8ea25771ed3709bd36ad1c8ab7fc78d166afbca9d17ea94e6fabe9797b12bdd3e61537288d7ed3798dff3ba794bdd940957f)
(pk 8 27 0x2a2d9ddfbf34521aaaa79fe4ba7ccc3dfb8348c94abbf0059dd72ec8771a1cde8a5365bf957a6f20d812f61f9efc23fb75a6afaec17e62d1c39f56708a3221c8726661123c2fe2a9dc1631094cfca046ce13c99b7cab37556ff4fafde6eef3316b18a9866198d212f20bc63e1230694c4661168c454febde388fc62b5aae9b59c27b0aa2e1a91449bcbdbfaba3f99b4de5024b36659ba9dcaadcda8aad4daba89298b5e7542d1ec662329bf5025ed5d659b86fb1f194cbe56897f2a7699378d149deb2313fcfc51308dd3e8112e3d463da90199fc6e1d7ec6c6d18fbf097e4b6fa048a84cd9679b6f4bf2325c8f7ecf94f19498d0c16f325b4969185fc7f9dc1471d58bbe11d14eb263ad319b97e525f710ce048f4a56eab4c470d01))
(br 158
(br 123
(pk 8 28 0xdb98f6a93e274787e11a911dfac9b5ca53a9afd4f06d5864fdcf73129d56947ed394d3eab53d1e6f9187f5e408fb5f079c9369296cc3fa35ee2d3ed4f298fc44b107f1fe469ffa3d3fb33dc8e790b54ef3e62a6fd68fd3f7fd831aa7a44da2af22d72a4b4d5a72250d2ac94b145dfb1f4b63156f080915e55a862adfa8ef73a39364ab9b53c1fc1f5a9f57c9f1127c68866257918acd78223486a393ee521b6bfc3641716707f99fb41e027e87d7f9be237e8e50e33a5de6d00aae9c3f5311d5f18ab53ee5e1102bdf0b261e15393abb0d53c7ebf57c861118bcfdf1879f9299be21c7d78e4965835dc95544aa8c5fe3ff1b4f846d1f86bfe7c4329ac4afab03)
(pk 8 31 0xddb58a66d153e296d1cd68c416ff43bae9111962614bdc2030271e2996ab4e6f6f2860679523cffc12313cc69e46754e161fb94a60b810ce7f18a4913fd307b1e63f271612c45a05e813690da665889e6a69f2f631c703ff370b4c0efca78067f56b705599a9eaf8c9b9d0d09aedd72530e3bfd0ef35ff08fcbd94fb9ee3379fe8be56bf4adf30115e04a28f6d54ff9803c24a311c8be066038c72a7bf51522bf69928f6ebd5bdc17690a2658d05aadfaf2815dc62b495))
(br 137
(pk 6 27 0x19bae0a2ac7f35dc34064e8fc231b40aada6bd659565ee0f7abe1fd0b2ae7d6921b74473f6be4fdf95b5d)
(br 182
(pk 9 32 0xad1faee315753e4ba91369f3f8093f43a4677575e47555379524ee36bd2ba462ee9b25cbbd4dceda43fd6dd82dee425578caec086d53e11df2e4624baee2f94b66891caf4333afe7fe0b16cee1d02b163aa2e7faef659277915a596f7c6d34092fe89770b54944624787cc1602186dd3e012bca8d39d3683904e4f0bcd764bff25c95aa2557a0f189e7c23cdb5bc475a70af644e768e069b25efe3f31e6bbcce817b0602089e6873e00647ae00c09e6ba21d5d73a910daee4ae175fcc0c9b3afdcbf8e74e764f9948be871893ad98b31caf5836e92ed51f514bd8b406d32192a7e771bf5618d0d152f3f8ad6a7757c1d3e86c4ee7d4d8fd5a11f355897fd11929375d2ac05a634d5f56a780c46ff13affc23843fafc6ad25e754c01b6aee4505aa692cea1b06ca2ee4675d748e343af7843e809c3a603c3472ae8c7de09961b785fb25a1dba664a57d5b1609de1f755af4867e2314d3bf992ebb13bdefaba3117c7ffed351c1691150dc7)
(pk 8 37 0xfc8f1972774338628f49dd2c8336310ccfc720a11f067efd8e5baaf364da3101b846d1ebc8be3151c7fee36ffe30c1e33f7f8c466a54c7fa5abcdf70fe8f7835f1046d2c59725365ba396faa6790ae101a5c14dbe1fd7c9dd0cbdb2e231ebc8669619a5d222b8e1f92d3b8d14ca5d77963b75be9df565c2039f0fef452079ff76318473f04077e21d3c11d4dee0a1a03d7a03d31c2af386be315301e3d25adc9717d36639fcfd4f698c7048ebb5f8688c54a53bf28a65203b48541a470b11f8d056e812da480f7b8df97bf4539e417f7107dc75f18e8e833b91e9437e09185ba060bdc9b918a994b892a7748a3fcb4c2c8688e035611575e6ad)))))
(br 180
(br 158
(pk 9 24 0xa78353cefabebb72d5131d02330d34c0f1cd403c19849fff9e6472c46aeb9885301fdaaa23d5514ca26ba2155f30a63a50c70d013edc426eb93aa753c725b61f7183689df07562a3a0423bdd5854d42c6c7cefc0a60c6ac2cf8f2545155f37ed26b4032c4d4957ef70582bcd26d2412258ccdc55f2d8bed54908717d5f1cea9555596da8d089138f7117d245429e76e38d69a985fb52018be09b555da46a0381156078e4085b1ad42ebc3be5f129831c89c5ed11196e082e28aa25c428bec145818980409f9ab5eed182455289716d66631e0e0f1ca3d7e5b75dee2a01c6b4826a4ab2fb5495c5722ae29c4cc6ba0499008f7ac130a7075ae21aed50a0f6b515aa012da0f6403cf01d49d57aad7e3485c1a2f67972397588d044718b50021b2982847cc72d3006adee5fe8b5583758ae3f9)
(br 162
(pk 9 31 0x3ecb1259bd8682aaa98de463f166d88c9a9de62984540b8a6298a612cbe515a42fb08e4daef8c20b8fd961fb1ca8728bfb12ead5526aa14de261a0d6a0e435b5aacc2b48be8f6e9f6aaae404dbcdf2c5bd94de4158e615560f1a696b487e158c1b4ec76ebc8d7017891bf3c4b290be25bfd0e9b1df45c474dbffd462a9817448418b6abe47e6120c5e3d8ff0ad42f8f6b498414d48aa7740503391a953fc6855bacb02e77c7b308e4d435bc1b9ec7d514f8af4308563f7b1c86b8c38c3917c68e88f612e507b19aafd126eb7c0853c66c47dc784cf5da712a6a7977b0d7645db4bead1d0bf02a38a736910c99cc131b086d61ab474f623cf6363ec47bedbda2eb705408cc76d229b3af5904a8060752fa05babb82d88f6de0fc77dba58aed7a232f8a67db7e09842f9ec14eb810d8fbc6018cd376945e2851035d4c3ab9a73acbf298fe08b302ea732e2f00ed3d9007368741edec729117d1e2aeb12d7a39154a63f53ad168bc0ba05725a5df6e9af90fc8731c7b548bd602910d828ae38de43b68aa65d4ee5638a8d7f)
(br 178
(pk 8 26 0x20f4058613714d8f65233414eeebf98c38f1d78b04664b80fc846f314e180d7b027724b88ef2d46592e023d88c066a1660f94f272f98741654f37963a7751e7cf33ce7c2b4c0370475f7d766af2471892e03af27772abdd9699a8f76923c06275f1eec937dcc1351c92adc4d8fde705d6a39b55efe03bdca5fdf1978a6345010044bee71c0325852bf0c036316d7263b72bd2eff76426e33b8220138a2907572c58b1cd7409a82bff0660caf65c4beca29ef877e0b07e49aef245c5ce58ce88cb582b6e48f7db89e896f263af5220a2ff27d844f383277dd678c77f9258b893b9e628ab8ef6765aabf9328e7ef0cd97598c0c7e4b2579896026b69115ab83145b157dc4b6cf409ab7524feafe553)
(pk 9 30 0x8201258fa3935579067c149fc730ccc066ce3aeef2c19bd04d4fe3f5fb4c9dc6770cc769157b82c14064b8e5fb5785ca1c28d5e445e1419e3f38343a3cafbaa631ec0bd05f7cb31f482df309178d3cb1f9899e4f41eb59b5726b55308c98faf235c0305635a57e3a5f97696631d7f3ca3cd5821aeb1ec500f88548782529dd16489721dabc8f57e0aec8073b8f6b4bac7d6fad18cd423e7d701d1ed8d1fe6f23dad61a486936407693be5a4e4ad0b75e7c367f9fc6682d66309f4ff6f06bb77a25c4f27a0269de158e8f144fe810c3778b9d4892a285d177137e0c0fadeef97efeb9306f2af0d16554fead61141edec0bb8bb2fa2cc1a9e3d711fca24778e4b3a01b0dfeb7638047e63799ddaa43c12d2036f31829527720fc1a0983c6d53d3933fc7a4babf0605dd628b498ff69416ae317830e7525b2dfeb73547a0454517c198d8e615a4d62f3067d3cae48bdfdc6d161b7fc82ad8bd6aa6c706259664163af1fdbe41afb89bbc09944dee2ab5cdfd6622f7f2cec918d5b058e8a28b551ee253d84556920a906712d4b7f712cf4754c6380b0ef69cbb23))))
(br 162
(br 178
(pk 8 27 0xa2ed375f71e8b8b628fda604bbf5382b7577c2678e147888feb4143a6c0c0a5f151c251c65a48aa76994e5a3f6eb7b71e1678a80e5e16914e5babb4c9b5865a035650e6697a6cc71e9ddaa0ef9e72f75d37c2c62fc55200f58ef8bf04cb2a17c28fc0fc2cbf3fc9ba6ecbced6a359999c24be9c7e6d7947e30cf7b6abac234be0862d40ab4f648bcafe1ab063da6391fcbe7730e41333d45629dc14a4545ae23a70897e34ee2d3577c3a7ffd)
(br 182
(pk 8 24 0xef88cb5c72514b351b877efdbc99e3bc7b76463fd03cfdb26a33cdee85dc58e20fe99ac99a94f08330e82e64de43bfe66d299bc309452f764c459d2d46c983a6f45e2d705dfc57e2f16b0d553f429c28294b556182d849286c256cf982dd8b4b86edfb638288c079fd9d4517b9da9705be682eb8fd0b9da8f61d69c77aec231d478b3a372563b19728a288914da3c3b8c0633351ec6e5c9da36e22d0bf7f157bb1c5fab5d7af2821bf26de29b0c7f9788c7b56b7cf314403eed55dd)
(pk 9 30 0x169bb052eeb59716b85105d9b91d44b31b72c6dcf9bbe70b78a6b137c532edffdcf729cee798cbbcdd9be4fece8b5cb103ccb21b019623f1664a014eeadeb89ddb5d7fd8a64675b1c28e33f9aa77c311786e5e70969e4237fb511557697635c8bc778c78a511fdf7ca0df2d74d8aea9a82b1b8ef3ec9f167555e4c1eda804b761cee37819b9d73546fc986d8d9b90b1d882e713f4d8fef376979f77e1aab3a6f8f39f1db86cb9c26f82e2abca1bddd7c70c500cee43efb9f2d3829b43a774bdfd17058291829be6111d964a0b6facf4c8c53ebb8be9dc13b7e67e5878e452d1f60b520a2fe0a136a277c705bf6d3256eaee048f66f5a446768b4266a0a541d7e6fdfd2263867e44d363f85438ff2f3b47f0a28233054da1c97e62a773f497bfb1d36523d82ad2549dcb7188f5a5e5f63f6ea0f4493b969a8a829dae2fd37d5b5c8947a29bec9b8ef07bc3a09acbd7e3337a0f1a95277277316ea2eb96997f1eff7631a093be3b4c14c25288eeb7fec85db532647f09fda611d5137bd)))
(br 178
(pk 9 31 0x7b1ef3460b3691e0a0601c938629fd6e7901b53aecb2387d57e99c34e2ecd4f6960efb50a92fd489fd14ce98ed3e67ea64a8fd41c66c92ed996e15c483e4b480da807d63afe7a62f87b412a7e99a28affead2fe05f7e08fe62a7f2d35fcabfc6fd88ee2bd3b5471888d835d92e05adc5f18f902f5472d3415a4947d01a2b967702d7e78c942ca2e4ba6c4770b4cd404f270e336836014b25699beebb940bc9717c14d53ba900143adf198ca38757cc67be13fa77f311c49c7d728c29bee5698178be2b8e639fb04fe9ddca6f80cf323abfee3f209fdee2f97eda31147b1af1f9e647b50367b89e5fbd60b5abced2af9043ffd7bab24702bdd5f3548845d741520ea7f23c294b062fa48f462418bca412ac79f07a58aecfee3e605e2f9be75d3bda4542fb53cf953e23d07853e63e7b88f54ef272da4cf1b4ee2fbacd457dc23a0b1cfc8f63badb4ac86c7e6a13729febc013511c3)
(br 192
(pk 8 34 0x518c5366d274b7e6fd8fa3f6cc7241519b4a63f2305bddaa6a356785075da82d4736f9d19ec4f854ef6928d2e92e5250234f8e55f608fd97e4b1758f60a554deb482dcb1457fe9b47e96ae8666a5348a8e6d630c9bae2ceb7d3698c1728c97fd94c14d69d831fb96b44ef8cef8bb8b5e6df52fc75f8631f9bdf745a68c999dc0400774ac91a77f3251fbdc7d05bc82a7dcb8e11f4fe6589b4af4e92794c2fd92e79cf98e531e8bebb9182c9405b536984c72f251fda4af3e84cc56cca60a79a563a9e8ca3ad678be79da7c93f836e816aa97705a5abaf703318db5a0129a3c3dfe93be1b1cc3dd416f80bfdbd)
(br 152
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 182
(br 167
(pk 7 20 0x13bb74f3c29dff402aee360ce157ad282a647c1e2a4ee1cc17f00497eb1fd6915578a4dd7641394aad0ff0754fd0d92bad1e82aeaecad53df4ad6d384f63871897331baf7c33b4b55329dc99eb1500af6fc923d2fe28fc5f37b8b4c72ae8ae387f8f56b5)
(pk 9 37 0x37d034ee3bc980f5f8abacaaaec51f3af456cc59b06fd8e47b20bdc55b317c722cdd63d9898ed202548078e05eeb9be3e8fc391e6bc7d6ef09dae22a35eb6dc8666dc71f949fad98a94b1afc7f3b8c7fa5acc607aed691b0e177c078294914cd7736a6c8bc15d161dfe163edc9a8af05c078dcce95531d7d765936a9557ec6fb139335fd1aa0a99d57afe63fa306c416bc17a375d76b5557c9685dba9dcef85de20d7f05470517c9b4117c72d59dc548feb1b1821b5dd4717c55d66b4637fd368367d37c0bd692303da772aac693fa031f4961d233ccc42c0b75f4c18f982eba3acdde118abbe62d713797eeb5743a99bf5362f9a8d6d257549baa6c180801c73501b0605dba82e11faba97104a7e61ec0c020a00e38a72d5d17c0bc83fa6f8fd3b8aa5277008171de8026300829d7e14ee0314f59d7827f0b47a94c616fd88fe1410eb5277eabe657c2e0b66c026d29a7742e36b575c8c2cc7bae814179be3fad))
(pk 0 0 0x0)))))))))))
(br 105
(br 175
(br 143
(pk 7 35 0x3d3f5977b407bcd755d9e679feb7d5a5222f9be3119aba2b66391fff8a7355ec73094e82c0b8def4e53ee92536ac9a860c74ea6d2d31e8682eb4a755c78fb56bf8a4c7697be19e6434d4229aad87e43d37aaf94e59f10deeff569bd1e471e79434ff7e634dbd)
(br 133
(pk 6 32 0x7ffea7ded21909d38dba3b28c8e61088327aa7f3065fb2212e8cccddeef31aac7b7df21d78f3c60923bcfd3911afc6a682d7aaebca04fee5)
(br 106
(pk 5 15 0x568d11ca6fd496372b2d3794a0eb53e23bddfabd0d72ed43d94dd6cbe92f5f68a4af3)
(br 119
(br 109
(pk 7 19 0x9f7e853e5d3e6c33cc88175a62d22a78257705cd6a19d32204abeacbcdcbbf5a81656a94fb0eba27eba23de886a34556bf52f168c9fa7eef5d2dd4d55bcc439fb4815fa04887561dcc8be9f533cc474faacab533cb50f64493cb8dd46492d3cd745f146a717949d21af55f191f90a6b16a3bef88d5a371513cfa5bd922762f8d)
(pk 9 42 0x20fbab55acc2d69ade03dbda5e0dcd18a7658cffa5efbe91679df1dabee9f3579bec1a836989668de8486ab4faee064dee91df992ab4852f238df86491df2e1e74ffe25e5d869aaded72488632ac8cdd917dd3466990d9697a3bdbd94619611a1e866141bfaf2813557569c5849430a334d8be2d74984de6a4a3b3cf2d02f2b4ee9e653a78865cbf5419cbf93cc95749502b48cd96167720b7d8fd92f2289fa23dd5d2436f61d30a8c845ab4a054834a62d3ed2f253a42c20ff4c242f506f2815a466cb393fef44d269fababb4f8579b3d56a3168a27db975eaee615a503ca218f2ab4d7ed4d76949b477df2172e91198121ef99bda61eb16ddd986ab5862988ed9b163336472d514d0ffc611980eeae5a18c935473e3786522ad6cd3efb1e54d743917c8c9b7a790a4d0b02ca792a188757690f4844756a7c7dd1b975ef2c52487b964d2d1d90ab44bcb9268ccb5666a5a47b17a285f491a3e8b6f0a7344b46fb26d757ae537))
(pk 8 35 0x61bfcfddea7cc6b955bd5a6f3257e82ce21df47bb5364b65a668c13928bc2253cbdba47a6d32438d9fe6679d932ff47f2e3514ab21b491f5a51bddfaf3f2a40cf1aeb5a9f5755f72e239852f75a8eee18d697fb4d46a57530a5f5aab255753f34634305bf46f7e2318e9d7e715a6692c7efd57cf3cb947a35301569ad254fabeab72efd7d98632765bc7a3da04a30c346131ea19bdfe3b618e4364282d1f5a2ac2a98ed678d08fd6e5dca5a5e6e5374f9feb4de9a7fa5efbb5)))))
(br 185
(br 143
(pk 8 27 0x32da31e4e8faaf90aaf1c8314ae41d98e524147aaf397cc16ff3cc7dc786d4e3d5ba4a0cd3cd68dc45fa21ed68dc864223e32fcc73f6927d5e56ab95e36e511c695a23a9065d5bfdcec528b57c8e18749e31514d811ff5ca1c629a39199fe43ad3499b8d14b1e634d01e879f12bfa984af3bb2efdc9d0894d8c059e6612a52d38666e7f633ec3a4dbd1df0e93a527bdeb2ed1ff1e74ea3517b93b5e2591c3d2f54e3f2525ffd59d26f1ca3d0e494b04c6c74daf9e683e4f2bdbffd)
(br 119
(pk 9 22 0x1489d3fe8d26f9346d28136748cf68a7f6dc335c9767e89e58ff4a9fab3da103ed0b08a54b06a6b4cf44a1186d4ffd821f809d14f84f344b691e9fa4681793b04696860db456911f5c1eecc362317c5443da7a09978d4c1a6f1babe42f6abcc2f20f72c2c279f3fe048641532523816ba29e5294ab2fa4adc6e2a2c64be0d1a9c6b9705aeeaf9298dff765ba17b405ded16cfb740ddbb1e89e46e137d9faff7b577456e909e93f3417ba7fd82255327d9686a309d9f0565b547a4a63d17b534a6435193f98f34de372e0b1386d836981993fe3d3cc9f27433ff547982c4eec2e49da29452436ab4473040b3734d346e4204b970588ce91ef984fa2331ca0a48d33cfb13e4357436d9def9e877526f2195794cff1184436e5da2941982de7929a3ad)
(br 141
(pk 0 0 0x0)
(br 123
(pk 8 25 0x79956a6d13f90cd9574c626851d18af248fec7af4a7bfd477e7f365d79f74c8c57ed7eaf0da5eff45cfcdeb72ae043268bfb090fe8652b923b66219c8a6f21d4fe421957b18121b43d6852473cc9f53c611c6d4f6cc7377345288c57cada77f3cc7e79d4ebfb23e8c4d8fc1af4798c8d91721bf623239e7ee2b7cebc0c9fd584ed19be7c1bb73cd284b3fd2bcc4b4f241377c4bee04e7ef47fd12b31bfb26ffe8d17ba256c51e90aacc61b349469e5)
(br 137
(pk 4 8 0xb65addfa81255dccc333f)
(br 161
(pk 4 10 0x26e6bfd170eaa4de1b2543d6547)
(pk 9 28 0x679fb1931d1c84199f6b3123ffcb9231e72f771419cb89ba644de7109d6409f1fd22e33fb746b330f2ed13b3ffda6b3ae93b58f3a877dd974d1b1977ebb75eda3813911d827477e9fb8edc9d0e489cbf4a1c11e228ffff4fdc6cf3b947c93f8a7fd30b78a7fd72eed7055d84cfc3ff9768d390a49de384e378a327e2e9491334fda13dba1d77891bb7e83763f2e7f67ff97685ed21b77865cde4377cfebb49698df9f34cb32c9cfe6efe50e2ef87d53962afbb49ded1d93f34851e19378df0e92cf48b74f5e6b2c1aed8dfe978b4c2048a8bb5c3aa8e9b0d8a441f220a05ac89676ea8d6126a8ee6cc58ce8e2d0e936fb1773ed98e4fb0eb2c5ac24b9c65643a614d9a49c4a9f3104c5f409b2ccdbcd13da7e397a37fa4b3cde34afc617b3f310be8c959612396318ba47efe378fcf479abc68a67c270b3fcecd54372945829d2fe349bde62e87576b4378a38a56e88ec9c6f7f6798b923d0fe3d7157bda76f9b75a26e1be33cd225deaf3798e7e3268d7c5193ab3d540cd1fb9ba658fdd346d1549adc462fa0f422b38f341fd6a187e47347f4e26f1ec38d558371d9fd834955908bef71fa1c6f2866957b7e81)))))))
(br 190
(br 163
(pk 9 27 0x26d86bab498e4f2ae45f3494bcde3d758f665c14a79c6418f14cee47a778704d8d737a2998f6eb48a3c623f1ea1d2b1da4326313b514599d50dbbca1d8dfe6340d2bb18a6be48a71e8b36f6ecfeced50697a4477e476b521cb4c63bd115cd73ca71d6e8a79720a6b3dd90e8c9e7960f03241ff612371e9fa6dbdb95460b2195ca325939fb416589fcc8219612de23f45b17137d9e3d359ab962946a27af032340b6b7e41ae9ff3b925cbb16914db097595ca55d0c8122372b3dfb578e5e60b35f210dada47bd521d2f0d0c83706dec6fcd22f5abd960b0654914f635374ee1e8dc9dd4b4c9dc2d16d249410d4d87aae529dd291e6f49f279e59937b02e6a4816de13df8b9a309eee1e89eb2e213998ae7e35af15e5e1387aff6f6a88d5e79d197fcb8d73d246934663fe5086d58b02687cacf72ed1f22770b21e31aa869de3c2b9f8c98490d8ed210cceba2e479bb49c5a9dd2f72937cafd5d65a3d694a06899e55c2fa47f287476b4a77522d2b93d85)
(br 167
(pk 8 27 0x711d9bc7b1e83a793b678f516acf3242bab95f938f6943d89e3c27d511fcbc110c8c3d41267199616eb0ee0472232ad72d31ec4e55c78dc8f8d6e82bf5d4660c968f486d9a443a5ea5e5f1c8478f1db3daa8137816464b079ee1ea9d0cfdabdd6d511ad2ff0b10c9dab1c52c58fc5325d92acdd6ef65c12bf187f4e3fe4b7c23918abba9bddc97c6e1123cf497941e8bfd4ebd6a579ec921957aad5c6f17ed754769e8449c6f411bc8232ab9263cf7b47637793904be74a65a8467be5c69a2631b578476ab4cee13292afe46e6f11d36e28a8f2dd29d6662ba92d33b843c637af24b1d59e7547bb51ac741e5)
(br 162
(pk 8 32 0x4ec69a07ffeae6a0b4d633af47e679d1dee1d957d28a0de75834cb89090e8b496fc25579b0146f118d0db1874476a7b1af583662ccfec9fb1a8c278e37b884d361faba9e2d0e8c86e275bb06917ec7b63afe0413a57ed221b7988ed22bad2748ec9c4686379da5741fe6cf31c6d526236351b8aac690d3213996ae95d665c08f6b486edf2acb484998b70ef1abf907b6f2dd2a5eaa2330cb8b1c36f779bd2778edd2978aee9194089dc46e2d7ba91a834f70e5f8dd179438bb57a8772e3569631ec3f336782b963c3f2575d7aff5fab5b8b944279d3746addb31c9e60465f92f8de1b346ef9b50d9e91922e30ec13cb890d4ed57b9e6c77e5bc79a8d468f3ff79168c436b4b796e471288f0677)
(pk 9 35 0x4e169a335588c450a814bc6ea326cda8371489bc0a2be31d0763c2735258897e1174b18f4d73ccf71eb33c768f635263bae0d1ed19abb40c9dcc791f372cdde6f15cf502a7921ad1968d47ab705b624e8b43653ba1724737bfdba05da6a7189ec098d33f3016aec611dfda4ba805e8c77d341699e2c1b743a2d27492eade81795a41a1486dd4d502271b82d4fa310c4dba79d3ab84f8e18c9c27ee507a657ec737b7415691ef9c79e676123c49d9e6632da63155b06c25fb0254f37d4753b53d98ecb0cfb4afbd3f0bf23d75c629d8bad463f1d9a8511d9bc9d9e37ccf31963465023b3562ded570ae174f06a500b57f3f2bd1ef97351ade34b624eaf49525bae5c16230c91c72c69b08bad4ea78dd6921a696e6a9dee34681791994c3865e3a9d76ff4bdc47a9a24b3c7ae2374bc6d186ef1b84f99fe946b5e871ec46a7a05e47fee0d9141a4a166473b5b179749721d6ef25e5a61284834f48fa3f3578347eaf9a7fb51c834adde45a29190d72ef921d3978a3d0f5a957832e42d995ee30672e08ae25138ce8f940d6b3b819c75d))))
(br 143
(pk 8 23 0x532b66b94d26bff345291be4814a623b44d4adbf2e7c8c3cb43a9e095a829a723a4fb67a83309bd5eafe5afda268c3a69731e3cd6a7caf6922f1d71463cf42e67cbbd17b097ee4926bd564de52926db9174586dec1623e327da2e57f9a369bd1488e3d35197af2e43d9aab3cc957cc47ad30daf5a307a65aa392500ad6b54e96dd3cfa5866ad7abeab71452911d2468d11960b1b11efc8a9609e1bcc7be4d19ac6ffc7)
(br 123
(br 109
(pk 7 22 0x17de4fdaade45f6b07a8d41a778cd6e8f0d4a3d216b0d65abf5e1ea7cb7539675966fbfd7623abe1983ceaaf356c3137491ef30bfe56e2af2f0ebcba8e86589c1efb0ddea6c3a0e4896d73d17c7ea3064a20ec78cd5eb7507320e525b36e88d5a1ae91f2993edd3148f1cef6748e51e2eb97243df2797996b1732217f7b30cf396fd16a9d541aeaded5efb1a2b9e5457f)
(pk 9 29 0xa71bc64d7332ecba4f27e53f9867865d43662ca664fe53f9c533ab51f67d71ad11ca7af85eebe47f98c847f705315a6f77991cd53462e3564d12972ab6195d4c1fae46492a5c7fc4d8f5bbf70e1f9bb5a23b0c8c197b4264b6988dee516795ca66f47f0fb3ff27fb797b17b66c3539e6b4a7194d265ab8e887f3d1ff2eba47b55d2e292874d118c56e6addcae81a32685f24e5996fb2b6685f6a334cbfa1c7dd184ce41ed68fc3d23a8c0bbc9df1c9e5efa2c35eabfca61b440bcd1453f1888de63d1fc375a110a7a30e57265a8235d3c91c87119c97bcaaf9f146d46ef24a3cf45f1c9bcfeeef748cabc935a56cd29d27061674df56ee935966b419fecb1cadc94fed337d5eddab2ac97dd7a4d3555af55f9f09357179df60cdea75ebcc67866aa8c5137e88dfbd9e66bd90f7948f378a2cbed15bf123d3628d1f6b71d))
(br 133
(pk 7 33 0x32c65aea6ef922723cf546471f586afa8357a9c76ef90efe9a1fcf957078b9cff323bcb75fee8e4bf0eabb1d9beaf5e817a8c2c8f331d77baeeaf57c355a38acaeb46948f2317dca3502f2a7abad1)
(br 119
(pk 9 29 0x29cc3913b1cab5bbe55f79a6d418b9e90f42957aa1effa8cfb1e5078e4eedc516c32e496ff3ec46afa8de7692b47734d5cf0b972f9658282d7aae82786ff0c6dcf32387bd2d52d341a8e493428ae5256e3302f9b7b6a8e8b951da2d9b2d4f1cb0c62a34d8f2b708f97e724acdd930b55418cc64ded2a04d5496f07a6f51847cd7aa757b3d345f1c8cda26112edda60b61b7b765ca3b7492ab468b907e0a1b37cc2811cae60f5e87a34470ef444d1bd21ed7c9b561fa0ff24d29e585174ab326da26f04eb5d3aa5d5963d5ba440bbccad1d7f82e8ce93a6ba239d35a9157d46cb4de326823d51da69ef2939a2658e49d4651da4a6ba94ea4559e8c8a724a30727e23a594d3e92fb28de63d6100bf9b45a4d328bc5f491cb0c27ff0511a7d284e25a5e52d2f22705cd147751c94d4e74e882c3a6937da4bfeb42730a2f09a65bd8ec5f1c8d146c30232d288ebd575860dad6a82a4b7c5)
(pk 9 32 0x16933795f83bc1446316a8a6d15fbfc231b3463c7d559be6172b2daa4e0daf88e4b14eb95ea3d6e2382dcacb2df45bc193d4d0a28a634d8bdba8f3f935bc3d17b7f450d99d63c46874c8d09df6538171ca3d9d5c476dd3f7b54f18b166111b1bc9be4e995a744539e45faa1dad3a50e0a044295bd2663cc6f106e78ef9e87b574626939e4331ba344187514691c88f96658a756a938a7a4c5c86cda646245edd3ec361151b779376930d6aac198fc9f0c7a94a779860c44848178fc7d333f83f33a7169339a4ef6f986b462afaac9a7a56ea88e813d8a3b486a7d56af8a7559ef23d1c9a2ffd62f863145fcefb74a0c747b5582cc7323fc7bfcc6761307788cbf6fb48bf74da4293f5f792b68c471ab47e62ef03b46b7e92b4e441a6b1a7ce99de5f85a6d0783a7665cc9960b6e92d5f6a97b7f13bfa7b274857f84cecba5968f1d86bb7938147b6ae78612a6a311f9bdc195185b0655a9c468fc35685cd6a644755cf986722b5bbe136ab068f05936b476dd1ec2b3cf3873d31a8d5a144f7943df58de871d88d1e23c9c46c7a2a387be6029ed6b946a93d1b3ca3eb1ad4ff3caeabfc69a7299632345f1ec9))))))))
(br 111
(pk 0 0 0x0)
(br 100
(br 185
(br 119
(br 117
(pk 8 25 0x21b75566a86f70346d56d6c60fdbf2f534b03ee3dbaf321a054d2d76b128c134bc1946d11931f58c2b69ef7695e9d95a58d46849251d1e4bfef363408a65b55d1a7c6476c7ab4163b79bfcacc9d09b750292963eaf4a3425b10cbc51e88c9449253688cb77c9d5d90daccab6fba5d9a314e5e0aaecd0eeff3a337b08cf902161f7b4cbc1a5ebd6eb976110dd2bb274e917d17158058d5d68864a25db7c13d660cd1af4530c8a72f40a8e48aacef4e63055eb7b05804474fb4466d9869d34717874e892f9f6eb978f519a22b17e2eed70cc750acab82f34d810b45fb510ce77574ad530fc02ae8750fbcd4f05ab4694d2f629c08cca245d03d91d81f8f07eb66c2b0ea2f702134bc28a7a9a8c020b4f8aa9b45d5d6d617d76bb660a1a6b71f9)
(pk 9 29 0x7a8d1a58b4aa9aa83bdaa0bfaa3209f556217cb328d84ab5b0ab0b21d1bdaeb8fac1cd24546510a66658ba4c3179b594769316c254980497077ab2e5dbaaeb3abfded68c09476a3362ef65a6c8633a736b5a5c228c92efcc1604b064ef6a6aac8f53709091721d18d3532b4043242a31f82c13d9a2e6605a126d614c71f0aa05d587ed279934a6866f1fff8dae8dd74d144de1356c88035d28de73e238470023f1ec74d032860bff055741f614f97cf455a48b484b63af36aa2f56a7d2f37bcc15e9e6bd10bcd98bea2e392d35736d261696e445b40c13ca12d25f1c3467980b44d1ab3ced2ae8be5302d591f3cffc0bbd15747238a6ff8396574a70174a44144278447298129f29f56792fa0ad27b8c3d1983da7015eb97370ad137b485349c32a311d2522c74f8ab27008f45d687d3e6b5fcda66f6bbc1bcaacead9ba49f6b45ccc720f63c090d874b6612fa5e518ae0401eb85f2192f2337bce0a771d8d))
(br 117
(br 143
(pk 6 23 0x53cb6d6dec36c59f6c6ff3c82fc123db8a60914fccf2c21108fee336987db310eb5ca198083f690d)
(pk 9 31 0x9fa38ed1f1db741fe5d179fbcb205291ea70f8dd17b971d90dbb964816d26889cb945ddcdde517b7b497764d51c923c4e661d86719ca0d4b565ed1d86c598271b47067e6221db7ca3ac40249c2c25cffc87f4f1c465e4ebd392e6cff69d4f31ba64d9ed3f5334443e647822369cdf79167405e1651cb302cdb4d7734923092c9cd353212e2589d3e5ba864d2c5837edaa6f984c7e47d5dad06c2705e0c9f98aaca71e6f7715d8fa931e2d3ce9e8caab74471b52e518f8db7a12f9db88f4b7ec3e23bdc164a9b62c36acab1387ed223eee5e47bcb75e66fb9d1f57a33088dd620b4c29782d6fa2f328c7e04ad0f9b4a3f37d83ef3bb8be0f897258bf56f753157464bab466fdb0632198b4222fb16b77988e612138c04c1a1cfb1a4ad436317dee631a4c3aa5d4eac34eb5d771a4da356f6b757a42ff5691c5379db86b977d58f6ee485e6a9300bb2e22f985eeff0e8ccbd8755dc695ba8b007f647a5096de6cd5177d5a8c84a2c8f4afd88ec78b189e44dab534dbf6f33fd45c098b14e26d5518f651bee3cd1813177721b1adc633e56807664fb2c02d5568743aadc946c1))
(br 109
(pk 9 33 0xf2dac5a914d908022d4d9b50efd90e9cfeeb82bddfe79c5dcb88e9f1881219d68ec2d3d87c33c701b00a1dcbe623a7c7258dd86bc836bf024df6faa3a9ee51c8ecf3c7d11447a1c8f756053f8f66628fcedc9b344fc460487dfe0b2acccce98ee5058052f439856e1bee48985d2f37b96dca3f491e8773eff0fda4a709cb5e4a61b5bc262cbe3f8f56e0f4cd4c9219a9da443decc24bcaa5a509a236770a3f39b5bbdcc71a1dda43ec58f6ae8a2f3020b6e500d187cf70b1d963c2638cd69d121abae5c474fab45f5bb16849caf27fa187cf353574273c8dd693b9e4cc3d9fbfd8b5742c1f059ede5dfcae9e536a30529add84a4409f34ef0e798d14d0e3b2c5e4621f3cc2dcabbbdadde1013ee29da57a06ab70b66b737ded088be3f4da1d34f7eef3093aa6799192eae8c48400f930bda4b4d5f9fce769de643a22d3c984364eafd3546ae809f718909f472519c201f23d309fd5d21ac82621a991c4314d3bfe3f90fc35a79a44873e2de8de63de527c6df70779f65b55b948525ff7a30adc6c1)
(pk 9 39 0x1ce833a375c762a93a7ed54d21058e9bbd6e014b6ec1b976d65b0590a04763a315dcda394d69a441783b1ff9bda6fa6af556397fb977290c163623c054e1d83b4e3f29f2da7e65bb7c5bc7998d51d6ef005a31734f971a4ef73970cd4cbd8a702f70357484bca0801478fdcbf945e14c013f7b85921266a93397034886e4818f6f0ccdc76144745dfaa8b9b59edfce5d5abd4972804fb29abaf7111965bf08041a5e72c366665f138889d771d332c7eb73b472c25b8c23b1e4e32cdcff0223abaf72130e708fc9aa72b5fccc6e8108a3dc428660123e8ed229c0bb060ae5257b5ba7f189bef2431ff84335311c87010c9350939e6d2ab48bdd5d413d0031d1099add695eb947a4e5a067a26d7f1eb94cb913847e70fba990d3e2d408d231574470d51b8e3800a98d373a6d6eaee8b93bcd6e6f8dffe2dd114e4eab5a6078474c18f344e4460a03197a2e51ee39a2163d9bbcbaba1bb1701a2f1d82b44468f0ebf9ede5c848f6e35a9242a30d9b066063e21d7a0b27495ca0311d5a6100bfadc145a1121ad2421d9dc47c17fa7711d3ebd11a6b6b2dbca1c3e0a42e5c5a921d5182c32b48f61a5f))))
(br 180
(br 119
(br 117
(pk 8 25 0xcc4c1554d8620f2d8e48fa62cecb6e96f66ef01676687553cb69905bcc512ac9a30aa56ec88ff512f726497dd25b56b18ad5d0ea9f60ca234828fa425d97d87dd18558f377dd49b7a04ca6551fe88535a52c8f42525d91a45fd5097fdd909b623316b7ec31925b1554f28fcc43355d6300841e1a7c64798bbf061ae1d4d7ecc5c0d1ad2dd4faf58465c7a041d2b53dd95e88fd592fdd391e41ad11c140d733a5615c5c93766122ed3a8bf8c53377c2e4f98e9c1f9a0bbb9d3d918447bd0a6c2021df55817baa2ead74d1f9)
(br 102
(pk 8 28 0x154dd22b63d34a5ec0bc6948b776b30b1625799f45959a6cc21ae264daef51c9f1a6ed3cdaccc5300b2e3cd5eb35428c2563205c182c1ae26f541d58435979d4ddad6eb27f183214dde9356ba332702c532f84749dad1719bcd5a9100324c22b3bf8c339f1ab9d428168fc8c3d9027d51365a8c51764ae850d32c3e9f050d05db3137e718aa994931c8bae2f1d7e6d319a8c915661d55d29a7d323f53cbbd868b825534dab7f86d769945d053ec35682bce3c658c9391ec219a08fc7d5758601c1a2f7d8f35558314f834b6b371dedd05a6aa8b8fa1922f77cfb216f)
(pk 9 30 0x62d8da2decaa34aa4c84abea2f089255f508ec5113bcbadd25185d49d5af329b6223d1864743965f937444f37a4dbcc928fad6d4e1759b1555f4dde348b651c6ff26e9c35c9b1993864a7c915a3c4daa08c8bd2d368cab195a422c31444beabebeccb354fb158fd17a496d4f21234bf61d43aa69f798ce093628e6dd228a4eb30abe55f54f023ecb62b1450282bd6aa9c5bf3d914e40d1ad263d989c7d9b1ca3cfb4fabad575b08cba30c95acc219145d27d8ea9daaf2bd8a71f939263daa61408d169c62590c8a2e2beea8e9d6e5630328d844a4636b4a016353c8328ccd7a5ed394702075191a15569630d71df2453823095796916d7e47d99642755b1618e47d0329afb6ead22321eb077066ef09946c2bd14e9dca75c0902353e3b14db34161a7dc778cc268192f31e5f14c02ad06c9daa9f37794e223f6cd323945c156914e05e524c29b6f)))
(br 117
(pk 8 25 0x6485e6c897c26b23499f9387e625591cff112afcd4e11edc9405e49c379d3cbd259f63e259087ed292d8aec4ed323d0914ca35a0f82f5d5e609d5b1e7e49c328c5b1331c907f56d101374ad7ae943f924a8cadf22200803e55a874925ba5d94da730de51e2719330969c4bd565ab4a77f8c962922a87c8f2b69d562158b1a494e33e656e999734684aa672baa88ec6bb8680bc8a6b123e6c8496b74082a697ca38fc3ab2cdf12d5a9adac41aee4925ab5ba3eb46b25b044b5959baa9eb70ea25a491d8d3ea64fb0c472125a69b5e611d83a3318eabd0088f6a8ac3aa6da7513adf253c1d7ce98d1c6010dabae52569926b4f2470dfdc1047a7b06bab4d4ea3bdd7761a6c66e5798043ec6eb4ab438bead532b4c21f11ffcff821a17c778e77)
(br 143
(pk 3 6 0x765321689854e3d)
(br 113
(pk 8 33 0x32d2c0422812c435cfebf6e9bc8fb70ca68a3015b82f23c6c847de19869dec1a7c3aa65755f90a6ab4f41dfc72f7e6d160c6628c9c055a6f09f4c683427014d3f8e69c1e8d9137b6183d5bb17e6c37b8d1c94f5a0d9a9906d96abb4a44ff1796937b88f88f012f81ac3333d837bfb88ce3d4e0f5bd8c565b6a8fa2fadca777cdf47835f45ba110f6ac23a3e8cb7128088d770db0d3e11269ebed4c8503040d845bc7f837a07f2de67ad356436c3531f7fe8f17c556a844df6753fe1c993e92e230f774621bde0d4f35a62313836feb4817ad6c45687ed2f363a9d087fad0b21e7c9fbd14ca756664ffa38874da4c6929ca62eea7960bce56ee19fe42df3542c7fc7d107c856c8f79ab4ff56aa89aa5989d1ea60b0bee5d3538ef96cdf9a156043f46798d03)
(br 109
(pk 9 30 0x99568ad2da21917d86dd63a44fe00badd69fda23f15826b4808b69f925d71c5ff235995d395a2b3d0f56f1729fb25a7a4ab51b44853456552ddbd96f8efb1349f92a76b31fbb28115a994e231a50e2d64b8fa4b4d518a67ebf53c53f714fcc17fb95e8c47f3e3907e334d1cab58be26ec8aba26d69b3f8aeb7c81459677c023902e26a356b0d7f29de792b765ba7a43f496efb826102b2734b1d24b6ac8e4551a1195be54ee945c34848027a3105a6a8c32006fd4f48a8d34418e5365f30a047c7b3c8563e8bfcf3e68230bf9a369298ceaefc08ffacc8bca23bea337caa2aa53138ad04513f9e9a25315cd1fc575d3cd691798f463a3ff489a57ba5a5f62987f94f3247929bfdba921f16772c1786299e7e4a31f416c4fef75ddcaad57586b6299ff34fa0c569055392e6d1a5d28b92c469deff729f7a29b7a2db1d4684c71a06493b)
(pk 9 33 0x6637cb63a91748add92f8b672792745e7dbf86a8194dfd5d11d324245f87728c327018657ad8a65228f6f1a49f0a65874365ed5f43aaba9a9145e552112cb61905a6b55e7461471f6ec22dadc1f63c0472ebaba2c62f29e45a7c422198674e9a193d01993d3bf96c02871a48fa30d285329123fc9378d691e2f89cf651bcc36575fe2e1f87ead05a7de6c31db48ec00401a772bf9986c14221194d3ed17282bccfc8403314cb0f1c2db955d0329d6ee5057b8fc475ec5548a2e3b47ad23d984f38ef31a485c5469914ea38f018128ca31f7cc163b69aac19619fb753e6aa8f45833450a6ab46882a64d61af4162fc0b27698cdfc6fe5d103076adfe0cc9cde3d85f4372348ed1702b4f456943d697a1d6a9be3c320ac9cde2fad20242a30d9b0a606a71f49))))))
(br 119
(pk 9 29 0x319ffe6a337dba2769e42a405e295325a9ea5590e93a427edadfe47d68de695604a04be0b67f84614d0b68dc2519664d6f91e5f60c6e43ca0537d83491b92ec3d31183a32709e8a442ea68d4e923d17d8e8b8e5b324a5c6f6a67c9ab6236189784cccb02a6dd6a522391b874463d698ce2f3adbc08eed5dd4a9ead618a44a7f464d82909488f59677d02d90ff4ca33654f1ea7449529714f0b6639f23cc0858533ee565de8669a02fa3568f5b34bdd945e6f3cf4c46e137c5f618d0643df22faec4bde87a6f8be4e8b212c5951bbe3f2c5a6e50978f0d488129b1e8658ccb8117dd75653918a7fdba096ad36c5aee66e10ac8fe15237fcbf665e33f7ca3bffe70c0b74f3d72ac654c45f4ea3f31bde62b3edba2ce82cb6deda63ee5e5888dcaff5e888094ead14cfbcca75300903fe33378dc0b3d3fdf6008cb96ba198764da054c01c6d3758e6ad775d927fce5ae9bc6e42c35e8946dab19003561619f09cb3f69)
(br 117
(pk 9 30 0xa6e2bbcd928fc9628b8756cdfb575b2faa3ad20c3feab22e571e589f6b48b405fe6187ff7b08b1af40442f33b98d699780247d1b6623c05dabbad214e8ffc01e54d8291e4736af55d4fb97211ed3597750a6a73356abb8655a8c6f02184eb159da1b9cb2da5eeca2f0e8a4d3675b77a64373ff34d443ab1b663d9be34bb97beef20a536fa0b5a5a625d4f111dbae9dd021aa79da4bf2fdc0782cf29ee8411d305023eea60b3ccfd5811016990a523c8e69867e5ef4655bda6153b4c3536ed71ec14a4ca75a5aa55d1bb5c84803ca6d6e86af47b05659088e9fc5946bb08b95a69905a8ea7b169b149cd134868c961d5ee9dc3403e6009b3a761ad29bfe0698724acd1817613ee47808c38b0696b3db3e00888df63d2e4fb1735132d4d3b8bbca7366588e1419e1da4cb08a6ff843467b0f67fb669af3134bdc51796d2553ab6b29945ba476816932f4d21d414fb6365a120bc0467716b0a6105aec0230a5c513bbe64a3c6bd00f9f21408663433f77f8348e28dcb3fe62ed7ae575d174d859198efcf82f6ba645a618f11ea3af76750217d6587525dfe3b2162dfb05634244be9816ba9ecff8453aac04b1024daeaa0ad365aba7fcee9a5f)
(pk 8 27 0x7f8c769ab2586381f2b8bcaae69cb3e61a9e2d08bca6e9cc7cb9342caee98a60cd4d5d72eff7f3f059e3a311c6332d35ca43d606e5db5f98ff5637e8d7eb4af4766caba4be337badc40bcc208bdbf1cccc7e5757fa8cc27a2f8650202559080d35471e75aba3f02ed35a17ce37a7b169c63a1ef969bd63d88dcbab5a62580a6d3e8f0e8be3403396d2aea2f299fc7e0a01709b96929bcc3677)))))
(br 102
(pk 5 21 0x29cd05b48d2430363a6cde1a23bc837f40dc7013ace55a019ed25c29dc3a8f)
(br 143
(pk 5 23 0x1fec305a646fe8b4fb7a92e2b495a5caad792988e7956bf52522bae7a937afd1e03)
(br 117
(pk 9 33 0x26936041605c470dc05f3d0a6dfaad7722abdadd45c2651f59c3d209ba50c1bf092bb945e132182e9ca70102a3e6440909772fd154474c84f840324baf5c9a013b204be3b957a6d39753f7fd3e238f7d5972aa8962f690caaa6b6485ba51b7c76f64f32b088f60b3f54ffa4a3df72abe43ee47cd3f6b2993de5edd7b4218f239fbb3058d972cf9fa223de9c0442cb1db4faa1f9edd3c21dcd3a6ab3c2016d647ecddaef575a5e0b0ea5cba4554090dba23b9584429ae53b3d6b4cb25f1a4d217957447bd069d193f598f40ba785ed45e32db3678dd545c766cf941b367ef5af43b0106ee99ea60b4c946518d95efcfb3f8456dd0580484ad2f2534ca6e48be2d53cfb1eeac75ffc86f6aadca1115af48466409bb74e59a8b8ed363d8b54f3ed697956c89fecb15a6b74765d4fcdf05847611ec5f7aab47447bf5bea8e9f08955309fa6e2fa457a3494164b9f623b95ba995a536a7b4de4a6ad57486ffc3)
(pk 8 30 0x3791201308a297828fbeb0121a69ffe62d3080e8daa6f04602f6b75343a8e4760ae1f21ff46369c7ea04147266614bcde19067876679988ace58177df75eea95dc84d4f699090ea6c86bf05a1386f53e1479e011a394c828b43abf239c3878e7f884ceba28c6861e5a14bd7e23e145d362d92018957a0b5fa9ed34f82f0bcc473d806a78e41b863b05058de33eb2f80a94166fbf4026fb493546d311dfabd008f71e0f74e42238051716b755ec5a3cfb51a4b85aa0a3b370a3038179bcad20a370d1da4b167db87941bc0c6ea7eb16b94c2191f80524761dad))))))))))))),
(br 171
(br 145
(br 139
(br 123
(pk 9 28 0x2dcc75ac21eb6f0cc3e951cedd36614d130d57a646d3795b9429dcc35bcfb6ea6a6556e557dd8924f369f61a5b0e87532a25322b75c78daa6566ec8e7c5aa132616f1d271fbfd7e8b1d16d2fa2b438597f9367e7e8eb660d9911bdc621886953f58648552924ce66af7583a4fce19cc24969c669b6f26dccb6891cedcc263db11586b9d258e298eee1318b694cfb7b86b8ad22af254cb661d5aa651384fd632fc4eb8a33116fd8b7b90a3d8c94999254431209b18d0cfd7ca0e69abee23f369df5d8e767af188dfca4a49537b807929fa84bef807eda2e4d7677bd584eaec7f078671484907a2f3907ef645677120f89217f7a7117a73df1aadb61b5f9a4d8c9c4f31abcde3a4a313dcad3dfcab578a9aafe49bb21cadd909e6db31fd84c7142abd98d4d125da2968fe92660fe6f13788442dae629eef9)
(br 121
(pk 9 26 0x6ef106eb3ad949ae7bb205b564c2bddee95bb6d4e420cd94b40b3b3eb0c376ef4db89763e9bbc7e85dc48467275733acc4cb3be82b6edf5360e22e55bd8eca5f664297d197167d8111783d8632dddd69973b68dae05366115e9fd89b731b903c4ca4d783dce8f19c48c6734789bb2e91d90b88739bdac66e775c39861565212112ef45d3615c25dde42f47885e07991f7766df39236eded1287d5205ce15175023301ebbb8fed8d8485ae75cefd47b66e2c74e3a0757f8b45cce3b2f69ac31a5360c644fdb6cfcc5cdb2caee1f9a431d9b7d0fe6950d29b0b6b8a4d1edec1633439b6dc2a5fb38622685d761b99a6dbda1df602cba53a3c43867e9106bab59b9d38485b761dc60ea9c42f38d1e333edba9b8922ee299217a687596dec66bb43a279c33194dabf7e838750fd75e038effccb2336d9964a97e32bf6a73b0376e3a6d0b233c330cc41f82d5f2db8dfcd822c3f24dc39fec6526159a0edd937aeacdb3ad377e2345cda8732876282af3ba4de5ed9605e7d855faca43d586cbf32b39773510c749867c2664bf4dac96eda29efcdb8633a9cfcc6ecddc9b3f6ceab0db2cb0f6c05c085f56e5dfbe9beb7b2dc2d123f22f0e65e3217a67b902d7e46eb7f)
(br 135
(br 113
(pk 7 22 0x650d1bafd752dbf4bf7f149b7b4d65bef8c595ba1b339b596bab54b69a8a421d056ecda569432d3869ff55b74fffde2409bc2934ce3101e236e845564a7f61bec6502a2dfa5ec30f8c494fb55b74b473456aabc3a2b3ec225b6eaadfe2a2ea6e2c37c671e71caddc5aadc462f756242710a7f0d07)
(pk 9 34 0xbb15a9e2d44bf63b2515137658b3ec5618bfeedccb14cabcbbab6e82bbb76669564d676ea4532c5a9d08cf2f2edee2afbe2d62d976a99fc5d20ee062883dceea67b167dabc2b55b74947f023a0fe6a9ccefe22f35b586d12cb5b9ce86fdc84aeac5845ba6e5fa04bf376e9b5ea11b9f92bd0240ffa28c5e42cb160dab44b776c6c8540a81ff7315ba43af2427f55b6ff40e4d448347e8afbe7da17bdd8b8f03bbd875106616594501e2efbef77f80fb3e70dcdef2ec99485fedac2baa2b0eaac14374d7f47c38ff73539fdb6111ffcaac8139a3bcbb371cdf6dd4781dcf86194768745748baaf34bb937d370dc1d027df1532e6bdd86fd6e945f93b9797f30eac42df5779e19f0cdae91f4e67f850b23b7289b95673d4e3f9b884a5bd4e55654e4b4382bd4a4cfc3f67bc82a04a2deeb70cf863773a9cca9b5be5cd44348595654e3f4d8a4ca88e640a8b1a5d512429a8bb91a5a5f5022a8716b5b87fb6f5329b596536a7bef9b2f739dfe3))
(br 113
(pk 9 24 0x2dc35b0392a650e134506715bc1d03850bac23102ea88a5d7d8cbbb4509a644195869e925fce7301d34c66f7e9999702e919f3ddc8defb6a9b8bbc6ecbf92f19a9c62877ebb93f9bc26810afb23721e24cabc0e7f3a4ac144eafbe15989e8b43977b4dad71a1991783ba4b6817155b5441b664d4584332b26a2341483c5adfda65f94e6ffa7332c819a8e79163d94910dd949aee73d75710d2d99e5637bec6f7338bf959172da0e038d9370ae5e1bf16127308dfd093881d9f8603d5977fd06fc58396dc596a931a49b92ea145c93788b55f6d316625d73c0a7f1a1b1b322058102b8cc91456733393a7f67e1df915c4812eaace662f3ffd7b2bea7711a47dcba74a1157b8f3a8f0397708bec6f1a5a605e1103a05b212cd4247fc36a8228a03cddd26a9c2281479093264cb0c6c37e71bff4bb6ad59768453ddd9cec9f608b294590a3cdd4ea648b8b0adcc97a125de69967f407e769df85d57ccebf7724b283c8b1e33eab8b9c0e349ccca870d23f3d8b55899fbe8f0d28ff95)
(br 109
(pk 9 28 0x7ac09092a4cba86fedb881cf9b3f59fea212e072c36feb2e0bae6acc45e28e7dd9ba40f64dcc581de15b5cd316cf33b7b55befbdd12c25d958c5a148984cf7ed6b439f62e8ac3b5e269ba24cefe06c92a205084eb17449f6e94d98b2a6543a465e14ffb579fc3a828ce1767a25a4d96a67b8eccae9399d3a753ed125661aa7158ba765fd2233858f0f7f5103fb675ddcd965de6d2f4d7482aac4c7bcd0dabe1174adcb1198687cfedd0745141fecbb958cc2acd8b43f3f55fc25be82c09922c6249b3bcd3a8d9b5adcce2abb4d984efa68996e3a0986cfdb683b7b0ed3a44b17b9f62ac362c696fa53098b466070de6d78dab702e890dd9c4492b644e78a2c697ecf4381736adc34acd5e847d0c9b3c7d6fa1aded140a0e2a9843a7dffb779c03db61b3649ada3ea2e48889347d0b2f50db7d02e7e2fd0aecabdf4a66dfd02aadea65c5d16abc6e7f7262b3eca68a64c42326e4ccb95961296c59b47e8bb39fb2ecfcab428af736e18ca4d8b95f8622eceda45eac2d63f9b6fa338ce84cb99326ca8bdc2c45ec8a8997211981f745f898227e3e9fd5f1b62eaf7df7ea25ee42ddbbf9)
(pk 9 24 0xdecf491b37edcd94735320f37999d9ab3b997abc97ea8c5c9cb0cb9ed51dce1285f1e2df16142ec8bef9973d7ec5aee409fb0d225fb387fd27d8ba5f898961dbbe44dfebfd35ca0a164ff4d05bb1be9d56d675ba87478d33d3564d5665cfb53dba1f7ffb8a2c96f3140e10beec94a6c31969dc5e5aa217d5a45ee87039f68afe9919459367bf62d9615ae314d17ecac335444cf2225f77fa4d04594695799f7465d2648b547c0c62eebf5590fa68595d97f84b3f6ccb26b1687997b93577a77e99f7d1771f422e28b3462efe9dba7e378ce4ccdb74bc7e33a9fb253fe9cc0edb08b7469b90e9b14e2eb76cc3a03bb97eb54ec0726ede4433eaa5f1435c375165f90a4cc831b709a2c1c6936b70a07f266c53cb1993644564777e2bd2d4182befdd857acc0e3431db1269f0dfc3b45c62c58b52fcfe7))))))
(br 135
(br 123
(pk 8 26 0x792ceefb96d8a4db723f755ab1b44cbb21111b79c919a5dd79ceed28fca3ff1076247f6f1b41671fe86d633f7d555f57eeb88a8aa13379fdca0b89622e616d2f75f4923232f35ccaeb71448a97575b788ba5ab34712cf7cc6191308f6207efe96c7dc9dbfe521f9156edaeaac6237bb9915aa51691254783312650d75b94de7f12dbb389a11155128ba1d4f11dd977ce42526741a990c995974bdad76e88341ec587527536650cabc22e703f5a2e3fe344924babf8b4caaf71378e834897ffd225c4de4a3f9517b6349a0e3c1971523789d1344b18dfc9a7cfe2ab8b9d3925fb28b6934c97b6cdc4deb731bdd326d710ea5ed6efe311bc690ef7d6b9eee615eb1eefe736536673fbaef074341afe768fece8906c9489d6de3fb29fb736939bbf)
(br 109
(br 220
(pk 8 27 0x565b1bb727d902e42f243562e86df8db36b652c5dd58f934fccf36d1cdf56fea3e88e369e6ef0c4de7ab31964d075b15308b5d23b493ecb15bc50ba42a403d760a759aee4a2dd94575a6ca0cb5eab71f476e90d7130079b334362d08875ced7ce602c931db3ce438b107372bc07f51f88e3e9f67f1bfe8acb2ee4c7605d4f61a8e1b73bee089b4767d92c7fca0986b7d21fbe099177ba641d6e49a0c933665765d273af7dd249b70d3287c966e039521cb47d2fc642ea9479d9098fa070d7fd0fc37fd16afcec84490a49194fb9d38eaa1553661506f52fe9dff9c7be730d1f40b9bd974328f0bad8a65340e7fb724950752549344bbbcfff)
(br 103
(pk 6 29 0x195031767bb96f68a5c87426b762c35cc219e72bf3eab7494580e92fd5b33d1781fac2aa972abd3201fad765d14a4c785247b6a13b0ba1db3b98533e4f9daadd673a701c079937)
(br 77
(pk 8 24 0x26a12ef0d77153e51e69090f9eaf7721507f236fe87ffe1f3f5ccf2cef70fc734256fea4d2273f943ba700e76625fa7ead6b70d77ba2a6cc2195202d1d7be3e883064acbac0a6d32b74f887f55eee4a2f9c4d3f039379db3af75b99ddc9b8360da161bd57be11339b42189db6932263ccf73ff84eb360599137b5a64a40ef314a73fe2d1ce75caff51d2c916ac5d4655637034dd6adebe442ca7ee654747c38a5322a8f0e977e45d038ece74dfb906502ff7928b55fbe121094d47c8ad028f050eba473d4ea8f92293117cc38379e67dba9cbafb84dfe3bc7)
(br 51
(pk 8 22 0x9f10b9db4ca04b2c85910f368e613ea7ad647e565c9925975394994e605ffca3ed8967ebb5394f9f7bc393e369065531fbbc423f398e83aa2c8128903351059613dc8cefb3b96533fa465f3facdae36a9dcfd655bfdba9a5265c073f14ed974c731e4857d651642f21d85dc8c2d2642f6b5d8e690fcaadcdb6527e6441a040b4739fdc999b1f6fc673ec53bdd84a6c2336bbaebc47558fadde507465db5eaa73f8cbc74d8d21f4cb169a8f394869731b88462e1f9c471bf72497d8a7a46d6519733d0f589a8447399f9cfca2e993)
(pk 9 28 0x4b0852f3d477abb9227a481eb5f959984fe1d7266ea050e927f7fa6ba4ce0b1465527da9dca45449742b4fb98dc2d26a2cb81758dc6972f393e1da8b79224b66d57c2243dc8fb8730c8bcea9cfca7a38ba791355832b261dff24e3abc8f9ae53cf582656625c540bb279613ed41a9dfab74d96dd22e8eefc13373fb3c44c096d5efd638a7d3bfb3cc757945b38338b758df9c3281334c38cbac9c539f93cc48b43aeb2d8611d52af14a7ccb883169d814a4569f0e9974d55a1d5ec7b723fa4fecf04cdd158e610d8fd5f08a9e9ae65f67c897d6f53cd799ffe4d422d5bbf4a47fe12b550b2c353dce962e557c498e19a721cdc7ad3b99cbf7eecc7024a7d261133908b4692ea164c781923f9ef247ddc826325399c5a42cf5165b3edd64dafd418e8152fc58df9e6d70ef)))))
(br 117
(pk 8 31 0xbb738ad5264247e2dd9564fb3380ee57bb093ec955ea70efa92594dd05c2b5b05772d529e25faff45fb933a9ccba177381db348bac5502af8690b559e2d51d2425faaee6ba4643fe24a70a32fbe2b72dd40479499a79a53eea2efbecf74a9e7d8a925943a8ad53f71243c432f282b74b68957909f6fd0cbfdc5dcaea67db0dde5db57d4f57bb953bfd1e0cdd485ef867fa9dcc24c0844aceedea62cb41a560e8af8bef8a98b718f3aabd41c810d2121b16b162aa742ec92754fb2ddaa07db34fad864f9fffb15b6dd5485cc93d25d06a041f42a59ead953cfb51d0793794a7072c42b0ac1c964552da0f53c9667af26d59b7f7daa8939957864ddd7e9d896f556b6abb27d99df7d76c337)
(br 91
(pk 7 27 0x32ce6379fceccd53abc7353954ca591de39c916a25aa63f129c2ba43f3b451ee71ff06aa8776be7a29fc770221678e9fed5098df526d662aee5367316997492115e7a684d8b5ba9c3a2eddc1e3fcba8132b8f3aa79351705549bddca6d4da25f7dc484b2c5a1b7a99dfaa3b9d45f25dbec0edd)
(br 113
(br 165
(pk 7 19 0x670a61bf8c5148b347f19d0742e4de23fb766cdd3392dce07ff1bcbf671a6ea6f298669b38b23f77e84e55fd1ce679369f613398dff4cf619f6dd450283d5822177fc6f1a2d748d2dd09b9d146e73bb)
(pk 9 25 0x3fa2b2db4224a326b262a02fe2424dc8114a9b3fb94141b977637a6e9e68579649b2930df74a70dc14b665f915a28941dc5479a53a126a6df7ce914119b52637bc8684d8ee91b9cd9e5a1b9356f9c7f638d94ef3fa538df0c8ace7e995cecf0adcc6e63f90dcf2ca39b3d22de32befa660f158de342bd9b1cc77df0a75811be2852acc4af9fb4e05e4dcd33a28ddc5fc6ca6c670a3155bf5cefb05d81dd1fc141c4b232caf1c2757f217a2e180e0fa6ebd8c4bb733f5d3362f63485e0d1b3c953a66474f92b29e7d5603e38e6b62ac841d3e732e80e2d156aa0f1d0b4bb216fcf0ba6f8a0df3e2efcbb6199702130dde5d3f9f64b5f9946fbb61c522838feb637e2c0eb78aa9cacd02ec9947f87098ffc58b3b66ccb7ea6a5e656cdd915438bdb2d4e996b5d0efe134551c68fe0709b89df73a9ad8a283bc2936175c5bc5505732281cdae2326a3b0db14d0c8890e0892d35a67f0da1771056fcf1aa542a261d1f6cbb2d9e1f4d6e9b59ca7e7ff))
(br 74
(pk 5 21 0x2dd93ae4c362d39b162b3befd2ec7ffe5d8c81cbbf233f7203c2567c36eb1d56e5)
(br 105
(pk 8 31 0x195bffd4f62c8437a9e62f1c4eb7e5d9cc7642963799daadde639442c93795c73d56194343edf4e63adf0c6743a6817b59b8bf867c59f98b425ef7e769090dabe6762d222e84dc47603d3699457285961aad4fd929c73671fc093e65257167b1ccf42af62d565a2fd36de676a85961b17dc8927ed9b096faee5361b1bf1d86e26116e6ad228a99213e5ba0713a2e5bbc5a0456f4e0ec2464dbe9760bde4bf5d88e7ed5044b77b9da03dc66f64a77f0fd092dc6c9a3fdd39d2fcff0cf25fc54d76737176af9df4dff33dfde54f046adce8b46cefd8e874d3be1651426ce5dc081dba5625ebf564dc9d29ffd363b32ed52155859fd)
(br 103
(pk 9 33 0x6c8550a55c772a2ed9a7dbc56cea45c65b6ee46cb2e610d3b1cf19c4c2b875b84d90e38acc335bd0e63bf3d6e5ecce192b317ecfaaaf7ea6426961bc2d38cfce867df997670e6ceb26e750bf40b4e99169d8765d0df34ce7fb6e6ba17217131e064ba5142b0567995255e21812fd9d0e3a2de6b897b43a646f2d6a83b4d0af7bf1bd9c67dded9b9b6cb4d86d4e731fbf46cb38e6477f2682937162398441b6c1c7a8c93f83b8157fb2e2d54fd58177438c095b66e7414e22aa2e1d451588e13b70662f258d92de6c92dc56dd72a7c229b765b8656cc74faec93358430df8adaa8bca7990b32d357941c81cf05a0e6e53a2f64a75783a0e5b9b88ed66fe57abe3e9df08a4b944745d8b0c8592fc56b7f5249bb754ece5b8965b92a70993f8b76407ee433aafafc7d40f124add9c925bbb359a056e34e7ff86d676eb1619e0428437e0e1917e07fe81577fee5dbe7)
(pk 8 22 0x1d9329366915abc348e707b383265a2214457feab20f9ae920f338acd283cdec29764773266bc36ec54e85562b343cd20fc72451241e9b732d8baab1d0c596dc7fb9b6cdb32976572233a51f7d55b1cdb1d26e6ba5b22ddb6bb4dae4b2df5fe4a20dcfb5c2599b5d875be8a2af5d47eb98fd7611db4d55eb300afe83edc5121364694544e5857c49bf27df3799cd9889927e37a25bea8e147f6783c7f36d45b64499abf348ba8aa877dfbb08984ce56692e2e7ff28e1aa9fb2daafb5ccb19fff1c5aaec5ee4abdf25a5e73b088eaf2b320f2b35bb736dce7f9b0777573cf2dd1774b707)))))))))
(br 123
(br 106
(pk 9 27 0x4d86faeaa47ab5f9fbdc07b933189db5ce9279ce736ddd125fb7817245ce331fdd44ea5dea9315a45bda24da538b8338b3645e3cf724b68fd368b8c6ef368fd129ae2df4e56b1138ce76d13a3d323fa723f545463fa1ef57171f92aee894537b9eb25383a9b05d760e90b8755dd3a59bc03d7f3422f4e96bf116f7611ce8b83fe8d2ee16596447252fc0ffae2e4d14d93e8b3ecde326d665fcd2beb24d949b2976189ef171b595ce5799339cb30abc431a7d3a6883cfdbdaccfb79e5264fb634d2be619beb2fd34af531f9b5ca22a5b7b6f3befd44ed86c6ee4aac9b5f26cde6c4e76dd662756ce9f458a4dce9ce0597554b263bfd664ea9ccbaaebe2cdb636cd254b036da2ee7f5f4d7166459a45937dc2324b69ce9673d394fc46d8a154a9a0e2bf7657c1648ef02e4ea5aadbdb9d3f197f71b43a94af9bf4d343f0dbf5c9b9d32e85d369e0fff09bd509e2495f7e6b912b75fa6b181db49afca36d6b0d71bf7b26ca7187f6da9f29d28969e259665fd5b9629bd89a237eda6961d22c7db69bde322e91d9d0552c593be63a70d72462433e57df45e767)
(br 126
(pk 8 32 0x298ce4c80e67bba2e26ece32f6d991752155fc39bc624c91621e2928cc6276abcde22e6c5292ca638f14f117ece212b57c2cb88c547257309a65848fa8f7b80f48a7c0bb93578a23df159f66139e310aad342276b9302e03d5acc2cb25debb8ad372512dd76494de33b297b6ab8b695e32d5b55d97e9286608bd54f928ac1d9c6ddd19cab8a67ac2704ebc2267e51c9c55f956652a26f189a1cc735c2a84e6fd37b955eebbb)
(br 146
(pk 8 29 0x155c46a692c9421c621ab2e494562d6cd0e0e159451e9137474a4ca10955ccc22df9e9cc6fb339b6b3fb06a1788b7bb544cbbc1ba4c56612f6a0c66e4ced25188fd321d2454a6c2ef41948b456e69b478698532ab6eb55acdee334bd3595c6483a2b7f8fabb4892325d924c3b547e9b478cced71251899624c24459cd8c43b5649cc6a649256e72a764e7d643924a86bac672b66e4b79b42eec937c52f32edd4d6aa6466076f)
(br 112
(pk 7 21 0x5dadffc67dac5a9f4e959bb21b7f5095f10a5d394e1361450621aecac594a1c6643c50d29a3e6c4afd9547fb6b9b5b026ce5301e3153c8a955f4fbb277f3724fa6d151f8c9b0ab7958876518b1643c553c549c8a4dc919c489d7d8fdd3f1)
(br 94
(pk 8 31 0x420d2d8cdee8729cf76d071082e4e8340f29ccf3e11edc6d0b67eee0d5de8e5deec6d1fa9898dafdafcfb5d9845a0dac94c3a8948d6b06a25a4cad362ee341c6962cfb6cd7508bfdb72bbb7537b93fd0786910e12fdd38fc45aeca6540d30eb783dee1b8c0701caafd12cf41b1afc5a5344bdd6e439522efb18ef13212215078b06aef0b3616ccac8ba1da4db318ed64399d4edd7fa6cc932158d9b2fcceff22e1baccb663533ef933dcfdc72253977537ea50a84a56ead9b934db6b5b8271733e701f88fb264a9a7511c078987628a645c6a456e9b19b1a2a92dd2f2ea55b598466e28a159add5588b7681313e263413d278c6609ddb934db54ed254c875163cca6f)
(pk 8 27 0x22c4a4266466071a4ca1362c85e2591cd36d18b786fa725954e555125a2fd555b625beb3ac379d177e834a2d560d0ea3791cca3a32c1e20faf13ab1662eadcefd950759c099976b8a1441a6175995bd179bb56b80e552f765fa57ead361479d77aa57d5efd6128bd07aad6c716a92c6265368e84c998bc223aff714bbaf0756d36fd05532df346de76c55696453524e0bb952dcb55a6de6d1881c5a5b10603b2f5bf52f73958eb18a3cdae2bab788341e9b115bdcabb0eb28acb6331542ad5bf4a426e77d9b66f8963))))))
(br 155
(br 133
(pk 8 19 0x1526561f8ac7bb9479536b2d17772143342f0ee48750cfa4334d96dd90569afcdb0e4d8eb38a96203c094f88da605cd53c626d61bf95276e2d8b5c4c3ed71d9fed926c42ce33cd6f24db8cefeec8743e99c2c6835844b26c8cbb989b5a60b06df93666799908f548a65de4fecec326c5627d64da3ccb1a8a4bdd1fe5b36abd6e2b136cf777f710ff7f2492223e95fbb21c3454763e845fe9df35d689e7)
(br 121
(pk 8 28 0x34151fb3aef5e17445ce0deb438d95ec1bd91a445cae12612a51421397fb0bb85b38694a46dce675998afbf11b9d36a1dba1d42ee783c1dc5651a52f03a2532ecba5aa91217b9de46ece32f586dbe97b4394ed65650ba29372f553cda431e7ec37af0edd82931abba28eb993315291fb51c77773edea875fa2f5f349a3f736eec318bf9ce7f6cc3b0d2076b36f338cc685deef2661c0886f64ce0b254a43aeb03b286712174ff151e4c8ba263fa640bf1ff)
(pk 9 29 0xdfa80f1896d4f698447bebb678153b14efd5470fabee7067740e6788913ce9bbf7c6233f09bba9ed34b57b8909ce3f717a19a2a8ffd51d984ddc662aa7c0e2b92329166f92ec7d23e7c8536e96d6af06838cd777ecba0ac771e9b3dc2ccd02ddbf69f5783bff5782b0c1c07bb935d2cff3590ce146e8c99e4a7cb1451555e2b1d01d1434dcaf8446f9a088512d9416d345e57f75b726701dc79c6f0a8b27ffba31106d34d294b675718a42edd03b62e2e73df045ba22ffb7b8b620fbf99ece3f8abf7c2bd357ea85b6eff82e07c229a977700f35770ea13161543b8b29b87fb7e7b5457db535fc07670a8b6295e6626a59e8b156596c4d96b5c4774b9301e1b3f9bb9c9bc433457102a11bc75cfbb7e06934dd2c2242ec8ad1ee916b9cfb02ee203c4c4b43a6cce1b0890f9eb0f5bb51c222d4d8aa310fbdd4f6982a915a1d12ad6375f84c6df233b7876bf427f7173)))
(br 103
(br 133
(pk 9 29 0x339596e2b02d9d9605caf99ccf2466eb02c83658c50977834c0d5957877e2eead2cc5b77935c4762b9b11792c5b55d9bb8cec202fd566e52f31de4ea5af7c7be3eabc0bb3ab88aaab109dfe89a2b19b7925aa6d61c79fc3bfd30aad021fefc565fc0a3d77eceb3cf359a6d369caf82b6f1bd5f7aeaaddd9cf4098476a7069cf6732e53f1ff0de812bebda3c81b268b9fe6d4b3ad0bc662b3b71ace6bf5c50efbe6ef1699e497e6d1d99eee61cfed711eb7204b5d640ada1c5620f3c3a764cd362a6174a9f18fe2bceb742ae2878a214085adee20e0752403edc0b934ec0efe420b60add928ac5aeedefd0e34bac2d1d8512b308072a8af89965efb3c924dd82b4965859f4586cd97f0abace049a39d494b565fd8b10aecb9bf1a5d7771da5bbfa6fb210bd177fbfa499815977a59bbd5f5da5e072e5d97f43950ec67a5ffabeacaeda752ed081729e1ce3d7fa5da9cc2ff0aa1d5a896e41c614581c7ce715f8ccbdadc163ac1fb92483f9284b6611f55e9b7fe3316d52a5fddbb273b2c7673ff96c557e56e94555a3c326f13)
(br 121
(pk 9 29 0x6e26ddee827ce37ad9ce7625951c37bb618fced26b79bae5619193a8de9d3086e22dee64b77387492fb37e6f047bfb73bf849970ef1b6cecf3a1f669cfbace03a965ce52b716b17664c45fa694ccb0debc4e2132581dce6f1d8677ec74e13aa73117e63aa5bc3842f37bb148d7023373b532870cbdde9c629147cd6ab0c966d0e867665472328b5649646cee88ebb02f1f87d1b32c2c6cfaa1efc23afc692ef290de692fbb37b668765354b63b37a1c584ba70b590bdb875565ea428732dfef625862bb92c36a38fd5acdae2d309aa4cdc2243b616f34a73b1981cdcb61d21c62fdb676e74bf5b57c225f9baed8c967f455af8b2963539b4c2871b81337b2671de3a1b81cda768aa1de7017e74374bc5a133b4acd64cc26f0d703ef6cf5e0aa765b074bbfe26fb3140701d6cefabe4245cec3b2a5345f48623b7e8c9a1c553df32e1dcd00f4de2520c41c85daedd1980effe20b32e3a57937fca59c1fe19961653b66addd59227119c97febb42f6d9b7bd8cc239b8275be172f66710beedcee91996dc7b24d338cdbd8586235c9aca5ba6d974e4dadcdde1d749bcb6d555b897b149b9d30833ec9fbf5b665877f)
(br 113
(br 165
(pk 7 18 0x8822339bd7814cbeeb897ebb9b5080f374dcda421d2db8b3ebf0c076795833b796a6dc5cf326ea9108c86f3e7f06514a5ba7f61d59f7cda7f4f9df5792c9976c454a416bbfd1596ea5b9d71ff)
(br 172
(pk 7 18 0x1b5beef4e7f1b3a6b27fa4fb09bd97432e85e71def9d3efea8960bc9b1f496bb02f231b628db34af86f741f6f64b099cd158d329aab175c444d553f388a559e9b09997559fca40ee767264269b450c9855630ea94a9c5d73a73151bc1dcf8b)
(pk 9 32 0x269755f2174875773980e6e39f17386cce3b7b232e785515c63c37fd265bcaf42f05d3995169a438af6ca14accf934cefe33dcaab748a6281d94fedf5474f86f2ccf099980ee79b18b056519a6d4787017a2cd57d324222d3058bd944a71b01cb4a76509a1dd21d39b9c0abc4a761bb9356c64ace19c65e218f0baa7bb0b7760e955a6e971ab228c22d4da66eee774aed0e7309b2e2f29c4eafbe8769a6bf8873cbbb3976a771fd00f96336f2b0079b310eabb47996fefd339bc1d4cc2667f3994071bbf51e6719f49376749bd31a49b32950cfef835dcc143fcd9cd2f0ea71d51a42e89a171b8fe145a1095e78cc1bfbee7dec11c7ed666d7613738ff865667678df59d194478719d35ad7718a038ccd542f57cce0eb5456ac9b5473542736de567ef88d7501ca8098f2bd0b8d8cb42f81034fed7f38d9dab1589d50e31749cd1436bd9aa813701cde144db7cc85d0384ce630c56ab9e7f165391e0bca7fd339c4dccb9add0b604cf19b79fad3274deeef050988e2ea65d28497f38afbf99cdedd9becdf89b45e2e81c5ae743ad9033267cf80ffa6eb0856cea71be3)))
(pk 9 31 0x4b454f9566aaad3221c252c153f246cf1145ffb0ce75c4155efd40984569affba8218baad021dbb02e25c90abeb9e057eabab54aafbece154f59a6e0382aa2ac9c94b4da706cf55795bb203d1466676c67d5e1f5930679c288b4cecb9c46b82a2f25ab293349bf7cffd3057eac25aafbe67426120a5162b11d9457cd11df7c0e6e207d774bbe198b4519e7d2718c74f5676409ee4b218d39595f7653fdf31e129aa9773203a9eee0651f4e65f54dd1fe1984b2ffc0726b2f3e5db55bbc3b61b55fe53a5d59569f1582215dd96b4c96dd6594ebbd79963603b55bbdb227f8aed7761b19b9745d975ff4d73bacc6ee207338ecbbdd69ed881038ee6bef8455acc22043f079a9203ee9b1112bff7ec98cb35cab8a4b6194ef557d2584eaa1724addaceec4bcf2ecdc9bce5dd9c3f613b61de3e5))))
(pk 8 22 0x4901e24e57163098bb150233b7841a49df1452105aac464a2ee2f48835784fc8ce6fc5925179cd98e865e9371bc6f7e6fa67759957e2308908172c5ccfeb707520455e35dbc8eae771316672173bbbce7d938bef674fdff84cff01edd726672adbb22bb0175ff5956165d9fa59074b72fead2ce121742683c1623510beb95bd8ec41913849d356b7650177f3758b2feae2938a5feabcf3668f7dff7))))))
(br 135
(br 152
(br 109
(pk 9 36 0x3b42efd8ba0a2b25abe2aa49f64e8cbf99ad98b436db5f80bc0f197ba2cfbf35cbf85c35a74d7118fadb57db3116125ba6abe927d92eac2ef582ecd4d70f80f2747d53aacfb448c9bac5685d268c516dad32a31a044ba9a79fdc126e88982b9b9e7f12fc58c5eb3cf1d72f2e4d4fb7f3cd068f28d599361ca32d0d3d2056eb9b9e2dec8230b9567f1f745122b5bfd3865fc8999e6a36ec6a83cd165c42f92b2615e7b9d02e77cacd127f671fc8b8acff25025282eb43bdd1e06a21a3b0acc995981f7403bd9d178ad76d4e943b7b4d8adfc552d96e96eb917f58a785c1c2aaea33ed2492a5eb1473afe0fc0b59a17368a2ebeabe77d0443bf6feeb948688d171bbcfe1a0e9b248f82cd269feb5a7790f9e6cd25ef1786ce069d3bc44fdf2611a055f3598d2ef844261ace3f81df4ed44d1464844470d113025a6b4621dfdf63fa2447144da1dff441b991fd6c7de7)
(br 139
(pk 9 30 0x187aeab2754f2d8fdea6d099346d6ac25b16e96e3792c6f2ef5bf96e34356f3f959d6551f844b71bc5d7f051a423c46f2aaaa258b622a96dba5a9bbb1af3abe29efeb77a84d9c39f7d01eacb50d3b068fccedee21541a45022d748ec67654d773a176c55e11558aa7fcf6aa24df5025bb7b6b28b1a8d55a6c5d6a98b7f015ac3994672b48b8b663fa9c7fe74eba9e28ff5645c30886bdc7f0a6773f58e77756dea05cf1d74df1056aaedcf5fbf134aa1c0e1153aae48918b8aa1daa818f0ec2b255cfb18483dbd3bc36288a85153d974794f7688fe2acc6b5ac0e574bd32195abadea3ebf64a42414552da6d021a0b2de572b439d626409a984df0b8140ea7bd584bf64a75cdfd714abd533d9cfb4491f24afe91d69a6ad544c5a7a319c01ece1b06c6f2edd9fbd57f06d6c1bd99d75261f83a6ceab1e5386e17377bdc8b0e3799cb465a781d7888868379d172bc1)
(br 103
(pk 9 30 0x143b2cb6f30b88971f350baada22a99c0bab9e3102241ab25162c9b40b7ed892c31bb1d8519267cf4da6456138173a107ba1505070ac57a4998a3ae9b1573c55ee593f56a84cab85c5d73a996e8ec0e936e2af3e1c57a59ab75fc32e955f145565d95934baaf26f14bc85c5b2ef11a5e2b2f6914cabcd56e0b7651dfa6e05aa7137d3895cea9c5ba21777475cbaa342e4aa7157463eb70701fa4a70a335766f39d4b6abf8960a2d6eef0b2a3b4c4a3ee4cfed16eafdb1db1364ade7f67eb0cb8d9e2873799daa1373abb74d1a281dba7f2387e5ee0877c7d764896f76ac98a2e49ad6367b2990523f54316505d07eb0bbd21545bb2c98a7aa9cecdb6aa47ab6d770257f45dcbb2eef2596123b338ca35d7ec596c928719f45fc6d7241cbb9924994fe149943c100a2294d532eef259359b38959e0fc918ab23ebd5ddf344d920f460f8ff7ea3d5e7)
(pk 9 30 0x3f83715d2a7258fe54ced51f098b48ad4db071bfb25399cd68cf77df4cc0f5914ec7fe70ac5cfb00f46a45324e7650d62947c4daeb8ce8b5bd52446d5578750dbc994963ceb23cae79d757a3c548dba2b57cce3f8babdf32f3512a78ecc36a079967a4bddeaa36db7d4894db96f04c30ff0376df40ea3977563e9b5d2afbdd1751a4844e920c0a938f38ed9e471cecf356e91e1c92ae1a5468912d792d56672be959e110468eedd7559fd47539d967eb28f5499449958b3fdf912f7b716f35a9f6354d546d8bca24ce40b2f9e993ee0f29e173888d7e0e33e04ec67d1903128bcb6d5e70479e3efdda1736a9e052f3ed140e3b5733c4bef247983d84b66f73f95ca97ee708fc846b7073b4078a1daba24fb491348948eba8fb65d9aa04265df48ec0e6d457a94b9e68966f712c40ef3124dab1766f7a8aa6dceb8a9f35aa890999c67dda17e90399ea5d671e7a31ce07a31d9fcaf4e67a8e49f63e217cf55a25aae2522a7da481ca7aafdc2bd73cf3aa38edba8a357f2385))))
(br 117
(br 109
(pk 9 31 0xd81a09749ea93acc763a86b8834d90bcca0e4951603952b3764e60ec1c8792c32b145e7a1044594c91e14b743a8e4708e7ba16a2afae1f65b4407bfccedd7ba9c2cb097a984476c80e2af528b050b232685ff62489baf772cb2e8836cc4767a1ad614f1eacf65d751a0b66af4903cf9174f8afd93299f0e05239d2d46a8905731947461fddd8d9a1d3ef5056599576b7619b8686fd73ed362b2b8740b96f9c43a9cf55b0fa172effcba732b59b9f61bf64f553985867616492afcf877a2ab1d73b35670cb0e03abcdd4fce10c942f07f43b43aad322b053ee29acdeead6ec8ecdf4eb93abef9061d966121eecd456768ffb2594d995d274a1d470a7af7221c07826b07a175da49063c0aca20d37849766503ba4141b42eccc85d75d5f51bdc6b340e679f2ec85ea34d990f3e990d02eeba8e0176faacecd472655cd596c24ca45c68243b0b1401f66ebfed3e9be719)
(br 103
(pk 9 30 0x9b05eb8383bdb345c1d2fb96753b99b05749475f0246af5f8ad444a9fa93364e25102d383b04ca326703e5edb35641c28904aa324ae932c900e55dd366f756455231e15744cea5b3ae9f7b81757d4e1b2e4b66212e4aef51c3abac15afba9b3292b46dc9f24c78550756b0d728f54075ed419272ce645e28cbc4ed0ab3227dfbd79113297b305309251f0c576f5456e928cb1f6e75fa4dc25a4c7b8828ac8f05c3a972155b275d2897d64d8ee780ebb620d29fad59f01cdc072b0a2cdd263cafa393ef5a77df07bf35564afbeeb828f9d946a38ac3abb925a9d6e0a1f6a12c5975b8bdcafd64143bf58103abdd3e3b116554123fb928fa473a5b29065efd357f91ceb3adee9455b3259578ad56417ac09bb6e4091c811f3f67cff117937620c45bd43e4bdae7df217bde8c45fae21a30fc8e22c22f753e25f50f838ca6ec8bd57603cf92a063c76b82a7f5fc48422f56587e96dd0adeadd45eee42202fafbb7666803a5a3539ab3eec926efa4a74d4bcb93b596f56aa2e51f4badfe7fa3c0ee9fd372055f4ed32b5990a9dcccb0fabd564a765181d3476ff6a5d)
(br 97
(pk 8 30 0x67ac3bc0eb76db7d65b88a8bdced0b20b3d295fb75115120716ba56ecb21d4a65a7367223f36747116f503346bb7e8df4652cca911f9a78488b7aa1fb912a2875d55fb399bbd228f5bb3fae224322d8e99d2ab599faa7da17738dc548f737ec1e26a5157b8dd12f53b1b677240673c07d9d19d76720f439bbf487927e9d88b0eb775e9e7c2b6a14e9407e25381ed33aad1eea2ea1d6f6cb22d75a5225779ea3a5ab2926dc3bd604195aa6d5f5590a255e2b46e95d874565b226052497e7916dc0705c7647)
(pk 9 35 0x8a7724d7a765a5ed528e3cbb08bec8b95a45d2451d75d5f9f5786ce5e072c422e747cfc393fd71f6a2e28752e5d2288ac8bdba6c82cafd4890e3a8151e49a89f4115bdd6ee945e2a4b169132abdfb0ea1cd62445e8d0e42b6cf3ae614bcce9953bf4d5348b247c5899cf7c074132add222aaf1ef8758624c5817e9a91c7add833fe5d045e4c52a8cb6e1d455222b5d43a5d9759e6a1748e3671e078775abd2c3515719f1a91dd95d9f614ed52747be912b38775c5d3afc67c2e8fb6b41e4391d1226628393f5e57b58f11f15d7e921dd2a3a458b927ab4d25471f8b5d2af33a9c97f433ffb988ad6b86e63cd5946bb64f88e4ae9cf0e3473fd66e022a7cfcd578ba91688c4f57bdbb7584aac56a3908171efaf7c9627f66c247e2b4a22cff5c9a45befb0cd9b9994473b))))
(br 187
(br 123
(pk 7 22 0x33c944b89c5fcfb4d72ecac8237626421d6f2de2abc1bce5d41d360ded62a87fb7813ae1544707570976e734f9b2ac84c81575b0b6111653e76ab21b01a6c345a1371ee45c8db029b2e94ff70df1465e25bbf959d9807fa3fae4cee7195cc8a62eeca80e840eada29fe6536dbeb06f1699e2b9d37d6921a8900cba76b8cbc8098100caa9e8f87)
(br 119
(pk 7 20 0xeadd1eee58e0eb76d54573b2cca3f6cc7337b9dd226dbd14abd6f23716e8f5b2dc2b6ccb83bcdb765da7f973aa3716e49d68f6510e5903cf9e057e7b95d4a9b6493716dcc1512c77389873b76cd4e2a653b3fdd626e3f381628abc9d62615373ad9476db07)
(br 113
(br 158
(pk 8 25 0x5b82add3f0e2d1bc28830a4c14ce05e322dcf5c2714b7e94d98e9b2293a320ea155e071d1bca99499098ab022132e284dda05409c41fc9b33162b072a265b1f9c2d2ed6c6fe2b7749844181604573c6f7903a04da2a20c7c052d0db9d9edb28b308834ca5e62cca76e587c556e6e01e29963e5d13481e314562d174ff07579966e56484440762ca8565443765bb4650a65e7902ce06329c4696f454c9176669c39763630f6b9dafce1a4830f84c2ecaa96e2430220474ba0b36e2157d34c257dc534da22a7077fdce4e8391502ce25b669b106133b532cf43a076c2d2edb68ae2719a2a076f53b9ccb8de3e62edc419b8d)
(br 200
(pk 8 29 0x38e79f6149bfd1f59667958833099e066d9684ce3d20d7230d90f6e5b856062e8e8cbace8fe54031518101f7f4384dd336ba178675961116988de0dd3b2c262e8445af33e53f38fd6f658fd6f55b74155efe5d4a8dd7f16c5e5d5369c26e726bf7ce384b132dbc8ba9aee2e673a5640bf13b933a37f26650509a05ce712e8a88e294ee267d51579621f66b75d29790fe4993af6e7d9159415fc312329dcc8737a64a9b85261132b3ccfe74d710d2ff7e9fd329b1bcad0fa604dbc5d1a4a86dd1365ce8831b3f7b5c19dd1a2dfb6083a76986c559ee4c43b784dc7fc155e1978cd6e9b9dde9f01a6c6742cb1c46d9db8d)
(pk 8 29 0x36752cd56712c4dc58b6cdb33737f5ebe6c562379f535ced55abdba1113aaf84d14223eb4c6ece339d74fedf263646e07805d6d71a964df7ac8de75cdc19670d92ff66fa4e92c75d970db66b27b7e49ae05cf1d7db6f6cc6d033982267c71dbaa3b45a2ad9a64e7e4dbe225fdf726847df6725a7deec58f8ce6d1df25b796275d0bcb88cf5e7ffdf3622225ee964c0f57c7d05cdb9b5c55cd7264633aac59017fcfdbbedd01e5ba69959df7dce1a2dc9abd35c869c870fb1cff7eaf7c0bc369f73b1fae0315107f164d72896c34ba9976c62ff6db0881e0f8b201fdf1b24b40a1106ac99d068b0ed1f2bedb925d67fc85ba0753abdc98b436db2e85d2292d5f2c9974ecb2eaf539b684420783c07e710f9eb9fb1679d00ecfff0184c0737739cc4ea0ec521c3)))
(br 103
(pk 9 30 0x409963b1bc4708e690a76604c78f0abb3cf2079d0511da5fdc950aaec69408aa3b4c96c4c735d9b4f5dbb704c3795349096db32e9d987108625b6c6edc4b11d8bbdb9a734536f54c26d997671dca1e6faefd1bd762d2db8898efd3e886757cb27fe2ddd9f458561665efcd32eebac983bdc7455ede1f675cf73a923b1754efe5b8efb5dba077103b16516aa265e8da2dd1d453ef736cd4bdb6cf21d8b5a8a655f5b736ecea1bedc2a30ec5883ee4c5eb5d96366de1b52edd32ceb4196f1e08b98de072a9c4c589b6dd96aab5a2f04dda6cf3c6f927bdbb3ab2c290fd2369599a763d52c118a073bedd256bc6aad8abe9acb3690e143f5b82b2d976795466ba9c28b6f12f3c16effc32d38d99878994eaab9658aa47f6414e607ff338eff4a362db6d98f9dcaddc45bcbdd22b0e2abae153b7f37195ee9f0dcbb5d9e994d9fc651d6dc827964f7ac80eb7679fc32650a564b7653fbb5c3aeccac9176cecd9994da4b1fadc149bcb1dc0902369d90625e92426709b931d92f163666f9e1976bbb22d184d29b1949f6db73446e060de7c843241865e3462ef106f58187e7)
(pk 8 22 0x513ffb216f2c1fdb10e15d26f71a331e48eca5c79d934e7a64ecb9a6c73438597bbd4ba954f534a64a31556cffc3b71130e7ab9958cf1645b33a42f7ba29b7cecb6536dea7633eea9938ae4e30e32a14515f91722655975326e0a9b62c62c73ec3a81159ef1e7f399c9b2a8c3a92379b98b8f40bcdd46212d35e5368f253ab162632fa8363163f5c9ffdbb04cba3f90994562d338dd248f4f89a64070e9af261b269aec74da3d02ff168add21d6190b3dda3fd1e7f8774874764292c715ea80ffe9baea3f4fa6c470fe64378bcc58547bdd8e2b39f111e7f14a84b2a889d4b7ebb9ff68b74abc9fc767d8ac4f950f86e154f7727f659b6690b6d8e1d07)))))
(br 103
(br 215
(br 118
(pk 8 27 0x1dcc3cf8122349364af28bb22759423996590e8be327ca4c2a87368457edd025a7964dd319be7fd41bfaf0e8bed657eb5c5783e2cd54fb2c41a2f1e119b209d67f1bb95f8a4d965a80902cc5c07c641afcc20d5406cb1516b5c526c5b6b47ecc2a106d97f316a3772cb6e99d8d470b211238d54f88c09549c5d8b6d643e322e0e5ecffdd47bf4a3af1b2ca4fe89fefe35dbc246d6d67697b45cb103a48b5d76988d8d3422f56593fb30b597dc359f088265edd2bb0391c5dfb31d8bbf16358738bfb2c6aee476238b80f24bfdb364299602cd13735f8b51cbbc09cf82d181161eb8de4fc397b6b5ce60a07ff1367c1427b63798b69d4bbd85b36536b4f9cdad751da6f742f1778193f8cc599ff4366bc83eb)
(br 162
(pk 7 26 0x6233e68da84261b2b0c7dd471d82ddbdc5ae03c964feab0fcaae4d3e4b0ddf89ae55d897e57e6f3896429b7bea84b6f232bebff51bdcfd701d34cbaef74d51b3cf6f651bdcc23671b43e8c5bccff512f9c6dab75c6d4eb746d9abb12d0baa88a86d35d475f83f6fbb3384ce6e4dbb5f135d97099bf8ff8de67db21cebafcac1)
(br 184
(pk 7 19 0x75f757affadc4079b2bf660a2a10975c62f086fcda0a2e9d9d6f77f12c5d1686d9701d95b611d9c5b26dfe085a6d92f50aac725b54b725b758af95464818722f3b1b676d4f543b08dace11d5f58e4d8ea04b908fc40e656cdee617fe7)
(br 63
(pk 9 27 0x5596b4539b4eabb549b09765dcb5b5ccadb62d058db302404c3936df7ac2cb2c8551742c8ec8e16b11cc4e7496318e9adf9e6cd0bc6eff71868cbd99e0b9637f128c14b467ab39c748be2ccf089519e7c93fa3799dccc588d0220c2ef58a262d94c5e30b7dc978e6c35632409cd8f6ccd168bb3c7645c8b6d99a2efd472fd3f0e8131c75056a43a05cf05b238f38449655e156048ade379698cba8f0ba3ae2b788e0ad48a54e78275a7d9cf73defcec15ff93ecee7ce8de51c7456923b23cdf9e82733508e2e47c39fe03ce7eb98dfe464df73aece739f1cc831e6a39cfbdd470b24708d7e923791d46142316b57c7e877b88f0263150d74da050e42f457bfa84b47ff847eca8d0e134533fae439599e6a54fde7077190e6f938f64cc60ba5ed6ccbe22589917b78473671c7eb38f38df173ae05249ff53acebbf4d88b7a88e9945d2766158d754a9dcbac293e2a7657d17462dadaae26f57c107)
(pk 9 26 0xb67261d8ce7aac67737e925fc9acb886ecf71de37f8c7679df5c6f40c5c2b048bd7c6f57d8c4c82e767b1a7caa0aacea8be7b9e8c7f637aa6b2d365d1bc14131db4e2e2d0ae04fe37975a8fe316556f1743a32c533f9dc49795996d4675fc097e144d6f13eb0d56e40a268b9fc73353b0d9bf09e383a3be719ccf6f6d8c604ab088b25191cd995428b54b6fd33dfc268a1d0df8b6abfee46a116588e6c8b4ba6cccf2a6adaf185d0ae38267abeab518228a3eb3b2dea0318b1db3738d8fe6f16d8bee4cec240ecd8acaa16a6cba13eb1cdd618bfa1c9bcec241d50ec24e6e7ff1ce73ec819d7fa8f1ce042bdc9ce0b461060ad42d796487317d6e70eaf52ef409aa1552605ee71c6ca1f6cc775b3cd4778c316311a8e3f7ab9db68f69a04124d8ac103b4642e71888d8c2b04878151c876d1d91c3554b0ad1845364ea7d8e0311bef8bdafc966a2e9be6bf7ac2b8b8cb5ed17ff0acc932d511c747fb57ad35fc2ac09d7b67721311d0214420acbbd60bab62617766ff7722b8c56bc705ea10b2ee4cca8145c224b0986547ce055c76d620c477f9fd322d6ab5998e2631e74fb4ea0a2e8ac91577e656da053623bae6d7ab66fd3b07)))))
(br 222
(br 155
(pk 7 23 0x24dc141d145defe2932d909d7c43a18c38278e4fe591fd8b9b1adb8d4ec6aa31f8bae232277ae92496b33ae323eb4cce370e8b484223b1fedcd73ccf11b1c85b34fa2e6b1e518072acfff2123815c4e4eec4222e633c1)
(br 165
(pk 7 22 0xeef31eb43b6b0d9372d999f36eaa1bb65849a33e0345c8bc13997ece438eda90eeb0c7aec6da45d3e03f5db34d9d607874ce1bb65046b9e03a305943bae043739baeeb51da6cf3fb74853651c0a485)
(pk 9 27 0x31611977acb7921b32cb0bf4d45a1971748239b40dff58873cbf9267c5ccb57a7d35cdc651591c31726fc8428148746ec6cb38d9496cc3676308864b45fa2d83bb28a7f11fae2837f7166e5d714705bb1d4d4d9976303a48513ba70fd34154ee4d5f460d844cf1d1ba837499e845a1be3755204280a84bb23b533a49c629d6ed871959faa579d25b11da2d5b3638ac15d6459a26032d942215b145a24b53984fe2e97e2aff9dae2131bb983a87359bf84dbdb8a04dd31453981daa76c12bc7663f3d76a73658ed1212fffc7f0a8a30c0864ff5399745071fc6e43852168b9d0b2a79ae0abc5aa5b9b90a9c37a301c4c5d453e8bcb7488f21cf37b8163a65365fad8ba872b30987515d207c6479b219768fee91b8b515c458908380e265bc0976bbc7f215d854395e9b2284f16c64dff80e17b93aecf7690ebb75c64eb96c6e2e84d7f47d62debc845553abaced43a8e8122ffe5faef10e527dcbaa9aa14c5baa859cb221ffc8e055394f143216e7d1996e75461bdd88d7eee5171b50dc8413ff2fdda5b144551758dccfd04c6c7f2a11168ff244ea8739a29db0617)))
(br 208
(br 98
(pk 7 18 0x25a4cf8677d4634eaf6ab744ca9daa4b0963421aa1fd0df4c2da2e066f6a8c4474d65028273ee64d491be78438e73cd5b995f7c2623a7d9c424fe31f10886691633b3d972bc65d9ce7426a36e2d3601ee934c4dd1fdb)
(br 89
(pk 7 28 0xed6a656db6b2f66adbb3a97268a172d4bdeac6bb4d908d542992e422d14d7fa8f9dba1bc795270273b1c8fd3cf248c99e507247425c947a05a2a3169ab3d6c676ea68aa1721e903b9e375662de5e30abeb579cb9749ce4190b9527f3c9bd3357f13555b03bc314b4fbfb18b5d2133b7b2738cffa2d37c1)
(pk 9 28 0xdf9c63a1cf2d9cdd6e90518f6e826574bf82d1bf3dbb7667a17bbb2d503845ecd3ee700dcefbec5b096dbddaa9f0f851d7317b8fa4b2d6ba64158b651fcde418c2d469e7b548e0caebebb4db347b09d78b88e25854c883373aecfc63fc1187a7b90bbc75b92f6b74c8d90515217f79273eb5c076a37e35102b3a9b204c0ba5b61bf161fd6e607ace6823a64e3328812d855d8fd8d05d2e703bf4d4c2993fb740c6f02b3a9a3ef8e0700c15a99d40e6f9f256bedba495b5d94e782735de37882cf32aef92f7364650ac6a2c6e939bada207eb97685db64b57d35cc422e6cd9a6d46077b9b72b552c47d3473c970bb7504ce4232f3854645bc66cc2f722ef1beed8b42ed536614defc6983bb2c649dac35d8c1ced7645a8bdaa51177f778832f63e9aad67418936ec63ea837b9a51ed11513e516a6132c5ad133a680ced0a324c227ca269856f0de5b76177b79a615b59acc8652b2f0b40fd6259b2bf6cc6f1fc580eebe32833178e3cdd360ce9b9af480b256c51ad92d2464db31ddc13d5ee6abf189b57642fa22cdfa37d7ca7ad6d30c7bbc964225b7313)))
(br 118
(pk 6 13 0x10f32bf579197f964c606689897fee42ed93ac8b0bf47d3b46eccef71dcf9d74fb09db2dd3e47266edce0743ffabdba6ea7c4722ccbbd4cedb7f)
(pk 9 25 0x1755f712ec4ce637b520b19c9e2c64ff7f1cf7e64c1122c37dfe794e765fe2d15aaddc447098d90e84fae3666c6145f8c6a5442a751f390ebf09c91abce2ec1109d82effaedccaf5faaf3ca324b3d8e22d357908ba8f4139917dae73afc3ed1bf4cba0a04fe3b6367081c7e7f5075db34cfe55bfca8e75f53947ea67b3b6c2363a9d090b9098903ce4dc10c5fea721175b6c6032fc8facabd99476591d62954c90b1d0ecbeb855f55ebc885931f093aec27acc711bd16d993665f5a1db36c9d7827a8fa231fb9d049b9c58cbaacc44ce2da922c24de22c623eaec22af9c9ff99ca39191c3552be42e231f5271c623b2169843963b727567ffe9fe5998f4e1f59debdae967552f7ebe65c16bafa7174ed31d76846ace6fa05fd47608b6cedee8db1138927ae844605c45845aaefceb5ffe8879c42fc9b9ffc5b3f8445acdad3758ba610468c852cfff53fdb6f555ee925069ce2ab539d8386eedaad0abe7737642f7ee4c7addb6dbcdb099bd4faa2ff1b9d9c4b1fb9ce6af84dd67ab6b6dba2d771ffd1)))))
(br 96
(br 215
(br 113
(pk 8 24 0x9c5abef7c569b4d73b7485b5a8c1b8a364093fbfcc5bdd960b7be8a5bc7713162585175c4da2255b6c85040969b7445e1205089b4dc55b65a604b74222c8da9f0d8dbee42edf6ac369bff8148dbaa3c6211186db5b6677d848ce8596eb8e8937471fc6ee96d994f22edfe18dacbdbfccae4c126f154d99615c54683d72bcdae28216496a3bae572d88cca77336811b989fa9a3becb9374458a59353a1102e38dfee8bbdd72758ba3366377264b63ff03)
(pk 9 30 0x4ccaee5ea619e5368ebdf36a7cf235dee58b66fd15c45121ef17f2f5dd748a8e337874763d4119a2b8c9a7e08df8b41d7f5b34237df2c2532c37bb663115810a82ea8c351db5a65b157c962dca15f8176b5dc995f18ac11af7d5e87c64183aafe04de6d0ac56ac120bf83a83666e31195c22ff4ca2c905029bb0efe5fecc7ad7c84172be199f20eab4477ce6f6c7368b47ef543a7d24c27d9ebce6ce2a271bfdab173625c908569d5d224e3573cb281464de63492a4122e8dc4c58fdffb0c067b8241b992691e337ba47ee0f651df3b2c451d9751d79ff1e32ab5ab8a37386f1ab58ce88ef71888c76e97f88947c98c3c44bfd1b774ee54747ba5fc06c23179b597feeb91ffa2c65eaf51dbae71db6f54870573a8e3f659bd526db32c51df4dd1371092cfd0241556d3ff08b85c3f9a656d845df82c9897e46c340a8e210abff0d0e4b6faee414bdfbf37dfdb4ea175b43f45c8e6191e328c0c09a06fd173690bcc22391fee9f2fca884ec2b8674bfe3b5))
(br 208
(pk 9 28 0xee40663a8db61feb32b18b4b94bc25cd69972d9bd5ba28f91a8836ccde97941f98908e033787e779469af58f2683f0ade65478e8c77c38a8af242af779772877588e6f8284316d7fd5ea36e9098b3ec3a87c731e6d6e3eca8bc8afeb5beda2e238d55c572a3fc7a4a09975441f17106b763b66f74d7a8c4470f88b01a7d7e7f19d0ae84fe9f85cde7618a1cd523a7d756b33f4ca0316a4959abc22dbeb8d55c769ac6bf370d47d3e8f4902e4f92ccb75537a053e3557053eff68785c4f9bd18b2737c93eeab044d79f2b8246a35374133a0f988963719d53d35deea32389602ffc2e77c6b467fcd7033ae6d53a1c62f70d94fea5399d1d9f6a7a8d9729ca79b5e378ecc6ae79a3c70dd462937a9f6a9365bf5b66563a09513f6c34db1c0619d047fc2a5e08ad9f6af51f58d46e4589936ba178745cee68c329de4c9a45b8c652390fb321edc0baa117c64b699ba644cb632a8c75369105471a2f040a84fb1f682d53f96c144195e26b553fff48b8833ecffaccc736288dc5bc318a453222c675a7241324adab975772d5489a8861d465c8a2b557f8ce82bf5a6992de38876a76634484cb94bdb33522466041bcf8a7fde36a8c4ae421d01b1cfbebe7)
(pk 9 28 0xadf87546eb88b716d61d50ef2e74db6662d362d68a116a7a3eb0d48b8f1478eae3f7baa30308cafea51bac767ec0e04a725b2e6a80c0ba2aa8b1c7be2d71dbcaac322e8eba56b9b7fc0b96277cc2fbef235d14b5799785c573fdaa1768a054f32eaf5591c579515607d6571fe3ceba327e9d1740c120b1dce2e98ea74bdbaf22e88c41f58ed098b40eda9d17befa4b6c6b564b65a1147a71357d3dd5ac3b6a5d3eca761185598d8ad8b3a33f90e4b7ab6c5d7bafdb33f60ae8b8919721eb29cdc213bea325d5bd7c822777d599725bd46e6aa7af946b11ebb7a27ed0bb6cfb3d4af248bc4b4ea4d75662a27fff14f9f29ff65efa7dfbaf29d4755172605c8cd44b85c891912d6c43c96b3423fe8f394eaf0b2f516b174766da5afc47dd3450423ff0479dea45f742aae3cc5cae827a97508b7d6175a9fe2e3)))
(br 175
(pk 0 0 0x0)
(br 89
(br 123
(pk 7 28 0x3aa875b3765aa2dfd85bb38aa3d07a643a2dfe91559864423a8cf3e79ec903cf8c6c018a9f63689ee42b1321217e341ed9a653e217138f30b1a894f35bd97b2d8b43a8265d6e959566d5af3b4de27e2f59326245e265)
(br 201
(br 109
(pk 9 24 0x47136ba8e11ca3c5aea093f14ea762faf53d16babaa88351d33b3136becfdc2a658653336bf72316db9cb106bdf3536aeac25b232e6d70ef587786d1b4c99fb754ef51b84c6791e8ef78f4d98b1ffac2604aea62c761374bac5d40a67666a3ffd81de559fa6c563de3dbe9b2c5a6d75c25d6065dbc827245a62f3c3a1094da835643bc5a1d09add32fde71d81deb78eeb8ebe7cdbf4d9d4ea2bdfc0c7d24d0611e656ef71ff16cf0cf399e845ae91d932c7812ee3ccf2a1b974a88f24efab7abfc854e6732cadd24d955022d1f56e7da4877bacf2b63b8a04cdc2be58eec9d9cf2d8c5c9e731c5ab72666e28cb8bbdc5c30dd43249e73fd25fc93fa51d4f25bdc7ef573a08d1f90ffcefb2adfaf3d62dbf476f57fe88fd96b373ca83217a8d96a9f73a7d8dcba393ab25a9ef7275ce371f55ef503e17)
(pk 8 26 0x2b19c62bf40e784dc45d2ffc99f4633f498eb633cf91e6d7dcbdcd953afdab9c45b161133908bae94791c26e28ba6dd751cc8d40cfb22f11cfee265ca35fcfb3dce6780d7ee2c5a66ddd26e16c8f4727dfea355b6b51d8e2b65a6cdef28f0ec53df66228193adadd25b16bf49f316cb617f5bb66f2cf00d078cf611575d07addfcb799098ddbf6996d3242fde906feb84e288314993a83d8b6796e8c8a6ac1e3b8e4bcfe6e791b2fe1d4cb1d6e624f959bff716e848ddeed48bce34ccee97f0ecdf58550baadb34d9a9d8628f21787565b6b174fb51d2213454c80dce5b0eb665db9c8f24ebdb))
(pk 9 26 0x60a5b659ee47015fcfc83c372a192d9599a536421733e439e1a6dc01953ec4791029f676351d51c6aff8100c7f4f86575488b536d3a875346ea93518511cfbe76cc6f51a240b1e8bde5aa7696d321374875dce38febbc586c84546ebbd43a9f0bb6029bb3dce15ee5aac5a6a2996ccc25ee9abf75dea7d812c596d329a899d3fb28fb05f65ee93ecb9cb42ed56da65fc226dad9b32d968ce0642f354a8cffa3fadc62425a9aa6e27fc8a8980b9e841de70acc0c4196d6e9b6cc85aaf2cf73b2f58cacf40c907685fb20288ef740baef54c9d99d0937c9f632f58cbbd53ea799d7ef72e5d2eba68fb85d5efe0efb28921a7108e8cf42cba328344c91372d8e5661ae9941e612da6d6ed17fa9c5aeb130abc9e4b4d413e924b1decf4c8ece97f7e9b801e83da29a2d757c3bcd99778e5d7091fa64a88c23a25ada177f2118649dc8fd94423f1bb44bf672e419393a7575ca0cc2d98fa9f68959bb25cc2ffa22435550623997247efdb49c09ea97c5cee464693934640898a7af2d75f3e3)))
(pk 9 23 0xc715c3ac78babf31dabb2e20a2f1dac50998e7628d6f8e7bdf9cda6dd119327e11bde3db611e096e1fbf81c09025fb5912052267e3b17ea399fdc5d2ee4fb62c06131db6d1505ba9fd9857c7e739c6b76fbe7fc165b6c032291df8b53ee25fd18067f9ff46f38e22ffc89f67f25e996e9b731023a7f4c833153ee356454de2c4542f757ce67f62d3fb31fd475e12e2a6d07bae22453fee9158e42db3ff4f5857bbd9bb974fabad36b833ee0ee38fcfda6bb932758ebbbf3092397f32176a88f2844b8be883fdd41ecf15147b4484772f0122a2eb1da6dfb077bf8fda647f464b85c73a677461f5234f8eba16ed7843d71d9b43bf574844965f7c26bffd0331504fe08d2caef5bb3ac072f2eff4ecc79244c4b6a5d9ff3c6bcffe1acd2e042e62ef74db74fb92571594f258d4ba9b75cfb8a7ebcf720e85abb4dc0df92504d44c6ab716bacafbe45609cdb98fb47875fc3ad37970222fe6284c8517f64bf399dd5e3))))))))
(br 155
(br 117
(br 172
(pk 8 21 0x67b0dc546c2512d55d88e6c86c6e1b86e76922b8122e4763466bb0591f0eda97632eb4b2be2b7ef0cfd9ac3ee8111a5d357ae57c22eef51d768f6fadb75c2c9aa620d2ea1c8a167f66a7e11ccb81d37dc05238963e1b7b8c56e677305d0d2b42e4eb7576e4c223ea1d6e1b07f09f503f23a0a6977078cdd77ab67fb47b0c349d47ea2ea25fb23bd774961223faece73b596c55f5d5ee110d8c50e6abb9f)
(br 158
(pk 8 31 0x7d02292059740a2a1b193501ecf23a10fbac0d33ad8baa8fa211b07db2d313a5822af2586ebe1f45909d23fb984d3c1feb834071ff50346ee77bbac124e8fa5b45050bb7567a483e925525896275b8659e922efee687e3532baa9b2f50a7514784f84812f76cc6b361d591f9142e77c9d45c6875048ef41e7db935d9b2af612336fabb85d6a4da7bace70d5707ff61b26fa81751d0f3e0f89c7d1df9f69817135a7ce9d449745bf6890881e491f8c8ac9ae1113ba4d5d64e9cfc82364c494e915df65c1b5ecf67)
(pk 8 25 0xcbb890eae12898287758ccd5d23b738174845ab70ee12eb4492ca6dcfabb65ddb3fd9b614e70bad6ec2711ce376821b1441d5578aabb8cd0efd8ecdb8b2432ee4c2d176ed172f64e328bb7709c290ebb877876fb6cd24666e1aa3a5d0ca4bae0f08e2e8470a56351f27c070a07fdd764b1f4078b730845773e9b1f40792fae349f6a20a1cd67fc82cd95fb453ec3a33034deb2872a89d96ce28420ebe32a5828fde43f83c9e68af32edbf6823f0650485a6e94391cae334d8bb9b8ee0f6cc371acf3cc908ee6792b0688ed373850dc3668320df59f1949f9a071f6702755141eeaa33e75d61744e73a6ec5cf9a8fc149734366702a17df0dc8e0fe1213a6e8a9b174efabe19565d21fd502e81eeb8fb0932a7cc283d12d50d88e732b8f)))
(br 133
(br 119
(pk 6 12 0x3add7564614d10635766e8fd773edeb24451a668922cd81651a6841ffb0cd91b9e0d56477ce669b57dcea7abd127da4aee420b13)
(br 121
(pk 7 23 0xb454a2768a34626d549aeed26bb0cd7718ba514bb6d0be97233eabf96f866937d9fe693fcdf328937ffb0d170575c7d451d82c845522895dcfb09f1791cec3717f44bd56ce775d5f01ebb0dacefef291716ce68338d8a25b0c1c771e11c6e90bc6db9727d96c16bba68a97666916ccc2891d2642a6604f9c169aaf21549a2e5ed0e73f596c418d39dfe3a0d67a3)
(pk 9 27 0x2c540ad909fcb6fd66379d8d74874156f334781a84ce9ac7799d358b48984aa7d6e894bd07845d2477a9fd90859ceccd8706b3bb61956f23bd121dff23c3512615666c41587a4c91439353e925a8fe27a86f10b3aea3546612a5667c159fa441584c3adc752682d27c8343f9a677f388deb72f61d45d0e8f1ab62e41bcfd96b7158dbb0e8edc4dde83cc20880f675df543f96e6c62bf47845226d354169510e599c23b4d470bcf38b08c2677f1ffa468d882c8e9a0abbb667f8a711304c8b3454156e67043468a223effd2c2dff82e2764409b7df8d90b068e8df0e26c35c999cde224e9778ab2c1666368ad2228a29361777072646c9778b1a6eddcbbdb899acb094779fe2b312eeda0d131146b38131b7e15434266d43b2ccebf6122133265c631e363fc690aee4ea44dad305e1f589d2bc4cff8b5dc4160e57c17760586d5e6765c7fac8fa25888ddff03cd8960b7fbaf34bf348d034b745caa9b7f710697707923e935c4447fbf8fabbd6492ff0e972bb82eeccc8b8c534ef9627dbfd0e1da310f37d689e7)))
(br 123
(br 103
(pk 8 24 0xdd3539a293a4526dc456e6afb7856848a5d03a48b76f2ddcd9cddaf08d5c1b11c4657e7cc2e2fe43cd1a81c5a114d2109a2a7cae7304c65c4d9d886603c911d3a238b8754fbb22ef6f2f6768fe9aaf1a53ea309d06420cb54928b88edd76484b7203eab0dbd5c132d04cad0e6a378758a6d8fe134faec33ce8a438b1458b4ed365accfe9f6c5cc73e211d1708a2a7cba54258cfb901dc4222375c8babd083bfe33328b41d9a5d0fc9bb10d88362d2f45c222dcea212a9ab0e6c67c6e8ec501c2e9176b464fffbb5cd9131dcb2e6abfa1d15b132b38267fd1a28b4ca9a67e70a8defe5ed9d50e2d0aa3a9d27)
(pk 8 30 0x1bae71522eca3ac9b3084dce6b0f32af45c5f8fe283a83e1c9c7f5c89f8aaf45cac4fc59239ab9ce8a2dcfb0cae92660ea7ca8d84e471f64c8bbaa266bc5a317ee8d751ac88750b90b93bf6316e9b5b16cdaa1d99ff7108ccdee359f5bb9c2ab77f85d99189fe6a474fbf8a3cc92cdaeb9b2fd865ca91c626cc75eeb741e33423509b9c62238b4fb6cc3aebad99536351e8b45d75188d90962dee8bd36978cc561c7f2b2b9361b438ad3fd619cbfe761bae6eb2e85c8432ede5a1517d3acaaff0b4fc4c89b50aa3a317d66b0e4e194e8232a1d920e05deb22615ff267ae35eaa2dec43a5dd94fee24e9f0c99728f9d25141d36f715cd))
(br 121
(br 173
(pk 8 21 0xd3f601e84b59a1b3f6d926ab8afb62bfa93594fdba8934fc620395e27848af1ab7329a91c1b39ebc6525dd9df363ce8cad9a13ec6683cbf0a1fcd2b8d95790905dbdd26934baa7bd40ba25e41b5d8476557a5bf977865d9fb9aaa203c9a3b37416fc9b91959732238c4ae961870911c367e7ed97792fe8c2625d3cddf5bb91aee5781e25c573ac32b8593be25ee8d881f349acb89b77aa213b7e09d79df05c05cfc3ea6fa97e9a03cfe8a65c6866b75de8e57b6dba3611bf61fafebce74625e133b43bad121d154e603c153b01ecba6a167)
(br 103
(br 222
(pk 7 20 0x3f976ff4d2e9bbd92ed2db6659442257338cb9d98489908297e376fdfdd71d8418dace43b65fb09bac253e233484ddafaa62d6eed12cdd3b8a017abc64cae4e92c44eab3414cf4603a77fc545a3ebbbc4ddf4d916a6e55e4d2326bb3b542d038ef7514dde24516b8d49a3cdd5da284d17506e26a5dd7a8f0919c766ecb15f9d7db9a42f54988e6dd7cf8153e673337)
(pk 9 23 0x75ce4c26f536ed92c8fa23b9d0baeb99d3246311f8ddba0e90dd80ea937387459ff87f7e5dafdce8c4b101e2597e3aee8b357bf85783aef563c316126d9f065cfffd762596d366fc7fff51cdadb1d97eb13bec301ee4c7d393eef3fd9f74f59f0ce76221b20bb6d9baebb4239d435e4f92e68841d1bdf8c4da217379ae7a34e836df8a4f1625857100f6eb93bb3741c1b11996534af23549a3d3e31bf6ccdc03e2e727862c48e6cfae39d9cde5b6ea2b8aec44af612116ed7c8a85d340e115d9dc9da4b2a0d97ce5dc78fe9f7381d6c5934b739b2ebb0d145d5d8998be23e9d69f3642213af976e22d89b16979da1d08ecb7f0bfe1b38b0ea1177d75790847235f8ce3f3e867ebb09340f08db209999c44e9b8fbfe3fcdc852c2301ffd6c75c0f21258fccf14e24d2ea28cd0e57111b3e21308a299dabcf4759))
(br 96
(pk 9 24 0x7e098bad476312c514a31175d867f7ed46e3175d0b8d265c2ca8ec32ba74bfb72ef4f096e702e6732e8a31714fffabdb5ea711d1a86c7ec5b66eb8c5865fddccbeaaeb056c4ae84424b19c454f439ffd72e43b19cc859619b3f51ab68267eca5f867feaf32e2e8f7c5981742ed8ab5a2b8962fe0ccda9605ccbba55acae8f6c43fa58fffecad57115e28bbba62c1d4246234a645dfd7368278625afc6d473755cddff309f5133dcadd8b48851973fdb1d6119a5b351c54d975e8c3b35199f9a4d8bff1aed61096bfb1addc47e1233289aa1d7d8c5861ad1bb91dab8ee44674bec84fc418a3238cf5e3753c62ebefa1533a6b6bd1cff573b9d9b74bfc5cca7ce74cb8bf814aec3dbac8751fd896da3f23cc414469f13f59bbbd4a3bf212c9a2bf6b722f97a8ecda9f42ee711711748febcd)
(pk 8 33 0x872fc3b39e655f5d85f79d7ed557a9e0beeda4552623addfd1e5fa11ffa5e46fa471d1761c3bbbb50745be71066637898ff6f1768c3f3ff136d46333703ad596f2f508908b476db13aadd944b1946f34c3b986613a0b7e3486932b2c6204b16b719ba7761c46e77161f58de3b5723cbbfd96eca0be99cd0cc5b9128b4fb66571899d1f14dd07eff08ba51e1b0990a745adb0ec3b897b61a8c6921dccaeb915))))
(pk 8 30 0xfb0ababaedb4c8fdea9f0e80b32551715994761b075bb660ca3e6c81203c7d18baa984ab621b5ba652c33071f5d555973a8a6c849195bff9bcc23b2a03c995ec6eec995dde467ffab6d5e420ecebedb622594b2a2daf60cecc09329336e73a0783f470aa75eb34ba8edb139c0e15ea4eee9329f1fe55470aaf216791cff5bbaa9b2db1890b770c5b04736414468ae92b755b8aa0499fb17ad1847154bd8cdb69a1b5b8690ac3eb2bd253e37678cc7e1f11e3c696e65731cc23950ac68556a15ee45dcac4c0991b299e0b8e676db046df6e61b623eaeebb31790b)))))
(br 120
(br 139
(br 152
(pk 9 33 0x4d2fd358dfc4ccd679f7d4e1a33369fb9afe1db664b77d9daa4d4a3df53d35361d945b36a8d44ca7c905a706d35092b86baca7c6352d25b0da67d8b5b3ebc921a11635f8fe9337d537f605dcea172c5c99df308b4b6d51b84d9e3e845753f63e8dc9689632d8c5a95c35b37599757d64f51feee3e268ad18b09a7106df57e539ef96619c50d736854695e3f36a2a2fc65886d77f3edaa131696d9f7616a4d7c35051ac48cc634e8a34a6cc2d9b542611269d9f65b2babe4d8bbddcd448c50e3719a2c924e7976372775a9977c45b889079d9fc965ce81742e58926bd7ed571070bbc245986caa97f1aa8c9b931952c34aec65dc52ee68277fa7bae9cce33bec7d0655fa171dbfa9ec6d9badc9d3aa89623e9b84c5aafb3cb6e207d104e588b5bdcefa176557b88cb590778aa719a3e88bdfeec913303b5434aec6d98b426870896d5f75c1)
(br 173
(pk 8 31 0xc636a9e77ca7f552ef67257b98fd4c7a23b7f1f484dd698fcda230f7dd54b1af2fff6c6164d36c827f7dce9fb3666912b61a676158e1b63424c8a27d05ae6fbb50d96180fc724177a5cd2681ec31f43517b440b9279d33036dd6b76e206db6aeb6532bf68977bdc7f03db361929b884c390e561b453b5ab0d3285c6957541b669b194cd246b8e2d0fa3a7bea853c12d30eb545e24260569b0cec6a35c485eb4e055d8964ab99e4221e3d636c29b24ccda2e364dc03d340ba17698c4b1d10eccb9f4af4d0d8fc62b7a76187fa7e747f4dfa8962ef056ce1d363eb0c277644ad93788c337eb2651596d9aecca0aeb422de9d8d3586db21051d27)
(br 187
(pk 8 26 0x9a554c14938e03ea9723b68b743b673d4681b8eb61b66a10a8ee9c078901d329a6e298ee1c0743a64b6ff0e9086828afaceb0d4495d941d14ca81701ec353aecca612dc101c53eb538fbc41ab72a8bc5548a6c66ad6339b234159e18abbdcf515c7920b3678764b7b328b5c1dead62aa7784da23eb090efb06d1ac77eedced125c834319205d120a0e215b12377c4a70d21eb0edd6cb2e512bb9d60e6ffa05f61d4f48bd475d7692a76130e7a89d9ea377177b3922a65448db8506dd49a3a150d82657f)
(br 201
(pk 8 31 0x217bdff4f5075f8bf3b2e4da1d2736c85a8bb1b8ed9a246a6e5795c6ed9e789b7f7f8d434d59b619d86e5ae619933d586cb876fb1f4f5af908074b3ec64d5f309fd37246aa6a731d16ec075716e779e2bae43a54bb1b835af5803b3a256ecb6f651603c7d5da9cd5a29b7f8aca626273f9fe3aeb48972cfc61fcbbda25709b662b75bf696a78978e6eb1a10abc41da5888c74b0ea05c079977267d8ecae1192b6892e4fb15b6c5ac64dbe937aafeff5b94d043fc999265b4c20712f1a8937bd8da6e49310eb9fdfb6d8c2242ff41271089d6c4cb664e376da4f126c9b2adb3b26dfe8266f71fa55fec6baa08dcfdb71a26437889fac894bcbbd418cc343a11098b456b77ba0bfc84b64c9db587)
(br 182
(pk 6 19 0x4912d252eec6e6141eebb7d97bf6f72e57769df85341c259742ea0c83c75fc43df969244cfdc4837ac76421f)
(br 90
(pk 5 10 0x1095f271b80fd7d692a780f5da2e7f823b3ec7d)
(br 208
(pk 8 31 0x926da48efd4576eb96d9462f721253154ed6cc846575dee1118bfe49b54182adc3f6a0d38d6cebcc8cf8e3937f1b938560df8674b217bb7624d14d6d845fe3f966827690a835de35632d2dc6d3b1d1a8cb244c914da489ace42272a639fcecafb6876b632c482b24282b255c1a53bd9c85355f2e443138c7f5fb50d94b10611689b4c27fcdc33a2f7d98ffe3df02e37e4c1cbf49357ec85e1d29bae2ef1fefc7683363108905b4affd1da85b30c44c0f1093741fac7d678ce1ef8ffa9a0aa93772ec9943a039d876d4b79942612ecdc9b5b99d5efe63ff825fec9822bcdd761fa1052fd9c2b8657faed8d)
(pk 8 35 0xbf0e884958ae338d357ed5d199d8fec20d1301e5c977874a90963aea5757466f528833672a87f677d9bafd8c5cee58cf4f3755aca09ad9d72d721ccb5f068ae0bac5dd9f18eb0d679a08365b93299095d50ead0d6ccd9d3d5d073199827eaec9f636a2e1aae9ab6d94079b8fa6da68f84b332152b350f96d8e0a3eabffe7a99f3cdb630985932828ac22ff75856afe7b66fdbb0bbd2db3638904e0a2bb3205f168a873b42088973407811074243850db371cc27a80f35fc7fc30263b454399407b382e3ed6c82a63d469b5a6ebbbbd5fff0966707e4c30feddc9))))))))
(br 123
(br 106
(pk 8 35 0x11a5a9d4f27755250be807992a6cf5aeafaa0d079ca41a1719c27fda17565be9b53e9d20fdac53f2ddb163f76e660ef09f886cd5362b0372caded6c6a550998bc66651f715c4b920f890cd6c9c964433939c6476c44c883b752b25b107362a2b19e31f62a6af76fa20c667ec2ad64cae5274da08f4f3746c9d341c68a6d7d6c53f2dd94e1d2d9880e466e8fd376e2e31d392c08556e8ae3aa177c4511d1581cca2a8bc418ccce3413a34aa44db816344c9)
(pk 9 27 0xd93d1ab43ae8eb21b68b74ebd7a109475a71591ba4cb7654f902af28c9f6cad57a6adc95d776a795a272dabedb53069f69132a2e1329959fb3f55b0e04885e46575b89dd2623bdc1fb0da4d41b6cfb2baef195188aeb79f6a90e569901d28312b2daebc2a56849642b0aad97ba52d82b7629311c9d777b4cb730a9cb5a2bdddaedd51603885c9a8dd558d5a671587db36c59042a756b6ccc20e55d75faec55450ea1c07811b36cbf6d96c3a1641e64fd36e067c68c5aeab74ef6cd3ed3a8ad17c6db6e8386da7fb2531b0db32a23bdd4cfd45c568bc81dad0e7da0f7ed5a99650bbc1ed3a93a04b0d17190ea2c83d35771188ffb4f95c62d54c92823e19532d3e488ba9ccead51b553e314894f2da2f188fc6cbbcbac3a6d3324b9251399624d4877144a048725568cc753393afd9a8b45642abf63a88c1d669854ea3c60e5bb8e930be843596519d36ad0b2614d388ddb1460e2b7b88d594d2594d8ce9e2dbec2af58a8c9354e32b6d596a8de5))
(br 119
(pk 9 28 0xeca6eaad2e532d9aec52d4ac6b36330e8a229a322b2a5e4bf3c266a9ea561303aed476e40d7c2b17149aa2b45e32b65384cb6dd57db667af0b79f25295688e4f8f90984bb32e7cc442f348a381d98cc2b3fc4d46993778ecbbb772b6ca82b3165451a8929c90834553a05361333d87ac8916ea423ea9fa163a8bcb71ae529dbaff51c90ec4c4db75b4bc25cf57536dad6e0b491d949596e36b230b56a5e992db9576afa8c32d4815182fad4b96f6d17fa69356dca0e518acb6658a140b0ec2bbbcf6e875fe9a16ffd35baa75340a290242dd33a9d16496e920e12a6e05322b75b5514b9564d68c9205b3cb76e611d8d0c32476132d834afd71c33c9098ac55faeb0a9dbec41e52d9bd43a94586c554fa2e5cc4a4536813284c5b6119df648bf69b42f4d06cac3472c08124da254cca4fad8b13f61bdad222b149103bf6a489fd224a502652b02b0704913fb565ca22426098111d35f7d5a165ba4502341f996161b02a2cb727dea3586914dbb95d55d2d94f1c448385885fe9b5c08a94859232c1d460ef11994b635c28c46af888396f7b2ea055b0994dae3)
(br 133
(br 158
(pk 7 28 0x17692978d10c0defb669f32edc21814da5eff3391c408ddb5c40e7e932b324cc902546a21aca9dfebf338d9772203b2fd45b8d3029481611da4095ae41d61ca61854e16070e9380e4f89fb94bc96b73538e9324ccb6d77f8fa8725154ef330874220d2245e4bfcd46eaa24fb7ed4f)
(br 111
(pk 8 27 0x17d369637e769a97bad0253c519d778740ee75f7c2c4ee2db5869bb5957c2aeb4897e5a2703b1633898574e67852feee8a22f57a69b4144e775902c419b28a2b65aeecf48a6dfbaa1b4268abf760aceffc28a69df48a5e61298af9ae4c7d1933be2cdaccb720a8bcedfaaf845fe7f8ecc23665b5436117f83ad80bcf03c4836bf32ffca76a8d355360e1d95bf95f22e96c31fdef750e9037e67c880ea605a709e3)
(pk 9 22 0xee2922b20e9213a74b620efdbd97e2b2e66b3c65df9c7ac67436fbe3b810830cd9725365fae4263384c9c03ff5a62d9fafee3fe439fe5484695a889c87bfd518b9b2b25deff5fcd81f509cac89efc07eb32c6df7c69249524fe8fd133fced4d0ea81272ef2e4ff8b8d2cf0efa855fca21596caa9627fbfabefbe21bb8fec2d5098bbfa93bfbd9159f501cac36130aae3fe3fff7545dfd42b7f2ef242beaa6d618f7d9c7ffabae81177439651184ffab25bec9342c2bf7d6e5ac238accf8132c372487ac96fba1124cd06657ea71bf14f6e4eec8cba9ffc9254a70a963242ef7653b3621cad7c4702c6c9bf53feb2106a7cb0ad5948874b92dafd6e9266ff76217a90adc169f119b497fafe8ac5add4d0ac3a44cb565eb02217a8fc36aca1e2f241340a1c8318b2ac25dcd925356f18d)))
(br 117
(br 111
(pk 8 20 0x2b6c5a77340a3225c4b553e6da661dfe0e4b32aea85c8514470da312c6f8ca319719091232eb1886a7eb221354656c872b1b64e2b11d8dd7864c90f8c62333b52f13869fab6af15947b60b8cadb51b453794db22e4ec62b4fa054c990ecb4a63e2d9aa998909677b61a1f57d463a0ea9d3e8708ed6b7772c6655d52208c1ead57b55418cb0e8905409b9356dca2bbb)
(pk 9 31 0x1d6ca89154656dbef985473b228cbaed9b543b328df88cab60ccc8ca3e2b19719cb8692fd25aea68aea05a9c9f2bf5169d58c56b2d9f1d959ab291450d722eccaad53556c93c4b916c2ac90ef545a5ca44742d1dadc83b422b45ba9a756132838c76f9d40fbae6369c89d7db01eb29a65925caeb2f03fd7123d707106ac8ed75372bc9ff5216124b3285a41a6414afad877364e2492e5e1d09edce3754516856492a94f3e6f7c4142aea8830ea0eae42a38d44915b932aea0ebbcc324d191c3f477884f6e4b4545c9f12ca9e2e650e82e4dd833071b80fb6bb152ea5a4b6ab3af5851a50895518f11f4c205d3b753e3af460719a6d320add18a2ec5996692c9a761459c7728422ed77ea2e676e92d8b1dea934e376076d99c2da30766cedb763190bbd9d362d497118abed157a680f5dbaf94681fa31d8dd755306d9549b46dd250ef14c99c675393f359d4d9fa898b4a1b0c2a34d2aa582c906e4ac9284e2a3728834bc960745d322d33dd433dbb7b7658b5387c473b134effc3b56464694d0e8981))
(br 111
(br 158
(pk 1 0 0x87)
(br 200
(pk 7 26 0x4b4d62c661a0a8a02b286e9dd956b21cb53bc1b6d8b7543a8fd4cc3954bf9b0b7245d2dfc222aa2c4914ff2245e4ef584753028995eb624469dc8ca15345a055b5070e2dcd94c275f55108bedcca89506c62da74d7584c22af96f944b53962db62d4199466531d21)
(br 118
(pk 8 23 0x3b75bb25de89317174880eca53997b702c384bbf1b21f9d26d5115ecfb62d441f9321c0f2fdb6ecb9d106768cc0745ceda7b4794fd9172d5b8c2ca8705cb26804a5df83ffdd380f726224881c660a6544941e300f8b977815178711dfc45e1c48cca1d1722f8cdb6508365c1645f54460e768cc17743b9871998d956e3efed3e1d85ff2fc551dbfdcb141062d3b19c4c5575b19da8a5de87728d)
(pk 9 24 0x6303ca65b25d3d07a6c0eacb6c6aa242cc5f737e18bbf33f2a6b5644875de0fe1c8e03a254196d145b33488ee8aeead19d118a8cd174897f0e21e75d936c29b7d5534db3543bd5a331085118faec8ff35ba8bb9d0cdb5a6ddc0e1657a6aad773a03dea20a0ba70877fbf19b2a2dfb0c4732a2e13052b36d60ef44bb2db4ef16b932a7267f6ec996ee4d65d15a3ca61b4443ba21fd844269ae55b3b2bc963f454d144107aa8bb4c26ecadc4745429f26d223f4d5fbf81deaed96e41deee52f453b5172aa730b2dcaafb18d14725a172ef61abcb1db2bc4e9fc4efed9c626deea7efc25ee8db3b672ef75b2d17289baef8bfa71df3a198fffb2c5cee88967d1b57ee4d5abba7c468a3e8cdceb954e2205abd090f5f2be42b6360c4763f19db58657d97122374e3497f472644d545d7fbff))))
(pk 9 27 0x3f76ee2135383807eb151f93a1d195fce2775a01ff6bb0e9fdc54e139918b44d6c88e5ad8a4ca102dca4ea3f989b6331a4e50ac6914fc38675688eff364b00e6f5f1968daa19abeb61bb8987a2ff57c96a7518674b35ea9d53e36c24dcacebae4dc9947ed132ea736b889654ee377452bc369aeb065994e81d66e1c66fe132be6cbedbf108a2dd9c4a77f57b561726d512ffaa85a312de1cf5e2decb63b450b2bc1535aa32a75d9145770da12655e65ea96c3a21bb9fd3e6ed7c6ce84d3e81374557d0e9b0e96dab763f90b555ac64c5ae32b2e1b698df897ffb5925e4bc9f107ea8a6e0dd39da5bff36749b87169fec243afe7a859771b1fd95159c3281ebd0e43cfe300b0b0e2757550d9c52c8169cb72712a874f561046287af1accf8a93e9da316ebfa733a6bb2115184d14ed354ed5f631696f943b007c5984bbcdcd5e3ba18774aa08b0d5501663dde612612053b43a275c559a264ec84514bc550b451d54d8759dfe1692254269ae29646709bbfdd56a6bfedc55fc65dd703cf80b34ce4b4d90d18dd0396f5534862ed8d)))))))
(br 165
(br 139
(br 105
(pk 9 27 0x17642968dfa6ef6b5c936ee26121dfdcdaae91d85deecc73c1aeaed6742540b9c537d3b928b571fa649d6b3ac59fd5d56e589b9364fe0cb9e6ce8c7f761a61dbe98bf50d8b9c31b384a532d0ece43996448aae6e3aeb93f853ca6f189c5de9b1fb50268d7cf6f3139a1c696e8deae75c2ba58c67216a37f10ca5fb7a59cd22872b84dddec6e971bb1173122ed48bc3baab19b89437eaa15ae165864b05b719a2c6b84d7e0acea3b48a6d17765569974b1a09cd6fb3096370ad74c8ad76eef6cc158c5b5e486f4221bf3aecee94908aae8c4efa9362b7aa0b0dd77149252b8736f1da5e6ec71468768bc52171aea0c849ba0f51bc9fb653ec4b8b558af243b2b052649c2bc582414d25bf876299b89faa8ae371658c1b29a2e0ad41b8706fa8a60af292fbe3710b2e35a32fd2c87feaeb8226209c3842ae94fe9d30cc5c163450970c3eadcb3284b37a30dc695e2e92fa9155c536182fdf1961c82d44d7af2bd9db37df42e3178756314506eedf9b3439fc144e8a2b22f058faf5907)
(br 114
(pk 5 22 0xae6aad6c87c96d7d35dd4f6fa911f857a8ce859575fe1175c57408d6cca61b)
(br 80
(pk 8 25 0x339ba6d5f8c67dadfa793542631fe8935e8d6e74adc6b4702ff16e4f560e25e5b875166d6438db998b204dce732e21fbc60e03f9825d50efbe97b16915b98e04de5de1f328c47699922d8dc763266f74adc0b80f5da4536993539ab837aa439ccac6f3983f872daea1f55b8bd4ae5ed97e4281b6afda680f338dce642998a3cd1b0944b89bc1bb281deace51b7d8115eea639b55869d34c8c47e71b700ba11fe183bc6375fa647ee2d318e880bab2af6b6bbbbd346742c81c0ad92ea477df9574f188123c938d8143b1b13a26dc0a6cc38ba364dc427ed42c0dab80e8aa35f82c9a6f6e874db666ce08d40e1437211fa8d869b43baed9bd58d05fa5b73711a058af020ac315db2f29aa375ca6d98cb0eaeb8a5)
(pk 8 28 0xec139db57721d15aec73f2e95d45d4940ab27f318629b408ff7637d3d5e2d4c812313b85c563f8ea485bd427ae8dfb3317225b9a9eb36674672151b9925da276ef7e5d96e0e6e439fc5693040b02c28ddd243dba058692bb81d5d7aaf61b8d3b9248e6bdb1869da055c0ecbb6ca05a85944bd43ac30b086dc6ca6350702e3264165d6cc44e353da6fdb661f61aee3175d2285d32110df902c15ccaeb1c1017cc38614deabae312f6115b86cfb1da05b348a1dfec673274906a64dcf26a073a407a9e07618fda268e985807f266e988cac337410fbfc51779021aee5ad78a2d575b326dfb0e375ba50078127355a2ab21451d1a5750fb0d22d6badd771b1279b1b58749cfe657345c56439fca6ebaee5c96d961524944186f1))))
(br 123
(br 100
(pk 8 21 0x4ca9ebcf93e36ee617212b2096e99cc329025593297b4d9a993224ce817f044853e6d4d6ebb91fe2c624d6e99f95c4de729b5b194dd864db4ca03c2e4dd17264267ad0975aff338bbad3fcd75c365351d7ec333a14d6afc1bdd216d6ab7698c6540bf84546ad439c75484d532a9194d4fb09a6c5d3fb7dab01ffce236b4494ffcd8d81dd99514cf90bb74116ef29da9a61d580fe49be2871fc89389ade1f8c4ab49a4a45e46f2d4481ceba93955c99656d6c329936053695361b730ea6b6b155baab15a5ed5353297b2da04654d93a489b812b9954b18d)
(pk 9 26 0x109cc74ca7d8ba9792cce5775a25fb790375afe6a19532d55232f599c4b6f211bd3a25a45fc81291b35794c36a3fb8a1ced4492cb92933b54840bcd83fa35fb0dca4b339aa6ca469c4fee64e0d30cca1a0d7f7299c676f01da8523a8476e2c43e49d5d36754cae13b9a2fa4ce275bff64ad10e7fe3d60744b4986a058b25b0c0761a92995d28fe9f2b9ab558b03869593e291aaeb54a65792c631645de524dee0586d9b2e2ebff16491a420e33c4a440e9d4bcb6f2611686d563f4cc3884c2d41142e67e54de306b9994996f1cd3e9aaf0b2c372aba573101fac03b19325d195ac2e891930778a897b06dcb2262e1c9a6772cd9dabb0d2727f889f6f4a492b133b4dee6d515a445d710dc977b49994ae5190a5e4394c91a0de3522ee4262e8acc76639eb3a8122ef22ebf82c82cb9a45aae2073fe2c5d4e6627f14e2d0ec63ff9408ded5072b25d31dfa590e3fe2f9487531bc0ebf29b5035cc4fee2d674d4fb791741fe2ff78671438e8262ea64d4996f5d8eb83f10d30c84bf98be5399395))
(br 119
(br 100
(pk 8 21 0x2bdcc940a2407409494f18c2d4c653365d7ac9f27051171939aea0b378681eb4073514933961a320fa9887acde40938a42ad8c232c0ab44e0a6e195228be5933020393926b417c9560701f6b3ad2828cfca75bec990b04fdc8d132643f615754bac8b8594d038cde15294a45f6b2f60ccd8fd85936926705b4422ebbca90aee80b0a2adf5a2d95aa416533ecc4290a5ec54dadd45dd67d8dc7c4c829b95b2794d5029501615aa7c9c810546649bc6a8b1482bac6e3b449573636556bbf205dacd40b022a8d5564e03a98560b8c524adb91fa8ef54480fe5fe256729f5675aba674773e1b41d47215d80f758da347cad250d18bac4e51cf8fda258896696f9483)
(br 105
(pk 8 37 0x4eca35dacee8a6abdbaab32e426aa64eccbb51074ef357b9764277daea18c09da1d8de5e0d8b86f27b70c67c071dd683f3725292e4edd886f2214464ab0d7cf4d820ced1709958d531e933c840e379bbf61425cf1bc689c0f46106c36720474050715b2d1774a441661569084c9add27f2c61b8d97ec627653108fa7c9a11e50ad7786576397a7ca040b9b0ec7420f3da899ad607299f62b92f5)
(pk 9 29 0x2728b16f3c05ad6abb75c3b3716fac1a0bd2283cf6f1bd5d14c1ef52b3ae6405191d065ca37a54be6ceb9bd76210b0d7308549ab97199e37812dc4ca6a131277abaead2121f4f9da2e06b7c09f655f926aafac077901c6876d40782c9d4ebfbe5b876d5d64b21432e1a813293b180b8509f2d36fbfd2136c340b3b45fe310fa7cee240a1a9f25918a04def289658c9d63b4a5b96e4acba17e516e7e8586cec34fb3792c92bad12312b16c55a5bd58d3fa226b8592a7cfb0cb3886177fb98160590b9dd862ad0f80dae3bf341ffc1b0b86c167f8565dd2259af085f5fe435d35d120dbb2bc1416c30daeda8959c4b33888116d42ebb578fc97944a1ae66e2604c07217ab74d90f928d1d8759e9b42f293f546ff33c48cb3203a25e4cedd679b81342f7301c34bbcc22b217df31dba24e60acf290b6bc0c9)))
(br 117
(pk 9 27 0x14f56c86e53233aaeb89161c540a6e75fac5deebe75398338c07b71778749c673d44ee4d5d0f8fc22bbb3d0bae2b1b9d94675f5cba053cf5f28fdcd5784416d16e8dd2f75b3eec915d5ea2b45efd51db2c582d59e24bdc584e36e3b2762dae3f73f59d3573ab7492d5072ea211910fe95457d92bac080e1df137007058fdeaff5d9df65c0bb44eb8cf14b2714de500faa191546b885aa0fdd5d730b977b10bccfba82d3692371877b5b80e556588604e3ca1ba5d189407c5b39c484af4f86d464b267050ebd77296d024e38b3d46419843be1642cc5fa975bb12b0a8d8cbb51d68c9dca178c36e373d577b3a8c3d7728849c2775c0b28d9b2d362d5bc09947693bace5e27a89d82d3b420dc9fae0ab023bba81666a7d849d72ed28feac0e589ea760b3a3d52adb14faeae277ffc250b4d67198a341db0a7d560d1922ad8371dc5cb068e909166c3aabc561fb9876146151c16420bfb29a0f0dc5551a65964e0dc9e1ce97582f91ab7603e1bfd346eeb0b25d264769b1f0c3ab6ec50f8fc53f28757908ba911966d078df189f1f052d8750d9ca343a53438ba3b57c0b5)
(br 111
(pk 9 27 0x396e0a41a4485f9472f4dd8de917658403f4e59cce95de488e86f013aab7399fefced2ef12c74913b32e42e5d1d376114de51767fdd4d42ed355844735deffec876d26e50aca0ca7616bb86dd6f276a1076ff211bb942c38eb8774a8cbd8b45d3b2bbe5108bae57f8395ae6693cb3b66c354833a5fefdca0b5d941b7a7c15365dea31a728cae921c66c4fd85a6845fe2d559740beb1777f912698bdd5ecab5de48b16c31fd946f9b72ad996175958c6f9b0718bab1a0581c29366172bb425bf8e97e1d441cfc54d7ea297407679a97b551576de03d194667e5077803cce2c685d4ce9d472af7d9077321455976dce565114ec1a2233f2b546fbb01f2c43fa5a0ba4bd9c2c21174bd9d8a829941d5f596a3e90ce0e551472f6ec9d9bd4633ddd84e537c48c5886ee8a83d0b8fced12cb154b6bb0bbfa1dcd4da8f19da48c395637a1175cc05674d26d7ab19d2d84436c306e1702eee32f29bfc9343b1aab177fc038505b2c4b25678b1b2347fe2cfc9b7e6c6ee1b2fda6ce3f6cfcac33713)
(pk 8 21 0x274130b6a9d742058504f9514e67f1b4e543859770aae8cebafd6eba120716bbb4586ff6e9159c961448515bcfe0a20c26749aceaf7aa613f9774b0ea9f05329d88a9f053b2d04e8c2d6f27dda548a7f9b10a8c0e6740883658284d8b25994fe719beb17e1b5ba2e2cb6f556abd0f8cc60983997765d26aadcaeced4382a997132d5498ebd782f138b16fefd15acaf516995dbfd34657f6cf161ae6f1345b8bf4df429537629419c515778ec0e2a22a3104536fc67cb0b7a45ecfc85e20caf0a819f371a6389))))))
(br 175
(br 139
(pk 9 43 0x146eb9bbd514fb7778a78b1fabedd088edfe58b55d97e80ede6e7d98b2745aad71b384807a37157c22ddf232e8d942d7df03abe35c6505c85d29462f73c9952c895fca3ab4782953b92b204b91d2edf7dc57519b7b44a6bb1665cff9edac4ab633845771b7aef70dcdaa315ff10918659b9999e5355a9d32c59573ae96d65b1bc7484330a73aebb754e8bc2314a77e8cb9a0bd56fe65a2b395f19d5dc85d20e19b3d8b19cac37e595698b4168d2f58aec590aacfe9b19bdd1e7d8ae2e2689b75fef7453f82aad4637c60d96d19d046ef59636a0178a4ad533994c6fecb48b661963309817ddd381cced301711169722e4226e3fe3eb1fc07ebab1aaee7692635708a15a6d66c07f526957d63b0b2e9154de613f8fc22923733b54af9e5d82ac9aaceb457f19456e92e972e2072af546ace08f5cae15c91ff19569aa7bdcde6a113554f3c9abbf51eeca6abf99d15beb3cdc377d86a8f364aee2c603d4f73a133ee693a58a9d24554dc4ca759c2b25953bbe3383d195e50b4ff559512d9d753f9774e9ae51a171056d68a5773)
(br 106
(pk 0 0 0x0)
(br 119
(pk 9 25 0x1e425907dec764d521d8eaa7519e6ecc60b1225d99e7b9028dd13ca0590d5ecc2136cc0ff7c1a52623318c4c85768105679ceba3c8deecda42a70ea3b0b2c66f0ea44e6cb03b541e0742e9de6174d3876565c9fa4eb744b294cefda9f24fb0eb3c0dfbe992596e9f65c92fb23b236be039cb77e407028ec54466cf2edbfef9f64d03cf98d33d909d0ae585cdc2179fabe67490e81cc6d68cc62b7653bcc676a30eb3d4f409f6f21f9b95f67b565c729be587903e31da17a914ebb92fdf5dabe9af2cf2eb46cb7aa1056a35581d3f591f8ca9d353edfb312a03aac5ec1d0af3de4ff0751ab4a2d9655171ae5b02d740bbd9e4554a6cff06b7ba5329b2127da179bdc781624651bb519485ea393aa4d408b58455d2f68b9cde434f211216a9e6acbbb381775c931e13ad3c678914f754e773fe0a6564335fe765592e5e10b9dc7a2f2dbec7d83a93541a33575bceb994dca7ac4d5da8cceeb03bfd4f526d26e9da8792b76ba5e95d906dd42b523b0c99702dd3b9073b26e4c9294becd4a9e42fa4f94c8415d621aea9c1c07ad3c950fda8a4ed238c8f03a64b1154fb749fe744b89248899d526ec82a04a76ad519702e56657594667372df2c5)
(br 101
(pk 7 23 0x8e25251654f46a38cb763b0eccaa3fab661dd5914773e25a742f65675dd9b39fac8d2ea354b5643a2d4947bd428148bd68928fdce3be8d4fc3bd99571e51cf9766efdf282bc5a9836640778b64c5b97b5c0e677ab66ec92c149f371d94e440d51bb4ceac8edca32dd8a3c5a3c2abbf7c7ab2b983414a7362a33)
(pk 9 32 0x8feb575eae9159b3a34b35ca2b5396ba6285796ab2128d3ed9a5ea38ac8e1755ecbb91dd2cb4bd76651a56f5f11aa3db3ff38b661475828d359b0d5b3614dabb3251bb408c57f834fd5f053392cd4cacb1b999466b127105451d0ecd484560de2e61bbec05088b5124b45075db2cd56c28d2265758b7887511d764bf667aff8d185cc3a6a5d2ad329b054f8cc76d9e3108624ac595aca7651868dd77fb1838c2e671e9195fe763ac1cac84e96ef2ec8e3466cb0dd9c14e314fb4d95065a33d7fcce8b8d155ca0aa7bb5d379e4786ed5eacf1dbae3351e0f1d28b9458ad32566b5b3a95ae5e548f2af16992532c5053f665ad0c234754899d4ab6556b1559e425969b19a28ac14e7c4fb0e8849dc922bacd31b3d724fab75955645bbf27111d9e519b9cdaaff3ed8d2283d24554c5d8965223657511c3aebc5b7bff3d5942bdde31356998fdd3e341964bad8d3635b3426a9aa559c2b5683cfbfd)))))
(br 105
(br 190
(br 117
(pk 8 23 0xf70eeea198687fc4c7241cc5dd9d70a1ef8c1d761d4db3c8e73452eaa77aaed25dc9cd9ed55dc1464ba95fca04454d4a23c79d2fbecf7e88b8d32660740b17fb3dc477eedccf2c4ef81757b668f57c9d377eaa29097175c1d8d02fdd1857b54ed32e95db18d27176eb9765d1af21d1d86ba2a0f249582c1b86992eccb7539bf6239889975cba8f0b45d3289c47338d0be85cc9c654ea567382068ad8c65cccec2fa455726f5493ce926ec93059e498f22d1bca66b449ad6387)
(br 103
(pk 9 31 0x28d1e5d8b93a4435c1deefbe35c750697a1c6f147a405f8b013b76f5fb16d8aaeec1ae6f6531e6828ac8aaec676419eaefc4ea133aaabc589b9d3d42939d9f7438d5bffbe05db8ab276992d178c5d717668158d5cc5c52832b0b51af2773a8a2b7df238136a1dcb513168ad6f7e58bf4fdeca837a8828519a43b7a2e3932af5582d962758b9d85eda8acbbd46ad637c52fd8b2baef545d45cbf3285193f5dca64150eaf2754637e3a3d8d3433360cbaa2babcec9df7deed3a864176637a65175a8972c5a2f32bae194d4bd41a1d8c5657822ea9780e34b74176eae6b3a0b8bb092afdcab994522f0e7df6f74a6d8b4782b1e48318210bc5725bcd67142b6a8ec62bb839172d46f5054a31db36f4dba7ac31c4c5ab73b5d21d5368ad993bf40782990525018ad27894184e815adf8de962897789632cea8f20c2bebaea0ae45c45b8b1be6c2b870af190e33b7c96cc63c743aea97b17fa7ec5c4df5dfabb10befd0ebabd6dc7eb7adcceca21e6c4bc59b297b66e3d651863faae1befd36b711d25c45aeb45d0e6ef6ccbf67559958d2f0bcf146946f33bf54ee3bc2b5b956b6ccd60b3cfd0aab1bc65d60b6373)
(br 173
(pk 8 28 0x8bda9178b78bc2a0f7b8a262efd2f3b4087432b50715e8ca3baa488beea76991f5b35bb2d5d84a2ec5a8dee9b56e30c865b1abc574bdd8b1db7fe445573315ce74ef0c1db52ff55eacb378d9a32e925721bdab995bc46b9eeb026b12b1694f6e566dd749d80fbf4daec1317b6ff219cecf7ccb5de783b2b5bafc6223fdf2ed779d3d60778bac8faeaababdde536b883f2d6e099a184a9c8309b562fa3013020be83875ab8a49738e87)
(pk 9 32 0x12d36de65871beea2b33aacb17e864663aefd8267f21bd29746f33ddd7ee6378eabc8baae9208de9d6a25cb0031b01e58add4697bd55a9a2d57875d33bccb8c39bf57e9a28b555e97a051e07c414c78e27133d71bde5b35d44eccdfadc09e65be9d07801d18b535024ee975d0e915d47e8fc71a95864ee4297e6643e30ba9fb668a348ad1782a343b1e48c581fa862940baa3d54ca6a0485e4e1953bd4958d9404c0cff88389ac613d5b504c6d0283db3244ac66ad4501ef575d241536873b01b1bbff69137b560f6cc6223ba51532410999cde811da45d265538ca82d4363363272f7eac941d9663c77648ac66b6e455f972bba6dd26527532f3d6416349658ecad765bb9e191465c6fd40adc62af274143b6f13a8c41518ec0d8e481b3b450502eaca8da9058cd576d9dd55ccb3efbdd02caa375aea2b5695d7e736335cf))))
(br 133
(pk 7 23 0xde67bf8d5cfff13b4e131868ca3e2e9451be48d359a5069ab594d958769a4b0b4084b5f8d8f06f72d9a4536de17d67547b8a482c4ec5a1c3ae94084cd21dc99a3c4c1c137d9d9c633f9)
(pk 9 31 0xca522d5fadc693ed8c3af23f0dcb3ce69de92814889f91379f6131a4471e83c16b8cfa046501c2651628b3b19c072ecf8d40b664e1d354a2e49cb9e53c1e73c592427c5cd91e2ef4de2db32b17e13d18762eaecdf3e4ff4b4c56342b0b48bc9ce281a039badc3a8b8b479f683d24def27367b18a4366c285d199ba9aad0dbf433ff33e2d8d15fcd260cb2fecf511963d36f2814ef29a501a6ede8a0ce3229d8a7f4375340885ec60e04e7d364b6750eb5476eb93922bb0aae06413ee6cc93ca2ba91cb2d9945a9d16612d9977bfd764e329a4374dc832d3a688dbbca3fd65b35bddc3289eb2d993ae2cacf553fc6ce58a62c678a5ccd8cbe57faeee214563f99cc5a8d5e9673c2d7e99dbe8bb9b81f168a949afff7185cc5dcbf57e12106fe73519b8fcd58a28bc63fb0933abd463fcf051a09da3114df2158a6959e4d3b24a744b079475e0aae06098688d358d9691308edc55e3ff91a5aa1aaca22fd0db9d3a8ad457eb71fbfcffc67f06b182c47768a91199b8731a6cbc86d22336b5dfb4a290ca06732ef4548868ccdf1601807fb1cdfc26af119d4435ab361073ecf87)))
(pk 9 28 0x4fcd0392c36427e290dc4746348fdfeeba6ab466cb2dc07f1eb8ac0e8726c084ca3e536925546ecde519767c6a44a39b34c326f1a5ba425b30a4f99c360b3ed6ee606576344f8cc7e46d737fb01f755e7097ecfd82812323b6e80b5b8cce792b5dd4bfc5d11815cc668165061197937b76b428f2da4d229b059b582c5551681fd9960becd90bdd27d9495912778c6e19b998c3a7327056a63c1d4683bf3549d73e81c665328c449b4e7326dd834d2139f572a4c52caee43bc5aba293302ab55d61234a45f6052b06f115c55088177284ca691bb8ba6f2ecada33784d23e41a4bb70ec848d2aea2466e93ed770994cdef2911182811a3ad37205b4227fd2c7d3080f16a6b90aeca6d173a6f06db8e8330e9432c36b20b7b82ba45a05cde3318ebb9438eda62771c7196c21b4dbf84ec25362b72df80e5dcda44c6308b4663f0b2fd8c6c9c9ab63e922843a0388bfc6ebfb1850fcd205ab801e13c667f2651db8a44bd922663cab8d8291711a461d1eff37a9d6e5632a8cafaa12dd77f02446d5038d22d42e3e8479432c7edd3388c36fe3327370d21dcc654d82a503))))))))
(br 101
(br 135
(br 162
(br 117
(pk 5 16 0xfeadca0d3b2a9d94b308639e6aff6188e990530e9d1273)
(br 126
(pk 8 27 0xfead683d6a2afa28838273bc132d1095b3a98576d678c892df64de6a7a80c9a6e5138ef6fcc6dac281c07ab1ffda6f3b51f14542dd5aeded01f0d5c2da759d5561b47ab282e4cdebb31fad726b3cf026cf3f9976580799736aee6817351b2e5ed2a8bd75df8fc03db1c88dea23a3c559fd26327414c2bd3b4566f33d96897f0185507565048a269918ba454e96b0e1197e36ab3be6fa05f0cdbf77333d9c5f8b66773c5156b4c872e60ef478f6f4a8339bf8e6562a1fefd86f76d99c728f5c8bb73bd10bb44b6f9eebf33adc1556c77b50e9a2b132b97f1477c8c5cc132c1d286385efdb6c19da4d0ad983694da749899f7610e348a09b5ba4b863933e3c9bacce92b185fc9667e5)
(br 156
(pk 8 26 0x37b1ded662b7a86cfe77acc6bfbf64bb1d12768b46603479543a37c11514e677f4af78ffd6635774841ede1a97a778acefa9d56858c1c2abf33a0bacc2e72e58c5b89ad610effce4e80c17dbd4ca3c35d2f4ef3b4b6e93a597d62d056344bde57ec81ade65d830511a9d35d07a77b0d0b985feab6d6ceaba9fd5adccdf2dc76d66ec96dc778f682c62b749bebb738aa871331cdee73ff1)
(br 167
(pk 5 11 0x60d57ca42f5f564632307274ab4a2ccf7e591280e474e67)
(br 181
(pk 7 22 0x1562fd3794aa310ed2d5f394fe3beaa8f412177688e41897a829cc2aabbfc7f25a242d1ad666ae71dab225a1cf04c5b83c55fff8facf02e5890b9a8d4b163acc13b269aead667f101cedca4df73969cf742de1ec05d097fca8937c7f4521726a71db952b744767)
(pk 9 29 0x96fc9bb72ae8fc4710fa86caffb535db62edfffdc995c3fbda611f7fd5f1edf7575b6c195c65d295ff52e66ab58977673211761b9a2b2f56dbde686dd22e5846bde827360dff7e0b468986a0b34357e8285c9aae1d11c6d4a2ae2f5076f23550db99af79637e23d7cef81cafb13daffcf3f1a1d16e759817ad835749736e5299fb6e97bc0e825709cd7b88ead665d3a2512f156b099be071f90c48d9daf8628af56f1ef95d1237bded4cba177264be50af350bb7d0dac99bebb56b71156755d5b157d5d1bcd7dceb368752544b1def16bb637e7be37a9ccf742e7bd0ff5fdd0cbd65767651e4232e9697b599bd8e8f5253f7f9a6fb6cdb76985418fe566aad62d09a281dc9bda57ab26494cb8ac395b423b78da96d57a85c99ca14e5f53d5efce352a5fc49fdba732b9d9ed1bce503fedeec6e7368def7749b47e394786e59fb768295c979aae9cfeadd2110d5976f51fa510c4d39ce03dba77ded56b37dacdeeab309bc3b13452167))))))
(br 165
(br 146
(br 123
(pk 5 13 0xc252ed32123945d46310e529ed570692aa93dcfd866fbfb)
(br 179
(pk 7 26 0x41e6b516ae87db596e345f44b8875beba41a210a894bd367b5cd8d35c363da2376e39eed7159b1828fc1ade8a1d57a25c4f45b7d749a41ac69b20cdac568a0b0e63990c644cf7f0758c62990ec6857c5144ebff386735e1956a33fa6ad99e632535af4690e8696d327f45cb077cef6aacdefd8741c316d6c37ed22990fb5)
(br 59
(pk 7 16 0x33c6b144aab74381b9ee77f329d6e28979350e68e572b06b4a3481c5f45ebfdd442719ea5205d0f964cf35293b07c6b25c30c3d665bfbc949744a0dab039756514c1eb74c9fd0e298a635715c9)
(br 203
(pk 9 25 0x367bd1addd2ac8fe94569173b3ca42e92889c65d7b27ff69bcb62b31d18e74a765c8d44c2922e63784a31f6ab2551f8283bdacc2604897d57a1a649259e33b4655e31a658af91b7450d4c874fedf40bd64895b9cf7c67b7a42a3866b1478c2e718574ab2e7253f895cccbcf12a90284bcb4a071a4858cb7ab2de64cfc335807b735637ab7d748d2574a75b7258fca5f4970fba46b67896545463128e644a675767f99ce652311ac177a868abf225670d63e2892cd96fac6488399d46fb4ac928d652559d9ccfe48bb228b1a67daf52a8f73592b7d3997765f40a2b6794857ee7fbdd56544cb3b39d4be8ae262967174ab25457bb9c26677ab19ff876e3392abd57461aae59ab8a6dcec37f9ff9e3f2e53252fa73488ebab051ae3bc65a5671ce515265f498dcefe1caa4c6b3fa0f05631774ea31d5a8d86ff33da89ee6748907e339aacfe99297d51f65e8b148ba0d426f448fcce051f0ebc837add939dfc7bdb993636fa0d6a02a90d7399cd58cbd1f5b912ed9a97d2bc35760af563cf318684cd68c5f4b73fd365ce7b0c7e6731a59d756635b518f37ad5ea25e72b96e91730971ac2a8c51520ad2b3c510e6dc091ad8c6a8b)
(br 109
(pk 2 1 0xc3f7)
(br 227
(pk 4 9 0x97fdbe908df52853a7dcceab0ab46f5)
(br 235
(pk 5 11 0x19e04adc04d18346bac809d26566644a25d650b850b257618177d)
(br 43
(pk 6 14 0x2965cf51a175595c286cd4fe731eb227b528d1969436dc11c32b267888fe09158c5ee33dbb0d566b)
(br 243
(pk 6 12 0x1b20d655d55925d864892aecd61ae2e570694a0acb993dadf409017c351af5d26a571f65a52f412df56ed899d5906fa8168c2c9179917d)
(pk 9 27 0xae44cabab661f8512cc8cace0da3069c8d6746b3c2c9ffed33897d47eaf55bf635b7d02fac95c5d4d6731de18944a25e582434e66a571f0d6f73dd2896ea25996992e1f2b214ce570470c1bbe85906fac3510d65d72d2265ecc151acadc2994ae25997a9beb3cfed98ef0cceabacbefa2e2d6d33642c86d464b9372fd87d6e6a652b9cd29d4671ca8c8ef65a2ee744a0bcff0774809f72bbd407c332c7dbe8314b6e26d84aba5448ef73aea1f352bb649d162441672cce5136ba930a235c73c3244afb96fe069466515ea25a312ab2144b6e094d77565d97d122091eabbd291de1af7d2468c675267e1adcca6a579b5c911ca8c311acb2b873590b20af5265bee186aa36634ff33aada4cd96122a2a30d0a25a930ca95171fbac123ff2ff60b267d65226b33f0de8b15902869512aeea86a27373bd4094a75e12659f809a322f22fd8620bc4a3e570e70c52eb2270c568a730d0b26bdb900d7654a34fe0d55dae1ae0f19312f640e3f809351b967677d3f76e488682f21c968c7306f3b7d352b958f567a551add5e670f9a8590a0cea545d360acb9917d))))))))))
(br 156
(pk 8 21 0x7315b9cfe57350ad480c03f18de758e8ac0603c4a5d63490d27b64f91bd2608145d3b2249a890512c3b1c9e7177ed7f044346b09b9df924d4424e80fc641fe5d6057336e5fc97b11ed92bf925ea9759a9cc3a5fadad453508844334ec63bd2d832b31977f21cf52af641fe335132dc875f8ede50f1ab3187fbd29f6e186b052b8a7acd46dc62b819cceb6f0a429ccb66f2b34b2ac948973738990e6c4aaab633f9cce782348937e18fe39b78dbc5cf83ff)
(br 126
(pk 9 32 0x156a31cab28769abc28fd171b70d32b77a99e8ef7378adc46251dcc7bb99da3f18bd5baab0dabd35beb8a2a5748c6079b2e5698c5ea3f6ebdc5b4a737f0394a2ef35e5a44e5713a6ea6f44a8ced3956c6d05ccbacabd8cab870a8bb0cf561a446c55a512b3b2895cdef9e43b51173fe597516a24b63f379daf51b3962ef1f2128b87fca7afbe78d225990d71456913520c6c9569386a345cdee244c5158dae6f71cd2947b5ba47f33bd50eab7be7986d41f99049a4c5444b29326e5b5a648ef039fb44befaddbeb49bda877a87e7fba9975d0f9d332730a75906318de189412024cbee6331839da1b7aaad5e5662fbb24ae275bfee9eaf7099bd0e071598c83052bbbe90bbfb8ba45f6c85444272cd943b6b2528eab759ad46e2e9106691478c8489dd338455602e32cd0e4aa937df8a365eeb7910d67331319d2e51f39b5bf3195786b77ab74cee56d68b8ac155c19db584a1c5b90732db2516d261cd1a2f8c6220e084bab7b43f2d968514ae74897f129c8be3f959bdc5ba4d15c517f9eca914c841c12dca9320c1c67851f2f5864aaee931a287e8c7b4d6ce02fb5565cb98fe1f85873a59e7328b0db503)
(br 186
(br 134
(pk 6 17 0x2646f1098bb31cb95fd5672ccf59467f1af19d67f450a51bb435c76e02838e841f48fe6a4bb58d61cc7243b1eeab3592d761f12d1b599cbef43c94152f5)
(br 117
(pk 6 16 0x1c5142a9d99e510551a0ab6519587641884d6f79470532bdf77b576e282acb9515fb4c876f69ede52b8f917fc7b68ef551a45b11aeac6f8543c9)
(br 158
(pk 7 27 0x1ca4a2a895bdc5daf9e729c9caaf65c83e1c261b5cb133ba45617e15ebc79c67928d9221caa425360a8b96d97141ff2a5c5fb9d171a0a922b7b8e9171ed365b99029bddfa2e4e8e4ce0606285c6f125bf6ab57a657501ba4de5bf79155e0316cde1556d46f827a82b3ccfcb369d35443e578399fca3f6c57b8cc60ae575bd57a33a826f57)
(pk 9 29 0x3dbf9be397284d962b4b089ab386745679adf8ceda393b3b4ab09b080eb63f8181a07ea01fbce567fb4993b39e6fa280c2857c40aafecee50981cc20d5b05eb33d5c4bbb5eabcfe0b9eac86c94ecb2e679fab58dbfe7b78af4269903933140a563b2137b57e3e0fc521e52dfde357b5ef7f8e9ffea3d5977bd7af6fb8ece79ef159c1a0a05cf074e4b933cd667c1e073fd3245c1bf932260efbfac9b172155dbc729d8cf25df828595dbd4b61b2edd347425775985368a1d739cefe6593f1a83af718bd80cbb1a72f395d0ec7043f86a54892317018285b5d8c0342431cb1b5be0d685fef12afd7aa0fdc4a82425ef37a2e911ec76cb019be132f98ccfed31ab98dee8bad447b73a64ca2fc506be75ec19706c1f74387f9d15ede22fc4ace358ded3de1c725b1ac0bdfe20d56cb01dbba4aeb6e556af01829977a8777e45f9c83f95ed39dd30e45f88364a1b9392be7c9))))
(pk 8 31 0x1092dce9df2d8126f844bfd88fcbf2fc6b397f46dd24c9678591fb4c2665d9b94d71d95f4ba96612c44bf6abc250a1f7bc6b697d1a6fc7f6fb0dee1df7f5fabe171be0e7b4737f57ab584dbc877399e943af6bde7337d141de921337a2ece33b2ded420518bdfd4bf2fdbcce221866b32ffdfc1bf795e3435f6f28bf2e82f374e72491423d46b3835fb828ef0440ade25b3d1b68ce5fb640c6fb62dd7af1)))))
(br 167
(pk 9 27 0x550ca4994de7f1503a8394592f916c97231cca4d2e909707250dd3872197b50932f9d1bee33cbfb9ca5ed352bc33120891ee84a3265c4a2a23a172905dedff19f56da793fc8d7a3b25c56566acf283dcc477dfb9d083dd2b583865ef31f390bd3949ac7322a9da9fcde7b36e45f8cdebde7f478da3fb1d39acb931ee86f2ad641ac1c36d9aad8e2a5168f3f822e6cf2e4d523e4e7399a4f19182355e33fc10d6bd3a350fcc6226be4c79ee741e51cbe426bf7bced1ac4b8db2d8e3b4493a1dd79b4deb64153ee4dae57a299735822225cf974b2c3a8257679be320c8d8948e1fc5c9d448ec11521ac23ed15f94477b68239517f0657eed73956d59c0fe587ffeaf0d81cdd0c912920ecf1d9ff18223b37c266f2142eb75d24889c60e2aeb2171d1580fc59d4572a927da63239757f39cff7f2b90a5248cb9272225f9a9d9ccaf959421f3adbdd205ce613351dad97ef6f9055f787dfea4523b67fd)
(br 184
(pk 5 15 0x33b9c0e2a916590f9a9295ce5f2588eca556af)
(br 196
(pk 3 5 0x527f51a9cdabf)
(br 172
(pk 8 25 0x3f4a1fdd4629b2758d7a1fb6abe0ce988e71637f53b3a8472e8223e0a9fb3cae072126af55e918acc53154eac9fd9c27464068f17492e611c11b59c95c44ccf06c169875294d93bed22b3c0e82eb7133df8fe23e7575341da26336f7167538dd4546f6a1126b730ef738df0eec8df058c25328e58d33122b57d308687461a0d048905c2af59d6de44b9b8bf948ecb7a2426f5630c959a6b9bee252b64396ec61a82ae88ccbce7aa0b7c82470554a3e0ff185634a2cca359729955fbc2be21f88e83cb68b87c0e994780def1cab5b2c651d1ecde62635657aae2b9511226e67bd4c9034958ccbc17df057a8aa49c5ef5218e59c77b43a24266a5dfd)
(pk 9 43 0x9760d120d132e50e6fbc9272dd21d152b8360a287cf38dcecf7296e093519e1a82d373a922e9be574ae53a40f2fcfa6ae25b296fabd215d81c7aa74a47581d2d25561d1ec546f5de7897ce6a3efa533b9cdf4e8677d42e9bee73be8a5b71522573b88ce86d755bd6fd2f76ef86d700c6f4a2c8dec25df5a6cce5d97c26712b0e5a8bd838cd322ae9274e3ce05573d7dec67a9744ae9f273a2c9e51f13b0ed88fb34f23f05c55aed24d7940b89dbf24de8d91944ac40503c6cba893aab00f274154afc64c5269ae2cc2ef3aa38d9afb7d3f6b13f6efb96172291e8c45f2fe4dbace53dbde191511c07abe4e98818aedebca03d7e6a85d8e879ad35586e9c0db3ce68b8d61f290d1db9d9d34447285d728153ac1896be72a133af49b0b937ef8f8640bd193562631ad126f2141358707e9d591d98efcfef6fb8558d5eec6922e875d67ed3a02f4a395adfcd1a9499e4b45f24b389667149abebaab8bd15cd3eff17b88e89e7a33199e9c6b1f088fce6f69fdfada1ec8d5d)))))))
(br 145
(br 139
(pk 8 30 0x5062f71b744fe70c963715786a725bd59dc45f36a68ac341583c846211637a99dcc3e0b053f2998d866c87e3e7f4505195d4517cb74a8e4a31f21d1edc4df4cf6fabf37945bb28a1343f9247884fd22b2a31b3c3fe515d915874fe4a8b8f6317142f36b1f9fc14f458a8b89d44a0cf6c255918a8ec32d6009c6bf0f8ac910a1b51c62c592ba7cb88f7750a9943ebd825f254ea2a93448b43a42f2f7327119f3e6c657315fe409255f8c46e03dba0b7fa65fa9a651ec16dc0f66f7e0a3f7f99fc416c31bb604bb6135d9b8fa1b7ef50f81790a6c1f0589dcc73ff53aacceaf9b4b7c3f7867df45ac964dc8ce363d88cc3e9151f532f7bd49456b732a687cab138fa9917dbeff94ccc11eb)
(br 133
(pk 4 12 0xbf7b8d5b92e53791eccb86c62a33)
(br 109
(pk 5 13 0x3c89c16a396234995b66d29adde5d2cf4fbdcccce23b95be9b5b6533f)
(br 175
(pk 7 26 0x1be8ffa5316b17dbe9263c31bf269061cca4fcccdbe9083651edfd6705d9afdeb1286962cbded9b8ab4ae7f726dc491eb51dbe99d1eab57db7de9f6581623b0d7e9ae774a7d96db711919fc88cfe11e78ce547b)
(pk 9 31 0x1d8dd25e41962c2c8be2a4af2149992f48e71ee75ef8833f1479914d5ed8339e75efa14f92b246dc376d07e66eb7f14a99472312fee61bf4a40be3227238f6ffb755ea4945f8ce19627e15bb3473fc323b0e9bdea6608ece6e30fdc4726efedcc35defa5f988fff761b6826ec9cc69738ddfeb7531edab4db95ee31578ec4ef5739bcca2f8126d5f99c366934966af4970b3c3339b96c5f9bfe8ac527619d296a6c0e17dfb2d63799dcc20c6e7edf4b71a30edca6bc1a4d37578ec5a494229f74499d86df79c1ffeb680780bcec1abccaec8ac777e5fa139ff4bdfab128dcba5fc484cdff65bc5396436df82493867b5cd62291d14afc9c7386bbb4343729b0cdadd0ddda5207168ecdf5e29048bd9d2ed29dacbf0a1b9493b2c9363aff6fa156acbfe5e3b603a3728b76523c4e7b6df4dbff47a8e239c70d4e6757fafde156588dafd8fb34e6398cdf874e3d639939d2373326bdc126defac31cd368fef08e270be8b536a0c7e99b9bacfe05e34b2b3de4556ecb0b3fe7c199f8dc65529f67b7d5bbdc8f6d17d962a7b)))))
(br 165
(br 139
(br 126
(pk 8 28 0xb12fdba4205e575746da64bde8d55d312fc424ae4befb34c5a74ab71a38b746f51bd863e063964e3951cd43fd2619f8ceb87173395e26afa6e2d172de2aa2499499de09a8c41eb30dc6b83e72d986eaccb7422dcc15596c1f87c4d865b0d751a7788316d95138cc3dadc5145bc5109826f62d5e65cac1c3f3661c633f37d1f5ba4532737aabc6aceab3a525eab7571c89cfe5bb2b8853d42a41ba5c4a62a22baec623f55d19cd0e4b8a2db3b7575b5829fc3fefb04b6943295c0d44674e6dac5a5b05155c522ba8fd2e7946926585263f15561b5bb44a3ab8dd5e1b23eca350496e55efb86e92ff3c877f2dc9672259f91426625747e659893807fa96e7ae5a5710b)
(br 156
(pk 8 23 0x1ff46fc0792ae92e651c84421ae8f9274c132a84feae2b70ae787b0532b88d03e94dc1be88d885eaf68dc2b9e1d8d0d83e267b434fc6b7a352a894e668e6c66a6115679fc9465cb32c5a2c1b8d585ada61109eba39715b9297e6e5d16ed58c6e39718704ea62e9cd750dd598ed0e5bf112e785dc24e2bd80eca1a6fa6a76bb989dc44c6f1bb8aada62ef646f1bc26959e5b25da66f86f76379f89712abd1ff)
(pk 9 29 0x1bc87378380ad437b50725db37ae98d4355f8dcfb744872371fb0f196e5d26adc14b6c6f5f78d9e9159418cb13b77a9288313057bc078aa6f448d71826d96192d787bcf2da1cec03fbcb7c7242549158edef9ab10decf6a3a60c147e677aa492c534c69a53533bd668544b31a8daac56872a0d03f2bbe9b8ac1bef3f6b6258e862946f427fe796e1437c6abd1196556e6506f1bf8542b5260df7add961d159ff899edf5750da6c163d874feb705ae841aadc43a495b95184454d5fec3253fcd41e096e7a9155662dd1f90924d1ff25cca1615cf1a81e1089a50c427750942eecbb67b7d1f248bdb6422a0d83098dc0786add57ed06add9d47355ce6157a2825fd74ab4cca1565997a442b91be85dd820c14ae2dcbec872b6058dce64b131eafe2a078a68c383757eef12833a895c623f559c44407d1939d2fd8bf1b258d77d8aaf55a8c4dcdb8627218824137ed5e82ecb2cae7f6ea746a544bbfc37d368b770c63ae8f84fc439cf21c2605e1f55829dadacb6a930a9cb8875d27f65b3c4b8aaba0a553)))
(br 123
(pk 9 34 0x1ed195495c68af464d9f2f7749f673df94459ff255a9892e2e741e7f24b9e8305265d213927e8fdc3dec41767f2c93e099cff8456f3129a1ded6c58dce7fd11c7dd5ef7bfc348d1127c94f77f13fd6697ec97352bf932c8bdc1b621b66e49d4d7726a0ffc9ccb35d3de071774c5e97774eb7bd0bb1997174ae92e74b27cfe7bf4dce4aceda09e8a2e614492d560e44649622b4d86e33453f14cafd8c454de154a7937b50e89b3e655250653ef2b2bd0d0eb449c20c344e72fb3e6f3684c73c457f168f3956fe3978af60d4389c54a6164964b883191fd8c720d7bcffa2271fc645dff1b557a67e0d06d589a434921a278cfe0986e880918d75a63fa6f88fee745eb1c5fc0e138e9ec422c6492cced34d86c7b2d9bc3acb4a069ec949b3e5de4906cff3abac6427667584efe4a2dfbb298d3ed425e7693f11a512ec84c4289e76335f7834bddb5ca7f0db88c49442594d7c84249cadf996521a710994d7a116f72836fd8dee42edf6bc6fd124ee83ae7456e86cd432846988b38e24a34d4a6d1ab229b4418ac62e532b892949bebff9c3)
(br 127
(br 85
(pk 6 16 0x374c9ce5a2ea48e72a23a424e356f526d6ee694ae069eb02adcdd369525863f21241b19a89d8b)
(br 90
(pk 8 19 0x5374a9083493d166f0497e0a0bea8d29b8a3bfc58382a494b2cbf4e94aab275249d2913724d58b4178177d03a9b94695560b488adfa6914cd85d3b0e5534d3703aac375ec5a7ec90249256c5db89a912479420d29b96c769b15b686e4e3db25224884aed57dfbd4a56e0ae5374d8ec694644a9139563a9ed2eb16f5490f9bc74a328af6cadac091062a86d3634daf160ea52563b375460b84a6fbe95e250af5106c581c55158123bb706afdb42f77e4e2fd22933513ca1de7)
(pk 9 24 0x95943b52807132f97b4494883370e8b6e62905692bb0eb78ba374bfa75abb185d09e2cd4132dcdc6f1bd6b44836ec0589b9934eccb205b556a03ac4654d92399ed372e46a34b104ff441d061d1ae3bf2686ed55e4a177f5365220d598a0c8965bf291a49c48b1a65aaec3a9253138dac4cd459a4827321f0d716b1a49a4ab2667bf04d599b96e419622697548246d65c929b95c0b2d86b98ac1bdff49625220c5c9cff7b23954cb908af5d64afd3296e6a343e346fcd6696eb113883291d4495ba8b054d86b8d3512add755249df40adb346705a0a340a565229bd9a15b69419ba64ae761dab3034a66aef0b76b2e4350aa6e65cb7bd9a65630b14ccdc5937449aa41d1203a245bc8b16bf636cc7e5ee483fca1ded603efa48e0cb968a98a492940769df862565fefa8968fe837028d0dd295cf7c6dae69aa268c1a3a2927e7)))
(br 109
(pk 6 24 0x271f92e2a2059f268f96d9e9b48e2c36e2fada2b7a3a1dca0d4dc32c30ebac5d497b70d3e3945ca2c1088ab9fa6437e5a249b743a468ef7054d8b4fecfcb32812bf)
(pk 9 31 0xd5969fa38d939d6e93ce05b774e2d360cada240ade68e7bc9e4dce65b865ce5b49145e476267599d4a01c6e6a732d972534972e2ca4347ca0d5d128dcb12596f6a56887c070ae2e0c9241b3d12256739a8c13371478b6a29f2e59f0f2263e1b61834f38d2d949cd6e20ca8ab89451c68f9ec228d55adc695e9348bed9f698a0cb58f86da86f5efd496792df8ae12cc864e69b3e05ec31eca89ad3154a4f6eb61c55199c3609d7a2414cd8a8707c4dfe09e199c36af373fdcdabcb3c3253491525c9412d98942553fbc44f9bca8af64dd9e1894546f50898bab159d6149905b722b38b7372ccc5d06950ba2e3ad28a4cd945c325b1da487512cf4f9d6547cc58fda9170cb7618a4d177284c2fa3b2d9b21d4bbc1541945b9c3e355c5c96dcd5d029abace6e915711743441cd862544e40f812139a8967a4b8928a427fa2a1929bc9b4970573c8956fe38835bcce1474d1237212f2ae835ce8adadca20cd239c35498f652cb1551938083f575a5e1f0ea7ee754c8fc974d17d6e1a44d96aee22a22abf4ad9aea3da44093f8349c5d65)))))
(br 120
(br 123
(pk 7 23 0x6898d1469f92bf954fde9d38bba79253de88dba0feed7a53ff0634f127eeb26e91c8900f4e1a5fcd253fcc4479258924cda3fa4d110173f54dcadf18ff576270d11da2e55e88d5e116eb4c514b04efdc34238a14fd74dd22e8fb98cfe1a4b43a688e32037fb41ee5259f90d196e2fd864bfb11e48d74d144e7f72855d10d67)
(pk 9 36 0x63e594862d5cec7c1dab8532e258c51f2ccb52320c59fcd631194cdaaec7924497cc73330cddc4619fb29158e5437eb0bb3fc70ca2a243e0a3161a4d6714dfa7633575219b28a78bac6e94234d369948a0ac33f71d106f87220dd3135fe763767b8a492bd4dac7ee26c68dc2b12f46a56ef702bd4a61593aa3997ddca29025fb1b3d4bd316a47cca5bf286fa23905f220b053fb24221944adc7661e88877d7a9b4f70fb0caed31f9b5fb5309da3491d4a02dee6e1f258370b397d1f7f9fa642bfd196bc53c328d0855c61a44dca49573959c3a1dabd6ee5635dbf5460b29b50c99fbc3de0ec5a656e9f5e8283bcadcad5b305acac697b17cec7bfbf88561b3635cb38b287e2b61344a6fff5519fb893d47444b58a30ca62757286d59f7bd64834b73716985362b0ca6414fd9289454fb2cd6ecc34382c8532613286bf5128ad111a6cd4338c0d6afdbd46617dcf28c477a8f8d7ac56fcfe0ff890e992f6427638ffa90dd958c0ba30ee243b2a19bfb2c9c2eca7869f0582b3d5c424f5d))
(br 175
(pk 9 37 0x18b067f2dd26c905a6cd5c629cdfe26aba655269b7ab4ea735323ebac31ba9151106916300f5d035fabe08347c5d315c6803eb331294fe9220ad4c5346349082c473f5f8ecfee98be6d0cfbc5740c66f79a9c88a066a0188ee53f024957e9115147972337e86bde265e8d6ba9b0ced7a37299d49b4269f1c86446aebc9cc2b6a7f67b1fb94b192e6d299288e34b8c569d5526288beec8af362b9b94739679471e4deb05489fc1fc50315ffc571aafb0c51a8edd9a1105038d20311d867f0c9b5d6ff63672bb7e35f719bf72c8a23b2cce4b27e69ec799f7fbf466c311d469b69a457ed98ad1e2e437e526e997e0736772cdf18a29abda2ea6ff87fe4549a6eba2b5361818f2ae92a403733fbdca81b883d31ffbcaef51291c60f0fdc093dcae238c87a9f8ddee074509cd65bad7ed3a30154e78661be98d20acb67b68a7c8ae54fe236335149ec2301e8ca3ff0302996075d65)
(pk 8 29 0x1961d8aa32499a11e8c3f53520ca3c7406ae01e3489a35d7115d57370ff1cfe2300c9d7ed31ed6ef70311c03bf3162bc16702f0c76a4b2bddfeb730f950e3d83f2752218f09cf26fc31cbddfe4a5749330de578bd621cf0eda84710ab82dfe612e451175c4a51e9256255309d03f22e86c565bb7a175865faf71c8f627059844729bfdccd102ff66e0769a85e43f271986c070bbf016c36fbb115a9ec996530b892a49879e877fe387e4346299f3f951fe23b4548d15d5d7ba6db5ef))))))
(br 157
(br 156
(br 135
(br 172
(pk 8 27 0xda1155b1d2fa38e6153703c882a0f964de06c8a1c0925d8eab32b9dfcd265d9be31234724c7f151cd4e1922522a135d45f32b1b9c83118de7f22e524b5d524fb63329ba2437870382b1c6df78e66f24ce27f155d9ac3b1e0d1529bd00f8d76bd51d8e2a731bab885cd5376d258b5ac98acb6b2c8f7c96cbb9cdf0cbbfdd87c7fc32f493296a1ad243a7e1afd9b20492d8cae2edd87e2273b3865cfc8d446f07224ae11a394a7c7fab6f64b9cc85c9d4df08cc47f37b064b32ebbdec1)
(pk 9 45 0x43976a557ed410d65925c0bd4f6c4b95dc4bd70b536dedbeb2b717dfb53c422d4c92cd64b2c5a77ab5984df3ec97ea81382c5c911742fe774817f9d4f823ac7128507efe92b928e763ecdf74868ab0682a4f6c48dfef438930e70449f932d5c2a1a9ae6e1eda9ce49821a9f1b80f0b26f94e30a4ac531e3e2125c566501e24ded51c9d246ee214ac71958c69775723ca8de7bf5673da4e86c4424cd5b4afad8221fc16c5ea0e0ffdabbaece6837a411190508ecde3505ecb224de5ce576d65c88549c67c3f5d92e1fa16cc129151da637054a7da94c6414a13216712f8e33877de1506d0b1def1107e6cbdac1a11a9bece2a7f4fa1709a9ee616f18fe18733f8aa0a6bb55d751c96fd909f87b25fda230f683564120fb5470d92e6d5eb1c15d2f294c7ea41211d2b93e3b0719c979c730138d49ede21ff1a095c95c5ce53767a947197559c626d37d1))
(br 127
(pk 8 23 0xbfedff1a7336aac7d8d0e135f86ecf37b507dfb3de4a748f3903feeca738d44ee2b765951c6bf6391954e9986650934ec884ea5ccb522d6f6aad86f71ca3ce2a6913f09d3507a782bc61b04413f715db4483fe91478c4da5308bdaab0937f94fdda6731b2fc24c7f8687689b4e7ff08aaca4a62e8df6206c2cbacdf25d7ffef70fd9d56f6859a37a10c119efca624c92a4b6ab38939a65fffa0f59226e0763c5fcf1079c53523772603c2c9087fed5ee58ff7492ea4deeba3842048dca6bbd3b7074ef8faaf0dbef80f08ab2ab51ca57bee39b9d473ec1beeaf5e9b20712637f5bda42376d06e732f97fc42cf6989ce27715b8de9e6b)
(br 123
(pk 9 31 0xeb99cef96c7b5dc68590a8da11f409189b1ff08a8e4b8c1afcdefe677908909267581f44a67386e7d56567dc0d7f174de18684aaad7b25e4fc2ac9325abcea3960488c3a5b338ffce5314c6e9e3384b0c8b5d7af49768bdc5d7975a11269d06c4267e75e844a6ab47bac67a7a5176fe4e3392c5d37a9ef6b4422ab21257949277f608c6f0d3ec3b7e65c9317c95126fbca4b9924a69f33bfd178aa613ecb6a408e0cffafbc96203cb261d4d742e964ebf6064afb3a178ce44d068be48ce136f1f45da17d1cff4bb7b0896252f2533f0fe966ac55bf8b302f16b42e1b024967ee24b6f24ba8e11af2eeb742e2d6eb844cbf7c3f3f99576115dd28927eaf339bf165db7c8979420267e42b70d25c4e77d9c3f7f4d75060d52ec8cadf2bebbefa58aec5acb6a388fda593bd0650dbf119fc377742e2d6589492e6f9df558fa1151d7bee0ff19ccacbfbdd6e588afc6a3bae42275efb7d1f449a2e39bbaed7a1155d3c626b)
(pk 9 33 0xbb17cfc7b012bb89c6e6c85975adc9357cce4b0537d87047fc6e73838fda1438ac27a23ff59be9eefcdf09dbf4b94c5784455bedfcf80e13c3987ce5b5d8442b3e1fe394e9e396a1f8d8fd89c9913b8a9e73491cb1d47c343a6126093156b7e31024a6d153c5f1fa8e462fd7773af40bcdf21051b8e446071fb1dab4db424c0d5fa4b3d0e19b5777f86e1bce03c3b2855ed7fa92fda2230d8fa6f8be92a3bac973694858cf3dbad36529f1b82dbeafd29fe7fafcfe7db19262f8120751c1665251f82a9e3e0387cdf67bc8e54f05af6adea17532f18689ca9f8ce656887e09e739c377d0a4ce42eb82d7ac32a1b1192962ab0afcb457705e0aa52963139ce6c1532a53914d1c52cf24cda00e1f04bfd760b3f0b2233694aeee7126d40d0f9271eae29e87689262f493aa265cdf1cb9dd6eaa370240e0b1f9cea7dc6b))))
(br 162
(br 135
(pk 8 24 0x746dfc1aa3a0af52c5aed8a25ee3753c829484a38846af46bee5d913fe656efaab2fd96e24d28344b7aab21098512af48c8f3da9eda1731e2182990df629108e9e1ab6a8f5615f52ad2b9c1c7f33e8e376e837fec597a6f1baee9e4ae77bc0f0e08c1cd4ff7b52c07251b01e3eaec89bd20b79568522091fd56312f50828fcae2a7b83baef51b497765e9195694f78211aaf77c858de82b05c67454fef4bb315baeef7f25e8397abb7ab9d77cbd9101e2f5aff959f6868de564682f1e6f52977067cbb0d6b21a910dfff762abed7397adf217edb5ba82a39292dd74e82ac6ddf21a03ded356729)
(pk 8 26 0xfcad06df97ede1b4260c230b5aff2fcdc9c073d8179e872a2bb69fb2100f4b12cce9d3ed76570db1b3f9c45f52f8daf3d673a9e873ed12eb48bca8e9b17d9e1bc77b95aa402f54ed2f16b2cb157cfb2db758d762113bd4ae650d6357dfebb6df78daf78465788f79abdf9d56a622faaea05edf4df47b9c97176a6a5a6f77ed4f36add7ec74a3995dd65ec3a65b57bd8c4b1a5261154fb4496ca7047edbae265c460ea780f3be12f9eecdd4aab7b5e4366385af5fc1ad3c7b446d6ee21ad2748be4b933b7d7b94efc11aef048be49767949ceca9b4a3ca5572b5ef0e5efbcf72edfb634553db17392d9ee25ef905299fefc46ad7a9beab6fa57256d2ad6ebba2576e2e94551d3e6715119fde46c93))
(br 174
(br 146
(br 145
(pk 8 30 0x178d5f8bb8d271fdfb32e53042f9597f7b4a5868f890fe7e8f7bc0bdbe3f89ca69e06c132ec36f1fded4af216e87de00bb286a182e63aefe8943b0c76e7ec865196dc92a4df07f7e34d5fff7bf67f2515cf03fb4dde390d7b9f6dad368762d22cb479df6aa655e891dba495ce260a7df2aa87579be75116b02f6fa2301e16496ebbd5d21b73a9e527f0d138292669bdbd63de5d6ee6579119fcbe0a2a24c7d141dea9ccbba1197b2af244aa64af9599fd63fc954c53f91eb71be549c1f7bfdf017fd327f13abe2b451a1fa2a9ecf69df8e6264cf38a4933551265c34262d1ce4854aceb8e8df0722e07275ba111a45a1313b4defe724a975c126d07c91616f361ababdc16f516b02516fca4ca1f13e3)
(br 125
(pk 7 21 0x4a8a27119fd0eeb633dd94d5ed60c140bdbea8ea4654102f5d4ea2874a164b96311d6a7c4a655defc52544a36076d7ef8e55f412aa7512fc8c96a386d3e573f8d27c35bf51c692946a4a357129addd048b1edbbbf6a3bca9ef71f2ee1f3fbcadd1ea78960f5c4a1bf5)
(pk 9 31 0x139cdd613d69831b792920fbb4c3f37c8c834f3af9e451f2a07c681e16496a305a8e14ffb06a301e2739b193a6548faa1c52654a5dda67f1cbacdf43a8e4b8e412bc366f9fcaaf7c3a9fbb8fd1472165476fa341f2d6cdc89d459887f6f24bb4d4f059492e1bde0be5fbf85887bf62d96d33b2dc760e5dc0f2ee2c9be53e8c1deba8e637be082120fef29e4e9f1545c319586619da8d49ee0a95d65dd46c682ae51c95ef13fa87635bf17dee4a822cd5f37ca46835ef1f3de6a0ac6b7698abacff9fce1770b277967a3d24fe7334cd4f525bb84bd09cd5efbe4b3b44ab5a9652fd9f8e43f59772b17f7717dee92d32e4564a2623d48aab8163635292bbacfe0e09efca47e343b5fb0da62b3dd4fa6452e67f157581dea2c715ab21b794386c51edcf0384cfe876f81a3673679fdd7638a49def759ed6a1fc38e76e459f3af867bc7c45522d7ee276fc460988b63fe3f6968f352745456af0e89724e6291ac7759273dd713b7eec89d53d5fef3affe0af3c449aede3789d188b9bc3a9242346bef07548849c263f8abb26f2b8e426277dbace6f3048b)))
(br 126
(pk 9 30 0x2a6b3ac1d0e2fadd776190a9ead2913ba46ecf1487e6b732b4590500e24f0c2c8266b7ba1f18ff4701c6b11a8e878a1d67f8203da6c6a797b16b0245f5ba8eadeba58559f4630c936a350b01c25c54d823bdbdc07af35b947f72b561ab6fc13630932afa80af2e33a5489746cf57758d6bf1f01f8f2a451f63f48d1a914c13094c9cdb5a7dd2fd938523f7aa0c575c267dba48474a90995a3d832755d8e2ddcd862d4c95c4fd617ca4dca35fe7828e0cca4407bacaa3d6ec3698b5ee924a0b17d362b2901cd75e02fa57ed4d501dbe8a4afe4583e9ccebc9679ac73c1b16319ac5ac9d4fbdc2cdb88b31fa98df6c731a5c3597c8f24d22a3828cf93ca15e91df12ec60a2b11f29226b7f0b5ce77d45f055797b8707ac3a7c55055e8f1b2771d198d15d29105373955c7f636a4f)
(br 121
(pk 9 29 0x3b34f6d61b35465e711a297e35593986c6fa5adbabbff91653f95368702d645953595a35e98163f4dfa8d4f6c6194369122def520fc1a56bc16a397f5a8f2bbd4458d52a43df82d94e68a2306c9d465d32bd490e7b420bf1d0adb9ccd704d4358d8d2a0c83ef51cae5deb41a35b95861b1ed46a3bace64b7bcb596e9d7ecd939a8e77c36ebbfd2d831f409db8d22232fba25a2bf66b04c8b776a9f83f65dba115fa8d35ebc32e0e0b08a11ce1c2a8692dd61143afcb26269ae9f766be16b519191604c5515d6a79af4c3f29e566c571f8546b4fd5bc2dcabb21356a1d9744a289122dce9b52f79cfa6b2603b9609befb06b03dfe77dba165ed1d773bf77e9665c362d6a0dca9f37c16a3ab400fbfe772bdb86352be0db2e37d79d2df1a7d959873282c6a1f82d7e6ae76eabeca91bb9163fd4f7ee095f86add37abf80907bafaee362caa4288d4f9ba1645a8e35c30a48b45359ffef69adc1189845844e604b561df86aa5916a35f8456ed308b23ad37086ee7fb0d47634dadd96365bd3dcaf51ac93)
(pk 9 33 0x21c0ebf632743a892ee261be0837130459ae2a8ee5d3491ad6b185bbfa480f7fe9baea3ab58c16df12b94933acb5bd4bbab9180b03ea84d0ecb84b2081dca5f9aeeed57eff4dbf64bbae1f7ab941641359df0da17a83637f098ca22d5ac60b728d2a0dea1f08c916b4394fc775bde57e708b18f5e24dabd46b37e796e37dfc1625f3966159eaafe022c36086f9ceb12c92f5c975dd476fbfb186f9ecdc5acd5ca466f0d48c6b63398931328e6f5720fec379fbdd9731c2786127ef7a9a63f5f0743f1a6799e3599e12705286d172bb18b4e6a3b7c8c5efb2e50d66f8a1a91632a52ba2e4eb2c6b1ba1f9c264f2908b08b3d8bf0dd53de45b4d9e350f78585152fbed4acaed98747292653f9878b60c379cfb1ed8ebc2d7ea3586b8a25c7b21ca49725ae8b12f9c3ee56a7db184d149e7657da6bb98653cb58179b13f7b877a615bba24c35253c9e619a6bbbaeff9d0400f1b7e462ee52ad1c996bc458292e82f7b1a243e8ad3073dec652d8a0b3c164b9cd141214fdf5dd5a7b48b30e090fef7ece6c733f068a4b8d97fcad5c9a1))))
(br 177
(pk 9 34 0x3da4ea2a48dc54623f51dcaeb253db7ae21a1f08b9ca57704588949286c7d57d7ef5a337caf8dd96e70eb3d56baac095f8ec32c6b1a1b759970671bd63b194828745514df495187d8ba3f47b982b5454d5d645bd448221ba32f648a5be45f69d67d3063a307c4562d736b55c9bda3ea49bc6f85f3c8b191168cda0249ec71ac1ffc25fda39c09478ec85f19bc5d1b845deaadeada1f1517dd6c702f166e77fc09ecb81773a2bfeab7ab957a7e4a1177e6fbf87bc8b67b1aadcffeeb01e4e962371ac22fda1625c3e927f051575b1c6b698094a3f51c078d4646202ed18892f3edaf505afd22bbf907c08b0b18a9ebbac4df60d5f089df1925453dfed1579638d624c4f4206d4994de58b2c89357c858e311bafd8dce0cb5559fc943ea7a3c4fdd2f41642e702db41afdb7f5e0234665c8b25dca03c9d1f5a6f6a2aac62a7afc941127962af73befb7486086bf6b9d089df63758595e96d0435c909849c38f7c763e8170c8b5c5620de8380f592f68c7f2eff835084fab7972abd4f25230d41dca47b1abc154f5253e0929563f8a3db04a849df9efc753)
(br 172
(br 146
(pk 8 34 0xed6dcd12e283cdf45c26ac92e993f86c722b09e1c52412e8d2083905bc06f6b532405bb7a9b5d71d8c9b54dedd1d22cd54fa24de1345d32393fbf7470e645cd812076a48b8f05ac8bbf105d90387be76a384c05f41a5b06e22e8a475862d89705cc7fbf04597411c1aac9c276f358a43286d1ea58337a2e3903714751513916ae1254b7ced7e39e12cb5b638e5647c1aca532c78f5ddf7cda1d8d92ebf24c11cc9cbb1d05a1cf68395fde1ad05b1d30964e6f60d3e4b8764b9124e6f2d63969b5)
(pk 9 34 0xbe3d96408dbc683a0ec1b2c9d25c84813d6c5f6a9b2e5c454ca2bed4fe0e4daf962d67b5dc8b1ac88da095f81d09a2e4b90927a3cd60802f046f32a582b0dfcda3b08b7151c0944b2f3ccb9ac039191ed49d0d48aff1825bf9ad9632853eccb90718ed7ea34ff384f27c6e380a8522d049706c6a3dceab5dc8d9ecb5da7c76aef781d33dfcbb6f51ccf3584c22c70393def39a2a6dc4af9191fa657ca98f7e6fc38d8b4c369f62daafff657c7f278bec6571f2ee2d635859483407820d32edebdf0e9da3ea3cfbaf9be656c512152e854dceab0e01daf3846da73451d89d0d8addc6a166d6259da922c06dfcbb956fafdb1c148b5f9b7887f83360dfbc83a6448a9325d4d86f8205dbe8a8babf2bf12d37f06d58370cf7b69ac258bb05ef36b0ced37a451e0900e136f1dab938dad49df497bcdecb273b475f84f771ec5f63845a604b3d8cae1f0124ff5))
(br 158
(pk 7 29 0x322b8a4c3eb129175259ebb84c8b630ae28b5a3da66d55a14f81f27da94b8a4d581c9e67f383e7b01f6212eae1b255302fdeaf829f8fc93cca4b0c9088b1188845df93f0422c72aee6d25da6cf18bf77e84113e9be77c364a3daec465729ad)
(br 178
(pk 8 28 0x1293c0e531ac7f3dbef8ae4e13c5dd7d4e0b06f503581d8e8a4f3984f2b861af6759ee9351550ef5f272af6fc3faecd6f23915bf6a7bd514d50e4b829cd8e571931b555f4922a93b5ca5739b3c726a9613a92c90bd5f7cdf638e50e1a2f9a95ce6655fb1fbc072788ccbe190829b48ef328647b20bf89d7efbe139a4fb39bf64b53c35fbd76f543974637f2ec2e9eaaf25ef71f909efb3623905ee21ac713bef94f3da4505475fcf88ac6aea389ea79286995ef1f)
(pk 9 27 0x139177716b0fa8e165ffbc25a4b2a9632eeaef22ba5488571e4b8f68204317dfaeeee3e9be34bc95dca524a1bad2b69e076fcd65691b4c4f22e41f2116aec77bc82424eb1939b42af26b3623a0c8fbf5e8a4e4b89ea46d3d9fb790cb509c54feaf1091f386b274964cb92e7514936abc3a7f2aabb1fc8b3bede3fb9cbd2792bf66e1b8d6a7863589c4f57b9c64c345e1ad160a29e30d0960f417f71748dc279af92ecd6fc2ba0a986c92bf9458977b1230a8d65311888cb9bebbde80ba58fa1baf8356d5ea8e4a528a199f7aaee0f94b1d4f531386afc841f5fbd42c27e213fde059ac11369a949163de3edf096bb06bbe4ae21692377bcda35bef8f62eb06d30887d5f13d94153d82c6b1389efbe53232b4d322e0842235f8ba218255fb1b8589508ebe65c9d63aee45836da1ecdb4f0de3c2a0735948ae3a9764142bdf51df7c22e9e3d95f7f1d8123736a6c6535b1afc9caf908464f1bc906ef4227d780e7b5ebaabf62d64a13cd78306e46a7b1ca4957ac1888afaf8de7ca787ed))))))))
(br 178
(br 135
(br 156
(pk 9 28 0x10e7eefdd72593aeef84c561d4d3ed5455914eebd7d7f2413112fef41be4cafad82b899ce48a5d7e27f12671bf0b6e37aeb39f972679c1811f335c9af253f88c9b07ed9f007d7cae1b257953fa8a47c573b15f57a0a9e413592f3e165ea77da6032951c94134d7579f87de57ece0aef2ff308931316dcdd6526a5661d9f712ff549bed2fc7cf6b392bb245f4e3bb26069fb7d4d2b33be24c66eb356376564c3a734b37c8406e62d0dae822cd35b137d2f6317d0e288523914536dd75126c6979d8e6552b984e273631d099f675cc69641ff68c4092ddcdef711c4b7d56d67a8fc1d9d46bde5b852ddcc04e3520277f8e1e48d582fe29c18bf4382ac9c92137c72911f8c547257139895944995fc81d03f1053ecc2257feb04b9dec4a4fe5fd65e5aed8ecbf9353ef575cced9a6c364a617642b046874df076343aba8298788fe4a65dc992d3e5beb0377ea77abae1325d7c4d3b6d9f6ad63f35083526f877190b81d5c85c96442efbfcce5b7339343f9d1)
(br 146
(br 87
(pk 7 26 0x10f58fe3a9497188930d1a2f81d861345c76874512636b712ab9878f6dea631fd9efcba8fec6a386ed8f8341de2d96649bd7f8bac6f7872625d47d07bcb9a9c1acea21b12d65eacb29151d8d87b643d1a9356be338d67f7a87e9e48afc62737bc662aa787f4c75e1b683e531e23)
(br 165
(pk 8 30 0x10e6a4cd1c358eb8b547651c93317b301317012ca06f1b668b809f77ab55c469ddf6e413961262ff63de4b8b094c875d726e4d94b9d725fad2233afdfc6121351d8b3175e507a492e621fb5bc6e6659571f63af8c5fbf489fc6b02f1c9ccaf3e0e5a9f9251461153a8264863c564c7e3435f6b915f649c648838846b83c1a0de382a475d1c49b2cb092feb21d3995d8b1f9a850c2d4d932e08e46b173edc4fe3b0bbd66519d5ce665a96aa470c3fbcde947571f197143b1a73069c8eef291a35db8e63e399265b850154c1e6aa4bf90fe57e0d438d7041f7941570689a5094d60d28fd61317d0e3b3ac53152bc98d5c6c5729b70c4976b1fe448a7e366fc7511f3dd8da818e2efe7c83)
(pk 9 38 0x1ba03c222b795784c667f30625ca4841d5e25c8522361ad9c6ac7ba03998374fee4b43bda9a7931b743a7f43bae9ace7351c225cb6d72d85d3ae67c190abc42cbb674acedae75c591f6bdf4d76dcbae2ba3abfee4b53d3c34799a427f4d757cf6b384d24075739b755e1130d2eda31cdf514f6a6275cae733529259364b13be29c357c0e4b538c76227fac7cc1a9e1132a8e77ef40e52fee7bf5b8a3cae2a5d5ccfefdc13ac6b294a01b77d5f5eaf7c76048d7862d66d0d1892fba9e67231e668449f6a4b7e3ae527b9b446ca331ce0abcfe8bafc072a7bcd65fe3e18687d34fcd91c82afd1e3324e37926b0834ad873e2d149a0868b759a8ebab2c30d162a9acf937cbac462d78a49e253cb3399fcef80f60c3e9ae4b5e93f5f215392846ec92f6a6ba8e555c9a9c2ebbe115eaec9bb325ffb4c9ab7157aa9e24cf7e25218968ae5f1498da22a38aeeb9f9eaeba524c12bd359c7fa94b27c4c33e3f21f8e74c4924efc26ad8835ea1c77c1e7c85aad333b52ecb11fa1763351fa3)))
(br 126
(br 145
(pk 8 31 0x5f8261345a3a7dddee4d8b17f6ca3a5abe3f759369e8f4da2ef5147dbf720f4fd7893b6ce65c63125710944b754cf5bdcca25823348a6d1efe53c8b83a493207db976b9b7b59771e0dba89d55720db3af7dd6c73f80eca9171c321c4beb168447ef771478aaa78ccb115388d9367f3c4b36fad477aa45ed19af5863e053aeacafc727ef52501ee4c8bee9b31b39863edd1edee55e6f90bd57e1f1f8ba0ee2eb0fdfd226525b4db49a1323)
(br 187
(pk 6 17 0x870380e1505c426335499b54f4795c4d5ba3c7e650a67a320c563803f0ca88c9ae4780d8e0a6d75dd8fef6ea9aa6f838e62639d6b2b8ae33b14e4f74edd1)
(br 201
(pk 9 27 0x974fdeb9375af7ded7ab3f19daee603d7ebb6e92c5f9be0e094fbb5f188be351e09865f71188833992d9edd35db29e8ba65fb11a2abebb1f9cce4c37f31a6eec556dcbd4ed1195d6dba03d96f68c454cb7f1ef93efd883189a88c9739a3e2e89866392576aa6c5a2a5e92ded56b1c9ebee9b68b5484662b0767b89fc0c2a8adb9127c6f838fd36e2cfa31d60e5de8b88a9ef7a7f48a6f1da611f8e8c46e22aeb679fc078ceb45d74d83bc5b3bea7a585ae3dff68ba25abf26699c04c1f18fcc6553e7f6e92d7aa7e369bd71c6209bad2e29f14be6339041e32b07317664fb2d8f463fc7a45c420db66f908b546e39e6d908187be51f6d229963b55c4ff24cf1fbf64b80c26666d81db37b8a8e54f62cda8f519da8b8fcced3188cdc60897bfa7c66a345c5a136a459b87)
(pk 8 27 0x30c467b76f182b1cda7ab295d364b07be26589b776a32baec36b80f1935b43b3720467f6c9643ac53714840fb6d6ef6a1c455ecdc9624b1931628443ee5dc5925df13ddccaf0257620d467f4d92d0eef8cb7a9fcfcaf5fbd0c33f60dc9a2e0e732599576a30f95ca807dbd328dd736bdd8e9b4795c85c44633153666b4426dfb0c1c84984d4ac9fd326a0a31db08935cac074de2258fb4d760fd19cfad9e67))))
(br 111
(pk 8 28 0x7ba5c1b77c58de8b308b9434bda71597ae556517e0cc360f620d61b383754a761b94c31bbf0fc7b16bb62670d23017959c360d7e1a2d72844ce2b0ed7c53cbaaf4261dd92c070d0ce0732faa77dbb595b87b19c4f946d6f8871b4b9caca6ad7c4ba139484df57f19fb03abe6fa9e43830234276b6bbd10c3ee5b1f3dc6d30e887e5d5ea9c23fe6190907dfa9e1d16c34fe1d478e414ca4baecdf2306ebc3e9fcf362672c4079fa31841a76a46dd32fc4b51f547e3151aed860712d0af4a76c1d9747f1db0b626f9da07158611b159e32e4fb0d18ca9f5b0f832e589be3f9e566ad697afd64d179407af83e848bd9e77d7607050e9fded29d10369dcf9750e1f5d8aad157c96a31322ffcd)
(pk 9 32 0xf7174df5649feb0d6c534ebbf6a9efc54f7f92da63b4975526fb45d0baf6e1ab21a17793253b9233df9608ed0e728db3e9a4980ec9824d911da1d5aebc4d16f76dd5e92b0977ac654f8fd7faa06724aae4cb72566ecb079e01b055919cfb95b47e77c20f3d2446736e9be37d2afd9c6c45d7264b29aeda235f92a8e0d6cbd7cdf3bebb5eff87b0c236567583050b2d51937aaf5b2c31499cdfe4ad89be67d99862e8ecb149126731f812e55e8f9ef4e4b6982fe5a1757aeccab74392a4828930d01f8bd4939e3bdb36cff2e869d6cecf47b55ea1f53abea79cc4736fe0acc2edb5d86552555132ef57b576253ae6c0ee2f505126da5a8b0b94238a1f817a44ce4197224caa1d328a2d988d418adb6f6b59b973c083eb65c3f0d7f86c1ace11e7a44bf872ff2c8f0d9edeadb4b08c15ea873ad9df61becfcbaa7f9aa96bb6cee0ceb3df047d74e3b0662f99d3675eb3728a2a0c0e1d1b024463b308474e838ca7737f21d127cd5d137dd6ae52a3)))))
(br 165
(br 139
(br 126
(pk 8 26 0x2539997d23f024ca12b286b922b5bba5fc35f10fe561cc585473d283da25739b0c9c5a2f5956c2565d98e614910aab8aa8b8d665cf19492142c7485195fc4b2a1f4d678546da91704b7b44cb9749949c14950ebd2a0bf0547216cc3aadc15eeb515d522872c648ac7fe20e2595c6fe19475785c091744e2e65d6413d266c57f5adb31f838b635c8875ef7d5ce45e9060b20e3e15c83f0c7f24a80e1faf4ae5313210a12e496c7e1b2d0837f0ae3f13549a44721d6ec11a304e1dd91d9bb2b352ea156a1f2dbd522e628c1d940b012bab2e7e3)
(pk 9 29 0x650fa8e1d03c22698d1c82307bdc3b3df3d844d3b7baec22b15ebfda85895f554c32cd2e9a7b30555e48d45d1adef2bf4c1c45cd74c5aca36548a1c2ee3212bc128da6003da76e2fb197e15ee30d0616117f96ca62e8220e762aaed46875eb5130130526b95ba40e16d4b11a953ed05246b5e9a4cf02d4f726f6aecc2c1ab22b0e8aa1b748e5a855fd04cfa25186bdee909a1cfb1daf58321e23ecd32a16d0885ca9ac5d05439ef0b4d885a98c6b135e8ca09b52d651dd3a676351d954ad6671bfd95792c4d9dea936166abb02c296f0e356176500fbd7f053612de69746968b4c15d22a908e917abf880e1b0a657882e8c9c308586c35c52495cc5d4d66a95edc3a689545ad8cd14b7bc5acae922baa678eb1ba426a0c4a691a0dbd4383b1ae6497d868a5e7af45ac69506cb1445509a5eb667afd0e2a2cdd9098b5d7ac6737b5a6c275c3443a22a0e24e5868add9169beb10e40e578206f4517b1938560efc184e0abd1933df9e399efab25ee0c5ae5edf94c555478905fc034eefd4fd8a0f69ab2f6b06533fb5fd))
(br 123
(pk 8 29 0x7f710654924a9fb351453e41bbe83b462e959531cc35b594e1c1924c2d8d131c5fde4e7d668ab80fef4a274fb19a984f95d9268dcbe8a4babd68e30e994bd0b25775c9751ccafdfe924c4f2e6e219257df0646b1a1ac32c6725ec4bb51a27befd9f24fbcf203d18ba5ec32735e938192f7418a7c4bb58b44eabe5fc3587bf7ad8a13f159364125e9aad92f43bd7068d938f69f1fda9e4a3790df13104efeeb639b044d93566c3feaa4b1f5c7b710443509e67cd609f8a4fbc0d7fd11d6fe943293b4dd77ecfb3ccfb1b45c4ed29bde714a7f73bf05d77d35f220f1a2874e62cdf7ca6d516b689499462e22ee486284680fef00f15d6ba85d2d1fd94729b2f465a2730778939e493c3)
(br 127
(pk 8 27 0x319298d6e7264916a2e0496c0d651c89345c09077dbb1a58aa211d10f1cf0aab7eb1ffe94f71758398639255d8fdbeba524498125d02d7a1a67b0b524995bd86834b685eae6af7b58684b168ab252075e9858304cba1754dea2a8178759e4a1cc93995dc4ec531ae7d180aa7b50e8931ac359a4ca12665b72455cfb75876e61fa904f2ceb0e9cc27c4bfa3270ecca2d6d31acdf4d6590ec831adf87cfb254967)
(pk 9 30 0x53c65a80b3fbc9496da9948a0482c2ce8e2d63214f72b13163591afa098134209af0680f4f75ca9383b26dae3cb19437ac2e98fc9959e5c99ca4932bc32cb689c83268c882f09d4ccf126328747653214d8ab3c154864fe0702f7e8f9972494793ad3f47acb3d24e61a03948c947af7e8d644d6776b3afb113803fcbae9b658ecef8b58fcd4935efdbd29adc3605ff22acb1b7df0ed621d339b5c916e4e7279038c9ed52cf3983220c687ca7866751c2caa8aed7a1f4516b29c3791efb44079cc341535fa4b32c4ed90abd5d6737e9883f9eac858321c9d8caa449a6484a6cc5952dd6c97759f60df916252d1733c8f803f9396a893295302aa4554dfebce78768659e4196283c25e7fe9f667069da49271614f176e5bbc89854aae2449ca7884eaf0680e06d9f44316b717c85a8acb0b0b1075dc1e4ed309edcc65262fa1c073f84f96039fd9dd736d4d1d98bd6caddd6871d86e7d9e1d55fc76878a1d1539b3c43fa7b1b2bd0d5781c1af29b2a62ff605db97b07b3d8c28d3038091d85a6dd676a1c14272e8a4d6ed4c3025fb63088d2d37a81c659eca33c2c32c6fd29bc81c7cafe2924b7e4d84e32cb3f9499ece6b))))
(br 145
(br 113
(pk 5 27 0x85ffad303b9496bb51d8c661af78659e55af8ff4e42d5175e4a43e8a0b06e7c6279c3)
(br 167
(pk 8 35 0xaf7724e09d7eff089984faa8a6f8bebdf65957c959c53e4afbb06bf84e0df4a2e921a3b0309ce9334b836b1149581add1c9f62933a8abe2d6eb89d4160d7f275ef92db83f1965318a46dc4feaf1892e6109fb80e520d19df4f712ec692ce3a29cf00c1a333f3db1c25fcafc930a49cc1fbfbcb717dd21d1da2bfd8e1932b3d763d92a6c4eda7b97e548cc6bf1db7b62d5f0e9fd3ecf60def533efbdaba2db3adb5d4708b936cdadaeafa9d7ae51560cccc25b6a93a4b892f79714917efc56bdf2c5765bafd1ee285d8e588ac97088c81b0cabe073a8b8b66f799fb98f3c3a126fe339ecdb4f)
(pk 8 37 0x249b42489a9874e4dbe57f55be84b2fe9664e30886bb1658a98f6391bfca7e1fc387b3315ae4a907e3a4e2581d0e3308b4d348ce543f10130b3249620d4dcaa7439524fbc6d494a75c4e4a76b95a68f0a4dfca628c48608da0eb19fadc467e9bef6b8bf87e22d33f4cc6d9f45177fc2324c9f0fe194882ff84d8d5ebd728d2dd5d9f908ba3b1a657a87f790b5fe80bc7608827f344982315da298c26a6c71ec6c2de34f8f70e41d3748ec824999486fc7ffee787ee518d3c7f4fbc9be42f51db3d9c11eff75719f7974a2b2c8293e34ea2ac834c4ca331527cfdb3251db3fdcd30b02ca47c1de7bdef56faa3b18fcce6536868c6afa6d4e3385d471f8e5d95db54464a2a426732b4c35c6097e62f753c3e0b03)))
(br 125
(pk 8 38 0xc665c5d4babe369227512e76d644665229efadaf7c72c760c537a413f8d0fe18e61a1f41670476fca197a866821f11a98c3521aae35a328d04ae2d6b757dc485ea23799a718719c65c15ebf6f5119863fe414355f712c52aecf736ff9246a55123e6bd58c4b6e1953579874f1ab3fbfbc1187e8f4c0de1938f346fd9092df9d630bf8ab958c366ae78ecf2ae7bd4f3fae4830e1e62ba55f0e90ad8ed9e8bbdcd5f795da853f782a91be4a341a730eb4c769aea73390a1d84877ef2708a7f32e36d8abeb63eeb2e2c1995ef1fd29cace72c11fc46345b3b29f4e1da0a9c3d138b4446f20a2ae9329fc6d9f1d9a884695dea1f26a9fd)
(br 127
(pk 5 13 0x738b8ec154ca5fa0729c2c4be195d8da66735)
(br 185
(pk 7 19 0x117455f4afd6faae9f633ae29d109caccfff9a3fa153929ebcff035eb94fc2ad10fd49fd95a67efb9b54bdadd4d01e4ffe86b957a193f82cea26d7b8f83fc45767e38cffd3d81bfdbf)
(pk 9 37 0x3c8494d52afbcaba8ea6c314fddd622a9070c995a63d9e4633b276a88c5d4908ef7c621f20fb9cc20f1cf3763d95c34d67a8e843aeae1975b4e28f6b60291bc6841b820db57556c4c75e3f5efb1dca5b1ec975de18a67c474f4387b3c8f88c4ed3bd04101f18c9b26f88cd536d11ed76cf6ee1985a65468e54111955e83f6a820fb3b470cbdc703676af9728f4127759f67302726bc1424b75dd5414b92ae525dd6735db4d34ba8715d6ce55313056496d9e2baf67cf2a6c713b4cc3d139025cd6786994d3addab8a4cea2df47c46d33cc175b1dee94fe1a2038d49456dcbaab3d0b94a67dadcfecb25c7bc3e22bb681623f03bdabb33b7d47b8e8a1758ba927f792a73412da1c82957a1b4fdf814fe561a9f443b5f9f82a3d045d01e4876943aeb345cc3f5fa581ba39e1f2a5b34789a2234d1ece4c6823d92ecf254df7427f2f5b4a6063469e521b257b80c89cdf2c45d2b8aabdf2db459ef2a3a1c6bb6fa23c325cd19ad3369fc0616012bb23e6a49625392a98d40f04fdc58b68687e323e2307efc16277141a37f86a1b32a695068854f1f819fd8ef763aca49343ef2ae03cf96cc6164b89a923ea57aff41fd)))))))
(br 185
(br 73
(br 135
(br 156
(pk 8 32 0x1b3a2eb4c6b51c461b53ccb8a92807374b449be566be0b37a11d386ec63e5ed786ebf673199c54930379cec25258ed4e6e2265b1fb467068ffc46e7dffa4bf62b25d8d1215adb984a070992d0e9fff25e3cc78e034ba377ed6eaf158935666abe74a54392cff675386d8d4752427b48432ef68d7fb2c92ea390994567f310120643812131d9cc85d29f76b8ba94c637b61bf91cd5c7778c4ff7eaf99db69f51de41a24c7b25c56a3d64bf338acfe2a2516bd57c84e6332d92de5298f1cff8f2b9b6ff5225a7d1)
(pk 9 35 0x39c6e0af216668abfa3c33a7844ce29e09c64b3e7383dfdea9ec737b18aa892da9c974484bf67792ef3ca7e51ac9a22461ed8d9eaf8d611251f2dd9f4611876cedb96fa751089a3e52ce7790d5e87cde3fb471845468f24def27d5c3fdf86a45fe870231ba2de18b237f24cff8f65945d4ef7844ae362f6683da7dfb25c0a465b9a4bfec7216e844ae4589ff2e67f9ff8c4995def65a1d4e159b5d3ce99fedd1f484ce4e9cd4663a505018d6f787fdc11b646e3f9ed4e8f1f422f2c657af09fcf3178c1a6e9b2dd9414f722c7f1b9a4b9280def39ed9480c67e6a914986c664ff399422dcd5f39efc9a078637673d78a53fed049a6afd76af638ce7e9e4f9d454f0dbfca7184b46222a291294b9e8c6b18abfdc25f3d8c36fed32116e3496d6683cfb3640945cc5b2cafd474d92603b28361cd265ed964d9126164beed716f7ea38590a51d2e678d9774f8096ce3db6e8bbcfd3822d1e9118972af57d6e33679cc567d5c6fa2768ded25b754739829fc681c526d308bfdee51a51f1c9cfabe1f39ef48d5d19))
(br 139
(pk 8 26 0x121186d6e35a1d1ef3fa15fd2b8c7d4ee2e5478666e870d8d6a622c16794788e8c0ff9250251f14cf1d1bca6151f731ec65ed9397f5e4d857f71c370749d5f698e59ea711a3c7b6395d122976c369ad3478f6c76d6f71165bff43bc87be5958a15730f82cc4488399e95ca675ea1cde6539a3cae8fa8c6b0588bf78af06b9505fd1a574a6ae13ab4de54e1f054795c346653ad)
(pk 9 33 0x289c31cf57a8c27db1b6a6a343b2c729a65c631edb9c69ce322f9eff6a8dfc49a4cd1f4db420a7309c659e68e3bf57427dd3463c946653ad1ec6b2bb8e5213d3c1bb5e4ea3175258dcefd82b3ce669908cd6b1c955d0f858f7f389343abd6e371ad154f059fc347b17c54a44f4e7f87c355f57a8d4f5707c24ffd5dfd2b5b586d2253479fd4635b1db627f27e87c27ad57d46461d549d1ed83db37abe2fbcaef34468f29a9e2b99bf43f3e115488db7203c6e0b150afe8a3571a3da54d5fb4db60731b6b2915639380be4cadb93a886446d31f3fb38671a0df7b9c6d7b64e0d3709cc427e27bd947b638155c19dd1b6958e570b03236666d950c5becf8190d67328ac7b638aa7c6e0e0df6dbc2befa6f1ba6ccb1e51d7c7bd8e9adb138cd3cdb138a4b6bd1ad0e079ff24f8744edd088f75e7b535d7088f69b6ebcd69b6f7abe3daf5777ec560a8f2517d8e3581d369f7fdf87cff4f919b7a6317b6339b235355a3d9b7a4cbbc9414469f57de51e358be1f4db4d8efe458cf216e87c5b82d8fdffe3205cd5798c1da2376d8d60ec8b528a7bcf7a8c14091c994d95fff837b635abd8c686b3115793fbf47bf7)))
(br 66
(br 135
(br 156
(pk 8 22 0xde2a929a961d6aa7c27cfc95b65d52093ff6737c525bd17131aefc81db3b3e85cdf7ed124de2c62d1d9cd5e31b6767dfb328edc7da1de8bc8df673718cdff686ffe7fcd49339cdfc0710e949739dfd8d61d1fb3729ae3e8931da69be8957a5f38ceffc712cde154dc767d9fc56bf1beecda554ff891880f27e686e5d19fda23791f1e67d5c2cc963587ce63fc2ec77263e95c078457aafa7)
(pk 9 33 0xc61a237b437a79be2cdba37c03fcb38da3672d1c963930ca04e3f3a37e3388879026ff1d746ae88eb4c0d7f8bbce7c73ee57f2ecba1d1599c973407034368965b74766d375ba9ed3797f22cde538352b994e2ed964be4ceff0d11b9c76e5714dd1089bda6498a77f6381d34ddc7ee4d73a9d35cde4a6d0886e475e13ace33cd69aba3b37bdf3ccf74a177157a2d186e00ef46587f23b0ea44629b27c6897ce2febcceff62c97116310c4698e7edc94259f06d9d35362fbddb4e6e539c1cdfb64f80e46aef79486fa741a311a458d6c7151557e9bfe2933afded9f227b213217e233b78bbcf57af5370623c9b466d9f24c9f67e3249d8e2639f9a112537d7e5d0c47f4e088fdef6351c941c13b3e6fb38bae61aaa4114a8b89345153646b6363ffbdaa701e3157fb977e4c723dcd8d5da6ae84fa919dcc6bb5c0e292a2873ff184bc64a23bdcdb4c6cf296533ca5e5ee731b13f8d2e57db12ce376897bd5e48b1d3f38ce9f175e55d53918cfba32068e235cf346fcb2d81caf3e0133fbe8095da6b8177bc7b33bdac67e6f9292c67f21169b75feaebddca52231f))
(br 139
(pk 8 34 0x7e9f95c7fad399bde4571f21d94c71e5ec57b731bfc698d9dc5a62dd6f5d4bff12d96a6653f4fa259faf46353a76ea68d9af025fd37d9d1f9cc56bd0dfb8c9834ba31cde0c1a3f6ea9dfc299cd590d8feffc8e71e1bd6bf6571222e83a3da6bd1f1abfe4ace5df94a84b1848ddb1acb9658bbfa22c6e1bd6aee8a1f03b19ecae8cbeeda2b99f1cdb790b016ce3f490fa6af54eff36b4c3a070da315dfd2baf5468f53c360b0d33918549a1b75cbd1102d6ef6846bf6cbbb395ffa339a42aae33d39b446531cffc67fd8571c9c03a3c4587f06a32b8ddfb57b3c9434cfef)
(br 177
(pk 6 34 0x355c4c189a171f4bda2e8724c5678e47e29a3739165bdf8c42f8f94c64cf9a26a9926c667a68e64599c1607452b08b06d4d1416da4394d78f7a939ed8a8f6d11bb1de5fa7f)
(br 155
(pk 8 30 0x4a05e1b15a1d48be9b066ee7513784c7b4d1bb1c27528f0d439ac724b8ab1dce37378b581c7b159f8c73f7fff2bbdea79ef06bdebb1519c9d4af68c3f6d0fabc5184e572ace137142e03d2576af5e9ccfef6f919f4c3dd689f60cce75141e3225d7a1c724bbde371957eebb2c80f08a6bfd3e5b3fdbc2d6ae890e9ab462e8df45670af91fecae64e4f9581b906edc6915bc535e1c838dd0ef78ab9dba94674fb68bdbf9febf378e45f153999c959e7b06afcce2eb881da6bb9bc971ecdaf7cded8a37f9523)
(pk 9 33 0x56b6c6a9dd77293803e6db9b4525763d10ade89d5e8884f4f26ddc5f04fc8ae9437fd9f6e96ea7153995e5db7c7d1753546a736d684f8c523227f440951a9cfc2c1470ecb1ca454f1754e11ad9f7e9b5e49336c16fe62ceb8acede2c69b7ca425e494377e3587e5197e6e130390945ce65ef6d9e3915631a4f615568346c8c3f04ee35a4aa5ba6d1adfa6517e3c6fa2a24cdb3ec605e4da796c4eac88c07ad6e86d4c43dfa28fd590daf4a639119482eba197faad2454de4da23571c95d4897c498a68e1f88aa639574fc7af457dd5f9e68c2a95a67f1acae9ec7c0d3442dc40e79a34d37a48ba1d679ccdb57ad2515d49a34e15232b6ba5747cad5335497f4578f12635cd8178eff09addbf31d792b2f6da6a796ea431ae80e3e13d18ca1acb56aba576787dbc5307c1e9c9b2553d5d56c3935a21660d84b756e4aaf0fb7c251d1ae3d8e0a75d1f5f8d6b71917fde0978a5cabbc84cca7368adc46126f22a3da536bfdfa35852ae3ed30b74a6d4fb755d1455e58d376d7e7f67)))))
(br 87
(br 165
(pk 9 28 0x17e273f8e58c6f25a4874859f5a4a06db89d8d0ebdf7bdcce70c83a9e06a532af7d4f03b386993df90bfc561d67b1bdeee4955e0609e1bc9e922fa144994fecf63bf17449fea517d7a9a65038290ba49748bde33a8ee924d7be3913abd5aa7b695e03dd1297e4995986cfee903a29cc622f89d0ea65fab4cf4abd574877372a9ec6cb6899d770c8932a0acd17ccafd7f9b44f3d93bc4f0c8686d35476595efb1ab5d2dd1557a9ea457de9efaca4a28dae61d06951ed9e7510cb94a4a67e28ea59e554365ff3ba534063f1eccaaf1c83255baad364977bc8b01419b72edbc73672d959a28cecba50672c0a0e2b3f78338c4b46254227568cfbae9149fabd5c157110b7864d909e6b3eb47e4a922b04bed0bfa13bf832bb92d199c717f03174524af795c8b0b)
(br 155
(pk 6 19 0x224cf8ef786b11bf8f6f27309419cf5db88bbfee95ebc93c67d30fbfcdf73b39d447ea7b7484620b698acd97ec3ea439b397213748abcaed7a1f05ababcbfad)
(pk 9 34 0x1fa8f1f8bbfec18a7de7ebde13c6547a70a66d7c550ee515d28559eff63bf58c6f033281d0e8a27d757a14cf7c78f665076681c7c5d2bfb429a5b75782c0b7f92b68278f8fc07e4fd7f3f49c4ae51ad5f2582c8c39893258ba523b058fd9e27ff1a422bee8a729ff8be4a528f793989cfd35a2aba24c1a2305928c999760de55f08aee55d2af7b485ba3dbde360fff74c268f9fb941fa7138affe4e845a6af251511d19140e3b0e89de733c64c663a35728dcdca7e8587e6b02f4c575215270fc4ff784f7f6708c25a30ba7811b3e3085c9ffae71d8ba3eb06e2d31fffa3cd313c6b1279e7f574bd277b4fd73a9ed313a98cfef19c073485ba679ed5f7e157906a1d2f3fb3c97f39554d1ce8a47ca246fc6c2321d2fa5ddb55d38bf537fc2373e383f91a6b07ff1ee92b9b6b8393c7b14d48df0dfbcf79f8e7f79383d91d398d9e252ae27f0d0bd105266a66f0e9cc9d21539142cbf2aa78a636b74786929a2fe3f8440c276d1fc54363214939ec9a0b571c49c8ce772d7b744bde40ebf678e47b1f3288c94375dad)))
(br 94
(br 156
(pk 9 35 0xa96fb64b9cf3e15f70dce61595d9e5b399970e151a065de325ca4030a1ffecbd9f3fff81b4b4f2bc15ed3f92efd9ccff08a69533df8361503230075719ff9367cb6877bafd4c7555b92ab9bde4fe736d4781d0700c57334795001d75be9beaf99c729f79572a26733f91eaea50a97c299d5412915717d3ebf04ccd1e1a7fc603fbb4c7c57298bef732e384bde8b1ff3af56e4e874961b4bdfb29e704d5c872a19e3866762ecd064cdefd1218a9f5f3fc8c14f3ff8f89f3f5f88c2c87dfc12cdc761679c327f59347b38071b94ffa1cfe43f3b7cff292bea95e520ac72bd1c9aa392c466f8dccead64feaaffda2ec6d7b4e2f67fc9aa7f956f3993c5715c6af4e63915bbbcda527493d086e2f9487d177727d8353f8b06851ca3cfe73149987e230cafd4f7b4fe1f6563bc90bdd9e5305f10a5fe87099fc9e0184f33244be3757c957e235b86d4f6996ea54e4da3f39bcff7347995e59e425305bdcd63fc699cda8f13c0e635239cfb1c167b)
(br 161
(pk 7 30 0x3ff32c5756494dfae8f819551d22d353cda8751b74db1b0cd5d0f8455f74bb91b9cfde257be9c032331bde63dbbf31bdd4f5231fb9848f9fd0e7e296df10c55f9f21e3c2bd64b74afdc5094bdf5ffb5d29add53907e30efbd3e49807ca4515d12f23145520fc79be2bfb5ef6eafd6e8753da624c461b0192d68a3f7b74fe2fe38566b)
(br 146
(pk 9 31 0xcff7ffb6fdc66c6639f09817ca835ba749fbd06a536c6c1ab6a7837dcb7f79abfe1e8b133333fa42fbaa9acdb2db993c17b35ee4bb6b86c2c93c3629efd328c679f69b6ca98eba3fc684445abd15b6f27e658384585865dbad23c746d859b22fb7d75c36bbaf51ed308b754eff33bdcdb3f0359d775e8376d4f36b1b16e343aa7af5cefbc667b8ac7836ecdb42364154f198588acfbad32de691e7e32bde42e2bb3a8b4ff6af568cf3e27f6c166245894439273e6ef492ef78dac6e793e542a3673269ad8c22ff67bdb647cf9f8166dd470a0d2df67da61151c96dd53ebc9ea44f92edb5793d8dba0b29eb5fcf70cf27afc9d45793643aa79a679fc708b0127e6f9d458c51edf6cda0fe7eb27fd1834a9d558f4f36c44ff1f8d83fff116b6af6e9087f4e7f9184f1f8f93ee639d0f93c9f539fde8d56709909b6df08812bb0f8971655e94db5bd694f5d57)
(pk 9 32 0x5e81c7656576cbb94e26b058f7340665175a61b575ee4b0da36cf9cece4f00ca928db5a4d2eedb54e7dd3985457278935f80ca4459cc85a665575ee4f9fcb7c66331cf93c62f73397e670315e28a5cc458aead18bdcb722d3e3f2bb613cae22c6b63c893449b957e52ad5b8d20b699080ccaf72b998ce63cd189284f57290190b4d5d32bdd7f1e2bc9e3914d6ee816c6f71fa3c6637e473cf99c0ebd37cca03174e6290fc9e0a6fa44ca03dcaeb92abe5fddc066df2424b699edae82deedd1f3ca68a849b9af41f726f721255e99c220900cdc6b058555c13f6c6c9a7b09a4f7fc70dce71e0195c1c57dd6f031927349eafcfd38070b2fdaec0799c9f34b6c25c9abe05e875dc6b3ae62a3b954e6d56cf9287c16aeb740646029164d7f2b87dee479f9cda6aeb6cdb6d29ff15e8def))))
(br 109
(pk 8 25 0x229cc5aae82c3e3f16e4f5ad13dea62a2f88c3b32c9d5c3b2dc349e5c8d6871396ff444877b68a5b339b6855d465c8baf7198d60e0fb6ca65b0a9fa4eff056383a28aa1fd199dee27bde0600dfeb7196ee677ec9d5f5751e4243e2f89e0af72b54c27731acdc03d695bef2bbf44f68f3afd5bb6b7369b67e0b4388c570a058fbdc5f00707952b644078f27781ccc4385731779b75a1f7650ebf169cd1f3e36b0f8bbe7c1d0e32a120a2eaed146d7b75922a3c665cbdd4591e362759dfa73279b6670fa7c84a6d102d94aead2b2b49317b3e67274dafd7b94c16a3c718e20ca66d47a7c1667077b87c4989f94b717c6e8f35f9)
(br 112
(pk 8 27 0x6dadc6600ce3fedea7b16911bcec16393ed125b1989ff40681febdcd6688ec4e2fbdc72a305a288b198d8347c7b427a733a250e5b37c87f55d1164606feab80d27fe92600d12375fbdc9417fd5d2e50e22d4633e8c78aea61592b6eb435868be0bf7b6dbd5d56a7d7e1f69bdc550da4417d5c6b882ffffbc22cfc4e8a116662daddf6199d845bde160d2a35871317833b5ca2115d8adbc6869af8ed0795def1519a9e4b3ecb64f2f427eda7d5a2d37d5f212e8c8729f48bdd5d693688175a2f87cb6dac569f9989e4392635f9)
(pk 9 36 0x1723b1a158a13a97b1fbfc9d1a422e7cce03ab9b96f6d1706ef248f14f9e55f6c114f96b53845ff89f0d916ce4fd7cad332a2b99e2822c9f03ed86b94aa8eee4e3fc45edb88cdb4b74a6a9c43b2ff88b517db0ff2c372b8e4ed4bd5f2abb96c6928af9c39d1057672a3136afc8c25d1530b71bb6afa6a8e09cfd77333ed4f5dbcfe86702d6952b9294dfad18f17b2ef36b0918a2a9ecb234bae3fd31ca4a06e0f7ecb1c8ac364bb61a5700e4ffe15ffd4d4ead2a6d1182c0c05ab88cbfadae86a92a9b951e75105803aeaf435ca67232ad31f12adc328915b9c768f4557466532d97c6df933bfdfae51586e3fee06f395aaeaebddfa4986e51cf92b545d74a3cdef694fa2d31a2ff372a1a26e4b0fbfcfb43b06191983a8de449df80eb6790327cac9f68bca8ed31989351c50dfdc379bb383267019bf6c9e39c0f3ed37b9bd1e0b0189cd60164e6d729288bdb15a2b443e8f1189eae96dee2f8ccf60de45b2ce3cffe892d90b45d20b1595d1ea30fc642fc5126f2aebdca78e65a69b5ff8645f36bf747abe1f13da3ef)))))))
(br 94
(br 213
(br 156
(br 135
(pk 9 34 0x8263bf20bfb1ce70dc5827ed0531952edbcb775d4826ae739bcd252fc62a796fce56b7f292579bd14b19fde46e4b1e1b9497e57895f0ea5e4e92fce8baecfcc67df3f1312ce12777d74053f994481766738fbbd32eacbae0a9b3e5f98a3c3f755525d84ca83a53473780afdaecfd4eae7550d2951db337a3c5535c229452b75d51e896cf88bbcf86829bcaea3929b97e871faea892f63125412e4fb56b37a3c55acdfffc0de73fa1718a9ceb888f67dbc9d75203d4f57bdbaa6f8ffaf8a4444fa973cd0ddb4fe6fa9c7c37d30afce760fef5f7da6f6b8b55327f27cf6e30737c9f1f0aa50ae38e7aeb66f6949bfde635d9b8d9e35b2f4ef0c358fdb151def69afd861b2c9dea9ca4aee642068dbffce9f3795c1b76af6187ded1ec030a05cb39dfce7bd1d81b9a1ac85b4823fbd25ded136fdff3e6f9ce3eaf1bf878c2b9f9be42f687d3e99055f83fe476a392b55c444bf0f95def73db)
(br 145
(pk 7 35 0x1faefce7313aadd7adb15827f4dff8b329a8e5dd2962d357ded18a9e1f21c5303a771058db308eaddee7d964e6ba4de117b7de01f90a9b9fe037b8edcee26fa1f3cc66ac18f0ac2b414a0a81854cbf6841fbdffd05fb25c36f2d34d757dce9be03c854ef6a9ece6db3cf6a9ccefeafaeea782cf61faeeff75e7d8e4165a9)
(pk 9 30 0x375361afde4e6b70d92a1d04f29f038b3619875d0d2c56ebb8287def4d8757b47e2efc58b35dde4de26d55d8ed470df131a14ca989ed893ca15704cdb0e0d8e82b05cc58bf894079e56b37db36c9f825da0af54736afda7fe6ddb98b42f729d7ece530694edb2582a7a8e6744bdf0c05c736372dc07f6c7ebf7b8386e34db546e251d4c98c294fde27f1bdc84a61f055b0ce1b7e4ddb36fdd3ed3872dcec2ba553d7ec6cb3fe1c873c1a3f25d3e537bafc95fc1b10dfbfcc22bdd4dbae9ff593694d5ed357d96a706c357ac2564d5ecf4d2990dd97b867f37c43fb01d9d4f2b24a2a3e07ce15dee0b964d2eed333f3d3cfe7307c6adc5dc5ac59a1c072bed659025376c2b2bd1d7e1602a1fded53081db5a7cfb793fa646e73e2574977baec9b3f8e399b79ee2a70592e674fb1d8cf614f9c97b9f2c84e720d49ef8f)))
(br 146
(br 119
(pk 8 26 0x4b89e072c455ed638a33bff54df26a28f8b613f1898f6a9637bdc992e6f92c3f762dd783f0dcd15aed6e82d553ccf4e08bff116e9b4639168abb6e96f0c772c736f4338ac6645b557730eedba82c634b74f9b58dbad50561a9eb41f4f86eba08b675dd76f6af4b66d17d9627a9c955d4223e28aa9edd5dbdaa70db1c62c66d2b4696c3ebd5749307d4c53e6ab4dacf6cfb38350b5586151f27d2845e798d6c5b730a9f83e636783c130d1262a5b0a53db)
(pk 9 38 0x87f2ad06836b59b604dffb643951b69ffb12fee7f0d3dc93c653a6afcced31fbdd5e3a56b35c132cbf33adc35baa736ffc547e3182ad06c977f8be2afd8c46b4d926c5958ff1e4a2b4931af543df6c9e9ba33da1666b22c56c133097278532deeadf7986f78f82c35a980bc36f6cf917e25da7f1c5d9b7177b424d2a1daae24f097b63f9b3384fa321c45fbc22c2ca631dbf861275b9e3f69ac727ab43eff05a6e281d20bfbf6c59ad5a10fbe1dc5145de2788b2a209ad0f1e255b0ab6e7c417bcd68b99845858942b984790e099f279bf0ee9726a39bed5338eded25b0c9d08934d61d3dab773abd08bef92c623f748d5dda64583f9f02f75c36ee5476eb9308b4d8776613ef04fc37b5a6674d4b9878c5db1a8e4ac3713ee7ccf5e117fb027cd8f5bbefaee1169b754e677be9e0099ac64fa319c77297fe6c8b8eccc163747e2a73278ee0f0691f86c63315823ddef45d7ad313ffd763125d84abdbaa724c149a3f47b4c5ac970508b754e0b154fb1a17715dd6822eb5049753bdc623589e855d29a9))
(br 126
(br 106
(pk 5 18 0x45dd2075d94d3e548b97c14d58f638cc7d93c83c424cd6737282c6787)
(br 167
(pk 7 19 0x1ef955b2603dce9be0243e824abf6d955058410347812fbe36c6bf1be974f87cda7367f69ef7a0fb6ffb532ad63b8a7ca42224d64d775e37cce4abf29ab53e4bb627e395b7b5a9e677b8ab1c122b0fab20bc6d57174948d66fdd)
(pk 9 36 0x20fb4165892d5ebd7125d76278cb0ba1fdeaec448bb644ca7c3e35655b3e672501ee527d8fae45f1c965de7a8e15c6b410f9522c160315d0ebb411ad4845b7c9f45f8cd107da9b7113dcc22c03e687c1497175ca4b71426d008baebb2786d8e6753f1b3c87e2e94ca3e6a6c160321bf0cb0d93c9a1f565328fbf2539ab67cda032905d7453a605ee91493148dc5f0d9cdfb4f8cc6b5ba1d8ed35306b3f4163055784f3108b67369751f639be24c85ba0305fb80f85c5975032f68b8076edadb302547028c547ad1ac5301b49b6b1ad5a7ef75fb8a1d04da369ed5702c15fb0faee2ebed05a258b572b46c5dcfe7c03ed721701db93e1f3593e09132dd971718161f5e96ca6dacdae204928be6f6cdeebf1ad0fba3955cce498bf427d92e82d518c15c9dfaef3ee92bdfb1bb2e2e3121f74049265f97c751024498f95c949e0182c563f6791619d3e1f5ffb4164a22cde870eae20d95126e60fc1ca66d0f8ae068bb8b6b5f8d62fc3e3f6d606358af15baee4ddd224cb605e527c161c4f99db)))
(pk 9 42 0xe909e1892aee6f1afdc10f9b70e56bc685c4b588cc3f36c8be7107dc96be03f13fc287f5e57ef58e5b92a647b33b4d8e33208ddd3da063386649d683e677fb950e1a1266ba70e7bd31c1f0d5a0367a1eba0b16f3ecf6d972baba4fb1ecbb8690962c366ca9d5ed36f2e5ba6dbb7b9b7c40e6fb9c13c458d6eaf4df699b6dcff9b0d7fb25c27c74be6fab2fd9f69b1ac552a2f0422e1c17d150a21c5faeebde71ae7cb915748ec9e6f917ad63de3117db7b9bdcaaf5bbf64bb3c4a158da6bbaed4f53926416b38f2ec4f331cfb6cf4f8f88baee0d685473e3db38aee0abe8f5387c66061261f67ab50f5d01b5a1ae0f385af6ded478f69f67022edf9dacccfc6bab8a3d5d33e39363d85cd398ae1fa8d961f6ad1da98a3ee245c37fa1c6b14c115c75ef0d79e0fb99cadeb70fdfcc3fd84b2a584b75fb1592661e99efbf30f1ce70d819ca7bd4fb83707d5dc4e6f696e6b0daea15cb25d5ef7032d9ef05ef07f3ccf7f126e5db5321))))
(br 199
(br 156
(br 105
(pk 7 26 0x42ed55784535dc5773eff32a9c7b2161b3c6e0b0c5a91fed905ee9a3f4273df816c311962df209ec53a6af86935b88dc694c1abf1f4d8af6c6e6dd7536f27336d5cff82d3578e7bdf72f46c5fedbdf0c57531cfda5dd38659aa77f14ff67f9182c76c363f4dbf57da623539ac429b4f1fcdb358f818363c45e69fcad653fe1f3fd5c2637b99093c03c7)
(pk 9 28 0xbfef2eb0e611849e194b67f8fe0ed9fe4f731cc7d2f36fca3cb7573dea61ac7f93c85cd48baf395ebd3e738df3e6f997fe738d6dbd547b59bf8574285c364e95529a7db17f82d0e8f17d96d557aec7b4d7392f3c2bed8d6653b1ef65739b8d5574fbdc161f1ac35a97bdfe27d39f652031ac3e4b6da7c9d1fe680b9fc5532ec77af4852f41e2be7357884f6f1fe3c263707016af8e1b3fe3717f5f1ff6cdb872c5a657eb20f6a4455e4f67b1def0fd5c27bde576f8bf85d595eabc22cf2b99737c6c364361b5c323da17db716399717a4f5db599cea4deaf9b47e3d9cefec7679ceaf3ed327d0e3db3cae466fa9e683493c6fed1cf7bee53bdc2cd8a9d3ef7c31367d4e7f1f1766f9f67b090893f7a0333dfcdf098ffaad336246f763a9c166b1a5f5b34d37f6d0ed30d904a7dc2f8f9cf4ec72bbb5d08d))
(br 146
(pk 8 37 0x4d1dcfa1daa7da9e4f7b4967f4d9957a110f84deed32135989353d32390fed81c3a32e255feda68d7054ec309ef7c70aa0d741661fbdba5315adb63947845ee6fa6da65311bfc3f9e0b03bde3fa30e642cf6c6fc16c3155387d35bb5a13e28e63993fc87e00bc36b71268a366a8e439f9fee613df6ee67c77224c3634554d8fc5d1d92dfb41e0dd53fe64554f08bda7da1f6cff6525da64d09e3532c25aaa7253eda6ee4224b994d61fee9ee8f53abe09086bc35746fa7c842c3f05b4c22c36ea9c65aed6bde535226e2d365206c3f2b3e23411a4f8e92e29d9849b987e22d5ad99be230f86c788a568c2a720fb6d4c536d8880d29ff3292ea31c90edabb6e6de1bde0dc757)
(pk 9 41 0x9aff15f25ffbdc4e8e2fbfb6cf5dc7ffebb41e35827916e2fbebb956992e3791849fba9ea71224f3ec7e1a5f1ed6ef6bf683d4f1160d1160e3905f64454bd8377a3597650635ee1b57c95be08ed73de79cf0f3f34276f5ed258184f53ea876b8d27e3bf98e3f0d571545caa725dfa9e5ded3ad1c45f11995fd14af5d00d2e6693c066f88b7f8f27c7eb7373fdcc8413f6c45ab46e731f39f0def2906b0bf3efe37292ee4baec09732fd5aca038fa6cad17d0ef70f81855048d8e294f88c4f07d955c27ee81f35bdd0836db6388c06f7c309e4d826dbf8fd8e359490b0da61f22fc95a6501b66d373a646b4f8f6c70d7bd4eff7b93f5d0b14e35c16d94e3e3fd68f66dfb4228a416db995dcf22a1058d37fff3fc8b019cf8e39d7622d329b7ecdf32b4c7b1acde62d170d2551dba4b4dadd0e22c7bdb1ce4fcf575ca73d686b1f7f09e76031ff1c26428b346e577bdb41f0b60772a1c6e24ca4974b0a55fdac31288812a3a676c2bec5379c1faf857f62bd3d5e53c9774f7e99cbe9f83e03a711807aedf8f78fa9fee9f07e3c9fc73de6b39dfc57ad5301fff5db941658af55e429a3d89ef79fb3ce624db6f7a3)))
(br 206
(br 165
(br 146
(pk 8 29 0x3da10bc755d0b8af14e62909c16986b7f1502c93f3c1ae2cd20df8bf452bfed5e4ba44135784f672b875b4ff8c8ad8850dbf64f1cb2ca0afc9d4381213209ad5e67feb5455a69a57e351dd93577150d424d3295ca5774521a78bbaec975b8ec1a4f7969afd7a734aaf3fbf69a9921451cce409411522c01234265f95412ef8d0e9b3fb3b3c1b765db9984c2e33c520a1ad12e1a359fce69ae9a8a0d52132c546af5690af4fc0557075284fcf5681468ae4aca0535835fc572a3e32bf656a6c8b7f8fc4ba50b)
(br 156
(pk 8 24 0x1ef6a8aa44f7e2caeb1bc868fe784cbf278b77a213b038858b579da018515e728313d8c355c13d28d621f2df1ce0fd3b8c0e862405576c43673fbd5eb74d1d33dced50d795b8a9ed35b18596e5f9accac54365742e6153d8dc4a21791513dd751c7d6ea4426d7bc95aa3d9bcca1a73824139c0c149655e111f84fd5698f63725d9e530e1044ff6577bd770562c0605ebd12cf77873134a2536e123177761678064aeaad9dd887e72cc12ddf62327122536aed966f5dd7a0b42e36368a52b3c44cf01a8e3b098aa1c1d15299b55c57278af0437aa0a95d5de074a278dd04e609d1d7adfff)
(br 173
(pk 6 25 0x2be2ca86d774485628547c0922a92b56ec60497b5d51594437e44c395a459ccffe401856f07cd62b9294addca5ec090daeebf116870e8d6e70731b6bfd329b0d7bc1a7b)
(br 126
(pk 8 31 0x15b5a06ee56aadd6c5d7455d8acca556e42f44a8e6d5713407676c55e04a2a244ca5babbc6872f632df84eea97b0d972c65b43a6e798d2265358b55635701a2bf635812af43adc3684bf02b383e498e4de8757b74c685aa0faba6457b3b28ce95224f18d9ded699722fc9e6b04dbebb083dac139915d2948176eb3cdc43b3806ca32d6b9857151f0add50ec64b8d677793c0b9b49a09299f88ace9a4bab532dd153295ca452574a6edd9be4275cfdab04cb636ea09728babd7aad3dace0743bf95a24caefd96d15057a524b8fc8b)
(pk 8 36 0x1ca3749a6b5dc149efe11574b6524d13c6b18f64dcf5695a24c6c062a7329bf8d2112eeba53acd35c73cd85cff5dd7e7f13c1ce7369162bafe1a4d830e4d07d7e32689252d83898061a666288a574a873288b0d5689e29eedb8ae92add0ea74f15b3445e986d03c9d1b513bace4d2fc4d774600615cb36f48a1b81c4ce603a91261a0fe7b74cfed268abfc57678a8af14830e7f53728ae6e450751b757a676f01d8c6b39b3ca5ba67fbc4b04caad13c45a8c34dad35e99dbe0b13588b43c10f883c9e395d8d63de7ab514220333fde2a572951ea9b1397d537294b09455ea8cc7fe7e0ce95ca4eaf46ef795d0baec261137c7edaa3af21)))))
(br 163
(pk 7 27 0x395478f96c950e2b8d1ec3af79cd059e0db73282c32c5526d08a9a6f869161315a9e82737bc97670e8cf9ec685c646779bf20bf8191fbb14d38554e82d37bc7b678686c944594a11771f2943d74294551b1a0afcdacb3fb388cb928d8c4c73294511b9d8729e534e459a85d76338f96ceba172926039acd4befa24b68a8741250db4def53)
(br 190
(pk 4 9 0x128c85a0a9d7e7e63278455d79)
(br 126
(pk 5 14 0x3f4a9ccfec71ad7e2bfaaf3fb4d8e1b41118fc0c4f1166745)
(br 106
(pk 5 16 0x1761ac342327f39724b81c231acce46bb6586a4534fd7b048b20b982c22c7d8ffd5d)
(br 161
(pk 7 24 0x30929e032f619aea3dca3707d9ffa8205cb153c07a52080f9a7f88b1d5fce2effc764a1d72962bb9bec757845b5462b94fb49affdd355ef3f3994e0fe305098dce62a3f0fc97f6bf65de9ec76e9ac5b148f9266b30186b7ed6ea36eb555e4a3be71b8e75743ffe3af6a685fa788f1f2a24d8f7e0cb098a11e7e3e46d3)
(br 156
(pk 9 36 0x1fb0587e4d7ec2c9b4f02d9c27aba57339bd943a37ebc0b9933f556fef47816632bb9eb7f784f332ec6850cf4ca70388325017df9e259162da61133a3c6627868f8d98d05805ffd3434ce870d81f1a3d6ecf523d866c63fc70ae942786ab24a73dd9faf40c1f884e35e949be4f823de2be99ff78cc79ed307528ec660d8de74d75932ba1b1f962d313eeccfa78675e6daf7a1106e68f77e5d58d2c9942cbefa250b8ccdf41edad34166fff2244cff368553d7a3682e9d64c4382f9cdf4cb54a7bbc894b8ce3f05abe58994df53ca7f63b67b4c0b1f81d07a084ca4974cbf7ef3f78e0cfde94d53548332506ce1f09e14a79c53ef639be4a6f47a9ed31d359aa5729f68164a1f32abd4e7d8fdadc349f8cdc0a2d412bb9904672ef160b08bae0498b8273c3a3c1435b9f557a7e7fb9cafde82b54224a37678f69b7e6f8165d6be071bfd75fa6806228f1f01fda0fd3d5ec76995)
(pk 8 34 0x3ae13c0f4792e6d73abb42ebd72b9d5f2c41911008aba091685d15b59b46b5dc344daa0d15cbba98a5edef25c5745cd6a48f1648ae6299908f9d1586bfd81267a5c871d7bcfc22c7c3f13c097b57afd9cca822f56084595cdde97b2c0e1a897bc4c6aa951c0bd0435364e8ecd92efae4b835b5ef0f86c498884aa497368ad059f350bb18c81948b4a4ba6b3aeedc6a9163703515eb7422870e8d75f0cc22d9cbd89e8a39635df9ffc0fb3c6419112c50baedcf4f1fe13576f0220e82c77bc1f24dacd35c82e685c7ed567aeefc24daae7d300f00ffc2c118fdfb75dd549d0592ed308c74666d63378dd9ece33dfd7a9d5d))))))))
(br 156
(pk 8 29 0xf23e375dd0e04bf62b0db54ae6da91f9ee3f2530eed0e1b4237caeaa85762294b8c30fa3d5f298dca81efc4b7a2b9c76c273405cf298baf6abe57038dc42e687f783fdb3db1c5ba91b83f3414763309af4df712510b9a1d8ed5278afdb1cd09b66b7ed32d52bc10263b1756e6f0ca1d8e367de0f93cae3f0386d08dc0baf4dbf68d2b21f45e5555f6c4fb1b86c2a4f3996deea7a1d7a9a35918573620ba4f292be2f182a1c6ee2f77b58f35e4bbafb0c9a3e79292b59b9adaa6c73ce69af3e1192afcbfbb564cb1b2e613d863f51c6689329cd5c6de343a3bcad6a76227c4cae345715f1993363aa1484c9e5d2ec7c73e2cf055293a1b297bc661a873ed5f154de3b174e69a6ffe290d84dc4ca15eaabf5eb1d12f74d00cd687a7)
(br 146
(pk 9 29 0xaece5557ac34d3fe1719b74461f1754e36c695b34464bafdbabb53a8cb1426fa9e0d152c57ec3699fb88fff7b0fdcc31f9ad5d02bff460934a1bb61b6196d7a339ac671ef9f685dc4599bea3d5038baa727835e7f90b7424a07675ea9c22caa9e3306e19f66d9ad76dd093308ba97a3d6e673b9071dffa90d62be7bdea60d7b6ad2b70d463911a1c970d7ef7eca704127fef71489e143fad0f94d866c7de8f3fd5c2d3305dff29ab4de1b727accffae8a4a86ba736d08ec2b30cd6ce33b8c3b98071abb92ea7b4c3e24dc41a66ae8e64f5fbdcad5b1acffc317457a719e8d968902a3e1c35a99c45a2f8cc0e0a9bef36b0cc69d89854a78e27564d5d44824e250e15fdf017136ce88cb10faba85c98db0f9efc2ebd30c869c15c3577746dd6dd8134dfd88ffcbd36d9fda61b7c2bd689eff118cdef290a7f87cdbbb29532bc52d663581d7b86537f9be13c2fb97a0cbe49e6bc70933f64f2103826357a5894aecaf461ffb73436c3ffbbd57ab6ba62d9cc584cfb4d72b76b4dbde1a0e57a92258b299ac1f33fb4618d69aa3575e6c9bfca69ae520d85d7bee575ee1a2dbe5e867f26b29e3959295e8d616b5e3)
(br 126
(br 174
(pk 7 23 0xdf26733dc3bc9d12e943dfa381df0e452bb7a6b98f7e29af2fc8d35b6b85c9ef81e6d0f7c03d5f54ad631d0b7abeaf6dae4b25549d16e40f077a1c466d4dcf0f7cb7239b7cf813f1a14ff287bfed3ec31fb5f603c6dcd702e232a9a422aa03d933df3db5a8ae913)
(pk 9 43 0x268fc055de69ccb126c5d5f7265f8da6bcf9c9fbb0901a8e4f37f1ba49a976a9ed4a4d43a5e6fb54de4fe3cf0db92eeeee4ce73e9ae0351d8493dee6f82b689b9620da6a3b091c8a929cd0e0a49abcf6abcde732309a2a326d51c88cda4d3713749280f67abe6f37dca4f1f29e4aaeb280309d57ac9ab22d67cd7277e655ddfb1ed278f93493c6a79cc9427e1836576c2aa636f192eaf67a2b54964414cdd34acc9344d13c6bf8f0fe6c9a230fd6851f193d17741ac9b8b37a2535dee04f2c9309b7b8d84b498936c5c9a651f15c50f3e7b54c9f6191976f69580f5aaf36c9d1fa520fdd6ac1045dd4fe3250dbdda6af2795f34de0a53c72ee1f47b0d48f693dee395782a685fbda269aeafc657d737725372b930d704de13c6b24e7c4df6b4c975fa44ca2e9bc46af9bedd298fb1c4dd66e9cf08c0d5a6614fbb6ce90363abc8b36c41bd03a6d6e0a03c9ae5ec56120a2b5dfb4df2f70ccaacb955e03be6ed9491775c9e36a8ccde298b34d72fa03c9f4d27add5e1b1ed9f231867e66635c83e23032a36e7c8b06c07b943dfc327f62e4eb4d556bcf570544f36e0cd67b1d8622c0e3326c50ac173df9339a1))
(pk 8 31 0xdc306ff9fe6b53c151b3e11642142a3e152ba9eb41ff3b6b0f9289d4458d6f78a154fac4e5f78807a60a81b0cdc0a7b4d89b3ea715f0dca2e92e3dafda6421f27935478e7edcf5d3f657fb8ac158e9aa780c3f575695acebf27fda4dff3dccf462f79c2ba37d94f7f9ff7f5d19c7f19fe9f33a3cffc70e07d5c031f8cd04362ea8dee2624d0e7ed3ea787db1564df2db94fb4d7260e0f9faedfea34ff385729e742ebb5dc5ddb06db6037bdb92f36f9493c66b339c0f5431eda5f6eae8fcedc4739fb6e2946f7155d8e78af4fe3458f0ab180ca719adcfb826b00e3e726ff6ea6ed8bda9dcea31ad7e7e01fb9eeba973ef4fa3cdcaf8dc5d56abaa706d5dbd4c24c943edb73)))))))
(br 87
(br 199
(br 165
(br 172
(pk 8 25 0xfc6e78dee63b29126eb32a6a29224e07355a8036f294da39380c7ec245f0d574599cc3a89253dffa3915b9ca5b18237b3c16875dcbdb2dfc1a1d158aa2948e4d54b190680dfa9a39b3dd6131268a194cbf64b9940edef793c035e92dbaeb29a68d5b47e278da734a24def2e50e35525d1346894de324584e4cb79b5ef3ad4c0e279496c32ae5e83644036a488c84f7f1f)
(br 173
(pk 7 24 0x15a5f9ec06731501e5db4da9efbb9dae54b1a8d1bd5cfde18b16d34c84b932f5a01f132c85125dfef624e34d32523b3675baa42e26f5ef95d4f00f0c6b7bebd4706c6b5f461b5a8a874e642523f02f0fb0d473da065ca8c565d17ef787d7ac33fb8817b2fdbfa3dbef4a252b5a6c3271599737db11f87d46358c8948b)
(pk 9 31 0x1a8324c9837bf55bc0672cd37c846fbd0df83111d6de3693dfc03259084533dde01866b439f5fec4bdd064599d65335fa5d14865fb124c94f19a31f2093b09250dabc75100e5d2708aee355313c5d9a6d4c8d6eb928ab0c6aa622c4f7bc348d397623a4ba990714c93b73621b4badf4ea2d885db785ce689362377a0bb349bd6d989360d4f1ace6892931620b9721757a4a89365040e35a684993c3ad88c84e2a4b44935d12d41a7f5ddcff49a2ed2db3a3262d739baea7ab596625f3ad8832239e1b2c1ddbde24cbbeb3da4ee9726326e2e51d81cc1c2e1b5eb6211af05d6abba0aba27928add6e209eae8b316bcd25aee588c986dfdef1aa9abc0e3bdd0ff13ce0dbce342b6a6f7bc5d44bac0d199a1af3cbd8a154a378b5abaeb159fb179324e7edd4f6b68baad7309f949a4b1ac3ae7dd423090d2cc37b9ac4e542e72290ea8b1fd9ce964a2c40f66e41b29bf6d8ddc9d14c4f5e0d27d1df83b1a80ce6deac8dfca60f0c551ff3c94877e90ed4ff04651be084c55771592f5b9c4ebf5835675436b3d5a85376213ab43a4a13feb3e24fd01a2a25324f1ab9fde22b552d12366789d727bc0dfb40d4c13a1ddbfd1)))
(pk 9 33 0xabde650e3ef0d518f8e40679576c57a4a1b3c8581b7f0e56fec2bd691643c16384e7b02c8c3f9187d762a19292b9abde27ff14eba7e0ce181f5227255f83fef24c06d2893479362b3d05ce4baec5d0f9b422d5ff792169afd12527353d4e4f2fc55228f1ec068224c4f714d237bc954efd9a9bebb25d5d32b1c163f12e3e531286c0c27a90932e8467b39d04064e03ab8d452ae7612f9c49e78062795c4e57fc2b80d044f0d92b634f4f02fdaf24269949ce1b1aaeaeea794f0b10a5093bf2ed7e060d3d84e73b2c1c3fd037fa36d650ba1d760dbf7cf7efe3b15177d6de3fe78ff142fc783508230993dcc6fa7b1cbf3f2b948821b7e4e1095f2d306c1bce3fc16e88f0c0339d5c2c0adf81bfd763f2967a98d55ba1ced1ff947e05e794fee427c5baca5fe1557e7378f661c10afcb50da0dfd098b516fc0ed32979139a82c7e5361c5e13b3ccb6aae94ea613d3d179bfde5f8a9ab1c4ee77bd949a39f064e733f95545ef24bad1fc3b13a2298167e9a6b))
(br 192
(br 165
(br 146
(pk 8 25 0x1cc3f7e6f994ae524fc1b9abba50e5db8e7b9cdf6c4854605bf1ccba8900e4f5294bf175138c1f2252b4c6b5fa1e44671cc694d969a575792e1af1b9e09461f3f148ee9e2a09e24d7569ab2bb92e574a250a657481dd66d1fa08a916055f9486b5319ccb6e2bf758a8add23f33c6d68ad0d3b2db1baca596991fbfd05c4bf60dcc6b2baf49c175297e3e2709e6bc3)
(pk 9 33 0x1dfbc961b42e6f935f62bb2e4e75a57414c80dfb1f907fcb64e37ab57e6faec7eaecd1b4ff271f8d6e52975ba40e5d12d622b4978a06df99c9f741a09d9caab52c5345484f381b6fe251ca5a6656596e8cf04543406c6358fcb15fe18ce9a564d7fe78eb6d1f253de3decf4bff01d9e3e27634bccf2a80f8628ffe52d4037bd5512dbe3f3df342bb11bf748ae30403291aff91608a7de73252ea989d0b125d3c9714fbc7e27cd44b89471b61b19cd9e4a1f42069d9a65f8d34c1dba739162750b2d04b12919f0da8d65b251f877349bc413e6f2a177266f94ebc0de285d766f9496e1b42390189c5689632fc85fa2cdead625a9716189672a3a9f9e0195463cf15e9028d4540c36bd7f89e3f3b0ec963fd88e7049a3b1bfed7174addfe5dfd0e24e821a4af794c558d0b885cc077e712ff3f34580ecf5b09fa4bf9a0d6b7064bbf65b258a13ae41a27e709cd2019744f29a3))
(br 158
(pk 6 25 0x17e13f3dfb7481e08a9b49dee6f78286afcbd03b4d34976a278ff13193cc4826fb764ff5b738579e2e9167ff10fe1712dbe0c88eec4e4253)
(br 155
(pk 7 20 0xadf7a24b10ec0d96af96ca4d95657a4b9fe3ec32967820a5739b0eb496c719cd63ae7ebf7bd05d67bdccd7fc2a3e4b80e0a5b7b4543e8f5d8d6c725f4d5f190d4069a333795c971edc99db0ebc1a732e8dbac848b34d4dabd4384980cd6af4c96c728f63aec975ff900ffe4f15c7fb38fc64b1711bebec319da8ce9b9228fcb1a9320f82892153c3e33e986b03f923)
(pk 9 35 0x3de0acf6f6c4978d1540d6f826f80caec653fa299fb3f0da0baf5537fdd23b7b45fffd75147eff95139a838d7c97f46b575351477fe46dd5387b422ebca9e37806a63d9e66bacffae83dd76b4c7ca568c27c9fbf476a45693b5d2d72b58dc44635864063d8fdcff7c4af41acf3795ebe0836f278b266536afc498d7e43227bfc76afee95d2e9ef14f28f6650189e230d5e8d74e1fbc9b2eb25d7eaf94bfc7b5e995a976ae88d0976add31f1e549289c32ce02ae624d07ca295cb9672745d32b1c736d3ac9cb636afcaead217fb749d65a9d8f8caee9b89edbd3cf284f19c3fe4df710708ace5713c6d48684f3b0673c1b0cac4c7213f03f5d049d74cd5ad367b1c06a67903935c3613539be5463dd3f31c9e7eced0bb4ca75e31ab59c970fb5094abfc8c1d9a8f97e34721d8723495048d7aa78fc3b29a71aa9c841c24c5dfffdc3052894567728ce2b4525c35e836da30e9f4e24c4dad5e8cc97f6368f9d81f6736aed7a61539192d5f26ad9f65317e4e52827d9978889f7986d4a65b71cf13cc3ffe7))))
(br 165
(br 173
(pk 8 30 0x2ef5d68053b13283e70d80c7b03d8185b77f96fa22b7de390d92ee75bb68070e1cf5b51340f18a9cc5684d323f7bc06bb1c85d69c57f8cfced47ecfd81807eeab4cebbdf9ce34977fbf826156f5de5f8bb8cf7b9c6f69b2868178d3d6275fb57bfc7e35bbb4e8e7b514555a670980f1b74d46bbbfdcc6f3fd749c53c9c7eff050eb3def0d359ef5256f6abcce9abb1ef92c937625dedd1aed668e7885b2ff09cfc3faeb94a577631cfde5c84f960e83ab856857fbac9773a640ba8e2ad4a4ae035dc7c571b2cb2e5cecb2bd68fbcbb9754707ffc37fbc6817fe8d9777bf61b0d7f80ca4079161b7acae5debf739cd0e2a52b70d21455688b01a5228da5df4c95345d33c968c275abd12a103bbbb5bf1f87c6b19)
(br 172
(pk 8 26 0xc4dcc28a8df14df3f92f5dedb93de5d4a875e9943be949e25a389cc24fc7f1a1383825c0eeed4278a7a24a2cd5d2b94c1177126f7a5295e994344f351f09e1af787c9d6e92949be036707c67293649e22a9357ac727f1bfd93ac93098aee62aaba8294527e412d8d319b2b70d6a1f938c89473679fd0454644bba25071f9a9bc5ac06f7bf64581937851513b1874e665dd93579c1a761fb55e97a5d12cb7ff4506d5d6b267da5e2b15175158c65c4e6a2e8fc9d506fe1d2b30ef9c32cf045f3b1845fbc4e032bdb91548cbd747f6fcd)
(br 175
(pk 7 23 0xbab499ab186b95ba979a4dfc6ada2edfc29a5eb1d9acd495c27e78fe07cd177ef2b949b62472e792d186dd269afd5663af49838a628de9a2627564d9c27a8dfa2592dcde708ae79ab26d4a4e77a3551b75140e3534f966a5b5d2f71decf42212998bcf5c8fee762d9e2535975cb4512b9b18aed45457655f86d278d61d5b3151aa79aaa6ad1919d7714f7417)
(br 174
(pk 8 26 0x874d7758de616a57631a95e8ba66d4bdba3473b262b449aaa5ca04da8560bbad158d6e0e1d17ed512358a9495c4f6e88be7250d31a062aebb2d418d66d1775edce506d4349c87c62bdafa8b949442f7a8b56084ee50dd112e824f04faa6deb39bf9bcd66517dd624dca2b057bda232f5a22c4f39e695cad2a1d39929484df66a9a8949d1a5273cf2e6ea6d16b19d2bbaded212ec8a9cd32a7afc366a396334eb43b29270395a4afe3fc1197451b79c341b7e6b0ec1a946b131904e553695def00c8b689289e2cc5a1d2909e240b9144aacda6af4d76464b91ff947f76432d4e645a322b3c3bc26df)
(pk 8 26 0x12ac98da94556e277f06b99aad44a0ede139d89d13c45bde25358a4e244ab71581d34358cf693898b7364553aac8a4c6b636c61716c7f259a5d11458ddcd03644d3a2bed2714992d69fb09f0bde9357205ceb2280e5d3293a6928d624def06c1298d2aeee8d46b6a89c54942b3b39fe9763589e751934d5a21a2a736a8172e56e56644a5e85c499afeb1a8dcf9e05263f9af54267ea5f687ff6ab31933f74f3da3a071fb9d02ed8af50ba8cbbf3d789aebb92b59bf4269a73f68ba85d15965b175d7ae7518c9120c8e7122b0d6a358aa08758d15d61df3b75340e68a24aa039cc260e9ac139aeca2b786a2a7682eb6315875ce8a599368c569dbde2d15a2baf54bb16e6b575fbfd0ce796e190ae79b2949a272ea1)))))
(br 155
(pk 9 29 0x33b9ccdd99aeb351d703dedad2c46380dd55beffddcd92dcfa412eed774e70fdb4d6be56c48da3373a09cc6b4b9be8fe7e3e1ac7e2cd328f5f87ce6eb4a33adcb119b1c2caf81cff7f4102edd39a246903f7391de36737f1fda80f05b396246411ecba26b799d9e15f3a3e8c5bb525cb91acb65185d3c4a874787d9e1f82ded0f8189375b1cfe4b8d6af81d77e46739a95e9b14119fad9e4251e572e40ea7aec5d1d9cca49e565b12d8d64a5f966332901fcaf467dd19c2d5f42e27aedcf5e12a2b391624b61f42e5883582c95971546b144b1227a68ba7f417580edf67a17ff0fdaa7d17e7e6a970cee63b7bd9e6abf8942c970f8fb5a1ce8cd8bfadcdaf68ba6a6c92edd5fbcb9d5b7675ca4c74af69fd763e8d64bafe9e1dd7af4cfaf8c88aaa2e7512ceaf1151e0aaf274dece6f868a88d7e19da8180b677f6792e1f75bdf5a29e742ebb1be4f5ee98d41f1956a1)
(br 145
(pk 7 27 0x553cde1376485aa650df7847e7ffaea5894cfcff24c77fa1541c7ffe951ec65c6eb1bca70467fea90c2de4f19dcebd216ea696c76070d0fa3c7b1262a528227e99fa4e2e8a7e514fe23)
(br 175
(pk 8 25 0x6789d5db4dd642968c535215ad7f83fc60e293ac1dfe73ae9ce34e7bd0674fc54d925dd66d0b1b47e5fa5c53d6126f7afc72a67bd28174f1974ccdfe4bbf6c5a45e596bf1db181c49baca4a68fae8d5572a157933b6e4ca4e9a9cd8cea28f0321fd2699da4cbba314ffdce253b17628bb92e8f01e6c9b5fed4f60eb3d32036353da68f45399fa0e2e9159fe4542be5295747b1d88c9e396b407677f)
(pk 9 34 0xf7afc7613c06dbffde476cf574fdb51501df8fcff9a13c7eafaeeb261979378936702dbed306d4c3faf0ae16f796ce6034113e9e3aebbdf86d5d2c4acda6a78fd137bfa12a9fb5ba7f451190883da8689ce68f4bcc26f84cb732efc359e5f8397f772e4e75b02c7ea3d9f7e23139da1726393b5ca5739ffcfb7b46a07758758cfb177bf7f290d39d5cb96737c265526a2c5b50395cec6b96352f80e2697a3c72bb1686aaef7a5e2f95a286b7efe4552eb1fc460b2545158840c68ffd93ec7bd501c3a1abd72c104cf7b516a2b186a0aee2f0d6ffc801b55e99fe4fe273ec677e572997e4a1654f79a8d4ee24f78bd24efc94e7034bd040e7f6533dce4381c2fc1215e972731690be58e4ded1b17c0bc0bf91ff9cce56485c8c6867234d21126cf3b7befcb72fc34eff43fabfce1332e3fdd93a9aae94af4dfff08e3c9e7fa175da9d154f042fd6fe0a827309bc93c6501b521c9c4124c4f8a13ae49a0f7e11ab81a3a13138ed35ca0733b2dd9f79ca4aa65f858167edfa25f8167327ad094644624ce78a8f17423f237b981d0b823677ffec4ebb57af42a84a6ada3)))))))
(br 106
(pk 0 0 0x0)
(br 80
(br 192
(br 111
(br 152
(pk 7 36 0x3e6ddb02f53d051e037bc15123369afd8e13cc47e4e86c4e61a157c272a5b1f44267a357a9c46152ff6d34675a0fa8c5d5319c2b5a3390b4d5a5357ed8aa3951abe89e9096327ed53addeeafabcdb673728c60ccfb7779f1b676d9d5383bd5a53214ef57d2f5d8aa4b5196d379c4f93fee678a499dae6d9ba08ad8e4b6337f9)
(br 103
(pk 9 27 0x2dff94e3dcf93346b266f845a15699c28edb1da627c7b75bb9153b9395bab505bc072719f1db18a36cbd9f6ffd16d59865b582932b732e2f2b2f55997810667eef56bfc0bd830f8ba2d7bc4f28b6f5b9b2f70addaec313dfa1f1cad9dde4ebf67c2d0adadcc3e1d44e3dbdc463f9aea74fa17117c59a6db16f763a11bd3e23730ad8bb2622f42a74bff4331b2ced37eff8ad11717bfcce19c31bd4fef0ccde8bdfed35697b2b3019176708b274d558ef7839b6b60519a917550dbdc9eaf56445933fe5b21259742df6d9dfa3f11bdd4eff378ba1f13d3e2d0a762179f1779f6d8c31586ac80e4591509d93ffa7ed9319c645383cbc551c8856c2ed19475fe92286cdb13c84edee03d187b4fb0dfe076719db6f7168e6dc3f62e766fb62a70d35a2b06fb5cb682ff5da8c73a6af85980ec203b38ced9266be7e974722b5ba1dbf540cf160e0779a49633ff96d5f1552f5ea8c73ce42e3698331365848d676febf6cdb0a01d6ac99b6998a5fa69553803dbbb15aa3edb091f1195f8609e3ee728f62eaabd2f6ec362351d86af56cf8f6b9d36fcbf6761bfd4e232726abc06e3bd46ad56b6f9875f37)
(br 96
(pk 9 34 0x26ac99bdb3b3e6527abe2aff578aa893388b5689cdf211be916426d4b2987ead05116f74ff382937fa59ed3bdb09e1bcd33a9e8cf68ed46c329ad84f51b1d5a8729a0bde323f69f41138669c8436edd194da64b2e9fe26ff87c63b26db1be179f144b6f7937dc6f22c2e918379f3b27a09efaf946fd84f1f7bdb628a0ddcdbd336d8c644fb6e18ff6fc72ee4f7a1bc9dce3dbb777451512cdd7a85c63db01a7c7b7723b47b1c4588daa6db793c338922bfc6e191189ec7d319e9c67426db1b1c846193e17f714e4fa7843d2826dc2e5d09e435f1b085dbdb77a4b538aa895d169ae6f90fe823c34ca58b30f9552125b02f5e9be82afa3db169bdd834bc06e77bd8c763719f0ffd5e0ffe8afc3423387d4f57afdeec1908ddfb345d01751a995e13db427df87ca6fd362a39af702b54f69bc484e0ab6631907cbbb661bf4068a6fa254f29bda438f59)
(pk 8 30 0x6d9c9b3149bb157b4c9683d1eaf9e56e6aee2ea25a6b70dbdd46f7b1d64c7d1388c6dc513c3e159ee379b3352f1fc50fbdaafad9478e5d9b827db2b9349e24dd38e7c22c62f792c061f12db45624d7e5935b69abea3ff36c7f877a5e87c69193184f3f0f8dfeee603e9f5b1bf95792c657329ab586ff37a74f74205d27c5a77e99cd56327a3ccabb7edd631139b6066e2b2d8f206e6748d8e6af0c9bca9774e39fe88c27ff9a6a663823356bde09fc994145697bde9a458ce3f1752f4d5654ef7422758c938706f7a9a4eb5455fe33e704f8bc27b6f2c45bdee701a0f53c67467340fdb79661168ce8ce69937fbdca7fd1388cdb4b32ca25662ef4edbdac2179b17bd44c25dbd69b544be3bc8512673b))))
(br 113
(br 126
(pk 8 33 0x4d728c67d5f0bb55a69936d9c732f9284fb266f8ad764224c544d9f2122a6b09c27cfd7439d191867c49f5dc7934458f822c1cce9925714f88c362b4787c662a24eb422fa48236eda98e635abc73039be4e4a13d9301dbc5435ac995b888c3df43861347d7eb26e203cf8a88cce6de193d76244d6e6aea3c4e6e1083e38f71cbf6d260fb7efdbde7c9aece1c8f9bdf77a444a0bc2a3472793e6633b986b23213a55a9abaa8c9313a3d8e530a19f6d353ed8a645f5d94d86339390a3c468222c662b15573da27af4aec3fd)
(pk 8 32 0x9db15adce28b7ed8abea73dfee24dce2a3363b19951e03818689e1ef837f4a683d76359be372aa37edb638622c4f077ec97638e495ee24d1e1f6daec45b5505cec62b748dca73e7ea11860ddbfd6d67eb6e7cb9730a6f6d76b437d7c598fa6f8931ac0b95f13c466fabaf6b98dc459fbb637aaa306df34327aa017c1edae7e9ef9fa333688cdf6a81db622d2c53d88df7671e7ff0ddf609e22d1aa94c1cc2af4d25ab5b62b6aba52f4573b62b634c8b6714e8c20c5215d80c6734fb53b54565b7101cdce636d4e8cfdff2e84587bc1d0e99370355ece5a9aff3fd5fc43733cf86efb19d5c9f83b61175f1193e99333556d4e61afd5eaf9088d4e71e7ae93ea37f974dbfd27))
(br 112
(pk 9 40 0xb532afb0e69575fe37fea447228bb25ed6edad5ac553ecc22e8dd1215e24399866872f8962f1e61cce06126a6c3208be335b0afb7a1b577ca2f15218a251f29c5bfd1161b29fbc76438536c4982aeec30fadd5a337bf18f60beb6675719c1b5b279b63de7fc161b78cb623881e1b365b11f828aa1105fffaafa5905b74625d69fb4e6dcf9faff27865392be499b64f4151b38a3051912b7984afb3a7c97acc24cba371a2751e452d1982985faae8931d8a938de13e7d158c6613d8c27a2b1df92d22651980fc8df860cd383f777ecdb0ad317ad2fbe54e3eabed892cfcf72307ee2315dc1467ed3c8f89361bded3530347e27b78c232f7a2f19a24067d96db111b1ff8fff729974c37f938bd27bdeee5141434dcc303f8612c7bf35c0ba779bca9b4144a8314f681e25c64dac9c49f90d09ffc4689673c92c5b19426b)
(br 109
(br 120
(pk 5 13 0x17a46a7073dcacb66da12de2f19ebe9f51bfc37279f633)
(br 118
(pk 7 18 0x7b89ebd4f95d764f8fabaff1fe180ecef70fa7c570a28b913db7ebbdb74803518391836aed68bb9f01f0dfee927c8d5b1e7919c9f94151f5310fb634674d5934fbdc5f4787be4f36d4c271acb3b)
(br 98
(pk 6 15 0x138ddb198ba6d9262fbdd5d13c24ef44364c13bfd7a91658676c49c484e9bef4501dfea6215b)
(br 88
(pk 6 31 0x32e8d85b594f8bd5d448ccb641f732a44f6e1afc0630a24faac94c8b8d69726baec7fcab629f69783e4642e55786a3dfa19)
(pk 9 44 0x1c1f8a570517c4e6d51d1ef79f146f49b96530d16ad394f7c64c7d0778bbe55e22f9478cc4eae89eaf1f435d91452d6e25e0cf6a5ec1a2f196193e22cf93ae59a0fa5bdd228f63abc6d53137da27d771766b94978a6fabc9704f7191b60e8bd681b07572b3861a5522e799ae6f94c0d807cb45d5ad224b82edf972adc66f71ed8f151e030d0cd185513fed27d7c9f01f6d1ebb5e8d9df68647beaf455daf5179ac14ca1f2d2287ead3da06bbed80f5d309574793e3e1ae288662427a728ffc8728c32990d73289c1c0abe5179ad84330ef2e5b128d3a63f286b383e799f2a057bd1f67db157ded2587c349ea74494ccead5189c8c4f80fdaa3118df536c57aff5399c3db3fe4ced896d467b4cea319b686b1f72af54e6d9388dff14a38f00e1bf6e186fa8c7b4780c1eb403832d9df6f945e3260aad6d899dfe8f5d83bd7aa75730cef08345e6d977f49de30f0632a77e8baa3422f451135e7c2d9078660d7bb64c87eb24f8501fb4c33dbb6df1b6ae19d3a904ca9fadf237e5e6da5935c46cefd7f9e68c35c5d457d86be9067de26bbaaf91693a2a655e82abdca272bbdead6586a3dfa193ec93)))))
(br 123
(pk 7 31 0x3251b0cbd8d21173f5b94c62ad1092d456f62d2f574d30ddb9962d1719a29473bd86b75d4caae9bebd30a47c864dbe2e72a872710c7822c6af9db5e9e4d673d1a3c9d962d4ef45439286507bec03974bd8d60330a1c94848be65478cc32ad62a9f672fd06f0d072afd0c80dcab73ed1ee729ab9b7ef7b9c56c9af25689)
(br 135
(pk 6 30 0x375732a8cce2130e51683c570a1f74f915b9434a93f4e2e88b1d8cc4992cdadb0c82ba311f3bf58e5b01ffdef)
(br 139
(pk 8 26 0x3ede47b4d25a1c34943ebd1583bad159180eae13ffb88ba54571186d769b4f1e70cbe03d754e15fd0af5d5314de445bf7dc03916655b9befdaeca6a7d186fe4df210df899715d21a55122e8be1ba984ffe791f14f9c27211740b92aea03d7a2fb6b45d15967679fd1c49c07f235b6b5d4a61f0a2b14cce272e55e9a42bb17c2bd2fd15b9c275d62a255cf30e7b4cfee3d96f6def)
(pk 9 35 0x1ed2b59cebcf945eda2e0a995388d5f37dfe116619ad463129a7db6ad1b9771998be20ae930cba6c8bbcdc683f32abdd219c33ec5d71af95a568d1ac6fa606a2a7c5d1ac1bb6458de685d1ba2c786197f5a45b1cdf0719f6c14a69f2e46fe422c358dbd06d3794a887f4adae938be1f17a7dbfd356e5c8adca08c360eb753aed966e1a3b2ac73686606c4645bca69bee919d097255761bc6c50ae597a4b1661ad265cb2cbfd473719f954e1d9265ed749c338f03f344986d4c33f95b853bbaf5b12e5b5abd6e9f3390edbfc766d01c8d8e8f4a264665b838d3ede4640706a7d1e2f9d8cd8ffa890cd6d5c5dc623f57b0c6965ed95c67ef0bd3b63b292a1c6b6a9b626ed86586d5ad53b4d5f19a583bd5ea30ca1d963372ac9ab2a76990a6a5e2ab39286e6b1a0ec6a5e4987c43dfabecb63abc9586a70fb4fde5717c4fb3a8dfe376191832fb2beb60d2b0eeba5344f38db19f716e4e9a2b451192bf6c747a9e4222c3e7b))))))))
(br 103
(br 156
(pk 8 26 0x3ddce24da63f4d71ad08871cd14a69d789cf692fdc93bf0ff9c321b3542e96c4c2d53625fe1bb24af692ceda7b66f8bfe376154df34d1af81bd10932a2182271ec323f4d5dd38dea737d765b6993cbb2336d5c73351d8d6e71f0ecde3587c2c9a4e9971ac3e5ffb4b6e7749346535c4ebb6c4773e217165f7062b439b6bf1126afb1dbc764fab8e735c3be76c44ea722fbb0a8fff8761f0ec9e5d)
(br 146
(pk 7 22 0x39d4e456f2bfdf621b2553a138d7c4bb712cfc7222c167ed1fb98f7db82710705b0def06fe297bbe16715b14d1d96c9635a337ffc53f3bda3f0392c166b10bfc7e826fea8348939f6182d047257fbab4ba61e389bb6ff174df166cb7bcde6dc561abe824e5d9cdb173a9d04b66da5b0d5f57)
(pk 9 30 0x132f6a0ffb576c16c2483468f02e9c3635ae55e8ff6cae8ae71be081b9ee6d786d775389345c173e7fd7cc1e99edc36385fa8e2d278baa717c7eaf89c1cc74fbdd84abe1741479bed327ce73f22c16a36195d7624c3e2b23398d8b4ddf166bb9be1b5680cdb018ec569f56a0aef355f01fdb773ef721733a733751c8a564d4b1bf54dbc25324f9d86f9f1bd79bed6b8d5db1f6993cdb1376d1747b2d8b7bcdc96d357c36ff0ce8f82d5a6fb54fc4cb79346e1f05dd9359726ec465c1cdf57ce6d5a30379f9abf7bce6034115bddaa0b25ab586d30dabe9c371ed6eeb37d76a34382c72034161abc8c3b618dfb61dcd24cdb30cbbed9d9cc0dedbdc7e8f53e8a13453e031dabd5ac321eed046ddb127ce4fa1c3e0197c49b2ced1b2bd8e5d6e757ad9ef0cb9a57dfa3c7237b6cf92c85c6d35c37af96daa5dc8cefb4c9e6f82c8586ad2e932d361b471c3f30ffdcebf37c46a71376d08baaf93b5)))
(br 105
(pk 8 33 0xae27655b86d3e8bbdc84fb75b169156928b72c498e7046a4f17c1170f1e1ac3b663953a3d5a1f61bfc5a73138189f45f20b579584991868b9f902446614d1bffd3e2f8ba2b6aa9d7201a6789053e9ac30f89e5713b2c64cb05e3843b5d14d57abe1913a8d4e352ef485160605e389cec5fc3a9837a3dcc0d5e1b6ccfb4ca7d763d89311b0c4f2bb1c161f1744e3b2e7f42f86e273be728d6e3d822ffd7ecb5babc16c31aa07b67ec7c99a309e65e7c0337d69b62788bd994615c7ce54cdc0341e22db63d8a75e6cdbcfb175c55f5ad74ff59e5086a4f20f0365c7b1caf35e722c131c65fa4cbf57e9aa3564ff7e85aba4dad299cf3e699e7da62e690a8dad710eaed93838a613e9d05a642651fb7e1b0f83ea6bbb4c32994fed8bbc9c7b75b0d8e0b1166b)
(br 120
(pk 7 28 0x2ea27cddb65a83729bb1dd915936dcc5b7d5f27dd603d764b5b8af44037bcbe8709f46d43ac1d078ecdca2d5f5192b669963bde2b651fe6ecb56b1d86bb3b45aecabd6ea31599624cbfd1349d098eb66a92622d04035719464fb71)
(br 145
(pk 5 20 0xb82c4edef23488d86ca27bad055f4fb9a9dd26dcd3cc52988b)
(br 98
(pk 7 27 0x352fb94e58aac994031f62c161ee7c5fb59913eafdb13d169e68a1252de3c459f2314dfeae80c4786ad6cc29bdda926398c8b624f1c0b11a3c32ae8fc3e8a2781c5f63b66ae13db69f6a8ba894d70d8b43e4a07fd01fed6ff2fc2d6fb6aca2ed51e03d3c01ed8ff4c0b8ae5574bd9384fc4b73902c8b)
(br 92
(pk 7 27 0x4d228e745344ed36ce8122f94cfb439b84e7b3440c8a57b635f787b2dd1abe4d5ba3d5d7ba17e9b637019748a3201f15383ac0c1d768f27d288cdd0e7d8acb6794fc527daa232d975c5ef0cbf49e1d7e5ae38f3149336c8b)
(br 155
(pk 6 19 0xdb0b341effdb650db064e9f7322abb2c27074bc4627abe1ed5f69ab4062fbcaeed6bbdf343e8f)
(pk 9 32 0x7b1f5f86dee1f7fb44ca6ebb1596c0c9ff257858f2076e32e5817d038fcb6070e0f9140dcc6f6da16a299187232d9b1c4f97ea7cc80f8e1758eb61cb9995a87b2d2f4ad6ed993ec72f98e065c9b6c7e50bbd1bd57ded1b80c372aeb66aff22fc1e1c9e4a6882d27fbabc7e534f90b1d5d255fc78af8615f6cdb8ad9a9d5d478f75a0279ca9d86a3aa4c5f4c8b7daf3e655ba3daab55d63b2c930032795c5f612af61a7c8db6cb48ab576991580fb7cd05b0deed36883e6eaf1efa20668d69a20351b0d7646f2d40701a989f278d1439bb53eca6992d8e60f00d0865fb83e387b5763c13dbd5a6524c27b9f58ca27f12b4063f1588c4f17caeeb57a6bfd4e2a8ad1cc0d96ca8f1fabee50d9aa6abd32de9f00e4f15acb03b57f80c950fb6e58a6dea9f639c48daf2af0c97424db62fb9436af4d68a7f8c11cc85b64ad53ec4be4361f0595d96af4f8bae2c7fd3ac6efd92e4aaeb66b73ac9aff57cddb58fd4ea67d99483e9e5745c327eb9a651e2b63aed0e68bac5f47a1dfabb2551a08adc4e64f127ef1cc3f1bcf7cd1fffabc7f83f59edbf3dbe49bca0feba167b4e6846bfa75ea97e0ba302f8ed88d4e8f27)))))))))
(br 156
(pk 9 34 0x17e0b6f9ee9db0689fd62fa6a9e3db1c1a49aba619547a1cbb52759b77e0e1b3064e02df80f878c2aee4cd0abe29f29f09f1a52271ac55198f7dfb2587eec06071d80f51cdf370078d66c8cd0bc8bac7039485d2a191b81751fdc9fbd3dec6cf02b7a984f0189329b19879e270fbc9cc8c9f0d5713e25db478f60aa78d62bbf2d8aa838ec961b81bc9cd35c73f786b24d7a4e8fafd9499e19529ef1a6e3b3986e0e5b2b3347beecd64b33e6b9d607032747c0ff14ffb912377905d1f0941d6edacdc4e1af2bd53f0c49a6b1dbe5dd8d7eae89d9ef70d776f21f230dc35355c3598def75eda9ec7139cd1e24caea7ed0d54297bb289127862b4d1498c9e58bceda7d770413dbc4b1bd34df7bbae2f92c3e35867d9c4ee41caab58df9e3ed49b976cf3338974b6177b201958061f3b448067b1bf1c37c6259bc553ecb627abe2aeb359b64e57410ba6f24c4482e6f1586496e7fe0a838dc651abb0fa1c6ba7)
(br 169
(pk 7 24 0x10b93c22f3c146e2ecd01f6daa8aae914478dd751cf6b99498d155d860ad46c313db607638acfe422f9c1746e4f15bf15c74b0d7739b9d9c8bad4882791b6cce5de328dcc9b7708f0d225d445abb9d5f045f88b85dce671a53)
(br 161
(pk 7 28 0x28c0dcaa3a9e1586c6f3b79e7bdccc714f7d741afdeb6072ef04cf8720cc8e6e74397c79f73301d17679cdb59c4d62fba5754387285cff79b81f07f957e3172fa875786d59f705fedf1166d30716a0abea353a1d76cf39b1fbd33d6c700ec3bf65bfd8efdaece63c9535a1d4e231993ab40a824991424ebb1e6357)
(br 181
(pk 6 24 0x5fe9a8d12032babecf13c6ece1165f28e9c4a87f21f5dbdabd09ffe5b72b0c06d2cabd9e85cdfc3052519d47fec753fdc4a1bae9866b)
(br 146
(pk 8 29 0x1489e151bcf7325d8e5713b1949b5929dba5aa071cd8e4be512ce39d3a114d74071ae171831a2d2597ed327d92bfde59e2b13b1f89badfc37b5ce3de6769ff89e97b193a12e7f38fa85d5e73d3dfb538c5d24346bb08b9a3de4ca93dffb328a55c4b5ac27eca0a9ec673677b443ba33a9eebb0d05e4e6a37b6b285dc4df5d87eb4bf1cc934bdb592e311cffd6e7f93a68671a7d8e57a5b51f3b2dd2f2077b8458c5fb25d7753d5aa41b8c0d4ac786151f2ff3c8273358e719dcc0b9e0deb4acb291698c5860d7bdf8ea3fb36b1f015cfb5cb739dd4cf2ebd66b33c0e360f8d2c5aa4c0eec9f6657ec6b25c127b81dce720d298232cca940e5602a5c3e21bfc64fdb)
(pk 9 38 0x2b484972d8ce498ba37711acaaa6b9c5fb3ffb75a64c845f1295dd9654719e9e7182ae9ffa62666937da67bf2fc3b4b214d41f5a0acc8ed15aac3634381ed831cd6edfb9c6e735692fb6fdac4e7259b685122ebf6afa6bb4c650d2bb6b7550da1c9aedeaf8cc6ec6896742e6fd78cf8e0240beeb55ed5bb7d1cedab5828c5a64a358ab1c4987cdee92093849ab83fd62293cdd5e31af4037d8f7f6caf27291995d5ac1b7c15eae78270fed82ab7884f85c035689e572551d8e0ac658abd9e1f25a13ac82a58e4b916bb0dcaebd0db6eba13dd6e91509365569ee65712582c713948955c66297175b1dee27917341ac4b1414fb0296b396c22e1dc4b15dabae7e4f256afc565fd7ed92ec70517c664ac64552713742e3136fde01ab8ca22e9e0d116499c79cdf5d95e85ee31fdc9ecf7fd18116ce877b49415c4971895c571162aa4e7e534c3f713c6e56e789aa47d7639df87634735dafcd6ff8f1fbc3a7))))))))))))))),
(br 134
(br 135
(br 105
(pk 3 3 0x72ab5c549)
(br 114
(pk 9 31 0x952f6f68fa9316b3790928b1bf6a2379510b5c8b4c7a891be5ef9f9552752385e71523e870df52812911ff730bffcf721df844c2fdb077672f62e0b72d5e97b4d1725da85a2d985ed36f07fc25a69c79ea85e3e7646c2d0f8ee16b0bc2c0f9fb0bc6287e21688869ff2fc221b65a8e31f707721bdc171702c427b9fb786c22ab9a2aace65a2e7b9682d7e670d3fed468cc07e84f08892def64b226bc28970bdd23ebf4bcd45a1123d9c36338d0b42c16b1f253923ffc6bb606096add21133a681f76b7b6d68601b64658f2aa71870a3107fb22880417e429257b9d93b31fa68bbf67ad784a3e1d55fd62511dfb217abc3a90e1c8f7b8b5c23a9b12fa93438c4d96995eb7c48bdb85aca07d5456e4c77b59a2e2aab69a16b2e4de52b31bd0c6f1d3dd94a235e7cc21c5c1dcc2f435f9beb732fcba463be8325866165b9cbfcf3ee113c9b5ea049953611617edad8ddef376794792db5a1d0791f41ab311e617492e1b97f995b30dafdb6f75b45de41639893a4f4a0d7e890d617a0f6f6f2690a3acccb0fbdc6969397ab5e3)
(br 94
(pk 6 18 0xf3294d30c105255f9bef73ef9be891f00b6cf32d3cf885171009b56e82ff47fbcf3658587745)
(br 91
(pk 5 14 0x1d5b4d057bc35d94bc262d3787a56bd7145)
(br 90
(pk 6 27 0x185fd67abadeef31d158d7bdb34bc06e930bcb42b8a1ddc2ec8f8693d60c1a7d117cf93088d9f275debfd1722c1)
(br 117
(pk 5 12 0x2dbf4072d5ea779abcdc98add23e83668748fadbdf17)
(br 123
(pk 6 28 0x32f2d6d363e88ed8b95835787a6927466b750697a257a368ee1eb09159f192bde6f318eba435fed3)
(br 104
(pk 6 18 0x1473cf2c72269ed56424720b1f25c66bf3df1e5a44a2c72bb37a28cc7bd645c0c56250a07ebd8dea1b00a1fde4efd665b9f442ab2d)
(pk 9 33 0x16c0a3911c3ba64df488f417a1e317c7a9b7e875274ed3d60f03e8768b5b0f4ac13afa63e5767ca834bc10d6c28971541b2107d56860b2b36ef144f26922cd506979c9958b61df8c1c02fcc52d0093415bc3f60a1f559bd6cdb83c1feca83f22df09da349565a1dc56014d338df3bdfefdbd03ef70ee45bd0256dc2fd1a4aa8b4f233c2f22945e645cf4ceff3784c59b062b8920fc6390ee5555f217fbf585eb69aa0d2f0f4ad126f2755f5c20a79bd56b72804fa0a88528b45c2c8f60b7b88348bcc661b43914e74c94c616c330271f91682c957e6be90bb27a69d45bbd8cb1062f8e522f32f6b6acc0748e9814fa05168181664c61f2b3c95f6ad4192b4c5a552add9018d71452f07e28b61f6f18fc8ccb10d8e40699251a456fd4dbd394565b57d0dcb7b5e8ccab039dfd601da8ad85efd4d04d568baeef711c35d3bcce555c99ab0bdd925f26f698b5840f8c4afadb572645eac4cb49b0b7c614a2296819e78c7b83956c18776a0a1aef50de598e6c5f5b8c2563e8d02c9a4a2b45cdefd1ff78bd16adbca690f3bfa42d8d911c7e3d9c9f9afd378c35c6890a79144b697bf5e7d6052d0335b6fe178385a56010ee3e99d3bdefaf)))))))))
(br 160
(pk 8 43 0x2d5b0ebc778199495228f5f87c6f9ec43c62a8cc35cbd9de2b74a0a1d96271930d56d07a089c731357b1c48b3208f7246f8f68227631587dd29234455beb156b310cf46ac6c2495204bc2f6f8189d7e21d594abfc8a507932094f1177bd250db2de4aab4dea534115ba525c45990b931f6be9f12f5b16fc9ef6f1574949e5848243927bf8fb8d4f70ffbc55a665c9d7262ccdcf20b78c9d75a6417ca8316658a1b0bd2f7266f637d8fc87f5628a7792baced4bdacd1314f24e21b08ca561ea115293787bd2617c91b806c2fe27a8a92d8c3eabbddb1aa2ba47a6f8ef80f749cd16aca434f79bb0bd9c736d86ce10b02ce4690e6445f57cc6979ccfc03e8e048cc6ace338d00e3c941feb0e4ab888c6ef7cf)
(br 165
(pk 9 34 0x364b040126d0d28be2d5b62c092aabd2c56ec66a0b2f6fc6bc9a6985e4d53e209869e3048a1f07da99d5f4c3cbef09d9483170024e6d1fa492e730f9ae988a7e6527db402d9aee32a531b516b892ee915a643e0a73f227d56bd45c6921490ec169828045a4a1f39b8d1c6a1fa128baeee97100928954cca429949050f8b72cd262720a987c5acb15a6524e6e272cff984bc57e9a87038026945d96a3b4de62f9b8218fc515a48ddfb69b66e2391392994f60e49d0ebb8f692651b9cd362b4c87ca81d9de8a8957d22f937c3d01d7aaa9be4a89308aeb583a9a8fd7a1f749da42f78f6d32501ca876ad246581e690a2a77bcca6e93703e57884a0a03cd91ec4d751a9ca2b8c390e5a0fe1c539dee613bc94c722b06e7c1cfc88d59563e4a558e955213cfe8df13836d901ed8e178ca6ee2b6060738c22735dd47035f8a8d67c65371f9b4024ae2f375b950f9e14d56c2f28b45e4536e2736cc399964405ea20c29bf7de20c0ec599dea95a6f23de6e41f24e71328516fcc13a39ef6a49cb1acf8aa9)
(br 175
(pk 8 39 0x2b3d4ddbebdd95bebddea2b4a83c5a67194746ced63486e03ef4fa6400a6a91a197dfd6892f41c7a24447748cd32134794d48f66c1fbdd4a4428cb9e75c511b4de4e66ae113629ed7e3529cb1d69f06abc0e555d28bbef9b9364b669b44a6549cc668a6ae1f31e604b94359484a8edf57e8f75bc8cf19fb7080b9ed40224b29afbc660b038f5e6ac6a00f167b8596d339394a8a0cddd613bd0d84b06eb7a8a7e282a837e99c55a8cce549f307f7ae6153cd6c964078553795fa3fcf00e54d5ea3f795ea4d580a87fe057cf2dd21b916abe431e875126f8fdb596d36f2ab679cd287e167590c7a0af29b728ff887fef03)
(pk 9 29 0x3704f34ce07714f8adca5416478d2dbddc220f9c60a96e0d59363f6120f5891712711a6c9717d047e1d75bfdb5bddc21a5b636522b8435d6397327f3c036a25150ab28fd35d629ed714eb8f69abc7a8b80e56080707a4956e60a6316c162b508cc6c2ce15339c9569df7a00eaccc82195cd47448f505c459f9af7842369a8e4b8c4946665399857abf71791cfb95e342a151d1bdcd8cd44b5ea2ad94ffce12bf1a1c35c4147253cf1c2cb27637930b8bad777ba4b3d5e330d0b431c40ee178a2ad6bf4305bfcce75de88b361dab388d2726d84bdb51494bc6e456acf01016869a4df71eb885b718a37365171e8682d5785e10c063c014119abe2f8f4d47d1fffbf4736757d16909855fef1fe02f711def0505a7c7bb28047d6cd96048dc474ff99aa9)))))
(br 152
(br 114
(br 139
(pk 8 21 0x3d99a3c85f0f68aee6fb4c050df3eb2f6395b8be37cc75e53b486c2831f0ad4ebe2491c87e9bab68951e62a676894c1657ab36b34316bb21a9f1fab8b485afcd43e0fe30fe3cb4c3dc43f2a1ffa86d0fa1a989d9f1dcfd9e75611324d50c72ae57956162e57fa8ab2de125d7a3d74d9c87df8ce3b8af1a9b748290d1e8ba6b7c55c7bcdea83dce82c728b8b65734cbdc7b3459c64cd3cd9cf3173351e961becd164971fbd6bcdede65a69f59d6d47c3fd11458fca93c1f37)
(br 105
(pk 1 0 0x57)
(br 118
(pk 4 9 0x1a220133a3d5e1e8aed4777083fcebf)
(br 179
(pk 6 22 0xf23f634d7a99dc2d30d4957c5a1126d585bb37993c5b9b24a92f727988c64f3cef7d0b8c53633350b5949d0c4774fd79c31e07cb79c4653)
(br 109
(pk 8 28 0x1171ec967cc1689758e53e21f968ba264b7b6d93dd63d09e5a47f48868792e8975828f4830f73679b38e4f3651f02a3ed2c58e71f9105bee3d7aa7cce1b1dc26b9c3b8f485e394d90f847c5062d1c8f8f5d71e0b74a2edf07c93eeeb798f6662304fcb3a6bc911682db6cab48f4721dc66d470824aff325c466ac5a440487fa8833050ee6ef25adaf534ced98d23f6096b32d0b66c2193c3b84447d6c1976d41de832e53e91f253)
(br 99
(pk 0 0 0x0)
(br 103
(pk 8 24 0xdbee30833a555105163564f0ee9b2dd37a895511e4e93c3b90ebc771f95516b579b2435b82bd5c2e77eda20b6d9c2a66976f53ce3db6010eab74dabd3ede34431f313a95e4727c5c9108fe69f21b534db67b0658f79fb877275b6559c766478dcb6d174d9c324d9a19e65a4f11fc51722eb6651d4925b0a3667c43197c5179a7b10de63117db64b0f1b63b8db27a184f1a4ca9f4782f196696cc72b90f7362d17dbc13dc4bdabc16395d87773a34b9e6a3c2d13d4f593616f98093486eb37d7a879947201670f35b1a5a4c9e6f2e5ce5ed75488be9b62c72d47c4632cc53e5ec7e1f8ee20ce7db11996ca6f90c3a9d623ad9967279951197166597c658f0557)
(pk 8 23 0x4e95c8f579c513e496e91b3347a4d923dc12bd7ed8488eaf8448637b791f7b95d29e7456c9e03eb63dcbeb106c582cb5004a3cd44bba91de652adb6f7c9e3d62c5b57493f3848f43c86af4927aaa03babc9e1f44b8c797b0d712cd8f6b74962db66ade07d124f5785ad427eda2e52530cb35d28f572bcd72c0f64f354373b4c4357b9d551693bf2f7b0d541995175b07795f893b2473b2ed4ef62d3fe407c9ebdfdede4166f21f10ce3e13fca4abca69b87f98ae2bad8f4de4256ec5a48771cb89b5ee4a46d666f1a5a26755a1c879aa9a4cb4865662cbe92e247ae7173249e798f7ac6f4495994c3d36391bd24e15b1ecb92945c3eca9f2591))))))))
(br 94
(br 105
(pk 5 19 0x7147e3b83bcb96dbcc9655c6e8f32afc66421343dc58ee7)
(pk 9 37 0x1555c66bf57d2d1b6ae510ee4a7b8673bf1c2aa3a2cfcf32d769a9d33379d12af4b6b834355e57f307c28772115f7d25c224ecd7bc022bed99ca609a3cd29f11e0d9a891f29b6d321dd3e7985589c2f30b15e3f2dae4d3de515549a66a4e72bd4ba56a232fa1b5c64c599bbd3eafabe934699cb9e4c7bcb4b901b4c561357a3caea721b9357d4487783c7214b1cced39abf250080d32910d1495c464a3301de839c4bdaf551632b955339b86e0ef02c3e0179a7c3ba2e5357abe8f019465e4b3780d7045eb362abc05e86c5a96d8ca944391384dc07c9eb75a47b6995cdf34579f05b93e703fc37e25390048c0d7e714517e24d07caf5257438d118dd3fe6708dd4c25f705abd1e2f99d3f8e1b81b081f7999c9e48f3804ca39098dcf49a3d217a805ef11994df42c5a535fb934fbddb68936f9d4d70883513142608f157cdeb614fc406c7210ee9f295a8a77a299c0ee141fc9c3c579f9150c221dcbf2c42d3ef779b4c52e22c5e60b25989ebf257ec62f51f699e63a88c68287e060fc7cf60fe3886111c87557ab8a5152c8a0e0ee7a1c23ef78149e572984b92fa070880f8a1dc66a58ed318ef3d1c92e680ef37bbd45a33099943be30b5d9c1b2fab))
(br 174
(pk 8 37 0x15e757c0788e1dc8668faaac6d37dc737c55055f3ea5e4baee2a77c5a05dc99be4eabe433d746a888e12faf983bf92aead73de82f3fd82ac721fabcac9b069de1dc474bd5f6f1bf9cd3db87844af90cc986fe72886fd24b15956739b839565558c965ce8177df5dcb95062d4bc0925c9d57cf2ef9e7cc436a110ee238a24b15ba49e075614ef3d0f8ae3f5fa080c021f3683eef84b37fd9e4da1fdb4bc222d038cbe8c2df1590c4f73abeaaef43d2a9e45a11255062b83a0f4bc5665151184cf5738ee37eac3d6f16b8a23ea2cd1e6236c47bec62732edb59374abe577390c3eb7ea88c992c0ebd89)
(br 178
(pk 8 35 0x22905d91ea356f8d08f1ca42cccbfbc166df0dbdda61f798a6368f8ab1cb6e11186c84614bc36f3d1377dd9c793aa22d45bf6aaf7a6b84dd916746f9666ef6388c37765aaf26ded556c4010f88c3f1abf145e75f0f0acd0164a1aef711def4cb1d1472234f94e1e6a9a225a1db0f1dc769056c22c1e30a63e8609e1dc526d366e54edec37c4aa84c96407a1721b196c7e11579acef0b308a9cac1f0757d1542d3d74af4ae27)
(br 64
(pk 9 44 0x296bcd31d08fa6d0d8b428da49e85c8661008cdc2537bd3e0a25aa5dfe205c060311b348653c6092c185df3d6f154789cae89632aa71f21df7909ac9abe3e8b4514bf89bcaac3c55484ac3be6fbd61ebf3682dc2823afccd18e6bd4ca83c16e101bde1ae4cc2dec770178cac966f16a5e4142272b8fab60b5d8ee111b88a2589bd4f0f4ef2aaaf8fa031c787b1f0a10cc0cd35fc138f98854a7c25d4f6c5496272ba68af44037bc020b388f8a8faf3792bb6cdc07c16e1418780f2589dbee4de57e6cef98c23b80bd39bd3e1bbef9f4569b5e0fa0bc503e7e9a9de0fbac7757ce2021b5a427bafdc37d10dc551ea43ed7d37b5b27c9c37db26c114bacb456892bb1bcde9e5b163abe614d21a3c06822729a7c7d0d05b4454438af3631ef486fa711e27c2e65cdf0563f21f0ee0ef3bcd13ea1e1b87d086e5544abf83)
(br 214
(pk 5 23 0xf2326130f95557908771ae28b626fbf4586fd24b27783a5e4315abf7a891550f)
(br 84
(pk 9 38 0x6893d5f4d268335c3bdd0613ed22a8d37b0a5ca778854f388f8897d2aa6a2a5725a64060747b180ae10182c65574179ac98456e4cbabef513c0883b1b932ba837643ba0a116e5551f46dadca5a3da21a2a8a297b7b5b449bc2e4464a7ac716dc4455f539484c7d145a3e4e2c268846e16124a3ed39d606689c9be2af2536d87cd15b16de4460303bdc44e1412901cf93e1f37d320129f85a2f2531e3dc4611429f0f84f97e39c98ef0f17e110fa51878038e82eb0ee52711f4ef29b6cafef29d3edb0eeaf90b19fb4fb7d7a96d8f44d1aa25329fde1f028ac509bd544df4bd3e1f29e381cc7e4153bd360f16dc4ac1876def059e7ea8f3d67c06c78787c1ef35415b1a40ef21df0f008a92c5529985be28a9ca7bb098772aa2b4ef4daf009fd78fe457ecadf4956ba684337b2b5532eaa24e92f5b5a2dc99be2d544fbb73a7db3af75fb6c22c2166d8aa882e9aa9c7598233bc4ef3afb2a716bddb629ae4bdbee74c2b551be0b93a25f43bcbb29ca36a2133931f77b13789bdb6392698a7c16f52747d2aa131dc0e2aa249714148fa0afcefb6c229f14ac47d79e20dafa83c5661579552d8b7d22db52581c54aec689bd)
(pk 9 30 0x3ecbc6608864d5453bc867bc23c4aab7c3ed389dedf2c4aa9664bf93878f4a72b0aca8340387c138a929c9c09f1370aa9c8643f8e8829b1c3f2f2c47b0f7a8a9c6957d144564b2e5418aa37c615f90774525b6c02184f7c201cd07727a6c53f590dee0170b6c541c0df853f9607525a2c9c1bde5af7c4062783fef2bc7db6d1372747227a6c4d34544ffa2c5ee5e0fbad6c27e3a3c388f8a88da26e27a0f47a5e1313998ac8b80e6fd20eedb708a89c8627b1d369ade45820fb6d3e823111a3cc20a5237f22779b9bc2242d14881c55041f0313d348676be38ad5f5a8bf0663dbac4f589bc629a3eb4f1308fa8b955258e26e0e5fc390f8e2bce0a47cdc0efd9088c5436d308b440fb5db7bc06afabe9d24f15a69d2873222b6d84229ad1218fa28a0f215069de9b22838ac4f4bd5f5ceaec61af989bd))))))))
(br 161
(br 114
(pk 8 40 0x113303d331f25808220c8f42cf9ccffdea218ee0d284b64f5311ce02224230f0ee2fa19b223106d4351f2584462d121feab77ec3ab9efc7f80bddc422f5258d2fd68b9f7d087b508a1b44465cbd409712573850b60336871fe02361987fcc6ae65207e3ec2f4bc3aa6c2816f7c85e5ec96316fa4de591447a2fa4845a23902f07501007d4cb00a6df86c87804cda6f339bae3c6eb48391b972c74a05f30d804a55c01005ea1157c2ca8fee23a6ce71b1ee67e6708ea7bf5886d4723f74a1f1837575fed8ae542db1f9a83617abdbd874b93b5b37488308a6c7ac614e6928f4888d0dfaf55b8be3fd8dfb0f0f99aead373a2da1f6921e7abcd7717d56d995543496d603f6cc74a21a59b5a3db6ae06f1f88ae254b2a0f9b887efbc20e5ab1c8795d103)
(br 104
(br 120
(pk 7 22 0x176f7bd528cf85ef6d6c6c73dc8e234331c7e2aeb1f7993bd72410705143570e5a93bdb10102cc9af9358368924c4461959357c960cd3a6aadf24aaa19735112f3a572e436d3199967334871900abe9aa9e9ef5220aaac705495fb6c7a61593893f5a30f1c525be4eabe768f4de83d8c145125955ff)
(br 165
(pk 7 21 0x34473ef75a53989d5ec637dd63e689f90fbf51d0c55e6cb1362ab9a8143ebf79b8a28c8df0108635c96c1812fdafcf5d16379c11ea0bcbd81245bf0b24b4912a92bb2da6f322836bbf7c10068e688187a87b514d7d5832d17a9b4ae01710257ef37b8b31bef74a31bb9fb2ef5e4baadb1c2f)
(pk 9 34 0x556343b08c23ac90db598fa9b1cb7b2754e123c7d70bcff3dec27bc69825894b890796fa802e37e2d9c851bb3982d5907acf7e3ad27f818c33e6b3f316ebe75a0839c7f4ab07dab8763b59abeabe4b231449bf5e0fbea910beafe9c1f47543a2e6fa442fae385e55b0bc0ed4256faad730f0b6bf48abe8ded55455fa1a6aa3eb8897d1151ed377c723ebb43ee3168ed5c9ea3ec1ef512ee9c9d57c14e2b1039ce1efd25e8870d5a1b8ad44b7271f512e4610731fe9e869411c81c7d10f450f5f953440e5b10cff20fd15543eda585ec7351670f496f3de9b7081cde571c62bacc2f820ac71980d7ef357b195d0c033d1c9acd229c347025d6c7138aef34a139c9722a245910a7d7de458f2258ef15c54d402076f12ab33fd25be0d7de86937e05aaf15c3fb1e8ebf7f119a08c87252923f47a0f6302d6f739f78a45162cb183cab2cc53245b555fa296ca64ab8a1a719be1e75cd17c55c3da98fe60ca581dc279ab90f0ce59c2146faac0c1eab9520f731f)))
(br 64
(br 224
(pk 8 30 0x3d7fe1ed34a239fedb3d1f9b6575fb852e1f1515a2b9d24f3c45153bcd0d2f38fe915fec625c7d7e5b1fb6ce6320c988f79ef555b6638297c3dce538c9a2510870f367c8db198aef89758843ff0f8644718a7c55b6554b1275a3831286e025207897162df251b8a2314bcf7f2554771fe1dd2afce61f6316fd5ce2a371892e963cc64df01e4b1569bd43bb46be13687c9d7887ff95d5e58bf482555f2596da2eb398646e7d)
(br 214
(pk 8 34 0x1042af18036eb48be4e87c870f1b8e4569b6137b9357c12f479fb5ae0ea436f82c3d246179b8ffbc5f65a6c3703726f85f1419a6a2d6b82ade1e9b48a29c866f76f80f51d7e83ef21aacf5b4a1dc9ba525a61dc5f65a6d14d3c4430fbd55ec2f44e388356c75a7c88b85eff272285f1f10f43ab1f5a64b5a7ace61571584e6d8abdfeafa24de435710c34c12a55fe882c7568f19bdee157dffa21fb4ed12194a2ad20a1b938ad962abac51e271829b44a493a71af8e2b16dae37492743bcef2595caaf38e645f2e719106ac4a7ad5a5e89378a4ab87ef603c9d25fbcabc2f3990faf2bcdc833619db)
(br 118
(pk 4 9 0x59da7533788abcc021dd8caeb55)
(br 204
(pk 8 33 0x53352f8a032dbd78ad2c73ac1f75a1f9378cc020d23e1d5eac7ef005c747f74fef2aa3325d7757c4bfeaf2fc9436af4337d1dde87c2af6d3df3231384fc777fabf6afb2d22af3d6fc7f694f9ea14eefeb345fb32c071c6cf99697aabd3e311f5fb79a640cf7869330cd480c7c29e1d31551f4f5af37c5ae5be7441ab10fdee4c36e755e3bc3c529623c3ed387e1b5a8b856943246241f4e9ea62979ee3b9ef8a0a3de5b334c9b28fc70f65a6a6c1f0efd6347dec7034f9c9c43b9390f6fa1dc4e3942e3114a0bf5a6314dd58a7ac270131a59575fb643c7a54cb13ea43e032e4158fcb6c025b37b8472ff570534eab7ed0e9ae18a825b3ca1b89bdd63221868b0627b34eb1957c54a5124b1beaa95c7143e1e7)
(pk 8 32 0x21f556d8a1737c3b93adb0c2f2c4faaffbd8edb7ed4779ece9b3a06d387a6828a8ac292770bc551270cd8a6df486fc505158f4b94496c366f155716dcc3214fbc6fd5a24de4eb84261dc54ae2b7ea9d35d35e43f9cab228770d95f87a260fbdea4e83bc10dabd5f44abebcd221d5b68796c87c1e0aa4f799869b48c29612fde3216e3aad282d30ef0f457987db7c4e243fde0616c773d36dcc007855ecb79c3f1c54e163150a92d5f525b41e1b571c416ad8e91275c21b7eb2c329a43f1a24e663818f4e4e1415390f8c435715ebeb55008870f25bff9e48fd2b96d16ad349dd1)))))
(br 94
(pk 9 33 0x1eb6e5ec6671db448d26da95067b89bfc9683c7225e75a88a22b1efbc7b99e3799ce9790f185b620d419b496237fb4c86df5b16e28f53f044373e386fa95716c5b2ba18ee70895c3ef4bd04511eb1cb33891785b69a88831c80cdb5738e38f58c7c3854c50c286ff87ab59bd5f52f41eaf8f426377eaaa7388aaf05c2f7698be3f251771f0ee4b7bbcdea1d5b6e748a915cdc573939d8ed2166033331e388f1b8280d8fc3c402a28fb6d5ea4961bc38e5057e73e3f7cd1b32e5b64b1ca3c8be6f751dc50ebf19cd12c6e074ca1c0d0f2a37b99967a90fc6699f9350e0a6415e603188c35e708f9fb01ed8755a4e10f8c1b08c2a5fb0f578284d4192c67ef2bf1c2937dc2d990da679a3c96d39a97c518b1c060a235716e33879c9141334bcd043b91f96032e52f5062b1cb1c17882ce09b462bf79ad299478cdc2036395ebe8061f22a08fd0d0e0fa91a547715d51ebf199515c55c40e393d2be8ab9d58570d3ef57a7d320ae2a432d2a8e8f25c14b97152e95a456a0d0c0ebf41e9119b1c72822ac67319)
(br 118
(pk 0 0 0x0)
(br 84
(br 165
(pk 7 20 0xee18c3c95ef57ba4e6071c8a7895e32b61ac516f1bdee2521957cef3f6f7e89352e0db45551280c626d57aeef72aa43d48f90439f780c3c7eeb4503836d5049ad97abdcf78e404f7a50f9efaf0c8e603570061721fc4e21f5200fc85ab)
(pk 9 40 0x208056969928f7d580dc2afab2c458dfa3d770f8cd3efd0195fe6d357c00c50d8fc6616623d57b3a2cdf45fbcf303448d9d83e52385e4796f1548aa899565b28fa956d47baeeaf869f31fc78786cadd7d3d4364b3bc11c3cc2afa890529070a6ad5c30bcd5a77f59565643c3ee6e9003f23481fd4f4558bbcb6bf5a4366d11d3e77d5f578fc5356516d37efaa45e70f3d7f6cb74bca778ac141f8aeb2081f10e4a894365774a1d8c9d03852f78a6be6683e906afd5774ef0ffc96f964bf8abc8335a62b0510f3fb4a7cbfeb0f8378e2a6178195cf270f15792ed3354f8d243c7cae1fcc8ae14962b522ad6dcc4bd23b9ea7325fc5d657748f4540ede30a6a9d12077e962afba47aaf711921e719dfce712911dd2e17bc461b00b9d85eaf1293a1b00b9c59d9337cb27ee3d0026d1fc139985fef3df6b63a64f59f3503c3d56220b13be8a5b57d5dd2f25f788dfa9987865126f63bcabeeb4d2b8e7579f2744ac77155bf7e62a6a03d1))
(pk 8 27 0xd1056d58363430ad8eded41a5ee7870f53a39dac49d66a8a288aaafa25f48adde97b7b506b63881a5151078a907771331aae4131b94525f171f8d257d6b44cd916655f47a2ac7087a2f7abc22a7166de62cbe35759c8830bc3822ab4cbac546916b8f4861f57d331bcb625cda4eb4c3e3f57aaa510a383067ef6cc97c14ca1cb920c5151ecef20a1c3bb44d155468cbea8a2829f44bcb15790d562dae5fadbf797b1b7ef030e5b23d03f08cbfde5105e23856c8ac258abc51520e4ccbdf3c3c44c16cc1461432d822963900a653487b7bac872a5fa68ee2b1480c95d689378fb89723d3199f9)))))))
(br 179
(br 89
(br 135
(pk 8 24 0x9def782b9cd143dda1dcce4bcafc2f70aacaf5bf7b3e1e25d37481c879e9a226631907d83c0a979ccf9de6799ed4772d158de7096b0bd36281a825acfe24538c3c6cb8f3c92447a073cc6ba5153bcd43bb8b84560a066882b9da66d48a6419ff4533bde13028d34e1ec2f3de02210879dd2af0a29301a6462b70df9877c704cb65ca8302f5a88b4058787750691764678e6f4d1890f9b5ba0a643386bb1d322d0543f19eb8ba40ecb03820a072de369d58e5ed526ecaddee2fa4532e937ad45c628ecada1eb51414ca50295f915)
(pk 9 31 0x169fa2d7263e9b446af963ef6178f79a23325dfe232d69f00b2e9cfd8b60f39efbdf185e5b5e5a5cc65f98199601c72f7e3c6a8255e41626f73338be077987a3c2b2a3fccee7247ae21ac769a0a836179c7cc5b7bdaa686441f05ef63f3a1905c21af7a3cdec769b45a3efab79a39d44bdcfbcca3e8bc88e5ed779efaf4931867ef5b3ded905208d10de40c41017080bfbc06afbd699efc7879e66864417be0f3dfc2ce8b3d3445f2de29b8a3b1cfa8ab4b069237e71a7078837032a4931f97157a3c7a372aba7d4c719b8bc8dce69b0d00b9f3c4339b1c664e177f93982a5ec5b66bab49bb2991583dc6736a39951e7dc162a48af2d1ae25a4dc02414acf738d92769ed8c704d4ed7c2f19ebd1ea0c661ae90d4b5cca3a9fdc862320cd1ade91f248a6ee7014b789eaf74955a3d96a3f0956f547e99e49c732a33e3b3c77))
(br 71
(br 135
(pk 8 28 0x2285f2017092a5e63fbabcd92e52f0d83af4a6ccab79e31d324ae18a032b1a86f4ccf3534867b30d5b21a7a532e11f07cf3134e33fdc36990f828e83a0e44f38f2d5eee76cd9ee13d06963b5f79ee63cf7bd364a67f387cb4029092f1102f73e38fc022d6de7a9c3e071ebdfc40188605a17ec671dc038f9e1d451ebfc3ef7c929c6cbc833ef8da70427512dbeaac7d2f7b929a84d4e0f9a9e82c3a071583f14452d030081d5dc4d0be24a4300e78ed8a714bc262b0e928532f9ce20f8e25991347a16d133af4868befeb15)
(pk 8 26 0x33deffd9a9979da4cf76784c323ae3abc6931ada3c92e633dcd5ed3b48867a35f2633563819fb8221b3c06f7a286f58dc5bb3cb7f32dbde9782801e7eb57e3a6ce782b4a3c8f033afc8df8886f2738090a08dc9ceb630d02874a1defaf71c46b711da8d46d771f89c3ffd85ac7478d29bf78cef28f357bc11dc252767aad5e3775ad2f30581d32c72a13cf82df95dd222381c691bb57bc32ab2534c6807fa05ee22f8cdb370996022a9f1f1b21f85039372bbbddb34ca4ad20532fdc43b4e33dc692907ac0239fbcebe2054f9472155868c495c4c2d91f0025af7f3b4c19271295db))
(br 62
(br 135
(pk 8 29 0xeb6796c75b3d078d33dbc0e3d6d6fbe3e2dc6f085a064bb669907c2deb53e307c3a5616a5e5b8253c499ed4630c73cb54e16b56cc641d49bc6a7448ac84b8532d992cbd4372f79aa081ebc0dcf2121a7192cc90ac95c3ee7b9a837ad13a60e9a25a5b70a64ce8935630cc51dbc4accb776b19e8b2ef06e932139ee909a778f43d2b00c74e2025bfbc2b3333d0c1d890641c5f0af660ccc9cf2f1be2826e5a25d9e92687ccc5a65f1037ce8ee19e34bf3c32f781c3ab5517d32b6036b72b550eef760d3721f33aadeae90948577f77ab4c024b81c7538bdccc1a5c8b5ce1b9098be9183d4ef7a643b271c45425d663d122c122e3915ab88c6b6d1cf6b5c75b1d094116da86e4628af56c8d6be387dea8b7726b1fb9d6bbcc867e5e3a2a503f9)
(pk 8 29 0x3d43283158b8ad5b31acc82602d3449e4f5364bb6e10e7b6848a3e334780243c77bcdb1a634565abe6147c90e7149c21e320ada77a24de3bb888a452de29a1ae6704dc4f4e61e839c56fac29ddf799a6e0dad2037bc353eff5590b889db62d75a3c6fa20f997eac72db6d12c66a92731d1147443353277c1dc1b186b984ce268d92168c9a98e246e708ff384886fbb0933aeedf43689119b5a66f5b8be1dc230132e3c06018fe38fd696da6cd46e73cf))
(br 80
(br 64
(br 202
(pk 7 28 0x10bf927bfc3b8ad370f13d362b57dd25bc643dbcca13d0f3302f4c43c778f09e0209fe7cc46452707713caa5e13deb5e1ae122fbc1dd2c2d15e7269b905087ae774abc844e8f2d8c832af73)
(pk 9 34 0x58784f2de31186b8bf4abf34d74806e63339e483464c7e116c36098c4f4ca0f2e5ef0d4bcde0083609b2f7a0f8797b2477c646c8f9e53a193e1739e66ba425f570feb24a59449af73dc6b7177c11a43491bde9792c56796f0beb6e9494d9efe26d9e9046908c6c77bde3b937fa07587f098ef78c8f78cb28c7e1e70a334db01a0f58c7366f7157a1e43eee4a0af7a4b84354ee72bcb49e709324f02f5806944700c5ae79b36de537066a2453afcb1d2496f526f39fa025ef08cc320c80dcd3e3fdde43c87e8b9c662795169613b6c192cce83c15d25b53bd42a3e7301e1579af75b9c6900851f7877709b8546dcd21864161dfca9c6605f9bdee10d63886e6e7270b455e4dbe2dace65b09f0f638869cf59f1098fce2df96d8b45535d279373992dfba268808555f01716ba2a2744b6c6eb539cc4e3d25ff9cee2bba1e7bd0fdb15217fbf4eb011f3ac6e3bf3a0f80c96db1f9b5ee2781789df34bd6911c87854dadc6175c515994348b05d23be7ae1497eb9c3d9a15370e7e49ce119d3))
(br 174
(pk 8 33 0x9de6d98fd61f7a9ccd43bb070f258fa5588d64c66d98b507aee927a45ad6273d4a3cda77c3d32cb506c58a97b75b0ab589dd283c037303abe84fdb01715d27300b51e87d2300deae7496232747a3e4d728f907d618921e1aeafaad623050d1392d64ce62d71eb0692de490380e927b341a2a35c7e7093347d033721e79db1be88df528b5c3b87dfe5ed5f138455e23bcc96e90d71ea4a187961c6892e40e5a40454bd8cd041fe7479cc2a4e351a4121c919)
(pk 9 31 0x21e43caab5abe8fa0aa7c074fc51219138296c33c70dc7c87e315817d6c66b72e596278735790bd5c2cb19adaf60716fad06d16348691541b7b89c4379ce2543b95e34b886c112308f9ce11b969ad24bff4afb9add046a99398b667e4308d71bcce779141c561e39c490487b0a24e7c7c67bc69ed9500c7c6f83cb60a6df93cb995e3b8a2fd45ece64ec66e8fbd1c61ea77e8c992d355f44e2b1539d58d4059871a3fc832e6558f877c5aeafa1ac27a9f55f7eabd07b45b339c3c8268c3d097a3b90f1f55e9de7325aafde03950a28a9de4b1086b7f5835d73437cefe71a30fe25a1983242f565ab45959b889c56e715398dcf5b63757c7d55a681d96b4bf7e486f78b30d0dcb88b6e2f78d297a2f5a09e49d837a8774ef4486bb1a3c7a2bd25a5ee43cb58b01936ac0fc3e3c87ad8f4db372f4aa2a242b8e166af55b98af278cc9)))
(br 92
(pk 0 0 0x0)
(br 26
(br 182
(pk 8 22 0x144d23f1b8d4abdd3bfde6ae101b1a24e6f3d1108c8562804f7bac4e2a82733500e3d42ef81ae76e8e0d0c0cf3969067c5eb50dc047cd1218659c435e8886e64dfa7ebbe0b1ea25fe85240ef2af08b069f33a7787e1e3cccffb3e8ef9da1130abc028abd0db62326191579ab38a68b316934fc4acebd058d47c835eab1dc128fa143b9095b8f71ac3ceaf55bc85b3bdb324a5c7396b53787d4bd8d8355a7781fac77cf42ae282bbe4e8fa1f514e259a0f05d3bc2cd85832ae490c3f0f0face2a4f)
(br 227
(br 133
(pk 8 26 0x17e623bfc226132e48ab624a8f01a286cb66fa04956363125c1bff3df4cabe5f403c0bb4c32e1368c55f77792eff367f612feeffbd33d5e1b57da61102d0a50b6ecb9d2f0dcf38c5d11ef15c5e7e49e09feecb5dc47150b658a74bbfb82db1f330844cdcb1d78af278d8e4fddb4f3d33fd5f2f3f7e61e4543d56afbfd241422aff78f2e727b3bfc9ee143d8b479cfe633118be4273def84f6511d5e13de7e4d18ad309fef3dee62715f51e46c4e029f0df4293def3692e23bfc46e109fea2ad9da8674053e3e1349e2a6572faf525da603cb1726f22cd83f705b35b160c4e237eda6f5258faaf1a670187d5670c3def26dea7c77)
(pk 9 33 0x1a704279f7ebcf342d14d3dc772d0650ceb1293c629fb49076c9ab492e23e71984fe10083499f128a16e338bd77b2788c91e112a5cf50117d8b32a3d0f4f88e331f04fdec0e6f0e8f58c052786968ad1432b77bad21b6a4547b3ced792878cdce54f32ef68adda63f1a4666a23bdc143402e70ee6e0a818ded0dce311d3686b84024e388fa1e8919b181725b45c2230c83e023f5a4d47a82374789a3fea558dadc4fef06e67d1218f556451921f5ecf365a61f0ee5bad20a1a1b7bc32d4332707d6913abc323f1982cab984f0f8c40ac6d50931efa0ee5a769cc0bd8b4b8d74dea0ebee3516f3e44049a457853f2297c0b4ae23706e4a8ea2bba8b0149d41f6a31106615bbdfac1fe375f98d903a44de2f9945577712582019187e4720b1cf84f5ef9288c3e3733172030f9cd9e370d8ce3c071b8ed2a4e5584f0adb448d2af18bdc94565167362c55ea8f1ba7c676936dea0737adc56bb8dc9d25712188d226a1f7b80f9))
(br 47
(br 127
(pk 7 31 0x5512c58e110ee437f82a48ce1ee70048c34da68feb6ce60b258b67abd0f817341a0ead9cc6443dc2ffa3b6b058ac14ca4dc72192f8a5b495e87dbc0b0ff108c32421dd3414caf71ced22fc79b6e35e16a1e6a34b4608e639c3c3e6e0d27)
(pk 9 34 0x2536c11692c16fdaee072f6b71a43bbc9a7cedb1e8cc6e1380b3c272a47e339b16b48c42936a16852d3c2158549c05de72d476f66796b84659fadc972753e0b6a1a4922f98216d95158b7f945b66913b43a07495786b8a1e65968502cbc01fc856896ee78c2a278f0328e4a22c1f22a4b8c59ef3158dc15c3ee3df841dc0a8665a122df199d5dc2d9a4d2a0a7523a5ed53e01fa89c5e8d72fdf9c65a18d807fb12fe10ee2b1e3cb298d2e8a024f9ce0266351b8e0aa1e063e050fa0542897ecce1dc973d163d0e8361e6a5ef9aaee067b9887cb4f7348dec2ab31abdf199e4a42f149adcda4b8971917c3673b08cc2779c9a3b8f43d6a3e99c0ef9ede1f7d514f336b345c3c21e78c84b82e84bdf33f70c5fe1dc048776a1f217aa1e33bb96e9a6a0ee176206e4bdcb60bb31a86c85c85c6fdc6be62b3f512fb11ab0a138e70bdcfc0a2d84a4e9bd6e5ec6960d0f0b9fd93dcc487c50b718b7418b67a352b713183f905a310d36e791b36fd73c0e2b6320f3ed7887a5822a4f))
(br 242
(br 135
(pk 8 23 0xae736fad56d1225093deaf1f24a5907cc41dd5f7734d56360ef6e8a011f7bf6670eecb4badd770f97a1a14625a82d3a38cfee6fae7059892e0a8ad17f9c55999c3b8acd0fb8da437702ec4499a6bef33cafa8464f7739b6b9850dd61ddb15dc3ef79082e1686461cf32f9c43afa55ec4acc15093cc11ff2103aac2dd899da21f87884b3cbb8587defafc73dcbbbdc3be3884c555a83196866708abc6916a447d5587eaf87b8a830a0b56cf4022dbdd83558775c914ac0fe4030395)
(pk 9 35 0x9d0598e5efe78c985844065670f0cbf547415a40b3f1b8175e7345558ef9960331dce82474d1b92c329dd101d4ca31d108abe1fcbe89c5a42da25ac37bf61ffe0b61e0e67dea16c4c71b3fc0477d9c2740cab3f357b8ad0bb62670586c6655e41d5c2077461e2a111892d5e2df99a36a279153461e35c2ace43d7aaf9099d5f8c7a63c923caf0ee38a829a807d92b35065c9cf3c2ac632159a0f46bb930650b06e275e7a48d14e99f4c2fd78e1730c962f379393af1d41d4a2ca84beabe6b298e79a286c320babe805694125c4e3482f3a1a7c3f33fdc5487b397a467b897d799a338fa9657cfaac771569a9f7e90a440c5a42432e771368d6d2af3c815ab280acbe601e933de692bfacf7c1107cfb80b964e195d60b5b8d38b2a71350cb2dce8a1dc0ba7cea2f351c4e82340ba61380ed82a2cb3555b1c0d8d1e1a3563850b734461955fbcd34b832cf1186b8ff807c23312e027ecf9a6471f))
(br 212
(pk 8 30 0xdb7bcce7683bc915689840e97924ad12cb1383bf11a40382158a67b4402278f32c3bbdc662bd0f0804076b8e1f9d457736b8435ef63cd1340dc5fb798f50f75ad23703bdd8e8234b44028f1999fc84a1476c3d0bdefa16c4956e312750fcf309945f21ed58c3be38c2e314d1218926cbcdb08a243b90bcebce2210a691a9590ff781c7a2a26e798fe68324ab7967278cf2f4564a11f47a878844402496766e45ad3e258eedb1bf38077127b7d058a9be99d00c372a950f0ee4d6700b9e4f21ed58b479cdefab04f2adb7bdc3b32ad3427e78f4033739bca3c666595eb3accf8e7bc04014b89d3136e7c471f)
(pk 9 32 0x5be5a9063c6eb497235399532c7a928a3703209963e84826924b2f84b49159e0627490b3ade568b2199c3a0e15337bc37678d24a6934c235a2eb1f432b49a89d049255bd8df9c51d0b4d35c3e61354ef0dc95990c2d1dde50456793d0de5bce7390c74107e6287bef0b43432677faad34868af78f43721d4113a3f218837fe3923df24cf3d1fa25e504d6be99e0a3317c0e2b457bc7d73ef649af24952791e63208d17079abde551e74ab0b708b125f41d46bb09e4a26745e89e55f64c64d5f2d0b55e676f12f37e8a160c63f0805e5fb2187db62f97b5b8cc54d42d1a27e79a2f3145787d8383c842dcf5b959a28a23a2dd056901b1b2c5adfb5d166a27a12e721b6c3eb269aa98d0c488556f214ab0a27686a10ee430f8ab06af7333cf4731df895782846be95ada20e339b88f6382d5f73c54e6af9248907c7abd246e8a3d0391ede739df0f))))))
(br 110
(br 135
(pk 8 25 0x5bfa25c1268d38976d28fc212e5ad91b37712e6b8e7bc22025ed7cacc0a4bffb0bc365b423e675e98110b57da68927462c2faf3cde44ef5b398e79f086ce3e79bcc1d381c6fd102c94306ce3adb44862f8b4d9c54da48d468c785fde3cc7d5a7f6f34e7ec1c4a6a07b721731f95796b3de3a8d977793f0fde8d3b1da616bff559282cd93cebcafcf4231d7b0babe6760da62d642f4e566429782bcfb8e3ef7951dee0a4a921a1881b4f6c25ab2acf7d49d78c5b36179b2e11f15)
(pk 9 30 0x41f71f8682dfe9f68bcc849705398dc979843bf386147c1eb1526433bdf4db9c145acbd8dc545ad4e11aa1b48b160d5f5ddd6fdb0bc5ad5e82230d8faf3012083508058eac9b00812c5a6495a62a3739829aed80914988f44223d57c599b2e4c7d2c4b4b9a1491cd6d8e708fa237e8599c6a3b98f85e1f6bc47a1b1d84c7e710d586968bdf6fde2d2c2f578eac7364362fb2dfb5ba7c14e11a7082f4db4dd6db31fccf7c17915e208c67fdf79b585ef22f985fbeb4cbde14f8f8c76a3f19877244d4358d5e0b198752f0ee1b1a53efd9b47f9612a18087c356f19b1b897b17d6e9168a3c3b8d2fdf58b5a6ccadb1092d15cf01bcf1da9d414490bde81d0cf3e297aac2ddb36e7c6a4323f4c7c4ebfcceafaf54e374bc5ba2039a26eab0ee54e13e9a6df4bdfb49a332111b928bee4db6823f152d2dbbd18aadc5086db4b6c3a8771510da0b8435ef0fe303))
(br 159
(pk 7 15 0x431c3eb14c61d5966192eb3af898e893d31da9b66e1e985fc432f51f3d73c8aeb3ca1abd243a1a79637fe79d7c4c7c282f793fffdd0c7d69a8e92230d8b49712e3e0ffa8dc4edbe7)
(br 103
(pk 7 26 0x77dedb35077cb75994ad6a7c775b0abe8c3c2308d72179cfbd85a7e5b5783adec2f351a9bc6532329779d96c4285ad4363390da2348b5b6deaa3db83f361bc5ac3ee3fcf2780a4f1c8667278fdb36d9973c0c0679c9ecb019cf8e6f4d98ed628f76d865fb55abcb65b042df1fdd4e821d6cd3291456f6af29d5e915de5b3511dd6c580c65f787f19ef7307cdc4e4d8be821f8f)
(br 96
(pk 6 16 0x16af5777b8ac145a4f6af5139c4a85b0415e3141f7aa0959b1db62771198af92289d9c01f13731c92484f38e38e85ad4666382dec4e2a37e7)
(br 75
(pk 9 28 0xf869f2c76a8f257122f593c7c2b6dfaf2f35a4626d0db169b2bc3eca8f1f8b6d476e3cf064a98e0914064e6389e63bb5e4e21f2d1531cd27a13d4e2d0f83bb8a28754e8f151f8dc90f49b24dac625197e886369b1fad2052d151384f079c27485ce2d31a193ccc7381f278cd3665cf25da26f4331f8a2a9c348e99e5a275a47e8fe11e5c6283e5a2fa446a616556b16dbc8bd61ddb62da6d8ef26f02a6c472dcf33e3c664511d5e8f826784f73e3a0a647ea0db6631f92679a952093de90ba28f5c4b6f779b1b9c668f0f915ce5b6a1dcdc01f90777b99d7be19329a87de78e978d2993c8cd2f5a8ab5865338c44bb4f5362f8b69dead69b7b9bc325a07732e7ed98fce33c9fc48b692bc7b9e8b054fe79971d7be238fd328aa70fad3246e7927150b)
(pk 8 29 0x790ea0a6516b54cbd4ed6cd41a5edb1980c95d66f18fade4942d0a2b3d0949f9e678f78916098e3c0363c91943ee663938e66e1688619731cfca3c733700f3cf78f87a8acf054f8143d03f2978750d8dda8decf4887531f7b0dc9bd96bde71678e90c430b77b7bc3ad4c76cd2fc61ebb256693764646a2d8a45083c719ad5532c6e22d1ef91a8158fcb7b57d6b31e485b049eb62ae7))))))))))))
(br 89
(br 233
(br 203
(pk 9 31 0x414f8774d5a461522aa778cc566f1489ee179aad69449bd8fdc724a23b164bb4d9652e1cf28b2119c788f827a13f89bd8fd0fcf8f4d84da2e220d154e396121a516c5a64280b9e52c69f3d867fd7b96d25158b5788cd1f50ee82e2e14d63f79a2c6ff70ad2e29f0308e54f5150ee6e1980c1dd3510d25da64f79b53180d0514a5246fb6479492e1a4a011991e3b99c0d8fb497a06d16db8945a6cd50c4e1aedbcc7d6890d36578e1f5f79eade3dbce1e344fca98c7767b9833c1c665d322b00c288e4a639acf799487e4e33a7c563c66134582f09e67cd47d4f74b8f77988d3e734eb168227292519ecc2701077371a89d4598cd406019fa0cdf93890a0f357bd831f44af362dfa070568c3d124dc699138ac7a3749e739ce7658166c94f523abc3456b725dfa3e8049e8a43dcc01f78e4013321e8a28b8f18b091cf93f646679509f8c1a4e030ee9fc7)
(br 71
(br 263
(pk 6 15 0x871c9e9b5cdf3641debc32fe5e7b6e4d0d45a632f1cc7f20a638ee3d0e64dd8dc13d8f9f1e7309e54732d22799d569be5a68f1b8ac5)
(pk 9 21 0x1eb198e39e702f3c2781edb579263c6e73209533c7709ec71e8dc32927347a2ad9c58c6e6af2413931f9ce613ca9ce63517906a235393cca855cc2cc66a5237738ae583bbcdce0b658dd6a2278ac51f45ad459e3d1d3c8a477710679c1b246e7331cad38be8c7cf765ce73c9169d918f9117ced8f24faf1b872e6e213ca8c65b13e17949f7f8b9c6ecf1dc8f19c77797edb673738ade85acf32d171ce3e43f57ba58ecfc60ea2985b63de733d8e48dc82542ae7770d442ac69b0d5a58e6a1f81bdef30fc1bf3278579c676f84f29c771511c4686db0fcdb4a0249e45f3209509e2d89f14721dd2c031563f131c579c2a8f019166aa3d711d09e13fccc63b98fced15598e54234e3510c0c4ec7025e62a622faecae8b12f1de49ee705f4a896171bb44460a8befecba2ce44321e25d166a279c2463f1dc4b3e00c4f6317ddb86a276596492d8eed167bcdceafae2c7153847e036fa4f65c82cf150ab9887e4c78ee707763b6ca5e45456732d99f5e5a39b1dce2a4d5628e87e8a1dc2dd9fb70b1652d262334fddb6028ef))
(br 59
(br 263
(pk 8 24 0x6d92a1755b840113ffc6723847c243f049fe7bc3cc42de70e47736e7c4d27c3da611f1f4492732aaf0e5599b2372bc86c7e109ed17b81e708dda3c452d12a9efd265bca3dc5346e2b14cb0a049c2f78ee6884fe1010571f9d3e01928689c026ceddd95e25c731ccd690187ad4a58c6e27453180cdff23646686638cc722d7ce79db1c2f32d6e62a1613cc7f3188fc72015a4278198e2948ded36d45d23d6357fbc017be083bb1f88376cc725e731c9c879b90f68a2b98668254b489ec60321b6c3ba2b8b4c4e3973b2c5504f3f713606278e447f2156989e4bb1e3aeff5)
(pk 8 27 0x47bc98f1d9613ce4438a373448621b3a5e58c3cbd03c235ebcd0b8a7c0125db1a24f3515714f969ee01b38ee69321bcd15cc2a799fa038ee29fe70fc9497089082fadf31c841731c53cc0652f789c6f5e13d5e398795fb643c87f9e992497c3cb517bd14b6f4397309e542d48b5561dc1435cd982f90d3de722b139a9e718a9cc27f483b90c4e03e33d05b3bd0865bb4347a6f2181cacc14a2dd9878a8aebe89deab57c9739e8b2e359a153df2fe2153704f2a73920535708cc7279c663fbcd173139961dcdf4984f0af98123f4121e5bcf4e7bc1f7cb1c0c11c17e796a3e613f9ccfe92900937a643d8e66637bcdc87b4515ccf2e7270d1f7956e6f357d14f1878e63534f79b9e5efc663c93c939e7cf4e4d95385eef7c1f5))
(pk 9 29 0x3cd8c72997ec471f86e43f037bda61d0d4149065493c94e604c0c729f25c09257bb93617ed868b2e068254e17bc4e37e279bf62a0a9f57b6cdb42e55e88e7c90cf7e38f7a0d3f09ef21b45ce1e018550c35ef2b3b1e41709284f3129cb60602d6cc24eb6cce0793457884fcf11c963b80663c3c35b68f0243b8352bf63760c85e0fd2a0f35025e704d26cb47b1f848f15921510d0cb89c897de35cf3842d78e027080d32397bc35a682c61b963b3d2454664fbb0e4d42386e49e1adb69a08af380aab7fa3da4cb606c718b4da2751250d3cc9e4fa97b84f0488e41f780939bde4a8fe13f64baac4f6d88c07d41ddce2b799a9ef2782906294e7acf14e590718a5ef21f05a4c947e516bdf384039643ce4393713892a46f163c414a05cbfd91e0a0c4b7de065590f1dc6fe7b189c6e9f03c4bb645357bcf7c3c3bb18e59ee613c068247a914a56784f013df1f926dc2b717d8b4c928cc0200fbd1427f932f189c34060d731c877c71326e732935412a2fa8ef))))
(br 224
(br 203
(br 162
(pk 6 17 0x82c70622cd0c840deae70e436f516b5a7de73808aa0088f9e43c961fe58e7abcf996952074110f39a9e7f47b71151593c39a3dc46b9ffe9fe1108ab6c0f)
(pk 9 27 0xc2e157bfcce9aab19aa3cde2739f1ccec20ee469aab8484167bf1ce1ff050b62a7789df7ab4c7bf4032b0f1bdcc7ea08b6f4d45627398f624e26f87770a5eb485585ce13f1e4867bd1e805cee26e5a4d5fbb60d0e9541ea233e90c2223b3b081c6200f1b1c544e330b294f9cc6e3389fb65e90c04d455f219c9eff1ef90c6742efd82cd53f7a271b86fb62a01b99c4468423708f6979a8ddea2739b6dbe16f38ab5f49925cf23b87f5e13f845295044704405a62541f72093b1dfa7b918f65ebd67c87b863c13ff58e233513b8a2ffad8fd969da1d63abc87a2bcb1fa95e13dfb089ac3d0cc60a9911c4e6a73039df45421f79c8f927bbd4aaabe92425995e2367393db15f338bca7c46f3166afabcce2a3cd5ece7d03c13fccf323b164b92894fdee0102dfb70b1da427e984a4fdb3dccef511d8b7f804e447da5e6d37134bf44633973e4219292e426757bcb1623e3bf47e239b31dc2671dce73326c2d0a03dfe236a1293d832d90bfc6692f73d948a8dc3973cf))
(br 83
(pk 8 21 0x25c2bfebbc2de7a116cf6af064b686372bd1e73e3c90ee39f1d5e5b1dbe51e09b9806546e21ff9e4cf143ba58550f4501ef2af0ee673e9245ae75a7883bcf9b682671563866970243bb4c2243ffc470b58fc29f3ca7c0ef47b9f485c4328a43c32e28a2b25f9c27f91ba4896f41915113cc4f672d33e578ef4e4fdb2ab4447251543c6e52bd31c17bc6793f8443708ee578abfa31f086b1ca67c2a855f300bdece23f3a2c5515c7fc7ede93a524a1b00b4569451557bc9a3ee9f0fa5ecc3e6338ef4e7bde49cf2c702e78e4542ae6e70d1b9360260e3291ffc3ef36de49c4b92809fe0488e9f7bbc98aeff5)
(br 71
(pk 9 34 0x79b9c54063f54ea15768040df3db0ee6dcfabc3d1ba4b3d9ce210a520fedb23d89dee4f354786bdeeef4153874ea23d89c4bee4782f024279f8c48ba4c5f4f7808c727bde031b805eeaf6702fb1427a9f9ef7c463df9ce40b0e79d458378ae3fe31c9e553e765c455176cf273abe96d97c6251281b9c6e2711bde05af7dfbe105f67c5ec2f9e3b94e73874545f43e8ee09fc43bb1a11867c1cadc87715670b723b9e49ee78a39897c8aa7f6cb9ba2f6e40d579cf8e33018dcdb274f85832e68f154ad733c83e4370363b1643398cc678f34c977d34f9c471506d76674ff9fdfa68b1cfe627884fa373cf3c46f7bdce7d17094e3bb88e24fff0fb3e365e60193dc2c58cc72eef4f9289cc72af7858e25a3d13cdbf2af2db3c8bc23739e484f2a53abc77bb0fa7f93c86737957b6c6e028ef)
(br 239
(pk 9 26 0x63e98fc87e6f781201411b2944395ae256db389c790b214b8f7a1698872b5c8c3dff708c958e5403e3ce10face3b8b75f04f7bc942788859e6ce4302f01a0a3c021f656bd7a7c3393db61a69c7a299e3b88c533fea398b6cf0a7d49f2b5ffc16e6e3d79493b39e1f66439231bd6c671df3a2cf5ff0acf87595afc9aec3de170f291388cbdff71c9cc6e7bf9c21fc24f119775e0220f3a539fd41f6c9c5344271d071092e16ddaf7de46e77dfb1dff557d5e9d31c3324c701865c46e52392a088face0e99f621f87df39f1be184c50babcfa23491dc030092b855ef343a710f111a7e6736589cdf422a39129cde68621e863c879199e2781e6d92e36d288fea878d48c72cf01e1f93d9c35f3e7047ee1f59c77385e5ef6300b9d9e1df1ce1018f6f73501e1ddb6679f229a206391f4031ddc4862783b999e601e731ca8598e5b0389c726a3721a48ed33b9b3c960b0c99e4f71ff176f3e7398dc3739a29e69d1ea11da4eac9abce7eac18194e8e915ce0e5dec429413513c7d57a2a77874c3e70f066484b86fa88d9ce101a0fec2aa7d0c8058e73ff384bb3ecf8067933abcfa3b9fe1973ad231352579a1d3aef)
(pk 9 27 0x1fe7f8050c47385a3e63d8cfee79950244a25f334ce6f7b1fba101e007c8aed8958fce218867e37709b203c4711c2e0a9f7f6d0c0788cf7fb9887f3e6fa9f338ee7bcf2155293dce79805ef7389f1ce1138c4722ef4ba637c840f2d2310fc0c03b64da65ef384cc87dd160ee94cbaecf314626a010cb3dcc542c39a2f99078406049b61ec9e5b0affa512c078549edb3f19cfa02ff710bddb6f3251ec55d131c94579c27bdf887e431dc155ce4ebbbcdf68a53392e1dc460db7d7088db6d30092e86e287bdf9336e7c3df10ff333e3bfd3e1dd8b1192e658242763999ef392519ed901af4091f447251cd79e76c11ba2c216880462f7d264ae62a16e30f13abed3415a5fa0111bdd8cce7121f2f79631dce3ce5ecf8f743a221950ab2fccafae2cb9c444188ee7d073ce2ac6320d928364ad912a19be6395128084be7a2219ecf3f710c773393e9ce75a4a5e5044e37399c227ad2c6fd3fccf05e44e3721e029f31b1c94560a9227f326dcc516c62b1b89ebe9fba22a5a5e6674fa0f3d39058c2df7b844e732d8dc0fd76e483)))))
(br 206
(pk 8 32 0x3d3d79478e48fc6b642f3b3a4d9663b798f2f084b71e52fadb1a4bcb44a679e2b3cb52785a2608da819e60867c782d078ad2f6dbfc3a4f9235f784f5279414d617af4de2d6db4c943596523b98e0e6d93806d11694a6d1e33798f4359ef7b98559b5c120cd8f6c216ad9cf1929564e0169936d152e17bc3a30c79bc362810c94d92eafa554ce1dc92953557fbf49e2f805a38ec1ad23d89ca5ef199aa08fbce739bc733d19b3ca8938e2b03ad21d291f8b5d94531808cc348bef22939a6d4f370b9846542bce321295357bd5f484b6e70ee7337)
(br 135
(pk 8 25 0x3187e21f263ffc8fd1739a802323d23f0bc929723d9c67af1ce99310f63c7b6982b0bc9ded43653e673f121e470c5c223b0bcc2f4bb4c7aece7b6c7bf985a9c7bc6f705158834898e3c4253c2c2f4513a3b95657e17a1e9728e36e1786d0f1ae32395fef1df55e898c2d65eff61dd9cf79a8ad3bd05a25b0eecfbd1a98dcfe6165a1ea1e8f7080505d2e73329c1463353ff7a4b8818a9c22bd4e4250f0b18bfce74e823b133d0c67e31b012471f7cc5423c78860211f0bc063302fdeabc70b61301b3f182a8316fb2bd4496a23b49de5b132ef7b883c61d5370f19eb6de05e219f488976e881c0b3680db5b6cab1dc878569805ee9147c51508ec6d4130ea8a560f45877f73380dfb65abd378c560f9)
(pk 9 25 0x4ef79ef3de5ac2f1eff61b79e09045a727bcf7f38accc2183a61a72c2d79b539d0628ff3f5ef9b2374bc470b7cf84d1033fdfaf38f2ac35cc29cf55d785a34b9c229aaf3980d85e7edc227698d216676f80ebe7cebd6fa8f37c363965a280c678ef207bf37f9b2b4b4ca5ee2b61782d088e9f639520808d1ab23c7e6f804526d334f1da30f3cf88dacbf73cd9e227ba1ebdf01845123d7ed5e4292e2f3a731d04024bb4da2f7e70460654879622a031fa4aac237a3691c523455661878678fef7bbc81790fc6271cda8340652b489fccf2038a2a167147914ab1cb6731bca3c798f5448f554e1d329208182c54e66b0f0cff8ce3f00e17a1824f0d3aac39a38edf3ee673df7d25cf2062a5a4669abd1190c1585e617efa4b9be9380c3d7328f56820182fc80654fc237082cd74cbd063055f0594b6cf8e79e7b91c77283027dcd955905ee7e636be5321a62ed25a7cd361d711ecf3e767a48dc00c28f6d536c2f1cb99043a1a9b3649c83a63cc10103b938041548d930bcfd05a60b297b95db)))))
(br 80
(br 233
(br 203
(br 174
(pk 8 24 0x4b26d5ad240eacafae6e737a089d1eb504496684f5224d5f98533bd058e6a022ac3eafad634fd11e246a6f0f16a6c55d22b4516bb06978fa739cdbc5156b291b9a80c433be03dcf3bc96275cffa167627448790fab3ca9158a917a44e43cfa355e9b887c11dcab1f3cc95322a8915bfd1ee94129258e49e41159e83bcd6136cc6f23925d5eff4947929493c83e09cc22ea6487d1ec739985565edd227738d19)
(pk 9 29 0x607cdcf7f113805b45b5717bc3b81929e49e45f2c038195448cb5edbd8e828f1499de83e2f69ffd11a0877e6c9b97817b9c992a1f36c47af132c3830071c6b8c233f24bc5ec7d8ef3c4ff3ec3caf457bd35d227639ceac1aedb5a40203bca94492bde1b9738aa0a3c0173191363341258d706b8ce321ee11b865ce2b39f1fcc7b87c3b9088d5639630503b51149e87f906b086b0f3981956d13d807ef27c9f3ec120953d536a49f53845045233070d741e1dc7d43cd173893cf48c73bc7de73ccd39de78968b627790fb9ce69a10ddf39a1f563e81c6e7a118f67bd7a83fec64b5797b3e7be68f482549dee64f8ee3739d483e024ddb3ded202cd137854f980e97a6abe8554d58f38b8abde5163d1cb1d3e1f45709b6e6332524b6b58ad36ab578d4bcc2dece23ec72584f5b018e45419c66316b1c94b67a0c8a93873e4de6db984f6d8aa68f6c65277d04dfa20d1563e926c3e51613fca0869b6de2a038a558b61ff23b8b4a0f94c86805fef798c8d5e16fc8f8c5dba0f09a3e60ff1293ded17fbcf9c68ffbdd56af6d8abce5f0f00c02f34cbde6eed))
(br 95
(pk 8 25 0x6a9ad6dec3ec7038044e55f59bc54d4012dcf96331b1d843ce2ec23d87c37273352f62ac66e758dfde308dda21689fc81f37bd0a28a861b8386a5ec692061ebcc131b7b1ccd31f63353763bcad86e616316c783e4192d160cef8f4ed37b9c54ce2d33346242947bacb46e7be2e3d12e386e0627198a9ace08660e0f8b46fe78852397393c52351ed9996d9e37bc6a665b81e08ed7393b1c7a2a4579b6dcc36667ef357971151f19)
(br 71
(br 239
(pk 7 21 0x1240bb06e9339aa77a2b1c4e8f24805cc2de744912c252496f62ac7138f789c744b61b7cfc4b63d4577c7324c78a9b85b82278e606d12091e0227b6b448e4b7141f370386e6bd239ddf9)
(br 251
(pk 8 24 0x1a58562ef789ec621b524f380bec5830f493170104fab22eaf197df1f5359c39f94a1e9ccf622f9709e5cc540f09df24b2da90a94f139c53c4e634ab6ba483834a4d7a44b2e47a30838aa4b9dc434b4008f8a9b9b60ee1fed818064f1986725c46e69b6f9c9f1f00dd21f0ee27a5150b07ce2ed16b1d1e73451c8a9c49e2113c44c61ac7269bc94498e73454489fa20d716a3c54e6768e67a92323539948a877711e8dceff900fe43bd5d38024127a7c3fdb028fb1663bc89e94931e20f3f591ee613bc998d43ec69786bacc2e2060f80cdc82547307cdc77bd)
(pk 9 24 0xd22e38c89df7c3b80f18f7bce0f458de7e2af758a85434dc0f9b80d8d8e2d448cf7b06f263cd12d865cc5b3b4a402ab168a99d129dee20741eeb0ee00b98dde7e4011b9df3d637927a090b6c06f78687775b889c0768f38ed63e1229541e797319cd454e6e13d0f4bd5b390063e2a6e578dc1fe739b1c4f15922c98c4f1e84f6af79284f0eea525c4c7e73c9c8dc9f25051f150b0e4b64a070d097d6ed12dcce10ef24a43d2a1ce4c503668fa4b7ff3934dc5bd1319cc32f228b3724fdf75b1c9356451bb9f46778194370956e60701e480434a4490d9bce13cfa371e677e8d3802d1292e5ce1ae1077371dab6076139d8c66ded1ef21dce69216b0c4853f3bc8ab64b61b009497b68834dc2dbb4780c66070ac9e22dfde39819cf0404b529138a87e2a1f35279271c25ad65a638939db6824a0f839dae22a92323de080c02894f8dc6137d9fcdec351)))
(br 47
(br 227
(pk 9 28 0xf91582aee3170bcc94de333195f7461e355b7bcc63467521f138dee62d9cc27f3a0bde1a526ae15589d3482c22b74ab5835dbef42784f6a52db738c866731ce1e54398f09e07412579b851e1a3193da9ce867a21f1c86b9ce1e21fa3ef31cd21e3b87255d235399e90f79a91879cb48af7949a30f0dc8f4c227890f7944b7893c3b865a2611592bcdc28f4ef7bc3f822a22fa24de1993948f2a4163900c518f441aabde1f5a483c27bebd2f799a3562dc1e52398790f1c89c7a70e3e70be6121f05363453d216835ef55b6d96032987bc8f5d3c4730e61e76bc12aed21ecb6d941ad85bc2071e8f45f3868a94996334787d3bc67e77be68a4ff8207e214cdf314d58e6961994b1b2c542cf78f38b93c721f638a8cc9149dacb15009ab19962a012737)
(pk 8 34 0x1681c82a545b19c305ef0501e17f1d07a5e392ae77a3c3f0f07c68a93e1ac77bd2f636a45018595668c5352a89cab7e9daf5121fbdabc51155cc87b1d5e421ddb6f7adc16d9828e40e4db98cc3e2735892282cac6a53d205344b79c309143ba09482c7df2425a1f73bfdd216c4bf5078ad834beecf2350d706b98cdef4160cf54167d11a859a3ce9787c4ede7a8289f34d9a0b16c713a6466f32533b4dce1f151c81c2b0f399e9c2f78687c862780f47aae48e6928a6f086abf21a8f4bc3e074d610eee74b3cd05c26393d2f20e30d7bc2a438f199284f1f0b79c642a35f21f399b8e665c3d36330d1b8667b367044e056ab6294123fde1b818cda2070589c372ae73de82d8bc804163d150f96f1))
(br 239
(pk 9 28 0x3ac5a79c627479e54996de009bdcc348a0e5b2bd8d14e6037bca2d2f0fb1d57249a6ee7248a46556f20747f131a1e6f864af2d0eedb10c163e9a823702cf9a089c023701a6fc806e6018cde5e6db0f9cd6cf73dc9e57a14f99cf78f8044f1e7be31e1edec56db2d81c0303f9254ad702ebb7a90fe23736dcd07442780c538b7b9500bd055e4ebf583008b2e77f99c469f3e81deac67f24e9481d5f2173abc6e338f8ce2233cd277b9aec7bdce48cf041f0ee277912a1258dd363cab33b4c85cfa201872d44f292a07a75a2c747bcc84322ce8ac01eb4913b8928dc5b9730b49d351bf38a86627bdc6e031f8f88576ff13d5e9f2755661388ee921f879ce4d150b009a26f9266a74f336ff524fb449d3de1e11c19fa015660cbca6b062b711675562ad11b897d5b44c2fd87bbe0b49ef35d88ce6390b79c6e9fd89a2f3217387c55c46e2760d8e0e253cc9e01417f87c06c19cd0cf219398f472352a1dd0f0693c9a221f67a7)
(pk 9 30 0x5b73d9998172d8b878b75adc22db08a21a277bc569a43cb714072a932de4c86768b1cb9c65126ccf400b3802bd0cadc34b69b18e5e37653bcce73331c94bd43ba6b16f312cd90f0a3087f9c4e31c670f39b7b6ce743cf477cac8780e28d70776345cbd1f3715ef38e093211da89e54e162c3df331ca893235ea33c11b90c2ab87c78cb6a0f99bac545a4d36516e11eccb1a8f07c0c1ff7a090f523931ed80687b9805f0f632743e853482030fabc661adbf500ca90f7086948ee798de0fce2272c0e2a879e968cb8781dce2b212b76d68f62c3720a372831bc4824114ea377bc8f516979c79c535acb713f186e87a5e010f8f4f796f1906b58b6362e73e384f2a1994b99344ff321e257bd4d584f4100a5ee233157087d8e33240b0949ea5771f8cc823b90404561f37b881fe77ac430314f083b938e403db0b41b8e9de8b94b4c663e9551c8acc28925b1865323d4137f39e5cc540293d1e1dc7223f2310123e821a0f80bde009483f5fc27bd8c036908d079c5b658aaae5e6893be6379cf2f151bc7c1ff2f3e30f0a92bde6eed))))))
(br 206
(pk 9 32 0x8877708fdfa822300bfc35dfa2c4f5581c877a6301e3d0d4147b9d5793b9b90773e87dff610f6684e6bfa1badc87a0e97b39081dc17289b6612a8cc8f1be3e9a2a3daed8f24bde718f6dcc1b83a0bac92e629279ab7b308ad158e6dae76a6845fa82012aa1dfc8ed4d3d00f242fc78dffcfd5ed5957e63ead87d55e0c2d9be4af2794132bb427d7d3d2dca3c76950d1aa909d729784a7a115790a3dfef30095537115da37d6f622cc12e1f9a821100bfdacc4f63212199d5716f45b3317ac2f2f34113c5557d4bd8321558cc1cbd2897bceef867af0f92eafa0ad335638d4f4f79ab9886563561138c2cb3be49c747c531904e768b3b7c8e6f255ce321cd6c56613b460cc2c74c80cb6f3151663e89ebb39f98a2886bb9f441e8d2322729479091e7d79688878338ef0eb240633039ce247bdda274544a653627b2cd45077a35da28f41638a8ad5f49a7a731981d25bc9263ab214d329292548a24eaf479db7368926246d99c3e3314f23eb08a9bcd1eb0eee72d)
(br 146
(pk 7 21 0x2d79c517a5a4f0d3696a44f384f37af6f798c9c9427c1479b6e74ca922b4de5ef2579a0a3c3e2b5b0b4cc5227abc8466c70fb850434b613fcbb43309e77c5b8dce2b13994f452978acb6f2c71e89c51e213c27b6e08f5c28ad347b1c3f24b4a4bde52e66595)
(br 102
(pk 6 19 0x31b0bcca71dc467987b9cfa21e7de2bb57cf2eb3996e5c50c672cc1ddc5ce6ac6730fad16673314eed43ce683c59b6c3ebb57ccffa1116d081c07922d)
(br 162
(pk 8 34 0x4adec9d5e9c22fa7afe8e4b45ee8e9b488856d8cc20717b9797bfe3cc5a840e8f4898402fd0b786645550c9b16f9878aa9de03bc9be25830b5b60121b38fd99d556dbdc94862d756b154c277d8306bada7793c1bc44c99c72f313ae69187a6d8c28bdf2f1553bc1aeb6e2339cff443cb41d3e6628ef22aba6c7318d97a14820621b983f6f420c9c7a7c965e3d83efafbe1e43f6ce12560d32d37f90da53643def7130a95d5faed05a4cb79aab59851e074fa7781a5eeb7105b2c66f52931c9e825407651581ae9fc705ae27bb494de55583a76d98e84861f59c0e3781cb4562bce29f8494dbf28f37)
(br 194
(pk 8 22 0x7e8ac1050f9b7ef63bace64101822677f80627fa9ffef1879ff4210328e4f6d8a2010ee64c0a3e65933bd5a78f0f209cdb6e73096d483e6e0624ffd2591bb6c3ec70190ebc0909e42e3ef7488ccf7f7886f70ffa9efc67be383fce73fea7c06493d4df87a29847e2d00abdcf041f37dea3b8df73e122ef7a2b4c8633488dd1e193f732f9c01670ddd60619ebf6d3e16e338950cdced27bc879bf2e653e2a5de309badc0c03b0d6b32ed24cd7d00c3db6432f6b4bdd2f6981d6c2b05e03a1f22827bbde66c6732bcb512fd6a0393e6e71db44a3ce667632713a05a3c9e233524596446654ca8e73356fa399881bdcdb9f17b8271330c26787994e637038ccd7188a7d2dcd816676db18888ace0b4f96f9)
(pk 8 36 0x3ea429e21152d31f8122756c49d0d92a9ddf2116c8cfd8257d6ab4c3cfde7451dae689389b9a6ff3fc7c1c3b61e0757d4e370116c7702d69db0ed1bffa9d85be04f555fee2ed3e8326b2624fe858dc0e1dce3fe276f9551efc6d16c6992cc06617c2b4b6d76a38a26a2779ada1861555bc3f648771f487893ad8abe11219a89d3edbc190f2aa5a0b6e1879dab26fd6c4fabb32877275835a2c56db0f9090ce60749af082aafa8776707af9b16d9aec511ca643ba7cc6af4f82cd4fc470f115872c2762a509f5f455d60a270cec62a3093d8e9f356cd32390587818251dd85498e0283c567d398dd5ac0edb2180b6fadf9)))))))
(br 110
(pk 0 0 0x0)
(br 206
(br 62
(br 135
(pk 8 24 0x1b524ba4e301f1d2f6b316ab959bb22919d27d628aeef924ac4511fd7c80ed46710dd91c8c92e216a7a0753d451d0b5cce21ad8323d77e68192da97647291158cd6ec73be0c9ea6b7b19fc81f661e9848a4211617bfd68b03adb07d624d58f4335f42dcc5145830ea4f3935bc55a6874df174447fa83a9acc6bfea4c2de3a6d0932c6c722d9441a41fd7d91bd8fb332caef22a291199bedcc73d0892d1c8ccddef2ded6cb950628b4985bb1218f718d9ae403ec90926bcabedc5b4b87a1aacd122de363bc2d6c4de9b48ac9a24acd078f428e3e7366c634adc35223f6d964c3ac5c97246acc6ce6ef31e5e63af7f8cb164dde42f21297ac992e3e5b29478b64e78c6146443bd1dd604a6466890db4d2f0c52a094b45ce0715a288ab7251e7b)
(pk 9 30 0x371ed2f19eae9b1efb2996310fc83559a25ef13877038cd1e8272191b20175b1dd341dd0b3d8f245679411df06c23e49d0eec2f2116e24b418b526a83e58564d9cce4a99ab5dd64c3b90b9308b0bdfe83833c948b5da7a8d1091845a3a83ae31860c9064b26ce420b7e5df5936c49d2d3b669a6ded22f22da4b1a0ab98c0d8fb31e59c1af569af37faecb655ed9e4b43487443bec2f250ee76f9271ab78a4f603bddfeb1bc51156d248aceab67b999ed66d10a505bbd8ce625f4ed33bd4628e8f7bca3d8ee13910c64b93d57d0b45b98a6f89caa86ad16e4c3bb1c5aeff33b06926f016aedb3388e234bc23badfb0e88db3f31f8510136c038324ed61f1297d8d223d449bd36330946c61488cfcc3ed311db12e4cb0087548b4c2c86c6846d8972b769348bf4be56669804e41b367599c9748a24acc86144e5ab0637ffe398cf79e30acbe83335533cdce10cb969bdc285ef1399d32597d60d35503a28acc2ffd1e7))
(br 114
(pk 8 29 0x6c95fe0691198ca026d118fde6cb4787dc216c7aca23250d2b850696916b2f58b656642431fa248fe119a900d247a1b251686b84a4f62ac718cb5b32921a835b82897e3adc90931dfaccc2434da2eb7077a832e415bda24d67e428e9331b280ef0b1eb641e41eb93d0d98cabd0d225b5ebd455f4513082c3aa3c02b70dc90b4f62a02ada256a2dec1de34abe9845b9b328143b1e2a3dab37649e0b400ad2672d659946b18752128b8bec58cca2c18f6890502c87782b1c4f630596c8fc3edadb31ee48890a7a5662a37e7)
(pk 9 28 0x92b65c82c023eb49b2db31d7bcf31258ef0eeae0e55f66c720fbda4c3f0a1fc60ef9e93c72c744f92b3764c634f2158d760c63bc74acd2f1457ad428b980fa25210db6a4239487c4f31de915b2dda9760b23ab641fec81fbd0a2f45f5b916c48522faed18648c2342d0f99c14ed077b9ad443a28c50f214ef9088ef79da1ab6070ea0948f4c2ca1e87a796531c5617a831450c6642afa1dc348aa49cdb0516d9db155cd44aca2db6c28f4db63308b4020b579486d6e058f793cc8a171c8bc200fbd049e07aae8af245670a3e4119bc83aa49c1a1f731cc57c61f051ea3d223332b8435ef31c1923213cecb52749435a2527b03d32f1ccbabcdf5b27a5e7699514513380f8ca8337d079da23617ada655e612d1a51e73159987c83d0ef45bb02d5b93dec9e477066d45bdf5876c50e81d8e732915e4950ad1c09449720ef6107e445b976ac99553bebb06d08f50466f357dfee4c893e88474afb384be8ac862d7674587707c7a4b2db0ee2d2ccdf097de3bd14accddeeca5e5cb7b0778a2d66b2677cce4335a2c1f381de2b9c66fd08b0bde6bb03f143b99d85f3541ad44b9145e55f4e63d1841c5b5545be4c76a11f52f37)))
(br 171
(pk 8 24 0x5257411fb93758f6a38594f955db0d9557eccf348cb5e5d98b8419713f038ca032bb1dc42d471eeca850c18d7864948ef70d7c422b8c8f80b32a17550086c9d0b22cd5f6c40f0591ec07abda621c5671f40588e85b6b87b3f51c2cb932aa21af89446ce678f8aea3a18bbcfc715d8cf48999045879c4ad30d844858ea38fa34a4947e3fe338745a5c832ed15b7b38cbce2c2e4cc67a073939deaf15ca48532af308f9cce32419f34e6d95d1eff639b6c7cf793999f4445038cbc88ed1058b60b03e3a5eaf70976a721688181435cb6688e8f5e40fc41d926ce3ce182013ee8f6fa82d89855f51dc22387dd61655ef20d9f8f78c0c9699cae1d55e2387d48c641a442c994c6b79263b507dfb0594a5214350a7e7674c0b1e219ef3c9e13d8e073995)
(br 157
(pk 6 20 0x7fc37af78b32c4a436af84473435789e6a0efe45b270771544abe9f2c5c22357bfd7642bd0e9f4f221b09eb9cf3a212f39952282f786b84d15b49157919)
(br 213
(pk 8 22 0xe102ea8a9c7c0682af8fc57f457290f8ddce2cc541c3b886fddb075a8162adb272c43125f2af4f827b7d3edb554279c3eee75789c29278dc542cfdfd95ee3b63998624d4db10ebfc83bcfde86ef2ce2f7ac2b1d2b83bcec69f6d9ccce739be883ba3cd5b67b93cce10ed8fd471293c0c0b251f03f27cbce3fabd551ff13a0ac63d71398058ee17b95e3e8613cae7816e13de3e13ed99eae8202a51fbde491f6719465e1ff4f9b6654fbfc891f5bbdee14971013e6293ef78f197ee658fb9d699b724196e92bd57a3ccc0bccf3f10c9d5eadcb7c25269808a3e30b149ab9fde824f149519)
(pk 9 32 0x462199ee1af1fc9357646d725cc3f2d2bdacc5a2cd5f155db9c74db2b451bb9310fdc4a2301155a71f4cfd1138f739a1f94f885c98fa37d85762cc2357b86f55f193794fb4788e227bb21b39b3c2d3e1f57c5adb2dfe8c7246e5dfe8fa43fe3c88754528c995557c84f4ff30b6c2db3dc4694787e8e0d8b2f28603cbbd38fa538083f762a3512e39bbc545a4b27379af36dcee3fa3873c160115bc90c7d30a9ce3cfa27ec56be9f190b51ce637630d1f5fb21355399de4ae3f00927f44e0cf396225339cc6e8f538178fb5e008979c8c0b7390c3f2189e8e3291f084a4f213850c5674fd228f0093a9c2e7048d4a8ce9304af1fb85fe277e812230338464c93fe3ec528e51ebc0b5ea5318ca45042780d83677ebde457963f7108248a03b61fcf888f70ee654a05818067e6a1fe59d62757077159d438228e1667ff8084eeb7380d043bfec275a5ce572d3d63f7e897dc82326782da9eef27301db23c4ee2cf399958e6a415c9507732efdb440bdfee1089acf9fa8f63a8ecb154f9b6d357018067b1f31))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1.result
