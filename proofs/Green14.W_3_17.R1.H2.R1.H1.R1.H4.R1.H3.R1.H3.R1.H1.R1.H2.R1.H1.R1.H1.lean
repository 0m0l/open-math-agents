import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1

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

private def cellTable : Nat := 0x1000ad8000c40003a00225000a23d2f440005e00014799e53cef21ea78cf5bc5000ef3c2f040008e0004c779dd3beee4003ea00205001038000e9d875cecbad0001e3aaea1da74cedba5000453a2e84001d8e7b9c7b1cd8001e40010ce5b95000cb392e44002b8e3b8c731c580027c0037e0006900086382e01c26fce1b7d0006637ade400112000730003b372dc1ba6de001406d9b58005b1b46ccddb64711b180032c0034e0007b001058000e1ac6ae000626a9a9800789a869e001c6699a535ad21ae68cd7b45000a5800351a067cd0b3d0007b8002d99c66e001670005c8006dc000a8cbb2d0008c32aca19864cccb246699133ac81b063e00159000428006b98c62cc6b15000758002598861e0015661985312c24002d6001b1000dc302c040036a00067001088007e17c5ee001d85e9792fabc17e5dcbfaec60975800614002c4b9ae45d171306b84001e20008e5b96d8002c96c5ae00181000f08007dc000060021f0010d2cab216658e002185896180008c00034afabc5815d800834003f4adab4571592ceac4003b8abaac5a1558002615454e0009c549512d2a816a53e000af000c929aa64001ca000c652949296a414e51cb7a8c639458006940031ca1a85000708006f40039a001d04f93d8007513c4ec9fa74501392829c4001be001764d93526e9a4002f2000a84c9318006440029c97a5c4c12d8004d400376001e9000218000f92849e001f249925252924000e091a444a921256904002fc8fa3d000c58004fc003920006c469192368c11c45c8ea2c4b1152668a40013600170449118005e91043e000da4390d8002c4003b60005b000148000790841e00202419052128210a40e001d640901800174003a47f9fc400fd8001f4000ca00051000221f27c0fa3dc7d9ec3f0f52167a40032a0019c3c8f11e67810c3be0014d000d58004c0ec3ac769d5000cf800608e839c749cd00085800290e438e001470005a1c2700e237c729bc3b8dd2266e14436e000bd0003f80072c000b06b9ac360d58003ec003ca001eb000241a26840042e00024338cd8000840000065994330c98008ac0044c6398c320c580084c0002c6198500008800030c02fc6097c310bd80083c000545d975000161725c0bc2de000410001b16a5a0b62cc67964348b11a6580d42bc6c95d0006480066400380559542b0a915a54400292000e2298a5800348a428c53945000af80029c000be001f10010013a4e4003f84d934278998007b4003844b92c2609513e4a40021c4992428091800374002d04791c2408d142464002ea00187000d08001ac0039c4390c220851124208a20e000ab000a910240400286000a01f87d0fe3e0821ee001b3000418007bc000643b8ed000270ea3a40006a002090000c80002400444378dc1c06d8008b400450358d41b0690e23407219c398cc1e0658007106418c3c8c5000510c23040012a000e81785d0be2e400352000fc168598002e85815e000c4158550b62a07a14c458a5000c68001bc000e82789d0004909a2605012e000c2128498005bc003342388d000be08a2204810e0011700092800184000a41f87c1003d0821e4001181d875000b90721c4001a2000910004006a1a0360ce001390007f062180320bc1b85c1082d8003cc0026c158550007305214400182000f5000258007fc0044200026088210461002407e00215000f303a0e4000ac0d834078198006881805c1282d0005602a0a02604c138250005f8003e4002200781c0400d8006b4001dc05815000b08006200801c0480c030050220202c00c2880436801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x230020100000000000000000000000000000000, 0x49601e00000000000000000000000000000000) ∧
    ClosedState 279 (0x230080100000000000000000000000000000000, 0x49621e00000000000000000000000000000000) ∧
    ClosedState 279 (0x230100100000000000000000000000000000000, 0x496a1e00000000000000000000000000000000) ∧
    ClosedState 279 (0x230010100000000000000000000000000000000, 0x497a1e00000000000000000000000000000000) :=
⟨(br 162
(br 156
(br 139
(br 115
(pk 8 32 0x754b934c8329ea9ce6ea9abe5e70f4691fb6348d3797b1f79daba1e72e2a8d3d7550a8be535050d44fb58ceb19ccec7867ed6591cea3da3acb4575186da92e1d28d6ed69ec777533b0c0e656a4750be5f76f4992ea3439cc1bdabb05269aac6b797fc6592da1df673b0b0d0f038e9cdd4159a8691de771d591eab5969dadec30391f44748f7396fbef3a6ae323b09346bedd7dc04e3ed9ec3ec25ba323dcdf2e3eb11e0ad197f1e5ad6a81de743b1c74ceb1badd583df6b2cc9ce0d45e472cad463937a6db2db9cd650f785e348f1ef3bece6f6396e449b7cebe3611cfdebc1917e363c3d7148e937cb0963eb0f84df6593f)
(pk 9 32 0x2d75c071d39d46d943c060a4539055f2c964fc795e3d9a60af9b25ed70e8d039df396b1247f6c2fc20bc6b8f0c8e27914e6845453e7ddc27c175f612cb5c8e2a076aac6b55dd9b250e578697fee3f1247be34d52672cc9d69a122334f5c9ae31fac85ed9a78415430341243b69f1cfaa056d8359c464fa6f21a8a8c8a5f6a9785bcd27c8e1d172fce76a8bd3c0a8b35c363d46a3422dcbe3da79647743b96afcf1375ce722aeb2778deb2c8e721aafb51c8ca173b630f6745f86071ec7b2cb256fac6b527ce91d44b76aa6b3064af0df727c14be673df8ed91c65a137296e729e72c6688f6f7090eea9341c596627dab0ce5ad454c4939df332a1c0ea3cf11b089e3872657457b65355d4df33d8695feede47f6c5e0571b596f249a2f0d193596e776a8b71f6b9bcbbe6b941544ce732dc65d22d56c9d1cc387b6bc783b1e94e1c464f9c9cefb5192ce3afa112d3cd9c313ecc2f333939d4635a7c9eba258ff0f794aafa1f5180b08893e7))
(br 135
(br 154
(pk 8 28 0xd92b157017bdbcac6471e47b5d7ed694f6a2dd3a85bf5bc5ff1b5455cbca17b19ddc790bdab9e6ba85eeab33ad56309a2d3c4da72eb8cce1390dd5927b091fabc332349964f6d6abca74f521ed4864676c8ec036fc1689adaba1ef94d5c54ed564d977b0ce4865f3424bb9c7bd12f1efac78f76fbacf28f8ef8f2b048f6b20bc3ed304c3efb9a3dd1a947d15339c56878eeeb508278d26293f26f0140b2ae2f63b4aed938a98eeb1aadd61f7d93dece565a4dc6091f9659c4747dab1)
(br 98
(pk 8 23 0x3a47978c64bf42ccceef2fc66039a1d517537fdf613be6fcb2fb1793ed8a177dd48cbf57bfdb21e9656e3d9afde3e0d5beb519294d1793e67218383f2539c76b45bac7e7285363d8e4707b6cffaa6f61ec47636650f503797fc63dda869232b1eca4bf5bce75916e491ecccb193c7d789be563abc1f7b4f542b7b5327639ec650b535391d6a7595b1dd5f69eb24c8237f94462fcf2f7a8555a478f047fd6fe3fedacb8c3dfded495ff6b5639ff659ce23958d0354834acaf63c7c3cff159f6cf261185fbdffa785f919463a9ec79fb1)
(pk 9 31 0x3d8fbce0de526911ade6b6b40e295f93c4a3bf5ccec95bdad77c46726bdde859e3d87d9ef3848df599e44fff7b4f5f29a90c96a111813ae313f46a6b928c74cd77227dbc5bd189f6a328b578d65608d8c783409d71f9cfcdb20ca9dc62519f615b2eb3db2071feb9d13dc63f25988adf36c99d98233da91f9651627eb998eeaf6ca3fdcb502a4f4bbda3d6c06b503bbd891e4604a192cffd90575cd77247b24c82a56119fa2c7e688d5ec25095d6ff21a8a9592a5e506f613bd2ce75a846566745a78c51fe735e844fb67bdbcf2ac9741eb302ac74f23d98bbdeb198252c5aa75f273047de51998888a1534a29d913cfc56741ed16b7d7d41e8d4960e8f51677df29745bd92c7b664f48ce3b79ae7775a914d8c52d7b51895abfec623c95723fbeb74619f78eb92f)))
(br 127
(pk 7 18 0x16e06fb643f193d26622d5cfcea76bffbdc5bad45cd698915cb37eff27bdd6cbf7b269cdad3597cf606f60f2697f235eb56b87c9a2e3fd91915b0396bcb172ebdc4b2517ec426a743be63f57e787d886ade12adb97c61dc8c03eb325e7bba4cf38e7c893cd6be0f8c73c9e649a7ed9188c47cbe45a761191073c8c32e312f80d346a531f8cbe625873647b1aa7af2b)
(br 181
(pk 6 21 0x322a30a668159a96f29644f948f90fc88fa3de5649756cb2c8a6afa1cd5e58a468a4c9f24bf3e79369ce584cd86d9)
(br 185
(pk 5 25 0x6ade67d09f3348ef396ea327d8b663c7ee34989e465f18839cc3edb964e586c24b)
(br 123
(pk 7 23 0x27ad41fe58ca68ee3a25438fc7b237bd97936df57bbe072dce5db2dc39349e9f01ede878c9a2747b58ddece72c3e0775ad45e3c1ffb0355b590fc0d3f4f7da576dcce1965bb22a31250f4391b12698b8d468b7d965d4350f4217a5897f3)
(br 115
(br 179
(pk 9 28 0xb50bbcaf3be5561aade3f3928d6f2b957f17fff2396a469ac1e3ca46159d5b8e595d9f1de650e0d56a477f99cd60e1ec47dff703a50c3f79ace5a3bd877be02bde44a1b7ce4a6581cb74ddf4738146abd6f59f11cde029dc5ed938eadf5191bd5e661f028e87db277b72df2338e33bca232dd3a50f4de9a6b03b1d3e3da784921ccbe45f89ea37a9dd5ab84cc9cd4633a776f0a3dd5864ed639455b9cd46a64b994fb7d0345fbdb380d56c735a796fb7c7b51adf7796f9ad795f4f6741acc43e5ce6eb1f84d4ef95bea29aabc7a2fc39b3bdfce5463aaf4d56fff8f62f190abd87d820727d7d4ae665b8f7f246f3535bedca3f60f7b8eeef07c5ce6a339e59a6f721e5c3e24887ef1a6b396f64f46a194d59846f7c8947ce4b86ee50e636ac7b39ff9fe8787cd64f5bc7e7b031d4ca6a9f0c99a1c9f3a0e8d2f21c5ec93593c9db4cdf2db)
(pk 8 25 0x1f03bd6c3e33987eace5818e755c9e43de71521c283e08ffda83ff65169a4d428fac95bc54ce387c14d25fe48712542a21f27be5b72c918b51fa70e58bbef6e72a302b83fc6f95a9cd3523a5c2738b423970e94ce5df9a4d2782c7d03b4d4b87c442a74e64eb0b928d5d2e64fd5e524d63aa295c8edfa8a84d63a734b27132dde1393ca25e508ae9876ee3ceabe45bc80af6608f6bc353731e43504466d47323adca21902d4217e0a572dc3a223f030c8e8386668f6637ad83d4f1d4383506fdb8d))
(pk 7 28 0xc8bce9a9cdcb51218be3d3d35b0780cdfb22eae49da7d6f6c776dc8cf3ac96f3ac358c2de74b7c7db12b6eff25b234e67a7ff34ade47f9d45f65919719d39b07b7280c96d91dd35ec23d516e693e5f6aa78c330def07e106ddc32798f27d464b21a68378bdcb7cdf6730534b0fadca3b8f2032fdaac24f0878f72596ab6e46c3c721ed55ea1))))))))
(br 166
(br 139
(br 163
(pk 6 16 0x640da265a73d92c0a0d178fe44cd2c222f5dc128767a5df67e3d93d428b7d9e40dcf2f57e7bef06f53aa1eadee1d0ef79ceefadf519c81c1247af)
(br 165
(pk 8 29 0x5f6d2b8a9acfbbe723f1d06abf5bed56b583c7758c5fd39c823849be8c9becb238f31609cb87bb62fc881c3d8def1ccbfcf0cac7cb0cbd60dec8a57ea2f97ec89cb0fa471efe7564ad125f37396cef644ab84d357da9cca11608c8c7aa69f6b7eac8b1a977b1cdc8f67f77fdc7b4b97c0e726b1efac24318bb785feae877d8bf47612d924d6611923b07b64e3b8593adeeb17995cc7ba72dcb6e47e3dcb8c41c3bf5ff)
(pk 9 37 0x124c5ababeb64ea15be46f1eb2295dec1e5cdcee5b0d6f0347abf09756ce1adcb1561a8f1db5dc57ca5cab318284fadf8b398c651d5adfc79509f696f2bbe72c32fc4b1a641a77186344cc8f5874c8f9d0eb22db222acc6d8c7223f8639962213e3d125e764b057c3b9ef6971a9a8c48aad2e8b2ab422c34d5e3783b321db1acb1a989f0d7b4b1998b0cab81d9e79322c12f6b8b91c4fa784c35f9d647c398753132d2bb8aafab183e64c47b2a639c982b5c5d6585682ff20de0bcbbca18b223e872fc5ef9510ad4bd18b6c3176448aa2873967ac7160fb05262fe2c17fb6a856ac673b08925b9ca5779464691c1a26eb069dcb65face38b716975bc0ab05ed26a35f8be631929f0ad723f501d993f3041abf57d23793c156fb5cab975bc777584fdc9a5be05ce78e9f1f96f6d423f8ab15f39e79d97f3cec8d8cc8b93ce276bfe457466c27918e6688de4caa2bf17ad83ba8e5998703ebf132cb7df72758cd6eb752db98bf0587397841917fb13e5ec7fc3a2d22bf39891615e84c7546c8b3d4a8b509975ba866ad6f25bdca24b1b4e2583a357efbef)))
(br 135
(br 167
(pk 6 17 0xc48cabade0f4c92ff25be8e5918d39cb2ae09eb0ee097cc4a0a7e3a02afd46b1946471f06a5489a985d83ffc0ae4a75bd2c0b9186f29cb2d3608bce474d4c9635e5)
(br 203
(pk 9 37 0xc86331ab1e47f048bdcfbbe4f970fb3cb232f655beebea8c7e088d122eb0ee090351e8bc3ef98fe3a5f188518c0f86a31a1c310d6ad691663d9281de3798e66b2a4d5aff6a6339ec3a45e46f2c8cc5ec609ec45de37891758ff4f67aa0b8a9874caad46f97b8fd9e0de244a6df19ea5940fb10bbabbd9ed6be47e1aebb2cafa8e3fd994bbc4a3c9a991bcba075beeb1ef3d2c5218f7cbe9a1f58cba255186ab2d6cb7d1c65f2974392c5fcf778a9898f7e509ef6b7d5f4b1ac9373c54ddf4e77cb225dbee455b305fcb5e8ab42ec1132d0ef397c8ed5c633dead482e31aafa94ee4ab6b051975a5ede05c637b349efe9da1d829357d122c1ea30767206f3f19758a796291a132392c0edd613258f87f4e461d05be853c351d2de4aa47979cf6b65d778a9815433b2da763c93c63d69de7bea3d8b8d6f7c392e3e75b5751af4e583c7e7b089ac2fb635c3f2c41e32a912546129f9dfa64308a889e0ef9974121f5e8ee3a8779f3ccf0499e262f4ba850e77c2ad894f62a68de1ac7ab67fd70f76daad6b3dd6ef06a97b81c536f3291de57cc963faf)
(pk 8 25 0x4fcf33d4acb518c7ae5b887e291ac6ea1aeb4d55658c5c1bcd74d556eb75b783e1a0de3f752dfcba713ffc13c5c0de1a86677f63118837ac69dfd99f09e1bdbf6ad613beea2fd69fff301bd3d7c07d8b0a92fe78a48cc26c9fef5c2a47fcd517278c75a67a93322a697d84e8ab17099148eb1be4d6a77594e29fbd775b79deb7c386217521f53b0788c4fd729f3c8aabe59576f778f2454ecc1b65fd2ecf2c99e46d51fca9135333f5c6ba7e0f29f97f6ea06acf23baac6590ba763eff4b7b1cb757b759a9abe9adf35bd6f8ee5ba8c7eff03d79f6679faac64343e4775537f60f58c1bc9dbdabcb7518eb5be5)))
(br 163
(pk 9 30 0x1ab19594a2c2ad3fed89ad4548ac86116445e8b7b33d2c2b5bfaa3b8357d462847f39fb33516f2bdd71ee16bc510a1203827ca3d811afcc9ec07524b7947bdb851af5d9fe7034a5ae667b0b0e0fe1c5e0f635b7278ad7e6def5463f1b7129956fef28fc5e59391dc96bf04d7b5c2be6055f67f583d8146edc059cea4b5cca292f06af89ed7f6af0385fe763845450f844ec3bd3987ef5dee15a245636b4c49eb7aac1a657b1ef3cb78c7bebca130ebb9c46f67958cfaf4bbdfca2794faf162cd1864fce80d76e3a35abd87d508352397556772f93cc39e0766496a30284f518abc741bcab866c6154bb22236dc567b7529d4f2c3fbbc159967846152ca896f34e5ba4415c9d929d96544fe4d33ec4bd77b5b9118e387f63a59857c32297630726a5e53aacbe1211bdedde74a335a5cbf09eb8a7090b36914b098b39e19ef06a2feacd73a628b3da909763328bfa9b735802e88f62b6b622fe1174960ae45f67979b7248142a24cd1ece7613a342c854bc265ea5d92c10545a91839ec77274edae3a2b61f546e2b27bcdba185ebe17ae8b7d88aeac9705322eb90d7b777a8dae5939cbe2f2eb32684833ec462a4127ffb1f)
(br 165
(pk 3 4 0x16f077d99e7e7b)
(br 167
(pk 9 36 0x626c9d6592723ec88bc59b7cca1ec7dce310949a5dad7941bd83c620e3d189288e777c88c7e5b07c62150e432f8cf07827ce3feb2aede1f82a58f20fe38c56ccc756f25b54ca252f8b8ab638625c4aeb62e5a1fbc12adec93fa78770a98acd01f624fab5092f3c2deab877a31705ed222afaad63bca592588c7143eb7df215ab2d88eeef96542452383dab60f7b0f62ee651a4cb2734bb079ec8e1d89ac7e5d394ebf01c4753955a648884ea51573fb12f8f70e4bde8a73be443a0b3462fb53bca65399531e47b336a9ce4b3293de5c70c6ded4d8583ffca33987f3cb6476160f27ade265b5743be59fd611e9dd6f2bbd83d9e23619f992f5840e5b092ee3f08a2b8f7350e0779c08bdaee3bacfa6f6e503a572dd355f48edbdb2d8f715c2588afa5bb1d7ec1e3ad53993c0ea1ef0076c449218e561795a98cb07bae5733ad4e3bc99670c623a877d8f65e9a4b7cde5cf032c5645e652791bca766548bbd5f5c8d)
(pk 8 31 0x14b04e708dae17539eeb1dcce3219c2291f3583a59214c753b5dc8735fab13cd6a235cb19f221209f0d52df47739c93995cb43f3d4684528a150e5eacdef07964414be690a89425a6eff38614fd71375d7a2535f56a9645cb79c7739ade5e27a9c5ff9cfe3597c0b45997a6a97ac84f048d27de77f81d74e5b5da63f8bcccdf965de6b0539876dc2dc2ea7093be09d72cdb))))))
(br 181
(br 111
(pk 9 31 0x16f804f79c772079ec67d7706f6445d4fbe8761f49e5e46f61bbc32dca1f21f9ccc3f855f22e43be394fa6690cb977a69ddc1bc66f60fa6978670cc76a60cfe9f79d8f6eb1dbecb2d9610fc2f20b4b9471f5d4be7b3ac2434d7742ef717f77238b3fefb27866691db4c59c89a67bd17f83f7af91961859dd66de4ffa704f5f49e61dca3a6e8be6a8707767c89ba1dafb2e9a078972cb75a6a25ecd48e6eb29dfa7278c935c339f66078b23be446321e386537bfd211bd864b195bf8eed977d4e0ae9bbcc8ac987ee5397eb7f237837bce03193b09ffa4e4696f9e7054394f340b8ecf0ca5ac8dd7ff9f221f01d370c9e1225f22c73a9bcdfb4c49193729dd926b0eee4c884ccf91bc1bd87d1ed98f7d59e6e51dbd0384f557ef9cf789a770e3c121a03acb085d3e72c073be08a7a765d12b5a5d4c2afc5f957038eefb0960fdd0268c962f7bfde778b36fa7054efb3538eed699464a7d38f183d3c2a8f03025cb873bc13343757e1d8fef93e593f9d49a0ad3a2c9f37f1efb29cfc5222ff64efa3258ef43c7d5939ba9e2781e5c35c83b1e66c2652f2d)
(br 116
(pk 7 28 0x1f87e9627c24d4d463ba8b4cb2871ece8fe5e8cf03af7757c5e4b09f07ff0bf7b4bfca684f2f04fb9f22f23c787de7cd1d6ab747719f37e4fa9d468f18cfcd53f968df85a0fb25143b7d7d92c0ea104ae8dd09f387e1703978e968a4283795702c3b743b7753a8cf65aec8223adf8163d7a218ea7c2da21d3fbceccb567b75ccb5721d8301f96c3)
(br 106
(pk 8 37 0x23ca4b2afab7a8d06eb39c77614f8ebdc2eb5cf50b07af45f7b20fecf2a0ca4771a27d5701e871fc23cee7bfcce03ce7e7239cb18c8e21bfc3545bca6f616b71c23fbede583d9ebbde67afe4e98737e11e1ecf88f4b86bff5583c8f42639e4174f0c67e0a278bf2e9fbfc148e5de3d4583e680d4fcf3da8a8c8e5f5aa1dfe8f520a55f53c2e3bb556a8fcf4b95772c63517f91c141c278ab09fc4deff39683e5d2fb093d456a508fe740eff72099cee585c7f0fe747b5d778fc8f870541b5a0714f9d983544d2f3dcb0501ed6a8cccf655c3782e3f395a83782def1350ec83b346c83c1e45862f942347f19e458650b1d9117323e70383af79e5921ffc9a7fe912e3b9d79414e6c357d7d9990dfe4701e7a41ce5dec75093d0e525ddd)
(pk 9 35 0x638a57db2f981de72ee0ff3cc70719fbed907e9d07342474070b47c835f278eb318e7b39acfa4cf025774c638b57c75c85a0734fd27905554d9e3c9a6efbd8197a66f4bbfcb3cef491da3c863c998518e5a520ad6b3de9a1024e6e5813e901e63d085ae5e7870661cbed68120507f380f508eb3c3a67e9279e7169bf2781c06cfbd2f5cb50f7c2d19f0261dcee91e4f63b0b654287c32845df694d929da7a5fd8e65510f96b79418eee59a42708b3c063a7a42d3cd06d527967ccc7bdc7e18c5ca1b7f512859cd0cde8ba9a3f4fb649b913eca45d4f839e9c25ea0fcec30ab8ee1a3acf6cd09480f7a5e76137f0e4797cf30d43cc3b23f1769cc7522fd08bfdd1e79aa16e8abec67c036fd864f645cf7879fbe2d43adf2e9e90916f82d167ba4b4d0b4f22a9da8dfac97c09f4baa85f60ed1279915075ee3f18cb2ef45d15213cb5e761723ce72169d0f9cddf449eb7e3c9f41b227f))))
(br 186
(br 111
(br 179
(pk 8 27 0x6a7ce8f6df9ac0e72ccf372c26a713e8e8b398c8bd9e6431c8a8f77ad6a9dcb039fe7ff28771c31d4e759a78e70fa036e51e6b705b6f0def8eeaf12e33bccfe72cc87fa2191a13f269772d4f824baae26b262619c8927f272c07826649f33e01d81ee296f132ae09b3a2ccb791fc6387022248d7c8cfbbca3cb3e407c3c1360f941a0ae59925d567f3e64c671955b72be4c6f60ce340a637b5bf9c91bc07aadcb03be5923f8fb10358a1e039953be43bf2cab87cca33eab06c3822865fc30c8a733e7bc11cc3864113dc39ff2649b3b24061387d88079cd9496311a191ed8e4415018350fb3d9177ce60af95bdcb3295739438364cbc798a2c45ef68ec0a339d01e7347d64464468f82faa6ab95e653e27cc50e1a03c5f87e9)
(pk 8 32 0xab9d93edd25f960ad1f2f8c87772d278208978593983b22e13539689102565df00f4708eef3ccb6bc2fc64b7fd1672730c1153904a9cb5fe96438159412bd613fd89ff262cb5864e8c65be2c349e799cb0ec3a4dd6245b22e7f8cc5cbc95a1a8b1f0c11abf099656f7782a5c8e3ba7c164e594987c9f26f17730bf592ae3aef2f87c64971db7a4d561a4f9e657b9a2dc835913cc26ef4bf4874c46b3967bd7a9c121aab2fb2272c14c87f6b1dff6b4b75f93c4892eab1700f1f4593e0bbccf747afa15ee7fcf63db14de2f458e93e4f3cc3e1cd796f941301ef99cb3a7a7be7a53d4eddcf0f655c656f3ac3f351717e7706e0bca17f2ce5e781425df3991db72c9c918f6056bda4cb2ef9c81e319e6324fd186434be5931eac9f7784c8ea7c3))
(pk 9 33 0x1af674cde91e413339571d18d88478d49a1e8362147b1d3fbe647a7877220ef1ee657be4c8af90ecca40ec2591181e26a4775be40ebbb08ee0a03d8b3ccc4673f70b4c89fde9d920c2ac893e972ae73316c964463e19103c9f0398fa4a45c16b3294500fdd0ee77dad46742f078f2291c0d7b876e8df73ebccf94ccfc7612bcceeb6123fb92ccf4f332bd9ebe51b98c45c6246722e84727dcb0c7059e71e3a2f5192f4e03c29f96a7dca71f624b1185cbe314f22968afa22f27dcf99c3e4f219c9988c2e452597c8e7f19ec8e63db3cb7399ca8c221f8f2f52c87c72bf099864fedd18fb88c3bb3e909e1adf5df51af9e6d957b225d79506627a43aaf2292cbed93f84df31e6b39b9641e7d0f787b0c7be7b4573293c05a84cd0e453b1e076ebdcbe6eecad5870c1216b96578b4fe08e78abd18ca5e2966b52291d0e2bcb59e0e29f98e75ab92f85a9e16a588dba2fcbe2e7302e5a4f848b21de5ecb0c94579acbec20d3a1f2ca84cdb2e5c1edcf719bd27357d795464b0fabcbe8f2fff))
(pk 9 28 0x79c3f5b1fd897c092b2787f861582b3438a4b71fee3133b1cba66d97cd0f0623d8a0db252b5e59064fedc19b563cbf328507fe53dade3fa769f7cd56f90ab7457c7bccb2fb6cbdca2b505525a00f5d007c79485bfe3f3bc2977f0723fcef9b317f22ef9de53b2af01cacf488f7cc6a5d77f3bd741bcf6a1612781e9ae5abc160c1f2c615a591dd7a05688c7d49ed83c69df1eb513e2e0f4ac11c88b42b295f987ce5af2c79d79cf3c31a5c342e0789d6eb78d4fca2dc37aea6a2871ec464fa7a175dcee33c7147379627dce3cb202777f153d3bcb642b4e43d8d1943b1c7fc880be93980f5e87aa39704fbe77eea7fe1909f0aa219155f9e9e5bce7331c5c4f8378387c5bb535e9e6127a434b2093f191665b824ac198ab4fd2595e8fe95d46798fcb76cb1ce7085bd9f796897093e60f5e6c9c9e3c3ff49c872ade95afb7a5e779b5709a4e9c091fa9ddf01e65779df1ec2bd15e789a137b0fa3c93a2b844d60bf2c7b0951393cc7e5b8f656cf015a66ffde63cbf678ad4f8e9f6cc8edc39a7c467d9fe7984bbd56976dc8ed7aaf6ca95bc23173accdec52e47bb6338f1ecac093db3de57594a3cdb9fd385a8fdf457848ae0c58ebd6d0fcb254b)))))
(br 134
(br 171
(br 155
(pk 9 34 0x14934891f91dc6696bd06b8faa8c678b4f556a71935c17122c71a0217cd04f276c8a178387e8e2f99b6dd88ec7f5dadf190097c8e5b80c8645638da218bf8c34e29d75c06d85e8e0cf8bcfedf63b0d105f6d769363cdef8b61a07a2ea1391dbcc3ba60bf8ccc945b2f33b0e7817fb53c6d09c6476cf4d2d81b4cf322a8779368ebdf1784ca54a2b2290c0122a7d1b79265f51051997bab3c8a47128fe037b13c5e3f87f453796e43638ce848a1f81942f30a3c674956f6fc2f0fe9be1323b4f56af947bed569a7576b78cadf518705e66d943c1406741d2d74f0390d84cf27af81acdc76c1d2fed91cdfb4dfa7bf985f0e6b891260e45278bc8927a9c7ee9155300b5c4935b244265088281c06fd513a718fcbf34d2bd2dc34f1db4f601513a4a00dd826d0d28280cef7c24c6834bce8e54ae457984a07ea43a3e1986793ec50aee9e5bb1d9205a2ea49d0e25698027e1fdbe9acc2fa7b5a3fbb227f4a13fb3c0e069236c2dd9dbca13c942d3b7)
(br 139
(pk 9 37 0x5ea491dadf1b7eb4dfea521a84a4ba13bec72aad263f956718d2938cbca34213f512a7a0d49cd0bca47f5244a5d4196f68774cfcf3408b63fbf53d34adf69a690dac7e3e1fc3a5b0b443e93324d035d8036a3ec8b35d48fe6b3af5322df335aaed91c8bc6b538cc8742a6b3d0249c863caee1c4d1f1faf819b7342a2f508970c3f5b1fd4e4f21eee17d12594454b7619f32509d565d0f9bec1bfc8e43cd36dbeb55e97d9be436693be1d5135c023bbe6efe7b1dded92281c699c8e0fb1e69ae536a0e94e187794bc0fcd3243818025dd30740599c7860a3080464d4c06f28ee5b9ad4586349327b8aa77cccdd6df4018f21fecb74d409d0e90ef7c2649cc28661855591dadfb60ea925074143d9a1d2f55a4c4a0340b0e862440db2eedf449e66de32db58141cda8ed42d31b1c70eab53a04f3750d748b3d6ddf1e5a2873a45b79f2f2f7ecb73382ff2cd509df324dfd053f7d22c271b1bc5e873ccfe5b6fad977c7f47a2dae50fc1b0f767479af)
(br 165
(pk 6 27 0x8de2fea32f91f94e7f4d14e7f6b9537bf4b77638edeb4f9e3f7d021aef698da1f697661752ffbe3afddb8f22b17607211284512a72f915de9bce763bf5f232eabd17adf9542cf)
(br 133
(pk 7 27 0x9b442f3329966b28c48eb5ac72f25bbf1a8925dd6e3576779c6cc5e9bd461c2fea1909201638bc05b796bb4cb77ce818eacd0f348bc3a2a139ac225bbe607019dc938e3870d431ad4e81019e77a2dd1cc74dda43d5db1299c6d42b529)
(pk 9 36 0x1d1490f979ac8ec02abd75ddb43da6a17e99ebbdf36de96e032281d84bef28db1c5629d84f69300a2f8dfe4769a846d565b30ad8062467d7725b6ba84ea1108d35dad8e19bd0daf9140e0302f05708911abd12e791415fe472b0956e01f78a7f28ad4f0bb01a24d235429fb743806bd915ae5e46f4991d4fc6db97c7b8904ca447b15cdf36cde7994f6f2dd563201d9d44978c844939b50c3b46b7f0c9ca0dead75bcc2b703a0689b4fed975762536adfb749bed5601ddbe37fbca9be8947aac336f6b9748f0e02068acbef489b7da6a14d661933cf2b5331bcaccc96eac76db50c3762448e5b8057acf056fa73844cac7778024da2bb2f6ca8468bafd77af45ebb36fd76976436f21349b5aef23a1e5f0512a8994e724eeac71903974693f8bd356b0e05f8477cf3c9269a0091d92dc50d0fb1c9fb4bf558542759f5a91cb72faf59c18bb8c2d700a78bf065e3ba8dbe879c737f9e5f942062792ade01b5b64147f5d83c8d06a78cadef9538fdd513b76d229b4361c0bf8d26798056f193580c496dfbedf4dfaf4ea9)))))
(br 160
(br 156
(pk 8 27 0x1f2f359743f5fe786c055e0a73309d19e6cbab184cb4e43f4b8ee23fbdf281af16adf6c3ab67327bec143e17a84da4c5a2511805ec3f66c32bc242510edb0d3d5bd1ec975ad45ea1679988c6cf6e2391cdec123981d702fcf1d10c122fb6f6ef6b45d36b7f5a81f7b8f3881c5c7b0bc2f3d29e33770a84e237b1f1d43c1f5f207f44f25cf4780c3a81a130b89ac14c2e60b809c66b0501868da3cbe81d72070c8a7250b35212bf41512abda6b797ec97e8eaee0da17b0275c7931c1c6cb734095b27ae94ff8e3b7)
(pk 9 30 0x7cf336c08d83e2eb18e2a43b5e9336876470dae2665d2efe947bfd3ce30700986ca1104a5c0a11197cb3d86933317bd29ae307c0197004559ed5d5e47004c9f7c6937b17b8e67cdae36c71e79e45b5df1b252ba5c5e5a17af8ce0cb60997bed2ee325c09f653ae418a44611cbc08ea7a178babc97472055ef4fcb571b65ca75c2050edaf50f6ae11419480d76db89cb664d7178c851b42ecf1b5d9ec5edbfdf181fda5b7a59e0ef8d062f95ce367902652d931ac860bb1d631db666dba0d9e2f01ef1a049d07d2928bd6cd295c9b2e9ea924de361975b735b242f0efa4632ddc600cbc279e72db8fe2fb300ed91f865b2fedef0728c8811283bbc4671478eea377d864f3c8a193ada72c333026ed2ba5c7f2ef6ea441f8e0f77932a7ac324ebb1916eced80d929a23ed8a8d83b29038f23f97f1785c75b741850156bb6bb6780818c4c74072fef04f938f25f06aa50187f710b82417a9cfd73f))
(br 165
(br 117
(pk 5 17 0x1d76b384852d6f23907379b52738f4c5de18153894e7448ad42cf5b)
(br 127
(pk 9 26 0x31ce4f4b1dcc96e27a764d9071ccac19ea897cb8c0b4454a710d8c3cd27bb81ae62b3cddf7bb63d9e5423f8347e2b5bd6ad97c8da8506ead644e12e8213f38c146cf634eb4760d4343dc51c64337ef95bc84c6b50c95a248925baec87f630fe0e1c4b26850fcd6892eaf6daf946034bb0781c264b6cba9e6b52fc090e71e169a9cb6d52121cbe4a43a5a847f17d7410be606d459c1e6136b7ade1b6c86f9348da85a63fad4939f3a25fdaac225158a842365b9270a9ec4ab78fea73c8b74e7b6b4b769f6b79ec07f4b64eb02b55ea0d427997c4a36a4328f20351ae336b6464d91d6f5aa0cc16b5e5717f909ad5f43c0ed38701cb40b4e5edb2e8543f25bb102ba654ae7b1fd85352e32798c60a0736f1fe82aab2582a565b7183893e48d94ebad36ab0a842b3f9c64df79b0cd1e5fabb29e587ee32846a0512d5cf)
(br 139
(pk 9 31 0x1f8d9ad0f33b79ef32b0b4d12722f3d8ce21f78f1c89204fe6b58cf343e84bd5f2cb77c39c634151a542d317907b67be69ded9b78754bd12f465340c369d0e5f3962f92502261d72d1f633bc64fc1349ce5a0435e606f7a1aee16516477d50e6926f813f98eff47a38b2035e86bd9bc98e43f1bda04147e5e23c518f4b89b9f7cb95391bc8feab7964f647f58746468e703125175a052b9e6137da7af90c949409d3e768d05359f6eb0e1572ccafb75b0babe624a76138bd0f35b905891cb39f2862fd4e2cc582b6b8a8151f185e6b4389217f544b8dec328f09bfcd267238eef9b8db4fc39737c913cb17fc62cf7c7e6b6d9bc89409ffc6798fc8ecf6da939d5447e1dda5822f3db64f33f90db1e43d8d77d6f9861d6d4ed329cfd039e10886be61388d91e1c4b76409e5da896cbac5e73bfd84e5765f03897f43f19179ad1225419de6cf347bfce2c09cdcb396f619d95d91d37a9)
(br 99
(pk 4 11 0xba7277f2daad9129cc74df9763b0e715b)
(br 163
(pk 4 9 0x34ed0d7cc4a712fc157667)
(br 155
(pk 0 0 0x0)
(br 195
(pk 0 0 0x0)
(br 73
(pk 6 26 0x1cb4aed9e5f0eef8cf9bfef297e854b7206f59216cd0daeddf4b44884efa1329df847f22b1c5659)
(pk 9 39 0x177bc341ae5baea97df3611f82a1cefbb1fc5f67a1cbccf2b3a82bcc8fd681abbce8ebaa3a4aff36522140b658e2eaecd4c5e3af78751563a59d4ea81efb7867d6f0d5d6c96415a53a3faacb2aeb7afc5f291519a9db31cbdc8a2bd24ec90d50f5e304b13730e2feee39d3dc1e183e056f5397e6a97fc6b65bad18f1e5fbe6de5cb3533a213bdc62ae32c13cd350d18d6f9740e56fdef98ad6c97c5b9f8ce632e8a455f57e47d18bf6a68117dc645721eef5bf57c9df036fb6510be5d01f54f4354b7a132199c2f80edcd01547d3a5c876cfe5bef6ab4d4267fbe77aed8e2e96ebb178fe4783fbe55f56e2910d2afd4f3596811dd46736c8b73af1dbcc70d50f6c87c1ee45b9d1086f3a9deba77f19b3bc33fd45a46f59632036cd38e97b6f39c4940bbdcaee0d21338ef71b91faeec710c3c93b242dbb21b4c10afdde5e1c62ae4757721b4c06b7508e3513bcfdf20addceff29a5022fb6213f91eef2ff5a876ab078db7e6b4ebc7fa18c59217d8354bb8ce3b785edb3199ce33afd0d77837bcaa1ea2543b07bd8e5b95bc42b2d0ed57e8e95b0ed)))))))))
(br 166
(br 156
(pk 9 30 0xcf31cf485c6b3f53a4c02ea25cf11a844272c322a93d2ba1f86a666bdb1863e17332b3bc5e72664551a305e7a53d6f3d56670a884a7ef72c8ac7159cc14e4ba66961587548d8bddebb8f24b6790e1c678dfa40e5f8c91d6c2a5d2584cb7354e6b3548400fa46d3c14d51d2b13c8c1d2bc30adc87684683ea24d04e1c2b856c24d71d4d01d48770a8d6300bbe4f538540ab7f5bd465923b335bec158c023f41613b660bd8f6c32f06b98749a5dd414e769804b751ac6efb549e3f17a9ca4d98e4a3d86d0834e6c31d12959af9e50fe8f2e23f4325136072284e127b1f52a4c223aea6a9796f66d343c1542337107d42a44a77e5dcebca1f2184ea73a85e749535a61297e8e67fcc53854667bf79673051fb9e196f9829ccb2a777c1c2f5d1946dc89b4424092eb5eb81aa1538e0222bcb4b9986829c427218bc2604bddb04daea56fa157cdaaf2804e66b2ead82999f968291acf6e128eb5ca409fb26d588af65960f1ae2f25a105648136c3a7b6633129e442876dd6f39ff)
(br 114
(pk 9 26 0x7cc8e1714b98033b0bfa9b5c4da1b83ce44735c965f8d9a4e4da12a40edb9b574525a6d013f14a28713f0d61b626a908b6eb63f985cb59497f91c0edbb6b8a0fc8e49c24221a454d3952d30f2cc28e63541d268786a9331799456b786309b2c97eda2f69b24e5060761b6f76610b27e8b14b9ba85f1cd52d39c56746fc1d9497827d20a49cbab7c7f6a92d76d37f9e95b9a5dcb456148d7101d8d366d836b8678e6384a38c2c7008f22d091d6dcbab6d6f65fbc9d1b0cb6484edf5449390c6556c1e0a2ff76726b12e551d69d42e0115737aab194886e4ccb4bb3347228e4cc5b6c179d419fc075b9a2ded39c9607c367f79ad391773ad30eb359f049770be90e838bb396a8d455bc7b5f812bbb690c04a9727518c666723ffb22b8b3409c70b3e9609cb5b6c53fe619766db4acdabb5be53062deb9c914561c84adacf8b6e64b3de0864daacc32feab42989103a1977771a6bb30ca906af25ba35be51e2b8812c30ded159bf6b5a62e6186aa28d4d091fda65d6ddde66834721)
(br 174
(pk 9 29 0x25df6c9049e9072d3850d4aefb2ee0bd6d98e0e5b5e4975d28852934b1fd2c96b48afb0d6981c9e83618b4cfbc2da512aec173c87f26b8b5a362b52b728e81cd6690d7dbbd77b71de147907549fcbad36dc3cddc987f0b2e6ed4ae9da1e071586856882464847144de92f0f4b5d2869c4c72f1dcf26bbc7119b6e529d9a49c22b629ef67c9a5c093bf9769137c1ffbfa797bb9036fe3363a1e93649ce49c4a1b3cbbd356dca5cf5b04f68266b15fb19e5b63998f281efd359a8b956fe1143d9215358b5790947f36dbea330ea94194af288d06c9752ce7bbec606f6e2d0a87853774a5e59ec9511a5120e94844e47d7543c2d1a3297648fe652587ff48a5c8f24505e4a3ff79761bcefa26ddb84b86176e29da1ff68faa297757a58f843f93c3496c36331d75062b2ec247175b60cfa851fd86a56a974560916b4c4abb0d34aef4e752f24349)
(br 180
(pk 9 29 0x874443f48ac21713d814b57a5ec9a6db08745929a3a648ebd25933bbae8434a5b0b402ef8bf2b6a915e94d1b388f2837b2f288bcefbdcf269de6d4822c3d9ef61377d09e92d978ad0671618242fa128e796e1e611dc91ac0e14793a82b048a17158da0c124752b542242056dfd94d243aea36fb49a6bbd9eb62790edcc21d2d6abbe72c36d158f209088856eec63aedb47715a1e739caf42b5d0b8baf4838f27dedc4205ef618240b6cbdcf516b2f2669dd3812da36140e87b89eca5de218e92cb0db707193b60ed86bbaec2d63838862e13ddf77b79a039c85b6d99f68a12c567b6d2c998450f63856db6f84bb5bc924db7a10b5790dfc61dba6885e932d28877a5dea8bbdd867cced6d0976cac97782892bd39ccc2239b6212f2741b50adbbe6e7a88216b8e566dbbd0f418b563618246c3b425bcf36ecf52d5ea27)
(br 123
(pk 5 23 0x14b4ffa77e6ac61377b4c9e2af772d292f4e977a1a2c96dd6d26ab3890c5efb)
(pk 9 36 0x7b3887fda72c70051559009c87f87b276802f6bbac617b67ef78e2126d36c350b6e8305bde213d9c4128359f13ccc152d19049c85b7a7a70ac66d711c71d876db702496d545b0bd2a33d9c567db741b25485bcbfda365dfd2722b3ab1cba56aae02c64274edc9c2ad488140a21006ee75fa4535d39fc216a96187fa8bab6127577ca397712d8b7eeeb6c333638b43612713997190acd26fbd036645dae3f8563e13bd21b0cfa4b7c05bbd82d6db3045cb6270e96ef46c84b7843612ea16a685c6d85d4229687ed1fa7412a5773a8b2b62cdbcbfdac313f5d3b2761e990fe6db6122045f8fac64b45a5dae83e6859b7ad55f963a96d282a3303d55c54b5860ab916e2dc7616996b427049c4ba69a10ef0a96adf5251b4ceda85dfdbd38965e43a204f1ba70dffbbe896bd2dbaace28a00ec2ed741e9dbfc72a5326ddc2d02cbb8df552d390c5e25a21cb75a7016c921acfb08bcd7454bd213945c57615edd5683070d73d809a760f3d9a990c5ffe5a58f574096f5907cd842e2f4b6ec341d155a3842db81402177fa29b1dab493b257b6cfd5d14b29b7ef618e2124722a840e83fb))))))
(br 135
(pk 8 33 0x565f81c046d74be7b509376526b78cba8cc0e7911828232b3dc78ea7b50a6964bbfe8f2528413ae3d894e9373e24f3039333c8943cfd8febb2e958ebab5e9e04b512ed5b04bd56f3ef5c86033d8c6e582251f96569a8da4cf63faec7c1f0d3dc7802c72303f6dc8abfc9e672f68a8f6255272d6db56f927328945c1e69d9ec92eaece4140b6d8e95df6ea136b9fa1c7b290cb639a4e67e9b7c8563e72bb18c1fe585c4679a047e876d099787e1ae2ef)
(br 185
(pk 7 29 0x3697ccad760f58d6a478317b5720cbff64f1d4cd635a91cbf83049cdabd12281d8679b3c049cbe6bd5f00a1cc29eef019099a859ea29717cbccfd736e615f0061c8ea12ffac1a2c69363c10c9b89dfcb7ca9c2e3a3f)
(br 206
(pk 7 30 0x6149a5d7c83ccaa20a3e420fe0896db808efbb0fc0a84ef660ff500242221e8d30805ed1e1b7336992dc551ef0f5761f5ae1048873f750d52907a882ade4220f5fda2690b6b5cb76abd29e3de78f9c3aec8e5f2f07957c857634cc02dbb88e2017792c1887ef6d3be0442645f67feb96a75b1d)
(br 155
(pk 7 33 0xb8b7b2649e0aa4e24be0abb0ca298e7910d3c2aa75dc7ba241cba84245ef9038f675b729c059e00856d9822e3409b786090805e911a845e35d6cf7cb0db28e3f042c31b609c8eb6e5ba77c8fc6adfb5fa1fb69e64a7ef50863c87d7)
(br 105
(pk 6 29 0x31ca203278d4385e60f66f9c4db06a449ca09f6c5708a789e596f575bd346c7bcf759e6fd286d467fec0959b4fcda4a73e42ab756bbd2ef)
(br 167
(pk 9 25 0x926db0d825864b08af47288c3302b7de824e777d7743c8a3badec3393324db75f05088febb3cd396d9e5e03b0d76871e59e02019edaad6b0834542e6a62f03b6dcbf010977b40db0de60f3f02f4ebe5ec78dade0d50e83da31e9c941a0bf3d86453919f03b0a2bade79a1c9735076a05e352eb7db40b4c6c15cb2fe3ca0c9753b0c122e977861c90e1c25df1cb0cbcb6b71a41b69dc21d177c649beeda7b72ec1c36d14f63ad4f9c3b3025b54e0a1eb0c5e21c6a2502be6c5ba27fc230915d760c0e3f93c4a5bbfc8faa2ee2fe9ef99ecba58fbe254ded35f518bf8be0eef96e9e814d1213b0a6f4577201e1e88bfb4048fa89e63f119ed2e196697cdcb4f49edb0630a789fdf6d5bdcb118cad5a7b721d1407c713c0e722f17f860ce1c789ec37b5bcc377fcb1df1f93d1ec70b99890e41c731e4647c3db1cb072debece694cb20f0886fe453909dab91dfe5d3d8d52b546d06b50be724503b0406a25d1a01994b84986f301d99379625bd21089090260442db345eef9e60abb5eb0ce4cc8a330775a921394ebe83fd)
(pk 8 33 0x5db6eb54b23bbd15cb739cd5c722befaa23552d0eea0e03afdf306a259741ab1c0e41e6564b54e53c8487d70526818be5ea1085d6f4178d6f6963ba873c9bf6469b73bc31c39090c224f0d1e42a1fdda84143f2f390857d7a25da1b57613828d279e61f1fac6b7854b7ef670630b69a4f32dc149e1f67f7ac6c3103dec75099b676e17309faf4c8425f0bac6077cfe9b79601f0a2fe0a49dd97f0e4717d7468bfd401a23ca356aab33a05d57687854f37143efdda8910f841f9b92755ddebe42e66425a928c915cb6793cf612a75b)))))))))))
(br 154
(br 156
(br 165
(br 117
(pk 1 0 0x2b)
(br 172
(pk 8 26 0x7b1ab56270e8b0196ef90a9cd84f612bb29c4ab7b64e7459d16dcf1c39abef17813cf5f21be282a6b8d2bbd26113538915133b13d2bf1899d16134722fa8312b6112259459d3dcb887090998ae96f6c8f2c29bc8e4539458351797ea42b0e733bf58a533ec5463563ba1ec93655ec9d6d9aa737b25cbd763104c0e2a476122995b22f521b8b2d0124d5581d8a2c095d6990c098722ec6c23a3381dce7e8220f910445a976158fbcd4cafa112f36bb5bcf)
(pk 8 31 0x58c265bb5abacf3bdec42c8a69b195de758eb7ad80196895d72844eb2e7bf9b09826f658ead3b3f5571ee8534ef19fde2d4172bdabe80e5d1d0e72d6710a6dbccf2b1ee1cef4d4674db7be6d91f5c5eb1ce9b8e656a09ce28996e769a1a8f67cf5a38650e0d56e8d88df994f60ab5890ef6d963f792ca3b790edf33db7246f22f140231a480d9e117c91d8f70f135b6f90f4d246f32a1e01a738b9231fd33cd8ee31470d30e05b7d63d9f3d64a05d3045d65e23addd815b69ad543f4c783ddb596c76074ec229ab7d88dadffe0acc59ef4f5baac809fac69fd5bc0e5b8552e6081ffa9c65f2114d67848747b51adf62b7ba85a0e45396c92d854915cb1a5ade6fc2a5b9a9b1c8e9706fe3)))
(br 195
(pk 7 29 0x1ec745a21caec62161856cf128ee1e8051e47d38b432a2a733f5b10b7659102502933293c96976c898c7e42d0b66a5db23616a7856331e1885bd6568f052ae0710a9cb721994051d8e45397b67995ada202c2b0ac24b8388f4e5bb64422321825ce4d7fe44109586a158b92cce814584c7cb7bec5e150f93d846fabd2d729)
(br 173
(pk 6 27 0x47fb8030e670394acb62315f8f2ef9d76f49b8c3ab2db88de6c2b6dd3d02ea03ad8491faa5b39f0d5a8b5c96d9)
(br 177
(pk 7 29 0x10ef63310eb7b6e9350a5ce2c16159e8f11f9edb936d817bded889e465605b1856125be0462ce4bf59c696339f942fd6980586a78b33cdb641c6f65f8dfba7995de0d496d95261a9d3d49a8dbea95aa5b998256588d83d6f188395990f473cb8fdd47b4b45badb25f96f6787ab18356c9cc0e4b2fd46eb751f88c6e3dae77)
(br 181
(pk 7 27 0x7b8d976775bd2e77d4977162ec6a3c9ee9e269da10f62aa7cf29dce5153f58285f6cb7b32d14fa4c72505334e60300bafd2eb0e67ad9ec3ef95593de94399e3c6616f1a3cfc1bcb642d90bca60591)
(br 166
(pk 8 30 0x2386c7cab3dd9e4da75581cd6a136048d8e46c9e07779ed563ee60add8ca1f1303d36140536f293c2b4f6bbeb2d258c4132d3392d2b53b05639cc2aa73231661b451cc5a5d4d67bdc1f18d5b1dbed3414f77158edf67b50b220ae719362575999d0ea69ef9e0ac33307d8e11d665f2fb331692eda2c5d86c7cb58e21644f6467e814ad4a434d7956f7cbed1623db83231eb7b9cd261db8aa509c141bc464b076ec4c5eb1a2cfcc224f3ccfa42d53be48e5b8cfbbc2743cd6b1968ee7207132c74a77c8ee6c35969fb118f5b092ccd42c8a2c4ad55228d48ad56297b25c39ee528faeb1192d16c95099894150ef48c8a4fdb75b55f5)
(br 117
(pk 4 12 0x75acb323e235bdb21e895ee568b5b29)
(br 124
(pk 5 15 0x37ac71e23596c32ca7a9300855f2d93db2209)
(br 114
(pk 6 23 0x429e804461b8f1292d9158cf6d91e9ab09c7cd4ec7e0739cba665967ad825268b1193767dc9af7c27ba18e6ceeb75)
(br 82
(pk 5 21 0x3f755f7918bcbab7964f6cf0ad3d8e33525ac37a412eb0b4c89591)
(br 183
(pk 6 28 0x9024039abbc063b84f348e87aeefdf75d968676f0b54b6ef3a51eb178849af6eac7408fca586c8895e9)
(br 191
(pk 5 18 0x174b5dec36aaeccd6f353617d83792eaba0442c8895567b)
(br 89
(pk 7 35 0x5928b15dd493537daacd9cd65a1e030df786cb20e1b72651f6269e5ac889586bb336f24509e5a74558880ce55f4144ac89ed86097396fb605e0a878eacb229a6d7666c357d0add50bd9e46c70125b8436fddf48f5bf49fb4a4d8b)
(pk 9 33 0x3d99eb67b7ca88fc8f1ebb17b0c128b118ba9a9709ca63ce74e963b1489a7afb28fc8cfa047e1f7523d82e63cb358ee6a3dfce4e9a1fa2137539bda1e9307da98f76f96f59628b1564bb363bf4f6476ab3e3c8c124d29268cb3d854c33e1d4d631f409571e3f00c7ea47b9716e496208a881334bae497459484df3537ffb14915fa3b9ed9e2781dd9b2d3be7375cac1e934f47ef9750383539c8e8b7d976f629360911fa45d5db0ccde95b0531c205668d9cc8e663b8fd0f4da6b245b92b7d416eb40d588c5bce95760f1dd34cac74de6fc7977c9eb1abea7615a5fb556cf6663133a37c92e8e5b238f023331e97048ea7a59165d63baac0246f2a453557d4bade4f11aecab99a7a8e310fb9a4ceb479522f9399b09c60acb5b1f0097f27adeef11a4c2b53526d58ef6303ec526657793c4f5173c706f3bc9e934f4cc46154b8ab4a91596bb5b6392e4bb1d9dd35561d2d50547d26238f5892e95c73ab43df2bba7f714f1e362a6bbb1cb258c4e11812d0773bc5bf94b5912c897dd2601193d88c54dd7f61de9a1bc3e81498cbac13c7968956ca4d118a7842eb09336188d633f2b))))))))))))))
(br 114
(br 166
(br 135
(pk 8 22 0x2598e3b3f62c78d5ad2fcf61f959f3ee7bcb9446baeab86e761ff50bb6877f3bdad396d3337e264343c770ef136921baa1e5e5f4c7853147e4c876686feceb1fbe6d5691bc1d81df54ed26231de6c37ac64b0a9be673811efb5de23c71d7ddec4b3d8b9f6c77bace75b570d85cf7c50fd49ab959abc169d8abeeaec2967d6c19b647dfb623c8d2d64084daeeb19c761bbbabdd4813f3adbbfa393dcdbaadd587eda967b92dad4091dbacf0baae364e87b118aa45af8ee7)
(br 115
(pk 8 19 0xd88e561ebe59e5f86d633f751ed49d7dc2f67c591695a7b9b5194d796d467b0a578a4fc8b473dba915ffc736c37f6c7090240ece024fc4733063d9cd450f0533b3c12f97545bdd5707b1fbe4aca5023665f68b2ae6717ffafeb0edb645de5b51725fa68e59cea1463b90de7dfb826c89a58ecbf3e7575dbbcce9a2239d6f2b19dd7028328c427e19054d77b54bf1f8b855dc5eb7a98ca0b08bed4ed)
(pk 9 30 0x5594e13ac127e4571467f90b9cf68378da0a73bedd53b32e173e2b9477bd161ce11c29dd5fa56f0391c7d84306ab02768445ea2ff37e07c2b79d63aff2cac67b45937fbade4711d4fa5a9bd27de106f4d5e52c9570fe8cf6bb6b5063ded3f676ea23bfc875409c89e5ef20d7477e1dbd78742925bfd5655d634ec25d58ec8bbc76bcceb7a0c261d57fd993d27a409f5bfe9241e8130ddadfb59123eae2cbf494964797f9cce5b475aedbadec3dca3357e121becab8bc65ad1fd7672ebb4af7b1192c39da7bef5bc17250cd8c1bd916eb0c126703db2fc7b19ddf873c418870959f64b578db8a32fb81377f517797e02544748a77c9a9250deae45ac926c8e7865ec02497fdee22efad767d581236ce33e138ac70a02abfd36c82c6c15857510766b6aeb7b23b45640c1cd)))
(br 164
(pk 7 26 0x50f7ad42e28b3fd1fdf261110b549a7ee5172c36dc073a16e780797851a32908c09acebeec48a16d79b21235cb4e586a301b08e98a6a8167db7f8437dbe44617778087c845036c3d17bf47f1185c068bad6ae7d42db8dbdcac596d95bccadbcf4e4cc07adffa2cd2e7cce65f6fd4085c7506d7297c90856b66fd9e8325)
(br 172
(pk 5 17 0x1ff97fc63b5b28beadb84aef362b3d2622d52310954dbebd565b9a8f40b22d7)
(br 198
(pk 7 24 0x407d75ec765155df61b590fd8ecab9ee6a93612d81eb53acc8e9de7b6458e9dadf459658556b55bc42ce2328a96dd4205e7e8b64464426de55bc46c3337a52cebb23bc4b2104cfca4db22db99d6c23bab34bec64f6521eb1daed919a9d685abed36e2ed7)
(br 163
(pk 8 20 0x4310c0b9f1dd4231db843349aa16dc13b2113f557ab8c4fe559824275811fd363c75f7a84129bb41104d1d8feaf2901a1e9b44ea4dda4a3afa948fed79e8dbd65609bbc2b810ae4cc81e671db25f9ed5682df619c2014d1efeea4201e965ae0f6b8ac4aaf4f67651108129b5e459d750259c212f26929fa6609b187709acb087ac06594d49ba8bd89d64b7533ed147ac1358c0456236ca05d66a04f6b676e3177993f)
(pk 9 29 0x2f13d00d7b6e9a3277a59f83b559575a88cf61dea3bd78b516b51b259ec1b326b3dad48e55cd203e6aa1007957afa2c33311a6c79d76421ec762624565b6e3bbd4d5f6acab90f2492c73c52aff4123fea2baf51ed18eaec89d5496317498ea01e3bc78d9598ee6a5fb0d1002773242ba4c3ba4c8afb7a5840f340b2e53579dc6d35a29a56f4cec03eec3173edcfd2d46c76475aade593db6b22d92ae9dbed3d191302549492532395e6c1373750ad2db2527eb51d47b6ff8678a4eeacfd7a50ca20181642b9fb3b0a39616dc09364b5bcab9edc55590cbad94d8b1cb39094556e7d42012187f2bc08f69ababf5880b229c85e7486671dd425d175ff6f69fe02313607258434537ee4e0edd5c509ca3fd34beccac2a10916a12a4379e2d3aec9e93125897fe109b0167b0764350c794933b6ecf8b003dfe6b62cfdb9ec966518db0f9ac6361960ac28ed027e01cdb6cc4fd0202d0fa490aee4e0ecf61f99a210a1a84afac63bea048845e66b63aef67965fe95f0f11b69f87e221f3ead5ff6ac361f809bf0ff3cf6fd291d23b55b5721b49d4227513b54999edb024ad7))))))
(br 174
(br 165
(pk 8 28 0xa8fb63fa9d16fd611df481fc4e3c060ec1331f4bae57591d7ecefd613d274568b1fec59e8bb1974042b1d39a2d1e7a44cf31e4940e95b123b09b04ac754779b2d3bec751c194669de36fd6abfc7f158b52db70d92d6c4a3aa6b6ceebb4d6df6948a2c7cf7e8b4248b315967363891027aa0252c4b348bf48e8bf22e0d89d7df9e451ac5ff59682ffbbb98e459da48976c31717d3fe1b5241edc13312d8765b095d894223f8cbed341bceabf6df6f18a3e923d8895769db8c8e7336f167a4d8e75b17e12ed6c4c8f6d9a6da52dae9ac13778881780fa46335c60de7996583daa1122975854636dbff85e6ac78394824094b0c9eb358a99944a6a6d6db228379e60739b078ee8f2e8c4bc626c9631096a844acc27a5b7039dfd21)
(br 172
(pk 7 31 0x5b59398e5278bc0aec76f94aee2bed3d1225f837894dba91e93a264d090fed03b5c0a94847d7c673aee3956584c13d74f54e670fa2cb5b28f06cb43652275b6ba7a257a5b28f470bf3d6301e03)
(br 173
(pk 5 19 0xc8f6d8b2b6423f8178daa4f087d22f7512867f49613290eef484b65ae8f)
(br 135
(pk 7 27 0x525484d3577ba9a54b1d35263282c0b4e6739f8a53b5b570097413cf06d9d4939e042921426a54ebf12bb584e2a6310a5609cbb1377baa9de53bdac1446092eb3fac135382749bbf19d6063af8c125902e56c4748ed709a7ad947db)
(pk 9 31 0x205d79ea70c9cd8a68c5cbbebb0ca7996d8feb7d86fd007d70201ff62ee073c1382a9de5e336e2ca9cc9d18a05d63f589dc33f60a3f9b268c73c245e252b06e2fd245eb84c22cfe4f39fa4c548219a9613c1da9c26c2c70bc16d8e70f4266961fd0eae97e057592739c0a561eb0edf8cf4a5a7a179082e314792c74ae68137df18dbf408f19a5b710a7a7416ee29ed87c2b4f7e9496e67478da2842623fbf46c147475db0a69c87a9fad354ae1089b130a5f196c5603dfa5237f30563a7ef5f19c664f34f63ea3c9a8f935eb442b09149524b4d6dc564a2dd3eb8afa3bdb397e8cf9758e3ad6a3cb7714123607b403f64368f0f5c51225f965a78adb2471dc2a0a36e22f3e8b11d0a815d8ed2b9026dc50df791648916bf0548c8ba4f18c54672092eaedb2244565fb8a3ba7a1e81bac322cd3ed09fb72111f346736d92e8c49eef2101828fe15ada66079161bc2177a04cacf5964f0ad23b6e2633a68ee5f88c81328b04f6827d7eca74b2ec07b1cef19cf3305369fcda424783eb894212f83)))))
(br 96
(br 186
(br 165
(pk 8 25 0x12ef6136e865df284b4db8d6a5ebcdb6dfd6a7b72763b052ae325b03c094cfbdeeb8e568e91972f31d82d97009fd353cd06c2151901f0f1c8f70f7182ac6f480507d667a3c5b16003b6b5da8350bbecfa73bcda2d8ed852c5b77968eed57a48ec76125b3c4a5904b8d6a83071ec4a2f521efe3b825b6d963dd1787537e94ad43b0f1b25ff87f10f7f81ccf90f091792edec88363b73686266d8db55cf91da1e4336fcb8ca48f836100c240e8b2ebf5b7213644aff65)
(pk 8 29 0x2d03febad502ef2d650fecc078bc4a2962db8c3119cd8e83dd310b425c63b9eec617edd332901e8b75d3b6ea340bd4cd645191729c5e03cba662531f482d6541b1d86c91901e07336df64db9080601fae8117877b1db06cc4e6c658d48b3aec2292e96eca4501e256dc17b601eb7e9195b7d9f714e74ca472187c42c75ec79bad91790c7f0f84dfa6561518dad4a412dbff8d5d4e452fdf2d56109d3552bbf5e974678c055d6b72b78db267c723a9b046c86a10889433ec206db8bf68aa72eff41a2d7718853919f27a0f681cbf00f5a6ac2025eff6aae0573fa948617fc845b28f4edc9c275aa04ff320301f0f02a8b41bd4c8ea12e8942f3b85bd7c65205763b1909ad4f36c80d1e8101eff4b))
(br 173
(pk 0 0 0x0)
(br 192
(br 166
(pk 9 29 0x4c7a52b50f8162245ba155961e8acbf20d9e3e1dd700b0a7b2281f7bb6af321f32b51a0cbf4b9647a777589a6fdc7f258cc7f397a58542d683fc9c6c95b02eb7e8d7e9b6d2b232af0445df2734d4b6bf3ac4c67d3a52e1dbd40a94739a53793cb74ad6b5de6763a53fd0445d1f6ae9aa29be5029705099fc11878c21484db907cd621ce2b132d0f7942b4e9ded7c2c74d49e232fd6f8305d5e9a127273d99bbe1ff0a5ed0d8bf2b1dde94bbac37ee4b0735dbea6a0d7a6b98f7cf4e136a7b1c0e4b04a907c26eb2c88daef757aeeef5ea05b475df27937daeefb6520a83b4ad0163285377eb6bba5c4e98fa3ba2e55bf8cad84dd68d4b7608da2b948768da55e37e94ef4bdf705e1e81624d47ecad62d767a057abbd283e77e697c8c9791e99bfd8cf9cf07e3ea052e057e44c140f43e9d26bc5caf9dea6f8284c1287ddc4405331725be6a345347d2aea53984d2e451d758d9ca059ed7a103e2e73e0f45f69cc1ea903bb783fbaaf17e7707a11f717b770172e23eba04da264df5ea5c12af2e9b0ee0b14cfe25693a98d9145f8d8a98ac969a8aa0f0982cd2d)
(pk 8 30 0x1631d62a13320d4bbc6cf6d9207d2091996916dbb487a6503e3b062d3d8eedbae8ee6746a133d8543e15a83293a4730edcf32ebbc128f7a4fe16a67e0542093cd6fda13bcfc777cb5091dd85b42a67bccf7340150975b7290ad58c5c7bf711c0791f6304b3d844887cb232db9581647c043bec9ec2e567999c277584dee19d70ad00fd21de3cf90f5d6ab88b348fdb6c0ff02570f116090399dd6ef811dc2ea1291fccdb41edb4b07c2e9729329afe90b4d9aef36dd42668f09d350f7592db5ee830a7592fb6bc4d6082466d9352b4b94a0c226b00b34ad6a523271f2da0d749a37f528e57f0af08839bb7188b857fa6166d721))
(pk 8 32 0xc51e6ea766e9e697758b51d1612c78bce6bc0791e967590949463bb4432594b6bdc5c216e996b9fa1a4f65a5f92b4b6fd6266256dcbfda2dd6d5f44ac303acb04aafd6b7f2fc55166e854d9cfb88c963f7df5c7eb765741e7a45ecf36dba49ee1eb74d62e6d6dc2f2d4311d89c2d0eeaf6d1b09b5f938885add0cfed3f9b76bbd2a41079fd14cb6d23aa503aaedb90c2708c3c3b895cefee254584daf3b2576d33c6164acaad00feb20b1ead4ce8b2909a3daef71f))))
(pk 9 31 0x758f76d345619e6d342bef6d5a99e3de96c91c8f6fd46c2095b016fb228b4b62ddd20e2dd70227adedc47a2e052c4ed2e15cd08bd2098121086bc19360df79ede52cb5cb447b60eb38958e9bd6a450391f6c7bfadc31ef18979685e7718d085ae4a6bc2d5b1794965856ad58788e3136423da584716aad858eb5648cbf586a112b3a3f642d2beda1af7d21bcc5ca1e43408bc4a2fcfe7163c8a1086aa12eb55846d464b5a87ca5fa4f6bffb6e076bdec424b38a5e59295a87df617d180fb2c21dd783188b4242deda0c8632ff0aaf5d6d6b0b248a25418eb8b5e7f9923b088d86cb542098794b5d022f27836dbbac1283af210b7f4ff4b0fed3d23db6414ba8785c07b68e5b7afef2599413975b72136ecc833fb5d42457f824ff2dc426543d9247b390d26d740a8c2e1fb655a0c1cd8c3d92bd10ed29cd8b798ed04994a57a8b1baf1b6da29ae0e43508ebda528bdb8e52c49d5e7f1b5f5)))))
(br 166
(br 114
(br 135
(br 115
(pk 9 23 0x630e9f868e6a47377f58e6939d76f25e8ba92e1436461f8b976723ad65d88ee746811cebb02ed57bef2c88c8e49c5eeb596b79b27810109af6ea3f5deaffe5d99cd50a77b58c677d106e0f7523836bc671f86fb9aa74358babede0b81bc8ecb1cc17fd7e1f9de632902ecef67bc6a0c62e14ef739de93b7435025dfffd87b4984cde42b39ded619dece9bcc6a3598c670705f5adf546bb3939ed83f73944e68efb5b17bbc4681004e61a2e6b7dc731b6385dad779d08def6f0beecaca2675352c7d2dbbf8a393dc3cebea43cbea69df8cb570bbace2ff8ac2817878d34c9382ef9a26395bfd02f395634f38689a0f1999c41e792f3accfee1fc2f39899ad0f24e245cf8acfcef31c2a907e750de1aceab1227b6b43d7fa8c14568794888145f77de66f73da95aa132fc521aadbfcf3f59ce153a2b79f66756af3ecd87b8bfd87625cfd34e514849775790ffb17f531ed)
(pk 9 26 0x3081117b319ee8cdbf292ef6f3a01f74294267be9a5378367e49c02f3be64b15877f55ea2e471052fdac3f82275746918e2275cc0a463c8cadd08dd9f33e62f1d5124e71bd420ab7dfa33e2acc776eb94db1fbc08fdfaebf516138abc566fcc75dd68e64700abcdfbfc2ea301d7e2f2588dad3ddb1ad779e02808d26bcf3885f4516973009636b4283f01f986d9ecffa2fcdea1330d7fd73159adcb9fd36bbfb56b79004cfa8cf6716b58433ed67cf1d37b7d509a401e7c07660380556732530e7a901c522039b509a5aa6776b6008036cb61135b5acf388a4d68ec93b9994b7f600b31ad7c2fb49286c0e722b00adbfc2e666fc28e684eb3ec2a846eef7424099d67e979c8299c7bd52ae6ad0879eadf42e0baff5a2fccfadfef51354bf5d1fad72594cb1dfd37c4cb2fd77f148957721239c94174dfe825bf1ce399aded))
(br 155
(br 98
(br 110
(pk 6 17 0x238ad5e4b51b69ed54ce66baf868dd6f30ad9cc6ed5c36248ec3361d9f065cb98fdfadbaee7a46e24f73f4ff68dd6f133086adb68dc8ecc2a456d5ce6c4b66190e3b)
(br 180
(pk 8 28 0x128333396a9ed826519549aac2d3039aac4ccafb4474ce6aef241e6aea40fbfd290abeb0ce68edf48af988ea3aa3d80fa656f2c3e8c6d9ca766aa0db5e769b0d8ebe55938382b4e5791484506656b914e5b57f18b301db58e395f3a277f65fc099319659f5535d8daeef38e56d7c7352891be113027476e1cd12c475f6656de8434d144ad8e6e4637704b04733b18bd8e507b0faa131c12be6631bb02413a2a47a1c9a44c8a3a08afed33559976ca0983adb6eeb9102391065890b0fad718e10259432e4d710db26fb571c62c752315fc2122b55f33ab9379c26d5fcbc8c624ca7971c6386d39bc627b18b961f5b4dc1badb13a1fa76534430e247e6599476e02445b576c36dd0f21f44ca39ced0e3b)
(pk 9 29 0x16ceb52b1639bb09d6e65dff547239ebb488d06039b2292ceb75644bf25837bcbb4eaa4216456fe93188dfedaabbdd9d614cd751d9f0e4dcccc44673416d51b30aaefb75893ec43dcf5e5c316ae6e566bbafceaf18b0c8a83048db55d51cfb1cc65325236116dc33475702ba29ba864a7ac7593788eae89f390f35a92f3fe9130581262c77e815eee85326f22dd63659f2fe263723856c7d17ea99ab95948e511c665c9bc67a85e6930a679d6c126915c990a64de66edb7dd13b5da5fac0aec1757d93b43ca577ab849b7d05e3b3f14dbc56d9f616dccc0e556aece7edba1fafc31b7e2c7760937c983ffb83638bc95ad864e5de1331dd71ed7f199b905ed35c8c471ff58a49df5f273ed67d6d6f6dd45b4dbd689ea0254b69f66e58ca5dd34a25d6f29f8c4d34462c3aa17e1eb17b277d42b1fba9a4e87e89db99f7)))
(br 116
(pk 8 28 0x498e67485ca845e395d0eea8e77b1191c3bd56335f746cdb066fcdaccd7890928358daaf4915dfba8d999f9b4cd4bce43ff46d10a244ca446362b6e92d45dfbcefd4dc30911082639217eb9bbf6e558d44f6879148deea11769b1cf9dbab7d4227487fba7ba6ff9d3473217544b935312287e1986cc24619489990c564b511cadf2299dbe8eb724bdaeb6cdfbf4ba25f9dbc9ecdc67b70ac5e0ecf)
(br 71
(pk 9 35 0xc8e4442b7d462b4534ec7f6f2e5e72388ccd633db744b33373cffaa11b37e830d2da6dc8b95d4c8debbac67b1c909c5c70f6d382879f3c21d2666fd6fa8424732f0e4a3b4ca7b58c6ea17eb4da77294443aa0e6d8fd67c2fbbed33626d3090d9bce934ed9144995be8cb023425f348db58c76e7cf3c0e6d31dc86e211fdad3599dd58faec28319d8c2faf3092210b981c01784d6b799c93ac6da7b32b5a21362be1e7ef3e3db381ce41ef58e554dcd8b6e17954e2507427457d7eb12c88d0672b7f7948a1dc220ced1adf258e6d7b622fa47eb90906e787f45b78b0bc7e377943448a2db95beb5c6df332914e4e60c48554e8de50efaed32c488d9d2fe475be33f490cd75dfc1c6441c473750b8a32a543cce2163a59b7543cff2e4358e73e733f757dacf83624436b90aee6b58c4898a1e4709c3)
(br 89
(pk 8 20 0x1c98ebe55d7764ac66639c26ba0f3cfd04ddb5a04b0b2986741dc341b54e4c3fa5e51db9860e1a535d496471d37579cd63b65bcbb39b552e3f11392ed6447c35be0d09409c5da399ac8c0961366d83621cc2584726cc460f5958e0473b785f3ff386d860c36ca6b977176f8733ff92ed1c8b233ac64c4dc3739bd875e70f4f3fd88fdc6232e3a2bb5a076f23979d77beb545f87ba2f8d73d75be36e48b9a0737ed5224d711c330cdc72d635b3309d1afa987c51ccca4b0399aed6cc4758eaf30cde3531c72bb095b2dd7b0fb80e63063104ed21)
(br 53
(pk 8 31 0x72c7612cf1dfcc3a533238ceec776dcf983b72a1e6ae38e674bb7b18db33daa0735b6c3b8e7bf2874d2a55d1af6d460deb1949ed3788c6dbcb6e23b16796eec735b510935d8ea323ade73c38b2acf2c59ede734adecf35edadf159b9aabb7eb6ecf6394975352cc7084ee7b258bc9b6cab7322b3c7f6dfec1ebcac31a2659a48a8b23b4ec5ee6b18b67b73fb30d98e6ec47237eb5409322e6fd6ab3cd7c7f905fe9af1cce5864b364ef74239b62049148ec70edb11abebe9767b8337d3999b0d8e4b52a338ac30275c72ca47678220e39abed935758e3adb9f8cadd5b1a447763903b130f1c7604c75b26eb9af86b7876bc464741fb8d77b35edb3dbc91ca4074b3713)
(br 86
(pk 0 0 0x0)
(br 26
(pk 7 20 0x450967b6ede5df9ad6ccdb95e7328c41c62e432dd85fb46b6249c371cb1b635cb9cff9cd5648cd881f0cbe8fdeb17aec0ec31afd7ba7590b9b222adaa5dc7d6d24e2f35a83c32c8fb3b2f9ab865dc29b225d992fa75f9c7a18a5dfa6672b7d66ac3d9109b9f3b987341335b6d4adb9d)
(br 17
(pk 7 25 0x3ae3e974453b66d21449d6cabeff8403f5afd8630eadf38df4dfbd2cf0494ac496f3f5ada6910f467dcfddfc4597d1225b87cb8c4756d2e33f8ec03b1d4a3af1bf256dfae7d2e879dc72c9c883f739ab665459bf021c2e6e5f6bb2ed1483cf6dcccb61fc5874998bf1c65f39272fc5fc8986694a32c9b865f40e3a2682c5b6b3f9be98d1)
(pk 9 34 0x31d982469456dc2f6204b912c1c3dd8bca5f4190e8b4d122f32b3d6cbbed6dce724723484b0ca2c5ccb6d533039cdd96ccc0f2e6a8426fd1542de4cccadb81c911b5a4cd6ccaf39bad637393d33b03ae8d65ebb04b55ba9ab93be5e72fc86fd2ae328856dac6447d71c9b867dc4c0ecefe148d1bbdc93d58a5bb35c5373ec90bcbf863dc3db70916d0fcf72fed1a6950f3285e6786726b1358a67287b72a0f1cd0b6f1f432cab0cd2dd8642f739dafbf86e25e19c948d9ccbbeb8be7e7944373391a1788b6ce7687eb4b08658df6bce6607498cdace574a4fb97655de79d89f5809ed398efec33ce0e729d80f768a687f598b9f649dcb679d9916e40e7947f40b9826773cf26619955cb8734b912941aa5739a614b9ace6932fa76bb016befedb81230b49f87e5fcf6e6370276d88bc2f6b70db78b3dfd059cf9fc7a5f409b1229e51dd6f1c6cb7e91ecacba6b7540edb9d)))))))))
(br 115
(br 175
(br 152
(pk 8 24 0xe2b595700bf4a41ab1c42362ea2eb699d7c9c1dade373bc9bc247bc5cefeb5bcc766e1b9b1cfcb8daec26b78ddd6427dbceb7cce5f8eeb2cb2c751bfc262ffd6aba1fab8023d8dd77f3bfd42e4e134d5a6223bfaebc239a4d44b9fafe739ed34b2af07643eaed6f35697eb79edc54d2ae26377fbafdc2936f5330faa1177150f75b4d5f564b9566b5e6d942fb091286adf62152a897943fbf1b0fd8ef8afd1783b0bedf5)
(br 98
(pk 7 24 0x230cd1adf28ca99576659cf156f9725dc55f8a4b8a532ec1e1e8090f25ccb99c519ff285acd5d6f2225c06bca2b3e83307d7bfc23ee6ae6ae67ce1cc8efecbf1338a326e0ddabaaeb3e731b4ad34bcfd65bbb269b7fb5bcd5dc5617f9cbddd76cac0de2fc46694d5be831b17ff75b0df5f79ad733ddf6e714889d66e39a1f43cf37a975992ddd802567e17e2441bc6cb2ef2b1b8d)
(pk 9 25 0x2f375bc9bfde49ca36b36ffa0068c266e5939835bbf899602c93bf52ec76a5df464eb435b945744a26b6980bb650a8b3285c5c70872217d1bb93082faa16ffbcefd5a02db954a016707d753589961d3aa2877d528be1e5dffc747c9b750ad0fc6fdc36f70de55cf97b1c55fade7b3afbf587eeb659ab49bfaac9d5effe0048e04110feea55fddad3dc37bac0206f3f733bc13fb8d0230587e7ed25917b9c5196878ecb8d67f5bc5c2fc2f65804d6b6360ad3afdebcdd9cc2ef26fd137dd53398ed234b929232c3f2b1cb1d067426ff3d27f434d1d321ed60dff4b70f25e88ad270fd776b4d66fb44d834f168908ccd6fb1e4d249c7f41907bf474e5df14ca26b1fd294247d40992feff1c959a444047cfabba96fed61d213dfdc515864ceea5e4576f225242620f1ff7e731b004fe6adbe1a112fef390f833497822b632b2c46245021306fe6c3d3e78a2b25cfdfe1ff58dc2e7147fd4ab1beee7)))
(br 139
(pk 8 28 0x3588e21eb178446bef1ace5ce3a34c6ab78c78d4a585340eef178be9a545fe6e639bf35864bebfc0e1739ed8025b3aff4d2ae29fb4b9a46cc600422663af639db2fcaa6b22fcfc5fe38655f1263804e6a473f79de36523c97f6b6de77baca68cb7ad8e97e19c7170a1bd1be515c54d3b73e73e386b0783577ad86f56b2c1be391d6fb5b161bf512297408145c73dbdaa02e3afcb6e6591bc3)
(br 163
(pk 7 19 0xa7078ca56bd4c7bfb373dd57d41d779bf9cbf357c700427d6611d0526915bff58d2ec24ef17f3a5f824d61abb3f075ce77852b0e822cf020ddd784ea1a129a1169834e5acaba3069fbbc0b8e738e73d83b3a23c08d656424edee9aa0b2ae1b8d02f9c32c0af387a73b483548c619ea81a25dcc35e3f35caa32f2977579c5e46d16e74de472f)
(br 167
(pk 8 25 0x3540404c850ad0d9f877f59518244ca380a02d619f70cf7e1dc6cb2cfc8ee60911efc80e5285ff118e6b7cb805556ddfcbf9522c752a4c35408f6731d6abffac0a053695a977badf5bc46ff0288cfdf2590b815cd4649b5afcd5a1a0d0f26e49d15d02111dc6e88659817bc73ea8322e548b569647495f6ee5974a6bc30291f42442991fdfe6b40b1dfd9fea31185ce6979a5dfc9d26a9d3dfca9173bac01ff06b993a4bf5dc5ec96124e7f3ac6688141b8efec1aa2d66b4d61120fbe725c35aaeb0a9173bbc748dc6d024bbace6814d2fc6c43fe779fcebbbfd58ef1f88ce6a30bc4becb22fab78dc47a57f8bd6cd6ab0cce9bb)
(pk 9 31 0x26f616199cd74467d67dad1e585fa49df6339088e7e23d1b728e6e52e0d7bc48ab8396f8b842391bfdbc245e75f7814e56f0b81235d6ab6ab0db7038d7dee71d0c9348c585cab8c9cc20224413f72ee948ea2613fbec930042132a6fea14991c6a8c89006efadba0d20f1d7791bccdbae2aad7e0d89d28c60bfd7f5fc81e9ac6bcf44891df70dfd956eb2fc7bf98fa9165bab3f83f99177b0f61fcf7f08b0fb6c31affa9d7dc3d6e9a54a131b297ad776f156e72fe075b63ade17b7c36f4776a4afa470b8fc02b7bab8a28d1dee3c859384e111f9efe6fa7387fcfc59d68de51b7aadd42e9a6446a0b12a455b53755bc34350348a9b7cdd3663d29d6eacf866e08f923f7d93790a5db9425de51b788d4268c74e78137d11ce2aad6f1ca937b3dfc1e9dc2e009902667ec9a44fca3ea04edb1d7e6e055da93ee5caf73ff06919ee7359)))))
(br 120
(br 139
(pk 8 26 0x30813292fade476ad9f665f81d15cca6100b2467cbe32b90cb3229ce6b9cfb4f61232b1bc7344844ca6b7e604b94d6481363258bb84d6e981f7d1ce01308bd4e78d517517f465d6b4d9e2f691cc7ea29d8fed55530a6d0564eaa6637efe8b44feaefe49d1a89515ce80f86b716433325bfca545b4632afac2232ddc5f122a231a4df6ff45b9c3a6cabd6944fe0f4bc61aa7fa1d0739f18c7f699f7265b66c924e2f12a884c048b3db5aa2af2f94b0804e71ce4b123f624a428c319fb6af1b296b5fa6b6ef6f1beb30767b32b56adea31ce13c87bd3cf371be825cca37207045996c725f57e35c596d2dbc9f3da1cdb5c97c0e1966b7388e6b84bdc2214738220f8791)
(pk 9 32 0x746476b74d3c326fb7e5199f0ebdbbcc81544a286bcabc17da61eb864fe31b22190eeb8773f7d955a1a0ce1c5b0abc33b4434b720768ecdc0d33374736c570cc866ec16448eaf2cb775a61b5c141c04f0cddb4bc368efe54b5181c37d77f89158c2ebba5dba474588cb2733ddbf6c25361d3dce6e7f47b9acdc7f5ddbad70cb1d3dbf46d740cae4ddad69a5d771599dde395d06b6b351c20ce1dd2fcd20ac8c181b07aa7b98664366aeb48d41f226addcff15a19fb6130b989614051a3bac60deafab7d6f0d9f86ffc0b776135a8cdfadd7991830ca6dae835bcc2e7ba3937d167c45856c4f5a837ded08bfac95bd6f99adb74655fbd848af6d229f30741848cb84c2bf80a1273dd30bd8ddde7900d43b239997cdbad17eca35c191784e608bad860e37e72835128ea85090d9fd122f778e8c2ccdd48644dadede4be2b7ebdfe61737e03eb9acbab6ef699650637cf))
(br 110
(pk 9 33 0x1061cf087e85365fc1dbe81754ce83099673b4379136a0d7483c720e841b2973cf19e52e6f612db8e4e81474dcabf91f8c68d412e563122a37bbfd26321a0a470ba05164766b4b9cd8259119ed9f6c837db300e3f2386a8cd65f829944c5583b9f2385f544332db028842fa8aa2bba94bf8cf8f2d5644cc93996efe3a1b6777894b25bdb860d7c751076d5c7a477dade89778c67bdbe7b0470a9049fe8103aac9640d18d85dae5d7304ec7029d38a93b22071b5296cf6c8a6f1b112e8f25be12ef21a8b54cc5da13208914e6559564a49ce8288b4567c1d25ef34df24539195dddec8db1cd7768a4b632ef50b9e78838d437f31b8d2965f916d6c2a2ef6d1a2d992385d774097e97398d99b55910896493b68f2a233e1b92bf4a70fd238a6e291238be815ce6594b8cfa6af940b3d561a832b)
(br 105
(pk 9 30 0xe4c7da6557b22a333aeeb5d8fedd6ad338c62b35ffd63369226b8b9d65f6c164f166fa2f6d7b28c32f6bb9ac5e245d6da3f45809b6df2bed7a84ddfa1bb22ff36ef293097ca4ae53086d165233e7ddbea36458e5fb906ab7bbebcb7c05ddc656b0c62f5d0170aec567b0fd5e22b7bbcc843b714b859d42778bf5a616706069ab57eb7937cee73bec2edf4b7d1977ead70e7322be7d6f83d15d59b964e609ed00b2550a94ce5237861f94ea837b621ef9db4df6ac6a6adde4794e4dccb846af599f2fcb702972dc298133dfd950649c5ed535625af8e3db546d46b7a04d5a6e4a28eacf6736bb64eb7a91cb1daa17d484e662124e2f77e6fc7e4ad6b0f3eef0effa2771673290a6e2173ed509b0783b41645358fdab954ccfbed02ccb295dce6fd0bfbc259728db5a321bb414b4ba84b5697293d6810b814c85e371e84128168d5cf838a56c4df5b6e5ab373ad9675591a58ecfcd7f90dc7352218ae39b2a76b7984a3520bf5f1cf29bbbf5bef0fc1cc7e9)
(br 133
(pk 0 0 0x0)
(br 203
(pk 1 0 0x1e9)
(br 65
(pk 6 20 0x114badaf28ebdbb46e7b1ce370169bf413e93d23f82545a614ce39049b6e9aea409d5c22b0f48dc734cdcdf88d916ee78cfc27911c6e01395b075bdb7)
(br 60
(pk 7 35 0x578b25fc864246f5be49c7ff48cdc842d2a543ce6675dc4bb415422f02b55ee57758c2e245fe8b3ddd8da590567ad1e4a4db06b78cc1d911b3087590aee8b09d45ae73e130853644b91c8d86b9983d9c734266b61236b31c8495b745b3d3f35dfce37907aedab567c8a5fc32d6f15ed419cc4a67055081cd22fef0a4699c6ed5cf0fe668b449ce0bb7)
(br 127
(pk 8 25 0x25ed2f884c88857723cde28eb4e70a39f3cf9802ab9be722107323122eb281a81eec5243559c92c5201830294888a5ac5641dbe0dcf03814d8e7f62885758be9ce6739f9906070d19f6d45719bb0d252e66b6a8c9368607714ca1abbf807d148b64e5f1e4ce07364de33e1a965fd65b5ad741dd976df9e903dbe42042e635fea2738ad460d018919415760d88ed2edbf028441dad3fe25aecffdc2dd)
(pk 9 36 0x12d8ef481dfe456ad6b54672da027f3f4a0cba5b3e7bc34d98f2726f56a507697106cc797b20c84d4d02ff004519fc1f586e4b0de0bd4a6fad19d53ab77badbe914631a6736ddf14daa9752b32c226677e38bc7916f966a99a7564277fe8346355f3fe93bd567c95220d5fe590ad4b196b4460deb1319976cef6b34915a6bb8bcbfb5459211e5fb83c1339d06fb18dee19f788515c67dad6ab70787e1bc342f67cef0fc85ca6c4de676c6663bbda1ae17bddb7f9bb75fa36ce7a62c670720496eb6be78132dfab6ad0bbfc6d63023fa425b323cfa4b716dd5da2b99c2fcf03b985d9bed035126fa63fb54cadd7e8d81cfb830a3d9ac1bcc6f7ccdf965fa365b0923772fd33cbfd27146581c1a4335c188377b5aff58c1bcb236e574b6630e6d908633f8c7daf9ea8ebb77667146377216bcab114f6f58d9a516110506a070686f775e73329ca926f5d9765d192197da40eaf1fdf6518b1b05449cfb73acef3ded5b679cdfa0a376e95e1))))))))))))
(br 102
(br 122
(br 139
(pk 7 27 0x19c846948e3b5fa31e6b94deb2c12958d6c64e422eb665fc7f05d74c7d531dce049b59de87f652f56dff3b2d97516dd0f94bacb6cfa8096db65bff6a8dc8b5e7cc336f3c2ed8d9fde048e6d9d53b2385d98357f67bfd3e26fdb27da63c85cbf99c8aef6a9d598516e9b862fe173e6cd93e706b3ca5dfbceea66676383e0ec3778feaf5b2f)
(pk 9 37 0x896613e7415bea6f9a4089def87b3b12c90ecd1fc691d5d0159d8d54dc421db83a2ae7dfe231592d67d5edca735e974ceeb0f9785dceb33487db777f5a1d6531bcdb37bbc0927448874887686b98ac6516a353aa9a1e5e4c9c70e96faeae239ff077e43456a76fa1f7fb481d5bfe5bea6f85692d16ff17d63b91226e0926f5e77c151953bab932a1e4f9fc1d710fabcbc17cde1d6defeb4ea377b1c41cdaeaeb4edae7b06a3f87c567515adc8c1fd30ecd16f37b1db0e283073c8e76d31bcba69358ac8e0aaa6654de1177bfdad0fea8db83afe34ed8b9df6dcd9065e8e97874ce074d77eae783e6ad339d32829c99b6b7df383afd0d223ca6fc758ddf2dc8b0aac7c56e5055a5925fc9f75ba87c2e36ef79daa9b8635dc49f2957af5e52bd3755b47904535c822ce6d450453598e7f389f0ac90d9fc63b97fba8ffebb42e7b1c73c576cc758c2f86639ac3e7399c5d1a39b181cc7b64defd9252664dc331f6828d2bd172109))
(br 106
(br 133
(pk 4 11 0x9eb663b315bf4e81d76e911e486ef)
(br 105
(pk 8 29 0x7384412845a64fbca837eb6bda78ac2a39cafa72e2d683ff7eefe9befd349af765d6798de73e9e3ac198c38a7b3e11c6f27bab5699d0f32868547fd513fbc726543c22139a4522f9aee5e5a61a4435ad31bccefd77f1dd225d4ef4dd713960f57d5e98deb7d6f2784537d4655c2b563122ff0bbca1f03fdfdaaf3767964576c371fb680b3d9b4ac131f5294a0ce7ccf42f3bf59831bd3c539e1fbbbca9a9745dfd6389471153933ad942cc73de87e7f2d02addf399dfa83778dcf641bbf854a30abdf2ea9be5e48a7e670f9fccc9ea10b3873c4a27c6a34e387e75ddb7e9)
(pk 8 31 0x6d278374fdd60af6d813513775fe62b6c6cf9bd874994d7c3df35e94614f5fc1eea9aef99c54bf48a6a93c2a0e6093fdeaf0e7f3d3db54a5a09ffb9e65016453381db95ba37578557ada4a054ddbafd721ccfdf2d50f9cae80aaeb98dcce2544baad81d772977b543e6ea7a19aa294b425fd77ca5bd518ee1a372c87b4f30a951a2c772c80b77b557a0d3703b775f3c2a727157b69e4c20d1f831022352908b5a27fac632d40e7bfc56da9e5fccaf9b7299de91b9155e833938d08376e8a8b42d77b9f58d14dfe1744baade41e6379157531e5ba3715b5b42832eb302b6c9ec22d3f87e894b431e12e9a46eaf219846f062bcf6d3936db20bdd2d8a81a2e13f7dd81a43748af5de3ce78adb507e7)))
(br 98
(br 186
(pk 8 27 0x1244527f75427f3db68489f8e3be12d73db0b694ea854423a1aa743e9bd427ff49b43f06168649f4f661fc75ac252ad13e663a21c10e99e49bac7376b4614f0e928846e4b53b6badc43f3d343861f8feffaf0d05bb8a78f3b70245a6b190d1ba0ce215612cb25df6199838d7716d37d049c9ed3e377f8bf23a2de50e9513d93eefaf1c8dce337cd68dd37ce874ca37c90df0c4fc26e9df71578914ec71c91ce161a18d7712795761795f67b27c2eaf25bbdb4726e1f3fdb)
(br 226
(pk 8 24 0x9aa342af6d7a4bbb1812a33445655277f84bbc919b92c6513c9fcbf8e87f1d03879c9229c8ace7f381a747eff0fb0d469be739cb08ad7607891140e4a3301cf3b75b3d222eee3f9d23b613bee40eb7a241a827f3936ec3fb58f2db9e9a1371b771186eef481c3e325b9bbceaf09704a25b3b16c2496896c6699d6dc7f27d5e6fbb4329b441ffd22ba12fe8379fbc5bc316c6ed07ac264dbfe1daf7781d0609296a8491d519a3f894bf9093474097a4f490875c43aca43b604a29dfd53d3de2b0e9c70c9b42124125a7a4e2df54a3ca89499592d5c2d69360c0907c7)
(br 218
(pk 8 32 0xa41ccdaeaf6ab09ce5fc74ca36f390db4567234327ce175da0b093c8fe9d82fba27edc4a61b679cb7866e08cb78e5b371a6b39c73ba2518feceb0fbd8562ac9c696bd3dee29e76dcc7b661b5846567b05e862425193b0a8b24cc327f79cf4f7aedb70e9c45b6cdbafe61831596db7778eaeeeb4591d87f3627e39b986525b3777895b71fdaa34969dfe706fd8c9c378f384b0daefb11a2c1bd6c56daf48b8e2a2c7199d0e9685d765ff74fc32648d0f55edaa56eb046ca5de9ad54181cbfaec4a0921)
(br 96
(pk 0 0 0x0)
(br 202
(pk 8 28 0x4cb16dacefa11a77a7c8ec8bd5c61416c304a8d8e264b7a5483a5bfe63cec7fd08f4b60ae12bb11a0b77baccc4adbad8478ef4a2c969d97f41834ac3a3dc13fd43f635ce9c77413dde5adbadb0c654a169da71704a746dc6b88e36cddc53bc29bb397d874a1e6b39c2245091b9984f9c41a8f5c5069bdb31c12371905d482b9845bba0481de9419a4e537c6ec72ece36d864a3f82fb736ebf8367f27db7613496f4ce58ec33a7e5db6e32db1f0e82b5c5c5192feff52b545a5233a131dde3a4a0baec1cd527e113e8619b8ede2472896b5e9088feef2683b6fe7)
(pk 8 28 0x1686f79cb081c2d660f4e6d8ef1baad2fe50894e943b70e9fc0d7fb0874fe5fc0ed5508f4efcbfddb6e0595e9a2d0b757e2942efdb7278dc86a48fe15779903a17a729f6ea485732d8666579fc6e94c4232b5d28dbe6582b84a6058f5b74193dc51fd347c17fbb27d3a84a794c2fa4a389085f55741617da48375702ba9704c11ffce0d10adb6ee2e4883d8e77add3e5b0f5e71689f420729e0c6e6335ccc5637297fb1c2e333a04f9c43bae2adf58d465f994b2471e5e70a89b0bfc75163632190d37118714351379db758d48a4b78e831979db7778e99eae778242af3b6ebb331b194f8c6158dd067120ec60d475e9dd0a4b2f149f3f9e961afe173f))))))
(br 186
(br 116
(pk 8 27 0xd53a27d3c4f94d6ca509418f49ddac319e746e835b038299ae6ba7c4aeddfb3f710f2fb3270dd7127d6eef1e5fa5e5078cf219ba9f4a69e5d1d53b6bf5de5a1ae753e71108dc3b5e6afeb0c3bb473ff67f1f4a52ad09ffdab0ea945aa157bfdb56fee4e0ed4e371118ee4796dc0e097e90c54711d6186fecdd2fa27fe65bc9fda7a49f6d1536a1875b6bc75b8fe8f98abbe0c3884d589fa1017291d2a2738ef78cf814cab09639756c2a5a55b74dbadf2b6c72583b2fefd2dc7e3a15a9e5229f49f302caba2d063738abf3e2987438eeb90886c0b125fab3ecf13eac722d03b3daeddf29b5cc0edbada9f1c4dbed33cb58eff2eadcde43bd)
(br 133
(pk 5 19 0xdd984465163c92c9efd292196d3e71038246d2999d4ad5)
(br 105
(pk 7 22 0x184d9fa0f9fd7aa5ef9e9c10897a112d1aa2a4ae7f7130bbe9f1cfad3571c6b9828a7b6f46e5e6d89f09f67779fd3df37ceb914ebcf4b98c6739643eff2908b68da0dad278b5c98fbe42ba9bfcb727aee45358dfed5151227b2cb5afd0df1c2e837a4a43fa7d989fb72bde9610d297786f6f3cf4a2db7a1)
(pk 9 24 0x25b44f957b7d26d363757a0c61fd7103ece8b3f81ddc40e231cfd36daa4b7e8dc5bedb09deabf4ed1b41fccf49be8b76998fe6d4f81c127e3684999bedbc917b84522b797e365bb5a07458f271db8215d3281db7a50243f96d09f3cf185651a8dccaf1bc0e73390faf45ffd2ef02abaf487c8672ef1c48a7b435aac9c2073fef45d66efd47be2355d39a1f9e1b5c46e6b86f5e390aed2571a1fef82b0f8a618df36487d0d86d9926ac3e9436fd7d81ce60f807bd331a4b18daa42c91f85c796ea9dde37579492257b69c4c2bd5854ffae71758eeaf0392db46ef7ed8f2d57e8ce2473de6ac3cb792329fc65a52de794b6e9f19d0b587a42d31fcc5bb38748cf176dfa52db9860c8a2da7c1c5b9b842370d27d062d29648f2c7726dfbc10ed418dca46366169c5ae217fb6868dc0ec9419b19ea86ab34534df39c797ebbc6cb5e96dce6c945b728dd07426dc9fcf4f))))
(br 82
(br 164
(pk 5 26 0x1a4b53508be62b5d998bb4d162323bbe725909bd2711941bfdd6d73ac7d7a37)
(br 218
(pk 8 25 0xc34f5b1e4f611308f344a3c9dfbfb54673918fbcefcbba5215dca54d1293ddec30c76d77c701a4898f1a9cbbed6251fd772fa128d66e35e3bed56bb8163bcd98f86b7daa6386a594df5dc9213e35511740faa0d16f447f5db6fb941ba658b7d6d2ef0bee14b94cf9228a35c99d833d6ab61aedb7fd1f7f2da06cdc70f9ec6e52bb77b6e04e1afe6d2db5b1ef4c71bbf43425bb5ee79fa3fb0daaef18c4a2d295e8b84a19a2da51c93245cf49bbbf6799223e71e9523cbaee2ab14b9bac29591a6b96b0c75d167f9c6baf3ac6e560d1789)
(pk 8 31 0x1aca45abb1291c2a371c7ac22339e5d4d6499ad89fa66d46f164e51660c6b7239d3e2ee4264a7c6a673cbcf844663cb1e9413b2916a546b86109cea51dd922e151a17ed66638a7ca45adb8543615bb1282b349229ff1fc33cd99c2e2a659683e8ee6519f0c8a344918c2a25156c160fb242a64cb2702dfa58c5fe3bbc4226dd9b99964f924670dc6c9f6b9e9cf4f13fe604e195f517c9c27f8aab3246dd80b034db8a1d99ffa09a2e0433b59344b8e27e4ed18fec1be2b69f7996476d338a9f17d01624aad921a8130ff45c638eefd33854bf3d8dfdac624948ad160d44f8b98663758ab5cc23f23f595f377ecf088ddb7ce3edcc4ae28c9e71f4493d76eb7c8ab4233b51)))
(br 96
(pk 0 0 0x0)
(br 202
(br 182
(pk 5 16 0x138e8a9ee0cb240a919c5d46b7d17820baeca47a5bfb1bb74b65d7de38353ecf)
(br 74
(pk 9 33 0xe63c99cc7679286ca43f5fa0d84f671159e9ff4082634ce53f59ba7f28598bfdba788b4f5be8e0b7766f07b73c720f75ce129fa9c99681418dbfc568fa2a69bce7613385a64773893e7b0d025cd77fb0eb5c54132c265e3b750675942d12b4944b1cd161a4cb0fc2502f2ade2b4f1189706ba98cfe79ec2b7611729cd3d488dae66ff615dc2273a3e99c54d1613e36bf1fccc2273b086ef517ba2fd2baae2963a2dbb023212f8a29dd7b0cc0ec72d2b0ac68b94e27e3868ace272c26aaee5bb5a3b9cec22b679c5e53a5d6dcce2407074564b8f867a4567b1b3d386717d9b8730bcd211e9cf418f263a92caf4e21a7d9dc3b4623095c81c72560d40bfd8e15794b2232d1cae817b786d7e292d4194e56817943f7114a38484f365227aff6e27bad123d90b30258456f4e1d8c7154b571dc4faf4bf25b93b0aec1e4736f2adec34d43beb89f7b0b55735d641d64ea7ec3615639ec2ebd8b1cd7667eeb5ccce2e192d7a29fb2ae7b7113e1712c49afe94187e561efe4dc6ba9eb0fb367e31dc44d84e7339570b8ac37ba4b75c0902426ba0c6c7b41a90a853762963b2f5b0cf29dce713c84c3b740906563435)
(pk 8 27 0xdbad84cd32d8ddb71ebe666bd7fb54375d1a44d12493ec3b26e19f274272fe4b615c8d50ae716aefdfd29a2c1b12ffc16b46efb5383b41dd9356d3e4d04e78fe02669a46ef48ac777782e5a29c2c72e82675b726b389f0d159c6d875ce698b46634669f10b0c54522788bbf3c7f077521a6727c6eb1fd8155229094ae3badbfc568339c2e63d8c7f1bf14fc0447a83449241266c377f9c2d29f5c9f1b89f1740977d6048febb75b9916a4bd14a15cb7f38a2c2f76f92ad07aab97a156929d02bb1b89914e57187d3e7dd22c5aff795d63b964341a75f68913d3e16aefbc5bd3d9b0cc73304b3df61d2e277b1c12ca27edc1bb3739de7fa1)))
(pk 9 25 0x25022a6cf1d0925b547f6b9c47437c272c36093e2a71653a2ff433a7db7dd1bbb733738cf83a6609678a9dddb4e4d26d035713714e193e22cfcd3fa67aae5ddba37d71be82668fe4fb6b72bbf6139db7148b49f55cf2263545f41a66d5136da10391666e4713afd73e2b43d82c327ce716e3874714f6a92c6e3393e0c791ce38acbb13ec61229168ac745c6aaebe6721ac7f48d60e04e1b28ddda8cb24f8558ef497957af4cf370db97fb685acce71fd86dba0cc626e78b5aedad57a47f338248a73b0ce45bb30a82abb378ee2922b75637a4527b6e8d8adaabb3a049fcb19e40927c1cfd13f1f3d4913c0e6e30793a74a92372ae82c8129dd4ae31ca62569d2c8daed0f0b45c0e665d8cccb5d256e7af4727f05cdcb1b3ff44f7a4c622e547d9d2d56af70452d73d8acb26658911d2ddd1aad4f7a4c2baeca74e182f29e5b425379743a137227ff4566b9b8e7e91191673dd0de6a6ed24fc716ddb89a125be19282e393f05d74cc6e738ad8eda6bb8826345dc204e48fe0393f6e290dc321))))))))
(br 122
(br 120
(br 123
(pk 6 16 0xfd399f3073101cbc6b39fbd7a2ef94efc18d7aa3bdac12f6832c94b277d7cc968b328cf34c9f4ad9de5e795aa0931bd1f059115eb9de5338ce39ef754bd65355dfd73bed9d)
(pk 9 26 0x3fc7c1592db9cd5e4b7780e5fc0fe6fe9dff93e2599294ad076af1b1b8626e1bdb118ac6f57b185fca5881e242fecdfde5a7f72d9566e3652d500fc8c75a61948d01f5c538f9481f29626b5fdaa4b794ba670600b1ad729518acd6c9229aeba66b6371b710cc2b62b677fababdeef94486d8c8ac96b848157ab7c2a0730c240736673291465c95b26fedcba61b6eef2eada58bc329f45b5cc31b7b90c5e7bf92cf6d737333e61785699db05574b6c4e66ac59bce18642fa4d699a9170225dd504aded1984c37da0dd9adc3a5ad1edefe33c16df5fa179b2db8bbcfd04427ee08b32de49ac663382cbc1bbdadef27e8e91fada2297054ad0d7ca6fb24c8379be6d13ef3a440eef055dc0597f64b79336b4e77d2debbfb5af915f44575de5933823b59335620d6cce65bb25c91415fad69ed16ef1bf280ac7a49cdf8e92fc773db6b117bace267796f4ca07a37fb69bec9720a5fc93aeeef338675a0acad3da761d2ff7e9757a37ae4e917b6952249ce751aefe03cd4ca722499b5de538e18aa6e717b0dbc89266bbfbcabd6bea862efdf45e67277aa6fae2b7b5c2f9bef2c19d))
(br 156
(pk 8 29 0x9a5dece29b5672b7be48e8b75a95e50e2f636f37dd6df43d89b25426e0162e473903adfd88d0e6eb7baf004bf57bcbfe4f8770ba936e3a725b734b9c4ce13759956f51bfc9f45b0d5e52b206b8919fa2145be66e4f949656f38bdd4a74ba17125463c9948645795866c360d7b294588fa85bccc0e77e4b2795cc8ea70d3d948748da95d42ea3d71c995d426010ad4589157bcaeb0fbfcb72cb0dad0bbbc6d83cce1583ea992b1ba849355e7b61965ae52d51b08daee2374b0bcbd9d69a9c56c563f4eb9c87b583e790dafc07bb2ee530f66d9d89bef94492192c1dc97763a7b35bcac75bd70366b256ce709cf)
(pk 8 29 0xef8422a46b8e622a6721f415109d4db65d884d3f25b4507b373988edead218bd0ec6580ec743c15352b50781115b2c715bd726a583a66f188ea95aa2e5e9ab6db9c5e43bd7de315b34c85de72ba3886c567486456d04e1f47b1e5060ac734c857a4d67b70bd21c74d11a0cb60e58fbdae0919888db0c37996d5470c7bc22bf8f617652ec0eef0f2836211194242eb6e4b778749b2c98dee783ac5e9228242f4207edaac11bd388c756823fa2ecb8bbd649c55b16ad7eedcd5bde0add648f62111bcad7619c92de904abd92455fc63ebbbf541d15651c42a8e3f4e81d920125a1e0977c5d656dc636ccf9e20ced0f5)))
(br 118
(br 120
(br 98
(pk 8 25 0xc237e4fdb2fec96abbe045dfa92c5df4b9486f9b54ca5e5b45037b7dfbbec917b91ceb7b5d846edd09bfe915e1650ce71b7ed9ba11329918597f4657b9b4c6c2fd6a8bc9311153a16bfdae650f9cef9824f4db4df17f4896f3c9ec3aa47a37024c43274bc8f363219143b842b447a6d93efd6496ce49f33bf4bf8bc6f634b2dedcef92e1ea0b5b6ae3f158cfb4bbd1621915bbf3b2599449ef)
(pk 9 27 0xcefd4160ec5f4b637011f34373538e73a156ae1d1fa74dfb5493e116926cdb704af43a01b6c92d831f7ce806896cd6014310d3f7702274125edb1fa8cec39cd19cead8fd923c854bbc9fd90637eb777ef3bdfe5b1d1b3fe88c639adfb94b7d77a76fb17d64ddd89347f9c5ae5345494d20ca7bd14cb1889d218299fa0efa56c12ef2c6c41e9593e0d45a36170092bb7677771ba4c7ca212ce7a74ad4e9bb80b09d35a20d5497b83dd5ca65c0f65c447efb07a17ef326532538a60a24cb0b8cf8357ceee4b5b04cb8925389df68a6326a63f318f9d38fc1d8e56fa099d06aa4a574ad7b9a9a535e42bb45b3adb98948f266454d513928febbdb47e83c73258d85ca5065fdde6229578efc2b265569f96fe4b66ab115b6fb9e931730fdc8c6767a69274f48f9ae8e03b67922d2f))
(br 174
(br 127
(pk 5 11 0x134d6fb9752b0bf4792924eed9227ca4797e963a485)
(pk 9 32 0x6d19e5d172907b93a4c334a0abb9c9cbcc22dfbe6945b433cbba8545e0a65f494a0a178aaeec7be04fb463008bc2abb937faa4c521a907a78c463b5c926ead605e6a6b18cfa4d88c66b1385e2504f355e3201317b9dff37efa53b04ee705fb0da3d58d26c4caa71ba6894ace2937cbd4402734b97910af7740fa41eb7f3a8cf87afd4edf637498234ac9320a0ab584f9bea334c3f3711864eecda670abbef48bc09a7bbd02975d9aca49721fb0658959df0a65a48dac5c55da7c5e49758c5e4f485a2f2b5ca2e4461d59258166aecc9acefddc05fd3496b8143d1bed615d92d37ec5e43ac57735b93907aec4e38abb8509a8b752e54530883b09d6fe9a2a26b6852b179930c76978c40df2e31b185459e284d02f281315d71ad477463342452dc4133588c9675629fb615c3c429d233e02c792fe1ea2d92ef814da635e42657b3b93b15dbe6053a4b124158e85152937725c15f2bbe102cd0768a29aeefd648dc56bb0a89c87bac9856bb38bab58b1dd85ddf75a51c5d5de9fdb8273dce8ce1e0aa6f2dc8eea87a913db54943cbd84962fd9462141e991ce0a6bfd2e87514b73b135ae9c453c89fdd2d))
(pk 9 28 0xaff4aeedd4ae74e6834b96d875c2e94c971f3093d482bb46edb0a0753157a4e294c5f67495e126d3140faa49ce9338824baefca483d2999f284736d14b1a7c962f2efe1e05589c463b4db6cda4b43d07b24176e2bedb29560a4fa18ebb71de6762eff4896d3d85aa02a75922b1b324243f57375c49677d9455d5e1cab6afefcf495e623b9ce0fed152393c9638a2ae20aabe14c5bde8e23733805df0adbea38b75433b09bfe9314a7d4567123ad87c3d6493c1e8532815e4a14b84e4bdb8a60ecbad8c9ae6934bc84be483287d24d5e8626bb73589750a6f48f49b7aeb4e95aa197353da01368a8144bed9ac237008c615af3742497711b564a4e2014b38aa17bcae377ab8a130fa29cec1d46a6725825499718c636c2a01f9bb96dd473dd7eb25aa87447393e4b73e6df688694f95b25995923caf42add2f14216ec42af56f8145467fa754b84816bcca757245611bef55d3bff902f4f34158a6315099584e4bc336c2c7d52bbe73a49a4dfd50ddcf9b66a6653a02d3baa842afd3881663b45319430b27b049c9c5afd4264ad0afc86c7c04f48852e989a987bba0a8152b4e52999c26abb577e97419fa79add09c37f408057ad74526fb2d)))
(br 110
(br 120
(pk 8 29 0x1f21848c313071fa299795dfc5f65c4ac97d877c1c2429140a75b725d7425d335753895f61a450bb325c8a7452714585b72e914ce5c4a3a0a94d2bc4893b0cdc33fb150d2668a6138f2d31f889ed37b0927228dc87267eb3ce21e409fd17f0a2d07159eccf674199fbe855fec93f688dda6452e8eb29a6c11fa5d4e5109b6418b56fbc191e5de2d06a14938442a04afe33e0725cbfa1827c9096ef5fff545c9298633d3fae7d773da6fb3ce90d923c8adde7e8fd983b3a497b4692d04e0e8af7c28ef07c30879231b04effbdb2f)
(br 156
(br 106
(pk 8 22 0x52a114e127ce29e453939974ccc48bb67e8384f1563784bdb9be5b3f21b248a72fd77a854ad53367189dc73f9867c715b0bbe72508a937ed999d0b49e62171bbfc154b0ee56c25de57228271f33dd8a43dd2fc515e39d2288c6c4fff1d25fbf22995a7c579503e8758e1122995fa83dab567cccb4d7734a64761ba1827f99f2416a5fa8b0bbfc6ed539bb31c4f2ef5f3dfed57e99c8a7266734b2509ea1977a4512d7a42eaf7bb11b93e710fc685)
(pk 9 27 0xd61ae742e9e091ac7413b72e623721c6a284743bfa631ae799e2910999c915171aa5c563a3e0efa4cc12622d3b86ecf5f8fb6b399145a071d97299f44fd17e1f05b77fb3921bd216abed9f6e20fc59a60af2e3ee9cccb71fadb58bf3f4429f4a1c65d6ce91427fdbd272626ece308ce95d3c3e33e2a6d313f24bbfee79c9fa743d1dcc4421177916ec130d67115fd989b3ed9edc10d4e1ea85fb9e732e9a483ce48aeffb6dc22fcbedde41e3f6b3ec7cfb8a652af262a2b7298cf072299b049f34b4d42b6723a62ef7eaac639d519140efd3313cb5b75b391594424a7632e4a083ea6fe3b7d348d9d19ddbbea32585ae47b2b0eae86c5e94070960bf5de0db8edc3d315587d6c547246a4f119ec42d308cf65f8dd890c5624475df35db1b1f6d7b713cd65fd4a457e9cb6ebb50a0f12ec40e3aefa95aaf4a56a86571dfedd9869b62b0fb6e1a15528f24b36eccca216ad10c5c43e073292c42bb11b5c9f6abbef48b7a1bb8a1362cba447c7e45610392c4b6672279cdb1f74262348603dd9685))
(br 96
(pk 9 29 0x6f867e1f8cb1ce2233486b136edccc3f090a810fadfd9246bf217678bfdc22d74092dde8fafdfd7706899edf27cc1414c73cf0692f3f47631db83d95a6b0fcae5b250a8c9b6730ec3f17b3db70fb24e8cff9fd0d2c44a94d86732e825354083b7cb3e941c5cdae17158724fa771475de1705c74e6eff49adf245db6c8d55e1d20aef6ae214531d22907d0eae96c1c05f73252a52d91a9ee1aed0b915e51d153458af6e4584dee1b5f8cb8b9e1224f2976b0c748a4a189c4560722a2cda7115bf57ef28976e3982f2ce268a65dc84176814748cf5e45014fe45b9281d992df0735db9be1a6d98fc52967978736d063f2e36e6d193d85ed852aef73a447ce645cae1bf84e0ec267be7bf5f2633e43dc9474b8a028e9da3cb4e04b99fbfdebf427027dedf074b31d392d979fa8ee5c39971f137c74b58ba8a538d3f6532ee6303b152d)
(br 174
(br 48
(pk 8 26 0xc73c2e5a3a1dcac0bcc79e2fa21333961e16d0cd8e38625bfe6aa5c243a8a3f7f5fcc58e074a6bb24cc64f814d06667965c94d62733c635dedc137f9fe286a14c32d7677a5c67fca24854424f9adaba9db713aee83d2b82702426a32f249cd259196231129270885221e5ac5e13b134b08c968ad3cf531bb3a9f3c6b099225d6d618276615648567319124d249daa66bb0b54a5ce80ee442fd074bdfa6641e67b134827318753e31a739c70b5143eeecd2629fb7a50241dcf31a53178eec93977bf52b894bcc53)
(br 84
(pk 7 22 0x2362f4b1c5262db9b19c0ec39e2fe5a2b63bd24764fa78c209cf65936d6184924f6ecda65ddb716cb9e911874bcad71242a1735eedb58ec333ef33ff59258c29146d4f18c5a4b67bd23777b4dae310ac284db031f7c3784ce2b6dbb69b0d6d8efd4b9d)
(pk 9 29 0x7a5e51b2cb5c3a42ae63bf38a7ddc36f983a0c3497edf73de51cfe68b091b8b6714f3a212de18621aed0e28ed2a2f3eeccf408d0e51d10812e6c3e4e63b32d98bbc6e15720231db7e4d85b5a6a4ce72039e44ab6529a47493b4f1c62cfef2df5e4131a0d151cf93968c7254a667c5adc536496c33ddf0d142938b9386bca9e3a279099f77b719c04915d88ebd266c3a50b5c8be8558e9e0533bf49c3ad21d97229eec3b630ae1367528be8c6d54a62d0cb0a99b25790e9084226fd299cc6ed93b70625a87d251776718d14c4a21099c99b93f7fd9632d9b8ef15d8dfe72c49be1a94963a5148c4350a9986b09c9682e8a4df054d2c5b7c71c9d6a85188c73cd735fbd86f4b09a6c5e515b691469c724ed99eae30b1f3c56da69db3718cb98e961694ac452bed3d16d361cf5b339b271de9f9eb6691d619be1dff18b3efc237a4592d6d41b5c9785719e4b4f0a8299ce5b58613c54e9143731b615ea998d2f)))
(br 105
(pk 7 30 0x13d4edaf499b1d9a5aa52f7dcfb3c56c1fb69844c105714c0892ab10bbd6c3d8980e38d2b59c8eec37796e3dc198f16279b98fe96786f843b95a2982884c3b6f993285792ecbbd0914bc1bd2fb8cc5e3d13ddedab72b85ac20af4b3c5eb63ec9)
(pk 9 34 0x1721a85864531c2fde77da6095ea9cb26215b62dc5c5304d771d26dd6fca0994337d29a29a2c8a83c50968876c2886db93e14b10ac322afe31d07be79386c864fa85868a646b6c3516c5d0609650dcef9bf9ed51dfedc2e4a68d73d42c922b1cdba182d28cc2d672fc3e151101f3d85eebbfd8858609393334b4c0a61177aac3e455b124fb2069460cdfb67de797737028e9615ccf058b22c9840d2aacf606a26690d924931f11b6b1c2ecf297e5a64fa7814c0bde6db7b700aa516c9af5a65b39704d6c2b8a5130ed9e5f46936e4932af5763d176d6038c76e0ac35391694127de78496510a0f36e0b14c124dd8576381df7884ca8622d099eb792333104b0d7a729bc2212485de1eadaeea164af259f1899dae660a1f6d779c969035e46b6cbb5b34b699d879209a2979b721829c998e3763909648265aa128444a12f5291a91aa84bf3cef0b68593aad2d81d064896c144921f2886c7617787ccfaa27))))))
(br 106
(br 120
(br 133
(pk 7 19 0x7a5797ba2c67371b6ab10b944339fb1151eec6df6b96c1c15b335dc7f4627bed3c8561beea3da4535332adef29c92dae077a57f01d0c7339fd7218e3f2f48dc3e175bdd3685fbc3177ed2586fe9525b47)
(br 105
(pk 8 23 0x7a4660c7f330cdfa337e39cbf9df0fa7b3108336de5356a999fbfd6f7c85c3e7b0d2b1cfb45ffbc93375b188c4ac1ff48ce8c3f8330fb6c183ebdb69b4f636dd41aab4546d0d499a9abea8d8b7951ead3357a7693610abdbca075bcdbe936afe0af79cf0dbd7eee2337a466f6a42b3fcf631bbe0762651ce151b3de9499b002fec35b7dc3e31c19ba02ef43b354ef9af84b7b11792b5b0afbf0fa009b907771df0ac217f6573fe9983e7b89805d6b7f419ae1fdd1505506630aad3f1b4925ca5167303a4cf66d0ddecd9de56f29dfd761391c94bca77c2bae1bbda4c02e2f48a42c6e26cfe0c6202ef6df)
(pk 8 26 0x1b85a0f9bb74e23c8d94b55fad2c2833be765fd9e06af718d29bbd4966fefd08a5c73578d8ddde1cd9d9fee7a4e6bf82fb40233c4ce73c82a523f39bbe33b9cdf84e339e68915cbf9abdf8306deb4907841f66c47a6d834170d22339e5ad08af5a5bc99a924a617b6d3621889cbfb564c2d5bb19fae46384d5cf32b1bc0e330f8ace2da72ba982e2aefc153f4b85601dd3d229d7cf149c5ccd35fc6623a5fe9aa7933fbfe6339aa7b5fe8906ce17f1b3b1e4df8dc5fd5cade4672d778ef2d1700ba49df075e88f6d882b5b0386a36a2e26d450151ac7085619d454962717b28e104f6cd32c5496117ccca0f2c347be1bff96ef43713796c65256fd20354eedb54ce17d704e8609dc85)))
(br 156
(br 135
(pk 8 29 0x4b89eeff7abce61a3d928fd4aff1d79e759d4dea4bb6aac8a40b0eb3050153aa5fe2ba11ed765fdad34ade8a3361a2077bd7e716101d9a8c021f39965ad578af1cf6f7cf795463bb08043e738283b0a99daa66072289ee246f398d8ac8c52c7053dbfdad6132869a5442ba16786f148db0abc4f2b75bf43e0abb7f966c614d0b935d756c299beea6703b4166dd613c1ffd461b297b07ed4d3501115cfc6837fef9752975bbf0d0ad125c0b0e81d6cd502cffebbb0b256089b00a8c7bfbd948f89e3c9bc816b78514856159b1)
(pk 9 29 0x31cf62ee15085c3e9709e1f373d21f9b9ee6fa5ed8f666d7bb8f234fe88c0d4dbbc1de857662a40ddef5c7977b0c77313985cc91a232d94b0937c6fa46c6fe1c5df7b1d216cf78e77ca2959036dbdebc166db157838a7fc667a684babb60f03bbf5471317f88c2e730f94896df3fe8c1d621b1bb890c4a52bd835c83755fa3cbbc46565b284c44abb7fbbdec0e36431e5853e2ec95c7c22f988d299160235e54b87e529f5bceb5fadf18d1ad9162e7a4ee7590784529a8cbf5ddfaefd72eebc39dfaf66be12fde95b3a5d8c4e8e763a7adc6a13f8e4a75b54eb4f2b1166bf5896ed8e311ae39e75825c7356a94ac1b6dcf9d0eeeb42a32eccdec1a1b3f5191c2e2345e09456f0bfc52b22fa1c44ffa13de93a3deb81d46ff4f9823eaf150278dc2539e39c6dd63b8fd760deb19c4cff4975fe454fb79050a8a2fd7f81c15765384dccce55ec34b))
(br 96
(pk 9 25 0x2aec7e40a61380b77e156e9d51d5e7cf270ba043ec40a602d6fe5a64cec25d8db64b0dfa376e9971d87b96d7baae88ea439d7e78a57e8c65273ee83297939996ffba653a014c2acf5b19e4bf55716d579d9b5747e9493dbaab9dbb9635b2e99e977a188dcca4b6baaecfc1e72719902374755d8ec7941a29d09867cfccce652fe5d60f41ac6a5508f2dd7e91daa150397aa6cf9e95e875c45a528a5b0c1e9e6ec32fe5dc2a539038ba5abd33f54b6af3a1d63d082dc75243c0ec4738b078f54a7b2df502d67c83ca4b79eccb09fdf6b54a5bf76a97f2e8d94e49935e57c1b1095d8b3cb4cfaf64be679284eb5e4759f5b151a0d037f5b8ae97750cd353ab7dc4715921f4615f48b10debc1bfea86962c34e93292c6f08c7d231579c41c878ae0c95f5c393741bd266ba6a80e74e39e279e4130d6ba5cefd7a299e9efcbf8f233bd2c318c3b419c8359ba834540ed52ee38bacf3303bafe8f76975679cf7477c5414cff4a93f)
(br 174
(pk 9 28 0x3bd4bf54673bbe4fac6d686b746e2b0134f2d1b804f72397e9d88d16e919ab0c6c072500475a9a8c2d6616958e63bd42bb1bd2c4254531dd4ba9635a5acac23ac4abbf9cd2eefbf50f356b5d74e98e2b6127c345a05b791e4622b2eb34dee23ecd27b8a92b8168d4e92c95c5c8a3cdd8c46efd1770b1c37efb693c2b0663bd2150059d6231d631366eae7c2dff20b171c4c456c97a7747315aedcff96d8e26db5e52941c2e4f948c6ff4f2c857068b13f1d463151ef2d705598b1b1ea77c9fe909428b2716f207336b9945631a4de997611c437f4a8dd42e4b6188d5eda973d38e2b1d22ce23518adb958b24134fbbe61be5d42297611d6611b68e97fdb0de66b6c0efd7794a95aa5fc8e4f12a289e6d29663a77ddaee5dfe9dfdf615c9bf5708c69cad89e3794f3a148ad3c8c14770eb3518771d6c66529ddaeac4b427b175329a4a576791f69ed5d4a114a6c76bb063c22c7c9d2ce216b17a4d5e6a9f3be13f71a5abc182d63ca6691d7789f1a9a6e76494bd6344f096ec5f52e94da6f71e5de27937ceaec1ddf34f7f9e27)
(pk 6 24 0x158d97f6b57a08e798e15b506c46e67e113d074a150f8440a646f596c2bb32d7a59050f4e762742d67d08c70ca11587c963723b33929514399be313902c3a6d8afcfef2ecc5aaa5c9)))))
(br 120
(br 117
(pk 6 24 0xd32dd379475a23b63a139ae51e4bcbbc7b6b24c541ea5c2b1211839b585fe3c85d7f37d778a9a4c8ede60cdbfa69873e9d12cb25379adfa563f7bef5892c8625)
(br 115
(pk 9 25 0xf60489cbfb32d3b3ec13fa3a012be0c6e18cfc4df1f6a6eb054caa992e4df1f276647e6ae9d84cae53e9833deb62fe97459cc41e3e324706a193fa25538939469b381c7489bf7c67ef19e89dfb3e2efe677297f390ce6f8439d6fddc4a279288cd19fe197ff488e52d00b057dcac6717972ef8f2a2af090fc72bdcbf78defb12adfe0c43ea8bbce4fb2d610d9e4bcc298bf0db9c31c18dc2d8fbf85b6c56b7b185fc7c29ce5416059929cfc32aad02393eec103d1f4ecb54925753a92d622e9c8ebc8645c5b2d0ef785c1e9964fd87e39b6ef151a3bfa44342761107b393b723b7bdf6e56f22fabd525df9c9ce511117f67276f6254ad3e0fa55cc9bb9d61b821d5dff45ff5a04fded6b55fe110447befb2d379ce2f36c2f34f7730d1cb196818e89fb5435368fa265c9729c4ee4e95add0d4ec2b7a4fc0cbeffd64af45cef9491d5dc790cb77b3895925e4bbfea2b97f4de338b85b928b7540b6efeda5ba6f59f670d223c874b7d6a9797ea2bb24249bf064a77a7799cc7f6778ab481fcecce223717d5dd2e9beb6339e93f4dfb18276b046f45bf6ce8bfa0c3e373186432563bde0fa2435ba3f2d1cc3f1b9b294de4a17d35937f791e46c7bdd1facf96c25ee359b9e9071793)
(pk 8 24 0x289afe90d1b9ceff37e83c2891dcc344fdda6f2f661958e754e87e1afb397e848d51db7c9403e4a38237a0ddc87280b9bee5fe5b99ceabc372b25856462c737c4e5bef62f37a5bfb41a827470de88722abb81c9f6d5791c150d57a124b8b86e7157b4d4496da5e5121a7b5ea1db187e93d222474de738ac8a7d8a8116f205b90e9290d7a7eeb4967b1e57f2881cb1b9ef07ce47ebd0b8db0bf42a6af793b072d)))
(br 135
(pk 9 32 0x147bfba3901634b6bc837ecea939a431c984d3b15b6a1e232586804d2650ba9ce6d9f90cc11f9d774ca77edea5025ae92333c8b3aa51d313e6c66a49beef6aa89d1d49edca9bf44ca3afb6b46e840907e1bc8eb7dd655e1e2358cd22b0f9ecb7ca255c2b0f28bda5ca1ca3d08945a4b1f277dd3802d4c3f93023b6738f83fde47509bc9583e5b85c02df5d5079cd5e3f5282ea4680bc3fadbca72387ade4d4c75defb291ec68fce4d8273ad14983e341b42b7a94c9441d2b73d941f4d5477dadb745f4ae559f6f221e13839f83545bca9d67daa726d3d880e92929eaf3c9adad2996672fe0f3b4ce5fdd49ee73551d8915847496727132b5ddf8e0e9ad8ec44bfa00b6bbd0dd3f293108adfdad13a3ea574993cbfbbd7718dab8f742b1a9eecd715bedfe7332b1c7e3a5fbf40ec2721f198fedb5a1dc1f5f837baa3efea311b5a290f8d1f96e739b2706f35357d5be4f2dc7e56b7b10c92e9e3f5bc49329adaa4b52bcad722bf584e4866c02d63315bbb89)
(br 124
(pk 8 28 0x39ccd0635dea375295bc938eb45de49c6c0da2697db79449bf639ce49e6f9cbcac3370b92e39f56b56f18c6efbdad70c95bdc185ccca536f288c6a8cb238a906a5bfdd55e31da5ddbeee50161beed29c05b9d460dc704ed252c4dabbbab75466b291e5f3664ba2311ae89497eeadafb7e9bca4eef748bca24a0ce893894f9467127db5d56fb73be7b63fa4226506e176b92c0593d14e2567c948a09)
(br 117
(pk 8 26 0x5b27dfa452ca76232feda1f93ecc2ea23d8dca4bf84ea2dd19fe8de16e50dce80e7934bbd5ec707a1abb8558688350bed0de577db1c6d87f53ad8c6fbdec3062761531b4447f77db88b7453c3721e1a02c2a01a7297ed2b9585289c6cb94bb9df8d016a4a1fa652ddbf41aa564b48d29381e89c93857fe15c1602c26a564b4c195fa8c2601388665dd689495185313eee6b04e2b3487a5fc7493a88a9de9f13df695c71b63417bb308471a56a35b27ec67e2944e099adc43e0d4f65d87d6cd6011a1b4f9a64c5bcdc39469926d26eadf52e63ba9f87ba2b18d8eadeef52158360b172bffc4712c43593ed8acde694d21a444ac2ffbd)
(br 99
(pk 7 25 0x1ae1ac1649adb95df8acb236e2d32efe891876c8e6e710ae3b5bc3c9c56689dffd8e2ce2fd6f64adc2b1b5489dfa518d8805fe87e176bbfc373be90dd8643bb30f1c15db61bd2fd77c6f085938b12fe0c2bd51c4969f225441aa1e6b0d7ea0cccb27132b5d488d588494434b6c576fdaf)
(br 163
(pk 6 19 0x28d78abddd260ab587f3b3be1e1535728bfef235fd95e3be3f4953a1e931ee76342dc2b44ac2b721be3b116fe932b5d6f61)
(br 111
(br 156
(pk 6 16 0x27b161f4371f9930e2cc92330fad6930eeb917e93d35e3115cb8569625f5054370d288a8f4d79734f24971b990dcc4fcafb7dc4f485d3eff)
(br 174
(pk 8 18 0x3d20d4716b6d669bec46b31dca319d827317154eefeee3117de4c456657cda6bbb72e39771ae6fe126f8926b2f2bbb4ccce872059f737da42bdc46e7176b7d32bdc2f37c741b05b382486b593e4f048e90e9c9b456cc2e82cca2361a60fa6fa12715b86910939db0b5fd24bff3dd2ec30a8ef7d4e39133522736235f789fd31c6cf8e3e505eec621337ca71b9895874493334aec971327bca4b36a7cca091d231192c7baa700a2dd6132c6ef971d72c16d74b057cbbe87a4966741f4564f827fe922eecdde0d6d11b17f855d4664f5de1e334b12fd26109162d27a48787bb4d2dcaf292ebc1927b15dc69dd97048b16384d1)
(pk 8 26 0x5103e38a3f597198f56fb8a43e93d9965ee49d79395f5a52b53b0eac48486efd05bbda66a6879a59961e92cc88e9f105b3153d20aedc164bdc5f43a537d7763bbdd785767dfd6f84d9961ea5c9e155e93e273bf29cc86414cd651c2c1329a57a4feae27e4c9723fd986194aebe8b715009c96395d491c689b46f87d1cc7b153a07bafa73535da0b7ba3e8f59201e4e7d8b805ced2635f53243749b595681384b0dde230bb68058ae087337ccc624264d1009932bba8ab42aef665a9293321b9c48a656f2d3089ca4df6efc9f5e8553c684f1bb2442bb8d7142ac130e76332dae4c13aec635bee2eae0da48e32e1a45fe49126e20dfab134bfdf64f87dab8ad7a17dd)))
(pk 8 26 0x8989756e9b9649f7d945ac64b74a4dcefb38db894f0a639c0b398a467fcdcaa35b8d7bc8e2ae50c8f85c5de24ac7114624dc6327df602cb3be91237c71c5ebb40a8b7ccb60aab45632511e97b920af78d6244bbeaf359946e95c95e76d5daefd5e9c914ae56f2937db1edf05de89ef87df3bfd549a1e089ef86e7129aca4c486779177f3256c5f30adc8671cc31cfb599eeb261f465658556fabde92ddc449795ae653f61))))))))))))))
(br 174
(br 118
(br 155
(pk 8 29 0x2be3ed9647739c9e7990fda932d8b9cd34330252f39b50f4fb10ce4a6cf39e487fd03b45849fee572a2bb64792f8b56f5c5f0e76275e78318a0d0f16abc8af395f6d2673ebe1d5bf70b75c792f2043aa56e07a0a93438db10d929581dd77e8a9f3e1b4f1cab2c8e13050249464079ac6b0112f37c9dfb907a3eabdf2325f35ce4c4d86c07f53a8950ed5418d8b51d9c33b9bca03cc9474bc09ae6916e1d630a622500cc53cd66b9d1efae032f0cc08e4eebc501a2309b43ddee867811499928bd6d2caf6d37e3cb65064b7e948dedc3ba1ed713c9317db58c9734d7637b791ccde6fcda9acc9a8091d8f24d626d871f28b17e87a068db0ad5792d6331670299d17b728af85fd12f92cdf97f58d0e5d6dd1c4db6b737)
(br 163
(pk 8 39 0x3388b3b848cb86e6d217386dc9d21ddf2f4de10a79b6cb093ef9bf38776d2c95e43b70de690e676dd1ca232fb4d6dd17020a95865cf9740f32bbed57149ed5aa26c3e230ad0eac891288509917d45e3ee5c48ed3a8079b626e8bc0b0bd3e1daf00f4bcde1dfba03c3e9737e7159452c7ce8b30bdf68536ad0169bd659ba1fea1b6203fae6379d6709998ac96bb43c5439f3716146df3ace2f57bbcc604fd0ecdf10bbc2ac905259750f01adc51377cdab57651212ebbcc669f62b4b92caf8b0d850de6f33408ce9f08564dbe7dbe11f621d72788dd4d7da9bc5e1dd643acd5e57b69b92ce73cf0e47f48af15b1251df3be2f3a0a1f7970b553780f0eb9129b74f0eb6e0a9f2399af9355e2509)
(br 160
(pk 7 30 0xda3195eceff4d625bea0d4634d6484c758afcb231362f188f431b631a684c54d25b11d8cdb84ca3e76a2c631b40aee9ac2b18485abe0358f1b4d32b24be8e16989e42d4509b2f6c3e1d0ec5e75250bac64d476ea046361278df785f2d4dd7204bedbfa02ed0cfb1611b04a947958dfbe70476d6301b078bdfe591b04a586d480163b7)
(br 165
(pk 8 31 0x45f8dd82012378351de8d34636dc6e7577cb89bf8a46ded25c9158c725b5bec5cc7965fddba39ff8762c6b39cde0336d8a2cbaf9ac60d4e6bf7eb078eea310ac994f2a3a04b68f1292b9b9de8e09e04acea75da1b9596f84a43b94fde2f43aecbe0576112ee42c9cc6596dd2cda5907a56f33bc6e8b084ad02f39644a452f99496791b63c772ca2d34f37f94a0496312b23ea80ada43c78265fd191e5615a38942f2d7fb12f994966c229b0908de8f6abca2fcc9d2fa1c8e4d40a3af9d123e5ce6164e9a2ffded8336d64a3798015f9efe0dec1e0d4773cdaa45ff0e9129373abb4ba6f7787a8791c4a87365b092d9e55b3a47d43e5d341237dbe9)
(pk 9 31 0x1fe07a9d4588a73675761f4997ed91f303de7353d74d4efa90da397c2b463376a96401e52477f91447df1b3df33f75be1091d45d5ae5f40990c63675c2ac68b35c3512863211191c13dddf22f8fa043a6e117fd2e3751ea00979885ed8641aa05fe670dd4e11840f0bd7d26008f5def2b542e62e71de6e318bd44e87d760159f4de8ae65408d71ea9ef8756e177ae75de8135d02a41d85f0adf2391410baa4cbf01e52afaeceeb7d46474099129ce6fd22cb00ed990ad0b8bd0eba0dc569cce735a894b5cc53c17fb2bb3985c272293cbebbdb1294baa05842431032f9f36c3a66f28544a9ea36c96893279ad761f331d292fdb26fb71b4848726ed62a517a5de705168e730ed53ac65b2fcd4db7611b7b62ad90e9691ccab23cbf431b7de1868b17da1c5a46312f01bf6a9d637953c6d1501e4202109b19bbcda42b1e0f09e429ab1894797ea58c4636c24b7f79d634d198f0c89a440f05368f178a9894dc0ad6219237271537d8245ec259812b)))))
(br 114
(br 164
(br 152
(pk 5 10 0xd8c4d75ddb2d23885466d8ecbf6ba4d8e6efb17e376623)
(pk 9 34 0x19b8b4b61dd8873eb9b95ebf03b9dd5ae4532be6c95db55b2019dc779580f6a9d714be5d34fce51eb437e6f9e312f0c84949c45a6c323339dabfe7139b0d1c7ce53fb064beb8a09a5e7c1910b645671048b5c50bfcefb5be7e5c66591b0485028ef0f2361589cc48964b7a630cccdc1c37fd2bdca0462126421236ab5db216cad8824b29d88c59d7f39e71b86e231b10a6ad5c8ed54095fccd7cf0060c03e18c2c6a99ee9db54248acf2ead99a0d02e21c70c73050952205c59ebe6b0ced9c5860ee212b1cfad5b35b1354e426d741e480fb220d88accdd4d9b6d738e397c4582b16ae13bf3c0fa231dbcf44a36c063741bbcb79e0749bec745a4a0df9c2b48ac7333e706ef02494592d0b25b6c36422f2ec6306d35a45d728569c8bc4af9bbdaed933189d618357d807db370281dc549bf45e3a2cb99ae6c363d3dfec0786d886c2ee2be5270204b290a67d8eb9cd48e0e6d8275d06eb1bbb1aee4060abb4999474cc0e25c313bc337710c4dd2e8112995fe472fdde3a3b8b56ebd9c32ea8b0b97e36034def98285db13622b81ebb2fbe6d33ca426493ea6e24ebbcf04e833a615231fd6c9c405a2cc4bb7))
(br 156
(pk 9 32 0x189b0141b1e1726f36eac41a5e2c89b67ddaa6623b1c26124ba3cc83464043618fa46c2b54ba66cf048077d11f2b87aeb0991d908658212b057a7e61e54d8f39bed842e2f15adff704ecb328426daa665926fe805b73a6dcf4908344c97761b6a97c469afd5db58498d63fe7bb5a9bccc42d5228e81d6cced97a42786064eeb1b5ac2b656e2a6f12a05d6068ac1bcd6c5aabb8f6dcce61c70ac5d464b0af64639e13ef3df5c05c230d1f64ca3b8c7bcd70d8f119ee6db75192d9ea5ee5f1226951cd69bf502131938350d8f5b2315f9173792dd69323847dfd8f95e9a22f0c68bec0414b1a38615edcd61bbb33bfc7a4043b165bc36cb6e6719faca5342b1939b18dd802967a4b65d8bc22da6c5bfda65f81f5c68b6f48d33e79868f758bf62c261fb96e2c26315219b7cd745cd31f6e4b7137)
(br 167
(pk 9 26 0x232982bbcef1d49a95f6ff36a30cc781e5ce0796597e710a9ad16251b31897807a3ce23ac2e2dd9cfad9471f86d9009b635b586230b9cc797ba0db2361bc418d198100465f247e1acb32873b1470d978c7dc12832cb685db27311a5c17f457a6a1a4762715186f0c12594b9cc461747a0507631f66fb7077f76143c79579a9b056c3535029b35b10f25f44f7591187179c07d166d526f84b6a0facc36ab682506db9b7814b01ccd9eefcd25d5b6dc75ded516b69280603ce48a5d2cabc3b9366a4a607bed269d874a2b9ce478bf2c91cc8d30e5ca2d647ddb10243d2a64b189cffe289e532477fb132be6452eb64966e1b91cca5d229b0d86c1800f63e58f0f5beb6496af0488cb236f9a5c1c3703d62e7db81261b16b46e5f5d9aa0e19d1018076dfa457d81eff2ef58b2c34489cd3d4bfb8125d5b331b9b7634918c99aabebb4dc26d2521)
(br 165
(br 136
(pk 8 23 0x3ce1f4beb7ca4e647196aa3eefad1ddb398d3e4db9f11d8f4ceb7d35fe81292df1b8b19e7647afc3d7ded4d08b0bfd8252f945adf319b56ffb8bf5be8f0d4d832396589b46c64e6ba616ddb464794b2892dee9d9ca2cc9f98c641dd9d6c5021b522ea386dcc18eec1c015139b28c7fc479a25db0908e8f1280935ee648bde5ad3e6e70068d065bda365b395184935ff02070c868df79493b512f813aa8b238137603dee3bd7e9)
(pk 8 24 0x6d5b2dbedd4124bc091f167a5065f8d1898db74d130044ab6594716fc5d8cb68f2c91cc80980b1ff106fd096d18db720cbd2c2d6d049b773e9a9f7fbd496bb193617a91cc0a77d8cef13296dfa9a577ee2dfb62f4d40bfce77e8912394a2c96a31b0838b297fb9c2d6b6e71145de1402f97bd4a319c99f69b79f2ef99677afc0e516d358938e47bfc497e9c83577ceceb2f044630d37ef717b699ce812226f2f590677ed7fb8b856f8e81eecc739dad09bbdb5d48eaa6a23199c72dab7fdedb11c5a30d008916179da603eb22ed28f1cca113acc9497d1e251dc96fd3c8b683bb5163be61b193c80fcf19008ef1647646f57d06a9bdfe471cdbed316f9d527dd1946797e9f3cf23c8f766798689b0ded06979df07e937))
(br 173
(pk 0 0 0x0)
(br 152
(pk 0 0 0x0)
(br 116
(pk 5 18 0x3ce6dce412fdd79a064b7e99b6fb4fd831791c6dc402ef0df0df316b3ce621)
(pk 9 35 0x1b56cdc775be532dfbf96e6f81cb2c330f64f92f5d8cfaeeda46f4bb54daa4591dc532ecf5c7be1f5853b2d54714fa48b17a4c751eafa6761a8d6f9994b12ee52fd0904c6e09d104d45658edfa1ba9ea731e55536d13a58d12e8c7f7f699860617e9befdfdcb647316eb23db678d311bb2ec534599b86e08e1b2935ea594b990bca4d8a38619f953b1a966161bd2095be4b2c8dd8c9a477dbae04010c58e8f03c1bc7576d9178692e05e70bddfd4ebb46700f1e68902e5a6195fbe60cf5f7a4df6ea9a8692cf3b312cceecca312f0cb4d75b20c67a5fabeaec22ebe50099f6877339d370ee40ecb0a3c96fb2fc14cadb34b3eef198d01a760a77b3b9f038039ebb064dceeb802da3cbade701ba8cac6123118a5c63340f28efa316b1fb84d813bed8a05d62f1b25a76d92f8d11ec41cda9d984d98a6a2fe8f09cba348b5f75759d03534eb56bac03d9d37a5334803448e6b0339f33fcc03b3dd9b4ca738a987a8d52997e9a4736b15106f5a2c24860c197123b237891038f29711bbc0577b11220711ac7d6c118f52cadf0de0437bb1c517b2170dcd86306ef5d8da3906cc6d835d92701e9633739079e53b7))))))))
(br 106
(br 135
(pk 8 27 0x3a5f77d84eff9d5ec1e40eb4f3c79bf127760e7799dc89f9e79dae1acccf02c1b67a7d1eba6bba8f24f31c97fd6c2b2393c277c9ff1eeb3cc676d5e8b0bbaa050fe28f79f6ad0161f5d829a4894091cadd526c76591dd5e528d3627d3d0d130d93d6ccd8e3aafab7d9c1b45a3cd3cf99c8c0375da0299f50faecd2f398d8873795d42bfb01639cde1d82c36bf596a53cc235bef91f75a2c26c41b76176cb6b5cbbaf18fdc09e690de1f05892fea50b84d8bfc8a3a655b79cf3579cb6b5c9734ef118cb37d4a0ad5c8a09e6e6be5d674628eea81499aeb2a31af127909b64967266733cdb549358e9779537bced51e4b277f3cce5d3371)
(br 123
(pk 8 26 0x5b6376d57cdae1330a792c3bc189fde61f383eeb39b54b24b1b6997df35295834a320c9f6abddba3d478f974bf529ae8f51b54e9e9730eb11bc89eec0186e12945a3d3c5fc9ea54789592837eb7446af2b0ee636f9f1744b23c1876bdaa578ea8d6cf7c2ea262398b886d7e1b869643783d720dae6ab2ac7ba23f5d48c56dba466bb981a03e920ddf0ab2426ea61dd7ea7d112c6e972fc2ed72945b098eefb0c4976635eb6730a62c2e2a60309a782a1dc96c7131d61055c56d06629f054ac4fad8c71c343ba59764f4186fb9ae3a6eaf0695c78566224d3e9da6fbdd5e37419c5f78e4b3496032fe73b794de3ad54f6658eea358dba75395e54798a8bce475b2cbdcf49b8975e63)
(br 111
(pk 8 31 0xccf361b120406471193d9d3544674efdc2fce3ef12348b9ee9da4c7759f0fa04dfadf47a92a364b0bd233afeb84fb1319ae669602cef652bd117ece4d8b40a3cc43eeb1a7ca389884e66fb972ba44ca0568cec71317d87fceb1a7a33c9947a81c96f4b0cd738805f69361891099f3b5633ca3e8125bacf34f468c4f2edaf28bdc967987d76b1a7ac333473dcc66e6b8dc63e9753cc96d9ff1644fda72c311995264740bec6633c3479cc0e4baca05df396d758d25abd34ac79ce2c5be5d6d6b1c46b2b18dc2e734d502eaf71584f9bea20127d6335cd7a24ffa437f0e9317118d7ee986478ad9adf18cce2fc8cf30983184c5fa2370f9e7df0ac6bca7ba788ca386316625cbed18ff90f4a65f0e9baec67dac231a693c3e974988fd21beb9e9dd21)
(br 91
(pk 6 21 0x397f12a2cce15d14d10bf5e95bedd02a566d370d92bf535c4836d4f89a6eea896e81c35485fb1660ddc535e90d5d1c71c4f98c2bff3a4b)
(br 87
(pk 5 21 0x3aa040c2727dde016b9360c138d2f231893beba2b06ec7fcf4af9d1e4254517f0a6f51)
(br 120
(pk 8 25 0x3311cdc6746d94b9c42653afe901de62347b69ae9f7f9cfd79129dfbb54715936e21f3988d1ea37ba769e86b693effd758ca65f7c716bb7939b0c02ff27c06dd4f5630ddff12e4c2f483ba5ce81c15354d6dd759f01a76b18bf1a478311384f21def00e6e561b26e318f2fd58c1ca4d2c351b69286e1ba6f7789402e297f73eff2b30d98637fd18b3f46790dc4c370d578f3b41b9cfee38ed00935de43cd19df6715cef8ac676900a39df06ed1586ecf06051be16227d8636ff77c072b39abdb506694b)
(pk 9 31 0x61d707e0db40dc241d1292cb548aea2d5a89623aed51b887137392b13f2e0d0dfa7790bb8594717a544175c1bb27a5b4b2653be62349f106bf8413cad17ff9aee8ae9737ed53cd459c4f8a242b7d16f29e6932c8ee4fb16c98cefff9d13e4a295fefd6ab7442311399cbe74e5ae315d0ae2441854a5692fbf4e99dd22d739a2b3e7a594e7d12250d2cb5a9bddf39ba45bcb5cca72e237e32c8af9b9c7b99c0ec54de8964afa343cae577994fd1d277cbfc18dbab4ae5016ba5f5d9cb796cb5ceb08c7fcff196f99140ca51ff7785444ad515cd037a2c406136abf5baf9bbca4ca72456ba8db27be16f24b4de4718d370c790e70d289599cb252ff4497dae75b24b0cb7cd34ba45616613506d73100b76ec9bcfa57089ba26eb0ae5d848fa4856e718ff8c61bd13a188dd35fe1329391ad95bef488daedd1f037d5ae2c38618c29ae57b118c94790c4b27598753e4b07)))))))
(br 98
(pk 8 22 0x3377b1cbbdb9b4b4744fdb2f227c4fe3eb8c7d7f735cd7c7a231e9d6cacc70eb5e0d85fe04a7c56fb0d16c99ae2a4993ec36217dae123adb8b42a62a48f29f5cc80edbfe9de458e28b19db87ca5897c74b7f5d0631666dcc6ec632631362d9922ceaeccc964f49fa4a25625a9ca4ccbfa2c75b2476b8db6bd207c37e9b8631e5945b0948c4d8c46cac96ff6c9f66e7bb64971ef38542ed97da2c3ed309db0cef2471e446663659f49947111bedeb8c4232b2d89)
(br 90
(br 226
(pk 8 23 0x28ebb6a5c464a1ac31e41dac6ef35d3ed92db6b5c468b7ea5bfc254ed2e2a6d911bfd4f0212a04ac4dfeece3bce69c4adafb27cbe129d13f76db91e0c522b0975e2449c797e33e8fa1ebfdb7596ef238ee672880f76b64a408f912d6c36d626b986f725319e90e990eea7297ebcecfd719e0c53b4daf4a58751e62dbdd8c47496cf38c58e207c33698cdc3bf5e747203c3bed1299c8b094988c8b1d36c44abcb2096db694e897f613be0c83db91e893383bfc6336eff62c321)
(pk 9 24 0xdd021ca78745b76d36a9f642090dd883b89538c704e7b6e10dd85497f779e0c47108ea0d86818f03e71f725e08423b9131e812b35516be449eec46eb7f195dd07298622a32a2811083b4799ffc631e931ef902377210c1842792ed1c9631d53296c24608d07a654e1d892d31cbbcf70573583b49dfa95a53889b68d788b478fa7c4ba7a25ae3710b0c1da05763a5f18c9f7153d25148ade9370491e561e990876837daf77129f5cf75dc6fe2f2b21915e18d8b7f8b4799e0c315fca51d82fe65c824c6bcbb19cc4ca88249ec3158ce3f84329f128ef9bb5c967b8cd38e29eef1b619ee8ec17bb23cacbb4f945163e33e110fe82b54e52479588c6db4967bd788f065da7c4fc0916079123e418851387048907e044bc527a1a1f2788dae259931cae20dc4a712eb9643732b199ec21f624adef22ce30203c45dd908e7ce2d1c5250252e424b0960584ac25ff0dc96a41e5028b7784b8e328f611dc2aa481629f93))
(pk 9 27 0x3097412dbbce4f9e713913ded96d25a4c49bbd3e21b663bf45f49f4499dde5b2149eb813b3e8acba713d881251f3ac662dbc1937d26fd024c60c422d811e94f98ff9c50cc0884ac22424dba8f1c89c2151dc624a9f6c8cde527a2cce8f0a99e268361a5bf4477ed38e345b44fa4f5cdadb857ecdb92f9e03db7dc711c6df37027fc255392634acf712999c576a72f92db5ae5a124a74f6d25b5c5f09618566f6c3cd0726fd7f9480f4490ddc4b40d7813a7d4e4182586671b70a53f9e96c31d6c928b64c63c1a4f5c54889e83c76c8b51cc3152ece63cfb84a5624e0c56da7139617bb6ec4f3b5d85b767bd26b1b419b89681af38a53120a807c1a255e425daf895b722abc56c9372ee33ed522b6e2d11c4aea61b3d27207373c9641489d06daef97d2c9c5bc5098a8be12acb3f1c836dda4939125f09608138638a0db7622f9b42586661722bdc152b314b908c5122b1dc0a6d61098c37f3fd9ee3a5166892ee9e4f9c902c53a4631b88586bbfda5))))))
(br 122
(br 190
(br 136
(br 182
(pk 5 16 0x4e964982be95d7a05320f77e1100a5c6b6ea4bd23aa7)
(pk 9 28 0x16edfa5de596aaf47bf7cf76d735dcd6b43996e6b6bbc6b16189b0ecc4af6e6a098dd760e18ebe4af6c687a562bc6892c96b5862fa1d46b1b656af96a91d981e14c03cd361b6b8dce8da139e9af368996fdc0634497eadc9a21c0d16e2b56c8db579701c47a5c72452b09c8e01f163556e28da36bc3b8d834a56a371ab640ed5db5922b7efd9c9e74c3992b73bf1e8579f2f56ddfbd21eb9f311d4f4b627a716caf0b0e9e81cb716f4a3a134bd242578f627a6ace59ca70e35e5b8f17f68ee175e8f603d26bd1d5ab9f7946db4f4c59b9b59c695e8e4b294d557d47bc38ac3d91bdf300d78f2d5da2a64b3d3b2b50e9b19cdcb74e3bbbe7a515ae665d2dafa3ffc39c2a5613459481c2bff0ae920d3af9752585f9d43c8ad3755b339b88c7f7eb65f3332fedc6d21c7b6d15b4c4e57a1da41381e47625f32b0c5941e971a0df48da35e5f97ef58ff62c373e82ddf7d877eabd3fcbe03daa52f76b9d7bf5ea7be917c6eb731c1d461ddb8dbdbd94b9d516e22bdd0062b2dd7a575eaeddfb9f4b8d075cde244bb1325d7a5c2e2b1a52d76c937ff9ee2b339a727fd26f5f870161e92008ac1c5bee8bf4e6709))
(br 111
(pk 9 34 0x3fdc5ea2b4b827db802722fdcbbc77370ddece6471225b803e90bbfcce9762da18d79efa9b2b22377c9709d98e4d234c38f6e6430eb33ff6866151c0143a1e72079cfdd822d5c4e561581d5ecf77ea49884e00afc9e8a99d1612340699d89bf5843b14987ba7f49e73d958f7d6730ad1ffd357c9e943367dcd9388dfa801f49c456b2233fc561201edf740debcf646f34976e4e6efa4d82a72cbce35354b90e027bff8980162bb7d8917cbe6176c88c562fa0938b69cb6e973f80ab8ed77de71fc5734f48117f81907a569990fa9d2efd4923b0ae138020e679ca4f49118cd23d271b70d17d014784e9b4e00f595a2c9efb917f6131f3743bd4261cc38d5f0bf36aae7b4d11bdc4adfe8b338eeb7b3d1e39370992711badd47f7a52c22c6bab8ab7c7f3733807ff9641238fa5569751b692c26eb0fa3c2fae7f93d3364f9c1a271d67aecc4e23f97cf481faa6822ff1f3ff5dba9f)
(pk 8 33 0xe8346c020399ebd344950818bd03d97cc0782acf91cb7337a48a5f0ff0a03dd4367589997de96ba0dab9161caf5d6d17f0c2dd46d7296ea12382b4d35378f62b6ddbb7d2bf3cce1d00f77a44e4cc1b866ec5df0f6ea476dd8b7403a377c57065195ecf37f4914f4af8cf64c3c719807a695b0de92eebc1ccf377d3afde18d38c5b5e9ef27ad96d1a3e0744441999759ed77a445f3050f83a6f6186dab8b54ae94ce72b0501855df7f87d928b338d1eebcd5fac0133822772fd1652eb27bfefbdd3768cefa6fdb8344d8856db90ddf6bbfc7751a6be666f49f706939e903b283a222b2184da613b6e49ccac3d93bf69bf9c6dde73db6ba99493b0cddaeff57a5874be450fb3c2ef3a7c39c74d67935b53562471246342fd21b0dbae209)))
(br 186
(br 156
(pk 7 33 0xf600b1cb2b2c772fdbebace80615df39bdad58914ba7bedc360e0f602f7afb6233336ea5fea32bd2cdbec91fae3e7fe136fa5f9896e672d46c6bdc2471172bc12be6c8f8fd2f815c367695d1f5d632763b099651652237d81c7751ad4e6d73887c96a1391c42bbe094f81371c3)
(br 136
(pk 8 22 0xf634aff711b5c2e4b06ed6ca3c6ceb25a3ca5b70be08e97df3258d71556dd193805b5b704c19b76d47aacf4b6db3f90e6490ff25f0396e3a835580469ac608d1badc98c9c7f710696dc96fbc2a2f0541af407a19f3351c40338db9718887af2ffa4121555b686bad1ffe09c3debcdafb8313b6e3e6bd7c68fe977f899e96d0db882557fa3120c835fbd015889c0791483f4ad91dfef71f)
(pk 9 31 0x6c07bd249872af90c6c9a3c8e8791f5ea123d06a1498729b8d2281c86c72597dae679aef586726601e6267e9039c6bdb161b5c07bd30e23dce2e6eec81f3a663b90c6c8a87b6e8718822135e90cbf5e3768339d7b6d21a1edb84c8a4b6cbbe7fef18b8947fe7a58671650c59d9e007fa7e65d6eb0c757dfea121978f6a736e132390caf23c3bf4b71fccdbaef9cb0d8fded920fd2453bdfa1f219df7a597cf3c3a5e67eb9942f71f704849c77c6a1e0d5fda9f1181c8ecf328122dc37687fd23dc388edbee307687d9249cf6ef88c8e874b6b8be2e0a87f4386ed2397c968f00ff807b29335807995df33499750e091d27f744fedcd70d33371ef37c7f77db23739a3dae0105c494f927239ac97dd7100c2a0186b1967f4ec1385727cdba1ac91f5246b66398708a180afa49693118e89ddf4d5ae66a48be9f1b8fe0530fb24867fee97db)))
(br 156
(pk 9 33 0x1b267ee932ca7a9d9e70123f1c8fd691d46fb0270780e6cbedb9fb9e4ae11018d7fbf5e777abea76f95391c233da76cf35aaf1e0902bfc75e7048380eb204fd80546936dd8834b7ddf069fb54d35f664fb8ce427eb35d87285324060be749a7a7f925ed897c867f979c81c3bb26e11c34df0c45f9c7bcf2afbdfe014988db26b229b20ec753a8df65fd51edfef1bd6fe7bf90cabb044d37b63c81daab7db209118b81d0d23892bb4d337f9bbce0a437cdec79396a9948a592f81db22fc24476a4b0741c1d779b1786aecef9a1d7baec1ce4ef0a596b255a38771c1a0633eb7f9ffb762452f992693597c9bdf07a6977e5db73de0b01aecff24b7d1190ed99e9a123bfca7b6dc8a9ab6aa65f1b7629bfa3945e31663d8dbf77d001fd3a0e3301c25fa1962f118a9a18df63c1a74b3ee31cf16c3a9efb96c92ef6dd897c286c861a15c3f395812f71beb9fe1d5b77cb631ff353596ef4d60f66fb7b49a2c463da5b0cb225ebbf48f9712dcc8e36dba7c4b1ba9)
(pk 9 39 0x3706f0636e6b2b09975888321dad5087fd2e345df48bdb2c24938d221010b20e1bb1525f2ff125fa974f40217a35f6837ccce15839b8c44db74d4b836cb26fc8aad9eb5927329d29c9bc3be55a82306fd1b1fcbe2f41d6dcb6b0c939bbd20d0932a2c0c5eb6e1eb68d7cbd20f6d90735168f4b14e6e3385516d31134a929eadfc0ec97d84eb63613377bbbe436097c692de92931bc792c88ccad504e7806a27da0040b174f84f44ecf5b6d01ef4693d4d02c26437a4ceff26a7c5ff90de9215b14bbf4025e189e518db08914be34464b16d88259b54ac2f959794a385f5b371bdd0429aa5d3b0091e9f5c3d2ba666e7583a3c2f4b0b8969f24e1cf9fde6cfb907bebfc178395b6b6e09007959edb24b75a2c4fc7b6e674d09d9e05f499e8e6dff6e93dd77b9e937b6069580ffe6e868cfb516150396e5aa39bb46dba3c34bf4728880797b6e563ac6efa49ff8f295bfed9b9ff2e0ba7d8873b627e7))))
(br 118
(br 186
(br 160
(pk 7 22 0x3892e9787a0589b7be07d8b36b863e545d7863b5ae667133e38a195e8f6d423136312f2c7ba13c1fdbb783375de5bdba282e11d8db3d91496d719c54240b88aa5aef984e124a13d7d85354b92d5e522f7ebbd1eca19c0c03b658d7c3e5b6505f6e52684e81299af914bab7ba4ad6211049b74907cbe5efd2d)
(br 164
(br 114
(pk 6 13 0xf31b76c0782b894ad4030eb12d1e437aa388dbbc5b84af16f941bd72e8e85dcc6306204b7dfd109)
(pk 9 27 0xf229084daa5d39332927b0a4d46b56dc39f6eef58d6f6b9c91407b0806a7459eddf8c9d265f84ebb87c5f6d5e6e433885e3dc0c844aef6a9fe9e6662d96de5c1796fe9313d35ef287ce652b54713c41ec50223396bd08e46e3dce9ca9ebc8a38a791db26cdb9cea723999757a327a7bc4a71179b74f8318acfbbefd2287dae5d615b219c9685a2f6120dc91c8aaf2bc01fa40f3be5a736dde73651ed6a32816b8bff710274d95e6e58c5aa42d625b1ae7bfa4e8915f95e1a95e8e973d26ddfbca5bc24f5a90b6e194ad7a60cf49148e2c8e5df216ded92b53ce7612c65a5e80607d00e3eb88636daabd29397945ef72d96ca616bcaaf6cb55ae837a50c95ad60678a42af205e56bcad77b98a45a3e287d2169c895de4f363759f23914d61b8317abc867365a21ddfe36d95a914caaf6a9481494c585921238a84b7feaf0b605b7144b45e6c36ff6b848bf0488a3a9e4a7a4b196f9437de2ff6403ce4b19b2fccce26e1cb980f6a80dded92dcb6f486cdcf36a9d57a042e4f0dc64e637fe52db9096cb7b2af1e5aab5292e9ccb6252d3d9c8259421517782ad88ca5633d8a51c7c7129835f))
(pk 9 27 0x3283284b58f10a536ddfe739490a6264329cdd46c2e28ded23d3c52af23b6ea2e22dfe5730760e2c37e06b64b7d914e24a439ac46368b279881e43842b1a8bbdaa748115ca8757b11ec6277370df7d3cb69114afc861dd2e6e0c3a4190a4ccab7015635eff20d495f0ee29cef993ccc351ed1c8a18bbdb7051dc43b52f6c19b6e60ecb9491ce7333111eda046445ff27fa46df697e8b239b7ff6401db1b1e4e40f164757ebd43c5e0597b6fd293d8e514f4ecb083ab65d03fb055f6b1cd4338181e316d59f2e914b76c9b308cd3b77cf319b6861af6c2a38c76e6dd450f2388e97b69364a7b8fb86e2955eddb28136fb51e4b32bd23e1b5f7ee6b5ab16a974796164b5d7a450f9ecb7508dbfd06a7207f42412fb9453c2eff6d1e4cd1e57db31050f9682ced06f12ad5378f2d504999cc08dcdb350536e6c7750b5d1e177f8b5e95f)))
(pk 9 32 0x13a563193287a17c33d7c8c6da5cab93083558ccf4df52217fa4729484d376dca5575f4630f53b4d52e474585fec375b45be42ef4a5f9c9e065376dcc709a60c3d58c8e17188dedbd34e1584837e701e2b5f2d9686e28db00cea5db758d6b4e436a44aad17a4c370dd6912f050dca99cc63de1bd388eaad30edc67b29d86f6c2e00cb94e7286d3b28ac95817b612311b2df38b5f953afee803c5a33ba5f5b11e9c96937d8985647538dc5a131b6bbd2f98f0e50133d17829cea719f19a596e5fa3cd233f4f9c8a1329d7c9e00edcc45a9a92edbdb12fe46f6805ef9ac67ccd92977ef9c3d7d8026558dfb4ffe032abc22b3726ac526732384c2bf94efcef4a5c9e0916fb91f4376dc0304c1d392db526133757c6c86ff7b8ae04dd3e6d8c7bd069f0f34f44977e72ab01e154bdb04b975f7f7277ed3a926b63b0a80f55907c1b75f6f909d26f4bdcf92f21))
(pk 0 0 0x0)))))))),
(br 162
(br 122
(br 126
(br 110
(pk 8 24 0x35d6f18ca92c8e7377c8ff13ce6c8fef1f3bd3931ff419ffc619f6a9aac45c23a55ba13efb5e6487b65585f3cc77a62f19914d7c72ca0d5e7df788b6ceff116e3c8a23de8cfa1ddedd62332dd798b1ddf77b75c82eb7c65796d89ecc76669ef22f5e90fdeb18d95ba591af8ff91eb1f9e5c639994b9ed6bbe4531fbdba656da6be6bbbf6c8db93bce6b2f89f17551891ebea52f74c668a78aaa0ccfe35b3efbce4d33331d8a355bff23c27779c9ccab5e24467b34e479b2cd6cbe678b85ef60ceb9ca0cfc7b106c4eac474f8b72312f4c4709827464b6ed8c35eaa9daf06678494faa8c56db236835913d136bad97c6cabfe3945af45e953bc923583b5fe31f)
(br 166
(pk 7 28 0xbe2d6c66b23a9ded2be7105145f320a79e2ba0d98968339d1bbe3620ebb0de2ef3cf6c79dfe87a95ad410b99cb2c36bbc5debf9558e58c73175591d163bade555a9569632a51b17bad3e178d82e9fcf21ed3870b7a5055e8cbfc5e6c9f056aa72fb5fa872ca3c97f6f2b1a1e873122bbde25bb54ced6ade19def7d3adb67a0d1636a3af)
(br 173
(pk 8 22 0x25ded56975bb9fef2fb643eb51ecbe1bc5fa70bba9c8cd3785c41622fdc8b6c7ce5d9dc73b23372d7696647b098f7578e63905d53b5a8ca1d77ae01eaa362dc2fa504897d9e98e9bd04493ae1cbbe7c131f4f8823292c9f396c8ee36b72fe23b10b8c7ab5d777a333aebd8e6389ba9dfaf8f6142f36556b8c1a512e7a0a24a7fc4052cb343d0ebb02b116f7a72551955eb53972d0463d441d7165d71cde4d8cc8e4b3982ebeaf311b78adeab4f81605d3e1f2db1c2e64e5b100feaaf05c6fd6eef317b21eebae551b67)
(pk 8 31 0x10ebb315b0b6c45e66ce4719e3adb399576ef558cf6ac37b19f3e25d8ef7a63977f88c762b672f7f198ee1a815b6cb799a319f9677c7b61bbece72a377bc4bebb32de8bd3295b7cb7b3c1aa8c8e17eaaace586f1329a7de5f439b18aa85b9cec5e25f5dbd4dd66695a759466d1c9edb60a1d3e0cc0f195b8cd9d0e01f9e971e638cecc677a878b71dcbe8ab53961bbd768720ec8bd4aa9265052587b67b58f23d7c5bafe736ca6f5bf3807ee96d6479c3b97b3eb84bb31787bb7b12f8c52f6a3136bb671722c03d578306522a8cbe723badc5bf8827b61b23b38ce1a96fe33b219b58f16ebf8675b77b56acfc7aef3d0e41af))))
(br 111
(br 140
(pk 8 27 0x679a85c8e34c1af43c060aef7b51865674f98297b79cc0bf5d91bf4d6844b02c79242fbdcd05d2fba4d67f2c9775ac9569727ccec75387ffc664b3e63cea773fd1d2e2faa9892476f294c8b420fc3d3411bb19d8865b3cc8a15f0d0b85699422ef22aecccd5f921eefa30447c490517cc935feb20bcae7550ee53fd075c3cb5f45f5baed0ea108aa9a8c67d735e6935c892e588c163cafcf2c898e59e8712d9907a2baea669add42c76e557c182fba672e5892bb80b349a6c5f272c4c732e9abbf71cb64060161473ee11ffc371c0b0f39fd73a84e84039be2119ee341a65ba17258cfae4d5ec620dd32fb3e68476757bdc97d63917d18c55e4b4f473fee34cdd6d73dc3867c3473c15192cf7d4d73d8be64353417dd77abe84a35995)
(br 160
(pk 8 38 0x31eaf13a9d42b63cce0d15cea73cf578e7c757854229713524062a6234595f8e15a9daac73eb17cc6674d1dde3f360f06aa8f10ff27a3012e60fddf8de700b22c9204e48bc72698cba9247b0917b985698998b832cd222f545d2e7a9f53147c387282ff31dd5632130cb57fd823699e82765b57096eb69b786925d0e1779f8de2b7a3c64c432dcffc61f47c2e87d91de8f1cd2da5b2ea66832a9c78e8e02fc705bac9384c229bcd21389275970ccf5b9515c8aef0929eb900d9c4bf52ab13bdd71cf2bed1fab9c6330e69f9cc7f10a0a837a87d925ba85fe9ebc5b239874123cc55ed92ab1d6f6ae115253b0069782870b81d99bb)
(br 165
(pk 8 26 0x23d6f75ff0bc6a1c69e7c83f9837ec32ff5f88c0a315fa0cd3ee7c8f6bf11bee840a97bfcb743daba1cd28223d199c7347cd2a9164ed6f0a09f9bab4c5e6526fb80ef55922ffadb95d61c82e5cd5df46b620a41e6c9c64fe7026f6ebff3cf6f53b99d5771cc3a08d6ab3561f9622d4ee65f79e8cabc60d64bbc32dbea6989aad2b7becce5547b979e0181eec4ee6bac123eee61906aeb5f8ee75a7ae7e2d9e31ea232df19c8d16e32dc772378248f131a2f38a9d97d7717b754eeaeb1fccef9825c62345d0865d56654ea9af9b575bd0e5550b96bb79c8215d9)
(pk 8 29 0x2ebe723dc78fe2f17fa671a38653bf13c7fc1778d58120b996b72d6f1a4c97e6639bdca83d34d591fab864658cdeef955898ab66d609d0e147bbb72c953a8d6fc9547156bf1dd6fa3ffc2fd83e5542976e85d567b23067adbc7b99098f7d56f72d5607719cfc4719939bde8c4709bffed88ebc67fbdb75468b11ac8e36fcbeaa7b8d93a2dcf8e0cd3d91645f1263c4615a971ddc641eb79a68f957cb792fcaaff596a334d9f56dd5385ff6e5a599e5f17ccb96451cfddb951fae6534c72670efb34d6487b2c17a30645e544b231cc79a62a0bcd2ee064a9562fee0399a386613920d20b7e69eb9f32f0671a2fc90ccd4e631a5d34825d0a845ab9e190be7))))
(br 120
(pk 9 35 0x3b2eabcd618c83fe1ae7caa1727756224b6b8af72ff0b965aed55f52472d66abdb965d870276b9239675dc729395f359e1ce4b5d2082916f4412f1170f8c7383193e965f8f76a2e41390cf83785cb25fb5ffc0fa5d8ce5c3adf1ac2459dd35c8c39cbe0d5ef70738d4b8f1077d6637d665d619b948a828f3df5d1c3fc35f234d0514446d359220aeb966b2dc8ae2fd52cbd7026c63949f8d9e6761a3cee16e2ede465096fa557b9bc8275c73af00935f1889dc0782b0c1c4121ce43e20b5d7d866b574d75558cb70245c5f9a20ead2d724b1efa2a85f3c725fc60b98d1f461a7aa59718359ecef73934d7d745d5728e75681c1323a94b22fa9546bf3d92cd623678c6d769848630a1973f24e302bc645d35be9be60927091666a8f3dd1c9bcc65aa8dcb337d1c849070964cd146e32ca5abc7758cbf9c978f78621f8c5be7a8dcb7ca9ce69bdf63babcaff711ade7b6b8c6832a1a6114d1dd75fe6b05228be8203bdc5ee411efc5fc3e304a3fbe0a3f76fa391a1f67b4c442ec9038825e67f7f8caa2098c671e39c0e1ad6b542e473d92764a575681f955dfd5601f59eba98355be5fd67d4901b24939140e72cec455373e4123b3d9)
(br 123
(pk 8 21 0x34ebc3e33e59578dbe9aa67ae0d77a0935de4172d74af43d56938225d609935c5420d7f5096ebde4117c7c2ec1e49df60d7185dd50e8f03b7d5d4f80c41332dc0f068cfbd9d7671b1c0e66ef9c65ec4ef43c5fd35250eb7c2fdeb38b76600f5f7d8be8c73e0f5d864be122f56e062d66ddcef45854121f03a1ebb2c86d3817a3fbefb3b99bbd88671aea1b8f759cd6f5abbebce357a0ca92a4ab8c8383c07bec4bdd47954efd701801f6b2aefa765)
(br 119
(pk 7 28 0x24b9d82fb35b5a552dc6de8b75d06ec87c5bbe7fe578e90be6f5bc34f3e964181e63eb914d731dd4b778d7b29d7bc32f1982a5f107c441b996788f59271f7a7c03dde2716a36544b2de850ede5b94ef51ad4aa73a1ed6a3563a9446d3648e46b1)
(pk 9 25 0x284663bb5af9914e3a318eab0dcf8893e39d940781d92018cdcfde01e960440647699b41914156f4b9ed6a23ff92cccbf5db242e124aae9de12a13ee664a8daf2abfc2ede4d634ce58666ef114525cd08b3473f7eb987b239bbeff007b334b658e355e9a1215ab575334de73bec25ae81e591ce1b5e33c7024cef601e1a365f2a01eea59f668a0d17e1aac9a32b32e8ca9aaf6b047fcaa69199792a8a045adf3072697582a30f592323e0a8561f1807abd8e72074d64ad58606750ba15732dd921f518bc0acd378d6f61a7cd9518d97a71b58d026686b9a0e01e060ac3d721c1f7f81e57e48f2d35095e5ed7154ee694d1fc06ef89ab75def092695bc1f0c87dd68f1add18ef47f22f241f7b964aaab0d1ae3cd5bb263a7cc7099a13e1b1e2f2c7c6557b8f4e375af05f71c96972b7d46a6fc12651adc9ce071fccc4e5796fff7b977df7ecc74793a68cf7bd19f37e070491e04f8fab5e47827eef6190d8d4b163bd738b5afea57872cd0306ac81aebca9926672c718c29dfc3f15f))))))
(br 164
(br 140
(br 126
(pk 8 24 0x67eb964dfbabfd827fb5d99aef64b26ec98f49198d850d9d3ffce235786c5c153ff77db2235e87c2e8612c2ecd1abbe72ef1d3bf6cb7579789e721f79d5460a58ee8b6ae134a8e8bc3eea17eb88c2e756bd19e26d5e0ef8bbd559e1f94666cfd74a87e65b255578cffe6fcc329d75c431f30f7bfcbcd73f391eebc2f3a825106ab19836a53a5896e4d7b65fc269535f3c60ffaf4abb3ddfea6b9d11abc4f391d2fed567aa98232f63fdcf9c2e6b954647c726c39a2ff0bbce5ebe1b7f87d496f29aaa69a8cad5df679985c7e34dbcf6474ab1)
(br 161
(pk 7 21 0x1d4dc9c1ab079b7c8ee95a6a6930ad5b58df617268f66cbb593308fdc678609e986d87d47b778eef143d73be82caad3db4ccf326a6c111baa59f2f79d86d634d34d79ae5e28ba8c8f2be036088c6c83c4912ccfa3125a7345e5b9c90d5f421b47)
(pk 9 30 0xee2f5f0503aecc7fde70640deb2932afd4eb4e47678cbeef94588d463ff0446b7b57539ecb3b22f1ee6a1997b61907bb27e238983933fee652379ffb21345ad44659508bebcea6ce58f8821d2e85c3eef33b0d3503978298aed547f9643bd15aaf872dd8bf4e77a193cb6ff4762c9d29e6a517f974ce9ea4c775d8eaa826eb9e27a8fcb17dcb325105c3289ef763f367b99f9c1124ecf79c6c72a881813192cad46db2757d752185971466415d4b78eddfb4c8641e24945de82a52ea5c07421056c41652e80c8632f7f55d9782f5d9b4ba2de715320b3c59b63fae17d9f54ce8d4ba01f5ab567c651669ac8ce2e46b86ff57db309d03bbccc59c712d8e43e8d81c65aa66bb8505cd7a7a13112e4bb65503a8474ccb72fd8e5d5aa79deb1ad51c2dbb0e5db11a59785e865b73347b9988c96f3abce42977e7caaea1f2dcf9d134c449b67ca2116387c5eb3eef73e5b80dbf00b63b5c7ffe4d3317bfc193bf557a84aab51b3994c115782a383b8fd5e4773e736df21f50d241305bb02a1814741cd94d2abcaaf5a90cb69679d1cb50712dca84726e3517f58c15429e897d40e50e3b9c4a734551b8b2dde75137ea4abce775cff1)))
(br 135
(br 126
(pk 8 30 0x5f4d3d9654937e657587cea59662ca189e8e4b0caf9de8fe4f6a82ecd15d763b6cb6176730cceb73ca55ff25cb6aa7fadc8f822ceb92cd24f77d6fe7b58c3a9cdf75ca5f39cce33eb7ce7d6f2293d7a7987de74d5db0fca8b1e4bbc1322c89aa20ab3aeb7cf31dd6a8b0b9a5dfc707cd7c9f45548622ff99a0855b53a9dc3e5b5972d76c7197210f0d761f3acc99d34f3259cf784d5961eb9f8be3fba91c9673b0d8e9a5bbfc862ac1617528bfaab53979cd8e4cd8896555d8be9bce725b1cd99482ef6a99e78c432263ba2c6db272cf366de58cc7a96f3faf)
(pk 9 32 0x3ea55c3d3db965f8e59dcbf0f7654e1fb69a9d564f3197da68c2642eea557b905e5ff27a7e36b52ec171c768da744bb9a6fdf64d5dddce4e8ec41110baf9769b925de110554efb4d749a5505bd6a89a770c93837ebefbb2c229e1d59177ce7783934241da2c366208ccc76ab8cb54ef9d64af57cb236070487cbbd420a8daa5d03846d2222cece7d3bc25bd98bfee192a67f3bc0e5d031bf0cdd40ba663349a7468cd58b11d552eff3a97d15d4424a31d9a20bbebb3acefb813acfd8f9e98cf9ce9bdb95de0724eef8ca0b596652f7aa2b93c754911d35e74d52ea2f7435d99e189e4dd36a85406454ee84a220f52293cab81c129a2afbb0999347d767f22c0f7df0d423f844962f6c3351434d779f31e92d4a2cbe6f536557d10cc3343d25abe8298b2a365934a44a3519bc43a4947cf935a4b611d316da68b5dcd5247ff73bd866d8fcbd709ea29abe53f2ccc2e5bbce79ad5f61f312aaef3c06ff73945bca3655af))
(br 165
(pk 9 34 0x997c143384063f81d825bbcad3056a45f28207537ccd4f048672dfe8de2fdcdb038ffb664c4d659ea1fcb2b1b38eae591f7e76ede3dbccb1f9c639e4bac6744bf8c588ec73cb5be62695d9187bff9aa841319f3ce68d9051fd6f5e80d3a47bff3cc8e6504eefc4d96c137b2f3c4f7ab85f75515bc7713238379897e36e5da8f39b3480c5e3f9e63cb6bd55546051fc74fc20cb832f639b531ff367571b2273506f3af587b135bcd96f8b2dbc4abb32dd6f2905c5098e54d4d4d295a6a61ebedcb3db3cee75cac2ead6bd4c1bc774b967f967b1b3145ac96a374e3feddd9fe1e8b7fe591377d4e2a60de368b75afc75364675799b3461e536974589999056cbf2d993f0dff951679a8ca3551b31476287f0edd80de8e8b4d6d86fc4f1326fb340e2f4de7836f612c1eb7cd3411efce0f6de5be9af30f6260572fcd4d634ad1ca49c065b90c8e415b11a2c7fa395)
(br 186
(pk 6 26 0x1e53b2b5267b24cd947966463eb9651679a856e54363a998ad949995f282d8448a2d9eb53d992dcc521b534b91c469d2b19545e4b0f85cb5ff)
(br 172
(pk 6 29 0xaad0f57aa6feb7fafa02e5794f1c34ed2efb5bed4897e3f91c820dcabd86e2c519b05727acb4ad1fad9e61bff1cad9)
(br 190
(pk 8 34 0x279ceef905c9d3d4b8ee20bc52d8647458c5cf2cba14d48e411dc4c3bf89570eb331c75328e4c1de6cad0cb10fa8a3943a9393477628bfaa28e6e1309457d2cb60e31e8c839e28d640c6a66292ef450af94335264df676fe28d1b2976a30487532ea55e2416ca6c3a51b3c33099cca5f038da0b67813aabd788f23170fcfae79c6120bc79ac55db54cabd01b240e28e133f12ebbe41166dbbd4237fe01225f94f173feb6672d98c8e8b51814c5363a5fc72f9c2763a7a953cc3ecfc1198dad5882ffce5f1dcc5d73db3d6a79ac61f23)
(pk 9 34 0x4f0f974366287c2e79d765e5bb1de37a2b93d4274e735cf6651b4b99df2eb1c1f44cb5be4b27dbce44b0707d04123df89e24d2f35cc672b7d42f975d966b92e9a97bad984d13d7230c59a9abadf21f25ec9b28e3144b1733c133c9b4673b04d736eb1191c832a3da5588062875ecb75ff8f15f60f6c84c8e361468ce74bb275d34d7132591cf15d28e5487e728eeca3c73cee478eb8483d17fcffe6c9d1b7d97ee590c0ae79a0b7ca6ac65babea5dfe724b31409f8e091d2be739d8e5e17fce950761815d725db3125dfe5b28f891c5ec335d8a1d953959f47d6093b79947cbf398ac682d996a360909d3d63a54f17991ac846a33964904748ed92ab44cb088bd82eb24d65b27515d379cec35b2097ee28e578955a265a3e91d6f3d84cd4d63077d64e81d7d8365a0b72d2e1b58c8c239567f9df235fceff5508d46955be9e98b04f6937c91dd7f677)))))))
(br 115
(br 152
(pk 8 30 0x2d8f17a6c223f239791fe70d39eb278b8f4ceaf3191a6a26b0ff5678edb38f0814ef3aaa196675232f56f2d85755138c45f245a3c6cc9a45c47990f9656a06ab07cb7d4682d0ac2a55a9d6cb1b79d1e0377bc4d2ab23ff874b6ff17baf8c3d118d954d2c2ef1fc383e7f3fde71d78a083e3f51a5d4e3236eaf1131c63e2347adec39a05bb27a08d5aed05bd8bbaa4c7583dc60769b1c8f870d179e736b18f68e79ede5bf1679ed5f663e796fbe23069df5b0a28cdcf06978fe13459dcb24195)
(br 112
(pk 8 32 0xb87e5f6dcb4f41aa9d6355a946dbea6ad585dfa2b93d3f1379244755c8abd43da68af8e37e0298fb4d4aeb457952de2ec57b8b6ce5d43d7b9e5b032da5469044d61b1c8a53e9adc79bf67a950f2a85dd65a7f8388ac72bed9d3be9bd2a14c23952be5bcb7d0badeb6c301b5a07056117cdf0e4d43d09cb0db14367b1a47114b2c5b8e59239ecd6228bb4c0f349ae678b3d6f1bb50c5321b3b8681c8259952d9346906bc675518f340e3ab7ee47ad81934299f42678df66f286d98a1dfcfc653d8f2cade4717d0cca904156b0f120c322e18f119658bade1fd795592bd7795e5f3406471369c6592bd43d2b80c3e1111eac468b5a9542e6fd4acf2d0caafdc15d63ab687a3)
(br 92
(br 156
(pk 8 26 0x1ceb3ec73e4bccc756d358f13e0a2e4d5543b9ef76486b38d70e315c95e82038c8885a7f5187e0dbd92e4702beab4058f08a6a470ec3472990c969352f047e45bf93f92b9f44971f20695cab978f0f904359f4e679bf0aaa6e58448e2f33c5ed24f96f3af911ed4c716d5adc78ab62aa8745e2e07648e599a205f70b40cab7b99cfe39662997c9555607678f7f3afb2dca96446b523d1c8f3f96ae641af25dbc8d5b8a35a9b2d8ba9c1f1a0ba1eac67cb10e6fdcc721cd8bcaae298ab551d782e7fe3)
(br 161
(pk 7 19 0xbd1033687778b7c71fd5663a89dc3e63acfb3c79beb338c3a6388d1124cfee1df3c111997a571a0c5329d86bd4c3e4511dbf7ca847f01c7f7c8707391ec3dd18f3988f163d9960f23cee43e98645cf7fb38c7c2f03ce37be7964f7125e267538c9e634323fd0db0778dee8741)
(br 90
(pk 1 0 0xc7)
(br 124
(pk 2 1 0xe85)
(pk 9 32 0x233b05079cbd7ae0fa03d460d5268eb66b1fac6394473ba6a23d394e2a8ccb91ebc5e8cd7a57639bf799dfb58f3c4f6ef96f1dcc9cd8af55c8f3219231ede63caf4a7239dcb7e1becb2b52ab79eb0771cab1c788f461f81e5f88ef663d39476ba658cefe8bad8e413ccf6b57308b4a2e1e551af7b2fc23fcbab4836f0ba9d6a551bff0f9fe8f33a1c1aa76a70f9cd4a4d4ead58e338b8dd5b14cd85ee1a335b0b82eab77d83c7e3b968168c55b31f28d3bacb7163ddbc0ae5fd956b2028ba7c7bef1ee5a64d5becd64f87c74d83bc38e854ce09c2bbed3a505c2a378408ff87ed4738d0df881554c239170f786d98554b73386cfcab3aa551052acb58a0b955456a6a6737fa0b0d2f17e2fded2e0d5635180ae6ff4d423ee070dbfcb47243d1a081effeae58cf7367f16f9b276bf51b14732af2b8c57ffd833ffc5397f21fbac54c43fbb9a77165247bff21cdd5944e6ef1b55b0b37f519ee9c0ab98fd8e0aead33bbd56367436aa5b39bbc6d56a76aeb1a881dbebec74ce95c696fb5afe30e8e63e171ec7911ad477398cf1e362f39c3ce5ce6e337e367b08f78768b5aefb1d8447dbf1064fc5baa1b1f6288f0e91b3bbea1dee348dcf)))))
(br 118
(pk 0 0 0x0)
(br 87
(br 161
(pk 8 25 0x2dc3b3c1a80d7a45038ee43c6aa5498925b96c7767268a8e82fbac604635330cf440f9e455ebc4032f2f4e8d16c62aaee5922f29c5f5f563157872ac0cc95e99c5e343ba3508edbc54a87cf2ac315579b2b806cf1e4cccf33892288834775b248ba9b398a11db337942e450ad5b85edb1aafa36661dc0f470361c336ccf5e2fc5b9b3b1e3156c46172d8d3ad58f86526b18669c8945719646c8efb3cc3271f0396f9d57dab5a326d83e172f052382ef77311c0c679d233a2529ad670e39bdf8dec1f41)
(br 156
(pk 8 22 0x198ee1aa6ada88375ec90db9fb986460a9798a30d588c9f17193dfa817b64f8ee147b3cabf6185df23bf589bdec06b198af28c85ee7398288c7edaad0e32af2be6a8544b7ee5b8ae3bb64e94c822dfbc6a1d3460b956eb61be54eea4d1f57d098ee7bf9668d427bb2c5960de3a2f6a21ebc15d4775abac3e2f3151c55d798be2164d8c99ad91cd3eb0d3f0bd6c039aa11a4288d42b970e43ab94d5d306cbc64463cb797b91542a21685670d0f2e58dff488f91aa1dcde212469e585e146d6306b9ccf84f766338cf92c2b2c4672fc73cde44165fd224530c3833d221449628f7f1b509d8f)
(pk 9 25 0x5e01adc68cb24bf24ea30ee8723cbe89442ad5fe178291dd474bd1a075af89cb3cc0ed3124643406bd3f3960a871d3601d084722bfd6cbd56cf510d61b39cb67cd1a48fb1832e58931e59092f655b367a88f4cf478c90e8eff1d5e9b2c7d44608cea95d2f2678acfd8ce58f434deac756748e79570e26ff1effb7f1d223530f545cb478f53bec656acf137f6f27b01729cc46f329d6f41f58617628ff615be230d0b8eeab3ad1a3c276c7e671b4d34fbaac7d26f90d1eccbdcb1f5538f71eaadcc9787050982a6e7d65181aea98ac330a2acfabe8e95f57e6ae7a9e2cab5917e2fed91bc2e7e21d9f6faac3e1fb14d4c117b17966cb2d8f765adf03965d728378b7fc75737f9f2f6c3471edfecff129c8a8b09b3d67c348eafb516ae65f9dcd533bfd6bdf3dc73bed4e8ae47179467fcb0bffc628faf4bdf135a8a6b056f255e19e273314c8e9be3)))
(br 161
(pk 5 16 0xd3a203050ee239a8d6684de52fc6a6f2dc23a11cf8c3e4ee2cb2b1ade36b5)
(br 126
(pk 8 27 0x7fb8cb7dccb2b7a2c5bd57a9e62334cfcaf9bdde1702b3b77846d855af19db610d47317fd4ee2080fab62e9ea4d6aa7448eeab77ade9709bac46798fd5ed56d182bed8164fa4ffd67d12ef00b6ffe6f8f11f46d5adf56335a95ad5aa8adcb523dfe9ab976d9c3ae2bffb5308beb2733a35611cbd30f9e66a6c2b1a9e3d44b777ea51e4cd6b342dedbc42ea56ad6ab5a1143a89d3c53544b74571256f1d36194488f9bede5b9e647e985be999db20bea4d3f11ecf6a5e8e8fcd81bb78bc571a62e0bd5f18ce2df1fd2247b497e58d3e9d2872c9379b0c8db4d4e592fe3caf4e7758d5e379a9a2b88dc75e16f7aa21e61d34a65849b6aa0495bad845492fe9bd37d44d6af4e92f26943c78ee47ab94a26da6e3ef2d)
(pk 8 28 0x10e33d5e7038eaadf23f348b544f380bfea209f2d6a43d18ea4fa868da6f1120ac6b3e2d8558ce6365b1339d42a241611f9a7bc735b22df6415a87e8c73e58e6ff1372ccea19daf4d605b797435d5ad20b0a531dd6aab9455408b965a6c7b8db9f888367c43ad9ac3ef113ab05fdb9d8b5f65b9afbf8c16a8927039ac75e3c60b4a2dc381c273965a060abc69a86a8546d8a3e3f177d388aa2514ed3d34aada6588c83d15dfe33e8703914ce032dc2a172fedcd01434fbcd71db33a85925502f9d6a439b02a28147cb5f1bc4502db7d9681d4405b6d4ca236f3be4d4c55c7bedf26a7ee73499ef0e3f75235eb2c96c7c8fb511bd2eeb1b58df62fcb13542361f8d40c2d8b79639d6c2cec06735f9450e50856b38a9a1f8533967451554189))))))))
(br 101
(br 220
(br 135
(pk 9 27 0x679a546d920aed0e43f5fb8c62f053145fc0cb9a7406a2662f4b9373c36ba2fc3987d4d5aea6ad150e969916d88ef286f269183a2f49a575f119ad7e6bf2c1167a97525d54406249461f5c9b2999d7a43b599b3cbbe5837e3814a70d19055b35dd9741bc745f24a5372cb725cb72f89253335b5172cba87adec343b91779a5ddd70c972af977126b8356b67d9f19d7d2f618eb04d624a53524156d0e4eddf6c8eada1fa90f0f1ad7c9a64199b462dd7ac733cbcd85fd4cb43907dd98fd63382a3334d6b68796e1d76e45f3375758ed162c79426bc380f238bf766bdb33107e992ea2d23cbae875097db20d48ef98993e2f2dd8217fae9760adacfbca83fe33dcb04e6a572e815ac756c3a36be2c7356c768d0f073133d5b72eec971d43ecb7f8c6226ecca664f9263c7b416c8f85fa5f5c3e7d9b0be3e87c106f750d20c1f74c6cba75b30bfd6365d5f8bd7a434dd70f7426358c1d89160bdd574660f1b3d89158d576f07dd632ea5ba9df31d5128426be9a3199d56b1a1def9e104bfff1baf391aebe36f760a68de3)
(br 140
(pk 6 13 0xc5287658a3b0636be677c99eb946d914d820a73fe6c990aac5f13654683125cb1f19d9eb73443fb826af50badb95)
(br 160
(pk 8 28 0x1635dc64ed60355349936850f8f04d5565bac141a058f4ae1f174daada6209252980fa8be5e18f053d3a91e361c1f1bf9147d556318917ca27573043eaa62f1cab2c82ab58db2fb4f526d5df2a375afc89018be5c132853d4b8eb045e27f8c7a1cc56902f17d7e73498d1b4ad597d695dc509bed826282a6be556975182f36c11fe3035ad0e0a2ad0a7a5faac630cb4b9a534c5830ead8c5d94ba6906de71a1ce4f6dabade0d4351ed94f7fc2fe1becbf16d7d8e736cb141bc6f11b21d750f5d90e5e0306cd0698df271cb863ff47)
(br 173
(pk 5 12 0x1b3d4bbf10397e37e2076c8d91cb75e914bcaf036b9e3341a7b5d)
(br 210
(pk 5 11 0x57d79b3a1a71e781cf1d92bf961deb07caf18eeebe57a69783ec5)
(br 165
(pk 8 22 0x5ea8f648e2f5db3de5788d92e5b85bcb978c5b65bea5b94cc1e583aeb6c070601d13aadaec2a9da5e8497390ec1c380767e3c4751a085fbad4e4739afa7a234ec48a5d7a3462b96b7a6a7223208bc7b3b2a1d6bfe2b61e97e059572cc16291f9e4132513386a1d852ecc1b2096d55e273eb335eb966282a8d5697e31bab6c8c8d95f1e9d752250956a5363b1bf0a2fd18914ba54c30f3650c4637ecc82b3ef99fc9abac73076b7f23b21f18fe0a9b10fd6895f21d2a5f473c4be3fba9925469cbd9f7)
(pk 9 32 0x31d6e697cf6d90f9ceeb1826f08c64d0b712625823199d630fbadd4e9d70cccc39e17ceb0d770e738eaf76cc37326a4611adb3e54f1470bf6e531ec47b31e4a874bef41fc7315121b5f30d6eb3f1e0727b64462ffb8d2ca719fc6adc38717d1e065d3367886bb7cdee0322a8b3ef4e708a7b279dc227b34be631771f6c4d2fa5321a1ebb5b2e8fe43e888d67e3d0ecfa130c7ba178badc64711877956bb64631a47a69e223dadee875f1fd2eb64f3a66cf0fe77d35b24323f557c474252434c62db0c7b0c0ce3bd05709e353d9339d5e92eab4a87cc5479b23946d9d730db26311b7e0a8efcd43e1ada85c97a3f8be73a5305f167b96a12e99a1d7643b918c8e23c1320e9ec696ea33148eead955a081360a1daea11a150187b5f4d03ebe73fe29a2675cb052fc390f8de30e9fc1575dab80c6b8dd65deeb791e8e2ade98aab83)))))))
(br 206
(br 135
(pk 9 25 0x463951ad8be6472d72b049f1cb389b134279468343bc572f8f08e61b4e698664265a7c471d31e2f36468c619a13bf90e628bd67cd64ec3338f9a4f867adee03d8ec35f631cbb8ca30e83fa362f945d9a44328ec7627c8df61dfdd56e319f3c4ba14388fb2448d362f92b796c975aac370e1f2568d04f2e7bec904a3a1118c7d472c761f5c9cd4c2b407aacf6bb508bc9f7d8c64d1a1b1f5b2a655bdd0e41335b0ad75f9834913ec9eb04c8911b538fd2e32f58683fc1498ca84ca82cc136f536993d434ed2cf9ec84f9b3a6c55dc7ba977effe6091bdaa2301ee582bbe871b179cadea3268e6da1cd71e7b86ec8fc199ade5f6476c17597c82b63c998d69f3abd91fb269fcc367e2362833463f75ddd7882e5acf8be1a21b16ec1dd1e6c2b43ecf9a1dda986c292743b796a98e1abb7559615a2351904bc4b6b2738d2b8ffec6397b302bac5e07874c85e9e538d64e8f321aff7511d08860574c3f2f614393cbe67354542ea4bf187cbbeb3ca6312db25f77e6533ff2ec2b40f47647946a123b64c8d9058ed8e15a47cb93bf77d80f0d1f87c63c3d7)
(br 140
(pk 7 25 0x35ca2c564855374d76fb2dc64864df12797e5b9d679cec92397d0fee1dd5ee41b4b1a31437044bebe192e9f508f74bebb38b636ac608d6b8f95e5e7582888e1f582b4daad0d19f7ea10ed941432f8c5a2519b038be74377651e1b3cd71a17f89e2146bbaafd098734ceaa17d0e78bbe69db6bd135d9c82cf1a2143734374e1b1bee2f314e64b95)
(br 160
(pk 9 25 0x20978d47b5707e0b10ebc87d2091fd4558930bc4ee784b1dcbc1c148a5d1a73512c9b61f33b35ac1f179ab9fba914b6279d25dd6dd6843af11107e82d5f9ef133a848eea208518c8a5defc66af720bcce76ec393f8d19e2962f332e8aa827956f193d91ed9c78233b8d7e71e38265877d433c188329b1d4637922a86baf583f550fc4896719bab1d55684ea1b5e0efe23f279123d5d9e335ea6b7bacca1252cf1470ef7e5fc73e77a9765e5b5db32e9345ea15bcbf0938e1db79e4dc38f5f0495f4d6390ccc9e1f2e90448a5cbf3d99515c5f9ef8cbf8bc8a9da7bfe7f9fea30d43e7b19258d6273397f048cdcf4ec7fa5cf4cf360f9ec64e83947d549e99a1956c2821ee3ebc360a5f1deb17cffbbc13c474e76120abc67feeb1b3d90cbc67029beac5)
(br 165
(pk 8 30 0x18e69892699cdd6d5f29d74695367e6f647b9208e6ebe338d1e7e51a3fbe3db65d68753bbe75b78e54d7dc75f76c8379cc8cb1f7d2ed6a5529849c7f10aa8b5486454e972c5e61cf0fd34cf81c61f162977bc9949bd76438730b92ec77ff0bde2e70e98bb26c3db14bea323a25c67377d2ac728c2b6c951a611961dc8e977198ad233f121eaca34aa1f24875b788503455ff76255c65f4b7cb0531446c9438fd0473e5f592e5829465c6cf7e31e4c5439cbbb1f99cee09347e2f2199c8e4d970dfbad9d712873adefc623fc6ac8f4b8a9cbeafb12247a6bed2fb27bb8ffc3a8362a3b29dd61a51977e26c8220f5105461bc9a1443873a9df8f5196e1c69d917fee75b531b1e5c96d873c3fe355)
(br 126
(pk 5 22 0x4d72d9e7b0a914ca6b270db7e7392d6d828727b0a5d44866672ff8f)
(br 123
(pk 6 19 0x639e385e38506c16b97ed35b0ef2a2f8bcdf9d0bd541d736ba093684154d5096e1f793ca36739078ee15a5fb05a69520a852cc2ca34f9bdc9172d77)
(pk 9 36 0x153e678869ee3a41a2a0d15a5fd7db95bc88d866994df9353c2fe36eddf8bcc21d2d50d86dc6f8ff10fbac8ed06c118c6fd547be323c74984fc9acebe63a79271ae955f151b3e26723e6b7961d31a6e7cd73f4d5f20f2dd7733db1e236bb237a6afb8ce379ac51c78e9268891d957246fc5f1a37f6c7e670aa5e89e25e7435e3c5f952a9bf18c5ea275c64b752dd146ad1a5c9649c2a2f06fc9961d2b6740ae4524e154a69da7a722f8f7f88cb7d54684b6508d3297f514f5922f432ecd6a2efc9e2f6cacb6988c741ca17598eca3f038bdee724f61893b7ede5fe23ceec96e531191fdf92c362fc22a98ce7870757dee1a3dcd92d3d23bc91f88c5ff634eda8c9671e1babfc19192d655609dd7c93b4cefef2d69ec967381fc400afe274bc87d7d6e43b9096451b84f106db430bc8bf0fcfb8c5feb5dd379856e7383abfaa6721d0d299272d88a55bf0bfe2b7f635aec029db4dc725bfdd49e5fc869e8ad586fd7c5b8353a94c8610c6bbec36c6fdcefb17d0ee4c346ba0f683076be3f35a8b5deec9306ec8a1ef4ed92b42c31a1d8711a8ce4868261b07962f84e452dddf81c9e7b2188dd58665390ee3bdd0e155dbfc96b6739058214872fb3)))))))
(br 213
(br 135
(pk 8 31 0x8933ca26743c6cbfb14d2ef88f345f725dc974e27c282b5ac74efdda8472f3c2f9a36a11d43ce44fae8bbee60a9df215a95dd64fa86ec1d20e936666624cf0e93161e3df60de798aa306dd9c8bb8f3231414e78721d047bf706918f6eb4d79d79cb4d3963e6b3148e4f0533e304dfcd85681fe60440f278920a38c93423198a2fc968263dd80abf13a9bd8f7d61aeac1e244d38f3dc378141d765d67fe326b4ae5fd26cf69cd3bf560a5f92dbca5375a922fb9c8e0727b24745e8743cebbb18d42417cdc76f)
(br 165
(pk 8 31 0x7f794df98a74f16b59f3972e3cf11a77de61df71fb078aaf1e3077ac188f6175af5ea6de406f93d80f7bf88fe8c78f5dd8beab0d86b6f1221dd7e5bc8c62b9c8e23f08357d98a31de3c3654c708f0c389a9d0723cc717f535312287954eb85f33cc347e3a4d33e34aadf9e1cec5508febb2fd1eb78fce5df438ee1a03039e3d7fc1dc691243f5eb393aaa98a75bcc7e75317fd2aa341)
(pk 9 27 0x1ecabeaeb94e4467987c7b3947e07cd9d436f615a44f94d8fc64729c9dcf53d5cc376c38f064eafc686d8ab2c9a36eb11d1876f4bd37e1a73068f9a99efe15aabe307c67ec37fe0ef8e8e751ddc7063ccd4ede44b083bc191cb77ff5411ccf651b1d86032379a9815c5e7988c9e8767837bca0d4f71f2a056b0bec2a66cf5f092cf20bfc5f074ab4dd66771bbe72a2d83ea842b46b79074bad566fc8294c152b0e0bf0de98a966996612f2ebbec70cb3599b792fd2ac36c1f4823b81d42a2877389633e688e5ee32eb0cee799a987c5ba8d542ec79a9bd8c5410bfadc6a61b3bb14efd74cbfe0f8979e0a5503134e73bc38eabe9a6299b3e0c5b8381a8fcf1b2a90ffe67f199f92d35e99287bb20fec0ec3330f224b790cb27b0c630c682c74ae97089740e66bd5df89fe66359b6282f12f3e3dc6552eb0c0eff9b84798c87d8e7b06f5175cd0e3df1a8471e13198ebf3ac198e141a82673a9f07397a6b790fa59848e875188d34cc87832ab15ee12fffa8770a30ff8ad25c3e74ff6728e540f)))
(br 192
(br 118
(pk 6 19 0xaf2fd126d82952587cafea9721fcb3aabdc6ff20d093de4e6c8bfff1187dae4bc7638fe6aa0c9d0efd4868797eac02bf3efce92e6942ba72d3dfb33)
(br 126
(pk 7 29 0xaf7273f2bc333586726673ad8771d2f1e1f6cbed3d2392cd7ff269d8f63b2fc48994652eeb25874999a79e71bc3e47515b3cdf6e338ebc4768263ffb64b4798f3cf552bdfef14d3323a540f126723a799688f5ee301e36f10f807aaf5)
(pk 9 29 0x3d04f2f46d9ca1ec72280c5b5ed34de2a98c2da23619c327b546ffc40320d08753dfb2d92c0f0c8f81c28e57467cf558680ad5361ba46d9dfb79a706470ceb8f2433901e50a580d846bdb2d34c8a6647e8322bec790539d5cb7771c8b542c2c32840f2dc9aad9e1f2af52bdee67718c6361f0c9d61bfc7e5bcf23f5c39af41b5dd5ce394b2de10d26593c579dfc634ae75b5dfe1f478d2bfa80ce7f64af0a1dcf25a5339fc406f1aee1f11bddb2ea5a0d235eab1d7ff0475a103ce4e7e169cbad5e83698c63a94deef1a257bcc1b2a359c67e18ce9e6c32dc5415191afaf0a0af8be750563aee49c2afb35968675f03c03c693d43014b49503e88344e01fcb00fde4cf57c3c05afd53adeb0b307c1d8920eeebf764f4321a21d7bdc278931e540e069d57ddc938778d56698be753d2a83465af4e5ab9275ded92ce322e18742ae325ae8a13abb07c2abed925b93acfd531c9dcb4f44cb01f6ce3af77e73444b18fc42d66638de12d92c1baef30c80f119e6ff6bad86b6496662dfb2d89135cb4965b01f483c70b6ee51aae7cd)))
(br 165
(pk 8 29 0x5150b063f1dcb6c80f6c9ccac772e1e97cf2f59b30f5da7afb7c88c47d088935c7a7cc5193aedcb0f5f64732732ac1bc772fdea695c8feacf0ea665399b20be60ddd8bc3a15208cbecbf33892bde310e5fd46b0f2bebb21d09d624f898ef2a382ff2c78c12f9725c67ab9a3427e3ede27c9d9c9d3e8760f18bc62cba3c6c97f106ad90d4f7fc4f7caab3ca47eb951e2fb23e392e0d55f56cbeedbfc5a01f9e0df9818322b4f2cb9adea6b2c1a8daec078e91df3122237d904e7461d2af960a629570695d46b793e0d36d939905f379992476c1678ccc1d34d076eb147a79279af9a65f0334ef443db2f94d01e9b3de2c7e58f13a6c95a89bb3a8d9fc22ca9ceeb87f7)
(br 135
(pk 8 27 0x1b35fad9d563b82b2ebb50a68772f7b8631f2769623b531ac1fbb5b258d7c9e5519922576871d5a45f23b8cb088fd4d98e476b5d49ab75b25a29d75e3c1575f9934ba875b359392d824fa84cc9fc619f188e3e9efd9d72bedea64b0fa8d047958a878668c630f91c5e7946905f36bbede63ed7c0d5568766c2d5da627e3d83c62cf4f98d6b91ed73675fbff8cf36488c52244fcf43a3ebacc5c75b5bc82a30518c96245d43a99188f3168df3d9)
(pk 8 27 0xc98eb2c6f4d346c5e2a47c565a7a7899856a7a50db890ee79d4355bd4695f290e8e73c781a36b787ceec86dcc4178ff92bf67feb9352b7a35ce87c1b564139d823182a54c2c1f70dffaf78c608b72f978911a1ae3ceea30ed0ade470bef44b4dab6c91fee477065ddd4bf06a8317b1c82c323c8c32e65b9a47bcdf23aafaed3b1f17ede2ae1f8c2ffaaeeb79cdc79e47d181fcf365961a39f599ce81a87da7b239c450d7caeed96ea131f3cf2a5be6479b7db0c8273894f8ff32bd28fadf339b08e88d357d9fe3e23f51a98be65f37563b55bef64ea6c372a23c19368a5ce4e36871d5167a0c5eebc6d7628961a7bd59fecc678e2351856ba90f2a17fdf5cea95dca3e75c64e6f1754dc26ba54e8c543ba869b35d373c1a2f833fc7c0f)))))))
(br 87
(br 206
(br 135
(pk 8 24 0xa372dd667afbbfae73e74d71f6482841cf0fb04f65b9148e5e718d3aebc4d375653da8762ce7c8c71f3e5fa1c120a20f7c6ffcff33e8d821ac9459c88e84ef8bdcb050facfaad5fd41fe7c78d7b52fcd2a23fd7d568741178eeefa8d16722317c434f8cb04d68707ae5bca8bbf1e0a73e8f329d1147e6c3b86c53fcf6a32fd16651b04e74e44539619956a232f26c571053cffab18bd6334323e84410a3186bdd5f77348ed51dcbf3486a2b8cc36ed2e6b1b18a749a0e4da2c37199f5e11d2ec96a9c914d8482a841a8220b25ce4f89)
(br 140
(pk 8 22 0x95f75bea35a9a7ae73f6dedee3dcd147a7ae11deb979bc992688e8eeec32afa9a86abdf36f9cfa7e3c579d179b1476e0ca360965346d17b2392deb8f9761d67e99f9d42fc7a6be63287b64305a12541defae3a5b99cb28b6151aace61f3903ad5422f238de19ee61eb8e96ea15587c7e82308bda641e19959a27d126a8844d214821d665deac9b76289c6f4b87c35eed3715765fd424f33089279b9e39738228607f120c41e3de997c8633a2249df0ac11cc38bc9a4333ef31eeb21cd38fd719d4594417359efb5aaadb26c3f35b045e02e51b1247ca282c5)
(br 160
(pk 9 32 0x7889ea30ab4d92ab7596e6749844f6763c02c15922490c7df65ddf3ff1e2777926814ebecb2092097e7e47a281cafae4e15ad5c9e411f81aa1f4777d97e23518c6224861966b8f5dc7e937ce69368401712eb1f97ec920f5ddbc8c6a3112242877ffb61aeadeffcb2d5d635be5f99a4c092bf5eab321a0f5e3167ff5a5c733f1dcffde5420767a8f8c34c799acf7d81ce365f13d915bc9ce6caf0f8be1a9a118f27937fdcfdd87ea30f93c6d762347999782fdb27b7296e67e35aaec73893542a76332f4f48a07470e57cbb660567218bcb50fcd0c8df895715c6beb1d67a2c4655d465b07cb6643f73341e924a54330b2bacce61bb0c87cce0aefd3d759d26aae3afc4d89aafe78a59a9ec86eb2f8f628af9a0d57d6085f353d88c778f3c4cdcaac86eb2385f65c435f329826317e840f66853381d930639f218452f6c32c14358df104832d040c76ccf06a32aeab334ec124744bc47ca1450395e8fcf09f1e94cd6072087d078cec51bea71a255ff2c3)
(br 126
(pk 6 24 0x3c64d4e5f9a64464317cdb04cea24d450be8ee10e907db3bf9e46f8f33e1c5e12ee7e691be3d9905b9f592dfd9a660a1e3f7919b28fc82c3)
(br 165
(br 106
(pk 5 13 0x759f8682aca5f59f218ab8d39f1e1d8702dd9c6b3e0720bad9f2a6675d94d)
(pk 9 31 0x224b71271aed9d7488289df33c587540b774a65fc2a1cc4c6b340a12357c689ab51ede5cb124bcd28150ce728bc45b857cc44e5b396d944d4d445a60921828fc36ecd547308442a5fa350d6cbe6676aff8959a73b0a6f23bfcb724e4371b5544590926e9e48f7d37d8c91e7446474ab05920abb048da2874bb1d7fa24286a09843a45510bd434f8a5582d377c2a67226ecbf7520b273c5b722ccd4de4ae9b3028241c1a891dd062339c4dfc8e077191419718f59825d64afb8d96fabe4bb7bb8dd7098576efa8b2976143dad577894d71a0c6dd4e8c11a8223cce24bf39cb70382477057d83a9a2d046d3547b2516087a7b048daeffc730df59f83f75a7497d1dfc67c3a5b2ff32a3c8620adc1f8f52b3465d5750cb841e99f35852543da2054d21888959b2992bf25ddcfe2be06e15a829863c1b34b2071b11ab96a8be936d8396dc5ad419e7d271cf506a6b3053a0d187dd2e6b360ab50908d74cbf608d04ad48ec47363ba8c332a070ea096c220bbcbe5cc8f185cc46b509b3e4d2caac343d038d8e61241d919986dbdc0e1a4720a6ff8739a458d3f19a273c1a43bb87))
(br 98
(pk 5 16 0x1cc7b8fc4b63d7324a6bdfc5826433453b284bc0ec92261c89593deec823f)
(br 154
(pk 6 22 0x363275ae47e7a2d0673559123e82c953646f9a470edb0c8eac917b2ea5bff2dfd8bc7ef7)
(br 110
(pk 8 28 0xcb3cb7e943b2fe228ed75c0446e3fc4ee679ce0c4df854ac9ab3097eec33b2672ec6fdc8a7b839ee121d6647bde1c1b0f993c451990ccba2bbdc8ece99c2b4aba8aae3cf709720e85baed466447120d4a65a6f67b5c8e678f04d0809734387d76de7fc1afaabe3d0ad1dca13ade48d7091fee95b633ca7f73351a2577558f5bcfd9bcb64bc8de7cc5fff96a973deba0c46b23f2d90e3df31533358d9e9a9648f6f97e955a9cd067952a55df6c21f49964e68323a37811abe37f8cf5927eb84309361a6eea57db8cb7d6e548639f8f7cdee83088fd7c632c875985f52a4f52865e792ab747c4368371a55ee8fde49513f5cccbc4a9d0ea78757df6c92563522bb39e3843a8ade48e076b8beec0bfc5264720edc7d08d01bc12f636fbf9)
(pk 8 23 0x71c487cce7193f5cbbf177e412ede34271cb96cc65b152dbc4b71e2f2cb2516d911fcfa2dd6b1ad4b2e3893391376165c6bb5f1eb5deec65ebb1dd6fa2c33127cf8c39aecf7e36ad30bd6497110bdd4790491592f769ff8f683d7c20486344b8c89673ac9512291cd874a36db3bc8a3ee4f23ad482eae3c317c6dc641950865eff6bbaa24124727a5544bf6c8391ef16bbad088f5f6ba55ee4717fb2de45fd503bfc86a2cf6675986acab89335d8c65f8c307d51694ce395226d4d7ff19992c211752ab405a0b179d27c78e7e3dee15bb24761c38d)))))))))
(br 199
(br 156
(br 165
(pk 7 26 0xa1b6df479328be1e669d2dc391c1a90fcb287049b926725598f9972f2d88822b6d55f877088ea14dbb19f3e3c652d398248275864ee355b051e0309d34223d2ac06f141e1d4590c64bfe7cafbbc9d647ef25e43a6b64f2e34970e9b4398eda6121125c2937cae1dd1d87745b3edf1a6e6abe28495f9e2866722eec1eb3f7)
(pk 9 34 0x284c125f1dad4462fe19cc0eaded88c863e5dc448747b307f640d7ac691c609d17f1a88298a0fbacd85f5b8c5c2474a6a151718bfc41bf60beb4cce7565d590e1207d7f3c5b0a8d5b4aeb50195719f17a794cb610bd9c783f9e5bfb2d6acb6e605e306cde4713d428ec12360f5632f8d91e648f1f19f2dc5b8d6f2fb559cfc4b5f921cbb320d8f0f48efde696cbebb338f2db67aaecb2ec8d35365774247a6c391eb1afdf64787d8a3151c52cd0a16f648f4f5db5a3c9d7cc8f675188d862ce63043d0bf8c7c6457db60d5379ce67618b064e851738cd89a3e12f907f0d3e191e3e51199c8ee6becbf0eaa45b2723796d3e9bcb6e723fab091f637cc8e47fb9cd1609619dc0cd5a6afb5188d45f22f0f43e5f3304a57237adcd9508ec878fb5237877f7d7308ea8ccccf9ab23043d64aadd6c2d343d452e9a2f35bed9be65f97674ebe32ee85298291f1617a69b27825865a4b87d56b56193ed941))
(br 166
(pk 9 29 0x2ea775ba8d89e741bee2ccaa0d6a698eb794ad792e9a43088d3e2c9bd0ac9c954f5ea0f33935144d2b2717f05848649de241e12611d4a9150417208c9d5871b7899d9420ad83df1ff0eef22f90f56a22f50ad45cabea3c5360c2241e450490474695e2c86f89ee743a827ba28d85c123c4b6f1d51d7b8f506b55f2b277c83e1a7fa86bd2b8c6eb6503e1afff13fcbf754d4777b9ef5e27facf7c12c9346db13e9e0f4bc4f98c3b4295cafb53c4241f0d23793ef941fdfdcc361d872d03ebd57822d6c943a7de20fe08688df34d3834a95eb2cc5feb893b54617353ba8c6e2a570b8caf6da699a5c9e0a9d0c90eea8b717de54b63a41168f835345a0d414ba2d3e35b64ea34199c637152b91d2e2d3a8fa55643a6c9bcb0693c3e3a4d9539c6372fc45fa109f155eb0a1eb56a9cc15b63a27e8c7734e550eea8339d1636f16297af172c31c3888c520b249ef1256d542b7afcfbbf191a3196e4fad4ab176b8b52e1f2fc32dad5e96e6b7d05ce75b45af5ae9e5fcd53c844096719f241f13d3ecc5ea7dd683628ebaf39a085e1f0bbdd56c92fcb753a69b22c1b5e5eb0a5d42bb98ae7f1cf)
(pk 9 35 0x678174ae9f24c0f17eade5239641732eb1ded8d07d0355a897cca6baf06a095fe20bf2c140ac5029beab2c5f03e4701ed92f00dcbb63161c4f5f050d4c7719b7926f2ce452dbc4e864c51babea9a1ec78a999e30facb99c82c9336ca6a3dd6b7c6c745a2a6abf705f3198a595091c823bf5578d83fe29ab2c69b055e1a6947183d5f2323190c226923bb6a236873c66adf3ad0c783ef11b5123b0c5acf338240cf1f772f9f3ac458d78a880f5a45d6a1057c8cbdd6ab2c8e95c7706be6bfa866acea6db262a6b98b6f15f7582542af0572ce60acd3392e8a4df764a1c5e31ff855d363de2bd6c8248203398da0c079ff5e1af97bb0d0f763142ae176293cd617fd968c6a10d0e818ce8863b65bff04424a14123fc44ff707d77864b828ee671b53aec22eb1685eea75e267b14bf45867171f34ffc2ff3ecc171a50a0937dc5fc303cb2c665ab273d72ed1ee4e95d3b1530501bdc1a9b45b8aebf17532bec2e4f1274534e890c62b391cf11ef5fa6bb148a3532a6f9a686174d4cf6cf11bb533007b39bc9aaf2f05f0c9aa2f75b61a7662eb88e4d323e4d0918c3a825995)))
(br 110
(pk 8 27 0x8b0e9dce66280f4e958d26bb91bfc542731e23c65c18c5b7d564f23de3fe168491eb7d26fb2c9af0672d355db0ef81fafee5ad79ae36ab1a5f8738307bae0de6bda88ebf4994234123199907565bf72d65c04afccffcb5519683d1f97e1a976b9be31273df8d4a5f8bf456a5bd35d91bcb51a24ea26c9e660704832d168f24f9e1b51ddc8f1b699e6d701ec52ee8f9d32a31507b22bed7a8c6c8e629993ce5ec9b2645ae2b5cd7b50e7ecbe2ad464eaf4d48ec1da548de477b8d86802d357b99f0d3952e7ccae5b1e8675c1dd72d0b5aef9578cb38f2d4bf6c86b96231f89)
(br 126
(pk 6 22 0x6bc7c7eb8fcf3118cadf5141b3449a6743bdf0b4296fc3c03dcc2dc31ae7446d321bfed807cab64d71fbffc40ae33621bfc8f67bb)
(pk 9 39 0x18475ae3baf506d975b938c8c6d74ab04cd561f75e33aff86591c5fcb8058d17c5ff551b656fb5eee9edb1b34d7a95c31955f6a0bfc695657cd15c8ed735aee87b4e940a97433fc3f2df321f4190635ffc6368f294d7e7c655697d5db21d05ea529879f69a1e9e91d2f125b43077fd366448cbf1186753c6638abeff7cd2ed975af4a97e3667091dfb6890d4524e0d61a0905e31b479e63bf97be2be2fa195f4a5bead919eb8b6663bad46da69ea5d1f5ef189a20378ce3f10cd6f1272a2c266febc91cafea1da5055f278170c9380be26b77dbcb093d8619649d67d44cdcfde8350cb61245d5059ff34be43ed718c7e49c3346d8673a340caf7186b0c121ad0adca1a77c5fe4324ea21527d0895a535836848eff6ba7abd3dd12ffc11f87c368f324f0cbbb17d2a665dc4fa2834d52e13869af436d5675035d90c32c9381e23ba99c0b2e1cebf8d4ab53dd0556450490d769a998df2caf38d298c673b5a03c34cfc41c6a9040780d854a31af807d081c5fbb1b32e7835ed516f707def46234103825763f3cc898f5f1c7fe9e3649cd71fbfd767236071d47852d)))))
(br 104
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 80
(br 192
(br 126
(pk 8 29 0x1fe2dbd0b7b6a83daebba926b01e5f39f9be059bd9b549ec2051382d7f8c9ff5f407b05ab4abd4cf6c1cadd9cd43cb5bb1d6daee2b96cfcb6578b4775b39c8287be6d55f61cf01f05d32fa9993c8a87aec273f841753ccaa8f16d780f4d5fc1febcab9e69ad72a9645ad5a879272182a3cced5278488b5d49bf1e7fecb5cd56e7b31c9e689766c3966b65f0fc67fe8f6b8d9a4aaef9ce8f9cab5d84ee34ab6477398d954bfa2be192a2f23f671e5e7529273ce2dd317f54377a66415b39f97279c92e141fe9954d1f6c3e5dadeb87e3a4d7d53323d3cd78923e544f49e686c97b70f00b4bb0556b558c02c7c3f9a2ff5191cd287fcb3adae2d3d964cec36a93c6d6387f18b7c59aacaeb09a959e9ac3330b5c8e62b8832a4f43e89d)
(br 120
(pk 8 26 0x1347556412f2d323ac63f5f4d517fa6f0392c5a358492b8632b32f22fe9f18265d14a61b2aa3c7f63208bfa625505a43fe4e25527e59451c32c96bbea4426b357a3ccb44dfb08e92ae4bc9a45dd7d0495d31317d7495b4a2fa19ae2dc67878d56b783a7be21c571751db24b049fc060e85fa20bc6e4d5aa6a517f4c865d195ee2d2f974fe033bed76b48e4b28a08b53586072684cad5fc51d725a3da6ef9543e3fcf024e5b6446132ab5c966503874280fe64dcf61b4d493323c3215b294c9603723cd2e8647b623e54bba6f1bbe579984a945f4338ce5eb9fc09cf12703b52887fe35b28e128eb9444c83c0ec30577e1fd98839ee7)
(br 140
(pk 6 24 0xbd7267443e41e8ae3a3f4ba7a1b6d49137d7c5fa2695d17f3c77e569495c31a61e5ea552ecf7f99c7943c4e6bdd90c9393cea33a236430aa1)
(br 135
(pk 8 22 0x35dcb1552e887ca29e4759f2883ba0afb4c0e5b288cf8edebd0a6ca79a6ba2fea4543d4bf9d6ac13b655ea1f2cbec7e1a143d74637c65b1fd271ca8694cdfe696e7a4f38eace86bdbc7fe333b507c3fff81d429b631445d37c68f38ed436d7b79c68e5f86dae8f6cf2c35f8cead51fa9128cf4a99d4740ed543c8620d29acb786fb23f964d1078c293ce58481342478fc489e75d772c3e3f24e65cf0287f3a5d3ddc8c6b1915c250f77e5fd6a5ba25ba1196bc1f94c5d04b5c3d529ad6a9abec3678fc0c1f5bbb)
(pk 9 29 0x97bdb024ce243b2a8f5281b125911b0c0e5d04a8ac6664b72b521aee3ddd91cb7c7347b9a6b1a375ceb3c8fc12192af3b6fb38eac72951b2fe0717fa666ca67996d41b770cec97aeb3cdfe12237846f1a135965acd21f181354d9ed777e0777d74b6b5596d5392d597086634d48dea58a209699e6a521aae6aef37896e37392b76516bacb4707ca34a1e88f3a556b0e4ebbf859e35cdebb90ce789304babb38ef5fe0925882bd4ad7facbc247bcc7f630ea681af97bd426fb8fdaeb7d37b0d84e74480c93bfc8e436a81c5f091b509927aec28719ae7e1f328f6c9f363beabb93caa74cd0f21aec1247259fc4a9fd7ad48baa6f5961321a24a2bed317c8a12724da139db2391d704d6cf289f88d06b52ab64f30d5f21b96827544818120e11f7046625cb35a7aeb26a1a978f26b6f43c5fbd22428fe1932f521e1b424bbcccf7527b355465ff1f81abe97053aca3167e2fffd42553fc973f2a9fc0a8655baf97c671bab641ed812209d424ebe55f4d50a7a35d8cce8b1b038fd468e06a557c0903bbaf)))))
(br 126
(pk 9 38 0xc22e79d2fae95478be0a2d2f68c22138bcf9b7da2719d6f26faf9e1666728cced6bce83c3b349528d3e6523cea88fe9bc5e738e732e13d4f64a3c3459cd6e6b5462ad1ecc4679af9cdd466cec28b6cd788eff4dbb0fff9adc74d633afa9e718b45ce324afba84c464b4ed7a41e9575a3cf321949972cb5ce321f9c971123cee27de73233a3a7a0b4774e68762b80f23ebd7612c5c772cabdc6eb2dffc27d7bc64733a69e6d701e8f4a6a48bc4f6c0dfb3431dd831e5af1a2cbf8f25b3abb38fe7060de45c3ed74de32d59a0a3fa53524cabdb6c339d5f58447bb5152803eb32fb5a5ba28479d417a66b2197c3b845ec31fd461e4d44a6a87965378bcdfa885ebe3babe96e832f6bf3cd7558c866b78bfcaf53ff756c9e6821fd9e1dd72f78d86430ca76ed37a54d6a291c966fa3b34e77f9b)
(br 111
(br 177
(pk 8 30 0x38c3e3acd7a28f8f043b6f34c15b831279af85f67a7ac13cd6f6e54f849144fe113e9e432240c3ab7dd882d82f7e30a27d271a68935a7e723b17c3f8625f2c452beb8ccca8632ac55c7d8ed2ac2bee591da5d47a9fe950d03d4255a69fc2f92c0fb3c127a74e6bb61a8468fe9ae593e4bbcceb6f3078d2a5e0d4d61eb82fc1124f32f9ac22d48a7a1ebca479d1820921bce87a5c7c55c2a4cd654c9703c4bb7b96753f977ffb01b5c65a107cd6f747a2d6f6c88c1da7a79a5de723b2193c0649dd6acab25cd0bc2386bb2d)
(br 127
(pk 5 16 0x25dcb35b043496ab11837aa24a2332a44ec9e61f34f5c9b9ea1)
(pk 9 26 0xf71457fa4401f57ee3e912f829177a73b0915ee3fb4cca44b33cebc8f007d2fc58f8d56e52796e452eb0e2cf30fb99c634c5c191e967ba39ee479c6bef727f48ca916590bd7f5c6728ca32d79fa459e63037a448f76a2e33a98c44c78d5f34c4424a1a8483c651d01f3b0be0d15c5f7189c8f9ebce0320c3b773f8cc3fd1de433f533518b344ca9da7ad9af11274f323a5d4943d452a1fda5864f79d3df72bce32fe59129da8eec7199c96894de6b3cd7e6ead10467dae03d12951d098cbdc7f57b8c2f3aafa5515c755ef7516c847040e8f57d124327a5de7089243f97bd43a0a641ede577238449e31b585e95258926b44b5cca3ad37bcf4e321d08740ce4e43e595e4deca110a0d1dbb6fc71ea8264ee880dbf00fd74d2f835ff3a80de734b795058eaac644650d7a25ee9a3406f67abdee231bf6124d69aa1197582915863fc580f52c68c68b79875c112d7d058b4d4d5623458ea246b3c7c0f7dcd6798ca852e31a0c3effd92268c3af38ef2a45bfd3466de04fee8917a8b3dd54631a84b3ae60869ef7a3f8bdae75964b43259ff5081a99e6aac32ea3e33f39a6666ab48bc34d619a13a45a6a5d56c12582bed469d87d3fc7f3)))
(pk 9 30 0x8f17dae0b98d16b784d65bac755f67c78ce8ea12f3e7fe7ce682ff3df316e1381e5e0a6b22a585e478963ed7195e8ea1f9e9e0fe5e0a6b1ad749e3a45110be770cf985ffe821dc347ff710cbf5eb32fcf8bcb54be0a2c96fb137b3416fb9da4d6f751b759cc5f333490583563c6ff3b5f4c3a146917cfe0bee3dcbe82b79646c7faf105cb09c5d3a0a179fccc82f4ce7bd0fe7fac9915eccab25aea767317ceb5cc11e9a649218d17a2f335d7cc8a358884e434bade49c153e79cbe5d9a75a10ea7f19cb4f47526135bc8eaf6c8bfd7761745d34a88efd3e82f390c7f5f24ee5f19649ed350b3d7612396179659f9c2f9a0a87815145b9d50aecd33dcca08d22f5da6de8cca2825bd785f678657ba85dae032e8493e5434ce8ce1135d0599c6d633ea88345857c9393c20a946c23824f2ddc5758ab5441d979f39e84f3ad54a6df66882249149f2e79c410f92c2e956bb32c8cf853d4b927278485ebb358766b0c9fcb068bcd7e30fa3c2e591b33c3c669a8657d09444ddf4e8cf844fa4934250f0daec74495f0e7af41cf284ca2f0561a8bce1d5f0389))))
(br 110
(pk 8 22 0x61670522877ef814d7a27467bb92717d540f4ec58cecf8ce5335cc65e999150ca2ef83985ca847b25a791c5a9cc939ec35ee8f3a27f199e18c53bf9ea13cdaa49cd36627bdca897361a4b509e6b50fa0c7e50ff849ab57c8bbb3cce9f32fa3b3598755ad748acf92c4769e94c8661666997c2446fcf0e930dfeaf7b86fd874bed73083bfb3bf2a79ade4b0e9239b38c9e0ade567c86ff6b5aa7ba1f1)
(pk 9 37 0xeff89f3169fce7279c8d741bdd1673e32dd56951fbe6bd7893dfe821dbb2ed0c07b3c551b3cc67fe33af3fc0f0e9fb149529493b0cbf9acce5bb557ac2c518de2738fe8f0ebd8c56fc8e2d3fd1e86cff38ffb55d8fc2701e0a961fc1c7b9d5784e87862f8bcf840796ea102e19caf43fcf25874b443ce9ca8505aa677f90ce73b9e2bb79c0cbb090d00b3cc1a82bb03b817df43d6a77c482ea890ed2aec860ffab5ae1f7faf567c3594af9bc52f8e79e78438f0b283b8583fc57a5bbe6cf21b4dec416b28eb4513a8a105c6a2cf1a9e67105c81c1acc57d1aac8ac35e905f343d9e477f90da6bb30c69c93c0e6710599af7d19f84c1414b308b7afd515ecc6c0e3bb9c52e12084844e1229cd78e8c66739c0c053090577653d9d4de470e925a55a60532180c8ad53e677ce9fcf13cdaa957cc7f867387f091ce0ecf1075a6710694cf1d20a9586cfce0d4793d9ea2670e9fce72abfc9609a112c8ed77d87c468f513303b3de723de6314fcbf3aebcebfe38df3414f1b18b7651092d19472cd860350aec0f5f))))))))))
(br 122
(br 126
(br 154
(pk 8 29 0x2bcc7392099de70dde8dd4e4b11b8ca9af4e46e0d567c7777e1be3a1d9aecb1f7963b69eed18cec19978f3ad1ef38dcd4af51a396a6af2a9706a7343b3d058be68b19b946cd2a2309d1e75e3a1d3d419954833bd75be78cca5af9c6cc7cf11a3f5c1b9ceb7c02cc2737ea5788456c66648a875d8a58a1e72656088d1f26149b9c7af1629df3c6372378056f9ed863614f1a5429954d237bca6a6cf4ed6f498056fb36267a8edbec468f1716ebf640dead05c98db684d5e8fff31c67aeaf17b3c57cd7e9058297328bddfb2012bcd86fe4d7d53bec436e7759d662cf2feb62e5bffdd)
(br 160
(br 166
(pk 8 35 0xeab662d31790d86fd055e917542d23d7559aea66a69d2dca33b543a68f6c45c2fbb9d5355b93beb3884ae96b5eaeb550863caf4cfab1c64f68e11c622ea31fc1e4d5b7950ea567badcc276bb8fb14d3611d7d7a1734eda4c6fce1ede7eb38ade5fa1c2e368fa3bff83eb523a91ec471a68ffa8b127aadfd0ea500bcae2a4cb62ef3bfd0ae2fa958ed2b8045eab0b988da1c5ff5322ed3ad79b495faaace2ff15339ca33675b5579467739a2c8fab862731b0bf74f15f79cdd9a4d2498e95662fb04e53b0a9cc1d8bd56fd24cdda81d8cf06d946aa3ea5438f2a09de3617fcdd8fa1b3babe0b)
(pk 8 31 0x363125af4e46ffdf682dde931946c48dbde25f1191cbd6185c49332fbc437fa87ea315b8cd8eb7345f26b35ab07ade5f9c8912da5bedd6d361ca8cdb9aff397597e0d49aa5b6586931723b06f257cae2bbde23b96e47c12add44cf10bc583652037eaee01178b8bf34772dddf9e75189d73cdd792aefbab3c435519db3aec95e02eb7dd19e74f504cf00d17d5e2eb20b577d8060c365bed3aa8c2ee296e9aa6ee8c1276bb78b2ada74a56ac6b2d99660a3ff90df66983534e3dde73bbe736198e83fa789b11e4d46cf7519cc40eedb0482aa6ea585b9b1ea5462ff4a90c87d4e912fce0ec5c8f3044d468b0f59e550b9a6f3ca92e693b833a8ded1f))
(br 164
(pk 8 27 0x67ad4be327294e688c2f03c0601e2fb63301758466c6653866b87d3b77d163673e735d6582baccbe233bac9acd8b046717ac64b29ea5a98805d5e76cad8b8cdc43101fd55419d39e317ae72c122c8c6cb6679eeb79ccf6267d18078d97e4b22af4156aa3459ae56797f758b96f2e06762f6b69a6ed93665ca6bc051982b946a62652e4b75954626c75c75b17ff00f2dd5e3719ffa2df25ea2caa655bea21b89cfb16797d047f8779ac4a4b56a6b1954d2a48c462cffa43188561bc4e441ef2f52c1967a6b1ef8b567cd335f30cc516369700bad9eeb4a67af5d4be5e19ebbc5c438f50dd985c96452fb9c4d5f0fb3c62ced8cc0ae2ca77e5f1b45b5a4507d9c2e395fd358662b60be7e3)
(br 166
(br 115
(pk 8 26 0x7b5e855ab5de2a97ad96cab4a6953394bbf2acf26b9a7ff7ba9df851796a9dac6176b479397799dd6f4bd5b6abbeefd497543dde0a5bb56d537ee9815bd17cd515d67d6f67208355b3fcee75a37c82a6e7539eb1563eaad28c3f87d0d62a14eb2d47db579295a6b7af4e71b80b0de8c2a63ea4bbd6c178a07f1c7a31ff43d9d8d5a3058716b4f2a715ab5560d43d79c7b1502db7fa8c5d987b3777bfc9a4bdebbeac3cb57bef39c4efaaafe5abadebc4938ee1522a6bbe6939e3badc549905cba1cea140a6c67de8b0dc2ef97555a686e168c245e2ef9a534cf6cda4163acb559cd3b72879905e0a5aab95ab4ebde19876fbb5bc816d9d66b4dd2f463ad3a092b67ceabf9d62ca7730dd4d785e6ac3c0dfde532d7a63c6a5b96fa91dcd5a5518bd67bebbe55cf)
(pk 9 36 0x53a5d9e8b9a5f5d5f32feab0766fdad77934c9349267ea86c7a1cde9b4e57c02ead66513789d4f1d9adf1dc1da2d2e235df58e69bd3576a9307be60b9c639cb34116e9d91d77228519816878826b4b76a87a73814d99abed00978e48eefcbfaee525729ac96df4dabe6797905ef28b77e94b5c302b4e66d5df28d45f94d164b179a6e5ded6f8982973c4936c5ffd22e1cb52d45e72b71eec620b2a2cbd453c46e7332b9cceef1062b86fad14e551575a8dde73b629ed8356b534a547aa2f48a82555fc7bcf3561c6ebcd72dbfd820ed7c02fd25cbc5f0a458bf4ee660a58025f322fcd3aac7b445af9a6cc5f466a8f48b87105f57381eb343d0e0aa4678636e22da8ddf72450b8f2d6b54cefd5e8e734ccaff193939c732b6a07dcdb22ba29dfaaf6b5cd334c5ed5ce5f2b3ffa2e32eb599a61722b54caef87585f4d99cb5445ef8c9ccb6abe2dd63c30723eefb32df2327b4bb5ca6d55ed6affe7))
(pk 8 28 0x2fe13bfc596a98f9c626cb71545931d31b7520aae5f6396c5fab9eb7cbce030526a46a31535d8cef97ea8c8ad6af45e1e555b6a3ef8f2dcb633b5a5bb548aa757d8f1537fb5e69df8637007d57d8e698b863de6f680b6d94efcf14fb5988f136b8dc0259323313598ce0b9a9b754c1593e48cdf5bf14f3505af80c67e70874c628f366520b1bcf19fa86f064185c261caf3926772a63a8df2fd0b9880d3d18249c061be78925961b8b34ca5cdadf8648c326c37e7257a80f32aadfff66e501e67ad8355be7b6266fb1999367fca35bb1d1c4f46c8ecf3725bceab00b5c07b6482afaff33c5db52f6a6799907b49a8b99e47d320b5c146cca977fa9)))))
(br 120
(br 166
(br 111
(pk 8 23 0x10ee6f972d50cdc8d07d1ddf10fa668a39c0eba08b3869ab1710c1758c44c82e6d72556ba2c630fa4e698d22e2a00ecce6acf6334f946b251b880ececa239562f4e10eb1e99c7e5058c9986bbe3bf38de714d5ae1a45f920963691120f0ffb9b5fe27db45dae151169cdb632dddf3e41cd31a1f076bbcd0731645b9a5dd70e67416157fb5753a775e0342405a290fad5ad5c3e5baee654ed632f24369966207c905c17a32f2de870bbbe9d850359cd6736b85c6467be86fe874d2f2a7416f2975aa11cf)
(br 106
(pk 7 17 0x1bcb135c5f1f3bf37579f22e5a886e71507e2b92a8e3045c6b32fe758bf462fb95dcbf8cede73f6586566bba2c3557829ccc5ad41195afdf2097cf6070d074b9cdd9328c6fe3185d9a6fb7297f77c07d531cf)
(br 81
(pk 8 25 0xcf72ca7f72b95462dd9df2d5a4503abcf7090a8d7f321c045dd303432d5ea30a808d62e0bf2d7a4f8a7b56fa59758c6a3950cfbb5dfecc34bdd9e126b2e9edcc33256d45c6d5ef716f46396bb7a2df7d6789f092fe6ad18c0581e1f791ce66256ee4ec2bfa9609149fa05c572d5c97708f7e4ed9ed37badf358397f1f1ae96a31bbdcd4db94a4738dda85c0e87c91ae875dfcce3db33897f07d144bf98ddce6fdad06dcfbe81346c903af85f92dab9ee5bdc8a72092f8dfaffdf0500bb3de5bea58cdcf8606f0e2fff949ff5ec906fbb91ca9d3b0a3ae2b9dfb96645743bdcbfe996649ceb4875d13ec9cf41)
(br 66
(pk 6 17 0x2ea0f66d6bbe6af7a048cb0be4fb35efcc69daa08ba66342e83b58d6d26d00bbd623320b728f2736a99cc47c83bbe41db8635a8c28cc24afabc7977c2a5d348cf3e6889ab4ec9)
(pk 9 23 0xccb3ffa6af92b79cd9e1226a65bfb90fae43c163dc0bbd33def340ec7c55c39f301e1f3ddf1043b1064d160da1c1c2ad72fe6977c8212076ce21eadc80e55b9af1aad71dff3da6677a2fe872dd26ab2285c87c1f721ccd7c4534d7ff4e4e65bb58e654da32cd239df472bf9a99ad359ceba3928d9a096bdf004e63341cf199ced685cbf9cdbcb7d4d6abbf8636b320b10bf35cf998910252cdba65fc09df4e719808cce746b9e67ae9a6cfef99ec41fe415fe0484ad19e517da1a33c9b305fb5398db55e5da637a2b9a5749ada7397ac415ec43ed33499f22e8afa669a4ffc095fc9ad303b0daad0098efa2e824c7be5a8ccdce72fef96bbfcf9934117f0dd8ebc3719c7483a75c07730b9ec07df5ab9fab8bd07dca08240e8ae5a8b51773824e28335cbe82cc38afefa04907fc8721c4bc3b3eef9a48ae82bd21d7fab03e1bfb33daf41439415f1168c415503b1302eab7d1cffbbe336f212559befc66c45f3e62c83b35eb7d19ea954df58883da73c873d99a8caa0b5f3b11)))))
(br 194
(pk 6 25 0x39f07ba6d7556e8a9998f8ee8fa8b27b1e318d3b6356f374c837fce25b519cccc64699dbbf2fe874f5abade9f19d285e8335f773c1fab06d789f13007ac1ff7)
(br 154
(pk 8 26 0x2d8d88e5e9abd1f0b82a3cab15a67a5a2c47b5297ebec2fdd6ae0102b8d9b853ace79494eaba0b0a9ed43ad44d7dc2b49603dae596d5b9e92b45c0f97ad774366df70570da6a520223eae2953af45e017cfdca8b7bb3b024f4ecff79545815ce69dad526d9366adabb5c6c5e1b8080296770021325b5ce6b797e7b528ee0576ae8f6d1b95320d93d9aabf76cd7832fd017b87ffc2f1276783)
(br 182
(pk 9 22 0x27a209997aad4e131865d1153aaa0d75f361a2c26473285e668234419d85e6c7b6217c78554b17048d69e93d2fda2e86d899a9df6938cd3ecacaaada836989fb2c551377e69cd19a1a7a4d4dca910838f1a82d46b2c86ab77e67afa0a0bd551cda59d711d47ba3341b74ba116ae7db3f4636cbf8d86fbbee0f66e4f88d1c6c360239cbc4bde436127beba3d3b4191629cf170ca096d1e5f23a2c460cbcca39437f23f553d6fa962c9bb729498906826090413ee363323f3c468b0b8d988c77db51a1ee86366e092596f3c3766230dd9dae67c79cd3b132d41115320af40e5d27a8f8ae3446efd352f9985f68cef71c95316676b52fe6b34c0d54d8666cf16e35e7fe8cd145dde4e7d3b11ac6033997f67838cdab7730cf94f76b3cbf979be86afcd950353ed7ff)
(pk 8 24 0x2bdb40782805350ba2dfe324af13ff88d46ab04f1e836d23cdc008246c39bbdf8e62e00e7bdcdd9a6eebdb1362ca34f8c6a70bb5f570036d2700435b556d9619b1ec960f7bc8bc78e52383b09abc13198dc7863b6af119369cbe1ba0873b7167e8ce0e4116ecabd31cf1a52417ae004d99ee758d3b2f8c623dd0249bd753d42990d6c073435fa24f0e5f0e55d0b822aad02b84c1a54c6c9b6f6486341727e9224d03e7872846f472cc17044939ee7a4702bb3cda6d0ec41a6207c3f795)))))
(br 114
(br 154
(pk 7 28 0x1c5e4fc69d2a49ad0590c4259009f95bd52f2b7c825d47ed11ad52667eb99e2e52d9258dc6aef71c5f94aed399f22fc669cd38e0b47b106db3349a3be6ad89d7a4cabbe58ec156a333d06feeeb9a817633b149c6c5effe3571babd2ac51e9e808bb89b2a9385ce6eb6ba1fee739953b49b05f232d5c32c962100fd8c76b48a0a879ce655ddfe11f72bc6e9a9da181e83)
(br 166
(br 115
(pk 8 26 0x1b55e69caa2c939df857e914bf1551c9f028f34277afe7fa55eea3323dfadcc396b10bbead8ee546c265fd263c865a4ab9c4d65b8b22e6879c9293db5a39ff4b68b4516b16718d4075beb12b5e34fbf78d36a570c110d1cf7a08f737fde9aa4a95beb1c6b77c3cd6e48e56e3561934d63180b43d14ab24e33d4f7072be846bfd1a56c48ade9d86aacd4d0f7e81c23a62deae7893a6bbd6d998e9a37f6c6b4139c0fbc9de9a08839a9b24e4959d834e71a9bf21f906a2c5b660a2e3618dd6c905ea18df2df9a6666e5dc9518d9b796e52fe3c9fb67c6bc3739561a8e0c7b7bc691b837bf3cb78dce609b4f6ad5de3382c8ecfa334d0757)
(pk 9 29 0x415f5b0be35c54babdee39fcb91ced10575862bdc848444ff7e39e923cafa9472022f99f1cb7ed68c909c73aae8af2bda5caee71bd49432bcf76919f6fab3e6fc8a216ba0c796b74cf77c97567d570f01ed7bfdb46336caa920db7f0e637dc7bf91bf69f3f6cf9bbacffcc00e499546d66b549b95f32efe84fed4a9272190fd5df2e7d77f148bf4954535b31ce2289fb604aea5dcd46ff7b96f69b59b89f313f6ce208b3328385fb79e46b87aa7cc02e2a764725468f2076b4a5fe55147d69f1998c6cbacfef0d357b32bd0fabba846612452fe5dd5039ab8641de4af5588baf23aee6b3d8f7b68a97730e4faa0ef4c86339249d4646a1232bf24b52895f70bb99546e55eaeff6bb1ed8cfaee077154a5fc7922afbf5ad01c156e4dd7a5dcdabb8aa32545dae49c1364b5ad5f7093dcc603a55fb9e4a93ed56b48ad3391bb3036d9afbc0918ce67b8c8d6b55e374bed1ab83e1cd075a77d754245fef698cacc82b63185))
(br 186
(pk 8 29 0x5795e865f368db2b5e5f1ca7cccea9a843c81974479922cbf2a5d3369db0eb11954315e039233fd6d310094ca97eb64150a767b1ee3c03d2d56ebef04def26340dcabafdc96415ab659403f5d35034dc63b5541b0601e09b05fa365c148f4a983b4824ab1048be2e3130fbc06414b8d30c28362c32ea9435e5520b6943bc91c119705b69f0c412fd03bbdb5ee5b552594a0cba66352e42193ddb406094585d3b3993e416195468be6c15c4209885ff7852900f652e8d5a655759cfdc0236d71fae4e1a5f2afb9cce281e7bf5807c9804846e1724e3ffc2f8225fb6b7a76650bf3b9504465a7d6a6b09a4c6e5bf97bbec867cbf40c23bedb29f3f57d9e5d193865828071e6b09bdc6f06416bbfc4263)
(pk 9 42 0x7d97ded14f7f43c795d9f2e5fad6b078d92b9bb0cbacf11c5977ee6577905b2931a03d56523b82bac73fefb5350065c01a10b90caf16c691626244939cfdc8657acb0c03c5f84d1e34379e91eab891b7c2ffdd1fbe8bf45a7b378370ded8d11835ce4d6f5a8424524e6577b3cbe6c3639ebc244d8f3e5cdec73a30dc72cec362bcdfbb93b3d6f4ed26b53dcdc21a3fb044425f5b4ad170bf39965636fa5d7d914488dc276f8ee63c591f6ccd6a020bd082282578138e3b905487b87a26879154a5f1accb2ae6b615c93b93b64e0d394a51e0311bd4c0d397e4f61de344e7a4f6cb4ad50ad40217393d1ed04f8a0d108344c93807ac4750bec353f2a009137958ed6aab2c8d9946e420320bad1eb793f5e012397d3b7d85c7749ff89bee130959a260570480d5e4f955a4775a846a6a9da5c0306254696e3c6eef1b7588c8e9731c855652d96d7feae198b91dfe3bbe5b255c2636b509a423546232c91e548f376d294b116392e824cdaaf9994da7ceece7b64f6de6d0bee592590a8486d5d064fb892a3383d7))))
(br 154
(pk 0 0 0x0)
(br 102
(br 186
(br 140
(pk 7 27 0x16c429323e0fbaf4ba8fa8f69baffdae23b59feaa499aa05b5c642e8b1a7bb769446f370d3c129478dd6a4b0ba2dae0ec058d951aedaf2abcaaebff10ac982559a82255c316eda6eb29a634717213b658e11679b3fd262eaf4d9786edd3317d146ba42b63e528da7cb62dee991b9ae34f9b58f7a6af2a914d53f8f2c3a1)
(br 100
(pk 7 26 0x1c8881dc67141883e889040163483e226feb7ae9494accf11274c08caa3b1cfbaa99a671297babc5f5cfa94e594e7d5401caa7d773bf2f35467f329678256f6c9f3da055c80b6b41f116991504a30bb6bdcf141104be99efa38d741f66ca2e90e09e27f10471f1178c66734e549f7d89f1f77c0617e79d6ba21dd09260a0e185225577d8e5bb9f67b0c824aa7c7ffd)
(br 155
(pk 7 21 0x1fada1517ade5b905c6367cd7e55a0ed6f20f7e955857ab3b9ee0a3624bf45e9daac4c0b76dabe371483c14ee138fa056ae2cf15b4ed562f57fd81dffcb2b523e3b73ee2aadfac92e9546c0c36a37142eda4105731ae3cf100fdf0cda17174da7c05e3dd)
(pk 9 27 0x16cba551ff836c2a59358b3feb797e3755f1954e33f82a5e0cdb2082782345bf71fd5677f0fe49157741fc23e0fbdb2aa3d56fd030259e6c1b1a71fbb75fa789fcd36641ecf20e49ba1e4680613435e0d4a8f883b6631046e55479cdb45e5d0f8c61b6a3fc6e826b0d0f8c667038fedd77cb2a164b3dded517a9789056d1f47732a2c68c67cccc5c6c8baf6c9ab1e1060d54fd0bf9fda1997d283fdf80b8fadf745d6a80b17b1c83db4444133a0c6cbf36848b7f1a11df64db330a0e6b7170fb24a46d5e64f18241f668f679748250ed7ea749248f339f331b6a95fa360669e08ff1a8526dd429cad4e94df20fbf0aa2c6cb547d19a615afd392e81d87d2fc6c5c375e07c651795aa323b3063c3bfeaeefc2651fa9abed22016c95099c8a0763aea6b3e3cbbe6e97bf5aaaff995ea45dda6aedd16f82a57e9c6fe7cdd6399d5e379e2e854d5d42d575bbf794276ddf4d482f173e52fd4e957b6924937eb75b40e540a2dd069bd87d291f338c6a16ca3d5e107f4065d5dfc6c14a76a6ff7a7cda6d664b1b6c85ccaf135b5dee372ab25aa2fc3))))
(br 164
(pk 7 26 0x192fc3e71a939df66533cd9b94b572fc12655b6aaee12bc6694de55df603d6e68b88c03fdcf7f12d764abf2af0219a550b94fc80f0335dc4d5d05d6137c78c6446fb679055f7a71850dcbc9f)
(br 106
(pk 7 29 0x670161f789ec424de02e0cb5137e84e71aab3c1f41a7c6e8b07de2232aa6f2dcf61307d3e37458f5aef91a0d713057ad707655618ddb42ee2a8c64f4a07d3f490371a1eb8c02ef47ce2937154b0597a1aa07a546af5c6471f6b9c546fdfdc549cec6aa7c83bd788dd65a8d6ad723fd871458d20f3047bab9f35e6bd0bfc63)
(br 166
(br 180
(pk 8 29 0xc764a2d4272094df1b5dfcc6f788a1c104598cd0ae63dabbc679e52f8a7caf3371bc83c71bcfd1f498a99eb199b5845b5db0b96c7c8ab569618d260b1db55e8b4fb3d56f741041ab6b1055e5f4674a6ae799dfa21bd6b97a0b96e4b2996552c97e3ba0ddf3920adbbf4cb2d59e4fa0f6d7bae8e7cb7bd174442e6735ca451083e9f03b5c5dcf77b0d7f31c1f217897f02a2ec72ebe6ab52a2d5ed255b58c9f1b507d48a5f9889a611cf0deb98e33bcb63ef22de3425b2af1c0ae5fc2e725237d67112be2c11cf2c7de2457e60974ce45039ef6cccd6af04b5c11cf35583de5ba19561cd32a576a8ee077317f5d57d0ad7889110548cb5caaf2abc9620c5b244fdb1041ab596d98265ad2a84663d10a6f7e5a9b1cccd83632c7b465c32c6c3f771)
(pk 8 26 0x1cce204ed46b5f8843df2775b9ffb0caf95259e2c11f307eb8e2aa4d37163712bc3b4d10a95fabd1fd6ac32eed1dfb320b0ca1c7522dfb187ca549330543cd6c32e8fe417e97fef26e79349adbc739c6f6998fe6d58dc496077d64db53e667ae3357a92e9e52fd46eb295fcb6af5ae79b4e2aa33373bedab2d9278dab5a6563e1907e4c71b75e6b052a33a59c55518c15b63369ba92f772767bac355597e4b5dccd26b7bfc1152e4e53b98bf8b67863b517e521d9823f3455739822ac3051fcca2e1acff63b9d39541ab5c7338994aa5d5eda822663f974e70a9945cbd335a8b531b5709b8aab77bddfe379a83c523e3be6e181563add3af50404fcbbf3c1e8582cfd0f6fd1b5e9742b4b2b5c12d9092daeefff2cba164b3c3e171bcec9f))
(pk 9 26 0x193caed1bad42e55d567caaaf5d673994a72a9cd1baac2afb328d77b35018a51de2ff182fda77d9c48571bbc5fe30ae0ed0f0f42afd64994163ba0b9438d3a95aaccb4df698559334670d40590aee9afb83f2649bdc449f02ba84636ae2558eb54f8445a89855d2d2b3413aa61dfdf3d503b150a98892b7b065dc432b45bc91e85cc164fbbfcb5472ea60beaaa8959a7b2a905b477f08854c9693716b364c9320db6542e1baa9792aed62a907f47b90bf4cc8ebbbfc0f1e2c777b4dfab6c93940cfd255fa092aeb5388cad62ceb898d8829f3f7be25b90d2fd13375e8826adba104fc457d8e56841d91ddeff3d95e6e6af88f25baa65e49b7acf3bd9827aef7608882278b30b8839eda2081efd7d9a5874a6a954e6ad4e21701e480939b6d79980f1cb89dffa4acec95370ded4bf92a2e42254d6376377ad8f71c9bd8d171e2fafd2db68ba76cf6b8cd64f6ff35229f3d4e0d74c8d)))))
(br 111
(br 180
(br 90
(pk 8 29 0xdb1e2323f6a7a8b23c5d5675553391c6e1cbee36cab17f9947cf9b8abd299ee97326bd299c9ad4264a1827690059443ef270246345f51c45c466469f55087a31aad2e43e8271f0c7763969f905bd537f99c8575f7f0f5762718c05f044e020ae355a7d437f50adfc1f432a9cf5269743cd3771d5ef5e55419089322c27eb421f356a98880175d318cb7348c884e4ce115091ed6650cd7f785f409c7c6724732e71bc0a6a107d42ab7b95caefda4691107eed0fc71df8cb699ad56235785c22720574b9a696d75de69f364b0405a5cca6777d764ddf73cf957a0c0f)
(pk 9 28 0x1e57f905aef73ec4d3473155062327c4fb3751f2fa2afc83b089359e058c6ec6791999946e2ffddfe557c907242f69b88663e4fa0d1c95498c49bf2a73ee4dfa2c8d51465df43a5fe4afb8dcd55519f2efee7114e4544f888c593763e2689f4d37faa5bba874914223fde718f12b3d08d9f06078729ab7042a1117a775e3d90d92170998a4e84ce1f0b93e9a095081f246ef13bfbe26c6a8a71419df77e2137e6975c718cef91f42e4825081e2351972e6ab29352e4133915420577274ec2e6fcca2367baa18c7c9bb0197344dd4422a5788991920247cb9c55ea737d93219c954e85eefb7c92e4101e72150172e58791677ef2076485cf6ab32bab4cd35d845d42ecc34cd0934c8443d9e66d39503dae09a1e32c98307cccca1769baa1864c60cc7965167304b5486136b88d34bf41c9843fe0047d4e177cc827271bdd226567a0dae43498450f4d5529d343306e237e1534e68450f6780f264d3175ef329c95ecc9a662e558cddf9eea651fe36b))
(pk 8 29 0x2ee9fe3ec94d486a12bcf73a87ff71531bd7b4ffd1e4f83747bffad09ccddbb3669cf61141a8f742e734a92caf3767b5d1e9301033fef2aed4611af4ab4d9e23259cdaeb20debdee8627c7c621febcebe205708822e62107c059ed70b9a65c27c7dff56608d5ea9e88db21ebedee3e3f80442d71ba54af3b85d43b475af4ba87e44abdccb3cca6d8f55349a5c05b5c6e9db74aaff1fcc60663b2a87c64b1ab2bf69c88a6efda6c48e15ba5d50f18e37fb5994d25b9cd821ff6a76fb4f4276c85c2a970ca33d592f9f71530f51e2dd3e9a84d42e20038183bdd3331d5ad312c2845167ba8c9671470abad1e131c990f9e54fa541ff75ae32d3a1ea2f4d40f084470f80b1b9ab8e8b499153b395774b8c6cf69cd))
(pk 8 35 0x18822c7d1f47718c268f7946402733285506d7116b23c1162672a138cf25aa31ef7cd5e5ea0806ef03faaecef9a2f1df8ed3259ce097577c0607734c50f69b5406d695a02ddfa3c4b3760f5d31f24e36671d3bec2e77ce70106c2dd0789bf9ceeae7d83d7437f0177a245bcbe486d33343dfa63f7ca86c95ef80d8ec9653549567493f7e61bccd319503bec02a4dd80995f70328e8b7baed83d4f2a079de9f2a8c4c7e375648d7357619f745d78bc7cc2bd5769a257bc7c22073bd9cefd526eb85e96ef89f652bc24aa27198bd7a8234ea662f1997)))))))
(br 152
(br 134
(br 160
(pk 8 33 0x950e9f998bcb75e9ad6aff0bbac643e1560aad354bef8c872d5090f7638f1da6ab9744bc38c87ed87e263ed0e357c3ff114fc887b65b5bcfda6cf07643a9149b182aecf65b87c8a5e199e8e9c72a7984c131faf8be3be2d912eb6966afc6f155cd9f9ef17df20571f8442f52870fcb47412a13bd747924e060d90f1cf8fbd830e5b8e824e35d06818542ae1b0f263d8f8931a395b2a53d6985b1b277632f97884c045ffd)
(br 161
(pk 8 27 0x176be3e1bdeafbf4b6bc97a5e2f2272297a0e32850be84120d9bf89efa8f13b4a7da18d73d0b7b58e3777995e3d42f1abb86f4a6906a18247fa2752ee740e751a6d2f508254a0af1418ffaa25737870da0d0f2618ebf0ea11fc967b2dd86095220c5f2dffbccef328757a89e6e1befa05a247a1edb62fdabf44ae0d79af9785bea35941bdb03c985fa6a50ec3948938f3f88c1206639997412a35b0f5c54d4460d010a7ad588e5d5dcb760f51beed4ab9469d3d098ca1f3c3a3d914e9d4a0a1321d178aac3e3f9a70fc608626be0cb034f41b2621a95a6832133c15c2e2f24e4af45aba1c87e39a3cc1a79b3e6adb5544b70e1d32230e5ead7f9)
(br 163
(pk 9 35 0xea7b5fef1228b0bf5c6fc54eae64736ec819571bdb2cb0446d3098be3eb504a94ca66529375b8c13ceb8201019c957b6fd60f4dda3f8245b2e88d16eb349ac130e79994bff6932d8f90ea46577853b78b3caa795dfbd4c46a50f99e5d0862f4f2adb6b8e5ac735f0bfd556c1392ae3ca421eb05be8f20763bd4e1c213490def684b4f370bd6a074f52e035588d0f67a56a4cab8046e3f842f2f91e69d5492eea5d43c3ef1097e85e4867597a95561090c5f0e5d33da4d643c992734a7093425fa260f70f261388c435fbb2db5cf9f5290387c8ecf7eb64beccea21d15db5dfa6468be2f0844b720bc876954f76c141a7b9719f1e41a73de67da824daa2ccef32fd17eec1aa47f07e69f3e3bd0b65e248c9cbca9526bd7d86b1ca78dedb3c130e183853d7ca2bd692f4cbf4012f8beecbf1a5eaa82b8f57)
(br 204
(pk 0 0 0x0)
(br 182
(pk 6 30 0x1f88d26f14d552f7cbbf0bf3c72a5c153b019ef68fee4e9d84dc6172c9147e6569825e2c14b88d9e674eff0beaa2763ba87f0dab0394bed6a322d)
(pk 9 39 0x2ec0200fcc797a8e5f6cb5c6b6a8c966ae476b92c72a4c020aa11fd469b4e3052635e237eb30ac9374cb51359612d46be3752b0dae36f923995e29345a5cfcf1233cab63950e431e52eb7af48e4b00e7810f276fca9723b640634875fa9d46da498096f0c01cf25bc6ac03fd0286fc1d67f306a14bcb5426efc968784708be8a2df92255ed9a5fa614328eee2fc97f61bd9617a884dfab2c860fb4bbda85fd3f887f4a51b2949d3073fa4f33a22f1e58efb02b493f2d1b69c241b887a9eceb4e5b073684a1e930990d4a6569bf565ad44e1acb73c2f52a10ccfc86a55e9844e7f0c2140951a51692d659c9fad4bc90c5f342597ee28996eb59f5aaefd53b5becf4591c8a2f6ae9b8278d589e5183f6655b5bbf1b26fe0fd8213a5d3339778bdea6e7faed35f57328260b89e8533f525b7b6b86fbf2d2a8014f333290ca4979b9b41229ab6905978efbf459cc1da56bd4d82935a90fa0163a0b35aace9174cd3048b2a2ce69aa66d375ba8dc0255cf26b68b5574ee1f8c778a53ce4b704b6bf4d21522af545423ff185b6cd32ed385b6a053271b5bc46e7980d1e5f0dff))))))
(br 180
(pk 6 31 0x2785f1649fbb65d65fb688d5421d7157f52e5217a5ad93d44ca5d6a98a0b17aa96d7eef75b68839ec1399492e1c4bfb7f82af15b6398b3d985f1e7e32ab218052a8375)
(br 166
(br 114
(br 120
(pk 8 28 0x7e3f73fd28ceaee55c8282c027b5587e4f948b83b028eb3c5ff60bd96b639a39fb2a0baaa0c06a73b98da55f6b7b466117eb3ce717a89156d7720a582d392c9984ffc72a0caaf79d87e7327c3f52834aad87e5e4ec3b2a9fa662fda43eb0249697758b4825d4ecaadacfb5199c804175d2f8a4eb3d2a55fb904aab7f22a9ade521babfd149787555ee7349eb8e71f33adb562fa0a88cf9f19db3e494d21b291fadb6a0ccc1d82805c9fa86f71c914d243fb004bc43cf370fe358059bdcf795349ee74f70ab3e4167b1)
(br 135
(pk 9 28 0x1f2be17ecf1df963b1705f691eb3e51c593d9ca25f7847735a9b3e43d522df343b187e64c152e4530523f50abb1d9ac849bf577584d422f051dcb24f906d80edac042ac84e6d95734a684c6bb51ac5cb78570757d48d61dbd4c03b4ea26fd52fe071e58ecf528d9a535ad5a948bb136be5341da764fac67262012955ad70795625a3b32c6cabb51532ac5ceab59d80255ba86f080757218bda6e67555c98fd5f4fa14cc2d29bfe2aea21bfb93a299a48e82d343d20bfca5b7dc6aec7ea2df535633ef02982b37f23ee659570cd4cb8d6b3f8ec6c39365939b04842f8ba5c6ed45205eac459f6d75727b6098fb8e6622ff7a7c4bbdcba2ed2472cb7b89a4cc764775310964f56cce6a40ad25a89ff86b4f393484e196620a259a4d25948a53d6339c139ec94736cc5dee4e13f9fb0d8259ea57e6a615ab2cb2d76abca4139a8d8ecfbea02fddddb45287b1dcb89aa5de36c4dbd60debf270da7cd717ea7fc14a7a76b7fdb4cca5f8274108a1eb2ce60a6b75a59b5a6a51493c6cc5a734d6d77277f92c84526af349f4d4969775fd3f)
(br 160
(pk 8 29 0x1b4eacc7930e3b5bdaad2b59bfadfd632ea3e85dabda0a55c82e2af905a2bac6af5b617fd5e52295751adf596b5122c1eb7a2dc59d9aaabfb498ab1070bda4db95df9992dd7fe49bec02d2299700175b0aef6244ab8d94914be753a0a7597da9df78bf47073937552975bc82fb795b4c2ea9639c59abfe367e12c255fbca17779f872ed0fcdadad424bd9570773424ce6a5352cbca014a9577d9ec7a0ed6fe29a55bc3b1f455a6af5176d453561f9b75a5c83f239cf9ef553682ea4eacc933f14fc9df2e55758db1)
(br 222
(pk 3 5 0x95fb7b955ff5641)
(br 115
(pk 7 24 0x6d1bab36a9143560a2eb57bbaa0bea6b1e5dea50cb43d771d2aea22afc99f2a39d30a98523907bf2ac1422db8e5b1353a663fa56b5a077ebbeac8e0a82e925b4a847ab0cb208bfac298f62f59f359c9ee4252d26d751afbc6bab67ad7ecd31ef8ff334efceffb7fb93a4c8e8b7ca6905a6595bdd6cf3f)
(br 110
(pk 7 22 0x2ace8e709546eaa647228120ea2f733025af67c735d2d6de55b082bd9ae961def18549cdf6b213ce5fa52c71c93f08bfaf56664b2ac24b53944a9ab4d441ded0bf12dcc4bda3613c26dea4b25d3f157f63fb60fc2e5f81d4b4c5342592a8dcba6695cf)
(br 60
(pk 7 25 0x1cc54c859ed3749ad2251fc943f6279e4c24a73ec763c9f86e773981cca4bdb284e65fea74377386e9660bd8abeb41086cf8a1da59f4f0523be452413f9c994cfbc2ac852eb3e4343df35105759ece5691db6a1084adecf)
(pk 9 25 0x1339cb8050f398f239fcce5fa7d838da928d0769f6fd1758c3fdb0e7b50a7be9ae0ff57558e53d9572b41182c0eea4519db077b425cbde293f4b826f7b4cbf67e9ae74ca455167adc53c21747ffa6567adac91ca36bfc86afb42e7477259ec1241679148efbb52ac4fdaefd5ad32c05964cad71ae85c573e55c697c8d3567cb9178db4cd60a115f13d14e91c75c36cf6348263f3db990dd49e8a6823f7f3b6a1284b3f1c4f0beeab7ab8774c3a7e9bd0a61d2cfd81dde1fba9b30aaed2adee3f5b3f8e68672369d667dfc8248434f7b9f663a5d122395a6596b85fc24b1b7edad49ecaab53ad050a7565ad961bf72964c1dfce7e29a9423b5a91057a9a8abef5148763ece9f8d2fbf95bd9e6e55becabbbb4c4a7df52efbeade178849e0470915ea61ff0782682f7ab156d67273f2914ddc02245a4559daa61081c822f515df4c733492ed30bedd7e445d5175ec8e7f84cea616b21d5db28d56fd1cfdc73f854a357c995a62523aae0967ee5))))))))
(br 120
(pk 9 29 0x78a897f5e84549377dc5ac3049c815494ebc8a30a7914f6d041f90fdc93a8a9cd695e68f75a44e5b4939795b0e9535ee120b9f23ade6e1aedb7d2fe49d7ad5a02bc7be114ad2933b076f9f773eb3e72c4f71885fd3f453eebd3921b28fd24e650addc866bab368e90d3b1fa55ee934a6fb209a4d672ba1df3bec45fca99cdfa53842f385945a475bc297704f98277da1b36b91c5a148ecab9f6a4bc9edee73517e87f2ee4e82c1da6a1307916ddfc865972e7326fe8e746373c6a983b2e8ed39fbf21eedec495b3e5534ec75b4f6175ab938dce682c1dbf426f94d4bc80445cfaac94373ec49dd0927290ce76d10c94ced69140e5d09815ec1d8b40aa28252bd1f6430b86fd04ecc3a22be499cdf2a70ba8a572a8fc6ebd31cf148da0d26ff678c3ba52dab7bffec525a59f154ec3bfad71865acc9df58fd1f7fa383d93ff6523fb9f758fb37f2d6dfcfb0ec17fd2ab6845ae95cd76dd5d7c133f5ecdaa4f9e7b980ec41cf6105dd332ff4aad3763e9b897fb25c5c94524affa8b19ee9cc6cdd9314de84a4d68e5c36c43a417cf3c730975e6f8dda34b8bfb4967f3f2f)
(br 174
(br 135
(pk 8 28 0x253ccde5399cb55de4d254edd5866522a92393a056b89f4e9a8cbdd46f93983b09885d76c25da679ca5259fa667cae5394cb84b0f7e9fe825d013ef252e9059ebd41687bf4bc5383a9ebf53493eda75fb3edb4642b3c08a956f83b47d5fa8d8669394aed717bf4e6322e3499e5ea453f2099bbd4d89e0a13390765e42abb8456ddea769a579a0dbefaae895feda636ef2ebaca5fe150884cd6694d215f19829aca3b7b1)
(pk 9 31 0x17f463687b0ce56f999ccf1b185c424bac7b46e133a5e43fddcb18cae9b46d63c760546e75d4bca72f8965e6b690bf3bf60bf3fed7c91d6f1bb0c2ac725babc41c029b45b5fc54ef909b4d772281c327f9a090e92f4e4b250be47633b49631d8ed63153398958233b69d16dd08bbcef81797da14aaff0e898966e6dd50de68bed80a32739c84c2e193facfed0bff43ff79df6b7c8aa6d3b5bc8e8b1ba6bfd89d43b472616ec25e9ee14be2f30929fcdb82ea72d336a784acd6f01688bd885e4b9fff42f12adea59a6b3bf1ce92c12a4ea31c4b5f2f354d6b799cbe3659096e6afa3659c27cce8e59a17d133521d973120e79df9aa3e53d7cca37e773ce4cf6611619ac2af104aa5f667de1b972c6146b095248a5d20905db2a896325293ff04c4b53b4755f209984ffa5e8ca6a97528959e2f33629f))
(br 202
(pk 3 3 0xee1f5fea1)
(br 110
(pk 7 34 0x7c92a14d84494debb9146ce5e54d4bc81d7a21218bb6b0c2aff7799f6cba7ff89e255d9e3ff67db3d9b4c5dc74d70f4a46bb2c4ac12ab6afbe69d9e7283b4e21124a1376d4d43d0fd5bdcfd6bcae2f)
(br 198
(pk 7 24 0x16baeeb097467fa3f9156c64d62e1310bbc43d707deea57558fe2ebec10f412f55ab0791ff5af14c4f8885ae7c4ff55250f51bb9ae7285b4e0845c0e66efbbc55a135dc7f521fcdcaa9731)
(br 94
(pk 7 34 0x3685a6ce4d607778cb4d2a0f8953e4533a1d2feaf993d86a53919ea0de4fbbcf6a3359d68a574592ceae613bdd2a832a96e5dc41e9f09d2bb0ed1b85e75a53a55cea3a25bd41293a93ed32ae5294dab421334af88214eac482e5c7f)
(br 118
(pk 5 16 0x50bbff6f12e99a6f2aaf87a43416075b6e9897797)
(br 123
(pk 7 31 0xa51f45dd48ada2c55a3eda6bd1b4fa568fb8a5953f534f5eb425977d54d3791ce7332eb4d771b179cc67d44b44f5b394fbef284a1eb5627fac24aac443653ee0bcae133dca4c874dd7d2e5531)
(br 100
(pk 7 31 0x17c53e08cdb7b998a9ed0ebd6d5df64f4aebe139a422c72d5590c9f77949889f0accb0f52e09f1f5113c452982f2b9a4d6951913e865e57c2df77794a5cc46217754a6bb4c9f050f5ee370eb4ebe4f8f3b493bbcc45e6943caa9741049d417c4b5b56fe1bfb1c5f529b37f1caefc93b1d81cdbd42759f08a76b6d32a93e13ebedd69954d213aac0b778bfee95cc43d1252e2f25)
(pk 9 35 0x1044be0b32c3d4edc9c64270cb596fec3a2ddd18d285aa5aa0934e84284ad0a62265ac652d3151ca9d86fe85372735a860b106ac5ff12e832daef964cef7b641297dade3a652db33993e37faa7cdc85a12248749ff1374a4bc65a1188bd14df64fa84e6f159f73e11a52de98175f92ded6589175a7c8e3b965df53bbc6b2de0ed04483424ee2c415b326e93f08177b6ab99f642105876a8497060f9eed46c6e968bcfd8c8e74216da8dade2fff08382ddf71b9d65b53996dd72d46d468b39885630f92cf6ff1bbed83e252be529cdfe72110b8dd6361789993e150f94886ac1f65abee28e5dd6d511af546da6c76ab17f0cc33bd3edac236076a9cd4a2f0a110494a5de2863ede2b7f359796b9b4c93e58dc8bd2b57d560f93e4f39aac77f08b683b434ba84c577a85f13fede2827220b30481d6ca4c50596e5c865d8782798f4a6703975de168510b0fec3a1d85aab89ee40b85e243049fb55ced7d3531d829dbbd569f63b13e221cac4ab95c55e5c2d133ecbdee0125)))))))))))
(br 174
(br 172
(pk 6 25 0xad51fcd5cf26f9d4a9aa92a2fd2fa92ec7f3216c7d09bac2e37ba0ed2b8a65de2eada87)
(br 160
(pk 8 21 0x8fcf4392743c14741bde7524bd0321d7df6977e948efc23a1dd55dc12d3ea4d3bdd44d09cf5d97d863aa427c3a6af391ff4b6c71324c6f7413f13cc946b151b4440687aede77eed5b51b1c46172fd4a410de66ff6e83b5e84ca4649389588cc4b09994cd3520e780c8a027ef4b2d21f79524ba6f3e22f4152c8fe71d1ffbad939a3ed88ec494bad326a26dd33050ea0855e24516ad8cc529e8f20e7815415b2ea1d3a44af11b69af8be729cf8524a2d357cf5b13de9def31639a9e61323a2ca446dab3e94d7a0ac4f981f52f)
(pk 8 33 0x14b0ac6cff3b4d05c9bac8a186f392c992722b3c8f34f3918365b1f5fa6b00fae060ed2b86d7c5f79cfe49a783a7284df2eb3ce4744294165f2e6b8065aa49ac125f2e88c84d735cfe645f0b494e4ccaa65ebba0b60b3c2effb612adb130bce457597cbab666411492b3d1f5659b8420a6d3cd4e0aef4d426f97fa2c94da1d8da5f2e6500d2fa625da6e2964f34d5b0ff4fb4caf92fd6f6b91c97461fc212f69b10de4cdb826191b3d540a028e9fccc4a73f38846e0fd19a6c58e0767a3d77f1148c8979e55358243ce757fe279cf111a0b758929aaf406b23272c7c3096ecc4dd370ea0874b4e6da1690d2817a94b79474c45a131bbfc4f4c90fd83b2e477ca2dd6c111842c534b6f3a5b3e1c2361f5)))
(pk 8 35 0x6f3423dd4bb1ca442255db4c9e879c8ebbdfa0fca92fb49b4ecf3cebe089925ef4bca940386e7297aaad7d88c7cfd5f5d872cd638844a720e51f2af782586cf030c97c0265296088d5666977cbcc3cf1ec23e79b75e22569b3d4a9ac42aed69a95aac378aec4a661647c1f2de0ce50f639d07d8a4c773cf6ad5df679d4bfc47f9dc56ae9eca9e63cd7c239a138516bac08a4cffee03e2a6bbdaa5399a70a3c3d4d4aac77e85dfe9daf4c41f952ae9ae2b75ab8b5d6799793e6b51)))))
(br 127
(br 134
(br 136
(pk 8 28 0x143e418cae28934b6464147e174d0fc36bccdcb38a9a67da01b64f0d5dc467b2cbbed378cd24e0d454ed75e8ca9512da6b2782ca8170926171fa94335e0a7172d03764087f5e4a1b46d45072a862ff5408ca95129771b96ba019c52e933cd85a6a5038d9997415cb0092d6a1f0bb5d14716d0d1fff9b420fef080446dabb1a952ee722369976691c71b60d664d5f0cb8d6cd6da2e498c85c819a06616bb6c4b649a7e054506ce71aeb5bd6af923b03a54f6450d9fb64ca11e05f2d6b0a251f4bf46e2998cf68346eec16bc22b9ff87)
(br 94
(pk 7 27 0x72dd556fb0f869cb24cd5ec217545ae07cf329c6cc7f12c4be4e5c082efb953a9aef42da484aaf1382825174081b64253927a699ed38d15766d107aeebd7ce371144034e720a0372d021bfe0d83)
(br 185
(pk 8 30 0x31f09af8c1a9f4d2388da65f256be1cf35e90e4ad972c6ab1f8c34719e586690f775e91c467e1291cbffe1f07c7ece14657540eaf2dc02ea7133be6e5a9c3ebd61660d832540fae13e4b76a10f27f04a00b331dcf190f7713d94f372c3e6b6b80d925f5d9698e1fa7cd6e59f6479519850d11ba927063ee56bc3ea70e49e67d954251ba98febb257246b675ea6f84f4b419adaf84e357a0c9f0193eef0226b300bece29341a5464f327c3e3faed3d3a8d150cae627d7ed343c87010f80c22ea519521f7a1059fa7c025eca9284abe2feb8cf241a2aafcf)
(br 192
(pk 8 29 0x198e5cba2ceda95564f32873124a43e4ca3d5a61f06ba87dcb32bbe435e89cb614d70ba292a724dc7a13652be2256c4ad5ad1b0d81004fe3af1af57576718e6bdb2bd0d40975ac0d44828a93d7784da2dc09e636470daf6b85c7f2e91584e20601ad935e2fb5dd797496a50545c4a930523b5ce2be16e36eff19d5ac72886e4befb018a35f0201499e61fff3a9e5a31b0087cbf5d999f81bc68127b082ecd2b805d44a39969e61baf0d9f97cba4b6be78392d9a2fade473cebc9a343e719f9b53c2565036bd2be257ff934284a7f38dc46602455095f7679)
(pk 8 25 0x5b4d4ba88dabe86812bf96e313e9a148a0d75c91af085f1a95bb15fb44340f1869a73b751cfe60d931b78d7e4df0a44af93c655297d1aca9344aeb4ec7e5f0d32a0f0c808e765770e06a17d3f27fe06ca92722b8d029eb9689751f17ca25f9a0706afc02e580e3e6527b24b5679e6119e6a84026d253328ff80e9f33d3dd4ca455d96976718c74d89da7986a4c8a0a1f5db30198e664712a5dd633e305d945abd38c6ba88c1ad5eb72e25760ab2dabade953cc8e6575af36abf64f9750180db36a786512af71d659ce5f3cc969ae593c3e3faef08be7196ae80bcd439978c65b6af332e93f3c730df1f89c689d717da6af78a8b967987c4f8dff7b)))))
(br 154
(br 135
(pk 8 31 0x1eac66c374e29cdcb81d0255ccc58ecbda757b5dc4994734f6cfb897f7b632eb3cca42e2110272c92c9a54e32f3948dd12ea684e9abf442bbdd205ac1ff7404da47194d8847c3fbf535e705d9b3c3ebb4b43843a6adbac86bcfc0b82adabd02970fad54f3439a7a265558fb9a49d1265f3a1e017c8abf3b6914df9cd6fa955e69fd14e1119eda2ba0082bf7a8b7c271733639354e3f5fa8c8eb53984dd643cf14f7c173f98e6723974f9a27b84ec703fe87fe722ba9950f57829b10dd61b10b9c150f0fce72629f71ceebfd31ca404f6751787e3)
(br 120
(pk 9 31 0x71db2bc2a959ed6815c90584b60e41a594895f719eadccaf48a95aad33dda4cc154b49b8b4e34a4d1db220c55ee3e2bfdeea612c54cf96c2bfcb6f6c335770feca28bdf8e1c6934c95257ec55c5498283b416d9619abbb574edf2832504aa4968377ce5a601439fa2419daa70cb6f18cc74bbe4ab98d9ee66a433a36f238effb9a7b51a83b082671bbe01a719644964959a3e6135b46ee2547c95f744b28cfb277ce3893f2560c453fbfcc21494c7e39f72086d9cab887f7520a2966227df647cf18b8e4522e864a0b8e54fc6f71b7f8663f6d0aa53e34196e973385c9415df1fdce617bfd3e4cc43eb569b6d43344f71723946ee5928a9fd22405b223bcc1f83277fee2ade48af3cc55b2ff6499f880a667b118ba2cd20ec86096d65c674e51138873d3de54f37c84a770986f647f356e4846e77146467e253a68f84ab2b625547eee7c864adbafdd)
(br 164
(pk 3 4 0x7ba9dc551dbaf)
(br 195
(pk 7 31 0x1ca9609ec46db3465f2d300badd5468b639ce36b79028ebbb661d4e4d4487aeb639ce674f5f2a71722995e2bb418e2b0a25d6a23faed34821a81c45b2c8e520def2995e2f94ba8db28b3cd4f5e15)
(pk 9 33 0x834a8d9c6392ae9c7bd933108e7f4a4f71f4b9af69e627b6a7a670fb64f323a2c46a73580d44fc871fc1896d9b7c4b46ad923b4cd80dfbcac380b92c382aded5d564b4a6434b87f8cd612c499c2aa70777c1f43accd2db7ea529d2fd425a955a5c3e7b7eb577b96e6777d4a1535ff8959a4734bbe014d4ce971b7fb8d4a64ca4536b65d6e28c936ac255df69d15bee2b255665b6013991c6e35258739b64027394fe2a533329ad924388bac15d5c9041532a28982aa20639e2c1bf71900915b3fa02a28b7a2f12c8cb6516fd6b48236017b1b68909f643195123a9094cc6ac380ed89b0e426b20b5778ff86afd9b2c8c805d512b2c06b655d0f58c42b79446f696e15255d6e3a74183897a70cf15e63f4fd136c99804430e23cba2ca7e44d728b7147f23aec8aa71d6e68c826607295bde25bb69fd784d3f32955dc2615757582e3e79913020fd58b6f7ef9e1c6a45e769ed4414a3162f3343db690a8a69492974023245d966d4b2cf8bc38a40c87294f36949960c14fdc3b57639ce6501bac081bdb0e7b51195d81cca97086699c7e812585c3f1241f889eaf7bd38af21450ae1)))))
(br 166
(br 114
(br 136
(pk 8 26 0x349f60a5a07ee53d56ab1fa053c4b1facf92fda0dfed7238dcd5dc171a7dfcdcfa24068ba7db1c5ac5fae9359914ab1fb5c370902f7af069174b437dcd60a12da57c0a0e4bd25d75402e169652050c1a9aaf3604369d5af4510cd29be8b710dc98d27ba282988a10f0b29489d469362a61e8948ed2e815185c2794c5a046d05acb5187e4a518bbfe689e2753135185cb497a49fe145be655eab0d2042fb9e37f5826fb16a74a4c96452fad8c9dab9267e4f0bbfdd676e5cc9a17f6fa49192febe196e7d44aba52cfc09ee4af9cd726fababa9b79357bf1753cafdca9d82fab99452cdaf2a614aed)
(br 185
(pk 8 30 0x32af9ac9e2d758655faa6dabbfe1714c7b3ed9391c356b2acfafa88b5b27239e5b94c7f9b9f12e6984046daeb7b252a4a8293c1e7e6bb937a7adf3dc2949016ad2bf9fd52542d3cdbc328066ffe83a85160689b554a9be79eadd414a333e2a66afcdcfb08fb9330fba2c3cad77d2d2267df30ef46e64a9570a7b46516b59fa1aeaa34abe6f957a0882853a249b8aa5010e6e7e6865b57510d64b682845ad1f904e25bf84d62dc70be954e96b5f32de4b34cadca16b6bac9f6e5b3eea013590a6e2c29e6fac22d87b9004ca1775f695175a54022d7cc0e4fa7b273c08e092ae493013e69587bf4db84be4ab584abb8be8025a716509689842b3)
(pk 9 39 0xe2c22d1b63b4b80412af97f6924e1a32c1229a9aee110e9508b5c5ad00865aea6cf0e75f0ccde0cb115dc8ad700a8e110471254f358512571b66ac6a266112a7cc24f6b4224100b9f24e718a667fcc7395f1ab09ca884724c20e0abc2731945a2ba353293cd6e40e26b763095848672cc07de44f9bf089af845acf03997729461cc6c9bf092b2493b5a64c6a6b1330b5304fe6bb99cd35534ca2527d634ba05eeeaa10a3553e723924ef9a0514ce7d99570893f5e33ba9817790dee5349aa4a3db2bab3d639518ed68e7d5c28790df320f16b7d355ad770b4b1b3c5a34bad77bb28e57e49c4757d130a7946d741228d211c648a657ccbf367fd787f46b7d821bf730a2dfed721975049e7b96898bf4217482c11689b1d8eff75317629b8b79357729b46920a8dee6e55f8cbaad713276a30bb6809afce23530b98268ba31246561411a7cebef9805ec14880b306d0215acf6bb7963899049edcab1b697654f9bddb58413196172792ae41c6945379dab8fcd649c9e141289807d05553513535dc9e5d678baf627e13350cdfd)))
(br 102
(br 186
(pk 8 27 0xe6b1bfde52bc8220b0eb86d16893db592dfe1bab35dcdc4dd609f8367f2d3bf7a6e8b8bd6b3299ad8442a67758d1825a7da3b55892c935ad5163e6e9ec96175ebc5ae9e638e2baa77142ddd3257ca889364ad5ed2deefa915e82527bbc56dccce251eee2731f85449164b39ac73b3c6d473ab30a7bca171748234b575948f8a55f2a38be3794ed07c14b5c8afd55ba13d93d16327dd63a8c82d7ec2d5c0ae52715a9046ce6af33cbf45a8c8ec6d5e532a2ffe5352d87c77ab04a41abda29eb3043e346a9b5bdd615610d5a904e6716d5d3bfe29f)
(br 98
(pk 8 21 0x2704e6d8e27dcc249cada5be36640966abc8e1119b18fe66a5d626b984fff136c7dfc70ce4ea9ade0f5bb3b169df4ef5ceb6e8dbcb6a39a117e327e6ead8fe138f8e6b1eda7096da9f753b21957596456496d9ad464f2a9f8a4da17bb687c7f17284ab84336881bef9ce6f8a53d6f06f58d3b7db742e2d95c6a96f04eb59dee9cc94ca455dc2a1b3f8868230776889f12577394a393e7)
(br 82
(pk 8 20 0x52a542484cab1cfee65957df27814c05b5c8ec55909054ab78cb8a520d06c7d9d393f6eb35c726a69fba04e4dbaaf55b6ff8b74e3e89655299d35d6f16488ed6fee98e825be728cea512661b3c9f63c975cbf47f6b1f6254aeeb5c6c7284bfa176d51f386b39731225f8cd493d2a1b0ec0d3653b4db4a0b434dfe86a634423e4d2f7f45cef83f9e637a6f0b97f3f5079a7ce226df75bd9e2957ceecae0d1b1e44af2855e72087cc7097743ef3fdbfc229d8d7129f)
(pk 9 32 0xb50e74ab99d2321289a6f2d757255949bdf029a5329f74953f82e521357bfdb534e6d61ca9dab35b47f4f02f35b4d4d0f59f1977c489ced32dfa36af5ddae6b1fcca95a10d5d4e2e33f35df61579773c3fe4999f2fff129d6ada8257b3c64b3fba9abbee2b6904fc411c5566a64a94d92f1578fccc6aeccba71fcdc11ab89867f3ba9f069c49f292fe3cad58542148fddf41b1c26ab44bdd4ecf9e0df112d94c713ea109cd732289f667cadeb9e26c3f3f974b525458cbca7b06a5bbace65ab884a9f4f6aa55120fd9f3d848a0fccad7c473d70ab8916b8ee135ddcfa1e8939ccaeba727ce3426a82e791b19f399ba9a8db5c8d5c957389cc94c7f11353e9c33ee29bbbafe4dd3f82267f8b1dac6b4aae9e2ce94733da9d6a2446496f9292d7fd2aeb6b98fee8220f9c5b6920934892d388355ad293ed73046bce2b2663869056a0ec42cf1f))))
(pk 9 31 0xb601c9f770fb69b4e4139287dbaf1278858eb72e9525ef42d047ce95558f249d6c2aaf6b3c49e21e17ba84e46cd22a1e0255fcb79ac2cf431f9a405aee4f639948a6bfd524c167bbf6110c948a65509c8043689e704f9f921faddf39293cdf995427bbfc2e7f96b5ce6da4f8cb8e27ded770fc8b5e21b602beedcb6c424f9371d54fc45bff097cf7a0267b6dc7b7ab9bb9278a89949a5a4f0ab1c8b8428dba76b0a288bfcf789e294deee6da959aa480542878ce7f7e90cca45648d555a842a0a439ad74a60849c7cda8435e24f854e6af5100b68865a04f2ee410d9d46af4ae3f5b78cd39f3a1e6505c9f38badb421cd734ae4a453f72527123dc013fabed8b7ec02c76a23236113978ac6af3f0953e95638843eda0510b994b2556897eb086b3fa992825b0b4df9943689fb9eba10fce1f20a554a652287f6dd4d60a8b404b64253e7b1c4f8d524978926feb3)))
(br 87
(pk 8 27 0x41afe2dee58d1e1cce410fa4ca44735fddc46b2fd381f9a066ba792fba33a1c8e7157a8d2917e22be68c9c9afe2dd3c7bebd6d16844b70a3c6bc064f6bff9065dc393c3edd20c08e60df151b74ca670f93cbfcf067fcc345ae0defb2bc693c0452295f14c0b74826645169ce6500a7c26fe4d68f5117ee2d3590402d72c8738b1a7eb8b68423e937540bae24fc8695)
(br 199
(pk 6 25 0xd85cd2bd1dd6afb558c91de2973880d12da579cc2edad744bf4f137eef39d6550e61527f37668693eff)
(br 161
(pk 4 8 0x5f79c8ebd4d1093e1aaf)
(br 80
(pk 5 14 0x3ded92c02117893c2e457ea7a9a2d07ca214a4e2af4baed3775e7)
(br 174
(br 118
(pk 6 24 0x78abfcef29043e5d5db0af4271695ed628f8af8f3d15e45e577ea3cfe34bbadafb01867dd57a90bee2f3914caff27b755ffa16a8c080f122987)
(pk 9 38 0xb716bb25bf445808062d76f75bc0e176c947848b3657cd2120b5cf771278e3126c85c6c72e2bf086050f714714b872dcfd2ec969c2567b38262126bdc9473a75b448b23e413ddc425671c53e5c12818762690a264c2d4d0b8d94536bcc3cf945c4b73383b49b8af106a58434e1f5f0d9259af11090f5ee293605d63c7ce2616b6c4843274a3ddcc9ae21703b3c9693521b00ff81ccd4b335d92ece81329050f254f9260954b6bddae34c4804426ac1c380cce0966b5d139e53f89449abf6c6667bdbb8bb2ec95775f0ce425a1b130fa5c9310c53094e513e044fb6f3a8ee85193d7dae397756d9e67c09ba268779db4671a47008dbfdd675a6adb6d796dc50f26fe9ce33818a5dd57a5df3019940e29cf7fad934b5e76d2080494876d39dae071b669087d0f8927fec6aa7dee692c8d80d6f32b5ce45f79cb73381d8441b893e4a38eb9ba64d733fbb6879097754abc4fa39e2cc5a810bf3cabe1e68ffd539524d64532844ce13b77f40214579c42745dfa24a5f64ff5))
(pk 6 23 0xf7d71699c02374b41ce6fb6d3f592dd6d03fb9e30a6ab376f4dd16ae801336c3fd4d783376042d87374bda271006bde720a93f8693e21)))))))))
(br 112
(br 154
(br 110
(br 164
(pk 6 19 0x3088df6d782f3d7a1390ae139da7ac1330be78ab911aa9b042eaf30a94d9858ac74ec57fa4c5e1f698940ef7)
(pk 9 27 0x3f295bcb2236c9ed4633ebe8cc949acc5b2453f058b370cafc372a28ed464a47c731fed0cca47d2b9c8fccf841e37122501682d9e3f4ea1f48e457b39b5c77238da6f57bc48a197df98a7603c25399ecc4bf23bc5ae236c917efdcf71b9333c7ef74983aac678bcc40e7e1f9b55ad5b52b5ef0219e64a4bf7d88c6db5ee2519908a4fd4681896ca4c5c4f13f3d5e1b997781db60c224afa9ed31383cc081abcf99df89c843cce97e80b13dace89e89aa6196594de1d0eabdef127b4de02cd61d3f41f88591380b5530cb4deef6135b32258875125790964c58432d3783d387461af44a7a5f8a68cfc1d8f810ff4cc7252bc6fbc4653d584a2e28c2ad68915796a2e9bcdc0a9b99660a8cfb1c3f49e1cf0dc7eab5a85f6494c53163f2fdde151ba3d5f062cbd83b4e8f558426cd4f68972b1ce7ca604dc8f579084bd229d2736d29e24322e57bd8cfb108e63b11099c09a9b3d6329c5c23daaf31c43561e98ef69d32ac5204139751e72b5789274e6e950f81ca703db2de4a5b5de454b067c8a779d2ebf4c59e075780d4fee9d2399098a23ec6cf321097912d6d70ba4c965a1bff))
(pk 9 33 0x89d377e8ca00f1919c85c53a45928659b86ee413f799f0233ae95e21070de6f361ba392de2019782807abed86f773f0dca89d92ac5ab99405a6f11a0b6c97a7e1dcf72763b0a92cf6fb019cbacd8cf3f0abad7ab3e6b393687f853788c795e80c8ad939af06d5e7e1f89b697e955a81af59ed88c67618deabcf68e35f798598276d9c36eb5b334de4af3ef91f8bb1431ceb65b5c9d8ec65f66d3793d62c21b9f8ef36415b393394c2eeb0501c383f625203db5de412e81ccdd61f7b86f0ffe204bdef8770a04dd8252250169bd8e33e1965361b1725badb21dd7390df786ffc46f1336280f21ad81f74d919e9d6d461f73e722f294398b065b19e6e0db169cc20afb7cca5b23b86eafa74cebc36e41386f2064ccf57c58c44b37171ec973b02265d76c2936e4e9db642a6a6b2c8a8f5b259f87c29313bee1f8c6bdee5d118280b219c818c45e0aaf0718a8ece878904743f7258856c2e21b3d5fba2f43bac133f2d))
(br 134
(br 174
(pk 7 25 0xfb3a671cb4a836b804a332da2d4ae93068f9c4299331cbc6d3e20c5a5eafef2686a4c2f4f9c55e1ba4cc54d47d4aeb2c46a325af49f38c58b4d613aa81316cd0a1c4aa34b75e5f98a011e5b22d2938b5c7751c5b4ccab2cea0c9f3377c383626212943999e35ffe578e53598a95c353d02b886e769cc71d17)
(pk 9 29 0x192957874bd0ec53bdac55bd6c92db56c95177f81d4229cebfcba0761363aaa93076be1c5fc33bf698574467ce090e439d170d8efd92bd38f12188daf26fb6b21da4870710e649d8b78a9d4a64cc2f7d8a88757adbbe75422fb5cbc96a721ca89387336b92cf6da230166950becce431390224d7d54642e52d78be695ffe1d1542e52ef3d9140ec77fadc9de8d0696847af5b710d837ecb78940281173686cae02e35ff2607523940d7b2f2d8ec388657a04a5e23a67bd3e26b160c4169a418d34a18bc788d4f88693727f9408c5a48258d1ba8c72acb5240e6706016ba046c8b84953145cb61b8d6e561bc5540d4aa0b596a323d47f269cd2f1cafb3a20e69267556c2fb9e834b785b4a4439a10ae85475ac479b2ab5ca53d23a6968345fd569c4317bbf1257a394a4bfa9c6ffe7d926956b4e40eff0d6d9a5534ad9de5a151d5389c7c0b8f85))
(br 124
(pk 0 0 0x0)
(br 174
(br 110
(br 106
(pk 7 25 0xd3678b2df66edd22e0d5e74524f8b95e424b3bf454f6c87c2e8ae9bd67cbf843df6b40eda230dcd8768c4533fcc8f721df113fbd86624b13902717e92d26de4a5125a61ff0eabd0617519492db43e676cbbe292d03)
(br 156
(pk 6 24 0x141f0d0de57039c446f520a133498fb86564460ecfd05258ee9e98a9f04316aa16cec03174d45f36cf0558275777e84e450fa6f7891ab13484fddde6b6798a0aa33e59a049623fb)
(br 98
(pk 4 10 0x33256127f88b4657c2e6219681)
(br 90
(pk 9 32 0x616fb4a8aeb7c3e1a0d5e56d1dc348b1cd7b2c3944225373a1bcde6fa1d38b92a93ef9a79df6711e614786590b4c9ed93a61c14ad0dcbea5303c0e5114a68f129b93f3c0a93e2529cf4b007e3a39ba155d19d9ffa1dc304f210aa3cea284f92a6f2387c965d184973c1cf11542a4237f3c5895e9bd86472295496cf2e9686ed93bfe22d6388c2e2504e2d4f7e83655529092d3793cbf8942e45c21d5d0941c45622ea7e25d4a6676393dfa07cf81084bf89502fd22a7a1385c0e6267ff06d8b5cbedad9168a4836399cddae1cbba3bfefa4c84372527ad7113aff2df861babc9f5dd6f6c8b5f361b7287caad72fcde67a78aa9667a383bb0b655f62d8e554993e616294c9e6ad470dff87fc58a15f1e934aea52129389544a1727975ba1d593bece30b3917f425074de7f)
(pk 8 21 0xd2af0991deeff3bf9ab570bed26c32dd2120b172c6d64f3ddcd026e99f3752c711a45c185f17678ea92ea7c27d7d03ba39c192c079489bfe9c40eeeb94fee25aa86b62b118a28c52a9b85f4f80f610546f7827ddd7da6624567ca677b3c1cdd408e2aa5a6781a9ba2b86584e72c3312e81d9c9ea0cdda52131c3a29cf5f6994e9e77b3cb461d2999cbbd4e9603e118f7767b146a6f73704f3d77e55312593)))))
(br 98
(pk 4 11 0x53db20bcaf716a2c832f0ba250e439b)
(br 172
(pk 6 19 0x1765736ef33208b56c8ebb95e1b8de2c8e451daf1a6527bbd128335ca465c4ef1b73ed31bb0c5a3af901ed741c78beb8aeb8719816f1)
(br 89
(pk 8 33 0x1f6bd094af31036b884bada728ae6c2726b8e456ca7677e621fd1e2ae0abcc6f361bda6e93f8e4f3a0e9bc305d9852a7d5ec51bff00d26728420eef13f6cff149fd063e1498b4db2c322bbccd5e5fd8a8e1a0a9c5abb72a05f2652fe9ea248a52931c4afc2836b8d528d9bcc5d7bbd6f408dc72bedb24f6b94a3d1295db4c11f27bba1b6ed2935e28364cdd712be0ce8e28e09d6c1c3a2e23a7dfe0be6f5d068b0bb7927c9e8aeba09c9f2db14e2c45d032f)
(pk 9 34 0x3086cb58eaa6629e9c46b3c0ef7927caf394d2d71dec76101e4132adacb5bebd0295c96d727998e5449c4b64f4fc39161b597ff265786d1e4161955270e17e7b5c0798ada66b2cdc37e298fbaa30113158885de4f552947836bcc552b0cd83db657cd447c59b86d1acae25af9993edfc657a0ece28327dba152bc2a0a88baf438d4087a37216bb8add06c993ea341978419bb5c1a422a96842c48e52dd2f0dfdbeaf4079ac7c31af0fff86242cf6cb0dae2bd8485ae5f71464d92d7a4f90ffe0ec2a836e87e3e852b142736fd0c536be4a27c6e1d528cbbf01e95ce2d71dc8f1e2fabd71546256ea0ce5e7cff0dd164f44c3994be2fa1508edb5c3ee2a4d65b3c369f0dbc58a66dd51897ec0e91de17ea1e4524fbcc1f15ebecd9fc5227ca5498846d3518f3ec51fffc62aa8775a2d122e21c685c62f893c7f16836db3c8ea30f819e2068866f7952bb3dc50f955ba3a0d0dd7f3e1bc193e5e73e2e033ecfea302c17165541d94abd2b87c0362b69fee2830da7)))))
(br 180
(pk 0 0 0x0)
(br 173
(pk 6 23 0x1e23e66a553b15baf123adaad0e66c5fb10ade4b6b9f61f81033e0c1642ba56ade4b40b753b4fc99e2a79eb5713ee206726d5d3ec513ff6710397442a717128ddaf372a85a5e0af7)
(pk 9 39 0xb58474897d9b2040b68f5c4a23617c988dc7774fbaf008fbdda50b6eeda55369785ccf2f9acf6a573e02d37bc42e2973dcfaeed90b84c4a23dd2f50c435510cb5f6af362d48f3d71556816cb577da763b8054e9bd845b26219bace934785db5c4a7830931b373480d1ece2d3891c43af0c9ca23cae5589628fba52183e7dabe24d9022ed5c728873b2afe5e52bce2f9311699a3a9d77eb08ea43726556aeb1a3e9cdf66eec9b31e9e8abf27b6d41abcab478b81db75b2fb3b8bc72a7c435b1d4d5ba95dcffb9b429851201fdd17c5a6a13394e6d9608542e3740c3ab3ba72c331156b662c26666b94d2866258223399822e1ba2fe45ff60ce831f28d4a6a6ec139a351187633b32c3d6088cafa072b89461a24c496b5373b8abadfc4960a6a1729c2e663c0ec188c96c331608fed28d3547c99773bccd0dab887126217ed5393d0dfca5b5120639a5953edc4936d553eda695c4a8f2d64d4e17360fa9582d5c267cb053d95c728ee47778bcaadadd4f9f75e2546c7c8efb539555f564990ddf90ae49eae4544aee05300c1366f130d15ded602c55a52e080597c0b143bee0b341b4387)))))))
(br 172
(br 102
(br 166
(br 114
(br 206
(pk 8 25 0x3708ee6e3c8b4715fa8d2a0d448ff68fe2456f0ddb7ac89bb88edd6422af5d1bc8bfd30c67bceb833d89a34e47f6a45a6c366fe82d46fb4edf2931bdbeff60956fb2390ae7b4988f3488ce89b60b31cfcf39684a1d8758634c76127ead26bef8aeb11e543a613f7d86c59a6d5cf524e90d01e3575a85caa203f9cc77b07494658d4345aa384d93b09f986ab6d2fe247b8b06ebae705679b)
(pk 9 29 0x295574a4f1fdaed375513702d8a63f752ad5b210b4be86855a156b4907b9c2155b3d4baa0ed29a6432e50db0ec61d129161ac3b7343cb35aa432a13495df907e47e2fa73a0b7dba86a6f8fe6acaf79d655869ed1282c1da0f215ceb3271bc4489224da77aad06e6fdb522951fd3a45a2508793bbc55aeb4ed13561138de42bba8c82b95e02c289b567588f9cab29474251121396182a6b8935e7ff19e7bfbbccdfe4108a547f75d592a349a5a322ad1dc1da0b1fba9d42a913d861d24e6a6a8b1ca0ed3b7ca74ba8ab5ae4a794cbbf26f4d0a109dc2505b605ef0d2a688654bfe15e32d29729990d262d75f969a6fa767158c425785291ff5853b60b05bb4e2a520b9c10bececaf14c239c848b4f22495fe957d8735eef1d0a0d710ee19f65a45bbf3db3c223763bbdfec33ec952ae7d92a29aaad12458d9a4ab0ca2e5985bae391966fe0ae28e7ecd834f653a6039a47243d63f8f41593b4a24343dfd))
(br 186
(pk 8 24 0x8ec3e3d8bbb4a5fe1d1f2bdb4bba69338c536ab4ef05712471fd0fd8274e2412138de57a0fa510599756fac52d3ed1c6f057253d35dc2224fac86d52aeaf1247f0a1d1f1502ac1eb678fe252d07c154a3ffb07f1f26a83c2fd26e529a2d8573d8ab582b187dfbd77a29157c1648ab5e2459fe1986526464854a8dcf66cda55c68a48b5793d6c5a4161aae458d67dfc41f96d12a357e29619569166e1b7b053f44252d4882990c9f87717e7e556b93fdcae758ee7d968fe5d11dc5b559e2ae2aff6f11220d4e42e377c9ece916642e96f9478afd16d536168bf36524a291f34e54722912fd63698e555a93615ca5a7bddd)
(br 98
(pk 8 21 0x3cea54a731bb5c2ec34594b1326361f24cc9ba05abdb4ca0c2e736d291b20823e71074dd6af1a6a5bbc9daa1b3f865992b86ccf89f84d528b93224dda76bb89a66e171b57b6dbf8d3c152bade718ee279c3a7952eb3c4c94acaef43cfcdaf3ddc9a421f1043d55c379d9ca082a7742edad71b0166ed29260ae3fa577150f124b62d9def8354ed8e29ef0b986f3adbc41bdccfcf11ffb07930ae07239b85fcee287aeb6e8853b5bc9)
(pk 9 28 0x18e2af1ce22134e4bf505a24da1b452abd3be51c9f39e752208f9fabd4d5fcef9484a6f3cc90bb3d346eef10bf7f525c9de74160fb3ff4bf924098d91da5ca6fb49ccb34b0c2a06904857c232f9f258571c8d895ec6d55ea6a4a6b899fa37ef9169e128df0cab1521e1aa41721a51847fe2c90bb3d6c9e52ef12bcf34320d132939bbf0aa2c7c3f999069439d48d5a1e8a61fd3ca5bbe65b37f4a6b7f4591da6b3c0a602c02c3b61d387e1befb5c742e55c8ec2a0edc9c427b4ed9eef55b243fc5fb06c1bb4d110aac857393f9fe59e52bdeb0f47fb5de71d2929d043ebb8ffec6f741a731635d77d7a4f45a6814cabf120d38351fe0b4c6e894494ae11448b8fddf7c87d0653ca84c7751bace28b61986ddd7294dc104dd6d82710f8d7f9cc5ae4ff1ecdce69db3c2e1f0f4c87e1d253dbbe82da630c96243e1a218e4ebbdbacdfda6cf5ea09633fa9104a59ef11d0b9cd860531f893e793))))
(br 173
(pk 6 27 0x1bf5ffa9a3c2d363ed7e419bc321d9f35f87fa80d6f46a8f0773b10435104942e1b2fd6f3a84d44c85c4a0d48ec913bf6586e1d35399ed5677d1c711bd75be20aa842dd199334bce7f)
(br 82
(pk 6 30 0x5b8ec078e26ce6fb1c5451d9dffa1f00fc92924a23b95296dea55c49f2d201e2d32294ac388edba8943b6cd47193376df3f913e76799af4e5a6c30d4d)
(br 174
(pk 9 34 0x8c131d23a8d9eb79cc778b193a76c12fc420d224eb6bf6573cff27ccc8b4da45b4cdebc5bebca40f22537eb826afe284f03de7eb0e94a3e4cf384c360cb7f6510d18e03e2d26362651f97dbadc4192110fdb4d7a7139815fc505a9c01ff60899dd3752637d70e5a6bd8b22c43e2323888917ae72b8a78d11b73e735bea31e58e43ea9e2c1471a21771437bd95c0a0e0d2a8f95ea221ef6d1a747ce3c5c464431e1973e716d0aa94d2f3c482a8190a24b41bf8e19b5994855bb807e39e0f80f5b6d01bc545746d891941abce66cdbc8e2d03b3d866613ce65f81e259eb7a919eb912b6e233279cb0caa37ef879a1c8a4b6e334430e412dcce391b0a38e1874558ecd527a1e374e9525fbf64dbbaf5e20325076459dfb54e3448edfad34d5f6e4fd4ef8efc2f16c9ce0739b68b4ba78b8a24d8ab46712853a9d4771dfc3d3234f9cf30986f691c1b0ae241ef95bfaeebda202d120e3e1c1bcaea74ed0ef9715de15a13551126caa3e0fbee6a77cab267f)
(pk 7 23 0x2249bc299c3e9abed7a63b5e4079c70452241efd3be064d4821f5502a8bcc66db4a2fbf8bc95f779729d63b1dfd29876951200faf5504c07b29cdb455c26bd1f16e7101eef39db43e070a953601e41eac3f51543f2633dbe7f)))))
(br 97
(br 154
(br 135
(pk 7 23 0x4481ff5b26a6d30c68f5019149729a574e39d2209d38dd6d8d9a2ef65498fd71c4c3c1bdd2963a3533a3d0c9e16c074e3677fdea2fd638e9a9b66249e8b296ea4e68a2dd9aea9aaadf693639960462e34d27994865dbd0da8bae49b2731b3177e174f4fd138d4d0c62069353963b65229ddf39df9a47ea28a69a930bba94a05168f87)
(br 120
(pk 8 22 0x5962bc61701a3db2458d91b32fdd593d1f3706ebf743a66c94de41055253adb9be437621cd94ba621384b630de89a980ff45589a0b4f5b2033138e6ad97e2347bfce2fcc39c6719cdb3573b167f680c4ada7b6538b93b79a2cda825b73368e9b951b9a8b0dec85d2b48b3f2fc46731354f149b2bb0436fd399571f26ab1fc9fac5267e85148d83a6f560a60d7ad85df3c67cb66761b3f54cb86e29970389)
(pk 9 27 0xa71f89b643ec16a97ee33cc2e0338e9ca35e4085d1e1f3cdd72a08e567bb52edd0072a0782fc468b6502a36ea6f2dd4e970f82806866571a2527d4136cb69b8dda29a80f09dc7f21b66c480f525c6ea87af47ff624e29f69cdb2f90fb4c9a224ed891f2f12a480f5ea1f561dfaf5fb6ff8e6524d29d947984d86e1b9ce6b65cf92a6c9753b4b653cd03c033c867c4a279fa4ccae31cfc41103c1101937c42be403ea01deb271ca2cc12818110aadeda2f17d80f04eb762538b62344d95bbec07d242069ca4c40d7ac900bf1ab38d2e8b22c0f05525f6a74ed5682741139aac09dd6880f55a080d37f4134abbd82a4c10993f697565b0d6e6bf4139d912e68b94fd6cf2700fe4952903c3f09acf9156e4c5103fa92bd6365480f812690f951babd3b1940f55c51b6585b4bab735d4c7ec4d32702313afd96095704e04c5630db9a3cafa1d36654de116c90cc4826fd49340f75be6ac8b156747720a92282a4d058a4fcbf6a9ce295597ec463a9952cf8ba8a76b67336c08260ecabef2951eb15777fd78c7157eab09a051e93ff87)))
(br 166
(br 79
(pk 6 21 0xdf4f3db293390dfeb1b1ed97f4532da18ecd52867ef4654110fe4f110f50efea1e79f24f383bbc34da5a5d51)
(br 114
(pk 9 25 0x42ff0ba05b4daa4267c9b9e71a364a92a6d884ae2331cd8904ca4501614711ce2c0e79d0584cd6f1b3549a5f574da8b6233952dcbed89219c5ce39d3d8639fce02c632a82c1a89016ef41e1fcd0585325cd522668bf36156f7fa0405891318b88e7b52a9aaac1ddf7f3ce149fc4b8a8149a56917c9ce2ab0764baad518efc222cca8a24951a6ad52f7e4df55c33565bd32578ac4fb5257b6928642c3c0d95057cc31361a6532410d9b99b0c33e7278660c3683717f85c9561a98d4970d9dc26f1bd4671292d163f91f349879cd47ac46a429a2d6fe2975aad45ca6ab6dffc6f355a6464e2d67dfdd6a2e4e1bd4d53aca336c473189bc21bb79d65a618996fc19c4ffea379d825735dfdfbf8059a53b39ba8fc19583ea2b9636539c6a1b97ffd0db1127451484e579f12ae297f32a25abcf8948489b788d79f3985c42e2badb14bc9ca4266af9fac2afd5f6148b388d85ca4bf2dca96c94c7da3883b5a0991a85ed86e4a73596a5c2190bdbc3baff34716d224953c52eb2d2d9171a89d9be152bf58e1a950452a7346ac94ecbf7ea0b68eb3f5b63b25942161255979f1566e4a5f7fea09d92da95197f7ec374f0431a8a4de27569d)
(pk 8 22 0x61f38b7e26d9138e1086b2e37528f3adaf2c95e96fcfe3793dde5d3352b24b72fe86212dc9fda571cc31c932dd27619730b8dcfc13e39163a57cbc491245db710dcfc1f5cf688b377fa55021f39c98b70e9b9e7b7a549ea4795aa52f1bd4e7e38abe76da2164f5368dfbc280986f16730b6c0a3a221f98f50e9b64a299754a8a27ad8ee0d514c42bbfbe48a8b6399e894ab6c77ca29bbc9e79d0cb4138d0f3b992718b9c4a9a158ef9332e9350dd53a5490d5116bbff413887e712b1d44253aa507)))
(pk 9 36 0x4b874e6556d11b646ca468dc139e9c9e4c526413fb8922ebc5b51c48cb645a03d5e1481e26fb069b909de732bcdcee2dfe25449489b2ca21ba76ef1b6d4f446c35b398d12b8a977cabe6a1ba1fd622cde0c1b0ef3adea37c85c46fb1b398cbc40712525d1e4c4aaa741abdba9310f6fe7d9b00f643b1e5262c33716c696ed51dddf78948cabd87bcc211a5e1d99825b57bee1c943bff14df3a618903894d2f9914f1a2731e43766dd4defd3161976943738ad90f1e11d963b9cd4e834bed04cb4b781b6c839705319017b67624b69e5b936c86c0333ba78a3e2981533818394bf445db0a99c6d14cbafd27a4ca51e5a133480d894bc786ebcaf3b89462a489d900f2d17eaa448bc387c86680792e8ba2eb3acc9da642ba6afbea1c46506afc77ea92156ea9ce63b99c066c916643eeb4794895fa93333704d97076932a87cb709db6d29891b895491b79c758904e73c46ea75e827676199a9241294f32819b6c3339a19632739ddf20a92652fef1ef08ba853f)))
(br 120
(pk 0 0 0x0)
(br 87
(br 154
(br 114
(pk 8 31 0x9a9eb9384f691c713a6a42af4db22389134e93ef0c52069d9873507eb1a8ce6f9753d995de75f6d93dfc8a09e1679b238e4fc6299a71b9df6c4fb5b0458b66923134d12fd75459d3301957aafb2aeef61f9414e98753e6bf48e55d86c26305826228d4d8cd43d3b759b3f2ea4d03a231ff34d0d9b550f4a6719282a6f617590c8a73845fea2449ced9c61d956821bfb7d29894bc9ce9bc86eb7fb554414cff5d437f675472ae2de981837d5a0e33cf2feef115ab40a2275db33752df14ebfec6bc77d1619988ed9219b7d9f734375eff03ce355a0505a8cf69e8fca535168f38cbea352d)
(pk 9 33 0xfd5e7784c3f288fe6d389267b6089df2fea577cd4f0da7e4f01f348a9343f4c3f6da4853e9a4cfd353a0fc33f5f35fe672192a142255e7a5e9b0dc945b0328f8fc84aa20ec934cc1f1328e80551d3b77a01c981c1fe9928df51340f6625c8f6d4a13a6a672181ccf0cbd0afb622da6927b4cce8a099e5fc2f6888ce93680f029d479f914db0f00fe5a630c076d023ad26d01e0e6d9a4a8d3a2efdb01817aa74d3a4d884a094d81a933c33fe2019291d2e87b8dfe43753322aeef964fd8c4cd021a73ccebd3a5a633ec2077543daa653e495f64f6c84e456d2933d07f471bbebd77a2d1e0364a7a15a231331b19f49f5279bb02fb52474271498a3cfcb495149bd595f437ac687b64e7397fb5a65a6a3bb56b0be6252dc2916c988954ad53a5b4de87b0b246c0cd3e7c8e6a84689564537ec23c80c8eaf64b39b50cca05229bd85566d253299f4b9491cbfa4d923687e9f78a4170cda11412db3136bd2b467d2665cf04a3d19f7d8f25fdf3279056f9958477f402bf534e9dc1c248d3fa49da63333e8781d4ad53540df319e1b5d266561208d3cfef26a79350c74b457cdf189))
(br 166
(br 78
(pk 8 30 0x21c4bde7396e7152887c161664d1177cce4a99c4ac427c3bfc86efba99d1414c305410a986210899ddf2dccc8b92f13558643b139b686605aedd3247c0bd62186fc9aa1d89e2221a250f2609cb8d326ea9ce15196908bc4cd92c3f283537fa89ffe698d2c4cc9ee36c2242bbed9981d4a7fb8d38876ad630f18868db4dfeea43bd30829990ec7f49b12a4bbfd3329274a8cbec7174dde95168cbecca4fd50df8904cd774ed86eac90166ad8798934457a4396d8af4290e1eb1da1ebd4a87d3b77ba8d1346855d79f339125bfe843e85ef9d)
(pk 9 32 0x39d1b6d50a20a6cd399a42ed74d5f626fb132dd35de519712244c736ec9b56d81549e3de7e0ec6985329c5561f0c624e9273e6650765e50f112db39a7de4dd53053cb78644a0cb9341c31898a64498abf3c8966312d227e4d305336eba80b4321e41a53ad2e55c83d1f4e23941d913f6932903be5d486d5a5fc37f4e9678b5561545325292cfc95e99ea2c91280b75208ea93fa1a3f4ea6ada89fa4d3a9e7ee11488fd4fcf43d920736b304a8d5847704825a7e8ddd6da9539c145ae291d45926c61b6866b948d2e65b3e4edbe098d356afcb65f4bf8d28e0d38a784a5a1fed0d2bf20b9c3a14678d6d95292526ac7fd60863512bace26564868be8283b39d440e2d239b3adc5eba6054486814b1b99f92a0bd61e493c6a515275b31bf1bb4dc552ad96f545a49ce87504956ab9d88673422129bf3344b248a9e3a8782f781068b169c48c6ac35ae1885da4552bad2a25328ca0e24ecdfbf8655612ead6b5d60a7439f252a253299846cf93c8629098fcb4d3348eada355590cca2573194cc6925efc387))
(pk 9 38 0x5b04dde4513f3e1c93156b83af576db7787c0783bd333c42d3073bfbe0d65209178603a68880f4a20d12af6ac39a7b48262c30ab32eea3e23387af425336d1b90fa61ce1d8b5c3eefaf482a5fd2d8a73c649e1de0c8ed7a416e935ae07b688f5e4ec4f89711c70c87619c41e5c6aa683b32a9625ae31730f80f33ebdba215ebc4d982512927ac613429892a4abdded78721c94cabd016f13c7be417e8500d2e4f7e977bd33e2544154a455b88962035dd9c01ed70ba3c8b34e6af12913b50f5e9c586412d0280c0788493844277e8dd06d34d5f7d41310e3950f129325094df4c8ec6c875e464a5150544a9381c0302ddf77e09c1b13e234ddcfbc19a22668078c8b5b437f5248ee5cd5af2ee3e01816dd2121d986c450f1bffd7586ba2b90bac6ed5a532c9e4d66a52250e15250cb1b193a92bb9974c6410a1f4f050f08843fb1aaf4371943855fa14338601fd48246ac4ce74fdfe43)))
(br 154
(pk 7 20 0x2055e9775b1db5c07d1f9050c4dcbf3f0f87f38a7e9dbe4ebbde313c3f62a46db7f24d2f8edc9c1171d791e7f368ee18939f5b71af6ac5b91d4ae3fb1df44a71ce3f84f12c96251bb8fda671de87f152d2daf407949122286718e3279d3390c15926620d5bbe652ff123f897f475b129448d5e37dbf4152bbad059b72701e01f4403cfca206431c7f3a70e31ff)
(pk 9 34 0x619d3adb41b6c372ac4fd31c2311b4167b7e83b2ae9de9c3914e882aeb1b9cef2551875dda694cce152d34bbe438b96e3652da1f4a6fd0886aad8894baf12781586826aa88cb4816eec20961f4c8bc908274d34a38a18630e31ab3f8c7becf16c485258bbc772544fa4c537e9f6716560b0c507d12be8d229907f5822d325872064ce2a29a5c42bbaadc6f4ae8977cd3f22de5236070bb6bbeab21876be5d4a9dbf5857acf1686d3f1954062242b938148344cc971a652eb3c061f7cc0793c01f0eaa1521c94b733af48f055774ba6af91ba4d166712994221ad561e32aaf49e033a38d8968e3da411d7cc3e0678dbf0baee24f0ef980f0a01af224b557a4fb65bf12d83ea75ce31939c40790585fa2d788da0d77679569c36424aefb2d8dfd1278f2c244f7914bf9054a7f0e9b2d88aee5d0d67bf5a4018df851087c9e2d01efb49a353287fefb6115e86b0974bf8dbf59e07ef89787d33f))))))
(br 102
(br 177
(br 166
(br 111
(pk 8 24 0x9336f51f83b50a2c72bf0be956c30e244961f13e27d0f560fc589435447f50f506be6df1178e64ea5a0aa9c5a1487e2bd984b716a18872b977514a60e99e2ceb9337c67d7a738541d871e9ae4a28e68526aef42ff3707a1f5e8b4bc4f90591616afd3eb3eff511ffa8dc4fa6f968508b32c3e0fd9f137cb6dfca31d2ff511fcbbfea967cbc4fdea59d41f4f9d2552987d2b8fea22fe7c5f8ee384a751fcf3a82d38969353cd6bee9f61a69d59c917d473c39f6141ad243928aba1d542555ed19aadaa7b6d5e9921)
(br 123
(pk 8 33 0xdd0f5bea3eb54cd2ba85a66b1bcd7e925fa0ed2bacb5aa9bf8db0fa5fb0b5c6edf6958e5ddce89268886b431f357ab2544bace732df2ee5da52969bf544e763bac5866dd1e974a4bc8b7ec38674b39ccdfa2d599ce87179753f2a3327cc561a312cbf1ba4355a78cfb084ffd8a639e3844b50e2f13ea462dea2c13fec874a44d09461e68c53729654955d250bccd0ea3349ba5be719c5fb5a9e6eebacb518dc258b6ad0951784252f4a9d)
(br 109
(pk 8 21 0x1ee6ca82a3eba8352e86efa291beb9dec15454d1482c3ac69f59f26838fe328e6d7ce043f3caade9b6aa575296193c156e02a7ce8a474dc58cc54f9795dd37874bc0aa1f9c39fb9a7e8f47f13e9a2a6f3c396a5be190e17686ad1cefa3725b14b7d69ad655e84544dabab51fde717d1994ced50bf9be4db2751b14daba27c7a3f8e6571caf210c38abf527673850e72a695d0e522278280bd30ce52c52f3ce05a7c330c9e87072d1ce4ab9f4f844dae45229bc726551698a96a73b382b12c3294bc2a6d5b3e5b84fd290d0eea2f2dc7)
(pk 9 29 0xc2424356bbfb089e6ee7ce47f37efd17c3995448b628bcb39f35b85e2a3d9aea7daa3458b5c2a5f31b1fd7a1527c52fcd169ab7054bcdf774946aa9956132b9f877eaf45e95ccea76e87cbd3f854a2df96f5bddc094dca516a34a27c3a4c5f9e45edda119dae399291f6acdd1e9fb42619a875bdad2d21c4a30eb97f9ce9569655a19ce108961e9a47ca19abf6ea4a7b1536bed17a4c7534b4d9c5e3e7e87ffc55396c9c7e693987a934d15351a71a62cd5169cec24531ea6a8dac0e7f64fd5d2a25342235f54583b3f47c1fbb8fc691ea88bc54ea2d538fc4a2f79f746ab3b08bdb273562c2457a4a794cab75bce8227e93474849deeefa1953ee73ec6a5706978abd58721fcf2aba35ce93684a7d33559c3e1df392c7f390fe7384867393c28da4f9c8fdf3d5a02db27292ac36a442f999f5e92853daba9492c590ebc853b2732844f7f45c6a32e117ec3776b45593e27a9250f4bcb5abbd09c5153391214252f3a195868a64a9bc8694ce7051796bfdba1f59fc7))))
(br 134
(pk 8 29 0x1836c683f120a737d8874e4b1b47c15272a231ed2b6a6d5216dcb0e55fa6460ca8dc1688a44237ea05e3555a6fb5aa8ca467ac2f43894559aea6cdac775be464ab42d939c738bca71bdb25494a59e060dad8aa8f193337678d6c9ed34a44a62de9fa07cbc15f652326f8466b54d5abacb6baac65f652253d9f6c55bc420aeaf324c4a5a12d9854061106a449136c69faba2514bcd429a057596d5d6f14becaa734c9356c28b7a975bec9625874f84b369a9f87555b63f19039499b88f62dff)
(pk 8 36 0x7ef549cd5825e577019a5a6ce3fb14e4144fcd0cfd7686f6c0a421b7153a5703974b75128aa8bcf37f83a6297e6d9e4fbad16fbdd43879d12c57eb3ce837ac69bce726e116fdd2d19d2d44ebae69d39144fb90e8b554ba49974842ae7839af863acd5989f2a8bed934ab3b0e80f295b196d7d999fc9b0e19a7ffcfcc70ce6bedd47f10bce649e739e6a2dd6181c895d3adb2dd0f2a0e9fdba3cffa6b1b8fcf31fc79aaa9d82dd6285ee43f908d73a9569a4c9f08872c59acd0383ac5c30b4aba6aac6e4379d6a3295a030893eba4ab75264f8c5538844fbaee9353f056b9353726a0780c659ed8ea932aeab194ad679ad4ef3bec224f90d2b355b87f12ff1f1b22d5b3cd1efb2aaac65b5fa373affa10d)))
(br 182
(br 134
(br 173
(pk 6 22 0xe4e52cd7a3f01acb1edb2035246df32f3978b14c71afd4fb68854e5d16c5fb7a8cd6a5a5fdae37)
(pk 9 35 0x85f29519fabbf2597a6eda5ee383553b3dde2dd3790d4fab6d2a0abf5d32d2abb8bd74d5c961821b65960f5be0d49e6713cdd2acf6cb1c793997e749bd9ef620cbcfc69d4da5ed93dbec7e13b0daec7362d9ec86cf2a8fdfaa71a060dc6b30ccda1363a4e558636d477a3c6d82bd1d01be65472a7c752a964751784179d2e9b9ec46613617a29bf486cfbd0df0c9f20ed41acdae174bc42a775951cb3b04cc81d370846fb4bd6a32030de57558e575892f4747e891b523a99b3caacec53bc74b7cc36c065beaa744964d53f2dc373a1dd93a8ebd87beb7a7527a59d56e546f8828ba27edbed56896b9ed9232b53318a6e8e2da248e9f0d0d9f94ba96872884bab513f3d82329315507e200e0b0ccec9549fd8b5b4efd56555ab3ebe895933673f2ba6ac511ec5e4e5ea0dac0dc6cae21955b2a369c1a29b68ed5317943e9b56a9d8b426f14ae108d4d487d1938caa9d384f3769aaca48e218d33a76476c10a84e3712296d789f8dac55530aa6a36132386835553e092f14fa9c8e292251c6cdc964490a76416798d91e543f934ae53fd96e0c2cd))
(br 126
(br 166
(pk 8 26 0x1250599d8cb252da3753b085a82f131e6984feccb6abce28d05a0da85126a50c28fbe5196bc4cd67c9ffb3bf0527eee5ae0b9fdd0b5f3a18395057f55cecb578ad89f1caab1ea0f19963f8c93ed31ca5543d2647614e6eb0b49f20b7d8573ec11ea254e74518d6b52a6868945a766ef5a9c743d6087649e782a67da7f751f46e731683782c7aeb4ed26da892f05a4f293a6b58d86ab1fdde82ccd8ea71492f69e7a27f4efbacf673418ddfe7fb38ab82ae823aa48bff587d60bb41ddafdd336da87ba3258bd863da0a9d63950cd3f9e36054b4fe157f3951223fa90f76c83166ea5547e26e89119feb8ac35b22c5f5267355ad55769af46c95daf124f5)
(pk 9 31 0xb237665b5513e473749f5f9ec96a70a4bc8e6e6e9fc77fbabc8ab3b14b1de71fd0cc70305157a8078b4be8aba679e559c376395504ef1fd86bf8ced4675b3dad465bb9ef113e2d79cdcebae3f459e6eb0577948c80b78a4c75ddc17d9e7ab27c558f0c8b73cefcab1ceb0c866b363f4bc338c9d364fb0d8e661d46c5f351fd4ed91bb39541dbce86032feb520ed0efd0da61e7a6245b326fd19978f9e39fa7c21a7e765ae131ef4ef032cb5fc7f53884d9ea69b65773363ad5f7b467e71b04fc5ae37ff3686c5e6ecf4ee2506419ec522c2f3abe8a31cb3376d39fb64e98f1b698b5865b41e7895124522c28fa1345bce6eccb934327d8213f9e7e89369f326aa4a96cdc2a0a8f4b5c3029a4c376b0b51c37363f7151258d3e52618922cc1bd9a657d8fda609659bb3f745b32c367030493727dae59238db543d1cee86cfc3a79ed07587c7ce51a91689fc31cbe610ed664eddfaa9e2b51d615fc29632fe35e3ffcd))
(br 118
(pk 8 28 0xf3be4ce8b359d60b09d82179fee88c14a4d86ca51d4e8f00fab19e55f63226aaa5a1642deaaa55de2f38bd2afb291943042372f5745a6c82667ced93f686f1200feada0bf77ce412dd128fb5365ba2dd1c65b512f15fc75b603ddf97f2fd26d7178fde778ffa0c150b50d14c16ee853beeb1251cae1d10fc7ce756645aa82d43ab077742d6b7d9f7e72ac98bba2cd74f7a2fe3)
(br 166
(br 186
(pk 8 23 0x361d92b9d683fa82c67d52fc8e61da92cc245a090cbf25b5724e62c6ce5bf29cc5f063dfc6d54d71def2ca24fd61acfe99c84ffdef97b2b8825ee299b27adea6e7f68410d154e62f7fa9edf5e09b4f6c1336aa767336f7b246d9f2add3f44b20b49eeb04d3fd1232a4ab39fa4155cb512e57e63da397e5b77b740e4717bf71c25f5aa897162ea0b6ab98dd01ed6573c5d459b4f83725c59ccbf7fa0c4f892414aee2a6aab5b63a2ce6831b1d956ba8cf6a7f1375b5de66ff6abc483d8614c3083b5ffd633c7d124efb9b3dae47d5a844e6b665057b1ca8c17742efe979ba6cb4c31d054aa9)
(pk 9 28 0x10a682213f9dde63f89f6493ed9bf93e8fa7377e394d6ccb82d6d264d7ec48ab50c1bc48f4fb399d277927de08647ddb307c441b2c02cb69cb56ef9c3953599344935b760b165bcff73b3cf2b92bb77acf120b0ccd6f24526b4f86b2916c4b764c2877d4e0d4d4d2b5f327c2723b8a73195e2efa35bfb3f6253b430f5923ac10ecbd4d27d267de4b4c3d6ebf73c09177e9dae3274d5c52ae79d345a672cb4caa7283558c494164fbac55a86c11d4eeac7e8aa3ceefc3e229662d016d35eb5437fb9e8606b8216fa4f3df343b519c136b0a8ab583059ae530a4c924ea60763326905ac497a9b0e4c05f7e1e86bcf1680b1aeacd728864979c3d41e03b9afd610f52bb057f03509ff35b43138e8d26a4164ab312f55cc5aa6fe4719ed2a8d83a548cf7a33296aaae58d9fde3cff3b5c11a5e905c1ee99eeb95a7274d68c66586f052a551b8d27c5b3b148f6fd1a3ded45a4caa3637398f41a45fa1d2d54f074d9609e52670b44d2b821e8e8d51cdf0be983fb1277d0c4149a8cb29509ad9cc5a9abbd8ee2badb4fd9d8ab51f5997ae4d53bff2f))
(pk 7 26 0x106333552c54c6e088d4dfd1e2d2f1dfc49518426c03f5c2f4753949346ca77411b54f32947acb5e91d465e9f31cb7770a0d49b052b84d5f53b14a3c482abcdc527d4edd9a52061065e66bd1d1a1b20addae6701e2d2f54a9dbb9e00e684b83336388c8e349f24e246c1352a70deef3e3393ef12094a2fa9d442c733ff)))))
(br 134
(pk 8 26 0x7c83ac529fc5dea2873f3e474687ef121036bccefb498bd7aa36ca9dfa4bea21ceed0377d084ebc5743e7c5346bac425225315b2477b28445d7bac86ab7cfc496da2d2ea4cc934bf3175c78d79e2c5ff0ea3f499d17f894bf58e4539a1db5fe0727dc4196bcd7543b254243109ec29e51fbadedf61d9aeb64949f74273b6be6256b4109d2f7f81cd317b39142fef7ed790c9b0e4d93373c4da6efd293d8c9c81d8f8610c42f109d459e52a17ccdb345e09e088d1e67bc6bc2f5ebf44272529aa9bf8927bfb25b71ccf8736e18d51894f6d7950eb05fa936d0bbd442a178b3c3d2fcc555290fcbc93950bfac75359cd4f5ef614c9a7c2f2ea183757baccefd27db4e99076bd86951576e485ecf61c39423f6490c287e7b43cd89)
(br 166
(br 123
(pk 7 14 0x17a75af09d75977c5e73c4abea4a52a91e5eaaa1bbc50cbb90cbc4ddf43cc51d58d7aa75dc5e0dfd731ce1c1df9bbc4929953bcefb597ac518a5e4d95136945ec3e2317a92be73e667756fa7eafc2f6fcbdd6a549575ef9dd7)
(br 121
(pk 8 23 0x3fc74d2b3e62be6b5519dca3550528de7d71c4754e7bfbceaf0f4c916fb2e9f80e1a877b7fbe3ad397435deab27d2c5e1912cea0ee2f3a6adf12b7ddd0e5c9ad0f6295e3d25f7cca2579c862f1fc0eef0d794bac35e9b8263706ae2b743d7598a4325b5dfe5fa545e0aef7b06bec4a0a12a8cfdfef99aaff05578675695e7ebb85f46cd24fbcd757bfd0c3b7a578144a7706aa34a8beaf529bfc37a9ce6b979fe578d4fe3813fd90c53856b89a8d2bba9c44fa5be4b5ab758bc0a1bd2b24aa67e5590b048bea45b99d0feaa3ece945d4293ed60f49fef1df0bba6658fc7b55f587a212bfbc1f9dc10ddac376bbbf749f374166b140aab2f2bba945e435ebfca59a55a7f1c730a9745e55997a92dd61e8d3047e19c764e1e1)
(br 113
(pk 8 25 0x489568c7eff458691cbf3da7645b9ad41095698dec94d089a426ccb0f461210ffb5de5de6a94211187ab12bd4434ec2bd5bbdfbf9cd3b665815d777587a9a133483b20f088a88745bab99d4f72b264afba517d946eb0e6e3ae8c45f55fd8c214ab6e09569527cfb3047fd4e5de6943d0fb47393251cd2add2f19d2a155536faa22508a3549bcadabb96e12ba86e5e7f3bfa669924c2c6f35f5a3addc842fbd177f29131be1ca528fa979438bc7716a6a1ea28b339edaa2658951af489d54a9512a897a5e6b594c30e12854ceda5adf9d)
(pk 9 33 0x10e6d9a1ce35f0db49412b9c2a7b0a75909438e9a054d7221fec690ed6751fa1ebb9cb1443eff7b4cc33ac94c6f6d339c97914b49b92bd1fc52d539f26f850a9aac14cfe168fec34a057ea94e43516f42a5d731bcdf83b0f582dd124e63f61338cf8cbaa8a62161874af71c34ebb4ea6d3ff79baab7552bbeee4581ef1547ae4fbbdbaeb7e8697b5a63a94c71139b9f1fd54d307d17baa2d2e5169ae3763a1ee7dbf1c85f1a86e42193fbed4b84639b994a5aa4a6abafbc3775ba8507f8d5542177994647f6b829f9423925db0e2d75c4a1a6dbd1fc9f6b4f72a2949545775530e977892d73db5a2efaadf6858643e99adc26996cd5bc32b7be556eafd499d41ffedd58aa2891508b4ce4152f3ade994ea1eca87fa10545e5221a4fb05d7df3a0d7329ccc593195ef7cf602d925a87f0b2b9846f1f516fd0170c397ace0582ce817ec35fe10e735a86c9adea77e9dab1ef052a1d17ed0bc94864b39c5be7))))
(br 174
(br 133
(pk 3 4 0x38c3c48bc71d719)
(pk 9 32 0x5d108eeef03dc500f325f9ceff3ad29d494a50ed92595fb4fe19722fd26030f5e573e5bb1c2272da10d7969bae210b990e37890efdd579c44a8909dd67429265d9a0ec3e993e0eb2e5019a4fe572a6fa3caa9a9d44a4ca9138bfc9f24f4cef0eb7ec769a4f952273929cb1dd6c50cac512bad0e9bdb2c739c8ed516877bc96ff6b93ff6309fce5b232e09ce8f2392df61d254488c5a16fe80fce00f871c5de7f09d8e0ad511abda61fdac1c656bb748ed9094dc96d69cec708915fe13884e5840ea29b7a5160bab5aeb479749673b1c4a6ef7954b7f79c067994cb38b5ae2bac4ac7af438e2af63f941fceb658ec2f3de8ce37239ced925a6f6ba1de7fb23c68b452af1fc5bb45d7277b985bfe4f81cbc21e2ade928eb15e743b4c55d70be241a672490e645eb14746537a1d12ef08a8cdcf3a94e1fceff56ba3d9e9a9df2fa274e5e55e92ce72e81cf3a9c1512cf09c6ba251f44a3baea75df84ea7125ff95e0638c98c2f38dc83cd2f984e073fcde2e814ebbdaca7732bc375bfd83ac54f84b138dd3cb889245fdba4493bd9a4d57944cb5d12eb32ba874bf1c7545d7b75fe73a8db24b49bad1242178e86e4ffd8df1))
(pk 8 34 0x6eb14ceb7877bc4a0a00c079def91d84b7a0954a75bf18ae21d5fa545573a2497d4c27392d46531e087a8baaa3729da1baa3ae4323a6f39d56674796e4b39abfab6968e23701e0eff3f8aaafcf00a6690184f75cf9543d51b04f3479ba11da573744d175e139c471552bde673af496a3479cd2bd4fe57d5874e695252ef8877fe92b1db4a5fe9f1ba7ff392b885babd67cd25435fbfbaa17c895e716b0446072dd56d92abfcf37274ae528f3fc9810794cbefa3516a2695512fd7471f17fee877bd42da7f27ce44a0716b1dfacf2f02f5bed0ec30d))))))
(br 97
(br 177
(br 126
(br 115
(pk 7 22 0x1840cda72ecf9ba5425b6b794554da7eab0f93ea75a89407be4dc460d4a41972a2d6d368f9541fab0ca7c8f3f0b6df345b95730fcce36dab7d6aa1e9532554987d2f121b752968c321565ade373ef74c3163adbd49b654da739294a59f66bd4f92afdfed41f2dcb8a7556f2fdb624a5439ade70cc3c8539abdabe317eb51ba3c9fff)
(pk 9 32 0x1bdbe27b2895e5af52eea39a7ed067f6c2986e02dbf0b2f6a3d466fbe9561bc7bedd4ca1c73624947e4fa8f1ce59e64d361a89fb25bf74e34790935ba5a6d16fb6c49b654bf5bc42614b11cd26eeb64e7276ddff3740f374fc7c8a98fdbab59a86fabe9ce9da7cb529972bea6a5a19f0b42d676ad4b29f1c740a96b8a01055f8b51da7b7821dbc2b46ee287d8ec2b3ff62f4b93fba0d4c14d439096a2d237b7402dab7d185a169f9ac6e1fed27fa8754f2d610df12e24b79f92ab7d1bcea44b29ffe36600f71bfdcbdd1d478c88689a33cd3d0fa4dd6a77c95745ade012dece558f33719bf40fad375129b864e31bf80f7f93f561901e4fea8bd05698a82b34b4718a807ee82bcb448cf8cbfe5c4df6a9ce1be8b2599d35b978c022311f63553cc07bfc84ab6fac2376c8abb7fa33988ca757df2815f3cde03f6db167c35f1bce5acc468f5185a3bb2366ceb5fe16aa9ab4dd8f444b6fa3740b747eab25e270a299beb5be66996f396ade33ed5a9512c7396b2b5a16c573ce8a6144e3886676179dff379e7a259f6e81e613acc6ce60328bfe1d0ffd))
(br 134
(pk 7 29 0xea256f47ba80d4e153596ea207216d5e9c496556cb09d455afe9d6f6ca8c656c8692d7ac16a99085c4464ac78431a99ce325a1e03c29a53b8d26e5a1c96d895da9bd6f39c1a92c34f20da9d7a9a86ca8fd15d3792d444b076138aded95214f183bc7b70cc70190cced925a6b0c353e12d080361b6ba332de74222f72ce25d27cb43bfaff)
(br 154
(pk 8 39 0x7e8c46c9652031d79dc54f5f69361876d3cdd61f1289aee9ba4bf2c10669defab561c7a7a933247bce3e3538b7d90e0794b9f224e81cc206dd370ce3a8b4c5a731b3ccf3ed52b044d5e64ad90de9e6934fd0ccd23cdc49343fa66726bf207f689496ddf38b779dce47d3ca86c8c251b1f60794caf516f751e1f12ca4bfebfe01e1f3ccb7d5f23cb1cc54e6e908951eb54d5023623196d971f984f3995a81dfbfa88fc16d9f5ab328d490e298d52bb41f96c3c314efce4a193ab2c17f9d0e322d1f9e73cff2a79f3ce25293284b0e4be987dccb6fd19cda71cd4e677d8b51639a2e77d4da29253ce5346a725f1c4bea044ca5c963aeb6d166dc189e3)
(pk 8 23 0x4d44a76dd4badaf4f31900baa9d446c79d9a1cba5e43aa8aa43a9402ea73a7d88aa422589fb7fe7e5247f95303dab31d4de8b4a994008b59b9d7be71fbe7a279d74c75133b0a56949b4203f50dc37daa3b62f2c4d6168ff07e258b745af2b1c6337ed947343b658c514650cdb31f3874676dd7048921226842812ed5b43038b4754b5636ae9e53ab63e785aab57396c286654956106a5fadeb7d6d890f2d9d0f4408517d62a249cd6ad18cabce5d6622ad84aba86259efef1bd6a9ab55456f895a653160f265c21b9293e73a553c3aea1a0a7ced92c4a5bd4974864219b128c847e6b752d87e3))))
(br 126
(br 110
(pk 8 22 0x5180c8fd927ca5c6ab25bbccefb618d963e994b550cc3230e94f1e4f21a577d92c47b40a0539aad1203efdfe1927e76e34aefb157971b42d3885bb6cef2f00624e14b68667dbe89ff97cc270dc0b04e49f744310b3806bf833e867301f9c973c94b0cf15befc20df7789e8941a5d4e4310bbd864f8dc7b5415e3df23c2af1edd0ab8ed968171c5fba7986f06934793e3f4bbfdc6610d41bd8d2ec7da63947b315c4f029b9d35be703de914e96fa0a93952246e9abbd67c22d697904f3b79d15d2ba4c2a4ee7a2f6d4b37d63a28b5da9d964f317a4c46d9478fcb599a6c25fc5e5e37ed00f1d352d908a3894a914b3ebc96e7924cbca76464a8071f56664796b1)
(pk 9 23 0x17c1a045ada0d565aadd5e275ef20d48b721311e5b6ef4980f1e5fa0521789d49e8562aa891d4956eb3827ef1d32a928f2f35a1ef10898cd4799b8cc5ebc8da63dea1e37e5a2f33526bfa5ec6ac2c4f12f4de33908c85eca6c82339933c7a04a914ec26f9be49f19ee97a03d2f5f44b4110995121be84ec32ed509db6e9bbe727c797eaa84fb766b863633bce6e17f8a18e6bd18aaad40a4f94bce6a7b5b2368796a529e9156cbc4237ff0769cda5a36f13aa7da652890c34e5217ce752f332d3b370e94909aa2d78f7842435eb5875e7fd2d9b74e1e02d3877cf658d3dac236f179eac63987f7687556c24f5229ef1b49f0a97890177d23796896da452f2254fe71b42a76ccb779b9fa455251237499ade72ad0c6fecceb4b8cc538219ff0cffebbdaa7ff48b742d550a4bc99ad0f55b1e3))
(br 134
(pk 6 20 0x1f868aa01a70682f193e13b675053321448065ec900d747917ffd086db1d1aa9cbf1397483cbfa2bad4249d1e42afd2281e689fd329)
(br 154
(pk 8 29 0xafa6e2dd3a5556620a0177ca79dbf7ce71b64ce0e53b7e79cd93bdd0b31a8168f696c6eb228cded5165f802a78ce6d936caaac67319d8b67604c26cd37199d8e1398839467f121d3ceb7c6d611253c62966a72cfd5f9c22bd01e814f47eca1df93ce461b86e79db4ca87d192dd6a76c9cd16c12fc4601897c9ad4901e831fc79b41f89c43852a5b669dbe556fd359bf64a1e653ce6c2355bacce0e6d116ecd44178ad97407a76bd1b1ff5106f106a2f00a77e71b6ca7af94094f1f2e2e92e9da4cbf3988c5e9525a7b6c22010b26f12f91b0d83994b7d43747994cec111ba9f819d467e7ff3680aef237bca4b5e974822fe336f9d988384bf1b075d54b2a6a8b39a04469ebe5b28f1fa76032d)
(pk 8 30 0x61375f3ccb66813f4ec678e04edbafabbc42365e17a2879b3f93ce5a1fb1caaef2f4572ae323c914c70410bbd37053d6624a5c68554db6f3b74c48d0f16c425ef91b229997407a1e623779e3c1bb745a3bfbbcbccf7a1fe991f4ec90a4fc71e1a73108cd8846e79ecb07506b695788dfce71bbf4e21a338ffc1dc25a4d9e85f8e4513f1e7ff5337785558dd2f3ceab77adcd63baa1985d5ac0c5ac28bc372fc63a1a4d35bce2f66c15588c2f4bc785f9227e052b120059d2dcce36ff310a73a3cf92aeefbe6811b22a2534bc3a6462bc90c425d77fe9e71d3133934c51ef3a1e408500a24cb6dd5fe363caf40c6c88c54bcb68dd4e3bf84e21015f39e65e1789bfc86a743ed877f52a672e8f2c735aac06d33107)))))
(br 166
(br 123
(pk 6 22 0x13ca47935a89ed6d92370d33314a61798c587d4e62912326b51169d03f123a250de1c327e61a217b1437b66b508df0bc87fd5d14a740e7eb364837edb3876541be2f0dbd)
(br 180
(pk 6 19 0x12a0086f998c71ca43ea7ab21cb42a376695215cc41d9499cb75387d93fa95c874a9781bf0e11a2bd1997b6d0cc25533338557427)
(pk 9 38 0x62d53d9efe1ed1be65fdfe45c224ad48d61c625e6398ca88487fd06295878bc94a643b9cb6371be2dd6a14952568c866b17c1631bd116950587a50cb6885ae7e41669c4af4d64f638fc96a4ce0bca4e8290d7a4b39cb733a248ac365156435e8bc37ed9ac14a5fa82d8e05872d25c3f22b14de432593ccf6596d17427e85437c9e2d4aacb528fd631e442526705649fc27e1d7a622d2d9fae8c4c5a221e243a1db6147e2c7b4b4da871f8df03ec70c2db5698c78721cb548a21557188a59fe42987192292e54891d152a9ad9ed3b0fbec37cb7129f16ce708eab4ab885f23f98bf4d6bb87a4f4a6671496856aca2babd6602d670e37c15f26b1facb4a96e1510833da2d1eadf35a535b228e854da15885f9adf3291eb729956f8d954b74a9fcce5d5e839cb28852ef659a486a53284efd7d81544ea857a18cbb14b7a705e5a0a9d9f7b4ab8756ca346c505e7e431be7ec3984c55b1b97546cf92f658bdb63a5bd590f6a14a15cf69f0ba074f8f6873a0aa2b6621798adcbc4852d967bf9ec275a9d0096e5282d847f2192e0e5d5b7e8ab855ebecab89a725)))
(pk 8 28 0x19e1be210fcbc1a6e279906a1c4a5d6193da6bd7598ca8713f811ecc78767974c53e1b8947ec9039757a27d884e6b195b8b63502a22f2a8dc425d4318a623f1ed9f12112e8f80fdb2f03a1d02a712884ba624aa1c2a2151323893e7e0607f9e1a5e2d2e84e6b038c837d0c330ffa0dd88506f87c9a9f9fc53c094e6c37c7e05e42629f957da0b58a9e8842da138940e714314e7ecfeb0fec6b54396e241fe781d0e89fd20556f30d971027b4f9889f1a214ba8a9c7f317fcec7bcdf6816c81c96b2c7f2e99ad8f3da254c81da681a71026e1c40d1a31f265b4a4a2c52aefbc229f6f586d0c62de80f0f91ffe2d11a5c7fcb35caa37a1)))))))))),
(br 162
(br 115
(br 146
(br 179
(br 122
(pk 7 21 0x9cb729cec3c5f4b7f02d3d609a407bb1ecbc7b20c47ce608b707315e5d326f4522c1bd0e115d8ad9e628b197aae4643cce4910f8209e5cd3ee77d54a7217e736092eb6c74569eb1c6d760899e1dc89eb045b925fbfb154b7a0374d0f1e5ad24e3bfa94bcb9016695d849cc9da1)
(br 120
(pk 4 9 0xefe897f2dccd85feb2d2af1)
(pk 9 31 0x1cf443a62adca30e1250f6c04f6e8892efd4abd43b3944d94874abb55b4e5b338508755edff8ce5be27c23141f6708b25059ec5aeae650b25cd8f7d47c8dcd51c139bc81c6d67d83ce4caee472568c9147ca54a34971e4728686fe0daa69d2074a66908af411c9327e45e678fadc5b6945ca8fae4ed5687a5e52b53b1ca28f577c8e50f56f4df321f3f21d37b257a9d2f92ae629241a0d19124441a693f292afee31455a0f4cb081c32ab8ce0795a6633110fbe69e1e0a34b994de9d232764a76c1f0f0cef6a74f6d892274996c4d2b505bbf23998f643d578760d09b274a615325b86fe721a0524aad2ef717d498efe391d33835138f69f5a4676281a88db1a45155d4ab575af4277f9908a28b6ce66d558fe4ea3282e540fb14f70aa17ca8b26ee197940aabd38ab86284e450fddfc222b5aced67ca5568e47d5dcfc0df7538387e8716a5452d55e9aa5aab4727d4f3273cd8cecf24d98bcc30ede487073559fb944733afe157873c92e859d0fd3c62b09b21f4e0ad2ae3b8db7297f7968c8709e84b652c3b98316e398fffce46c9e0741af4bfb3c87d0f8e3847ff3e61cf121e162f39b6559b27d39a321687279d049b636ef8fcd2c7670db24773c8752aaea1bb)))
(pk 9 29 0x5dc9eefc2bb64ade8b3f7897eab0dfca2b72dea432cf7a73d87de7047d6aa63276094e538ffad9e1163b43d3bf738a63cbbac0e13293d807477329f2264723f66398ff090f5630becbf3f55bbef13d99f91314a772f39b1caa8367e3e08d1eec1353a9505b574f5f6f398a324739cd60c3264aad4fee34c79550ad5fe177f6643d1a1edb9574a8354584df2cf7b1b1197a47d79453160edf23633a72322f0487c1b8a1b22ecb1f0db244c5123394528ec77f9f8cc3722ab8583bd1439487d915db0a16ab2dd6a1aa341751a915223817fcc955d6f90f852f7d409fbaa9955821f519b11eefe1bb79a611ef0dd58a787e792e467f837dc36a505acb34f0414cc46553f08cff670b06ddeefd6d0feea70d9fba87ccdc8c7ffb53bdfe1f2a867deecb4731a65bc1cabb31f990fcd84e61f9039ceef6d5cc8d9575aa577141ae78660c73a32a8354e32551b699ce69a38f80d1dcf32831b8b064dca8cf6ae95c0ae477453b06f43ac61f1b50a552624954abb8a9a81be7a460f955b753b04c57c8c87a95ab2b))
(br 161
(br 179
(pk 9 24 0x220aeb55b042664468bc2ff74998a6172822f6a16ab07877379151038bc8ef3adc1aadf0e88a3a56a1511a53867220a693998af955a4cf28db654ca15dc5ef93ddd8565db5cb34a70764d41b5b9903be58666f4d5595309bddbeac6b572673dd7623be5ae50998ab557d858f61ecdf7d488d8e2d990d1d788c59abba1c87b1decc74d472d839d796365b50a6974cd3798a85a88a7d4c82d0b070da39361c9bcb2a621f6d91cf32534e5cb1cc8f0eb7bbea529038a98d8b7cff706e17765bc1e0d42d44d262f9cefe2a9c7d4d50e1cba9129c8732196bbb4a76133369bddcb79c7b1d79d6c28c52f61e8e31453d4bc51699adea6a5320cba717cd21f422dfc78590b18b345e4d9d9cef139752682af40e2f277e767a1cd936872228e9a1c15e3adf5bc469ea95346de72f524c8c3d54c77e4a4a1eed571d684740ace10f879d82c2c52c39b05c567237f25be58b6154a695b8736e69912df3c9ac8f88150b0cb3a6b1419c898a8722b246c17ce49)
(pk 8 28 0x9af7639574aeafa7ba978835cf0bb079ac8e0a2f43bce6d56b7d6cf6304c1733cf56c77ee55cd4f48ba70d85fac08b6f977ddcde53ecdb0792ba39ee2b4261bab22c6d83d6db7c1092b26ed3fc88bf709bac682ea56a4d2b859d58a077cf7536a2d335915e74391cf66294adf5b5a8299390ab32eb5dd445d35f295cbf2c91d4e2f09b05ba52317abdd9e75f2d988b85be5c539ade7b2fdd6132910fee9a2b1bcf608c98a72b523))
(br 112
(pk 5 16 0x4df3b4f51e3d15d06c21152ac65fddfad5346c11cf1d)
(br 126
(br 211
(pk 9 27 0x1d647bfd6cce15d12fdf64d7acff3f09ac66469db4f856a3552db98cf748f4d69c5b321da37fcb948568f4570b8b7a2fb79dbeaad0e6b365b3531b0b6c652236e873c7aaf53f7f15da88a3f42c2f4753b4c32b70ad1fb3a7d78915bebbe4f0edb0dc2c9a9cb1e4d5d45c2d17bbdd5486aef664a47eb52a8dff94e563791b8f391d23cfc2e45779adf123ffc8f2ba225c2e4753a171eea6b3fe1c6ffbc57570f0fc55cf682c2358cfcefab06ab52b0af05be8cfbe75aa9bf05faa5d4e53b7216192b412f4673f51525ad0b46736170dc2ce8cfa7d78bbe154dedd0e47db334d6ee78e2f58c8650b1b0cb39fef64722c79d4676e47f888ef1118d8ad0b5dc9a47ad0a6a535e993b23dc9a9b55aef9a15da946aa42f747b0cdb438772f67af5e72d9d229546db742d2bad5ba1eedffcb9ea61ee2d9c6de742ddedbbed6addef86cce1dcf35a95bab54da70b77b520168391)
(br 177
(pk 4 11 0x31ded0f67a4ce545b72a88d462d)
(pk 9 34 0x25dde6cd61eb1c64f6725a731eedfde2b2c1a99b093cd6d33c46f7925ed914519b2aff9bc9bcc3e9243d1c7b2798e8f47a946a71247b663d07b340d4551b0ad3ad914e6e56f88e3c7b04749bdf5438c8e559651ff99bbec20dc3e88f76e3d6f96537d4c1b47521cd638f3f08c7bea8216ee8d343ffceb8f4d1f9566caa2377958cc758d8f56fe639579753bd4e3d822316f4923d54a5df06f3867fe0475bb9dbcbc59966b2fe45db6394915fef63d8df94471bab11ccef17359f0da6a6a7df3beaa4ed360d6f934ae3c823ce36a78f2329c36b7cfc89263617bd6ab0f97a6e3d352e4bd152436151c4787adf21e465919bd9fe562ca0d4a2b9ffde15b8aeb4ba9252ef3f0ff76160affc7727d163f2a8da5d56ef9bf612916f9fb712651c592fd61f216460fa799bce1caa4eb95a7ec8a6aea2f558c8b73477c299a6a2f43a766fc7aa4bd4cef9d2794bce26e10ea78288e1621f1eacc8acfa2849332ab38ceb69d88ca48736a7358cfce0f66ad568eb931c6d35192a88cc79dd13c5873e3c0f4971b1ddd71d9e9aa8c792b54b079ea68ef3bece685bbdeccf31fbedb8da1673b50fd043608d9956663ca454ddf77b3d0b2d2d50bdd13)))
(br 163
(pk 5 10 0x5a24720b1fdcc8935ca1fa6f387d859ea5)
(br 101
(pk 6 19 0x1d642d0e2f1385414641396a29ac8e1779ddf615b2fd445a15110b5c9ee6e9b132a8fcd22b4d)
(pk 9 35 0x10ee6230b60b2fc0e0ba9217feb516e6dea7d4bcf11385a14d23242c4c2fdd5259119108d5cf1c45c555f55197ea153a5c3416c3c7d823e5cc64ec76ab2c88d82e587d4e60eea8cbf13811c739a9dd64fa8cf7fe691909db07d547e21eff648b7c731cbc75436d4ac23dade072298e87e5b4d42bd07b0d472f09ddfa21684ea15bd829f0bc2bd4cd6a719525912f4a16b3245e0ab720bbba166722882fc47c73fa9a8a1ceb09298ce327872aec95bf815c8e09795e828df8684ddf3daace68b7f991d30f6cd9df2a13203bfc2263d164af7c47cbdc9822139790f7cbfcce285bf7b4bf2ce59444933863d86a748230f7ca4c5ec3c264554d7a6397a8a92c1619cd3e8fdb1df2f64557a991285bf69288151cfe3c2396b228211a85fe56089df9042da23a0ed2e074f4a30e52dd2f55a95e216a1f04b664b6270cd44abc79489811b7491f9a48f438b428ad3c145ecabc3d92155dda6bd1d78db27cb70f943cb49c796446dd21fefd4a4aab5168ac6d83df63fcf31d866bce09e261fa386f8bfc2ee594a1f6e374b42dc14f42e582995e96f6c4fd49e675beefd853487a21f029d348b47e5b0929bc4c45e715c7a9413b520b9)))))))
(br 135
(br 146
(br 101
(pk 7 28 0x1aa7ba7a161dc5e2e3175c21afeb5845bb289ef7d33caa32dd0fc1e35e17765bebcbb35d7ffe6b446562bd7e1febb07948299c77720a7df0c1dceff6a977ab417858cf827fcb2702b90f9719f77c491f9ada61d25d9caebec5f1521a88bb92395b8295ea21533bfcf6d303f9c2fbd1758a6c24b242bc1cf)
(br 87
(pk 8 33 0x3be2f7b1ed7e73b5aba5de78921b323bebf4e7b818fcef8884e3be2f5d6928b15f333833cf4a6f66b516117d8af996e139a40687b5a362f9bc2f8705eefbdb54d236d31dcf25d91e3de9a9d99ced6be7e50523d141cfee6c1db5abb72331f8bdfe9e2dcbfbd1a66bf7c62e7b32799d0e0a7269178da916a8f3150e73aed69d1766799f04157af6475be8b39cca692e8bc74a427630879e0e059f4515aaedad238bf5c6504a29a86b5a5b90d65a4d4e8b11d05761f0b883ae20bda8d6a3a2bc3)
(pk 8 29 0x8fd7cf5a96e9f5ad228cd3c6786690390b198d41324d897b7bd4c9e335fad5f3314679e2301c759ef9964378f7c33606f119769f3e83f1aeb4133cce0755321a7a6924ea48da7d018efac99e6c3787766b391cb152e6781daa3659f3886c367b54d2031b15d133c6d3e9cf2b63911f0bbb348b715a08eb4f82d36194577ee6188ed8d7b559104bc47d3b5a5391be7e70b7b35b8ead584b24fb19543275f16f823a6bdaa95848f0a4eccf8c55e599aa67c360f2fdad19a78bef787986d22f905d6972f0e81a9242d6d3dbb30bbe5f27a2c7755343c49056e56ab9f5da925fdad0199d0dec87aec6686559f4ff29072898ac179ca222030ce3f0d43da69366a2bec20734e780613b4cd662a897c14cebd3979c07c3362a5d)))
(br 126
(pk 9 35 0x822aa7d43ccfdf27ad833aea6bce87228ead8abaef65e278bd49de26a48ba4f20a1f1cc71df2fef55a7d53be6cf6eea9348717578fca78f23ce86d9c36561775ed49a9e1d59185755463d14102a5da23adf8ba8f5b9df6dc9fe238acbadc522ff1dffa8869e8aeba989f37cff2dc86a333e09715d9b7d9f5dd562b29fac9a3eaa756e8b82b59323f144b7558ad543ee41943c1e7fa92de7b5f93e1cd3a5cf64605e8be79e7cc56b3ed3118bcaf7211e7f793790cb221c38a444fefa16c1e5f9de9f26fb914e988673e72bf3e922887d4edf93d9e5a97eb785376be8e549bb0b3e67e27ffbbdd7ae2ee734e05757d7fa76858e78a9ad5d829abac9f558fc663c85955268fa3242ffc790f5563df588e26159d037b394b07bbcb7afc5f9f87f342e6e8acb78b9bb351effcdd3a5539fa74f136d4565aa387c2bff42d83c33ebf16ed6527cd3ddf44521369a16ef07c543feb26b5e4e90571590f3ca32194a16d7665bfc3d1fe2a7e6b4d8f5f04cdf91dbec4735777e324b57d2f8454a24949ae3c8f5fa1dec8fab5be3da789fcf7791f4e0cfebee9c86fffd645935c4cfceb751715e3b3)
(br 110
(pk 6 16 0xcfbd7cccca31fae7ce6facf879722f35d0d76f6474572dd456f9649e179b08a1d9e07c70e75d6c2b35d91c8624af586a249c0e362f32b4d5fde67)
(br 181
(br 106
(pk 7 18 0x17e35c773e85a5c6ff5acea6ba872887d48978ff3945c8be13aed8ee84f743bceb51938d1bf5bca504a2a1b66387c152ef70eea7fcb5050f8b9eeff3de5df62089c771ec69fe3e50e0f2905ef)
(pk 9 29 0x19e33ef37e33aa609a7bce3327b5acf3bd9342fbdd13ddeebd939efe0fc793cbf6651c91bff3bde3b7464e1f6b585e719e48be9954b775f14542876eb319ffa918eccbac96b42add02cef21dca1ec2bbb489e726fd6a5547bcedd69a948a87b0b5b863961818691765367c3f2c133f1ce2704eb537ea31f9baaa3c833421f1f8684e432abac77cf4589ee50ed68beef5ae1877e5a0805366411e5864f4577791f6f28554cd232c747eb53d11f68bad163ba5c35eef91947b09a4ca5dcf1f8dd5ff38dd38cd9e3f43ca406d322b0b25270ab0e695dda6d50a9bb92c233e5915de7277eb4726c062fa1d3c446634a78db1d9213a3c7e45613979c2850a1ecc79328e7112785d16156b586be0ac7438d80c27391f974e867af9489aafa08c8bb16efa2ff00cd8416fc74aa369e9dd1e97648fc9e0b7a09f44cd7ce50e9721d77a12842bf37782e36d8f7eb0bb9f42d4ec70bfde52d35297d6ea2b90c770a9dfcb0a488a8577ef0a6ec5a3cdf80d6acfbb))
(pk 8 25 0xd7587c26e51e0dea24f7fb547e0daf9de529714dbfdcf7b62d97fbc543609c968b6b40ea120b95baf31e3c3e6afff530ca426f397576b7cc8a452b185c37a8cad9570f8ad1e3f2302ab7df1c4d64aa5dea4733b5685daaf90884eb780c8aa143bbd8e10d041520af88f5fad71d9e77d0852155fa502a5e2263bbe1df3193bc2b314bbd1f862dfce05437aa5dfe593484e03439cb2f19d0b5ac3b62add8c75d99d84797784e5e1127a85e767a1ca4dbd8f60bef7d4b26919b6b7c0677e188caa36bba72de0ced9759fee8b5a92d5e97019c8be6c3743d4157675ff0f864ac7e55dd)))))
(br 123
(br 121
(pk 8 21 0x28af69d6c2652e103bce5e9d30b1c0cb63af381c86bd335db6fcb648d32ee9dc793ea177f1df33ee355bc57349a5dfc5f71d6f43d74baaf47426b624954bf8564b7521954bab742c98b142746c0ebd308eedcba1364b9c4b2880e6f1d6f834ae544a8ad7a1f510e9364f8e7d300e85d5ae50f58e7f73ad54c12af2c37f2a15b311ef1ae5177fccb7237cd7b7bf72ebbd7ac7039b1af347c94c0d82a1755bc376a4d55524e4fcb072815e684c65eea15bbb2695942e7dd)
(br 124
(pk 8 23 0x39fa8ee8b2cafa1baabddf6096654d20b9180c2add19c7b9629d9b4d763ac977ad8d26ee92e99d9d4eb1eef0a9655ff20d5c7292c8ead4cb302cb652ba44e0763ccc18958f23ee90a964746dcb77898372a836a99d8e8f9a21652be3a334b1cac9354c874cd6c93994bac90ac7897cb4b8dda74f4a752d54b9df8f345ffb21e1e4d43127478185c23f54671ca46d05b07a6855f6eff914c1ae93bca50e03755d2153d8dd714e75105bfef5f4d55)
(br 112
(pk 8 28 0x41a9e6bae4de9621c447b4dea55f27d9896a4871964a83d648fdabae87298581166792f4ca864a9914a81daa9d8fc86ceee47a162b59f5dc0ea79a089b254a7361509b0506b19ed0e4fa78597b3543ca7afa0d4652031549af87dcf9a992fbe33c3a1e6c820574fa5d19d94357be4f67afa1fcec67c43bbad8ce2eaf839df3a5df222cb32adae394fc1da56879c76f973e9aa95264f0de090e9c5fc1ec90fcb2cc152b20daff649db23d0791322431705dee1774829f91953b1e5436b696af1f8af743f0fe9c2602da6ef9a4274d57a1dee1a1fe3b776e55)
(br 100
(pk 8 33 0xdd3de556acdaa593493e75bd90d2e138d97727add175a5482b5616397f1e47485b347a749a72642d643f67278ced24f9454a6d7c32e389cc943d777811d71b27f2c5d032165fdba1e0160300d2d2edb8d8ce9565c89de5f3bcdaa82e56256cd2f854aad02b835596af15ade33aa94bdd6323dee0cea24a3d84bf8fd6fa0c49b390d85de551242710d950fd7208acdba58775a41e38ce3baa1baaa36d32dcf696858ac2ec74d75a0d1ed736ece6523f55de3a9e4d19f1d77abc56dd0eaf906d9ba4b951a69a63b2a1621e0f8f0b90bfb1d37eb6af510beaf82fba19f1cfc67db90b2b66c5)
(pk 9 29 0x9716f97c7ed3d77a9ac7df31e762f99ed89ae3b2337caf9bdd4674f9911d293ddbc9a97b3e2321ea3e512f8f823d8d21e5f0393d4592e5a1c8ed353153565ade2e18b46aa04e8dbca1e7393dea60def2ade4f955d5633156585d6c15c97c731e6b5ef531934fcab54faeb2951ade4b9f87f35cb08e54233dedc8f1f49b741a6ecd4d75c8f4f8d7578d590568556a52dd4aa6f4fa2e29dae5f038a92fdedd43d91554b0340dd34b57d4d5658ead4ba42aeb597b1fb964d48caa9a952b12e4be3c7abcaaef23d5efb5b5dc74bec5644b56bb39dea335f3137e9caaeb11bbcfc122d743a7d4b77caa9a34b6d35d25706644d726eef7cdd4b12e0d562cf587e3e433be3f1a2b0b9918f146b7cce072fc9e1ac1ef9ed06db83785d489bfae62b75b73bedbdd22b0ba3cf20d25496a4495249e9ea5dd5ee5bdd0d5dd5f93528793dcd3743722652189e0e1fc3cba7241e52db758cc52dccaba9d1d311bfbc4b293048c869312decb29f044d35b8b345df339940ede49edd4faba9a1dde6ee4cdf0b)))))
(br 119
(br 159
(pk 7 23 0x22d4faeb78fd563bc8ef4c27b97b32de1bcd6cde1b74f235f8cf9ae756ceeb1d913997f86698cfdd6e13c8d35314e667825b11adf69aac3e4b5e8389e97a5dd6d4b6f7756446af99ad90e26f2a4d4ebb5be3f5bc8eba4c545aacefbd22c8def060d17a7aeb6dd74be446b7a4dd587421f87cac75ca4fd7ff0a4fc9309a5a6af952a1c86eb4b8bd56eab7b229f)
(br 163
(pk 8 24 0xb185ef7aaec98223076d90fade0de7ef10ff1c645744790ff5d9131de27b5da7d335dde70763a3cbbd82be9e96f1d0e0af789646eb4fad5af3a4c74c7a25e77a188f6fe12f22324f47d0f50eb7f0a8a9a7db1955ae3460ad90c9eafa551923bc535a21ca3ebb6b869af91a715477a58e877af1a66f15d34202b821f3da4c469f5563a3549749632917d1c861119f79c4f8708fd73514ecd10ed39749e5911c8df7)
(pk 9 31 0x75a7d7896f7887c476d0e3dad40ae9b1d3797e69179c957eb3ad54ffa73988c4b1f1d6ce7d6280affdbcaa54c558b17e846452c687b195ab31547ce62378dd217c68be3eb7e18055bf79d0eeb5ef7aab5ab53fd7aa29e6e9592f1615afe6b4c564bce07098456dcb43ae94521d6e7d2d574b974e1ae9ebeafa10bebf5a8ac7e62a9d427cccaa49a60aeb52e1aa4ad75d17df039d285487e3756f52debbcbf7bb4c75ad648fd540e5e8eaf84ca5cb17e850fb716e3a6b8d3bf6ea15da2f2206777be1a3f51b5ac2f71dc70abd111c75471565c7e52c5508686f06e4462f78ab3ea3539dd625d5455e6ac955b9652c8adc5bfbbe464bf27f55aa7d1fdbc8a11826afeb6c4fbee04fea2abbb1515c8aa350b22d6aa86fa98ddb5d70b562aa8fdeeff7a9b221ad7f3855294ba7db785baab14d6eb86ad4e83a6462aa95875de96b458a3f16aa2c52dca57c9e61bb8aa863156a4b69be47e32f711ee8e73ae5edcc23adbabc962b4fb8ecc5d22a0735c9e66eaab0f81f1c13bb8bf9104774a35535cc75f43376de4385f74cba856a2b79f0ceab56450f01bf2243071eddfc71580fde2de8cc8e0f459cb4ff1d9)))
(br 159
(pk 9 34 0x16cd53332afcc7664503be6c1e6ea1ede2feaa3ed85fb6ab85fb70f1ba0e867cadd0807879a21e5fb69f53415b79dc358c070f76d7cb7d53e8d90e9ca7f389e03e39e4d3c889ac105d7eda1e431b1e46791518be7eb1b26f45bc343cbf84256d8e8556a8fc36aac6363c93d91bb293743a4d66b7b22691715adbfc7e3cb09676e15758d65b047284c8e2f8eb64775b0d8b9cc03c3f5aad2feea30866d3d3599ccd26734b86f0f80e9f158ff0c157b0af07ade3dd0965eb9877a7504dae24aac61afca8aba38fd770e52665ba79af87bc0b7379111a8526d6a1c37ba8b63a7a2b6cad41a235aa3d6f1b4e96390d0f49a7d43bbd43d487babdb5cd75bc279e8cef50a7e19497823171f9b766112fbbc2652a97fb221b6b9e4b7039951ed317b56e91484aa94f2c89f85ec0ea72acd995aa3de393e6e978f2c8bbdae964aae80beddd6cc263f2914ffa3d912ebbdae3d984fd6f1d17a6b1dbab56b4b77fa3d916bdeb1452b62f09a1d42f783)
(br 185
(pk 0 0 0x0)
(br 113
(pk 6 30 0x3145e9a6440d7a4318f868b254a07f132383cb69e66592a98e6c13efc8a5fc2e871d79cbf5a855632fb75b7)
(br 133
(pk 6 30 0x4f456ba68422c7054f69dad19f2dfde47b9833de2eab0f85fbd832174f6e98f1a04ef7ee3f28535d71ece65ca20f6d348ef158c796eb22eab51b)
(br 179
(pk 8 34 0x3649a757a66ef868bc0641e453791d42ff0dfff8d734e46939c230b4e689943763dde8f65e314af2f6b93ea4aedcb0689a85981584bb136b53eb5698a1173e4fa849235bad69c6a0eba998de3ca0f379a4036559f77d46c73ab1cbb97b34591a8458e0d73b931c330fa10f2c3e8403ef84ca12f314e89f00e6f3485194d5a0737226445ea13485f34034fb3d19de9344c87dd99143dc8b7071accf086bc70aabdb0bd0cc262b793d9846adea12390c07630569b0679f1008acf80dbff109b56d98ecda62f50a6ade231b2a9cac6430398b448a0cf1c14c56b5631b50a6f890c5ec29e2dc1ac61d664f9546c5e2b1527df3b250e5f)
(pk 8 30 0x1b70ff88c84e171faed349e872fa7d0d391d0a8ce6b47c42e13a1cbf314bea14d13ccf6fba1a06f892f226470780faa0fbc5cdb03fb73c8967bc731c78990fe456a4f611fdd26eaa8044d7911af702d12ae9a628eade0fdd267b6872f8fe0c4b5d23a83365bcf6372a17c1ec64d0d0cc0eab4d77cb2349a7e69dd203b95ddb269b0be887ec500fe2793390caac950a1cbe260fd9b6456039076ddff1644ce5b9a19db9b7ba41f7b1856ff15ab913db65b832326ae933dd9821d831196dc8d146e9f70ae841503aa8aa5ab07f8ff90662ae93626f070d7598a7b36e6e543cafd381300c5e099d073308a6a88cd8a1d4f4af8a1d6c142a653397fbcb61aefd775))))))))))
(br 154
(br 120
(pk 9 45 0x313bec70b575bc8eab1d439ac06af11a6a5403ef228d9e2aada6528f4c43666fc3e56310ff6dde8751027b70558c64a23eef5a98a2fc46274a3d3329b87f52053c855aa4b1783f0623b6f3e81bf8b6edc5ff32ebf586158bd049f63cba4b5ae16ec2b6a7218c24301acbbf6e9a6fc6caa56174b88c9665332e85786672918ed4582bba56cce556ea8a6969860c2d6187f6c86f14d5fe972925c79b44c15411543fbf5fec4267f9b8fd8657d2ebfdb4aa6745cd1076e7eb325f74da6c5a4d4ba63dfe9a563e1047d062dd71de567eb10b8ee6525b0d45068b51ca9b4376de6bf4dbf89dec92eb4ce6a34deb6d52dcaa0af16202b167135b65e5b098efdf0af5a437fa5c5162a33678e13bf5cef8bd3b15a5d357fa08b7ddc8cf3c521bb1a1c1da0b6d55b570b80546a55a9cdb2c1118c5983e826ea5a9cca970276cc81f37552dc796ebc09fbad4e64b6c99464dda79503ea74b92d1ed519b6938011f831075c36971d0abf4cc632b9e0380b328e91426672e90c6e6b6dc8f5520dd391)
(br 114
(br 172
(pk 8 21 0x1dce6cf57a8e5482cad02c3de676ddb42eea725d479b74529376c8eb29eadd15aedfa5a7541107fcd91bbfed86e2915b3cbbb136b64119f6437fe04d766e49c3f9588c06d9209980bdbfd83739614d5b2233318e6f8605bbb2984cc7ab5fe4afcf43dfedbd10e2a9370dd79045fed0b48ce6d90df3c477f2d75b11e3d3b49944acfcebef6dd299f66eaa602c4c5e696d615dc9d059df451e95678ac4ffd4305a39db09abdcb3c6cc0edd912196e8cd)
(br 167
(pk 8 24 0xcedb652be39ca56804c1fb7152682cd99eb223270f7aba4d9e66e2a0b4f5913221d993093deb64417fca1f939f3f9cfc3c0b99b11b9039ef9db8cc21ff6dcca37678426cfb814fbba1272a0a3908b3c763db2236de058494e7ae2a6fb2334413db6b66bc620cb173e8f58c037492c3637331124e650c76ec347987fd924236ec41563ef25caafeb36e23d8f46c59ec3a267a0537e68669a220aef6de4c376799936c7c50a31ec53ebbf878638ec3208331f35c577a1ebbb67e6dc822d17abd1ecf43)
(pk 9 51 0x755d2168b9f5bc9ec4ce7b508448a9aad48e67cd3ad59271fdfa2f8b7cc17bb219d4f71e0729376a9ccca236ba7d2eb0c7cf09948673b0546ea51ae91dc643bd882f503946cf814d1ac85ba470f344d267dd92721a84a20a6b03a79b8677d29db903aa1f9d1567d2eb0c468f36665d2dd9308722d92edb74128486a2c3754b2ec668159f229cca5268f43ddfaed8ca80e667563d60d9171caa22c22174d534df0aaccd9139bbd67dd6dd2099496e41b1f9148eb5eabb5bdaa6682d65b05565d6b9edd693644ca4b6ca3cabfe2873c6f5e0bbacebab2186eed65b051e951199b22ff2eb655fb41470c6fc32e442111fdff1fd45d348193615db7582ab39965ae233367bac63b47ed957906d8cc55294d7511b3d1ebbb65b465762e0b805267eaf0ffacb4bb338fc8eef0fd021fb393f3c81879d7379997440e7b750d42b641514d83)))
(br 122
(pk 0 0 0x0)
(br 174
(br 117
(pk 8 27 0xda2dea7a30ab039e79bdcb7c7ca4c3b44f28dd6da2cfe2beb3def161f3bea5764f35dd27d8eeda06ff3a84d160acf28fb87ca40ba6ef10f31bd8f7d7649c06194f6d3bcfe3ab4c4e426cdc4666af13dbb5eadbbeef07612360f51b1caf370ef5df881e78c73994e68467f06f13ec65bfee27e9974a682b0a7d7b974e79b1d64f0f8db4c02ba485540ac7660193f6915c8b1ea66e1487b5992a87af91fcd939b2691f704ef75d236f32dcfa1f0044f67d63c66947473db58958c11ba2c1bcccaf64593941)
(br 112
(pk 6 20 0x58c2615abb94b0954464f77c1136554ec4f4777ebbe79b8c4842def2e99ae92f415b21d83f11895e769247ff821f151a4d3b53b3c831f0b8fe2db6679ee5a0a5262f101adcfa41)
(pk 9 43 0x1351e9335a9d89cdf2ba406125928790914caef77edbdd1631b7c28fca59699944895a2dd4a58432a70658c7baadfb62c988f9b83926fe65b6ba406fd77bdf542b4f16fdede393e44887c26fb75a3dc5f73615fcc967badf77ec9ffae10918e41b63eeaa0e62cdc5111ff11a086335d46ca44fe7c9a06233f863ee322111af48ad77cdd5a69a417fa38ba45bc3e79a9d8a3c96233ffbedbc44256136b9490fd9667fae91e512b297ea94dfb9f35a92d9612a99989048f869f4662094e07a966e8f23c976f0ad06d80f6f9448ddeb184cb7f14fa5d1b45956bc725d331b8573768ccc4513580ddff19a33fd73e15adc964f6b9de37379e1b2e967a6a7d2099bf4ad6c1db5c5b4fa6b2395b1d5e5fdd5fa3a665d2107c4cb7f31eec692525a0ddaef9ad9c96cb4abee6b7fb3935e25133dd63b80c9be20b02b2cdf8cc04cff9a92c95bc637492c9a53f8db1fc3bb931d0447212b2ea7d831632b0068dfaba442033388c9616cd1cc7b5d86d92eb68420153bf406655d24b77adf2781c5adb8ef9a7d0ef9ef72917)))
(br 96
(br 186
(pk 8 27 0x22727cb9111684e2448e972f6767bb6539d0b594aab78c4d82205b67dd54d0f1cbc5b4ba8b1b0323c4136bbe09fb8c45eda2cdc725a6ccb8d91c73ba1b818f8421b98bbf52b04cee91bdb8dbb177daaf9927698845ea13361a3c5a1763850e4b42a98f96845552af104cdd0c8f2d81563db84cb71ec4a7b52599b65ae31daf17f97486416e8b4c97a11316b99bc51e4bcf)
(br 192
(br 92
(pk 6 25 0x23cc40b3b2b2a8c9d6d7491c969d9578f0a99caa2d0bcd4caa55090d2e36412e9e2060fedc0308fc823eeaf)
(pk 9 35 0x22cf40fad6b68d884938f24f6aaf414459a5fdfa8d5862d3be6716b0c2e3613b912742982bf46c639e0e55054eaa981962e5420a672393d351ba5d9e5da5209835e396533d6c3d0999d2a0a55296cb5cba3a17dd33fe6430ac065b12b7ea85ba5a83789ba2bb631c7c754b770c4ee1e92c2e156ee7856f97ef5aa98a3815b2aeba50607528ea681610d357ca695ca9f35e0acc8f75bc58652c109885b2dad7016957c8158fb6af6e856820a369a460ce6b8e2dc27e9b95359d826bb80c6c4469f91a69208d96aa6638163921ca630cc5ccd1a49dcd4b8d94a7867b6cf139df2da08758aa9a946cbac2cf972837c37e87531d0388ccdb263bdb6ade37f30d3f2131b1d27a952e9d80627332eae99d27892ac4cdfaba5bacf2e94abc82376331cbaca15aa845cd0980e0467fab7b5df25bee19ef73705279ec0eb73452852b4a64d957593457b49396c8df2032dd784a9b4bbaf3c3eb62333e8db55e0f95de8ab42390501056959acc4d555ddf21f154dc2b030f4cd5eb1f895e372128d02af118dbdee906f6db5def735b466603855d3b21ba90dd0c6683b7))
(pk 7 38 0x1ba1e1ecb2244424b0bdb2e9942763b45b68fad4a40ae6e959a8efcaee9529effa5b032e92d5787a9eb571ee6e69ecade21259488f741f4785c04b643c371f699954a139e206fd39fb8572ab196c8d5e6e8092ca516d747509bb2e1ee8eafada2125b5d74906dad4e52fd62e96ed957be66c284ac0cccc76e7bb6e1f0c7dff54a13ae9cf19)))
(pk 9 39 0x37db91d2e9305cdbe5fe1f2ab74da3130edd4a656b9b95516b51d49be6364b4fa7f29ee96cabc86368e4dc22477fa4d1ed7b6f10b4e8dd25301c2a9546936b58534ace43ef9dba3cb65a395d1c8ff2e7cedb197f0bad48a6fdaad693cca930fb0854754672372908a3d3b2e8b6eceffd15e5a13ba97473b70ba96846d72cf4e6eaecdb6de23c94bf67d0b4ba8614fb71ba6b24ba11218f2fd7fa8768b4ca2f1d1b45a3725805d69cba6c73842dd516cdbd087ccab521a5cbfd3a9587c437d7c70dc5a286d95e1819b71e27f0423681008fe6fdde65613d9587f4df17e934b5aec3219aeceba4dda14bd3819996d8fd8b7e2a183078823037663ae8cf855cf9ad772de9c67475ead934ea5cbb3c66edc21def7805a6697c83bb7a111d37f5920662679e41))))))
(br 146
(br 172
(br 174
(br 194
(pk 8 29 0xce1dc58432ff4555d1092777e15328e93ddf72ef2935e10fcc2d9f586f117e71410de78cf0639bbed99e0596e524ba7e968ce74429f586f16796e6977ad8571c014d8a9dc577193491c46730b90faf77ac6098e4c99b68770ec8ec1bc3e1de9c3259cf830c9b2da1cd31e53d28d23a411dddea47262ba9f487c310d116ec310bc40cb65543c6d05de94e1d439493c8e2458adb3ccde3b7)
(br 117
(pk 8 32 0x5383b66fed6adb9391d3b01ac6238d027070cb367171c01e9c3677e2ef087097c3cd883bcf5daf445fd8a91166cb3ee94fbbb77d46f9990cb166daf4b1bccdcacaa1715765d4262ffac32a21aeaeb17e03d393cce8b360328ebc636c2ed90c44f1c01d88e57b6e350ae9487cf37e2ad186708bf4f5d80db26e5f711643cb886ee5b2ef3a9c57aa323d7b1d042b11b3068adf63e6ca9)
(pk 9 37 0x8408c193ce2ce5b9b2ed5441c584cbf2df1ce67727bcab79654e237781bed84784a54663ed10e6cdc8a2d0daa97588c37687ad94cfa2fde8e84234db7799462baefa769f4bc8d3fad31d6b9555e5f5ed10757d04168cf76c2e2efb696e9f4823ab786479d6a735d1ea75f0b94b0c9e55a21f6635f3ca4e208f76e24f77e1a89056c74cfe609cd317c55fa326662c9039cdde87413ac27b638c78d3415d3240e1739a3daf8e520c516a37129871b95caa72fb5ccaef85aaaaf779b1debab6b729ebe80d86e43a6695d92dad91b7cd0ee280ad3751bbe244a30f6ab59e51a762699d7ccc80cbebb084b46282c322feccf7995bc48b6bb4d8618b921f6995794ea4f3369225d4fa31cf1c4d9f65a7330d1db258e3cb24de21d866e7301d65a6f9994783b06f58db27990ebe57da717fb4c3362fb317eb70849117d1c8729cb41406a25f1d2ff0f0ca9ccc6f3cac66461f02b70cd7a7314ed92ef2ea7d5b6799b087d1ed96d30cd9644c8b11b088e5aaa5383b7cc42ef098e9cf88d)))
(br 180
(br 182
(pk 6 24 0x20876265d4d4466747b68db0cfd3f4ad8a92f167b6eea04d046c5e8f336ddde2b7e94b1c5b8ad8e4963126da7d01a5c6526fb)
(br 102
(pk 8 31 0x24f0cbb0e73b09e6fd0c9d05f353b889177da6d921c8c7136596d6dd911866e7bb6cf0f31bc3336459ea701b6959f6395fa21919a5a6db5e4ae52c9b6e597ecad12b0e5e178f406aea82db8e54ae371b4ed4e9a82a2097a4fec8b7982a3d1c59c14c357b6db0ae5401fd8161bfd2dfcfc766ca2c72aad2bb243d2e8da3c5afd108dd3b552ac45c3b23867e9d6b9652603a38d86ce575d54e39af29f6986eb922ab5c2dab53b6b6485de38b30dd569310a9cf6da66ef1b58c4cb798e3b736db3aa1cf6591b104b4badb9b5987141550564bbc71d75b5f871416b8cf96ed681dde3b8db6ed91b96548665ac2b71e14e9e786df9db9513)
(pk 9 33 0x31cba66798ac5f4494fa36d304ec409dde2489b4ed85d3a45b3113f7eea0bedfcc6e9509239798accc0e0ed2695d5ed34fa1431fda485f4a2dc97a202c09d17f5b209ebc41f4ceaa6740b7734f3c2db9f0b8d8f2ab63b8a54b2ef8aca41d856f313a92cf20b64462133db8c35b67863924265bb10ac848ad911edc4e09d5318e72522736e0a657d59a49e9bf4923ed298ecf278916cbbdf3229997477f463d78ad4a697ccbc09c4eee95f243a36ec313a56a769f5e22d678b7fd2e9987effa61bb95534e91ebecbca941f7f4dfc932bb9465d3575125262f7274ae52af878511e99087254afd0ccae4af495dd35558bd2622189961208b4b2da3ab104e55de97559632339db3fcb19272b1ef9964e73b0c9227b11cd82695bb87dbdb888dae8786768d99585f32ea7d16b3c5e59fd18f87b21a6ee95db86636ea8784cb497dad91d5b4fa4167d786d44f9e1b6e66da7b4d467fe3272b8707282d5716d73d8d91783c4d1e878448ed9498ad54ef1782d13c9054a99ffa2b5dc22863110f625728d9955eefe1c5ecf6c8e56e4ba1ed824d8c3be695aef9911108c445116643f0c415d25fc4622fd32190fb75df2203)))
(br 82
(pk 7 31 0x2d130e2e5a6bd09b8abd49779fc9e174b58e0ed9416da8f1b8bc39c2aeb63b4c42b8980b39bbfa9df928239452a9d567377876c72ea9282d1f2620cec41fd4a8f32b5db0d7d06076798acd2831b525e213e7b32c4929e5cea06321b1f)
(br 186
(pk 8 24 0x2dcaa4f174d969895eda529351bc4c5cb224397e54b7b2db96d44dc5e4515fc117987553498fe8220bcc7b28add7cb86db5d60ac89cbc5b75bd46d9ff0275b2d6dc0c23c3991997c36c73c63873b71cb39156d898ea452ccc239b631c7758b4ba03ff186b6e4861c471bc896eba5247638db25a63a3764584e40eb6306f50586cf5f075b7c1679048e647c455ac33143c27a707fefc93b1d91648e50fa139a99be67bf97427322d1d43d9e62032a84448b6ebd2f83b69d121d8e36c32e904c12d67b6e1343c057325b92460af885263275e8fe0571bb8a62329abcc3fa8a0b9771)
(pk 9 31 0x7745902eb2939a7d27b5c2ed93670cc45f23b647f832926e619899e6c3fc180e74987dfb386cfdebff12c9e0c47bb33052ec84e5910cf49fd18ff9904732ce2f7593ce4ba5f4fac395116329311a579f2b08cd736a36c8dddf8bc648570f44c4f22a4dd6c2c7012205b147321717dc90446d901edcb60162298fe8af72c33a41eb643d795dcd2ef20ce537bfc488eae8260a603a2016fdbb0dfd9e663ac6673a44d252ef5dd0f4df67cffd0be908ce88baa34a33995c9076cf31fb760597f0b9f6cf3a1bc33ff227e826e5057c4effd072677e367f1826d911df512b6627b4aa9aee1311a765102c37493040cc465e3b7a705d62168da8b94fa2447f77c7471fffd28d2ad855a6bd1784757a7d41c3b3c17579b2937717855b51ec770f0bc0d910cedd54cd255971c53b0dbf7e725fd7cba83b18278e878e845869f545fa2fa08bf9ef119ffac40397195b9b72f85b32630ebd1ca2f7efd8c76dc6ec5860d44c64e17cc7bf9d8b4167f6e6c838c4b474ffb70ed711e0c87cbbbff619e1f0e921fac493c390fb75b77d8ed86bd17f27644c95384f3c9d8195e9d8dd86d73d8b5b5b22b23b1cbedba532ab93a0bc44e1f)))))
(br 174
(br 167
(br 136
(pk 7 30 0x9eaf0ef7bb704e02232fe174aefb879acf34f46c348a070fa8e482b766518c597c73a2e16253630e29d7d99fe1a85a0c32c2ebd0396eef0a888be6ac2d463c66365261635f797c06b65a5397cf1b6731908a1d16a36d4796cb50b419531c97f0cff0dc2d0615fd)
(pk 9 29 0x30edfc5768f164b45f3949eef10bdb91847445e6ef4ed37eb1d9966a615319edc9e691947847458e1b9e09dacabd6fe470da71dd1e010b7bc5222ce9b35db1c378b3e502a0aaee9c7a2a6c778a08e4d86d63da1b551c92451cf78c186ef447db06f5d94e8386308db3d6d2b76e5188c6d0b87837ce678dc196f1fece4bf596a53537154947d6080a9fb71dc367306713fe8cd3bd0f94ad394cdbb4f1cff3ac3b190e1a85bfc8111b4dfaff0d2a8eff443ecc39360119510cbe586f10fade9d8048f471e43c470d18af366f28174cf2d240b8e47d0080b0d716940b7a052fa1b6d8f00214aa1f517cb688ce50f2516653918daf4ee3f68945cc19de0d663a2fa33dbe786f077a708dc8334bb71257a470d63a3e2c3942327bf4ce1e39f151e53e08466683d3b08c7c3bc1bce1d8147708f6e119ca1545b69cc59ff6987c87a367a0d7a32a707776c4db85f8d6dcdba1d6da68fcf1b27aeca3fd2ddfe2ca3947de64e2bf4143e94c54de66def459efbe64534ede652097d5e1bc337))
(br 177
(pk 6 16 0x329b0876eda9e3a0054e5acc21bd21cbbcf5ebceb7aa58d7421339f4cfd70b40ea2d6b0aa85ae58632ff)
(br 117
(pk 8 25 0x8bbc20b826a6a29a4589d6f4cfa334aa9977f5f4fa09a9c1bce75194b89856434d8f3396167216f8b37008e56b48e5f93d6f92db2415514a9c728537ea76b546814b97ec59210f790b5eaf91c5296738609b00bbebd4b96477796164b1cab2d038424db2168272461b2ad78962319f5dc42c72900aece4c598bc949a4be7db3d6d853c0215a1e46846822108d990b4b397f946b2d91f199c41da8d7a215b22d57c463e799)
(pk 9 32 0x85ad8e2ff18282f2b8a672c9742383478b2bfaeb34ed31187c3aa58241808928714a7ac79e2fd4ef92c8051e87da1bf37b630d8c8fdb3e8a7cf0be760d630f9491446ef439068c61f2a0c4247c3906d33acf630bbb072a9d82837956f16343c7f6846ce69a3af90b5938a7d0098b361bc4ffaf3fd46aa0570a980d1eb6cf1a0d1bb0de2b6c175479c55e3bb8aa353b909ebd67955cfb8a16d38c9d63291ba0d7cc929cf858a7549f66f638eebd1935ca5635eb659d4927d136d108a339f24c3b121cbfde189660c596529195e8281db5493739f7258cc5cf97d7403b1550ce9f60d7aefafbb176abfe31711cb1471c318f9c73e26c0690b2334b1c6c7d7acf1d45ade5d1bb0c1f215f38a0cbcbfc656e11c670b41be51e9e81c6c3ac53e8fb3d4e878ee32ff38abe8854c8f8b97))))
(br 176
(br 167
(pk 9 26 0x878b22c2387627980c1cffac5156a571cabb50d38f36b218fffd321a50f61b0a5758e9c1da6a8ba226a5511b6837e09e6be1b06f0761bc30eeb2556d1a0fe5f5ea762ad06f3cd8a35c391634664c5398ac48e5f11a0b6233a73148eb56c94265e25f1de46c2a7db9dd0b0d36e38d9239329ce7013cfe4739462cff19d11ba721aee030ef2658dac4915694685570c1a7db85f66ef2dc86035b2d04ec5e22ad6659e6fd210b25f3b9b8674efd20d0454c1bcdb9090c55cc864cc68c1a7518a986c9943f2679b94ac5ad2fa1cca5a7c213b4cdbaf862b109cbea2a12318bcc50d3a92f12379e66b09cc823c1212870c3234a77d86b6a86bc2333fd34cdc28dac351315fb4e7eaef3c5eb64388caa798047f2ae2dd3995598a470c8d4994e6c82d6f8596eed89f21b1be25386aec1aa7b6c26b0198abd178fe8591c865f679b8931a431e1f)
(pk 8 35 0xf9046aa85d36a375bca8b5f330184e450898aaa1fea9f5e233b16ae2adda4ddeb6cf2963bec479851e6cccba72413161d441f9bc865b97746c12ef652f06418d87e9c62cf4e9193aee9309c34aa4135a8a5c7f60bab6d094693293311b3db28b0dcdedc3b8dffbe401034b52e53fca2cc57e90ea75ddf19c7c77c3b5dd434422f3147f3610eea6cc34ef90fbca8b12453dea100a7edc45e79b82d873358c6ea775609e6bd315faa17971d6c1f6dd04bb9f4bb81487ddd7ac53363a56ad91505987f48e117c87c34b753a8b4d1ec447d43cec4249c157a2499a9542c743cf35b21e4c86693584e5be3e3271fd8262a220b152f06183760a674790d0f754faa1a71bbf4276aea21a6294e3e973143ed859fe834390486388df6e55af))
(br 112
(pk 5 19 0x23c567f97cddfe2b03bbd6c5fda9e8767d02996366413185847b7a70acd89255)
(br 182
(br 125
(pk 2 2 0x10f3331)
(br 167
(pk 8 23 0x29c7b663dbfe4d99bf34884ab3d0d34e8de4d7e45bb28ca31f38080c17f9c6a163635837f54e36be4f5aa324532bc4d68e77e647ce070186925a66dcc45f66432ddf2c106a3606b0b32bf5a621798be7b370cd3d1a4342cf36dc6e368378e799e4f5fac921b0db50f7cd15a8d3f39551d5629d3793da6a2c41093f24cac8914e47ce4e1db3239e662af228aed32f8b7ce79c92341ad61781c75e75390d7be2327c47586cf030b58a0090d8e798dd3d498cf221a370b8f)
(pk 9 33 0xaaea4745f9d922af510bf5f62af489a54e83377cb134c73453c556441df3218c51be390b6b2f40cca295f6cb5ca7137e0906c8e9baca32f00c2d3d310ddc9d554553960cec759b84d162339db8593155473699bedf2a763cba09d455725bdbc3c1d6162f39dabe5a97ec523a2cdac73662b62ff9c45974f5f6a72d1476e75556d7e8bccc965d6c97c55391d554e76a081b5517be63da094a4d7cb475ed230be2a9d2cb1c0632f39bc59b449122d9259cc46d545a4c026bb6341dfb727b123b5e166539cbe35ed4b4c2472fdb0b41db25f8d9b73739ff11d0b638a7726d85b116309d47698c7d0be8feb7d462a3771b61655d313cd88ed95ab5dd4864f6159f63a9ce4e637fe3cea763a89bf752291c5e85b19e81aaad60317cb706d3279d1ecdcdbf31e0b5b22f47bab32d846b04f3338da5c06878ea7ac931c3004d9557fb07ad5911badb6e2e4b9540e47f9df6b57c91c82d916f4e208d7ff8906fd75617cdae4f219acbec95128d980c2ec7cf)))
(br 167
(br 190
(pk 8 29 0x2cb7e8e96e4132a9213b68057f98f1a7c46c5a310713b87e49141447db0399a4f4c3146ff3873e7f78f3c7e117f012f2d532a57122593a6647888281db46c018fac24108227fd16bcf4e61827a70ba7a336b7239f47b65df0e03b236c848fbf31ed4e86439056c8a72c2f3b22c91082edccf79dfa35e4411f921b6e9d98b24db8f7430e49a9c85a7058cf7b16ec36a91d6d0ee262ef03b6a2b8efe3665698f71e7253a7643443bde55b69bf73cf2a1e74b2c2456272212de1be64137)
(pk 9 32 0xf660f7d8544cb727515ae199a09270e164e2f06a105af4d1e2d107225b95de75f6dc79ac81cc47b2c80c04479eead2bac6d553b22327698ab5422f31363557ebc1244e3dafbce6b01a4d1e6950e7bc5b44b1e66da77269bd89ec35b8f3414ae23cbc8f394040531e45f420045ef6b7d2b9ca84053179cef2da47dab64ee23e6a7981629d9b0e4c9a97cb742d4405b6e672a285891f61c2f5f6dd5e2d285045fcf36d588255b2992992443e7b24ef3c964c9af619c97c41da53906ac49690c9dba1f9e2d61513530aa3c0530736ebe55e19e25e6c9bd424f29c2acca7f121cbc67b45a3317a090f55a9d8d53188db3d8717f200591f9648ddde95c422f1b1de669322a2d4ff23647b91f30f059e795c01ab4ad51625b53b23b4c9396452b829f3cfbcfe2432f873422f33c0ccfc762ff9d5643057987b2ca7624a2c9e2a72f16d4ae82fd113ce5f36e417b55))
(pk 9 32 0x1b4b78610fbe0a4f211c4bc468f3677c2c745f661df555f8b05c4e15157ce2ed394a4d3ead969439ef1209887155b13950964f3008678c70d252a9a8e56cc7d1082abc4c55431439f4e1713d4e4b21642be230aabecc64e7a9fc45593db879af935c3789897909c0b009b92d43db49e85a3d423736c34fa6641311565cc395fd0b42f369f46e417898bf4441886e6c42a7417b721995a6934782a8bc308bf4b2d7953db08b482da233220b85a5cc4651eaf2aff803f107282e246f179756fa762121a6a59779b96e3db73c41c6d0b1ed8a5485abc0687da38a3c6d5e66d95508771af5beab2cb5d6a4b42d6db65dfeea2c71e7b6d0ea2e54c8be7b4ec0e6753bace652016bb64c76463194c5511b64ab5ad1b1563d3d50b1d6d2e32f94ac990b173be3afd4585c479f91)))))))
(br 174
(br 126
(br 117
(br 115
(pk 9 29 0x3617aa8c8a3a5395a4c77b3a8c2dab4b7391cefa81358c91de25bdcfd48ab7dbf10b339157778852dc761e3942ed2222a8cd2950e6b43d3457cf89fb6c71b45ec2c7291f79544f85d26ff39caa536f169185908da1694bf193aa893c8a3abbb8b1ca308c8b0b261f2b1543d7c94ae0fa79b522c7715b5775a45658e50f8acdf4c2b10e49c0959e64669ed7f86dc423320ae4d1d847d62f65c7c2be293edd1be658463cd4a9a0a1f2b4ad4bbc5e51b07f6885d189bfcbd28cad54934f865c487779b902c75a444275e65a8de2dab6bd0fbbc278211b6f5c25dcbbaf709869545ba87885af3d514c9f294dfbe759c4654e5385c874764f0856f9335ca550cb88176b8a75bcc32da7996e3bbac72bed8e870138a492b14fcfadf2e204adfea7dd3aca7328e5249f7c9f2ee3e49bbe0de73b1d8448b6a5c8e5f9c5a35387fab308c94e1c42d54da65f934ad37eee87930cc536e944574a513a1b51a730aa89b0e6e388e37a4fa9caa61371d0ed2f5177a5516fa1eaf43ccb96e556b5858e4bb3a7d77d298cf0f0fcf)
(pk 9 30 0xdc4237aba9eaa44296810844cd32fdbe050114b308c15b864cdbe5086de3a909d3a9b9dfdd4f0dd186eb30b7f8cebc37720753d4615a3b8378f2375be16da561857a46daea134571d3306f4f19f6b4e53e12e2b8dd6e6d5b1995e38dfabd2ec1e4fac623f13c466d94585c06ebba3091f758e6943df69749a8c266ca7da3aafa8c72a5c027f698da9ea4536f1e5a3279b94f5ee2109ac7f24e69297156f7fa1e3c846878c8f2da56590fe6e10e393eaf39870f2c237550755545a61f6c96349c2d5edd13e2ca77208f4f2656872f4dd0442c6c79ea94cce75ef7cc65ad63b08524bbd1b9553c33a2249d653f1066efaf293ea9728920571940fad62902cba4a73537c12e4ef42aa283c02d29fd9a42addc6d2671348046544bbc0fb2e5e99d8ed6855c542c6ca58529975340c2a9e34f7a672ee9e325d8790b2164fea38aa84d37cd2372efa60377af9e236fb019a526d321f2994974bf4a87cf))
(br 119
(pk 6 19 0x2ffa837ac615858ddbaefa0caafd453189774fb26eb2b394393ec588e77b36d418c9a5df7ebc4c50f02ba9688ee97)
(br 167
(pk 8 27 0x1588158fdea5328c6def992e4c7461258ee3f89c424db0dd02dd57bbccaf9884ce1cd332a9dde217cde24b47678ad81cd19b7e4d69816334de7c1cb1e3e24ffc7f5ddab47405bf45a95d0f495b0a1f4df4a6a49bf7da3d06758659bfa51b32a571180df338abd856e4d0aabe80c14caef41bc51e368e23c7762832788de30f002cd1eef7cc6c0631238586236798ca9c06f16dc71d9f4c26fc7446e7d6c9327c2caafd7cc87c399e788f4708b0f4faf13b994c3355ef3998a9be6fd7f86e16ef018cf3c3e3a715ed119934f358dfa3a696153d294f7a0322cfe5ec1b68d9c82bce37515f)
(pk 8 32 0x3a83fa7c23c134bf4b28333e96163c9c42a41e73499a4b735bcedacf6abec225233e9bbcb57afd1ba0cd80e94fa9615b2e84dbaef1b885a7341ae74bb0b5793e2329d55cf93da6cf2d5e8dd6d3506061d334d698501d955c5438aa7f21fbc064532b097c5c623e13e179e06f10bbc06cf2caf5df6bdb1867d757cccacf192c8e8c5c496daefd8c363fd38c54842ceb0b15d2387faf33d6e831bc3c859345c9a6db56d2e9f41447e65b1539360d0e37c710e4faa66963b3c3ec12f239465aef3a6be6efb4d7a66dd7eabc6e8301d119c75dac4965bc9fdd179018f8b77799af8e817631e27eda8abc6e83722dee7ddec1337553b12f8bfba712de6779d356cbac76eac6d94f4bf23a5c96eb1dd7a7994b049f7ccccb30b578dffc83f1))))
(br 118
(br 117
(pk 9 30 0xde16ef217829e292e23c9152e4bf7fb86d644fb2c85b74acb7e8c4627d39e2371e546b7adcf1217de1b809b5bf4de52ac84702788f1ddeae215e10706f853eb6bc4dfa5fbe055c4a33777dee176d58c46a777b90ac9ecc2ff78dcb2a37ba94f3bf63b97e6fd825f3695802cc3e0ad8b5191c08c77fb0ad85a593e990da97f86f74296106f4f518ca7d9bc876900f0b590bf1b5bc73ed85a7d7fa2dbbb227becdcb73978908ef73a2cce15098dc15d54666976caa98252ea6143d2615a1e8584c1c742a9a423dcdd7e1cf465292493af4d8520f2e118d792df8ce1dc54a48e5f842e76642cbb8565d357a4f8af6815c20aa1e6fde217d5c412785b0f509fd4dd353b5180b46a6615e7622580a0e575e53bbcc46b3a98b8b69bbfdb21f36a7c789ba5db24fdd12c8cef84e561c7aaf915ceae2cceb263161756cbca1df6bddba2e0535a041f05ea0aec83fb421132592f4e7382abf1ce0a0e75c102ee813a4fbbce5f19f7c0bde1c769b8bf14c4f0385db)
(pk 9 37 0x294cf2e52158d1a9ce108abf54e5f94b684f0b3296fdcaa2e0861dc90f1f018bca0439875b1718bf7dc874538a4f83b7eac61f00a054e654194c2c637a338189e6c21e8580cb4856c143e1307972d88721579c50666b7cf9d06c3e650893db5c998e2cff31d46ca4b50e8e01e1e87295ad6c06ba1d61d2e723b948c9cc6c5aa76ebe62ffe5b42c146c0596e3311b0af40efd00837a9d1e36dd5b21e14b4757701be6562936d045e8ba043ef2abcaa728305cdb64872b3ffe65d5dc063bdef3842279b01ed8af459099ae80c468f6d0b4b2230465a8b1ca1dfad37f01975b61675ef204282aa7c0b8a0d7c53955ba412d459648eef0b442563bb6a0c26360b8aa6c068377aea5885db10410b97cdab405a6f35844a4bed55eb24151e6dfe5aef33a0f5c15a1dde6b22c565bb91d62ff1c8f9eebaaf2f80df3370118f858543e034ae23c84d9746eef050999eec2bdcff8e7dc26bb8291c9beefc44b89cb62d2dcf15b8f5d4ca5e719f032ebf4720e09c4cce0aef313335cd00e42156e90f2b611756ebb84e832080c8a419d3179e7d))
(br 110
(br 117
(pk 8 25 0x19e4bc2d263b84c8e8713dc4d89e9ef732521f7f85c7b9b8eeff5191cdbbe7159f6f127799853e439183ed61cba653cba4d8809c2bdc46c5ba05a2176cbbec701abcbe93b627846cf36960192c9f578acc54a57c3a5f698456239c4f24b550bca4c8eb6d684e695e84eee45b3e943728d7709cd2b2cd693578db05c4461409e7cb8d6959e42a814dc56271ad7f1ad6fa156ce5df0fd149b102a952e0325f3f1fc4713177ca58efb2fd9e15378c99bb0e671e70b2f2d96d667b8b2d6f1bbefdddf3dc4ea75d9e70b5b4a69305226da6be1b72614a6b6562dc2c0c03f12d8ce2ba6f19d3c3e4b191bed368ad54f1af2110b08d88513f3c06f161ef)
(br 115
(pk 7 33 0x2ee7bf0a270e4cbbe47699ba94139086e0f60c69bfbb05f2e495f574f4679327caaff6d24e04cc811728cb94965906e529b576d5bc9f7320c5615c09549f6aeda4615a04218f1229ea5346a528ec6621ef1ee678a20e3ca44c32732933a3c3872169c871bbeed5d6f5e99c140ee29c54e5ba4d2ea21772234093eef699b1aa579e5388b26d61589385f124c7ccfbb)
(pk 9 31 0x19a0496a20341bbc3097fbd51539a426ef5bcf79c3a7111613b5a425a1d33996db09a58e836bbbd9edd870cc8575a60b484a5063cb1d8502071dcce5d6781afa5ccf6114b77f8ff1087c35f61039277eaf4c7b6144999b4d4e8f5110afbc4563e0cf90e184415ad2c8f2072b6bb1c2d6636ff086bc9f2a902e216d394be2da1d831c5496e89e3e70b40e81fd2d8ac6d8ec22141bc7bc5b2d2fbce33e4f5147a0db5debae4859ae8717db94230e653d6ba3dc91c967984c2bf9867fc55f6cce5526fe1177b63e05ef6d1b3be0c394e41cf70c958d9a54a6bc72dae9dfcf5ebf4dc0e56be791c968101613b548a227235a065a1b838be987f66694cba22c033f5baa71bc599c9f2aa5781cf22c7a21334f116678bb16177478ada61bab73f0a04e55d4ccfc74ad3910a5303f109bbc2d1944f6702b19de268f6d0b5c5fa831b85bb)))
(br 136
(br 113
(pk 4 11 0x75617f92dc99b6ada8a3c6e4f)
(br 163
(pk 5 10 0x6c2eed92ef4de674ad3de8976a23746399739f6b)
(br 165
(pk 5 15 0xb4dade5903b6e32775517f97f47b936ecc746e55)
(br 179
(pk 6 21 0x10b6ab125994a465b6edae3613238c4346426dad71bf718db1b8e68832d26623a2bc3338c3858d8e8dd84e57dd52eff)
(pk 9 29 0x3dcef3dd88a6df33db9763b1627b9c6dcde38ef5bfb729da7bea9ee8ed72ec46da976be1c2c63fe551440e11f1f258bbc85e19581bc6caa3b8ea8d6f13f6fcc27c2d2c36ebbf752965ae471a754bb670bd900e3bf845f318dd8dfb80754cd2648560e649be0231efcf7dad72a9b8563e729aecdd13018ee73bbcce67ee977fdb3549e07657e875f78584c076734a4c6e3a6d17196dc6c2b1b8eeb7ca496591932701dee663a279b217df948b5dba5fdfea32aaf8465bceb374982316730ba8df2f9fb93ca5ae4b6197c63378c7fc2667328da5dd5c977cf877fdb92df33295b553793c85b6fba15c99d554a4b59f303514b873b107189b773b75f363f78c44c22cda79557c858dc65265f676b82b62dad75db31caeedbf4932caece9d6135191464b2b7c1bdb51637d9c27b902330bfbaecd2da0131d8c2c6efbca64a645b9c6db56cacfd973dc625693290b88ccdd4bee417374c4db688cbfb0b39ae37fe7b89bcdfddb1c363401eaa3b4886d482e3a43a678b0dffa5ce7ac0773e62662b552d)))))
(br 111
(pk 8 28 0xcb68df2adee299e8ef7379a3626709b6496ea5f1d48b2299d9e34f747625f6eb55b27325a05c4f76eeb856461bd793e7b8e7c0426371a5f51a6f83004392b19f08be6c777d131d9d98f7191b8620e2c6256c325bab764c2b1718fd42e0160a4cb7c6817612eb3c043586eb1e75af9efba4b6c8494f8c7bcdd3751f87ae15a3dde8b7b8bfafaa33eed862498a3cef87bdde575230df68016207512f92760bbccc360cc7189b89c2c879c8f785a2cb2a32fce647098b465880617710d5793e83971cc56d94b92dd4ce65578c974be3726f2dff)
(br 171
(pk 9 29 0x6df3d8e85bfd6f0674fcf328ee6df1d46ef33fdc07fd362aa164b590547ba9ce3a7124ea26ea2ca445c547bac8e75b0dd9d636ce0d45f72a804bba3177ef6f064452728fbc4f77e7ba90b1f70bf719d856fef0eeaa59dbbfc8590b43c356f94847dcaa831973e9db7d390d3ee831e708d2dbe38d667ef1c7f4b2cc7f700bf4efe8fa2c5b20c4be9daec6bafdce7f3dc524eeadbabcdbf788bf742991db24b1932b0bab3d54c09fba4ed77e8068865af46ff41116191b1a5fa45a3e528acb67dc14024ad8f0c347cb46af2fbfdf313c5162fbf72fc72b64960151acb57edc858226cb29ea8c026fdfec2af2f9d165040e562320ad721173e8ff74f43b80964fba32f905b2ff57dbcca5617f450b09abebbc34791b41a7a015792f684f7796546d95534ec6cd209a0813bb77b106badde563231a219e7c93fb86ff41b1e2895bbdc91636eb4f403d70c34927415d)
(pk 8 25 0x36e53d76e2d63a7a8c64931ce16eb1d1ea32b31d452721edf8674f1110b87a8e78e60c2b3ac46136236c9544dae5f0ac135fc330d94831b31fd811cbf7dc9bd8627887aa9d11d657b7338b5062c91e16c485fe9442ec32ce38e5baca3963a16226dd7cd9131884d850f3c89ea605999e360539608db686ac7ee8795411e17d588c4e40442c157d2d061682958b1b31b5d2c6820ce452fe879ac8e4f1963d5b25515abcbe4b2073c83b717c56db98a6fb8af71937e832294f5f78cf479c4cc5a4113d6347914d2f2a8c748266594fb0b618ac3685bbce2b79a4b255db8cf47a790b2b09955ba47c196f8cade3b9045a8f41844ce47237fa8d88c79f81bb)))))))
(br 126
(br 182
(br 167
(pk 8 26 0x7990fc88022d433911d7c746e2f01965ad64d6fe0ec040ee9d1f4d4dc560f3cc4732978352780df6372fff803470bc0704dda2679b0dc2c9e99e4f7228ec118ffbe43a06239782fd2c8e16679ede67891d991626e2399137360be76ab0193b798085f5060179cf60ee4fad341558a388eb7e2da831d679fa6215b0b3911cdc7a048305e932ddf2ab6617fdbce551fc06368e451d43c03db99f0b24ed97aa2c67d)
(br 122
(pk 8 27 0x4f8ce0dad3d4b8f2395829a965262347824a7ffcebb464426d011fbb44ce70de2c77f4cc1f1e72ff4d0df7d0bd37688c8fa755003a6378304dff758f4fb6873ed457555aa0d9b12f82f7f9ceb1c2d0f0092cff556b4ff3745a0cda8588c972e2aa3a09b73ab10dd077442d059423e6aa91e438301a1e3a5b99c9bf743a6c670c9d3719edc473341376d8bbaaa9cd61bc2d8e42e0cb74d6eb118a0c029bc869a13699ac8e0def5fa8591d9dae5bb1ccaf992c825d5b8bcf)
(br 117
(pk 8 36 0x1d5796999a4db2259ba0a8c2b5793da7617cde099e8e453bf4d2fd45eaf31f4609b1badfe572a9a0f1643b2fc67b28786c4bbbb64bf43e4d34153381bceaa3f8c88b007ba6eaa324f8aa9747105c86f46f94fa233309a4ce55a9b2a4552089f35154d93ec5312599679aee5197da22b0bbda68782ae58e931252e2ff65ad5a8aade7749e3952032ebce9a211fde21bbbcda19ba6ea0fd93e8a9a2c06d914ec4dc5cdbfe310df76d8bd4f8c3166dfe4bbaed18adcfa18ed132f774eb4b12c3fa19b81d2ff169e070b)
(pk 9 38 0x10e0c8342d298545aaf97fd5f63bcf3814d4f620616d9dd217d6515520cf73b4f4bc85ff90b8784383970abfd91d8c92cb2e29e682ddf39aadde5f949ed46d3d73aed36fc8d777c2e04ff39485c9af8473b22f64ffeb08d6e554fa085cce17a118f27ce65f72f91223afb5dc8e9340be6c75a8a3ae554bee8799caa94ad4bdad364d80cb52cbdd3ad2cca7b3be43d71c9570786e89aa8e66238854f1e6dd69b57eba1caa8aacfce2a897a75ddf2c78f13f745c33dd4b88d1eef498be6874b75e97c9e2f23c3c4d68a5caa82087029329179e6da339b06f60f3d8f6ba6dfd2dc37de60eb4b1afc467cf589e2e6d8f5f858ef6d14eb94eaa21755f1bff35dba736cb4c2216da72bea377de255114e5fe392fa22fd58aa8e45c3d042e6fc830333a3cdc249aca314c7f5b39b7585a69da5c170bfa8dc6e1e474d41b1082338862edd12d55989fb505ebe8d6ef7527b758335217064538f10d078dd7c43c708575f69a16016eddc43369e8662ffa970186ec5e39e67902c67d))))
(br 160
(pk 9 30 0x55d91416af7d915b28f6d27ad8be2d6c9145c55a2eb94d41b338ee4767ee94d2a4cc891e7a2f1cc380768f858bbf63972233aa94b6a0505915894919afb58c41d6bbd4c96c71790d5ed9dd439b35c585ab778a7d2082e12c2e167a2199ee8be069d871dd0b9fca3f10c64c7f789652a235a87649a90dec8e391390fe5f336448624ed154c89cc9a08dd312392d54a56f18c0c587f645b59e13a764329638159914ba3a72418757edcdb99162525bdac778a76725f1fd1e0176e01556e99475aaf17da7d2e9cd2ab6c7392916b651f16af4d70447ff9026cb27fb34a88c1bcf0024d728160f8f7cb0a8dd4b62476eb51b7db3d891e812319ecd2c5cc2dbc5a7d16b351b2d198b7643626409c8fe66e2a2f745f6475c628f51b3fc4c8a082ddcc8f20b57d7c8c19919e2d20f54ad4f44142ba57076fb49989488598b676e522e2ffcbc45efd0db923b71535fef3)
(br 176
(br 206
(pk 7 24 0x4fdd19d0ca479779a422d35135b3c148edd69afb49aee951ba0c17d47a9b42805470b0fe4f1bb8bc5771190b66157a886750a6c47ba31cf1c46e5f10b4d6f77ce4cd2623296d320542c42d92f99ca86e1bf549db1c6bc723741db917f2fd)
(br 186
(pk 7 29 0x85b12a86e9fcc15d6ea5d6febd211e4c554da6a522ef7a4c4f3243e1d3eabcb442d8f94bdcf2176c4633d55985eb242f6905e20c1cf38a9585546e66c71558947ba1caa91d65e2211fe9c4167a5c8f16b653a2cc946db2a9a96a46d922de63892e4c1749c2c67aa94ec48e67cfafb6c82497e2c1483d469f6165d36b97f887cf9537b7)
(pk 9 31 0x6df3c8a37955b25428b50592c824aed36ebe6ae23c984731310a9f5165fdb904db8eb63a49e78774e9d8926aef328fe96495d9e6e219b0c4de1cdb81d85212b0634a23fead8db32c49609e68741657061992642da73538dcbe5631c16b927e25d208b25a49a18d99ffc4fa0a21adc3a6958c4d82d36bec167ee836c42c8077462cf10d1b1d165185e1625db2e9e7b71911b5ce625a39b73311a9de3b2216c63c10aa9681d90bb5da779574e826e9574edae4da8590b1757d2ebc4e45aab20baccbfe6c92ebd072e1573c7f27ad9ca16216d29ebdae8f3771c8596bf50606e4e6e89db3132de2cf01dc9a0bb52b33cd8bf826097daba559ee6218c9c49666ff974a6498d82a2dfed5396ca16838787f82b099269b99c6ca588b4a3596670b6e97c5c1fcad065e5772180d26670cb5bf42d3615b073c55a0766e19dd0fe034e3c42bcf4fa9533a5cc9babe21a0a16ca1bab3c6bdaff603b7e9936e172593c3c85723b4d49c3a532f893334ebbabc2d1bbcc0685b6b5fe462fb6cb1d6dba2d2f)))
(br 206
(pk 6 28 0x539fc53b9c3d37629511bbeaf02f89850c96b68597c4241dba0daa38b33aec90f8e06fa96e4327adf25bbe9af15b5bcdd3511805069772731d4fe2123b79ccfaebbbe5fa2f)
(br 194
(pk 7 30 0x54d83e16a70073c5c5df6e2be54f1653cd472ba18e7cfab62596acb10e0b33f048200f8ade5936e36f31ce39cc65060df5d929217fe1b6503fedd9e2e461bd719b3c01b88df519c2cbaf16c8c9ca0c85eb8eae74110446d95242fff22209988c54c77519ccf36b5aab667c5b8a52722daf)
(pk 9 31 0x1b96f087c2bd512b1191d64f6d541817be6919e45350ae6802ca16b6ea2d55fd967a54ce15b94588b23b1159b39946a4678de4415e3ae0e75b0a6a66716b3ff0dc084ce44217f80b1e455e7c9ebd644d6375f3616a597be22f0aaba86661b31a2154fef1317107f5f3cdf266f1470b4ccb2435bc8ad691c9ea201438bc6ec777ec9ff6c1cac45ab7f3cc3396989745e6db201858c89b8dac64b2fbc42d4d8cf80df64558cdcb305a9c8e23188b84b37b625d786f64539bb890b661149f165ea9ccdde22b1c223e4461373bbfc8b4b0a9a185db2aa12d64aae76e2a99a2c02798c97eb79cca5b223715ae3fbc45e85989912affa08aa419f7a802a25f2b63b092ddf4fa152b9059e8b0f7163ba7d315b4ab1fa856f333d9d350ae68be5a3178b915516d697eb78847f6aad8b4e6bc9b06056c899ff11a54e28357f941ca56c8f14ea713347d63a686764d9fb4d52aff1fdaa837e9cabe8d0b05a3f8eef1eaa2fd057fb1d068599162f3a6a3eb653e8e23f885e2d6b1db233e01f7ccf799ff9147d3942f6e6cc89786548f3f9c1))))))
(br 96
(pk 0 0 0x0)
(br 122
(br 182
(br 120
(pk 8 23 0x9241803d66e4b1b12f052e8b6ea686603b71ba9e9b99a38372f7b90d34749399b6eaa17cddb71327a650097c8edd670084d35416395fa34fd5bb0493a0c0636977f90cbe9a658f13d625b18fbb7e9aa4d828f3bf9a479d2f88c63063c9bacdb785841374190d34ce368f7ceb8c50666655d216fd2a81c9e9b2ddaa34cdc46832a9586fbac13292d2e5f3bf5c069a43cf)
(pk 9 29 0x1de3177de994829755360e791c86d56cb6b4cba6673d58675f13bd2c628a1b5ad1ed77bbfd824f9cf525fc4836c674b808aa0319c2c56cfdb8bcb60321e075532eb4d76478090cdc439afd1788dee31c323d1cccb685f7904479544e7266f135f50cfc52cb7b70bc13f52eb0c036b330e6dbaa596fc4ebb7eb2d9ad6fa4c2e73994ba417cd2edb88c96032abc62c68e4d6933d8d8441a782278f831788df37f9752e452abdc139d33459b7abf586f96e909353a88313e9aedfa65330d7fa9eb04ab9e7567edc4790c22f9995d475acceee7eba998e96eed3a527491a24bdc9f131061b84b7b97c2c13e7cd6b6259dfcc1111a825b8dbfd344b475dcce35edcdac31fc795e8bdad5a9ec6c55a110bc0b0b8dc3faa93fd4c15b8b0bf5c1ab642dd1bacc25dbc15dcaa368b7e874df3c3adbcf8f5f))
(br 186
(br 160
(pk 7 25 0x19e79c406139c98b6b0493b652984c7132c32d88994db2a38eb954873be8493994c4aabd06f21a5d3b194a615412dc583919b60ed3d0399d7a3665218fe2ec32a91e3c6d85a4cbd5ef1)
(br 164
(pk 7 24 0xe1139c86977ff88d955aa1386ce99b0d0eef045830b10cd6db8aa7f4117873b36b40e2dc2f6e6ddc4d77236d55f216ba30e172a5b673dcaa2a99ad805abaeefcf0f7f23655c02358d73a4caf487ff0dc6e766dd5437eec117b1)
(pk 9 36 0x5ee7cd3391799833adc144243f5b7280c2a7369c2d1a9c949cebe0e1caf80b4588d2e21b7ee10ebeaa69721a770b508b86cc8e575ae77e782e36a1697b6db8272121fbc87cf416d35dc27ee439b05e92a75aaf588f985b582e85c7871f712d7db2aa21d9f2a1a475b0c59f2a7153918e62c8b6d24b55ac5351d77d7a2f188d21a7613196a9c9c5cc95188dc2c5cdb3d36d09b5acf752ab05e92b525885b18f3bf64f7d706aa80c445501f896c42ed94818bcaa627f0132fca7dde54ed56eb39b3c64680d6c9577153575e0bbde55f3124ebd5a88c7f5594c2c4921b5cf7974f57750a9d49789ac96824380b4d46c310cb8b0d8eab8b77a6a1644e7b016d6b97c620e34dc504416c4d90e2ff71a7b818411a49d0b016efbc46c265f18b5a857a28472953009c56f77b0ae2ad2f20fa0697aa8274397ea98e243c2d0cf706dbcf10b9d264e3f9b90e1a10b931ad56adea721f8a42fbc8797c10557549193a763f96c0c4bdb0b3ef0bdb9ee59795e29353a8c02d725ad7ac5f6b063eed785b3a3c6ffe14bacce95219b73980c20ed1ab791ccf82248270d97f74f542b525802f737524116d871b4786f9e6baf)))
(br 160
(pk 3 4 0x9567bbd06ff)
(br 188
(pk 7 21 0xbfb7478eb3cad54c2615e1bfcba2fa08d33d945088469acbadb90556d5fe40ae54be4b3db3d16931a2ab7ec95f97f8852edbdb24e238c169eae9d87a85355a6aff21b0c445b2b1aff60a8c4526fb4ed2e39556c36af2b5b709f9c37d71ad17e201)
(br 164
(pk 5 13 0x10e71678239fe73e7ddb221329b82173b6d70dd041582b3ff0dd9ebef1)
(br 119
(pk 5 11 0x3c5c446da7895998b2cdf5c8b4b1a49dde01)
(pk 9 37 0x87f7713ce0ca5bb1d0f698e9ac6e546b572b77cf613e786fad7f86c4792b4f3fb9531cb7e8ae3bfb6bbc446d35a613678cc361b247ce5be7477f056f7c15b34461df3fce663aefbbf63a7613bbd491cc3b5699f35f60573bcc2baa99a427f3aec15823a9a088ad7b815e56958b70cb77c75cf2a3bc8b2a133531228b11a38d06e6d270268b1ae28a7f736458ba926b3cea446ab478a995767254d53cef6c7cf6d33010a9bbe852e368d67b8bfc08fcfa946d491b9ac2747a5c4634e77d9eeceab872126d1b108432d2e13589dccdcf96e0ed5f7e426a704e353835be59499ec02da0cd42568f630e1ee3c48ac6c1eb7d65b68b91f1665087a6fe95b2bee0459f0e9bcca4f74c1582137ba6f9c21ff6cbe697005c44f54e17239edadf2b6965064577b3cdc9567a5c8c6db02b66379e9667a0f5c87b9f23da633e6b029a5d82937faa9bded8222fa0534b83813c7d24861d9a1d0a08dcb49359bbfc411527f700b1dfeaa66538b5c962135bc5747bb3529a5a6fd33d2c6ebd1fcca216d393dc679e0e36a17f9757c3315ca87a9721bfc2a67458ea1e0af11b778dc09c87dc43ad4ad7de73dc4cf17167856f91d2dd6d2eefb1db2f1539c5273ce03b7)))))))
(br 118
(br 112
(pk 4 7 0x2fedc824996855f69f53d)
(br 115
(pk 8 29 0x36f0b00b0f174f8dd4a36551c8da940e414f285272748889f42d981d6ada36c97792720c3cefa31162ee7df64138b97f902aa43d6cdc1124e72ff4521726e284b89ed92739bbd2a32bb9b50f04fdfb72fe77aab9f067fc44c13639c9f72161151885de6673904aa9e9ad6a4fa3d1e1c85b6d396c85a9d927213a8dc57bb0a765b9148eef5b1bedf745510bb6bc8840ec96ead2273478e6c9878f8376b086043eef7ba3c82455b089d1cadb74b485adbbce773e364f2fea2b)
(br 190
(pk 6 25 0x41ea371c7c4f1368f4fa17ccc87dc468f6bf527daba9d429a9e829ac2e437e968f7dbed36f2a8315a5c376dcbfe7)
(pk 9 36 0xf95f2d1b86e016ba04ba6dc6f4f0b47954b73d084ac4795f88377bf9c97b70642cf7f19f445a790dfa9360b24d6820a83fba66a4a9c5f4524e43db1d0896c422a72ebd03994823a1164b0535239993c270994b77dc3e5527d0b5dc1fee243ee652193dae07c8e42aa4161f216f33dd4b5740a3cbcd723c58aa85a045ce4dda12d96f7b4faf96855b78be9e73de9513c3e6e2db9f110b416b0e45ebea702fb95d33b251eff12502f9b9f24ea48f20a87bed5e032393cb42d13b648427bca42112dc8e438587d93cb55e42a742d77076d4a9ac6eef360bfef6cf18101d981bcdeefdb11d79169e6eca9ba6db7423db6a7ca72e808d60426a679bd4c46fb1c7dc9f4df0b8d402d97f843b4b74f361b3bfb7bc6d4992e16592049e422923084ee25f899abcf2613beef4a9bbca075a92b024f88c6dc89e8e8569483b4bb0526177f93e8111b6c2de272c91f0d90221499ed2ac10df7b6481a14de66234f2c892015786b7780ca61623617f9646fbaa339871ee7bbda789227a4e1bb9331e56f6fa278389f151ddb546ab55db8d60701f6f3ef5))))
(pk 0 0 0x0))))))))),
(br 135
(br 126
(br 152
(br 166
(pk 9 33 0x1c8550a694d54c67cb5c205320f73e5fcce453492709cd6ef49aecc31b2ea5dba72af430bf14ce83b2fa661b6cfa21d1129afaacd2369f49384e1535986d349a1af2229a5c6fdcae9793bfde3cb4cea21ed1dd5176ee55d869f4b7279a7f44f2313c87349a5bb07bace62b290fad46c9e0fafbfdb4d62357bf5aac2145f986c725f536a78acea2ed57f8174c97c1e0572936bb3369bf304e46fdf3361d29e591991b5dad19d119ae9a7aa1d27dac389e13c5c4d4f195bf0c8dea357848adcf65975b07bfc4fd309c59daefb36b56a36d761a50299dad6a8d8ced6f90642d78a2cd5702a7b4c1743cd6a377daaafb65d77e5b190a9272927a8b1ce9dfca66929dfe3205674a1d4534d299a5dfa1cdb5fde529acb26fd5e0bdab91cd5956afbb8e4fc0a3f7faad5e1f9a52ddb1)
(br 164
(pk 7 29 0x156f46d6b04c401174163a95d76b5399eca4667e31ff1b6baee5d818ccf6be6b898c5847cba0fa18c61cc3f2189f867febc72d50fdb26ca44896eff16ecc9ec33791c9b621b171ec01d93cc67ec63f21b392fbf477293cc96d93d99d7f5)
(br 182
(pk 0 0 0x0)
(br 198
(pk 5 17 0x1a66c064f2fad998ca88c7a9d5ec32022ff4eeb21b65aeb5)
(br 113
(pk 6 21 0x36da24426abeaff35a1daa757b092c53d3afdbac316daf63bca478cb36a9abfe3a7e935a84379cb8f3170aeeed7)
(br 159
(pk 7 22 0xc311a3cbed53123dbf1367ba64799e94157d8f39a62bb37ef9b5d99ae6ae9ebae3cee7e31ff55804a53f6269eab68c6defd0fdfe9eefd56652fbe65f87efb052f9a69e6fdf306a624766b518b4df3498043f367467ae6f269b1459e6363a172fc78cf0f506eecb74d9f4660fd990c14b293fb43b4d84673e9cdfe3ba3d56012aeb52b)
(pk 9 41 0xfd4e568b49b0aeed37e97c1bc864f4bc9dec8f2b3ea8760f559ec322b3cfa9ecd61ea0b1dceb56d5c8e9ab1d88663e94ba64317a1d3d1195e7ec35dcaba4e3c2b730993d0bfea879e6ab2fac6a2eb9431ead56fddfaf289923c5615c38f6cdad7d84d562dd7cb7b7e4bf28eff533a1ed90e9e09fd4cafa3218c71f681fb3b791585f309adf11a9156c5469ea6a3cd649dbdb0bf4bec1e755f84c8687279a45e931fff8cca2573e8650e2eb50fc5b030e51ea3579140cfc9366d5cbcb687ebe3361579cfe6124291cacc7bb82a5e7cffc937dc39ec26ab21cd08c64239343c8a03122bbbe6a3612fabeec1c8fdde457ff562436109d6a9eb6556055179b0dfa7fdda4c9e9f4579f88d57349abe173606fc0ccaf9c3bbe5911b0b69165e1519ea1966105c7f57fdb5a9d67695a3cc3b0c58ecbf1beb4e1e8d56991ca9d295d298ab51f4d2ab17a1f04d663b1b5117eae9f53d7d845761709a4c04364f076395abb079887f8e9da8a7aa758ca479ff9ec021f89829b7aadeb507e663c635655d27d612d9a3ea1d85a6394063233b655d561bd96096f8f23ad4032ed71d)))))))
(br 112
(pk 9 26 0xd88e168f1dcbd9abee163bb64e64711cfa40f2c1dcdaa9f90c9e8bc8e2b1cafb1f45a3cd95472a6a9db05f29eb570ba17560bdf70b4380702f94534aeab330113531d97b967ee2aacfb43151028bc26ac789ecc87ef21f3ec2dcb3f4ec8605763b71556558fc99342e523a2c69ac25ff96b58163b349340d3b7dbe535268fd390b28cd8043fba26e10a83f1ea71cb43ab2fb699867cba53486e1c7287ff69313368ccadbaabff388cd4a3623219fe7255e3c9b3e9553572d16137ca9e2485a2c6d1e55d7a0355815d3b09a9d26f90bc7fac3f7fbaebc72d56af05d5e5fc774f474bf1f350e9da6a13a62e68af752609ff90fd61f32612188756a56d0c37afdbbb32a83bb394c1f4d3121be58edc54d41d9c8fc05bf4fb153a520f6e8a983d60a90cc57aef391d5b4a714cb535c54565acfa08cd702a5333d87a154f0466cfc3f5f8df93f69b75a3553cb5551731e580e9efb5586b6b5934d6b4d62efe83e8a4f26cae52e139778ea298e55f04f5e1b87e3)
(br 165
(pk 6 23 0x1cb36e4cd4e87b125b64ccbfbcc467b6d2923a6a677f84df2eae31dfeaaa8921e046d367ed5)
(br 167
(br 102
(pk 7 25 0x599a59e352b4f1d9a3d6f6d2a9c78636fd1fc934331ce446432abacf34793d35ad1702f78d3e340ade15a36ef21f7e1fcbc0762abd4d19a2194aefb1bdd26bae162dd35f322b5a8f046e33cca442b64c6dfeef3f0bae586858ff089a2e0b99b5bc76c5b3f03)
(br 82
(pk 7 23 0x1774dad6d611b77debf526ef61a256a3ba8a16364168961b97363c9be9461b6652ea8bf67d26b6bed84d6fd529e65b5538b8ecb1871e715a8da8bf5bf154f25b124bf9ac021139dfaef394f09ee4fe698479ec7978e5de1f4fa73b1c7937ec23fa9c5b976b2d85511bfbd3bd7f17f2f7e918e4bb0edd)
(pk 9 26 0x288bddf5eaaddefd2fe5bc230978dae8b75142e3dad39cc45c9b6a731b35a8a32c591784d64b8a96e2de3c0211a3de69e88fe5ad7644bc7c49e53cc6d4e7bf88b6a1743f591e798db8ad9a2e4798c9856e40f1ee82338d99ac2aa9a3ea7d75b56a6f77ea48bb7773e00c785d726d5639a232a3bfcbc8f862e4938f26adc230d58ec33e77eb7590f9bf16f490dfd91c87f1b9f18c2db4fcbd14a0a0339bbd86b772d69c46d169f7e625ef5de25da91d6fa2b8464ba6b34f16594e3720bfbf0c2f6fc0bf2c5ed3a208d9e16b44d6685c78ef23b35d13dde5d615c7946aff37e235dc4961619ac5e6c72c67b56fcbb4c9e69391b77d4a2ffd43c06528534c2f28944bd98a846e5889a7ad1cba2ba27c3ca311976689269819a715c7388da623cd12515c07566ad2dd443ee447338f09e5e0ad1116691addce4065fc496e56b50f9bd891e35d2995a64746a014ed2980b73ea4aee33c2335d5187c7)))
(br 159
(pk 7 22 0x6f8d987f3f01b557a5bb1dad19cd3bf16ff0ce7f33dd19f79874a971bf69a95ea6c41fb36ba2b804a4e2d68d87ec52ec1e472dd34bc33c34bb54026b37e37f30153f9dc21b434fa87)
(br 156
(pk 5 20 0x2482a57197e9ad7c5d434d5b1f8bdb47d4ad36ca3caa628b)
(br 173
(pk 6 21 0x1dfaf193c2e9a1b9336955983fd649c082f6d1e752f276f33bcfc0675dd38dc57d0e9731)
(br 177
(pk 9 24 0xe4b6399a8df92ead9d6f96dec0df3b12f1e7b3ba8d6f1c9b3cc33c3cfce5da90eef0e53ed8d38732aeaf46fd0ecc87b4d88d4cc7544fba76a4382b585fdb4321e621505a5e321d6dad4fabd528bf66c7f996f6429416d4bbc637e6c6fcfe798ebc67e19a7afc4fef02c7b8cd2ceafad9519ce1545bacf31f8c8ee8fb6033572d53cbdad5f2de6083b5f01b962f43a1e79badb3441b670fc5ec4792953c469f50e27db2d8dfaea18c7bc9ab31c74ed5c5efd0768700a7a798506cfc3fd65b61ad5457a69b17ea950fad27d18953c7da310a50a09d88ea1dc89f77e30bc7db22fcbed9b655bcc71a799f29cf30fb93a7ae5a189e62a38eda8f9a17cd974cc5f1f9a990cf3639ecea6d3d6a2687d460121b5dcfd9d50fad17eeac774dd1b4b9adf6931971)
(pk 8 34 0x13d9902df88d1f5d7c6d92ad55ad3a805f1aee8136518b5280c665ee7c862fc0de8e9e8bd2f6d3e8aaef6235edc3c35db4f4629a92d9dcf8d80c0aeafa715a8ee478f0922f40ad9acf352ed0a75f69b0a94e69f50fe3c7154ebc61139a6f39611b78f5a753bf552fc771945b8aa755bed3507681ea2aaf27eed759e6391d4e50fbeeb0f4f3609ac223e3bf71f53cdd6751f95cefddc40f52f5f36218be5c81d32ac2f0db07a845ababea9d7d77f5bc8e715a8eee7cd31e3e502dbd5f66717aeecc1f93315d439266eaf83ae429865c978f2fe4097b4cc4932ab36d3880d0ea59ae58aa2ab8c550fb75aaba40c98bb16662ab8d3d4eb6bed6a7a5fcc51e873f)))))))))
(br 146
(br 167
(br 114
(pk 8 24 0x17dab605eee7caad927b6bfd29804af55b0caf0a97498d3bcff670b18756e2a7a934b804150bd5cdaf77f93d356c804153d1ce6b4aed94a6c14d688f4e3054f7960da6a9ea5c35fea5039ddbe99bdd866b6d7cce35f279f9b5c6ff2f9c756efcab9aa4daba7a4a7b8370b81bb3dc72b65d58d445fcf87fcb27aec144a5f42e2dcf8d33519cd6a23068087a0ed05a5c32e4fee1fc0aac065f0fe1602d2b5269e8c9c7f8f)
(pk 9 27 0x1acf738f685d3b1ac17dabed97393c3be1877620128f9611b078f83f5626adfa5c8eab4b2742c6d6f77c790f527ec0fa7a85b9de635bed0b8123ce3ab6d63a5763b7d90c3f76a562d917d7d86fe8f409cbbc6d0b0d205dd96e719fc8607d8f2d3d7e9e66b0a2fc5d3831139acbeda551b8f1dc121547266daee95cbefb42c289331b69da7ac98b28cba944511193864ec2e38c98f2fe1163b331dcf345a76a54ae9777bed5e5e1dd742fb599b0aeb2c54cc78c073334fe8d02e120742cf3251de51b74efd72c2a85a5ca71125c9427648bc0c0704ec901b688ce40eefc77cc6212656133718a99acc7fd22d7c4f4bde37393c13c5a92034b8bed98ebd1cdb0166b7197c5436311b1e3fd1e6d29dd9465fa7a1994ca39745a3c5cbb19c79646dde15af9b8cf30d8584f85879c2c248b623b812e6665539fc31e6735929df7c677b8c5698e87cb8df87737fe2ff5e73ee34bed253f))
(br 159
(pk 8 26 0x4a5382ec1e35f17c4eeba70517b4c02cc156b4f4ab1fc39d623034b9aeef8f17e4c7f3bec129c04b3025281d89aed552894269775b4d8293794b2673d93c471634fbd0f0cb3d9ad85f2f981cda26d77956a3f9958e6c09d76ce7d5138c4f36811a2f8da07a8d500a045d56efa88698a4d16f31c77686206effc87609884402ea139762efd358ce7d3cc3d1289e03fcd0599446a345845beaecd31b5f648cb0e278d18b480f3e9ac07667e4b9888ce2ab0a9ad922fb345aecf3f286cf300acb558ce7d71546933da2d6a2364bfd7e0d2f9ad76e67f8be87810a2fd1095826b04b76196670711be66633110feee139a4154477e0e370e9f43466408512b1e309)
(br 165
(pk 7 26 0x188f4ccdbfac16484e718769dbec77f74f51e3fd7e8f3392cfdf209ceaa703949bb2eb17c9df5f6132a7d361b63b4dfaeab6071bf5f6133974cc32e1c43dd92df2eb10f77c6433397d6ccdb2eae4da2dd58ee526273ee342dec48e6d3575bab653ea3c43bb8b14e7e8b3bcca6751459757d3d6ab59f643ed7fc088655ed5518432cdbfc045f0a71a1dd7cb)
(br 186
(pk 7 29 0x2fc342ded98655f71fce6be1397df31fdee4b6b49e9ddb1f182bf35156aa8f4707e1e33239cd56f3018343e9ac08a35fda61e38ab3e8ce7ea73dc941a127bff9863943dfa09128fdb43fee6c728701f2dde11f769b0d43b5546713353865bec021703b96b52fce6c704ae887fbb1)
(br 204
(pk 6 20 0x332eadbe4d6eb71499631f4fa399fc1f62255d83424714723c366b8e3279b794999c8a5b90c14e601358917587c7e37fe5df2c5b03a7)
(br 90
(pk 4 11 0x12fee129b4398e8efb1579f21bbcc5cb51)
(br 166
(br 114
(pk 8 25 0x2ee0f57d492921a9a9f87f0a67bf3e4d689ac070bfb7dc77312a8d86dc8a4e52dfe7cf159c1b14afa922e717feae3ddf65f8eaf9cdf2a325a5dfeb6259f89834652636149bdf21cd7cab8b326660ed2e9dfb9286c16ecb57caa9acfa2e50e902ba298fc64e6b6ab2aeefad7c5da49371715ad37e138f246f23b19796b561b69d77634ae9ac1703bad2614c34619ce6be0ae7d45f30164761b792e9b02a4e369ad7c140ebbfd00fdf9273de88299cd6fd6ab0b3115cdbe65253ddf92709671b7c4473eb1cc0b06d106851486a8d6f57285fc32b940e0bae6b41436ce3b8b815ac4bb6e49d86a353dad5f2ff7d9982b109)
(br 116
(pk 7 22 0x1a7f4a5efe9d058e94f566662c76d35e84e3f8290d35714ab7ddd81db5f343d6d86c34e49ca7fd2fe13b1d854cc17bd26ac41424171f914751f5bc81d0a6c76d3132c1aa7615f714637f252132ae934d5fea5025fabb558e927a70d9fd7ad30be852ad0c5ff7e4e97)
(pk 9 34 0x231c8b2ba3ac767377ddec11cdb0563854d2bd0d1b69b090e8aad763045cbad25fad69dc528e6a0bdbf94726338f982742d69c7793bbf13013c9ecb35b7682ca3d5ccc461f236d6da1f3d8d6ce53eae3d60aeeb53bfd3074a19834a453fdab35c511f55ca760dbeb03d5df7efdfd857156b32c1da1ea2437ecec1ac5d7556fd1747dd6a507cd88c68358e36a50a53ac60dd58b9fcefc490c9c12e4e5938a4c7aa23ab7f0fad53560a95fa55825571529476f57c1d7df8240b1ca4f4984d9961a5da71cd8782fd638921d08b8a13332797c973f94bad4a1fa255bbf0ba04877615f710f35aecbb150571d4abd0d07aef8daed7a595d07a153b068bb857fd01d8b9fc1de9dfb6a0b857057d15cbffd8fb2ebbe3abe43089adfa7ba88d06e3b0efdfa5dd6539917c8c327f0ad241ac06f49b4d6f6b3dd58b84c643e0ece2ff75db63a1e11055e8368acb28816e5a95fa36f713813bf4348a4339975a6c2551b5e8e8ff4556bb9f419ed39955fe36f74eda61a3f82d16217e74127ff272ed2c465db30eafeefcbb2fd8ec65fa970a8b8befd0b8eb4e763ae9215879036c5f0bde89627076ed6e7d19b13f)))
(pk 8 38 0x11e0aab7baa8175543bf53e975776cbe6558ee594aed60f9fa046ad4e6da58d83ec71e9a9c5d679a1dee814af6c7e4b07d1fb5265fb1d6a2a9d2d5746ade07d74d946715be887e4a0f9fce6ef5f0be2fab88b1d1a2fd25df3492760bf5c9c2a5ba7d129747f51fd89f4e17c3e93408d9746ade9d87a82c367eb56ae012fce6fb4faef3153a385f36470bb5c24c76f91543eb540bbcba3f1a9f4c47f6aefb5390f8ebd12b6cb8a23edaa49ad6a3b85d553682dab9f201715d6bd1fc3e55c5c129321bec5fa7198788f72d5c173fe583f55bb21c1a097594a1c1a92cf35f09c1502da013985cd6478fbbd6a623f6ae7b9bff))))))))
(br 154
(br 167
(pk 9 27 0x3eb5d62099b4e2069c3f7a04cb94709878ca34955806460c424ba3bbadfb459806a7ef1457a4d62aba74a61108f8c9bdfb8a934f7571997556156105bb94ff364836c5c62700c8a8b5dc6dc9daba92eb5aac69e82dd9925bfd81140e6a3cf2b36ab0aee7cd878c1ffd31e927e0a972ecfa2ee6bcad52e978033ba7d6151052399aec732ebba92e364db2893b9a930b8653775c56d55936041724d493fe3365b502eb0a39f3f8f11d8166aefbbb871747ebb09e1e71bf50ebba959213aec5ea573ba8d1e7e55d5645fdada7a154fa0f8516e06d628e9d6d76efd0f5e82b245e5d0080b5dd8ed493584efd4f545ba1f71a18e45904b09872e51aa442b4ab8fb641fb6fb49aedb45964f77a7ac53e91c8f9a9318b0c284763492cb2eb926b6db2dff326a88498609d907d1e95d162ad7ddd96bfa64234fa624d095bd269a83e6c7745cecc15513befd05929efabba4c93a92b6879ad4ac92681bf45ffc6f3dfc66276a9f8efc77e81f13cd0535a8d3b3102d128b0ae944174ceb551347eac676f8c4d1f2e824aad9157bb4f5354980406fb4389)
(pk 9 28 0x3ad12ae5b17611b1f4d7cc23bb45ad5564daf04f1c18aa97d24bbfd0baaafd1dc8e36bb90df6ab7cdd53eb1d774e310a028fb58c9e669bac09d6bb1fb93a6b0abe1c22e3cc8fe2526332243e6b293aba054ebbbbf5ebed8217027899b76408ce243eba2c955ae897cdb4f6d5cca36c2eba24dd318f764ecd9acbfbe57aa30b8ab6aa24626d3a1aac625dcd60a95a6c29f505a05abaee6b0b8505ed86ca22fd4fb2fdf25236b6c2130538bd556bb90c8eaf87e33aada68e605f316fac3d124711aad84864daf2bd1e05773e016aa04fd8e79a4c0c753abe6884c15025be33399583df64572336b21d0c1b72679352a2c3e01e14d57ee82eb65279b64cefb5d91d340398b09154943ccc4e4d875b75844fc5d9b715d7683e143fa70c85549122e2a7d5dadba90e2489ab28cb8a725a5d46fb177c82bd5fa75a52e82f3576891d50ea4fdd61fbec2eea6c5d04487b2d46d6b550f354ce15764f22b125bf48de69da730fdaba25d5c553d7822fd43d5956b55794acbc3c65de13996ed698ac6b2d6f2385c9e0775a94464b4ed4eb6da4543c178dd6044d3f0309))
(br 166
(br 114
(br 152
(pk 8 30 0x2dfc3674ebf71cabe6231259aee76c56ff6d0bfabbfed46fcc4e5ac18b5b35ae3b0b3ae2cfba38bbd5db42e6b7273998ee5da49a7335b687647d498abbbf99dabc6d51b4d6f8dff5a76c1c763bf4be3b34afc9a8e4b7272694fc9764bed9a832e4c5f82b935ccb7d64fc55c69970a38de19602dc9dfa472fa950a61e0fa64e7305ea33d2423c739d841d286f99abcdf46a654f214e6f0dbdb9f2ead8861227b589e09bb176e412df8bf665d8924d61435dc3a52ea48389faa218eacdcd283756ea09b517f5a09dee7bb54756a87d198bb1d92cf742b91f79f416a4baa5f040ba79c8535ab27555b1fb)
(br 127
(pk 9 27 0x9ac24d8a6d2115f7cd3d4ac7218529e6dcf914c69c2fb21be63776278ce2539cde2913cbd641e196430298389bd9d2708e9eb660ead11ce4ffd2ec0bfd86b485308db58e6be4ea67173e8d5845223b994156edf750168ae1baf17f5a6b3f675f55b5c774de49c3f6b56589a8c677cfa89f3b26db1c6bc522235c315c13f70571ab289e2f8573e97328d34aab4536b50a6f9b9fecc24f1349215f335f941f97d9d5e0e1cc1415fadc8670abb660d2d5518ac3d7f9277ebab88be4ae66516ad2e775b5a6fd742b94bbf602d15dd673a8cd6af123b433a7826ca8aee7c3f3e7491241c09af97d23ece904c65aee1e816ec7bd28e59d273551c656b0260e7716fafd102db01f7f057127b7d65be1e80e7e02cd6b7df8efc1c07da17513aa901ede716b456a36fc3f5b7380ffa3dd9cbf5b28b9ce4efc1c71c735bf5996cdca9e4b863dd9cd233cd052ee34a4a35b3e72392171a99d46ea7e714e75e0da4e24fd55ff66b02ddb1)
(br 167
(pk 7 20 0x3570a1bbf6c2551b60a4c2af8be34731490d02c2b91980b6111b575bbb08d2ef991d35611b60a8d7619931e81a725d77a76935f12ed96da4e6235191d8efaffc8e1e97f6d73e1d24f358996b7df60d02d0a69ae2d58dfa188fbf7ee6ad6d75aecd5a34d64f1cf3e9a7e4d30c09d3d2e49c87de7137eb52cbf4360e5d33fb77eeb25)
(pk 9 29 0xe445ab4964f4debec2e7c8e9a396b0eb38e7fd52877a8758573dbfdd4148e69615292dae9bcca4a2357b791cbacceab02f538ac2ba0b39cce69524f6ff7505250970995bcf7a89864fd324e053aaa44fe779ad88740eba13edbec27afdf6ce33b56c9c522d69ac3bf55cdf8459ce2857d8dfb593774dd3f0d8d0dff849815f028e415cfa953757215c3507871428c92702be33fccba2fdb17c1d8f490aa077386fceb92ebbcd63967148ad9dc77e697ebed3c154a1fd25ae555a81ca48454a69d52e814c94fb016b77639da6bb02db5dc7eef622e1ccdf9de26c312adafaed0c9a39ccc9e338db137ec31cfae7e71189a7864e93a24a938e215fac69a27b30ce7bb873725d23a1873fded1ccbaefaf2de278bdb2cf8233a494193b385f8d06dbf898e73f268f43f250fda4252ae1d9de40a14e921e9cd5682e57274d33a9924a4b9c131a8a6ddfb38bd40f4cf5af852422350b39c6a8a60d7db9f125774535299bbe5ca098f486fdbbf7))))
(br 118
(pk 7 18 0x6ec29ddd4a0a9a05bb24e298acccb4531ac7a9a15fb3afc9dfa4c4e0555229829ac27a4a5cfd330a844263a5f35aec8109ad8e8444e297eeee550ecd3f17d6d49056ec0e1393c145fdd4ba6a7d433bf1ca15e291db574d5ee0ed4e85377ec760acbf5159ca6d117cea1d8267e02c3efd05559dfb59347b1200f4a727eab5784a3baafa8ea29be57744b1)
(br 116
(pk 7 30 0x63ad57697ecc1d52c8869ef9b0c72a574ec27779bbf233852aaf927df8babcb097f4fa62660a7369d241e5fd6a15093101639f7e5913c445fda0a1974a1b5e52b955a69dbe41c07b6453157dd7ba9c55aeb057158ece4f566d15ea02aafa9793a97)
(br 110
(pk 8 28 0xa51df87b2606a2632e4e08e4cff13d5cc794c6672619c8287cb5453177dd8071f091a04c530120ebc815eeab0f45f43f1204b0fc89d2b8efc7be38adde5c5d0ddd9d0e46db25c141db939cd38050a976134a2e924bca6f332ef5deb7f63aefda6897c84f6747d20f795ae151dccc048981d4ef9174ee4f453bb77ad8cce8bba5c30fb4cb624859302b414f655d35715fe32ab7b9797272ee9ce5a7265d0fa24263d10b1a49b384df23ab68995d7c29d99ef4aefc754acc1dbbc748ab7f32968c896518e2abca6fb4c26c27c977f76719f5729c5c090b2e5f107b94a67bee84e1b44fbdf71e955e1377e7bd5dfeda32f75587ca55fc5f5e59bf8be2e1fa15c72a5758d6a82d4e62fd513194a133ef75298c677f4e6e854fab62acb84efd43)
(br 98
(pk 8 29 0x455b09196a9cfaa4cea6ceb8eaf21e276ae692dabcd6346bfb32bbda6348695b08ea15615cd224b4d5e2ad7e8d63a9d0f7203d627fd1612b8901ab6efd1097eb4c6d12c79f47597199635ad0c8532198ed02b6bba5715a8c3ed56b0b9391da0b7143d6e8cb57fb53dd8d6db4fa742c8c1eac52b9ae89a5f6bb31914cdd3ec193c2daa367b248d2ae53e9e090d0f376899cd22dc1a02f7d21bfdaa135a907a16c734b574ae5f477c55ba24e659d544d255a321ca2fa3d15e35ac02c63218be9c8c9a694321f34c48e2757c608d616996ef2797f5dc636ae8596ec71b5e0fa69416d3538d6af156a9d0f18c3a5fe1eb752ed362671dbd)
(pk 8 30 0x18e3184c2186b48efa1907b594b37997ec3695c7c3bc48e43e665e4496eb05a6f9930c744653f25734bf54a94ce3771d2532d7543ecdfe8fd6f2fdad51b044936bbf57be77e6f0db8a943612666d5bb4c6773d4ef9541c95d4e3f34bec73b5b6b522218f8156ca77747d9d97918c33f99fe9e5502ebfc312cee61d19a6eb25893b494cdf80b5592dd61f03af239b8f53741b2bb69790f4dd674435dbabfea713a1ced63189db10c076354e1f615d29948da948eb51a72cdfc85751b0ae52d3e094b058499d8491e9adabb74360f454fce2f2721887f246a64728fa3ffb9308d43b0f47e6b93219ca086ca4fa51f71a9af1d82f987afd758e7bf6ebe47e0499bbdf2274ed298e8982a05914d5663bb))))))
(br 98
(pk 6 29 0x1469cad0a6152a83fd406a52fe176ae877d9fc5f430d9dc17858942b9721e5e9e90ee5769ac7048c61aaf)
(br 82
(pk 6 24 0xab39b63f56b544aa8dfadee9125e39973bf074d7d96dc4f7af42ca744958efc4b7472bed6c2f76757fa2535444e7507c57133e8e4aa016d033e64f873f86b0c12ef)
(br 112
(br 174
(br 114
(pk 8 23 0x1f694d1e9a9cf96fe225f52b4863f9196b8050231db68266f0ac12633323e9194b5c68231a15808c9ca0eb10322c6263dd23c4f361718ffcdd7db5700a6a81190d9318d4a5632c331d8845f30193c230939ffb0ae8c695f1cb300e4d3794b5e570682b1b9eabddfa2e508e4d6fe23e958d6131926c211578f41a648b97adafee7e9ded23136097b93c8f619940cf7fb23e2c59c275a3cd20323fcac7674070e9e45f6def3bf0bed4a6500c24232cb331c2c011f66c1231ff3bca999d7863234ad6b9b41a6c5f5ae8f75fba4c4c62038e9b55)
(br 169
(pk 5 12 0x36d1587e6a9c3b5257a3ef723a2dae2b4f468778fa6b2fbfc7f)
(br 106
(pk 8 23 0xfd5781c0dfc96699413db3571c2befd7731d7c3187caf1961577ebba574d1a09d3694c74f6924ae5285529a574faeb19397f1a03890c695cafc70f5354080526b65f82c4d4c62e3562d021f0bb64973b26eb8e9ad311281c03eae117d3572413f7987bf43c62c932a7d94c49b577cbf5029ecae87c1608b1da922a12c1c8fd731a51a49f6945f296929f7557709fecc73152a1e0593d09ddfcd85885afe1a61bbc1cd21143d849bdf74930c0b00b5f3918d3ead8eb266f83652b1d93bbe77cc672c29e97f5244c9a6d1318d6c3e4d1761269d06d2b5cd77dcafcf926d7ff)
(pk 9 37 0x6a1632bbbad02dd22c2e3274d42631c16f74f50f17d2d021f39adeef1d6c85c07bd291c6f8f2946598ee48fd73dd7f274ee988d94b86698fc9c09afa3ffc7bc1642b83e3496e4e134f4540209c2e650f931ae630c94b5d1f4c3d94ed8efdc5ffc986968111e570ffb4938f2687664b0b5d1e6fc0ec35e899672629d85c74d926beeb257a76a877fc0217f648bec9efb0cd52be6795860e010ca7fd5a094fa9bdfed585819343fa044a31805d62fee8ab54ab606bb86b550f37e0581fdbb0b0f5d601416318184efffd0efe4c85897b40c274df3ca1289d3ea3c772944bf2c2c8c53d280d02fd82c4b9d8ca74c732528a49607ba019fc2734024dff394d7392788dba27b36b02b0ba480593d4ae8f23b1eefb0a92c573d1ebf41d8040d772f86bac261f4ed271200c8f22b19a01af2a486bfcd75e09b779f))))
(pk 0 0 0x0))
(br 110
(br 96
(pk 1 0 0x89)
(br 78
(pk 8 27 0xdd7cc0631c7bd28958427ed3f74c42a8f099948a815b724f49e8ecdd94c2530fde7604af8be036ebfc8ed3b0ed771fc1bdd39b0aeefdc9cd7fb0de463b8d9586c7a158efee630ad0ae258cb7f8525f84c2cf75b1a8f3bf7270d11b5c8aef699ca1666be63b0e0441e2726af09e12253101863f729478febbed0c627b92f9d3484fdd1ce1adfc61692b4089e630ee15bdfd02e64990ae2c98d1e234f49e1a522633d28b7f31a6af70f4499592b9f24e8113f74772167466266c9dcc696242d9fec1598f690242cc632c7cdc9899d782bb7cc7fe1c6d874083b550d8ac1312396d1b71d863fa7d2b2a9782f2b0bb5c7f44948ea7a132f9e615b92abfc636d1f3f)
(pk 9 31 0xb7f6ef498c994772cb09156d8685b5c7f03313ecf7c332a8d84773df697cc4ccba3167638493eb4d163b9651eb662c2456197dcc8f52b97f90b331b61ee8075e693dcbeb7964e546af6d6bb742e4f70c4f2fc2c2784b0d29b747f22ad986bf7733f99ae5f4df333a3e61283acb3999c27cfaddc73912c2fff65fb6a169e67639cd4612171d3dc12a72c99ddf1d6bdb1cb1027fc63edaf033498c23056856e432dfac25fdaec77ccbb160713cc5ccd7130a7dce874ee158e8c7ecc64b92f68319580e1272131d0b98b0cd86d9c6961c785663fe529a49becc3ba619601f0c2404e48c6c585ff0b1a612c2655b6b4bf3331af8705c7c1f06997c74fad71fd4a3653c2409da4be6fe31c0f939dfaef3b00edfb866530dff97e247262c33bf5b8957979b42e1f1d553f)))
(br 87
(pk 8 28 0x6d251b115cac859281d2f86c26def3ec4a6333abc62d2ef95ebaff0d8e761974ce174bb16bb995e630f0cec415b1c332b0819c9b40e858699af82566740bf6c78d66c0e6fc790341d9be61b010bbfdae3599994246b39b11c9bf7f98b240e1bf9b5a3998df7ba73eeac7615a9aacb77beccc4aa315e18fb0d7f8cc2984d3c0b9b7f8c6624f3a30c1fbda494853da9e8f354f26b01f5699dcf987ae64a4e1dd30bd643bfa1b2b1876591d88efc3010463407036ba299a4d612c22c824568f17b4cc599ae7cc04c4ef0b8736988f87708d86564b6b8dbfd4a8b392fc49fa8a7d)
(br 118
(pk 8 27 0x1857f72cbecd84d025262a52fc966673728f35a6a47006e4fb1ccd87e975b229d23895d3e24abee9a807a8fbf740d392ef7da31dfb9ad4e41e55c6c4497b9190bfed26bbb747c5544ff812bfc777cdb41aacb5bc5cfd7709c8eb54385f44ac727b8dfccd75e039ac6b66735185866365939a576d610793647f70f8b75520694ba32075b3debcfc3a395635ad383f1277c361b02fdc36aa55a7bed378cc6d1c554489e6c7c6b9b3b8766a8b0dbfc5c46a3f3652ff4796e230e80f686f08c9c83cc6f3986c5e1633b93683f53e42add056ee79b57179a70cc49ad14cd3445d3343bed0b2b5f)
(br 174
(br 114
(pk 9 28 0xeaa3726cf732590d8d2e4d6d3196203988cea877fc5fb3032e66ccdcf89fee1217e36cf863fcd8080231fd863116e4e7c04bea53609b29f318f5a6b59c695d06dcb5998cdee36dfbfcda6b635e1df3d4d4c71e1c9bf0398a3cdbddb44a333137e5d32824e4d37323b7d7cd829311fdc4711a79de4f214dc9b354f77266624f82c36d333048e560965be80d659cb651693617bdbf8d5a37b71d8969736fb88d8edd76f319de66f7c318ff958df9de0df7af8359937fcd869e77c570ebbd6f0bbe6d31b2c9dfe186fe0e1d61c7a29d25ee1938d7cc492cb5c673627d286586dac5e72493bf437f13da5cffd83baa4f030e9b49ebef9994ce931181dfa9bd8233e1eb43a67845f298b01c4f6b4ebbcda461ea5335b11a436bf35b86560113cce77e6ab0c0c351a994c366c93bf5f0701ff4d6130b035cb0cce2b55)
(pk 8 27 0x29201fbdb40c253a52b7e672fd88c40b18a96ee6319fbf09ea496ea585afbfdae0af6aa82f8633a4b0b1381e5abb4ce3b94964c73e8fb2543dccda2b64db05c04c9311f06bbf5dc9f4df9d2a82a4a5f5eb317dfeba0d1bf035b2eb4d7a1f1966b42b01bf692c2ef0399ca486b320b79b5c2b5f18acad905cb87ca4ab860bab663a4a76011298a1f5e0ef52f97f4f45f2b891551e17174ac6329578db9))
(pk 0 0 0x0))))))))))))
(br 127
(br 117
(br 134
(br 125
(pk 6 20 0x3080da79221c3cbf38e5440d7b6cd5d2931b6279622668fe9593b48aa76c87c327e470a85dc62e8d77ea4a24c2afa2a5ea6103a79df57db046fd6bbb)
(pk 9 28 0x20d7dfa5d023369be83578ad4953a4c6f18fd0fc20352b4c81950095f0e614afc86b96e31fba9a49390fa69aff9201f7e10c0d6e649930fea947dbf4daf9a6ba614abfdc65b99d0f4df349753caf51278aed0bee5bf487b4d25d0a9281fc943d0e075bd4515ce70cb69a949e9572c4ae417f68193ed8b509c350e3f31bf0b3064f1be5497cc0ea56b4cf0e5f21d0c3eba4f19317c029f85cb09eecc97e8950e49cf3219d46937d1327966917edafc5f278fb815794e85af8c66d3f03348bf761f8352b26bc8af42c69ec579bda06ca965e6ff0695a18e592fd6157ad4d2bb830e5a6b57fadfc2e2b5f1f17df2a742c5666037f836bcbb3f609a6ee4a82b5f57819487c5f8300cfcd32b87edb44699587d5fcb107b96661f10746ee41a1cb926b56d1791bc61571f02bb692c0672f8a13558e512ebdc6bb95e865f36cae611a57fc9cbff1f8cd7797891cf9930f19c6355eff1878db295d3d1297f681246cab0fc895fb6906be44abf36b338e5da63190b6d0d2fa8ccd5e473f1c6a45667c196b240c1c3cd))
(br 146
(pk 7 21 0x279fc1a92a2b51927de353be43079b1f1a71b13e6835b0bb6407ee01327960d4fb2a258c616cc2fe327f764fa3f27dbb4aad495176f85c4d2aea6c54d6f5da76d5df2a77b91db04b242cfd06035f1f9ff18c9c6358914df894cdd50b5a8c605fa5f3592db217873961dd7ffe0d06d7e54634e0db521aedfaa507cfd821f919ee66c30e252b)
(br 154
(pk 9 31 0x1561388db279ad5f28b37e697cc272dc87a2b5b927ff154961218efe075dd7993fa674082ea32a1fa90fd769da7a57db6074994b8aab4a8ae0ceb4a85d76b694d02b5348ac952e0633bf5c8535ea28155a8dd56c861371b087cd25bd3867da1a56f23e9b2467bb2934588673bf81944a2c654af45a55c62b40a2985db49393cdf90d26e7368fe570dfb194c3bfb0a53f989efd25871d5634ec6dba5279a04c9d6811228b2fd12a3752bcda0ca4fcfdb509bbf257e5c61f18aec3edd15ad89c1d33d3f50cfda79f4a2ba513f70a5321c4ea52dd99169f5b222d3e9fb669c8e7b2fc2e97439f702ff1593ea9c3e41e9d202d4a437ebbf2fa4b8189ea35af27b6aec8693715021f3cd54ddfca6516623a959dba5385c3e4327b4c7749bedba812040cb7951b2dd870a4fe7a4a1032a06e3ab0363f2a4707c27b22fa67255892b56596129ebca3fe0ff1a2d2e3f4fb1212b0a95a602c8e2b6d7f84e973cc065b94f06af7887c1f9edacd)
(br 161
(pk 7 32 0xc7af529981b0ebebe86a5239b10e3e9822b472bbec72eefdde45344da1d94ac9622acc1e3454e1d035e17e1f571570f061f9a77ea56497cdfbbe4319f09d0687ee528d241ab70a92990e2fa1efa1314a4e09ccbca4de734aa4a1f2652b58bf7a499822fb3465b405a1e1ebf58eaf4ed4951a717d272bf1a7d4f51203)
(br 114
(pk 8 25 0xac02611299c4cb0c734dfa276837fc7bed5bf060d159dc5f5229dd1379a6ed45a649ccd35e5392f976bc4f0197e9346a6131b58858194ee513db55e8aed6b9c253bb03471144f72bb22b9591cdab7838bfb268dbe8ea0f0b41b122ba89143a5ad33116eb2906a792ece626ccd65e11acc610c2735bd65fbdd0b0b9997eedb4639bcbbfb15bff0835f66316efc7de16fd4ac77b9f6be6718cbaa25f8c76a5da48afb9446a7d86ed5ad0f5e52fd7d453d92fd1484d463f4de2a61ebca89c26d3199abe68fd20bdae4ec757ad66b7291493999286233fbc2e7148fcb3e9be33e14d58d51a956f750b8c8a9a249a56df7eca2c53b6f2dca8357b9e3)
(pk 9 36 0x2ec5f90bd5cc5e540a9d3e93edbc8e49b095d28a7dc93834aefd348c8687d12a207d84dbef44df59bfc7709a0b190a172cfb457ea57da4c4b2e4fa5126f253944ad9b74d84be172b16ff79713efda38be346d129597de6191ea04dbe506ff9b61652064f49eed727af027da1f28fbf2d90c0aeab191f9df89a2cda342717e243be9e2a632b55ddf21add5f24e1ea2c3e10f6a2c7f9233fea5fec430f97d4a631cd0697c544fea2df1a0fbad384feae5fe0df5a219653b49d46375a9c3d79434fdf309ff6ebda6297bd35709cf7895a86cfa757dd78be17f254ac22fd3a9289431f88ba70dbd137abd6abf829f4c6ec255d8a74f25cd5247788c91516dcac273aeeeb5f05c7a0d433e50cb14fc92743c53f30a8687c12a7b77a835ad2e1ac69f21aa52e4768612cfa51b15251327c601))))))
(br 114
(br 115
(br 146
(pk 8 24 0xdacf8ce3ff199f8674d3d167f4c68136da4869b6ad4615b32ef765decb19d144fff75e136c190b322cd06a371db14bfc34c913f51771b2a47a26e7a7b5b5dc48a5cbf51a05d63f13c178cbbe7ce630b991d760a9e95832eb7d99cfdaad3db8a131b78dfb4a23f9d88e199eca87b9ea5dc7561348d1131dc496996526234b80cc33b459c695cac322271b9a54529dddcc91dccefb099f815ec68e61a39b7fe1b46dfe649be4dbe83b713da5d823f39f5f7)
(br 154
(pk 7 26 0xea0afb34a926b516ea3539e3a349a2ce6d32d5d6563659669dbccec7617a988a9e338aedff927348e52604e315b69f95623ffb6a89f6ab08c169e8dffc9d4fda6a444b346b2a55b6c1856113aed3adb5d8e62c0e6d4ecb7fe8b5bc2b47c919a359a238db6852de3f5295af)
(br 122
(pk 8 25 0xd2b5ab6ba914d664d5e7d4955b246be4d67bed0ca95ad791a8646a6804d7fe0c8deb419ef0b107eece1ee5664ceb51b419adf32621624fba9599fe1937ba12bcfaec699d569da6a1bff5180e56230adad4ad5d344477e9535991736868057735be50b41934ae5c57b903a554906855b2bf24a4f5028e59b588e33af22cec5fff92eab75a5e30563506eb16da7ddfe0dda39888d786934b999140e0abba17a6756d31807e373e726b018052e9a9589)
(br 166
(pk 9 24 0x3af6e10d78604db12612b02b7e7385d446b3482d240bd4c91bf05e954aed568b39d9d4d022be28e741e613efa8fd34c61cf843fa5058d44f7551b57fca4b8a318d614bf7273e6b596ea074d6488d44e4ab9ce41e755dd256c8e347218dd53cc33544bb075befc39cc3658d4481a9fa8bfc3d77eb6b791c9e5fb0c2f3b09f3445348519ed89f927defa38829cc798d4676fcda0764a3551a0ce71590798dedf57f324220b762edc41d2fb37fb4ebd64d31869b6e714bf617549a09d85d60ec9ab2acc2e255c4f5f9cd444fda34c244857f6ea15a55c131a9e7da951835c4a4a942ad8a60dc87138a6d48168d3b5961175be4a2e71c6353ed3c0b6c73a3589235ab2351a4d1b69bf83f7f87ee38bee36d28d9573deac37ecd72a05f493cdea214bf98eda8d5f7921270ae702a0f524d605753188f3446a1467cc7c9b6b79760e191c5cc690edd65fd6ae28c6e48d656bc307e1b6a257531fb3b552a51c70cb6b4e58408fb82a281380b19e6851ccafd9addf472d67531b3)
(pk 7 19 0x4587ae5accfb9b08d6e70395baa8c15fbbad46772bc4c8b5b35c186f7d1ad9283bb13cc641b399926dd7b91d46ea1333e18cefb2fd4846b6ff1dd46eab791c53f6bb8583d1ddd46342c074530cb9ab34b6cceb674194ed)))))
(br 110
(br 134
(pk 8 27 0xbc4ca8be349e64e2e2ad4bf06ed1266472931a1706e18376a7a432b1ab2689ab06898af40caa4c2e32a35bcbf613dad4e2d3f9227fc8921cb8498d5f528db575192734895a69751858ab1b5797c6c18235f86ebd46d717f688ee0dfe520d859f956a33306d798c578d7153d0684ea54f547261410af2632aee251982c33c9c8ed6fe10ba6fa3e84c3d2ae138f21aa31927f7e471ca0f2efd8476c3943175cd82ff1905af3693e247120f6638a1727c0fa47122bbbbf03b25fe477aba89ab98c319273fe3)
(br 154
(pk 6 16 0x56159fbfc375e1323b256ac3f8107f02a4811fc185994f69c79112c0964774aa2d069d2d95b7fabcfbdad3432bc656ae2aac158486533d03729b22658537c2e256ae6143dd)
(br 166
(br 133
(pk 8 30 0x149cc55d9c9d4d7c4657297f0b8ad3c583ebef5d2ad6a2b99849b35189a54a5c9235f70570e91dc8e6a6245777e87367c29b42fb3da8be2e339f8d546a0be0afb9f05fdc133f522faeef984ea23f7e8d022be13238658fd45cfbf4939cd3a992639fb8511d77051fb3070be6649d65bdc1d7534577eb8de02fda547e47122dcabba6f338e2cd94710e2d6af8af55a4b8b09ea4e2e2a5deeab4570505aa7d28be86e5bca2bb9f17d95f36a84e59f0bf66a6245b5fa47251c828951ab6db)
(pk 9 31 0x16a388dbdcc169195753cb6770cb01c9e0cb372a39ad432c796b56fd18360795af12a69d52568bf46cc92967f995e29953189bd95abb1c32daa14671b32bca1b7318d6aa54a918171f8d90e6f34928832df8b15b484373362f86597d0a53d44c63553cf24beb8d3e50c64f5d354280a669fdc203b30cf8cee21b1327534ba0d910dc58bf149dfd96175f4df24e0bf14952e231947d0d01b059b13fb04e242533fb8c15976ac2f7129c62cd5ffc812b4f3ec1a9e32c3ec5d3d063d22c24e24e355f0ba7a2b8eff609eae2fc4834be97eff6b99f94633ec3639ade8b7ba94f6aa8c567e13d48dade17d4894caf751aeff67c53b95bcb57158cca9063b9c7e608c9ee36cc881cbe33ed69c5355bd468318c7dc1fbad5fe18cfdc5af1febeb7b8a0d49b8bee97638acca3210fbf62b49c1bfbf857201fec25c25f2550c48ed))
(pk 7 28 0x1862b119ccc38b4f614085c64e1ebed1ab5c7732a30ee9612c7773ea345a167ef70986a93dbfd5e616b426c725b5c2ef97f9a5eedd3387eba522594a7a041b0b36ab06b0dc41b159fb4ce202d02c3da7b9ee6dba5d950c9459c4a527f87e6774868138cb8276a159862e0c7d8d0e716c12fb1da8db2da64770392ccce2b555abdfe958905))))
(br 155
(br 164
(pk 5 16 0x56d29341666e73ba36ab5162b334bb935fddd636d5cd561ade3673ea61ddf1a7a17)
(br 146
(pk 9 33 0x6d3494b853a48a4b29068b8456abb39b38325f459ca4de52fcba34cd2e4b5d9cd4737a6a348e7ac09ee1a853473a867f7518b92ed8ccb1a034ed357156a470f5e539a0577fe64b0f9f2d813ccb4ec37c691d6a737942e4761ebac068b51a6ae2d104dac476997c672eb50b91da6a1e9cd268171556c1118950b2b2d48e7bdb6b8acba9735b6c186a8496930dd8519c37244511f715845f7a2bb9add73d216ffd5c2cc0fc8398d5f0bf5647652b5fbc2c2b9571cfca88ca5dd6f532392736bb01bf7864c1a6981102eb5fe2869d76fc1be55c5ad46dc5514b8c88cac616aad91acbda052ae0493b54e5d74a39b0dc582c93715e511bac1704fb6d61a30cff84f396960f73ea54e9332e88c1e350ae2787695ae4e117e87a9dac6da27aeada0b609275dbad47ee2aeab6d2533e3)
(br 109
(pk 3 3 0x399bf8d91)
(br 134
(pk 7 25 0x73f6527edc89235b55beb9bbf018d06afd0b2bcad6c092e42e09bf24e391b6aa78435dd4aa34193cddd82ff55ca8c6c8a255dff9c786593ff4c230d9b36e4e7c66fca45dd7959079853d2991686d70bf29e3231ae28d7c2ab23c1a16ff51895a6d215b8c9ed37fcb8562ef930ed)
(br 90
(pk 4 7 0x45c91a8919512e48685bf43d)
(br 88
(pk 3 3 0x65cf991a43)
(br 205
(pk 1 0 0x89)
(br 194
(pk 5 18 0xcfdad526e283b23aac0babba974866b0cd17c81491196df19ee353b)
(pk 9 33 0xdbdc69fef772ea8930c0b1ca18ad0b2be845ee2b1182a8a35579ece605728330c238599d06afb7c73f287a25afc0bfe056b1d42eb88af1afcc648dfeec73ed2d425364572f93e357944ce713d9d0588b1f514c22396b648287373aa39daa88d3e78a3993c4fbb2f22497f229bf21b566f84a26fbb75a25c537ae27916e7d473a306bacac7344b5dd7fc029b27cde9be8113dca8badf2ebee0cff8295fee3d6dc22adcd65b9f75a8865abd46b7deec13df54776f2256d5d06be67cdcdb2dfd6c8a359470d02455f224356af9dd96f248faff63b645bf1cf94d5e942fdbaf176c96456d154bb4daba17667b7f2fe5d512f24339ce49ec1e370946e62f82bbb618d0ca370974e4c36df77143d278e57e1b0f5cc611b026affe1d81a8a6724e4765e5449e55c64e45fc32fdb5fe2b0f50295a73518535c0293c4c93c6a2fe67cfd3bfa749adcfb96fac761984c3378659270e96fa00facace1c89b0cd7ad093858a639985781a50e60aefdeee5ce419482e49c57baed92c10685b6098be356cf70a7bc0b1da7609f148119b502958be83c1335d1a2813735d0299f6fd829e2b32d6f09c93b9f11cadeff6b7f0f53575bf422ab2569e3)))))))))
(br 95
(br 165
(pk 8 28 0x34e3f718c3be990c00fe6ab449acfb73724551219b137915ee117c9abab5c500cc90cce2bdd8c90552a8bfe2b995ece38108afcf809597666d5dad920dc6d97e90da6259b0703fd560be706df87373659fe81b505dff2f26c522fb7c8c97f6c9d83c19ff757d99f292667eda4df7625da9b5bf176cb0d839c6a2cbcb013377671f2c04d96ecbbf76e53f0967e63354960ecca13a929e9792c805a6a2147eb299b55a60e4df6586ed75a1b349b192e999cba9ad0a8301be635e539cdf81d4565995c5518367eb2cca073184656890dec9c70240da8df86fef68df)
(pk 9 31 0x5df1965aaca46b1b2e9ca58df098e6ce4df0aea1b931cf9a49373e325b65475cbb49993846b56b99d44a5b2ea72738b056ca52f297f6caed3c368320c46eafd7331831b98b7c0e5d0766cbe33ed69bf5175307a7a0d6599b578cf2c9cde2be95bca7391bc26f91dd37ba81cf613278eeeb4583b2f272055f0bf37f94ab9ce5d04dcd478c45ea6cbbd70f9e32fe9e0726f0aa2b5399edaeea31a5b64b2970d439f1b556a66236b96465d5b297057f66fdad1bf1260e98279ceac14a4652b8c66db2ea5dc1fb8bf86eacbafd0527a24643f18f044b667b7cbaa2c047582f19bf7cdcf96505a888c8a076ab4c2b93331f805d4ab15fbdd241975fa252fa6f09a8df218fab651251e58fc6c29437cdad5df180ecc6fc56b2fdc5ab66cf8053c2b03b195d2a31b018ae0cf779bc0a71f14be31a5bdd6a666fd65b5c2bd345da5a8fca4f737fedd))
(pk 9 28 0x42fdd917158ed4a1118c643234d12b7f9132ae592a4a1bf1588c1d12a241e37c6aa89fc190cba4334b76038c8511587fa44bdc8e31aec7ea2d690d926c9cad7543213057b9032a3df5688e4c60e0c7aa3f72db46fe419f51283e9b5965f068fdb4be32a20fd47fb96b52aa36f1c80faaca10cd57f80a14cbf807d2f9fe67d1abbf6e572e706351369f8ad6f12b4c141dcb19f7f996d8957cdcf1d5372c7ee3283ea92bb9adfa8d4797cd6f63bbf0fdee1ac7524635d90df26c323f1ddf231a6a1ac1ea4b8c3fc733e1ba23675abe1c81b28a456da4b55dc12597f699ad446c261be1100a7a5d0e435cc6d44fdb281357697cd56513d730d2180d9118c6da41be32cfd718538eece345b6797060075401830df71802e341a29bbfc1596739ac43692e84560eaeb4f2b6da906ff6d2ef2cca22dbdbfaf0bb0df37d6ac1e6379ac07e5974e711ffdc6d6b30d8522370b4f)))))
(br 102
(br 146
(pk 9 32 0x14ff65fc8ed92656a91d6fb05df4ec2fc6a2728599ad842f692bfc496ba299a546c97b93526bb5ee1beb64a9c69d5e35b513f7538d570fc59094ded6490d3b23bfce585ee06c8bc4d6af574251b7c87ac1645e26679ba80d0bb53e4540d92cf6c1528af8d6ac940994e35d78e10ab5deed90b80ca7859e6ea9da6a47ab037db51656817fbe4261f6b8d7c6156bb7ad25bea364f05124b2f09c79271918467e15fb8d085db2eaec81697bb8f6c19c6365272778bad17ae42c59da73088d94b5c71c2d14e333e1393be5bb0d9987912c6ba42cba0a560bbc7036a7eb5486164e8faf92c6d2f1122b501aee4a35ffd9142d86475fe9c732594a8cf63671897680c3501be6777eff25a73935b22c95b1396cba4b046ec24d5b5cf7c27b95837e14cfb0abd0acec81158b8ba2efca1652175ed13e5e6217e20df366722b08f71711bcadff6c7cb3d32e9c6360a4f0ba16ff11b99f3b4c9c31a2db4c37dfe3634464b33295189576f90bbad82da79eae0d6d7eb22c20a9b35a0405f7f15136a19ccbbd4bb6b977f66b39b576d837102b66c91af995)
(br 134
(br 156
(pk 5 12 0x45d7b9b5a5436b7b4564d1f2dc985c7e66c3)
(br 180
(pk 8 27 0x8100e0573378576cb70bb665159ce116160de9df93492c70894a7a926b93256eeff2282b4abe4225b85c99cec2ff5dcd7e2305fe52eb239edaf26132dc19ac6bab5ddc49a327da63bbf7584cd6814aedabd616b992cb0da56b0b1c9ec11942887b42e7b19519a3bfbfc7c9a937956fb04dfbe54e8b1b789149ec27124e05fa3217233c506237f807039542c17249af93d88d05b5483ab7e9148185bfc815e86c2b2a95d062b089c56e4c2b33e10e2144685b56af426f9c119bb3ed2baeeb6efc0b440aa36309c9b2a0d5b6bc35e0d6ada36177fa18ad82ba0f9c4652bad4a446daff40b1ddfb5c26f95e83e939566019f8d6aa679aeefd6d2dd5e32c10501982e28b30915fad50fe499c9e45c2c2ec37f99f5)
(pk 8 31 0x10bda595d9adf2d5d3b7954554c8e73499f6578070b4d7e5829d91c7e938145849c2e9c933f789b368fcc87e9642d6ccd44655fb27b0dbf66b37ea3118ee9a91d1f46c7e53025fa88ceb9f6322e2bdaffc3649cd2d41703814ecefd0c275ddaba16a25613bc323949fb575a99c86eaf951799b46c56456499bc576b69d8c8fdfe931f25454da4daf6b87ccea2eb84268fa8b1d0b75a757850b3b526530671)))
(br 90
(pk 6 21 0x3f7896e4f125ad050acd64b097625677f90c0785ad5d41c7ffae457e73357568cfb1dad329e645a7aecd245e18e22e43322ce81b645)
(br 122
(pk 8 25 0xdd5b9c605bedc41a2abd06ed06fca247ff58f8daefc27156cbac2e9a87c8f8671b398e0d17950173f46b75eee6ff691c55e2b3be695e9c85f8c3d35b4e5782637e45fc5b75acea49b756ff66087add418f81a2efb6172bbf1dfd4add7f97f672bc6e5574151cc57b9e36b7d98eeb77daed97db498e3d07bb42edd3387ed8359939d56d6b48a3aadc05a24c6f6faccd56961a546cce1fc91ad8635f0d37db978ce6637badbeb746cfdc92db4a5616076272bc6b519c7d26f961d397a05a531c625ba71cdf0b769c91c5f3a63047d1f5569319528a8154abdf93abc9252a9d0ae07689da7ba55bb059133b16a4adbe4a8bb6815d17c6dd09da7ab92addfb07c1f34a3e83b42c56ff1955d7dfc0a602cc19530c05b88abed1dfce3d7458446cd)
(br 190
(pk 7 23 0x2bcbb177edadc47edd717a8f252b5a13339795de12ed3c0e450f4db5477d75c86e5428fc7256fa9c282fdc55e73eb6c5dd3a574ed449e895b0d7cb48710a9566751fe181d8137fa2c3b9361b7592157ca2435443d9bc64d1f)
(br 202
(pk 8 25 0x3486754f1c4bda5297ec71dd360dbb87a3adb0d0a55a9d1d82f2d6bb0761eaeea529efea836d652876ddb7c27db0f94f71253acce24ad5f20ad5a15bb054357aa531bdbe85d6af1295b8357704721b2a529af0c24eab575eaace21253df2ff0684d16d5df6a742b8a47041d8f9c1b503b092053074d2a2c2a52fde08bf956dd9771bdd23b2f40a61a24b74c7956ab5c8142a24844bc9cb5dba3d03d2fb873452836ec9e75b6e21e85e2400ec3a542e682e85ade3277fa8c8b762fd99add54bddb28915a0cfc13a6ba99ad9ec8e7b9585d464b04ed5861eb747e893cc7c1a45c2c3eb2d3)
(br 100
(pk 7 20 0x8b2dfcda21b487c2bd47e6707dcb597f1ca951f6347f6fae93c674aed5d5e1575a53518feec154aea4220daad6ada956e87a1f0d0afdcd2db33a94aece383c63490b538e5b42aaf21f5e329654b2c33cd7725)
(pk 9 34 0x2d41af94497e95325fa46b5f768640e08cea43f2515e8b75b9b04bf2927897a84dea387c42a5b9a4afa7128531f0c1a81b66135a1e692f2bb97f1f9154a19f5d38bd49e0daef7792b7b407626dd6490239aede26c6b732b9029e52ff077364761575b09aee7d4157ddbf85d9bf69d6ee110d2baefaeceabba727a06945b433c56e5743c227de12e8543db7cdd13fa94ad27fb90f494a52db93944e940a928b09aeee2bac55a8fa1ebca115ba72fdaba25f295c37045590c9425a5515dc22c9c33ddfe8164a9c3d06cae363cb54fbc2dac3228ce53b4a14c2b7660928571054752940bfd45c50a6a70a637b7d61a543edacc38b5e2c56af076a3715b5fe814338de1e929814f04bc8947fc643ea767985c276aeefd4a0e65be124d85d03e8d7efea32bf93a97248bb509a1b750590faefd9bf83732c4ad5c3d60bdce32eebc4bda2b6e95f029d27e0bf60d8905ff25eea30f5822faeff8c4395c7c3deadabb682fd9dfdda69166fe8fa348916aecdfd348a3e89843ef7ebc9dfa1b0ae4e90ec222efeeee5df1455a3f0f43e02cf37cd398344f91569cd))))))))
(br 134
(pk 8 26 0x1062ca2e0e7d6b93cf6878fdb3d4d93baedfe24fb4e3a2e58acbd368140b3e958d38bd5aad740bfdcb6602f1990724649c18d6485dfe87b6a8b88db3ed1886ea973490606675dc751a473ccce234f724e333da42ffce50f72c6541b88cd58860a720372e68cbf228b96efdb23f4989c860315c4902730e3a7fb158d04eea0e1e8e3e53d8360d12431776837e4036d3f1060e53bcdfef9e59f2a7bbaf07eeae35dd787e013327ed25)
(br 146
(pk 8 30 0x459fa927b0199dd61725b64d3158d74eff07c6ed19bdcd226a30fc2b42c96672aef9adf391242aa49ad059a46f183eca5e80c94e3ab06a1b04a771a89658d55b9681216d677da5ef3e87e0fc0c3f66234595aed6335827bd18e9b1c662ea319a587fcb4faab32b65d4c80791116c4230364b221f72c97f22fc879659ed1193d690191d16effdd77524da9e4b0ba5d9100aece64335827859945fe0be40199813dc1acf8d062571)
(br 122
(pk 8 23 0x19070572dfe6971ade192b41ba8e42957525f29e8d1246342dba9772dc6c4c7602b97d44a1602c495db8dba9771326ee39bab685c56859298298c2a029cc37f63c62c98dda5dcb3a8f992670aebe246ae4b4b59c61b40be38972d3b4bbec86f9112ffeae2692c6172184e97eb0533a16330f1161f448d4bb96e35de68f9f7448ad0685a4c67cca72151ac14c0599cd3071243599318665c89a74d03)
(pk 9 31 0x1d5921eb05aa7269076dd44d15d894caefd26fb28d795bad265f85d2e470fa054600fa87c9e2bff36f199dba01c1bec2b6500712efb49c6cc4bcb1d4b29e84f442afbbb95ea718a24394e40c67d2b99dad3dd3ce59c99c1d77007a672d29d7d116f8cfbcb815fb8385d03ea6f9a5cfa8c3e9764fd80381fbc98655ecb35d4af6d33c3c0772cbac3278926971b692946927fa2aecccfc7190264630ff54fa3f44b586c81b6a252ee36e9ffc8061b5fe1f77f3415072299a5cd7cb89ab014ca21545f69bf92724fa491f9955605af53b55cfbbfe31f735d579449f7493bf9e94ed6bb02b483b1867e8932b69886fee7d92d537eaa666a49acd2bb95c60a68ff8daa3281aad12bb934b8408cb03d31a15693505b6b9f42ddf9a5e51aa2dd1fa5ef446a6579465b5ae817faee1e856e94599d5ac1d9ae1b2b815ef2632b48165df2efc4a897138c357a79a5d3d6987ddfaac4a897c99244f1cd43)))))))
(br 115
(br 126
(br 152
(br 166
(pk 8 22 0xdd3a8ea8c38fe8782a9c2f282fafd9f67e558f94e2e6a456f1d02c3a9295a54491297be5d5b429915563afb34a5334f22528a8fe8790fbb861978a6528a9ada6119915685da157266d915b0fb6bbc2e3b7653a4d0e0a3252f93ecfc3d6087cc3bb34a54d02acc2ad4bbe17fa5702e44670e93309b29fac17b65293ec9a1cfcc155b37f076878664ca797d30ccec53ed6095782c32519fa386c2e6e56756d57a6a34d39d65d82a52db949aec7db5bbf5d8f8534b34ef2b83)
(br 174
(pk 8 32 0x6457afdd60d535334f5ab8bcd301cb9659185e3fb5bac749d7a956fe9ae4e0eca34eb6efd8edd0e582c3d608353308d8ff66d0193e91a2d6d77798a7199eabc1ab05d71e47b93c98d837846433268fd5c17918b91e17e98cd474a82e5cac579b75a4df28b6ea3e1caf1cbfe0dd7944c9e6554708dd663b9763a9c4cda36f96e8ada657d3a7a3bb1d268f0f9b9aba6aeb698ca7a93119c8bf36470987d161736c796e1c8f24bbdfe97638eea3ea3ecda913c3bd483b5965949eae1beb4d0a80c2f13639e784dfbc46eb791c6fd6f179ef78f536db1d09ed96871b87ad5edfd828b95d516d57891df29375a6c79b599c9d26524d9a43d43a1fa70b)
(br 167
(pk 6 28 0xc8a5d46de45215d2ac2b6c758c2e52cf405a5f10cc292b45e2c7611ccd43e9d7706a0117bcc799b0c99c9aacaa29d5e65772dd0f77e15008bd56b71e82cfbd5c1ea3a1c6ed3)
(br 165
(pk 8 35 0xb547badaba76c88060198ec3b0a0770f228ea8864f54c55edccea4a8b0a14dde450081bedcfed2fe8b03b3270e57b29238f6ab6d00fab3e83515abadc9e3cab9ac38daa30e8f69bbe87b574d42a5e6dc157bdd1182a6b7e5615aa2ca477f1d02d2892a2647963c5bfed6fc488ddf6dd1aeade7d48ff901dff579bdfc7f538063eda94d2b52911b90a56fcd687056928b1bb748ed913d9cf506b6fce59152f5a72afec873d925f255dd66c1ee3fae08ab8fb7c6d36aaca98c9e67b396094f5133ed1f4655)
(pk 9 39 0x3e17b220343a946dd6b5499492ff746d5d3b16c2f1ba8bbf8375a2ce74c8bc20abbfb48905d2bec7bde5e2179b0dbcc3e359f7076a47ea0915b69a56b078beed5dcabac64749a2cb7d6df9b59914d31bca9a679864ff63f8d84d26758f4d34acb37e674e6d7534e16694d2291d267991b043acb8d9edabacb5bd2aeb5dd16c1f0b4b274ad2fcd4c8a9da9c3ec111ad51e2ef93082eb7e3a1b453dbbf33370f965ea7d52e1360f23adb0447ba3aed35a9d82234a91d6ccdf27deeaed3526459f4179da7b1b529e69e9afa90f84ba43d27def9758447f5da6aeec1e47229ca9c3f560542815cf6df8047f34a534d06a59524e576231cb3d5bc26efda6a54164728e7d6ae9d80c17f960b7506b56450e3baa8f2ed291ceb26da3099b63c82cdd35615cbf788d87cf36ae9db04d3932176a95ac1e55949ed1c8abb9a54e9bfe0cde7b583df24769a4d2e36c88eeb6a361757f99)))))
(br 122
(br 154
(pk 7 27 0xb895a721f562b1dd8e872adace6170a957f233a3da95ce78c3d09a2c028f3fef5df391b2aa1d0f6dcaccee2a9d1693099b624aff92be545ab31725c556757bfd131e5a86cebbcaa95ce4bfa978c36ab15fdf59fee35238ebe0c05cee7fb3a2c3d332cfa919c496bb535e317a7a01479b864f9368b7da0ce65217dd)
(pk 9 28 0x29b6f58237ffe5ef7e5d5b391902c3bbc2fd42c9546dab46daef99ca5237535a0c670a370dc7a33c382e53a766e6b339cdd506e74cbd4d7f8dc3d43d760a8739118ea92d5f219a74991c0a2e82dfe94ca7671ac14dcdb2a710e7a8a8a42e3d1274bcd029fe57822ad150e4acda52f5d66fa2eb585b329cd6a329dec14eb160772a6deb2960ceb1eb04a6bc957f869a6da937fcac5e230993dda6f214d6cc474ec46df9aace9a9a72e7fb4d2eaa119b2f42bd37f88d6a360149d5823e0da96bb5857215c64d636eff8c0a0a975f6eb09a7a2fdbd4daeaa45188e9e0c7c1f3e5059b96bd52e9a671162caa951145ce616e14d81535c447752306f6b0b216715238badb36b65ba956f5be052b2389175b7d105bab8a6733fe55ce29afb6aef9519cd823daa88ca6bd07ba4f52eda5224957609a5567353aed0e6b2a8d9826b25c2f18cc14a526671baed0e6b008dfd84cdbf233713bf8780e24338ab89395351b805a627b56aa23a24dbe5d40eea996a55c10dcbd264d4d72a15991f418ee712952abd0b8f))
(br 117
(br 159
(pk 7 19 0x17abb778ebfc52cc5617293a6b48a56946371d38d9a7affbb86fd4cbbf58b3e6d2a8b498ac8c87a4de62de6cd69abd293a687a9576f29864cb2618b2ee7d15999f867b6dc3b04742e95d2ef287484dde4a66b52a6bbc03a6ff018d7d4eff53119e6b6ebab)
(br 163
(pk 7 18 0x1cb1375c0d7bbc26fb6129635ea75150f4af798b7033e96cea5fd8f467e2f67d934a96ce5a06d4ac5a82a6f4623758adde591f9dc37523ad3ad929f78e8552bb4878d661eb7a5ecb8bcf7cdf6ec05a531fd344920f1f)
(br 167
(pk 8 21 0xff03730eef812f4d903b4879a154b954819f42e4b86605e627d819305f6ed29a89a6afef58c7a9f5ed3ec54d3174fa6149abc6d2e877dcd30db17fbd3f0d6199b024d1527b04bc8fe87a89774e79af6d497408fce729454d4e814dc2453eb5ea53664b9c58753bed6abd2f27990fa5ab294cd56b569a2497bd4d25de6afbb92653a050f6a5be2c8b2320f20493ab952067d289f8ccab9f768eb67ea61fa5d0e3d21d26a4b09366f9ac87bb1fd6ddea75ea1e9d99e30a31fcfaefc775ebfc67e6a1e739e6d6a8bbc9e8046e8173ea522c3db5279b4911affc32b7fc4815536bd8e4d96b8251b6aed3ea2c6d0f3fc2333977a885e54a24ae13bcceb871b61cfc73bbffd4a28cacd2d56f5b9f6bf9627d356af53e80549c29b774ab5adaeb5da1e3272ef511f)
(br 175
(pk 8 24 0xefb9655b38aa7709aeca4e355f58b75185497e3ff147cb8938c83ca5124624a544ae28c0cef2d357a21e8f8ce3b7c027999bf9f856bc9e8dc7739caa618fa87a552eea79a8d28e352cfa97b58d4f6231cbe3194b9541be8c66bf27d6b2d5023fa956e5175132956a6e1bcf49f5cb596e357a95356f8c88c26667e013961cbebe34b8fe0340f552752ae5ffc52b558d87d596234f65495798bd5d84d35deb1a5dd7cb3b864d7134e397d56ab2d3ea95c695256acf944bcab5197d919e62e7509bf84d83c8ab6f92fda62320f551b8ca543feb1f)
(pk 8 27 0x895e86669497ae70bedda1e528a8076d84771effd4a01e59854854931e8e51568aa1d9cbf94a88f0e9e86e24bd17759e7562929fca367999dd6891ffd8159b443ea3a73cd058fd0f2aeb694c33456f278352928f7c8a72dc97a06d6892a51fc3f871bf51008926b52a1defa8b73bfa674eb3972a63ba894e9dcece2adcea5171ec749375a6eb965533e12547f511f1efe953a9dd49d6db3374e5769abbfa94d997d8913aeacbf3ad48cffe715e6d5a19d4aefc5f50f7cb1d4ae1e80cf3a73ae24198b810ce6f0fa01b976ca2e5a3916439b3f0d9c5674094dbe3cc739b950c86fa9e6695dca5e315af)))))
(br 112
(pk 9 26 0xa31be138ad505acb75916a59a1b4d149fc791eb538b7704a53ec8fc28d6699dd640b886f0e1b953212a663df6612b49c49033b0dc654e479fff82fefcb541b6e123d9cbbfdb753b453124647c33f2d34d60153b743eff21e5efb228162699f961f7c9340dc9daba7a72d553b19e1ce20fff8f9e5f5d58ffe5a683f26f96e8fc8a328e6d0355bc8e2f159667d2fe43f58ebfdaa671dc8f11a1d0716178581529577d6aee9729c9a454ced628e9577a48d28787d4905339754d821639be943eefc535e8523e8a2fe9e49db19dab0f8405a5330cd09dde3bc61f86e73eff3f4eddf7d84edf4daacda26a716d9c5647810fc0b0fdbb3421f0a1ede5bea7dfb09dde94d357a451d77d6f8c4399891c74613528447141bcbfdace2ff34493923b7961399c6a51675c7a0ca31b73e0323a69f86cac8975b6ff9ff6c01bfccbadf61339954cfbbcbaf)
(br 97
(br 185
(pk 2 1 0x374d)
(br 163
(pk 4 7 0x14e1f43ad8dc7e8f75)
(br 215
(pk 7 25 0x3ec8c54ce74eb7d6cad46c2677f80d3579426f9009645bd988c268b22bcaa7ac151a6a03612dc9d8921500faefdaba7a5bcd759c744ce64416060af951b04d8b78f27aa70ac5d846d0e9a72e1e1533bacfce3550235b9656c7e57ba0b8fd1e47d596fa723e8856aa5933cb86eff55f5)
(pk 9 32 0x4399b1ce601e58ce89556f076366b28c3ffa5740a4d169502a8b1b9da1ca71fc9bfe689567f62fe8a6811534a99adc53cd231cb37408d88ce63f4de317dfe696f1e1f2b338150fa4c46015be033cd346ed51e134deb61bb5ee30fff593cee69e66fc67379133d2b2defac721cdf9b0dc793b2332670a1971a056f22564b59ebecf37c9267e05dd23e2c9daa96f47d391e6c2de3dc62a667ab9739643f18287d2e951fb742266f9ce6a9c3e33799ac7e3fa1e4da2010ccb9bf4de19ff2deab9ff565639d56aa15816dff64d1fd1615c799dbaf94d5446c8c5c8f7180bc68723c0bbccd2b07b5e05a4a1e35a681bd4df384ff718ca0b1fbed5fd438fec816eabdab42e6b6aea2717ad16f147a56d5cb214d5f34e6199e959fee3499cc6c26677db0a53215c2b879fba88f429bfd0f71bac87a2569aabc3f36ea6e40bacf34bbaa3dcbab02a5d351b610cc790fab5798f35d69c8ff53a5))))
(br 167
(br 87
(pk 9 26 0x85cb9843a42e3fe334e6f9e613ee985a278f2c452f0fe95fe0f85f37d6a572aee892dd26fb77c8aba4fb6cbd05610fe95fe17399e6719a6657772df67b0f9e7e28aeda05b669a2a6f9a2282c3e9a7d1f8440673e738b82f44d346bb49f7793cce387bbf02e10b7972f2882f88d30a3e07e5d3d3cdbae3bd12e3e3f44bec5e711b3cc7a69db14ad30ad661c2c8c3c57fd372d128720514231742c6cbd3f3cdfeefc5ae987dff440bf65a97935456a891b268fbfd0ef11fe1117be4db61165ce74a93c5ebb822d6f4f32dc1505694d381f51512efcd61f4532f2c330f898574e5b7eb64d87396895b35bacf30fa1e533081a1f565a94eae51dcd69bc6d12eb1f879d10fa249a14cad8321506363baad6e3bf9a5d2df6a1c5e85c7805937c7924817fa248e55b4cb7fa0405cd42cbb92f378c1fdd25317d293689d70e0fa553eb6a953b7fbcce34d21e887d7a64bd2691ed4b77fbad4900a1d1e2f0bd47b597279b48a53b5acf93e8f2ca2a725e4c522510ed120f514971f278bdfe7e24b3)
(pk 6 18 0x3fcb706bdf92bd7a7d019fad4058cf82d109fbc152e13a0526bd5b55a24c80b1e3e194487e7652a5c8c2e11aae1652a8f185d5eaddde72d156f4c11adddfa1649))
(pk 6 14 0x293a689293738e163f216057df19e61f44aaf69c64673ea5511f9a76d54e58921f9519d0b197153b07c78fd0b093b49309c5fa617d294ae24bb58678942dc61422bd1b4936dbf)))))))
(br 114
(br 122
(br 166
(pk 9 35 0x6d95456dd568b37e3c8d39b25bc95ee72fe3ae9efa1e852357e23541907aace234d38e039cea329c31a6da74b962546b59d61e8c682dcb3308eb42fed2974e977ea5416113303b0dcb6701eec1a2fe2231a8c57de0d5de927b8351637feea3af17966073a0b8374d92efcd25518c56a35b7f91e7657a8c2b4560f5b721ad98e772470441c736cda02d9cda4619e9c2cdb763991ae9cd06c47bc3657d1a16e285d3a7246bea37d34bdfc8a1b135b12bb75505fb8af1118da749f90235ec704599ca68cfbc116fd490abf305aa9a95a63e6bd857215dfe2b0ba9535715d6f75df25271499babddaac936e9836ee4524e6b0f514dbae28c6970a08a94332fe9ba631a5514e724ea49ac34d59a6d792bb1ac939d1ac56e5de6d399ac63b60166b118506feb60d5167361a0b01645717aeae07aab6d714db570de0ad53549956e66609a91eee72b14cb98ed5eabeb2359a24e7176f589)
(pk 9 36 0x6739cd8354d4e6230e6f7f2c83537e232a89b0c8a9dbed8ed5f4f29bbd8d7f2191b9b6dd6aa54a8d27a95322446e4a898e38ec719dbed6a591a4711aad356dedf2acaa133b94a0caf0dfdd445ba46e245773888d57b4eb0b333a8ea653b23e1682c4635561393116655e7139baca68c3237fe2dc7bff040cb3624446b6c306c5aad47341edf2a33652678a0d973052a2e0dad374be56c4d26455292741609fec140df90308a5d343dbec8bea6d3d15e6e340ae6d9a4dffe972551c4df2b53115fe4892b67c6dafb61dc6cbf1227b6d068539d92663ae27fc7849dc43d6dcce73bece6dd4a8ec166577f71c9c22b61b7312a691101807b76b403ef1170c8b5d3a661a5477c94b8d3d634f7bb39f6b25757136dabd3d51ad5d71e1dffcc80b39fdd0542cac09c7c4865b5cf99c28ccbe4d9b856e675fda694a0d1244c7f2c63))
(br 152
(pk 9 31 0x6e35f5d5cebf62f69a76c109a14d26bb7bb75299a45685a7a030d0d96f9b9f69e85fb8efe137fbad5e2bcdc8eb685dd8d7186dacccb793c8cb7e8c7b95cbba85c0de1f70ba8c9c8eb797e3aa45da91e803fb699d6aa29c2331a16f972fecb09b93a7a53ee371a4ccc3f7c628d7f7a9b9f0f5357dadf5bc76bc4577787f452ce1019b1adf65781f5da7e950a5a4bab548a93239b68b4cd7c6110d57850e4b7f69b71cfe6976b785c64e0d42dd6a3290b9ba68374dd4f6a295f91dfb0a6a72a546af4ec26dd5169bacab9a456554a60308a6a7a1b060eb2b458d4ba4df23ab7836166d52ea9aa2e53694999cade97231b9f8bf9a0a952af1e011f669edea55c2e9e805f2034d4786da8c2165b5be70ddbbd6c8e3591d9a761bd79dfd4dba7c694ceffad3402f747a7a030dab)
(br 117
(br 146
(pk 6 26 0x753db24dc6dad2b2a964f6a37fa047eea134bbac7b6729f70098e03830ac8cf74f2af7d42ccc00f96e29b1587a136faa540fabb91592fb4dfc2390ff09ef8e4f4a77693)
(br 154
(pk 8 23 0x8b1dcbf15a8b266f9b86eb791cbf753f0d8f42b1fff87e83cea260df4e052a5ab8bd641a90b9854977e9a2fa95da35dda532547731d9cdbd4d6f584d98eb5bcfdb56a7fee99c26e37c94644b6994584ea48a2567e1bee9b7ace31ffc9fed72905a39b0fccf83feb8306ef6dbd4a6bc51377fb04d228df6da6e7e0e7ff37e3324cf7493810df5a6d170a987a3b84ed48da8748a6d67b79486fac260bf791dbf)
(pk 9 31 0xdbee85b74da4d7cbd61d2b2d02ff0b88ddf769749a3525dce578dbac59468e1bdbe2be531a5dfd6616b58e720773a356999958bbdacedf415e1369bb1d3c518193cce9769999d3edb5490220baf6d35959d6cc46971a13288eb0b0fa11a94de15b330f796fdbe167e7d9497eb7cf62fe743fda1e8da7e7711d57161fe4cf704eee766d94c3fc13bcae0d2a36f5a3504dd62a7491a9958762c323d0766fb0ceca4a0e54da7587b461a53cfce5066de4e09d586856da532bee4a9bf1adca949e49dc52281dde66effecd68e9ad0794ad304ecdeec3262786172e489cbfb728e81c5f49e69c718e2767229ac5ddac26a4bbd1ae1bbe30dc42db53c695fb1cf6a37948fee41e1963b846332a0d1fa8d5f061f8e654ac528961518d803eed1fa3b0d293679736f14139d89f29cd)))
(br 112
(br 146
(pk 7 23 0x19c71d7c5a54371e52796930226557ee357e3eb0c8a4b93fbfd850d34908c08ce42cfd058189db08e8193d298c9cb8ddfdf83737fe9bd6f1e4ce9dbbc9e455dffdf6555188ce67f9b31e2c138300836ce7ef94d4573d)
(pk 9 31 0x1bf18aa718e264aa0ece6f909b8af2b76bc7ed54ab7d1d61a4c26f906f60f1a67812bd48ee82c524671a3b062c470df58f16471977bd88d6ce61bb91f9aa82cad029575f18367a71fcfb8a46e2b13c82dcc3d08d4834df8c8e3d87e47d65e5c56ea06166145da9c675b995ea4229e8a5e3159ed8ede5098056aeb1b064a80bf6ab759c70b5dd3d12bc7f3ee9a91dbca0171768c2c78b75a1639a52960b2178201b39df298471c75c56ae9373e3f03aeefb61915920d22df75a5260b77e08d588f4a1cd248ad6bbf73eab08b38f21cd28adbe82bec4df8eb78ad6b1abbf31c659f356272deaf2304e1119e953c9510facedf4e5af8cd90b02a04c2723488c6a6a92208d2493bb8d5c2a280beed5ae7c226919f1390b3a46af7ab0fd56321989eb0ef7e09b58150befe34a746719b4146e71f7158b8ef1f9b578680b33a16177bff80223e959166ae498584c85fb90beb1a06c2c375e09ed31cac8ec8b09db24d35238dcbf84ca70f9385c010af9f326388f4ace1ba37fc7864ff1bb5749b04dbe403554aa0c0a566aa3865570de2c8f817d83fc1e7c1b997dee91aa2d86cb23d17466d15d595eab40aeef91b9776b0560bec2fc7cb))
(br 97
(pk 9 29 0x3f8ea6e1a1711abd2e52361b4488c1bc3c61a954458d7fb9f55bad4512f90ba5c46360d7cbee579d15e15ff614df8dfe557940aff77aad16234b846e92938f0a6a8d186755227ac791e027304f2a6b06f46897d8352ff9640b8ed40d7340bad2e9e81af529478ea54778328dc6c1e3bb88e91563499645f91b741b16c740be45f9b85ca4e3731c65c3795f735ad4a3e582f1f6f84f0bbecb2e351abdba550dcd91e7383f72900b966b3f0f727bacbf2cbfc8ecfd5ee2b9a0b13ed80f26450fcbefe9ee2cd03de3196278080b06a251e1775a047f1b4d95064c7735449fb57253eb09dc549ad5ba4ef8ce7eace28161f9bb7dfe69498139f348d392d6b0a4d5603cb04fc22777e660110a7c74a40fb1a907a5c5d3ee06a4bafecba43402da6a5e33dfac7ba69251502934b8047f478528bfc152ae36b2b)
(pk 9 25 0x2bac34229749937c33cb3593d2a370bb6883e8d844cf8c045cecd07895e323015d737ebc44f2e3ce36d4761b8077441f02279cb49a3c6cc9a5d647675d780db4fca20508aadad1be592a6b55b9669454d6e552ca608b96b6dca5fcd6fb01829a5ada48e366d364e18df8923f6ad4a6a29bd67c5ea5185ca0a3a2fae7c4ea2049d58d5777c81609e94af94c2488e48e3518aee7c05b93a921122b9d4b9c6abaaf7287405a8eb4e328d10dc9c338c1d566ade7c5e719d28ebc47ff3cb3787e55c6b0b0e92ace373ea2232caadfe471bfd52af93b9452817ad3c8e3474ba2c2e2339a0d1eda7393d37bfd5ebf8793248f6fc44742278eadf632075152a4e59f52c1ad8bd2b85fc44fc3f94c94c7f9d4d9c05e3c219d4428a27e5e572b9f4a8e93c93892d223583518447e6937dc20b34114484e8f4b8fd861fb38e929a787e497dbadd5ad6117b313c959a1109df608e1ba8e892125c6fb4d17d448666f84e143f2f4500b6b56d8512cea624aac0628f8da4c27e3278c4e6646a6a7349545d3f7))))))
(br 117
(br 122
(pk 9 31 0x25c38d92bf6aee2948929ebca319ba16f71ad6aaa68fa139e5b7b477eddf43a6b193b9b44c325501ea368fe6654ea3aef0ba16c13364af53b09ae94d7c87fec6b22f8d069509e924a959a5d6794afefb9f4a622abc4f2aeb325a43ebd11995a833f2a2a6cdbe8067426ab2a80a7d413a55355ebdbb8348f876efcaad5e91c2a9383718560a8a9d7883c27661bb278ca41f8325320c4e69132536484e690afc8d3ea065b4df5a91b58cddeaa62fa3a0181c743f3d0a94a27a49a6694a8acdf99abc1ba532a4af5f2e3c138e1614a0665d694c5f43e450a94b7adf426e3526e907c072e342fe73e642ed655c33f636bd7187d3b77b8a476fa35c1ee835f947c5639d2a366fcc9691fcc9339a78c156b04fa8cfac6b4a677da751a3a9af694a5534575e43e9207606978909277e67663ba55c9cab9adf6c109a5337e9bcb)
(br 118
(pk 8 33 0x1ac746cf3a79723a1637d34a772fee53cf42632014a8ddbb44009453c6bc2566fcb21340b9d4a6723be534b2f75dcf35384d02cc2727b265fdfe1937369ad492fbe9b4e87c2bdd2687cd213aa8cdf21b6b649a54ef73ee680429231b8adbaff40b040cdab28b858da067bcd6fb3e8db34d63a6d03833f184740e2556289f8ed781f07c97e3a48a947bf056768355bdc6b0663ed62a05340faf76faef8fd3bc2055ac6c67db9514ab07390ef78d627b2b91acbaacea2c6fd7e1d35e3b77e7be139c02dd0553c0c675de5320f054f703a507c3bd2b7d46a52b9c060fc5907a53879472435c7d0faae24619bd6f39c640335a8a243eaf00eaf691c2b3e8930f8aa2483d0a6c91940bdd9d4c4fa83e834a8eb242af942ee9)
(br 146
(pk 8 29 0x6720b03e58f516833f2aa5dd61511867dcf7954fab56fb44027c9e5bdc0fa87ff61f8095e325215a967af90ff087ffeb5bb07f77025113147961349bad06f94fa52815ab1dbbf55bef8cb60980f2468030688d689ffb8e7a49fbfa8c3cb719e9c6feec03efcdcf766df526745b329f554c2a513dcdc6babec1a46addf8f9cb0fe0cbf1d20f71a2d29806dfaac4666a521fc53965643da41f1a9304f2abbbd14fd4cd26695d8bb3fc30b)
(br 112
(pk 7 23 0x112daf703e5b6bafca7e8a66fc3f94c94e929bedf426b50d11916dd18ca4fd027b5a8c85ddfbdd4ebbcda51ee277f804a5d67b1b5abe513266b04f56046bbbbf7bfacfadfc26ff5a915f227296bf8c3bfa6af50f0a9adc78452b0bbe9bedf42632b555b9f71cd95c3e69)
(br 104
(pk 7 27 0x2243757adbac2f299d65623bd37da6a2653253f93cc268b15b8df6d5d3a4273aa0fe296b821b5a9e6eb4097f60a769a139a4575609f08276604e6960a681d283f0345ad55653061fc0fa51448ff2ca39bef74f50b0d)
(pk 9 34 0x6fa33852d3abc0c45e9947b4fc1240c7eb185cda7480fed89efd7ab59a1f83aee0cedea1f907d61e1fb7e6d01a0f09b59f2c02a483f14f47b49a5629f6c495f4937e296d525869494d994b0fe588dee29f8caa0d563459ec2e9dbfd6aeb3ccb2c7d822323b7465120fb965601970ffad10062b11b9f349797ba577daee9724e1589525d46587bbec2e5e585777194a274a959ed1a9b60c193f2ab75c6c17dcb957295a88d6ee937d8f87ecc67df9b6246d89ab9a41f543d3c5e8efeab29e89171f5f6efd6ae329c0dfe649d9b6e9e651950b93b892d47ca393105c4a557a79ad4271deac3bf166946efcb00db7dc2bf967e2a673aacc6f348c69575806941de533961107d5bea7d8a944bda58794f493718768b7cb5abbc0fe4950cb4ed1f4635dd563277952b852a7f184ff7332b6fa31a7a1e65649538c85d7aaffb1c627daa2693ec4df21f368ae5d12346fbc65e4d29f514cf34aaac1faac26356a8a67bed4edc577a8cd3f622ecb1bbfd02a74a6070b0498a674ef6b))))))
(br 105
(br 122
(pk 9 32 0x25d06951ba4c7f7ca1619f1a3e9c6858058aa762298558edba036bf92a6a4a4d1abad82137b828c8e46fdce33b30500d27778d66746b6c493febc5d1f07e92c93f9ee01ff94eaf36675d2eb2dd561343ccc3e9a89c3fc78bc1fd0b02d0624baea9f53255e19f8df60def285d26648f97bd4d513b5993ee0cdd8eff1a9c62a348538e167f854bc6b77f49067dcd63952606199711e03016e3efc44853358bd7acc8f0fa54aa697ca5c13991dce285b8f0475134aee7d76bd5f7f7efe3209c1399c949a9d770896c7dc60534bd531a2bdadf6b5751a6554ccd4975a8deebbadb32c5f43d1253b60a4d06976e9ffc62f098fe8598dcb1c4ff07fea7771f3e63adcc76738ebc3c4e70b8d8fbdd2babe8ee531e3f844cd2a5523ebd353ddd78c371ea7a478d9992401c799dc72e1bf2decab0d84d54c15e3ea2fa24a7a1b0a8d3c57d80fac157ff8f1f022e75bd2a13adf47b338dcb9a95e7963dd469c61f1716ff921e8ee0570d1785c06e3f7da338c18f13a76037d9ccb2937c8da3fee3f83e6e35f19c6e20fcb88fea33f1d7db89)
(pk 9 39 0x12215972fc6fb40ca582597c8da6a79954269be93274b9f49b4c8781bfba8d38ecc673dad3a225d9fbf1a44c12beda6033191dcb964a46e5fed7514663af7ca2dfe731b00a4e925e3febf1c0d25e37b65c72a575e8d38eefa4c44dabc82f292785d2e3b98f741cb5e64178934dd5fe931f23e0cfc10f4485155783b608fcbcf553bec18c3d60857d9798a61bfaaddf8957ac97c9a423c60fd466624b257a935aaac654f8e270280c7ee477d7a725e51ec739b9f7784c07d55e9e9a55671c4bbf7c8fdac73254a71ac29b9d768025e5dfe7ad30f7b4950fbfe3e245c03fb129b4fcb6b2051bbbe9512a4d16366a6c15aa3d4a0d56afe5831b698e22010f9550673449784e7251bd538d9ac2eab753d979191ce48d1bf022038b12b6a8ca464858b8d9cbff0beee47c49f81a7e3e4ae632278c67a738daeec5dfba5c2681719e6250391a91e858a768184e97513f69b57307a94598272fe1134b95e8719fbfc268f4169d2675dd77eec701a1792fb0fce47c87b8c27f902df244f8eaa65e4d2bb9ed1e9bea2b542d4e3433a1e1f7dfbb8c38f1da7ee66a71a5ba16141bfba6af941a16a25e39931fee9))
(br 122
(pk 9 32 0x1971ffa7af900ed7fc66e0d47f4bb0432c6b01119546bdd3fd5e0145b884cd38309d0b377ec94fca19f4dcc714b8ce7ff70cf68f9de0a07553076970fa4d0f1dd3509b05923738a165509e3c5fd40af19c55e9eadfdf631bdc2775a6ddc190ce9a0c4e9d264cb275ddbca1609f9f7c82b321f229ca9336f7e7205371873e025be9b8c488c6bbbbe69838cee48a6f2d371850a831990304f0b6b115c15ac05d241f052f05ed31f22a6a3518d2b80ce53b7d82a14d54c0a6f9ccb073d4036385f25a6140a69af971e0832037cb8cce8bc9ba52e3434ce5ad0a91467e7c0669b58289d2e0f8baeea4b8d8e8583e5bbbe02fbf0eff34015d25e34496eb484189c9ed78bc140a6319df816c15dd490c6060ffb8d4ec322edd5d285b8eedcb1cc340566eaef015e7a070198e8a756731dd4699367f6855b8bb5997e0309c029dbedd6ff608b855dedb4aa2afee0d40e7157be63cbb931ee3f2e199ea6143d118fb04a738f07dc41f2b95726719fd3b01bec20f1f9757959d6a709caf1ac7371ac55eb353be07393388d4e971ca4eaa6039a07c67c7b54e63b64d5be4efe6a5d3b7d85c6fcb89)
(br 152
(pk 6 21 0x608acaba577df18fd7aefc1faeebd7ded75974995e067251c742d769f5561a77c2a6743dd55e0abb2f38c66687ff9)
(br 112
(pk 7 21 0x1820d3f85c589cd287a92c20fc4a8caf5250f0a915df2b0fffcbc2e3ac6b043ebd0995757bfc2e7155c783e146732a730489f7525cbe308a678afcf8f753b0b243f2b72c0c16e929c2edd7ba057773e13125c64a6b)
(br 97
(pk 7 20 0xe5cd4b99095c5ee5500ee91123e55119cf8c0b5f16ff11aad1e552cbe49e8faf5354ec14b804d6171a3740c2e973f00cafba4d7063fc92e7d1a96e87805443e9755a25353886b8c7f3fd45de8b0542b0b558e691281fff20f72daae7ddfa1e97248ff749cb6b2b)
(br 92
(pk 8 30 0x3fe328e5f8d7741805abbec2775892c95d23ae885cfd5681da1fdac5d3c6ea6e0fee91fe76718c87dd51cba7e475daeb55abc7e038905d12838f31dcd46d0a24b257aefc4a2afc8fdf7cb1c74e16fb65c02249e6c9358fc6ee5957fc5dfdd7ac949a2cd69f6161550bda27bad1ec266a369a0516932247dcb3f7f8ce7f57978f70a890cfdd06bf4980c0324974fdb24f72f45a05e5359cc02e213cfd4ebba4ce2bd5585eba5cb03619cb44850e5a9e896e05b9f27a533ccd224b243481b081ccd264f3f5e990bc8a9f5e2c96187ecdcfe38973fb58142e9377ec37bb4d844aab5eb24d2e5b1cd7c6054beae019c713f607dc61fdd34472b4ddfa6a255e8677480ffcf7c9359e69355bec7f1387f0b2b)
(pk 8 25 0x1cb0bdcbc90bf0c8ad689584450a73e94ee902b4974f883fba59c894de2803ba7a802c6989f7e326b8c3f267b9bf69b089437f017490e5ca671a26766f772f248e6927a16e30522bc53e9862ad6894efcd068fe6f937c5ece349999c6432c15d5cb79834e2891307d37e44e510fcbdc62e7b80ce5bdc7e8f38cfa6773e73b5aeac25169bbf1fb9f39dad61ba4d51f1285cce9cd502b3bc5864520c4d46058b7143e973499a161702c4be4926b))))))))))
(br 133
(br 155
(br 125
(pk 4 12 0x1971a5c4a8f3cdf21aeaf701a8ae9)
(br 99
(pk 8 28 0x64329d4bc1c22377ee2bbf7642d9874dca502de4895bb578cc2aaa20d438eb397496ea20308a7afb6cbe4647593d6322363cead94786cb97492f69e6174e446be687be4861be81f3ed523949b31ef987174c3bc4742bac32ce9708998234439d8f123775be5e2de48fc60ee461617d9adc44dd83722f93cd3d51152e906dde1f71857c8695c277e80464b708955f29ebaa5d7a43d2eea36557bbc41406435e8230b5d92f2279a8d382a438731340a4c1576efc3d3dceeefaff1b0b574f4378f2a8169d2e6f20679a8cd2ec39d0b87c885585e3ba42c39e4582974d5d8d2f0d8df)
(br 114
(pk 8 28 0x1be309b66168f2939339cd7c64aa7424c68df2b44a2c06629ecab3671dd9ace86f574f41261695db502031a1b7b990778dc92db2470dc488b3d9d42db5f2a33dfad6a4725b65026e1d973dd566b019bef3e891ba537ea056bd48b1be32b1442dc67722a52ef5537a88af1ce35d8c99cf6b3ef99cb07b65bcbbf3498ad52392d453457ba113c6751bbddb9411df7222f047244ad3c7528cd9ddf80dad4dea2f98adce43)
(pk 9 34 0xbb33c8a1e05bf57c9ed3c74b84e0ab144ff9b5462d2b24178cdd2f17b8e728f648bd74f3e71ae927cde5db390c3ae1662f1f880d5f458ddee52737c91d4fc667179edb28f4b99cd2e93140c32e32e922f220a1d2d33a6531e94bb2f21a6be603450935d2134bbe54935b9f43da662aad1e37f171a7aec6f8cdcf8bce537a95f34a64378bad74a3c37ccfd4e30d7521a1e03397bae902e448a675b86378ea04f32293d7acc063644fbae9390d77de26721b9c1beea0aefb4cce2f216e35d26ee45998f92d519c0c666772434d78eb41d314651de335f8843e310d8ac72280c26fd4f5b4aa726705bb3dcaa97158ddd2014d90c56ba4e3a310dcb9f4d35aec03e28ae5fd8e454f7241bef338dd437dfac722b699d2f120aeed3d47be4aa7986baa1e72f75d2ccbb1ddd374bf085d3ef821121af5345ebb0df528adfa9e9e6dd33409286c0a3aa37b80b5290790cb739e30a8457a976b535ba03314ce4563998bd74d1))))
(br 185
(pk 0 0 0x0)
(br 122
(pk 5 14 0x2a870f4272582a55a6f75ea5d1eeb00cc6dd)
(br 159
(br 125
(pk 6 25 0xfbbb36c50ad6d3f719e60a718d43d4eab4bb4dd545eec90b8c5664517ac52f4bd9263855118b0f0346f818da7fd409cbc1ca28ff7b61f9286303cd)
(br 186
(pk 7 31 0x3870dc3b81af5a62506fd1008c9cc60bd799709807ee798bf0e817ced0de2c31d382fab41475aff1837f8a47b61d362fa190ef74f205efe25b00cc679a0486fd3312d5817faabdb6a237d4ac97ea05ee79c3c0185edb54f347be4ab8dd7a36a340a1dc6c509463b5)
(br 90
(pk 6 23 0xbe566a86fef2cd6b8c76dde0163af5b4ca4ddf423cbc6fe9b841bf4a0df47d1519f85976d7de611f76d33f23cea8e1cb64aab2db141b6add)
(br 126
(pk 5 14 0xc29ec1510999af8fc639a79b1d0e1fdb1e62edd)
(br 100
(pk 5 20 0x158fd6b765bad9e726c90fcbcb62eef514b8e85ecdfa3497da2505)
(pk 9 29 0x43a054fc666136ad1e014588d0c9e5b3f7b8c60a087920ec7ec10df17e1edaecc26d2ab55386e1cd6be3ad7d0e3a98b24f6af7e157a996f8bb792dda60fc60bb096ea75b18d98e3ab1facb0fe3ccc27c3fba9d84633a4a9b27368f0df2dcf33d8c6a71305f3bee17334a61beb55385407612fe15bb158c65b86d0d4b8e342ffb8442e5b9ec0279998c62351be6431582daf8c62b3f09c26f70c6ccf6012dd6a9a348679b770a1e5e4392984f700709fb8a170df0297c9546a71ee112dd6aa3e312a18871930fee8f53af9c72b8e9f6154612bc6be2ed5c7e79a7a2f9a118e98d0fda1d0d2dc2aa77cd0f61971820df648dfcba1cfed85677219378ce3878db1d6b44a7028b58d40a6c0a1b8d5a62919a610ecc34e532c83cb71f9df31a3c2a7c8df5f02d1016ef1c23970d9d1be27c8ad3d18cf306fd3887218df2dc8aa569b8cb75638fc47ec20737e2f0fed8811be8f71bbeec8f8b22c6ce857aa478b9c6b75f0da1c7e1bc201f990e0ac17893c3f362bc72ec5f9a95698045e8f2ecfc8c171d66296ac2f89c5a548b430563b7ca3fdc2f05637ed98c6a5d0f93))))))
(br 111
(br 175
(pk 8 27 0x2cb1f2184d564b1dca2315e65f3e67e4d1317ed4dab94f83dd61af530fede07318a23f0f034bc774bfc83e3f479e6133154e074bf50368ba87aab57d5f1f354ee82c9695c020fbcc26476e2a052f748341a5f764d875506f00a75058bacfbe60de2fdd2510ef5558946af55f59f35a1bdf3318bf760b8c6866ae10be0a635dba45ea6b3e17072ae1c9743cd1f3175d9bf1992ba4c95f4d3cd3d1fa1d2e3180c5e8ff726a24a8d7a7985e6b469f8c69f4c2141be061e763fb1dd3403320d97269b950f7797c1464c643b782f3f8905e9a631921a267a77e431796ff2ec516e61d6f192e331be62aacd3e30292ae91723c070e56448133ad57cc14cf8c3a5bcd497431984c5e63137dabc7f23dc0dc7444b371bf798b7bd61c7)
(br 152
(pk 7 33 0x936097902b8355dc688f0306fdbdab9fa6a97218bdaa5a453e808027725d542fbcd8a565bd648e289984e35c995ade473997d46fb315ec62ee91eeffb837eac26f925de53a609451c7c3261331f8d5381bde61917559556f1dcb2f90fa5b5c4786668df3142e4bfd93ed1965ba250aeac5555b7466f44fa57ee137c8e87f65c6ea07)
(br 125
(pk 6 23 0x1bf4ccd7eab1fb089406bd5d8bd1e05edfdd8d31e88279a959c76f23a68b78075656c93585b959546a896f5912baa189fba5deb431cad7e176cba91cf6d6a1e9bee07)
(br 92
(pk 4 11 0x71ae9aa662a3c067b4486f9cdb2bb)
(br 87
(pk 5 24 0x1ee0a65d56589505a05cb5122d059588ce65d21b56d94b81be340dba136a92c8e4306f61)
(pk 9 33 0x6483e138df04901a5c5e56d5a812588d0ce3f705f4f2c958568651e319f1cc57356eb42b9edd2ead70383e6e50931e4532b5a13a89140635ded6a7bdf64a1c938bda6593dafa8a9dcf92769a2bb962f0a965ad01a7baa18abe772050c4a1972eacac45a8d6f129c95a5b5c0e06b4cadcb01bdc01a3cb7efcbca05772a92c3e7e7bf19ef5604ed37265871782b1be8625379a17cac5515707d8dd72adf1dc8bf74f5d40ed711b7e13c32e58fd6f0caf8be6a1c239723d350c8b6fcadd51247d90ac2f9589cd6a207a48ab1fbdcc8643539ab7af99895566fcac8e230dd541b95a18173f6b91dcb031cea8316695bd83eab159bf6bb54aab7a59cb074482b373157491d2eb79bf40ba85d120772f641bfe647dd91ee31efeea595a45f6ab5bea34d1f315aebb008e338c29bb93cc37811c9f8e375af8bd02ab068f9e5ba4895d2254f5c9360b3cd1ed7f70be8f557b39913b247f2d2e7435abe17538285bc78df2788d2e322ac0837cf3725d3f36b8652c02eaab75f596d7538c82974b9649b88673340e343fe598aea539d23aeef41c9f80cc53772daec2ea1fdd))))))
(pk 0 0 0x0))))))
(br 125
(br 111
(br 152
(pk 8 28 0x3eaa3ac195777e33eab358acaa316bc8a0bdbf359d4d5ea8885f52a838c5a71546897685e2b60bed3c2fd6a9c8edd3f2c8c58595eb712aed7a27d10bc7c7cd2fb43e0e0ffb983decd6cc164bcfe4c97750ff895e65f241a6f180ec1eb7a894537cbca4c869abb09edf97995b2ef977b73151706a77c8c8bf3f26f185c561784eccef87e57464b93a4c56613aa85d0bff9bbfd464aaa75bec771ed39aede2437cd78df)
(br 117
(pk 7 33 0x18f06f99cedd6c8ac83c2e32c727b5869df878a4515cb76b40fb5dd99c77e1fc64181633e4542c49024a2e9cd7b8af0ba1ed3e583872c0cce7e4a1ae0f241fcbd11d43f7a32f90dba4009b689a43582bb55a7b256f2fd8e5b80ddf2c915340e858df)
(pk 9 36 0x6d0bd9207278eec740ed559c54eaf87a24f6b7c8e1a13197187f3415821fa8a6e9fb87e1aa771b338c831fc3dbaab258f84e6b21637cd3e59c6c5112ba61fe25116e3ef753a05cb7191cab273f07e0d16ba9aa879f8b24025935a88f37189b56c50df57bec57b1404d306ff8ac95f450c9a595ebbe7e2bea89e632f9cd4d44ac2a49357aa32e279578c974f5bf25c0413ac883c1f6912c9128fdc66d12cdd507d1e4bbed455ef7da5e35563638cc79ac522f984e9337efb72c14a29e6d2af19c6e223b8caa8f63b145531437cb2b787944512a851be9a91d265e5cf96eab4f5df8957ad317a533585e7e2fd8acc656992f1e6b18a06257b8c5878b25d12b968f7b9f87f3555c18bdab4d218be16578bc6414caf71f964a3824be98f28df2aac683596937da76d32cbdc7e32c1c2f999aac695842dc623416133eebcb2c2f71a55192bf9615aa24fedac6b49fc9a45e11e9e5ec934b1d0f448caf4d6e33f10b0ce3754fc2f1bfa2987ff69344a9dbe90c14640c38aa8b23be2da38eeecc8fc271a17ad0920671c1b14a480c8e66bd0521b8ee9bb)))
(br 126
(pk 8 33 0x21ebfde9addf0f92cbd3bf6b774df457528fea203178462b31a92515d08dcfa047ec171af45da2e705b97d18a76e8615974796a94af5945daf177c4eb5a897633ee8c1f6522b9f8961f5fd5ed32c507db2de23195e52b2f19e276ec17086503341b7ea1e014fc712e9e2e12cbd3f1d6c8bb5e27aab96a501a2b9ce65c21747f37e79e1da231e4da5ed5788285fa876ac5530abe0e3c6c841bafecabb8add5addb6486ab4bbaa88bca4f3367b1763bdfda0aaec7939cca3b16369f92dbad93196e719587f1e47eae1050ba6c2c710e3ba7ec0b695512798fc3ee5828bd1e5631b3)
(pk 9 42 0x648f1c27e79babdc4a66339a1785876555edd1c5b710f08c617e321e1401cc6cd02ba5ba95579ed765e89184319d85aeccaaf6e96e61f121be68785ccd127f11976aae587c596af63801fb9b2feb555a25b43e5572ca37a9e0164993a672f09b549253dd641c792b6a83f89e1a1b231d40ddacb77dee3bbf5825557964350f3f0fd74938350c3f970d67fead30ff921d0df01b268896a3c61bfc97cd26a75d20fa5cde018ebbf34b4c86c9e587ee5deedc3fb29ce1f92977e2339782e12e929d561f366cb49b055e2b119cb3f24c0deea48776b5bea16c23f3ac914e064a5274cbde31ac7ec97154a935790c56031be7e8d0fdeea75794fcb6f26729f8d7a1f9a72d46576ed5178386d30ecf51183560a8c7d9fa5a5515ca59bc8667649d5927f1bce1a2751be3974f343ff7e6d115d7483d3d780e1bfa61d5ec2c3f2506f8d6b5763cedc5e2715e3576878954e435e8bcebc66338c1811867cfc1cadf2321f0df44ae9794c6f75516b58e3c8eb5471bb45)))
(br 117
(br 111
(br 165
(pk 8 31 0x2f40f74b8d7a79b24640243ea8aebb29d8a3f87f07518033fcf477cffee03cd26f2c33199e9593dc89457ae5bdc9ee47938cf1c1aed45819d3da1289be53545763f80637d74ec8a206074d2faf5a662f880eb7aec1aa7ae43f36f2db2137cb8c63459bf057a86f36e138c7e04ec517c558406f729cfe8b00f50bea7da628ad1637c9edd8010aaf5fea2d9715f65f8c6798cbdfab919e381accab7485eb31dcaf9606768a9baaa9d80592e5e44033972e6877dac8b037586fb4dc57bf54f40266076b592753172261a2315a4138cb5e827bb638f9751bfcb06f98b37c4dc2e9bb60b0a576cc59e6ea458fd8ae296eda39671284c3cfaa1976dbc65dfb976017b9d58a2a1a01b043576131fd7a630c61bf1bdd74e448100cc6bb1be6d9a19e9d7bcb83)
(pk 9 28 0x8c5f0569e237bbcadd64b1dd5fe0751c3e200734f7e335a7b4db94d4cb2c9516460c5baa86e17d0c5f6fa8b7fb1d12f71f85d2e55512895cd06ff5185d689187b37ba468f945a6cc5fbb30aee163ac139d4563f74974a7a9c6b5d316974d18c698abb01de85f5f8fc37c379a7710d76ba582ea3755304ecdfe72d30135a4fe59d61f00cfcc50b86fd8a770df8185c3e971e8be1faad840f7a63338be4af702697ef81cce236112cd0090637c692352f8076fbbcaa4537e01ef9fc1ae5dd7ab3f7e8aef980c37637a0d0b1be0df15a7a85b5734f140131aecbbe5e10b81c6725228066742c2eeabe7180c92d33977a06faff7c3ffb837672ef45cfa5321a6f7d8540609c924528f7d7a071594e4a718c87d7c32639a9e01a16973144642d2f066b72d1201fbe83eb9101b9ffaaaa6f26ffd97ac51944a5377da641e18d7d6f97bcb6459ed))
(br 159
(br 99
(pk 8 25 0x1d20ee90df6454b4edd438e8fec8a5d853d9aa2296679b64465d2974386e4dde156e5018dcd60deeac23a24cdd64fc810118c564de2ed37bbc41329c632c9df1480d3d0e136e54a8e9b0eb39a795df0c6be137c9cebd4d06b852e0dfea0df77c9eeaa71585c045fba4ba66f0ff4ceae3c897a3f08618e9427bb1be35dd25eca8bfa65d8093d47c4681a17f361d84da889a9e7e43ee538c544acd61269fd384d4fe31730f5268fe3bfa2fdeb4c35f1834ee44ea27e9aac3fefa5502067b97bc6952f7233787406630feea022fa95857601e989f3437e51ad34f253f18be2e1fa9215029be4b2e2a046c2ee320f2f29d21a5bed61fc39d0fc947dc397e0c6fed)
(br 95
(br 146
(pk 5 23 0x1fafa93f6a2c921a4ddf3db8c1bdfeb52c8e8d5d8359b8aa31587a83)
(br 175
(pk 8 23 0x75f7c3ba93712515cdf88cd4d2ec1e0def29374cc5364e5257d7a6775a6ac1e9a79ac7029e71d29b27970fbe34f2f8dc4a033ccb2a4ef18bd5eeafabb1b94894067e77b575db8ae4eab408dc1bc49294dedf9b06e290fc9101fd848d7d5aac640f9473b7e6e1c2fd38fd02e28b32e1be62c18529eb53ac098deb2dfe409b9fc11f5ad46e637bbe5959643297faac1bcf31fdc5408081eabe949ba2b86f37887de6fd0671bafb9c72ba5d0e7bf94474600a1d98376285e7bd0e79bed77539660c593f21f079d6d44a2cad50ebebb5ea68fe63)
(pk 8 30 0x71d3b74b2be9737ef151752d4bec17c9352e1be67e314eebcaeb75629352eea74e37b118c6798adfef73ec979360f01b64d4c4aea373f06ea463158fc8de9bc3f23795feeb7bba9acb2bb37f0e4d0e9fb313c31c39ac866b46f8bb877ea8b24ce1337909cd0ffbe795ad1604d77c6558df5f2ad64c179516593a4dea4e301becea7c69ff6931effd61fa93cd448cfb29316bb0afb9b037d7c378931bf6a278dfe333957539ed44f35aa6a9e84c1bf820377dd65949acb7b8c7060df0af8dee64e0df9706f823794da2c1bca463fb649645ff17fbdd448abdea43b3698d049c18fc6ef13ecf6ef9a41dbf5829d2bbbe6ed922b1be6635c501289062333527f)))
(pk 9 30 0x1c6031ac6cebc6f111a6f7ccf999ef426ab5f3a9489c29ea71e9d134e5c2f21ca7e81dae3498df09bd7c6fafe9c6236934c5403bb04e5e5fa4a3159bdc751f84dad4df34af86fd29df17ac149af84cd9276f9267e0dfef2efee66d30aa5cd2341a863a44dac6f1e5fef2a2d6a8d4670dd68cfa4c671b5234bd9ad4bbddd704530636d5b141ca37a637c6766754af988d37a8c3877fdfda2352a1e9bcd27f08deda932fe980d4a7986597f0cfb4a351291bca6ae74dbee22b317e046e33ef8bfe2b79b60cfd6a430ce741acc4620c46173de0bbccd484686417b41fe088dc55d4dbc8eb577eb6cae15d12d5172e2076a5fdc715030ed3539797ba5c978c4194e1a4086c39b314cc1bdf0f5fa45fbb4c82f68e4f832b9072fc6319e603ab1067e7f34c4a43f1bbf5dcf662a0d16fd51609c635df29c6dc541ad582be699e2439b6b4066a6be196ba9bfdc6719d9306959a6631bf343310677a837c97688d76436e86a9404528743454cbd675f3d8bf6f86f84c231508e554bc45f5254e7b419299806e9)))
(br 163
(br 95
(br 165
(pk 9 25 0x1e89da58684e044575be554d4b2a777eed3784ea22dfab69f8e38740dd2097d5b2ebda553cc34c618fca5389716b50dd186d4cb12d8a7b2e955296cb6896f318c3404743fe59d446363acbf0eeab7db4fddf21b6417d37d36a21be79f5f2c72cbea23a7b6cf5dd20ea37fa99bebbf659485f607bc1fa1fbce39bc18fcadad9296f27517ee12cc53f6cad4f61521dd496d93db798b9eba9d52d6fb65b4f6b553fdb8a21d3b6ae7e37c3ed8bd66306fd594ef30ffdca462a19763f714a453026b515a92ee90a58a18e2e6f1d77634317ac5df95c525a8dbcacb57d7b22d64736f81bec6f2ced3ac7a5be62b1d466f10f577483d53c67545aed3b4ae47d31b8aab292186809d49dd586fa8b64f35bedaa329e59b9d44a2faab00d797184d4aeb0fc6f9d50dcf8035e537961bcc5bca7e1eb9f218a976a7ba4a28bd938c687574fb9c663f1)
(br 175
(pk 8 21 0x2cbb7c3fac659627bdeaf7019b81be6e86315faa65ac9d65cb3e7b4f19f97df13c5685f1babe9ec8efbed33150e25525a8f66f15cb7fbcdf8a7d334fddcb2f967ef4f7bb34c7dfa5a90ef6f77ea784f318fd4e9a437d97dcb1fd7737c4f5ea6895b94befd7bfac9cb3e5006d343a79d68755b966e3152cea37c560c67f5aa1d37c9ebe37e4ac6f1d56556134bacb37e8aeef27809444a3faeceb0ee36498debd4d2fb96a6fe59230c60a440e034bb960adeac895928aeeffd5118a8ed341be62b962ef51288d3c0d31b5a4375c3806316f67a18bd53d129750ea207011cb43ae894efc1c870307f24357a1bcd02b8574e6f)
(pk 9 27 0x6409836b340225558529fe37a763b9642538d49823eba4d6231b00a591bc81ef22bd1837db3e26cf58a68902232c80497d796e30f87afb5d80c02753ab7cf653d18b237c527f28fca51cec9b0e53bad3b75ab5966e18dc7ab862b75489565cf411b97022f8f958a406fc9cd1d22c37c7d4ad5dbae5bac261562804d6eaab79833c0f2d542fb64d987fb0f7dc7e19cb3e4b875dc4cb49fdb1d6a7ef5833919658ef7367ea206feeac46d67599ce827b2392b0ab5f5134e4f8c7c87338acee3380886a51521e5c7efda56bbdea63b8042bd46315652796cb3659d4de29d236b509d65809664d770a53d6a5960f18639713fa8bf92a2007ab8ff4e351359582ff5a4d6bd455efa86ef887449ad2c910eec7c6f9262798c79af9ac5f43814d15d54c32d440ec9699a52ebb0a99e954ef75a8e818d)))
(pk 9 34 0xbf2b91278a98c6c9339e6347706adade4077a0fcecbdfd63a5c26e58be5e98db2934ec6c4b1f3694b97c613ea01d14f50e71adf4f467d4ed90187d446debcb6b4e81f513bee00f64eb7b7487494753a7f014dfa3f9e6b7cb28172c4a37c06f95bbe017943b4e1fda4ec3e971b49de854fc3f16f92c54ec6e4e2b1ddb29dad42b95c631aa26d97368fe1c25efaa41397c93a8bf52e2fb91be1f9d289fc1f99caab51586f9c92c6a9c7c0df5d99cfc7f18c0c872513d7a435531fddf9ef4a4b5a94aac37cda473d07f221ff2e685572e9cc13966fac261fa1dcb9a77d49e6438d38e05911d66cefa58084ae5804f981adce31531cbdba415e372dacc70cf9b33aded6b69d2e914f2f64c886f94ebfc514bacc7ab055d6e94f47f38cffdcb51b36e447f35b8ce3b7cf30fe0437e5b5a018df08deffe5002f2a7a7bfbbe5fea6980f6af534db6f8fe4b3cd7663af))
(pk 9 27 0x5d20bfd62a64f0dcaa5c631a5d3853d069fde9b46f86637e88ce240d64b0432c9ea54f5452e3fbdd317fdc4a232247fcb1dff7cfe0c9181fd96155aa246544376a7a5705d7c233fb0bdd82ab64526f15d20604ebe4ae45c852a79fa6fb7d5abbf6e51fd82ab49b22ba5c69572cbe3e7b59c38678d02f75597c7744b22972dc7e465a80eecb51f2de8de1ab7ddf7cc3b94a37cb712ac85d72b511be625367b97d77b94c8aa8033f4bbdd561b4092a544f870fd547b9f98c3664152ae44890df1fda394a8eeb7d6f1b6d4396e25124aa3fe5867378c78669be86589b0e79a9dbca6f77c879e854b76989edd81a8a767e1fe083472f8804250a9e3df39ba41be7ee3a8b593d43acb087892f992dd6aa73cc634084e37c8ec032a4380facbbbd218271c818fe872fa25bab5c886c13ed227adb2c89861ca79a5ebcdbbcbaf))))
(br 111
(br 155
(pk 8 28 0x46a05722775a9ddf8e80b6bbfc7b8d71bed83749844964a3c2679c08b2fb60f53047a4a7ba7532be7587834866942d82810338ce30d5d5ac0f429d50e240221aeeba556fb6179406070f576249ad0b159fceaa723a162b9e9d7e4e31fe5cbb04e8685b64dd9709a3df2eac503bfe37ea752325b65ae1df947bca1e8ba46808165d765d9268b3ae4b05ee971a644342f74dd628ea87c5ac64b219ba3a62b5c3d5f34d9b240e391d43e9c3a69218506b5e162b1ac6f460eaffbf1e44f711d967a805aba7a2fc6a9cd7441cfb93c14c9e62ee2b6457d13c6a23fcd3ac1589c0b5e34cd1e325f3cd7480c238910e89c72e1598b0b08c64aabb479e70f1d7cba8df)
(br 165
(pk 9 32 0x8b1aff1fd02233cc96013998a31e45ba0ed3d17f04029a84cf3119548ed5191371a81007fc515f00b982a834b0dcffd41937a3354027351054f4f31fc6496073df0d38e62de0a15054761e9e91d868174c0b8e63ea69648fe1344a8d45031e4af7a44868d6991397c963f90d7ac2fbbb07b1a4b32e29e683315ba8163a8d4443f70311e66694ef706f4d5451683d90c11efe64f7d5f6133aac9dfe33bebcaecc6433488ce3553987998c64e6fb718d518be79a5777ed52dcd6fb0d4d558dc866951c1a05b289018df06fe525b04e6f7229b941804d2bb518fe7e4782760955f69ebadb2f98b2dc774edd415357154641c0ade459fbfce3f7ba444e47963557e3d9749ec9de454e9a86f992a466f06ead35306f27b1e1bfd88d6f4d398c95d9ff2cbb07393f3e430fcc6114cfd379643a27b80665911f88ce6075f2e972c350679672f6436249d8c6c52b)
(br 100
(pk 7 30 0x71ba88ce64b1f4788caaefd82a227f3e2fa8dbe7cd791d348ab76d353b260c5fd97f8e32aa1959d4c8860aeb2e18e1675bb8fc5f2c71e85321ba8ea165bdd2347cd0c15450b77ed31faef3446aab41958193796396980dd5ba6b4dec5)
(br 85
(pk 7 24 0xac7334d3c8ae93147f3e6d66977ea7832fcc564475fea25b92712be2f8382b03a8d02558f3ba1e2f8eddb745bebf0b31cea340c892ee7eea5e4cd7490c7f15b08377d7cc0e21a7fb92e85b4ccddf09dfe0715bddba3f0ff26c8b8cc531831b230641f56ea8dee47606f8d037e0faae972c06d9c10041ccddffb0f7843b0b59)
(pk 9 31 0xb2560ad3dbcbbe6e5b7b65af6fea4be64b43d91719bf2dd6f8154788ff772e2a53538fe1f2268d561beb7d919aea057b98aa70f49e69698147d84961be647ac0a5655dbe3fe305406c28f15ff9910ff2cdc2f83f1f35cf8c74f72fec89971a9fcc4781fb92d495d2eac89bf2df04c880aec0f34d2556b91d4eef81ccd562375a2c1d8e5df11b5e4c0a03afadf6b88dd613858dd44650431f13e117e9232b5a9dcf8ab7723cebbf33119bcd117e1637c936b88dd68b25b081c6fa655886858eb057f242578f43f926b8c150b008d6efe390dad6481da7911c8d7910df3242c21e1a23ad37bcb8d6c103a3d06012aa249ea21be38ce86ee5ee0d51ec8bfd123e2fa583e87d41250b0a436fa8ae3ad68cb9f7f80b4f4273582b91bb09f3414aa0df85a8aec0c720e8193d82230ac9233ed6849c2a2699a660735b2576e33f032571ed96fa13416a70192c7e85bfc2f95b1d0b73e5d64b5b6599ba88cb72fc72c7f7458ab913df8ee91a0c251014de6b832cbbe288faa8ef85416a25651973325d8e74ea33fe24f0dd8d1f8df0bfd506d303a5f223cd8a3fb75c663)))))
(br 126
(pk 8 26 0x2bd6fa92d32e95403841bafbb124bf9ce66f9a4cb2efaadad00d7aaf9843bfe2325f1bec02193775913ae8f0859fdc6053a01363bbe5d70209f5abd027d529a3d12a75dc83d15dad4f4bfaeb54e37f8eb55ba4d9e84e6bc2ca31be5dbb0be56cc9b2ee2efcd478c99635c2ba9cd5f17d7f7539cb73a9d13c57491c7a441d5f77dbf06e2c2681710f41709e68f32a5d4e7f6a9375a43ef4cce37d90622dc4a71be377ff1e117fe42710ef4bf8e86c0eec38baa3d02be192078eecccf3af0af976a2f94a13cd7237502b2c1beb2bd77c02d3538dce4ba2344b96ff55baa3ed4cf1cbb8f841abc6f9ac7f1fa5ddf332caaf098d91)
(br 105
(pk 8 30 0x646163230beaa345be672894b885baf1aedcfbe5fed945a3c0e87a240697c232ba4ff06bc3772f2a739649a78d2e320dc888a784d6d543caad373ea703836e95e90f35e441380f5069ef74b22222f851d5c79102c073dee902bcfa3ddfc881b89ee41e475a418c88d197bf1ae90bb36af6c8dcf3009cb4dcfa3c699bfd168901a5c670e381cf270bdc059e6d95f3be647284406d6a5d0f47d11778582a5e696fe9319380b2fce6a2798ca2d5ebe953934804aaff5d2351287a5dc6d681c6f87dcdc2ff514b9640e87ba95fc61be3f8c9f89330f1bddba79a7a697c9b8fe3f4b8cb226372c093347f84d6c71f)
(br 156
(pk 6 17 0x126272ff8534f795c7f4f712d40df2ea05c88f74d5fb221eec8e31e3a83bcb5ec71f9cd2a1f)
(br 155
(pk 8 32 0xc209c1b02ab1bbac4ad7c30b01daf8ce6ec2b665d1d70bc906bcc5d2858d38ef5927980db2bf38c2a83c362b60998df26f324090787a86e88271c7f60571b9e70b9a7d84eefcf328f962c42e04fe0a9c6172232407bb0159385d70be338fa8c993913cc153f94b47dca75fc1a3badc8580ed8242fdd3bfb2fe4095836d4ccaa377f977d612a6bfd7fc638e940e661339d1e037b86a42c37c7922ddacf31ec6c46c9332dcaaf28df0e39a29134b4c699b24c8fe304bf3dd749ec96bd6141929b35a9c6e75f1a3dfed30d330df2af50c837fad14f0556b9b498544aeb459e6bf51b651e370ffee81f93dcea6de534be61ee07d535f69e2b5dee842d2672d72e9997eebe34ae037c8cb234e7fb58feb5510df3cdba3d)
(pk 9 33 0x14fc649856ba0a55b817729957b34b55fe16d35138d6b9266d52a9ca78d38d6416e55cd224be70b12be57536a8fd3ce4b215c71ac7c67912ec146321bbe8f4abe6bc2eebc69938cfe097c6b5af42cb777dfe697cdd2256bd340c0999237ce703b4cb0aa9cba5d3dfa3dfe551b91fee8b18c683fc7af0fce31f8931bf4a1318caa8b1add7b82166c6f81d9ac7efb45f184dfedf3e6bcb043f5286fddc43132a8d31ebc3d0533edc94b923af1ce343ba48581c0eec71a2cfbc918c681d5e27510278306c0eb3e2341829dda9c03e8d279ac26c95d30b1270b8f2a834ddfe49bccc9a28b10be375a3cf3f76eb5718c4a143df8cc971adfdea65d5dc18fcc7ba46a9dba3e38c37eec3d518c6733df2574897e48f3cd02318acfe1fcce1308e60a033db4c9eefb55fef75d28f2a8d45a8cba5742a5f91ade8fe3f5395e6307f2225336c8cf5))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1.result
